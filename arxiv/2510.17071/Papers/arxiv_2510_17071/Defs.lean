module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Daniel Turizo, Sergio A.
   Dorado-Rojas, Rahul K. Gupta, Daniel K. Molzahn, "Differentiating Through Power Flow
   Solutions for Admittance and Topology Control", arXiv:2510.17071 (v1),
   https://arxiv.org/abs/2510.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.PowerFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bus Partitioning, Unreduced Gauge Singularity, and Slack-Reduced Power Flow Definitions

Formalization of bus partitioning into PV/slack and PQ buses, polar voltage magnitude and angle
assembly, the unreduced power-flow mismatch map and its global $\mathrm{U}(1)$ phase-rotation
singularity, and the slack-reduced mismatch, state/parameter Jacobians, and `NoVoltageCollapse`
condition from Sections II and III-A of `arXiv:2510.17071v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_17071.BusPartition`,
  `Papers.arxiv_2510_17071.assembleVoltageMag`,
  `Papers.arxiv_2510_17071.assembleAngle`,
  `Papers.arxiv_2510_17071.complexWeightOfReal`: bus partition with designated slack bus and
  polar voltage/angle assembly.
- `Papers.arxiv_2510_17071.unreducedKappa`,
  `Papers.arxiv_2510_17071.erratum_unreducedKappa_phase_shift_invariant`,
  `Papers.arxiv_2510_17071.erratum_unreducedKappa_not_locally_unique`,
  `Papers.arxiv_2510_17071.erratum_unreducedKappa_solution_branch_not_unique`,
  `Papers.arxiv_2510_17071.erratum_unreducedKappa_fderiv_singular`: unreduced power-flow
  mismatch and global $\mathrm{U}(1)$ phase-rotation singularity witnesses.
- `Papers.arxiv_2510_17071.packReducedState`,
  `Papers.arxiv_2510_17071.unpackAngleState`,
  `Papers.arxiv_2510_17071.unpackMagState`,
  `Papers.arxiv_2510_17071.reducedKappa`,
  `Papers.arxiv_2510_17071.reducedKappaProd`,
  `Papers.arxiv_2510_17071.stateJacobian`,
  `Papers.arxiv_2510_17071.paramJacobian`,
  `Papers.arxiv_2510_17071.NoVoltageCollapse`: slack-reduced power-flow mismatch, state and
  parameter Jacobian matrices, and the no-voltage-collapse regularity condition.

## Source correspondence

`main_r4.tex` (`arXiv:2510.17071v1`):
- Section II (`sec:nomen_pf_model`, Eq. (3)): `BusPartition`, `assembleVoltageMag`,
  `assembleAngle`, `complexWeightOfReal`.
- Section III-A (`sec:diff-v-wrt-w`, `assum:no-voltage-collapse`, `thm:dvdw`, Eqs. (11)--(12)):
  `unreducedKappa`, `reducedKappa`, `stateJacobian`, `paramJacobian`, `NoVoltageCollapse`.

## Formalization Notes

In Eq. (11) and the proof of Theorem 1 (`thm:dvdw`, lines 355--368 of `main_r4.tex`), the
unreduced mismatch $\boldsymbol{\kappa}$ retains all $n$ bus phase angles and all $n$ active power
equations without fixing a slack reference angle. Global $\mathrm{U}(1)$ phase-rotation invariance
renders the unreduced state Jacobian singular for every $n \ge 1$
(`erratum_unreducedKappa_fderiv_singular`) and destroys local solution uniqueness
(`erratum_unreducedKappa_not_locally_unique`,
`erratum_unreducedKappa_solution_branch_not_unique`). Fixing `δSlack` at `bp.slack` and dropping
the slack active power balance equation yields `reducedKappa`, on which `NoVoltageCollapse` holds
for non-degenerate networks.
-/

public section

open Filter Matrix Topology
open scoped ContDiff

namespace Papers.arxiv_2510_17071

/-! ### 1. Bus Partition and Polar Voltage Assembly -/

section BusPartitionAndAssembly

/-- Partition of `n` buses into voltage-controlled buses `vSet` (containing `slack`) and PQ
buses `pSet`, equipped with explicit index equivalences. -/
structure BusPartition (n : ℕ) where
  /-- Subset of voltage-controlled (PV and slack) buses. -/
  vSet : Finset (Fin n)
  /-- Subset of PQ load/injection buses. -/
  pSet : Finset (Fin n)
  /-- Disjointness of `vSet` and `pSet`. -/
  disjoint : Disjoint vSet pSet
  /-- Exhaustiveness `vSet ∪ pSet = Finset.univ`. -/
  union_univ : vSet ∪ pSet = Finset.univ
  /-- Reference slack bus with specified voltage magnitude and phase angle. -/
  slack : Fin n
  /-- Membership of the slack bus in `vSet`. -/
  slack_mem : slack ∈ vSet
  /-- Enumeration of voltage-controlled buses. -/
  vOrder : Fin vSet.card ≃ vSet
  /-- Enumeration of PQ buses. -/
  pOrder : Fin pSet.card ≃ pSet
  /-- Enumeration of non-slack buses. -/
  nonSlackOrder : Fin (n - 1) ≃ {i : Fin n // i ≠ slack}

@[ext]
theorem BusPartition.ext {n : ℕ} {bp₁ bp₂ : BusPartition n}
    (hv : bp₁.vSet = bp₂.vSet) (hp : bp₁.pSet = bp₂.pSet) (hs : bp₁.slack = bp₂.slack)
    (hvo : HEq bp₁.vOrder bp₂.vOrder) (hpo : HEq bp₁.pOrder bp₂.pOrder)
    (hnso : HEq bp₁.nonSlackOrder bp₂.nonSlackOrder) : bp₁ = bp₂ := by
  cases bp₁
  cases bp₂
  simp only at hv hp hs hvo hpo hnso
  subst hv hp hs hvo hpo hnso
  rfl

/-- Assembles the full vector of nodal voltage magnitudes `v : Fin n → ℝ` from PQ magnitudes
`vP` and voltage-controlled magnitudes `vV`. -/
def assembleVoltageMag {n : ℕ} (bp : BusPartition n)
    (vP : Fin bp.pSet.card → ℝ) (vV : Fin bp.vSet.card → ℝ) (k : Fin n) : ℝ :=
  if h : k ∈ bp.pSet then vP (bp.pOrder.symm ⟨k, h⟩)
  else vV (bp.vOrder.symm ⟨k,
    (Finset.mem_union.mp (bp.union_univ ▸ Finset.mem_univ k)).resolve_right h⟩)

theorem assembleVoltageMag_def {n : ℕ} (bp : BusPartition n)
    (vP : Fin bp.pSet.card → ℝ) (vV : Fin bp.vSet.card → ℝ) :
    assembleVoltageMag bp vP vV = fun k ↦
      if h : k ∈ bp.pSet then vP (bp.pOrder.symm ⟨k, h⟩)
      else vV (bp.vOrder.symm ⟨k,
        (Finset.mem_union.mp (bp.union_univ ▸ Finset.mem_univ k)).resolve_right h⟩) := by rfl

@[simp, grind =]
theorem assembleVoltageMag_apply {n : ℕ} (bp : BusPartition n)
    (vP : Fin bp.pSet.card → ℝ) (vV : Fin bp.vSet.card → ℝ) (k : Fin n) :
    assembleVoltageMag bp vP vV k =
      if h : k ∈ bp.pSet then vP (bp.pOrder.symm ⟨k, h⟩)
      else vV (bp.vOrder.symm ⟨k,
        (Finset.mem_union.mp (bp.union_univ ▸ Finset.mem_univ k)).resolve_right h⟩) := by rfl

/-- Evaluates `assembleVoltageMag` at a PQ bus `k ∈ bp.pSet`. -/
theorem assembleVoltageMag_apply_mem_pSet {n : ℕ} (bp : BusPartition n)
    (vP : Fin bp.pSet.card → ℝ) (vV : Fin bp.vSet.card → ℝ)
    {k : Fin n} (hk : k ∈ bp.pSet) :
    assembleVoltageMag bp vP vV k = vP (bp.pOrder.symm ⟨k, hk⟩) := by
  simp [hk]

/-- Evaluates `assembleVoltageMag` at a voltage-controlled bus `k ∈ bp.vSet`. -/
theorem assembleVoltageMag_apply_mem_vSet {n : ℕ} (bp : BusPartition n)
    (vP : Fin bp.pSet.card → ℝ) (vV : Fin bp.vSet.card → ℝ)
    {k : Fin n} (hk : k ∈ bp.vSet) :
    assembleVoltageMag bp vP vV k = vV (bp.vOrder.symm ⟨k, hk⟩) := by
  have hnot : k ∉ bp.pSet := Finset.disjoint_left.mp bp.disjoint hk
  simp [hnot]

theorem assembleVoltageMag_pOrder {n : ℕ} (bp : BusPartition n)
    (vP : Fin bp.pSet.card → ℝ) (vV : Fin bp.vSet.card → ℝ) (j : Fin bp.pSet.card) :
    assembleVoltageMag bp vP vV (bp.pOrder j).1 = vP j := by
  rw [assembleVoltageMag_apply_mem_pSet bp vP vV (bp.pOrder j).2]
  simp

theorem assembleVoltageMag_vOrder {n : ℕ} (bp : BusPartition n)
    (vP : Fin bp.pSet.card → ℝ) (vV : Fin bp.vSet.card → ℝ) (j : Fin bp.vSet.card) :
    assembleVoltageMag bp vP vV (bp.vOrder j).1 = vV j := by
  rw [assembleVoltageMag_apply_mem_vSet bp vP vV (bp.vOrder j).2]
  simp

theorem assembleVoltageMag_slack {n : ℕ} (bp : BusPartition n)
    (vP : Fin bp.pSet.card → ℝ) (vV : Fin bp.vSet.card → ℝ) :
    assembleVoltageMag bp vP vV bp.slack = vV (bp.vOrder.symm ⟨bp.slack, bp.slack_mem⟩) :=
  assembleVoltageMag_apply_mem_vSet bp vP vV bp.slack_mem

/-- Assembles the full vector of nodal phase angles `δ : Fin n → ℝ` from the slack angle `δSlack`
and reduced non-slack angles `δRed : Fin (n - 1) → ℝ`. -/
def assembleAngle {n : ℕ} (bp : BusPartition n)
    (δSlack : ℝ) (δRed : Fin (n - 1) → ℝ) (k : Fin n) : ℝ :=
  if h : k = bp.slack then δSlack else δRed (bp.nonSlackOrder.symm ⟨k, h⟩)

theorem assembleAngle_def {n : ℕ} (bp : BusPartition n)
    (δSlack : ℝ) (δRed : Fin (n - 1) → ℝ) :
    assembleAngle bp δSlack δRed = fun k ↦
      if h : k = bp.slack then δSlack else δRed (bp.nonSlackOrder.symm ⟨k, h⟩) := by rfl

@[simp, grind =]
theorem assembleAngle_apply {n : ℕ} (bp : BusPartition n)
    (δSlack : ℝ) (δRed : Fin (n - 1) → ℝ) (k : Fin n) :
    assembleAngle bp δSlack δRed k =
      if h : k = bp.slack then δSlack else δRed (bp.nonSlackOrder.symm ⟨k, h⟩) := by rfl

theorem assembleAngle_slack {n : ℕ} (bp : BusPartition n)
    (δSlack : ℝ) (δRed : Fin (n - 1) → ℝ) :
    assembleAngle bp δSlack δRed bp.slack = δSlack := by simp

/-- Evaluates `assembleAngle` at any non-slack bus `k ≠ bp.slack`. -/
theorem assembleAngle_of_ne {n : ℕ} (bp : BusPartition n)
    (δSlack : ℝ) (δRed : Fin (n - 1) → ℝ) {k : Fin n} (hk : k ≠ bp.slack) :
    assembleAngle bp δSlack δRed k = δRed (bp.nonSlackOrder.symm ⟨k, hk⟩) := by
  simp [hk]

theorem assembleAngle_nonSlackOrder {n : ℕ} (bp : BusPartition n)
    (δSlack : ℝ) (δRed : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    assembleAngle bp δSlack δRed (bp.nonSlackOrder j).1 = δRed j := by
  rw [assembleAngle_of_ne bp δSlack δRed (bp.nonSlackOrder j).2]
  simp

/-- Complex admittance vector `w = g + \mathrm{i} b` formed from conductance `g` and
susceptance `b`. -/
def complexWeightOfReal {R : Type*} (g b : R → ℝ) : R → ℂ :=
  fun r ↦ (g r : ℂ) + Complex.I * (b r : ℂ)

theorem complexWeightOfReal_def {R : Type*} (g b : R → ℝ) :
    complexWeightOfReal g b = fun r ↦ (g r : ℂ) + Complex.I * (b r : ℂ) := by rfl

@[simp, grind =]
theorem complexWeightOfReal_apply {R : Type*} (g b : R → ℝ) (r : R) :
    complexWeightOfReal g b r = (g r : ℂ) + Complex.I * (b r : ℂ) := by rfl

theorem complexWeightOfReal_re {R : Type*} (g b : R → ℝ) (r : R) :
    (complexWeightOfReal g b r).re = g r := by simp

theorem complexWeightOfReal_im {R : Type*} (g b : R → ℝ) (r : R) :
    (complexWeightOfReal g b r).im = b r := by simp

@[simp]
theorem complexWeightOfReal_re_im {R : Type*} (w : R → ℂ) :
    complexWeightOfReal (fun r ↦ (w r).re) (fun r ↦ (w r).im) = w := by
  ext r
  apply Complex.ext <;> simp

end BusPartitionAndAssembly

/-! ### 2. Unreduced Power-Flow Mismatch and Phase-Shift Non-Uniqueness Erratum -/

section UnreducedMismatchAndErratum

/-- Unreduced power-flow mismatch map `\kappa(v_P, \delta; g, b) \in \mathbb{R}^{n + |P|}`
retaining all `n` active power equations and all `n` bus phase angles. -/
noncomputable def unreducedKappa {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (pSpec : Fin n → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δ : Fin n → ℝ) (g b : R → ℝ) :
    Fin (n + bp.pSet.card) → ℝ :=
  let x := ElectricalNetwork.polarVoltage (assembleVoltageMag bp vP vV) δ
  let sConj := ElectricalNetwork.powerFlowMatrix A x *ᵥ complexWeightOfReal g b
  fun k ↦ match finSumFinEquiv.symm k with
    | Sum.inl i => (sConj i).re - pSpec i
    | Sum.inr j => (sConj (bp.pOrder j).1).im + qSpec j

theorem unreducedKappa_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (pSpec : Fin n → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δ : Fin n → ℝ) (g b : R → ℝ) :
    unreducedKappa A bp vV pSpec qSpec vP δ g b =
      let x := ElectricalNetwork.polarVoltage (assembleVoltageMag bp vP vV) δ
      let sConj := ElectricalNetwork.powerFlowMatrix A x *ᵥ complexWeightOfReal g b
      fun k ↦ match finSumFinEquiv.symm k with
        | Sum.inl i => (sConj i).re - pSpec i
        | Sum.inr j => (sConj (bp.pOrder j).1).im + qSpec j := by rfl

theorem unreducedKappa_apply_inl {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (pSpec : Fin n → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δ : Fin n → ℝ) (g b : R → ℝ) (i : Fin n) :
    unreducedKappa A bp vV pSpec qSpec vP δ g b (finSumFinEquiv (Sum.inl i)) =
      ((ElectricalNetwork.powerFlowMatrix A
        (ElectricalNetwork.polarVoltage (assembleVoltageMag bp vP vV) δ) *ᵥ
        complexWeightOfReal g b) i).re - pSpec i := by
  rw [unreducedKappa_def]
  simp

theorem unreducedKappa_apply_inr {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (pSpec : Fin n → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δ : Fin n → ℝ) (g b : R → ℝ) (j : Fin bp.pSet.card) :
    unreducedKappa A bp vV pSpec qSpec vP δ g b (finSumFinEquiv (Sum.inr j)) =
      ((ElectricalNetwork.powerFlowMatrix A
        (ElectricalNetwork.polarVoltage (assembleVoltageMag bp vP vV) δ) *ᵥ
        complexWeightOfReal g b) (bp.pOrder j).1).im + qSpec j := by
  rw [unreducedKappa_def]
  simp

/-- Uniform phase-angle shifts leave `unreducedKappa` invariant. -/
theorem erratum_unreducedKappa_phase_shift_invariant
    {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (pSpec : Fin n → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δ : Fin n → ℝ) (g b : R → ℝ) (θ : ℝ) :
    unreducedKappa A bp vV pSpec qSpec vP (fun i ↦ δ i + θ) g b =
      unreducedKappa A bp vV pSpec qSpec vP δ g b := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · rw [unreducedKappa_apply_inl, unreducedKappa_apply_inl,
      ElectricalNetwork.powerFlowMatrix_polarVoltage_add_const]
  · rw [unreducedKappa_apply_inr, unreducedKappa_apply_inr,
      ElectricalNetwork.powerFlowMatrix_polarVoltage_add_const]

private lemma sqParamDist_nonneg {R : Type*} [Fintype R] (g b g₀ b₀ : R → ℝ) :
    0 ≤ ∑ r : R, ((g r - g₀ r) ^ 2 + (b r - b₀ r) ^ 2) :=
  Finset.sum_nonneg fun r _ ↦ by positivity

private lemma sqParamDist_pos_of_ne {R : Type*} [Fintype R] {g b g₀ b₀ : R → ℝ}
    (hne : (g, b) ≠ (g₀, b₀)) :
    0 < ∑ r : R, ((g r - g₀ r) ^ 2 + (b r - b₀ r) ^ 2) := by
  refine lt_of_le_of_ne (sqParamDist_nonneg g b g₀ b₀) (fun hzero ↦ hne ?_)
  have hsum : ∑ r : R, ((g r - g₀ r) ^ 2 + (b r - b₀ r) ^ 2) = 0 := hzero.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ by positivity)] at hsum
  ext r
  · have hr := hsum r (Finset.mem_univ r)
    nlinarith [sq_nonneg (g r - g₀ r), sq_nonneg (b r - b₀ r)]
  · have hr := hsum r (Finset.mem_univ r)
    nlinarith [sq_nonneg (g r - g₀ r), sq_nonneg (b r - b₀ r)]

private lemma contDiff_sqParamDist {R : Type*} [Fintype R] (g₀ b₀ : R → ℝ) :
    ContDiff ℝ ⊤ (fun gb : (R → ℝ) × (R → ℝ) ↦
      ∑ r : R, ((gb.1 r - g₀ r) ^ 2 + (gb.2 r - b₀ r) ^ 2)) := by
  refine ContDiff.sum fun r _ ↦ ?_
  have hg : ContDiff ℝ ⊤ (fun gb : (R → ℝ) × (R → ℝ) ↦ gb.1 r - g₀ r) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R ↦ ℝ) r).contDiff.comp
      contDiff_fst).sub contDiff_const
  have hb : ContDiff ℝ ⊤ (fun gb : (R → ℝ) × (R → ℝ) ↦ gb.2 r - b₀ r) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R ↦ ℝ) r).contDiff.comp
      contDiff_snd).sub contDiff_const
  exact (hg.pow 2).add (hb.pow 2)

/-- For `n ≥ 1`, any solution `(vP₀, δ₀)` of `unreducedKappa = 0` at `(g₀, b₀)` fails local
uniqueness: every state-space neighborhood contains distinct solutions, and the $C^1$ angle
perturbation `δ̃ g b i = δ₀ i + ∑ r, ((g r - g₀ r)^2 + (b r - b₀ r)^2)` solves `unreducedKappa`
at `(g₀, b₀)` everywhere while differing from `δ₀` whenever `(g, b) ≠ (g₀, b₀)`. -/
theorem erratum_unreducedKappa_not_locally_unique
    {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] (hn : 1 ≤ n)
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (pSpec : Fin n → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP₀ : Fin bp.pSet.card → ℝ) (δ₀ : Fin n → ℝ) (g₀ b₀ : R → ℝ)
    (hsol : unreducedKappa A bp vV pSpec qSpec vP₀ δ₀ g₀ b₀ = 0) :
    (∀ W ∈ nhds (vP₀, δ₀), ∃ x ∈ W, x ≠ (vP₀, δ₀) ∧
      unreducedKappa A bp vV pSpec qSpec x.1 x.2 g₀ b₀ = 0) ∧
    (let δTilde : (R → ℝ) → (R → ℝ) → Fin n → ℝ :=
      fun g b i ↦ δ₀ i + ∑ r : R, ((g r - g₀ r) ^ 2 + (b r - b₀ r) ^ 2)
    ContDiff ℝ 1 (fun gb : (R → ℝ) × (R → ℝ) ↦ δTilde gb.1 gb.2) ∧
      δTilde g₀ b₀ = δ₀ ∧
      (∀ g b, unreducedKappa A bp vV pSpec qSpec vP₀ (δTilde g b) g₀ b₀ = 0) ∧
      (∀ g b, (g, b) ≠ (g₀, b₀) → δTilde g b ≠ δ₀)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun W hW ↦ ?_, ?_⟩
  · have hcont : Continuous (fun θ : ℝ ↦ (vP₀, fun i : Fin n ↦ δ₀ i + θ)) :=
      continuous_const.prodMk (continuous_pi fun _ ↦ continuous_const.add continuous_id)
    have hpre : (fun θ : ℝ ↦ (vP₀, fun i : Fin n ↦ δ₀ i + θ)) ⁻¹' W ∈ nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hW)
    obtain ⟨ε, hε_pos, hε_mem⟩ := Metric.mem_nhds_iff.mp hpre
    have hball : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]
      linarith
    refine ⟨(vP₀, fun i ↦ δ₀ i + ε / 2), hε_mem hball, ?_, ?_⟩
    · intro heq
      have h0 := congrFun (Prod.ext_iff.mp heq).2 i₀
      linarith
    · rw [erratum_unreducedKappa_phase_shift_invariant, hsol]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [contDiff_pi]
      intro i
      exact (contDiff_const.add (contDiff_sqParamDist g₀ b₀)).of_le (by decide)
    · ext i
      simp
    · intro g b
      rw [erratum_unreducedKappa_phase_shift_invariant, hsol]
    · intro g b hne heq
      have hpos := sqParamDist_pos_of_ne hne
      have h0 := congrFun heq i₀
      linarith

/-- Any $C^1$ local solution branch `(vPSol, δSol)` of `unreducedKappa = 0` on a neighborhood `U`
of `(g₀, b₀)` is non-unique when `n ≥ 1`: adding `∑ r, ((g r - g₀ r)^2 + (b r - b₀ r)^2)` to
`δSol` yields a distinct $C^1$ solution branch agreeing at `(g₀, b₀)`. -/
theorem erratum_unreducedKappa_solution_branch_not_unique
    {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] (hn : 1 ≤ n)
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (pSpec : Fin n → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (g₀ b₀ : R → ℝ) (U : Set ((R → ℝ) × (R → ℝ)))
    (vPSol : (R → ℝ) → (R → ℝ) → Fin bp.pSet.card → ℝ)
    (δSol : (R → ℝ) → (R → ℝ) → Fin n → ℝ)
    (hDiff : ContDiffAt ℝ 1
      (fun gb : (R → ℝ) × (R → ℝ) ↦ (vPSol gb.1 gb.2, δSol gb.1 gb.2)) (g₀, b₀))
    (hSol : ∀ gb ∈ U, unreducedKappa A bp vV pSpec qSpec (vPSol gb.1 gb.2) (δSol gb.1 gb.2)
      gb.1 gb.2 = 0) :
    let δBranch : (R → ℝ) → (R → ℝ) → Fin n → ℝ :=
      fun g b i ↦ δSol g b i + ∑ r : R, ((g r - g₀ r) ^ 2 + (b r - b₀ r) ^ 2)
    ContDiffAt ℝ 1
      (fun gb : (R → ℝ) × (R → ℝ) ↦ (vPSol gb.1 gb.2, δBranch gb.1 gb.2)) (g₀, b₀) ∧
      δBranch g₀ b₀ = δSol g₀ b₀ ∧
      (∀ gb ∈ U, unreducedKappa A bp vV pSpec qSpec (vPSol gb.1 gb.2) (δBranch gb.1 gb.2)
        gb.1 gb.2 = 0) ∧
      (∀ g b, (g, b) ≠ (g₀, b₀) → δBranch g b ≠ δSol g b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hDiff.fst.prodMk ?_
    rw [contDiffAt_pi]
    intro i
    have hi : ContDiffAt ℝ 1 (fun gb : (R → ℝ) × (R → ℝ) ↦ δSol gb.1 gb.2 i) (g₀, b₀) :=
      (contDiffAt_pi.mp hDiff.snd) i
    exact hi.add ((contDiff_sqParamDist g₀ b₀).contDiffAt.of_le (by decide))
  · ext i
    simp
  · intro gb hgb
    rw [erratum_unreducedKappa_phase_shift_invariant, hSol gb hgb]
  · intro g b hne heq
    have hpos := sqParamDist_pos_of_ne hne
    have h0 := congrFun heq ⟨0, hn⟩
    linarith

/-- For `n ≥ 1`, any Fréchet derivative of `fun (vP, δ) ↦ unreducedKappa ... vP δ g₀ b₀` maps
`(0, fun _ ↦ 1) ≠ 0` to `0`, so the unreduced state Jacobian is never invertible. -/
theorem erratum_unreducedKappa_fderiv_singular
    {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] (hn : 1 ≤ n)
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (pSpec : Fin n → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP₀ : Fin bp.pSet.card → ℝ) (δ₀ : Fin n → ℝ) (g₀ b₀ : R → ℝ)
    {F' : (Fin bp.pSet.card → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin (n + bp.pSet.card) → ℝ)}
    (hF' : HasFDerivAt
      (fun x : (Fin bp.pSet.card → ℝ) × (Fin n → ℝ) ↦
        unreducedKappa A bp vV pSpec qSpec x.1 x.2 g₀ b₀)
      F' (vP₀, δ₀)) :
    ((0 : Fin bp.pSet.card → ℝ), (fun _ : Fin n ↦ (1 : ℝ))) ≠ 0 ∧
      F' ((0 : Fin bp.pSet.card → ℝ), (fun _ : Fin n ↦ (1 : ℝ))) = 0 ∧
      ¬ F'.IsInvertible := by
  have hne : ((0 : Fin bp.pSet.card → ℝ), (fun _ : Fin n ↦ (1 : ℝ))) ≠ 0 := by
    intro h
    have h0 := congrFun (Prod.ext_iff.mp h).2 ⟨0, hn⟩
    norm_num at h0
  have hcurve : HasDerivAt (fun t : ℝ ↦ (vP₀, fun i : Fin n ↦ δ₀ i + t))
      ((0 : Fin bp.pSet.card → ℝ), (fun _ : Fin n ↦ (1 : ℝ))) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) vP₀) ?_
    rw [hasDerivAt_pi]
    intro i
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (δ₀ i)
  have hF'0 : HasFDerivAt
      (fun x : (Fin bp.pSet.card → ℝ) × (Fin n → ℝ) ↦
        unreducedKappa A bp vV pSpec qSpec x.1 x.2 g₀ b₀)
      F' (vP₀, fun i : Fin n ↦ δ₀ i + (0 : ℝ)) := by
    simpa using hF'
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ unreducedKappa A bp vV pSpec qSpec vP₀ (fun i ↦ δ₀ i + t) g₀ b₀)
      (F' ((0 : Fin bp.pSet.card → ℝ), (fun _ : Fin n ↦ (1 : ℝ)))) 0 := by
    exact hF'0.comp_hasDerivAt 0 hcurve
  have hconst : HasDerivAt
      (fun t : ℝ ↦ unreducedKappa A bp vV pSpec qSpec vP₀ (fun i ↦ δ₀ i + t) g₀ b₀)
      0 0 := by
    have hfun :
        (fun t : ℝ ↦ unreducedKappa A bp vV pSpec qSpec vP₀ (fun i ↦ δ₀ i + t) g₀ b₀) =
          fun _ : ℝ ↦ unreducedKappa A bp vV pSpec qSpec vP₀ δ₀ g₀ b₀ :=
      funext fun t ↦
        erratum_unreducedKappa_phase_shift_invariant A bp vV pSpec qSpec vP₀ δ₀ g₀ b₀ t
    rw [hfun]
    exact hasDerivAt_const 0 _
  have hker : F' ((0 : Fin bp.pSet.card → ℝ), (fun _ : Fin n ↦ (1 : ℝ))) = 0 :=
    hcomp.unique hconst
  refine ⟨hne, hker, fun hinv ↦ hne ?_⟩
  obtain ⟨e, rfl⟩ := hinv
  exact e.injective (hker.trans e.map_zero.symm)

end UnreducedMismatchAndErratum

/-! ### 3. Slack-Reduced Power-Flow Mismatch and Jacobians -/

section SlackReducedDefs

/-- Packs non-slack bus angles `δRed` and PQ voltage magnitudes `vP` into a single reduced state
vector `Fin ((n - 1) + bp.pSet.card) → ℝ` matching the block column ordering `[δ, v_P]`. -/
def packReducedState {n : ℕ} (bp : BusPartition n)
    (δRed : Fin (n - 1) → ℝ) (vP : Fin bp.pSet.card → ℝ) :
    Fin ((n - 1) + bp.pSet.card) → ℝ :=
  Sum.elim δRed vP ∘ finSumFinEquiv.symm

theorem packReducedState_def {n : ℕ} (bp : BusPartition n)
    (δRed : Fin (n - 1) → ℝ) (vP : Fin bp.pSet.card → ℝ) :
    packReducedState bp δRed vP = Sum.elim δRed vP ∘ finSumFinEquiv.symm := by rfl

@[simp, grind =]
theorem packReducedState_apply {n : ℕ} (bp : BusPartition n)
    (δRed : Fin (n - 1) → ℝ) (vP : Fin bp.pSet.card → ℝ)
    (k : Fin ((n - 1) + bp.pSet.card)) :
    packReducedState bp δRed vP k = Sum.elim δRed vP (finSumFinEquiv.symm k) := by rfl

/-- Extracts the non-slack angle block `δRed` from a packed reduced state vector. -/
def unpackAngleState {n : ℕ} (bp : BusPartition n)
    (s : Fin ((n - 1) + bp.pSet.card) → ℝ) : Fin (n - 1) → ℝ :=
  fun i ↦ s (finSumFinEquiv (Sum.inl i))

theorem unpackAngleState_def {n : ℕ} (bp : BusPartition n)
    (s : Fin ((n - 1) + bp.pSet.card) → ℝ) :
    unpackAngleState bp s = fun i ↦ s (finSumFinEquiv (Sum.inl i)) := by rfl

@[simp, grind =]
theorem unpackAngleState_apply {n : ℕ} (bp : BusPartition n)
    (s : Fin ((n - 1) + bp.pSet.card) → ℝ) (i : Fin (n - 1)) :
    unpackAngleState bp s i = s (finSumFinEquiv (Sum.inl i)) := by rfl

/-- Extracts the PQ voltage-magnitude block `vP` from a packed reduced state vector. -/
def unpackMagState {n : ℕ} (bp : BusPartition n)
    (s : Fin ((n - 1) + bp.pSet.card) → ℝ) : Fin bp.pSet.card → ℝ :=
  fun j ↦ s (finSumFinEquiv (Sum.inr j))

theorem unpackMagState_def {n : ℕ} (bp : BusPartition n)
    (s : Fin ((n - 1) + bp.pSet.card) → ℝ) :
    unpackMagState bp s = fun j ↦ s (finSumFinEquiv (Sum.inr j)) := by rfl

@[simp, grind =]
theorem unpackMagState_apply {n : ℕ} (bp : BusPartition n)
    (s : Fin ((n - 1) + bp.pSet.card) → ℝ) (j : Fin bp.pSet.card) :
    unpackMagState bp s j = s (finSumFinEquiv (Sum.inr j)) := by rfl

@[simp]
theorem unpackAngleState_packReducedState {n : ℕ} (bp : BusPartition n)
    (δRed : Fin (n - 1) → ℝ) (vP : Fin bp.pSet.card → ℝ) :
    unpackAngleState bp (packReducedState bp δRed vP) = δRed := by
  ext i; simp

@[simp]
theorem unpackMagState_packReducedState {n : ℕ} (bp : BusPartition n)
    (δRed : Fin (n - 1) → ℝ) (vP : Fin bp.pSet.card → ℝ) :
    unpackMagState bp (packReducedState bp δRed vP) = vP := by
  ext j; simp

@[simp]
theorem packReducedState_unpack {n : ℕ} (bp : BusPartition n)
    (s : Fin ((n - 1) + bp.pSet.card) → ℝ) :
    packReducedState bp (unpackAngleState bp s) (unpackMagState bp s) = s := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp

/-- Slack-reduced power-flow mismatch map `\kappa_{\mathrm{red}} \in \mathbb{R}^{(n-1) + |P|}`
fixing slack angle `δSlack` at `bp.slack` and retaining the `n - 1` non-slack active power
equations together with the `|P|` PQ reactive power equations. -/
noncomputable def reducedKappa {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ) :
    Fin ((n - 1) + bp.pSet.card) → ℝ :=
  let x := ElectricalNetwork.polarVoltage
    (assembleVoltageMag bp vP vV) (assembleAngle bp δSlack δRed)
  let sConj := ElectricalNetwork.powerFlowMatrix A x *ᵥ complexWeightOfReal g b
  fun k ↦ match finSumFinEquiv.symm k with
    | Sum.inl i => (sConj (bp.nonSlackOrder i).1).re - pSpec i
    | Sum.inr j => (sConj (bp.pOrder j).1).im + qSpec j

theorem reducedKappa_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ) :
    reducedKappa A bp vV δSlack pSpec qSpec vP δRed g b =
      let x := ElectricalNetwork.polarVoltage
        (assembleVoltageMag bp vP vV) (assembleAngle bp δSlack δRed)
      let sConj := ElectricalNetwork.powerFlowMatrix A x *ᵥ complexWeightOfReal g b
      fun k ↦ match finSumFinEquiv.symm k with
        | Sum.inl i => (sConj (bp.nonSlackOrder i).1).re - pSpec i
        | Sum.inr j => (sConj (bp.pOrder j).1).im + qSpec j := by rfl

theorem reducedKappa_apply_inl {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ)
    (i : Fin (n - 1)) :
    reducedKappa A bp vV δSlack pSpec qSpec vP δRed g b (finSumFinEquiv (Sum.inl i)) =
      ((ElectricalNetwork.powerFlowMatrix A
        (ElectricalNetwork.polarVoltage
          (assembleVoltageMag bp vP vV) (assembleAngle bp δSlack δRed)) *ᵥ
        complexWeightOfReal g b) (bp.nonSlackOrder i).1).re - pSpec i := by
  rw [reducedKappa_def]
  simp

theorem reducedKappa_apply_inr {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ)
    (j : Fin bp.pSet.card) :
    reducedKappa A bp vV δSlack pSpec qSpec vP δRed g b (finSumFinEquiv (Sum.inr j)) =
      ((ElectricalNetwork.powerFlowMatrix A
        (ElectricalNetwork.polarVoltage
          (assembleVoltageMag bp vP vV) (assembleAngle bp δSlack δRed)) *ᵥ
        complexWeightOfReal g b) (bp.pOrder j).1).im + qSpec j := by
  rw [reducedKappa_def]
  simp

/-- Uncurried product-domain form `(p, s) ↦ reducedKappa ...` on
`((R ⊕ R → ℝ) × (Fin ((n - 1) + bp.pSet.card) → ℝ))` with parameter vector `p = Sum.elim g b`
and state vector `s = packReducedState bp δRed vP`. -/
noncomputable def reducedKappaProd {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (q : (R ⊕ R → ℝ) × (Fin ((n - 1) + bp.pSet.card) → ℝ)) :
    Fin ((n - 1) + bp.pSet.card) → ℝ :=
  reducedKappa A bp vV δSlack pSpec qSpec
    (unpackMagState bp q.2) (unpackAngleState bp q.2)
    (fun r ↦ q.1 (Sum.inl r)) (fun r ↦ q.1 (Sum.inr r))

theorem reducedKappaProd_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ) :
    reducedKappaProd A bp vV δSlack pSpec qSpec = fun q ↦
      reducedKappa A bp vV δSlack pSpec qSpec
        (unpackMagState bp q.2) (unpackAngleState bp q.2)
        (fun r ↦ q.1 (Sum.inl r)) (fun r ↦ q.1 (Sum.inr r)) := by rfl

@[simp, grind =]
theorem reducedKappaProd_apply {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (p : R ⊕ R → ℝ) (s : Fin ((n - 1) + bp.pSet.card) → ℝ) :
    reducedKappaProd A bp vV δSlack pSpec qSpec (p, s) =
      reducedKappa A bp vV δSlack pSpec qSpec
        (unpackMagState bp s) (unpackAngleState bp s)
        (fun r ↦ p (Sum.inl r)) (fun r ↦ p (Sum.inr r)) := by rfl

/-- Slack-reduced polar power-flow Jacobian matrix `J(v_P, δ_Red; g, b) = [∂κ/∂δ_Red  ∂κ/∂v_P]`. -/
noncomputable def stateJacobian {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ) :
    Matrix (Fin ((n - 1) + bp.pSet.card)) (Fin ((n - 1) + bp.pSet.card)) ℝ :=
  Matrix.of fun r c ↦
    fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
      (Sum.elim g b, packReducedState bp δRed vP) (0, Pi.single c 1) r

theorem stateJacobian_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ) :
    stateJacobian A bp vV δSlack pSpec qSpec vP δRed g b =
      Matrix.of fun r c ↦
        fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
          (Sum.elim g b, packReducedState bp δRed vP) (0, Pi.single c 1) r := by rfl

@[simp, grind =]
theorem stateJacobian_apply {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ)
    (r c : Fin ((n - 1) + bp.pSet.card)) :
    stateJacobian A bp vV δSlack pSpec qSpec vP δRed g b r c =
      fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
        (Sum.elim g b, packReducedState bp δRed vP) (0, Pi.single c 1) r := by rfl

/-- Admittance-parameter Jacobian matrix `[∂κ/∂g  ∂κ/∂b]` of `reducedKappa` at
`(vP, δRed; g, b)`. -/
noncomputable def paramJacobian {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ) :
    Matrix (Fin ((n - 1) + bp.pSet.card)) (R ⊕ R) ℝ :=
  Matrix.of fun r c ↦
    fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
      (Sum.elim g b, packReducedState bp δRed vP) (Pi.single c 1, 0) r

theorem paramJacobian_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ) :
    paramJacobian A bp vV δSlack pSpec qSpec vP δRed g b =
      Matrix.of fun r c ↦
        fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
          (Sum.elim g b, packReducedState bp δRed vP) (Pi.single c 1, 0) r := by rfl

@[simp, grind =]
theorem paramJacobian_apply {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ)
    (r : Fin ((n - 1) + bp.pSet.card)) (c : R ⊕ R) :
    paramJacobian A bp vV δSlack pSpec qSpec vP δRed g b r c =
      fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
        (Sum.elim g b, packReducedState bp δRed vP) (Pi.single c 1, 0) r := by rfl

/-- Assumption 1 (`assum:no-voltage-collapse`): nonsingularity of the slack-reduced polar power
flow Jacobian `stateJacobian` at the operating point `(vP, δRed; g, b)`. -/
def NoVoltageCollapse {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ) : Prop :=
  IsUnit (stateJacobian A bp vV δSlack pSpec qSpec vP δRed g b).det

theorem noVoltageCollapse_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ) :
    NoVoltageCollapse A bp vV δSlack pSpec qSpec vP δRed g b =
      IsUnit (stateJacobian A bp vV δSlack pSpec qSpec vP δRed g b).det := by rfl

@[simp, grind =]
theorem noVoltageCollapse_iff {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ) :
    NoVoltageCollapse A bp vV δSlack pSpec qSpec vP δRed g b ↔
      IsUnit (stateJacobian A bp vV δSlack pSpec qSpec vP δRed g b).det := by rfl

end SlackReducedDefs

end Papers.arxiv_2510_17071
