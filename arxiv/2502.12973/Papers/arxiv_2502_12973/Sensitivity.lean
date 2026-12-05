module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marino Kühne, Panagiotis D. Grontas, Giulia
   De Pasquale, Giuseppe Belgioioso, Florian Dörfler, John Lygeros, "Optimizing Social Network
   Interventions via Hypergradient-Based Recommender System Design", arXiv:2502.12973 (v1),
   https://arxiv.org/abs/2502.12973. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2502_12973.OpinionDynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Order.Bounds.Defs
import Mathlib.Topology.Algebra.Monoid

/-!
# Implicit Sensitivity Analysis and Equilibrium Backpropagation

This module formalizes Sections 2.2, 3.1, 3.2, and Appendix 6.1 of Kühne et al., *Optimizing
Social Network Interventions via Hypergradient-Based Recommender System Design*
(`arXiv:2502.12973v1`), building directly on `AdjointSensitivity` and
`Papers.«arxiv-2502.12973».OpinionDynamics`.

## Main definitions and results

* `Papers.«arxiv-2502.12973».IsSmoothObjective`,
  `Papers.«arxiv-2502.12973».IsAdmissibleConstraintSet`: Assumptions 2.2 and 2.3 on the upper-level
  objective $\varphi(w, y)$ and convex constraint set $\mathcal{W} \subseteq \mathcal{B}$.
* `Papers.«arxiv-2502.12973».bilevelFeasibleSet`,
  `Papers.«arxiv-2502.12973».reducedObjective`,
  `Papers.«arxiv-2502.12973».isMinOn_reducedObjective_iff_isMinOn_bilevel`: equivalence between the
  bilevel problem (3) and the reduced single-level problem (4).
* `Papers.«arxiv-2502.12973».fjResidual`, `Papers.«arxiv-2502.12973».fjJac1`,
  `Papers.«arxiv-2502.12973».fjJac2`, `Papers.«arxiv-2502.12973».continuous_fjJac1`,
  `Papers.«arxiv-2502.12973».continuous_fjJac2`: the equilibrium residual $F(w, y) = A(w) y - s$,
  its partial Jacobians $J_1 F(w, y)$ and $J_2 F(w, y) = A(w)$, and Lemma 6.1.
* `Papers.«arxiv-2502.12973».contDiffAt_eqOpinionReduced`,
  `Papers.«arxiv-2502.12973».coordJacobian_eqOpinionReduced`: Proposition 3.1 ($C^1$ regularity of
  $y^\star(w)$ and sensitivity Jacobian
  $Jy^\star(w) = -J_2 F(w, y^\star(w))^{-1} J_1 F(w, y^\star(w))$).
* `Papers.«arxiv-2502.12973».hypergrad`, `Papers.«arxiv-2502.12973».adjointVec`,
  `Papers.«arxiv-2502.12973».hypergrad_eq_chainRule`,
  `Papers.«arxiv-2502.12973».hypergrad_eq_adjoint`: hypergradient chain rule (6) and efficient
  adjoint backpropagation (8)–(9).
-/

namespace Papers.arxiv_2502_12973

public section

open Matrix Finset Filter Topology
open scoped BigOperators ContDiff

section UpperLevelFormulation

/-- **Assumption 2.2**: the upper-level cost function $\varphi(w, y)$ is continuously
differentiable in both arguments. -/
@[expose] def IsSmoothObjective {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry φ)

theorem isSmoothObjective_def {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) :
    IsSmoothObjective φ = ContDiff ℝ 1 (Function.uncurry φ) :=
  rfl

@[simp, grind =]
theorem isSmoothObjective_iff {n : ℕ} {φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ} :
    IsSmoothObjective φ ↔ ContDiff ℝ 1 (Function.uncurry φ) :=
  Iff.rfl

theorem IsSmoothObjective.differentiableAt {n : ℕ} {φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ}
    (hφ : IsSmoothObjective φ) (w : OffDiag n → ℝ) (y : Fin n → ℝ) :
    DifferentiableAt ℝ (Function.uncurry φ) (w, y) :=
  hφ.differentiable one_ne_zero (w, y)

/-- **Assumption 2.3**: the reduced constraint set
$\mathcal{W} \subseteq \mathcal{B}_{\mathrm{red}}$ is non-empty, closed, and convex. -/
@[expose] def IsAdmissibleConstraintSet (n : ℕ) (W : Set (OffDiag n → ℝ)) : Prop :=
  W.Nonempty ∧ IsClosed W ∧ Convex ℝ W ∧ W ⊆ reducedWeightDomain n

theorem isAdmissibleConstraintSet_def (n : ℕ) (W : Set (OffDiag n → ℝ)) :
    IsAdmissibleConstraintSet n W =
      (W.Nonempty ∧ IsClosed W ∧ Convex ℝ W ∧ W ⊆ reducedWeightDomain n) :=
  rfl

@[simp, grind =]
theorem isAdmissibleConstraintSet_iff {n : ℕ} {W : Set (OffDiag n → ℝ)} :
    IsAdmissibleConstraintSet n W ↔
      W.Nonempty ∧ IsClosed W ∧ Convex ℝ W ∧ W ⊆ reducedWeightDomain n :=
  Iff.rfl

theorem IsAdmissibleConstraintSet.nonempty {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) : W.Nonempty := hW.1

theorem IsAdmissibleConstraintSet.isClosed {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) : IsClosed W := hW.2.1

theorem IsAdmissibleConstraintSet.convex {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) : Convex ℝ W := hW.2.2.1

theorem IsAdmissibleConstraintSet.subset_reducedWeightDomain {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) : W ⊆ reducedWeightDomain n := hW.2.2.2

/-- Feasible set $\{(w, y) \mid A(w) y = s,\; w \in \mathcal{W}\}$ of the bilevel problem (3). -/
@[expose] def bilevelFeasibleSet {n : ℕ} (W : Set (OffDiag n → ℝ)) (s : Fin n → ℝ) :
    Set ((OffDiag n → ℝ) × (Fin n → ℝ)) :=
  {p | p.1 ∈ W ∧ fjMatrixReduced p.1 *ᵥ p.2 = s}

@[simp, grind =]
theorem mem_bilevelFeasibleSet_iff {n : ℕ} {W : Set (OffDiag n → ℝ)} {s : Fin n → ℝ}
    {p : (OffDiag n → ℝ) × (Fin n → ℝ)} :
    p ∈ bilevelFeasibleSet W s ↔ p.1 ∈ W ∧ fjMatrixReduced p.1 *ᵥ p.2 = s :=
  Iff.rfl

/-- Single-level reduced objective $\tilde{\varphi}(w) = \varphi(w, y^\star(w))$ from (4). -/
@[expose] noncomputable def reducedObjective {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (s : Fin n → ℝ) (w : OffDiag n → ℝ) : ℝ :=
  φ w (eqOpinionReduced w s)

theorem reducedObjective_def {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (s : Fin n → ℝ) (w : OffDiag n → ℝ) :
    reducedObjective φ s w = φ w (eqOpinionReduced w s) :=
  rfl

theorem mem_bilevelFeasibleSet_iff_eqOpinionReduced {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) (s : Fin n → ℝ) (w : OffDiag n → ℝ) (y : Fin n → ℝ) :
    (w, y) ∈ bilevelFeasibleSet W s ↔ w ∈ W ∧ y = eqOpinionReduced w s := by
  refine ⟨fun ⟨hw, hy⟩ => ⟨hw, eqOpinionReduced_unique (hW.subset_reducedWeightDomain hw) hy⟩, ?_⟩
  rintro ⟨hw, rfl⟩
  exact ⟨hw, fjMatrixReduced_mulVec_eqOpinionReduced (hW.subset_reducedWeightDomain hw) s⟩

/-- Equivalence between optimal solutions of the bilevel program (3) and the single-level
program (4) under Assumption 2.3. -/
theorem isMinOn_reducedObjective_iff_isMinOn_bilevel {n : ℕ}
    {φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) (s : Fin n → ℝ) {wstar : OffDiag n → ℝ} :
    IsMinOn (reducedObjective φ s) W wstar ↔
      IsMinOn (Function.uncurry φ) (bilevelFeasibleSet W s) (wstar, eqOpinionReduced wstar s) := by
  constructor
  · intro hmin p hp
    rcases (mem_bilevelFeasibleSet_iff_eqOpinionReduced hW s p.1 p.2).mp hp with ⟨hp1, hp2⟩
    have h1 : reducedObjective φ s wstar ≤ reducedObjective φ s p.1 := hmin hp1
    dsimp [reducedObjective, Function.uncurry] at h1 ⊢
    rw [hp2]
    exact h1
  · intro hmin w hw
    have hp : (w, eqOpinionReduced w s) ∈ bilevelFeasibleSet W s :=
      (mem_bilevelFeasibleSet_iff_eqOpinionReduced hW s w _).mpr ⟨hw, rfl⟩
    have h1 := hmin hp
    dsimp [reducedObjective, Function.uncurry] at h1 ⊢
    exact h1

end UpperLevelFormulation

section ResidualAndPartialJacobians

/-- Auxiliary equilibrium residual map $F(w, y) := A(w) y - s$ from Section 3.1 and (10). -/
@[expose] def fjResidual {n : ℕ} (s : Fin n → ℝ) (w : OffDiag n → ℝ) (y : Fin n → ℝ) :
    Fin n → ℝ :=
  fjMatrixReduced w *ᵥ y - s

theorem fjResidual_def {n : ℕ} (s : Fin n → ℝ) (w : OffDiag n → ℝ) (y : Fin n → ℝ) :
    fjResidual s w y = fjMatrixReduced w *ᵥ y - s :=
  rfl

/-- State-first argument order $(y, w) \mapsto F(w, y)$ for interfacing with
`AdjointSensitivity`. -/
@[expose] def fjResidualStateFirst {n : ℕ} (s : Fin n → ℝ) (y : Fin n → ℝ) (w : OffDiag n → ℝ) :
    Fin n → ℝ :=
  fjResidual s w y

theorem fjResidualStateFirst_def {n : ℕ} (s : Fin n → ℝ) (y : Fin n → ℝ) (w : OffDiag n → ℝ) :
    fjResidualStateFirst s y w = fjResidual s w y :=
  rfl

theorem fjResidual_apply {n : ℕ} (s : Fin n → ℝ) (w : OffDiag n → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    fjResidual s w y i =
      y i + ∑ j ∈ (Finset.univ.erase i).attach,
        w ⟨(i, j.1), (Finset.ne_of_mem_erase j.2).symm⟩ * (y i - y j.1) - s i := by
  rw [fjResidual_def, Pi.sub_apply, fjMatrixReduced_mulVec_apply]

/-- Explicit partial Jacobian $J_1 F(w, y) \in \mathbb{R}^{n \times m}$ from Equation (11), whose
$(i, (k, l))$-entry is $y_i - y_l$ when $k = i$ and $0$ otherwise. -/
@[expose] def fjJac1 {n : ℕ} (y : Fin n → ℝ) : Matrix (Fin n) (OffDiag n) ℝ :=
  Matrix.of fun i e => if e.1.1 = i then y i - y e.1.2 else 0

@[simp, grind =]
theorem fjJac1_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (e : OffDiag n) :
    fjJac1 y i e = if e.1.1 = i then y i - y e.1.2 else 0 :=
  rfl

/-- Partial Jacobian $J_2 F(w, y) = A(w) \in \mathbb{R}^{n \times n}$ from Section 3.1. -/
@[expose] def fjJac2 {n : ℕ} (w : OffDiag n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fjMatrixReduced w

theorem fjJac2_def {n : ℕ} (w : OffDiag n → ℝ) :
    fjJac2 w = fjMatrixReduced w :=
  rfl

@[simp, grind =]
theorem fjJac2_apply {n : ℕ} (w : OffDiag n → ℝ) (i j : Fin n) :
    fjJac2 w i j = fjMatrixReduced w i j :=
  rfl

/-- **Lemma 6.1**: $J_1 F(w, y)$ is continuous in $(w, y)$. -/
theorem continuous_fjJac1 (n : ℕ) :
    Continuous fun p : (OffDiag n → ℝ) × (Fin n → ℝ) => fjJac1 p.2 := by
  refine continuous_pi fun i => continuous_pi fun e => ?_
  by_cases h : e.1.1 = i
  · simp only [fjJac1_apply, h, ↓reduceIte]
    exact ((continuous_apply i).comp continuous_snd).sub
      ((continuous_apply e.1.2).comp continuous_snd)
  · simp only [fjJac1_apply, h, ↓reduceIte]
    exact continuous_const

/-- Continuity of $J_2 F(w, y) = A(w)$ in $(w, y)$ (Section 3.1). -/
theorem continuous_fjJac2 (n : ℕ) :
    Continuous fun p : (OffDiag n → ℝ) × (Fin n → ℝ) => fjJac2 p.1 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [fjJac2_apply, fjMatrixReduced_apply_diag]
    have hsum : Continuous fun p : (OffDiag n → ℝ) × (Fin n → ℝ) =>
        ∑ k : Fin n, embedWeights p.1 i k := by
      refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun a s ha ih => ?_
      simp only [Finset.sum_insert ha]
      by_cases hia : i = a
      · subst hia
        simpa [embedWeights_apply_diag] using ih
      · simp only [embedWeights_apply_ne _ hia]
        exact ((continuous_apply _).comp continuous_fst).add ih
    exact continuous_const.add hsum
  · simp only [fjJac2_apply, fjMatrixReduced_apply_ne _ hij]
    exact ((continuous_apply _).comp continuous_fst).neg

/-- Smoothness ($C^\omega$, hence $C^1$) of $(w, y) \mapsto F(w, y)$ on the entire space. -/
theorem contDiff_fjResidual {n : ℕ} (s : Fin n → ℝ) :
    ContDiff ℝ ω (Function.uncurry (fjResidual s)) := by
  rw [contDiff_pi]
  intro i
  have hcoord : (fun p : (OffDiag n → ℝ) × (Fin n → ℝ) => Function.uncurry (fjResidual s) p i) =
      fun p => p.2 i + ∑ j ∈ (Finset.univ.erase i).attach,
        p.1 ⟨(i, j.1), (Finset.ne_of_mem_erase j.2).symm⟩ * (p.2 i - p.2 j.1) - s i := by
    ext ⟨w, y⟩
    exact fjResidual_apply s w y i
  rw [hcoord]
  have hyi : ContDiff ℝ ω (fun p : (OffDiag n → ℝ) × (Fin n → ℝ) => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_snd
  refine (hyi.add (ContDiff.sum fun j _ => ?_)).sub contDiff_const
  have hwj : ContDiff ℝ ω (fun p : (OffDiag n → ℝ) × (Fin n → ℝ) =>
      p.1 ⟨(i, j.1), (Finset.ne_of_mem_erase j.2).symm⟩) :=
    (contDiff_apply ℝ (fun _ : OffDiag n => ℝ) _).comp contDiff_fst
  have hyj : ContDiff ℝ ω (fun p : (OffDiag n → ℝ) × (Fin n → ℝ) => p.2 j.1) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) j.1).comp contDiff_snd
  exact hwj.mul (hyi.sub hyj)

/-- Smoothness ($C^\omega$) of $(y, w) \mapsto F(w, y)$. -/
theorem contDiff_fjResidualStateFirst {n : ℕ} (s : Fin n → ℝ) :
    ContDiff ℝ ω (Function.uncurry (fjResidualStateFirst s)) := by
  have hcomp : Function.uncurry (fjResidualStateFirst s) =
      Function.uncurry (fjResidual s) ∘ fun p : (Fin n → ℝ) × (OffDiag n → ℝ) => (p.2, p.1) := by
    ext ⟨y, w⟩; rfl
  rw [hcomp]
  exact (contDiff_fjResidual s).comp (contDiff_snd.prodMk contDiff_fst)

/-- Identification of `AdjointSensitivity.partialJacX` of `fjResidualStateFirst` with
$J_2 F(w) = A(w)$. -/
theorem partialJacX_fjResidualStateFirst {n : ℕ} (s : Fin n → ℝ) (y : Fin n → ℝ)
    (w : OffDiag n → ℝ) :
    AdjointSensitivity.partialJacX (fjResidualStateFirst s) y w = fjJac2 w := by
  ext i j
  rw [AdjointSensitivity.partialJacX_apply]
  have hlin : (fun y' : Fin n → ℝ => fjResidualStateFirst s y' w i) =
      fun y' => (Matrix.mulVecLin (fjJac2 w) y') i - s i := by
    ext y'; rfl
  rw [hlin]
  have hd : HasFDerivAt (fun y' : Fin n → ℝ => (Matrix.mulVecLin (fjJac2 w) y') i - s i)
      (((ContinuousLinearMap.proj i).comp (Matrix.mulVecLin (fjJac2 w)).toContinuousLinearMap))
      y :=
    (((ContinuousLinearMap.proj i).comp
      (Matrix.mulVecLin (fjJac2 w)).toContinuousLinearMap).hasFDerivAt).sub_const (s i)
  rw [hd.fderiv]
  simp [ContinuousLinearMap.comp_apply]

/-- Identification of `AdjointSensitivity.partialJacU` of `fjResidualStateFirst` with $J_1 F(y)$
(Equation (11)). -/
theorem partialJacU_fjResidualStateFirst {n : ℕ} (s : Fin n → ℝ) (y : Fin n → ℝ)
    (w : OffDiag n → ℝ) :
    AdjointSensitivity.partialJacU (fjResidualStateFirst s) y w = fjJac1 y := by
  ext i e
  rw [AdjointSensitivity.partialJacU_apply]
  have hlin : (fun w' : OffDiag n → ℝ => fjResidualStateFirst s y w' i) =
      fun w' => (Matrix.mulVecLin (fjJac1 y) w') i + (y i - s i) := by
    ext w'
    rw [fjResidualStateFirst_def, fjResidual_apply]
    have hlhs : (Matrix.mulVecLin (fjJac1 y) w') i =
        ∑ j : Fin n, if h : i ≠ j then w' ⟨(i, j), h⟩ * (y i - y j) else 0 := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, fjJac1_apply]
      let g : Fin n × Fin n → ℝ := fun p =>
        if h : p.1 ≠ p.2 then (if p.1 = i then y i - y p.2 else 0) * w' ⟨p, h⟩ else 0
      have hsub1 : (∑ e' : OffDiag n, (if e'.1.1 = i then y i - y e'.1.2 else 0) * w' e') =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), g p := by
        have h1 : (∑ e' : OffDiag n, (if e'.1.1 = i then y i - y e'.1.2 else 0) * w' e') =
            ∑ e' : OffDiag n, g e'.1 := by
          refine Finset.sum_congr rfl fun e' _ => ?_
          simp [g, e'.2]
        rw [h1]
        exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2)
          (fun p => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))) g).symm
      have hsub2 : (∑ p : Fin n × Fin n, g p) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), g p := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : Fin n × Fin n => p.1 ≠ p.2) g]
        have hzero :
            (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 ≠ p.2), g p) = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          have hnot := (Finset.mem_filter.mp hp).2
          simp [g, hnot]
        rw [hzero, add_zero]
      rw [hsub1, ← hsub2, Fintype.sum_prod_type]
      have hrow : ∀ a : Fin n,
          (∑ b : Fin n, g (a, b)) =
            if a = i then
              ∑ b : Fin n, if h : i ≠ b then w' ⟨(i, b), h⟩ * (y i - y b) else 0
            else 0 := by
        intro a
        by_cases ha : a = i
        · subst ha
          simp only [↓reduceIte, g]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with h <;> ring
        · simp [ha, g]
      simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    have hrhs :
        (∑ j ∈ (Finset.univ.erase i).attach,
          w' ⟨(i, j.1), (Finset.ne_of_mem_erase j.2).symm⟩ * (y i - y j.1)) =
          ∑ j : Fin n, if h : i ≠ j then w' ⟨(i, j), h⟩ * (y i - y j) else 0 := by
      have hatt :
          (∑ j ∈ (Finset.univ.erase i).attach,
            w' ⟨(i, j.1), (Finset.ne_of_mem_erase j.2).symm⟩ * (y i - y j.1)) =
            ∑ j ∈ Finset.univ.erase i,
              if h : i ≠ j then w' ⟨(i, j), h⟩ * (y i - y j) else 0 := by
        rw [← Finset.sum_attach (Finset.univ.erase i)
          (fun j => if h : i ≠ j then w' ⟨(i, j), h⟩ * (y i - y j) else 0)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h : i ≠ j.1 := (Finset.ne_of_mem_erase j.2).symm
        simp [h]
      rw [hatt, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
      simp
    rw [hlhs, hrhs]
    ring
  rw [hlin]
  have hd : HasFDerivAt
      (fun w' : OffDiag n → ℝ => (Matrix.mulVecLin (fjJac1 y) w') i + (y i - s i))
      (((ContinuousLinearMap.proj i).comp (Matrix.mulVecLin (fjJac1 y)).toContinuousLinearMap))
      w :=
    (((ContinuousLinearMap.proj i).comp
      (Matrix.mulVecLin (fjJac1 y)).toContinuousLinearMap).hasFDerivAt).add_const (y i - s i)
  rw [hd.fderiv]
  simp [ContinuousLinearMap.comp_apply]

end ResidualAndPartialJacobians

section SensitivityAndBackpropagation

/-- The open locus of reduced weight vectors $w \in \mathbb{R}^m$ where $A(w)$ is invertible. -/
def invertibleReducedWeights (n : ℕ) : Set (OffDiag n → ℝ) :=
  {w | IsUnit (fjMatrixReduced w)}

theorem isOpen_invertibleReducedWeights (n : ℕ) : IsOpen (invertibleReducedWeights n) := by
  have heq : invertibleReducedWeights n = {w : OffDiag n → ℝ | (fjMatrixReduced w).det ≠ 0} := by
    ext w
    simp [invertibleReducedWeights, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [heq]
  have hmat : Continuous fun w : OffDiag n → ℝ => fjMatrixReduced w :=
    (continuous_fjJac2 n).comp (continuous_id.prodMk (continuous_const (y := (0 : Fin n → ℝ))))
  exact isOpen_ne.preimage (Continuous.matrix_det hmat)

theorem reducedWeightDomain_subset_invertibleReducedWeights (n : ℕ) :
    reducedWeightDomain n ⊆ invertibleReducedWeights n :=
  fun _ hw => isUnit_fjMatrixReduced_of_mem hw

theorem fjMatrixReduced_mulVec_eqOpinionReduced_of_isUnit {n : ℕ} {w : OffDiag n → ℝ}
    (hw : IsUnit (fjMatrixReduced w)) (s : Fin n → ℝ) :
    fjMatrixReduced w *ᵥ eqOpinionReduced w s = s := by
  have hdet : IsUnit (fjMatrixReduced w).det := (Matrix.isUnit_iff_isUnit_det _).mp hw
  rw [eqOpinionReduced_def, eqOpinion_def, ← fjMatrixReduced_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, one_mulVec]

theorem eqOpinionReduced_eq_of_isUnit {n : ℕ} {w : OffDiag n → ℝ}
    (hw : IsUnit (fjMatrixReduced w)) {s y : Fin n → ℝ} (hy : fjMatrixReduced w *ᵥ y = s) :
    y = eqOpinionReduced w s := by
  have hdet : IsUnit (fjMatrixReduced w).det := (Matrix.isUnit_iff_isUnit_det _).mp hw
  calc
    y = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y := (one_mulVec y).symm
    _ = ((fjMatrixReduced w)⁻¹ * fjMatrixReduced w) *ᵥ y := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (fjMatrixReduced w)⁻¹ *ᵥ (fjMatrixReduced w *ᵥ y) := (mulVec_mulVec _ _ _).symm
    _ = eqOpinionReduced w s := by
      rw [hy, eqOpinionReduced_def, eqOpinion_def, ← fjMatrixReduced_def]

theorem fjResidualStateFirst_eqOpinionReduced_of_isUnit {n : ℕ} {w : OffDiag n → ℝ}
    (hw : IsUnit (fjMatrixReduced w)) (s : Fin n → ℝ) :
    fjResidualStateFirst s (eqOpinionReduced w s) w = 0 := by
  rw [fjResidualStateFirst_def, fjResidual_def,
    fjMatrixReduced_mulVec_eqOpinionReduced_of_isUnit hw s, sub_self]

/-- **Proposition 3.1 (Smoothness of equilibrium mapping)**: for every
$w_0 \in \mathcal{B}_{\mathrm{red}}$ (and more generally on the open invertibility locus),
$w \mapsto y^\star(w)$ is continuously differentiable ($C^1$, in fact $C^\omega$) at $w_0$. -/
theorem contDiffAt_eqOpinionReduced_of_isUnit {n : ℕ} (s : Fin n → ℝ) {w₀ : OffDiag n → ℝ}
    (hw₀ : IsUnit (fjMatrixReduced w₀)) :
    ContDiffAt ℝ 1 (fun w => eqOpinionReduced w s) w₀ := by
  let chart := AdjointSensitivity.ImplicitStateChart.ofRegularZero
    isOpen_univ (contDiff_fjResidualStateFirst s).contDiffOn (by simp) (Set.mem_univ _)
    (fjResidualStateFirst_eqOpinionReduced_of_isUnit hw₀ s)
    (by rw [partialJacX_fjResidualStateFirst]; exact hw₀)
  have hdom : w₀ ∈ chart.domain :=
    AdjointSensitivity.ImplicitStateChart.mem_domain_ofRegularZero _ _ _ _ _ _
  have hev : chart.stateMap =ᶠ[𝓝 w₀] fun w => eqOpinionReduced w s := by
    have hnhds : chart.domain ∩ invertibleReducedWeights n ∈ 𝓝 w₀ :=
      Filter.inter_mem (chart.isOpen_domain.mem_nhds hdom)
        ((isOpen_invertibleReducedWeights n).mem_nhds hw₀)
    refine Filter.Eventually.mono hnhds fun w ⟨hw1, hw2⟩ => ?_
    have hres : fjMatrixReduced w *ᵥ chart.stateMap w = s :=
      sub_eq_zero.mp (chart.eq_zero w hw1)
    exact eqOpinionReduced_eq_of_isUnit hw2 hres
  exact ((chart.contDiffAt_stateMap hdom).of_le le_top).congr_of_eventuallyEq hev.symm

theorem contDiffAt_eqOpinionReduced {n : ℕ} (s : Fin n → ℝ) {w₀ : OffDiag n → ℝ}
    (hw₀ : w₀ ∈ reducedWeightDomain n) :
    ContDiffAt ℝ 1 (fun w => eqOpinionReduced w s) w₀ :=
  contDiffAt_eqOpinionReduced_of_isUnit s (isUnit_fjMatrixReduced_of_mem hw₀)

theorem differentiableAt_eqOpinionReduced {n : ℕ} (s : Fin n → ℝ) {w₀ : OffDiag n → ℝ}
    (hw₀ : w₀ ∈ reducedWeightDomain n) :
    DifferentiableAt ℝ (fun w => eqOpinionReduced w s) w₀ :=
  (contDiffAt_eqOpinionReduced s hw₀).differentiableAt one_ne_zero

/-- Explicit sensitivity matrix $Jy^\star(w) = -J_2 F(w, y^\star(w))^{-1} J_1 F(w, y^\star(w))$
from Equation (5). -/
@[expose] noncomputable def sensitivityMatrix {n : ℕ} (w : OffDiag n → ℝ) (s : Fin n → ℝ) :
    Matrix (Fin n) (OffDiag n) ℝ :=
  -(fjJac2 w)⁻¹ * fjJac1 (eqOpinionReduced w s)

theorem sensitivityMatrix_def {n : ℕ} (w : OffDiag n → ℝ) (s : Fin n → ℝ) :
    sensitivityMatrix w s = -(fjJac2 w)⁻¹ * fjJac1 (eqOpinionReduced w s) :=
  rfl

/-- **Proposition 3.1 (Sensitivity formula, Equation (5))**: at every
$w \in \mathcal{B}_{\mathrm{red}}$, the Jacobian matrix of $y^\star(\cdot)$ equals
$-J_2 F(w, y^\star(w))^{-1} J_1 F(w, y^\star(w))$. -/
theorem coordJacobian_eqOpinionReduced {n : ℕ} (s : Fin n → ℝ) {w : OffDiag n → ℝ}
    (hw : w ∈ reducedWeightDomain n) :
    AdjointSensitivity.coordJacobian (fun w' => eqOpinionReduced w' s) w =
      sensitivityMatrix w s := by
  have hunit : IsUnit (fjMatrixReduced w) := isUnit_fjMatrixReduced_of_mem hw
  have hev : ∀ᶠ w' in 𝓝 w, fjResidualStateFirst s (eqOpinionReduced w' s) w' = 0 :=
    Filter.Eventually.mono ((isOpen_invertibleReducedWeights n).mem_nhds hunit) fun w' hw' =>
      fjResidualStateFirst_eqOpinionReduced_of_isUnit hw' s
  have hdiff_g : DifferentiableAt ℝ (Function.uncurry (fjResidualStateFirst s))
      (eqOpinionReduced w s, w) :=
    (contDiff_fjResidualStateFirst s).differentiable (by decide) _
  have hdiff_y : DifferentiableAt ℝ (fun w' => eqOpinionReduced w' s) w :=
    differentiableAt_eqOpinionReduced s hw
  have hJ : IsUnit (AdjointSensitivity.partialJacX (fjResidualStateFirst s)
      (eqOpinionReduced w s) w) := by
    rw [partialJacX_fjResidualStateFirst]; exact hunit
  rw [AdjointSensitivity.coordJacobian_eq_sensitivityMatrix hev hdiff_g hdiff_y hJ,
    AdjointSensitivity.sensitivityMatrix_def, partialJacX_fjResidualStateFirst,
    partialJacU_fjResidualStateFirst, sensitivityMatrix_def]

/-- Partial gradient $\nabla_1 \varphi(w, y)$ with respect to the edge weights $w$. -/
noncomputable def partialGrad1 {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (w : OffDiag n → ℝ) (y : Fin n → ℝ) : OffDiag n → ℝ :=
  AdjointSensitivity.partialGradU (fun y' w' => φ w' y') y w

/-- Partial gradient $\nabla_2 \varphi(w, y)$ with respect to the equilibrium opinions $y$. -/
noncomputable def partialGrad2 {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (w : OffDiag n → ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  AdjointSensitivity.partialGradX (fun y' w' => φ w' y') y w

/-- Hypergradient $\nabla_w \varphi(w, y^\star(w))$ of the reduced upper-level objective (6). -/
@[expose] noncomputable def hypergrad {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (s : Fin n → ℝ) (w : OffDiag n → ℝ) : OffDiag n → ℝ :=
  AdjointSensitivity.coordGrad (reducedObjective φ s) w

theorem hypergrad_def {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (s : Fin n → ℝ) (w : OffDiag n → ℝ) :
    hypergrad φ s w = AdjointSensitivity.coordGrad (reducedObjective φ s) w :=
  rfl

/-- Adjoint state vector $v = (J_2 F(w, y^\star(w))^\top)^{-1} \nabla_2 \varphi(w, y^\star(w))$
solving the transposed linear system (9). -/
@[expose] noncomputable def adjointVec {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (s : Fin n → ℝ) (w : OffDiag n → ℝ) : Fin n → ℝ :=
  ((fjJac2 w)ᵀ)⁻¹ *ᵥ partialGrad2 φ w (eqOpinionReduced w s)

theorem adjointVec_def {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (s : Fin n → ℝ) (w : OffDiag n → ℝ) :
    adjointVec φ s w = ((fjJac2 w)ᵀ)⁻¹ *ᵥ partialGrad2 φ w (eqOpinionReduced w s) :=
  rfl

/-- **Adjoint Linear System (Equation (9))**: $v = \mathrm{adjointVec}\;\varphi\;s\;w$ solves
$J_2 F(w, y^\star(w))^\top v = \nabla_2 \varphi(w, y^\star(w))$. -/
theorem fjJac2_transpose_mulVec_adjointVec {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (s : Fin n → ℝ) {w : OffDiag n → ℝ} (hw : w ∈ reducedWeightDomain n) :
    (fjJac2 w)ᵀ *ᵥ adjointVec φ s w = partialGrad2 φ w (eqOpinionReduced w s) := by
  have hunit : IsUnit (fjJac2 w)ᵀ := isUnit_fjMatrixReduced_transpose_of_mem hw
  have hdet : IsUnit ((fjJac2 w)ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [adjointVec_def, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

/-- Uniqueness of the adjoint solution $v$ to Equation (9) for
$w \in \mathcal{B}_{\mathrm{red}}$. -/
theorem eq_adjointVec_iff {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (s : Fin n → ℝ) {w : OffDiag n → ℝ} (hw : w ∈ reducedWeightDomain n) (v : Fin n → ℝ) :
    v = adjointVec φ s w ↔ (fjJac2 w)ᵀ *ᵥ v = partialGrad2 φ w (eqOpinionReduced w s) := by
  refine ⟨fun h => h ▸ fjJac2_transpose_mulVec_adjointVec φ s hw, fun hv => ?_⟩
  have hunit : IsUnit (fjJac2 w)ᵀ := isUnit_fjMatrixReduced_transpose_of_mem hw
  have hdet : IsUnit ((fjJac2 w)ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  calc
    v = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := (one_mulVec v).symm
    _ = (((fjJac2 w)ᵀ)⁻¹ * (fjJac2 w)ᵀ) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = ((fjJac2 w)ᵀ)⁻¹ *ᵥ ((fjJac2 w)ᵀ *ᵥ v) := (mulVec_mulVec _ _ _).symm
    _ = adjointVec φ s w := by rw [hv, adjointVec_def]

/-- **Equilibrium Backpropagation Formula (Equation (8))**: under Assumptions 2.2 and 2.3,
$\nabla_w \varphi(w, y^\star(w)) =
\nabla_1 \varphi(w, y^\star(w)) - J_1 F(w, y^\star(w))^\top v$. -/
theorem hypergrad_eq_adjoint {n : ℕ} {φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ}
    (hφ : IsSmoothObjective φ) (s : Fin n → ℝ) {w : OffDiag n → ℝ}
    (hw : w ∈ reducedWeightDomain n) :
    hypergrad φ s w =
      partialGrad1 φ w (eqOpinionReduced w s) -
        (fjJac1 (eqOpinionReduced w s))ᵀ *ᵥ adjointVec φ s w := by
  have hev : ∀ᶠ w' in 𝓝 w, fjResidualStateFirst s (eqOpinionReduced w' s) w' = 0 :=
    Filter.Eventually.mono
      ((isOpen_invertibleReducedWeights n).mem_nhds (isUnit_fjMatrixReduced_of_mem hw))
      fun w' hw' => fjResidualStateFirst_eqOpinionReduced_of_isUnit hw' s
  have hdiff_c : DifferentiableAt ℝ (Function.uncurry fun y' w' => φ w' y')
      (eqOpinionReduced w s, w) := by
    have hcomp : (Function.uncurry fun y' w' => φ w' y') =
        Function.uncurry φ ∘ fun p : (Fin n → ℝ) × (OffDiag n → ℝ) => (p.2, p.1) := by
      ext ⟨y', w'⟩; rfl
    rw [hcomp]
    have hswap : DifferentiableAt ℝ
        (fun p : (Fin n → ℝ) × (OffDiag n → ℝ) => (p.2, p.1))
        (eqOpinionReduced w s, w) :=
      (differentiableAt_snd (𝕜 := ℝ)).prodMk (differentiableAt_fst (𝕜 := ℝ))
    exact (hφ.differentiableAt w (eqOpinionReduced w s)).comp (eqOpinionReduced w s, w) hswap
  have hdiff_g : DifferentiableAt ℝ (Function.uncurry (fjResidualStateFirst s))
      (eqOpinionReduced w s, w) :=
    (contDiff_fjResidualStateFirst s).differentiable (by decide) _
  have hdiff_y : DifferentiableAt ℝ (fun w' => eqOpinionReduced w' s) w :=
    differentiableAt_eqOpinionReduced s hw
  have hJ : IsUnit (AdjointSensitivity.partialJacX (fjResidualStateFirst s)
      (eqOpinionReduced w s) w) := by
    rw [partialJacX_fjResidualStateFirst]; exact isUnit_fjMatrixReduced_of_mem hw
  have hmain :=
    AdjointSensitivity.coordGrad_reduced_eq_firstOrderAdjoint hev hdiff_c hdiff_g hdiff_y hJ
  have hadj : AdjointSensitivity.firstOrderAdjoint (fun y' w' => φ w' y')
      (fjResidualStateFirst s) (eqOpinionReduced w s) w = -adjointVec φ s w := by
    rw [AdjointSensitivity.firstOrderAdjoint_def, partialJacX_fjResidualStateFirst,
      adjointVec_def, Matrix.neg_mulVec]
    rfl
  change AdjointSensitivity.coordGrad (fun w' => φ w' (eqOpinionReduced w' s)) w = _
  rw [hmain, partialJacU_fjResidualStateFirst, hadj, Matrix.mulVec_neg, sub_eq_add_neg]
  rfl

/-- **Hypergradient Chain Rule (Equation (6))**: under Assumptions 2.2 and 2.3,
$\nabla_w \varphi(w, y^\star(w)) =
\nabla_1 \varphi(w, y^\star(w)) + Jy^\star(w)^\top \nabla_2 \varphi(w, y^\star(w))$. -/
theorem hypergrad_eq_chainRule {n : ℕ} {φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ}
    (hφ : IsSmoothObjective φ) (s : Fin n → ℝ) {w : OffDiag n → ℝ}
    (hw : w ∈ reducedWeightDomain n) :
    hypergrad φ s w =
      partialGrad1 φ w (eqOpinionReduced w s) +
        (sensitivityMatrix w s)ᵀ *ᵥ partialGrad2 φ w (eqOpinionReduced w s) := by
  rw [hypergrad_eq_adjoint hφ s hw, sensitivityMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_neg, Matrix.transpose_nonsing_inv, Matrix.mul_neg, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, adjointVec_def, sub_eq_add_neg]

/-- Entrywise formula for the vector-Jacobian product
$(J_1 F(y)^\top v)_{(i, j)} = (y_i - y_j) v_i$ for each directed edge $e = (i, j)$ with
$i \neq j$. -/
theorem fjJac1_transpose_mulVec_apply {n : ℕ} (y : Fin n → ℝ) (v : Fin n → ℝ) (e : OffDiag n) :
    ((fjJac1 y)ᵀ *ᵥ v) e = (y e.1.1 - y e.1.2) * v e.1.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, fjJac1_apply]
  have hsingle : ∀ i : Fin n,
      (if e.1.1 = i then y i - y e.1.2 else 0) * v i =
        if i = e.1.1 then (y e.1.1 - y e.1.2) * v e.1.1 else 0 := by
    intro i
    by_cases h : i = e.1.1
    · subst h; simp
    · have h' : e.1.1 ≠ i := Ne.symm h
      simp [h, h']
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ]
  simp

end SensitivityAndBackpropagation

end

end Papers.arxiv_2502_12973
