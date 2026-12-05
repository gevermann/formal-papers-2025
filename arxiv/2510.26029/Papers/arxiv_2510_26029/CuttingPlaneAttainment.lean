module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lau, Filippo Pecci, Jesse D.
   Jenkins, "A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling to
   Generate Alternatives", arXiv:2510.26029, https://arxiv.org/abs/2510.26029v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26029.CuttingPlane

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Master Problem Attainment and Unconditional Cutting-Plane Guarantees

This module establishes polyhedral, compact, bounded convex polyhedral, and mixed-integer
attainment theorems for the Benders relaxed least-cost master problem and the approximated MGA
cutting-plane master problem, together with unconditional Algorithm 1 and Algorithm 2 step-or-stop
and finite cut-pool termination guarantees from Subsection 2.2 of Michael Lau, Filippo Pecci, and
Jesse D. Jenkins, *A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling
to Generate Alternatives* (`arXiv:2510.26029v1`). All proofs use standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Least-cost Benders master attainment & Algorithm 1 guarantees**:
  `exists_isLeastCostMasterOptimal_of_isConvexPolyhedron`,
  `exists_isLeastCostMasterOptimal_of_isCompact`,
  `exists_isLeastCostMasterOptimal_of_isBounded_isConvexPolyhedron`,
  `exists_isLeastCostMasterOptimal_mixedInt_of_isCompact`,
  `exists_isLeastCostMasterOptimal_mixedInt_of_isBounded_isConvexPolyhedron`,
  `exists_isLeastCostMasterOptimal_and_le_leastCostOptimalValue_of_isCompact`,
  `exists_isLeastCostMasterOptimal_and_le_leastCostOptimalValue_of_isBounded_isConvexPolyhedron`,
  `exists_iter_leastCost_eps_optimal_of_gap_le_of_isCompact`,
  `exists_iter_leastCost_eps_optimal_of_gap_le_of_isBounded_isConvexPolyhedron`,
  `exists_leastCost_benders_step_of_isCompact`,
  `exists_leastCost_benders_step_of_isBounded_isConvexPolyhedron`.
- **Approximated MGA master attainment & Algorithm 2 guarantees**:
  `exists_isApproxMGAOptimal_of_isConvexPolyhedron`,
  `exists_isApproxMGAOptimal_of_isCompact`,
  `exists_isApproxMGAOptimal_of_isBounded_isConvexPolyhedron`,
  `exists_isApproxMGAOptimal_of_isCompact_of_decomposed`,
  `exists_isApproxMGAOptimal_of_isBounded_isConvexPolyhedron_of_decomposed`,
  `exists_isApproxMGAOptimal_mixedInt_of_isCompact`,
  `exists_isApproxMGAOptimal_mixedInt_of_isBounded_isConvexPolyhedron`,
  `exists_isApproxMGAOptimal_and_le_decomposed_of_isCompact`,
  `exists_isApproxMGAOptimal_and_le_decomposed_of_isBounded_isConvexPolyhedron`,
  `exists_approxMGA_step_or_stop_of_isCompact`,
  `exists_approxMGA_step_or_stop_of_isBounded_isConvexPolyhedron`,
  `exists_approxMGA_step_or_stop_mixedInt_of_isCompact`,
  `exists_approxMGA_step_or_stop_mixedInt_of_isBounded_isConvexPolyhedron`,
  `exists_approxMGA_termination_of_isCompact_finite_pool`,
  `exists_approxMGA_termination_of_isBounded_isConvexPolyhedron_finite_pool`,
  `exists_approxMGA_termination_of_leastCost_of_isCompact_finite_pool`.

## Source correspondence

Corresponds to `Sections/Section2.tex` (`arXiv:2510.26029v1`,
Subsection 2.2 `\label{sec:BendersMGA}`):
- Problem (7) and Algorithm 1
  (`\label{alg:least_cost_benders}`, lines 54–97): `exists_isLeastCostMasterOptimal_of_*`,
  `exists_isLeastCostMasterOptimal_and_le_leastCostOptimalValue_of_*`,
  `exists_iter_leastCost_eps_optimal_of_gap_le_of_*`, `exists_leastCost_benders_step_of_*`.
- Problem (12) and Algorithm 2 (`\label{alg:cutting_plane}`,
  lines 139–176): `exists_isApproxMGAOptimal_of_*`,
  `exists_isApproxMGAOptimal_and_le_decomposed_of_*`, `exists_approxMGA_step_or_stop_of_*`,
  `exists_approxMGA_termination_of_*`.
- Two-stage mixed-integer investment relaxation (lines 73, 152, 164–168):
  `exists_isLeastCostMasterOptimal_mixedInt_of_*`, `exists_isApproxMGAOptimal_mixedInt_of_*`,
  `exists_approxMGA_step_or_stop_mixedInt_of_*`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_26029

open Optimization

/-! ### Master problem attainment and unconditional cutting-plane guarantees -/

section MasterAttainment

private lemma continuous_bendersAffineCut {n : Type*} [Fintype n] (x₀ lam₀ : n → ℝ) (v₀ : ℝ) :
    Continuous (bendersAffineCut x₀ lam₀ v₀) := by
  have hSum : ∀ s : Finset n, Continuous fun x : n → ℝ ↦ ∑ i ∈ s, (x i - x₀ i) * lam₀ i := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert a t ha ih =>
      have hEq : (fun x : n → ℝ ↦ ∑ i ∈ insert a t, (x i - x₀ i) * lam₀ i) =
          (fun x ↦ (x a - x₀ a) * lam₀ a) + fun x ↦ ∑ i ∈ t, (x i - x₀ i) * lam₀ i :=
        funext fun _ ↦ Finset.sum_insert ha
      exact hEq ▸ (((continuous_apply a).sub continuous_const).mul continuous_const).add ih
  have hEq : bendersAffineCut x₀ lam₀ v₀ =
      (fun _ ↦ v₀) + fun x : n → ℝ ↦ ∑ i : n, (x i - x₀ i) * lam₀ i := by
    ext x; simp [bendersAffineCut_apply, dotProduct]
  exact hEq ▸ continuous_const.add (hSum Finset.univ)

private lemma isClosed_mixedIntPoints {n : Type*} (I : Set n) : IsClosed (mixedIntPoints I) := by
  have hEq : mixedIntPoints I =
      ⋂ i ∈ I, (fun x : n → ℝ ↦ x i) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x; simp [mixedIntPoints_def, Set.mem_range]
  exact hEq ▸ isClosed_biInter fun i _ ↦
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply i)

private lemma isCompact_inter_mixedIntPoints {n : Type*} {X : Set (n → ℝ)} {I : Set n}
    (hX : IsCompact X) : IsCompact (X ∩ mixedIntPoints I) :=
  hX.inter_right (isClosed_mixedIntPoints I)

private lemma bendersAffineCut_le_iff_dotProduct {P n : Type*} [Fintype P] [Fintype n]
    [DecidableEq P] (x₀ lam₀ : n → ℝ) (v₀ : ℝ) (p : P) (x : n → ℝ) (θ : P → ℝ) :
    bendersAffineCut x₀ lam₀ v₀ x ≤ θ p ↔
      lam₀ ⬝ᵥ x + (-Pi.single p (1 : ℝ)) ⬝ᵥ θ ≤ x₀ ⬝ᵥ lam₀ - v₀ := by
  have hSub : (x - x₀) ⬝ᵥ lam₀ = lam₀ ⬝ᵥ x - x₀ ⬝ᵥ lam₀ := by
    rw [sub_dotProduct, dotProduct_comm x lam₀]
  have hSingle : (-Pi.single p (1 : ℝ)) ⬝ᵥ θ = -θ p := by
    rw [neg_dotProduct, single_dotProduct, one_mul]
  rw [bendersAffineCut_apply, hSub, hSingle]; constructor <;> intro h <;> linarith

private lemma isSubproblemLagrangeMultiplier_reanchor {P n m r : Type*} [Fintype n] [Fintype m]
    {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ} {b : P → r → ℝ}
    {Y : P → Set (m → ℝ)} {p : P} {x₀ x lam₀ : n → ℝ}
    (hValid : IsSubproblemLagrangeMultiplier d A B b Y p x₀ lam₀)
    (hTight : bendersAffineCut x₀ lam₀ (subproblemCost d A B b Y p x₀) x =
      subproblemCost d A B b Y p x) :
    IsSubproblemLagrangeMultiplier d A B b Y p x lam₀ ∧
      bendersAffineCut x₀ lam₀ (subproblemCost d A B b Y p x₀) =
        bendersAffineCut x lam₀ (subproblemCost d A B b Y p x) := by
  refine ⟨fun x' y' hFeas ↦ ?_, funext fun x' ↦ ?_⟩
  · have hM := hValid x' y' hFeas
    have hAdd : (x - x₀) ⬝ᵥ lam₀ + (x₀ - x') ⬝ᵥ lam₀ = (x - x') ⬝ᵥ lam₀ := by
      rw [← add_dotProduct]; congr 1; ext i
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [← hTight, bendersAffineCut_apply]; linarith
  · have hAdd : (x - x₀) ⬝ᵥ lam₀ + (x' - x) ⬝ᵥ lam₀ = (x' - x₀) ⬝ᵥ lam₀ := by
      rw [← add_dotProduct]; congr 1; ext i
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [← hTight, bendersAffineCut_apply, bendersAffineCut_apply, bendersAffineCut_apply]
    linarith

variable {P n m r ι : Type*} [Fintype P] [Fintype n] [Fintype m]
  {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {xIter : ι → n → ℝ} {lam : ι → P → n → ℝ} {I : Set n} {w : n → ℝ} {ε δMGA : ℝ}

/-- General polyhedral attainment for the Benders relaxed least-cost master problem. -/
theorem exists_isLeastCostMasterOptimal_of_isConvexPolyhedron [Finite ι]
    (hPolyX : TauCeti.IsConvexPolyhedron X)
    (hNe : (leastCostMasterFeasibleSet d A B b X Y xIter lam).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) ''
      leastCostMasterFeasibleSet d A B b X Y xIter lam)) :
    ∃ x θ, IsLeastCostMasterOptimal c d A B b X Y xIter lam x θ := by
  classical
  let a : P × ι → n → ℝ := fun pj ↦ lam pj.2 pj.1
  let β : P × ι → P → ℝ := fun pj ↦ -Pi.single pj.1 (1 : ℝ)
  let rhs : P × ι → ℝ := fun pj ↦
    xIter pj.2 ⬝ᵥ lam pj.2 pj.1 - subproblemCost d A B b Y pj.1 (xIter pj.2)
  have hSet : {xθ : (n → ℝ) × (P → ℝ) |
      xθ.1 ∈ X ∧ ∀ k : P × ι, a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k} =
      leastCostMasterFeasibleSet d A B b X Y xIter lam := by
    ext ⟨x, θ⟩; simp only [Set.mem_ofPred_eq, mem_leastCostMasterFeasibleSet_iff,
      isLeastCostMasterFeasible_iff, Prod.forall, a, β, rhs]
    exact and_congr_right' (forall_congr' fun p ↦ forall_congr' fun j ↦
      (bendersAffineCut_le_iff_dotProduct (xIter j) (lam j p) _ p x θ).symm)
  have hObj : (fun xθ : (n → ℝ) × (P → ℝ) ↦ c ⬝ᵥ xθ.1 + (fun _ ↦ (1 : ℝ)) ⬝ᵥ xθ.2) =
      fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2 := by
    ext ⟨x, θ⟩; simp [leastCostMasterObj_apply, dotProduct]
  obtain ⟨⟨x, θ⟩, hMem, hMin⟩ := Optimization.exists_isMinOn_prod_dotProduct_of_isConvexPolyhedron
    hPolyX a β rhs c (fun _ ↦ 1) (hSet.symm ▸ hNe) (hSet.symm ▸ hObj.symm ▸ hBdd)
  rw [hSet] at hMem; rw [hSet, hObj] at hMin
  exact ⟨x, θ, hMem, fun x' θ' h' ↦ hMin (show (x', θ') ∈ _ from h')⟩

/-- Compact attainment for the Benders relaxed least-cost master problem over a nonempty finite
cut-iterate index `ι`. -/
theorem exists_isLeastCostMasterOptimal_of_isCompact [Finite ι] [Nonempty ι]
    (hX : IsCompact X) (hNe : X.Nonempty) :
    ∃ x θ, IsLeastCostMasterOptimal c d A B b X Y xIter lam x θ := by
  let cut : P × ι → (n → ℝ) → ℝ := fun pj ↦
    bendersAffineCut (xIter pj.2) (lam pj.2 pj.1) (subproblemCost d A B b Y pj.1 (xIter pj.2))
  have hSet : {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : P × ι, cut k xθ.1 ≤ xθ.2 k.1} =
      leastCostMasterFeasibleSet d A B b X Y xIter lam := by
    ext ⟨x, θ⟩; simp [cut, Prod.forall]
  obtain ⟨⟨x, θ⟩, hMem, hMin⟩ :=
    Optimization.exists_isMinOn_prod_dotProduct_lowerCut_of_isCompact hX hNe c Prod.fst
      (fun p ↦ let ⟨j⟩ := ‹Nonempty ι›; ⟨(p, j), rfl⟩) cut
      (fun pj ↦ continuous_bendersAffineCut _ _ _)
  rw [hSet] at hMem hMin
  exact ⟨x, θ, hMem, fun x' θ' h' ↦ hMin (show (x', θ') ∈ _ from h')⟩

/-- Bounded convex polyhedral attainment for the Benders relaxed least-cost master problem. -/
theorem exists_isLeastCostMasterOptimal_of_isBounded_isConvexPolyhedron [Finite ι] [Nonempty ι]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X) (hNe : X.Nonempty) :
    ∃ x θ, IsLeastCostMasterOptimal c d A B b X Y xIter lam x θ :=
  exists_isLeastCostMasterOptimal_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hNe

/-- Mixed-integer compact attainment for the Benders relaxed least-cost master problem on
`X ∩ mixedIntPoints I`. -/
theorem exists_isLeastCostMasterOptimal_mixedInt_of_isCompact [Finite ι] [Nonempty ι]
    (hX : IsCompact X) (hNe : (X ∩ mixedIntPoints I).Nonempty) :
    ∃ x θ, IsLeastCostMasterOptimal c d A B b (X ∩ mixedIntPoints I) Y xIter lam x θ :=
  exists_isLeastCostMasterOptimal_of_isCompact (isCompact_inter_mixedIntPoints hX) hNe

/-- Mixed-integer bounded convex polyhedral attainment for the Benders relaxed least-cost master
problem on `X ∩ mixedIntPoints I`. -/
theorem exists_isLeastCostMasterOptimal_mixedInt_of_isBounded_isConvexPolyhedron
    [Finite ι] [Nonempty ι] (hPolyX : TauCeti.IsConvexPolyhedron X)
    (hBddX : Bornology.IsBounded X) (hNe : (X ∩ mixedIntPoints I).Nonempty) :
    ∃ x θ, IsLeastCostMasterOptimal c d A B b (X ∩ mixedIntPoints I) Y xIter lam x θ :=
  exists_isLeastCostMasterOptimal_mixedInt_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hNe

/-- Unconditional least-cost Benders lower-bound attainment on compact `X`: constructs a master
minimizer `(xHat, θHat)` achieving `leastCostBendersLB` and lower-bounding `leastCostOptimalValue`
and every least-cost feasible pair without an external boundedness assumption. -/
theorem exists_isLeastCostMasterOptimal_and_le_leastCostOptimalValue_of_isCompact
    [Finite ι] [Nonempty ι] (hX : IsCompact X)
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hNe : (leastCostFeasibleSet A B b X Y).Nonempty) :
    ∃ xHat θHat,
      IsLeastCostMasterOptimal c d A B b X Y xIter lam xHat θHat ∧
      leastCostMasterObj c xHat θHat = leastCostBendersLB c d A B b X Y xIter lam ∧
      leastCostBendersLB c d A B b X Y xIter lam ≤ leastCostOptimalValue c d A B b X Y ∧
      ∀ x y, IsLeastCostFeasible A B b X Y x y →
        leastCostMasterObj c xHat θHat ≤ leastCostObj c d x y := by
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hNe
  obtain ⟨xHat, θHat, hOpt⟩ := exists_isLeastCostMasterOptimal_of_isCompact
    (c := c) (d := d) (A := A) (B := B) (b := b) (Y := Y) (xIter := xIter) (lam := lam)
    hX ⟨x₀, hxy₀.mem_plan⟩
  have hBddMaster : BddBelow ((fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) ''
      leastCostMasterFeasibleSet d A B b X Y xIter lam) :=
    ⟨leastCostMasterObj c xHat θHat,
      by rintro _ ⟨⟨x', θ'⟩, h', rfl⟩; exact hOpt.leastCostMasterObj_le h'⟩
  exact ⟨xHat, θHat, hOpt, hOpt.leastCostMasterObj_eq_leastCostBendersLB,
    leastCostBendersLB_le_leastCostOptimalValue hLam ⟨(x₀, y₀), hxy₀⟩ hBddMaster,
    fun _ _ hF ↦ isLeastCostMasterOptimal_le_leastCostObj hLam hOpt hF⟩

/-- Unconditional least-cost Benders lower-bound attainment on bounded convex polyhedral `X`. -/
theorem exists_isLeastCostMasterOptimal_and_le_leastCostOptimalValue_of_isBounded_isConvexPolyhedron
    [Finite ι] [Nonempty ι] (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hNe : (leastCostFeasibleSet A B b X Y).Nonempty) :
    ∃ xHat θHat,
      IsLeastCostMasterOptimal c d A B b X Y xIter lam xHat θHat ∧
      leastCostMasterObj c xHat θHat = leastCostBendersLB c d A B b X Y xIter lam ∧
      leastCostBendersLB c d A B b X Y xIter lam ≤ leastCostOptimalValue c d A B b X Y ∧
      ∀ x y, IsLeastCostFeasible A B b X Y x y →
        leastCostMasterObj c xHat θHat ≤ leastCostObj c d x y :=
  exists_isLeastCostMasterOptimal_and_le_leastCostOptimalValue_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hLam hNe

/-- Unconditional Algorithm 1 relative-gap stopping theorem on compact `X`: constructs both the
attained master minimizer `(xHat, θHat)` achieving `leastCostBendersLB` and the `(1 + δLS)`-optimal
incumbent `(jStar, yStar)` without separate master or least-cost boundedness assumptions. -/
theorem exists_iter_leastCost_eps_optimal_of_gap_le_of_isCompact
    [Fintype ι] [Nonempty ι] [Finite r] {δLS : ℝ}
    (hX : IsCompact X) (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hxIter : ∀ j : ι, xIter j ∈ X)
    (hRec : ∀ (j : ι) (p : P), (subproblemFeasibleSet A B b Y p (xIter j)).Nonempty)
    (hBddSub : ∀ (j : ι) (p : P),
      BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p (xIter j)))
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hLBPos : 0 < leastCostBendersLB c d A B b X Y xIter lam) (hδ : 0 ≤ δLS)
    (hGap : (leastCostBendersUB c d A B b Y xIter - leastCostBendersLB c d A B b X Y xIter lam) /
      leastCostBendersLB c d A B b X Y xIter lam ≤ δLS) :
    ∃ (xHat : n → ℝ) (θHat : P → ℝ) (jStar : ι) (yStar : P → m → ℝ),
      IsLeastCostMasterOptimal c d A B b X Y xIter lam xHat θHat ∧
      leastCostMasterObj c xHat θHat = leastCostBendersLB c d A B b X Y xIter lam ∧
      IsLeastCostFeasible A B b X Y (xIter jStar) yStar ∧
      leastCostObj c d (xIter jStar) yStar = leastCostBendersUB c d A B b Y xIter ∧
      decomposedMGACost c d A B b Y (xIter jStar) = leastCostBendersUB c d A B b Y xIter ∧
      leastCostOptimalValue c d A B b X Y ≤ decomposedMGACost c d A B b Y (xIter jStar) ∧
      decomposedMGACost c d A B b Y (xIter jStar) ≤
        (1 + δLS) * leastCostOptimalValue c d A B b X Y := by
  let j₀ : ι := Classical.arbitrary ι
  obtain ⟨xHat, θHat, hOpt⟩ := exists_isLeastCostMasterOptimal_of_isCompact
    (c := c) (d := d) (A := A) (B := B) (b := b) (Y := Y) (xIter := xIter) (lam := lam)
    hX ⟨xIter j₀, hxIter j₀⟩
  have hBddMaster : BddBelow ((fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) ''
      leastCostMasterFeasibleSet d A B b X Y xIter lam) :=
    ⟨leastCostMasterObj c xHat θHat,
      by rintro _ ⟨⟨x', θ'⟩, h', rfl⟩; exact hOpt.leastCostMasterObj_le h'⟩
  have hBddLC :
      BddBelow ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y) :=
    ⟨leastCostMasterObj c xHat θHat, by
      rintro _ ⟨⟨x', y'⟩, h', rfl⟩; exact isLeastCostMasterOptimal_le_leastCostObj hLam hOpt h'⟩
  obtain ⟨jStar, yStar, hFeas, hObj, hDec, hLe, hEps⟩ :=
    exists_iter_leastCost_eps_optimal_of_gap_le hPoly hxIter hRec hBddSub hLam hBddLC hBddMaster
      hLBPos hδ hGap
  exact ⟨xHat, θHat, jStar, yStar, hOpt, hOpt.leastCostMasterObj_eq_leastCostBendersLB,
    hFeas, hObj, hDec, hLe, hEps⟩

/-- Unconditional Algorithm 1 relative-gap stopping theorem on bounded convex polyhedral `X`. -/
theorem exists_iter_leastCost_eps_optimal_of_gap_le_of_isBounded_isConvexPolyhedron
    [Fintype ι] [Nonempty ι] [Finite r] {δLS : ℝ}
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p)) (hxIter : ∀ j : ι, xIter j ∈ X)
    (hRec : ∀ (j : ι) (p : P), (subproblemFeasibleSet A B b Y p (xIter j)).Nonempty)
    (hBddSub : ∀ (j : ι) (p : P),
      BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p (xIter j)))
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hLBPos : 0 < leastCostBendersLB c d A B b X Y xIter lam) (hδ : 0 ≤ δLS)
    (hGap : (leastCostBendersUB c d A B b Y xIter - leastCostBendersLB c d A B b X Y xIter lam) /
      leastCostBendersLB c d A B b X Y xIter lam ≤ δLS) :
    ∃ (xHat : n → ℝ) (θHat : P → ℝ) (jStar : ι) (yStar : P → m → ℝ),
      IsLeastCostMasterOptimal c d A B b X Y xIter lam xHat θHat ∧
      leastCostMasterObj c xHat θHat = leastCostBendersLB c d A B b X Y xIter lam ∧
      IsLeastCostFeasible A B b X Y (xIter jStar) yStar ∧
      leastCostObj c d (xIter jStar) yStar = leastCostBendersUB c d A B b Y xIter ∧
      decomposedMGACost c d A B b Y (xIter jStar) = leastCostBendersUB c d A B b Y xIter ∧
      leastCostOptimalValue c d A B b X Y ≤ decomposedMGACost c d A B b Y (xIter jStar) ∧
      decomposedMGACost c d A B b Y (xIter jStar) ≤
        (1 + δLS) * leastCostOptimalValue c d A B b X Y :=
  exists_iter_leastCost_eps_optimal_of_gap_le_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX)
    hPoly hxIter hRec hBddSub hLam hLBPos hδ hGap

/-- Single least-cost Benders decomposition step on nonempty compact `X` with polyhedral
operational sets `Y p`: attains a master minimizer `(xNext, θNext)` achieving `leastCostBendersLB`
and constructs valid next subproblem Lagrangian multipliers `lamNext` at `xNext`. -/
theorem exists_leastCost_benders_step_of_isCompact [Finite ι] [Nonempty ι] [Finite r]
    (hX : IsCompact X) (hNe : X.Nonempty)
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p)) :
    ∃ (xNext : n → ℝ) (θNext : P → ℝ) (lamNext : P → n → ℝ),
      IsLeastCostMasterOptimal c d A B b X Y xIter lam xNext θNext ∧
      leastCostMasterObj c xNext θNext = leastCostBendersLB c d A B b X Y xIter lam ∧
      leastCostBendersLB c d A B b X Y xIter lam ≤ leastCostOptimalValue c d A B b X Y ∧
      leastCostMasterObj c xNext θNext ≤ decomposedMGACost c d A B b Y xNext ∧
      ∀ p : P, IsSubproblemLagrangeMultiplier d A B b Y p xNext (lamNext p) := by
  obtain ⟨x₀, hx₀⟩ := hNe
  choose y₀ hy₀ using fun p : P ↦
    exists_isSubproblemOptimal_of_polyhedron (hPoly p) (hRec x₀ hx₀ p) (hBddSub x₀ hx₀ p)
  have hNeLC : (leastCostFeasibleSet A B b X Y).Nonempty :=
    ⟨(x₀, y₀), isLeastCostFeasible_iff_forall_isSubproblemFeasible.mpr
      ⟨hx₀, fun p ↦ (hy₀ p).isSubproblemFeasible⟩⟩
  obtain ⟨xNext, θNext, hOpt, hEq, hLBLe, _⟩ :=
    exists_isLeastCostMasterOptimal_and_le_leastCostOptimalValue_of_isCompact (c := c)
      hX hLam hNeLC
  have hxNext : xNext ∈ X := hOpt.isLeastCostMasterFeasible.mem_plan
  choose lamNext hLamNext using fun p : P ↦
    exists_isSubproblemLagrangeMultiplier_of_polyhedron (hPoly p) (hRec xNext hxNext p)
      (hBddSub xNext hxNext p)
  have hCostLe : leastCostMasterObj c xNext θNext ≤ decomposedMGACost c d A B b Y xNext := by
    have hLe := hOpt.leastCostMasterObj_le
      (isLeastCostMasterFeasible_subproblemCost hLam hxNext (hRec xNext hxNext))
    rwa [leastCostMasterObj_apply c xNext (fun p ↦ subproblemCost d A B b Y p xNext),
      ← decomposedMGACost_apply] at hLe
  exact ⟨xNext, θNext, lamNext, hOpt, hEq, hLBLe, hCostLe, hLamNext⟩

/-- Single least-cost Benders decomposition step on nonempty bounded convex polyhedral `X` with
polyhedral operational sets `Y p`: attains a master minimizer `(xNext, θNext)` achieving
`leastCostBendersLB` and constructs valid next subproblem Lagrangian multipliers `lamNext` at
`xNext`. -/
theorem exists_leastCost_benders_step_of_isBounded_isConvexPolyhedron
    [Finite ι] [Nonempty ι] [Finite r]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X) (hNe : X.Nonempty)
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p)) :
    ∃ (xNext : n → ℝ) (θNext : P → ℝ) (lamNext : P → n → ℝ),
      IsLeastCostMasterOptimal c d A B b X Y xIter lam xNext θNext ∧
      leastCostMasterObj c xNext θNext = leastCostBendersLB c d A B b X Y xIter lam ∧
      leastCostBendersLB c d A B b X Y xIter lam ≤ leastCostOptimalValue c d A B b X Y ∧
      leastCostMasterObj c xNext θNext ≤ decomposedMGACost c d A B b Y xNext ∧
      ∀ p : P, IsSubproblemLagrangeMultiplier d A B b Y p xNext (lamNext p) :=
  exists_leastCost_benders_step_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hNe hPoly hRec hBddSub hLam

/-- General polyhedral attainment for the approximated MGA cutting-plane master problem. -/
theorem exists_isApproxMGAOptimal_of_isConvexPolyhedron [Finite ι]
    (hPolyX : TauCeti.IsConvexPolyhedron X)
    (hNe : (approxMGAFeasibleSet c d A B b X Y xIter lam ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) ''
      approxMGAFeasibleSet c d A B b X Y xIter lam ε)) :
    ∃ x θ, IsApproxMGAOptimal c d A B b X Y xIter lam w ε x θ := by
  classical
  let a : Unit ⊕ (P × ι) → n → ℝ := Sum.elim (fun _ ↦ c) (fun pj ↦ lam pj.2 pj.1)
  let β : Unit ⊕ (P × ι) → P → ℝ :=
    Sum.elim (fun _ _ ↦ (1 : ℝ)) (fun pj ↦ -Pi.single pj.1 (1 : ℝ))
  let rhs : Unit ⊕ (P × ι) → ℝ := Sum.elim (fun _ ↦ ε) fun pj ↦
    xIter pj.2 ⬝ᵥ lam pj.2 pj.1 - subproblemCost d A B b Y pj.1 (xIter pj.2)
  have hSet : {xθ : (n → ℝ) × (P → ℝ) |
      xθ.1 ∈ X ∧ ∀ k : Unit ⊕ (P × ι), a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k} =
      approxMGAFeasibleSet c d A B b X Y xIter lam ε := by
    ext ⟨x, θ⟩
    simp only [Set.mem_ofPred_eq, mem_approxMGAFeasibleSet_iff, isApproxMGAFeasible_iff_expanded,
      Sum.forall, Unique.forall_iff, Prod.forall, a, β, rhs, Sum.elim_inl, Sum.elim_inr]
    have hSum : (fun _ : P ↦ (1 : ℝ)) ⬝ᵥ θ = ∑ p : P, θ p := by simp [dotProduct]
    rw [hSum]
    constructor
    · rintro ⟨hx, hBudg, hCut⟩
      exact ⟨hBudg, hx, fun p j ↦
        (bendersAffineCut_le_iff_dotProduct (xIter j) (lam j p) _ p x θ).mpr (hCut p j)⟩
    · rintro ⟨hBudg, hx, hCut⟩
      exact ⟨hx, hBudg, fun p j ↦
        (bendersAffineCut_le_iff_dotProduct (xIter j) (lam j p) _ p x θ).mp (hCut p j)⟩
  have hObj : (fun xθ : (n → ℝ) × (P → ℝ) ↦ w ⬝ᵥ xθ.1 + (0 : P → ℝ) ⬝ᵥ xθ.2) =
      fun xθ ↦ mgaObj w xθ.1 := by ext ⟨x, θ⟩; simp [mgaObj_apply]
  obtain ⟨⟨x, θ⟩, hMem, hMin⟩ := Optimization.exists_isMinOn_prod_dotProduct_of_isConvexPolyhedron
    hPolyX a β rhs w 0 (hSet.symm ▸ hNe) (hSet.symm ▸ hObj.symm ▸ hBdd)
  rw [hSet] at hMem; rw [hSet, hObj] at hMin
  exact ⟨x, θ, hMem, fun x' θ' h' ↦ hMin (show (x', θ') ∈ _ from h')⟩

/-- Compact attainment for the approximated MGA cutting-plane master problem without requiring the
cut-iterate index `ι` to be nonempty. -/
theorem exists_isApproxMGAOptimal_of_isCompact [Finite ι]
    (hX : IsCompact X) (hNe : (approxMGAFeasibleSet c d A B b X Y xIter lam ε).Nonempty) :
    ∃ x θ, IsApproxMGAOptimal c d A B b X Y xIter lam w ε x θ := by
  let cut : P × ι → (n → ℝ) → ℝ := fun pj ↦
    bendersAffineCut (xIter pj.2) (lam pj.2 pj.1) (subproblemCost d A B b Y pj.1 (xIter pj.2))
  have hSet : {xθ : (n → ℝ) × (P → ℝ) |
      c ⬝ᵥ xθ.1 + ∑ p : P, xθ.2 p ≤ ε ∧ xθ.1 ∈ X ∧ ∀ k : P × ι, cut k xθ.1 ≤ xθ.2 k.1} =
      approxMGAFeasibleSet c d A B b X Y xIter lam ε := by
    ext ⟨x, θ⟩; simp [cut, Prod.forall]
  obtain ⟨⟨x, θ⟩, hMem, hMin⟩ := Optimization.exists_isMinOn_prod_budget_cut_of_isCompact
    hX c w ε Prod.fst cut (fun pj ↦ continuous_bendersAffineCut _ _ _) (hSet.symm ▸ hNe)
  rw [hSet] at hMem hMin
  exact ⟨x, θ, hMem, fun x' θ' h' ↦ hMin (show (x', θ') ∈ _ from h')⟩

/-- Bounded convex polyhedral attainment for the approximated MGA master problem. -/
theorem exists_isApproxMGAOptimal_of_isBounded_isConvexPolyhedron [Finite ι]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hNe : (approxMGAFeasibleSet c d A B b X Y xIter lam ε).Nonempty) :
    ∃ x θ, IsApproxMGAOptimal c d A B b X Y xIter lam w ε x θ :=
  exists_isApproxMGAOptimal_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hNe

/-- Compact attainment for the approximated MGA master problem deriving master feasibility from
valid cuts, operational recourse on `X`, and nonemptiness of `decomposedMGAFeasibleSet`. -/
theorem exists_isApproxMGAOptimal_of_isCompact_of_decomposed [Finite ι]
    (hX : IsCompact X)
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ x θ, IsApproxMGAOptimal c d A B b X Y xIter lam w ε x θ :=
  let ⟨x₀, hx₀⟩ := hNe
  exists_isApproxMGAOptimal_of_isCompact hX
    ⟨(x₀, fun p ↦ subproblemCost d A B b Y p x₀),
      isApproxMGAFeasible_of_isDecomposedMGAFeasible hLam (hRec x₀ hx₀.mem_plan) hx₀⟩

/-- Bounded convex polyhedral attainment for the approximated MGA master problem from decomposed
MGA feasibility. -/
theorem exists_isApproxMGAOptimal_of_isBounded_isConvexPolyhedron_of_decomposed [Finite ι]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ x θ, IsApproxMGAOptimal c d A B b X Y xIter lam w ε x θ :=
  exists_isApproxMGAOptimal_of_isCompact_of_decomposed
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hLam hRec hNe

/-- Mixed-integer compact attainment for the approximated MGA master problem on
`X ∩ mixedIntPoints I`. -/
theorem exists_isApproxMGAOptimal_mixedInt_of_isCompact [Finite ι] (hX : IsCompact X)
    (hNe : (approxMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y xIter lam ε).Nonempty) :
    ∃ x θ, IsApproxMGAOptimal c d A B b (X ∩ mixedIntPoints I) Y xIter lam w ε x θ :=
  exists_isApproxMGAOptimal_of_isCompact (isCompact_inter_mixedIntPoints hX) hNe

/-- Mixed-integer bounded convex polyhedral attainment for the approximated MGA master problem on
`X ∩ mixedIntPoints I`. -/
theorem exists_isApproxMGAOptimal_mixedInt_of_isBounded_isConvexPolyhedron [Finite ι]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hNe : (approxMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y xIter lam ε).Nonempty) :
    ∃ x θ, IsApproxMGAOptimal c d A B b (X ∩ mixedIntPoints I) Y xIter lam w ε x θ :=
  exists_isApproxMGAOptimal_mixedInt_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hNe

/-- Unconditional approximated MGA lower-bound attainment on compact `X`: constructs an optimal
master pair `(xHat, θHat)` achieving `approxMGAOptimalValue` and lower-bounding
`decomposedMGAOptimalValue`. -/
theorem exists_isApproxMGAOptimal_and_le_decomposed_of_isCompact [Finite ι] (hX : IsCompact X)
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ xHat θHat,
      IsApproxMGAOptimal c d A B b X Y xIter lam w ε xHat θHat ∧
      mgaObj w xHat = approxMGAOptimalValue c d A B b X Y xIter lam w ε ∧
      approxMGAOptimalValue c d A B b X Y xIter lam w ε ≤
        decomposedMGAOptimalValue c d A B b X Y w ε := by
  obtain ⟨xHat, θHat, hOpt⟩ :=
    exists_isApproxMGAOptimal_of_isCompact_of_decomposed (w := w) hX hLam hRec hNe
  have hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) ''
      approxMGAFeasibleSet c d A B b X Y xIter lam ε) :=
    ⟨mgaObj w xHat, by rintro _ ⟨⟨x', θ'⟩, h', rfl⟩; exact hOpt.mgaObj_le h'⟩
  exact ⟨xHat, θHat, hOpt, hOpt.mgaObj_eq_approxMGAOptimalValue,
    approxMGAOptimalValue_le_decomposedMGAOptimalValue hLam hRec hNe hBdd⟩

/-- Unconditional approximated MGA lower-bound attainment on bounded convex polyhedral `X`. -/
theorem exists_isApproxMGAOptimal_and_le_decomposed_of_isBounded_isConvexPolyhedron [Finite ι]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ xHat θHat,
      IsApproxMGAOptimal c d A B b X Y xIter lam w ε xHat θHat ∧
      mgaObj w xHat = approxMGAOptimalValue c d A B b X Y xIter lam w ε ∧
      approxMGAOptimalValue c d A B b X Y xIter lam w ε ≤
        decomposedMGAOptimalValue c d A B b X Y w ε :=
  exists_isApproxMGAOptimal_and_le_decomposed_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hLam hRec hNe

/-- Unconditional Algorithm 2 step-or-stop dichotomy on compact `X`: attains `(xHat, θHat)` solving
the approximated MGA master problem such that either the `δMGA`-approximate budget stopping
certificate holds (recovering exact `IsDecomposedMGAOptimal` when `δMGA = 0`), or there exist a
period `p` and valid subproblem multiplier `lamNew` at `xHat` strictly separating `(xHat, θHat)`. -/
theorem exists_approxMGA_step_or_stop_of_isCompact [Finite ι] [Finite r]
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA) (hX : IsCompact X)
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ xHat θHat,
      IsApproxMGAOptimal c d A B b X Y xIter lam w ε xHat θHat ∧
      ((decomposedMGACost c d A B b Y xHat ≤ ε * (1 + δMGA) ∧
        IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xHat ∧
        decomposedMGAFeasibleSet c d A B b X Y ε ⊆
          decomposedMGAFeasibleSet c d A B b X Y (ε * (1 + δMGA)) ∧
        (∀ x, IsDecomposedMGAFeasible c d A B b X Y ε x → mgaObj w xHat ≤ mgaObj w x) ∧
        (δMGA = 0 → IsDecomposedMGAOptimal c d A B b X Y w ε xHat)) ∨
      ∃ (p : P) (lamNew : n → ℝ),
        IsSubproblemLagrangeMultiplier d A B b Y p xHat lamNew ∧
        θHat p < bendersAffineCut xHat lamNew (subproblemCost d A B b Y p xHat) xHat) := by
  obtain ⟨xHat, θHat, hOpt⟩ :=
    exists_isApproxMGAOptimal_of_isCompact_of_decomposed (w := w) hX hLam hRec hNe
  refine ⟨xHat, θHat, hOpt, ?_⟩
  by_cases hStop : decomposedMGACost c d A B b Y xHat ≤ ε * (1 + δMGA)
  · obtain ⟨hFeas, hSub, hLe⟩ :=
      approx_stopping_certificate_of_isApproxMGAOptimal hε hδ hLam hRec hOpt hStop
    exact Or.inl ⟨hStop, hFeas, hSub, hLe, fun h0 ↦
      isDecomposedMGAOptimal_of_approx_stopping_zero hLam hRec hOpt (h0 ▸ hStop)⟩
  · obtain ⟨p, hp⟩ :=
      exists_strict_cut_violation_of_not_terminated hε hδ hOpt.isApproxMGAFeasible hStop
    have hxHat : xHat ∈ X := hOpt.isApproxMGAFeasible.mem_plan
    obtain ⟨lamNew, hLamNew⟩ := exists_isSubproblemLagrangeMultiplier_of_polyhedron (hPoly p)
      (hRec xHat hxHat p) (hBddSub xHat hxHat p)
    exact Or.inr ⟨p, lamNew, hLamNew, by rwa [bendersAffineCut_self]⟩

/-- Unconditional Algorithm 2 step-or-stop dichotomy on bounded convex polyhedral `X`. -/
theorem exists_approxMGA_step_or_stop_of_isBounded_isConvexPolyhedron [Finite ι] [Finite r]
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ xHat θHat,
      IsApproxMGAOptimal c d A B b X Y xIter lam w ε xHat θHat ∧
      ((decomposedMGACost c d A B b Y xHat ≤ ε * (1 + δMGA) ∧
        IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xHat ∧
        decomposedMGAFeasibleSet c d A B b X Y ε ⊆
          decomposedMGAFeasibleSet c d A B b X Y (ε * (1 + δMGA)) ∧
        (∀ x, IsDecomposedMGAFeasible c d A B b X Y ε x → mgaObj w xHat ≤ mgaObj w x) ∧
        (δMGA = 0 → IsDecomposedMGAOptimal c d A B b X Y w ε xHat)) ∨
      ∃ (p : P) (lamNew : n → ℝ),
        IsSubproblemLagrangeMultiplier d A B b Y p xHat lamNew ∧
        θHat p < bendersAffineCut xHat lamNew (subproblemCost d A B b Y p xHat) xHat) :=
  exists_approxMGA_step_or_stop_of_isCompact hε hδ
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hPoly hRec hBddSub hLam hNe

/-- Mixed-integer Algorithm 2 step-or-stop dichotomy on `X ∩ mixedIntPoints I` for compact `X`. -/
theorem exists_approxMGA_step_or_stop_mixedInt_of_isCompact [Finite ι] [Finite r]
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA) (hX : IsCompact X)
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hNe : (decomposedMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y ε).Nonempty) :
    ∃ xHat θHat,
      IsApproxMGAOptimal c d A B b (X ∩ mixedIntPoints I) Y xIter lam w ε xHat θHat ∧
      ((decomposedMGACost c d A B b Y xHat ≤ ε * (1 + δMGA) ∧
        IsDecomposedMGAFeasible c d A B b (X ∩ mixedIntPoints I) Y (ε * (1 + δMGA)) xHat ∧
        decomposedMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y ε ⊆
          decomposedMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y (ε * (1 + δMGA)) ∧
        (∀ x, IsDecomposedMGAFeasible c d A B b (X ∩ mixedIntPoints I) Y ε x →
          mgaObj w xHat ≤ mgaObj w x) ∧
        (δMGA = 0 → IsDecomposedMGAOptimal c d A B b (X ∩ mixedIntPoints I) Y w ε xHat)) ∨
      ∃ (p : P) (lamNew : n → ℝ),
        IsSubproblemLagrangeMultiplier d A B b Y p xHat lamNew ∧
        θHat p < bendersAffineCut xHat lamNew (subproblemCost d A B b Y p xHat) xHat) :=
  exists_approxMGA_step_or_stop_of_isCompact hε hδ (isCompact_inter_mixedIntPoints hX) hPoly
    (fun x hx ↦ hRec x hx.1) (fun x hx ↦ hBddSub x hx.1) hLam hNe

/-- Mixed-integer Algorithm 2 step-or-stop dichotomy on `X ∩ mixedIntPoints I` for bounded convex
polyhedral `X`. -/
theorem exists_approxMGA_step_or_stop_mixedInt_of_isBounded_isConvexPolyhedron
    [Finite ι] [Finite r] (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hNe : (decomposedMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y ε).Nonempty) :
    ∃ xHat θHat,
      IsApproxMGAOptimal c d A B b (X ∩ mixedIntPoints I) Y xIter lam w ε xHat θHat ∧
      ((decomposedMGACost c d A B b Y xHat ≤ ε * (1 + δMGA) ∧
        IsDecomposedMGAFeasible c d A B b (X ∩ mixedIntPoints I) Y (ε * (1 + δMGA)) xHat ∧
        decomposedMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y ε ⊆
          decomposedMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y (ε * (1 + δMGA)) ∧
        (∀ x, IsDecomposedMGAFeasible c d A B b (X ∩ mixedIntPoints I) Y ε x →
          mgaObj w xHat ≤ mgaObj w x) ∧
        (δMGA = 0 → IsDecomposedMGAOptimal c d A B b (X ∩ mixedIntPoints I) Y w ε xHat)) ∨
      ∃ (p : P) (lamNew : n → ℝ),
        IsSubproblemLagrangeMultiplier d A B b Y p xHat lamNew ∧
        θHat p < bendersAffineCut xHat lamNew (subproblemCost d A B b Y p xHat) xHat) :=
  exists_approxMGA_step_or_stop_mixedInt_of_isCompact hε hδ
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hPoly hRec hBddSub hLam hNe

/-- End-to-end finite cutting-plane execution and termination on compact `X` over a finite valid
covering cut pool `C`: recursively solves `IsApproxMGAOptimal` at each step, adds tight covering
cuts from `C`, and terminates at some `T ≤ C.ncard` with an attained `IsApproxMGAOptimal` pair
`(xT, θT)` over a `Fin T` cut family from `C` certifying the `δMGA`-approximate budget guarantee. -/
theorem exists_approxMGA_termination_of_isCompact_finite_pool
    {C : Set (P × (n → ℝ) × (n → ℝ))}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA) (hX : IsCompact X)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hC : C.Finite)
    (hCValid : ∀ g ∈ C, IsSubproblemLagrangeMultiplier d A B b Y g.1 g.2.1 g.2.2)
    (hCCover : ∀ x ∈ X, ∀ p : P, ∃ x₀ lam₀, (p, x₀, lam₀) ∈ C ∧
      bendersAffineCut x₀ lam₀ (subproblemCost d A B b Y p x₀) x =
        subproblemCost d A B b Y p x) :
    ∃ (T : ℕ) (xIter : Fin T → n → ℝ) (lam : Fin T → P → n → ℝ) (xT : n → ℝ) (θT : P → ℝ),
      T ≤ C.ncard ∧
      (∀ (j : Fin T) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p)) ∧
      (∀ (j : Fin T) (p : P), ∃ x₀, (p, x₀, lam j p) ∈ C ∧
        bendersAffineCut x₀ (lam j p) (subproblemCost d A B b Y p x₀) =
          bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j))) ∧
      IsApproxMGAOptimal c d A B b X Y xIter lam w ε xT θT ∧
      decomposedMGACost c d A B b Y xT ≤ ε * (1 + δMGA) ∧
      IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xT ∧
      decomposedMGAFeasibleSet c d A B b X Y ε ⊆
        decomposedMGAFeasibleSet c d A B b X Y (ε * (1 + δMGA)) ∧
      (∀ x, IsDecomposedMGAFeasible c d A B b X Y ε x → mgaObj w xT ≤ mgaObj w x) ∧
      (δMGA = 0 → IsDecomposedMGAOptimal c d A B b X Y w ε xT) := by
  classical
  by_cases hP : Nonempty P
  · let Hist (t : ℕ) := { h : (Fin t → n → ℝ) × (Fin t → P → n → ℝ) //
      (∀ (j : Fin t) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (h.1 j) (h.2 j p)) ∧
      (∀ (j : Fin t) (p : P), ∃ x₀, (p, x₀, h.2 j p) ∈ C ∧
        bendersAffineCut x₀ (h.2 j p) (subproblemCost d A B b Y p x₀) =
          bendersAffineCut (h.1 j) (h.2 j p) (subproblemCost d A B b Y p (h.1 j))) }
    let solve : ∀ {t : ℕ} (h : Hist t),
        { xθ : (n → ℝ) × (P → ℝ) // IsApproxMGAOptimal c d A B b X Y h.1.1 h.1.2 w ε xθ.1 xθ.2 } :=
      fun h ↦
        let hEx :=
          exists_isApproxMGAOptimal_of_isCompact_of_decomposed (w := w) hX h.2.1 hRec hNe
        ⟨(Classical.choose hEx, Classical.choose (Classical.choose_spec hEx)),
          Classical.choose_spec (Classical.choose_spec hEx)⟩
    let step : ∀ {t : ℕ}, Hist t → Hist (t + 1) := fun {t} h ↦
      let xθ := solve h
      have hx : xθ.1.1 ∈ X := xθ.2.isApproxMGAFeasible.mem_plan
      let x₀p : P → n → ℝ := fun p ↦ Classical.choose (hCCover xθ.1.1 hx p)
      let lamp : P → n → ℝ :=
        fun p ↦ Classical.choose (Classical.choose_spec (hCCover xθ.1.1 hx p))
      have hSpec : ∀ p, (p, x₀p p, lamp p) ∈ C ∧
          bendersAffineCut (x₀p p) (lamp p) (subproblemCost d A B b Y p (x₀p p)) xθ.1.1 =
            subproblemCost d A B b Y p xθ.1.1 :=
        fun p ↦ Classical.choose_spec (Classical.choose_spec (hCCover xθ.1.1 hx p))
      ⟨(Fin.snoc h.1.1 xθ.1.1, Fin.snoc h.1.2 lamp),
        ⟨fun j p ↦ Fin.lastCases
            (by simpa only [Fin.snoc_last] using
              (isSubproblemLagrangeMultiplier_reanchor (hCValid _ (hSpec p).1) (hSpec p).2).1)
            (fun i ↦ by simpa only [Fin.snoc_castSucc] using h.2.1 i p) j,
         fun j p ↦ Fin.lastCases
            (by simpa only [Fin.snoc_last] using ⟨x₀p p, (hSpec p).1,
              (isSubproblemLagrangeMultiplier_reanchor (hCValid _ (hSpec p).1) (hSpec p).2).2⟩)
            (fun i ↦ by simpa only [Fin.snoc_castSucc] using h.2.2 i p) j⟩⟩
    let hist : (t : ℕ) → Hist t := Nat.rec
      ⟨(Fin.elim0, Fin.elim0), ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩⟩ (fun _ h ↦ step h)
    let xSeq : ℕ → n → ℝ := fun t ↦ (solve (hist t)).1.1
    let θSeq : ℕ → P → ℝ := fun t ↦ (solve (hist t)).1.2
    have hOptSeq : ∀ t, IsApproxMGAOptimal c d A B b X Y (hist t).1.1 (hist t).1.2 w ε
        (xSeq t) (θSeq t) := fun t ↦ (solve (hist t)).2
    have hPrefix : ∀ (t s : ℕ) (hst : s < t),
        (hist t).1.1 ⟨s, hst⟩ = xSeq s ∧
        (hist t).1.2 ⟨s, hst⟩ = (hist (s + 1)).1.2 (Fin.last s) := by
      intro t
      induction t with
      | zero => intro _ hst; omega
      | succ k ih =>
        intro s hst
        by_cases hsk : s = k
        · subst hsk
          rw [show (⟨s, hst⟩ : Fin (s + 1)) = Fin.last s from Fin.ext rfl]
          exact ⟨by simp only [hist, step, xSeq, Fin.snoc_last], rfl⟩
        · have hlt : s < k := by omega
          obtain ⟨hx, hL⟩ := ih s hlt
          rw [show (⟨s, hst⟩ : Fin (k + 1)) = (⟨s, hlt⟩ : Fin k).castSucc from rfl]
          dsimp only [hist, step]
          exact ⟨(Fin.snoc_castSucc _ _ _).trans hx, (Fin.snoc_castSucc _ _ _).trans hL⟩
    let lamSeq : ℕ → P → n → ℝ := fun t ↦ (hist (t + 1)).1.2 (Fin.last t)
    have hLamEq : ∀ (t : ℕ) (p : P), ∃ x₀, (p, x₀, lamSeq t p) ∈ C ∧
        bendersAffineCut x₀ (lamSeq t p) (subproblemCost d A B b Y p x₀) =
          bendersAffineCut (xSeq t) (lamSeq t p) (subproblemCost d A B b Y p (xSeq t)) :=
      fun t p ↦ by simpa [hist, step, xSeq, lamSeq] using (hist (t + 1)).2.2 (Fin.last t) p
    let cutGen : ℕ → P × (n → ℝ) × (n → ℝ) := fun t ↦
      if h : ¬ (decomposedMGACost c d A B b Y (xSeq t) ≤ ε * (1 + δMGA)) then
        let p := Classical.choose
          (exists_strict_cut_violation_of_not_terminated hε hδ (hOptSeq t).isApproxMGAFeasible h)
        (p, Classical.choose (hLamEq t p), lamSeq t p)
      else (Classical.arbitrary P, 0, 0)
    have hRetain : ∀ s t, s < t →
        ¬ (decomposedMGACost c d A B b Y (xSeq s) ≤ ε * (1 + δMGA)) →
        bendersAffineCut (cutGen s).2.1 (cutGen s).2.2
          (subproblemCost d A B b Y (cutGen s).1 (cutGen s).2.1) (xSeq t) ≤
          θSeq t (cutGen s).1 := by
      intro s t hst hs
      dsimp only [cutGen]; split_ifs
      set p := Classical.choose
        (exists_strict_cut_violation_of_not_terminated hε hδ (hOptSeq s).isApproxMGAFeasible hs)
      have hEqCut := (Classical.choose_spec (hLamEq s p)).2
      have hCut := (hOptSeq t).isApproxMGAFeasible.cut_le p ⟨s, hst⟩
      obtain ⟨hxPre, hLamPre⟩ := hPrefix t s hst
      rw [hxPre, hLamPre] at hCut
      rwa [congrFun hEqCut (xSeq t)]
    have hSep : ∀ t, ¬ (decomposedMGACost c d A B b Y (xSeq t) ≤ ε * (1 + δMGA)) →
        cutGen t ∈ C ∧ θSeq t (cutGen t).1 < bendersAffineCut (cutGen t).2.1 (cutGen t).2.2
          (subproblemCost d A B b Y (cutGen t).1 (cutGen t).2.1) (xSeq t) := by
      intro t ht
      dsimp only [cutGen]; split_ifs
      set p := Classical.choose
        (exists_strict_cut_violation_of_not_terminated hε hδ (hOptSeq t).isApproxMGAFeasible ht)
      have hp : θSeq t p < subproblemCost d A B b Y p (xSeq t) :=
        Classical.choose_spec
          (exists_strict_cut_violation_of_not_terminated hε hδ (hOptSeq t).isApproxMGAFeasible ht)
      obtain ⟨hMemC, hEqCut⟩ := Classical.choose_spec (hLamEq t p)
      refine ⟨hMemC, ?_⟩
      rw [congrFun hEqCut (xSeq t), bendersAffineCut_self]; exact hp
    obtain ⟨_, _, _, T, hTLe, hStop⟩ := mga_cuttingPlane_finite_termination hC hRetain hSep
    obtain ⟨hFeas, hSub, hLe⟩ := approx_stopping_certificate_of_isApproxMGAOptimal hε hδ
      (hist T).2.1 hRec (hOptSeq T) hStop
    exact ⟨T, (hist T).1.1, (hist T).1.2, xSeq T, θSeq T, hTLe, (hist T).2.1,
      (hist T).2.2, hOptSeq T, hStop, hFeas, hSub, hLe, fun h0 ↦
        isDecomposedMGAOptimal_of_approx_stopping_zero (hist T).2.1 hRec (hOptSeq T)
          (h0 ▸ hStop)⟩
  · let _ : IsEmpty P := not_nonempty_iff.mp hP
    obtain ⟨xT, θT, hOpt⟩ := exists_isApproxMGAOptimal_of_isCompact_of_decomposed
      (xIter := (Fin.elim0 : Fin 0 → n → ℝ)) (lam := (Fin.elim0 : Fin 0 → P → n → ℝ)) (w := w)
      hX (fun j ↦ j.elim0) hRec hNe
    have hStop : decomposedMGACost c d A B b Y xT ≤ ε * (1 + δMGA) := by
      have hCost := hOpt.isApproxMGAFeasible.cost_le
      have hSlack : 0 ≤ ε * δMGA := mul_nonneg hε hδ
      simp only [decomposedMGACost_apply, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero] at hCost ⊢
      linarith
    obtain ⟨hFeas, hSub, hLe⟩ := approx_stopping_certificate_of_isApproxMGAOptimal hε hδ
      (fun j ↦ j.elim0) hRec hOpt hStop
    exact ⟨0, Fin.elim0, Fin.elim0, xT, θT, Nat.zero_le _, fun j ↦ j.elim0,
      fun j ↦ j.elim0, hOpt, hStop, hFeas, hSub, hLe, fun h0 ↦
        isDecomposedMGAOptimal_of_approx_stopping_zero (fun j ↦ j.elim0) hRec hOpt
          (h0 ▸ hStop)⟩

/-- End-to-end finite cutting-plane execution and termination on bounded convex polyhedral `X`
over a finite valid covering cut pool `C`. -/
theorem exists_approxMGA_termination_of_isBounded_isConvexPolyhedron_finite_pool
    {C : Set (P × (n → ℝ) × (n → ℝ))}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hC : C.Finite)
    (hCValid : ∀ g ∈ C, IsSubproblemLagrangeMultiplier d A B b Y g.1 g.2.1 g.2.2)
    (hCCover : ∀ x ∈ X, ∀ p : P, ∃ x₀ lam₀, (p, x₀, lam₀) ∈ C ∧
      bendersAffineCut x₀ lam₀ (subproblemCost d A B b Y p x₀) x =
        subproblemCost d A B b Y p x) :
    ∃ (T : ℕ) (xIter : Fin T → n → ℝ) (lam : Fin T → P → n → ℝ) (xT : n → ℝ) (θT : P → ℝ),
      T ≤ C.ncard ∧
      (∀ (j : Fin T) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p)) ∧
      (∀ (j : Fin T) (p : P), ∃ x₀, (p, x₀, lam j p) ∈ C ∧
        bendersAffineCut x₀ (lam j p) (subproblemCost d A B b Y p x₀) =
          bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j))) ∧
      IsApproxMGAOptimal c d A B b X Y xIter lam w ε xT θT ∧
      decomposedMGACost c d A B b Y xT ≤ ε * (1 + δMGA) ∧
      IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xT ∧
      decomposedMGAFeasibleSet c d A B b X Y ε ⊆
        decomposedMGAFeasibleSet c d A B b X Y (ε * (1 + δMGA)) ∧
      (∀ x, IsDecomposedMGAFeasible c d A B b X Y ε x → mgaObj w xT ≤ mgaObj w x) ∧
      (δMGA = 0 → IsDecomposedMGAOptimal c d A B b X Y w ε xT) :=
  exists_approxMGA_termination_of_isCompact_finite_pool hε hδ
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hRec hNe hC hCValid hCCover

/-- End-to-end finite cutting-plane execution and termination on compact `X` over a finite valid
covering cut pool `C` from a reference least-cost optimal solution `(xLS, yLS)` with slack `β ≥ 0`
and nonnegative total system cost `0 ≤ leastCostObj c d xLS yLS`, deriving MGA feasibility and
budget nonnegativity directly at `decomposedMGABudget c d A B b Y β xLS`. -/
theorem exists_approxMGA_termination_of_leastCost_of_isCompact_finite_pool
    {β : ℝ} {xLS : n → ℝ} {yLS : P → m → ℝ} {C : Set (P × (n → ℝ) × (n → ℝ))}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δMGA) (hX : IsCompact X)
    (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS)
    (hCost : 0 ≤ leastCostObj c d xLS yLS)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hC : C.Finite)
    (hCValid : ∀ g ∈ C, IsSubproblemLagrangeMultiplier d A B b Y g.1 g.2.1 g.2.2)
    (hCCover : ∀ x ∈ X, ∀ p : P, ∃ x₀ lam₀, (p, x₀, lam₀) ∈ C ∧
      bendersAffineCut x₀ lam₀ (subproblemCost d A B b Y p x₀) x =
        subproblemCost d A B b Y p x) :
    ∃ (T : ℕ) (xIter : Fin T → n → ℝ) (lam : Fin T → P → n → ℝ) (xT : n → ℝ) (θT : P → ℝ),
      T ≤ C.ncard ∧
      (∀ (j : Fin T) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p)) ∧
      (∀ (j : Fin T) (p : P), ∃ x₀, (p, x₀, lam j p) ∈ C ∧
        bendersAffineCut x₀ (lam j p) (subproblemCost d A B b Y p x₀) =
          bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j))) ∧
      IsApproxMGAOptimal c d A B b X Y xIter lam w
        (decomposedMGABudget c d A B b Y β xLS) xT θT ∧
      decomposedMGACost c d A B b Y xT ≤
        decomposedMGABudget c d A B b Y β xLS * (1 + δMGA) ∧
      IsDecomposedMGAFeasible c d A B b X Y
        (decomposedMGABudget c d A B b Y β xLS * (1 + δMGA)) xT ∧
      decomposedMGAFeasibleSet c d A B b X Y (decomposedMGABudget c d A B b Y β xLS) ⊆
        decomposedMGAFeasibleSet c d A B b X Y
          (decomposedMGABudget c d A B b Y β xLS * (1 + δMGA)) ∧
      (∀ x, IsDecomposedMGAFeasible c d A B b X Y (decomposedMGABudget c d A B b Y β xLS) x →
        mgaObj w xT ≤ mgaObj w x) ∧
      (δMGA = 0 →
        IsDecomposedMGAOptimal c d A B b X Y w (decomposedMGABudget c d A B b Y β xLS) xT) := by
  have hCostDec : 0 ≤ decomposedMGACost c d A B b Y xLS := by
    rw [hLS.decomposedMGACost_eq_leastCostObj]
    exact hCost
  have hEps : 0 ≤ decomposedMGABudget c d A B b Y β xLS := by
    rw [decomposedMGABudget_apply]
    exact mul_nonneg (by linarith) hCostDec
  have hNe : (decomposedMGAFeasibleSet c d A B b X Y
      (decomposedMGABudget c d A B b Y β xLS)).Nonempty := by
    refine ⟨xLS, mem_decomposedMGAFeasibleSet_iff.mpr (isDecomposedMGAFeasible_iff.mpr ?_)⟩
    refine ⟨?_, hLS.isLeastCostFeasible.mem_plan⟩
    rw [decomposedMGABudget_apply]
    nlinarith
  exact exists_approxMGA_termination_of_isCompact_finite_pool hEps hδ hX hRec hNe hC hCValid
    hCCover

end MasterAttainment

end Papers.arxiv_2510_26029
