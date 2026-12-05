module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Armbruster, Lars Rohwedder,
   Stefan Weltge, Andreas Wiese, Ruilong Zhang, "Multiplicative assignment with upgrades",
   arXiv:2504.07663 (v1), https://arxiv.org/abs/2504.07663v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07663.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Multiplicative Assignment with Upgrades: Red/Blue Bipartite Multigraph and LP Relaxation

Formalizes the red/blue complete bipartite multigraph representation, the linear programming
relaxation `P(k)` and unconstrained perfect-matching polytope `P`, characteristic vectors `χ(M)`,
attainment of optimal LP extreme points, and the concrete `2 × 2` instance exhibiting both a
fractional optimal vertex and an integral optimal vertex from Section 2 of Alexander Armbruster,
Lars Rohwedder, Stefan Weltge, Andreas Wiese, and Ruilong Zhang, *Multiplicative assignment with
upgrades* (`arXiv:2504.07663v1`).

## Main declarations

* `Papers.arxiv_2504_07663.AssignEdge`, `Papers.arxiv_2504_07663.redEdge`,
  `Papers.arxiv_2504_07663.blueEdge`: edges of the complete bipartite red/blue multigraph.
* `Papers.arxiv_2504_07663.matchingPolytope`, `Papers.arxiv_2504_07663.redWeight`,
  `Papers.arxiv_2504_07663.lpPolytope`: unconstrained matching polytope `P`, total red-edge
  weight, and cardinality-constrained LP feasible polytope `P(k)`.
* `Papers.arxiv_2504_07663.lpObj`, `Papers.arxiv_2504_07663.IsOptimalLP`,
  `Papers.arxiv_2504_07663.optLPVal`: LP objective, LP optimality predicate, and optimal LP
  value.
* `Papers.arxiv_2504_07663.chiMatching`, `Papers.arxiv_2504_07663.isIntegralVec`,
  `Papers.arxiv_2504_07663.exists_chiMatching_of_isIntegralVec`,
  `Papers.arxiv_2504_07663.exists_isOptimalLP_extremePoint`: characteristic vectors of perfect
  matchings, `{0, 1}`-integrality, and existence of an optimal extreme point of `P(k)`.
* `Papers.arxiv_2504_07663.sec2Instance`, `Papers.arxiv_2504_07663.sec2FracVec`,
  `Papers.arxiv_2504_07663.sec2IntVec`,
  `Papers.arxiv_2504_07663.sec2FracVec_mem_extremePoints`,
  `Papers.arxiv_2504_07663.isOptimalLP_sec2FracVec`,
  `Papers.arxiv_2504_07663.sec2IntVec_mem_extremePoints`,
  `Papers.arxiv_2504_07663.isOptimalLP_sec2IntVec`: concrete `2 × 2` instance admitting both a
  fractional optimal vertex and an integral optimal vertex.

## Source correspondence

* `main.tex`, Section 2 (`\label{secPreliminiaries}`,
  lines 314–375), `\eqref{LP1}`–`\eqref{LP6}` (`lpObj`, `matchingPolytope`, `lpPolytope`), and
  `\Cref{fig:fractional-opt}` (lines 348–366: `sec2Instance`, `sec2FracVec`, `sec2IntVec`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_07663

open Finset Function

/-! ### Bipartite red/blue multigraph and LP relaxation -/

section LPRelaxation

/-- Edge index of the complete bipartite red/blue multigraph: `Sum.inl (i, j)` is the red
(upgraded) edge between supplier `i` and customer `j`, and `Sum.inr (i, j)` is the blue
(non-upgraded) edge. -/
abbrev AssignEdge (I J : Type*) := (I × J) ⊕ (I × J)

/-- The red (upgraded) edge between supplier `i` and customer `j`. -/
@[expose, simp]
def redEdge {I J : Type*} (i : I) (j : J) : AssignEdge I J := Sum.inl (i, j)

/-- The blue (non-upgraded) edge between supplier `i` and customer `j`. -/
@[expose, simp]
def blueEdge {I J : Type*} (i : I) (j : J) : AssignEdge I J := Sum.inr (i, j)

/-- The unconstrained bipartite perfect-matching polytope `P` on the red/blue multigraph:
nonnegativity on all edges and unit total degree at every customer and supplier. -/
def matchingPolytope (I J : Type*) [Fintype I] [Fintype J] : Set (AssignEdge I J → ℝ) :=
  {z | (∀ e, 0 ≤ z e) ∧
    (∀ j : J, ∑ i : I, (z (redEdge i j) + z (blueEdge i j)) = 1) ∧
    (∀ i : I, ∑ j : J, (z (redEdge i j) + z (blueEdge i j)) = 1)}

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Total fractional weight of red (upgraded) edges in `z`. -/
def redWeight (z : AssignEdge I J → ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, z (redEdge i j)

lemma redWeight_def (z : AssignEdge I J → ℝ) :
    redWeight z = ∑ i : I, ∑ j : J, z (redEdge i j) := by
  rfl

/-- The LP relaxation polytope `P(k)` consisting of fractional matchings in `matchingPolytope I J`
whose total red-edge weight is at most `inst.k`. -/
def lpPolytope (inst : AssignmentInstance I J) : Set (AssignEdge I J → ℝ) :=
  {z ∈ matchingPolytope I J | redWeight z ≤ (inst.k : ℝ)}

/-- Linear programming objective value at a fractional edge vector `z`. -/
def lpObj (inst : AssignmentInstance I J) (z : AssignEdge I J → ℝ) : ℝ :=
  ∑ i : I, ∑ j : J,
    (inst.b i * inst.d j * z (redEdge i j) + inst.c i * inst.d j * z (blueEdge i j))

lemma lpObj_def (inst : AssignmentInstance I J) (z : AssignEdge I J → ℝ) :
    lpObj inst z = ∑ i : I, ∑ j : J,
      (inst.b i * inst.d j * z (redEdge i j) + inst.c i * inst.d j * z (blueEdge i j)) := by
  rfl

/-- A point `z` is an optimal LP solution for `inst` if `z ∈ lpPolytope inst` and `lpObj inst z`
minimizes `lpObj inst` over `lpPolytope inst`. -/
def IsOptimalLP (inst : AssignmentInstance I J) (z : AssignEdge I J → ℝ) : Prop :=
  z ∈ lpPolytope inst ∧ ∀ w ∈ lpPolytope inst, lpObj inst z ≤ lpObj inst w

@[simp]
lemma isOptimalLP_iff (inst : AssignmentInstance I J) (z : AssignEdge I J → ℝ) :
    IsOptimalLP inst z ↔
      z ∈ lpPolytope inst ∧ ∀ w ∈ lpPolytope inst, lpObj inst z ≤ lpObj inst w := by
  rfl

/-- Optimal objective value of the LP relaxation over `lpPolytope inst`. -/
noncomputable def optLPVal (inst : AssignmentInstance I J) : ℝ :=
  sInf (lpObj inst '' lpPolytope inst)

lemma optLPVal_def (inst : AssignmentInstance I J) :
    optLPVal inst = sInf (lpObj inst '' lpPolytope inst) := by
  rfl

/-- Characteristic vector `χ(M)` of a perfect matching `M : I ≃ J` upgrading subset `A ⊆ I`. -/
def chiMatching [DecidableEq I] [DecidableEq J] (A : Finset I) (M : I ≃ J) :
    AssignEdge I J → ℝ
  | Sum.inl (i, j) => if j = M i ∧ i ∈ A then 1 else 0
  | Sum.inr (i, j) => if j = M i ∧ i ∉ A then 1 else 0

omit [Fintype I] [Fintype J] in
@[simp]
lemma chiMatching_inl [DecidableEq I] [DecidableEq J]
    (A : Finset I) (M : I ≃ J) (i : I) (j : J) :
    chiMatching A M (Sum.inl (i, j)) = if j = M i ∧ i ∈ A then 1 else 0 := by
  rfl

omit [Fintype I] [Fintype J] in
@[simp]
lemma chiMatching_inr [DecidableEq I] [DecidableEq J]
    (A : Finset I) (M : I ≃ J) (i : I) (j : J) :
    chiMatching A M (Sum.inr (i, j)) = if j = M i ∧ i ∉ A then 1 else 0 := by
  rfl

omit [Fintype I] [Fintype J] in
lemma chiMatching_redEdge [DecidableEq I] [DecidableEq J]
    (A : Finset I) (M : I ≃ J) (i : I) (j : J) :
    chiMatching A M (redEdge i j) = if j = M i ∧ i ∈ A then 1 else 0 := by
  rfl

omit [Fintype I] [Fintype J] in
lemma chiMatching_blueEdge [DecidableEq I] [DecidableEq J]
    (A : Finset I) (M : I ≃ J) (i : I) (j : J) :
    chiMatching A M (blueEdge i j) = if j = M i ∧ i ∉ A then 1 else 0 := by
  rfl

/-- Predicate asserting that `z` is a `{0, 1}`-integral edge vector. -/
def isIntegralVec (z : AssignEdge I J → ℝ) : Prop :=
  ∀ e, z e = 0 ∨ z e = 1

omit [Fintype I] [Fintype J] in
@[simp]
lemma isIntegralVec_iff (z : AssignEdge I J → ℝ) :
    isIntegralVec z ↔ ∀ e, z e = 0 ∨ z e = 1 := by
  rfl

@[simp]
lemma mem_matchingPolytope_iff {z : AssignEdge I J → ℝ} :
    z ∈ matchingPolytope I J ↔
      (∀ e, 0 ≤ z e) ∧
      (∀ j : J, ∑ i : I, (z (redEdge i j) + z (blueEdge i j)) = 1) ∧
      (∀ i : I, ∑ j : J, (z (redEdge i j) + z (blueEdge i j)) = 1) := by
  rfl

@[simp]
lemma mem_lpPolytope_iff {inst : AssignmentInstance I J} {z : AssignEdge I J → ℝ} :
    z ∈ lpPolytope inst ↔ z ∈ matchingPolytope I J ∧ redWeight z ≤ (inst.k : ℝ) := by
  rfl

lemma lpObj_add (inst : AssignmentInstance I J) (z₁ z₂ : AssignEdge I J → ℝ) :
    lpObj inst (z₁ + z₂) = lpObj inst z₁ + lpObj inst z₂ := by
  unfold lpObj
  simp only [Pi.add_apply, mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma lpObj_smul (inst : AssignmentInstance I J) (r : ℝ) (z : AssignEdge I J → ℝ) :
    lpObj inst (r • z) = r * lpObj inst z := by
  simp only [lpObj, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma redWeight_add (z₁ z₂ : AssignEdge I J → ℝ) :
    redWeight (z₁ + z₂) = redWeight z₁ + redWeight z₂ := by
  simp only [redWeight, Pi.add_apply, Finset.sum_add_distrib]

lemma redWeight_smul (r : ℝ) (z : AssignEdge I J → ℝ) :
    redWeight (r • z) = r * redWeight z := by
  simp only [redWeight, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- `redWeight` bundled as a linear functional `(AssignEdge I J → ℝ) →ₗ[ℝ] ℝ`. -/
def redWeightLinearMap : (AssignEdge I J → ℝ) →ₗ[ℝ] ℝ where
  toFun := redWeight
  map_add' := redWeight_add
  map_smul' := redWeight_smul

@[simp]
lemma redWeightLinearMap_apply (z : AssignEdge I J → ℝ) :
    redWeightLinearMap z = redWeight z := by
  rfl

lemma lpPolytope_eq_sep (inst : AssignmentInstance I J) :
    lpPolytope inst = {z ∈ matchingPolytope I J | redWeightLinearMap z ≤ (inst.k : ℝ)} := by
  rfl

lemma convex_matchingPolytope : Convex ℝ (matchingPolytope I J) := by
  rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_matchingPolytope_iff] at hz₁ hz₂ ⊢
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hz₁.1 e)) (mul_nonneg hb (hz₂.1 e)), fun j ↦ ?_,
    fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i : I, (a * z₁ (redEdge i j) + b * z₂ (redEdge i j) +
          (a * z₁ (blueEdge i j) + b * z₂ (blueEdge i j)))
        = a * ∑ i : I, (z₁ (redEdge i j) + z₁ (blueEdge i j)) +
          b * ∑ i : I, (z₂ (redEdge i j) + z₂ (blueEdge i j)) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = a * 1 + b * 1 := by rw [hz₁.2.1 j, hz₂.2.1 j]
      _ = 1 := by linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : J, (a * z₁ (redEdge i j) + b * z₂ (redEdge i j) +
          (a * z₁ (blueEdge i j) + b * z₂ (blueEdge i j)))
        = a * ∑ j : J, (z₁ (redEdge i j) + z₁ (blueEdge i j)) +
          b * ∑ j : J, (z₂ (redEdge i j) + z₂ (blueEdge i j)) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = a * 1 + b * 1 := by rw [hz₁.2.2 i, hz₂.2.2 i]
      _ = 1 := by linarith

lemma convex_lpPolytope (inst : AssignmentInstance I J) : Convex ℝ (lpPolytope inst) := by
  rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_lpPolytope_iff] at hz₁ hz₂ ⊢
  refine ⟨convex_matchingPolytope hz₁.1 hz₂.1 ha hb hab, ?_⟩
  rw [redWeight_add, redWeight_smul, redWeight_smul]
  calc a * redWeight z₁ + b * redWeight z₂
      ≤ a * (inst.k : ℝ) + b * (inst.k : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hz₁.2 ha) (mul_le_mul_of_nonneg_left hz₂.2 hb)
    _ = (a + b) * (inst.k : ℝ) := by ring
    _ = inst.k := by rw [hab, one_mul]

lemma le_one_of_mem_matchingPolytope {z : AssignEdge I J → ℝ}
    (hz : z ∈ matchingPolytope I J) (e : AssignEdge I J) :
    z e ≤ 1 := by
  rw [mem_matchingPolytope_iff] at hz
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · have hle : z (redEdge i j) ≤ ∑ j' : J, (z (redEdge i j') + z (blueEdge i j')) :=
      le_trans (le_add_of_nonneg_right (hz.1 (blueEdge i j)))
        (Finset.single_le_sum
          (fun j' _ ↦ add_nonneg (hz.1 (redEdge i j')) (hz.1 (blueEdge i j')))
          (Finset.mem_univ j))
    exact hle.trans_eq (hz.2.2 i)
  · have hle : z (blueEdge i j) ≤ ∑ j' : J, (z (redEdge i j') + z (blueEdge i j')) :=
      le_trans (le_add_of_nonneg_left (hz.1 (redEdge i j)))
        (Finset.single_le_sum
          (fun j' _ ↦ add_nonneg (hz.1 (redEdge i j')) (hz.1 (blueEdge i j')))
          (Finset.mem_univ j))
    exact hle.trans_eq (hz.2.2 i)

omit [Fintype I] [Fintype J] in
private lemma continuous_finset_sum_eval {α : Type*} (s : Finset α)
    (f : α → (AssignEdge I J → ℝ) → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun z ↦ ∑ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

lemma isCompact_matchingPolytope : IsCompact (matchingPolytope I J) := by
  have hsub : matchingPolytope I J ⊆ Set.pi Set.univ (fun _ : AssignEdge I J ↦ Set.Icc (0 : ℝ) 1) :=
    fun z hz e _ ↦ ⟨hz.1 e, le_one_of_mem_matchingPolytope hz e⟩
  have hclosed : IsClosed (matchingPolytope I J) := by
    have h0 : IsClosed {z : AssignEdge I J → ℝ | ∀ e, 0 ≤ z e} := by
      rw [show {z : AssignEdge I J → ℝ | ∀ e, 0 ≤ z e} = ⋂ e, {z | 0 ≤ z e} by ext; simp]
      exact isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)
    have h1 : IsClosed {z : AssignEdge I J → ℝ |
        ∀ j : J, ∑ i : I, (z (redEdge i j) + z (blueEdge i j)) = 1} := by
      rw [show {z : AssignEdge I J → ℝ |
          ∀ j : J, ∑ i : I, (z (redEdge i j) + z (blueEdge i j)) = 1} =
          ⋂ j : J, {z | ∑ i : I, (z (redEdge i j) + z (blueEdge i j)) = 1} by ext; simp]
      exact isClosed_iInter fun j ↦ isClosed_eq
        (continuous_finset_sum_eval Finset.univ _ fun i _ ↦
          (continuous_apply (redEdge i j)).add (continuous_apply (blueEdge i j)))
        continuous_const
    have h2 : IsClosed {z : AssignEdge I J → ℝ |
        ∀ i : I, ∑ j : J, (z (redEdge i j) + z (blueEdge i j)) = 1} := by
      rw [show {z : AssignEdge I J → ℝ |
          ∀ i : I, ∑ j : J, (z (redEdge i j) + z (blueEdge i j)) = 1} =
          ⋂ i : I, {z | ∑ j : J, (z (redEdge i j) + z (blueEdge i j)) = 1} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_eq
        (continuous_finset_sum_eval Finset.univ _ fun j _ ↦
          (continuous_apply (redEdge i j)).add (continuous_apply (blueEdge i j)))
        continuous_const
    exact h0.inter (h1.inter h2)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

lemma isCompact_lpPolytope (inst : AssignmentInstance I J) : IsCompact (lpPolytope inst) := by
  have hred : Continuous (redWeight (I := I) (J := J)) :=
    continuous_finset_sum_eval Finset.univ _ fun i _ ↦
      continuous_finset_sum_eval Finset.univ _ fun j _ ↦ continuous_apply (redEdge i j)
  exact isCompact_matchingPolytope.inter_right (isClosed_le hred continuous_const)

section ChiMatchingProps

variable [DecidableEq I] [DecidableEq J]

lemma chiMatching_mem_matchingPolytope (A : Finset I) (M : I ≃ J) :
    chiMatching A M ∈ matchingPolytope I J := by
  rw [mem_matchingPolytope_iff]
  refine ⟨fun e ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> dsimp [chiMatching] <;> split_ifs <;> norm_num
  · calc ∑ i : I, (chiMatching A M (redEdge i j) + chiMatching A M (blueEdge i j))
        = ∑ i : I, (if j = M i then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [chiMatching]
          by_cases hji : j = M i <;> by_cases hi : i ∈ A <;> simp [hji, hi]
      _ = ∑ j' : J, (if j = j' then (1 : ℝ) else 0) :=
          Equiv.sum_comp M (fun j' ↦ if j = j' then (1 : ℝ) else 0)
      _ = 1 := by simp
  · calc ∑ j : J, (chiMatching A M (redEdge i j) + chiMatching A M (blueEdge i j))
        = ∑ j : J, (if j = M i then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [chiMatching]
          by_cases hji : j = M i <;> by_cases hi : i ∈ A <;> simp [hji, hi]
      _ = 1 := by simp

lemma redWeight_chiMatching (A : Finset I) (M : I ≃ J) :
    redWeight (chiMatching A M) = (A.card : ℝ) := by
  unfold redWeight
  calc ∑ i : I, ∑ j : J, chiMatching A M (redEdge i j)
      = ∑ i : I, ∑ j : J, (if j = M i ∧ i ∈ A then (1 : ℝ) else 0) := rfl
    _ = ∑ i : I, (if i ∈ A then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ A <;> simp [hi]
    _ = (A.card : ℝ) := by simp

lemma chiMatching_mem_lpPolytope_iff (inst : AssignmentInstance I J)
    (A : Finset I) (M : I ≃ J) :
    chiMatching A M ∈ lpPolytope inst ↔ A.card ≤ inst.k := by
  rw [mem_lpPolytope_iff, redWeight_chiMatching]
  exact ⟨fun h ↦ Nat.cast_le.mp h.2,
    fun h ↦ ⟨chiMatching_mem_matchingPolytope A M, Nat.cast_le.mpr h⟩⟩

lemma lpObj_chiMatching (inst : AssignmentInstance I J) (A : Finset I) (M : I ≃ J) :
    lpObj inst (chiMatching A M) = inst.matchingObj A M := by
  rw [lpObj_def, AssignmentInstance.matchingObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ A <;> simp [chiMatching, hi]

omit [Fintype I] [Fintype J] in
lemma isIntegralVec_chiMatching (A : Finset I) (M : I ≃ J) :
    isIntegralVec (chiMatching A M) := by
  intro e
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> dsimp [chiMatching] <;> split_ifs <;> simp

/-- Every `{0, 1}`-integral point of `matchingPolytope I J` is the characteristic vector
`chiMatching A M` of a perfect matching `M : I ≃ J` and upgraded supplier set `A ⊆ I`. -/
theorem exists_chiMatching_of_isIntegralVec {z : AssignEdge I J → ℝ}
    (hz : z ∈ matchingPolytope I J) (hint : isIntegralVec z) :
    ∃ (A : Finset I) (M : I ≃ J), z = chiMatching A M := by
  classical
  rw [mem_matchingPolytope_iff] at hz
  have huniq : ∀ i : I, ∃! j : J, z (redEdge i j) + z (blueEdge i j) = 1 := by
    intro i
    have hsum : ∑ j : J, (z (redEdge i j) + z (blueEdge i j)) = 1 := hz.2.2 i
    have hpos : ∃ j ∈ (Finset.univ : Finset J), 0 < z (redEdge i j) + z (blueEdge i j) := by
      by_contra hall
      push Not at hall
      have hle : ∑ j : J, (z (redEdge i j) + z (blueEdge i j)) ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ hall j hj
      linarith
    obtain ⟨j₀, _, hj₀⟩ := hpos
    have hle1 : z (redEdge i j₀) + z (blueEdge i j₀) ≤ 1 :=
      (Finset.single_le_sum (fun j' _ ↦ add_nonneg (hz.1 (redEdge i j')) (hz.1 (blueEdge i j')))
        (Finset.mem_univ j₀)).trans_eq (hz.2.2 i)
    have hj₀_eq : z (redEdge i j₀) + z (blueEdge i j₀) = 1 := by
      rcases hint (redEdge i j₀) with hr | hr <;> rcases hint (blueEdge i j₀) with hb | hb <;>
        linarith
    refine ⟨j₀, hj₀_eq, fun j hj ↦ ?_⟩
    by_contra hne
    have hsplit : ∑ j' : J, (z (redEdge i j') + z (blueEdge i j')) =
        z (redEdge i j) + z (blueEdge i j) +
        (z (redEdge i j₀) + z (blueEdge i j₀) +
        ∑ j' ∈ (Finset.univ.erase j).erase j₀, (z (redEdge i j') + z (blueEdge i j'))) := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun j' ↦ z (redEdge i j') + z (blueEdge i j')) (Finset.mem_univ j)
      have h2 := Finset.add_sum_erase (Finset.univ.erase j)
        (fun j' ↦ z (redEdge i j') + z (blueEdge i j'))
        (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j₀⟩)
      linarith
    have hrest : 0 ≤ ∑ j' ∈ (Finset.univ.erase j).erase j₀,
        (z (redEdge i j') + z (blueEdge i j')) :=
      Finset.sum_nonneg fun j' _ ↦ add_nonneg (hz.1 (redEdge i j')) (hz.1 (blueEdge i j'))
    linarith
  let f : I → J := fun i ↦ Classical.choose (huniq i)
  have hf_spec : ∀ i : I, z (redEdge i (f i)) + z (blueEdge i (f i)) = 1 :=
    fun i ↦ (Classical.choose_spec (huniq i)).1
  have hf_uniq : ∀ i : I, ∀ j : J, z (redEdge i j) + z (blueEdge i j) = 1 → j = f i :=
    fun i j hj ↦ (Classical.choose_spec (huniq i)).2 j hj
  have hfinj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne
    have h1 := hf_spec i₁
    have h2 := hf_spec i₂
    rw [heq] at h1
    have hsplit : ∑ i : I, (z (redEdge i (f i₂)) + z (blueEdge i (f i₂))) =
        z (redEdge i₁ (f i₂)) + z (blueEdge i₁ (f i₂)) +
        (z (redEdge i₂ (f i₂)) + z (blueEdge i₂ (f i₂)) +
        ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
          (z (redEdge i (f i₂)) + z (blueEdge i (f i₂)))) := by
      have h1' := Finset.add_sum_erase Finset.univ
        (fun i ↦ z (redEdge i (f i₂)) + z (blueEdge i (f i₂))) (Finset.mem_univ i₁)
      have h2' := Finset.add_sum_erase (Finset.univ.erase i₁)
        (fun i ↦ z (redEdge i (f i₂)) + z (blueEdge i (f i₂)))
        (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩)
      linarith
    have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
        (z (redEdge i (f i₂)) + z (blueEdge i (f i₂))) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (hz.1 (redEdge i (f i₂))) (hz.1 (blueEdge i (f i₂)))
    linarith [hz.2.1 (f i₂)]
  have hcol_uniq : ∀ j : J, ∃! i : I, z (redEdge i j) + z (blueEdge i j) = 1 := by
    intro j
    have hpos : ∃ i ∈ (Finset.univ : Finset I), 0 < z (redEdge i j) + z (blueEdge i j) := by
      by_contra hall
      push Not at hall
      have hle : ∑ i : I, (z (redEdge i j) + z (blueEdge i j)) ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ hall i hi
      linarith [hz.2.1 j]
    obtain ⟨i₀, _, hi₀⟩ := hpos
    have hle1 : z (redEdge i₀ j) + z (blueEdge i₀ j) ≤ 1 :=
      (Finset.single_le_sum (fun i' _ ↦ add_nonneg (hz.1 (redEdge i' j)) (hz.1 (blueEdge i' j)))
        (Finset.mem_univ i₀)).trans_eq (hz.2.1 j)
    have hi₀_eq : z (redEdge i₀ j) + z (blueEdge i₀ j) = 1 := by
      rcases hint (redEdge i₀ j) with hr | hr <;> rcases hint (blueEdge i₀ j) with hb | hb <;>
        linarith
    refine ⟨i₀, hi₀_eq, fun i hi ↦ ?_⟩
    by_contra hne
    have hsplit : ∑ i' : I, (z (redEdge i' j) + z (blueEdge i' j)) =
        z (redEdge i j) + z (blueEdge i j) +
        (z (redEdge i₀ j) + z (blueEdge i₀ j) +
        ∑ i' ∈ (Finset.univ.erase i).erase i₀, (z (redEdge i' j) + z (blueEdge i' j))) := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun i' ↦ z (redEdge i' j) + z (blueEdge i' j)) (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i)
        (fun i' ↦ z (redEdge i' j) + z (blueEdge i' j))
        (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₀⟩)
      linarith
    have hrest : 0 ≤ ∑ i' ∈ (Finset.univ.erase i).erase i₀,
        (z (redEdge i' j) + z (blueEdge i' j)) :=
      Finset.sum_nonneg fun i' _ ↦ add_nonneg (hz.1 (redEdge i' j)) (hz.1 (blueEdge i' j))
    linarith [hz.2.1 j]
  have hfsurj : Function.Surjective f := by
    intro j
    obtain ⟨i, hi, _⟩ := hcol_uniq j
    exact ⟨i, (hf_uniq i j hi).symm⟩
  let M : I ≃ J := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  let A : Finset I := Finset.univ.filter (fun i : I ↦ z (redEdge i (M i)) = 1)
  refine ⟨A, M, funext fun e ↦ ?_⟩
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · change z (Sum.inl (i, j)) = if j = M i ∧ i ∈ A then 1 else 0
    by_cases hj : j = M i
    · subst hj
      by_cases hi : i ∈ A
      · have hred : z (Sum.inl (i, M i)) = 1 := (Finset.mem_filter.mp hi).2
        simp [hi, hred]
      · have hred0 : z (Sum.inl (i, M i)) = 0 := by
          rcases hint (redEdge i (M i)) with h | h
          · exact h
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hi
        simp [hi, hred0]
    · have hne1 : z (redEdge i j) + z (blueEdge i j) ≠ 1 := fun h ↦ hj (hf_uniq i j h)
      have h0 : z (Sum.inl (i, j)) = 0 := by
        rcases hint (redEdge i j) with h | h
        · exact h
        · exfalso
          apply hne1
          rcases hint (blueEdge i j) with hb | hb
          · linarith
          · have hsum2 : z (redEdge i j) + z (blueEdge i j) ≤
                ∑ j' : J, (z (redEdge i j') + z (blueEdge i j')) :=
              Finset.single_le_sum
                (fun j' _ ↦ add_nonneg (hz.1 (redEdge i j')) (hz.1 (blueEdge i j')))
                (Finset.mem_univ j)
            linarith [hz.2.2 i]
      simp [hj, h0]
  · change z (Sum.inr (i, j)) = if j = M i ∧ i ∉ A then 1 else 0
    by_cases hj : j = M i
    · subst hj
      have hsum : z (Sum.inl (i, M i)) + z (Sum.inr (i, M i)) = 1 := hf_spec i
      by_cases hi : i ∈ A
      · have hred : z (Sum.inl (i, M i)) = 1 := (Finset.mem_filter.mp hi).2
        have hblue : z (Sum.inr (i, M i)) = 0 := by linarith
        simp [hi, hblue]
      · have hred : z (Sum.inl (i, M i)) = 0 := by
          rcases hint (redEdge i (M i)) with h | h
          · exact h
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hi
        have hblue : z (Sum.inr (i, M i)) = 1 := by linarith
        simp [hi, hblue]
    · have hne1 : z (redEdge i j) + z (blueEdge i j) ≠ 1 := fun h ↦ hj (hf_uniq i j h)
      have h0 : z (Sum.inr (i, j)) = 0 := by
        rcases hint (blueEdge i j) with h | h
        · exact h
        · exfalso
          apply hne1
          rcases hint (redEdge i j) with hr | hr
          · linarith
          · have hsum2 : z (redEdge i j) + z (blueEdge i j) ≤
                ∑ j' : J, (z (redEdge i j') + z (blueEdge i j')) :=
              Finset.single_le_sum
                (fun j' _ ↦ add_nonneg (hz.1 (redEdge i j')) (hz.1 (blueEdge i j')))
                (Finset.mem_univ j)
            linarith [hz.2.2 i]
      simp [hj, h0]

lemma chiMatching_mem_extremePoints_matchingPolytope (A : Finset I) (M : I ≃ J) :
    chiMatching A M ∈ Set.extremePoints ℝ (matchingPolytope I J) := by
  refine ⟨chiMatching_mem_matchingPolytope A M, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxy
  ext e
  have heq : a * x e + b * y e = chiMatching A M e := congrFun hcomb e
  have hxe : 0 ≤ x e ∧ x e ≤ 1 := ⟨hx.1 e, le_one_of_mem_matchingPolytope hx e⟩
  have hye : 0 ≤ y e ∧ y e ≤ 1 := ⟨hy.1 e, le_one_of_mem_matchingPolytope hy e⟩
  rcases isIntegralVec_chiMatching A M e with hz0 | hz1
  · nlinarith
  · nlinarith

lemma chiMatching_mem_extremePoints_lpPolytope (inst : AssignmentInstance I J)
    (A : Finset I) (M : I ≃ J) (hcard : A.card ≤ inst.k) :
    chiMatching A M ∈ Set.extremePoints ℝ (lpPolytope inst) := by
  refine ⟨(chiMatching_mem_lpPolytope_iff inst A M).mpr hcard, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxy
  ext e
  have heq : a * x e + b * y e = chiMatching A M e := congrFun hcomb e
  have hxe : 0 ≤ x e ∧ x e ≤ 1 := ⟨hx.1.1 e, le_one_of_mem_matchingPolytope hx.1 e⟩
  have hye : 0 ≤ y e ∧ y e ≤ 1 := ⟨hy.1.1 e, le_one_of_mem_matchingPolytope hy.1 e⟩
  rcases isIntegralVec_chiMatching A M e with hz0 | hz1
  · nlinarith
  · nlinarith

end ChiMatchingProps

/-- In any balanced instance (`Fintype.card I = Fintype.card J`), the LP relaxation
`lpPolytope inst` attains its minimum objective value at an extreme point (vertex). -/
theorem exists_isOptimalLP_extremePoint (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) :
    ∃ z ∈ Set.extremePoints ℝ (lpPolytope inst), IsOptimalLP inst z := by
  classical
  let M₀ : I ≃ J := Fintype.equivOfCardEq hcard
  have hne : (lpPolytope inst).Nonempty :=
    ⟨chiMatching ∅ M₀, (chiMatching_mem_lpPolytope_iff inst ∅ M₀).mpr (by simp)⟩
  let L : (AssignEdge I J → ℝ) →L[ℝ] ℝ :=
    ∑ i : I, ∑ j : J,
      ((inst.b i * inst.d j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (redEdge i j) +
       (inst.c i * inst.d j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (blueEdge i j))
  have hL_eq : ∀ z, L z = lpObj inst z := by
    intro z
    simp [L, lpObj, smul_eq_mul]
  obtain ⟨z₀, hz₀, hz₀_min⟩ :=
    (isCompact_lpPolytope inst).exists_isMinOn hne L.continuous.continuousOn
  let F : Set (AssignEdge I J → ℝ) := lpPolytope inst ∩ {y | L y = L z₀}
  have hF_sub : F ⊆ lpPolytope inst := Set.inter_subset_left
  have hF_comp : IsCompact F :=
    (isCompact_lpPolytope inst).inter_right (isClosed_eq L.continuous continuous_const)
  have hF_ne : F.Nonempty := ⟨z₀, hz₀, rfl⟩
  have hF_ext : IsExtreme ℝ (lpPolytope inst) F := by
    refine ⟨hF_sub, fun x hx y hy z hz hxz ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxz
    have hx_ge : L z₀ ≤ L x := hz₀_min hx
    have hy_ge : L z₀ ≤ L y := hz₀_min hy
    have hz_eq : L (a • x + b • y) = L z₀ := hz.2
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hz_eq
    have ha_le : a * L z₀ ≤ a * L x := mul_le_mul_of_nonneg_left hx_ge ha.le
    have hb_le : b * L z₀ ≤ b * L y := mul_le_mul_of_nonneg_left hy_ge hb.le
    have hab_z : a * L z₀ + b * L z₀ = L z₀ := by linear_combination hab * L z₀
    have ha_eq : a * L x = a * L z₀ := by linarith
    have hb_eq : b * L y = b * L z₀ := by linarith
    exact show x ∈ F from ⟨hx, mul_left_cancel₀ ha.ne' ha_eq⟩
  obtain ⟨v, hvF⟩ := hF_comp.extremePoints_nonempty hF_ne
  refine ⟨v, hF_ext.extremePoints_subset_extremePoints hvF, hvF.1.1, fun w hw ↦ ?_⟩
  rw [← hL_eq v, ← hL_eq w, hvF.1.2]
  exact hz₀_min hw

lemma optLPVal_le_of_mem_lpPolytope (inst : AssignmentInstance I J) {z : AssignEdge I J → ℝ}
    (hz : z ∈ lpPolytope inst) :
    optLPVal inst ≤ lpObj inst z := by
  obtain ⟨z₀, _, _, hz₀_min⟩ :=
    exists_isOptimalLP_extremePoint inst (by
      have hrow := hz.1.2.2
      have hcol := hz.1.2.1
      simp only [redEdge, blueEdge] at hrow hcol
      have h1 : (Fintype.card I : ℝ) =
          ∑ i : I, ∑ j : J, (z (Sum.inl (i, j)) + z (Sum.inr (i, j))) := by
        simp [hrow]
      have h2 : (Fintype.card J : ℝ) =
          ∑ j : J, ∑ i : I, (z (Sum.inl (i, j)) + z (Sum.inr (i, j))) := by
        simp [hcol]
      rw [Finset.sum_comm] at h2
      exact Nat.cast_injective (h1.trans h2.symm))
  have hbdd : BddBelow (lpObj inst '' lpPolytope inst) :=
    ⟨lpObj inst z₀, by rintro _ ⟨w, hw, rfl⟩; exact hz₀_min w hw⟩
  exact csInf_le hbdd ⟨z, hz, rfl⟩

lemma isOptimalLP_iff_lpObj_eq_optLPVal (inst : AssignmentInstance I J)
    {z : AssignEdge I J → ℝ} (hz : z ∈ lpPolytope inst) :
    IsOptimalLP inst z ↔ lpObj inst z = optLPVal inst := by
  refine ⟨fun hopt ↦ le_antisymm ?_ (optLPVal_le_of_mem_lpPolytope inst hz),
    fun heq ↦ ⟨hz, fun w hw ↦ heq ▸ optLPVal_le_of_mem_lpPolytope inst hw⟩⟩
  exact le_csInf ⟨lpObj inst z, z, hz, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hopt.2 w hw)

lemma optLPVal_le_cost (inst : AssignmentInstance I J) [DecidableEq I]
    (hcard : Fintype.card I = Fintype.card J) {A : Finset I} (hA : A.card ≤ inst.k) :
    optLPVal inst ≤ inst.cost A := by
  classical
  obtain ⟨M, hM⟩ := inst.exists_matchingObj_eq_cost hcard A
  rw [← hM, ← lpObj_chiMatching inst A M]
  exact optLPVal_le_of_mem_lpPolytope inst ((chiMatching_mem_lpPolytope_iff inst A M).mpr hA)

end LPRelaxation

/-! ### Concrete `2 × 2` instance with both fractional and integral optimal vertices -/

section Section2Witness

/-- Concrete `2 × 2` instance with `(b₀, c₀) = (0, 1)`, `(b₁, c₁) = (2, 3)`, `d₀ = d₁ = 1`, and
budget `k = 1`. -/
def sec2Instance : AssignmentInstance (Fin 2) (Fin 2) where
  b := ![0, 2]
  c := ![1, 3]
  d := ![1, 1]
  k := 1
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  d_nonneg := fun j ↦ by fin_cases j <;> norm_num
  k_le_card := by decide

/-- Fractional edge vector `(x*, y*)` on `Fin 2 × Fin 2` assigning weight `1 / 2` to `(0, 1)` red,
`(1, 0)` red, `(0, 0)` blue, and `(1, 1)` blue, and `0` elsewhere. -/
noncomputable def sec2FracVec : AssignEdge (Fin 2) (Fin 2) → ℝ
  | Sum.inl (0, 1) => 1 / 2
  | Sum.inl (1, 0) => 1 / 2
  | Sum.inr (0, 0) => 1 / 2
  | Sum.inr (1, 1) => 1 / 2
  | _ => 0

/-- Integral edge vector `(x̄, ȳ)` on `Fin 2 × Fin 2` upgrading supplier `0` and matching
`i ↦ i`. -/
def sec2IntVec : AssignEdge (Fin 2) (Fin 2) → ℝ :=
  chiMatching ({0} : Finset (Fin 2)) (Equiv.refl (Fin 2))

lemma lpObj_sec2FracVec : lpObj sec2Instance sec2FracVec = 3 := by
  simp [lpObj, sec2Instance, sec2FracVec, Fin.sum_univ_two]
  norm_num

lemma lpObj_sec2IntVec : lpObj sec2Instance sec2IntVec = 3 := by
  simp [lpObj, sec2Instance, sec2IntVec, chiMatching, Fin.sum_univ_two]

lemma not_isIntegralVec_sec2FracVec : ¬ isIntegralVec sec2FracVec := by
  intro hint
  rcases hint (redEdge 0 1) with h0 | h1
  · simp [sec2FracVec] at h0
  · simp [sec2FracVec] at h1

lemma isIntegralVec_sec2IntVec : isIntegralVec sec2IntVec := by
  exact isIntegralVec_chiMatching _ _

/-- The fractional point `sec2FracVec` is an optimal LP solution for `sec2Instance`. -/
theorem isOptimalLP_sec2FracVec : IsOptimalLP sec2Instance sec2FracVec := by
  refine ⟨⟨⟨fun e ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩, ?_⟩, fun w hw ↦ ?_⟩
  · rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
      simp [sec2FracVec]
  · fin_cases j <;> simp [sec2FracVec, Fin.sum_univ_two] <;> norm_num
  · fin_cases i <;> simp [sec2FracVec, Fin.sum_univ_two] <;> norm_num
  · simp [redWeight, sec2FracVec, sec2Instance, Fin.sum_univ_two]
    norm_num
  · rw [lpObj_sec2FracVec]
    have hc0 : w (Sum.inl (0, 0)) + w (Sum.inr (0, 0)) +
        (w (Sum.inl (1, 0)) + w (Sum.inr (1, 0))) = 1 := by
      simpa [Fin.sum_univ_two] using hw.1.2.1 0
    have hc1 : w (Sum.inl (0, 1)) + w (Sum.inr (0, 1)) +
        (w (Sum.inl (1, 1)) + w (Sum.inr (1, 1))) = 1 := by
      simpa [Fin.sum_univ_two] using hw.1.2.1 1
    have hr0 : w (Sum.inl (0, 0)) + w (Sum.inr (0, 0)) +
        (w (Sum.inl (0, 1)) + w (Sum.inr (0, 1))) = 1 := by
      simpa [Fin.sum_univ_two] using hw.1.2.2 0
    have hred : w (Sum.inl (0, 0)) + w (Sum.inl (0, 1)) +
        (w (Sum.inl (1, 0)) + w (Sum.inl (1, 1))) ≤ 1 := by
      simpa [redWeight, sec2Instance, Fin.sum_univ_two] using hw.2
    have hobj : lpObj sec2Instance w =
        2 * w (Sum.inl (1, 0)) + 2 * w (Sum.inl (1, 1)) + w (Sum.inr (0, 0)) +
        w (Sum.inr (0, 1)) + 3 * w (Sum.inr (1, 0)) + 3 * w (Sum.inr (1, 1)) := by
      simp [lpObj, sec2Instance, Fin.sum_univ_two]
      ring
    linarith

/-- The integral point `sec2IntVec` is an optimal LP solution for `sec2Instance`. -/
theorem isOptimalLP_sec2IntVec : IsOptimalLP sec2Instance sec2IntVec := by
  refine ⟨(chiMatching_mem_lpPolytope_iff sec2Instance {0} (Equiv.refl (Fin 2))).mpr (by decide),
    fun w hw ↦ ?_⟩
  rw [lpObj_sec2IntVec, ← lpObj_sec2FracVec]
  exact isOptimalLP_sec2FracVec.2 w hw

/-- The fractional optimal solution `sec2FracVec` is an extreme point (vertex) of
`lpPolytope sec2Instance`. -/
theorem sec2FracVec_mem_extremePoints :
    sec2FracVec ∈ Set.extremePoints ℝ (lpPolytope sec2Instance) := by
  refine ⟨isOptimalLP_sec2FracVec.1, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxy
  have hzero : ∀ e, sec2FracVec e = 0 → x e = 0 ∧ y e = 0 := by
    intro e he
    have hcomb_e : a * x e + b * y e = 0 := by
      have h := congrFun hcomb e
      simpa [he] using h
    exact ⟨by nlinarith [hx.1.1 e, hy.1.1 e], by nlinarith [hx.1.1 e, hy.1.1 e]⟩
  have hred_comb : a * redWeight x + b * redWeight y = 1 := by
    have h1 : redWeight (a • x + b • y) = redWeight sec2FracVec := congrArg redWeight hcomb
    rw [redWeight_add, redWeight_smul, redWeight_smul] at h1
    have h2 : redWeight sec2FracVec = 1 := by
      simp [redWeight, sec2FracVec, Fin.sum_univ_two]
      norm_num
    linarith
  have hred_x : redWeight x = 1 := by
    have hle_x : redWeight x ≤ 1 := by simpa [sec2Instance] using hx.2
    have hle_y : redWeight y ≤ 1 := by simpa [sec2Instance] using hy.2
    have ha_le : a * redWeight x ≤ a * 1 := mul_le_mul_of_nonneg_left hle_x ha.le
    have hb_le : b * redWeight y ≤ b * 1 := mul_le_mul_of_nonneg_left hle_y hb.le
    have ha_eq : a * redWeight x = a := by linarith
    exact mul_left_cancel₀ ha.ne' (by linarith)
  have hcoord : ∀ u ∈ lpPolytope sec2Instance, redWeight u = 1 →
      (∀ e, sec2FracVec e = 0 → u e = 0) → u = sec2FracVec := by
    intro u hu hured hu0
    have hr00 : u (Sum.inl (0, 0)) = 0 := hu0 _ (by simp [sec2FracVec])
    have hr11 : u (Sum.inl (1, 1)) = 0 := hu0 _ (by simp [sec2FracVec])
    have hb01 : u (Sum.inr (0, 1)) = 0 := hu0 _ (by simp [sec2FracVec])
    have hb10 : u (Sum.inr (1, 0)) = 0 := hu0 _ (by simp [sec2FracVec])
    have hc0 : u (Sum.inl (0, 0)) + u (Sum.inr (0, 0)) +
        (u (Sum.inl (1, 0)) + u (Sum.inr (1, 0))) = 1 := by
      simpa [Fin.sum_univ_two] using hu.1.2.1 0
    have hc1 : u (Sum.inl (0, 1)) + u (Sum.inr (0, 1)) +
        (u (Sum.inl (1, 1)) + u (Sum.inr (1, 1))) = 1 := by
      simpa [Fin.sum_univ_two] using hu.1.2.1 1
    have hr0 : u (Sum.inl (0, 0)) + u (Sum.inr (0, 0)) +
        (u (Sum.inl (0, 1)) + u (Sum.inr (0, 1))) = 1 := by
      simpa [Fin.sum_univ_two] using hu.1.2.2 0
    have hred : u (Sum.inl (0, 0)) + u (Sum.inl (0, 1)) +
        (u (Sum.inl (1, 0)) + u (Sum.inl (1, 1))) = 1 := by
      simpa [redWeight, Fin.sum_univ_two] using hured
    ext e
    rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
      simp [sec2FracVec] <;> linarith
  exact hcoord x hx hred_x fun e he ↦ (hzero e he).1

/-- The integral optimal solution `sec2IntVec` is an extreme point (vertex) of
`lpPolytope sec2Instance`. -/
theorem sec2IntVec_mem_extremePoints :
    sec2IntVec ∈ Set.extremePoints ℝ (lpPolytope sec2Instance) := by
  exact chiMatching_mem_extremePoints_lpPolytope sec2Instance {0} (Equiv.refl (Fin 2)) (by decide)

end Section2Witness

end Papers.arxiv_2504_07663
