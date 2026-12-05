module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Ferradini, Victor Gitton, V.
   Vilasini, "Cyclic quantum causal modelling with a graph separation theorem", arXiv:2502.04168
   (v1), https://arxiv.org/abs/2502.04168. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_04168.PSepDefs
public import Papers.arxiv_2502_04168.DSepCompleteness
public import Papers.arxiv_2502_04168.FunctionalModels
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Failure of $d$-Separation in Cyclic Graphs and the $p$-Separation Theorem

Formalizes Section 5.2 (`\label{sec:failure_dsep}`, XOR 2-cycle counterexample to $d$-separation
soundness), Section 5.4 cyclic $p$-separation examples (`gencyclic.tex:1329-1392`), and
Theorem 16 Soundness (`\label{theorem: psep_theorem}`, quantum $p$-separation soundness; see
`PSepCompleteness.lean` for Completeness) of `arXiv:2502.04168v1` under standard Lean axioms.
Source discrepancies: none.
-/
public section
namespace Papers.arxiv_2502_04168
open scoped BigOperators
open ProbabilityTheory Relation

/-! ### 1. Section 5.2 XOR 2-Cycle Example and Section 5.4 Cyclic $p$-Separation Examples -/
section CyclicExamples

private lemma isAcyclic_of_nat_rank {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ {a b : V}, D.Adj a b → f a < f b) : D.IsAcyclic := by
  have hlt : ∀ {a b : V}, TransGen D.Adj a b → f a < f b := by
    intro a b hab; induction hab with
    | single h => exact hf h
    | tail _ h ih => exact ih.trans (hf h)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)

/-- Four-vertex cyclic digraph (`\label{eq: dsep_cycle_example}`, `0=v₁, 1=v₂, 2=v₃, 3=v₄`) with
arcs `0 ↔ 1`, `2 → 0`, `3 → 1`. -/
@[expose] def xorCycleDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 1)

lemma xorCycleDigraph_def : xorCycleDigraph =
    ⟨fun u v : Fin 4 ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 1)⟩ := rfl

@[simp, grind =] theorem xorCycleDigraph_adj (u v : Fin 4) :
    xorCycleDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 1) := .rfl

private lemma xorCycle_not_isActive_from_cycle :
    ∀ {u p : Fin 4}, (u = 0 ∨ u = 1) → ∀ (hp : xorCycleDigraph.Adj p u)
      (r : Digraph.SignedWalk xorCycleDigraph u 3),
      ¬ (Digraph.SignedWalk.consFwd hp r).IsActive ∅
  | _, _, hu, _, .nil, _ => by rcases hu with h | h <;> exact absurd h (by decide)
  | _, _, hu, _, @Digraph.SignedWalk.consFwd _ _ _ v' _ h₂ r', hact => by
    have hv' : v' = 0 ∨ v' = 1 := by
      rw [xorCycleDigraph_adj] at h₂
      rcases hu with rfl | rfl <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        first | exact .inl rfl | exact .inr rfl
    rw [Digraph.SignedWalk.isActive_consFwd_consFwd] at hact
    exact xorCycle_not_isActive_from_cycle hv' h₂ r' hact.2
  | _, _, _, _, .consBwd _ _, hact => by simp at hact

/-- In `xorCycleDigraph`, `{2}` and `{3}` are unconditionally $d$-separated
(`gencyclic.tex:1194`). -/
theorem isDSeparated_xorCycleDigraph : xorCycleDigraph.IsDSeparated {2} {3} ∅ := by
  rintro ⟨_, rfl, _, rfl, w, hw⟩
  cases w with
  | @consFwd _ v _ h₁ rest =>
    have hv : v = 0 ∨ v = 1 := by
      rw [xorCycleDigraph_adj] at h₁
      rcases h₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;>
        first | exact .inl rfl | exact absurd h (by decide)
    exact xorCycle_not_isActive_from_cycle hv h₁ rest hw
  | consBwd h₁ _ =>
    rw [xorCycleDigraph_adj] at h₁
    rcases h₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)

/-- Functional causal model on `xorCycleDigraph` (`gencyclic.tex:1197`):
exogenous Bernoulli priors `(p₂, p₃)` at `2, 3` and XOR mechanisms `x₀ = x₂ ⊕ x₁`, `x₁ = x₃ ⊕ x₀`.
-/
noncomputable abbrev xorCycleFCM (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) : FunctionalCausalModel xorCycleDigraph where
  Outcome _ := Bool
  Error _ := Bool
  errorProb
    | 0 | 1 => fun b ↦ if b then 0 else 1
    | 2 => fun b ↦ if b then p₂ else 1 - p₂
    | 3 => fun b ↦ if b then p₃ else 1 - p₃
  errorProb_isProbDist
    | 0 | 1 => isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num, by simp⟩
    | 2 => isProbDist_iff.mpr
        ⟨fun b ↦ by cases b <;> [exact (sub_pos.mpr hp₂.2).le; exact hp₂.1.le], by simp⟩
    | 3 => isProbDist_iff.mpr
        ⟨fun b ↦ by cases b <;> [exact (sub_pos.mpr hp₃.2).le; exact hp₃.1.le], by simp⟩
  mech
    | 0, inp, _ =>
      xor (inp ⟨⟨(2, 0), (xorCycleDigraph_adj 2 0).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩, rfl⟩)
          (inp ⟨⟨(1, 0), (xorCycleDigraph_adj 1 0).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩, rfl⟩)
    | 1, inp, _ =>
      xor (inp ⟨⟨(3, 1), (xorCycleDigraph_adj 3 1).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩, rfl⟩)
          (inp ⟨⟨(0, 1), (xorCycleDigraph_adj 0 1).mpr (.inl ⟨rfl, rfl⟩)⟩, rfl⟩)
    | 2, _, u | 3, _, u => u

/-- Embedded quantum causal model `CM(xorCycleFCM)` on `CausalGraph.allClassicalObserved
xorCycleDigraph`. -/
noncomputable abbrev xorCycleCausalModel (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) :
    CausalModel (CausalGraph.allClassicalObserved xorCycleDigraph) :=
  (xorCycleFCM p₂ p₃ hp₂ hp₃).toCausalModel

private lemma xorCycleFCM_funcWeight_eq (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) (x : (xorCycleFCM p₂ p₃ hp₂ hp₃).JointOutcome) :
    (xorCycleFCM p₂ p₃ hp₂ hp₃).funcWeight x =
      if (x 0 : Bool) = xor (x 2) (x 1) ∧ (x 1 : Bool) = xor (x 3) (x 0) then
        (if (x 2 : Bool) = true then p₂ else 1 - p₂) *
          (if (x 3 : Bool) = true then p₃ else 1 - p₃)
      else 0 := by
  let FCM := xorCycleFCM p₂ p₃ hp₂ hp₃
  rw [FCM.funcWeight_eq_prod_vertexKernel, Fin.prod_univ_four]
  have hk0 : FCM.vertexKernel 0 (fun e ↦ x e.1.1.1) (x 0) =
      if (x 0 : Bool) = xor (x 2) (x 1) then 1 else 0 := by
    rw [FunctionalCausalModel.vertexKernel_def, Fintype.sum_bool]
    simp [FCM, xorCycleFCM]
  have hk1 : FCM.vertexKernel 1 (fun e ↦ x e.1.1.1) (x 1) =
      if (x 1 : Bool) = xor (x 3) (x 0) then 1 else 0 := by
    rw [FunctionalCausalModel.vertexKernel_def, Fintype.sum_bool]
    simp [FCM, xorCycleFCM]
  have hk2 : FCM.vertexKernel 2 (fun e ↦ x e.1.1.1) (x 2) =
      if (x 2 : Bool) = true then p₂ else 1 - p₂ := by
    rw [FunctionalCausalModel.vertexKernel_def, Fintype.sum_bool]
    cases (x 2 : Bool) <;> simp [FCM, xorCycleFCM]
  have hk3 : FCM.vertexKernel 3 (fun e ↦ x e.1.1.1) (x 3) =
      if (x 3 : Bool) = true then p₃ else 1 - p₃ := by
    rw [FunctionalCausalModel.vertexKernel_def, Fintype.sum_bool]
    cases (x 3 : Bool) <;> simp [FCM, xorCycleFCM]
  rw [hk0, hk1, hk2, hk3]
  by_cases h0 : (x 0 : Bool) = xor (x 2) (x 1) <;>
    by_cases h1 : (x 1 : Bool) = xor (x 3) (x 0)
  · rw [ite_eq_left h0, ite_eq_left h1, one_mul, one_mul]
    exact (ite_eq_left ⟨h0, h1⟩).symm
  · rw [ite_eq_right h1, mul_zero, zero_mul, zero_mul]
    exact (ite_eq_right fun h ↦ h1 h.2).symm
  · rw [ite_eq_right h0, zero_mul, zero_mul, zero_mul]
    exact (ite_eq_right fun h ↦ h0 h.1).symm
  · rw [ite_eq_right h0, zero_mul, zero_mul, zero_mul]
    exact (ite_eq_right fun h ↦ h0 h.1).symm

private def fin4BoolEquiv : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) where
  toFun t i := match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private lemma xorCycleFCM_sum_funcWeight_eq (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) :
    ∑ x : (xorCycleFCM p₂ p₃ hp₂ hp₃).JointOutcome,
        (xorCycleFCM p₂ p₃ hp₂ hp₃).funcWeight x =
      2 * (p₂ * p₃ + (1 - p₂) * (1 - p₃)) := by
  simp_rw [xorCycleFCM_funcWeight_eq]
  rw [← fin4BoolEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin4BoolEquiv]
  norm_num; ring

/-- The XOR 2-cycle causal model is consistent for all `p₂, p₃ ∈ (0, 1)`. -/
theorem isConsistent_xorCycleCausalModel (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) :
    (xorCycleCausalModel p₂ p₃ hp₂ hp₃).IsConsistent := by
  rw [FunctionalCausalModel.isConsistent_toCausalModel_iff,
    FunctionalCausalModel.isConsistent_iff_sum_funcWeight_pos, xorCycleFCM_sum_funcWeight_eq]
  have hpos : 0 < p₂ * p₃ + (1 - p₂) * (1 - p₃) :=
    add_pos (mul_pos hp₂.1 hp₃.1) (mul_pos (sub_pos.mpr hp₂.2) (sub_pos.mpr hp₃.2))
  linarith

/-- Exact cyclic joint probability formula for `xorCycleCausalModel`. -/
theorem xorCycleCausalModel_cyclicProb_eq (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) (x : (xorCycleCausalModel p₂ p₃ hp₂ hp₃).JointOutcome) :
    (xorCycleCausalModel p₂ p₃ hp₂ hp₃).cyclicProb x =
      if (x ⟨0, Set.mem_univ _⟩ : Bool) =
          xor (x ⟨2, Set.mem_univ _⟩) (x ⟨1, Set.mem_univ _⟩) ∧
        (x ⟨1, Set.mem_univ _⟩ : Bool) =
          xor (x ⟨3, Set.mem_univ _⟩) (x ⟨0, Set.mem_univ _⟩) then
        ((if (x ⟨2, Set.mem_univ _⟩ : Bool) = true then p₂ else 1 - p₂) *
          (if (x ⟨3, Set.mem_univ _⟩ : Bool) = true then p₃ else 1 - p₃)) /
          (2 * (p₂ * p₃ + (1 - p₂) * (1 - p₃)))
      else 0 := by
  let FCM := xorCycleFCM p₂ p₃ hp₂ hp₃
  let x' : FCM.JointOutcome := FCM.toCausalModelJointOutcomeEquiv x
  have hx' (k : Fin 4) : x' k = x ⟨k, Set.mem_univ _⟩ := rfl
  have hsum : (∑ y : FCM.toCausalModel.JointOutcome, FCM.toCausalModel.cycleWeight y) =
      ∑ z : FCM.JointOutcome, FCM.funcWeight z :=
    (Fintype.sum_equiv FCM.toCausalModelJointOutcomeEquiv _
      (fun z ↦ FCM.toCausalModel.cycleWeight fun v ↦ z v.1) fun _ ↦ rfl).trans
      (Finset.sum_congr rfl fun z _ ↦ FCM.cycleWeight_toCausalModel_eq_funcWeight z)
  have hcw : FCM.toCausalModel.cycleWeight x = FCM.funcWeight x' :=
    FCM.cycleWeight_toCausalModel_eq_funcWeight x'
  rw [CausalModel.cyclicProb_def, hcw, hsum, xorCycleFCM_sum_funcWeight_eq,
    xorCycleFCM_funcWeight_eq]
  simp_rw [hx']
  by_cases h : (x ⟨0, Set.mem_univ _⟩ : Bool) =
      xor (x ⟨2, Set.mem_univ _⟩) (x ⟨1, Set.mem_univ _⟩) ∧
      (x ⟨1, Set.mem_univ _⟩ : Bool) =
      xor (x ⟨3, Set.mem_univ _⟩) (x ⟨0, Set.mem_univ _⟩)
  · rw [ite_eq_left h]; exact (ite_eq_left h).symm
  · rw [ite_eq_right h, zero_div]; exact (ite_eq_right h).symm

/-- Whenever `x₂ ≠ x₃`, `xorCycleCausalModel` assigns cyclic probability `0`
(`gencyclic.tex:1197`). -/
theorem xorCycleCausalModel_cyclicProb_eq_zero_of_ne (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) (x : (xorCycleCausalModel p₂ p₃ hp₂ hp₃).JointOutcome)
    (hne : x ⟨2, Set.mem_univ _⟩ ≠ x ⟨3, Set.mem_univ _⟩) :
    (xorCycleCausalModel p₂ p₃ hp₂ hp₃).cyclicProb x = 0 := by
  rw [xorCycleCausalModel_cyclicProb_eq]
  refine ite_eq_right fun ⟨h0, h1⟩ ↦ hne ?_
  have hb (b0 b1 b2 b3 : Bool) (hb0 : b0 = xor b2 b1) (hb1 : b1 = xor b3 b0) : b2 = b3 := by
    revert b0 b1 b2 b3 hb0 hb1; decide
  exact hb _ _ _ _ h0 h1

/-- Consistent configurations of `xorCycleCausalModel` (in particular with `x₂ = x₃`) have
strictly positive probability. -/
theorem xorCycleCausalModel_cyclicProb_pos_of_consistent (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) (x : (xorCycleCausalModel p₂ p₃ hp₂ hp₃).JointOutcome)
    (h0 : x ⟨0, Set.mem_univ _⟩ = xor (x ⟨2, Set.mem_univ _⟩) (x ⟨1, Set.mem_univ _⟩))
    (h1 : x ⟨1, Set.mem_univ _⟩ = xor (x ⟨3, Set.mem_univ _⟩) (x ⟨0, Set.mem_univ _⟩)) :
    0 < (xorCycleCausalModel p₂ p₃ hp₂ hp₃).cyclicProb x := by
  rw [xorCycleCausalModel_cyclicProb_eq, ite_eq_left ⟨h0, h1⟩]
  refine div_pos (mul_pos ?_ ?_) ?_
  · cases (x ⟨2, Set.mem_univ _⟩ : Bool) <;> simp [hp₂.1, sub_pos.mpr hp₂.2]
  · cases (x ⟨3, Set.mem_univ _⟩ : Bool) <;> simp [hp₃.1, sub_pos.mpr hp₃.2]
  · have := add_pos (mul_pos hp₂.1 hp₃.1) (mul_pos (sub_pos.mpr hp₂.2) (sub_pos.mpr hp₃.2))
    linarith

/-- Exact joint marginal `P(x₂, x₃)` on `{2, 3}` in `xorCycleCausalModel`. -/
theorem xorCycleCausalModel_jointMarginal_eq (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) (x : (xorCycleCausalModel p₂ p₃ hp₂ hp₃).JointOutcome) :
    cylinderMarginal (xorCycleCausalModel p₂ p₃ hp₂ hp₃).cyclicProb
        (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {2, 3}) x =
      if (x ⟨2, Set.mem_univ _⟩ : Bool) = x ⟨3, Set.mem_univ _⟩ then
        ((if (x ⟨2, Set.mem_univ _⟩ : Bool) = true then p₂ else 1 - p₂) *
          (if (x ⟨3, Set.mem_univ _⟩ : Bool) = true then p₃ else 1 - p₃)) /
          (p₂ * p₃ + (1 - p₂) * (1 - p₃))
      else 0 := by
  classical
  let CM := xorCycleCausalModel p₂ p₃ hp₂ hp₃
  let FCM := xorCycleFCM p₂ p₃ hp₂ hp₃
  rw [cylinderMarginal_eq_sum]
  trans ∑ y : Fin 4 → Bool,
      if ∀ v ∈ obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {2, 3},
          y v.1 = x v then CM.cyclicProb (fun v ↦ y v.1) else 0
  · exact Fintype.sum_equiv FCM.toCausalModelJointOutcomeEquiv _ _ fun _ ↦ rfl
  dsimp only [CM]
  simp_rw [xorCycleCausalModel_cyclicProb_eq]
  have hcond (y : Fin 4 → Bool) :
      (∀ v ∈ obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {2, 3},
        y v.1 = x v) ↔
        y 2 = x ⟨2, Set.mem_univ _⟩ ∧ y 3 = x ⟨3, Set.mem_univ _⟩ := by
    constructor
    · intro h
      exact ⟨h ⟨2, Set.mem_univ _⟩ (.inl rfl), h ⟨3, Set.mem_univ _⟩ (.inr rfl)⟩
    · rintro ⟨h2, h3⟩ ⟨v, _⟩ hv
      fin_cases v
      · rw [mem_obsSubset_iff] at hv; simp at hv
      · rw [mem_obsSubset_iff] at hv; simp at hv
      · exact h2
      · exact h3
  simp only [hcond]
  rw [← fin4BoolEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin4BoolEquiv]
  have hpos : 0 < p₂ * p₃ + (1 - p₂) * (1 - p₃) :=
    add_pos (mul_pos hp₂.1 hp₃.1) (mul_pos (sub_pos.mpr hp₂.2) (sub_pos.mpr hp₃.2))
  have hD1 : 1 - p₂ + p₂ * p₃ * 2 - p₃ ≠ 0 := by linarith
  have hD2 : 2 - p₂ * 2 + p₂ * p₃ * 4 - p₃ * 2 ≠ 0 := by linarith
  cases (x ⟨2, Set.mem_univ _⟩ : Bool) <;>
    cases (x ⟨3, Set.mem_univ _⟩ : Bool) <;>
    simp only [Fin.isValue, Equiv.coe_fn_mk, Bool.true_eq_false, Bool.false_eq_true,
      and_self, and_true, and_false, ↓reduceIte, zero_add, add_zero, Bool.bne_true,
      Bool.bne_false, Bool.not_false, bne_self_eq_false] <;>
    (field_simp [hD1, hD2]; ring)

/-- Whenever `x₂ = x₃`, the joint marginal on `{2, 3}` in `xorCycleCausalModel` is strictly
positive. -/
private lemma xorCycleCausalModel_jointMarginal_pos_of_eq (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) (x : (xorCycleCausalModel p₂ p₃ hp₂ hp₃).JointOutcome)
    (heq : @Eq Bool (x ⟨2, Set.mem_univ _⟩) (x ⟨3, Set.mem_univ _⟩)) :
    0 < cylinderMarginal (xorCycleCausalModel p₂ p₃ hp₂ hp₃).cyclicProb
      (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {2, 3}) x := by
  rw [xorCycleCausalModel_jointMarginal_eq, ite_eq_left heq]
  refine div_pos (mul_pos ?_ ?_)
    (add_pos (mul_pos hp₂.1 hp₃.1) (mul_pos (sub_pos.mpr hp₂.2) (sub_pos.mpr hp₃.2)))
  · cases (x ⟨2, Set.mem_univ _⟩ : Bool) <;> simp [hp₂.1, sub_pos.mpr hp₂.2]
  · cases (x ⟨3, Set.mem_univ _⟩ : Bool) <;> simp [hp₃.1, sub_pos.mpr hp₃.2]

/-- Joint marginal of `x₂, x₃` differs from the product of exogenous priors at `(false, true)`
(`gencyclic.tex:1200`). -/
theorem xorCycleCausalModel_jointMarginal_ne_prior (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) (x : (xorCycleCausalModel p₂ p₃ hp₂ hp₃).JointOutcome)
    (hx2 : x ⟨2, Set.mem_univ _⟩ = false) (hx3 : x ⟨3, Set.mem_univ _⟩ = true) :
    cylinderMarginal (xorCycleCausalModel p₂ p₃ hp₂ hp₃).cyclicProb
        (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {2, 3}) x ≠
      (xorCycleFCM p₂ p₃ hp₂ hp₃).errorProb 2 (x ⟨2, Set.mem_univ _⟩) *
        (xorCycleFCM p₂ p₃ hp₂ hp₃).errorProb 3 (x ⟨3, Set.mem_univ _⟩) := by
  rw [xorCycleCausalModel_jointMarginal_eq,
    ite_eq_right (fun h ↦ by rw [hx2, hx3] at h; exact Bool.noConfusion h), hx2, hx3]
  change 0 ≠ (1 - p₂) * p₃
  exact (mul_pos (sub_pos.mpr hp₂.2) hp₃.1).ne

/-- **Violation of $d$-separation soundness** (`\label{sec:failure_dsep}`, `gencyclic.tex:1200`):
although `xorCycleDigraph.IsDSeparated {2} {3} ∅`, the outcomes at `2` and `3` are correlated
under `cyclicProb` for every `(p₂, p₃) ∈ (0, 1)²`. -/
theorem not_configCondIndep_xorCycleCausalModel (p₂ p₃ : ℝ) (hp₂ : 0 < p₂ ∧ p₂ < 1)
    (hp₃ : 0 < p₃ ∧ p₃ < 1) :
    ¬ configCondIndep
        ((xorCycleCausalModel p₂ p₃ hp₂ hp₃).isProbDist_cyclicProb
          (isConsistent_xorCycleCausalModel p₂ p₃ hp₂ hp₃))
        (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {2})
        (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {3})
        (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) ∅) := by
  let CM := xorCycleCausalModel p₂ p₃ hp₂ hp₃
  let hcons := isConsistent_xorCycleCausalModel p₂ p₃ hp₂ hp₃
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint (CM.isProbDist_cyclicProb hcons)
    (disjoint_obsSubset (by simp))]
  push Not
  let xFT : CM.JointOutcome := fun v ↦ match v.1 with | 3 => true | _ => false
  refine ⟨xFT, ?_⟩
  have hL : cylinderMarginal CM.cyclicProb
      (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {2} ∪
        obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {3} ∪
        obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) ∅) xFT = 0 := by
    rw [← obsSubset_union, ← obsSubset_union, Set.union_empty,
      show ({2} ∪ {3} : Set (Fin 4)) = {2, 3} by ext; simp; tauto,
      xorCycleCausalModel_jointMarginal_eq,
      ite_eq_right (fun h ↦ by simp [xFT] at h)]
  have hpos_of_witness {S : Set (Fin 4)} {z : CM.JointOutcome}
      (hcons_z : 0 < CM.cyclicProb z)
      (hm : ∀ v ∈ obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) S, z v = xFT v) :
      0 < cylinderMarginal CM.cyclicProb
        (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) S) xFT := by
    classical
    rw [cylinderMarginal_eq_sum]
    exact hcons_z.trans_le ((ite_eq_left hm).symm.trans_le (Finset.single_le_sum
      (f := fun y ↦
        if ∀ v ∈ obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) S, y v = xFT v
        then CM.cyclicProb y else 0)
      (fun y _ ↦ by split_ifs; exacts [CM.cyclicProb_nonneg y, le_rfl]) (Finset.mem_univ z)))
  have h2_pos : 0 < cylinderMarginal CM.cyclicProb
      (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {2} ∪
        obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) ∅) xFT := by
    rw [← obsSubset_union, Set.union_empty]
    refine hpos_of_witness (z := fun _ ↦ false)
      (xorCycleCausalModel_cyclicProb_pos_of_consistent p₂ p₃ hp₂ hp₃ _ rfl rfl) ?_
    rintro ⟨v, _⟩ rfl; rfl
  have h3_pos : 0 < cylinderMarginal CM.cyclicProb
      (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {3} ∪
        obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) ∅) xFT := by
    rw [← obsSubset_union, Set.union_empty]
    refine hpos_of_witness (z := fun v ↦ match v.1 with | 0 | 2 | 3 => true | 1 => false)
      (xorCycleCausalModel_cyclicProb_pos_of_consistent p₂ p₃ hp₂ hp₃ _ rfl rfl) ?_
    rintro ⟨v, _⟩ rfl; rfl
  rw [hL, zero_mul]
  exact (mul_pos h2_pos h3_pos).ne

/-- Split arc `(0, 1)` in `xorCycleDigraph`. -/
@[expose] def xorArc01 : xorCycleDigraph.arcSet :=
  ⟨(0, 1), (xorCycleDigraph_adj 0 1).mpr (.inl ⟨rfl, rfl⟩)⟩

/-- Split arc `(1, 0)` in `xorCycleDigraph`. -/
@[expose] def xorArc10 : xorCycleDigraph.arcSet :=
  ⟨(1, 0), (xorCycleDigraph_adj 1 0).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩

lemma xorArc01_def : xorArc01 = ⟨(0, 1), (xorCycleDigraph_adj 0 1).mpr (.inl ⟨rfl, rfl⟩)⟩ := rfl
lemma xorArc10_def :
    xorArc10 = ⟨(1, 0), (xorCycleDigraph_adj 1 0).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩ := rfl

private lemma tele_xorCycle_active_of_01 {E_split : Set xorCycleDigraph.arcSet}
    (h01 : xorArc01 ∈ E_split) (h20 : ⟨(2, 0), (xorCycleDigraph_adj 2 0).mpr
      (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩ ∉ E_split)
    (h31 : ⟨(3, 1), (xorCycleDigraph_adj 3 1).mpr
      (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩ ∉ E_split)
    (h1anc : TeleVertex.orig (E_split := E_split) 1 ∈
      (teleDigraph xorCycleDigraph E_split).ancestorSet
        (TeleVertex.orig '' ∅ ∪ postSet E_split)) :
    ¬ (teleDigraph xorCycleDigraph E_split).IsDSeparated
      (TeleVertex.orig '' {2}) (TeleVertex.orig '' {3})
      (TeleVertex.orig '' ∅ ∪ postSet E_split) := by
  intro hsep
  let e01 : E_split := ⟨xorArc01, h01⟩
  have h0post : (teleDigraph xorCycleDigraph E_split).Adj (.orig 0) (.post e01) :=
    (teleDigraph_adj_orig_post 0 e01).mpr
      (congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.1) xorArc01_def)
  have hpre1 : (teleDigraph xorCycleDigraph E_split).Adj (.pre e01) (.orig 1) :=
    (teleDigraph_adj_pre_orig e01 1).mpr
      (congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.2) xorArc01_def)
  let w : Digraph.SignedWalk (teleDigraph xorCycleDigraph E_split) (.orig 2) (.orig 3) :=
    .consFwd ((teleDigraph_adj_orig_orig 2 0).mpr
        ⟨(xorCycleDigraph_adj 2 0).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩))), h20⟩)
      (.consFwd h0post
        (.consBwd ((teleDigraph_adj_pre_post e01 e01).mpr rfl)
          (.consFwd hpre1
            (.consBwd ((teleDigraph_adj_orig_orig 3 1).mpr
              ⟨(xorCycleDigraph_adj 3 1).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩))), h31⟩) .nil))))
  refine hsep ⟨.orig 2, ⟨2, rfl, rfl⟩, .orig 3, ⟨3, rfl, rfl⟩, w, ?_⟩
  dsimp only [w]
  rw [Digraph.SignedWalk.isActive_consFwd_consFwd,
    Digraph.SignedWalk.isActive_consFwd_consBwd,
    Digraph.SignedWalk.isActive_consFwd_consBwd,
    Digraph.SignedWalk.isActive_nil]
  refine ⟨by simp, by simp, ?_, by simp, h1anc, by simp⟩
  exact (teleDigraph xorCycleDigraph E_split).subset_ancestorSet _ (.inr ⟨e01, rfl⟩)

/-- In $G_{\mathrm{tp},1}$ (`E_split = {(0, 1)}`), `2` and `3` are $d$-connected given `postSet`
(`gencyclic.tex:1333-1348, 1371`). -/
theorem not_isDSeparated_tele_xorCycle_01 :
    ¬ (teleDigraph xorCycleDigraph {xorArc01}).IsDSeparated
      (TeleVertex.orig '' {2}) (TeleVertex.orig '' {3})
      (TeleVertex.orig '' ∅ ∪ postSet {xorArc01}) := by
  have h20 : ⟨(2, 0), (xorCycleDigraph_adj 2 0).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩ ∉
      ({xorArc01} : Set xorCycleDigraph.arcSet) := by
    simp [xorArc01_def, Subtype.ext_iff]
  have h31 : ⟨(3, 1), (xorCycleDigraph_adj 3 1).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩ ∉
      ({xorArc01} : Set xorCycleDigraph.arcSet) := by
    simp [xorArc01_def, Subtype.ext_iff]
  have h10 : ⟨(1, 0), (xorCycleDigraph_adj 1 0).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩ ∉
      ({xorArc01} : Set xorCycleDigraph.arcSet) := by
    simp [xorArc01_def, Subtype.ext_iff]
  let e01 : ({xorArc01} : Set xorCycleDigraph.arcSet) := ⟨xorArc01, rfl⟩
  have h10_adj : (teleDigraph xorCycleDigraph {xorArc01}).Adj (.orig 1) (.orig 0) :=
    ⟨(xorCycleDigraph_adj 1 0).mpr (.inr (.inl ⟨rfl, rfl⟩)), h10⟩
  have h0post : (teleDigraph xorCycleDigraph {xorArc01}).Adj (.orig 0) (.post e01) :=
    (teleDigraph_adj_orig_post 0 e01).mpr
      (congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.1) xorArc01_def)
  have hanc : TeleVertex.orig (E_split := {xorArc01}) 1 ∈
      (teleDigraph xorCycleDigraph {xorArc01}).ancestorSet
        (TeleVertex.orig '' ∅ ∪ postSet {xorArc01}) :=
    ⟨.post e01, .inr ⟨e01, rfl⟩, .head h10_adj (.single h0post)⟩
  exact tele_xorCycle_active_of_01 rfl h20 h31 hanc

/-- In $G_{\mathrm{tp},2}$ (`E_split = {(0, 1), (1, 0)}`), `2` and `3` are $d$-connected given
`postSet` (`gencyclic.tex:1353-1371`). -/
theorem not_isDSeparated_tele_xorCycle_both :
    ¬ (teleDigraph xorCycleDigraph {xorArc01, xorArc10}).IsDSeparated
      (TeleVertex.orig '' {2}) (TeleVertex.orig '' {3})
      (TeleVertex.orig '' ∅ ∪ postSet {xorArc01, xorArc10}) := by
  have h20 : ⟨(2, 0), (xorCycleDigraph_adj 2 0).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩ ∉
      ({xorArc01, xorArc10} : Set xorCycleDigraph.arcSet) := by
    simp [xorArc01_def, xorArc10_def, Subtype.ext_iff]
  have h31 : ⟨(3, 1), (xorCycleDigraph_adj 3 1).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩ ∉
      ({xorArc01, xorArc10} : Set xorCycleDigraph.arcSet) := by
    simp [xorArc01_def, xorArc10_def, Subtype.ext_iff]
  let e10 : ({xorArc01, xorArc10} : Set xorCycleDigraph.arcSet) := ⟨xorArc10, .inr rfl⟩
  have h1post : (teleDigraph xorCycleDigraph {xorArc01, xorArc10}).Adj (.orig 1) (.post e10) :=
    (teleDigraph_adj_orig_post 1 e10).mpr
      (congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.1) xorArc10_def)
  have hanc : TeleVertex.orig (E_split := {xorArc01, xorArc10}) 1 ∈
      (teleDigraph xorCycleDigraph {xorArc01, xorArc10}).ancestorSet
        (TeleVertex.orig '' ∅ ∪ postSet {xorArc01, xorArc10}) :=
    ⟨.post e10, .inr ⟨e10, rfl⟩, .single h1post⟩
  exact tele_xorCycle_active_of_01 (.inl rfl) h20 h31 hanc

private def IsActiveDropStart {W : Type*} {D : Digraph W} (Z : Set W) :
    ∀ {u v : W}, Digraph.SignedWalk D u v → Prop
  | _, _, .nil => True
  | _, v, .consFwd _ .nil => v ∉ Z
  | _, _, .consFwd _ (.consFwd h₂ r) => (Digraph.SignedWalk.consFwd h₂ r).IsActive Z
  | _, _, @Digraph.SignedWalk.consFwd _ _ _ m _ _ (.consBwd _ r) =>
      m ∈ D.ancestorSet Z ∧ r.IsActive Z
  | _, _, .consBwd _ r => r.IsActive Z

private lemma isActive_iff_notMem_and_isActiveDropStart {W : Type*} {D : Digraph W}
    {Z : Set W} : ∀ {u v : W} (w : Digraph.SignedWalk D u v),
      w.IsActive Z ↔ u ∉ Z ∧ IsActiveDropStart Z w
  | _, _, .nil => by simp [IsActiveDropStart]
  | _, _, .consFwd _ .nil => by simp [IsActiveDropStart]
  | _, _, .consFwd _ (.consFwd _ _) => by simp [IsActiveDropStart]
  | _, _, .consFwd _ (.consBwd _ _) => by simp [IsActiveDropStart]
  | _, _, .consBwd _ _ => by simp [IsActiveDropStart]

private def StartsBwd {W : Type*} {D : Digraph W} :
    ∀ {u v : W}, Digraph.SignedWalk D u v → Prop
  | _, _, .consBwd _ _ => True
  | _, _, _ => False

private noncomputable def zigZag {V : Type*} {G : Digraph V} (E_split : Set G.arcSet)
    {u w : V} (h : G.Adj u w) :
    Digraph.SignedWalk (teleDigraph G E_split) (.orig u) (.orig w) :=
  @dite _ (⟨(u, w), h⟩ ∈ E_split) (Classical.propDecidable _)
    (fun he ↦ .consFwd ((teleDigraph_adj_orig_post u ⟨⟨(u, w), h⟩, he⟩).mpr rfl)
      (.consBwd ((teleDigraph_adj_pre_post ⟨⟨(u, w), h⟩, he⟩ ⟨⟨(u, w), h⟩, he⟩).mpr rfl)
        (.consFwd ((teleDigraph_adj_pre_orig ⟨⟨(u, w), h⟩, he⟩ w).mpr rfl) .nil)))
    (fun hne ↦ .consFwd ((teleDigraph_adj_orig_orig u w).mpr ⟨h, hne⟩) .nil)

private lemma isActiveDropStart_zigZag_append {V : Type*} {G : Digraph V}
    {E_split : Set G.arcSet} {V₃ : Set V} {x y : V} (h : G.Adj x y)
    {t : TeleVertex E_split} {r : Digraph.SignedWalk (teleDigraph G E_split) (.orig y) t}
    (hr : IsActiveDropStart (TeleVertex.orig '' V₃ ∪ postSet E_split) r)
    (hy : (StartsBwd r → .orig y ∈ (teleDigraph G E_split).ancestorSet
          (TeleVertex.orig '' V₃ ∪ postSet E_split)) ∧
        (¬ StartsBwd r → .orig y ∉ TeleVertex.orig '' V₃ ∪ postSet E_split)) :
    IsActiveDropStart (TeleVertex.orig '' V₃ ∪ postSet E_split) ((zigZag E_split h).append r) ∧
      ¬ StartsBwd ((zigZag E_split h).append r) := by
  let Zq : Set (TeleVertex E_split) := TeleVertex.orig '' V₃ ∪ postSet E_split
  by_cases he : ⟨(x, y), h⟩ ∈ E_split
  · rw [zigZag, dite_eq_left he]
    have hpost : TeleVertex.post ⟨⟨(x, y), h⟩, he⟩ ∈ (teleDigraph G E_split).ancestorSet Zq :=
      Digraph.subset_ancestorSet _ _ (.inr (post_mem_postSet _))
    have hpre : TeleVertex.pre ⟨⟨(x, y), h⟩, he⟩ ∉ Zq := by simp [Zq]
    cases r with
    | nil => exact ⟨⟨hpost, hpre, hy.2 (by simp [StartsBwd])⟩, by simp [StartsBwd]⟩
    | consFwd _ _ =>
      have hr' := (isActive_iff_notMem_and_isActiveDropStart _).mpr ⟨hy.2 (by simp [StartsBwd]), hr⟩
      exact ⟨⟨hpost, hpre, hr'⟩, by simp [StartsBwd]⟩
    | consBwd _ _ => exact ⟨⟨hpost, hpre, hy.1 (by simp [StartsBwd]), hr⟩, by simp [StartsBwd]⟩
  · rw [zigZag, dite_eq_right he]
    cases r with
    | nil => exact ⟨hy.2 (by simp [StartsBwd]), by simp [StartsBwd]⟩
    | consFwd _ _ =>
      exact ⟨(isActive_iff_notMem_and_isActiveDropStart _).mpr
        ⟨hy.2 (by simp [StartsBwd]), hr⟩, by simp [StartsBwd]⟩
    | consBwd _ _ => exact ⟨⟨hy.1 (by simp [StartsBwd]), hr⟩, by simp [StartsBwd]⟩

private lemma isActiveDropStart_zigZagRev_append {V : Type*} {G : Digraph V}
    {E_split : Set G.arcSet} {V₃ : Set V} {x y : V} (h : G.Adj x y)
    {t : TeleVertex E_split} {r : Digraph.SignedWalk (teleDigraph G E_split) (.orig x) t}
    (hr : IsActiveDropStart (TeleVertex.orig '' V₃ ∪ postSet E_split) r)
    (hx : .orig x ∉ TeleVertex.orig '' V₃ ∪ postSet E_split) :
    IsActiveDropStart (TeleVertex.orig '' V₃ ∪ postSet E_split)
      ((zigZag E_split h).reverse.append r) ∧
      StartsBwd ((zigZag E_split h).reverse.append r) := by
  let Zq : Set (TeleVertex E_split) := TeleVertex.orig '' V₃ ∪ postSet E_split
  have hrAct : r.IsActive Zq := (isActive_iff_notMem_and_isActiveDropStart r).mpr ⟨hx, hr⟩
  by_cases he : ⟨(x, y), h⟩ ∈ E_split
  · rw [zigZag, dite_eq_left he]
    have hpost : TeleVertex.post ⟨⟨(x, y), h⟩, he⟩ ∈ (teleDigraph G E_split).ancestorSet Zq :=
      Digraph.subset_ancestorSet _ _ (.inr (post_mem_postSet _))
    have hpre : TeleVertex.pre ⟨⟨(x, y), h⟩, he⟩ ∉ Zq := by simp [Zq]
    simp only [Digraph.SignedWalk.reverse_consFwd, Digraph.SignedWalk.reverse_consBwd,
      Digraph.SignedWalk.reverse_nil, Digraph.SignedWalk.nil_append,
      Digraph.SignedWalk.consBwd_append, Digraph.SignedWalk.consFwd_append,
      IsActiveDropStart, StartsBwd, Digraph.SignedWalk.isActive_consFwd_consBwd]
    exact ⟨⟨hpre, hpost, hrAct⟩, trivial⟩
  · rw [zigZag, dite_eq_right he]
    simpa [IsActiveDropStart, StartsBwd] using hrAct

/-- In `xorCycleDigraph`, `{2}` and `{3}` are NOT unconditionally $p$-separated
(`gencyclic.tex:1372-1374`): any valid split set breaks the 2-cycle and activates a collider. -/
theorem not_isPSeparated_xorCycleDigraph_empty : ¬ IsPSeparated xorCycleDigraph {2} {3} ∅ := by
  rintro ⟨E_split, hsplit, hdsep⟩
  have hor : xorArc01 ∈ E_split ∨ xorArc10 ∈ E_split := by
    by_contra hnone; push Not at hnone
    have h01 : (retainedDigraph xorCycleDigraph E_split).Adj 0 1 := ⟨xorArc01.2, hnone.1⟩
    have h10 : (retainedDigraph xorCycleDigraph E_split).Adj 1 0 := ⟨xorArc10.2, hnone.2⟩
    exact hsplit 0 ((TransGen.single h01).tail h10)
  have h20 : xorCycleDigraph.Adj 2 0 :=
    (xorCycleDigraph_adj 2 0).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have h31 : xorCycleDigraph.Adj 3 1 :=
    (xorCycleDigraph_adj 3 1).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  have hz3 : .orig (E_split := E_split) 3 ∉
      TeleVertex.orig '' (∅ : Set (Fin 4)) ∪ postSet E_split := by simp
  have hz2 : .orig (E_split := E_split) 2 ∉
      TeleVertex.orig '' (∅ : Set (Fin 4)) ∪ postSet E_split := by simp
  have hz1 : .orig (E_split := E_split) 1 ∉
      TeleVertex.orig '' (∅ : Set (Fin 4)) ∪ postSet E_split := by simp
  have hz0 : .orig (E_split := E_split) 0 ∉
      TeleVertex.orig '' (∅ : Set (Fin 4)) ∪ postSet E_split := by simp
  obtain ⟨hdrop3, hsb3⟩ := isActiveDropStart_zigZagRev_append (E_split := E_split) (V₃ := ∅)
    h31 (r := .nil) trivial hz3
  rw [Digraph.SignedWalk.append_nil] at hdrop3 hsb3
  by_cases h01 : xorArc01 ∈ E_split
  · have hanc1 : TeleVertex.orig (E_split := E_split) 1 ∈
        (teleDigraph xorCycleDigraph E_split).ancestorSet
          (TeleVertex.orig '' ∅ ∪ postSet E_split) := by
      by_cases h10 : xorArc10 ∈ E_split
      · exact ⟨.post ⟨xorArc10, h10⟩, .inr (post_mem_postSet _), .single
          ((teleDigraph_adj_orig_post 1 ⟨xorArc10, h10⟩).mpr
            (congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.1) xorArc10_def))⟩
      · exact ⟨.post ⟨xorArc01, h01⟩, .inr (post_mem_postSet _),
          .head ((teleDigraph_adj_orig_orig 1 0).mpr ⟨xorArc10.2, h10⟩)
            (.single ((teleDigraph_adj_orig_post 0 ⟨xorArc01, h01⟩).mpr
              (congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.1) xorArc01_def)))⟩
    obtain ⟨hdrop1, hnsb1⟩ := isActiveDropStart_zigZag_append (E_split := E_split) (V₃ := ∅)
      xorArc01.2 hdrop3 ⟨fun _ ↦ hanc1, fun h ↦ (h hsb3).elim⟩
    obtain ⟨hdrop0, _⟩ := isActiveDropStart_zigZag_append (E_split := E_split) (V₃ := ∅)
      h20 hdrop1 ⟨fun h ↦ (hnsb1 h).elim, fun _ ↦ hz0⟩
    exact hdsep ⟨.orig 2, ⟨2, rfl, rfl⟩, .orig 3, ⟨3, rfl, rfl⟩,
      (zigZag E_split h20).append ((zigZag E_split xorArc01.2).append (zigZag E_split h31).reverse),
      (isActive_iff_notMem_and_isActiveDropStart _).mpr ⟨hz2, hdrop0⟩⟩
  · have h10 : xorArc10 ∈ E_split := hor.resolve_left h01
    have hanc0 : TeleVertex.orig (E_split := E_split) 0 ∈
        (teleDigraph xorCycleDigraph E_split).ancestorSet
          (TeleVertex.orig '' ∅ ∪ postSet E_split) :=
      ⟨.post ⟨xorArc10, h10⟩, .inr (post_mem_postSet _),
        .head ((teleDigraph_adj_orig_orig 0 1).mpr ⟨xorArc01.2, h01⟩)
          (.single ((teleDigraph_adj_orig_post 1 ⟨xorArc10, h10⟩).mpr
            (congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.1) xorArc10_def)))⟩
    obtain ⟨hdrop1, hsb1⟩ := isActiveDropStart_zigZagRev_append (E_split := E_split) (V₃ := ∅)
      xorArc10.2 hdrop3 hz1
    obtain ⟨hdrop0, _⟩ := isActiveDropStart_zigZag_append (E_split := E_split) (V₃ := ∅)
      h20 hdrop1 ⟨fun _ ↦ hanc0, fun h ↦ (h hsb1).elim⟩
    exact hdsep ⟨.orig 2, ⟨2, rfl, rfl⟩, .orig 3, ⟨3, rfl, rfl⟩,
      (zigZag E_split h20).append ((zigZag E_split xorArc10.2).reverse.append
        (zigZag E_split h31).reverse),
      (isActive_iff_notMem_and_isActiveDropStart _).mpr ⟨hz2, hdrop0⟩⟩

/-- Conditioning on `{0, 1}` renders `{2}` and `{3}` $p$-separated in `xorCycleDigraph`
(`gencyclic.tex:1374-1375`). -/
theorem isPSeparated_xorCycleDigraph_zero_one : IsPSeparated xorCycleDigraph {2} {3} {0, 1} := by
  let E : Set xorCycleDigraph.arcSet := {xorArc01, xorArc10}
  have hsplit : IsValidSplitSet xorCycleDigraph E := by
    refine isAcyclic_of_nat_rank (fun | 2 | 3 => 0 | 0 | 1 => 1) fun {u v} ⟨huv, hnot⟩ ↦ ?_
    rw [xorCycleDigraph_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hnot (.inl rfl)).elim
    · exact (hnot (.inr rfl)).elim
    · decide
    · decide
  refine ⟨E, hsplit, ?_⟩
  rw [Digraph.isDSeparated_iff_isMoralSeparated]
  rintro x ⟨_, rfl, rfl⟩ y ⟨_, rfl, rfl⟩ hxA hyA p
  by_contra! havoid
  let Z : Set (TeleVertex E) := TeleVertex.orig '' {0, 1} ∪ postSet E
  let e10 : E := ⟨xorArc10, .inr rfl⟩
  have hZ0 : TeleVertex.orig (E_split := E) 0 ∈ Z := .inl ⟨0, .inl rfl, rfl⟩
  have hZ1 : TeleVertex.orig (E_split := E) 1 ∈ Z := .inl ⟨1, .inr rfl, rfl⟩
  have hstep : ∀ (a b : (teleDigraph xorCycleDigraph E).ancestorSet
      (TeleVertex.orig '' {2} ∪ TeleVertex.orig '' {3} ∪ Z))
      (q : ((teleDigraph xorCycleDigraph E).induce _).moralGraph.Walk a b),
      (∀ v ∈ q.support, (v : TeleVertex E) ∉ Z) →
      (a.1 = .orig 2 ∨ a.1 = .pre e10) → (b.1 = .orig 2 ∨ b.1 = .pre e10) := by
    intro a b q hq ha; induction q with
    | nil => exact ha
    | @cons a w b hadj rest ih =>
      refine ih (fun v hv ↦ hq v (List.mem_cons_of_mem _ hv)) ?_
      have hwZ : (w : TeleVertex E) ∉ Z :=
        hq w (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
      have adj_from_2 {z : TeleVertex E} (hzZ : z ∉ Z)
          (h : (teleDigraph xorCycleDigraph E).Adj (.orig 2) z) : False := by
        cases z with
        | orig v =>
          rcases h.1 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ <;> try exact absurd h' (by decide)
          exact hzZ hZ0
        | pre e => exact h
        | post e => exact hzZ (.inr ⟨e, rfl⟩)
      have adj_to_2 {z : TeleVertex E} (h : (teleDigraph xorCycleDigraph E).Adj z (.orig 2)) :
          False := by
        cases z with
        | orig u =>
          rcases h.1 with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> exact absurd h' (by decide)
        | pre e =>
          rw [teleDigraph_adj_pre_orig] at h
          rcases e.2 with he | he
          · exact absurd ((congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.2) he).symm.trans h)
              (by decide)
          · exact absurd ((congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.2) he).symm.trans h)
              (by decide)
        | post e => exact h
      have adj_to_0 {z : TeleVertex E} (hz : z ≠ .orig 2) (hzZ : z ∉ Z)
          (h : (teleDigraph xorCycleDigraph E).Adj z (.orig 0)) : z = .pre e10 := by
        cases z with
        | orig u =>
          rcases h.1 with ⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h'⟩
          · exact absurd h' (by decide)
          · exact (h.2 (.inr rfl)).elim
          · exact (hz rfl).elim
          · exact absurd h' (by decide)
        | pre e =>
          rw [teleDigraph_adj_pre_orig] at h
          rcases e.2 with he | he
          · exact absurd ((congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.2) he).symm.trans h)
              (by decide)
          · exact congrArg TeleVertex.pre (Subtype.ext he)
        | post e => exact h.elim
      rcases hadj with ⟨hne, hadj_aw | hadj_wa | ⟨c, hac, hwc⟩⟩
      · have h1 := Digraph.induce_adj.mp hadj_aw
        rcases ha with ha2 | ha10
        · rw [ha2] at h1; exact (adj_from_2 hwZ h1).elim
        · rw [ha10] at h1; cases hw : w.1 with
          | orig v =>
            rw [hw] at h1
            have : v = 0 := h1.symm.trans (congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.2)
              xorArc10_def)
            exact (hwZ (hw ▸ this ▸ hZ0)).elim
          | pre e => rw [hw] at h1; exact h1.elim
          | post e => exact (hwZ (hw ▸ .inr ⟨e, rfl⟩)).elim
      · have h1 := Digraph.induce_adj.mp hadj_wa
        rcases ha with ha2 | ha10
        · rw [ha2] at h1; exact (adj_to_2 h1).elim
        · rw [ha10] at h1; exact (teleDigraph_not_adj_pre _ _ h1).elim
      · have hc1 := Digraph.induce_adj.mp hac; have hc2 := Digraph.induce_adj.mp hwc
        rcases ha with ha2 | ha10
        · rw [ha2] at hc1; cases hc : c.1 with
          | orig cv =>
            rw [hc] at hc1 hc2
            have hcv : cv = 0 := by
              rcases hc1.1 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ <;>
                first | rfl | exact absurd h' (by decide)
            subst hcv
            exact .inr (adj_to_0 (fun h ↦ hne (Subtype.ext (ha2.trans h.symm))) hwZ hc2)
          | pre e => rw [hc] at hc1; exact hc1.elim
          | post e =>
            rw [hc, teleDigraph_adj_orig_post] at hc1
            rcases e.2 with he | he
            · exact absurd ((congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.1) he).symm.trans hc1)
                (by decide)
            · exact absurd ((congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.1) he).symm.trans hc1)
                (by decide)
        · rw [ha10] at hc1; cases hc : c.1 with
          | orig cv =>
            rw [hc] at hc1 hc2
            have hcv : cv = 0 := hc1.symm.trans (congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.2)
              xorArc10_def)
            subst hcv
            by_cases hw2 : w.1 = .orig 2
            · exact .inl hw2
            · exact (hne (Subtype.ext (ha10.trans (adj_to_0 hw2 hwZ hc2).symm))).elim
          | pre e => rw [hc] at hc1; exact hc1.elim
          | post e =>
            rw [hc] at hc1 hc2
            have he : e = e10 := hc1.symm; subst he; cases hw : w.1 with
            | orig u =>
              rw [hw] at hc2
              have hu : u = 1 := hc2.symm.trans (congrArg (fun a : xorCycleDigraph.arcSet ↦ a.1.1)
                xorArc10_def)
              exact (hwZ (hw ▸ hu ▸ hZ1)).elim
            | pre e' =>
              rw [hw] at hc2
              have he' : e' = e10 := hc2
              subst he'
              exact (hne (Subtype.ext (ha10.trans hw.symm))).elim
            | post e' => rw [hw] at hc2; exact hc2.elim
  rcases hstep ⟨.orig 2, hxA⟩ ⟨.orig 3, hyA⟩ p havoid (.inl rfl) with h | h
  · exact absurd (TeleVertex.orig.inj h) (by decide)
  · cases h

/-- Five-vertex cyclic collider digraph (`gencyclic.tex:1376-1391`, `0=v₁, 1=v₂, 2=v₃, 3=v₄, 4=v`)
with arcs `0 ↔ 1`, `2 → 0`, `1 → 4`, `3 → 4`. -/
@[expose] def twoCycleColliderDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 4)

lemma twoCycleColliderDigraph_def : twoCycleColliderDigraph =
    ⟨fun u v : Fin 5 ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨
        (u = 3 ∧ v = 4)⟩ := rfl

@[simp, grind =] theorem twoCycleColliderDigraph_adj (u v : Fin 5) :
    twoCycleColliderDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨
        (u = 3 ∧ v = 4) := .rfl

/-- In `twoCycleColliderDigraph`, `{2}` and `{3}` are unconditionally $p$-separated
(`gencyclic.tex:1388-1391`): splitting `{(0, 1), (1, 0)}` leaves the collider at `4` blocked. -/
theorem isPSeparated_twoCycleColliderDigraph :
    IsPSeparated twoCycleColliderDigraph {2} {3} ∅ := by
  let e01 : twoCycleColliderDigraph.arcSet :=
    ⟨(0, 1), (twoCycleColliderDigraph_adj 0 1).mpr (.inl ⟨rfl, rfl⟩)⟩
  let e10 : twoCycleColliderDigraph.arcSet :=
    ⟨(1, 0), (twoCycleColliderDigraph_adj 1 0).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩
  let E : Set twoCycleColliderDigraph.arcSet := {e01, e10}
  have hsplit : IsValidSplitSet twoCycleColliderDigraph E := by
    refine isAcyclic_of_nat_rank (fun | 2 | 3 => 0 | 0 | 1 => 1 | 4 => 2) fun {u v} ⟨huv, hnot⟩ ↦
      ?_
    rw [twoCycleColliderDigraph_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hnot (.inl rfl)).elim
    · exact (hnot (.inr rfl)).elim
    · decide
    · decide
    · decide
  refine ⟨E, hsplit, ?_⟩
  rw [Digraph.isDSeparated_iff_isMoralSeparated]
  rintro x ⟨_, rfl, rfl⟩ y ⟨_, rfl, rfl⟩ hxA hyA p; exfalso
  have hsink4 : (teleDigraph twoCycleColliderDigraph E).IsSink (.orig 4) := by
    intro q hq; cases q with
    | orig v =>
      rcases hq.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    | pre e => exact hq
    | post e =>
      rw [teleDigraph_adj_orig_post] at hq
      rcases e.2 with he | he
      · exact absurd ((congrArg (fun a : twoCycleColliderDigraph.arcSet ↦ a.1.1) he).symm.trans hq)
          (by decide)
      · exact absurd ((congrArg (fun a : twoCycleColliderDigraph.arcSet ↦ a.1.1) he).symm.trans hq)
          (by decide)
  have h4notU : TeleVertex.orig (E_split := E) 4 ∉
      (teleDigraph twoCycleColliderDigraph E).ancestorSet
        (TeleVertex.orig '' {2} ∪ TeleVertex.orig '' {3} ∪ (TeleVertex.orig '' ∅ ∪ postSet E)) := by
    rintro ⟨z, hz, h4z⟩
    rw [hsink4.eq_of_reflTransGen h4z] at hz; simp at hz
  have adj_from_3 {z : TeleVertex E} (h : (teleDigraph twoCycleColliderDigraph E).Adj (.orig 3) z) :
      z = .orig 4 := by
    cases z with
    | orig v =>
      rcases h.1 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ <;>
        first | rfl | exact absurd h' (by decide)
    | pre _ => exact h.elim
    | post e =>
      rw [teleDigraph_adj_orig_post] at h
      rcases e.2 with he | he
      · exact absurd ((congrArg (fun a : twoCycleColliderDigraph.arcSet ↦ a.1.1) he).symm.trans h)
          (by decide)
      · exact absurd ((congrArg (fun a : twoCycleColliderDigraph.arcSet ↦ a.1.1) he).symm.trans h)
          (by decide)
  cases hp : p.reverse with
  | @cons _ w _ hadj _ =>
    rcases hadj with ⟨_, h1 | h1 | ⟨c, hc1, _⟩⟩
    · exact h4notU (adj_from_3 (Digraph.induce_adj.mp h1) ▸ w.2)
    · have h1' := Digraph.induce_adj.mp h1; cases hw : w.1 with
      | orig u =>
        rw [hw] at h1'
        rcases h1'.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      | pre e =>
        rw [hw, teleDigraph_adj_pre_orig] at h1'; rcases e.2 with he | he
        · exact absurd
            ((congrArg (fun a : twoCycleColliderDigraph.arcSet ↦ a.1.2) he).symm.trans h1')
            (by decide)
        · exact absurd
            ((congrArg (fun a : twoCycleColliderDigraph.arcSet ↦ a.1.2) he).symm.trans h1')
            (by decide)
      | post e => rw [hw] at h1'; exact h1'
    · exact h4notU (adj_from_3 (Digraph.induce_adj.mp hc1) ▸ c.2)

end CyclicExamples

/-! ### 2. Theorem 16 Soundness -/
section Theorem16Soundness

private lemma tele_cylinderMarginal_eq {V : Type*} [Fintype V] {CG : CausalGraph V}
    [Fintype CG.observed] [DecidableEq CG.observed] (CM : CausalModel.{_, _, 0, _} CG)
    {E_split : Set CG.graph.arcSet} [Fintype E_split]
    [Fintype (teleCausalGraph CG E_split).observed]
    (hsplit : IsValidSplitSet CG.graph E_split) (hcons : CM.IsConsistent) (S : Set V)
    (x : CM.JointOutcome) :
    let P := TeleProtocolChoice.bell CM E_split
    let CM' := CM.toTeleportationCausalModel E_split P
    let hG' := teleDigraph_isAcyclic hsplit
    cylinderMarginal (CM'.acyclicProb hG')
        (obsSubset (teleCausalGraph CG E_split) (TeleVertex.orig '' S ∪ postSet E_split))
        (postSuccessOutcome (E_split := E_split) (P := P) x) =
      ((∏ e : E_split, (P.prot e).prob) * (∑ z : CM.JointOutcome, CM.cycleWeight z)) *
        cylinderMarginal CM.cyclicProb (obsSubset CG S) x := by
  classical
  intro P CM' hG'
  let c : ℝ := (∏ e : E_split, (P.prot e).prob) * (∑ z : CM.JointOutcome, CM.cycleWeight z)
  rw [cylinderMarginal_eq_sum]
  rw [Fintype.sum_equiv (teleJointOutcomeEquiv CM E_split P) _
    (fun q ↦ if ∀ w ∈ obsSubset (teleCausalGraph CG E_split)
          (TeleVertex.orig '' S ∪ postSet E_split),
        (teleJointOutcomeEquiv CM E_split P).symm q w =
          postSuccessOutcome (E_split := E_split) (P := P) x w
      then CM'.acyclicProb hG' ((teleJointOutcomeEquiv CM E_split P).symm q) else 0)
    fun y' ↦ by simp only [(teleJointOutcomeEquiv CM E_split P).symm_apply_apply]]
  rw [Fintype.sum_prod_type]
  have hcond (y : CM.JointOutcome) (b : E_split → Bool) :
      (∀ w ∈ obsSubset (teleCausalGraph CG E_split) (TeleVertex.orig '' S ∪ postSet E_split),
        (teleJointOutcomeEquiv CM E_split P).symm (y, b) w =
          postSuccessOutcome (E_split := E_split) (P := P) x w) ↔
        (∀ v ∈ obsSubset CG S, y v = x v) ∧ b = fun _ ↦ true := by
    constructor
    · intro h
      refine ⟨fun v hvS ↦ ?_, funext fun e ↦ ?_⟩
      · exact h ⟨.orig v.1, .inl ⟨v.1, v.2, rfl⟩⟩ (.inl ⟨v.1, hvS, rfl⟩)
      · exact h ⟨.post e, .inr ⟨e, rfl⟩⟩ (.inr ⟨e, rfl⟩)
    · rintro ⟨hy, rfl⟩ ⟨w, hw⟩ hwS
      cases w with
      | orig v =>
        rcases hwS with ⟨u, huS, huv⟩ | ⟨_, h⟩
        · rcases TeleVertex.orig.inj huv with rfl
          exact hy ⟨u, (orig_mem_teleObserved_iff E_split).mp hw⟩ huS
        · exact absurd h (by simp)
      | pre e => exact (pre_notMem_teleObserved E_split hw).elim
      | post e => rfl
  simp_rw [hcond]
  have hsum_b (y : CM.JointOutcome) :
      (∑ b : E_split → Bool,
        if (∀ v ∈ obsSubset CG S, y v = x v) ∧ b = fun _ ↦ true
        then CM'.acyclicProb hG' ((teleJointOutcomeEquiv CM E_split P).symm (y, b)) else 0) =
      if ∀ v ∈ obsSubset CG S, y v = x v
      then c * CM.cyclicProb y else 0 := by
    rw [Fintype.sum_eq_single (fun _ ↦ true) fun b hb ↦ ite_eq_right fun h ↦ hb h.2]
    by_cases hy : ∀ v ∈ obsSubset CG S, y v = x v
    · rw [ite_eq_left ⟨hy, rfl⟩, ite_eq_left hy]
      change jointSuccessProb CM hsplit P y = c * CM.cyclicProb y
      rw [jointSuccessProb_eq_prod_prob_mul_cycleWeight CM hsplit P y, CausalModel.cyclicProb_def]
      have hne : (∑ z : CM.JointOutcome, CM.cycleWeight z) ≠ 0 := hcons.ne'
      dsimp only [c]
      field_simp [hne]
    · rw [ite_eq_right fun h ↦ hy h.1, ite_eq_right hy]
  simp_rw [hsum_b]
  rw [cylinderMarginal_eq_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ v ∈ obsSubset CG S, y v = x v
  · rw [ite_eq_left hy, ite_eq_left hy]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

private theorem cyclicProb_configCondIndep_of_isPSeparated_zero {V : Type*} [Fintype V]
    {CG : CausalGraph V} [Fintype CG.observed] [DecidableEq CG.observed]
    (CM : CausalModel.{_, _, 0, _} CG) {V₁ V₂ V₃ : Set V}
    (h12 : Disjoint V₁ V₂) (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃)
    (hV₁ : V₁ ⊆ CG.observed) (hV₂ : V₂ ⊆ CG.observed) (hV₃ : V₃ ⊆ CG.observed)
    (hcons : CM.IsConsistent) (hsep : IsPSeparated CG.graph V₁ V₂ V₃) :
    configCondIndep (CM.isProbDist_cyclicProb hcons)
      (obsSubset CG V₁) (obsSubset CG V₂) (obsSubset CG V₃) := by
  classical
  have _ : Finite CG.graph.arcSet := Set.toFinite _
  obtain ⟨E_split, hsplit, hdsep⟩ := hsep
  have _ : Finite E_split := Set.toFinite _
  let _ : Fintype E_split := Fintype.ofFinite _
  have _ : Finite (teleCausalGraph CG E_split).observed := Subtype.finite
  let _ : Fintype (teleCausalGraph CG E_split).observed := Fintype.ofFinite _
  let P := TeleProtocolChoice.bell CM E_split
  let CM' := CM.toTeleportationCausalModel E_split P
  let hG' := teleDigraph_isAcyclic hsplit
  have hdisj12 :
      Disjoint (TeleVertex.orig '' V₁ : Set (TeleVertex E_split)) (TeleVertex.orig '' V₂) :=
    (Set.disjoint_image_iff orig_injective).mpr h12
  have hdisj13 : Disjoint (TeleVertex.orig '' V₁) (TeleVertex.orig '' V₃ ∪ postSet E_split) :=
    Set.disjoint_union_right.mpr
      ⟨(Set.disjoint_image_iff orig_injective).mpr h13,
       (disjoint_origSet_postSet E_split).mono_left fun _ ⟨v, _, hv⟩ ↦ hv ▸ orig_mem_origSet v⟩
  have hdisj23 : Disjoint (TeleVertex.orig '' V₂) (TeleVertex.orig '' V₃ ∪ postSet E_split) :=
    Set.disjoint_union_right.mpr
      ⟨(Set.disjoint_image_iff orig_injective).mpr h23,
       (disjoint_origSet_postSet E_split).mono_left fun _ ⟨v, _, hv⟩ ↦ hv ▸ orig_mem_origSet v⟩
  have hV₁' : TeleVertex.orig '' V₁ ⊆ (teleCausalGraph CG E_split).observed := by
    rintro _ ⟨v, hv, rfl⟩; exact .inl ⟨v, hV₁ hv, rfl⟩
  have hV₂' : TeleVertex.orig '' V₂ ⊆ (teleCausalGraph CG E_split).observed := by
    rintro _ ⟨v, hv, rfl⟩; exact .inl ⟨v, hV₂ hv, rfl⟩
  have hV₃' : TeleVertex.orig '' V₃ ∪ postSet E_split ⊆ (teleCausalGraph CG E_split).observed := by
    rintro _ (⟨v, hv, rfl⟩ | h)
    · exact .inl ⟨v, hV₃ hv, rfl⟩
    · exact .inr h
  have hci := acyclicProb_configCondIndep_of_isDSeparated hG' CM'
    hdisj12 hdisj13 hdisj23 hV₁' hV₂' hV₃' hdsep
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint (CM'.isProbDist_acyclicProb hG')
    (disjoint_obsSubset hdisj12)] at hci
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint (CM.isProbDist_cyclicProb hcons)
    (disjoint_obsSubset h12)]
  intro x
  have hci_x := hci (postSuccessOutcome (E_split := E_split) (P := P) x)
  rw [← obsSubset_union, ← obsSubset_union, ← obsSubset_union, ← obsSubset_union] at hci_x ⊢
  have hU123 : (TeleVertex.orig '' V₁ ∪ TeleVertex.orig '' V₂ ∪
      (TeleVertex.orig '' V₃ ∪ postSet E_split)) =
      TeleVertex.orig '' (V₁ ∪ V₂ ∪ V₃) ∪ postSet E_split := by
    simp only [Set.image_union, Set.union_assoc]
  have hU13 : (TeleVertex.orig '' V₁ ∪ (TeleVertex.orig '' V₃ ∪ postSet E_split)) =
      TeleVertex.orig '' (V₁ ∪ V₃) ∪ postSet E_split := by
    simp only [Set.image_union, Set.union_assoc]
  have hU23 : (TeleVertex.orig '' V₂ ∪ (TeleVertex.orig '' V₃ ∪ postSet E_split)) =
      TeleVertex.orig '' (V₂ ∪ V₃) ∪ postSet E_split := by
    simp only [Set.image_union, Set.union_assoc]
  rw [hU123, hU13, hU23] at hci_x
  rw [tele_cylinderMarginal_eq CM hsplit hcons (V₁ ∪ V₂ ∪ V₃),
    tele_cylinderMarginal_eq CM hsplit hcons V₃,
    tele_cylinderMarginal_eq CM hsplit hcons (V₁ ∪ V₃),
    tele_cylinderMarginal_eq CM hsplit hcons (V₂ ∪ V₃)] at hci_x
  have hc_pos :
      0 < (∏ e : E_split, (P.prot e).prob) * (∑ z : CM.JointOutcome, CM.cycleWeight z) :=
    mul_pos (Finset.prod_pos fun e _ ↦ (P.prot e).prob_pos) hcons
  have hcc : (∏ e : E_split, (P.prot e).prob) * (∑ z : CM.JointOutcome, CM.cycleWeight z) *
      ((∏ e : E_split, (P.prot e).prob) * (∑ z : CM.JointOutcome, CM.cycleWeight z)) ≠ 0 :=
    (mul_pos hc_pos hc_pos).ne'
  apply mul_left_cancel₀ hcc
  linarith

private noncomputable abbrev lowerObsCausalModel {V : Type*} [Fintype V] {CG : CausalGraph V}
    (CM : CausalModel CG) : CausalModel.{_, _, 0, _} CG where
  EdgeBasis := CM.EdgeBasis
  ObsOutcome v := Fin (Fintype.card (CM.ObsOutcome v))
  obsOutcomeNonempty v := ⟨⟨0, Fintype.card_pos⟩⟩
  ClassicalOutcome := CM.ClassicalOutcome
  classicalBasisEquiv := CM.classicalBasisEquiv
  obsOutBasisEquiv v e he :=
    (Fintype.equivFin (CM.ObsOutcome v)).symm.trans (CM.obsOutBasisEquiv v e he)
  unobsChannel := CM.unobsChannel
  unobs_decohere := CM.unobs_decohere
  obsPOVM v := QuantumInformation.QuantumObservable.mk
    (fun k ↦ CM.obsPOVM v ((Fintype.equivFin (CM.ObsOutcome v)).symm k))
    (fun k ↦ (CM.obsPOVM v).nonneg _)
    (by
      rw [Fintype.sum_equiv (Fintype.equivFin (CM.ObsOutcome v)).symm _ (CM.obsPOVM v)
        fun _ ↦ rfl]
      exact (CM.obsPOVM v).sum_eq_one)

private lemma lowerObsCausalModel_cycleWeight {V : Type*} [Fintype V] {CG : CausalGraph V}
    (CM : CausalModel CG) (x : CM.JointOutcome) :
    (lowerObsCausalModel CM).cycleWeight
        (fun v ↦ Fintype.equivFin (CM.ObsOutcome v) (x v)) =
      CM.cycleWeight x := by
  let eObs (v : CG.observed) := Fintype.equivFin (CM.ObsOutcome v)
  let CM₀ := lowerObsCausalModel CM
  let y : CM₀.JointOutcome := fun v ↦ eObs v (x v)
  have hvert (v : V) (ρ : EdgeOp CM.EdgeBasis (inEdges CG.graph v))
      (b b' : EdgeConfig CM.EdgeBasis (outEdges CG.graph v)) :
      CM₀.vertexCPMap y v ρ b b' = CM.vertexCPMap x v ρ b b' := by
    by_cases hv : v ∈ CG.observed
    · rw [CM₀.vertexCPMap_of_mem_observed y hv, CM.vertexCPMap_of_mem_observed x hv,
        CausalModel.obsCPMap_apply, CausalModel.obsCPMap_apply]
      have hpovm : CM₀.obsPOVM ⟨v, hv⟩ (y ⟨v, hv⟩) = CM.obsPOVM ⟨v, hv⟩ (x ⟨v, hv⟩) :=
        congrArg (CM.obsPOVM ⟨v, hv⟩) ((eObs ⟨v, hv⟩).symm_apply_apply _)
      have hbc : CM₀.broadcastConfig ⟨v, hv⟩ (y ⟨v, hv⟩) =
          CM.broadcastConfig ⟨v, hv⟩ (x ⟨v, hv⟩) := by
        ext e; rw [CausalModel.broadcastConfig_coord, CausalModel.broadcastConfig_coord]
        change CM.classicalBasisEquiv _ (CM.obsOutBasisEquiv ⟨v, hv⟩ e.1 e.2
          ((eObs ⟨v, hv⟩).symm (eObs ⟨v, hv⟩ (x ⟨v, hv⟩)))) = _
        rw [(eObs ⟨v, hv⟩).symm_apply_apply]; rfl
      rw [hpovm, hbc]
    · have hvu : v ∈ CG.unobserved := (CG.mem_observed_or_unobserved v).resolve_left hv
      rw [CM₀.vertexCPMap_of_mem_unobserved y hvu, CM.vertexCPMap_of_mem_unobserved x hvu]
  change CM₀.cycleWeight y = CM.cycleWeight x
  rw [CausalModel.cycleWeight_def, CausalModel.cycleWeight_def,
    CM₀.selfCycle_maxOpenCPMap_eq, CM.selfCycle_maxOpenCPMap_eq]
  exact congrArg Complex.re (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦
    Finset.prod_congr rfl fun v _ ↦ hvert v _ _ _)

private lemma lowerObsCausalModel_cylinderMarginal {V : Type*} [Fintype V] {CG : CausalGraph V}
    [Fintype CG.observed] [DecidableEq CG.observed] (CM : CausalModel CG) (S : Set CG.observed)
    (x : CM.JointOutcome) :
    cylinderMarginal (lowerObsCausalModel CM).cyclicProb S
        (fun v ↦ Fintype.equivFin (CM.ObsOutcome v) (x v)) =
      cylinderMarginal CM.cyclicProb S x := by
  classical
  let eObs (v : CG.observed) := Fintype.equivFin (CM.ObsOutcome v)
  let CM₀ := lowerObsCausalModel CM
  let eJ : CM.JointOutcome ≃ CM₀.JointOutcome :=
    { toFun := fun z v ↦ eObs v (z v)
      invFun := fun z v ↦ (eObs v).symm (z v)
      left_inv := fun z ↦ funext fun v ↦ (eObs v).symm_apply_apply (z v)
      right_inv := fun z ↦ funext fun v ↦ (eObs v).apply_symm_apply (z v) }
  have hcw (z : CM.JointOutcome) : CM₀.cycleWeight (eJ z) = CM.cycleWeight z :=
    lowerObsCausalModel_cycleWeight CM z
  have hsum : (∑ z : CM₀.JointOutcome, CM₀.cycleWeight z) =
      ∑ z : CM.JointOutcome, CM.cycleWeight z :=
    Fintype.sum_equiv eJ.symm _ (fun z ↦ CM.cycleWeight z) fun z ↦ by
      have hz := hcw (eJ.symm z)
      rwa [eJ.apply_symm_apply] at hz
  have hprob (z : CM.JointOutcome) : CM₀.cyclicProb (eJ z) = CM.cyclicProb z := by
    rw [CausalModel.cyclicProb_def, CausalModel.cyclicProb_def, hcw, hsum]
  change cylinderMarginal CM₀.cyclicProb S (eJ x) = cylinderMarginal CM.cyclicProb S x
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
  refine Fintype.sum_equiv eJ.symm _ _ fun z ↦ ?_
  have hcond : (∀ v ∈ S, z v = eJ x v) ↔ ∀ v ∈ S, (eJ.symm z) v = x v :=
    forall₂_congr fun v _ ↦ by
      change z v = eObs v (x v) ↔ (eJ.symm z) v = x v
      exact (eObs v).symm_apply_eq.symm
  by_cases hz : ∀ v ∈ S, (eJ.symm z) v = x v
  · rw [ite_eq_left (hcond.mpr hz), ite_eq_left hz]
    have hp := hprob (eJ.symm z)
    rwa [eJ.apply_symm_apply] at hp
  · rw [ite_eq_right (mt hcond.mp hz), ite_eq_right hz]

/-- **Theorem 16 (Soundness)** (`\label{theorem: psep_theorem}`,
`gencyclic.tex:1232-1235, 3357-3359`): on any finite causal graph `CG` and consistent quantum
causal model `CM`, quantum $p$-separation $(V_1 \perp^p V_2 \mid V_3)_G$ implies conditional
independence $(X_1 \perp\!\!\!\perp X_2 \mid X_3)$ under `CM.cyclicProb`. -/
theorem cyclicProb_configCondIndep_of_isPSeparated {V : Type*} [Fintype V]
    {CG : CausalGraph V} (CM : CausalModel CG) [Fintype CG.observed] [DecidableEq CG.observed]
    {V₁ V₂ V₃ : Set V}
    (h12 : Disjoint V₁ V₂) (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃)
    (hV₁ : V₁ ⊆ CG.observed) (hV₂ : V₂ ⊆ CG.observed) (hV₃ : V₃ ⊆ CG.observed)
    (hcons : CM.IsConsistent) (hsep : IsPSeparated CG.graph V₁ V₂ V₃) :
    configCondIndep (CM.isProbDist_cyclicProb hcons)
      (obsSubset CG V₁) (obsSubset CG V₂) (obsSubset CG V₃) := by
  let eObs (v : CG.observed) := Fintype.equivFin (CM.ObsOutcome v)
  let CM₀ := lowerObsCausalModel CM
  let eJ : CM.JointOutcome ≃ CM₀.JointOutcome :=
    { toFun := fun z v ↦ eObs v (z v)
      invFun := fun z v ↦ (eObs v).symm (z v)
      left_inv := fun z ↦ funext fun v ↦ (eObs v).symm_apply_apply (z v)
      right_inv := fun z ↦ funext fun v ↦ (eObs v).apply_symm_apply (z v) }
  have hsum₀ : (∑ z : CM₀.JointOutcome, CM₀.cycleWeight z) =
      ∑ z : CM.JointOutcome, CM.cycleWeight z :=
    Fintype.sum_equiv eJ.symm _ _ fun z ↦ by
      have hz := lowerObsCausalModel_cycleWeight CM (eJ.symm z)
      have hze : (fun v ↦ eObs v (eJ.symm z v)) = z := funext fun v ↦ (eObs v).apply_symm_apply _
      rwa [hze] at hz
  have hcons₀ : CM₀.IsConsistent := by
    rw [CausalModel.isConsistent_iff, hsum₀]; exact hcons
  have hci₀ :=
    cyclicProb_configCondIndep_of_isPSeparated_zero CM₀ h12 h13 h23 hV₁ hV₂ hV₃ hcons₀ hsep
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint (CM₀.isProbDist_cyclicProb hcons₀)
    (disjoint_obsSubset h12)] at hci₀
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint (CM.isProbDist_cyclicProb hcons)
    (disjoint_obsSubset h12)]
  intro x
  have hci_x := hci₀ (fun v ↦ eObs v (x v))
  dsimp only [CM₀, eObs] at hci_x
  rwa [lowerObsCausalModel_cylinderMarginal, lowerObsCausalModel_cylinderMarginal,
    lowerObsCausalModel_cylinderMarginal, lowerObsCausalModel_cylinderMarginal] at hci_x

end Theorem16Soundness
end Papers.arxiv_2502_04168
