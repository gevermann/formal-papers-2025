module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Balcázar, "Tight Paths and Tight
   Pairs in Weighted Directed Graphs", arXiv:2506.09966, https://arxiv.org/abs/2506.09966.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2506_09966.TightPairsAlg
public import Papers.arxiv_2506_09966.TightPathsAlg

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Applications, and Sharpness Witnesses (Sections 1, 2.2, 3.2, 5.1)

This module formalizes the self-contained worked examples, sharpness counterexamples, exponential
lower bound, and Subsection 5.1 log-scaling reduction from José Luis Balcázar, *Tight Paths and
Tight Pairs in Weighted Directed Graphs* (`arXiv:2506.09966`).

## Main definitions

* `Papers.arxiv_2506_09966.exampleSimpleGraph`: the 5-vertex acyclic graph of Example 2
  (`\label{ex:simple}`, `main.tex` L92–98).
* `Papers.arxiv_2506_09966.exampleCyclicGraph`: the 5-vertex cyclic graph of Example 3
  (`\label{ex:withcycles}`, `main.tex` L107–120).
* `Papers.arxiv_2506_09966.nonConvexRel`: the 4-element non-convex relation from Subsection 2.2
  (`main.tex` L471–482).
* `Papers.arxiv_2506_09966.IsConfidenceTightPair` and `negLogVertexWeightedDigraph`: the
  multiplicative confidence / basic-antecedent formulation and log-scaling reduction of Subsection
  5.1 (`main.tex` L1235–1262).
* `Papers.arxiv_2506_09966.diamondVertexWeightedGraph`: nontrivial diamond vertex-weighted DAG
  witnessing all Section 1–4 hypotheses simultaneously.

## Main results

* `Papers.arxiv_2506_09966.exampleSimple_tightPaths`: Example 2 (`\label{ex:simple}`,
  `main.tex` L96–97).
* `Papers.arxiv_2506_09966.exampleCyclic_tightPaths_four` and
  `exampleCyclic_tightPaths_five`: Example 3 (`\label{ex:withcycles}`, `main.tex` L112–117).
* `Papers.arxiv_2506_09966.exampleCyclic_tightPaths_card_four_mul`: Subsection 3.2 exponential
  lower bound (`main.tex` L975–987): for every `t : ℕ`, there are exactly `2 ^ t` tight paths
  starting at `A` at threshold `4t`.
* `Papers.arxiv_2506_09966.nonConvexRel_not_convex` and `nonConvexRel_tighten_ne_inter`:
  Subsection 2.2 sharpness counterexample (`main.tex` L471–482).
* `Papers.arxiv_2506_09966.isConfidenceTightPair_iff_isTightPair_negLog`: Subsection 5.1
  log-scaling equivalence (`main.tex` L1241–1261).
-/

public section

namespace Papers.arxiv_2506_09966

open Relation TauCeti

/-! ### Example 2 (`ex:simple`, `main.tex` L92–98) -/

/-- The 5-vertex directed graph of Example 2 (`\label{ex:simple}`, `main.tex` L92–98), with
vertices `0 = A, 1 = B, 2 = C, 3 = D, 4 = E` and edges `(A,B):2`, `(B,C):1`, `(C,E):1`,
`(A,D):1`, `(D,E):2`. -/
def exampleSimpleGraph : WeightedDigraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
  cost u v :=
    if (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 4) then 2 else 1
  cost_pos u v _ := by split_ifs <;> norm_num

private theorem exampleSimple_cost_eval (u v : Fin 5) :
    exampleSimpleGraph.cost u v = if (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 4) then 2 else 1 := rfl

/-- **Example 2 (`ex:simple`, `main.tex` L92–98)**: For threshold `γ = 3`, the tight paths in
`exampleSimpleGraph` are precisely `(A, B, C)`, `(B, C, E)`, and `(A, D, E)`. -/
theorem exampleSimple_tightPaths (l : List (Fin 5)) :
    (∃ u v, ∃ p : exampleSimpleGraph.Walk u v,
        p.vertices = l ∧ exampleSimpleGraph.IsTightPath 3 p) ↔
      l = [0, 1, 2] ∨ l = [1, 2, 4] ∨ l = [0, 3, 4] := by
  have he01 : exampleSimpleGraph.Adj 0 1 := by simp [exampleSimpleGraph]
  have he12 : exampleSimpleGraph.Adj 1 2 := by simp [exampleSimpleGraph]
  have he24 : exampleSimpleGraph.Adj 2 4 := by simp [exampleSimpleGraph]
  have he03 : exampleSimpleGraph.Adj 0 3 := by simp [exampleSimpleGraph]
  have he34 : exampleSimpleGraph.Adj 3 4 := by simp [exampleSimpleGraph]
  constructor
  · rintro ⟨u, v, p, rfl, htight⟩
    obtain ⟨hcost, hleft, hright⟩ := (exampleSimpleGraph.isTightPath_iff 3 p).mp htight
    cases p with
    | nil =>
      fin_cases u
      · have h := hright 1 he01
        simp only [WeightedDigraph.pathCost_nil, exampleSimple_cost_eval] at h; norm_num at h
      · have h := hright 2 he12
        simp only [WeightedDigraph.pathCost_nil, exampleSimple_cost_eval] at h; norm_num at h
      · have h := hright 4 he24
        simp only [WeightedDigraph.pathCost_nil, exampleSimple_cost_eval] at h; norm_num at h
      · have h := hright 4 he34
        simp only [WeightedDigraph.pathCost_nil, exampleSimple_cost_eval] at h; norm_num at h
      · have h := hleft 2 he24
        simp only [WeightedDigraph.pathCost_nil, exampleSimple_cost_eval] at h; norm_num at h
    | @cons x _ p1 e1 =>
      change exampleSimpleGraph.Walk u x at p1
      change exampleSimpleGraph.toDigraph.AdjHom x v at e1
      cases p1 with
      | nil =>
        rcases e1.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h := hright 2 he12
          simp only [WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
            exampleSimple_cost_eval] at h; norm_num at h
        · have h := hleft 0 he01
          simp only [WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
            exampleSimple_cost_eval] at h; norm_num at h
        · have h := hleft 1 he12
          simp only [WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
            exampleSimple_cost_eval] at h; norm_num at h
        · have h := hright 4 he34
          simp only [WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
            exampleSimple_cost_eval] at h; norm_num at h
        · have h := hleft 0 he03
          simp only [WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
            exampleSimple_cost_eval] at h; norm_num at h
      | @cons x2 _ p2 e2 =>
        change exampleSimpleGraph.Walk u x2 at p2
        change exampleSimpleGraph.toDigraph.AdjHom x2 x at e2
        cases p2 with
        | nil =>
          rcases e2.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases e1.down with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
            first | (exfalso; revert h1; decide) | simp
        | @cons x3 _ p3 e3 =>
          change exampleSimpleGraph.Walk u x3 at p3
          change exampleSimpleGraph.toDigraph.AdjHom x3 x2 at e3
          rcases e3.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases e2.down with ⟨h21, rfl⟩ | ⟨h21, rfl⟩ | ⟨h21, rfl⟩ | ⟨h21, rfl⟩ | ⟨h21, rfl⟩ <;>
            first | (exfalso; revert h21; decide) | (
              rcases e1.down with ⟨h11, rfl⟩ | ⟨h11, rfl⟩ | ⟨h11, rfl⟩ | ⟨h11, rfl⟩ |
                  ⟨h11, rfl⟩ <;>
              first | (exfalso; revert h11; decide) | (
                have hnn := exampleSimpleGraph.pathCost_nonneg p3
                simp only [WeightedDigraph.pathCost_cons, exampleSimple_cost_eval] at hcost
                norm_num at hcost
                linarith))
  · rintro (rfl | rfl | rfl)
    · refine ⟨0, 2, ((ArrowWalk.nil 0).cons ⟨he01⟩).cons ⟨he12⟩, by simp, ?_⟩
      rw [exampleSimpleGraph.isTightPath_iff]
      simp only [WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
        exampleSimple_cost_eval]
      refine ⟨by norm_num, fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
      · exfalso
        rcases hu₀ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> revert h <;> decide
      · rcases hv₁ with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
          first | (exfalso; revert h; decide) | norm_num
    · refine ⟨1, 4, ((ArrowWalk.nil 1).cons ⟨he12⟩).cons ⟨he24⟩, by simp, ?_⟩
      rw [exampleSimpleGraph.isTightPath_iff]
      simp only [WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
        exampleSimple_cost_eval]
      refine ⟨by norm_num, fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
      · rcases hu₀ with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
          first | (exfalso; revert h; decide) | norm_num
      · exfalso
        rcases hv₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> revert h <;> decide
    · refine ⟨0, 4, ((ArrowWalk.nil 0).cons ⟨he03⟩).cons ⟨he34⟩, by simp, ?_⟩
      rw [exampleSimpleGraph.isTightPath_iff]
      simp only [WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
        exampleSimple_cost_eval]
      refine ⟨by norm_num, fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
      · exfalso
        rcases hu₀ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> revert h <;> decide
      · exfalso
        rcases hv₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> revert h <;> decide

/-! ### Example 3 (`ex:withcycles`, `main.tex` L107–120) and §3.2 Exponential Lower Bound -/

/-- The 5-vertex cyclic directed graph of Example 3 (`\label{ex:withcycles}`, `main.tex`
L107–120), with vertices `0 = A, 1 = B, 2 = C, 3 = D, 4 = E` and edges `(A,B):2`, `(B,C):1`,
`(C,A):1`, `(A,D):1`, `(D,E):2`, `(E,A):1`. -/
def exampleCyclicGraph : WeightedDigraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 0)
  cost u v :=
    if (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 4) then 2 else 1
  cost_pos u v _ := by split_ifs <;> norm_num

private theorem exampleCyclic_cost_eval (u v : Fin 5) :
    exampleCyclicGraph.cost u v = if (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 4) then 2 else 1 := rfl

private theorem exampleCyclic_cost_ge_one (u v : Fin 5) :
    (1 : ℝ) ≤ exampleCyclicGraph.cost u v := by
  rw [exampleCyclic_cost_eval]
  split_ifs <;> norm_num

private theorem cyclic_e01 : exampleCyclicGraph.Adj 0 1 := by simp [exampleCyclicGraph]
private theorem cyclic_e12 : exampleCyclicGraph.Adj 1 2 := by simp [exampleCyclicGraph]
private theorem cyclic_e20 : exampleCyclicGraph.Adj 2 0 := by simp [exampleCyclicGraph]
private theorem cyclic_e03 : exampleCyclicGraph.Adj 0 3 := by simp [exampleCyclicGraph]
private theorem cyclic_e34 : exampleCyclicGraph.Adj 3 4 := by simp [exampleCyclicGraph]
private theorem cyclic_e40 : exampleCyclicGraph.Adj 4 0 := by simp [exampleCyclicGraph]

/-- The 3-edge loop `A → B → C → A` of cost `4` in `exampleCyclicGraph`. -/
def cyclicLoopZero : exampleCyclicGraph.Walk 0 0 :=
  (((ArrowWalk.nil 0).cons ⟨cyclic_e01⟩).cons ⟨cyclic_e12⟩).cons ⟨cyclic_e20⟩

/-- The 3-edge loop `A → D → E → A` of cost `4` in `exampleCyclicGraph`. -/
def cyclicLoopOne : exampleCyclicGraph.Walk 0 0 :=
  (((ArrowWalk.nil 0).cons ⟨cyclic_e03⟩).cons ⟨cyclic_e34⟩).cons ⟨cyclic_e40⟩

@[simp]
private theorem pathCost_cyclicLoopZero : exampleCyclicGraph.pathCost cyclicLoopZero = 4 := by
  simp only [cyclicLoopZero, WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
    exampleCyclic_cost_eval]
  norm_num

@[simp]
private theorem pathCost_cyclicLoopOne : exampleCyclicGraph.pathCost cyclicLoopOne = 4 := by
  simp only [cyclicLoopOne, WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
    exampleCyclic_cost_eval]
  norm_num

private theorem vertices_cyclicLoopZero : cyclicLoopZero.vertices = [0, 1, 2, 0] := by
  simp [cyclicLoopZero]

private theorem vertices_cyclicLoopOne : cyclicLoopOne.vertices = [0, 3, 4, 0] := by
  simp [cyclicLoopOne]

/-- Walk in `exampleCyclicGraph` from `A` to `A` encoding a `t`-bit string (`false ↦ A-B-C-A`,
`true ↦ A-D-E-A`), as in Section 3.2 (`main.tex` L978–985). -/
def bitLoopWalk : ∀ {t : ℕ}, (Fin t → Bool) → exampleCyclicGraph.Walk 0 0
  | 0, _ => ArrowWalk.nil 0
  | _ + 1, b =>
    (if b 0 then cyclicLoopOne else cyclicLoopZero).comp (bitLoopWalk (fun i ↦ b i.succ))

/-- The walk `bitLoopWalk b` has cost `4 * t`. -/
theorem pathCost_bitLoopWalk {t : ℕ} (b : Fin t → Bool) :
    exampleCyclicGraph.pathCost (bitLoopWalk b) = 4 * (t : ℝ) := by
  induction t with
  | zero => simp [bitLoopWalk]
  | succ t ih =>
    simp only [bitLoopWalk, WeightedDigraph.pathCost_comp, ih]
    cases b 0 <;> simp <;> ring

/-- Different `t`-bit strings produce walks with different vertex lists. -/
theorem bitLoopWalk_vertices_injective (t : ℕ) :
    Function.Injective (fun b : Fin t → Bool ↦ (bitLoopWalk b).vertices) := by
  induction t with
  | zero =>
    intro b₁ b₂ _
    ext i
    exact Fin.elim0 i
  | succ t ih =>
    intro b₁ b₂ heq
    dsimp only at heq
    have hstep : ∀ (b : Fin (t + 1) → Bool),
        (bitLoopWalk b).vertices =
          (if b 0 then [0, 3, 4] else [0, 1, 2]) ++ (bitLoopWalk (fun i ↦ b i.succ)).vertices := by
      intro b
      simp only [bitLoopWalk, ArrowWalk.vertices_comp]
      cases b 0 <;> simp [vertices_cyclicLoopZero, vertices_cyclicLoopOne]
    rw [hstep b₁, hstep b₂] at heq
    have h0 : b₁ 0 = b₂ 0 := by
      cases hb1 : b₁ 0 <;> cases hb2 : b₂ 0 <;> simp [hb1, hb2] at heq ⊢
    have htail : (bitLoopWalk (fun i ↦ b₁ i.succ)).vertices =
        (bitLoopWalk (fun i ↦ b₂ i.succ)).vertices := by
      rw [h0] at heq
      cases b₂ 0 <;> simpa using heq
    have hsucc := ih htail
    ext i
    refine Fin.cases h0 (fun j ↦ congrFun hsucc j) i

/-- Every `t`-bit loop walk is a tight path in `exampleCyclicGraph` for threshold `4t` (`main.tex`
L983–985). -/
theorem isTightPath_bitLoopWalk {t : ℕ} (b : Fin t → Bool) :
    exampleCyclicGraph.IsTightPath (4 * (t : ℝ)) (bitLoopWalk b) := by
  rw [exampleCyclicGraph.isTightPath_iff, pathCost_bitLoopWalk b]
  refine ⟨le_rfl, fun u₀ _ ↦ ?_, fun v₁ _ ↦ ?_⟩
  · linarith [exampleCyclic_cost_ge_one u₀ 0]
  · linarith [exampleCyclic_cost_ge_one 0 v₁]

private theorem cyclic_split_first_three {v : Fin 5} (p : exampleCyclicGraph.Walk 0 v)
    (h3 : 3 ≤ p.length) :
    ∃ p' : exampleCyclicGraph.Walk 0 v,
      p = cyclicLoopZero.comp p' ∨ p = cyclicLoopOne.comp p' := by
  let _ : Quiver (Fin 5) := ⟨exampleCyclicGraph.toDigraph.AdjHom⟩
  obtain ⟨w, p₁, p₂, hp_eq, hp₁_len⟩ :=
    @Quiver.Path.exists_eq_comp_of_le_length (Fin 5) ⟨exampleCyclicGraph.toDigraph.AdjHom⟩
      0 v p 3 h3
  cases p₁ with
  | nil => simp at hp₁_len
  | @cons x₂ _ q₂ f₃ =>
    cases q₂ with
    | nil => simp at hp₁_len
    | @cons x₁ _ q₁ f₂ =>
      cases q₁ with
      | nil => simp at hp₁_len
      | @cons x₀ _ q₀ f₁ =>
        cases q₀ with
        | cons _ _ => simp at hp₁_len
        | nil =>
          have h1 := f₁.down; have h2 := f₂.down; have h3' := f₃.down
          rcases h1 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            first | (exfalso; revert h; decide) | (
              rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ |
                  ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;>
              first | (exfalso; revert h2a; decide) | (
                rcases h3' with ⟨h3a, rfl⟩ | ⟨h3a, rfl⟩ | ⟨h3a, rfl⟩ | ⟨h3a, rfl⟩ |
                    ⟨h3a, rfl⟩ | ⟨h3a, rfl⟩ <;>
                first | (exfalso; revert h3a; decide) | (
                  refine ⟨p₂, ?_⟩
                  first
                  | (left; exact hp_eq)
                  | (right; exact hp_eq))))

/-- **Section 3.2 exact characterization (`main.tex` L975–985)**: For every `t : ℕ`, the tight
paths in `exampleCyclicGraph` starting at vertex `A` (`0`) at threshold `4t` are precisely the
`2^t` walks `bitLoopWalk b` for `b : Fin t → Bool`. -/
theorem exampleCyclic_tightPaths_from_zero_four_mul (t : ℕ) (l : List (Fin 5)) :
    (∃ v, ∃ p : exampleCyclicGraph.Walk 0 v,
        p.vertices = l ∧ exampleCyclicGraph.IsTightPath (4 * (t : ℝ)) p) ↔
      ∃ b : Fin t → Bool, (bitLoopWalk b).vertices = l := by
  constructor
  · rintro ⟨v, p, rfl, htight⟩
    induction t generalizing v with
    | zero =>
      have htight' : exampleCyclicGraph.IsTightPath 0 p := by simpa using htight
      obtain ⟨hcost, -, -⟩ := (exampleCyclicGraph.isTightPath_iff 0 p).mp htight'
      cases p with
      | nil => exact ⟨Fin.elim0, rfl⟩
      | @cons u _ q e =>
        change exampleCyclicGraph.Walk 0 u at q
        change exampleCyclicGraph.toDigraph.AdjHom u v at e
        have h1 := exampleCyclicGraph.pathCost_nonneg q
        have h2 := exampleCyclic_cost_ge_one u v
        rw [WeightedDigraph.pathCost_cons] at hcost
        linarith
    | succ t ih =>
      obtain ⟨hcost, hleft, hright⟩ :=
        (exampleCyclicGraph.isTightPath_iff (4 * ((t + 1 : ℕ) : ℝ)) p).mp htight
      have hge3 : 3 ≤ p.length := by
        by_contra hlt
        push Not at hlt
        cases p with
        | nil =>
          have h := hright 3 cyclic_e03
          simp only [WeightedDigraph.pathCost_nil, exampleCyclic_cost_eval] at h
          norm_num at h
          have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
          linarith
        | @cons x₁ _ p₁ e₁ =>
          change exampleCyclicGraph.Walk 0 x₁ at p₁
          change exampleCyclicGraph.toDigraph.AdjHom x₁ v at e₁
          cases p₁ with
          | nil =>
            rcases e₁.down with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              first | (exfalso; revert h; decide) | (
                first
                | (have hr := hright 2 cyclic_e12)
                | (have hr := hright 4 cyclic_e34)
                rw [WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_nil,
                  exampleCyclic_cost_eval, exampleCyclic_cost_eval] at hr
                norm_num at hr
                have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
                linarith)
          | @cons x₂ _ p₂ e₂ =>
            change exampleCyclicGraph.Walk 0 x₂ at p₂
            change exampleCyclicGraph.toDigraph.AdjHom x₂ x₁ at e₂
            cases p₂ with
            | cons _ _ => simp at hlt; omega
            | nil =>
              rcases e₂.down with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
                first | (exfalso; revert h; decide) | (
                  rcases e₁.down with ⟨h1a, rfl⟩ | ⟨h1a, rfl⟩ | ⟨h1a, rfl⟩ | ⟨h1a, rfl⟩ |
                      ⟨h1a, rfl⟩ | ⟨h1a, rfl⟩ <;>
                  first | (exfalso; revert h1a; decide) | (
                    have hr := hright 0 (by first | exact cyclic_e20 | exact cyclic_e40)
                    rw [WeightedDigraph.pathCost_cons, WeightedDigraph.pathCost_cons,
                      WeightedDigraph.pathCost_nil, exampleCyclic_cost_eval,
                      exampleCyclic_cost_eval, exampleCyclic_cost_eval] at hr
                    norm_num at hr
                    have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
                    linarith))
      obtain ⟨p', hsplit⟩ := cyclic_split_first_three p hge3
      have hp'_tight : exampleCyclicGraph.IsTightPath (4 * (t : ℝ)) p' := by
        have hcost' : exampleCyclicGraph.pathCost p = 4 + exampleCyclicGraph.pathCost p' := by
          rcases hsplit with rfl | rfl <;> simp
        rw [exampleCyclicGraph.isTightPath_iff]
        refine ⟨by push_cast at hcost; linarith, fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
        · have h := hleft u₀ hu₀
          push_cast at h
          linarith
        · have h := hright v₁ hv₁
          push_cast at h
          linarith
      obtain ⟨b', hb'⟩ := ih v p' hp'_tight
      rcases hsplit with rfl | rfl
      · refine ⟨Fin.cons false b', ?_⟩
        simp only [bitLoopWalk, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.cons_succ,
          ArrowWalk.vertices_comp, hb']
      · refine ⟨Fin.cons true b', ?_⟩
        simp only [bitLoopWalk, Fin.cons_zero, ↓reduceIte, Fin.cons_succ,
          ArrowWalk.vertices_comp, hb']
  · rintro ⟨b, rfl⟩
    exact ⟨0, bitLoopWalk b, rfl, isTightPath_bitLoopWalk b⟩

/-- **Section 3.2 exponential lower bound (`main.tex` L975–987)**: In `exampleCyclicGraph` at
threshold `4t`, the set of tight paths starting at `A` has cardinality `2 ^ t`. -/
theorem exampleCyclic_tightPaths_card_four_mul (t : ℕ) :
    (Finset.univ.image (fun b : Fin t → Bool ↦ (bitLoopWalk b).vertices)).card = 2 ^ t ∧
      ∀ l : List (Fin 5),
        l ∈ Finset.univ.image (fun b : Fin t → Bool ↦ (bitLoopWalk b).vertices) ↔
          ∃ v, ∃ p : exampleCyclicGraph.Walk 0 v,
            p.vertices = l ∧ exampleCyclicGraph.IsTightPath (4 * (t : ℝ)) p := by
  refine ⟨?_, fun l ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ (bitLoopWalk_vertices_injective t), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · rw [exampleCyclic_tightPaths_from_zero_four_mul]
    simp

/-- Helper verifying a concrete walk in `exampleCyclicGraph` of known cost `c` is tight at
threshold `γ`. -/
private theorem cyclic_walk_tight_from_list {l : List (Fin 5)} {u v : Fin 5}
    (p : exampleCyclicGraph.Walk u v) (hv : p.vertices = l) (γ c : ℝ)
    (hc : exampleCyclicGraph.pathCost p = c)
    (hcost : c ≤ γ)
    (hleft : ∀ u₀ : Fin 5, exampleCyclicGraph.Adj u₀ u → γ < exampleCyclicGraph.cost u₀ u + c)
    (hright : ∀ v₁ : Fin 5, exampleCyclicGraph.Adj v v₁ → γ < c + exampleCyclicGraph.cost v v₁) :
    ∃ u' v', ∃ q : exampleCyclicGraph.Walk u' v',
      q.vertices = l ∧ exampleCyclicGraph.IsTightPath γ q := by
  refine ⟨u, v, p, hv, (exampleCyclicGraph.isTightPath_iff γ p).mpr ?_⟩
  rw [hc]
  exact ⟨hcost, hleft, hright⟩

/-- Any walk in `exampleCyclicGraph` whose cost equals `γ` is automatically tight at `γ` since all
edge costs are strictly positive. -/
private theorem cyclic_walk_tight_of_cost_eq {l : List (Fin 5)} {u v : Fin 5}
    (p : exampleCyclicGraph.Walk u v) (hv : p.vertices = l) (γ : ℝ)
    (hc : exampleCyclicGraph.pathCost p = γ) :
    ∃ u' v', ∃ q : exampleCyclicGraph.Walk u' v',
      q.vertices = l ∧ exampleCyclicGraph.IsTightPath γ q :=
  cyclic_walk_tight_from_list p hv γ γ hc le_rfl
    (fun u₀ h ↦ by linarith [exampleCyclicGraph.cost_pos h])
    (fun v₁ h ↦ by linarith [exampleCyclicGraph.cost_pos h])

private def cyclicListCost : List (Fin 5) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => exampleCyclicGraph.cost a b + cyclicListCost (b :: t)

private theorem cyclic_pathCost_eq_listCost {u v : Fin 5} (p : exampleCyclicGraph.Walk u v) :
    exampleCyclicGraph.pathCost p = cyclicListCost p.vertices := by
  induction p with
  | nil => simp [cyclicListCost]
  | @cons x y q e ih =>
    change exampleCyclicGraph.Walk u x at q
    change exampleCyclicGraph.toDigraph.AdjHom x y at e
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, WeightedDigraph.pathCost_cons, ih]
    have hne : q.vertices ≠ [] :=
      @Quiver.Path.vertices_ne_nil (Fin 5) ⟨exampleCyclicGraph.toDigraph.AdjHom⟩ u x q
    have hlast : q.vertices.getLast hne = x :=
      @Quiver.Path.vertices_getLast (Fin 5) ⟨exampleCyclicGraph.toDigraph.AdjHom⟩ u x q hne
    suffices haux : ∀ (l : List (Fin 5)) (hl : l ≠ []),
        cyclicListCost (l ++ [y]) = cyclicListCost l + exampleCyclicGraph.cost (l.getLast hl) y by
      rw [haux q.vertices hne, hlast]
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t iht =>
      intro _
      cases t with
      | nil => simp [cyclicListCost]
      | cons b t' =>
        have h1 := iht (List.cons_ne_nil b t')
        simp only [List.cons_append, cyclicListCost,
          List.getLast_cons (List.cons_ne_nil b t')] at h1 ⊢
        linarith

/-- **Example 3, threshold 4 (`ex:withcycles`, `main.tex` L112–115)**: At threshold `4`, the tight
paths in `exampleCyclicGraph` are precisely the 9 listed paths of length 4. -/
theorem exampleCyclic_tightPaths_four (l : List (Fin 5)) :
    (∃ u v, ∃ p : exampleCyclicGraph.Walk u v,
        p.vertices = l ∧ exampleCyclicGraph.IsTightPath 4 p) ↔
      l ∈ ([ [0, 1, 2, 0], [0, 3, 4, 0], [1, 2, 0, 1], [1, 2, 0, 3],
             [2, 0, 1, 2], [2, 0, 3, 4], [3, 4, 0, 3], [4, 0, 3, 4],
             [4, 0, 1, 2] ] : List (List (Fin 5))) := by
  constructor
  · rintro ⟨u, v, p, rfl, htight⟩
    obtain ⟨hcost, hleft, hright⟩ := (exampleCyclicGraph.isTightPath_iff 4 p).mp htight
    have hlen : p.length ≤ 4 := by
      have h := exampleCyclicGraph.length_mul_le_pathCost
        (fun x y _ ↦ exampleCyclic_cost_ge_one x y) p
      exact Nat.cast_le.mp (by linarith : (p.length : ℝ) ≤ 4)
    rw [cyclic_pathCost_eq_listCost p] at hcost hleft hright
    cases p with
    | nil =>
      fin_cases u
      · have h := hright 3 cyclic_e03
        simp only [ArrowWalk.vertices_nil, cyclicListCost, exampleCyclic_cost_eval] at h
        norm_num at h
      · have h := hright 2 cyclic_e12
        simp only [ArrowWalk.vertices_nil, cyclicListCost, exampleCyclic_cost_eval] at h
        norm_num at h
      · have h := hright 0 cyclic_e20
        simp only [ArrowWalk.vertices_nil, cyclicListCost, exampleCyclic_cost_eval] at h
        norm_num at h
      · have h := hright 4 cyclic_e34
        simp only [ArrowWalk.vertices_nil, cyclicListCost, exampleCyclic_cost_eval] at h
        norm_num at h
      · have h := hright 0 cyclic_e40
        simp only [ArrowWalk.vertices_nil, cyclicListCost, exampleCyclic_cost_eval] at h
        norm_num at h
    | @cons x₁ _ p₁ e₁ =>
      change exampleCyclicGraph.Walk u x₁ at p₁
      change exampleCyclicGraph.toDigraph.AdjHom x₁ v at e₁
      cases p₁ with
      | nil =>
        rcases e₁.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h := hright 2 cyclic_e12; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
        · have h := hright 0 cyclic_e20; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
        · have h := hright 3 cyclic_e03; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
        · have h := hright 4 cyclic_e34; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
        · have h := hright 0 cyclic_e40; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
        · have h := hright 3 cyclic_e03; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
      | @cons x₂ _ p₂ e₂ =>
        change exampleCyclicGraph.Walk u x₂ at p₂
        change exampleCyclicGraph.toDigraph.AdjHom x₂ x₁ at e₂
        cases p₂ with
        | nil =>
          rcases e₂.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases e₁.down with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ |
              ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ <;>
          first | (exfalso; revert ha; decide) | (
            first
            | (have h := hright 0 cyclic_e20)
            | (have h := hright 3 cyclic_e03)
            | (have h := hright 2 cyclic_e12)
            | (have h := hright 4 cyclic_e34)
            | (have h := hright 0 cyclic_e40)
            simp [cyclicListCost, exampleCyclic_cost_eval] at h; norm_num at h)
        | @cons x₃ _ p₃ e₃ =>
          change exampleCyclicGraph.Walk u x₃ at p₃
          change exampleCyclicGraph.toDigraph.AdjHom x₃ x₂ at e₃
          cases p₃ with
          | nil =>
            rcases e₃.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases e₂.down with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ |
                ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
            first | (exfalso; revert h2; decide) | (
              rcases e₁.down with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
                  ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
              first | (exfalso; revert h1; decide) | (simp; done) | (
                simp [cyclicListCost, exampleCyclic_cost_eval] at hcost; norm_num at hcost))
          | @cons x₄ _ p₄ e₄ =>
            change exampleCyclicGraph.Walk u x₄ at p₄
            change exampleCyclicGraph.toDigraph.AdjHom x₄ x₃ at e₄
            cases p₄ with
            | cons _ _ => simp at hlen; omega
            | nil =>
              rcases e₄.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases e₃.down with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ |
                  ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ <;>
              first | (exfalso; revert h3; decide) | (
                rcases e₂.down with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ |
                    ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
                first | (exfalso; revert h2; decide) | (
                  rcases e₁.down with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
                      ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                  first | (exfalso; revert h1; decide) | (
                    simp [cyclicListCost, exampleCyclic_cost_eval] at hcost; norm_num at hcost)))
  · intro hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cyclic_walk_tight_of_cost_eq cyclicLoopZero vertices_cyclicLoopZero 4
        pathCost_cyclicLoopZero
    · exact cyclic_walk_tight_of_cost_eq cyclicLoopOne vertices_cyclicLoopOne 4
        pathCost_cyclicLoopOne
    · exact cyclic_walk_tight_of_cost_eq
        ((((ArrowWalk.nil 1).cons ⟨cyclic_e12⟩).cons ⟨cyclic_e20⟩).cons ⟨cyclic_e01⟩)
        (by simp) 4 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_from_list
        ((((ArrowWalk.nil 1).cons ⟨cyclic_e12⟩).cons ⟨cyclic_e20⟩).cons ⟨cyclic_e03⟩)
        (by simp) 4 3 (by simp [exampleCyclic_cost_eval]; norm_num) (by norm_num)
        (fun u₀ h ↦ by
          rw [exampleCyclic_cost_eval]
          fin_cases u₀ <;> simp [exampleCyclicGraph] at h
          norm_num)
        (fun v₁ h ↦ by
          rw [exampleCyclic_cost_eval]
          fin_cases v₁ <;> simp [exampleCyclicGraph] at h
          norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        ((((ArrowWalk.nil 2).cons ⟨cyclic_e20⟩).cons ⟨cyclic_e01⟩).cons ⟨cyclic_e12⟩)
        (by simp) 4 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        ((((ArrowWalk.nil 2).cons ⟨cyclic_e20⟩).cons ⟨cyclic_e03⟩).cons ⟨cyclic_e34⟩)
        (by simp) 4 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        ((((ArrowWalk.nil 3).cons ⟨cyclic_e34⟩).cons ⟨cyclic_e40⟩).cons ⟨cyclic_e03⟩)
        (by simp) 4 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        ((((ArrowWalk.nil 4).cons ⟨cyclic_e40⟩).cons ⟨cyclic_e03⟩).cons ⟨cyclic_e34⟩)
        (by simp) 4 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        ((((ArrowWalk.nil 4).cons ⟨cyclic_e40⟩).cons ⟨cyclic_e01⟩).cons ⟨cyclic_e12⟩)
        (by simp) 4 (by simp [exampleCyclic_cost_eval]; norm_num)

/-- **Example 3, threshold 5 (`ex:withcycles`, `main.tex` L115–117)**: At threshold `5`, there are
9 tight paths in `exampleCyclicGraph`, all of vertex-length 5 except `(D, E, A, B)` (`[3, 4, 0, 1]`)
of vertex-length 4. -/
theorem exampleCyclic_tightPaths_five (l : List (Fin 5)) :
    (∃ u v, ∃ p : exampleCyclicGraph.Walk u v,
        p.vertices = l ∧ exampleCyclicGraph.IsTightPath 5 p) ↔
      l ∈ ([ [0, 1, 2, 0, 3], [0, 3, 4, 0, 3], [1, 2, 0, 1, 2], [1, 2, 0, 3, 4],
             [2, 0, 1, 2, 0], [2, 0, 3, 4, 0], [3, 4, 0, 1], [4, 0, 1, 2, 0],
             [4, 0, 3, 4, 0] ] : List (List (Fin 5))) := by
  constructor
  · rintro ⟨u, v, p, rfl, htight⟩
    obtain ⟨hcost, hleft, hright⟩ := (exampleCyclicGraph.isTightPath_iff 5 p).mp htight
    have hlen : p.length ≤ 5 := by
      have h := exampleCyclicGraph.length_mul_le_pathCost
        (fun x y _ ↦ exampleCyclic_cost_ge_one x y) p
      exact Nat.cast_le.mp (by linarith : (p.length : ℝ) ≤ 5)
    rw [cyclic_pathCost_eq_listCost p] at hcost hleft hright
    cases p with
    | nil =>
      fin_cases u
      · have h := hright 3 cyclic_e03
        simp only [ArrowWalk.vertices_nil, cyclicListCost, exampleCyclic_cost_eval] at h
        norm_num at h
      · have h := hright 2 cyclic_e12
        simp only [ArrowWalk.vertices_nil, cyclicListCost, exampleCyclic_cost_eval] at h
        norm_num at h
      · have h := hright 0 cyclic_e20
        simp only [ArrowWalk.vertices_nil, cyclicListCost, exampleCyclic_cost_eval] at h
        norm_num at h
      · have h := hright 4 cyclic_e34
        simp only [ArrowWalk.vertices_nil, cyclicListCost, exampleCyclic_cost_eval] at h
        norm_num at h
      · have h := hright 0 cyclic_e40
        simp only [ArrowWalk.vertices_nil, cyclicListCost, exampleCyclic_cost_eval] at h
        norm_num at h
    | @cons x₁ _ p₁ e₁ =>
      change exampleCyclicGraph.Walk u x₁ at p₁
      change exampleCyclicGraph.toDigraph.AdjHom x₁ v at e₁
      cases p₁ with
      | nil =>
        rcases e₁.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h := hright 2 cyclic_e12; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
        · have h := hright 0 cyclic_e20; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
        · have h := hright 3 cyclic_e03; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
        · have h := hright 4 cyclic_e34; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
        · have h := hright 0 cyclic_e40; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
        · have h := hright 3 cyclic_e03; simp [cyclicListCost, exampleCyclic_cost_eval] at h
          norm_num at h
      | @cons x₂ _ p₂ e₂ =>
        change exampleCyclicGraph.Walk u x₂ at p₂
        change exampleCyclicGraph.toDigraph.AdjHom x₂ x₁ at e₂
        cases p₂ with
        | nil =>
          rcases e₂.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases e₁.down with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ |
              ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ <;>
          first | (exfalso; revert ha; decide) | (
            first
            | (have h := hright 0 cyclic_e20)
            | (have h := hright 3 cyclic_e03)
            | (have h := hright 2 cyclic_e12)
            | (have h := hright 4 cyclic_e34)
            | (have h := hright 0 cyclic_e40)
            simp [cyclicListCost, exampleCyclic_cost_eval] at h; norm_num at h)
        | @cons x₃ _ p₃ e₃ =>
          change exampleCyclicGraph.Walk u x₃ at p₃
          change exampleCyclicGraph.toDigraph.AdjHom x₃ x₂ at e₃
          cases p₃ with
          | nil =>
            rcases e₃.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases e₂.down with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ |
                ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
            first | (exfalso; revert h2; decide) | (
              rcases e₁.down with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
                  ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
              first | (exfalso; revert h1; decide) | (simp; done) | (
                first
                | (have h := hright 3 cyclic_e03;
                    simp [cyclicListCost, exampleCyclic_cost_eval] at h; linarith)
                | (have h := hright 2 cyclic_e12;
                    simp [cyclicListCost, exampleCyclic_cost_eval] at h; linarith)
                | (have h := hright 0 cyclic_e20;
                    simp [cyclicListCost, exampleCyclic_cost_eval] at h; linarith)
                | (have h := hright 4 cyclic_e34;
                    simp [cyclicListCost, exampleCyclic_cost_eval] at h; linarith)
                | (have h := hright 0 cyclic_e40;
                    simp [cyclicListCost, exampleCyclic_cost_eval] at h; linarith)
                | (have h := hleft 0 cyclic_e03;
                    simp [cyclicListCost, exampleCyclic_cost_eval] at h; linarith)))
          | @cons x₄ _ p₄ e₄ =>
            change exampleCyclicGraph.Walk u x₄ at p₄
            change exampleCyclicGraph.toDigraph.AdjHom x₄ x₃ at e₄
            cases p₄ with
            | nil =>
              rcases e₄.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases e₃.down with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ |
                  ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ <;>
              first | (exfalso; revert h3; decide) | (
                rcases e₂.down with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ |
                    ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
                first | (exfalso; revert h2; decide) | (
                  rcases e₁.down with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
                      ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                  first | (exfalso; revert h1; decide) | (simp; done) | (
                    simp [cyclicListCost, exampleCyclic_cost_eval] at hcost; norm_num at hcost)))
            | @cons x₅ _ p₅ e₅ =>
              change exampleCyclicGraph.Walk u x₅ at p₅
              change exampleCyclicGraph.toDigraph.AdjHom x₅ x₄ at e₅
              cases p₅ with
              | cons _ _ => simp at hlen; omega
              | nil =>
                rcases e₅.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases e₄.down with ⟨h4, rfl⟩ | ⟨h4, rfl⟩ | ⟨h4, rfl⟩ |
                    ⟨h4, rfl⟩ | ⟨h4, rfl⟩ | ⟨h4, rfl⟩ <;>
                first | (exfalso; revert h4; decide) | (
                  rcases e₃.down with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ |
                      ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ <;>
                  first | (exfalso; revert h3; decide) | (
                    rcases e₂.down with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ |
                        ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
                    first | (exfalso; revert h2; decide) | (
                      rcases e₁.down with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
                          ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                      first | (exfalso; revert h1; decide) | (
                        simp [cyclicListCost, exampleCyclic_cost_eval] at hcost
                        norm_num at hcost))))
  · intro hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cyclic_walk_tight_of_cost_eq (cyclicLoopZero.cons ⟨cyclic_e03⟩)
        (by simp [cyclicLoopZero]) 5 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq (cyclicLoopOne.cons ⟨cyclic_e03⟩)
        (by simp [cyclicLoopOne]) 5 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        (((((ArrowWalk.nil 1).cons ⟨cyclic_e12⟩).cons ⟨cyclic_e20⟩).cons
          ⟨cyclic_e01⟩).cons ⟨cyclic_e12⟩)
        (by simp) 5 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        (((((ArrowWalk.nil 1).cons ⟨cyclic_e12⟩).cons ⟨cyclic_e20⟩).cons
          ⟨cyclic_e03⟩).cons ⟨cyclic_e34⟩)
        (by simp) 5 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        (((((ArrowWalk.nil 2).cons ⟨cyclic_e20⟩).cons ⟨cyclic_e01⟩).cons
          ⟨cyclic_e12⟩).cons ⟨cyclic_e20⟩)
        (by simp) 5 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        (((((ArrowWalk.nil 2).cons ⟨cyclic_e20⟩).cons ⟨cyclic_e03⟩).cons
          ⟨cyclic_e34⟩).cons ⟨cyclic_e40⟩)
        (by simp) 5 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        ((((ArrowWalk.nil 3).cons ⟨cyclic_e34⟩).cons ⟨cyclic_e40⟩).cons ⟨cyclic_e01⟩)
        (by simp) 5 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        (((((ArrowWalk.nil 4).cons ⟨cyclic_e40⟩).cons ⟨cyclic_e01⟩).cons
          ⟨cyclic_e12⟩).cons ⟨cyclic_e20⟩)
        (by simp) 5 (by simp [exampleCyclic_cost_eval]; norm_num)
    · exact cyclic_walk_tight_of_cost_eq
        (((((ArrowWalk.nil 4).cons ⟨cyclic_e40⟩).cons ⟨cyclic_e03⟩).cons
          ⟨cyclic_e34⟩).cons ⟨cyclic_e40⟩)
        (by simp) 5 (by simp [exampleCyclic_cost_eval]; norm_num)

/-! ### Subsection 2.2 Non-Convex Sharpness Counterexample (`main.tex` L471–482) -/

/-- The non-convex relation `R = {(1,2), (1,4), (2,3), (3,4)}` on `{1,2,3,4}` (encoded as `Fin 4`)
from Subsection 2.2 (`main.tex` L471–482). -/
def nonConvexRel : Set (Fin 4 × Fin 4) :=
  {(0, 1), (0, 3), (1, 2), (2, 3)}

/-- `nonConvexRel` is not convex with respect to the standard order on `Fin 4` (`main.tex`
L475–477). -/
theorem nonConvexRel_not_convex : ¬ IsConvexRel nonConvexRel := by
  rw [isConvexRel_iff]
  rintro ⟨_, hconv⟩
  have h03 : ((0 : Fin 4), (3 : Fin 4)) ∈ nonConvexRel := by simp [nonConvexRel]
  have h02 : ((0 : Fin 4), (2 : Fin 4)) ∈ nonConvexRel := (hconv (by decide) (by decide) h03).1
  simp [nonConvexRel] at h02

/-- `t(nonConvexRel) = {(1, 4)}` (`main.tex` L478). -/
theorem nonConvexRel_tighten : tighten nonConvexRel = {(0, 3)} := by
  ext ⟨a, b⟩
  rw [mem_tighten_iff]
  simp only [nonConvexRel, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hmem, hmax⟩
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := hmax 0 3 le_rfl (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact absurd h.2 (by decide)
    · exact ⟨rfl, rfl⟩
    · have h := hmax 0 3 (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact absurd h.1 (by decide)
    · have h := hmax 0 3 (by decide) le_rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact absurd h.1 (by decide)
  · rintro ⟨rfl, rfl⟩
    refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun a' b' ha' hb' _ ↦ ?_⟩
    exact ⟨le_antisymm ha' (Fin.zero_le _), le_antisymm (Fin.le_last _) hb'⟩

/-- `t_r(nonConvexRel) = {(1, 4), (2, 3), (3, 4)}` (`main.tex` L479). -/
theorem nonConvexRel_tightenRight :
    tightenRight nonConvexRel = {(0, 3), (1, 2), (2, 3)} := by
  ext ⟨a, b⟩
  rw [mem_tightenRight_iff]
  simp only [nonConvexRel, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hmem, hmax⟩
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := hmax 3 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact absurd h (by decide)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun b' hb' _ ↦ le_antisymm (Fin.le_last _) hb'⟩
    · refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun b' _ hmem ↦ ?_⟩
      rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rfl
      · exact absurd h (by decide)
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun b' hb' _ ↦ le_antisymm (Fin.le_last _) hb'⟩

/-- `t_ℓ(nonConvexRel) = {(1, 2), (1, 4), (2, 3)}` (`main.tex` L480). -/
theorem nonConvexRel_tightenLeft :
    tightenLeft nonConvexRel = {(0, 1), (0, 3), (1, 2)} := by
  ext ⟨a, b⟩
  rw [mem_tightenLeft_iff]
  simp only [nonConvexRel, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hmem, hmin⟩
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · have h := hmin 0 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact absurd h (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, fun a' ha' _ ↦ le_antisymm ha' (Fin.zero_le _)⟩
    · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun a' ha' _ ↦ le_antisymm ha' (Fin.zero_le _)⟩
    · refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun a' _ hmem ↦ ?_⟩
      rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rfl
      · exact absurd h (by decide)

/-- Convexity is essential for Proposition 13: `t(nonConvexRel) ≠ t_r(nonConvexRel) ∩
t_ℓ(nonConvexRel)` (`main.tex` L477–481). -/
theorem nonConvexRel_tighten_ne_inter :
    tighten nonConvexRel ≠ tightenRight nonConvexRel ∩ tightenLeft nonConvexRel := by
  rw [nonConvexRel_tighten, nonConvexRel_tightenRight, nonConvexRel_tightenLeft]
  intro h
  have h12 : ((1 : Fin 4), (2 : Fin 4)) ∈
      ({((0 : Fin 4), (3 : Fin 4)), (1, 2), (2, 3)} : Set (Fin 4 × Fin 4)) ∩
        {(0, 1), (0, 3), (1, 2)} := by
    simp
  rw [← h] at h12
  simp at h12

/-! ### Subsection 5.1 Basic Antecedents and Log-Scaling Equivalence (`main.tex` L1235–1262) -/

section BasicAntecedents

variable {V : Type*}

/-- Multiplicative confidence tight pairs ("basic antecedents", `main.tex` L1254–1264):
for a digraph `D`, strictly decreasing positive supports `s : V → ℝ`, and confidence threshold
`γ' > 0`, a pair `(u, v)` is confidence-tight when `v` is reachable from `u`, `s(v)/s(u) ≥ γ'`,
and every one-edge extension drops confidence strictly below `γ'`. -/
def IsConfidenceTightPair (D : Digraph V) (s : V → ℝ) (γ' : ℝ) (u v : V) : Prop :=
  ReflTransGen D.Adj u v ∧
    γ' ≤ s v / s u ∧
    (∀ u₀, D.Adj u₀ u → s v / s u₀ < γ') ∧
    (∀ v₁, D.Adj v v₁ → s v₁ / s u < γ')

/-- Turning a digraph with strictly decreasing positive supports `s` into a `VertexWeightedDigraph`
by log-scaling vertex weights to `w(v) = -log(s(v))` (`main.tex` L1241–1244, L1260–1261). -/
noncomputable def negLogVertexWeightedDigraph (D : Digraph V) (s : V → ℝ)
    (hs_pos : ∀ v, 0 < s v) (hs_dec : ∀ ⦃u v⦄, D.Adj u v → s v < s u) :
    VertexWeightedDigraph V where
  Adj := D.Adj
  weight v := -Real.log (s v)
  weight_strictMono u v huv := by
    have hlt : Real.log (s v) < Real.log (s u) := Real.log_lt_log (hs_pos v) (hs_dec huv)
    linarith

/-- **Subsection 5.1 log-scaling equivalence (`main.tex` L1241–1261)**: Multiplicative confidence
tight pairs (basic antecedents) at threshold `γ' > 0` coincide with additive tight pairs of the
`-log`-scaled vertex-weighted digraph at threshold `-log γ'`. -/
theorem isConfidenceTightPair_iff_isTightPair_negLog (D : Digraph V) (s : V → ℝ)
    (hs_pos : ∀ v, 0 < s v) (hs_dec : ∀ ⦃u v⦄, D.Adj u v → s v < s u)
    {γ' : ℝ} (hγ' : 0 < γ') (u v : V) :
    IsConfidenceTightPair D s γ' u v ↔
      (negLogVertexWeightedDigraph D s hs_pos hs_dec).IsTightPair (-Real.log γ') u v := by
  rw [VertexWeightedDigraph.isTightPair_iff]
  unfold IsConfidenceTightPair negLogVertexWeightedDigraph
  dsimp only
  have hle_iff : ∀ a b : V, γ' ≤ s b / s a ↔ -Real.log (s b) - -Real.log (s a) ≤ -Real.log γ' := by
    intro a b
    rw [← Real.log_le_log_iff hγ' (div_pos (hs_pos b) (hs_pos a)),
      Real.log_div (hs_pos b).ne' (hs_pos a).ne']
    constructor <;> intro h <;> linarith
  have hlt_iff : ∀ a b : V, s b / s a < γ' ↔ -Real.log γ' < -Real.log (s b) - -Real.log (s a) := by
    intro a b
    rw [← Real.log_lt_log_iff (div_pos (hs_pos b) (hs_pos a)) hγ',
      Real.log_div (hs_pos b).ne' (hs_pos a).ne']
    constructor <;> intro h <;> linarith
  simp only [hle_iff, hlt_iff]

end BasicAntecedents

/-! ### Non-Degenerate Intended-Domain Witnesses -/

/-- A nontrivial diamond vertex-weighted acyclic graph on `Fin 4` with weights `0, 1, 2, 3` and
two distinct paths `0 → 1 → 3` and `0 → 2 → 3` of equal cost `3`. -/
def diamondVertexWeightedGraph : VertexWeightedDigraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)
  weight v := (v.1 : ℝ)
  weight_strictMono u v huv := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- Non-vacuity witness showing `diamondVertexWeightedGraph` has multiple distinct tight paths
connecting the same tight pair `(0, 3)` at threshold `3` (and satisfies all standing hypotheses of
Sections 1–4 simultaneously). -/
theorem diamondVertexWeightedGraph_tightPair_witness :
    diamondVertexWeightedGraph.IsTightPair 3 0 3 ∧
      ∃ (p₁ p₂ : diamondVertexWeightedGraph.toWeightedDigraph.Walk 0 3),
        p₁.vertices ≠ p₂.vertices ∧
        diamondVertexWeightedGraph.toWeightedDigraph.IsTightPath 3 p₁ ∧
        diamondVertexWeightedGraph.toWeightedDigraph.IsTightPath 3 p₂ := by
  have he01 : diamondVertexWeightedGraph.Adj 0 1 := by simp [diamondVertexWeightedGraph]
  have he02 : diamondVertexWeightedGraph.Adj 0 2 := by simp [diamondVertexWeightedGraph]
  have he13 : diamondVertexWeightedGraph.Adj 1 3 := by simp [diamondVertexWeightedGraph]
  have he23 : diamondVertexWeightedGraph.Adj 2 3 := by simp [diamondVertexWeightedGraph]
  have htp : diamondVertexWeightedGraph.IsTightPair 3 0 3 := by
    rw [diamondVertexWeightedGraph.isTightPair_iff]
    refine ⟨ReflTransGen.tail (ReflTransGen.single he01) he13,
      by norm_num [diamondVertexWeightedGraph], fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
    · exfalso; rcases hu₀ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> revert h <;> decide
    · exfalso; rcases hv₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> revert h <;> decide
  let p₁ : diamondVertexWeightedGraph.toWeightedDigraph.Walk 0 3 :=
    ((ArrowWalk.nil 0).cons ⟨he01⟩).cons ⟨he13⟩
  let p₂ : diamondVertexWeightedGraph.toWeightedDigraph.Walk 0 3 :=
    ((ArrowWalk.nil 0).cons ⟨he02⟩).cons ⟨he23⟩
  refine ⟨htp, p₁, p₂, by simp [p₁, p₂],
    (diamondVertexWeightedGraph.isTightPath_iff_isTightPair 3 p₁).mpr htp,
    (diamondVertexWeightedGraph.isTightPath_iff_isTightPair 3 p₂).mpr htp⟩

end Papers.arxiv_2506_09966
