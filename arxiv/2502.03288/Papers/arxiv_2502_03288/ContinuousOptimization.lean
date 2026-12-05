module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Miguel Martínez-Antón,
   "Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization", arXiv:2502.03288,
   https://arxiv.org/abs/2502.03288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03288.ExistenceBounds
public import Papers.arxiv_2502_03288.MinimalMaximal

/-!
# Continuous MILP Formulation (`C-MinMGP`) for Minimal Mediated Graphs (`arXiv:2502.03288`, §2.1)

This module formalizes the continuous mixed integer linear programming formulation `(C-MinMGP)`
of Section 2.1 under standard Lean axioms:
- Variables, feasibility predicate, objective, optimality, and induced geometric digraph
  (`CMinMGPSol`, `IsCMinMGPFeasible`, `cMinMGPObj`, `IsCMinMGPOptimal`, `cMinMGPToGraph`),
  together with soundness of the induced reduced mediated graph.
- Erratum 3 (`cMinMGP_bigM_counterexample`): counterexample disproving the literal big-$M$
  parameter $\Delta = \max_{a \in \mathcal{A}} \|a\|_\infty$ in Theorem 4 (`th:continuous`).
- Sharp repaired Theorem 4 (`theorem4_cMinMGP_exact`) with $\Delta \ge \mathrm{diam}_\infty
  (\mathcal{A})$ (in particular $\Delta = 2 \max_{a \in \mathcal{A}} \|a\|_\infty$) and
  $|V| \ge \nu_{\mathcal{A}}^{\mathrm{rep}}(\mathcal{B})$.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-! ### 1. Continuous MILP `(C-MinMGP)` Formulation -/

/-- Decision variables `(x, y, z)` for the continuous MILP formulation `(C-MinMGP)`. -/
structure CMinMGPSol (d : ℕ) where
  /-- Embedded coordinates $x_v \in \mathbb{R}^d$ for each candidate index $v \in V$. -/
  x : (Fin d → ℝ) → (Fin d → ℝ)
  /-- Binary arc variables $y_{vw} \in \{0, 1\}$. -/
  y : (Fin d → ℝ) → (Fin d → ℝ) → ℕ
  /-- Binary vertex activation variables $z_v \in \{0, 1\}$. -/
  z : (Fin d → ℝ) → ℕ

/-- Feasibility predicate for `(C-MinMGP)` on index set `V` with base set `A`, target set `B`,
big-$M$ parameter `Δ`, and separation tolerance `ε`, matching constraints `(c:1)`–`(c:9b)`. -/
def IsCMinMGPFeasible {d : ℕ} (A B V : Finset (Fin d → ℝ)) (Δ ε : ℝ)
    (sol : CMinMGPSol d) : Prop :=
  (∀ v ∈ V \ A, ∀ w ∈ V, sol.y v w = 0 ∨ sol.y v w = 1) ∧
  (∀ v ∈ V, sol.z v = 0 ∨ sol.z v = 1) ∧
  (∀ v ∈ V \ A, ∀ w ∈ V, sol.y v w ≤ sol.z v) ∧
  (∀ v ∈ V \ A, ∀ w ∈ V, sol.y v w ≤ sol.z w) ∧
  (∀ v ∈ V \ A, ∀ w ∈ V, ∀ u ∈ V, w ≠ u → ∀ i : Fin d,
    sol.x w i + sol.x u i - Δ * (2 - (sol.y v w : ℝ) - (sol.y v u : ℝ)) ≤ 2 * sol.x v i) ∧
  (∀ v ∈ V \ A, ∀ w ∈ V, ∀ u ∈ V, w ≠ u → ∀ i : Fin d,
    2 * sol.x v i ≤ sol.x w i + sol.x u i + Δ * (2 - (sol.y v w : ℝ) - (sol.y v u : ℝ))) ∧
  (∀ v ∈ V, ∀ w ∈ V, v ≠ w →
    ε * ((sol.z v : ℝ) + (sol.z w : ℝ) - 1) ≤ ∑ i : Fin d, |sol.x v i - sol.x w i|) ∧
  (∀ v ∈ V \ A, ∑ w ∈ V, sol.y v w = 2 * sol.z v) ∧
  (∀ v ∈ A ∪ B, sol.x v = v ∧ sol.z v = 1)

theorem isCMinMGPFeasible_iff {d : ℕ} {A B V : Finset (Fin d → ℝ)} {Δ ε : ℝ}
    {sol : CMinMGPSol d} :
    IsCMinMGPFeasible A B V Δ ε sol ↔
      (∀ v ∈ V \ A, ∀ w ∈ V, sol.y v w = 0 ∨ sol.y v w = 1) ∧
      (∀ v ∈ V, sol.z v = 0 ∨ sol.z v = 1) ∧
      (∀ v ∈ V \ A, ∀ w ∈ V, sol.y v w ≤ sol.z v) ∧
      (∀ v ∈ V \ A, ∀ w ∈ V, sol.y v w ≤ sol.z w) ∧
      (∀ v ∈ V \ A, ∀ w ∈ V, ∀ u ∈ V, w ≠ u → ∀ i : Fin d,
        sol.x w i + sol.x u i - Δ * (2 - (sol.y v w : ℝ) - (sol.y v u : ℝ)) ≤ 2 * sol.x v i) ∧
      (∀ v ∈ V \ A, ∀ w ∈ V, ∀ u ∈ V, w ≠ u → ∀ i : Fin d,
        2 * sol.x v i ≤ sol.x w i + sol.x u i + Δ * (2 - (sol.y v w : ℝ) - (sol.y v u : ℝ))) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w →
        ε * ((sol.z v : ℝ) + (sol.z w : ℝ) - 1) ≤ ∑ i : Fin d, |sol.x v i - sol.x w i|) ∧
      (∀ v ∈ V \ A, ∑ w ∈ V, sol.y v w = 2 * sol.z v) ∧
      (∀ v ∈ A ∪ B, sol.x v = v ∧ sol.z v = 1) := by rfl

/-- Objective function `(c:obj)` of `(C-MinMGP)`:
$|\mathcal{A}| + |\mathcal{B}| + \sum_{v \in V \setminus (\mathcal{A} \cup \mathcal{B})} z_v$. -/
noncomputable def cMinMGPObj {d : ℕ} (A B V : Finset (Fin d → ℝ)) (sol : CMinMGPSol d) : ℕ :=
  A.card + B.card + ∑ v ∈ V \ (A ∪ B), sol.z v

theorem cMinMGPObj_def {d : ℕ} (A B V : Finset (Fin d → ℝ)) (sol : CMinMGPSol d) :
    cMinMGPObj A B V sol = A.card + B.card + ∑ v ∈ V \ (A ∪ B), sol.z v := by rfl

/-- Optimality predicate for `(C-MinMGP)`. -/
def IsCMinMGPOptimal {d : ℕ} (A B V : Finset (Fin d → ℝ)) (Δ ε : ℝ)
    (sol : CMinMGPSol d) : Prop :=
  IsCMinMGPFeasible A B V Δ ε sol ∧
  ∀ sol' : CMinMGPSol d, IsCMinMGPFeasible A B V Δ ε sol' →
    cMinMGPObj A B V sol ≤ cMinMGPObj A B V sol'

theorem isCMinMGPOptimal_iff {d : ℕ} {A B V : Finset (Fin d → ℝ)} {Δ ε : ℝ}
    {sol : CMinMGPSol d} :
    IsCMinMGPOptimal A B V Δ ε sol ↔
      IsCMinMGPFeasible A B V Δ ε sol ∧
      ∀ sol' : CMinMGPSol d, IsCMinMGPFeasible A B V Δ ε sol' →
        cMinMGPObj A B V sol ≤ cMinMGPObj A B V sol' := by rfl

/-- The geometric digraph induced by a `(C-MinMGP)` solution `(x, y, z)`. -/
noncomputable def cMinMGPToGraph {d : ℕ} (A V : Finset (Fin d → ℝ))
    (sol : CMinMGPSol d) : GeoDigraph d where
  vertices := (V.filter (fun v => sol.z v = 1)).image sol.x
  digraph := ⟨fun p q => p ≠ q ∧
    ∃ v ∈ V \ A, ∃ w ∈ V, sol.z v = 1 ∧ sol.z w = 1 ∧ sol.y v w = 1 ∧
      sol.x v = p ∧ sol.x w = q⟩
  adj_mem := by
    rintro p q ⟨_, v, hv, w, hw, hzv, hzw, _, rfl, rfl⟩
    exact ⟨Finset.mem_image.mpr ⟨v, mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hzv⟩, rfl⟩,
      Finset.mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, hzw⟩, rfl⟩⟩
  loopless := by
    rw [Digraph.isLoopless_iff]
    intro p hp
    exact hp.1 rfl

@[simp]
theorem cMinMGPToGraph_vertices {d : ℕ} (A V : Finset (Fin d → ℝ)) (sol : CMinMGPSol d) :
    (cMinMGPToGraph A V sol).vertices =
      (V.filter (fun v => sol.z v = 1)).image sol.x := by rfl

theorem cMinMGPToGraph_adj_iff {d : ℕ} (A V : Finset (Fin d → ℝ)) (sol : CMinMGPSol d)
    (p q : Fin d → ℝ) :
    (cMinMGPToGraph A V sol).digraph.Adj p q ↔
      p ≠ q ∧ ∃ v ∈ V \ A, ∃ w ∈ V, sol.z v = 1 ∧ sol.z w = 1 ∧ sol.y v w = 1 ∧
        sol.x v = p ∧ sol.x w = q := by rfl

private theorem cMinMGP_x_injOn_active {d : ℕ} {A B V : Finset (Fin d → ℝ)} {Δ ε : ℝ}
    {sol : CMinMGPSol d} (hfeas : IsCMinMGPFeasible A B V Δ ε sol) (hε : 0 < ε) :
    Set.InjOn sol.x (V.filter (fun v => sol.z v = 1) : Set (Fin d → ℝ)) := by
  rcases isCMinMGPFeasible_iff.mp hfeas with ⟨_, _, _, _, _, _, hc6, _, _⟩
  intro v hv w hw hxy
  rw [Finset.mem_coe, mem_filter] at hv hw
  by_contra hne
  have hsep := hc6 v hv.1 w hw.1 hne
  rw [hv.2, hw.2, hxy] at hsep
  simp only [Nat.cast_one, sub_self, abs_zero, Finset.sum_const_zero] at hsep
  linarith

private theorem cMinMGP_no_self_loop {d : ℕ} {A B V : Finset (Fin d → ℝ)} {Δ ε : ℝ}
    {sol : CMinMGPSol d} (hfeas : IsCMinMGPFeasible A B V Δ ε sol) (hε : 0 < ε)
    {v : Fin d → ℝ} (hv : v ∈ V \ A) : sol.y v v = 0 := by
  rcases isCMinMGPFeasible_iff.mp hfeas with ⟨hc8, hc9a, hc2, hc3, hc4, hc5, hc6, hc1, _⟩
  have hvV : v ∈ V := (mem_sdiff.mp hv).1
  rcases hc8 v hv v hvV with h0 | h1
  · exact h0
  · exfalso
    have hzv : sol.z v = 1 := by
      have hle := hc2 v hv v hvV
      rcases hc9a v hvV with hz0 | hz1 <;> omega
    have hsum := hc1 v hv
    rw [hzv, mul_one] at hsum
    have herase : ∑ w ∈ V.erase v, sol.y v w = 1 := by
      have := Finset.add_sum_erase V (fun w => sol.y v w) hvV
      omega
    have hex : ∃ u ∈ V.erase v, sol.y v u = 1 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ w ∈ V.erase v, sol.y v w = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        rcases hc8 v hv w (Finset.mem_of_mem_erase hw) with h0 | h1'
        · exact h0
        · exact absurd h1' (hall w hw)
      omega
    rcases hex with ⟨u, hu_er, hyu⟩
    have huV : u ∈ V := Finset.mem_of_mem_erase hu_er
    have hvu : v ≠ u := (Finset.ne_of_mem_erase hu_er).symm
    have hzu : sol.z u = 1 := by
      have hle := hc3 v hv u huV
      rcases hc9a u huV with hz0 | hz1 <;> omega
    have hxeq : sol.x v = sol.x u := by
      ext i
      have hlo := hc4 v hv v hvV u huV hvu i
      have hhi := hc5 v hv v hvV u huV hvu i
      rw [h1, hyu] at hlo hhi
      simp only [Nat.cast_one] at hlo hhi
      linarith
    have hsep := hc6 v hvV u huV hvu
    rw [hzv, hzu, hxeq] at hsep
    simp only [Nat.cast_one, sub_self, abs_zero, Finset.sum_const_zero] at hsep
    linarith

/-- For any feasible solution of `(C-MinMGP)` with `0 < ε`, the adjacency relation of
`cMinMGPToGraph A V sol` simplifies to the paper's formula `∃ v ∈ V \ A, ∃ w ∈ V, y_{vw} = 1`. -/
theorem cMinMGPToGraph_adj_iff_of_feasible {d : ℕ} {A B V : Finset (Fin d → ℝ)} {Δ ε : ℝ}
    {sol : CMinMGPSol d} (hfeas : IsCMinMGPFeasible A B V Δ ε sol) (hε : 0 < ε)
    (p q : Fin d → ℝ) :
    (cMinMGPToGraph A V sol).digraph.Adj p q ↔
      ∃ v ∈ V \ A, ∃ w ∈ V, sol.y v w = 1 ∧ sol.x v = p ∧ sol.x w = q := by
  rcases isCMinMGPFeasible_iff.mp hfeas with ⟨_, hc9a, hc2, hc3, _, _, _, _, _⟩
  rw [cMinMGPToGraph_adj_iff]
  constructor
  · rintro ⟨_, v, hv, w, hw, _, _, hy, rfl, rfl⟩
    exact ⟨v, hv, w, hw, hy, rfl, rfl⟩
  · rintro ⟨v, hv, w, hw, hy, rfl, rfl⟩
    have hvV : v ∈ V := (mem_sdiff.mp hv).1
    have hzv : sol.z v = 1 := by
      have hle := hc2 v hv w hw
      rcases hc9a v hvV with hz0 | hz1 <;> omega
    have hzw : sol.z w = 1 := by
      have hle := hc3 v hv w hw
      rcases hc9a w hw with hz0 | hz1 <;> omega
    have hvw : v ≠ w := by
      intro heq
      subst heq
      have h0 := cMinMGP_no_self_loop hfeas hε hv
      omega
    have hne : sol.x v ≠ sol.x w := fun hxy =>
      hvw (cMinMGP_x_injOn_active hfeas hε
        (Finset.mem_coe.mpr (mem_filter.mpr ⟨hvV, hzv⟩))
        (Finset.mem_coe.mpr (mem_filter.mpr ⟨hw, hzw⟩)) hxy)
    exact ⟨hne, v, hv, w, hw, hzv, hzw, hy, rfl, rfl⟩

/-- Soundness of `(C-MinMGP)`: every feasible solution with `0 < ε` and `A ∪ B ⊆ V` induces a
reduced `A`-mediated graph containing `B`, with objective value equal to
$|V(G)| + |\mathcal{A} \cap \mathcal{B}|$. -/
theorem cMinMGPToGraph_isReducedMediatedGraph {d : ℕ} {A B V : Finset (Fin d → ℝ)} {Δ ε : ℝ}
    {sol : CMinMGPSol d} (hABV : A ∪ B ⊆ V)
    (hfeas : IsCMinMGPFeasible A B V Δ ε sol) (hε : 0 < ε) :
    InReducedMediatedFamily Set.univ A B (cMinMGPToGraph A V sol) ∧
    (cMinMGPToGraph A V sol).vertices.card =
      (A ∪ B).card + ∑ v ∈ V \ (A ∪ B), sol.z v ∧
    cMinMGPObj A B V sol = (cMinMGPToGraph A V sol).vertices.card + (A ∩ B).card := by
  have hinj := cMinMGP_x_injOn_active hfeas hε
  rcases isCMinMGPFeasible_iff.mp hfeas with ⟨hc8, hc9a, hc2, hc3, hc4, hc5, _, hc1, hc7⟩
  let G := cMinMGPToGraph A V sol
  have hAB_sub : A ∪ B ⊆ G.vertices := by
    intro v hv
    have hvV : v ∈ V := hABV hv
    have h7 := hc7 v hv
    rw [cMinMGPToGraph_vertices]
    exact Finset.mem_image.mpr ⟨v, mem_filter.mpr ⟨hvV, h7.2⟩, h7.1⟩
  have hA_sub : A ⊆ G.vertices := Finset.subset_union_left.trans hAB_sub
  have hB_sub : B ⊆ G.vertices := Finset.subset_union_right.trans hAB_sub
  have hout_pair : ∀ p ∈ G.vertices \ A,
      ∃ w₁ w₂ : Fin d → ℝ,
        w₁ ≠ w₂ ∧ G.outNeighbors p = {w₁, w₂} ∧ w₁ + w₂ = 2 • p := by
    intro p hp
    rcases mem_sdiff.mp hp with ⟨hpV, hpA⟩
    rw [cMinMGPToGraph_vertices] at hpV
    rcases Finset.mem_image.mp hpV with ⟨v, hv_act, rfl⟩
    rcases mem_filter.mp hv_act with ⟨hvV, hzv⟩
    have hv_notA : v ∉ A := by
      intro hvA
      have h7 := hc7 v (mem_union_left _ hvA)
      rw [h7.1] at hpA
      exact hpA hvA
    have hv_sdiff : v ∈ V \ A := mem_sdiff.mpr ⟨hvV, hv_notA⟩
    let S : Finset (Fin d → ℝ) := V.filter (fun w => sol.y v w = 1)
    have hScard : S.card = 2 := by
      have hsum := hc1 v hv_sdiff
      rw [hzv, mul_one] at hsum
      have hboole : ∑ w ∈ V, sol.y v w = S.card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun w hw => ?_
        rcases hc8 v hv_sdiff w hw with h | h <;> simp [h]
      omega
    rcases Finset.card_eq_two.mp hScard with ⟨u₁, u₂, hu12, hSeq⟩
    have hu₁S : u₁ ∈ S := hSeq ▸ mem_insert_self u₁ {u₂}
    have hu₂S : u₂ ∈ S := hSeq ▸ mem_insert_of_mem (mem_singleton_self u₂)
    rcases mem_filter.mp hu₁S with ⟨hu₁V, hy₁⟩
    rcases mem_filter.mp hu₂S with ⟨hu₂V, hy₂⟩
    have hzu₁ : sol.z u₁ = 1 := by
      have hle := hc3 v hv_sdiff u₁ hu₁V
      rcases hc9a u₁ hu₁V with hz0 | hz1 <;> omega
    have hzu₂ : sol.z u₂ = 1 := by
      have hle := hc3 v hv_sdiff u₂ hu₂V
      rcases hc9a u₂ hu₂V with hz0 | hz1 <;> omega
    have hxne : sol.x u₁ ≠ sol.x u₂ := fun hxy =>
      hu12 (hinj (Finset.mem_coe.mpr (mem_filter.mpr ⟨hu₁V, hzu₁⟩))
        (Finset.mem_coe.mpr (mem_filter.mpr ⟨hu₂V, hzu₂⟩)) hxy)
    have hmid : sol.x u₁ + sol.x u₂ = 2 • sol.x v := by
      ext i
      have hlo := hc4 v hv_sdiff u₁ hu₁V u₂ hu₂V hu12 i
      have hhi := hc5 v hv_sdiff u₁ hu₁V u₂ hu₂V hu12 i
      rw [hy₁, hy₂] at hlo hhi
      simp only [Nat.cast_one] at hlo hhi
      simp only [Pi.add_apply, two_nsmul]
      linarith
    have hout_eq : G.outNeighbors (sol.x v) = {sol.x u₁, sol.x u₂} := by
      ext q
      rw [G.mem_outNeighbors_iff, cMinMGPToGraph_adj_iff_of_feasible hfeas hε]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨v', hv', w', hw', hy', hxv', rfl⟩
        have hv'V : v' ∈ V := (mem_sdiff.mp hv').1
        have hzv' : sol.z v' = 1 := by
          have hle := hc2 v' hv' w' hw'
          rcases hc9a v' hv'V with hz0 | hz1 <;> omega
        have hveq : v' = v :=
          hinj (Finset.mem_coe.mpr (mem_filter.mpr ⟨hv'V, hzv'⟩))
            (Finset.mem_coe.mpr (mem_filter.mpr ⟨hvV, hzv⟩)) hxv'
        subst hveq
        have hw'S : w' ∈ S := mem_filter.mpr ⟨hw', hy'⟩
        rw [hSeq, mem_insert, mem_singleton] at hw'S
        rcases hw'S with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨v, hv_sdiff, u₁, hu₁V, hy₁, rfl, rfl⟩
        · exact ⟨v, hv_sdiff, u₂, hu₂V, hy₂, rfl, rfl⟩
    exact ⟨sol.x u₁, sol.x u₂, hxne, hout_eq, hmid⟩
  have hred : IsReducedMediatedGraph Set.univ A G := by
    rw [isReducedMediatedGraph_iff, isMediatedGraph_iff]
    refine ⟨⟨Set.subset_univ _, hA_sub, ?_⟩, ?_, ?_⟩
    · intro p hp
      rcases hout_pair p hp with ⟨w₁, w₂, _, hout, hmid⟩
      rw [hout]
      refine ⟨⟨w₁, mem_insert_self _ _⟩, fun q hq => ?_⟩
      simp only [mem_insert, mem_singleton] at hq ⊢
      rcases hq with rfl | rfl
      · right; ext i; have hi := congrFun hmid i; simp only [Pi.add_apply, Pi.sub_apply,
          two_nsmul] at hi ⊢; linarith
      · left; ext i; have hi := congrFun hmid i; simp only [Pi.add_apply, Pi.sub_apply,
          two_nsmul] at hi ⊢; linarith
    · intro p hp
      rcases hout_pair p hp with ⟨w₁, w₂, hne, hout, _⟩
      rw [GeoDigraph.outDeg_def, hout, Finset.card_pair hne]
    · intro a ha
      rw [GeoDigraph.outDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rw [G.mem_outNeighbors_iff, cMinMGPToGraph_adj_iff_of_feasible hfeas hε] at hq
      rcases hq with ⟨v, hv, w, hw, hy, hxv, _⟩
      have hvV : v ∈ V := (mem_sdiff.mp hv).1
      have hzv : sol.z v = 1 := by
        have hle := hc2 v hv w hw
        rcases hc9a v hvV with hz0 | hz1 <;> omega
      have haV : a ∈ V := hABV (mem_union_left _ ha)
      have ha7 := hc7 a (mem_union_left _ ha)
      have hveq : v = a :=
        hinj (Finset.mem_coe.mpr (mem_filter.mpr ⟨hvV, hzv⟩))
          (Finset.mem_coe.mpr (mem_filter.mpr ⟨haV, ha7.2⟩)) (hxv.trans ha7.1.symm)
      exact (mem_sdiff.mp hv).2 (hveq ▸ ha)
  have hcard : G.vertices.card = (A ∪ B).card + ∑ v ∈ V \ (A ∪ B), sol.z v := by
    rw [cMinMGPToGraph_vertices, Finset.card_image_of_injOn hinj]
    have hboole : (V.filter (fun v => sol.z v = 1)).card = ∑ v ∈ V, sol.z v := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      rcases hc9a v hv with h | h <;> simp [h]
    rw [hboole, ← Finset.sum_sdiff hABV, add_comm]
    congr 1
    calc
      ∑ v ∈ A ∪ B, sol.z v = ∑ _v ∈ A ∪ B, 1 := Finset.sum_congr rfl fun v hv => (hc7 v hv).2
      _ = (A ∪ B).card := by simp
  have hobj : cMinMGPObj A B V sol = G.vertices.card + (A ∩ B).card := by
    rw [cMinMGPObj_def, hcard]
    have hAB := Finset.card_union_add_card_inter A B
    omega
  exact ⟨inReducedMediatedFamily_iff.mpr ⟨hred, hB_sub⟩, hcard, hobj⟩

/-! ### 2. $\ell_\infty$-Diameter & Erratum 3 Counterexample to Literal Big-$M$ -/

/-- The $\ell_\infty$-diameter $\max_{a, a' \in \mathcal{A}} \|a - a'\|_\infty$ of a finite set
$\mathcal{A} \subset \mathbb{R}^d$. -/
noncomputable def linfDiam {d : ℕ} (A : Finset (Fin d → ℝ)) : ℝ :=
  (((A ×ˢ A).sup fun p => (Finset.univ : Finset (Fin d)).sup fun i => ‖p.1 i - p.2 i‖₊) : NNReal)

/-- The maximum $\ell_\infty$-norm $\max_{a \in \mathcal{A}} \|a\|_\infty$ of a finite set
$\mathcal{A} \subset \mathbb{R}^d$. -/
noncomputable def linfMaxNorm {d : ℕ} (A : Finset (Fin d → ℝ)) : ℝ :=
  ((A.sup fun a => (Finset.univ : Finset (Fin d)).sup fun i => ‖a i‖₊) : NNReal)

theorem linfDiam_nonneg {d : ℕ} (A : Finset (Fin d → ℝ)) : 0 ≤ linfDiam A :=
  NNReal.coe_nonneg _

theorem linfMaxNorm_nonneg {d : ℕ} (A : Finset (Fin d → ℝ)) : 0 ≤ linfMaxNorm A :=
  NNReal.coe_nonneg _

theorem abs_sub_le_linfDiam {d : ℕ} {A : Finset (Fin d → ℝ)} {a a' : Fin d → ℝ}
    (ha : a ∈ A) (ha' : a' ∈ A) (i : Fin d) :
    |a i - a' i| ≤ linfDiam A := by
  have h1 : ‖a i - a' i‖₊ ≤ (Finset.univ : Finset (Fin d)).sup fun j => ‖a j - a' j‖₊ :=
    Finset.le_sup (f := fun j : Fin d => ‖a j - a' j‖₊) (Finset.mem_univ i)
  have h2 : ((Finset.univ : Finset (Fin d)).sup fun j => ‖a j - a' j‖₊) ≤
      (A ×ˢ A).sup (fun p => (Finset.univ : Finset (Fin d)).sup fun j => ‖p.1 j - p.2 j‖₊) :=
    Finset.le_sup (b := (a, a')) (f := fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      (Finset.univ : Finset (Fin d)).sup fun j => ‖p.1 j - p.2 j‖₊)
      (Finset.mem_product.mpr ⟨ha, ha'⟩)
  have h3 : (‖a i - a' i‖₊ : ℝ) ≤ linfDiam A := by exact_mod_cast h1.trans h2
  simpa [coe_nnNorm, Real.norm_eq_abs] using h3

theorem abs_le_linfMaxNorm {d : ℕ} {A : Finset (Fin d → ℝ)} {a : Fin d → ℝ}
    (ha : a ∈ A) (i : Fin d) :
    |a i| ≤ linfMaxNorm A := by
  have h1 : ‖a i‖₊ ≤ (Finset.univ : Finset (Fin d)).sup fun j => ‖a j‖₊ :=
    Finset.le_sup (f := fun j : Fin d => ‖a j‖₊) (Finset.mem_univ i)
  have h2 : ((Finset.univ : Finset (Fin d)).sup fun j => ‖a j‖₊) ≤
      A.sup (fun b => (Finset.univ : Finset (Fin d)).sup fun j => ‖b j‖₊) :=
    Finset.le_sup (f := fun b : Fin d → ℝ =>
      (Finset.univ : Finset (Fin d)).sup fun j => ‖b j‖₊) ha
  have h3 : (‖a i‖₊ : ℝ) ≤ linfMaxNorm A := by exact_mod_cast h1.trans h2
  simpa [coe_nnNorm, Real.norm_eq_abs] using h3

/-- Any two points in $\mathrm{conv}(\mathcal{A})$ have coordinatewise distance at most
$\mathrm{diam}_\infty(\mathcal{A})$. -/
theorem abs_sub_le_linfDiam_of_mem_convexHull {d : ℕ} {A : Finset (Fin d → ℝ)}
    {u w : Fin d → ℝ} (hu : u ∈ convexHull ℝ (A : Set (Fin d → ℝ)))
    (hw : w ∈ convexHull ℝ (A : Set (Fin d → ℝ))) (i : Fin d) :
    |u i - w i| ≤ linfDiam A := by
  rw [Finset.convexHull_eq] at hu hw
  rcases hu with ⟨w₁, hw₁0, hw₁1, rfl⟩
  rcases hw with ⟨w₂, hw₂0, hw₂1, rfl⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁1, Finset.centerMass_eq_of_sum_1 _ _ hw₂1]
  simp only [id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff : (∑ a ∈ A, w₁ a * a i) - (∑ a' ∈ A, w₂ a' * a' i) =
      ∑ a ∈ A, ∑ a' ∈ A, w₁ a * w₂ a' * (a i - a' i) := by
    have h1 : ∑ a ∈ A, w₁ a * a i = ∑ a ∈ A, ∑ a' ∈ A, w₁ a * w₂ a' * a i := by
      refine Finset.sum_congr rfl fun a _ => ?_
      calc
        w₁ a * a i = w₁ a * a i * (∑ a' ∈ A, w₂ a') := by rw [hw₂1, mul_one]
        _ = ∑ a' ∈ A, w₁ a * w₂ a' * a i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
    have h2 : ∑ a' ∈ A, w₂ a' * a' i = ∑ a ∈ A, ∑ a' ∈ A, w₁ a * w₂ a' * a' i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      calc
        w₂ a' * a' i = (∑ a ∈ A, w₁ a) * (w₂ a' * a' i) := by rw [hw₁1, one_mul]
        _ = ∑ a ∈ A, w₁ a * w₂ a' * a' i := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => by ring
  rw [hdiff]
  calc
    |∑ a ∈ A, ∑ a' ∈ A, w₁ a * w₂ a' * (a i - a' i)|
        ≤ ∑ a ∈ A, |∑ a' ∈ A, w₁ a * w₂ a' * (a i - a' i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ A, ∑ a' ∈ A, |w₁ a * w₂ a' * (a i - a' i)| :=
      Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ A, ∑ a' ∈ A, w₁ a * w₂ a' * |a i - a' i| := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hw₁0 a ha) (hw₂0 a' ha'))]
    _ ≤ ∑ a ∈ A, ∑ a' ∈ A, w₁ a * w₂ a' * linfDiam A := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' =>
        mul_le_mul_of_nonneg_left (abs_sub_le_linfDiam ha ha' i)
          (mul_nonneg (hw₁0 a ha) (hw₂0 a' ha'))
    _ = (∑ a ∈ A, w₁ a) * (∑ a' ∈ A, w₂ a') * linfDiam A := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ = linfDiam A := by rw [hw₁1, hw₂1, one_mul, one_mul]

/-- The $\ell_\infty$-diameter is at most twice the maximum $\ell_\infty$-norm. -/
theorem linfDiam_le_two_mul_linfMaxNorm {d : ℕ} (A : Finset (Fin d → ℝ)) :
    linfDiam A ≤ 2 * linfMaxNorm A := by
  have hnn : ((A ×ˢ A).sup fun p =>
      (Finset.univ : Finset (Fin d)).sup fun i => ‖p.1 i - p.2 i‖₊) ≤
      2 * (A.sup fun a => (Finset.univ : Finset (Fin d)).sup fun i => ‖a i‖₊) := by
    refine Finset.sup_le fun p hp => Finset.sup_le fun i _ => ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hR : |p.1 i - p.2 i| ≤ 2 * linfMaxNorm A := by
      calc
        |p.1 i - p.2 i| ≤ |p.1 i| + |p.2 i| := abs_sub _ _
        _ ≤ linfMaxNorm A + linfMaxNorm A :=
          add_le_add (abs_le_linfMaxNorm hp1 i) (abs_le_linfMaxNorm hp2 i)
        _ = 2 * linfMaxNorm A := by ring
    rw [← NNReal.coe_le_coe]
    simpa [linfMaxNorm, coe_nnNorm, Real.norm_eq_abs] using hR
  exact_mod_cast hnn

/-- Erratum 3: Disproof of the literal big-$M$ value $\Delta = \max_{a \in \mathcal{A}}
\|a\|_\infty$ in Theorem 4 (`th:continuous`). For $\mathcal{A} = \{-1, 1\}$ and
$\mathcal{B} = \{1/2\}$, $\max_{a \in \mathcal{A}} \|a\|_\infty = 1$, a $4$-vertex minimal
reduced mediated graph exists, yet `(C-MinMGP)` with $\Delta = 1$ is infeasible for every
finite index set $V \supseteq \mathcal{A} \cup \mathcal{B}$ and every $\varepsilon > 0$. -/
theorem cMinMGP_bigM_counterexample :
    let A : Finset (Fin 1 → ℝ) := {![(-1 : ℝ)], ![1]}
    let B : Finset (Fin 1 → ℝ) := {![(1 / 2 : ℝ)]}
    linfMaxNorm A = 1 ∧
    inOpenSimplex A ![(1 / 2 : ℝ)] ∧
    IsRationalConvexComb A ![(1 / 2 : ℝ)] ∧
    (∃ G : GeoDigraph 1, IsMinReducedMediatedGraph Set.univ A B G ∧ G.vertices.card = 4) ∧
    ∀ (V : Finset (Fin 1 → ℝ)), A ∪ B ⊆ V → ∀ ε : ℝ, 0 < ε →
      ∀ sol : CMinMGPSol 1, ¬ IsCMinMGPFeasible A B V 1 ε sol := by
  intro A B
  have hm11 : (![(-1 : ℝ)] : Fin 1 → ℝ) ≠ ![1] := by
    intro h; have := congrFun h 0; norm_num at this
  have hlinf : linfMaxNorm A = 1 := by
    apply le_antisymm
    · have hnn : (A.sup fun a => (Finset.univ : Finset (Fin 1)).sup fun i => ‖a i‖₊) ≤ 1 := by
        refine Finset.sup_le fun a ha => Finset.sup_le fun i _ => ?_
        fin_cases i
        simp only [A, mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;>
          (rw [← NNReal.coe_le_coe]; simp)
      exact_mod_cast hnn
    · simpa using abs_le_linfMaxNorm (A := A) (a := ![(1 : ℝ)]) (by simp [A]) 0
  have hopen : inOpenSimplex A ![(1 / 2 : ℝ)] := by
    rw [inOpenSimplex_iff]
    refine ⟨fun a => if a = ![(-1 : ℝ)] then 1 / 4 else 3 / 4, ?_, ?_, ?_⟩
    · intro a ha
      simp only [A, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp
      · simp [hm11.symm]
    · rw [Finset.sum_pair hm11]; simp [hm11.symm]; norm_num
    · rw [Finset.sum_pair hm11]; ext i; fin_cases i; simp [hm11.symm]; norm_num
  have hrat : IsRationalConvexComb A ![(1 / 2 : ℝ)] := by
    rw [isRationalConvexComb_iff]
    refine ⟨fun a => if a = ![(-1 : ℝ)] then 1 else 3, ?_, ?_⟩
    · rw [Finset.sum_pair hm11]; simp [hm11.symm]
    · rw [Finset.sum_pair hm11, Finset.sum_pair hm11]
      ext i; fin_cases i; simp [hm11.symm]; norm_num
  have hex4 : ∃ G : GeoDigraph 1,
      IsMinReducedMediatedGraph Set.univ A B G ∧ G.vertices.card = 4 := by
    let triples : List ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
      [ (![(0 : ℝ)], ![(-1 : ℝ)], ![(1 : ℝ)]),
        (![(1 / 2 : ℝ)], ![(0 : ℝ)], ![(1 : ℝ)]) ]
    let G0 := mkReducedGeoDigraph A triples
      (by
        intro t ht
        simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> simp [A, triples])
      (by
        intro t ht
        simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;>
          constructor <;> (intro h; have := congrFun h 0; norm_num at this))
    have hred0 : IsReducedMediatedGraph Set.univ A G0 := by
      refine mkReducedGeoDigraph_isReducedMediatedGraph A triples _ _
        (fun _ _ => trivial) (fun _ _ => trivial) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;>
          (simp only [A, mem_insert, mem_singleton, not_or]; constructor <;>
            (intro h; have := congrFun h 0; norm_num at this))
      · simp only [triples, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, and_true]
        refine ⟨fun h => ?_, not_false⟩
        have := congrFun h 0; norm_num at this
      · intro t ht
        simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> (ext i; fin_cases i; simp)
      · intro t ht
        simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> (intro h; have := congrFun h 0; norm_num at this)
    have hcard0 : G0.vertices.card = 4 := by
      have hset : G0.vertices = {![(-1 : ℝ)], ![1], ![0], ![1 / 2]} := by
        ext x
        simp only [G0, mkReducedGeoDigraph_vertices, A, triples, List.map_cons, List.map_nil,
          List.toFinset_cons, List.toFinset_nil, mem_union, mem_insert, mem_singleton,
          Finset.notMem_empty, or_false]
        tauto
      rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [mem_singleton]; intro h; have := congrFun h 0; norm_num at this
      · simp only [mem_insert, mem_singleton, not_or]
        constructor <;> (intro h; have := congrFun h 0; norm_num at this)
      · simp only [mem_insert, mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrFun h 0; norm_num at this)
    refine ⟨G0, ?_, hcard0⟩
    rw [isMinReducedMediatedGraph_iff]
    refine ⟨inReducedMediatedFamily_iff.mpr ⟨hred0, by
      simp only [G0, mkReducedGeoDigraph_vertices, B, triples, Finset.singleton_subset_iff]
      simp⟩, ?_⟩
    intro G' hG'
    rw [hcard0]
    have hmed' := (isReducedMediatedGraph_iff.mp (inReducedMediatedFamily_iff.mp hG').1).1
    have hmed'' := isMediatedGraph_iff.mp hmed'
    have hsub3 : ({![(-1 : ℝ)], ![1], ![1 / 2]} : Finset (Fin 1 → ℝ)) ⊆ G'.vertices := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmed''.2.1 (by simp [A])
      · exact hmed''.2.1 (by simp [A])
      · exact (inReducedMediatedFamily_iff.mp hG').2 (by simp [B])
    have hcard3 : ({![(-1 : ℝ)], ![1], ![1 / 2]} : Finset (Fin 1 → ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [mem_singleton]; intro h; have := congrFun h 0; norm_num at this
      · simp only [mem_insert, mem_singleton, not_or]
        constructor <;> (intro h; have := congrFun h 0; norm_num at this)
    by_contra hlt
    have hVeq : G'.vertices = {![(-1 : ℝ)], ![1], ![1 / 2]} :=
      (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    have hb_sdiff : ![(1 / 2 : ℝ)] ∈ G'.vertices \ A := by
      rw [mem_sdiff]
      refine ⟨(inReducedMediatedFamily_iff.mp hG').2 (by simp [B]), ?_⟩
      simp only [A, mem_insert, mem_singleton, not_or]
      constructor <;> (intro h; have := congrFun h 0; norm_num at this)
    rcases (hmed''.2.2 ![(1 / 2 : ℝ)] hb_sdiff).1 with ⟨w, hw⟩
    have hw' := (hmed''.2.2 ![(1 / 2 : ℝ)] hb_sdiff).2 w hw
    have hwV : w ∈ ({![(-1 : ℝ)], ![1], ![1 / 2]} : Finset (Fin 1 → ℝ)) :=
      hVeq ▸ G'.outNeighbors_subset_vertices _ hw
    have hw'V : 2 • ![(1 / 2 : ℝ)] - w ∈ ({![(-1 : ℝ)], ![1], ![1 / 2]} : Finset (Fin 1 → ℝ)) :=
      hVeq ▸ G'.outNeighbors_subset_vertices _ hw'
    have hwb : w ≠ ![(1 / 2 : ℝ)] := fun h => G'.not_mem_outNeighbors_self _ (h ▸ hw)
    simp only [mem_insert, mem_singleton] at hwV hw'V
    rcases hwV with rfl | rfl | rfl
    · rcases hw'V with h | h | h <;>
        (have h0 := congrFun h 0;
         simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, Matrix.cons_val_zero] at h0;
         norm_num at h0)
    · rcases hw'V with h | h | h <;>
        (have h0 := congrFun h 0;
         simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, Matrix.cons_val_zero] at h0;
         norm_num at h0)
    · exact hwb rfl
  refine ⟨hlinf, hopen, hrat, hex4, ?_⟩
  intro V hABV ε hε sol hfeas
  have hgraph := cMinMGPToGraph_isReducedMediatedGraph hABV hfeas hε
  have hmed := (isReducedMediatedGraph_iff.mp (inReducedMediatedFamily_iff.mp hgraph.1).1).1
  have hconv := isMediatedGraph_vertices_subset_convexHull hmed
  have hbound : ∀ u ∈ V, sol.z u = 1 → -1 ≤ sol.x u 0 ∧ sol.x u 0 ≤ 1 := by
    intro u huV hzu
    have hmem : sol.x u ∈ (cMinMGPToGraph A V sol).vertices := by
      rw [cMinMGPToGraph_vertices]
      exact Finset.mem_image.mpr ⟨u, mem_filter.mpr ⟨huV, hzu⟩, rfl⟩
    have hc := hconv hmem
    rw [Finset.convexHull_eq] at hc
    rcases hc with ⟨w, hw0, hw1, hcm⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    have h0 := congrFun hcm 0
    simp only [id_eq, A] at h0 hw0 hw1
    rw [Finset.sum_pair hm11] at h0 hw1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    have hwa : 0 ≤ w ![(-1 : ℝ)] := hw0 _ (by simp)
    have hwb : 0 ≤ w ![(1 : ℝ)] := hw0 _ (by simp)
    constructor <;> linarith
  rcases isCMinMGPFeasible_iff.mp hfeas with ⟨hc8, hc9a, _, hc3, hc4, hc5, hc6, hc1, hc7⟩
  let v : Fin 1 → ℝ := ![(1 / 2 : ℝ)]
  have hvB : v ∈ A ∪ B := mem_union_right _ (by simp [B, v])
  have hvV : v ∈ V := hABV hvB
  have hv_notA : v ∉ A := by
    simp only [A, mem_insert, mem_singleton, not_or, v]
    constructor <;> (intro h; have := congrFun h 0; norm_num at this)
  have hv_sdiff : v ∈ V \ A := mem_sdiff.mpr ⟨hvV, hv_notA⟩
  have hxv : sol.x v = v := (hc7 v hvB).1
  have hzv : sol.z v = 1 := (hc7 v hvB).2
  let S : Finset (Fin 1 → ℝ) := V.filter (fun w => sol.y v w = 1)
  have hScard : S.card = 2 := by
    have hsum := hc1 v hv_sdiff
    rw [hzv, mul_one] at hsum
    have hboole : ∑ w ∈ V, sol.y v w = S.card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases hc8 v hv_sdiff w hw with h | h <;> simp [h]
    omega
  rcases Finset.card_eq_two.mp hScard with ⟨u₁, u₂, hu12, hSeq⟩
  have hu₁S : u₁ ∈ S := hSeq ▸ mem_insert_self u₁ {u₂}
  have hu₂S : u₂ ∈ S := hSeq ▸ mem_insert_of_mem (mem_singleton_self u₂)
  rcases mem_filter.mp hu₁S with ⟨hu₁V, hy₁⟩
  rcases mem_filter.mp hu₂S with ⟨hu₂V, hy₂⟩
  have hzu₁ : sol.z u₁ = 1 := by
    have hle := hc3 v hv_sdiff u₁ hu₁V
    rcases hc9a u₁ hu₁V with hz0 | hz1 <;> omega
  have hzu₂ : sol.z u₂ = 1 := by
    have hle := hc3 v hv_sdiff u₂ hu₂V
    rcases hc9a u₂ hu₂V with hz0 | hz1 <;> omega
  have hsum_u : sol.x u₁ 0 + sol.x u₂ 0 = 1 := by
    have hlo := hc4 v hv_sdiff u₁ hu₁V u₂ hu₂V hu12 0
    have hhi := hc5 v hv_sdiff u₁ hu₁V u₂ hu₂V hu12 0
    rw [hy₁, hy₂, hxv] at hlo hhi
    simp only [Nat.cast_one, Matrix.cons_val_zero, v] at hlo hhi
    linarith
  have hne_coord : sol.x u₁ 0 ≠ sol.x u₂ 0 := by
    intro heq
    have hsep := hc6 u₁ hu₁V u₂ hu₂V hu12
    rw [hzu₁, hzu₂] at hsep
    simp only [Nat.cast_one, Fin.sum_univ_one, heq, sub_self, abs_zero] at hsep
    linarith
  have hex_lt : ∃ u ∈ V, sol.y v u = 1 ∧ sol.x u 0 < 1 / 2 := by
    rcases lt_or_gt_of_ne hne_coord with hlt | hgt
    · exact ⟨u₁, hu₁V, hy₁, by linarith⟩
    · exact ⟨u₂, hu₂V, hy₂, by linarith⟩
  rcases hex_lt with ⟨u, huV, hyu, hxu_lt⟩
  let a : Fin 1 → ℝ := ![(-1 : ℝ)]
  have haAB : a ∈ A ∪ B := mem_union_left _ (by simp [A, a])
  have haV : a ∈ V := hABV haAB
  have hxa : sol.x a = a := (hc7 a haAB).1
  have hya0 : sol.y v a = 0 := by
    rcases hc8 v hv_sdiff a haV with h0 | h1
    · exact h0
    · exfalso
      have haS : a ∈ S := mem_filter.mpr ⟨haV, h1⟩
      rw [hSeq, mem_insert, mem_singleton] at haS
      rcases haS with rfl | rfl
      · have hb2 := (hbound u₂ hu₂V hzu₂).2
        rw [hxa] at hsum_u
        simp only [Matrix.cons_val_zero, a] at hsum_u
        linarith
      · have hb1 := (hbound u₁ hu₁V hzu₁).2
        rw [hxa] at hsum_u
        simp only [Matrix.cons_val_zero, a] at hsum_u
        linarith
  have hau : a ≠ u := by
    intro heq
    subst heq
    omega
  have hbad := hc5 v hv_sdiff a haV u huV hau 0
  rw [hxv, hxa, hya0, hyu] at hbad
  simp only [Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero, v, a] at hbad
  linarith

/-! ### 3. Sharp Repaired Theorem 4 (`th:continuous`) -/

/-- Completeness of `(C-MinMGP)` with $\Delta \ge \mathrm{diam}_\infty(\mathcal{A})$:
any reduced `A`-mediated graph containing `B` with $|V(G)| \le |V|$ and pairwise
$\ell_1$-separation at least $\varepsilon$ is represented by a feasible solution of
`(C-MinMGP)`. -/
theorem exists_cMinMGP_of_reducedMediatedGraph {d : ℕ} {A B V : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} {Δ ε : ℝ}
    (hABV : A ∪ B ⊆ V)
    (hG : InReducedMediatedFamily Set.univ A B G)
    (hcard : G.vertices.card ≤ V.card)
    (hΔ : linfDiam A ≤ Δ) (hε : 0 < ε)
    (hsep : ∀ p ∈ G.vertices, ∀ q ∈ G.vertices, p ≠ q → ε ≤ ∑ i : Fin d, |p i - q i|) :
    ∃ sol : CMinMGPSol d,
      IsCMinMGPFeasible A B V Δ ε sol ∧
      cMinMGPToGraph A V sol = G ∧
      cMinMGPObj A B V sol = G.vertices.card + (A ∩ B).card := by
  classical
  have hred := (inReducedMediatedFamily_iff.mp hG).1
  have hmed := (isReducedMediatedGraph_iff.mp hred).1
  have hBG : B ⊆ G.vertices := (inReducedMediatedFamily_iff.mp hG).2
  have hAG : A ⊆ G.vertices := (isMediatedGraph_iff.mp hmed).2.1
  have hABG : A ∪ B ⊆ G.vertices := Finset.union_subset hAG hBG
  by_cases hAempty : A = ∅
  · subst hAempty
    have hGempty : G = GeoDigraph.empty d := isMediatedGraph_empty_iff.mp hmed
    have hBempty : B = ∅ := by
      rw [hGempty, GeoDigraph.empty_vertices] at hBG
      exact Finset.subset_empty.mp hBG
    subst hBempty
    let sol : CMinMGPSol d := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩
    have hΔ0 : 0 ≤ Δ := (linfDiam_nonneg ∅).trans hΔ
    have hfeas : IsCMinMGPFeasible ∅ ∅ V Δ ε sol := by
      rw [isCMinMGPFeasible_iff]
      refine ⟨fun _ _ _ _ => Or.inl rfl, fun _ _ => Or.inl rfl,
        fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _ _ _ _ _ i
        simp only [sol, Pi.zero_apply, Nat.cast_zero]
        linarith
      · intro _ _ _ _ _ _ _ i
        simp only [sol, Pi.zero_apply, Nat.cast_zero]
        linarith
      · intro _ _ _ _ _
        simp only [sol, Pi.zero_apply, Nat.cast_zero, sub_self, abs_zero, Finset.sum_const_zero]
        linarith
      · intro _ _; simp [sol]
      · intro v hv; simp at hv
    refine ⟨sol, hfeas, ?_, ?_⟩
    · rw [hGempty]
      ext p q
      · simp [cMinMGPToGraph_vertices, sol]
      · simp [cMinMGPToGraph_adj_iff, sol]
    · simp [cMinMGPObj_def, sol, hGempty]
  · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hAempty
    have hcard_sdiff : (G.vertices \ (A ∪ B)).card ≤ (V \ (A ∪ B)).card := by
      rw [Finset.card_sdiff_of_subset hABG, Finset.card_sdiff_of_subset hABV]
      omega
    obtain ⟨W₀, hW₀sub, hW₀card⟩ := Finset.exists_subset_card_eq hcard_sdiff
    have heq_card : Fintype.card W₀ = Fintype.card ↑(G.vertices \ (A ∪ B)) := by
      simp [hW₀card]
    let e : W₀ ≃ ↑(G.vertices \ (A ∪ B)) := Fintype.equivOfCardEq heq_card
    let S_act : Finset (Fin d → ℝ) := (A ∪ B) ∪ W₀
    have hS_sub : S_act ⊆ V := Finset.union_subset hABV (hW₀sub.trans Finset.sdiff_subset)
    let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun v =>
      if v ∈ A ∪ B then v
      else if hv : v ∈ W₀ then (e ⟨v, hv⟩).1
      else a₀
    have hφ_AB : ∀ v ∈ A ∪ B, φ v = v := fun v hv => by
      dsimp only [φ]
      exact ite_eq_left_iff.mpr fun h => absurd hv h
    have hφ_W : ∀ (v : Fin d → ℝ) (hv : v ∈ W₀), φ v = (e ⟨v, hv⟩).1 := by
      intro v hv
      have hnot : v ∉ A ∪ B := (mem_sdiff.mp (hW₀sub hv)).2
      dsimp only [φ]
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
      simp only [hv, ↓reduceDIte]
    have hφ_mem_G : ∀ v ∈ S_act, φ v ∈ G.vertices := by
      intro v hv
      rcases mem_union.mp hv with hvAB | hvW
      · rw [hφ_AB v hvAB]; exact hABG hvAB
      · rw [hφ_W v hvW]; exact (mem_sdiff.mp (e ⟨v, hvW⟩).2).1
    have hφ_conv : ∀ v : Fin d → ℝ, φ v ∈ convexHull ℝ (A : Set (Fin d → ℝ)) := by
      intro v
      by_cases hv : v ∈ S_act
      · exact isMediatedGraph_vertices_subset_convexHull hmed (hφ_mem_G v hv)
      · have h1 : v ∉ A ∪ B := fun h => hv (mem_union_left _ h)
        have h2 : v ∉ W₀ := fun h => hv (mem_union_right _ h)
        dsimp only [φ]
        rw [ite_eq_right_iff.mpr fun h => absurd h h1,
          dite_eq_right_iff.mpr fun h => absurd h h2]
        exact subset_convexHull ℝ (A : Set (Fin d → ℝ)) ha₀
    have hφ_inj : Set.InjOn φ (S_act : Set (Fin d → ℝ)) := by
      intro v hv w hw heq
      rw [Finset.mem_coe] at hv hw
      rcases mem_union.mp hv with hvAB | hvW <;> rcases mem_union.mp hw with hwAB | hwW
      · rw [hφ_AB v hvAB, hφ_AB w hwAB] at heq; exact heq
      · rw [hφ_AB v hvAB, hφ_W w hwW] at heq
        exact absurd (heq ▸ hvAB) (mem_sdiff.mp (e ⟨w, hwW⟩).2).2
      · rw [hφ_W v hvW, hφ_AB w hwAB] at heq
        exact absurd (heq.symm ▸ hwAB) (mem_sdiff.mp (e ⟨v, hvW⟩).2).2
      · rw [hφ_W v hvW, hφ_W w hwW] at heq
        exact congrArg Subtype.val (e.injective (Subtype.ext heq))
    have hφ_image : S_act.image φ = G.vertices := by
      ext p
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hφ_mem_G v hv
      · intro hp
        by_cases hpAB : p ∈ A ∪ B
        · exact ⟨p, mem_union_left _ hpAB, hφ_AB p hpAB⟩
        · let w := e.symm ⟨p, mem_sdiff.mpr ⟨hp, hpAB⟩⟩
          refine ⟨w.1, mem_union_right _ w.2, ?_⟩
          rw [hφ_W w.1 w.2]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨p, mem_sdiff.mpr ⟨hp, hpAB⟩⟩)
    let sol : CMinMGPSol d := {
      x := φ
      z := fun v => if v ∈ S_act then 1 else 0
      y := fun v w => if v ∈ S_act ∧ w ∈ S_act ∧ G.digraph.Adj (φ v) (φ w) then 1 else 0
    }
    have hφ_notA : ∀ v ∈ V \ A, v ∈ S_act → φ v ∈ G.vertices \ A := by
      intro v hv hvS
      refine mem_sdiff.mpr ⟨hφ_mem_G v hvS, fun hA => ?_⟩
      have hAB : φ v ∈ A ∪ B := mem_union_left _ hA
      have heq : v = φ v := hφ_inj (Finset.mem_coe.mpr hvS)
        (Finset.mem_coe.mpr (mem_union_left _ hAB)) (hφ_AB (φ v) hAB).symm
      exact (mem_sdiff.mp hv).2 (heq ▸ hA)
    have hbound_mid : ∀ v ∈ V \ A, ∀ w ∈ V, ∀ u ∈ V, w ≠ u → ∀ i : Fin d,
        |2 * φ v i - (φ w i + φ u i)| ≤ Δ * (2 - (sol.y v w : ℝ) - (sol.y v u : ℝ)) := by
      intro v hv w _ u _ hwu i
      by_cases hyw : v ∈ S_act ∧ w ∈ S_act ∧ G.digraph.Adj (φ v) (φ w) <;>
        by_cases hyu : v ∈ S_act ∧ u ∈ S_act ∧ G.digraph.Adj (φ v) (φ u)
      · have hysw : sol.y v w = 1 := ite_eq_left_iff.mpr fun h => absurd hyw h
        have hysu : sol.y v u = 1 := ite_eq_left_iff.mpr fun h => absurd hyu h
        have hφv : φ v ∈ G.vertices \ A := hφ_notA v hv hyw.1
        rcases hred.exists_children_pair hφv with ⟨p₁, p₂, _, hout, hmid⟩
        have hpw : φ w ∈ ({p₁, p₂} : Finset (Fin d → ℝ)) :=
          hout ▸ G.mem_outNeighbors_iff.mpr hyw.2.2
        have hpu : φ u ∈ ({p₁, p₂} : Finset (Fin d → ℝ)) :=
          hout ▸ G.mem_outNeighbors_iff.mpr hyu.2.2
        have hφne : φ w ≠ φ u := fun h =>
          hwu (hφ_inj (Finset.mem_coe.mpr hyw.2.1) (Finset.mem_coe.mpr hyu.2.1) h)
        simp only [mem_insert, mem_singleton] at hpw hpu
        have hsum_eq : φ w i + φ u i = 2 * φ v i := by
          have hi := congrFun hmid i
          simp only [Pi.add_apply, two_nsmul] at hi
          rcases hpw with h1 | h1 <;> rcases hpu with h2 | h2
          · exact absurd (h1.trans h2.symm) hφne
          · rw [h1, h2]; linarith
          · rw [h1, h2]; linarith
          · exact absurd (h1.trans h2.symm) hφne
        rw [hysw, hysu, hsum_eq, sub_self, abs_zero]
        norm_num
      · have hysw : sol.y v w = 1 := ite_eq_left_iff.mpr fun h => absurd hyw h
        have hysu : sol.y v u = 0 := ite_eq_right_iff.mpr fun h => absurd h hyu
        have hφv : φ v ∈ G.vertices \ A := hφ_notA v hv hyw.1
        have hq_mem : 2 • φ v - φ w ∈ G.outNeighbors (φ v) :=
          ((isMediatedGraph_iff.mp hmed).2.2 (φ v) hφv).2 (φ w)
            (G.mem_outNeighbors_iff.mpr hyw.2.2)
        have hq_conv : 2 • φ v - φ w ∈ convexHull ℝ (A : Set (Fin d → ℝ)) :=
          isMediatedGraph_vertices_subset_convexHull hmed (G.outNeighbors_subset_vertices _ hq_mem)
        have hrew : 2 * φ v i - (φ w i + φ u i) = (2 • φ v - φ w) i - φ u i := by
          simp only [Pi.sub_apply, two_nsmul, Pi.add_apply]; ring
        rw [hysw, hysu, hrew]
        calc
          |(2 • φ v - φ w) i - φ u i| ≤ linfDiam A :=
            abs_sub_le_linfDiam_of_mem_convexHull hq_conv (hφ_conv u) i
          _ ≤ Δ := hΔ
          _ = Δ * (2 - (1 : ℕ) - (0 : ℕ)) := by norm_num
      · have hysw : sol.y v w = 0 := ite_eq_right_iff.mpr fun h => absurd h hyw
        have hysu : sol.y v u = 1 := ite_eq_left_iff.mpr fun h => absurd hyu h
        have hφv : φ v ∈ G.vertices \ A := hφ_notA v hv hyu.1
        have hq_mem : 2 • φ v - φ u ∈ G.outNeighbors (φ v) :=
          ((isMediatedGraph_iff.mp hmed).2.2 (φ v) hφv).2 (φ u)
            (G.mem_outNeighbors_iff.mpr hyu.2.2)
        have hq_conv : 2 • φ v - φ u ∈ convexHull ℝ (A : Set (Fin d → ℝ)) :=
          isMediatedGraph_vertices_subset_convexHull hmed (G.outNeighbors_subset_vertices _ hq_mem)
        have hrew : 2 * φ v i - (φ w i + φ u i) = (2 • φ v - φ u) i - φ w i := by
          simp only [Pi.sub_apply, two_nsmul, Pi.add_apply]; ring
        rw [hysw, hysu, hrew]
        calc
          |(2 • φ v - φ u) i - φ w i| ≤ linfDiam A :=
            abs_sub_le_linfDiam_of_mem_convexHull hq_conv (hφ_conv w) i
          _ ≤ Δ := hΔ
          _ = Δ * (2 - (0 : ℕ) - (1 : ℕ)) := by norm_num
      · have hysw : sol.y v w = 0 := ite_eq_right_iff.mpr fun h => absurd h hyw
        have hysu : sol.y v u = 0 := ite_eq_right_iff.mpr fun h => absurd h hyu
        have hrew : 2 * φ v i - (φ w i + φ u i) = (φ v i - φ w i) + (φ v i - φ u i) := by ring
        rw [hysw, hysu, hrew]
        calc
          |(φ v i - φ w i) + (φ v i - φ u i)|
              ≤ |φ v i - φ w i| + |φ v i - φ u i| := abs_add_le _ _
          _ ≤ linfDiam A + linfDiam A :=
            add_le_add (abs_sub_le_linfDiam_of_mem_convexHull (hφ_conv v) (hφ_conv w) i)
              (abs_sub_le_linfDiam_of_mem_convexHull (hφ_conv v) (hφ_conv u) i)
          _ ≤ Δ + Δ := add_le_add hΔ hΔ
          _ = Δ * (2 - (0 : ℕ) - (0 : ℕ)) := by norm_num; ring
    have hfeas : IsCMinMGPFeasible A B V Δ ε sol := by
      rw [isCMinMGPFeasible_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v _ w _; simp only [sol]; split_ifs <;> simp
      · intro v _; simp only [sol]; split_ifs <;> simp
      · intro v _ w _; simp only [sol]; split_ifs with h1 h2 <;> simp_all
      · intro v _ w _; simp only [sol]; split_ifs with h1 h2 <;> simp_all
      · intro v hv w hw u hu hwu i
        have hb := abs_le.mp (hbound_mid v hv w hw u hu hwu i)
        linarith
      · intro v hv w hw u hu hwu i
        have hb := abs_le.mp (hbound_mid v hv w hw u hu hwu i)
        linarith
      · intro v _ w _ hvw
        simp only [sol]
        split_ifs with hvS hwS
        · have hne : φ v ≠ φ w := fun h =>
            hvw (hφ_inj (Finset.mem_coe.mpr hvS) (Finset.mem_coe.mpr hwS) h)
          have hsep' := hsep (φ v) (hφ_mem_G v hvS) (φ w) (hφ_mem_G w hwS) hne
          simp only [Nat.cast_one]
          linarith
        · simp only [Nat.cast_one, Nat.cast_zero]
          have hnn : 0 ≤ ∑ i : Fin d, |φ v i - φ w i| :=
            Finset.sum_nonneg fun i _ => abs_nonneg _
          linarith
        · simp only [Nat.cast_one, Nat.cast_zero]
          have hnn : 0 ≤ ∑ i : Fin d, |φ v i - φ w i| :=
            Finset.sum_nonneg fun i _ => abs_nonneg _
          linarith
        · simp only [Nat.cast_zero]
          have hnn : 0 ≤ ∑ i : Fin d, |φ v i - φ w i| :=
            Finset.sum_nonneg fun i _ => abs_nonneg _
          linarith
      · intro v hv
        by_cases hvS : v ∈ S_act
        · simp only [sol, hvS, ↓reduceIte, true_and, mul_one]
          have hφv : φ v ∈ G.vertices \ A := hφ_notA v hv hvS
          have hdeg : G.outDeg (φ v) = 2 := (isReducedMediatedGraph_iff.mp hred).2.1 (φ v) hφv
          have hfilt : ∑ w ∈ V, (if w ∈ S_act ∧ G.digraph.Adj (φ v) (φ w) then 1 else 0) =
              (S_act.filter (fun w => G.digraph.Adj (φ v) (φ w))).card := by
            rw [Finset.card_filter, ← Finset.sum_subset hS_sub]
            · refine Finset.sum_congr rfl fun w hw => by simp [hw]
            · intro w _ hwS; simp [hwS]
          rw [← hdeg, GeoDigraph.outDeg_def, hfilt]
          refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
          · intro w hw
            exact G.mem_outNeighbors_iff.mpr (mem_filter.mp hw).2
          · intro w₁ hw₁ w₂ hw₂ heq
            exact hφ_inj (Finset.mem_coe.mpr (mem_filter.mp hw₁).1)
              (Finset.mem_coe.mpr (mem_filter.mp hw₂).1) heq
          · intro q hq
            have hqV : q ∈ G.vertices := G.outNeighbors_subset_vertices (φ v) hq
            rw [← hφ_image] at hqV
            rcases Finset.mem_image.mp hqV with ⟨w, hwS, rfl⟩
            exact ⟨w, mem_filter.mpr ⟨hwS, G.mem_outNeighbors_iff.mp hq⟩, rfl⟩
        · simp [sol, hvS]
      · intro v hv
        refine ⟨hφ_AB v hv, ?_⟩
        dsimp only [sol]
        exact ite_eq_left_iff.mpr fun h => absurd (mem_union_left W₀ hv) h
    have hVfilt : V.filter (fun v => sol.z v = 1) = S_act := by
      ext v
      simp only [mem_filter, sol]
      constructor
      · rintro ⟨_, h1⟩
        by_contra hvS; simp [hvS] at h1
      · intro hvS; exact ⟨hS_sub hvS, by simp [hvS]⟩
    have hGeq : cMinMGPToGraph A V sol = G := by
      ext p q
      · rw [cMinMGPToGraph_vertices, hVfilt]
        simpa [sol] using congrArg (fun s => p ∈ s) hφ_image
      · rw [cMinMGPToGraph_adj_iff_of_feasible hfeas hε]
        constructor
        · rintro ⟨v, _, w, _, hy, rfl, rfl⟩
          by_cases h : v ∈ S_act ∧ w ∈ S_act ∧ G.digraph.Adj (φ v) (φ w)
          · exact h.2.2
          · have h0 : sol.y v w = 0 := ite_eq_right_iff.mpr fun hc => absurd hc h
            omega
        · intro hadj
          have hpV : p ∈ G.vertices := (G.adj_mem p q hadj).1
          have hqV : q ∈ G.vertices := (G.adj_mem p q hadj).2
          have hp_notA : p ∉ A := by
            intro hpA
            have hdeg0 := (isReducedMediatedGraph_iff.mp hred).2.2 p hpA
            rw [GeoDigraph.outDeg_def, Finset.card_eq_zero] at hdeg0
            have hq_out : q ∈ G.outNeighbors p := G.mem_outNeighbors_iff.mpr hadj
            rw [hdeg0] at hq_out
            exact Finset.notMem_empty q hq_out
          rw [← hφ_image] at hpV hqV
          rcases Finset.mem_image.mp hpV with ⟨v, hvS, rfl⟩
          rcases Finset.mem_image.mp hqV with ⟨w, hwS, rfl⟩
          have hv_notA : v ∉ A := fun hvA =>
            hp_notA (by rw [hφ_AB v (mem_union_left _ hvA)]; exact hvA)
          exact ⟨v, mem_sdiff.mpr ⟨hS_sub hvS, hv_notA⟩, w, hS_sub hwS,
            ite_eq_left_iff.mpr fun hc => absurd ⟨hvS, hwS, hadj⟩ hc, rfl, rfl⟩
    have hobj := (cMinMGPToGraph_isReducedMediatedGraph hABV hfeas hε).2.2
    rw [hGeq] at hobj
    exact ⟨sol, hfeas, hGeq, hobj⟩

/-- Sharp repaired Theorem 4 (`th:continuous`): For finite sets $\mathcal{A}, \mathcal{B} \subset
\mathbb{R}^d$ where every $b \in \mathcal{B}$ is a rational convex combination of $\mathcal{A}$,
any index set $V \supseteq \mathcal{A} \cup \mathcal{B}$ with
$|V| \ge \nu_{\mathcal{A}}^{\mathrm{rep}}(\mathcal{B})$, and any
$\Delta \ge \mathrm{diam}_\infty(\mathcal{A})$ (in particular
$\Delta = 2 \max_{a \in \mathcal{A}} \|a\|_\infty$), there exists $\varepsilon_0 > 0$ such that
for all $0 < \varepsilon \le \varepsilon_0$, `(C-MinMGP)` has an optimal solution and every
optimal solution induces a minimal (and minimal reduced) $\mathcal{A}$-mediated graph for
$\mathcal{B}$ on $\mathbb{R}^d$. -/
theorem theorem4_cMinMGP_exact {d : ℕ} (A B V : Finset (Fin d → ℝ)) (Δ : ℝ)
    (hABV : A ∪ B ⊆ V)
    (hB : ∀ b ∈ B, IsRationalConvexComb A b)
    (hV : repNu A B ≤ V.card)
    (hΔ : linfDiam A ≤ Δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∃ sol : CMinMGPSol d, IsCMinMGPOptimal A B V Δ ε sol) ∧
      (∀ sol : CMinMGPSol d, IsCMinMGPOptimal A B V Δ ε sol →
        IsMinReducedMediatedGraph Set.univ A B (cMinMGPToGraph A V sol) ∧
        IsMinMediatedGraph Set.univ A B (cMinMGPToGraph A V sol)) := by
  classical
  let K : Set ℕ := { k : ℕ | ∃ G : GeoDigraph d,
    InReducedMediatedFamily Set.univ A B G ∧ G.vertices.card = k }
  have hKne : K.Nonempty := by
    obtain ⟨G, hG, _⟩ := exists_reducedMediatedGraph_upperBound A B hB
    exact ⟨G.vertices.card, G, hG, rfl⟩
  obtain ⟨G₀, hG₀fam, hG₀card⟩ := Nat.sInf_mem hKne
  have hG₀min : IsMinReducedMediatedGraph Set.univ A B G₀ := by
    rw [isMinReducedMediatedGraph_iff]
    refine ⟨hG₀fam, fun G' hG' => ?_⟩
    rw [hG₀card]
    exact Nat.sInf_le ⟨G', hG', rfl⟩
  have hG₀leV : G₀.vertices.card ≤ V.card :=
    (minReducedMediatedGraph_card_le_repNu hG₀min hB).trans hV
  let pairs : Finset ((Fin d → ℝ) × (Fin d → ℝ)) :=
    (G₀.vertices ×ˢ G₀.vertices).filter (fun pq => pq.1 ≠ pq.2)
  have hpair_pos : ∀ pq ∈ pairs, 0 < ∑ i : Fin d, |pq.1 i - pq.2 i| := by
    intro pq hpq
    have hne : pq.1 ≠ pq.2 := (mem_filter.mp hpq).2
    have hex : ∃ i : Fin d, pq.1 i ≠ pq.2 i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => abs_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr (sub_ne_zero.mpr hi₀)⟩
  have hex_eps : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ p ∈ G₀.vertices, ∀ q ∈ G₀.vertices, p ≠ q → ε₀ ≤ ∑ i : Fin d, |p i - q i| := by
    by_cases hne : pairs.Nonempty
    · obtain ⟨pq₀, hpq₀, hmin⟩ :=
        Finset.exists_min_image pairs (fun pq => ∑ i : Fin d, |pq.1 i - pq.2 i|) hne
      refine ⟨∑ i : Fin d, |pq₀.1 i - pq₀.2 i|, hpair_pos pq₀ hpq₀, fun p hp q hq hpq => ?_⟩
      exact hmin (p, q) (mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩)
    · refine ⟨1, by norm_num, fun p hp q hq hpq => ?_⟩
      exfalso
      exact hne ⟨(p, q), mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩⟩
  rcases hex_eps with ⟨ε₀, hε₀_pos, hε₀_sep⟩
  refine ⟨ε₀, hε₀_pos, fun ε hε hεle => ?_⟩
  obtain ⟨sol₀, hsol₀_feas, _, hsol₀_obj⟩ :=
    exists_cMinMGP_of_reducedMediatedGraph hABV hG₀fam hG₀leV hΔ hε
      (fun p hp q hq hpq => hεle.trans (hε₀_sep p hp q hq hpq))
  have hsol₀_opt : IsCMinMGPOptimal A B V Δ ε sol₀ := by
    rw [isCMinMGPOptimal_iff]
    refine ⟨hsol₀_feas, fun sol' hsol'_feas => ?_⟩
    have h' := cMinMGPToGraph_isReducedMediatedGraph hABV hsol'_feas hε
    have hle := (isMinReducedMediatedGraph_iff.mp hG₀min).2 (cMinMGPToGraph A V sol') h'.1
    rw [hsol₀_obj, h'.2.2]
    omega
  refine ⟨⟨sol₀, hsol₀_opt⟩, fun sol hopt => ?_⟩
  rcases isCMinMGPOptimal_iff.mp hopt with ⟨hfeas, hmin⟩
  have hG := cMinMGPToGraph_isReducedMediatedGraph hABV hfeas hε
  have hobj_le : cMinMGPObj A B V sol ≤ cMinMGPObj A B V sol₀ := hmin sol₀ hsol₀_feas
  rw [hG.2.2, hsol₀_obj] at hobj_le
  have hminRed : IsMinReducedMediatedGraph Set.univ A B (cMinMGPToGraph A V sol) := by
    rw [isMinReducedMediatedGraph_iff]
    refine ⟨hG.1, fun G' hG' => ?_⟩
    have hG₀le := (isMinReducedMediatedGraph_iff.mp hG₀min).2 G' hG'
    omega
  exact ⟨hminRed, (isMinReducedMediatedGraph_iff_isMinMediatedGraph_and_reduced.mp hminRed).1⟩

end Papers.arxiv_2502_03288
