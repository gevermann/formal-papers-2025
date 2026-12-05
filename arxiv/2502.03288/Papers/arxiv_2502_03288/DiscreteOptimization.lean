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

public import Papers.arxiv_2502_03288.MinimalMaximal
public import Papers.arxiv_2502_03288.CircuitCounterexamples

/-!
# Discrete ILP Formulations for Optimal Mediated Graphs (`arXiv:2502.03288`, Section 2)

This module formalizes the integer linear programming formulations for computing minimal and
maximal mediated graphs on discrete domains, together with their structural remarks and
application to the intersection of the SONC and SOS polynomial cones (Example 2.1 is formalized
in `Papers/arxiv_2502_03288/Example21.lean`):
- The minimal mediated graph ILP `(D-MinMGP)` (Theorem 5, `th:discrete`): automatic looplessness
  by parity, soundness, completeness, and exact equivalence with minimal reduced mediated graphs.
- Structural remarks after Theorem 5: redundancy of the outgoing arc-vertex constraint on
  $V \setminus \mathcal{A}$, equivalence of the incoming arc-vertex constraint with its
  aggregated form, and exactness of the no-good cut (Remark 2.2, `remark:allmin`).
- The maximal mediated graph ILP `(D-MaxMGP)` (Theorem 8, `th:max_discrete`) and its
  even-children variant `(D-MaxMGP-even)`, yielding the repaired ILP forms of Corollary 3
  (`th:sossonc`) for both single-circuit and multi-circuit SONC polynomials.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-! ### Solution Record and Induced Digraph -/

/-- Variable assignment $(x, y)$ for the discrete mediated graph ILP formulations `(D-MinMGP)`
and `(D-MaxMGP)`. -/
structure DiscreteMGPSol (d : ℕ) where
  /-- Vertex selection indicator $x_v \in \{0, 1\}$. -/
  x : (Fin d → ℝ) → ℕ
  /-- Directed arc selection indicator $y_{vw} \in \{0, 1\}$. -/
  y : (Fin d → ℝ) → (Fin d → ℝ) → ℕ

/-- The finite geometric digraph induced by a discrete ILP solution `sol` on candidate set `V`
with base set `A`: vertices are $\{v \in V : x_v = 1\}$, and arcs $(v, w)$ connect distinct
selected vertices with $v \in V \setminus \mathcal{A}$, $w \in V$, and $y_{vw} = 1$. -/
noncomputable def discreteSolToGraph {d : ℕ} (A V : Finset (Fin d → ℝ))
    (sol : DiscreteMGPSol d) : GeoDigraph d where
  vertices := V.filter (fun v => sol.x v = 1)
  digraph := ⟨fun v w =>
    v ∈ V \ A ∧ w ∈ V ∧ sol.x v = 1 ∧ sol.x w = 1 ∧ v ≠ w ∧ sol.y v w = 1⟩
  adj_mem := by
    rintro u w ⟨hu, hw, hxu, hxw, _, _⟩
    exact ⟨mem_filter.mpr ⟨(mem_sdiff.mp hu).1, hxu⟩, mem_filter.mpr ⟨hw, hxw⟩⟩
  loopless := by
    rw [Digraph.isLoopless_iff]
    intro v h
    exact h.2.2.2.2.1 rfl

@[simp]
theorem discreteSolToGraph_vertices {d : ℕ} (A V : Finset (Fin d → ℝ))
    (sol : DiscreteMGPSol d) :
    (discreteSolToGraph A V sol).vertices = V.filter (fun v => sol.x v = 1) := by rfl

@[simp]
theorem discreteSolToGraph_adj_iff {d : ℕ} (A V : Finset (Fin d → ℝ))
    (sol : DiscreteMGPSol d) (v w : Fin d → ℝ) :
    (discreteSolToGraph A V sol).digraph.Adj v w ↔
      v ∈ V \ A ∧ w ∈ V ∧ sol.x v = 1 ∧ sol.x w = 1 ∧ v ≠ w ∧ sol.y v w = 1 := by rfl

/-! ### Shared Parity and Structural Helpers -/

private theorem even_card_of_fpf_invol {α : Type*}
    (f : α → α) (hf_inv : ∀ x, f (f x) = x) :
    ∀ (n : ℕ) (S : Finset α), S.card = n →
      (∀ x ∈ S, f x ∈ S ∧ f x ≠ x) → Even S.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hclosed
    by_cases hempty : S = ∅
    · subst hempty; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rcases hclosed x hx with ⟨hfx, hne⟩
      let S' := (S.erase x).erase (f x)
      have hfx_mem : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_mem
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hclosed' : ∀ y ∈ S', f y ∈ S' ∧ f y ≠ y := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        rcases hclosed y hyS with ⟨hfyS, hfyne⟩
        refine ⟨Finset.mem_erase.mpr ⟨fun h => hy2 ?_,
          Finset.mem_erase.mpr ⟨fun h => hy1 ?_, hfyS⟩⟩, hfyne⟩
        · have := congrArg f h; simpa [hf_inv] using this
        · have := congrArg f h; simpa [hf_inv] using this
      have hev' : Even S'.card := ih S'.card (by omega) S' rfl hclosed'
      rcases hev' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

private theorem no_self_loop_aux {d : ℕ} {A V : Finset (Fin d → ℝ)} {sol : DiscreteMGPSol d}
    (hy : ∀ v ∈ V, ∀ w ∈ V, sol.y v w = 0 ∨ sol.y v w = 1)
    (hc3 : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∈ V → sol.y v w ≤ sol.y v (2 • v - w))
    (hc4 : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∉ V → sol.y v w = 0)
    (hc5 : ∀ v ∈ V \ A, ∑ w ∈ V, sol.y v w = 2 * sol.x v) :
    ∀ v ∈ V \ A, sol.y v v = 0 := by
  classical
  intro v hv
  have hvV : v ∈ V := (mem_sdiff.mp hv).1
  let S : Finset (Fin d → ℝ) := (V.erase v).filter (fun w => sol.y v w = 1)
  have hS_even : Even S.card := by
    refine even_card_of_fpf_invol (fun w => 2 • v - w) ?_ S.card S rfl ?_
    · intro w
      ext i
      simp only [Pi.sub_apply, two_nsmul, Pi.add_apply]
      ring
    · intro w hw
      rcases mem_filter.mp hw with ⟨hw_er, hy1⟩
      rcases mem_erase.mp hw_er with ⟨hw_ne, hwV⟩
      have hvw_ne : v ≠ w := hw_ne.symm
      have hrefl_V : 2 • v - w ∈ V := by
        by_contra hnot
        have h0 := hc4 v hvV w hwV hvw_ne hnot
        omega
      have hrefl_ne_v : 2 • v - w ≠ v := by
        intro heq
        apply hw_ne
        ext i
        have hi := congrFun heq i
        simp only [Pi.sub_apply, two_nsmul, Pi.add_apply] at hi
        linarith
      have hrefl_ne_w : 2 • v - w ≠ w := by
        intro heq
        apply hw_ne
        ext i
        have hi := congrFun heq i
        simp only [Pi.sub_apply, two_nsmul, Pi.add_apply] at hi
        linarith
      have hrefl_y : sol.y v (2 • v - w) = 1 := by
        have hle := hc3 v hvV w hwV hvw_ne hrefl_V
        rcases hy v hvV (2 • v - w) hrefl_V with h0 | h1 <;> omega
      exact ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hrefl_ne_v, hrefl_V⟩, hrefl_y⟩, hrefl_ne_w⟩
  have hsum_er : ∑ w ∈ V.erase v, sol.y v w = S.card := by
    have hcongr : ∑ w ∈ V.erase v, sol.y v w =
        ∑ w ∈ V.erase v, if sol.y v w = 1 then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwV : w ∈ V := (mem_erase.mp hw).2
      rcases hy v hvV w hwV with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcongr, Finset.sum_boole]
    simp [S]
  have hsplit : sol.y v v + ∑ w ∈ V.erase v, sol.y v w = ∑ w ∈ V, sol.y v w :=
    Finset.add_sum_erase V (fun w => sol.y v w) hvV
  have hc5v := hc5 v hv
  rcases hS_even with ⟨k, hk⟩
  rcases hy v hvV v hvV with h0 | h1
  · exact h0
  · omega

private theorem binary_sum_eq_card_filter {α : Type*}
    (S : Finset α) (f : α → ℕ) (hf : ∀ a ∈ S, f a = 0 ∨ f a = 1) :
    ∑ a ∈ S, f a = (S.filter (fun a => f a = 1)).card := by
  have hcongr : ∑ a ∈ S, f a = ∑ a ∈ S, if f a = 1 then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rcases hf a ha with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hcongr, Finset.sum_boole]
  simp

private theorem reducedMediatedGraph_of_ilp_aux {d : ℕ} {M : Set (Fin d → ℝ)}
    {A V : Finset (Fin d → ℝ)} {sol : DiscreteMGPSol d}
    (hAV : A ⊆ V) (hVM : (V : Set (Fin d → ℝ)) ⊆ M)
    (hx : ∀ v ∈ V, sol.x v = 0 ∨ sol.x v = 1)
    (hy : ∀ v ∈ V, ∀ w ∈ V, sol.y v w = 0 ∨ sol.y v w = 1)
    (hc2 : ∀ v ∈ V, ∀ w ∈ V, sol.y v w ≤ sol.x w)
    (hc3 : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∈ V → sol.y v w ≤ sol.y v (2 • v - w))
    (hc4 : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∉ V → sol.y v w = 0)
    (hc5 : ∀ v ∈ V \ A, ∑ w ∈ V, sol.y v w = 2 * sol.x v)
    (hc6 : ∀ v ∈ A, sol.x v = 1) :
    IsReducedMediatedGraph M A (discreteSolToGraph A V sol) := by
  classical
  let G := discreteSolToGraph A V sol
  have hloop : ∀ v ∈ V \ A, sol.y v v = 0 := no_self_loop_aux hy hc3 hc4 hc5
  have hout_eq : ∀ v ∈ G.vertices \ A,
      G.outNeighbors v = (V.erase v).filter (fun w => sol.y v w = 1) := by
    intro v hv
    rcases mem_sdiff.mp hv with ⟨hvG, hvA⟩
    rcases mem_filter.mp hvG with ⟨hvV, hxv⟩
    ext w
    rw [G.mem_outNeighbors_iff, discreteSolToGraph_adj_iff]
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨_, hwV, _, _, hvw, hy1⟩
      exact ⟨⟨hvw.symm, hwV⟩, hy1⟩
    · rintro ⟨⟨hw_ne, hwV⟩, hy1⟩
      have hxw : sol.x w = 1 := by
        have hle := hc2 v hvV w hwV
        rcases hx w hwV with h0 | h1 <;> omega
      exact ⟨mem_sdiff.mpr ⟨hvV, hvA⟩, hwV, hxv, hxw, hw_ne.symm, hy1⟩
  have hdeg : ∀ v ∈ G.vertices \ A, G.outDeg v = 2 := by
    intro v hv
    rcases mem_sdiff.mp hv with ⟨hvG, hvA⟩
    rcases mem_filter.mp hvG with ⟨hvV, hxv⟩
    have hv_sdiff : v ∈ V \ A := mem_sdiff.mpr ⟨hvV, hvA⟩
    rw [GeoDigraph.outDeg_def, hout_eq v hv]
    have hsum_er : ∑ w ∈ V.erase v, sol.y v w =
        ((V.erase v).filter (fun w => sol.y v w = 1)).card :=
      binary_sum_eq_card_filter (V.erase v) (fun w => sol.y v w)
        (fun w hw => hy v hvV w (mem_erase.mp hw).2)
    have hsplit : sol.y v v + ∑ w ∈ V.erase v, sol.y v w = ∑ w ∈ V, sol.y v w :=
      Finset.add_sum_erase V (fun w => sol.y v w) hvV
    have h0 := hloop v hv_sdiff
    have hc5v := hc5 v hv_sdiff
    omega
  rw [isReducedMediatedGraph_iff, isMediatedGraph_iff]
  refine ⟨⟨?_, ?_, ?_⟩, hdeg, ?_⟩
  · intro v hv
    exact hVM (Finset.filter_subset _ _ hv)
  · intro a ha
    exact mem_filter.mpr ⟨hAV ha, hc6 a ha⟩
  · intro v hv
    have hdegv : G.outDeg v = 2 := hdeg v hv
    have hne : (G.outNeighbors v).Nonempty := by
      rw [← Finset.card_pos, ← GeoDigraph.outDeg_def, hdegv]; omega
    refine ⟨hne, fun w hw => ?_⟩
    rw [hout_eq v hv] at hw ⊢
    rcases mem_filter.mp hw with ⟨hw_er, hy1⟩
    rcases mem_erase.mp hw_er with ⟨hw_ne, hwV⟩
    have hvV : v ∈ V := (mem_filter.mp (mem_sdiff.mp hv).1).1
    have hvw_ne : v ≠ w := hw_ne.symm
    have hrefl_V : 2 • v - w ∈ V := by
      by_contra hnot
      have h0 := hc4 v hvV w hwV hvw_ne hnot
      omega
    have hrefl_ne_v : 2 • v - w ≠ v := by
      intro heq
      apply hw_ne
      ext i
      have hi := congrFun heq i
      simp only [Pi.sub_apply, two_nsmul, Pi.add_apply] at hi
      linarith
    have hrefl_y : sol.y v (2 • v - w) = 1 := by
      have hle := hc3 v hvV w hwV hvw_ne hrefl_V
      rcases hy v hvV (2 • v - w) hrefl_V with h0 | h1 <;> omega
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hrefl_ne_v, hrefl_V⟩, hrefl_y⟩
  · intro a ha
    rw [GeoDigraph.outDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hadj := (discreteSolToGraph_adj_iff A V sol a w).mp (G.mem_outNeighbors_iff.mp hw)
    exact (mem_sdiff.mp hadj.1).2 ha

/-! ### 1. Discrete Minimal Mediated Graph ILP `(D-MinMGP)` (Theorem 5) -/

/-- Feasibility constraints of the minimal mediated graph ILP `(D-MinMGP)`. -/
def IsDMinMGPFeasible {d : ℕ} (A B V : Finset (Fin d → ℝ))
    (sol : DiscreteMGPSol d) : Prop :=
  (∀ v ∈ V, sol.x v = 0 ∨ sol.x v = 1) ∧
  (∀ v ∈ V, ∀ w ∈ V, sol.y v w = 0 ∨ sol.y v w = 1) ∧
  (∀ v ∈ V, ∀ w ∈ V, sol.y v w ≤ sol.x v) ∧
  (∀ v ∈ V, ∀ w ∈ V, sol.y v w ≤ sol.x w) ∧
  (∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∈ V → sol.y v w ≤ sol.y v (2 • v - w)) ∧
  (∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∉ V → sol.y v w = 0) ∧
  (∀ v ∈ V \ A, ∑ w ∈ V, sol.y v w = 2 * sol.x v) ∧
  (∀ v ∈ A ∪ B, sol.x v = 1)

theorem isDMinMGPFeasible_iff {d : ℕ} {A B V : Finset (Fin d → ℝ)}
    {sol : DiscreteMGPSol d} :
    IsDMinMGPFeasible A B V sol ↔
      (∀ v ∈ V, sol.x v = 0 ∨ sol.x v = 1) ∧
      (∀ v ∈ V, ∀ w ∈ V, sol.y v w = 0 ∨ sol.y v w = 1) ∧
      (∀ v ∈ V, ∀ w ∈ V, sol.y v w ≤ sol.x v) ∧
      (∀ v ∈ V, ∀ w ∈ V, sol.y v w ≤ sol.x w) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∈ V → sol.y v w ≤ sol.y v (2 • v - w)) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∉ V → sol.y v w = 0) ∧
      (∀ v ∈ V \ A, ∑ w ∈ V, sol.y v w = 2 * sol.x v) ∧
      (∀ v ∈ A ∪ B, sol.x v = 1) := by rfl

/-- Objective function of `(D-MinMGP)`:
$|\mathcal{A}| + |\mathcal{B}| + \sum_{v \in V \setminus (\mathcal{A} \cup \mathcal{B})} x_v$. -/
noncomputable def dMinMGPObj {d : ℕ} (A B V : Finset (Fin d → ℝ)) (sol : DiscreteMGPSol d) : ℕ :=
  A.card + B.card + ∑ v ∈ V \ (A ∪ B), sol.x v

theorem dMinMGPObj_def {d : ℕ} (A B V : Finset (Fin d → ℝ)) (sol : DiscreteMGPSol d) :
    dMinMGPObj A B V sol = A.card + B.card + ∑ v ∈ V \ (A ∪ B), sol.x v := by rfl

/-- Optimality predicate for `(D-MinMGP)`: `sol` is feasible and minimizes `dMinMGPObj`. -/
def IsDMinMGPOptimal {d : ℕ} (A B V : Finset (Fin d → ℝ))
    (sol : DiscreteMGPSol d) : Prop :=
  IsDMinMGPFeasible A B V sol ∧
  ∀ sol' : DiscreteMGPSol d, IsDMinMGPFeasible A B V sol' →
    dMinMGPObj A B V sol ≤ dMinMGPObj A B V sol'

theorem isDMinMGPOptimal_iff {d : ℕ} {A B V : Finset (Fin d → ℝ)}
    {sol : DiscreteMGPSol d} :
    IsDMinMGPOptimal A B V sol ↔
      IsDMinMGPFeasible A B V sol ∧
      ∀ sol' : DiscreteMGPSol d, IsDMinMGPFeasible A B V sol' →
        dMinMGPObj A B V sol ≤ dMinMGPObj A B V sol' := by rfl

/-- Automatic looplessness by parity in `(D-MinMGP)`: for every feasible solution and every
$v \in V \setminus \mathcal{A}$, necessarily $y_{vv} = 0$. -/
theorem dMinMGP_no_self_loop {d : ℕ} {A B V : Finset (Fin d → ℝ)} {sol : DiscreteMGPSol d}
    (hsol : IsDMinMGPFeasible A B V sol) :
    ∀ v ∈ V \ A, sol.y v v = 0 := by
  rcases isDMinMGPFeasible_iff.mp hsol with ⟨_, hy, _, _, hc3, hc4, hc5, _⟩
  exact no_self_loop_aux hy hc3 hc4 hc5

/-- Soundness of `(D-MinMGP)`: every feasible solution induces a reduced $\mathcal{A}$-mediated
graph containing $\mathcal{B}$ whose objective equals $|V(G)| + |\mathcal{A} \cap \mathcal{B}|$. -/
theorem dMinMGP_to_reducedMediatedGraph {d : ℕ} {M : Set (Fin d → ℝ)}
    {A B V : Finset (Fin d → ℝ)} {sol : DiscreteMGPSol d}
    (hABV : A ∪ B ⊆ V) (hVM : (V : Set (Fin d → ℝ)) ⊆ M)
    (hsol : IsDMinMGPFeasible A B V sol) :
    InReducedMediatedFamily M A B (discreteSolToGraph A V sol) ∧
    dMinMGPObj A B V sol = (discreteSolToGraph A V sol).vertices.card + (A ∩ B).card := by
  classical
  rcases isDMinMGPFeasible_iff.mp hsol with ⟨hx, hy, _, hc2, hc3, hc4, hc5, hc6⟩
  have hAV : A ⊆ V := Finset.subset_union_left.trans hABV
  have hBV : B ⊆ V := Finset.subset_union_right.trans hABV
  have hred : IsReducedMediatedGraph M A (discreteSolToGraph A V sol) :=
    reducedMediatedGraph_of_ilp_aux hAV hVM hx hy hc2 hc3 hc4 hc5
      (fun a ha => hc6 a (mem_union_left _ ha))
  have hBG : B ⊆ (discreteSolToGraph A V sol).vertices := fun b hb =>
    mem_filter.mpr ⟨hBV hb, hc6 b (mem_union_right _ hb)⟩
  refine ⟨inReducedMediatedFamily_iff.mpr ⟨hred, hBG⟩, ?_⟩
  rw [dMinMGPObj_def, discreteSolToGraph_vertices, ← binary_sum_eq_card_filter V sol.x hx]
  have hsplit : ∑ v ∈ V, sol.x v = (∑ v ∈ A ∪ B, sol.x v) + ∑ v ∈ V \ (A ∪ B), sol.x v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hABV]
  have hsumAB : ∑ v ∈ A ∪ B, sol.x v = (A ∪ B).card := by
    rw [Finset.sum_congr rfl fun v hv => hc6 v hv, Finset.sum_const, smul_eq_mul, mul_one]
  have hcardAB : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  omega

/-- Completeness of `(D-MinMGP)`: every reduced $\mathcal{A}$-mediated graph $G$ containing
$\mathcal{B}$ with $V(G) \subseteq V$ arises from a feasible solution of `(D-MinMGP)`. -/
theorem exists_dMinMGP_of_reducedMediatedGraph {d : ℕ} {M : Set (Fin d → ℝ)}
    {A B V : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : InReducedMediatedFamily M A B G) (hGV : G.vertices ⊆ V) :
    ∃ sol : DiscreteMGPSol d,
      IsDMinMGPFeasible A B V sol ∧ discreteSolToGraph A V sol = G := by
  classical
  rcases inReducedMediatedFamily_iff.mp hG with ⟨hred, hBG⟩
  rcases isReducedMediatedGraph_iff.mp hred with ⟨hmed, hdeg2, hdeg0⟩
  rcases isMediatedGraph_iff.mp hmed with ⟨_, hAG, hmed_prop⟩
  let sol : DiscreteMGPSol d := {
    x := fun v => if v ∈ G.vertices then 1 else 0
    y := fun v w => if G.digraph.Adj v w then 1 else 0
  }
  have hnot_adj_base : ∀ v w, v ∈ A → ¬ G.digraph.Adj v w := by
    intro v w hvA hadj
    have h0 := hdeg0 v hvA
    rw [GeoDigraph.outDeg_def, Finset.card_eq_zero] at h0
    have hw : w ∈ G.outNeighbors v := G.mem_outNeighbors_iff.mpr hadj
    rw [h0] at hw
    exact Finset.notMem_empty w hw
  have hfeas : IsDMinMGPFeasible A B V sol := by
    rw [isDMinMGPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v _; simp only [sol]; split_ifs <;> simp
    · intro v _ w _; simp only [sol]; split_ifs <;> simp
    · intro v _ w _
      simp only [sol]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (G.adj_mem v w h1).1 h2
      · exact Nat.zero_le _
      · exact le_rfl
    · intro v _ w _
      simp only [sol]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (G.adj_mem v w h1).2 h2
      · exact Nat.zero_le _
      · exact le_rfl
    · intro v _ w _ _ _
      simp only [sol]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hvG : v ∈ G.vertices := (G.adj_mem v w h1).1
        have hvA : v ∉ A := fun ha => hnot_adj_base v w ha h1
        have hnb := (hmed_prop v (mem_sdiff.mpr ⟨hvG, hvA⟩)).2 w (G.mem_outNeighbors_iff.mpr h1)
        exact h2 (G.mem_outNeighbors_iff.mp hnb)
      · exact Nat.zero_le _
      · exact le_rfl
    · intro v _ w _ _ hnotV
      simp only [sol]
      split_ifs with h1
      · exfalso
        have hvG : v ∈ G.vertices := (G.adj_mem v w h1).1
        have hvA : v ∉ A := fun ha => hnot_adj_base v w ha h1
        have hnb := (hmed_prop v (mem_sdiff.mpr ⟨hvG, hvA⟩)).2 w (G.mem_outNeighbors_iff.mpr h1)
        exact hnotV (hGV (G.outNeighbors_subset_vertices v hnb))
      · rfl
    · intro v hv
      rcases mem_sdiff.mp hv with ⟨_, hvA⟩
      by_cases hvG : v ∈ G.vertices
      · have hfilt : V.filter (fun w => G.digraph.Adj v w) = G.outNeighbors v := by
          ext w
          rw [mem_filter, G.mem_outNeighbors_iff]
          exact ⟨fun h => h.2, fun h => ⟨hGV (G.adj_mem v w h).2, h⟩⟩
        have hsum : ∑ w ∈ V, sol.y v w = (G.outNeighbors v).card := by
          simp only [sol, Finset.sum_boole, Nat.cast_id, hfilt]
        rw [hsum, ← GeoDigraph.outDeg_def, hdeg2 v (mem_sdiff.mpr ⟨hvG, hvA⟩)]
        simp [sol, hvG]
      · have hsum : ∑ w ∈ V, sol.y v w = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_
          simp only [sol]
          split_ifs with hadj
          · exact absurd (G.adj_mem v w hadj).1 hvG
          · rfl
        rw [hsum]
        simp [sol, hvG]
    · intro v hv
      have hvG : v ∈ G.vertices := by
        rcases mem_union.mp hv with hA | hB
        · exact hAG hA
        · exact hBG hB
      simp [sol, hvG]
  refine ⟨sol, hfeas, ?_⟩
  ext u w
  · simp only [discreteSolToGraph_vertices, mem_filter, sol]
    constructor
    · rintro ⟨_, h⟩
      split_ifs at h with hu
      exact hu
    · intro hu
      exact ⟨hGV hu, by simp [hu]⟩
  · simp only [discreteSolToGraph_adj_iff, sol]
    constructor
    · rintro ⟨_, _, _, _, _, h⟩
      split_ifs at h with hadj
      exact hadj
    · intro hadj
      have huG : u ∈ G.vertices := (G.adj_mem u w hadj).1
      have hwG : w ∈ G.vertices := (G.adj_mem u w hadj).2
      have huA : u ∉ A := fun ha => hnot_adj_base u w ha hadj
      have hne : u ≠ w := fun h => G.loopless.not_adj_self u (h ▸ hadj)
      exact ⟨mem_sdiff.mpr ⟨hGV huG, huA⟩, hGV hwG, by simp [huG], by simp [hwG],
        hne, by simp [hadj]⟩

/-- Exactness of the minimal mediated graph ILP `(D-MinMGP)` (Theorem 5, `th:discrete`):
when the finite candidate set $V \subseteq \mathbb{M}$ contains $\mathcal{A} \cup \mathcal{B}$
and $\mathrm{conv}(\mathcal{A}) \cap \mathbb{M}$, feasibility of `(D-MinMGP)` is equivalent to
nonemptiness of $\mathcal{M}_{\mathcal{A}}^{\mathbb{M}}(\mathcal{B})$, every optimal solution
induces a minimal (and minimal reduced) mediated graph, and conversely every minimal reduced
mediated graph arises from an optimal solution. -/
theorem theorem5_dMinMGP_exact {d : ℕ} {M : Set (Fin d → ℝ)}
    {A B V : Finset (Fin d → ℝ)}
    (hABV : A ∪ B ⊆ V) (hVM : (V : Set (Fin d → ℝ)) ⊆ M)
    (hconv : convexHull ℝ (A : Set (Fin d → ℝ)) ∩ M ⊆ (V : Set (Fin d → ℝ))) :
    ((∃ sol : DiscreteMGPSol d, IsDMinMGPFeasible A B V sol) ↔
      (∃ G : GeoDigraph d, InMediatedFamily M A B G)) ∧
    (∀ sol : DiscreteMGPSol d, IsDMinMGPOptimal A B V sol →
      IsMinReducedMediatedGraph M A B (discreteSolToGraph A V sol) ∧
      IsMinMediatedGraph M A B (discreteSolToGraph A V sol)) ∧
    (∀ G : GeoDigraph d, IsMinReducedMediatedGraph M A B G →
      ∃ sol : DiscreteMGPSol d,
        IsDMinMGPOptimal A B V sol ∧ discreteSolToGraph A V sol = G) := by
  have hsub_V : ∀ G : GeoDigraph d, IsMediatedGraph M A G → G.vertices ⊆ V := by
    intro G hG v hv
    exact hconv ⟨isMediatedGraph_vertices_subset_convexHull hG hv,
      (isMediatedGraph_iff.mp hG).1 hv⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨sol, hsol⟩
      have hG := (dMinMGP_to_reducedMediatedGraph hABV hVM hsol).1
      rcases inReducedMediatedFamily_iff.mp hG with ⟨hred, hBG⟩
      exact ⟨discreteSolToGraph A V sol,
        inMediatedFamily_iff.mpr ⟨(isReducedMediatedGraph_iff.mp hred).1, hBG⟩⟩
    · rintro ⟨G, hG⟩
      rcases inMediatedFamily_iff.mp hG with ⟨hmed, hBG⟩
      rcases exists_reduced_of_isMediatedGraph hmed with ⟨G', hVG', _, hred'⟩
      have hG'fam : InReducedMediatedFamily M A B G' :=
        inReducedMediatedFamily_iff.mpr ⟨hred', hVG'.symm ▸ hBG⟩
      have hG'V : G'.vertices ⊆ V :=
        hsub_V G' (isReducedMediatedGraph_iff.mp hred').1
      rcases exists_dMinMGP_of_reducedMediatedGraph hG'fam hG'V with ⟨sol, hsol, _⟩
      exact ⟨sol, hsol⟩
  · intro sol hopt
    rcases isDMinMGPOptimal_iff.mp hopt with ⟨hfeas, hmin⟩
    rcases dMinMGP_to_reducedMediatedGraph hABV hVM hfeas with ⟨hGfam, hobj⟩
    have hminRed : IsMinReducedMediatedGraph M A B (discreteSolToGraph A V sol) := by
      rw [isMinReducedMediatedGraph_iff]
      refine ⟨hGfam, fun G' hG' => ?_⟩
      have hG'V : G'.vertices ⊆ V :=
        hsub_V G' (isReducedMediatedGraph_iff.mp (inReducedMediatedFamily_iff.mp hG').1).1
      rcases exists_dMinMGP_of_reducedMediatedGraph hG' hG'V with ⟨sol', hsol', hEq'⟩
      have hobj' := (dMinMGP_to_reducedMediatedGraph hABV hVM hsol').2
      have hle := hmin sol' hsol'
      rw [hobj, hobj', hEq'] at hle
      omega
    exact ⟨hminRed, (isMinReducedMediatedGraph_iff_isMinMediatedGraph_and_reduced.mp hminRed).1⟩
  · intro G hminRed
    rcases isMinReducedMediatedGraph_iff.mp hminRed with ⟨hGfam, hmin⟩
    have hGV : G.vertices ⊆ V :=
      hsub_V G (isReducedMediatedGraph_iff.mp (inReducedMediatedFamily_iff.mp hGfam).1).1
    rcases exists_dMinMGP_of_reducedMediatedGraph hGfam hGV with ⟨sol, hfeas, hEq⟩
    refine ⟨sol, isDMinMGPOptimal_iff.mpr ⟨hfeas, fun sol' hfeas' => ?_⟩, hEq⟩
    have hobj := (dMinMGP_to_reducedMediatedGraph hABV hVM hfeas).2
    rcases dMinMGP_to_reducedMediatedGraph hABV hVM hfeas' with ⟨hG'fam, hobj'⟩
    have hcard := hmin (discreteSolToGraph A V sol') hG'fam
    rw [hobj, hobj', hEq]
    omega

/-! ### 2. Structural Remarks after Theorem 5 -/

/-- Redundancy of the outgoing arc-vertex constraint on $V \setminus \mathcal{A}$:
binary indicators satisfying the outdegree constraint $\sum_{w \in V} y_{vw} = 2 x_v$
automatically satisfy $y_{vw} \le x_v$ for all $v \in V \setminus \mathcal{A}$ and $w \in V$. -/
theorem dMinMGP_c1_of_c5 {d : ℕ} {A V : Finset (Fin d → ℝ)} {sol : DiscreteMGPSol d}
    (hx : ∀ v ∈ V, sol.x v = 0 ∨ sol.x v = 1)
    (hy : ∀ v ∈ V, ∀ w ∈ V, sol.y v w = 0 ∨ sol.y v w = 1)
    (hc5 : ∀ v ∈ V \ A, ∑ w ∈ V, sol.y v w = 2 * sol.x v) :
    ∀ v ∈ V \ A, ∀ w ∈ V, sol.y v w ≤ sol.x v := by
  intro v hv w hw
  have hvV : v ∈ V := (mem_sdiff.mp hv).1
  rcases hx v hvV with h0 | h1
  · have hsum0 : ∑ u ∈ V, sol.y v u = 0 := by rw [hc5 v hv, h0]
    have hle : sol.y v w ≤ ∑ u ∈ V, sol.y v u :=
      Finset.single_le_sum (f := fun u => sol.y v u) (fun _ _ => Nat.zero_le _) hw
    omega
  · rcases hy v hvV w hw with hy0 | hy1 <;> omega

/-- Equivalence between the disaggregated incoming arc-vertex constraint $y_{vw} \le x_w$
and its aggregated form $\sum_{v \in V} y_{vw} \le |V| x_w$ for binary variables on $V$. -/
theorem dMinMGP_c2_iff_aggregated {d : ℕ} {V : Finset (Fin d → ℝ)} {sol : DiscreteMGPSol d}
    (hx : ∀ v ∈ V, sol.x v = 0 ∨ sol.x v = 1)
    (hy : ∀ v ∈ V, ∀ w ∈ V, sol.y v w = 0 ∨ sol.y v w = 1) :
    (∀ v ∈ V, ∀ w ∈ V, sol.y v w ≤ sol.x w) ↔
      (∀ w ∈ V, ∑ v ∈ V, sol.y v w ≤ V.card * sol.x w) := by
  constructor
  · intro hc2 w hw
    calc
      ∑ v ∈ V, sol.y v w ≤ ∑ _v ∈ V, sol.x w := Finset.sum_le_sum fun v hv => hc2 v hv w hw
      _ = V.card * sol.x w := by simp
  · intro hagg v hv w hw
    rcases hx w hw with h0 | h1
    · have hsum0 : ∑ u ∈ V, sol.y u w ≤ 0 := by simpa [h0] using hagg w hw
      have hle : sol.y v w ≤ ∑ u ∈ V, sol.y u w :=
        Finset.single_le_sum (f := fun u => sol.y u w) (fun _ _ => Nat.zero_le _) hv
      omega
    · rcases hy v hv w hw with hy0 | hy1 <;> omega

/-- Total number of outgoing arcs from $V \setminus \mathcal{A}$ in any feasible solution of
`(D-MinMGP)` equals $2 (|V(G)| - |\mathcal{A}|)$. In particular, summing over all pairs
$(v, w)$ instead of a previously obtained arc set $E$ would cut off every solution of the same
vertex cardinality (Remark 2.2, `remark:allmin`). -/
theorem sum_arcs_eq_two_mul_nonbase {d : ℕ} {A B V : Finset (Fin d → ℝ)}
    {sol : DiscreteMGPSol d} (hAV : A ⊆ V) (hsol : IsDMinMGPFeasible A B V sol) :
    ∑ v ∈ V \ A, ∑ w ∈ V, sol.y v w =
      2 * ((discreteSolToGraph A V sol).vertices.card - A.card) := by
  classical
  rcases isDMinMGPFeasible_iff.mp hsol with ⟨hx, _, _, _, _, _, hc5, hc6⟩
  have hsum_y : ∑ v ∈ V \ A, ∑ w ∈ V, sol.y v w = 2 * ∑ v ∈ V \ A, sol.x v := by
    rw [Finset.sum_congr rfl fun v hv => hc5 v hv, ← Finset.mul_sum]
  rw [hsum_y, discreteSolToGraph_vertices, ← binary_sum_eq_card_filter V sol.x hx]
  have hsplit : ∑ v ∈ V, sol.x v = (∑ v ∈ A, sol.x v) + ∑ v ∈ V \ A, sol.x v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAV]
  have hsumA : ∑ v ∈ A, sol.x v = A.card := by
    rw [Finset.sum_congr rfl fun a ha => hc6 a (mem_union_left _ ha),
      Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- Strict-inequality form of the no-good cut (Remark 2.2, `remark:allmin`): among feasible
solutions with the same vertex cardinality as `sol₀`, the arc sum over `sol₀`'s arc set `E` is
strictly smaller than `|E|` if and only if the induced graphs are distinct. -/
theorem nogood_cut_exact_lt {d : ℕ} {A B V : Finset (Fin d → ℝ)}
    {sol₀ sol : DiscreteMGPSol d} {E : Finset ((Fin d → ℝ) × (Fin d → ℝ))}
    (hAV : A ⊆ V)
    (hsol₀ : IsDMinMGPFeasible A B V sol₀)
    (hsol : IsDMinMGPFeasible A B V sol)
    (hcard : (discreteSolToGraph A V sol).vertices.card =
      (discreteSolToGraph A V sol₀).vertices.card)
    (hE_mem : ∀ p ∈ E, p.1 ∈ V \ A ∧ p.2 ∈ V ∧ sol₀.y p.1 p.2 = 1)
    (hE_card : E.card = ∑ v ∈ V \ A, ∑ w ∈ V, sol₀.y v w) :
    (∑ p ∈ E, sol.y p.1 p.2 < E.card) ↔
      discreteSolToGraph A V sol ≠ discreteSolToGraph A V sol₀ := by
  classical
  rcases isDMinMGPFeasible_iff.mp hsol₀ with ⟨hx₀, hy₀, hc1₀, hc2₀, _, _, _, hc6₀⟩
  rcases isDMinMGPFeasible_iff.mp hsol with ⟨hx, hy, hc1, hc2, _, _, _, hc6⟩
  have hloop₀ := dMinMGP_no_self_loop hsol₀
  have hloop := dMinMGP_no_self_loop hsol
  let E₀ : Finset ((Fin d → ℝ) × (Fin d → ℝ)) :=
    ((V \ A) ×ˢ V).filter (fun p => sol₀.y p.1 p.2 = 1)
  let E₁ : Finset ((Fin d → ℝ) × (Fin d → ℝ)) :=
    ((V \ A) ×ˢ V).filter (fun p => sol.y p.1 p.2 = 1)
  have hE₀_card : E₀.card = ∑ v ∈ V \ A, ∑ w ∈ V, sol₀.y v w := by
    rw [← Finset.sum_product']
    exact (binary_sum_eq_card_filter ((V \ A) ×ˢ V) (fun p => sol₀.y p.1 p.2)
      (fun p hp => hy₀ p.1 (mem_sdiff.mp (mem_product.mp hp).1).1 p.2 (mem_product.mp hp).2)).symm
  have hE₁_card : E₁.card = ∑ v ∈ V \ A, ∑ w ∈ V, sol.y v w := by
    rw [← Finset.sum_product']
    exact (binary_sum_eq_card_filter ((V \ A) ×ˢ V) (fun p => sol.y p.1 p.2)
      (fun p hp => hy p.1 (mem_sdiff.mp (mem_product.mp hp).1).1 p.2 (mem_product.mp hp).2)).symm
  have hE_sub : E ⊆ E₀ := fun p hp => by
    rcases hE_mem p hp with ⟨h1, h2, h3⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, h3⟩
  have hE_eq : E = E₀ := Finset.eq_of_subset_of_card_le hE_sub (by omega)
  have hE₁_eq_E₀_card : E₁.card = E₀.card := by
    rw [hE₁_card, hE₀_card, sum_arcs_eq_two_mul_nonbase hAV hsol,
      sum_arcs_eq_two_mul_nonbase hAV hsol₀, hcard]
  have hsum_inter : ∑ p ∈ E, sol.y p.1 p.2 = (E ∩ E₁).card := by
    rw [binary_sum_eq_card_filter E (fun p => sol.y p.1 p.2) (fun p hp => by
      rcases hE_mem p hp with ⟨h1, h2, _⟩
      exact hy p.1 (mem_sdiff.mp h1).1 p.2 h2)]
    congr 1
    ext p
    simp only [mem_filter, mem_inter, E₁, mem_product]
    constructor
    · rintro ⟨hpE, hy1⟩
      rcases hE_mem p hpE with ⟨h1, h2, _⟩
      exact ⟨hpE, ⟨h1, h2⟩, hy1⟩
    · rintro ⟨hpE, _, hy1⟩
      exact ⟨hpE, hy1⟩
  have hadj_iff : ∀ u w, (discreteSolToGraph A V sol).digraph.Adj u w ↔ (u, w) ∈ E₁ := by
    intro u w
    rw [discreteSolToGraph_adj_iff]
    simp only [E₁, mem_filter, mem_product]
    constructor
    · rintro ⟨hu, hw, _, _, _, hy1⟩; exact ⟨⟨hu, hw⟩, hy1⟩
    · rintro ⟨⟨hu, hw⟩, hy1⟩
      have huV : u ∈ V := (mem_sdiff.mp hu).1
      have hxu : sol.x u = 1 := by
        have := hc1 u huV w hw; rcases hx u huV with h0 | h1 <;> omega
      have hxw : sol.x w = 1 := by
        have := hc2 u huV w hw; rcases hx w hw with h0 | h1 <;> omega
      have hne : u ≠ w := by
        intro heq; subst heq; have := hloop u hu; omega
      exact ⟨hu, hw, hxu, hxw, hne, hy1⟩
  have hadj₀_iff : ∀ u w, (discreteSolToGraph A V sol₀).digraph.Adj u w ↔ (u, w) ∈ E₀ := by
    intro u w
    rw [discreteSolToGraph_adj_iff]
    simp only [E₀, mem_filter, mem_product]
    constructor
    · rintro ⟨hu, hw, _, _, _, hy1⟩; exact ⟨⟨hu, hw⟩, hy1⟩
    · rintro ⟨⟨hu, hw⟩, hy1⟩
      have huV : u ∈ V := (mem_sdiff.mp hu).1
      have hxu : sol₀.x u = 1 := by
        have := hc1₀ u huV w hw; rcases hx₀ u huV with h0 | h1 <;> omega
      have hxw : sol₀.x w = 1 := by
        have := hc2₀ u huV w hw; rcases hx₀ w hw with h0 | h1 <;> omega
      have hne : u ≠ w := by
        intro heq; subst heq; have := hloop₀ u hu; omega
      exact ⟨hu, hw, hxu, hxw, hne, hy1⟩
  have hgraph_eq_iff : discreteSolToGraph A V sol = discreteSolToGraph A V sol₀ ↔ E₁ = E₀ := by
    constructor
    · intro hEq
      ext ⟨u, w⟩
      rw [← hadj_iff u w, ← hadj₀_iff u w, hEq]
    · intro hEq
      have hred := reducedMediatedGraph_of_ilp_aux hAV (Set.subset_univ _) hx hy hc2
        (isDMinMGPFeasible_iff.mp hsol).2.2.2.2.1
        (isDMinMGPFeasible_iff.mp hsol).2.2.2.2.2.1
        (isDMinMGPFeasible_iff.mp hsol).2.2.2.2.2.2.1
        (fun a ha => hc6 a (mem_union_left _ ha))
      have hred₀ := reducedMediatedGraph_of_ilp_aux hAV (Set.subset_univ _) hx₀ hy₀ hc2₀
        (isDMinMGPFeasible_iff.mp hsol₀).2.2.2.2.1
        (isDMinMGPFeasible_iff.mp hsol₀).2.2.2.2.2.1
        (isDMinMGPFeasible_iff.mp hsol₀).2.2.2.2.2.2.1
        (fun a ha => hc6₀ a (mem_union_left _ ha))
      ext u w
      · by_cases huA : u ∈ A
        · have h1 : u ∈ (discreteSolToGraph A V sol).vertices :=
            (isMediatedGraph_iff.mp (isReducedMediatedGraph_iff.mp hred).1).2.1 huA
          have h0 : u ∈ (discreteSolToGraph A V sol₀).vertices :=
            (isMediatedGraph_iff.mp (isReducedMediatedGraph_iff.mp hred₀).1).2.1 huA
          exact ⟨fun _ => h0, fun _ => h1⟩
        · constructor
          · intro hu
            rcases ((isMediatedGraph_iff.mp (isReducedMediatedGraph_iff.mp hred).1).2.2 u
              (mem_sdiff.mpr ⟨hu, huA⟩)).1 with ⟨z, hz⟩
            have hadj : (discreteSolToGraph A V sol).digraph.Adj u z :=
              (discreteSolToGraph A V sol).mem_outNeighbors_iff.mp hz
            have hadj₀ : (discreteSolToGraph A V sol₀).digraph.Adj u z :=
              (hadj₀_iff u z).mpr (hEq ▸ (hadj_iff u z).mp hadj)
            exact ((discreteSolToGraph A V sol₀).adj_mem u z hadj₀).1
          · intro hu
            rcases ((isMediatedGraph_iff.mp (isReducedMediatedGraph_iff.mp hred₀).1).2.2 u
              (mem_sdiff.mpr ⟨hu, huA⟩)).1 with ⟨z, hz⟩
            have hadj₀ : (discreteSolToGraph A V sol₀).digraph.Adj u z :=
              (discreteSolToGraph A V sol₀).mem_outNeighbors_iff.mp hz
            have hadj : (discreteSolToGraph A V sol).digraph.Adj u z :=
              (hadj_iff u z).mpr (hEq.symm ▸ (hadj₀_iff u z).mp hadj₀)
            exact ((discreteSolToGraph A V sol).adj_mem u z hadj).1
      · rw [hadj_iff u w, hadj₀_iff u w, hEq]
  rw [hsum_inter, ne_eq, hgraph_eq_iff, ← ne_eq, hE_eq]
  constructor
  · intro hlt hEq
    rw [hEq, Finset.inter_self] at hlt
    exact lt_irrefl _ hlt
  · intro hne
    by_contra hge
    have hle : E₀.card ≤ (E₀ ∩ E₁).card := not_lt.mp hge
    have hinter_eq : E₀ ∩ E₁ = E₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
    have hsub : E₀ ⊆ E₁ := by
      intro p hp
      rw [← hinter_eq] at hp
      exact (mem_inter.mp hp).2
    exact hne (Finset.eq_of_subset_of_card_le hsub hE₁_eq_E₀_card.le).symm

/-- Exactness of the no-good cut $\sum_{(v,w) \in E} y_{vw} \le |E| - 1$ when $E$ is nonempty
(Remark 2.2, `remark:allmin`). -/
theorem nogood_cut_exact {d : ℕ} {A B V : Finset (Fin d → ℝ)}
    {sol₀ sol : DiscreteMGPSol d} {E : Finset ((Fin d → ℝ) × (Fin d → ℝ))}
    (hAV : A ⊆ V)
    (hsol₀ : IsDMinMGPFeasible A B V sol₀)
    (hsol : IsDMinMGPFeasible A B V sol)
    (hcard : (discreteSolToGraph A V sol).vertices.card =
      (discreteSolToGraph A V sol₀).vertices.card)
    (hE_mem : ∀ p ∈ E, p.1 ∈ V \ A ∧ p.2 ∈ V ∧ sol₀.y p.1 p.2 = 1)
    (hE_card : E.card = ∑ v ∈ V \ A, ∑ w ∈ V, sol₀.y v w)
    (hE_pos : 0 < E.card) :
    (∑ p ∈ E, sol.y p.1 p.2 ≤ E.card - 1) ↔
      discreteSolToGraph A V sol ≠ discreteSolToGraph A V sol₀ := by
  rw [← nogood_cut_exact_lt hAV hsol₀ hsol hcard hE_mem hE_card]
  omega

/-! ### 3. Discrete Maximal Mediated Graph ILP `(D-MaxMGP)` (Theorem 8) -/

/-- Feasibility constraints of the maximal mediated graph ILP `(D-MaxMGP)`. -/
def IsDMaxMGPFeasible {d : ℕ} (A V : Finset (Fin d → ℝ))
    (sol : DiscreteMGPSol d) : Prop :=
  (∀ v ∈ V, sol.x v = 0 ∨ sol.x v = 1) ∧
  (∀ v ∈ V, ∀ w ∈ V, sol.y v w = 0 ∨ sol.y v w = 1) ∧
  (∀ w ∈ V, ∑ v ∈ V, sol.y v w ≤ V.card * sol.x w) ∧
  (∀ v ∈ A, ∑ w ∈ V, sol.y v w ≤ V.card * sol.x v) ∧
  (∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∈ V → sol.y v w ≤ sol.y v (2 • v - w)) ∧
  (∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∉ V → sol.y v w = 0) ∧
  (∀ v ∈ V \ A, ∑ w ∈ V, sol.y v w = 2 * sol.x v) ∧
  (∀ v ∈ A, sol.x v = 1)

theorem isDMaxMGPFeasible_iff {d : ℕ} {A V : Finset (Fin d → ℝ)}
    {sol : DiscreteMGPSol d} :
    IsDMaxMGPFeasible A V sol ↔
      (∀ v ∈ V, sol.x v = 0 ∨ sol.x v = 1) ∧
      (∀ v ∈ V, ∀ w ∈ V, sol.y v w = 0 ∨ sol.y v w = 1) ∧
      (∀ w ∈ V, ∑ v ∈ V, sol.y v w ≤ V.card * sol.x w) ∧
      (∀ v ∈ A, ∑ w ∈ V, sol.y v w ≤ V.card * sol.x v) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∈ V → sol.y v w ≤ sol.y v (2 • v - w)) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 • v - w ∉ V → sol.y v w = 0) ∧
      (∀ v ∈ V \ A, ∑ w ∈ V, sol.y v w = 2 * sol.x v) ∧
      (∀ v ∈ A, sol.x v = 1) := by rfl

/-- Objective function of `(D-MaxMGP)`: $|\mathcal{A}| + \sum_{v \in V \setminus \mathcal{A}}
x_v$. -/
noncomputable def dMaxMGPObj {d : ℕ} (A V : Finset (Fin d → ℝ)) (sol : DiscreteMGPSol d) : ℕ :=
  A.card + ∑ v ∈ V \ A, sol.x v

theorem dMaxMGPObj_def {d : ℕ} (A V : Finset (Fin d → ℝ)) (sol : DiscreteMGPSol d) :
    dMaxMGPObj A V sol = A.card + ∑ v ∈ V \ A, sol.x v := by rfl

/-- Optimality predicate for `(D-MaxMGP)`: `sol` is feasible and maximizes `dMaxMGPObj`. -/
def IsDMaxMGPOptimal {d : ℕ} (A V : Finset (Fin d → ℝ))
    (sol : DiscreteMGPSol d) : Prop :=
  IsDMaxMGPFeasible A V sol ∧
  ∀ sol' : DiscreteMGPSol d, IsDMaxMGPFeasible A V sol' →
    dMaxMGPObj A V sol' ≤ dMaxMGPObj A V sol

theorem isDMaxMGPOptimal_iff {d : ℕ} {A V : Finset (Fin d → ℝ)}
    {sol : DiscreteMGPSol d} :
    IsDMaxMGPOptimal A V sol ↔
      IsDMaxMGPFeasible A V sol ∧
      ∀ sol' : DiscreteMGPSol d, IsDMaxMGPFeasible A V sol' →
        dMaxMGPObj A V sol' ≤ dMaxMGPObj A V sol := by rfl

/-- Soundness of `(D-MaxMGP)`: every feasible solution induces a reduced $\mathcal{A}$-mediated
graph whose vertex cardinality equals the objective value. -/
theorem dMaxMGP_to_reducedMediatedGraph {d : ℕ} {M : Set (Fin d → ℝ)}
    {A V : Finset (Fin d → ℝ)} {sol : DiscreteMGPSol d}
    (hAV : A ⊆ V) (hVM : (V : Set (Fin d → ℝ)) ⊆ M)
    (hsol : IsDMaxMGPFeasible A V sol) :
    IsReducedMediatedGraph M A (discreteSolToGraph A V sol) ∧
    dMaxMGPObj A V sol = (discreteSolToGraph A V sol).vertices.card := by
  classical
  rcases isDMaxMGPFeasible_iff.mp hsol with ⟨hx, hy, hc1, _, hc3, hc4, hc5, hc6⟩
  have hc2 : ∀ v ∈ V, ∀ w ∈ V, sol.y v w ≤ sol.x w :=
    (dMinMGP_c2_iff_aggregated hx hy).mpr hc1
  refine ⟨reducedMediatedGraph_of_ilp_aux hAV hVM hx hy hc2 hc3 hc4 hc5 hc6, ?_⟩
  rw [dMaxMGPObj_def, discreteSolToGraph_vertices, ← binary_sum_eq_card_filter V sol.x hx]
  have hsplit : ∑ v ∈ V, sol.x v = (∑ v ∈ A, sol.x v) + ∑ v ∈ V \ A, sol.x v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAV]
  have hsumA : ∑ v ∈ A, sol.x v = A.card := by
    rw [Finset.sum_congr rfl fun a ha => hc6 a ha, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- Completeness of `(D-MaxMGP)`: every reduced $\mathcal{A}$-mediated graph $G$ with
$V(G) \subseteq V$ arises from a feasible solution of `(D-MaxMGP)`. -/
theorem exists_dMaxMGP_of_reducedMediatedGraph {d : ℕ} {M : Set (Fin d → ℝ)}
    {A V : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hAV : A ⊆ V) (hG : IsReducedMediatedGraph M A G) (hGV : G.vertices ⊆ V) :
    ∃ sol : DiscreteMGPSol d,
      IsDMaxMGPFeasible A V sol ∧ discreteSolToGraph A V sol = G := by
  have hGfam : InReducedMediatedFamily M A ∅ G :=
    inReducedMediatedFamily_iff.mpr ⟨hG, Finset.empty_subset _⟩
  rcases exists_dMinMGP_of_reducedMediatedGraph hGfam hGV with ⟨sol, hminFeas, hEq⟩
  rcases isDMinMGPFeasible_iff.mp hminFeas with ⟨hx, hy, hc1, hc2, hc3, hc4, hc5, hc6⟩
  refine ⟨sol, isDMaxMGPFeasible_iff.mpr ⟨hx, hy,
    (dMinMGP_c2_iff_aggregated hx hy).mp hc2, ?_, hc3, hc4, hc5,
    fun a ha => hc6 a (mem_union_left _ ha)⟩, hEq⟩
  intro v hvA
  calc
    ∑ w ∈ V, sol.y v w ≤ ∑ _w ∈ V, sol.x v := Finset.sum_le_sum fun w hw => hc1 v (hAV hvA) w hw
    _ = V.card * sol.x v := by simp

/-- Exactness of the maximal mediated graph ILP `(D-MaxMGP)` (Theorem 8, `th:max_discrete`):
on any lattice domain $\mathbb{M} \subseteq \mathbb{Z}^d$ containing $\mathcal{A}$ with
$V = \mathrm{conv}(\mathcal{A}) \cap \mathbb{M}$, an optimal solution exists, every optimal
solution induces a reduced maximal mediated graph whose vertex set is the unique maximal
$\mathcal{A}$-mediated set, and conversely every reduced maximal mediated graph arises from an
optimal solution. -/
theorem theorem8_dMaxMGP_exact {d : ℕ} {M : Set (Fin d → ℝ)}
    {A V : Finset (Fin d → ℝ)}
    (hMZ : M ⊆ intLattice d) (hAM : (A : Set (Fin d → ℝ)) ⊆ M)
    (hV : (V : Set (Fin d → ℝ)) = convexHull ℝ (A : Set (Fin d → ℝ)) ∩ M) :
    (∃ sol : DiscreteMGPSol d, IsDMaxMGPOptimal A V sol) ∧
    (∀ sol : DiscreteMGPSol d, IsDMaxMGPOptimal A V sol →
      IsMaxMediatedGraph M A (discreteSolToGraph A V sol) ∧
      IsReducedMediatedGraph M A (discreteSolToGraph A V sol) ∧
      IsMaxMediatedSet M A (discreteSolToGraph A V sol).vertices ∧
      dMaxMGPObj A V sol = (discreteSolToGraph A V sol).vertices.card) ∧
    (∀ G : GeoDigraph d, IsReducedMediatedGraph M A G → IsMaxMediatedGraph M A G →
      ∃ sol : DiscreteMGPSol d,
        IsDMaxMGPOptimal A V sol ∧ discreteSolToGraph A V sol = G) := by
  have hAV : A ⊆ V := by
    intro a ha
    have : a ∈ (V : Set (Fin d → ℝ)) := hV.symm ▸ ⟨subset_convexHull ℝ _ ha, hAM ha⟩
    exact Finset.mem_coe.mp this
  have hVM : (V : Set (Fin d → ℝ)) ⊆ M := by
    rw [hV]; exact Set.inter_subset_right
  have hsub_V : ∀ G : GeoDigraph d, IsMediatedGraph M A G → G.vertices ⊆ V := by
    intro G hG v hv
    have : v ∈ (V : Set (Fin d → ℝ)) :=
      hV.symm ▸ ⟨isMediatedGraph_vertices_subset_convexHull hG hv, (isMediatedGraph_iff.mp hG).1 hv⟩
    exact Finset.mem_coe.mp this
  have hconv : ∀ G : GeoDigraph d, IsReducedMediatedGraph M A G → IsMaxMediatedGraph M A G →
      ∃ sol : DiscreteMGPSol d,
        IsDMaxMGPOptimal A V sol ∧ discreteSolToGraph A V sol = G := by
    intro G hred hmax
    have hGV : G.vertices ⊆ V := hsub_V G (isReducedMediatedGraph_iff.mp hred).1
    rcases exists_dMaxMGP_of_reducedMediatedGraph hAV hred hGV with ⟨sol, hfeas, hEq⟩
    have hobj := (dMaxMGP_to_reducedMediatedGraph hAV hVM hfeas).2
    refine ⟨sol, isDMaxMGPOptimal_iff.mpr ⟨hfeas, fun sol' hfeas' => ?_⟩, hEq⟩
    rcases dMaxMGP_to_reducedMediatedGraph hAV hVM hfeas' with ⟨hred', hobj'⟩
    have hle := (isMaxMediatedGraph_iff.mp hmax).2 (discreteSolToGraph A V sol')
      (isReducedMediatedGraph_iff.mp hred').1
    rw [hobj, hobj', hEq]
    exact hle
  refine ⟨?_, ?_, hconv⟩
  · obtain ⟨G, hred, hmax⟩ := exists_isMaxMediatedGraph_of_subset_intLattice hMZ hAM
    obtain ⟨sol, hopt, _⟩ := hconv G hred hmax
    exact ⟨sol, hopt⟩
  · intro sol hopt
    rcases isDMaxMGPOptimal_iff.mp hopt with ⟨hfeas, hmax⟩
    rcases dMaxMGP_to_reducedMediatedGraph hAV hVM hfeas with ⟨hred, hobj⟩
    have hmed : IsMediatedGraph M A (discreteSolToGraph A V sol) :=
      (isReducedMediatedGraph_iff.mp hred).1
    have hGmax : IsMaxMediatedGraph M A (discreteSolToGraph A V sol) := by
      rw [isMaxMediatedGraph_iff]
      refine ⟨hmed, fun G' hG' => ?_⟩
      rcases exists_reduced_of_isMediatedGraph hG' with ⟨G'', hVG'', _, hred''⟩
      have hG''V : G''.vertices ⊆ V := hsub_V G'' (isReducedMediatedGraph_iff.mp hred'').1
      rcases exists_dMaxMGP_of_reducedMediatedGraph hAV hred'' hG''V with ⟨sol', hfeas', hEq'⟩
      have hobj' := (dMaxMGP_to_reducedMediatedGraph hAV hVM hfeas').2
      have hle := hmax sol' hfeas'
      rw [hobj, hobj', hEq', hVG''] at hle
      exact hle
    exact ⟨hGmax, hred, (isMaxMediatedGraph_iff_isMaxMediatedSet hmed).mp hGmax, hobj⟩

/-! ### 5. Even-Children `(D-MaxMGP-even)` and Repaired ILP Corollary 3 -/

/-- Feasibility constraints of the even-children maximal mediated graph ILP `(D-MaxMGP-even)`:
`(D-MaxMGP)` together with the restriction that outgoing arcs from $V \setminus \mathcal{A}$
land in $(2\mathbb{Z})^d$. -/
def IsDMaxMGPEvenFeasible {d : ℕ} (A V : Finset (Fin d → ℝ))
    (sol : DiscreteMGPSol d) : Prop :=
  IsDMaxMGPFeasible A V sol ∧
  ∀ v ∈ V \ A, ∀ w ∈ V, sol.y v w = 1 → w ∈ evenIntLattice d

theorem isDMaxMGPEvenFeasible_iff {d : ℕ} {A V : Finset (Fin d → ℝ)}
    {sol : DiscreteMGPSol d} :
    IsDMaxMGPEvenFeasible A V sol ↔
      IsDMaxMGPFeasible A V sol ∧
      ∀ v ∈ V \ A, ∀ w ∈ V, sol.y v w = 1 → w ∈ evenIntLattice d := by rfl

/-- Optimality predicate for `(D-MaxMGP-even)`: feasible and maximizes `dMaxMGPObj`. -/
def IsDMaxMGPEvenOptimal {d : ℕ} (A V : Finset (Fin d → ℝ))
    (sol : DiscreteMGPSol d) : Prop :=
  IsDMaxMGPEvenFeasible A V sol ∧
  ∀ sol' : DiscreteMGPSol d, IsDMaxMGPEvenFeasible A V sol' →
    dMaxMGPObj A V sol' ≤ dMaxMGPObj A V sol

theorem isDMaxMGPEvenOptimal_iff {d : ℕ} {A V : Finset (Fin d → ℝ)}
    {sol : DiscreteMGPSol d} :
    IsDMaxMGPEvenOptimal A V sol ↔
      IsDMaxMGPEvenFeasible A V sol ∧
      ∀ sol' : DiscreteMGPSol d, IsDMaxMGPEvenFeasible A V sol' →
        dMaxMGPObj A V sol' ≤ dMaxMGPObj A V sol := by rfl

/-- Soundness of `(D-MaxMGP-even)`: every feasible solution induces a reduced even-children
$\mathcal{A}$-mediated graph whose vertex cardinality equals the objective value. -/
theorem dMaxMGPEven_to_reducedEvenMediatedGraph {d : ℕ}
    {A V : Finset (Fin d → ℝ)} {sol : DiscreteMGPSol d}
    (hAV : A ⊆ V) (hVZ : (V : Set (Fin d → ℝ)) ⊆ intLattice d)
    (hsol : IsDMaxMGPEvenFeasible A V sol) :
    IsReducedEvenMediatedGraph A (discreteSolToGraph A V sol) ∧
    dMaxMGPObj A V sol = (discreteSolToGraph A V sol).vertices.card := by
  rcases isDMaxMGPEvenFeasible_iff.mp hsol with ⟨hmax, heven⟩
  rcases dMaxMGP_to_reducedMediatedGraph hAV hVZ hmax with ⟨hred, hobj⟩
  refine ⟨isReducedEvenMediatedGraph_iff.mpr ⟨hred, ?_⟩, hobj⟩
  intro v _ w hw
  have hadj := (discreteSolToGraph_adj_iff A V sol v w).mp
    ((discreteSolToGraph A V sol).mem_outNeighbors_iff.mp hw)
  exact heven v hadj.1 w hadj.2.1 hadj.2.2.2.2.2

/-- Completeness of `(D-MaxMGP-even)`: every reduced even-children $\mathcal{A}$-mediated graph
$G$ with $V(G) \subseteq V$ arises from a feasible solution of `(D-MaxMGP-even)`. -/
theorem exists_dMaxMGPEven_of_reducedEvenMediatedGraph {d : ℕ}
    {A V : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hAV : A ⊆ V) (hG : IsReducedEvenMediatedGraph A G) (hGV : G.vertices ⊆ V) :
    ∃ sol : DiscreteMGPSol d,
      IsDMaxMGPEvenFeasible A V sol ∧ discreteSolToGraph A V sol = G := by
  rcases isReducedEvenMediatedGraph_iff.mp hG with ⟨hred, heven⟩
  rcases exists_dMaxMGP_of_reducedMediatedGraph hAV hred hGV with ⟨sol, hfeas, hEq⟩
  rcases isDMaxMGPFeasible_iff.mp hfeas with ⟨hx, hy, hc1, _, hc3, hc4, hc5, _⟩
  have hloop := no_self_loop_aux hy hc3 hc4 hc5
  have hc2 := (dMinMGP_c2_iff_aggregated hx hy).mpr hc1
  have hc1' := dMinMGP_c1_of_c5 hx hy hc5
  refine ⟨sol, isDMaxMGPEvenFeasible_iff.mpr ⟨hfeas, fun v hv w hw hy1 => ?_⟩, hEq⟩
  have hvV : v ∈ V := (mem_sdiff.mp hv).1
  have hxv : sol.x v = 1 := by
    have := hc1' v hv w hw; rcases hx v hvV with h0 | h1 <;> omega
  have hxw : sol.x w = 1 := by
    have := hc2 v hvV w hw; rcases hx w hw with h0 | h1 <;> omega
  have hne : v ≠ w := by
    intro heq; subst heq; have := hloop v hv; omega
  have hadj : G.digraph.Adj v w := by
    rw [← hEq, discreteSolToGraph_adj_iff]
    exact ⟨hv, hw, hxv, hxw, hne, hy1⟩
  have hvG : v ∈ G.vertices \ A := mem_sdiff.mpr ⟨(G.adj_mem v w hadj).1, (mem_sdiff.mp hv).2⟩
  exact heven v hvG w (G.mem_outNeighbors_iff.mpr hadj)

/-- Exactness of `(D-MaxMGP-even)` on $V = \mathrm{conv}(\mathcal{A}) \cap \mathbb{Z}^d$:
an optimal solution exists, and every optimal solution computes the unique maximal even-children
$\mathcal{A}$-mediated set $\overline{\mathcal{A}}$. -/
theorem dMaxMGPEven_exact {d : ℕ} {A V : Finset (Fin d → ℝ)}
    (hAZ : (A : Set (Fin d → ℝ)) ⊆ intLattice d)
    (hV : (V : Set (Fin d → ℝ)) = convexHull ℝ (A : Set (Fin d → ℝ)) ∩ intLattice d) :
    (∃ sol : DiscreteMGPSol d, IsDMaxMGPEvenOptimal A V sol) ∧
    (∀ sol : DiscreteMGPSol d, IsDMaxMGPEvenOptimal A V sol →
      IsMaxEvenMediatedGraph A (discreteSolToGraph A V sol) ∧
      IsMaxEvenMediatedSet A (V.filter (fun v => sol.x v = 1))) := by
  have hAV : A ⊆ V := by
    intro a ha
    have : a ∈ (V : Set (Fin d → ℝ)) := hV.symm ▸ ⟨subset_convexHull ℝ _ ha, hAZ ha⟩
    exact Finset.mem_coe.mp this
  have hVZ : (V : Set (Fin d → ℝ)) ⊆ intLattice d := by
    rw [hV]; exact Set.inter_subset_right
  have hsub_V : ∀ G : GeoDigraph d, IsEvenMediatedGraph A G → G.vertices ⊆ V := by
    intro G hG v hv
    have hmed := (isEvenMediatedGraph_iff.mp hG).1
    have : v ∈ (V : Set (Fin d → ℝ)) :=
      hV.symm ▸ ⟨isMediatedGraph_vertices_subset_convexHull hmed hv,
        (isMediatedGraph_iff.mp hmed).1 hv⟩
    exact Finset.mem_coe.mp this
  constructor
  · obtain ⟨G, hred, hmax⟩ := exists_isMaxEvenMediatedGraph hAZ
    have hGV : G.vertices ⊆ V := hsub_V G (isMaxEvenMediatedGraph_iff.mp hmax).1
    rcases exists_dMaxMGPEven_of_reducedEvenMediatedGraph hAV hred hGV with ⟨sol, hfeas, hEq⟩
    have hobj := (dMaxMGPEven_to_reducedEvenMediatedGraph hAV hVZ hfeas).2
    refine ⟨sol, isDMaxMGPEvenOptimal_iff.mpr ⟨hfeas, fun sol' hfeas' => ?_⟩⟩
    rcases dMaxMGPEven_to_reducedEvenMediatedGraph hAV hVZ hfeas' with ⟨hred', hobj'⟩
    have hGeven' : IsEvenMediatedGraph A (discreteSolToGraph A V sol') := by
      rcases isReducedEvenMediatedGraph_iff.mp hred' with ⟨hr, he⟩
      exact isEvenMediatedGraph_iff.mpr ⟨(isReducedMediatedGraph_iff.mp hr).1, he⟩
    have hle := (isMaxEvenMediatedGraph_iff.mp hmax).2 (discreteSolToGraph A V sol') hGeven'
    rw [hobj, hobj', hEq]
    exact hle
  · intro sol hopt
    rcases isDMaxMGPEvenOptimal_iff.mp hopt with ⟨hfeas, hmax⟩
    rcases dMaxMGPEven_to_reducedEvenMediatedGraph hAV hVZ hfeas with ⟨hred, hobj⟩
    have hGeven : IsEvenMediatedGraph A (discreteSolToGraph A V sol) := by
      rcases isReducedEvenMediatedGraph_iff.mp hred with ⟨hr, he⟩
      exact isEvenMediatedGraph_iff.mpr ⟨(isReducedMediatedGraph_iff.mp hr).1, he⟩
    have hGmax : IsMaxEvenMediatedGraph A (discreteSolToGraph A V sol) := by
      rw [isMaxEvenMediatedGraph_iff]
      refine ⟨hGeven, fun G' hG' => ?_⟩
      rcases exists_reducedEven_of_isEvenMediatedGraph hG' with ⟨G'', hVG'', _, hred''⟩
      have hG''even : IsEvenMediatedGraph A G'' := by
        rcases isReducedEvenMediatedGraph_iff.mp hred'' with ⟨hr, he⟩
        exact isEvenMediatedGraph_iff.mpr ⟨(isReducedMediatedGraph_iff.mp hr).1, he⟩
      have hG''V : G''.vertices ⊆ V := hsub_V G'' hG''even
      rcases exists_dMaxMGPEven_of_reducedEvenMediatedGraph hAV hred'' hG''V with
        ⟨sol', hfeas', hEq'⟩
      have hobj' := (dMaxMGPEven_to_reducedEvenMediatedGraph hAV hVZ hfeas').2
      have hle := hmax sol' hfeas'
      rw [hobj, hobj', hEq', hVG''] at hle
      exact hle
    exact ⟨hGmax, by
      simpa [discreteSolToGraph_vertices] using
        (isMaxEvenMediatedGraph_iff_isMaxEvenMediatedSet hGeven).mp hGmax⟩

private theorem mem_convexHull_of_barycentric {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)} {lam : Fin (d + 1) → ℝ} {β : Fin d → ℕ}
    (hlam_pos : ∀ j, 0 < lam j) (hlam_sum : ∑ j : Fin (d + 1), lam j = 1)
    (hlam_eq : ∑ j : Fin (d + 1), lam j • natToReal (α j) = natToReal β) :
    natToReal β ∈ convexHull ℝ
      ((Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j)) :
        Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  have hmem := (convex_convexHull ℝ
      ((Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j)) :
        Finset (Fin d → ℝ)) : Set (Fin d → ℝ))).centerMass_mem
    (t := Finset.univ) (w := lam) (z := fun j => natToReal (α j))
    (fun j _ => le_of_lt (hlam_pos j))
    (by rw [hlam_sum]; exact zero_lt_one)
    (fun j _ => subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
  rw [Finset.centerMass_eq_of_sum_1 _ _ hlam_sum, hlam_eq] at hmem
  exact hmem

/-- Repaired Corollary 3 (`th:sossonc`), ILP form for a single nonnegative circuit polynomial:
using an optimal solution `sol` of `(D-MaxMGP-even)` on $V = \mathrm{conv}(\mathcal{A}) \cap
\mathbb{Z}^d$, the circuit polynomial $f$ is a sum of squares if and only if either
$x_\beta = 1$ or ($\beta \in (2\mathbb{N})^d$ and $c > 0$). -/
theorem corollary3_single_circuit_iff_dMaxMGPEven {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)} {c_α lam : Fin (d + 1) → ℝ} {β : Fin d → ℕ} {c : ℝ}
    {V : Finset (Fin d → ℝ)} {sol : DiscreteMGPSol d}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hα_even : ∀ j, IsEvenExp (α j))
    (hc_pos : ∀ j, 0 < c_α j) (hlam_pos : ∀ j, 0 < lam j)
    (hlam_sum : ∑ j : Fin (d + 1), lam j = 1)
    (hlam_eq : ∑ j : Fin (d + 1), lam j • natToReal (α j) = natToReal β)
    (hc_ne : c ≠ 0)
    (hnonneg : if IsEvenExp β then -circuitNumber c_α lam ≤ c else |c| ≤ circuitNumber c_α lam)
    (hV : (V : Set (Fin d → ℝ)) =
      convexHull ℝ ((Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j)) :
        Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ∩ intLattice d)
    (hopt : IsDMaxMGPEvenOptimal
      (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) V sol) :
    IsSumSq (circuitPoly α c_α β c) ↔ (sol.x (natToReal β) = 1 ∨ (IsEvenExp β ∧ 0 < c)) := by
  let A : Finset (Fin d → ℝ) := Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))
  have hAZ : (A : Set (Fin d → ℝ)) ⊆ intLattice d := by
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, _, rfl⟩
    exact natToReal_mem_intLattice (α j)
  have hVmax : IsMaxEvenMediatedSet A (V.filter (fun v => sol.x v = 1)) :=
    ((dMaxMGPEven_exact hAZ hV).2 sol hopt).2
  have hβV : natToReal β ∈ V := by
    have : natToReal β ∈ (V : Set (Fin d → ℝ)) :=
      hV.symm ▸ ⟨mem_convexHull_of_barycentric hlam_pos hlam_sum hlam_eq,
        natToReal_mem_intLattice β⟩
    exact Finset.mem_coe.mp this
  rw [single_circuit_isSumSq_iff haff hα_even hc_pos hlam_pos hlam_sum hlam_eq hc_ne hnonneg hVmax]
  simp [hβV]

/-- Repaired Corollary 3 (`th:sossonc`), ILP form for multi-circuit SONC polynomials:
if `sol` is an optimal solution of `(D-MaxMGP-even)` on $V = \mathrm{conv}(\mathcal{A}) \cap
\mathbb{Z}^d$ and every $\beta \in \mathcal{B}$ satisfies $x_\beta = 1$ or
($\beta \in (2\mathbb{N})^d$ and $c_\beta > 0$), then the SONC polynomial is a sum of squares. -/
theorem corollary3_sonc_of_dMaxMGPEven {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)}
    (B : Finset (Fin d → ℕ))
    (c_α lam : (Fin d → ℕ) → Fin (d + 1) → ℝ)
    (c : (Fin d → ℕ) → ℝ)
    {V : Finset (Fin d → ℝ)} {sol : DiscreteMGPSol d}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hα_even : ∀ j, IsEvenExp (α j))
    (hc_pos : ∀ b ∈ B, ∀ j, 0 < c_α b j)
    (hlam_pos : ∀ b ∈ B, ∀ j, 0 < lam b j)
    (hlam_sum : ∀ b ∈ B, ∑ j : Fin (d + 1), lam b j = 1)
    (hlam_eq : ∀ b ∈ B, ∑ j : Fin (d + 1), lam b j • natToReal (α j) = natToReal b)
    (hnonneg : ∀ b ∈ B,
      if IsEvenExp b then -circuitNumber (c_α b) (lam b) ≤ c b
      else |c b| ≤ circuitNumber (c_α b) (lam b))
    (hV : (V : Set (Fin d → ℝ)) =
      convexHull ℝ ((Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j)) :
        Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ∩ intLattice d)
    (hopt : IsDMaxMGPEvenOptimal
      (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) V sol)
    (hcond : ∀ b ∈ B, sol.x (natToReal b) = 1 ∨ (IsEvenExp b ∧ 0 < c b)) :
    IsSumSq (∑ b ∈ B, circuitPoly α (c_α b) b (c b)) := by
  let A : Finset (Fin d → ℝ) := Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))
  have hAZ : (A : Set (Fin d → ℝ)) ⊆ intLattice d := by
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, _, rfl⟩
    exact natToReal_mem_intLattice (α j)
  have hVmax : IsMaxEvenMediatedSet A (V.filter (fun v => sol.x v = 1)) :=
    ((dMaxMGPEven_exact hAZ hV).2 sol hopt).2
  refine sonc_isSumSq_of_mem_maxEvenMediatedSet B c_α lam c haff hα_even hc_pos hlam_pos
    hlam_sum hlam_eq hnonneg hVmax (fun b hb => ?_)
  rcases hcond b hb with hx1 | hev
  · left
    have hbV : natToReal b ∈ V := by
      have : natToReal b ∈ (V : Set (Fin d → ℝ)) :=
        hV.symm ▸ ⟨mem_convexHull_of_barycentric (hlam_pos b hb) (hlam_sum b hb) (hlam_eq b hb),
          natToReal_mem_intLattice b⟩
      exact Finset.mem_coe.mp this
    exact mem_filter.mpr ⟨hbV, hx1⟩
  · exact Or.inr hev

end Papers.arxiv_2502_03288
