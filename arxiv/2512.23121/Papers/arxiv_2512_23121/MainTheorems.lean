module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2512_23121.DST
public import Papers.arxiv_2512_23121.DTSP
public import Papers.arxiv_2512_23121.MWIS
public import Papers.arxiv_2512_23121.Prelims
public import Papers.arxiv_2512_23121.TSP
public import Papers.arxiv_2512_23121.TropicalCircuits

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_23121.MatchingCompat
import Papers.arxiv_2512_23121.RazSpieker

/-!
# Main Tropical Circuit Lower Bounds (Theorems 1.1–1.4 of `arXiv:2512.23121`)

This module combines the unconditional Raz–Spieker lower bound (`lem_raz_spieker`) with the
graph-theoretic lower bounds for Directed TSP (`lem_main_dtsp`), Undirected TSP (`lem_tc_tsp`),
and Directed Spanning Tree (`lem_tc_dst`) to establish Theorems 1.2, 1.3, and 1.4 of Kluk and
Nederlof (`arXiv:2512.23121`) for both `(min, +)` and `(max, +)` tropical circuits, together with
the `(min, +)` companion to Theorem 1.1 (`thm_main_is`) and explicit non-degenerate circuit
witnesses.

## Main results

* `Papers.arxiv_2512_23121.thm_main_is_min`: `(min, +)` variant of Theorem 1.1 (`thm:main_is`).
* `Papers.arxiv_2512_23121.thm_main_dtsp`, `thm_main_dtsp_max`: Theorem 1.2 (`thm:main_dtsp`).
* `Papers.arxiv_2512_23121.thm_main_tsp`, `thm_main_tsp_max`: Theorem 1.3 (`thm:main_tsp`).
* `Papers.arxiv_2512_23121.thm_main_dst`, `thm_main_dst_max`: Theorem 1.4 (`thm:main_dst`).
* `Papers.arxiv_2512_23121.mwis_circuit_witness`, `dtsp_circuit_witness`,
  `tsp_circuit_witness`, `dst_circuit_witness`: unconditional non-degenerate circuit witnesses.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat SimpleGraph

/-! ### Graph Transport Helpers -/

/-- Transport a `Digraph` along a vertex equivalence `e : V ≃ W`. -/
private def mapDigraph {V W : Type*} (e : V ≃ W) (G : Digraph V) : Digraph W where
  Adj u v := G.Adj (e.symm u) (e.symm v)

private lemma digraphPathwidth_mapDigraph {V W : Type*} [Finite V] [Finite W]
    (e : V ≃ W) (G : Digraph V) :
    digraphPathwidth (mapDigraph e G) = digraphPathwidth G := by
  let iso : digraphUnderlying G ≃g digraphUnderlying (mapDigraph e G) :=
    { toEquiv := e
      map_rel_iff' := fun {u v} => by
        simp only [digraphUnderlying_adj, mapDigraph, Equiv.symm_apply_apply,
          ne_eq, EmbeddingLike.apply_eq_iff_eq] }
  have hle : ∀ k, digraphPathwidth (mapDigraph e G) ≤ k ↔ digraphPathwidth G ≤ k := fun k => by
    rw [digraphPathwidth_le_iff, digraphHasPathwidthLe_iff, digraphPathwidth_le_iff,
      digraphHasPathwidthLe_iff, ← SimpleGraph.pathwidth_le_iff, ← SimpleGraph.pathwidth_le_iff,
      iso.pathwidth_eq]
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

private lemma conj_perm_zpow {V W : Type*} (e : V ≃ W) (π : Perm V) (z : ℤ) (u : W) :
    (((e.symm.trans π).trans e) ^ z) u = e ((π ^ z) (e.symm u)) := by
  let π' : Perm W := (e.symm.trans π).trans e
  change (π' ^ z) u = _
  have hstep : ∀ x : W, π' x = e (π (e.symm x)) := fun _ => rfl
  have hinv : ∀ x : W, π'⁻¹ x = e (π⁻¹ (e.symm x)) := fun x => by
    have : π' (e (π⁻¹ (e.symm x))) = x := by simp [hstep]
    exact Equiv.Perm.inv_eq_iff_eq.mpr this.symm
  induction z with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_one_add, zpow_one_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      hstep, e.symm_apply_apply]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hinv, e.symm_apply_apply]

/-- Pull back a `(max, +)` tropical circuit along an input-variable map `f : α → β`. -/
private def mapCircuitVars {α β : Type*} (f : α → β) (Γ : TropicalCircuit α) :
    TropicalCircuit β where
  size := Γ.size
  size_pos := Γ.size_pos
  gate i := match Γ.gate i with
    | .constZero => .constZero
    | .input x => .input (f x)
    | .maxGate u w hu hw => .maxGate u w hu hw
    | .addGate u w hu hw => .addGate u w hu hw
  output := Γ.output

private lemma mapCircuitVars_eval {α β : Type*} (f : α → β) (Γ : TropicalCircuit α)
    (v : β → ℝ) : (mapCircuitVars f Γ).eval v = Γ.eval (v ∘ f) := by
  rw [TropicalCircuit.eval_eq_evalNode_output, TropicalCircuit.eval_eq_evalNode_output]
  suffices h : ∀ (t : ℕ) (j : Fin Γ.size), j.val = t →
      (mapCircuitVars f Γ).evalNode v j = Γ.evalNode (v ∘ f) j from h Γ.output.val Γ.output rfl
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro j hj
    match hg : Γ.gate j with
    | .constZero =>
      have hg' : (mapCircuitVars f Γ).gate j = .constZero := by simp [mapCircuitVars, hg]
      rw [(mapCircuitVars f Γ).evalNode_constZero _ hg', Γ.evalNode_constZero _ hg]
    | .input x =>
      have hg' : (mapCircuitVars f Γ).gate j = .input (f x) := by simp [mapCircuitVars, hg]
      rw [(mapCircuitVars f Γ).evalNode_input _ hg', Γ.evalNode_input _ hg]; rfl
    | .maxGate u w hu hw =>
      have hg' : (mapCircuitVars f Γ).gate j = .maxGate u w hu hw := by simp [mapCircuitVars, hg]
      rw [(mapCircuitVars f Γ).evalNode_maxGate _ hg', Γ.evalNode_maxGate _ hg,
        ih u.val (by omega) u rfl, ih w.val (by omega) w rfl]
    | .addGate u w hu hw =>
      have hg' : (mapCircuitVars f Γ).gate j = .addGate u w hu hw := by simp [mapCircuitVars, hg]
      rw [(mapCircuitVars f Γ).evalNode_addGate _ hg', Γ.evalNode_addGate _ hg,
        ih u.val (by omega) u rfl, ih w.val (by omega) w rfl]

private lemma dtspPoly_mapDigraph_nonempty {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {G : Digraph V} (hne : (dtspPoly G).Nonempty) :
    (dtspPoly (mapDigraph e G)).Nonempty := by
  obtain ⟨m, hm⟩ := hne
  obtain ⟨π, hπ, _⟩ := mem_dtspPoly.mp hm
  let π' : Perm W := (e.symm.trans π).trans e
  have hπ' : IsDirHamCycle (mapDigraph e G) π' := by
    refine ⟨fun u v => ?_, fun u => ?_⟩
    · obtain ⟨z, hz⟩ := hπ.1 (e.symm u) (e.symm v)
      exact ⟨z, by rw [conj_perm_zpow e π z u, hz, e.apply_symm_apply]⟩
    · simp only [mapDigraph, π', Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hπ.2 (e.symm u)
  exact ⟨finsetMonomial (permEdgeSet π'), mem_dtspPoly.mpr ⟨π', hπ', rfl⟩⟩

private lemma mapCircuitVars_dtsp {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {G : Digraph V} (hne : (dtspPoly G).Nonempty)
    (Γ : TropicalCircuit (W × W))
    (hcalc : Γ.Calculates (dtspPoly (mapDigraph e G)) (dtspPoly_mapDigraph_nonempty e hne)) :
    (mapCircuitVars (fun p : W × W => (e.symm p.1, e.symm p.2)) Γ).Calculates (dtspPoly G) hne := by
  classical
  rw [TropicalCircuit.calculates_iff] at hcalc ⊢
  intro v
  rw [mapCircuitVars_eval, hcalc]
  let f : W × W → V × V := fun p => (e.symm p.1, e.symm p.2)
  apply le_antisymm
  · rw [TropicalPoly.evalMax_le_iff]
    intro m hm
    obtain ⟨π', hπ', rfl⟩ := mem_dtspPoly.mp hm
    let π : Perm V := (e.trans π').trans e.symm
    have hπ : IsDirHamCycle G π := by
      refine ⟨fun u x => ?_, fun u => ?_⟩
      · obtain ⟨z, hz⟩ := hπ'.1 (e u) (e x)
        refine ⟨z, ?_⟩
        have h := conj_perm_zpow e.symm π' z u
        simpa [π, hz] using h
      · simpa [mapDigraph, π] using hπ'.2 (e u)
    have hval : evalMonomial (finsetMonomial (permEdgeSet π')) (v ∘ f) =
        evalMonomial (finsetMonomial (permEdgeSet π)) v := by
      rw [evalMonomial_finsetMonomial, evalMonomial_finsetMonomial]
      refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨a, b⟩ hab
        rw [mem_permEdgeSet] at hab ⊢
        simp [f, π, hab]
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
      · intro ⟨a, b⟩ hab
        rw [mem_permEdgeSet] at hab
        refine ⟨(e a, e b), ?_, by simp [f]⟩
        rw [mem_permEdgeSet]; simpa [π] using congrArg e hab
    rw [hval]
    exact TropicalPoly.le_evalMax_of_mem _ (mem_dtspPoly.mpr ⟨π, hπ, rfl⟩)
  · rw [TropicalPoly.evalMax_le_iff]
    intro m hm
    obtain ⟨π, hπ, rfl⟩ := mem_dtspPoly.mp hm
    let π' : Perm W := (e.symm.trans π).trans e
    have hπ' : IsDirHamCycle (mapDigraph e G) π' := by
      refine ⟨fun u x => ?_, fun u => ?_⟩
      · obtain ⟨z, hz⟩ := hπ.1 (e.symm u) (e.symm x)
        exact ⟨z, by rw [conj_perm_zpow e π z u, hz, e.apply_symm_apply]⟩
      · simp only [mapDigraph, π', Equiv.trans_apply, Equiv.symm_apply_apply]
        exact hπ.2 (e.symm u)
    have hval : evalMonomial (finsetMonomial (permEdgeSet π)) v =
        evalMonomial (finsetMonomial (permEdgeSet π')) (v ∘ f) := by
      rw [evalMonomial_finsetMonomial, evalMonomial_finsetMonomial]
      symm
      refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨a, b⟩ hab
        rw [mem_permEdgeSet] at hab ⊢
        have h := congrArg e.symm hab
        simpa [f, π'] using h
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
      · intro ⟨a, b⟩ hab
        rw [mem_permEdgeSet] at hab
        refine ⟨(e a, e b), ?_, by simp [f]⟩
        rw [mem_permEdgeSet]; simp [π', hab]
    rw [hval]
    exact TropicalPoly.le_evalMax_of_mem _ (mem_dtspPoly.mpr ⟨π', hπ', rfl⟩)

private lemma tspPoly_mapGraph_nonempty {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {G : SimpleGraph V} (hne : (tspPoly G).Nonempty) :
    (tspPoly (SimpleGraph.map e.toEmbedding G)).Nonempty := by
  obtain ⟨m, hm⟩ := hne
  obtain ⟨π, hπ, _⟩ := mem_tspPoly.mp hm
  rw [isUndirHamCycle_iff] at hπ
  let π' : Perm W := (e.symm.trans π).trans e
  have hπ' : IsUndirHamCycle (SimpleGraph.map e.toEmbedding G) π' := by
    rw [isUndirHamCycle_iff]
    refine ⟨fun u v => ?_, fun u => ?_⟩
    · obtain ⟨z, hz⟩ := hπ.1 (e.symm u) (e.symm v)
      exact ⟨z, by rw [conj_perm_zpow e π z u, hz, e.apply_symm_apply]⟩
    · simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
      exact ⟨e.symm u, π (e.symm u), hπ.2 (e.symm u), e.apply_symm_apply u, rfl⟩
  exact ⟨finsetMonomial (undirPermEdgeSet π'), mem_tspPoly.mpr ⟨π', hπ', rfl⟩⟩

private lemma mapCircuitVars_tsp {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {G : SimpleGraph V} (hne : (tspPoly G).Nonempty)
    (Γ : TropicalCircuit (Sym2 W))
    (hcalc : Γ.Calculates (tspPoly (SimpleGraph.map e.toEmbedding G))
      (tspPoly_mapGraph_nonempty e hne)) :
    (mapCircuitVars (Sym2.map e.symm) Γ).Calculates (tspPoly G) hne := by
  classical
  rw [TropicalCircuit.calculates_iff] at hcalc ⊢
  intro v
  rw [mapCircuitVars_eval, hcalc]
  have hmap_inj : Function.Injective (Sym2.map e.symm) := Sym2.map.injective e.symm.injective
  apply le_antisymm
  · rw [TropicalPoly.evalMax_le_iff]
    intro m hm
    obtain ⟨π', hπ', rfl⟩ := mem_tspPoly.mp hm
    rw [isUndirHamCycle_iff] at hπ'
    let π : Perm V := (e.trans π').trans e.symm
    have hπ : IsUndirHamCycle G π := by
      rw [isUndirHamCycle_iff]
      refine ⟨fun u x => ?_, fun u => ?_⟩
      · obtain ⟨z, hz⟩ := hπ'.1 (e u) (e x)
        refine ⟨z, ?_⟩
        have h := conj_perm_zpow e.symm π' z u
        simpa [π, hz] using h
      · have hadj := hπ'.2 (e u)
        simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply] at hadj
        obtain ⟨a, b, hab, ha, hb⟩ := hadj
        have hau : a = u := e.injective ha
        subst hau
        rw [show π a = b by simp [π, ← hb]]
        exact hab
    have hval : evalMonomial (finsetMonomial (undirPermEdgeSet π')) (v ∘ Sym2.map e.symm) =
        evalMonomial (finsetMonomial (undirPermEdgeSet π)) v := by
      rw [evalMonomial_finsetMonomial, evalMonomial_finsetMonomial]
      refine Finset.sum_bij (fun x _ => Sym2.map e.symm x) ?_ (fun _ _ _ _ h => hmap_inj h)
        ?_ (fun _ _ => rfl)
      · intro x hx
        rw [mem_undirPermEdgeSet] at hx ⊢
        obtain ⟨w, rfl⟩ := hx
        exact ⟨e.symm w, by simp [π]⟩
      · intro x hx
        rw [mem_undirPermEdgeSet] at hx
        obtain ⟨a, rfl⟩ := hx
        refine ⟨s(e a, π' (e a)), ?_, by simp [π]⟩
        rw [mem_undirPermEdgeSet]
        exact ⟨e a, rfl⟩
    rw [hval]
    exact TropicalPoly.le_evalMax_of_mem _ (mem_tspPoly.mpr ⟨π, hπ, rfl⟩)
  · rw [TropicalPoly.evalMax_le_iff]
    intro m hm
    obtain ⟨π, hπ, rfl⟩ := mem_tspPoly.mp hm
    rw [isUndirHamCycle_iff] at hπ
    let π' : Perm W := (e.symm.trans π).trans e
    have hπ' : IsUndirHamCycle (SimpleGraph.map e.toEmbedding G) π' := by
      rw [isUndirHamCycle_iff]
      refine ⟨fun u x => ?_, fun u => ?_⟩
      · obtain ⟨z, hz⟩ := hπ.1 (e.symm u) (e.symm x)
        exact ⟨z, by rw [conj_perm_zpow e π z u, hz, e.apply_symm_apply]⟩
      · simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        exact ⟨e.symm u, π (e.symm u), hπ.2 (e.symm u), e.apply_symm_apply u, rfl⟩
    have hval : evalMonomial (finsetMonomial (undirPermEdgeSet π)) v =
        evalMonomial (finsetMonomial (undirPermEdgeSet π')) (v ∘ Sym2.map e.symm) := by
      rw [evalMonomial_finsetMonomial, evalMonomial_finsetMonomial]
      symm
      refine Finset.sum_bij (fun x _ => Sym2.map e.symm x) ?_ (fun _ _ _ _ h => hmap_inj h)
        ?_ (fun _ _ => rfl)
      · intro x hx
        rw [mem_undirPermEdgeSet] at hx ⊢
        obtain ⟨w, rfl⟩ := hx
        exact ⟨e.symm w, by simp [π']⟩
      · intro x hx
        rw [mem_undirPermEdgeSet] at hx
        obtain ⟨a, rfl⟩ := hx
        refine ⟨s(e a, π' (e a)), ?_, by simp [π']⟩
        rw [mem_undirPermEdgeSet]
        exact ⟨e a, rfl⟩
    rw [hval]
    exact TropicalPoly.le_evalMax_of_mem _ (mem_tspPoly.mpr ⟨π', hπ', rfl⟩)

private lemma dstPoly_mapDigraph_nonempty {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {G : Digraph V} (hne : (dstPoly G).Nonempty) :
    (dstPoly (mapDigraph e G)).Nonempty := by
  obtain ⟨m, hm⟩ := hne
  obtain ⟨r, p, hp, _⟩ := mem_dstPoly.mp hm
  let p' : W → W := fun w => e (p (e.symm w))
  have hp' : IsOutArborescenceParent (mapDigraph e G) (e r) p' := by
    refine ⟨by simp [p', hp.1], fun w hw => ?_, fun w => ?_⟩
    · simp only [mapDigraph, p', Equiv.symm_apply_apply]
      exact hp.2 (e.symm w) (fun h => hw (by rw [← h, e.apply_symm_apply]))
    · obtain ⟨t, ht⟩ := hp.3 (e.symm w)
      refine ⟨t, ?_⟩
      have hit : ∀ k : ℕ, p'^[k] w = e (p^[k] (e.symm w)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply', ih,
          Function.iterate_succ_apply']; simp [p']
      rw [hit t, ht]
  exact ⟨finsetMonomial (outTreeEdgeSet (e r) p'), mem_dstPoly.mpr ⟨e r, p', hp', rfl⟩⟩

private lemma mapCircuitVars_dst {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {G : Digraph V} (hne : (dstPoly G).Nonempty)
    (Γ : TropicalCircuit (W × W))
    (hcalc : Γ.Calculates (dstPoly (mapDigraph e G)) (dstPoly_mapDigraph_nonempty e hne)) :
    (mapCircuitVars (fun p : W × W => (e.symm p.1, e.symm p.2)) Γ).Calculates (dstPoly G) hne := by
  classical
  rw [TropicalCircuit.calculates_iff] at hcalc ⊢
  intro v
  rw [mapCircuitVars_eval, hcalc]
  let f : W × W → V × V := fun p => (e.symm p.1, e.symm p.2)
  apply le_antisymm
  · rw [TropicalPoly.evalMax_le_iff]
    intro m hm
    obtain ⟨r', p', hp', rfl⟩ := mem_dstPoly.mp hm
    let p : V → V := fun x => e.symm (p' (e x))
    have hp : IsOutArborescenceParent G (e.symm r') p := by
      refine ⟨by simp [p, hp'.1], fun x hx => ?_, fun x => ?_⟩
      · have hne' : e x ≠ r' := fun h => hx (by rw [← h, e.symm_apply_apply])
        simpa [mapDigraph, p] using hp'.2 (e x) hne'
      · obtain ⟨t, ht⟩ := hp'.3 (e x)
        refine ⟨t, ?_⟩
        have hit : ∀ k : ℕ, p^[k] x = e.symm (p'^[k] (e x)) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp [p]
        rw [hit t, ht]
    have hval : evalMonomial (finsetMonomial (outTreeEdgeSet r' p')) (v ∘ f) =
        evalMonomial (finsetMonomial (outTreeEdgeSet (e.symm r') p)) v := by
      rw [evalMonomial_finsetMonomial, evalMonomial_finsetMonomial]
      refine Finset.sum_bij (fun q _ => f q) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨a, b⟩ hab
        rw [mem_outTreeEdgeSet] at hab ⊢
        refine ⟨fun h => hab.1 ?_, by simp [f, p, hab.2]⟩
        dsimp only [f] at h
        rw [← e.apply_symm_apply b, h, e.apply_symm_apply]
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
      · intro ⟨a, b⟩ hab
        rw [mem_outTreeEdgeSet] at hab
        refine ⟨(e a, e b), ?_, by simp [f]⟩
        rw [mem_outTreeEdgeSet]
        refine ⟨fun h => hab.1 (by rw [← h, e.symm_apply_apply]), ?_⟩
        simpa [p] using congrArg e hab.2
    rw [hval]
    exact TropicalPoly.le_evalMax_of_mem _ (mem_dstPoly.mpr ⟨e.symm r', p, hp, rfl⟩)
  · rw [TropicalPoly.evalMax_le_iff]
    intro m hm
    obtain ⟨r, p, hp, rfl⟩ := mem_dstPoly.mp hm
    let p' : W → W := fun w => e (p (e.symm w))
    have hp' : IsOutArborescenceParent (mapDigraph e G) (e r) p' := by
      refine ⟨by simp [p', hp.1], fun w hw => ?_, fun w => ?_⟩
      · simp only [mapDigraph, p', Equiv.symm_apply_apply]
        exact hp.2 (e.symm w) (fun h => hw (by rw [← h, e.apply_symm_apply]))
      · obtain ⟨t, ht⟩ := hp.3 (e.symm w)
        refine ⟨t, ?_⟩
        have hit : ∀ k : ℕ, p'^[k] w = e (p^[k] (e.symm w)) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp [p']
        rw [hit t, ht]
    have hval : evalMonomial (finsetMonomial (outTreeEdgeSet r p)) v =
        evalMonomial (finsetMonomial (outTreeEdgeSet (e r) p')) (v ∘ f) := by
      rw [evalMonomial_finsetMonomial, evalMonomial_finsetMonomial]
      symm
      refine Finset.sum_bij (fun q _ => f q) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨a, b⟩ hab
        rw [mem_outTreeEdgeSet] at hab ⊢
        refine ⟨fun h => hab.1 (by dsimp only [f] at h; rw [← h, e.apply_symm_apply]), ?_⟩
        have h := congrArg e.symm hab.2
        simpa [f, p'] using h
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
      · intro ⟨a, b⟩ hab
        rw [mem_outTreeEdgeSet] at hab
        refine ⟨(e a, e b), ?_, by simp [f]⟩
        rw [mem_outTreeEdgeSet]
        exact ⟨fun h => hab.1 (e.injective h), by simp [p', hab.2]⟩
    rw [hval]
    exact TropicalPoly.le_evalMax_of_mem _ (mem_dstPoly.mpr ⟨e r, p', hp', rfl⟩)

/-! ### Shared Asymptotic Absorption Helper -/

/-- Absorbing a polynomial-logarithmic factor `2 * (k')^p * log k'` into the Raz–Spieker lower
bound `C_{k'} ≥ 2^{c₁ k' log log k'}` with `k' = k / d`. -/
private lemma raz_spieker_div_poly_log (d p : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, 2 * d ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      2 ≤ k / d ∧
      (2 : ℝ) ^ (c * (k : ℝ) * Real.log (Real.log (k : ℝ))) *
          (2 * ((k / d : ℕ) : ℝ) ^ p * Real.log ((k / d : ℕ) : ℝ)) ≤
        (matchingCoverNumberNat (k / d) : ℝ) := by
  obtain ⟨c₁, hc₁, k₁, hRS⟩ := lem_raz_spieker
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set c : ℝ := c₁ / (8 * (d : ℝ))
  have hc : 0 < c := by positivity
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set thresh : ℕ :=
    max (max k₁ (2 * d + 16))
      (⌈Real.exp (Real.exp ((2 * ((p + 2 : ℕ) : ℝ)) / (c₁ * Real.log (2 : ℝ)) + 2))⌉₊ + 2)
  refine ⟨c, hc, d * thresh, ?_, fun k hk => ?_⟩
  · have ht : 2 ≤ thresh := by omega
    nlinarith
  · set k' : ℕ := k / d
    have hk'_ge : thresh ≤ k' := Nat.le_div_iff_mul_le hd |>.mpr (by linarith)
    have hk'_k1 : k₁ ≤ k' := (le_max_left _ _).trans ((le_max_left _ _).trans hk'_ge)
    have hk'_2d : 2 * d + 16 ≤ k' := (le_max_right _ _).trans ((le_max_left _ _).trans hk'_ge)
    have hk'2 : 2 ≤ k' := by omega
    have hk'_le_k : k' ≤ k := Nat.div_le_self k d
    refine ⟨hk'2, ?_⟩
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Bound `k ≤ 2 * d * k'` and `k ≤ k'^2`
    have hk_le_2dk' : (k : ℝ) ≤ 2 * (d : ℝ) * (k' : ℝ) := by
      have h1 : k < d * (k' + 1) := by
        have := Nat.lt_div_mul_add (a := k) hd
        dsimp only [k'] at this ⊢; linarith
      have h2 : k ≤ 2 * d * k' := by nlinarith
      exact_mod_cast h2
    have hk_le_sq : (k : ℝ) ≤ (k' : ℝ) ^ 2 := by
      have h2d : 2 * (d : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 2 * d ≤ k' by omega)
      nlinarith
    have hlogk'_ge2 : (2 : ℝ) ≤ Real.log (k' : ℝ) := by
      have he2 : Real.exp 2 ≤ (k' : ℝ) := by
        have he1 : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
        have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have h16 : (16 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 16 ≤ k' by omega)
        rw [h1]
        have : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 := by gcongr
        norm_num at this; linarith
      have := Real.log_le_log (Real.exp_pos 2) he2
      rwa [Real.log_exp] at this
    have hlogk'_pos : 0 < Real.log (k' : ℝ) := by linarith
    have hlogk_le_sq : Real.log (k : ℝ) ≤ (Real.log (k' : ℝ)) ^ 2 := by
      have h1 : Real.log (k : ℝ) ≤ Real.log ((k' : ℝ) ^ 2) := Real.log_le_log hk_pos hk_le_sq
      rw [Real.log_pow] at h1; push_cast at h1; nlinarith
    have hlogk_pos : 0 < Real.log (k : ℝ) := by
      have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
      exact Real.log_pos hk_gt1
    have hloglog_le : Real.log (Real.log (k : ℝ)) ≤ 2 * Real.log (Real.log (k' : ℝ)) := by
      have h1 : Real.log (Real.log (k : ℝ)) ≤ Real.log ((Real.log (k' : ℝ)) ^ 2) :=
        Real.log_le_log hlogk_pos hlogk_le_sq
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hloglogk'_ge : (2 * ((p + 2 : ℕ) : ℝ)) / (c₁ * Real.log (2 : ℝ)) + 2 ≤
        Real.log (Real.log (k' : ℝ)) := by
      have h1 : Real.exp (Real.exp ((2 * ((p + 2 : ℕ) : ℝ)) / (c₁ * Real.log (2 : ℝ)) + 2)) ≤
          (k' : ℝ) := by
        have ha : Real.exp (Real.exp ((2 * ((p + 2 : ℕ) : ℝ)) / (c₁ * Real.log (2 : ℝ)) + 2)) ≤
            (⌈Real.exp (Real.exp ((2 * ((p + 2 : ℕ) : ℝ)) / (c₁ * Real.log (2 : ℝ)) + 2))⌉₊ : ℝ) :=
          Nat.le_ceil _
        have hb : ⌈Real.exp (Real.exp ((2 * ((p + 2 : ℕ) : ℝ)) / (c₁ * Real.log (2 : ℝ)) + 2))⌉₊ ≤
            k' := by
          have := (le_max_right (max k₁ (2 * d + 16)) _).trans hk'_ge; omega
        have hbR : (⌈Real.exp (Real.exp ((2 * ((p + 2 : ℕ) : ℝ)) / (c₁ * Real.log (2 : ℝ)) + 2))⌉₊
            : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hb
        exact ha.trans hbR
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    have hloglogk'_pos : 0 < Real.log (Real.log (k' : ℝ)) := by
      have : (0 : ℝ) < (2 * ((p + 2 : ℕ) : ℝ)) / (c₁ * Real.log (2 : ℝ)) + 2 := by positivity
      linarith
    -- First half of exponent: `c * k * log log k ≤ (c₁ / 2) * k' * log log k'`
    have hexp1 : c * (k : ℝ) * Real.log (Real.log (k : ℝ)) ≤
        (c₁ / 2) * (k' : ℝ) * Real.log (Real.log (k' : ℝ)) := by
      have h1 : c * (k : ℝ) ≤ (c₁ / 4) * (k' : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hk_le_2dk' hc.le
        have hsimp : c * (2 * (d : ℝ) * (k' : ℝ)) = (c₁ / 4) * (k' : ℝ) := by
          dsimp only [c]; field_simp [hd_pos.ne']; ring
        linarith
      have hll_nn : 0 ≤ Real.log (Real.log (k : ℝ)) := by
        have hk_ge_e : Real.exp 1 ≤ Real.log (k : ℝ) := by
          have h1' : (k' : ℝ) ≤ (k : ℝ) := by
            have : k' ≤ k := Nat.div_le_self k d; exact_mod_cast this
          have h2' : Real.log (k' : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hk'_pos h1'
          have h3' : Real.exp 1 ≤ Real.log (k' : ℝ) := by
            have := Real.exp_le_exp.mpr (show (1 : ℝ) ≤ Real.log (Real.log (k' : ℝ)) by
              have : (0 : ℝ) ≤ (2 * ((p + 2 : ℕ) : ℝ)) / (c₁ * Real.log (2 : ℝ)) := by positivity
              linarith)
            rwa [Real.exp_log hlogk'_pos] at this
          exact h3'.trans h2'
        have := Real.log_le_log (Real.exp_pos 1) hk_ge_e
        rw [Real.log_exp] at this; linarith
      calc c * (k : ℝ) * Real.log (Real.log (k : ℝ))
          ≤ ((c₁ / 4) * (k' : ℝ)) * (2 * Real.log (Real.log (k' : ℝ))) :=
            mul_le_mul h1 hloglog_le hll_nn (by positivity)
        _ = (c₁ / 2) * (k' : ℝ) * Real.log (Real.log (k' : ℝ)) := by ring
    -- Second half of exponent: `2 * k'^p * log k' ≤ 2 ^ ((c₁ / 2) * k' * log log k')`
    have hpoly_le : 2 * (k' : ℝ) ^ p * Real.log (k' : ℝ) ≤
        (2 : ℝ) ^ ((c₁ / 2) * (k' : ℝ) * Real.log (Real.log (k' : ℝ))) := by
      have hlog_poly : Real.log (2 * (k' : ℝ) ^ p * Real.log (k' : ℝ)) ≤
          ((p + 2 : ℕ) : ℝ) * (k' : ℝ) := by
        rw [Real.log_mul (by positivity) hlogk'_pos.ne',
          Real.log_mul (by norm_num) (pow_pos hk'_pos p).ne', Real.log_pow]
        have hlog2 : Real.log (2 : ℝ) ≤ Real.log (k' : ℝ) := by linarith [Real.log_two_lt_d9]
        have hloglog_le_log : Real.log (Real.log (k' : ℝ)) ≤ Real.log (k' : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hlogk'_pos]
        have hlog_le_k' : Real.log (k' : ℝ) ≤ (k' : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hk'_pos]
        push_cast
        nlinarith
      have hcoef : ((p + 2 : ℕ) : ℝ) ≤
          (c₁ / 2) * Real.log (2 : ℝ) * Real.log (Real.log (k' : ℝ)) := by
        have h1 : (2 * ((p + 2 : ℕ) : ℝ)) / (c₁ * Real.log (2 : ℝ)) ≤
            Real.log (Real.log (k' : ℝ)) := by linarith
        have h2 := (div_le_iff₀ (mul_pos hc₁ hlog2_pos)).mp h1
        linarith
      have hlog_rhs : ((p + 2 : ℕ) : ℝ) * (k' : ℝ) ≤
          Real.log ((2 : ℝ) ^ ((c₁ / 2) * (k' : ℝ) * Real.log (Real.log (k' : ℝ)))) := by
        rw [Real.log_rpow (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_right hcoef hk'_pos.le
        linarith
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp (hlog_poly.trans hlog_rhs)
    calc (2 : ℝ) ^ (c * (k : ℝ) * Real.log (Real.log (k : ℝ))) *
            (2 * (k' : ℝ) ^ p * Real.log (k' : ℝ))
        ≤ (2 : ℝ) ^ ((c₁ / 2) * (k' : ℝ) * Real.log (Real.log (k' : ℝ))) *
            (2 : ℝ) ^ ((c₁ / 2) * (k' : ℝ) * Real.log (Real.log (k' : ℝ))) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1) hpoly_le
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (c₁ * (k' : ℝ) * Real.log (Real.log (k' : ℝ))) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (matchingCoverNumberNat k' : ℝ) := hRS k' hk'_k1

/-! ### Small-`k` Complete 2-Vertex Digraph & Simple Graph Helpers -/

/-- The 2-vertex complete loopless digraph on `Fin 2`. -/
def completeDigraph2 : Digraph (Fin 2) where
  Adj u v := u ≠ v

private lemma completeDigraph2_pathwidth_le (k : ℕ) (hk : 1 ≤ k) :
    digraphPathwidth completeDigraph2 ≤ k := by
  classical
  rw [digraphPathwidth_le_iff, digraphHasPathwidthLe_iff]
  refine ⟨1, fun _ => Set.univ, ⟨le_rfl, by ext v; simp, fun _ _ _ => ⟨0, trivial, trivial⟩,
    fun _ _ _ _ _ _ _ => trivial⟩, fun _ => ⟨Set.toFinite _, ?_⟩⟩
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

lemma dtspPoly_completeDigraph2_nonempty :
    (dtspPoly completeDigraph2).Nonempty := by
  let π : Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨finsetMonomial (permEdgeSet π), mem_dtspPoly.mpr ⟨π, ?_, rfl⟩⟩
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · fin_cases u <;> fin_cases v
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [π]⟩
    · exact ⟨1, by simp [π]⟩
    · exact ⟨0, by simp⟩
  · fin_cases u <;> simp [completeDigraph2, π]

lemma tspPoly_completeGraph2_nonempty :
    (tspPoly (completeGraph (Fin 2))).Nonempty := by
  let π : Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨finsetMonomial (undirPermEdgeSet π), mem_tspPoly.mpr ⟨π, ?_, rfl⟩⟩
  rw [isUndirHamCycle_iff]
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · fin_cases u <;> fin_cases v
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [π]⟩
    · exact ⟨1, by simp [π]⟩
    · exact ⟨0, by simp⟩
  · fin_cases u <;> simp [π]

lemma dstPoly_completeDigraph2_nonempty :
    (dstPoly completeDigraph2).Nonempty := by
  refine ⟨finsetMonomial (outTreeEdgeSet (0 : Fin 2) (fun _ => 0)),
    mem_dstPoly.mpr ⟨0, fun _ => 0, ?_, rfl⟩⟩
  refine ⟨rfl, fun u hu => by fin_cases u <;> simp_all [completeDigraph2],
    fun u => ⟨1, by simp⟩⟩

/-! ### Theorems 1.1–1.4 (`thm:main_is`, `thm:main_dtsp`, `thm:main_tsp`, `thm:main_dst`) -/

/-- `(min, +)` companion to Theorem 1.1 (`thm:main_is`, `intro.tex:34–36`). -/
theorem thm_main_is_min {k : ℕ} (hk : 1 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      n ≤ 8 * k ^ 3 ∧ G.pathwidth ≤ k ∧
      ∀ Γ : MinTropicalCircuit (Fin n),
        Γ.Calculates (isPoly G) (isPoly_nonempty G) → 2 ^ k ≤ 6 * Γ.size := by
  obtain ⟨n, G, hn, hpw, hlb⟩ := thm_main_is hk
  exact ⟨n, G, hn, hpw, fun Γ hcalc =>
    hlb Γ.toMax (MinTropicalCircuit.calculates_iff_toMax_calculates.mp hcalc)⟩

/-- **Theorem 1.2 (`thm:main_dtsp`, `intro.tex:49–51`) for `(max, +)` tropical circuits**:
for every `k ≥ 1`, there exists an `N`-vertex digraph `G` with `N ≤ 4 k^2`, `pw(G) ≤ k`, and
nonempty `dtspPoly G`, such that every `(max, +)` tropical circuit calculating `DTSP_G` uses at
least `2^{c k log log k}` gates (for `k ≥ k₀`). -/
theorem thm_main_dtsp_max :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ (N : ℕ) (G : Digraph (Fin N)) (hne : (dtspPoly G).Nonempty),
        N ≤ 4 * k ^ 2 ∧ digraphPathwidth G ≤ k ∧
        ∀ Γ : TropicalCircuit (Fin N × Fin N),
          Γ.Calculates (dtspPoly G) hne →
          k₀ ≤ k → (2 : ℝ) ^ (c * (k : ℝ) * Real.log (Real.log (k : ℝ))) ≤ (Γ.size : ℝ) := by
  obtain ⟨c, hc, k₀, hk₀_ge, hRS⟩ := raz_spieker_div_poly_log 3 1 (by norm_num)
  refine ⟨c, hc, k₀, fun k hk => ?_⟩
  by_cases hkl : k₀ ≤ k
  · set k' : ℕ := k / 3
    set n : ℕ := 3 * k' + 1
    have hk'2 : 2 ≤ k' := (hRS k hkl).1
    let e : DTSPVertex n k' ≃ Fin (Fintype.card (DTSPVertex n k')) := Fintype.equivFin _
    let G : Digraph (Fin (Fintype.card (DTSPVertex n k'))) := mapDigraph e (dtspGraph n k')
    have hne0 : (dtspPoly (dtspGraph n k')).Nonempty := dtspPoly_nonempty (by omega) (by omega)
    refine ⟨Fintype.card (DTSPVertex n k'), G, dtspPoly_mapDigraph_nonempty e hne0, ?_, ?_, ?_⟩
    · have hcard : Fintype.card (DTSPVertex n k') = n * k' := by
        simp only [Fintype.card_prod, Fintype.card_fin]
      rw [hcard]
      have h1 : 3 * k' ≤ k := Nat.mul_div_le k 3
      have h2 : k' ≤ k := Nat.div_le_self k 3
      calc n * k' ≤ (k + 1) * k := Nat.mul_le_mul (by omega) h2
        _ ≤ (2 * k) * k := Nat.mul_le_mul_right k (by omega)
        _ = 2 * k ^ 2 := by ring
        _ ≤ 4 * k ^ 2 := by omega
    · rw [digraphPathwidth_mapDigraph]
      exact (dtspGraph_pathwidth_le n k').trans (Nat.mul_div_le k 3)
    · intro Γ hcalc _
      have hcalc' := mapCircuitVars_dtsp e hne0 Γ hcalc
      have hlb := lem_main_dtsp hk'2 (by omega : 3 * k' < n) _ hcalc'
      have hC := (hRS k hkl).2
      have hfac_pos : 0 < 2 * (k' : ℝ) * Real.log (k' : ℝ) := by
        have : (1 : ℝ) < (k' : ℝ) := by exact_mod_cast (show 1 < k' by omega)
        have := Real.log_pos this
        positivity
      have hΓ_eq : (mapCircuitVars (fun p : Fin _ × Fin _ => (e.symm p.1, e.symm p.2)) Γ).size =
          Γ.size := rfl
      rw [hΓ_eq] at hlb
      simp only [pow_one] at hC
      exact le_of_mul_le_mul_right (hC.trans hlb) hfac_pos
  · refine ⟨2, completeDigraph2, dtspPoly_completeDigraph2_nonempty, by nlinarith,
      completeDigraph2_pathwidth_le k hk, fun _ _ hge => (hkl hge).elim⟩

/-- **Theorem 1.2 (`thm:main_dtsp`, `intro.tex:49–51`) for `(min, +)` tropical circuits**. -/
theorem thm_main_dtsp :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ (N : ℕ) (G : Digraph (Fin N)) (hne : (dtspPoly G).Nonempty),
        N ≤ 4 * k ^ 2 ∧ digraphPathwidth G ≤ k ∧
        ∀ Γ : MinTropicalCircuit (Fin N × Fin N),
          Γ.Calculates (dtspPoly G) hne →
          k₀ ≤ k → (2 : ℝ) ^ (c * (k : ℝ) * Real.log (Real.log (k : ℝ))) ≤ (Γ.size : ℝ) := by
  obtain ⟨c, hc, k₀, h⟩ := thm_main_dtsp_max
  refine ⟨c, hc, k₀, fun k hk => ?_⟩
  obtain ⟨N, G, hne, hN, hpw, hlb⟩ := h k hk
  exact ⟨N, G, hne, hN, hpw, fun Γ hcalc =>
    hlb Γ.toMax (MinTropicalCircuit.calculates_iff_toMax_calculates.mp hcalc)⟩

/-- **Theorem 1.3 (`thm:main_tsp`, `intro.tex:53–55`) for `(max, +)` tropical circuits**:
for every `k ≥ 1`, there exists an `N`-vertex undirected simple graph `G` with `N ≤ 4 k^2`,
`pw(G) ≤ k`, and nonempty `tspPoly G`, such that every `(max, +)` tropical circuit calculating
`TSP_G` uses at least `2^{c k log log k}` gates (for `k ≥ k₀`). -/
theorem thm_main_tsp_max :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (hne : (tspPoly G).Nonempty),
        N ≤ 4 * k ^ 2 ∧ G.pathwidth ≤ k ∧
        ∀ Γ : TropicalCircuit (Sym2 (Fin N)),
          Γ.Calculates (tspPoly G) hne →
          k₀ ≤ k → (2 : ℝ) ^ (c * (k : ℝ) * Real.log (Real.log (k : ℝ))) ≤ (Γ.size : ℝ) := by
  obtain ⟨c, hc, k₀, hk₀_ge, hRS⟩ := raz_spieker_div_poly_log 3 1 (by norm_num)
  refine ⟨c, hc, k₀, fun k hk => ?_⟩
  by_cases hkl : k₀ ≤ k
  · set k' : ℕ := k / 3
    set n : ℕ := 3 * k' + 1
    have hk'2 : 2 ≤ k' := (hRS k hkl).1
    let e : TSPVertex n k' ≃ Fin (Fintype.card (TSPVertex n k')) := Fintype.equivFin _
    let G : SimpleGraph (Fin (Fintype.card (TSPVertex n k'))) :=
      SimpleGraph.map e.toEmbedding (tspGraph n k')
    let iso : tspGraph n k' ≃g G :=
      { toEquiv := e
        map_rel_iff' := fun {u v} => by
          simp only [G, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨a, b, hab, ha, hb⟩; rw [← e.injective ha, ← e.injective hb]; exact hab
          · intro h; exact ⟨u, v, h, rfl, rfl⟩ }
    have hne0 : (tspPoly (tspGraph n k')).Nonempty := tspPoly_nonempty (by omega) (by omega)
    refine ⟨Fintype.card (TSPVertex n k'), G, tspPoly_mapGraph_nonempty e hne0, ?_, ?_, ?_⟩
    · have hcard : Fintype.card (TSPVertex n k') = n * k' * 3 := by
        simp only [Fintype.card_prod, Fintype.card_fin]; ring
      rw [hcard]
      have h1 : 3 * k' ≤ k := Nat.mul_div_le k 3
      calc n * k' * 3 = n * (3 * k') := by ring
        _ ≤ (k + 1) * k := Nat.mul_le_mul (by omega) h1
        _ ≤ (2 * k) * k := Nat.mul_le_mul_right k (by omega)
        _ = 2 * k ^ 2 := by ring
        _ ≤ 4 * k ^ 2 := by omega
    · rw [← iso.pathwidth_eq]
      exact (tspGraph_pathwidth_le n k').trans (Nat.mul_div_le k 3)
    · intro Γ hcalc _
      have hcalc' := mapCircuitVars_tsp e hne0 Γ hcalc
      have hlb := lem_tc_tsp hk'2 (by omega : 3 * k' < n) _ hcalc'
      have hC := (hRS k hkl).2
      have hfac_pos : 0 < 2 * (k' : ℝ) * Real.log (k' : ℝ) := by
        have : (1 : ℝ) < (k' : ℝ) := by exact_mod_cast (show 1 < k' by omega)
        have := Real.log_pos this
        positivity
      have hΓ_eq : (mapCircuitVars (Sym2.map e.symm) Γ).size = Γ.size := rfl
      rw [hΓ_eq] at hlb
      simp only [pow_one] at hC
      exact le_of_mul_le_mul_right (hC.trans hlb) hfac_pos
  · refine ⟨2, completeGraph (Fin 2), tspPoly_completeGraph2_nonempty, by nlinarith, ?_,
      fun _ _ hge => (hkl hge).elim⟩
    rw [SimpleGraph.pathwidth_completeGraph_fin]; omega

/-- **Theorem 1.3 (`thm:main_tsp`, `intro.tex:53–55`) for `(min, +)` tropical circuits**. -/
theorem thm_main_tsp :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (hne : (tspPoly G).Nonempty),
        N ≤ 4 * k ^ 2 ∧ G.pathwidth ≤ k ∧
        ∀ Γ : MinTropicalCircuit (Sym2 (Fin N)),
          Γ.Calculates (tspPoly G) hne →
          k₀ ≤ k → (2 : ℝ) ^ (c * (k : ℝ) * Real.log (Real.log (k : ℝ))) ≤ (Γ.size : ℝ) := by
  obtain ⟨c, hc, k₀, h⟩ := thm_main_tsp_max
  refine ⟨c, hc, k₀, fun k hk => ?_⟩
  obtain ⟨N, G, hne, hN, hpw, hlb⟩ := h k hk
  exact ⟨N, G, hne, hN, hpw, fun Γ hcalc =>
    hlb Γ.toMax (MinTropicalCircuit.calculates_iff_toMax_calculates.mp hcalc)⟩

/-- **Theorem 1.4 (`thm:main_dst`, `intro.tex:59–61`) for `(max, +)` tropical circuits**:
for every `k ≥ 1`, there exists an `N`-vertex digraph `G` with `N ≤ 34 k^4`, `pw(G) ≤ k`, and
nonempty `dstPoly G`, such that every `(max, +)` tropical circuit calculating `DST_G` uses at least
`2^{c k log log k}` gates (for `k ≥ k₀`). -/
theorem thm_main_dst_max :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ (N : ℕ) (G : Digraph (Fin N)) (hne : (dstPoly G).Nonempty),
        N ≤ 34 * k ^ 4 ∧ digraphPathwidth G ≤ k ∧
        ∀ Γ : TropicalCircuit (Fin N × Fin N),
          Γ.Calculates (dstPoly G) hne →
          k₀ ≤ k → (2 : ℝ) ^ (c * (k : ℝ) * Real.log (Real.log (k : ℝ))) ≤ (Γ.size : ℝ) := by
  obtain ⟨c, hc, k₀, hk₀_ge, hRS⟩ := raz_spieker_div_poly_log 4 2 (by norm_num)
  refine ⟨c, hc, k₀, fun k hk => ?_⟩
  by_cases hkl : k₀ ≤ k
  · set k' : ℕ := k / 4
    have hk'2 : 2 ≤ k' := (hRS k hkl).1
    set n : ℕ := ⌈12 * (k' : ℝ) ^ 2 * Real.log (k' : ℝ) + 4⌉₊
    have hn_gt : 12 * (k' : ℝ) ^ 2 * Real.log (k' : ℝ) + 3 < (n : ℝ) := by
      have hceil : 12 * (k' : ℝ) ^ 2 * Real.log (k' : ℝ) + 4 ≤ (n : ℝ) := Nat.le_ceil _
      linarith
    have hn_le : n ≤ 12 * k' ^ 3 + 5 := by
      have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_le : Real.log (k' : ℝ) ≤ (k' : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hk'_pos]
      have h1 : 12 * (k' : ℝ) ^ 2 * Real.log (k' : ℝ) + 4 ≤ ((12 * k' ^ 3 + 4 : ℕ) : ℝ) := by
        push_cast; nlinarith
      have h2 : n ≤ 12 * k' ^ 3 + 4 := Nat.ceil_le.mpr h1
      omega
    let e : DSTVertex n k' ≃ Fin (Fintype.card (DSTVertex n k')) := Fintype.equivFin _
    let G : Digraph (Fin (Fintype.card (DSTVertex n k'))) := mapDigraph e (dstGraph n k')
    have hne0 : (dstPoly (dstGraph n k')).Nonempty :=
      dstPoly_nonempty (two_le_of_dst_cond hk'2 hn_gt) (by omega)
    refine ⟨Fintype.card (DSTVertex n k'), G, dstPoly_mapDigraph_nonempty e hne0, ?_, ?_, ?_⟩
    · have hcard : Fintype.card (DSTVertex n k') = n * (2 * k') := by
        simp only [Fintype.card_prod, Fintype.card_fin]
      rw [hcard]
      have hk'_le : k' ≤ k := Nat.div_le_self k 4
      have hpow4 : k' ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hk'_le 4
      have hk4_ge1 : k' ≤ k ^ 4 := by
        have hk3 : 1 ≤ k ^ 3 := one_le_pow₀ hk
        calc k' ≤ k := hk'_le
          _ = k * 1 := (mul_one k).symm
          _ ≤ k * k ^ 3 := Nat.mul_le_mul_left k hk3
          _ = k ^ 4 := by ring
      calc n * (2 * k') ≤ (12 * k' ^ 3 + 5) * (2 * k') := Nat.mul_le_mul_right _ hn_le
        _ = 24 * k' ^ 4 + 10 * k' := by ring
        _ ≤ 24 * k ^ 4 + 10 * k ^ 4 := by omega
        _ = 34 * k ^ 4 := by ring
    · rw [digraphPathwidth_mapDigraph]
      exact (dstGraph_pathwidth_le n k').trans (Nat.mul_div_le k 4)
    · intro Γ hcalc _
      have hcalc' := mapCircuitVars_dst e hne0 Γ hcalc
      have hlb := lem_tc_dst hk'2 hn_gt _ hcalc'
      have hC := (hRS k hkl).2
      have hfac_pos : 0 < 2 * (k' : ℝ) ^ 2 * Real.log (k' : ℝ) := by
        have : (1 : ℝ) < (k' : ℝ) := by exact_mod_cast (show 1 < k' by omega)
        have := Real.log_pos this
        positivity
      have hΓ_eq : (mapCircuitVars (fun p : Fin _ × Fin _ => (e.symm p.1, e.symm p.2)) Γ).size =
          Γ.size := rfl
      rw [hΓ_eq] at hlb
      exact le_of_mul_le_mul_right (hC.trans hlb) hfac_pos
  · refine ⟨2, completeDigraph2, dstPoly_completeDigraph2_nonempty, ?_,
      completeDigraph2_pathwidth_le k hk, fun _ _ hge => (hkl hge).elim⟩
    have : 1 ≤ k ^ 4 := one_le_pow₀ hk
    omega

/-- **Theorem 1.4 (`thm:main_dst`, `intro.tex:59–61`) for `(min, +)` tropical circuits**. -/
theorem thm_main_dst :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ (N : ℕ) (G : Digraph (Fin N)) (hne : (dstPoly G).Nonempty),
        N ≤ 34 * k ^ 4 ∧ digraphPathwidth G ≤ k ∧
        ∀ Γ : MinTropicalCircuit (Fin N × Fin N),
          Γ.Calculates (dstPoly G) hne →
          k₀ ≤ k → (2 : ℝ) ^ (c * (k : ℝ) * Real.log (Real.log (k : ℝ))) ≤ (Γ.size : ℝ) := by
  obtain ⟨c, hc, k₀, h⟩ := thm_main_dst_max
  refine ⟨c, hc, k₀, fun k hk => ?_⟩
  obtain ⟨N, G, hne, hN, hpw, hlb⟩ := h k hk
  exact ⟨N, G, hne, hN, hpw, fun Γ hcalc =>
    hlb Γ.toMax (MinTropicalCircuit.calculates_iff_toMax_calculates.mp hcalc)⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness: an explicit 5-gate `(max, +)` tropical circuit calculating
`isPoly (completeGraph (Fin 2))` (`max(0, x_0, x_1)`). -/
theorem mwis_circuit_witness :
    ∃ Γ : TropicalCircuit (Fin 2),
      Γ.size = 5 ∧ Γ.Calculates (isPoly (completeGraph (Fin 2)))
        (isPoly_nonempty (completeGraph (Fin 2))) := by
  let Γ : TropicalCircuit (Fin 2) :=
    { size := 5
      size_pos := by norm_num
      gate := fun i => match i with
        | ⟨0, _⟩ => .constZero
        | ⟨1, _⟩ => .input 0
        | ⟨2, _⟩ => .input 1
        | ⟨3, _⟩ => .maxGate ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
        | ⟨4, _⟩ => .maxGate ⟨3, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
      output := ⟨4, by omega⟩ }
  refine ⟨Γ, rfl, ?_⟩
  rw [TropicalCircuit.calculates_iff]
  intro v
  have h0 : Γ.evalNode v ⟨0, by dsimp [Γ]; omega⟩ = 0 := Γ.evalNode_constZero _ rfl
  have h1 : Γ.evalNode v ⟨1, by dsimp [Γ]; omega⟩ = v 0 := Γ.evalNode_input _ rfl
  have h2 : Γ.evalNode v ⟨2, by dsimp [Γ]; omega⟩ = v 1 := Γ.evalNode_input _ rfl
  have h3 : Γ.evalNode v ⟨3, by dsimp [Γ]; omega⟩ = max 0 (v 0) := by
    rw [Γ.evalNode_maxGate _ rfl, h0, h1]
  have h4 : Γ.eval v = max (max 0 (v 0)) (v 1) := by
    rw [Γ.eval_eq_evalNode_output]
    change Γ.evalNode v ⟨4, by dsimp [Γ]; omega⟩ = _
    rw [Γ.evalNode_maxGate _ rfl, h3, h2]
  rw [h4]
  apply le_antisymm
  · apply max_le
    · apply max_le
      · have hmem : finsetMonomial (∅ : Finset (Fin 2)) ∈ isPoly (completeGraph (Fin 2)) :=
          finsetMonomial_mem_isPoly.mpr (by simp)
        simpa [evalMonomial_finsetMonomial] using TropicalPoly.le_evalMax_of_mem (v := v) _ hmem
      · have hmem : finsetMonomial ({0} : Finset (Fin 2)) ∈ isPoly (completeGraph (Fin 2)) :=
          finsetMonomial_mem_isPoly.mpr (by simp)
        simpa [evalMonomial_finsetMonomial] using TropicalPoly.le_evalMax_of_mem (v := v) _ hmem
    · have hmem : finsetMonomial ({1} : Finset (Fin 2)) ∈ isPoly (completeGraph (Fin 2)) :=
        finsetMonomial_mem_isPoly.mpr (by simp)
      simpa [evalMonomial_finsetMonomial] using TropicalPoly.le_evalMax_of_mem (v := v) _ hmem
  · rw [TropicalPoly.evalMax_le_iff]
    intro m hm
    obtain ⟨I, hI, rfl⟩ := mem_isPoly.mp hm
    rw [evalMonomial_finsetMonomial]
    by_cases h0m : (0 : Fin 2) ∈ I <;> by_cases h1m : (1 : Fin 2) ∈ I
    · exfalso; exact hI h0m h1m (by decide) (by decide)
    · have hIeq : I = {0} := by
        ext x; fin_cases x <;> simp [h0m, h1m]
      rw [hIeq]; simp
    · have hIeq : I = {1} := by
        ext x; fin_cases x <;> simp [h0m, h1m]
      rw [hIeq]; simp
    · have hIeq : I = ∅ := by
        ext x; fin_cases x <;> simp [h0m, h1m]
      rw [hIeq]; simp

/-- Non-degenerate witness: an explicit 3-gate `(min, +)` tropical circuit calculating
`dtspPoly completeDigraph2` (`x_{(0,1)} + x_{(1,0)}`). -/
theorem dtsp_circuit_witness :
    ∃ Γ : MinTropicalCircuit (Fin 2 × Fin 2),
      Γ.size = 3 ∧ Γ.Calculates (dtspPoly completeDigraph2) dtspPoly_completeDigraph2_nonempty := by
  let Γ : MinTropicalCircuit (Fin 2 × Fin 2) :=
    ⟨{ size := 3
       size_pos := by norm_num
       gate := fun i => match i with
         | ⟨0, _⟩ => .input (0, 1)
         | ⟨1, _⟩ => .input (1, 0)
         | ⟨2, _⟩ => .addGate ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
       output := ⟨2, by omega⟩ }⟩
  refine ⟨Γ, rfl, ?_⟩
  rw [MinTropicalCircuit.calculates_iff_toMax_calculates, TropicalCircuit.calculates_iff]
  intro v
  have h0 : Γ.toMax.evalNode v ⟨0, by dsimp [Γ]; omega⟩ = v (0, 1) := Γ.toMax.evalNode_input _ rfl
  have h1 : Γ.toMax.evalNode v ⟨1, by dsimp [Γ]; omega⟩ = v (1, 0) := Γ.toMax.evalNode_input _ rfl
  have h2 : Γ.toMax.eval v = v (0, 1) + v (1, 0) := by
    rw [Γ.toMax.eval_eq_evalNode_output]
    change Γ.toMax.evalNode v ⟨2, by dsimp [Γ]; omega⟩ = _
    rw [Γ.toMax.evalNode_addGate _ rfl, h0, h1]
  rw [h2]
  have hswap : permEdgeSet (Equiv.swap (0 : Fin 2) 1) = {(0, 1), (1, 0)} := by
    ext ⟨a, b⟩; rw [mem_permEdgeSet]; fin_cases a <;> fin_cases b <;> decide
  apply le_antisymm
  · have hmem : finsetMonomial (permEdgeSet (Equiv.swap (0 : Fin 2) 1)) ∈
        dtspPoly completeDigraph2 := by
      refine mem_dtspPoly.mpr ⟨Equiv.swap 0 1, ⟨fun u w => ?_, fun u => ?_⟩, rfl⟩
      · fin_cases u <;> fin_cases w
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
      · fin_cases u <;> simp [completeDigraph2]
    have hle := TropicalPoly.le_evalMax_of_mem dtspPoly_completeDigraph2_nonempty (v := v) hmem
    rw [evalMonomial_finsetMonomial, hswap, Finset.sum_pair (by decide)] at hle
    exact hle
  · rw [TropicalPoly.evalMax_le_iff]
    intro m hm
    obtain ⟨π, hπ, rfl⟩ := mem_dtspPoly.mp hm
    have hπ_eq : π = Equiv.swap 0 1 := by
      have h0ne : π 0 ≠ 0 := (hπ.2 0).symm
      have h1ne : π 1 ≠ 1 := (hπ.2 1).symm
      ext x; fin_cases x
      · change (π 0).val = (Equiv.swap (0 : Fin 2) 1 0).val
        have hlt := (π 0).isLt
        have hne : (π 0).val ≠ 0 := fun h => h0ne (Fin.ext h)
        simp only [Equiv.swap_apply_left]; dsimp; omega
      · change (π 1).val = (Equiv.swap (0 : Fin 2) 1 1).val
        have hlt := (π 1).isLt
        have hne : (π 1).val ≠ 1 := fun h => h1ne (Fin.ext h)
        simp only [Equiv.swap_apply_right]; dsimp; omega
    rw [hπ_eq, evalMonomial_finsetMonomial, hswap, Finset.sum_pair (by decide)]

/-- Non-degenerate witness: an explicit 3-gate `(min, +)` tropical circuit calculating
`dstPoly completeDigraph2` (`min(x_{(0,1)}, x_{(1,0)})`). -/
theorem dst_circuit_witness :
    ∃ Γ : MinTropicalCircuit (Fin 2 × Fin 2),
      Γ.size = 3 ∧ Γ.Calculates (dstPoly completeDigraph2) dstPoly_completeDigraph2_nonempty := by
  let Γ : MinTropicalCircuit (Fin 2 × Fin 2) :=
    ⟨{ size := 3
       size_pos := by norm_num
       gate := fun i => match i with
         | ⟨0, _⟩ => .input (0, 1)
         | ⟨1, _⟩ => .input (1, 0)
         | ⟨2, _⟩ => .maxGate ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
       output := ⟨2, by omega⟩ }⟩
  refine ⟨Γ, rfl, ?_⟩
  rw [MinTropicalCircuit.calculates_iff_toMax_calculates, TropicalCircuit.calculates_iff]
  intro v
  have h0 : Γ.toMax.evalNode v ⟨0, by dsimp [Γ]; omega⟩ = v (0, 1) := Γ.toMax.evalNode_input _ rfl
  have h1 : Γ.toMax.evalNode v ⟨1, by dsimp [Γ]; omega⟩ = v (1, 0) := Γ.toMax.evalNode_input _ rfl
  have h2 : Γ.toMax.eval v = max (v (0, 1)) (v (1, 0)) := by
    rw [Γ.toMax.eval_eq_evalNode_output]
    change Γ.toMax.evalNode v ⟨2, by dsimp [Γ]; omega⟩ = _
    rw [Γ.toMax.evalNode_maxGate _ rfl, h0, h1]
  rw [h2]
  apply le_antisymm
  · apply max_le
    · have hmem : finsetMonomial (outTreeEdgeSet (0 : Fin 2) (fun _ => 0)) ∈
          dstPoly completeDigraph2 :=
        mem_dstPoly.mpr ⟨0, fun _ => 0, ⟨rfl,
          fun u hu => by fin_cases u <;> simp_all [completeDigraph2],
          fun u => ⟨1, by simp⟩⟩, rfl⟩
      have he : outTreeEdgeSet (0 : Fin 2) (fun _ => 0) = {(0, 1)} := by
        ext ⟨a, b⟩; rw [mem_outTreeEdgeSet]; fin_cases a <;> fin_cases b <;> decide
      simpa [evalMonomial_finsetMonomial, he] using TropicalPoly.le_evalMax_of_mem (v := v) _ hmem
    · have hmem : finsetMonomial (outTreeEdgeSet (1 : Fin 2) (fun _ => 1)) ∈
          dstPoly completeDigraph2 :=
        mem_dstPoly.mpr ⟨1, fun _ => 1, ⟨rfl,
          fun u hu => by fin_cases u <;> simp_all [completeDigraph2],
          fun u => ⟨1, by simp⟩⟩, rfl⟩
      have he : outTreeEdgeSet (1 : Fin 2) (fun _ => 1) = {(1, 0)} := by
        ext ⟨a, b⟩; rw [mem_outTreeEdgeSet]; fin_cases a <;> fin_cases b <;> decide
      simpa [evalMonomial_finsetMonomial, he] using TropicalPoly.le_evalMax_of_mem (v := v) _ hmem
  · rw [TropicalPoly.evalMax_le_iff]
    intro m hm
    obtain ⟨r, p, hp, rfl⟩ := mem_dstPoly.mp hm
    rw [evalMonomial_finsetMonomial]
    fin_cases r
    · change ∑ x ∈ outTreeEdgeSet 0 p, v x ≤ max (v (0, 1)) (v (1, 0))
      have hp1 : p 1 = 0 := by
        have h := hp.adj 1 (by decide)
        dsimp [completeDigraph2] at h
        have := (p 1).isLt; ext; dsimp; omega
      have he : outTreeEdgeSet (0 : Fin 2) p = {(0, 1)} := by
        ext ⟨a, b⟩; rw [mem_outTreeEdgeSet]; fin_cases a <;> fin_cases b <;> simp [hp1]
      rw [he, Finset.sum_singleton]; exact le_max_left _ _
    · change ∑ x ∈ outTreeEdgeSet 1 p, v x ≤ max (v (0, 1)) (v (1, 0))
      have hp0 : p 0 = 1 := by
        have h := hp.adj 0 (by decide)
        dsimp [completeDigraph2] at h
        have := (p 0).isLt; ext; dsimp; omega
      have he : outTreeEdgeSet (1 : Fin 2) p = {(1, 0)} := by
        ext ⟨a, b⟩; rw [mem_outTreeEdgeSet]; fin_cases a <;> fin_cases b <;> simp [hp0]
      rw [he, Finset.sum_singleton]; exact le_max_right _ _

/-- Non-degenerate witness: an explicit 1-gate `(min, +)` tropical circuit calculating
`tspPoly (completeGraph (Fin 2))` (`x_{{0, 1}}`). -/
theorem tsp_circuit_witness :
    ∃ Γ : MinTropicalCircuit (Sym2 (Fin 2)),
      Γ.size = 1 ∧
      Γ.Calculates (tspPoly (completeGraph (Fin 2))) tspPoly_completeGraph2_nonempty := by
  let Γ : MinTropicalCircuit (Sym2 (Fin 2)) :=
    ⟨{ size := 1
       size_pos := by norm_num
       gate := fun _ => .input s(0, 1)
       output := ⟨0, by omega⟩ }⟩
  refine ⟨Γ, rfl, ?_⟩
  rw [MinTropicalCircuit.calculates_iff_toMax_calculates, TropicalCircuit.calculates_iff]
  intro v
  have h0 : Γ.toMax.eval v = v s(0, 1) := by
    rw [Γ.toMax.eval_eq_evalNode_output]; exact Γ.toMax.evalNode_input _ rfl
  rw [h0]
  have hswap : undirPermEdgeSet (Equiv.swap (0 : Fin 2) 1) = {s(0, 1)} := by
    ext e
    rw [mem_undirPermEdgeSet, Finset.mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩; fin_cases u <;> simp [Sym2.eq_swap]
    · rintro rfl; exact ⟨0, by simp⟩
  apply le_antisymm
  · have hmem : finsetMonomial (undirPermEdgeSet (Equiv.swap (0 : Fin 2) 1)) ∈
        tspPoly (completeGraph (Fin 2)) := by
      refine mem_tspPoly.mpr ⟨Equiv.swap 0 1, ?_, rfl⟩
      rw [isUndirHamCycle_iff]
      refine ⟨fun u w => ?_, fun u => ?_⟩
      · fin_cases u <;> fin_cases w
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
      · fin_cases u <;> simp
    simpa [evalMonomial_finsetMonomial, hswap] using TropicalPoly.le_evalMax_of_mem (v := v) _ hmem
  · rw [TropicalPoly.evalMax_le_iff]
    intro m hm
    obtain ⟨π, hπ, rfl⟩ := mem_tspPoly.mp hm
    rw [isUndirHamCycle_iff] at hπ
    have hπ_eq : π = Equiv.swap 0 1 := by
      have h0ne : π 0 ≠ 0 := (hπ.2 0).symm
      have h1ne : π 1 ≠ 1 := (hπ.2 1).symm
      ext x; fin_cases x
      · change (π 0).val = (Equiv.swap (0 : Fin 2) 1 0).val
        have hlt := (π 0).isLt
        have hne : (π 0).val ≠ 0 := fun h => h0ne (Fin.ext h)
        simp only [Equiv.swap_apply_left]; dsimp; omega
      · change (π 1).val = (Equiv.swap (0 : Fin 2) 1 1).val
        have hlt := (π 1).isLt
        have hne : (π 1).val ≠ 1 := fun h => h1ne (Fin.ext h)
        simp only [Equiv.swap_apply_right]; dsimp; omega
    rw [hπ_eq, evalMonomial_finsetMonomial, hswap, Finset.sum_singleton]

end Papers.arxiv_2512_23121
