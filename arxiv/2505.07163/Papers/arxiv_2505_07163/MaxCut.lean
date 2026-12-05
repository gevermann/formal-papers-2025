module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia G. Berloff, "Exact Spin Elimination
   for Quadratic and k-Local Ising Optimization", arXiv:2505.07163,
   https://arxiv.org/abs/2505.07163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07163.Elimination
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
import PaperLib.Combinatorics.SimpleGraph.Brooks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximum Cut on Cubic (3-Regular) Graphs via Exact Spin Elimination

This module formalizes Section 3 (`main.tex:423-461`) of Natalia G. Berloff, *Exact Spin
Elimination for Quadratic and k-Local Ising Optimization* (`arXiv:2505.07163`), reusing
`Cslib.WeightedCut.cutWeight` (`CslibFrontier.Foundations.Combinatorics.WeightedCut`) and
Brooks's theorem (`PaperLib.Combinatorics.SimpleGraph.Brooks`).

## Main definitions

* `Papers.arxiv_2505_07163.adjWeight`: real `{0, 1}` adjacency weight of a `SimpleGraph V`.
* `Papers.arxiv_2505_07163.graphIsing`: antiferromagnetic 2-local Ising Hamiltonian
  `H_G(s) = ∑_{{u,v} ∈ E(G)} s_u s_v` encoding Max-Cut on `G`.

## Main results

* `Papers.arxiv_2505_07163.graphIsing_eval_eq_card_edgeFinset_sub_two_mul_cutWeight` and
  `isGroundState_graphIsing_iff_maxCut`: exact equivalence between Max-Cut and Ising ground
  states.
* `Papers.arxiv_2505_07163.isTwoLocal_eliminateSet_graphIsing_of_isIndepSet`: eliminating any
  independent set `I` of vertices of degree `≤ 3` preserves strict `2`-locality and exact
  ground-state energy.
* `Papers.arxiv_2505_07163.neighbors_card_le_six_of_regular_three`: Strategy (ii) (`main.tex:438`)
  — surviving degrees are bounded by `3 + |N(u) ∩ I| ≤ 6`.
* `Papers.arxiv_2505_07163.neighbors_card_le_four_of_disjoint_closedNbrs`: Strategy (i)
  (`main.tex:431-432`) — when closed neighborhoods `N[v]` (`v ∈ I`) are pairwise disjoint,
  surviving degrees are bounded by `4`.
* `Papers.arxiv_2505_07163.exists_twoLocal_cubic_reduction_one_third`: via Brooks's theorem,
  every finite `3`-regular `K_4`-free graph on `N` vertices admits an exact `2`-local elimination
  removing at least `N / 3` spins (`2 N ≤ 3 M`, i.e. `N ≤ 3 M / 2` with surviving degree `≤ 6`),
  together with a non-vacuity witness on `K_{3,3}`.
* `Papers.arxiv_2505_07163.telescoping_k_local_remaining_fraction`: exact telescoping spin
  count `N ∏_{r=1}^n (r+2)/(r+3) = 3N / (n+3)` (`main.tex:433-435`).
-/

public section

namespace Papers.arxiv_2505_07163

open Cslib.BitString

/-! ### Antiferromagnetic Ising Hamiltonian for Max-Cut -/

section GraphIsing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real `{0, 1}` adjacency weight function of a simple graph `G`. -/
def adjWeight (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  if G.Adj u v then 1 else 0

/-- Antiferromagnetic 2-local Ising Hamiltonian `H_G(s) = ∑_{{u,v} ∈ E(G)} s_u s_v`
encoding Max-Cut on `G` (Section 3, `main.tex:425-442`). -/
noncomputable def graphIsing (G : SimpleGraph V) [DecidableRel G.Adj] : IsingHamiltonian V where
  coeff S := by
    classical
    exact if ∃ u v : V, G.Adj u v ∧ S = {u, v} then 1 else 0

/-- `graphIsing G` has coefficient `1` on `{u, v}` whenever `G.Adj u v`. -/
theorem graphIsing_coeff_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    (graphIsing G).coeff {u, v} = 1 := by
  classical
  unfold graphIsing
  dsimp only
  simp [show ∃ a b : V, G.Adj a b ∧ ({u, v} : Finset V) = {a, b} from ⟨u, v, huv, rfl⟩]

/-- `graphIsing G` has coefficient `0` on `S` whenever `S` is not an edge of `G`. -/
theorem graphIsing_coeff_of_not_edge (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hS : ¬∃ u v : V, G.Adj u v ∧ S = {u, v}) :
    (graphIsing G).coeff S = 0 := by
  classical
  unfold graphIsing
  dsimp only
  simp [hS]

/-- `graphIsing G` has nonzero coefficient on `S` iff `S = {u, v}` for an edge `G.Adj u v`. -/
theorem graphIsing_coeff_ne_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (graphIsing G).coeff S ≠ 0 ↔ ∃ u v : V, G.Adj u v ∧ S = {u, v} := by
  by_cases h : ∃ u v : V, G.Adj u v ∧ S = {u, v}
  · obtain ⟨u, v, huv, rfl⟩ := h
    rw [graphIsing_coeff_of_adj G huv]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
    exact ⟨u, v, huv, rfl⟩
  · rw [graphIsing_coeff_of_not_edge G h]
    simp [h]

/-- Every nonzero coupling of `graphIsing G` has cardinality `2`. -/
theorem graphIsing_card_eq_two_of_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hS : (graphIsing G).coeff S ≠ 0) :
    S.card = 2 := by
  obtain ⟨u, v, huv, rfl⟩ := (graphIsing_coeff_ne_zero_iff G S).mp hS
  exact Finset.card_pair huv.ne

/-- `graphIsing G` is strictly 2-local. -/
theorem graphIsing_isTwoLocal (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphIsing G).IsKLocal 2 := by
  rw [IsingHamiltonian.isKLocal_iff]
  intro S hS
  exact (graphIsing_card_eq_two_of_ne_zero G hS).le

/-- The Ising neighbor set of `v` in `graphIsing G` equals `G.neighborFinset v`. -/
theorem graphIsing_neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (graphIsing G).neighbors v = G.neighborFinset v := by
  ext w
  rw [IsingHamiltonian.mem_neighbors_iff, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨S, hvS, hne, hwS⟩
    obtain ⟨u, x, hux, rfl⟩ := (graphIsing_coeff_ne_zero_iff G S).mp hne
    have hw_ne : w ≠ v := (Finset.mem_erase.mp hwS).1
    have hw_in : w ∈ ({u, x} : Finset V) := (Finset.mem_erase.mp hwS).2
    rcases Finset.mem_insert.mp hvS with rfl | hvx
    · rcases Finset.mem_insert.mp hw_in with rfl | hwx
      · exact False.elim (hw_ne rfl)
      · rw [Finset.mem_singleton.mp hwx]; exact hux
    · rw [Finset.mem_singleton.mp hvx] at hw_ne ⊢
      rcases Finset.mem_insert.mp hw_in with rfl | hwx
      · exact hux.symm
      · exact False.elim (hw_ne (Finset.mem_singleton.mp hwx))
  · intro hvw
    refine ⟨{v, w}, Finset.mem_insert_self v {w}, ?_, ?_⟩
    · exact (graphIsing_coeff_ne_zero_iff G {v, w}).mpr ⟨v, w, hvw, rfl⟩
    · exact Finset.mem_erase.mpr
        ⟨hvw.ne.symm, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩

/-- Double-sum evaluation formula:
`2 * (graphIsing G).eval s = ∑ u, ∑ v, adjWeight G u v * s_u s_v`. -/
theorem two_mul_graphIsing_eval (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool) :
    2 * (graphIsing G).eval s =
      ∑ u : V, ∑ v : V, adjWeight G u v * signVal (s u) * signVal (s v) := by
  classical
  rw [IsingHamiltonian.eval_eq_sum_chi]
  -- Count ordered adjacent pairs `(u, v)` grouped by their unordered edge `{u, v}`.
  have hordered :
      ∑ u : V, ∑ v : V, adjWeight G u v * signVal (s u) * signVal (s v) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2),
        signVal (s p.1) * signVal (s p.2) := by
    rw [← Finset.sum_product', Finset.univ_product_univ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold adjWeight
    split_ifs <;> simp
  rw [hordered]
  have hmaps : ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2),
      ({p.1, p.2} : Finset V) ∈ (Finset.univ : Finset (Finset V)) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : ∃ u v : V, G.Adj u v ∧ S = {u, v}
  · obtain ⟨u, v, huv, rfl⟩ := hS
    have hcoeff : (graphIsing G).coeff {u, v} = 1 := graphIsing_coeff_of_adj G huv
    have hfib : ((Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)).filter
        (fun p => ({p.1, p.2} : Finset V) = {u, v}) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, hpair⟩
        have ha : a ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_insert_self a {b}
        have hb : b ∈ ({u, v} : Finset V) :=
          hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        rcases Finset.mem_insert.mp ha with hau | hav
        · rcases Finset.mem_insert.mp hb with hbu | hbv
          · exact False.elim (hab.ne (hau.trans hbu.symm))
          · exact Or.inl ⟨hau, Finset.mem_singleton.mp hbv⟩
        · have hav' : a = v := Finset.mem_singleton.mp hav
          rcases Finset.mem_insert.mp hb with hbu | hbv
          · exact Or.inr ⟨hav', hbu⟩
          · exact False.elim (hab.ne (hav'.trans (Finset.mem_singleton.mp hbv).symm))
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, rfl⟩
        · exact ⟨huv.symm, Finset.pair_comm _ _⟩
    have hpair_ne : (u, v) ≠ (v, u) := fun h => huv.ne (congrArg Prod.fst h)
    rw [hcoeff, one_mul, hfib, Finset.sum_pair hpair_ne, chi_eq_prod_signVal,
      Finset.prod_pair huv.ne]
    ring
  · have hcoeff : (graphIsing G).coeff S = 0 := graphIsing_coeff_of_not_edge G hS
    have hempty : ((Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)).filter
        (fun p => ({p.1, p.2} : Finset V) = S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp heq
      exact hS ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, heq.symm⟩
    rw [hcoeff, zero_mul, mul_zero, hempty, Finset.sum_empty]

omit [DecidableEq V] in
/-- Sum of `adjWeight G u v` over all ordered pairs equals `2 * G.edgeFinset.card`. -/
private theorem sum_adjWeight_eq_two_mul_edgeFinset_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ∑ v : V, adjWeight G u v = 2 * (G.edgeFinset.card : ℝ) := by
  have h1 : ∑ u : V, ∑ v : V, adjWeight G u v = ∑ u : V, (G.degree u : ℝ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold adjWeight
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun v : V => G.Adj u v) = G.neighborFinset u := by
      ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  rw [h1]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Exact Max-Cut / Ising Hamiltonian identity using `Cslib.WeightedCut.cutWeight`:
`H_G(s) = |E(G)| - 2 * cutWeight(G, {v | s v = true})` (Section 3, `main.tex:425`). -/
theorem graphIsing_eval_eq_card_edgeFinset_sub_two_mul_cutWeight (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V → Bool) :
    (graphIsing G).eval s =
      (G.edgeFinset.card : ℝ) -
        2 * Cslib.WeightedCut.cutWeight (adjWeight G)
          (Finset.univ.filter (fun v : V => s v = true)) := by
  set C : Finset V := Finset.univ.filter (fun v : V => s v = true)
  have hdiff :
      ∑ u : V, ∑ v : V, adjWeight G u v * (1 - signVal (s u) * signVal (s v)) =
      2 * (G.edgeFinset.card : ℝ) - 2 * (graphIsing G).eval s := by
    have hsplit :
        ∑ u : V, ∑ v : V, adjWeight G u v * (1 - signVal (s u) * signVal (s v)) =
        (∑ u : V, ∑ v : V, adjWeight G u v) -
          ∑ u : V, ∑ v : V, adjWeight G u v * signVal (s u) * signVal (s v) := by
      simp_rw [mul_sub, mul_one, ← mul_assoc, Finset.sum_sub_distrib]
    rw [hsplit, sum_adjWeight_eq_two_mul_edgeFinset_card, two_mul_graphIsing_eval]
  -- Split the LHS by whether `u ∈ C` and whether `v ∈ C`!
  have hcut :
      ∑ u : V, ∑ v : V, adjWeight G u v * (1 - signVal (s u) * signVal (s v)) =
      4 * Cslib.WeightedCut.cutWeight (adjWeight G) C := by
    have hsplit_u :
        ∑ u : V, ∑ v : V, adjWeight G u v * (1 - signVal (s u) * signVal (s v)) =
        (∑ u ∈ C, ∑ v : V, adjWeight G u v * (1 - signVal (s u) * signVal (s v))) +
        (∑ u ∈ Finset.univ \ C,
          ∑ v : V, adjWeight G u v * (1 - signVal (s u) * signVal (s v))) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ C)]
    have hterm_in :
        ∑ u ∈ C, ∑ v : V, adjWeight G u v * (1 - signVal (s u) * signVal (s v)) =
        2 * Cslib.WeightedCut.cutWeight (adjWeight G) C := by
      unfold Cslib.WeightedCut.cutWeight
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      have hsu : s u = true := (Finset.mem_filter.mp hu).2
      conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ C),
        Finset.sum_union Finset.disjoint_sdiff]
      have hzero : ∑ v ∈ C, adjWeight G u v * (1 - signVal (s u) * signVal (s v)) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hsv : s v = true := (Finset.mem_filter.mp hv).2
        simp [hsu, hsv]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hsv : s v = false :=
        Bool.eq_false_iff.mpr (by simpa [C] using (Finset.mem_sdiff.mp hv).2)
      simp [hsu, hsv]
      ring
    have hterm_out :
        ∑ u ∈ Finset.univ \ C, ∑ v : V, adjWeight G u v * (1 - signVal (s u) * signVal (s v)) =
        2 * Cslib.WeightedCut.cutWeight (adjWeight G) (Finset.univ \ C) := by
      unfold Cslib.WeightedCut.cutWeight
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ C), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      have hsu : s u = false :=
        Bool.eq_false_iff.mpr (by simpa [C] using (Finset.mem_sdiff.mp hu).2)
      conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ C),
        Finset.sum_union Finset.disjoint_sdiff]
      have hzero :
          ∑ v ∈ Finset.univ \ C, adjWeight G u v * (1 - signVal (s u) * signVal (s v)) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hsv : s v = false :=
          Bool.eq_false_iff.mpr (by simpa [C] using (Finset.mem_sdiff.mp hv).2)
        simp [hsu, hsv]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hsv : s v = true := (Finset.mem_filter.mp hv).2
      simp [hsu, hsv]
      ring
    have hsymm : ∀ u v : V, adjWeight G u v = adjWeight G v u := fun u v => by
      simp [adjWeight, SimpleGraph.adj_comm]
    rw [hsplit_u, hterm_in, hterm_out, Cslib.WeightedCut.cutWeight_univ_sdiff_of_symm hsymm C]
    ring
  linarith

/-- Ground states of `graphIsing G` correspond 1-to-1 with maximum cuts of `G`. -/
theorem isGroundState_graphIsing_iff_maxCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → Bool) :
    (graphIsing G).IsGroundState s ↔
      ∀ D : Finset V,
        Cslib.WeightedCut.cutWeight (adjWeight G) D ≤
          Cslib.WeightedCut.cutWeight (adjWeight G)
            (Finset.univ.filter (fun v : V => s v = true)) := by
  rw [IsingHamiltonian.isGroundState_iff]
  constructor
  · intro hs D
    let sD : V → Bool := fun v => decide (v ∈ D)
    have hfilt : Finset.univ.filter (fun v : V => sD v = true) = D := by
      ext v; simp [sD]
    have hle := hs sD
    rw [graphIsing_eval_eq_card_edgeFinset_sub_two_mul_cutWeight,
      graphIsing_eval_eq_card_edgeFinset_sub_two_mul_cutWeight, hfilt] at hle
    linarith
  · intro hmax s'
    rw [graphIsing_eval_eq_card_edgeFinset_sub_two_mul_cutWeight,
      graphIsing_eval_eq_card_edgeFinset_sub_two_mul_cutWeight]
    linarith [hmax (Finset.univ.filter (fun v : V => s' v = true))]

/-! ### Independent-set exact 2-local elimination on cubic graphs (Section 3) -/

/-- Structural invariant preserved when eliminating an independent set `J` of vertices of
degree at most `3` from `graphIsing G`:
1. Every nonzero coupling has even cardinality `0` or `2` (hence strictly `2`-local and zero-field).
2. Every remaining vertex `u ∉ J` only acquires effective neighbors inside
   `(G.neighborFinset u \ J) ∪ ⋃_{w ∈ N_G(u) ∩ J} (N_G(w) \ {u})`. -/
private theorem eliminateSet_graphIsing_invariant (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hdeg : ∀ v ∈ I, G.degree v ≤ 3) :
    ∀ J ⊆ I,
      (∀ S : Finset V, ((graphIsing G).eliminateSet J).coeff S ≠ 0 →
        S.card = 0 ∨ S.card = 2) ∧
      (∀ u : V, u ∉ J →
        ((graphIsing G).eliminateSet J).neighbors u ⊆
          (G.neighborFinset u \ J) ∪
            (G.neighborFinset u ∩ J).biUnion (fun w => (G.neighborFinset w).erase u)) := by
  classical
  intro J hJI
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [IsingHamiltonian.eliminateSet_empty] at hS
      exact Or.inr (graphIsing_card_eq_two_of_ne_zero G hS)
    · intro u _
      rw [IsingHamiltonian.eliminateSet_empty, graphIsing_neighbors]
      simp
  | insert a J haJ ih =>
    have hJsub : J ⊆ I := Finset.Subset.trans (Finset.subset_insert a J) hJI
    have haI : a ∈ I := hJI (Finset.mem_insert_self a J)
    obtain ⟨hevenJ, hnbrJ⟩ := ih hJsub
    set H := (graphIsing G).eliminateSet J
    have hH2 : H.IsKLocal 2 := by
      rw [IsingHamiltonian.isKLocal_iff]
      intro S hS
      rcases hevenJ S hS with h0 | h2 <;> omega
    -- Because `I` is an independent set, `a` has no neighbors in `J`!
    have ha_disj : G.neighborFinset a ∩ J = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨haw, hwJ⟩ := Finset.mem_inter.mp hw
      have hadj : G.Adj a w := (SimpleGraph.mem_neighborFinset G a w).mp haw
      exact hI haI (hJsub hwJ) hadj.ne hadj
    have hnbr_a_sub : H.neighbors a ⊆ G.neighborFinset a := by
      have h1 := hnbrJ a haJ
      rw [ha_disj, Finset.biUnion_empty, Finset.union_empty] at h1
      exact h1.trans Finset.sdiff_subset
    have hnbr_a_card : (H.neighbors a).card ≤ 3 :=
      (Finset.card_le_card hnbr_a_sub).trans
        ((SimpleGraph.card_neighborFinset_eq_degree G a).le.trans (hdeg a haI))
    -- Every nonzero term of `H` containing `a` has cardinality 2, so `H.localPoly a` is odd!
    have hlocal_odd : ∀ s : V → Bool, H.localPoly a (fun i => !s i) = -H.localPoly a s := by
      intro s
      rw [IsingHamiltonian.localPoly_eq_sum, IsingHamiltonian.localPoly_eq_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      by_cases hc : H.coeff S = 0
      · simp [hc]
      · have haS : a ∈ S := (Finset.mem_filter.mp hS).2
        have hcard2 : S.card = 2 := by
          rcases hevenJ S hc with h0 | h2
          · exact False.elim (Finset.notMem_empty a (Finset.card_eq_zero.mp h0 ▸ haS))
          · exact h2
        have herase1 : (S.erase a).card = 1 := by
          rw [Finset.card_erase_of_mem haS, hcard2]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase1
        rw [hw, chi_singleton, chi_singleton, signVal_not]
        ring
    -- Now prove the two invariants for `H.eliminate a = (graphIsing G).eliminateSet (insert a J)`.
    rw [IsingHamiltonian.eliminateSet_insert]
    have h2loc : (H.eliminate a).IsKLocal 2 :=
      IsingHamiltonian.isKLocal_eliminate_of_even_localPoly hH2 (Or.inr hlocal_odd) (by omega)
    refine ⟨?_, ?_⟩
    · intro S hS
      have hle2 : S.card ≤ 2 := (IsingHamiltonian.isKLocal_iff _ 2).mp h2loc S hS
      -- Show `S.card ≠ 1` because `H` has no odd terms and `-|H.localPoly a|` has no odd terms!
      have hne1 : S.card ≠ 1 := by
        intro hcard1
        have hodd : Odd S.card := by rw [hcard1]; exact ⟨0, rfl⟩
        have hcoeff_zero : (H.eliminate a).coeff S = 0 := by
          rw [IsingHamiltonian.eliminate_coeff, fourierCoeff_sub]
          have hrem : fourierCoeff (H.remEval a) S = if a ∉ S then H.coeff S else 0 := by
            have hfun : H.remEval a =
                fun s => ∑ T : Finset V, (if a ∉ T then H.coeff T else 0) * chi ℝ T s := by
              funext s
              rw [IsingHamiltonian.remEval_eq_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
            rw [hfun, fourierCoeff_sum_mul_chi]
          have hHS0 : H.coeff S = 0 := by
            by_contra hne
            rcases hevenJ S hne with h0 | h2 <;> omega
          have hloc0 : fourierCoeff (fun s => |H.localPoly a s|) S = 0 := by
            have hneg : fourierCoeff (fun s => -|H.localPoly a s|) S = 0 :=
              fourierCoeff_neg_abs_eq_zero_of_odd_card (Or.inr hlocal_odd) hodd
            have hrew : (fun s => -|H.localPoly a s|) = fun s => (-1 : ℝ) * |H.localPoly a s| := by
              funext s; ring
            rw [hrew, fourierCoeff_const_mul] at hneg
            linarith
          rw [hrem, hHS0, ite_self, hloc0, sub_zero]
        exact hS hcoeff_zero
      omega
    · intro u hu
      have hua : u ≠ a := fun h => hu (h ▸ Finset.mem_insert_self a J)
      have huJ : u ∉ J := fun h => hu (Finset.mem_insert_of_mem h)
      intro x hx
      rw [IsingHamiltonian.mem_neighbors_iff] at hx
      obtain ⟨S, huS, hSne, hxS⟩ := hx
      have hxa : x ≠ a := by
        intro hEq
        subst hEq
        exact hSne (H.eliminate_coeff_of_mem (Finset.mem_erase.mp hxS).2)
      have hxu : x ≠ u := (Finset.mem_erase.mp hxS).1
      rcases (H.eliminate_coeff_ne_zero_imp hSne).2 with hHne | hSsub
      · -- Case 1: `S` was already a nonzero term of `H`, so `x ∈ H.neighbors u`!
        have hxH : x ∈ H.neighbors u :=
          (IsingHamiltonian.mem_neighbors_iff H u x).mpr ⟨S, huS, hHne, hxS⟩
        have hx_in := hnbrJ u huJ hxH
        rcases Finset.mem_union.mp hx_in with hleft | hright
        · exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hleft).1,
              fun hmem => (Finset.mem_insert.mp hmem).elim hxa (Finset.mem_sdiff.mp hleft).2⟩
        · obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hright
          exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_biUnion.mpr ⟨w,
            Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hw).1, Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩,
            hxw⟩
      · -- Case 2: `S ⊆ H.neighbors a ⊆ G.neighborFinset a`, so `u` and `x` are neighbors of `a`.
        have hu_nbr_a : u ∈ G.neighborFinset a := hnbr_a_sub (hSsub huS)
        have hx_nbr_a : x ∈ G.neighborFinset a := hnbr_a_sub (hSsub (Finset.mem_erase.mp hxS).2)
        have ha_nbr_u : a ∈ G.neighborFinset u :=
          (SimpleGraph.mem_neighborFinset G u a).mpr
            ((SimpleGraph.mem_neighborFinset G a u).mp hu_nbr_a).symm
        exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_biUnion.mpr
          ⟨a, Finset.mem_inter.mpr ⟨ha_nbr_u, Finset.mem_insert_self a J⟩,
            Finset.mem_erase.mpr ⟨hxu, hx_nbr_a⟩⟩

/-- Eliminating any independent set `I` of vertices of degree at most `3` from `graphIsing G`
yields a strictly `2`-local Hamiltonian (Section 3, `main.tex:430-438`). -/
theorem isTwoLocal_eliminateSet_graphIsing_of_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hdeg : ∀ v ∈ I, G.degree v ≤ 3) :
    ((graphIsing G).eliminateSet I).IsKLocal 2 := by
  rw [IsingHamiltonian.isKLocal_iff]
  intro S hS
  rcases (eliminateSet_graphIsing_invariant G hI hdeg I Finset.Subset.rfl).1 S hS with h0 | h2 <;>
    omega

/-- Exact surviving degree bound after eliminating an independent set `I` of vertices of degree
at most `3`: for every surviving vertex `u ∉ I`,
`deg'(u) ≤ G.degree u + |N_G(u) ∩ I|`. -/
theorem neighbors_card_le_degree_add_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hdeg : ∀ v ∈ I, G.degree v ≤ 3)
    {u : V} (hu : u ∉ I) :
    (((graphIsing G).eliminateSet I).neighbors u).card ≤
      G.degree u + (G.neighborFinset u ∩ I).card := by
  classical
  have hsub := (eliminateSet_graphIsing_invariant G hI hdeg I Finset.Subset.rfl).2 u hu
  have h1 : (((graphIsing G).eliminateSet I).neighbors u).card ≤
      (G.neighborFinset u \ I).card +
        ((G.neighborFinset u ∩ I).biUnion (fun w => (G.neighborFinset w).erase u)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hbi :
      ((G.neighborFinset u ∩ I).biUnion (fun w => (G.neighborFinset w).erase u)).card ≤
        2 * (G.neighborFinset u ∩ I).card := by
    calc ((G.neighborFinset u ∩ I).biUnion (fun w => (G.neighborFinset w).erase u)).card
        ≤ ∑ w ∈ G.neighborFinset u ∩ I, ((G.neighborFinset w).erase u).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighborFinset u ∩ I, 2 := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨hwu, hwI⟩ := Finset.mem_inter.mp hw
          have huw : u ∈ G.neighborFinset w :=
            (SimpleGraph.mem_neighborFinset G w u).mpr
              ((SimpleGraph.mem_neighborFinset G u w).mp hwu).symm
          rw [Finset.card_erase_of_mem huw, SimpleGraph.card_neighborFinset_eq_degree]
          have hdw := hdeg w hwI
          omega
      _ = 2 * (G.neighborFinset u ∩ I).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset u) I
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
  omega

/-- Strategy (ii) degree bound (Section 3, `main.tex:438`): eliminating any independent set `I`
from a `3`-regular (cubic) graph leaves every surviving vertex with effective degree at most `6`
(and every eliminated vertex with degree `0`). -/
theorem neighbors_card_le_six_of_regular_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (u : V) :
    (((graphIsing G).eliminateSet I).neighbors u).card ≤ 6 := by
  by_cases hu : u ∈ I
  · have hempty : ((graphIsing G).eliminateSet I).neighbors u = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨S, huS, hSne, _⟩ := (IsingHamiltonian.mem_neighbors_iff _ u w).mp hw
      exact hSne ((graphIsing G).eliminateSet_coeff_of_mem hu huS)
    rw [hempty, Finset.card_empty]
    omega
  · have h1 := neighbors_card_le_degree_add_inter G hI (fun v _ => (hreg v).le) hu
    have h2 : (G.neighborFinset u ∩ I).card ≤ G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card Finset.inter_subset_left
    have h3 : G.degree u = 3 := hreg u
    omega

/-- Strategy (i) degree bound (Section 3, `main.tex:431-432`): if `G` is `3`-regular and the
4-vertex closed neighborhoods `N[v]` for `v ∈ I` are pairwise disjoint, then every surviving
vertex has effective degree at most `4`. -/
theorem neighbors_card_le_four_of_disjoint_closedNbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {I : Finset V}
    (hdisj : ∀ v ∈ I, ∀ w ∈ I, v ≠ w →
      Disjoint (insert v (G.neighborFinset v)) (insert w (G.neighborFinset w)))
    (u : V) :
    (((graphIsing G).eliminateSet I).neighbors u).card ≤ 4 := by
  have hI : G.IsIndepSet (I : Set V) := by
    intro v hv w hw hne hadj
    have hmem : w ∈ insert v (G.neighborFinset v) :=
      Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v w).mpr hadj)
    exact Finset.disjoint_left.mp (hdisj v hv w hw hne) hmem (Finset.mem_insert_self w _)
  by_cases hu : u ∈ I
  · have hempty : ((graphIsing G).eliminateSet I).neighbors u = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨S, huS, hSne, _⟩ := (IsingHamiltonian.mem_neighbors_iff _ u w).mp hw
      exact hSne ((graphIsing G).eliminateSet_coeff_of_mem hu huS)
    rw [hempty, Finset.card_empty]
    omega
  · have h1 := neighbors_card_le_degree_add_inter G hI (fun v _ => (hreg v).le) hu
    have hle1 : (G.neighborFinset u ∩ I).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro v hv w hw
      obtain ⟨huv, hvI⟩ := Finset.mem_inter.mp hv
      obtain ⟨huw, hwI⟩ := Finset.mem_inter.mp hw
      by_contra hne
      have hu_in_v : u ∈ insert v (G.neighborFinset v) :=
        Finset.mem_insert_of_mem
          ((SimpleGraph.mem_neighborFinset G v u).mpr
            ((SimpleGraph.mem_neighborFinset G u v).mp huv).symm)
      have hu_in_w : u ∈ insert w (G.neighborFinset w) :=
        Finset.mem_insert_of_mem
          ((SimpleGraph.mem_neighborFinset G w u).mpr
            ((SimpleGraph.mem_neighborFinset G u w).mp huw).symm)
      exact Finset.disjoint_left.mp (hdisj v hvI w hwI hne) hu_in_v hu_in_w
    have h3 : G.degree u = 3 := hreg u
    omega

/-- **Cubic Max-Cut 2-Local Spin Reduction Theorem (Section 3, `main.tex:437-442`)**:
Using Brooks's theorem (`PaperLib.Combinatorics.SimpleGraph.Brooks`), every finite `3`-regular
`K_4`-free graph `G` on `N` vertices admits an independent set `I` of size at least `⌈N / 3⌉`
whose exact elimination:
1. removes at least one-third of the spins (`N ≤ 3 * I.card`, so the surviving spin count
   `M = N - I.card` satisfies `3 * M ≤ 2 * N`, allowing an `M`-spin machine to handle cubic
   instances of size `N ≥ 3 M / 2`),
2. keeps the reduced Hamiltonian strictly `2`-local,
3. preserves the exact Max-Cut ground-state energy, and
4. keeps every surviving vertex's degree at most `6`. -/
theorem exists_twoLocal_cubic_reduction_one_third (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hclique : G.CliqueFree 4) :
    ∃ I : Finset V,
      G.IsIndepSet (I : Set V) ∧
      Fintype.card V ≤ 3 * I.card ∧
      3 * (Fintype.card V - I.card) ≤ 2 * Fintype.card V ∧
      ((graphIsing G).eliminateSet I).IsKLocal 2 ∧
      ((graphIsing G).eliminateSet I).groundEnergy = (graphIsing G).groundEnergy ∧
      (∀ u : V, (((graphIsing G).eliminateSet I).neighbors u).card ≤ 6) := by
  have hcol : G.Colorable 3 :=
    SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree (by omega)
      (fun v => (hreg v).le) hclique
  by_cases hcard0 : Fintype.card V = 0
  · refine ⟨∅, by simp [SimpleGraph.IsIndepSet], by omega, by omega, ?_, ?_, ?_⟩
    · rw [IsingHamiltonian.eliminateSet_empty]; exact graphIsing_isTwoLocal G
    · rw [IsingHamiltonian.eliminateSet_empty]
    · intro u
      exact False.elim (Fintype.card_eq_zero_iff.mp hcard0 |>.false u)
  · set m : ℕ := (Fintype.card V + 2) / 3
    have hm : 3 * (m - 1) < Fintype.card V := by omega
    obtain ⟨I, hIindep, hIcard⟩ := SimpleGraph.exists_isNIndepSet_of_colorable hcol hm
    have hIle : I.card ≤ Fintype.card V := Finset.card_le_univ I
    refine ⟨I, hIindep, by omega, by omega, ?_, ?_, ?_⟩
    · exact isTwoLocal_eliminateSet_graphIsing_of_isIndepSet G hIindep (fun v _ => (hreg v).le)
    · exact (graphIsing G).groundEnergy_eliminateSet I
    · exact neighbors_card_le_six_of_regular_three G hreg hIindep

/-- Non-vacuity witness for `exists_twoLocal_cubic_reduction_one_third` on the complete bipartite
cubic graph `K_{3,3}` (`6` vertices, `3`-regular, triangle-free hence `K_4`-free). -/
theorem cubic_reduction_nonvacuity_K33 :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 3)) (_ : DecidableRel G.Adj),
      G = completeBipartiteGraph (Fin 3) (Fin 3) ∧
      G.IsRegularOfDegree 3 ∧ G.CliqueFree 4 := by
  classical
  refine ⟨completeBipartiteGraph (Fin 3) (Fin 3), inferInstance, rfl, ?_, ?_⟩
  · intro v
    cases v with
    | inl a =>
      have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl a) =
          Finset.univ.image Sum.inr := by
        ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    | inr b =>
      have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr b) =
          Finset.univ.image Sum.inl := by
        ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h,
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  · intro S hS
    have hcard : S.card = 4 := hS.2
    have hsplit : (S.filter (fun x => x.isLeft = true)).card +
        (S.filter (fun x => x.isRight = true)).card = 4 := by
      have hdisj : Disjoint (S.filter (fun x => x.isLeft = true))
          (S.filter (fun x => x.isRight = true)) := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        cases x <;> simp at hxL hxR
      have hunion : S.filter (fun x => x.isLeft = true) ∪
          S.filter (fun x => x.isRight = true) = S := by
        ext x; cases x <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
    have htwo : 2 ≤ (S.filter (fun x => x.isLeft = true)).card ∨
        2 ≤ (S.filter (fun x => x.isRight = true)).card := by omega
    rcases htwo with hL | hR
    · obtain ⟨x, hx, y, hy, hxy⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun x => x.isLeft = true)).card)
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hadj := hS.1 hxS hyS hxy
      cases x <;> cases y <;> simp_all
    · obtain ⟨x, hx, y, hy, hxy⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun x => x.isRight = true)).card)
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hadj := hS.1 hxS hyS hxy
      cases x <;> cases y <;> simp_all

end GraphIsing

/-! ### Multi-round `k`-local telescoping spin count (`main.tex:433-435`) -/

/-- Exact telescoping product for multi-round `k`-local spin elimination on cubic graphs
(Section 3, `main.tex:433-435`): removing `1 / (r + 3)` of the remaining spins in each round
`r = 1, ..., n` leaves `3 N / (n + 3)` spins. -/
theorem telescoping_k_local_remaining_fraction (n : ℕ) (N : ℝ) :
    N * ∏ r ∈ Finset.range n, ((r : ℝ) + 3) / ((r : ℝ) + 4) =
      3 * N / ((n : ℝ) + 3) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have h1 : (n : ℝ) + 3 ≠ 0 := by positivity
    have h2 : ((n + 1 : ℕ) : ℝ) + 3 = (n : ℝ) + 4 := by push_cast; ring
    have h3 : (n : ℝ) + 4 ≠ 0 := by positivity
    rw [h2]
    field_simp

end Papers.arxiv_2505_07163
