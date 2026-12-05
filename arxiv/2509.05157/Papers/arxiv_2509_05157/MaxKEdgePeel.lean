module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.KEdgeStructural
public import Papers.arxiv_2509_05157.GlobalCompNMC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 5.2 Building Blocks: Peeling Loop and NMC Component Decision Step

This module provides the deterministic structural building blocks for Algorithm 3
(`main.tex`, lines 598–635):

## Main definitions

* `StaticMinCutSolver`: typed family of near-linear static minimum-cut algorithms (e.g. Karger
  2000) used on contracted NMC sparsifiers in Algorithm 3 (`main.tex:603, 626`).
* `peelLoop`: iterative peeling of vertices of induced degree `< k` (`main.tex:622–624`),
  returning the high-degree core `S_p`, trivial singleton components, and deleted peeling edges.

## Main results

* `staticMinCutSolver_nonempty`: unconditional non-vacuity witness for `StaticMinCutSolver`.
* `peelLoop_spec`: complete structural, closure, edge-isolation, and edge-count specification of
  `peelLoop` (including `E_peel.card ≤ (S.card - S_p.card) * (k - 1)`).
* `component_step_of_nmc`: certifies a peeled component as maximal `k`-edge-connected or extracts
  a `< k`-cut splitting it into two `k`-edge-closed sides of size `≥ k + 1`.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.WeightedCut

/-! ### Static minimum-cut solver interface (`main.tex:603, 626`) -/

section StaticMinCut

/-- Typed family of static minimum-cut algorithms (such as Karger's `Õ(m)` minimum-cut algorithm,
`main.tex:603, 626`) computing a minimum cut `B` of any finite multigraph `(U, W)` (`|U| ≥ 2`) with
`m = totalDoubledWeight W / 2` edges in time `≤ T_fac m * (m + 1)`. -/
structure StaticMinCutSolver (T_fac : ℕ → ℕ) where
  /-- Given a multigraph `W` on `U` (`|U| ≥ 2`), produces a minimum cut `B` of `W` in time at
  most `T_fac m * (m + 1)`. -/
  solve : ∀ {U : Type} [Fintype U] [DecidableEq U] (W : U → U → ℕ),
    IsMultigraph W → 2 ≤ Fintype.card U →
    ∃ (B : Finset U) (cost : ℕ),
      IsMinCut W B ∧
      cost ≤ T_fac (totalDoubledWeight W / 2) * (totalDoubledWeight W / 2 + 1)

/-- Unconditional non-vacuity witness: `StaticMinCutSolver (fun _ => 1)` is nonempty. -/
theorem staticMinCutSolver_nonempty : Nonempty (StaticMinCutSolver (fun _ => 1)) := by
  refine ⟨⟨fun W _ hU2 => ?_⟩⟩
  obtain ⟨B, hBnt, hBcw⟩ := exists_minCut_achiever hU2 W
  exact ⟨B, 0, isMinCut_iff.mpr ⟨hBnt, hBcw⟩, Nat.zero_le _⟩

end StaticMinCut

/-! ### Iterative degree-`< k` peeling (`main.tex:622–624`) -/

section PeelingLoop

/-- Iteratively peel vertices of induced degree `< k` from `S` in `G` (`main.tex:622–624`),
returning `(S_p, peeled, E_peel)`: the surviving core `S_p ⊆ S`, the collected trivial singleton
subgraphs `peeled`, and the set `E_peel` of all edges in `G[S]` incident to `S \ S_p`. -/
noncomputable def peelLoop {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (S : Finset (Fin n)) :
    Finset (Fin n) × Finset (Finset (Fin n)) × Finset (Sym2 (Fin n)) :=
  let low := S.filter fun v => crossWeight (adjWeight G) {v} (S \ {v}) < k
  if hlow : low.Nonempty then
    let v := low.min' hlow
    let E_v : Finset (Sym2 (Fin n)) :=
      ((S.erase v).filter fun u => G.Adj v u).image fun u => s(v, u)
    let res := peelLoop G k (S.erase v)
    (res.1, insert {v} res.2.1, E_v ∪ res.2.2)
  else
    (S, ∅, ∅)
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (Finset.min'_mem low hlow)).1

/-- Induced degree of `v ∈ S` in `G[S]` equals the number of its neighbors in `S.erase v`. -/
theorem crossWeight_singleton_eq_card_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {S : Finset (Fin n)} {v : Fin n} :
    crossWeight (adjWeight G) {v} (S \ {v}) =
      ((S.erase v).filter fun u => G.Adj v u).card := by
  have hs : S \ {v} = S.erase v := by ext x; simp [and_comm]
  rw [hs, crossWeight_eq_sum, Finset.sum_singleton, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj v u
  · simp [adjWeight_of_adj h, h]
  · simp [adjWeight_of_not_adj h, h]

/-- Complete specification of `peelLoop G k S`:
1. `S_p ⊆ S` and every `v ∈ S_p` has induced degree `≥ k` in `G[S_p]`;
2. `S_p` and `peeled.biUnion id` partition `S`;
3. `E_peel` consists of all edges of `G[S]` having at least one endpoint in `S \ S_p`;
4. `E_peel.card ≤ (S.card - S_p.card) * (k - 1)`;
5. If `S` is `k`-edge-closed, then `S_p` is `k`-edge-closed and every `T ∈ peeled` is maximal
   `k`-edge-connected;
6. If `S_p.Nonempty` and `1 ≤ k`, then `k + 1 ≤ S_p.card`. -/
theorem peelLoop_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (S : Finset (Fin n)) :
    let res := peelLoop G k S
    let S_p := res.1
    let peeled := res.2.1
    let E_peel := res.2.2
    S_p ⊆ S ∧
    (∀ v ∈ S_p, k ≤ crossWeight (adjWeight G) {v} (S_p \ {v})) ∧
    S_p ∪ peeled.biUnion id = S ∧
    Disjoint S_p (peeled.biUnion id) ∧
    (∀ e ∈ E_peel, e ∈ G.edgeFinset ∧ (∀ x ∈ e, x ∈ S) ∧ (∃ x ∈ e, x ∉ S_p)) ∧
    (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (u ∉ S_p ∨ v ∉ S_p) → s(u, v) ∈ E_peel) ∧
    E_peel.card ≤ (S.card - S_p.card) * (k - 1) ∧
    (IsKEdgeClosed (adjWeight G) k S →
      IsKEdgeClosed (adjWeight G) k S_p ∧
        ∀ T ∈ peeled, IsMaximalKEdgeConnected (adjWeight G) k T) ∧
    (S_p.Nonempty → 1 ≤ k → k + 1 ≤ S_p.card) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    subst hcard
    unfold peelLoop
    set low := S.filter fun v => crossWeight (adjWeight G) {v} (S \ {v}) < k
    by_cases hlow : low.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hlow)]
      set v := low.min' hlow
      have hv_low : v ∈ low := Finset.min'_mem low hlow
      have hvS : v ∈ S := (Finset.mem_filter.mp hv_low).1
      have hv_deg : crossWeight (adjWeight G) {v} (S \ {v}) < k :=
        (Finset.mem_filter.mp hv_low).2
      have hlt : (S.erase v).card < S.card := Finset.card_erase_lt_of_mem hvS
      obtain ⟨hsub, hmin, hunion, hdisj, hE_in, hE_cov, hE_card, hcl_ih, hbig_ih⟩ :=
        ih (S.erase v).card hlt (S.erase v) rfl
      set res := peelLoop G k (S.erase v)
      set S_p := res.1
      set peeled := res.2.1
      set E_peel := res.2.2
      set E_v : Finset (Sym2 (Fin n)) :=
        ((S.erase v).filter fun u => G.Adj v u).image fun u => s(v, u)
      have hv_not_Sp : v ∉ S_p := fun hvSp => (Finset.mem_erase.mp (hsub hvSp)).1 rfl
      have hsub' : S_p ⊆ S := hsub.trans (Finset.erase_subset v S)
      have hSp_le : S_p.card ≤ (S.erase v).card := Finset.card_le_card hsub
      have hcard_er : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
      have hEv_card : E_v.card ≤ k - 1 := by
        have h1 : E_v.card ≤ ((S.erase v).filter fun u => G.Adj v u).card := Finset.card_image_le
        rw [← crossWeight_singleton_eq_card_neighbors G] at h1
        omega
      refine ⟨hsub', hmin, ?_, ?_, ?_, ?_, ?_, ?_, hbig_ih⟩
      · rw [Finset.biUnion_insert, id_eq]
        calc S_p ∪ ({v} ∪ peeled.biUnion id)
            = {v} ∪ (S_p ∪ peeled.biUnion id) := by ext x; simp
          _ = {v} ∪ S.erase v := by rw [hunion]
          _ = S := by
              ext x
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
              exact ⟨fun h => h.elim (fun hx => hx ▸ hvS) And.right,
                fun hx => by by_cases hxv : x = v <;> [exact Or.inl hxv; exact Or.inr ⟨hxv, hx⟩]⟩
      · rw [Finset.biUnion_insert, id_eq, Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_singleton_right.mpr hv_not_Sp, hdisj⟩
      · intro e he
        rcases Finset.mem_union.mp he with hev | her
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hev
          obtain ⟨huEr, hadj⟩ := Finset.mem_filter.mp hu
          refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun x hx => ?_,
            ⟨v, Sym2.mem_mk_left v u, hv_not_Sp⟩⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact hvS
          · exact Finset.mem_of_mem_erase huEr
        · obtain ⟨heG, hxEr, hxNot⟩ := hE_in e her
          exact ⟨heG, fun x hx => Finset.mem_of_mem_erase (hxEr x hx), hxNot⟩
      · intro a ha b hb hadj hnot
        by_cases hav : a = v
        · subst hav
          have hbv : b ≠ v := hadj.ne'
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbv, hb⟩, hadj⟩, rfl⟩)
        · by_cases hbv : b = v
          · subst hbv
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hav, ha⟩, hadj.symm⟩, Sym2.eq_swap⟩)
          · exact Finset.mem_union_right _
              (hE_cov a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩)
                hadj hnot)
      · calc (E_v ∪ E_peel).card ≤ E_v.card + E_peel.card := Finset.card_union_le _ _
          _ ≤ (k - 1) + ((S.erase v).card - S_p.card) * (k - 1) :=
              Nat.add_le_add hEv_card hE_card
          _ = (S.card - S_p.card) * (k - 1) := by
              have hdiff : S.card - S_p.card = 1 + ((S.erase v).card - S_p.card) := by omega
              rw [hdiff, add_mul, one_mul]
      · intro hcl
        obtain ⟨hv_max, her_cl⟩ := isKEdgeClosed_peel (isMultigraph_adjWeight G) hcl hvS hv_deg
        obtain ⟨hSp_cl, hpeel_max⟩ := hcl_ih her_cl
        refine ⟨hSp_cl, fun T hT => ?_⟩
        rcases Finset.mem_insert.mp hT with rfl | hT'
        · exact hv_max
        · exact hpeel_max T hT'
    · rw [dite_eq_right_of_eq_false (eq_false hlow)]
      have hmin : ∀ v ∈ S, k ≤ crossWeight (adjWeight G) {v} (S \ {v}) := by
        intro v hvS
        by_contra hlt
        exact hlow ⟨v, Finset.mem_filter.mpr ⟨hvS, by omega⟩⟩
      refine ⟨Finset.Subset.refl S, hmin, (by simp), (by simp), (fun _ he => nomatch he),
        (fun u hu v hv _ hnot => by
          cases hnot with
          | inl h => exact absurd hu h
          | inr h => exact absurd hv h),
        (by simp), (fun hcl => ⟨hcl, fun _ h => nomatch h⟩), fun hSne _ => ?_⟩
      obtain ⟨v, hvS⟩ := hSne
      have hdeg := hmin v hvS
      rw [crossWeight_singleton_eq_card_neighbors G] at hdeg
      have hle : ((S.erase v).filter fun u => G.Adj v u).card ≤ (S.erase v).card :=
        Finset.card_filter_le _ _
      have hcard_er : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
      dsimp only
      omega

/-- If every vertex in `S` already has induced degree `≥ k`, `peelLoop` terminates immediately
without removing any vertex or edge. -/
theorem peelLoop_of_forall_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    {S : Finset (Fin n)} (hmin : ∀ v ∈ S, k ≤ crossWeight (adjWeight G) {v} (S \ {v})) :
    peelLoop G k S = (S, ∅, ∅) := by
  unfold peelLoop
  have hnot : ¬(S.filter fun v => crossWeight (adjWeight G) {v} (S \ {v}) < k).Nonempty := by
    rintro ⟨v, hv⟩
    obtain ⟨hvS, hlt⟩ := Finset.mem_filter.mp hv
    have := hmin v hvS
    omega
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

end PeelingLoop

/-! ### Component step from an NMC sparsifier (`main.tex:625–632`) -/

section ComponentStep

/-- Induced degree of `i : Fin S.card` in `inducedGraphOnFin G S` equals the cross-weight degree
of `(compEquiv S i).1` inside `G[S]`. -/
theorem inducedGraphOnFin_degree_eq_crossWeight {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n))
    [DecidableRel (inducedGraphOnFin G S).Adj] (i : Fin S.card) :
    (inducedGraphOnFin G S).degree i =
      crossWeight (adjWeight G) {(compEquiv S i).1} (S \ {(compEquiv S i).1}) := by
  rw [← rowDeg_adjWeight (inducedGraphOnFin G S) i]
  rw [← rowDeg_inducedWeight_eq_crossWeight (isMultigraph_adjWeight G) (compEquiv S i).2]
  unfold rowDeg
  refine Fintype.sum_equiv (compEquiv S) _ _ fun j => ?_
  rw [inducedWeight_eq]
  have hiff : (inducedGraphOnFin G S).Adj i j ↔ G.Adj (compEquiv S i).1 (compEquiv S j).1 :=
    inducedGraphOnFin_adj_iff G S i j
  by_cases h : G.Adj (compEquiv S i).1 (compEquiv S j).1
  · rw [adjWeight_of_adj (hiff.mpr h), adjWeight_of_adj h]
  · rw [adjWeight_of_not_adj (mt hiff.mp h), adjWeight_of_not_adj h]

/-- If every vertex in `S` (`S.card ≥ 2`) has induced degree `≥ k`, then
`(inducedGraphOnFin G S).minDegree ≥ k`. -/
theorem k_le_inducedGraphOnFin_minDegree {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) [DecidableRel (inducedGraphOnFin G S).Adj]
    (hS2 : 2 ≤ S.card) (hmin : ∀ v ∈ S, k ≤ crossWeight (adjWeight G) {v} (S \ {v})) :
    k ≤ (inducedGraphOnFin G S).minDegree := by
  have : Nonempty (Fin S.card) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, hi₀⟩ := (inducedGraphOnFin G S).exists_minimal_degree_vertex
  rw [hi₀, inducedGraphOnFin_degree_eq_crossWeight G S i₀]
  exact hmin (compEquiv S i₀).1 (compEquiv S i₀).2

/-- Auxiliary: the number of simple edges crossing `(A, S \ A)` inside `G` equals
`crossWeight (adjWeight G) A (S \ A)`. -/
private theorem card_cutEdges_in_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S A : Finset (Fin n)) :
    (G.edgeFinset.filter fun e => ∃ u ∈ A, ∃ v ∈ S \ A, e = s(u, v)).card =
      crossWeight (adjWeight G) A (S \ A) := by
  classical
  let E_cut := G.edgeFinset.filter fun e => ∃ u ∈ A, ∃ v ∈ S \ A, e = s(u, v)
  let P_adj := (A ×ˢ (S \ A)).filter fun p => G.Adj p.1 p.2
  have hcard_bij : E_cut.card = P_adj.card := by
    refine (Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨huA, hvSA⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, p.1, huA, p.2, hvSA, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨_, h1SA⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
      obtain ⟨h2A, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exfalso; exact (Finset.mem_sdiff.mp h1SA).2 (hb ▸ h2A)
    · intro e he
      obtain ⟨heG, u, huA, v, hvSA, rfl⟩ := Finset.mem_filter.mp he
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hvSA⟩, hadj⟩, rfl⟩
  rw [hcard_bij, crossWeight_eq_sum, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · simp [adjWeight_of_adj h, h]
  · simp [adjWeight_of_not_adj h, h]

/-- **Algorithm 3 component decision step (`main.tex:625–632`)**:
Given a `k`-edge-closed subset `S ⊆ Fin n` (`|S| ≥ 2`, `k ≥ 1`) with induced minimum degree `≥ k`,
any NMC sparsifier `(π, W_hat)` of `G[S]`, and a `StaticMinCutSolver T_mc`, running `S_mc` on
`W_hat` (when `|U| ≥ 2`) in cost `≤ T_mc m_hat * (m_hat + 1)` either:
* certifies `IsMaximalKEdgeConnected (adjWeight G) k S`, OR
* splits `S` into two `k`-edge-closed subsets `A` and `S \ A` with `k + 1 ≤ A.card`,
  `k + 1 ≤ (S \ A).card`, and crossing edge set `E_cut ⊆ G.edgeFinset` of cardinality `< k`. -/
theorem component_step_of_nmc {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {U : Type} [Fintype U] [DecidableEq U]
    {π : S → U} {W_hat : U → U → ℕ} {T_mc : ℕ → ℕ}
    (hS2 : 2 ≤ S.card)
    (hcl : IsKEdgeClosed (adjWeight G) k S)
    (hmin : ∀ v ∈ S, k ≤ crossWeight (adjWeight G) {v} (S \ {v}))
    (hnmc : IsNMCSparsifier (inducedWeight (adjWeight G) S) π W_hat)
    (S_mc : StaticMinCutSolver T_mc) :
    ∃ cost_mc : ℕ,
      cost_mc ≤ T_mc (totalDoubledWeight W_hat / 2) * (totalDoubledWeight W_hat / 2 + 1) ∧
      (IsMaximalKEdgeConnected (adjWeight G) k S ∨
        ∃ (A : Finset (Fin n)) (E_cut : Finset (Sym2 (Fin n))),
          A ⊆ S ∧ k + 1 ≤ A.card ∧ k + 1 ≤ (S \ A).card ∧
          IsKEdgeClosed (adjWeight G) k A ∧ IsKEdgeClosed (adjWeight G) k (S \ A) ∧
          E_cut ⊆ G.edgeFinset ∧ E_cut.card < k ∧
          (∀ e ∈ E_cut, ∃ u ∈ A, ∃ v ∈ S \ A, e = s(u, v)) ∧
          (∀ u ∈ A, ∀ v ∈ S \ A, G.Adj u v → s(u, v) ∈ E_cut)) := by
  classical
  have hScard : 2 ≤ Fintype.card S := by rw [Fintype.card_coe]; exact hS2
  have htriv_ge : ∀ M : Finset S, IsTrivialMinCut (inducedWeight (adjWeight G) S) M →
      k ≤ cutWeight (inducedWeight (adjWeight G) S) M := by
    intro M hM
    rcases (isTrivialMinCut_iff.mp hM).2 with h1 | h2
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      rw [cutWeight_singleton (isMultigraph_inducedWeight (isMultigraph_adjWeight G) S) x,
        rowDeg_inducedWeight_eq_crossWeight (isMultigraph_adjWeight G) x.2]
      exact hmin x.1 x.2
    · obtain ⟨x, hxc⟩ := Finset.card_eq_one.mp h2
      have hMeq : M = Finset.univ \ {x} := by rw [← hxc]; ext y; simp
      rw [hMeq, cutWeight_compl (isMultigraph_inducedWeight (isMultigraph_adjWeight G) S),
        cutWeight_singleton (isMultigraph_inducedWeight (isMultigraph_adjWeight G) S) x,
        rowDeg_inducedWeight_eq_crossWeight (isMultigraph_adjWeight G) x.2]
      exact hmin x.1 x.2
  have hcert_of_no_small : (∀ B : Finset U, IsNonTrivialCut B → k ≤ cutWeight W_hat B) →
      IsMaximalKEdgeConnected (adjWeight G) k S := by
    intro hno
    refine isMaximalKEdgeConnected_of_closed hcl (isKEdgeConnectedOn_iff.mpr
      ⟨Finset.card_pos.mp (by omega), fun A hAnt => ?_⟩)
    by_contra hlt
    have hmc_lt : minCut (inducedWeight (adjWeight G) S) < k :=
      lt_of_le_of_lt (minCut_le_cutWeight _ hAnt) (by omega)
    obtain ⟨M, hMnt, hMcw⟩ := exists_minCut_achiever hScard (inducedWeight (adjWeight G) S)
    have hMmin : IsMinCut (inducedWeight (adjWeight G) S) M := isMinCut_iff.mpr ⟨hMnt, hMcw⟩
    rcases isMinCut_iff_trivial_or_nonTrivial.mp hMmin with htriv | hnt
    · have := htriv_ge M htriv; omega
    · obtain ⟨B, hBnt, _, hBcw⟩ := hnmc.exists_cutWeight_eq hnt
      have := hno B hBnt
      omega
  by_cases hU2 : 2 ≤ Fintype.card U
  · obtain ⟨B, cost_mc, hBmin, hcost_mc⟩ :=
      S_mc.solve W_hat hnmc.isContraction.multigraph hU2
    refine ⟨cost_mc, hcost_mc, ?_⟩
    by_cases hge : k ≤ cutWeight W_hat B
    · refine Or.inl (hcert_of_no_small fun B' hB'nt => ?_)
      have hle := minCut_le_cutWeight W_hat hB'nt
      have hBeq := (isMinCut_iff.mp hBmin).2
      omega
    · right
      let A_sub : Finset S := pullbackCut π B
      let A : Finset (Fin n) := A_sub.image Subtype.val
      have hAS : A ⊆ S := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        exact y.2
      have hAnt_sub : IsNonTrivialCut A_sub :=
        isNonTrivialCut_pullbackCut hnmc.isContraction.surj (isMinCut_iff.mp hBmin).1
      have hAne : A.Nonempty := hAnt_sub.1.image _
      have hAneS : A ≠ S := by
        intro hEq
        apply hAnt_sub.2
        ext ⟨x, hxS⟩
        simp only [Finset.mem_univ, iff_true]
        have hxA : x ∈ A := hEq ▸ hxS
        obtain ⟨⟨y, hyS⟩, hySub, hyx⟩ := Finset.mem_image.mp hxA
        subst hyx; exact hySub
      have hcw_eq : crossWeight (adjWeight G) A (S \ A) = cutWeight W_hat B := by
        have h1 := cutWeight_inducedWeight_eq_crossWeight (adjWeight G) S A_sub
        have h2 := cutWeight_pullbackCut hnmc.isContraction B
        rw [← h2, h1]
      have hcut_lt : crossWeight (adjWeight G) A (S \ A) < k := by omega
      obtain ⟨hAcl, hBcl⟩ := isKEdgeClosed_split (isMultigraph_adjWeight G) hcl hAS hcut_lt
      obtain ⟨hAcard, hBcard⟩ :=
        simple_cut_both_sides_ge_k_add_one hmin hAS hAne hAneS hcut_lt
      let E_cut : Finset (Sym2 (Fin n)) :=
        G.edgeFinset.filter fun e => ∃ u ∈ A, ∃ v ∈ S \ A, e = s(u, v)
      have hEcut_card : E_cut.card < k := by
        rw [card_cutEdges_in_subset G S A]; exact hcut_lt
      refine ⟨A, E_cut, hAS, hAcard, hBcard, hAcl, hBcl, Finset.filter_subset _ _, hEcut_card,
        fun e he => (Finset.mem_filter.mp he).2,
        fun u huA v hvSA hadj => Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hadj, u, huA, v, hvSA, rfl⟩⟩
  · refine ⟨0, Nat.zero_le _, Or.inl (hcert_of_no_small fun B hBnt => ?_)⟩
    exfalso
    have hcard := (isNonTrivialCut_iff_card B).mp hBnt
    omega

end ComponentStep

end Papers.arxiv_2509_05157
