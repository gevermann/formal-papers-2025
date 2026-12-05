module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.CycleSpaceBasis
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Tactic.Linarith

/-!
# Distance Preservation and Pairwise Resolving Embeddings of Cycles

This module formalizes the resolving-set and distance-preservation results from Appendix B of
Perrin E. Ruth and Maria K. Cameron, *Theory and algorithms for clusters of cycles in graphs for
material networks* (`arXiv:2511.09732v1`).

## Main declarations

* `exists_isCycle_of_mem_edges`, `dist_cycleSubgraph_eq_dist`: every pair of vertices on a relevant
  simple cycle `γ` is connected in `cycleSubgraph γ.toCycleSpace` by a path of length at most
  `γ.length / 2` that realizes `G.dist`, proving distance preservation (`Cor:dist_pres`).
* `cycleGraph_dist_eq`: exact closed form for graph distances in `SimpleGraph.cycleGraph (n + 3)`.
* `distanceEmbedding`, `rectOrderKey`, `cycleGraph_rectOrderKey_strictMono`,
  `cycleGraph_distanceEmbedding_inj`, `simpleCycle_rectOrderKey_strictMono`,
  `simpleCycle_distanceEmbedding_injOn`: the pairwise distance embedding
  $\varphi(x) = (d(x, u), d(x, v))$ (`eq:phi_def`, `Lem:cyc_embed`) and its monotone rectangular
  boundary ordering for simple cycles.

## Source correspondence

Corresponds to `Exchangeable_Cycles_ArXiv.tex`:
* `\label{Cor:dist_pres}`: `dist_cycleSubgraph_eq_dist`.
* `\label{eq:phi_def}`, `\label{Lem:cyc_embed}`: `distanceEmbedding`,
  `cycleGraph_distanceEmbedding_inj`, `simpleCycle_distanceEmbedding_injOn`.

## Formalization Notes

* `Lem:cyc_embed` (L3871) omits `u ≠ v` (`0 < d(u, v)`), which the paper assumes when applying the
  lemma at L4050. Here `u ≠ v` is made explicit; see `Examples.lean` for the counterexample on
  `SimpleGraph.cycleGraph 3` with `u = v = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2511_09732

open SimpleGraph

section DistancePreservation

variable {V : Type*}

private lemma mem_support_of_mem_edges {G : SimpleGraph V} {u a b : V} {w : G.Walk a b}
    {e : Sym2 V} (he : e ∈ w.edges) (hu : u ∈ e) : u ∈ w.support := by
  induction w with
  | nil => simp at he
  | @cons x y z h q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem _ (Walk.start_mem_support q)
    · exact List.mem_cons_of_mem _ (ih hq)

/-- Every vertex incident to an edge of a simple cycle `γ` is the basepoint of a closed cycle
walk representing `γ`. -/
theorem exists_isCycle_of_mem_edges {G : SimpleGraph V} (γ : SimpleCycle G) {u : V}
    (hu : ∃ e ∈ γ.edges, u ∈ e) :
    ∃ (c : G.Walk u u) (hc : c.IsCycle), SimpleCycle.ofWalk c hc = γ := by
  classical
  obtain ⟨e, heγ, hue⟩ := hu
  obtain ⟨v, c₀, hc₀, hce⟩ := γ.exists_ofWalk_eq
  have hec₀ : e ∈ c₀.edges := by
    rw [← hce, SimpleCycle.mem_edges_ofWalk_iff] at heγ
    exact heγ
  have hsup : u ∈ c₀.support := mem_support_of_mem_edges hec₀ hue
  refine ⟨c₀.rotate u hsup, hc₀.rotate hsup, ?_⟩
  rw [SimpleCycle.ofWalk_rotate c₀ hc₀ hsup, hce]

private lemma mem_cycleSubgraph_edges_map [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {γ : SimpleCycle G} {u v : V} {w : G.Walk u v}
    (hw : ∀ e ∈ w.edges, e ∈ γ.edges) :
    ∀ e ∈ w.edges, e ∈ (cycleSubgraph γ.toCycleSpace).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, cycleSubgraph_adj_iff, cycleEdges_simpleCycle]
    exact hw s(a, b) he

/-- A cycle walk representing `γ` lifts to a cycle walk in `cycleSubgraph γ.toCycleSpace`. -/
lemma cycleSubgraph_walk_of_cycle [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {γ : SimpleCycle G} {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hγ : SimpleCycle.ofWalk c hc = γ) :
    ∃ c' : (cycleSubgraph γ.toCycleSpace).Walk u u,
      c'.IsCycle ∧ c'.length = γ.length ∧ c'.support = c.support ∧
      c'.edges = c.edges := by
  have hsub : ∀ e ∈ c.edges, e ∈ (cycleSubgraph γ.toCycleSpace).edgeSet :=
    mem_cycleSubgraph_edges_map fun e he ↦ by
      rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff]; exact he
  let c' : (cycleSubgraph γ.toCycleSpace).Walk u u := c.transfer _ hsub
  refine ⟨c', hc.transfer hsub, ?_, by simp [c'], by simp [c']⟩
  rw [Walk.length_transfer, ← SimpleCycle.length_ofWalk c hc, hγ]

/-- **Distance preservation (`Cor:dist_pres`)**: for any two vertices `u, v` belonging to a
relevant simple cycle `γ` of `G`, their distance in `cycleSubgraph γ.toCycleSpace` equals
`G.dist u v`, and there is a path of that length in `γ` of length at most `γ.length / 2`. -/
theorem dist_cycleSubgraph_eq_dist [DecidableEq V] [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {γ : SimpleCycle G} (hγ : γ.toCycleSpace ∈ RelevantCycles G) {u v : V}
    (hu : ∃ e ∈ γ.edges, u ∈ e) (hv : ∃ e ∈ γ.edges, v ∈ e) :
    (cycleSubgraph γ.toCycleSpace).dist u v = G.dist u v ∧
      (cycleSubgraph γ.toCycleSpace).Reachable u v ∧
      ∃ p : G.Walk u v, p.IsPath ∧ (∀ e ∈ p.edges, e ∈ γ.edges) ∧
        p.length = G.dist u v ∧ 2 * p.length ≤ γ.length := by
  obtain ⟨c, hc, hce⟩ := exists_isCycle_of_mem_edges γ hu
  obtain ⟨e₂, he₂γ, hv₂⟩ := hv
  have he₂c : e₂ ∈ c.edges := by
    rw [← hce, SimpleCycle.mem_edges_ofWalk_iff] at he₂γ; exact he₂γ
  have hvsup : v ∈ c.support := mem_support_of_mem_edges he₂c hv₂
  let p₁ : G.Walk u v := c.takeUntil v hvsup
  let q₂ : G.Walk v u := c.dropUntil v hvsup
  let p₂ : G.Walk u v := q₂.reverse
  have hp₁ : p₁.IsPath := hc.isPath_takeUntil hvsup
  have hsum_len : p₁.length + p₂.length = γ.length := by
    have hspec : (p₁.append q₂).length = c.length := by rw [Walk.take_spec]
    rw [Walk.length_append, ← Walk.length_reverse q₂, ← SimpleCycle.length_ofWalk c hc,
      hce] at hspec
    exact hspec
  have hp₁_sub : ∀ e ∈ p₁.edges, e ∈ γ.edges := fun e he ↦ by
    rw [← hce, SimpleCycle.mem_edges_ofWalk_iff]
    exact Walk.edges_takeUntil_subset_edges _ _ he
  have hp₂_sub : ∀ e ∈ p₂.edges, e ∈ γ.edges := fun e he ↦ by
    rw [← hce, SimpleCycle.mem_edges_ofWalk_iff]
    rw [Walk.edges_reverse, List.mem_reverse] at he
    exact Walk.edges_dropUntil_subset_edges _ _ he
  have hp_choose : ∃ p : G.Walk u v, p.IsPath ∧ (∀ e ∈ p.edges, e ∈ γ.edges) ∧
      2 * p.length ≤ γ.length := by
    by_cases huv : u = v
    · subst huv
      refine ⟨.nil, Walk.IsPath.nil, by simp, Nat.zero_le _⟩
    · have hp₂ : p₂.IsPath := by
        have hspec := c.take_spec hvsup
        have hrev_spec : c.reverse = q₂.reverse.append p₁.reverse := by
          calc c.reverse = (p₁.append q₂).reverse := by rw [hspec]
            _ = q₂.reverse.append p₁.reverse := Walk.reverse_append p₁ q₂
        have hc_rev : c.reverse.IsCycle := hc.reverse
        rw [hrev_spec] at hc_rev
        exact hc_rev.isPath_of_append_left (Walk.not_nil_of_ne (Ne.symm huv))
      by_cases hle : p₁.length ≤ p₂.length
      · exact ⟨p₁, hp₁, hp₁_sub, by omega⟩
      · exact ⟨p₂, hp₂, hp₂_sub, by omega⟩
  obtain ⟨p, hpPath, hpSub, hpHalf⟩ := hp_choose
  have hpDist : p.length = G.dist u v :=
    shortest_path_of_le_half_length hγ p hpPath hpSub hpHalf
  have hsubC : ∀ e ∈ p.edges, e ∈ (cycleSubgraph γ.toCycleSpace).edgeSet :=
    mem_cycleSubgraph_edges_map hpSub
  let pC : (cycleSubgraph γ.toCycleSpace).Walk u v := p.transfer _ hsubC
  have hpC_reach : (cycleSubgraph γ.toCycleSpace).Reachable u v := ⟨pC⟩
  have hdist_le : (cycleSubgraph γ.toCycleSpace).dist u v ≤ p.length := by
    calc (cycleSubgraph γ.toCycleSpace).dist u v ≤ pC.length := SimpleGraph.dist_le pC
      _ = p.length := Walk.length_transfer _ _
  have hle_dist : G.dist u v ≤ (cycleSubgraph γ.toCycleSpace).dist u v := by
    obtain ⟨wC, hwC⟩ := hpC_reach.exists_walk_length_eq_dist
    have hleG : cycleSubgraph γ.toCycleSpace ≤ G := cycleSubgraph_le _
    calc G.dist u v ≤ (wC.mapLe hleG).length := G.dist_le _
      _ = wC.length := Walk.length_map _ wC
      _ = (cycleSubgraph γ.toCycleSpace).dist u v := hwC
  exact ⟨le_antisymm (hdist_le.trans_eq hpDist) hle_dist, hpC_reach,
    p, hpPath, hpSub, hpDist, hpHalf⟩

end DistancePreservation

section CycleGraphDistance

private lemma cycleGraph_walk_of_shift {n : ℕ} (x : Fin (n + 3)) :
    ∀ k : ℕ, ∃ w : (cycleGraph (n + 3)).Walk x
        (x + ⟨k % (n + 3), Nat.mod_lt _ (by omega)⟩),
      w.length = k
  | 0 => ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | k + 1 => by
    obtain ⟨w, hw⟩ := cycleGraph_walk_of_shift x k
    let y : Fin (n + 3) := x + ⟨k % (n + 3), Nat.mod_lt _ (by omega)⟩
    let z : Fin (n + 3) := x + ⟨(k + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩
    have hz : z = y + 1 := by
      apply Fin.ext
      simp only [y, z, Fin.val_add, Fin.val_one]
      have hmod1 : (x.val + k % (n + 3)) % (n + 3) = (x.val + k) % (n + 3) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hmod2 : (x.val + (k + 1) % (n + 3)) % (n + 3) =
          ((x.val + k) + 1) % (n + 3) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      calc (x.val + (k + 1) % (n + 3)) % (n + 3)
          = ((x.val + k) + 1) % (n + 3) := hmod2
        _ = ((x.val + k) % (n + 3) + 1) % (n + 3) :=
            (Nat.mod_add_mod (x.val + k) (n + 3) 1).symm
        _ = ((x.val + k % (n + 3)) % (n + 3) + 1) % (n + 3) := by rw [hmod1]
    have hadj : (cycleGraph (n + 3)).Adj y z := by
      rw [cycleGraph_adj, hz]
      right
      simp
    exact ⟨w.concat hadj, by simp [hw]⟩

private lemma cycleGraph_dist_le_min {n : ℕ} (x y : Fin (n + 3)) :
    (cycleGraph (n + 3)).dist x y ≤ min (x - y).val (y - x).val := by
  have h1 : (cycleGraph (n + 3)).dist x y ≤ (y - x).val := by
    obtain ⟨w, hw⟩ := cycleGraph_walk_of_shift x (y - x).val
    have heq : x + ⟨(y - x).val % (n + 3), Nat.mod_lt _ (by omega)⟩ = y := by
      simp only [Nat.mod_eq_of_lt (y - x).isLt, Fin.eta, add_sub_cancel]
    have hle := (cycleGraph (n + 3)).dist_le (w.copy rfl heq)
    simpa [hw] using hle
  have h2 : (cycleGraph (n + 3)).dist x y ≤ (x - y).val := by
    rw [SimpleGraph.dist_comm]
    obtain ⟨w, hw⟩ := cycleGraph_walk_of_shift y (x - y).val
    have heq : y + ⟨(x - y).val % (n + 3), Nat.mod_lt _ (by omega)⟩ = x := by
      simp only [Nat.mod_eq_of_lt (x - y).isLt, Fin.eta, add_sub_cancel]
    have hle := (cycleGraph (n + 3)).dist_le (w.copy rfl heq)
    simpa [hw] using hle
  exact le_min h2 h1

private lemma min_sub_succ_le {n : ℕ} (a b : Fin (n + 3)) :
    min ((a + 1) - b).val (b - (a + 1)).val ≤ min (a - b).val (b - a).val + 1 := by
  have h1 : (a + 1 - b).val = (a - b + 1).val := by
    congr 1; exact add_sub_right_comm a 1 b
  have h2 : (b - (a + 1)).val = (b - a - 1).val := by
    rw [sub_add_eq_sub_sub]
  rw [h1, h2]
  have ha := (a - b).isLt
  have hb := (b - a).isLt
  have hsum : (a - b).val + (b - a).val = if a = b then 0 else n + 3 := by
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt),
          Fin.sub_val_of_le (Fin.le_def.mpr hlt.le)]
        omega
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hgt.le),
          Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hgt)]
        omega
  have ha1 : ((a - b) + 1).val = if (a - b).val + 1 = n + 3 then 0 else (a - b).val + 1 := by
    rw [Fin.val_add, Fin.val_one]
    by_cases h : (a - b).val + 1 = n + 3
    · simp [h]
    · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
  have hb1 : ((b - a) - 1).val = if (b - a).val = 0 then n + 2 else (b - a).val - 1 := by
    by_cases h : (b - a).val = 0
    · have h0 : b - a = 0 := Fin.ext h
      simp [h0]
    · have hge : (1 : Fin (n + 3)) ≤ b - a :=
        Fin.le_def.mpr (by rw [Fin.val_one]; exact Nat.pos_of_ne_zero h)
      rw [Fin.sub_val_of_le hge, Fin.val_one]
      simp [h]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte] at hsum
    rw [ha1, hb1]
    split_ifs <;> omega

private lemma cycleGraph_min_le_walk_length {n : ℕ} {x y : Fin (n + 3)}
    (w : (cycleGraph (n + 3)).Walk x y) :
    min (x - y).val (y - x).val ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [Walk.length_cons]
    rw [cycleGraph_adj] at hadj
    rcases hadj with h | h
    · have ha : a = b + 1 := (eq_add_of_sub_eq h).trans (add_comm _ _)
      subst ha
      have hstep := min_sub_succ_le b c
      omega
    · have hb : b = a + 1 := (eq_add_of_sub_eq h).trans (add_comm _ _)
      subst hb
      have hstep : min (a - c).val (c - a).val ≤ min ((a + 1) - c).val (c - (a + 1)).val + 1 := by
        have h1 : (a + 1 - c).val = (a - c + 1).val := by
          congr 1; exact add_sub_right_comm a 1 c
        have h2 : (c - (a + 1)).val = (c - a - 1).val := by rw [sub_add_eq_sub_sub]
        have hsum1 : (a - c).val + (c - a).val = if a = c then 0 else n + 3 := by
          by_cases hac : a = c
          · subst hac; simp
          · simp only [hac, ↓reduceIte]
            have hne : a.val ≠ c.val := fun h ↦ hac (Fin.ext h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt),
                Fin.sub_val_of_le (Fin.le_def.mpr hlt.le)]; omega
            · rw [Fin.sub_val_of_le (Fin.le_def.mpr hgt.le),
                Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hgt)]; omega
        by_cases hac : a = c
        · subst hac; simp
        · simp only [hac, ↓reduceIte] at hsum1
          rw [h1, h2]
          have ha1 : ((a - c) + 1).val =
              if (a - c).val + 1 = n + 3 then 0 else (a - c).val + 1 := by
            rw [Fin.val_add, Fin.val_one]
            by_cases h' : (a - c).val + 1 = n + 3
            · simp [h']
            · simp only [h', ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
          have hb1 : ((c - a) - 1).val =
              if (c - a).val = 0 then n + 2 else (c - a).val - 1 := by
            by_cases h' : (c - a).val = 0
            · have h0 : c - a = 0 := Fin.ext h'; simp [h0]
            · have hge : (1 : Fin (n + 3)) ≤ c - a :=
                Fin.le_def.mpr (by rw [Fin.val_one]; exact Nat.pos_of_ne_zero h')
              rw [Fin.sub_val_of_le hge, Fin.val_one]; simp [h']
          rw [ha1, hb1]
          split_ifs <;> omega
      omega

/-- Exact distance formula in `SimpleGraph.cycleGraph (n + 3)`:
`dist x y = min (x - y).val (y - x).val`. -/
theorem cycleGraph_dist_eq {n : ℕ} (x y : Fin (n + 3)) :
    (cycleGraph (n + 3)).dist x y = min (x - y).val (y - x).val := by
  refine le_antisymm (cycleGraph_dist_le_min x y) ?_
  have hreach : (cycleGraph (n + 3)).Reachable x y := preconnected_cycleGraph x y
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  exact (cycleGraph_min_le_walk_length w).trans_eq hw

end CycleGraphDistance

section ResolvingEmbedding

variable {V : Type*}

/-- The pairwise distance embedding $\varphi(x) = (d(x, u), d(x, v))$ (`eq:phi_def`). -/
noncomputable def distanceEmbedding (G : SimpleGraph V) (u v x : V) : ℕ × ℕ :=
  (G.dist x u, G.dist x v)

lemma distanceEmbedding_def (G : SimpleGraph V) (u v x : V) :
    distanceEmbedding G u v x = (G.dist x u, G.dist x v) := rfl

/-- Rectangular boundary order key on `ℕ × ℕ` around `d = dist u v`, linearly ordering vertices
along the counter-clockwise boundary of the distance-embedding polygon (`Lem:cyc_embed`,
`Thm:MCB_Intersect`). -/
def rectOrderKey (d : ℕ) (p : ℕ × ℕ) : ℤ ×ₗ ℤ :=
  let a := p.1
  let b := p.2
  if a + b = d then toLex (0, (a : ℤ))
  else if a = b + d then toLex (1, (a : ℤ))
  else if b < a + d ∧ a < b + d then toLex (2, (b : ℤ) - (a : ℤ))
  else toLex (3, -((a : ℤ) + (b : ℤ)))

private lemma cycleGraph_rectOrderKey_formula {n : ℕ} {d : Fin (n + 3)}
    (hdpos : 0 < d.val) (hd2 : 2 * d.val < n + 3) (x : Fin (n + 3)) :
    let N := n + 3
    let xv := x.val
    let dv := d.val
    rectOrderKey dv (distanceEmbedding (cycleGraph N) 0 d x) =
      if xv ≤ dv then toLex (0, (xv : ℤ))
      else if 2 * xv ≤ N then toLex (1, (xv : ℤ))
      else if 2 * xv < N + 2 * dv then toLex (2, 2 * (xv : ℤ) - (dv : ℤ) - (N : ℤ))
      else toLex (3, 2 * (xv : ℤ) - 2 * (N : ℤ) - (dv : ℤ)) := by
  intro N xv dv
  dsimp only [N]
  simp only [distanceEmbedding_def]
  rw [cycleGraph_dist_eq, cycleGraph_dist_eq]
  have hdx0 : (x - 0 : Fin (n + 3)).val = xv := by simp [xv]
  have h0x : (0 - x : Fin (n + 3)).val = if xv = 0 then 0 else N - xv := by
    by_cases hx : xv = 0
    · have h0 : x = 0 := Fin.ext hx
      simp [hx, h0]
    · have hxpos : (0 : Fin (n + 3)) < x := Fin.lt_def.mpr (Nat.pos_of_ne_zero hx)
      rw [Fin.coe_sub_iff_lt.mpr hxpos]
      simp [hx, xv, N]
  have hxd : (x - d : Fin (n + 3)).val = if dv ≤ xv then xv - dv else N + xv - dv := by
    by_cases h : dv ≤ xv
    · simp only [h, ↓reduceIte]
      exact Fin.sub_val_of_le (Fin.le_def.mpr h)
    · simp only [h, ↓reduceIte]
      have hlt : x < d := Fin.lt_def.mpr (lt_of_not_ge h)
      have hsub := Fin.coe_sub_iff_lt.mpr hlt
      omega
  have hdx : (d - x : Fin (n + 3)).val = if xv ≤ dv then dv - xv else N + dv - xv := by
    by_cases h : xv ≤ dv
    · simp only [h, ↓reduceIte]
      exact Fin.sub_val_of_le (Fin.le_def.mpr h)
    · simp only [h, ↓reduceIte]
      have hlt : d < x := Fin.lt_def.mpr (lt_of_not_ge h)
      have hsub := Fin.coe_sub_iff_lt.mpr hlt
      omega
  rw [hdx0, h0x, hxd, hdx]
  dsimp only [rectOrderKey]
  have hxN : xv < N := x.isLt
  have hdN : dv < N := d.isLt
  by_cases h1 : xv ≤ dv
  · have ha : min xv (if xv = 0 then 0 else N - xv) = xv := by
      split_ifs <;> omega
    have hb : min (if dv ≤ xv then xv - dv else N + xv - dv) (dv - xv) = dv - xv := by
      split_ifs <;> omega
    simp only [h1, ↓reduceIte, ha, hb]
    have hsum : xv + (dv - xv) = dv := by omega
    simp [hsum]
  · by_cases h2 : 2 * xv ≤ N
    · have hdvx : dv ≤ xv := by omega
      have ha : min xv (if xv = 0 then 0 else N - xv) = xv := by
        split_ifs <;> omega
      have hb : min (xv - dv) (N + dv - xv) = xv - dv := by omega
      simp only [h1, hdvx, ↓reduceIte, ha, hb]
      split_ifs with c1 c2 c3
      · omega
      · rfl
      · omega
      · omega
    · by_cases h3 : 2 * xv < N + 2 * dv
      · have hdvx : dv ≤ xv := by omega
        have ha : min xv (if xv = 0 then 0 else N - xv) = N - xv := by
          split_ifs <;> omega
        have hb : min (xv - dv) (N + dv - xv) = xv - dv := by omega
        simp only [h1, hdvx, ↓reduceIte, ha, hb]
        split_ifs with c1 c2 c3
        · omega
        · omega
        · exact congrArg toLex (Prod.ext rfl (by omega))
        · omega
      · have hdvx : dv ≤ xv := by omega
        have ha : min xv (if xv = 0 then 0 else N - xv) = N - xv := by
          split_ifs <;> omega
        have hb : min (xv - dv) (N + dv - xv) = N + dv - xv := by omega
        simp only [h1, hdvx, ↓reduceIte, ha, hb]
        split_ifs with c1 c2 c3
        · omega
        · omega
        · omega
        · exact congrArg toLex (Prod.ext rfl (by omega))

/-- Along `SimpleGraph.cycleGraph (n + 3)`, when `0 < d.val` and `2 * d.val < n + 3`, the
rectangular boundary order key `rectOrderKey d.val (distanceEmbedding _ 0 d x)` is strictly
monotone on `Fin (n + 3)`. -/
theorem cycleGraph_rectOrderKey_strictMono {n : ℕ} {d : Fin (n + 3)}
    (hdpos : 0 < d.val) (hd2 : 2 * d.val < n + 3) :
    StrictMono (fun x : Fin (n + 3) ↦
      rectOrderKey d.val (distanceEmbedding (cycleGraph (n + 3)) 0 d x)) := by
  intro x y hxy
  dsimp only
  rw [cycleGraph_rectOrderKey_formula hdpos hd2 x,
    cycleGraph_rectOrderKey_formula hdpos hd2 y]
  have hxlt : x.val < y.val := Fin.lt_def.mp hxy
  split_ifs <;> rw [Prod.Lex.toLex_lt_toLex] <;> dsimp only
  all_goals first | exact Or.inl (by decide) | exact Or.inr ⟨rfl, by omega⟩ | (exfalso; omega)

private def cycleGraph_rotEquiv {n : ℕ} (u : Fin (n + 3)) :
    (cycleGraph (n + 3)) ≃g (cycleGraph (n + 3)) :=
  { toFun := fun x ↦ x - u
    invFun := fun x ↦ x + u
    left_inv := fun x ↦ sub_add_cancel x u
    right_inv := fun x ↦ add_sub_cancel_right x u
    map_rel_iff' := by
      intro a b
      rw [cycleGraph_adj, cycleGraph_adj]
      change (a - u) - (b - u) = 1 ∨ (b - u) - (a - u) = 1 ↔ a - b = 1 ∨ b - a = 1
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] }

/-- **Pairwise resolving embedding of a cycle graph (`Lem:cyc_embed`, repaired with `u ≠ v`)**:
if `u ≠ v` are vertices of `cycleGraph (n + 3)` satisfying `2 * dist u v < n + 3`, then
`x ↦ (dist x u, dist x v)` is injective. -/
theorem cycleGraph_distanceEmbedding_inj {n : ℕ} {u v : Fin (n + 3)}
    (huv : u ≠ v) (hd2 : 2 * (cycleGraph (n + 3)).dist u v < n + 3) :
    Function.Injective (distanceEmbedding (cycleGraph (n + 3)) u v) := by
  let φ := cycleGraph_rotEquiv u
  have hdist_eq : ∀ a b : Fin (n + 3),
      (cycleGraph (n + 3)).dist a b = (cycleGraph (n + 3)).dist (φ a) (φ b) :=
    fun a b ↦ (φ.dist_eq a b).symm
  have hφu : φ u = 0 := sub_self u
  let d : Fin (n + 3) := φ v
  have hd_ne : d ≠ 0 := by
    intro h
    exact huv (φ.injective (hφu.trans h.symm))
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h ↦ hd_ne (Fin.ext h))
  wlog hle : 2 * d.val < n + 3 generalizing u v d
  · have hdist_uv : (cycleGraph (n + 3)).dist u v = min d.val (n + 3 - d.val) := by
      rw [hdist_eq u v, hφu, SimpleGraph.dist_comm, cycleGraph_dist_eq]
      have h0d : (0 : Fin (n + 3)) < d := Fin.lt_def.mpr hd_pos
      have hsub1 : ((0 : Fin (n + 3)) - d).val = n + 3 - d.val := by
        simpa using Fin.coe_sub_iff_lt.mpr h0d
      have hsub2 : (d - (0 : Fin (n + 3))).val = d.val := by simp
      rw [hsub2, hsub1]
    have hflip : 2 * (n + 3 - d.val) < n + 3 := by omega
    let ψ : (cycleGraph (n + 3)) ≃g (cycleGraph (n + 3)) :=
      { toFun := fun z ↦ -z
        invFun := fun z ↦ -z
        left_inv := neg_neg
        right_inv := neg_neg
        map_rel_iff' := by
          intro a b
          rw [cycleGraph_adj, cycleGraph_adj]
          change (-a) - (-b) = 1 ∨ (-b) - (-a) = 1 ↔ a - b = 1 ∨ b - a = 1
          rw [neg_sub_neg, neg_sub_neg, or_comm] }
    have hψ0 : ψ 0 = 0 := neg_zero
    have hψd : (ψ d).val = n + 3 - d.val := by
      simp only [ψ, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      have h0d : (0 : Fin (n + 3)) < d := Fin.lt_def.mpr hd_pos
      simpa using Fin.coe_sub_iff_lt.mpr h0d
    intro x y hxy
    have hmono := cycleGraph_rectOrderKey_strictMono (n := n) (d := ψ d)
      (by omega) (by rw [hψd]; exact hflip)
    have hinj : Function.Injective (distanceEmbedding (cycleGraph (n + 3)) 0 (ψ d)) := by
      intro a b hab
      have hkey : rectOrderKey (ψ d).val (distanceEmbedding (cycleGraph (n + 3)) 0 (ψ d) a) =
          rectOrderKey (ψ d).val (distanceEmbedding (cycleGraph (n + 3)) 0 (ψ d) b) :=
        congrArg _ hab
      exact hmono.injective hkey
    apply φ.injective
    apply ψ.injective
    apply hinj
    simp only [distanceEmbedding_def, Prod.mk.injEq] at hxy ⊢
    refine ⟨?_, ?_⟩
    · have h1 := hxy.1
      rw [hdist_eq x u, hdist_eq y u, hφu, ← ψ.dist_eq (φ x) 0, ← ψ.dist_eq (φ y) 0, hψ0] at h1
      exact h1
    · have h2 := hxy.2
      have hdv : φ v = d := rfl
      rw [hdist_eq x v, hdist_eq y v, hdv, ← ψ.dist_eq (φ x) d, ← ψ.dist_eq (φ y) d] at h2
      exact h2
  · have hmono := cycleGraph_rectOrderKey_strictMono hd_pos hle
    intro x y hxy
    apply φ.injective
    have hxy' : distanceEmbedding (cycleGraph (n + 3)) 0 d (φ x) =
        distanceEmbedding (cycleGraph (n + 3)) 0 d (φ y) := by
      simp only [distanceEmbedding_def, Prod.mk.injEq] at hxy ⊢
      exact ⟨by rw [← hφu, ← hdist_eq, ← hdist_eq]; exact hxy.1,
        by rw [← hdist_eq, ← hdist_eq]; exact hxy.2⟩
    exact hmono.injective (congrArg (rectOrderKey d.val) hxy')

private lemma cycleGraph_dist_cast {m k : ℕ} (h : m = k) (a b : Fin m) :
    (cycleGraph m).dist a b = (cycleGraph k).dist (Fin.cast h a) (Fin.cast h b) := by
  subst h; rfl

private lemma cycleSubgraph_dist_eq_cycleGraph [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {γ : SimpleCycle G} {u : V} {w : G.Walk u u} (hw : w.IsCycle)
    (hγ : SimpleCycle.ofWalk w hw = γ) :
    ∀ i j : Fin γ.length,
      (cycleSubgraph γ.toCycleSpace).dist (w.getVert i.val) (w.getVert j.val) =
        (cycleGraph γ.length).dist i j := by
  have hlen_w : w.length = γ.length := by
    rw [← SimpleCycle.length_ofWalk w hw, hγ]
  have h3 : 3 ≤ γ.length := γ.three_le_length
  let n := γ.length - 3
  have hn : γ.length = n + 3 := by omega
  have hmem_iff : ∀ e : Sym2 V, e ∈ γ.edges ↔ e ∈ w.edges := fun e ↦ by
    rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff]
  let hHom : (cycleGraph (n + 3)) →g (cycleSubgraph γ.toCycleSpace) :=
    { toFun := fun i ↦ w.getVert i.val
      map_rel' := by
        intro a b hab
        rw [cycleSubgraph_adj_iff, cycleEdges_simpleCycle, hmem_iff]
        rw [cycleGraph_adj] at hab
        have hstep : ∀ x y : Fin (n + 3), y - x = 1 →
            s(w.getVert x.val, w.getVert y.val) ∈ w.edges := by
          intro x y hxy
          have hyval : y.val = (x.val + 1) % (n + 3) := by
            have h1 := congrArg Fin.val (eq_add_of_sub_eq hxy)
            simpa [Fin.val_add, Fin.val_one, Nat.add_comm] using h1
          by_cases hx : x.val + 1 < n + 3
          · rw [hyval, Nat.mod_eq_of_lt hx, Walk.mk_mem_edges_iff_exists]
            exact ⟨x.val, by omega, rfl⟩
          · have hlast : x.val = w.length - 1 := by omega
            have hy0 : y.val = 0 := by
              rw [hyval]
              have hxn : x.val + 1 = n + 3 := by omega
              simp [hxn]
            rw [hlast, hy0, Walk.getVert_zero]
            have hmem : s(w.penultimate, u) ∈ w.edges := w.mk_penultimate_end_mem_edges hw.not_nil
            rwa [Walk.penultimate] at hmem
        rcases hab with h | h
        · rw [Sym2.eq_swap]; exact hstep b a h
        · exact hstep a b h }
  have hinj : Function.Injective (fun k : Fin (n + 3) ↦ w.getVert k.val) := by
    intro a b hab
    exact Fin.ext (hw.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) hab)
  have hsub : ∀ (ia : Fin (n + 3)) {b : V},
      (cycleSubgraph γ.toCycleSpace).Adj (w.getVert ia.val) b →
      ∃ ib : Fin (n + 3), w.getVert ib.val = b ∧ (cycleGraph (n + 3)).Adj ia ib := by
    intro ia b hab
    rw [cycleSubgraph_adj_iff, cycleEdges_simpleCycle, hmem_iff] at hab
    obtain ⟨k, hk, hkeq⟩ := (Walk.mk_mem_edges_iff_exists w).mp hab
    let ik : Fin (n + 3) := ⟨k, by omega⟩
    let ik1 : Fin (n + 3) := ⟨(k + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩
    have hik1_vert : w.getVert ik1.val = w.getVert (k + 1) := by
      by_cases hk1 : k + 1 < n + 3
      · simp [ik1, Nat.mod_eq_of_lt hk1]
      · have hke : k + 1 = w.length := by omega
        have h0 : (k + 1) % (n + 3) = 0 := by
          have : k + 1 = n + 3 := by omega
          simp [this]
        dsimp only [ik1]
        rw [h0, Walk.getVert_zero, hke, Walk.getVert_length]
    have hik_adj : (cycleGraph (n + 3)).Adj ik ik1 := by
      rw [cycleGraph_adj]; right
      have hik : ik1 = ik + 1 := by
        apply Fin.ext
        change (k + 1) % (n + 3) = (k + (1 : Fin (n + 3)).val) % (n + 3)
        simp
      rw [hik, add_sub_cancel_left]
    rw [← hik1_vert] at hkeq
    rcases Sym2.eq_iff.mp hkeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : ik = ia := hinj h1
      subst this
      exact ⟨ik1, h2, hik_adj⟩
    · have : ik1 = ia := hinj h2
      subst this
      exact ⟨ik, h1, hik_adj.symm⟩
  have hwalk : ∀ {a b : V} (r : (cycleSubgraph γ.toCycleSpace).Walk a b) (ia : Fin (n + 3)),
      w.getVert ia.val = a →
      ∃ ib : Fin (n + 3), w.getVert ib.val = b ∧
        ∃ q : (cycleGraph (n + 3)).Walk ia ib, q.length = r.length := by
    intro a b r
    induction r with
    | nil =>
      intro ia ha
      exact ⟨ia, ha, Walk.nil, rfl⟩
    | @cons x y z hadj rest ih =>
      intro ia ha
      subst ha
      obtain ⟨iy, hy, hadj_cyc⟩ := hsub ia hadj
      obtain ⟨iz, hz, q, hq⟩ := ih iy hy
      exact ⟨iz, hz, Walk.cons hadj_cyc q, by simp [hq]⟩
  have hmain : ∀ a b : Fin (n + 3),
      (cycleSubgraph γ.toCycleSpace).dist (w.getVert a.val) (w.getVert b.val) =
        (cycleGraph (n + 3)).dist a b := by
    intro a b
    have hle1 : (cycleSubgraph γ.toCycleSpace).dist (w.getVert a.val) (w.getVert b.val) ≤
        (cycleGraph (n + 3)).dist a b := by
      obtain ⟨q, hq⟩ := (preconnected_cycleGraph a b).exists_walk_length_eq_dist
      calc (cycleSubgraph γ.toCycleSpace).dist (w.getVert a.val) (w.getVert b.val)
          ≤ (q.map hHom).length := SimpleGraph.dist_le (q.map hHom)
        _ = q.length := Walk.length_map hHom q
        _ = (cycleGraph (n + 3)).dist a b := hq
    have hle2 : (cycleGraph (n + 3)).dist a b ≤
        (cycleSubgraph γ.toCycleSpace).dist (w.getVert a.val) (w.getVert b.val) := by
      have hreach : (cycleSubgraph γ.toCycleSpace).Reachable (w.getVert a.val) (w.getVert b.val) :=
        ⟨(preconnected_cycleGraph a b).some.map hHom⟩
      obtain ⟨r, hr⟩ := hreach.exists_walk_length_eq_dist
      obtain ⟨b', hb', q, hq⟩ := hwalk r a rfl
      have hbeq : b' = b := hinj hb'
      subst hbeq
      calc (cycleGraph (n + 3)).dist a b' ≤ q.length := SimpleGraph.dist_le q
        _ = r.length := hq
        _ = (cycleSubgraph γ.toCycleSpace).dist (w.getVert a.val) (w.getVert b'.val) := hr
    exact le_antisymm hle1 hle2
  intro i j
  rw [cycleGraph_dist_cast hn i j]
  exact hmain (Fin.cast hn i) (Fin.cast hn j)

private lemma getVert_mem_cycleVerts_prop {G : SimpleGraph V} {γ : SimpleCycle G} {u : V}
    {w : G.Walk u u} (hw : w.IsCycle) (hγ : SimpleCycle.ofWalk w hw = γ) (i : Fin γ.length) :
    ∃ e ∈ γ.edges, w.getVert i.val ∈ e := by
  have hlen : w.length = γ.length := by rw [← SimpleCycle.length_ofWalk w hw, hγ]
  have hmem : s(w.getVert i.val, w.getVert (i.val + 1)) ∈ w.edges :=
    (Walk.mk_mem_edges_iff_exists w).mpr ⟨i.val, by omega, rfl⟩
  have hmem' : s(w.getVert i.val, w.getVert (i.val + 1)) ∈ (SimpleCycle.ofWalk w hw).edges :=
    (SimpleCycle.mem_edges_ofWalk_iff w hw _).mpr hmem
  rw [hγ] at hmem'
  exact ⟨s(w.getVert i.val, w.getVert (i.val + 1)), hmem', Sym2.mem_mk_left _ _⟩

/-- Given a relevant simple cycle `γ` and two distinct vertices `u ≠ v` on `γ` with
`2 * G.dist u v < γ.length`, there exists a closed cycle walk `w` at `u` representing `γ` along
which the rectangular order key `rectOrderKey (G.dist u v) (distanceEmbedding G u v (w.getVert i))`
is strictly monotone on `i : Fin γ.length`. -/
theorem simpleCycle_exists_strictMono_walk [DecidableEq V] [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {γ : SimpleCycle G} (hγ : γ.toCycleSpace ∈ RelevantCycles G) {u v : V}
    (hu : ∃ e ∈ γ.edges, u ∈ e) (hv : ∃ e ∈ γ.edges, v ∈ e)
    (huv : u ≠ v) (hd2 : 2 * G.dist u v < γ.length) :
    ∃ (w : G.Walk u u) (hw : w.IsCycle), SimpleCycle.ofWalk w hw = γ ∧
      StrictMono (fun i : Fin γ.length ↦
        rectOrderKey (G.dist u v) (distanceEmbedding G u v (w.getVert i.val))) := by
  obtain ⟨w₀, hw₀, hγ₀⟩ := exists_isCycle_of_mem_edges γ hu
  have hlen₀ : w₀.length = γ.length := by rw [← SimpleCycle.length_ofWalk w₀ hw₀, hγ₀]
  have ⟨e₂, he₂γ, hv₂⟩ := hv
  have he₂w : e₂ ∈ w₀.edges := by rwa [← hγ₀, SimpleCycle.mem_edges_ofWalk_iff] at he₂γ
  have hvsup : v ∈ w₀.support := mem_support_of_mem_edges he₂w hv₂
  obtain ⟨k, hkv, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hvsup
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; rw [Walk.getVert_zero] at hkv; exact huv hkv
  have hk_lt : k < γ.length := by
    by_contra hge
    have hke : k = w₀.length := by omega
    subst hke; rw [Walk.getVert_length] at hkv; exact huv hkv
  have h3 : 3 ≤ γ.length := γ.three_le_length
  let n := γ.length - 3
  have hn : γ.length = n + 3 := by omega
  have hdist_uv : G.dist u v = min k (γ.length - k) := by
    have h1 := (dist_cycleSubgraph_eq_dist hγ hu hv).1.symm
    have h2 := cycleSubgraph_dist_eq_cycleGraph hw₀ hγ₀ ⟨0, by omega⟩ ⟨k, hk_lt⟩
    rw [Walk.getVert_zero, hkv] at h2
    have hcast0 : Fin.cast hn (⟨0, by omega⟩ : Fin γ.length) = 0 := Fin.ext rfl
    have hcastk : Fin.cast hn (⟨k, hk_lt⟩ : Fin γ.length) = ⟨k, by omega⟩ := Fin.ext rfl
    rw [h1, h2, cycleGraph_dist_cast hn, hcast0, hcastk, cycleGraph_dist_eq]
    have hsub1 : ((0 : Fin (n + 3)) - ⟨k, by omega⟩).val = n + 3 - k := by
      have hklt : (0 : Fin (n + 3)) < ⟨k, by omega⟩ := Fin.lt_def.mpr hk_pos
      simpa using Fin.coe_sub_iff_lt.mpr hklt
    have hsub2 : (⟨k, by omega⟩ - (0 : Fin (n + 3))).val = k := by simp
    rw [hsub1, hsub2, min_comm, ← hn]
  have hw_choice : ∃ (w : G.Walk u u) (hw : w.IsCycle), SimpleCycle.ofWalk w hw = γ ∧
      ∃ d : Fin γ.length, w.getVert d.val = v ∧ 0 < d.val ∧ 2 * d.val < γ.length := by
    by_cases hsmall : 2 * k < γ.length
    · exact ⟨w₀, hw₀, hγ₀, ⟨k, hk_lt⟩, hkv, hk_pos, hsmall⟩
    · have hbig : γ.length < 2 * k := by omega
      let k' : Fin γ.length := ⟨γ.length - k, by omega⟩
      refine ⟨w₀.reverse, hw₀.reverse, ?_, k', ?_, by dsimp [k']; omega, by dsimp [k']; omega⟩
      · rw [SimpleCycle.ofWalk_reverse w₀ hw₀, hγ₀]
      · rw [Walk.getVert_reverse]
        have hidx : w₀.length - (γ.length - k) = k := by omega
        rw [hidx, hkv]
  obtain ⟨w, hw, hγw, d, hdv, hdpos, hd2_lt⟩ := hw_choice
  have hd_eq : G.dist u v = d.val := by
    have h1 := (dist_cycleSubgraph_eq_dist hγ hu hv).1.symm
    have h2 := cycleSubgraph_dist_eq_cycleGraph hw hγw ⟨0, by omega⟩ d
    rw [Walk.getVert_zero, hdv] at h2
    have hcast0 : Fin.cast hn (⟨0, by omega⟩ : Fin γ.length) = 0 := Fin.ext rfl
    have hcastd : Fin.cast hn d = ⟨d.val, by omega⟩ := Fin.ext rfl
    rw [h1, h2, cycleGraph_dist_cast hn, hcast0, hcastd, cycleGraph_dist_eq]
    have hsub1 : ((0 : Fin (n + 3)) - ⟨d.val, by omega⟩).val = n + 3 - d.val := by
      have h0d : (0 : Fin (n + 3)) < ⟨d.val, by omega⟩ := Fin.lt_def.mpr hdpos
      simpa using Fin.coe_sub_iff_lt.mpr h0d
    have hsub2 : (⟨d.val, by omega⟩ - (0 : Fin (n + 3))).val = d.val := by simp
    rw [hsub1, hsub2, ← hn]
    exact min_eq_right (by omega)
  refine ⟨w, hw, hγw, ?_⟩
  have hkey_eq : ∀ i : Fin γ.length,
      rectOrderKey (G.dist u v) (distanceEmbedding G u v (w.getVert i.val)) =
        rectOrderKey (Fin.cast hn d).val
          (distanceEmbedding (cycleGraph (n + 3)) 0 (Fin.cast hn d) (Fin.cast hn i)) := by
    intro i
    have hi_on := getVert_mem_cycleVerts_prop hw hγw i
    have hdu : G.dist (w.getVert i.val) u = (cycleGraph (n + 3)).dist (Fin.cast hn i) 0 := by
      have h1 := (dist_cycleSubgraph_eq_dist hγ hi_on hu).1.symm
      have h2 := cycleSubgraph_dist_eq_cycleGraph hw hγw i ⟨0, by omega⟩
      rw [Walk.getVert_zero] at h2
      rw [h1, h2, cycleGraph_dist_cast hn]
      rfl
    have hdv_i : G.dist (w.getVert i.val) v =
        (cycleGraph (n + 3)).dist (Fin.cast hn i) (Fin.cast hn d) := by
      have h1 := (dist_cycleSubgraph_eq_dist hγ hi_on hv).1.symm
      have h2 := cycleSubgraph_dist_eq_cycleGraph hw hγw i d
      rw [hdv] at h2
      rw [h1, h2, cycleGraph_dist_cast hn]
    simp only [distanceEmbedding_def, hd_eq, hdu, hdv_i, Fin.val_cast]
  have hmono := cycleGraph_rectOrderKey_strictMono (n := n) (d := Fin.cast hn d)
    (by simp only [Fin.val_cast]; exact hdpos) (by simp only [Fin.val_cast]; omega)
  intro i j hij
  dsimp only
  rw [hkey_eq i, hkey_eq j]
  exact hmono (Fin.lt_def.mpr (Fin.lt_def.mp hij))

/-- **Pairwise resolving embedding on a relevant simple cycle (`Lem:cyc_embed`, repaired with
`u ≠ v`)**: for any relevant simple cycle `γ` and distinct vertices `u ≠ v` on `γ` with
`2 * G.dist u v < γ.length`, `distanceEmbedding G u v` is injective on the vertices of `γ`. -/
theorem simpleCycle_distanceEmbedding_injOn [DecidableEq V] [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {γ : SimpleCycle G} (hγ : γ.toCycleSpace ∈ RelevantCycles G) {u v : V}
    (hu : ∃ e ∈ γ.edges, u ∈ e) (hv : ∃ e ∈ γ.edges, v ∈ e)
    (huv : u ≠ v) (hd2 : 2 * G.dist u v < γ.length) :
    Set.InjOn (distanceEmbedding G u v) {x : V | ∃ e ∈ γ.edges, x ∈ e} := by
  obtain ⟨w, hw, hγw, hmono⟩ := simpleCycle_exists_strictMono_walk hγ hu hv huv hd2
  have hlen : w.length = γ.length := by rw [← SimpleCycle.length_ofWalk w hw, hγw]
  have hrep : ∀ {x : V}, (∃ e ∈ γ.edges, x ∈ e) → ∃ i : Fin γ.length, w.getVert i.val = x := by
    intro x ⟨e, heγ, hxe⟩
    have hew : e ∈ w.edges := by rwa [← hγw, SimpleCycle.mem_edges_ofWalk_iff] at heγ
    obtain ⟨k, hkx, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_support_of_mem_edges hew hxe)
    by_cases hklt : k < γ.length
    · exact ⟨⟨k, hklt⟩, hkx⟩
    · have hke : k = w.length := by omega
      subst hke
      rw [Walk.getVert_length, ← Walk.getVert_zero w] at hkx
      exact ⟨⟨0, by have := γ.three_le_length; omega⟩, hkx⟩
  intro x hx y hy hxy
  obtain ⟨ix, rfl⟩ := hrep hx
  obtain ⟨iy, rfl⟩ := hrep hy
  have hkey : rectOrderKey (G.dist u v) (distanceEmbedding G u v (w.getVert ix.val)) =
      rectOrderKey (G.dist u v) (distanceEmbedding G u v (w.getVert iy.val)) :=
    congrArg (rectOrderKey (G.dist u v)) hxy
  have hij : ix = iy := hmono.injective hkey
  rw [hij]

end ResolvingEmbedding

end Papers.arxiv_2511_09732
