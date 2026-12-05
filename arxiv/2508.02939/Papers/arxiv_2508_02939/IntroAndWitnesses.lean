module
/- Source paper attribution (adapted work):
   Adapted from: Rachel Galindo, Jessica McDonald, and Songling Shan,
   "Cliques and High Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree",
   arXiv:2508.02939v2 (2025-08-13), https://arxiv.org/abs/2508.02939.
   Copyright (c) 2025 Rachel Galindo, Jessica McDonald, and Songling Shan; retained under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/
public import PaperLib.Combinatorics.SimpleGraph.BorodinKostochka
public import Papers.arxiv_2508_02939.Defs

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Introductory Bounds, Exceptional Graph $\overline{C_7}$, and Clique-Branch Witnesses

This module formalizes the introductory propositions, exceptional graph properties,
Borodin–Kostochka implication, and non-degenerate clique-branch witnesses from Section 1 of Rachel
Galindo, Jessica McDonald, and Songling Shan, *Cliques and High Odd Holes in Graphs with Chromatic
Number Equal to Maximum Degree* (`arXiv:2508.02939v2`, `2025-08-13`), under standard Lean axioms:

1. **The exceptional graph $\overline{C_7} = (\mathrm{cycleGraph}\ 7)^c$**:
   - `connected_compl_cycleGraph_seven`, `isRegularOfDegree_compl_cycleGraph_seven`,
     `maxDegree_compl_cycleGraph_seven`, `chromaticNumber_eq_maxDegree_compl_cycleGraph_seven`,
     `cliqueFree_four_compl_cycleGraph_seven`, `not_hasHighOddHole_compl_cycleGraph_seven`.
2. **Introductory chromatic bounds and the $\Delta(G) \le 3$ case**:
   - `chromaticNumber_le_maxDegree_add_one`,
     `hasOddHole_of_chromaticNumber_eq_three_of_cliqueFree`,
     `exists_isNClique_or_hasHighOddHole_of_maxDegree_le_three`.
3. **Implication of the Borodin–Kostochka Conjecture ($\Delta(G) \ge 9$)**:
   - `exists_isNClique_of_borodinKostochkaConjecture`.
4. **General `cliqueWithLeaf n` (`2 ≤ n`) and `k4WithLeaf` clique-branch witnesses**:
   - `connected_cliqueWithLeaf`, `maxDegree_cliqueWithLeaf`, `exists_isNClique_cliqueWithLeaf`,
     `chromaticNumber_cliqueWithLeaf`, `chromaticNumber_eq_maxDegree_cliqueWithLeaf`,
     `not_hasHighOddHole_cliqueWithLeaf`, and their `k4WithLeaf` specializations plus
     `not_nonempty_iso_k4WithLeaf_compl_cycleGraph_seven`.

Every declaration is in `namespace Papers.«arxiv-2508.02939»` under standard Lean axioms.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2508_02939

/-! ### 1. Properties of the Exceptional Graph $\overline{C_7}$ -/

/-- The complement `(cycleGraph 7)ᶜ` of the `7`-cycle is connected. -/
theorem connected_compl_cycleGraph_seven : (cycleGraph 7)ᶜ.Connected := by
  have h0 : ∀ u : Fin 7, (cycleGraph 7)ᶜ.Reachable 0 u := by
    intro u
    fin_cases u
    · exact Reachable.refl 0
    · exact (Adj.reachable (by decide : (cycleGraph 7)ᶜ.Adj 0 3)).trans
        (Adj.reachable (by decide : (cycleGraph 7)ᶜ.Adj 3 1))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : (cycleGraph 7)ᶜ.Adj 0 3)).trans
        (Adj.reachable (by decide : (cycleGraph 7)ᶜ.Adj 3 6))
  exact Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- The complement `(cycleGraph 7)ᶜ` is `4`-regular. -/
theorem isRegularOfDegree_compl_cycleGraph_seven : (cycleGraph 7)ᶜ.IsRegularOfDegree 4 := by
  intro v
  fin_cases v <;> decide

/-- The complement `(cycleGraph 7)ᶜ` has maximum degree `4`. -/
theorem maxDegree_compl_cycleGraph_seven : (cycleGraph 7)ᶜ.maxDegree = 4 :=
  isRegularOfDegree_compl_cycleGraph_seven.maxDegree_eq

/-- The complement `(cycleGraph 7)ᶜ` satisfies `χ = Δ` (both equal to `4`). -/
theorem chromaticNumber_eq_maxDegree_compl_cycleGraph_seven :
    (cycleGraph 7)ᶜ.chromaticNumber = (cycleGraph 7)ᶜ.maxDegree := by
  rw [chromaticNumber_compl_cycleGraph_seven, maxDegree_compl_cycleGraph_seven]
  rfl

/-- The complement `(cycleGraph 7)ᶜ` is `K₄`-free. -/
theorem cliqueFree_four_compl_cycleGraph_seven : (cycleGraph 7)ᶜ.CliqueFree 4 := by
  intro s hs
  have hle := hs.1.card_le_cliqueNum
  rw [hs.2, cliqueNum_compl_cycleGraph_seven] at hle
  omega

/-- The complement `(cycleGraph 7)ᶜ` contains no high odd hole. -/
theorem not_hasHighOddHole_compl_cycleGraph_seven : ¬ HasHighOddHole (cycleGraph 7)ᶜ :=
  fun h ↦ not_hasOddHole_compl_cycleGraph_seven h.hasOddHole

/-! ### 2. Introductory Chromatic Bounds and $\Delta(G) \le 3$ -/

/-- Every finite simple graph `G` satisfies `χ(G) ≤ Δ(G) + 1`. -/
theorem chromaticNumber_le_maxDegree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
  G.chromaticNumber_le_degeneracy_add_one.trans
    (by have := G.degeneracy_le_maxDegree; exact_mod_cast Nat.add_le_add_right this 1)

private lemma fin_add_one_val_cases {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) :
    (x.val + 1 < n ∧ (x + 1).val = x.val + 1) ∨ (x.val + 1 = n ∧ (x + 1).val = 0) := by
  have hval : (x + 1).val = (x.val + 1) % n := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  by_cases hlt : x.val + 1 < n
  · exact Or.inl ⟨hlt, by rw [hval, Nat.mod_eq_of_lt hlt]⟩
  · have hsum : x.val + 1 = n := by have := x.isLt; omega
    exact Or.inr ⟨hsum, by rw [hval, hsum, Nat.mod_self]⟩

private def walkSegment {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (a b : ℕ), a ≤ b → b ≤ p.length →
      { w : G.Walk (p.getVert a) (p.getVert b) // w.length = b - a }
  | _, _, .nil, 0, 0, _, _ => ⟨.nil, rfl⟩
  | _, _, .nil, _ + 1, _, hab, hb => by simp at hb; omega
  | _, _, .nil, 0, _ + 1, _, hb => by simp at hb
  | _, _, .cons _ _, 0, 0, _, _ => ⟨.nil, rfl⟩
  | _, _, .cons h q, 0, b + 1, _, hb =>
    let ⟨w, hw⟩ := walkSegment q 0 b (Nat.zero_le b) (Nat.succ_le_succ_iff.mp hb)
    ⟨Walk.cons h (w.copy (Walk.getVert_zero q) rfl),
      (Walk.length_cons h _).trans
        ((congrArg (· + 1) ((Walk.length_copy _ _ _).trans hw)).trans (by omega))⟩
  | _, _, .cons _ q, a + 1, b + 1, hab, hb =>
    let ⟨w, hw⟩ := walkSegment q a b (Nat.succ_le_succ_iff.mp hab) (Nat.succ_le_succ_iff.mp hb)
    ⟨w, hw.trans (by omega)⟩

private lemma isCycle_getVert_injective {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) :
    Function.Injective (fun i : Fin c.length ↦ c.getVert i.val) := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ v _ h q =>
    have hnodup : q.support.Nodup := hc.support_nodup
    have hqlen : q.support.length = q.length + 1 := Walk.length_support q
    intro i j hij
    dsimp only [Walk.length_cons] at i j hij
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos <;>
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · exact Fin.ext (hi0.trans hj0.symm)
    · exfalso
      have hj_lt : j.val - 1 < q.support.length := by omega
      have hget_j : q.support[j.val - 1] = (Walk.cons h q).getVert j.val := by
        rw [q.support_getElem_eq_getVert hj_lt]
        obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
        simp [hk]
      have hget_u : q.support[q.length] = u := by
        rw [q.support_getElem_eq_getVert (by omega), q.getVert_length]
      have heq_idx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨j.val - 1, hj_lt⟩) (a₂ := ⟨q.length, by omega⟩)
        (hget_j.trans (hij.symm.trans (by simp [hi0, hget_u])))
      have := congrArg Fin.val heq_idx
      dsimp only at this
      omega
    · exfalso
      have hi_lt : i.val - 1 < q.support.length := by omega
      have hget_i : q.support[i.val - 1] = (Walk.cons h q).getVert i.val := by
        rw [q.support_getElem_eq_getVert hi_lt]
        obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
        simp [hk]
      have hget_u : q.support[q.length] = u := by
        rw [q.support_getElem_eq_getVert (by omega), q.getVert_length]
      have heq_idx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i.val - 1, hi_lt⟩) (a₂ := ⟨q.length, by omega⟩)
        (hget_i.trans (hij.trans (by simp [hj0, hget_u])))
      have := congrArg Fin.val heq_idx
      dsimp only at this
      omega
    · have hi_lt : i.val - 1 < q.support.length := by omega
      have hj_lt : j.val - 1 < q.support.length := by omega
      have hget_i : q.support[i.val - 1] = (Walk.cons h q).getVert i.val := by
        rw [q.support_getElem_eq_getVert hi_lt]
        obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
        simp [hk]
      have hget_j : q.support[j.val - 1] = (Walk.cons h q).getVert j.val := by
        rw [q.support_getElem_eq_getVert hj_lt]
        obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
        simp [hk]
      have heq_idx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i.val - 1, hi_lt⟩) (a₂ := ⟨j.val - 1, hj_lt⟩)
        (hget_i.trans (hij.trans hget_j.symm))
      have := congrArg Fin.val heq_idx
      dsimp only at this
      exact Fin.ext (by omega)

private lemma false_of_oddGirth_eq_of_chord {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hcodd : Odd c.length) (hmin : G.oddGirth = c.length)
    {a b : ℕ} (hba2 : 2 ≤ b - a) (hba_le : b - a ≤ c.length - 2) (hb_lt : b < c.length)
    (hadj : G.Adj (c.getVert a) (c.getVert b)) : False := by
  obtain ⟨p₁, hp₁⟩ := walkSegment c a b (by omega) (by omega)
  obtain ⟨p₂a, hp₂a⟩ := walkSegment c b c.length (by omega) le_rfl
  obtain ⟨p₂b, hp₂b⟩ := walkSegment c 0 a (Nat.zero_le a) (by omega)
  let p₂ : G.Walk (c.getVert b) (c.getVert a) :=
    p₂a.append (p₂b.copy (by rw [c.getVert_length, c.getVert_zero]) rfl)
  let w₁ : G.Walk (c.getVert b) (c.getVert b) := Walk.cons hadj.symm p₁
  let w₂ : G.Walk (c.getVert a) (c.getVert a) := Walk.cons hadj p₂
  have hw₁_len : w₁.length = b - a + 1 := by simp [w₁, hp₁]
  have hw₂_len : w₂.length = c.length - (b - a) + 1 := by
    simp only [w₂, p₂, Walk.length_cons, Walk.length_append, Walk.length_copy, hp₂a, hp₂b]
    omega
  have hsum_odd : Odd (w₁.length + w₂.length) := by
    obtain ⟨k, hk⟩ := hcodd
    refine ⟨k + 1, ?_⟩
    omega
  have hor : Odd w₁.length ∨ Odd w₂.length := by
    by_contra hnot
    rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at hnot
    exact Nat.not_even_iff_odd.mpr hsum_odd (hnot.1.add hnot.2)
  rcases hor with hw₁_odd | hw₂_odd
  · have := w₁.oddGirth_le_length_of_odd hw₁_odd; omega
  · have := w₂.oddGirth_le_length_of_odd hw₂_odd; omega

/-- Every triangle-free simple graph with chromatic number `3` contains an odd hole (realized by a
shortest odd simple cycle). -/
theorem hasOddHole_of_chromaticNumber_eq_three_of_cliqueFree {V : Type*} {G : SimpleGraph V}
    (hchi : G.chromaticNumber = 3) (hcf : G.CliqueFree 3) :
    G.HasOddHole := by
  have hnb : ¬ G.IsBipartite := fun h2 ↦ by
    have hle := h2.chromaticNumber_le
    rw [hchi] at hle
    exact absurd hle (by decide)
  obtain ⟨u, c, hc, hcodd, hmin⟩ := exists_oddGirth_eq_length hnb
  have h5_enat : (5 : ℕ∞) ≤ c.length :=
    (cliqueFree_three_iff_five_le_eoddGirth.mp hcf).trans (hc.eoddGirth_le_length hcodd)
  have h5 : 5 ≤ c.length := ENat.natCast_le_natCast.mp h5_enat
  have : NeZero c.length := ⟨by omega⟩
  let emb : cycleGraph c.length ↪g G :=
    { toFun := fun i ↦ c.getVert i.val
      inj' := isCycle_getVert_injective hc
      map_rel_iff' := by
        intro i j
        dsimp only [Function.Embedding.coeFn_mk]
        constructor
        · intro hadj
          by_contra hnadj
          have hij : i ≠ j := fun h ↦ G.loopless.irrefl _ (h ▸ hadj)
          rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
          · refine false_of_oddGirth_eq_of_chord hcodd hmin ?_ ?_ j.isLt hadj
            · by_contra h1
              have hj1 : j = i + 1 := by
                rcases fin_add_one_val_cases (by omega : 2 ≤ c.length) i with ⟨_, hv⟩ | ⟨hs, _⟩
                · exact Fin.ext (by omega)
                · have := j.isLt; omega
              exact hnadj (hj1 ▸ TauCeti.cycleGraph_adj_add_one (by omega) i)
            · by_contra h2
              have hi0 : i = 0 := by ext; simp only [Fin.val_zero]; omega
              have hjlast : j + 1 = 0 := by
                rcases fin_add_one_val_cases (by omega : 2 ≤ c.length) j with ⟨hs, _⟩ | ⟨_, hv⟩
                · omega
                · ext; simp [hv]
              exact hnadj (hi0 ▸ hjlast ▸ (TauCeti.cycleGraph_adj_add_one (by omega) j).symm)
          · exact hij (Fin.ext heq)
          · refine false_of_oddGirth_eq_of_chord hcodd hmin ?_ ?_ i.isLt hadj.symm
            · by_contra h1
              have hi1 : i = j + 1 := by
                rcases fin_add_one_val_cases (by omega : 2 ≤ c.length) j with ⟨_, hv⟩ | ⟨hs, _⟩
                · exact Fin.ext (by omega)
                · have := i.isLt; omega
              exact hnadj (hi1 ▸ (TauCeti.cycleGraph_adj_add_one (by omega) j).symm)
            · by_contra h2
              have hj0 : j = 0 := by ext; simp only [Fin.val_zero]; omega
              have hilast : i + 1 = 0 := by
                rcases fin_add_one_val_cases (by omega : 2 ≤ c.length) i with ⟨hs, _⟩ | ⟨_, hv⟩
                · omega
                · ext; simp [hv]
              exact hnadj (hj0 ▸ hilast ▸ TauCeti.cycleGraph_adj_add_one (by omega) i)
        · intro hadj
          have hstep : ∀ k : Fin c.length, G.Adj (c.getVert k.val) (c.getVert (k + 1).val) := by
            intro k
            rcases fin_add_one_val_cases (by omega : 2 ≤ c.length) k with ⟨_, hv⟩ | ⟨hs, hv⟩
            · rw [hv]
              exact c.adj_getVert_succ k.isLt
            · have hend : c.getVert (k + 1).val = c.getVert (k.val + 1) := by
                rw [hv, hs, Walk.getVert_zero, c.getVert_length]
              rw [hend]
              exact c.adj_getVert_succ k.isLt
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
          · exact hstep i
          · exact (hstep j).symm }
  exact hasOddHole_iff.mpr ⟨c.length, hcodd, h5, ⟨emb⟩⟩

private lemma exists_adj_of_one_le_maxDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    ∃ u v : V, G.Adj u v := by
  by_cases hV : Nonempty V
  · obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun x ↦ G.degree x)
      Finset.univ_nonempty
    have hmax_le : G.maxDegree ≤ G.degree v :=
      maxDegree_le_of_forall_degree_le _ _ fun x ↦ hv x (Finset.mem_univ x)
    have hpos : 0 < #(G.neighborFinset v) := by
      rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨v, w, (mem_neighborFinset G v w).mp hw⟩
  · rw [not_nonempty_iff] at hV
    have h0 : G.maxDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact maxDegree_le_of_forall_degree_le _ _ fun x ↦ (hV.false x).elim
    omega

/-- Every finite simple graph `G` with `χ(G) = Δ(G) ≤ 3` contains either a `Δ(G)`-clique or a
high odd hole. -/
theorem exists_isNClique_or_hasHighOddHole_of_maxDegree_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree) (hΔ : G.maxDegree ≤ 3) :
    (∃ s : Finset V, G.IsNClique G.maxDegree s) ∨ HasHighOddHole G := by
  classical
  rcases (by omega : G.maxDegree = 0 ∨ G.maxDegree = 1 ∨ G.maxDegree = 2 ∨ G.maxDegree = 3) with
    hd | hd | hd | hd
  · left
    rw [hd]
    exact ⟨∅, by simp, Finset.card_empty⟩
  · exfalso
    obtain ⟨u, v, hadj⟩ := exists_adj_of_one_le_maxDegree (by omega : 1 ≤ G.maxDegree)
    have hcl : G.IsNClique 2 {u, v} := by
      refine ⟨?_, Finset.card_pair hadj.ne⟩
      rw [Finset.coe_pair, isClique_pair]
      exact fun _ ↦ hadj
    have h2 : 2 ≤ G.cliqueNum := by
      have := hcl.isClique.card_le_cliqueNum
      rw [hcl.card_eq] at this
      exact this
    have hle : (2 : ℕ∞) ≤ G.chromaticNumber :=
      (Nat.cast_le.mpr h2).trans G.cliqueNum_le_chromaticNumber
    rw [hchi, hd] at hle
    exact absurd hle (by decide)
  · left
    rw [hd]
    obtain ⟨u, v, hadj⟩ := exists_adj_of_one_le_maxDegree (by omega : 1 ≤ G.maxDegree)
    refine ⟨{u, v}, ?_, Finset.card_pair hadj.ne⟩
    rw [Finset.coe_pair, isClique_pair]
    exact fun _ ↦ hadj
  · by_cases hcf : G.CliqueFree 3
    · right
      have hchi3 : G.chromaticNumber = 3 := hchi.trans (by simp [hd])
      obtain ⟨n, hodd, hn, ⟨f⟩⟩ := hasOddHole_of_chromaticNumber_eq_three_of_cliqueFree hchi3 hcf
      refine ⟨n, hodd, hn, f, fun i ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hdeg2 : (cycleGraph (k + 3)).degree i = 2 := cycleGraph_degree_three_le
      have hle2 : (cycleGraph (k + 3)).degree i ≤ G.degree (f i) := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Finset.card_le_card_of_injOn f
          (fun w hw ↦ Finset.mem_coe.mpr
            ((mem_neighborFinset G (f i) (f w)).mpr
              (f.map_adj_iff.mpr ((mem_neighborFinset (cycleGraph (k + 3)) i w).mp hw))))
          (fun _ _ _ _ h ↦ f.injective h)
      omega
    · left
      rw [CliqueFree] at hcf
      push Not at hcf
      rw [hd]
      exact hcf

/-! ### 3. Implication of the Borodin–Kostochka Conjecture ($\Delta(G) \ge 9$) -/

/-- Assuming the Borodin–Kostochka Conjecture (`SimpleGraph.BorodinKostochkaConjecture`), every
finite simple graph `G` with `χ(G) = Δ(G) ≥ 9` contains a clique of order `Δ(G)`. -/
theorem exists_isNClique_of_borodinKostochkaConjecture
    (hBK : BorodinKostochkaConjecture) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : 9 ≤ G.maxDegree) (hchi : G.chromaticNumber = G.maxDegree) :
    ∃ s : Finset V, G.IsNClique G.maxDegree s := by
  have hsat := borodinKostochkaConjecture_iff_forall_fintype.mp hBK G hΔ
  rw [hchi] at hsat
  have hle : G.maxDegree ≤ max (G.maxDegree - 1) G.cliqueNum := by exact_mod_cast hsat
  have hω : G.maxDegree ≤ G.cliqueNum := by omega
  obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨s, hsQ, hscard⟩ := Finset.exists_subset_card_eq (hQ.card_eq.symm ▸ hω)
  exact ⟨s, hQ.isClique.subset (Finset.coe_subset.mpr hsQ), hscard⟩

/-! ### 4. Clique-Branch Non-Degenerate Witnesses (`cliqueWithLeaf` and `k4WithLeaf`) -/

private lemma cliqueWithLeaf_adj_zero {n : ℕ} (hn : 2 ≤ n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    (cliqueWithLeaf n).Adj 0 v := by
  rw [cliqueWithLeaf_adj]
  refine ⟨hv.symm, ?_⟩
  by_cases hvn : v.val < n
  · exact Or.inl ⟨by simp; omega, hvn⟩
  · exact Or.inr (Or.inl ⟨rfl, by have := v.isLt; omega⟩)

/-- For every `n ≥ 2`, `cliqueWithLeaf n` is connected. -/
theorem connected_cliqueWithLeaf {n : ℕ} (hn : 2 ≤ n) : (cliqueWithLeaf n).Connected :=
  Connected.mk fun u v ↦ by
    have hu : (cliqueWithLeaf n).Reachable 0 u :=
      if h : u = 0 then h ▸ Reachable.refl (G := cliqueWithLeaf n) 0
      else Adj.reachable (cliqueWithLeaf_adj_zero hn h)
    have hv : (cliqueWithLeaf n).Reachable 0 v :=
      if h : v = 0 then h ▸ Reachable.refl (G := cliqueWithLeaf n) 0
      else Adj.reachable (cliqueWithLeaf_adj_zero hn h)
    exact hu.symm.trans hv

/-- For every `n ≥ 2`, `cliqueWithLeaf n` has maximum degree `n` (attained at vertex `0`). -/
theorem maxDegree_cliqueWithLeaf {n : ℕ} (hn : 2 ≤ n) : (cliqueWithLeaf n).maxDegree = n := by
  have hdeg0 : (cliqueWithLeaf n).degree 0 = n := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (cliqueWithLeaf n).neighborFinset 0 = Finset.univ.erase 0 := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ ((cliqueWithLeaf n).ne_of_adj h).symm, cliqueWithLeaf_adj_zero hn⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  refine le_antisymm ?_ (le_trans hdeg0.symm.le ((cliqueWithLeaf n).degree_le_maxDegree 0))
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
  have hlt := (cliqueWithLeaf n).degree_lt_card_verts v
  rw [Fintype.card_fin] at hlt
  omega

/-- For every `n : ℕ`, the core vertices `{0, ..., n - 1}` form an `n`-clique in
`cliqueWithLeaf n`. -/
theorem exists_isNClique_cliqueWithLeaf {n : ℕ} :
    ∃ s : Finset (Fin (n + 1)), (cliqueWithLeaf n).IsNClique n s := by
  refine ⟨Finset.univ.image Fin.castSucc, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact cliqueWithLeaf_adj.mpr ⟨hxy, Or.inl ⟨a.isLt, b.isLt⟩⟩
  · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n), Finset.card_univ,
      Fintype.card_fin]

/-- For every `n ≥ 2`, `cliqueWithLeaf n` has chromatic number `n`. -/
theorem chromaticNumber_cliqueWithLeaf {n : ℕ} (hn : 2 ≤ n) :
    (cliqueWithLeaf n).chromaticNumber = n := by
  refine le_antisymm ?_ ?_
  · refine chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk
      (fun v : Fin (n + 1) ↦ if hv : v.val < n then ⟨v.val, hv⟩ else ⟨1, by omega⟩) ?_⟩
    intro u v hadj heq
    rw [cliqueWithLeaf_adj] at hadj
    obtain ⟨hne, hcases⟩ := hadj
    rcases hcases with ⟨hu, hv⟩ | ⟨hu0, hvn⟩ | ⟨hun, hv0⟩
    · simp only [hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
      exact hne (Fin.ext heq)
    · have hu' : u.val < n := by omega
      have hv' : ¬ v.val < n := by omega
      simp only [hu', hv', ↓reduceDIte, Fin.mk.injEq] at heq
      omega
    · have hu' : ¬ u.val < n := by omega
      have hv' : v.val < n := by omega
      simp only [hu', hv', ↓reduceDIte, Fin.mk.injEq] at heq
      omega
  · obtain ⟨s, hs⟩ := exists_isNClique_cliqueWithLeaf (n := n)
    have hle : n ≤ (cliqueWithLeaf n).cliqueNum := by
      have := hs.isClique.card_le_cliqueNum
      rw [hs.card_eq] at this
      exact this
    exact (Nat.cast_le.mpr hle).trans (cliqueWithLeaf n).cliqueNum_le_chromaticNumber

/-- For every `n ≥ 2`, `cliqueWithLeaf n` satisfies `χ = Δ`. -/
theorem chromaticNumber_eq_maxDegree_cliqueWithLeaf {n : ℕ} (hn : 2 ≤ n) :
    (cliqueWithLeaf n).chromaticNumber = (cliqueWithLeaf n).maxDegree := by
  rw [chromaticNumber_cliqueWithLeaf hn, maxDegree_cliqueWithLeaf hn]

/-- For every `n ≥ 2`, `cliqueWithLeaf n` contains no high odd hole. -/
theorem not_hasHighOddHole_cliqueWithLeaf {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasHighOddHole (cliqueWithLeaf n) := by
  rintro ⟨m, _, hm, f, _⟩
  have hpos : 0 < n := by omega
  let leaf : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hleaf_pos : 0 < leaf.val := hpos
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ f i ≠ leaf
  have hS_card : 4 ≤ #S := by
    have huniv : Finset.univ = S ∪ Finset.univ.filter (fun i : Fin m ↦ f i = leaf) := by
      ext i
      simp only [S, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact ne_or_eq (f i) leaf
    have hfilt_le : #(Finset.univ.filter fun i : Fin m ↦ f i = leaf) ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ f.injective
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hcard_le := Finset.card_union_le S (Finset.univ.filter fun i : Fin m ↦ f i = leaf)
    rw [← huniv, Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < #S)
  have hlt_n : ∀ i ∈ S, (f i).val < n := fun i hi ↦ by
    have hne : f i ≠ leaf := (Finset.mem_filter.mp hi).2
    have hlt := (f i).isLt
    have hval_ne : (f i).val ≠ n := fun h ↦ hne (Fin.ext h)
    omega
  have hadj_ab : (cycleGraph m).Adj a b := f.map_adj_iff.mp <|
    cliqueWithLeaf_adj.mpr ⟨f.injective.ne hab, Or.inl ⟨hlt_n a ha, hlt_n b hb⟩⟩
  have hadj_ac : (cycleGraph m).Adj a c := f.map_adj_iff.mp <|
    cliqueWithLeaf_adj.mpr ⟨f.injective.ne hac, Or.inl ⟨hlt_n a ha, hlt_n c hc⟩⟩
  have hadj_bc : (cycleGraph m).Adj b c := f.map_adj_iff.mp <|
    cliqueWithLeaf_adj.mpr ⟨f.injective.ne hbc, Or.inl ⟨hlt_n b hb, hlt_n c hc⟩⟩
  have : NeZero m := ⟨by omega⟩
  have hab' := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_ab
  have hac' := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_ac
  have hbc' := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_bc
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt
  have hab_ne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have hac_ne : a.val ≠ c.val := fun h ↦ hac (Fin.ext h)
  have hbc_ne : b.val ≠ c.val := fun h ↦ hbc (Fin.ext h)
  rcases hab' with h1 | h1 <;> rcases hac' with h2 | h2 <;> rcases hbc' with h3 | h3
  · exact hbc (h1.trans h2.symm)
  · rcases fin_add_one_val_cases (by omega : 2 ≤ m) a with ⟨_, h1v⟩ | ⟨_, h1v⟩ <;>
      rcases fin_add_one_val_cases (by omega : 2 ≤ m) c with ⟨_, h3v⟩ | ⟨_, h3v⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;>
      have := congrArg Fin.val h3 <;> omega
  · rcases fin_add_one_val_cases (by omega : 2 ≤ m) a with ⟨_, h1v⟩ | ⟨_, h1v⟩ <;>
      rcases fin_add_one_val_cases (by omega : 2 ≤ m) c with ⟨_, h2v⟩ | ⟨_, h2v⟩ <;>
      rcases fin_add_one_val_cases (by omega : 2 ≤ m) b with ⟨_, h3v⟩ | ⟨_, h3v⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;>
      have := congrArg Fin.val h3 <;> omega
  · rcases fin_add_one_val_cases (by omega : 2 ≤ m) a with ⟨_, h1v⟩ | ⟨_, h1v⟩ <;>
      rcases fin_add_one_val_cases (by omega : 2 ≤ m) c with ⟨_, h2v⟩ | ⟨_, h2v⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;>
      have := congrArg Fin.val h3 <;> omega
  · rcases fin_add_one_val_cases (by omega : 2 ≤ m) b with ⟨_, h1v⟩ | ⟨_, h1v⟩ <;>
      rcases fin_add_one_val_cases (by omega : 2 ≤ m) a with ⟨_, h2v⟩ | ⟨_, h2v⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;>
      have := congrArg Fin.val h3 <;> omega
  · rcases fin_add_one_val_cases (by omega : 2 ≤ m) b with ⟨_, h1v⟩ | ⟨_, h1v⟩ <;>
      rcases fin_add_one_val_cases (by omega : 2 ≤ m) a with ⟨_, h2v⟩ | ⟨_, h2v⟩ <;>
      rcases fin_add_one_val_cases (by omega : 2 ≤ m) c with ⟨_, h3v⟩ | ⟨_, h3v⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;>
      have := congrArg Fin.val h3 <;> omega
  · rcases fin_add_one_val_cases (by omega : 2 ≤ m) b with ⟨_, h1v⟩ | ⟨_, h1v⟩ <;>
      rcases fin_add_one_val_cases (by omega : 2 ≤ m) c with ⟨_, h2v⟩ | ⟨_, h2v⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;>
      have := congrArg Fin.val h3 <;> omega
  · exact hbc (add_right_cancel (h1.symm.trans h2))

/-- The `5`-vertex witness `k4WithLeaf` is connected. -/
theorem connected_k4WithLeaf : k4WithLeaf.Connected :=
  connected_cliqueWithLeaf (by decide)

/-- The `5`-vertex witness `k4WithLeaf` has maximum degree `4`. -/
theorem maxDegree_k4WithLeaf : k4WithLeaf.maxDegree = 4 :=
  maxDegree_cliqueWithLeaf (by decide)

/-- The `5`-vertex witness `k4WithLeaf` contains a `4`-clique. -/
theorem exists_isNClique_four_k4WithLeaf : ∃ s : Finset (Fin 5), k4WithLeaf.IsNClique 4 s :=
  exists_isNClique_cliqueWithLeaf

/-- The `5`-vertex witness `k4WithLeaf` has chromatic number `4`. -/
theorem chromaticNumber_k4WithLeaf : k4WithLeaf.chromaticNumber = 4 :=
  chromaticNumber_cliqueWithLeaf (by decide)

/-- The `5`-vertex witness `k4WithLeaf` satisfies `χ = Δ`. -/
theorem chromaticNumber_eq_maxDegree_k4WithLeaf :
    k4WithLeaf.chromaticNumber = k4WithLeaf.maxDegree :=
  chromaticNumber_eq_maxDegree_cliqueWithLeaf (by decide)

/-- The `5`-vertex witness `k4WithLeaf` is not isomorphic to the `7`-vertex graph
`(cycleGraph 7)ᶜ`. -/
theorem not_nonempty_iso_k4WithLeaf_compl_cycleGraph_seven :
    ¬ Nonempty (k4WithLeaf ≃g (cycleGraph 7)ᶜ) := by
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp at hcard

/-- The `5`-vertex witness `k4WithLeaf` contains no high odd hole. -/
theorem not_hasHighOddHole_k4WithLeaf : ¬ HasHighOddHole k4WithLeaf :=
  not_hasHighOddHole_cliqueWithLeaf (by decide)

end Papers.arxiv_2508_02939
