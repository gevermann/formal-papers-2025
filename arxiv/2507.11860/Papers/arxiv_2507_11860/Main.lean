module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqing Liu, Tian Xie, Qin Zhao, "Planar
   Turán number of quasi-double stars", arXiv:2507.11860, https://arxiv.org/abs/2507.11860v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import Papers.arxiv_2507_11860.Defs
public import Papers.arxiv_2507_11860.LowerBounds

import Papers.arxiv_2507_11860.CaseTwoFive
import Papers.arxiv_2507_11860.Preliminaries
import Papers.arxiv_2507_11860.SumFiveSix

/-!
# Main Theorem: Planar Turán Numbers of Quasi-Double Stars

Completes the strong induction of Section 3 and proves Theorem `thm-h+k=6` (parts (1)–(3)) from
`arXiv:2507.11860v1` under standard Lean axioms, bridges `quasiDoubleStar` and `icosahedronGraph`
to the canonical `PaperLib` carriers `SimpleGraph.caterpillarGraph` and
`SimpleGraph.icosahedronGraph`, records connectedness of the induced components in Lemmas
`obs-xyz` and Claims `S-com`/`S-3path`, exhibits joint non-vacuity / extremal attainment
witnesses, and proves compiling counterexamples for the source discrepancies.

## Main declarations

* `quasiDoubleStarIsoCaterpillarGraph`, `planarExtremalNumber_quasiDoubleStar_eq_caterpillarGraph`,
  `icosahedronGraphIso`, `canonicalIcosahedronGraph_isTopologicallyPlanar`: bridges to canonical
  `SimpleGraph.caterpillarGraph` and `SimpleGraph.icosahedronGraph`.
* `connected_induce_closedNeigh_union_secondNeigh`, `connected_induce_edgeNeighUnion`,
  `connected_induce_insert_closedNeigh`: induced-component connectedness for `obs-xyz`, `S-com`,
  and `S-3path`.
* `ncard_edgeSet_le_targetEdgeBound`, `planarExtremalNumber_le_targetEdgeBound`: full Section 3
  strong induction establishing `e(G) ≤ f(n)` and `ex_P(n, W_{h,k}) ≤ f(n)`.
* `planarExtremalNumber_quasiDoubleStar_of_sum_le_five`,
  `planarExtremalNumber_quasiDoubleStar_of_sum_eq_six`,
  `planarExtremalNumber_quasiDoubleStar_two_five`,
  `thm_planarExtremalNumber_quasiDoubleStar`,
  `thm_planarExtremalNumber_caterpillarGraph`: Theorem `thm-h+k=6` (parts (1)–(3)).
* `exists_nontrivial_planar_quasiDoubleStar_witnesses`: joint non-vacuity and extremal
  attainment witnesses on `fanTriangulation 7`, `fanTriangulation 8`, and `icosahedronGraph`.
* `erratum_thm_h_add_k_eq_six_part2_counterexample`,
  `erratum_thm_h_add_k_eq_six_part2_one_five_counterexample`,
  `erratum_thm_h_add_k_eq_six_part3_counterexample`,
  `erratum_lemma_c_edge_counterexample`: compiling counterexamples to unguarded source statements.

## Source correspondence

* `quasi-DS-submit.tex` (`arXiv:2507.11860v1`): Theorem
  `thm-h+k=6` (lines 156–167), component connectedness in Lemma `obs-xyz` (line 191) and
  Claims `S-com` (line 353) and `S-3path` (line 362), and Section 3 strong induction
  (lines 281–378, 743).

## Formalization Notes

* Theorem `thm-h+k=6` parts (2)–(3) (`quasi-DS-submit.tex:162,164`): the lower bounds
  `(9 / 4) * n ≤ ex_P(n, W_{h,k})` (`h + k = 6`) and `(5 / 2) * n ≤ ex_P(n, W_{2,5})` require
  the divisibility hypotheses `8 ∣ n` and `12 ∣ n` from the Section 3 constructions (lines
  246–250), as witnessed at `n = 7` and `n = 11`.
* Lemma `C-edge` (`quasi-DS-submit.tex:217-218`): requires `3 ≤ |C|`, as witnessed on `K_2`
  (`n = 2`, `τ = 0`).
-/

public section

namespace Papers.arxiv_2507_11860

open SimpleGraph Finset

universe u

section CanonicalBridges

/-- Graph isomorphism identifying `quasiDoubleStar h k` with the canonical parameterized
caterpillar `SimpleGraph.caterpillarGraph ![h, 0, k]`. -/
@[expose]
def quasiDoubleStarIsoCaterpillarGraph (h k : ℕ) :
    quasiDoubleStar h k ≃g SimpleGraph.caterpillarGraph ![h, 0, k] where
  toFun
    | .inl a => .inl a
    | .inr (.inl i) => .inr ⟨0, i⟩
    | .inr (.inr j) => .inr ⟨2, j⟩
  invFun
    | .inl a => .inl a
    | .inr ⟨0, i⟩ => .inr (.inl i)
    | .inr ⟨1, i⟩ => Fin.elim0 i
    | .inr ⟨2, j⟩ => .inr (.inr j)
  left_inv
    | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  right_inv
    | .inl _ => rfl
    | .inr ⟨0, _⟩ => rfl
    | .inr ⟨1, i⟩ => Fin.elim0 i
    | .inr ⟨2, _⟩ => rfl
  map_rel_iff' {u v} := by
    constructor
    · intro hadj
      rcases u with a | i | j <;> rcases v with b | i' | j'
      · fin_cases a <;> fin_cases b
        · simp at hadj
        · exact quasiDoubleStar_adj_v1_v2 h k
        · change (pathGraph 3).Adj 0 2 at hadj; simp [pathGraph_adj] at hadj
        · exact (quasiDoubleStar_adj_v1_v2 h k).symm
        · simp at hadj
        · exact quasiDoubleStar_adj_v2_v3 h k
        · change (pathGraph 3).Adj 2 0 at hadj; simp [pathGraph_adj] at hadj
        · exact (quasiDoubleStar_adj_v2_v3 h k).symm
        · simp at hadj
      · fin_cases a
        · exact quasiDoubleStar_adj_v1_left i'
        · simp at hadj
        · simp at hadj
      · fin_cases a
        · simp at hadj
        · simp at hadj
        · exact quasiDoubleStar_adj_v3_right j'
      · fin_cases b
        · exact (quasiDoubleStar_adj_v1_left i).symm
        · simp at hadj
        · simp at hadj
      · simp at hadj
      · simp at hadj
      · fin_cases b
        · simp at hadj
        · simp at hadj
        · exact (quasiDoubleStar_adj_v3_right j).symm
      · simp at hadj
      · simp at hadj
    · intro hadj
      rw [quasiDoubleStar_adj_iff] at hadj
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, i, rfl⟩ | ⟨⟨i, rfl⟩, rfl⟩ | ⟨rfl, j, rfl⟩ | ⟨⟨j, rfl⟩, rfl⟩
      · exact show (pathGraph 3).Adj 0 1 by simp [pathGraph_adj]
      · exact show (pathGraph 3).Adj 1 0 by simp [pathGraph_adj]
      · exact show (pathGraph 3).Adj 1 2 by simp [pathGraph_adj]
      · exact show (pathGraph 3).Adj 2 1 by simp [pathGraph_adj]
      · exact show (0 : Fin 3) = 0 from rfl
      · exact show (0 : Fin 3) = 0 from rfl
      · exact show (2 : Fin 3) = 2 from rfl
      · exact show (2 : Fin 3) = 2 from rfl

@[simp]
lemma quasiDoubleStarIsoCaterpillarGraph_apply_inl (h k : ℕ) (a : Fin 3) :
    quasiDoubleStarIsoCaterpillarGraph h k (.inl a) = .inl a := rfl

@[simp]
lemma quasiDoubleStarIsoCaterpillarGraph_apply_left {h k : ℕ} (i : Fin h) :
    quasiDoubleStarIsoCaterpillarGraph h k (.inr (.inl i)) = .inr ⟨0, i⟩ := rfl

@[simp]
lemma quasiDoubleStarIsoCaterpillarGraph_apply_right {h k : ℕ} (j : Fin k) :
    quasiDoubleStarIsoCaterpillarGraph h k (.inr (.inr j)) = .inr ⟨2, j⟩ := rfl

@[simp]
lemma quasiDoubleStarIsoCaterpillarGraph_symm_apply_inl (h k : ℕ) (a : Fin 3) :
    (quasiDoubleStarIsoCaterpillarGraph h k).symm (.inl a) = .inl a := rfl

/-- The planar Turán numbers of `quasiDoubleStar h k` and
`SimpleGraph.caterpillarGraph ![h, 0, k]` coincide. -/
theorem planarExtremalNumber_quasiDoubleStar_eq_caterpillarGraph (n h k : ℕ) :
    planarExtremalNumber n (quasiDoubleStar h k) =
      planarExtremalNumber n (SimpleGraph.caterpillarGraph ![h, 0, k]) :=
  planarExtremalNumber_congr rfl (quasiDoubleStarIsoCaterpillarGraph h k)

/-- Explicit vertex map sending `icosahedronGraph` (`figure-s15`) to
`SimpleGraph.icosahedronGraph`. -/
@[expose]
def icoToCanon : Fin 12 → Fin 12
  | 0 => 10 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 2
  | 6 => 5 | 7 => 7 | 8 => 6 | 9 => 9 | 10 => 8 | 11 => 11

/-- Inverse vertex map from `SimpleGraph.icosahedronGraph` to `icosahedronGraph`. -/
@[expose]
def canonToIco : Fin 12 → Fin 12
  | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 3 | 4 => 4 | 5 => 6
  | 6 => 8 | 7 => 7 | 8 => 10 | 9 => 9 | 10 => 0 | 11 => 11

/-- Graph isomorphism identifying the `figure-s15` icosahedron `icosahedronGraph` with
`SimpleGraph.icosahedronGraph`. -/
@[expose]
def icosahedronGraphIso : icosahedronGraph ≃g SimpleGraph.icosahedronGraph where
  toFun := icoToCanon
  invFun := canonToIco
  left_inv := (by decide : ∀ u : Fin 12, canonToIco (icoToCanon u) = u)
  right_inv := (by decide : ∀ u : Fin 12, icoToCanon (canonToIco u) = u)
  map_rel_iff' {u v} := (by
    decide : ∀ a b : Fin 12,
      SimpleGraph.icosahedronGraph.Adj (icoToCanon a) (icoToCanon b) ↔
        icosahedronGraph.Adj a b) u v

@[simp]
lemma icosahedronGraphIso_apply (u : Fin 12) :
    icosahedronGraphIso u = icoToCanon u := rfl

@[simp]
lemma icosahedronGraphIso_symm_apply (u : Fin 12) :
    icosahedronGraphIso.symm u = canonToIco u := rfl

/-- The canonical icosahedron graph `SimpleGraph.icosahedronGraph` is topologically planar
(via `figure-s15`). -/
theorem canonicalIcosahedronGraph_isTopologicallyPlanar :
    SimpleGraph.icosahedronGraph.IsTopologicallyPlanar :=
  icosahedronGraphIso.isTopologicallyPlanar_iff.mp isTopologicallyPlanar_icosahedronGraph

end CanonicalBridges

section ComponentConnectedness

/-- The induced subgraph `G[N[x] ∪ N₂(x)]` in Lemma `obs-xyz` is connected. -/
theorem connected_induce_closedNeigh_union_secondNeigh {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.induce (closedNeighFinset G x ∪ secondNeighFinset G x : Set V)).Connected := by
  let S : Set V := ↑(closedNeighFinset G x) ∪ ↑(secondNeighFinset G x)
  have hxS : x ∈ S := Or.inl (Finset.mem_coe.mpr ((mem_closedNeighFinset G).mpr (Or.inl rfl)))
  refine @Connected.mk _ (G.induce S) (fun u v ↦ ?_) ⟨⟨x, hxS⟩⟩
  have hreach : ∀ a : ↥S, (G.induce S).Reachable ⟨x, hxS⟩ a := by
    rintro ⟨a, ha⟩
    rcases ha with ha1 | ha2
    · rcases (mem_closedNeighFinset G).mp (Finset.mem_coe.mp ha1) with rfl | hxa
      · exact Reachable.refl _
      · exact Adj.reachable hxa
    · obtain ⟨_, _, w, hxw, hwa⟩ := (mem_secondNeighFinset_iff G).mp (Finset.mem_coe.mp ha2)
      have hwS : w ∈ S := Or.inl (Finset.mem_coe.mpr ((mem_closedNeighFinset G).mpr (Or.inr hxw)))
      have haS : a ∈ S := Or.inr ha2
      exact (Adj.reachable (show (G.induce S).Adj ⟨x, hxS⟩ ⟨w, hwS⟩ from hxw)).trans
        (Adj.reachable (show (G.induce S).Adj ⟨w, hwS⟩ ⟨a, haS⟩ from hwa))
  exact (hreach u).symm.trans (hreach v)

/-- The induced subgraph `G[S[xy]]` around an edge `xy` in Claim `S-com` is connected. -/
theorem connected_induce_edgeNeighUnion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    (G.induce (edgeNeighUnion G x y : Set V)).Connected := by
  let S : Set V := (edgeNeighUnion G x y : Finset V)
  have hxS : x ∈ S := Finset.mem_coe.mpr ((mem_edgeNeighUnion G).mpr (Or.inl rfl))
  have hyS : y ∈ S := Finset.mem_coe.mpr ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inl hxy)))
  refine @Connected.mk _ (G.induce S) (fun u v ↦ ?_) ⟨⟨x, hxS⟩⟩
  have hreach : ∀ a : ↥S, (G.induce S).Reachable ⟨x, hxS⟩ a := by
    rintro ⟨a, ha⟩
    rcases (mem_edgeNeighUnion G).mp (Finset.mem_coe.mp ha) with rfl | hxa | hya
    · exact Reachable.refl _
    · exact Adj.reachable hxa
    · exact (Adj.reachable (show (G.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hxy)).trans
        (Adj.reachable (show (G.induce S).Adj ⟨y, hyS⟩ ⟨a, ha⟩ from hya))
  exact (hreach u).symm.trans (hreach v)

/-- The induced subgraph `G[N[x] ∪ {z}]` along a path `xyz` in Claim `S-3path` is connected. -/
theorem connected_induce_insert_closedNeigh {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) :
    (G.induce (insert z (closedNeighFinset G x) : Set V)).Connected := by
  let S : Set V := insert z (closedNeighFinset G x : Set V)
  have hxS : x ∈ S := Or.inr (Finset.mem_coe.mpr ((mem_closedNeighFinset G).mpr (Or.inl rfl)))
  have hyS : y ∈ S := Or.inr (Finset.mem_coe.mpr ((mem_closedNeighFinset G).mpr (Or.inr hxy)))
  refine @Connected.mk _ (G.induce S) (fun u v ↦ ?_) ⟨⟨x, hxS⟩⟩
  have hreach : ∀ a : ↥S, (G.induce S).Reachable ⟨x, hxS⟩ a := by
    rintro ⟨a, ha⟩
    rcases ha with ha_z | ha_cl
    · have hyz' : G.Adj y a := by simpa [ha_z] using hyz
      have haS : a ∈ S := Or.inl ha_z
      exact (Adj.reachable (show (G.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hxy)).trans
        (Adj.reachable (show (G.induce S).Adj ⟨y, hyS⟩ ⟨a, haS⟩ from hyz'))
    · rcases (mem_closedNeighFinset G).mp (Finset.mem_coe.mp ha_cl) with rfl | hxa
      · exact Reachable.refl _
      · exact Adj.reachable hxa
  exact (hreach u).symm.trans (hreach v)

end ComponentConnectedness

section StrongInduction

private lemma ncard_edgeSet_le_targetEdgeBound_aux {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsTopologicallyPlanar → (quasiDoubleStar h k).Free G →
      (G.edgeSet.ncard : ℝ) ≤ targetEdgeBound h k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn hpl hfree
    classical
    by_cases hbase : Fintype.card V ≤ h + k + 2
    · rw [← hn]
      exact ncard_edgeSet_le_targetEdgeBound_of_card_le hh1 hh2 hk2 hk5 hpl hbase
    · have h_ind_step : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
          Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
          (quasiDoubleStar h k).Free H →
          (H.edgeSet.ncard : ℝ) ≤ targetEdgeBound h k (Fintype.card W) := by
        intro W _ H hlt hHpl hHfree
        exact ih (Fintype.card W) (by omega) H rfl hHpl hHfree
      by_cases hlow : ∃ x : V, G.degree x ≤ if h + k = 3 then 1 else 2
      · obtain ⟨x, hx⟩ := hlow
        have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
        have hcard_c : Fintype.card ↥({x}ᶜ : Set V) = Fintype.card V - 1 := by
          rw [← Nat.card_eq_fintype_card]
          simpa using natCard_compl_finset ({x} : Finset V)
        have hIH_x : ((G.induce ({x}ᶜ : Set V)).edgeSet.ncard : ℝ) ≤
            targetEdgeBound h k (Fintype.card V - 1) := by
          have hsub := h_ind_step (G.induce ({x}ᶜ : Set V)) (by rw [hcard_c]; omega)
            (hpl.induce _) (free_induce G hfree _)
          rwa [hcard_c] at hsub
        rw [← hn]
        exact ncard_edgeSet_le_targetEdgeBound_of_low_deg hh1 hk2 hx hIH_x
      · push Not at hlow
        have hmin : ∀ v : V, h + 1 ≤ G.degree v := fun v ↦ by
          have hv := hlow v
          split_ifs at hv <;> omega
        by_cases hhigh : ∃ x : V, h + k + 1 ≤ G.degree x
        · obtain ⟨x, hx⟩ := hhigh
          have hx_mem : x ∈ closedNeighFinset G x :=
            (mem_closedNeighFinset G).mpr (Or.inl rfl)
          have hS_pos : 1 ≤ (closedNeighFinset G x).card :=
            Finset.card_pos.mpr ⟨x, hx_mem⟩
          have hS_card : (closedNeighFinset G x).card = G.degree x + 1 :=
            card_closedNeighFinset G x
          have hcard_c :
              Fintype.card ↥((closedNeighFinset G x : Set V)ᶜ) =
                Fintype.card V - (G.degree x + 1) := by
            rw [← Nat.card_eq_fintype_card, natCard_compl_finset, hS_card]
          have hIH_x :
              ((G.induce ((closedNeighFinset G x : Finset V) : Set V)ᶜ).edgeSet.ncard : ℝ) ≤
                targetEdgeBound h k (Fintype.card V - (G.degree x + 1)) := by
            have hsub := h_ind_step (G.induce ((closedNeighFinset G x : Finset V) : Set V)ᶜ)
              (by rw [hcard_c]; omega) (hpl.induce _) (free_induce G hfree _)
            rwa [hcard_c] at hsub
          rw [← hn]
          exact ncard_edgeSet_le_targetEdgeBound_of_high_deg hh1 hh2 hk2 hk5 hpl hfree hmin hx
            hIH_x
        · push Not at hhigh
          have hmax : ∀ v : V, G.degree v ≤ h + k := fun v ↦ by
            have hv := hhigh v
            omega
          by_cases hsum4 : h + k ≤ 4
          · rw [← hn]
            exact ncard_edgeSet_le_targetEdgeBound_of_sum_le_four hh2 hk5 hsum4 hmax
          · have hmin3 : ∀ v : V, 3 ≤ G.degree v := fun v ↦ by
              have hv := hlow v
              split_ifs at hv <;> omega
            by_cases hsum5 : h + k = 5
            · have hIH5 : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
                  Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
                  (quasiDoubleStar h k).Free H →
                  (H.edgeSet.ncard : ℝ) ≤ (15 / 7 : ℝ) * (Fintype.card W : ℝ) := by
                intro W _ H hlt hHpl hHfree
                have hbd := h_ind_step H hlt hHpl hHfree
                rw [targetEdgeBound_def, ite_eq_left_iff.mpr (by omega)] at hbd
                have hcoef : (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) =
                    (15 / 7 : ℝ) := by
                  have h1 : ((h + k : ℕ) : ℝ) = 5 := by exact_mod_cast hsum5
                  have h2 : ((h + k + 2 : ℕ) : ℝ) = 7 := by
                    exact_mod_cast (by omega : h + k + 2 = 7)
                  rw [h1, h2]
                  norm_num
                rwa [hcoef] at hbd
              have hmax5 : ∀ v : V, G.degree v ≤ 5 := fun v ↦ by have := hmax v; omega
              have hres := ncard_edgeSet_le_of_sum_eq_five hh1 hh2 hsum5 hpl hfree hmin3 hmax5 hIH5
              rw [← hn, targetEdgeBound_def, ite_eq_left_iff.mpr (by omega)]
              have h1 : ((h + k : ℕ) : ℝ) = 5 := by exact_mod_cast hsum5
              have h2 : ((h + k + 2 : ℕ) : ℝ) = 7 := by
                exact_mod_cast (by omega : h + k + 2 = 7)
              rw [h1, h2]
              linarith
            · by_cases hsum6 : h + k = 6
              · have hIH6 : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
                    Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
                    (quasiDoubleStar h k).Free H →
                    (H.edgeSet.ncard : ℝ) ≤ (5 / 2 : ℝ) * (Fintype.card W : ℝ) := by
                  intro W _ H hlt hHpl hHfree
                  have hbd := h_ind_step H hlt hHpl hHfree
                  rw [targetEdgeBound_def, ite_eq_right_iff.mpr (by omega),
                    ite_eq_left_iff.mpr (fun hn6 ↦ absurd hsum6 hn6)] at hbd
                  exact hbd
                have hmax6 : ∀ v : V, G.degree v ≤ 6 := fun v ↦ by have := hmax v; omega
                have hres :=
                  ncard_edgeSet_le_of_sum_eq_six hh1 hh2 hsum6 hpl hfree hmin3 hmax6 hIH6
                rw [← hn, targetEdgeBound_def, ite_eq_right_iff.mpr (by omega),
                  ite_eq_left_iff.mpr (fun hn6 ↦ absurd hsum6 hn6)]
                exact hres
              · obtain rfl : h = 2 := by omega
                obtain rfl : k = 5 := by omega
                have hIH7 : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
                    Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
                    (quasiDoubleStar 2 5).Free H →
                    (H.edgeSet.ncard : ℝ) ≤ (17 / 6 : ℝ) * (Fintype.card W : ℝ) := by
                  intro W _ H hlt hHpl hHfree
                  have hbd := h_ind_step H hlt hHpl hHfree
                  rw [targetEdgeBound_def, ite_eq_right_iff.mpr (by omega),
                    ite_eq_right_iff.mpr (by omega)] at hbd
                  exact hbd
                have hmax7 : ∀ v : V, G.degree v ≤ 7 := fun v ↦ by have := hmax v; omega
                have hres := ncard_edgeSet_le_of_two_five hpl hfree hmin3 hmax7 hIH7
                rw [← hn, targetEdgeBound_def, ite_eq_right_iff.mpr (by omega),
                  ite_eq_right_iff.mpr (by omega)]
                exact hres

/-- Every finite topologically planar $W_{h,k}$-free simple graph (`1 ≤ h ≤ 2 ≤ k ≤ 5`) satisfies
`e(G) ≤ targetEdgeBound h k |V|`. -/
theorem ncard_edgeSet_le_targetEdgeBound {V : Type u} [Fintype V] {G : SimpleGraph V}
    {h k : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G) :
    (G.edgeSet.ncard : ℝ) ≤ targetEdgeBound h k (Fintype.card V) :=
  ncard_edgeSet_le_targetEdgeBound_aux hh1 hh2 hk2 hk5 (Fintype.card V) G rfl hpl hfree

/-- General upper bound `ex_P(n, W_{h,k}) ≤ targetEdgeBound h k n` for `1 ≤ h ≤ 2 ≤ k ≤ 5`. -/
theorem planarExtremalNumber_le_targetEdgeBound {h k n : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) ≤ targetEdgeBound h k n := by
  have hnonneg : 0 ≤ targetEdgeBound h k n := by
    rw [targetEdgeBound_def]
    split_ifs <;> positivity
  have hnat : planarExtremalNumber n (quasiDoubleStar h k) ≤ ⌊targetEdgeBound h k n⌋₊ := by
    rw [planarExtremalNumber_le_iff]
    intro G hpl hfree
    rw [Nat.le_floor_iff hnonneg]
    have hbd := ncard_edgeSet_le_targetEdgeBound hh1 hh2 hk2 hk5 hpl hfree
    rwa [Fintype.card_fin] at hbd
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hnonneg)

end StrongInduction

section MainTheorem

/-- **Theorem `thm-h+k=6`, part (1)**: for `1 ≤ h ≤ 2 ≤ k ≤ 5` with `h + k ≤ 5`,
`ex_P(n, W_{h,k}) ≤ 3(h + k) / (h + k + 2) * n`, with equality whenever `(h + k + 2) ∣ n`. -/
theorem planarExtremalNumber_quasiDoubleStar_of_sum_le_five {h k n : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hk2 : 2 ≤ k) (hk5 : k ≤ 5) (hsum : h + k ≤ 5) :
    (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) ≤
        (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ) ∧
      ((h + k + 2) ∣ n →
        (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) =
          (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ)) := by
  have hup : (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) ≤
      (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ) := by
    have hbd := planarExtremalNumber_le_targetEdgeBound hh1 hh2 hk2 hk5 (n := n)
    rwa [targetEdgeBound_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hsum hn)] at hbd
  refine ⟨hup, fun hdvd ↦ ?_⟩
  exact le_antisymm hup (le_planarExtremalNumber_of_dvd (by omega) hdvd)

/-- **Theorem `thm-h+k=6`, part (2)** (repaired with `8 ∣ n` on the lower bound): for
`1 ≤ h ≤ 2 ≤ k ≤ 5` with `h + k = 6`, `ex_P(n, W_{h,k}) ≤ (5 / 2) * n`,
`(9 / 4) * n ≤ ex_P(n, W_{h,k})` whenever `8 ∣ n`, and equality `ex_P(n, W_{1,5}) = (5 / 2) * n`
holds whenever `12 ∣ n`. -/
theorem planarExtremalNumber_quasiDoubleStar_of_sum_eq_six {h k n : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hk2 : 2 ≤ k) (hk5 : k ≤ 5) (hsum : h + k = 6) :
    (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) ≤ (5 / 2 : ℝ) * (n : ℝ) ∧
      (8 ∣ n → (9 / 4 : ℝ) * (n : ℝ) ≤ (planarExtremalNumber n (quasiDoubleStar h k) : ℝ)) ∧
      (h = 1 → k = 5 → 12 ∣ n →
        (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) = (5 / 2 : ℝ) * (n : ℝ)) := by
  have hup : (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) ≤ (5 / 2 : ℝ) * (n : ℝ) := by
    have hbd := planarExtremalNumber_le_targetEdgeBound hh1 hh2 hk2 hk5 (n := n)
    rwa [targetEdgeBound_def, ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hsum hn)] at hbd
  refine ⟨hup, fun hdvd8 ↦ nine_div_four_mul_le_planarExtremalNumber_of_eight_dvd hsum hdvd8,
    fun hh_eq hk_eq hdvd12 ↦ ?_⟩
  subst hh_eq hk_eq
  exact le_antisymm hup (five_div_two_mul_le_planarExtremalNumber_of_twelve_dvd hdvd12)

/-- **Theorem `thm-h+k=6`, part (3)** (repaired with `12 ∣ n` on the lower bound):
`ex_P(n, W_{2,5}) ≤ (17 / 6) * n`, and `(5 / 2) * n ≤ ex_P(n, W_{2,5})` whenever `12 ∣ n`. -/
theorem planarExtremalNumber_quasiDoubleStar_two_five (n : ℕ) :
    (planarExtremalNumber n (quasiDoubleStar 2 5) : ℝ) ≤ (17 / 6 : ℝ) * (n : ℝ) ∧
      (12 ∣ n → (5 / 2 : ℝ) * (n : ℝ) ≤ (planarExtremalNumber n (quasiDoubleStar 2 5) : ℝ)) := by
  have hup : (planarExtremalNumber n (quasiDoubleStar 2 5) : ℝ) ≤ (17 / 6 : ℝ) * (n : ℝ) := by
    have hbd := planarExtremalNumber_le_targetEdgeBound (h := 2) (k := 5) (n := n)
      (by omega) (by omega) (by omega) (by omega)
    rwa [targetEdgeBound_def, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)] at hbd
  exact ⟨hup, fun hdvd12 ↦ five_div_two_mul_le_planarExtremalNumber_of_twelve_dvd hdvd12⟩

/-- **Main Theorem (`thm-h+k=6`)**: complete planar Turán characterization for quasi-double stars
`W_{h,k}` with `1 ≤ h ≤ 2 ≤ k ≤ 5` (with the repaired divisibility conditions `8 ∣ n` and `12 ∣ n`
on the lower bounds of parts (2)–(3)). -/
theorem thm_planarExtremalNumber_quasiDoubleStar {h k n : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    (h + k ≤ 5 →
      (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) ≤
          (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ) ∧
        ((h + k + 2) ∣ n →
          (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) =
            (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ))) ∧
    (h + k = 6 →
      (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) ≤ (5 / 2 : ℝ) * (n : ℝ) ∧
        (8 ∣ n → (9 / 4 : ℝ) * (n : ℝ) ≤ (planarExtremalNumber n (quasiDoubleStar h k) : ℝ)) ∧
        (h = 1 → k = 5 → 12 ∣ n →
          (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) = (5 / 2 : ℝ) * (n : ℝ))) ∧
    (h = 2 → k = 5 →
      (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) ≤ (17 / 6 : ℝ) * (n : ℝ) ∧
        (12 ∣ n → (5 / 2 : ℝ) * (n : ℝ) ≤ (planarExtremalNumber n (quasiDoubleStar h k) : ℝ))) :=
  ⟨fun h5 ↦ planarExtremalNumber_quasiDoubleStar_of_sum_le_five hh1 hh2 hk2 hk5 h5,
   fun h6 ↦ planarExtremalNumber_quasiDoubleStar_of_sum_eq_six hh1 hh2 hk2 hk5 h6,
   fun hh_eq hk_eq ↦ by
     subst hh_eq hk_eq
     exact planarExtremalNumber_quasiDoubleStar_two_five n⟩

/-- **Main Theorem (`thm-h+k=6`) on `SimpleGraph.caterpillarGraph ![h, 0, k]`**: exact restatement
on the canonical `PaperLib` parameterized caterpillar carrier. -/
theorem thm_planarExtremalNumber_caterpillarGraph {h k n : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    (h + k ≤ 5 →
      (planarExtremalNumber n (SimpleGraph.caterpillarGraph ![h, 0, k]) : ℝ) ≤
          (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ) ∧
        ((h + k + 2) ∣ n →
          (planarExtremalNumber n (SimpleGraph.caterpillarGraph ![h, 0, k]) : ℝ) =
            (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ))) ∧
    (h + k = 6 →
      (planarExtremalNumber n (SimpleGraph.caterpillarGraph ![h, 0, k]) : ℝ) ≤
          (5 / 2 : ℝ) * (n : ℝ) ∧
        (8 ∣ n →
          (9 / 4 : ℝ) * (n : ℝ) ≤
            (planarExtremalNumber n (SimpleGraph.caterpillarGraph ![h, 0, k]) : ℝ)) ∧
        (h = 1 → k = 5 → 12 ∣ n →
          (planarExtremalNumber n (SimpleGraph.caterpillarGraph ![h, 0, k]) : ℝ) =
            (5 / 2 : ℝ) * (n : ℝ))) ∧
    (h = 2 → k = 5 →
      (planarExtremalNumber n (SimpleGraph.caterpillarGraph ![h, 0, k]) : ℝ) ≤
          (17 / 6 : ℝ) * (n : ℝ) ∧
        (12 ∣ n →
          (5 / 2 : ℝ) * (n : ℝ) ≤
            (planarExtremalNumber n (SimpleGraph.caterpillarGraph ![h, 0, k]) : ℝ))) := by
  rw [← planarExtremalNumber_quasiDoubleStar_eq_caterpillarGraph]
  exact thm_planarExtremalNumber_quasiDoubleStar hh1 hh2 hk2 hk5

end MainTheorem

section NonVacuityAndErrata

/-- Joint non-vacuity and extremal attainment witnesses on genuine nontrivial planar graphs:
1. `fanTriangulation 7` is topologically planar, $W_{2,3}$-free, and has `15 = (15 / 7) * 7` edges.
2. `fanTriangulation 8` is topologically planar, $W_{2,4}$-free, and has `18 = (9 / 4) * 8` edges.
3. `icosahedronGraph` is topologically planar, $W_{1,5}$-free and $W_{2,5}$-free, and has
   `30 = (5 / 2) * 12` edges, attaining `ex_P(12, W_{1,5}) = 30`. -/
theorem exists_nontrivial_planar_quasiDoubleStar_witnesses :
    ((fanTriangulation 7).IsTopologicallyPlanar ∧
      (quasiDoubleStar 2 3).Free (fanTriangulation 7) ∧
      (fanTriangulation 7).edgeSet.ncard = 15 ∧
      planarExtremalNumber 7 (quasiDoubleStar 2 3) = 15) ∧
    ((fanTriangulation 8).IsTopologicallyPlanar ∧
      (quasiDoubleStar 2 4).Free (fanTriangulation 8) ∧
      (fanTriangulation 8).edgeSet.ncard = 18) ∧
    (icosahedronGraph.IsTopologicallyPlanar ∧
      (quasiDoubleStar 1 5).Free icosahedronGraph ∧
      (quasiDoubleStar 2 5).Free icosahedronGraph ∧
      icosahedronGraph.edgeSet.ncard = 30 ∧
      planarExtremalNumber 12 (quasiDoubleStar 1 5) = 30) := by
  have h7_pl := isTopologicallyPlanar_fanTriangulation 7
  have h7_free := free_fanTriangulation_quasiDoubleStar 2 3
  have h7_edges := ncard_edgeSet_fanTriangulation (m := 7) (by omega)
  have h7_ex : planarExtremalNumber 7 (quasiDoubleStar 2 3) = 15 := by
    have h := (planarExtremalNumber_quasiDoubleStar_of_sum_le_five (h := 2) (k := 3) (n := 7)
      (by omega) (by omega) (by omega) (by omega) (by omega)).2 (dvd_refl 7)
    have h_r : (planarExtremalNumber 7 (quasiDoubleStar 2 3) : ℝ) = 15 := by
      rw [h]
      norm_num
    exact_mod_cast h_r
  have h8_pl := isTopologicallyPlanar_fanTriangulation 8
  have h8_free := free_fanTriangulation_quasiDoubleStar 2 4
  have h8_edges := ncard_edgeSet_fanTriangulation (m := 8) (by omega)
  have h12_pl := isTopologicallyPlanar_icosahedronGraph
  have h12_free15 := free_icosahedronGraph_quasiDoubleStar 1
  have h12_free25 := free_icosahedronGraph_quasiDoubleStar 2
  have h12_edges := ncard_edgeSet_icosahedronGraph
  have h12_ex : planarExtremalNumber 12 (quasiDoubleStar 1 5) = 30 := by
    have h := (planarExtremalNumber_quasiDoubleStar_of_sum_eq_six (h := 1) (k := 5) (n := 12)
      (by omega) (by omega) (by omega) (by omega) (by omega)).2.2 rfl rfl (dvd_refl 12)
    have h_r : (planarExtremalNumber 12 (quasiDoubleStar 1 5) : ℝ) = 30 := by
      rw [h]
      norm_num
    exact_mod_cast h_r
  exact ⟨⟨h7_pl, h7_free, h7_edges, h7_ex⟩, ⟨h8_pl, h8_free, h8_edges⟩,
    ⟨h12_pl, h12_free15, h12_free25, h12_edges, h12_ex⟩⟩

/-- **Erratum counterexample for Theorem `thm-h+k=6` part (2) (`W_{2,4}` at `n = 7`)**: without
divisibility `8 ∣ n`, `ex_P(7, W_{2,4}) ≤ 3 * 7 - 6 = 15 < (9 / 4) * 7`. -/
theorem erratum_thm_h_add_k_eq_six_part2_counterexample :
    (planarExtremalNumber 7 (quasiDoubleStar 2 4) : ℝ) < (9 / 4 : ℝ) * (7 : ℝ) := by
  have hle := planarExtremalNumber_le_three_mul_sub_six (n := 7) (by omega) (quasiDoubleStar 2 4)
  have hle_r : (planarExtremalNumber 7 (quasiDoubleStar 2 4) : ℝ) ≤ 15 := by
    exact_mod_cast (by omega : planarExtremalNumber 7 (quasiDoubleStar 2 4) ≤ 15)
  linarith

/-- **Erratum counterexample for Theorem `thm-h+k=6` part (2) (`W_{1,5}` at `n = 7`)**: without
divisibility `8 ∣ n`, `ex_P(7, W_{1,5}) ≤ 3 * 7 - 6 = 15 < (9 / 4) * 7`. -/
theorem erratum_thm_h_add_k_eq_six_part2_one_five_counterexample :
    (planarExtremalNumber 7 (quasiDoubleStar 1 5) : ℝ) < (9 / 4 : ℝ) * (7 : ℝ) := by
  have hle := planarExtremalNumber_le_three_mul_sub_six (n := 7) (by omega) (quasiDoubleStar 1 5)
  have hle_r : (planarExtremalNumber 7 (quasiDoubleStar 1 5) : ℝ) ≤ 15 := by
    exact_mod_cast (by omega : planarExtremalNumber 7 (quasiDoubleStar 1 5) ≤ 15)
  linarith

/-- **Erratum counterexample for Theorem `thm-h+k=6` part (3) (`W_{2,5}` at `n = 11`)**: without
divisibility `12 ∣ n`, `ex_P(11, W_{2,5}) ≤ 3 * 11 - 6 = 27 < (5 / 2) * 11`. -/
theorem erratum_thm_h_add_k_eq_six_part3_counterexample :
    (planarExtremalNumber 11 (quasiDoubleStar 2 5) : ℝ) < (5 / 2 : ℝ) * (11 : ℝ) := by
  have hle := planarExtremalNumber_le_three_mul_sub_six (n := 11) (by omega) (quasiDoubleStar 2 5)
  have hle_r : (planarExtremalNumber 11 (quasiDoubleStar 2 5) : ℝ) ≤ 27 := by
    exact_mod_cast (by omega : planarExtremalNumber 11 (quasiDoubleStar 2 5) ≤ 27)
  linarith

/-- **Erratum counterexample for Lemma `C-edge` (`quasi-DS-submit.tex:217-218`)**: taking `G = K_2`
on `n = 2` vertices, `C = V(G)`, and `τ = 0 < 3`, `C` is a connected component with `|C| = 2 ≤ 6/3`
and `e(G - C) = 0 ≤ 0 * (n - |C|)`, yet `e(G) = 1 > 0 = τ * n`. -/
theorem erratum_lemma_c_edge_counterexample :
    let G : SimpleGraph (Fin 2) := completeGraph (Fin 2)
    let C : Finset (Fin 2) := Finset.univ
    G.IsTopologicallyPlanar ∧
      (∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) ∧
      (G.induce (C : Set (Fin 2))).Connected ∧
      ((G.induce ((C : Set (Fin 2))ᶜ)).edgeSet.ncard : ℝ) ≤
        (0 : ℝ) * ((Fintype.card (Fin 2) - C.card : ℕ) : ℝ) ∧
      (C.card : ℝ) ≤ 6 / (3 - (0 : ℝ)) ∧
      ¬ ((G.edgeSet.ncard : ℝ) ≤ (0 : ℝ) * (Fintype.card (Fin 2) : ℝ)) := by
  intro G C
  have hle : G ≤ fanTriangulation 2 := by
    intro u v huv
    rw [fanTriangulation_adj_iff]
    left
    have hu : u.val < 2 := u.isLt
    have hv : v.val < 2 := v.isLt
    have hne : u.val ≠ v.val := Fin.val_ne_of_ne huv
    omega
  have hpl : G.IsTopologicallyPlanar := (isTopologicallyPlanar_fanTriangulation 2).mono hle
  have hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C := fun _ _ v _ ↦ Finset.mem_univ v
  have hconn : (G.induce (C : Set (Fin 2))).Connected := by
    refine @Connected.mk _ (G.induce (C : Set (Fin 2))) (fun u v ↦ ?_) ⟨⟨0, Finset.mem_univ 0⟩⟩
    by_cases heq : u = v
    · rw [heq]
    · exact Adj.reachable (fun hval ↦ heq (Subtype.ext hval))
  have hempty_compl : ((G.induce ((C : Set (Fin 2))ᶜ)).edgeSet.ncard : ℝ) ≤
      (0 : ℝ) * ((Fintype.card (Fin 2) - C.card : ℕ) : ℝ) := by
    have hem : ((C : Set (Fin 2))ᶜ) = ∅ := by ext x; simp [C]
    have h0 : (G.induce ((C : Set (Fin 2))ᶜ)).edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      exact False.elim (by simpa [C] using a.2)
    rw [h0, Set.ncard_empty]
    simp
  have hCbd : (C.card : ℝ) ≤ 6 / (3 - (0 : ℝ)) := by
    norm_num [C]
  have hnot : ¬ ((G.edgeSet.ncard : ℝ) ≤ (0 : ℝ) * (Fintype.card (Fin 2) : ℝ)) := by
    have h01 : s((0 : Fin 2), (1 : Fin 2)) ∈ G.edgeSet := by simp [G]
    have hpos : 0 < G.edgeSet.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨_, h01⟩
    have hpos_r : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by exact_mod_cast hpos
    linarith
  exact ⟨hpl, hclosed, hconn, hempty_compl, hCbd, hnot⟩

end NonVacuityAndErrata

end Papers.arxiv_2507_11860
