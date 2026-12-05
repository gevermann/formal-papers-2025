module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.NPHardnessStruct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Genericity of the RGCN Brick-Wall Gadget (Section 4.2)

This module proves `rgcnMain_isGeneric`: for every graph `G` with `2 ≤ G.distinctVertices.length`,
`rgcnMainReebGraph G k` is strictly generic (injective integer heights, `deg ∈ {1, 3}`,
`downDeg ≤ 2`, `upDeg ≤ 2`).

## Main results

* `rgcnMain_isGeneric`: `H(G)` is a generic Reeb graph whenever `2 ≤ G.distinctVertices.length`.
-/

open Cslib.Complexity

namespace Papers.arxiv_2504_21329

public section

/-- Helper: count of `downNeighbors` / `upNeighbors` from an exact `ℕ`-valued neighbor set. -/
private theorem ncard_subtype_of_val_eq_empty {G : Cslib.Complexity.Graph} (k : ℕ)
    (S : Set {w // w ∈ (rgcnMainInstance G k).graph.vertices})
    (h : ∀ w, w ∉ S) : S.ncard = 0 := by
  have he : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  rw [he, Set.ncard_empty]

private theorem ncard_subtype_of_val_eq_singleton {G : Cslib.Complexity.Graph} (k : ℕ)
    (S : Set {w // w ∈ (rgcnMainInstance G k).graph.vertices})
    (a : ℕ) (ha : a ∈ rgcnVertices G) (h : ∀ w, w ∈ S ↔ w.val = a) : S.ncard = 1 := by
  have he : S = {⟨a, ha⟩} := by
    ext w; rw [h w, Set.mem_singleton_iff, Subtype.ext_iff]
  rw [he, Set.ncard_singleton]

private theorem ncard_subtype_of_val_eq_pair {G : Cslib.Complexity.Graph} (k : ℕ)
    (S : Set {w // w ∈ (rgcnMainInstance G k).graph.vertices})
    (a b : ℕ) (ha : a ∈ rgcnVertices G) (hb : b ∈ rgcnVertices G) (hne : a ≠ b)
    (h : ∀ w, w ∈ S ↔ w.val = a ∨ w.val = b) : S.ncard = 2 := by
  have he : S = {⟨a, ha⟩, ⟨b, hb⟩} := by
    ext w; rw [h w, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff]
  rw [he, Set.ncard_pair (fun hEq ↦ hne (congrArg Subtype.val hEq))]

/-- Helper: if `idBotWallTop n r u c = idBotWall n r' s' u' c'`, extract exact coordinates. -/
private theorem eq_of_idBotWallTop_eq {n r u c r' s' u' c' : ℕ}
    (hu : u < n) (hc : c < rgcnC n) (hs' : s' < 2) (hu' : u' < n) (hc' : c' < rgcnC n)
    (h : idBotWallTop n r u c = idBotWall n r' s' u' c') :
    r = r' ∧ u = u' ∧ c = c' ∧
    ((c + 1 < rgcnC n ∧ s' = 1) ∨ (c + 1 = rgcnC n ∧ s' = 0)) := by
  simp only [idBotWallTop_eq] at h
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := idBotWall_inj (by omega) hu hc hs' hu' hc' h
    exact ⟨rfl, rfl, rfl, Or.inl ⟨hc1, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := idBotWall_inj (by omega) hu hc hs' hu' hc' h
    exact ⟨rfl, rfl, rfl, Or.inr ⟨by omega, rfl⟩⟩

private theorem eq_of_idBotWallBot_eq {n r u c r' s' u' c' : ℕ}
    (hn : 2 ≤ n) (hu : u < n) (hc : c < rgcnC n) (hs' : s' < 2) (hu' : u' < n) (hc' : c' < rgcnC n)
    (h : idBotWallBot n r u c = idBotWall n r' s' u' c') :
    r = r' ∧ u = u' ∧ c = c' ∧
    ((c = 0 ∧ s' = 1) ∨ (0 < c ∧ s' = 0)) := by
  have hC4 := (rgcn_params_pos hn).2.2.1
  simp only [idBotWallBot_eq] at h
  split_ifs at h with hc0
  · obtain ⟨rfl, rfl, rfl, hce⟩ := idBotWall_inj (by omega) hu (by omega) hs' hu' hc' h
    exact ⟨rfl, rfl, by omega, Or.inl ⟨hc0, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := idBotWall_inj (by omega) hu hc hs' hu' hc' h
    exact ⟨rfl, rfl, rfl, Or.inr ⟨by omega, rfl⟩⟩

private theorem eq_of_idTopWallTop_eq {n r u c r' s' u' c' : ℕ}
    (hu : u < n) (hc : c < rgcnC n) (hs' : s' < 2) (hu' : u' < n) (hc' : c' < rgcnC n)
    (h : idTopWallTop n r u c = idTopWall n r' s' u' c') :
    r = r' ∧ u = u' ∧ c = c' ∧
    ((c + 1 < rgcnC n ∧ s' = 1) ∨ (c + 1 = rgcnC n ∧ s' = 0)) := by
  simp only [idTopWallTop_eq] at h
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := idTopWall_inj (by omega) hu hc hs' hu' hc' h
    exact ⟨rfl, rfl, rfl, Or.inl ⟨hc1, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := idTopWall_inj (by omega) hu hc hs' hu' hc' h
    exact ⟨rfl, rfl, rfl, Or.inr ⟨by omega, rfl⟩⟩

private theorem eq_of_idTopWallBot_eq {n r u c r' s' u' c' : ℕ}
    (hn : 2 ≤ n) (hu : u < n) (hc : c < rgcnC n) (hs' : s' < 2) (hu' : u' < n) (hc' : c' < rgcnC n)
    (h : idTopWallBot n r u c = idTopWall n r' s' u' c') :
    r = r' ∧ u = u' ∧ c = c' ∧
    ((c = 0 ∧ s' = 1) ∨ (0 < c ∧ s' = 0)) := by
  have hC4 := (rgcn_params_pos hn).2.2.1
  simp only [idTopWallBot_eq] at h
  split_ifs at h with hc0
  · obtain ⟨rfl, rfl, rfl, hce⟩ := idTopWall_inj (by omega) hu (by omega) hs' hu' hc' h
    exact ⟨rfl, rfl, by omega, Or.inl ⟨hc0, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := idTopWall_inj (by omega) hu hc hs' hu' hc' h
    exact ⟨rfl, rfl, rfl, Or.inr ⟨by omega, rfl⟩⟩

private theorem botWallBot_bd {n r u c w : ℕ} (h : w = idBotWallBot n r u c)
    (hn : 2 ≤ n) (hr : r < rgcnR n) (hu : u < n) (hc : c < rgcnC n) :
    rgcnBotWallBase n ≤ w ∧ w < rgcnPortBase n := h ▸ idBotWallBot_bounds hn hr hu hc

private theorem botWall_bd {n r s u c w : ℕ} (h : w = idBotWall n r s u c)
    (hr : r < rgcnR n) (hs : s < 2) (hu : u < n) (hc : c < rgcnC n) :
    rgcnBotWallBase n ≤ w ∧ w < rgcnPortBase n := h ▸ idBotWall_bounds hr hs hu hc

private theorem botWallTop_bd {n r u c w : ℕ} (h : w = idBotWallTop n r u c)
    (hr : r < rgcnR n) (hu : u < n) (hc : c < rgcnC n) :
    rgcnBotWallBase n ≤ w ∧ w < rgcnPortBase n := h ▸ idBotWallTop_bounds hr hu hc

private theorem topWallBot_bd {n r u c w : ℕ} (h : w = idTopWallBot n r u c)
    (hn : 2 ≤ n) (hr : r < rgcnR n) (hu : u < n) (hc : c < rgcnC n) :
    rgcnTopWallBase n ≤ w ∧ w < rgcnTopLeafBase n := h ▸ idTopWallBot_bounds hn hr hu hc

private theorem topWall_bd {n r s u c w : ℕ} (h : w = idTopWall n r s u c)
    (hr : r < rgcnR n) (hs : s < 2) (hu : u < n) (hc : c < rgcnC n) :
    rgcnTopWallBase n ≤ w ∧ w < rgcnTopLeafBase n := h ▸ idTopWall_bounds hr hs hu hc

private theorem topWallTop_bd {n r u c w : ℕ} (h : w = idTopWallTop n r u c)
    (hr : r < rgcnR n) (hu : u < n) (hc : c < rgcnC n) :
    rgcnTopWallBase n ≤ w ∧ w < rgcnTopLeafBase n := h ▸ idTopWallTop_bounds hr hu hc

private theorem port_bd {n u v w : ℕ} (h : w = idPort n u v) (hu : u < n) (hv : v < n) :
    rgcnPortBase n ≤ w ∧ w < rgcnTopWallBase n := h ▸ idPort_bounds hu hv

/-- **Genericity of the brick-wall gadget `H(G)`**: whenever `2 ≤ G.distinctVertices.length`,
`rgcnMainReebGraph G k` is strictly generic (injective integer heights, every vertex has
`deg ∈ {1, 3}`, `downDeg ≤ 2`, `upDeg ≤ 2`). -/
theorem rgcnMain_isGeneric {G : Cslib.Complexity.Graph} (hn : 2 ≤ G.distinctVertices.length)
    (k : ℕ) : (rgcnMainReebGraph G k).IsGeneric := by
  have ⟨hW1, hWnC, hC4, hR1⟩ := rgcn_params_pos hn
  have ⟨hbo1, hbo2, hbo3⟩ := rgcn_band_order G.distinctVertices.length
  let RG := rgcnMainReebGraph G k
  have hdeg_of_dn_up : ∀ v, (RG.downDeg v = 0 ∧ RG.upDeg v = 1) ∨
      (RG.downDeg v = 1 ∧ RG.upDeg v = 0) ∨
      (RG.downDeg v = 1 ∧ RG.upDeg v = 2) ∨
      (RG.downDeg v = 2 ∧ RG.upDeg v = 1) →
      (RG.deg v = 1 ∨ RG.deg v = 3) ∧ (RG.downDeg v ≤ 2 ∧ RG.upDeg v ≤ 2) := by
    intro v h
    have hsum := RG.downDeg_add_upDeg v
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hall : ∀ v : {w // w ∈ (rgcnMainInstance G k).graph.vertices},
      (RG.downDeg v = 0 ∧ RG.upDeg v = 1) ∨ (RG.downDeg v = 1 ∧ RG.upDeg v = 0) ∨
      (RG.downDeg v = 1 ∧ RG.upDeg v = 2) ∨ (RG.downDeg v = 2 ∧ RG.upDeg v = 1) := by
    intro v
    rcases mem_rgcnVertices_cases hn v.2 with
      ⟨u, hu, c, hc, hv⟩ | ⟨r, hr, s, hs, u, hu, c, hc, hact, hv⟩ |
      ⟨u, hu, w0, hw0, hadj, hv⟩ | ⟨r, hr, s, hs, u, hu, c, hc, hact, hv⟩ |
      ⟨u, hu, c, hc, hv⟩
    · -- Case 1: `v = idBotLeaf n u c` (`downDeg = 0`, `upDeg = 1`).
      left
      have hdn : RG.downDeg v = 0 := by
        rw [ReebGraph.downDeg_eq_ncard]
        refine ncard_subtype_of_val_eq_empty k _ fun x hx ↦ ?_
        rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff] at hx
        have hv_lt := idBotLeaf_lt hu hc
        rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
          ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
          ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
          ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
        · have := (botWallBot_bd hb hn (by omega) hu' hc').1; omega
        · rcases h with ⟨_, _, _, hb⟩; have := (botWall_bd hb hr' (by omega) hu' hc').1; omega
        · rcases h with ⟨_, _, hb⟩; have := (botWall_bd hb hr' (by omega) hu' hc').1; omega
        · have := (botWallBot_bd hb hn (by omega) hu' hc').1; omega
        · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hb⟩⟩
          · have := (port_bd hb hu' (by omega)).1; omega
          · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
        · rcases h with ⟨_, _, hb⟩
          have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
        · have := (port_bd hb hv' hu').1; omega
        · rcases h with ⟨_, _, _, hb⟩; have := (topWall_bd hb hr' (by omega) hu' hc').1; omega
        · rcases h with ⟨_, _, hb⟩; have := (topWall_bd hb hr' (by omega) hu' hc').1; omega
        · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
        · have := idTopLeaf_ge (n := G.distinctVertices.length) (u :=
          u') (c := c'); omega
      have hup : RG.upDeg v = 1 := by
        rw [ReebGraph.upDeg_eq_ncard]
        refine ncard_subtype_of_val_eq_singleton k _ (idBotWallBot G.distinctVertices.length 0 u c)
          (idBotWallBot_mem_rgcnVertices G hn (by omega) hu hc) fun x ↦ ?_
        rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
        have hv_lt := idBotLeaf_lt hu hc
        constructor
        · intro hx
          rcases hx with ⟨u', hu', c', hc', ha, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
            ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
            ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
            ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
          · obtain ⟨rfl, rfl⟩ := idBotLeaf_inj hc hc' ha; exact hb
          · rcases h with ⟨_, _, ha, _⟩; have := (botWall_bd ha hr' (by omega) hu' hc').1; omega
          · rcases h with ⟨hc1', ha, _⟩; have := (botWall_bd ha hr' (by omega) hu' hc1').1; omega
          · have := (botWallTop_bd ha (by omega) hu' hc').1; omega
          · rcases h with ⟨_, _, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
            · have := (botWallTop_bd ha (by omega) hu' hc').1; omega
            · have := (port_bd ha hu' (by omega)).1; omega
          · rcases h with ⟨_, ha, _⟩
            have := (botWallTop_bd ha (by omega) hu' hc').1; omega
          · have := (port_bd ha hu' hv').1; omega
          · rcases h with ⟨_, _, ha, _⟩; have := (topWall_bd ha hr' (by omega) hu' hc').1; omega
          · rcases h with ⟨hc1', ha, _⟩; have := (topWall_bd ha hr' (by omega) hu' hc1').1; omega
          · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
          · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
        · intro hx; left; exact ⟨u, hu, c, hc, rfl, hx⟩
      exact ⟨hdn, hup⟩
    · -- Case 2: `v = idBotWall n r s u c`.
      have hv_bd := idBotWall_bounds hr hs hu hc
      rcases hact with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
      · -- Subcase 2a: `s = 0`, `0 < c` (`downDeg = 1`, `upDeg = 2`).
        right; right; left
        have hdn : RG.downDeg v = 1 := by
          rw [ReebGraph.downDeg_eq_ncard]
          by_cases hr0 : r = 0
          · subst hr0
            refine ncard_subtype_of_val_eq_singleton k _ (idBotLeaf G.distinctVertices.length u c)
              (idBotLeaf_mem_rgcnVertices G hu hc) fun x ↦ ?_
            rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
            constructor
            · intro hx
              rcases hx with ⟨u', hu', c', hc', ha, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
              · obtain ⟨_, rfl, rfl, _⟩ := eq_of_idBotWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                exact ha
              · rcases h with ⟨_, _, _, hb⟩
                obtain ⟨_, hs', _, _⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' hb
                omega
              · rcases h with ⟨_, _, hb⟩
                obtain ⟨_, hs', _, _⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' hb
                omega
              · obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                omega
              · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hb⟩⟩
                · have := (port_bd hb hu' (by omega)).1; omega
                · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
              · rcases h with ⟨_, _, hb⟩
                have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
              · have := (port_bd hb hv' hu').1; omega
              · rcases h with ⟨_, _, _, hb⟩; have :=
                (topWall_bd hb hr' (by omega) hu' hc').1; omega
              · rcases h with ⟨_, _, hb⟩; have := (topWall_bd hb hr' (by omega) hu' hc').1; omega
              · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
              · have := idTopLeaf_ge (n := G.distinctVertices.length) (u :=
                u') (c := c'); omega
            · intro hx; left; refine ⟨u, hu, c, hc, hx, ?_⟩
              simp only [idBotWallBot_eq]; simp [show c ≠ 0 by omega]
          · refine ncard_subtype_of_val_eq_singleton k _
              (idBotWallTop G.distinctVertices.length (r - 1) u c)
              (idBotWallTop_mem_rgcnVertices G hn (by omega) hu hc) fun x ↦ ?_
            rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
            constructor
            · intro hx
              rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
              · obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                omega
              · rcases h with ⟨_, _, _, hb⟩
                obtain ⟨_, hs', _, _⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' hb; omega
              · rcases h with ⟨_, _, hb⟩
                obtain ⟨_, hs', _, _⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' hb; omega
              · obtain ⟨hr', rfl, rfl, _⟩ :=
                eq_of_idBotWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                have : r' = r - 1 := by omega
                subst this; exact ha
              · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hb⟩⟩
                · have := (port_bd hb hu' (by omega)).1; omega
                · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
              · rcases h with ⟨_, _, hb⟩
                have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
              · have := (port_bd hb hv' hu').1; omega
              · rcases h with ⟨_, _, _, hb⟩; have :=
                (topWall_bd hb hr' (by omega) hu' hc').1; omega
              · rcases h with ⟨_, _, hb⟩; have := (topWall_bd hb hr' (by omega) hu' hc').1; omega
              · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
              · have := idTopLeaf_ge (n := G.distinctVertices.length) (u :=
                u') (c := c'); omega
            · intro hx; right; right; left
              refine ⟨r - 1, by omega, u, hu, c, hc, hx, ?_⟩
              have hr1 : r - 1 + 1 = r := by omega
              rw [hr1]; simp only [idBotWallBot_eq]; simp [show c ≠ 0 by omega]
        have hup : RG.upDeg v = 2 := by
          rw [ReebGraph.upDeg_eq_ncard]
          by_cases hc1 : c + 1 < (rgcnC G.distinctVertices.length)
          · refine ncard_subtype_of_val_eq_pair k _ (idBotWall G.distinctVertices.length r 1 u c)
              (idBotWall G.distinctVertices.length r 1 u (c - 1))
              (idBotWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inr ⟨rfl, hc1⟩))
              (idBotWall_mem_rgcnVertices G hr (by omega) hu (by omega) (Or.inr ⟨rfl, by omega⟩))
              (fun hEq ↦ by
                obtain ⟨_, _, _, hce⟩ := idBotWall_inj (by omega) hu hc (by omega) hu (by omega) hEq
                omega) fun x ↦ ?_
            rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
            constructor
            · intro hx
              rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
                ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
              · have := idBotLeaf_lt hu' hc'; omega
              · rcases h with ⟨_, _, ha, hb⟩
                obtain ⟨rfl, _, rfl, rfl⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' ha
                exact Or.inl hb
              · rcases h with ⟨hc1', ha, hb⟩
                obtain ⟨rfl, _, rfl, hce⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc1' ha
                have : c' = c - 1 := by omega
                subst this; exact Or.inr hb
              · obtain ⟨_, _, rfl, hst⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                rcases hst with ⟨_, h0⟩ | ⟨h0, _⟩ <;> omega
              · rcases h with ⟨_, _, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
                · obtain ⟨_, _, rfl, hst⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  rcases hst with ⟨_, h0⟩ | ⟨h0, _⟩ <;> omega
                · have := (port_bd ha hu' (by omega)).1; omega
              · rcases h with ⟨_, ha, _⟩
                obtain ⟨_, _, rfl, hst⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                rcases hst with ⟨_, h0⟩ | ⟨h0, _⟩ <;> omega
              · have := (port_bd ha hu' hv').1; omega
              · rcases h with ⟨_, _, ha, _⟩; have :=
                (topWall_bd ha hr' (by omega) hu' hc').1; omega
              · rcases h with ⟨hc1', ha, _⟩; have :=
                (topWall_bd ha hr' (by omega) hu' hc1').1; omega
              · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
              · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
            · rintro (hx | hx)
              · right; left; exact ⟨r, hr, u, hu, c, hc, Or.inl ⟨hc0, hc1, rfl, hx⟩⟩
              · right; left; refine ⟨r, hr, u, hu, c - 1, by omega, Or.inr ⟨by omega, ?_, hx⟩⟩
                have : c - 1 + 1 = c := by omega
                rw [this]
          · -- `c = C - 1`: `v = idBotWallTop n r u c`, so goes up to `next_up` AND rung `c - 1`.
            have hc_last : c + 1 = (rgcnC G.distinctVertices.length) := by omega
            have hnot_port : ¬ ((rgcnW G.distinctVertices.length) ≤ c ∧
              c < (rgcnW G.distinctVertices.length) + G.distinctVertices.length ∧
                graphAdjIdx G u (c - (rgcnW G.distinctVertices.length)) = true) := by
              intro ⟨_, hlt, _⟩; omega
            by_cases hr_last : r + 1 < (rgcnR G.distinctVertices.length)
            · refine ncard_subtype_of_val_eq_pair k _ (idBotWallBot G.distinctVertices.length (r +
                1) u c)
                (idBotWall G.distinctVertices.length r 1 u (c - 1))
                (idBotWallBot_mem_rgcnVertices G hn hr_last hu hc)
                (idBotWall_mem_rgcnVertices G hr (by omega) hu (by omega) (Or.inr ⟨rfl, by omega⟩))
                (fun hEq ↦ by
                  obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallBot_eq hn hu hc (by omega) hu
                    (by omega) hEq
                  omega) fun x ↦ ?_
              rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
                · have := idBotLeaf_lt hu' hc'; omega
                · rcases h with ⟨_, hc1', ha, _⟩
                  obtain ⟨_, _, _, rfl⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' ha
                  omega
                · rcases h with ⟨hc1', ha, hb⟩
                  obtain ⟨rfl, _, rfl, hce⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc1' ha
                  have : c' = c - 1 := by omega
                  subst this; exact Or.inr hb
                · obtain ⟨rfl, rfl, rfl, _⟩ :=
                  eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  exact Or.inl hb
                · rcases h with ⟨_, _, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
                  · obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                    omega
                  · have := (port_bd ha hu' (by omega)).1; omega
                · rcases h with ⟨_, ha, _⟩
                  obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  omega
                · have := (port_bd ha hu' hv').1; omega
                · rcases h with ⟨_, _, ha, _⟩; have :=
                  (topWall_bd ha hr' (by omega) hu' hc').1; omega
                · rcases h with ⟨hc1', ha, _⟩; have :=
                  (topWall_bd ha hr' (by omega) hu' hc1').1; omega
                · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
                · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
              · rintro (hx | hx)
                · right; right; left; refine ⟨r, by omega, u, hu, c, hc, ?_, hx⟩
                  simp only [idBotWallTop_eq]; simp [hc1]
                · right; left; refine ⟨r, hr, u, hu, c - 1, by omega, Or.inr ⟨by omega, ?_, hx⟩⟩
                  have : c - 1 + 1 = c := by omega
                  rw [this]
            · -- `r = R - 1`, `c = C - 1`: goes up to `idTopWallBot n 0 u c` and rung `c - 1`.
              have hr_eq : r = (rgcnR G.distinctVertices.length) - 1 := by omega
              refine ncard_subtype_of_val_eq_pair k _ (idTopWallBot G.distinctVertices.length 0 u c)
                (idBotWall G.distinctVertices.length r 1 u (c - 1))
                (idTopWallBot_mem_rgcnVertices G hn (by omega) hu hc)
                (idBotWall_mem_rgcnVertices G hr (by omega) hu (by omega) (Or.inr ⟨rfl, by omega⟩))
                (fun hEq ↦ by
                  have h1 := (idTopWallBot_bounds (r := 0) hn (by omega) hu hc).1
                  have h2 := (idBotWall_bounds (s := 1) (c := c - 1) hr (by omega) hu (by omega)).2
                  omega) fun x ↦ ?_
              rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
                · have := idBotLeaf_lt hu' hc'; omega
                · rcases h with ⟨_, hc1', ha, _⟩
                  obtain ⟨_, _, _, rfl⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' ha
                  omega
                · rcases h with ⟨hc1', ha, hb⟩
                  obtain ⟨rfl, _, rfl, hce⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc1' ha
                  have : c' = c - 1 := by omega
                  subst this; exact Or.inr hb
                · obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  omega
                · rcases h with ⟨hW', hcW', hadj', ⟨ha, _⟩ | ⟨ha, _⟩⟩
                  · obtain ⟨_, rfl, rfl, _⟩ :=
                    eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                    exact absurd ⟨hW', hcW', hadj'⟩ hnot_port
                  · have := (port_bd ha hu' (by omega)).1; omega
                · rcases h with ⟨_, ha, hb⟩
                  obtain ⟨_, rfl, rfl, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  exact Or.inl hb
                · have := (port_bd ha hu' hv').1; omega
                · rcases h with ⟨_, _, ha, _⟩; have :=
                  (topWall_bd ha hr' (by omega) hu' hc').1; omega
                · rcases h with ⟨hc1', ha, _⟩; have :=
                  (topWall_bd ha hr' (by omega) hu' hc1').1; omega
                · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
                · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
              · rintro (hx | hx)
                · right; right; right; left
                  refine ⟨u, hu, c, hc, Or.inr ⟨hnot_port, ?_, hx⟩⟩
                  rw [hr_eq]; simp only [idBotWallTop_eq]; simp [hc1]
                · right; left; refine ⟨r, hr, u, hu, c - 1, by omega, Or.inr ⟨by omega, ?_, hx⟩⟩
                  have : c - 1 + 1 = c := by omega
                  rw [this]
        exact ⟨hdn, hup⟩
      · -- Subcase 2b: `s = 1`, `c + 1 < C` (`downDeg = 2`, `upDeg = 1`).
        right; right; right
        have hdn : RG.downDeg v = 2 := by
          rw [ReebGraph.downDeg_eq_ncard]
          by_cases hc0 : c = 0
          · subst hc0
            by_cases hr0 : r = 0
            · subst hr0
              refine ncard_subtype_of_val_eq_pair k _ (idBotLeaf G.distinctVertices.length u 0)
                (idBotWall G.distinctVertices.length 0 0 u 1)
                (idBotLeaf_mem_rgcnVertices G hu hc)
                (idBotWall_mem_rgcnVertices G hr (by omega) hu hc1 (Or.inl ⟨rfl, by omega⟩))
                (fun hEq ↦ by
                  have h1 := idBotLeaf_lt hu hc
                  have h2 := (idBotWall_bounds (s := 0) (c := 1) hr (by omega) hu hc1).1
                  omega) fun x ↦ ?_
              rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', ha, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
                · obtain ⟨_, rfl, rfl, _⟩ := eq_of_idBotWallBot_eq hn hu' hc' (by omega) hu hc
                    hb.symm
                  exact Or.inl ha
                · rcases h with ⟨hc0', _, _, hb⟩
                  obtain ⟨_, _, _, hce⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' hb
                  omega
                · rcases h with ⟨_, ha, hb⟩
                  obtain ⟨rfl, _, rfl, rfl⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' hb
                  exact Or.inr ha
                · obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                  omega
                · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hb⟩⟩
                  · have := (port_bd hb hu' (by omega)).1; omega
                  · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
                · rcases h with ⟨_, _, hb⟩
                  have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
                · have := (port_bd hb hv' hu').1; omega
                · rcases h with ⟨_, _, _, hb⟩; have :=
                  (topWall_bd hb hr' (by omega) hu' hc').1; omega
                · rcases h with ⟨_, _, hb⟩; have :=
                  (topWall_bd hb hr' (by omega) hu' hc').1; omega
                · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
                · have := idTopLeaf_ge (n :=
                  G.distinctVertices.length) (u := u') (c := c'); omega
              · rintro (hx | hx)
                · left; exact ⟨u, hu, 0, hc, hx, rfl⟩
                · right; left; exact ⟨0, hr, u, hu, 0, hc, Or.inr ⟨hc1, hx, rfl⟩⟩
            · refine ncard_subtype_of_val_eq_pair k _ (idBotWallTop G.distinctVertices.length (r -
                1) u 0)
                (idBotWall G.distinctVertices.length r 0 u 1)
                (idBotWallTop_mem_rgcnVertices G hn (by omega) hu hc)
                (idBotWall_mem_rgcnVertices G hr (by omega) hu hc1 (Or.inl ⟨rfl, by omega⟩))
                (fun hEq ↦ by
                  obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallTop_eq hu hc (by omega) hu hc1 hEq
                  omega) fun x ↦ ?_
              rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
                · obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                  omega
                · rcases h with ⟨hc0', _, _, hb⟩
                  obtain ⟨_, _, _, hce⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' hb
                  omega
                · rcases h with ⟨_, ha, hb⟩
                  obtain ⟨rfl, _, rfl, rfl⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' hb
                  exact Or.inr ha
                · obtain ⟨hr', rfl, rfl, _⟩ := eq_of_idBotWallBot_eq hn hu' hc' (by omega) hu hc
                    hb.symm
                  have : r' = r - 1 := by omega
                  subst this; exact Or.inl ha
                · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hb⟩⟩
                  · have := (port_bd hb hu' (by omega)).1; omega
                  · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
                · rcases h with ⟨_, _, hb⟩
                  have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
                · have := (port_bd hb hv' hu').1; omega
                · rcases h with ⟨_, _, _, hb⟩; have :=
                  (topWall_bd hb hr' (by omega) hu' hc').1; omega
                · rcases h with ⟨_, _, hb⟩; have :=
                  (topWall_bd hb hr' (by omega) hu' hc').1; omega
                · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
                · have := idTopLeaf_ge (n :=
                  G.distinctVertices.length) (u := u') (c := c'); omega
              · rintro (hx | hx)
                · right; right; left
                  refine ⟨r - 1, by omega, u, hu, 0, hc, hx, ?_⟩
                  have hr1 : r - 1 + 1 = r := by omega
                  rw [hr1]; rfl
                · right; left; exact ⟨r, hr, u, hu, 0, hc, Or.inr ⟨hc1, hx, rfl⟩⟩
          · -- `0 < c`, `c + 1 < C`: vertical `(r,0,u,c)` + rung `(r,0,u,c+1)`.
            refine ncard_subtype_of_val_eq_pair k _ (idBotWall G.distinctVertices.length r 0 u c)
              (idBotWall G.distinctVertices.length r 0 u (c + 1))
              (idBotWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inl ⟨rfl, by omega⟩))
              (idBotWall_mem_rgcnVertices G hr (by omega) hu hc1 (Or.inl ⟨rfl, by omega⟩))
              (fun hEq ↦ by
                obtain ⟨_, _, _, hce⟩ := idBotWall_inj (by omega) hu hc (by omega) hu hc1 hEq
                omega) fun x ↦ ?_
            rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
            constructor
            · intro hx
              rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
              · obtain ⟨_, _, rfl, hst⟩ := eq_of_idBotWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                rcases hst with ⟨h0, _⟩ | ⟨_, h0⟩ <;> omega
              · rcases h with ⟨_, _, ha, hb⟩
                obtain ⟨rfl, _, rfl, rfl⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' hb
                exact Or.inl ha
              · rcases h with ⟨_, ha, hb⟩
                obtain ⟨rfl, _, rfl, rfl⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' hb
                exact Or.inr ha
              · obtain ⟨_, _, rfl, hst⟩ := eq_of_idBotWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                rcases hst with ⟨h0, _⟩ | ⟨_, h0⟩ <;> omega
              · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hb⟩⟩
                · have := (port_bd hb hu' (by omega)).1; omega
                · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
              · rcases h with ⟨_, _, hb⟩
                have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
              · have := (port_bd hb hv' hu').1; omega
              · rcases h with ⟨_, _, _, hb⟩; have :=
                (topWall_bd hb hr' (by omega) hu' hc').1; omega
              · rcases h with ⟨_, _, hb⟩; have := (topWall_bd hb hr' (by omega) hu' hc').1; omega
              · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
              · have := idTopLeaf_ge (n := G.distinctVertices.length) (u :=
                u') (c := c'); omega
            · rintro (hx | hx)
              · right; left; exact ⟨r, hr, u, hu, c, hc, Or.inl ⟨by omega, hc1, hx, rfl⟩⟩
              · right; left; exact ⟨r, hr, u, hu, c, hc, Or.inr ⟨hc1, hx, rfl⟩⟩
        have hup : RG.upDeg v = 1 := by
          rw [ReebGraph.upDeg_eq_ncard]
          by_cases hr_last : r + 1 < (rgcnR G.distinctVertices.length)
          · refine ncard_subtype_of_val_eq_singleton k _
              (idBotWallBot G.distinctVertices.length (r + 1) u c)
              (idBotWallBot_mem_rgcnVertices G hn hr_last hu hc) fun x ↦ ?_
            rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
            constructor
            · intro hx
              rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
              · have := idBotLeaf_lt hu' hc'; omega
              · rcases h with ⟨_, _, ha, _⟩
                obtain ⟨_, hs', _, _⟩ := idBotWall_inj (by omega) hu hc (by omega) hu' hc' ha; omega
              · rcases h with ⟨hc1', ha, _⟩
                obtain ⟨_, hs', _, _⟩ :=
                  idBotWall_inj (by omega) hu hc (by omega) hu' hc1' ha; omega
              · obtain ⟨rfl, rfl, rfl, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                exact hb
              · rcases h with ⟨_, _, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
                · obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  omega
                · have := (port_bd ha hu' (by omega)).1; omega
              · rcases h with ⟨_, ha, _⟩
                obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                omega
              · have := (port_bd ha hu' hv').1; omega
              · rcases h with ⟨_, _, ha, _⟩; have :=
                (topWall_bd ha hr' (by omega) hu' hc').1; omega
              · rcases h with ⟨hc1', ha, _⟩; have :=
                (topWall_bd ha hr' (by omega) hu' hc1').1; omega
              · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
              · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
            · intro hx; right; right; left
              refine ⟨r, by omega, u, hu, c, hc, ?_, hx⟩
              simp only [idBotWallTop_eq]; simp [hc1]
          · have hr_eq : r = (rgcnR G.distinctVertices.length) - 1 := by omega
            by_cases hport : (rgcnW G.distinctVertices.length) ≤ c ∧
              c < (rgcnW G.distinctVertices.length) + G.distinctVertices.length ∧
                graphAdjIdx G u (c - (rgcnW G.distinctVertices.length)) = true
            · refine ncard_subtype_of_val_eq_singleton k _ (idPort G.distinctVertices.length u (c -
                (rgcnW G.distinctVertices.length)))
                (idPort_mem_rgcnVertices G hu (by omega) hport.2.2) fun x ↦ ?_
              rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
                · have := idBotLeaf_lt hu' hc'; omega
                · rcases h with ⟨_, _, ha, _⟩
                  obtain ⟨_, hs', _, _⟩ :=
                    idBotWall_inj (by omega) hu hc (by omega) hu' hc' ha; omega
                · rcases h with ⟨hc1', ha, _⟩
                  obtain ⟨_, hs', _, _⟩ :=
                    idBotWall_inj (by omega) hu hc (by omega) hu' hc1' ha; omega
                · obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  omega
                · rcases h with ⟨_, _, _, ⟨ha, hb⟩ | ⟨ha, _⟩⟩
                  · obtain ⟨_, rfl, rfl, _⟩ :=
                    eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                    exact hb
                  · have := (port_bd ha hu' (by omega)).1; omega
                · rcases h with ⟨hnot, ha, _⟩
                  obtain ⟨_, rfl, rfl, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  exact absurd hport hnot
                · have := (port_bd ha hu' hv').1; omega
                · rcases h with ⟨_, _, ha, _⟩; have :=
                  (topWall_bd ha hr' (by omega) hu' hc').1; omega
                · rcases h with ⟨hc1', ha, _⟩; have :=
                  (topWall_bd ha hr' (by omega) hu' hc1').1; omega
                · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
                · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
              · intro hx; right; right; right; left
                refine ⟨u, hu, c, hc, Or.inl ⟨hport.1, hport.2.1, hport.2.2, Or.inl ⟨?_, hx⟩⟩⟩
                rw [hr_eq]; simp only [idBotWallTop_eq]; simp [hc1]
            · refine ncard_subtype_of_val_eq_singleton k _
                (idTopWallBot G.distinctVertices.length 0 u c)
                (idTopWallBot_mem_rgcnVertices G hn (by omega) hu hc) fun x ↦ ?_
              rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
                · have := idBotLeaf_lt hu' hc'; omega
                · rcases h with ⟨_, _, ha, _⟩
                  obtain ⟨_, hs', _, _⟩ :=
                    idBotWall_inj (by omega) hu hc (by omega) hu' hc' ha; omega
                · rcases h with ⟨hc1', ha, _⟩
                  obtain ⟨_, hs', _, _⟩ :=
                    idBotWall_inj (by omega) hu hc (by omega) hu' hc1' ha; omega
                · obtain ⟨hr', _, _, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  omega
                · rcases h with ⟨hW', hcW', hadj', ⟨ha, _⟩ | ⟨ha, _⟩⟩
                  · obtain ⟨_, rfl, rfl, _⟩ :=
                    eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                    exact absurd ⟨hW', hcW', hadj'⟩ hport
                  · have := (port_bd ha hu' (by omega)).1; omega
                · rcases h with ⟨_, ha, hb⟩
                  obtain ⟨_, rfl, rfl, _⟩ := eq_of_idBotWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  exact hb
                · have := (port_bd ha hu' hv').1; omega
                · rcases h with ⟨_, _, ha, _⟩; have :=
                  (topWall_bd ha hr' (by omega) hu' hc').1; omega
                · rcases h with ⟨hc1', ha, _⟩; have :=
                  (topWall_bd ha hr' (by omega) hu' hc1').1; omega
                · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
                · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
              · intro hx; right; right; right; left
                refine ⟨u, hu, c, hc, Or.inr ⟨hport, ?_, hx⟩⟩
                rw [hr_eq]; simp only [idBotWallTop_eq]; simp [hc1]
        exact ⟨hdn, hup⟩
    · -- Case 3: `v = idPort n u w0` (`graphAdjIdx G u w0 = true`).
      have hne_uw : u ≠ w0 := by
        simp only [graphAdjIdx_eq, Bool.and_eq_true, decide_eq_true_eq] at hadj; exact hadj.1
      have hv_bd := idPort_bounds hu hw0
      have hc_lt : (rgcnW G.distinctVertices.length) + w0 < (rgcnC G.distinctVertices.length) := by
        omega
      rcases lt_or_gt_of_ne hne_uw with hlt | hgt
      · -- `u < w0`: `downDeg = 1`, `upDeg = 2`.
        right; right; left
        have hdn : RG.downDeg v = 1 := by
          rw [ReebGraph.downDeg_eq_ncard]
          refine ncard_subtype_of_val_eq_singleton k _
            (idBotWallTop G.distinctVertices.length
              ((rgcnR G.distinctVertices.length) - 1) u
              ((rgcnW G.distinctVertices.length) + w0))
            (idBotWallTop_mem_rgcnVertices G hn (by omega) hu hc_lt) fun x ↦ ?_
          rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
          constructor
          · intro hx
            rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
              ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
              ⟨u', hu', v', hv', huv', hadj', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
              ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
            · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
            · rcases h with ⟨_, _, _, hb⟩; have :=
              (botWall_bd hb hr' (by omega) hu' hc').2; omega
            · rcases h with ⟨_, _, hb⟩; have := (botWall_bd hb hr' (by omega) hu' hc').2; omega
            · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
            · rcases h with ⟨hW', hcW', hadj', ⟨ha, hb⟩ | ⟨_, hb⟩⟩
              · have hne' : u' ≠ c' - (rgcnW G.distinctVertices.length) := by
                  exact graphAdjIdx_ne_of_eq_true hadj'
                obtain ⟨rfl, hcw⟩ := idPort_inj hu hw0 hne_uw hu' (by omega) hne' hb
                have : c' = (rgcnW G.distinctVertices.length) + w0 := by omega
                subst this; exact ha
              · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
            · rcases h with ⟨_, _, hb⟩
              have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
            · obtain ⟨rfl, rfl⟩ := idPort_inj hu hw0 hne_uw hv' hu' huv'.ne' hb
              omega
            · rcases h with ⟨_, _, _, hb⟩; have :=
              (topWall_bd hb hr' (by omega) hu' hc').1; omega
            · rcases h with ⟨_, _, hb⟩; have := (topWall_bd hb hr' (by omega) hu' hc').1; omega
            · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
            · have := idTopLeaf_ge (n := G.distinctVertices.length) (u :=
              u') (c := c'); omega
          · intro hx; right; right; right; left
            refine ⟨u, hu, (rgcnW G.distinctVertices.length) +
              w0, hc_lt, Or.inl ⟨by omega, by omega, by simpa using hadj,
              Or.inl ⟨hx, by simp⟩⟩⟩
        have hup : RG.upDeg v = 2 := by
          rw [ReebGraph.upDeg_eq_ncard]
          refine ncard_subtype_of_val_eq_pair k _
            (idTopWallBot G.distinctVertices.length 0 u ((rgcnW G.distinctVertices.length) + w0))
            (idPort G.distinctVertices.length w0 u)
            (idTopWallBot_mem_rgcnVertices G hn (by omega) hu hc_lt)
            (idPort_mem_rgcnVertices G hw0 hu (by rw [graphAdjIdx_symm G hw0 hu]; exact hadj))
            (fun hEq ↦ by
              have h1 := (idTopWallBot_bounds (r := 0) hn (by omega) hu hc_lt).1
              have h2 := (idPort_bounds hw0 hu).2
              omega) fun x ↦ ?_
          rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
          constructor
          · intro hx
            rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
              ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
              ⟨u', hu', v', hv', huv', hadj', ha, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
              ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
            · have := idBotLeaf_lt hu' hc'; omega
            · rcases h with ⟨_, _, ha, _⟩; have :=
              (botWall_bd ha hr' (by omega) hu' hc').2; omega
            · rcases h with ⟨hc1', ha, _⟩; have :=
              (botWall_bd ha hr' (by omega) hu' hc1').2; omega
            · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
            · rcases h with ⟨hW', hcW', hadj', ⟨ha, _⟩ | ⟨ha, hb⟩⟩
              · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
              · have hne' : u' ≠ c' - (rgcnW G.distinctVertices.length) := by
                  exact graphAdjIdx_ne_of_eq_true hadj'
                obtain ⟨rfl, hcw⟩ := idPort_inj hu hw0 hne_uw hu' (by omega) hne' ha
                have : c' = (rgcnW G.distinctVertices.length) + w0 := by omega
                subst this; exact Or.inl hb
            · rcases h with ⟨_, ha, _⟩; have := (botWallTop_bd ha (by omega) hu' hc').2; omega
            · obtain ⟨rfl, rfl⟩ := idPort_inj hu hw0 hne_uw hu' hv' huv'.ne ha
              exact Or.inr hb
            · rcases h with ⟨_, _, ha, _⟩; have :=
              (topWall_bd ha hr' (by omega) hu' hc').1; omega
            · rcases h with ⟨hc1', ha, _⟩; have :=
              (topWall_bd ha hr' (by omega) hu' hc1').1; omega
            · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
            · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
          · rintro (hx | hx)
            · right; right; right; left
              exact ⟨u, hu, (rgcnW G.distinctVertices.length) +
                w0, hc_lt, Or.inl ⟨by omega, by omega, by simpa using hadj,
                Or.inr ⟨by simp, hx⟩⟩⟩
            · right; right; right; right; left
              exact ⟨u, hu, w0, hw0, hlt, hadj, rfl, hx⟩
        exact ⟨hdn, hup⟩
      · -- `w0 < u`: `downDeg = 2`, `upDeg = 1`.
        right; right; right
        have hdn : RG.downDeg v = 2 := by
          rw [ReebGraph.downDeg_eq_ncard]
          refine ncard_subtype_of_val_eq_pair k _
            (idBotWallTop G.distinctVertices.length
              ((rgcnR G.distinctVertices.length) - 1) u
              ((rgcnW G.distinctVertices.length) + w0))
            (idPort G.distinctVertices.length w0 u)
            (idBotWallTop_mem_rgcnVertices G hn (by omega) hu hc_lt)
            (idPort_mem_rgcnVertices G hw0 hu (by rw [graphAdjIdx_symm G hw0 hu]; exact hadj))
            (fun hEq ↦ by
              have h1 :=
                (idBotWallTop_bounds (r := rgcnR G.distinctVertices.length - 1)
                  (by omega) hu hc_lt).2
              have h2 := (idPort_bounds hw0 hu).1
              omega) fun x ↦ ?_
          rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
          constructor
          · intro hx
            rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
              ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
              ⟨u', hu', v', hv', huv', hadj', ha, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
              ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
            · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
            · rcases h with ⟨_, _, _, hb⟩; have :=
              (botWall_bd hb hr' (by omega) hu' hc').2; omega
            · rcases h with ⟨_, _, hb⟩; have := (botWall_bd hb hr' (by omega) hu' hc').2; omega
            · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
            · rcases h with ⟨hW', hcW', hadj', ⟨ha, hb⟩ | ⟨_, hb⟩⟩
              · have hne' : u' ≠ c' - (rgcnW G.distinctVertices.length) := by
                  exact graphAdjIdx_ne_of_eq_true hadj'
                obtain ⟨rfl, hcw⟩ := idPort_inj hu hw0 hne_uw hu' (by omega) hne' hb
                have : c' = (rgcnW G.distinctVertices.length) + w0 := by omega
                subst this; exact Or.inl ha
              · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
            · rcases h with ⟨_, _, hb⟩; have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
            · obtain ⟨rfl, rfl⟩ := idPort_inj hu hw0 hne_uw hv' hu' huv'.ne' hb
              exact Or.inr ha
            · rcases h with ⟨_, _, _, hb⟩; have :=
              (topWall_bd hb hr' (by omega) hu' hc').1; omega
            · rcases h with ⟨_, _, hb⟩; have := (topWall_bd hb hr' (by omega) hu' hc').1; omega
            · have := (topWallBot_bd hb hn (by omega) hu' hc').1; omega
            · have := idTopLeaf_ge (n := G.distinctVertices.length) (u :=
              u') (c := c'); omega
          · rintro (hx | hx)
            · right; right; right; left
              exact ⟨u, hu, (rgcnW G.distinctVertices.length) +
                w0, hc_lt, Or.inl ⟨by omega, by omega, by simpa using hadj,
                Or.inl ⟨hx, by simp⟩⟩⟩
            · right; right; right; right; left
              exact ⟨w0, hw0, u, hu, hgt, by rw [graphAdjIdx_symm G hw0 hu]; exact hadj, hx, rfl⟩
        have hup : RG.upDeg v = 1 := by
          rw [ReebGraph.upDeg_eq_ncard]
          refine ncard_subtype_of_val_eq_singleton k _
            (idTopWallBot G.distinctVertices.length 0 u ((rgcnW G.distinctVertices.length) + w0))
            (idTopWallBot_mem_rgcnVertices G hn (by omega) hu hc_lt) fun x ↦ ?_
          rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
          constructor
          · intro hx
            rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
              ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
              ⟨u', hu', v', hv', huv', _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
              ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
            · have := idBotLeaf_lt hu' hc'; omega
            · rcases h with ⟨_, _, ha, _⟩; have :=
              (botWall_bd ha hr' (by omega) hu' hc').2; omega
            · rcases h with ⟨hc1', ha, _⟩; have :=
              (botWall_bd ha hr' (by omega) hu' hc1').2; omega
            · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
            · rcases h with ⟨hW', hcW', hadj', ⟨ha, _⟩ | ⟨ha, hb⟩⟩
              · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
              · have hne' : u' ≠ c' - (rgcnW G.distinctVertices.length) := by
                  exact graphAdjIdx_ne_of_eq_true hadj'
                obtain ⟨rfl, hcw⟩ := idPort_inj hu hw0 hne_uw hu' (by omega) hne' ha
                have : c' = (rgcnW G.distinctVertices.length) + w0 := by omega
                subst this; exact hb
            · rcases h with ⟨_, ha, _⟩; have := (botWallTop_bd ha (by omega) hu' hc').2; omega
            · obtain ⟨rfl, rfl⟩ := idPort_inj hu hw0 hne_uw hu' hv' huv'.ne ha
              omega
            · rcases h with ⟨_, _, ha, _⟩; have :=
              (topWall_bd ha hr' (by omega) hu' hc').1; omega
            · rcases h with ⟨hc1', ha, _⟩; have :=
              (topWall_bd ha hr' (by omega) hu' hc1').1; omega
            · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
            · have := (topWallTop_bd ha (by omega) hu' hc').1; omega
          · intro hx; right; right; right; left
            exact ⟨u, hu, (rgcnW G.distinctVertices.length) +
              w0, hc_lt, Or.inl ⟨by omega, by omega, by simpa using hadj,
              Or.inr ⟨by simp, hx⟩⟩⟩
        exact ⟨hdn, hup⟩
    · -- Case 4: `v = idTopWall n r s u c`.
      have hv_bd := idTopWall_bounds hr hs hu hc
      rcases hact with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
      · -- Subcase 4a: `s = 0`, `0 < c` (`downDeg = 1`, `upDeg = 2`).
        right; right; left
        have hdn : RG.downDeg v = 1 := by
          rw [ReebGraph.downDeg_eq_ncard]
          by_cases hr0 : r = 0
          · subst hr0
            by_cases hport : (rgcnW G.distinctVertices.length) ≤ c ∧
              c < (rgcnW G.distinctVertices.length) + G.distinctVertices.length ∧
                graphAdjIdx G u (c - (rgcnW G.distinctVertices.length)) = true
            · refine ncard_subtype_of_val_eq_singleton k _ (idPort G.distinctVertices.length u (c -
                (rgcnW G.distinctVertices.length)))
                (idPort_mem_rgcnVertices G hu (by omega) hport.2.2) fun x ↦ ?_
              rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
                · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, _, hb⟩; have :=
                  (botWall_bd hb hr' (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, hb⟩; have :=
                  (botWall_bd hb hr' (by omega) hu' hc').2; omega
                · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨ha, hb⟩⟩
                  · have := (port_bd hb hu' (by omega)).2; omega
                  · obtain ⟨_, rfl, rfl, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc
                      hb.symm
                    exact ha
                · rcases h with ⟨hnot, _, hb⟩
                  obtain ⟨_, rfl, rfl, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc
                    hb.symm
                  exact absurd hport hnot
                · have := (port_bd hb hv' hu').2; omega
                · rcases h with ⟨_, _, _, hb⟩
                  obtain ⟨_, hs', _, _⟩ :=
                    idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb; omega
                · rcases h with ⟨_, _, hb⟩
                  obtain ⟨_, hs', _, _⟩ :=
                    idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb; omega
                · obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                  omega
                · have := idTopLeaf_ge (n :=
                  G.distinctVertices.length) (u := u') (c := c'); omega
              · intro hx; right; right; right; left
                refine ⟨u, hu, c, hc, Or.inl ⟨hport.1, hport.2.1, hport.2.2, Or.inr ⟨hx, ?_⟩⟩⟩
                simp only [idTopWallBot_eq]; simp [show c ≠ 0 by omega]
            · refine ncard_subtype_of_val_eq_singleton k _
                (idBotWallTop G.distinctVertices.length ((rgcnR G.distinctVertices.length) - 1) u c)
                (idBotWallTop_mem_rgcnVertices G hn (by omega) hu hc) fun x ↦ ?_
              rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
                · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, _, hb⟩; have :=
                  (botWall_bd hb hr' (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, hb⟩; have :=
                  (botWall_bd hb hr' (by omega) hu' hc').2; omega
                · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
                · rcases h with ⟨hW', hcW', hadj', ⟨_, hb⟩ | ⟨_, hb⟩⟩
                  · have := (port_bd hb hu' (by omega)).2; omega
                  · obtain ⟨_, rfl, rfl, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc
                      hb.symm
                    exact absurd ⟨hW', hcW', hadj'⟩ hport
                · rcases h with ⟨_, ha, hb⟩
                  obtain ⟨_, rfl, rfl, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc
                    hb.symm
                  exact ha
                · have := (port_bd hb hv' hu').2; omega
                · rcases h with ⟨_, _, _, hb⟩
                  obtain ⟨_, hs', _, _⟩ :=
                    idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb; omega
                · rcases h with ⟨_, _, hb⟩
                  obtain ⟨_, hs', _, _⟩ :=
                    idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb; omega
                · obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                  omega
                · have := idTopLeaf_ge (n :=
                  G.distinctVertices.length) (u := u') (c := c'); omega
              · intro hx; right; right; right; left
                refine ⟨u, hu, c, hc, Or.inr ⟨hport, hx, ?_⟩⟩
                simp only [idTopWallBot_eq]; simp [show c ≠ 0 by omega]
          · refine ncard_subtype_of_val_eq_singleton k _
              (idTopWallTop G.distinctVertices.length (r - 1) u c)
              (idTopWallTop_mem_rgcnVertices G hn (by omega) hu hc) fun x ↦ ?_
            rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
            constructor
            · intro hx
              rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
              · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
              · rcases h with ⟨_, _, _, hb⟩; have :=
                (botWall_bd hb hr' (by omega) hu' hc').2; omega
              · rcases h with ⟨_, _, hb⟩; have := (botWall_bd hb hr' (by omega) hu' hc').2; omega
              · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
              · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hb⟩⟩
                · have := (port_bd hb hu' (by omega)).2; omega
                · obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                  omega
              · rcases h with ⟨_, _, hb⟩
                obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                omega
              · have := (port_bd hb hv' hu').2; omega
              · rcases h with ⟨_, _, _, hb⟩
                obtain ⟨_, hs', _, _⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb; omega
              · rcases h with ⟨_, _, hb⟩
                obtain ⟨_, hs', _, _⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb; omega
              · obtain ⟨hr', rfl, rfl, _⟩ :=
                eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                have : r' = r - 1 := by omega
                subst this; exact ha
              · have := idTopLeaf_ge (n := G.distinctVertices.length) (u :=
                u') (c := c'); omega
            · intro hx; right; right; right; right; right; right; left
              refine ⟨r - 1, by omega, u, hu, c, hc, hx, ?_⟩
              have hr1 : r - 1 + 1 = r := by omega
              rw [hr1]; simp only [idTopWallBot_eq]; simp [show c ≠ 0 by omega]
        have hup : RG.upDeg v = 2 := by
          rw [ReebGraph.upDeg_eq_ncard]
          by_cases hc1 : c + 1 < (rgcnC G.distinctVertices.length)
          · refine ncard_subtype_of_val_eq_pair k _ (idTopWall G.distinctVertices.length r 1 u c)
              (idTopWall G.distinctVertices.length r 1 u (c - 1))
              (idTopWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inr ⟨rfl, hc1⟩))
              (idTopWall_mem_rgcnVertices G hr (by omega) hu (by omega) (Or.inr ⟨rfl, by omega⟩))
              (fun hEq ↦ by
                obtain ⟨_, _, _, hce⟩ := idTopWall_inj (by omega) hu hc (by omega) hu (by omega) hEq
                omega) fun x ↦ ?_
            rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
            constructor
            · intro hx
              rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
                ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
              · have := idBotLeaf_lt hu' hc'; omega
              · rcases h with ⟨_, _, ha, _⟩; have :=
                (botWall_bd ha hr' (by omega) hu' hc').2; omega
              · rcases h with ⟨hc1', ha, _⟩; have :=
                (botWall_bd ha hr' (by omega) hu' hc1').2; omega
              · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
              · rcases h with ⟨_, _, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
                · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
                · have := (port_bd ha hu' (by omega)).2; omega
              · rcases h with ⟨_, ha, _⟩; have := (botWallTop_bd ha (by omega) hu' hc').2; omega
              · have := (port_bd ha hu' hv').2; omega
              · rcases h with ⟨_, _, ha, hb⟩
                obtain ⟨rfl, _, rfl, rfl⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' ha
                exact Or.inl hb
              · rcases h with ⟨hc1', ha, hb⟩
                obtain ⟨rfl, _, rfl, hce⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc1' ha
                have : c' = c - 1 := by omega
                subst this; exact Or.inr hb
              · obtain ⟨_, _, rfl, hst⟩ := eq_of_idTopWallTop_eq hu' hc' (by omega) hu hc ha.symm
                rcases hst with ⟨_, h0⟩ | ⟨h0, _⟩ <;> omega
              · obtain ⟨_, _, rfl, hst⟩ := eq_of_idTopWallTop_eq hu' hc' (by omega) hu hc ha.symm
                rcases hst with ⟨_, h0⟩ | ⟨h0, _⟩ <;> omega
            · rintro (hx | hx)
              · right; right; right; right; right; left
                exact ⟨r, hr, u, hu, c, hc, Or.inl ⟨hc0, hc1, rfl, hx⟩⟩
              · right; right; right; right; right; left
                refine ⟨r, hr, u, hu, c - 1, by omega, Or.inr ⟨by omega, ?_, hx⟩⟩
                have : c - 1 + 1 = c := by omega
                rw [this]
          · by_cases hr_last : r + 1 < (rgcnR G.distinctVertices.length)
            · refine ncard_subtype_of_val_eq_pair k _ (idTopWallBot G.distinctVertices.length (r +
                1) u c)
                (idTopWall G.distinctVertices.length r 1 u (c - 1))
                (idTopWallBot_mem_rgcnVertices G hn hr_last hu hc)
                (idTopWall_mem_rgcnVertices G hr (by omega) hu (by omega) (Or.inr ⟨rfl, by omega⟩))
                (fun hEq ↦ by
                  obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallBot_eq hn hu hc (by omega) hu
                    (by omega) hEq
                  omega) fun x ↦ ?_
              rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, hb⟩ | ⟨u', hu', c', hc', ha, _⟩
                · have := idBotLeaf_lt hu' hc'; omega
                · rcases h with ⟨_, _, ha, _⟩; have :=
                  (botWall_bd ha hr' (by omega) hu' hc').2; omega
                · rcases h with ⟨hc1', ha, _⟩; have :=
                  (botWall_bd ha hr' (by omega) hu' hc1').2; omega
                · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
                  · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
                  · have := (port_bd ha hu' (by omega)).2; omega
                · rcases h with ⟨_, ha, _⟩; have :=
                  (botWallTop_bd ha (by omega) hu' hc').2; omega
                · have := (port_bd ha hu' hv').2; omega
                · rcases h with ⟨_, hc1', ha, _⟩
                  obtain ⟨_, _, _, rfl⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' ha
                  omega
                · rcases h with ⟨hc1', ha, hb⟩
                  obtain ⟨rfl, _, rfl, hce⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc1' ha
                  have : c' = c - 1 := by omega
                  subst this; exact Or.inr hb
                · obtain ⟨rfl, rfl, rfl, _⟩ :=
                  eq_of_idTopWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  exact Or.inl hb
                · obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  omega
              · rintro (hx | hx)
                · right; right; right; right; right; right; left
                  refine ⟨r, by omega, u, hu, c, hc, ?_, hx⟩
                  simp only [idTopWallTop_eq]; simp [hc1]
                · right; right; right; right; right; left
                  refine ⟨r, hr, u, hu, c - 1, by omega, Or.inr ⟨by omega, ?_, hx⟩⟩
                  have : c - 1 + 1 = c := by omega
                  rw [this]
            · have hr_eq : r = (rgcnR G.distinctVertices.length) - 1 := by omega
              refine ncard_subtype_of_val_eq_pair k _ (idTopLeaf G.distinctVertices.length u c)
                (idTopWall G.distinctVertices.length r 1 u (c - 1))
                (idTopLeaf_mem_rgcnVertices G hu hc)
                (idTopWall_mem_rgcnVertices G hr (by omega) hu (by omega) (Or.inr ⟨rfl, by omega⟩))
                (fun hEq ↦ by
                  have h1 := idTopLeaf_ge (n :=
                    G.distinctVertices.length) (u := u) (c := c)
                  have h2 := (idTopWall_bounds (s := 1) (c := c - 1) hr (by omega) hu (by omega)).2
                  omega) fun x ↦ ?_
              rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, hb⟩
                · have := idBotLeaf_lt hu' hc'; omega
                · rcases h with ⟨_, _, ha, _⟩; have :=
                  (botWall_bd ha hr' (by omega) hu' hc').2; omega
                · rcases h with ⟨hc1', ha, _⟩; have :=
                  (botWall_bd ha hr' (by omega) hu' hc1').2; omega
                · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
                  · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
                  · have := (port_bd ha hu' (by omega)).2; omega
                · rcases h with ⟨_, ha, _⟩; have :=
                  (botWallTop_bd ha (by omega) hu' hc').2; omega
                · have := (port_bd ha hu' hv').2; omega
                · rcases h with ⟨_, hc1', ha, _⟩
                  obtain ⟨_, _, _, rfl⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' ha
                  omega
                · rcases h with ⟨hc1', ha, hb⟩
                  obtain ⟨rfl, _, rfl, hce⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc1' ha
                  have : c' = c - 1 := by omega
                  subst this; exact Or.inr hb
                · obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  omega
                · obtain ⟨_, rfl, rfl, _⟩ := eq_of_idTopWallTop_eq hu' hc' (by omega) hu hc ha.symm
                  exact Or.inl hb
              · rintro (hx | hx)
                · right; right; right; right; right; right; right
                  refine ⟨u, hu, c, hc, ?_, hx⟩
                  rw [hr_eq]; simp only [idTopWallTop_eq]; simp [hc1]
                · right; right; right; right; right; left
                  refine ⟨r, hr, u, hu, c - 1, by omega, Or.inr ⟨by omega, ?_, hx⟩⟩
                  have : c - 1 + 1 = c := by omega
                  rw [this]
        exact ⟨hdn, hup⟩
      · -- Subcase 4b: `s = 1`, `c + 1 < C` (`downDeg = 2`, `upDeg = 1`).
        right; right; right
        have hdn : RG.downDeg v = 2 := by
          rw [ReebGraph.downDeg_eq_ncard]
          by_cases hc0 : c = 0
          · subst hc0
            have hnot_port : ¬ ((rgcnW G.distinctVertices.length) ≤ 0 ∧
              0 < (rgcnW G.distinctVertices.length) + G.distinctVertices.length ∧
                graphAdjIdx G u (0 - (rgcnW G.distinctVertices.length)) = true) := by omega
            by_cases hr0 : r = 0
            · subst hr0
              refine ncard_subtype_of_val_eq_pair k _
                (idBotWallTop G.distinctVertices.length ((rgcnR G.distinctVertices.length) - 1) u 0)
                (idTopWall G.distinctVertices.length 0 0 u 1)
                (idBotWallTop_mem_rgcnVertices G hn (by omega) hu hc)
                (idTopWall_mem_rgcnVertices G hr (by omega) hu hc1 (Or.inl ⟨rfl, by omega⟩))
                (fun hEq ↦ by
                  have h1 :=
                    (idBotWallTop_bounds (r := rgcnR G.distinctVertices.length - 1)
                      (by omega) hu hc).2
                  have h2 := (idTopWall_bounds (s := 0) (c := 1) hr (by omega) hu hc1).1
                  omega) fun x ↦ ?_
              rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
                · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, _, hb⟩; have :=
                  (botWall_bd hb hr' (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, hb⟩; have :=
                  (botWall_bd hb hr' (by omega) hu' hc').2; omega
                · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
                · rcases h with ⟨hW', hcW', hadj', ⟨_, hb⟩ | ⟨_, hb⟩⟩
                  · have := (port_bd hb hu' (by omega)).2; omega
                  · obtain ⟨_, rfl, rfl, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc
                      hb.symm
                    exact absurd ⟨hW', hcW', hadj'⟩ hnot_port
                · rcases h with ⟨_, ha, hb⟩
                  obtain ⟨_, rfl, rfl, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc
                    hb.symm
                  exact Or.inl ha
                · have := (port_bd hb hv' hu').2; omega
                · rcases h with ⟨hc0', _, _, hb⟩
                  obtain ⟨_, _, _, hce⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb
                  omega
                · rcases h with ⟨_, ha, hb⟩
                  obtain ⟨rfl, _, rfl, rfl⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb
                  exact Or.inr ha
                · obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                  omega
                · have := idTopLeaf_ge (n :=
                  G.distinctVertices.length) (u := u') (c := c'); omega
              · rintro (hx | hx)
                · right; right; right; left; exact ⟨u, hu, 0, hc, Or.inr ⟨hnot_port, hx, rfl⟩⟩
                · right; right; right; right; right; left
                  exact ⟨0, hr, u, hu, 0, hc, Or.inr ⟨hc1, hx, rfl⟩⟩
            · refine ncard_subtype_of_val_eq_pair k _ (idTopWallTop G.distinctVertices.length (r -
                1) u 0)
                (idTopWall G.distinctVertices.length r 0 u 1)
                (idTopWallTop_mem_rgcnVertices G hn (by omega) hu hc)
                (idTopWall_mem_rgcnVertices G hr (by omega) hu hc1 (Or.inl ⟨rfl, by omega⟩))
                (fun hEq ↦ by
                  obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallTop_eq hu hc (by omega) hu hc1 hEq
                  omega) fun x ↦ ?_
              rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
              constructor
              · intro hx
                rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                  ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                  ⟨r', hr', u', hu', c', hc', ha, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
                · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, _, hb⟩; have :=
                  (botWall_bd hb hr' (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, hb⟩; have :=
                  (botWall_bd hb hr' (by omega) hu' hc').2; omega
                · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
                · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hb⟩⟩
                  · have := (port_bd hb hu' (by omega)).2; omega
                  · obtain ⟨hr', _, _, _⟩ :=
                    eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                    omega
                · rcases h with ⟨_, _, hb⟩
                  obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                  omega
                · have := (port_bd hb hv' hu').2; omega
                · rcases h with ⟨hc0', _, _, hb⟩
                  obtain ⟨_, _, _, hce⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb
                  omega
                · rcases h with ⟨_, ha, hb⟩
                  obtain ⟨rfl, _, rfl, rfl⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb
                  exact Or.inr ha
                · obtain ⟨hr', rfl, rfl, _⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc
                    hb.symm
                  have : r' = r - 1 := by omega
                  subst this; exact Or.inl ha
                · have := idTopLeaf_ge (n :=
                  G.distinctVertices.length) (u := u') (c := c'); omega
              · rintro (hx | hx)
                · right; right; right; right; right; right; left
                  refine ⟨r - 1, by omega, u, hu, 0, hc, hx, ?_⟩
                  have hr1 : r - 1 + 1 = r := by omega
                  rw [hr1]; rfl
                · right; right; right; right; right; left
                  exact ⟨r, hr, u, hu, 0, hc, Or.inr ⟨hc1, hx, rfl⟩⟩
          · refine ncard_subtype_of_val_eq_pair k _ (idTopWall G.distinctVertices.length r 0 u c)
              (idTopWall G.distinctVertices.length r 0 u (c + 1))
              (idTopWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inl ⟨rfl, by omega⟩))
              (idTopWall_mem_rgcnVertices G hr (by omega) hu hc1 (Or.inl ⟨rfl, by omega⟩))
              (fun hEq ↦ by
                obtain ⟨_, _, _, hce⟩ := idTopWall_inj (by omega) hu hc (by omega) hu hc1 hEq
                omega) fun x ↦ ?_
            rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
            constructor
            · intro hx
              rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
                ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', _, hb⟩
              · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
              · rcases h with ⟨_, _, _, hb⟩; have :=
                (botWall_bd hb hr' (by omega) hu' hc').2; omega
              · rcases h with ⟨_, _, hb⟩; have := (botWall_bd hb hr' (by omega) hu' hc').2; omega
              · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
              · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hb⟩⟩
                · have := (port_bd hb hu' (by omega)).2; omega
                · obtain ⟨_, _, rfl, hst⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc
                    hb.symm
                  rcases hst with ⟨h0, _⟩ | ⟨_, h0⟩ <;> omega
              · rcases h with ⟨_, _, hb⟩
                obtain ⟨_, _, rfl, hst⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                rcases hst with ⟨h0, _⟩ | ⟨_, h0⟩ <;> omega
              · have := (port_bd hb hv' hu').2; omega
              · rcases h with ⟨_, _, ha, hb⟩
                obtain ⟨rfl, _, rfl, rfl⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb
                exact Or.inl ha
              · rcases h with ⟨_, ha, hb⟩
                obtain ⟨rfl, _, rfl, rfl⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' hb
                exact Or.inr ha
              · obtain ⟨_, _, rfl, hst⟩ := eq_of_idTopWallBot_eq hn hu' hc' (by omega) hu hc hb.symm
                rcases hst with ⟨h0, _⟩ | ⟨_, h0⟩ <;> omega
              · have := idTopLeaf_ge (n := G.distinctVertices.length) (u :=
                u') (c := c'); omega
            · rintro (hx | hx)
              · right; right; right; right; right; left
                exact ⟨r, hr, u, hu, c, hc, Or.inl ⟨by omega, hc1, hx, rfl⟩⟩
              · right; right; right; right; right; left
                exact ⟨r, hr, u, hu, c, hc, Or.inr ⟨hc1, hx, rfl⟩⟩
        have hup : RG.upDeg v = 1 := by
          rw [ReebGraph.upDeg_eq_ncard]
          by_cases hr_last : r + 1 < (rgcnR G.distinctVertices.length)
          · refine ncard_subtype_of_val_eq_singleton k _
              (idTopWallBot G.distinctVertices.length (r + 1) u c)
              (idTopWallBot_mem_rgcnVertices G hn hr_last hu hc) fun x ↦ ?_
            rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
            constructor
            · intro hx
              rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
                ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, hb⟩ | ⟨u', hu', c', hc', ha, _⟩
              · have := idBotLeaf_lt hu' hc'; omega
              · rcases h with ⟨_, _, ha, _⟩; have :=
                (botWall_bd ha hr' (by omega) hu' hc').2; omega
              · rcases h with ⟨hc1', ha, _⟩; have :=
                (botWall_bd ha hr' (by omega) hu' hc1').2; omega
              · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
              · rcases h with ⟨_, _, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
                · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
                · have := (port_bd ha hu' (by omega)).2; omega
              · rcases h with ⟨_, ha, _⟩; have := (botWallTop_bd ha (by omega) hu' hc').2; omega
              · have := (port_bd ha hu' hv').2; omega
              · rcases h with ⟨_, _, ha, _⟩
                obtain ⟨_, hs', _, _⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' ha; omega
              · rcases h with ⟨hc1', ha, _⟩
                obtain ⟨_, hs', _, _⟩ :=
                  idTopWall_inj (by omega) hu hc (by omega) hu' hc1' ha; omega
              · obtain ⟨rfl, rfl, rfl, _⟩ := eq_of_idTopWallTop_eq hu' hc' (by omega) hu hc ha.symm
                exact hb
              · obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallTop_eq hu' hc' (by omega) hu hc ha.symm
                omega
            · intro hx; right; right; right; right; right; right; left
              refine ⟨r, by omega, u, hu, c, hc, ?_, hx⟩
              simp only [idTopWallTop_eq]; simp [hc1]
          · have hr_eq : r = (rgcnR G.distinctVertices.length) - 1 := by omega
            refine ncard_subtype_of_val_eq_singleton k _ (idTopLeaf G.distinctVertices.length u c)
              (idTopLeaf_mem_rgcnVertices G hu hc) fun x ↦ ?_
            rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff]
            constructor
            · intro hx
              rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
                ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
                ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, hb⟩
              · have := idBotLeaf_lt hu' hc'; omega
              · rcases h with ⟨_, _, ha, _⟩; have :=
                (botWall_bd ha hr' (by omega) hu' hc').2; omega
              · rcases h with ⟨hc1', ha, _⟩; have :=
                (botWall_bd ha hr' (by omega) hu' hc1').2; omega
              · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
              · rcases h with ⟨_, _, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
                · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
                · have := (port_bd ha hu' (by omega)).2; omega
              · rcases h with ⟨_, ha, _⟩; have := (botWallTop_bd ha (by omega) hu' hc').2; omega
              · have := (port_bd ha hu' hv').2; omega
              · rcases h with ⟨_, _, ha, _⟩
                obtain ⟨_, hs', _, _⟩ := idTopWall_inj (by omega) hu hc (by omega) hu' hc' ha; omega
              · rcases h with ⟨hc1', ha, _⟩
                obtain ⟨_, hs', _, _⟩ :=
                  idTopWall_inj (by omega) hu hc (by omega) hu' hc1' ha; omega
              · obtain ⟨hr', _, _, _⟩ := eq_of_idTopWallTop_eq hu' hc' (by omega) hu hc ha.symm
                omega
              · obtain ⟨_, rfl, rfl, _⟩ := eq_of_idTopWallTop_eq hu' hc' (by omega) hu hc ha.symm
                exact hb
            · intro hx; right; right; right; right; right; right; right
              refine ⟨u, hu, c, hc, ?_, hx⟩
              rw [hr_eq]; simp only [idTopWallTop_eq]; simp [hc1]
        exact ⟨hdn, hup⟩
    · -- Case 5: `v = idTopLeaf n u c` (`downDeg = 1`, `upDeg = 0`).
      right; left
      have hv_ge : rgcnTopLeafBase G.distinctVertices.length ≤
        idTopLeaf G.distinctVertices.length u c := idTopLeaf_ge
      have hdn : RG.downDeg v = 1 := by
        rw [ReebGraph.downDeg_eq_ncard]
        refine ncard_subtype_of_val_eq_singleton k _
          (idTopWallTop G.distinctVertices.length ((rgcnR G.distinctVertices.length) - 1) u c)
          (idTopWallTop_mem_rgcnVertices G hn (by omega) hu hc) fun x ↦ ?_
        rw [rgcnMain_mem_downNeighbors_iff hn, hv, rgcnEdges_mem_iff]
        constructor
        · intro hx
          rcases hx with ⟨u', hu', c', hc', _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
            ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', h | h⟩ |
            ⟨u', hu', v', hv', _, _, _, hb⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
            ⟨r', hr', u', hu', c', hc', _, hb⟩ | ⟨u', hu', c', hc', ha, hb⟩
          · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
          · rcases h with ⟨_, _, _, hb⟩; have := (botWall_bd hb hr' (by omega) hu' hc').2; omega
          · rcases h with ⟨_, _, hb⟩; have := (botWall_bd hb hr' (by omega) hu' hc').2; omega
          · have := (botWallBot_bd hb hn (by omega) hu' hc').2; omega
          · rcases h with ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hb⟩⟩
            · have := (port_bd hb hu' (by omega)).2; omega
            · have := (topWallBot_bd hb hn (by omega) hu' hc').2; omega
          · rcases h with ⟨_, _, hb⟩
            have := (topWallBot_bd hb hn (by omega) hu' hc').2; omega
          · have := (port_bd hb hv' hu').2; omega
          · rcases h with ⟨_, _, _, hb⟩; have := (topWall_bd hb hr' (by omega) hu' hc').2; omega
          · rcases h with ⟨_, _, hb⟩; have := (topWall_bd hb hr' (by omega) hu' hc').2; omega
          · have := (topWallBot_bd hb hn (by omega) hu' hc').2; omega
          · obtain ⟨rfl, rfl⟩ := idTopLeaf_inj hc hc' hb; exact ha
        · intro hx; right; right; right; right; right; right; right
          exact ⟨u, hu, c, hc, hx, rfl⟩
      have hup : RG.upDeg v = 0 := by
        rw [ReebGraph.upDeg_eq_ncard]
        refine ncard_subtype_of_val_eq_empty k _ fun x hx ↦ ?_
        rw [rgcnMain_mem_upNeighbors_iff hn, hv, rgcnEdges_mem_iff] at hx
        rcases hx with ⟨u', hu', c', hc', ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
          ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', h | h⟩ |
          ⟨u', hu', v', hv', _, _, ha, _⟩ | ⟨r', hr', u', hu', c', hc', h | h⟩ |
          ⟨r', hr', u', hu', c', hc', ha, _⟩ | ⟨u', hu', c', hc', ha, _⟩
        · have := idBotLeaf_lt hu' hc'; omega
        · rcases h with ⟨_, _, ha, _⟩; have := (botWall_bd ha hr' (by omega) hu' hc').2; omega
        · rcases h with ⟨hc1', ha, _⟩; have := (botWall_bd ha hr' (by omega) hu' hc1').2; omega
        · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
        · rcases h with ⟨_, _, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
          · have := (botWallTop_bd ha (by omega) hu' hc').2; omega
          · have := (port_bd ha hu' (by omega)).2; omega
        · rcases h with ⟨_, ha, _⟩; have := (botWallTop_bd ha (by omega) hu' hc').2; omega
        · have := (port_bd ha hu' hv').2; omega
        · rcases h with ⟨_, _, ha, _⟩; have := (topWall_bd ha hr' (by omega) hu' hc').2; omega
        · rcases h with ⟨hc1', ha, _⟩; have := (topWall_bd ha hr' (by omega) hu' hc1').2; omega
        · have := (topWallTop_bd ha (by omega) hu' hc').2; omega
        · have := (topWallTop_bd ha (by omega) hu' hc').2; omega
      exact ⟨hdn, hup⟩
  rw [ReebGraph.isGeneric_iff]
  refine ⟨fun u v h ↦ ?_, fun v ↦ (hdeg_of_dn_up v (hall v)).1,
    fun v ↦ (hdeg_of_dn_up v (hall v)).2⟩
  change (rgcnMainInstance G k).toHeight u = (rgcnMainInstance G k).toHeight v at h
  rw [rgcnMain_toHeight, rgcnMain_toHeight] at h
  exact Subtype.ext (by exact_mod_cast h)

end

end Papers.arxiv_2504_21329
