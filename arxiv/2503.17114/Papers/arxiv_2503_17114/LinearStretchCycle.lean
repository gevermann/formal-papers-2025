module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.LinearStretchCore
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Signed-Cycle Forcing Soundness for `Mon-NC⁰₃-Avoid`

This module proves the graph-validity, density, and `0 (mod 4)`-cycle forcing specifications
(`validDense_buildMaj3WGraph` and `cycleStepRecords_spec`) for the bipartite `{1, 3}`-weighted
incidence graph constructed in `LinearStretchCore.lean`.
-/

public section

namespace Papers.arxiv_2503_17114

theorem evalTT3_maj3_symm (a b d : Bool) :
    evalTT3 maj3TT a b d = evalTT3 maj3TT b a d ∧
      evalTT3 maj3TT a b d = evalTT3 maj3TT a d b ∧
      evalTT3 maj3TT a b d = evalTT3 maj3TT b d a := by
  cases a <;> cases b <;> cases d <;> decide

theorem evalTT3_maj3_force {a b d out : Bool}
    (h1 : a = !out) (h : evalTT3 maj3TT a b d = out) : b = out ∧ d = out := by
  subst h1; rw [evalTT3_maj3TT] at h; cases out <;> cases b <;> cases d <;> simp at h ⊢

private theorem pathWeight_cons_cons (edges : List WEdge) (a b : ℕ) (r : List ℕ) :
    pathWeight edges (a :: b :: r) = edgeWeightOf edges a b + pathWeight edges (b :: r) := by
  rw [pathWeight_eq_foldl, pathWeight_eq_foldl]
  simp only [pathAdjPairs_cons_cons, List.foldl_cons, Nat.zero_add]
  exact foldl_add_weight edges (pathAdjPairs (b :: r)) _

private theorem validWGraph_buildMaj3WGraph {n m : ℕ} {vm : List VarVal} {active : List Gate3}
    (hv : ValidVarMap n vm) (hnd_a : (active.map fun g => g.1.1).Nodup)
    (hg_bnd : ∀ g ∈ active, g.1.1 < m ∧ g.1.2.1 < n ∧ g.1.2.2.1 < n ∧ g.1.2.2.2 < n)
    (hmaj : ∀ g ∈ active,
      let eu := vm.getD g.1.2.1 (false, (false, 0))
      let ev := vm.getD g.1.2.2.1 (false, (false, 0))
      let ew := vm.getD g.1.2.2.2 (false, (false, 0))
      eu.1 = true ∧ ev.1 = true ∧ ew.1 = true ∧
        eu.2.2 ≠ ev.2.2 ∧ eu.2.2 ≠ ew.2.2 ∧ ev.2.2 ≠ ew.2.2 ∧ g.2 = maj3TT) :
    ValidWGraph (buildMaj3WGraph n m vm active) := by
  set G := buildMaj3WGraph n m vm active
  set roots := activeRoots vm
  set gVerts := active.map fun g => n + g.1.1
  have hnd_r : roots.Nodup := List.nodup_range.filter _
  have hnd_g : gVerts.Nodup := by
    have hmap : gVerts = (active.map fun g => g.1.1).map (n + ·) := by
      simp [gVerts, List.map_map, Function.comp_def]
    rw [hmap]
    exact hnd_a.map fun _ _ h => Nat.add_left_cancel h
  have hdisj_rg : ∀ v ∈ roots, v ∉ gVerts := by
    intro v hv_r hg
    have hv_lt : v < n := ((mem_activeRoots_iff hv).mp hv_r).1
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hg
    omega
  have hnd_V : G.1.Nodup := List.nodup_append.mpr ⟨hnd_r, hnd_g, fun u hu v hv' heq =>
    hdisj_rg u hu (heq ▸ hv')⟩
  have hV_lt : ∀ v ∈ G.1, v < G.2.1.length := by
    intro v hvm
    have hcl : G.2.1.length = n + m := by simp [G, buildMaj3WGraph_color]
    rw [hcl]
    rcases List.mem_append.mp hvm with hr | hg
    · have := ((mem_activeRoots_iff hv).mp hr).1; omega
    · obtain ⟨g, hgm, rfl⟩ := List.mem_map.mp hg
      have := (hg_bnd g hgm).1; omega
  have hcol_lt : ∀ v < n, G.2.1.getD v false = false := fun v hvn => by
    have hl : v < G.2.1.length := by simp [G, buildMaj3WGraph_color]; omega
    rw [List.getD_eq_getElem _ _ hl]
    simp [G, buildMaj3WGraph_color, List.getElem_append_left, hvn]
  have hcol_ge : ∀ j < m, G.2.1.getD (n + j) false = true := fun j hjm => by
    have hl : n + j < G.2.1.length := by simp [G, buildMaj3WGraph_color]; omega
    rw [List.getD_eq_getElem _ _ hl]
    have hle : (List.replicate n false).length ≤ n + j := by simp
    simp [G, buildMaj3WGraph_color, List.getElem_append_right hle]
  have hnd_E : (G.2.2.map fun e => (e.1, e.2.1)).Nodup := by
    have haux : ∀ (gs : List Gate3), (gs.map fun g => g.1.1).Nodup →
        (∀ g ∈ gs,
          let eu := vm.getD g.1.2.1 (false, (false, 0))
          let ev := vm.getD g.1.2.2.1 (false, (false, 0))
          let ew := vm.getD g.1.2.2.2 (false, (false, 0))
          eu.2.2 ≠ ev.2.2 ∧ eu.2.2 ≠ ew.2.2 ∧ ev.2.2 ≠ ew.2.2) →
        ((gs.flatMap fun g =>
          let eu := vm.getD g.1.2.1 (false, (false, 0))
          let ev := vm.getD g.1.2.2.1 (false, (false, 0))
          let ew := vm.getD g.1.2.2.2 (false, (false, 0))
          let gv := n + g.1.1
          [(eu.2.2, (gv, eu.2.1)), (ev.2.2, (gv, ev.2.1)), (ew.2.2, (gv, ew.2.1))]).map
            fun e => (e.1, e.2.1)).Nodup := by
      intro gs
      induction gs with
      | nil => intro _ _; simp
      | cons g rest ih =>
        intro hnd_gs hdist
        obtain ⟨hg_not, hnd_rest⟩ := List.nodup_cons.mp hnd_gs
        obtain ⟨h1, h2, h3⟩ := hdist g List.mem_cons_self
        have ih' := ih hnd_rest fun h hh => hdist h (List.mem_cons_of_mem _ hh)
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨?_, ih', fun p hp q hq heq => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
            and_true, List.nodup_nil, not_or]
          exact ⟨⟨h1, h2⟩, h3, id⟩
        · subst heq
          have hp2 : p.2 = n + g.1.1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> rfl
          obtain ⟨e, he_fm, rfl⟩ := List.mem_map.mp hq
          obtain ⟨h, hh_rest, he_in⟩ := List.mem_flatMap.mp he_fm
          have hq2 : e.2.1 = n + h.1.1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
            rcases he_in with rfl | rfl | rfl <;> rfl
          have hgid : h.1.1 = g.1.1 := by omega
          exact hg_not (List.mem_map.mpr ⟨h, hh_rest, hgid⟩)
    exact haux active hnd_a fun g hg =>
      let ⟨_, _, _, h1, h2, h3, _⟩ := hmaj g hg; ⟨h1, h2, h3⟩
  have hE_ok : ∀ e ∈ G.2.2, e.1 < e.2.1 ∧ e.1 ∈ G.1 ∧ e.2.1 ∈ G.1 ∧
      G.2.1.getD e.1 false ≠ G.2.1.getD e.2.1 false := by
    intro e he
    obtain ⟨g, hg, he_in⟩ := List.mem_flatMap.mp he
    obtain ⟨hgm, hu, hv_i, hw_i⟩ := hg_bnd g hg
    obtain ⟨heu1, hev1, hew1, _, _, _, _⟩ := hmaj g hg
    have hg_mem_V : n + g.1.1 ∈ G.1 := List.mem_append_right _ (List.mem_map_of_mem hg)
    have hroot_mem : ∀ {i : ℕ} (hi : i < n),
        (vm.getD i (false, (false, 0))).1 = true →
        (vm.getD i (false, (false, 0))).2.2 < n ∧
          (vm.getD i (false, (false, 0))).2.2 ∈ G.1 := by
      intro i hi h1
      obtain ⟨hlt, hrt⟩ := hv.2 i hi h1
      exact ⟨hlt, List.mem_append_left _ ((mem_activeRoots_iff hv).mpr ⟨hlt, hrt⟩)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
    rcases he_in with rfl | rfl | rfl
    · obtain ⟨hlt, hmV⟩ := hroot_mem hu heu1
      exact ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right n g.1.1), hmV, hg_mem_V,
        by rw [hcol_lt _ hlt, hcol_ge _ hgm]; decide⟩
    · obtain ⟨hlt, hmV⟩ := hroot_mem hv_i hev1
      exact ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right n g.1.1), hmV, hg_mem_V,
        by rw [hcol_lt _ hlt, hcol_ge _ hgm]; decide⟩
    · obtain ⟨hlt, hmV⟩ := hroot_mem hw_i hew1
      exact ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right n g.1.1), hmV, hg_mem_V,
        by rw [hcol_lt _ hlt, hcol_ge _ hgm]; decide⟩
  exact ⟨hnd_V, hV_lt, hnd_E, hE_ok⟩

theorem validDense_buildMaj3WGraph {n m : ℕ} {vm : List VarVal} {active : List Gate3}
    (hv : ValidVarMap n vm) (hnd_a : (active.map fun g => g.1.1).Nodup)
    (hg_bnd : ∀ g ∈ active, g.1.1 < m ∧ g.1.2.1 < n ∧ g.1.2.2.1 < n ∧ g.1.2.2.2 < n)
    (hcnt : (activeRoots vm).length < active.length)
    (hmaj : ∀ g ∈ active,
      let eu := vm.getD g.1.2.1 (false, (false, 0))
      let ev := vm.getD g.1.2.2.1 (false, (false, 0))
      let ew := vm.getD g.1.2.2.2 (false, (false, 0))
      eu.1 = true ∧ ev.1 = true ∧ ew.1 = true ∧
        eu.2.2 ≠ ev.2.2 ∧ eu.2.2 ≠ ew.2.2 ∧ ev.2.2 ≠ ew.2.2 ∧ g.2 = maj3TT) :
    ValidDense (buildMaj3WGraph n m vm active) := by
  set G := buildMaj3WGraph n m vm active
  set roots := activeRoots vm
  have hG : ValidWGraph G := validWGraph_buildMaj3WGraph hv hnd_a hg_bnd hmaj
  have hE_len : G.2.2.length = 3 * active.length := by
    have haux : ∀ gs : List Gate3,
        (gs.flatMap fun g =>
          let eu := vm.getD g.1.2.1 (false, (false, 0))
          let ev := vm.getD g.1.2.2.1 (false, (false, 0))
          let ew := vm.getD g.1.2.2.2 (false, (false, 0))
          let gv := n + g.1.1
          [(eu.2.2, (gv, eu.2.1)), (ev.2.2, (gv, ev.2.1)), (ew.2.2, (gv, ew.2.1))]).length =
        3 * gs.length := by
      intro gs; induction gs with
      | nil => simp
      | cons g rest ih =>
        rw [List.flatMap_cons, List.length_append, ih]
        simp only [List.length_cons, List.length_nil]
        omega
    exact haux active
  have hV_len : G.1.length = roots.length + active.length := by
    simp [G, buildMaj3WGraph_fst, roots]
  have hV_ge2 : 2 ≤ G.1.length := by
    cases ha : active with
    | nil => simp [ha] at hcnt
    | cons g _ =>
      have hg : g ∈ active := by simp [ha]
      obtain ⟨_, hu, hv_i, _⟩ := hg_bnd g hg
      obtain ⟨heu1, hev1, _, hne, _, _, _⟩ := hmaj g hg
      obtain ⟨h1_lt, h1_rt⟩ := hv.2 g.1.2.1 hu heu1
      obtain ⟨h2_lt, h2_rt⟩ := hv.2 g.1.2.2.1 hv_i hev1
      have hm1 : (vm.getD g.1.2.1 (false, (false, 0))).2.2 ∈ roots :=
        (mem_activeRoots_iff hv).mpr ⟨h1_lt, h1_rt⟩
      have hm2 : (vm.getD g.1.2.2.1 (false, (false, 0))).2.2 ∈ roots :=
        (mem_activeRoots_iff hv).mpr ⟨h2_lt, h2_rt⟩
      have hr2 : 2 ≤ roots.length := by
        cases hr : roots with
        | nil => rw [hr] at hm1; cases hm1
        | cons a t =>
          cases t with
          | nil =>
            rw [hr, List.mem_singleton] at hm1 hm2
            exact absurd (hm1.trans hm2.symm) hne
          | cons _ _ => simp
      omega
  exact ⟨hG, hV_ge2, by omega⟩

private theorem edgeWeight_add_mod4 (s t : Bool) :
    (boolWeight s + boolWeight t) % 4 = if s == t then 2 else 0 := by
  cases s <;> cases t <;> decide

theorem cycleStepRecords_spec {n m : ℕ} {vm : List VarVal} {active : List Gate3}
    (hv : ValidVarMap n vm) (hnd_a : (active.map fun g => g.1.1).Nodup)
    (hg_bnd : ∀ g ∈ active, g.1.1 < m ∧ g.1.2.1 < n ∧ g.1.2.2.1 < n ∧ g.1.2.2.2 < n)
    (hmaj : ∀ g ∈ active,
      let eu := vm.getD g.1.2.1 (false, (false, 0))
      let ev := vm.getD g.1.2.2.1 (false, (false, 0))
      let ew := vm.getD g.1.2.2.2 (false, (false, 0))
      eu.1 = true ∧ ev.1 = true ∧ ew.1 = true ∧
        eu.2.2 ≠ ev.2.2 ∧ eu.2.2 ≠ ew.2.2 ∧ ev.2.2 ≠ ew.2.2 ∧ g.2 = maj3TT)
    {cyc : List ℕ}
    (hcyc : IsZeroMod4Cycle (buildMaj3WGraph n m vm active) cyc) :
    let recs := cycleStepRecords n vm active cyc
    2 ≤ recs.length ∧
      (recs.map fun r => r.1.1).Nodup ∧
      (recs.map fun r => r.2.1.1).Nodup ∧
      (∀ r ∈ recs,
        (∃ g ∈ active, g.1.1 = r.1.1) ∧
        r.2.1.1 ∈ activeRoots vm ∧
        r.2.2.1 ∈ activeRoots vm) ∧
      (∀ (x : Fin n → Bool), VarMapSatisfied vm x →
        (∀ r ∈ recs, ∀ g ∈ active, g.1.1 = r.1.1 →
          ∀ (hu : g.1.2.1 < n) (hv_i : g.1.2.2.1 < n) (hw_i : g.1.2.2.2 < n),
            evalTT3 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2.1, hv_i⟩) (x ⟨g.1.2.2.2, hw_i⟩) = r.1.2) →
        let x0 := recs.head?.elim 0 fun r => r.2.1.1
        ∃ (hx0 : x0 < n),
          (∀ r ∈ recs, ∀ (hxk : r.2.1.1 < n), x ⟨r.2.1.1, hxk⟩ = (x ⟨x0, hx0⟩ == r.2.1.2)) ∧
          (∀ r ∈ recs, ∀ (huk : r.2.2.1 < n), x ⟨r.2.2.1, huk⟩ = r.2.2.2)) := by
  set G := buildMaj3WGraph n m vm active
  have hG : ValidWGraph G := validWGraph_buildMaj3WGraph hv hnd_a hg_bnd hmaj
  set cyc' := if cyc.headD 0 < n then cyc else rotateLeft cyc 1
  -- `cyc'` is also a `0 (mod 4)` simple cycle in `G`, starting at a vertex `< n`!
  have hcyc'_ok : IsZeroMod4Cycle G cyc' ∧ cyc'.headD 0 < n := by
    have hne : cyc ≠ [] := by intro h; have := hcyc.1.1; simp [h] at this
    by_cases hh : cyc.headD 0 < n
    · have hcyc'_eq : cyc' = cyc := by simp only [cyc', hh, ↓reduceIte]
      rw [hcyc'_eq]; exact ⟨hcyc, hh⟩
    · simp only [cyc', hh, ↓reduceIte]
      have hrot_sc : IsSimpleCycle G (rotateLeft cyc 1) ∧
          cycleWeight G.2.2 (rotateLeft cyc 1) = cycleWeight G.2.2 cyc :=
        isSimpleCycle_rotateLeft hcyc.1 1 (by have := hcyc.1.1; omega)
      have h0_lt : (rotateLeft cyc 1).headD 0 < n := by
        cases hc_def : cyc with
        | nil => exact absurd hc_def hne
        | cons a r =>
          cases r with
          | nil => have := hcyc.1.1; simp [hc_def] at this
          | cons b s =>
            have hab : hasEdge G.2.2 a b = true :=
              hcyc.1.2.2.2 (a, b) (by simp [hc_def])
            obtain ⟨e, he, hm⟩ := hasEdge_iff.mp hab
            obtain ⟨g, hg, he_in⟩ := List.mem_flatMap.mp he
            obtain ⟨_, hu, hv_i, hw_i⟩ := hg_bnd g hg
            obtain ⟨heu1, hev1, hew1, _, _, _, _⟩ := hmaj g hg
            have he_bip : e.1 < n ∧ n ≤ e.2.1 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
              rcases he_in with rfl | rfl | rfl
              · exact ⟨(hv.2 _ hu heu1).1, Nat.le_add_right n g.1.1⟩
              · exact ⟨(hv.2 _ hv_i hev1).1, Nat.le_add_right n g.1.1⟩
              · exact ⟨(hv.2 _ hw_i hew1).1, Nat.le_add_right n g.1.1⟩
            simp only [hc_def, List.headD_cons] at hh
            rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd he_bip.1 hh
            · simp [rotateLeft_one_cons, he_bip.1]
      refine ⟨⟨hrot_sc.1, ?_, ?_⟩, h0_lt⟩
      · have hlen := hcyc.2.1; simp; omega
      · rw [hrot_sc.2]; exact hcyc.2.2
  -- Even length `cyc'.length = 2 * L` with `L ≥ 2`.
  have hcyc'_even : cyc'.length % 2 = 0 := (cycleWeight_even hG hcyc'_ok.1.1).2.1
  set L := cyc'.length / 2
  have h2L : 2 * L = cyc'.length := by omega
  have hL2 : 2 ≤ L := by have := hcyc'_ok.1.2.1; omega
  -- Adjacent vertices in `cyc'` alternate `< n` (even indices) and `≥ n` (odd indices).
  have hedge_bip : ∀ {a b : ℕ}, hasEdge G.2.2 a b = true → (a < n ↔ n ≤ b) := by
    intro a b hab
    obtain ⟨e, he, hm⟩ := hasEdge_iff.mp hab
    obtain ⟨g, hg, he_in⟩ := List.mem_flatMap.mp he
    obtain ⟨_, hu, hv_i, hw_i⟩ := hg_bnd g hg
    obtain ⟨heu1, hev1, hew1, _, _, _, _⟩ := hmaj g hg
    have he_bip : e.1 < n ∧ n ≤ e.2.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
      rcases he_in with rfl | rfl | rfl
      · exact ⟨(hv.2 _ hu heu1).1, Nat.le_add_right n g.1.1⟩
      · exact ⟨(hv.2 _ hv_i hev1).1, Nat.le_add_right n g.1.1⟩
      · exact ⟨(hv.2 _ hw_i hew1).1, Nat.le_add_right n g.1.1⟩
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hpair_adj : ∀ (i : ℕ) (hi : i < cyc'.length),
      hasEdge G.2.2 (cyc'.getD i 0) (cyc'.getD ((i + 1) % cyc'.length) 0) = true := by
    intro i hi
    apply hcyc'_ok.1.1.2.2.2 (_, _)
    have haux : ∀ (l : List ℕ) (k : ℕ) (hk : k + 1 < l.length),
        (l[k], l[k + 1]) ∈ pathAdjPairs l := by
      intro l; induction l with
      | nil => intro k hk; simp at hk
      | cons a r ihr =>
        cases r with
        | nil => intro k hk; simp at hk
        | cons b s =>
          intro k hk; cases k with
          | zero => simp
          | succ k => exact List.mem_cons_of_mem _ (ihr k (by simpa using hk))
    cases hce : cyc' with
    | nil => simp [hce] at hi
    | cons a r =>
      have hlen_c : (a :: r).length = cyc'.length := by rw [hce]
      have hi' : i < (a :: r).length := hlen_c.symm ▸ hi
      have hlen_app : (a :: r ++ [a]).length = (a :: r).length + 1 := by simp
      by_cases hlast : i + 1 < (a :: r).length
      · have hmod : (i + 1) % (a :: r).length = i + 1 := Nat.mod_eq_of_lt hlast
        rw [hmod]
        simp only [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hlast]
        have hmem := haux (a :: r ++ [a]) i (by rw [hlen_app]; omega)
        simp only [cycleAdjPairs_cons]
        have h1 : (a :: r ++ [a])[i]'(by rw [hlen_app]; omega) = (a :: r)[i]'hi' :=
          List.getElem_append_left hi'
        have h2 : (a :: r ++ [a])[i + 1]'(by rw [hlen_app]; omega) = (a :: r)[i + 1]'hlast :=
          List.getElem_append_left hlast
        rw [h1, h2] at hmem; exact hmem
      · have hmod : (i + 1) % (a :: r).length = 0 := by
          rw [show i + 1 = (a :: r).length by omega, Nat.mod_self]
        rw [hmod]
        simp only [List.getElem?_eq_getElem hi',
          List.getElem?_eq_getElem (by simp : 0 < (a :: r).length)]
        have hmem := haux (a :: r ++ [a]) i (by rw [hlen_app]; omega)
        simp only [cycleAdjPairs_cons]
        have h1 : (a :: r ++ [a])[i]'(by rw [hlen_app]; omega) = (a :: r)[i]'hi' :=
          List.getElem_append_left hi'
        have h2 : (a :: r ++ [a])[i + 1]'(by rw [hlen_app]; omega) = a := by
          have hge : (a :: r).length ≤ i + 1 := by omega
          rw [List.getElem_append_right hge]
          simp
        rw [h1, h2] at hmem; exact hmem
  have halt : ∀ i < cyc'.length,
      (i % 2 = 0 → cyc'.getD i 0 < n) ∧ (i % 2 = 1 → n ≤ cyc'.getD i 0) := by
    intro i
    induction i with
    | zero =>
      intro _; refine ⟨fun _ => ?_, by omega⟩
      cases hce : cyc' with
      | nil => have := hcyc'_ok.1.1.1; simp [hce] at this
      | cons a r => simpa [hce] using hcyc'_ok.2
    | succ i ih =>
      intro hi
      obtain ⟨h0, h1⟩ := ih (by omega)
      have hadj := hpair_adj i (by omega)
      have hmod : (i + 1) % cyc'.length = i + 1 := Nat.mod_eq_of_lt hi
      rw [hmod] at hadj
      have hbip := hedge_bip hadj
      refine ⟨fun hev => ?_, fun hodd => ?_⟩
      · have : n ≤ cyc'.getD i 0 := h1 (by omega)
        by_contra hge; exact absurd (hbip.mpr (Nat.le_of_not_lt hge)) (by omega)
      · exact hbip.mp (h0 (by omega))
  -- Extract gate `g ∈ active` and edge weights for each odd vertex `cyc'[2k+1]`.
  have hstep_info : ∀ k < L,
      let xk := cyc'.getD (2 * k) 0
      let gk := cyc'.getD (2 * k + 1) 0
      let xNext := cyc'.getD ((2 * k + 2) % cyc'.length) 0
      let jk := gk - n
      xk ∈ activeRoots vm ∧ xNext ∈ activeRoots vm ∧ xk ≠ xNext ∧
        ∃ g ∈ active, g.1.1 = jk ∧ (active.find? fun h => h.1.1 == jk) = some g ∧
          let eu := vm.getD g.1.2.1 (false, (false, 0))
          let ev := vm.getD g.1.2.2.1 (false, (false, 0))
          let ew := vm.getD g.1.2.2.2 (false, (false, 0))
          let lits := [eu, ev, ew]
          let sk := (lits.find? fun e => e.2.2 == xk).elim true fun e => e.2.1
          let tk := (lits.find? fun e => e.2.2 == xNext).elim true fun e => e.2.1
          let third := (lits.find? fun e => e.2.2 != xk && e.2.2 != xNext).getD (false, (false, 0))
          (edgeWeightOf G.2.2 xk gk = boolWeight sk) ∧
          (edgeWeightOf G.2.2 gk xNext = boolWeight tk) ∧
          third.2.2 ∈ activeRoots vm ∧
          ∀ (x : Fin n → Bool) (hs : VarMapSatisfied vm x)
            (hu : g.1.2.1 < n) (hv_i : g.1.2.2.1 < n) (hw_i : g.1.2.2.2 < n)
            (hxk : xk < n) (hxn : xNext < n) (hth : third.2.2 < n),
            evalTT3 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2.1, hv_i⟩) (x ⟨g.1.2.2.2, hw_i⟩) =
              evalTT3 maj3TT (x ⟨xk, hxk⟩ == sk) (x ⟨xNext, hxn⟩ == tk)
                (x ⟨third.2.2, hth⟩ == third.2.1) := by
    intro k hk
    set xk := cyc'.getD (2 * k) 0
    set gk := cyc'.getD (2 * k + 1) 0
    set xNext := cyc'.getD ((2 * k + 2) % cyc'.length) 0
    set jk := gk - n
    have h2k_lt : 2 * k < cyc'.length := by omega
    have h2k1_lt : 2 * k + 1 < cyc'.length := by omega
    have h2k2_lt : (2 * k + 2) % cyc'.length < cyc'.length := Nat.mod_lt _ (by omega)
    have hxk_lt : xk < n := (halt (2 * k) h2k_lt).1 (by omega)
    have hgk_ge : n ≤ gk := (halt (2 * k + 1) h2k1_lt).2 (by omega)
    have hxNext_lt : xNext < n := (halt _ h2k2_lt).1 (by
      by_cases hlast : 2 * k + 2 < cyc'.length
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · rw [show 2 * k + 2 = cyc'.length by omega, Nat.mod_self])
    have hmem_V : ∀ i (hi : i < cyc'.length), cyc'.getD i 0 ∈ G.1 := fun i hi => by
      rw [List.getD_eq_getElem _ _ hi]; exact hcyc'_ok.1.1.2.2.1 _ (List.getElem_mem hi)
    have hxk_ar : xk ∈ activeRoots vm := by
      rcases List.mem_append.mp (hmem_V (2 * k) h2k_lt) with hr | hg
      · exact hr
      · obtain ⟨g, _, hgeq⟩ := List.mem_map.mp hg; omega
    have hxNext_ar : xNext ∈ activeRoots vm := by
      rcases List.mem_append.mp (hmem_V _ h2k2_lt) with hr | hg
      · exact hr
      · obtain ⟨g, _, hgeq⟩ := List.mem_map.mp hg; omega
    have hxk_ne_xn : xk ≠ xNext := by
      intro heq
      change cyc'.getD (2 * k) 0 = cyc'.getD ((2 * k + 2) % cyc'.length) 0 at heq
      rw [List.getD_eq_getElem _ _ h2k_lt, List.getD_eq_getElem _ _ h2k2_lt] at heq
      have hidx : 2 * k = (2 * k + 2) % cyc'.length := congrArg Fin.val
        (List.nodup_iff_injective_getElem.mp hcyc'_ok.1.1.2.1
          (a₁ := ⟨2 * k, h2k_lt⟩) (a₂ := ⟨(2 * k + 2) % cyc'.length, h2k2_lt⟩) heq)
      by_cases hlast : 2 * k + 2 < cyc'.length
      · rw [Nat.mod_eq_of_lt hlast] at hidx; omega
      · have : 2 * k + 2 = cyc'.length := by omega
        rw [this, Nat.mod_self] at hidx; omega
    have hgk_in : gk ∈ active.map fun g => n + g.1.1 := by
      rcases List.mem_append.mp (hmem_V (2 * k + 1) h2k1_lt) with hr | hg
      · have := ((mem_activeRoots_iff hv).mp hr).1; omega
      · exact hg
    obtain ⟨g, hg_mem, hg_eq⟩ := List.mem_map.mp hgk_in
    have hjk_eq : g.1.1 = jk := by omega
    have hfind_g : (active.find? fun h => h.1.1 == jk) = some g := by
      cases hf : active.find? fun h => h.1.1 == jk with
      | none =>
        have := List.find?_eq_none.mp hf g hg_mem
        simp [hjk_eq] at this
      | some h =>
        have hh_m := List.mem_of_find?_eq_some hf
        have hf_p := List.find?_some hf
        have hh_id : h.1.1 = g.1.1 := (beq_iff_eq.mp hf_p).trans hjk_eq.symm
        obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp hh_m
        obtain ⟨i2, hi2, hi2_eq⟩ := List.mem_iff_getElem.mp hg_mem
        have hidx : i1 = i2 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_a
          (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩)
          (by simp [hi1_eq, hi2_eq, hh_id]))
        have : h = g := by subst hidx; exact hi1_eq.symm.trans hi2_eq
        rw [this]
    have he1_adj : hasEdge G.2.2 xk gk = true := by
      have := hpair_adj (2 * k) h2k_lt
      rwa [Nat.mod_eq_of_lt h2k1_lt] at this
    have he2_adj : hasEdge G.2.2 gk xNext = true := hpair_adj (2 * k + 1) h2k1_lt
    set eu := vm.getD g.1.2.1 (false, (false, 0))
    set ev := vm.getD g.1.2.2.1 (false, (false, 0))
    set ew := vm.getD g.1.2.2.2 (false, (false, 0))
    have hmaj_g : eu.1 = true ∧ ev.1 = true ∧ ew.1 = true ∧
        eu.2.2 ≠ ev.2.2 ∧ eu.2.2 ≠ ew.2.2 ∧ ev.2.2 ≠ ew.2.2 ∧ g.2 = maj3TT := hmaj g hg_mem
    obtain ⟨heu1, hev1, hew1, hne12, hne13, hne23, hgmaj⟩ := hmaj_g
    obtain ⟨_, hu_lt, hv_lt, hw_lt⟩ := hg_bnd g hg_mem
    have hlits_in_G : ∀ r p, ((r, (gk, p)) : WEdge) ∈ G.2.2 ↔
        (r = eu.2.2 ∧ p = eu.2.1) ∨ (r = ev.2.2 ∧ p = ev.2.1) ∨ (r = ew.2.2 ∧ p = ew.2.1) := by
      intro r p
      constructor
      · intro hm
        obtain ⟨h, hh_act, hh_in⟩ := List.mem_flatMap.mp hm
        have hhg : h = g := by
          have hid : h.1.1 = g.1.1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hh_in
            rcases hh_in with h1 | h1 | h1 <;>
              (have := congrArg (fun e : WEdge => e.2.1) h1; dsimp only at this; omega)
          obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp hh_act
          obtain ⟨i2, hi2, hi2_eq⟩ := List.mem_iff_getElem.mp hg_mem
          have hidx : i1 = i2 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_a
            (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩)
            (by simp [hi1_eq, hi2_eq, hid]))
          subst hidx; exact hi1_eq.symm.trans hi2_eq
        subst hhg
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hh_in
        rcases hh_in with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact List.mem_flatMap.mpr ⟨g, hg_mem, by simp [eu, hg_eq]⟩
        · exact List.mem_flatMap.mpr ⟨g, hg_mem, by simp [ev, hg_eq]⟩
        · exact List.mem_flatMap.mpr ⟨g, hg_mem, by simp [ew, hg_eq]⟩
    have hmem_lit : ∀ r < n, hasEdge G.2.2 r gk = true →
        r = eu.2.2 ∨ r = ev.2.2 ∨ r = ew.2.2 := by
      intro r hr hadj
      obtain ⟨e, he, hm⟩ := hasEdge_iff.mp hadj
      have he_eq : e = (r, (gk, e.2.2)) := by
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 (Prod.ext h2 rfl)
        · exfalso; have := (hG.2.2.2 e he).1; omega
      rw [he_eq] at he
      rcases (hlits_in_G r e.2.2).mp he with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    have hxk_in : xk = eu.2.2 ∨ xk = ev.2.2 ∨ xk = ew.2.2 := hmem_lit xk hxk_lt he1_adj
    have hxn_in : xNext = eu.2.2 ∨ xNext = ev.2.2 ∨ xNext = ew.2.2 :=
      hmem_lit xNext hxNext_lt (by rwa [hasEdge_comm])
    have hew_edge : ∀ r p, ((r, (gk, p)) : WEdge) ∈ G.2.2 →
        edgeWeightOf G.2.2 r gk = boolWeight p ∧
        edgeWeightOf G.2.2 gk r = boolWeight p := by
      intro r p hm
      have h1 := edgeWeightOf_of_mem hG hm
      exact ⟨h1, (edgeWeightOf_comm G.2.2 gk r).trans h1⟩
    have har_u : eu.2.2 ∈ activeRoots vm := (mem_activeRoots_iff hv).mpr (hv.2 _ hu_lt heu1)
    have har_v : ev.2.2 ∈ activeRoots vm := (mem_activeRoots_iff hv).mpr (hv.2 _ hv_lt hev1)
    have har_w : ew.2.2 ∈ activeRoots vm := (mem_activeRoots_iff hv).mpr (hv.2 _ hw_lt hew1)
    refine ⟨hxk_ar, hxNext_ar, hxk_ne_xn, g, hg_mem, hjk_eq, hfind_g, ?_⟩
    have haux_6 : ∀ (e1 e2 e3 : VarVal),
        (e1 = eu ∧ e2 = ev ∧ e3 = ew ∨ e1 = eu ∧ e2 = ew ∧ e3 = ev ∨
         e1 = ev ∧ e2 = eu ∧ e3 = ew ∨ e1 = ev ∧ e2 = ew ∧ e3 = eu ∨
         e1 = ew ∧ e2 = eu ∧ e3 = ev ∨ e1 = ew ∧ e2 = ev ∧ e3 = eu) →
        xk = e1.2.2 → xNext = e2.2.2 →
        (edgeWeightOf G.2.2 xk gk =
          boolWeight (([eu, ev, ew].find? fun e => e.2.2 == xk).elim true (·.2.1))) ∧
        (edgeWeightOf G.2.2 gk xNext =
          boolWeight (([eu, ev, ew].find? fun e => e.2.2 == xNext).elim true (·.2.1))) ∧
        (([eu, ev, ew].find? fun e => e.2.2 != xk && e.2.2 != xNext).getD
          (false, (false, 0))).2.2 ∈ activeRoots vm ∧
        ∀ (x : Fin n → Bool) (_ : VarMapSatisfied vm x)
          (hu : g.1.2.1 < n) (hv_i : g.1.2.2.1 < n) (hw_i : g.1.2.2.2 < n)
          (hxk : xk < n) (hxn : xNext < n)
          (hth : (([eu, ev, ew].find? fun e => e.2.2 != xk && e.2.2 != xNext).getD
            (false, (false, 0))).2.2 < n),
          evalTT3 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2.1, hv_i⟩) (x ⟨g.1.2.2.2, hw_i⟩) =
            evalTT3 maj3TT
              (x ⟨xk, hxk⟩ == ([eu, ev, ew].find? fun e => e.2.2 == xk).elim true (·.2.1))
              (x ⟨xNext, hxn⟩ == ([eu, ev, ew].find? fun e => e.2.2 == xNext).elim true (·.2.1))
              (x ⟨(([eu, ev, ew].find? fun e => e.2.2 != xk && e.2.2 != xNext).getD
                (false, (false, 0))).2.2, hth⟩ ==
                (([eu, ev, ew].find? fun e => e.2.2 != xk && e.2.2 != xNext).getD
                  (false, (false, 0))).2.1) := by
      intro e1 e2 e3 hperm hxk_e1 hxn_e2
      have hfind_all : ([eu, ev, ew].find? fun e => e.2.2 == xk) = some e1 ∧
          ([eu, ev, ew].find? fun e => e.2.2 == xNext) = some e2 ∧
          ([eu, ev, ew].find? fun e => e.2.2 != xk && e.2.2 != xNext) = some e3 := by
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simp [hxk_e1, hxn_e2, bne, hne12, hne13, hne23, hne12.symm, hne13.symm, hne23.symm]
      rw [hfind_all.1, hfind_all.2.1, hfind_all.2.2]
      simp only [Option.elim_some, Option.getD_some]
      have hm1 : ((e1.2.2, (gk, e1.2.1)) : WEdge) ∈ G.2.2 := (hlits_in_G _ _).mpr (by
        rcases hperm with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
          ⟨rfl, _, _⟩ <;> simp)
      have hm2 : ((e2.2.2, (gk, e2.2.1)) : WEdge) ∈ G.2.2 := (hlits_in_G _ _).mpr (by
        rcases hperm with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
          ⟨_, rfl, _⟩ <;> simp)
      have har3 : e3.2.2 ∈ activeRoots vm := by
        rcases hperm with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨_, _, rfl⟩ <;> assumption
      refine ⟨hxk_e1 ▸ (hew_edge _ _ hm1).1, hxn_e2 ▸ (hew_edge _ _ hm2).2, har3,
        fun x hs hu hv_i hw_i hxk hxn hth => ?_⟩
      have hxu : x ⟨g.1.2.1, hu⟩ = (x ⟨eu.2.2, (hv.2 _ hu heu1).1⟩ == eu.2.1) := by
        have h := hs ⟨g.1.2.1, hu⟩
        change x ⟨g.1.2.1, hu⟩ = evalVarVal x eu at h
        have hlt : eu.2.2 < n := (hv.2 _ hu heu1).1
        simp only [evalVarVal_eq_ite, heu1, ↓reduceIte] at h
        simp only [hlt, ↓reduceDIte] at h; exact h
      have hxv : x ⟨g.1.2.2.1, hv_i⟩ = (x ⟨ev.2.2, (hv.2 _ hv_i hev1).1⟩ == ev.2.1) := by
        have h := hs ⟨g.1.2.2.1, hv_i⟩
        change x ⟨g.1.2.2.1, hv_i⟩ = evalVarVal x ev at h
        have hlt : ev.2.2 < n := (hv.2 _ hv_i hev1).1
        simp only [evalVarVal_eq_ite, hev1, ↓reduceIte] at h
        simp only [hlt, ↓reduceDIte] at h; exact h
      have hxw : x ⟨g.1.2.2.2, hw_i⟩ = (x ⟨ew.2.2, (hv.2 _ hw_i hew1).1⟩ == ew.2.1) := by
        have h := hs ⟨g.1.2.2.2, hw_i⟩
        change x ⟨g.1.2.2.2, hw_i⟩ = evalVarVal x ew at h
        have hlt : ew.2.2 < n := (hv.2 _ hw_i hew1).1
        simp only [evalVarVal_eq_ite, hew1, ↓reduceIte] at h
        simp only [hlt, ↓reduceDIte] at h; exact h
      rw [hgmaj, hxu, hxv, hxw]
      have hx_eq1 : x ⟨xk, hxk⟩ = x ⟨e1.2.2, hxk_e1 ▸ hxk⟩ := congrArg x (Fin.ext hxk_e1)
      have hx_eq2 : x ⟨xNext, hxn⟩ = x ⟨e2.2.2, hxn_e2 ▸ hxn⟩ := congrArg x (Fin.ext hxn_e2)
      rw [hx_eq1, hx_eq2]
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        cases x ⟨eu.2.2, (hv.2 _ hu heu1).1⟩ == eu.2.1 <;>
        cases x ⟨ev.2.2, (hv.2 _ hv_i hev1).1⟩ == ev.2.1 <;>
        cases x ⟨ew.2.2, (hv.2 _ hw_i hew1).1⟩ == ew.2.1 <;>
        rfl
    rcases hxk_in with h1 | h1 | h1 <;> rcases hxn_in with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hxk_ne_xn
    · exact haux_6 eu ev ew (Or.inl ⟨rfl, rfl, rfl⟩) h1 h2
    · exact haux_6 eu ew ev (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h1 h2
    · exact haux_6 ev eu ew (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) h1 h2
    · exact absurd (h1.trans h2.symm) hxk_ne_xn
    · exact haux_6 ev ew eu (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) h1 h2
    · exact haux_6 ew eu ev (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) h1 h2
    · exact haux_6 ew ev eu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) h1 h2
    · exact absurd (h1.trans h2.symm) hxk_ne_xn
  -- Analyze the fold building `cycleStepRecords` on `k = 0, …, L - 1`.
  let foldStep (st : Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)))) (k : ℕ) :
      Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) :=
    let ck := st.1
    let xk := cyc'.getD (2 * k) 0
    let gk := cyc'.getD (2 * k + 1) 0
    let xNext := cyc'.getD ((2 * k + 2) % cyc'.length) 0
    let jk := gk - n
    let g := (active.find? fun h => h.1.1 == jk).getD ((0, (0, (0, 0))), maj3TT)
    let eu := vm.getD g.1.2.1 (false, (false, 0))
    let ev := vm.getD g.1.2.2.1 (false, (false, 0))
    let ew := vm.getD g.1.2.2.2 (false, (false, 0))
    let lits := [eu, ev, ew]
    let sk := (lits.find? fun e => e.2.2 == xk).elim true fun e => e.2.1
    let tk := (lits.find? fun e => e.2.2 == xNext).elim true fun e => e.2.1
    let third := (lits.find? fun e => e.2.2 != xk && e.2.2 != xNext).getD (false, (false, 0))
    let bk := !(sk == ck)
    let cNext := !(ck == (sk == tk))
    let uk := third.2.2
    let dk := (bk == third.2.1)
    (cNext, st.2 ++ [((jk, bk), ((xk, ck), (uk, dk)))])
  let stepWt (k : ℕ) : ℕ :=
    edgeWeightOf G.2.2 (cyc'.getD (2 * k) 0) (cyc'.getD (2 * k + 1) 0) +
      edgeWeightOf G.2.2 (cyc'.getD (2 * k + 1) 0) (cyc'.getD ((2 * k + 2) % cyc'.length) 0)
  have hfold_inv : ∀ r ≤ L,
      let st := (List.range r).foldl foldStep (true, [])
      st.2.length = r ∧
      (st.1 = decide (((List.range r).map stepWt).sum % 4 = 0)) ∧
      (∀ k (hk : k < st.2.length),
        let rItem := st.2[k]'hk
        let xk := cyc'.getD (2 * k) 0
        let gk := cyc'.getD (2 * k + 1) 0
        let xNext := cyc'.getD ((2 * k + 2) % cyc'.length) 0
        let g := (active.find? fun h => h.1.1 == gk - n).getD ((0, (0, (0, 0))), maj3TT)
        let lits := [vm.getD g.1.2.1 (false, (false, 0)),
          vm.getD g.1.2.2.1 (false, (false, 0)), vm.getD g.1.2.2.2 (false, (false, 0))]
        let sk := (lits.find? fun e => e.2.2 == xk).elim true fun e => e.2.1
        let tk := (lits.find? fun e => e.2.2 == xNext).elim true fun e => e.2.1
        let third := (lits.find? fun e => e.2.2 != xk && e.2.2 != xNext).getD (false, (false, 0))
        rItem.1.1 = gk - n ∧ rItem.2.1.1 = xk ∧ rItem.2.2.1 = third.2.2 ∧
        rItem.1.2 = !(sk == rItem.2.1.2) ∧ rItem.2.2.2 = (rItem.1.2 == third.2.1) ∧
        (if hk1 : k + 1 < st.2.length then (st.2[k + 1]'hk1).2.1.2 else st.1) =
          !(rItem.2.1.2 == (sk == tk))) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨rfl, rfl, fun k hk => by simp at hk⟩
    | succ r ihr =>
      intro hrL
      obtain ⟨hlen_r, hc_r, hrec_r⟩ := ihr (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range r).foldl foldStep (true, [])
      obtain ⟨_, _, _, g, hg_act, hjk_eq, hfind_g, hwt1, hwt2, _, _⟩ := hstep_info r (by omega)
      have hsum_even : ((List.range r).map stepWt).sum % 2 = 0 := by
        have haux : ∀ m ≤ r, ((List.range m).map stepWt).sum % 2 = 0 := by
          intro m; induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            obtain ⟨_, _, _, _, _, _, _, hw1, hw2, _, _⟩ := hstep_info m (by omega)
            have hsw : stepWt m % 2 = 0 := by
              dsimp only [stepWt]; rw [hw1, hw2]
              cases _ : ([vm.getD _ _, vm.getD _ _, vm.getD _ _].find? _).elim true _ <;>
                cases _ : ([vm.getD _ _, vm.getD _ _, vm.getD _ _].find? _).elim true _ <;>
                simp
            have := ihm (by omega); omega
        exact haux r le_rfl
      have hwt_r : stepWt r % 4 =
          if ((([vm.getD g.1.2.1 (false, (false, 0)),
              vm.getD g.1.2.2.1 (false, (false, 0)),
              vm.getD g.1.2.2.2 (false, (false, 0))].find? fun e =>
                e.2.2 == cyc'.getD (2 * r) 0).elim true fun e => e.2.1) ==
              (([vm.getD g.1.2.1 (false, (false, 0)),
              vm.getD g.1.2.2.1 (false, (false, 0)),
              vm.getD g.1.2.2.2 (false, (false, 0))].find? fun e =>
                e.2.2 == cyc'.getD ((2 * r + 2) % cyc'.length) 0).elim true fun e => e.2.1))
          then 2 else 0 := by
        dsimp only [stepWt]; rw [hwt1, hwt2]; exact edgeWeight_add_mod4 _ _
      refine ⟨by simp [foldStep, hlen_r], ?_, fun k hk => ?_⟩
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        dsimp only [foldStep]
        rw [hfind_g, Option.getD_some, hc_r]
        set S := ((List.range r).map stepWt).sum
        set bflip := ((([vm.getD g.1.2.1 (false, (false, 0)),
              vm.getD g.1.2.2.1 (false, (false, 0)),
              vm.getD g.1.2.2.2 (false, (false, 0))].find? fun e =>
                e.2.2 == cyc'.getD (2 * r) 0).elim true fun e => e.2.1) ==
              (([vm.getD g.1.2.1 (false, (false, 0)),
              vm.getD g.1.2.2.1 (false, (false, 0)),
              vm.getD g.1.2.2.2 (false, (false, 0))].find? fun e =>
                e.2.2 == cyc'.getD ((2 * r + 2) % cyc'.length) 0).elim true fun e => e.2.1))
        cases hb : bflip <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hwt_r ⊢ <;>
          (by_cases hS : S % 4 = 0 <;> simp [hS] <;> omega)
      · by_cases hkr : k < r
        · have hget_k : (foldStep prev r).2[k]'hk =
              prev.2[k]'(by omega) := by
            simp only [foldStep]; exact List.getElem_append_left (by omega)
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrec_r k (by omega)
          rw [hget_k]
          refine ⟨h1, h2, h3, h4, h5, ?_⟩
          by_cases hk1 : k + 1 < r
          · have hget_k1 : (foldStep prev r).2[k + 1]'(by simp [foldStep, hlen_r]; omega) =
                prev.2[k + 1]'(by omega) := by
              simp only [foldStep]; exact List.getElem_append_left (by omega)
            simp only [show k + 1 < (foldStep prev r).2.length by simp [foldStep, hlen_r]; omega,
              ↓reduceDIte, hget_k1]
            simpa only [show k + 1 < prev.2.length by omega, ↓reduceDIte] using h6
          · have hget_k1 : ((foldStep prev r).2[k + 1]'(by simp [foldStep, hlen_r]; omega)).2.1.2 =
                prev.1 := by
              simp only [foldStep]
              rw [List.getElem_append_right (by omega)]
              simp [show k + 1 - prev.2.length = 0 by omega]
            simp only [show k + 1 < (foldStep prev r).2.length by simp [foldStep, hlen_r]; omega,
              ↓reduceDIte, hget_k1]
            simpa only [show ¬(k + 1 < prev.2.length) by omega, ↓reduceDIte] using h6
        · have hkr_eq : k = r := by
            have hfl : (foldStep prev r).2.length = r + 1 := by simp [foldStep, hlen_r]
            omega
          subst hkr_eq
          simp only [show ¬(k + 1 < (foldStep prev k).2.length) by simp [foldStep, hlen_r],
            ↓reduceDIte]
          dsimp only [foldStep]
          simp only [List.getElem_append_right (show prev.2.length ≤ k by omega),
            show k - prev.2.length = 0 by omega, List.getElem_singleton, and_self]
  -- Relate `((List.range L).map stepWt).sum` to `cycleWeight G.2.2 cyc'`.
  have hsum_eq_cw : ((List.range L).map stepWt).sum = cycleWeight G.2.2 cyc' := by
    have hcw_eq : cycleWeight G.2.2 cyc' =
        ((List.range cyc'.length).map fun i =>
          edgeWeightOf G.2.2 (cyc'.getD i 0) (cyc'.getD ((i + 1) % cyc'.length) 0)).sum := by
      have hpw_sum : ∀ (l : List ℕ) (last : ℕ) (hl : l ≠ []),
          pathWeight G.2.2 (l ++ [last]) =
            ((List.range l.length).map fun i =>
              edgeWeightOf G.2.2 (l.getD i 0)
                (if i + 1 < l.length then l.getD (i + 1) 0 else last)).sum := by
        intro l
        induction l with
        | nil => intro _ h; exact absurd rfl h
        | cons a r ihr =>
          intro last _
          cases r with
          | nil => simp [pathWeight_eq_foldl, List.range_one]
          | cons b s =>
            have hstep := ihr last (List.cons_ne_nil b s)
            rw [List.cons_append, List.cons_append, pathWeight_cons_cons,
              ← List.cons_append, hstep]
            conv_rhs =>
              rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
                List.map_map]
            simp only [List.length_cons, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
              Function.comp_def]
            rw [show (if 1 < s.length + 1 + 1 then b else last) = b by
              simp only [show 1 < s.length + 1 + 1 by omega, ↓reduceIte]]
            congr 1
            refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
            simp only [Nat.succ_lt_succ_iff]
      have hne : cyc' ≠ [] := by intro h; have := hcyc'_ok.1.1.1; simp [h] at this
      rw [cycleWeight_eq_pathWeight G.2.2 hne, hpw_sum cyc' (cyc'.headD 0) hne]
      refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
      have hi_lt : i < cyc'.length := List.mem_range.mp hi
      by_cases h1 : i + 1 < cyc'.length
      · simp [h1, Nat.mod_eq_of_lt h1]
      · have heq : i + 1 = cyc'.length := by omega
        have hhd : cyc'.headD 0 = cyc'.getD 0 0 := by cases cyc' <;> rfl
        simp only [heq, Nat.lt_irrefl, ↓reduceIte, Nat.mod_self, hhd]
    rw [hcw_eq]
    have hpair_sum : ∀ (f : ℕ → ℕ) (K : ℕ),
        ((List.range K).map fun k => f (2 * k) + f (2 * k + 1)).sum =
          ((List.range (2 * K)).map f).sum := by
      intro f K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, show 2 * (K + 1) = (2 * K + 1) + 1 by omega,
          List.range_succ, List.range_succ, List.map_append, List.map_append,
          List.sum_append, List.sum_append, List.map_singleton, List.map_singleton,
          List.sum_singleton, List.sum_singleton]
        omega
    let fEdge := fun i =>
      edgeWeightOf G.2.2 (cyc'.getD i 0) (cyc'.getD ((i + 1) % cyc'.length) 0)
    have hmap_eq : (List.range L).map stepWt =
        (List.range L).map (fun k => fEdge (2 * k) + fEdge (2 * k + 1)) := by
      refine List.map_congr_left fun k hk => ?_
      have hk_lt : k < L := List.mem_range.mp hk
      have hmod1 : (2 * k + 1) % cyc'.length = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [stepWt, fEdge, hmod1, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    rw [hmap_eq, hpair_sum fEdge L, h2L]
  obtain ⟨hlen_L, hc_L, hrec_L'⟩ := hfold_inv L le_rfl
  have hc_L_true : ((List.range L).foldl foldStep (true, [])).1 = true := by
    rw [hc_L, hsum_eq_cw, hcyc'_ok.1.2.2]; rfl
  set recs := cycleStepRecords n vm active cyc
  have hrecs_len : recs.length = L := hlen_L
  have hrec_L : ∀ k (hk : k < L),
      let rItem := recs[k]'(by omega)
      let xk := cyc'.getD (2 * k) 0
      let gk := cyc'.getD (2 * k + 1) 0
      let xNext := cyc'.getD ((2 * k + 2) % cyc'.length) 0
      let g := (active.find? fun h => h.1.1 == gk - n).getD ((0, (0, (0, 0))), maj3TT)
      let lits := [vm.getD g.1.2.1 (false, (false, 0)),
        vm.getD g.1.2.2.1 (false, (false, 0)), vm.getD g.1.2.2.2 (false, (false, 0))]
      let sk := (lits.find? fun e => e.2.2 == xk).elim true fun e => e.2.1
      let tk := (lits.find? fun e => e.2.2 == xNext).elim true fun e => e.2.1
      let third := (lits.find? fun e => e.2.2 != xk && e.2.2 != xNext).getD (false, (false, 0))
      rItem.1.1 = gk - n ∧ rItem.2.1.1 = xk ∧ rItem.2.2.1 = third.2.2 ∧
      rItem.1.2 = !(sk == rItem.2.1.2) ∧ rItem.2.2.2 = (rItem.1.2 == third.2.1) ∧
      (if hk1 : k + 1 < L then (recs[k + 1]'(by omega)).2.1.2 else true) =
        !(rItem.2.1.2 == (sk == tk)) := fun k hk => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrec_L' k (by omega)
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    by_cases hk1 : k + 1 < L
    · simp only [hk1, ↓reduceDIte]
      simp only [show k + 1 < ((List.range L).foldl foldStep (true, [])).2.length by omega,
        ↓reduceDIte] at h6
      exact h6
    · simp only [hk1, ↓reduceDIte]
      simp only [show ¬(k + 1 < ((List.range L).foldl foldStep (true, [])).2.length) by omega,
        ↓reduceDIte, hc_L_true] at h6
      exact h6
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · -- `Nodup` of gate IDs `r.1.1 = cyc'[2k+1] - n`:
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < L := by simpa [hrecs_len] using hi
    have hj' : j < L := by simpa [hrecs_len] using hj
    have h1 := (hrec_L i hi').1
    have h2 := (hrec_L j hj').1
    simp only [List.getElem_map] at heq
    rw [h1, h2] at heq
    have hge1 : n ≤ cyc'.getD (2 * i + 1) 0 := (halt (2 * i + 1) (by omega)).2 (by omega)
    have hge2 : n ≤ cyc'.getD (2 * j + 1) 0 := (halt (2 * j + 1) (by omega)).2 (by omega)
    have hge_eq : cyc'[2 * i + 1]'(by omega) = cyc'[2 * j + 1]'(by omega) := by
      rw [← List.getD_eq_getElem _ 0 (by omega : 2 * i + 1 < cyc'.length),
        ← List.getD_eq_getElem _ 0 (by omega : 2 * j + 1 < cyc'.length)]; omega
    have hidx : 2 * i + 1 = 2 * j + 1 := congrArg Fin.val
      (List.nodup_iff_injective_getElem.mp hcyc'_ok.1.1.2.1
        (a₁ := ⟨2 * i + 1, by omega⟩) (a₂ := ⟨2 * j + 1, by omega⟩) hge_eq)
    exact Fin.ext (show i = j by omega)
  · -- `Nodup` of cycle root IDs `r.2.1.1 = cyc'[2k]`:
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < L := by simpa [hrecs_len] using hi
    have hj' : j < L := by simpa [hrecs_len] using hj
    have h1 := (hrec_L i hi').2.1
    have h2 := (hrec_L j hj').2.1
    simp only [List.getElem_map] at heq
    rw [h1, h2] at heq
    rw [List.getD_eq_getElem _ _ (by omega : 2 * i < cyc'.length),
      List.getD_eq_getElem _ _ (by omega : 2 * j < cyc'.length)] at heq
    have hidx : 2 * i = 2 * j := congrArg Fin.val
      (List.nodup_iff_injective_getElem.mp hcyc'_ok.1.1.2.1
        (a₁ := ⟨2 * i, by omega⟩) (a₂ := ⟨2 * j, by omega⟩) heq)
    exact Fin.ext (show i = j by omega)
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    have hk' : k < L := by omega
    obtain ⟨hjk, hxk, huk, _, _, _⟩ := hrec_L k hk'
    obtain ⟨hxk_ar, _, _, g, hg_act, hg_id, hfind_g, _, _, hthird_ar, _⟩ := hstep_info k hk'
    refine ⟨⟨g, hg_act, hg_id.trans hjk.symm⟩, hxk.symm ▸ hxk_ar, ?_⟩
    rw [huk, hfind_g, Option.getD_some]; exact hthird_ar
  · intro x hs hgates
    have h0_lt : 0 < recs.length := by omega
    set x0 := recs.head?.elim 0 fun r => r.2.1.1
    have hx0_eq : x0 = (recs[0]'h0_lt).2.1.1 := by
      have hhd : recs.head? = some (recs[0]'h0_lt) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0_lt]
      simp [x0, hhd]
    have hx0_ar : x0 ∈ activeRoots vm := by
      rw [hx0_eq, (hrec_L 0 (by omega)).2.1]
      exact (hstep_info 0 (by omega)).1
    have hx0_lt : x0 < n := ((mem_activeRoots_iff hv).mp hx0_ar).1
    have hc0_true : recs[0].2.1.2 = true := by
      have hpref : ∀ m (hm : 1 ≤ m) (hmL : m ≤ L),
          (((List.range m).foldl foldStep (true, [])).2[0]'(by
            have := (hfold_inv m hmL).1; omega)).2.1.2 = true := by
        intro m; induction m with
        | zero => intro h; omega
        | succ m ihm =>
          intro _ hmL
          cases m with
          | zero => simp [foldStep]
          | succ m =>
            have hst_eq : (List.range (m + 1 + 1)).foldl foldStep (true, []) =
                foldStep ((List.range (m + 1)).foldl foldStep (true, [])) (m + 1) := by
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hlen_m := (hfold_inv (m + 1) (by omega)).1
            have hget0 : ((List.range (m + 1 + 1)).foldl foldStep (true, [])).2[0]'(
                by rw [hst_eq]; simp [foldStep]) =
                ((List.range (m + 1)).foldl foldStep (true, [])).2[0]'(by omega) := by
              simp only [hst_eq, foldStep]
              exact List.getElem_append_left (by rw [hlen_m]; omega)
            rw [hget0]; exact ihm (by omega) (by omega)
      exact hpref L (by omega) le_rfl
    have hstep_maj : ∀ k (hk : k < L),
        let r := recs[k]'(by omega)
        let xk := cyc'.getD (2 * k) 0
        let xNext := cyc'.getD ((2 * k + 2) % cyc'.length) 0
        let g := (active.find? fun h => h.1.1 == cyc'.getD (2 * k + 1) 0 - n).getD
          ((0, (0, (0, 0))), maj3TT)
        let lits := [vm.getD g.1.2.1 (false, (false, 0)),
          vm.getD g.1.2.2.1 (false, (false, 0)), vm.getD g.1.2.2.2 (false, (false, 0))]
        let sk := (lits.find? fun e => e.2.2 == xk).elim true fun e => e.2.1
        let tk := (lits.find? fun e => e.2.2 == xNext).elim true fun e => e.2.1
        let third := (lits.find? fun e => e.2.2 != xk && e.2.2 != xNext).getD (false, (false, 0))
        ∃ (hxk : xk < n) (hxn : xNext < n) (hth : third.2.2 < n),
          evalTT3 maj3TT (x ⟨xk, hxk⟩ == sk) (x ⟨xNext, hxn⟩ == tk)
            (x ⟨third.2.2, hth⟩ == third.2.1) = r.1.2 := by
      intro k hk
      obtain ⟨hjk, _, _, _, _, _⟩ := hrec_L k hk
      obtain ⟨hxk_ar, hxn_ar, _, g, hg_act, hg_id, hfind_g, _, _, hthird_ar, hev_maj⟩ :=
        hstep_info k hk
      obtain ⟨_, hu, hv_i, hw_i⟩ := hg_bnd g hg_act
      have hxk_lt : cyc'.getD (2 * k) 0 < n := ((mem_activeRoots_iff hv).mp hxk_ar).1
      have hxn_lt : cyc'.getD ((2 * k + 2) % cyc'.length) 0 < n :=
        ((mem_activeRoots_iff hv).mp hxn_ar).1
      have hth_lt : (([vm.getD g.1.2.1 (false, (false, 0)), vm.getD g.1.2.2.1 (false, (false, 0)),
          vm.getD g.1.2.2.2 (false, (false, 0))].find? fun e =>
            e.2.2 != cyc'.getD (2 * k) 0 &&
              e.2.2 != cyc'.getD ((2 * k + 2) % cyc'.length) 0).getD
          (false, (false, 0))).2.2 < n := ((mem_activeRoots_iff hv).mp hthird_ar).1
      rw [hfind_g, Option.getD_some]
      refine ⟨hxk_lt, hxn_lt, hth_lt, ?_⟩
      rw [← hev_maj x hs hu hv_i hw_i hxk_lt hxn_lt hth_lt]
      exact hgates (recs[k]'(by omega)) (List.getElem_mem _) g hg_act (hg_id.trans hjk.symm)
        hu hv_i hw_i
    let ckAt (k : ℕ) : Bool := if h : k < L then (recs[k]'(by omega)).2.1.2 else true
    let xkAt (k : ℕ) : ℕ := cyc'.getD ((2 * k) % cyc'.length) 0
    have hxkAt_lt : ∀ k ≤ L, xkAt k < n := fun k hk => by
      by_cases h : k < L
      · have hmod : (2 * k) % cyc'.length = 2 * k := Nat.mod_eq_of_lt (by omega)
        dsimp only [xkAt]; rw [hmod]
        exact ((mem_activeRoots_iff hv).mp (hstep_info k h).1).1
      · have hkeq : k = L := by omega
        dsimp only [xkAt]; rw [hkeq, h2L, Nat.mod_self]
        have := (hrec_L 0 (by omega)).2.1
        rw [← this, ← hx0_eq]; exact hx0_lt
    have hstep_fwd_bwd : ∀ k (hk : k < L),
        (x ⟨xkAt k, hxkAt_lt k (by omega)⟩ = ckAt k →
          x ⟨xkAt (k + 1), hxkAt_lt (k + 1) (by omega)⟩ = ckAt (k + 1) ∧
            ∀ huk : (recs[k]'(by omega)).2.2.1 < n,
              x ⟨(recs[k]'(by omega)).2.2.1, huk⟩ = (recs[k]'(by omega)).2.2.2) ∧
        (x ⟨xkAt (k + 1), hxkAt_lt (k + 1) (by omega)⟩ = !ckAt (k + 1) →
          x ⟨xkAt k, hxkAt_lt k (by omega)⟩ = !ckAt k ∧
            ∀ huk : (recs[k]'(by omega)).2.2.1 < n,
              x ⟨(recs[k]'(by omega)).2.2.1, huk⟩ = (recs[k]'(by omega)).2.2.2) := by
      intro k hk
      obtain ⟨_, _, huk_eq, hbk_eq, hdk_eq, hcnext_eq⟩ := hrec_L k hk
      obtain ⟨hxk_lt, hxn_lt, hth_lt, hmaj_k⟩ := hstep_maj k hk
      have hmod_k : (2 * k) % cyc'.length = 2 * k := Nat.mod_eq_of_lt (by omega)
      have hxk_eq : xkAt k = cyc'.getD (2 * k) 0 := by simp [xkAt, hmod_k]
      have hxn_eq : xkAt (k + 1) = cyc'.getD ((2 * k + 2) % cyc'.length) 0 := by
        simp [xkAt, show 2 * (k + 1) = 2 * k + 2 by omega]
      have hck_eq : ckAt k = (recs[k]'(by omega)).2.1.2 := by simp [ckAt, hk]
      have hcn_eq : ckAt (k + 1) =
          (if hk1 : k + 1 < L then (recs[k + 1]'(by omega)).2.1.2 else true) := rfl
      rw [hcn_eq, hcnext_eq]
      have hxxk : x ⟨xkAt k, hxkAt_lt k (by omega)⟩ = x ⟨cyc'.getD (2 * k) 0, hxk_lt⟩ :=
        congrArg x (Fin.ext hxk_eq)
      have hxxn : x ⟨xkAt (k + 1), hxkAt_lt (k + 1) (by omega)⟩ =
          x ⟨cyc'.getD ((2 * k + 2) % cyc'.length) 0, hxn_lt⟩ :=
        congrArg x (Fin.ext hxn_eq)
      rw [hxxk, hxxn, hck_eq]
      rw [hbk_eq] at hmaj_k hdk_eq
      set ck := (recs[k]'(by omega)).2.1.2
      set g := (active.find? fun h => h.1.1 == cyc'.getD (2 * k + 1) 0 - n).getD
        ((0, (0, (0, 0))), maj3TT)
      set lits := [vm.getD g.1.2.1 (false, (false, 0)),
        vm.getD g.1.2.2.1 (false, (false, 0)), vm.getD g.1.2.2.2 (false, (false, 0))]
      set sk := (lits.find? fun e => e.2.2 == cyc'.getD (2 * k) 0).elim true fun e => e.2.1
      set tk := (lits.find? fun e =>
        e.2.2 == cyc'.getD ((2 * k + 2) % cyc'.length) 0).elim true fun e => e.2.1
      set third := (lits.find? fun e =>
        e.2.2 != cyc'.getD (2 * k) 0 &&
          e.2.2 != cyc'.getD ((2 * k + 2) % cyc'.length) 0).getD (false, (false, 0))
      have hth_lt' : third.2.2 < n := hth_lt
      have hmaj_k' : evalTT3 maj3TT
          (x ⟨cyc'.getD (2 * k) 0, hxk_lt⟩ == sk)
          (x ⟨cyc'.getD ((2 * k + 2) % cyc'.length) 0, hxn_lt⟩ == tk)
          (x ⟨third.2.2, hth_lt'⟩ == third.2.1) = !(sk == ck) := hmaj_k
      have hdk_eq' : (recs[k]'(by omega)).2.2.2 = ((!(sk == ck)) == third.2.1) := hdk_eq
      have hxxu : ∀ huk : (recs[k]'(by omega)).2.2.1 < n,
          x ⟨(recs[k]'(by omega)).2.2.1, huk⟩ = x ⟨third.2.2, hth_lt'⟩ := fun huk =>
        congrArg x (Fin.ext huk_eq)
      constructor
      · intro h1
        rw [h1] at hmaj_k'
        have hnot : (ck == sk) = !(!(sk == ck)) := by cases ck <;> cases sk <;> decide
        obtain ⟨h2, h3⟩ := evalTT3_maj3_force hnot hmaj_k'
        refine ⟨?_, fun huk => ?_⟩
        · revert h2
          generalize x ⟨cyc'.getD ((2 * k + 2) % cyc'.length) 0, hxn_lt⟩ = bx
          cases bx <;> cases sk <;> cases tk <;> cases ck <;> decide
        · rw [hxxu huk, hdk_eq']
          revert h3
          generalize x ⟨third.2.2, hth_lt'⟩ = bx; generalize third.2.1 = bp
          cases bx <;> cases bp <;> cases sk <;> cases ck <;> decide
      · intro h1
        rw [h1] at hmaj_k'
        rw [(evalTT3_maj3_symm _ _ _).1] at hmaj_k'
        have hnot : ((!(!(ck == (sk == tk)))) == tk) = !(!(sk == ck)) := by
          cases ck <;> cases sk <;> cases tk <;> decide
        obtain ⟨h2, h3⟩ := evalTT3_maj3_force hnot hmaj_k'
        refine ⟨?_, fun huk => ?_⟩
        · revert h2
          generalize x ⟨cyc'.getD (2 * k) 0, hxk_lt⟩ = bx
          cases bx <;> cases sk <;> cases ck <;> decide
        · rw [hxxu huk, hdk_eq']
          revert h3
          generalize x ⟨third.2.2, hth_lt'⟩ = bx; generalize third.2.1 = bp
          cases bx <;> cases bp <;> cases sk <;> cases ck <;> decide
    refine ⟨hx0_lt, ?_⟩
    cases hx0_val : x ⟨x0, hx0_lt⟩ with
    | true =>
      have hfwd : ∀ k (hk : k ≤ L), x ⟨xkAt k, hxkAt_lt k hk⟩ = ckAt k := by
        intro k
        induction k with
        | zero =>
          intro _
          have heq0 : xkAt 0 = x0 := by
            rw [hx0_eq, (hrec_L 0 (by omega)).2.1]; simp [xkAt]
          have h0 : x ⟨xkAt 0, hxkAt_lt 0 (Nat.zero_le L)⟩ = x ⟨x0, hx0_lt⟩ :=
            congrArg x (Fin.ext heq0)
          rw [h0, hx0_val]; simp [ckAt, show 0 < L by omega, hc0_true]
        | succ k ihk =>
          intro hk
          exact ((hstep_fwd_bwd k (by omega)).1 (ihk (by omega))).1
      refine ⟨fun r hr hxk => ?_, fun r hr huk => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
        have hk' : k < L := by omega
        have heqk : xkAt k = (recs[k]'hk).2.1.1 := by
          rw [(hrec_L k hk').2.1]; simp [xkAt, Nat.mod_eq_of_lt (by omega : 2 * k < cyc'.length)]
        have hfk := hfwd k (by omega)
        simp only [ckAt, hk', ↓reduceDIte] at hfk
        have hx_eq : x ⟨xkAt k, hxkAt_lt k (by omega)⟩ = x ⟨(recs[k]'hk).2.1.1, hxk⟩ :=
          congrArg x (Fin.ext heqk)
        rw [← hx_eq, hfk]; simp
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
        have hk' : k < L := by omega
        exact ((hstep_fwd_bwd k hk').1 (hfwd k (by omega))).2 huk
    | false =>
      have hbwd : ∀ m ≤ L, x ⟨xkAt (L - m), hxkAt_lt (L - m) (by omega)⟩ = !ckAt (L - m) := by
        intro m
        induction m with
        | zero =>
          intro _
          have heqL : xkAt (L - 0) = x0 := by
            rw [Nat.sub_zero, hx0_eq, (hrec_L 0 (by omega)).2.1]
            dsimp only [xkAt]; rw [h2L, Nat.mod_self]
          have hL : x ⟨xkAt (L - 0), hxkAt_lt (L - 0) (by omega)⟩ = x ⟨x0, hx0_lt⟩ :=
            congrArg x (Fin.ext heqL)
          rw [hL, hx0_val]; simp [ckAt]
        | succ m ihm =>
          intro hm
          have hkm : L - (m + 1) + 1 = L - m := by omega
          have hprev := ihm (by omega)
          have hprev' : x ⟨xkAt (L - (m + 1) + 1), hxkAt_lt (L - (m + 1) + 1) (by omega)⟩ =
              !ckAt (L - (m + 1) + 1) := by
            have h1 : xkAt (L - (m + 1) + 1) = xkAt (L - m) := congrArg xkAt hkm
            have h2 : ckAt (L - (m + 1) + 1) = ckAt (L - m) := congrArg ckAt hkm
            have hx1 : x ⟨xkAt (L - (m + 1) + 1), hxkAt_lt (L - (m + 1) + 1) (by omega)⟩ =
                x ⟨xkAt (L - m), hxkAt_lt (L - m) (by omega)⟩ := congrArg x (Fin.ext h1)
            rw [hx1, h2]; exact hprev
          exact ((hstep_fwd_bwd (L - (m + 1)) (by omega)).2 hprev').1
      refine ⟨fun r hr hxk => ?_, fun r hr huk => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
        have hk' : k < L := by omega
        have hkm : L - (L - k) = k := by omega
        have heqk : xkAt k = (recs[k]'hk).2.1.1 := by
          rw [(hrec_L k hk').2.1]; simp [xkAt, Nat.mod_eq_of_lt (by omega : 2 * k < cyc'.length)]
        have hbk := hbwd (L - k) (by omega)
        have h1 : xkAt (L - (L - k)) = xkAt k := congrArg xkAt hkm
        have h2 : ckAt (L - (L - k)) = ckAt k := congrArg ckAt hkm
        have hx1 : x ⟨xkAt (L - (L - k)), hxkAt_lt (L - (L - k)) (by omega)⟩ =
            x ⟨xkAt k, hxkAt_lt k (by omega)⟩ := congrArg x (Fin.ext h1)
        rw [hx1, h2] at hbk
        simp only [ckAt, hk', ↓reduceDIte] at hbk
        have hx_eq : x ⟨xkAt k, hxkAt_lt k (by omega)⟩ = x ⟨(recs[k]'hk).2.1.1, hxk⟩ :=
          congrArg x (Fin.ext heqk)
        rw [← hx_eq, hbk]; cases (recs[k]'hk).2.1.2 <;> rfl
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
        have hk' : k < L := by omega
        have hkm : L - (L - (k + 1)) = k + 1 := by omega
        have hbk := hbwd (L - (k + 1)) (by omega)
        have h1 : xkAt (L - (L - (k + 1))) = xkAt (k + 1) := congrArg xkAt hkm
        have h2 : ckAt (L - (L - (k + 1))) = ckAt (k + 1) := congrArg ckAt hkm
        have hx1 : x ⟨xkAt (L - (L - (k + 1))), hxkAt_lt (L - (L - (k + 1))) (by omega)⟩ =
            x ⟨xkAt (k + 1), hxkAt_lt (k + 1) (by omega)⟩ := congrArg x (Fin.ext h1)
        rw [hx1, h2] at hbk
        exact ((hstep_fwd_bwd k hk').2 hbk).2 huk

end Papers.arxiv_2503_17114
