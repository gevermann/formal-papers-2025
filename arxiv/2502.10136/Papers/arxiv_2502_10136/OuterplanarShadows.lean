module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10136.OuterplanarFaces
public import Papers.arxiv_2502_10136.Defs
public import Papers.arxiv_2502_10136.Bounds
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Outerplanar Graphs: Gap Separation, Shadow Map, and Lower Bound

Formalizes induced-cycle isometry via noncrossing interval gap separation, the shadow map
$\sigma$, cycle antipodes, antipodal shadows $A(\sigma(v))$, Remark, and the
outerplanar robber lower bound $\lfloor |V(C)| / 2 \rfloor - 1 \le \mathrm{rc}(G)$ from
Section 5.1 (`\label{sec:outerplanar}`, `main.tex`, lines 375–394)
of Tanja Dravec, Vesna Iršič Chenoweth, and Andrej Taranenko, *The radius capture number*
(`arXiv:2502.10136`), verified under standard Lean axioms.

## Source correspondence

* Section 5.1 (`\label{sec:outerplanar}`, `main.tex:375–394`):
  * Induced-cycle isometry: `dist_induce_isInnerFace_eq_dist`.
  * Shadow map and antipodal shadows (`main.tex:386–388`): `shadowSet`, `cycleAntipodes`,
    `antipodalShadows`, `shadowSet_adj_bound`, `card_shadowSet_le_two`.
  * Remark (`\label{claim1}`, `main.tex:389–391`): `exists_induce_isStepOrStay_antipodalShadows`,
    `exists_adj_or_eq_antipodalShadows`.
  * Lower bound (`main.tex:393`): `div_two_le_edist_of_mem_antipodalShadows`,
    `div_two_sub_one_le_radiusCaptureNumber_of_isInnerFace`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2502_10136

/-! ### 1. Gap Separation and Induced-Cycle Isometry -/

section GapSeparation

variable {V : Type*}

private def cycleRev {m : ℕ} : cycleGraph m ≃g cycleGraph m where
  toEquiv := Equiv.neg (Fin m)
  map_rel_iff' := by
    intro a b
    rcases m with _ | _ | k
    · exact a.elim0
    · simp [cycleGraph_one_adj]
    · simp only [Equiv.neg_apply, cycleGraph_adj]
      rw [show -a - -b = b - a by abel, show -b - -a = a - b by abel, or_comm]

private def inGap {m N : ℕ} (c : Fin m ↪o Fin N) (j : Fin m) (u : Fin N) : Prop :=
  c j < u ∧ ∀ h : j.val + 1 < m, u < c ⟨j.val + 1, h⟩

private lemma exists_inGap {m N : ℕ} (hm : 3 ≤ m) (c : Fin m ↪o Fin N)
    (hc0 : (c ⟨0, by omega⟩).val = 0) {u : Fin N} (hu : u ∉ Set.range c) :
    ∃ j : Fin m, inGap c j u := by
  let _ : NeZero N := ⟨by have := (c ⟨0, by omega⟩).isLt; omega⟩
  have hu0 : c ⟨0, by omega⟩ < u := by
    rw [show c ⟨0, by omega⟩ = 0 from Fin.ext hc0]
    exact Fin.pos_iff_ne_zero.mpr fun h ↦ hu ⟨⟨0, by omega⟩, (Fin.ext hc0).trans h.symm⟩
  let S := Finset.univ.filter fun j : Fin m ↦ c j < u
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩
  let j := S.max' hSne
  refine ⟨j, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2,
    fun hj1 ↦ lt_of_le_of_ne (le_of_not_gt fun hlt ↦ ?_) (fun h ↦ hu ⟨_, h.symm⟩)⟩
  have hle : ⟨j.val + 1, hj1⟩ ≤ j :=
    Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  rw [Fin.le_def] at hle; dsimp at hle; omega

private lemma inGap_adj_of_notMem {m N : ℕ} {H : SimpleGraph (Fin N)} (hH : H.HasNoncrossingEdges)
    (hm : 3 ≤ m) (c : Fin m ↪o Fin N) (hc0 : (c ⟨0, by omega⟩).val = 0)
    (hc_adj : ∀ i j : Fin m, H.Adj (c i) (c j) ↔ (cycleGraph m).Adj i j)
    {j : Fin m} {u v : Fin N} (hu : inGap c j u) (hv : v ∉ Set.range c) (huv : H.Adj u v) :
    inGap c j v := by
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero N := ⟨by have := (c ⟨0, by omega⟩).isLt; omega⟩
  have hv0 : c ⟨0, by omega⟩ < v := by
    rw [show c ⟨0, by omega⟩ = 0 from Fin.ext hc0]
    exact Fin.pos_iff_ne_zero.mpr fun h ↦ hv ⟨⟨0, by omega⟩, (Fin.ext hc0).trans h.symm⟩
  have hadj_succ : ∀ h : j.val + 1 < m, H.Adj (c j) (c ⟨j.val + 1, h⟩) := fun h ↦
    (hc_adj _ _).mpr ((by ext; simp [Fin.val_add, Nat.mod_eq_of_lt h] :
      j + 1 = ⟨j.val + 1, h⟩) ▸ TauCeti.cycleGraph_adj_add_one hm j)
  refine ⟨lt_of_le_of_ne (le_of_not_gt fun hlt ↦ ?_) (fun h ↦ hv ⟨j, h⟩), fun hj1 ↦
    lt_of_le_of_ne (le_of_not_gt fun hlt ↦
      hH.not_adj_of_lt hu.1 (hu.2 hj1) hlt (hadj_succ hj1) huv)
      (fun h ↦ hv ⟨⟨j.val + 1, hj1⟩, h.symm⟩)⟩
  by_cases hj1 : j.val + 1 < m
  · exact hH.not_adj_of_lt hlt hu.1 (hu.2 hj1) huv.symm (hadj_succ hj1)
  · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
    have hs : j + 1 = ⟨0, by omega⟩ := by
      ext; simp [hj_eq, Fin.val_add, show m - 1 + 1 = m by omega]
    have hadj : H.Adj (c ⟨0, by omega⟩) (c j) :=
      (hc_adj _ _).mpr (hs ▸ (TauCeti.cycleGraph_adj_add_one hm j).symm)
    exact hH.not_adj_of_lt hv0 hlt hu.1 hadj huv.symm

private lemma inGap_adj_c {m N : ℕ} [NeZero m] {H : SimpleGraph (Fin N)}
    (hH : H.HasNoncrossingEdges) (hm : 3 ≤ m) (c : Fin m ↪o Fin N)
    (hc_adj : ∀ i j : Fin m, H.Adj (c i) (c j) ↔ (cycleGraph m).Adj i j)
    {j : Fin m} {u : Fin N} (hu : inGap c j u) {k : Fin m} (huk : H.Adj u (c k)) :
    k = j ∨ k = j + 1 := by
  by_contra hnot
  push Not at hnot
  by_cases hj1 : j.val + 1 < m
  · have hs : j + 1 = ⟨j.val + 1, hj1⟩ := by ext; simp [Fin.val_add, Nat.mod_eq_of_lt hj1]
    have hadj : H.Adj (c j) (c ⟨j.val + 1, hj1⟩) :=
      (hc_adj _ _).mpr (hs ▸ TauCeti.cycleGraph_adj_add_one hm j)
    rcases lt_or_gt_of_ne hnot.1 with hlt | hgt
    · exact hH.not_adj_of_lt (c.strictMono hlt) hu.1 (hu.2 hj1) huk.symm hadj
    · have hgt2 : ⟨j.val + 1, hj1⟩ < k := by
        rw [Fin.lt_def] at hgt ⊢; dsimp
        have hne : k.val ≠ j.val + 1 := fun h ↦ hnot.2 (hs ▸ Fin.ext h)
        omega
      exact hH.not_adj_of_lt hu.1 (hu.2 hj1) (c.strictMono hgt2) hadj huk
  · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
    have hs : j + 1 = ⟨0, by omega⟩ := by
      ext; simp [hj_eq, Fin.val_add, show m - 1 + 1 = m by omega]
    have hadj : H.Adj (c ⟨0, by omega⟩) (c j) :=
      (hc_adj _ _).mpr (hs ▸ (TauCeti.cycleGraph_adj_add_one hm j).symm)
    have hk0 : (⟨0, by omega⟩ : Fin m) < k :=
      Fin.pos_iff_ne_zero.mpr (fun h0 ↦ hnot.2 (h0.trans hs.symm))
    have hkj : k < j :=
      lt_of_le_of_ne (Fin.le_def.mpr (by rw [hj_eq]; have := k.isLt; omega)) hnot.1
    exact hH.not_adj_of_lt (c.strictMono hk0) (c.strictMono hkj) hu.1 hadj huk.symm

private lemma inGap_walk_hits {m N : ℕ} [NeZero m] {H : SimpleGraph (Fin N)}
    (hH : H.HasNoncrossingEdges) (hm : 3 ≤ m) (c : Fin m ↪o Fin N)
    (hc0 : (c ⟨0, by omega⟩).val = 0)
    (hc_adj : ∀ i j : Fin m, H.Adj (c i) (c j) ↔ (cycleGraph m).Adj i j)
    {j k : Fin m} {u : Fin N} (hu : inGap c j u) (q : H.Walk u (c k)) :
    c j ∈ q.support ∨ c (j + 1) ∈ q.support := by
  suffices ∀ {w z : Fin N} (q' : H.Walk w z), z = c k → inGap c j w →
      c j ∈ q'.support ∨ c (j + 1) ∈ q'.support from this q rfl hu
  intro w z q' hzk hjw
  induction q' with
  | nil =>
    exfalso; subst hzk
    have hjk := c.strictMono.lt_iff_lt.mp hjw.1
    rw [Fin.lt_def] at hjk
    by_cases hj1 : j.val + 1 < m
    · have hkj1 := c.strictMono.lt_iff_lt.mp (hjw.2 hj1)
      rw [Fin.lt_def] at hkj1; dsimp at hkj1; omega
    · have := j.isLt; have := k.isLt; omega
  | @cons w v z huv q'' ih =>
    by_cases hv : ∃ t : Fin m, v = c t
    · obtain ⟨t, rfl⟩ := hv
      exact (inGap_adj_c hH hm c hc_adj hjw huv).imp
        (fun h ↦ by subst h; simp [Walk.support_cons])
        (fun h ↦ by subst h; simp [Walk.support_cons])
    · exact (ih hzk (inGap_adj_of_notMem hH hm c hc0 hc_adj hjw
        (fun ⟨t, ht⟩ ↦ hv ⟨t, ht.symm⟩) huv)).imp
        (fun h ↦ Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ h)
        (fun h ↦ Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ h)

private lemma dist_cycleGraph_le_walk_length {m N : ℕ} {H : SimpleGraph (Fin N)}
    (hH : H.HasNoncrossingEdges) (hm : 3 ≤ m) (c : Fin m ↪o Fin N)
    (hc0 : (c ⟨0, by omega⟩).val = 0)
    (hc_adj : ∀ i j : Fin m, H.Adj (c i) (c j) ↔ (cycleGraph m).Adj i j) :
    ∀ n : ℕ, ∀ (i k : Fin m) (q : H.Walk (c i) (c k)), q.length ≤ n →
      (cycleGraph m).dist i k ≤ q.length := by
  classical
  have hconn : (cycleGraph m).Connected := by
    obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    exact ht ▸ connected_cycleGraph_add_one
  let _ : NeZero m := ⟨by omega⟩
  suffices hgen : ∀ n : ℕ, ∀ (u₀ v₀ : Fin N) (q : H.Walk u₀ v₀), q.length ≤ n →
      ∀ (i k : Fin m), u₀ = c i → v₀ = c k → (cycleGraph m).dist i k ≤ q.length from
    fun n i k q hqn ↦ hgen n (c i) (c k) q hqn i k rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u₀ v₀ q hqn i k hu₀ hv₀
    cases q with
    | nil =>
      have hik : i = k := c.injective (hu₀.symm.trans hv₀)
      subst hik; simp
    | @cons _ u _ hcu q' =>
      subst hu₀; subst hv₀
      by_cases hu : ∃ k' : Fin m, u = c k'
      · obtain ⟨k', rfl⟩ := hu
        have hIH := ih (n - 1) (by rw [Walk.length_cons] at hqn; omega) (c k') (c k) q'
          (by rw [Walk.length_cons] at hqn; omega) k' k rfl rfl
        have h1 : (cycleGraph m).dist i k' = 1 := dist_eq_one_iff_adj.mpr ((hc_adj i k').mp hcu)
        have htri := hconn.dist_triangle (u := i) (v := k') (w := k)
        rw [Walk.length_cons]; omega
      · obtain ⟨j, hj⟩ := exists_inGap hm c hc0 (fun ⟨t, ht⟩ ↦ hu ⟨t, ht.symm⟩)
        have hi_mem : i = j ∨ i = j + 1 := inGap_adj_c hH hm c hc_adj hj hcu.symm
        let S : Finset (Fin N) := Finset.univ.image c
        obtain ⟨z, q₁, q₂, hsplit, hzS, hq₁_avoid, _⟩ :=
          q'.exists_eq_append_of_exists_mem_support S
            ⟨c k, Walk.end_mem_support q', Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
        obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hzS
        have hk'_mem : k' = j ∨ k' = j + 1 :=
          (inGap_walk_hits hH hm c hc0 hc_adj hj q₁).imp
            (fun h ↦ (by_contra fun hne ↦ hq₁_avoid (c j) h (fun h' ↦ hne (c.injective h'))
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).symm)
            (fun h ↦ (by_contra fun hne ↦ hq₁_avoid (c (j + 1)) h (fun h' ↦ hne (c.injective h'))
              (Finset.mem_image.mpr ⟨j + 1, Finset.mem_univ _, rfl⟩)).symm)
        have hdist_ik' : (cycleGraph m).dist i k' ≤ 1 := by
          have hadj_j : (cycleGraph m).Adj j (j + 1) := TauCeti.cycleGraph_adj_add_one hm j
          rcases hi_mem with rfl | rfl <;> rcases hk'_mem with rfl | rfl
          all_goals first | exact (SimpleGraph.dist_self).trans_le (Nat.zero_le 1) |
            exact (dist_eq_one_iff_adj.mpr hadj_j).le |
            exact (dist_eq_one_iff_adj.mpr hadj_j.symm).le
        have hlen_split : q₁.length + q₂.length = q'.length := by
          have := congrArg Walk.length hsplit.symm; rwa [Walk.length_append] at this
        have hIH := ih (n - 1) (by rw [Walk.length_cons] at hqn; omega) (c k') (c k) q₂
          (by rw [Walk.length_cons] at hqn; omega) k' k rfl rfl
        have htri := hconn.dist_triangle (u := i) (v := k') (w := k)
        rw [Walk.length_cons]; omega

/-- Every inner face of a finite outerplanar graph is an isometric subgraph of `G`. -/
theorem dist_induce_isInnerFace_eq_dist [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {C : Finset V} (hC : IsInnerFace G C)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    (G.induce (C : Set V)).dist ⟨x, hx⟩ ⟨y, hy⟩ = G.dist x y := by
  classical
  obtain ⟨eC⟩ := hC.2
  have hreachC : (G.induce (C : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := hC.connected_induce _ _
  refine le_antisymm ?_ ?_
  · obtain ⟨B, N, e, c, rev, hB, hCB, hN3, hNC, hc0, hc_adj, hc_eq⟩ :=
      exists_noncrossing_cycleEmb_of_isInnerFace hO hC eC.symm
    let _ : NeZero C.card := ⟨by have := hC.three_le_card; omega⟩
    let _ : NeZero N := ⟨by omega⟩
    have hmemC_ex : ∀ w ∈ C, ∃ k : Fin C.card, (e (c k)).1 = w := fun w hw ↦ by
      let j := eC ⟨w, hw⟩
      exact ⟨if rev then -j else j, by rw [hc_eq]; cases rev <;> simp [j]⟩
    obtain ⟨ix, hix⟩ := hmemC_ex x hx
    obtain ⟨iy, hiy⟩ := hmemC_ex y hy
    have hreachG : G.Reachable x y := hreachC.map (Embedding.induce (C : Set V)).toHom
    obtain ⟨p, hp⟩ := hreachG.exists_walk_length_eq_dist
    let p' := p.bypass
    have hp'B : ∀ z ∈ p'.support, z ∈ B :=
      fun z hz ↦ mem_of_mem_support_of_isBlock hB (hCB hx) (hCB hy) p.bypass_isPath hz
    let q := p'.induce B hp'B
    have hq_len : q.length ≤ p.length := by
      have h1 : q.length = p'.length := (Walk.length_map (Embedding.induce B).toHom q).symm.trans
        (congrArg Walk.length (Walk.map_induce p' hp'B))
      exact h1 ▸ p.length_bypass_le_length
    let isoH : (G.induce B).comap e.toEmbedding ≃g G.induce B :=
      { toEquiv := e, map_rel_iff' := Iff.rfl }
    have h_iso : ∀ {w} (hw : w ∈ C) {k}, (e (c k)).1 = w → isoH.symm ⟨w, hCB hw⟩ = c k :=
      fun {w} hw {k} hk ↦ e.injective (Subtype.ext (by
        change (e (e.symm ⟨w, hCB hw⟩)).1 = (e (c k)).1; rw [e.apply_symm_apply, hk]))
    let qH : ((G.induce B).comap e.toEmbedding).Walk (c ix) (c iy) :=
      (q.map isoH.symm.toHom).copy (h_iso hx hix) (h_iso hy hiy)
    have hdist_cyc := dist_cycleGraph_le_walk_length hNC hC.three_le_card c hc0 hc_adj
      qH.length ix iy qH le_rfl
    have hqH_len : qH.length = q.length :=
      (Walk.length_copy _ _ _).trans (Walk.length_map _ _)
    have h_eC : ∀ {w} (hw : w ∈ C) {k}, (e (c k)).1 = w →
        eC ⟨w, hw⟩ = if rev then -k else k := fun {w} hw {k} hk ↦
      eC.symm.injective (Subtype.ext (by simpa [hc_eq] using hk.symm))
    have hdist_ind : (G.induce (C : Set V)).dist ⟨x, hx⟩ ⟨y, hy⟩ =
        (cycleGraph C.card).dist (if rev then -ix else ix) (if rev then -iy else iy) := by
      rw [← h_eC hx hix, ← h_eC hy hiy]; exact (eC.dist_eq ⟨x, hx⟩ ⟨y, hy⟩).symm
    have hdist_rev : (cycleGraph C.card).dist (if rev then -ix else ix)
        (if rev then -iy else iy) = (cycleGraph C.card).dist ix iy := by
      cases rev with | false => rfl | true => exact cycleRev.dist_eq ix iy
    omega
  · obtain ⟨p, hp⟩ := hreachC.exists_walk_length_eq_dist
    rw [← hp, ← Walk.length_map (Embedding.induce (C : Set V)).toHom p]
    exact G.dist_le (p.map (Embedding.induce (C : Set V)).toHom)

end GapSeparation

/-! ### 2. Shadow Map $\sigma$, Antipodal Shadows, Remark, and Lower Bound -/

section ShadowsAndLowerBound

variable {V : Type*}

/-- The **shadow set** $\sigma(v) = \{x \in C \mid \mathrm{edist}_G(v, x) = \inf_{y \in C}
\mathrm{edist}_G(v, y)\}$ of `v : V` on `C : Finset V`. -/
@[expose]
noncomputable def shadowSet (G : SimpleGraph V) (C : Finset V) (v : V) : Finset V :=
  let _ := Classical.propDecidable
  C.filter fun x ↦ G.edist v x = sInf (G.edist v '' (C : Set V))

/-- Definitional expansion of `shadowSet`. -/
theorem shadowSet_def (G : SimpleGraph V) (C : Finset V) (v : V) :
    shadowSet G C v =
      let _ := Classical.propDecidable
      C.filter fun x ↦ G.edist v x = sInf (G.edist v '' (C : Set V)) := rfl

/-- Membership characterization for `shadowSet`. -/
@[simp, grind =]
theorem mem_shadowSet_iff {G : SimpleGraph V} {C : Finset V} {v x : V} :
    x ∈ shadowSet G C v ↔ x ∈ C ∧ G.edist v x = sInf (G.edist v '' (C : Set V)) := by
  classical
  simp [shadowSet]

/-- Minimality characterization for `shadowSet`: `x ∈ shadowSet G C v` iff `x ∈ C` and
`G.edist v x ≤ G.edist v y` for all `y ∈ C`. -/
theorem mem_shadowSet_iff_forall_edist_le {G : SimpleGraph V} {C : Finset V} {v x : V} :
    x ∈ shadowSet G C v ↔ x ∈ C ∧ ∀ y ∈ C, G.edist v x ≤ G.edist v y := by
  rw [mem_shadowSet_iff]
  refine and_congr_right fun hx ↦ ⟨fun heq y hy ↦ ?_, fun hmin ↦ ?_⟩
  · rw [heq]; exact sInf_le (Set.mem_image_of_mem _ hy)
  · exact le_antisymm (le_sInf (by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy))
      (sInf_le (Set.mem_image_of_mem _ hx))

/-- Every shadow lies in `C`. -/
theorem shadowSet_subset {G : SimpleGraph V} {C : Finset V} {v : V} :
    shadowSet G C v ⊆ C := fun _ hx ↦ (mem_shadowSet_iff.mp hx).1

/-- Whenever `C` is nonempty, `shadowSet G C v` is nonempty. -/
theorem shadowSet_nonempty {G : SimpleGraph V} {C : Finset V} (hC : C.Nonempty) (v : V) :
    (shadowSet G C v).Nonempty := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image C (G.edist v) hC
  exact ⟨x, mem_shadowSet_iff_forall_edist_le.mpr ⟨hx, hmin⟩⟩

/-- If `v ∈ C`, then `shadowSet G C v = {v}`. -/
@[simp]
theorem shadowSet_self_of_mem {G : SimpleGraph V} {C : Finset V} {v : V} (hv : v ∈ C) :
    shadowSet G C v = {v} := by
  classical
  ext x
  rw [mem_shadowSet_iff_forall_edist_le, Finset.mem_singleton]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, by rintro rfl; exact ⟨hv, fun y _ ↦ by simp⟩⟩
  have hle := hmin v hv
  rw [edist_self, nonpos_iff_eq_zero, edist_eq_zero_iff] at hle
  exact hle.symm

/-- Antipodal vertex set of `i : Fin m` in `cycleGraph m`: all `j : Fin m` at distance
`m / 2` from `i`. -/
@[expose]
noncomputable def cycleAntipodes (m : ℕ) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ (cycleGraph m).dist i j = m / 2

/-- Definitional expansion of `cycleAntipodes`. -/
theorem cycleAntipodes_def (m : ℕ) (i : Fin m) :
    cycleAntipodes m i = Finset.univ.filter fun j : Fin m ↦ (cycleGraph m).dist i j = m / 2 := rfl

/-- Membership characterization for `cycleAntipodes`. -/
@[simp, grind =]
theorem mem_cycleAntipodes_iff {m : ℕ} {i j : Fin m} :
    j ∈ cycleAntipodes m i ↔ (cycleGraph m).dist i j = m / 2 := by
  simp [cycleAntipodes]

private lemma mem_cycleAntipodes_iff_eq_add_or_sub {m : ℕ} (hm : 2 ≤ m) {i j : Fin m} :
    j ∈ cycleAntipodes m i ↔
      j = i + ⟨m / 2, by omega⟩ ∨ j = i - ⟨m / 2, by omega⟩ := by
  let _ : NeZero m := ⟨by omega⟩
  rw [mem_cycleAntipodes_iff, SimpleGraph.dist_cycleGraph i j]
  have h1 : j = i + ⟨m / 2, by omega⟩ ↔ (j - i).val = m / 2 := by
    rw [← sub_eq_iff_eq_add', Fin.ext_iff]
  have h2 : j = i - ⟨m / 2, by omega⟩ ↔ (i - j).val = m / 2 := by
    rw [eq_sub_iff_add_eq, eq_comm, ← sub_eq_iff_eq_add', Fin.ext_iff]
  rw [h1, h2, show i - j = -(j - i) from (neg_sub j i).symm, Fin.val_neg]
  have hji : (j - i).val < m := (j - i).isLt
  split_ifs with h0
  · simp [h0]
  · have hnz : (j - i).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
    omega

/-- For `1 ≤ m`, `cycleAntipodes m i` is always nonempty. -/
theorem cycleAntipodes_nonempty {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    (cycleAntipodes m i).Nonempty := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨0, by simp [Subsingleton.elim i 0]⟩
  · exact ⟨i + ⟨m / 2, by omega⟩, (mem_cycleAntipodes_iff_eq_add_or_sub hm2).mpr (Or.inl rfl)⟩

/-- On `cycleGraph m` (`3 ≤ m`), adjacent cycle vertices have step-or-stay compatible
antipodal sets. -/
theorem cycleAntipodes_step_of_adj {m : ℕ} (hm : 3 ≤ m) {i₁ i₂ j₁ : Fin m}
    (hadj : (cycleGraph m).Adj i₁ i₂) (hj₁ : j₁ ∈ cycleAntipodes m i₁) :
    ∃ j₂ ∈ cycleAntipodes m i₂, (cycleGraph m).IsStepOrStay j₁ j₂ := by
  let _ : NeZero m := ⟨by omega⟩
  let h : Fin m := ⟨m / 2, by omega⟩
  rw [mem_cycleAntipodes_iff_eq_add_or_sub (by omega)] at hj₁
  have hsub_add : ∀ x : Fin m, (cycleGraph m).Adj x (x + 1) := TauCeti.cycleGraph_adj_add_one hm
  have hneg_add : ¬ Even m → -h = 1 + h := fun hodd ↦ by
    have hmod : m % 2 = 1 := Nat.not_even_iff.mp hodd
    refine neg_eq_iff_add_eq_zero.mpr (by
      rw [show h + (1 + h) = (1 + h) + h by abel]
      exact Fin.ext (by simp [h, Fin.val_add, show 1 + m / 2 + m / 2 = m by omega]))
  have hneg_even : Even m → -h = h := fun ⟨q, hq⟩ ↦
    neg_eq_iff_add_eq_zero.mpr (Fin.ext (by
      simp [h, Fin.val_add, hq, show (q + q) / 2 + (q + q) / 2 = q + q by omega]))
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  · refine ⟨(i₁ + 1) + h, (mem_cycleAntipodes_iff_eq_add_or_sub (by omega)).mpr (Or.inl rfl), ?_⟩
    rcases hj₁ with rfl | rfl
    · exact Or.inr (by rw [show (i₁ + 1) + h = (i₁ + h) + 1 by abel]; exact hsub_add _)
    · by_cases hev : Even m
      · exact Or.inr (by
          rw [show (i₁ + 1) + h = (i₁ - h) + 1 by rw [sub_eq_add_neg, hneg_even hev]; abel]
          exact hsub_add _)
      · exact Or.inl (by rw [sub_eq_add_neg, hneg_add hev]; abel)
  · refine ⟨i₂ - h, (mem_cycleAntipodes_iff_eq_add_or_sub (by omega)).mpr (Or.inr rfl), ?_⟩
    rcases hj₁ with rfl | rfl
    · by_cases hev : Even m
      · exact Or.inr (by
          rw [show (i₂ + 1) + h = (i₂ - h) + 1 by rw [sub_eq_add_neg, hneg_even hev]; abel]
          exact (hsub_add _).symm)
      · exact Or.inl (by rw [sub_eq_add_neg, hneg_add hev]; abel)
    · exact Or.inr (by rw [show (i₂ + 1) - h = (i₂ - h) + 1 by abel]; exact (hsub_add _).symm)

/-- The **antipodal shadow set** $A(\sigma(v))$ of `v : V` relative to an inner face `C`
parametrized by `eC : cycleGraph C.card ≃g G.induce (C : Set V)`. -/
@[expose]
noncomputable def antipodalShadows (G : SimpleGraph V) (C : Finset V)
    (eC : cycleGraph C.card ≃g G.induce (C : Set V)) (v : V) : Finset V :=
  let _ := Classical.propDecidable
  (shadowSet G C v).biUnion fun c' ↦
    if hc' : c' ∈ C then (cycleAntipodes C.card (eC.symm ⟨c', hc'⟩)).image fun j ↦ (eC j).1
    else ∅

/-- Definitional expansion of `antipodalShadows`. -/
theorem antipodalShadows_def (G : SimpleGraph V) (C : Finset V)
    (eC : cycleGraph C.card ≃g G.induce (C : Set V)) (v : V) :
    antipodalShadows G C eC v =
      let _ := Classical.propDecidable
      (shadowSet G C v).biUnion fun c' ↦
        if hc' : c' ∈ C then (cycleAntipodes C.card (eC.symm ⟨c', hc'⟩)).image fun j ↦ (eC j).1
        else ∅ := rfl

/-- Membership characterization for `antipodalShadows`. -/
@[simp, grind =]
theorem mem_antipodalShadows_iff {G : SimpleGraph V} {C : Finset V}
    {eC : cycleGraph C.card ≃g G.induce (C : Set V)} {v x : V} :
    x ∈ antipodalShadows G C eC v ↔
      ∃ hx : x ∈ C, ∃ c' ∈ shadowSet G C v, ∃ hc' : c' ∈ C,
        eC.symm ⟨x, hx⟩ ∈ cycleAntipodes C.card (eC.symm ⟨c', hc'⟩) := by
  classical
  simp only [antipodalShadows, Finset.mem_biUnion]
  constructor
  · rintro ⟨c', hc's, hmem⟩
    have hc' : c' ∈ C := shadowSet_subset hc's
    simp only [hc', ↓reduceDIte, Finset.mem_image] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    exact ⟨(eC j).2, c', hc's, hc', by simpa using hj⟩
  · rintro ⟨hx, c', hc's, hc', hj⟩
    refine ⟨c', hc's, ?_⟩
    simp only [hc', ↓reduceDIte, Finset.mem_image]
    exact ⟨eC.symm ⟨x, hx⟩, hj, by simp⟩

/-- Every antipodal shadow belongs to `C`. -/
theorem antipodalShadows_subset {G : SimpleGraph V} {C : Finset V}
    {eC : cycleGraph C.card ≃g G.induce (C : Set V)} {v : V} :
    antipodalShadows G C eC v ⊆ C := fun _ hx ↦ (mem_antipodalShadows_iff.mp hx).1

/-- Whenever `C` is nonempty, `antipodalShadows G C eC v` is nonempty. -/
theorem antipodalShadows_nonempty {G : SimpleGraph V} {C : Finset V} (hC : C.Nonempty)
    (eC : cycleGraph C.card ≃g G.induce (C : Set V)) (v : V) :
    (antipodalShadows G C eC v).Nonempty := by
  obtain ⟨c', hc's⟩ := shadowSet_nonempty hC v
  have hc' : c' ∈ C := shadowSet_subset hc's
  obtain ⟨j, hj⟩ := cycleAntipodes_nonempty (Finset.card_pos.mpr hC) (eC.symm ⟨c', hc'⟩)
  exact ⟨(eC j).1, mem_antipodalShadows_iff.mpr ⟨(eC j).2, c', hc's, hc', by simpa using hj⟩⟩

private lemma shadowSet_eq_shadowSet_blockGate {G : SimpleGraph V} (hG : G.Connected)
    {B : Set V} (hB : G.IsBlock B) {C : Finset V} (hCB : (C : Set V) ⊆ B) (v : V) :
    shadowSet G C v = shadowSet G C (blockGate hG hB v).1 := by
  classical
  ext x
  rw [mem_shadowSet_iff_forall_edist_le, mem_shadowSet_iff_forall_edist_le]
  refine and_congr_right fun hx ↦ ?_
  have hdec : ∀ y ∈ C, G.dist v y = G.dist v (blockGate hG hB v).1 +
      G.dist (blockGate hG hB v).1 y := fun y hy ↦ by
    have := dist_eq_dist_blockGate_add hG hB v ⟨y, hCB hy⟩
    rwa [isometric_isBlock hB] at this
  have hcast : ∀ a b : V, G.edist a b = (G.dist a b : ℕ∞) := fun a b ↦
    ((hG a b).coe_dist_eq_edist).symm
  simp only [hcast, Nat.cast_le]
  exact ⟨fun h y hy ↦ by have := h y hy; rw [hdec x hx, hdec y hy] at this; omega,
    fun h y hy ↦ by rw [hdec x hx, hdec y hy]; have := h y hy; omega⟩

private lemma exists_walk_split_dist {G : SimpleGraph V} (hG : G.Connected)
    {a b w x : V} (hhit : ∀ p : G.Walk w x, a ∈ p.support ∨ b ∈ p.support) :
    ∃ z : V, (z = a ∨ z = b) ∧ G.dist w z + G.dist z x ≤ G.dist w x := by
  classical
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist w x
  obtain ⟨z, hzab, hzp⟩ : ∃ z, (z = a ∨ z = b) ∧ z ∈ p.support :=
    (hhit p).elim (fun h ↦ ⟨a, Or.inl rfl, h⟩) (fun h ↦ ⟨b, Or.inr rfl, h⟩)
  have hspec : (p.takeUntil z hzp).length + (p.dropUntil z hzp).length = p.length := by
    have := congrArg Walk.length (p.take_spec hzp); rwa [Walk.length_append] at this
  have h1 : G.dist w z ≤ (p.takeUntil z hzp).length := G.dist_le _
  have h2 : G.dist z x ≤ (p.dropUntil z hzp).length := G.dist_le _
  exact ⟨z, hzab, by omega⟩

private lemma shadowSet_subset_of_walk_hits [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {C : Finset V} {a b w : V} (ha : a ∈ C) (hb : b ∈ C)
    (hhit : ∀ y ∈ C, ∀ p : G.Walk w y, a ∈ p.support ∨ b ∈ p.support) :
    shadowSet G C w ⊆ ({a, b} : Finset V) := by
  intro x hx
  obtain ⟨hxC, hxmin⟩ := mem_shadowSet_iff_forall_edist_le.mp hx
  by_contra hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  obtain ⟨z, rfl | rfl, hsplit⟩ := exists_walk_split_dist hG (hhit x hxC)
  all_goals
    have h2 : 1 ≤ G.dist z x := (hG z x).pos_dist_of_ne (by aesop)
    have hle := hxmin z (by assumption)
    rw [← (hG w x).coe_dist_eq_edist, ← (hG w z).coe_dist_eq_edist, Nat.cast_le] at hle
    omega

private lemma walk_hits_inGap {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B)
    {N : ℕ} (e : Fin N ≃ B) {C : Finset V} [NeZero C.card] (hC : IsInnerFace G C)
    (hCB : (C : Set V) ⊆ B) (c : Fin C.card ↪o Fin N)
    (hc0 : (c ⟨0, by have := hC.three_le_card; omega⟩).val = 0)
    (hNC : ((G.induce B).comap e.toEmbedding).HasNoncrossingEdges)
    (hc_adj : ∀ i j : Fin C.card,
      ((G.induce B).comap e.toEmbedding).Adj (c i) (c j) ↔ (cycleGraph C.card).Adj i j)
    (hc_memC : ∀ i : Fin C.card, (e (c i)).1 ∈ C)
    (hmemC_ex : ∀ y ∈ C, ∃ k : Fin C.card, (e (c k)).1 = y)
    {j : Fin C.card} {w : V} (hwB : w ∈ B) (hj : inGap c j (e.symm ⟨w, hwB⟩)) :
    ∀ y ∈ C, ∀ p : G.Walk w y,
      (e (c j)).1 ∈ p.support ∨ (e (c (j + 1))).1 ∈ p.support := by
  classical
  intro y hy p
  obtain ⟨k, rfl⟩ := hmemC_ex y hy
  let p' := p.bypass
  have hp'B : ∀ z ∈ p'.support, z ∈ B :=
    fun z hz ↦ mem_of_mem_support_of_isBlock hB hwB (hCB (hc_memC k)) p.bypass_isPath hz
  let q := p'.induce B hp'B
  let isoH : (G.induce B).comap e.toEmbedding ≃g G.induce B :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  let qH : ((G.induce B).comap e.toEmbedding).Walk (e.symm ⟨w, hwB⟩) (c k) :=
    (q.map isoH.symm.toHom).copy rfl
      (by change e.symm ⟨(e (c k)).1, _⟩ = c k; simp [Equiv.symm_apply_apply])
  have hhits := inGap_walk_hits hNC hC.three_le_card c hc0 hc_adj hj qH
  have hsupp : qH.support = (q.map isoH.symm.toHom).support := Walk.support_copy _ _ _
  rw [hsupp, Walk.support_map] at hhits
  have hmap := Walk.support_map (Embedding.induce B).toHom q
  rw [Walk.map_induce] at hmap
  refine hhits.imp (fun h ↦ ?_) (fun h ↦ ?_) <;>
    · obtain ⟨z, hz, hze⟩ := List.mem_map.mp h
      have hz' : z.1 = _ :=
        congrArg Subtype.val (e.symm.injective (hze.trans (e.symm_apply_apply _).symm))
      exact p.support_bypass_subset_support (hz' ▸ hmap ▸ List.mem_map_of_mem hz)

private lemma shadowSet_adj_bound_left_mem [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {B : Set V} (hB : G.IsBlock B) {N : ℕ} (e : Fin N ≃ B) {C : Finset V} [NeZero C.card]
    (hC : IsInnerFace G C) (hCB : (C : Set V) ⊆ B) (c : Fin C.card ↪o Fin N)
    (hc0 : (c ⟨0, by have := hC.three_le_card; omega⟩).val = 0)
    (hNC : ((G.induce B).comap e.toEmbedding).HasNoncrossingEdges)
    (hc_adj : ∀ i j : Fin C.card,
      ((G.induce B).comap e.toEmbedding).Adj (c i) (c j) ↔ (cycleGraph C.card).Adj i j)
    (hc_memC : ∀ i : Fin C.card, (e (c i)).1 ∈ C)
    (hmemC_ex : ∀ y ∈ C, ∃ k : Fin C.card, (e (c k)).1 = y)
    {gu gv : B} (hstepB : (G.induce B).IsStepOrStay gu gv) (huC : gu.1 ∈ C) :
    ∃ (a b : V) (ha : a ∈ C) (hb : b ∈ C), (G.induce (C : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧
      shadowSet G C gu.1 ⊆ ({a, b} : Finset V) ∧ shadowSet G C gv.1 ⊆ ({a, b} : Finset V) := by
  by_cases hvC : gv.1 ∈ C
  · rcases hstepB with heq | hadj
    · obtain ⟨i, hi⟩ := hmemC_ex gu.1 huC
      refine ⟨(e (c i)).1, (e (c (i + 1))).1, hc_memC i, hc_memC (i + 1),
        (hc_adj i (i + 1)).mpr (TauCeti.cycleGraph_adj_add_one hC.three_le_card i), ?_, ?_⟩
      · rw [shadowSet_self_of_mem huC, hi]; simp
      · rw [← heq, shadowSet_self_of_mem huC, hi]; simp
    · exact ⟨gu.1, gv.1, huC, hvC, hadj,
        by rw [shadowSet_self_of_mem huC]; simp, by rw [shadowSet_self_of_mem hvC]; simp⟩
  · have hnot : e.symm gv ∉ Set.range c := fun ⟨k, hk⟩ ↦ hvC (by
      have := congrArg (fun t ↦ (e t).1) hk; simp only [Equiv.apply_symm_apply] at this
      exact this ▸ hc_memC k)
    obtain ⟨j, hj⟩ := exists_inGap hC.three_le_card c hc0 hnot
    have hhit := walk_hits_inGap hB e hC hCB c hc0 hNC hc_adj hc_memC hmemC_ex gv.2 hj
    have hsh_v := shadowSet_subset_of_walk_hits hG (hc_memC j) (hc_memC (j + 1)) hhit
    rcases hstepB with heq | hadj
    · exact absurd (heq ▸ huC) hvC
    · obtain ⟨k, hk⟩ := hmemC_ex gu.1 huC
      have hadjH : ((G.induce B).comap e.toEmbedding).Adj (e.symm gv) (c k) := by
        change G.Adj (e (e.symm gv)).1 (e (c k)).1; simpa [hk] using hadj.symm
      refine ⟨(e (c j)).1, (e (c (j + 1))).1, hc_memC j, hc_memC (j + 1),
        (hc_adj j (j + 1)).mpr (TauCeti.cycleGraph_adj_add_one hC.three_le_card j), ?_, hsh_v⟩
      rw [shadowSet_self_of_mem huC]
      rcases inGap_adj_c hNC hC.three_le_card c hc_adj hj hadjH with rfl | rfl <;> simp [← hk]

/-- For any finite connected outerplanar graph `G`, inner face `C`, and `G.IsStepOrStay u v`,
there exists an edge `a ~ b` of `C` containing both `shadowSet G C u` and `shadowSet G C v`. -/
theorem shadowSet_adj_bound [Finite V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hO : G.IsOuterplanar) {C : Finset V} (hC : IsInnerFace G C) {u v : V}
    (huv : G.IsStepOrStay u v) :
    ∃ (a b : V) (ha : a ∈ C) (hb : b ∈ C), (G.induce (C : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧
      shadowSet G C u ⊆ ({a, b} : Finset V) ∧ shadowSet G C v ⊆ ({a, b} : Finset V) := by
  obtain ⟨eC⟩ := hC.2
  obtain ⟨B, N, e, c, rev, hB, hCB, _, hNC, hc0, hc_adj, hc_eq⟩ :=
    exists_noncrossing_cycleEmb_of_isInnerFace hO hC eC.symm
  let _ : NeZero C.card := ⟨by have := hC.three_le_card; omega⟩
  have hc_memC : ∀ i : Fin C.card, (e (c i)).1 ∈ C := fun i ↦ by
    rw [hc_eq i]; exact (eC.symm _).2
  have hmemC_ex : ∀ y ∈ C, ∃ k : Fin C.card, (e (c k)).1 = y := fun y hy ↦ by
    let j := eC ⟨y, hy⟩
    exact ⟨if rev then -j else j, by rw [hc_eq]; cases rev <;> simp [j]⟩
  have hstepB := isStepOrStay_blockGate hG hB huv
  rw [shadowSet_eq_shadowSet_blockGate hG hB hCB u,
    shadowSet_eq_shadowSet_blockGate hG hB hCB v]
  set gu := blockGate hG hB u
  set gv := blockGate hG hB v
  by_cases huC : gu.1 ∈ C
  · exact shadowSet_adj_bound_left_mem hG hB e hC hCB c hc0 hNC hc_adj hc_memC hmemC_ex hstepB huC
  · by_cases hvC : gv.1 ∈ C
    · obtain ⟨a, b, ha, hb, hab, hgv, hgu⟩ := shadowSet_adj_bound_left_mem hG hB e hC hCB c hc0
        hNC hc_adj hc_memC hmemC_ex hstepB.symm hvC
      exact ⟨a, b, ha, hb, hab, hgu, hgv⟩
    · have hnot_range : ∀ w (hwB : w ∈ B), w ∉ C → e.symm ⟨w, hwB⟩ ∉ Set.range c :=
        fun w hwB hwC ⟨k, hk⟩ ↦ hwC (by
          have := congrArg (fun t ↦ (e t).1) hk; simp only [Equiv.apply_symm_apply] at this
          exact this ▸ hc_memC k)
      obtain ⟨ju, hju⟩ := exists_inGap hC.three_le_card c hc0 (hnot_range gu.1 gu.2 huC)
      have hhit_u := walk_hits_inGap hB e hC hCB c hc0 hNC hc_adj hc_memC hmemC_ex gu.2 hju
      have hsh_u := shadowSet_subset_of_walk_hits hG (hc_memC ju) (hc_memC (ju + 1)) hhit_u
      refine ⟨(e (c ju)).1, (e (c (ju + 1))).1, hc_memC ju, hc_memC (ju + 1),
        (hc_adj ju (ju + 1)).mpr (TauCeti.cycleGraph_adj_add_one hC.three_le_card ju), hsh_u, ?_⟩
      rcases hstepB with heq | hadj
      · simpa [heq] using hsh_u
      · have hadjH : ((G.induce B).comap e.toEmbedding).Adj (e.symm gu) (e.symm gv) := by
          change G.Adj (e (e.symm gu)).1 (e (e.symm gv)).1; simpa using hadj
        have hjv := inGap_adj_of_notMem hNC hC.three_le_card c hc0 hc_adj hju
          (hnot_range gv.1 gv.2 hvC) hadjH
        have hhit_v := walk_hits_inGap hB e hC hCB c hc0 hNC hc_adj hc_memC hmemC_ex gv.2 hjv
        exact shadowSet_subset_of_walk_hits hG (hc_memC ju) (hc_memC (ju + 1)) hhit_v

/-- Every shadow set in a finite connected outerplanar graph has cardinality at most `2`. -/
theorem card_shadowSet_le_two [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hO : G.IsOuterplanar) {C : Finset V} (hC : IsInnerFace G C) (v : V) :
    (shadowSet G C v).card ≤ 2 := by
  classical
  obtain ⟨a, b, _, _, _, hsub, _⟩ := shadowSet_adj_bound hG hO hC (G.isStepOrStay_refl v)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- **Remark (`\label{claim1}`, `main.tex:389-391`)**, induced-cycle form: for every step-or-stay
move `G.IsStepOrStay v u` and every `x ∈ antipodalShadows G C eC v`, there exists
`y ∈ antipodalShadows G C eC u` such that `⟨x, _⟩` and `⟨y, _⟩` are step-or-stay in
`G.induce (C : Set V)`. -/
theorem exists_induce_isStepOrStay_antipodalShadows [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hO : G.IsOuterplanar) {C : Finset V} (hC : IsInnerFace G C)
    (eC : cycleGraph C.card ≃g G.induce (C : Set V)) {v u x : V}
    (hvu : G.IsStepOrStay v u) (hx : x ∈ antipodalShadows G C eC v) :
    ∃ (y : V) (hy : y ∈ antipodalShadows G C eC u),
      (G.induce (C : Set V)).IsStepOrStay
        ⟨x, antipodalShadows_subset hx⟩ ⟨y, antipodalShadows_subset hy⟩ := by
  classical
  obtain ⟨a, b, _, _, hab, hsub_v, hsub_u⟩ := shadowSet_adj_bound hG hO hC hvu
  obtain ⟨hxC, c', hc's, hc', hj⟩ := mem_antipodalShadows_iff.mp hx
  obtain ⟨w, hws⟩ := shadowSet_nonempty hC.nonempty u
  have hwC : w ∈ C := shadowSet_subset hws
  by_cases hcw : c' = w
  · subst hcw
    exact ⟨x, mem_antipodalShadows_iff.mpr ⟨hxC, c', hws, hc', hj⟩,
      (G.induce (C : Set V)).isStepOrStay_refl _⟩
  · have hc'ab : c' = a ∨ c' = b := by simpa using hsub_v hc's
    have hwab : w = a ∨ w = b := by simpa using hsub_u hws
    have hadj_cw : (G.induce (C : Set V)).Adj ⟨c', hc'⟩ ⟨w, hwC⟩ := by
      rcases hc'ab with rfl | rfl <;> rcases hwab with rfl | rfl
      all_goals first | exact absurd rfl hcw | exact hab | exact hab.symm
    obtain ⟨j₂, hj₂, hstep⟩ :=
      cycleAntipodes_step_of_adj hC.three_le_card (eC.symm.map_rel_iff.mpr hadj_cw) hj
    refine ⟨(eC j₂).1, mem_antipodalShadows_iff.mpr ⟨(eC j₂).2, w, hws, hwC, by simpa using hj₂⟩,
      ?_⟩
    rcases hstep with heq | hadj_j
    · exact Or.inl (eC.symm.injective (by simpa using heq))
    · exact Or.inr (by simpa using eC.map_rel_iff.mpr hadj_j)

/-- **Remark (`\label{claim1}`, `main.tex:389-391`)**: for every step-or-stay move
`G.IsStepOrStay v u` and every `x ∈ antipodalShadows G C eC v`, there exists
`y ∈ antipodalShadows G C eC u` with `G.IsStepOrStay x y`. -/
theorem exists_adj_or_eq_antipodalShadows [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hO : G.IsOuterplanar) {C : Finset V} (hC : IsInnerFace G C)
    (eC : cycleGraph C.card ≃g G.induce (C : Set V)) {v u x : V}
    (hvu : G.IsStepOrStay v u) (hx : x ∈ antipodalShadows G C eC v) :
    ∃ y ∈ antipodalShadows G C eC u, G.IsStepOrStay x y := by
  obtain ⟨y, hy, hstep⟩ := exists_induce_isStepOrStay_antipodalShadows hG hO hC eC hvu hx
  exact ⟨y, hy, hstep.elim (fun h ↦ Or.inl (congrArg Subtype.val h)) Or.inr⟩

/-- For any finite connected outerplanar graph `G`, inner face `C`, and vertex `c : V`, every
antipodal shadow `r ∈ antipodalShadows G C eC c` satisfies
`((C.card / 2 : ℕ) : ℕ∞) ≤ G.edist c r`. -/
theorem div_two_le_edist_of_mem_antipodalShadows [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hO : G.IsOuterplanar) {C : Finset V} (hC : IsInnerFace G C)
    (eC : cycleGraph C.card ≃g G.induce (C : Set V)) {c r : V}
    (hr : r ∈ antipodalShadows G C eC c) :
    ((C.card / 2 : ℕ) : ℕ∞) ≤ G.edist c r := by
  classical
  rw [← (hG c r).coe_dist_eq_edist, Nat.cast_le]
  obtain ⟨hrC, c', hc's, hc', hj⟩ := mem_antipodalShadows_iff.mp hr
  have hdist_cr : G.dist c' r = C.card / 2 := by
    rw [← dist_induce_isInnerFace_eq_dist hO hC hc' hrC,
      (eC.symm.dist_eq ⟨c', hc'⟩ ⟨r, hrC⟩).symm.trans (mem_cycleAntipodes_iff.mp hj)]
  obtain ⟨B, N, e, c_emb, rev, hB, hCB, _, hNC, hc0, hc_adj, hc_eq⟩ :=
    exists_noncrossing_cycleEmb_of_isInnerFace hO hC eC
  let _ : NeZero C.card := ⟨by have := hC.three_le_card; omega⟩
  have hc_memC : ∀ i : Fin C.card, (e (c_emb i)).1 ∈ C := fun i ↦ by
    rw [hc_eq i]; exact (eC _).2
  have hmemC_ex : ∀ y ∈ C, ∃ k : Fin C.card, (e (c_emb k)).1 = y := fun y hy ↦ by
    let j := eC.symm ⟨y, hy⟩
    exact ⟨if rev then -j else j, by rw [hc_eq]; cases rev <;> simp [j]⟩
  let g := blockGate hG hB c
  have hc's_g : c' ∈ shadowSet G C g.1 := by
    rwa [← shadowSet_eq_shadowSet_blockGate hG hB hCB c]
  have hdist_de : G.dist c r = G.dist c g.1 + (G.induce B).dist g ⟨r, hCB hrC⟩ :=
    dist_eq_dist_blockGate_add hG hB c ⟨r, hCB hrC⟩
  rw [isometric_isBlock hB] at hdist_de
  dsimp only at hdist_de
  suffices C.card / 2 ≤ G.dist g.1 r by omega
  by_cases hgC : g.1 ∈ C
  · rw [shadowSet_self_of_mem hgC, Finset.mem_singleton] at hc's_g
    rw [← hc's_g, hdist_cr]
  · have hg_not : e.symm g ∉ Set.range c_emb := fun ⟨k, hk⟩ ↦ hgC (by
      have := congrArg (fun t ↦ (e t).1) hk; simp only [Equiv.apply_symm_apply] at this
      exact this ▸ hc_memC k)
    obtain ⟨j, hj⟩ := exists_inGap hC.three_le_card c_emb hc0 hg_not
    have hhit := walk_hits_inGap hB e hC hCB c_emb hc0 hNC hc_adj hc_memC hmemC_ex g.2 hj
    obtain ⟨z, hz_ab, hsplit⟩ := exists_walk_split_dist hG (hhit r hrC)
    have hzC : z ∈ C := hz_ab.elim (fun heq ↦ heq ▸ hc_memC j) (fun heq ↦ heq ▸ hc_memC (j + 1))
    have hgz_pos : 1 ≤ G.dist g.1 z := (hG g.1 z).pos_dist_of_ne fun h ↦ hgC (h ▸ hzC)
    have hsh_sub : shadowSet G C g.1 ⊆ ({(e (c_emb j)).1, (e (c_emb (j + 1))).1} : Finset V) :=
      shadowSet_subset_of_walk_hits hG (hc_memC j) (hc_memC (j + 1)) hhit
    have hc'z : G.dist c' z ≤ 1 := by
      have hc'ab : c' = (e (c_emb j)).1 ∨ c' = (e (c_emb (j + 1))).1 := by
        simpa using hsh_sub hc's_g
      have hadj_j : G.Adj (e (c_emb j)).1 (e (c_emb (j + 1))).1 :=
        (hc_adj j (j + 1)).mpr (TauCeti.cycleGraph_adj_add_one hC.three_le_card j)
      rcases hc'ab with hc'_eq | hc'_eq <;> rcases hz_ab with hz_eq | hz_eq <;> rw [hc'_eq, hz_eq]
      all_goals first | exact (SimpleGraph.dist_self).trans_le (Nat.zero_le 1) |
        exact (dist_eq_one_iff_adj.mpr hadj_j).le |
        exact (dist_eq_one_iff_adj.mpr hadj_j.symm).le
    have htri := hG.dist_triangle (u := c') (v := z) (w := r)
    omega

/-- **Outerplanar lower bound (`main.tex:393`)**: for every finite connected outerplanar graph `G`
and every inner face `C` of `G`, `((C.card / 2 - 1 : ℕ) : ℕ∞) ≤ radiusCaptureNumber G`. -/
theorem div_two_sub_one_le_radiusCaptureNumber_of_isInnerFace [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hO : G.IsOuterplanar) {C : Finset V} (hC : IsInnerFace G C) :
    ((C.card / 2 - 1 : ℕ) : ℕ∞) ≤ radiusCaptureNumber G := by
  by_cases hC4 : 4 ≤ C.card
  · obtain ⟨eC⟩ := hC.2
    set M : ℕ := C.card / 2
    rw [show M - 1 = M - 2 + 1 by omega]
    refine succ_le_radiusCaptureNumber_iff.mpr ?_
    refine not_isRadiusCaptureWin_of_invariant
      (fun c r ↦ r ∈ antipodalShadows G C eC.symm c)
      (fun c₁ ↦ antipodalShadows_nonempty hC.nonempty eC.symm c₁) ?_ ?_
    · intro c r hr hd
      have hle := (div_two_le_edist_of_mem_antipodalShadows hG hO hC eC.symm hr).trans hd
      rw [Nat.cast_le] at hle
      omega
    · intro c r c' hr hc'
      have hM_le := div_two_le_edist_of_mem_antipodalShadows hG hO hC eC.symm hr
      have hc'dist : G.edist c c' ≤ 1 := by
        rw [edist_le_one_iff_adj_or_eq]; exact hc'.elim (fun h ↦ Or.inr h) Or.inl
      refine ⟨fun hd ↦ ?_, ?_⟩
      · have hbound : (M : ℕ∞) ≤ 1 + ((M - 2 : ℕ) : ℕ∞) :=
          hM_le.trans (G.edist_triangle.trans (add_le_add hc'dist hd))
        rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at hbound
        omega
      · obtain ⟨r', hr', hstep⟩ := exists_adj_or_eq_antipodalShadows hG hO hC eC.symm hc' hr
        exact ⟨r', hstep, hr'⟩
  · rw [show C.card / 2 - 1 = 0 by omega, Nat.cast_zero]
    exact zero_le

end ShadowsAndLowerBound

end Papers.arxiv_2502_10136
