module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02373.ATCMultiSubseg
public import Papers.arxiv_2505_02373.DavenportSchinzel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Guard ATC: Recursive Greedy Stages (Lemma 13) and Rational Degree Bounds (Lemma 14)

This module formalizes the recursive greedy structure and rational-degree algebra of Section 3.3
of Kang–Kim–Ahn (`main.tex:759-857`):
1. Recursive greedy guard placement (`fFuncI`, `gFuncI`, `unseen`), its full inductive invariant,
   **Lemma 13** (`guard_location_greedy_recursive`, `main.tex:770-774`), and exact feasibility
   characterizations for even and odd `k`.
2. Visibility sets $U_i(h), V_i(h), \overline{V}_i(h)$ and uncovered edge parts $e(i, h)$.
3. **Lemma 14** (`rational_function_degree`, `main.tex:818-857`): exact polynomial construction
   $(\alpha, \beta, \gamma)$ showing that next-stage guard rays lie in $\Pi_{i, i-1}$ with
   strictly positive denominators.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.fFuncI`, `gFuncI`, `unseen`: recursive greedy guards and
  uncovered terrain parts (`main.tex:759-766`).
- `Papers.arxiv_2505_02373.Terrain.fullVisSet`, `partialLeftSet`, `partialRightSet`,
  `uncoveredEdgePart`: $U_i(h)$, $V_i(h)$, $\overline{V}_i(h)$, $e(i, h)$ (`main.tex:793-816`).
- `Papers.arxiv_2505_02373.Terrain.nextGuardRatFunc`: exact $\Pi_{i, i-1}$ formula from
  `main.tex:845-851`.

## Main results

- `Papers.arxiv_2505_02373.Terrain.guard_location_greedy_recursive` (**Lemma 13**).
- `Papers.arxiv_2505_02373.Terrain.atcFeasible_even_iff_unseen_empty`,
  `atcFeasible_odd_iff_gFuncI_le_fFuncI`.
- `Papers.arxiv_2505_02373.Terrain.rational_function_degree` (**Lemma 14**).
-/

public section

namespace Papers.arxiv_2505_02373

open Polynomial

namespace Terrain

variable (T : Terrain)

/-! ### Recursive greedy guard placement (`fFuncI`, `gFuncI`, `unseen`) and Lemma 13 -/

/-- Uncovered open sub-segment `(pR, pL)` of edge `e` after placing left guard `(fx, h)` and right
guard `(gx, h)` with `fx < gx`: returns `none` iff `e` is completely covered by `{(fx, h), (gx, h)}`
or lies outside `(fx, gx)`, and `some (pR, pL)` with `pR.1 < pL.1` otherwise. -/
noncomputable def uncoveredSubSeg (e : Fin T.numEdges) (fx gx h : ℝ) :
    Option ((ℝ × ℝ) × (ℝ × ℝ)) :=
  if (T.leftVert e).1 ≤ fx ∨ gx ≤ (T.rightVert e).1 then none
  else
    let pL := T.leftVisCut e fx h
    let pR := T.rightVisCut e gx h
    if pR.1 < pL.1 then some (pR, pL) else none

/-- Recursive greedy state `(f_{m+1}(h), g_{m+1}(h), U_{m+1}(h))` (`main.tex:759-766`), indexed by
`m = i - 1` so `m = 0` gives `(f_1(h), g_1(h), T)`. -/
noncomputable def greedyStageAux (T : Terrain) :
    ℕ → ℝ → WithTop ℝ × WithBot ℝ × Set (ℝ × ℝ)
  | 0, h => (T.fFunc h, T.gFunc h, T.graph)
  | m + 1, h =>
    let st := T.greedyStageAux m h
    match st.1, st.2.1 with
    | ((fx : ℝ) : WithTop ℝ), ((gx : ℝ) : WithBot ℝ) =>
      if fx < gx then
        let S := st.2.2 \ (T.visSet (fx, h) ∪ T.visSet (gx, h))
        let fNext : WithTop ℝ := Finset.univ.inf fun e : Fin T.numEdges =>
          match T.uncoveredSubSeg e fx gx h with
          | none => ⊤
          | some (pR, pL) => T.fSubEdge pR pL h
        let gNext : WithBot ℝ := Finset.univ.sup fun e : Fin T.numEdges =>
          match T.uncoveredSubSeg e fx gx h with
          | none => ⊥
          | some (pR, pL) => T.gSubEdge pR pL h
        (fNext, gNext, S)
      else (⊤, ⊥, ∅)
    | _, _ => (⊤, ⊥, ∅)

/-- Step equation for `greedyStageAux`. -/
theorem greedyStageAux_succ (m : ℕ) (h : ℝ) :
    T.greedyStageAux (m + 1) h =
      let st := T.greedyStageAux m h
      match st.1, st.2.1 with
      | ((fx : ℝ) : WithTop ℝ), ((gx : ℝ) : WithBot ℝ) =>
        if fx < gx then
          (Finset.univ.inf fun e : Fin T.numEdges =>
            match T.uncoveredSubSeg e fx gx h with
            | none => ⊤ | some (pR, pL) => T.fSubEdge pR pL h,
           Finset.univ.sup fun e : Fin T.numEdges =>
            match T.uncoveredSubSeg e fx gx h with
            | none => ⊥ | some (pR, pL) => T.gSubEdge pR pL h,
           st.2.2 \ (T.visSet (fx, h) ∪ T.visSet (gx, h)))
        else (⊤, ⊥, ∅)
      | _, _ => (⊤, ⊥, ∅) := by rfl

/-- The $i$-th recursive left greedy guard function $f_i(h)$ (`main.tex:759-765`; 1-indexed so
`fFuncI 1 h = T.fFunc h`). -/
noncomputable def fFuncI (i : ℕ) (h : ℝ) : WithTop ℝ :=
  (T.greedyStageAux (i - 1) h).1

/-- The $i$-th recursive right greedy guard function $g_i(h)$ (`main.tex:759-766`; 1-indexed so
`gFuncI 1 h = T.gFunc h`). -/
noncomputable def gFuncI (i : ℕ) (h : ℝ) : WithBot ℝ :=
  (T.greedyStageAux (i - 1) h).2.1

/-- The remaining uncovered terrain $\mathcal{U}_i(h)$ before placing the $i$-th pair of guards
(`main.tex:759-762`; 1-indexed so `unseen 1 h = T.graph`). -/
noncomputable def unseen (i : ℕ) (h : ℝ) : Set (ℝ × ℝ) :=
  (T.greedyStageAux (i - 1) h).2.2

/-- Base identity `fFuncI 1 h = T.fFunc h`. -/
theorem fFuncI_one (h : ℝ) : T.fFuncI 1 h = T.fFunc h := by rfl

/-- Base identity `gFuncI 1 h = T.gFunc h`. -/
theorem gFuncI_one (h : ℝ) : T.gFuncI 1 h = T.gFunc h := by rfl

/-- Base identity `unseen 1 h = T.graph`. -/
theorem unseen_one (h : ℝ) : T.unseen 1 h = T.graph := by rfl

/-- Core inductive invariant of `greedyStageAux m h` for `h ≥ T.maxY`. -/
theorem greedyStageAux_invariant {h : ℝ} (hh : T.maxY ≤ h) (m : ℕ) :
    let st := T.greedyStageAux m h
    st.2.2 ⊆ T.graph ∧
    (∀ p ∈ st.2.2, st.1 ≤ T.fPoint p h ∧ T.gPoint p h ≤ st.2.1) ∧
    (∀ x : ℝ, st.1 < (x : WithTop ℝ) → ∃ p ∈ st.2.2, T.fPoint p h < (x : WithTop ℝ)) ∧
    (∀ x : ℝ, (x : WithBot ℝ) < st.2.1 → ∃ p ∈ st.2.2, (x : WithBot ℝ) < T.gPoint p h) ∧
    (∃ G : Finset (ℝ × ℝ), G.card ≤ 2 * m ∧ (∀ u ∈ G, u ∈ altitudeLine h) ∧
      T.CoversSet G (T.graph \ st.2.2)) ∧
    (∀ p ∈ st.2.2, ∀ j < m,
      match (T.greedyStageAux j h).1, (T.greedyStageAux j h).2.1 with
      | ((fx : ℝ) : WithTop ℝ), ((gx : ℝ) : WithBot ℝ) => fx < p.1 ∧ p.1 < gx
      | _, _ => False) := by
  induction m with
  | zero =>
    refine ⟨Set.Subset.refl _, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_,
      ⟨∅, by simp, fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩,
      fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
    · change p ∈ T.graph at hp
      have hpU := T.graph_eq_iUnion_edgeSeg ▸ hp
      obtain ⟨e, hpe⟩ := Set.mem_iUnion.mp hpU
      have hp' := (T.mem_edgeSeg_iff e p).mp hpe
      exact ⟨(T.fFunc_le_fEdge e h).trans (by
          rw [← T.fSubEdge_full hh e]
          exact T.fSubEdge_le_fPoint hh (T.leftVert_mem_edgeSeg e)
            (T.rightVert_mem_edgeSeg e) hpe hp'.1 hp'.2.1),
        le_trans (by
          rw [← T.gSubEdge_full hh e]
          exact T.gPoint_le_gSubEdge hh (T.leftVert_mem_edgeSeg e)
            (T.rightVert_mem_edgeSeg e) hpe hp'.1 hp'.2.1) (T.gEdge_le_gFunc e h)⟩
    · have hnot : ¬ (x : WithTop ℝ) ≤ T.fFunc h := hx.not_ge
      rw [T.fFunc_eq_inf_verts, Finset.le_inf_iff] at hnot; push Not at hnot
      obtain ⟨v, _, hv⟩ := hnot
      exact ⟨T.verts v, T.vert_mem_graph v, hv⟩
    · have hnot : ¬ T.gFunc h ≤ (x : WithBot ℝ) := hx.not_ge
      rw [T.gFunc_eq_sup_verts, Finset.sup_le_iff] at hnot; push Not at hnot
      obtain ⟨v, _, hv⟩ := hnot
      exact ⟨T.verts v, T.vert_mem_graph v, hv⟩
    · rw [T.coversSet_iff]
      intro p ⟨hp1, hp2⟩; exact (hp2 hp1).elim
  | succ m ih =>
    obtain ⟨hsub, hfg_le, hf_sharp, hg_sharp, ⟨G, hGcard, hGalt, hGcov⟩, hstrict⟩ := ih
    set st := T.greedyStageAux m h
    rw [T.greedyStageAux_succ m h]
    dsimp only
    have hcov_left : ∀ (x : ℝ), (x : WithTop ℝ) ≤ st.1 →
        ∀ p ∈ st.2.2, p.1 ≤ x → T.Visible (x, h) p := fun x hx p hp hpx =>
      (T.visible_right_iff_le_fPoint hh (hsub hp) hpx).mpr (hx.trans (hfg_le p hp).1)
    have hcov_right : ∀ (x : ℝ), st.2.1 ≤ (x : WithBot ℝ) →
        ∀ p ∈ st.2.2, x ≤ p.1 → T.Visible (x, h) p := fun x hx p hp hxp =>
      (T.visible_left_iff_gPoint_le hh (hsub hp) hxp).mpr ((hfg_le p hp).2.trans hx)
    cases hf : st.1 with
    | top =>
      dsimp only
      refine ⟨Set.empty_subset _, fun _ h => h.elim, fun _ h => (not_top_lt h).elim,
        fun _ h => (not_lt_bot h).elim, ?_, fun _ h => h.elim⟩
      set xMax := T.xMax
      refine ⟨insert (xMax, h) G, (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huG
        · exact (mem_altitudeLine_iff _ _).mpr rfl
        · exact hGalt u huG
      · rw [Set.sdiff_empty, T.coversSet_iff]
        intro p hp
        by_cases hps : p ∈ st.2.2
        · exact ⟨(xMax, h), Finset.mem_insert_self _ _,
            hcov_left xMax (by rw [hf]; exact le_top) p hps ((T.mem_graph_iff p).mp hp).2.1⟩
        · obtain ⟨u, hu, hvis⟩ := (T.coversSet_iff _ _).mp hGcov p ⟨hp, hps⟩
          exact ⟨u, Finset.mem_insert_of_mem hu, hvis⟩
    | coe fx =>
      cases hg : st.2.1 with
      | bot =>
        dsimp only
        refine ⟨Set.empty_subset _, fun _ h => h.elim, fun _ h => (not_top_lt h).elim,
          fun _ h => (not_lt_bot h).elim, ?_, fun _ h => h.elim⟩
        set xMin := T.xMin
        refine ⟨insert (xMin, h) G, (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huG
          · exact (mem_altitudeLine_iff _ _).mpr rfl
          · exact hGalt u huG
        · rw [Set.sdiff_empty, T.coversSet_iff]
          intro p hp
          by_cases hps : p ∈ st.2.2
          · exact ⟨(xMin, h), Finset.mem_insert_self _ _,
              hcov_right xMin (by rw [hg]; exact bot_le) p hps ((T.mem_graph_iff p).mp hp).1⟩
          · obtain ⟨u, hu, hvis⟩ := (T.coversSet_iff _ _).mp hGcov p ⟨hp, hps⟩
            exact ⟨u, Finset.mem_insert_of_mem hu, hvis⟩
      | coe gx =>
        dsimp only
        by_cases hfg_lt : fx < gx
        · simp only [hfg_lt, ↓reduceIte]
          set S' := st.2.2 \ (T.visSet (fx, h) ∪ T.visSet (gx, h))
          have hS'_sub : S' ⊆ T.graph := Set.sdiff_subset.trans hsub
          have hS'_strict : ∀ p ∈ S', fx < p.1 ∧ p.1 < gx := fun p ⟨hpS, hpNot⟩ => by
            refine ⟨lt_of_not_ge fun hle => hpNot (Or.inl ((T.mem_visSet_iff _ _).mpr
              (hcov_left fx (by rw [hf]) p hpS hle))),
              lt_of_not_ge fun hle => hpNot (Or.inr ((T.mem_visSet_iff _ _).mpr
                (hcov_right gx (by rw [hg]) p hpS hle)))⟩
          have hS'_all_strict : ∀ p ∈ S', ∀ j < m + 1,
              match (T.greedyStageAux j h).1, (T.greedyStageAux j h).2.1 with
              | ((fx' : ℝ) : WithTop ℝ), ((gx' : ℝ) : WithBot ℝ) => fx' < p.1 ∧ p.1 < gx'
              | _, _ => False := by
            intro p hp j hj
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
            · exact hstrict p hp.1 j hjlt
            · change match st.1, st.2.1 with | _ , _ => _
              rw [hf, hg]; exact hS'_strict p hp
          have hopen_in_S' : ∀ (e : Fin T.numEdges) (pR pL : ℝ × ℝ),
              T.uncoveredSubSeg e fx gx h = some (pR, pL) →
              fx < (T.leftVert e).1 ∧ (T.rightVert e).1 < gx ∧
              pR ∈ T.edgeSeg e ∧ pL ∈ T.edgeSeg e ∧ pR.1 < pL.1 ∧
              ∀ p ∈ T.edgeSeg e, pR.1 < p.1 → p.1 < pL.1 → p ∈ S' := by
            intro e pR pL hunc
            unfold uncoveredSubSeg at hunc
            by_cases hout : (T.leftVert e).1 ≤ fx ∨ gx ≤ (T.rightVert e).1
            · simp only [hout, ↓reduceIte] at hunc; cases hunc
            · simp only [hout, ↓reduceIte] at hunc
              push Not at hout
              by_cases hlt_cut : (T.rightVisCut e gx h).1 < (T.leftVisCut e fx h).1
              · simp only [hlt_cut, ↓reduceIte] at hunc
                injection hunc with hpair
                have hpR_eq : pR = T.rightVisCut e gx h := (congrArg Prod.fst hpair).symm
                have hpL_eq : pL = T.leftVisCut e fx h := (congrArg Prod.snd hpair).symm
                have ⟨hLm, _, _, hLnot⟩ := T.leftVisCut_spec hh hout.1
                have ⟨hRm, _, _, hRnot⟩ := T.rightVisCut_spec hh hout.2
                rw [← hpL_eq] at hLm hLnot hlt_cut
                rw [← hpR_eq] at hRm hRnot hlt_cut
                refine ⟨hout.1, hout.2, hRm, hLm, hlt_cut, fun p hpe hp1 hp2 => ?_⟩
                have hpR' := (T.mem_edgeSeg_iff e pR).mp hRm
                have hpL' := (T.mem_edgeSeg_iff e pL).mp hLm
                have hnvL : ¬ T.Visible (fx, h) p := hLnot p hpe (hpR'.1.trans_lt hp1) hp2
                have hnvR : ¬ T.Visible (gx, h) p := hRnot p hpe hp1 (hp2.trans_le hpL'.2.1)
                have hpin : p ∈ st.2.2 := by
                  have hnot_prev : ∀ j ≤ m, p ∈ (T.greedyStageAux j h).2.2 := by
                    intro j hj
                    induction j with
                    | zero => exact T.edgeSeg_subset_graph e hpe
                    | succ j' ihj =>
                      have hp_j' := ihj (by omega)
                      set stj := T.greedyStageAux j' h
                      have hmon_j : match stj.1, stj.2.1 with
                          | ((fxj : ℝ) : WithTop ℝ), ((gxj : ℝ) : WithBot ℝ) =>
                            fxj ≤ fx ∧ gx ≤ gxj
                          | _, _ => False := by
                        obtain ⟨pw, hpw, _⟩ := hf_sharp (fx + 1)
                          (by rw [hf]; exact WithTop.coe_lt_coe.mpr (by linarith))
                        have hpw_strict := hstrict pw hpw j' (by omega)
                        cases hfj : stj.1 with
                        | top => rw [hfj] at hpw_strict; exact hpw_strict
                        | coe fxj =>
                          cases hgj : stj.2.1 with
                          | bot => rw [hfj, hgj] at hpw_strict; exact hpw_strict
                          | coe gxj =>
                            dsimp only
                            constructor
                            · by_contra hgt_fx
                              obtain ⟨q, hq, hqf⟩ := hf_sharp fxj
                                (by rw [hf]; exact WithTop.coe_lt_coe.mpr (not_le.mp hgt_fx))
                              have hq_str := hstrict q hq j' (by omega)
                              rw [hfj, hgj] at hq_str
                              exact hqf.not_ge
                                ((WithTop.coe_le_coe.mpr hq_str.1.le).trans (T.le_fPoint hh))
                            · by_contra hlt_gx
                              obtain ⟨q, hq, hqg⟩ := hg_sharp gxj
                                (by rw [hg]; exact WithBot.coe_lt_coe.mpr (not_le.mp hlt_gx))
                              have hq_str := hstrict q hq j' (by omega)
                              rw [hfj, hgj] at hq_str
                              exact hqg.not_ge
                                ((T.gPoint_le hh).trans (WithBot.coe_le_coe.mpr hq_str.2.le))
                      cases hfj : stj.1 with
                      | top => rw [hfj] at hmon_j; exact hmon_j.elim
                      | coe fxj =>
                        cases hgj : stj.2.1 with
                        | bot => rw [hfj, hgj] at hmon_j; exact hmon_j.elim
                        | coe gxj =>
                          rw [hfj, hgj] at hmon_j
                          dsimp only at hmon_j
                          have hlt_j : fxj < gxj := by linarith
                          rw [T.greedyStageAux_succ j' h]
                          dsimp only
                          rw [hfj, hgj]
                          simp only [hlt_j, ↓reduceIte]
                          refine ⟨hp_j', ?_⟩
                          rintro (hv1 | hv2)
                          · rw [T.mem_visSet_iff] at hv1
                            have hp_x : fx < p.1 := hout.1.trans (hpR'.1.trans_lt hp1)
                            exact hnvL (T.visible_of_le_le_x hh hmon_j.1 hp_x.le hv1)
                          · rw [T.mem_visSet_iff] at hv2
                            have hp_x : p.1 < gx := (hp2.trans_le hpL'.2.1).trans hout.2
                            exact hnvR (T.visible_of_x_le_le hh hp_x.le hmon_j.2 hv2)
                  exact hnot_prev m le_rfl
                exact ⟨hpin, fun hor => hor.elim
                  (fun h1 => hnvL ((T.mem_visSet_iff _ _).mp h1))
                  (fun h2 => hnvR ((T.mem_visSet_iff _ _).mp h2))⟩
              · simp only [hlt_cut, ↓reduceIte] at hunc; cases hunc
          refine ⟨hS'_sub, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_, ?_, hS'_all_strict⟩
          · have ⟨hfx_p, hp_gx⟩ := hS'_strict p hp
            have hpU := T.graph_eq_iUnion_edgeSeg ▸ hS'_sub hp
            obtain ⟨e, hpe⟩ := Set.mem_iUnion.mp hpU
            have hp' := (T.mem_edgeSeg_iff e p).mp hpe
            have hfx_e : fx < (T.leftVert e).1 := by
              by_contra hle
              have hfv := T.fullyVisible_edge_of_x_mem hh (not_lt.mp hle)
                (hfx_p.le.trans hp'.2.1)
              exact hp.2 (Or.inl ((T.mem_visSet_iff _ _).mpr
                ((T.fullyVisible_iff _ _).mp hfv p hpe)))
            have hgx_e : (T.rightVert e).1 < gx := by
              by_contra hle
              have hfv := T.fullyVisible_edge_of_x_mem hh (hp'.1.trans hp_gx.le) (not_lt.mp hle)
              exact hp.2 (Or.inr ((T.mem_visSet_iff _ _).mpr
                ((T.fullyVisible_iff _ _).mp hfv p hpe)))
            have hnot_cov : ¬ T.CoversSet {(fx, h), (gx, h)} (T.edgeSeg e) := fun hcov => by
              obtain ⟨u, hu, hvis⟩ := (T.coversSet_iff _ _).mp hcov p hpe
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact hp.2 (Or.inl ((T.mem_visSet_iff _ _).mpr hvis))
              · exact hp.2 (Or.inr ((T.mem_visSet_iff _ _).mpr hvis))
            have hlt_cut : (T.rightVisCut e gx h).1 < (T.leftVisCut e fx h).1 :=
              lt_of_not_ge (mt (T.covers_edge_two_iff_cuts hh hfx_e hgx_e).mpr hnot_cov)
            have hunc : T.uncoveredSubSeg e fx gx h =
                some (T.rightVisCut e gx h, T.leftVisCut e fx h) := by
              unfold uncoveredSubSeg
              simp only [show ¬ ((T.leftVert e).1 ≤ fx ∨ gx ≤ (T.rightVert e).1) by
                push Not; exact ⟨hfx_e, hgx_e⟩, hlt_cut, ↓reduceIte]
            have ⟨hLm, hLgt, _, _⟩ := T.leftVisCut_spec hh hfx_e
            have ⟨hRm, hRlt, _, _⟩ := T.rightVisCut_spec hh hgx_e
            have hp_geR : (T.rightVisCut e gx h).1 ≤ p.1 :=
              le_of_not_gt fun hlt => hp.2 (Or.inr ((T.mem_visSet_iff _ _).mpr (hRlt p hpe hlt)))
            have hp_leL : p.1 ≤ (T.leftVisCut e fx h).1 :=
              le_of_not_gt fun hgt => hp.2 (Or.inl ((T.mem_visSet_iff _ _).mpr (hLgt p hpe hgt)))
            constructor
            · refine (Finset.inf_le (Finset.mem_univ e)).trans ?_
              rw [hunc]
              exact T.fSubEdge_le_fPoint hh hRm hLm hpe hp_geR hp_leL
            · refine (T.gPoint_le_gSubEdge hh hRm hLm hpe hp_geR hp_leL).trans ?_
              have hle := Finset.le_sup (f := fun e' : Fin T.numEdges =>
                match T.uncoveredSubSeg e' fx gx h with
                | none => ⊥ | some (pR, pL) => T.gSubEdge pR pL h) (Finset.mem_univ e)
              rwa [hunc] at hle
          · have hnot : ¬ (x : WithTop ℝ) ≤ Finset.univ.inf fun e : Fin T.numEdges =>
                match T.uncoveredSubSeg e fx gx h with
                | none => ⊤ | some (pR, pL) => T.fSubEdge pR pL h := hx.not_ge
            rw [Finset.le_inf_iff] at hnot; push Not at hnot
            obtain ⟨e, _, he⟩ := hnot
            cases hunc : T.uncoveredSubSeg e fx gx h with
            | none => rw [hunc] at he; exact (not_top_lt he).elim
            | some pr =>
              rw [hunc] at he
              obtain ⟨_, _, hRm, hLm, hlt, hin⟩ := hopen_in_S' e pr.1 pr.2 hunc
              obtain ⟨p, hpe, hp1, hp2, hfp⟩ := T.exists_fPoint_lt_of_fSubEdge_lt hRm hLm hlt he
              exact ⟨p, hin p hpe hp1 hp2, hfp⟩
          · have hnot : ¬ Finset.univ.sup (fun e : Fin T.numEdges =>
                match T.uncoveredSubSeg e fx gx h with
                | none => ⊥ | some (pR, pL) => T.gSubEdge pR pL h) ≤ (x : WithBot ℝ) := hx.not_ge
            rw [Finset.sup_le_iff] at hnot; push Not at hnot
            obtain ⟨e, _, he⟩ := hnot
            cases hunc : T.uncoveredSubSeg e fx gx h with
            | none => rw [hunc] at he; exact (not_lt_bot he).elim
            | some pr =>
              rw [hunc] at he
              obtain ⟨_, _, hRm, hLm, hlt, hin⟩ := hopen_in_S' e pr.1 pr.2 hunc
              obtain ⟨p, hpe, hp1, hp2, hgp⟩ := T.exists_gPoint_gt_of_lt_gSubEdge hRm hLm hlt he
              exact ⟨p, hin p hpe hp1 hp2, hgp⟩
          · refine ⟨insert (fx, h) (insert (gx, h) G),
              (Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
                  (by change G.card + 1 ≤ 2 * m + 1; omega))),
              ?_, ?_⟩
            · intro u hu
              simp only [Finset.mem_insert] at hu
              rcases hu with rfl | rfl | huG
              · exact (mem_altitudeLine_iff _ _).mpr rfl
              · exact (mem_altitudeLine_iff _ _).mpr rfl
              · exact hGalt u huG
            · rw [T.coversSet_iff]
              intro p ⟨hpg, hpNot⟩
              by_cases hps : p ∈ st.2.2
              · have hvis : p ∈ T.visSet (fx, h) ∪ T.visSet (gx, h) := by
                  by_contra hn; exact hpNot ⟨hps, hn⟩
                rcases hvis with hv1 | hv2
                · exact ⟨(fx, h), Finset.mem_insert_self _ _, (T.mem_visSet_iff _ _).mp hv1⟩
                · exact ⟨(gx, h), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                    (T.mem_visSet_iff _ _).mp hv2⟩
              · obtain ⟨u, hu, hvis⟩ := (T.coversSet_iff _ _).mp hGcov p ⟨hpg, hps⟩
                exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hvis⟩
        · simp only [hfg_lt, ↓reduceIte]
          have hgx_le_fx : gx ≤ fx := not_lt.mp hfg_lt
          refine ⟨Set.empty_subset _, fun _ h => h.elim, fun _ h => (not_top_lt h).elim,
            fun _ h => (not_lt_bot h).elim, ?_, fun _ h => h.elim⟩
          refine ⟨insert (fx, h) G, (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl | huG
            · exact (mem_altitudeLine_iff _ _).mpr rfl
            · exact hGalt u huG
          · rw [Set.sdiff_empty, T.coversSet_iff]
            intro p hp
            by_cases hps : p ∈ st.2.2
            · refine ⟨(fx, h), Finset.mem_insert_self _ _, ?_⟩
              rcases le_total p.1 fx with hle | hge
              · exact hcov_left fx (by rw [hf]) p hps hle
              · exact hcov_right fx (by rw [hg]; exact WithBot.coe_le_coe.mpr hgx_le_fx) p hps hge
            · obtain ⟨u, hu, hvis⟩ := (T.coversSet_iff _ _).mp hGcov p ⟨hp, hps⟩
              exact ⟨u, Finset.mem_insert_of_mem hu, hvis⟩

/-- **Lemma 13** (`lem:ATC_even.guard_location_greedy_recursive`, `main.tex:770-774`):
For any $i \ge 1$ and $h \ge y(T)$,
- for any $x \le f_x \le f_i(h)$,
  `T.unseen i h \ T.visSet (fx, h) ⊆ T.unseen i h \ T.visSet (x, h)`;
- symmetrically, for any $g_i(h) \le g_x \le x'$,
  `T.unseen i h \ T.visSet (gx, h) ⊆ T.unseen i h \ T.visSet (x', h)`. -/
theorem guard_location_greedy_recursive {i : ℕ} {h : ℝ} (hh : T.maxY ≤ h) :
    (∀ (fx x : ℝ), (fx : WithTop ℝ) ≤ T.fFuncI i h → x ≤ fx →
      T.unseen i h \ T.visSet (fx, h) ⊆ T.unseen i h \ T.visSet (x, h)) ∧
    (∀ (gx x' : ℝ), T.gFuncI i h ≤ (gx : WithBot ℝ) → gx ≤ x' →
      T.unseen i h \ T.visSet (gx, h) ⊆ T.unseen i h \ T.visSet (x', h)) := by
  have ⟨hsub, hfg, _, _, _, _⟩ := T.greedyStageAux_invariant hh (i - 1)
  constructor
  · intro fx x hfx hxfx p ⟨hpS, hpNot⟩
    refine ⟨hpS, fun hvx => hpNot ?_⟩
    rw [T.mem_visSet_iff] at hvx ⊢
    rcases le_total p.1 fx with hle | hge
    · exact (T.visible_right_iff_le_fPoint hh (hsub hpS) hle).mpr (hfx.trans (hfg p hpS).1)
    · exact T.visible_of_le_le_x hh hxfx hge hvx
  · intro gx x' hgx hgxx p ⟨hpS, hpNot⟩
    refine ⟨hpS, fun hvx => hpNot ?_⟩
    rw [T.mem_visSet_iff] at hvx ⊢
    rcases le_total gx p.1 with hge | hle
    · exact (T.visible_left_iff_gPoint_le hh (hsub hpS) hge).mpr ((hfg p hpS).2.trans hgx)
    · exact T.visible_of_x_le_le hh hle hgxx hvx

/-- Exact greedy dominance induction: if `k` sorted guards `u : Fin k → ℝ` cover `T` at
`h ≥ T.maxY`, then for every `m ≤ k / 2`, `T.unseen (m + 1) h` is contained in the portion of `T`
uncovered by the `m` leftmost and `m` rightmost guards of `u`. -/
theorem unseen_subset_of_cover {k : ℕ} {h : ℝ} (hh : T.maxY ≤ h)
    {u : Fin k → ℝ} (hmono : Monotone u)
    (hcov : T.Covers (Finset.univ.image (fun j : Fin k => (u j, h))))
    (m : ℕ) (hm : 2 * m ≤ k) :
    T.unseen (m + 1) h ⊆ T.graph \ ⋃ j : Fin k,
      if j.val < m ∨ k - m ≤ j.val then T.visSet (u j, h) else ∅ := by
  induction m with
  | zero =>
    intro p hp
    rw [T.unseen_one] at hp
    refine ⟨hp, ?_⟩
    simp only [Nat.not_lt_zero, Nat.sub_zero, false_or, Set.mem_iUnion, not_exists]
    intro j
    simp only [show ¬ k ≤ j.val by have := j.isLt; omega, ↓reduceIte]
    exact Set.notMem_empty p
  | succ m ihm =>
    have hm_lt : 2 * m < k := by omega
    have hprev := ihm (by omega)
    set st := T.greedyStageAux m h
    have ⟨hsub_m, hfg_m, hf_sh, hg_sh, _, _⟩ := T.greedyStageAux_invariant hh m
    have huL_le : ((u ⟨m, by omega⟩ : ℝ) : WithTop ℝ) ≤ st.1 := by
      by_contra hlt
      obtain ⟨p, hp, hfp⟩ := hf_sh (u ⟨m, by omega⟩) (not_le.mp hlt)
      have hp_unc := hprev hp
      obtain ⟨w, hw, hvis⟩ := (T.covers_iff _).mp hcov p (hsub_m hp)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      have hj_mid : m ≤ j.val ∧ j.val < k - m := by
        by_contra hnot
        have hor : j.val < m ∨ k - m ≤ j.val := by omega
        apply hp_unc.2
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        simp only [hor, ↓reduceIte]
        exact (T.mem_visSet_iff _ _).mpr hvis
      have hf_j := ((T.visible_iff_mem_gPoint_fPoint hh (hsub_m hp)).mp hvis).2
      exact hfp.not_ge ((WithTop.coe_le_coe.mpr (hmono (Fin.mk_le_mk.mpr hj_mid.1))).trans hf_j)
    have hguR_le : st.2.1 ≤ ((u ⟨k - m - 1, by omega⟩ : ℝ) : WithBot ℝ) := by
      by_contra hlt
      obtain ⟨p, hp, hgp⟩ := hg_sh (u ⟨k - m - 1, by omega⟩) (not_le.mp hlt)
      have hp_unc := hprev hp
      obtain ⟨w, hw, hvis⟩ := (T.covers_iff _).mp hcov p (hsub_m hp)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      have hj_mid : m ≤ j.val ∧ j.val < k - m := by
        by_contra hnot
        have hor : j.val < m ∨ k - m ≤ j.val := by omega
        apply hp_unc.2
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        simp only [hor, ↓reduceIte]
        exact (T.mem_visSet_iff _ _).mpr hvis
      have hg_j := ((T.visible_iff_mem_gPoint_fPoint hh (hsub_m hp)).mp hvis).1
      exact hgp.not_ge (hg_j.trans (WithBot.coe_le_coe.mpr
        (hmono (Fin.mk_le_mk.mpr (by omega : j.val ≤ k - m - 1)))))
    intro p hp
    change p ∈ (T.greedyStageAux (m + 1) h).2.2 at hp
    rw [T.greedyStageAux_succ m h] at hp
    dsimp only at hp
    cases hf : st.1 with
    | top =>
      rw [hf] at hp; exact hp.elim
    | coe fx =>
      cases hg : st.2.1 with
      | bot =>
        rw [hf, hg] at hp; exact hp.elim
      | coe gx =>
        rw [hf, hg] at hp
        by_cases hlt : fx < gx
        · simp only [hlt, ↓reduceIte] at hp
          have hp_prev := hprev hp.1
          refine ⟨hp_prev.1, ?_⟩
          rw [Set.mem_iUnion]; push Not
          intro j
          by_cases hj : j.val < m + 1 ∨ k - (m + 1) ≤ j.val
          · simp only [hj, ↓reduceIte]
            by_cases hj_old : j.val < m ∨ k - m ≤ j.val
            · intro hv
              apply hp_prev.2
              refine Set.mem_iUnion.mpr ⟨j, ?_⟩
              simp only [hj_old, ↓reduceIte]
              exact hv
            · rcases (show j.val = m ∨ j.val = k - m - 1 by omega) with hjL | hjR
              · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hjL
                rw [hj_eq]
                have hle : u ⟨m, by omega⟩ ≤ fx := WithTop.coe_le_coe.mp (hf ▸ huL_le)
                have hgr := (T.guard_location_greedy_recursive (i := m + 1) hh).1 fx
                  (u ⟨m, by omega⟩) (by change (fx : WithTop ℝ) ≤ st.1; rw [hf]) hle
                exact (hgr ⟨hp.1, fun hv => hp.2 (Or.inl hv)⟩).2
              · have hj_eq : j = ⟨k - m - 1, by omega⟩ := Fin.ext hjR
                rw [hj_eq]
                have hle : gx ≤ u ⟨k - m - 1, by omega⟩ := WithBot.coe_le_coe.mp (hg ▸ hguR_le)
                have hgr := (T.guard_location_greedy_recursive (i := m + 1) hh).2 gx
                  (u ⟨k - m - 1, by omega⟩) (by change st.2.1 ≤ (gx : WithBot ℝ); rw [hg]) hle
                exact (hgr ⟨hp.1, fun hv => hp.2 (Or.inr hv)⟩).2
          · simp only [hj, ↓reduceIte]; exact Set.notMem_empty p
        · simp only [hlt, ↓reduceIte] at hp; exact hp.elim

/-- Helper: sort a nonempty finite set of guards on `L(h)` into a monotone function `Fin k → ℝ`. -/
private lemma exists_monotone_of_atcFeasible {k : ℕ} {h : ℝ} (_hk : 1 ≤ k)
    (hfeas : T.ATCFeasible k h) :
    ∃ u : Fin k → ℝ, Monotone u ∧
      T.Covers (Finset.univ.image (fun j : Fin k => (u j, h))) := by
  obtain ⟨_, G, hGcard, hGalt, hGcov⟩ := (T.atcFeasible_iff k h).mp hfeas
  have hGne : G.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := (T.covers_iff _).mp (hemp ▸ hGcov) (T.verts ⟨0, by have := T.hn; omega⟩)
      (T.vert_mem_graph _)
    obtain ⟨_, hu, _⟩ := h0; exact Finset.notMem_empty _ hu
  let xs : List ℝ := (G.image Prod.fst).sort (· ≤ ·)
  have hxs_ne : xs ≠ [] := by
    intro h0
    have hcard : (G.image Prod.fst).card = 0 := by
      rw [← Finset.length_sort (· ≤ ·)]; exact congrArg List.length h0
    exact (Finset.Nonempty.image hGne Prod.fst).ne_empty (Finset.card_eq_zero.mp hcard)
  have hxs_len : xs.length ≤ k := by
    rw [Finset.length_sort]; exact Finset.card_image_le.trans hGcard
  have hxs_pw : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
  have hxs_pos : 0 < xs.length := List.length_pos_of_ne_nil hxs_ne
  let u : Fin k → ℝ := fun j =>
    if hj : j.val < xs.length then xs[j.val]'hj else xs[xs.length - 1]'(by omega)
  refine ⟨u, ?_, ?_⟩
  · intro j₁ j₂ hj
    dsimp only [u]
    split_ifs with h1 h2 h2
    · rcases hj.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hxs_pw j₁.val j₂.val h1 h2 hlt
    · rcases (show j₁.val ≤ xs.length - 1 by omega).eq_or_lt with heq | hlt
      · exact le_of_eq (by simp only [heq])
      · exact List.pairwise_iff_getElem.mp hxs_pw j₁.val (xs.length - 1) h1 (by omega) hlt
    · omega
    · exact le_rfl
  · rw [T.covers_iff]
    intro p hp
    obtain ⟨w, hw, hvis⟩ := (T.covers_iff _).mp hGcov p hp
    have hw1 : w.1 ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ hw)
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hw1
    refine ⟨(u ⟨idx, lt_of_lt_of_le hidx hxs_len⟩, h),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hu_eq : u ⟨idx, lt_of_lt_of_le hidx hxs_len⟩ = w.1 := by
      dsimp only [u]; simp only [hidx, ↓reduceDIte]; exact hval
    have hw2 : w.2 = h := (mem_altitudeLine_iff h w).mp (hGalt w hw)
    have hw_eq : (w.1, h) = w := Prod.ext rfl hw2.symm
    rw [hu_eq, hw_eq]
    exact hvis

/-- Exact feasibility characterization for even `k = 2 * m` (`m ≥ 1`):
`T.ATCFeasible (2 * m) h ↔ T.unseen (m + 1) h = ∅`. -/
theorem atcFeasible_even_iff_unseen_empty {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : T.maxY ≤ h) :
    T.ATCFeasible (2 * m) h ↔ T.unseen (m + 1) h = ∅ := by
  constructor
  · intro hfeas
    obtain ⟨u, hmono, hcov⟩ := T.exists_monotone_of_atcFeasible (by omega : 1 ≤ 2 * m) hfeas
    have hsub := T.unseen_subset_of_cover hh hmono hcov m le_rfl
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    have ⟨hpg, hpnot⟩ := hsub hp
    obtain ⟨w, hw, hvis⟩ := (T.covers_iff _).mp hcov p hpg
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    have hor : j.val < m ∨ 2 * m - m ≤ j.val := by omega
    apply hpnot
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simp only [hor, ↓reduceIte]
    exact (T.mem_visSet_iff _ _).mpr hvis
  · intro hemp
    have ⟨_, _, _, _, ⟨G, hGcard, hGalt, hGcov⟩, _⟩ := T.greedyStageAux_invariant hh m
    have hemp' : (T.greedyStageAux m h).2.2 = ∅ := hemp
    rw [hemp', Set.sdiff_empty] at hGcov
    rw [T.atcFeasible_iff]
    exact ⟨hh, G, hGcard, hGalt, (T.covers_iff G).mpr ((T.coversSet_iff _ _).mp hGcov)⟩

/-- Exact feasibility characterization for odd `k = 2 * m + 1` (`m ≥ 1`):
`T.ATCFeasible (2 * m + 1) h` holds iff either `T.unseen (m + 1) h = ∅` or there exists a middle
guard coordinate `x : ℝ` with `T.gFuncI (m + 1) h ≤ x ≤ T.fFuncI (m + 1) h`. -/
theorem atcFeasible_odd_iff_gFuncI_le_fFuncI {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : T.maxY ≤ h) :
    T.ATCFeasible (2 * m + 1) h ↔
      T.unseen (m + 1) h = ∅ ∨
      ∃ x : ℝ, T.gFuncI (m + 1) h ≤ (x : WithBot ℝ) ∧ (x : WithTop ℝ) ≤ T.fFuncI (m + 1) h := by
  have ⟨_, hfg, hf_sh, hg_sh, ⟨G, hGcard, hGalt, hGcov⟩, _⟩ := T.greedyStageAux_invariant hh m
  constructor
  · intro hfeas
    obtain ⟨u, hmono, hcov⟩ := T.exists_monotone_of_atcFeasible (by omega : 1 ≤ 2 * m + 1) hfeas
    have hunc := T.unseen_subset_of_cover hh hmono hcov m (by omega)
    right
    refine ⟨u ⟨m, by omega⟩, ?_, ?_⟩
    · by_contra hlt
      obtain ⟨p, hp, hgp⟩ := hg_sh (u ⟨m, by omega⟩) (not_le.mp hlt)
      have ⟨hpg, hpnot⟩ := hunc hp
      obtain ⟨w, hw, hvis⟩ := (T.covers_iff _).mp hcov p hpg
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      have hj : j = ⟨m, by omega⟩ := by
        by_contra hne
        have hor : j.val < m ∨ 2 * m + 1 - m ≤ j.val := by
          have : j.val ≠ m := fun he => hne (Fin.ext he); omega
        apply hpnot
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        simp only [hor, ↓reduceIte]
        exact (T.mem_visSet_iff _ _).mpr hvis
      rw [hj] at hvis
      exact hgp.not_ge ((T.visible_iff_mem_gPoint_fPoint hh hpg).mp hvis).1
    · by_contra hlt
      obtain ⟨p, hp, hfp⟩ := hf_sh (u ⟨m, by omega⟩) (not_le.mp hlt)
      have ⟨hpg, hpnot⟩ := hunc hp
      obtain ⟨w, hw, hvis⟩ := (T.covers_iff _).mp hcov p hpg
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      have hj : j = ⟨m, by omega⟩ := by
        by_contra hne
        have hor : j.val < m ∨ 2 * m + 1 - m ≤ j.val := by
          have : j.val ≠ m := fun he => hne (Fin.ext he); omega
        apply hpnot
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        simp only [hor, ↓reduceIte]
        exact (T.mem_visSet_iff _ _).mpr hvis
      rw [hj] at hvis
      exact hfp.not_ge ((T.visible_iff_mem_gPoint_fPoint hh hpg).mp hvis).2
  · rintro (hemp | ⟨x, hgx, hxf⟩)
    · exact T.atcFeasible_mono_k ((T.atcFeasible_even_iff_unseen_empty hm hh).mpr hemp) (by omega)
    · rw [T.atcFeasible_iff]
      refine ⟨hh, insert (x, h) G, (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huG
        · exact (mem_altitudeLine_iff _ _).mpr rfl
        · exact hGalt u huG
      · rw [T.covers_iff]
        intro p hp
        by_cases hps : p ∈ T.unseen (m + 1) h
        · refine ⟨(x, h), Finset.mem_insert_self _ _, ?_⟩
          exact (T.visible_iff_mem_gPoint_fPoint hh hp).mpr
            ⟨(hfg p hps).2.trans hgx, hxf.trans (hfg p hps).1⟩
        · obtain ⟨u, hu, hvis⟩ := (T.coversSet_iff _ _).mp hGcov p ⟨hp, hps⟩
          exact ⟨u, Finset.mem_insert_of_mem hu, hvis⟩

/-! ### Visibility sets $U_i(h), V_i(h), \overline{V}_i(h)$ and uncovered edge part $e(i, h)$ -/

/-- Set $U_i(h)$ (`main.tex:793-795`): edges `e` of `T` completely covered by the first `i` left
and right greedy guards (equivalently `Disjoint (T.edgeSeg e) (T.unseen (i + 1) h)`). -/
noncomputable def fullVisSet (i : ℕ) (h : ℝ) : Set (Fin T.numEdges) :=
  {e | Disjoint (T.edgeSeg e) (T.unseen (i + 1) h)}

/-- Set $V_i(h)$ (`main.tex:796-799`): pairs `(e, T.peak e (fx, h))` for edges `e ∉ U_i(h)` where
`(fx : WithTop ℝ) = T.fFuncI i h`. -/
noncomputable def partialLeftSet (i : ℕ) (h : ℝ) : Set (Fin T.numEdges × Set (Fin T.n)) :=
  {ep | ep.1 ∉ T.fullVisSet i h ∧
    ∃ fx : ℝ, T.fFuncI i h = (fx : WithTop ℝ) ∧ ep.2 = T.peak ep.1 (fx, h)}

/-- Set $\overline{V}_i(h)$ (`main.tex:800-803`): pairs `(e, T.peak e (gx, h))` for edges
`e ∉ U_i(h)` where `(gx : WithBot ℝ) = T.gFuncI i h`. -/
noncomputable def partialRightSet (i : ℕ) (h : ℝ) : Set (Fin T.numEdges × Set (Fin T.n)) :=
  {ep | ep.1 ∉ T.fullVisSet i h ∧
    ∃ gx : ℝ, T.gFuncI i h = (gx : WithBot ℝ) ∧ ep.2 = T.peak ep.1 (gx, h)}

/-- Uncovered portion $e(i, h)$ of edge `e` before step `i` (`main.tex:810-811`):
`T.edgeSeg e ∩ T.unseen i h`. -/
noncomputable def uncoveredEdgePart (e : Fin T.numEdges) (i : ℕ) (h : ℝ) : Set (ℝ × ℝ) :=
  T.edgeSeg e ∩ T.unseen i h

/-- Exact recursive equations for `fFuncI (i + 1) h`, `gFuncI (i + 1) h`, and `unseen (i + 1) h`
when `i ≥ 1`, `T.fFuncI i h = fx`, `T.gFuncI i h = gx`, and `fx < gx`. -/
theorem greedyStage_succ_eq {i : ℕ} (hi : 1 ≤ i) {h fx gx : ℝ}
    (hf : T.fFuncI i h = (fx : WithTop ℝ)) (hg : T.gFuncI i h = (gx : WithBot ℝ))
    (hlt : fx < gx) :
    T.fFuncI (i + 1) h = (Finset.univ.inf fun e : Fin T.numEdges =>
      match T.uncoveredSubSeg e fx gx h with
      | none => ⊤ | some (pR, pL) => T.fSubEdge pR pL h) ∧
    T.gFuncI (i + 1) h = (Finset.univ.sup fun e : Fin T.numEdges =>
      match T.uncoveredSubSeg e fx gx h with
      | none => ⊥ | some (pR, pL) => T.gSubEdge pR pL h) ∧
    T.unseen (i + 1) h = T.unseen i h \ (T.visSet (fx, h) ∪ T.visSet (gx, h)) := by
  have heq : i + 1 - 1 = (i - 1) + 1 := by omega
  unfold fFuncI gFuncI unseen
  rw [heq, T.greedyStageAux_succ (i - 1) h]
  dsimp only
  change (T.greedyStageAux (i - 1) h).1 = (fx : WithTop ℝ) at hf
  change (T.greedyStageAux (i - 1) h).2.1 = (gx : WithBot ℝ) at hg
  rw [hf, hg]
  simp only [hlt, ↓reduceIte, and_self]

/-- Exact characterization of `e ∈ T.fullVisSet i h` when `i ≥ 1`, `h ≥ T.maxY`,
`T.fFuncI i h = fx < gx = T.gFuncI i h`: edge `e` is completely covered after stage `i` iff
`T.uncoveredSubSeg e fx gx h = none`. -/
theorem mem_fullVisSet_iff_uncoveredSubSeg_none {i : ℕ} (hi : 1 ≤ i) {h fx gx : ℝ}
    (hh : T.maxY ≤ h) (hf : T.fFuncI i h = (fx : WithTop ℝ))
    (hg : T.gFuncI i h = (gx : WithBot ℝ)) (hlt : fx < gx) (e : Fin T.numEdges) :
    e ∈ T.fullVisSet i h ↔ T.uncoveredSubSeg e fx gx h = none := by
  have hS := (T.greedyStage_succ_eq hi hf hg hlt).2.2
  have ⟨hsub, hfg, hf_sh, hg_sh, _, hstrict⟩ := T.greedyStageAux_invariant hh (i - 1)
  have hf' : (T.greedyStageAux (i - 1) h).1 = (fx : WithTop ℝ) := hf
  have hg' : (T.greedyStageAux (i - 1) h).2.1 = (gx : WithBot ℝ) := hg
  change Disjoint (T.edgeSeg e) (T.unseen (i + 1) h) ↔ _
  rw [hS, Set.disjoint_left]
  constructor
  · intro hdisj
    by_contra hne
    cases hunc : T.uncoveredSubSeg e fx gx h with
    | none => exact hne hunc
    | some pr =>
      obtain ⟨pR, pL⟩ := pr
      unfold uncoveredSubSeg at hunc
      by_cases hout : (T.leftVert e).1 ≤ fx ∨ gx ≤ (T.rightVert e).1
      · simp only [hout, ↓reduceIte] at hunc; cases hunc
      · simp only [hout, ↓reduceIte] at hunc
        push Not at hout
        by_cases hlt_cut : (T.rightVisCut e gx h).1 < (T.leftVisCut e fx h).1
        · simp only [hlt_cut, ↓reduceIte] at hunc
          injection hunc with hpair
          have hpR_eq : pR = T.rightVisCut e gx h := (congrArg Prod.fst hpair).symm
          have hpL_eq : pL = T.leftVisCut e fx h := (congrArg Prod.snd hpair).symm
          have ⟨hLm, _, _, hLnot⟩ := T.leftVisCut_spec hh hout.1
          have ⟨hRm, _, _, hRnot⟩ := T.rightVisCut_spec hh hout.2
          have hL' := (T.mem_edgeSeg_iff e _).mp hLm
          have hR' := (T.mem_edgeSeg_iff e _).mp hRm
          set xm := ((T.rightVisCut e gx h).1 + (T.leftVisCut e fx h).1) / 2
          set pm : ℝ × ℝ := (xm, T.edgeLine e xm)
          have hpm_e : pm ∈ T.edgeSeg e :=
            (T.mem_edgeSeg_iff e pm).mpr ⟨by dsimp [pm, xm]; linarith,
              by dsimp [pm, xm]; linarith, rfl⟩
          have hnvL : ¬ T.Visible (fx, h) pm :=
            hLnot pm hpm_e (by dsimp [pm, xm]; linarith) (by dsimp [pm, xm]; linarith)
          have hnvR : ¬ T.Visible (gx, h) pm :=
            hRnot pm hpm_e (by dsimp [pm, xm]; linarith) (by dsimp [pm, xm]; linarith)
          have hpm_in : pm ∈ T.unseen i h := by
            have hnot_prev : ∀ j ≤ i - 1, pm ∈ (T.greedyStageAux j h).2.2 := by
              intro j hj
              induction j with
              | zero => exact T.edgeSeg_subset_graph e hpm_e
              | succ j' ihj =>
                have hp_j' := ihj (by omega)
                set stj := T.greedyStageAux j' h
                obtain ⟨pw, hpw, _⟩ := hf_sh (fx + 1)
                  (by rw [hf']; exact WithTop.coe_lt_coe.mpr (by linarith))
                have hpw_str := hstrict pw hpw j' (by omega)
                cases hfj : stj.1 with
                | top => rw [hfj] at hpw_str; exact hpw_str.elim
                | coe fxj =>
                  cases hgj : stj.2.1 with
                  | bot => rw [hfj, hgj] at hpw_str; exact hpw_str.elim
                  | coe gxj =>
                    have hfxj_le : fxj ≤ fx := by
                      by_contra hgt_fx
                      obtain ⟨q, hq, hqf⟩ := hf_sh fxj
                        (by rw [hf']; exact WithTop.coe_lt_coe.mpr (not_le.mp hgt_fx))
                      have hq_str := hstrict q hq j' (by omega)
                      rw [hfj, hgj] at hq_str
                      exact hqf.not_ge
                        ((WithTop.coe_le_coe.mpr hq_str.1.le).trans (T.le_fPoint hh))
                    have hgx_le : gx ≤ gxj := by
                      by_contra hlt_gx
                      obtain ⟨q, hq, hqg⟩ := hg_sh gxj
                        (by rw [hg']; exact WithBot.coe_lt_coe.mpr (not_le.mp hlt_gx))
                      have hq_str := hstrict q hq j' (by omega)
                      rw [hfj, hgj] at hq_str
                      exact hqg.not_ge
                        ((T.gPoint_le hh).trans (WithBot.coe_le_coe.mpr hq_str.2.le))
                    have hlt_j : fxj < gxj := by linarith
                    rw [T.greedyStageAux_succ j' h]; dsimp only; rw [hfj, hgj]
                    simp only [hlt_j, ↓reduceIte]
                    refine ⟨hp_j', ?_⟩
                    rintro (hv1 | hv2)
                    · rw [T.mem_visSet_iff] at hv1
                      exact hnvL (T.visible_of_le_le_x hh hfxj_le (by dsimp [pm, xm]; linarith) hv1)
                    · rw [T.mem_visSet_iff] at hv2
                      exact hnvR (T.visible_of_x_le_le hh (by dsimp [pm, xm]; linarith) hgx_le hv2)
            exact hnot_prev (i - 1) le_rfl
          exact hdisj hpm_e ⟨hpm_in, fun hor => hor.elim
            (fun h1 => hnvL ((T.mem_visSet_iff _ _).mp h1))
            (fun h2 => hnvR ((T.mem_visSet_iff _ _).mp h2))⟩
        · simp only [hlt_cut, ↓reduceIte] at hunc; cases hunc
  · intro hnone p hpe ⟨hpU, hpNot⟩
    have hp' := (T.mem_edgeSeg_iff e p).mp hpe
    unfold uncoveredSubSeg at hnone
    by_cases hout : (T.leftVert e).1 ≤ fx ∨ gx ≤ (T.rightVert e).1
    · rcases hout with hL | hR
      · apply hpNot; left; rw [T.mem_visSet_iff]
        rcases le_total p.1 fx with hle | hge
        · exact (T.visible_right_iff_le_fPoint hh (hsub hpU) hle).mpr
            (hf'.symm ▸ (hfg p hpU).1)
        · exact (T.fullyVisible_iff _ _).mp
            (T.fullyVisible_edge_of_x_mem hh hL (hge.trans hp'.2.1)) p hpe
      · apply hpNot; right; rw [T.mem_visSet_iff]
        rcases le_total gx p.1 with hge | hle
        · exact (T.visible_left_iff_gPoint_le hh (hsub hpU) hge).mpr
            (hg'.symm ▸ (hfg p hpU).2)
        · exact (T.fullyVisible_iff _ _).mp
            (T.fullyVisible_edge_of_x_mem hh (hp'.1.trans hle) hR) p hpe
    · simp only [hout, ↓reduceIte] at hnone
      push Not at hout
      have hge : (T.leftVisCut e fx h).1 ≤ (T.rightVisCut e gx h).1 := by
        by_contra hlt_c
        have hlt_c' : (T.rightVisCut e gx h).1 < (T.leftVisCut e fx h).1 := not_le.mp hlt_c
        simp only [hlt_c', ↓reduceIte] at hnone; cases hnone
      have hcov := (T.covers_edge_two_iff_cuts hh hout.1 hout.2).mpr hge
      obtain ⟨u, hu, hvis⟩ := (T.coversSet_iff _ _).mp hcov p hpe
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hpNot (Or.inl ((T.mem_visSet_iff _ _).mpr hvis))
      · exact hpNot (Or.inr ((T.mem_visSet_iff _ _).mpr hvis))

/-- Unseen at stage `i + 1` is empty iff every edge belongs to `T.fullVisSet i h`. -/
theorem unseen_succ_eq_empty_iff_fullVisSet_univ (i : ℕ) (h : ℝ) (hh : T.maxY ≤ h) :
    T.unseen (i + 1) h = ∅ ↔ ∀ e : Fin T.numEdges, e ∈ T.fullVisSet i h := by
  have hsub := (T.greedyStageAux_invariant hh i).1
  constructor
  · intro hemp e
    change Disjoint (T.edgeSeg e) (T.unseen (i + 1) h)
    rw [hemp]; exact Set.disjoint_empty _
  · intro hall
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    have hpg : p ∈ T.graph := hsub hp
    have hpU := T.graph_eq_iUnion_edgeSeg ▸ hpg
    obtain ⟨e, hpe⟩ := Set.mem_iUnion.mp hpU
    exact Set.disjoint_left.mp (hall e) hpe hp

/-! ### Lemma 14: Exact $\Pi_{i, i-1}$ rational function construction (`main.tex:818-857`) -/

/-- Denominator polynomial $\alpha(h) = m_1 C(h) + (y_1 - h - m_1 x_1) D(h)$ of the shadow hit
point $p(h) = (\beta(h)/\alpha(h), \gamma(h)/\alpha(h))$ (`main.tex:845`). -/
noncomputable def shadowHitAlpha {d₁ d₂ : ℕ} (e : Fin T.numEdges) (u : RatFuncDeg d₁ d₂)
    (v₁ : Fin T.n) : ℝ[X] :=
  let m₁ := T.edgeSlope e
  let x₁ := (T.verts v₁).1
  let y₁ := (T.verts v₁).2
  C m₁ * u.num + (C (y₁ - m₁ * x₁) - X) * u.den

/-- Numerator polynomial $\beta(h) = (y_1 - b_1) C(h) + (b_1 x_1 - x_1 h) D(h)$ of the
$x$-coordinate of $p(h)$ (`main.tex:845`). -/
noncomputable def shadowHitBeta {d₁ d₂ : ℕ} (e : Fin T.numEdges) (u : RatFuncDeg d₁ d₂)
    (v₁ : Fin T.n) : ℝ[X] :=
  let m₁ := T.edgeSlope e
  let b₁ := (T.leftVert e).2 - m₁ * (T.leftVert e).1
  let x₁ := (T.verts v₁).1
  let y₁ := (T.verts v₁).2
  C (y₁ - b₁) * u.num + (C (b₁ * x₁) - C x₁ * X) * u.den

/-- Numerator polynomial $\gamma(h) = m_1 y_1 C(h) + (b_1 y_1 - b_1 h - x_1 m_1 h) D(h)$ of the
$y$-coordinate of $p(h)$ (`main.tex:845`). -/
noncomputable def shadowHitGamma {d₁ d₂ : ℕ} (e : Fin T.numEdges) (u : RatFuncDeg d₁ d₂)
    (v₁ : Fin T.n) : ℝ[X] :=
  let m₁ := T.edgeSlope e
  let b₁ := (T.leftVert e).2 - m₁ * (T.leftVert e).1
  let x₁ := (T.verts v₁).1
  let y₁ := (T.verts v₁).2
  C (m₁ * y₁) * u.num + (C (b₁ * y₁) - C (b₁ + x₁ * m₁) * X) * u.den

/-- Degree bound for `shadowHitAlpha`: $\deg(\alpha) \le i - 1$ when $u \in \Pi_{i-1, i-2}$. -/
theorem shadowHitAlpha_natDegree_le {i : ℕ} (hi : 2 ≤ i) (e : Fin T.numEdges)
    (u : RatFuncDeg (i - 1) (i - 2)) (v₁ : Fin T.n) :
    (T.shadowHitAlpha e u v₁).natDegree ≤ i - 1 := by
  unfold shadowHitAlpha
  have h1 : (C (T.edgeSlope e) * u.num).natDegree ≤ i - 1 :=
    (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact u.num_deg)
  have hlin : (C ((T.verts v₁).2 - T.edgeSlope e * (T.verts v₁).1) - X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans
      (max_le (by rw [natDegree_C]; exact Nat.zero_le _) (by rw [natDegree_X]))
  have h2 : ((C ((T.verts v₁).2 - T.edgeSlope e * (T.verts v₁).1) - X) * u.den).natDegree ≤
      i - 1 := (natDegree_mul_le).trans (by have := u.den_deg; omega)
  exact (natDegree_add_le _ _).trans (max_le h1 h2)

/-- Degree bound for `shadowHitBeta`: $\deg(\beta) \le i - 1$ when $u \in \Pi_{i-1, i-2}$. -/
theorem shadowHitBeta_natDegree_le {i : ℕ} (hi : 2 ≤ i) (e : Fin T.numEdges)
    (u : RatFuncDeg (i - 1) (i - 2)) (v₁ : Fin T.n) :
    (T.shadowHitBeta e u v₁).natDegree ≤ i - 1 := by
  unfold shadowHitBeta
  set m₁ := T.edgeSlope e
  set b₁ := (T.leftVert e).2 - m₁ * (T.leftVert e).1
  have h1 : (C ((T.verts v₁).2 - b₁) * u.num).natDegree ≤ i - 1 :=
    (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact u.num_deg)
  have hlin : (C (b₁ * (T.verts v₁).1) - C (T.verts v₁).1 * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      ((natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X])))
  have h2 : ((C (b₁ * (T.verts v₁).1) - C (T.verts v₁).1 * X) * u.den).natDegree ≤ i - 1 :=
    (natDegree_mul_le).trans (by have := u.den_deg; omega)
  exact (natDegree_add_le _ _).trans (max_le h1 h2)

/-- Degree bound for `shadowHitGamma`: $\deg(\gamma) \le i - 1$ when $u \in \Pi_{i-1, i-2}$. -/
theorem shadowHitGamma_natDegree_le {i : ℕ} (hi : 2 ≤ i) (e : Fin T.numEdges)
    (u : RatFuncDeg (i - 1) (i - 2)) (v₁ : Fin T.n) :
    (T.shadowHitGamma e u v₁).natDegree ≤ i - 1 := by
  unfold shadowHitGamma
  set m₁ := T.edgeSlope e
  set b₁ := (T.leftVert e).2 - m₁ * (T.leftVert e).1
  have h1 : (C (m₁ * (T.verts v₁).2) * u.num).natDegree ≤ i - 1 :=
    (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact u.num_deg)
  have hlin : (C (b₁ * (T.verts v₁).2) - C (b₁ + (T.verts v₁).1 * m₁) * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      ((natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X])))
  have h2 : ((C (b₁ * (T.verts v₁).2) - C (b₁ + (T.verts v₁).1 * m₁) * X) * u.den).natDegree ≤
      i - 1 := (natDegree_mul_le).trans (by have := u.den_deg; omega)
  exact (natDegree_add_le _ _).trans (max_le h1 h2)

/-- Exact $\Pi_{i, i-1}$ rational function (`main.tex:851`):
$$h \mapsto \frac{(\beta(h) - x_2 \alpha(h)) h + (x_2 \gamma(h) - y_2 \beta(h))}{\gamma(h) - y_2
\alpha(h)}$$
mapping a previous guard $u \in \Pi_{i-1, i-2}$, shadow peak $v_1$, edge $e$, and blocking vertex
$v_2 = (x_2, y_2)$ to the next guard coordinate $\mathrm{rayHitX}(p(h), v_2, h)$. -/
noncomputable def nextGuardRatFunc {i : ℕ} (hi : 2 ≤ i) (e : Fin T.numEdges)
    (u : RatFuncDeg (i - 1) (i - 2)) (v₁ v₂ : Fin T.n) : RatFuncDeg i (i - 1) :=
  let α := T.shadowHitAlpha e u v₁
  let β := T.shadowHitBeta e u v₁
  let γ := T.shadowHitGamma e u v₁
  let x₂ := (T.verts v₂).1
  let y₂ := (T.verts v₂).2
  { num := (β - C x₂ * α) * X + (C x₂ * γ - C y₂ * β)
    den := γ - C y₂ * α
    num_deg := by
      have hα : α.natDegree ≤ i - 1 := T.shadowHitAlpha_natDegree_le hi e u v₁
      have hβ : β.natDegree ≤ i - 1 := T.shadowHitBeta_natDegree_le hi e u v₁
      have hγ : γ.natDegree ≤ i - 1 := T.shadowHitGamma_natDegree_le hi e u v₁
      have hd1 : (β - C x₂ * α).natDegree ≤ i - 1 :=
        (natDegree_sub_le _ _).trans (max_le hβ
          ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact hα)))
      have ht1 : ((β - C x₂ * α) * X).natDegree ≤ i :=
        (natDegree_mul_le).trans (by rw [natDegree_X]; omega)
      have ht2 : (C x₂ * γ - C y₂ * β).natDegree ≤ i :=
        (natDegree_sub_le _ _).trans (max_le
          ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; omega))
          ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; omega)))
      exact (natDegree_add_le _ _).trans (max_le ht1 ht2)
    den_deg := by
      have hα : α.natDegree ≤ i - 1 := T.shadowHitAlpha_natDegree_le hi e u v₁
      have hγ : γ.natDegree ≤ i - 1 := T.shadowHitGamma_natDegree_le hi e u v₁
      exact (natDegree_sub_le _ _).trans (max_le hγ
        ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact hα))) }

/-- Lift a degree-`(1, 0)` affine function (such as an edge's `fEdge` or `gEdge` ray) into
`RatFuncDeg i (i - 1)` for any `i ≥ 1`. -/
noncomputable def liftAffineRat {i : ℕ} (hi : 1 ≤ i) (L : AffineLine) : RatFuncDeg i (i - 1) :=
  let r := RatFuncDeg.ofAffine L
  { num := r.num
    den := r.den
    num_deg := r.num_deg.trans hi
    den_deg := r.den_deg.trans (Nat.zero_le _) }

/-- `liftAffineRat` evaluates to `L.eval h` and has strictly positive denominator everywhere. -/
theorem liftAffineRat_spec {i : ℕ} (hi : 1 ≤ i) (L : AffineLine) (lo : ℝ) (hi' : WithTop ℝ) :
    (liftAffineRat hi L).PosOn lo hi' ∧ ∀ h : ℝ, (liftAffineRat hi L).eval h = L.eval h := by
  refine ⟨(RatFuncDeg.posOn_iff _ _ _).mpr fun h h1 h2 =>
      (RatFuncDeg.posOn_iff _ _ _).mp (RatFuncDeg.ofAffine_posOn L lo hi') h h1 h2,
    fun h => by
      rw [RatFuncDeg.eval_eq, ← RatFuncDeg.ofAffine_eval L h, RatFuncDeg.eval_eq]
      rfl⟩

/-- Exact algebraic identity of **Lemma 14** (`main.tex:841-851`):
If `u : RatFuncDeg (i - 1) (i - 2)` has positive denominator at `h`, `p ∈ T.edgeSeg e` is the
intersection of line `e` with the ray through `(u.eval h, h)` and `v₁`, with strictly negative
shadow denominator `α(h) < 0` (which holds automatically for both left and right shadow rays!),
and `v₂` satisfies `p.2 < (T.verts v₂).2`, then:
1. `(T.nextGuardRatFunc hi e u v₁ v₂).den.eval h > 0`;
2. `(T.nextGuardRatFunc hi e u v₁ v₂).eval h = rayHitX p (T.verts v₂) h`. -/
theorem nextGuardRatFunc_eval_eq_rayHitX {i : ℕ} (hi : 2 ≤ i) (e : Fin T.numEdges)
    (u : RatFuncDeg (i - 1) (i - 2)) (v₁ v₂ : Fin T.n) {h : ℝ} (hden : 0 < u.den.eval h)
    {p : ℝ × ℝ} (hp : p ∈ T.edgeSeg e)
    (hcol : (p.2 - h) * ((T.verts v₁).1 - u.eval h) = ((T.verts v₁).2 - h) * (p.1 - u.eval h))
    (hα_neg : (T.shadowHitAlpha e u v₁).eval h < 0)
    (hpy : p.2 < (T.verts v₂).2) :
    0 < (T.nextGuardRatFunc hi e u v₁ v₂).den.eval h ∧
    (T.nextGuardRatFunc hi e u v₁ v₂).eval h = rayHitX p (T.verts v₂) h := by
  have hp' := (T.mem_edgeSeg_iff e p).mp hp
  set m₁ := T.edgeSlope e
  set b₁ := (T.leftVert e).2 - m₁ * (T.leftVert e).1
  have hp2 : p.2 = m₁ * p.1 + b₁ := by rw [hp'.2.2, T.edgeLine_eq]; dsimp [m₁, b₁]; ring
  set Cval := u.num.eval h
  set Dval := u.den.eval h
  have hu_eq : u.eval h = Cval / Dval := RatFuncDeg.eval_eq u h
  set αv := (T.shadowHitAlpha e u v₁).eval h
  set βv := (T.shadowHitBeta e u v₁).eval h
  set γv := (T.shadowHitGamma e u v₁).eval h
  have hα_eq : αv = m₁ * Cval + ((T.verts v₁).2 - m₁ * (T.verts v₁).1 - h) * Dval := by
    simp only [αv, shadowHitAlpha, eval_add, eval_mul, eval_sub, eval_C, eval_X]; ring
  have hβ_eq : βv = ((T.verts v₁).2 - b₁) * Cval +
      (b₁ * (T.verts v₁).1 - (T.verts v₁).1 * h) * Dval := by
    simp only [βv, shadowHitBeta, eval_add, eval_mul, eval_sub, eval_C, eval_X]; ring
  have hγ_eq : γv = m₁ * (T.verts v₁).2 * Cval +
      (b₁ * (T.verts v₁).2 - (b₁ + (T.verts v₁).1 * m₁) * h) * Dval := by
    simp only [γv, shadowHitGamma, eval_add, eval_mul, eval_sub, eval_C, eval_X]; ring
  have hcolD : (m₁ * p.1 + b₁ - h) * ((T.verts v₁).1 * Dval - Cval) =
      ((T.verts v₁).2 - h) * (p.1 * Dval - Cval) := by
    rw [hp2, hu_eq] at hcol
    have h1 := congrArg (· * Dval) hcol
    field_simp [hden.ne'] at h1
    linarith
  have hp1_eq : αv * p.1 = βv := by rw [hα_eq, hβ_eq]; linarith
  have hp2_eq : αv * p.2 = γv := by
    calc αv * p.2 = m₁ * (αv * p.1) + b₁ * αv := by rw [hp2]; ring
      _ = m₁ * βv + b₁ * αv := by rw [hp1_eq]
      _ = γv := by rw [hα_eq, hβ_eq, hγ_eq]; ring
  have hden_pos : 0 < γv - (T.verts v₂).2 * αv := by
    have : γv - (T.verts v₂).2 * αv = (-αv) * ((T.verts v₂).2 - p.2) := by rw [← hp2_eq]; ring
    rw [this]
    exact mul_pos (by linarith) (sub_pos.mpr hpy)
  have hden_eval : (T.nextGuardRatFunc hi e u v₁ v₂).den.eval h = γv - (T.verts v₂).2 * αv := by
    simp only [nextGuardRatFunc, eval_sub, eval_mul, eval_C, γv, αv]
  have hnum_eval : (T.nextGuardRatFunc hi e u v₁ v₂).num.eval h =
      (βv - (T.verts v₂).1 * αv) * h + ((T.verts v₂).1 * γv - (T.verts v₂).2 * βv) := by
    simp only [nextGuardRatFunc, eval_add, eval_mul, eval_sub, eval_C, eval_X, αv, βv, γv]
  refine ⟨hden_eval.symm ▸ hden_pos, ?_⟩
  rw [RatFuncDeg.eval_eq, hnum_eval, hden_eval, rayHitX_eq]
  have hdy : (T.verts v₂).2 - p.2 ≠ 0 := (sub_pos.mpr hpy).ne'
  rw [eq_comm]
  have hden_ne : γv - (T.verts v₂).2 * αv ≠ 0 := hden_pos.ne'
  field_simp [hdy, hden_ne]
  rw [← hp1_eq, ← hp2_eq]
  ring

/-- **Lemma 14** (`lem:ATC_even.rational_function_degree`, `main.tex:818-857`):
For `2 ≤ i`, an interval `(lo, hi)` (`T.maxY ≤ lo`), an edge `e`, and a previous guard trajectory
`u : RatFuncDeg (i - 1) (i - 2)` positive-denominator on `(lo, hi)` such that on `(lo, hi)` the
shadow hit point `p(h) ∈ T.edgeSeg e` cast past peak `v₁` satisfies `shadowHitAlpha < 0` and lies
below blocking vertex `v₂`, the function `r := T.nextGuardRatFunc hi e u v₁ v₂ ∈ Π_{i, i-1}`
satisfies `r.PosOn lo hi` and `r.eval h = rayHitX p(h) (T.verts v₂) h` for all `h ∈ (lo, hi)`. -/
theorem rational_function_degree {i : ℕ} (hi : 2 ≤ i) {lo : ℝ} {hi' : WithTop ℝ}
    (e : Fin T.numEdges) (u : RatFuncDeg (i - 1) (i - 2)) (hu_pos : u.PosOn lo hi')
    (v₁ v₂ : Fin T.n)
    (hshadow : ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi' →
      ∃ p ∈ T.edgeSeg e,
        (p.2 - h) * ((T.verts v₁).1 - u.eval h) = ((T.verts v₁).2 - h) * (p.1 - u.eval h) ∧
        (T.shadowHitAlpha e u v₁).eval h < 0 ∧ p.2 < (T.verts v₂).2) :
    let r := T.nextGuardRatFunc hi e u v₁ v₂
    r.PosOn lo hi' ∧ ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi' →
      ∀ p ∈ T.edgeSeg e,
        (p.2 - h) * ((T.verts v₁).1 - u.eval h) = ((T.verts v₁).2 - h) * (p.1 - u.eval h) →
        p.2 < (T.verts v₂).2 →
        r.eval h = rayHitX p (T.verts v₂) h := by
  have hu_pos' := (RatFuncDeg.posOn_iff u lo hi').mp hu_pos
  refine ⟨(RatFuncDeg.posOn_iff _ lo hi').mpr fun h h1 h2 => ?_, fun h h1 h2 p hp hcol hpy => ?_⟩
  · obtain ⟨p, hp, hcol, hα, hpy⟩ := hshadow h h1 h2
    exact (T.nextGuardRatFunc_eval_eq_rayHitX hi e u v₁ v₂ (hu_pos' h h1 h2) hp hcol hα hpy).1
  · obtain ⟨_, _, _, hα, _⟩ := hshadow h h1 h2
    exact (T.nextGuardRatFunc_eval_eq_rayHitX hi e u v₁ v₂ (hu_pos' h h1 h2) hp hcol hα hpy).2

/-- Unfolding equation for `uncoveredSubSeg` across module boundaries. -/
theorem uncoveredSubSeg_eq (e : Fin T.numEdges) (fx gx h : ℝ) :
    T.uncoveredSubSeg e fx gx h =
      if (T.leftVert e).1 ≤ fx ∨ gx ≤ (T.rightVert e).1 then none
      else
        let pL := T.leftVisCut e fx h
        let pR := T.rightVisCut e gx h
        if pR.1 < pL.1 then some (pR, pL) else none := by rfl

/-- Base-stage unfolding equation for `greedyStageAux 0`. -/
theorem greedyStageAux_zero (h : ℝ) :
    T.greedyStageAux 0 h = (T.fFunc h, T.gFunc h, T.graph) := by rfl

/-- Unfolding equation for `fFuncI` in terms of `greedyStageAux`. -/
theorem fFuncI_eq (i : ℕ) (h : ℝ) : T.fFuncI i h = (T.greedyStageAux (i - 1) h).1 := by rfl

/-- Unfolding equation for `gFuncI` in terms of `greedyStageAux`. -/
theorem gFuncI_eq (i : ℕ) (h : ℝ) : T.gFuncI i h = (T.greedyStageAux (i - 1) h).2.1 := by rfl

/-- Unfolding equation for `unseen` in terms of `greedyStageAux`. -/
theorem unseen_eq (i : ℕ) (h : ℝ) : T.unseen i h = (T.greedyStageAux (i - 1) h).2.2 := by rfl

/-- Membership characterization for `partialLeftSet`. -/
theorem mem_partialLeftSet_iff (i : ℕ) (h : ℝ) (ep : Fin T.numEdges × Set (Fin T.n)) :
    ep ∈ T.partialLeftSet i h ↔ ep.1 ∉ T.fullVisSet i h ∧
      ∃ fx : ℝ, T.fFuncI i h = (fx : WithTop ℝ) ∧ ep.2 = T.peak ep.1 (fx, h) := by rfl

/-- Membership characterization for `partialRightSet`. -/
theorem mem_partialRightSet_iff (i : ℕ) (h : ℝ) (ep : Fin T.numEdges × Set (Fin T.n)) :
    ep ∈ T.partialRightSet i h ↔ ep.1 ∉ T.fullVisSet i h ∧
      ∃ gx : ℝ, T.gFuncI i h = (gx : WithBot ℝ) ∧ ep.2 = T.peak ep.1 (gx, h) := by rfl

/-- Explicit formula for `shadowHitAlpha`. -/
theorem shadowHitAlpha_eq {d₁ d₂ : ℕ} (e : Fin T.numEdges) (u : RatFuncDeg d₁ d₂) (v₁ : Fin T.n) :
    T.shadowHitAlpha e u v₁ =
      C (T.edgeSlope e) * u.num +
        (C ((T.verts v₁).2 - T.edgeSlope e * (T.verts v₁).1) - X) * u.den := by rfl

/-- Explicit formula for `shadowHitBeta`. -/
theorem shadowHitBeta_eq {d₁ d₂ : ℕ} (e : Fin T.numEdges) (u : RatFuncDeg d₁ d₂) (v₁ : Fin T.n) :
    T.shadowHitBeta e u v₁ =
      let m₁ := T.edgeSlope e
      let b₁ := (T.leftVert e).2 - m₁ * (T.leftVert e).1
      C ((T.verts v₁).2 - b₁) * u.num +
        (C (b₁ * (T.verts v₁).1) - C (T.verts v₁).1 * X) * u.den := by rfl

/-- Explicit formula for `shadowHitGamma`. -/
theorem shadowHitGamma_eq {d₁ d₂ : ℕ} (e : Fin T.numEdges) (u : RatFuncDeg d₁ d₂) (v₁ : Fin T.n) :
    T.shadowHitGamma e u v₁ =
      let m₁ := T.edgeSlope e
      let b₁ := (T.leftVert e).2 - m₁ * (T.leftVert e).1
      C (m₁ * (T.verts v₁).2) * u.num +
        (C (b₁ * (T.verts v₁).2) - C (b₁ + (T.verts v₁).1 * m₁) * X) * u.den := by rfl

/-- Denominator formula for `nextGuardRatFunc`. -/
theorem nextGuardRatFunc_den_eq {i : ℕ} (hi : 2 ≤ i) (e : Fin T.numEdges)
    (u : RatFuncDeg (i - 1) (i - 2)) (v₁ v₂ : Fin T.n) :
    (T.nextGuardRatFunc hi e u v₁ v₂).den =
      T.shadowHitGamma e u v₁ - C (T.verts v₂).2 * T.shadowHitAlpha e u v₁ := by rfl

end Terrain

end Papers.arxiv_2505_02373
