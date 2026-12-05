module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgQuadTraceA

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Trace Invariant Preservation, Exact Optimality, and Work Bound for Theorem 4.3(2)

Completes the pure functional analysis of `QuadSim` / `quadSimRun` from `CSPAlgQuadTraceA` under
standard Lean axioms:

1. `quadSimInv_step`: preserves `QuadSimInv` across every active step of `quadSimStep`.
2. `quadSim_terminates_and_optimal`: strict lexicographic progress yields a unique halting
   iteration `M` where `(quadSimRun M).best = maxCSPVal k x.inst`.
3. `sum_quadSim_work_le`: injective-key grouping over `(tripleRank, curD)` proves that for any
   `γ' ≥ quadOmega k`, the cumulative work `∑ t < M, (s_t^{γ'} + commitCost t + 1)` is
   `O(D * P^{γ'})`.
-/

public section

namespace Papers.arxiv_2505_17314

open Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Step Preservation of `QuadSimInv` -/

/-- `QuadSimInv` is preserved by `quadSimStep` whenever `st.ctrl.cont = 1`. -/
theorem quadSimInv_step {F : ConstraintFamily} {k D P oddStart : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (x : CSPSetInstance F) (mem0 : ℕ → ℕ)
    (hstat : QuadStaticTables x.inst D P k oddStart mem0)
    {st : QuadSim} (hinv : QuadSimInv x D P k oddStart hk mem0 st) (hct : st.ctrl.cont = 1) :
    QuadSimInv x D P k oddStart hk mem0 (quadSimStep x.inst D P k oddStart hk mem0 st) := by
  obtain ⟨hD2, hP_eq, _, _⟩ := hstat.dyadic_bounds
  obtain ⟨ha1, ha2, ha3, hasum⟩ := quadA_pos_and_sum hk
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  let N1 := P ^ a1; let N2 := P ^ a2; let N3 := P ^ a3
  let D_cap := N2 * N3 + N1 * N3 + N1 * N2
  let c := st.ctrl
  obtain ⟨hcurD, hsNext_eq, hpl1, hlen_prev, hbi_lt, hci_lt, hal_len, hw12, hw23, hw13,
    hleaf0, hprev_grid, hprev_inj, hprev_tri, hact_nd, hact_lt, hdiag_iff, hdiag_sound,
    hcov⟩ := hinv.active_inv hct
  change c.curD < D at hcurD; change c.sNext = 2 ^ (D - 1 - c.curD) at hsNext_eq
  change 1 ≤ c.prevLen at hpl1; change st.prevBoxes.length = c.prevLen at hlen_prev
  change c.bIdx < c.prevLen at hbi_lt; change c.cIdx < 2 ^ k at hci_lt
  change c.actLen = st.activeIdxs.length at hal_len
  change c.w12 ≤ quadW12Max F k at hw12; change c.w23 ≤ quadW23Max F k at hw23
  change c.w13 ≤ quadW13Max F k at hw13; change c.curD + 1 = D → c.actLen = 0 at hleaf0
  let m_d := 2 ^ c.curD
  have hmd_le_P : 2 * m_d ≤ P := by
    rw [hP_eq, show 2 * m_d = 2 ^ (c.curD + 1) from by dsimp [m_d]; rw [pow_succ, Nat.mul_comm]]
    exact Nat.pow_le_pow_right (by decide) hcurD
  have h2m_pow_le : ∀ e, (2 * m_d) ^ e ≤ P ^ e := fun e ↦ Nat.pow_le_pow_left hmd_le_P e
  have hP_pos : 0 < P := by rw [hP_eq]; exact Nat.two_pow_pos D
  have hsNext_pos : 0 < c.sNext := by rw [hsNext_eq]; exact Nat.two_pow_pos _
  let parent := st.prevBoxes.getD c.bIdx (0, 0, 0)
  have hbi_len : c.bIdx < st.prevBoxes.length := by rw [hlen_prev]; exact hbi_lt
  have hparent_eq : parent = st.prevBoxes[c.bIdx]'hbi_len := by
    simp [parent, List.getD_eq_getElem?_getD, hbi_len]
  let child := quadChildBoxOf k parent c.cIdx
  have hch_grid : child.1 < (2 * m_d) ^ a1 ∧ child.2.1 < (2 * m_d) ^ a2 ∧
      child.2.2 < (2 * m_d) ^ a3 :=
    child_grid_bound hk (hprev_grid parent (hparent_eq ▸ List.getElem_mem _)) hci_lt
  have hch_lt_N : child.1 < N1 ∧ child.2.1 < N2 ∧ child.2.2 < N3 :=
    ⟨lt_of_lt_of_le hch_grid.1 (h2m_pow_le a1), lt_of_lt_of_le hch_grid.2.1 (h2m_pow_le a2),
     lt_of_lt_of_le hch_grid.2.2 (h2m_pow_le a3)⟩
  let hit : Prop := quadBoxHasTri x.inst P k oddStart hk mem0 child c.sNext c.w12 c.w23 c.w13
  let post : ℕ × (ℕ → Option Box3) × List ℕ × QuadCtrl :=
    if (Classical.propDecidable hit).decide then
      if c.curD + 1 = D then
        (max st.best (quadLeafScore x.inst P k oddStart mem0 child c.w12 c.w23 c.w13),
          st.diagBox, st.activeIdxs, c)
      else
        let idx := quadDiagIdx N1 N2 N3 child
        match st.diagBox idx with
        | none =>
          (st.best, Function.update st.diagBox idx (some child), st.activeIdxs ++ [idx],
            { c with actLen := c.actLen + 1 })
        | some old =>
          if boxShift child < boxShift old then
            (st.best, Function.update st.diagBox idx (some child), st.activeIdxs, c)
          else (st.best, st.diagBox, st.activeIdxs, c)
    else (st.best, st.diagBox, st.activeIdxs, c)
  let best1 := post.1; let diag1 := post.2.1; let act1 := post.2.2.1; let c1 := post.2.2.2
  -- Step 1: establish post-hit properties of `(best1, diag1, act1, c1)`.
  have hpost :
      st.best ≤ best1 ∧ best1 ≤ maxCSPVal k x.inst ∧
      c1.curD = c.curD ∧ c1.sNext = c.sNext ∧ c1.w12 = c.w12 ∧ c1.w23 = c.w23 ∧ c1.w13 = c.w13 ∧
      c1.prevLen = c.prevLen ∧ c1.bIdx = c.bIdx ∧ c1.cIdx = c.cIdx ∧ c1.cont = 1 ∧
      c1.actLen = act1.length ∧ (c.curD + 1 = D → c1.actLen = 0) ∧
      act1.Nodup ∧ (∀ idx ∈ act1, idx < D_cap) ∧
      (∀ idx < D_cap, (diag1 idx).isSome ↔ idx ∈ act1) ∧
      (∀ idx < D_cap, ∀ b, diag1 idx = some b →
        b.1 < (2 * m_d) ^ a1 ∧ b.2.1 < (2 * m_d) ^ a2 ∧ b.2.2 < (2 * m_d) ^ a3 ∧
        quadDiagIdx N1 N2 N3 b = idx ∧
        quadBoxHasTri x.inst P k oddStart hk mem0 b c.sNext c.w12 c.w23 c.w13) ∧
      (∀ (j : ℕ) (hj : j < st.prevBoxes.length), ∀ c' < 2 ^ k,
        (j < c.bIdx ∨ (j = c.bIdx ∧ c' ≤ c.cIdx)) →
        let ch := quadChildBoxOf k st.prevBoxes[j] c'
        quadBoxHasTri x.inst P k oddStart hk mem0 ch c.sNext c.w12 c.w23 c.w13 →
          if c.curD + 1 = D then
            quadLeafScore x.inst P k oddStart mem0 ch c.w12 c.w23 c.w13 ≤ best1
          else
            ∃ bStar, diag1 (quadDiagIdx N1 N2 N3 ch) = some bStar ∧
              boxShift bStar ≤ boxShift ch) := by
    by_cases hhit : hit
    · have hdec : (Classical.propDecidable hit).decide = true := classical_decide_eq_true hhit
      by_cases hleaf : c.curD + 1 = D
      · have hpost_eq : post =
            (max st.best (quadLeafScore x.inst P k oddStart mem0 child c.w12 c.w23 c.w13),
              st.diagBox, st.activeIdxs, c) := by
          dsimp only [post]; rw [ite_eq_left hdec, ite_eq_left hleaf]
        have hs1 : c.sNext = 1 := by rw [hsNext_eq, show D - 1 - c.curD = 0 from by omega]; rfl
        have htri_ch : quadValidTri x.inst P k oddStart hk mem0 c.w12 c.w23 c.w13
            child.1 child.2.1 child.2.2 := by
          obtain ⟨v1, v2, v3, h1l, h1h, h2l, h2h, h3l, h3h, htr⟩ :=
            (quadBoxHasTri_iff_exists_validTri _ _ _ _ _ _ _ _ _ _ _).mp hhit
          simp only [hs1, one_pow, mul_one] at h1l h1h h2l h2h h3l h3h
          have e1 : v1 = child.1 := by omega
          have e2 : v2 = child.2.1 := by omega
          have e3 : v3 = child.2.2 := by omega
          rwa [← e1, ← e2, ← e3]
        obtain ⟨S, hS_mem, hS_eq⟩ := quadValidTri_leafScore_eq hk har x mem0 hstat
          hch_lt_N.1 hch_lt_N.2.1 hch_lt_N.2.2 htri_ch
        have hsc_le : quadLeafScore x.inst P k oddStart mem0 child c.w12 c.w23 c.w13 ≤
            maxCSPVal k x.inst := by
          rw [hS_eq, maxCSPVal_eq_sup_powersetCard]
          exact Finset.le_sup (f := fun S ↦ x.inst.eval (fun u ↦ decide (u ∈ S))) hS_mem
        dsimp only [best1, diag1, act1, c1]; rw [hpost_eq]; dsimp only
        refine ⟨le_max_left _ _, max_le hinv.best_le hsc_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, hct, hal_len, hleaf0, hact_nd, hact_lt, hdiag_iff, hdiag_sound,
          fun j hj c' hc' hord hch_hit ↦ ?_⟩
        rw [ite_eq_left hleaf]
        rcases hord with hjlt | ⟨rfl, hcle⟩
        · have h0 := hcov j hj c' hc' (Or.inl hjlt) hch_hit
          rw [ite_eq_left hleaf] at h0; exact h0.trans (le_max_left _ _)
        · rcases Nat.lt_or_eq_of_le hcle with hclt | rfl
          · have h0 := hcov c.bIdx hj c' hc' (Or.inr ⟨rfl, hclt⟩) hch_hit
            rw [ite_eq_left hleaf] at h0; exact h0.trans (le_max_left _ _)
          · dsimp only [child]; rw [← hparent_eq]; exact le_max_right st.best _
      · let idx := quadDiagIdx N1 N2 N3 child
        have hidx_lt : idx < D_cap := quadDiagIdx_lt hch_lt_N
        rcases hdb : st.diagBox idx with _ | old
        · have hpost_eq : post =
              (st.best, Function.update st.diagBox idx (some child), st.activeIdxs ++ [idx],
                { c with actLen := c.actLen + 1 }) := by
            dsimp only [post]; rw [ite_eq_left hdec, ite_eq_right hleaf, hdb]
          have hnot_mem : idx ∉ st.activeIdxs := fun hm ↦ by
            have := (hdiag_iff idx hidx_lt).mpr hm; simp [hdb] at this
          dsimp only [best1, diag1, act1, c1]; rw [hpost_eq]; dsimp only
          refine ⟨le_rfl, hinv.best_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hct,
            by simp [hal_len], fun h ↦ absurd h hleaf,
            List.nodup_append.mpr ⟨hact_nd, List.nodup_singleton idx,
              fun a ha b hb ↦ by rw [List.mem_singleton.mp hb]; exact fun e ↦ hnot_mem (e ▸ ha)⟩,
            fun i hi ↦ by
              rcases List.mem_append.mp hi with hi | hi
              · exact hact_lt i hi
              · rw [List.mem_singleton.mp hi]; exact hidx_lt,
            fun i hi ↦ by
              by_cases hie : i = idx
              · subst hie; simp
              · simp [hdiag_iff i hi, hie],
            fun i hi b hb ↦ by
              by_cases hie : i = idx
              · subst hie; simp only [Function.update_self, Option.some.injEq] at hb; subst hb
                exact ⟨hch_grid.1, hch_grid.2.1, hch_grid.2.2, rfl, hhit⟩
              · rw [Function.update_of_ne hie] at hb; exact hdiag_sound i hi b hb,
            fun j hj c' hc' hord hch_hit ↦ ?_⟩
          rw [ite_eq_right hleaf]
          rcases hord with hjlt | ⟨rfl, hcle⟩
          · have h0 := hcov j hj c' hc' (Or.inl hjlt) hch_hit
            rw [ite_eq_right hleaf] at h0; obtain ⟨bStar, hbS, hsh⟩ := h0
            have hne : quadDiagIdx N1 N2 N3 (quadChildBoxOf k st.prevBoxes[j] c') ≠ idx :=
              fun heq ↦ by rw [heq, hdb] at hbS; cases hbS
            exact ⟨bStar, by rw [Function.update_of_ne hne]; exact hbS, hsh⟩
          · rcases Nat.lt_or_eq_of_le hcle with hclt | rfl
            · have h0 := hcov c.bIdx hj c' hc' (Or.inr ⟨rfl, hclt⟩) hch_hit
              rw [ite_eq_right hleaf] at h0; obtain ⟨bStar, hbS, hsh⟩ := h0
              have hne : quadDiagIdx N1 N2 N3 (quadChildBoxOf k st.prevBoxes[c.bIdx] c') ≠ idx :=
                fun heq ↦ by rw [heq, hdb] at hbS; cases hbS
              exact ⟨bStar, by rw [Function.update_of_ne hne]; exact hbS, hsh⟩
            · refine ⟨child, ?_, by dsimp only [child]; rw [← hparent_eq]⟩
              have heq : quadDiagIdx N1 N2 N3 (quadChildBoxOf k st.prevBoxes[c.bIdx] c.cIdx) =
                  idx := by dsimp [idx, child]; rw [hparent_eq]
              rw [heq, Function.update_self]
        · by_cases hsh_lt : boxShift child < boxShift old
          · have hpost_eq : post =
                (st.best, Function.update st.diagBox idx (some child), st.activeIdxs, c) := by
              dsimp only [post]; rw [ite_eq_left hdec, ite_eq_right hleaf, hdb]; dsimp only
              exact ite_eq_left hsh_lt
            have hmem_idx : idx ∈ st.activeIdxs := (hdiag_iff idx hidx_lt).mp (by simp [hdb])
            dsimp only [best1, diag1, act1, c1]; rw [hpost_eq]; dsimp only
            refine ⟨le_rfl, hinv.best_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hct, hal_len,
              fun h ↦ absurd h hleaf, hact_nd, hact_lt, fun i hi ↦ by
                by_cases hie : i = idx
                · subst hie; simp [hmem_idx]
                · simp [Function.update_of_ne hie, hdiag_iff i hi],
              fun i hi b hb ↦ by
                by_cases hie : i = idx
                · subst hie; simp only [Function.update_self, Option.some.injEq] at hb; subst hb
                  exact ⟨hch_grid.1, hch_grid.2.1, hch_grid.2.2, rfl, hhit⟩
                · rw [Function.update_of_ne hie] at hb; exact hdiag_sound i hi b hb,
              fun j hj c' hc' hord hch_hit ↦ ?_⟩
            rw [ite_eq_right hleaf]
            rcases hord with hjlt | ⟨rfl, hcle⟩
            · have h0 := hcov j hj c' hc' (Or.inl hjlt) hch_hit
              rw [ite_eq_right hleaf] at h0; obtain ⟨bStar, hbS, hsh⟩ := h0
              by_cases hie : quadDiagIdx N1 N2 N3 (quadChildBoxOf k st.prevBoxes[j] c') = idx
              · rw [hie, hdb] at hbS; cases hbS
                exact ⟨child, by rw [hie, Function.update_self], hsh_lt.le.trans hsh⟩
              · exact ⟨bStar, by rw [Function.update_of_ne hie]; exact hbS, hsh⟩
            · rcases Nat.lt_or_eq_of_le hcle with hclt | rfl
              · have h0 := hcov c.bIdx hj c' hc' (Or.inr ⟨rfl, hclt⟩) hch_hit
                rw [ite_eq_right hleaf] at h0; obtain ⟨bStar, hbS, hsh⟩ := h0
                by_cases hie :
                    quadDiagIdx N1 N2 N3 (quadChildBoxOf k st.prevBoxes[c.bIdx] c') = idx
                · rw [hie, hdb] at hbS; cases hbS
                  exact ⟨child, by rw [hie, Function.update_self], hsh_lt.le.trans hsh⟩
                · exact ⟨bStar, by rw [Function.update_of_ne hie]; exact hbS, hsh⟩
              · have heq : quadDiagIdx N1 N2 N3 (quadChildBoxOf k st.prevBoxes[c.bIdx] c.cIdx) =
                    idx := by dsimp [idx, child]; rw [hparent_eq]
                exact ⟨child, by rw [heq, Function.update_self], by rw [← hparent_eq]⟩
          · have hpost_eq : post = (st.best, st.diagBox, st.activeIdxs, c) := by
              dsimp only [post]; rw [ite_eq_left hdec, ite_eq_right hleaf, hdb]; dsimp only
              exact ite_eq_right hsh_lt
            dsimp only [best1, diag1, act1, c1]; rw [hpost_eq]; dsimp only
            refine ⟨le_rfl, hinv.best_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hct, hal_len,
              fun h ↦ absurd h hleaf, hact_nd, hact_lt, hdiag_iff, hdiag_sound,
              fun j hj c' hc' hord hch_hit ↦ ?_⟩
            rw [ite_eq_right hleaf]
            rcases hord with hjlt | ⟨rfl, hcle⟩
            · have h0 := hcov j hj c' hc' (Or.inl hjlt) hch_hit
              rwa [ite_eq_right hleaf] at h0
            · rcases Nat.lt_or_eq_of_le hcle with hclt | rfl
              · have h0 := hcov c.bIdx hj c' hc' (Or.inr ⟨rfl, hclt⟩) hch_hit
                rwa [ite_eq_right hleaf] at h0
              · have heq : quadDiagIdx N1 N2 N3 (quadChildBoxOf k st.prevBoxes[c.bIdx] c.cIdx) =
                    idx := by dsimp [idx, child]; rw [hparent_eq]
                exact ⟨old, by rw [heq, hdb], by rw [← hparent_eq]; exact Nat.le_of_not_lt hsh_lt⟩
    · have hdec : (Classical.propDecidable hit).decide = false := classical_decide_eq_false hhit
      have hpost_eq : post = (st.best, st.diagBox, st.activeIdxs, c) := by
        dsimp only [post]; rw [ite_eq_right (by simp [hdec])]
      dsimp only [best1, diag1, act1, c1]; rw [hpost_eq]; dsimp only
      refine ⟨le_rfl, hinv.best_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hct, hal_len, hleaf0,
        hact_nd, hact_lt, hdiag_iff, hdiag_sound, fun j hj c' hc' hord hch_hit ↦ ?_⟩
      rcases hord with hjlt | ⟨rfl, hcle⟩
      · exact hcov j hj c' hc' (Or.inl hjlt) hch_hit
      · rcases Nat.lt_or_eq_of_le hcle with hclt | rfl
        · exact hcov c.bIdx hj c' hc' (Or.inr ⟨rfl, hclt⟩) hch_hit
        · exact absurd (by dsimp only [hit, child]; rw [hparent_eq]; exact hch_hit) hhit
  obtain ⟨hbest_mono, hbest_le, hc1_cd, hc1_sn, hc1_12, hc1_23, hc1_13, hc1_pl, hc1_bi, hc1_ci,
    hc1_ct, hc1_al, hc1_leaf0, hact1_nd, hact1_lt, hdiag1_iff, hdiag1_sound, hcov1⟩ := hpost
  -- Step 2: analyze the three `quadAdvanceStateCode` transitions.
  let c2 := quadNextCtrl F k D P c1
  let isCommit : Prop := c1.cIdx + 1 = 2 ^ k ∧ c1.bIdx + 1 = c1.prevLen ∧
    c1.curD + 1 < D ∧ 0 < c1.actLen
  let isReset : Prop := c1.cIdx + 1 = 2 ^ k ∧ c1.bIdx + 1 = c1.prevLen ∧
    ¬(c1.curD + 1 < D ∧ 0 < c1.actLen)
  -- Helper: when a level ends (`c1.cIdx + 1 = 2^k ∧ c1.bIdx + 1 = c1.prevLen`), build
  -- `IsDyadicRefinement` (if `curD + 1 < D`) or leaf completeness (if `curD + 1 = D`).
  have hlevel_end : c1.cIdx + 1 = 2 ^ k → c1.bIdx + 1 = c1.prevLen →
      ∀ v1 v2 v3,
        (∃ p ∈ st.prevBoxes, ∃ u1 u2 u3,
          p.1 * (2 * c.sNext) ^ a1 ≤ u1 ∧ u1 < (p.1 + 1) * (2 * c.sNext) ^ a1 ∧
          p.2.1 * (2 * c.sNext) ^ a2 ≤ u2 ∧ u2 < (p.2.1 + 1) * (2 * c.sNext) ^ a2 ∧
          p.2.2 * (2 * c.sNext) ^ a3 ≤ u3 ∧ u3 < (p.2.2 + 1) * (2 * c.sNext) ^ a3 ∧
          quadValidTri x.inst P k oddStart hk mem0 c.w12 c.w23 c.w13 u1 u2 u3 ∧
          mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw1 + v1)) +
            mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw2 + v2)) +
            mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw3 + v3)) ≤
          mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw1 + u1)) +
            mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw2 + u2)) +
            mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw3 + u3))) →
        if c.curD + 1 = D then
          quadLeafScore x.inst P k oddStart mem0 (v1, v2, v3) c.w12 c.w23 c.w13 ≤ best1
        else
          0 < c1.actLen ∧
          ∃ b ∈ act1.map (fun idx ↦ (diag1 idx).getD (0, 0, 0)), ∃ u1 u2 u3,
            b.1 * c.sNext ^ a1 ≤ u1 ∧ u1 < (b.1 + 1) * c.sNext ^ a1 ∧
            b.2.1 * c.sNext ^ a2 ≤ u2 ∧ u2 < (b.2.1 + 1) * c.sNext ^ a2 ∧
            b.2.2 * c.sNext ^ a3 ≤ u3 ∧ u3 < (b.2.2 + 1) * c.sNext ^ a3 ∧
            quadValidTri x.inst P k oddStart hk mem0 c.w12 c.w23 c.w13 u1 u2 u3 ∧
            mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw1 + v1)) +
              mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw2 +
                v2)) +
              mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw3 +
                v3)) ≤
            mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw1 + u1)) +
              mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw2 +
                u2)) +
              mem0 (oddStart + 2 * ((mkQuadSlots x.inst.n x.inst.constraints.length P k).nw3 +
                u3)) := by
    intro hci_end hbi_end v1 v2 v3 hprev_opt
    have hpack : ∀ c1' < 2 ^ a1, ∀ c2' < 2 ^ a2, ∀ c3' < 2 ^ a3,
        ∃ c' < 2 ^ k, ∀ p : Box3,
          quadChildBoxOf k p c' =
            (2 ^ a1 * p.1 + c1', 2 ^ a2 * p.2.1 + c2', 2 ^ a3 * p.2.2 + c3') := by
      intro c1' hc1' c2' hc2' c3' hc3'
      let c' := c1' + 2 ^ a1 * (c2' + 2 ^ a2 * c3')
      have hc'_lt : c' < 2 ^ k := by
        have h1 : c2' + 2 ^ a2 * c3' < 2 ^ a2 * 2 ^ a3 := by
          have hm : 2 ^ a2 * (c3' + 1) ≤ 2 ^ a2 * 2 ^ a3 := Nat.mul_le_mul_left _ hc3'
          rw [Nat.mul_add, Nat.mul_one] at hm; omega
        have h2 : c1' + 2 ^ a1 * (c2' + 2 ^ a2 * c3') < 2 ^ a1 * (2 ^ a2 * 2 ^ a3) := by
          have hm : 2 ^ a1 * ((c2' + 2 ^ a2 * c3') + 1) ≤ 2 ^ a1 * (2 ^ a2 * 2 ^ a3) :=
            Nat.mul_le_mul_left _ h1
          rw [Nat.mul_add, Nat.mul_one] at hm; omega
        have h3 : 2 ^ a1 * (2 ^ a2 * 2 ^ a3) = 2 ^ k := by
          rw [← Nat.pow_add, ← Nat.pow_add, show a1 + (a2 + a3) = k from by omega]
        dsimp only [c']; omega
      refine ⟨c', hc'_lt, fun p ↦ ?_⟩
      dsimp only [c']; rw [quadChildBoxOf_eq]
      have hmod1 : (c1' + 2 ^ a1 * (c2' + 2 ^ a2 * c3')) % 2 ^ a1 = c1' := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1']
      have hdiv1 : (c1' + 2 ^ a1 * (c2' + 2 ^ a2 * c3')) / 2 ^ a1 = c2' + 2 ^ a2 * c3' := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos a1), Nat.div_eq_of_lt hc1', zero_add]
      have hmod2 : (c2' + 2 ^ a2 * c3') % 2 ^ a2 = c2' := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc2']
      have hdiv2 : (c2' + 2 ^ a2 * c3') / 2 ^ a2 = c3' := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos a2), Nat.div_eq_of_lt hc2', zero_add]
      rw [hmod1, hdiv1, hmod2, hdiv2]
    let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
    let nw1e (u : ℕ) := if u < N1 then mem0 (oddStart + 2 * (sl.nw1 + u)) else 0
    let nw2e (u : ℕ) := if u < N2 then mem0 (oddStart + 2 * (sl.nw2 + u)) else 0
    let nw3e (u : ℕ) := if u < N3 then mem0 (oddStart + 2 * (sl.nw3 + u)) else 0
    have hm1 : ∀ {u v : ℕ}, u ≤ v → nw1e v ≤ nw1e u := fun {u v} huv ↦ by
      dsimp only [nw1e]; split_ifs with h1 h2
      · exact hstat.sorted1.antitone huv h1
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have hm2 : ∀ {u v : ℕ}, u ≤ v → nw2e v ≤ nw2e u := fun {u v} huv ↦ by
      dsimp only [nw2e]; split_ifs with h1 h2
      · exact hstat.sorted2.antitone huv h1
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have hm3 : ∀ {u v : ℕ}, u ≤ v → nw3e v ≤ nw3e u := fun {u v} huv ↦ by
      dsimp only [nw3e]; split_ifs with h1 h2
      · exact hstat.sorted3.antitone huv h1
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have h2s_eq : m_d * (2 * c.sNext) = P := by
      dsimp only [m_d]; rw [hsNext_eq, show 2 * 2 ^ (D - 1 - c.curD) = 2 ^ (D - c.curD) from by
        rw [show D - c.curD = (D - 1 - c.curD) + 1 from by omega, pow_succ, Nat.mul_comm]]
      rw [← Nat.pow_add, show c.curD + (D - c.curD) = D from by omega, ← hP_eq]
    have hbox_lt_N : ∀ p ∈ st.prevBoxes, ∀ u1 u2 u3,
        u1 < (p.1 + 1) * (2 * c.sNext) ^ a1 →
        u2 < (p.2.1 + 1) * (2 * c.sNext) ^ a2 →
        u3 < (p.2.2 + 1) * (2 * c.sNext) ^ a3 →
        u1 < N1 ∧ u2 < N2 ∧ u3 < N3 := fun p hp u1 u2 u3 h1 h2 h3 ↦ by
      have hg := hprev_grid p hp
      refine ⟨lt_of_lt_of_le h1 ((Nat.mul_le_mul_right _ hg.1).trans
          (by rw [← Nat.mul_pow, h2s_eq])),
        lt_of_lt_of_le h2 ((Nat.mul_le_mul_right _ hg.2.1).trans
          (by rw [← Nat.mul_pow, h2s_eq])),
        lt_of_lt_of_le h3 ((Nat.mul_le_mul_right _ hg.2.2).trans
          (by rw [← Nat.mul_pow, h2s_eq]))⟩
    split_ifs with hleaf
    · obtain ⟨p, hp, u1, u2, u3, hu1l, hu1h, hu2l, hu2h, hu3l, hu3h, hutri, huopt⟩ := hprev_opt
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have hs1 : c.sNext = 1 := by rw [hsNext_eq, show D - 1 - c.curD = 0 from by omega]; rfl
      rw [hs1, mul_one] at hu1l hu1h hu2l hu2h hu3l hu3h
      rw [Nat.mul_comm _ (2 ^ a1)] at hu1l
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ a1)] at hu1h
      rw [Nat.mul_comm _ (2 ^ a2)] at hu2l
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ a2)] at hu2h
      rw [Nat.mul_comm _ (2 ^ a3)] at hu3l
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ a3)] at hu3h
      obtain ⟨c', hc', hch_eq⟩ := hpack (u1 - 2 ^ a1 * st.prevBoxes[j].1) (by omega)
        (u2 - 2 ^ a2 * st.prevBoxes[j].2.1) (by omega)
        (u3 - 2 ^ a3 * st.prevBoxes[j].2.2) (by omega)
      have hch_is : quadChildBoxOf k st.prevBoxes[j] c' = (u1, u2, u3) := by
        rw [hch_eq]
        exact Prod.ext (Nat.add_sub_of_le hu1l)
          (Prod.ext (Nat.add_sub_of_le hu2l) (Nat.add_sub_of_le hu3l))
      have hch_hit : quadBoxHasTri x.inst P k oddStart hk mem0
          (quadChildBoxOf k st.prevBoxes[j] c') c.sNext c.w12 c.w23 c.w13 := by
        rw [hch_is, quadBoxHasTri_iff_exists_validTri]
        exact ⟨u1, u2, u3, by simp [hs1], by simp [hs1], by simp [hs1], by simp [hs1],
          by simp [hs1], by simp [hs1], hutri⟩
      have hord : j < c.bIdx ∨ (j = c.bIdx ∧ c' ≤ c.cIdx) := by
        by_cases hje : j = c.bIdx
        · exact Or.inr ⟨hje, by omega⟩
        · exact Or.inl (by omega)
      have hle_b := hcov1 j hj c' hc' hord hch_hit
      rw [ite_eq_left hleaf, hch_is] at hle_b
      refine le_trans ?_ hle_b
      rw [quadLeafScore_eq, quadLeafScore_eq]; dsimp only; omega
    · let nextB := act1.map fun idx ↦ (diag1 idx).getD (0, 0, 0)
      have href : IsDyadicRefinement a1 a2 a3 c.sNext
          (quadValidTri x.inst P k oddStart hk mem0 c.w12 c.w23 c.w13) st.prevBoxes nextB := by
        refine ⟨fun b hb ↦ ?_, fun p hp c1' hc1' c2' hc2' c3' hc3' htri_ch ↦ ?_⟩
        · obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp hb
          have hidx_lt := hact1_lt idx hidx_mem
          obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ((hdiag1_iff idx hidx_lt).mpr hidx_mem)
          rw [hb', Option.getD_some]
          exact (quadBoxHasTri_iff_exists_validTri _ _ _ _ _ _ _ _ _ _ _).mp
            (hdiag1_sound idx hidx_lt b' hb').2.2.2.2
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
          obtain ⟨c', hc', hch_eq⟩ := hpack c1' hc1' c2' hc2' c3' hc3'
          have hch_hit : quadBoxHasTri x.inst P k oddStart hk mem0
              (quadChildBoxOf k st.prevBoxes[j] c') c.sNext c.w12 c.w23 c.w13 :=
            (quadBoxHasTri_iff_exists_validTri _ _ _ _ _ _ _ _ _ _ _).mpr
              (by simpa [hch_eq] using htri_ch)
          have hord : j < c.bIdx ∨ (j = c.bIdx ∧ c' ≤ c.cIdx) := by
            by_cases hje : j = c.bIdx
            · exact Or.inr ⟨hje, by omega⟩
            · exact Or.inl (by omega)
          have h0 := hcov1 j hj c' hc' hord hch_hit
          rw [ite_eq_right hleaf] at h0; obtain ⟨bStar, hbS, hsh⟩ := h0
          let ch := quadChildBoxOf k st.prevBoxes[j] c'
          have hch_g := child_grid_bound hk (hprev_grid _ (List.getElem_mem hj)) hc'
          have hch_N : ch.1 < N1 ∧ ch.2.1 < N2 ∧ ch.2.2 < N3 :=
            ⟨lt_of_lt_of_le hch_g.1 (h2m_pow_le a1), lt_of_lt_of_le hch_g.2.1 (h2m_pow_le a2),
             lt_of_lt_of_le hch_g.2.2 (h2m_pow_le a3)⟩
          have hidx_lt : quadDiagIdx N1 N2 N3 ch < D_cap := quadDiagIdx_lt hch_N
          have hidx_mem : quadDiagIdx N1 N2 N3 ch ∈ act1 :=
            (hdiag1_iff _ hidx_lt).mp (by rw [hbS]; rfl)
          have hbS_sound := hdiag1_sound _ hidx_lt bStar hbS
          have hbS_N : bStar.1 < N1 ∧ bStar.2.1 < N2 ∧ bStar.2.2 < N3 :=
            ⟨lt_of_lt_of_le hbS_sound.1 (h2m_pow_le a1),
             lt_of_lt_of_le hbS_sound.2.1 (h2m_pow_le a2),
             lt_of_lt_of_le hbS_sound.2.2.1 (h2m_pow_le a3)⟩
          have hdiag_eq : boxDiag bStar = boxDiag ch :=
            (quadDiagIdx_eq_iff hbS_N hch_N).mp hbS_sound.2.2.2.1
          refine ⟨bStar, List.mem_map.mpr ⟨quadDiagIdx N1 N2 N3 ch, hidx_mem, by rw [hbS]; rfl⟩,
            by simpa [ch, hch_eq] using hdiag_eq, by simpa [ch, hch_eq] using hsh⟩
      obtain ⟨p, hp, u1, u2, u3, hu1l, hu1h, hu2l, hu2h, hu3l, hu3h, hutri, huopt⟩ := hprev_opt
      have hu_N := hbox_lt_N p hp u1 u2 u3 hu1h hu2h hu3h
      obtain ⟨b, hb_mem, w1, w2, w3, hw1l, hw1h, hw2l, hw2h, hw3l, hw3h, hwtri, hwopt⟩ :=
        dyadicRefinement_preserves_opt
          (OPT := mem0 (oddStart + 2 * (sl.nw1 + v1)) + mem0 (oddStart + 2 * (sl.nw2 + v2)) +
            mem0 (oddStart + 2 * (sl.nw3 + v3))) hsNext_pos hm1 hm2 hm3 href
          ⟨p, hp, u1, u2, u3, hu1l, hu1h, hu2l, hu2h, hu3l, hu3h, hutri, by
            dsimp only [nw1e, nw2e, nw3e]
            rw [ite_eq_left hu_N.1, ite_eq_left hu_N.2.1, ite_eq_left hu_N.2.2]; exact huopt⟩
      obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp hb_mem
      have hact_pos : 0 < c1.actLen := by
        rw [hc1_al]; exact List.length_pos_of_mem hidx_mem
      have hidx_lt := hact1_lt idx hidx_mem
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ((hdiag1_iff idx hidx_lt).mpr hidx_mem)
      have hb'_s := hdiag1_sound idx hidx_lt b' hb'
      rw [hb', Option.getD_some] at hw1l hw1h hw2l hw2h hw3l hw3h
      have h2m_s : (2 * m_d) * c.sNext = P := by linarith
      have hw_N : w1 < N1 ∧ w2 < N2 ∧ w3 < N3 :=
        ⟨lt_of_lt_of_le hw1h ((Nat.mul_le_mul_right _ hb'_s.1).trans
            (by rw [← Nat.mul_pow, h2m_s])),
         lt_of_lt_of_le hw2h ((Nat.mul_le_mul_right _ hb'_s.2.1).trans
            (by rw [← Nat.mul_pow, h2m_s])),
         lt_of_lt_of_le hw3h ((Nat.mul_le_mul_right _ hb'_s.2.2.1).trans
            (by rw [← Nat.mul_pow, h2m_s]))⟩
      dsimp only [nw1e, nw2e, nw3e] at hwopt
      rw [ite_eq_left hw_N.1, ite_eq_left hw_N.2.1, ite_eq_left hw_N.2.2] at hwopt
      exact ⟨hact_pos, b', List.mem_map.mpr ⟨idx, hidx_mem, by simp [hb']⟩, w1, w2, w3,
        hw1l, hw1h, hw2l, hw2h, hw3l, hw3h, hwtri, hwopt⟩
  -- Step 3: split on `isCommit` / `isReset` / normal step.
  by_cases hcom : isCommit
  · have hdecC : (Classical.propDecidable isCommit).decide = true := classical_decide_eq_true hcom
    have hst_eq : quadSimStep x.inst D P k oddStart hk mem0 st =
        { ctrl := c2, best := best1,
          prevBoxes := act1.map fun idx ↦ (diag1 idx).getD (0, 0, 0),
          diagBox := fun _ ↦ none, activeIdxs := [] } := by
      rw [quadSimStep_eq]; exact ite_eq_left hdecC
    have hc2_eq : c2 = { c1 with
        curD := c1.curD + 1, sNext := c1.sNext / 2,
        prevLen := c1.actLen, bIdx := 0, cIdx := 0, actLen := 0 } := by
      dsimp only [c2]; rw [quadNextCtrl_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hcom.2.2.1, hcom.2.2.2⟩]
    rw [hst_eq]
    refine ⟨by simp [hc2_eq, hc1_ct], hbest_le, fun _ ↦ ?_,
      fun w12 w23 w13 v1 v2 v3 hw12' hw23' hw13' hv1 hv2 hv3 htri ↦ ?_⟩
    · have hs_div : c1.sNext / 2 = 2 ^ (D - 1 - (c1.curD + 1)) := by
        rw [hc1_sn, hsNext_eq, show D - 1 - c.curD = (D - 1 - (c1.curD + 1)) + 1 from by omega,
          pow_succ, Nat.mul_div_cancel _ (by decide)]
      have h2s_div : 2 * (c1.sNext / 2) = c.sNext := by
        rw [hs_div, hsNext_eq, show D - 1 - c.curD = (D - 1 - (c1.curD + 1)) + 1 from by omega,
          pow_succ, Nat.mul_comm]
      have hmd1 : 2 ^ (c1.curD + 1) = 2 * m_d := by
        dsimp [m_d]; rw [hc1_cd, pow_succ, Nat.mul_comm]
      refine ⟨by rw [hc2_eq]; exact hcom.2.2.1, by simp [hc2_eq, hs_div],
        by simp only [hc2_eq]; exact hcom.2.2.2,
        by simp [hc2_eq, hc1_al], by simp only [hc2_eq]; exact hcom.2.2.2,
        by simp only [hc2_eq]; exact Nat.two_pow_pos k, by simp [hc2_eq],
        by simp [hc2_eq, hc1_12, hw12], by simp [hc2_eq, hc1_23, hw23],
        by simp [hc2_eq, hc1_13, hw13], fun _ ↦ by simp [hc2_eq], fun b hb ↦ ?_,
        fun i hi j hj hEq ↦ ?_, fun _ b hb ↦ ?_, List.nodup_nil, fun _ h ↦ by simp at h,
        fun _ _ ↦ by simp, fun _ _ _ h ↦ by simp at h, fun _ _ _ _ hlt ↦ by simp [hc2_eq] at hlt⟩
      · obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp hb
        have hlt := hact1_lt idx hidx_mem
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ((hdiag1_iff idx hlt).mpr hidx_mem)
        have hs := hdiag1_sound idx hlt b' hb'
        rw [hb', Option.getD_some]; simp only [hc2_eq, hmd1]
        exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
      · rw [List.length_map] at hi hj
        simp only [List.getElem_map] at hEq
        have hi_lt := hact1_lt _ (List.getElem_mem hi)
        have hj_lt := hact1_lt _ (List.getElem_mem hj)
        obtain ⟨bi, hbi⟩ :=
          Option.isSome_iff_exists.mp ((hdiag1_iff _ hi_lt).mpr (List.getElem_mem hi))
        obtain ⟨bj, hbj⟩ :=
          Option.isSome_iff_exists.mp ((hdiag1_iff _ hj_lt).mpr (List.getElem_mem hj))
        rw [hbi, hbj, Option.getD_some, Option.getD_some] at hEq
        have hsi := hdiag1_sound _ hi_lt bi hbi; have hsj := hdiag1_sound _ hj_lt bj hbj
        have hbi_N : bi.1 < N1 ∧ bi.2.1 < N2 ∧ bi.2.2 < N3 :=
          ⟨lt_of_lt_of_le hsi.1 (h2m_pow_le a1), lt_of_lt_of_le hsi.2.1 (h2m_pow_le a2),
           lt_of_lt_of_le hsi.2.2.1 (h2m_pow_le a3)⟩
        have hbj_N : bj.1 < N1 ∧ bj.2.1 < N2 ∧ bj.2.2 < N3 :=
          ⟨lt_of_lt_of_le hsj.1 (h2m_pow_le a1), lt_of_lt_of_le hsj.2.1 (h2m_pow_le a2),
           lt_of_lt_of_le hsj.2.2.1 (h2m_pow_le a3)⟩
        have hidx_eq : act1[i] = act1[j] := by
          rw [← hsi.2.2.2.1, ← hsj.2.2.2.1]; exact (quadDiagIdx_eq_iff hbi_N hbj_N).mpr hEq
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hact1_nd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hidx_eq)
      · obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp hb
        have hlt := hact1_lt idx hidx_mem
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ((hdiag1_iff idx hlt).mpr hidx_mem)
        rw [hb', Option.getD_some]; simp only [hc2_eq, hc1_12, hc1_23, hc1_13, h2s_div]
        exact (hdiag1_sound idx hlt b' hb').2.2.2.2
    · rcases hinv.complete_inv w12 w23 w13 v1 v2 v3 hw12' hw23' hw13' hv1 hv2 hv3 htri with
          ⟨_, hlt⟩ | ⟨_, rfl, rfl, rfl, hprev_opt⟩ | hbeat
      · exact Or.inl ⟨by simp [hc2_eq, hc1_ct], by simpa [hc2_eq, hc1_12, hc1_23, hc1_13] using hlt⟩
      · have hres := hlevel_end hcom.1 hcom.2.1 v1 v2 v3 hprev_opt
        rw [ite_eq_right (by omega)] at hres
        have h2s_div : 2 * c2.sNext = c.sNext := by
          rw [hc2_eq]; dsimp only
          rw [hc1_sn, hsNext_eq, show D - 1 - c.curD = (D - 1 - (c.curD + 1)) + 1 from by omega,
            pow_succ, Nat.mul_div_cancel _ (by decide), Nat.mul_comm]
        refine Or.inr (Or.inl ⟨by rw [hc2_eq]; exact hc1_ct, by rw [hc2_eq]; exact hc1_12,
          by rw [hc2_eq]; exact hc1_23, by rw [hc2_eq]; exact hc1_13, ?_⟩)
        simpa [h2s_div] using hres.2
      · exact Or.inr (Or.inr (hbeat.trans hbest_mono))
  · by_cases hres : isReset
    · have hdecC : (Classical.propDecidable isCommit).decide = false :=
        classical_decide_eq_false hcom
      have hdecR : (Classical.propDecidable isReset).decide = true := classical_decide_eq_true hres
      have hst_eq : quadSimStep x.inst D P k oddStart hk mem0 st =
          { ctrl := c2, best := best1, prevBoxes := [(0, 0, 0)],
            diagBox := fun _ ↦ none, activeIdxs := [] } := by
        change (if (Classical.propDecidable isCommit).decide = true then _
          else if (Classical.propDecidable isReset).decide = true then _ else _) = _
        simp only [hdecC, hdecR, Bool.false_eq_true, ↓reduceIte]; rfl
      have htr := quadTripleRank_next_eq hw12 hw23 hw13
      have hc2_cases : c2 =
          if c.w13 < quadW13Max F k then
            { c1 with
              curD := 0, sNext := P / 2, w13 := c.w13 + 1,
              prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 }
          else if c.w23 < quadW23Max F k then
            { c1 with
              curD := 0, sNext := P / 2, w23 := c.w23 + 1, w13 := 0,
              prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 }
          else if c.w12 < quadW12Max F k then
            { c1 with
              curD := 0, sNext := P / 2, w12 := c.w12 + 1, w23 := 0, w13 := 0,
              prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 }
          else { c1 with bIdx := c1.bIdx + 1, cIdx := 0, cont := 0 } := by
        dsimp only [c2]; rw [quadNextCtrl_eq]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hres.2.2,
          hc1_12, hc1_23, hc1_13]
      have hs0 : P / 2 = 2 ^ (D - 1) := by
        conv_lhs =>
          rw [hP_eq, show D = (D - 1) + 1 from by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]
      have h2s0 : 2 * (P / 2) = P := by
        rw [hs0]; conv_rhs => rw [hP_eq, show D = (D - 1) + 1 from by omega, pow_succ]
        ring
      rw [hst_eq]
      refine ⟨by rw [hc2_cases]; split_ifs <;> simp [hc1_ct], hbest_le, fun hct2 ↦ ?_,
        fun w12 w23 w13 v1 v2 v3 hw12' hw23' hw13' hv1 hv2 hv3 htri ↦ ?_⟩
      · have hroot : c2.curD = 0 ∧ c2.sNext = P / 2 ∧ c2.prevLen = 1 ∧ c2.bIdx = 0 ∧
            c2.cIdx = 0 ∧ c2.actLen = 0 ∧ c2.w12 ≤ quadW12Max F k ∧ c2.w23 ≤ quadW23Max F k ∧
            c2.w13 ≤ quadW13Max F k := by
          by_cases h13 : c.w13 < quadW13Max F k
          · rw [hc2_cases, ite_eq_left h13]; dsimp only
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [hc1_12]; exact hw12,
              by rw [hc1_23]; exact hw23, by omega⟩
          · by_cases h23 : c.w23 < quadW23Max F k
            · rw [hc2_cases, ite_eq_right h13, ite_eq_left h23]; dsimp only
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [hc1_12]; exact hw12, by omega,
                Nat.zero_le _⟩
            · by_cases h12 : c.w12 < quadW12Max F k
              · rw [hc2_cases, ite_eq_right h13, ite_eq_right h23, ite_eq_left h12]; dsimp only
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, Nat.zero_le _, Nat.zero_le _⟩
              · rw [hc2_cases, ite_eq_right h13, ite_eq_right h23, ite_eq_right h12] at hct2
                dsimp only at hct2; exact absurd hct2 (by decide)
        refine ⟨by rw [hroot.1]; omega, by rw [hroot.1, hroot.2.1, Nat.sub_zero, hs0],
          by rw [hroot.2.2.1], by simp [hroot.2.2.1],
          by rw [hroot.2.2.2.1, hroot.2.2.1]; omega,
          by rw [hroot.2.2.2.2.1]; exact Nat.two_pow_pos k,
          by simp [hroot.2.2.2.2.2.1], hroot.2.2.2.2.2.2.1, hroot.2.2.2.2.2.2.2.1,
          hroot.2.2.2.2.2.2.2.2, fun _ ↦ hroot.2.2.2.2.2.1,
          fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; simp,
          fun i hi j hj _ ↦ by simp at hi hj; omega, fun h ↦ absurd h (by rw [hroot.1]; omega),
          List.nodup_nil, fun _ h ↦ by simp at h, fun _ _ ↦ by simp, fun _ _ _ h ↦ by simp at h,
          fun _ _ _ _ hlt ↦ by rw [hroot.2.2.2.1, hroot.2.2.2.2.1] at hlt; omega⟩
      · rcases hinv.complete_inv w12 w23 w13 v1 v2 v3 hw12' hw23' hw13' hv1 hv2 hv3 htri with
            ⟨_, hlt⟩ | ⟨_, rfl, rfl, rfl, hprev_opt⟩ | hbeat
        · have hnext_tri : c2.cont = 1 ∧ c2.sNext = P / 2 ∧
              c2.w23 ≤ quadW23Max F k ∧ c2.w13 ≤ quadW13Max F k ∧
              quadTripleRank F k c2.w12 c2.w23 c2.w13 =
                quadTripleRank F k c.w12 c.w23 c.w13 + 1 := by
            by_cases h13 : c.w13 < quadW13Max F k
            · rw [hc2_cases, ite_eq_left h13]; dsimp only; rw [hc1_12, hc1_23]
              exact ⟨hc1_ct, rfl, hw23, by omega, htr.1 h13⟩
            · by_cases h23 : c.w23 < quadW23Max F k
              · rw [hc2_cases, ite_eq_right h13, ite_eq_left h23]; dsimp only; rw [hc1_12]
                exact ⟨hc1_ct, rfl, by omega, Nat.zero_le _, htr.2.1 h13 h23⟩
              · by_cases h12 : c.w12 < quadW12Max F k
                · rw [hc2_cases, ite_eq_right h13, ite_eq_right h23, ite_eq_left h12]; dsimp only
                  exact ⟨hc1_ct, rfl, Nat.zero_le _, Nat.zero_le _, htr.2.2.1 h13 h23 h12⟩
                · exfalso
                  have e12 : c.w12 = quadW12Max F k := by omega
                  have e23 : c.w23 = quadW23Max F k := by omega
                  have e13 : c.w13 = quadW13Max F k := by omega
                  have hmax : quadTripleRank F k c.w12 c.w23 c.w13 + 1 = quadNumTriples F k := by
                    rw [quadTripleRank_eq, quadNumTriples_eq, e12, e23, e13]; ring
                  have hlt' := (quadTripleRank_next_eq hw12' hw23' hw13').2.2.2
                  change quadTripleRank F k c.w12 c.w23 c.w13 < _ at hlt
                  rw [quadNumTriples_eq] at hmax; omega
          obtain ⟨hct2, hs2, hw23_2, hw13_2, hrank⟩ := hnext_tri
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq'
          · exact Or.inl ⟨hct2, by rw [hrank]; exact hlt'⟩
          · have htri_eq : c2.w12 = w12 ∧ c2.w23 = w23 ∧ c2.w13 = w13 :=
              quadTripleRank_inj hw23_2 hw13_2 hw23' hw13' (hrank.trans heq')
            refine Or.inr (Or.inl ⟨hct2, htri_eq.1, htri_eq.2.1, htri_eq.2.2, (0, 0, 0),
              by simp, v1, v2, v3, ?_⟩)
            rw [hs2, h2s0]
            exact ⟨by simp, by simpa using hv1, by simp, by simpa using hv2,
              by simp, by simpa using hv3, htri, le_rfl⟩
        · have hres_l := hlevel_end hres.1 hres.2.1 v1 v2 v3 hprev_opt
          by_cases hleaf : c.curD + 1 = D
          · rw [ite_eq_left hleaf] at hres_l; exact Or.inr (Or.inr hres_l)
          · rw [ite_eq_right hleaf] at hres_l
            exact absurd ⟨by omega, hres_l.1⟩ hres.2.2
        · exact Or.inr (Or.inr (hbeat.trans hbest_mono))
    · have hdecC : (Classical.propDecidable isCommit).decide = false :=
        classical_decide_eq_false hcom
      have hdecR : (Classical.propDecidable isReset).decide = false :=
        classical_decide_eq_false hres
      have hst_eq : quadSimStep x.inst D P k oddStart hk mem0 st =
          { ctrl := c2, best := best1, prevBoxes := st.prevBoxes,
            diagBox := diag1, activeIdxs := act1 } := by
        change (if (Classical.propDecidable isCommit).decide = true then _
          else if (Classical.propDecidable isReset).decide = true then _ else _) = _
        simp only [hdecC, hdecR, Bool.false_eq_true, ↓reduceIte]; rfl
      have hnot_end : c1.cIdx + 1 < 2 ^ k ∨ (c1.cIdx + 1 = 2 ^ k ∧ c1.bIdx + 1 < c1.prevLen) := by
        by_cases h1 : c1.cIdx + 1 < 2 ^ k
        · exact Or.inl h1
        · have e1 : c1.cIdx + 1 = 2 ^ k := by omega
          by_cases h2 : c1.bIdx + 1 < c1.prevLen
          · exact Or.inr ⟨e1, h2⟩
          · exfalso
            have e2 : c1.bIdx + 1 = c1.prevLen := by omega
            by_cases h3 : c1.curD + 1 < D ∧ 0 < c1.actLen
            · exact hcom ⟨e1, e2, h3.1, h3.2⟩
            · exact hres ⟨e1, e2, h3⟩
      have hc2_pres : c2.cont = 1 ∧ c2.curD = c.curD ∧ c2.sNext = c.sNext ∧
          c2.w12 = c.w12 ∧ c2.w23 = c.w23 ∧ c2.w13 = c.w13 ∧
          c2.prevLen = c.prevLen ∧ c2.actLen = c1.actLen ∧
          c2.bIdx < c.prevLen ∧ c2.cIdx < 2 ^ k ∧
          ∀ j c', c' < 2 ^ k → (j < c2.bIdx ∨ (j = c2.bIdx ∧ c' < c2.cIdx)) →
            (j < c.bIdx ∨ (j = c.bIdx ∧ c' ≤ c.cIdx)) := by
        dsimp only [c2]; rw [quadNextCtrl_eq]
        rcases hnot_end with h1 | ⟨e1, h2⟩
        · rw [ite_eq_left h1]; dsimp only
          exact ⟨hc1_ct, hc1_cd, hc1_sn, hc1_12, hc1_23, hc1_13, hc1_pl, rfl,
            by rw [hc1_bi]; exact hbi_lt, h1, fun j c' _ h ↦ by
              rcases h with h | ⟨rfl, h⟩
              · exact Or.inl (by rw [hc1_bi] at h; exact h)
              · exact Or.inr ⟨hc1_bi, by rw [hc1_ci] at h; omega⟩⟩
        · rw [ite_eq_right (by omega), ite_eq_left h2]; dsimp only
          exact ⟨hc1_ct, hc1_cd, hc1_sn, hc1_12, hc1_23, hc1_13, hc1_pl, rfl,
            by rw [← hc1_pl]; exact h2, Nat.two_pow_pos k, fun j c' hc' h ↦ by
              rcases h with h | ⟨_, h⟩
              · by_cases hje : j = c.bIdx
                · exact Or.inr ⟨hje, by rw [hc1_ci] at e1; omega⟩
                · exact Or.inl (by rw [hc1_bi] at h; omega)
              · omega⟩
      rw [hst_eq]
      refine ⟨by rw [hc2_pres.1], hbest_le, fun _ ↦ ?_,
        fun w12 w23 w13 v1 v2 v3 hw12' hw23' hw13' hv1 hv2 hv3 htri ↦ ?_⟩
      · refine ⟨by rw [hc2_pres.2.1]; exact hcurD,
          by rw [hc2_pres.2.1, hc2_pres.2.2.1]; exact hsNext_eq,
          by rw [hc2_pres.2.2.2.2.2.2.1]; exact hpl1,
          by rw [hc2_pres.2.2.2.2.2.2.1]; exact hlen_prev,
          by rw [hc2_pres.2.2.2.2.2.2.1]; exact hc2_pres.2.2.2.2.2.2.2.2.1,
          hc2_pres.2.2.2.2.2.2.2.2.2.1,
          by rw [hc2_pres.2.2.2.2.2.2.2.1]; exact hc1_al,
          by rw [hc2_pres.2.2.2.1]; exact hw12, by rw [hc2_pres.2.2.2.2.1]; exact hw23,
          by rw [hc2_pres.2.2.2.2.2.1]; exact hw13,
          fun h ↦ by
            rw [hc2_pres.2.2.2.2.2.2.2.1]
            exact hc1_leaf0 (by rw [← hc2_pres.2.1]; exact h),
          by rw [hc2_pres.2.1]; exact hprev_grid, hprev_inj,
          by rw [hc2_pres.2.1, hc2_pres.2.2.1, hc2_pres.2.2.2.1, hc2_pres.2.2.2.2.1,
              hc2_pres.2.2.2.2.2.1]; exact hprev_tri,
          hact1_nd, hact1_lt, hdiag1_iff,
          by rw [hc2_pres.2.1, hc2_pres.2.2.1, hc2_pres.2.2.2.1, hc2_pres.2.2.2.2.1,
              hc2_pres.2.2.2.2.2.1]; exact hdiag1_sound,
          fun j hj c' hc' hord ↦ by
            rw [hc2_pres.2.1, hc2_pres.2.2.1, hc2_pres.2.2.2.1, hc2_pres.2.2.2.2.1,
              hc2_pres.2.2.2.2.2.1]
            exact hcov1 j hj c' hc' (hc2_pres.2.2.2.2.2.2.2.2.2.2 j c' hc' hord)⟩
      · rcases hinv.complete_inv w12 w23 w13 v1 v2 v3 hw12' hw23' hw13' hv1 hv2 hv3 htri with
            ⟨_, hlt⟩ | ⟨_, h12, h23, h13, hprev_opt⟩ | hbeat
        · exact Or.inl ⟨hc2_pres.1, by
            rw [hc2_pres.2.2.2.1, hc2_pres.2.2.2.2.1, hc2_pres.2.2.2.2.2.1]; exact hlt⟩
        · exact Or.inr (Or.inl ⟨hc2_pres.1, hc2_pres.2.2.2.1.trans h12,
            hc2_pres.2.2.2.2.1.trans h23, hc2_pres.2.2.2.2.2.1.trans h13, by
              rw [hc2_pres.2.2.1]; exact hprev_opt⟩)
        · exact Or.inr (Or.inr (hbeat.trans hbest_mono))

/-! ### 3. Termination, Exact Optimality, and `O(D * P^{γ'})` Cumulative Work Bound -/

private lemma quadSimStep_ctrl {F : ConstraintFamily} (Φ : CSPInstance F)
    (D P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (st : QuadSim) :
    (quadSimStep Φ D P k oddStart hk mem0 st).ctrl =
      quadNextCtrl F k D P { st.ctrl with
        actLen := quadSimPostActLen Φ D P k oddStart hk mem0 st } := by
  rw [quadSimStep_eq, quadSimPostActLen_eq]
  have h1 : ∀ (p : ℕ × (ℕ → Option Box3) × List ℕ × QuadCtrl),
      (if (Classical.propDecidable (p.2.2.2.cIdx + 1 = 2 ^ k ∧
          p.2.2.2.bIdx + 1 = p.2.2.2.prevLen ∧ p.2.2.2.curD + 1 < D ∧
          0 < p.2.2.2.actLen)).decide = true then
        { ctrl := quadNextCtrl F k D P p.2.2.2, best := p.1,
          prevBoxes := p.2.2.1.map fun idx ↦ (p.2.1 idx).getD (0, 0, 0),
          diagBox := fun _ ↦ none, activeIdxs := [] : QuadSim }
      else if (Classical.propDecidable (p.2.2.2.cIdx + 1 = 2 ^ k ∧
          p.2.2.2.bIdx + 1 = p.2.2.2.prevLen ∧
          ¬(p.2.2.2.curD + 1 < D ∧ 0 < p.2.2.2.actLen))).decide = true then
        { ctrl := quadNextCtrl F k D P p.2.2.2, best := p.1, prevBoxes := [(0, 0, 0)],
          diagBox := fun _ ↦ none, activeIdxs := [] }
      else
        { ctrl := quadNextCtrl F k D P p.2.2.2, best := p.1, prevBoxes := st.prevBoxes,
          diagBox := p.2.1, activeIdxs := p.2.2.1 }).ctrl = quadNextCtrl F k D P p.2.2.2 := by
    intro p; split_ifs <;> rfl
  rw [h1]; congr 1
  split_ifs
  · rfl
  · dsimp only
    cases st.diagBox _ with
    | none => rfl
    | some old => dsimp only; split_ifs <;> rfl
  · rfl

/-- Termination and exact optimality of `quadSimRun`: there exists a unique halting iteration `M`
such that `cont = 1` for all `t < M`, `cont = 0` at `t = M`, `QuadSimInv` holds for all `t ≤ M`,
`quadStepKey` is strictly increasing on `0 .. M`, and `(quadSimRun M).best = maxCSPVal k x.inst`. -/
theorem quadSim_terminates_and_optimal {F : ConstraintFamily} {k D P oddStart : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (x : CSPSetInstance F) (mem0 : ℕ → ℕ)
    (hstat : QuadStaticTables x.inst D P k oddStart mem0) :
    let run := quadSimRun x.inst D P k oddStart hk mem0
    ∃ M : ℕ,
      (∀ t ≤ M, QuadSimInv x D P k oddStart hk mem0 (run t)) ∧
      (∀ t < M, (run t).ctrl.cont = 1) ∧
      (run M).ctrl.cont = 0 ∧
      (∀ t < M, quadStepKey F k D P (run t).ctrl < quadStepKey F k D P (run (t + 1)).ctrl) ∧
      (run M).best = maxCSPVal k x.inst := by
  intro run
  have hrun_succ : ∀ t, run (t + 1) = quadSimStep x.inst D P k oddStart hk mem0 (run t) :=
    fun t ↦ Function.iterate_succ_apply' _ t _
  let D_cap := P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
    P ^ quadA1 k * P ^ quadA2 k
  let K_max := quadNumTriples F k * (D * ((D_cap + 1) * 2 ^ k))
  have hstep_key : ∀ t,
      (∀ s ≤ t, QuadSimInv x D P k oddStart hk mem0 (run s)) →
      (run t).ctrl.cont = 1 →
      quadStepKey F k D P (run t).ctrl < quadStepKey F k D P (run (t + 1)).ctrl ∧
      quadStepKey F k D P (run (t + 1)).ctrl ≤ K_max := by
    intro t hall hct
    have hinv := hall t le_rfl
    obtain ⟨hcurD, _, _, _, hbi, hci, _, hw12, hw23, hw13, _⟩ := hinv.active_inv hct
    have hpl_le : (run t).ctrl.prevLen ≤ D_cap := by
      have h1 := prevLen_le_grid_diags hinv hct
      have hmd : 2 ^ (run t).ctrl.curD ≤ P := by
        rw [hstat.dyadic_bounds.2.1]; exact Nat.pow_le_pow_right (by decide) hcurD.le
      have h12 : (2 ^ (run t).ctrl.curD) ^ (quadA1 k + quadA2 k) ≤ P ^ quadA1 k * P ^ quadA2 k := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
      have h23 : (2 ^ (run t).ctrl.curD) ^ (quadA2 k + quadA3 k) ≤ P ^ quadA2 k * P ^ quadA3 k := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
      have h13 : (2 ^ (run t).ctrl.curD) ^ (quadA1 k + quadA3 k) ≤ P ^ quadA1 k * P ^ quadA3 k := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
      dsimp only [D_cap]; omega
    rw [hrun_succ t, quadSimStep_ctrl]
    exact quadStepKey_lt_next ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hct⟩
      hct hcurD hbi hpl_le hci ⟨hw12, hw23, hw13⟩
  -- Show `∃ t, (run t).ctrl.cont = 0` by bounded strict increase of `quadStepKey` (`≤ K_max`).
  have hex_halt : ∃ M, (run M).ctrl.cont = 0 := by
    by_contra hno
    push Not at hno
    have hall : ∀ t, QuadSimInv x D P k oddStart hk mem0 (run t) ∧ (run t).ctrl.cont = 1 := by
      intro t
      induction t with
      | zero =>
        have hi : QuadSimInv x D P k oddStart hk mem0 (run 0) := quadSimInv_init hk x mem0 hstat
        have hc := hi.cont_le; have hne := hno 0
        exact ⟨hi, by omega⟩
      | succ t ih =>
        have hi : QuadSimInv x D P k oddStart hk mem0 (run (t + 1)) := by
          rw [hrun_succ t]; exact quadSimInv_step hk har x mem0 hstat ih.1 ih.2
        have hc := hi.cont_le; have hne := hno (t + 1)
        exact ⟨hi, by omega⟩
    have hmono : ∀ t, t ≤ quadStepKey F k D P (run t).ctrl ∧
        quadStepKey F k D P (run t).ctrl ≤ K_max := by
      intro t
      induction t with
      | zero =>
        refine ⟨Nat.zero_le _, ?_⟩
        have := (hstep_key 0 (fun s hs ↦ (hall s).1) (hall 0).2)
        omega
      | succ t ih =>
        have hs := hstep_key t (fun s _ ↦ (hall s).1) (hall t).2
        exact ⟨by omega, hs.2⟩
    have hbad := hmono (K_max + 1)
    omega
  let M := Nat.find hex_halt
  have hM0 : (run M).ctrl.cont = 0 := Nat.find_spec hex_halt
  have hM_lt : ∀ t < M, (run t).ctrl.cont = 1 := fun t ht ↦ by
    have hne : (run t).ctrl.cont ≠ 0 := Nat.find_min hex_halt ht
    have hinv : QuadSimInv x D P k oddStart hk mem0 (run t) := by
      induction t with
      | zero => exact quadSimInv_init hk x mem0 hstat
      | succ s ih =>
        have hlt_s : s < M := Nat.lt_of_succ_lt ht
        have hs_ne : (run s).ctrl.cont ≠ 0 := Nat.find_min hex_halt hlt_s
        have hs_inv := ih hlt_s hs_ne
        have hs_le := hs_inv.cont_le
        rw [hrun_succ s]; exact quadSimInv_step hk har x mem0 hstat hs_inv (by omega)
    have hle := hinv.cont_le; omega
  have hM_inv : ∀ t ≤ M, QuadSimInv x D P k oddStart hk mem0 (run t) := fun t ht ↦ by
    induction t with
    | zero => exact quadSimInv_init hk x mem0 hstat
    | succ s ih =>
      rw [hrun_succ s]
      exact quadSimInv_step hk har x mem0 hstat (ih (Nat.le_of_succ_le ht))
        (hM_lt s (Nat.lt_of_succ_le ht))
  have hopt : (run M).best = maxCSPVal k x.inst := by
    refine le_antisymm (hM_inv M le_rfl).best_le ?_
    rw [maxCSPVal_eq_sup_powersetCard]
    refine Finset.sup_le fun S hS ↦ ?_
    obtain ⟨t1, t2, t3, hv, htri_eq⟩ := exists_validTriTriple_of_mem_powersetCard hk hS
    obtain ⟨hlt12, hlt23, hlt13, _⟩ := validTriTriple_lt_and_card hk hv
    obtain ⟨v1, hv1, hv1_eq, hc1, hnw1⟩ := hstat.sorted1.complete hstat.dyadic_bounds.2.2.1 t1 hv.1
    obtain ⟨v2, hv2, hv2_eq, hc2, hnw2⟩ :=
      hstat.sorted2.complete hstat.dyadic_bounds.2.2.1 t2 hv.2.1
    obtain ⟨v3, hv3, hv3_eq, hc3, hnw3⟩ :=
      hstat.sorted3.complete hstat.dyadic_bounds.2.2.1 t3 hv.2.2.1
    let w12 := quadCrossWeight x.inst t1 t2
    let w23 := quadCrossWeight x.inst t2 t3
    let w13 := quadCrossWeight x.inst t1 t3
    have hw12 : w12 ≤ quadW12Max F k := (quadCrossWeight_bounds_and_eq har x t1 t2 hlt12).1
    have hw23 : w23 ≤ quadW23Max F k := (quadCrossWeight_bounds_and_eq har x t2 t3 hlt23).1
    have hw13 : w13 ≤ quadW13Max F k := (quadCrossWeight_bounds_and_eq har x t1 t3 hlt13).1
    have hmk_edge : ∀ {ar as : ℕ} {har1 : 1 ≤ ar} {has1 : 1 ≤ as}
        {cR vR cS vS : ℕ → ℕ} {uR uS : ℕ}
        {tR : Fin ar → Fin x.inst.n} {tS : Fin as → Fin x.inst.n},
        vR uR = 1 → vS uS = 1 →
        (∀ i : Fin ar, decodeBaseVec P ar (cR uR) i = (tR i).val) →
        (∀ j : Fin as, decodeBaseVec P as (cS uS) j = (tS j).val) →
        tR ⟨ar - 1, by omega⟩ < tS ⟨0, by omega⟩ →
        quadCrossEdgeInd x.inst P ar as har1 has1 cR vR cS vS (quadCrossWeight x.inst tR tS)
          uR uS = 1 := by
      intro ar as har1 has1 cR vR cS vS uR uS tR tS hvR hvS hcR hcS hlt
      rw [quadCrossEdgeInd_eq_ite]
      rw [ite_eq_left (classical_decide_eq_true ⟨hvR, hvS,
        fun i ↦ by rw [hcR i]; exact (tR i).isLt,
        fun j ↦ by rw [hcS j]; exact (tS j).isLt,
        by simp only [Fin.lt_def, hcR, hcS]; exact hlt, by
          congr 1 <;> (funext i; exact Fin.ext (by simp [hcR, hcS]))⟩)]
    have htri : quadValidTri x.inst P k oddStart hk mem0 w12 w23 w13 v1 v2 v3 :=
      ⟨hmk_edge hv1_eq hv2_eq hc1 hc2 hv.2.2.2.1,
       hmk_edge hv2_eq hv3_eq hc2 hc3 hv.2.2.2.2,
       hmk_edge hv1_eq hv3_eq hc1 hc3 (hlt13 _ _)⟩
    have hcomp := (hM_inv M le_rfl).complete_inv w12 w23 w13 v1 v2 v3 hw12 hw23 hw13
      hv1 hv2 hv3 htri
    rcases hcomp with ⟨h1, _⟩ | ⟨h1, _⟩ | hbeat
    · exact absurd (h1.symm.trans hM0) (by decide)
    · exact absurd (h1.symm.trans hM0) (by decide)
    · have hev_eq := quadTripartite_eval_eq hk har x hv
      rw [htri_eq] at hev_eq
      refine le_trans ?_ hbeat
      rw [quadLeafScore_eq, hnw1, hnw2, hnw3]
      have hre : brutePosCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n) +
          quadNodeWeight x.inst t1 + quadNodeWeight x.inst t2 + quadNodeWeight x.inst t3 +
          w12 + w23 + w13 =
          brutePosCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n) +
          (quadNodeWeight x.inst t1 + quadNodeWeight x.inst t2 + quadNodeWeight x.inst t3) +
          (w12 + w23 + w13) := by omega
      rw [hre, hev_eq]; omega
  exact ⟨M, hM_inv, hM_lt, hM0,
    fun t ht ↦ (hstep_key t (fun s hs ↦ hM_inv s (hs.trans ht.le)) (hM_lt t ht)).1, hopt⟩

/-- Cumulative work bound for Theorem 4.3(2): for any `γ' ≥ quadOmega k`, summing per-iteration
matrix work `s_t^{γ'}` and level-commit cost over all `t < M` gives `O(D * P^{γ'})`. -/
theorem sum_quadSim_work_le {F : ConstraintFamily} {k D P oddStart M : ℕ}
    (hk : 3 ≤ k) (x : CSPSetInstance F) (mem0 : ℕ → ℕ)
    (hstat : QuadStaticTables x.inst D P k oddStart mem0)
    (hinv : ∀ t ≤ M, QuadSimInv x D P k oddStart hk mem0
      (quadSimRun x.inst D P k oddStart hk mem0 t))
    (hct : ∀ t < M, (quadSimRun x.inst D P k oddStart hk mem0 t).ctrl.cont = 1)
    (hstrict : ∀ t < M,
      quadStepKey F k D P (quadSimRun x.inst D P k oddStart hk mem0 t).ctrl <
      quadStepKey F k D P (quadSimRun x.inst D P k oddStart hk mem0 (t + 1)).ctrl)
    {γ' : ℝ} (hγ' : quadOmega k ≤ γ') :
    let run := quadSimRun x.inst D P k oddStart hk mem0
    (∑ t ∈ Finset.range M,
      (((run t).ctrl.sNext : ℝ) ^ γ' +
        (quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) : ℝ) + 1)) ≤
      (12 * (2 ^ k : ℕ) * quadNumTriples F k : ℝ) * (D : ℝ) * (P : ℝ) ^ γ' := by
  intro run
  have hrun_succ : ∀ t, run (t + 1) = quadSimStep x.inst D P k oddStart hk mem0 (run t) :=
    fun t ↦ Function.iterate_succ_apply' _ t _
  obtain ⟨_, hP_eq, _, _⟩ := hstat.dyadic_bounds
  obtain ⟨h2_le, ha12_le, ha23_le, ha13_le, _⟩ := quadOmega_bounds hk
  have hγ'_nn : (0 : ℝ) ≤ γ' := le_trans (by norm_num) (h2_le.trans hγ')
  have hP_pos : (0 : ℝ) < (P : ℝ) := by rw [hP_eq]; positivity
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by rw [hP_eq]; exact_mod_cast Nat.one_le_two_pow
  -- Strictly increasing `quadStepKey` implies `t ↦ (tripleRank, curD, bIdx, cIdx)` is injective!
  have hkey_mono : ∀ {t₁ t₂}, t₁ < t₂ → t₂ ≤ M →
      quadStepKey F k D P (run t₁).ctrl < quadStepKey F k D P (run t₂).ctrl := by
    intro t₁ t₂ hlt hle
    induction t₂ with
    | zero => omega
    | succ s ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
      · exact lt_trans (ih hlt' (Nat.le_of_succ_le hle)) (hstrict s (Nat.lt_of_succ_le hle))
      · rw [heq]; exact hstrict s (Nat.lt_of_succ_le hle)
  have hkey_inj : ∀ {t₁ t₂}, t₁ < M → t₂ < M →
      quadStepKey F k D P (run t₁).ctrl = quadStepKey F k D P (run t₂).ctrl → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 hEq
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · exact absurd hEq (ne_of_lt (hkey_mono h h2.le))
    · exact h
    · exact absurd hEq.symm (ne_of_lt (hkey_mono h h1.le))
  -- Group `t ∈ range M` by bucket `g(t) = (tripleRank(t), curD(t)) ∈ range (numTriples) ×ˢ range
  -- D`.
  let g (t : ℕ) : ℕ × ℕ :=
    (quadTripleRank F k (run t).ctrl.w12 (run t).ctrl.w23 (run t).ctrl.w13, (run t).ctrl.curD)
  let Buckets := Finset.range (quadNumTriples F k) ×ˢ Finset.range D
  have hmaps : ∀ t ∈ Finset.range M, g t ∈ Buckets := fun t ht ↦ by
    have htM := Finset.mem_range.mp ht
    obtain ⟨hcd, _, _, _, _, _, _, hw12, hw23, hw13, _⟩ := (hinv t htM.le).active_inv (hct t htM)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (quadTripleRank_next_eq hw12 hw23 hw13).2.2.2,
       Finset.mem_range.mpr hcd⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hbucket_le : ∀ b ∈ Buckets,
      (∑ t ∈ (Finset.range M).filter (fun t ↦ g t = b),
        (((run t).ctrl.sNext : ℝ) ^ γ' +
          (quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) : ℝ) + 1)) ≤
        (12 * (2 ^ k : ℕ) : ℝ) * (P : ℝ) ^ γ' := by
    intro ⟨tr, d⟩ hb
    have hd : d < D := Finset.mem_range.mp (Finset.mem_product.mp hb).2
    let m_d := 2 ^ d
    let s_d := 2 ^ (D - 1 - d)
    have hms_le : m_d * s_d ≤ P := by
      dsimp only [m_d, s_d]; rw [← Nat.pow_add, hP_eq]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    let M_grid := m_d ^ (quadA2 k + quadA3 k) + m_d ^ (quadA1 k + quadA3 k) +
      m_d ^ (quadA1 k + quadA2 k)
    let Fib := (Finset.range M).filter (fun t ↦ g t = (tr, d))
    -- Cardinality of `Fib`: `t ↦ (bIdx, cIdx)` is injective into `[0, M_grid) × [0, 2^k)`.
    have hfib_card : Fib.card ≤ M_grid * 2 ^ k := by
      let tag (t : ℕ) : ℕ × ℕ := ((run t).ctrl.bIdx, (run t).ctrl.cIdx)
      have hmaps_tag : ∀ t ∈ Fib, tag t ∈ Finset.range M_grid ×ˢ Finset.range (2 ^ k) := by
        intro t ht
        have htM := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have hgt := (Finset.mem_filter.mp ht).2
        have hd_eq : (run t).ctrl.curD = d := congrArg Prod.snd hgt
        obtain ⟨_, _, _, _, hbi, hci, _⟩ := (hinv t htM.le).active_inv (hct t htM)
        have hpl := prevLen_le_grid_diags (hinv t htM.le) (hct t htM)
        rw [hd_eq] at hpl
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hbi hpl),
          Finset.mem_range.mpr hci⟩
      have hinj_tag : Set.InjOn tag Fib := fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have h1M := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
        have h2M := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
        have hg1 := (Finset.mem_filter.mp ht₁).2
        have hg2 := (Finset.mem_filter.mp ht₂).2
        have htr_eq : quadTripleRank F k (run t₁).ctrl.w12 (run t₁).ctrl.w23 (run t₁).ctrl.w13 =
            quadTripleRank F k (run t₂).ctrl.w12 (run t₂).ctrl.w23 (run t₂).ctrl.w13 :=
          (congrArg Prod.fst hg1).trans (congrArg Prod.fst hg2).symm
        have hd_eq : (run t₁).ctrl.curD = (run t₂).ctrl.curD :=
          (congrArg Prod.snd hg1).trans (congrArg Prod.snd hg2).symm
        have hbi_eq : (run t₁).ctrl.bIdx = (run t₂).ctrl.bIdx := congrArg Prod.fst heq
        have hci_eq : (run t₁).ctrl.cIdx = (run t₂).ctrl.cIdx := congrArg Prod.snd heq
        have hct1 : (run t₁).ctrl.cont = 1 := hct t₁ h1M
        have hct2 : (run t₂).ctrl.cont = 1 := hct t₂ h2M
        exact hkey_inj h1M h2M (by
          rw [quadStepKey_of_cont_ne_zero F k D P (by omega),
            quadStepKey_of_cont_ne_zero F k D P (by omega), htr_eq, hd_eq, hbi_eq, hci_eq])
      calc Fib.card = (Fib.image tag).card := (Finset.card_image_of_injOn hinj_tag).symm
        _ ≤ (Finset.range M_grid ×ˢ Finset.range (2 ^ k)).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hmaps_tag)
        _ = M_grid * 2 ^ k := by simp
    -- Bound commit cost: at most ONE `t ∈ Fib` has nonzero `quadSimCommitCost`, and its value is
    -- `≤ (2 * m_d)^{a2+a3} + (2 * m_d)^{a1+a3} + (2 * m_d)^{a1+a2} ≤ 3 * 2^k * P^{γ'}`.
    have hcom_le_one : ∀ t ∈ Fib, ∀ t' ∈ Fib,
        quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) ≠ 0 →
        quadSimCommitCost x.inst D P k oddStart hk mem0 (run t') ≠ 0 → t = t' := by
      intro t ht t' ht' hnz hnz'
      have htM := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have ht'M := Finset.mem_range.mp (Finset.mem_filter.mp ht').1
      have hgt := (Finset.mem_filter.mp ht).2
      have hgt' := (Finset.mem_filter.mp ht').2
      -- If `t < t'`, then `t + 1 ≤ t'` has `curD = d + 1` or higher tripleRank, contradicting
      -- `g t' = (tr, d)`.
      have hnot_lt : ∀ a b, a ∈ Fib → b ∈ Fib →
          quadSimCommitCost x.inst D P k oddStart hk mem0 (run a) ≠ 0 → ¬a < b := by
        intro a b ha hb hca hlt
        have haM := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hbM := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have hga := (Finset.mem_filter.mp ha).2
        have hgb := (Finset.mem_filter.mp hb).2
        rw [quadSimCommitCost_eq] at hca
        split_ifs at hca with hc_cond
        · -- `run (a + 1)` has `curD = d + 1` and same tripleRank, so `quadStepKey (a + 1)` is
          -- `tr * K_tri + (d + 1) * K_lvl > quadStepKey b`!
          have hkey_le : quadStepKey F k D P (run (a + 1)).ctrl ≤
              quadStepKey F k D P (run b).ctrl := by
            rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | rfl
            · exact (hkey_mono hlt' hbM.le).le
            · exact le_rfl
          let D_cap := P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
            P ^ quadA1 k * P ^ quadA2 k
          let K_lvl := (D_cap + 1) * 2 ^ k
          let K_tri := D * K_lvl
          have ha1_key : quadStepKey F k D P (run (a + 1)).ctrl =
              tr * K_tri + (d + 1) * K_lvl := by
            have hrun1 : (run (a + 1)).ctrl =
                { (run a).ctrl with
                  curD := (run a).ctrl.curD + 1, sNext := (run a).ctrl.sNext / 2,
                  prevLen := quadSimPostActLen x.inst D P k oddStart hk mem0 (run a),
                  bIdx := 0, cIdx := 0, actLen := 0 } := by
              rw [hrun_succ a, quadSimStep_ctrl, quadNextCtrl_eq]
              dsimp only
              rw [ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_left ⟨hc_cond.2.2.1, hc_cond.2.2.2⟩]
            rw [hrun1]
            have ha_tr : quadTripleRank F k (run a).ctrl.w12 (run a).ctrl.w23 (run a).ctrl.w13 =
                tr := congrArg Prod.fst hga
            have ha_d : (run a).ctrl.curD = d := congrArg Prod.snd hga
            have ha_ct : (run a).ctrl.cont = 1 := hct a haM
            rw [quadStepKey_of_cont_ne_zero F k D P (by dsimp only; omega)]
            simp only [ha_tr, ha_d, zero_mul, add_zero, K_tri, K_lvl, D_cap]
          have hb_key_lt : quadStepKey F k D P (run b).ctrl < tr * K_tri + (d + 1) * K_lvl := by
            obtain ⟨_, _, _, _, hbi_b, hci_b, _⟩ := (hinv b hbM.le).active_inv (hct b hbM)
            change (run b).ctrl.bIdx < (run b).ctrl.prevLen at hbi_b
            change (run b).ctrl.cIdx < 2 ^ k at hci_b
            have hpl_b : (run b).ctrl.prevLen ≤
                (2 ^ (run b).ctrl.curD) ^ (quadA2 k + quadA3 k) +
                (2 ^ (run b).ctrl.curD) ^ (quadA1 k + quadA3 k) +
                (2 ^ (run b).ctrl.curD) ^ (quadA1 k + quadA2 k) :=
              prevLen_le_grid_diags (hinv b hbM.le) (hct b hbM)
            have hb_tr : quadTripleRank F k (run b).ctrl.w12 (run b).ctrl.w23 (run b).ctrl.w13 =
                tr := congrArg Prod.fst hgb
            have hb_d : (run b).ctrl.curD = d := congrArg Prod.snd hgb
            have hb_ct : (run b).ctrl.cont = 1 := hct b hbM
            have hmd_b : 2 ^ (run b).ctrl.curD ≤ P := by
              rw [hstat.dyadic_bounds.2.1, hb_d]
              exact Nat.pow_le_pow_right (by decide) hd.le
            have hpl_dc : (run b).ctrl.prevLen ≤ D_cap := by
              have h12 : (2 ^ (run b).ctrl.curD) ^ (quadA1 k + quadA2 k) ≤
                P ^ quadA1 k * P ^ quadA2 k := by
                rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd_b _
              have h23 : (2 ^ (run b).ctrl.curD) ^ (quadA2 k + quadA3 k) ≤
                P ^ quadA2 k * P ^ quadA3 k := by
                rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd_b _
              have h13 : (2 ^ (run b).ctrl.curD) ^ (quadA1 k + quadA3 k) ≤
                P ^ quadA1 k * P ^ quadA3 k := by
                rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd_b _
              dsimp only [D_cap]; omega
            have hcell : (run b).ctrl.bIdx * 2 ^ k + (run b).ctrl.cIdx < K_lvl := by
              have : (run b).ctrl.bIdx * 2 ^ k + (run b).ctrl.cIdx <
                  ((run b).ctrl.bIdx + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]; omega
              exact this.trans_le (Nat.mul_le_mul_right _ (by omega))
            rw [quadStepKey_of_cont_ne_zero F k D P (by omega)]
            simp only [hb_tr, hb_d]
            change tr * K_tri + d * K_lvl + (run b).ctrl.bIdx * 2 ^ k + (run b).ctrl.cIdx < _
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        · exact absurd rfl hca
      rcases lt_trichotomy t t' with h | h | h
      · exact absurd h (hnot_lt t t' ht ht' hnz)
      · exact h
      · exact absurd h (hnot_lt t' t ht' ht hnz')
    -- Bound any single commit cost in `Fib` by `3 * 2^k * P^{γ'}`:
    have hcom_val : ∀ t ∈ Fib,
        (quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) : ℝ) ≤
          (3 * (2 ^ k : ℕ) : ℝ) * (P : ℝ) ^ γ' := by
      intro t ht
      have htM := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have hgt := (Finset.mem_filter.mp ht).2
      rw [quadSimCommitCost_eq]
      split_ifs with hc_cond
      · -- `postActLen ≤ (run (t + 1)).ctrl.prevLen ≤ (2 * m_d)^{a2+a3} + ... ≤ 3 * P^{γ'}`
        have ht1_inv := hinv (t + 1) htM
        have hrun1_pl : (run (t + 1)).ctrl.prevLen =
            quadSimPostActLen x.inst D P k oddStart hk mem0 (run t) ∧
            (run (t + 1)).ctrl.curD = d + 1 ∧ (run (t + 1)).ctrl.cont = 1 := by
          have hd_eq : (run t).ctrl.curD = d := congrArg Prod.snd hgt
          rw [hrun_succ t, quadSimStep_ctrl, quadNextCtrl_eq]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left ⟨hc_cond.2.2.1, hc_cond.2.2.2⟩]
          exact ⟨rfl, by simp [hd_eq], hct t htM⟩
        have hpl1 := prevLen_le_grid_diags ht1_inv hrun1_pl.2.2
        rw [hrun1_pl.1, hrun1_pl.2.1] at hpl1
        have h2d1 : 2 ^ (d + 1) ≤ P := by
          rw [hP_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hpair : ∀ a : ℕ, (a : ℝ) ≤ γ' → ((2 ^ (d + 1) : ℕ) : ℝ) ^ a ≤ (P : ℝ) ^ γ' := by
          intro a ha
          calc ((2 ^ (d + 1) : ℕ) : ℝ) ^ a ≤ (P : ℝ) ^ a := by gcongr
            _ = (P : ℝ) ^ (a : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (P : ℝ) ^ γ' := Real.rpow_le_rpow_of_exponent_le hP_ge1 ha
        have hnat_cast :
            ((quadSimPostActLen x.inst D P k oddStart hk mem0 (run t) : ℕ) : ℝ) ≤
              ((2 ^ (d + 1) : ℕ) : ℝ) ^ (quadA2 k + quadA3 k) +
              ((2 ^ (d + 1) : ℕ) : ℝ) ^ (quadA1 k + quadA3 k) +
              ((2 ^ (d + 1) : ℕ) : ℝ) ^ (quadA1 k + quadA2 k) := by exact_mod_cast hpl1
        have h3P : ((quadSimPostActLen x.inst D P k oddStart hk mem0 (run t) : ℕ) : ℝ) ≤
            3 * (P : ℝ) ^ γ' := by
          have p1 := hpair (quadA2 k + quadA3 k) (by push_cast; linarith)
          have p2 := hpair (quadA1 k + quadA3 k) (by push_cast; linarith)
          have p3 := hpair (quadA1 k + quadA2 k) (by push_cast; linarith)
          linarith
        have h2k_ge1 : (1 : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast Nat.one_le_two_pow
        have hPr_nn : (0 : ℝ) ≤ (P : ℝ) ^ γ' := by positivity
        nlinarith
      · simp only [Nat.cast_zero]; positivity
    -- Bound the sum of `sNext^{γ'} + 1` over `Fib` by `6 * 2^k * P^{γ'}` and commit sum by
    -- `3 * 2^k * P^{γ'}`:
    have hsum_split :
        (∑ t ∈ Fib, (((run t).ctrl.sNext : ℝ) ^ γ' +
          (quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) : ℝ) + 1)) =
        (∑ t ∈ Fib, (((run t).ctrl.sNext : ℝ) ^ γ' + 1)) +
        (∑ t ∈ Fib, (quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) : ℝ)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_split]
    have hsum_s : (∑ t ∈ Fib, (((run t).ctrl.sNext : ℝ) ^ γ' + 1)) ≤
        (6 * (2 ^ k : ℕ) : ℝ) * (P : ℝ) ^ γ' := by
      have hterm : ∀ t ∈ Fib, (((run t).ctrl.sNext : ℝ) ^ γ' + 1) ≤ 2 * (s_d : ℝ) ^ γ' := by
        intro t ht
        have htM := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have hgt := (Finset.mem_filter.mp ht).2
        have hsn := (hinv t htM.le).active_inv (hct t htM)
        have ht_d : (run t).ctrl.curD = d := congrArg Prod.snd hgt
        have hsn_eq : (run t).ctrl.sNext = s_d := by
          have hsn21 : (run t).ctrl.sNext = 2 ^ (D - 1 - (run t).ctrl.curD) := hsn.2.1
          rw [hsn21, ht_d]
        rw [hsn_eq]
        have hs_ge1 : (1 : ℝ) ≤ (s_d : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        have hs_pow : (1 : ℝ) ≤ (s_d : ℝ) ^ γ' := Real.one_le_rpow hs_ge1 hγ'_nn
        linarith
      have hcard_mul : (M_grid : ℝ) * (s_d : ℝ) ^ γ' ≤ 3 * (P : ℝ) ^ γ' := by
        have hm_ge1 : (1 : ℝ) ≤ (m_d : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        have hs_nn : (0 : ℝ) ≤ (s_d : ℝ) := by positivity
        have hpair : ∀ a : ℕ, (a : ℝ) ≤ γ' →
            ((m_d : ℝ) ^ a) * (s_d : ℝ) ^ γ' ≤ (P : ℝ) ^ γ' := fun a ha ↦ by
          calc (m_d : ℝ) ^ a * (s_d : ℝ) ^ γ'
              = (m_d : ℝ) ^ (a : ℝ) * (s_d : ℝ) ^ γ' := by rw [Real.rpow_natCast]
            _ ≤ (m_d : ℝ) ^ γ' * (s_d : ℝ) ^ γ' := by gcongr
            _ = ((m_d : ℝ) * (s_d : ℝ)) ^ γ' := (Real.mul_rpow (by positivity) hs_nn).symm
            _ ≤ (P : ℝ) ^ γ' := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hms_le) hγ'_nn
        have hM_cast : (M_grid : ℝ) = (m_d : ℝ) ^ (quadA2 k + quadA3 k) +
            (m_d : ℝ) ^ (quadA1 k + quadA3 k) + (m_d : ℝ) ^ (quadA1 k + quadA2 k) := by
          dsimp only [M_grid]; push_cast; rfl
        rw [hM_cast, add_mul, add_mul]
        have p1 := hpair (quadA2 k + quadA3 k) (by push_cast; linarith)
        have p2 := hpair (quadA1 k + quadA3 k) (by push_cast; linarith)
        have p3 := hpair (quadA1 k + quadA2 k) (by push_cast; linarith)
        linarith
      calc (∑ t ∈ Fib, (((run t).ctrl.sNext : ℝ) ^ γ' + 1))
          ≤ ∑ _t ∈ Fib, (2 * (s_d : ℝ) ^ γ') := Finset.sum_le_sum hterm
        _ = (Fib.card : ℝ) * (2 * (s_d : ℝ) ^ γ') := by simp
        _ ≤ ((M_grid * 2 ^ k : ℕ) : ℝ) * (2 * (s_d : ℝ) ^ γ') := by gcongr
        _ = (2 * (2 ^ k : ℕ) : ℝ) * ((M_grid : ℝ) * (s_d : ℝ) ^ γ') := by push_cast; ring
        _ ≤ (2 * (2 ^ k : ℕ) : ℝ) * (3 * (P : ℝ) ^ γ') := by gcongr
        _ = (6 * (2 ^ k : ℕ) : ℝ) * (P : ℝ) ^ γ' := by ring
    have hsum_c : (∑ t ∈ Fib, (quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) : ℝ)) ≤
        (3 * (2 ^ k : ℕ) : ℝ) * (P : ℝ) ^ γ' := by
      by_cases hex : ∃ t ∈ Fib, quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) ≠ 0
      · obtain ⟨t0, ht0, hnz0⟩ := hex
        rw [Finset.sum_eq_single t0]
        · exact hcom_val t0 ht0
        · intro t ht hne
          by_contra hnz
          have : quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) ≠ 0 := by
            intro hz; exact hnz (by simp [hz])
          exact hne (hcom_le_one t ht t0 ht0 this hnz0)
        · intro h; exact absurd ht0 h
      · push Not at hex
        have hzero : (∑ t ∈ Fib,
            (quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) : ℝ)) = 0 :=
          Finset.sum_eq_zero fun t ht ↦ by simp [hex t ht]
        rw [hzero]; positivity
    have hterm_nn : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * (P : ℝ) ^ γ' := by positivity
    linarith
  calc (∑ b ∈ Buckets, ∑ t ∈ (Finset.range M).filter (fun t ↦ g t = b),
        (((run t).ctrl.sNext : ℝ) ^ γ' +
          (quadSimCommitCost x.inst D P k oddStart hk mem0 (run t) : ℝ) + 1))
      ≤ ∑ _b ∈ Buckets, ((12 * (2 ^ k : ℕ) : ℝ) * (P : ℝ) ^ γ') := Finset.sum_le_sum hbucket_le
    _ = (Buckets.card : ℝ) * ((12 * (2 ^ k : ℕ) : ℝ) * (P : ℝ) ^ γ') := by simp
    _ = (12 * (2 ^ k : ℕ) * quadNumTriples F k : ℝ) * (D : ℝ) * (P : ℝ) ^ γ' := by
        dsimp only [Buckets]; simp; ring

end Papers.arxiv_2505_17314

end
