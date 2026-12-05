module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.TopOrder

/-!
# Neighbor Structure of oaBPs for `gammaPrime`: Lemma 15

This module proves **Lemma 15** (`lemma15_neighbor_and_dagger`): in any oaBP `B` computing
`gammaPrime n`, there exists a mapping `π : Fin n → Fin n` pairing each `y_i` with an adjacent
`x_{π i}` in the topological order, such that whenever `x_{π i}` precedes both `y_i` and `z_i`,
the `1`-edge leaving `x_{π i}` does not evaluate to constant `true`.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits

public section

section Lemma15

variable {n : ℕ}

/-- **Lemma 15**: For any oaBP `B` computing `gammaPrime n`, there exists `π : Fin n → Fin n`
such that for every `i : Fin n`:
1. `x_{π i}` neighbors `y_i` in the topological order (`TopNeighbors B hoa hf (xIdx (π i))
   (yIdx i)`).
2. **(Property `(†)`)**: If `x_{π i}` precedes both `y_i` and `z_i` in the topological order, then
   the `1`-edge leaving `qNode B hf (xIdx (π i))` in `B` does not point to a node computing
   constant `true` (and in particular does not point to `.sink true`). -/
theorem lemma15_neighbor_and_dagger {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    ∃ π : Fin n → Fin n, ∀ i : Fin n,
      TopNeighbors B hoa hf (xIdx (π i)) (yIdx i) ∧
      ((posOf B hoa hf (xIdx (π i))).1 < (posOf B hoa hf (yIdx i)).1 →
       (posOf B hoa hf (xIdx (π i))).1 < (posOf B hoa hf (zIdx i)).1 →
       ∀ (next : Bool → Fin (qNode B hf (xIdx (π i))).1),
         nodesStepLt B.nodes (qNode B hf (xIdx (π i))) = .branch (xIdx (π i)) next →
         ¬ (∀ w, B.nodes.eval w ((next true).castLE (Nat.le_of_lt
           (qNode B hf (xIdx (π i))).isLt)) = true)) := by
  let B0 := restrictBP B (fixX n false)
  let B1 := restrictBP B (fixX n true)
  let Bz1 := restrictBP B (fixZ n true)
  let Bz0 := restrictBP B (fixZ n false)
  obtain ⟨blocks, hnodup, hmem, hlen, hblocks⟩ := lemma13_restrictX_false hoa hf
  have h14_2 := lemma14_restrictX_true hoa hf
  have h14_3 := lemma14_restrictZ_true hoa hf
  have h14_4 := lemma14_clause4 hoa hf
  suffices hforall : ∀ i : Fin n, ∃ k : Fin n,
      TopNeighbors B hoa hf (xIdx k) (yIdx i) ∧
      ((posOf B hoa hf (xIdx k)).1 < (posOf B hoa hf (yIdx i)).1 →
       (posOf B hoa hf (xIdx k)).1 < (posOf B hoa hf (zIdx i)).1 →
       ∀ (next : Bool → Fin (qNode B hf (xIdx k)).1),
         nodesStepLt B.nodes (qNode B hf (xIdx k)) = .branch (xIdx k) next →
         ¬ (∀ w, B.nodes.eval w ((next true).castLE (Nat.le_of_lt
           (qNode B hf (xIdx k)).isLt)) = true)) by
    exact ⟨fun i => (hforall i).choose, fun i => (hforall i).choose_spec⟩
  intro i
  obtain ⟨idx, hidx_mem, hidx_eq⟩ := List.mem_iff_getElem.mp (hmem i)
  have hidx : idx < blocks.length := by simpa using hidx_mem
  have hcur_i : blocks[idx].1 = i := by simpa using hidx_eq
  have hblocks_ne : blocks ≠ [] := by
    intro hnil; simp [hnil] at hidx
  have hstart0 : B0.start = blocks[0].2.1 := by
    rcases blocks with _ | ⟨⟨a, a0, b⟩, tl⟩
    · exact absurd rfl hblocks_ne
    · exact hblocks.1.symm
  have hspec : ∀ j (hj : j < blocks.length),
      let cur := blocks[j]
      let tail? := if h2 : j + 1 < blocks.length then some blocks[j + 1].2.1 else none
      IsYZBlock B0 cur.1 cur.2.1 cur.2.2 tail? := by
    rcases blocks with _ | ⟨hd, tl⟩
    · intro j hj; simp at hj
    · intro j hj; exact hblocks.2 j hj
  have ⟨hpair, _, hno_in, hno_gap, hbounds⟩ :=
    blocks_no_yz_between hoa hf hnodup hmem hspec
  -- Helper: if an x-node ux has ux.1 < (qNode (zIdx i)).1 or ux.1 < (qNode (yIdx i)).1,
  -- then (†) holds vacuously.
  have hdag_vac : ∀ (k : Fin n),
      ((qNode B hf (xIdx k)).1 < (qNode B hf (zIdx i)).1 ∨
       (qNode B hf (xIdx k)).1 < (qNode B hf (yIdx i)).1) →
      ((posOf B hoa hf (xIdx k)).1 < (posOf B hoa hf (yIdx i)).1 →
       (posOf B hoa hf (xIdx k)).1 < (posOf B hoa hf (zIdx i)).1 →
       ∀ (next : Bool → Fin (qNode B hf (xIdx k)).1),
         nodesStepLt B.nodes (qNode B hf (xIdx k)) = .branch (xIdx k) next →
         ¬ (∀ w, B.nodes.eval w ((next true).castLE (Nat.le_of_lt
           (qNode B hf (xIdx k)).isLt)) = true)) := by
    intro k hlt hp1 hp2
    have h1 := (posOf_lt_iff hoa hf (xIdx k) (yIdx i)).mp hp1
    have h2 := (posOf_lt_iff hoa hf (xIdx k) (zIdx i)).mp hp2
    rcases hlt with hlt | hlt <;> omega
  -- Helper for Case 2b & Case 2.0 (B.start ≠ y_i): given a last x-node `ux` whose 0-edge goes
  -- directly to `uy = qNode (yIdx i)` in B and which is reachable in B on an assignment with
  -- `z = 0^n`, plus no z-node strictly between `uy` and `ux`, we get `k` satisfying both
  -- `TopNeighbors` and `(†)`.
  have hfrom_last_x : ∀ (k : Fin n) (next_x : Bool → Fin (qNode B hf (xIdx k)).1)
      (w0 : BitString (3 * n)),
      (∀ r : Fin n, w0 (zIdx r) = false) →
      ReachesOn B.nodes w0 B.start (qNode B hf (xIdx k)) →
      nodesStepLt B.nodes (qNode B hf (xIdx k)) = .branch (xIdx k) next_x →
      (next_x false).castLE (Nat.le_of_lt (qNode B hf (xIdx k)).isLt) = qNode B hf (yIdx i) →
      (∀ r : Fin n, ¬ ((qNode B hf (yIdx i)).1 < (qNode B hf (zIdx r)).1 ∧
        (qNode B hf (zIdx r)).1 < (qNode B hf (xIdx k)).1)) →
      ∃ k' : Fin n, TopNeighbors B hoa hf (xIdx k') (yIdx i) ∧
        ((posOf B hoa hf (xIdx k')).1 < (posOf B hoa hf (yIdx i)).1 →
         (posOf B hoa hf (xIdx k')).1 < (posOf B hoa hf (zIdx i)).1 →
         ∀ (next : Bool → Fin (qNode B hf (xIdx k')).1),
           nodesStepLt B.nodes (qNode B hf (xIdx k')) = .branch (xIdx k') next →
           ¬ (∀ w, B.nodes.eval w ((next true).castLE (Nat.le_of_lt
             (qNode B hf (xIdx k')).isLt)) = true)) := by
    intro k next_x w0 hz0 hreach_ux hst_ux hux0 hno_z
    let ux := qNode B hf (xIdx k)
    let uy := qNode B hf (yIdx i)
    have huy_lt_ux : uy.1 < ux.1 := by
      dsimp only [uy]; rw [← hux0]; exact (next_x false).isLt
    -- In Bz1, ux's 0-edge still goes to uy, so by Lemma 14(3) no x/y node lies between uy and ux.
    have hno_xy : ∀ v₃ : Fin (3 * n),
        (∃ r : Fin n, v₃ = xIdx r ∨ v₃ = yIdx r) →
        ¬ (uy.1 < (qNode B hf v₃).1 ∧ (qNode B hf v₃).1 < ux.1) := by
      intro v₃ hv₃ ⟨h1, h2⟩
      have hfix_x : fixZ n true (xIdx k) = none := by simp
      have hfix_y : fixZ n true (yIdx i) = none := by simp
      have hfix_3 : fixZ n true v₃ = none := by
        rcases hv₃ with ⟨r, rfl | rfl⟩ <;> simp
      obtain ⟨next_xz, hst_xz⟩ :=
        (queriesAt_restrictNodes_iff (fixZ n true) B.nodes ux (xIdx k)).mpr
          ⟨⟨next_x, hst_ux⟩, hfix_x⟩
      obtain ⟨_, hbr_z⟩ := restrictNodes_branch_next (fixZ n true) B.nodes hst_ux hst_xz
      have hux0_z : (next_xz false).castLE (Nat.le_of_lt ux.isLt) = uy := by
        rw [hbr_z false, hux0]
        exact restrictNodes_tgt_eq_self_of_queriesAt (fixZ n true) B.nodes
          (queriesAt_qNode hf (yIdx i)) hfix_y
      -- Find maximum query node of Bz1 strictly below ux.
      let Qlt := (queryNodes Bz1.nodes).filter fun w => w.1 < ux.1
      have hq3 : qNode B hf v₃ ∈ Qlt := by
        refine Finset.mem_filter.mpr ⟨(mem_queryNodes_iff Bz1.nodes).mpr ⟨v₃, ?_⟩, h2⟩
        exact (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ v₃).mpr
          ⟨queriesAt_qNode hf v₃, hfix_3⟩
      have hneQ : Qlt.Nonempty := ⟨_, hq3⟩
      let vmax := Qlt.max' hneQ
      have hvmax_mem := Finset.max'_mem Qlt hneQ
      have hvmax_q : ∃ var', QueriesAt Bz1.nodes vmax var' :=
        (mem_queryNodes_iff Bz1.nodes).mp (Finset.mem_filter.mp hvmax_mem).1
      have hvmax_lt : vmax.1 < ux.1 := (Finset.mem_filter.mp hvmax_mem).2
      have hvmax_max : ∀ w : Fin Bz1.size, (∃ var'', QueriesAt Bz1.nodes w var'') →
          w.1 < ux.1 → w.1 ≤ vmax.1 := by
        intro w hw hlt
        exact Finset.le_max' Qlt w (Finset.mem_filter.mpr ⟨(mem_queryNodes_iff _).mpr hw, hlt⟩)
      have hnext_eq := h14_3.2.2.2.1 ux vmax (xIdx k) next_xz hst_xz hvmax_q hvmax_lt hvmax_max
      have hvmax_eq_uy : vmax = uy := hnext_eq.symm.trans hux0_z
      have h3_le : (qNode B hf v₃).1 ≤ vmax.1 := Finset.le_max' Qlt _ hq3
      rw [hvmax_eq_uy] at h3_le
      omega
    have hsucc : (posOf B hoa hf (xIdx k)).1 + 1 = (posOf B hoa hf (yIdx i)).1 := by
      refine (posOf_succ_eq_iff hoa hf).mpr ⟨huy_lt_ux, fun v₃ hbet => ?_⟩
      rcases eq_xIdx_or_yIdx_or_zIdx v₃ with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact hno_xy (xIdx r) ⟨r, .inl rfl⟩ hbet
      · exact hno_xy (yIdx r) ⟨r, .inr rfl⟩ hbet
      · exact hno_z r hbet
    refine ⟨k, .inl hsucc, fun _ _ next hst_next hconst => ?_⟩
    rw [hst_ux] at hst_next
    cases hst_next
    -- Project `hreach_ux` to `Bz0` and take `ux = 1` to contradict `h14_4` (Lemma 14(4)).
    have hcons0 : ∀ var b, fixZ n false var = some b → w0 var = b := by
      intro var b hv
      rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp at hv
      · simp at hv
      · simp only [fixZ_zIdx, Option.some.injEq] at hv; subst hv; exact hz0 r
    have hfix_x0 : fixZ n false (xIdx k) = none := by simp
    have hreach_bz0 : ReachesOn Bz0.nodes w0 Bz0.start ux := by
      have hr := reachesOn_restrictNodes (fixZ n false) B.nodes hcons0 hreach_ux
      rwa [restrictNodes_tgt_eq_self_of_queriesAt (fixZ n false) B.nodes ⟨next_x, hst_ux⟩ hfix_x0]
        at hr
    obtain ⟨next_z0, hst_z0⟩ :=
      (queriesAt_restrictNodes_iff (fixZ n false) B.nodes ux (xIdx k)).mpr
        ⟨⟨next_x, hst_ux⟩, hfix_x0⟩
    obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixZ n false) B.nodes hst_ux hst_z0
    let c1 := (next_x true).castLE (Nat.le_of_lt ux.isLt)
    let c1_z0 := (next_z0 true).castLE (Nat.le_of_lt ux.isLt)
    have hreach_c1 : Reachable Bz0.nodes Bz0.start c1_z0 :=
      Reachable.step true (reachesOn_reachable hreach_bz0) hst_z0
    refine h14_4 c1_z0 hreach_c1 fun w => ?_
    let w' : BitString (3 * n) := fun var => (fixZ n false var).getD (w var)
    have hsub_eq : Bz0.nodes.eval w c1_z0 = Bz0.nodes.eval w' c1_z0 := by
      refine eval_eq_of_eq_on_subVars Bz0.nodes c1_z0 fun var hvar => ?_
      obtain ⟨u, _, hqu⟩ := mem_subVars.mp hvar
      have hfix := (queriesAt_restrictNodes (fixZ n false) B.nodes u var hqu).2
      simp [w', hfix]
    rw [hsub_eq]
    change (restrictNodes (fixZ n false) B.nodes).1.eval w' c1_z0 = true
    rw [show c1_z0 = (restrictNodes (fixZ n false) B.nodes).2 c1 from hbr0 true]
    rw [restrictNodes_eval (fixZ n false) B.nodes c1 (fun var b h => by simp [w', h])]
    exact hconst w'
  -- Split into Case 1 (`a = z_i, b = y_i`) and Case 2 (`a = y_i, b = z_i`).
  have hcur_pair := hpair idx hidx
  dsimp only at hcur_pair
  rw [hcur_i] at hcur_pair
  have hcur_blk := hspec idx hidx
  dsimp only at hcur_blk
  rw [hcur_i] at hcur_blk
  rcases hcur_pair with ⟨ha_y, hb_z⟩ | ⟨ha_z, hb_y⟩
  · -- **Case 2**: `blocks[idx] = (i, y_i, z_i)` (`z_i.1 < y_i.1`).
    let uy := qNode B hf (yIdx i)
    let uz := qNode B hf (zIdx i)
    rw [ha_y, hb_z] at hcur_blk
    have huz_lt_uy : uz.1 < uy.1 := hcur_blk.1
    -- Subcase 2.0 vs Subcase 2.1 depending on whether `idx = 0`.
    by_cases hidx0 : idx = 0
    · -- Subcase 2.0: `(y_i, z_i)` is the first block in `B0`, so `B0.start = uy`.
      have h0_eq : blocks[0].2.1 = uy := by simpa [hidx0] using ha_y
      have hB0_start : B0.start = uy := by rw [hstart0, h0_eq]
      by_cases hstart_eq : B.start = uy
      · -- `B.start = uy`: no x-node precedes `uy`; look at `uy = 0` in `B`.
        obtain ⟨next_y, hst_y⟩ := queriesAt_qNode hf (yIdx i)
        let c0 := (next_y false).castLE (Nat.le_of_lt uy.isLt)
        have hc0_lt_uy : c0.1 < uy.1 := (next_y false).isLt
        -- Show `uz.1 < c0.1` by ruling out `c0.1 < uz.1` (via Lemma 14(2)) and `c0 = uz` (via B0).
        have hc0_ge_uz : uz.1 ≤ c0.1 := by
          by_contra hlt
          push Not at hlt
          let s0 := packXYZ' (onesVec (n := n)) zerosVec zerosVec
          let s1 := packXYZ' (onesVec (n := n)) zerosVec (unitVec i)
          have hreach_s0 : ReachesOn B.nodes s0 B.start c0 := by
            rw [hstart_eq]
            refine ReachesOn.step hst_y ?_
            have hy0 : s0 (yIdx i) = false := by simp [s0]
            rw [hy0]; exact ReachesOn.refl _
          have hreach_s1 : ReachesOn B.nodes s1 B.start c0 := by
            rw [hstart_eq]
            refine ReachesOn.step hst_y ?_
            have hy0 : s1 (yIdx i) = false := by simp [s1]
            rw [hy0]; exact ReachesOn.refl _
          have hcons1 : ∀ var b, fixX n true var = some b → s0 var = b := by
            intro var b hv
            rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
            · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s0]
            · simp at hv
            · simp at hv
          have hcons1' : ∀ var b, fixX n true var = some b → s1 var = b := by
            intro var b hv
            rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
            · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s1]
            · simp at hv
            · simp at hv
          let t1 := (restrictNodes (fixX n true) B.nodes).2 c0
          have hr_t1 : ReachesOn B1.nodes s0 B1.start t1 :=
            reachesOn_restrictNodes (fixX n true) B.nodes hcons1 hreach_s0
          have ht1_eval := h14_2.2.1 t1 ⟨s0, fun j => by simp [s0], hr_t1⟩
          have ht1_lt : t1.1 < uz.1 := (restrictNodes_tgt_le _ _ c0).trans_lt hlt
          have hnot_mem : i ∉ remZ B1 t1 :=
            h14_2.2.2.2 uz i ((queriesAt_restrictNodes_iff _ _ _ _).mpr
              ⟨queriesAt_qNode hf (zIdx i), by simp⟩) t1 ht1_lt
          have hev_s1 : B.eval s1 = false := by
            change B.nodes.eval s1 B.start = false
            rw [reachesOn_eval hreach_s1, ← eval_restrictNodes_tgt (fixX n true) B.nodes hcons1' c0]
            change B1.nodes.eval s1 t1 = false
            rw [ht1_eval s1]
            refine decide_eq_false fun ⟨j, hj, hzj⟩ => ?_
            have hji : j = i := by
              simp only [s1, packXYZ'_zIdx, unitVec_apply, decide_eq_true_eq] at hzj
              exact hzj
            subst hji
            exact hnot_mem hj
          have hg1 := hf s1 true (by simp [s1])
          rw [hev_s1] at hg1
          cases hg1
        -- Rule out `c0 = uz` using `IsYZBlock` in `B0`.
        have hc0_ne_uz : c0 ≠ uz := by
          intro hEq
          obtain ⟨varA, nextA, hstA, _, hA0⟩ := hcur_blk.2.2.1
          obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_y hstA
          have h0_tgt : (nextA false).castLE (Nat.le_of_lt uy.isLt) = uz := by
            rw [hbr0 false]
            change (restrictNodes (fixX n false) B.nodes).2 c0 = uz
            rw [hEq]
            exact restrictNodes_tgt_eq_self_of_queriesAt (fixX n false) B.nodes
              (queriesAt_qNode hf (zIdx i)) (by simp)
          by_cases h2 : idx + 1 < blocks.length
          · simp only [h2, ↓reduceDIte] at hA0
            have h1 := hA0.1
            have h2' : ((nextA false).castLE (Nat.le_of_lt uy.isLt)).1 =
                blocks[idx + 1].2.1.1 := congrArg Fin.val hA0.2
            have h3 : ((nextA false).castLE (Nat.le_of_lt uy.isLt)).1 = uz.1 :=
              congrArg Fin.val h0_tgt
            omega
          · simp only [h2, ↓reduceDIte] at hA0
            obtain ⟨varB, nextB, hstB, hB1, _⟩ := hcur_blk.2.2.2
            let w1 : BitString (3 * n) := fun _ => true
            have hz0 : (qNode B hf (zIdx i) : Fin B0.size) =
                (nextA false).castLE (Nat.le_of_lt uy.isLt) :=
              Fin.ext (congrArg Fin.val h0_tgt.symm)
            have hfalse : B0.nodes.eval w1 (qNode B hf (zIdx i)) = false := by
              rw [hz0]; exact hA0 w1
            have hev := eval_eq_nodesStepLt B0.nodes w1 (qNode B hf (zIdx i))
            rw [hstB] at hev
            dsimp only at hev
            have hw1 : w1 varB = true := rfl
            rw [hw1, hB1 w1] at hev
            rw [hev] at hfalse
            cases hfalse
        have hc0_gt_uz : uz.1 < c0.1 := Nat.lt_of_le_of_ne hc0_ge_uz (fun h => hc0_ne_uz
          (Fin.ext h.symm))
        -- `c0` cannot be a y/z-node (by `hno_in`), and cannot be a sink.
        have hc0_x : ∃ k : Fin n, c0 = qNode B hf (xIdx k) := by
          cases hst_c0 : nodesStepLt B.nodes c0 with
          | sink bv =>
            exfalso
            let s0 := packXYZ' (onesVec (n := n)) zerosVec zerosVec
            let s1 := packXYZ' (onesVec (n := n)) zerosVec (unitVec i)
            have h0 : B.eval s0 = bv := by
              change B.nodes.eval s0 B.start = bv
              rw [hstart_eq, eval_eq_nodesStepLt, hst_y]
              dsimp only
              have hy0 : s0 (yIdx i) = false := by simp [s0]
              rw [hy0]; change B.nodes.eval s0 c0 = bv
              rw [eval_eq_nodesStepLt, hst_c0]
            have h1 : B.eval s1 = bv := by
              change B.nodes.eval s1 B.start = bv
              rw [hstart_eq, eval_eq_nodesStepLt, hst_y]
              dsimp only
              have hy0 : s1 (yIdx i) = false := by simp [s1]
              rw [hy0]; change B.nodes.eval s1 c0 = bv
              rw [eval_eq_nodesStepLt, hst_c0]
            have hg0 := hf s0 false (by simp [s0])
            have hg1 := hf s1 true (by simp [s1])
            rw [h0] at hg0; rw [h1] at hg1; rw [hg0] at hg1; cases hg1
          | branch var_c next_c =>
            rcases eq_xIdx_or_yIdx_or_zIdx var_c with ⟨k, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
            · exact ⟨k, (qNode_eq_of_queriesAt hoa hf ⟨next_c, hst_c0⟩).symm⟩
            · exfalso
              have hEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hst_c0⟩
              have hno := (hno_in idx hidx j).1
              rw [ha_y, hb_z] at hno
              exact hno ⟨by rw [hEq]; exact hc0_gt_uz, by rw [hEq]; exact hc0_lt_uy⟩
            · exfalso
              have hEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hst_c0⟩
              have hno := (hno_in idx hidx j).2
              rw [ha_y, hb_z] at hno
              exact hno ⟨by rw [hEq]; exact hc0_gt_uz, by rw [hEq]; exact hc0_lt_uy⟩
        obtain ⟨k_wit, hk_wit⟩ := hc0_x
        have hno_yz' : ∀ j : Fin n,
            ¬ (uz.1 < (qNode B hf (yIdx j)).1 ∧ (qNode B hf (yIdx j)).1 < uy.1) ∧
            ¬ (uz.1 < (qNode B hf (zIdx j)).1 ∧ (qNode B hf (zIdx j)).1 < uy.1) := by
          intro j
          have h := hno_in idx hidx j
          dsimp only at h
          rwa [ha_y, hb_z] at h
        obtain ⟨k, hk_nb, _⟩ := exists_x_neighbor_below hoa hf (v := yIdx i) (lo := uz.1) hno_yz'
          ⟨k_wit, by rw [← hk_wit]; exact hc0_gt_uz, by rw [← hk_wit]; exact hc0_lt_uy⟩
        have hlt_y : (qNode B hf (xIdx k)).1 < (qNode B hf (yIdx i)).1 :=
          (posOf_lt_iff hoa hf (yIdx i) (xIdx k)).mp (by omega)
        exact ⟨k, .inr hk_nb, hdag_vac k (.inr hlt_y)⟩
      · -- `B.start ≠ uy`: apply `exists_last_fixed_before_tgt` on `w0 = zeros`.
        have hne_tgt : (restrictNodes (fixX n false) B.nodes).2 B.start ≠ B.start := by
          change B0.start ≠ B.start
          rw [hB0_start]
          exact Ne.symm hstart_eq
        let w0 : BitString (3 * n) := fun _ => false
        have hcons0 : ∀ var b, fixX n false var = some b → w0 var = b := by
          intro var b hv
          rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
          · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; rfl
          · simp at hv
          · simp at hv
        obtain ⟨ux, var_x, bx, next_x, hreach_ux, hst_ux, hfix_x, hux_next⟩ :=
          exists_last_fixed_before_tgt (fixX n false) B.nodes hcons0 hne_tgt
        have ⟨k, hvar_eq, hbx⟩ : ∃ k : Fin n, var_x = xIdx k ∧ bx = false := by
          rcases eq_xIdx_or_yIdx_or_zIdx var_x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
          · simp only [fixX_xIdx, Option.some.injEq] at hfix_x; exact ⟨k, rfl, hfix_x.symm⟩
          · simp at hfix_x
          · simp at hfix_x
        subst hvar_eq; subst hbx
        have hux_eq : qNode B hf (xIdx k) = ux := qNode_eq_of_queriesAt hoa hf ⟨next_x, hst_ux⟩
        subst hux_eq
        have hux0 : (next_x false).castLE (Nat.le_of_lt (qNode B hf (xIdx k)).isLt) = uy := by
          rw [hux_next]; exact hB0_start
        have hno_z : ∀ r : Fin n, ¬ (uy.1 < (qNode B hf (zIdx r)).1 ∧
            (qNode B hf (zIdx r)).1 < (qNode B hf (xIdx k)).1) := by
          intro r ⟨h1, _⟩
          have hpos : 0 < blocks.length := by omega
          have hle := (hbounds hpos r).2.1
          rw [h0_eq] at hle
          omega
        exact hfrom_last_x k next_x w0 (fun _ => rfl) hreach_ux hst_ux hux0 hno_z
    · -- Subcase 2.1: `idx > 0`, let `prev := idx - 1`, `j := blocks[prev].1`.
      let prev := idx - 1
      have hprev_lt : prev < blocks.length := by omega
      have hprev_succ : prev + 1 = idx := by omega
      have hprev_blk := hspec prev hprev_lt
      let j := blocks[prev].1
      let uzj := qNode B hf (zIdx j)
      -- In `B0`, `uzj = 0` goes to `blocks[idx].2.1 = uy`.
      have huzj_0_B0 : ∃ next_z0, nodesStepLt B0.nodes uzj = .branch (zIdx j) next_z0 ∧
          (next_z0 false).castLE (Nat.le_of_lt uzj.isLt) = uy := by
        have hp_pair := hpair prev hprev_lt
        dsimp only at hp_pair hprev_blk
        have h2 : prev + 1 < blocks.length := by omega
        have hnext_uy : blocks[prev + 1].2.1 = uy := by simpa [hprev_succ] using ha_y
        simp only [h2, ↓reduceDIte, hnext_uy] at hprev_blk
        rcases hp_pair with ⟨_, hb_zj⟩ | ⟨ha_zj, _⟩
        · rw [hb_zj] at hprev_blk
          obtain ⟨_, _, _, ⟨varB, nextB, hstB, _, hB0⟩⟩ := hprev_blk
          have hvarB : varB = zIdx j := by
            have hqB : QueriesAt B0.nodes uzj (zIdx j) :=
              (queriesAt_restrictNodes_iff _ _ _ _).mpr ⟨queriesAt_qNode hf (zIdx j), by simp⟩
            exact query_eq_of_queriesAt ⟨nextB, hstB⟩ hqB
          subst hvarB
          exact ⟨nextB, hstB, hB0⟩
        · rw [ha_zj] at hprev_blk
          obtain ⟨_, _, ⟨varA, nextA, hstA, _, hA0⟩, _⟩ := hprev_blk
          have hvarA : varA = zIdx j := by
            have hqA : QueriesAt B0.nodes uzj (zIdx j) :=
              (queriesAt_restrictNodes_iff _ _ _ _).mpr ⟨queriesAt_qNode hf (zIdx j), by simp⟩
            exact query_eq_of_queriesAt ⟨nextA, hstA⟩ hqA
          subst hvarA
          exact ⟨nextA, hstA, hA0.2⟩
      obtain ⟨next_zj, hst_zj⟩ := queriesAt_qNode hf (zIdx j)
      let czj0 := (next_zj false).castLE (Nat.le_of_lt uzj.isLt)
      have hczj0_tgt : (restrictNodes (fixX n false) B.nodes).2 czj0 = uy := by
        obtain ⟨next_z0, hst_z0, h0_uy⟩ := huzj_0_B0
        obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_zj hst_z0
        rw [← hbr false, h0_uy]
      have huy_lt_uzj : uy.1 < uzj.1 := by
        have h1 : uy.1 ≤ czj0.1 := by rw [← hczj0_tgt]; exact restrictNodes_tgt_le _ _ czj0
        have h2 : czj0.1 < uzj.1 := (next_zj false).isLt
        omega
      by_cases hczj0_eq : czj0 = uy
      · -- **Case 2a**: `z_j = 0` goes directly to `y_i` in `B`.
        obtain ⟨next_y, hst_y⟩ := queriesAt_qNode hf (yIdx i)
        let cy0 := (next_y false).castLE (Nat.le_of_lt uy.isLt)
        have hcy0_lt_uy : cy0.1 < uy.1 := (next_y false).isLt
        -- On `s0 = (1^n, 0^n, 0^n)` and `s1 = (1^n, 0^n, e_i)`, both reach `uzj → uy → cy0`.
        let s0 := packXYZ' (onesVec (n := n)) zerosVec zerosVec
        let s1 := packXYZ' (onesVec (n := n)) zerosVec (unitVec i)
        have hreach_zj_s0 : ReachesOn B.nodes s0 B.start uzj :=
          (reachesOn_onesX_zerosYZ_zNode hoa hf j).2
        have hreach_zj_s1 : ReachesOn B.nodes s1 B.start uzj :=
          reachesOn_onesX_unitZ_zNode hoa hf (huz_lt_uy.trans huy_lt_uzj).le
        have hstep_to_cy0 : ∀ (s : BitString (3 * n)),
            s (zIdx j) = false → s (yIdx i) = false →
            ReachesOn B.nodes s B.start uzj → ReachesOn B.nodes s B.start cy0 := by
          intro s hzj hyi hr
          refine reachesOn_trans hr (ReachesOn.step hst_zj ?_)
          rw [hzj]
          change ReachesOn B.nodes s czj0 cy0
          rw [hczj0_eq]
          refine ReachesOn.step hst_y ?_
          rw [hyi]
          exact ReachesOn.refl _
        have hj_ne_i : j ≠ i := by
          intro hEq
          have h1 : uz.1 < uzj.1 := huz_lt_uy.trans huy_lt_uzj
          dsimp only [uz, uzj] at h1
          rw [hEq] at h1
          exact Nat.lt_irrefl _ h1
        have hr_cy0_s0 : ReachesOn B.nodes s0 B.start cy0 :=
          hstep_to_cy0 s0 (by simp [s0]) (by simp [s0]) hreach_zj_s0
        have hr_cy0_s1 : ReachesOn B.nodes s1 B.start cy0 :=
          hstep_to_cy0 s1 (by simp [s1, hj_ne_i]) (by simp [s1]) hreach_zj_s1
        have hcy0_ge_uz : uz.1 ≤ cy0.1 := by
          by_contra hlt
          push Not at hlt
          have hcons1 : ∀ var b, fixX n true var = some b → s0 var = b := by
            intro var b hv
            rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
            · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s0]
            · simp at hv
            · simp at hv
          have hcons1' : ∀ var b, fixX n true var = some b → s1 var = b := by
            intro var b hv
            rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
            · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s1]
            · simp at hv
            · simp at hv
          let t1 := (restrictNodes (fixX n true) B.nodes).2 cy0
          have hr_t1 : ReachesOn B1.nodes s0 B1.start t1 :=
            reachesOn_restrictNodes (fixX n true) B.nodes hcons1 hr_cy0_s0
          have ht1_eval := h14_2.2.1 t1 ⟨s0, fun r => by simp [s0], hr_t1⟩
          have ht1_lt : t1.1 < uz.1 := (restrictNodes_tgt_le _ _ cy0).trans_lt hlt
          have hnot_mem : i ∉ remZ B1 t1 :=
            h14_2.2.2.2 uz i ((queriesAt_restrictNodes_iff _ _ _ _).mpr
              ⟨queriesAt_qNode hf (zIdx i), by simp⟩) t1 ht1_lt
          have hev_s1 : B.eval s1 = false := by
            change B.nodes.eval s1 B.start = false
            rw [reachesOn_eval hr_cy0_s1,
              ← eval_restrictNodes_tgt (fixX n true) B.nodes hcons1' cy0]
            change B1.nodes.eval s1 t1 = false
            rw [ht1_eval s1]
            refine decide_eq_false fun ⟨r, hr_mem, hzr⟩ => ?_
            have hri : r = i := by
              simp only [s1, packXYZ'_zIdx, unitVec_apply, decide_eq_true_eq] at hzr
              exact hzr
            subst hri
            exact hnot_mem hr_mem
          have hg1 := hf s1 true (by simp [s1])
          rw [hev_s1] at hg1
          cases hg1
        have hcy0_ne_uz : cy0 ≠ uz := by
          intro hEq
          obtain ⟨varA, nextA, hstA, _, hA0⟩ := hcur_blk.2.2.1
          obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_y hstA
          have h0_tgt : (nextA false).castLE (Nat.le_of_lt uy.isLt) = uz := by
            rw [hbr0 false]
            change (restrictNodes (fixX n false) B.nodes).2 cy0 = uz
            rw [hEq]
            exact restrictNodes_tgt_eq_self_of_queriesAt (fixX n false) B.nodes
              (queriesAt_qNode hf (zIdx i)) (by simp)
          by_cases h2 : idx + 1 < blocks.length
          · simp only [h2, ↓reduceDIte] at hA0
            have h1 := hA0.1
            have h2' : ((nextA false).castLE (Nat.le_of_lt uy.isLt)).1 =
                blocks[idx + 1].2.1.1 := congrArg Fin.val hA0.2
            have h3 : ((nextA false).castLE (Nat.le_of_lt uy.isLt)).1 = uz.1 :=
              congrArg Fin.val h0_tgt
            omega
          · simp only [h2, ↓reduceDIte] at hA0
            obtain ⟨varB, nextB, hstB, hB1, _⟩ := hcur_blk.2.2.2
            let w1 : BitString (3 * n) := fun _ => true
            have hz0 : (qNode B hf (zIdx i) : Fin B0.size) =
                (nextA false).castLE (Nat.le_of_lt uy.isLt) :=
              Fin.ext (congrArg Fin.val h0_tgt.symm)
            have hfalse : B0.nodes.eval w1 (qNode B hf (zIdx i)) = false := by
              rw [hz0]; exact hA0 w1
            have hev := eval_eq_nodesStepLt B0.nodes w1 (qNode B hf (zIdx i))
            rw [hstB] at hev
            dsimp only at hev
            have hw1 : w1 varB = true := rfl
            rw [hw1, hB1 w1] at hev
            rw [hev] at hfalse
            cases hfalse
        have hcy0_gt_uz : uz.1 < cy0.1 :=
          Nat.lt_of_le_of_ne hcy0_ge_uz (fun h => hcy0_ne_uz (Fin.ext h.symm))
        have hcy0_x : ∃ k : Fin n, cy0 = qNode B hf (xIdx k) := by
          cases hst_c0 : nodesStepLt B.nodes cy0 with
          | sink bv =>
            exfalso
            have h0 : B.eval s0 = bv := by
              change B.nodes.eval s0 B.start = bv
              rw [reachesOn_eval hr_cy0_s0, eval_eq_nodesStepLt, hst_c0]
            have h1 : B.eval s1 = bv := by
              change B.nodes.eval s1 B.start = bv
              rw [reachesOn_eval hr_cy0_s1, eval_eq_nodesStepLt, hst_c0]
            have hg0 := hf s0 false (by simp [s0])
            have hg1 := hf s1 true (by simp [s1])
            rw [h0] at hg0; rw [h1] at hg1; rw [hg0] at hg1; cases hg1
          | branch var_c next_c =>
            rcases eq_xIdx_or_yIdx_or_zIdx var_c with ⟨k, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
            · exact ⟨k, (qNode_eq_of_queriesAt hoa hf ⟨next_c, hst_c0⟩).symm⟩
            · exfalso
              have hEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hst_c0⟩
              have hno := (hno_in idx hidx r).1
              rw [ha_y, hb_z] at hno
              exact hno ⟨by rw [hEq]; exact hcy0_gt_uz, by rw [hEq]; exact hcy0_lt_uy⟩
            · exfalso
              have hEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hst_c0⟩
              have hno := (hno_in idx hidx r).2
              rw [ha_y, hb_z] at hno
              exact hno ⟨by rw [hEq]; exact hcy0_gt_uz, by rw [hEq]; exact hcy0_lt_uy⟩
        obtain ⟨k_wit, hk_wit⟩ := hcy0_x
        have hno_yz' : ∀ r : Fin n,
            ¬ (uz.1 < (qNode B hf (yIdx r)).1 ∧ (qNode B hf (yIdx r)).1 < uy.1) ∧
            ¬ (uz.1 < (qNode B hf (zIdx r)).1 ∧ (qNode B hf (zIdx r)).1 < uy.1) := by
          intro r
          have h := hno_in idx hidx r
          dsimp only at h
          rwa [ha_y, hb_z] at h
        obtain ⟨k, hk_nb, _⟩ := exists_x_neighbor_below hoa hf (v := yIdx i) (lo := uz.1) hno_yz'
          ⟨k_wit, by rw [← hk_wit]; exact hcy0_gt_uz, by rw [← hk_wit]; exact hcy0_lt_uy⟩
        have hlt_y : (qNode B hf (xIdx k)).1 < (qNode B hf (yIdx i)).1 :=
          (posOf_lt_iff hoa hf (yIdx i) (xIdx k)).mp (by omega)
        exact ⟨k, .inr hk_nb, hdag_vac k (.inr hlt_y)⟩
      · -- **Case 2b**: `z_j = 0` goes to `czj0 ≠ uy`, with `tgt_0 czj0 = uy`.
        let w0 := packXYZ' (zerosVec (n := n)) onesVec zerosVec
        have hcons0 : ∀ var b, fixX n false var = some b → w0 var = b := by
          intro var b hv
          rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
          · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [w0]
          · simp at hv
          · simp at hv
        have hreach_zj_B0 :=
          (reachesOn_zerosX_onesY_zerosZ_blocks hoa hf (fun _ => hstart0) hspec prev hprev_lt).2
        have hreach_zj_B : ReachesOn B.nodes w0 B.start uzj :=
          reachesOn_of_reachesOn_restrictNodes (fixX n false) B.nodes hcons0 hreach_zj_B0
        have hreach_czj0 : ReachesOn B.nodes w0 B.start czj0 := by
          refine reachesOn_trans hreach_zj_B (ReachesOn.step hst_zj ?_)
          have hz0 : w0 (zIdx j) = false := by simp [w0]
          rw [hz0]; exact ReachesOn.refl _
        have hne_tgt : (restrictNodes (fixX n false) B.nodes).2 czj0 ≠ czj0 := by
          rw [hczj0_tgt]; exact Ne.symm hczj0_eq
        obtain ⟨ux, var_x, bx, next_x, hreach_ux, hst_ux, hfix_x, hux_next⟩ :=
          exists_last_fixed_before_tgt (fixX n false) B.nodes hcons0 hne_tgt
        obtain ⟨k, hvar_eq, hbx⟩ : ∃ k : Fin n, var_x = xIdx k ∧ bx = false := by
          rcases eq_xIdx_or_yIdx_or_zIdx var_x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
          · simp only [fixX_xIdx, Option.some.injEq] at hfix_x; exact ⟨k, rfl, hfix_x.symm⟩
          · simp at hfix_x
          · simp at hfix_x
        subst hvar_eq; subst hbx
        have hux_eq : qNode B hf (xIdx k) = ux := qNode_eq_of_queriesAt hoa hf ⟨next_x, hst_ux⟩
        subst hux_eq
        have hux0 : (next_x false).castLE (Nat.le_of_lt (qNode B hf (xIdx k)).isLt) = uy := by
          rw [hux_next]; exact hczj0_tgt
        have hux_lt_uzj : (qNode B hf (xIdx k)).1 < uzj.1 :=
          (reachesOn_le hreach_ux).trans_lt (next_zj false).isLt
        -- No `z`-node lies strictly between `uy` and `ux` (since `ux.1 < uzj.1` and `prev`
        -- immediately precedes `idx`).
        have hno_z : ∀ r : Fin n, ¬ (uy.1 < (qNode B hf (zIdx r)).1 ∧
            (qNode B hf (zIdx r)).1 < (qNode B hf (xIdx k)).1) := by
          intro r ⟨h1, h2⟩
          have h2' : (qNode B hf (zIdx r)).1 < uzj.1 := h2.trans hux_lt_uzj
          have hp_pair := hpair prev hprev_lt
          dsimp only at hp_pair
          have h2prev : prev + 1 < blocks.length := by omega
          have hgap := (hno_gap prev hprev_lt h2prev r).2
          have hnext_uy : blocks[prev + 1].2.1 = uy := by simpa [hprev_succ] using ha_y
          rw [hnext_uy] at hgap
          rcases hp_pair with ⟨_, hb_zj⟩ | ⟨ha_zj, _⟩
          · rw [hb_zj] at hgap
            exact hgap ⟨h1, h2'⟩
          · -- `blocks[prev] = (z_j, y_j)`: no z-node in `(y_j, z_j)` and none in `(y_i, y_j)`
            -- and `z_r ≠ y_j`!
            have hin := (hno_in prev hprev_lt r).2
            rw [ha_zj] at hin
            by_cases hlt_b : (qNode B hf (zIdx r)).1 < blocks[prev].2.2.1
            · exact hgap ⟨h1, hlt_b⟩
            · push Not at hlt_b
              rcases eq_or_lt_of_le hlt_b with hEq | hgt_b
              · have hq1 := queriesAt_qNode hf (zIdx r)
                have hq2 : QueriesAt B.nodes blocks[prev].2.2 (yIdx j) := by
                  rcases (hspec prev hprev_lt).2.1 with ⟨_, hzB⟩ | ⟨_, hyB⟩
                  · exfalso
                    have := qNode_eq_of_queriesAt hoa hf (queriesAt_restrictNodes _ _ _ _ hzB).1
                    have := (hspec prev hprev_lt).1
                    rw [ha_zj] at this; omega
                  · exact (queriesAt_restrictNodes _ _ _ _ hyB).1
                have heq_node : qNode B hf (zIdx r) = blocks[prev].2.2 := Fin.ext hEq.symm
                rw [heq_node] at hq1
                exact (yIdx_ne_zIdx j r) (query_eq_of_queriesAt hq2 hq1)
              · exact hin ⟨hgt_b, h2'⟩
        exact hfrom_last_x k next_x w0 (fun _ => by simp [w0])
          (reachesOn_trans hreach_czj0 hreach_ux) hst_ux hux0 hno_z
  · -- **Case 1**: `blocks[idx] = (i, z_i, y_i)` (`y_i.1 < z_i.1`).
    let uz := qNode B hf (zIdx i)
    let uy := qNode B hf (yIdx i)
    rw [ha_z, hb_y] at hcur_blk
    have huy_lt_uz : uy.1 < uz.1 := hcur_blk.1
    -- Check if any x-node lies strictly between `uy` and `uz` (`uy.1 < ux.1 < uz.1`).
    by_cases hex_above : ∃ k : Fin n, uy.1 < (qNode B hf (xIdx k)).1 ∧
        (qNode B hf (xIdx k)).1 < uz.1
    · have hno_yz' : ∀ j : Fin n,
          ¬ (uy.1 < (qNode B hf (yIdx j)).1 ∧ (qNode B hf (yIdx j)).1 < uz.1) ∧
          ¬ (uy.1 < (qNode B hf (zIdx j)).1 ∧ (qNode B hf (zIdx j)).1 < uz.1) := by
        intro j
        have h := hno_in idx hidx j
        dsimp only at h
        rwa [ha_z, hb_y] at h
      obtain ⟨k, hk_nb, hk_lt⟩ := exists_x_neighbor_above hoa hf (v := yIdx i) (hi := uz.1)
        hno_yz' hex_above
      exact ⟨k, .inl hk_nb, hdag_vac k (.inl hk_lt)⟩
    · -- No x-node strictly between `uy` and `uz`! Hence in `B`, `uz = 1` goes directly to `uy`.
      push Not at hex_above
      obtain ⟨next_z, hst_z⟩ := queriesAt_qNode hf (zIdx i)
      obtain ⟨next_y, hst_y⟩ := queriesAt_qNode hf (yIdx i)
      let cz1 := (next_z true).castLE (Nat.le_of_lt uz.isLt)
      let cz0 := (next_z false).castLE (Nat.le_of_lt uz.isLt)
      let cy0 := (next_y false).castLE (Nat.le_of_lt uy.isLt)
      have hcz1_eq_uy : cz1 = uy := by
        obtain ⟨varA, nextA, hstA, hA1, _⟩ := hcur_blk.2.2.1
        obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_z hstA
        have htgt : (restrictNodes (fixX n false) B.nodes).2 cz1 = uy := by
          rw [← hbr true]; exact hA1
        by_contra hne
        have hne' : (restrictNodes (fixX n false) B.nodes).2 cz1 ≠ cz1 := by
          rw [htgt]; exact Ne.symm hne
        obtain ⟨var_c, _, next_c, hqc, hfix_c⟩ := restrictNodes_tgt_ne_imp _ _ hne'
        obtain ⟨k, rfl⟩ : ∃ k : Fin n, var_c = xIdx k := by
          rcases eq_xIdx_or_yIdx_or_zIdx var_c with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k, rfl⟩
          · simp at hfix_c
          · simp at hfix_c
        have hEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hqc⟩
        have hle : uy.1 ≤ cz1.1 := by rw [← htgt]; exact restrictNodes_tgt_le _ _ cz1
        have hlt1 : uy.1 < cz1.1 := Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
        have hlt2 : cz1.1 < uz.1 := (next_z true).isLt
        have := hex_above k (by rw [hEq]; exact hlt1)
        omega
      -- Now split on whether `idx + 1 < blocks.length` (`tail? = some w` vs `none`).
      by_cases h2 : idx + 1 < blocks.length
      · let w := blocks[idx + 1].2.1
        have hw_lt_uy : w.1 < uy.1 := by
          obtain ⟨_, _, _, _, htail⟩ := hcur_blk.2.2.1
          simp only [h2, ↓reduceDIte] at htail
          exact htail.1
        -- Show there exists an x-node strictly between `w` and `uy`.
        have hex_below : ∃ k : Fin n, w.1 < (qNode B hf (xIdx k)).1 ∧
            (qNode B hf (xIdx k)).1 < uy.1 := by
          by_contra hno_x
          push Not at hno_x
          -- Then no x-node lies in `(w, uz)` at all, so in `B` both `cz0 = w` and `cy0 = w`!
          have hno_x_all : ∀ k : Fin n, ¬ (w.1 < (qNode B hf (xIdx k)).1 ∧
              (qNode B hf (xIdx k)).1 < uz.1) := by
            intro k ⟨h1, h2'⟩
            by_cases hlt_y : (qNode B hf (xIdx k)).1 < uy.1
            · exact absurd hlt_y (Nat.not_lt.mpr (hno_x k h1))
            · push Not at hlt_y
              rcases eq_or_lt_of_le hlt_y with hEq | hgt_y
              · have hq1 := queriesAt_qNode hf (xIdx k)
                have hq2 := queriesAt_qNode hf (yIdx i)
                have heq_n : qNode B hf (xIdx k) = uy := Fin.ext hEq.symm
                rw [heq_n] at hq1
                exact xIdx_ne_yIdx k i (query_eq_of_queriesAt hq1 hq2)
              · have := hex_above k hgt_y; omega
          have hcz0_eq_w : cz0 = w := by
            obtain ⟨varA, nextA, hstA, _, hA0⟩ := hcur_blk.2.2.1
            simp only [h2, ↓reduceDIte] at hA0
            obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_z hstA
            have htgt : (restrictNodes (fixX n false) B.nodes).2 cz0 = w := by
              rw [← hbr false]; exact hA0.2
            by_contra hne
            have hne' : (restrictNodes (fixX n false) B.nodes).2 cz0 ≠ cz0 := by
              rw [htgt]; exact Ne.symm hne
            obtain ⟨var_c, _, next_c, hqc, hfix_c⟩ := restrictNodes_tgt_ne_imp _ _ hne'
            obtain ⟨k, rfl⟩ : ∃ k : Fin n, var_c = xIdx k := by
              rcases eq_xIdx_or_yIdx_or_zIdx var_c with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact ⟨k, rfl⟩
              · simp at hfix_c
              · simp at hfix_c
            have hEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hqc⟩
            have hle : w.1 ≤ cz0.1 := by rw [← htgt]; exact restrictNodes_tgt_le _ _ cz0
            have hlt1 : w.1 < cz0.1 := Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
            have hlt2 : cz0.1 < uz.1 := (next_z false).isLt
            exact hno_x_all k ⟨by rw [hEq]; exact hlt1, by rw [hEq]; exact hlt2⟩
          have hcy0_eq_w : cy0 = w := by
            obtain ⟨varB, nextB, hstB, _, hB0⟩ := hcur_blk.2.2.2
            simp only [h2, ↓reduceDIte] at hB0
            obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_y hstB
            have htgt : (restrictNodes (fixX n false) B.nodes).2 cy0 = w := by
              rw [← hbr false]; exact hB0
            by_contra hne
            have hne' : (restrictNodes (fixX n false) B.nodes).2 cy0 ≠ cy0 := by
              rw [htgt]; exact Ne.symm hne
            obtain ⟨var_c, _, next_c, hqc, hfix_c⟩ := restrictNodes_tgt_ne_imp _ _ hne'
            obtain ⟨k, rfl⟩ : ∃ k : Fin n, var_c = xIdx k := by
              rcases eq_xIdx_or_yIdx_or_zIdx var_c with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact ⟨k, rfl⟩
              · simp at hfix_c
              · simp at hfix_c
            have hEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hqc⟩
            have hle : w.1 ≤ cy0.1 := by rw [← htgt]; exact restrictNodes_tgt_le _ _ cy0
            have hlt1 : w.1 < cy0.1 := Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
            have hlt2 : cy0.1 < uz.1 := ((next_y false).isLt).trans huy_lt_uz
            exact hno_x_all k ⟨by rw [hEq]; exact hlt1, by rw [hEq]; exact hlt2⟩
          -- Now `s0 = (1^n, 0^n, 0^n)` reaches `uz → w`, and `s1 = (1^n, 0^n, e_i)` reaches
          -- `uz → uy → w`! Contradiction with repaired Lemma 14(2)!
          let s0 := packXYZ' (onesVec (n := n)) zerosVec zerosVec
          let s1 := packXYZ' (onesVec (n := n)) zerosVec (unitVec i)
          have hr_s0_uz := (reachesOn_onesX_zerosYZ_zNode hoa hf i).2
          have hr_s1_uz := reachesOn_onesX_unitZ_zNode hoa hf (i := i) (j := i) le_rfl
          have hr_s0_w : ReachesOn B.nodes s0 B.start w := by
            refine reachesOn_trans hr_s0_uz (ReachesOn.step hst_z ?_)
            have hz0 : s0 (zIdx i) = false := by simp [s0]
            rw [hz0]; change ReachesOn B.nodes s0 cz0 w; rw [hcz0_eq_w]; exact ReachesOn.refl _
          have hr_s1_w : ReachesOn B.nodes s1 B.start w := by
            refine reachesOn_trans hr_s1_uz (ReachesOn.step hst_z ?_)
            have hz1 : s1 (zIdx i) = true := by simp [s1]
            rw [hz1]; change ReachesOn B.nodes s1 cz1 w; rw [hcz1_eq_uy]
            refine ReachesOn.step hst_y ?_
            have hy0 : s1 (yIdx i) = false := by simp [s1]
            rw [hy0]; change ReachesOn B.nodes s1 cy0 w; rw [hcy0_eq_w]; exact ReachesOn.refl _
          have hcons1 : ∀ var b, fixX n true var = some b → s0 var = b := by
            intro var b hv
            rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
            · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s0]
            · simp at hv
            · simp at hv
          have hcons1' : ∀ var b, fixX n true var = some b → s1 var = b := by
            intro var b hv
            rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
            · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s1]
            · simp at hv
            · simp at hv
          let t1 := (restrictNodes (fixX n true) B.nodes).2 w
          have hr_t1 : ReachesOn B1.nodes s0 B1.start t1 :=
            reachesOn_restrictNodes (fixX n true) B.nodes hcons1 hr_s0_w
          have ht1_eval := h14_2.2.1 t1 ⟨s0, fun r => by simp [s0], hr_t1⟩
          have ht1_lt : t1.1 < uz.1 :=
            (restrictNodes_tgt_le _ _ w).trans_lt (hw_lt_uy.trans huy_lt_uz)
          have hnot_mem : i ∉ remZ B1 t1 :=
            h14_2.2.2.2 uz i ((queriesAt_restrictNodes_iff _ _ _ _).mpr
              ⟨queriesAt_qNode hf (zIdx i), by simp⟩) t1 ht1_lt
          have hev_s1 : B.eval s1 = false := by
            change B.nodes.eval s1 B.start = false
            rw [reachesOn_eval hr_s1_w, ← eval_restrictNodes_tgt (fixX n true) B.nodes hcons1' w]
            change B1.nodes.eval s1 t1 = false
            rw [ht1_eval s1]
            refine decide_eq_false fun ⟨r, hr_mem, hzr⟩ => ?_
            have hri : r = i := by
              simp only [s1, packXYZ'_zIdx, unitVec_apply, decide_eq_true_eq] at hzr
              exact hzr
            subst hri
            exact hnot_mem hr_mem
          have hg1 := hf s1 true (by simp [s1])
          rw [hev_s1] at hg1
          cases hg1
        have hno_yz' : ∀ j : Fin n,
            ¬ (w.1 < (qNode B hf (yIdx j)).1 ∧ (qNode B hf (yIdx j)).1 < uy.1) ∧
            ¬ (w.1 < (qNode B hf (zIdx j)).1 ∧ (qNode B hf (zIdx j)).1 < uy.1) := by
          intro j
          have h := hno_gap idx hidx h2 j
          rwa [hb_y] at h
        obtain ⟨k, hk_nb, _⟩ := exists_x_neighbor_below hoa hf (v := yIdx i) (lo := w.1)
          hno_yz' hex_below
        have hlt_y : (qNode B hf (xIdx k)).1 < (qNode B hf (yIdx i)).1 :=
          (posOf_lt_iff hoa hf (yIdx i) (xIdx k)).mp (by omega)
        exact ⟨k, .inr hk_nb, hdag_vac k (.inr hlt_y)⟩
      · -- Last block (`idx + 1 = blocks.length`): there must exist an x-node below `uy`!
        have hex_below : ∃ k : Fin n, (qNode B hf (xIdx k)).1 < uy.1 := by
          by_contra hno_x
          push Not at hno_x
          -- No x-node is `< uy.1`, hence `cy0` cannot reach any x-node in `B`!
          have hno_x_sub : ∀ k : Fin n, xIdx k ∉ SubVars B.nodes cy0 := by
            intro k hmem_x
            obtain ⟨u, hur, hqu⟩ := mem_subVars.mp hmem_x
            have hu : qNode B hf (xIdx k) = u := qNode_eq_of_queriesAt hoa hf hqu
            have hle := reachable_le hur
            have hlt : cy0.1 < uy.1 := (next_y false).isLt
            have := hno_x k
            omega
          -- So `B.nodes.eval s1 cy0 = B.nodes.eval (with x=0^n) cy0 = B0.nodes.eval s1 (tgt_0 cy0)
          -- = false`!
          let s1 := packXYZ' (onesVec (n := n)) zerosVec (unitVec i)
          let s1_0 := packXYZ' zerosVec zerosVec (unitVec i)
          have heq_sub : B.nodes.eval s1 cy0 = B.nodes.eval s1_0 cy0 := by
            refine eval_eq_of_eq_on_subVars B.nodes cy0 fun var hvar => ?_
            rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact absurd hvar (hno_x_sub k)
            · simp [s1, s1_0]
            · simp [s1, s1_0]
          have hcons0 : ∀ var b, fixX n false var = some b → s1_0 var = b := by
            intro var b hv
            rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
            · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s1_0]
            · simp at hv
            · simp at hv
          obtain ⟨varB, nextB, hstB, _, hB0⟩ := hcur_blk.2.2.2
          simp only [h2, ↓reduceDIte] at hB0
          obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_y hstB
          have hcy0_false : B.nodes.eval s1 cy0 = false := by
            rw [heq_sub, ← eval_restrictNodes_tgt (fixX n false) B.nodes hcons0 cy0, ← hbr0 false]
            exact hB0 s1_0
          have hr_s1_uz := reachesOn_onesX_unitZ_zNode hoa hf (i := i) (j := i) le_rfl
          have hr_s1_cy0 : ReachesOn B.nodes s1 B.start cy0 := by
            refine reachesOn_trans hr_s1_uz (ReachesOn.step hst_z ?_)
            have hz1 : s1 (zIdx i) = true := by simp [s1]
            rw [hz1]; change ReachesOn B.nodes s1 cz1 cy0; rw [hcz1_eq_uy]
            refine ReachesOn.step hst_y ?_
            have hy0 : s1 (yIdx i) = false := by simp [s1]
            rw [hy0]; exact ReachesOn.refl _
          have hev_s1 : B.eval s1 = false := by
            change B.nodes.eval s1 B.start = false
            rw [reachesOn_eval hr_s1_cy0, hcy0_false]
          have hg1 := hf s1 true (by simp [s1])
          rw [hev_s1] at hg1
          cases hg1
        -- Pick the largest x-node strictly below `uy` -> immediate successor of `uy`!
        let S : Finset (Fin n) := Finset.univ.filter fun k => (qNode B hf (xIdx k)).1 < uy.1
        have hneS : S.Nonempty := by
          obtain ⟨k, hk⟩ := hex_below
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
        obtain ⟨k0, hk0_mem, hk0_max⟩ :=
          Finset.exists_max_image S (fun k => (qNode B hf (xIdx k)).1) hneS
        have hk0_lt : (qNode B hf (xIdx k0)).1 < uy.1 := (Finset.mem_filter.mp hk0_mem).2
        have hidx_last : idx = blocks.length - 1 := by omega
        have hpos_b : 0 < blocks.length := by omega
        have hlast_eq : blocks[blocks.length - 1].2.2 = uy := by simpa [hidx_last] using hb_y
        have hk0_nb : (posOf B hoa hf (yIdx i)).1 + 1 = (posOf B hoa hf (xIdx k0)).1 := by
          refine (posOf_succ_eq_iff hoa hf).mpr ⟨hk0_lt, fun v₃ ⟨h1, h2'⟩ => ?_⟩
          rcases eq_xIdx_or_yIdx_or_zIdx v₃ with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
          · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, h2'⟩
            have := hk0_max r hrS; omega
          · have hge := (hbounds hpos_b r).2.2.1
            rw [hlast_eq] at hge; omega
          · have hge := (hbounds hpos_b r).2.2.2
            rw [hlast_eq] at hge; omega
        exact ⟨k0, .inr hk0_nb, hdag_vac k0 (.inr hk0_lt)⟩

end Lemma15

end

end Papers.lipics_itcs_2025_54
