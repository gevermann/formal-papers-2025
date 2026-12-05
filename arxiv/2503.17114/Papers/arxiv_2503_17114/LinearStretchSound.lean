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

public import Papers.arxiv_2503_17114.LinearStretchCycle
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Soundness of the Linear-Stretch `Mon-NC⁰₃-Avoid` Solver

This module proves the loop invariant for `lsStep` and the unconditional soundness theorem
`solveMonNC03Avoid_avoids`: for every monotone `3`-local circuit `c` with `m > n`,
`solveMonNC03Avoid c` avoids the range of `c`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits

/-- Loop invariant for `lsStep`. -/
private def LSInv (c : MultiMonotoneCircuit) (st : LSState) : Prop :=
  let vm := st.1.1
  let active := st.1.2
  let outAssign := st.2.1
  let done := st.2.2
  ValidVarMap c.1 vm ∧
  (active.map fun g => g.1.1).Nodup ∧
  (∀ g ∈ active, g.1.1 < c.2.1 ∧ g.1.2.1 < c.1 ∧ g.1.2.2.1 < c.1 ∧ g.1.2.2.2 < c.1 ∧
    IsMonoTT3 g.2 ∧ ∀ p ∈ outAssign, p.1 ≠ g.1.1) ∧
  (∀ g ∈ active, ∀ (hj : g.1.1 < c.2.1) (hu : g.1.2.1 < c.1) (hv : g.1.2.2.1 < c.1)
    (hw : g.1.2.2.2 < c.1) (x : Fin c.1 → Bool),
      c.2.2.eval Monotone.interpretation x ⟨g.1.1, hj⟩ =
        evalTT3 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2.1, hv⟩) (x ⟨g.1.2.2.2, hw⟩)) ∧
  (∀ p ∈ outAssign, p.1 < c.2.1) ∧
  (outAssign.map Prod.fst).Nodup ∧
  (∀ x : Fin c.1 → Bool,
    (∀ p ∈ outAssign, ∀ hp : p.1 < c.2.1,
      c.2.2.eval Monotone.interpretation x ⟨p.1, hp⟩ = p.2) →
    ¬done ∧ VarMapSatisfied vm x) ∧
  (¬done → (activeRoots vm).length < active.length)

private theorem evalGateUnder_val_eq {n : ℕ} {vm : List VarVal} {g : Gate3} {x : Fin n → Bool}
    (hv : ValidVarMap n vm) (hs : VarMapSatisfied vm x)
    (hu : g.1.2.1 < n) (hv_i : g.1.2.2.1 < n) (hw_i : g.1.2.2.2 < n) :
    let rs := gateRoots vm g
    let a0 := if h : rs.getD 0 0 < n then x ⟨rs.getD 0 0, h⟩ else false
    let a1 := if h : rs.getD 1 0 < n then x ⟨rs.getD 1 0, h⟩ else false
    let a2 := if h : rs.getD 2 0 < n then x ⟨rs.getD 2 0, h⟩ else false
    evalTT3 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2.1, hv_i⟩) (x ⟨g.1.2.2.2, hw_i⟩) =
      evalGateUnder vm g a0 a1 a2 := by
  set rs := gateRoots vm g
  have hrs_nd : rs.Nodup := nodup_dedupNat _
  have hrs_le : rs.length ≤ 3 :=
    (List.toFinset_card_of_nodup hrs_nd).symm.le.trans
      ((Finset.card_le_card fun z hz =>
        List.mem_toFinset.mpr (mem_dedupNat.mp (List.mem_toFinset.mp hz))).trans
        ((List.toFinset_card_le _).trans
          (by rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp))))
  have hent : ∀ (i : ℕ) (hi : i < n),
      vm.getD i (false, (false, 0)) ∈
        [vm.getD g.1.2.1 (false, (false, 0)),
         vm.getD g.1.2.2.1 (false, (false, 0)),
         vm.getD g.1.2.2.2 (false, (false, 0))] →
      x ⟨i, hi⟩ = evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0)
        (if h : rs.getD 0 0 < n then x ⟨rs.getD 0 0, h⟩ else false)
        (if h : rs.getD 1 0 < n then x ⟨rs.getD 1 0, h⟩ else false)
        (if h : rs.getD 2 0 < n then x ⟨rs.getD 2 0, h⟩ else false)
        (vm.getD i (false, (false, 0))) := by
    intro i hi hmem_e
    have hsi := hs ⟨i, hi⟩
    rw [hsi, evalVarVal_eq_ite, evalEntryAt3_eq_ite]
    set e := vm.getD i (false, (false, 0))
    cases he1 : e.1
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hlt : e.2.2 < n := (hv.2 i hi he1).1
      simp only [hlt, ↓reduceDIte]
      have hmem_rs : e.2.2 ∈ rs := mem_dedupNat.mpr
        (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hmem_e, he1⟩, rfl⟩)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_rs
      have hidx3 : idx < 3 := by omega
      interval_cases idx
      · have h0 : rs.getD 0 0 = e.2.2 := by rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
        rw [h0]; simp only [beq_self_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
      · have h1 : rs.getD 1 0 = e.2.2 := by rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
        have hne01 : rs.getD 0 0 ≠ e.2.2 := by
          rw [List.getD_eq_getElem _ _ (by omega : 0 < rs.length), ← hidx_eq]
          intro heq
          have h01 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrs_nd
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, hidx_lt⟩) heq)
          dsimp only at h01; omega
        rw [h1]; simp only [beq_false_of_ne hne01.symm, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, hlt, ↓reduceDIte]
      · have h2 : rs.getD 2 0 = e.2.2 := by rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
        have hne02 : rs.getD 0 0 ≠ e.2.2 := by
          rw [List.getD_eq_getElem _ _ (by omega : 0 < rs.length), ← hidx_eq]
          intro heq
          have h02 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrs_nd
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, hidx_lt⟩) heq)
          dsimp only at h02; omega
        have hne12 : rs.getD 1 0 ≠ e.2.2 := by
          rw [List.getD_eq_getElem _ _ (by omega : 1 < rs.length), ← hidx_eq]
          intro heq
          have h12 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrs_nd
            (a₁ := ⟨1, by omega⟩) (a₂ := ⟨2, hidx_lt⟩) heq)
          dsimp only at h12; omega
        rw [h2]; simp only [beq_false_of_ne hne02.symm, beq_false_of_ne hne12.symm,
          Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
  dsimp only; rw [evalGateUnder_eq]
  rw [hent g.1.2.1 hu (by simp), hent g.1.2.2.1 hv_i (by simp), hent g.1.2.2.2 hw_i (by simp)]

private theorem lsInv_step {c : MultiMonotoneCircuit} {st : LSState} (hinv : LSInv c st) :
    LSInv c (lsStep c.1 c.2.1 st) ∧
      ((lsStep c.1 c.2.1 st).2.2 = true ∨ (lsStep c.1 c.2.1 st).1.2.length < st.1.2.length) := by
  obtain ⟨hvm, hnd_a, hg_bnd, hg_ev, hout_lt, hnd_o, hsound, hcnt⟩ := hinv
  cases hdone : st.2.2 with
  | true =>
    rw [lsStep_of_done hdone]
    exact ⟨⟨hvm, hnd_a, hg_bnd, hg_ev, hout_lt, hnd_o, hsound, hcnt⟩, Or.inl hdone⟩
  | false =>
    rw [lsStep_of_not_done hdone]
    have hcnt_lt : (activeRoots st.1.1).length < st.1.2.length := hcnt (by simp [hdone])
    cases h1 : st.1.2.find? fun g => (gate3Unreachable st.1.1 g).isSome with
    | some g =>
      dsimp only
      have hg_mem := List.mem_of_find?_eq_some h1
      have h1_p := List.find?_some h1
      obtain ⟨b, hb_eq⟩ := Option.isSome_iff_exists.mp h1_p
      obtain ⟨hj, hu, hv_i, hw_i, _, hdisj⟩ := hg_bnd g hg_mem
      refine ⟨⟨hvm, hnd_a.sublist (List.Sublist.map _ (List.filter_sublist)),
        fun h hh => ?_, fun h hh => hg_ev h (List.mem_filter.mp hh).1, ?_, ?_, ?_, by simp⟩,
        Or.inl rfl⟩
      · obtain ⟨hh_m, hh_ne⟩ := List.mem_filter.mp hh
        obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hg_bnd h hh_m
        refine ⟨h1', h2', h3', h4', h5', fun p hp => ?_⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Ne.symm (bne_iff_ne.mp hh_ne)
        · exact h6' p hp
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hj
        · exact hout_lt p hp
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hnd_o⟩
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
        exact hdisj p hp hpeq
      · intro x hx
        exfalso
        have hprev := hsound x fun p hp hlt => hx p (List.mem_cons_of_mem _ hp) hlt
        have hev_b : c.2.2.eval Monotone.interpretation x ⟨g.1.1, hj⟩ = b := by
          have hgt := hx (g.1.1, (gate3Unreachable st.1.1 g).getD false) List.mem_cons_self hj
          rw [hb_eq] at hgt; exact hgt
        rw [hg_ev g hg_mem hj hu hv_i hw_i x,
          evalGateUnder_val_eq hvm hprev.2 hu hv_i hw_i] at hev_b
        set rs := gateRoots st.1.1 g
        set t : Bool × (Bool × Bool) :=
          (if h : rs.getD 0 0 < c.1 then x ⟨rs.getD 0 0, h⟩ else false,
           (if h : rs.getD 1 0 < c.1 then x ⟨rs.getD 1 0, h⟩ else false,
            if h : rs.getD 2 0 < c.1 then x ⟨rs.getD 2 0, h⟩ else false))
        have ht_mem : t ∈ allTriplesBool := by
          change (t.1, (t.2.1, t.2.2)) ∈ allTriplesBool
          generalize t.1 = b0; generalize t.2.1 = b1; generalize t.2.2 = b2
          exact mem_allTriplesBool b0 b1 b2
        have hev_b' : evalGateUnder st.1.1 g t.1 t.2.1 t.2.2 = b := hev_b
        rw [gate3Unreachable_eq_ite] at hb_eq
        by_cases hf :
            (!(allTriplesBool.any fun u => evalGateUnder st.1.1 g u.1 u.2.1 u.2.2 == false)) = true
        · simp only [hf, ↓reduceIte, Option.some.injEq] at hb_eq
          subst hb_eq
          simp only [Bool.not_eq_true', List.any_eq_false] at hf
          have hft := hf t ht_mem
          rw [beq_iff_eq.mpr hev_b'] at hft; exact hft rfl
        · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at hb_eq
          by_cases ht' :
              (!(allTriplesBool.any fun u => evalGateUnder st.1.1 g u.1 u.2.1 u.2.2 == true)) = true
          · simp only [ht', ↓reduceIte, Option.some.injEq] at hb_eq
            subst hb_eq
            simp only [Bool.not_eq_true', List.any_eq_false] at ht'
            have htt := ht' t ht_mem
            rw [beq_iff_eq.mpr hev_b'] at htt; exact htt rfl
          · simp only [Bool.eq_false_iff.mpr ht', Bool.false_eq_true, ↓reduceIte] at hb_eq
            cases hb_eq
    | none =>
      cases h2 : st.1.2.find? fun g => (gate3Forcing st.1.1 g).isSome with
      | some g =>
        dsimp only
        have hg_mem := List.mem_of_find?_eq_some h2
        have h2_p := List.find?_some h2
        obtain ⟨⟨outB, ⟨rStar, valB⟩⟩, hf_eq⟩ := Option.isSome_iff_exists.mp h2_p
        obtain ⟨hj, hu, hv_i, hw_i, _, hdisj⟩ := hg_bnd g hg_mem
        rw [gate3Forcing_eq_find] at hf_eq
        obtain ⟨cand, hcand_eq, hcand_map⟩ := Option.map_eq_some_iff.mp hf_eq
        have hcand_p := List.find?_some hcand_eq
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcand_p
        obtain ⟨hpos_lt, hcand_all⟩ := hcand_p
        have hr_eq : rStar = (gateRoots st.1.1 g).getD cand.2.1 0 :=
          (congrArg (fun p => p.2.1) hcand_map).symm
        have hout_eq : outB = cand.1 := (congrArg Prod.fst hcand_map).symm
        have hval_eq : valB = cand.2.2 := (congrArg (fun p => p.2.2) hcand_map).symm
        have hr_ar : rStar ∈ activeRoots st.1.1 := by
          rw [hr_eq, List.getD_eq_getElem _ _ hpos_lt]
          set r0 := (gateRoots st.1.1 g)[cand.2.1]'hpos_lt
          have hmem_rs : r0 ∈ gateRoots st.1.1 g := List.getElem_mem hpos_lt
          rw [gateRoots_eq_dedupNat] at hmem_rs
          rw [mem_dedupNat, List.mem_map] at hmem_rs
          obtain ⟨e, he_f, he_r⟩ := hmem_rs
          obtain ⟨he_in, he1⟩ := List.mem_filter.mp he_f
          rw [← he_r]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
          rcases he_in with rfl | rfl | rfl
          · exact (mem_activeRoots_iff hvm).mpr (hvm.2 _ hu he1)
          · exact (mem_activeRoots_iff hvm).mpr (hvm.2 _ hv_i he1)
          · exact (mem_activeRoots_iff hvm).mpr (hvm.2 _ hw_i he1)
        have hr_lt : rStar < c.1 := ((mem_activeRoots_iff hvm).mp hr_ar).1
        obtain ⟨hvm', hlen_ar⟩ := validVarMap_setRootConst hvm hr_ar valB
        have hf_getD :
            (gate3Forcing st.1.1 g).getD (false, (0, false)) = (outB, (rStar, valB)) := by
          rw [gate3Forcing_eq_find, hf_eq]; rfl
        have hact_len : (st.1.2.filter fun h => h.1.1 != g.1.1).length + 1 = st.1.2.length := by
          have hcnt_eq : (st.1.2.filter fun h => h.1.1 == g.1.1).length = 1 := by
            have hmap : ((st.1.2.filter fun h => h.1.1 == g.1.1).map fun h => h.1.1) =
                (st.1.2.map fun h => h.1.1).filter (· == g.1.1) := by rw [List.filter_map]; rfl
            rw [← List.length_map (f := fun h : Gate3 => h.1.1), hmap,
              ← List.count_eq_length_filter, List.Nodup.count hnd_a]
            simp only [List.mem_map_of_mem hg_mem, ↓reduceIte]
          have hp := length_filter_compl st.1.2 (fun h => h.1.1 != g.1.1)
          have hn : (st.1.2.filter fun h => !((h.1.1 != g.1.1) : Bool)) =
              st.1.2.filter fun h => h.1.1 == g.1.1 := by congr 1; funext h; simp [bne]
          rw [hn, hcnt_eq] at hp; exact hp
        rw [hf_getD]
        refine ⟨⟨hvm', hnd_a.sublist (List.Sublist.map _ (List.filter_sublist)),
          fun h hh => ?_, fun h hh => hg_ev h (List.mem_filter.mp hh).1, ?_, ?_, ?_, ?_⟩,
          Or.inr (by omega)⟩
        · obtain ⟨hh_m, hh_ne⟩ := List.mem_filter.mp hh
          obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hg_bnd h hh_m
          refine ⟨h1', h2', h3', h4', h5', fun p hp => ?_⟩
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact Ne.symm (bne_iff_ne.mp hh_ne)
          · exact h6' p hp
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hj
          · exact hout_lt p hp
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, hnd_o⟩
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
          exact hdisj p hp hpeq
        · intro x hx
          have hprev := hsound x fun p hp hlt => hx p (List.mem_cons_of_mem _ hp) hlt
          refine ⟨by simp, ?_⟩
          have hev_out : c.2.2.eval Monotone.interpretation x ⟨g.1.1, hj⟩ = cand.1 := by
            rw [← hout_eq]; exact hx (g.1.1, outB) List.mem_cons_self hj
          rw [hg_ev g hg_mem hj hu hv_i hw_i x,
            evalGateUnder_val_eq hvm hprev.2 hu hv_i hw_i] at hev_out
          set rs := gateRoots st.1.1 g
          set t : Bool × (Bool × Bool) :=
            (if h : rs.getD 0 0 < c.1 then x ⟨rs.getD 0 0, h⟩ else false,
             (if h : rs.getD 1 0 < c.1 then x ⟨rs.getD 1 0, h⟩ else false,
              if h : rs.getD 2 0 < c.1 then x ⟨rs.getD 2 0, h⟩ else false))
          have ht_mem : t ∈ allTriplesBool := by
            change (t.1, (t.2.1, t.2.2)) ∈ allTriplesBool
            generalize t.1 = b0; generalize t.2.1 = b1; generalize t.2.2 = b2
            exact mem_allTriplesBool b0 b1 b2
          have hev_out' : evalGateUnder st.1.1 g t.1 t.2.1 t.2.2 = cand.1 := hev_out
          have hall := hcand_all t ht_mem
          simp only [hev_out', beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
          have hcand_pos : cand.2.1 < 3 := by
            have hm := List.mem_of_find?_eq_some hcand_eq
            rcases mem_forcing3Cands_iff.mp hm with h | h | h <;> omega
          have hxr : x ⟨rStar, hr_lt⟩ = valB := by
            rw [hval_eq, ← hall]
            interval_cases cand.2.1
            · simp only [tripleCoord_zero, t]
              have hlt0 : rs.getD 0 0 < c.1 := hr_eq ▸ hr_lt
              simp only [hlt0, ↓reduceDIte]; congr 1; exact Fin.ext hr_eq
            · simp only [tripleCoord_one, t]
              have hlt1 : rs.getD 1 0 < c.1 := hr_eq ▸ hr_lt
              simp only [hlt1, ↓reduceDIte]; congr 1; exact Fin.ext hr_eq
            · simp only [tripleCoord_two, t]
              have hlt2 : rs.getD 2 0 < c.1 := hr_eq ▸ hr_lt
              simp only [hlt2, ↓reduceDIte]; congr 1; exact Fin.ext hr_eq
          exact varMapSatisfied_setRootConst hvm hprev.2 hr_lt hxr
        · intro _; dsimp only; omega
      | none =>
        -- Case 3: every active gate is signed `Maj_3` on 3 distinct active roots.
        have hmaj_all : ∀ g ∈ st.1.2,
            let eu := st.1.1.getD g.1.2.1 (false, (false, 0))
            let ev := st.1.1.getD g.1.2.2.1 (false, (false, 0))
            let ew := st.1.1.getD g.1.2.2.2 (false, (false, 0))
            eu.1 = true ∧ ev.1 = true ∧ ew.1 = true ∧
              eu.2.2 ≠ ev.2.2 ∧ eu.2.2 ≠ ew.2.2 ∧ ev.2.2 ≠ ew.2.2 ∧ g.2 = maj3TT := by
          intro g hg
          have hunr : gate3Unreachable st.1.1 g = none :=
            Option.not_isSome_iff_eq_none.mp (by simpa using List.find?_eq_none.mp h1 g hg)
          have hfrc : gate3Forcing st.1.1 g = none :=
            Option.not_isSome_iff_eq_none.mp (by simpa using List.find?_eq_none.mp h2 g hg)
          exact gate3_is_signed_maj3_of_no_elim (hg_bnd g hg).2.2.2.2.1 hunr hfrc
        have hG_dense : ValidDense (buildMaj3WGraph c.1 c.2.1 st.1.1 st.1.2) :=
          validDense_buildMaj3WGraph hvm hnd_a
            (fun g hg => ⟨(hg_bnd g hg).1, (hg_bnd g hg).2.1, (hg_bnd g hg).2.2.1,
              (hg_bnd g hg).2.2.2.1⟩) hcnt_lt hmaj_all
        obtain ⟨cyc, hcyc_eq, hcyc_ok⟩ := findZeroMod4Cycle_spec hG_dense
        rw [hcyc_eq]
        dsimp only
        have hcyc_guard :
            (cyc.length ≤ st.1.2.length * 2 && cyc.all (fun v => decide (v < c.1 + c.2.1))) =
              true := by
          have hsub_len : cyc.length ≤ (buildMaj3WGraph c.1 c.2.1 st.1.1 st.1.2).1.length :=
            List.Nodup.length_le_of_subset hcyc_ok.1.2.1 hcyc_ok.1.2.2.1
          have hG_vlen : (buildMaj3WGraph c.1 c.2.1 st.1.1 st.1.2).1.length =
              (activeRoots st.1.1).length + st.1.2.length := by
            simp [buildMaj3WGraph_fst]
          rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          refine ⟨by omega, fun v hv => decide_eq_true ?_⟩
          have hvG := hcyc_ok.1.2.2.1 v hv
          have hv_lt := hG_dense.1.2.1 v hvG
          have hcl : (buildMaj3WGraph c.1 c.2.1 st.1.1 st.1.2).2.1.length = c.1 + c.2.1 := by
            simp [buildMaj3WGraph_color]
          omega
        simp only [hcyc_guard, ↓reduceIte]
        obtain ⟨hrecs_2, hrecs_gnd, hrecs_xnd, hrecs_mem, hrecs_force⟩ :=
          cycleStepRecords_spec hvm hnd_a
            (fun g hg => ⟨(hg_bnd g hg).1, (hg_bnd g hg).2.1, (hg_bnd g hg).2.2.1,
              (hg_bnd g hg).2.2.2.1⟩) hmaj_all hcyc_ok
        set recs := cycleStepRecords c.1 st.1.1 st.1.2 cyc
        set x0 := recs.head?.elim 0 fun r => r.2.1.1
        set vm1 := (recs.drop 1).foldl (fun vm r => setRootEquiv vm r.2.1.1 r.2.1.2 x0) st.1.1
        have hx0_ar : x0 ∈ activeRoots st.1.1 := by
          cases hr : recs with
          | nil => simp [hr] at hrecs_2
          | cons r0 rs =>
            simp only [x0, hr, List.head?_cons, Option.elim_some]
            exact (hrecs_mem r0 (by simp [hr])).2.1
        have hvm1_spec : ValidVarMap c.1 vm1 ∧
            (activeRoots vm1).length + (recs.length - 1) = (activeRoots st.1.1).length ∧
            (∀ r ∈ activeRoots st.1.1, (vm1.getD r (false, (false, 0))).1 = true) ∧
            (∀ (x : Fin c.1 → Bool), VarMapSatisfied st.1.1 x →
              (∀ (hx0 : x0 < c.1), ∀ r ∈ recs, ∀ hxk : r.2.1.1 < c.1,
                x ⟨r.2.1.1, hxk⟩ = (x ⟨x0, hx0⟩ == r.2.1.2)) →
              VarMapSatisfied vm1 x) := by
          have hdrop_nd : ((recs.drop 1).map fun r => r.2.1.1).Nodup ∧
              ∀ r ∈ recs.drop 1, r.2.1.1 ≠ x0 ∧ r.2.1.1 ∈ activeRoots st.1.1 := by
            cases hr : recs with
            | nil => simp [hr] at hrecs_2
            | cons r0 rs =>
              rw [hr, List.map_cons, List.nodup_cons] at hrecs_xnd
              simp only [List.drop_succ_cons, List.drop_zero, x0, hr, List.head?_cons,
                Option.elim_some]
              refine ⟨hrecs_xnd.2, fun r hrm =>
                ⟨fun heq => hrecs_xnd.1 (List.mem_map.mpr ⟨r, hrm, heq⟩),
                 (hrecs_mem r (by simp [hr, hrm])).2.1⟩⟩
          have hfold1 : ∀ (l : List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)))) (vm0 : List VarVal),
              ValidVarMap c.1 vm0 → x0 ∈ activeRoots vm0 →
              (l.map fun r => r.2.1.1).Nodup →
              (∀ r ∈ l, r.2.1.1 ≠ x0 ∧ r.2.1.1 ∈ activeRoots vm0) →
              (∀ u ∈ activeRoots st.1.1, (vm0.getD u (false, (false, 0))).1 = true) →
              let vmf := l.foldl (fun vm r => setRootEquiv vm r.2.1.1 r.2.1.2 x0) vm0
              ValidVarMap c.1 vmf ∧
                (activeRoots vmf).length + l.length = (activeRoots vm0).length ∧
                (∀ u ∈ activeRoots st.1.1, (vmf.getD u (false, (false, 0))).1 = true) ∧
                (∀ (x : Fin c.1 → Bool), VarMapSatisfied vm0 x →
                  (∀ (hx0 : x0 < c.1), ∀ r ∈ l, ∀ hxk : r.2.1.1 < c.1,
                    x ⟨r.2.1.1, hxk⟩ = (x ⟨x0, hx0⟩ == r.2.1.2)) →
                  VarMapSatisfied vmf x) := by
            intro l
            induction l with
            | nil =>
              intro vm0 h0 _ _ _ hal
              exact ⟨h0, by simp, hal, fun _ hs _ => hs⟩
            | cons r rs ihr =>
              intro vm0 h0 hx0_0 hnd_l hsub_l hal
              obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd_l
              obtain ⟨hr_ne, hr_ar⟩ := hsub_l r List.mem_cons_self
              obtain ⟨hv1, hl1, hkeep1⟩ :=
                validVarMap_setRootEquiv h0 hx0_0 hr_ar hr_ne.symm r.2.1.2
              have hx0_1 : x0 ∈ activeRoots (setRootEquiv vm0 r.2.1.1 r.2.1.2 x0) :=
                hkeep1 x0 hx0_0 hr_ne.symm
              have hsub_rs : ∀ r' ∈ rs, r'.2.1.1 ≠ x0 ∧
                  r'.2.1.1 ∈ activeRoots (setRootEquiv vm0 r.2.1.1 r.2.1.2 x0) := by
                intro r' hr'
                obtain ⟨hne', har'⟩ := hsub_l r' (List.mem_cons_of_mem _ hr')
                have hne_rr' : r'.2.1.1 ≠ r.2.1.1 :=
                  fun h => hr_not (List.mem_map.mpr ⟨r', hr', h⟩)
                exact ⟨hne', hkeep1 _ har' hne_rr'⟩
              have hal1 : ∀ u ∈ activeRoots st.1.1,
                  ((setRootEquiv vm0 r.2.1.1 r.2.1.2 x0).getD u (false, (false, 0))).1 = true := by
                intro u hu_ar
                have hu_lt : u < c.1 := ((mem_activeRoots_iff hvm).mp hu_ar).1
                rw [getD_setRootEquiv h0 _ _ _ hu_lt]
                dsimp only
                split_ifs
                · rfl
                · exact hal u hu_ar
              obtain ⟨hvf, hlf, half, hsf⟩ := ihr _ hv1 hx0_1 hnd_rs hsub_rs hal1
              refine ⟨hvf, by simp only [List.foldl_cons, List.length_cons]; omega, half,
                fun x hs0 hrel => ?_⟩
              have hx0_lt : x0 < c.1 := ((mem_activeRoots_iff h0).mp hx0_0).1
              have hr_lt : r.2.1.1 < c.1 := ((mem_activeRoots_iff h0).mp hr_ar).1
              have hs1 := varMapSatisfied_setRootEquiv h0 hs0 hx0_lt hr_lt
                (hrel hx0_lt r List.mem_cons_self hr_lt)
              exact hsf x hs1 fun hx0' r' hr' => hrel hx0' r' (List.mem_cons_of_mem _ hr')
          have h1 := hfold1 (recs.drop 1) st.1.1 hvm hx0_ar hdrop_nd.1 hdrop_nd.2
            (fun u hu => by rw [((mem_activeRoots_iff hvm).mp hu).2])
          have hdrop_len : (recs.drop 1).length = recs.length - 1 := List.length_drop
          rw [hdrop_len] at h1
          exact ⟨h1.1, h1.2.1, h1.2.2.1, fun x hs hrel =>
            h1.2.2.2 x hs fun hx0 r hr => hrel hx0 r (List.mem_of_mem_drop hr)⟩
        have hstep2_spec :
            let res := applyCycleForcing st.1.1 recs
            ValidVarMap c.1 res.1 ∧
            (res.2 = false → (activeRoots res.1).length + 1 ≤ (activeRoots vm1).length) ∧
            (∀ (x : Fin c.1 → Bool), VarMapSatisfied vm1 x →
              (∀ r ∈ recs, ∀ huk : r.2.2.1 < c.1, x ⟨r.2.2.1, huk⟩ = r.2.2.2) →
              res.2 = false ∧ VarMapSatisfied res.1 x) := by
          have hfold2 : ∀ (l : List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))))
              (vm0 : List VarVal) (conf0 : Bool),
              ValidVarMap c.1 vm0 →
              (∀ r ∈ l, r.2.2.1 < c.1) →
              let res := l.foldl (fun (s : List VarVal × Bool) r =>
                if s.2 then s
                else
                  let e := s.1.getD r.2.2.1 (false, (false, 0))
                  if !e.1 then if e.2.1 == r.2.2.2 then s else (s.1, true)
                  else (setRootConst s.1 e.2.2 (r.2.2.2 == e.2.1), false)) (vm0, conf0)
              ValidVarMap c.1 res.1 ∧
                (res.2 = false → (activeRoots res.1).length ≤ (activeRoots vm0).length) ∧
                (∀ (x : Fin c.1 → Bool), conf0 = false → VarMapSatisfied vm0 x →
                  (∀ r ∈ l, ∀ huk : r.2.2.1 < c.1, x ⟨r.2.2.1, huk⟩ = r.2.2.2) →
                  res.2 = false ∧ VarMapSatisfied res.1 x) := by
            intro l
            induction l with
            | nil =>
              intro vm0 conf0 hv0 _
              exact ⟨hv0, fun _ => le_rfl, fun _ hc hs _ => ⟨hc, hs⟩⟩
            | cons r rs ihr =>
              intro vm0 conf0 hv0 hl_lt
              simp only [List.foldl_cons]
              cases conf0 with
              | true =>
                simp only [↓reduceIte]
                obtain ⟨h1, h2, _⟩ := ihr vm0 true hv0 fun r' hr' =>
                  hl_lt r' (List.mem_cons_of_mem _ hr')
                exact ⟨h1, h2, fun _ hcf => by cases hcf⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hru_lt : r.2.2.1 < c.1 := hl_lt r List.mem_cons_self
                set e := vm0.getD r.2.2.1 (false, (false, 0))
                cases he1 : e.1 with
                | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  by_cases heq : e.2.1 = r.2.2.2
                  · simp only [heq, beq_self_eq_true, ↓reduceIte]
                    obtain ⟨h1, h2, h3⟩ := ihr vm0 false hv0 fun r' hr' =>
                      hl_lt r' (List.mem_cons_of_mem _ hr')
                    exact ⟨h1, h2, fun x _ hs hrel =>
                      h3 x rfl hs fun r' hr' => hrel r' (List.mem_cons_of_mem _ hr')⟩
                  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨h1, h2, _⟩ := ihr vm0 true hv0 fun r' hr' =>
                      hl_lt r' (List.mem_cons_of_mem _ hr')
                    refine ⟨h1, h2, fun x _ hs hrel => ?_⟩
                    exfalso
                    have hxu := hs ⟨r.2.2.1, hru_lt⟩
                    change x ⟨r.2.2.1, hru_lt⟩ = evalVarVal x e at hxu
                    simp only [evalVarVal_eq_ite, he1, Bool.false_eq_true, ↓reduceIte] at hxu
                    exact heq (hxu.symm.trans (hrel r List.mem_cons_self hru_lt))
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hr_ar : e.2.2 ∈ activeRoots vm0 :=
                    (mem_activeRoots_iff hv0).mpr (hv0.2 _ hru_lt he1)
                  have hre_lt : e.2.2 < c.1 := (hv0.2 _ hru_lt he1).1
                  obtain ⟨hv1, hl1⟩ := validVarMap_setRootConst hv0 hr_ar (r.2.2.2 == e.2.1)
                  obtain ⟨h1, h2, h3⟩ := ihr _ false hv1 fun r' hr' =>
                    hl_lt r' (List.mem_cons_of_mem _ hr')
                  refine ⟨h1, fun hf => (h2 hf).trans (by omega), fun x _ hs hrel => ?_⟩
                  have hxu := hs ⟨r.2.2.1, hru_lt⟩
                  change x ⟨r.2.2.1, hru_lt⟩ = evalVarVal x e at hxu
                  have hxe : x ⟨e.2.2, hre_lt⟩ = (r.2.2.2 == e.2.1) := by
                    have hrval := hrel r List.mem_cons_self hru_lt
                    simp only [evalVarVal_eq_ite, he1, ↓reduceIte] at hxu
                    simp only [hre_lt, ↓reduceDIte] at hxu
                    rw [hrval] at hxu
                    revert hxu
                    generalize x ⟨e.2.2, hre_lt⟩ = bx; generalize e.2.1 = bp
                    generalize r.2.2.2 = br
                    cases bx <;> cases bp <;> cases br <;> decide
                  exact h3 x rfl (varMapSatisfied_setRootConst hv0 hs hre_lt hxe)
                    fun r' hr' => hrel r' (List.mem_cons_of_mem _ hr')
          cases hrl : recs with
          | nil => simp [hrl] at hrecs_2
          | cons r0 rs =>
            have hr0_ar : r0.2.2.1 ∈ activeRoots st.1.1 := (hrecs_mem r0 (by simp [hrl])).2.2
            have hr0_lt : r0.2.2.1 < c.1 := ((mem_activeRoots_iff hvm).mp hr0_ar).1
            have hr0_live : (vm1.getD r0.2.2.1 (false, (false, 0))).1 = true :=
              hvm1_spec.2.2.1 r0.2.2.1 hr0_ar
            set e0 := vm1.getD r0.2.2.1 (false, (false, 0))
            have he0_ar : e0.2.2 ∈ activeRoots vm1 :=
              (mem_activeRoots_iff hvm1_spec.1).mpr (hvm1_spec.1.2 _ hr0_lt hr0_live)
            have he0_lt : e0.2.2 < c.1 := (hvm1_spec.1.2 _ hr0_lt hr0_live).1
            obtain ⟨hv2, hl2⟩ := validVarMap_setRootConst hvm1_spec.1 he0_ar (r0.2.2.2 == e0.2.1)
            obtain ⟨h1, h2, h3⟩ := hfold2 rs
              (setRootConst vm1 e0.2.2 (r0.2.2.2 == e0.2.1)) false hv2
              (fun r' hr' =>
                ((mem_activeRoots_iff hvm).mp (hrecs_mem r' (by simp [hrl, hr'])).2.2).1)
            have happ_eq : applyCycleForcing st.1.1 (r0 :: rs) =
                rs.foldl (fun (s : List VarVal × Bool) r =>
                  if s.2 then s
                  else
                    let e := s.1.getD r.2.2.1 (false, (false, 0))
                    if !e.1 then if e.2.1 == r.2.2.2 then s else (s.1, true)
                    else (setRootConst s.1 e.2.2 (r.2.2.2 == e.2.1), false))
                  (setRootConst vm1 e0.2.2 (r0.2.2.2 == e0.2.1), false) := by
              rw [applyCycleForcing_eq_foldl]; dsimp only
              have hvm1_eq : (List.foldl (fun vm r => setRootEquiv vm r.2.1.1 r.2.1.2
                  ((r0 :: rs).head?.elim 0 fun r => r.2.1.1)) st.1.1 ((r0 :: rs).drop 1)) =
                  vm1 := by
                rw [← hrl]
              rw [hvm1_eq, List.foldl_cons]
              simp only [Bool.false_eq_true, ↓reduceIte, e0, hr0_live, Bool.not_true]
            rw [happ_eq]
            refine ⟨h1, fun hf => by have := h2 hf; omega, fun x hs1 hrel => ?_⟩
            have hxu0 := hs1 ⟨r0.2.2.1, hr0_lt⟩
            change x ⟨r0.2.2.1, hr0_lt⟩ = evalVarVal x e0 at hxu0
            have hxe0 : x ⟨e0.2.2, he0_lt⟩ = (r0.2.2.2 == e0.2.1) := by
              have hrval := hrel r0 (by simp) hr0_lt
              simp only [evalVarVal_eq_ite, hr0_live, ↓reduceIte] at hxu0
              simp only [he0_lt, ↓reduceDIte] at hxu0
              rw [hrval] at hxu0
              revert hxu0
              generalize x ⟨e0.2.2, he0_lt⟩ = bx; generalize e0.2.1 = bp
              generalize r0.2.2.2 = br
              cases bx <;> cases bp <;> cases br <;> decide
            exact h3 x rfl (varMapSatisfied_setRootConst hvm1_spec.1 hs1 he0_lt hxe0)
              fun r' hr' => hrel r' (by simp [hr'])
        set usedIds := recs.map fun r => r.1.1
        have hact_len : (st.1.2.filter fun h => !usedIds.contains h.1.1).length + recs.length =
            st.1.2.length := by
          have hcnt_used :
              (st.1.2.filter fun h => usedIds.contains h.1.1).length = recs.length := by
            have hmap : ((st.1.2.filter fun h => usedIds.contains h.1.1).map fun h => h.1.1) =
                (st.1.2.map fun h => h.1.1).filter (fun id => usedIds.contains id) := by
              rw [List.filter_map]; rfl
            rw [← List.length_map (f := fun h : Gate3 => h.1.1), hmap]
            have hnd_f := hnd_a.filter (fun id => usedIds.contains id)
            rw [← List.toFinset_card_of_nodup hnd_f, ← List.length_map (f := fun r => r.1.1),
              ← List.toFinset_card_of_nodup hrecs_gnd]
            congr 1; ext id
            simp only [List.mem_toFinset, List.mem_filter, List.contains_iff_mem,
              and_iff_right_iff_imp]
            intro hid
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hid
            obtain ⟨g, hg, hgid⟩ := (hrecs_mem r hr).1
            exact List.mem_map.mpr ⟨g, hg, hgid⟩
          have hp := length_filter_compl st.1.2 (fun h => !usedIds.contains h.1.1)
          have hn : (st.1.2.filter fun h => !(!usedIds.contains h.1.1)) =
              st.1.2.filter fun h => usedIds.contains h.1.1 := by congr 1; funext h; simp
          rw [hn, hcnt_used] at hp; exact hp
        refine ⟨⟨hstep2_spec.1, hnd_a.sublist (List.Sublist.map _ (List.filter_sublist)),
          fun h hh => ?_, fun h hh => hg_ev h (List.mem_filter.mp hh).1, ?_, ?_, ?_, ?_⟩,
          Or.inr (by omega)⟩
        · obtain ⟨hh_m, hh_nu⟩ := List.mem_filter.mp hh
          obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hg_bnd h hh_m
          refine ⟨h1', h2', h3', h4', h5', fun p hp => ?_⟩
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
            intro heq
            simp only [Bool.not_eq_true', Bool.eq_false_iff] at hh_nu
            exact hh_nu (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r, hr, heq⟩))
          · exact h6' p hp
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
            obtain ⟨g, hg, hgid⟩ := (hrecs_mem r hr).1
            rw [← hgid]; exact (hg_bnd g hg).1
          · exact hout_lt p hp
        · rw [List.map_append, List.map_map, List.nodup_append]
          refine ⟨hrecs_gnd, hnd_o, fun id1 h1' id2 h2' heq => ?_⟩
          subst heq
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1'
          obtain ⟨g, hg, hgid⟩ := (hrecs_mem r hr).1
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h2'
          exact (hg_bnd g hg).2.2.2.2.2 p hp (hpeq.trans hgid.symm)
        · intro x hx
          have hprev := hsound x fun p hp hlt => hx p (List.mem_append_right _ hp) hlt
          obtain ⟨hx0_lt, hxk_eq, huk_eq⟩ :=
            hrecs_force x hprev.2 fun r hr g hg hgid hu hv_i hw_i => by
              have hj : g.1.1 < c.2.1 := (hg_bnd g hg).1
              rw [← hg_ev g hg hj hu hv_i hw_i x]
              have hmem_p : r.1 ∈ recs.map Prod.fst ++ st.2.1 :=
                List.mem_append_left _ (List.mem_map_of_mem hr)
              have h1 := hx r.1 hmem_p (hgid ▸ hj)
              simpa [hgid] using h1
          have hvm1_sat : VarMapSatisfied vm1 x := hvm1_spec.2.2.2 x hprev.2 fun _ => hxk_eq
          obtain ⟨hcf, hsat'⟩ := hstep2_spec.2.2 x hvm1_sat huk_eq
          exact ⟨by simp [hcf], hsat'⟩
        · intro hnd_conf
          have hcf : (applyCycleForcing st.1.1 recs).2 = false := Bool.eq_false_iff.mpr hnd_conf
          have h2 := hstep2_spec.2.1 hcf
          have h1 := hvm1_spec.2.1
          dsimp only; omega

/-- **Soundness of `solveMonNC03Avoid`**: for every monotone `3`-local circuit `c` with `m > n`,
`solveMonNC03Avoid c` avoids the range of `c`. -/
theorem solveMonNC03Avoid_avoids (c : MultiMonotoneCircuit)
    (hm : c.1 < c.2.1) (hnc : IsMonNC0 3 c.2.2) :
    AvoidsRange c.2.2 Monotone.interpretation (solveMonNC03Avoid c) := by
  rw [solveMonNC03Avoid_eq_ite]
  by_cases hn0 : c.1 = 0
  · simp only [hn0, beq_self_eq_true, ↓reduceIte]
    exact bruteForceAvoid_avoids Monotone.interpretation c (by omega) hm
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    have hn_pos : 0 < c.1 := Nat.pos_of_ne_zero hn0
    set initVM := (List.range c.1).map fun i => (true, (true, i))
    set init : LSState := ((initVM, extractAllGate3 c), ([], false))
    have hinv_0 : LSInv c init := by
      refine ⟨validVarMap_init c.1, ?_, ?_, ?_, by simp [init], List.nodup_nil, ?_, ?_⟩
      · have : ((extractAllGate3 c).map fun g => g.1.1) = List.range c.2.1 := by
          exact map_outIdx_extractAllGate3 c
        rw [this]; exact List.nodup_range
      · intro g hg
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        have hj' : j < c.2.1 := List.mem_range.mp hj
        obtain ⟨h1, hmo, hu, hv, hw, _⟩ := evalTT3_extractGate3 c hn_pos hnc ⟨j, hj'⟩
        exact ⟨by simpa [h1] using hj', hu, hv, hw, hmo, by simp [init]⟩
      · intro g hg hj hu hv hw x
        obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hg
        have hj' : j < c.2.1 := List.mem_range.mp hj_r
        exact (evalTT3_extractGate3 c hn_pos hnc ⟨j, hj'⟩).2.2.2.2.2 x
      · intro x _; exact ⟨by simp [init], varMapSatisfied_init x⟩
      · intro _
        have hflt : activeRoots initVM = List.range c.1 := by
          rw [activeRoots_eq_filter]
          rw [show initVM.length = c.1 by simp [initVM]]
          refine List.filter_eq_self.mpr fun i hi => ?_
          have hi' : i < c.1 := List.mem_range.mp hi
          rw [isActiveRoot_iff (validVarMap_init c.1) hi',
            List.getD_eq_getElem _ _ (by simp [hi'])]
          simp
        rw [hflt, List.length_range]
        simp only [init, length_extractAllGate3]
        exact hm
    have hiter : ∀ k, LSInv c ((lsStep c.1 c.2.1)^[k] init) ∧
        (((lsStep c.1 c.2.1)^[k] init).2.2 = true ∨
          ((lsStep c.1 c.2.1)^[k] init).1.2.length + k ≤ c.2.1) := by
      intro k
      induction k with
      | zero => exact ⟨hinv_0, Or.inr (by simp [init])⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨hinv_k, hprog_k⟩ := ih
        obtain ⟨hinv_s, hstep_s⟩ := lsInv_step hinv_k
        refine ⟨hinv_s, ?_⟩
        rcases hstep_s with hdone | hlt
        · exact Or.inl hdone
        · rcases hprog_k with hd_k | hle_k
          · left; rw [lsStep_of_done hd_k]; exact hd_k
          · right; omega
    obtain ⟨hfin_inv, hfin_prog⟩ := hiter c.2.1
    set st := (lsStep c.1 c.2.1)^[c.2.1] init
    have hdone : st.2.2 = true := by
      rcases hfin_prog with hd | hle
      · exact hd
      · by_contra hnd
        have hcnt := hfin_inv.2.2.2.2.2.2.2 hnd
        omega
    obtain ⟨_, _, _, _, hout_lt, hnd_o, hsound, _⟩ := hfin_inv
    refine ⟨length_boolListOfAssign _ _, fun x hx => ?_⟩
    have hout_ok : ∀ p ∈ st.2.1, ∀ hp : p.1 < c.2.1,
        c.2.2.eval Monotone.interpretation x ⟨p.1, hp⟩ = p.2 := by
      intro p hp hp_lt
      have h1 := congrArg (fun l => l.getD p.1 false) hx
      rw [List.getD_eq_getElem _ _ (by simp [hp_lt]), List.getElem_ofFn,
        List.getD_eq_getElem _ _ (by simp [hp_lt]), getElem_boolListOfAssign hp_lt] at h1
      rw [h1]
      cases hf : st.2.1.find? fun q => q.1 == p.1 with
      | none =>
        exact absurd (by simp : (p.1 == p.1) = true)
          (by simpa using List.find?_eq_none.mp hf p hp)
      | some q =>
        have hq_m := List.mem_of_find?_eq_some hf
        have hf_p := List.find?_some hf
        have hq_eq : q.1 = p.1 := beq_iff_eq.mp hf_p
        obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp hq_m
        obtain ⟨i2, hi2, hi2_eq⟩ := List.mem_iff_getElem.mp hp
        have hidx : i1 = i2 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_o
          (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩)
          (by simp [hi1_eq, hi2_eq, hq_eq]))
        have hqp : q = p := by subst hidx; exact hi1_eq.symm.trans hi2_eq
        simp [hqp]
    exact (hsound x hout_ok).1 hdone

end Papers.arxiv_2503_17114
