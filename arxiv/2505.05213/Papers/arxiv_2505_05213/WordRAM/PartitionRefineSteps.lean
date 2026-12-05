module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.PartitionRefine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Step Invariants and Cost Bounds for CIS Partition Refinement (`arXiv:2505.05213`)

This module proves the per-step preservation and amortized memory-cost bounds for Pass 1
(`markStep`), Pass 2 relabeling (`relabelStep`), and Pass 2 class splitting (`splitStep`):

* `markStep_spec_and_cost`: preserves `MarkInv` and costs at most `12` memory queries.
* `relabelLoop_spec_and_cost`: relabels `perm[st .. st + len)` in at most `2 * len` memory queries.
* `splitStep_spec_and_cost`: preserves `SplitInv`, drops the remaining marked-prefix potential by
  `sp - st`, and costs at most `10 + 2 * (sp - st)` memory queries.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem upd_ne {f : ℕ → ℕ} {a b v : ℕ} (h : b ≠ a) : Function.update f a v b = f b :=
  Function.update_of_ne h v f

/-- Single step of Pass 1 preserves `MarkInv` and costs at most `12` memory queries. -/
theorem markStep_spec_and_cost {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] {k : ℕ} (x : Fin (n₁ + n₂)) {numCls t numT : ℕ} {s : Memory.State}
    (ht : t < (adjList G x).length) (hinv : MarkInv G k x numCls t numT s) :
    let d := (((n₁ + n₂, twoM G), csrOff G x.1), (t, numT))
    let res := (Memory.spec 0).clientResult s (markStep d)
    let s' := (Memory.spec 0).clientState s (markStep d)
    memoryCost (markStep d) s ≤ 12 ∧
    res.1 = t + 1 ∧
    MarkInv G k x numCls (t + 1) res.2 s' ∧
    (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
      s'.mem a = s.mem a) := by
  intro d res s'
  set vFin : Fin (n₁ + n₂) := (adjList G x)[t]
  have hv_mem : s.mem (edgeBase (n₁ + n₂) + csrOff G x.1 + t) = vFin.1 := hinv.csr.2.2.2.2.2 x t ht
  have hv_lt : vFin.1 < (n₁ + n₂) := vFin.2
  set c := s.mem (clsBase (n₁ + n₂) (twoM G) + vFin.1)
  have hc_int := hinv.pos_mem_interval vFin.1 hv_lt
  have hc_lt : c < numCls := hc_int.1
  have hc_n : c < (n₁ + n₂) := lt_of_lt_of_le hc_lt hinv.numCls_le
  set st := s.mem (startBase (n₁ + n₂) (twoM G) + c)
  set en := s.mem (endBase (n₁ + n₂) (twoM G) + c)
  set sp := s.mem (splitBase (n₁ + n₂) (twoM G) + c)
  set pv := s.mem (posBase (n₁ + n₂) (twoM G) + vFin.1)
  have hst_en := hinv.interval_bounds c hc_lt
  have hsp_bd := hinv.split_bounds c hc_lt
  have hv_unmarked : ¬(pv < sp) := by
    intro hlt
    obtain ⟨j, hj, hj', hget⟩ := (hinv.marked_iff vFin).mp hlt
    have hnd := nodup_adjList G x
    have := (List.Nodup.getElem_inj_iff hnd).mp hget
    omega
  have hsp_le_pv : sp ≤ pv := by omega
  have hsp_lt_en : sp < en := lt_of_le_of_lt hsp_le_pv hc_int.2.2
  have hsp_lt_n : sp < (n₁ + n₂) := lt_of_lt_of_le hsp_lt_en hst_en.2
  have hpv_lt_n : pv < (n₁ + n₂) := hinv.pos_lt vFin.1 hv_lt
  have hnumT_lt_of_eq : sp = st → numT < numCls := by
    intro heq
    have hc_not : ¬(∃ idx < numT, s.mem (touchedBase (n₁ + n₂) (twoM G) + idx) = c) := by
      rw [hinv.touched_iff c hc_lt]; omega
    by_contra hge
    have hnumT_eq : numT = numCls := by have := hinv.numT_le; omega
    let f : Fin numCls → Fin numCls := fun i =>
      ⟨s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1), hinv.touched_lt i.1 (by omega)⟩
    have hinj : Function.Injective f := fun i j hij =>
      Fin.ext (hinv.touched_inj i.1 (by omega) j.1 (by omega) (congrArg Fin.val hij))
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨c, hc_lt⟩
    exact hc_not ⟨i.1, by omega, congrArg Fin.val hi⟩
  have hnumT_n_of_eq : sp = st → numT < (n₁ + n₂) := fun h =>
    lt_of_lt_of_le (hnumT_lt_of_eq h) hinv.numCls_le
  let s1 : Memory.State :=
    if sp = st then ⟨Function.update s.mem (touchedBase (n₁ + n₂) (twoM G) +
      numT) c, s.frontier⟩ else s
  let numT' : ℕ := if sp = st then numT + 1 else numT
  have hs1_not_touched : ∀ a, a < touchedBase (n₁ + n₂) (twoM G) ∨
    touchedBase (n₁ + n₂) (twoM G) + (n₁ + n₂) ≤ a →
      s1.mem a = s.mem a := by
    intro a ha
    dsimp only [s1]
    split_ifs with heq
    · exact upd_ne (by have := hnumT_n_of_eq heq; omega)
    · rfl
  set w := s.mem (permBase (n₁ + n₂) (twoM G) + sp)
  have hw_lt : w < (n₁ + n₂) := hinv.perm_lt sp hsp_lt_n
  have hs1_perm_sp : s1.mem (permBase (n₁ + n₂) (twoM G) + sp) = w :=
    hs1_not_touched _ (Or.inl (by simp only [permBase_offset, touchedBase_offset]; omega))
  have hw_pos : s.mem (posBase (n₁ + n₂) (twoM G) + w) = sp := hinv.pos_perm sp hsp_lt_n
  have hw_cls : s.mem (clsBase (n₁ + n₂) (twoM G) + w) = c :=
    hinv.cls_of_interval c hc_lt sp hsp_bd.1 hsp_lt_en
  let m' : ℕ → ℕ :=
    Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update s1.mem (permBase (n₁ + n₂) (twoM G) + pv) w)
            (permBase (n₁ + n₂) (twoM G) + sp) vFin.1)
          (posBase (n₁ + n₂) (twoM G) + w) pv)
        (posBase (n₁ + n₂) (twoM G) + vFin.1) sp)
      (splitBase (n₁ + n₂) (twoM G) + c) (sp + 1)
  have hrun : res = (t + 1, numT') ∧ s'.mem = m' ∧ memoryCost (markStep d) s ≤ 12 := by
    obtain ⟨h1, h2, h3⟩ := markStep_eval hv_mem hv_lt hc_n hsp_lt_n hpv_lt_n hw_lt hnumT_n_of_eq
    exact ⟨h1, congrArg Memory.State.mem h2, h3⟩
  obtain ⟨hres_eq, hmem_eq, hcost⟩ := hrun
  have houtside : ∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
    s'.mem a = s.mem a := by
    intro a ha
    rw [hmem_eq]
    dsimp only [m']
    rw [upd_ne (by simp only [cisTop_offset, splitBase_offset] at ha ⊢; omega),
      upd_ne (by simp only [cisTop_offset, posBase_offset] at ha ⊢; omega),
      upd_ne (by simp only [cisTop_offset, posBase_offset] at ha ⊢; omega),
      upd_ne (by simp only [cisTop_offset, permBase_offset] at ha ⊢; omega),
      upd_ne (by simp only [cisTop_offset, permBase_offset] at ha ⊢; omega)]
    exact hs1_not_touched a (by simp only [cisTop_offset, touchedBase_offset] at ha ⊢; omega)
  have hcls_eq : ∀ u < (n₁ + n₂), s'.mem (clsBase (n₁ + n₂) (twoM G) + u) =
    s.mem (clsBase (n₁ + n₂) (twoM G) + u) := fun u hu => by
    rw [hmem_eq]; dsimp only [m']
    rw [upd_ne (by simp only [clsBase_offset, splitBase_offset]; omega),
      upd_ne (by simp only [clsBase_offset, posBase_offset]; omega),
      upd_ne (by simp only [clsBase_offset, posBase_offset]; omega),
      upd_ne (by simp only [clsBase_offset, permBase_offset]; omega),
      upd_ne (by simp only [clsBase_offset, permBase_offset]; omega)]
    exact hs1_not_touched _ (Or.inl (by simp only [clsBase_offset, touchedBase_offset]; omega))
  have hstart_eq : ∀ d < (n₁ + n₂), s'.mem (startBase (n₁ + n₂) (twoM G) + d) =
    s.mem (startBase (n₁ + n₂) (twoM G) + d) :=
    fun d hd => by
      rw [hmem_eq]; dsimp only [m']
      rw [upd_ne (by simp only [startBase_offset, splitBase_offset]; omega),
        upd_ne (by simp only [startBase_offset, posBase_offset]; omega),
        upd_ne (by simp only [startBase_offset, posBase_offset]; omega),
        upd_ne (by simp only [startBase_offset, permBase_offset]; omega),
        upd_ne (by simp only [startBase_offset, permBase_offset]; omega)]
      exact hs1_not_touched _ (Or.inl (by simp only [startBase_offset, touchedBase_offset]; omega))
  have hend_eq : ∀ d < (n₁ + n₂), s'.mem (endBase (n₁ + n₂) (twoM G) + d) =
    s.mem (endBase (n₁ + n₂) (twoM G) + d) :=
    fun d hd => by
      rw [hmem_eq]; dsimp only [m']
      rw [upd_ne (by simp only [endBase_offset, splitBase_offset]; omega),
        upd_ne (by simp only [endBase_offset, posBase_offset]; omega),
        upd_ne (by simp only [endBase_offset, posBase_offset]; omega),
        upd_ne (by simp only [endBase_offset, permBase_offset]; omega),
        upd_ne (by simp only [endBase_offset, permBase_offset]; omega)]
      exact hs1_not_touched _ (Or.inl (by simp only [endBase_offset, touchedBase_offset]; omega))
  have hsplit_eq : ∀ d < (n₁ + n₂), s'.mem (splitBase (n₁ + n₂) (twoM G) + d) =
      if d = c then sp + 1 else s.mem (splitBase (n₁ + n₂) (twoM G) + d) := fun d hd => by
    rw [hmem_eq]; dsimp only [m']
    by_cases hdc : d = c
    · subst hdc; simp
    · rw [upd_ne (by omega),
        upd_ne (by simp only [splitBase_offset, posBase_offset]; omega),
        upd_ne (by simp only [splitBase_offset, posBase_offset]; omega),
        upd_ne (by simp only [splitBase_offset, permBase_offset]; omega),
        upd_ne (by simp only [splitBase_offset, permBase_offset]; omega),
        ite_eq_right hdc]
      exact hs1_not_touched _ (Or.inl (by simp only [splitBase_offset, touchedBase_offset]; omega))
  have hperm_eq : ∀ i < (n₁ + n₂), s'.mem (permBase (n₁ + n₂) (twoM G) + i) =
      if i = sp then vFin.1 else if i = pv then w else s.mem (permBase (n₁ + n₂) (twoM G) + i) :=
    fun i hi => by
      rw [hmem_eq]; dsimp only [m']
      rw [upd_ne (by simp only [permBase_offset, splitBase_offset]; omega),
        upd_ne (by simp only [permBase_offset, posBase_offset]; omega),
        upd_ne (by simp only [permBase_offset, posBase_offset]; omega)]
      by_cases his : i = sp
      · subst his; simp
      · rw [upd_ne (by omega), ite_eq_right his]
        by_cases hip : i = pv
        · subst hip; simp
        · rw [upd_ne (by omega), ite_eq_right hip]
          exact hs1_not_touched _ (Or.inl (by
            simp only [permBase_offset, touchedBase_offset]; omega))
  have hpos_eq : ∀ u < (n₁ + n₂), s'.mem (posBase (n₁ + n₂) (twoM G) + u) =
      if u = vFin.1 then sp else if u = w then pv else s.mem (posBase (n₁ + n₂) (twoM G) + u) :=
    fun u hu => by
      rw [hmem_eq]; dsimp only [m']
      rw [upd_ne (by simp only [posBase_offset, splitBase_offset]; omega)]
      by_cases huv : u = vFin.1
      · subst huv; simp
      · rw [upd_ne (by omega), ite_eq_right huv]
        by_cases huw : u = w
        · subst huw; simp
        · rw [upd_ne (by omega), ite_eq_right huw,
            upd_ne (by simp only [posBase_offset, permBase_offset]; omega),
            upd_ne (by simp only [posBase_offset, permBase_offset]; omega)]
          exact hs1_not_touched _ (Or.inl (by
            simp only [posBase_offset, touchedBase_offset]; omega))
  have htouched_eq : ∀ idx < (n₁ + n₂), s'.mem (touchedBase (n₁ + n₂) (twoM G) + idx) =
      if sp = st ∧ idx = numT then c else s.mem (touchedBase (n₁ + n₂) (twoM G) + idx) :=
        fun idx hidx => by
    rw [hmem_eq]; dsimp only [m']
    rw [upd_ne (by simp only [touchedBase_offset, splitBase_offset]; omega),
      upd_ne (by simp only [touchedBase_offset, posBase_offset]; omega),
      upd_ne (by simp only [touchedBase_offset, posBase_offset]; omega),
      upd_ne (by simp only [touchedBase_offset, permBase_offset]; omega),
      upd_ne (by simp only [touchedBase_offset, permBase_offset]; omega)]
    dsimp only [s1]
    by_cases heq : sp = st
    · rw [ite_eq_left heq]
      dsimp only
      by_cases hi : idx = numT
      · subst hi; simp [heq]
      · rw [upd_ne (by omega), ite_eq_right (fun h => hi h.2)]
    · rw [ite_eq_right heq, ite_eq_right (fun h => heq h.1)]
  have hvw_iff : vFin.1 = w ↔ pv = sp := by
    constructor
    · intro h
      have h1 := congrArg (fun z => s.mem (posBase (n₁ + n₂) (twoM G) + z)) h
      exact h1.trans hw_pos
    · intro h
      have h1 := hinv.perm_pos vFin.1 hv_lt
      have h' : s.mem (posBase (n₁ + n₂) (twoM G) + vFin.1) = sp := h
      rw [h'] at h1
      exact h1.symm
  refine ⟨hcost, by rw [hres_eq], ?_, houtside⟩
  rw [hres_eq]
  dsimp only
  refine
    { csr := csrLoaded_of_agree hinv.csr fun a ha => houtside a (Or.inl ha)
      numCls_pos := hinv.numCls_pos
      numCls_le := hinv.numCls_le
      perm_lt := fun i hi => by
        rw [hperm_eq i hi]
        split_ifs
        · exact hv_lt
        · exact hw_lt
        · exact hinv.perm_lt i hi
      pos_lt := fun u hu => by
        rw [hpos_eq u hu]
        split_ifs
        · exact hsp_lt_n
        · exact hpv_lt_n
        · exact hinv.pos_lt u hu
      pos_perm := fun i hi => by
        rw [hperm_eq i hi]
        by_cases his : i = sp
        · rw [ite_eq_left his, hpos_eq vFin.1 hv_lt, ite_eq_left rfl, his]
        · rw [ite_eq_right his]
          by_cases hip : i = pv
          · rw [ite_eq_left hip, hpos_eq w hw_lt]
            by_cases hvw : w = vFin.1
            · exact absurd (hvw_iff.mp hvw.symm) (hip ▸ his)
            · rw [ite_eq_right hvw, ite_eq_left rfl, hip]
          · rw [ite_eq_right hip]
            have hpi_lt := hinv.perm_lt i hi
            rw [hpos_eq _ hpi_lt]
            have hne_v : s.mem (permBase (n₁ + n₂) (twoM G) + i) ≠ vFin.1 := fun h =>
              hip (by rw [← hinv.pos_perm i hi, h])
            have hne_w : s.mem (permBase (n₁ + n₂) (twoM G) + i) ≠ w := fun h =>
              his (by rw [← hinv.pos_perm i hi, h, hw_pos])
            rw [ite_eq_right hne_v, ite_eq_right hne_w]
            exact hinv.pos_perm i hi
      perm_pos := fun u hu => by
        rw [hpos_eq u hu]
        by_cases huv : u = vFin.1
        · rw [ite_eq_left huv, hperm_eq sp hsp_lt_n, ite_eq_left rfl, huv]
        · rw [ite_eq_right huv]
          by_cases huw : u = w
          · rw [ite_eq_left huw, hperm_eq pv hpv_lt_n]
            have hne : pv ≠ sp := fun h => huv (huw.trans (hvw_iff.mpr h).symm)
            rw [ite_eq_right hne, ite_eq_left rfl, huw]
          · rw [ite_eq_right huw]
            have hpu_lt := hinv.pos_lt u hu
            rw [hperm_eq _ hpu_lt]
            have hne_sp : s.mem (posBase (n₁ + n₂) (twoM G) + u) ≠ sp := fun h =>
              huw (by rw [← hinv.perm_pos u hu, h])
            have hne_pv : s.mem (posBase (n₁ + n₂) (twoM G) + u) ≠ pv := fun h =>
              huv (by rw [← hinv.perm_pos u hu, h, hinv.perm_pos vFin.1 hv_lt])
            rw [ite_eq_right hne_sp, ite_eq_right hne_pv]
            exact hinv.perm_pos u hu
      interval_bounds := fun d hd => by
        have hdn : d < (n₁ + n₂) := lt_of_lt_of_le hd hinv.numCls_le
        rw [hstart_eq d hdn, hend_eq d hdn]
        exact hinv.interval_bounds d hd
      interval_sum := by
        refine (Finset.sum_congr rfl fun d _ => ?_).trans hinv.interval_sum
        have hdn : d.1 < (n₁ + n₂) := lt_of_lt_of_le d.2 hinv.numCls_le
        rw [hend_eq d.1 hdn, hstart_eq d.1 hdn]
      split_bounds := fun d hd => by
        have hdn : d < (n₁ + n₂) := lt_of_lt_of_le hd hinv.numCls_le
        rw [hstart_eq d hdn, hend_eq d hdn, hsplit_eq d hdn]
        split_ifs with hdc
        · subst hdc; omega
        · exact hinv.split_bounds d hd
      pos_mem_interval := fun u hu => by
        dsimp only
        rw [hcls_eq u hu]
        have hu_int := hinv.pos_mem_interval u hu
        have hcn : s.mem (clsBase (n₁ + n₂) (twoM G) + u) < (n₁ + n₂) :=
          lt_of_lt_of_le hu_int.1 hinv.numCls_le
        rw [hstart_eq _ hcn, hend_eq _ hcn, hpos_eq u hu]
        split_ifs with huv huw
        · subst huv; exact ⟨hc_lt, hsp_bd.1, hsp_lt_en⟩
        · subst huw; rw [hw_cls]; exact ⟨hc_lt, hc_int.2.1, hc_int.2.2⟩
        · exact hu_int
      cls_of_interval := fun d hd i hlo hhi => by
        have hdn : d < (n₁ + n₂) := lt_of_lt_of_le hd hinv.numCls_le
        rw [hstart_eq d hdn] at hlo
        rw [hend_eq d hdn] at hhi
        have hi_lt : i < (n₁ + n₂) := lt_of_lt_of_le hhi (hinv.interval_bounds d hd).2
        have hp_lt : s'.mem (permBase (n₁ + n₂) (twoM G) + i) < (n₁ + n₂) := by
          rw [hperm_eq i hi_lt]
          split_ifs
          · exact hv_lt
          · exact hw_lt
          · exact hinv.perm_lt i hi_lt
        rw [hcls_eq _ hp_lt, hperm_eq i hi_lt]
        split_ifs with his hip
        · subst his
          have := hinv.cls_of_interval d hd sp hlo hhi
          rw [hw_cls] at this
          exact this
        · subst hip
          have := hinv.cls_of_interval d hd pv hlo hhi
          rw [hinv.perm_pos vFin.1 hv_lt] at this
          exact hw_cls.trans this
        · exact hinv.cls_of_interval d hd i hlo hhi
      refines_prev := fun u₁ u₂ => by
        rw [hcls_eq u₁.1 u₁.2, hcls_eq u₂.1 u₂.2]
        exact hinv.refines_prev u₁ u₂
      marked_iff := fun u => by
        dsimp only
        rw [hcls_eq u.1 u.2]
        have hu_int := hinv.pos_mem_interval u.1 u.2
        have hcn : s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) < (n₁ + n₂) :=
          lt_of_lt_of_le hu_int.1 hinv.numCls_le
        rw [hpos_eq u.1 u.2, hsplit_eq _ hcn]
        have hnext : (∃ j < t + 1, ∃ hj' : j < (adjList G x).length, (adjList G x)[j] = u) ↔
            (u = vFin ∨ ∃ j < t, ∃ hj' : j < (adjList G x).length, (adjList G x)[j] = u) := by
          constructor
          · rintro ⟨j, hj, hj', hget⟩
            by_cases hjt : j = t
            · subst hjt; exact Or.inl hget.symm
            · exact Or.inr ⟨j, by omega, hj', hget⟩
          · rintro (rfl | ⟨j, hj, hj', hget⟩)
            · exact ⟨t, Nat.lt_succ_self t, ht, rfl⟩
            · exact ⟨j, by omega, hj', hget⟩
        have hmu := hinv.marked_iff u
        dsimp only at hmu
        rw [hnext, ← hmu]
        by_cases huv : u.1 = vFin.1
        · have huv' : u = vFin := Fin.ext huv
          subst huv'
          rw [ite_eq_left rfl, show s.mem (clsBase (n₁ + n₂) (twoM G) + vFin.1) = c from rfl,
            ite_eq_left rfl]
          simp only [true_or, iff_true]
          omega
        · have huv' : u ≠ vFin := fun h => huv (congrArg Fin.val h)
          rw [ite_eq_right huv]
          simp only [huv', false_or]
          by_cases huw : u.1 = w
          · rw [ite_eq_left huw]
            have hcu : s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = c := huw ▸ hw_cls
            rw [ite_eq_left hcu]
            have hwu : s.mem (posBase (n₁ + n₂) (twoM G) + u.1) = sp := huw ▸ hw_pos
            rw [hwu]
            have h1 : ¬(pv < sp + 1) := by
              intro hlt
              have hpeq : pv = sp := by omega
              exact huv (huw.trans (hvw_iff.mpr hpeq).symm)
            have h2 : ¬(sp < s.mem (splitBase (n₁ + n₂) (twoM G) + c)) := by
              change ¬(sp < sp); omega
            rw [hcu]
            exact iff_of_false h1 h2
          · rw [ite_eq_right huw]
            by_cases hcu : s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = c
            · rw [ite_eq_left hcu, hcu]
              have hpu_ne : s.mem (posBase (n₁ + n₂) (twoM G) + u.1) ≠ sp := fun h =>
                huw (by rw [← hinv.perm_pos u.1 u.2, h])
              change s.mem (posBase (n₁ + n₂) (twoM G) + u.1) < sp + 1 ↔
                s.mem (posBase (n₁ + n₂) (twoM G) + u.1) < sp
              omega
            · rw [ite_eq_right hcu]
      numT_le := by
        dsimp only [numT']
        split_ifs with heq
        · exact hnumT_lt_of_eq heq
        · exact hinv.numT_le
      touched_lt := fun idx hidx => by
        dsimp only [numT'] at hidx
        have hidx_n : idx < (n₁ + n₂) := by
          split_ifs at hidx with heq
          · have := hnumT_lt_of_eq heq; have := hinv.numCls_le; omega
          · have := hinv.numT_le; have := hinv.numCls_le; omega
        rw [htouched_eq idx hidx_n]
        split_ifs with hcond
        · exact hc_lt
        · exact hinv.touched_lt idx (by
            by_cases heq : sp = st
            · rw [ite_eq_left heq] at hidx
              have : idx ≠ numT := fun hi => hcond ⟨heq, hi⟩
              omega
            · rw [ite_eq_right heq] at hidx; exact hidx)
      touched_inj := fun i hi j hj hij => by
        dsimp only [numT'] at hi hj
        have hin : i < (n₁ + n₂) := by
          split_ifs at hi with heq
          · have := hnumT_lt_of_eq heq; have := hinv.numCls_le; omega
          · have := hinv.numT_le; have := hinv.numCls_le; omega
        have hjn : j < (n₁ + n₂) := by
          split_ifs at hj with heq
          · have := hnumT_lt_of_eq heq; have := hinv.numCls_le; omega
          · have := hinv.numT_le; have := hinv.numCls_le; omega
        rw [htouched_eq i hin, htouched_eq j hjn] at hij
        by_cases heq : sp = st
        · rw [ite_eq_left heq] at hi hj
          have hc_not : ∀ idx < numT, s.mem (touchedBase (n₁ + n₂) (twoM G) + idx) ≠ c :=
            fun idx hidx h => by
            have := (hinv.touched_iff c hc_lt).mp ⟨idx, hidx, h⟩
            omega
          by_cases hiT : i = numT <;> by_cases hjT : j = numT
          · exact hiT.trans hjT.symm
          · rw [ite_eq_left ⟨heq, hiT⟩, ite_eq_right (fun h => hjT h.2)] at hij
            exact absurd hij.symm (hc_not j (by omega))
          · rw [ite_eq_right (fun h => hiT h.2), ite_eq_left ⟨heq, hjT⟩] at hij
            exact absurd hij (hc_not i (by omega))
          · rw [ite_eq_right (fun h => hiT h.2), ite_eq_right (fun h => hjT h.2)] at hij
            exact hinv.touched_inj i (by omega) j (by omega) hij
        · rw [ite_eq_right heq] at hi hj
          rw [ite_eq_right (fun h => heq h.1), ite_eq_right (fun h => heq h.1)] at hij
          exact hinv.touched_inj i hi j hj hij
      touched_iff := fun d hd => by
        have hdn : d < (n₁ + n₂) := lt_of_lt_of_le hd hinv.numCls_le
        rw [hstart_eq d hdn, hsplit_eq d hdn]
        by_cases heq : sp = st
        · dsimp only [numT']
          rw [ite_eq_left heq]
          by_cases hdc : d = c
          · subst hdc
            rw [ite_eq_left rfl]
            refine iff_of_true ⟨numT, Nat.lt_succ_self _, ?_⟩ (by omega)
            rw [htouched_eq numT (hnumT_n_of_eq heq), ite_eq_left ⟨heq, rfl⟩]
          · rw [ite_eq_right hdc, ← hinv.touched_iff d hd]
            constructor
            · rintro ⟨idx, hidx, hval⟩
              have hidx_n : idx < (n₁ + n₂) := by
                have := hnumT_lt_of_eq heq; have := hinv.numCls_le; omega
              rw [htouched_eq idx hidx_n] at hval
              by_cases hiT : idx = numT
              · rw [ite_eq_left ⟨heq, hiT⟩] at hval; exact absurd hval.symm hdc
              · rw [ite_eq_right (fun h => hiT h.2)] at hval
                exact ⟨idx, by omega, hval⟩
            · rintro ⟨idx, hidx, hval⟩
              have hidx_n : idx < (n₁ + n₂) := lt_of_lt_of_le (lt_of_lt_of_le hidx hinv.numT_le)
                hinv.numCls_le
              refine ⟨idx, by omega, ?_⟩
              rw [htouched_eq idx hidx_n, ite_eq_right (fun h => by omega)]
              exact hval
        · dsimp only [numT']
          rw [ite_eq_right heq]
          have hcongr : (∃ idx < numT, s'.mem (touchedBase (n₁ + n₂) (twoM G) + idx) = d) ↔
              (∃ idx < numT, s.mem (touchedBase (n₁ + n₂) (twoM G) + idx) = d) := by
            constructor <;> rintro ⟨idx, hidx, hval⟩ <;>
              have hidx_n : idx < (n₁ + n₂) := lt_of_lt_of_le (lt_of_lt_of_le hidx hinv.numT_le)
                hinv.numCls_le
            · rw [htouched_eq idx hidx_n, ite_eq_right (fun h => heq h.1)] at hval
              exact ⟨idx, hidx, hval⟩
            · refine ⟨idx, hidx, ?_⟩
              rw [htouched_eq idx hidx_n, ite_eq_right (fun h => heq h.1)]
              exact hval
          rw [hcongr, hinv.touched_iff d hd]
          split_ifs with hdc
          · subst hdc; omega
          · rfl
      split_sum := by
        have hcongr : ∀ d : Fin numCls,
            s'.mem (splitBase (n₁ + n₂) (twoM G) + d.1) - s'.mem (startBase (n₁ + n₂) (twoM G) +
              d.1) =
            (s.mem (splitBase (n₁ + n₂) (twoM G) + d.1) - s.mem (startBase (n₁ + n₂) (twoM G) +
              d.1)) +
              if d = ⟨c, hc_lt⟩ then 1 else 0 := fun d => by
          have hdn : d.1 < (n₁ + n₂) := lt_of_lt_of_le d.2 hinv.numCls_le
          rw [hsplit_eq d.1 hdn, hstart_eq d.1 hdn]
          by_cases hdc : d.1 = c
          · have hdeq : d = ⟨c, hc_lt⟩ := Fin.ext hdc
            rw [ite_eq_left hdc, ite_eq_left hdeq, hdc]
            omega
          · have hdne : d ≠ ⟨c, hc_lt⟩ := fun h => hdc (congrArg Fin.val h)
            rw [ite_eq_right hdc, ite_eq_right hdne, add_zero]
        rw [Finset.sum_congr rfl fun d _ => hcongr d, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hinv.split_sum] }

/-- Relabel loop specification and cost: updates `cls[perm[st + j]] := newC` for `j < len` while
preserving all other addresses, costing at most `2 * len`. -/
theorem relabelLoop_spec_and_cost {n twoM st newC len : ℕ} {s : Memory.State}
    (hlen : st + len ≤ n)
    (hperm_lt : ∀ i < n, s.mem (permBase n twoM + i) < n)
    (hperm_inj : ∀ i < n, ∀ j < n,
      s.mem (permBase n twoM + i) = s.mem (permBase n twoM + j) → i = j) :
    let prog := iterate relabelStep ((n, twoM), (st, newC)) len 0
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 2 * len ∧
    (∀ i, st ≤ i → i < st + len → s'.mem (clsBase n twoM + s.mem (permBase n twoM + i)) = newC) ∧
    (∀ i < n, (i < st ∨ st + len ≤ i) →
      s'.mem (clsBase n twoM + s.mem (permBase n twoM + i)) =
        s.mem (clsBase n twoM + s.mem (permBase n twoM + i))) ∧
    (∀ a, (a < clsBase n twoM ∨ clsBase n twoM + n ≤ a) → s'.mem a = s.mem a) := by
  intro prog s'
  have hinv := iterate_invariant_of relabelStep ((n, twoM), (st, newC))
    (fun rem (j : ℕ) t => j + rem = len ∧
      (∀ i, st ≤ i → i < st + j →
        t.mem (clsBase n twoM + s.mem (permBase n twoM + i)) = newC) ∧
      (∀ i < n, (i < st ∨ st + j ≤ i) →
        t.mem (clsBase n twoM + s.mem (permBase n twoM + i)) =
          s.mem (clsBase n twoM + s.mem (permBase n twoM + i))) ∧
      (∀ a, (a < clsBase n twoM ∨ clsBase n twoM + n ≤ a) → t.mem a = s.mem a))
    (fun rem j t ⟨hsum, hdone, hrest, hout⟩ => by
      have hstj : st + j < n := by omega
      have hp_eq : t.mem (permBase n twoM + st + j) = s.mem (permBase n twoM + (st + j)) := by
        rw [Nat.add_assoc]
        exact hout _ (Or.inl (by simp only [permBase_offset, clsBase_offset]; omega))
      have hv_lt : t.mem (permBase n twoM + st + j) < n := by
        rw [hp_eq]; exact hperm_lt (st + j) hstj
      obtain ⟨hres, hst'⟩ := relabelStep_eval (n := n) (twoM := twoM) (st := st)
        (newC := newC) (j := j) (s := t) hv_lt
      rw [hres, hst', hp_eq]
      dsimp only
      refine ⟨by omega, fun i hi1 hi2 => ?_, fun i hi hor => ?_, fun a ha => ?_⟩
      · by_cases hij : i = st + j
        · subst hij; simp
        · rw [upd_ne (fun h => hij (hperm_inj i (by omega) (st + j) hstj (by omega)))]
          exact hdone i hi1 (by omega)
      · rw [upd_ne (fun h => by
          have := hperm_inj i hi (st + j) hstj (by omega); omega)]
        exact hrest i hi (by omega)
      · rw [upd_ne (by omega)]
        exact hout a ha)
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ _ h => by omega, fun _ _ _ => rfl, fun _ _ => rfl⟩
  have hcost : memoryCost prog s ≤ 2 * len :=
    memoryCost_iterate_le_of relabelStep 2 _ (fun j t => memoryCost_relabelStep_le _ t) len 0 s
  refine ⟨hcost, fun i hi1 hi2 => hinv.2.1 i hi1 (by omega),
    fun i hi hor => hinv.2.2.1 i hi (by omega), hinv.2.2.2⟩

private theorem curCls_lt_of_split {curCls n c : ℕ} {f : ℕ → ℕ}
    (hc : c < curCls) (hge1 : ∀ d < curCls, 1 ≤ f d) (hge2 : 2 ≤ f c)
    (hsum : (∑ d : Fin curCls, f d.1) = n) : curCls < n := by
  have h1 : (∑ d : Fin curCls, (if d = ⟨c, hc⟩ then 2 else 1)) ≤ ∑ d : Fin curCls, f d.1 :=
    Finset.sum_le_sum fun d _ => by
      split_ifs with h
      · subst h; exact hge2
      · exact hge1 d.1 d.2
  have h2 : (∑ d : Fin curCls, (if d = ⟨c, hc⟩ then 2 else 1)) = curCls + 1 := by
    have hsplit : ∀ d : Fin curCls, (if d = ⟨c, hc⟩ then 2 else 1) =
        1 + (if d = ⟨c, hc⟩ then 1 else 0) := fun d => by split_ifs <;> rfl
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  omega

/-- Single step of Pass 2 (`splitStep`) preserves `SplitInv`, decreases the remaining marked sum
by `sp - st`, and charges at most `10 + 2 * (sp - st)` memory queries. -/
theorem splitStep_spec_and_cost {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] {k : ℕ} (x : Fin (n₁ + n₂)) {numCls₀ numT idx curCls : ℕ}
    {s : Memory.State} (hidx : idx < numT)
    (hinv : SplitInv G k x numCls₀ numT idx curCls s) :
    let c := s.mem (touchedBase (n₁ + n₂) (twoM G) + idx)
    let delta := s.mem (splitBase (n₁ + n₂) (twoM G) + c) - s.mem (startBase (n₁ + n₂) (twoM G) + c)
    let res := (Memory.spec 0).clientResult s (splitStep ((n₁ + n₂, twoM G), (idx, curCls)))
    let s' := (Memory.spec 0).clientState s (splitStep ((n₁ + n₂, twoM G), (idx, curCls)))
    memoryCost (splitStep ((n₁ + n₂, twoM G), (idx, curCls))) s ≤ 10 + 2 * delta ∧
    res.1 = idx + 1 ∧
    SplitInv G k x numCls₀ numT (idx + 1) res.2 s' ∧
    (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
      s'.mem a = s.mem a) ∧
    (∑ i : Fin numT, if idx + 1 ≤ i.1 then
        let ci := s'.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
        s'.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s'.mem (startBase (n₁ + n₂) (twoM G) + ci)
      else 0) + delta =
      ∑ i : Fin numT, if idx ≤ i.1 then
        let ci := s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
        s.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s.mem (startBase (n₁ + n₂) (twoM G) + ci)
      else 0 := by
  intro c delta res s'
  have hc_lt₀ : c < numCls₀ := hinv.touched_lt idx hidx
  have hc_lt : c < curCls := lt_of_lt_of_le hc_lt₀ hinv.numCls₀_le
  have hc_n : c < (n₁ + n₂) := lt_of_lt_of_le hc_lt hinv.curCls_le
  set st := s.mem (startBase (n₁ + n₂) (twoM G) + c)
  set en := s.mem (endBase (n₁ + n₂) (twoM G) + c)
  set sp := s.mem (splitBase (n₁ + n₂) (twoM G) + c)
  have hbd := hinv.interval_bounds c hc_lt
  have hst_lt_en : st < en := hbd.1
  have hen_le_n : en ≤ (n₁ + n₂) := hbd.2
  have hpend := hinv.split_pending idx le_rfl hidx
  have hst_lt_sp : st < sp := hpend.1
  have hsp_le_en : sp ≤ en := hpend.2.1
  have hsp_le_n : sp ≤ (n₁ + n₂) := le_trans hsp_le_en hen_le_n
  have hst_le_n : st ≤ (n₁ + n₂) := by omega
  have hnot_later : ∀ i, idx + 1 ≤ i → i < numT → s.mem (touchedBase (n₁ + n₂) (twoM G) + i) ≠ c :=
    fun i hi1 hi2 heq => by have := hinv.touched_inj i hi2 idx hidx heq; omega
  have hnot_later_cur : ∀ i, idx + 1 ≤ i → i < numT →
    s.mem (touchedBase (n₁ + n₂) (twoM G) + i) ≠ curCls :=
    fun i _ hi2 heq => by
      have h1 := lt_of_lt_of_le (hinv.touched_lt i hi2) hinv.numCls₀_le
      omega
  have hsum_drop : ∀ (f : Fin numT → ℕ),
      (∑ i : Fin numT, if idx + 1 ≤ i.1 then f i else 0) + f ⟨idx, hidx⟩ =
        ∑ i : Fin numT, if idx ≤ i.1 then f i else 0 := fun f => by
    have hpt : ∀ i : Fin numT, (if idx ≤ i.1 then f i else 0) =
        (if idx + 1 ≤ i.1 then f i else 0) + (if i = ⟨idx, hidx⟩ then f i else 0) := fun i => by
      by_cases hi : i.1 = idx
      · have hieq : i = ⟨idx, hidx⟩ := Fin.ext hi
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hieq, zero_add]
      · have hine : i ≠ ⟨idx, hidx⟩ := fun h => hi (congrArg Fin.val h)
        rw [ite_eq_right hine, add_zero]
        by_cases hge : idx ≤ i.1
        · rw [ite_eq_left hge, ite_eq_left (by omega)]
        · rw [ite_eq_right hge, ite_eq_right (by omega)]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hsplit : sp < en
  · have hcur_lt_n : curCls < (n₁ + n₂) :=
      curCls_lt_of_split (f :=
        fun d => s.mem (endBase (n₁ + n₂) (twoM G) + d) - s.mem (startBase (n₁ + n₂) (twoM G) + d))
        hc_lt (fun d hd => by have := hinv.interval_bounds d hd; omega)
        (show 2 ≤ en - st by omega) hinv.interval_sum
    let m5 : ℕ → ℕ :=
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update s.mem (startBase (n₁ + n₂) (twoM G) + c) sp)
              (splitBase (n₁ + n₂) (twoM G) + c) sp)
            (startBase (n₁ + n₂) (twoM G) + curCls) st)
          (endBase (n₁ + n₂) (twoM G) + curCls) sp)
        (splitBase (n₁ + n₂) (twoM G) + curCls) st
    let s5 : Memory.State := ⟨m5, s.frontier⟩
    have hs5_outside_ses : ∀ a, (a < startBase (n₁ + n₂) (twoM G) ∨
      touchedBase (n₁ + n₂) (twoM G) ≤ a) →
        s5.mem a = s.mem a := fun a ha => by
      dsimp only [s5, m5]
      rw [upd_ne (by
        simp only [startBase_offset, splitBase_offset, touchedBase_offset] at ha ⊢; omega),
        upd_ne (by simp only [startBase_offset, endBase_offset, touchedBase_offset] at ha ⊢; omega),
        upd_ne (by simp only [startBase_offset, touchedBase_offset] at ha ⊢; omega),
        upd_ne (by
          simp only [startBase_offset, splitBase_offset, touchedBase_offset] at ha ⊢; omega),
        upd_ne (by simp only [startBase_offset, touchedBase_offset] at ha ⊢; omega)]
    have hperm_lt5 : ∀ i < (n₁ + n₂), s5.mem (permBase (n₁ + n₂) (twoM G) + i) < (n₁ + n₂) :=
      fun i hi => by
      rw [hs5_outside_ses _ (Or.inl (by simp only [permBase_offset, startBase_offset]; omega))]
      exact hinv.perm_lt i hi
    have hperm_inj5 : ∀ i < (n₁ + n₂), ∀ j < (n₁ + n₂),
        s5.mem (permBase (n₁ + n₂) (twoM G) + i) = s5.mem (permBase (n₁ + n₂) (twoM G) + j) →
          i = j := fun i hi j hj h => by
      rw [hs5_outside_ses _ (Or.inl (by simp only [permBase_offset, startBase_offset]; omega)),
        hs5_outside_ses _ (Or.inl (by simp only [permBase_offset, startBase_offset]; omega))] at h
      have h1 := congrArg (fun z => s.mem (posBase (n₁ + n₂) (twoM G) + z)) h
      rw [hinv.pos_perm i hi, hinv.pos_perm j hj] at h1
      exact h1
    obtain ⟨hrcost, hr_in, hr_out, hr_fr⟩ :=
      relabelLoop_spec_and_cost (n := n₁ + n₂) (twoM := twoM G) (st := st) (newC := curCls)
        (len := sp - st)
        (s := s5) (by omega) hperm_lt5 hperm_inj5
    have hrun : res = (idx + 1, curCls + 1) ∧
        s' = (Memory.spec 0).clientState s5
          (iterate relabelStep ((n₁ + n₂, twoM G), (st, curCls)) (sp - st) 0) ∧
        memoryCost (splitStep ((n₁ + n₂, twoM G), (idx, curCls))) s ≤ 10 + 2 * delta := by
      have hcond : st < sp ∧ sp < en ∧ en ≤ (n₁ + n₂) ∧ curCls < (n₁ + n₂) :=
        ⟨hst_lt_sp, hsplit, hen_le_n, hcur_lt_n⟩
      obtain ⟨h1, h2, h3⟩ := splitStep_eval_split hc_n hcond
      have hdeq : delta = sp - st := rfl
      refine ⟨h1, h2, ?_⟩
      rw [h3]
      change 9 + memoryCost (iterate relabelStep ((n₁ + n₂, twoM G), (st, curCls)) (sp - st) 0) s5 ≤
        _
      omega
    obtain ⟨hres_eq, hs'_eq, hcost⟩ := hrun
    have hs'_noncls : ∀ a, (a < clsBase (n₁ + n₂) (twoM G) ∨
      clsBase (n₁ + n₂) (twoM G) + (n₁ + n₂) ≤ a) → s'.mem a = s5.mem a :=
      fun a ha => by rw [hs'_eq]; exact hr_fr a ha
    have houtside : ∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
      s'.mem a = s.mem a := by
      intro a ha
      rw [hs'_noncls a (by simp only [cisTop_offset, clsBase_offset] at ha ⊢; omega)]
      exact hs5_outside_ses a <| by
        simp only [cisTop_offset, startBase_offset, touchedBase_offset] at ha ⊢; omega
    have hperm_eq : ∀ i < (n₁ + n₂), s'.mem (permBase (n₁ + n₂) (twoM G) + i) =
      s.mem (permBase (n₁ + n₂) (twoM G) + i) := fun i hi =>
      (hs'_noncls _ (Or.inl (by simp only [permBase_offset, clsBase_offset]; omega))).trans
        (hs5_outside_ses _ (Or.inl (by simp only [permBase_offset, startBase_offset]; omega)))
    have hpos_eq : ∀ v < (n₁ + n₂), s'.mem (posBase (n₁ + n₂) (twoM G) + v) =
      s.mem (posBase (n₁ + n₂) (twoM G) + v) := fun v hv =>
      (hs'_noncls _ (Or.inl (by simp only [posBase_offset, clsBase_offset]; omega))).trans
        (hs5_outside_ses _ (Or.inl (by simp only [posBase_offset, startBase_offset]; omega)))
    have htouched_eq : ∀ i < (n₁ + n₂), s'.mem (touchedBase (n₁ + n₂) (twoM G) + i) =
      s.mem (touchedBase (n₁ + n₂) (twoM G) + i) :=
      fun i hi =>
        (hs'_noncls _ (Or.inr (by simp only [touchedBase_offset, clsBase_offset]; omega))).trans
          (hs5_outside_ses _ (Or.inr (by simp only [touchedBase_offset]; omega)))
    have hstart_eq : ∀ d < (n₁ + n₂), s'.mem (startBase (n₁ + n₂) (twoM G) + d) =
        if d = curCls then st else if d = c then sp else s.mem (startBase (n₁ + n₂) (twoM G) + d) :=
      fun d hd => by
        rw [hs'_noncls _ (Or.inr (by simp only [startBase_offset, clsBase_offset]; omega))]
        dsimp only [s5, m5]
        rw [upd_ne (by simp only [startBase_offset, splitBase_offset]; omega),
          upd_ne (by simp only [startBase_offset, endBase_offset]; omega)]
        by_cases h1 : d = curCls
        · subst h1; simp
        · rw [upd_ne (by omega), ite_eq_right h1,
            upd_ne (by simp only [startBase_offset, splitBase_offset]; omega)]
          by_cases h2 : d = c
          · subst h2; simp
          · rw [upd_ne (by omega), ite_eq_right h2]
    have hend_eq : ∀ d < (n₁ + n₂), s'.mem (endBase (n₁ + n₂) (twoM G) + d) =
        if d = curCls then sp else s.mem (endBase (n₁ + n₂) (twoM G) + d) := fun d hd => by
      rw [hs'_noncls _ (Or.inr (by simp only [endBase_offset, clsBase_offset]; omega))]
      dsimp only [s5, m5]
      rw [upd_ne (by simp only [endBase_offset, splitBase_offset]; omega)]
      by_cases h1 : d = curCls
      · subst h1; simp
      · rw [upd_ne (by omega), ite_eq_right h1,
          upd_ne (by simp only [endBase_offset, startBase_offset]; omega),
          upd_ne (by simp only [endBase_offset, splitBase_offset]; omega),
          upd_ne (by simp only [endBase_offset, startBase_offset]; omega)]
    have hsplit_eq : ∀ d < (n₁ + n₂), s'.mem (splitBase (n₁ + n₂) (twoM G) + d) =
        if d = curCls then st else if d = c then sp else s.mem (splitBase (n₁ + n₂) (twoM G) + d) :=
      fun d hd => by
        rw [hs'_noncls _ (Or.inr (by simp only [splitBase_offset, clsBase_offset]; omega))]
        dsimp only [s5, m5]
        by_cases h1 : d = curCls
        · subst h1; simp
        · rw [upd_ne (by omega), ite_eq_right h1,
            upd_ne (by simp only [splitBase_offset, endBase_offset]; omega),
            upd_ne (by simp only [splitBase_offset, startBase_offset]; omega)]
          by_cases h2 : d = c
          · subst h2; simp
          · rw [upd_ne (by omega), ite_eq_right h2,
              upd_ne (by simp only [splitBase_offset, startBase_offset]; omega)]
    have hcls_eq : ∀ v < (n₁ + n₂), s'.mem (clsBase (n₁ + n₂) (twoM G) + v) =
        if st ≤ s.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
          s.mem (posBase (n₁ + n₂) (twoM G) + v) < sp then curCls
        else s.mem (clsBase (n₁ + n₂) (twoM G) + v) := fun v hv => by
      set p := s.mem (posBase (n₁ + n₂) (twoM G) + v)
      have hp_lt : p < (n₁ + n₂) := hinv.pos_lt v hv
      have hpp5 : s5.mem (permBase (n₁ + n₂) (twoM G) + p) = v :=
        (hs5_outside_ses _ (Or.inl (by simp only [permBase_offset, startBase_offset]; omega))).trans
          (hinv.perm_pos v hv)
      rw [hs'_eq]
      by_cases hrange : st ≤ p ∧ p < sp
      · rw [ite_eq_left hrange]
        have := hr_in p hrange.1 (by omega)
        rwa [hpp5] at this
      · rw [ite_eq_right hrange]
        have hor : p < st ∨ st + (sp - st) ≤ p := by omega
        have := hr_out p hp_lt hor
        rw [hpp5] at this
        exact this.trans (hs5_outside_ses _ (Or.inl (by
          simp only [clsBase_offset, startBase_offset]; omega)))
    have hnumT_le_n : numT ≤ (n₁ + n₂) := by
      let f : Fin numT → Fin numCls₀ := fun j =>
        ⟨s.mem (touchedBase (n₁ + n₂) (twoM G) + j.1), hinv.touched_lt j.1 j.2⟩
      have hinj : Function.Injective f := fun a b hab =>
        Fin.ext (hinv.touched_inj a.1 a.2 b.1 b.2 (congrArg Fin.val hab))
      have h1 : numT ≤ numCls₀ := by simpa using Fintype.card_le_of_injective f hinj
      exact h1.trans (hinv.numCls₀_le.trans hinv.curCls_le)
    have hsum_eq : (∑ i : Fin numT, if idx + 1 ≤ i.1 then
          let ci := s'.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
          s'.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s'.mem (startBase (n₁ + n₂) (twoM G) + ci)
        else 0) + delta =
        ∑ i : Fin numT, if idx ≤ i.1 then
          let ci := s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
          s.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s.mem (startBase (n₁ + n₂) (twoM G) + ci)
        else 0 := by
      have hcongr : ∀ i : Fin numT,
          (if idx + 1 ≤ i.1 then
            let ci := s'.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
            s'.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s'.mem (startBase (n₁ + n₂) (twoM G) + ci)
          else 0) =
          if idx + 1 ≤ i.1 then
            let ci := s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
            s.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s.mem (startBase (n₁ + n₂) (twoM G) + ci)
          else 0 := fun i => by
        by_cases hge : idx + 1 ≤ i.1
        · rw [ite_eq_left hge, ite_eq_left hge]
          dsimp only
          have hin : i.1 < (n₁ + n₂) := lt_of_lt_of_le i.2 hnumT_le_n
          rw [htouched_eq i.1 hin]
          set ci := s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
          have hci_n : ci < (n₁ + n₂) :=
            lt_of_lt_of_le (lt_of_lt_of_le (hinv.touched_lt i.1 i.2) hinv.numCls₀_le) hinv.curCls_le
          rw [hsplit_eq ci hci_n, hstart_eq ci hci_n,
            ite_eq_right (hnot_later_cur i.1 hge i.2), ite_eq_right (hnot_later i.1 hge i.2),
            ite_eq_right (hnot_later_cur i.1 hge i.2), ite_eq_right (hnot_later i.1 hge i.2)]
        · rw [ite_eq_right hge, ite_eq_right hge]
      simp_rw [hcongr]
      exact hsum_drop fun i =>
        let ci := s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
        s.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s.mem (startBase (n₁ + n₂) (twoM G) + ci)
    refine ⟨hcost, by rw [hres_eq], ?_, houtside, hsum_eq⟩
    rw [hres_eq]
    dsimp only
    refine
      { csr := csrLoaded_of_agree hinv.csr fun a ha => houtside a (Or.inl ha)
        numCls₀_pos := hinv.numCls₀_pos
        numCls₀_le := Nat.le_succ_of_le hinv.numCls₀_le
        curCls_le := hcur_lt_n
        perm_lt := fun i hi => by rw [hperm_eq i hi]; exact hinv.perm_lt i hi
        pos_lt := fun v hv => by rw [hpos_eq v hv]; exact hinv.pos_lt v hv
        pos_perm := fun i hi => by
          rw [hperm_eq i hi, hpos_eq _ (hinv.perm_lt i hi)]; exact hinv.pos_perm i hi
        perm_pos := fun v hv => by
          rw [hpos_eq v hv, hperm_eq _ (hinv.pos_lt v hv)]; exact hinv.perm_pos v hv
        interval_bounds := fun d hd => by
          have hdn : d < (n₁ + n₂) := by omega
          rw [hstart_eq d hdn, hend_eq d hdn]
          by_cases h1 : d = curCls
          · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl]; exact ⟨hst_lt_sp, hsp_le_n⟩
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : d = c
            · subst h2; rw [ite_eq_left rfl]; exact ⟨hsplit, hen_le_n⟩
            · rw [ite_eq_right h2]; exact hinv.interval_bounds d (by omega)
        interval_sum := by
          rw [Fin.sum_univ_castSucc]
          have hlast : s'.mem (endBase (n₁ + n₂) (twoM G) + curCls) - s'.mem (startBase (n₁ +
            n₂) (twoM G) + curCls) =
              sp - st := by
            rw [hend_eq curCls hcur_lt_n, hstart_eq curCls hcur_lt_n, ite_eq_left rfl,
              ite_eq_left rfl]
          simp only [Fin.val_last]
          rw [hlast]
          have hprev : ∀ d : Fin curCls,
              s'.mem (endBase (n₁ + n₂) (twoM G) + d.1) - s'.mem (startBase (n₁ + n₂) (twoM G) +
                d.1) +
                (if d = ⟨c, hc_lt⟩ then sp - st else 0) =
              s.mem (endBase (n₁ + n₂) (twoM G) + d.1) - s.mem (startBase (n₁ + n₂) (twoM G) +
                d.1) := fun d => by
            have hdn : d.1 < (n₁ + n₂) := lt_of_lt_of_le d.2 hinv.curCls_le
            have hne : d.1 ≠ curCls := Nat.ne_of_lt d.2
            rw [hend_eq d.1 hdn, hstart_eq d.1 hdn, ite_eq_right hne, ite_eq_right hne]
            by_cases hdc : d.1 = c
            · have hdeq : d = ⟨c, hc_lt⟩ := Fin.ext hdc
              rw [ite_eq_left hdc, ite_eq_left hdeq, hdc]
              change en - sp + (sp - st) = en - st
              omega
            · have hdne : d ≠ ⟨c, hc_lt⟩ := fun h => hdc (congrArg Fin.val h)
              rw [ite_eq_right hdc, ite_eq_right hdne, add_zero]
          have hadd : (∑ d : Fin curCls,
                (s'.mem (endBase (n₁ + n₂) (twoM G) + d.1) - s'.mem (startBase (n₁ + n₂) (twoM G) +
                  d.1))) + (sp - st) =
              ∑ d : Fin curCls, (s.mem (endBase (n₁ + n₂) (twoM G) + d.1) - s.mem (startBase (n₁ +
                n₂) (twoM G) + d.1)) := by
            simp only [← hprev, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
          simpa [Fin.val_castSucc] using hadd.trans hinv.interval_sum
        pos_mem_interval := fun v hv => by
          dsimp only
          rw [hcls_eq v hv, hpos_eq v hv]
          have hv_int := hinv.pos_mem_interval v hv
          by_cases hr : st ≤ s.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
            s.mem (posBase (n₁ + n₂) (twoM G) + v) < sp
          · rw [ite_eq_left hr, hstart_eq curCls hcur_lt_n, hend_eq curCls hcur_lt_n,
              ite_eq_left rfl, ite_eq_left rfl]
            exact ⟨Nat.lt_succ_self _, hr.1, hr.2⟩
          · rw [ite_eq_right hr]
            have hcn : s.mem (clsBase (n₁ + n₂) (twoM G) + v) < (n₁ + n₂) :=
              lt_of_lt_of_le hv_int.1 hinv.curCls_le
            have hne : s.mem (clsBase (n₁ + n₂) (twoM G) + v) ≠ curCls := Nat.ne_of_lt hv_int.1
            rw [hstart_eq _ hcn, hend_eq _ hcn, ite_eq_right hne, ite_eq_right hne]
            by_cases hvc : s.mem (clsBase (n₁ + n₂) (twoM G) + v) = c
            · rw [ite_eq_left hvc]
              rw [hvc] at hv_int ⊢
              have hge : st ≤ s.mem (posBase (n₁ + n₂) (twoM G) + v) := hv_int.2.1
              exact ⟨by omega, by omega, hv_int.2.2⟩
            · rw [ite_eq_right hvc]
              exact ⟨by omega, hv_int.2.1, hv_int.2.2⟩
        cls_of_interval := fun d hd i hlo hhi => by
          have hdn : d < (n₁ + n₂) := by omega
          rw [hstart_eq d hdn] at hlo
          rw [hend_eq d hdn] at hhi
          by_cases h1 : d = curCls
          · subst h1
            rw [ite_eq_left rfl] at hlo hhi
            have hi_n : i < (n₁ + n₂) := lt_of_lt_of_le hhi hsp_le_n
            rw [hperm_eq i hi_n, hcls_eq _ (hinv.perm_lt i hi_n), hinv.pos_perm i hi_n,
              ite_eq_left ⟨hlo, hhi⟩]
          · rw [ite_eq_right h1] at hlo hhi
            by_cases h2 : d = c
            · subst h2
              rw [ite_eq_left rfl] at hlo
              have hi_n : i < (n₁ + n₂) := lt_of_lt_of_le hhi hen_le_n
              rw [hperm_eq i hi_n, hcls_eq _ (hinv.perm_lt i hi_n), hinv.pos_perm i hi_n,
                ite_eq_right (fun h => by omega)]
              exact hinv.cls_of_interval c hc_lt i (le_trans hst_lt_sp.le hlo) hhi
            · rw [ite_eq_right h2] at hlo
              have hd' : d < curCls := by omega
              have hi_n : i < (n₁ + n₂) := lt_of_lt_of_le hhi (hinv.interval_bounds d hd').2
              have hcl := hinv.cls_of_interval d hd' i hlo hhi
              rw [hperm_eq i hi_n, hcls_eq _ (hinv.perm_lt i hi_n), hinv.pos_perm i hi_n]
              have hnot_in : ¬(st ≤ i ∧ i < sp) := fun ⟨hge, hlt⟩ => by
                have hc_i := hinv.cls_of_interval c hc_lt i hge (lt_of_lt_of_le hlt hsp_le_en)
                exact h2 (hcl.symm.trans hc_i)
              rw [ite_eq_right hnot_in]
              exact hcl
        touched_lt := fun i hi => by
          rw [htouched_eq i (lt_of_lt_of_le hi hnumT_le_n)]; exact hinv.touched_lt i hi
        touched_inj := fun i hi j hj hij => by
          rw [htouched_eq i (lt_of_lt_of_le hi hnumT_le_n),
            htouched_eq j (lt_of_lt_of_le hj hnumT_le_n)] at hij
          exact hinv.touched_inj i hi j hj hij
        split_pending := fun i hi1 hi2 => by
          dsimp only
          have hin : i < (n₁ + n₂) := lt_of_lt_of_le hi2 hnumT_le_n
          rw [htouched_eq i hin]
          set ci := s.mem (touchedBase (n₁ + n₂) (twoM G) + i)
          have hci_n : ci < (n₁ + n₂) :=
            lt_of_lt_of_le (lt_of_lt_of_le (hinv.touched_lt i hi2) hinv.numCls₀_le) hinv.curCls_le
          have hne_c : ci ≠ c := hnot_later i hi1 hi2
          have hne_cur : ci ≠ curCls := hnot_later_cur i hi1 hi2
          rw [hstart_eq ci hci_n, hend_eq ci hci_n, hsplit_eq ci hci_n,
            ite_eq_right hne_cur, ite_eq_right hne_c,
            ite_eq_right hne_cur, ite_eq_right hne_cur, ite_eq_right hne_c]
          have hp := hinv.split_pending i (by omega) hi2
          refine ⟨hp.1, hp.2.1, fun v hv => ?_⟩
          rw [hpos_eq v.1 v.2]
          rw [hcls_eq v.1 v.2] at hv
          have hv_not : ¬(st ≤ s.mem (posBase (n₁ + n₂) (twoM G) + v.1) ∧
            s.mem (posBase (n₁ + n₂) (twoM G) + v.1) < sp) := by
            intro hr
            rw [ite_eq_left hr] at hv
            exact hne_cur hv.symm
          rw [ite_eq_right hv_not] at hv
          exact hp.2.2 v hv
        split_done := fun d hd hnot => by
          have hdn : d < (n₁ + n₂) := by omega
          rw [hsplit_eq d hdn, hstart_eq d hdn]
          by_cases h1 : d = curCls
          · subst h1; simp
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : d = c
            · subst h2; simp
            · rw [ite_eq_right h2, ite_eq_right h2]
              refine hinv.split_done d (by omega) fun i hi1 hi2 heq => ?_
              by_cases hi : i = idx
              · subst hi; exact h2 heq.symm
              · exact hnot i (by omega) hi2
                  ((htouched_eq i (lt_of_lt_of_le hi2 hnumT_le_n)).trans heq)
        refines_split := fun u v => by
          rw [hcls_eq u.1 u.2, hcls_eq v.1 v.2]
          have hprev := hinv.refines_split u v
          have hmem_new : ∀ w : Fin (n₁ + n₂),
              (st ≤ s.mem (posBase (n₁ + n₂) (twoM G) + w.1) ∧
                s.mem (posBase (n₁ + n₂) (twoM G) + w.1) < sp) ↔
              (s.mem (clsBase (n₁ + n₂) (twoM G) + w.1) = c ∧ G.Adj (toSum x) (toSum w)) :=
                fun w => by
            constructor
            · rintro ⟨h1, h2⟩
              have hcw : s.mem (clsBase (n₁ + n₂) (twoM G) + w.1) = c := by
                have := hinv.cls_of_interval c hc_lt (s.mem (posBase (n₁ + n₂) (twoM G) + w.1)) h1
                  (lt_of_lt_of_le h2 hsp_le_en)
                rwa [hinv.perm_pos w.1 w.2] at this
              exact ⟨hcw, (hpend.2.2 w hcw).mp h2⟩
            · rintro ⟨hcw, hadj⟩
              have hw_int := hinv.pos_mem_interval w.1 w.2
              rw [hcw] at hw_int
              exact ⟨hw_int.2.1, (hpend.2.2 w hcw).mpr hadj⟩
          have hne_cur_old : ∀ w : Fin (n₁ + n₂), s.mem (clsBase (n₁ + n₂) (twoM G) + w.1) ≠
            curCls := fun w =>
            Nat.ne_of_lt (hinv.pos_mem_interval w.1 w.2).1
          by_cases hu : st ≤ s.mem (posBase (n₁ + n₂) (twoM G) + u.1) ∧
            s.mem (posBase (n₁ + n₂) (twoM G) + u.1) < sp <;>
            by_cases hv : st ≤ s.mem (posBase (n₁ + n₂) (twoM G) + v.1) ∧
              s.mem (posBase (n₁ + n₂) (twoM G) + v.1) < sp
          · rw [ite_eq_left hu, ite_eq_left hv]
            obtain ⟨hcu, hxu⟩ := (hmem_new u).mp hu
            obtain ⟨hcv, hxv⟩ := (hmem_new v).mp hv
            exact iff_of_true rfl
              ⟨(hprev.mp (hcu.trans hcv.symm)).1, fun _ => iff_of_true hxu hxv⟩
          · rw [ite_eq_left hu, ite_eq_right hv]
            obtain ⟨hcu, hxu⟩ := (hmem_new u).mp hu
            refine iff_of_false (Ne.symm (hne_cur_old v)) ?_
            rintro ⟨hp_eq, hx_eq⟩
            have hcv : s.mem (clsBase (n₁ + n₂) (twoM G) + v.1) = c := by
              have hcl := hprev.mpr ⟨hp_eq, fun hnot => absurd hcu.symm (hnot idx le_rfl hidx)⟩
              exact hcl.symm.trans hcu
            have hxv : G.Adj (toSum x) (toSum v) :=
              (hx_eq fun i hi1 hi2 => by
                rw [htouched_eq i (lt_of_lt_of_le hi2 hnumT_le_n)]
                exact hnot_later_cur i hi1 hi2).mp hxu
            exact hv ((hmem_new v).mpr ⟨hcv, hxv⟩)
          · rw [ite_eq_right hu, ite_eq_left hv]
            obtain ⟨hcv, hxv⟩ := (hmem_new v).mp hv
            refine iff_of_false (hne_cur_old u) ?_
            rintro ⟨hp_eq, hx_eq⟩
            have hprev' := hinv.refines_split v u
            have hcu : s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = c := by
              have hcl := hprev'.mpr
                ⟨fun p hp => (hp_eq p hp).symm, fun hnot => absurd hcv.symm (hnot idx le_rfl hidx)⟩
              exact hcl.symm.trans hcv
            have hxu : G.Adj (toSum x) (toSum u) :=
              (hx_eq fun i hi1 hi2 => by
                rw [htouched_eq i (lt_of_lt_of_le hi2 hnumT_le_n), hcu]
                exact hnot_later i hi1 hi2).mpr hxv
            exact hu ((hmem_new u).mpr ⟨hcu, hxu⟩)
          · rw [ite_eq_right hu, ite_eq_right hv]
            constructor
            · intro hceq
              refine ⟨(hprev.mp hceq).1, fun hnot => ?_⟩
              by_cases hcu : s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = c
              · have hcv : s.mem (clsBase (n₁ + n₂) (twoM G) + v.1) = c := hceq.symm.trans hcu
                have hnu : ¬G.Adj (toSum x) (toSum u) := fun h => hu ((hmem_new u).mpr ⟨hcu, h⟩)
                have hnv : ¬G.Adj (toSum x) (toSum v) := fun h => hv ((hmem_new v).mpr ⟨hcv, h⟩)
                exact iff_of_false hnu hnv
              · refine (hprev.mp hceq).2 fun i hi1 hi2 heq => ?_
                by_cases hi : i = idx
                · subst hi; exact hcu heq.symm
                · exact hnot i (by omega) hi2
                    ((htouched_eq i (lt_of_lt_of_le hi2 hnumT_le_n)).trans heq)
            · rintro ⟨hp_eq, hx_eq⟩
              refine hprev.mpr ⟨hp_eq, fun hnot => ?_⟩
              exact hx_eq fun i hi1 hi2 heq =>
                hnot i (by omega) hi2
                  ((htouched_eq i (lt_of_lt_of_le hi2 hnumT_le_n)).symm.trans heq)
        rem_work_le := by
          have := hinv.rem_work_le
          dsimp only at this hsum_eq ⊢
          omega }
  · have hsp_eq_en : sp = en := by omega
    have hrun : res = (idx + 1, curCls) ∧
        s'.mem = Function.update s.mem (splitBase (n₁ + n₂) (twoM G) + c) st ∧
        memoryCost (splitStep ((n₁ + n₂, twoM G), (idx, curCls))) s ≤ 10 + 2 * delta := by
      have hncond : ¬(st < sp ∧ sp < en ∧ en ≤ (n₁ + n₂) ∧ curCls < (n₁ + n₂)) :=
        fun h => hsplit h.2.1
      obtain ⟨h1, h2, h3⟩ := splitStep_eval_nosplit hc_n hncond hst_le_n
      exact ⟨h1, congrArg Memory.State.mem h2, by rw [h3]; omega⟩
    obtain ⟨hres_eq, hmem_eq, hcost⟩ := hrun
    have houtside : ∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
      s'.mem a = s.mem a :=
      fun a ha => by
        rw [hmem_eq]; exact upd_ne (by
          simp only [cisTop_offset, splitBase_offset] at ha ⊢; omega)
    have hne_split : ∀ a, (a < splitBase (n₁ + n₂) (twoM G) ∨
      splitBase (n₁ + n₂) (twoM G) + (n₁ + n₂) ≤ a) → s'.mem a = s.mem a :=
      fun a ha => by rw [hmem_eq]; exact upd_ne (by omega)
    have hsum_eq : (∑ i : Fin numT, if idx + 1 ≤ i.1 then
          let ci := s'.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
          s'.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s'.mem (startBase (n₁ + n₂) (twoM G) + ci)
        else 0) + delta =
        ∑ i : Fin numT, if idx ≤ i.1 then
          let ci := s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
          s.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s.mem (startBase (n₁ + n₂) (twoM G) + ci)
        else 0 := by
      have hcongr : ∀ i : Fin numT,
          (if idx + 1 ≤ i.1 then
            let ci := s'.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
            s'.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s'.mem (startBase (n₁ + n₂) (twoM G) + ci)
          else 0) =
          if idx + 1 ≤ i.1 then
            let ci := s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
            s.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s.mem (startBase (n₁ + n₂) (twoM G) + ci)
          else 0 := fun i => by
        by_cases hge : idx + 1 ≤ i.1
        · rw [ite_eq_left hge, ite_eq_left hge]
          dsimp only
          have hci_n : s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1) < n₁ + n₂ :=
            lt_of_lt_of_le (lt_of_lt_of_le (hinv.touched_lt i.1 i.2) hinv.numCls₀_le) hinv.curCls_le
          rw [hne_split (touchedBase (n₁ + n₂) (twoM G) + i.1)
            (Or.inr (by simp only [touchedBase_offset, splitBase_offset]; omega))]
          rw [hmem_eq, upd_ne (by have := hnot_later i.1 hge i.2; omega),
            upd_ne (by simp only [startBase_offset, splitBase_offset]; omega)]
        · rw [ite_eq_right hge, ite_eq_right hge]
      simp_rw [hcongr]
      exact hsum_drop fun i =>
        let ci := s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
        s.mem (splitBase (n₁ + n₂) (twoM G) + ci) - s.mem (startBase (n₁ + n₂) (twoM G) + ci)
    refine ⟨hcost, by rw [hres_eq], ?_, houtside, hsum_eq⟩
    rw [hres_eq]
    dsimp only
    have hperm_eq : ∀ i < (n₁ + n₂), s'.mem (permBase (n₁ + n₂) (twoM G) + i) =
      s.mem (permBase (n₁ + n₂) (twoM G) + i) := fun i hi =>
      hne_split _ (Or.inl (by simp only [permBase_offset, splitBase_offset]; omega))
    have hpos_eq : ∀ v < (n₁ + n₂), s'.mem (posBase (n₁ + n₂) (twoM G) + v) =
      s.mem (posBase (n₁ + n₂) (twoM G) + v) := fun v hv =>
      hne_split _ (Or.inl (by simp only [posBase_offset, splitBase_offset]; omega))
    have hcls_eq : ∀ v < (n₁ + n₂), s'.mem (clsBase (n₁ + n₂) (twoM G) + v) =
      s.mem (clsBase (n₁ + n₂) (twoM G) + v) := fun v hv =>
      hne_split _ (Or.inl (by simp only [clsBase_offset, splitBase_offset]; omega))
    have hstart_eq : ∀ d < (n₁ + n₂), s'.mem (startBase (n₁ + n₂) (twoM G) + d) =
      s.mem (startBase (n₁ + n₂) (twoM G) + d) :=
      fun d hd => hne_split _ (Or.inl (by simp only [startBase_offset, splitBase_offset]; omega))
    have hend_eq : ∀ d < (n₁ + n₂), s'.mem (endBase (n₁ + n₂) (twoM G) + d) =
      s.mem (endBase (n₁ + n₂) (twoM G) + d) :=
      fun d hd => hne_split _ (Or.inl (by simp only [endBase_offset, splitBase_offset]; omega))
    have htouched_eq : ∀ i, s'.mem (touchedBase (n₁ + n₂) (twoM G) + i) =
      s.mem (touchedBase (n₁ + n₂) (twoM G) + i) :=
      fun i => hne_split _ (Or.inr (by simp only [touchedBase_offset, splitBase_offset]; omega))
    refine
      { csr := csrLoaded_of_agree hinv.csr fun a ha => houtside a (Or.inl ha)
        numCls₀_pos := hinv.numCls₀_pos
        numCls₀_le := hinv.numCls₀_le
        curCls_le := hinv.curCls_le
        perm_lt := fun i hi => by rw [hperm_eq i hi]; exact hinv.perm_lt i hi
        pos_lt := fun v hv => by rw [hpos_eq v hv]; exact hinv.pos_lt v hv
        pos_perm := fun i hi => by
          rw [hperm_eq i hi, hpos_eq _ (hinv.perm_lt i hi)]; exact hinv.pos_perm i hi
        perm_pos := fun v hv => by
          rw [hpos_eq v hv, hperm_eq _ (hinv.pos_lt v hv)]; exact hinv.perm_pos v hv
        interval_bounds := fun d hd => by
          have hdn : d < (n₁ + n₂) := lt_of_lt_of_le hd hinv.curCls_le
          rw [hstart_eq d hdn, hend_eq d hdn]; exact hinv.interval_bounds d hd
        interval_sum := by
          refine (Finset.sum_congr rfl fun d _ => ?_).trans hinv.interval_sum
          have hdn : d.1 < (n₁ + n₂) := lt_of_lt_of_le d.2 hinv.curCls_le
          rw [hend_eq d.1 hdn, hstart_eq d.1 hdn]
        pos_mem_interval := fun v hv => by
          dsimp only
          rw [hcls_eq v hv, hpos_eq v hv]
          have hv_int := hinv.pos_mem_interval v hv
          have hcn : s.mem (clsBase (n₁ + n₂) (twoM G) + v) < (n₁ + n₂) :=
            lt_of_lt_of_le hv_int.1 hinv.curCls_le
          rw [hstart_eq _ hcn, hend_eq _ hcn]; exact hv_int
        cls_of_interval := fun d hd i hlo hhi => by
          have hdn : d < (n₁ + n₂) := lt_of_lt_of_le hd hinv.curCls_le
          rw [hstart_eq d hdn] at hlo
          rw [hend_eq d hdn] at hhi
          have hi_n : i < (n₁ + n₂) := lt_of_lt_of_le hhi (hinv.interval_bounds d hd).2
          rw [hperm_eq i hi_n, hcls_eq _ (hinv.perm_lt i hi_n)]
          exact hinv.cls_of_interval d hd i hlo hhi
        touched_lt := fun i hi => by rw [htouched_eq]; exact hinv.touched_lt i hi
        touched_inj := fun i hi j hj hij => by
          rw [htouched_eq, htouched_eq] at hij; exact hinv.touched_inj i hi j hj hij
        split_pending := fun i hi1 hi2 => by
          dsimp only
          rw [htouched_eq]
          set ci := s.mem (touchedBase (n₁ + n₂) (twoM G) + i)
          have hci_n : ci < (n₁ + n₂) :=
            lt_of_lt_of_le (lt_of_lt_of_le (hinv.touched_lt i hi2) hinv.numCls₀_le) hinv.curCls_le
          rw [hstart_eq ci hci_n, hend_eq ci hci_n, hmem_eq,
            upd_ne (by have := hnot_later i hi1 hi2; omega)]
          have hp := hinv.split_pending i (by omega) hi2
          refine ⟨hp.1, hp.2.1, fun v hv => ?_⟩
          rw [upd_ne (by simp only [posBase_offset, splitBase_offset]; omega)]
          rw [upd_ne (by simp only [clsBase_offset, splitBase_offset]; omega)] at hv
          exact hp.2.2 v hv
        split_done := fun d hd hnot => by
          have hdn : d < (n₁ + n₂) := lt_of_lt_of_le hd hinv.curCls_le
          rw [hstart_eq d hdn, hmem_eq]
          by_cases hdc : d = c
          · subst hdc; rw [Function.update_self]
          · rw [upd_ne (by omega)]
            refine hinv.split_done d hd fun i hi1 hi2 heq => ?_
            by_cases hi : i = idx
            · subst hi; exact hdc heq.symm
            · exact hnot i (by omega) hi2 ((htouched_eq i).trans heq)
        refines_split := fun u v => by
          rw [hcls_eq u.1 u.2, hcls_eq v.1 v.2]
          have hprev := hinv.refines_split u v
          constructor
          · intro hceq
            refine ⟨(hprev.mp hceq).1, fun hnot => ?_⟩
            by_cases hcu : s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = c
            · have hcv : s.mem (clsBase (n₁ + n₂) (twoM G) + v.1) = c := hceq.symm.trans hcu
              have hu_int := hinv.pos_mem_interval u.1 u.2
              have hv_int := hinv.pos_mem_interval v.1 v.2
              rw [hcu] at hu_int; rw [hcv] at hv_int
              have hu_lt : s.mem (posBase (n₁ + n₂) (twoM G) + u.1) < sp := by
                rw [hsp_eq_en]; exact hu_int.2.2
              have hv_lt : s.mem (posBase (n₁ + n₂) (twoM G) + v.1) < sp := by
                rw [hsp_eq_en]; exact hv_int.2.2
              exact iff_of_true ((hpend.2.2 u hcu).mp hu_lt) ((hpend.2.2 v hcv).mp hv_lt)
            · refine (hprev.mp hceq).2 fun i hi1 hi2 heq => ?_
              by_cases hi : i = idx
              · subst hi; exact hcu heq.symm
              · exact hnot i (by omega) hi2 ((htouched_eq i).trans heq)
          · rintro ⟨hp_eq, hx_eq⟩
            refine hprev.mpr ⟨hp_eq, fun hnot => ?_⟩
            exact hx_eq fun i hi1 hi2 heq =>
              hnot i (by omega) hi2 ((htouched_eq i).symm.trans heq)
        rem_work_le := by
          have := hinv.rem_work_le
          dsimp only at this hsum_eq ⊢
          omega }

end Papers.arxiv_2505_05213
