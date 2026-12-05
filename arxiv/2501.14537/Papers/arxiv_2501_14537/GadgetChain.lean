module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Böckenhauer, Melvin Jahn,
   Dennis Komm, Moritz Stocker, "Forbidden Subgraph Problems with Predictions",
   arXiv:2501.14537, https://arxiv.org/abs/2501.14537. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14537.Gadgets

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Adaptive Gadget Chain Construction against Online Algorithms

This module implements the adaptive adversary constructing a chain of `m` twin-free blow-up
gadgets against any deterministic online prediction algorithm `alg : OnlinePredictionAlg H`,
uniformly across all three `CombineMode`s (`disjoint`, `shareNoEdges`, `shareComplete`).

## Main results

* `exists_completed_chain_of_isRobust`: for any `w`-robust prediction algorithm `alg` on a
  twin-free graph `H : SimpleGraph (Fin k)` (`1 < k`) satisfying `HasNoCrossGadgetCopy`, and any
  `m : ℕ`, there exists an online graph `G` with advice `u` satisfying `optCost H G = m`,
  `IsHittingSet H G (adviceSet u)`, `m * k ≤ alg.cost G u`,
  `m * (k - 1) ≤ (alg.run G u \ adviceSet u).card`, and at most `m` (resp. `1`) undeleted
  advice-1 vertices in `disjoint` (resp. sharing) mode.
* `exists_gadget_remark_properties` (Remark 1): single-gadget and
  `m`-gadget structural properties of the adaptive adversary for any competitive algorithm.
-/

public section

namespace Papers.arxiv_2501_14537

open SimpleGraph

/-! ### Completed chain states, active gadget states, and invariants -/

section AdaptiveBuilder

/-- A state with `gadgets.length` completed gadgets on `Fin n`. -/
private structure ChainState (k : ℕ) where
  n : ℕ
  G : SimpleGraph (Fin n)
  u : Fin n → Bool
  gadgets : List (GadgetData n k)

/-- A state with `gadgets.length` completed gadgets plus one active gadget `cur` on `Fin n`. -/
private structure ActiveState (k : ℕ) where
  n : ℕ
  G : SimpleGraph (Fin n)
  u : Fin n → Bool
  gadgets : List (GadgetData n k)
  cur : GadgetData n k

/-- The full list of gadgets of an `ActiveState`: completed gadgets followed by `cur`. -/
private def ActiveState.allGadgets {k : ℕ} (st : ActiveState k) : List (GadgetData st.n k) :=
  st.gadgets ++ [st.cur]

private theorem ActiveState.allGadgets_length {k : ℕ} (st : ActiveState k) :
    st.allGadgets.length = st.gadgets.length + 1 := by
  simp [ActiveState.allGadgets]

private theorem ActiveState.allGadgets_val_lt {k : ℕ} (st : ActiveState k)
    (i : Fin st.allGadgets.length) : i.1 < st.gadgets.length + 1 :=
  st.allGadgets_length ▸ i.2

private theorem ActiveState.allGadgets_get_lt {k : ℕ} (st : ActiveState k)
    (i : Fin st.allGadgets.length) (hi : i.1 < st.gadgets.length) :
    st.allGadgets.get i = st.gadgets.get ⟨i.1, hi⟩ := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  change (st.gadgets ++ [st.cur])[i.1]'i.2 = st.gadgets[i.1]'hi
  exact List.getElem_append_left hi

private theorem ActiveState.allGadgets_get_last {k : ℕ} (st : ActiveState k)
    (i : Fin st.allGadgets.length) (hi : i.1 = st.gadgets.length) :
    st.allGadgets.get i = st.cur := by
  rw [List.get_eq_getElem]
  change (st.gadgets ++ [st.cur])[i.1]'i.2 = st.cur
  simp [hi]

private theorem allGadgets_index_cases {k : ℕ} (st : ActiveState k)
    (i : Fin st.allGadgets.length) : i.1 < st.gadgets.length ∨ i.1 = st.gadgets.length := by
  have h := st.allGadgets_val_lt i
  omega

private theorem list_map_get {α β : Type*} (f : α → β) (l : List α)
    (i : Fin (l.map f).length) (hi : i.1 < l.length) :
    (l.map f).get i = f (l.get ⟨i.1, hi⟩) := by
  simp [List.get_eq_getElem]

/-- Full invariant for a completed `ChainState`. -/
private structure ChainInv {k : ℕ} (H : SimpleGraph (Fin k)) (trueTwinMode : Bool)
    (mode : CombineMode) (alg : OnlinePredictionAlg H) (st : ChainState k) : Prop where
  geom : ChainGeom H trueTwinMode mode st.G st.gadgets
  orig_mem : ∀ i : Fin st.gadgets.length, ∀ j : Fin k,
    (st.gadgets.get i).orig j ∈ (st.gadgets.get i).verts ∧
      (st.gadgets.get i).cls ((st.gadgets.get i).orig j) = j
  advice_eq : ∀ i : Fin st.gadgets.length, ∀ v ∈ (st.gadgets.get i).verts,
    st.u v = decide (((st.gadgets.get i).cls v).1 = 0)
  opt_uniq : ∀ i : Fin st.gadgets.length, ∀ v ∈ (st.gadgets.get i).verts,
    (st.gadgets.get i).cls v = (st.gadgets.get i).optIdx →
      v = (st.gadgets.get i).orig (st.gadgets.get i).optIdx
  at_most_one_alive : ∀ i : Fin st.gadgets.length,
    ∀ v₁ ∈ (st.gadgets.get i).verts, ∀ v₂ ∈ (st.gadgets.get i).verts,
      v₁ ∉ alg.run st.G st.u → v₂ ∉ alg.run st.G st.u →
      (st.gadgets.get i).cls v₁ = (st.gadgets.get i).cls v₂ → v₁ = v₂
  orig_deleted : ∀ i : Fin st.gadgets.length, ∀ j : Fin k,
    (st.gadgets.get i).orig j ∈ alg.run st.G st.u
  orig_disjoint : ∀ i₁ i₂ : Fin st.gadgets.length, i₁.1 < i₂.1 →
    ∀ j : Fin k, (st.gadgets.get i₁).orig j ∉ (st.gadgets.get i₂).verts
  share_alive_last : mode ≠ .disjoint →
    ∀ v : Fin st.n, st.u v = true → v ∉ alg.run st.G st.u →
      ∃ hlen : 0 < st.gadgets.length,
        v ∈ (st.gadgets.get ⟨st.gadgets.length - 1, by omega⟩).verts

/-- Full invariant for an `ActiveState` whose active gadget `cur` has presented classes `< t`. -/
private structure ActiveInv {k : ℕ} (H : SimpleGraph (Fin k)) (trueTwinMode : Bool)
    (mode : CombineMode) (alg : OnlinePredictionAlg H) (t : ℕ) (st : ActiveState k) : Prop where
  ht_pos : 1 ≤ t
  ht_le : t ≤ k
  geom : ChainGeom H trueTwinMode mode st.G st.allGadgets
  prev_orig_mem : ∀ i : Fin st.gadgets.length, ∀ j : Fin k,
    (st.gadgets.get i).orig j ∈ (st.gadgets.get i).verts ∧
      (st.gadgets.get i).cls ((st.gadgets.get i).orig j) = j
  cur_orig_mem : ∀ j : Fin k, j.1 < t →
    st.cur.orig j ∈ st.cur.verts ∧ st.cur.cls (st.cur.orig j) = j
  advice_eq : ∀ i : Fin st.allGadgets.length, ∀ v ∈ (st.allGadgets.get i).verts,
    st.u v = decide (((st.allGadgets.get i).cls v).1 = 0)
  prev_opt_uniq : ∀ i : Fin st.gadgets.length, ∀ v ∈ (st.gadgets.get i).verts,
    (st.gadgets.get i).cls v = (st.gadgets.get i).optIdx →
      v = (st.gadgets.get i).orig (st.gadgets.get i).optIdx
  cur_opt_uniq : st.cur.optIdx.1 < t ∧
    ∀ v ∈ st.cur.verts, st.cur.cls v = st.cur.optIdx → v = st.cur.orig st.cur.optIdx
  cur_alive_orig_uniq : ∀ j : Fin k, j.1 < t → st.cur.orig j ∉ alg.run st.G st.u →
    ∀ v ∈ st.cur.verts, st.cur.cls v = j → v = st.cur.orig j
  at_most_one_alive : ∀ i : Fin st.allGadgets.length,
    ∀ v₁ ∈ (st.allGadgets.get i).verts, ∀ v₂ ∈ (st.allGadgets.get i).verts,
      v₁ ∉ alg.run st.G st.u → v₂ ∉ alg.run st.G st.u →
      (st.allGadgets.get i).cls v₁ = (st.allGadgets.get i).cls v₂ → v₁ = v₂
  prev_orig_deleted : ∀ i : Fin st.gadgets.length, ∀ j : Fin k,
    (st.gadgets.get i).orig j ∈ alg.run st.G st.u
  orig_disjoint : ∀ i₁ i₂ : Fin st.allGadgets.length, i₁.1 < i₂.1 →
    ∀ h1 : i₁.1 < st.gadgets.length, ∀ j : Fin k,
      (st.gadgets.get ⟨i₁.1, h1⟩).orig j ∉ (st.allGadgets.get i₂).verts
  share_alive_cur : mode ≠ .disjoint →
    ∀ v : Fin st.n, st.u v = true → v ∉ alg.run st.G st.u → v ∈ st.cur.verts

private theorem cls_eq_zero_of_chainInv {k : ℕ} (hk0 : 0 < k) {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} {alg : OnlinePredictionAlg H} {cs : ChainState k}
    (hinv : ChainInv H trueTwinMode mode alg cs) (i : Fin cs.gadgets.length) {v : Fin cs.n}
    (hv : v ∈ (cs.gadgets.get i).verts) (hu : cs.u v = true) :
    (cs.gadgets.get i).cls v = ⟨0, hk0⟩ := by
  have ha := hinv.advice_eq i v hv
  rw [hu] at ha
  exact Fin.ext (by simpa using ha.symm)

private theorem isGadgetBlowup_singleton {k n : ℕ} (H : SimpleGraph (Fin k)) (trueTwinMode : Bool)
    (G : SimpleGraph (Fin n)) (x : Fin n) (cls : Fin n → Fin k) :
    IsGadgetBlowup H trueTwinMode G {x} cls := by
  rw [isGadgetBlowup_iff]
  intro a ha b hb
  obtain rfl := Finset.mem_singleton.mp ha
  obtain rfl := Finset.mem_singleton.mp hb
  simp

/-- Empty initial `ChainState` with `0` vertices and `0` gadgets. -/
private def emptyChainState (k : ℕ) : ChainState k where
  n := 0
  G := ⊥
  u := Fin.elim0
  gadgets := []

private theorem emptyChainInv {k : ℕ} (H : SimpleGraph (Fin k)) (trueTwinMode : Bool)
    (mode : CombineMode) (alg : OnlinePredictionAlg H) :
    ChainInv H trueTwinMode mode alg (emptyChainState k) where
  geom :=
    { cover := fun v ↦ Fin.elim0 v
      blowup := fun i ↦ Fin.elim0 i
      disjoint_far := fun i ↦ Fin.elim0 i
      disjoint_mode := fun _ i ↦ Fin.elim0 i
      share_adj := fun i ↦ Fin.elim0 i
      cross_edge := fun x ↦ Fin.elim0 x }
  orig_mem := fun i ↦ Fin.elim0 i
  advice_eq := fun i ↦ Fin.elim0 i
  opt_uniq := fun i ↦ Fin.elim0 i
  at_most_one_alive := fun i ↦ Fin.elim0 i
  orig_deleted := fun i ↦ Fin.elim0 i
  orig_disjoint := fun i ↦ Fin.elim0 i
  share_alive_last := fun _ v ↦ Fin.elim0 v

/-- Add one fresh vertex `Fin.last st.n` of class `j` to `st.cur`. -/
private def addActiveVertex {k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin k))
    (trueTwinMode : Bool) (mode : CombineMode) (st : ActiveState k) (j : Fin k)
    (setOrig : Bool) (optIdx' : Fin k) : ActiveState k where
  n := st.n + 1
  G := extendGraph H trueTwinMode mode st.G st.cur.verts st.cur.cls j
  u := extendAdvice st.u j
  gadgets := st.gadgets.map (liftGadgetData hk)
  cur :=
    { verts := insert (Fin.last st.n) (st.cur.verts.map Fin.castSuccEmb)
      cls := Fin.lastCases j st.cur.cls
      orig := fun r ↦
        if setOrig ∧ r = j then Fin.last st.n else Fin.castSucc (st.cur.orig r)
      optIdx := optIdx' }

private theorem addActiveVertex_gadgets_length {k : ℕ} {hk : 0 < k}
    {H : SimpleGraph (Fin k)} {trueTwinMode : Bool} {mode : CombineMode}
    {st : ActiveState k} {j : Fin k} {setOrig : Bool} {optIdx' : Fin k} :
    (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').gadgets.length =
      st.gadgets.length :=
  List.length_map _

private theorem addActiveVertex_allGadgets_length {k : ℕ} {hk : 0 < k}
    {H : SimpleGraph (Fin k)} {trueTwinMode : Bool} {mode : CombineMode}
    {st : ActiveState k} {j : Fin k} {setOrig : Bool} {optIdx' : Fin k} :
    (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').allGadgets.length =
      st.allGadgets.length := by
  rw [ActiveState.allGadgets_length, ActiveState.allGadgets_length,
    addActiveVertex_gadgets_length]

private theorem mem_addActiveVertex_cur_castSucc {k : ℕ} {hk : 0 < k}
    {H : SimpleGraph (Fin k)} {trueTwinMode : Bool} {mode : CombineMode}
    {st : ActiveState k} {j : Fin k} {setOrig : Bool} {optIdx' : Fin k} (w : Fin st.n) :
    Fin.castSucc w ∈ (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').cur.verts ↔
      w ∈ st.cur.verts := by
  change Fin.castSucc w ∈ insert (Fin.last st.n) (st.cur.verts.map Fin.castSuccEmb) ↔
    w ∈ st.cur.verts
  simp [Fin.castSucc_ne_last]

private theorem addActiveVertex_allGadgets_get_lt {k : ℕ} {hk : 0 < k}
    {H : SimpleGraph (Fin k)} {trueTwinMode : Bool} {mode : CombineMode}
    {st : ActiveState k} {j : Fin k} {setOrig : Bool} {optIdx' : Fin k}
    (i : Fin (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').allGadgets.length)
    (hi : i.1 < st.gadgets.length) :
    (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').allGadgets.get i =
      liftGadgetData hk (st.gadgets.get ⟨i.1, hi⟩) := by
  have hi' : i.1 < (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').gadgets.length :=
    by rw [addActiveVertex_gadgets_length]; exact hi
  rw [ActiveState.allGadgets_get_lt _ i hi']
  exact list_map_get (liftGadgetData hk) st.gadgets ⟨i.1, hi'⟩ hi

private theorem addActiveVertex_allGadgets_get_last {k : ℕ} {hk : 0 < k}
    {H : SimpleGraph (Fin k)} {trueTwinMode : Bool} {mode : CombineMode}
    {st : ActiveState k} {j : Fin k} {setOrig : Bool} {optIdx' : Fin k}
    (i : Fin (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').allGadgets.length)
    (hi : i.1 = st.gadgets.length) :
    (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').allGadgets.get i =
      (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').cur := by
  have hi' : i.1 = (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').gadgets.length :=
    by rw [addActiveVertex_gadgets_length]; exact hi
  exact ActiveState.allGadgets_get_last _ i hi'

private theorem addActiveVertex_mem_old {k : ℕ} {hk : 0 < k} {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} {st : ActiveState k} {j : Fin k}
    {setOrig : Bool} {optIdx' : Fin k}
    (i : Fin (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').allGadgets.length)
    (w : Fin st.n) :
    Fin.castSucc w ∈
      ((addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').allGadgets.get i).verts ↔
      w ∈ (st.allGadgets.get ⟨i.1, by
        have h := i.2
        have hl := addActiveVertex_allGadgets_length (hk := hk) (H := H)
          (trueTwinMode := trueTwinMode) (mode := mode) (st := st) (j := j)
          (setOrig := setOrig) (optIdx' := optIdx')
        omega⟩).verts := by
  have hlen := addActiveVertex_gadgets_length (hk := hk) (H := H) (trueTwinMode := trueTwinMode)
    (mode := mode) (st := st) (j := j) (setOrig := setOrig) (optIdx' := optIdx')
  rcases allGadgets_index_cases (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx') i with
    hlt | heq
  · rw [hlen] at hlt
    rw [addActiveVertex_allGadgets_get_lt i hlt, st.allGadgets_get_lt _ hlt]
    exact mem_liftGadgetData_verts hk _ w
  · rw [hlen] at heq
    rw [addActiveVertex_allGadgets_get_last i heq, st.allGadgets_get_last _ heq]
    exact mem_addActiveVertex_cur_castSucc w

/-- Core `ChainGeom` preservation for `addActiveVertex`. -/
private theorem addActiveVertex_geom {k : ℕ} (hk : 0 < k) {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} {alg : OnlinePredictionAlg H}
    {t : ℕ} {st : ActiveState k} (hinv : ActiveInv H trueTwinMode mode alg t st)
    (j : Fin k) (setOrig : Bool) (optIdx' : Fin k)
    (hnot_set0 : ¬ (setOrig = true ∧ j.1 = 0)) :
    ChainGeom H trueTwinMode mode
      (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').G
      (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx').allGadgets := by
  set st' := addActiveVertex hk H trueTwinMode mode st j setOrig optIdx'
  have hlen : st'.gadgets.length = st.gadgets.length := addActiveVertex_gadgets_length
  have hall_len : st'.allGadgets.length = st.allGadgets.length := addActiveVertex_allGadgets_length
  have hcur_blowup : IsGadgetBlowup H trueTwinMode st'.G st'.cur.verts st'.cur.cls := by
    rw [isGadgetBlowup_iff]
    intro a ha b hb
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => simp [st', addActiveVertex]
      | cast w =>
        have hw : w ∈ st.cur.verts := (mem_addActiveVertex_cur_castSucc w).mp hb
        simp only [st', addActiveVertex, extendGraph_adj_last_castSucc, hw, ↓reduceIte,
          Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ⟨fun h ↦ ⟨(Fin.castSucc_ne_last w).symm, h⟩, fun h ↦ h.2⟩
    | cast u =>
      have hu : u ∈ st.cur.verts := (mem_addActiveVertex_cur_castSucc u).mp ha
      induction b using Fin.lastCases with
      | last =>
        simp only [st', addActiveVertex, extendGraph_adj_castSucc_last, hu, ↓reduceIte,
          Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ⟨fun h ↦ ⟨Fin.castSucc_ne_last u, h⟩, fun h ↦ h.2⟩
      | cast w =>
        have hw : w ∈ st.cur.verts := (mem_addActiveVertex_cur_castSucc w).mp hb
        have hprev := hinv.geom.blowup ⟨st.gadgets.length, by rw [st.allGadgets_length]; omega⟩
        rw [st.allGadgets_get_last _ rfl, isGadgetBlowup_iff] at hprev
        simp only [st', addActiveVertex, extendGraph_adj_castSucc, Fin.lastCases_castSucc]
        rw [hprev u hu w hw]
        simp [Fin.castSucc_inj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cover
    intro v
    induction v using Fin.lastCases with
    | last =>
      refine ⟨⟨st.gadgets.length, by rw [st'.allGadgets_length, hlen]; omega⟩, ?_⟩
      rw [addActiveVertex_allGadgets_get_last _ rfl]
      exact Finset.mem_insert_self _ _
    | cast w =>
      obtain ⟨i, hi⟩ := hinv.geom.cover w
      have hi' : i.1 < st'.allGadgets.length := hall_len.symm ▸ i.2
      refine ⟨⟨i.1, hi'⟩, (addActiveVertex_mem_old ⟨i.1, hi'⟩ w).mpr hi⟩
  · -- blowup
    intro i
    rcases allGadgets_index_cases st' i with hlt | heq
    · rw [hlen] at hlt
      rw [addActiveVertex_allGadgets_get_lt i hlt]
      have hbi := hinv.geom.blowup ⟨i.1, by rw [st.allGadgets_length]; omega⟩
      rw [st.allGadgets_get_lt _ hlt, isGadgetBlowup_iff] at hbi
      rw [isGadgetBlowup_iff]
      intro a ha b hb
      obtain ⟨u, hu, rfl⟩ := exists_of_mem_liftGadgetData_verts ha
      obtain ⟨w, hw, rfl⟩ := exists_of_mem_liftGadgetData_verts hb
      simp only [liftGadgetData_cls_castSucc, st', addActiveVertex, extendGraph_adj_castSucc]
      rw [hbi u hu w hw]
      simp [Fin.castSucc_inj]
    · rw [hlen] at heq
      rw [addActiveVertex_allGadgets_get_last i heq]
      exact hcur_blowup
  · -- disjoint_far
    intro i₁ i₂ hfar
    have hi2 := st'.allGadgets_val_lt i₂
    have h1_lt : i₁.1 < st.gadgets.length := by omega
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [addActiveVertex_allGadgets_get_lt i₁ h1_lt] at hv₁
    obtain ⟨w, hw₁, rfl⟩ := exists_of_mem_liftGadgetData_verts hv₁
    have hw₂ := (addActiveVertex_mem_old i₂ w).mp hv₂
    have hi1_st : i₁.1 < st.allGadgets.length := hall_len ▸ i₁.2
    have hi2_st : i₂.1 < st.allGadgets.length := hall_len ▸ i₂.2
    have hw₁' : w ∈ (st.allGadgets.get ⟨i₁.1, hi1_st⟩).verts := by
      rw [st.allGadgets_get_lt _ h1_lt]; exact hw₁
    exact Finset.disjoint_left.mp
      (hinv.geom.disjoint_far ⟨i₁.1, hi1_st⟩ ⟨i₂.1, hi2_st⟩ hfar) hw₁' hw₂
  · -- disjoint_mode
    intro hdisj i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    induction v using Fin.lastCases with
    | last =>
      rcases allGadgets_index_cases st' i₁ with h1 | h1
      · rw [hlen] at h1
        rw [addActiveVertex_allGadgets_get_lt i₁ h1] at hv₁
        exact notMem_liftGadgetData_last hk _ hv₁
      · rcases allGadgets_index_cases st' i₂ with h2 | h2
        · rw [hlen] at h2
          rw [addActiveVertex_allGadgets_get_lt i₂ h2] at hv₂
          exact notMem_liftGadgetData_last hk _ hv₂
        · exact hne (Fin.ext (h1.trans h2.symm))
    | cast w =>
      have hw₁ := (addActiveVertex_mem_old i₁ w).mp hv₁
      have hw₂ := (addActiveVertex_mem_old i₂ w).mp hv₂
      have hi1_st : i₁.1 < st.allGadgets.length := hall_len ▸ i₁.2
      have hi2_st : i₂.1 < st.allGadgets.length := hall_len ▸ i₂.2
      have hne' : (⟨i₁.1, hi1_st⟩ : Fin st.allGadgets.length) ≠ ⟨i₂.1, hi2_st⟩ :=
        fun h ↦ hne (Fin.ext (Fin.mk.inj h))
      exact Finset.disjoint_left.mp
        (hinv.geom.disjoint_mode hdisj ⟨i₁.1, hi1_st⟩ ⟨i₂.1, hi2_st⟩ hne') hw₁ hw₂
  · -- share_adj
    intro i₁ i₂ hadj v hv₁ hv₂
    have hi2 := st'.allGadgets_val_lt i₂
    have h1_lt : i₁.1 < st.gadgets.length := by omega
    rw [addActiveVertex_allGadgets_get_lt i₁ h1_lt] at hv₁ ⊢
    obtain ⟨w, hw₁, rfl⟩ := exists_of_mem_liftGadgetData_verts hv₁
    have hw₂ := (addActiveVertex_mem_old i₂ w).mp hv₂
    have hi1_st : i₁.1 < st.allGadgets.length := hall_len ▸ i₁.2
    have hi2_st : i₂.1 < st.allGadgets.length := hall_len ▸ i₂.2
    have hw₁' : w ∈ (st.allGadgets.get ⟨i₁.1, hi1_st⟩).verts := by
      rw [st.allGadgets_get_lt _ h1_lt]; exact hw₁
    obtain ⟨hk', heq, hc1, hc2⟩ :=
      hinv.geom.share_adj ⟨i₁.1, hi1_st⟩ ⟨i₂.1, hi2_st⟩ hadj w hw₁' hw₂
    rw [st.allGadgets_get_lt _ h1_lt] at hc1
    rcases allGadgets_index_cases st' i₂ with h2 | h2
    · rw [hlen] at h2
      rw [addActiveVertex_allGadgets_get_lt i₂ h2]
      rw [st.allGadgets_get_lt _ h2] at heq hc2
      exact ⟨hk', by rw [liftGadgetData_orig, heq], by rw [liftGadgetData_cls_castSucc, hc1],
        by rw [liftGadgetData_cls_castSucc, hc2]⟩
    · rw [hlen] at h2
      rw [addActiveVertex_allGadgets_get_last i₂ h2]
      rw [st.allGadgets_get_last _ h2] at heq hc2
      have hns : ¬ (setOrig = true ∧ (⟨0, hk'⟩ : Fin k) = j) := by
        rintro ⟨hs, h0j⟩
        exact hnot_set0 ⟨hs, congrArg Fin.val h0j.symm⟩
      refine ⟨hk', ?_, by rw [liftGadgetData_cls_castSucc, hc1],
        by simp [st', addActiveVertex, hc2]⟩
      simp [st', addActiveVertex, hns, heq]
  · -- cross_edge
    intro x y hne hno
    have hnot_cur : ∀ w : Fin st.n,
        (¬ ∃ i : Fin st'.allGadgets.length, Fin.last st.n ∈ (st'.allGadgets.get i).verts ∧
          Fin.castSucc w ∈ (st'.allGadgets.get i).verts) → w ∉ st.cur.verts := fun w h hw ↦
      h ⟨⟨st.gadgets.length, by rw [st'.allGadgets_length, hlen]; omega⟩,
        by rw [addActiveVertex_allGadgets_get_last _ rfl]; exact Finset.mem_insert_self _ _,
        by
          rw [addActiveVertex_allGadgets_get_last _ rfl]
          exact (mem_addActiveVertex_cur_castSucc w).mpr hw⟩
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => exact (hne rfl).elim
      | cast w =>
        simp only [st', addActiveVertex, extendGraph_adj_last_castSucc, hnot_cur w hno, ↓reduceIte]
        split_ifs with hm <;> simp [hm]
    | cast u =>
      induction y using Fin.lastCases with
      | last =>
        have hu_not := hnot_cur u (fun ⟨i, h1, h2⟩ ↦ hno ⟨i, h2, h1⟩)
        simp only [st', addActiveVertex, extendGraph_adj_castSucc_last, hu_not, ↓reduceIte]
        split_ifs with hm <;> simp [hm]
      | cast w =>
        have hno_uw : ¬ ∃ i : Fin st.allGadgets.length,
            u ∈ (st.allGadgets.get i).verts ∧ w ∈ (st.allGadgets.get i).verts := by
          rintro ⟨i, hu, hw⟩
          have hi' : i.1 < st'.allGadgets.length := hall_len.symm ▸ i.2
          refine hno ⟨⟨i.1, hi'⟩, (addActiveVertex_mem_old ⟨i.1, hi'⟩ u).mpr hu,
            (addActiveVertex_mem_old ⟨i.1, hi'⟩ w).mpr hw⟩
        simpa only [st', addActiveVertex, extendGraph_adj_castSucc] using
          hinv.geom.cross_edge u w (fun h ↦ hne (congrArg Fin.castSucc h)) hno_uw

/-- Full `ActiveInv` preservation for `addActiveVertex`. -/
private theorem addActiveVertex_inv {k : ℕ} (hk : 0 < k) {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} {alg : OnlinePredictionAlg H}
    {t t' : ℕ} {st : ActiveState k} (hinv : ActiveInv H trueTwinMode mode alg t st)
    (j : Fin k) (setOrig : Bool) (optIdx' : Fin k)
    (hno_alive_j : ∀ v ∈ st.cur.verts, st.cur.cls v = j → v ∈ alg.run st.G st.u)
    (hcases :
      (setOrig = true ∧ j.1 = t ∧ t' = t + 1 ∧ t' ≤ k ∧ optIdx' = st.cur.optIdx ∧
        ∀ v ∈ st.cur.verts, st.cur.cls v ≠ j) ∨
      (setOrig = false ∧ t' = t ∧ optIdx'.1 < t ∧ optIdx' ≠ j ∧
        ∀ v ∈ st.cur.verts, st.cur.cls v = optIdx' → v = st.cur.orig optIdx')) :
    ActiveInv H trueTwinMode mode alg t'
      (addActiveVertex hk H trueTwinMode mode st j setOrig optIdx') := by
  set st' := addActiveVertex hk H trueTwinMode mode st j setOrig optIdx'
  have hlen : st'.gadgets.length = st.gadgets.length := addActiveVertex_gadgets_length
  have hall_len : st'.allGadgets.length = st.allGadgets.length := addActiveVertex_allGadgets_length
  have hnot_set0 : ¬ (setOrig = true ∧ j.1 = 0) := by
    rintro ⟨hs, hj0⟩
    rcases hcases with ⟨_, hjt, _, _, _, _⟩ | ⟨hs', _⟩
    · have := hinv.ht_pos; omega
    · exact Bool.false_ne_true (hs'.symm.trans hs)
  have hgeom := addActiveVertex_geom hk hinv j setOrig optIdx' hnot_set0
  have hmono : ∀ v : Fin st.n, v ∈ alg.run st.G st.u → Fin.castSucc v ∈ alg.run st'.G st'.u :=
    fun v hv ↦ alg_mono_extend alg hv
  have hget_g : ∀ i : Fin st'.gadgets.length,
      st'.gadgets.get i = liftGadgetData hk (st.gadgets.get ⟨i.1, hlen ▸ i.2⟩) :=
    fun i ↦ list_map_get (liftGadgetData hk) st.gadgets i (hlen ▸ i.2)
  refine ⟨?_, ?_, hgeom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hcases with ⟨_, _, rfl, _, _, _⟩ | ⟨_, rfl, _, _, _⟩ <;> omega
  · rcases hcases with ⟨_, _, rfl, hle, _, _⟩ | ⟨_, rfl, _, _, _⟩
    · exact hle
    · exact hinv.ht_le
  · -- prev_orig_mem
    intro i r
    obtain ⟨hm, hc⟩ := hinv.prev_orig_mem ⟨i.1, hlen ▸ i.2⟩ r
    rw [hget_g i, liftGadgetData_orig]
    exact ⟨(mem_liftGadgetData_verts hk _ _).mpr hm, by rw [liftGadgetData_cls_castSucc, hc]⟩
  · -- cur_orig_mem
    intro r hr
    rcases hcases with ⟨rfl, hjt, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩
    · by_cases hrj : r = j
      · subst hrj
        refine ⟨?_, by simp [st', addActiveVertex]⟩
        change (if true = true ∧ r = r then Fin.last st.n else Fin.castSucc (st.cur.orig r)) ∈
          insert (Fin.last st.n) (st.cur.verts.map Fin.castSuccEmb)
        simp
      · have hr_lt : r.1 < t := by have : r.1 ≠ j.1 := fun h ↦ hrj (Fin.ext h); omega
        obtain ⟨hm, hc⟩ := hinv.cur_orig_mem r hr_lt
        refine ⟨?_, by simp [st', addActiveVertex, hrj, hc]⟩
        simp only [st', addActiveVertex, hrj, and_false, ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hm)
    · obtain ⟨hm, hc⟩ := hinv.cur_orig_mem r hr
      refine ⟨?_, by simp [st', addActiveVertex, hc]⟩
      simp only [st', addActiveVertex, Bool.false_eq_true, false_and, ↓reduceIte]
      exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hm)
  · -- advice_eq
    intro i v hv
    rcases allGadgets_index_cases st' i with hlt | heq
    · rw [hlen] at hlt
      rw [addActiveVertex_allGadgets_get_lt i hlt] at hv ⊢
      obtain ⟨w, hw, rfl⟩ := exists_of_mem_liftGadgetData_verts hv
      have ha := hinv.advice_eq ⟨i.1, hall_len ▸ i.2⟩ w
      rw [st.allGadgets_get_lt _ hlt] at ha
      simpa [st', addActiveVertex] using ha hw
    · rw [hlen] at heq
      rw [addActiveVertex_allGadgets_get_last i heq] at hv ⊢
      induction v using Fin.lastCases with
      | last => simp [st', addActiveVertex]
      | cast w =>
        have hw := (mem_addActiveVertex_cur_castSucc w).mp hv
        have ha := hinv.advice_eq ⟨st.gadgets.length, by rw [st.allGadgets_length]; omega⟩ w
        rw [st.allGadgets_get_last _ rfl] at ha
        simpa [st', addActiveVertex] using ha hw
  · -- prev_opt_uniq
    intro i v hv hcls
    rw [hget_g i] at hv hcls ⊢
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_liftGadgetData_verts hv
    rw [liftGadgetData_cls_castSucc, liftGadgetData_optIdx] at hcls
    rw [liftGadgetData_orig, liftGadgetData_optIdx]
    exact congrArg Fin.castSucc (hinv.prev_opt_uniq ⟨i.1, hlen ▸ i.2⟩ w hw hcls)
  · -- cur_opt_uniq
    rcases hcases with ⟨rfl, hjt, rfl, _, rfl, hno_j⟩ | ⟨rfl, rfl, hopt_lt, hopt_ne, hopt_u⟩
    · refine ⟨by change st.cur.optIdx.1 < t + 1; have := hinv.cur_opt_uniq.1; omega,
        fun v hv hcls ↦ ?_⟩
      have hopt_ne_j : st.cur.optIdx ≠ j := by
        intro h; have := hinv.cur_opt_uniq.1; rw [h, hjt] at this; omega
      induction v using Fin.lastCases with
      | last => exact (hopt_ne_j (Eq.symm (by simpa [st', addActiveVertex] using hcls))).elim
      | cast w =>
        have hEq := hinv.cur_opt_uniq.2 w ((mem_addActiveVertex_cur_castSucc w).mp hv)
          (by simpa [st', addActiveVertex] using hcls)
        simp [st', addActiveVertex, hopt_ne_j, hEq]
    · refine ⟨hopt_lt, fun v hv hcls ↦ ?_⟩
      induction v using Fin.lastCases with
      | last => exact (hopt_ne (Eq.symm (by simpa [st', addActiveVertex] using hcls))).elim
      | cast w =>
        have hEq := hopt_u w ((mem_addActiveVertex_cur_castSucc w).mp hv)
          (by simpa [st', addActiveVertex] using hcls)
        simp [st', addActiveVertex, hEq]
  · -- cur_alive_orig_uniq
    intro r hr halive v hv hcls
    rcases hcases with ⟨rfl, hjt, rfl, _, _, hno_j⟩ | ⟨rfl, rfl, _, _, _⟩
    · by_cases hrj : r = j
      · subst hrj
        induction v using Fin.lastCases with
        | last => simp [st', addActiveVertex]
        | cast w =>
          exact (hno_j w ((mem_addActiveVertex_cur_castSucc w).mp hv)
            (by simpa [st', addActiveVertex] using hcls)).elim
      · have hr_lt : r.1 < t := by have : r.1 ≠ j.1 := fun h ↦ hrj (Fin.ext h); omega
        have horig : st'.cur.orig r = Fin.castSucc (st.cur.orig r) := by
          simp [st', addActiveVertex, hrj]
        have halive_prev : st.cur.orig r ∉ alg.run st.G st.u := fun hdel ↦
          halive (horig ▸ hmono _ hdel)
        induction v using Fin.lastCases with
        | last => exact (hrj (Eq.symm (by simpa [st', addActiveVertex] using hcls))).elim
        | cast w =>
          have hEq := hinv.cur_alive_orig_uniq r hr_lt halive_prev w
            ((mem_addActiveVertex_cur_castSucc w).mp hv)
            (by simpa [st', addActiveVertex] using hcls)
          simp [st', addActiveVertex, hrj, hEq]
    · have horig : st'.cur.orig r = Fin.castSucc (st.cur.orig r) := by simp [st', addActiveVertex]
      have halive_prev : st.cur.orig r ∉ alg.run st.G st.u := fun hdel ↦
        halive (horig ▸ hmono _ hdel)
      have hrj : r ≠ j := fun h ↦
        halive_prev (hno_alive_j _ (hinv.cur_orig_mem r hr).1 ((hinv.cur_orig_mem r hr).2.trans h))
      induction v using Fin.lastCases with
      | last => exact (hrj (Eq.symm (by simpa [st', addActiveVertex] using hcls))).elim
      | cast w =>
        have hEq := hinv.cur_alive_orig_uniq r hr halive_prev w
          ((mem_addActiveVertex_cur_castSucc w).mp hv) (by simpa [st', addActiveVertex] using hcls)
        simp [st', addActiveVertex, hEq]
  · -- at_most_one_alive
    intro i v₁ hv₁ v₂ hv₂ ha₁ ha₂ hcls
    rcases allGadgets_index_cases st' i with hlt | heq
    · rw [hlen] at hlt
      rw [addActiveVertex_allGadgets_get_lt i hlt] at hv₁ hv₂ hcls
      obtain ⟨w₁, hw₁, rfl⟩ := exists_of_mem_liftGadgetData_verts hv₁
      obtain ⟨w₂, hw₂, rfl⟩ := exists_of_mem_liftGadgetData_verts hv₂
      rw [liftGadgetData_cls_castSucc, liftGadgetData_cls_castSucc] at hcls
      have h1 := hinv.at_most_one_alive ⟨i.1, hall_len ▸ i.2⟩ w₁
      rw [st.allGadgets_get_lt _ hlt] at h1
      exact congrArg Fin.castSucc (h1 hw₁ w₂ hw₂ (fun h ↦ ha₁ (hmono w₁ h))
        (fun h ↦ ha₂ (hmono w₂ h)) hcls)
    · rw [hlen] at heq
      rw [addActiveVertex_allGadgets_get_last i heq] at hv₁ hv₂ hcls
      induction v₁ using Fin.lastCases with
      | last =>
        induction v₂ using Fin.lastCases with
        | last => rfl
        | cast w₂ =>
          exact (ha₂ (hmono w₂ (hno_alive_j w₂ ((mem_addActiveVertex_cur_castSucc w₂).mp hv₂)
            (Eq.symm (by simpa [st', addActiveVertex] using hcls))))).elim
      | cast w₁ =>
        have hw₁ := (mem_addActiveVertex_cur_castSucc w₁).mp hv₁
        induction v₂ using Fin.lastCases with
        | last =>
          exact (ha₁ (hmono w₁ (hno_alive_j w₁ hw₁
            (by simpa [st', addActiveVertex] using hcls)))).elim
        | cast w₂ =>
          have h1 := hinv.at_most_one_alive
            ⟨st.gadgets.length, by rw [st.allGadgets_length]; omega⟩ w₁
          rw [st.allGadgets_get_last _ rfl] at h1
          exact congrArg Fin.castSucc (h1 hw₁ w₂ ((mem_addActiveVertex_cur_castSucc w₂).mp hv₂)
            (fun h ↦ ha₁ (hmono w₁ h)) (fun h ↦ ha₂ (hmono w₂ h))
            (by simpa [st', addActiveVertex] using hcls))
  · -- prev_orig_deleted
    intro i r
    rw [hget_g i, liftGadgetData_orig]
    exact hmono _ (hinv.prev_orig_deleted ⟨i.1, hlen ▸ i.2⟩ r)
  · -- orig_disjoint
    intro i₁ i₂ h12 h1 r hv
    rw [hget_g ⟨i₁.1, h1⟩, liftGadgetData_orig] at hv
    exact hinv.orig_disjoint ⟨i₁.1, hall_len ▸ i₁.2⟩ ⟨i₂.1, hall_len ▸ i₂.2⟩ h12 (hlen ▸ h1) r
      ((addActiveVertex_mem_old i₂ _).mp hv)
  · -- share_alive_cur
    intro hmode v hu halive
    induction v using Fin.lastCases with
    | last => exact Finset.mem_insert_self _ _
    | cast w =>
      have hw_u : st.u w = true := by simpa [st', addActiveVertex] using hu
      have hw_alive : w ∉ alg.run st.G st.u := fun h ↦ halive (hmono w h)
      exact (mem_addActiveVertex_cur_castSucc w).mpr (hinv.share_alive_cur hmode w hw_u hw_alive)

/-- Start a new active gadget from a completed `ChainState` with class `0` initialized. -/
private noncomputable def initActiveClassZero {k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin k))
    (trueTwinMode : Bool) (mode : CombineMode) (alg : OnlinePredictionAlg H)
    (st : ChainState k) : ActiveState k := by
  classical
  let alive1 := adviceSet st.u \ alg.run st.G st.u
  exact
    if h : mode ≠ .disjoint ∧ alive1.Nonempty then
      let vstar := alive1.min' h.2
      { n := st.n
        G := st.G
        u := st.u
        gadgets := st.gadgets
        cur :=
          { verts := {vstar}
            cls := fun _ ↦ ⟨0, hk⟩
            orig := fun _ ↦ vstar
            optIdx := ⟨0, hk⟩ } }
    else
      { n := st.n + 1
        G := extendGraph H trueTwinMode mode st.G ∅ (fun _ ↦ ⟨0, hk⟩) ⟨0, hk⟩
        u := extendAdvice st.u ⟨0, hk⟩
        gadgets := st.gadgets.map (liftGadgetData hk)
        cur :=
          { verts := {Fin.last st.n}
            cls := fun _ ↦ ⟨0, hk⟩
            orig := fun _ ↦ Fin.last st.n
            optIdx := ⟨0, hk⟩ } }

private theorem initActiveClassZero_inv {k : ℕ} (hk : 0 < k) {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} {alg : OnlinePredictionAlg H}
    {st : ChainState k} (hinv : ChainInv H trueTwinMode mode alg st) :
    let res := initActiveClassZero hk H trueTwinMode mode alg st
    ActiveInv H trueTwinMode mode alg 1 res ∧
      (∀ v ∈ res.cur.verts, (res.cur.cls v).1 < 1) ∧
      res.gadgets.length = st.gadgets.length ∧
      res.cur.verts.card = 1 := by
  classical
  by_cases h : mode ≠ .disjoint ∧ (adviceSet st.u \ alg.run st.G st.u).Nonempty
  · -- Reuse branch
    obtain ⟨hmode, hne⟩ := h
    set vstar := (adviceSet st.u \ alg.run st.G st.u).min' hne
    have hv_mem : vstar ∈ adviceSet st.u \ alg.run st.G st.u := Finset.min'_mem _ hne
    have hv_u : st.u vstar = true := (mem_adviceSet st.u vstar).mp (Finset.mem_sdiff.mp hv_mem).1
    have hv_alive : vstar ∉ alg.run st.G st.u := (Finset.mem_sdiff.mp hv_mem).2
    obtain ⟨hlen, hv_last⟩ := hinv.share_alive_last hmode vstar hv_u hv_alive
    set st' : ActiveState k :=
      { n := st.n, G := st.G, u := st.u, gadgets := st.gadgets
        cur := { verts := {vstar}, cls := (fun _ ↦ ⟨0, hk⟩), orig := (fun _ ↦ vstar),
                 optIdx := ⟨0, hk⟩ } }
    suffices hst' : ActiveInv H trueTwinMode mode alg 1 st' ∧
        (∀ v ∈ st'.cur.verts, (st'.cur.cls v).1 < 1) ∧
        st'.gadgets.length = st.gadgets.length ∧ st'.cur.verts.card = 1 by
      have heq : initActiveClassZero hk H trueTwinMode mode alg st = st' := by
        unfold initActiveClassZero; dsimp only
        split_ifs with h'
        · rfl
        · exact (h' ⟨hmode, hne⟩).elim
      exact (show ∀ res : ActiveState k, res = st' →
          ActiveInv H trueTwinMode mode alg 1 res ∧
            (∀ v ∈ res.cur.verts, (res.cur.cls v).1 < 1) ∧
            res.gadgets.length = st.gadgets.length ∧ res.cur.verts.card = 1 from
        fun _ hres ↦ hres ▸ hst') _ heq
    have hlen_eq : st'.gadgets.length = st.gadgets.length := rfl
    have hv_not_earlier : ∀ i : Fin st.gadgets.length, i.1 + 1 < st.gadgets.length →
        vstar ∉ (st.gadgets.get i).verts := by
      intro i hi hvi
      by_cases hfar : i.1 + 1 < st.gadgets.length - 1
      · exact Finset.disjoint_left.mp
          (hinv.geom.disjoint_far i ⟨st.gadgets.length - 1, by omega⟩ hfar) hvi hv_last
      · obtain ⟨hk', heq, _, _⟩ := hinv.geom.share_adj i ⟨st.gadgets.length - 1, by omega⟩
          (by dsimp only; omega) vstar hvi hv_last
        exact hv_alive (heq ▸ hinv.orig_deleted ⟨st.gadgets.length - 1, by omega⟩ ⟨0, hk'⟩)
    have hv_last_cls := cls_eq_zero_of_chainInv hk hinv ⟨st.gadgets.length - 1, by omega⟩
      hv_last hv_u
    have hgeom : ChainGeom H trueTwinMode mode st'.G st'.allGadgets := by
      refine ⟨?_, ?_, ?_, fun hdisj ↦ (hmode hdisj).elim, ?_, ?_⟩
      · intro v
        obtain ⟨i, hi⟩ := hinv.geom.cover v
        refine ⟨⟨i.1, by rw [st'.allGadgets_length]; exact Nat.lt_succ_of_lt i.2⟩, ?_⟩
        rw [st'.allGadgets_get_lt _ i.2]; exact hi
      · intro i
        rcases allGadgets_index_cases st' i with hlt | heq
        · rw [st'.allGadgets_get_lt i hlt]; exact hinv.geom.blowup ⟨i.1, hlt⟩
        · rw [st'.allGadgets_get_last i heq]; exact isGadgetBlowup_singleton H trueTwinMode _ _ _
      · intro i₁ i₂ hfar
        have hi2 := st'.allGadgets_val_lt i₂
        have h1_lt : i₁.1 < st.gadgets.length := by omega
        rw [st'.allGadgets_get_lt i₁ h1_lt]
        rcases allGadgets_index_cases st' i₂ with h2 | h2
        · rw [st'.allGadgets_get_lt i₂ h2]
          exact hinv.geom.disjoint_far ⟨i₁.1, h1_lt⟩ ⟨i₂.1, h2⟩ hfar
        · rw [st'.allGadgets_get_last i₂ h2, Finset.disjoint_right]
          intro v hv; obtain rfl := Finset.mem_singleton.mp hv
          exact hv_not_earlier ⟨i₁.1, h1_lt⟩ (by dsimp only; omega)
      · intro i₁ i₂ hadj v hv₁ hv₂
        have hi2 := st'.allGadgets_val_lt i₂
        have h1_lt : i₁.1 < st.gadgets.length := by omega
        rw [st'.allGadgets_get_lt i₁ h1_lt] at hv₁ ⊢
        rcases allGadgets_index_cases st' i₂ with h2 | h2
        · rw [st'.allGadgets_get_lt i₂ h2] at hv₂ ⊢
          exact hinv.geom.share_adj ⟨i₁.1, h1_lt⟩ ⟨i₂.1, h2⟩ hadj v hv₁ hv₂
        · rw [st'.allGadgets_get_last i₂ h2] at hv₂ ⊢
          obtain rfl := Finset.mem_singleton.mp hv₂
          have hi1_eq : (⟨i₁.1, h1_lt⟩ : Fin st.gadgets.length) =
              ⟨st.gadgets.length - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi1_eq]; exact ⟨hk, rfl, hv_last_cls, rfl⟩
      · intro x y hne hno
        apply hinv.geom.cross_edge x y hne
        rintro ⟨i, hx, hy⟩
        refine hno ⟨⟨i.1, by rw [st'.allGadgets_length]; exact Nat.lt_succ_of_lt i.2⟩,
          by rw [st'.allGadgets_get_lt _ i.2]; exact hx,
          by rw [st'.allGadgets_get_lt _ i.2]; exact hy⟩
    refine ⟨⟨le_rfl, hk, hgeom, hinv.orig_mem, ?_, ?_, hinv.opt_uniq,
      ⟨Nat.zero_lt_one, fun v hv _ ↦ Finset.mem_singleton.mp hv⟩,
      fun _ _ _ v hv _ ↦ Finset.mem_singleton.mp hv,
      ?_, hinv.orig_deleted, ?_, ?_⟩, fun _ _ ↦ by simp [st'], rfl, Finset.card_singleton _⟩
    · intro j hj; have : j = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega); subst this; simp [st']
    · intro i v hv
      rcases allGadgets_index_cases st' i with hlt | heq
      · rw [st'.allGadgets_get_lt i hlt] at hv ⊢; exact hinv.advice_eq ⟨i.1, hlt⟩ v hv
      · rw [st'.allGadgets_get_last i heq] at hv ⊢
        obtain rfl := Finset.mem_singleton.mp hv; simpa [st'] using hv_u
    · intro i v₁ hv₁ v₂ hv₂ ha₁ ha₂ hcls
      rcases allGadgets_index_cases st' i with hlt | heq
      · rw [st'.allGadgets_get_lt i hlt] at hv₁ hv₂ hcls
        exact hinv.at_most_one_alive ⟨i.1, hlt⟩ v₁ hv₁ v₂ hv₂ ha₁ ha₂ hcls
      · rw [st'.allGadgets_get_last i heq] at hv₁ hv₂
        exact (Finset.mem_singleton.mp hv₁).trans (Finset.mem_singleton.mp hv₂).symm
    · intro i₁ i₂ h12 h1 r hv
      rcases allGadgets_index_cases st' i₂ with h2 | h2
      · rw [st'.allGadgets_get_lt i₂ h2] at hv
        exact hinv.orig_disjoint ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ h12 r hv
      · rw [st'.allGadgets_get_last i₂ h2] at hv
        exact hv_alive (Finset.mem_singleton.mp hv ▸ hinv.orig_deleted ⟨i₁.1, h1⟩ r)
    · intro _ v hu halive
      obtain ⟨_, hv_last'⟩ := hinv.share_alive_last hmode v hu halive
      have hv_cls := cls_eq_zero_of_chainInv hk hinv ⟨st.gadgets.length - 1, by omega⟩ hv_last' hu
      exact Finset.mem_singleton.mpr (hinv.at_most_one_alive ⟨st.gadgets.length - 1, by omega⟩
        v hv_last' vstar hv_last halive hv_alive (hv_cls.trans hv_last_cls.symm))
  · -- Fresh class-0 branch
    set st' : ActiveState k :=
      { n := st.n + 1
        G := extendGraph H trueTwinMode mode st.G ∅ (fun _ ↦ ⟨0, hk⟩) ⟨0, hk⟩
        u := extendAdvice st.u ⟨0, hk⟩
        gadgets := st.gadgets.map (liftGadgetData hk)
        cur :=
          { verts := {Fin.last st.n}, cls := (fun _ ↦ ⟨0, hk⟩),
            orig := (fun _ ↦ Fin.last st.n), optIdx := ⟨0, hk⟩ } }
    suffices hst' : ActiveInv H trueTwinMode mode alg 1 st' ∧
        (∀ v ∈ st'.cur.verts, (st'.cur.cls v).1 < 1) ∧
        st'.gadgets.length = st.gadgets.length ∧ st'.cur.verts.card = 1 by
      have heq : initActiveClassZero hk H trueTwinMode mode alg st = st' := by
        unfold initActiveClassZero; dsimp only
        split_ifs
        rfl
      exact (show ∀ res : ActiveState k, res = st' →
          ActiveInv H trueTwinMode mode alg 1 res ∧
            (∀ v ∈ res.cur.verts, (res.cur.cls v).1 < 1) ∧
            res.gadgets.length = st.gadgets.length ∧ res.cur.verts.card = 1 from
        fun _ hres ↦ hres ▸ hst') _ heq
    have hlen : st'.gadgets.length = st.gadgets.length := List.length_map _
    have hget_g : ∀ i : Fin st'.gadgets.length,
        st'.gadgets.get i = liftGadgetData hk (st.gadgets.get ⟨i.1, hlen ▸ i.2⟩) :=
      fun i ↦ list_map_get (liftGadgetData hk) st.gadgets i (hlen ▸ i.2)
    have hget_prev : ∀ (i : Fin st'.allGadgets.length) (hi : i.1 < st.gadgets.length),
        st'.allGadgets.get i = liftGadgetData hk (st.gadgets.get ⟨i.1, hi⟩) := fun i hi ↦ by
      rw [st'.allGadgets_get_lt i (hlen ▸ hi)]; exact hget_g ⟨i.1, hlen ▸ hi⟩
    have hget_last : ∀ (i : Fin st'.allGadgets.length) (hi : i.1 = st.gadgets.length),
        st'.allGadgets.get i = st'.cur :=
      fun i hi ↦ st'.allGadgets_get_last i (hi.trans hlen.symm)
    have hmono : ∀ v : Fin st.n, v ∈ alg.run st.G st.u → Fin.castSucc v ∈ alg.run st'.G st'.u :=
      fun v hv ↦ alg_mono_extend alg hv
    have hgeom : ChainGeom H trueTwinMode mode st'.G st'.allGadgets := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v
        induction v using Fin.lastCases with
        | last =>
          refine ⟨⟨st.gadgets.length, by rw [st'.allGadgets_length, hlen]; omega⟩, ?_⟩
          rw [hget_last _ rfl]; exact Finset.mem_singleton_self _
        | cast w =>
          obtain ⟨i, hi⟩ := hinv.geom.cover w
          refine ⟨⟨i.1, by rw [st'.allGadgets_length, hlen]; exact Nat.lt_succ_of_lt i.2⟩, ?_⟩
          rw [hget_prev _ i.2]; exact (mem_liftGadgetData_verts hk _ w).mpr hi
      · intro i
        rcases allGadgets_index_cases st' i with hlt | heq
        · rw [hlen] at hlt
          rw [hget_prev i hlt, isGadgetBlowup_iff]
          have hbi := (isGadgetBlowup_iff ..).mp (hinv.geom.blowup ⟨i.1, hlt⟩)
          intro a ha b hb
          obtain ⟨u, hu, rfl⟩ := exists_of_mem_liftGadgetData_verts ha
          obtain ⟨w, hw, rfl⟩ := exists_of_mem_liftGadgetData_verts hb
          simp only [liftGadgetData_cls_castSucc, st', extendGraph_adj_castSucc]
          rw [hbi u hu w hw]; simp [Fin.castSucc_inj]
        · rw [hlen] at heq
          rw [hget_last i heq]; exact isGadgetBlowup_singleton H trueTwinMode _ _ _
      · intro i₁ i₂ hfar
        have hi2 := st'.allGadgets_val_lt i₂
        have h1_lt : i₁.1 < st.gadgets.length := by omega
        rw [hget_prev i₁ h1_lt]
        rcases allGadgets_index_cases st' i₂ with h2 | h2
        · rw [hlen] at h2; rw [hget_prev i₂ h2, Finset.disjoint_left]
          intro v hv₁ hv₂; obtain ⟨w, hw₁, rfl⟩ := exists_of_mem_liftGadgetData_verts hv₁
          exact Finset.disjoint_left.mp (hinv.geom.disjoint_far ⟨i₁.1, h1_lt⟩ ⟨i₂.1, h2⟩ hfar)
            hw₁ ((mem_liftGadgetData_verts hk _ w).mp hv₂)
        · rw [hlen] at h2; rw [hget_last i₂ h2, Finset.disjoint_right]
          intro v hv; obtain rfl := Finset.mem_singleton.mp hv
          exact notMem_liftGadgetData_last hk _
      · intro hdisj i₁ i₂ hne
        rcases allGadgets_index_cases st' i₁ with h1 | h1 <;>
          rcases allGadgets_index_cases st' i₂ with h2 | h2
        · rw [hlen] at h1 h2; rw [hget_prev i₁ h1, hget_prev i₂ h2, Finset.disjoint_left]
          intro v hv₁ hv₂; obtain ⟨w, hw₁, rfl⟩ := exists_of_mem_liftGadgetData_verts hv₁
          exact Finset.disjoint_left.mp (hinv.geom.disjoint_mode hdisj ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩
            (fun he ↦ hne (Fin.ext (Fin.mk.inj he)))) hw₁ ((mem_liftGadgetData_verts hk _ w).mp hv₂)
        · rw [hlen] at h1 h2; rw [hget_prev i₁ h1, hget_last i₂ h2, Finset.disjoint_right]
          intro v hv; obtain rfl := Finset.mem_singleton.mp hv
          exact notMem_liftGadgetData_last hk _
        · rw [hlen] at h1 h2; rw [hget_last i₁ h1, hget_prev i₂ h2, Finset.disjoint_left]
          intro v hv; obtain rfl := Finset.mem_singleton.mp hv
          exact notMem_liftGadgetData_last hk _
        · exact (hne (Fin.ext (h1.trans h2.symm))).elim
      · intro i₁ i₂ hadj v hv₁ hv₂
        have hi2 := st'.allGadgets_val_lt i₂
        have h1_lt : i₁.1 < st.gadgets.length := by omega
        rw [hget_prev i₁ h1_lt] at hv₁ ⊢
        obtain ⟨w, hw₁, rfl⟩ := exists_of_mem_liftGadgetData_verts hv₁
        rcases allGadgets_index_cases st' i₂ with h2 | h2
        · rw [hlen] at h2; rw [hget_prev i₂ h2] at hv₂ ⊢
          obtain ⟨hk', heq, hc1, hc2⟩ := hinv.geom.share_adj ⟨i₁.1, h1_lt⟩ ⟨i₂.1, h2⟩ hadj w hw₁
            ((mem_liftGadgetData_verts hk _ w).mp hv₂)
          exact ⟨hk', by rw [liftGadgetData_orig, heq], by rw [liftGadgetData_cls_castSucc, hc1],
            by rw [liftGadgetData_cls_castSucc, hc2]⟩
        · rw [hlen] at h2; rw [hget_last i₂ h2] at hv₂
          exact (Fin.castSucc_ne_last w (Finset.mem_singleton.mp hv₂)).elim
      · intro x y hne hno
        induction x using Fin.lastCases with
        | last =>
          induction y using Fin.lastCases with
          | last => exact (hne rfl).elim
          | cast w =>
            simp only [st', extendGraph_adj_last_castSucc, Finset.notMem_empty, ↓reduceIte]
            split_ifs with hm <;> simp [hm]
        | cast u =>
          induction y using Fin.lastCases with
          | last =>
            simp only [st', extendGraph_adj_castSucc_last, Finset.notMem_empty, ↓reduceIte]
            split_ifs with hm <;> simp [hm]
          | cast w =>
            have hce := hinv.geom.cross_edge u w (fun he ↦ hne (congrArg Fin.castSucc he)) (by
              rintro ⟨i, hu, hw⟩
              refine hno ⟨⟨i.1, by rw [st'.allGadgets_length, hlen]; exact Nat.lt_succ_of_lt i.2⟩,
                by rw [hget_prev _ i.2]; exact (mem_liftGadgetData_verts hk _ u).mpr hu,
                by rw [hget_prev _ i.2]; exact (mem_liftGadgetData_verts hk _ w).mpr hw⟩)
            simpa only [st', extendGraph_adj_castSucc] using hce
    refine ⟨⟨le_rfl, hk, hgeom, ?_, ?_, ?_, ?_,
      ⟨Nat.zero_lt_one, fun v hv _ ↦ Finset.mem_singleton.mp hv⟩,
      fun _ _ _ v hv _ ↦ Finset.mem_singleton.mp hv, ?_, ?_, ?_, ?_⟩,
      fun _ _ ↦ by simp [st'], hlen, Finset.card_singleton _⟩
    · intro i r
      obtain ⟨hm, hc⟩ := hinv.orig_mem ⟨i.1, hlen ▸ i.2⟩ r
      rw [hget_g i, liftGadgetData_orig]
      exact ⟨(mem_liftGadgetData_verts hk _ _).mpr hm, by rw [liftGadgetData_cls_castSucc, hc]⟩
    · intro j hj; have : j = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega); subst this; simp [st']
    · intro i v hv
      rcases allGadgets_index_cases st' i with hlt | heq
      · rw [hlen] at hlt; rw [hget_prev i hlt] at hv ⊢
        obtain ⟨w, hw, rfl⟩ := exists_of_mem_liftGadgetData_verts hv
        simpa [st'] using hinv.advice_eq ⟨i.1, hlt⟩ w hw
      · rw [hlen] at heq; rw [hget_last i heq] at hv ⊢
        obtain rfl := Finset.mem_singleton.mp hv; simp [st']
    · intro i v hv hcls
      rw [hget_g i] at hv hcls ⊢
      obtain ⟨w, hw, rfl⟩ := exists_of_mem_liftGadgetData_verts hv
      rw [liftGadgetData_cls_castSucc, liftGadgetData_optIdx] at hcls
      rw [liftGadgetData_orig, liftGadgetData_optIdx]
      exact congrArg Fin.castSucc (hinv.opt_uniq ⟨i.1, hlen ▸ i.2⟩ w hw hcls)
    · intro i v₁ hv₁ v₂ hv₂ ha₁ ha₂ hcls
      rcases allGadgets_index_cases st' i with hlt | heq
      · rw [hlen] at hlt; rw [hget_prev i hlt] at hv₁ hv₂ hcls
        obtain ⟨w₁, hw₁, rfl⟩ := exists_of_mem_liftGadgetData_verts hv₁
        obtain ⟨w₂, hw₂, rfl⟩ := exists_of_mem_liftGadgetData_verts hv₂
        rw [liftGadgetData_cls_castSucc, liftGadgetData_cls_castSucc] at hcls
        exact congrArg Fin.castSucc (hinv.at_most_one_alive ⟨i.1, hlt⟩ w₁ hw₁ w₂ hw₂
          (fun h ↦ ha₁ (hmono w₁ h)) (fun h ↦ ha₂ (hmono w₂ h)) hcls)
      · rw [hlen] at heq; rw [hget_last i heq] at hv₁ hv₂
        exact (Finset.mem_singleton.mp hv₁).trans (Finset.mem_singleton.mp hv₂).symm
    · intro i r
      rw [hget_g i, liftGadgetData_orig]; exact hmono _ (hinv.orig_deleted ⟨i.1, hlen ▸ i.2⟩ r)
    · intro i₁ i₂ h12 h1 r hv
      rw [hget_g ⟨i₁.1, h1⟩, liftGadgetData_orig] at hv
      rcases allGadgets_index_cases st' i₂ with h2 | h2
      · rw [hlen] at h2; rw [hget_prev i₂ h2] at hv
        exact hinv.orig_disjoint ⟨i₁.1, hlen ▸ h1⟩ ⟨i₂.1, h2⟩ h12 r
          ((mem_liftGadgetData_verts hk _ _).mp hv)
      · rw [hlen] at h2; rw [hget_last i₂ h2] at hv
        exact Fin.castSucc_ne_last _ (Finset.mem_singleton.mp hv)
    · intro hmode v hu halive
      induction v using Fin.lastCases with
      | last => exact Finset.mem_singleton_self _
      | cast w =>
        have hw_u : st.u w = true := by simpa [st'] using hu
        have hw_alive : w ∉ alg.run st.G st.u := fun hd ↦ halive (hmono w hd)
        exact (h ⟨hmode,
          ⟨w, Finset.mem_sdiff.mpr ⟨(mem_adviceSet st.u w).mpr hw_u, hw_alive⟩⟩⟩).elim

/-- Present the remaining initial classes `1, ..., t - 1` of the active gadget. -/
private def initRemainingClasses {k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin k))
    (trueTwinMode : Bool) (mode : CombineMode) :
    (t : ℕ) → t ≤ k → ActiveState k → ActiveState k
  | 0, _, st => st
  | 1, _, st => st
  | t + 2, hle, st =>
      let stPrev := initRemainingClasses hk H trueTwinMode mode (t + 1) (by omega) st
      addActiveVertex hk H trueTwinMode mode stPrev ⟨t + 1, hle⟩ true stPrev.cur.optIdx

private theorem initRemainingClasses_inv {k : ℕ} (hk : 0 < k) {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} {alg : OnlinePredictionAlg H}
    (t : ℕ) (ht1 : 1 ≤ t) (hle : t ≤ k) {st : ActiveState k}
    (hinv : ActiveInv H trueTwinMode mode alg 1 st)
    (hcls0 : ∀ v ∈ st.cur.verts, (st.cur.cls v).1 < 1)
    (hcard1 : st.cur.verts.card = 1) :
    let res := initRemainingClasses hk H trueTwinMode mode t hle st
    ActiveInv H trueTwinMode mode alg t res ∧
      (∀ v ∈ res.cur.verts, (res.cur.cls v).1 < t) ∧
      res.gadgets.length = st.gadgets.length ∧
      res.cur.verts.card = t := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => exact ⟨hinv, hcls0, rfl, hcard1⟩
    | succ t =>
      obtain ⟨hinv_p, hcls_p, hlen_p, hcard_p⟩ := ih (by omega) (by omega)
      set stP := initRemainingClasses hk H trueTwinMode mode (t + 1) (by omega) st
      have hno_j : ∀ v ∈ stP.cur.verts, stP.cur.cls v ≠ ⟨t + 1, hle⟩ := by
        intro v hv heq
        have hlt := hcls_p v hv
        have hval : (stP.cur.cls v).1 = t + 1 := congrArg Fin.val heq
        omega
      have hno_alive : ∀ v ∈ stP.cur.verts, stP.cur.cls v = ⟨t + 1, hle⟩ →
          v ∈ alg.run stP.G stP.u := fun v hv hc ↦ (hno_j v hv hc).elim
      have hinv' := addActiveVertex_inv hk hinv_p ⟨t + 1, hle⟩ true stP.cur.optIdx hno_alive
        (Or.inl ⟨rfl, rfl, rfl, hle, rfl, hno_j⟩)
      refine ⟨hinv', ?_, ?_, ?_⟩
      · intro v hv
        induction v using Fin.lastCases with
        | last => simp [initRemainingClasses, addActiveVertex]
        | cast w =>
          have hw := (mem_addActiveVertex_cur_castSucc w).mp hv
          have hlt := hcls_p w hw
          have hc : (addActiveVertex hk H trueTwinMode mode stP ⟨t + 1, hle⟩ true
              stP.cur.optIdx).cur.cls (Fin.castSucc w) = stP.cur.cls w := by
            simp [addActiveVertex]
          change ((addActiveVertex hk H trueTwinMode mode stP ⟨t + 1, hle⟩ true
            stP.cur.optIdx).cur.cls (Fin.castSucc w)).1 < t + 1 + 1
          rw [hc]
          omega
      · exact addActiveVertex_gadgets_length.trans hlen_p
      · change (insert (Fin.last stP.n) (stP.cur.verts.map Fin.castSuccEmb)).card = t + 1 + 1
        have hnot : Fin.last stP.n ∉ stP.cur.verts.map Fin.castSuccEmb := by
          simp [Fin.castSucc_ne_last]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard_p]

/-- Promote a completed `ActiveState` (all `k` original vertices deleted) to a `ChainState`. -/
private def finishActiveGadget {k : ℕ} (st : ActiveState k) : ChainState k where
  n := st.n
  G := st.G
  u := st.u
  gadgets := st.allGadgets

private theorem finishActiveGadget_inv {k : ℕ} {H : SimpleGraph (Fin k)} {trueTwinMode : Bool}
    {mode : CombineMode} {alg : OnlinePredictionAlg H} {st : ActiveState k}
    (hinv : ActiveInv H trueTwinMode mode alg k st)
    (hall_del : ∀ j : Fin k, st.cur.orig j ∈ alg.run st.G st.u) :
    ChainInv H trueTwinMode mode alg (finishActiveGadget st) ∧
      (finishActiveGadget st).gadgets.length = st.gadgets.length + 1 := by
  refine ⟨⟨hinv.geom, ?_, hinv.advice_eq, ?_, hinv.at_most_one_alive, ?_, ?_, ?_⟩,
    st.allGadgets_length⟩
  · intro i j
    dsimp only [finishActiveGadget]
    rcases allGadgets_index_cases st i with hlt | heq
    · rw [st.allGadgets_get_lt i hlt]
      exact hinv.prev_orig_mem ⟨i.1, hlt⟩ j
    · rw [st.allGadgets_get_last i heq]
      exact hinv.cur_orig_mem j j.2
  · intro i v hv hcls
    dsimp only [finishActiveGadget] at hv hcls ⊢
    rcases allGadgets_index_cases st i with hlt | heq
    · rw [st.allGadgets_get_lt i hlt] at hv hcls ⊢
      exact hinv.prev_opt_uniq ⟨i.1, hlt⟩ v hv hcls
    · rw [st.allGadgets_get_last i heq] at hv hcls ⊢
      exact hinv.cur_opt_uniq.2 v hv hcls
  · intro i j
    dsimp only [finishActiveGadget]
    rcases allGadgets_index_cases st i with hlt | heq
    · rw [st.allGadgets_get_lt i hlt]
      exact hinv.prev_orig_deleted ⟨i.1, hlt⟩ j
    · rw [st.allGadgets_get_last i heq]
      exact hall_del j
  · intro i₁ i₂ h12 j
    dsimp only [finishActiveGadget]
    have hi2 := st.allGadgets_val_lt i₂
    have h1 : i₁.1 < st.gadgets.length := by omega
    have h := hinv.orig_disjoint i₁ i₂ h12 h1 j
    rw [st.allGadgets_get_lt i₁ h1]
    exact h
  · intro hmode v hu halive
    dsimp only [finishActiveGadget]
    refine ⟨by rw [st.allGadgets_length]; omega, ?_⟩
    have heq : st.allGadgets.length - 1 = st.gadgets.length := by rw [st.allGadgets_length]; omega
    rw [st.allGadgets_get_last _ heq]
    exact hinv.share_alive_cur hmode v hu halive

/-- Run up to `fuel` reinsertion steps on an active gadget `st`. -/
private noncomputable def reinsertLoop {k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin k))
    (trueTwinMode : Bool) (mode : CombineMode) (alg : OnlinePredictionAlg H) :
    ℕ → ActiveState k → ChainState k ⊕ ActiveState k
  | fuel, st => by
      classical
      let aliveOrig := Finset.univ.filter fun j : Fin k ↦ st.cur.orig j ∉ alg.run st.G st.u
      exact
        if halive : aliveOrig.Nonempty then
          match fuel with
          | 0 => Sum.inr st
          | fuel' + 1 =>
              let i := aliveOrig.min' halive
              let j := if hex : ∃ j : Fin k, ∀ v ∈ st.cur.verts, st.cur.cls v = j →
                  v ∈ alg.run st.G st.u
                then Classical.choose hex
                else ⟨0, hk⟩
              reinsertLoop hk H trueTwinMode mode alg fuel'
                (addActiveVertex hk H trueTwinMode mode st j false i)
        else
          Sum.inl (finishActiveGadget st)

private theorem reinsertLoop_spec {k : ℕ} (hk : 0 < k) {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} {alg : OnlinePredictionAlg H} :
    ∀ (fuel : ℕ) (st : ActiveState k),
      ActiveInv H trueTwinMode mode alg k st →
      match reinsertLoop hk H trueTwinMode mode alg fuel st with
      | Sum.inl cs =>
          ChainInv H trueTwinMode mode alg cs ∧ cs.gadgets.length = st.gadgets.length + 1
      | Sum.inr as =>
          ActiveInv H trueTwinMode mode alg k as ∧
            as.gadgets.length = st.gadgets.length ∧
            st.cur.verts.card + fuel ≤ as.cur.verts.card
  | fuel, st, hinv => by
      classical
      unfold reinsertLoop
      dsimp only
      by_cases halive :
          (Finset.univ.filter fun j : Fin k ↦ st.cur.orig j ∉ alg.run st.G st.u).Nonempty
      · simp only [halive, ↓reduceDIte]
        cases fuel with
        | zero => exact ⟨hinv, rfl, by omega⟩
        | succ fuel' =>
          have hb := hinv.geom.blowup ⟨st.gadgets.length, by rw [st.allGadgets_length]; omega⟩
          rw [st.allGadgets_get_last _ rfl] at hb
          have hex : ∃ j : Fin k, ∀ v ∈ st.cur.verts, st.cur.cls v = j →
              v ∈ alg.run st.G st.u :=
            hb.exists_empty_class (alg.isHittingSet st.G st.u)
          simp only [hex, ↓reduceDIte]
          set i := (Finset.univ.filter fun j : Fin k ↦ st.cur.orig j ∉ alg.run st.G st.u).min'
            halive
          have hi_alive : st.cur.orig i ∉ alg.run st.G st.u :=
            (Finset.mem_filter.mp (Finset.min'_mem _ halive)).2
          have hj_empty : ∀ v ∈ st.cur.verts, st.cur.cls v = Classical.choose hex →
              v ∈ alg.run st.G st.u :=
            Classical.choose_spec hex
          have hij : i ≠ Classical.choose hex := by
            intro heq
            have hmem := hinv.cur_orig_mem i i.2
            exact hi_alive (hj_empty (st.cur.orig i) hmem.1 (hmem.2.trans heq))
          have hstep_inv := addActiveVertex_inv hk hinv (Classical.choose hex) false i hj_empty
            (Or.inr ⟨rfl, rfl, i.2, hij, hinv.cur_alive_orig_uniq i i.2 hi_alive⟩)
          have hcard_step :
              (addActiveVertex hk H trueTwinMode mode st
                (Classical.choose hex) false i).cur.verts.card = st.cur.verts.card + 1 := by
            simp only [addActiveVertex]
            have hnot : Fin.last st.n ∉ st.cur.verts.map Fin.castSuccEmb := by
              simp [Fin.castSucc_ne_last]
            rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
          have hrec := reinsertLoop_spec hk fuel'
            (addActiveVertex hk H trueTwinMode mode st (Classical.choose hex) false i) hstep_inv
          cases hres : reinsertLoop hk H trueTwinMode mode alg fuel'
              (addActiveVertex hk H trueTwinMode mode st (Classical.choose hex) false i) with
          | inl cs =>
            rw [hres] at hrec
            simpa [addActiveVertex] using hrec
          | inr as =>
            rw [hres] at hrec
            obtain ⟨ha_inv, ha_len, ha_card⟩ := hrec
            refine ⟨ha_inv, ?_, ?_⟩
            · simpa [addActiveVertex] using ha_len
            · omega
      · simp only [halive, ↓reduceDIte]
        have hall_del : ∀ j : Fin k, st.cur.orig j ∈ alg.run st.G st.u := by
          intro j
          by_contra hnot
          exact halive ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩⟩
        exact finishActiveGadget_inv hinv hall_del

/-- Build a chain of `m` gadgets with per-gadget reinsertion fuel `fuel`. -/
private noncomputable def buildChain {k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin k))
    (trueTwinMode : Bool) (mode : CombineMode) (alg : OnlinePredictionAlg H)
    (fuel : ℕ) : ℕ → ChainState k ⊕ ActiveState k
  | 0 => Sum.inl (emptyChainState k)
  | m + 1 =>
      match buildChain hk H trueTwinMode mode alg fuel m with
      | Sum.inr as => Sum.inr as
      | Sum.inl cs =>
          let st0 := initActiveClassZero hk H trueTwinMode mode alg cs
          let stK := initRemainingClasses hk H trueTwinMode mode k le_rfl st0
          reinsertLoop hk H trueTwinMode mode alg fuel stK

private theorem buildChain_spec {k : ℕ} (hk : 0 < k) {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} {alg : OnlinePredictionAlg H}
    (fuel m : ℕ) :
    match buildChain hk H trueTwinMode mode alg fuel m with
    | Sum.inl cs => ChainInv H trueTwinMode mode alg cs ∧ cs.gadgets.length = m
    | Sum.inr as =>
        ActiveInv H trueTwinMode mode alg k as ∧
          as.gadgets.length < m ∧
          k + fuel ≤ as.cur.verts.card := by
  induction m with
  | zero => exact ⟨emptyChainInv H trueTwinMode mode alg, rfl⟩
  | succ m ih =>
    simp only [buildChain]
    cases hprev : buildChain hk H trueTwinMode mode alg fuel m with
    | inr as =>
      rw [hprev] at ih
      obtain ⟨ha_inv, ha_lt, ha_card⟩ := ih
      exact ⟨ha_inv, by omega, ha_card⟩
    | inl cs =>
      dsimp only
      rw [hprev] at ih
      obtain ⟨hcs_inv, hcs_len⟩ := ih
      obtain ⟨hst0_inv, hcls0, hst0_len, hst0_card⟩ := initActiveClassZero_inv hk hcs_inv
      obtain ⟨hstK_inv, _, hstK_len, hstK_card⟩ :=
        initRemainingClasses_inv hk k hk le_rfl hst0_inv hcls0 hst0_card
      have hre := reinsertLoop_spec hk fuel
        (initRemainingClasses hk H trueTwinMode mode k le_rfl
          (initActiveClassZero hk H trueTwinMode mode alg cs)) hstK_inv
      cases hres : reinsertLoop hk H trueTwinMode mode alg fuel
          (initRemainingClasses hk H trueTwinMode mode k le_rfl
            (initActiveClassZero hk H trueTwinMode mode alg cs)) with
      | inl cs' =>
        rw [hres] at hre
        obtain ⟨hinv', hlen'⟩ := hre
        exact ⟨hinv', by omega⟩
      | inr as =>
        rw [hres] at hre
        obtain ⟨ha_inv, ha_len, ha_card⟩ := hre
        exact ⟨ha_inv, by omega, by omega⟩

end AdaptiveBuilder

/-! ### Quantitative consequences and master adaptive-chain theorem -/

section ChainConsequences

private theorem active_cost_ge {k : ℕ} {H : SimpleGraph (Fin k)} {trueTwinMode : Bool}
    {mode : CombineMode} {alg : OnlinePredictionAlg H} {as : ActiveState k}
    (hinv : ActiveInv H trueTwinMode mode alg k as) :
    as.cur.verts.card ≤ alg.cost as.G as.u + (k - 1) := by
  classical
  have hb := hinv.geom.blowup ⟨as.gadgets.length, by rw [as.allGadgets_length]; omega⟩
  rw [as.allGadgets_get_last _ rfl] at hb
  obtain ⟨j₀, hj₀⟩ := hb.exists_empty_class (alg.isHittingSet as.G as.u)
  let alive := as.cur.verts \ alg.run as.G as.u
  have hinj : Set.InjOn as.cur.cls (alive : Set (Fin as.n)) := by
    intro v₁ hv₁ v₂ hv₂ hcls
    have hv1' := Finset.mem_sdiff.mp hv₁
    have hv2' := Finset.mem_sdiff.mp hv₂
    have h1 := hinv.at_most_one_alive ⟨as.gadgets.length, by rw [as.allGadgets_length]; omega⟩
    rw [as.allGadgets_get_last _ rfl] at h1
    exact h1 v₁ hv1'.1 v₂ hv2'.1 hv1'.2 hv2'.2 hcls
  have himg_sub : alive.image as.cur.cls ⊆ Finset.univ.erase j₀ := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    have hv' := Finset.mem_sdiff.mp hv
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hv'.2 (hj₀ v hv'.1 heq), Finset.mem_univ _⟩
  have halive_le : alive.card ≤ k - 1 := by
    calc alive.card = (alive.image as.cur.cls).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.erase j₀).card := Finset.card_le_card himg_sub
      _ = k - 1 := by simp [Finset.card_erase_of_mem]
  have hsplit := Finset.card_sdiff_add_card_inter as.cur.verts (alg.run as.G as.u)
  have hinter_le : (as.cur.verts ∩ alg.run as.G as.u).card ≤ alg.cost as.G as.u := by
    rw [OnlinePredictionAlg.cost_eq]
    exact Finset.card_le_card Finset.inter_subset_right
  dsimp only [alive] at halive_le
  omega

private theorem active_optCost_le {k : ℕ} {H : SimpleGraph (Fin k)} {trueTwinMode : Bool}
    {mode : CombineMode} {alg : OnlinePredictionAlg H} {as : ActiveState k}
    (htf : TwinFreeFor H trueTwinMode) (hnoCross : HasNoCrossGadgetCopy H trueTwinMode mode)
    (hinv : ActiveInv H trueTwinMode mode alg k as) :
    optCost H as.G ≤ as.gadgets.length + 1 := by
  classical
  let O : Finset (Fin as.n) :=
    Finset.univ.image fun i : Fin as.allGadgets.length ↦
      (as.allGadgets.get i).orig (as.allGadgets.get i).optIdx
  have hhit : IsHittingSet H as.G O := by
    rw [isHittingSet_iff_forall_embedding]
    intro f
    obtain ⟨i, hi⟩ := hnoCross.exists_gadget hinv.geom f
    have huniq : ∀ v ∈ (as.allGadgets.get i).verts,
        (as.allGadgets.get i).cls v = (as.allGadgets.get i).optIdx →
        v = (as.allGadgets.get i).orig (as.allGadgets.get i).optIdx := by
      rcases allGadgets_index_cases as i with hlt | heq
      · rw [as.allGadgets_get_lt i hlt]
        exact hinv.prev_opt_uniq ⟨i.1, hlt⟩
      · rw [as.allGadgets_get_last i heq]
        exact hinv.cur_opt_uniq.2
    obtain ⟨x, hx⟩ := (hinv.geom.blowup i).hits_unique_class htf huniq f hi
    exact ⟨x, hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  calc optCost H as.G ≤ O.card := optCost_le_of_isHittingSet hhit
    _ ≤ (Finset.univ : Finset (Fin as.allGadgets.length)).card := Finset.card_image_le
    _ = as.gadgets.length + 1 := by simp [as.allGadgets_length]

/-- Shared helper: obtaining a completed `m`-gadget `ChainState` for any `w`-robust algorithm. -/
private theorem exists_completed_chainState_of_isRobust {k : ℕ} (hk : 1 < k)
    {H : SimpleGraph (Fin k)} {trueTwinMode : Bool} {mode : CombineMode}
    (htf : TwinFreeFor H trueTwinMode) (hnoCross : HasNoCrossGadgetCopy H trueTwinMode mode)
    {alg : OnlinePredictionAlg H} {w : ℝ} (hrob : IsRobust H alg w) (m : ℕ) :
    ∃ cs : ChainState k, ChainInv H trueTwinMode mode alg cs ∧ cs.gadgets.length = m := by
  classical
  have hk0 : 0 < k := by omega
  obtain ⟨α, _, hbound⟩ := (isRobust_iff H alg w).mp hrob
  obtain ⟨fuel, hfuel⟩ := exists_nat_gt (max w 0 * (m : ℝ) + α)
  have hspec := buildChain_spec hk0 (H := H) (trueTwinMode := trueTwinMode) (mode := mode)
    (alg := alg) fuel m
  cases hres : buildChain hk0 H trueTwinMode mode alg fuel m with
  | inl cs =>
    rw [hres] at hspec
    exact ⟨cs, hspec⟩
  | inr as =>
    rw [hres] at hspec
    obtain ⟨ha_inv, ha_lt, ha_card⟩ := hspec
    have hopt := active_optCost_le htf hnoCross ha_inv
    have hcost := active_cost_ge ha_inv
    have hcost_ge : fuel + 1 ≤ alg.cost as.G as.u := by omega
    have hopt_le_m : optCost H as.G ≤ m := by omega
    have hb := hbound as.G as.u
    have hopt_real : (optCost H as.G : ℝ) ≤ (m : ℝ) := by exact_mod_cast hopt_le_m
    have hcost_real : (fuel : ℝ) + 1 ≤ (alg.cost as.G as.u : ℝ) := by exact_mod_cast hcost_ge
    have hopt_nn : (0 : ℝ) ≤ (optCost H as.G : ℝ) := Nat.cast_nonneg _
    have hw_le : w * (optCost H as.G : ℝ) ≤ max w 0 * (m : ℝ) := by
      calc w * (optCost H as.G : ℝ) ≤ max w 0 * (optCost H as.G : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left w 0) hopt_nn
        _ ≤ max w 0 * (m : ℝ) := mul_le_mul_of_nonneg_left hopt_real (le_max_right w 0)
    linarith

private theorem orig_inj_of_chainInv {k : ℕ} {H : SimpleGraph (Fin k)} {trueTwinMode : Bool}
    {mode : CombineMode} {alg : OnlinePredictionAlg H} {cs : ChainState k}
    (hinv : ChainInv H trueTwinMode mode alg cs) :
    Function.Injective fun p : Fin cs.gadgets.length × Fin k ↦ (cs.gadgets.get p.1).orig p.2 := by
  intro p₁ p₂ heq
  dsimp only at heq
  by_cases h1 : p₁.1 = p₂.1
  · have hcls := congrArg (cs.gadgets.get p₁.1).cls heq
    rw [(hinv.orig_mem p₁.1 p₁.2).2, h1, (hinv.orig_mem p₂.1 p₂.2).2] at hcls
    exact Prod.ext h1 hcls
  · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hgt
    · exact (hinv.orig_disjoint p₁.1 p₂.1 hlt p₁.2 (heq ▸ (hinv.orig_mem p₂.1 p₂.2).1)).elim
    · exact (hinv.orig_disjoint p₂.1 p₁.1 hgt p₂.2 (heq.symm ▸ (hinv.orig_mem p₁.1 p₁.2).1)).elim

/-- Master adaptive-chain theorem: for any `w`-robust prediction algorithm `alg` on a twin-free
graph `H` (`1 < k`) satisfying `HasNoCrossGadgetCopy`, and any `m : ℕ`, there exists an online
graph `G` with advice `u` such that:
1. `optCost H G = m`,
2. `IsHittingSet H G (adviceSet u)`,
3. `m * k ≤ alg.cost G u`,
4. `m * (k - 1) ≤ (alg.run G u \ adviceSet u).card`, and
5. `(adviceSet u \ alg.run G u).card ≤ if mode = .disjoint then m else 1`. -/
theorem exists_completed_chain_of_isRobust {k : ℕ} (hk : 1 < k) {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} (htf : TwinFreeFor H trueTwinMode)
    (hnoCross : HasNoCrossGadgetCopy H trueTwinMode mode)
    {alg : OnlinePredictionAlg H} {w : ℝ} (hrob : IsRobust H alg w) (m : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (u : Fin n → Bool),
      optCost H G = m ∧
      IsHittingSet H G (adviceSet u) ∧
      m * k ≤ alg.cost G u ∧
      m * (k - 1) ≤ (alg.run G u \ adviceSet u).card ∧
      (adviceSet u \ alg.run G u).card ≤ if mode = .disjoint then m else 1 := by
  classical
  have hk0 : 0 < k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  obtain ⟨cs, hinv, hlen⟩ := exists_completed_chainState_of_isRobust hk htf hnoCross hrob m
  have horig_inj := orig_inj_of_chainInv hinv
  refine ⟨cs.n, cs.G, cs.u, ?_, ?_, ?_, ?_, ?_⟩
  · -- `optCost H cs.G = m`
    let O : Finset (Fin cs.n) :=
      Finset.univ.image fun i : Fin cs.gadgets.length ↦
        (cs.gadgets.get i).orig (cs.gadgets.get i).optIdx
    have hhitO : IsHittingSet H cs.G O := by
      rw [isHittingSet_iff_forall_embedding]
      intro f
      obtain ⟨i, hi⟩ := hnoCross.exists_gadget hinv.geom f
      obtain ⟨x, hx⟩ := (hinv.geom.blowup i).hits_unique_class htf (hinv.opt_uniq i) f hi
      exact ⟨x, hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hle : optCost H cs.G ≤ m := by
      calc optCost H cs.G ≤ O.card := optCost_le_of_isHittingSet hhitO
        _ ≤ (Finset.univ : Finset (Fin cs.gadgets.length)).card := Finset.card_image_le
        _ = m := by simp [hlen]
    let copies : Fin cs.gadgets.length → H ↪g cs.G := fun i ↦
      (hinv.geom.blowup i).embedding_of_section (cs.gadgets.get i).orig
        (fun j ↦ (hinv.orig_mem i j).1) (fun j ↦ (hinv.orig_mem i j).2)
    have hdisj : Pairwise fun i₁ i₂ ↦
        Disjoint (Set.range (copies i₁)) (Set.range (copies i₂)) := by
      intro i₁ i₂ hne
      rw [Set.disjoint_left]
      rintro _ ⟨j₁, rfl⟩ ⟨j₂, heq⟩
      simp only [copies, IsGadgetBlowup.embedding_of_section_apply] at heq
      exact hne (congrArg Prod.fst (horig_inj (a₁ := (i₁, j₁)) (a₂ := (i₂, j₂)) heq.symm))
    have hge : m ≤ optCost H cs.G := by
      rw [← hlen]
      exact card_le_optCost_of_disjoint_copies copies hdisj
    omega
  · -- `IsHittingSet H cs.G (adviceSet cs.u)`
    rw [isHittingSet_iff_forall_embedding]
    intro f
    obtain ⟨i, hi⟩ := hnoCross.exists_gadget hinv.geom f
    obtain ⟨x, hx⟩ := (hinv.geom.blowup i).exists_cls_eq_of_embedding htf f hi ⟨0, hk0⟩
    refine ⟨x, (mem_adviceSet cs.u (f x)).mpr ?_⟩
    rw [hinv.advice_eq i (f x) (hi x), hx]
    rfl
  · -- `m * k ≤ alg.cost cs.G cs.u`
    rw [OnlinePredictionAlg.cost_eq]
    calc m * k = (Finset.univ : Finset (Fin cs.gadgets.length × Fin k)).card := by simp [hlen]
      _ = (Finset.univ.image fun p : Fin cs.gadgets.length × Fin k ↦
            (cs.gadgets.get p.1).orig p.2).card := (Finset.card_image_of_injective _ horig_inj).symm
      _ ≤ (alg.run cs.G cs.u).card := Finset.card_le_card (by
          intro v hv; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv; exact hinv.orig_deleted p.1 p.2)
  · -- `m * (k - 1) ≤ (alg.run cs.G cs.u \ adviceSet cs.u).card`
    let f0 : Fin cs.gadgets.length × {j : Fin k // j.1 ≠ 0} → Fin cs.n :=
      fun p ↦ (cs.gadgets.get p.1).orig p.2.1
    have hf0_inj : Function.Injective f0 := fun p₁ p₂ h ↦ by
      have hp := horig_inj (a₁ := (p₁.1, p₁.2.1)) (a₂ := (p₂.1, p₂.2.1)) h
      exact Prod.ext (Prod.mk.inj hp).1 (Subtype.ext (Prod.mk.inj hp).2)
    have hcard_nz : Fintype.card {j : Fin k // j.1 ≠ 0} = k - 1 := by
      have h1 : Fintype.card {j : Fin k // j.1 = 0} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, hk0⟩, rfl⟩, fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.ext hj)⟩
      rw [Fintype.card_subtype_compl (fun j : Fin k ↦ j.1 = 0), Fintype.card_fin, h1]
    calc m * (k - 1) =
          (Finset.univ : Finset (Fin cs.gadgets.length × {j : Fin k // j.1 ≠ 0})).card := by
          simp [hlen, hcard_nz]
      _ = (Finset.univ.image f0).card := (Finset.card_image_of_injective _ hf0_inj).symm
      _ ≤ (alg.run cs.G cs.u \ adviceSet cs.u).card := Finset.card_le_card (by
          intro v hv
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
          refine Finset.mem_sdiff.mpr ⟨hinv.orig_deleted p.1 p.2.1, ?_⟩
          rw [mem_adviceSet, hinv.advice_eq p.1 _ (hinv.orig_mem p.1 p.2.1).1,
            (hinv.orig_mem p.1 p.2.1).2]
          simp [p.2.2])
  · -- Undeleted advice-1 bound
    split_ifs with hdisj
    · let alive1 := adviceSet cs.u \ alg.run cs.G cs.u
      let g : {v // v ∈ alive1} → Fin cs.gadgets.length :=
        fun x ↦ Classical.choose (hinv.geom.cover x.1)
      have hg_inj : Function.Injective g := by
        intro x₁ x₂ heq
        have hm1 : x₁.1 ∈ (cs.gadgets.get (g x₁)).verts :=
          Classical.choose_spec (hinv.geom.cover x₁.1)
        have hm2 : x₂.1 ∈ (cs.gadgets.get (g x₁)).verts :=
          heq ▸ Classical.choose_spec (hinv.geom.cover x₂.1)
        have h1s := Finset.mem_sdiff.mp x₁.2
        have h2s := Finset.mem_sdiff.mp x₂.2
        exact Subtype.ext (hinv.at_most_one_alive (g x₁) x₁.1 hm1 x₂.1 hm2 h1s.2 h2s.2
          ((cls_eq_zero_of_chainInv hk0 hinv (g x₁) hm1 ((mem_adviceSet cs.u x₁.1).mp h1s.1)).trans
            (cls_eq_zero_of_chainInv hk0 hinv (g x₁) hm2
              ((mem_adviceSet cs.u x₂.1).mp h2s.1)).symm))
      have hle_card := Fintype.card_le_of_injective g hg_inj
      rw [Fintype.card_coe, Fintype.card_fin, hlen] at hle_card
      exact hle_card
    · refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
      have h1s := Finset.mem_sdiff.mp hv₁
      have h2s := Finset.mem_sdiff.mp hv₂
      have hu1 := (mem_adviceSet cs.u v₁).mp h1s.1
      have hu2 := (mem_adviceSet cs.u v₂).mp h2s.1
      obtain ⟨hlen_pos, hm1⟩ := hinv.share_alive_last hdisj v₁ hu1 h1s.2
      obtain ⟨_, hm2⟩ := hinv.share_alive_last hdisj v₂ hu2 h2s.2
      let lastIdx : Fin cs.gadgets.length := ⟨cs.gadgets.length - 1, by omega⟩
      exact hinv.at_most_one_alive lastIdx v₁ hm1 v₂ hm2 h1s.2 h2s.2
        ((cls_eq_zero_of_chainInv hk0 hinv lastIdx hm1 hu1).trans
          (cls_eq_zero_of_chainInv hk0 hinv lastIdx hm2 hu2).symm)

/-- **Remark 1:** For any `c`-competitive advice-free algorithm `alg` on
a twin-free graph `H : SimpleGraph (Fin k)` (`1 < k`) satisfying `HasNoCrossGadgetCopy` in
`disjoint` mode, there exists a single blow-up gadget `g` on `Fin n` with class partition `cls`
such that every induced copy of `H` takes one vertex per class, `alg` deletes all `k` original
vertices while `optCost H G = 1`, at most one vertex per class remains undeleted, and combining
`m` disjoint gadgets forces at least `m * k` deletions where `m` suffice. -/
theorem exists_gadget_remark_properties {k : ℕ} (hk : 1 < k) {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} (htf : TwinFreeFor H trueTwinMode)
    (hnoCross : HasNoCrossGadgetCopy H trueTwinMode .disjoint)
    {alg : OnlineAlg H} {c : ℝ} (hcomp : IsCompetitive H alg c) :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (cls : Fin n → Fin k) (orig : Fin k → Fin n),
      optCost H G = 1 ∧
      (∀ f : H ↪g G, Function.Bijective (cls ∘ f)) ∧
      (∀ j : Fin k, orig j ∈ alg.run G ∧ cls (orig j) = j) ∧
      (∀ v₁ v₂ : Fin n, v₁ ∉ alg.run G → v₂ ∉ alg.run G → cls v₁ = cls v₂ → v₁ = v₂)) ∧
    (∀ m : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), optCost H G = m ∧ m * k ≤ alg.cost G) := by
  classical
  have hk0 : 0 < k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hrob : IsRobust H alg.toPredictionAlg c := hcomp.toPredictionAlg_isRobust
  constructor
  · obtain ⟨cs, hinv, hlen⟩ := exists_completed_chainState_of_isRobust hk htf hnoCross hrob 1
    let idx0 : Fin cs.gadgets.length := ⟨0, by omega⟩
    let g0 := cs.gadgets.get idx0
    have hall_mem : ∀ v : Fin cs.n, v ∈ g0.verts := by
      intro v
      obtain ⟨i, hi⟩ := hinv.geom.cover v
      have hi0 : i = idx0 := Fin.ext (by have := i.2; omega)
      rwa [hi0] at hi
    refine ⟨cs.n, cs.G, g0.cls, g0.orig, ?_, ?_, ?_, ?_⟩
    · have hhit : IsHittingSet H cs.G {g0.orig g0.optIdx} := by
        rw [isHittingSet_iff_forall_embedding]
        intro f
        obtain ⟨x, hx⟩ := (hinv.geom.blowup idx0).hits_unique_class htf (hinv.opt_uniq idx0) f
          (fun y ↦ hall_mem (f y))
        exact ⟨x, Finset.mem_singleton.mpr hx⟩
      have hle : optCost H cs.G ≤ 1 := by
        calc optCost H cs.G ≤ ({g0.orig g0.optIdx} : Finset _).card :=
              optCost_le_of_isHittingSet hhit
          _ = 1 := Finset.card_singleton _
      have hpos : 0 < optCost H cs.G := by
        rw [optCost_pos_iff, not_isInducedFree_iff]
        exact ⟨(hinv.geom.blowup idx0).embedding_of_section g0.orig
          (fun j ↦ (hinv.orig_mem idx0 j).1) (fun j ↦ (hinv.orig_mem idx0 j).2)⟩
      omega
    · intro f
      exact (hinv.geom.blowup idx0).cls_bijective_of_embedding htf f (fun y ↦ hall_mem (f y))
    · intro j
      exact ⟨by simpa [g0] using hinv.orig_deleted idx0 j, (hinv.orig_mem idx0 j).2⟩
    · intro v₁ v₂ ha₁ ha₂ hcls
      exact hinv.at_most_one_alive idx0 v₁ (hall_mem v₁) v₂ (hall_mem v₂)
        (by simpa using ha₁) (by simpa using ha₂) hcls
  · intro m
    obtain ⟨n, G, u, hopt, _, hcost, _, _⟩ :=
      exists_completed_chain_of_isRobust hk htf hnoCross hrob m
    exact ⟨n, G, hopt, by simpa using hcost⟩

end ChainConsequences

end Papers.arxiv_2501_14537
