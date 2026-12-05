module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Auvray, Julien David, Richard
   Groult, Thierry Lecroq, "Cartesian Forest Matching", arXiv:2506.02704,
   https://arxiv.org/abs/2506.02704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02704.ParentDistance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.TakeWhile

/-!
# Monotone Stack Bijection and Skipped-Number Faithfulness (`arXiv:2506.02704`, §3)

Proves the linear-time stack bijection between `PD_x` and `SN_x` (`pdOfSn_skippedNumber`,
`snOfPd_parentDistance`), faithfulness `skippedNumber_eq_iff`, the Formalization Note 1
counterexample `skippedNumberLiteralZero_not_injective` (`def:SN`, `main.tex:358-362`), and
the total skipped-node bound `sum_abs_skippedNumber_le_pred` (`main.tex:653`).
-/

public section

namespace Papers.arxiv_2506_02704

/-! ### Monotone Right-Branch Stack and Faithfulness of Skipped-Number (`def:SN`) -/

/-- One step of recovering `PD` from `SN` using the right-branch stack `st` (storing 1-based
positions in strictly decreasing order). -/
def pdOfSnStep (h : ℕ) (snVal : ℤ) (st : List ℕ) : ℤ × List ℕ :=
  let cnt := snVal.natAbs
  let popped := st.take cnt
  let rest := st.drop cnt
  let pdVal :=
    if snVal < 0 then -(((h : ℤ) - (popped.getLastD 0 : ℤ)))
    else
      match rest with
      | [] => 0
      | s :: _ => (h : ℤ) - (s : ℤ)
  (pdVal, h :: rest)

/-- Linear-time reconstruction of `PD` from `SN` by simulating the monotone right-branch stack. -/
def pdOfSnAux (h : ℕ) (st : List ℕ) : List ℤ → List ℤ
  | [] => []
  | snVal :: rest =>
    let step := pdOfSnStep h snVal st
    step.1 :: pdOfSnAux (h + 1) step.2 rest

/-- Reconstruct `PD_x` from `SN_x`. -/
def pdOfSn (sn : List ℤ) : List ℤ :=
  pdOfSnAux 1 [] sn

/-- One step of recovering `SN` from `PD` using the right-branch stack `st`. -/
def snOfPdStep (h : ℕ) (pdVal : ℤ) (st : List ℕ) : ℤ × List ℕ :=
  if pdVal = 0 then
    ((st.length : ℤ), [h])
  else if pdVal > 0 then
    let s := h - pdVal.toNat
    let cnt := (st.takeWhile (fun j => decide (s < j))).length
    let rest := st.dropWhile (fun j => decide (s < j))
    ((cnt : ℤ), h :: rest)
  else
    let e := h - (-pdVal).toNat
    let cnt := (st.takeWhile (fun j => decide (e ≤ j))).length
    let rest := st.dropWhile (fun j => decide (e ≤ j))
    (-(cnt : ℤ), h :: rest)

/-- Linear-time reconstruction of `SN` from `PD` by simulating the monotone right-branch stack. -/
def snOfPdAux (h : ℕ) (st : List ℕ) : List ℤ → List ℤ
  | [] => []
  | pdVal :: rest =>
    let step := snOfPdStep h pdVal st
    step.1 :: snOfPdAux (h + 1) step.2 rest

/-- Reconstruct `SN_x` from `PD_x`. -/
def snOfPd (pd : List ℤ) : List ℤ :=
  snOfPdAux 1 [] pd

private theorem mem_of_mem_dropWhile {α : Type*} {p : α → Bool} {l : List α} {a : α}
    (h : a ∈ l.dropWhile p) : a ∈ l :=
  (List.dropWhile_sublist p).subset h

private theorem mem_of_mem_takeWhile {α : Type*} {p : α → Bool} {l : List α} {a : α}
    (h : a ∈ l.takeWhile p) : a ∈ l :=
  (List.takeWhile_sublist p).subset h

private theorem head_dropWhile_eq_false {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {q : α} {qs : List α}, l.dropWhile p = q :: qs → p q = false
  | [], _, _, h => by simp at h
  | a :: as, q, qs, h => by
    simp only [List.dropWhile_cons] at h
    split_ifs at h with ha
    · exact head_dropWhile_eq_false h
    · cases h; exact Bool.eq_false_iff.mpr ha

private theorem getLastD_eq_getLast {α : Type*} :
    ∀ (l : List α) (d : α) (hl : l ≠ []), l.getLastD d = l.getLast hl
  | [], _, hl => absurd rfl hl
  | [_], _, _ => rfl
  | a :: b :: bs, _, _ => by
    rw [List.getLast_cons (List.cons_ne_nil b bs)]
    exact getLastD_eq_getLast (b :: bs) a (List.cons_ne_nil b bs)

private theorem takeWhile_congr_of_mem {α : Type*} (p q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p a = q a) → l.takeWhile p = l.takeWhile q
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.takeWhile_cons, h a List.mem_cons_self]
    split_ifs
    · congr 1
      exact takeWhile_congr_of_mem p q as fun b hb => h b (List.mem_cons_of_mem a hb)
    · rfl

private theorem dropWhile_congr_of_mem {α : Type*} (p q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p a = q a) → l.dropWhile p = l.dropWhile q
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.dropWhile_cons, h a List.mem_cons_self]
    split_ifs
    · exact dropWhile_congr_of_mem p q as fun b hb => h b (List.mem_cons_of_mem a hb)
    · rfl

/-- The active right-branch stack after scanning the first `t` elements of `x`: strictly
decreasing 1-based positions `j + 1 ≤ t` that have not been dominated (`x[k] ≤ x[j]`) by any
`k ∈ (j, t)`. -/
private def activeStack {α : Type*} [LinearOrder α] (x : List α) : ℕ → List ℕ
  | 0 => []
  | t + 1 =>
    if ht : t < x.length then
      (t + 1) :: (activeStack x t).dropWhile
        (fun p => decide (∃ hp : p - 1 < x.length, x[t] ≤ x[p - 1]))
    else activeStack x t

/-- Invariant of `activeStack x t`: strictly decreasing 1-based positions `≤ t`, containing
exactly those `j < t` with `∀ k, j < k → k < t → x[j] < x[k]`. -/
private theorem activeStack_spec {α : Type*} [LinearOrder α] (x : List α) :
    ∀ t ≤ x.length,
      (activeStack x t).Pairwise (· > ·) ∧
      (∀ p ∈ activeStack x t, 1 ≤ p ∧ p ≤ t) ∧
      (∀ (j : Fin x.length), j.val < t →
        (j.val + 1 ∈ activeStack x t ↔
          ∀ (k : Fin x.length), j < k → k.val < t → x[j] < x[k])) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨by simp [activeStack], by simp [activeStack], fun j hj => by omega⟩
  | succ t ih =>
    intro ht
    have ⟨hpw, hbd, hmem⟩ := ih (by omega)
    have hlt : t < x.length := by omega
    set pred : ℕ → Bool := fun p => decide (∃ hp : p - 1 < x.length, x[t] ≤ x[p - 1])
    set st := activeStack x t
    have hact : activeStack x (t + 1) = (t + 1) :: st.dropWhile pred := by
      simp [activeStack, hlt, st, pred]
    -- Values along `st` are strictly decreasing from head to tail.
    have hmono : ∀ p q, p ∈ st → q ∈ st → q < p →
        ∀ (hp : p - 1 < x.length) (hq : q - 1 < x.length), x[q - 1] < x[p - 1] := by
      intro p q hp_in hq_in hqp hp hq
      have hqb := hbd q hq_in
      have hpb := hbd p hp_in
      have hq_mem : (⟨q - 1, hq⟩ : Fin x.length).val + 1 ∈ st := by
        change (q - 1) + 1 ∈ st
        rw [Nat.sub_add_cancel hqb.1]; exact hq_in
      have hspec_q := (hmem ⟨q - 1, hq⟩ (by change q - 1 < t; omega)).mp hq_mem
      exact hspec_q ⟨p - 1, hp⟩ (by change q - 1 < p - 1; omega) (by change p - 1 < t; omega)
    -- Therefore `pred` is monotone-downward along `st`: once false, always false.
    have hdrop_mem : ∀ p, p ∈ st.dropWhile pred ↔ p ∈ st ∧ pred p = false := by
      intro p
      constructor
      · intro hp_drop
        have hp_st : p ∈ st := mem_of_mem_dropWhile hp_drop
        refine ⟨hp_st, ?_⟩
        by_cases h1 : pred p = false
        · exact h1
        · exfalso
          have htrue : pred p = true := by cases h : pred p <;> simp_all
          have hne : st.dropWhile pred ≠ [] := List.ne_nil_of_mem hp_drop
          cases hd : st.dropWhile pred with
          | nil => exact hne hd
          | cons q qs =>
            have hq_false : pred q = false := head_dropWhile_eq_false hd
            rw [hd, List.mem_cons] at hp_drop
            rcases hp_drop with rfl | hp_qs
            · rw [hq_false] at htrue; cases htrue
            · have hq_st : q ∈ st := mem_of_mem_dropWhile (hd ▸ List.mem_cons_self)
              have hpw_drop : (q :: qs).Pairwise (· > ·) :=
                hd ▸ List.Pairwise.sublist (List.dropWhile_sublist _) hpw
              have hqp : q > p := (List.pairwise_cons.mp hpw_drop).1 p hp_qs
              have hqb := hbd q hq_st
              have hpb := hbd p hp_st
              have hp_lt : p - 1 < x.length := by omega
              have hq_lt : q - 1 < x.length := by omega
              have hle : x[t] ≤ x[p - 1] := by
                have := of_decide_eq_true htrue
                rcases this with ⟨_, hle⟩; exact hle
              have hlt_pq : x[p - 1] < x[q - 1] := hmono q p hq_st hp_st hqp hq_lt hp_lt
              have hq_true : pred q = true :=
                decide_eq_true ⟨hq_lt, le_trans hle (le_of_lt hlt_pq)⟩
              rw [hq_false] at hq_true; cases hq_true
      · rintro ⟨hp_st, hp_false⟩
        have hsplit := List.takeWhile_append_dropWhile (p := pred) (l := st)
        rw [← hsplit, List.mem_append] at hp_st
        rcases hp_st with htake | hdrop
        · have := List.mem_takeWhile_imp htake
          rw [hp_false] at this; cases this
        · exact hdrop
    rw [hact]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun p hp => ?_, List.Pairwise.sublist (List.dropWhile_sublist _) hpw⟩
      have hpb := hbd p (mem_of_mem_dropWhile hp)
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · omega
      · have hpb := hbd p (mem_of_mem_dropWhile hp')
        omega
    · intro j hj
      by_cases hjt : j.val = t
      · have hjfin : j = ⟨t, hlt⟩ := Fin.ext hjt
        subst hjfin
        simp only [List.mem_cons, true_or, true_iff]
        intro k hk hkt
        change t < k.val at hk; omega
      · have hjlt : j.val < t := by omega
        simp only [List.mem_cons, show j.val + 1 ≠ t + 1 by omega, false_or, hdrop_mem]
        rw [hmem j hjlt]
        have hpred_false : pred (j.val + 1) = false ↔ x[j] < x[t] := by
          simp only [pred, Nat.add_sub_cancel, decide_eq_false_iff_not, not_exists, not_le]
          exact ⟨fun h => h j.isLt, fun h _ => h⟩
        rw [hpred_false]
        constructor
        · rintro ⟨hall, hxt⟩ k hjk hkt
          by_cases hkt' : k.val = t
          · have : k = ⟨t, hlt⟩ := Fin.ext hkt'
            rwa [this]
          · exact hall k hjk (by omega)
        · intro hall
          exact ⟨fun k hjk hkt => hall k hjk (by omega),
            hall ⟨t, hlt⟩ (by change j.val < t; omega) (by change t < t + 1; omega)⟩

/-- At step `t`, the elements popped from `activeStack x t` are precisely those `j < t` with
`referentAt x j = t + 1`, and both `pdOfSnStep` and `snOfPdStep` track `activeStack x t`. -/
private theorem activeStack_step_eq {α : Type*} [LinearOrder α] (x : List α)
    (t : ℕ) (ht : t < x.length) :
    let h : Fin x.length := ⟨t, ht⟩
    pdOfSnStep (t + 1) (skippedNumberAt x h) (activeStack x t) =
      (parentDistanceAt x h, activeStack x (t + 1)) ∧
    snOfPdStep (t + 1) (parentDistanceAt x h) (activeStack x t) =
      (skippedNumberAt x h, activeStack x (t + 1)) := by
  intro h
  have ⟨hpw, hbd, hmem⟩ := activeStack_spec x t (by omega)
  set st := activeStack x t
  set pred : ℕ → Bool := fun p => decide (∃ hp : p - 1 < x.length, x[t] ≤ x[p - 1])
  have hact : activeStack x (t + 1) = (t + 1) :: st.dropWhile pred := by
    simp [activeStack, ht, st, pred]
  have hmono : ∀ p q, p ∈ st → q ∈ st → q < p →
      ∀ (hp : p - 1 < x.length) (hq : q - 1 < x.length), x[q - 1] < x[p - 1] := by
    intro p q hp_in hq_in hqp hp hq
    have hqb := hbd q hq_in
    have hpb := hbd p hp_in
    have hq_mem : (⟨q - 1, hq⟩ : Fin x.length).val + 1 ∈ st := by
      change (q - 1) + 1 ∈ st
      rw [Nat.sub_add_cancel hqb.1]; exact hq_in
    have hspec_q := (hmem ⟨q - 1, hq⟩ (by change q - 1 < t; omega)).mp hq_mem
    exact hspec_q ⟨p - 1, hp⟩ (by change q - 1 < p - 1; omega) (by change p - 1 < t; omega)
  -- Membership in `st.takeWhile pred` characterizes `referentAt x j = t + 1`.
  have htake_mem : ∀ p, p ∈ st.takeWhile pred ↔ p ∈ st ∧ pred p = true := by
    intro p
    constructor
    · intro hp
      exact ⟨mem_of_mem_takeWhile hp, List.mem_takeWhile_imp hp⟩
    · rintro ⟨hp_st, hp_true⟩
      have hsplit := List.takeWhile_append_dropWhile (p := pred) (l := st)
      have hp_app : p ∈ st.takeWhile pred ++ st.dropWhile pred := hsplit.symm ▸ hp_st
      rw [List.mem_append] at hp_app
      rcases hp_app with htake | hdrop
      · exact htake
      · exfalso
        cases hd : st.dropWhile pred with
        | nil => rw [hd] at hdrop; simp at hdrop
        | cons q qs =>
          have hq_false : pred q = false := head_dropWhile_eq_false hd
          rw [hd, List.mem_cons] at hdrop
          rcases hdrop with rfl | hp_qs
          · rw [hq_false] at hp_true; cases hp_true
          · have hq_st : q ∈ st := mem_of_mem_dropWhile (hd ▸ List.mem_cons_self)
            have hpw_drop : (q :: qs).Pairwise (· > ·) :=
              hd ▸ List.Pairwise.sublist (List.dropWhile_sublist _) hpw
            have hqp : q > p := (List.pairwise_cons.mp hpw_drop).1 p hp_qs
            have hqb := hbd q hq_st
            have hpb := hbd p hp_st
            have hp_lt : p - 1 < x.length := by omega
            have hq_lt : q - 1 < x.length := by omega
            have hle : x[t] ≤ x[p - 1] := by
              rcases of_decide_eq_true hp_true with ⟨_, hle⟩; exact hle
            have hlt_pq : x[p - 1] < x[q - 1] := hmono q p hq_st hp_st hqp hq_lt hp_lt
            have hq_true : pred q = true :=
              decide_eq_true ⟨hq_lt, le_trans hle (le_of_lt hlt_pq)⟩
            rw [hq_false] at hq_true; cases hq_true
  -- Count of `st.takeWhile pred` equals `skippedCountAt x h`.
  have hcnt_eq : (st.takeWhile pred).length = skippedCountAt x h := by
    rw [skippedCountAt_eq]
    have hnodup : (st.takeWhile pred).Nodup :=
      (List.Pairwise.sublist (List.takeWhile_sublist _) hpw).imp (fun h => ne_of_gt h)
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun p _ => ⟨p - 1, by
      have hp := hbd p (mem_of_mem_takeWhile (List.mem_toFinset.mp ‹_›)); omega⟩) ?_ ?_ ?_
    · intro p hp
      have hp' := List.mem_toFinset.mp hp
      have ⟨hp_st, hp_true⟩ := (htake_mem p).mp hp'
      have hpb := hbd p hp_st
      have hp_lt : p - 1 < x.length := by omega
      have hle : x[t] ≤ x[p - 1] := by rcases of_decide_eq_true hp_true with ⟨_, hle⟩; exact hle
      have hp_mem : (⟨p - 1, hp_lt⟩ : Fin x.length).val + 1 ∈ st := by
        change (p - 1) + 1 ∈ st
        rw [Nat.sub_add_cancel hpb.1]; exact hp_st
      have hmid := (hmem ⟨p - 1, hp_lt⟩ (by change p - 1 < t; omega)).mp hp_mem
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by change p - 1 < t; omega, ?_⟩
      rw [referentAt_eq_succ_iff]
      exact ⟨by change p - 1 < t; omega, hle, fun j hjp jh => hmid j hjp jh⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := hbd p₁ (mem_of_mem_takeWhile (List.mem_toFinset.mp hp₁))
      have hp₂' := hbd p₂ (mem_of_mem_takeWhile (List.mem_toFinset.mp hp₂))
      have hv := congrArg Fin.val heq
      dsimp only at hv; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨hjt, href⟩
      have ⟨_, hle, hmid⟩ := (referentAt_eq_succ_iff x j h).mp href
      have hj_st : j.val + 1 ∈ st := (hmem j hjt).mpr hmid
      have hj_true : pred (j.val + 1) = true :=
        decide_eq_true ⟨by simp [j.isLt], by simpa using hle⟩
      refine ⟨j.val + 1, List.mem_toFinset.mpr ((htake_mem _).mpr ⟨hj_st, hj_true⟩), ?_⟩
      ext; simp
  -- Relating `rest = st.dropWhile pred` head to `smallIdx x h`.
  have hdrop_head :
      (st.dropWhile pred = [] → smallIdx x h = 0) ∧
      ∀ s rest', st.dropWhile pred = s :: rest' → smallIdx x h = s := by
    have hdrop_mem' : ∀ p, p ∈ st.dropWhile pred ↔ p ∈ st ∧ pred p = false := by
      intro p
      have hsplit := List.takeWhile_append_dropWhile (p := pred) (l := st)
      constructor
      · intro hp
        have hp_st := mem_of_mem_dropWhile hp
        refine ⟨hp_st, ?_⟩
        by_contra hnot
        have htrue : pred p = true := by cases h' : pred p <;> simp_all
        have hp_take := (htake_mem p).mpr ⟨hp_st, htrue⟩
        have hnodup : st.Nodup := hpw.imp (fun h => ne_of_gt h)
        rw [← hsplit, List.nodup_append] at hnodup
        exact hnodup.2.2 p hp_take p hp rfl
      · rintro ⟨hp_st, hp_false⟩
        rw [← hsplit, List.mem_append] at hp_st
        rcases hp_st with htake | hdrop
        · have := ((htake_mem p).mp htake).2; rw [hp_false] at this; cases this
        · exact hdrop
    -- Key fact: if `smallIdx x h = k + 1`, then `k + 1 ∈ st.dropWhile pred`.
    have hsm_in_drop : ∀ k, smallIdx x h = k + 1 → k + 1 ∈ st.dropWhile pred := by
      intro k hk
      obtain ⟨hk', hkt, hkx, hno⟩ := spec_of_smallIdx_eq_succ hk
      rw [hdrop_mem']
      refine ⟨(hmem ⟨k, hk'⟩ hkt).mpr fun j hkj hjt => ?_, ?_⟩
      · by_contra hle
        have hjx : x[j] ≤ x[k] := not_lt.mp hle
        exact hno j hkj hjt (lt_of_le_of_lt hjx hkx)
      · simp only [pred, Nat.add_sub_cancel, decide_eq_false_iff_not, not_exists, not_le]
        intro _; exact hkx
    refine ⟨?_, ?_⟩
    · intro hnil
      cases hs : smallIdx x h with
      | zero => rfl
      | succ k =>
        have := hsm_in_drop k hs
        rw [hnil] at this; simp at this
    · intro s rest' hcons
      have ⟨hs_st, hs_false⟩ := (hdrop_mem' s).mp (hcons ▸ List.mem_cons_self)
      have hsb := hbd s hs_st
      have hs_lt : s - 1 < x.length := by omega
      have hsx : x[s - 1] < x[t] := by
        simp only [pred, decide_eq_false_iff_not, not_exists, not_le] at hs_false
        exact hs_false hs_lt
      have hs_le : s ≤ smallIdx x h := by
        have h1 := le_smallIdx (x := x) (h := h) (j := ⟨s - 1, hs_lt⟩)
          (by change s - 1 < t; omega) hsx
        dsimp only at h1
        omega
      cases hsm_eq : smallIdx x h with
      | zero => omega
      | succ k =>
        have hk_mem : k + 1 ∈ s :: rest' := hcons ▸ hsm_in_drop k hsm_eq
        rcases List.mem_cons.mp hk_mem with hks | hk_rest
        · omega
        · have hpw_d : (s :: rest').Pairwise (· > ·) :=
            hcons ▸ List.Pairwise.sublist (List.dropWhile_sublist _) hpw
          have := (List.pairwise_cons.mp hpw_d).1 (k + 1) hk_rest
          omega
  -- Relating `equalIdx x h` when `smallIdx x h < equalIdx x h`.
  have heq_last : smallIdx x h < equalIdx x h →
      1 ≤ skippedCountAt x h ∧
      (st.takeWhile pred).getLastD 0 = equalIdx x h := by
    intro hlt_se
    cases he : equalIdx x h with
    | zero => omega
    | succ k =>
      obtain ⟨hk', hkt, hkx, hnoeq⟩ := spec_of_equalIdx_eq_succ he
      have hk_take : k + 1 ∈ st.takeWhile pred := by
        rw [htake_mem]
        refine ⟨(hmem ⟨k, hk'⟩ hkt).mpr fun j hkj hjt => ?_, ?_⟩
        · have hne : x[j] ≠ x[t] := hnoeq j hkj hjt
          have hnotlt : ¬(x[j] < x[t]) := fun hlt' => by
            have h1 := le_smallIdx (x := x) (h := h) hjt hlt'
            change k < j.val at hkj
            omega
          have hgt : x[t] < x[j] := lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hne)
          have hkx' : x[k] = x[t] := hkx
          change x[k] < x[j]
          rwa [hkx']
        · exact decide_eq_true ⟨by simp [hk'], by simpa using le_of_eq hkx.symm⟩
      -- Every element `p` in `st.takeWhile pred` satisfies `k + 1 ≤ p`.
      have hmin_take : ∀ p ∈ st.takeWhile pred, k + 1 ≤ p := by
        intro p hp
        have ⟨hp_st, hp_true⟩ := (htake_mem p).mp hp
        have hpb := hbd p hp_st
        have hp_lt : p - 1 < x.length := by omega
        have hle : x[t] ≤ x[p - 1] := by rcases of_decide_eq_true hp_true with ⟨_, hle⟩; exact hle
        by_contra hlt_pk
        have hlt_val := hmono (k + 1) p ((htake_mem _).mp hk_take).1 hp_st (by omega)
          (by simp [hk']) hp_lt
        simp only [Nat.add_sub_cancel] at hlt_val
        rw [hkx] at hlt_val
        exact not_lt.mpr hle hlt_val
      have hne_take : st.takeWhile pred ≠ [] := List.ne_nil_of_mem hk_take
      have hcnt_pos : 1 ≤ skippedCountAt x h := by
        rw [← hcnt_eq]; exact List.length_pos_of_ne_nil hne_take
      have hlast_eq : (st.takeWhile pred).getLast hne_take = k + 1 := by
        have hpw_t : (st.takeWhile pred).Pairwise (· > ·) :=
          List.Pairwise.sublist (List.takeWhile_sublist _) hpw
        have hlast_mem : (st.takeWhile pred).getLast hne_take ∈ st.takeWhile pred :=
          List.getLast_mem hne_take
        have hge : k + 1 ≤ (st.takeWhile pred).getLast hne_take := hmin_take _ hlast_mem
        have hle : (st.takeWhile pred).getLast hne_take ≤ k + 1 := by
          rcases List.append_of_mem hk_take with ⟨a, b, hab⟩
          by_cases hb0 : b = []
          · subst hb0
            have hlast : (a ++ [k + 1]).getLast (by simp) = k + 1 := List.getLast_concat
            have : (st.takeWhile pred).getLast hne_take = (a ++ [k + 1]).getLast (by simp) := by
              congr 1
            omega
          · have hlast_b : (st.takeWhile pred).getLast hne_take ∈ b := by
              have h1 : (st.takeWhile pred).getLast hne_take = b.getLast hb0 := by
                have h2 : (a ++ (k + 1) :: b).getLast (by simp) = b.getLast hb0 := by
                  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
                    List.getLast_cons hb0]
                simpa [hab] using h2
              rw [h1]; exact List.getLast_mem hb0
            rw [hab, List.pairwise_append] at hpw_t
            have hgt := (List.pairwise_cons.mp hpw_t.2.1).1 _ hlast_b
            omega
        omega
      refine ⟨hcnt_pos, ?_⟩
      rw [getLastD_eq_getLast _ 0 hne_take, hlast_eq]
  -- Now prove both equalities!
  have htake_eq : st.take (skippedNumberAt x h).natAbs = st.takeWhile pred := by
    rw [skippedNumberAt_natAbs, ← hcnt_eq]
    have hsplit := List.takeWhile_append_dropWhile (p := pred) (l := st)
    conv_lhs => arg 2; rw [← hsplit]
    rw [List.take_left]
  have hdrop_eq : st.drop (skippedNumberAt x h).natAbs = st.dropWhile pred := by
    rw [skippedNumberAt_natAbs, ← hcnt_eq]
    have hsplit := List.takeWhile_append_dropWhile (p := pred) (l := st)
    conv_lhs => arg 2; rw [← hsplit]
    rw [List.drop_left]
  refine ⟨?_, ?_⟩
  · -- Part 1: `pdOfSnStep`
    rw [pdOfSnStep, htake_eq, hdrop_eq, hact]
    congr 1
    by_cases hse : smallIdx x h < equalIdx x h
    · have ⟨hpos, hlast⟩ := heq_last hse
      have hsn_neg : skippedNumberAt x h < 0 := by
        rw [skippedNumberAt_eq]; simp only [hse, ↓reduceIte]; omega
      simp only [hsn_neg, ↓reduceIte, hlast]
      rw [parentDistanceAt_eq]
      have hnotgt : ¬(smallIdx x h > equalIdx x h) := by omega
      simp only [hnotgt, hse, ↓reduceIte]
      rfl
    · have hsn_nonneg : ¬(skippedNumberAt x h < 0) := by
        rw [skippedNumberAt_eq]; simp only [hse, ↓reduceIte]; omega
      simp only [hsn_nonneg, ↓reduceIte]
      rw [parentDistanceAt_eq]
      cases hd : st.dropWhile pred with
      | nil =>
        have hsm0 : smallIdx x h = 0 := hdrop_head.1 hd
        have heq0 : equalIdx x h = 0 := by omega
        simp [hsm0, heq0]
      | cons s rest' =>
        have hsm_s : smallIdx x h = s := hdrop_head.2 s rest' hd
        have hs_pos : 1 ≤ s := (hbd s (mem_of_mem_dropWhile (hd ▸ List.mem_cons_self))).1
        have hgt : s > equalIdx x h := by
          by_contra hle
          have heq_se : smallIdx x h = equalIdx x h := by omega
          have := (smallIdx_eq_equalIdx_iff x h).mp heq_se
          omega
        rw [hsm_s]
        simp only [hgt, ↓reduceIte]
        rfl
  · -- Part 2: `snOfPdStep`
    rw [snOfPdStep, hact]
    have hsm_le := smallIdx_le x h
    have heq_le := equalIdx_le x h
    -- Helper: `st.takeWhile pred` vs `st.takeWhile (· > s)` / `st.takeWhile (· ≥ e)`.
    by_cases hpd0 : parentDistanceAt x h = 0
    · simp only [hpd0, ↓reduceIte]
      have hall := (parentDistanceAt_eq_zero_iff x h).mp hpd0
      have hpred_all : ∀ p ∈ st, pred p = true := by
        intro p hp
        have hpb := hbd p hp
        have hlt' : p - 1 < x.length := by omega
        exact decide_eq_true ⟨hlt', le_of_lt (hall ⟨p - 1, hlt'⟩ (by change p - 1 < t; omega))⟩
      have hdrop_nil : st.dropWhile pred = [] := List.dropWhile_eq_nil_iff.mpr hpred_all
      have htake_all : st.takeWhile pred = st := List.takeWhile_eq_self_iff.mpr hpred_all
      have hse_not : ¬(smallIdx x h < equalIdx x h) := by
        have hsm0 : smallIdx x h = 0 := hdrop_head.1 hdrop_nil
        have heq0 : equalIdx x h = 0 :=
          Nat.eq_zero_of_le_zero ((equalIdx_le_iff x h 0).mpr fun j hj hveq =>
            absurd hveq (ne_of_gt (hall j hj)))
        omega
      rw [hdrop_nil, skippedNumberAt_eq]
      simp only [hse_not, ↓reduceIte, ← hcnt_eq, htake_all]
    · simp only [hpd0, ↓reduceIte]
      by_cases hpd_pos : parentDistanceAt x h > 0
      · simp only [hpd_pos, ↓reduceIte]
        have hgt_se : smallIdx x h > equalIdx x h := by
          rw [parentDistanceAt_eq] at hpd_pos
          split_ifs at hpd_pos with h1 h2
          · exact h1
          · omega
          · omega
        have hpd_val : parentDistanceAt x h = ((t + 1 : ℕ) : ℤ) - (smallIdx x h : ℤ) := by
          rw [parentDistanceAt_eq]; simp only [hgt_se, ↓reduceIte]; rfl
        have hs_eq : t + 1 - (parentDistanceAt x h).toNat = smallIdx x h := by omega
        -- `pred p = true ↔ smallIdx x h < p` on `st`.
        have hpred_iff : ∀ p ∈ st, pred p = decide (smallIdx x h < p) := by
          intro p hp
          cases hd : st.dropWhile pred with
          | nil =>
            have := hdrop_head.1 hd; omega
          | cons s rest' =>
            have hsm_s : smallIdx x h = s := hdrop_head.2 s rest' hd
            rw [hsm_s]
            have hsplit := List.takeWhile_append_dropWhile (p := pred) (l := st)
            rw [hd] at hsplit
            have hpw' := hpw
            rw [← hsplit, List.pairwise_append] at hpw'
            by_cases hpt : pred p = true
            · rw [hpt]
              have hp_take := (htake_mem p).mpr ⟨hp, hpt⟩
              have hgt_ps : p > s := hpw'.2.2 p hp_take s List.mem_cons_self
              exact (decide_eq_true hgt_ps).symm
            · have hp_false : pred p = false := Bool.eq_false_iff.mpr hpt
              rw [hp_false]
              have hp_drop : p ∈ s :: rest' := by
                rw [← hsplit, List.mem_append] at hp
                rcases hp with htk | hdr
                · exact absurd (List.mem_takeWhile_imp htk) hpt
                · exact hdr
              have hle_ps : p ≤ s := by
                rcases List.mem_cons.mp hp_drop with rfl | hp_r
                · exact le_rfl
                · exact le_of_lt ((List.pairwise_cons.mp hpw'.2.1).1 p hp_r)
              exact (decide_eq_false (not_lt.mpr hle_ps)).symm
        have htw : st.takeWhile (fun j => decide (t + 1 - (parentDistanceAt x h).toNat < j)) =
            st.takeWhile pred := by
          rw [hs_eq]
          exact takeWhile_congr_of_mem _ _ st fun p hp => (hpred_iff p hp).symm
        have hdw : st.dropWhile (fun j => decide (t + 1 - (parentDistanceAt x h).toNat < j)) =
            st.dropWhile pred := by
          rw [hs_eq]
          exact dropWhile_congr_of_mem _ _ st fun p hp => (hpred_iff p hp).symm
        have hnot_lt : ¬(smallIdx x h < equalIdx x h) := by omega
        rw [htw, hdw, hcnt_eq, skippedNumberAt_eq]
        simp only [hnot_lt, ↓reduceIte]
      · simp only [hpd_pos, ↓reduceIte]
        have hlt_se : smallIdx x h < equalIdx x h := by
          rw [parentDistanceAt_eq] at hpd0 hpd_pos
          split_ifs at hpd0 hpd_pos with h1 h2
          · omega
          · exact h2
          · exact absurd rfl hpd0
        have hpd_val : parentDistanceAt x h = -(((t + 1 : ℕ) : ℤ) - (equalIdx x h : ℤ)) := by
          have hnot_gt : ¬(smallIdx x h > equalIdx x h) := by omega
          rw [parentDistanceAt_eq]; simp only [hnot_gt, hlt_se, ↓reduceIte]; rfl
        have he_eq : t + 1 - (-parentDistanceAt x h).toNat = equalIdx x h := by omega
        have ⟨hpos, hlast⟩ := heq_last hlt_se
        have hne_take : st.takeWhile pred ≠ [] := by
          intro hnil; rw [hnil] at hcnt_eq; simp at hcnt_eq; omega
        have hlast' : (st.takeWhile pred).getLast hne_take = equalIdx x h := by
          rwa [getLastD_eq_getLast _ 0 hne_take] at hlast
        have hpred_iff : ∀ p ∈ st, pred p = decide (equalIdx x h ≤ p) := by
          intro p hp
          have hsplit := List.takeWhile_append_dropWhile (p := pred) (l := st)
          have hpw' := hpw
          rw [← hsplit, List.pairwise_append] at hpw'
          by_cases hpt : pred p = true
          · rw [hpt]
            have hp_take := (htake_mem p).mpr ⟨hp, hpt⟩
            have hge_pe : equalIdx x h ≤ p := by
              rw [← hlast']
              rcases List.append_of_mem hp_take with ⟨a, b, hab⟩
              by_cases hb0 : b = []
              · subst hb0
                have h1 : (st.takeWhile pred).getLast hne_take = p := by
                  simp [hab]
                omega
              · have h1 : (st.takeWhile pred).getLast hne_take ∈ b := by
                  have h2 : (st.takeWhile pred).getLast hne_take = b.getLast hb0 := by
                    have h3 : (a ++ p :: b).getLast (by simp) = b.getLast hb0 := by
                      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
                        List.getLast_cons hb0]
                    simpa [hab] using h3
                  rw [h2]; exact List.getLast_mem hb0
                have hpw_t := hpw'.1
                rw [hab, List.pairwise_append] at hpw_t
                exact le_of_lt ((List.pairwise_cons.mp hpw_t.2.1).1 _ h1)
            exact (decide_eq_true hge_pe).symm
          · have hp_false : pred p = false := Bool.eq_false_iff.mpr hpt
            rw [hp_false]
            have hp_drop : p ∈ st.dropWhile pred := by
              rw [← hsplit, List.mem_append] at hp
              rcases hp with htk | hdr
              · exact absurd (List.mem_takeWhile_imp htk) hpt
              · exact hdr
            have hlt_pe : p < equalIdx x h := by
              rw [← hlast']
              exact hpw'.2.2 _ (List.getLast_mem hne_take) p hp_drop
            exact (decide_eq_false (not_le.mpr hlt_pe)).symm
        have htw : st.takeWhile (fun j => decide (t + 1 - (-parentDistanceAt x h).toNat ≤ j)) =
            st.takeWhile pred := by
          rw [he_eq]
          exact takeWhile_congr_of_mem _ _ st fun p hp => (hpred_iff p hp).symm
        have hdw : st.dropWhile (fun j => decide (t + 1 - (-parentDistanceAt x h).toNat ≤ j)) =
            st.dropWhile pred := by
          rw [he_eq]
          exact dropWhile_congr_of_mem _ _ st fun p hp => (hpred_iff p hp).symm
        rw [htw, hdw, hcnt_eq, skippedNumberAt_eq]
        simp only [hlt_se, ↓reduceIte]

/-- `pdOfSn (skippedNumber x) = parentDistance x`: the Parent-Distance table is completely
recovered from the Skipped-Number table in linear time. -/
theorem pdOfSn_skippedNumber {α : Type*} [LinearOrder α] (x : List α) :
    pdOfSn (skippedNumber x) = parentDistance x := by
  suffices ∀ (t : ℕ) (ht : t ≤ x.length),
      pdOfSnAux (t + 1) (activeStack x t) ((skippedNumber x).drop t) =
        (parentDistance x).drop t by
    simpa [pdOfSn, activeStack] using this 0 (Nat.zero_le _)
  intro t ht
  induction hrem : x.length - t generalizing t with
  | zero =>
    have hteq : t = x.length := by omega
    subst hteq
    have h1 : (skippedNumber x).drop x.length = [] :=
      List.drop_eq_nil_of_le (by simp)
    have h2 : (parentDistance x).drop x.length = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [h1, h2, pdOfSnAux]
  | succ r ihr =>
    have hlt : t < x.length := by omega
    have hsn_drop : (skippedNumber x).drop t =
        skippedNumberAt x ⟨t, hlt⟩ :: (skippedNumber x).drop (t + 1) := by
      have h1 : t < (skippedNumber x).length := by simpa using hlt
      rw [← List.cons_getElem_drop_succ (h := h1), skippedNumber_getElem]
    have hpd_drop : (parentDistance x).drop t =
        parentDistanceAt x ⟨t, hlt⟩ :: (parentDistance x).drop (t + 1) := by
      have h1 : t < (parentDistance x).length := by simpa using hlt
      rw [← List.cons_getElem_drop_succ (h := h1), parentDistance_getElem]
    rw [hsn_drop, hpd_drop, pdOfSnAux]
    have hstep := (activeStack_step_eq x t hlt).1
    rw [hstep]
    congr 1
    exact ihr (t + 1) (by omega) (by omega)

/-- `snOfPd (parentDistance x) = skippedNumber x`: the Skipped-Number table is completely
recovered from the Parent-Distance table in linear time. -/
theorem snOfPd_parentDistance {α : Type*} [LinearOrder α] (x : List α) :
    snOfPd (parentDistance x) = skippedNumber x := by
  suffices ∀ (t : ℕ) (ht : t ≤ x.length),
      snOfPdAux (t + 1) (activeStack x t) ((parentDistance x).drop t) =
        (skippedNumber x).drop t by
    simpa [snOfPd, activeStack] using this 0 (Nat.zero_le _)
  intro t ht
  induction hrem : x.length - t generalizing t with
  | zero =>
    have hteq : t = x.length := by omega
    subst hteq
    have h1 : (parentDistance x).drop x.length = [] :=
      List.drop_eq_nil_of_le (by simp)
    have h2 : (skippedNumber x).drop x.length = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [h1, h2, snOfPdAux]
  | succ r ihr =>
    have hlt : t < x.length := by omega
    have hsn_drop : (skippedNumber x).drop t =
        skippedNumberAt x ⟨t, hlt⟩ :: (skippedNumber x).drop (t + 1) := by
      have h1 : t < (skippedNumber x).length := by simpa using hlt
      rw [← List.cons_getElem_drop_succ (h := h1), skippedNumber_getElem]
    have hpd_drop : (parentDistance x).drop t =
        parentDistanceAt x ⟨t, hlt⟩ :: (parentDistance x).drop (t + 1) := by
      have h1 : t < (parentDistance x).length := by simpa using hlt
      rw [← List.cons_getElem_drop_succ (h := h1), parentDistance_getElem]
    rw [hpd_drop, hsn_drop, snOfPdAux]
    have hstep := (activeStack_step_eq x t hlt).2
    rw [hstep]
    congr 1
    exact ihr (t + 1) (by omega) (by omega)

/-- **Faithfulness of the Skipped-Number representation** (`main.tex:306-364`, `428-432`):
two sequences share the same Skipped-Number representation if and only if they share the same
Cartesian Forest. -/
theorem skippedNumber_eq_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (x : List α) (y : List β) :
    skippedNumber x = skippedNumber y ↔ cartesianForest x = cartesianForest y := by
  rw [← parentDistance_eq_iff]
  constructor
  · intro h
    rw [← pdOfSn_skippedNumber x, ← pdOfSn_skippedNumber y, h]
  · intro h
    rw [← snOfPd_parentDistance x, ← snOfPd_parentDistance y, h]

/-- `skippedNumber x` depends only on `cartesianForest x`. -/
theorem skippedNumber_eq_forest {α : Type*} [LinearOrder α] (x : List α) :
    skippedNumber x = (cartesianForest x).skippedNumber := by
  rw [CartesianForest.skippedNumber_eq, skippedNumber_eq_iff, cartesianForest_canonicalSeq]

/-- **Formalization Note 1 (Case-1 Counterexample for `def:SN`, `main.tex:358-362`)**:
The piecewise display of `def:SN` lists only `small_x(h) > equal_x(h)` and
`small_x(h) < equal_x(h)`, omitting `small_x(h) = equal_x(h)` (which occurs at strict running
minima). Assigning `0` to the omitted branch makes `SN([1, 2]) = SN([2, 1]) = [0, 0]` even
though `[1, 2]` and `[2, 1]` have distinct Cartesian Forests. -/
theorem skippedNumberLiteralZero_not_injective :
    skippedNumberLiteralZero ([1, 2] : List ℕ) = skippedNumberLiteralZero ([2, 1] : List ℕ) ∧
      cartesianForest ([1, 2] : List ℕ) ≠ cartesianForest ([2, 1] : List ℕ) := by
  let x : List ℕ := [1, 2]
  let y : List ℕ := [2, 1]
  have hsm_x1 : smallIdx x ⟨1, by decide⟩ = 1 := by
    refine le_antisymm ?_ ?_
    · exact smallIdx_le x ⟨1, by decide⟩
    · exact le_smallIdx (x := x) (h := ⟨1, by decide⟩) (j := ⟨0, by decide⟩)
        (by decide) (by decide)
  have heq_x1 : equalIdx x ⟨1, by decide⟩ = 0 := by
    refine Nat.eq_zero_of_le_zero ((equalIdx_le_iff x ⟨1, by decide⟩ 0).mpr ?_)
    intro j hj hveq
    have hjv : j.val = 0 := by change j.val < 1 at hj; omega
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext hjv
    subst hj0; simp [x] at hveq
  have hsm_y1 : smallIdx y ⟨1, by decide⟩ = 0 := by
    refine Nat.eq_zero_of_le_zero ((smallIdx_le_iff y ⟨1, by decide⟩ 0).mpr ?_)
    intro j hj hlt
    have hjv : j.val = 0 := by change j.val < 1 at hj; omega
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext hjv
    subst hj0; simp [y] at hlt
  have heq_y1 : equalIdx y ⟨1, by decide⟩ = 0 := by
    refine Nat.eq_zero_of_le_zero ((equalIdx_le_iff y ⟨1, by decide⟩ 0).mpr ?_)
    intro j hj hveq
    have hjv : j.val = 0 := by change j.val < 1 at hj; omega
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext hjv
    subst hj0; simp [y] at hveq
  refine ⟨?_, ?_⟩
  · change skippedNumberLiteralZero x = skippedNumberLiteralZero y
    refine List.ext_getElem (by simp [x, y]) ?_
    intro i hi1 hi2
    have hi : i < 2 := by simpa [x] using hi1
    simp only [skippedNumberLiteralZero_getElem, skippedNumberLiteralZeroAt_eq]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have hx0 : smallIdx x ⟨0, by decide⟩ = 0 := Nat.eq_zero_of_le_zero (smallIdx_le x _)
      have hxe0 : equalIdx x ⟨0, by decide⟩ = 0 := Nat.eq_zero_of_le_zero (equalIdx_le x _)
      have hy0 : smallIdx y ⟨0, by decide⟩ = 0 := Nat.eq_zero_of_le_zero (smallIdx_le y _)
      have hye0 : equalIdx y ⟨0, by decide⟩ = 0 := Nat.eq_zero_of_le_zero (equalIdx_le y _)
      change (if smallIdx x ⟨0, by decide⟩ > equalIdx x ⟨0, by decide⟩
          then (skippedCountAt x ⟨0, by decide⟩ : ℤ)
        else if smallIdx x ⟨0, by decide⟩ < equalIdx x ⟨0, by decide⟩
          then -(skippedCountAt x ⟨0, by decide⟩ : ℤ) else 0) =
        if smallIdx y ⟨0, by decide⟩ > equalIdx y ⟨0, by decide⟩
          then (skippedCountAt y ⟨0, by decide⟩ : ℤ)
        else if smallIdx y ⟨0, by decide⟩ < equalIdx y ⟨0, by decide⟩
          then -(skippedCountAt y ⟨0, by decide⟩ : ℤ) else 0
      rw [hx0, hxe0, hy0, hye0]
      simp
    · have hcnt_x1 : skippedCountAt x ⟨1, by decide⟩ = 0 := by
        rw [skippedCountAt_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨hj, href⟩
        have hjv : j.val = 0 := by change j.val < 1 at hj; omega
        have hj0 : j = ⟨0, by decide⟩ := Fin.ext hjv
        subst hj0
        have ⟨_, hle, _⟩ := (referentAt_eq_succ_iff x ⟨0, by decide⟩ ⟨1, by decide⟩).mp href
        simp [x] at hle
      change (if smallIdx x ⟨1, by decide⟩ > equalIdx x ⟨1, by decide⟩
          then (skippedCountAt x ⟨1, by decide⟩ : ℤ)
        else if smallIdx x ⟨1, by decide⟩ < equalIdx x ⟨1, by decide⟩
          then -(skippedCountAt x ⟨1, by decide⟩ : ℤ) else 0) =
        if smallIdx y ⟨1, by decide⟩ > equalIdx y ⟨1, by decide⟩
          then (skippedCountAt y ⟨1, by decide⟩ : ℤ)
        else if smallIdx y ⟨1, by decide⟩ < equalIdx y ⟨1, by decide⟩
          then -(skippedCountAt y ⟨1, by decide⟩ : ℤ) else 0
      rw [hsm_x1, heq_x1, hsm_y1, heq_y1, hcnt_x1]
      simp
  · intro h
    have hpd := (parentDistance_eq_iff x y).mpr h
    have hget := congrArg (fun l : List ℤ => l[1]?) hpd
    simp only [List.getElem?_eq_getElem (show 1 < (parentDistance x).length by simp [x]),
      List.getElem?_eq_getElem (show 1 < (parentDistance y).length by simp [y]),
      Option.some.injEq, parentDistance_getElem, parentDistanceAt_eq,
      hsm_x1, heq_x1, hsm_y1, heq_y1] at hget
    change (if 1 > 0 then ((1 + 1 : ℕ) : ℤ) - (1 : ℤ) else if 1 < 0 then -(((1 + 1 : ℕ) : ℤ) - 0)
      else 0) = (if 0 > 0 then ((1 + 1 : ℕ) : ℤ) - 0 else if 0 < 0 then -(((1 + 1 : ℕ) : ℤ) - 0)
      else 0) at hget
    omega

/-- Total number of skipped nodes across `x` is bounded by `x.length` (in fact `≤ x.length - 1`
when `x ≠ []`; used in Section 6, `main.tex:653`). -/
theorem sum_abs_skippedNumber_le {α : Type*} [LinearOrder α] (x : List α) :
    ((skippedNumber x).map Int.natAbs).sum ≤ x.length := by
  have hsum_ofFn : ∀ {k : ℕ} (f : Fin k → ℕ), (List.ofFn f).sum = ∑ i : Fin k, f i := by
    intro k f
    induction k with
    | zero => simp
    | succ k ihk => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ihk]
  have hmap : (skippedNumber x).map Int.natAbs =
      List.ofFn (fun i : Fin x.length => skippedCountAt x i) := by
    refine List.ext_getElem (by simp) ?_
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn, skippedNumber_getElem, skippedNumberAt_natAbs]
  rw [hmap, hsum_ofFn]
  -- Each `j : Fin x.length` has at most one `h` with `referentAt x j = h + 1`.
  have hfiber : (∑ h : Fin x.length, skippedCountAt x h) =
      (Finset.univ.biUnion fun h : Fin x.length =>
        Finset.univ.filter fun j : Fin x.length =>
          j < h ∧ referentAt x j = ((h.val + 1 : ℕ) : ℤ)).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun h _ => skippedCountAt_eq x h
    · intro h₁ _ h₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      have : h₁.val = h₂.val := by omega
      exact hne (Fin.ext this)
  rw [hfiber]
  calc
    (Finset.univ.biUnion fun h : Fin x.length =>
        Finset.univ.filter fun j : Fin x.length =>
          j < h ∧ referentAt x j = ((h.val + 1 : ℕ) : ℤ)).card
      ≤ (Finset.univ : Finset (Fin x.length)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = x.length := Fintype.card_fin x.length

/-- Sharp bound: for nonempty `x`, `∑_h |SN_x[h]| ≤ x.length - 1` (the last position has no
referent, and position `0` always has `SN_x[0] = 0`). -/
theorem sum_abs_skippedNumber_le_pred {α : Type*} [LinearOrder α] {x : List α} (hx : x ≠ []) :
    ((skippedNumber x).map Int.natAbs).sum ≤ x.length - 1 := by
  have hsum_ofFn : ∀ {k : ℕ} (f : Fin k → ℕ), (List.ofFn f).sum = ∑ i : Fin k, f i := by
    intro k f
    induction k with
    | zero => simp
    | succ k ihk => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ihk]
  have hmap : (skippedNumber x).map Int.natAbs =
      List.ofFn (fun i : Fin x.length => skippedCountAt x i) := by
    refine List.ext_getElem (by simp) ?_
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn, skippedNumber_getElem, skippedNumberAt_natAbs]
  rw [hmap, hsum_ofFn]
  set S := Finset.univ.biUnion fun h : Fin x.length =>
    Finset.univ.filter fun j : Fin x.length =>
      j < h ∧ referentAt x j = ((h.val + 1 : ℕ) : ℤ)
  have hfiber : (∑ h : Fin x.length, skippedCountAt x h) = S.card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun h _ => skippedCountAt_eq x h
    · intro h₁ _ h₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact hne (Fin.ext (by omega))
  rw [hfiber]
  have hpos : 0 < x.length := List.length_pos_of_ne_nil hx
  let last : Fin x.length := ⟨x.length - 1, by omega⟩
  have hnotmem : last ∉ S := by
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, not_exists]
    intro h ⟨hlast, _⟩
    change x.length - 1 < h.val at hlast
    omega
  have hsub : S ⊆ Finset.univ.erase last := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun heq => hnotmem (heq ▸ hj), Finset.mem_univ j⟩
  calc
    S.card ≤ (Finset.univ.erase last).card := Finset.card_le_card hsub
    _ = (Finset.univ : Finset (Fin x.length)).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_univ last)
    _ = x.length - 1 := by simp [Finset.card_univ, Fintype.card_fin]

/-- At position `0` (1-based `h = 1`), `skippedNumberAt x 0 = 0`. -/
theorem skippedNumberAt_zero {α : Type*} [LinearOrder α] (x : List α) (hx : 0 < x.length) :
    skippedNumberAt x ⟨0, hx⟩ = 0 := by
  have hcnt : skippedCountAt x ⟨0, hx⟩ = 0 := by
    rw [skippedCountAt_eq]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ => ?_)
    intro ⟨hj, _⟩
    exact Nat.not_lt_zero j.val hj
  rw [skippedNumberAt_eq, hcnt]
  split_ifs <;> rfl


end Papers.arxiv_2506_02704
