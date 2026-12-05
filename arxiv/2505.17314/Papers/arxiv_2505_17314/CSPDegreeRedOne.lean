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


public import Papers.arxiv_2505_17314.CSPWrap

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM Solver for `k = 1` on Ternary CSP Families

Proves `maxCSPInLinearPlusRate_one_ternary` (`O(m + 1)` deterministic `Cslib.WordRAM` solver for
`k = 1` on any ternary constraint family `[ConstraintPred.mk 3 φ']`) under standard Lean axioms,
supporting the `k = 1` branch of Lemma 4.5 (`arXiv:2505.17314`).
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma one_exec_load {R w : ℕ} (d a : Fin R) (st : Data R) (v : ℕ)
    (hm : st.mem (st.regs a) = v) :
    ExecWithin (B := .standard) w (.op (.load d a)) st (st.set d v) 1 := by
  rw [← hm]; exact ExecWithin.load

private lemma one_exec_bin {R w : ℕ} (op : BinOp) (d a b : Fin R) (st : Data R) (v : ℕ)
    (hev : op.eval (st.regs a) (st.regs b) = v) (hf : Fits w v) :
    ExecWithin (B := .standard) w (.op (.bin op d a b)) st (st.set d v) 1 := by
  rw [← hev]; exact ExecWithin.bin (hev.symm ▸ hf)

private lemma one_step_bin {R w : ℕ} (op : BinOp) (d a b : Fin R) (st : Data R) (v : ℕ)
    (hev : op.eval (st.regs a) (st.regs b) = v) (hf : Fits w v) :
    Exec (B := .standard) w (.op (.bin op d a b)) st (st.set d v) 1 := by
  rw [← hev]; exact Exec.bin (hev.symm ▸ hf)

/-! ### 1. Direct `O(m + 1)` Word-RAM Solver for `k = 1` on Ternary Families -/

/-- Unit Hamming-weight-`1` assignment `u ↦ decide (u = v)` on `Fin n`. -/
@[expose] def unitAssign (n : ℕ) (v : Fin n) : Fin n → Bool :=
  fun u ↦ decide (u = v)

private lemma isWeightK_one_iff {n : ℕ} (a : Fin n → Bool) :
    IsWeightK 1 a ↔ ∃ v : Fin n, a = unitAssign n v := by
  constructor
  · intro ha
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp ha
    refine ⟨v, funext fun u ↦ ?_⟩
    have hmem : u ∈ Finset.univ.filter (fun i : Fin n ↦ a i = true) ↔ u = v := by
      rw [hv_eq, Finset.mem_singleton]
    by_cases huv : u = v
    · subst huv
      have hu : a u = true := (Finset.mem_filter.mp (hmem.mpr rfl)).2
      simp [unitAssign, hu]
    · have hu : ¬(a u = true) :=
      fun h ↦ huv (hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
      cases hau : a u
      · simp [unitAssign, huv]
      · exact absurd hau hu
  · rintro ⟨v, rfl⟩
    rw [isWeightK_iff]
    exact (congrArg Finset.card (Finset.ext fun u ↦ by simp [unitAssign] :
      (Finset.univ.filter fun i : Fin n ↦ unitAssign n v i = true) = {v})).trans
      (Finset.card_singleton v)

private lemma maxCSPVal_one_eq_sup_unitAssign {F : ConstraintFamily} (Φ : CSPInstance F) :
    maxCSPVal 1 Φ = (Finset.univ : Finset (Fin Φ.n)).sup fun v ↦ Φ.eval (unitAssign Φ.n v) := by
  rw [maxCSPVal_eq_sup]
  refine le_antisymm (Finset.sup_le fun a ha ↦ ?_) (Finset.sup_le fun v _ ↦ ?_)
  · obtain ⟨v, rfl⟩ := (isWeightK_one_iff a).mp (mem_weightKAssignments.mp ha)
    exact Finset.le_sup (f := fun v : Fin Φ.n ↦ Φ.eval (unitAssign Φ.n v)) (Finset.mem_univ v)
  · exact Finset.le_sup (f := Φ.eval)
      (mem_weightKAssignments.mpr ((isWeightK_one_iff _).mpr ⟨v, rfl⟩))

/-- Lookup table on `mask ∈ [0, 8)` evaluating `φ'` at `(mask_0, mask_1, mask_2)`. -/
@[expose] def evalThreeBitMask (φ' : (Fin 3 → Bool) → Bool) (mask : ℕ) : ℕ :=
  if φ' ![decide (mask % 2 = 1), decide ((mask / 2) % 2 = 1), decide ((mask / 4) % 2 = 1)]
  then 1 else 0

/-- Update `(satTouch[v], touchCnt[v])` and `rNumTouched` (`r7`) for a single distinct variable `rV`
in constraint `q` (`rX0 = r4, rX1 = r5, rX2 = r6`). -/
def updOneVarCode (φ' : (Fin 3 → Bool) → Bool) (rV : Fin 16) : Code .standard 16 :=
  -- `r2 = base`, `r7 = rNumTouched`, `r10 = 1`, `r11 = rAddr`, `r12 = rVal`, `r13 = rTmp`,
  -- `r14 = rMask`
  .seq (.op (.bin .add 11 rV rV)) <|
  .seq (.op (.bin .add 11 2 11)) <|
  .seq (.op (.bin .add 13 11 10)) <|
  .seq (.op (.load 12 13)) <|
  .seq (.op (.const 14 0)) <|
  .seq (.branch (.eq 12 14) (.op (.bin .add 7 7 10)) (.op (.copy 7 7))) <|
  .seq (.op (.bin .add 12 12 10)) <|
  .seq (.op (.store 13 12)) <|
  .seq (.branch (.eq 4 rV) (.op (.bin .add 14 14 10)) (.op (.copy 14 14))) <|
  .seq (.op (.const 13 2)) <|
  .seq (.branch (.eq 5 rV) (.op (.bin .add 14 14 13)) (.op (.copy 14 14))) <|
  .seq (.op (.const 13 4)) <|
  .seq (.branch (.eq 6 rV) (.op (.bin .add 14 14 13)) (.op (.copy 14 14))) <|
  .seq (finLookupCode 14 12 13 (evalThreeBitMask φ') 8) <|
  .seq (.op (.load 13 11)) <|
  .seq (.op (.bin .add 13 13 12)) <|
  .op (.store 11 13)

/-- Check candidate score `satTouch[v] + (m' - touchCnt[v]) * c0` for variable `rV`, updating
`rBest` (`r8`). -/
def chkOneVarCode (rV : Fin 16) : Code .standard 16 :=
  .seq (.op (.bin .add 11 rV rV)) <|
  .seq (.op (.bin .add 11 2 11)) <|
  .seq (.op (.load 12 11)) <|
  .seq (.op (.bin .add 13 11 10)) <|
  .seq (.op (.load 13 13)) <|
  .seq (.op (.bin .sub 13 1 13)) <|
  .seq (.op (.bin .mul 13 13 15)) <|
  .seq (.op (.bin .add 12 12 13)) <|
  .branch (.lt 8 12) (.op (.copy 8 12)) (.op (.copy 8 8))

/-- Complete `O(m' + 1)` `Code .standard 16` solver computing `maxCSPVal 1 Φ'` in register `8`. -/
def maxCSPOneCode (φ' : (Fin 3 → Bool) → Bool) : Code .standard 16 :=
  let c0 : ℕ := if φ' (fun _ ↦ false) then 1 else 0
  let loadVars : Code .standard 16 :=
    .seq (.op (.const 13 4)) <|
    .seq (.op (.bin .mul 11 13 3)) <|
    .seq (.op (.bin .add 11 11 13)) <|
    .seq (.op (.load 4 11)) <|
    .seq (.op (.bin .add 11 11 10)) <|
    .seq (.op (.load 5 11)) <|
    .seq (.op (.bin .add 11 11 10)) <|
    .op (.load 6 11)
  let p1Body : Code .standard 16 :=
    .seq loadVars <|
    .seq (updOneVarCode φ' 4) <|
    .seq (.branch (.eq 5 4) (.op (.copy 7 7)) (updOneVarCode φ' 5)) <|
    .seq (.branch (.eq 6 4) (.op (.copy 7 7))
      (.branch (.eq 6 5) (.op (.copy 7 7)) (updOneVarCode φ' 6))) <|
    .op (.bin .add 3 3 10)
  let p2Body : Code .standard 16 :=
    .seq loadVars <|
    .seq (chkOneVarCode 4) <|
    .seq (chkOneVarCode 5) <|
    .seq (chkOneVarCode 6) <|
    .op (.bin .add 3 3 10)
  let pre5 : Code .standard 16 :=
    .seq (.op (.const 10 1)) <|
    .seq (.op (.load 0 10)) <|
    .seq (.op (.const 13 2)) <|
    .seq (.op (.load 1 13)) <|
    .op (.const 14 0)
  let setup6 : Code .standard 16 :=
    .seq (.op (.const 13 4)) <|
    .seq (.op (.bin .mul 2 13 1)) <|
    .seq (.op (.bin .add 2 2 13)) <|
    .seq (.op (.const 7 0)) <|
    .seq (.op (.const 15 c0)) <|
    .op (.const 3 0)
  let initBest : Code .standard 16 :=
    .seq (.branch (.lt 7 0) (.op (.bin .mul 8 1 15)) (.op (.const 8 0)))
      (.op (.const 3 0))
  let posBranch : Code .standard 16 :=
    .seq setup6 <|
    .seq (.loop (.lt 3 1) p1Body) <|
    .seq initBest <|
    .loop (.lt 3 1) p2Body
  .seq pre5 (.branch (.eq 0 14) (.op (.const 8 0)) posBranch)

private abbrev ternaryTouches (φ' : (Fin 3 → Bool) → Bool)
    (Φ' : CSPInstance [ConstraintPred.mk 3 φ']) (i : ℕ) (hi : i < Φ'.constraints.length)
    (v : Fin Φ'.n) : Prop :=
  v = small_cVar φ' (Φ'.constraints[i]'hi) 0 ∨
  v = small_cVar φ' (Φ'.constraints[i]'hi) 1 ∨
  v = small_cVar φ' (Φ'.constraints[i]'hi) 2

private abbrev ternaryTouchCnt (φ' : (Fin 3 → Bool) → Bool)
    (Φ' : CSPInstance [ConstraintPred.mk 3 φ']) (q : ℕ) (hq : q ≤ Φ'.constraints.length)
    (v : Fin Φ'.n) : ℕ :=
  (((Finset.range q).attach).filter fun x : {i // i ∈ Finset.range q} ↦
    ternaryTouches φ' Φ' x.1 (lt_of_lt_of_le (Finset.mem_range.mp x.2) hq) v).card

private abbrev ternarySatTouch (φ' : (Fin 3 → Bool) → Bool)
    (Φ' : CSPInstance [ConstraintPred.mk 3 φ']) (q : ℕ) (hq : q ≤ Φ'.constraints.length)
    (v : Fin Φ'.n) : ℕ :=
  (((Finset.range q).attach).filter fun x : {i // i ∈ Finset.range q} ↦
    let hi := lt_of_lt_of_le (Finset.mem_range.mp x.2) hq
    ternaryTouches φ' Φ' x.1 hi v ∧
      φ' (unitAssign Φ'.n v ∘ small_cVar φ' (Φ'.constraints[x.1]'hi)) = true).card

private lemma ternary_touches_decomp (φ' : (Fin 3 → Bool) → Bool)
    (Φ' : CSPInstance [ConstraintPred.mk 3 φ']) :
    let n := Φ'.n
    let m' := Φ'.constraints.length
    let c0 : ℕ := if φ' (fun _ ↦ false) then 1 else 0
    let touchCnt := ternaryTouchCnt φ' Φ'
    let satTouch := ternarySatTouch φ' Φ'
    ∀ v : Fin n,
      touchCnt m' le_rfl v ≤ m' ∧
      Φ'.eval (unitAssign n v) = satTouch m' le_rfl v + (m' - touchCnt m' le_rfl v) * c0 := by
  intro n m' c0 touchCnt satTouch v
  let touches := ternaryTouches φ' Φ'
  have htc_le : touchCnt m' le_rfl v ≤ m' :=
    (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨htc_le, ?_⟩
  have hev_card : Φ'.eval (unitAssign n v) =
      (((Finset.range m').attach).filter fun x ↦
        let hi := Finset.mem_range.mp x.2
        φ' (unitAssign n v ∘ small_cVar φ' (Φ'.constraints[x.1]'hi)) = true).card := by
    have haux : ∀ (cs : List (CSPConstraint [ConstraintPred.mk 3 φ'] n)),
        (cs.filter fun c ↦ (([ConstraintPred.mk 3 φ'])[c.predIdx]).pred
          (unitAssign n v ∘ c.vars)).length =
        (((Finset.range cs.length).attach).filter fun x ↦
          let hi := Finset.mem_range.mp x.2
          φ' (unitAssign n v ∘ small_cVar φ' (cs[x.1]'hi)) = true).card := by
      intro cs
      induction cs using List.reverseRecOn with
      | nil =>
        symm
        exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun ⟨i, hi⟩ _ ↦
          Nat.not_lt_zero i (Finset.mem_range.mp hi))
      | append_singleton cs c ih =>
        have hpred_c : (([ConstraintPred.mk 3 φ'])[c.predIdx]).pred (unitAssign n v ∘ c.vars) =
            φ' (unitAssign n v ∘ small_cVar φ' c) := by
          rcases c with ⟨⟨idx, hidx⟩, cvars⟩
          have h0 : idx = 0 := Nat.lt_one_iff.mp hidx
          subst h0; rfl
        rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil, ih,
          hpred_c]
        let S_prev := ((Finset.range cs.length).attach).filter fun x ↦
          φ' (unitAssign n v ∘ small_cVar φ' (cs[x.1]'(Finset.mem_range.mp x.2))) = true
        let S_next := ((Finset.range (cs ++ [c]).length).attach).filter fun x ↦
          φ' (unitAssign n v ∘ small_cVar φ' ((cs ++ [c])[x.1]'(Finset.mem_range.mp x.2))) = true
        have hlen_app : (cs ++ [c]).length = cs.length + 1 := by simp
        let emb : {x // x ∈ Finset.range cs.length} ↪ {x // x ∈ Finset.range (cs ++ [c]).length} :=
          ⟨fun x ↦ ⟨x.1, Finset.mem_range.mpr
            (by rw [hlen_app]; exact Nat.lt_succ_of_lt (Finset.mem_range.mp x.2))⟩,
           fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        let top : {x // x ∈ Finset.range (cs ++ [c]).length} :=
          ⟨cs.length, Finset.mem_range.mpr (by rw [hlen_app]; exact Nat.lt_succ_self _)⟩
        have hnot_top : top ∉ S_prev.map emb := by
          intro hmem
          obtain ⟨⟨j, hj⟩, _, hEq⟩ := Finset.mem_map.mp hmem
          exact Nat.ne_of_lt (Finset.mem_range.mp hj) (congrArg Subtype.val hEq)
        have htop_get : (cs ++ [c])[cs.length]'(by simp) = c := by simp
        by_cases hsat : φ' (unitAssign n v ∘ small_cVar φ' c) = true
        · have hEqS : S_next = insert top (S_prev.map emb) := by
            ext ⟨j, hj⟩
            simp only [S_next, S_prev, Finset.mem_filter, Finset.mem_attach, true_and,
              Finset.mem_insert, Finset.mem_map]
            by_cases hjeq : j = cs.length
            · subst hjeq
              simp only [htop_get, hsat, true_iff]
              exact Or.inl rfl
            · have hj_lt : j < cs.length := by
                have := Finset.mem_range.mp hj; omega
              have hget_lt : (cs ++ [c])[j]'(Finset.mem_range.mp hj) = cs[j]'hj_lt :=
                List.getElem_append_left hj_lt
              rw [hget_lt]
              refine ⟨fun h ↦ Or.inr ⟨⟨j, Finset.mem_range.mpr hj_lt⟩, h, rfl⟩, ?_⟩
              rintro (hEq | ⟨⟨j', _⟩, h1, hEq⟩)
              · exact absurd (congrArg Subtype.val hEq) hjeq
              · have hv : j' = j := congrArg Subtype.val hEq
                subst hv; exact h1
          simp only [hsat, ↓reduceIte, List.length_cons, List.length_nil]
          change S_prev.card + 1 = S_next.card
          rw [hEqS, Finset.card_insert_of_notMem hnot_top, Finset.card_map]
        · have hEqS : S_next = S_prev.map emb := by
            ext ⟨j, hj⟩
            simp only [S_next, S_prev, Finset.mem_filter, Finset.mem_attach, true_and,
              Finset.mem_map]
            by_cases hjeq : j = cs.length
            · subst hjeq
              rw [htop_get]
              exact ⟨fun h ↦ absurd h hsat,
                fun ⟨⟨j', hj'⟩, _, hEq⟩ ↦
                  absurd (congrArg Subtype.val hEq) (Nat.ne_of_lt (Finset.mem_range.mp hj'))⟩
            · have hj_lt : j < cs.length := by
                have := Finset.mem_range.mp hj; omega
              rw [List.getElem_append_left hj_lt]
              refine ⟨fun h ↦ ⟨⟨j, Finset.mem_range.mpr hj_lt⟩, h, rfl⟩, ?_⟩
              rintro ⟨⟨j', _⟩, h1, hEq⟩
              have hv : j' = j := congrArg Subtype.val hEq
              subst hv; exact h1
          simp only [hsat, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
          change S_prev.card = S_next.card
          rw [hEqS, Finset.card_map]
    exact haux Φ'.constraints
  rw [hev_card]
  let U := (Finset.range m').attach
  let P_touch (x : {i // i ∈ Finset.range m'}) : Prop :=
    touches x.1 (Finset.mem_range.mp x.2) v
  let P_sat (x : {i // i ∈ Finset.range m'}) : Prop :=
    φ' (unitAssign n v ∘ small_cVar φ' (Φ'.constraints[x.1]'(Finset.mem_range.mp x.2))) = true
  have hsplit_sat : #(U.filter P_sat) =
      #(U.filter fun x ↦ P_touch x ∧ P_sat x) + #(U.filter fun x ↦ ¬P_touch x ∧ P_sat x) := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1)]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union]
    by_cases ht : P_touch x <;> simp [ht]
  have huntouch : ∀ x ∈ U, ¬P_touch x →
      (P_sat x ↔ φ' (fun _ ↦ false) = true) := fun x _ hnt ↦ by
    have hfn : unitAssign n v ∘ small_cVar φ' (Φ'.constraints[x.1]'(Finset.mem_range.mp x.2)) =
        fun _ ↦ false := by
      funext j
      dsimp only [Function.comp_apply, unitAssign, P_touch, touches] at hnt ⊢
      fin_cases j
      · exact decide_eq_false fun e ↦ hnt (Or.inl e.symm)
      · exact decide_eq_false fun e ↦ hnt (Or.inr (Or.inl e.symm))
      · exact decide_eq_false fun e ↦ hnt (Or.inr (Or.inr e.symm))
    dsimp only [P_sat]; rw [hfn]
  have hnot_card : #(U.filter fun x ↦ ¬P_touch x) = m' - touchCnt m' le_rfl v := by
    have hsum : #(U.filter P_touch) + #(U.filter fun x ↦ ¬P_touch x) = U.card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : P_touch x <;> simp [h]
    have hU : U.card = m' := by simp [U]
    have htc : #(U.filter P_touch) = touchCnt m' le_rfl v := rfl
    omega
  have huntouch_sat : #(U.filter fun x ↦ ¬P_touch x ∧ P_sat x) =
      (m' - touchCnt m' le_rfl v) * c0 := by
    by_cases hc : φ' (fun _ ↦ false) = true
    · have heq : (U.filter fun x ↦ ¬P_touch x ∧ P_sat x) = U.filter (fun x ↦ ¬P_touch x) := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx, h1, _⟩ ↦ ⟨hx, h1⟩, fun ⟨hx, h1⟩ ↦ ⟨hx, h1, (huntouch x hx h1).mpr hc⟩⟩
      rw [heq, hnot_card]; simp [c0, hc]
    · have heq : (U.filter fun x ↦ ¬P_touch x ∧ P_sat x) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
        obtain ⟨hxU, h1, h2⟩ := Finset.mem_filter.mp hx
        exact hc ((huntouch x hxU h1).mp h2)
      rw [heq, Finset.card_empty]; simp [c0, hc]
  rw [hsplit_sat, huntouch_sat]

private lemma finset_pair_eq_insert_empty {α : Type*} [DecidableEq α] (a : α) :
    ({a, a} : Finset α) = insert a ∅ := by
  ext u; simp

private lemma finset_pair_eq_insert_swap {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α) = insert b ({a} : Finset α) := by
  ext u; simp [or_comm]

private lemma finset_triple_eq_pair_of_eq_fst {α : Type*} [DecidableEq α] {a b c : α}
    (h : c = a) : ({a, b, c} : Finset α) = {a, b} := by
  subst h; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_eq_pair_of_eq_snd {α : Type*} [DecidableEq α] {a b c : α}
    (h : c = b) : ({a, b, c} : Finset α) = {a, b} := by
  subst h; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_eq_insert_third {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = insert c ({a, b} : Finset α) := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma copy_self_eq {R : ℕ} (s : Data R) (r : Fin R) :
    s.set r (s.regs r) = s := by
  ext i <;> [by_cases h : i = r <;> simp [h]; rfl]

private lemma exec_maxCSPOne_pass2 (φ' : (Fin 3 → Bool) → Bool)
    (Φ' : CSPInstance [ConstraintPred.mk 3 φ']) {w : ℕ}
    (hbd : ∀ v ≤ 16 * (Φ'.n + Φ'.constraints.length + 4), Fits w v)
    (qF : Data 16)
    (hload : ∀ (s : Data 16) (q : ℕ) (hq : q < Φ'.constraints.length),
      s.mem = qF.mem → s.regs 3 = q → s.regs 10 = 1 →
      ∃ t : Data 16,
        ExecWithin w
          (.seq (.op (.const 13 4)) <|
           .seq (.op (.bin .mul 11 13 3)) <|
           .seq (.op (.bin .add 11 11 13)) <|
           .seq (.op (.load 4 11)) <|
           .seq (.op (.bin .add 11 11 10)) <|
           .seq (.op (.load 5 11)) <|
           .seq (.op (.bin .add 11 11 10)) <|
           .op (.load 6 11)) s t 8 ∧
        t.mem = s.mem ∧
        t.regs 4 = (small_cVar φ' (Φ'.constraints[q]'hq) 0).val ∧
        t.regs 5 = (small_cVar φ' (Φ'.constraints[q]'hq) 1).val ∧
        t.regs 6 = (small_cVar φ' (Φ'.constraints[q]'hq) 2).val ∧
        ∀ r : Fin 16, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 11 → r ≠ 13 → t.regs r = s.regs r)
    (hqF_0 : qF.regs 0 = Φ'.n)
    (hqF_1 : qF.regs 1 = Φ'.constraints.length)
    (hqF_2 : qF.regs 2 = 4 + 4 * Φ'.constraints.length)
    (hqF_10 : qF.regs 10 = 1)
    (hqF_15 : qF.regs 15 = (if φ' (fun _ ↦ false) then 1 else 0)) :
    let n := Φ'.n
    let m' := Φ'.constraints.length
    let base := 4 + 4 * m'
    let touchCnt := ternaryTouchCnt φ' Φ'
    let satTouch := ternarySatTouch φ' Φ'
    let numTouched (q : ℕ) (hq : q ≤ m') : ℕ :=
      (Finset.univ.filter fun v : Fin n ↦ 0 < touchCnt q hq v).card
    qF.regs 7 = numTouched m' le_rfl →
    (∀ v : Fin n,
      qF.mem (base + 2 * v.val) = satTouch m' le_rfl v ∧
      qF.mem (base + 2 * v.val + 1) = touchCnt m' le_rfl v) →
    ∃ yF : Data 16,
      ExecWithin w
        (.seq
          (.seq (.branch (.lt 7 0) (.op (.bin .mul 8 1 15)) (.op (.const 8 0)))
            (.op (.const 3 0)))
          (.loop (.lt 3 1)
            (.seq
              (.seq (.op (.const 13 4)) <|
               .seq (.op (.bin .mul 11 13 3)) <|
               .seq (.op (.bin .add 11 11 13)) <|
               .seq (.op (.load 4 11)) <|
               .seq (.op (.bin .add 11 11 10)) <|
               .seq (.op (.load 5 11)) <|
               .seq (.op (.bin .add 11 11 10)) <|
               .op (.load 6 11)) <|
             .seq (chkOneVarCode 4) <|
             .seq (chkOneVarCode 5) <|
             .seq (chkOneVarCode 6) <|
             .op (.bin .add 3 3 10))))
        qF yF (4 + (m' * (45 + 2) + 2)) ∧
      yF.regs 8 = maxCSPVal 1 Φ' := by
  extract_lets n m' base touchCnt satTouch numTouched
  intro hqF_7 hqF_mv
  let touches := ternaryTouches φ' Φ'
  let c0 : ℕ := if φ' (fun _ ↦ false) then 1 else 0
  have hdecomp := ternary_touches_decomp φ' Φ'
  have huntouch_iff : numTouched m' le_rfl < n ↔ ∃ v : Fin n, touchCnt m' le_rfl v = 0 := by
    dsimp only [numTouched]
    constructor
    · intro hlt
      by_contra hall
      push Not at hall
      have heq : (Finset.univ.filter fun v : Fin n ↦ 0 < touchCnt m' le_rfl v) =
          Finset.univ := Finset.eq_univ_of_forall fun v ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.pos_of_ne_zero (hall v)⟩
      rw [heq, Finset.card_univ, Fintype.card_fin] at hlt
      exact Nat.lt_irrefl n hlt
    · rintro ⟨v, hv0⟩
      have hv_not : v ∉ (Finset.univ.filter fun u : Fin n ↦ 0 < touchCnt m' le_rfl u) := by
        simp [hv0]
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun hEq ↦ hv_not (Finset.eq_univ_iff_forall.mp hEq v)⟩)
      simpa using hlt
  have hInitBest : ∃ r0_st : Data 16,
      ExecWithin w
        (.seq (.branch (.lt 7 0) (.op (.bin .mul 8 1 15)) (.op (.const 8 0)))
          (.op (.const 3 0))) qF r0_st 4 ∧
      r0_st.mem = qF.mem ∧
      r0_st.regs 0 = n ∧ r0_st.regs 1 = m' ∧ r0_st.regs 2 = base ∧ r0_st.regs 3 = 0 ∧
      r0_st.regs 10 = 1 ∧ r0_st.regs 15 = c0 ∧
      r0_st.regs 8 ≤ maxCSPVal 1 Φ' ∧
      ((∃ v : Fin n, touchCnt m' le_rfl v = 0) → m' * c0 ≤ r0_st.regs 8) := by
    by_cases hlt_nt : numTouched m' le_rfl < n
    · have hc : Cond.Holds (.lt 7 0) qF := by simp [Cond.holds_lt, hqF_7, hqF_0, n, hlt_nt]
      let b1 := qF.set 8 (m' * c0)
      let r0_st := b1.set 3 0
      have hc0_le : c0 ≤ 1 := by dsimp [c0]; split_ifs <;> omega
      have eM := one_step_bin (w := w) .mul 8 1 15 qF (m' * c0)
        (by simp [hqF_1, hqF_15, c0, m', BinOp.eval])
        (hbd _ ((Nat.mul_le_mul_left m' hc0_le).trans (by dsimp [n, m']; omega)))
      have eBr : ExecWithin w (.branch (.lt 7 0) (.op (.bin .mul 8 1 15)) (.op (.const 8 0)))
          qF b1 3 := ⟨1 + 1, by decide, .branch_pos hc eM⟩
      have eZ : ExecWithin (B := .standard) w (.op (.const 3 0)) b1 r0_st 1 :=
        ExecWithin.const (fits_zero w)
      obtain ⟨v₀, hv₀⟩ := huntouch_iff.mp hlt_nt
      have hv₀_st : satTouch m' le_rfl v₀ = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have hx_t : x ∈ ((Finset.range m').attach).filter (fun y ↦
            touches y.1 (Finset.mem_range.mp y.2) v₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).2.1⟩
        have : 0 < touchCnt m' le_rfl v₀ := Finset.card_pos.mpr ⟨x, hx_t⟩
        omega
      have hcand₀ : satTouch m' le_rfl v₀ + (m' - touchCnt m' le_rfl v₀) * c0 =
          Φ'.eval (unitAssign n v₀) := (hdecomp v₀).2.symm
      have hv₀_ev : Φ'.eval (unitAssign n v₀) = m' * c0 := by
        rw [← hcand₀, hv₀_st, hv₀, Nat.sub_zero, Nat.zero_add]
      have hle_max : m' * c0 ≤ maxCSPVal 1 Φ' := by
        rw [← hv₀_ev, maxCSPVal_one_eq_sup_unitAssign]
        exact Finset.le_sup (f := fun v : Fin n ↦ Φ'.eval (unitAssign n v)) (Finset.mem_univ v₀)
      exact ⟨r0_st, (eBr.seq eZ).mono (by decide), rfl,
        by simp [r0_st, b1, hqF_0, n], by simp [r0_st, b1, hqF_1, m'],
        by simp [r0_st, b1, hqF_2, base, m'], by simp [r0_st],
        by simp [r0_st, b1, hqF_10], by simp [r0_st, b1, hqF_15, c0],
        by simp [r0_st, b1, hle_max], fun _ ↦ by simp [r0_st, b1]⟩
    · have hc : ¬Cond.Holds (.lt 7 0) qF := by simp [Cond.holds_lt, hqF_7, hqF_0, n, hlt_nt]
      let b1 := qF.set 8 0
      let r0_st := b1.set 3 0
      have eBr : ExecWithin w (.branch (.lt 7 0) (.op (.bin .mul 8 1 15)) (.op (.const 8 0)))
          qF b1 3 := ⟨1 + 2, by decide, .branch_neg hc (Exec.const (fits_zero w))⟩
      have eZ : ExecWithin (B := .standard) w (.op (.const 3 0)) b1 r0_st 1 :=
        ExecWithin.const (fits_zero w)
      exact ⟨r0_st, (eBr.seq eZ).mono (by decide), rfl,
        by simp [r0_st, b1, hqF_0, n], by simp [r0_st, b1, hqF_1, m'],
        by simp [r0_st, b1, hqF_2, base, m'], by simp [r0_st],
        by simp [r0_st, b1, hqF_10], by simp [r0_st, b1, hqF_15, c0],
        by simp [r0_st, b1], fun hex ↦ absurd (huntouch_iff.mpr hex) hlt_nt⟩
  obtain ⟨r0_st, er0, hr0_m, hr0_0, hr0_1, hr0_2, hr0_3, hr0_10, hr0_15, hr0_le, hr0_un⟩ :=
    hInitBest
  have hChkOne : ∀ (rV : Fin 16) (v₀ : Fin n) (s : Data 16),
      (rV = 4 ∨ rV = 5 ∨ rV = 6) → s.regs rV = v₀.val →
      s.mem = qF.mem → s.regs 1 = m' → s.regs 2 = base → s.regs 10 = 1 → s.regs 15 = c0 →
      ∃ t : Data 16, ExecWithin w (chkOneVarCode rV) s t 11 ∧
        t.mem = qF.mem ∧
        t.regs 8 = max (s.regs 8) (Φ'.eval (unitAssign n v₀)) ∧
        ∀ r : Fin 16, r ≠ 8 → r ≠ 11 → r ≠ 12 → r ≠ 13 → t.regs r = s.regs r := by
    intro rV v₀ s hrV_in hrV_val hsm hs1 hs2 hs10 hs15
    have hrV_ne : rV ≠ 8 ∧ rV ≠ 11 ∧ rV ≠ 12 ∧ rV ≠ 13 := by
      rcases hrV_in with rfl | rfl | rfl <;> decide
    let addr := base + 2 * v₀.val
    let st := satTouch m' le_rfl v₀
    let tc := touchCnt m' le_rfl v₀
    have hst_m : qF.mem addr = st := (hqF_mv v₀).1
    have htc_m : qF.mem (addr + 1) = tc := (hqF_mv v₀).2
    have hcand_eq : st + (m' - tc) * c0 = Φ'.eval (unitAssign n v₀) := (hdecomp v₀).2.symm
    have hcand_le : Φ'.eval (unitAssign n v₀) ≤ m' := List.length_filter_le _ _
    have hc0_le : c0 ≤ 1 := by dsimp [c0]; split_ifs <;> omega
    let w1 := s.set 11 (2 * v₀.val)
    let w2 := w1.set 11 addr
    let w3 := w2.set 12 st
    let w4 := w3.set 13 (addr + 1)
    let w5 := w4.set 13 tc
    let w6 := w5.set 13 (m' - tc)
    let w7 := w6.set 13 ((m' - tc) * c0)
    let w8 := w7.set 12 (Φ'.eval (unitAssign n v₀))
    have ew1 := one_exec_bin (w := w) .add 11 rV rV s (2 * v₀.val)
      (by simp [hrV_val, BinOp.eval]; omega) (hbd _ (by have := v₀.isLt; dsimp [n, m'] at *; omega))
    have ew2 := one_exec_bin (w := w) .add 11 2 11 w1 addr
      (by simp [w1, hs2, BinOp.eval, addr])
      (hbd _ (by have := v₀.isLt; dsimp [addr, base, n, m'] at *; omega))
    have ew3 := one_exec_load (w := w) 12 11 w2 st (by simp [w2, w1, hsm, hst_m])
    have ew4 := one_exec_bin (w := w) .add 13 11 10 w3 (addr + 1)
      (by simp [w3, w2, w1, hs10, BinOp.eval])
      (hbd _ (by have := v₀.isLt; dsimp [addr, base, n, m'] at *; omega))
    have ew5 := one_exec_load (w := w) 13 13 w4 tc (by simp [w4, w3, w2, w1, hsm, htc_m])
    have ew6 := one_exec_bin (w := w) .sub 13 1 13 w5 (m' - tc)
      (by simp [w5, w4, w3, w2, w1, hs1, BinOp.eval]) (hbd _ (by dsimp [n, m']; omega))
    have hle_m : (m' - tc) * c0 ≤ m' := (Nat.mul_le_mul_left _ hc0_le).trans (by omega)
    have ew7 := one_exec_bin (w := w) .mul 13 13 15 w6 ((m' - tc) * c0)
      (by simp [w6, w5, w4, w3, w2, w1, hs15, BinOp.eval])
      (hbd _ (hle_m.trans (by dsimp [n, m']; omega)))
    have ew8 := one_exec_bin (w := w) .add 12 12 13 w7 (Φ'.eval (unitAssign n v₀))
      (by simp [w7, w6, w5, w4, w3, BinOp.eval, hcand_eq]) (hbd _ (by dsimp [n, m'] at *; omega))
    have hw8_8 : w8.regs 8 = s.regs 8 := by simp [w8, w7, w6, w5, w4, w3, w2, w1]
    have ew9_ex : ∃ t : Data 16,
        ExecWithin (B := .standard) w
          (.branch (.lt 8 12) (.op (.copy 8 12)) (.op (.copy 8 8))) w8 t 3 ∧
        t.mem = w8.mem ∧ t.regs 8 = max (s.regs 8) (Φ'.eval (unitAssign n v₀)) ∧
        ∀ r : Fin 16, r ≠ 8 → t.regs r = w8.regs r := by
      by_cases hlt_b : s.regs 8 < Φ'.eval (unitAssign n v₀)
      · have hc : Cond.Holds (.lt 8 12) w8 := by simp [Cond.holds_lt, hw8_8, w8, hlt_b]
        let t := w8.set 8 (w8.regs 12)
        refine ⟨t, ⟨1 + 1, by decide, .branch_pos hc Exec.copy⟩, rfl,
          by simp [t, w8, Nat.max_eq_right hlt_b.le],
          fun r hr ↦ by simp [t, Function.update_of_ne hr]⟩
      · have hc : ¬Cond.Holds (.lt 8 12) w8 := by simp [Cond.holds_lt, hw8_8, w8, hlt_b]
        let t := w8.set 8 (w8.regs 8)
        refine ⟨t, ⟨1 + 2, by decide, .branch_neg hc Exec.copy⟩, rfl,
          by simp [t, hw8_8, Nat.max_eq_left (Nat.le_of_not_lt hlt_b)],
          fun r hr ↦ by simp [t, Function.update_of_ne hr]⟩
    obtain ⟨t, ew9, ht_m, ht_8, ht_f⟩ := ew9_ex
    refine ⟨t, (ew1.seq (ew2.seq (ew3.seq (ew4.seq (ew5.seq (ew6.seq (ew7.seq
        (ew8.seq ew9)))))))).mono (by decide),
      ht_m.trans hsm, ht_8, fun r h8 h11 h12 h13 ↦ ?_⟩
    rw [ht_f r h8]
    simp [w8, w7, w6, w5, w4, w3, w2, w1, Function.update_of_ne h11,
      Function.update_of_ne h12, Function.update_of_ne h13]
  let P2 (q : ℕ) (s : Data 16) : Prop :=
    q ≤ m' ∧ s.mem = qF.mem ∧
    s.regs 0 = n ∧ s.regs 1 = m' ∧ s.regs 2 = base ∧ s.regs 3 = q ∧
    s.regs 10 = 1 ∧ s.regs 15 = c0 ∧
    s.regs 8 ≤ maxCSPVal 1 Φ' ∧
    ((∃ v : Fin n, touchCnt m' le_rfl v = 0) → m' * c0 ≤ s.regs 8) ∧
    ∀ (i : ℕ) (hi : i < q) (hi_m : i < m') (j : Fin 3),
      Φ'.eval (unitAssign n (small_cVar φ' (Φ'.constraints[i]'hi_m) j)) ≤ s.regs 8
  have hP2_init : P2 0 r0_st :=
    ⟨Nat.zero_le m', hr0_m, hr0_0, hr0_1, hr0_2, hr0_3, hr0_10, hr0_15, hr0_le, hr0_un,
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  have hP2_step : ∀ s : Data 16, P2 (s.regs 3) s → s.regs 3 < m' →
      ∃ z : Data 16,
        ExecWithin w
          (.seq
            (.seq (.op (.const 13 4)) <|
             .seq (.op (.bin .mul 11 13 3)) <|
             .seq (.op (.bin .add 11 11 13)) <|
             .seq (.op (.load 4 11)) <|
             .seq (.op (.bin .add 11 11 10)) <|
             .seq (.op (.load 5 11)) <|
             .seq (.op (.bin .add 11 11 10)) <|
             .op (.load 6 11)) <|
           .seq (chkOneVarCode 4) <|
           .seq (chkOneVarCode 5) <|
           .seq (chkOneVarCode 6) <|
           .op (.bin .add 3 3 10)) s z 45 ∧
        P2 (s.regs 3 + 1) z ∧ z.regs 3 = s.regs 3 + 1 := by
    intro s hs hq_lt
    set q := s.regs 3
    obtain ⟨_, hsm, hs0, hs1, hs2, _, hs10, hs15, hs8_le, hs8_un, hs8_prev⟩ := hs
    let cv := small_cVar φ' (Φ'.constraints[q]'hq_lt)
    obtain ⟨t0, et0, ht0_m, ht0_4, ht0_5, ht0_6, ht0_f⟩ := hload s q hq_lt hsm rfl hs10
    have ht0_8 : t0.regs 8 = s.regs 8 :=
      ht0_f 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨t1, et1, ht1_m, ht1_8, ht1_f⟩ := hChkOne 4 (cv 0) t0
      (Or.inl rfl) ht0_4 (ht0_m.trans hsm)
      ((ht0_f 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1)
      ((ht0_f 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2)
      ((ht0_f 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs10)
      ((ht0_f 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs15)
    obtain ⟨t2, et2, ht2_m, ht2_8, ht2_f⟩ := hChkOne 5 (cv 1) t1
      (Or.inr (Or.inl rfl))
      ((ht1_f 5 (by decide) (by decide) (by decide) (by decide)).trans ht0_5) ht1_m
      ((ht1_f 1 (by decide) (by decide) (by decide) (by decide)).trans
        ((ht0_f 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1))
      ((ht1_f 2 (by decide) (by decide) (by decide) (by decide)).trans
        ((ht0_f 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2))
      ((ht1_f 10 (by decide) (by decide) (by decide) (by decide)).trans
        ((ht0_f 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs10))
      ((ht1_f 15 (by decide) (by decide) (by decide) (by decide)).trans
        ((ht0_f 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs15))
    obtain ⟨t3, et3, ht3_m, ht3_8, ht3_f⟩ := hChkOne 6 (cv 2) t2
      (Or.inr (Or.inr rfl))
      ((ht2_f 6 (by decide) (by decide) (by decide) (by decide)).trans
        ((ht1_f 6 (by decide) (by decide) (by decide) (by decide)).trans ht0_6)) ht2_m
      ((ht2_f 1 (by decide) (by decide) (by decide) (by decide)).trans
        ((ht1_f 1 (by decide) (by decide) (by decide) (by decide)).trans
          ((ht0_f 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1)))
      ((ht2_f 2 (by decide) (by decide) (by decide) (by decide)).trans
        ((ht1_f 2 (by decide) (by decide) (by decide) (by decide)).trans
          ((ht0_f 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2)))
      ((ht2_f 10 (by decide) (by decide) (by decide) (by decide)).trans
        ((ht1_f 10 (by decide) (by decide) (by decide) (by decide)).trans
          ((ht0_f 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs10)))
      ((ht2_f 15 (by decide) (by decide) (by decide) (by decide)).trans
        ((ht1_f 15 (by decide) (by decide) (by decide) (by decide)).trans
          ((ht0_f 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs15)))
    have ht3_keep : ∀ r : Fin 16, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 8 → r ≠ 11 → r ≠ 12 → r ≠ 13 →
        t3.regs r = s.regs r := fun r h4 h5 h6 h8 h11 h12 h13 ↦
      (ht3_f r h8 h11 h12 h13).trans ((ht2_f r h8 h11 h12 h13).trans
        ((ht1_f r h8 h11 h12 h13).trans (ht0_f r h4 h5 h6 h11 h13)))
    let z := t3.set 3 (q + 1)
    have ez := one_exec_bin (w := w) .add 3 3 10 t3 (q + 1)
      (by rw [ht3_keep 3 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide),
              ht3_keep 10 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), hs10]; rfl)
      (hbd _ (by dsimp [n, m'] at *; omega))
    have hz8_eq : z.regs 8 = max (max (max (s.regs 8) (Φ'.eval (unitAssign n (cv 0))))
        (Φ'.eval (unitAssign n (cv 1)))) (Φ'.eval (unitAssign n (cv 2))) := by
      simp [z, ht3_8, ht2_8, ht1_8, ht0_8]
    have hunit_le : ∀ v : Fin n, Φ'.eval (unitAssign n v) ≤ maxCSPVal 1 Φ' := fun v ↦ by
      rw [maxCSPVal_one_eq_sup_unitAssign]
      exact Finset.le_sup (f := fun u : Fin n ↦ Φ'.eval (unitAssign n u)) (Finset.mem_univ v)
    refine ⟨z, (et0.seq (et1.seq (et2.seq (et3.seq ez)))).mono (by decide),
      ⟨Nat.succ_le_of_lt hq_lt, ht3_m,
        by simp [z, ht3_keep 0 (by decide) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide), hs0],
        by simp [z, ht3_keep 1 (by decide) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide), hs1],
        by simp [z, ht3_keep 2 (by decide) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide), hs2],
        by simp [z],
        by simp [z, ht3_keep 10 (by decide) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide), hs10],
        by simp [z, ht3_keep 15 (by decide) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide), hs15],
        by rw [hz8_eq]
           exact max_le (max_le (max_le hs8_le (hunit_le _)) (hunit_le _)) (hunit_le _),
        fun hex ↦ by rw [hz8_eq]; have := hs8_un hex; omega,
        fun i hi hi_m j ↦ ?_⟩,
      by simp [z]⟩
    rw [hz8_eq]
    by_cases hiq : i = q
    · subst hiq
      fin_cases j
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    · have hprev := hs8_prev i (by omega) hi_m j
      exact le_trans hprev
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  obtain ⟨yF, eyF, hyF_P2, hyF_q⟩ := ExecWithin.loop_count P2
    (fun s hs ↦ hs.2.2.2.1) hP2_step
    (by rw [hr0_3]; exact Nat.zero_le _) (hr0_3.symm ▸ hP2_init)
  have hyF_ans : yF.regs 8 = maxCSPVal 1 Φ' := by
    refine le_antisymm hyF_P2.2.2.2.2.2.2.2.2.1 ?_
    rw [maxCSPVal_one_eq_sup_unitAssign]
    refine Finset.sup_le fun v _ ↦ ?_
    by_cases htc0 : touchCnt m' le_rfl v = 0
    · have hst0 : satTouch m' le_rfl v = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have hx_t : x ∈ ((Finset.range m').attach).filter (fun y ↦
            touches y.1 (Finset.mem_range.mp y.2) v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).2.1⟩
        have : 0 < touchCnt m' le_rfl v := Finset.card_pos.mpr ⟨x, hx_t⟩
        omega
      have hcand_v : satTouch m' le_rfl v + (m' - touchCnt m' le_rfl v) * c0 =
          Φ'.eval (unitAssign n v) := (hdecomp v).2.symm
      have hv_ev : Φ'.eval (unitAssign n v) = m' * c0 := by
        rw [← hcand_v, hst0, htc0, Nat.sub_zero, Nat.zero_add]
      rw [hv_ev]
      exact hyF_P2.2.2.2.2.2.2.2.2.2.1 ⟨v, htc0⟩
    · obtain ⟨⟨i, hi⟩, hmem_f⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero htc0)
      have hi_m : i < m' := Finset.mem_range.mp hi
      have ht_i : touches i hi_m v := (Finset.mem_filter.mp hmem_f).2
      have hprev := hyF_P2.2.2.2.2.2.2.2.2.2.2
      rcases ht_i with hv0 | hv1 | hv2
      · rw [hv0]; exact hprev i hi_m hi_m 0
      · rw [hv1]; exact hprev i hi_m hi_m 1
      · rw [hv2]; exact hprev i hi_m hi_m 2
  exact ⟨yF, (er0.seq eyF).mono (by rw [hr0_3, Nat.sub_zero]), hyF_ans⟩

/-- Direct `O(m + 1)` Word-RAM solver for `k = 1` on any ternary constraint family
`[ConstraintPred.mk 3 φ']`, proving `MaxCSPInLinearPlusRate [ConstraintPred.mk 3 φ'] 1 γ` for every
`0 ≤ γ`. -/
theorem maxCSPInLinearPlusRate_one_ternary (φ' : (Fin 3 → Bool) → Bool) {γ : ℝ} (hγ : 0 ≤ γ) :
    MaxCSPInLinearPlusRate [ConstraintPred.mk 3 φ'] 1 γ := by
  let prog := (maxCSPOneCode φ').program 8
  let T_fn (Φ' : CSPInstance [ConstraintPred.mk 3 φ']) (_w : ℕ) : ℕ :=
    260 * (Φ'.constraints.length + 1)
  refine ⟨4, 16, prog, T_fn, 520, by decide, by decide, ?_, ?_⟩
  · refine Code.computesInTime_program (maxCSPOneCode φ') 8 fun Φ' w hw _ ↦ ?_
    let n := Φ'.n
    let m' := Φ'.constraints.length
    let c0 : ℕ := if φ' (fun _ ↦ false) then 1 else 0
    let base := 4 + 4 * m'
    let inp := encodeCSPInstance Φ'
    have hfit_top : Fits w (16 * (n + m' + 4)) := by
      have hsc : 3 ≤ Φ'.scale := Φ'.three_le_scale
      have hlt_pow : 16 * (n + m' + 4) < (Φ'.scale + 1) ^ 4 := by
        have hlt : n + m' + 4 < Φ'.scale + 1 := by
          rw [CSPInstance.scale_eq]; dsimp [n, m']; omega
        calc 16 * (n + m' + 4) < 16 * (Φ'.scale + 1) :=
              Nat.mul_lt_mul_of_pos_left hlt (by decide)
          _ ≤ (Φ'.scale + 1) ^ 3 * (Φ'.scale + 1) :=
              Nat.mul_le_mul_right _ (by
                calc 16 = 4 * 4 := rfl
                  _ ≤ (Φ'.scale + 1) * (Φ'.scale + 1) := Nat.mul_le_mul (by omega) (by omega)
                  _ ≤ (Φ'.scale + 1) ^ 3 := by
                      have : 1 ≤ Φ'.scale + 1 := by omega
                      calc (Φ'.scale + 1) * (Φ'.scale + 1) = (Φ'.scale + 1) ^ 2 * 1 := by ring
                        _ ≤ (Φ'.scale + 1) ^ 2 * (Φ'.scale + 1) := Nat.mul_le_mul_left _ this
                        _ = (Φ'.scale + 1) ^ 3 := by ring)
          _ = (Φ'.scale + 1) ^ 4 := by ring
      exact (fits_of_lt_pow (k := 4) (n := Φ'.scale) hlt_pow).mono hw
    have hbd : ∀ v ≤ 16 * (n + m' + 4), Fits w v := fun _ hv ↦ hfit_top.of_le hv
    have hf1 : Fits w 1 := hbd 1 (by omega)
    have hf2 : Fits w 2 := hbd 2 (by omega)
    have hf4 : Fits w 4 := hbd 4 (by omega)
    have hf8 : Fits w 8 := hbd 8 (by omega)
    have hfC0 : Fits w c0 := hbd c0 (by dsimp [c0]; split_ifs <;> omega)
    let x0 : Data 16 := .init inp
    have hx0_m1 : x0.mem 1 = n := init_mem_encodeCSPInstance_one Φ'
    have hx0_m2 : x0.mem 2 = m' := init_mem_encodeCSPInstance_two Φ'
    have hx0_zero : ∀ a, base ≤ a → x0.mem a = 0 := fun a ha ↦ by
      have hlen_le := length_encodeCSPInstance_le Φ'
      have hfam : familyMaxArity [ConstraintPred.mk 3 φ'] = 3 := rfl
      rw [hfam] at hlen_le
      cases a with
      | zero => omega
      | succ idx =>
        simp only [x0, Data.init_mem_succ, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by dsimp only [inp, base, m'] at ha hlen_le ⊢; omega)]
        rfl
    have hget_var : ∀ (q : ℕ) (hq : q < m') (j : Fin 3),
        x0.mem (4 * q + 4 + j.val) = (small_cVar φ' (Φ'.constraints[q]'hq) j).val :=
      fun q hq j ↦ by
        dsimp only [x0]
        rw [show 4 * q + 4 + j.val = (3 + 4 * q + j.val) + 1 from by omega,
          Data.init_mem_succ, List.getD_eq_getElem?_getD]
        have hflat : (Φ'.constraints.flatMap fun c ↦
            c.predIdx.val :: List.ofFn (fun i : Fin (([ConstraintPred.mk 3 φ'])[c.predIdx].arity) ↦
              (c.vars i).val))[4 * q + 1 + j.val]? =
            some (small_cVar φ' (Φ'.constraints[q]'hq) j).val := by
          have hsplit : Φ'.constraints =
              Φ'.constraints.take q ++ (Φ'.constraints[q]'hq) :: Φ'.constraints.drop (q + 1) := by
            conv_lhs => rw [← List.take_append_drop q Φ'.constraints]
            rw [List.drop_eq_getElem_cons hq]
          have hconst : ∀ c : CSPConstraint [ConstraintPred.mk 3 φ'] n,
              (c.predIdx.val :: List.ofFn (fun i ↦ (c.vars i).val)).length = 4 := fun c ↦ by
            rcases c with ⟨⟨idx, hidx⟩, _⟩
            have h0 : idx = 0 := Nat.lt_one_iff.mp hidx
            subst h0; rfl
          have htake_len : ((Φ'.constraints.take q).flatMap fun c ↦
              c.predIdx.val :: List.ofFn (fun i ↦ (c.vars i).val)).length = 4 * q := by
            rw [List.length_flatMap,
              List.map_congr_left (g := fun _ ↦ 4) (fun c _ ↦ hconst c),
              List.map_const', List.sum_replicate, List.length_take,
              Nat.min_eq_left hq.le, smul_eq_mul, Nat.mul_comm]
          conv_lhs => rw [hsplit]
          rw [List.flatMap_append, List.flatMap_cons,
            List.getElem?_append_right (by rw [htake_len]; omega), htake_len,
            show 4 * q + 1 + j.val - 4 * q = j.val + 1 from by omega,
            List.getElem?_append_left (by rw [hconst]; have := j.isLt; omega)]
          simp only [List.getElem?_cons_succ, List.getElem?_ofFn]
          have hj_ar : j.val <
              (([ConstraintPred.mk 3 φ'])[(Φ'.constraints[q]'hq).predIdx]).arity := by
            rw [small_cArEq]; exact j.isLt
          rw [dite_eq_left hj_ar]
          exact congrArg (fun idx ↦ some ((Φ'.constraints[q]'hq).vars idx).val) (Fin.ext rfl)
        dsimp only [inp]; rw [encodeCSPInstance_eq]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil,
          show 3 + 4 * q + j.val - 2 = 4 * q + 1 + j.val from by omega, hflat, Option.getD_some]
    -- 5-step header load (`x0` → `s5`):
    obtain ⟨s5, ePre5, hs5_m, hs5_0, hs5_1, hs5_10, hs5_14⟩ :
        ∃ s5 : Data 16,
          ExecWithin w
            (.seq (.op (.const 10 1)) <|
             .seq (.op (.load 0 10)) <|
             .seq (.op (.const 13 2)) <|
             .seq (.op (.load 1 13)) <|
             .op (.const 14 0)) x0 s5 5 ∧
          s5.mem = x0.mem ∧ s5.regs 0 = n ∧ s5.regs 1 = m' ∧
          s5.regs 10 = 1 ∧ s5.regs 14 = 0 := by
      let s1 := x0.set 10 1
      let s2 := s1.set 0 n
      let s3 := s2.set 13 2
      let s4 := s3.set 1 m'
      let s5 := s4.set 14 0
      have e1 : ExecWithin (B := .standard) w (.op (.const 10 1)) x0 s1 1 := ExecWithin.const hf1
      have e2 := one_exec_load (w := w) 0 10 s1 n (by simp [s1, hx0_m1])
      have e3 : ExecWithin (B := .standard) w (.op (.const 13 2)) s2 s3 1 := ExecWithin.const hf2
      have e4 := one_exec_load (w := w) 1 13 s3 m' (by simp [s3, s2, s1, hx0_m2])
      have e5 : ExecWithin (B := .standard) w (.op (.const 14 0)) s4 s5 1 :=
        ExecWithin.const (fits_zero w)
      exact ⟨s5, (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by decide),
        rfl, by simp [s5, s4, s3, s2], by simp [s5, s4], by simp [s5, s4, s3, s2, s1],
        by simp [s5]⟩
    by_cases hn0 : n = 0
    · have hc_eq0 : Cond.Holds (.eq 0 14) s5 := by simp [Cond.holds_eq, hs5_0, hs5_14, hn0]
      let yF := s5.set 8 0
      obtain ⟨np, hnp, ep⟩ := ePre5
      have eFull : Exec w (maxCSPOneCode φ') x0 yF (np + (1 + 1)) :=
        ep.seq (.branch_pos hc_eq0 (Exec.const (fits_zero w)))
      have hval0 : maxCSPVal 1 Φ' = 0 :=
        (maxCSPVal_and_minCSPVal_eq_zero_of_lt Φ' (by dsimp [n] at hn0; omega)).1
      exact ⟨yF, ⟨np + 2, by dsimp [T_fn]; omega, eFull⟩, by simp [yF, hval0]⟩
    · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hc_neq0 : ¬Cond.Holds (.eq 0 14) s5 := by simp [Cond.holds_eq, hs5_0, hs5_14, hn0]
      -- Setup `posBranch` (`s5` → `p6`, 6 instructions):
      obtain ⟨p6, ep6, hp6_m, hp6_0, hp6_1, hp6_2, hp6_3, hp6_7, hp6_10, hp6_15⟩ :
          ∃ p6 : Data 16,
            ExecWithin w
              (.seq (.op (.const 13 4)) <|
               .seq (.op (.bin .mul 2 13 1)) <|
               .seq (.op (.bin .add 2 2 13)) <|
               .seq (.op (.const 7 0)) <|
               .seq (.op (.const 15 c0)) <|
               .op (.const 3 0)) s5 p6 6 ∧
            p6.mem = x0.mem ∧ p6.regs 0 = n ∧ p6.regs 1 = m' ∧ p6.regs 2 = base ∧
            p6.regs 3 = 0 ∧ p6.regs 7 = 0 ∧ p6.regs 10 = 1 ∧ p6.regs 15 = c0 := by
        let p1 := s5.set 13 4
        let p2 := p1.set 2 (4 * m')
        let p3 := p2.set 2 base
        let p4 := p3.set 7 0
        let p5 := p4.set 15 c0
        let p6 := p5.set 3 0
        have e1 : ExecWithin (B := .standard) w (.op (.const 13 4)) s5 p1 1 := ExecWithin.const hf4
        have e2 := one_exec_bin (w := w) .mul 2 13 1 p1 (4 * m')
          (by simp [p1, hs5_1, BinOp.eval]) (hbd _ (by omega))
        have e3 := one_exec_bin (w := w) .add 2 2 13 p2 base
          (by simp [p2, p1, BinOp.eval, base]; omega) (hbd _ (by dsimp [base]; omega))
        have e4 : ExecWithin (B := .standard) w (.op (.const 7 0)) p3 p4 1 :=
          ExecWithin.const (fits_zero w)
        have e5 : ExecWithin (B := .standard) w (.op (.const 15 c0)) p4 p5 1 :=
          ExecWithin.const hfC0
        have e6 : ExecWithin (B := .standard) w (.op (.const 3 0)) p5 p6 1 :=
          ExecWithin.const (fits_zero w)
        exact ⟨p6, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))).mono (by decide),
          hs5_m, by simp [p6, p5, p4, p3, p2, p1, hs5_0],
          by simp [p6, p5, p4, p3, p2, p1, hs5_1],
          by simp [p6, p5, p4, p3], by simp [p6], by simp [p6, p5, p4],
          by simp [p6, p5, p4, p3, p2, p1, hs5_10], by simp [p6, p5]⟩
      -- Prefix touch/satisfaction functions:
      let touches := ternaryTouches φ' Φ'
      let touchCnt := ternaryTouchCnt φ' Φ'
      let satTouch := ternarySatTouch φ' Φ'
      let numTouched (q : ℕ) (hq : q ≤ m') : ℕ :=
        (Finset.univ.filter fun v : Fin n ↦ 0 < touchCnt q hq v).card
      have htc_step : ∀ (q : ℕ) (hq : q < m') (v : Fin n),
          touchCnt (q + 1) (Nat.succ_le_of_lt hq) v =
            touchCnt q hq.le v + (if touches q hq v then 1 else 0) := fun q hq v ↦ by
        dsimp only [touchCnt, ternaryTouchCnt]
        let S0 := ((Finset.range q).attach).filter fun x ↦
          touches x.1 (lt_of_lt_of_le (Finset.mem_range.mp x.2) hq.le) v
        let S1 := ((Finset.range (q + 1)).attach).filter fun x ↦
          touches x.1 (lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.succ_le_of_lt hq)) v
        let emb : {x // x ∈ Finset.range q} ↪ {x // x ∈ Finset.range (q + 1)} :=
          ⟨fun x ↦ ⟨x.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp x.2))⟩,
           fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        let top : {x // x ∈ Finset.range (q + 1)} :=
          ⟨q, Finset.mem_range.mpr (Nat.lt_succ_self q)⟩
        have hnot : top ∉ S0.map emb := by
          intro hmem
          obtain ⟨⟨j, hj⟩, _, hEq⟩ := Finset.mem_map.mp hmem
          exact Nat.ne_of_lt (Finset.mem_range.mp hj) (congrArg Subtype.val hEq)
        by_cases ht : touches q hq v
        · have hEq : S1 = insert top (S0.map emb) := by
            ext ⟨j, hj⟩
            simp only [S1, S0, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
              Finset.mem_map]
            by_cases hjeq : j = q
            · subst hjeq; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ht⟩
            · have hj_lt : j < q := by have := Finset.mem_range.mp hj; omega
              refine ⟨fun h ↦ Or.inr ⟨⟨j, Finset.mem_range.mpr hj_lt⟩, h, rfl⟩, ?_⟩
              rintro (hEq | ⟨⟨j', _⟩, h1, hEq⟩)
              · exact absurd (congrArg Subtype.val hEq) hjeq
              · have hv : j' = j := congrArg Subtype.val hEq
                subst hv; exact h1
          change S1.card = S0.card + _
          rw [hEq, Finset.card_insert_of_notMem hnot, Finset.card_map, ite_eq_left ht]
        · have hEq : S1 = S0.map emb := by
            ext ⟨j, hj⟩
            simp only [S1, S0, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_map]
            by_cases hjeq : j = q
            · subst hjeq
              refine ⟨fun h ↦ absurd h ht, ?_⟩
              rintro ⟨⟨j', hj'⟩, _, hEq⟩
              exact False.elim (Nat.ne_of_lt (Finset.mem_range.mp hj') (congrArg Subtype.val hEq))
            · have hj_lt : j < q := by have := Finset.mem_range.mp hj; omega
              refine ⟨fun h ↦ ⟨⟨j, Finset.mem_range.mpr hj_lt⟩, h, rfl⟩, ?_⟩
              rintro ⟨⟨j', _⟩, h1, hEq⟩
              have hv : j' = j := congrArg Subtype.val hEq
              subst hv; exact h1
          change S1.card = S0.card + _
          rw [hEq, Finset.card_map, ite_eq_right ht, Nat.add_zero]
      have hst_step : ∀ (q : ℕ) (hq : q < m') (v : Fin n),
          satTouch (q + 1) (Nat.succ_le_of_lt hq) v =
            satTouch q hq.le v +
              (if touches q hq v ∧
                  φ' (unitAssign n v ∘ small_cVar φ' (Φ'.constraints[q]'hq)) = true
               then 1 else 0) := fun q hq v ↦ by
        dsimp only [satTouch, ternarySatTouch]
        let S0 := ((Finset.range q).attach).filter fun x ↦
          let hi := lt_of_lt_of_le (Finset.mem_range.mp x.2) hq.le
          touches x.1 hi v ∧ φ' (unitAssign n v ∘ small_cVar φ' (Φ'.constraints[x.1]'hi)) = true
        let S1 := ((Finset.range (q + 1)).attach).filter fun x ↦
          let hi := lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.succ_le_of_lt hq)
          touches x.1 hi v ∧ φ' (unitAssign n v ∘ small_cVar φ' (Φ'.constraints[x.1]'hi)) = true
        let emb : {x // x ∈ Finset.range q} ↪ {x // x ∈ Finset.range (q + 1)} :=
          ⟨fun x ↦ ⟨x.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp x.2))⟩,
           fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        let top : {x // x ∈ Finset.range (q + 1)} :=
          ⟨q, Finset.mem_range.mpr (Nat.lt_succ_self q)⟩
        have hnot : top ∉ S0.map emb := by
          intro hmem
          obtain ⟨⟨j, hj⟩, _, hEq⟩ := Finset.mem_map.mp hmem
          exact Nat.ne_of_lt (Finset.mem_range.mp hj) (congrArg Subtype.val hEq)
        by_cases ht : touches q hq v ∧
            φ' (unitAssign n v ∘ small_cVar φ' (Φ'.constraints[q]'hq)) = true
        · have hEq : S1 = insert top (S0.map emb) := by
            ext ⟨j, hj⟩
            simp only [S1, S0, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
              Finset.mem_map]
            by_cases hjeq : j = q
            · subst hjeq; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ht⟩
            · have hj_lt : j < q := by have := Finset.mem_range.mp hj; omega
              refine ⟨fun h ↦ Or.inr ⟨⟨j, Finset.mem_range.mpr hj_lt⟩, h, rfl⟩, ?_⟩
              rintro (hEq | ⟨⟨j', _⟩, h1, hEq⟩)
              · exact absurd (congrArg Subtype.val hEq) hjeq
              · have hv : j' = j := congrArg Subtype.val hEq
                subst hv; exact h1
          change S1.card = S0.card + _
          rw [hEq, Finset.card_insert_of_notMem hnot, Finset.card_map, ite_eq_left ht]
        · have hEq : S1 = S0.map emb := by
            ext ⟨j, hj⟩
            simp only [S1, S0, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_map]
            by_cases hjeq : j = q
            · subst hjeq
              refine ⟨fun h ↦ absurd h ht, ?_⟩
              rintro ⟨⟨j', hj'⟩, _, hEq⟩
              exact False.elim (Nat.ne_of_lt (Finset.mem_range.mp hj') (congrArg Subtype.val hEq))
            · have hj_lt : j < q := by have := Finset.mem_range.mp hj; omega
              refine ⟨fun h ↦ ⟨⟨j, Finset.mem_range.mpr hj_lt⟩, h, rfl⟩, ?_⟩
              rintro ⟨⟨j', _⟩, h1, hEq⟩
              have hv : j' = j := congrArg Subtype.val hEq
              subst hv; exact h1
          change S1.card = S0.card + _
          rw [hEq, Finset.card_map, ite_eq_right ht, Nat.add_zero]
      -- Helper executing `loadVars` (`8` instructions):
      have hExecLoadVars : ∀ (s : Data 16) (q : ℕ) (hq : q < m'),
          (∀ a < base, s.mem a = x0.mem a) → s.regs 3 = q → s.regs 10 = 1 →
          ∃ t : Data 16,
            ExecWithin w
              (.seq (.op (.const 13 4)) <|
               .seq (.op (.bin .mul 11 13 3)) <|
               .seq (.op (.bin .add 11 11 13)) <|
               .seq (.op (.load 4 11)) <|
               .seq (.op (.bin .add 11 11 10)) <|
               .seq (.op (.load 5 11)) <|
               .seq (.op (.bin .add 11 11 10)) <|
               .op (.load 6 11)) s t 8 ∧
            t.mem = s.mem ∧
            t.regs 4 = (small_cVar φ' (Φ'.constraints[q]'hq) 0).val ∧
            t.regs 5 = (small_cVar φ' (Φ'.constraints[q]'hq) 1).val ∧
            t.regs 6 = (small_cVar φ' (Φ'.constraints[q]'hq) 2).val ∧
            ∀ r : Fin 16, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 11 → r ≠ 13 → t.regs r = s.regs r := by
        intro s q hq hsm hr3 hr10
        let c := Φ'.constraints[q]'hq
        let cv := small_cVar φ' c
        let u1 := s.set 13 4
        let u2 := u1.set 11 (4 * q)
        let u3 := u2.set 11 (4 * q + 4)
        let u4 := u3.set 4 (cv 0).val
        let u5 := u4.set 11 (4 * q + 5)
        let u6 := u5.set 5 (cv 1).val
        let u7 := u6.set 11 (4 * q + 6)
        let u8 := u7.set 6 (cv 2).val
        have eu1 : ExecWithin (B := .standard) w (.op (.const 13 4)) s u1 1 := ExecWithin.const hf4
        have eu2 := one_exec_bin (w := w) .mul 11 13 3 u1 (4 * q)
          (by simp [u1, hr3, BinOp.eval]) (hbd _ (by omega))
        have eu3 := one_exec_bin (w := w) .add 11 11 13 u2 (4 * q + 4)
          (by simp [u2, u1, BinOp.eval]) (hbd _ (by omega))
        have eu4 := one_exec_load (w := w) 4 11 u3 (cv 0).val (by
          simp only [u3, u2, u1, Data.set_mem, Data.set_regs, Function.update_self]
          rw [hsm _ (by dsimp [base]; omega)]; exact hget_var q hq 0)
        have eu5 := one_exec_bin (w := w) .add 11 11 10 u4 (4 * q + 5)
          (by simp [u4, u3, u2, u1, hr10, BinOp.eval]) (hbd _ (by omega))
        have eu6 := one_exec_load (w := w) 5 11 u5 (cv 1).val (by
          simp only [u5, u4, u3, u2, u1, Data.set_mem, Data.set_regs, Function.update_self]
          rw [hsm _ (by dsimp [base]; omega)]
          exact hget_var q hq 1)
        have eu7 := one_exec_bin (w := w) .add 11 11 10 u6 (4 * q + 6)
          (by simp [u6, u5, u4, u3, u2, u1, hr10, BinOp.eval]) (hbd _ (by omega))
        have eu8 := one_exec_load (w := w) 6 11 u7 (cv 2).val (by
          simp only [u7, u6, u5, u4, u3, u2, u1, Data.set_mem, Data.set_regs,
            Function.update_self]
          rw [hsm _ (by dsimp [base]; omega)]
          exact hget_var q hq 2)
        refine ⟨u8, (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq (eu7.seq eu8))))))).mono
            (by decide),
          rfl, by simp [u8, u7, u6, u5, u4, cv, c], by simp [u8, u7, u6, cv, c],
          by simp [u8, cv, c],
          fun r h4 h5 h6 h11 h13 ↦ ?_⟩
        simp [u8, u7, u6, u5, u4, u3, u2, u1, Function.update_of_ne h4, Function.update_of_ne h5,
          Function.update_of_ne h6, Function.update_of_ne h11, Function.update_of_ne h13]
      -- Step invariant within constraint `q` for `processed ⊆ Fin n`:
      let StepMemInv (q : ℕ) (hq : q < m') (proc : Finset (Fin n)) (s : Data 16) : Prop :=
        (∀ u ∈ proc, touches q hq u) ∧
        s.regs 0 = n ∧ s.regs 1 = m' ∧ s.regs 2 = base ∧ s.regs 3 = q ∧
        s.regs 4 = (small_cVar φ' (Φ'.constraints[q]'hq) 0).val ∧
        s.regs 5 = (small_cVar φ' (Φ'.constraints[q]'hq) 1).val ∧
        s.regs 6 = (small_cVar φ' (Φ'.constraints[q]'hq) 2).val ∧
        s.regs 7 = #(Finset.univ.filter fun v : Fin n ↦
          0 < (if v ∈ proc then touchCnt (q + 1) (Nat.succ_le_of_lt hq) v
               else touchCnt q hq.le v)) ∧
        s.regs 10 = 1 ∧ s.regs 15 = c0 ∧
        (∀ a < base, s.mem a = x0.mem a) ∧
        (∀ v : Fin n,
          s.mem (base + 2 * v.val) =
            (if v ∈ proc then satTouch (q + 1) (Nat.succ_le_of_lt hq) v else satTouch q hq.le v) ∧
          s.mem (base + 2 * v.val + 1) =
            (if v ∈ proc then touchCnt (q + 1) (Nat.succ_le_of_lt hq) v else touchCnt q hq.le v))
      have hUpdOne : ∀ (q : ℕ) (hq : q < m') (proc : Finset (Fin n)) (rV : Fin 16)
          (v₀ : Fin n) (s : Data 16),
          (rV = 4 ∨ rV = 5 ∨ rV = 6) →
          s.regs rV = v₀.val → touches q hq v₀ → v₀ ∉ proc →
          StepMemInv q hq proc s →
          ∃ t : Data 16, ExecWithin w (updOneVarCode φ' rV) s t 60 ∧
            StepMemInv q hq (insert v₀ proc) t := by
        intro q hq proc rV v₀ s hrV_in hrV_val hv₀_touch hv₀_not hInv
        classical
        obtain ⟨hproc_t, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs10, hs15, hsm_pre, hsm_v⟩ :=
          hInv
        let cv := small_cVar φ' (Φ'.constraints[q]'hq)
        have hrV_ne : rV ≠ 7 ∧ rV ≠ 10 ∧ rV ≠ 11 ∧ rV ≠ 12 ∧ rV ≠ 13 ∧ rV ≠ 14 := by
          rcases hrV_in with rfl | rfl | rfl <;> decide
        let addr := base + 2 * v₀.val
        have haddr_le : addr + 1 ≤ 16 * (n + m' + 4) := by
          have := v₀.isLt; dsimp [addr, base]; omega
        let tc0 := touchCnt q hq.le v₀
        let st0 := satTouch q hq.le v₀
        have htc0_le : tc0 ≤ q := (Finset.card_filter_le _ _).trans (by simp)
        have hst0_le : st0 ≤ q := (Finset.card_filter_le _ _).trans (by simp)
        have hmem_st0 : s.mem addr = st0 := by
          simpa [addr, hv₀_not] using (hsm_v v₀).1
        have hmem_tc0 : s.mem (addr + 1) = tc0 := by
          simpa [addr, hv₀_not] using (hsm_v v₀).2
        -- First 5 instructions (`s` → `u5`):
        let u1 := s.set 11 (2 * v₀.val)
        let u2 := u1.set 11 addr
        let u3 := u2.set 13 (addr + 1)
        let u4 := u3.set 12 tc0
        let u5 := u4.set 14 0
        have eu1 := one_exec_bin (w := w) .add 11 rV rV s (2 * v₀.val)
          (by simp [hrV_val, BinOp.eval]; omega) (hbd _ (by omega))
        have eu2 := one_exec_bin (w := w) .add 11 2 11 u1 addr
          (by simp [u1, hs2, BinOp.eval, addr]) (hbd _ (by omega))
        have eu3 := one_exec_bin (w := w) .add 13 11 10 u2 (addr + 1)
          (by simp [u2, u1, hs10, BinOp.eval]) (hbd _ (by omega))
        have eu4 := one_exec_load (w := w) 12 13 u3 tc0 (by simp [u3, u2, u1, hmem_tc0])
        have eu5 : ExecWithin (B := .standard) w (.op (.const 14 0)) u4 u5 1 :=
          ExecWithin.const (fits_zero w)
        -- Branch on `tc0 == 0` (`u5` → `u6`, 3 steps):
        let newNum := s.regs 7 + (if tc0 = 0 then 1 else 0)
        have hnt_le : s.regs 7 ≤ n := by
          rw [hs7]; exact (Finset.card_filter_le _ _).trans (by simp)
        have eu6_ex : ∃ u6 : Data 16,
            ExecWithin w (.branch (.eq 12 14) (.op (.bin .add 7 7 10)) (.op (.copy 7 7))) u5 u6 3 ∧
            u6.mem = s.mem ∧ u6.regs 7 = newNum ∧
            ∀ r : Fin 16, r ≠ 7 → u6.regs r = u5.regs r := by
          by_cases htc_z : tc0 = 0
          · have hc : Cond.Holds (.eq 12 14) u5 := by simp [Cond.holds_eq, u5, u4, htc_z]
            let u6 := u5.set 7 (s.regs 7 + 1)
            have eAdd := one_step_bin (w := w) .add 7 7 10 u5 (s.regs 7 + 1)
              (by simp [u5, u4, u3, u2, u1, hs10, BinOp.eval]) (hbd _ (by omega))
            refine ⟨u6, ⟨1 + 1, by decide, .branch_pos hc eAdd⟩, rfl,
              by simp [u6, newNum, htc_z], fun r hr ↦ by simp [u6, Function.update_of_ne hr]⟩
          · have hc : ¬Cond.Holds (.eq 12 14) u5 := by simp [Cond.holds_eq, u5, u4, htc_z]
            let u6 := u5.set 7 (u5.regs 7)
            refine ⟨u6, ⟨1 + 2, by decide, .branch_neg hc Exec.copy⟩, rfl,
              by simp [u6, u5, u4, u3, u2, u1, newNum, htc_z],
              fun r hr ↦ by simp [u6, Function.update_of_ne hr]⟩
        obtain ⟨u6, eu6, hu6_m, hu6_7, hu6_f⟩ := eu6_ex
        -- Store `tc0 + 1` to `addr + 1` (`u6` → `u8`, 2 steps):
        let u7 := u6.set 12 (tc0 + 1)
        let u8 := u7.write (addr + 1) (tc0 + 1)
        have eu7 := one_exec_bin (w := w) .add 12 12 10 u6 (tc0 + 1)
          (by rw [hu6_f 12 (by decide), hu6_f 10 (by decide)]
              simp [u5, u4, u3, u2, u1, hs10, BinOp.eval])
          (hbd _ (by omega))
        have eu8 : ExecWithin (B := .standard) w (.op (.store 13 12)) u7 u8 1 := by
          have h13 : u7.regs 13 = addr + 1 := by
            simp [u7, hu6_f 13 (by decide), u5, u4, u3]
          have h12 : u7.regs 12 = tc0 + 1 := by simp [u7]
          change ExecWithin w (.op (.store 13 12)) u7 (u7.write (addr + 1) (tc0 + 1)) 1
          rw [← h13, ← h12]; exact ExecWithin.store
        -- Build 3-bit mask (`u8` → `u13`, ≤ 11 steps):
        let b0 : ℕ := if cv 0 = v₀ then 1 else 0
        let b1 : ℕ := if cv 1 = v₀ then 2 else 0
        let b2 : ℕ := if cv 2 = v₀ then 4 else 0
        let maskVal := b0 + b1 + b2
        have hmask_lt : maskVal < 8 := by dsimp [maskVal, b0, b1, b2]; split_ifs <;> omega
        have hu8_keep : ∀ r : Fin 16, r ≠ 7 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 →
            u8.regs r = s.regs r := fun r h7 h11 h12 h13 h14 ↦ by
          simp only [u8, Data.write_regs, u7, Data.set_regs, Function.update_of_ne h12, hu6_f r h7]
          simp [u5, u4, u3, u2, u1, Function.update_of_ne h11, Function.update_of_ne h12,
            Function.update_of_ne h13, Function.update_of_ne h14]
        have hu8_14 : u8.regs 14 = 0 := by simp [u8, u7, hu6_f 14 (by decide), u5]
        have hBitStep : ∀ (rX : Fin 16) (xVar : Fin n) (wt : ℕ) (rAdd : Fin 16) (st : Data 16),
            st.regs rX = xVar.val → st.regs rV = v₀.val → st.regs rAdd = wt →
            st.regs 14 + wt < 8 →
            ∃ st' : Data 16,
              ExecWithin w (.branch (.eq rX rV) (.op (.bin .add 14 14 rAdd)) (.op (.copy 14 14)))
                st st' 3 ∧ st'.mem = st.mem ∧
              st'.regs 14 = st.regs 14 + (if xVar = v₀ then wt else 0) ∧
              ∀ r : Fin 16, r ≠ 14 → st'.regs r = st.regs r := by
          intro rX xVar wt rAdd st hrx hrv hradd _
          by_cases heq_v : xVar = v₀
          · have hc : Cond.Holds (.eq rX rV) st := by simp [Cond.holds_eq, hrx, hrv, heq_v]
            let st' := st.set 14 (st.regs 14 + wt)
            have eA := one_step_bin (w := w) .add 14 14 rAdd st (st.regs 14 + wt)
              (by simp [BinOp.eval, hradd]) (hbd _ (by omega))
            exact ⟨st', ⟨1 + 1, by decide, .branch_pos hc eA⟩, rfl,
              by simp [st', heq_v], fun r hr ↦ by simp [st', Function.update_of_ne hr]⟩
          · have hval_ne : xVar.val ≠ v₀.val := fun e ↦ heq_v (Fin.ext e)
            have hc : ¬Cond.Holds (.eq rX rV) st := by simp [Cond.holds_eq, hrx, hrv, hval_ne]
            let st' := st.set 14 (st.regs 14)
            exact ⟨st', ⟨1 + 2, by decide, .branch_neg hc Exec.copy⟩, rfl,
              by simp [st', heq_v], fun r hr ↦ by simp [st', Function.update_of_ne hr]⟩
        obtain ⟨u9, eu9, hu9_m, hu9_14, hu9_f⟩ := hBitStep 4 (cv 0) 1 10 u8
          ((hu8_keep 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4)
          ((hu8_keep rV hrV_ne.1 hrV_ne.2.2.1 hrV_ne.2.2.2.1 hrV_ne.2.2.2.2.1
            hrV_ne.2.2.2.2.2).trans hrV_val)
          ((hu8_keep 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs10)
          (by rw [hu8_14]; decide)
        rw [hu8_14, Nat.zero_add] at hu9_14
        let u10 := u9.set 13 2
        have eu10 : ExecWithin (B := .standard) w (.op (.const 13 2)) u9 u10 1 :=
          ExecWithin.const hf2
        obtain ⟨u11, eu11, hu11_m, hu11_14, hu11_f⟩ := hBitStep 5 (cv 1) 2 13 u10
          ((hu9_f 5 (by decide)).trans
            ((hu8_keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5))
          (by simp [u10, Function.update_of_ne hrV_ne.2.2.2.2.1, hu9_f rV hrV_ne.2.2.2.2.2,
                hu8_keep rV hrV_ne.1 hrV_ne.2.2.1 hrV_ne.2.2.2.1 hrV_ne.2.2.2.2.1
                  hrV_ne.2.2.2.2.2, hrV_val])
          (by simp [u10]) (by simp [u10, hu9_14]; split_ifs <;> omega)
        let u12 := u11.set 13 4
        have eu12 : ExecWithin (B := .standard) w (.op (.const 13 4)) u11 u12 1 :=
          ExecWithin.const hf4
        obtain ⟨u13, eu13, hu13_m, hu13_14, hu13_f⟩ := hBitStep 6 (cv 2) 4 13 u12
          ((hu11_f 6 (by decide)).trans ((hu9_f 6 (by decide)).trans
            ((hu8_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs6)))
          (by simp [u12, Function.update_of_ne hrV_ne.2.2.2.2.1, hu11_f rV hrV_ne.2.2.2.2.2,
                u10, hu9_f rV hrV_ne.2.2.2.2.2,
                hu8_keep rV hrV_ne.1 hrV_ne.2.2.1 hrV_ne.2.2.2.1 hrV_ne.2.2.2.2.1
                  hrV_ne.2.2.2.2.2, hrV_val])
          (by simp [u12]) (by simp [u12, hu11_14, u10, hu9_14]; split_ifs <;> omega)
        have hu13_mask : u13.regs 14 = maskVal := by
          simp [hu13_14, u12, hu11_14, u10, hu9_14, maskVal, b0, b1, b2]
        obtain ⟨u14, eu14, hu14_m, hu14_12, hu14_f⟩ :=
          exec_finLookupCode (w := w) 14 12 13 (evalThreeBitMask φ') 8 u13
            (by decide) (by decide) (by decide) (by rw [hu13_mask]; exact hmask_lt) hf8
            (fun j _ ↦ by dsimp [evalThreeBitMask]; split_ifs <;> [exact hf1; exact fits_zero w])
        rw [hu13_mask] at hu14_12
        have heval_mask : evalThreeBitMask φ' maskVal =
            if φ' (unitAssign n v₀ ∘ cv) = true then 1 else 0 := by
          dsimp only [evalThreeBitMask, maskVal]
          have h0 : (b0 + b1 + b2) % 2 = 1 ↔ cv 0 = v₀ := by
            by_cases c0_eq : cv 0 = v₀ <;> by_cases c1_eq : cv 1 = v₀ <;>
              by_cases c2_eq : cv 2 = v₀ <;> simp [b0, b1, b2, c0_eq, c1_eq, c2_eq]
          have h1 : ((b0 + b1 + b2) / 2) % 2 = 1 ↔ cv 1 = v₀ := by
            by_cases c0_eq : cv 0 = v₀ <;> by_cases c1_eq : cv 1 = v₀ <;>
              by_cases c2_eq : cv 2 = v₀ <;> simp [b0, b1, b2, c0_eq, c1_eq, c2_eq]
          have h2 : ((b0 + b1 + b2) / 4) % 2 = 1 ↔ cv 2 = v₀ := by
            by_cases c0_eq : cv 0 = v₀ <;> by_cases c1_eq : cv 1 = v₀ <;>
              by_cases c2_eq : cv 2 = v₀ <;> simp [b0, b1, b2, c0_eq, c1_eq, c2_eq]
          have hfn : (![decide ((b0 + b1 + b2) % 2 = 1), decide (((b0 + b1 + b2) / 2) % 2 = 1),
              decide (((b0 + b1 + b2) / 4) % 2 = 1)] : Fin 3 → Bool) = unitAssign n v₀ ∘ cv := by
            funext j; fin_cases j <;> simp [unitAssign, h0, h1, h2]
          rw [hfn]
        rw [heval_mask] at hu14_12
        have hu14_11 : u14.regs 11 = addr := by
          rw [hu14_f 11 (by decide) (by decide), hu13_f 11 (by decide)]
          simp [u12, hu11_f 11 (by decide), u10, hu9_f 11 (by decide), u8, u7,
            hu6_f 11 (by decide), u5, u4, u3, u2]
        have hu14_mem_eq : u14.mem = Function.update s.mem (addr + 1) (tc0 + 1) := by
          rw [hu14_m, hu13_m]; simp [u12, hu11_m, u10, hu9_m, u8, Data.write_mem, u7, hu6_m]
        let bitSat := if φ' (unitAssign n v₀ ∘ cv) = true then 1 else 0
        let u15 := u14.set 13 st0
        let u16 := u15.set 13 (st0 + bitSat)
        let t := u16.write addr (st0 + bitSat)
        have eu15 := one_exec_load (w := w) 13 11 u14 st0 (by
          rw [hu14_11, hu14_mem_eq, Function.update_of_ne (by omega)]; exact hmem_st0)
        have hbit_le : bitSat ≤ 1 := by dsimp [bitSat]; split_ifs <;> omega
        have eu16 := one_exec_bin (w := w) .add 13 13 12 u15 (st0 + bitSat)
          (by simp [u15, hu14_12, bitSat, BinOp.eval]) (hbd _ (by omega))
        have eu17 : ExecWithin (B := .standard) w (.op (.store 11 13)) u16 t 1 := by
          have h11 : u16.regs 11 = addr := by simp [u16, u15, hu14_11]
          have h13 : u16.regs 13 = st0 + bitSat := by simp [u16]
          change ExecWithin w (.op (.store 11 13)) u16 (u16.write addr (st0 + bitSat)) 1
          rw [← h11, ← h13]; exact ExecWithin.store
        have eAll := eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq (eu7.seq (eu8.seq
          (eu9.seq (eu10.seq (eu11.seq (eu12.seq (eu13.seq (eu14.seq (eu15.seq
            (eu16.seq eu17)))))))))))))))
        have ht_keep : ∀ r : Fin 16, r ≠ 7 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 →
            t.regs r = s.regs r := fun r h7 h11 h12 h13 h14 ↦ by
          simp only [t, Data.write_regs, u16, u15, Data.set_regs, Function.update_of_ne h13]
          rw [hu14_f r h12 h13, hu13_f r h14]
          simp only [u12, Data.set_regs, hu11_f r h14, u10, Function.update_of_ne h13,
            hu9_f r h14]; exact hu8_keep r h7 h11 h12 h13 h14
        have ht_7 : t.regs 7 = newNum := by
          simp only [t, Data.write_regs, u16, u15, Data.set_regs,
            Function.update_of_ne (by decide : (7 : Fin 16) ≠ 13)]
          rw [hu14_f 7 (by decide) (by decide), hu13_f 7 (by decide)]
          simp [u12, hu11_f 7 (by decide), u10, hu9_f 7 (by decide), u8, u7, hu6_7]
        have ht_mem : t.mem = Function.update (Function.update s.mem (addr + 1) (tc0 + 1))
            addr (st0 + bitSat) := by simp [t, Data.write_mem, u16, u15, hu14_mem_eq]
        have htc_v0_pos : 0 < touchCnt (q + 1) (Nat.succ_le_of_lt hq) v₀ := by
          rw [htc_step q hq v₀, ite_eq_left hv₀_touch]; omega
        have hnum_eq : newNum = #(Finset.univ.filter fun v : Fin n ↦
            0 < (if v ∈ insert v₀ proc then touchCnt (q + 1) (Nat.succ_le_of_lt hq) v
                 else touchCnt q hq.le v)) := by
          dsimp only [newNum]; rw [hs7]
          let F_old := Finset.univ.filter fun v : Fin n ↦
            0 < (if v ∈ proc then touchCnt (q + 1) (Nat.succ_le_of_lt hq) v else touchCnt q hq.le v)
          let F_new := Finset.univ.filter fun v : Fin n ↦
            0 < (if v ∈ insert v₀ proc then touchCnt (q + 1) (Nat.succ_le_of_lt hq) v
                 else touchCnt q hq.le v)
          by_cases htc_z : tc0 = 0
          · have hv0_not_old : v₀ ∉ F_old := by
              simp [F_old, hv₀_not, show touchCnt q hq.le v₀ = 0 from htc_z]
            have hEqF : F_new = insert v₀ F_old := by
              ext v; simp only [F_new, F_old, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]
              by_cases hv : v = v₀
              · subst hv; simp [htc_v0_pos]
              · simp [hv]
            change F_old.card + _ = F_new.card
            rw [hEqF, Finset.card_insert_of_notMem hv0_not_old, ite_eq_left htc_z]
          · have hEqF : F_new = F_old := by
              ext v; simp only [F_new, F_old, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]
              by_cases hv : v = v₀
              · subst hv; simp [hv₀_not, htc_v0_pos,
                  show 0 < touchCnt q hq.le v from Nat.pos_of_ne_zero htc_z]
              · simp [hv]
            change F_old.card + _ = F_new.card; rw [hEqF, ite_eq_right htc_z, Nat.add_zero]
        refine ⟨t, eAll.mono (by decide), ⟨fun u hu ↦ ?_,
          (ht_keep 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs0,
          (ht_keep 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1,
          (ht_keep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2,
          (ht_keep 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3,
          (ht_keep 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4,
          (ht_keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5,
          (ht_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs6,
          ht_7.trans hnum_eq,
          (ht_keep 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs10,
          (ht_keep 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs15,
          fun a ha ↦ by
            rw [ht_mem, Function.update_of_ne (by dsimp [addr]; omega),
              Function.update_of_ne (by dsimp [addr]; omega)]; exact hsm_pre a ha,
          fun v ↦ ?_⟩⟩
        · rcases Finset.mem_insert.mp hu with rfl | hu' <;> [exact hv₀_touch; exact hproc_t u hu']
        · by_cases hv : v = v₀
          · subst hv; simp only [Finset.mem_insert_self, ↓reduceIte]
            change t.mem addr = _ ∧ t.mem (addr + 1) = _
            refine ⟨?_, by rw [ht_mem, Function.update_of_ne (by omega), Function.update_self,
              htc_step q hq v, ite_eq_left hv₀_touch]⟩
            rw [ht_mem, Function.update_self, hst_step q hq v]; dsimp only [st0, bitSat, cv]
            by_cases hφ : φ' (unitAssign n v ∘ small_cVar φ' (Φ'.constraints[q]'hq)) = true <;>
              simp [hv₀_touch, hφ]
          · have hval_ne : v.val ≠ v₀.val := fun e ↦ hv (Fin.ext e)
            rw [ht_mem, Function.update_of_ne (by dsimp [addr]; omega),
              Function.update_of_ne (by dsimp [addr]; omega),
              Function.update_of_ne (by dsimp [addr]; omega),
              Function.update_of_ne (by dsimp [addr]; omega)]
            simpa [Finset.mem_insert, hv] using hsm_v v
      let P1 (q : ℕ) (s : Data 16) : Prop :=
        ∃ hq : q ≤ m',
          s.regs 0 = n ∧ s.regs 1 = m' ∧ s.regs 2 = base ∧ s.regs 3 = q ∧
          s.regs 7 = numTouched q hq ∧ s.regs 10 = 1 ∧ s.regs 15 = c0 ∧
          (∀ a < base, s.mem a = x0.mem a) ∧
          ∀ v : Fin n, s.mem (base + 2 * v.val) = satTouch q hq v ∧
            s.mem (base + 2 * v.val + 1) = touchCnt q hq v
      have hP1_init : P1 0 p6 := by
        have htc0_all : ∀ v : Fin n, touchCnt 0 (Nat.zero_le m') v = 0 := fun _ ↦
          Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun ⟨i, hi⟩ _ ↦
            Nat.not_lt_zero i (Finset.mem_range.mp hi))
        have hst0_all : ∀ v : Fin n, satTouch 0 (Nat.zero_le m') v = 0 := fun _ ↦
          Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun ⟨i, hi⟩ _ ↦
            Nat.not_lt_zero i (Finset.mem_range.mp hi))
        refine ⟨Nat.zero_le m', hp6_0, hp6_1, hp6_2, hp6_3,
          by rw [hp6_7]; dsimp only [numTouched]; simp [htc0_all],
          hp6_10, hp6_15, fun a _ ↦ by rw [hp6_m],
          fun v ↦ by
            rw [hp6_m, hx0_zero _ (by omega), hx0_zero _ (by omega), hst0_all v, htc0_all v]
            exact ⟨rfl, rfl⟩⟩
      have hP1_step : ∀ s : Data 16, P1 (s.regs 3) s → s.regs 3 < m' →
          ∃ z : Data 16,
            ExecWithin w
              (.seq (.seq (.op (.const 13 4)) <| .seq (.op (.bin .mul 11 13 3)) <|
                .seq (.op (.bin .add 11 11 13)) <| .seq (.op (.load 4 11)) <|
                .seq (.op (.bin .add 11 11 10)) <| .seq (.op (.load 5 11)) <|
                .seq (.op (.bin .add 11 11 10)) <| .op (.load 6 11)) <|
               .seq (updOneVarCode φ' 4) <|
               .seq (.branch (.eq 5 4) (.op (.copy 7 7)) (updOneVarCode φ' 5)) <|
               .seq (.branch (.eq 6 4) (.op (.copy 7 7))
                 (.branch (.eq 6 5) (.op (.copy 7 7)) (updOneVarCode φ' 6))) <|
               .op (.bin .add 3 3 10)) s z 200 ∧
            P1 (s.regs 3 + 1) z ∧ z.regs 3 = s.regs 3 + 1 := by
        intro s hs hq_lt; classical
        set q := s.regs 3
        obtain ⟨_, hs0, hs1, hs2, _, hs7, hs10, hs15, hsm_pre, hsm_v⟩ := hs
        let cv := small_cVar φ' (Φ'.constraints[q]'hq_lt)
        obtain ⟨t0, et0, ht0_m, ht0_4, ht0_5, ht0_6, ht0_f⟩ :=
          hExecLoadVars s q hq_lt hsm_pre rfl hs10
        have hInv0 : StepMemInv q hq_lt ∅ t0 :=
          ⟨fun _ hu ↦ absurd hu (Finset.notMem_empty _),
            (ht0_f 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs0,
            (ht0_f 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1,
            (ht0_f 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2,
            (ht0_f 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rfl,
            ht0_4, ht0_5, ht0_6,
            (ht0_f 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by simpa [numTouched] using hs7),
            (ht0_f 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs10,
            (ht0_f 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs15,
            fun a ha ↦ by rw [ht0_m]; exact hsm_pre a ha,
            fun v ↦ by rw [ht0_m]; simpa using hsm_v v⟩
        have hStepCongr : ∀ {p1 p2 : Finset (Fin n)} {d1 d2 : Data 16},
            p1 = p2 → d1 = d2 → StepMemInv q hq_lt p1 d1 → StepMemInv q hq_lt p2 d2 := by
          rintro _ _ _ _ rfl rfl h; exact h
        obtain ⟨t1, et1, hInv1⟩ := hUpdOne q hq_lt ∅ 4 (cv 0) t0
          (Or.inl rfl) ht0_4 (Or.inl rfl) (Finset.notMem_empty _) hInv0
        have ht1_4 : t1.regs 4 = (cv 0).val := hInv1.2.2.2.2.2.1
        have ht1_5 : t1.regs 5 = (cv 1).val := hInv1.2.2.2.2.2.2.1
        have hStep1 : ∃ t2 : Data 16,
            ExecWithin w (.branch (.eq 5 4) (.op (.copy 7 7)) (updOneVarCode φ' 5)) t1 t2 63 ∧
            StepMemInv q hq_lt ({cv 0, cv 1} : Finset (Fin n)) t2 := by
          by_cases h10 : cv 1 = cv 0
          · have hc : Cond.Holds (.eq 5 4) t1 := by rw [Cond.holds_eq, ht1_5, ht1_4, h10]
            have hset_eq : ({cv 0, cv 1} : Finset (Fin n)) = insert (cv 0) ∅ := by
              rw [h10]; exact finset_pair_eq_insert_empty (cv 0)
            exact ⟨t1.set 7 (t1.regs 7), ⟨1 + 1, by decide, .branch_pos hc Exec.copy⟩,
              hStepCongr hset_eq.symm (copy_self_eq t1 7).symm hInv1⟩
          · have hc : ¬Cond.Holds (.eq 5 4) t1 := by
              rw [Cond.holds_eq, ht1_5, ht1_4]; exact fun e ↦ h10 (Fin.ext e)
            obtain ⟨t2, ⟨n2, hn2, e2⟩, hInv2⟩ := hUpdOne q hq_lt {cv 0} 5 (cv 1) t1
              (Or.inr (Or.inl rfl)) ht1_5 (Or.inr (Or.inl rfl))
              (Finset.notMem_singleton.mpr h10) hInv1
            exact ⟨t2, ⟨n2 + 2, by omega, .branch_neg hc e2⟩,
              hStepCongr (finset_pair_eq_insert_swap (cv 0) (cv 1)).symm rfl hInv2⟩
        obtain ⟨t2, et2, hInv2⟩ := hStep1
        have ht2_4 : t2.regs 4 = (cv 0).val := hInv2.2.2.2.2.2.1
        have ht2_5 : t2.regs 5 = (cv 1).val := hInv2.2.2.2.2.2.2.1
        have ht2_6 : t2.regs 6 = (cv 2).val := hInv2.2.2.2.2.2.2.2.1
        have hStep2 : ∃ t3 : Data 16,
            ExecWithin w (.branch (.eq 6 4) (.op (.copy 7 7))
              (.branch (.eq 6 5) (.op (.copy 7 7)) (updOneVarCode φ' 6))) t2 t3 66 ∧
            StepMemInv q hq_lt ({cv 0, cv 1, cv 2} : Finset (Fin n)) t3 := by
          by_cases h20 : cv 2 = cv 0
          · have hc : Cond.Holds (.eq 6 4) t2 := by rw [Cond.holds_eq, ht2_6, ht2_4, h20]
            exact ⟨t2.set 7 (t2.regs 7), ⟨1 + 1, by decide, .branch_pos hc Exec.copy⟩,
              hStepCongr (finset_triple_eq_pair_of_eq_fst h20).symm (copy_self_eq t2 7).symm hInv2⟩
          · have hc0 : ¬Cond.Holds (.eq 6 4) t2 := by
              rw [Cond.holds_eq, ht2_6, ht2_4]; exact fun e ↦ h20 (Fin.ext e)
            by_cases h21 : cv 2 = cv 1
            · have hc1 : Cond.Holds (.eq 6 5) t2 := by rw [Cond.holds_eq, ht2_6, ht2_5, h21]
              exact ⟨t2.set 7 (t2.regs 7),
                ⟨(1 + 1) + 2, by decide, .branch_neg hc0 (.branch_pos hc1 Exec.copy)⟩,
                hStepCongr (finset_triple_eq_pair_of_eq_snd h21).symm
                  (copy_self_eq t2 7).symm hInv2⟩
            · have hc1 : ¬Cond.Holds (.eq 6 5) t2 := by
                rw [Cond.holds_eq, ht2_6, ht2_5]; exact fun e ↦ h21 (Fin.ext e)
              have hnot_in : cv 2 ∉ ({cv 0, cv 1} : Finset (Fin n)) := fun hm ↦ by
                rcases Finset.mem_insert.mp hm with h | h
                · exact h20 h
                · exact h21 (Finset.mem_singleton.mp h)
              obtain ⟨t3, ⟨n3, hn3, e3⟩, hInv3⟩ := hUpdOne q hq_lt {cv 0, cv 1} 6 (cv 2) t2
                (Or.inr (Or.inr rfl)) ht2_6 (Or.inr (Or.inr rfl)) hnot_in hInv2
              exact ⟨t3, ⟨(n3 + 2) + 2, by omega, .branch_neg hc0 (.branch_neg hc1 e3)⟩,
                hStepCongr (finset_triple_eq_insert_third (cv 0) (cv 1) (cv 2)).symm rfl hInv3⟩
        obtain ⟨t3, et3, hInv3⟩ := hStep2
        let z := t3.set 3 (q + 1)
        have ez := one_exec_bin (w := w) .add 3 3 10 t3 (q + 1)
          (by rw [hInv3.2.2.2.2.1, hInv3.2.2.2.2.2.2.2.2.2.1]; rfl) (hbd _ (by omega))
        have hfull_tc : ∀ v : Fin n,
            (if v ∈ ({cv 0, cv 1, cv 2} : Finset (Fin n))
             then touchCnt (q + 1) (Nat.succ_le_of_lt hq_lt) v else touchCnt q hq_lt.le v) =
            touchCnt (q + 1) (Nat.succ_le_of_lt hq_lt) v := fun v ↦ by
          by_cases hv : v ∈ ({cv 0, cv 1, cv 2} : Finset (Fin n))
          · exact ite_eq_left hv
          · rw [ite_eq_right hv, htc_step q hq_lt v,
              ite_eq_right (by simpa [touches, cv] using hv), Nat.add_zero]
        have hfull_st : ∀ v : Fin n,
            (if v ∈ ({cv 0, cv 1, cv 2} : Finset (Fin n))
             then satTouch (q + 1) (Nat.succ_le_of_lt hq_lt) v else satTouch q hq_lt.le v) =
            satTouch (q + 1) (Nat.succ_le_of_lt hq_lt) v := fun v ↦ by
          by_cases hv : v ∈ ({cv 0, cv 1, cv 2} : Finset (Fin n))
          · exact ite_eq_left hv
          · have hnt : ¬touches q hq_lt v := by simpa [touches, cv] using hv
            rw [ite_eq_right hv, hst_step q hq_lt v, ite_eq_right (fun h ↦ hnt h.1), Nat.add_zero]
        obtain ⟨_, h3_0, h3_1, h3_2, _, _, _, _, h3_7, h3_10, h3_15, h3_mp, h3_mv⟩ := hInv3
        exact ⟨z, (et0.seq (et1.seq (et2.seq (et3.seq ez)))).mono (by omega),
          ⟨Nat.succ_le_of_lt hq_lt, by simp [z, h3_0], by simp [z, h3_1], by simp [z, h3_2],
            by simp [z],
            by simp only [z, Data.set_regs, Function.update_of_ne (by decide : (7 : Fin 16) ≠ 3),
                 h3_7, numTouched, hfull_tc],
            by simp [z, h3_10], by simp [z, h3_15], fun a ha ↦ by simpa [z] using h3_mp a ha,
            fun v ↦ by simp only [z, Data.set_mem]; rw [← hfull_st v, ← hfull_tc v]; exact h3_mv v⟩,
          by simp [z]⟩
      obtain ⟨qF, eqF, hqF_P1, _⟩ := ExecWithin.loop_count P1
        (fun s hs ↦ by obtain ⟨_, _, h1, _⟩ := hs; exact h1) hP1_step
        (by rw [hp6_3]; exact Nat.zero_le _) (hp6_3.symm ▸ hP1_init)
      obtain ⟨_, hqF_0, hqF_1, hqF_2, _, hqF_7, hqF_10, hqF_15, hqF_mp, hqF_mv⟩ := hqF_P1
      obtain ⟨yF, eyF2, hyF_ans⟩ := exec_maxCSPOne_pass2 φ' Φ' hbd qF
        (fun s q hq hsm hr3 hr10 ↦ hExecLoadVars s q hq (fun a ha ↦ hsm ▸ hqF_mp a ha) hr3 hr10)
        hqF_0 hqF_1 hqF_2 hqF_10 hqF_15 hqF_7 hqF_mv
      obtain ⟨nPos, hnPos, ePos⟩ := ep6.seq (eqF.seq eyF2)
      rw [hp6_3, Nat.sub_zero] at hnPos
      obtain ⟨np, hnp, ep⟩ := ePre5
      have eFull : Exec w (maxCSPOneCode φ') x0 yF (np + (nPos + 2)) :=
        ep.seq (.branch_neg hc_neq0 ePos)
      exact ⟨yF, ⟨np + (nPos + 2), by dsimp [T_fn]; omega, eFull⟩, hyF_ans⟩
  · intro Φ' w hn _
    have h1 : (1 : ℝ) ≤ (Φ'.n : ℝ) ^ γ := by
      rw [← Real.rpow_zero (Φ'.n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hγ
    have hm0 : (0 : ℝ) ≤ (Φ'.constraints.length : ℝ) := Nat.cast_nonneg _
    dsimp only [T_fn]
    push_cast
    linarith


end Papers.arxiv_2505_17314

end
