module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Sanaullah, Degui Zhi, Shaojie Zhang,
   "An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed
   BWT", arXiv:2505.15698, https://arxiv.org/abs/2505.15698. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15698.LongLEMCore
import Mathlib.Tactic.Linarith

/-!
# Phase 2 PLCP Expansion Routines for Long `sa_lcp`-Interval Advancement

Implements and verifies Phase 2 of Section 3.2.2 of `arXiv:2505.15698` (`main.tex:281`):

* `expandUp` / `expandUp_spec`: while `LCP[b'] = PLCP[SA[b']] ≥ L`, decrements `b'`, steps
  `saB' := φ(saB')` via `F(I_{φ, PLCP})`, updates `i'` via `prevInterval`, and inserts
  `diagKey m n saB' f ↦ f + L` into `dict`.
* `expandDown` / `expandDown_spec`: while `LCP[e' + 1] = PLCP[φ⁻¹(SA[e'])] ≥ L`, increments `e'`,
  steps `saE' := φ⁻¹(saE')` via `F(I_{φ⁻¹, PLCP})`, updates `k'` via `nextInterval`, and inserts
  `diagKey m n saE' f ↦ f + L` into `dict`.
* `expandSaLcpInterval` / `expandSaLcpInterval_spec`: expands any nonempty sub-interval `ivHat`
  of `(P.drop f).take L` (outside which every suffix has `lcpLen ≤ L`) to the exact balanced
  `sa_lcp`-interval of `(P.drop f).take L` in `≤ 5 * ((ivHat.b - b') + (e' - ivHat.e)) + 2`
  primitive steps while preserving `Dynamic.spec` validity with capacity `occ`.
-/

public section

namespace Papers.arxiv_2505_15698

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary

section Phase2

variable {α : Type*} [LinearOrder α] {T : List α} {hT : IsSentinelTerminated T}

/-- State returned by `expandUp`: `(b', saB', i', v', dict', ops, steps)`. -/
structure ExpandUpRes (idx : OptBWTRL T hT) (U : ℕ) where
  /-- Expanded top SA index `b'`. -/
  b : ℕ
  /-- Suffix-array value `SA[b']`. -/
  saB : ℕ
  /-- `B(I_{LF})` interval containing `b'`. -/
  i : Fin idx.lfDS.seq.k
  /-- `B(I_φ)` interval containing `SA[b']`. -/
  v : Fin idx.phiDS.base.seq.k
  /-- Updated dictionary state. -/
  dict : Dictionary.State U
  /-- Dynamic dictionary operations executed. -/
  ops : List (Dynamic.Op U)
  /-- Primitive step count. -/
  steps : ℕ

/-- State returned by `expandDown`: `(e', saE', k', y', dict', ops, steps)`. -/
structure ExpandDownRes (idx : OptBWTRL T hT) (U : ℕ) where
  /-- Expanded bottom SA index `e'`. -/
  e : ℕ
  /-- Suffix-array value `SA[e']`. -/
  saE : ℕ
  /-- `B(I_{LF})` interval containing `e'`. -/
  k : Fin idx.lfDS.seq.k
  /-- `B(I_{SA})` interval containing `SA[e']`. -/
  y : Fin idx.phiInvDS.base.seq.k
  /-- Updated dictionary state. -/
  dict : Dictionary.State U
  /-- Dynamic dictionary operations executed. -/
  ops : List (Dynamic.Op U)
  /-- Primitive step count. -/
  steps : ℕ

/-- **Upward PLCP expansion** (`main.tex:281`): while `LCP[b'] = PLCP[SA[b']] ≥ L`, decrements
`b'`, steps `saB' := φ(saB')` via `F(I_{φ, PLCP})`, updates `i'`, and inserts
`diagKey m n saB' f ↦ f + L` into `dict`. -/
def expandUp (idx : OptBWTRL T hT) (P : List α) (L f : ℕ) (hf : f + L ≤ P.length)
    (b saB : ℕ) (i : Fin idx.lfDS.seq.k) (v : Fin idx.phiDS.base.seq.k)
    (dict : Dictionary.State (P.length + T.length)) :
    ExpandUpRes idx (P.length + T.length) :=
  if hb : 0 < b then
    if L ≤ idx.phiDS.evalExtra saB v then
      let i' := prevInterval idx.lfDS.seq b i
      let b' := b - 1
      let q := idx.phiDS.queryWithSteps saB v
      if hs : q.1 < T.length then
        let key := diagKey P.length T.length q.1 f hs (by omega)
        let op : Dynamic.Op (P.length + T.length) := .insert key (f + L)
        let dict' := Function.update dict key (some (f + L))
        let rest := expandUp idx P L f hf b' q.1 i' q.2.1 dict'
        ⟨rest.b, rest.saB, rest.i, rest.v, rest.dict, op :: rest.ops, q.2.2.2 + 1 + rest.steps⟩
      else ⟨b, saB, i, v, dict, [], 1⟩
    else ⟨b, saB, i, v, dict, [], 1⟩
  else ⟨b, saB, i, v, dict, [], 1⟩
termination_by b

/-- **Downward PLCP expansion** (`main.tex:281`): while `LCP[e' + 1] = PLCP[φ⁻¹(SA[e'])] ≥ L`,
increments `e'`, steps `saE' := φ⁻¹(saE')` via `F(I_{φ⁻¹, PLCP})`, updates `k'`, and inserts
`diagKey m n saE' f ↦ f + L` into `dict`. -/
def expandDown (idx : OptBWTRL T hT) (P : List α) (L f : ℕ) (hf : f + L ≤ P.length)
    (e saE : ℕ) (k : Fin idx.lfDS.seq.k) (y : Fin idx.phiInvDS.base.seq.k)
    (dict : Dictionary.State (P.length + T.length)) :
    ExpandDownRes idx (P.length + T.length) :=
  if he : e + 1 < T.length then
    if L ≤ idx.phiInvDS.evalExtra saE y then
      let k' := nextInterval idx.lfDS.seq e k
      let e' := e + 1
      let q := idx.phiInvDS.queryWithSteps saE y
      if hs : q.1 < T.length then
        let key := diagKey P.length T.length q.1 f hs (by omega)
        let op : Dynamic.Op (P.length + T.length) := .insert key (f + L)
        let dict' := Function.update dict key (some (f + L))
        let rest := expandDown idx P L f hf e' q.1 k' q.2.1 dict'
        ⟨rest.e, rest.saE, rest.k, rest.y, rest.dict, op :: rest.ops, q.2.2.2 + 1 + rest.steps⟩
      else ⟨e, saE, k, y, dict, [], 1⟩
    else ⟨e, saE, k, y, dict, [], 1⟩
  else ⟨e, saE, k, y, dict, [], 1⟩
termination_by T.length - e

/-- Exact specification of `expandUp` (`main.tex:281`): finds the maximal upward extension `b' ≤ b`
with `LCP[r] ≥ L` for all `r ∈ (b', b]` and `LCP[b'] < L`, inserts all `b - b'` newly added
suffixes into `dict`, preserves `Dynamic.spec` validity with capacity `occ`, and uses at most
`5 * (b - b') + 1` primitive steps. -/
theorem expandUp_spec (idx : OptBWTRL T hT) (P : List α) {L f : ℕ} (hL : 0 < L)
    (hf : f + L ≤ P.length) (b e saB : ℕ) (i : Fin idx.lfDS.seq.k)
    (v : Fin idx.phiDS.base.seq.k) (dict : Dictionary.State (P.length + T.length))
    (hbe : b ≤ e) (he : e < T.length) (hsaB : saB = saVal T b)
    (hi : idx.lfDS.seq.p i ≤ b ∧ b < idx.lfDS.seq.pEnd i)
    (hv : idx.phiDS.base.seq.p v ≤ saB ∧ saB < idx.phiDS.base.seq.pEnd v)
    (hQ_b : (P.drop f).take L <+: T.drop (saVal T b))
    (houtside : ∀ r, r < b → List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L)
    (hR_lcp : ∀ r, b ≤ r → r ≤ e → L ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)))
    (hinv : DictInvOn P T f (by omega) (fun r => b ≤ r ∧ r ≤ e) dict) :
    let res := expandUp idx P L f hf b saB i v dict
    res.b ≤ b ∧
      res.saB = saVal T res.b ∧
      idx.lfDS.seq.p res.i ≤ res.b ∧ res.b < idx.lfDS.seq.pEnd res.i ∧
      idx.phiDS.base.seq.p res.v ≤ res.saB ∧ res.saB < idx.phiDS.base.seq.pEnd res.v ∧
      (∀ r, res.b < r → r ≤ b → L ≤ lcpVal T r) ∧
      lcpVal T res.b < L ∧
      DictInvOn P T f (by omega) (fun r => res.b ≤ r ∧ r ≤ e) res.dict ∧
      ((Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).run
        dict res.ops).1 = res.dict ∧
      (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).ValidHistory
        dict res.ops ∧
      countInserts res.ops = b - res.b ∧
      countQueries res.ops = 0 ∧
      countDeletes res.ops = 0 ∧
      res.steps ≤ 5 * (b - res.b) + 1 := by
  fun_induction expandUp idx P L f hf b saB i v dict with
  | case1 b saB i v dict hb hge i' b' q hs key op dict' rest ih =>
    have hb_lt : b < T.length := by omega
    have hsaB_lt : saB < T.length := hsaB ▸ saVal_lt T hb_lt
    have hlcp_b : L ≤ lcpVal T b := by
      rw [idx.evalExtra_phiDS_eq hv.1 hv.2, hsaB, plcpVal_saVal T hb_lt] at hge
      exact hge
    have hmq := idx.phiDS.base.moveQuery_correct hv.1 hv.2
    have hst_lt : q.2.2.2 < 4 := idx.phiDS.queryWithSteps_steps_lt hv.1 hv.2
    have hsaB'_eq : q.1 = saVal T b' := by
      dsimp only [b', q]
      rw [AugmentedMoveDS.queryWithSteps_fst, hmq.1, idx.phi_represents.eval_eq hsaB_lt,
        hsaB, phi_saVal T hb_lt]
      have hne : b ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
    have hv' : idx.phiDS.base.seq.p q.2.1 ≤ q.1 ∧ q.1 < idx.phiDS.base.seq.pEnd q.2.1 := by
      dsimp only [q]
      rw [AugmentedMoveDS.queryWithSteps_fst, AugmentedMoveDS.queryWithSteps_snd_fst]
      exact ⟨hmq.2.1, hmq.2.2⟩
    have hi' : idx.lfDS.seq.p i' ≤ b' ∧ b' < idx.lfDS.seq.pEnd i' :=
      prevInterval_spec idx.lfDS.seq hb hi.1 hi.2
    have hQ_len : ((P.drop f).take L).length = L := List.length_take_of_le (by simp; omega)
    have hQ_b' : (P.drop f).take L <+: T.drop (saVal T b') := by
      rw [lcpVal_of_pos T hb hb_lt] at hlcp_b
      obtain ⟨_, _, htake_eq⟩ := List.le_lcpLen_iff.mp hlcp_b
      rw [List.prefix_iff_eq_take, hQ_len] at hQ_b ⊢
      exact hQ_b.trans htake_eq.symm
    have hlcp_b'_ge : L ≤ List.lcpLen (P.drop f) (T.drop (saVal T b')) := by
      rw [List.le_lcpLen_iff]
      refine ⟨by simp; omega, by have := hQ_b'.length_le; rw [hQ_len] at this; exact this, ?_⟩
      exact (List.prefix_iff_eq_take.mp hQ_b').trans (by rw [hQ_len])
    have hlcp_b'_eq : List.lcpLen (P.drop f) (T.drop (saVal T b')) = L :=
      le_antisymm (houtside b' (by omega)) hlcp_b'_ge
    have hcard_lt : (Dictionary.dom dict).card < longLEMCount P T L :=
      card_dom_lt_longLEMCount_of_dictInvOn hL (by omega) hinv
        (fun r _ ⟨h1, h2⟩ => hR_lcp r h1 h2) (r₀ := b') (by omega) (by omega) hlcp_b'_ge
    have hval_op :
        (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).valid dict op := by
      dsimp only [Dynamic.spec, StateTransitionSpec.ofFn, Dynamic.valid, op]
      exact ⟨Or.inl hcard_lt, by omega⟩
    have hkey_eq :
        key = diagKey P.length T.length (saVal T b') f (saVal_lt T (by omega)) (by omega) := by
      ext; simp only [key, diagKey_val, hsaB'_eq]
    have hinv' : DictInvOn P T f (by omega) (fun r => b' ≤ r ∧ r ≤ e) dict' := by
      have h := dictInvOn_insert hinv (r₀ := b') (v := f + L) (by omega) (by rw [hlcp_b'_eq])
      rw [← hkey_eq] at h
      exact dictInvOn_congr h (fun r _ =>
        ⟨fun h' => by rcases h' with rfl | ⟨h1, h2⟩ <;> omega,
         fun ⟨h1, h2⟩ => by
           rcases eq_or_lt_of_le h1 with rfl | hgt
           · exact Or.inl rfl
           · exact Or.inr ⟨by omega, h2⟩⟩)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
      ih (by omega) hsaB'_eq hi' hv' hQ_b' (fun r hr => houtside r (by omega))
        (fun r hr1 hr2 => by
          rcases eq_or_lt_of_le hr1 with rfl | hgt
          · exact hlcp_b'_ge
          · exact hR_lcp r (by omega) hr2) hinv'
    dsimp only
    dsimp only [rest, b'] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⊢
    refine ⟨by omega, h2, h3, h4, h5, h6, fun r hr1 hr2 => ?_, h8, h9, ?_, ?_,
      by rw [countInserts_cons_insert, h12]; omega,
      by rw [countQueries_cons_insert, h13],
      by rw [countDeletes_cons_insert, h14],
      by omega⟩
    · rcases eq_or_lt_of_le hr2 with rfl | hlt
      · exact hlcp_b
      · exact h7 r hr1 (by omega)
    · simp only [StateTransitionSpec.run, Dynamic.spec, op, dict'] at h10 ⊢
      exact h10
    · exact ⟨hval_op, h11⟩
  | case2 b saB i v dict hb hge q hnot_lt =>
    exfalso
    have hb_lt : b < T.length := by omega
    have hsaB_lt : saB < T.length := hsaB ▸ saVal_lt T hb_lt
    have hmq := idx.phiDS.base.moveQuery_correct hv.1 hv.2
    have hsaB'_eq : q.1 = saVal T (b - 1) := by
      dsimp only [q]
      rw [AugmentedMoveDS.queryWithSteps_fst, hmq.1, idx.phi_represents.eval_eq hsaB_lt,
        hsaB, phi_saVal T hb_lt]
      have hne : b ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
    exact hnot_lt (hsaB'_eq ▸ saVal_lt T (by omega))
  | case3 b saB i v dict hb hlt =>
    dsimp only
    have hb_lt : b < T.length := by omega
    rw [idx.evalExtra_phiDS_eq hv.1 hv.2, hsaB, plcpVal_saVal T hb_lt] at hlt
    exact ⟨le_rfl, hsaB, hi.1, hi.2, hv.1, hv.2, fun _ h1 h2 => by omega, not_le.mp hlt,
      hinv, rfl, trivial, by rw [countInserts_nil, Nat.sub_self], countQueries_nil,
      countDeletes_nil, by omega⟩
  | case4 b saB i v dict hb =>
    dsimp only
    have hb0 : b = 0 := by omega
    subst hb0
    exact ⟨le_rfl, hsaB, hi.1, hi.2, hv.1, hv.2, fun _ h1 h2 => by omega,
      by rw [lcpVal_zero T hT.pos_length]; exact hL,
      hinv, rfl, trivial, by rw [countInserts_nil, Nat.sub_self], countQueries_nil,
      countDeletes_nil, by omega⟩

/-- Exact specification of `expandDown` (`main.tex:281`): finds the maximal downward extension
`e' ≥ e` with `LCP[r] ≥ L` for all `r ∈ (e, e']` and `e' + 1 = n ∨ LCP[e' + 1] < L`, inserts all
`e' - e` newly added suffixes into `dict`, preserves `Dynamic.spec` validity with capacity `occ`,
and uses at most `5 * (e' - e) + 1` primitive steps. -/
theorem expandDown_spec (idx : OptBWTRL T hT) (P : List α) {L f : ℕ} (hL : 0 < L)
    (hf : f + L ≤ P.length) (b e saE : ℕ) (k : Fin idx.lfDS.seq.k)
    (y : Fin idx.phiInvDS.base.seq.k) (dict : Dictionary.State (P.length + T.length))
    (hbe : b ≤ e) (he : e < T.length) (hsaE : saE = saVal T e)
    (hk : idx.lfDS.seq.p k ≤ e ∧ e < idx.lfDS.seq.pEnd k)
    (hy : idx.phiInvDS.base.seq.p y ≤ saE ∧ saE < idx.phiInvDS.base.seq.pEnd y)
    (hQ_e : (P.drop f).take L <+: T.drop (saVal T e))
    (houtside : ∀ r, e < r → r < T.length → List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L)
    (hR_lcp : ∀ r, b ≤ r → r ≤ e → L ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)))
    (hinv : DictInvOn P T f (by omega) (fun r => b ≤ r ∧ r ≤ e) dict) :
    let res := expandDown idx P L f hf e saE k y dict
    e ≤ res.e ∧ res.e < T.length ∧
      res.saE = saVal T res.e ∧
      idx.lfDS.seq.p res.k ≤ res.e ∧ res.e < idx.lfDS.seq.pEnd res.k ∧
      idx.phiInvDS.base.seq.p res.y ≤ res.saE ∧ res.saE < idx.phiInvDS.base.seq.pEnd res.y ∧
      (∀ r, e < r → r ≤ res.e → L ≤ lcpVal T r) ∧
      (res.e + 1 = T.length ∨ lcpVal T (res.e + 1) < L) ∧
      DictInvOn P T f (by omega) (fun r => b ≤ r ∧ r ≤ res.e) res.dict ∧
      ((Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).run
        dict res.ops).1 = res.dict ∧
      (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).ValidHistory
        dict res.ops ∧
      countInserts res.ops = res.e - e ∧
      countQueries res.ops = 0 ∧
      countDeletes res.ops = 0 ∧
      res.steps ≤ 5 * (res.e - e) + 1 := by
  fun_induction expandDown idx P L f hf e saE k y dict with
  | case1 e saE k y dict he1 hge k' e' q hs key op dict' rest ih =>
    have hsaE_lt : saE < T.length := hsaE ▸ saVal_lt T he
    have hlcp_e1 : L ≤ lcpVal T (e + 1) := by
      rw [idx.evalExtra_phiInvDS_eq hy.1 hy.2, hsaE, phiInv_saVal T he] at hge
      have hne : e + 1 ≠ T.length := by omega
      simp only [hne, ↓reduceIte, plcpVal_saVal T he1] at hge
      exact hge
    have hmq := idx.phiInvDS.base.moveQuery_correct hy.1 hy.2
    have hst_lt : q.2.2.2 < 4 := idx.phiInvDS.queryWithSteps_steps_lt hy.1 hy.2
    have hsaE'_eq : q.1 = saVal T e' := by
      dsimp only [e', q]
      rw [AugmentedMoveDS.queryWithSteps_fst, hmq.1,
        idx.phiInv_represents.eval_eq hsaE_lt, hsaE, phiInv_saVal T he]
      have hne : e + 1 ≠ T.length := by omega
      simp only [hne, ↓reduceIte]
    have hy' : idx.phiInvDS.base.seq.p q.2.1 ≤ q.1 ∧ q.1 < idx.phiInvDS.base.seq.pEnd q.2.1 := by
      dsimp only [q]
      rw [AugmentedMoveDS.queryWithSteps_fst, AugmentedMoveDS.queryWithSteps_snd_fst]
      exact ⟨hmq.2.1, hmq.2.2⟩
    have hk' : idx.lfDS.seq.p k' ≤ e' ∧ e' < idx.lfDS.seq.pEnd k' :=
      nextInterval_spec idx.lfDS.seq he1 hk.1 hk.2
    have hQ_len : ((P.drop f).take L).length = L := List.length_take_of_le (by simp; omega)
    have hQ_e' : (P.drop f).take L <+: T.drop (saVal T e') := by
      rw [lcpVal_of_pos T (by omega) he1, Nat.add_sub_cancel] at hlcp_e1
      obtain ⟨_, _, htake_eq⟩ := List.le_lcpLen_iff.mp hlcp_e1
      rw [List.prefix_iff_eq_take, hQ_len] at hQ_e ⊢
      exact hQ_e.trans htake_eq
    have hlcp_e'_ge : L ≤ List.lcpLen (P.drop f) (T.drop (saVal T e')) := by
      rw [List.le_lcpLen_iff]
      refine ⟨by simp; omega, by have := hQ_e'.length_le; rw [hQ_len] at this; exact this, ?_⟩
      exact (List.prefix_iff_eq_take.mp hQ_e').trans (by rw [hQ_len])
    have hlcp_e'_eq : List.lcpLen (P.drop f) (T.drop (saVal T e')) = L :=
      le_antisymm (houtside e' (by omega) he1) hlcp_e'_ge
    have hcard_lt : (Dictionary.dom dict).card < longLEMCount P T L :=
      card_dom_lt_longLEMCount_of_dictInvOn hL (by omega) hinv
        (fun r _ ⟨h1, h2⟩ => hR_lcp r h1 h2) (r₀ := e') he1 (by omega) hlcp_e'_ge
    have hval_op :
        (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).valid dict op := by
      dsimp only [Dynamic.spec, StateTransitionSpec.ofFn, Dynamic.valid, op]
      exact ⟨Or.inl hcard_lt, by omega⟩
    have hkey_eq : key = diagKey P.length T.length (saVal T e') f (saVal_lt T he1) (by omega) := by
      ext; simp only [key, diagKey_val, hsaE'_eq]
    have hinv' : DictInvOn P T f (by omega) (fun r => b ≤ r ∧ r ≤ e') dict' := by
      have h := dictInvOn_insert hinv (r₀ := e') (v := f + L) he1 (by rw [hlcp_e'_eq])
      rw [← hkey_eq] at h
      exact dictInvOn_congr h (fun r _ =>
        ⟨fun h' => by rcases h' with rfl | ⟨h1, h2⟩ <;> omega,
         fun ⟨h1, h2⟩ => by
           rcases eq_or_lt_of_le h2 with rfl | hlt
           · exact Or.inl rfl
           · exact Or.inr ⟨h1, by omega⟩⟩)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
      ih (by omega) he1 hsaE'_eq hk' hy' hQ_e' (fun r hr1 hr2 => houtside r (by omega) hr2)
        (fun r hr1 hr2 => by
          rcases eq_or_lt_of_le hr2 with rfl | hlt
          · exact hlcp_e'_ge
          · exact hR_lcp r hr1 (by omega)) hinv'
    dsimp only
    dsimp only [rest, e'] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
    refine ⟨by omega, h2, h3, h4, h5, h6, h7, fun r hr1 hr2 => ?_, h9, h10, ?_, ?_,
      by rw [countInserts_cons_insert, h13]; omega,
      by rw [countQueries_cons_insert, h14],
      by rw [countDeletes_cons_insert, h15],
      by omega⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr1) with rfl | hgt
      · exact hlcp_e1
      · exact h8 r hgt hr2
    · simp only [StateTransitionSpec.run, Dynamic.spec, op, dict'] at h11 ⊢
      exact h11
    · exact ⟨hval_op, h12⟩
  | case2 e saE k y dict he1 hge q hnot_lt =>
    exfalso
    have hsaE_lt : saE < T.length := hsaE ▸ saVal_lt T he
    have hmq := idx.phiInvDS.base.moveQuery_correct hy.1 hy.2
    have hsaE'_eq : q.1 = saVal T (e + 1) := by
      dsimp only [q]
      rw [AugmentedMoveDS.queryWithSteps_fst, hmq.1,
        idx.phiInv_represents.eval_eq hsaE_lt, hsaE, phiInv_saVal T he]
      have hne : e + 1 ≠ T.length := by omega
      simp only [hne, ↓reduceIte]
    exact hnot_lt (hsaE'_eq ▸ saVal_lt T he1)
  | case3 e saE k y dict he1 hlt =>
    dsimp only
    rw [idx.evalExtra_phiInvDS_eq hy.1 hy.2, hsaE, phiInv_saVal T he] at hlt
    have hne : e + 1 ≠ T.length := by omega
    simp only [hne, ↓reduceIte, plcpVal_saVal T he1] at hlt
    exact ⟨le_rfl, he, hsaE, hk.1, hk.2, hy.1, hy.2, fun _ h1 h2 => by omega,
      Or.inr (not_le.mp hlt), hinv, rfl, trivial, by rw [countInserts_nil, Nat.sub_self],
      countQueries_nil, countDeletes_nil, by omega⟩
  | case4 e saE k y dict he1 =>
    dsimp only
    exact ⟨le_rfl, he, hsaE, hk.1, hk.2, hy.1, hy.2, fun _ h1 h2 => by omega,
      Or.inl (by omega), hinv, rfl, trivial, by rw [countInserts_nil, Nat.sub_self],
      countQueries_nil, countDeletes_nil, by omega⟩

/-- **Combined Phase 2 PLCP expansion** (`main.tex:281`): expands a valid sub-interval `ivHat`
whose suffixes all share `(P.drop f).take L` (and outside which every suffix has `lcpLen ≤ L`) to
the exact balanced `sa_lcp`-interval of `(P.drop f).take L`. -/
def expandSaLcpInterval (idx : OptBWTRL T hT) (P : List α) (L f : ℕ) (hf : f + L ≤ P.length)
    (ivHat : SaLcpInterval idx) (dict : Dictionary.State (P.length + T.length)) :
    SaLcpInterval idx × Dictionary.State (P.length + T.length) ×
      List (Dynamic.Op (P.length + T.length)) × ℕ :=
  let up := expandUp idx P L f hf ivHat.b ivHat.saB ivHat.i ivHat.v dict
  let dn := expandDown idx P L f hf ivHat.e ivHat.saE ivHat.k ivHat.y up.dict
  ({ b := up.b
     d := ivHat.d
     e := dn.e
     saB := up.saB
     saD := ivHat.saD
     saE := dn.saE
     i := up.i
     j := ivHat.j
     k := dn.k
     v := up.v
     w := ivHat.w
     x := ivHat.x
     y := dn.y },
   dn.dict,
   up.ops ++ dn.ops,
   up.steps + dn.steps)

/-- Exact specification of `expandSaLcpInterval` (`main.tex:281`): produces a valid
`SaLcpInterval` for `(P.drop f).take L`, maintains `DictInvOn` over `[b', e']`, preserves
`Dynamic.spec` validity with capacity `occ`, inserts exactly `(ivHat.b - b') + (e' - ivHat.e)`
keys, and uses at most `5 * ((ivHat.b - b') + (e' - ivHat.e)) + 2` primitive steps. -/
theorem expandSaLcpInterval_spec (idx : OptBWTRL T hT) (P : List α) {L f : ℕ} (hL : 0 < L)
    (hf : f + L ≤ P.length) (ivHat : SaLcpInterval idx)
    (dict : Dictionary.State (P.length + T.length))
    (hbd : ivHat.b ≤ ivHat.d) (hde : ivHat.d ≤ ivHat.e) (he : ivHat.e < T.length)
    (hsaB : ivHat.saB = saVal T ivHat.b) (hsaD : ivHat.saD = saVal T ivHat.d)
    (hsaE : ivHat.saE = saVal T ivHat.e)
    (hi : idx.lfDS.seq.p ivHat.i ≤ ivHat.b ∧ ivHat.b < idx.lfDS.seq.pEnd ivHat.i)
    (hj : idx.lfDS.seq.p ivHat.j ≤ ivHat.d ∧ ivHat.d < idx.lfDS.seq.pEnd ivHat.j)
    (hk : idx.lfDS.seq.p ivHat.k ≤ ivHat.e ∧ ivHat.e < idx.lfDS.seq.pEnd ivHat.k)
    (hv : idx.phiDS.base.seq.p ivHat.v ≤ ivHat.saB ∧ ivHat.saB < idx.phiDS.base.seq.pEnd ivHat.v)
    (hw : idx.phiDS.base.seq.p ivHat.w ≤ ivHat.saD ∧ ivHat.saD < idx.phiDS.base.seq.pEnd ivHat.w)
    (hx : idx.phiInvDS.base.seq.p ivHat.x ≤ ivHat.saD ∧
      ivHat.saD < idx.phiInvDS.base.seq.pEnd ivHat.x)
    (hy : idx.phiInvDS.base.seq.p ivHat.y ≤ ivHat.saE ∧
      ivHat.saE < idx.phiInvDS.base.seq.pEnd ivHat.y)
    (hQ_in : ∀ r, ivHat.b ≤ r → r ≤ ivHat.e → (P.drop f).take L <+: T.drop (saVal T r))
    (houtside : ∀ r, r < T.length → ¬ (ivHat.b ≤ r ∧ r ≤ ivHat.e) →
      List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L)
    (hinv : DictInvOn P T f (by omega) (fun r => ivHat.b ≤ r ∧ r ≤ ivHat.e) dict) :
    let res := expandSaLcpInterval idx P L f hf ivHat dict
    let iv' := res.1
    iv'.Valid idx ((P.drop f).take L) ∧
      iv'.b ≤ ivHat.b ∧ ivHat.e ≤ iv'.e ∧
      DictInvOn P T f (by omega) (fun r => iv'.b ≤ r ∧ r ≤ iv'.e) res.2.1 ∧
      ((Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).run
        dict res.2.2.1).1 = res.2.1 ∧
      (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).ValidHistory
        dict res.2.2.1 ∧
      countInserts res.2.2.1 = (ivHat.b - iv'.b) + (iv'.e - ivHat.e) ∧
      countQueries res.2.2.1 = 0 ∧
      countDeletes res.2.2.1 = 0 ∧
      res.2.2.2 ≤ 5 * ((ivHat.b - iv'.b) + (iv'.e - ivHat.e)) + 2 := by
  have hQ_len : ((P.drop f).take L).length = L := List.length_take_of_le (by simp; omega)
  have hR_lcp : ∀ r, ivHat.b ≤ r → r ≤ ivHat.e →
      L ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)) := by
    intro r h1 h2
    have hpref := hQ_in r h1 h2
    rw [List.le_lcpLen_iff]
    refine ⟨by simp; omega, by have := hpref.length_le; rw [hQ_len] at this; exact this, ?_⟩
    exact (List.prefix_iff_eq_take.mp hpref).trans (by rw [hQ_len])
  have hup := expandUp_spec idx P hL hf ivHat.b ivHat.e ivHat.saB ivHat.i ivHat.v dict
    (le_trans hbd hde) he hsaB hi hv (hQ_in ivHat.b le_rfl (le_trans hbd hde))
    (fun r hr => houtside r (by omega) (by omega)) hR_lcp hinv
  dsimp only at hup
  obtain ⟨hup_le, hup_sa, hup_i1, hup_i2, hup_v1, hup_v2, hup_lcp, hup_stop, hinv1, hrun1, hvh1,
    hins1, hqry1, hdel1, hst1⟩ := hup
  set up := expandUp idx P L f hf ivHat.b ivHat.saB ivHat.i ivHat.v dict
  have hR1_lcp : ∀ r, up.b ≤ r → r ≤ ivHat.e → L ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)) := by
    intro r h1 h2
    by_cases hrb : ivHat.b ≤ r
    · exact hR_lcp r hrb h2
    · have hrmq := (le_lcpLen_drop_saVal_iff T (r₁ := r) (r₂ := ivHat.b) (L := L)
        (by omega) (by omega)).mpr
      have hlen_r : L ≤ (T.drop (saVal T r)).length := by
        have hstep : L ≤ lcpVal T (r + 1) := hup_lcp (r + 1) (by omega) (by omega)
        rw [lcpVal_of_pos T (by omega) (by omega), Nat.add_sub_cancel] at hstep
        exact (List.le_lcpLen_iff.mp hstep).1
      have hlcp_rb := (hrmq ⟨hlen_r, fun t ht1 ht2 => hup_lcp t (by omega) ht2⟩).1
      obtain ⟨_, _, htake_rb⟩ := List.le_lcpLen_iff.mp hlcp_rb
      have hQb := List.prefix_iff_eq_take.mp (hQ_in ivHat.b le_rfl (le_trans hbd hde))
      rw [hQ_len] at hQb
      exact List.le_lcpLen_iff.mpr ⟨by simp; omega, hlen_r, hQb.trans htake_rb.symm⟩
  have hdn := expandDown_spec idx P hL hf up.b ivHat.e ivHat.saE ivHat.k ivHat.y up.dict
    (by omega) he hsaE hk hy (hQ_in ivHat.e (le_trans hbd hde) le_rfl)
    (fun r hr1 hr2 => houtside r hr2 (by omega)) hR1_lcp hinv1
  dsimp only at hdn
  obtain ⟨hdn_ge, hdn_lt, hdn_sa, hdn_k1, hdn_k2, hdn_y1, hdn_y2, hdn_lcp, hdn_stop, hinv2,
    hrun2, hvh2, hins2, hqry2, hdel2, hst2⟩ := hdn
  set dn := expandDown idx P L f hf ivHat.e ivHat.saE ivHat.k ivHat.y up.dict
  have hQ_all : ∀ r, r < T.length →
      ((P.drop f).take L <+: T.drop (saVal T r) ↔ up.b ≤ r ∧ r ≤ dn.e) := by
    intro r hr
    have hQb := hQ_in ivHat.b le_rfl (le_trans hbd hde)
    have hQe := hQ_in ivHat.e (le_trans hbd hde) le_rfl
    constructor
    · intro hQr
      constructor
      · by_contra hlt
        have hlt' : r < up.b := not_le.mp hlt
        have hlen_r : L ≤ (T.drop (saVal T r)).length := by
          have := hQr.length_le; rwa [hQ_len] at this
        have htake_rb : (T.drop (saVal T r)).take L = (T.drop (saVal T ivHat.b)).take L := by
          have h1 := List.prefix_iff_eq_take.mp hQr
          have h2 := List.prefix_iff_eq_take.mp hQb
          rw [hQ_len] at h1 h2
          exact h1.symm.trans h2
        have hlen_b : L ≤ (T.drop (saVal T ivHat.b)).length := by
          have := hQb.length_le; rwa [hQ_len] at this
        have hlcp_rb : L ≤ List.lcpLen (T.drop (saVal T r)) (T.drop (saVal T ivHat.b)) :=
          List.le_lcpLen_iff.mpr ⟨hlen_r, hlen_b, htake_rb⟩
        have hle := ((le_lcpLen_drop_saVal_iff T (by omega) (by omega)).mp ⟨hlcp_rb, hlen_r⟩).2
          up.b hlt' hup_le
        omega
      · by_contra hgt
        have hgt' : dn.e < r := not_le.mp hgt
        have hlen_e : L ≤ (T.drop (saVal T ivHat.e)).length := by
          have := hQe.length_le; rwa [hQ_len] at this
        have hlen_r : L ≤ (T.drop (saVal T r)).length := by
          have := hQr.length_le; rwa [hQ_len] at this
        have htake_er : (T.drop (saVal T ivHat.e)).take L = (T.drop (saVal T r)).take L := by
          have h1 := List.prefix_iff_eq_take.mp hQe
          have h2 := List.prefix_iff_eq_take.mp hQr
          rw [hQ_len] at h1 h2
          exact h1.symm.trans h2
        have hlcp_er : L ≤ List.lcpLen (T.drop (saVal T ivHat.e)) (T.drop (saVal T r)) :=
          List.le_lcpLen_iff.mpr ⟨hlen_e, hlen_r, htake_er⟩
        have hle := ((le_lcpLen_drop_saVal_iff T (by omega) hr).mp ⟨hlcp_er, hlen_e⟩).2
          (dn.e + 1) (by omega) (by omega)
        rcases hdn_stop with hlast | hlt'
        · omega
        · omega
    · rintro ⟨h1, h2⟩
      by_cases hre : r ≤ ivHat.e
      · have hlcp := hR1_lcp r h1 hre
        rw [List.prefix_iff_eq_take, hQ_len]
        exact (List.le_lcpLen_iff.mp hlcp).2.2
      · have hlen_e : L ≤ (T.drop (saVal T ivHat.e)).length := by
          have := hQe.length_le; rwa [hQ_len] at this
        have hlcp_er := ((le_lcpLen_drop_saVal_iff T (r₁ := ivHat.e) (r₂ := r) (L := L)
          (by omega) hr).mpr ⟨hlen_e, fun t ht1 ht2 => hdn_lcp t ht1 (by omega)⟩).1
        obtain ⟨_, _, htake_er⟩ := List.le_lcpLen_iff.mp hlcp_er
        rw [List.prefix_iff_eq_take, hQ_len] at hQe ⊢
        exact hQe.trans htake_er
  refine ⟨{ b_le_d := by change up.b ≤ ivHat.d; omega
            d_le_e := by change ivHat.d ≤ dn.e; omega
            e_lt := hdn_lt
            saInterval_iff := hQ_all
            saB_eq := hup_sa
            saD_eq := hsaD
            saE_eq := hdn_sa
            i_mem := ⟨hup_i1, hup_i2⟩
            j_mem := hj
            k_mem := ⟨hdn_k1, hdn_k2⟩
            v_mem := ⟨hup_v1, hup_v2⟩
            w_mem := hw
            x_mem := hx
            y_mem := ⟨hdn_y1, hdn_y2⟩ },
    hup_le, hdn_ge, hinv2,
    by change ((Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).run
         dict (up.ops ++ dn.ops)).1 = dn.dict
       rw [StateTransitionSpec.run_append, hrun1, hrun2],
    by change (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).ValidHistory
         dict (up.ops ++ dn.ops)
       rw [StateTransitionSpec.validHistory_append, hrun1]
       exact ⟨hvh1, hvh2⟩,
    by change countInserts (up.ops ++ dn.ops) = (ivHat.b - up.b) + (dn.e - ivHat.e)
       rw [countInserts_append, hins1, hins2],
    by change countQueries (up.ops ++ dn.ops) = 0
       rw [countQueries_append, hqry1, hqry2],
    by change countDeletes (up.ops ++ dn.ops) = 0
       rw [countDeletes_append, hdel1, hdel2],
    by change up.steps + dn.steps ≤ 5 * ((ivHat.b - up.b) + (dn.e - ivHat.e)) + 2
       omega⟩

end Phase2

end Papers.arxiv_2505_15698
