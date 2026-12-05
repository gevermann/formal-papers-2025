module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hagit Attiya, Constantin Enea, Enrique
   Román-Calvo, "Arbitration-Free Consistency is Available (and Vice Versa)", arXiv:2510.21304,
   https://arxiv.org/abs/2510.21304. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21304.Implementations

import Mathlib.Tactic.Basic

/-!
# Available Causal Storage Implementation (Lemma 6.6)

This module constructs the purely local causal storage implementation `ccImpl O` for any
maximally-layered operation specification `O` and proves Lemma 6.6 of Attiya, Enea, and
Román-Calvo, *Arbitration-Free Consistency is Available (and Vice Versa)* (`arXiv:2510.21304`):
`ccImpl O` is an available `(CC, O)`-implementation.

## Main definitions

- `ccImpl`: available causal storage implementation for any maximally-layered `OpSpec`.

## Main results

- `ccImpl_isAvailable`: `ccImpl O` is available w.r.t. `O` (Definition 5.1).
- `ccImpl_isValid_cc`: `ccImpl O` is valid w.r.t. `(CC, O)`.
- `ccImpl_isAvailableImpl_cc`: Lemma 6.6 — `ccImpl O` is an available `(CC, O)`-implementation.
-/

public section

namespace Papers.arxiv_2510_21304

universe u₁ u₂ u₃ u₄ u₅

section CausalStorage

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- Local chronological order on a single replica's executed event list `l` augmented with
`Event.init` as the minimum element. -/
private def localOrd (l : List (Event Id Rep Op Obj Val))
    (a b : Event Id Rep Op Obj Val) : Prop :=
  (a = Event.init ∧ b ∈ l) ∨
  ∃ (i j : Fin l.length), i.val < j.val ∧ l[i] = a ∧ l[j] = b

/-- Local write context on object `x` for a replica with local event history `l`. -/
private def localWriteSet (l : List (Event Id Rep Op Obj Val)) (x : Obj) :
    Set (Event Id Rep Op Obj Val) :=
  { w | (w = Event.init ∨ w ∈ l) ∧ w.writes x }

/-- Local `wrMap` computed by `ccImpl` for operation `op` from replica history `l`. -/
private def ccWrMap (O : OpSpec Id Rep Op Obj Val) (l : List (Event Id Rep Op Obj Val))
    (op : Op) (x : Obj) : Set (Event Id Rep Op Obj Val) :=
  { w | O.readsOp op x ∧ w ∈ topLayers (localWriteSet l x) (localOrd l) O.layerBound }

/-- Local written-value function computed by `ccImpl` for `op` from replica history `l`. -/
private def ccWval (O : OpSpec Id Rep Op Obj Val) (l : List (Event Id Rep Op Obj Val))
    (op : Op) (x : Obj) : Option Val :=
  O.wspec op x (O.extract op x
    { p | p.1 ∈ ccWrMap O l op x ∧ p.1.wvalOf O.initVal x = some p.2 })

/-- State of `ccImpl`: per-replica chronological list of locally executed events. -/
private abbrev CCState (Id : Type u₁) (Rep : Type u₂) (Op : Type u₃)
    (Obj : Type u₄) (Val : Type u₅) : Type (max u₁ u₂ u₃ u₄ u₅) :=
  Rep → List (Event Id Rep Op Obj Val)

/-- Transition system of the purely-local causal storage implementation `ccImpl O` (Lemma 6.6). -/
private def ccLTS (O : OpSpec Id Rep Op Obj Val) :
    Cslib.LTS (CCState Id Rep Op Obj Val)
      (ImplAction Id Rep Op Obj Val (Event Id Rep Op Obj Val)) where
  Tr := fun s a s' ↦
    match a with
    | .exec (Event.invoke i r op w) wrMap =>
      op ∈ O.allowedOps ∧
      wrMap = ccWrMap O (s r) op ∧
      w = ccWval O (s r) op ∧
      (∀ r', (r' = r → s' r' = s r ++ [Event.invoke i r op w]) ∧ (r' ≠ r → s' r' = s r'))
    | _ => False

/-- Invariant of `ccLTS`: after trace `t`, for every replica `r`, `s r` consists of the executed
events on `r` in `t` in chronological order, and every action in `t` is an `.exec`. -/
private theorem ccLTS_state_invariant [DecidableEq Rep] {O : OpSpec Id Rep Op Obj Val}
    {t : List (ImplAction Id Rep Op Obj Val (Event Id Rep Op Obj Val))}
    {s : CCState Id Rep Op Obj Val}
    (hmtr : (ccLTS O).MTr (fun _ ↦ []) t s) :
    (∀ r, s r = (ImplAction.execEvents t).filter (fun e ↦ decide (e.rep? = some r))) ∧
    (∀ a ∈ t, ¬ a.isRecv) ∧
    (∀ (i : ℕ) (hi : i < t.length) (e : Event Id Rep Op Obj Val)
      (wrMap : Obj → Set (Event Id Rep Op Obj Val)),
      t[i]'hi = .exec e wrMap →
      ∃ (id' : Id) (r : Rep) (op : Op) (w : Obj → Option Val),
        e = Event.invoke id' r op w ∧
        op ∈ O.allowedOps ∧
        wrMap = ccWrMap O ((ImplAction.execEvents (t.take i)).filter
          (fun e' ↦ decide (e'.rep? = some r))) op ∧
        w = ccWval O ((ImplAction.execEvents (t.take i)).filter
          (fun e' ↦ decide (e'.rep? = some r))) op) := by
  suffices hgen : ∀ (t₁ t₂ : List (ImplAction Id Rep Op Obj Val (Event Id Rep Op Obj Val)))
      (s₁ s₂ : CCState Id Rep Op Obj Val),
      (ccLTS O).MTr s₁ t₂ s₂ →
      (∀ r, s₁ r = (ImplAction.execEvents t₁).filter (fun e ↦ decide (e.rep? = some r))) →
      (∀ a ∈ t₁, ¬ a.isRecv) →
      (∀ (i : ℕ) (hi : i < t₁.length) (e : Event Id Rep Op Obj Val)
        (wrMap : Obj → Set (Event Id Rep Op Obj Val)),
        t₁[i]'hi = .exec e wrMap →
        ∃ (id' : Id) (r : Rep) (op : Op) (w : Obj → Option Val),
          e = Event.invoke id' r op w ∧
          op ∈ O.allowedOps ∧
          wrMap = ccWrMap O ((ImplAction.execEvents (t₁.take i)).filter
            (fun e' ↦ decide (e'.rep? = some r))) op ∧
          w = ccWval O ((ImplAction.execEvents (t₁.take i)).filter
            (fun e' ↦ decide (e'.rep? = some r))) op) →
      (∀ r, s₂ r = (ImplAction.execEvents (t₁ ++ t₂)).filter (fun e ↦ decide (e.rep? = some r))) ∧
      (∀ a ∈ t₁ ++ t₂, ¬ a.isRecv) ∧
      (∀ (i : ℕ) (hi : i < (t₁ ++ t₂).length) (e : Event Id Rep Op Obj Val)
        (wrMap : Obj → Set (Event Id Rep Op Obj Val)),
        (t₁ ++ t₂)[i]'hi = .exec e wrMap →
        ∃ (id' : Id) (r : Rep) (op : Op) (w : Obj → Option Val),
          e = Event.invoke id' r op w ∧
          op ∈ O.allowedOps ∧
          wrMap = ccWrMap O ((ImplAction.execEvents ((t₁ ++ t₂).take i)).filter
            (fun e' ↦ decide (e'.rep? = some r))) op ∧
          w = ccWval O ((ImplAction.execEvents ((t₁ ++ t₂).take i)).filter
            (fun e' ↦ decide (e'.rep? = some r))) op) by
    simpa using hgen [] t (fun _ ↦ []) s hmtr (fun _ ↦ by simp)
      (fun _ h ↦ (List.not_mem_nil h).elim) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim)
  intro t₁ t₂ s₁ s₂ hmtr
  induction hmtr generalizing t₁ with
  | refl =>
    intro hs hnr hinv
    rw [List.append_nil]
    exact ⟨hs, hnr, hinv⟩
  | @stepL s₁ a s₂ t' s₃ htr hrest ih =>
    intro hs hnr hinv
    cases a with
    | send _ _ => exact htr.elim
    | recv _ _ => exact htr.elim
    | internal _ => exact htr.elim
    | exec e wrMap =>
      cases e with
      | init => exact htr.elim
      | invoke id₀ r₀ op₀ w₀ =>
        rcases htr with ⟨hop, hwr, hw, hs₂⟩
        have hstep := ih (t₁ ++ [ImplAction.exec (Event.invoke id₀ r₀ op₀ w₀) wrMap])
          (by
            intro r
            rw [ImplAction.execEvents_append, ImplAction.execEvents_cons_exec,
              ImplAction.execEvents_nil, List.filter_append]
            by_cases hr : r = r₀
            · subst hr
              rw [(hs₂ r).1 rfl, hs r]
              simp [Event.rep?_invoke]
            · rw [(hs₂ r).2 hr, hs r]
              simp [Event.rep?_invoke, Ne.symm hr])
          (by
            intro a ha
            rcases List.mem_append.mp ha with h1 | h2
            · exact hnr a h1
            · rw [List.mem_singleton] at h2
              subst h2
              exact ImplAction.isRecv_exec _ _)
          (by
            intro i hi e wr hget_i
            by_cases hlt : i < t₁.length
            · have hi' : t₁[i]'hlt = ImplAction.exec e wr := by
                have hget : (t₁ ++ [ImplAction.exec (Event.invoke id₀ r₀ op₀ w₀) wrMap])[i]'hi =
                    t₁[i]'hlt := List.getElem_append_left hlt
                exact hget.symm.trans hget_i
              have htake : (t₁ ++ [ImplAction.exec (Event.invoke id₀ r₀ op₀ w₀) wrMap]).take i =
                  t₁.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
              rw [htake]
              exact hinv i hlt e wr hi'
            · have heq_idx : i = t₁.length := by
                simp only [List.length_append, List.length_singleton] at hi
                omega
              have hi' : (t₁ ++ [ImplAction.exec (Event.invoke id₀ r₀ op₀ w₀) wrMap])[i]'hi =
                  ImplAction.exec (Event.invoke id₀ r₀ op₀ w₀) wrMap := by
                rw [List.getElem_append_right (by omega)]
                simp [heq_idx]
              have hact := hi'.symm.trans hget_i
              obtain ⟨heEq, hwrEq⟩ := ImplAction.exec.inj hact
              subst heEq hwrEq
              have htake : (t₁ ++ [ImplAction.exec (Event.invoke id₀ r₀ op₀ w₀) wrMap]).take i =
                  t₁ := by
                rw [heq_idx, List.take_left]
              refine ⟨id₀, r₀, op₀, w₀, rfl, hop, ?_, ?_⟩
              · rw [htake, ← hs r₀]; exact hwr
              · rw [htake, ← hs r₀]; exact hw)
        have hassoc : (t₁ ++ [ImplAction.exec (Event.invoke id₀ r₀ op₀ w₀) wrMap]) ++ t' =
            t₁ ++ ImplAction.exec (Event.invoke id₀ r₀ op₀ w₀) wrMap :: t' := by
          simp [List.append_assoc]
        rw [hassoc] at hstep
        exact hstep

/-- **Lemma 6.6 (Causal storage implementation `ccImpl`)**: A purely local causal storage
implementation for any maximally-layered operation specification `O`. -/
def ccImpl (O : OpSpec Id Rep Op Obj Val) : StorageImpl Id Rep Op Obj Val where
  State := CCState Id Rep Op Obj Val
  Msg := Event Id Rep Op Obj Val
  lts := ccLTS O
  init := fun _ ↦ []
  wr_causal := by
    classical
    intro t ⟨s, hmtr⟩ i e wrMap hi x w hw
    obtain ⟨_, hnr, hinv⟩ := ccLTS_state_invariant hmtr
    obtain ⟨id', r, op, wv, rfl, _, hwrEq, _⟩ := hinv i.val i.isLt e wrMap hi
    rw [hwrEq] at hw
    have hwmem := topLayers_subset _ _ _ hw.2
    refine ⟨hwmem.2, ?_⟩
    rcases hwmem.1 with rfl | hmem_filt
    · exact Or.inl rfl
    · right
      rw [List.mem_filter] at hmem_filt
      obtain ⟨hmem_take, hrep_dec⟩ := hmem_filt
      have hrep_w : w.rep? = some r := of_decide_eq_true hrep_dec
      obtain ⟨j₀, wrMap', hj₀⟩ := ImplAction.mem_execEvents_iff.mp hmem_take
      have hj_lt : j₀.val < i.val := lt_of_lt_of_le j₀.isLt (List.length_take_le _ _)
      have hj_lt_t : j₀.val < t.length := lt_trans hj_lt i.isLt
      have hj_eq : t[j₀.val]'hj_lt_t = .exec w wrMap' :=
        (List.getElem_take (h := j₀.isLt)).symm.trans hj₀
      refine ⟨⟨j₀.val, hj_lt_t⟩, wrMap', hj_eq, ?_⟩
      rw [actionPrecedes_no_recv_iff hnr]
      refine ⟨hj_lt, r, ?_, ?_⟩
      · change (t[j₀.val]'hj_lt_t).rep? = some r
        rw [hj_eq, ImplAction.rep?_exec]
        exact hrep_w
      · rw [hi, ImplAction.rep?_exec, Event.rep?_invoke]

/-- **Lemma 6.6 (Availability of `ccImpl`)**: `ccImpl O` is available w.r.t. `O`. -/
theorem ccImpl_isAvailable (O : OpSpec Id Rep Op Obj Val) : IsAvailable O (ccImpl O) := by
  classical
  rw [isAvailable_iff]
  intro P s q _ r ⟨i, op, w, q', htr⟩
  obtain ⟨i', r', op', w', hEq, hop⟩ := P.only_invoke q _ q' htr
  injection hEq with hi hr hop' hw'
  subst hi hr hop'
  let wrMap := ccWrMap O (s r) op
  let w_cc := ccWval O (s r) op
  obtain ⟨q'', htr''⟩ := P.receptive q i r op w q' htr w_cc
  let s' : CCState Id Rep Op Obj Val :=
    fun r'' ↦ if r'' = r then s r ++ [Event.invoke i r op w_cc] else s r''
  have htrI : (ccImpl O).lts.Tr s (.exec (Event.invoke i r op w_cc) wrMap) s' :=
    ⟨hop, rfl, rfl, fun r'' ↦ ⟨fun h ↦ by simp [s', h], fun h ↦ by simp [s', h]⟩⟩
  refine ⟨[.exec (Event.invoke i r op w_cc) wrMap], s', q'', Event.invoke i r op w_cc,
    Cslib.LTS.MTr.single _ ((asymmetricParallel_tr_exec).mpr ⟨htrI, htr''⟩), ?_, by simp,
    Event.rep?_invoke _ _ _ _⟩
  intro a ha
  rw [List.mem_singleton] at ha
  subst ha
  exact ImplAction.isRecv_exec _ _

/-- Helper: chronological order in `(execEvents (t.take i)).filter (rep? = some r)` agrees with
`traceOrder t` on elements of that filtered list. -/
private theorem localOrd_iff_traceOrder [DecidableEq Rep]
    {t : List (ImplAction Id Rep Op Obj Val (Event Id Rep Op Obj Val))}
    (ht : TraceWellFormed t) {i : Fin t.length} (r : Rep) {a b : Event Id Rep Op Obj Val}
    (ha : a = Event.init ∨ a ∈ (ImplAction.execEvents (t.take i.val)).filter
      (fun e ↦ decide (e.rep? = some r)))
    (hb : b = Event.init ∨ b ∈ (ImplAction.execEvents (t.take i.val)).filter
      (fun e ↦ decide (e.rep? = some r))) :
    localOrd ((ImplAction.execEvents (t.take i.val)).filter (fun e ↦ decide (e.rep? = some r)))
      a b ↔ traceOrder t a b := by
  let l := (ImplAction.execEvents (t.take i.val)).filter (fun e ↦ decide (e.rep? = some r))
  have h_sub_ord : ∀ (u : List (ImplAction Id Rep Op Obj Val (Event Id Rep Op Obj Val)))
      (p : Event Id Rep Op Obj Val → Bool)
      (hnd : ∀ (i₁ i₂ : Fin u.length) (e₁ e₂ : Event Id Rep Op Obj Val)
        (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
        u[i₁] = .exec e₁ w₁ → u[i₂] = .exec e₂ w₂ → e₁ = e₂ → i₁ = i₂)
      (x y : Event Id Rep Op Obj Val) (L : List (Event Id Rep Op Obj Val))
      (hL : L = (ImplAction.execEvents u).filter p),
      (∃ (k₁ k₂ : Fin L.length), k₁.val < k₂.val ∧ L[k₁] = x ∧ L[k₂] = y) ↔
      (p x = true ∧ p y = true ∧
        ∃ (j₁ j₂ : Fin u.length) (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
          j₁.val < j₂.val ∧ u[j₁] = .exec x w₁ ∧ u[j₂] = .exec y w₂) := by
    intro u p
    induction u with
    | nil =>
      intro _ x y L hL
      rw [ImplAction.execEvents_nil, List.filter_nil] at hL
      subst hL
      constructor
      · rintro ⟨k₁, _⟩; exact Fin.elim0 k₁
      · rintro ⟨_, _, j₁, _⟩; exact Fin.elim0 j₁
    | cons act us ih =>
      intro hnd x y L hL
      have hnd_tail : ∀ (i₁ i₂ : Fin us.length) (e₁ e₂ : Event Id Rep Op Obj Val)
          (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
          us[i₁] = .exec e₁ w₁ → us[i₂] = .exec e₂ w₂ → e₁ = e₂ → i₁ = i₂ := by
        intro i₁ i₂ e₁ e₂ w₁ w₂ h₁ h₂ heq
        exact Fin.succ_injective _ (hnd i₁.succ i₂.succ e₁ e₂ w₁ w₂ h₁ h₂ heq)
      cases act with
      | send r' m =>
        rw [ImplAction.execEvents_cons_send] at hL
        refine (ih hnd_tail x y L hL).trans ⟨?_, ?_⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          exact ⟨px, py, j₁.succ, j₂.succ, w₁, w₂, Nat.succ_lt_succ hlt, hj₁, hj₂⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          cases j₁ using Fin.cases with
          | zero => cases hj₁
          | succ j₁' =>
            cases j₂ using Fin.cases with
            | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
            | succ j₂' => exact ⟨px, py, j₁', j₂', w₁, w₂, Nat.lt_of_succ_lt_succ hlt, hj₁, hj₂⟩
      | recv r' m =>
        rw [ImplAction.execEvents_cons_recv] at hL
        refine (ih hnd_tail x y L hL).trans ⟨?_, ?_⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          exact ⟨px, py, j₁.succ, j₂.succ, w₁, w₂, Nat.succ_lt_succ hlt, hj₁, hj₂⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          cases j₁ using Fin.cases with
          | zero => cases hj₁
          | succ j₁' =>
            cases j₂ using Fin.cases with
            | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
            | succ j₂' => exact ⟨px, py, j₁', j₂', w₁, w₂, Nat.lt_of_succ_lt_succ hlt, hj₁, hj₂⟩
      | internal r' =>
        rw [ImplAction.execEvents_cons_internal] at hL
        refine (ih hnd_tail x y L hL).trans ⟨?_, ?_⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          exact ⟨px, py, j₁.succ, j₂.succ, w₁, w₂, Nat.succ_lt_succ hlt, hj₁, hj₂⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          cases j₁ using Fin.cases with
          | zero => cases hj₁
          | succ j₁' =>
            cases j₂ using Fin.cases with
            | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
            | succ j₂' => exact ⟨px, py, j₁', j₂', w₁, w₂, Nat.lt_of_succ_lt_succ hlt, hj₁, hj₂⟩
      | exec e₀ w₀ =>
        rw [ImplAction.execEvents_cons_exec, List.filter_cons] at hL
        by_cases hpe₀ : p e₀ = true
        · simp only [hpe₀, ↓reduceIte] at hL
          subst hL
          constructor
          · rintro ⟨k₁, k₂, hlt, hk₁, hk₂⟩
            cases k₁ using Fin.cases with
            | zero =>
              cases k₂ using Fin.cases with
              | zero => simp only [Fin.val_zero] at hlt; omega
              | succ k₂' =>
                change e₀ = x at hk₁
                change ((ImplAction.execEvents us).filter p)[k₂'] = y at hk₂
                subst hk₁
                have hymem : y ∈ (ImplAction.execEvents us).filter p := by
                  rw [← hk₂]; exact List.getElem_mem k₂'.isLt
                rw [List.mem_filter] at hymem
                obtain ⟨j₂', w₂, hj₂'⟩ := ImplAction.mem_execEvents_iff.mp hymem.1
                exact ⟨hpe₀, hymem.2, 0, j₂'.succ, w₀, w₂, Nat.zero_lt_succ _, rfl, hj₂'⟩
            | succ k₁' =>
              cases k₂ using Fin.cases with
              | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
              | succ k₂' =>
                obtain ⟨px, py, j₁', j₂', w₁, w₂, hlt', hj₁', hj₂'⟩ :=
                  (ih hnd_tail x y _ rfl).mp ⟨k₁', k₂', Nat.lt_of_succ_lt_succ hlt, hk₁, hk₂⟩
                exact ⟨px, py, j₁'.succ, j₂'.succ, w₁, w₂, Nat.succ_lt_succ hlt', hj₁', hj₂'⟩
          · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
            cases j₁ using Fin.cases with
            | zero =>
              cases j₂ using Fin.cases with
              | zero => simp only [Fin.val_zero] at hlt; omega
              | succ j₂' =>
                change ImplAction.exec e₀ w₀ = ImplAction.exec x w₁ at hj₁
                change us[j₂'] = ImplAction.exec y w₂ at hj₂
                have hx := (ImplAction.exec.inj hj₁).1
                subst hx
                have hymem : y ∈ (ImplAction.execEvents us).filter p :=
                  List.mem_filter.mpr ⟨ImplAction.mem_execEvents_iff.mpr ⟨j₂', w₂, hj₂⟩, py⟩
                obtain ⟨k₂', hk₂'lt, hk₂'eq⟩ := List.getElem_of_mem hymem
                exact ⟨0, ⟨k₂' + 1, Nat.succ_lt_succ hk₂'lt⟩, Nat.zero_lt_succ _, rfl, hk₂'eq⟩
            | succ j₁' =>
              cases j₂ using Fin.cases with
              | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
              | succ j₂' =>
                obtain ⟨k₁', k₂', hlt', hk₁', hk₂'⟩ := (ih hnd_tail x y _ rfl).mpr
                  ⟨px, py, j₁', j₂', w₁, w₂, Nat.lt_of_succ_lt_succ hlt, hj₁, hj₂⟩
                exact ⟨k₁'.succ, k₂'.succ, Nat.succ_lt_succ hlt', hk₁', hk₂'⟩
        · simp only [hpe₀] at hL
          refine (ih hnd_tail x y L hL).trans ⟨?_, ?_⟩
          · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
            exact ⟨px, py, j₁.succ, j₂.succ, w₁, w₂, Nat.succ_lt_succ hlt, hj₁, hj₂⟩
          · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
            cases j₁ using Fin.cases with
            | zero =>
              change ImplAction.exec e₀ w₀ = ImplAction.exec x w₁ at hj₁
              have := (ImplAction.exec.inj hj₁).1
              subst this
              exact (hpe₀ px).elim
            | succ j₁' =>
              cases j₂ using Fin.cases with
              | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
              | succ j₂' =>
                exact ⟨px, py, j₁', j₂', w₁, w₂, Nat.lt_of_succ_lt_succ hlt, hj₁, hj₂⟩
  have hnd_take : ∀ (i₁ i₂ : Fin (t.take i.val).length) (e₁ e₂ : Event Id Rep Op Obj Val)
      (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
      (t.take i.val)[i₁] = .exec e₁ w₁ → (t.take i.val)[i₂] = .exec e₂ w₂ → e₁ = e₂ → i₁ = i₂ := by
    intro i₁ i₂ e₁ e₂ w₁ w₂ h₁ h₂ heq
    have hlt₁ : i₁.val < t.length :=
      lt_trans (lt_of_lt_of_le i₁.isLt (List.length_take_le _ _)) i.isLt
    have hlt₂ : i₂.val < t.length :=
      lt_trans (lt_of_lt_of_le i₂.isLt (List.length_take_le _ _)) i.isLt
    have ht₁ : t[i₁.val]'hlt₁ = .exec e₁ w₁ := (List.getElem_take (h := i₁.isLt)).symm.trans h₁
    have ht₂ : t[i₂.val]'hlt₂ = .exec e₂ w₂ := (List.getElem_take (h := i₂.isLt)).symm.trans h₂
    have hEq := ht.unique_ids ⟨i₁.val, hlt₁⟩ ⟨i₂.val, hlt₂⟩ e₁ e₂ w₁ w₂ ht₁ ht₂
      (congrArg Event.id? heq)
    injection hEq with hval
    exact Fin.ext hval
  have h_in_t : ∀ e ∈ l, ∃ (j : Fin t.length) (w : Obj → Set (Event Id Rep Op Obj Val)),
      j.val < i.val ∧ t[j] = .exec e w ∧ e.rep? = some r := by
    intro e he
    rw [List.mem_filter] at he
    obtain ⟨j₀, w, hj₀⟩ := ImplAction.mem_execEvents_iff.mp he.1
    have hjlt : j₀.val < i.val := lt_of_lt_of_le j₀.isLt (List.length_take_le _ _)
    have hjt : j₀.val < t.length := lt_trans hjlt i.isLt
    have hjEq : t[j₀.val]'hjt = .exec e w := (List.getElem_take (h := j₀.isLt)).symm.trans hj₀
    exact ⟨⟨j₀.val, hjt⟩, w, hjlt, hjEq, of_decide_eq_true he.2⟩
  rw [traceOrder_iff]
  constructor
  · rintro (⟨rfl, hbl⟩ | hpair)
    · obtain ⟨j, w, _, hj, _⟩ := h_in_t b hbl
      exact Or.inl ⟨rfl, mem_traceEvents_iff.mpr (Or.inr (ImplAction.mem_execEvents_iff.mpr
        ⟨j, w, hj⟩)), ht.no_init j b w hj⟩
    · obtain ⟨_, _, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩ :=
        (h_sub_ord (t.take i.val) (fun e ↦ decide (e.rep? = some r)) hnd_take a b _ rfl).mp hpair
      have hlt₁ : j₁.val < t.length :=
        lt_trans (lt_of_lt_of_le j₁.isLt (List.length_take_le _ _)) i.isLt
      have hlt₂ : j₂.val < t.length :=
        lt_trans (lt_of_lt_of_le j₂.isLt (List.length_take_le _ _)) i.isLt
      have ht₁ : t[j₁.val]'hlt₁ = .exec a w₁ := (List.getElem_take (h := j₁.isLt)).symm.trans hj₁
      have ht₂ : t[j₂.val]'hlt₂ = .exec b w₂ := (List.getElem_take (h := j₂.isLt)).symm.trans hj₂
      exact Or.inr ⟨⟨j₁.val, hlt₁⟩, ⟨j₂.val, hlt₂⟩, w₁, w₂, hlt, ht₁, ht₂⟩
  · rintro (⟨rfl, _, hbne⟩ | ⟨j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩)
    · exact Or.inl ⟨rfl, hb.resolve_left hbne⟩
    · have hane : a ≠ Event.init := ht.no_init j₁ a w₁ hj₁
      have hbne : b ≠ Event.init := ht.no_init j₂ b w₂ hj₂
      obtain ⟨j₁', w₁', hj₁lt, hj₁', har⟩ := h_in_t a (ha.resolve_left hane)
      obtain ⟨j₂', w₂', hj₂lt, hj₂', hbr⟩ := h_in_t b (hb.resolve_left hbne)
      have h1 : j₁ = j₁' := ht.unique_ids j₁ j₁' a a w₁ w₁' hj₁ hj₁' rfl
      have h2 : j₂ = j₂' := ht.unique_ids j₂ j₂' b b w₂ w₂' hj₂ hj₂' rfl
      subst h1 h2
      have hlen_take : (t.take i.val).length = i.val := List.length_take_of_le (Nat.le_of_lt i.isLt)
      have h1_lt : j₁.val < (t.take i.val).length := by omega
      have h2_lt : j₂.val < (t.take i.val).length := by omega
      right
      apply (h_sub_ord (t.take i.val) (fun e ↦ decide (e.rep? = some r)) hnd_take a b _ rfl).mpr
      refine ⟨decide_eq_true har, decide_eq_true hbr,
        ⟨j₁.val, h1_lt⟩, ⟨j₂.val, h2_lt⟩, w₁, w₂, hlt, ?_, ?_⟩
      · exact (List.getElem_take (h := h1_lt)).trans hj₁
      · exact (List.getElem_take (h := h2_lt)).trans hj₂

/-- **Lemma 6.6 (Validity of `ccImpl`)**: `ccImpl O` is a valid `(CC, O)`-implementation for every
maximally-layered operation specification `O`. -/
theorem ccImpl_isValid_cc (O : OpSpec Id Rep Op Obj Val) :
    IsValidImpl ConsistencyModel.CC O (ccImpl O) := by
  classical
  rw [isValidImpl_iff]
  intro P t ht
  dsimp only [ccImpl] at t ht ⊢
  obtain ⟨⟨s, q⟩, hmtr⟩ := ht
  have hImtr : (ccLTS O).MTr (fun _ ↦ []) t s := asymmetricParallel_proj_impl hmtr
  obtain ⟨_, hnr, hinv⟩ := ccLTS_state_invariant hImtr
  have hwf : TraceWellFormed t := traceWellFormed_of_parallel (ccImpl O) P ⟨(s, q), hmtr⟩
  let ξ := traceDefaultExec t hwf
  have hev_eq : ξ.events = traceEvents t := by simp [ξ]
  have hso_eq : ξ.so = traceSo t := by simp [ξ]
  have hwr_eq : ξ.wr = traceWr t := by simp [ξ]
  have har_eq : ξ.ar = traceOrder t := by simp [ξ]
  refine ⟨ξ, isInducedExec_traceDefaultExec t hwf, OpSpec.isValidExec_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · -- (1) Every event in `ξ` belongs to `O.MemEvent`.
    intro e he
    have he' : e ∈ traceEvents t := hev_eq ▸ he
    rcases mem_traceEvents_iff.mp he' with rfl | heExec
    · exact OpSpec.memEvent_init O
    · obtain ⟨i, wrMap, hi⟩ := ImplAction.mem_execEvents_iff.mp heExec
      obtain ⟨id', r, op, w, rfl, hop, _, _⟩ := hinv i.val i.isLt e wrMap hi
      exact (OpSpec.memEvent_invoke O id' r op w).mpr hop
  · -- (2) Every `ξ.wr x e` equals `O.rspec e x (ctxt CC ξ x e)`.
    intro e he x
    have he' : e ∈ traceEvents t := hev_eq ▸ he
    rcases mem_traceEvents_iff.mp he' with rfl | heExec
    · rw [OpSpec.rspec_init]
      exact ξ.wr_init x
    · obtain ⟨i, wrMap, hi⟩ := ImplAction.mem_execEvents_iff.mp heExec
      obtain ⟨id', r, op, w, rfl, _, hwrEq, _⟩ := hinv i.val i.isLt e wrMap hi
      have hwr_e : ξ.wr x (Event.invoke id' r op w) = wrMap x := by
        ext u
        rw [hwr_eq, mem_traceWr_iff]
        constructor
        · rintro ⟨j, wrMap', hj, hu⟩
          have hij : i = j := hwf.unique_ids i j _ _ wrMap wrMap' hi hj rfl
          subst hij
          rw [hi] at hj
          exact (ImplAction.exec.inj hj).2 ▸ hu
        · intro hu
          exact ⟨i, wrMap, hi, hu⟩
      rw [hwr_e, hwrEq]
      let l := (ImplAction.execEvents (t.take i.val)).filter (fun e' ↦ decide (e'.rep? = some r))
      by_cases hread : O.readsOp op x
      · have hccEq :
            ccWrMap O l op x = topLayers (localWriteSet l x) (localOrd l) O.layerBound := by
          ext u
          simp [ccWrMap, hread]
        change ccWrMap O l op x = _
        rw [hccEq, OpSpec.rspec_invoke_of_reads O hread, OpSpec.layerOrder_rel_ctxt,
          ConsistencyModel.ctxt_events]
        have hrb_eq_so : ξ.rb = ξ.so :=
          (isInducedExec_traceDefaultExec t hwf).rb_eq_so_of_no_recv hnr
        have htg_so : ∀ {a b}, Relation.TransGen ξ.so a b → ξ.so a b := by
          intro a b h
          induction h with
          | single h' => exact h'
          | tail _ h' ih => exact ξ.so_trans _ _ _ ih h'
        have hset : localWriteSet l x =
            ConsistencyModel.ctxtSet ConsistencyModel.CC ξ x (Event.invoke id' r op w) := by
          ext u
          rw [ConsistencyModel.mem_ctxtSet_CC_iff]
          constructor
          · rintro ⟨hu | hu, huw⟩
            · subst hu
              refine ⟨ξ.init_mem, huw, Relation.TransGen.single ?_⟩
              rw [hrb_eq_so]
              exact ξ.so_init _ he (fun h ↦ by cases h)
            · rw [List.mem_filter] at hu
              obtain ⟨j₀, wrMap', hj₀⟩ := ImplAction.mem_execEvents_iff.mp hu.1
              have hjlt : j₀.val < i.val := lt_of_lt_of_le j₀.isLt (List.length_take_le _ _)
              have hjt : j₀.val < t.length := lt_trans hjlt i.isLt
              have hjEq : t[j₀.val]'hjt = .exec u wrMap' :=
                (List.getElem_take (h := j₀.isLt)).symm.trans hj₀
              have huMem : u ∈ ξ.events := hev_eq.symm ▸ mem_traceEvents_iff.mpr
                (Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨⟨j₀.val, hjt⟩, wrMap', hjEq⟩))
              refine ⟨huMem, huw, Relation.TransGen.single ?_⟩
              rw [hrb_eq_so, hso_eq, traceSo_iff]
              exact Or.inr ⟨⟨j₀.val, hjt⟩, i, wrMap', wrMap, r, hjlt, hjEq, hi,
                of_decide_eq_true hu.2, Event.rep?_invoke _ _ _ _⟩
          · rintro ⟨huE, huw, hrb⟩
            have hso : ξ.so u (Event.invoke id' r op w) := htg_so (hrb_eq_so ▸ hrb)
            have hso' : traceSo t u (Event.invoke id' r op w) := hso_eq ▸ hso
            refine ⟨?_, huw⟩
            rcases traceSo_iff.mp hso' with
                ⟨rfl, _, _⟩ | ⟨j, i', w₁, w₂, r', hlt, hj, hi', hur', hrr'⟩
            · exact Or.inl rfl
            · have hii' : i = i' := hwf.unique_ids i i' _ _ wrMap w₂ hi hi' rfl
              subst hii'
              rw [Event.rep?_invoke] at hrr'
              have hrEq : r' = r := (Option.some.inj hrr').symm
              subst hrEq
              right
              rw [List.mem_filter]
              refine ⟨ImplAction.mem_execEvents_iff.mpr ?_, decide_eq_true hur'⟩
              have hlen_take : (t.take i.val).length = i.val :=
                List.length_take_of_le (Nat.le_of_lt i.isLt)
              have hj_lt_take : j.val < (t.take i.val).length := by omega
              exact ⟨⟨j.val, hj_lt_take⟩, w₁, (List.getElem_take (h := hj_lt_take)).trans hj⟩
        rw [← hset]
        have hrel_eq : ∀ a ∈ localWriteSet l x, ∀ b ∈ localWriteSet l x,
            localOrd l a b ↔ OpSpec.execRel ξ O.layerOrder a b := by
          intro a ha b hb
          have hord := localOrd_iff_traceOrder hwf r ha.1 hb.1
          cases hlo : O.layerOrder with
          | ar =>
            rw [OpSpec.execRel_ar, har_eq]
            exact hord
          | rbTrans =>
            rw [hord, OpSpec.execRel_rbTrans, hrb_eq_so]
            constructor
            · intro hto
              apply Relation.TransGen.single
              rw [hso_eq, traceSo_iff]
              rcases traceOrder_iff.mp hto with hinit | ⟨j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
              · exact Or.inl hinit
              · have hane : a ≠ Event.init := hwf.no_init j₁ a w₁ hj₁
                have hbne : b ≠ Event.init := hwf.no_init j₂ b w₂ hj₂
                have har : a.rep? = some r :=
                  of_decide_eq_true (List.mem_filter.mp (ha.1.resolve_left hane)).2
                have hbr : b.rep? = some r :=
                  of_decide_eq_true (List.mem_filter.mp (hb.1.resolve_left hbne)).2
                exact Or.inr ⟨j₁, j₂, w₁, w₂, r, hlt, hj₁, hj₂, har, hbr⟩
            · intro htg
              exact traceRb_sub_traceOrder (traceSo_sub_traceRb (hso_eq ▸ htg_so htg))
        exact topLayers_congr hrel_eq O.layerBound
      · rw [OpSpec.rspec_invoke_of_not_reads O hread]
        ext u
        simp [ccWrMap, hread]
  · -- (3) Every event's `wvalOf` matches `O.expectedWval`.
    intro e he x
    have he' : e ∈ traceEvents t := hev_eq ▸ he
    rcases mem_traceEvents_iff.mp he' with rfl | heExec
    · rw [Event.wvalOf_init, OpSpec.expectedWval_init]
    · obtain ⟨i, wrMap, hi⟩ := ImplAction.mem_execEvents_iff.mp heExec
      obtain ⟨id', r, op, w, rfl, _, hwrEq, hwEq⟩ := hinv i.val i.isLt e wrMap hi
      have hwr_e : ξ.wr x (Event.invoke id' r op w) = wrMap x := by
        ext u
        rw [hwr_eq, mem_traceWr_iff]
        constructor
        · rintro ⟨j, wrMap', hj, hu⟩
          have hij : i = j := hwf.unique_ids i j _ _ wrMap wrMap' hi hj rfl
          subst hij
          rw [hi] at hj
          exact (ImplAction.exec.inj hj).2 ▸ hu
        · intro hu
          exact ⟨i, wrMap, hi, hu⟩
      have hpairs : O.readPairs ξ x (Event.invoke id' r op w) =
          { p | p.1 ∈ ccWrMap O ((ImplAction.execEvents (t.take i.val)).filter
              (fun e' ↦ decide (e'.rep? = some r))) op x ∧ p.1.wvalOf O.initVal x = some p.2 } := by
        ext p
        rw [OpSpec.mem_readPairs_iff, hwr_e, hwrEq]
        rfl
      rw [Event.wvalOf_invoke, OpSpec.expectedWval_invoke, hpairs, hwEq, ccWval]

/-- **Lemma 6.6 (Combined)**: `ccImpl O` is an available `(CC, O)`-implementation. -/
theorem ccImpl_isAvailableImpl_cc (O : OpSpec Id Rep Op Obj Val) :
    IsAvailableImpl ConsistencyModel.CC O (ccImpl O) :=
  isAvailableImpl_iff.mpr ⟨ccImpl_isValid_cc O, ccImpl_isAvailable O⟩

end CausalStorage

end Papers.arxiv_2510_21304
