module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Combinatorics of
   Palindromes", arXiv:2507.13671, https://arxiv.org/abs/2507.13671. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2507_13671.DuplicationTrees
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counter Arrays, Bijection `r_{n+1} = σ_n`, and Recurrence Formula

This module formalizes counter arrays (`def:counter-array`, `main.tex:281-292`), their explicit
bijection with rooted tandem duplication trees (`lem:dup-eq-count`, `main.tex:302-307, 433-459`),
and the recurrence formula for `r_n` (`main.tex:244-252`, Gascuel–Bertrand–Element 2005) from
Michael Itzhaki, *Combinatorics of Palindromes* (`arXiv:2507.13671`).

## Main definitions

* `Papers.arxiv_2507_13671.IsCounterArray`, `Papers.arxiv_2507_13671.CounterArray`: counter
  arrays of length `n` (`def:counter-array`).
* `Papers.arxiv_2507_13671.counterArrayCount`: the count `σ_n` of counter arrays of length `n`.
* `Papers.arxiv_2507_13671.rootedDuplicationTreeCount`: the count `r_n` of distinct rooted
  tandem duplication trees with `n` leaves.
* `Papers.arxiv_2507_13671.rootedDuplicationTreeEquivCounterArray`: explicit equivalence
  `RootedDuplicationTree (n + 1) ≃ CounterArray n`.

## Main results

* `Papers.arxiv_2507_13671.rootedDuplicationTreeCount_eq_counterArrayCount`:
  `r_{n+1} = σ_n` (`lem:dup-eq-count`, `main.tex:302-307`).
* `Papers.arxiv_2507_13671.rootedDuplicationTreeCount_recurrence`:
  `r_1 = r_2 = 1` and `r_n = ∑_{k=1}^{⌊(n+1)/3⌋} (-1)^{k+1} C(n + 1 - 2k, k) r_{n-k}` for
  `n ≥ 3` (`main.tex:244-252`).
-/

public section

namespace Papers.arxiv_2507_13671

/-! ### Definition `def:counter-array`: Counter Arrays -/

/-- **Definition `def:counter-array`** (`main.tex:281-292`): a list `a = (a₁, …, aₙ)` of positive
integers satisfying `1 ≤ aᵢ ≤ i` and `aᵢ₊₁ ≥ aᵢ - 1` (written in `ℕ` as `aᵢ ≤ aᵢ₊₁ + 1`). -/
def IsCounterArray (a : List ℕ) : Prop :=
  (∀ i (hi : i < a.length), 1 ≤ a[i] ∧ a[i] ≤ i + 1) ∧
  (∀ i (hi : i + 1 < a.length), a[i]'(by omega) ≤ a[i + 1]'hi + 1)

theorem isCounterArray_iff (a : List ℕ) :
    IsCounterArray a ↔
      (∀ i (hi : i < a.length), 1 ≤ a[i] ∧ a[i] ≤ i + 1) ∧
      (∀ i (hi : i + 1 < a.length), a[i]'(by omega) ≤ a[i + 1]'hi + 1) := Iff.rfl

/-- A counter array of length `n` (`def:counter-array`, `main.tex:281-292`). -/
@[ext]
structure CounterArray (n : ℕ) where
  /-- The underlying list of `n` positive integer entries. -/
  entries : List ℕ
  /-- Length equals `n`. -/
  length_eq : entries.length = n
  /-- Counter-array inequalities hold. -/
  valid : IsCounterArray entries
  deriving DecidableEq

/-- `CounterArray n` is finite (embeds into `Fin n → Fin (n + 1)`). -/
noncomputable instance instFintypeCounterArray (n : ℕ) : Fintype (CounterArray n) := by
  classical
  refine Fintype.ofInjective (fun (c : CounterArray n) (i : Fin n) =>
      (⟨c.entries[i.1]'(by rw [c.length_eq]; exact i.2), by
        have hb := (c.valid.1 i.1 (by rw [c.length_eq]; exact i.2)).2
        omega⟩ : Fin (n + 1))) ?_
  intro c₁ c₂ h
  ext1
  apply List.ext_getElem (c₁.length_eq.trans c₂.length_eq.symm)
  intro i hi1 hi2
  have hfn := congrFun h ⟨i, c₁.length_eq ▸ hi1⟩
  exact Fin.mk.inj hfn

/-- The number `σ_n` of counter arrays of length `n` (`def:counter-array`, `main.tex:290-291`). -/
noncomputable def counterArrayCount (n : ℕ) : ℕ := Fintype.card (CounterArray n)

theorem counterArrayCount_eq_card (n : ℕ) :
    counterArrayCount n = Fintype.card (CounterArray n) := by rfl

/-! ### Encoding and Decoding Between Ordered Event Decompositions and Counter Arrays -/

/-- Encode a single duplication event `e = (start, len)` as the strictly decreasing 1-indexed list
`[start + len, start + len - 1, …, start + 1]` (`main.tex:438-440`). -/
def encodeEvent (e : DuplicationEvent) : List ℕ :=
  List.ofFn (n := e.len) fun i => e.start + e.len - i.1

theorem length_encodeEvent (e : DuplicationEvent) : (encodeEvent e).length = e.len := by
  simp only [encodeEvent, List.length_ofFn]

theorem getElem_encodeEvent (e : DuplicationEvent) {i : ℕ} (hi : i < (encodeEvent e).length) :
    (encodeEvent e)[i] = e.start + e.len - i := by
  simp only [encodeEvent, List.getElem_ofFn]

/-- Encode a list of duplication events as a counter array (`main.tex:438-440`). -/
def encodeEvents (es : List DuplicationEvent) : List ℕ :=
  (es.map encodeEvent).flatten

private theorem encodeEvents_cons (e : DuplicationEvent) (es : List DuplicationEvent) :
    encodeEvents (e :: es) = encodeEvent e ++ encodeEvents es := by
  simp only [encodeEvents, List.map_cons, List.flatten_cons]

/-- Helper to decode a counter array by splitting into maximal consecutive `-1` runs
(`main.tex:450-455`). Here `hi` is the top (1-indexed) of the current run and `lo` is the current
bottom (1-indexed) with `1 ≤ lo ≤ hi`. -/
def decodeCounterAux : ℕ → ℕ → List ℕ → List DuplicationEvent
  | hi, lo, [] => [⟨lo - 1, hi - lo + 1, Nat.succ_pos _⟩]
  | hi, lo, x :: xs =>
    if x + 1 = lo then decodeCounterAux hi x xs
    else ⟨lo - 1, hi - lo + 1, Nat.succ_pos _⟩ :: decodeCounterAux x x xs

/-- Decode a counter array into its ordered list of duplication events (`main.tex:450-455`). -/
def decodeCounter : List ℕ → List DuplicationEvent
  | [] => []
  | x :: xs => decodeCounterAux x x xs

private theorem encodeEvents_length {m n : ℕ} {es : List DuplicationEvent}
    (hvs : ValidEventSeq m es n) : (encodeEvents es).length + m = n := by
  induction es generalizing m with
  | nil =>
    have hmn : m = n := validEventSeq_nil_iff.mp hvs
    simp only [encodeEvents, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add, hmn]
  | cons e es ih =>
    obtain ⟨_, hrest⟩ := validEventSeq_cons_iff.mp hvs
    have hih := ih hrest
    simp only [encodeEvents, List.map_cons, List.flatten_cons, List.length_append,
      length_encodeEvent] at hih ⊢
    omega

private theorem encodeEvents_isCounterArray {n : ℕ} {es : List DuplicationEvent}
    (hvs : ValidEventSeq 1 es (n + 1)) (hchain : es.IsChain DuplicationEvent.eventLe) :
    IsCounterArray (encodeEvents es) := by
  have hgen : ∀ (m k : ℕ) (l : List DuplicationEvent),
      1 ≤ m → ValidEventSeq m l k → l.IsChain DuplicationEvent.eventLe →
      (∀ i (hi : i < (encodeEvents l).length),
        1 ≤ (encodeEvents l)[i] ∧ (encodeEvents l)[i] ≤ m + i) ∧
      (∀ i (hi : i + 1 < (encodeEvents l).length),
        (encodeEvents l)[i]'(by omega) ≤ (encodeEvents l)[i + 1]'hi + 1) ∧
      (∀ e l', l = e :: l' →
        ∀ hi : 0 < (encodeEvents l).length, (encodeEvents l)[0]'hi = e.start + e.len) := by
    intro m k l hm hvs' hch'
    induction l generalizing m with
    | nil =>
      refine ⟨fun i hi => by simp only [encodeEvents, List.map_nil, List.flatten_nil,
          List.length_nil] at hi; omega,
        fun i hi => by simp only [encodeEvents, List.map_nil, List.flatten_nil,
          List.length_nil] at hi; omega,
        fun _ _ h => by cases h⟩
    | cons e ls ih =>
      obtain ⟨he_val, hvs_ls⟩ := validEventSeq_cons_iff.mp hvs'
      rw [DuplicationEvent.validOn_iff] at he_val
      have he_pos := e.len_pos
      have hch_ls : ls.IsChain DuplicationEvent.eventLe := hch'.tail
      obtain ⟨hbound_ls, hstep_ls, hhead_ls⟩ := ih (m + e.len) (by omega) hvs_ls hch_ls
      have hcons_eq : encodeEvents (e :: ls) = encodeEvent e ++ encodeEvents ls := by
        simp only [encodeEvents, List.map_cons, List.flatten_cons]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have hi' : i < (encodeEvent e ++ encodeEvents ls).length := by rwa [← hcons_eq]
        have hget : (encodeEvents (e :: ls))[i]'hi = (encodeEvent e ++ encodeEvents ls)[i]'hi' := by
          simp only [hcons_eq]
        rw [hget, List.getElem_append]
        split_ifs with hlt
        · rw [getElem_encodeEvent e hlt]
          rw [length_encodeEvent] at hlt
          omega
        · rw [length_encodeEvent] at hlt
          have hsub : i - e.len < (encodeEvents ls).length := by
            rw [List.length_append, length_encodeEvent] at hi'; omega
          have hb := hbound_ls (i - e.len) hsub
          have hidx_eq : i - (encodeEvent e).length = i - e.len := by rw [length_encodeEvent]
          simp only [hidx_eq]
          omega
      · intro i hi
        have hi1' : i < (encodeEvent e ++ encodeEvents ls).length := by
          rw [← hcons_eq]; omega
        have hi2' : i + 1 < (encodeEvent e ++ encodeEvents ls).length := by
          rwa [← hcons_eq]
        have hg1 : (encodeEvents (e :: ls))[i]'(by omega) =
            (encodeEvent e ++ encodeEvents ls)[i]'hi1' := by simp only [hcons_eq]
        have hg2 : (encodeEvents (e :: ls))[i + 1]'hi =
            (encodeEvent e ++ encodeEvents ls)[i + 1]'hi2' := by simp only [hcons_eq]
        rw [hg1, hg2, List.getElem_append, List.getElem_append]
        split_ifs with h1 h2 h2
        · rw [getElem_encodeEvent e h1, getElem_encodeEvent e h2]
          rw [length_encodeEvent] at h2; omega
        · rw [getElem_encodeEvent e h1]
          rw [length_encodeEvent] at h1 h2
          cases ls with
          | nil =>
            simp only [encodeEvents, List.map_nil, List.flatten_nil, List.length_append,
              length_encodeEvent, List.length_nil] at hi2'
            omega
          | cons e₂ ls₂ =>
            have hle_e : e.eventLe e₂ := (List.isChain_cons_cons.mp hch').1
            rw [DuplicationEvent.eventLe_iff] at hle_e
            have hh0 := hhead_ls e₂ ls₂ rfl (by
              simp only [encodeEvents, List.map_cons, List.flatten_cons, List.length_append,
                length_encodeEvent]; have := e₂.len_pos; omega)
            have hidx0 : i + 1 - (encodeEvent e).length = 0 := by rw [length_encodeEvent]; omega
            simp only [hidx0, hh0]
            have := e₂.len_pos
            omega
        · omega
        · rw [length_encodeEvent] at h1 h2
          have hsub : i - e.len + 1 < (encodeEvents ls).length := by
            rw [List.length_append, length_encodeEvent] at hi2'; omega
          have hs := hstep_ls (i - e.len) hsub
          have heq1 : i + 1 - (encodeEvent e).length = i - e.len + 1 := by
            rw [length_encodeEvent]; omega
          have heq2 : i - (encodeEvent e).length = i - e.len := by
            rw [length_encodeEvent]
          simp only [heq1, heq2]
          exact hs
      · intro e₀ l' heq hi
        cases heq
        have hi' : 0 < (encodeEvent e ++ encodeEvents ls).length := by rwa [← hcons_eq]
        have hg : (encodeEvents (e :: ls))[0]'hi = (encodeEvent e ++ encodeEvents ls)[0]'hi' := by
          simp only [hcons_eq]
        rw [hg, List.getElem_append_left (by rw [length_encodeEvent]; exact he_pos),
          getElem_encodeEvent e (by rw [length_encodeEvent]; exact he_pos), Nat.sub_zero]
  have h := hgen 1 (n + 1) es le_rfl hvs hchain
  exact ⟨fun i hi => by have := h.1 i hi; omega, h.2.1⟩

private theorem decodeCounterAux_encodeEvent_append (hi lo : ℕ)
    (e : DuplicationEvent) (rest : List ℕ) :
    (∀ _ : e.start + e.len + 1 = lo,
      decodeCounterAux hi lo (encodeEvent e ++ rest) =
        decodeCounterAux hi (e.start + 1) rest) ∧
    (∀ _ : e.start + e.len + 1 ≠ lo,
      decodeCounterAux hi lo (encodeEvent e ++ rest) =
        ⟨lo - 1, hi - lo + 1, Nat.succ_pos _⟩ ::
          decodeCounterAux (e.start + e.len) (e.start + 1) rest) := by
  have hrun : ∀ (k : ℕ) (top cur : ℕ) (s : ℕ) (r : List ℕ),
      decodeCounterAux top cur
        (List.ofFn (n := k) (fun i : Fin k => s + k - i.1) ++ r) =
      if k = 0 then decodeCounterAux top cur r
      else if s + k + 1 = cur then decodeCounterAux top (s + 1) r
      else ⟨cur - 1, top - cur + 1, Nat.succ_pos _⟩ :: decodeCounterAux (s + k) (s + 1) r := by
    intro k
    induction k with
    | zero =>
      intro top cur s r
      simp only [List.ofFn_zero, List.nil_append, ↓reduceIte]
    | succ k ih =>
      intro top cur s r
      have hofFn : List.ofFn (n := k + 1) (fun i : Fin (k + 1) => s + (k + 1) - i.1) =
          (s + (k + 1)) :: List.ofFn (n := k) (fun i : Fin k => s + k - i.1) := by
        rw [List.ofFn_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
        congr 1
        congr 1
        funext i; omega
      rw [hofFn, List.cons_append, decodeCounterAux]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      split_ifs with hstep
      · rw [ih top (s + (k + 1)) s r]
        cases k with
        | zero => simp only [↓reduceIte]
        | succ k' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            show s + (k' + 1) + 1 = s + (k' + 1 + 1) by omega]
      · rw [ih (s + (k + 1)) (s + (k + 1)) s r]
        cases k with
        | zero => simp only [↓reduceIte]
        | succ k' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            show s + (k' + 1) + 1 = s + (k' + 1 + 1) by omega]
  have hrun_e := hrun e.len hi lo e.start rest
  have hne : e.len ≠ 0 := by have := e.len_pos; omega
  simp only [encodeEvent, hne, ↓reduceIte] at hrun_e ⊢
  constructor
  · intro h; simp only [hrun_e, h, ↓reduceIte]
  · intro h; simp only [hrun_e, h, ↓reduceIte]

private theorem decode_encodeEvents {es : List DuplicationEvent}
    (hchain : es.IsChain DuplicationEvent.eventLe) :
    decodeCounter (encodeEvents es) = es := by
  have haux : ∀ (e : DuplicationEvent) (ls : List DuplicationEvent),
      (e :: ls).IsChain DuplicationEvent.eventLe →
      decodeCounterAux (e.start + e.len) (e.start + 1) (encodeEvents ls) = e :: ls := by
    intro e ls
    induction ls generalizing e with
    | nil =>
      intro _
      simp only [encodeEvents, List.map_nil, List.flatten_nil, decodeCounterAux]
      congr 1
      ext
      · dsimp only; omega
      · dsimp only; have := e.len_pos; omega
    | cons e₂ ls₂ ih =>
      intro hch
      have hle := (List.isChain_cons_cons.mp hch).1
      rw [DuplicationEvent.eventLe_iff] at hle
      have hne : e₂.start + e₂.len + 1 ≠ e.start + 1 := by
        have := e₂.len_pos; omega
      rw [encodeEvents_cons,
        (decodeCounterAux_encodeEvent_append (e.start + e.len) (e.start + 1)
          e₂ (encodeEvents ls₂)).2 hne]
      congr 1
      · ext
        · dsimp only; omega
        · dsimp only; have := e.len_pos; omega
      · exact ih e₂ hch.tail
  cases es with
  | nil => rfl
  | cons e ls =>
    rw [encodeEvents_cons]
    have hcons : encodeEvent e = (e.start + e.len) ::
        List.ofFn (n := e.len - 1) (fun i : Fin (e.len - 1) => e.start + (e.len - 1) - i.1) := by
      conv_lhs => rw [encodeEvent]
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_cons]; have := e.len_pos; omega
      · intro i hi1 hi2
        cases i with
        | zero => simp only [List.getElem_ofFn, Nat.sub_zero, List.getElem_cons_zero]
        | succ i' =>
          simp only [List.getElem_ofFn, List.getElem_cons_succ]
          have := e.len_pos
          omega
    rw [hcons, List.cons_append, decodeCounter]
    by_cases h1 : e.len = 1
    · have hnil : List.ofFn (n := e.len - 1)
          (fun i : Fin (e.len - 1) => e.start + (e.len - 1) - i.1) = [] := by
        rw [h1]; simp only [Nat.sub_self, List.ofFn_zero]
      rw [hnil, List.nil_append]
      have := haux e ls hchain
      rw [h1] at this ⊢
      exact this
    · set e' : DuplicationEvent := ⟨e.start, e.len - 1, by have := e.len_pos; omega⟩
      have he'_eq : List.ofFn (n := e.len - 1)
          (fun i : Fin (e.len - 1) => e.start + (e.len - 1) - i.1) = encodeEvent e' := rfl
      rw [he'_eq]
      rw [(decodeCounterAux_encodeEvent_append (e.start + e.len) (e.start + e.len)
        e' (encodeEvents ls)).1 (by simp only [e']; have := e.len_pos; omega)]
      exact haux e ls hchain

private theorem decodeCounter_spec (a : List ℕ) (ha : IsCounterArray a) :
    ValidEventSeq 1 (decodeCounter a) (a.length + 1) ∧
    (decodeCounter a).IsChain DuplicationEvent.eventLe ∧
    encodeEvents (decodeCounter a) = a := by
  have hgen : ∀ (xs : List ℕ) (m₀ hi lo : ℕ),
      1 ≤ lo → lo ≤ hi → hi ≤ m₀ →
      (∀ i (hi' : i < xs.length), 1 ≤ xs[i] ∧ xs[i] ≤ m₀ + (hi - lo + 1) + i) →
      (∀ i (hi' : i + 1 < xs.length), xs[i]'(by omega) ≤ xs[i + 1]'hi' + 1) →
      (∀ hne : 0 < xs.length, lo ≤ xs[0]'hne + 1) →
      ValidEventSeq m₀ (decodeCounterAux hi lo xs) (m₀ + (hi - lo + 1) + xs.length) ∧
      (decodeCounterAux hi lo xs).IsChain DuplicationEvent.eventLe ∧
      (∀ e es, decodeCounterAux hi lo xs = e :: es → e.start + e.len = hi) ∧
      encodeEvents (decodeCounterAux hi lo xs) =
        List.ofFn (n := hi - lo + 1) (fun i : Fin (hi - lo + 1) => hi - i.1) ++ xs := by
    intro xs
    induction xs with
    | nil =>
      intro m₀ hi lo hlo hle hhim _ _ _
      simp only [decodeCounterAux, validEventSeq_cons_iff, validEventSeq_nil_iff,
        DuplicationEvent.validOn_iff, List.length_nil, Nat.add_zero]
      refine ⟨⟨by omega, trivial⟩,
        List.isChain_singleton _, fun e es h => by cases h; dsimp only; omega, ?_⟩
      simp only [encodeEvents, List.map_singleton, List.flatten_singleton, List.append_nil,
        encodeEvent]
      apply List.ext_getElem
      · simp only [List.length_ofFn]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]; omega
    | cons x xs' ih =>
      intro m₀ hi lo hlo hle hhim hbound hstep hfirst
      have hx_b := hbound 0 (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_zero] at hx_b
      have hlo_x := hfirst (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_zero] at hlo_x
      simp only [decodeCounterAux]
      split_ifs with hdrop
      · obtain ⟨hvs, hch, hhd, henc⟩ := ih m₀ hi x hx_b.1 (by omega) hhim
          (fun i hi' => by
            have := hbound (i + 1) (by simp only [List.length_cons]; omega)
            simp only [List.getElem_cons_succ] at this
            omega)
          (fun i hi' => by
            have := hstep (i + 1) (by simp only [List.length_cons]; omega)
            simp only [List.getElem_cons_succ] at this
            exact this)
          (fun _ => by
            have := hstep 0 (by simp only [List.length_cons]; omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
            exact this)
        refine ⟨?_, hch, hhd, ?_⟩
        · have heq : m₀ + (hi - x + 1) + xs'.length = m₀ + (hi - lo + 1) + (x :: xs').length := by
            simp only [List.length_cons]; omega
          rwa [← heq]
        · rw [henc]
          apply List.ext_getElem
          · simp only [List.length_append, List.length_ofFn, List.length_cons]; omega
          · intro i hi1 hi2
            rw [List.getElem_append, List.getElem_append]
            split_ifs with h1 h2 h2
            · simp only [List.getElem_ofFn]
            · simp only [List.length_ofFn] at h1 h2
              have hi_eq : i = hi - lo + 1 := by omega
              simp only [List.getElem_ofFn, hi_eq, List.length_ofFn, Nat.sub_self,
                List.getElem_cons_zero]
              omega
            · simp only [List.length_ofFn] at h1 h2; omega
            · simp only [List.length_ofFn] at h1 h2 ⊢
              simp only [List.length_append, List.length_ofFn, List.length_cons] at hi1 hi2
              have hidx : i - (hi - lo + 1) = (i - (hi - x + 1)) + 1 := by omega
              have hcongr : (x :: xs')[i - (hi - lo + 1)]'(by simp only [List.length_cons]; omega) =
                  (x :: xs')[(i - (hi - x + 1)) + 1]'(by simp only [List.length_cons]; omega) := by
                congr 1
              rw [hcongr, List.getElem_cons_succ]
      · have hlo_le_x : lo ≤ x := by omega
        set e₀ : DuplicationEvent := ⟨lo - 1, hi - lo + 1, Nat.succ_pos _⟩
        set m₁ := m₀ + (hi - lo + 1)
        obtain ⟨hvs, hch, hhd, henc⟩ := ih m₁ x x hx_b.1 le_rfl (by omega)
          (fun i hi' => by
            have := hbound (i + 1) (by simp only [List.length_cons]; omega)
            simp only [List.getElem_cons_succ] at this
            simp only [m₁]; omega)
          (fun i hi' => by
            have := hstep (i + 1) (by simp only [List.length_cons]; omega)
            simp only [List.getElem_cons_succ] at this
            exact this)
          (fun _ => by
            have := hstep 0 (by simp only [List.length_cons]; omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
            exact this)
        refine ⟨?_, ?_, fun e es h => by cases h; simp only [e₀]; omega, ?_⟩
        · rw [validEventSeq_cons_iff]
          refine ⟨by rw [DuplicationEvent.validOn_iff]; simp only [e₀]; omega, ?_⟩
          have heq : m₁ + (x - x + 1) + xs'.length = m₀ + (hi - lo + 1) + (x :: xs').length := by
            simp only [m₁, List.length_cons]; omega
          rwa [← heq]
        · cases hdec : decodeCounterAux x x xs' with
          | nil => exact List.isChain_singleton e₀
          | cons e₁ es₁ =>
            rw [List.isChain_cons_cons]
            refine ⟨?_, hdec ▸ hch⟩
            rw [DuplicationEvent.eventLe_iff]
            have htop := hhd e₁ es₁ hdec
            simp only [e₀]; omega
        · simp only [encodeEvents, List.map_cons, List.flatten_cons]
          rw [show (List.map encodeEvent (decodeCounterAux x x xs')).flatten =
              encodeEvents (decodeCounterAux x x xs') from rfl, henc]
          have he0 : encodeEvent e₀ =
              List.ofFn (n := hi - lo + 1) (fun i : Fin (hi - lo + 1) => hi - i.1) := by
            apply List.ext_getElem
            · simp only [length_encodeEvent, List.length_ofFn, e₀]
            · intro i hi1 hi2
              rw [getElem_encodeEvent e₀ hi1, List.getElem_ofFn]
              simp only [e₀]; omega
          have hx1 : List.ofFn (n := x - x + 1) (fun i : Fin (x - x + 1) => x - i.1) = [x] := by
            apply List.ext_getElem
            · simp only [List.length_ofFn, List.length_singleton]; omega
            · intro i hi1 hi2
              have hi0 : i = 0 := by simp only [List.length_singleton] at hi2; omega
              subst hi0
              simp only [List.getElem_ofFn, Nat.sub_zero, List.getElem_cons_zero]
          rw [he0, hx1, List.singleton_append]
  cases a with
  | nil => exact ⟨validEventSeq_nil_iff.mpr rfl, List.isChain_nil, rfl⟩
  | cons x xs =>
    have hx := ha.1 0 (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_zero] at hx
    obtain ⟨hvs, hch, _, henc⟩ := hgen xs 1 x x (by omega) le_rfl (by omega)
      (fun i hi' => by
        have := ha.1 (i + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ] at this
        omega)
      (fun i hi' => by
        have := ha.2 (i + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ] at this
        exact this)
      (fun _ => by
        have := ha.2 0 (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
        exact this)
    refine ⟨?_, hch, ?_⟩
    · simp only [decodeCounter]
      have heq : 1 + (x - x + 1) + xs.length = (x :: xs).length + 1 := by
        simp only [List.length_cons]; omega
      rwa [← heq]
    · simp only [decodeCounter, henc]
      have hx1 : List.ofFn (n := x - x + 1) (fun i : Fin (x - x + 1) => x - i.1) = [x] := by
        apply List.ext_getElem
        · simp only [List.length_ofFn, List.length_singleton]; omega
        · intro i hi1 hi2
          have hi0 : i = 0 := by simp only [List.length_singleton] at hi2; omega
          subst hi0
          simp only [List.getElem_ofFn, Nat.sub_zero, List.getElem_cons_zero]
      rw [hx1, List.singleton_append]

/-- **Bijection (`lem:dup-eq-count`)** (`main.tex:302-307, 433-459`):
Explicit equivalence between rooted tandem duplication trees with `n + 1` leaves and counter
arrays of length `n`. -/
noncomputable def rootedDuplicationTreeEquivCounterArray (n : ℕ) :
    RootedDuplicationTree (n + 1) ≃ CounterArray n where
  toFun T :=
    let es := (unique_event_decomposition T.valid).choose
    have hspec : IsOrderedEventDecomp (n + 1) es T.tree :=
      (unique_event_decomposition T.valid).choose_spec.1
    ⟨encodeEvents es, by have := encodeEvents_length (isOrderedEventDecomp_iff.mp hspec).1; omega,
      encodeEvents_isCounterArray (isOrderedEventDecomp_iff.mp hspec).1
        (isOrderedEventDecomp_iff.mp hspec).2.1⟩
  invFun c :=
    let es := decodeCounter c.entries
    have hspec := decodeCounter_spec c.entries c.valid
    ⟨applyEvents es (.leaf 0),
      validEventSeq_isRooted .base (by rw [c.length_eq] at hspec; exact hspec.1)⟩
  left_inv T := by
    ext1
    dsimp only
    set es := (unique_event_decomposition T.valid).choose
    have hspec := isOrderedEventDecomp_iff.mp (unique_event_decomposition T.valid).choose_spec.1
    rw [decode_encodeEvents hspec.2.1, hspec.2.2]
  right_inv c := by
    ext1
    dsimp only
    set es := decodeCounter c.entries
    have hspec := decodeCounter_spec c.entries c.valid
    have hdecomp : IsOrderedEventDecomp (n + 1) es (applyEvents es (.leaf 0)) :=
      isOrderedEventDecomp_iff.mpr ⟨by rw [c.length_eq] at hspec; exact hspec.1, hspec.2.1, rfl⟩
    have huniq := (unique_event_decomposition
      (validEventSeq_isRooted .base (isOrderedEventDecomp_iff.mp hdecomp).1)).choose_spec.2
      es hdecomp
    rw [← huniq, hspec.2.2]

/-- `RootedDuplicationTree n` is finite for every `n : ℕ`. -/
noncomputable instance instFintypeRootedDuplicationTree (n : ℕ) :
    Fintype (RootedDuplicationTree n) :=
  match n with
  | 0 =>
    have : IsEmpty (RootedDuplicationTree 0) := ⟨fun T => by have := T.valid.pos_leaves; omega⟩
    Fintype.ofIsEmpty
  | n + 1 => Fintype.ofEquiv (CounterArray n) (rootedDuplicationTreeEquivCounterArray n).symm

/-- The number `r_n` of distinct rooted tandem duplication trees with `n` leaves
(`main.tex:244-252`). -/
noncomputable def rootedDuplicationTreeCount (n : ℕ) : ℕ :=
  Fintype.card (RootedDuplicationTree n)

/-- **Lemma `lem:dup-eq-count` (Duplication trees and counter arrays)** (`main.tex:302-307`):
`r_{n+1} = σ_n` for all `n : ℕ`. -/
theorem rootedDuplicationTreeCount_eq_counterArrayCount (n : ℕ) :
    rootedDuplicationTreeCount (n + 1) = counterArrayCount n := by
  unfold rootedDuplicationTreeCount counterArrayCount
  exact Fintype.card_congr (rootedDuplicationTreeEquivCounterArray n)

/-! ### Recurrence Formula for `r_n` (`main.tex:244-252`, Gascuel–Bertrand–Element 2005) -/

/-- Hockey-stick identity: `∑ r ∈ Finset.range N, Nat.choose r j = Nat.choose N (j + 1)`. -/
private theorem sum_range_choose_eq (N j : ℕ) :
    ∑ r ∈ Finset.range N, Nat.choose r j = Nat.choose N (j + 1) := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.choose_zero_succ]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.add_comm]

/-- Hockey-stick identity on shifted intervals `[3 * j, M)`. -/
private theorem sum_Ico_choose_sub (M j : ℕ) :
    ∑ s ∈ Finset.Ico (3 * j) M, Nat.choose (s - 2 * j) j = Nat.choose (M - 2 * j) (j + 1) := by
  by_cases hle : 3 * j ≤ M
  · have hbij : ∑ s ∈ Finset.Ico (3 * j) M, Nat.choose (s - 2 * j) j =
        ∑ r ∈ Finset.Ico j (M - 2 * j), Nat.choose r j := by
      refine Finset.sum_nbij (fun s => s - 2 * j) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Ico] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_coe, Finset.mem_Ico] at hs₁ hs₂
        dsimp only at heq; omega
      · intro r hr; simp only [Finset.mem_coe, Finset.mem_Ico] at hr
        exact ⟨r + 2 * j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hsplit : ∑ r ∈ Finset.range (M - 2 * j), Nat.choose r j =
        ∑ r ∈ Finset.range j, Nat.choose r j +
        ∑ r ∈ Finset.Ico j (M - 2 * j), Nat.choose r j := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le j) (by omega)).symm
    have hzero : ∑ r ∈ Finset.range j, Nat.choose r j = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      exact Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)
    rw [sum_range_choose_eq, hzero, zero_add] at hsplit
    exact hsplit.symm
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Number of counter arrays of length `m` ending with value `v`. -/
private noncomputable def counterArrayEndCount (m v : ℕ) : ℕ :=
  Fintype.card { c : CounterArray m // c.entries.getLast? = some v }

private theorem counterArrayCount_eq_sum_endCount (m : ℕ) (hm : 1 ≤ m) :
    counterArrayCount m = ∑ v ∈ Finset.Icc 1 m, counterArrayEndCount m v := by
  classical
  unfold counterArrayCount counterArrayEndCount
  let e : CounterArray m ≃
      Σ v : Finset.Icc 1 m, { c : CounterArray m // c.entries.getLast? = some v.1 } :=
    { toFun := fun c =>
        have hne : c.entries ≠ [] := by
          intro h; have := c.length_eq; rw [h, List.length_nil] at this; omega
        have hlast_eq : c.entries.getLast hne = c.entries[m - 1]'(by rw [c.length_eq]; omega) := by
          rw [List.getLast_eq_getElem]; congr 1; rw [c.length_eq]
        have hb := c.valid.1 (m - 1) (by rw [c.length_eq]; omega)
        ⟨⟨c.entries.getLast hne, Finset.mem_Icc.mpr (by rw [hlast_eq]; omega)⟩,
          ⟨c, List.getLast?_eq_some_getLast hne⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨v, hv⟩, ⟨c, hc⟩⟩ => by
        have hne : c.entries ≠ [] := by
          intro h; rw [h, List.getLast?_nil] at hc; cases hc
        have hveq : c.entries.getLast hne = v := by
          rw [List.getLast?_eq_some_getLast hne] at hc; exact Option.some.inj hc
        exact Sigma.ext (Subtype.ext hveq) (by subst hveq; rfl) }
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.Icc 1 m) (fun v => Fintype.card
    { c : CounterArray m // c.entries.getLast? = some v })

private theorem counterArrayEndCount_succ (m v : ℕ) (hm : 1 ≤ m) (hv1 : 1 ≤ v) (hvm : v ≤ m + 1) :
    counterArrayEndCount (m + 1) v =
      ∑ p ∈ Finset.Icc 1 (min m (v + 1)), counterArrayEndCount m p := by
  classical
  unfold counterArrayEndCount
  have hsigma : ∀ (x y : Σ p : Finset.Icc 1 (min m (v + 1)),
      { c : CounterArray m // c.entries.getLast? = some p.1 }),
      x.1.1 = y.1.1 → x.2.1.entries = y.2.1.entries → x = y := by
    rintro ⟨⟨p₁, hp₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨c₂, hc₂⟩⟩ hp hc
    dsimp only at hp hc
    subst hp
    have hce : c₁ = c₂ := CounterArray.ext hc
    subst hce
    rfl
  let e : { c : CounterArray (m + 1) // c.entries.getLast? = some v } ≃
      Σ p : Finset.Icc 1 (min m (v + 1)),
        { c : CounterArray m // c.entries.getLast? = some p.1 } :=
    { toFun := fun ⟨c, hc⟩ =>
        have hlen := c.length_eq
        let pref := c.entries.dropLast
        have hpref_len : pref.length = m := by simp only [pref, List.length_dropLast, hlen]; omega
        have hne_c : c.entries ≠ [] := by
          intro h; rw [h, List.length_nil] at hlen; omega
        have hget : ∀ (k : ℕ) (hk : k < pref.length),
            pref[k]'hk = c.entries[k]'(by rw [hlen]; omega) := fun k hk =>
          List.getElem_dropLast hk
        have hpref_valid : IsCounterArray pref := by
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · rw [hget i hi]; exact c.valid.1 i (by rw [hlen]; omega)
          · rw [hget i (by omega), hget (i + 1) hi]; exact c.valid.2 i (by rw [hlen]; omega)
        have hne_p : pref ≠ [] := by
          intro h; rw [h, List.length_nil] at hpref_len; omega
        let p := pref.getLast hne_p
        have hp_eq : p = c.entries[m - 1]'(by rw [hlen]; omega) := by
          have h1 : p = pref[m - 1]'(by omega) := by
            simp only [p, List.getLast_eq_getElem]; congr 1; rw [hpref_len]
          rw [h1, hget (m - 1) (by omega)]
        have hv_eq : v = c.entries[m]'(by rw [hlen]; omega) := by
          have hgl : c.entries.getLast hne_c = v := by
            rw [List.getLast?_eq_some_getLast hne_c] at hc; exact Option.some.inj hc
          rw [← hgl, List.getLast_eq_getElem]; congr 1; rw [hlen]; omega
        have hp_b := c.valid.1 (m - 1) (by rw [hlen]; omega)
        have hp_step := c.valid.2 (m - 1) (by rw [hlen]; omega)
        have hp_mem : p ∈ Finset.Icc 1 (min m (v + 1)) := by
          rw [Finset.mem_Icc, hp_eq]
          refine ⟨hp_b.1, le_min (by omega) ?_⟩
          rw [hv_eq]
          simpa only [show m - 1 + 1 = m by omega] using hp_step
        ⟨⟨p, hp_mem⟩, ⟨⟨pref, hpref_len, hpref_valid⟩, List.getLast?_eq_some_getLast hne_p⟩⟩
      invFun := fun ⟨⟨p, hp⟩, ⟨c, hc⟩⟩ =>
        have hlen := c.length_eq
        have hp_b := Finset.mem_Icc.mp hp
        have hne_c : c.entries ≠ [] := by
          intro h; rw [h, List.length_nil] at hlen; omega
        have hlast_eq : c.entries[m - 1]'(by omega) = p := by
          have hgl : c.entries.getLast hne_c = p := by
            rw [List.getLast?_eq_some_getLast hne_c] at hc; exact Option.some.inj hc
          rw [← hgl, List.getLast_eq_getElem]; congr 1; rw [hlen]
        have hvalid : IsCounterArray (c.entries ++ [v]) := by
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · rw [List.getElem_append]
            split_ifs with hlt
            · exact c.valid.1 i hlt
            · simp only [List.length_append, List.length_singleton, hlen] at hi
              simp only [hlen] at hlt ⊢
              simp only [show i - m = 0 by omega, List.getElem_cons_zero]
              omega
          · rw [List.getElem_append, List.getElem_append]
            split_ifs with h1 h2 h2
            · exact c.valid.2 i h2
            · simp only [List.length_append, List.length_singleton, hlen] at hi
              simp only [hlen] at h1 h2 ⊢
              have hi_eq : i = m - 1 := by omega
              simp only [hi_eq, hlast_eq, show m - 1 + 1 - m = 0 by omega, List.getElem_cons_zero]
              exact (le_min_iff.mp hp_b.2).2
            · omega
            · simp only [List.length_append, List.length_singleton, hlen] at hi
              omega
        ⟨⟨c.entries ++ [v], by simp only [List.length_append, hlen, List.length_singleton],
          hvalid⟩, by simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v []),
            List.getLast?_singleton]⟩
      left_inv := fun ⟨c, hc⟩ => by
        apply Subtype.ext
        ext1
        dsimp only
        have hne : c.entries ≠ [] := by
          intro h; have := c.length_eq; rw [h, List.length_nil] at this; omega
        have hgl : c.entries.getLast hne = v := by
          rw [List.getLast?_eq_some_getLast hne] at hc; exact Option.some.inj hc
        rw [← hgl]
        exact List.dropLast_append_getLast hne
      right_inv := fun ⟨⟨p, hp⟩, ⟨c, hc⟩⟩ => by
        apply hsigma
        · have hdl : (c.entries ++ [v]).dropLast = c.entries := List.dropLast_concat
          have hne : c.entries ≠ [] := by
            intro h; rw [h, List.getLast?_nil] at hc; cases hc
          have hgl : c.entries.getLast hne = p := by
            rw [List.getLast?_eq_some_getLast hne] at hc; exact Option.some.inj hc
          change (c.entries ++ [v]).dropLast.getLast _ = p
          rw [List.getLast_congr _ _ hdl]
          exact hgl
        · exact List.dropLast_concat }
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.Icc 1 (min m (v + 1)))
    (fun p => Fintype.card { c : CounterArray m // c.entries.getLast? = some p })

private theorem counterArrayCount_zero : counterArrayCount 0 = 1 := by
  unfold counterArrayCount
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨[], rfl, ⟨fun i hi => by simp only [List.length_nil] at hi; omega,
    fun i hi => by simp only [List.length_nil] at hi; omega⟩⟩, fun c => by
    ext1; exact List.eq_nil_of_length_eq_zero c.length_eq⟩

private theorem counterArrayEndCount_formula (m : ℕ) (hm : 1 ≤ m) :
    ∀ t < m, (counterArrayEndCount m (m - t) : ℤ) =
      ∑ k ∈ Finset.range (t / 3 + 1),
        (-1 : ℤ) ^ k * (Nat.choose (t - 2 * k) k : ℤ) * (counterArrayCount (m - 1 - k) : ℤ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro t ht
    by_cases hm0 : m = 0
    · subst hm0
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
        Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self]
      have h1 : counterArrayEndCount 1 1 = 1 := by
        unfold counterArrayEndCount
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨⟨[1], rfl, ⟨fun i hi => by
          have : i = 0 := by simp only [List.length_singleton] at hi; omega
          subst this; simp only [List.getElem_cons_zero]; omega,
          fun i hi => by simp only [List.length_singleton] at hi; omega⟩⟩, rfl⟩, fun ⟨c, hc⟩ => ?_⟩
        apply Subtype.ext; ext1
        cases hl : c.entries with
        | nil => have := c.length_eq; rw [hl, List.length_nil] at this; omega
        | cons x xs =>
          cases xs with
          | nil =>
            rw [hl, List.getLast?_singleton] at hc
            rw [Option.some.inj hc]
          | cons y ys =>
            have := c.length_eq; rw [hl, List.length_cons, List.length_cons] at this; omega
      rw [h1, counterArrayCount_zero]
    · have hm1 : 1 ≤ m := by omega
      have hstep := counterArrayEndCount_succ m (m + 1 - t) hm1 (by omega) (by omega)
      have hsub_eq : (counterArrayEndCount (m + 1) (m + 1 - t) : ℤ) =
          (counterArrayCount m : ℤ) -
          ∑ s ∈ Finset.range (t - 2), (counterArrayEndCount m (m - s) : ℤ) := by
        rw [hstep, counterArrayCount_eq_sum_endCount m hm1]
        by_cases ht2 : t ≤ 2
        · have hmin : min m (m + 1 - t + 1) = m := min_eq_left (by omega)
          rw [hmin, show t - 2 = 0 by omega, Finset.range_zero, Finset.sum_empty, sub_zero]
        · have hmin : min m (m + 1 - t + 1) = m + 2 - t := by
            rw [show m + 1 - t + 1 = m + 2 - t by omega]
            exact min_eq_right (by omega)
          rw [hmin]
          have hsplit : ∑ v ∈ Finset.Icc 1 m, (counterArrayEndCount m v : ℤ) =
              ∑ v ∈ Finset.Icc 1 (m + 2 - t), (counterArrayEndCount m v : ℤ) +
              ∑ v ∈ Finset.Ico (m + 3 - t) (m + 1), (counterArrayEndCount m v : ℤ) := by
            have h1 : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
            have h2 : Finset.Icc 1 (m + 2 - t) = Finset.Ico 1 (m + 3 - t) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [h1, h2]
            exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
          have hbij : ∑ v ∈ Finset.Ico (m + 3 - t) (m + 1), (counterArrayEndCount m v : ℤ) =
              ∑ s ∈ Finset.range (t - 2), (counterArrayEndCount m (m - s) : ℤ) := by
            refine Finset.sum_nbij (fun v => m - v) ?_ ?_ ?_ ?_
            · intro v hv; rw [Finset.mem_Ico] at hv; rw [Finset.mem_range]; omega
            · intro v₁ hv₁ v₂ hv₂ heq; simp only [Finset.mem_coe, Finset.mem_Ico] at hv₁ hv₂
              dsimp only at heq; omega
            · intro s hs; simp only [Finset.mem_coe, Finset.mem_range] at hs
              exact ⟨m - s, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)),
                by dsimp only; omega⟩
            · intro v hv; rw [Finset.mem_Ico] at hv; congr 2; omega
          push_cast
          linarith
      rw [hsub_eq]
      have hih_sum : ∑ s ∈ Finset.range (t - 2), (counterArrayEndCount m (m - s) : ℤ) =
          ∑ s ∈ Finset.range (t - 2), ∑ j ∈ Finset.range (t / 3),
            if 3 * j ≤ s then
              (-1 : ℤ) ^ j * (Nat.choose (s - 2 * j) j : ℤ) *
                (counterArrayCount (m - 1 - j) : ℤ)
            else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.mem_range] at hs
        rw [ih hm1 s (by omega)]
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
        · intro _ _; rfl
      rw [hih_sum, Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range (t / 3),
          ∑ s ∈ Finset.range (t - 2),
            (if 3 * j ≤ s then
              (-1 : ℤ) ^ j * (Nat.choose (s - 2 * j) j : ℤ) *
                (counterArrayCount (m - 1 - j) : ℤ)
            else 0) =
          (-1 : ℤ) ^ j * (Nat.choose (t - 2 * (j + 1)) (j + 1) : ℤ) *
            (counterArrayCount (m - 1 - j) : ℤ) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [← Finset.sum_filter]
        have hflt : (Finset.range (t - 2)).filter (fun s => 3 * j ≤ s) =
            Finset.Ico (3 * j) (t - 2) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hflt]
        have hpull : ∑ s ∈ Finset.Ico (3 * j) (t - 2),
            (-1 : ℤ) ^ j * (Nat.choose (s - 2 * j) j : ℤ) *
              (counterArrayCount (m - 1 - j) : ℤ) =
            (-1 : ℤ) ^ j * (∑ s ∈ Finset.Ico (3 * j) (t - 2), (Nat.choose (s - 2 * j) j : ℤ)) *
              (counterArrayCount (m - 1 - j) : ℤ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hpull]
        have hhs := congrArg (Nat.cast (R := ℤ)) (sum_Ico_choose_sub (t - 2) j)
        rw [Nat.cast_sum] at hhs
        rw [hhs, show t - 2 - 2 * j = t - 2 * (j + 1) by omega]
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.add_sub_cancel, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ, show m - 1 - j = m - (j + 1) by omega]
      ring

/-- **Lemma (Rooted Duplication Tree's count)** (`main.tex:244-252`, Gascuel–Bertrand–Element 2005):
`r_1 = r_2 = 1`, and for all `n ≥ 3`,
`r_n = ∑_{k=1}^{⌊(n+1)/3⌋} (-1)^{k+1} C(n + 1 - 2k, k) r_{n - k}`. -/
theorem rootedDuplicationTreeCount_recurrence :
    rootedDuplicationTreeCount 1 = 1 ∧
    rootedDuplicationTreeCount 2 = 1 ∧
    ∀ n ≥ 3, (rootedDuplicationTreeCount n : ℤ) =
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 3),
        (-1 : ℤ) ^ (k + 1) * (Nat.choose (n + 1 - 2 * k) k : ℤ) *
          (rootedDuplicationTreeCount (n - k) : ℤ) := by
  have h1 : rootedDuplicationTreeCount 1 = 1 := by
    rw [rootedDuplicationTreeCount_eq_counterArrayCount 0]
    exact counterArrayCount_zero
  have h2 : rootedDuplicationTreeCount 2 = 1 := by
    rw [rootedDuplicationTreeCount_eq_counterArrayCount 1]
    unfold counterArrayCount
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨[1], rfl, ⟨fun i hi => by
      have : i = 0 := by simp only [List.length_singleton] at hi; omega
      subst this; simp only [List.getElem_cons_zero]; omega,
      fun i hi => by simp only [List.length_singleton] at hi; omega⟩⟩, fun c => ?_⟩
    ext1
    cases hl : c.entries with
    | nil => have := c.length_eq; rw [hl, List.length_nil] at this; omega
    | cons x xs =>
      cases xs with
      | nil =>
        have hb := c.valid.1 0 (by rw [hl, List.length_singleton]; omega)
        simp only [hl, List.getElem_cons_zero] at hb
        have : x = 1 := by omega
        rw [this]
      | cons y ys =>
        have := c.length_eq; rw [hl, List.length_cons, List.length_cons] at this; omega
  refine ⟨h1, h2, fun n hn => ?_⟩
  set m := n - 1
  have hm : 2 ≤ m := by omega
  have hnm : n = m + 1 := by omega
  rw [hnm, rootedDuplicationTreeCount_eq_counterArrayCount m]
  rw [counterArrayCount_eq_sum_endCount m (by omega)]
  have hbij : ∑ v ∈ Finset.Icc 1 m, counterArrayEndCount m v =
      ∑ t ∈ Finset.range m, counterArrayEndCount m (m - t) := by
    refine Finset.sum_nbij (fun v => m - v) ?_ ?_ ?_ ?_
    · intro v hv; rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega
    · intro v₁ hv₁ v₂ hv₂ heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hv₁ hv₂
      dsimp only at heq; omega
    · intro t ht; simp only [Finset.mem_coe, Finset.mem_range] at ht
      exact ⟨m - t, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
    · intro v hv; rw [Finset.mem_Icc] at hv; congr 1; omega
  rw [hbij, Nat.cast_sum]
  have hsub : ∑ t ∈ Finset.range m, (counterArrayEndCount m (m - t) : ℤ) =
      ∑ t ∈ Finset.range m, ∑ j ∈ Finset.range ((m + 2) / 3),
        if 3 * j ≤ t then
          (-1 : ℤ) ^ j * (Nat.choose (t - 2 * j) j : ℤ) *
            (counterArrayCount (m - 1 - j) : ℤ)
        else 0 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [counterArrayEndCount_formula m (by omega) t ht, ← Finset.sum_filter]
    apply Finset.sum_congr
    · ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    · intro _ _; rfl
  rw [hsub, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range ((m + 2) / 3),
      ∑ t ∈ Finset.range m,
        (if 3 * j ≤ t then
          (-1 : ℤ) ^ j * (Nat.choose (t - 2 * j) j : ℤ) *
            (counterArrayCount (m - 1 - j) : ℤ)
        else 0) =
      (-1 : ℤ) ^ j * (Nat.choose (m - 2 * j) (j + 1) : ℤ) *
        (counterArrayCount (m - 1 - j) : ℤ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_filter]
    have hflt : (Finset.range m).filter (fun t => 3 * j ≤ t) = Finset.Ico (3 * j) m := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hflt]
    have hpull : ∑ t ∈ Finset.Ico (3 * j) m,
        (-1 : ℤ) ^ j * (Nat.choose (t - 2 * j) j : ℤ) *
          (counterArrayCount (m - 1 - j) : ℤ) =
        (-1 : ℤ) ^ j * (∑ t ∈ Finset.Ico (3 * j) m, (Nat.choose (t - 2 * j) j : ℤ)) *
          (counterArrayCount (m - 1 - j) : ℤ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull]
    have hhs := congrArg (Nat.cast (R := ℤ)) (sum_Ico_choose_sub m j)
    rw [Nat.cast_sum] at hhs
    rw [hhs]
  rw [Finset.sum_congr rfl hinner]
  refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro j₁ _ j₂ _ heq; dsimp only at heq; omega
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hpow : (-1 : ℤ) ^ j = (-1 : ℤ) ^ (j + 1 + 1) := by
      rw [pow_succ, pow_succ]; ring
    have hch : m - 2 * j = m + 1 + 1 - 2 * (j + 1) := by omega
    have hrc : counterArrayCount (m - 1 - j) = rootedDuplicationTreeCount (m + 1 - (j + 1)) := by
      have heq : m + 1 - (j + 1) = (m - 1 - j) + 1 := by omega
      rw [heq, rootedDuplicationTreeCount_eq_counterArrayCount]
    rw [hpow, hch, hrc]

end Papers.arxiv_2507_13671
