module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.ReachabilityDoubleCountDefs
public import Papers.arxiv_2512_09374.CatalyticHashCompressParams
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logspace Streaming Word Reader and Trial-Division Prime Search Subroutines

Reusable deterministic `DetSubRun` + `PolyTimeLinSpace` subroutines shared across the explicit
weighted double-counting theorem (`lemma:wcheck`), the reachability catalytic oracle (`A_reach`,
`lemma:check`, `thm:nl`), and the semi-unbounded circuit catalytic oracle (`A_sac`, `lemma:wcheck0`,
`lemma:sac1`, `thm:cir`):

1. **Encoding-length & `decodeHashWord` lemmas**: `length_encNat_le_of_lt_pow`,
   `length_encNat_le_log2_succ`, `length_encNat_le_of_le`, `decodeHashWord_encNat`,
   `decodeHashWord_append`, `decodeHashWord_lt_two_pow`.
2. **`WordReadState`**: reads a fixed-width `total`-bit LSB-first binary word from `input` at
   `offset` (`wordRead_run`, `wordRead_run_encodeHashWord`).
3. **`PrimeSearchState`**: computes `cwPrime m r` (the least prime strictly above
   `cwPrimeBase m r`) in `O((cwPrimeBase m r)^2)` steps and `O(log (cwPrimeBase m r))` space
   (`primeSearch_run`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

/-! ### 0. Encoding-Length & `decodeHashWord` Helpers -/

section StreamHelpers

theorem length_encNat_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) : (encNat n).length ≤ k := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

theorem length_encNat_le_log2_succ (n : ℕ) : (encNat n).length ≤ Nat.log2 n + 1 := by
  refine length_encNat_le_of_lt_pow ?_
  by_cases h0 : n = 0
  · subst h0; decide
  · exact Nat.lt_log2_self

theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

theorem decodeHashWord_append (u v : List Bool) :
    decodeHashWord (u ++ v) = decodeHashWord u + 2 ^ u.length * decodeHashWord v := by
  rw [decodeHashWord_eq_sum, decodeHashWord_eq_sum, decodeHashWord_eq_sum, List.length_append]
  have hpart : (Finset.range (u.length + v.length)).filter (fun j => (u ++ v).getD j false) =
      ((Finset.range u.length).filter (fun j => u.getD j false)) ∪
        ((Finset.range v.length).filter (fun j => v.getD j false)).image (u.length + ·) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hj, hget⟩
      by_cases hju : j < u.length
      · left
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hju,
          ← List.getD_eq_getElem?_getD] at hget
        exact ⟨hju, hget⟩
      · right
        have hge : u.length ≤ j := Nat.le_of_not_lt hju
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
          ← List.getD_eq_getElem?_getD] at hget
        exact ⟨j - u.length, ⟨by omega, hget⟩, by omega⟩
    · rintro (⟨hju, hget⟩ | ⟨k, ⟨hkv, hget⟩, rfl⟩)
      · refine ⟨by omega, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hju,
          ← List.getD_eq_getElem?_getD]
        exact hget
      · refine ⟨by omega, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
        exact hget
  rw [hpart, Finset.sum_union (by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx1 hx2
    obtain ⟨k, _, rfl⟩ := hx2
    omega),
    Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by rw [pow_add]

@[simp]
theorem decodeHashWord_singleton (b : Bool) : decodeHashWord [b] = if b then 1 else 0 := by
  cases b <;> rfl

theorem decodeHashWord_cons (b : Bool) (ws : List Bool) :
    decodeHashWord (b :: ws) = (if b then 1 else 0) + 2 * decodeHashWord ws := by
  have h := decodeHashWord_append [b] ws
  simpa using h

theorem decodeHashWord_encNat (n : ℕ) : decodeHashWord (encNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · rw [encNat_apply, Nat.bit0_bits m hm.ne', decodeHashWord_cons]
        have hrec := ih m (by omega)
        rw [encNat_apply] at hrec
        simp [hrec]
    · rw [encNat_apply, Nat.bit1_bits, decodeHashWord_cons]
      have hrec := ih m (by omega)
      rw [encNat_apply] at hrec
      simp [hrec]; omega

theorem decodeHashWord_lt_two_pow (w : List Bool) : decodeHashWord w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b ws ih =>
    rw [decodeHashWord_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

end StreamHelpers

/-! ### 1. Fixed-Width LSB-First Word Reader (`WordReadState`) -/

section WordReader

/-- State `(offset, bit, total, val, pow2)` of the streaming LSB-first word reader. -/
abbrev WordReadState := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Canonical binary encoding of `WordReadState`. -/
@[expose] def encWordReadState : WordReadState ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))

/-- Default idle `WordReadState`. -/
@[expose] def wordReadDefault : WordReadState := (0, 0, 0, 0, 1)

/-- Start reading `total` LSB-first bits from `input` beginning at `offset`. -/
@[expose] def wordReadStart (offset total : ℕ) : WordReadState := (offset, 0, total, 0, 1)

/-- Termination predicate of `WordReadState`. -/
@[expose] def wordReadDone (s : WordReadState) : Bool := decide (s.2.2.1 ≤ s.2.1)

/-- Decoded value of `WordReadState`. -/
@[expose] def wordReadAns (s : WordReadState) : ℕ := s.2.2.2.1

/-- Action of `WordReadState`. -/
@[expose] def wordReadAct (s : WordReadState) : StackAct :=
  if s.2.1 < s.2.2.1 then .readInput (s.1 + s.2.1) else .nop

/-- Transition of `WordReadState`. -/
@[expose] def wordReadNext (p : WordReadState × Option Bool) : WordReadState :=
  let (off, bit, tot, val, pw) := p.1
  if bit < tot then
    let val' := if p.2 = some true then val + pw else val
    (off, bit + 1, tot, val', pw + pw)
  else p.1

theorem wordReadStart_ptls :
    PolyTimeLinSpace (fun p : ℕ × ℕ => wordReadStart p.1 p.2)
      (encPair encNat encNat) encWordReadState :=
  PolyTimeLinSpace.fst.prod ((PolyTimeLinSpace.const 0).prod
    (PolyTimeLinSpace.snd.prod ((PolyTimeLinSpace.const 0).prod (PolyTimeLinSpace.const 1))))

theorem wordReadDone_ptls : PolyTimeLinSpace wordReadDone encWordReadState encBool := by
  have hBit : PolyTimeLinSpace (fun s : WordReadState => s.2.1) encWordReadState encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
  have hTot : PolyTimeLinSpace (fun s : WordReadState => s.2.2.1) encWordReadState encNat :=
    PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)
  exact hTot.natLe hBit

theorem wordReadAns_ptls : PolyTimeLinSpace wordReadAns encWordReadState encNat :=
  PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))

theorem wordReadAct_ptls : PolyTimeLinSpace wordReadAct encWordReadState encStackAct := by
  have hOff : PolyTimeLinSpace (fun s : WordReadState => s.1) encWordReadState encNat :=
    PolyTimeLinSpace.fst
  have hBit : PolyTimeLinSpace (fun s : WordReadState => s.2.1) encWordReadState encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
  have hTot : PolyTimeLinSpace (fun s : WordReadState => s.2.2.1) encWordReadState encNat :=
    PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)
  exact PolyTimeLinSpace.iteDecide (hBit.natLt hTot)
    (PolyTimeLinSpace.stackAct_readInput (hOff.natAdd hBit)) (.const StackAct.nop)

theorem wordReadNext_ptls :
    PolyTimeLinSpace wordReadNext (encPair encWordReadState (encOption encBool))
      encWordReadState := by
  let encIn := encPair encWordReadState (encOption encBool)
  have hS : PolyTimeLinSpace (fun p : WordReadState × Option Bool => p.1) encIn
      encWordReadState := PolyTimeLinSpace.fst
  have hRep : PolyTimeLinSpace (fun p : WordReadState × Option Bool => p.2) encIn
      (encOption encBool) := PolyTimeLinSpace.snd
  have hOff := PolyTimeLinSpace.fst.comp hS
  have hBit := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hS
  have hTot := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hS
  have hVal := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hS
  have hPw := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hS
  have hVal' := PolyTimeLinSpace.iteDecide (hRep.eq (.const (some true))) (hVal.natAdd hPw) hVal
  exact PolyTimeLinSpace.iteDecide (hBit.natLt hTot)
    (hOff.prod (hBit.natSucc.prod (hTot.prod (hVal'.prod (hPw.natAdd hPw))))) hS

theorem length_encWordReadState_le {off bit tot val pw B : ℕ}
    (hoff : off ≤ B) (hbit : bit ≤ B) (htot : tot ≤ B) (hval : val ≤ B) (hpw : pw ≤ B) :
    (encWordReadState (off, bit, tot, val, pw)).length ≤ 16 * (Nat.log2 B + 1) + 16 := by
  have hL : ∀ x ≤ B, (encNat x).length ≤ Nat.log2 B + 1 := fun x hx =>
    (length_encNat_le_of_le hx).trans (length_encNat_le_log2_succ B)
  have h1 := hL off hoff; have h2 := hL bit hbit; have h3 := hL tot htot
  have h4 := hL val hval; have h5 := hL pw hpw
  simp only [encWordReadState, length_encPair]
  omega

/-- Exact execution specification of `WordReadState` with terminal encoding-length bound. -/
theorem wordRead_run_sz (input : List Bool) (offset total subSmax PosMax : ℕ)
    (hPos : offset + total ≤ PosMax)
    (hSz : ∀ bit ≤ total, ∀ val < 2 ^ bit,
      (encWordReadState (offset, bit, total, val, 2 ^ bit)).length ≤ subSmax) :
    ∃ s1, DetSubRun encWordReadState wordReadDone wordReadAct wordReadNext input subSmax PosMax
        total (wordReadStart offset total) s1 ∧
      wordReadAns s1 =
        ∑ j ∈ (Finset.range total).filter (fun j => input.getD (offset + j) false), 2 ^ j ∧
      (encWordReadState s1).length ≤ subSmax := by
  have hloop : ∀ (rem : ℕ), rem ≤ total → ∀ (val : ℕ),
      let bit := total - rem
      val < 2 ^ bit →
      ∃ s1, DetSubRun encWordReadState wordReadDone wordReadAct wordReadNext input subSmax PosMax
          rem (offset, bit, total, val, 2 ^ bit) s1 ∧
        wordReadAns s1 = val +
          ∑ j ∈ (Finset.Ico bit total).filter (fun j => input.getD (offset + j) false), 2 ^ j ∧
        (encWordReadState s1).length ≤ subSmax := by
    intro rem
    induction rem with
    | zero =>
      dsimp only
      intro _ val hval
      simp only [Nat.sub_zero] at hval ⊢
      refine ⟨(offset, total, total, val, 2 ^ total),
        DetSubRun.of_done (by simp [wordReadDone]) (hSz total le_rfl val hval),
        by simp [wordReadAns], hSz total le_rfl val hval⟩
    | succ rem ih =>
      dsimp only
      intro hrem val hval
      set bit := total - (rem + 1)
      have hbit_lt : bit < total := by omega
      have hbit_succ : bit + 1 = total - rem := by omega
      have hdone : wordReadDone (offset, bit, total, val, 2 ^ bit) = false := by
        simp [wordReadDone]; omega
      have hact : wordReadAct (offset, bit, total, val, 2 ^ bit) = .readInput (offset + bit) := by
        simp [wordReadAct, hbit_lt]
      let b0 := input[offset + bit]?
      let val' := if b0 = some true then val + 2 ^ bit else val
      have hval' : val' < 2 ^ (bit + 1) := by
        dsimp only [val']; rw [pow_succ']; split_ifs <;> omega
      have hpow2 : 2 ^ bit + 2 ^ bit = 2 ^ (bit + 1) := by rw [pow_succ']; omega
      have hnxt : wordReadNext ((offset, bit, total, val, 2 ^ bit), b0) =
          (offset, total - rem, total, val', 2 ^ (total - rem)) := by
        simp only [wordReadNext, hbit_lt, ↓reduceIte, hpow2, ← hbit_succ, val', b0]
      obtain ⟨s1, hrun, hans, hlen⟩ := ih (by omega) val' (by rwa [← hbit_succ])
      refine ⟨s1,
        DetSubRun.of_readInput (hSz bit hbit_lt.le val hval) hdone hact (by omega)
          (by rw [hnxt]; exact hrun), ?_, hlen⟩
      rw [hans, ← hbit_succ]
      have hIco : Finset.Ico bit total = insert bit (Finset.Ico (bit + 1) total) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : bit ∉ Finset.Ico (bit + 1) total := by simp [Finset.mem_Ico]
      rw [hIco, Finset.filter_insert]
      have hget : input.getD (offset + bit) false = decide (b0 = some true) := by
        rw [List.getD_eq_getElem?_getD]
        cases hb0 : b0 with
        | none => simp [b0] at hb0; simp [hb0]
        | some x => simp [b0] at hb0; cases x <;> simp [hb0]
      rw [hget]
      have hnot' : bit ∉ (Finset.Ico (bit + 1) total).filter
          (fun j => input.getD (offset + j) false) := by
        simp [hnot]
      by_cases hb : b0 = some true
      · simp only [hb, decide_true, ↓reduceIte, val']
        rw [Finset.sum_insert hnot']
        omega
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, val']
  obtain ⟨s1, hrun, hans, hlen⟩ := hloop total le_rfl 0 (by simp)
  simp only [Nat.sub_self, pow_zero, zero_add] at hrun hans
  refine ⟨s1, hrun, ?_, hlen⟩
  rw [hans]
  congr 1
  ext x; simp

/-- Exact execution specification of `WordReadState`: reads `total` LSB-first bits from `input` at
`offset` in `total` steps. -/
theorem wordRead_run (input : List Bool) (offset total subSmax PosMax : ℕ)
    (hPos : offset + total ≤ PosMax)
    (hSz : ∀ bit ≤ total, ∀ val < 2 ^ bit,
      (encWordReadState (offset, bit, total, val, 2 ^ bit)).length ≤ subSmax) :
    ∃ s1, DetSubRun encWordReadState wordReadDone wordReadAct wordReadNext input subSmax PosMax
        total (wordReadStart offset total) s1 ∧
      wordReadAns s1 =
        ∑ j ∈ (Finset.range total).filter (fun j => input.getD (offset + j) false), 2 ^ j := by
  obtain ⟨s1, hrun, hans, _⟩ := wordRead_run_sz input offset total subSmax PosMax hPos hSz
  exact ⟨s1, hrun, hans⟩

/-- Specialize `wordRead_run_sz` to an `encodeHashWord total h` slice of `input`. -/
theorem wordRead_run_encodeHashWord_sz (input rest : List Bool) (offset total h subSmax PosMax : ℕ)
    (hdrop : input.drop offset = encodeHashWord total h ++ rest)
    (hh : h < 2 ^ total) (hPos : offset + total ≤ PosMax)
    (hSz : ∀ bit ≤ total, ∀ val < 2 ^ bit,
      (encWordReadState (offset, bit, total, val, 2 ^ bit)).length ≤ subSmax) :
    ∃ s1, DetSubRun encWordReadState wordReadDone wordReadAct wordReadNext input subSmax PosMax
        total (wordReadStart offset total) s1 ∧
      wordReadAns s1 = h ∧ (encWordReadState s1).length ≤ subSmax := by
  obtain ⟨s1, hrun, hans, hlen⟩ := wordRead_run_sz input offset total subSmax PosMax hPos hSz
  refine ⟨s1, hrun, ?_, hlen⟩
  rw [hans]
  have heq : (Finset.range total).filter (fun j => input.getD (offset + j) false) =
      (Finset.range total).filter (fun j => (encodeHashWord total h).getD j false) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    have h1 : input[offset + j]? = (input.drop offset)[j]? := by simp [List.getElem?_drop]
    rw [h1, hdrop, List.getElem?_append_left (by simpa using hj)]
  have hsum := decodeHashWord_eq_sum (encodeHashWord total h)
  rw [length_encodeHashWord] at hsum
  rw [heq, ← hsum]
  exact decodeHashWord_encodeHashWord hh

/-- Specialize `wordRead_run` to an `encodeHashWord total h` slice of `input`. -/
theorem wordRead_run_encodeHashWord (input rest : List Bool) (offset total h subSmax PosMax : ℕ)
    (hdrop : input.drop offset = encodeHashWord total h ++ rest)
    (hh : h < 2 ^ total) (hPos : offset + total ≤ PosMax)
    (hSz : ∀ bit ≤ total, ∀ val < 2 ^ bit,
      (encWordReadState (offset, bit, total, val, 2 ^ bit)).length ≤ subSmax) :
    ∃ s1, DetSubRun encWordReadState wordReadDone wordReadAct wordReadNext input subSmax PosMax
        total (wordReadStart offset total) s1 ∧
      wordReadAns s1 = h := by
  obtain ⟨s1, hrun, hans, _⟩ :=
    wordRead_run_encodeHashWord_sz input rest offset total h subSmax PosMax hdrop hh hPos hSz
  exact ⟨s1, hrun, hans⟩

end WordReader

/-! ### 2. Trial-Division Prime Search (`PrimeSearchState`) -/

section PrimeSearch

/-- State `(cand, div, done)` computing `cwPrime m r` by 1-divisor-per-step trial division. -/
abbrev PrimeSearchState := ℕ × ℕ × Bool

/-- Canonical binary encoding of `PrimeSearchState`. -/
@[expose] def encPrimeSearchState : PrimeSearchState ↪ List Bool :=
  encPair encNat (encPair encNat encBool)

/-- Start searching for the least prime strictly above `cwPrimeBase m r`. -/
@[expose] def primeSearchStart (m r : ℕ) : PrimeSearchState := (cwPrimeBase m r + 1, 2, false)

/-- Termination predicate of `PrimeSearchState`. -/
@[expose] def primeSearchDone (s : PrimeSearchState) : Bool := s.2.2

/-- Output prime of `PrimeSearchState`. -/
@[expose] def primeSearchAns (s : PrimeSearchState) : ℕ := s.1

/-- Action of `PrimeSearchState` (pure internal computation, always `.nop`). -/
@[expose] def primeSearchAct (_ : PrimeSearchState) : StackAct := .nop

/-- One trial-division step of `PrimeSearchState`. -/
@[expose] def primeSearchNext (p : PrimeSearchState × Option Bool) : PrimeSearchState :=
  let (cand, d, done) := p.1
  if done then p.1
  else if cand ≤ d then (cand, d, true)
  else if cand % d = 0 then (cand + 1, 2, false)
  else (cand, d + 1, false)

theorem cwPrimeBase_ptls :
    PolyTimeLinSpace (fun p : ℕ × ℕ => cwPrimeBase p.1 p.2) (encPair encNat encNat) encNat := by
  have hm : PolyTimeLinSpace (fun p : ℕ × ℕ => p.1) (encPair encNat encNat) encNat :=
    PolyTimeLinSpace.fst
  have hr : PolyTimeLinSpace (fun p : ℕ × ℕ => p.2) (encPair encNat encNat) encNat :=
    PolyTimeLinSpace.snd
  have hr2 := (hr.natPow 2).natSucc
  have hmax1 := PolyTimeLinSpace.iteDecide (hm.natLe hr2) hr2 hm
  have hmax2 := PolyTimeLinSpace.iteDecide (hmax1.natLe (.const 2)) (.const 2) hmax1
  exact hmax2.of_fun_eq fun p => by
    dsimp only [cwPrimeBase_eq]
    by_cases h1 : p.1 ≤ p.2 ^ 2 + 1
    · by_cases h2 : p.2 ^ 2 + 1 ≤ 2 <;> simp [h1, h2, max_def]
    · by_cases h2 : p.1 ≤ 2 <;> simp [h1, h2, max_def]

theorem primeSearchStart_ptls :
    PolyTimeLinSpace (fun p : ℕ × ℕ => primeSearchStart p.1 p.2)
      (encPair encNat encNat) encPrimeSearchState :=
  cwPrimeBase_ptls.natSucc.prod ((PolyTimeLinSpace.const 2).prod (PolyTimeLinSpace.const false))

theorem primeSearchDone_ptls : PolyTimeLinSpace primeSearchDone encPrimeSearchState encBool :=
  PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd

theorem primeSearchAns_ptls : PolyTimeLinSpace primeSearchAns encPrimeSearchState encNat :=
  PolyTimeLinSpace.fst

theorem primeSearchAct_ptls : PolyTimeLinSpace primeSearchAct encPrimeSearchState encStackAct :=
  PolyTimeLinSpace.const StackAct.nop

theorem primeSearchNext_ptls :
    PolyTimeLinSpace primeSearchNext (encPair encPrimeSearchState (encOption encBool))
      encPrimeSearchState := by
  let encIn := encPair encPrimeSearchState (encOption encBool)
  have hS : PolyTimeLinSpace (fun p : PrimeSearchState × Option Bool => p.1) encIn
      encPrimeSearchState := PolyTimeLinSpace.fst
  have hCand := PolyTimeLinSpace.fst.comp hS
  have hD := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hS
  have hDone := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hS
  have hStop : PolyTimeLinSpace (fun p : PrimeSearchState × Option Bool => (p.1.1, p.1.2.1, true))
      encIn encPrimeSearchState :=
    hCand.prod (hD.prod (PolyTimeLinSpace.const (encA := encIn) true))
  have hIncC : PolyTimeLinSpace
      (fun p : PrimeSearchState × Option Bool => (p.1.1 + 1, 2, false))
      encIn encPrimeSearchState :=
    hCand.natSucc.prod ((PolyTimeLinSpace.const (encA := encIn) 2).prod
      (PolyTimeLinSpace.const (encA := encIn) false))
  have hIncD : PolyTimeLinSpace
      (fun p : PrimeSearchState × Option Bool => (p.1.1, p.1.2.1 + 1, false))
      encIn encPrimeSearchState :=
    hCand.prod (hD.natSucc.prod (PolyTimeLinSpace.const (encA := encIn) false))
  exact hDone.ite hS
    (PolyTimeLinSpace.iteDecide (hCand.natLe hD) hStop
      (PolyTimeLinSpace.iteDecide ((hCand.natMod hD).eq (.const 0)) hIncC hIncD))

theorem length_encPrimeSearchState_le {cand d B : ℕ} {done : Bool}
    (hc : cand ≤ B) (hd : d ≤ B) :
    (encPrimeSearchState (cand, d, done)).length ≤ 8 * (Nat.log2 B + 1) + 8 := by
  have h1 := (length_encNat_le_of_le hc).trans (length_encNat_le_log2_succ B)
  have h2 := (length_encNat_le_of_le hd).trans (length_encNat_le_log2_succ B)
  simp only [encPrimeSearchState, length_encPair, encBool_apply, List.length_singleton]
  omega

/-- `cwPrime m r` is the *least* prime strictly above `cwPrimeBase m r`. -/
theorem cwPrime_minimal (m r q : ℕ) (hgt : cwPrimeBase m r < q) (hlt : q < cwPrime m r) :
    ¬ Nat.Prime q := by
  set B := cwPrimeBase m r
  have hinv : ∀ k, (primeSearchStep^[k] (B, 1, 0)).1 = B ∧
      (primeSearchStep^[k] (B, 1, 0)).2.1 = 1 + k ∧
      (((primeSearchStep^[k] (B, 1, 0)).2.2 = 0 ∧ ∀ j, 1 ≤ j → j ≤ k → ¬ Nat.Prime (B + j)) ∨
        (∃ j, 1 ≤ j ∧ j ≤ k ∧ (primeSearchStep^[k] (B, 1, 0)).2.2 = B + j ∧
          Nat.Prime (B + j) ∧ ∀ i, 1 ≤ i → i < j → ¬ Nat.Prime (B + i))) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, Or.inl ⟨rfl, fun j h1 h0 => by omega⟩⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3⟩ := ih
      set st := primeSearchStep^[k] (B, 1, 0)
      refine ⟨by simp [primeSearchStep_eq, h1], by simp [primeSearchStep_eq, h2]; omega, ?_⟩
      rcases h3 with ⟨h0, hnone⟩ | ⟨j, hj1, hjk, hans, hpr, hmin⟩
      · simp only [primeSearchStep_eq, h1, h2, h0, decide_true, Bool.true_and]
        by_cases hp : Nat.Prime (B + (1 + k))
        · have ht : isPrimeBool (B + (1 + k)) = true := (isPrimeBool_eq_true_iff _).mpr hp
          simp only [ht, ↓reduceIte]
          exact Or.inr ⟨1 + k, by omega, by omega, rfl, hp, fun i hi1 hilt =>
            hnone i hi1 (by omega)⟩
        · have hf : isPrimeBool (B + (1 + k)) = false :=
            Bool.eq_false_iff.mpr fun ht => hp ((isPrimeBool_eq_true_iff _).mp ht)
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          refine Or.inl ⟨trivial, fun i hi1 hik => ?_⟩
          by_cases heq : i = k + 1
          · subst heq; simpa [Nat.add_comm] using hp
          · exact hnone i hi1 (by omega)
      · have hne0 : st.2.2 ≠ 0 := by rw [hans]; omega
        simp only [primeSearchStep_eq, h1, h2, hne0, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨j, hj1, by omega, hans, hpr, hmin⟩
  obtain ⟨_, _, hres⟩ := hinv B
  have hcw_eq : cwPrime m r = (primeSearchStep^[B] (B, 1, 0)).2.2 := rfl
  rcases hres with ⟨h0, _⟩ | ⟨j, _, _, hans, _, hmin⟩
  · have hpos := (cwPrime_spec m r).1.pos
    rw [hcw_eq, h0] at hpos; omega
  · rw [hcw_eq, hans] at hlt
    have := hmin (q - B) (by omega) (by omega)
    have hq : B + (q - B) = q := by omega
    rwa [hq] at this

/-- Exact execution specification of `PrimeSearchState` with terminal encoding-length bound. -/
theorem primeSearch_run_sz (input : List Bool) (m r subSmax PosMax : ℕ)
    (hSz : ∀ cand ≤ 2 * cwPrimeBase m r, ∀ d ≤ 2 * cwPrimeBase m r, ∀ done : Bool,
      (encPrimeSearchState (cand, d, done)).length ≤ subSmax) :
    ∃ s1, DetSubRun encPrimeSearchState primeSearchDone primeSearchAct primeSearchNext
        input subSmax PosMax (4 * (cwPrimeBase m r) ^ 2 + 4) (primeSearchStart m r) s1 ∧
      primeSearchAns s1 = cwPrime m r ∧ (encPrimeSearchState s1).length ≤ subSmax := by
  set B := cwPrimeBase m r
  set P := cwPrime m r
  have hP_spec := cwPrime_spec m r
  have hP_pr : Nat.Prime P := hP_spec.1
  have hP_gt : B < P := hP_spec.2.1
  have hP_le : P ≤ 2 * B := hP_spec.2.2
  have hB2 : 2 ≤ B := by dsimp only [B, cwPrimeBase_eq]; omega
  -- Inner trial-division loop on a single candidate `cand`.
  have hinner : ∀ (cand : ℕ) (hc2 : 2 ≤ cand) (hcP : cand ≤ P) (remD : ℕ)
      (hrem : remD ≤ cand - 2),
      let d := cand - remD
      (∀ j, 2 ≤ j → j < d → cand % j ≠ 0) →
      (Nat.Prime cand →
        DetSubRun encPrimeSearchState primeSearchDone primeSearchAct primeSearchNext
          input subSmax PosMax (remD + 1) (cand, d, false) (cand, cand, true)) ∧
      (¬ Nat.Prime cand → ∀ s1 steps,
        DetSubRun encPrimeSearchState primeSearchDone primeSearchAct primeSearchNext
          input subSmax PosMax steps (cand + 1, 2, false) s1 →
        DetSubRun encPrimeSearchState primeSearchDone primeSearchAct primeSearchNext
          input subSmax PosMax (remD + steps) (cand, d, false) s1) := by
    intro cand hc2 hcP remD
    induction remD with
    | zero =>
      dsimp only
      intro _ hnodiv
      simp only [Nat.sub_zero] at hnodiv ⊢
      have hpr : Nat.Prime cand := by
        rw [Nat.prime_def_lt]
        refine ⟨hc2, fun j hjlt hjdvd => ?_⟩
        by_cases hj2 : 2 ≤ j
        · exact absurd (Nat.mod_eq_zero_of_dvd hjdvd) (hnodiv j hj2 hjlt)
        · have hj0 : j ≠ 0 := fun h0 => by subst h0; simp at hjdvd; omega
          omega
      refine ⟨fun _ => ?_, fun hnot => absurd hpr hnot⟩
      refine DetSubRun.of_nop (hSz cand (hcP.trans hP_le) cand (hcP.trans hP_le) false) rfl rfl ?_
      simp only [primeSearchNext, Bool.false_eq_true, le_refl, ↓reduceIte]
      exact DetSubRun.of_done rfl (hSz cand (hcP.trans hP_le) cand (hcP.trans hP_le) true)
    | succ remD ih =>
      dsimp only
      intro hrem hnodiv
      set d := cand - (remD + 1)
      have hd_lt : d < cand := by omega
      have hd_ge2 : 2 ≤ d := by omega
      have hd_succ : d + 1 = cand - remD := by omega
      have hnotle : ¬ cand ≤ d := by omega
      constructor
      · intro hpr
        have hmod : cand % d ≠ 0 := fun h0 => by
          rcases hpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h1 | hself <;> omega
        have hnodiv' : ∀ j, 2 ≤ j → j < cand - remD → cand % j ≠ 0 := fun j hj2 hjlt => by
          by_cases heq : j = d
          · subst heq; exact hmod
          · exact hnodiv j hj2 (by omega)
        have hrec := (ih (by omega) hnodiv').1 hpr
        refine DetSubRun.of_nop (hSz cand (hcP.trans hP_le) d (hd_lt.le.trans (hcP.trans hP_le))
          false) rfl rfl ?_
        simp only [primeSearchNext, Bool.false_eq_true, hnotle, hmod, hd_succ, ↓reduceIte]
        exact hrec
      · intro hnot s1 steps hnext
        by_cases hmod : cand % d = 0
        · have hsub : remD + 1 + steps = (remD + steps) + 1 := by omega
          rw [hsub]
          refine DetSubRun.of_nop (hSz cand (hcP.trans hP_le) d (hd_lt.le.trans (hcP.trans hP_le))
            false) rfl rfl ?_
          simp only [primeSearchNext, Bool.false_eq_true, hnotle, hmod, ↓reduceIte]
          exact hnext.mono (by omega)
        · have hnodiv' : ∀ j, 2 ≤ j → j < cand - remD → cand % j ≠ 0 := fun j hj2 hjlt => by
            by_cases heq : j = d
            · subst heq; exact hmod
            · exact hnodiv j hj2 (by omega)
          have hsub : remD + 1 + steps = (remD + steps) + 1 := by omega
          rw [hsub]
          refine DetSubRun.of_nop (hSz cand (hcP.trans hP_le) d (hd_lt.le.trans (hcP.trans hP_le))
            false) rfl rfl ?_
          simp only [primeSearchNext, Bool.false_eq_true, hnotle, hmod, hd_succ, ↓reduceIte]
          exact (ih (by omega) hnodiv').2 hnot s1 steps hnext
  -- Outer loop over candidates `cand = P - remC` up to `P`.
  have houter : ∀ (remC : ℕ), remC ≤ P - (B + 1) →
      DetSubRun encPrimeSearchState primeSearchDone primeSearchAct primeSearchNext
        input subSmax PosMax ((remC + 1) * P + 1) (P - remC, 2, false) (P, P, true) := by
    intro remC
    induction remC with
    | zero =>
      intro _
      simp only [Nat.sub_zero, zero_add, one_mul]
      have hP2 : 2 ≤ P := hP_pr.two_le
      have h1 := (hinner P hP2 le_rfl (P - 2) le_rfl (fun j hj2 hjlt => by omega)).1 hP_pr
      have hsub : P - (P - 2) = 2 := by omega
      rw [hsub] at h1
      exact h1.mono (by omega)
    | succ remC ih =>
      intro hrem
      set cand := P - (remC + 1)
      have hcand_gt : B < cand := by omega
      have hcand_lt : cand < P := by omega
      have hcand_ge2 : 2 ≤ cand := by omega
      have hcand_succ : cand + 1 = P - remC := by omega
      have hnotpr : ¬ Nat.Prime cand := cwPrime_minimal m r cand hcand_gt hcand_lt
      have hnext := ih (by omega)
      rw [← hcand_succ] at hnext
      have hstep := (hinner cand hcand_ge2 hcand_lt.le (cand - 2) le_rfl
        (fun j hj2 hjlt => by omega)).2 hnotpr (P, P, true) ((remC + 1) * P + 1) hnext
      have hsub : cand - (cand - 2) = 2 := by omega
      rw [hsub] at hstep
      have hle : cand - 2 + ((remC + 1) * P + 1) ≤ (remC + 1 + 1) * P + 1 := by
        have : (remC + 1 + 1) * P = (remC + 1) * P + P := by ring
        omega
      exact hstep.mono hle
  have hfinal := houter (P - (B + 1)) le_rfl
  have hsub : P - (P - (B + 1)) = B + 1 := by omega
  rw [hsub] at hfinal
  have hfuel : (P - (B + 1) + 1) * P + 1 ≤ 4 * B ^ 2 + 4 := by
    have h1 : P - (B + 1) + 1 ≤ 2 * B := by omega
    have h2 := Nat.mul_le_mul h1 hP_le
    have h3 : 2 * B * (2 * B) = 4 * B ^ 2 := by ring
    omega
  exact ⟨(P, P, true), hfinal.mono hfuel, rfl, hSz P hP_le P hP_le true⟩

/-- Exact execution specification of `PrimeSearchState`: finds `cwPrime m r` in at most
`4 * (cwPrimeBase m r) ^ 2 + 4` steps with all states bounded by `2 * cwPrimeBase m r`. -/
theorem primeSearch_run (input : List Bool) (m r subSmax PosMax : ℕ)
    (hSz : ∀ cand ≤ 2 * cwPrimeBase m r, ∀ d ≤ 2 * cwPrimeBase m r, ∀ done : Bool,
      (encPrimeSearchState (cand, d, done)).length ≤ subSmax) :
    ∃ s1, DetSubRun encPrimeSearchState primeSearchDone primeSearchAct primeSearchNext
        input subSmax PosMax (4 * (cwPrimeBase m r) ^ 2 + 4) (primeSearchStart m r) s1 ∧
      primeSearchAns s1 = cwPrime m r := by
  obtain ⟨s1, hrun, hans, _⟩ := primeSearch_run_sz input m r subSmax PosMax hSz
  exact ⟨s1, hrun, hans⟩

end PrimeSearch

/-! ### Semantic API Lemmas -/

theorem encWordReadState_eq :
    encWordReadState =
      encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))) := rfl

theorem wordReadDefault_eq : wordReadDefault = (0, 0, 0, 0, 1) := rfl

theorem wordReadDone_eq (s : WordReadState) : wordReadDone s = decide (s.2.2.1 ≤ s.2.1) := rfl

theorem wordReadAct_eq (s : WordReadState) :
    wordReadAct s = if s.2.1 < s.2.2.1 then .readInput (s.1 + s.2.1) else .nop := rfl

theorem primeSearchNext_eq (p : PrimeSearchState × Option Bool) :
    primeSearchNext p =
      let (cand, d, done) := p.1
      if done then p.1
      else if cand ≤ d then (cand, d, true)
      else if cand % d = 0 then (cand + 1, 2, false)
      else (cand, d + 1, false) := rfl

end Papers.arxiv_2512_09374
