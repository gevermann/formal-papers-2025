module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.OVLemma9
public import CslibFrontier.Computability.Complexity.FineGrained.Diameter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Binary-Encoded Partial DFAs and Two-Pass Streaming OV Reduction

This module defines the binary-encoded partial DFA representation `EncDFA` (`encDFA`) over the
three-letter alphabet `OVAlpha = {#, 0, 1}`, the language `UWMinDFA` of valid minimal trimmed
encoded partial DFAs recognizing a universally Wheeler language, and the explicit two-pass
streaming reduction `ovToEncDFA` (`ovToEncDFABits`) from `Cslib.Complexity.OV` to `EncDFA`.

* **Pass 1 (`ovScanRun`, `ovScanParams`)**: a single streaming fold over an encoded OV bitstring
  extracting `(((n₁, n₂), d), k)` where `n₁ = |A|`, `n₂ = |B|`, `d = OV.dim (A, B)`, and
  `k = ovK n₁ n₂`.
* **Pass 2 (`ovParseRun`, `ovToEncDFABits`)**: a parametric streaming pass emitting the state list
  and transition list of `ovDFA p` using the canonical integer state coding `OVState.toNat`.

Faithfulness (`ovToEncDFA_isValid`, `ovToEncDFA_iso`, `ovToEncDFA_mem_uwMinDFA_iff`) is proved in
`OVEncodingCorrect.lean`, multi-tape Turing machine running-time bounds live in
`OVEncodingTime.lean`, and Theorem 2 (`thm:lower bound`) lives in `LowerBound.lean`.

## Main definitions

* `Papers.arxiv_2504_19537.encOVAlpha`
* `Papers.arxiv_2504_19537.EncDFA`, `Papers.arxiv_2504_19537.encDFA`
* `Papers.arxiv_2504_19537.EncDFA.IsValid`, `Papers.arxiv_2504_19537.EncDFA.toPDFA`
* `Papers.arxiv_2504_19537.UWMinDFA`
* `Papers.arxiv_2504_19537.ovScanRun`, `Papers.arxiv_2504_19537.ovScanParams`
* `Papers.arxiv_2504_19537.ovToEncDFABits`, `Papers.arxiv_2504_19537.ovToEncDFA`

## Main results

* `Papers.arxiv_2504_19537.EncDFA.length_states_add_transitions_le`
* `Papers.arxiv_2504_19537.EncDFA.toPDFA_step_eq_some_iff`
* `Papers.arxiv_2504_19537.ovScanParams_encOV`
* `Papers.arxiv_2504_19537.ovParseRun_encOV`
-/

public section

namespace Papers.arxiv_2504_19537

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Binary-encoded partial DFAs over `OVAlpha` -/

/-- Fixed-length 2-bit binary encoding of the 3-letter alphabet `OVAlpha = {#, 0, 1}`. -/
@[expose]
def encOVAlpha : OVAlpha ↪ List Bool :=
  ⟨fun c => match c with
    | .hash => [false, false]
    | .zero => [false, true]
    | .one => [true, false],
   by rintro (_ | _ | _) (_ | _ | _) h <;> first | rfl | cases h⟩

/-- A partial DFA over `OVAlpha = {#, 0, 1}` represented explicitly by lists of integer state
labels, an optional start state, transitions `((src, label), dst)`, and accepting states. -/
@[ext]
structure EncDFA where
  /-- Declared integer state identifiers. -/
  states : List ℕ
  /-- Optional start state identifier. -/
  start : Option ℕ
  /-- Declared transitions `((src, c), dst)`. -/
  transitions : List ((ℕ × OVAlpha) × ℕ)
  /-- Declared accepting state identifiers. -/
  accepts : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EncDFA` as nested framed pairs/lists in `Turing.MultiTapeTM`. -/
@[expose]
def encDFA : EncDFA ↪ List Bool :=
  ⟨fun D =>
    encPair (encList encNat)
      (encPair (encOption encNat)
        (encPair (encList (encPair (encPair encNat encOVAlpha) encNat))
          (encList encNat)))
      (D.states, (D.start, (D.transitions, D.accepts))),
   fun D₁ D₂ h => by
    have h' := (encPair _ _).injective h
    cases D₁; cases D₂
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, rfl⟩
    rfl⟩

/-- The number of listed states plus transitions never exceeds the encoded bit length. -/
theorem EncDFA.length_states_add_transitions_le (D : EncDFA) :
    D.states.length + D.transitions.length ≤ (encDFA D).length := by
  have hlen : (encDFA D).length =
      2 * (encList encNat D.states).length + 1 +
        (2 * (encOption encNat D.start).length + 1 +
          (2 * (encList (encPair (encPair encNat encOVAlpha) encNat) D.transitions).length + 1 +
            (encList encNat D.accepts).length)) := by
    change (encPair (encList encNat)
      (encPair (encOption encNat)
        (encPair (encList (encPair (encPair encNat encOVAlpha) encNat))
          (encList encNat)))
      (D.states, (D.start, (D.transitions, D.accepts)))).length = _
    simp only [length_encPair]
  have h1 := length_le_length_encList encNat D.states
  have h2 := length_le_length_encList (encPair (encPair encNat encOVAlpha) encNat) D.transitions
  omega

/-- Every binary-encoded partial DFA has strictly positive encoding length. -/
theorem EncDFA.length_encDFA_pos (D : EncDFA) : 0 < (encDFA D).length := by
  have hlen : (encDFA D).length =
      2 * (encList encNat D.states).length + 1 +
        (encPair (encOption encNat)
          (encPair (encList (encPair (encPair encNat encOVAlpha) encNat))
            (encList encNat)) (D.start, (D.transitions, D.accepts))).length := by
    change (encPair (encList encNat) _ (D.states, _)).length = _
    rw [length_encPair]
  omega

/-- Structural validity of an `EncDFA`: start, accepting states, and transition endpoints lie in
`states`, and transitions are deterministic on `(src, label)`. -/
structure EncDFA.IsValid (D : EncDFA) : Prop where
  start_mem : ∀ q, D.start = some q → q ∈ D.states
  trans_src_mem : ∀ q c q', ((q, c), q') ∈ D.transitions → q ∈ D.states
  trans_dst_mem : ∀ q c q', ((q, c), q') ∈ D.transitions → q' ∈ D.states
  trans_det : ∀ q c q₁ q₂, ((q, c), q₁) ∈ D.transitions → ((q, c), q₂) ∈ D.transitions → q₁ = q₂
  accept_mem : ∀ q, q ∈ D.accepts → q ∈ D.states

/-- The partial DFA on the finite subtype `{q : ℕ // q ∈ D.states}` represented by `D`. -/
@[expose]
def EncDFA.toPDFA (D : EncDFA) : PDFA OVAlpha {q : ℕ // q ∈ D.states} where
  start := match D.start with
    | none => none
    | some q => if h : q ∈ D.states then some ⟨q, h⟩ else none
  step s c := match D.transitions.find? (fun e => decide (e.1 = (s.1, c))) with
    | none => none
    | some e => if h : e.2 ∈ D.states then some ⟨e.2, h⟩ else none
  accept := {s | s.1 ∈ D.accepts}

theorem EncDFA.toPDFA_start_of_some {D : EncDFA} {q : ℕ}
    (hs : D.start = some q) (hq : q ∈ D.states) :
    D.toPDFA.start = some ⟨q, hq⟩ := by
  simp [EncDFA.toPDFA, hs, hq]

theorem EncDFA.toPDFA_step_of_transitions_nil {D : EncDFA} (ht : D.transitions = [])
    (s : {q : ℕ // q ∈ D.states}) (c : OVAlpha) :
    D.toPDFA.step s c = none := by
  simp [EncDFA.toPDFA, ht]

@[simp] theorem EncDFA.mem_toPDFA_accept_iff {D : EncDFA} (s : {q : ℕ // q ∈ D.states}) :
    s ∈ D.toPDFA.accept ↔ s.1 ∈ D.accepts := Iff.rfl

theorem EncDFA.toPDFA_step_eq_some_iff {D : EncDFA} (hV : D.IsValid)
    (s t : {q : ℕ // q ∈ D.states}) (c : OVAlpha) :
    D.toPDFA.step s c = some t ↔ ((s.1, c), t.1) ∈ D.transitions := by
  dsimp only [EncDFA.toPDFA]
  constructor
  · intro h
    cases hf : D.transitions.find? (fun e => decide (e.1 = (s.1, c))) with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      have hmem : e ∈ D.transitions := List.mem_of_find?_eq_some hf
      have hdec : decide (e.1 = (s.1, c)) = true :=
        List.find?_some (p := fun x : (ℕ × OVAlpha) × ℕ => decide (x.1 = (s.1, c))) hf
      have he1 : e.1 = (s.1, c) := of_decide_eq_true hdec
      have hdst : e.2 ∈ D.states := hV.trans_dst_mem s.1 c e.2 (by rwa [← he1])
      simp only [hdst, ↓reduceDIte, Option.some.injEq] at h
      have hval : e.2 = t.1 := congrArg Subtype.val h
      rcases e with ⟨⟨q₁, c₁⟩, q₂⟩
      simp only [Prod.mk.injEq] at he1
      rcases he1 with ⟨rfl, rfl⟩
      simp only at hval
      rwa [← hval]
  · intro hmem
    have hex : ∃ e ∈ D.transitions, decide (e.1 = (s.1, c)) = true :=
      ⟨((s.1, c), t.1), hmem, decide_eq_true rfl⟩
    rcases Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex) with ⟨e, hf⟩
    rw [hf]
    have hem : e ∈ D.transitions := List.mem_of_find?_eq_some hf
    have hdec : decide (e.1 = (s.1, c)) = true :=
      List.find?_some (p := fun x : (ℕ × OVAlpha) × ℕ => decide (x.1 = (s.1, c))) hf
    have he1 : e.1 = (s.1, c) := of_decide_eq_true hdec
    have he2 : e.2 = t.1 := by
      rcases e with ⟨⟨q₁, c₁⟩, q₂⟩
      simp only [Prod.mk.injEq] at he1
      rcases he1 with ⟨rfl, rfl⟩
      exact hV.trans_det s.1 c₁ q₂ t.1 hem hmem
    have hdst : e.2 ∈ D.states := by rw [he2]; exact t.2
    simp only [hdst, ↓reduceDIte, Option.some.injEq]
    exact Subtype.ext he2

/-- The language of valid, minimal trimmed binary-encoded partial DFAs over `{#, 0, 1}` whose
recognized language is universally Wheeler (`main.tex:572-575`). -/
def UWMinDFA : Set EncDFA :=
  {D | D.IsValid ∧ D.toPDFA.IsMinimalTrimmed ∧ IsUniversallyWheeler D.toPDFA.accepts}

/-- Membership characterization for `UWMinDFA`. -/
theorem mem_uwMinDFA_iff {D : EncDFA} :
    D ∈ UWMinDFA ↔
      D.IsValid ∧ D.toPDFA.IsMinimalTrimmed ∧ IsUniversallyWheeler D.toPDFA.accepts :=
  Iff.rfl

/-! ### Raw integer state codes matching `OVState.toNat` -/

/-- Canonical integer code of `OVState.start`. -/
abbrev ovCodeStart : ℕ := 0
/-- Canonical integer code of `OVState.entA len val`. -/
abbrev ovCodeEntA (d k len val : ℕ) : ℕ := 1 + 22 * (val * ovStride d k + len)
/-- Canonical integer code of `OVState.entALeaf i`. -/
abbrev ovCodeEntALeaf (i : ℕ) : ℕ := 2 + 22 * i
/-- Canonical integer code of `OVState.entAP i`. -/
abbrev ovCodeEntAP (i : ℕ) : ℕ := 3 + 22 * i
/-- Canonical integer code of `OVState.entAQ i`. -/
abbrev ovCodeEntAQ (i : ℕ) : ℕ := 4 + 22 * i
/-- Canonical integer code of `OVState.entAZ i`. -/
abbrev ovCodeEntAZ (i : ℕ) : ℕ := 5 + 22 * i
/-- Canonical integer code of `OVState.entB len val`. -/
abbrev ovCodeEntB (d k len val : ℕ) : ℕ := 6 + 22 * (val * ovStride d k + len)
/-- Canonical integer code of `OVState.entBLeaf j`. -/
abbrev ovCodeEntBLeaf (j : ℕ) : ℕ := 7 + 22 * j
/-- Canonical integer code of `OVState.entBP j`. -/
abbrev ovCodeEntBP (j : ℕ) : ℕ := 8 + 22 * j
/-- Canonical integer code of `OVState.entBZ j`. -/
abbrev ovCodeEntBZ (j : ℕ) : ℕ := 9 + 22 * j
/-- Canonical integer code of `OVState.vecA i r`. -/
abbrev ovCodeVecA (d k i r : ℕ) : ℕ := 10 + 22 * (i * ovStride d k + r)
/-- Canonical integer code of `OVState.revA h val`. -/
abbrev ovCodeRevA (d k h val : ℕ) : ℕ := 11 + 22 * (val * ovStride d k + h)
/-- Canonical integer code of `OVState.sepA2`. -/
abbrev ovCodeSepA2 : ℕ := 12
/-- Canonical integer code of `OVState.fwdA len val`. -/
abbrev ovCodeFwdA (d k len val : ℕ) : ℕ := 13 + 22 * (val * ovStride d k + len)
/-- Canonical integer code of `OVState.tailA i t`. -/
abbrev ovCodeTailA (d k i t : ℕ) : ℕ := 14 + 22 * (i * ovStride d k + t)
/-- Canonical integer code of `OVState.vecB j r`. -/
abbrev ovCodeVecB (d k j r : ℕ) : ℕ := 15 + 22 * (j * ovStride d k + r)
/-- Canonical integer code of `OVState.midB j t`. -/
abbrev ovCodeMidB (d k j t : ℕ) : ℕ := 16 + 22 * (j * ovStride d k + t)
/-- Canonical integer code of `OVState.revB h val`. -/
abbrev ovCodeRevB (d k h val : ℕ) : ℕ := 17 + 22 * (val * ovStride d k + h)
/-- Canonical integer code of `OVState.sepB4 t`. -/
abbrev ovCodeSepB4 (t : ℕ) : ℕ := 18 + 22 * t
/-- Canonical integer code of `OVState.fwdB len val`. -/
abbrev ovCodeFwdB (d k len val : ℕ) : ℕ := 19 + 22 * (val * ovStride d k + len)
/-- Canonical integer code of `OVState.sepB5 j t`. -/
abbrev ovCodeSepB5 (d k j t : ℕ) : ℕ := 20 + 22 * (j * ovStride d k + t)

/-! ### Pass 1: streaming parameter scan `ovScanParams` -/

/-- State of the Pass-1 streaming scan over an encoded OV bitstring:
`((((parseState, n₁), n₂), curLen), dMax)`. -/
abbrev OVScanState : Type := (((OV.ParseState × ℕ) × ℕ) × ℕ) × ℕ

/-- Parameters extracted by Pass 1: `(((n₁, n₂), d), k)`. -/
abbrev OVParams : Type := ((ℕ × ℕ) × ℕ) × ℕ

/-- Initial state of the Pass-1 scan. -/
@[expose]
def ovScanInit : OVScanState :=
  ((((((((false, false), false), 0), 0), 0), 0), 0), 0)

@[simp] theorem ovScanInit_parse :
    ovScanInit.1.1.1.1 = ((((false, false), false), 0), 0) := rfl
@[simp] theorem ovScanInit_n1 : ovScanInit.1.1.1.2 = 0 := rfl
@[simp] theorem ovScanInit_n2 : ovScanInit.1.1.2 = 0 := rfl
@[simp] theorem ovScanInit_cur : ovScanInit.1.2 = 0 := rfl
@[simp] theorem ovScanInit_dMax : ovScanInit.2 = 0 := rfl

/-- One bit step of the Pass-1 streaming scan. -/
@[expose]
def ovScanStep (st : OVScanState) (b : Bool) : OVScanState :=
  let ps := st.1.1.1.1
  let n₁ := st.1.1.1.2
  let n₂ := st.1.1.2
  let cur := st.1.2
  let dMax := st.2
  let ps' := OV.parseStep (ps, b)
  if !ps.1.1.1.1 && !ps.1.1.1.2 then
    ((((ps', n₁), n₂), cur), dMax)
  else if ps.1.1.2 then
    ((((ps', n₁), n₂), cur + 1), max dMax (cur + 1))
  else if b then
    ((((ps', n₁), n₂), cur), dMax)
  else if ps.1.1.1.1 then
    ((((ps', n₁), n₂ + 1), 0), dMax)
  else
    ((((ps', n₁ + 1), n₂), 0), dMax)

theorem ovScanStep_bounds (st : OVScanState) (b : Bool) (hcd : st.1.2 ≤ st.2) :
    let st' := ovScanStep st b
    st'.1.1.1.1.1.2 + st'.1.1.1.1.2 ≤ st.1.1.1.1.1.2 + st.1.1.1.1.2 + 1 ∧
      st'.1.1.1.2 + st'.1.1.2 ≤ st.1.1.1.2 + st.1.1.2 + 1 ∧
      st'.1.2 ≤ st'.2 ∧ st.2 ≤ st'.2 := by
  have hps : (OV.parseStep (st.1.1.1.1, b)).1.2 + (OV.parseStep (st.1.1.1.1, b)).2 ≤
      st.1.1.1.1.1.2 + st.1.1.1.1.2 + 1 := by
    unfold OV.parseStep
    split_ifs <;> simp only <;> omega
  dsimp only [ovScanStep]
  split_ifs <;> simp only <;> omega

/-- Result of running Pass 1 over a bitstring `x`. -/
@[expose]
def ovScanRun (x : List Bool) : OVScanState :=
  x.foldl ovScanStep ovScanInit

theorem ovScanRun_eq_foldl (x : List Bool) :
    ovScanRun x = x.foldl ovScanStep ovScanInit := rfl

theorem ovScanRun_append (x y : List Bool) :
    ovScanRun (x ++ y) = y.foldl ovScanStep (ovScanRun x) := by
  rw [ovScanRun_eq_foldl, ovScanRun_eq_foldl, List.foldl_append]

/-- Maximum vector length observed by Pass 1 on a bitstring `x`. -/
@[expose]
def ovScanMaxLen (x : List Bool) : ℕ :=
  (ovScanRun x).2

theorem ovScanMaxLen_eq_snd (x : List Bool) :
    ovScanMaxLen x = (ovScanRun x).2 := rfl

/-- Extract `(((n₁, n₂), d), k)` from the final Pass-1 scan state. -/
@[expose]
def ovParamsOfScan (st : OVScanState) : OVParams :=
  (((st.1.1.1.2, st.1.1.2), st.2), max (Nat.size (st.1.1.1.2 + st.1.1.2)) 1)

@[simp] theorem ovParamsOfScan_n1 (st : OVScanState) :
    (ovParamsOfScan st).1.1.1 = st.1.1.1.2 := rfl
@[simp] theorem ovParamsOfScan_n2 (st : OVScanState) :
    (ovParamsOfScan st).1.1.2 = st.1.1.2 := rfl
@[simp] theorem ovParamsOfScan_d (st : OVScanState) :
    (ovParamsOfScan st).1.2 = st.2 := rfl
@[simp] theorem ovParamsOfScan_k (st : OVScanState) :
    (ovParamsOfScan st).2 = max (Nat.size (st.1.1.1.2 + st.1.1.2)) 1 := rfl

/-- Parameters `(((n₁, n₂), d), k)` extracted from `x` in Pass 1. -/
@[expose]
def ovScanParams (x : List Bool) : OVParams :=
  ovParamsOfScan (ovScanRun x)

theorem ovScanParams_eq_ofScan (x : List Bool) :
    ovScanParams x = ovParamsOfScan (ovScanRun x) := rfl

private theorem ovScanRun_frame_snd (i k n₁ n₂ cur dMax : ℕ) (hcd : cur ≤ dMax)
    (v rest : List Bool) :
    (frame v ++ rest).foldl ovScanStep
      ((((((((true, false), false), i), k), n₁), n₂), cur), dMax) =
    rest.foldl ovScanStep
      ((((((((true, false), false), 0), k + 1), n₁), n₂ + 1), 0), max dMax (cur + v.length)) := by
  induction v generalizing i cur dMax with
  | nil =>
    have hm : max dMax (cur + 0) = dMax := max_eq_left (by omega)
    simp only [frame_nil, List.singleton_append, List.foldl_cons, ovScanStep, OV.parseStep,
      Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil, hm]
  | cons b v ih =>
    simp only [frame_cons, List.cons_append, List.foldl_cons, ovScanStep, OV.parseStep,
      Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [ih (i + 1) (cur + 1) (max dMax (cur + 1)) (le_max_right _ _)]
    have hmax : max (max dMax (cur + 1)) (cur + 1 + v.length) =
        max dMax (cur + (v.length + 1)) := by omega
    rw [hmax]

private theorem ovScanRun_frames_snd (k n₁ n₂ dMax : ℕ) (vs : List (List Bool)) (rest : List Bool) :
    (vs.flatMap frame ++ rest).foldl ovScanStep
      ((((((((true, false), false), 0), k), n₁), n₂), 0), dMax) =
    rest.foldl ovScanStep
      ((((((((true, false), false), 0), k + vs.length), n₁), n₂ + vs.length), 0),
        max dMax (listMax List.length vs)) := by
  induction vs generalizing k n₂ dMax with
  | nil => simp [listMax]
  | cons v vs ih =>
    rw [List.flatMap_cons, List.append_assoc, ovScanRun_frame_snd 0 k n₁ n₂ 0 dMax (Nat.zero_le _),
      ih (k + 1) (n₂ + 1) (max dMax (0 + v.length))]
    simp only [List.length_cons, listMax, List.map_cons, List.foldr_cons, Nat.zero_add]
    have h1 : k + 1 + vs.length = k + (vs.length + 1) := by omega
    have h2 : n₂ + 1 + vs.length = n₂ + (vs.length + 1) := by omega
    have h3 : max (max dMax v.length) (List.foldr max 0 (vs.map List.length)) =
        max dMax (max v.length (List.foldr max 0 (vs.map List.length))) := max_assoc _ _ _
    rw [h1, h2, h3]

private theorem ovScanRun_frame_fst (i k n₁ n₂ cur dMax : ℕ) (hcd : cur ≤ dMax)
    (v rest : List Bool) :
    ((frame v).flatMap (fun b => [true, b]) ++ rest).foldl ovScanStep
      ((((((((false, false), false), i), k), n₁), n₂), cur), dMax) =
    rest.foldl ovScanStep
      ((((((((false, false), false), 0), k + 1), n₁ + 1), n₂), 0), max dMax (cur + v.length)) := by
  induction v generalizing i cur dMax with
  | nil =>
    have hm : max dMax (cur + 0) = dMax := max_eq_left (by omega)
    simp only [frame_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.foldl_cons, ovScanStep, OV.parseStep, Bool.not_false, Bool.and_self,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_nil, hm]
  | cons b v ih =>
    simp only [frame_cons, List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons,
      ovScanStep, OV.parseStep, Bool.not_false, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, List.length_cons]
    cases b <;>
    · rw [ih (i + 1) (cur + 1) (max dMax (cur + 1)) (le_max_right _ _)]
      have hmax : max (max dMax (cur + 1)) (cur + 1 + v.length) =
          max dMax (cur + (v.length + 1)) := by omega
      rw [hmax]

private theorem ovScanRun_frames_fst (k n₁ n₂ dMax : ℕ) (vs : List (List Bool)) (rest : List Bool) :
    ((vs.flatMap frame).flatMap (fun b => [true, b]) ++ rest).foldl ovScanStep
      ((((((((false, false), false), 0), k), n₁), n₂), 0), dMax) =
    rest.foldl ovScanStep
      ((((((((false, false), false), 0), k + vs.length), n₁ + vs.length), n₂), 0),
        max dMax (listMax List.length vs)) := by
  induction vs generalizing k n₁ dMax with
  | nil => simp [listMax]
  | cons v vs ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.append_assoc,
      ovScanRun_frame_fst 0 k n₁ n₂ 0 dMax (Nat.zero_le _),
      ih (k + 1) (n₁ + 1) (max dMax (0 + v.length))]
    simp only [List.length_cons, listMax, List.map_cons, List.foldr_cons, Nat.zero_add]
    have h1 : k + 1 + vs.length = k + (vs.length + 1) := by omega
    have h2 : n₁ + 1 + vs.length = n₁ + (vs.length + 1) := by omega
    have h3 : max (max dMax v.length) (List.foldr max 0 (vs.map List.length)) =
        max dMax (max v.length (List.foldr max 0 (vs.map List.length))) := max_assoc _ _ _
    rw [h1, h2, h3]

private theorem listMax_append {α : Type*} (f : α → ℕ) (l₁ l₂ : List α) :
    listMax f (l₁ ++ l₂) = max (listMax f l₁) (listMax f l₂) := by
  induction l₁ with
  | nil => simp [listMax]
  | cons a l₁ ih =>
    simp only [List.cons_append, listMax, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

theorem ovScanRun_encOV (p : List (List Bool) × List (List Bool)) :
    ovScanRun (encOV p) =
      ((((((((true, false), false), 0), p.1.length + p.2.length), p.1.length), p.2.length), 0),
        OV.dim p) := by
  have hl (l : List (List Bool)) : encList encBits l = l.flatMap frame := rfl
  have e : encOV p = (p.1.flatMap frame).flatMap (fun b => [true, b]) ++
      (false :: p.2.flatMap frame ++ []) := by
    simp only [encOV, encPair_apply, frame, hl, List.append_nil, List.append_assoc,
      List.singleton_append]
  unfold ovScanRun ovScanInit
  rw [e, ovScanRun_frames_fst, List.cons_append, List.foldl_cons]
  have hstep : ovScanStep
      ((((((((false, false), false), 0), 0 + p.1.length), 0 + p.1.length), 0), 0),
        max 0 (listMax List.length p.1)) false =
      ((((((((true, false), false), 0), p.1.length), p.1.length), 0), 0),
        listMax List.length p.1) := by
    simp [ovScanStep, OV.parseStep]
  rw [hstep, ovScanRun_frames_snd, List.foldl_nil]
  simp only [Nat.zero_add, OV.dim, listMax_append]

theorem ovScanParams_encOV (p : List (List Bool) × List (List Bool)) :
    ovScanParams (encOV p) = (((p.1.length, p.2.length), OV.dim p), ovK p.1.length p.2.length) := by
  simp [ovScanParams, ovParamsOfScan, ovScanRun_encOV, ovK_eq_max]

theorem ovScanMaxLen_encOV (p : List (List Bool) × List (List Bool)) :
    ovScanMaxLen (encOV p) = OV.dim p := by
  simp [ovScanMaxLen, ovScanRun_encOV]

/-! ### Pass 2: parametric streaming parser and emitters -/

/-- Concatenated outputs of a list of vectors, where `g k v.length` is emitted after vector `k`. -/
@[expose]
def ovVecsOut {β : Type} (f : ℕ → ℕ → Bool → List β) (g : ℕ → ℕ → List β) :
    ℕ → List (List Bool) → List β
  | _, [] => []
  | k, v :: vs => OV.bitsOut (f k) 0 v ++ g k v.length ++ ovVecsOut f g (k + 1) vs

@[simp] theorem ovVecsOut_nil {β : Type} (f : ℕ → ℕ → Bool → List β) (g : ℕ → ℕ → List β)
    (k : ℕ) : ovVecsOut f g k [] = [] := rfl

@[simp] theorem ovVecsOut_cons {β : Type} (f : ℕ → ℕ → Bool → List β) (g : ℕ → ℕ → List β)
    (k : ℕ) (v : List Bool) (vs : List (List Bool)) :
    ovVecsOut f g k (v :: vs) = OV.bitsOut (f k) 0 v ++ g k v.length ++ ovVecsOut f g (k + 1) vs :=
  rfl

theorem mem_ovVecsOut {β : Type} {f : ℕ → ℕ → Bool → List β} {g : ℕ → ℕ → List β} {k : ℕ}
    {vs : List (List Bool)} {x : β} :
    x ∈ ovVecsOut f g k vs ↔ ∃ j, ∃ h : j < vs.length,
      (∃ i, ∃ hi : i < vs[j].length, x ∈ f (k + j) i vs[j][i]) ∨ x ∈ g (k + j) vs[j].length := by
  induction vs generalizing k with
  | nil => simp
  | cons v vs ih =>
    simp only [ovVecsOut, List.mem_append, ih, OV.mem_bitsOut, List.length_cons, Nat.zero_add]
    constructor
    · rintro ((⟨i, hi, h⟩ | h) | ⟨j, hj, h⟩)
      · exact ⟨0, by omega, Or.inl ⟨i, by simpa using hi, by simpa using h⟩⟩
      · exact ⟨0, by omega, Or.inr (by simpa using h)⟩
      · exact ⟨j + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h⟩
    · rintro ⟨j, hj, h⟩
      rcases j with _ | j
      · rcases h with ⟨i, hi, h⟩ | h
        · exact Or.inl (Or.inl ⟨i, by simpa using hi, by simpa using h⟩)
        · exact Or.inl (Or.inr (by simpa using h))
      · exact Or.inr ⟨j, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h⟩

/-- Parametric round emitter: receives the Pass-1 parameters together with `(side, idx, r, b)`. -/
@[expose]
def ovParseEmit {β : Type}
    (f : OVParams → Bool → ℕ → ℕ → Bool → List β)
    (g : OVParams → Bool → ℕ → ℕ → List β)
    (p : (OVParams × OV.ParseState) × Bool) : List β :=
  let params := p.1.1
  let ps := p.1.2
  let b := p.2
  if !ps.1.1.1.1 && !ps.1.1.1.2 then []
  else if ps.1.1.2 then f params ps.1.1.1.1 ps.2 ps.1.2 b
  else if b then []
  else g params ps.1.1.1.1 ps.2 ps.1.2

/-- Parametric streaming pass over a bitstring `x` with fixed Pass-1 parameters. -/
@[expose]
def ovParseRun {β : Type}
    (f : OVParams → Bool → ℕ → ℕ → Bool → List β)
    (g : OVParams → Bool → ℕ → ℕ → List β)
    (params : OVParams) : OV.ParseState → List Bool → List β
  | _, [] => []
  | ps, b :: l =>
      ovParseEmit f g ((params, ps), b) ++ ovParseRun f g params (OV.parseStep (ps, b)) l

@[simp] theorem ovParseRun_nil {β : Type}
    (f : OVParams → Bool → ℕ → ℕ → Bool → List β)
    (g : OVParams → Bool → ℕ → ℕ → List β)
    (params : OVParams) (ps : OV.ParseState) :
    ovParseRun f g params ps [] = [] := rfl

@[simp] theorem ovParseRun_cons {β : Type}
    (f : OVParams → Bool → ℕ → ℕ → Bool → List β)
    (g : OVParams → Bool → ℕ → ℕ → List β)
    (params : OVParams) (ps : OV.ParseState) (b : Bool) (l : List Bool) :
    ovParseRun f g params ps (b :: l) =
      ovParseEmit f g ((params, ps), b) ++ ovParseRun f g params (OV.parseStep (ps, b)) l := rfl

section OVParseStream

variable {β : Type}
variable {f : OVParams → Bool → ℕ → ℕ → Bool → List β}
variable {g : OVParams → Bool → ℕ → ℕ → List β}

private theorem ovParseRun_frame_snd (params : OVParams) (i k : ℕ) (v rest : List Bool) :
    ovParseRun f g params ((((true, false), false), i), k) (frame v ++ rest) =
      OV.bitsOut (f params true k) i v ++ g params true k (i + v.length) ++
        ovParseRun f g params ((((true, false), false), 0), k + 1) rest := by
  induction v generalizing i with
  | nil => simp [frame_nil, ovParseEmit, OV.parseStep, OV.bitsOut]
  | cons b v ih =>
    simp only [frame_cons, List.cons_append, ovParseRun_cons, ovParseEmit, OV.parseStep, OV.bitsOut,
      Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    simp [ih, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 v.length]

private theorem ovParseRun_frames_snd (params : OVParams) (k : ℕ) (vs : List (List Bool))
    (rest : List Bool) :
    ovParseRun f g params ((((true, false), false), 0), k) (vs.flatMap frame ++ rest) =
      ovVecsOut (f params true) (g params true) k vs ++
        ovParseRun f g params ((((true, false), false), 0), k + vs.length) rest := by
  induction vs generalizing k with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons, List.append_assoc, ovParseRun_frame_snd, ih]
    simp [List.append_assoc, Nat.add_assoc, Nat.add_comm 1 vs.length]

private theorem ovParseRun_frame_fst (params : OVParams) (i k : ℕ) (v rest : List Bool) :
    ovParseRun f g params ((((false, false), false), i), k)
        ((frame v).flatMap (fun b => [true, b]) ++ rest) =
      OV.bitsOut (f params false k) i v ++ g params false k (i + v.length) ++
        ovParseRun f g params ((((false, false), false), 0), k + 1) rest := by
  induction v generalizing i with
  | nil => simp [ovParseEmit, OV.parseStep, OV.bitsOut]
  | cons b v ih =>
    simp only [frame_cons, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    cases b <;>
      simp [ovParseEmit, OV.parseStep, OV.bitsOut, ih, List.append_assoc,
        Nat.add_assoc, Nat.add_comm 1 v.length]

private theorem ovParseRun_frames_fst (params : OVParams) (k : ℕ) (vs : List (List Bool))
    (rest : List Bool) :
    ovParseRun f g params ((((false, false), false), 0), k)
        ((vs.flatMap frame).flatMap (fun b => [true, b]) ++ rest) =
      ovVecsOut (f params false) (g params false) k vs ++
        ovParseRun f g params ((((false, false), false), 0), k + vs.length) rest := by
  induction vs generalizing k with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.append_assoc, ovParseRun_frame_fst, ih]
    simp [List.append_assoc, Nat.add_assoc, Nat.add_comm 1 vs.length]

theorem ovParseRun_encOV (params : OVParams) (p : List (List Bool) × List (List Bool)) :
    ovParseRun f g params ((((false, false), false), 0), 0) (encOV p) =
      ovVecsOut (f params false) (g params false) 0 p.1 ++
        ovVecsOut (f params true) (g params true) p.1.length p.2 := by
  have hl (l : List (List Bool)) : encList encBits l = l.flatMap frame := rfl
  have e : encOV p = (p.1.flatMap frame).flatMap (fun b => [true, b]) ++
      (false :: p.2.flatMap frame ++ []) := by
    simp only [encOV, encPair_apply, frame, hl, List.append_nil, List.append_assoc,
      List.singleton_append]
  have h₁ : OV.parseStep (((((false, false), false), 0), 0 + p.1.length), false) =
      ((((true, false), false), 0), p.1.length) := by simp [OV.parseStep]
  have h₂ : ovParseEmit f g ((params, ((((false, false), false), 0), 0 + p.1.length)), false) =
      [] := by simp [ovParseEmit]
  rw [e, ovParseRun_frames_fst, List.cons_append, ovParseRun_cons, h₁, h₂, List.nil_append,
    ovParseRun_frames_snd]
  simp

end OVParseStream

/-! ### State and transition emitters for `ovToEncDFA` -/

/-- Outgoing transitions from one arithmetic-trie node `(len, val)` for `entA`, `fwdA`, `entB`,
or `fwdB`. -/
@[expose]
def ovTrieNodeTrans (isFwd : Bool) (tagInt tagLeaf n d k len val : ℕ) :
    List ((ℕ × OVAlpha) × ℕ) :=
  let src := tagInt + 22 * (val * ovStride d k + len)
  let mkLeaf (v : ℕ) := if isFwd then tagLeaf + 22 * (v * ovStride d k) else tagLeaf + 22 * v
  let b0 :=
    let v' := 2 * val
    if len + 1 < k then
      if v' * 2 ^ (k - (len + 1)) < n then
        [((src, .zero), tagInt + 22 * (v' * ovStride d k + (len + 1)))]
      else []
    else if v' < n then [((src, .zero), mkLeaf v')] else []
  let b1 :=
    let v' := 2 * val + 1
    if len + 1 < k then
      if v' * 2 ^ (k - (len + 1)) < n then
        [((src, .one), tagInt + 22 * (v' * ovStride d k + (len + 1)))]
      else []
    else if v' < n then [((src, .one), mkLeaf v')] else []
  b0 ++ b1

theorem mem_ovTrieNodeTrans_iff (isFwd : Bool) (tagInt tagLeaf n d k len val : ℕ)
    (q : ℕ) (c : OVAlpha) (q' : ℕ) :
    ((q, c), q') ∈ ovTrieNodeTrans isFwd tagInt tagLeaf n d k len val ↔
      q = tagInt + 22 * (val * ovStride d k + len) ∧
        ((c = .zero ∧
            ((len + 1 < k ∧ (2 * val) * 2 ^ (k - (len + 1)) < n ∧
                q' = tagInt + 22 * ((2 * val) * ovStride d k + (len + 1))) ∨
             (¬ len + 1 < k ∧ 2 * val < n ∧
                q' = if isFwd then tagLeaf + 22 * ((2 * val) * ovStride d k)
                     else tagLeaf + 22 * (2 * val)))) ∨
         (c = .one ∧
            ((len + 1 < k ∧ (2 * val + 1) * 2 ^ (k - (len + 1)) < n ∧
                q' = tagInt + 22 * ((2 * val + 1) * ovStride d k + (len + 1))) ∨
             (¬ len + 1 < k ∧ 2 * val + 1 < n ∧
                q' = if isFwd then tagLeaf + 22 * ((2 * val + 1) * ovStride d k)
                     else tagLeaf + 22 * (2 * val + 1))))) := by
  unfold ovTrieNodeTrans
  simp only [List.mem_append]
  constructor
  · rintro (h | h)
    · by_cases h1 : len + 1 < k
      · by_cases h2 : (2 * val) * 2 ^ (k - (len + 1)) < n
        · simp only [h1, h2, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨h1, h2, rfl⟩⟩⟩
        · simp only [h1, h2, ↓reduceIte, List.not_mem_nil] at h
      · by_cases h3 : 2 * val < n
        · simp only [h1, h3, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨h1, h3, rfl⟩⟩⟩
        · simp only [h1, h3, ↓reduceIte, List.not_mem_nil] at h
    · by_cases h1 : len + 1 < k
      · by_cases h2 : (2 * val + 1) * 2 ^ (k - (len + 1)) < n
        · simp only [h1, h2, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨h1, h2, rfl⟩⟩⟩
        · simp only [h1, h2, ↓reduceIte, List.not_mem_nil] at h
      · by_cases h3 : 2 * val + 1 < n
        · simp only [h1, h3, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨h1, h3, rfl⟩⟩⟩
        · simp only [h1, h3, ↓reduceIte, List.not_mem_nil] at h
  · rintro ⟨rfl, (⟨rfl, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ | ⟨rfl, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩)⟩
    · left; simp [h1, h2]
    · left; simp [h1, h2]
    · right; simp [h1, h2]
    · right; simp [h1, h2]

/-- Outgoing transition from a reversed-trie node `(h, idx)` for `revA` or `revB`. -/
@[expose]
def ovRevNodeTrans (tag zeroDst d k h idx : ℕ) : List ((ℕ × OVAlpha) × ℕ) :=
  let src := tag + 22 * (idx * ovStride d k + h)
  if h == 0 then
    [((src, .hash), zeroDst)]
  else
    let h' := h - 1
    let dst := tag + 22 * ((idx % 2 ^ h') * ovStride d k + h')
    [((src, ovBit (idx.testBit h')), dst)]

@[simp] theorem ovRevNodeTrans_zero (tag zeroDst d k idx : ℕ) :
    ovRevNodeTrans tag zeroDst d k 0 idx =
      [((tag + 22 * (idx * ovStride d k + 0), .hash), zeroDst)] := rfl

@[simp] theorem ovRevNodeTrans_succ (tag zeroDst d k h' idx : ℕ) :
    ovRevNodeTrans tag zeroDst d k (h' + 1) idx =
      [((tag + 22 * (idx * ovStride d k + (h' + 1)), ovBit (idx.testBit h')),
        tag + 22 * ((idx % 2 ^ h') * ovStride d k + h'))] := rfl

/-- States emitted for bit `(idx, r, b)` of a vector in Pass 2. -/
@[expose]
def ovStateBit (params : OVParams) (side : Bool) (idx r : ℕ) (_b : Bool) : List ℕ :=
  let n₁ := params.1.1.1
  let n₂ := params.1.1.2
  let d := params.1.2
  let k := params.2
  if decide (0 < n₁) && decide (0 < n₂) then
    if !side then [ovCodeVecA d k idx r] else [ovCodeVecB d k (idx - n₁) r]
  else []

/-- States emitted at the end of vector `idx` (having bit length `r`) in Pass 2. -/
@[expose]
def ovStateEnd (params : OVParams) (side : Bool) (idx r : ℕ) : List ℕ :=
  let n₁ := params.1.1.1
  let n₂ := params.1.1.2
  let d := params.1.2
  let k := params.2
  if decide (0 < n₁) && decide (0 < n₂) then
    if !side then
      let pad := ((List.range d).filter (fun r' => decide (r ≤ r'))).map
        (fun r' => ovCodeVecA d k idx r')
      let fixed := [ovCodeVecA d k idx d, ovCodeEntALeaf idx, ovCodeEntAP idx,
        ovCodeEntAQ idx, ovCodeEntAZ idx]
      let tail := (List.range (2 * k + 12)).map (fun t => ovCodeTailA d k idx t)
      let tries := ((List.range k).filter (fun len => idx % 2 ^ (k - len) == 0)).flatMap
        (fun len => [ovCodeEntA d k len (idx / 2 ^ (k - len)),
                     ovCodeFwdA d k len (idx / 2 ^ (k - len))])
      let revs := ((List.range (k + 1)).filter (fun h => decide (idx < 2 ^ h))).map
        (fun h => ovCodeRevA d k h idx)
      pad ++ fixed ++ tail ++ tries ++ revs
    else
      let j := idx - n₁
      let pad := ((List.range d).filter (fun r' => decide (r ≤ r'))).map
        (fun r' => ovCodeVecB d k j r')
      let fixed := [ovCodeVecB d k j d, ovCodeEntBLeaf j, ovCodeEntBP j, ovCodeEntBZ j]
      let mid := (List.range (2 * k + 5)).map (fun t => ovCodeMidB d k j t)
      let sep := (List.range 5).map (fun t => ovCodeSepB5 d k j t)
      let tries := ((List.range k).filter (fun len => j % 2 ^ (k - len) == 0)).flatMap
        (fun len => [ovCodeEntB d k len (j / 2 ^ (k - len)),
                     ovCodeFwdB d k len (j / 2 ^ (k - len))])
      let revs := ((List.range (k + 1)).filter (fun h => decide (j < 2 ^ h))).map
        (fun h => ovCodeRevB d k h j)
      pad ++ fixed ++ mid ++ sep ++ tries ++ revs
  else []

/-- Constant states appended at the end of Pass 2. -/
@[expose]
def ovStateFin (params : OVParams) : List ℕ :=
  if decide (0 < params.1.1.1) && decide (0 < params.1.1.2) then
    [ovCodeStart, ovCodeSepA2, ovCodeSepB4 0, ovCodeSepB4 1, ovCodeSepB4 2]
  else [0]

/-- Transitions emitted for bit `(idx, r, b)` of a vector in Pass 2. -/
@[expose]
def ovTransBit (params : OVParams) (side : Bool) (idx r : ℕ) (b : Bool) :
    List ((ℕ × OVAlpha) × ℕ) :=
  let n₁ := params.1.1.1
  let n₂ := params.1.1.2
  let d := params.1.2
  let k := params.2
  if decide (0 < n₁) && decide (0 < n₂) then
    if !side then
      let src := ovCodeVecA d k idx r
      let dst := ovCodeVecA d k idx (r + 1)
      ((src, .zero), dst) :: if !b then [((src, .one), dst)] else []
    else
      let j := idx - n₁
      let src := ovCodeVecB d k j r
      let dst := ovCodeVecB d k j (r + 1)
      ((src, .one), dst) :: if !b then [((src, .zero), dst)] else []
  else []

/-- Transitions emitted at the end of vector `idx` (having bit length `r`) in Pass 2. -/
@[expose]
def ovTransEnd (params : OVParams) (side : Bool) (idx r : ℕ) : List ((ℕ × OVAlpha) × ℕ) :=
  let n₁ := params.1.1.1
  let n₂ := params.1.1.2
  let d := params.1.2
  let k := params.2
  if decide (0 < n₁) && decide (0 < n₂) then
    if !side then
      let pad := ((List.range d).filter (fun r' => decide (r ≤ r'))).flatMap (fun r' =>
        let src := ovCodeVecA d k idx r'
        let dst := ovCodeVecA d k idx (r' + 1)
        [((src, .zero), dst), ((src, .one), dst)])
      let fixed :=
        [((ovCodeVecA d k idx d, .hash), ovCodeRevA d k k idx),
         ((ovCodeEntALeaf idx, .zero), ovCodeEntAP idx),
         ((ovCodeEntALeaf idx, .one), ovCodeEntAQ idx),
         ((ovCodeEntAP idx, .zero), ovCodeEntAZ idx),
         ((ovCodeEntAQ idx, .one), ovCodeEntAZ idx),
         ((ovCodeEntAZ idx, .zero), ovCodeVecA d k idx 0)]
      let tail := (List.range (2 * k + 12)).flatMap (fun t =>
        let src := ovCodeTailA d k idx t
        let dst := if t + 1 < 2 * k + 12 then ovCodeTailA d k idx (t + 1)
                   else ovCodeVecA d k idx 0
        if tailAIsHash k t then [((src, .hash), dst)]
        else [((src, .zero), dst), ((src, .one), dst)])
      let tries := ((List.range k).filter (fun len => idx % 2 ^ (k - len) == 0)).flatMap
        (fun len =>
          let val := idx / 2 ^ (k - len)
          ovTrieNodeTrans false 1 2 n₁ d k len val ++ ovTrieNodeTrans true 13 14 n₁ d k len val)
      let revs := ((List.range (k + 1)).filter (fun h => decide (idx < 2 ^ h))).flatMap
        (fun h => ovRevNodeTrans 11 ovCodeSepA2 d k h idx)
      pad ++ fixed ++ tail ++ tries ++ revs
    else
      let j := idx - n₁
      let pad := ((List.range d).filter (fun r' => decide (r ≤ r'))).flatMap (fun r' =>
        let src := ovCodeVecB d k j r'
        let dst := ovCodeVecB d k j (r' + 1)
        [((src, .one), dst), ((src, .zero), dst)])
      let fixed :=
        [((ovCodeVecB d k j d, .hash), ovCodeMidB d k j 0),
         ((ovCodeEntBLeaf j, .zero), ovCodeEntBP j),
         ((ovCodeEntBP j, .one), ovCodeEntBZ j),
         ((ovCodeEntBZ j, .zero), ovCodeVecB d k j 0)]
      let mid := (List.range (2 * k + 5)).flatMap (fun t =>
        let src := ovCodeMidB d k j t
        let dst := if t + 1 < 2 * k + 5 then ovCodeMidB d k j (t + 1) else ovCodeRevB d k k j
        if midBIsHash k t then [((src, .hash), dst)]
        else [((src, .zero), dst), ((src, .one), dst)])
      let sep := (List.range 5).map (fun t =>
        let src := ovCodeSepB5 d k j t
        let dst := if t + 1 < 5 then ovCodeSepB5 d k j (t + 1) else ovCodeVecB d k j 0
        ((src, .hash), dst))
      let tries := ((List.range k).filter (fun len => j % 2 ^ (k - len) == 0)).flatMap
        (fun len =>
          let val := j / 2 ^ (k - len)
          ovTrieNodeTrans false 6 7 n₂ d k len val ++ ovTrieNodeTrans true 19 20 n₂ d k len val)
      let revs := ((List.range (k + 1)).filter (fun h => decide (j < 2 ^ h))).flatMap
        (fun h => ovRevNodeTrans 17 (ovCodeSepB4 0) d k h j)
      pad ++ fixed ++ mid ++ sep ++ tries ++ revs
  else []

/-- Constant transitions appended at the end of Pass 2. -/
@[expose]
def ovTransFin (params : OVParams) : List ((ℕ × OVAlpha) × ℕ) :=
  let d := params.1.2
  let k := params.2
  if decide (0 < params.1.1.1) && decide (0 < params.1.1.2) then
    [((ovCodeStart, .zero), ovCodeEntA d k 0 0),
     ((ovCodeStart, .one), ovCodeEntB d k 0 0),
     ((ovCodeSepA2, .hash), ovCodeFwdA d k 0 0),
     ((ovCodeSepB4 0, .hash), ovCodeSepB4 1),
     ((ovCodeSepB4 1, .hash), ovCodeSepB4 2),
     ((ovCodeSepB4 2, .hash), ovCodeFwdB d k 0 0)]
  else []

/-- Accepting states emitted as a function of Pass-1 parameters. -/
@[expose]
def ovAcceptsOfParams (params : OVParams) : List ℕ :=
  if decide (0 < params.1.1.1) && decide (0 < params.1.1.2) then [11, 17] else [0]

/-- Two-pass streaming bitstring-to-`EncDFA` reduction. -/
@[expose, simps]
def ovToEncDFABits (x : List Bool) : EncDFA :=
  let params := ovScanParams x
  let states := ovParseRun ovStateBit ovStateEnd params
    ((((false, false), false), 0), 0) x ++ ovStateFin params
  let transitions := ovParseRun ovTransBit ovTransEnd params
    ((((false, false), false), 0), 0) x ++ ovTransFin params
  ⟨states, some 0, transitions, ovAcceptsOfParams params⟩

/-- Two-pass streaming reduction from an OV instance `p` to a binary-encoded partial DFA. -/
@[expose]
def ovToEncDFA (p : List (List Bool) × List (List Bool)) : EncDFA :=
  ovToEncDFABits (encOV p)

theorem ovToEncDFA_eq_bits (p : List (List Bool) × List (List Bool)) :
    ovToEncDFA p = ovToEncDFABits (encOV p) := rfl

theorem ovToEncDFA_states (p : List (List Bool) × List (List Bool)) :
    (ovToEncDFA p).states =
      ovVecsOut (ovStateBit (ovScanParams (encOV p)) false)
          (ovStateEnd (ovScanParams (encOV p)) false) 0 p.1 ++
        ovVecsOut (ovStateBit (ovScanParams (encOV p)) true)
          (ovStateEnd (ovScanParams (encOV p)) true) p.1.length p.2 ++
        ovStateFin (ovScanParams (encOV p)) := by
  rw [ovToEncDFA_eq_bits, ovToEncDFABits_states, ovParseRun_encOV]

@[simp] theorem ovToEncDFA_start (p : List (List Bool) × List (List Bool)) :
    (ovToEncDFA p).start = some 0 := rfl

theorem ovToEncDFA_transitions (p : List (List Bool) × List (List Bool)) :
    (ovToEncDFA p).transitions =
      ovVecsOut (ovTransBit (ovScanParams (encOV p)) false)
          (ovTransEnd (ovScanParams (encOV p)) false) 0 p.1 ++
        ovVecsOut (ovTransBit (ovScanParams (encOV p)) true)
          (ovTransEnd (ovScanParams (encOV p)) true) p.1.length p.2 ++
        ovTransFin (ovScanParams (encOV p)) := by
  rw [ovToEncDFA_eq_bits, ovToEncDFABits_transitions, ovParseRun_encOV]

theorem ovToEncDFA_accepts (p : List (List Bool) × List (List Bool)) :
    (ovToEncDFA p).accepts = ovAcceptsOfParams (ovScanParams (encOV p)) := rfl

section EmitterCases

theorem ovStateBit_of_not_pos {params : OVParams}
    (h : ¬ (0 < params.1.1.1 ∧ 0 < params.1.1.2)) (side : Bool) (idx r : ℕ) (b : Bool) :
    ovStateBit params side idx r b = [] := by
  have hg : (decide (0 < params.1.1.1) && decide (0 < params.1.1.2)) = false := by
    cases h1 : decide (0 < params.1.1.1) <;> cases h2 : decide (0 < params.1.1.2) <;> simp_all
  simp [ovStateBit, hg]

theorem ovStateEnd_of_not_pos {params : OVParams}
    (h : ¬ (0 < params.1.1.1 ∧ 0 < params.1.1.2)) (side : Bool) (idx r : ℕ) :
    ovStateEnd params side idx r = [] := by
  have hg : (decide (0 < params.1.1.1) && decide (0 < params.1.1.2)) = false := by
    cases h1 : decide (0 < params.1.1.1) <;> cases h2 : decide (0 < params.1.1.2) <;> simp_all
  simp [ovStateEnd, hg]

theorem ovStateFin_of_not_pos {params : OVParams}
    (h : ¬ (0 < params.1.1.1 ∧ 0 < params.1.1.2)) :
    ovStateFin params = [0] := by
  have hg : (decide (0 < params.1.1.1) && decide (0 < params.1.1.2)) = false := by
    cases h1 : decide (0 < params.1.1.1) <;> cases h2 : decide (0 < params.1.1.2) <;> simp_all
  simp [ovStateFin, hg]

theorem ovTransBit_of_not_pos {params : OVParams}
    (h : ¬ (0 < params.1.1.1 ∧ 0 < params.1.1.2)) (side : Bool) (idx r : ℕ) (b : Bool) :
    ovTransBit params side idx r b = [] := by
  have hg : (decide (0 < params.1.1.1) && decide (0 < params.1.1.2)) = false := by
    cases h1 : decide (0 < params.1.1.1) <;> cases h2 : decide (0 < params.1.1.2) <;> simp_all
  simp [ovTransBit, hg]

theorem ovTransEnd_of_not_pos {params : OVParams}
    (h : ¬ (0 < params.1.1.1 ∧ 0 < params.1.1.2)) (side : Bool) (idx r : ℕ) :
    ovTransEnd params side idx r = [] := by
  have hg : (decide (0 < params.1.1.1) && decide (0 < params.1.1.2)) = false := by
    cases h1 : decide (0 < params.1.1.1) <;> cases h2 : decide (0 < params.1.1.2) <;> simp_all
  simp [ovTransEnd, hg]

theorem ovTransFin_of_not_pos {params : OVParams}
    (h : ¬ (0 < params.1.1.1 ∧ 0 < params.1.1.2)) :
    ovTransFin params = [] := by
  have hg : (decide (0 < params.1.1.1) && decide (0 < params.1.1.2)) = false := by
    cases h1 : decide (0 < params.1.1.1) <;> cases h2 : decide (0 < params.1.1.2) <;> simp_all
  simp [ovTransFin, hg]

theorem ovAcceptsOfParams_of_not_pos {params : OVParams}
    (h : ¬ (0 < params.1.1.1 ∧ 0 < params.1.1.2)) :
    ovAcceptsOfParams params = [0] := by
  have hg : (decide (0 < params.1.1.1) && decide (0 < params.1.1.2)) = false := by
    cases h1 : decide (0 < params.1.1.1) <;> cases h2 : decide (0 < params.1.1.2) <;> simp_all
  simp [ovAcceptsOfParams, hg]

theorem ovStateBit_of_pos_false {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (idx r : ℕ)
    (b : Bool) :
    ovStateBit (((n₁, n₂), d), k) false idx r b = [ovCodeVecA d k idx r] := by
  simp [ovStateBit, h1, h2]

theorem ovStateBit_of_pos_true {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (idx r : ℕ)
    (b : Bool) :
    ovStateBit (((n₁, n₂), d), k) true idx r b = [ovCodeVecB d k (idx - n₁) r] := by
  simp [ovStateBit, h1, h2]

theorem ovStateEnd_of_pos_false {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (idx r : ℕ) :
    ovStateEnd (((n₁, n₂), d), k) false idx r =
      ((List.range d).filter (fun r' => decide (r ≤ r'))).map (fun r' => ovCodeVecA d k idx r') ++
      [ovCodeVecA d k idx d, ovCodeEntALeaf idx, ovCodeEntAP idx, ovCodeEntAQ idx,
        ovCodeEntAZ idx] ++
      (List.range (2 * k + 12)).map (fun t => ovCodeTailA d k idx t) ++
      ((List.range k).filter (fun len => idx % 2 ^ (k - len) == 0)).flatMap
        (fun len => [ovCodeEntA d k len (idx / 2 ^ (k - len)),
                     ovCodeFwdA d k len (idx / 2 ^ (k - len))]) ++
      ((List.range (k + 1)).filter (fun h => decide (idx < 2 ^ h))).map
        (fun h => ovCodeRevA d k h idx) := by
  simp [ovStateEnd, h1, h2]

theorem ovStateEnd_of_pos_true {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (idx r : ℕ) :
    let j := idx - n₁
    ovStateEnd (((n₁, n₂), d), k) true idx r =
      ((List.range d).filter (fun r' => decide (r ≤ r'))).map (fun r' => ovCodeVecB d k j r') ++
      [ovCodeVecB d k j d, ovCodeEntBLeaf j, ovCodeEntBP j, ovCodeEntBZ j] ++
      (List.range (2 * k + 5)).map (fun t => ovCodeMidB d k j t) ++
      (List.range 5).map (fun t => ovCodeSepB5 d k j t) ++
      ((List.range k).filter (fun len => j % 2 ^ (k - len) == 0)).flatMap
        (fun len => [ovCodeEntB d k len (j / 2 ^ (k - len)),
                     ovCodeFwdB d k len (j / 2 ^ (k - len))]) ++
      ((List.range (k + 1)).filter (fun h => decide (j < 2 ^ h))).map
        (fun h => ovCodeRevB d k h j) := by
  simp [ovStateEnd, h1, h2]

theorem ovStateFin_of_pos {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) :
    ovStateFin (((n₁, n₂), d), k) =
      [ovCodeStart, ovCodeSepA2, ovCodeSepB4 0, ovCodeSepB4 1, ovCodeSepB4 2] := by
  simp [ovStateFin, h1, h2]

theorem ovTransBit_of_pos_false {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (idx r : ℕ)
    (b : Bool) :
    ovTransBit (((n₁, n₂), d), k) false idx r b =
      ((ovCodeVecA d k idx r, .zero), ovCodeVecA d k idx (r + 1)) ::
        if !b then [((ovCodeVecA d k idx r, .one), ovCodeVecA d k idx (r + 1))] else [] := by
  simp [ovTransBit, h1, h2]

theorem ovTransBit_of_pos_true {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (idx r : ℕ)
    (b : Bool) :
    let j := idx - n₁
    ovTransBit (((n₁, n₂), d), k) true idx r b =
      ((ovCodeVecB d k j r, .one), ovCodeVecB d k j (r + 1)) ::
        if !b then [((ovCodeVecB d k j r, .zero), ovCodeVecB d k j (r + 1))] else [] := by
  simp [ovTransBit, h1, h2]

theorem ovTransEnd_of_pos_false {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (idx r : ℕ) :
    ovTransEnd (((n₁, n₂), d), k) false idx r =
      ((List.range d).filter (fun r' => decide (r ≤ r'))).flatMap (fun r' =>
        [((ovCodeVecA d k idx r', .zero), ovCodeVecA d k idx (r' + 1)),
         ((ovCodeVecA d k idx r', .one), ovCodeVecA d k idx (r' + 1))]) ++
      [((ovCodeVecA d k idx d, .hash), ovCodeRevA d k k idx),
       ((ovCodeEntALeaf idx, .zero), ovCodeEntAP idx),
       ((ovCodeEntALeaf idx, .one), ovCodeEntAQ idx),
       ((ovCodeEntAP idx, .zero), ovCodeEntAZ idx),
       ((ovCodeEntAQ idx, .one), ovCodeEntAZ idx),
       ((ovCodeEntAZ idx, .zero), ovCodeVecA d k idx 0)] ++
      (List.range (2 * k + 12)).flatMap (fun t =>
        let dst := if t + 1 < 2 * k + 12 then ovCodeTailA d k idx (t + 1)
                   else ovCodeVecA d k idx 0
        if tailAIsHash k t then [((ovCodeTailA d k idx t, .hash), dst)]
        else [((ovCodeTailA d k idx t, .zero), dst), ((ovCodeTailA d k idx t, .one), dst)]) ++
      ((List.range k).filter (fun len => idx % 2 ^ (k - len) == 0)).flatMap
        (fun len =>
          let val := idx / 2 ^ (k - len)
          ovTrieNodeTrans false 1 2 n₁ d k len val ++
            ovTrieNodeTrans true 13 14 n₁ d k len val) ++
      ((List.range (k + 1)).filter (fun h => decide (idx < 2 ^ h))).flatMap
        (fun h => ovRevNodeTrans 11 ovCodeSepA2 d k h idx) := by
  simp [ovTransEnd, h1, h2]

theorem ovTransEnd_of_pos_true {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (idx r : ℕ) :
    let j := idx - n₁
    ovTransEnd (((n₁, n₂), d), k) true idx r =
      ((List.range d).filter (fun r' => decide (r ≤ r'))).flatMap (fun r' =>
        [((ovCodeVecB d k j r', .one), ovCodeVecB d k j (r' + 1)),
         ((ovCodeVecB d k j r', .zero), ovCodeVecB d k j (r' + 1))]) ++
      [((ovCodeVecB d k j d, .hash), ovCodeMidB d k j 0),
       ((ovCodeEntBLeaf j, .zero), ovCodeEntBP j),
       ((ovCodeEntBP j, .one), ovCodeEntBZ j),
       ((ovCodeEntBZ j, .zero), ovCodeVecB d k j 0)] ++
      (List.range (2 * k + 5)).flatMap (fun t =>
        let dst := if t + 1 < 2 * k + 5 then ovCodeMidB d k j (t + 1) else ovCodeRevB d k k j
        if midBIsHash k t then [((ovCodeMidB d k j t, .hash), dst)]
        else [((ovCodeMidB d k j t, .zero), dst), ((ovCodeMidB d k j t, .one), dst)]) ++
      (List.range 5).map (fun t =>
        let dst := if t + 1 < 5 then ovCodeSepB5 d k j (t + 1) else ovCodeVecB d k j 0
        ((ovCodeSepB5 d k j t, .hash), dst)) ++
      ((List.range k).filter (fun len => j % 2 ^ (k - len) == 0)).flatMap
        (fun len =>
          let val := j / 2 ^ (k - len)
          ovTrieNodeTrans false 6 7 n₂ d k len val ++
            ovTrieNodeTrans true 19 20 n₂ d k len val) ++
      ((List.range (k + 1)).filter (fun h => decide (j < 2 ^ h))).flatMap
        (fun h => ovRevNodeTrans 17 (ovCodeSepB4 0) d k h j) := by
  simp [ovTransEnd, h1, h2]

theorem ovTransFin_of_pos {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) :
    ovTransFin (((n₁, n₂), d), k) =
      [((ovCodeStart, .zero), ovCodeEntA d k 0 0),
       ((ovCodeStart, .one), ovCodeEntB d k 0 0),
       ((ovCodeSepA2, .hash), ovCodeFwdA d k 0 0),
       ((ovCodeSepB4 0, .hash), ovCodeSepB4 1),
       ((ovCodeSepB4 1, .hash), ovCodeSepB4 2),
       ((ovCodeSepB4 2, .hash), ovCodeFwdB d k 0 0)] := by
  simp [ovTransFin, h1, h2]

theorem ovAcceptsOfParams_of_pos {n₁ n₂ d k : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) :
    ovAcceptsOfParams (((n₁, n₂), d), k) = [11, 17] := by
  simp [ovAcceptsOfParams, h1, h2]

end EmitterCases

end Papers.arxiv_2504_19537
