module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "On
   Repetitive Finite Automata with Translucent Words", arXiv:2507.15315,
   https://arxiv.org/abs/2507.15315, DOI: https://doi.org/10.4204/EPTCS.422.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15315.Defs
public import Mathlib.Computability.Primrec.List

import Mathlib.Tactic.Linarith

/-!
# Effective Encoding of Finite `RDFAwtw`s

Provides a `Primcodable` representation of finite repetitive deterministic finite automata with
translucent words (`FinRDFAwtw`) and pairs over a common alphabet (`FinRDFAwtwPair`) used in
Section 4 of František Mráz and Friedrich Otto,
*On Repetitive Finite Automata with Translucent Words* (`arXiv:2507.15315`):

* `Papers.arxiv_2507_15315.FinRDFAwtw`: valid finite `RDFAwtw` descriptions with a canonical
  realization `FinRDFAwtw.toRNFAwtw` (proved deterministic).
* `Papers.arxiv_2507_15315.FinRDFAwtwPair`: pairs of `FinRDFAwtw`s over the same alphabet.
* `Papers.arxiv_2507_15315.FinRDFAwtw.empty`: primitive recursive empty-language `RDFAwtw`.
-/

public section

namespace Papers.arxiv_2507_15315

open scoped Computability

/-! ### Deterministic sentinel actions and raw finite `RDFAwtw` encodings -/

/-- Deterministic end-of-tape sentinel action for finite `RDFAwtw` encodings. -/
inductive DetSentinel (Q : Type*) where
  /-- Accept on `◁`. -/
  | accept : DetSentinel Q
  /-- Reject on `◁`. -/
  | reject : DetSentinel Q
  /-- Jump to state `q` on `◁`. -/
  | goto (q : Q) : DetSentinel Q
deriving DecidableEq

/-- Equivalence `DetSentinel Q ≃ Option (Option Q)` for `Primcodable`. -/
def DetSentinel.equivOption {Q : Type*} : DetSentinel Q ≃ Option (Option Q) where
  toFun
    | .accept => none
    | .reject => some none
    | .goto q => some (some q)
  invFun
    | none => .accept
    | some none => .reject
    | some (some q) => .goto q
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

/-- `Primcodable` instance for `DetSentinel Q`. -/
instance instPrimcodableDetSentinel {Q : Type*} [Primcodable Q] :
    Primcodable (DetSentinel Q) :=
  Primcodable.ofEquiv _ DetSentinel.equivOption

theorem primrec_detSentinel_goto {Q : Type*} [Primcodable Q] :
    Primrec (DetSentinel.goto : Q → DetSentinel Q) :=
  Primrec.of_equiv_symm.comp (Primrec.option_some.comp Primrec.option_some)

/-- Raw table representation of a finite `RDFAwtw` with state set `Fin numStates` (initial state
`0`) and alphabet `Fin numLetters`. -/
@[ext]
structure RawRDFAwtw : Type where
  /-- Number of states `|Q|` (initial state is `0`). -/
  numStates : ℕ
  /-- Number of input letters `|Σ|`. -/
  numLetters : ℕ
  /-- For each state `q`, the finite list of translucent words `τ(q) ⊆ Σ*`. -/
  tau : List (List (List ℕ))
  /-- Transition table `δ(q, a) ∈ Option Q` indexed by `q < numStates` and `a < numLetters`. -/
  delta : List (List (Option ℕ))
  /-- Sentinel table `δ(q, ◁)` indexed by `q < numStates`. -/
  sentinel : List (DetSentinel ℕ)
deriving DecidableEq

/-- Equivalence between `RawRDFAwtw` and a nested product for `Primcodable`. -/
def RawRDFAwtw.equivTuple :
    RawRDFAwtw ≃
      (ℕ × ℕ) × (List (List (List ℕ)) × List (List (Option ℕ)) × List (DetSentinel ℕ)) where
  toFun M := ((M.numStates, M.numLetters), (M.tau, M.delta, M.sentinel))
  invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `RawRDFAwtw`. -/
instance instPrimcodableRawRDFAwtw : Primcodable RawRDFAwtw :=
  Primcodable.ofEquiv _ RawRDFAwtw.equivTuple

private theorem primrec_raw_numStates : Primrec RawRDFAwtw.numStates :=
  (Primrec.fst.comp Primrec.fst).comp Primrec.of_equiv

theorem primrec_raw_numLetters : Primrec RawRDFAwtw.numLetters :=
  (Primrec.snd.comp Primrec.fst).comp Primrec.of_equiv

private theorem primrec_raw_tau : Primrec RawRDFAwtw.tau :=
  (Primrec.fst.comp Primrec.snd).comp Primrec.of_equiv

private theorem primrec_raw_delta : Primrec RawRDFAwtw.delta :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.of_equiv

private theorem primrec_raw_sentinel : Primrec RawRDFAwtw.sentinel :=
  (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.of_equiv

theorem primrec_raw_mk {α : Type*} [Primcodable α]
    {fQ fA : α → ℕ} {fT : α → List (List (List ℕ))}
    {fD : α → List (List (Option ℕ))} {fS : α → List (DetSentinel ℕ)}
    (hQ : Primrec fQ) (hA : Primrec fA) (hT : Primrec fT) (hD : Primrec fD) (hS : Primrec fS) :
    Primrec fun a ↦ RawRDFAwtw.mk (fQ a) (fA a) (fT a) (fD a) (fS a) :=
  Primrec.of_equiv_symm.comp
    (Primrec.pair (Primrec.pair hQ hA) (Primrec.pair hT (Primrec.pair hD hS)))

/-- Boolean prefix test on lists of natural numbers. -/
private def isPrefixBool (u v : List ℕ) : Bool :=
  decide (u.length ≤ v.length) && decide (v.take u.length = u)

private theorem isPrefixBool_eq_true_iff (u v : List ℕ) :
    isPrefixBool u v = true ↔ u <+: v := by
  simp only [isPrefixBool, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, htake⟩
    refine ⟨v.drop u.length, ?_⟩
    have h := List.take_append_drop u.length v
    rwa [htake] at h
  · rintro ⟨t, rfl⟩
    exact ⟨by simp, List.take_left⟩

private theorem primrec₂_isPrefixBool : Primrec₂ isPrefixBool :=
  Primrec.and.comp
    (Primrec.nat_le.decide.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd))
    (Primrec.eq.decide.comp
      (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
      Primrec.fst)

private def RawRDFAwtw.isValidHeader (M : RawRDFAwtw) : Bool :=
  decide (0 < M.numStates) &&
  decide (M.tau.length = M.numStates) &&
  decide (M.delta.length = M.numStates) &&
  decide (M.sentinel.length = M.numStates)

private def RawRDFAwtw.isValidTables (M : RawRDFAwtw) : Bool :=
  M.delta.all (fun row ↦
    decide (row.length = M.numLetters) &&
    row.all fun o ↦ match o with | none => true | some q' => decide (q' < M.numStates)) &&
  M.sentinel.all (fun s ↦
    match s with | .accept => true | .reject => true | .goto q' => decide (q' < M.numStates))

private def RawRDFAwtw.isValidTauWord (M : RawRDFAwtw) (q : ℕ) (w : List ℕ) : Bool :=
  decide (0 < w.length) &&
  w.all (fun c ↦ decide (c < M.numLetters)) &&
  (M.tau.getD q []).all (fun w' ↦ !(isPrefixBool w w') || decide (w = w')) &&
  match w.head? with
  | none => false
  | some c => !(((M.delta.getD q []).getD c none).isSome)

private def RawRDFAwtw.isValidTau (M : RawRDFAwtw) : Bool :=
  (List.range M.numStates).all fun q ↦
    (M.tau.getD q []).all fun w ↦ M.isValidTauWord q w

/-- Executable validity checker for `RawRDFAwtw`. -/
def RawRDFAwtw.isValid (M : RawRDFAwtw) : Bool :=
  M.isValidHeader && M.isValidTables && M.isValidTau

/-- Mathematical validity predicate for a raw `RDFAwtw` description. -/
@[expose] def RawRDFAwtw.Valid (M : RawRDFAwtw) : Prop :=
  0 < M.numStates ∧
  M.tau.length = M.numStates ∧
  M.delta.length = M.numStates ∧
  M.sentinel.length = M.numStates ∧
  (∀ row ∈ M.delta, row.length = M.numLetters ∧
    ∀ o ∈ row, ∀ q', o = some q' → q' < M.numStates) ∧
  (∀ s ∈ M.sentinel, ∀ q', s = .goto q' → q' < M.numStates) ∧
  (∀ q < M.numStates, ∀ w ∈ M.tau.getD q [],
    w ≠ [] ∧
    (∀ c ∈ w, c < M.numLetters) ∧
    (∀ w' ∈ M.tau.getD q [], w <+: w' → w = w') ∧
    (∀ c r, w = c :: r → (M.delta.getD q []).getD c none = none))

theorem RawRDFAwtw.valid_iff_isValid (M : RawRDFAwtw) : M.Valid ↔ M.isValid = true := by
  simp only [Valid, isValid, isValidHeader, isValidTables, isValidTau, isValidTauWord,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨hpos, htl, hdl, hsl, hdelta, hsent, htau⟩
    refine ⟨⟨⟨⟨⟨hpos, htl⟩, hdl⟩, hsl⟩, ?_, ?_⟩, ?_⟩
    · intro row hrow
      obtain ⟨hrl, hro⟩ := hdelta row hrow
      refine ⟨hrl, fun o ho ↦ ?_⟩
      cases o with
      | none => rfl
      | some q' => exact decide_eq_true (hro (some q') ho q' rfl)
    · intro s hs
      cases s with
      | accept => rfl
      | reject => rfl
      | goto q' => exact decide_eq_true (hsent (.goto q') hs q' rfl)
    · intro q hq w hw
      obtain ⟨hne, hlt, hpf, hdisj⟩ := htau q hq w hw
      refine ⟨⟨⟨List.length_pos_iff.mpr hne, fun c hc ↦ hlt c hc⟩, ?_⟩, ?_⟩
      · intro w' hw'
        by_cases hp : w <+: w'
        · exact Or.inr (hpf w' hw' hp)
        · left
          cases hb : isPrefixBool w w'
          · rfl
          · exact absurd ((isPrefixBool_eq_true_iff w w').mp hb) hp
      · cases w with
        | nil => exact absurd rfl hne
        | cons c r =>
          simp only [List.head?_cons, hdisj c r rfl, Option.isSome_none, Bool.not_false]
  · rintro ⟨⟨⟨⟨⟨hpos, htl⟩, hdl⟩, hsl⟩, hdelta, hsent⟩, htau⟩
    refine ⟨hpos, htl, hdl, hsl, ?_, ?_, ?_⟩
    · intro row hrow
      obtain ⟨hrl, hro⟩ := hdelta row hrow
      refine ⟨hrl, fun o ho q' hq' ↦ ?_⟩
      subst hq'
      exact of_decide_eq_true (hro (some q') ho)
    · intro s hs q' hq'
      subst hq'
      exact of_decide_eq_true (hsent (.goto q') hs)
    · intro q hq w hw
      obtain ⟨⟨⟨hlen, hlt⟩, hpf⟩, hhead⟩ := htau q hq w hw
      refine ⟨List.length_pos_iff.mp hlen, fun c hc ↦ hlt c hc, ?_, ?_⟩
      · intro w' hw' hp
        rcases hpf w' hw' with hfalse | heq
        · exact absurd ((isPrefixBool_eq_true_iff w w').mpr hp) (by rw [hfalse]; decide)
        · exact heq
      · intro c r hw_eq
        subst hw_eq
        simp only [List.head?_cons, Bool.not_eq_true', Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hhead
        exact hhead

/-- Decidability of `RawRDFAwtw.Valid`. -/
instance instDecidablePredRawValid : DecidablePred RawRDFAwtw.Valid :=
  fun M ↦ decidable_of_iff (M.isValid = true) (RawRDFAwtw.valid_iff_isValid M).symm

private theorem primrec_isValidHeader : Primrec RawRDFAwtw.isValidHeader := by
  unfold RawRDFAwtw.isValidHeader
  have h1 : Primrec fun M : RawRDFAwtw ↦ decide (0 < M.numStates) :=
    Primrec.nat_lt.decide.comp (Primrec.const 0) primrec_raw_numStates
  have h2 : Primrec fun M : RawRDFAwtw ↦ decide (M.tau.length = M.numStates) :=
    Primrec.eq.decide.comp (Primrec.list_length.comp primrec_raw_tau) primrec_raw_numStates
  have h3 : Primrec fun M : RawRDFAwtw ↦ decide (M.delta.length = M.numStates) :=
    Primrec.eq.decide.comp (Primrec.list_length.comp primrec_raw_delta) primrec_raw_numStates
  have h4 : Primrec fun M : RawRDFAwtw ↦ decide (M.sentinel.length = M.numStates) :=
    Primrec.eq.decide.comp (Primrec.list_length.comp primrec_raw_sentinel) primrec_raw_numStates
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4

private theorem primrec_isValidTables : Primrec RawRDFAwtw.isValidTables := by
  unfold RawRDFAwtw.isValidTables
  have h5 : Primrec fun M : RawRDFAwtw ↦ M.delta.all fun row ↦
      decide (row.length = M.numLetters) &&
      row.all fun o ↦ match o with | none => true | some q' => decide (q' < M.numStates) := by
    refine Primrec.list_all primrec_raw_delta ?_
    refine Primrec.and.comp
      (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.snd)
        (primrec_raw_numLetters.comp Primrec.fst)) ?_
    refine Primrec.list_all Primrec.snd ?_
    have hcell : Primrec fun p : (RawRDFAwtw × List (Option ℕ)) × Option ℕ ↦
        match p.2 with | none => true | some q' => decide (q' < p.1.1.numStates) := by
      refine (Primrec.option_casesOn Primrec.snd (Primrec.const true)
        ((Primrec.nat_lt.decide.comp Primrec.snd
          (primrec_raw_numStates.comp
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂)).of_eq fun p ↦ ?_
      cases p.2 <;> rfl
    exact hcell.to₂
  have h6 : Primrec fun M : RawRDFAwtw ↦ M.sentinel.all fun s ↦
      match s with | .accept => true | .reject => true | .goto q' => decide (q' < M.numStates) := by
    refine Primrec.list_all primrec_raw_sentinel ?_
    have hinner : Primrec fun p : (RawRDFAwtw × DetSentinel ℕ) × Option ℕ ↦
        Option.casesOn (motive := fun _ ↦ Bool) p.2 true fun q' ↦ decide (q' < p.1.1.numStates) :=
      Primrec.option_casesOn Primrec.snd (Primrec.const true)
        ((Primrec.nat_lt.decide.comp Primrec.snd
          (primrec_raw_numStates.comp
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂)
    have hopt : Primrec fun p : RawRDFAwtw × DetSentinel ℕ ↦
        Option.casesOn (motive := fun _ ↦ Bool) (DetSentinel.equivOption p.2) true
          (fun o ↦ Option.casesOn (motive := fun _ ↦ Bool) o true fun q' ↦
            decide (q' < p.1.numStates)) :=
      Primrec.option_casesOn (Primrec.of_equiv.comp Primrec.snd) (Primrec.const true) hinner.to₂
    have hsent : Primrec fun p : RawRDFAwtw × DetSentinel ℕ ↦
        match p.2 with
        | .accept => true
        | .reject => true
        | .goto q' => decide (q' < p.1.numStates) :=
      hopt.of_eq fun ⟨M, s⟩ ↦ by cases s <;> rfl
    exact hsent.to₂
  exact Primrec.and.comp h5 h6

private theorem primrec_isValidTauWord :
    Primrec fun p : (RawRDFAwtw × ℕ) × List ℕ ↦ p.1.1.isValidTauWord p.1.2 p.2 := by
  unfold RawRDFAwtw.isValidTauWord
  have hC : Primrec fun p : RawRDFAwtw × ℕ ↦ p.1.tau.getD p.2 [] :=
    (Primrec.list_getD []).comp (primrec_raw_tau.comp Primrec.fst) Primrec.snd
  have hrow : Primrec fun p : RawRDFAwtw × ℕ ↦ p.1.delta.getD p.2 [] :=
    (Primrec.list_getD []).comp (primrec_raw_delta.comp Primrec.fst) Primrec.snd
  have hlen : Primrec fun p : (RawRDFAwtw × ℕ) × List ℕ ↦ decide (0 < p.2.length) :=
    Primrec.nat_lt.decide.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.snd)
  have hchars : Primrec fun p : (RawRDFAwtw × ℕ) × List ℕ ↦
      p.2.all fun c ↦ decide (c < p.1.1.numLetters) :=
    Primrec.list_all Primrec.snd
      ((Primrec.nat_lt.decide.comp Primrec.snd
        (primrec_raw_numLetters.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂)
  have hpf : Primrec fun p : (RawRDFAwtw × ℕ) × List ℕ ↦
      (p.1.1.tau.getD p.1.2 []).all fun w' ↦ !(isPrefixBool p.2 w') || decide (p.2 = w') :=
    Primrec.list_all (hC.comp Primrec.fst)
      ((Primrec.or.comp
        (Primrec.not.comp (primrec₂_isPrefixBool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
        (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)
  have hhead : Primrec fun p : (RawRDFAwtw × ℕ) × List ℕ ↦
      match p.2.head? with
      | none => false
      | some c => !(((p.1.1.delta.getD p.1.2 []).getD c none).isSome) := by
    refine (Primrec.option_casesOn (Primrec.list_head?.comp Primrec.snd) (Primrec.const false)
      ((Primrec.not.comp (Primrec.option_isSome.comp
        ((Primrec.list_getD none).comp (hrow.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd))).to₂)).of_eq fun p ↦ ?_
    cases p.2.head? <;> rfl
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hlen hchars) hpf) hhead

private theorem primrec_isValidTau : Primrec RawRDFAwtw.isValidTau := by
  unfold RawRDFAwtw.isValidTau
  have hC : Primrec fun p : RawRDFAwtw × ℕ ↦ p.1.tau.getD p.2 [] :=
    (Primrec.list_getD []).comp (primrec_raw_tau.comp Primrec.fst) Primrec.snd
  exact Primrec.list_all (Primrec.list_range.comp primrec_raw_numStates)
    (Primrec.list_all hC primrec_isValidTauWord.to₂).to₂

private theorem primrec_isValid : Primrec RawRDFAwtw.isValid :=
  Primrec.and.comp (Primrec.and.comp primrec_isValidHeader primrec_isValidTables) primrec_isValidTau

theorem primrecPred_rawValid : PrimrecPred RawRDFAwtw.Valid :=
  primrec_isValid.primrecPred.of_eq fun M ↦ (RawRDFAwtw.valid_iff_isValid M).symm

/-! ### Valid finite `RDFAwtw`s and pairs over a common alphabet -/

/-- A valid finite `RDFAwtw` description over `Fin raw.numLetters`. -/
@[ext]
structure FinRDFAwtw : Type where
  /-- Underlying raw table description. -/
  raw : RawRDFAwtw
  /-- Validity certificate ensuring well-formed finite `RDFAwtw` semantics. -/
  valid : raw.Valid

/-- Equivalence between `FinRDFAwtw` and `{ M : RawRDFAwtw // M.Valid }`. -/
def FinRDFAwtw.equivSubtype : FinRDFAwtw ≃ { M : RawRDFAwtw // M.Valid } where
  toFun M := ⟨M.raw, M.valid⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `FinRDFAwtw`. -/
instance instPrimcodableFinRDFAwtw : Primcodable FinRDFAwtw :=
  @Primcodable.ofEquiv _ _ (Primcodable.subtype primrecPred_rawValid) FinRDFAwtw.equivSubtype

theorem FinRDFAwtw.primrec_raw : Primrec FinRDFAwtw.raw := by
  let : Primcodable { M : RawRDFAwtw // M.Valid } := Primcodable.subtype primrecPred_rawValid
  exact (Primrec.subtype_val (hp := primrecPred_rawValid)).comp Primrec.of_equiv

theorem FinRDFAwtw.primrec_of_raw {α : Type*} [Primcodable α] {f : α → FinRDFAwtw}
    (hf : Primrec fun a ↦ (f a).raw) : Primrec f := by
  let : Primcodable { M : RawRDFAwtw // M.Valid } := Primcodable.subtype primrecPred_rawValid
  exact (Primrec.of_equiv_iff (e := FinRDFAwtw.equivSubtype)).mp
    ((Primrec.subtype_val_iff (hp := primrecPred_rawValid)).mp hf)

/-- A pair of valid finite `RDFAwtw`s sharing the same alphabet `Fin fst.raw.numLetters`. -/
@[ext]
structure FinRDFAwtwPair : Type where
  /-- First finite `RDFAwtw`. -/
  fst : FinRDFAwtw
  /-- Second finite `RDFAwtw`. -/
  snd : FinRDFAwtw
  /-- Shared alphabet size. -/
  sameAlphabet : fst.raw.numLetters = snd.raw.numLetters

theorem primrecPred_sameAlphabet :
    PrimrecPred fun p : FinRDFAwtw × FinRDFAwtw ↦ p.1.raw.numLetters = p.2.raw.numLetters :=
  Primrec.eq.comp
    (primrec_raw_numLetters.comp (FinRDFAwtw.primrec_raw.comp Primrec.fst))
    (primrec_raw_numLetters.comp (FinRDFAwtw.primrec_raw.comp Primrec.snd))

/-- Equivalence between `FinRDFAwtwPair` and the subtype of same-alphabet pairs. -/
def FinRDFAwtwPair.equivSubtype :
    FinRDFAwtwPair ≃
      { p : FinRDFAwtw × FinRDFAwtw // p.1.raw.numLetters = p.2.raw.numLetters } where
  toFun p := ⟨(p.fst, p.snd), p.sameAlphabet⟩
  invFun s := ⟨s.1.1, s.1.2, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `FinRDFAwtwPair`. -/
instance instPrimcodableFinRDFAwtwPair : Primcodable FinRDFAwtwPair :=
  @Primcodable.ofEquiv _ _ (Primcodable.subtype primrecPred_sameAlphabet)
    FinRDFAwtwPair.equivSubtype

theorem FinRDFAwtwPair.primrec_mk {α : Type*} [Primcodable α] {f g : α → FinRDFAwtw}
    {heq : ∀ a, (f a).raw.numLetters = (g a).raw.numLetters}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ FinRDFAwtwPair.mk (f a) (g a) (heq a) := by
  let : Primcodable { p : FinRDFAwtw × FinRDFAwtw // p.1.raw.numLetters = p.2.raw.numLetters } :=
    Primcodable.subtype primrecPred_sameAlphabet
  exact (Primrec.of_equiv_iff (e := FinRDFAwtwPair.equivSubtype)).mp
    ((Primrec.subtype_val_iff (hp := primrecPred_sameAlphabet)).mp (Primrec.pair hf hg))

/-! ### Canonical `RNFAwtw` semantics of a `FinRDFAwtw` -/

/-- Realize a valid `FinRDFAwtw` as an `RNFAwtw (Fin M.raw.numStates) (Fin M.raw.numLetters)`. -/
@[expose] def FinRDFAwtw.toRNFAwtw (M : FinRDFAwtw) :
    RNFAwtw (Fin M.raw.numStates) (Fin M.raw.numLetters) where
  init := {⟨0, M.valid.1⟩}
  tau q := ({ w | w.map Fin.val ∈ M.raw.tau.getD q.1 [] } : Language (Fin M.raw.numLetters))
  delta q a :=
    match (M.raw.delta.getD q.1 []).getD a.1 none with
    | none => ∅
    | some q' => { q₂ | q₂.1 = q' }
  sentinel q :=
    match M.raw.sentinel.getD q.1 .reject with
    | .accept => .accept
    | .reject => .reject
    | .goto q' => .goto { q₂ | q₂.1 = q' }
  tau_finite q := by
    have hsub : { w : List (Fin M.raw.numLetters) | w.map Fin.val ∈ M.raw.tau.getD q.1 [] } ⊆
        (List.map Fin.val) ⁻¹' ((M.raw.tau.getD q.1 []).toFinset : Set (List ℕ)) := by
      intro w hw; simpa using hw
    refine Set.Finite.subset ?_ hsub
    exact Set.Finite.preimage (fun u _ v _ h ↦ List.map_injective_iff.mpr Fin.val_injective h)
      (List.toFinset _).finite_toSet
  tau_prefixCode q := by
    refine (isPrefixCode_iff (C := ({ w | w.map Fin.val ∈ M.raw.tau.getD q.1 [] } :
      Language (Fin M.raw.numLetters)))).mpr ⟨?_, ?_⟩
    · intro u hu hnil
      have h1 := (M.valid.2.2.2.2.2.2 q.1 q.2 (u.map Fin.val) hu).1
      rw [hnil] at h1; exact h1 rfl
    · intro u hu v hv hp
      have hpf := (M.valid.2.2.2.2.2.2 q.1 q.2 (u.map Fin.val) hu).2.2.1 (v.map Fin.val) hv
        (List.IsPrefix.map Fin.val hp)
      exact List.map_injective_iff.mpr Fin.val_injective hpf
  tau_disjoint_readable q u hu a hne := by
    have hdisj := (M.valid.2.2.2.2.2.2 q.1 q.2 (u.map Fin.val) hu).2.2.2
    cases u with
    | nil => simp
    | cons c r =>
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      intro hca
      subst hca
      have hnone := hdisj c.1 (r.map Fin.val) rfl
      simp only [hnone] at hne
      exact hne.ne_empty rfl

/-- Every `FinRDFAwtw.toRNFAwtw` is deterministic (`RDFAwtw`). -/
theorem FinRDFAwtw.toRNFAwtw_isDeterministic (M : FinRDFAwtw) :
    M.toRNFAwtw.IsDeterministic := by
  rw [RNFAwtw.isDeterministic_iff]
  refine ⟨⟨⟨0, M.valid.1⟩, rfl, fun _ h ↦ h⟩, ?_, ?_⟩
  · intro q a
    simp only [toRNFAwtw]
    cases (M.raw.delta.getD q.1 []).getD a.1 none with
    | none => exact Set.subsingleton_empty
    | some q' =>
      intro x hx y hy
      exact Fin.ext (hx.trans hy.symm)
  · intro q S hS
    simp only [toRNFAwtw] at hS
    cases hs : M.raw.sentinel.getD q.1 .reject with
    | accept => rw [hs] at hS; cases hS
    | reject => rw [hs] at hS; cases hS
    | goto q' =>
      rw [hs] at hS
      cases hS
      intro x hx y hy
      exact Fin.ext (hx.trans hy.symm)

theorem FinRDFAwtw.toRNFAwtw_init (M : FinRDFAwtw) :
    M.toRNFAwtw.init = {⟨0, M.valid.1⟩} := rfl

theorem FinRDFAwtw.toRNFAwtw_tau (M : FinRDFAwtw) (q : Fin M.raw.numStates) :
    M.toRNFAwtw.tau q = { w | w.map Fin.val ∈ M.raw.tau.getD q.1 [] } := rfl

theorem FinRDFAwtw.toRNFAwtw_delta (M : FinRDFAwtw) (q : Fin M.raw.numStates)
    (a : Fin M.raw.numLetters) :
    M.toRNFAwtw.delta q a = match (M.raw.delta.getD q.1 []).getD a.1 none with
      | none => ∅
      | some q' => { q₂ : Fin M.raw.numStates | q₂.1 = q' } := rfl

theorem FinRDFAwtw.toRNFAwtw_sentinel (M : FinRDFAwtw) (q : Fin M.raw.numStates) :
    M.toRNFAwtw.sentinel q = match M.raw.sentinel.getD q.1 .reject with
      | .accept => .accept
      | .reject => .reject
      | .goto q' => .goto { q₂ : Fin M.raw.numStates | q₂.1 = q' } := rfl

/-- The language `L(M) ⊆ (Fin M.raw.numLetters)*` accepted by `M : FinRDFAwtw`. -/
def FinRDFAwtw.language (M : FinRDFAwtw) : Language (Fin M.raw.numLetters) :=
  M.toRNFAwtw.language

/-- The language of `M : FinRDFAwtw` viewed as words over `ℕ` via `Fin.val`. -/
def FinRDFAwtw.langNat (M : FinRDFAwtw) : Language ℕ :=
  { w | ∃ u ∈ M.language, u.map Fin.val = w }

theorem FinRDFAwtw.mem_language_iff (M : FinRDFAwtw) {w : List (Fin M.raw.numLetters)} :
    w ∈ M.language ↔ w ∈ M.toRNFAwtw.language := Iff.rfl

theorem FinRDFAwtw.mem_langNat_iff (M : FinRDFAwtw) {w : List ℕ} :
    w ∈ M.langNat ↔ ∃ u ∈ M.language, u.map Fin.val = w := Iff.rfl

theorem FinRDFAwtw.langNat_eq_zero_iff (M : FinRDFAwtw) :
    M.langNat = 0 ↔ M.language = 0 := by
  constructor
  · intro h
    ext w
    simp only [Language.notMem_zero, iff_false]
    intro hw
    have : w.map Fin.val ∈ M.langNat := (M.mem_langNat_iff).mpr ⟨w, hw, rfl⟩
    rw [h] at this
    exact Language.notMem_zero _ this
  · intro h
    ext w
    simp only [Language.notMem_zero, iff_false]
    intro hw
    rcases (M.mem_langNat_iff).mp hw with ⟨u, hu, _⟩
    rw [h] at hu
    exact Language.notMem_zero _ hu

/-- Canonical 1-state `FinRDFAwtw` accepting the empty language over `Fin numLetters`. -/
@[expose] def FinRDFAwtw.empty (numLetters : ℕ) : FinRDFAwtw where
  raw := ⟨1, numLetters, [[]], [List.replicate numLetters none], [.reject]⟩
  valid := by
    refine ⟨show 0 < 1 by omega, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro row hrow
      have : row = List.replicate numLetters none := List.mem_singleton.mp hrow
      subst this
      refine ⟨List.length_replicate, fun o ho q' hq' ↦ ?_⟩
      have := (List.mem_replicate.mp ho).2
      rw [this] at hq'; cases hq'
    · intro s hs q' hq'
      have : s = .reject := List.mem_singleton.mp hs
      rw [this] at hq'; cases hq'
    · intro q hq w hw
      have hq0 : q = 0 := Nat.lt_one_iff.mp hq
      subst hq0
      cases hw

theorem FinRDFAwtw.empty_language (numLetters : ℕ) :
    (FinRDFAwtw.empty numLetters).language = 0 := by
  ext w
  simp only [Language.notMem_zero, iff_false]
  rw [FinRDFAwtw.mem_language_iff, RNFAwtw.mem_language_iff]
  rintro ⟨q₀, _, hst⟩
  rw [RNFAwtw.steps_iff_exists_stepsN] at hst
  rcases hst with ⟨t, ht⟩
  cases t with
  | zero => rw [RNFAwtw.stepsN_zero_iff] at ht; cases ht
  | succ t' =>
    rw [RNFAwtw.stepsN_succ_iff] at ht
    rcases ht with ⟨cfg, hstep, ht'⟩
    have hq0 : q₀.1 = 0 := by
      have hlt := q₀.2
      simp only [empty] at hlt
      omega
    cases hstep with
    | @read _ _ _ _ _ a _ _ hq' =>
      simp only [toRNFAwtw, empty, hq0, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some, List.getElem?_replicate] at hq'
      split_ifs at hq' <;> exact hq'.elim
    | rejectRead _ _ _ _ =>
      cases ((FinRDFAwtw.empty numLetters).toRNFAwtw.steps_from_reject_iff).mp
        (((FinRDFAwtw.empty numLetters).toRNFAwtw.steps_iff_exists_stepsN).mpr ⟨t', ht'⟩)
    | acceptSentinel _ hacc =>
      simp [toRNFAwtw, empty] at hacc
    | rejectSentinel _ _ =>
      cases ((FinRDFAwtw.empty numLetters).toRNFAwtw.steps_from_reject_iff).mp
        (((FinRDFAwtw.empty numLetters).toRNFAwtw.steps_iff_exists_stepsN).mpr ⟨t', ht'⟩)
    | gotoSentinel _ hgoto _ =>
      simp [toRNFAwtw, empty] at hgoto

theorem primrec_finRDFAwtw_empty : Primrec FinRDFAwtw.empty := by
  apply FinRDFAwtw.primrec_of_raw
  have hrep : Primrec fun n : ℕ ↦ List.replicate n (none : Option ℕ) :=
    (Primrec.list_map Primrec.list_range (Primrec.const none).to₂).of_eq fun n ↦ by
      simp [List.map_const']
  exact primrec_raw_mk (Primrec.const 1) Primrec.id (Primrec.const [[]])
    (Primrec.list_cons.comp hrep (Primrec.const [])) (Primrec.const [DetSentinel.reject])

end Papers.arxiv_2507_15315
