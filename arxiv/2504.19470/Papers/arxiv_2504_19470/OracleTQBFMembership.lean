module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
public import Papers.arxiv_2504_19470.ClassicalPathMachine
public import Papers.arxiv_2504_19470.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Syntax.PrefixParser
import CslibFrontier.Tactic.PolyTime

/-!
# Relativized `TQBF` Encoding and `PSPACE^O` Membership (Lemma 3.1, Part 1)

This module formalizes the prefix-token encoding of `OracleQBF` and the relativized membership
direction of **Lemma 3.1** of Agarwal and Kundu, *Non-Standard Oracles for Bounded-Error Complexity
Classes* (`arXiv:2504.19470`): unrelativized `TQBF` is `PSPACE`-complete, and for every classical
oracle `O`, the encoded language `OracleTQBFBitLang O` belongs to `PSPACEWithOracle O`.

## Main definitions

* `Papers.arxiv_2504_19470.encOracleQBF`: injective prefix-token binary encoding of `OracleQBF`.
* `Papers.arxiv_2504_19470.OracleTQBFBitLang`: encoded bit-language of `OracleTQBF O`.

## Main results

* `Papers.arxiv_2504_19470.tqbf_pspaceComplete`: unrelativized `TQBF` is `PSPACE`-complete.
* `Papers.arxiv_2504_19470.OracleTQBFBitLang_mem_PSPACEWithOracle`: `TQBF^O ∈ PSPACE^O`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Unrelativized Lemma 3.1 -/

/-- **Lemma 3.1 (unrelativized)**: `TQBF` is `PSPACE`-complete. -/
theorem tqbf_pspaceComplete : PSPACEComplete encQBF Cslib.Complexity.TQBF :=
  TQBF_pspaceComplete

/-! ### Prefix-Token Encoding of `OracleQBF` -/

/-- Node kinds for prefix-order tokenization of `OracleQBF`. -/
inductive OracleQBFKind where
  | var
  | top
  | bot
  | not
  | and
  | or
  | ex
  | all
  | oracle
  deriving DecidableEq, Inhabited

/-- Canonical numeric tag (`0..8`) of an `OracleQBFKind`. -/
@[expose] def OracleQBFKind.toNat : OracleQBFKind → ℕ
  | .var => 0
  | .top => 1
  | .bot => 2
  | .not => 3
  | .and => 4
  | .or => 5
  | .ex => 6
  | .all => 7
  | .oracle => 8

theorem OracleQBFKind.toNat_injective : Function.Injective OracleQBFKind.toNat := by
  intro a b h; cases a <;> cases b <;> simp_all [OracleQBFKind.toNat]

/-- Unary encoding of `OracleQBFKind`. -/
@[expose] def encOracleQBFKind : OracleQBFKind ↪ List Bool :=
  ⟨fun k => encUnary k.toNat, encUnary.injective.comp OracleQBFKind.toNat_injective⟩

/-- Prefix-order token of an `OracleQBF`: node kind paired with its variable list payload. -/
abbrev OracleQBFToken := OracleQBFKind × List ℕ

/-- Binary encoding of an `OracleQBFToken`. -/
abbrev encOracleQBFToken : OracleQBFToken ↪ List Bool :=
  encPair encOracleQBFKind (encList encNat)

/-- Prefix-order token stream of an `OracleQBF`. -/
@[expose] def OracleQBF.tokens : OracleQBF → List OracleQBFToken
  | .var v => [(.var, [v])]
  | .top => [(.top, [])]
  | .bot => [(.bot, [])]
  | .not φ => (.not, []) :: φ.tokens
  | .and φ ψ => (.and, []) :: (φ.tokens ++ ψ.tokens)
  | .or φ ψ => (.or, []) :: (φ.tokens ++ ψ.tokens)
  | .ex v φ => (.ex, [v]) :: φ.tokens
  | .all v φ => (.all, [v]) :: φ.tokens
  | .oracle vs => [(.oracle, vs)]

theorem OracleQBF.tokens_var (v : ℕ) : (OracleQBF.var v).tokens = [(.var, [v])] := rfl
theorem OracleQBF.tokens_top : OracleQBF.top.tokens = [(.top, [])] := rfl
theorem OracleQBF.tokens_bot : OracleQBF.bot.tokens = [(.bot, [])] := rfl
theorem OracleQBF.tokens_not (φ : OracleQBF) : (OracleQBF.not φ).tokens = (.not, []) :: φ.tokens :=
  rfl
theorem OracleQBF.tokens_and (φ ψ : OracleQBF) :
    (OracleQBF.and φ ψ).tokens = (.and, []) :: (φ.tokens ++ ψ.tokens) := rfl
theorem OracleQBF.tokens_or (φ ψ : OracleQBF) :
    (OracleQBF.or φ ψ).tokens = (.or, []) :: (φ.tokens ++ ψ.tokens) := rfl
theorem OracleQBF.tokens_ex (v : ℕ) (φ : OracleQBF) :
    (OracleQBF.ex v φ).tokens = (.ex, [v]) :: φ.tokens := rfl
theorem OracleQBF.tokens_all (v : ℕ) (φ : OracleQBF) :
    (OracleQBF.all v φ).tokens = (.all, [v]) :: φ.tokens := rfl
theorem OracleQBF.tokens_oracle (vs : List ℕ) :
    (OracleQBF.oracle vs).tokens = [(.oracle, vs)] := rfl

private def readOracleQBFToken : OracleQBFToken → Option (Cslib.PrefixParser.Step OracleQBF)
  | (.var, [v]) => some (.atom (.var v))
  | (.top, []) => some (.atom .top)
  | (.bot, []) => some (.atom .bot)
  | (.not, []) => some (.unary .not)
  | (.and, []) => some (.binary .and)
  | (.or, []) => some (.binary .or)
  | (.ex, [v]) => some (.unary (.ex v))
  | (.all, [v]) => some (.unary (.all v))
  | (.oracle, vs) => some (.atom (.oracle vs))
  | _ => none

private theorem parseFuel_oracleQBF_tokens (φ : OracleQBF) (rest : List OracleQBFToken)
    (fuel : ℕ) (hf : φ.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readOracleQBFToken fuel (φ.tokens ++ rest) = some (φ, rest) := by
  induction φ generalizing fuel rest with
  | var _ | top | bot | oracle _ =>
    cases fuel <;> simp_all [OracleQBF.tokens, Cslib.PrefixParser.parseFuel, readOracleQBFToken]
  | not φ ih | ex _ φ ih | all _ φ ih =>
    cases fuel with
    | zero => simp [OracleQBF.tokens] at hf
    | succ fuel =>
      simp only [OracleQBF.tokens, List.length_cons] at hf
      simp only [OracleQBF.tokens, List.cons_append, Cslib.PrefixParser.parseFuel,
        readOracleQBFToken]
      rw [ih rest fuel (Nat.le_of_succ_le_succ hf)]
      rfl
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    cases fuel with
    | zero => simp [OracleQBF.tokens] at hf
    | succ fuel =>
      simp only [OracleQBF.tokens, List.length_cons, List.length_append] at hf
      simp only [OracleQBF.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readOracleQBFToken]
      rw [ihφ (ψ.tokens ++ rest) fuel ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ihψ rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]
      rfl

theorem OracleQBF.tokens_append_inj {φ ψ : OracleQBF} {r r' : List OracleQBFToken}
    (h : φ.tokens ++ r = ψ.tokens ++ r') : φ = ψ ∧ r = r' :=
  Cslib.PrefixParser.append_injective parseFuel_oracleQBF_tokens h

theorem OracleQBF.tokens_injective : Function.Injective OracleQBF.tokens := fun _ _ h =>
  (OracleQBF.tokens_append_inj (r := []) (r' := []) (by simpa using h)).1

/-- Binary encoding of `OracleQBF` by prefix-order tokens. -/
@[expose] def encOracleQBF : OracleQBF ↪ List Bool :=
  ⟨fun φ => encList encOracleQBFToken φ.tokens,
    fun _ _ h => OracleQBF.tokens_injective ((encList encOracleQBFToken).injective h)⟩

/-- Bit-string decision language of encoded `OracleTQBF O` formulas. -/
@[expose] def OracleTQBFBitLang (O : ClassicalOracle) : Set (List Bool) :=
  encOracleQBF '' OracleTQBF O

/-! ### Relativized Membership: `OracleTQBF O ∈ PSPACE^O` -/

private abbrev RawTok := ℕ × List ℕ

private abbrev encRawTok : RawTok ↪ List Bool := encPair encUnary (encList encNat)

private def decRawTok : Decoder encRawTok :=
  Decoder.pair Decoder.unary (Decoder.list Decoder.nat)

private def rawTokens (φ : OracleQBF) : List RawTok :=
  φ.tokens.map fun t => (t.1.toNat, t.2)

private theorem rawTokens_var (v : ℕ) : rawTokens (.var v) = [(0, [v])] := rfl
private theorem rawTokens_top : rawTokens .top = [(1, [])] := rfl
private theorem rawTokens_bot : rawTokens .bot = [(2, [])] := rfl
private theorem rawTokens_not (φ : OracleQBF) : rawTokens (.not φ) = (3, []) :: rawTokens φ := rfl
private theorem rawTokens_and (φ ψ : OracleQBF) :
    rawTokens (.and φ ψ) = (4, []) :: (rawTokens φ ++ rawTokens ψ) := by
  simp [rawTokens, OracleQBF.tokens, OracleQBFKind.toNat]
private theorem rawTokens_or (φ ψ : OracleQBF) :
    rawTokens (.or φ ψ) = (5, []) :: (rawTokens φ ++ rawTokens ψ) := by
  simp [rawTokens, OracleQBF.tokens, OracleQBFKind.toNat]
private theorem rawTokens_ex (v : ℕ) (φ : OracleQBF) :
    rawTokens (.ex v φ) = (6, [v]) :: rawTokens φ := rfl
private theorem rawTokens_all (v : ℕ) (φ : OracleQBF) :
    rawTokens (.all v φ) = (7, [v]) :: rawTokens φ := rfl
private theorem rawTokens_oracle (vs : List ℕ) : rawTokens (.oracle vs) = [(8, vs)] := rfl

private theorem encList_rawTokens (φ : OracleQBF) :
    encList encRawTok (rawTokens φ) = encOracleQBF φ := by
  change encList encRawTok (φ.tokens.map fun t => (t.1.toNat, t.2)) =
    encList encOracleQBFToken φ.tokens
  generalize φ.tokens = ts
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [encList_cons, ih, encRawTok, encOracleQBFToken, encOracleQBFKind]

private def validRawTok (t : RawTok) : Bool :=
  if t.1 == 0 || t.1 == 6 || t.1 == 7 then t.2.length == 1
  else if t.1 == 1 || t.1 == 2 || t.1 == 3 || t.1 == 4 || t.1 == 5 then t.2.isEmpty
  else t.1 == 8

private def tokArity (k : ℕ) : ℕ :=
  if k == 3 || k == 6 || k == 7 then 1
  else if k == 4 || k == 5 then 2
  else 0

private def needStep (acc : Option ℕ) (t : RawTok) : Option ℕ :=
  match acc with
  | none => none
  | some 0 => none
  | some (n + 1) => if validRawTok t then some (n + tokArity t.1) else none

private def validRawTokens (ts : List RawTok) : Bool :=
  ts.foldl needStep (some 1) == some 0

private theorem foldl_needStep_none (ts : List RawTok) :
    ts.foldl needStep none = none := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem foldl_needStep_zero (t : RawTok) (ts : List RawTok) :
    (t :: ts).foldl needStep (some 0) = none :=
  foldl_needStep_none ts

private theorem foldl_needStep_rawTokens (φ : OracleQBF) (n : ℕ) (rest : List RawTok) :
    (rawTokens φ ++ rest).foldl needStep (some (n + 1)) = rest.foldl needStep (some n) := by
  induction φ generalizing n rest with
  | var _ | top | bot | oracle _ =>
    simp [rawTokens, OracleQBF.tokens, needStep, validRawTok, tokArity, OracleQBFKind.toNat]
  | not φ ih | ex _ φ ih | all _ φ ih =>
    simp only [rawTokens, OracleQBF.tokens, List.map_cons, List.cons_append, List.foldl_cons,
      needStep, validRawTok, tokArity, OracleQBFKind.toNat, List.isEmpty_nil, List.length_singleton,
      beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]
    exact ih n rest
  | and φ ψ ihφ ihψ =>
    rw [rawTokens_and, List.cons_append, List.append_assoc, List.foldl_cons,
      show needStep (some (n + 1)) (4, []) = some (n + 1 + 1) from rfl,
      ihφ (n + 1) (rawTokens ψ ++ rest), ihψ n rest]
  | or φ ψ ihφ ihψ =>
    rw [rawTokens_or, List.cons_append, List.append_assoc, List.foldl_cons,
      show needStep (some (n + 1)) (5, []) = some (n + 1 + 1) from rfl,
      ihφ (n + 1) (rawTokens ψ ++ rest), ihψ n rest]

private theorem exists_rawTokens_of_foldl_needStep :
    ∀ (m : ℕ) (ts : List RawTok) (n : ℕ), ts.length ≤ m →
      ts.foldl needStep (some (n + 1)) = some 0 →
      ∃ (φ : OracleQBF) (rest : List RawTok),
        ts = rawTokens φ ++ rest ∧ rest.foldl needStep (some n) = some 0 := by
  intro m
  induction m with
  | zero =>
    intro ts n hlen hfold
    obtain rfl : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp at hfold
  | succ m ih =>
    intro ts n hlen hfold
    cases ts with
    | nil => simp at hfold
    | cons t rest =>
      obtain ⟨k, vs⟩ := t
      simp only [List.foldl_cons, needStep] at hfold
      split_ifs at hfold with hv
      · simp only [List.length_cons] at hlen
        have hrest_le : rest.length ≤ m := by omega
        by_cases hk0 : k = 0
        · subst hk0
          have hvs : vs.length = 1 := by simpa [validRawTok] using hv
          rcases List.length_eq_one_iff.mp hvs with ⟨v, rfl⟩
          exact ⟨.var v, rest, rfl, by simpa [tokArity] using hfold⟩
        · by_cases hk1 : k = 1
          · subst hk1
            have hvs : vs = [] := List.isEmpty_iff.mp (by simpa [validRawTok] using hv)
            subst hvs; exact ⟨.top, rest, rfl, by simpa [tokArity] using hfold⟩
          · by_cases hk2 : k = 2
            · subst hk2
              have hvs : vs = [] := List.isEmpty_iff.mp (by simpa [validRawTok] using hv)
              subst hvs; exact ⟨.bot, rest, rfl, by simpa [tokArity] using hfold⟩
            · by_cases hk3 : k = 3
              · subst hk3
                have hvs : vs = [] := List.isEmpty_iff.mp (by simpa [validRawTok] using hv)
                subst hvs
                simp only [tokArity, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hfold
                obtain ⟨φ, r1, rfl, hr1⟩ := ih rest n hrest_le hfold
                exact ⟨.not φ, r1, rfl, hr1⟩
              · by_cases hk4 : k = 4
                · subst hk4
                  have hvs : vs = [] := List.isEmpty_iff.mp (by simpa [validRawTok] using hv)
                  subst hvs
                  simp only [tokArity, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hfold
                  obtain ⟨φ, r1, rfl, hr1⟩ := ih rest (n + 1) hrest_le hfold
                  have hr1_le : r1.length ≤ m := by simp at hrest_le; omega
                  obtain ⟨ψ, r2, rfl, hr2⟩ := ih r1 n hr1_le hr1
                  exact ⟨.and φ ψ, r2, by simp [rawTokens_and, List.append_assoc], hr2⟩
                · by_cases hk5 : k = 5
                  · subst hk5
                    have hvs : vs = [] := List.isEmpty_iff.mp (by simpa [validRawTok] using hv)
                    subst hvs
                    simp only [tokArity, beq_self_eq_true, Bool.or_true, ↓reduceIte] at hfold
                    obtain ⟨φ, r1, rfl, hr1⟩ := ih rest (n + 1) hrest_le hfold
                    have hr1_le : r1.length ≤ m := by simp at hrest_le; omega
                    obtain ⟨ψ, r2, rfl, hr2⟩ := ih r1 n hr1_le hr1
                    exact ⟨.or φ ψ, r2, by simp [rawTokens_or, List.append_assoc], hr2⟩
                  · by_cases hk6 : k = 6
                    · subst hk6
                      have hvs : vs.length = 1 := by simpa [validRawTok] using hv
                      rcases List.length_eq_one_iff.mp hvs with ⟨v, rfl⟩
                      simp only [tokArity, beq_self_eq_true, Bool.true_or, Bool.or_true,
                        ↓reduceIte] at hfold
                      obtain ⟨φ, r1, rfl, hr1⟩ := ih rest n hrest_le hfold
                      exact ⟨.ex v φ, r1, rfl, hr1⟩
                    · by_cases hk7 : k = 7
                      · subst hk7
                        have hvs : vs.length = 1 := by simpa [validRawTok] using hv
                        rcases List.length_eq_one_iff.mp hvs with ⟨v, rfl⟩
                        simp only [tokArity, beq_self_eq_true, Bool.or_true, ↓reduceIte] at hfold
                        obtain ⟨φ, r1, rfl, hr1⟩ := ih rest n hrest_le hfold
                        exact ⟨.all v φ, r1, rfl, hr1⟩
                      · have hk8 : k = 8 := by
                          have hne (c : ℕ) (h : k ≠ c) : (k == c) = false := beq_false_of_ne h
                          simp only [validRawTok, hne 0 hk0, hne 1 hk1, hne 2 hk2, hne 3 hk3,
                            hne 4 hk4, hne 5 hk5, hne 6 hk6, hne 7 hk7, Bool.false_or,
                            Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hv
                          exact hv
                        subst hk8
                        exact ⟨.oracle vs, rest, rfl, by simpa [tokArity] using hfold⟩
      · rw [foldl_needStep_none] at hfold; simp at hfold

private theorem validRawTokens_iff (ts : List RawTok) :
    validRawTokens ts = true ↔ ∃ φ : OracleQBF, ts = rawTokens φ := by
  simp only [validRawTokens, beq_iff_eq]
  constructor
  · intro h
    obtain ⟨φ, rest, rfl, hrest⟩ := exists_rawTokens_of_foldl_needStep ts.length ts 0 le_rfl h
    cases rest with
    | nil => exact ⟨φ, by simp⟩
    | cons t r => rw [foldl_needStep_zero] at hrest; simp at hrest
  · rintro ⟨φ, rfl⟩
    simpa using foldl_needStep_rawTokens φ 0 []

private def isValidEncOracleQBF (x : List Bool) : Bool :=
  let ts := (Decoder.list decRawTok).decode x
  decide (encList encRawTok ts = x) && validRawTokens ts

private theorem isValidEncOracleQBF_iff (x : List Bool) :
    isValidEncOracleQBF x = true ↔ ∃ φ : OracleQBF, x = encOracleQBF φ := by
  simp only [isValidEncOracleQBF, Bool.and_eq_true, decide_eq_true_eq, validRawTokens_iff]
  constructor
  · rintro ⟨h1, φ, h2⟩
    refine ⟨φ, ?_⟩
    rw [← encList_rawTokens, ← h2, h1]
  · rintro ⟨φ, rfl⟩
    rw [← encList_rawTokens, (Decoder.list decRawTok).decode_enc]
    exact ⟨rfl, φ, rfl⟩

private theorem computableInPolyTime_validRawTok :
    ComputableInPolyTime validRawTok encRawTok encBool := by
  have hk : ComputableInPolyTime (fun t : RawTok => t.1) encRawTok encUnary :=
    ComputableInPolyTime.fst encUnary (encList encNat)
  have hvs : ComputableInPolyTime (fun t : RawTok => t.2) encRawTok (encList encNat) :=
    ComputableInPolyTime.snd encUnary (encList encNat)
  have heq (c : ℕ) : ComputableInPolyTime (fun t : RawTok => t.1 == c) encRawTok encBool := by
    have h : ComputableInPolyTime (fun t : RawTok => decide (t.1 = c)) encRawTok encBool := by
      fun_prop
    exact h.of_enc_eq fun _ => by congr 1
  have hlen1 : ComputableInPolyTime (fun t : RawTok => t.2.length == 1) encRawTok encBool := by
    have h : ComputableInPolyTime (fun t : RawTok => decide (t.2.length = 1))
        encRawTok encBool := by fun_prop
    exact h.of_enc_eq fun _ => by congr 1
  have hemp : ComputableInPolyTime (fun t : RawTok => t.2.isEmpty) encRawTok encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hvs
  unfold validRawTok
  have hc1 : ComputableInPolyTime (fun t : RawTok => t.1 == 0 || t.1 == 6 || t.1 == 7)
      encRawTok encBool := by
    have h0 := heq 0; have h6 := heq 6; have h7 := heq 7; fun_prop
  have hc2 : ComputableInPolyTime
      (fun t : RawTok => t.1 == 1 || t.1 == 2 || t.1 == 3 || t.1 == 4 || t.1 == 5)
      encRawTok encBool := by
    have h1 := heq 1; have h2 := heq 2; have h3 := heq 3; have h4 := heq 4; have h5 := heq 5
    fun_prop
  exact hc1.ite' hlen1 (hc2.ite' hemp (heq 8))

private theorem computableInPolyTime_tokArity :
    ComputableInPolyTime tokArity encUnary encUnary := by
  have heq (c : ℕ) : ComputableInPolyTime (fun k : ℕ => k == c) encUnary encBool :=
    (by fun_prop : ComputableInPolyTime (fun k : ℕ => decide (k = c)) encUnary encBool).of_enc_eq
      fun _ => by congr 1
  have hc1 : ComputableInPolyTime (fun k : ℕ => k == 3 || k == 6 || k == 7) encUnary encBool := by
    have h3 := heq 3; have h6 := heq 6; have h7 := heq 7; fun_prop
  have hc2 : ComputableInPolyTime (fun k : ℕ => k == 4 || k == 5) encUnary encBool := by
    have h4 := heq 4; have h5 := heq 5; fun_prop
  unfold tokArity
  exact hc1.ite' (ComputableInPolyTime.const 1)
    (hc2.ite' (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 0))

private theorem computableInPolyTime_needStep :
    ComputableInPolyTime (fun p : Option ℕ × RawTok => needStep p.1 p.2)
      (encPair (encOption encUnary) encRawTok) (encOption encUnary) := by
  let encIn := encPair (encOption encUnary) encRawTok
  have h1 := ComputableInPolyTime.fst (encOption encUnary) encRawTok
  have h2 := ComputableInPolyTime.snd (encOption encUnary) encRawTok
  have hsome : ComputableInPolyTime
      (fun q : (Option ℕ × RawTok) × ℕ =>
        if q.2 == 0 then none
        else if validRawTok q.1.2 then some (q.2 - 1 + tokArity q.1.2.1)
        else none)
      (encPair encIn encUnary) (encOption encUnary) := by
    let encQ := encPair encIn encUnary
    have hq1 := ComputableInPolyTime.fst encIn encUnary
    have hq2 := ComputableInPolyTime.snd encIn encUnary
    have htok := h2.comp hq1
    have hz : ComputableInPolyTime (fun q : (Option ℕ × RawTok) × ℕ => q.2 == 0)
        encQ encBool :=
      (by fun_prop : ComputableInPolyTime (fun q : (Option ℕ × RawTok) × ℕ => decide (q.2 = 0))
        encQ encBool).of_enc_eq fun _ => by congr 1
    have hv := computableInPolyTime_validRawTok.comp htok
    have ha := computableInPolyTime_tokArity.comp ((ComputableInPolyTime.fst _ _).comp htok)
    have hval : ComputableInPolyTime
        (fun q : (Option ℕ × RawTok) × ℕ => some (q.2 - 1 + tokArity q.1.2.1))
        encQ (encOption encUnary) := by
      have hsub : ComputableInPolyTime (fun q : (Option ℕ × RawTok) × ℕ => q.2 - 1)
          encQ encUnary := by fun_prop
      have hadd := ComputableInPolyTime.unary_add.comp (hsub.prod ha)
      exact (ComputableInPolyTime.optionSome encUnary).comp hadd
    exact hz.ite' (ComputableInPolyTime.const none) (hv.ite' hval (ComputableInPolyTime.const none))
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : Option ℕ × RawTok) (n : ℕ) =>
      if n == 0 then none
      else if validRawTok p.2 then some (n - 1 + tokArity p.2.1)
      else none)
    h1 (ComputableInPolyTime.const none) hsome
  exact helim.of_enc_eq fun p => by
    rcases p with ⟨_ | (_ | n), t⟩ <;> simp [needStep]

private theorem computableInPolyTime_validRawTokens :
    ComputableInPolyTime validRawTokens (encList encRawTok) encBool := by
  have hfold : ComputableInPolyTime (fun ts : List RawTok => ts.foldl needStep (some 1))
      (encList encRawTok) (encOption encUnary) := by
    have hbd : ∀ (ts : List RawTok) (i : ℕ),
        match (ts.take i).foldl needStep (some 1) with
        | none => True
        | some v => v ≤ i + 1 := by
      intro ts i
      induction i with
      | zero => simp
      | succ i ih =>
        by_cases hi : i < ts.length
        · rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          cases hprev : (ts.take i).foldl needStep (some 1) with
          | none => simp [needStep]
          | some v =>
            rw [hprev] at ih
            cases v with
            | zero => simp [needStep]
            | succ v =>
              simp only [needStep]
              split_ifs
              · have har : tokArity ts[i].1 ≤ 2 := by unfold tokArity; split_ifs <;> omega
                omega
              · trivial
        · rw [List.take_of_length_le (by omega : ts.length ≤ i)] at ih
          rw [List.take_of_length_le (by omega : ts.length ≤ i + 1)]
          cases h : ts.foldl needStep (some 1) with
          | none => trivial
          | some v => rw [h] at ih; omega
    refine ComputableInPolyTime.foldl'
      (encIn := encList encRawTok) (encA := encRawTok) (encB := encOption encUnary)
      (encL := encList encRawTok) (B := fun ts => (encList encRawTok ts).length + 2)
      ComputableInPolyTime.id' (ComputableInPolyTime.const (some 1))
      computableInPolyTime_needStep (PolyBounded.self.add (.const 2)) ?_
    intro ts i hi
    have h := hbd ts i
    have hlen : ts.length ≤ (encList encRawTok ts).length :=
      length_le_length_encList encRawTok ts
    cases hm : (ts.take i).foldl needStep (some 1) with
    | none => simp [encOption_none]
    | some v =>
      rw [hm] at h
      simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
      omega
  have hbeq : ComputableInPolyTime (fun x : Option ℕ => decide (x = some 0))
      (encOption encUnary) encBool := by fun_prop
  exact (hbeq.comp hfold).of_enc_eq fun _ => by
    unfold validRawTokens; congr 1; rw [Bool.eq_iff_iff]; simp

private theorem computableInPolyTime_isValidEncOracleQBF :
    ComputableInPolyTime isValidEncOracleQBF encBits encBool := by
  have hdec : ComputableInPolyTime (Decoder.list decRawTok).decode encBits (encList encRawTok) :=
    (Decoder.list decRawTok).computableInPolyTime
  have hre : ComputableInPolyTime (fun x => encList encRawTok ((Decoder.list decRawTok).decode x))
      encBits encBits :=
    (ComputableInPolyTime.of_eq (encIn := encList encRawTok) (encOut := encBits)
      (f := encList encRawTok) fun _ => rfl).comp hdec
  have heq : ComputableInPolyTime
      (fun x => decide (encList encRawTok ((Decoder.list decRawTok).decode x) = x))
      encBits encBool := by fun_prop
  have hv := computableInPolyTime_validRawTokens.comp hdec
  exact (ComputableInPolyTime.bool_and.comp (heq.prod hv)).of_enc_eq fun _ => rfl

-- Explicit-stack evaluator for `OracleQBF` over `RawTok`.
private abbrev RawFrame := RawTok × Option Bool × List RawTok
private abbrev encRawFrame : RawFrame ↪ List Bool :=
  encPair encRawTok (encPair (encOption encBool) (encList encRawTok))
private def decRawFrame : Decoder encRawFrame :=
  Decoder.pair decRawTok (Decoder.pair (Decoder.option Decoder.bool) (Decoder.list decRawTok))

private abbrev RawEvalState := List RawTok × List RawFrame × Option Bool
private abbrev encRawEvalState : RawEvalState ↪ List Bool :=
  encPair (encList encRawTok) (encPair (encList encRawFrame) (encOption encBool))
private def decRawEvalState : Decoder encRawEvalState :=
  Decoder.pair (Decoder.list decRawTok)
    (Decoder.pair (Decoder.list decRawFrame) (Decoder.option Decoder.bool))

private def frameBinds (v : ℕ) (f : RawFrame) : Bool :=
  (f.1.1 == 6 || f.1.1 == 7) && (f.1.2.headD 0 == v)

private def stackAssignment (stack : List RawFrame) (v : ℕ) : Bool :=
  (stack.find? (frameBinds v)).elim false fun f => f.2.1.isSome

private theorem stackAssignment_cons_nonquant {f : RawFrame}
    (hf : f.1.1 ≠ 6 ∧ f.1.1 ≠ 7) (stack : List RawFrame) :
    stackAssignment (f :: stack) = stackAssignment stack := by
  funext v
  simp [stackAssignment, frameBinds, hf.1, hf.2]

private theorem stackAssignment_cons_quant {f : RawFrame} {x : ℕ}
    (hf : f.1.1 = 6 ∨ f.1.1 = 7) (hx : f.1.2 = [x]) (stack : List RawFrame) :
    stackAssignment (f :: stack) = Function.update (stackAssignment stack) x f.2.1.isSome := by
  funext v
  have hb : frameBinds v f = (x == v) := by
    rcases hf with h | h <;> simp [frameBinds, h, hx]
  simp only [stackAssignment, List.find?_cons, hb, Function.update_apply]
  by_cases hv : v = x
  · subst hv; simp
  · have hne : (x == v) = false := beq_false_of_ne (Ne.symm hv)
    simp [hne, hv]

private def rawEvalStep (s : RawEvalState) : StructuredAction RawEvalState :=
  match s.2.2 with
  | none =>
    match s.1 with
    | [] => .halt false
    | (k, vs) :: rest =>
      if k == 0 then .next (rest, s.2.1, some (stackAssignment s.2.1 (vs.headD 0)))
      else if k == 1 then .next (rest, s.2.1, some true)
      else if k == 2 then .next (rest, s.2.1, some false)
      else if k == 8 then
        .query (vs.map (stackAssignment s.2.1)) (rest, s.2.1, some false) (rest, s.2.1, some true)
      else .next (rest, ((k, vs), none, rest) :: s.2.1, none)
  | some b =>
    match s.2.1 with
    | [] => .halt b
    | f :: stack =>
      if f.1.1 == 3 then .next (s.1, stack, some (!b))
      else
        match f.2.1 with
        | none =>
          if f.1.1 == 6 || f.1.1 == 7 then
            .next (f.2.2, (f.1, some b, f.2.2) :: stack, none)
          else
            .next (s.1, (f.1, some b, f.2.2) :: stack, none)
        | some a =>
          if f.1.1 == 4 || f.1.1 == 7 then .next (s.1, stack, some (a && b))
          else .next (s.1, stack, some (a || b))

private theorem computableInPolyTime_stackAssignment :
    ComputableInPolyTime (fun p : List RawFrame × ℕ => stackAssignment p.1 p.2)
      (encPair (encList encRawFrame) encNat) encBool := by
  have hbinds : ComputableInPolyTime (fun p : ℕ × RawFrame => frameBinds p.1 p.2)
      (encPair encNat encRawFrame) encBool := by
    have hv := ComputableInPolyTime.fst encNat encRawFrame
    have hf := ComputableInPolyTime.snd encNat encRawFrame
    have hk : ComputableInPolyTime (fun p : ℕ × RawFrame => p.2.1.1)
        (encPair encNat encRawFrame) encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hf)
    have hhd : ComputableInPolyTime (fun p : ℕ × RawFrame => p.2.1.2.headD 0)
        (encPair encNat encRawFrame) encNat :=
      (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hf))
    have h6 : ComputableInPolyTime (fun p : ℕ × RawFrame => p.2.1.1 == 6)
        (encPair encNat encRawFrame) encBool :=
      (by fun_prop : ComputableInPolyTime (fun p : ℕ × RawFrame => decide (p.2.1.1 = 6))
        (encPair encNat encRawFrame) encBool).of_enc_eq fun _ => by congr 1
    have h7 : ComputableInPolyTime (fun p : ℕ × RawFrame => p.2.1.1 == 7)
        (encPair encNat encRawFrame) encBool :=
      (by fun_prop : ComputableInPolyTime (fun p : ℕ × RawFrame => decide (p.2.1.1 = 7))
        (encPair encNat encRawFrame) encBool).of_enc_eq fun _ => by congr 1
    have heqv : ComputableInPolyTime (fun p : ℕ × RawFrame => p.2.1.2.headD 0 == p.1)
        (encPair encNat encRawFrame) encBool :=
      (by fun_prop : ComputableInPolyTime (fun p : ℕ × RawFrame => decide (p.2.1.2.headD 0 = p.1))
        (encPair encNat encRawFrame) encBool).of_enc_eq fun _ => by congr 1
    exact (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_or.comp (h6.prod h7)).prod heqv)).of_enc_eq fun _ => rfl
  have hfind := ComputableInPolyTime.findWith hbinds
    (ComputableInPolyTime.snd (encList encRawFrame) encNat)
    (ComputableInPolyTime.fst (encList encRawFrame) encNat)
  have his : ComputableInPolyTime (fun f : RawFrame => f.2.1.isSome) encRawFrame encBool := by
    have hfst : ComputableInPolyTime (fun f : RawFrame => f.2.1)
        encRawFrame (encOption encBool) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    fun_prop
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : List RawFrame × ℕ) (f : RawFrame) => f.2.1.isSome)
    hfind (ComputableInPolyTime.const false) (his.comp (ComputableInPolyTime.snd _ _))
  exact helim.of_enc_eq fun p => by
    unfold stackAssignment; cases p.1.find? (frameBinds p.2) <;> rfl

private theorem computableInPolyTime_rawEvalStep :
    ComputableInPolyTime (fun s : RawEvalState => (rawEvalStep s).toRaw encRawEvalState)
      encRawEvalState encOracleSpaceAction := by
  have hconv : ComputableInPolyTime (fun s : RawEvalState => encRawEvalState s)
      encRawEvalState encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have hinp := ComputableInPolyTime.fst (encList encRawTok)
    (encPair (encList encRawFrame) (encOption encBool))
  have hstk := (ComputableInPolyTime.fst (encList encRawFrame) (encOption encBool)).comp
    (ComputableInPolyTime.snd (encList encRawTok) _)
  have hval := (ComputableInPolyTime.snd (encList encRawFrame) (encOption encBool)).comp
    (ComputableInPolyTime.snd (encList encRawTok) _)
  have hnone : ComputableInPolyTime
      (fun s : RawEvalState =>
        (match s.1 with
        | [] => StructuredAction.halt false
        | (k, vs) :: rest =>
          if k == 0 then .next (rest, s.2.1, some (stackAssignment s.2.1 (vs.headD 0)))
          else if k == 1 then .next (rest, s.2.1, some true)
          else if k == 2 then .next (rest, s.2.1, some false)
          else if k == 8 then
            .query (vs.map (stackAssignment s.2.1))
              (rest, s.2.1, some false) (rest, s.2.1, some true)
          else .next (rest, ((k, vs), none, rest) :: s.2.1, none)).toRaw encRawEvalState)
      encRawEvalState encOracleSpaceAction := by
    have hemp := (ComputableInPolyTime.listIsEmpty' encRawTok).comp hinp
    have hhd : ComputableInPolyTime (fun s : RawEvalState => s.1.headD (0, []))
        encRawEvalState encRawTok :=
      (ComputableInPolyTime.headD (encA := encRawTok) (encL := encList encRawTok) (0, [])).comp hinp
    have htl := (ComputableInPolyTime.listTail encRawTok).comp hinp
    have hk := (ComputableInPolyTime.fst encUnary (encList encNat)).comp hhd
    have hvs := (ComputableInPolyTime.snd encUnary (encList encNat)).comp hhd
    have heq (c : ℕ) : ComputableInPolyTime (fun s : RawEvalState => (s.1.headD (0, [])).1 == c)
        encRawEvalState encBool :=
      (by fun_prop : ComputableInPolyTime
        (fun s : RawEvalState => decide ((s.1.headD (0, [])).1 = c)) encRawEvalState encBool
      ).of_enc_eq fun _ => by congr 1
    have hvarBit := computableInPolyTime_stackAssignment.comp
      (hstk.prod
        ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hvs))
    have hst_var : ComputableInPolyTime
        (fun s : RawEvalState => (s.1.tail, s.2.1,
          some (stackAssignment s.2.1 ((s.1.headD (0, [])).2.headD 0))))
        encRawEvalState encRawEvalState :=
      htl.prod (hstk.prod ((ComputableInPolyTime.optionSome encBool).comp hvarBit))
    have hst_t : ComputableInPolyTime (fun s : RawEvalState => (s.1.tail, s.2.1, some true))
        encRawEvalState encRawEvalState :=
      htl.prod (hstk.prod (ComputableInPolyTime.const (some true)))
    have hst_f : ComputableInPolyTime (fun s : RawEvalState => (s.1.tail, s.2.1, some false))
        encRawEvalState encRawEvalState :=
      htl.prod (hstk.prod (ComputableInPolyTime.const (some false)))
    have hqbits : ComputableInPolyTime
        (fun s : RawEvalState => (s.1.headD (0, [])).2.map (stackAssignment s.2.1))
        encRawEvalState encBits := by
      have hmap := ComputableInPolyTime.mapWith computableInPolyTime_stackAssignment hstk hvs
      exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hmap
    have hframe : ComputableInPolyTime
        (fun s : RawEvalState => ((s.1.headD (0, []), (none : Option Bool), s.1.tail) : RawFrame))
        encRawEvalState encRawFrame :=
      hhd.prod ((ComputableInPolyTime.const (none : Option Bool)).prod htl)
    have hst_push : ComputableInPolyTime
        (fun s : RawEvalState =>
          (s.1.tail, (s.1.headD (0, []), (none : Option Bool), s.1.tail) :: s.2.1, none))
        encRawEvalState encRawEvalState :=
      htl.prod (((ComputableInPolyTime.cons encRawFrame).comp (hframe.prod hstk)).prod
        (ComputableInPolyTime.const none))
    have hnonemp := (heq 0).ite'
      (computableInPolyTime_oracleSpaceAction_next (hconv.comp hst_var))
      ((heq 1).ite' (computableInPolyTime_oracleSpaceAction_next (hconv.comp hst_t))
        ((heq 2).ite' (computableInPolyTime_oracleSpaceAction_next (hconv.comp hst_f))
          ((heq 8).ite'
            (computableInPolyTime_oracleSpaceAction_query hqbits (hconv.comp hst_f)
              (hconv.comp hst_t))
            (computableInPolyTime_oracleSpaceAction_next (hconv.comp hst_push)))))
    exact (hemp.ite'
      (computableInPolyTime_oracleSpaceAction_halt (ComputableInPolyTime.const false))
      hnonemp).of_enc_eq fun s => by
      rcases s with ⟨_ | ⟨⟨k, vs⟩, rest⟩, stk, val⟩
      · simp [
        StructuredAction.toRaw_halt]
      · dsimp only [Function.comp_def]
        simp only [List.isEmpty_cons, List.headD_cons, List.tail_cons, Bool.false_eq_true,
          ↓reduceIte]
        split_ifs <;> simp_all [StructuredAction.toRaw_next, StructuredAction.toRaw_query]
  have hsome : ComputableInPolyTime
      (fun q : RawEvalState × Bool =>
        (match q.1.2.1 with
        | [] => StructuredAction.halt q.2
        | f :: stack =>
          if f.1.1 == 3 then .next (q.1.1, stack, some (!q.2))
          else
            match f.2.1 with
            | none =>
              if f.1.1 == 6 || f.1.1 == 7 then
                .next (f.2.2, (f.1, some q.2, f.2.2) :: stack, none)
              else .next (q.1.1, (f.1, some q.2, f.2.2) :: stack, none)
            | some a =>
              if f.1.1 == 4 || f.1.1 == 7 then .next (q.1.1, stack, some (a && q.2))
              else .next (q.1.1, stack, some (a || q.2))).toRaw encRawEvalState)
      (encPair encRawEvalState encBool) encOracleSpaceAction := by
    let encQ := encPair encRawEvalState encBool
    have hq1 := ComputableInPolyTime.fst encRawEvalState encBool
    have hq2 := ComputableInPolyTime.snd encRawEvalState encBool
    have hqi := hinp.comp hq1
    have hqs := hstk.comp hq1
    have hemp := (ComputableInPolyTime.listIsEmpty' encRawFrame).comp hqs
    let defF : RawFrame := ((0, []), none, [])
    have htop := (ComputableInPolyTime.headD (encA := encRawFrame) (encL := encList encRawFrame)
      defF).comp hqs
    have hst_tl := (ComputableInPolyTime.listTail encRawFrame).comp hqs
    have hfk := (ComputableInPolyTime.fst encUnary (encList encNat)).comp
      ((ComputableInPolyTime.fst encRawTok _).comp htop)
    have hftok := (ComputableInPolyTime.fst encRawTok _).comp htop
    have hffst := (ComputableInPolyTime.fst (encOption encBool) (encList encRawTok)).comp
      ((ComputableInPolyTime.snd encRawTok _).comp htop)
    have hfrest := (ComputableInPolyTime.snd (encOption encBool) (encList encRawTok)).comp
      ((ComputableInPolyTime.snd encRawTok _).comp htop)
    have hfeq (c : ℕ) : ComputableInPolyTime
        (fun q : RawEvalState × Bool => (q.1.2.1.headD defF).1.1 == c) encQ encBool :=
      (by fun_prop : ComputableInPolyTime
        (fun q : RawEvalState × Bool => decide ((q.1.2.1.headD defF).1.1 = c)) encQ encBool
      ).of_enc_eq fun _ => by congr 1
    have hst_not : ComputableInPolyTime
        (fun q : RawEvalState × Bool => (q.1.1, q.1.2.1.tail, some (!q.2)))
        encQ encRawEvalState :=
      hqi.prod (hst_tl.prod ((ComputableInPolyTime.optionSome encBool).comp
        (ComputableInPolyTime.bool_not.comp hq2)))
    have hfupd : ComputableInPolyTime
        (fun q : RawEvalState × Bool =>
          ((q.1.2.1.headD defF).1, some q.2, (q.1.2.1.headD defF).2.2))
        encQ encRawFrame :=
      hftok.prod (((ComputableInPolyTime.optionSome encBool).comp hq2).prod hfrest)
    have hnewstk := (ComputableInPolyTime.cons encRawFrame).comp (hfupd.prod hst_tl)
    have hst_q1 : ComputableInPolyTime
        (fun q : RawEvalState × Bool =>
          ((q.1.2.1.headD defF).2.2,
            ((q.1.2.1.headD defF).1, some q.2, (q.1.2.1.headD defF).2.2) :: q.1.2.1.tail, none))
        encQ encRawEvalState :=
      hfrest.prod (hnewstk.prod (ComputableInPolyTime.const none))
    have hst_b1 : ComputableInPolyTime
        (fun q : RawEvalState × Bool =>
          (q.1.1,
            ((q.1.2.1.headD defF).1, some q.2, (q.1.2.1.headD defF).2.2) :: q.1.2.1.tail, none))
        encQ encRawEvalState :=
      hqi.prod (hnewstk.prod (ComputableInPolyTime.const none))
    have hq_cond : ComputableInPolyTime
        (fun q : RawEvalState × Bool =>
          (q.1.2.1.headD defF).1.1 == 6 || (q.1.2.1.headD defF).1.1 == 7) encQ encBool := by
      have h6 := hfeq 6; have h7 := hfeq 7; fun_prop
    have hfnone := hq_cond.ite'
      (computableInPolyTime_oracleSpaceAction_next (hconv.comp hst_q1))
      (computableInPolyTime_oracleSpaceAction_next (hconv.comp hst_b1))
    have hfsome : ComputableInPolyTime
        (fun r : (RawEvalState × Bool) × Bool =>
          if (r.1.1.2.1.headD defF).1.1 == 4 || (r.1.1.2.1.headD defF).1.1 == 7 then
            OracleSpaceAction.next (encRawEvalState (r.1.1.1, r.1.1.2.1.tail, some (r.2 && r.1.2)))
          else
            OracleSpaceAction.next (encRawEvalState (r.1.1.1, r.1.1.2.1.tail, some (r.2 || r.1.2))))
        (encPair encQ encBool) encOracleSpaceAction := by
      let encR := encPair encQ encBool
      have hr1 := ComputableInPolyTime.fst encQ encBool
      have hr2 := ComputableInPolyTime.snd encQ encBool
      have hrb := hq2.comp hr1
      have hcond : ComputableInPolyTime
          (fun r : (RawEvalState × Bool) × Bool =>
            (r.1.1.2.1.headD defF).1.1 == 4 || (r.1.1.2.1.headD defF).1.1 == 7) encR encBool := by
        have h4 := (hfeq 4).comp hr1; have h7 := (hfeq 7).comp hr1; fun_prop
      have hand : ComputableInPolyTime
          (fun r : (RawEvalState × Bool) × Bool =>
            (r.1.1.1, r.1.1.2.1.tail, some (r.2 && r.1.2))) encR encRawEvalState :=
        (hqi.comp hr1).prod ((hst_tl.comp hr1).prod
          ((ComputableInPolyTime.optionSome encBool).comp (by fun_prop)))
      have hor : ComputableInPolyTime
          (fun r : (RawEvalState × Bool) × Bool =>
            (r.1.1.1, r.1.1.2.1.tail, some (r.2 || r.1.2))) encR encRawEvalState :=
        (hqi.comp hr1).prod ((hst_tl.comp hr1).prod
          ((ComputableInPolyTime.optionSome encBool).comp (by fun_prop)))
      exact hcond.ite'
        (computableInPolyTime_oracleSpaceAction_next (hconv.comp hand))
        (computableInPolyTime_oracleSpaceAction_next (hconv.comp hor))
    have hfopt := ComputableInPolyTime.optionElimWithInput
      (body := fun (q : RawEvalState × Bool) (a : Bool) =>
        if (q.1.2.1.headD defF).1.1 == 4 || (q.1.2.1.headD defF).1.1 == 7 then
          OracleSpaceAction.next (encRawEvalState (q.1.1, q.1.2.1.tail, some (a && q.2)))
        else
          OracleSpaceAction.next (encRawEvalState (q.1.1, q.1.2.1.tail, some (a || q.2))))
      hffst hfnone hfsome
    have hnonemp := (hfeq 3).ite'
      (computableInPolyTime_oracleSpaceAction_next (hconv.comp hst_not)) hfopt
    exact (hemp.ite' (computableInPolyTime_oracleSpaceAction_halt hq2) hnonemp).of_enc_eq
      fun q => by
      rcases q with ⟨⟨inp, _ | ⟨f, stack⟩, val⟩, b⟩
      · simp [
        StructuredAction.toRaw_halt]
      · dsimp only [Function.comp_def]
        simp only [List.isEmpty_cons, List.headD_cons, List.tail_cons, Bool.false_eq_true,
          ↓reduceIte]
        by_cases h3 : (f.1.1 == 3) = true
        · simp [h3, StructuredAction.toRaw_next]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          cases hf1 : f.2.1 with
          | none =>
            simp only [Option.elim_none]
            by_cases h67 : (f.1.1 == 6 || f.1.1 == 7) =
              true <;> simp [h67, StructuredAction.toRaw_next]
          | some a =>
            simp only [Option.elim_some]
            by_cases h47 : (f.1.1 == 4 || f.1.1 == 7) =
              true <;> simp [h47, StructuredAction.toRaw_next]
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (s : RawEvalState) (b : Bool) =>
      (match s.2.1 with
      | [] => StructuredAction.halt b
      | f :: stack =>
        if f.1.1 == 3 then .next (s.1, stack, some (!b))
        else
          match f.2.1 with
          | none =>
            if f.1.1 == 6 || f.1.1 == 7 then
              .next (f.2.2, (f.1, some b, f.2.2) :: stack, none)
            else .next (s.1, (f.1, some b, f.2.2) :: stack, none)
          | some a =>
            if f.1.1 == 4 || f.1.1 == 7 then .next (s.1, stack, some (a && b))
            else .next (s.1, stack, some (a || b))).toRaw encRawEvalState)
    hval hnone hsome
  exact helim.of_enc_eq fun s => by
    cases hs : s.2.2 <;> simp [rawEvalStep, hs]

private def oracleCallSteps : OracleQBF → ℕ
  | .var _ => 1
  | .top => 1
  | .bot => 1
  | .oracle _ => 1
  | .not φ => oracleCallSteps φ + 2
  | .and φ ψ => oracleCallSteps φ + oracleCallSteps ψ + 3
  | .or φ ψ => oracleCallSteps φ + oracleCallSteps ψ + 3
  | .ex _ φ => 2 * oracleCallSteps φ + 3
  | .all _ φ => 2 * oracleCallSteps φ + 3

private theorem oracleCallSteps_lt (φ : OracleQBF) :
    oracleCallSteps φ < 4 ^ (rawTokens φ).length := by
  induction φ with
  | var _ | top | bot | oracle _ => simp [oracleCallSteps, rawTokens, OracleQBF.tokens]
  | not φ ih =>
    rw [oracleCallSteps, rawTokens_not, List.length_cons, pow_succ]; omega
  | ex _ φ ih =>
    rw [oracleCallSteps, rawTokens_ex, List.length_cons, pow_succ]; omega
  | all _ φ ih =>
    rw [oracleCallSteps, rawTokens_all, List.length_cons, pow_succ]; omega
  | and φ ψ ihφ ihψ =>
    rw [oracleCallSteps, rawTokens_and, List.length_cons, List.length_append, pow_succ, pow_add]
    have h1 : 1 ≤ 4 ^ (rawTokens φ).length := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 4 ^ (rawTokens ψ).length := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | or φ ψ ihφ ihψ =>
    rw [oracleCallSteps, rawTokens_or, List.length_cons, List.length_append, pow_succ, pow_add]
    have h1 : 1 ≤ 4 ^ (rawTokens φ).length := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 4 ^ (rawTokens ψ).length := Nat.one_le_pow _ _ (by omega)
    nlinarith

private theorem length_encList_rawTok_le_append_right (a b : List RawTok) :
    (encList encRawTok b).length ≤ (encList encRawTok (a ++ b)).length := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append, encList_cons, List.length_append]; omega

private theorem length_encRawTok_le_of_mem {t : RawTok} {ts : List RawTok} (ht : t ∈ ts) :
    (encRawTok t).length ≤ (encList encRawTok ts).length := by
  induction ts with
  | nil => simp at ht
  | cons a rest ih =>
    rw [encList_cons, List.length_append]
    rcases List.mem_cons.mp ht with rfl | hrest
    · have : (encRawTok t).length ≤ (frame (encRawTok t)).length := by
        generalize encRawTok t = bits; simp [frame]; omega
      omega
    · have := ih hrest; omega

private theorem length_rawTokens_mul_three_le (ts : List RawTok) :
    3 * ts.length ≤ (encList encRawTok ts).length := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    rw [encList_cons, List.length_append, List.length_cons]
    have h1 : 1 ≤ (encRawTok t).length := by
      simp [encRawTok, encPair_apply, frame]; omega
    have h2 : 3 ≤ (frame (encRawTok t)).length := by
      generalize encRawTok t = bits at h1 ⊢; simp [frame]; omega
    omega

/-- **Lemma 3.1 (relativized membership)**: for every classical oracle `O`, the encoded language
of `OracleTQBF O` belongs to `PSPACEWithOracle O`. -/
theorem OracleTQBFBitLang_mem_PSPACEWithOracle (O : ClassicalOracle) :
    OracleTQBFBitLang O ∈ PSPACEWithOracle O := by
  let space : ℕ → ℕ := fun L => 16 * (L + 2) * (L + 4) + 64
  have hspace_pt : ComputableInPolyTime space encUnary encUnary := by
    unfold space; fun_prop
  have hpolySpace : ∃ p : Polynomial ℕ, ∀ L, space L ≤ p.eval L := by
    refine ⟨Polynomial.C 16 * (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 4) +
        Polynomial.C 64, fun L => ?_⟩
    simp [space]
  let initSt (x : List Bool) : RawEvalState :=
    if isValidEncOracleQBF x then ((Decoder.list decRawTok).decode x, [], none)
    else ([], [], some false)
  have hinit_pt : ComputableInPolyTime initSt encBits encRawEvalState := by
    have hdec := (Decoder.list decRawTok).computableInPolyTime
    have hok : ComputableInPolyTime
        (fun x => ((Decoder.list decRawTok).decode x, ([] : List RawFrame), (none : Option Bool)))
        encBits encRawEvalState :=
      hdec.prod ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const none))
    exact computableInPolyTime_isValidEncOracleQBF.ite' hok
      (ComputableInPolyTime.const ([], [], some false))
  have hinit_len : ∀ x, (encRawEvalState (initSt x)).length ≤ space x.length := by
    intro x
    dsimp only [initSt]
    split_ifs with hv
    · obtain ⟨φ, rfl⟩ := (isValidEncOracleQBF_iff x).mp hv
      rw [← encList_rawTokens, (Decoder.list decRawTok).decode_enc]
      simp only [encRawEvalState, length_encPair, encList_nil, encOption_none, List.length_nil]
      dsimp only [space]; nlinarith
    · simp only [encRawEvalState, length_encPair, encList_nil, encOption_some, List.length_nil,
        List.length_cons, encBool_apply]
      dsimp only [space]; omega
  let rawStep (p : List Bool × RawEvalState) : StructuredAction RawEvalState := rawEvalStep p.2
  have hstep_pt : ComputableInPolyTime (fun p => (rawStep p).toRaw encRawEvalState)
      (encPair encBits encRawEvalState) encOracleSpaceAction :=
    computableInPolyTime_rawEvalStep.comp (ComputableInPolyTime.snd encBits encRawEvalState)
  let M := mkStructuredOracleSpaceMachine encRawEvalState decRawEvalState space hspace_pt hpolySpace
    initSt hinit_pt hinit_len rawStep hstep_pt
  -- Helper: size bound on any state with bounded input, bounded stack, and any value.
  have hstate_len (L : ℕ) (inp : List RawTok) (stack : List RawFrame) (val : Option Bool)
      (hinp : (encList encRawTok inp).length ≤ L)
      (hstk_len : stack.length ≤ L)
      (hstk_mem : ∀ f ∈ stack, (encRawTok f.1).length ≤ L ∧ (encList encRawTok f.2.2).length ≤ L) :
      (encRawEvalState (inp, stack, val)).length ≤ space L := by
    have hf_le : ∀ f ∈ stack, (encRawFrame f).length ≤ 3 * L + 8 := fun f hf => by
      rcases f with ⟨tok, opt, rtoks⟩
      obtain ⟨h1, h2⟩ := hstk_mem (tok, opt, rtoks) hf
      dsimp only at h1 h2
      have hopt : (encOption encBool opt).length ≤ 2 := by
        cases opt with
        | none => simp [encOption_none]
        | some b => cases b <;> simp [encOption_some, encBool_apply]
      have hlen1 : (encPair encRawTok (encPair (encOption encBool) (encList encRawTok))
          (tok, (opt, rtoks))).length =
          2 * (encRawTok tok).length + 1 +
            (encPair (encOption encBool) (encList encRawTok) (opt, rtoks)).length :=
        length_encPair (tok, (opt, rtoks))
      have hlen2 : (encPair (encOption encBool) (encList encRawTok) (opt, rtoks)).length =
          2 * (encOption encBool opt).length + 1 + (encList encRawTok rtoks).length :=
        length_encPair (opt, rtoks)
      change (encPair encRawTok (encPair (encOption encBool) (encList encRawTok))
        (tok, (opt, rtoks))).length ≤ 3 * L + 8
      omega
    have hstack_enc : (encList encRawFrame stack).length ≤ L * (6 * L + 18) := by
      have h1 : (encList encRawFrame stack).length ≤ stack.length * (6 * L + 18) := by
        clear hstk_len
        induction stack with
        | nil => simp
        | cons f rest ih =>
          rw [encList_cons, List.length_append, List.length_cons]
          have hf1 := hf_le f List.mem_cons_self
          have hfr : (frame (encRawFrame f)).length ≤ 6 * L + 18 := by
            generalize encRawFrame f = bits at hf1 ⊢; simp [frame]; omega
          have ihr := ih (fun g hg => hstk_mem g (List.mem_cons_of_mem _ hg))
            (fun g hg => hf_le g (List.mem_cons_of_mem _ hg))
          have : (rest.length + 1) * (6 * L + 18) =
              rest.length * (6 * L + 18) + (6 * L + 18) := by ring
          omega
      exact h1.trans (Nat.mul_le_mul_right _ hstk_len)
    have hv_le : (encOption encBool val).length ≤ 2 := by
      cases val with
      | none => simp [encOption_none]
      | some b => cases b <;> simp [encOption_some, encBool_apply]
    have hl1 : (encPair (encList encRawTok) (encPair (encList encRawFrame) (encOption encBool))
        (inp, (stack, val))).length =
        2 * (encList encRawTok inp).length + 1 +
          (encPair (encList encRawFrame) (encOption encBool) (stack, val)).length :=
      length_encPair (inp, (stack, val))
    have hl2 : (encPair (encList encRawFrame) (encOption encBool) (stack, val)).length =
        2 * (encList encRawFrame stack).length + 1 + (encOption encBool val).length :=
      length_encPair (stack, val)
    change (encPair (encList encRawTok) (encPair (encList encRawFrame) (encOption encBool))
      (inp, (stack, val))).length ≤ space L
    dsimp only [space]
    nlinarith
  -- Main simulation lemma for a subformula `ψ` inside a formula `φ` of encoded length `L`.
  have hcall : ∀ (x : List Bool) (ψ : OracleQBF) (rest : List RawTok) (stack : List RawFrame),
      (encList encRawTok (rawTokens ψ ++ rest)).length ≤ x.length →
      stack.length + (rawTokens ψ).length ≤ x.length →
      (∀ f ∈ stack, (encRawTok f.1).length ≤ x.length ∧
        (encList encRawTok f.2.2).length ≤ x.length) →
      ∀ (k : ℕ) (ans : Bool),
        M.runSteps O x k (encRawEvalState
          (rest, stack, some (evalOracleQBF O (stackAssignment stack) ψ))) = some ans →
        M.runSteps O x (oracleCallSteps ψ + k) (encRawEvalState
          (rawTokens ψ ++ rest, stack, none)) = some ans := by
    intro x ψ
    induction ψ with
    | var v =>
      intro rest stack hinp hstk_len hstk_mem k ans hcont
      have hrest_le : (encList encRawTok rest).length ≤ x.length :=
        (length_encList_rawTok_le_append_right _ _).trans hinp
      have hMstep := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rawTokens (.var v) ++ rest, stack, none)
        (by
          simp only [rawStep, rawEvalStep, rawTokens_var, List.cons_append, List.nil_append,
            beq_self_eq_true, ↓reduceIte, StructuredAction.toRaw_next]
          exact hstate_len x.length rest stack _ hrest_le (by simp [rawTokens] at hstk_len; omega)
            hstk_mem)
      rw [show oracleCallSteps (.var v) + k = k + 1 by simp [oracleCallSteps]; omega]
      simp only [OracleSpaceMachine.runSteps_succ]
      rw [show M.step (x, encRawEvalState (rawTokens (.var v) ++ rest, stack, none)) = _ from
        hMstep]
      simpa [rawStep, rawEvalStep, rawTokens_var, evalOracleQBF_var, evalOracleQBF_top,
        evalOracleQBF_bot, evalOracleQBF_not, evalOracleQBF_and, evalOracleQBF_or, evalOracleQBF_ex,
          evalOracleQBF_all, evalOracleQBF_oracle, StructuredAction.toRaw_next,
            StructuredAction.toRaw_query, StructuredAction.toRaw_halt] using hcont
    | top =>
      intro rest stack hinp hstk_len hstk_mem k ans hcont
      have hrest_le := (length_encList_rawTok_le_append_right _ _).trans hinp
      have hMstep := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rawTokens .top ++ rest, stack, none)
        (by
          simp only [rawStep, rawEvalStep, rawTokens_top, List.cons_append, List.nil_append,
            beq_self_eq_true, ↓reduceIte]
          exact hstate_len x.length rest stack _ hrest_le (by simp [rawTokens] at hstk_len; omega)
            hstk_mem)
      rw [show oracleCallSteps .top + k = k + 1 by simp [oracleCallSteps]; omega]
      simp only [OracleSpaceMachine.runSteps_succ]
      rw [show M.step (x, encRawEvalState (rawTokens .top ++ rest, stack, none)) = _ from hMstep]
      simpa [rawStep, rawEvalStep, rawTokens_top, evalOracleQBF_var, evalOracleQBF_top,
        evalOracleQBF_bot, evalOracleQBF_not, evalOracleQBF_and, evalOracleQBF_or, evalOracleQBF_ex,
          evalOracleQBF_all, evalOracleQBF_oracle, StructuredAction.toRaw_next,
            StructuredAction.toRaw_query, StructuredAction.toRaw_halt] using hcont
    | bot =>
      intro rest stack hinp hstk_len hstk_mem k ans hcont
      have hrest_le := (length_encList_rawTok_le_append_right _ _).trans hinp
      have hMstep := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rawTokens .bot ++ rest, stack, none)
        (by
          simp only [rawStep, rawEvalStep, rawTokens_bot, List.cons_append, List.nil_append,
            beq_self_eq_true, ↓reduceIte]
          exact hstate_len x.length rest stack _ hrest_le (by simp [rawTokens] at hstk_len; omega)
            hstk_mem)
      rw [show oracleCallSteps .bot + k = k + 1 by simp [oracleCallSteps]; omega]
      simp only [OracleSpaceMachine.runSteps_succ]
      rw [show M.step (x, encRawEvalState (rawTokens .bot ++ rest, stack, none)) = _ from hMstep]
      simpa [rawStep, rawEvalStep, rawTokens_bot, evalOracleQBF_var, evalOracleQBF_top,
        evalOracleQBF_bot, evalOracleQBF_not, evalOracleQBF_and, evalOracleQBF_or, evalOracleQBF_ex,
          evalOracleQBF_all, evalOracleQBF_oracle, StructuredAction.toRaw_next,
            StructuredAction.toRaw_query, StructuredAction.toRaw_halt] using hcont
    | oracle vs =>
      intro rest stack hinp hstk_len hstk_mem k ans hcont
      have hrest_le := (length_encList_rawTok_le_append_right _ _).trans hinp
      have hq_le : (vs.map (stackAssignment stack)).length ≤ space x.length := by
        have htok_le : (encRawTok (8, vs)).length ≤ x.length :=
          (length_encRawTok_le_of_mem List.mem_cons_self).trans hinp
        have hvs_le : vs.length ≤ (encList encNat vs).length :=
          length_le_length_encList encNat vs
        have hpair : (encList encNat vs).length ≤ (encRawTok (8, vs)).length := by
          have := length_encPair (enc₁ := encUnary) (enc₂ := encList encNat) (8, vs)
          dsimp only at this
          change (encList encNat vs).length ≤ (encPair encUnary (encList encNat) (8, vs)).length
          omega
        have hsp : x.length ≤ space x.length := by dsimp only [space]; nlinarith
        rw [List.length_map]; omega
      have hst_le (b : Bool) := hstate_len x.length rest stack (some b) hrest_le
        (by simp [rawTokens] at hstk_len; omega) hstk_mem
      have hMstep := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rawTokens (.oracle vs) ++ rest, stack, none)
        (by
          simp only [rawStep, rawEvalStep, rawTokens_oracle, List.cons_append, List.nil_append,
            beq_self_eq_true, ↓reduceIte]
          exact ⟨hq_le, hst_le false, hst_le true⟩)
      rw [show oracleCallSteps (.oracle vs) + k = k + 1 by simp [oracleCallSteps]; omega]
      simp only [OracleSpaceMachine.runSteps_succ]
      rw [show M.step (x, encRawEvalState (rawTokens (.oracle vs) ++ rest, stack, none)) = _ from
        hMstep]
      simp only [rawStep, rawEvalStep, rawTokens_oracle, List.cons_append, List.nil_append,
        beq_self_eq_true, ↓reduceIte]
      cases hO : O (vs.map (stackAssignment stack))
      · simpa [evalOracleQBF_oracle, StructuredAction.toRaw_query, hO] using hcont
      · simpa [evalOracleQBF_oracle, StructuredAction.toRaw_query, hO] using hcont
    | not ψ ih =>
      intro rest stack hinp hstk_len hstk_mem k ans hcont
      have hinp' : (encList encRawTok ((3, []) :: (rawTokens ψ ++ rest))).length ≤ x.length := by
        rwa [rawTokens_not, List.cons_append] at hinp
      have hrest_le : (encList encRawTok (rawTokens ψ ++ rest)).length ≤ x.length :=
        (length_encList_rawTok_le_append_right [(3, [])] (rawTokens ψ ++ rest)).trans hinp'
      have htok_le : (encRawTok (3, [])).length ≤ x.length :=
        (length_encRawTok_le_of_mem List.mem_cons_self).trans hinp'
      let f : RawFrame := ((3, []), none, rawTokens ψ ++ rest)
      have hf_mem : ∀ g ∈ f :: stack, (encRawTok g.1).length ≤ x.length ∧
          (encList encRawTok g.2.2).length ≤ x.length := by
        intro g hg; rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨htok_le, hrest_le⟩
        · exact hstk_mem g hg
      have hstk_len' : (f :: stack).length + (rawTokens ψ).length ≤ x.length := by
        simp only [rawTokens_not, List.length_cons] at hstk_len ⊢; omega
      have hret_step := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt
        hpolySpace initSt hinit_pt hinit_len rawStep hstep_pt x
        (rest, f :: stack, some (evalOracleQBF O (stackAssignment (f :: stack)) ψ)) (by
          simp only [rawStep, rawEvalStep, f, beq_self_eq_true, ↓reduceIte,
            StructuredAction.toRaw_next]
          exact hstate_len x.length rest stack _
            ((length_encList_rawTok_le_append_right _ _).trans hrest_le) (by omega) hstk_mem)
      have h1 : M.runSteps O x (k + 1) (encRawEvalState
          (rest, f :: stack, some (evalOracleQBF O (stackAssignment (f :: stack)) ψ))) =
          some ans := by
        simp only [OracleSpaceMachine.runSteps_succ]
        rw [show M.step (x, encRawEvalState (rest, f :: stack,
            some (evalOracleQBF O (stackAssignment (f :: stack)) ψ))) = _ from hret_step]
        simp only [rawStep, rawEvalStep, f, beq_self_eq_true, ↓reduceIte,
          StructuredAction.toRaw_next]
        rw [stackAssignment_cons_nonquant (by simp)]
        simpa [evalOracleQBF_var, evalOracleQBF_top, evalOracleQBF_bot, evalOracleQBF_not,
          evalOracleQBF_and, evalOracleQBF_or, evalOracleQBF_ex, evalOracleQBF_all,
            evalOracleQBF_oracle] using hcont
      have h2 := ih rest (f :: stack) hrest_le hstk_len' hf_mem (k + 1) ans h1
      have hpush_step := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt
        hpolySpace initSt hinit_pt hinit_len rawStep hstep_pt x
        (rawTokens (.not ψ) ++ rest, stack, none) (by
          simp only [rawStep, rawEvalStep, rawTokens_not, List.cons_append]
          exact hstate_len x.length (rawTokens ψ ++ rest) (f :: stack) none hrest_le
            (by omega) hf_mem)
      rw [show oracleCallSteps (.not ψ) + k = (oracleCallSteps ψ + (k + 1)) + 1 by
        simp [oracleCallSteps]; omega]
      rw [OracleSpaceMachine.runSteps_succ, hpush_step]
      simp only [rawStep, rawEvalStep, rawTokens_not, List.cons_append]
      exact h2
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      intro rest stack hinp hstk_len hstk_mem k ans hcont
      have hinp' :
          (encList encRawTok ((4, []) :: (rawTokens ψ₁ ++ (rawTokens ψ₂ ++ rest)))).length ≤
          x.length := by rwa [rawTokens_and, List.cons_append, List.append_assoc] at hinp
      have hbody_le : (encList encRawTok (rawTokens ψ₁ ++ (rawTokens ψ₂ ++ rest))).length ≤
          x.length :=
        (length_encList_rawTok_le_append_right [(4, [])] _).trans hinp'
      have hbody2_le : (encList encRawTok (rawTokens ψ₂ ++ rest)).length ≤ x.length :=
        (length_encList_rawTok_le_append_right (rawTokens ψ₁) _).trans hbody_le
      have hrest_le : (encList encRawTok rest).length ≤ x.length :=
        (length_encList_rawTok_le_append_right (rawTokens ψ₂) _).trans hbody2_le
      have htok_le : (encRawTok (4, [])).length ≤ x.length :=
        (length_encRawTok_le_of_mem List.mem_cons_self).trans hinp'
      let f0 : RawFrame := ((4, []), none, rawTokens ψ₁ ++ rawTokens ψ₂ ++ rest)
      let b1 := evalOracleQBF O (stackAssignment stack) ψ₁
      let b2 := evalOracleQBF O (stackAssignment stack) ψ₂
      let f1 : RawFrame := ((4, []), some b1, rawTokens ψ₁ ++ rawTokens ψ₂ ++ rest)
      have hlen_tot : (rawTokens (.and ψ₁ ψ₂)).length =
          1 + (rawTokens ψ₁).length + (rawTokens ψ₂).length := by
        simp [rawTokens_and]; omega
      have hf_mem (o : Option Bool) :
          ∀ g ∈ ((4, []), o, rawTokens ψ₁ ++ rawTokens ψ₂ ++ rest) :: stack,
          (encRawTok g.1).length ≤ x.length ∧ (encList encRawTok g.2.2).length ≤ x.length := by
        intro g hg; rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨htok_le, by rwa [List.append_assoc]⟩
        · exact hstk_mem g hg
      have hret2 := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rest, f1 :: stack, some b2) (by
          simp only [rawStep, rawEvalStep, f1]
          exact hstate_len x.length rest stack _ hrest_le (by omega) hstk_mem)
      have hr2 : M.runSteps O x (k + 1) (encRawEvalState (rest, f1 :: stack, some b2)) =
          some ans := by
        rw [OracleSpaceMachine.runSteps_succ, hret2]
        simp only [rawStep, rawEvalStep, f1]
        exact hcont
      have hcall2 := ih₂ rest (f1 :: stack) hbody2_le (by simp; omega) (hf_mem (some b1)) (k + 1)
        ans (by rwa [stackAssignment_cons_nonquant (by simp [f1])])
      have hmid := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x
        (rawTokens ψ₂ ++ rest, f0 :: stack, some b1) (by
          simp only [rawStep, rawEvalStep, f0]
          exact hstate_len x.length (rawTokens ψ₂ ++ rest) (f1 :: stack) none hbody2_le
            (by simp; omega) (hf_mem (some b1)))
      have hm : M.runSteps O x ((oracleCallSteps ψ₂ + (k + 1)) + 1)
          (encRawEvalState (rawTokens ψ₂ ++ rest, f0 :: stack, some b1)) = some ans := by
        rw [OracleSpaceMachine.runSteps_succ, hmid]
        simp only [rawStep, rawEvalStep, f0]
        exact hcall2
      have hcall1 := ih₁ (rawTokens ψ₂ ++ rest) (f0 :: stack) hbody_le (by simp; omega)
        (hf_mem none) _ ans (by rwa [stackAssignment_cons_nonquant (by simp [f0])])
      have hpush := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x
        (rawTokens (.and ψ₁ ψ₂) ++ rest, stack, none) (by
          simp only [rawStep, rawEvalStep, rawTokens_and, List.cons_append]
          exact hstate_len x.length (rawTokens ψ₁ ++ rawTokens ψ₂ ++ rest) (f0 :: stack) none
            (by rwa [List.append_assoc]) (by simp; omega) (hf_mem none))
      rw [show oracleCallSteps (.and ψ₁ ψ₂) + k =
          (oracleCallSteps ψ₁ + ((oracleCallSteps ψ₂ + (k + 1)) + 1)) + 1 by
        simp [oracleCallSteps]; omega]
      rw [OracleSpaceMachine.runSteps_succ, hpush]
      simp only [rawStep, rawEvalStep, rawTokens_and, List.cons_append]
      change M.runSteps O x (oracleCallSteps ψ₁ + ((oracleCallSteps ψ₂ + (k + 1)) + 1))
        (encRawEvalState ((rawTokens ψ₁ ++ rawTokens ψ₂) ++ rest, f0 :: stack, none)) = some ans
      rwa [List.append_assoc]
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      intro rest stack hinp hstk_len hstk_mem k ans hcont
      have hinp' :
          (encList encRawTok ((5, []) :: (rawTokens ψ₁ ++ (rawTokens ψ₂ ++ rest)))).length ≤
          x.length := by rwa [rawTokens_or, List.cons_append, List.append_assoc] at hinp
      have hbody_le : (encList encRawTok (rawTokens ψ₁ ++ (rawTokens ψ₂ ++ rest))).length ≤
          x.length :=
        (length_encList_rawTok_le_append_right [(5, [])] _).trans hinp'
      have hbody2_le : (encList encRawTok (rawTokens ψ₂ ++ rest)).length ≤ x.length :=
        (length_encList_rawTok_le_append_right (rawTokens ψ₁) _).trans hbody_le
      have hrest_le : (encList encRawTok rest).length ≤ x.length :=
        (length_encList_rawTok_le_append_right (rawTokens ψ₂) _).trans hbody2_le
      have htok_le : (encRawTok (5, [])).length ≤ x.length :=
        (length_encRawTok_le_of_mem List.mem_cons_self).trans hinp'
      let f0 : RawFrame := ((5, []), none, rawTokens ψ₁ ++ rawTokens ψ₂ ++ rest)
      let b1 := evalOracleQBF O (stackAssignment stack) ψ₁
      let b2 := evalOracleQBF O (stackAssignment stack) ψ₂
      let f1 : RawFrame := ((5, []), some b1, rawTokens ψ₁ ++ rawTokens ψ₂ ++ rest)
      have hlen_tot : (rawTokens (.or ψ₁ ψ₂)).length =
          1 + (rawTokens ψ₁).length + (rawTokens ψ₂).length := by
        simp [rawTokens_or]; omega
      have hf_mem (o : Option Bool) :
          ∀ g ∈ ((5, []), o, rawTokens ψ₁ ++ rawTokens ψ₂ ++ rest) :: stack,
          (encRawTok g.1).length ≤ x.length ∧ (encList encRawTok g.2.2).length ≤ x.length := by
        intro g hg; rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨htok_le, by rwa [List.append_assoc]⟩
        · exact hstk_mem g hg
      have hret2 := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rest, f1 :: stack, some b2) (by
          simp only [rawStep, rawEvalStep, f1]
          exact hstate_len x.length rest stack _ hrest_le (by omega) hstk_mem)
      have hr2 : M.runSteps O x (k + 1) (encRawEvalState (rest, f1 :: stack, some b2)) =
          some ans := by
        rw [OracleSpaceMachine.runSteps_succ, hret2]
        simp only [rawStep, rawEvalStep, f1]
        exact hcont
      have hcall2 := ih₂ rest (f1 :: stack) hbody2_le (by simp; omega) (hf_mem (some b1)) (k + 1)
        ans (by rwa [stackAssignment_cons_nonquant (by simp [f1])])
      have hmid := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x
        (rawTokens ψ₂ ++ rest, f0 :: stack, some b1) (by
          simp only [rawStep, rawEvalStep, f0]
          exact hstate_len x.length (rawTokens ψ₂ ++ rest) (f1 :: stack) none hbody2_le
            (by simp; omega) (hf_mem (some b1)))
      have hm : M.runSteps O x ((oracleCallSteps ψ₂ + (k + 1)) + 1)
          (encRawEvalState (rawTokens ψ₂ ++ rest, f0 :: stack, some b1)) = some ans := by
        rw [OracleSpaceMachine.runSteps_succ, hmid]
        simp only [rawStep, rawEvalStep, f0]
        exact hcall2
      have hcall1 := ih₁ (rawTokens ψ₂ ++ rest) (f0 :: stack) hbody_le (by simp; omega)
        (hf_mem none) _ ans (by rwa [stackAssignment_cons_nonquant (by simp [f0])])
      have hpush := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x
        (rawTokens (.or ψ₁ ψ₂) ++ rest, stack, none) (by
          simp only [rawStep, rawEvalStep, rawTokens_or, List.cons_append]
          exact hstate_len x.length (rawTokens ψ₁ ++ rawTokens ψ₂ ++ rest) (f0 :: stack) none
            (by rwa [List.append_assoc]) (by simp; omega) (hf_mem none))
      rw [show oracleCallSteps (.or ψ₁ ψ₂) + k =
          (oracleCallSteps ψ₁ + ((oracleCallSteps ψ₂ + (k + 1)) + 1)) + 1 by
        simp [oracleCallSteps]; omega]
      rw [OracleSpaceMachine.runSteps_succ, hpush]
      simp only [rawStep, rawEvalStep, rawTokens_or, List.cons_append]
      change M.runSteps O x (oracleCallSteps ψ₁ + ((oracleCallSteps ψ₂ + (k + 1)) + 1))
        (encRawEvalState ((rawTokens ψ₁ ++ rawTokens ψ₂) ++ rest, f0 :: stack, none)) = some ans
      rwa [List.append_assoc]
    | ex v ψ ih =>
      intro rest stack hinp hstk_len hstk_mem k ans hcont
      have hinp' : (encList encRawTok ((6, [v]) :: (rawTokens ψ ++ rest))).length ≤ x.length := by
        rwa [rawTokens_ex, List.cons_append] at hinp
      have hbody_le := (length_encList_rawTok_le_append_right [(6, [v])] _).trans hinp'
      have hrest_le := (length_encList_rawTok_le_append_right (rawTokens ψ) _).trans hbody_le
      have htok_le : (encRawTok (6, [v])).length ≤ x.length :=
        (length_encRawTok_le_of_mem List.mem_cons_self).trans hinp'
      let f0 : RawFrame := ((6, [v]), none, rawTokens ψ ++ rest)
      let b0 := evalOracleQBF O (Function.update (stackAssignment stack) v false) ψ
      let b1 := evalOracleQBF O (Function.update (stackAssignment stack) v true) ψ
      let f1 : RawFrame := ((6, [v]), some b0, rawTokens ψ ++ rest)
      have hlen_tot : (rawTokens (.ex v ψ)).length = 1 + (rawTokens ψ).length := by
        simp [rawTokens_ex]; omega
      have hf_mem (o : Option Bool) : ∀ g ∈ ((6, [v]), o, rawTokens ψ ++ rest) :: stack,
          (encRawTok g.1).length ≤ x.length ∧ (encList encRawTok g.2.2).length ≤ x.length := by
        intro g hg; rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨htok_le, hbody_le⟩
        · exact hstk_mem g hg
      have hret2 := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rest, f1 :: stack, some b1) (by
          simp only [rawStep, rawEvalStep, f1]
          exact hstate_len x.length rest stack _ hrest_le (by omega) hstk_mem)
      have hr2 : M.runSteps O x (k + 1) (encRawEvalState (rest, f1 :: stack, some b1)) =
          some ans := by
        rw [OracleSpaceMachine.runSteps_succ, hret2]
        simp only [rawStep, rawEvalStep, f1]
        exact hcont
      have hcall2 := ih rest (f1 :: stack) hbody_le (by simp; omega) (hf_mem (some b0)) (k + 1)
        ans (by rwa [stackAssignment_cons_quant (Or.inl rfl) rfl])
      have hmid := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rest, f0 :: stack, some b0) (by
          simp only [rawStep, rawEvalStep, f0]
          exact hstate_len x.length (rawTokens ψ ++ rest) (f1 :: stack) none hbody_le
            (by simp; omega) (hf_mem (some b0)))
      have hm : M.runSteps O x ((oracleCallSteps ψ + (k + 1)) + 1)
          (encRawEvalState (rest, f0 :: stack, some b0)) = some ans := by
        rw [OracleSpaceMachine.runSteps_succ, hmid]
        simp only [rawStep, rawEvalStep, f0]
        exact hcall2
      have hcall1 := ih rest (f0 :: stack) hbody_le (by simp; omega) (hf_mem none) _ ans
        (by rwa [stackAssignment_cons_quant (Or.inl rfl) rfl])
      have hpush := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rawTokens (.ex v ψ) ++ rest, stack, none) (by
          simp only [rawStep, rawEvalStep, rawTokens_ex, List.cons_append]
          exact hstate_len x.length (rawTokens ψ ++ rest) (f0 :: stack) none hbody_le
            (by simp; omega) (hf_mem none))
      rw [show oracleCallSteps (.ex v ψ) + k =
          (oracleCallSteps ψ + ((oracleCallSteps ψ + (k + 1)) + 1)) + 1 by
        simp [oracleCallSteps]; omega]
      rw [OracleSpaceMachine.runSteps_succ, hpush]
      simp only [rawStep, rawEvalStep, rawTokens_ex, List.cons_append]
      exact hcall1
    | all v ψ ih =>
      intro rest stack hinp hstk_len hstk_mem k ans hcont
      have hinp' : (encList encRawTok ((7, [v]) :: (rawTokens ψ ++ rest))).length ≤ x.length := by
        rwa [rawTokens_all, List.cons_append] at hinp
      have hbody_le := (length_encList_rawTok_le_append_right [(7, [v])] _).trans hinp'
      have hrest_le := (length_encList_rawTok_le_append_right (rawTokens ψ) _).trans hbody_le
      have htok_le : (encRawTok (7, [v])).length ≤ x.length :=
        (length_encRawTok_le_of_mem List.mem_cons_self).trans hinp'
      let f0 : RawFrame := ((7, [v]), none, rawTokens ψ ++ rest)
      let b0 := evalOracleQBF O (Function.update (stackAssignment stack) v false) ψ
      let b1 := evalOracleQBF O (Function.update (stackAssignment stack) v true) ψ
      let f1 : RawFrame := ((7, [v]), some b0, rawTokens ψ ++ rest)
      have hlen_tot : (rawTokens (.all v ψ)).length = 1 + (rawTokens ψ).length := by
        simp [rawTokens_all]; omega
      have hf_mem (o : Option Bool) : ∀ g ∈ ((7, [v]), o, rawTokens ψ ++ rest) :: stack,
          (encRawTok g.1).length ≤ x.length ∧ (encList encRawTok g.2.2).length ≤ x.length := by
        intro g hg; rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨htok_le, hbody_le⟩
        · exact hstk_mem g hg
      have hret2 := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rest, f1 :: stack, some b1) (by
          simp only [rawStep, rawEvalStep, f1]
          exact hstate_len x.length rest stack _ hrest_le (by omega) hstk_mem)
      have hr2 : M.runSteps O x (k + 1) (encRawEvalState (rest, f1 :: stack, some b1)) =
          some ans := by
        rw [OracleSpaceMachine.runSteps_succ, hret2]
        simp only [rawStep, rawEvalStep, f1]
        exact hcont
      have hcall2 := ih rest (f1 :: stack) hbody_le (by simp; omega) (hf_mem (some b0)) (k + 1)
        ans (by rwa [stackAssignment_cons_quant (Or.inr rfl) rfl])
      have hmid := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rest, f0 :: stack, some b0) (by
          simp only [rawStep, rawEvalStep, f0]
          exact hstate_len x.length (rawTokens ψ ++ rest) (f1 :: stack) none hbody_le
            (by simp; omega) (hf_mem (some b0)))
      have hm : M.runSteps O x ((oracleCallSteps ψ + (k + 1)) + 1)
          (encRawEvalState (rest, f0 :: stack, some b0)) = some ans := by
        rw [OracleSpaceMachine.runSteps_succ, hmid]
        simp only [rawStep, rawEvalStep, f0]
        exact hcall2
      have hcall1 := ih rest (f0 :: stack) hbody_le (by simp; omega) (hf_mem none) _ ans
        (by rwa [stackAssignment_cons_quant (Or.inr rfl) rfl])
      have hpush := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (rawTokens (.all v ψ) ++ rest, stack, none) (by
          simp only [rawStep, rawEvalStep, rawTokens_all, List.cons_append]
          exact hstate_len x.length (rawTokens ψ ++ rest) (f0 :: stack) none hbody_le
            (by simp; omega) (hf_mem none))
      rw [show oracleCallSteps (.all v ψ) + k =
          (oracleCallSteps ψ + ((oracleCallSteps ψ + (k + 1)) + 1)) + 1 by
        simp [oracleCallSteps]; omega]
      rw [OracleSpaceMachine.runSteps_succ, hpush]
      simp only [rawStep, rawEvalStep, rawTokens_all, List.cons_append]
      exact hcall1
  -- Conclude `M.run O x = some (decide (x ∈ OracleTQBFBitLang O))`.
  have hrun_valid (φ : OracleQBF) :
      M.run O (encOracleQBF φ) = some (evalOracleQBF O (fun _ => false) φ) := by
    let x := encOracleQBF φ
    have hinit_eq : M.initMem x = encRawEvalState (rawTokens φ, [], none) := by
      have hv : isValidEncOracleQBF x = true := (isValidEncOracleQBF_iff x).mpr ⟨φ, rfl⟩
      simp only [M, mkStructured_initMem_eq, initSt, hv, ↓reduceIte]
      rw [show x = encList encRawTok (rawTokens φ) from (encList_rawTokens φ).symm,
        (Decoder.list decRawTok).decode_enc]
    have hhalt : M.runSteps O x 1
        (encRawEvalState ([], [], some (evalOracleQBF O (fun _ => false) φ))) =
        some (evalOracleQBF O (fun _ => false) φ) := by
      have hMstep := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x
        ([], [], some (evalOracleQBF O (fun _ => false) φ)) trivial
      simp only [OracleSpaceMachine.runSteps_zero, OracleSpaceMachine.runSteps_succ]
      rw [show M.step (x, encRawEvalState ([], [], some (evalOracleQBF O (fun _ => false) φ))) = _
        from hMstep]
      rfl
    have hx_eq : encList encRawTok (rawTokens φ) = x := encList_rawTokens φ
    have htok3 := length_rawTokens_mul_three_le (rawTokens φ)
    rw [hx_eq] at htok3
    have hrun1 := hcall x φ [] [] (by simp [hx_eq]) (by simp; omega)
      (by simp) 1 (evalOracleQBF O (fun _ => false) φ) hhalt
    simp only [List.append_nil] at hrun1
    rw [OracleSpaceMachine.run_eq, hinit_eq]
    refine M.runSteps_mono O x ?_ hrun1
    have hcs := oracleCallSteps_lt φ
    have hsp : x.length ≤ space x.length := by dsimp only [space]; nlinarith
    have hpow : 4 ^ (rawTokens φ).length ≤ 2 ^ (space x.length) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hmax : M.maxSteps x.length = 2 ^ (space x.length + 1) := rfl
    rw [hmax, pow_succ]
    omega
  refine ⟨M, ?_, ?_⟩
  · rintro x ⟨φ, hφ, rfl⟩
    rw [hrun_valid φ, hφ]
  · intro x hx
    by_cases hv : isValidEncOracleQBF x = true
    · obtain ⟨φ, rfl⟩ := (isValidEncOracleQBF_iff x).mp hv
      have hnot : evalOracleQBF O (fun _ => false) φ = false := by
        cases h : evalOracleQBF O (fun _ => false) φ
        · rfl
        · exact absurd ⟨φ, h, rfl⟩ hx
      rw [hrun_valid φ, hnot]
    · have hinit_eq : M.initMem x = encRawEvalState ([], [], some false) := by
        simp [M, mkStructured_initMem_eq, initSt, hv]
      have hMstep := mkStructured_step_eq encRawEvalState decRawEvalState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x ([], [], some false) trivial
      have h1 : M.runSteps O x 1 (encRawEvalState ([], [], some false)) = some false := by
        simp only [OracleSpaceMachine.runSteps_zero, OracleSpaceMachine.runSteps_succ]
        rw [show M.step (x, encRawEvalState ([], [], some false)) = _ from hMstep]
        rfl
      rw [OracleSpaceMachine.run_eq, hinit_eq]
      exact M.runSteps_mono O x (by
        have : 1 ≤ 2 ^ (M.space x.length + 1) := Nat.one_le_two_pow
        exact this) h1


end Papers.arxiv_2504_19470
