module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import Papers.arxiv_2507_13222.ConceptClass

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `NTIME(t(n), p(n))`-Enumerability of `C_{L,V}` (`claim:enumerable`)

Formalizes **Claim `claim:enumerable`** (`concept-class.tex:82-85, 125-134`): given a language
`L ∈ NTIME(t(n), p(n))` with verifier `V` and certificate length `ℓ(n) ≤ O(p(n))`, there is a
polynomial-time oracle algorithm with oracle `encLexLang V ℓ ∈ NTIME(t(n), p(n))` making at most
`ℓ(n) + 1` queries that recovers the lexicographically first witness `w*` and outputs a De Morgan
circuit `certCircuitCode` computing `Cert_z` (and likewise `UnifCert_z` when `nPref = 0`).

## Main definitions

* `encLexLang`: bitstring image `encPair encBits encBits '' LexLang V ℓ`.
* `lexSearchStep`, `lexSearchProg`: bit-by-bit prefix search oracle program recovering
  `lexFirstWitness V ℓ z` in `q + 1` queries to `encLexLang V ℓ`.

## Main results

* `encLexLang_mem_NTIMEWithCert`: `encLexLang V ℓ ∈ NTIMEWithCert encBits t p`.
* `interpret_lexSearchProg`: exact recovery of `lexFirstWitness V ℓ z` in `≤ q + 1` queries.
* `isOraclePPTOn_lexSearchProg`: strict oracle-PPT certificate for `lexSearchProg`.
* `claim_enumerable`: `IsNTIMEEnumerable t p (certConceptClass E V ℓ)` together with the explicit
  `≤ ℓ n + 1` oracle-query enumerator (`ComputableInPolyTimeWithOracleQueries`).
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Bitstring-encoded `Lex(V)` in `NTIME(t(n), p(n))` -/

/-- Bitstring-encoded image of `LexLang V ℓ` under `encPair encBits encBits`. -/
@[expose] def encLexLang (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ) : Set (List Bool) :=
  encPair encBits encBits '' LexLang V ℓ

private inductive FrameCheckState where
  | tag
  | bit
  | done
  deriving DecidableEq

private instance : Finite FrameCheckState :=
  Finite.of_injective
    (fun s : FrameCheckState => match s with | .tag => (0 : Fin 3) | .bit => 1 | .done => 2)
    (fun a b h => by cases a <;> cases b <;> simp_all)

private def frameCheckT : Transducer Bool FrameCheckState where
  q₀ := .tag
  step
    | .tag, true => (.bit, [])
    | .tag, false => (.done, [])
    | .bit, _ => (.tag, [])
    | .done, _ => (.done, [])
  final
    | .done => [true]
    | _ => [false]
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le q := by cases q <;> simp

private def hasCompleteFrame (w : List Bool) : Bool :=
  (frameCheckT.run .tag w).headD false

private theorem run_frameCheckT_done (w : List Bool) : frameCheckT.run .done w = [true] := by
  induction w with
  | nil => rfl
  | cons b bs ih => rw [Transducer.run_cons]; simpa [frameCheckT] using ih

private theorem run_frameCheckT_eq (w : List Bool) :
    frameCheckT.run .tag w = [hasCompleteFrame w] := by
  suffices ∀ s w, (frameCheckT.run s w).length = 1 by
    have hlen := this .tag w
    cases h : frameCheckT.run .tag w with
    | nil => simp [h] at hlen
    | cons b bs =>
      have hbs : bs = [] := List.length_eq_zero_iff.mp (by rw [h, List.length_cons] at hlen; omega)
      subst hbs
      simp [hasCompleteFrame, h]
  intro s w
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons b bs ih =>
    rw [Transducer.run_cons]
    have h0 : (frameCheckT.step s b).2 = [] := by cases s <;> cases b <;> rfl
    rw [h0, List.nil_append]
    exact ih _

private theorem hasCompleteFrame_iff_eq_frame_append (w : List Bool) :
    hasCompleteFrame w = true ↔ w = frame (unframe w) ++ dropFrame w := by
  have h1 : ∀ n w, w.length = n →
      (frameCheckT.run .tag w = [true] ↔ w = frame (unframe w) ++ dropFrame w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hw
      match w with
      | [] => simp [frameCheckT, unframe, dropFrame, frame]
      | false :: v =>
        rw [Transducer.run_cons]
        simp only [frameCheckT, List.nil_append]
        change frameCheckT.run .done v = [true] ↔ _
        rw [run_frameCheckT_done]
        simp [unframe, dropFrame, frame]
      | [true] =>
        rw [Transducer.run_cons, Transducer.run_nil]
        simp [frameCheckT, unframe, dropFrame, frame]
      | true :: b :: v =>
        rw [Transducer.run_cons, Transducer.run_cons]
        simp only [frameCheckT, List.nil_append, unframe, dropFrame, frame_cons, List.cons_append,
          List.cons.injEq, true_and]
        exact ih v.length (by simp at hw; omega) v rfl
  rw [← h1 w.length w rfl, run_frameCheckT_eq w]
  simp

private theorem computableInO_hasCompleteFrame :
    ComputableInO hasCompleteFrame encBits encBool (fun w => w.length) (fun w => w.length) :=
  ComputableInO.of_bounds
    (frameCheckT.computableInTimeAndSpace fun w => by
      rw [encBool_apply, encBits_apply]; exact (run_frameCheckT_eq w).symm) 12
    (fun w => by simp only [encBits_apply]; omega)
    (fun _ => Nat.zero_le _)
    (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)

/-- `encLexLang V ℓ ∈ NTIME(t(n), p(n))` under `encBits`, proved directly from `prop_lex`. -/
theorem encLexLang_mem_NTIMEWithCert {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (hV : IsBoundedCertVerifier encBits t p ℓ V L)
    (ht_mono : Monotone t) (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n) :
    encLexLang V ℓ ∈ NTIMEWithCert encBits t p := by
  obtain ⟨ℓL, VL, Tℓ, Sℓ, Tv, Sv, ct, cp, hℓL, hVL_inO, hℓL_le, htimeL, hspecL⟩ :=
    prop_lex hV ht_mono hp_ge hpt
  let Venc : List Bool × List Bool → Bool := fun q =>
    if hasCompleteFrame q.1 then VL ((unframe q.1, dropFrame q.1), q.2) else false
  let decodePair : List Bool → List Bool × List Bool := fun u => (unframe u, dropFrame u)
  have hdec_inO : ComputableInO decodePair encBits (encPair encBits encBits)
      (fun u => u.length) (fun u => u.length) := by
    have hu : ComputableInO unframe encBits encBits (fun u => u.length) (fun u => u.length) :=
      (ComputableInDegree.of_unframe (encIn := encBits) (encMid := encBits) fun _ => rfl).inO_one
    have hd : ComputableInO dropFrame encBits encBits (fun u => u.length) (fun u => u.length) :=
      (ComputableInDegree.of_dropFrame (encIn := encBits) (encMid := encBits) fun _ => rfl).inO_one
    exact (hu.prod hd).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hcheck_inO : ComputableInO (fun q : List Bool × List Bool => hasCompleteFrame q.1)
      (encPair encBits encBits) encBool
      (fun q => (encPair encBits encBits q).length)
      (fun q => (encPair encBits encBits q).length) :=
    computableInO_hasCompleteFrame.comp_linear (ComputableInO.fst encBits encBits)
  have hVL_comp : ComputableInO
      (fun q : List Bool × List Bool => VL ((unframe q.1, dropFrame q.1), q.2))
      (encPair encBits encBits) encBool
      (fun q => 2 * (encPair encBits encBits q).length + Tv ((unframe q.1, dropFrame q.1), q.2))
      (fun q => 2 * (encPair encBits encBits q).length + Sv ((unframe q.1, dropFrame q.1), q.2)) :=
    by
    have harg : ComputableInO (fun q : List Bool × List Bool => (decodePair q.1, q.2))
        (encPair encBits encBits) (encPair (encPair encBits encBits) encBits)
        (fun q => 2 * (encPair encBits encBits q).length)
        (fun q => 2 * (encPair encBits encBits q).length) :=
      ((hdec_inO.comp_linear (ComputableInO.fst encBits encBits)).prod
        (ComputableInO.snd encBits encBits)).mono 1 (fun _ => by omega) (fun _ => by omega)
    exact (hVL_inO.comp harg).mono 1
      (fun _ => by simp only [decodePair]; omega)
      (fun _ => by simp only [decodePair]; omega)
  have hVenc_inO : ComputableInO Venc (encPair encBits encBits) encBool
      (fun q => 4 * (encPair encBits encBits q).length +
        if hasCompleteFrame q.1 then Tv ((unframe q.1, dropFrame q.1), q.2) else 0)
      (fun q => 4 * (encPair encBits encBits q).length +
        if hasCompleteFrame q.1 then Sv ((unframe q.1, dropFrame q.1), q.2) else 0) := by
    refine (hcheck_inO.ite hVL_comp
      (ComputableInO.const (encIn := encPair encBits encBits) (encMid := encBool) false)).mono 2
      (fun q => by split_ifs <;> omega) (fun q => by split_ifs <;> omega)
  have htail_inO : ComputableInO List.tail encBits encBits
      (fun u => u.length) (fun u => u.length) :=
    ((ComputableInDegree.bitsReverse.inO_one.comp_linear
      (ComputableInDegree.bitsDropLast.inO_one.comp_linear
        ComputableInDegree.bitsReverse.inO_one))).of_enc_eq fun u => by
      cases u with
      | nil => rfl
      | cons b bs =>
        simp only [Function.comp_apply, encBits_apply, List.reverse_cons, List.dropLast_concat,
          List.reverse_reverse, List.tail_cons]
  have hpair_tail : ComputableInO (fun u : List Bool => (([], u.tail) : List Bool × List Bool))
      encBits (encPair encBits encBits) (fun u => u.length) (fun u => u.length) :=
    ((ComputableInO.const (encIn := encBits) (encMid := encBits) []).prod htail_inO).mono 2
      (fun _ => by simp only [encBits_apply]; omega) (fun _ => by simp only [encBits_apply]; omega)
  have hisEmpty : ComputableInO (fun u : List Bool => u.isEmpty) encBits encBool
      (fun u => u.length) (fun u => u.length) :=
    (ComputableInDegree.of_isEmpty (encIn := encBits) (f := List.isEmpty) fun u => by
      cases u <;> simp).inO_one
  have hℓ_enc : ComputableInO (fun u : List Bool => ℓL (encBits u).length) encBits encUnary
      (fun u => u.length + if u.isEmpty then u.length else u.length + Tℓ ([], u.tail))
      (fun u => u.length + if u.isEmpty then u.length else u.length + Sℓ ([], u.tail)) :=
    (hisEmpty.ite (ComputableInO.const (encIn := encBits) (encMid := encUnary) (ℓL 0))
      (hℓL.comp hpair_tail)).of_enc_eq fun u => by
        cases u with
        | nil => simp
        | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
            length_encPair, encBits_apply, List.length_nil, List.tail_cons, List.length_cons]
          congr 1; congr 1; omega
  refine ⟨ℓL, Venc, _, _, _, _, 2 * ct + 4 * cp + 16, cp, hℓ_enc, hVenc_inO, hℓL_le,
    fun u w hw => ?_, fun u => ?_⟩
  · have hN_le_t : u.length ≤ t u.length := (hp_ge u.length).trans (hpt u.length)
    have hℓ_le_t : ℓL u.length ≤ cp * t u.length + cp := by
      have h1 := hℓL_le u.length
      have h2 := hpt u.length
      nlinarith
    have hpair_len : (encPair encBits encBits (u, w)).length = 2 * u.length + 1 + ℓL u.length := by
      simp only [length_encPair, encBits_apply, hw]
    have hTℓ_tail : (if u.isEmpty then u.length else u.length + Tℓ ([], u.tail)) ≤
        u.length + ct * t u.length + ct := by
      cases u with
      | nil => simp
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          List.length_cons]
        have hlen_p : (encPair encBits encBits ([], bs)).length = bs.length + 1 := by
          simp only [length_encPair, encBits_apply, List.length_nil]; omega
        have h0 := htimeL ([], bs) (List.replicate (ℓL (bs.length + 1)) false)
          (by rw [List.length_replicate, hlen_p])
        rw [hlen_p] at h0
        omega
    have hTv_u : (if hasCompleteFrame u then Tv ((unframe u, dropFrame u), w) else 0) ≤
        ct * t u.length + ct := by
      split_ifs with hf
      · have heq := (hasCompleteFrame_iff_eq_frame_append u).mp hf
        have hlen_p : (encPair encBits encBits (unframe u, dropFrame u)).length = u.length := by
          simp only [encPair_apply, encBits_apply, ← heq]
        have h0 := htimeL (unframe u, dropFrame u) w (by rw [hlen_p]; exact hw)
        rw [hlen_p] at h0
        omega
      · exact Nat.zero_le _
    rw [encBits_apply, hpair_len]
    nlinarith
  · simp only [encLexLang, Set.mem_image, Venc, encBits_apply]
    constructor
    · rintro ⟨⟨z, y⟩, hmem, rfl⟩
      have hfr : hasCompleteFrame (frame z ++ y) = true :=
        (hasCompleteFrame_iff_eq_frame_append _).mpr (by
          simp only [unframe_frame_append, dropFrame_frame_append])
      obtain ⟨w, hw, hVLw⟩ := (hspecL (z, y)).mp hmem
      refine ⟨w, hw, ?_⟩
      simp only [encPair_apply, encBits_apply, hfr, ↓reduceIte, unframe_frame_append,
        dropFrame_frame_append, hVLw]
    · rintro ⟨w, hw, hVenc⟩
      by_cases hf : hasCompleteFrame u = true
      · simp only [hf, ↓reduceIte] at hVenc
        have heq := (hasCompleteFrame_iff_eq_frame_append u).mp hf
        have hlen_p : (encPair encBits encBits (unframe u, dropFrame u)).length = u.length := by
          simp only [encPair_apply, encBits_apply, ← heq]
        refine ⟨(unframe u, dropFrame u), (hspecL _).mpr ⟨w, hlen_p.symm ▸ hw, hVenc⟩, ?_⟩
        simp only [encPair_apply, encBits_apply, ← heq]
      · simp [hf] at hVenc

/-! ### 2. Bit-by-bit lexicographic prefix search via `encLexLang` -/

/-- One round of bit-by-bit prefix search for the lexicographically first `q`-bit witness of `z`. -/
@[expose] def lexSearchStep (z : List Bool) (q : ℕ) (pref : List Bool) :
    WordQueryComp Unit (List Bool) :=
  (fun b => pref ++ [!b]) <$>
    queryBit (encPair encBits encBits
      (z, pref ++ [false] ++ List.replicate (q - pref.length - 1) true))

/-- Total deterministic oracle program finding `lexFirstWitness V ℓ z` in `q + 1` queries to
`encLexLang V ℓ`. -/
@[expose] def lexSearchProg (z : List Bool) (q : ℕ) : WordQueryComp Unit (Option (List Bool)) :=
  queryBit (encPair encBits encBits (z, List.replicate q true)) >>= fun hasW =>
    if hasW then some <$> OracleComp.iterate q (lexSearchStep z q) []
    else pure none

private theorem lexLe_replicate_true (w : List Bool) :
    lexLe w (List.replicate w.length true) = true := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, List.replicate_succ]
    cases b
    · rfl
    · simpa [lexLe_cons_cons] using ih

private theorem lexLe_append_prefix {p u v : List Bool} :
    lexLe (p ++ u) (p ++ v) = lexLe u v := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [lexLe_cons_cons, ih]

/-- Against `encLexLang V ℓ`, `lexSearchProg z (ℓ z.length)` returns `lexFirstWitness V ℓ z` and
makes at most `ℓ z.length + 1` oracle queries. -/
theorem interpret_lexSearchProg (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ) (z : List Bool) :
    OracleComp.interpret (m := Id) (languageOracle (encLexLang V ℓ))
        (lexSearchProg z (ℓ z.length)) = lexFirstWitness V ℓ z ∧
      (OracleComp.queriesWith (languageOracle (encLexLang V ℓ))
        (lexSearchProg z (ℓ z.length))).length ≤ ℓ z.length + 1 := by
  classical
  set q := ℓ z.length
  set A := encLexLang V ℓ
  have hmem_iff (u : List Bool) :
      encPair encBits encBits (z, u) ∈ A ↔ (z, u) ∈ LexLang V ℓ := by
    simp only [A, encLexLang, Set.mem_image, (encPair encBits encBits).injective.eq_iff,
      exists_eq_right]
  have hhas_iff : (encPair encBits encBits (z, List.replicate q true) ∈ A) ↔
      (lexFirstWitness V ℓ z).isSome := by
    rw [hmem_iff, lexFirstWitness_isSome_iff, mem_LexLang_iff]
    simp only [List.length_replicate]
    constructor
    · rintro ⟨-, w, hw, hVw, -⟩; exact ⟨w, hw, hVw⟩
    · rintro ⟨w, hw, hVw⟩
      exact ⟨rfl, w, hw, hVw, by simpa only [q, hw] using lexLe_replicate_true w⟩
  have hq0 : OracleComp.interpret (m := Id) (languageOracle A)
      (queryBit (encPair encBits encBits (z, List.replicate q true))) =
      (lexFirstWitness V ℓ z).isSome := by
    rw [interpret_queryBit]
    exact decide_eq_decide.mpr hhas_iff
  have hq_step : ∀ pref,
      (OracleComp.queriesWith (languageOracle A) (lexSearchStep z q pref)).length ≤ 1 := by
    intro pref
    simp [lexSearchStep, OracleComp.queriesWith_map, queriesWith_queryBit]
  have hq_len : (OracleComp.queriesWith (languageOracle A) (lexSearchProg z q)).length ≤ q + 1 := by
    rw [lexSearchProg, OracleComp.queriesWith_bind, List.length_append, queriesWith_queryBit,
      List.length_singleton, hq0]
    cases (lexFirstWitness V ℓ z).isSome
    · simp
    · simp only [↓reduceIte, OracleComp.queriesWith_map]
      have hiter := OracleComp.length_queriesWith_iterate_le (languageOracle A) hq_step q []
      omega
  refine ⟨?_, hq_len⟩
  rw [lexSearchProg, OracleComp.interpret_bind, hq0]
  cases hw_opt : lexFirstWitness V ℓ z with
  | none =>
    simp only [Option.isSome_none]
    change OracleComp.interpret (m := Id) (languageOracle A) (pure none) = none
    rw [OracleComp.interpret_pure]
    rfl
  | some wStar =>
    simp only [Option.isSome_some]
    change OracleComp.interpret (m := Id) (languageOracle A)
      (some <$> OracleComp.iterate q (lexSearchStep z q) []) = some wStar
    rw [OracleComp.interpret_map]
    change some (OracleComp.interpret (m := Id) (languageOracle A)
      (OracleComp.iterate q (lexSearchStep z q) [])) = some wStar
    congr 1
    obtain ⟨hw_len, hVw, hmin⟩ := lexFirstWitness_eq_some_iff.mp hw_opt
    have hiter : ∀ j ≤ q,
        OracleComp.interpret (m := Id) (languageOracle A)
          (OracleComp.iterate j (lexSearchStep z q) []) = wStar.take j := by
      intro j hj
      induction j with
      | zero =>
        rw [OracleComp.iterate, OracleComp.interpret_pure]
        rfl
      | succ j ih =>
        rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
          ← OracleComp.interpret_id_iterate, ih (by omega)]
        rw [lexSearchStep, OracleComp.interpret_map, interpret_queryBit]
        have hplen : (wStar.take j).length = j := by rw [List.length_take]; omega
        set u := wStar.take j ++ [false] ++ List.replicate (q - (wStar.take j).length - 1) true
        have hu_len : u.length = q := by
          simp only [u, List.length_append, hplen, List.length_singleton, List.length_replicate]
          omega
        have hw_split : wStar = wStar.take j ++ [wStar[j]'(by omega)] ++ wStar.drop (j + 1) := by
          have h1 := (List.take_append_drop j wStar).symm
          have h2 : wStar.drop j = wStar[j]'(by omega) :: wStar.drop (j + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [h2] at h1
          simpa only [List.append_assoc, List.singleton_append] using h1
        have htake_succ : wStar.take (j + 1) = wStar.take j ++ [wStar[j]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
        rw [htake_succ]
        change wStar.take j ++ [!decide (encPair encBits encBits (z, u) ∈ A)] =
          wStar.take j ++ [wStar[j]'(by omega)]
        congr 1; congr 1
        cases hbj : wStar[j]'(by omega) with
        | false =>
          have hmem_u : encPair encBits encBits (z, u) ∈ A := by
            rw [hmem_iff]
            refine ⟨hu_len, wStar, hw_len, hVw, ?_⟩
            conv_lhs => rw [hw_split, hbj]
            dsimp only [u]
            rw [List.append_assoc, List.append_assoc, lexLe_append_prefix, lexLe_append_prefix]
            have hdrop_len : (wStar.drop (j + 1)).length = q - (wStar.take j).length - 1 := by
              rw [List.length_drop, hw_len, hplen]; omega
            rw [← hdrop_len]
            exact lexLe_replicate_true _
          rw [decide_eq_true hmem_u]; rfl
        | true =>
          have hnot_u : encPair encBits encBits (z, u) ∉ A := by
            rw [hmem_iff]
            rintro ⟨-, w, hw', hVw', hlex_wu⟩
            have hrank_le : lexRank wStar ≤ lexRank w := hmin w hw' hVw'
            have hrank_wu : lexRank w ≤ lexRank u :=
              (lexLe_eq_true_iff_lexRank_le (hw'.trans hu_len.symm)).mp hlex_wu
            have hlex_su : lexLe wStar u = true :=
              (lexLe_eq_true_iff_lexRank_le (hw_len.trans hu_len.symm)).mpr
                (hrank_le.trans hrank_wu)
            conv_lhs at hlex_su => rw [hw_split, hbj]
            dsimp only [u] at hlex_su
            rw [List.append_assoc, List.append_assoc, lexLe_append_prefix] at hlex_su
            simp [lexLe_cons_cons] at hlex_su
          rw [decide_eq_false hnot_u]; rfl
    have hq_eq : OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate q (lexSearchStep z q) []) = wStar.take wStar.length := by
      simpa only [q, hw_len] using hiter q le_rfl
    rwa [List.take_length] at hq_eq

/-- `lexSearchProg` is strict oracle PPT in `(z, q)` with `q` in unary. -/
theorem isOraclePPTOn_lexSearchProg {α : Type} {encIn : α ↪ List Bool}
    {zFn : α → List Bool} {qFn : α → ℕ}
    (hz : ComputableInPolyTime zFn encIn encBits)
    (hq : ComputableInPolyTime qFn encIn encUnary) :
    IsOraclePPTOn encIn (encOption encBits)
      (fun a => OracleComp.interpret ProbOracleComp.query (lexSearchProg (zFn a) (qFn a))) := by
  have hrep_true : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    (ComputableInPolyTime.of_eq (f := fun n : ℕ => List.replicate n true)
      (encIn := encUnary) (encOut := encBits) fun _ => rfl)
  let EStep := encPair encIn encBits
  have hstep_ppt : IsOraclePPTOn EStep encBits
      (fun p => OracleComp.interpret ProbOracleComp.query
        (lexSearchStep (zFn p.1) (qFn p.1) p.2)) := by
    have hreq : ComputableInPolyTime
        (fun p : α × List Bool =>
          encPair encBits encBits
            (zFn p.1, p.2 ++ [false] ++ List.replicate (qFn p.1 - p.2.length - 1) true))
        EStep encBits := by
      have hf := ComputableInPolyTime.fst encIn encBits
      have hs := ComputableInPolyTime.snd encIn encBits
      have hz1 := hz.comp hf
      have hq1 := hq.comp hf
      have hplen := (ComputableInPolyTime.encoding_length encBits).comp hs
      have hcnt : ComputableInPolyTime (fun p : α × List Bool => qFn p.1 - p.2.length - 1)
          EStep encUnary :=
        ComputableInPolyTime.unary_sub.comp
          ((ComputableInPolyTime.unary_sub.comp (hq1.prod hplen)).prod
            (ComputableInPolyTime.const 1))
      have hword : ComputableInPolyTime
          (fun p : α × List Bool =>
            p.2 ++ [false] ++ List.replicate (qFn p.1 - p.2.length - 1) true)
          EStep encBits :=
        ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend hs (ComputableInPolyTime.const [false]))
          (hrep_true.comp hcnt)
      exact (ComputableInPolyTime.of_eq (f := encPair encBits encBits)
        (encIn := encPair encBits encBits) (encOut := encBits) fun _ => rfl).comp
        (hz1.prod hword)
    have hqbit := isOraclePPTOn_queryBit hreq
    have hpost : ComputableInPolyTime (fun q : (α × List Bool) × Bool => q.1.2 ++ [!q.2])
        (encPair EStep encBool) encBits := by
      have hpref := (ComputableInPolyTime.snd encIn encBits).comp
        (ComputableInPolyTime.fst EStep encBool)
      have hbit := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
        fun b : Bool => [!b]).comp (ComputableInPolyTime.snd EStep encBool)
      exact ComputableInPolyTime.bitsAppend hpref hbit
    simpa only [lexSearchStep, OracleComp.interpret_map] using hqbit.map_with hpost
  let iterRun := fun a =>
    OracleComp.interpret ProbOracleComp.query
      (OracleComp.iterate (spec := fun _ : Unit × List Bool => List Bool)
        (qFn a) (lexSearchStep (zFn a) (qFn a)) [])
  have hiter_ppt : IsOraclePPTOn encIn encBits iterRun := by
    have hpres : ∀ a i pref, i < qFn a → pref.length = i →
        ∀ next ∈ OracleComp.support
          (OracleComp.interpret ProbOracleComp.query (lexSearchStep (zFn a) (qFn a) pref)),
          next.length = i + 1 := by
      intro a i pref _ hlen next hnext
      rw [lexSearchStep, OracleComp.interpret_map] at hnext
      obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp [hlen]
    have hsz : ∀ a i pref, i ≤ qFn a → pref.length = i → (encBits pref).length ≤ qFn a := by
      intro a i pref hi hlen
      simp only [encBits_apply, hlen]; exact hi
    have hpoly_q : PolyBounded (fun a => (encIn a).length) qFn := by
      obtain ⟨d, e, hdeg⟩ := hq.exists_degree
      obtain ⟨c, hc⟩ := hdeg.2
      exact ⟨fun m => c * (m + 1) ^ e, by fun_prop, fun a => by simpa [encUnary_apply] using hc a⟩
    simpa only [iterRun, OracleComp.interpret_iterate] using
      (IsOraclePPTOn.iterateWith_spec
        (step := fun a pref =>
          OracleComp.interpret ProbOracleComp.query (lexSearchStep (zFn a) (qFn a) pref))
        hq (ComputableInPolyTime.const []) hstep_ppt
        (fun _ i pref => pref.length = i) (fun _ => rfl) hpres
        (size := qFn) hpoly_q hsz).1
  have hfirst_req : ComputableInPolyTime
      (fun a => encPair encBits encBits (zFn a, List.replicate (qFn a) true)) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encPair encBits encBits)
      (encIn := encPair encBits encBits) (encOut := encBits) fun _ => rfl).comp
      (hz.prod (hrep_true.comp hq))
  have hfirst := isOraclePPTOn_queryBit hfirst_req
  let contFn := fun a (b : Bool) =>
    if b then some <$> iterRun a else pure none
  have hcont : IsOraclePPTOn (encPair encIn encBool) (encOption encBits)
      (fun p => contFn p.1 p.2) := by
    have htrue := (hiter_ppt.preprocess (ComputableInPolyTime.fst encIn encBool)).map
      (ComputableInDegree.optionSome (enc₁ := encBits)
        (enc := encOption encBits)).computableInPolyTime
    exact IsOraclePPTOn.ite (ComputableInPolyTime.snd encIn encBool) htrue
      (ComputableInPolyTime.const (encIn := encPair encIn encBool)
        (encOut := encOption encBits) (none : Option (List Bool))).isOraclePPTOn
  have hbind := hfirst.bind_with hcont
  simpa only [lexSearchProg, contFn, iterRun, OracleComp.interpret_bind, OracleComp.interpret_map,
    OracleComp.interpret_pure, Function.comp_apply, apply_ite] using hbind

/-! ### 3. General oracle-enumerator and `claim:enumerable` -/

/-- Helper: `Nat.size` is computable in polynomial time from unary to unary. -/
theorem computableInPolyTime_natSize :
    ComputableInPolyTime Nat.size encUnary encUnary :=
  ((ComputableInPolyTime.encoding_length encNat).comp
    ComputableInPolyTime.unary_to_binary).of_enc_eq fun n => by
      simp only [Function.comp_apply, encUnary_apply, encNat_apply, Nat.size_eq_bits_len]

/-- Helper: `fun m => 2 ^ Nat.size m` is computable in polynomial time from unary to unary. -/
theorem computableInPolyTime_twoPowSize :
    ComputableInPolyTime (fun m : ℕ => 2 ^ Nat.size m) encUnary encUnary := by
  have hcap : ComputableInPolyTime (fun m : ℕ => cappedTwoPow (2 * m + 1) (Nat.size m))
      encUnary encUnary :=
    computableInPolyTime_cappedTwoPow.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 2).prod ComputableInPolyTime.id')).prod
          (ComputableInPolyTime.const 1))).prod computableInPolyTime_natSize)
  refine hcap.of_enc_eq fun m => ?_
  congr 1
  rw [cappedTwoPow_eq_min]
  have hle : 2 ^ Nat.size m ≤ 2 * m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp
    · have hsz : 0 < Nat.size m := Nat.size_pos.mpr hpos
      have hlo : 2 ^ (Nat.size m - 1) ≤ m := Nat.lt_size.mp (by omega)
      have hpow : 2 ^ Nat.size m = 2 * 2 ^ (Nat.size m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hsz]
      omega
  exact (Nat.min_eq_right hle).symm

/-- Explicit oracle program outputting a `CircuitCode` computing `Cert_z` (when `usePref = true`)
or `UnifCert_z` (when `usePref = false`) using at most `q + 1` queries to `encLexLang V ℓ`. -/
@[expose] def certEnumProg (E : EfficientBinaryECC) (usePref : Bool)
    (ℓ_of : ℕ × ℕ → ℕ) (inp : (ℕ × ℕ) × List Bool) : WordQueryComp Unit CircuitCode :=
  let n := inp.1.1
  let q := ℓ_of inp.1
  let kIdx := Nat.size (E.rateConst * q)
  let powK := 2 ^ kIdx
  let d := n + kIdx
  let z := inp.2.take n
  (fun wOpt =>
    match wOpt with
    | none => constFalseCircuitCode d
    | some w => certCircuitCode d (if usePref then n else 0) powK (if usePref then z else [])
        (E.enc w)) <$> lexSearchProg z q

theorem certEnumProg_false (E : EfficientBinaryECC) (ℓ_of : ℕ × ℕ → ℕ)
    (inp : (ℕ × ℕ) × List Bool) :
    certEnumProg E false ℓ_of inp =
      (fun wOpt =>
        match wOpt with
        | none => constFalseCircuitCode (inp.1.1 + Nat.size (E.rateConst * ℓ_of inp.1))
        | some w => certCircuitCode (inp.1.1 + Nat.size (E.rateConst * ℓ_of inp.1)) 0
            (2 ^ Nat.size (E.rateConst * ℓ_of inp.1)) [] (E.enc w)) <$>
        lexSearchProg (inp.2.take inp.1.1) (ℓ_of inp.1) := by
  simp only [certEnumProg, Bool.false_eq_true, ↓reduceIte]

/-- **Claim `claim:enumerable`** (`concept-class.tex:82-85`): for any `L ∈ NTIME(t(n), p(n))` with
verifier `V`, certificate length `ℓ(n)` computable in polynomial time from `(n, p(n))` in unary,
and monotone growth functions `n ≤ p(n) ≤ t(n)`:
1. There is a polynomial-time oracle algorithm with oracle `O = encLexLang V ℓ ∈ NTIME(t(n), p(n))`
   that, given `((n, p n), s)` with `|s| = p n`, makes at most `ℓ n + 1` queries to `O` and outputs
   a `CircuitCode` of size `O(n + E.rateConst * ℓ n)` computing `Cert_{s.take n}`.
2. In particular, `C_{L,V}` is `NTIME(t(n), p(n))`-enumerable (`IsNTIMEEnumerable t p`). -/
theorem claim_enumerable {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool} {L : Set (List Bool)}
    (E : EfficientBinaryECC) (hV : IsBoundedCertVerifier encBits t p ℓ V L)
    (ht_mono : Monotone t) (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n)
    (ℓ_of : ℕ × ℕ → ℕ) (hℓ_of_pt : ComputableInPolyTime ℓ_of (encPair encUnary encUnary) encUnary)
    (hℓ_of_eq : ∀ n, ℓ_of (n, p n) = ℓ n) :
    ∃ (O : Set (List Bool)) (enum : (ℕ × ℕ) × List Bool → CircuitCode),
      O ∈ NTIMEWithCert encBits t p ∧
      (∃ prog : (ℕ × ℕ) × List Bool → WordQueryComp Unit CircuitCode,
        IsOraclePPTOn (encPair (encPair encUnary encUnary) encBits) Boolean.encCode
          (fun a => OracleComp.interpret ProbOracleComp.query (prog a)) ∧
        (∀ a, OracleComp.interpret (m := Id) (languageOracle O) (prog a) = enum a) ∧
        (∀ n s, (OracleComp.queriesWith (languageOracle O) (prog ((n, p n), s))).length ≤
          ℓ n + 1)) ∧
      (∀ n s, s.length = p n →
        circuitConcept (certDim E ℓ n) (enum ((n, p n), s)) ∈ certConceptClass E V ℓ n) ∧
      (∀ n, ∀ f ∈ certConceptClass E V ℓ n, ∃ s : List Bool, s.length = p n ∧
        circuitConcept (certDim E ℓ n) (enum ((n, p n), s)) = f) ∧
      IsNTIMEEnumerable t p (certConceptClass E V ℓ) := by
  let O := encLexLang V ℓ
  have hO_mem : O ∈ NTIMEWithCert encBits t p := encLexLang_mem_NTIMEWithCert hV ht_mono hp_ge hpt
  let prog := certEnumProg E true ℓ_of
  let enum (a : (ℕ × ℕ) × List Bool) : CircuitCode :=
    OracleComp.interpret (m := Id) (languageOracle O) (prog a)
  let EIn := encPair (encPair encUnary encUnary) encBits
  have hn : ComputableInPolyTime (fun a : (ℕ × ℕ) × List Bool => a.1.1) EIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hq : ComputableInPolyTime (fun a : (ℕ × ℕ) × List Bool => ℓ_of a.1) EIn encUnary :=
    hℓ_of_pt.comp (ComputableInPolyTime.fst _ _)
  have hs : ComputableInPolyTime (fun a : (ℕ × ℕ) × List Bool => a.2) EIn encBits :=
    ComputableInPolyTime.snd _ _
  have hz : ComputableInPolyTime (fun a : (ℕ × ℕ) × List Bool => a.2.take a.1.1) EIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hs hn
  have hsearch := isOraclePPTOn_lexSearchProg hz hq
  have hpost : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × Option (List Bool) =>
        let n := q.1.1.1
        let r := E.rateConst * ℓ_of q.1.1
        let d := n + Nat.size r
        match q.2 with
        | none => constFalseCircuitCode d
        | some w => certCircuitCode d n (2 ^ Nat.size r) (q.1.2.take n) (E.enc w))
      (encPair EIn (encOption encBits)) Boolean.encCode := by
    let E2 := encPair EIn (encOption encBits)
    have hf := ComputableInPolyTime.fst EIn (encOption encBits)
    have hopt := ComputableInPolyTime.snd EIn (encOption encBits)
    have hn2 := hn.comp hf
    have hq2 := hq.comp hf
    have hz2 := hz.comp hf
    have hr2 : ComputableInPolyTime (fun q => E.rateConst * ℓ_of q.1.1) E2 encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const E.rateConst).prod hq2)
    have hk2 : ComputableInPolyTime (fun q => Nat.size (E.rateConst * ℓ_of q.1.1)) E2 encUnary :=
      computableInPolyTime_natSize.comp hr2
    have hpow2 : ComputableInPolyTime
        (fun q => 2 ^ Nat.size (E.rateConst * ℓ_of q.1.1)) E2 encUnary :=
      computableInPolyTime_twoPowSize.comp hr2
    have hd2 : ComputableInPolyTime
        (fun q => q.1.1.1 + Nat.size (E.rateConst * ℓ_of q.1.1)) E2 encUnary :=
      ComputableInPolyTime.unary_add.comp (hn2.prod hk2)
    have hsome_flag : ComputableInPolyTime (fun q => q.2.isSome) E2 encBool :=
      (ComputableInDegree.isSome encBits).computableInPolyTime.comp hopt
    have hfalse_code : ComputableInPolyTime
        (fun q => constFalseCircuitCode (q.1.1.1 + Nat.size (E.rateConst * ℓ_of q.1.1)))
        E2 Boolean.encCode :=
      computableInPolyTime_constFalseCircuitCode.comp hd2
    have hw2 : ComputableInPolyTime (fun q => q.2.getD []) E2 encBits :=
      (ComputableInDegree.optionGetD encBits []).computableInPolyTime.comp hopt
    have hcw2 : ComputableInPolyTime (fun q => E.enc (q.2.getD [])) E2 encBits :=
      E.enc_poly.comp hw2
    have htrue_code := computableInPolyTime_certCircuitCode.comp
      (((hd2.prod hn2).prod hpow2).prod (hz2.prod hcw2))
    exact (ComputableInPolyTime.ite hsome_flag htrue_code hfalse_code).of_enc_eq fun q => by
      congr 1
      cases hq2 : q.2 with
      | none => simp
      | some w => simp [hq2]
  have hppt : IsOraclePPTOn EIn Boolean.encCode
      (fun a => OracleComp.interpret ProbOracleComp.query (prog a)) := by
    simpa only [prog, certEnumProg, ↓reduceIte, OracleComp.interpret_map] using
      hsearch.map_with hpost
  have hqueries : ∀ n s,
      (OracleComp.queriesWith (languageOracle O) (prog ((n, p n), s))).length ≤ ℓ n + 1 := by
    intro n s
    simp only [prog, certEnumProg, OracleComp.queriesWith_map, hℓ_of_eq n]
    have hstep_le : ∀ pref,
        (OracleComp.queriesWith (languageOracle O)
          (lexSearchStep (s.take n) (ℓ n) pref)).length ≤ 1 := fun pref => by
      simp [lexSearchStep, OracleComp.queriesWith_map, queriesWith_queryBit]
    rw [lexSearchProg, OracleComp.queriesWith_bind, List.length_append, queriesWith_queryBit,
      List.length_singleton]
    split_ifs
    · rw [OracleComp.queriesWith_map]
      have := OracleComp.length_queriesWith_iterate_le (languageOracle O) hstep_le (ℓ n) []
      omega
    · simp
  have heval_eq : ∀ n (s : List Bool), s.length = p n →
      circuitConcept (certDim E ℓ n) (enum ((n, p n), s)) =
        certConcept E V ℓ n (BitString.ofList n (s.take n)) := by
    intro n s hs_len
    have hz_len : (s.take n).length = n := by
      rw [List.length_take, hs_len]; exact min_eq_left (hp_ge n)
    have hof_z : List.ofFn (BitString.ofList n (s.take n)) = s.take n := by
      rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hz_len.ge,
        List.take_of_length_le hz_len.le]
    have hsearch_eq := (interpret_lexSearchProg V ℓ (s.take n)).1
    rw [hz_len] at hsearch_eq
    have henum_eq : enum ((n, p n), s) =
        match lexFirstWitness V ℓ (s.take n) with
        | none => constFalseCircuitCode (certDim E ℓ n)
        | some w => certCircuitCode (certDim E ℓ n) n (2 ^ idxBits E ℓ n) (s.take n) (E.enc w) := by
      simp only [enum, prog, certEnumProg, ↓reduceIte, OracleComp.interpret_map, hℓ_of_eq n]
      change (match OracleComp.interpret (m := Id) (languageOracle O)
          (lexSearchProg (s.take n) (ℓ n)) with
        | none => constFalseCircuitCode (certDim E ℓ n)
        | some w => certCircuitCode (certDim E ℓ n) n (2 ^ idxBits E ℓ n) (s.take n) (E.enc w)) = _
      rw [hsearch_eq]
      rfl
    rw [henum_eq]
    funext x
    rw [certConcept_eq_match, hof_z]
    cases hw : lexFirstWitness V ℓ (s.take n) with
    | none => rw [circuitConcept_constFalse]
    | some w =>
      rw [circuitConcept_certCircuitCode (certDim E ℓ n) n (idxBits E ℓ n) (s.take n) (E.enc w)
        le_rfl hz_len x]
      have hdrop_take : ((List.ofFn x).drop n).take (idxBits E ℓ n) = (List.ofFn x).drop n := by
        apply List.take_of_length_le
        rw [List.length_drop, List.length_ofFn, certDim_eq_add]; omega
      rw [hdrop_take]
      rfl
  have hsound : ∀ n s, s.length = p n →
      circuitConcept (certDim E ℓ n) (enum ((n, p n), s)) ∈ certConceptClass E V ℓ n := by
    intro n s hs_len
    rw [heval_eq n s hs_len]
    exact ⟨BitString.ofList n (s.take n), rfl⟩
  have hsurj : ∀ n, ∀ f ∈ certConceptClass E V ℓ n, ∃ s : List Bool, s.length = p n ∧
      circuitConcept (certDim E ℓ n) (enum ((n, p n), s)) = f := by
    rintro n f ⟨z, rfl⟩
    refine ⟨List.ofFn z ++ List.replicate (p n - n) false, by simp [hp_ge n], ?_⟩
    rw [heval_eq n _ (by simp [hp_ge n])]
    have htake : (List.ofFn z ++ List.replicate (p n - n) false).take n = List.ofFn z := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [htake]
    have hof : BitString.ofList n (List.ofFn z) = z := by
      funext i; simp [BitString.ofList]
    rw [hof]
  have hisEnum : IsNTIMEEnumerable t p (certConceptClass E V ℓ) :=
    ⟨O, hO_mem, Polynomial.X, enum, ⟨prog, hppt, fun _ => rfl⟩,
      fun n s hs => hsound n s (by simpa using hs),
      fun n f hf => by
        obtain ⟨s, hs, hsf⟩ := hsurj n f hf
        exact ⟨s, by simpa using hs, hsf⟩⟩
  exact ⟨O, enum, hO_mem, ⟨prog, hppt, fun _ => rfl, hqueries⟩, hsound, hsurj, hisEnum⟩

end Papers.arxiv_2507_13222
