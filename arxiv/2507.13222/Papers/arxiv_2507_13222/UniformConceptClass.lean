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

public import Papers.arxiv_2507_13222.AMReduction
public import Papers.arxiv_2507_13222.Enumerability
public import Papers.arxiv_2507_13222.StreamList

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Uniform-Distribution Hard Concept Class `U_{L,V}` (`extensions.tex`)

Formalizes **Definition `def:uniform`** and the structural / upper-bound properties from
`extensions.tex:28-41` of `arXiv:2507.13222`:

* `unifDim`, `unifIdx`, `mkUnifInput`, `unifCertConcept` (`UnifCert_z`), and
  `unifCertConceptClass` (`U_{L,V}`).
* `vcDim_unifCertConceptClass_le`: `vcDim (U_{L,V} n) ≤ n` via `two_pow_vcDim_le_card`.
* `unifCertConceptClass_isNTIMEEnumerable`: `U_{L,V}` is `NTIME(t(n), p(n))`-enumerable,
  reusing `certEnumProg E false` from `Enumerability.lean`.
* `unifCertConceptClass_small_samples_learner`: for every `ε, δ > 0`, learns `U_{L,V}` over every
  distribution using `⌈(n log 2 + log (1 / δ)) / ε⌉₊ = O(n / ε)` samples in time
  `O((t n + 1) * 2^{O(p n)})`.
* `unifCertConceptClass_large_samples_learner`: for every `ε, δ > 0`, learns `U_{L,V}` over every
  distribution using `O(p(n) / ε)` samples in strict linear `MultiTapeTM` time
  `O((unifDim E ℓ n + 1) * (p(n) / ε + 1))` via single-pass prefix truncation (`StreamList.lean`).
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.MachineLearning Cslib.MachineLearning.PACLearning Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM MeasureTheory Finset
open scoped ENNReal NNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Definition of `UnifCert_z` and `U_{L,V}` (`def:uniform`) -/

/-- Ambient input dimension `n + idxBits E ℓ n` (`= log(c p(n)) + n`) of `U_{L,V}`. The first
`idxBits E ℓ n` bits encode the codeword index `i`, and the remaining `n` bits encode the dummy
padding vector `x`. -/
@[expose] def unifDim (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + idxBits E ℓ n

theorem unifDim_eq_add (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ) :
    unifDim E ℓ n = n + idxBits E ℓ n := rfl

/-- Codeword index extracted from the leading `idxBits E ℓ n` bits of `y : Fin (unifDim E ℓ n) →
Bool`. -/
@[expose] def unifIdx (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (y : Fin (unifDim E ℓ n) → Bool) : ℕ :=
  BitString.binaryValue ((List.ofFn y).take (idxBits E ℓ n))

theorem unifIdx_eq_take (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (y : Fin (unifDim E ℓ n) → Bool) :
    unifIdx E ℓ n y = BitString.binaryValue ((List.ofFn y).take (idxBits E ℓ n)) := rfl

/-- Assemble `(i, x) ∈ {0, 1}^{unifDim E ℓ n}` from an index bitvector `idx : Fin (idxBits E ℓ n)
→ Bool` and padding `x : Fin n → Bool`. -/
@[expose] def mkUnifInput (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (idx : Fin (idxBits E ℓ n) → Bool) (x : Fin n → Bool) : Fin (unifDim E ℓ n) → Bool :=
  BitString.ofList (unifDim E ℓ n) (List.ofFn idx ++ List.ofFn x)

theorem ofFn_mkUnifInput (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (idx : Fin (idxBits E ℓ n) → Bool) (x : Fin n → Bool) :
    List.ofFn (mkUnifInput E ℓ n idx x) = List.ofFn idx ++ List.ofFn x := by
  rw [mkUnifInput, BitString.ofFn_ofList_eq_take]
  have hlen : (List.ofFn idx ++ List.ofFn x).length = unifDim E ℓ n := by
    rw [List.length_append, List.length_ofFn, List.length_ofFn, unifDim, Nat.add_comm]
  rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]

theorem unifIdx_mkUnifInput (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (idx : Fin (idxBits E ℓ n) → Bool) (x : Fin n → Bool) :
    unifIdx E ℓ n (mkUnifInput E ℓ n idx x) = BitString.binaryValue (List.ofFn idx) := by
  rw [unifIdx, ofFn_mkUnifInput, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]

/-- **Concept `UnifCert_z`** (`def:uniform`, `extensions.tex:28-35`): constant `false` if `z` has
no accepting `ℓ n`-bit witness under `V`; otherwise `(i, x) ↦ E.enc(w*)_i`, where `w*` is the
lexicographically first accepting witness for `z`. -/
@[expose] def unifCertConcept (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) (n : ℕ) (z : Fin n → Bool) (y : Fin (unifDim E ℓ n) → Bool) : Bool :=
  match lexFirstWitness V ℓ (List.ofFn z) with
  | none => false
  | some w => (E.enc w).getD (unifIdx E ℓ n y) false

theorem unifCertConcept_eq_match (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) (n : ℕ) (z : Fin n → Bool) (y : Fin (unifDim E ℓ n) → Bool) :
    unifCertConcept E V ℓ n z y =
      match lexFirstWitness V ℓ (List.ofFn z) with
      | none => false
      | some w => (E.enc w).getD (unifIdx E ℓ n y) false := rfl

/-- **Concept class `U_{L,V}`** (`def:uniform`, `extensions.tex:34`): the set of all `UnifCert_z`
for `z ∈ {0, 1}^n`. -/
@[expose] def unifCertConceptClass (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) : ConceptFamily (unifDim E ℓ) :=
  fun n => Set.range (unifCertConcept E V ℓ n)

theorem unifCertConcept_mkUnifInput_of_some (E : EfficientBinaryECC)
    (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ) {n : ℕ} {z : Fin n → Bool} {w : List Bool}
    (hw : lexFirstWitness V ℓ (List.ofFn z) = some w) (idx : Fin (idxBits E ℓ n) → Bool)
    (x : Fin n → Bool) :
    unifCertConcept E V ℓ n z (mkUnifInput E ℓ n idx x) =
      (E.enc w).getD (BitString.binaryValue (List.ofFn idx)) false := by
  simp only [unifCertConcept, hw, unifIdx_mkUnifInput]

/-! ### 2. VC dimension upper bound and `NTIME`-enumerability (`extensions.tex:39`) -/

/-- `U_{L,V}` has at most `2 ^ n` concepts and therefore satisfies `vcDim (U_{L,V} n) ≤ n`
(`extensions.tex:39`). -/
theorem vcDim_unifCertConceptClass_le (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) (n : ℕ) :
    HasFiniteVCDim (unifCertConceptClass E V ℓ n) ∧
      PACLearning.vcDim (unifCertConceptClass E V ℓ n) ≤ n := by
  classical
  have hfin : (unifCertConceptClass E V ℓ n).Finite := Set.finite_range _
  have hne : (unifCertConceptClass E V ℓ n).Nonempty :=
    ⟨unifCertConcept E V ℓ n (fun _ => false), ⟨fun _ => false, rfl⟩⟩
  obtain ⟨hfinVC, hpow⟩ := two_pow_vcDim_le_card hfin hne
  have hsub : hfin.toFinset ⊆ Finset.univ.image (unifCertConcept E V ℓ n) := by
    intro f hf
    rw [Set.Finite.mem_toFinset] at hf
    obtain ⟨z, rfl⟩ := hf
    exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩
  have hcard : hfin.toFinset.card ≤ 2 ^ n := by
    calc hfin.toFinset.card ≤ (Finset.univ.image (unifCertConcept E V ℓ n)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact ⟨hfinVC, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans hcard)⟩

/-- `U_{L,V}` is `NTIME(t(n), p(n))`-enumerable (`extensions.tex:39`), reusing `certEnumProg E
false` and `encLexLang V ℓ` from `Enumerability.lean`. -/
theorem unifCertConceptClass_isNTIMEEnumerable {t p ℓ : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L)
    (ht_mono : Monotone t) (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n)
    (ℓ_of : ℕ × ℕ → ℕ) (hℓ_of_pt : ComputableInPolyTime ℓ_of (encPair encUnary encUnary) encUnary)
    (hℓ_of_eq : ∀ n, ℓ_of (n, p n) = ℓ n) :
    IsNTIMEEnumerable t p (unifCertConceptClass E V ℓ) := by
  let O := encLexLang V ℓ
  have hO_mem : O ∈ NTIMEWithCert encBits t p := encLexLang_mem_NTIMEWithCert hV ht_mono hp_ge hpt
  let prog := certEnumProg E false ℓ_of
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
        | some w => certCircuitCode d 0 (2 ^ Nat.size r) [] (E.enc w))
      (encPair EIn (encOption encBits)) Boolean.encCode := by
    let E2 := encPair EIn (encOption encBits)
    have hf := ComputableInPolyTime.fst EIn (encOption encBits)
    have hopt := ComputableInPolyTime.snd EIn (encOption encBits)
    have hn2 := hn.comp hf
    have hq2 := hq.comp hf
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
      (((hd2.prod (ComputableInPolyTime.const 0)).prod hpow2).prod
        ((ComputableInPolyTime.const ([] : List Bool)).prod hcw2))
    exact (ComputableInPolyTime.ite hsome_flag htrue_code hfalse_code).of_enc_eq fun q => by
      congr 1
      cases hq2 : q.2 with
      | none => simp
      | some w => simp [hq2]
  have hppt : IsOraclePPTOn EIn Boolean.encCode
      (fun a => OracleComp.interpret ProbOracleComp.query (prog a)) := by
    simpa only [prog, certEnumProg_false, OracleComp.interpret_map] using
      hsearch.map_with hpost
  have heval_eq : ∀ n (s : List Bool), s.length = p n →
      circuitConcept (unifDim E ℓ n) (enum ((n, p n), s)) =
        unifCertConcept E V ℓ n (BitString.ofList n (s.take n)) := by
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
        | none => constFalseCircuitCode (unifDim E ℓ n)
        | some w => certCircuitCode (unifDim E ℓ n) 0 (2 ^ idxBits E ℓ n) [] (E.enc w) := by
      simp only [enum, prog, certEnumProg_false, OracleComp.interpret_map, hℓ_of_eq n]
      change (match OracleComp.interpret (m := Id) (languageOracle O)
          (lexSearchProg (s.take n) (ℓ n)) with
        | none => constFalseCircuitCode (unifDim E ℓ n)
        | some w => certCircuitCode (unifDim E ℓ n) 0 (2 ^ idxBits E ℓ n) [] (E.enc w)) = _
      rw [hsearch_eq]
      rfl
    rw [henum_eq]
    funext y
    unfold unifCertConcept
    rw [hof_z]
    cases hw : lexFirstWitness V ℓ (s.take n) with
    | none => rw [circuitConcept_constFalse]
    | some w =>
      rw [circuitConcept_certCircuitCode (unifDim E ℓ n) 0 (idxBits E ℓ n) [] (E.enc w)
        (by unfold unifDim; omega) rfl y]
      simp [unifIdx]
  refine ⟨O, hO_mem, Polynomial.X, enum, ⟨prog, hppt, fun _ => rfl⟩, ?_, ?_⟩
  · intro n s hs
    simp only [Polynomial.eval_X] at hs
    rw [heval_eq n s hs]
    exact ⟨BitString.ofList n (s.take n), rfl⟩
  · rintro n f ⟨z, rfl⟩
    refine ⟨List.ofFn z ++ List.replicate (p n - n) false, by simp [hp_ge n], ?_⟩
    rw [heval_eq n _ (by simp [hp_ge n])]
    have htake : (List.ofFn z ++ List.replicate (p n - n) false).take n = List.ofFn z := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [htake]
    have hof : BitString.ofList n (List.ofFn z) = z := by funext i; simp [BitString.ofList]
    rw [hof]

/-! ### 3. `O(n / ε)`-sample, `2^{O(p(n))}`-time learner (`extensions.tex:39`) -/

private def unifHypDec : Decoder (encPair encUnary encBits) :=
  .pair .unary .bits

private def unifEvalCodeword (kIdx : ℕ) (cw x : List Bool) : Bool :=
  cw.getD (BitString.binaryValue (x.take kIdx)) false

private def unifSmallEvalFn (inp : (ℕ × List Bool) × List Bool) : Bool :=
  let h := unifHypDec.decode inp.1.2
  unifEvalCodeword h.1 h.2 inp.2

private def unifCheckConsistent (p : (ℕ × List Bool) × List (List Bool × Bool)) : Bool :=
  p.2.foldl (fun acc e => acc && decide (unifEvalCodeword p.1.1 p.1.2 e.1 = e.2)) true

private theorem unifCheckConsistent_eq_true_iff (kIdx : ℕ) (cw : List Bool)
    (S : List (List Bool × Bool)) :
    unifCheckConsistent ((kIdx, cw), S) = true ↔
      ∀ e ∈ S, unifEvalCodeword kIdx cw e.1 = e.2 := by
  have hgen : ∀ (b : Bool) (L : List (List Bool × Bool)),
      L.foldl (fun acc e => acc && decide (unifEvalCodeword kIdx cw e.1 = e.2)) b = true ↔
        b = true ∧ ∀ e ∈ L, unifEvalCodeword kIdx cw e.1 = e.2 := by
    intro b L
    induction L generalizing b with
    | nil => simp
    | cons e L ih =>
      simp only [List.foldl_cons, ih, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
        forall_eq_or_imp, and_assoc]
  simpa [unifCheckConsistent] using hgen true S

private theorem computableInPolyTime_unifEvalCodeword :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => unifEvalCodeword p.1.1 p.1.2 p.2)
      encEvalIn encBool := by
  let E := encEvalIn
  have hk : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) E encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have hcw : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) E encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have hx : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) E encBits :=
    ComputableInPolyTime.snd _ _
  have htake := ComputableInPolyTime.bitsTakeWithInput hx hk
  have hidx := ComputableInPolyTime.bitsBoundedBinaryValue.comp
    (((ComputableInPolyTime.encoding_length encBits).comp hcw).prod htake)
  have hget := ComputableInPolyTime.bitsGetDWithInput hcw hidx false
  refine hget.of_enc_eq fun p => ?_
  congr 1
  simp only [unifEvalCodeword, Function.comp_apply, encBits_apply, BitString.boundedBinaryValue_eq]
  by_cases hlt : BitString.binaryValue (p.2.take p.1.1) < p.1.2.length
  · rw [Nat.min_eq_right hlt.le]
  · have hmin : min p.1.2.length (BitString.binaryValue (p.2.take p.1.1)) = p.1.2.length :=
      Nat.min_eq_left (by omega)
    rw [hmin, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

private theorem computableInPolyTime_unifSmallEvalFn :
    ComputableInPolyTime unifSmallEvalFn encEvalIn encBool := by
  have hh := (ComputableInPolyTime.snd encUnary encBits).comp
    (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
  have hx := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
  have hdec := unifHypDec.computableInPolyTime.comp hh
  exact computableInPolyTime_unifEvalCodeword.comp (hdec.prod hx)

private theorem computableInPolyTime_unifCheckConsistent :
    ComputableInPolyTime unifCheckConsistent
      (encPair (encPair encUnary encBits) encSample) encBool := by
  let EIn := encPair (encPair encUnary encBits) encSample
  let EStep := encPair (encPair (encPair encUnary encBits) encBool) encExample
  have hstep_pt : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × Bool) × (List Bool × Bool) =>
        q.1.2 && decide (unifEvalCodeword q.1.1.1 q.1.1.2 q.2.1 = q.2.2)) EStep encBool := by
    have hpar := (ComputableInPolyTime.fst (encPair encUnary encBits) encBool).comp
      (ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBool) encExample)
    have hacc := (ComputableInPolyTime.snd (encPair encUnary encBits) encBool).comp
      (ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBool) encExample)
    have he := ComputableInPolyTime.snd (encPair (encPair encUnary encBits) encBool) encExample
    have hx := (ComputableInPolyTime.fst encBits encBool).comp he
    have hb := (ComputableInPolyTime.snd encBits encBool).comp he
    have hev := computableInPolyTime_unifEvalCodeword.comp (hpar.prod hx)
    have hbeq := ComputableInPolyTime.beq hev hb
    exact (ComputableInPolyTime.bool_and' hacc hbeq).of_enc_eq fun _ => rfl
  obtain ⟨ds, es, hstep_deg⟩ := hstep_pt.exists_degree
  set d := max ds es
  have hfold := ComputableInO.foldlWith
    (encIn := EIn) (encP := encPair encUnary encBits) (encA := encExample)
    (encL := encSample) (encB := encBool)
    (step := fun (par : ℕ × List Bool) (acc : Bool) (e : List Bool × Bool) =>
      acc && decide (unifEvalCodeword par.1 par.2 e.1 = e.2))
    (ComputableInO.fst (encPair encUnary encBits) encSample)
    (ComputableInO.snd (encPair encUnary encBits) encSample)
    (ComputableInO.const (encIn := EIn) (encMid := encBool) true)
    hstep_deg.inO
    (R := fun p => (6 * (EIn p).length + 10) ^ d)
    (Q := fun p => (6 * (EIn p).length + 10) ^ d)
    (B := fun _ => 1)
    (fun p i hi => by
      have hpar_le : (encPair encUnary encBits p.1).length ≤ (EIn p).length := by
        simp only [EIn, length_encPair]; omega
      have hel_le : (encExample p.2[i]).length ≤ (EIn p).length := by
        have h1 := SizedListEncoding.length_elem_le (encA := encExample) (encL := encSample)
          p.2 p.2[i] (List.getElem_mem hi)
        simp only [EIn, length_encPair] at h1 ⊢; omega
      have hbase : ∀ b : Bool, (EStep ((p.1, b), p.2[i])).length + 1 ≤ 6 * (EIn p).length + 10 :=
        fun b => by
          have heq : (EStep ((p.1, b), p.2[i])).length =
              2 * (2 * (encPair encUnary encBits p.1).length + 1 + 1) + 1 +
                (encExample p.2[i]).length := by
            dsimp only [EStep]
            rw [length_encPair, length_encPair, encBool_apply, List.length_singleton]
          linarith only [heq, hpar_le, hel_le]
      exact (Nat.pow_le_pow_left (hbase _) ds).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left ds es)))
    (fun p i hi => by
      have hpar_le : (encPair encUnary encBits p.1).length ≤ (EIn p).length := by
        simp only [EIn, length_encPair]; omega
      have hel_le : (encExample p.2[i]).length ≤ (EIn p).length := by
        have h1 := SizedListEncoding.length_elem_le (encA := encExample) (encL := encSample)
          p.2 p.2[i] (List.getElem_mem hi)
        simp only [EIn, length_encPair] at h1 ⊢; omega
      have hbase : ∀ b : Bool, (EStep ((p.1, b), p.2[i])).length + 1 ≤ 6 * (EIn p).length + 10 :=
        fun b => by
          have heq : (EStep ((p.1, b), p.2[i])).length =
              2 * (2 * (encPair encUnary encBits p.1).length + 1 + 1) + 1 +
                (encExample p.2[i]).length := by
            dsimp only [EStep]
            rw [length_encPair, length_encPair, encBool_apply, List.length_singleton]
          linarith only [heq, hpar_le, hel_le]
      exact (Nat.pow_le_pow_left (hbase _) ds).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left ds es)))
    (fun _ _ _ => by simp [encBool_apply])
  have hlen_le : ∀ p : (ℕ × List Bool) × List (List Bool × Bool), p.2.length ≤ (EIn p).length := by
    intro p
    have h1 := SizedListEncoding.length_le (encA := encExample) (encL := encSample) p.2
    simp only [EIn, length_encPair] at h1 ⊢; omega
  have hpoly : ComputableInPolyTime unifCheckConsistent EIn encBool := by
    have hpbT : PolyBounded (fun p => (EIn p).length)
        (fun p => (EIn p).length + (EIn p).length + (EIn p).length +
          (p.2.length + 1) * ((6 * (EIn p).length + 10) ^ d + 1 +
            (encPair encUnary encBits p.1).length + (encSample p.2).length)) := by
      refine ⟨fun L => (10 * 16 ^ d + 20) * (L + 1) ^ (d + 2), by fun_prop, fun p => ?_⟩
      set L := (EIn p).length
      have h1 : p.2.length ≤ L := hlen_le p
      have h2 : (encPair encUnary encBits p.1).length ≤ L := by
        simp only [L, EIn, length_encPair]; omega
      have h3 : (encSample p.2).length ≤ L := by simp only [L, EIn, length_encPair]; omega
      have hpow : (6 * L + 10) ^ d ≤ 16 ^ d * (L + 1) ^ d := by
        calc (6 * L + 10) ^ d ≤ (16 * (L + 1)) ^ d := Nat.pow_le_pow_left (by omega) d
          _ = 16 ^ d * (L + 1) ^ d := mul_pow ..
      have hL1 : L + 1 ≤ (L + 1) ^ (d + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero d) (L + 1)
      have hLd : (L + 1) ^ d ≤ (L + 1) ^ (d + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.le_succ d)
      have hinner : (6 * L + 10) ^ d + 1 + (encPair encUnary encBits p.1).length +
          (encSample p.2).length ≤ (16 ^ d + 3) * (L + 1) ^ (d + 1) := by
        have h16 : 16 ^ d * (L + 1) ^ d ≤ 16 ^ d * (L + 1) ^ (d + 1) :=
          Nat.mul_le_mul_left _ hLd
        nlinarith only [hpow, h16, h2, h3, hL1]
      have hmul : (p.2.length + 1) * ((6 * L + 10) ^ d + 1 +
          (encPair encUnary encBits p.1).length + (encSample p.2).length) ≤
          (16 ^ d + 3) * (L + 1) ^ (d + 2) := by
        calc _ ≤ (L + 1) * ((16 ^ d + 3) * (L + 1) ^ (d + 1)) := Nat.mul_le_mul (by omega) hinner
          _ = (16 ^ d + 3) * ((L + 1) ^ (d + 1) * (L + 1)) := by ring
          _ = (16 ^ d + 3) * (L + 1) ^ (d + 2) := by rw [← pow_succ]
      have h3L : 3 * L ≤ 3 * (L + 1) ^ (d + 2) :=
        Nat.mul_le_mul_left 3 ((Nat.le_succ L).trans (Nat.le_self_pow (by omega) _))
      have hcoef : 3 + (16 ^ d + 3) ≤ 10 * 16 ^ d + 20 := by omega
      have hsum : L + L + L + (p.2.length + 1) * ((6 * L + 10) ^ d + 1 +
          (encPair encUnary encBits p.1).length + (encSample p.2).length) ≤
          (3 + (16 ^ d + 3)) * (L + 1) ^ (d + 2) := by
        have heq : (3 + (16 ^ d + 3)) * (L + 1) ^ (d + 2) =
            3 * (L + 1) ^ (d + 2) + (16 ^ d + 3) * (L + 1) ^ (d + 2) := by ring
        omega
      exact hsum.trans (Nat.mul_le_mul_right _ hcoef)
    have hpbS : PolyBounded (fun p => (EIn p).length)
        (fun p => (EIn p).length + (EIn p).length + (EIn p).length +
          (6 * (EIn p).length + 10) ^ d + 1 + (encPair encUnary encBits p.1).length +
          (encSample p.2).length) := by
      obtain ⟨bd, hbd_poly, hbd_le⟩ := hpbT
      refine ⟨bd, hbd_poly, fun p => le_trans ?_ (hbd_le p)⟩
      have h1 : 1 ≤ p.2.length + 1 := Nat.succ_pos _
      have h2 := Nat.le_mul_of_pos_left ((6 * (EIn p).length + 10) ^ d + 1 +
        (encPair encUnary encBits p.1).length + (encSample p.2).length) h1
      linarith only [h2]
    exact hfold.computableInPolyTime hpbT hpbS
  exact hpoly

private noncomputable def unifSmallLearnFn (E : EfficientBinaryECC)
    (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ)
    (inp : (ℕ × List (List Bool × Bool)) × List Bool) : List Bool :=
  let n := inp.1.1
  let S := inp.1.2
  let kIdx := idxBits E ℓ n
  let cwOf (z : List Bool) : List Bool :=
    match lexFirstWitness V ℓ z with
    | none => []
    | some w => E.enc w
  let checkZ (z : List Bool) : Bool := unifCheckConsistent ((kIdx, cwOf z), S)
  let zOpt : Option (List Bool) :=
    if h : ∃ m < 2 ^ n, checkZ (BitString.binaryWord n m) = true then
      some (BitString.binaryWord n (Nat.find h))
    else none
  encPair encUnary encBits (kIdx, match zOpt with | none => [] | some z => cwOf z)

private theorem unifSmallLearner_learnsPAC {ℓ : ℕ → ℕ}
    (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    let mFn (n : ℕ) : ℕ := ⌈(n * Real.log 2 + Real.log δ⁻¹) / ε⌉₊
    let alg : CompPACLearner (unifDim E ℓ) :=
      { samples := mFn
        coins := fun _ => 0
        learn := unifSmallLearnFn E V ℓ
        evalHyp := unifSmallEvalFn }
    alg.LearnsPAC (unifCertConceptClass E V ℓ) ε δ := by
  classical
  intro mFn alg
  let cwOf (z : List Bool) : List Bool :=
    match lexFirstWitness V ℓ z with
    | none => []
    | some w => E.enc w
  rintro n D f ⟨z0, rfl⟩
  have hdet : alg.failProb n D (unifCertConcept E V ℓ n z0) ε =
      (PMF.pi (fun _ : Fin (mFn n) => D)).toOuterMeasure
        {xs | ENNReal.ofReal ε < conceptError D (unifCertConcept E V ℓ n z0)
          (alg.hyp n (unifCertConcept E V ℓ n z0) xs default)} := by
    rw [alg.failProb_eq_sum]
    change ∑ r : Fin 0 → Bool, ((2 : ℝ≥0∞) ^ 0)⁻¹ *
        (PMF.pi (fun _ : Fin (mFn n) => D)).toOuterMeasure
          {xs | ENNReal.ofReal ε < conceptError D (unifCertConcept E V ℓ n z0)
            (alg.hyp n (unifCertConcept E V ℓ n z0) xs r)} = _
    simp only [pow_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
    rfl
  rw [hdet]
  set H : Finset ((Fin (unifDim E ℓ n) → Bool) → Bool) :=
    Finset.univ.image (unifCertConcept E V ℓ n)
  have hH_card : H.card ≤ 2 ^ n := by
    calc H.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  set Df : Measure ((Fin (unifDim E ℓ n) → Bool) × Bool) :=
    (D.map fun x => (x, unifCertConcept E V ℓ n z0 x)).toMeasure
  have : IsProbabilityMeasure Df := PMF.toMeasure.isProbabilityMeasure _
  have hpi : Measure.pi (fun _ : Fin (mFn n) => Df) =
      ((PMF.pi (fun _ : Fin (mFn n) => D)).map
        (fun xs i => (xs i, unifCertConcept E V ℓ n z0 (xs i)))).toMeasure := by
    rw [← PMF.toMeasure_pi (fun _ : Fin (mFn n) =>
      D.map fun x => (x, unifCertConcept E V ℓ n z0 x))]
    exact congrArg PMF.toMeasure
      (PMF.pi_map (fun _ : Fin (mFn n) => D) (fun _ x => (x, unifCertConcept E V ℓ n z0 x)))
  have heval_cw : ∀ (z : Fin n → Bool) (y : Fin (unifDim E ℓ n) → Bool),
      unifEvalCodeword (idxBits E ℓ n) (cwOf (List.ofFn z)) (List.ofFn y) =
        unifCertConcept E V ℓ n z y := by
    intro z y
    simp only [unifEvalCodeword, cwOf, unifCertConcept, unifIdx]
    cases lexFirstWitness V ℓ (List.ofFn z) <;> simp
  have hhyp_spec : ∀ xs : Fin (mFn n) → Fin (unifDim E ℓ n) → Bool,
      alg.hyp n (unifCertConcept E V ℓ n z0) xs default ∈ H ∧
        ∀ i : Fin (mFn n),
          alg.hyp n (unifCertConcept E V ℓ n z0) xs default (xs i) =
            unifCertConcept E V ℓ n z0 (xs i) := by
    intro xs
    set S := alg.sampleList n (unifCertConcept E V ℓ n z0) xs
    have hex0 : ∃ m < 2 ^ n,
        unifCheckConsistent ((idxBits E ℓ n, cwOf (BitString.binaryWord n m)), S) = true := by
      refine ⟨BitString.binaryValue (List.ofFn z0),
        by simpa only [List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn z0), ?_⟩
      have hbw : BitString.binaryWord n (BitString.binaryValue (List.ofFn z0)) = List.ofFn z0 := by
        simpa only [List.length_ofFn] using binaryWord_binaryValue_eq (List.ofFn z0)
      rw [hbw, unifCheckConsistent_eq_true_iff]
      intro e he
      obtain ⟨i, rfl⟩ :=
        (CompPACLearner.mem_sampleList_iff alg n (unifCertConcept E V ℓ n z0) xs _).mp he
      exact heval_cw z0 (xs i)
    set m1 := Nat.find hex0
    have hm1_lt : m1 < 2 ^ n := (Nat.find_spec hex0).1
    have hm1_chk : unifCheckConsistent ((idxBits E ℓ n, cwOf (BitString.binaryWord n m1)), S) =
        true := (Nat.find_spec hex0).2
    set z1 : Fin n → Bool := BitString.ofList n (BitString.binaryWord n m1)
    have hz1_ofFn : List.ofFn z1 = BitString.binaryWord n m1 := by
      rw [BitString.ofFn_ofList_eq_take,
        List.take_append_of_le_length (BitString.length_binaryWord hm1_lt).ge,
        List.take_of_length_le (BitString.length_binaryWord hm1_lt).le]
    have hhyp_eq : alg.hyp n (unifCertConcept E V ℓ n z0) xs default =
        unifCertConcept E V ℓ n z1 := by
      funext y
      simp only [CompPACLearner.hyp_eq_eval, alg, unifSmallEvalFn, unifSmallLearnFn,
        unifHypDec.decode_enc]
      change unifEvalCodeword (idxBits E ℓ n)
        (match (if h : ∃ m < 2 ^ n,
            unifCheckConsistent ((idxBits E ℓ n, cwOf (BitString.binaryWord n m)), S) = true then
          some (BitString.binaryWord n (Nat.find h)) else none) with
        | none => []
        | some z => cwOf z) (List.ofFn y) = unifCertConcept E V ℓ n z1 y
      simp only [hex0, ↓reduceDIte]
      change unifEvalCodeword (idxBits E ℓ n) (cwOf (BitString.binaryWord n m1)) (List.ofFn y) = _
      rw [← hz1_ofFn, heval_cw z1 y]
    refine ⟨hhyp_eq ▸ Finset.mem_image.mpr ⟨z1, Finset.mem_univ z1, rfl⟩, fun i => ?_⟩
    rw [hhyp_eq, ← heval_cw z1 (xs i), hz1_ofFn]
    exact (unifCheckConsistent_eq_true_iff .. |>.mp hm1_chk)
      (List.ofFn (xs i), unifCertConcept E V ℓ n z0 (xs i))
      ((CompPACLearner.mem_sampleList_iff alg n (unifCertConcept E V ℓ n z0) xs _).mpr ⟨i, rfl⟩)
  have hle_m :
      (PMF.pi (fun _ : Fin (mFn n) => D)).toOuterMeasure
        {xs | ENNReal.ofReal ε < conceptError D (unifCertConcept E V ℓ n z0)
          (alg.hyp n (unifCertConcept E V ℓ n z0) xs default)} ≤
      Measure.pi (fun _ : Fin (mFn n) => Df)
        {S : LabeledSample (Fin (unifDim E ℓ n) → Bool) Bool (mFn n) |
          ∃ h ∈ H, ENNReal.ofReal ε < PACLearning.error Df h ∧ ∀ i, h (S i).1 = (S i).2} := by
    rw [hpi, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
      PMF.toOuterMeasure_map_apply]
    refine OuterMeasure.mono _ fun xs hxs => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hxs ⊢
    rw [conceptError_eq_pacError] at hxs
    exact ⟨alg.hyp n (unifCertConcept E V ℓ n z0) xs default, (hhyp_spec xs).1, hxs,
      (hhyp_spec xs).2⟩
  refine hle_m.trans ((measure_pi_exists_consistent_lt_error_le_card_mul_pow
    (fun _ _ => (Set.to_countable _).measurableSet) Df (ENNReal.ofReal ε)).trans ?_)
  have hlog_card : Real.log H.card ≤ n * Real.log 2 := by
    rcases Nat.eq_zero_or_pos H.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · calc Real.log (H.card : ℝ) ≤ Real.log ((2 ^ n : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hH_card)
        _ = n * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hm_ineq : Real.log H.card + Real.log δ⁻¹ ≤ ε * (mFn n : ℝ) := by
    have hceil : (n * Real.log 2 + Real.log δ⁻¹) / ε ≤ (mFn n : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hε0] at hceil
    linarith
  exact natCast_mul_one_sub_ofReal_pow_le hε0.le hδ0 hm_ineq

private noncomputable def unifSmallT_ver (t ℓ : ℕ → ℕ) (Tv : List Bool × List Bool → ℕ)
    (ct : ℕ) (q : List Bool × ℕ) : ℕ :=
  if q.2 = ℓ q.1.length then ct * t q.1.length + ct
  else Finset.univ.sup fun w : BitString q.2 => Tv (q.1, List.ofFn w)

private noncomputable def unifSmallT_cw (t ℓ : ℕ → ℕ) (Tℓ : List Bool → ℕ)
    (Tv : List Bool × List Bool → ℕ) (ct de : ℕ) (z : List Bool) : ℕ :=
  z.length + Tℓ z +
    (2 ^ ℓ z.length + 1) *
      (z.length + (ℓ z.length + 2) ^ 2 + unifSmallT_ver t ℓ Tv ct (z, ℓ z.length)) +
    (ℓ z.length + 1) ^ de

private noncomputable def unifSmallT_outer (E : EfficientBinaryECC) (t ℓ : ℕ → ℕ)
    (Tℓ : List Bool → ℕ) (Tv : List Bool × List Bool → ℕ) (ct de dChk : ℕ)
    (q : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ :=
  (encPair (encPair encUnary encSample) encBits q).length +
    unifSmallT_cw t ℓ Tℓ Tv ct de q.2 +
    (4 * (encPair encUnary encSample q.1).length + 2 * (E.rateConst * ℓ q.2.length) + 10) ^ dChk

private noncomputable def unifSmallT_learn (E : EfficientBinaryECC) (t ℓ : ℕ → ℕ)
    (Tℓ : List Bool → ℕ) (Tv : List Bool × List Bool → ℕ) (ct de dChk : ℕ)
    (inp : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ :=
  let L_in := (encLearnIn inp).length
  let T_kOf := L_in + Tℓ (List.replicate inp.1.1 true) + ℓ inp.1.1 + E.rateConst * ℓ inp.1.1
  let T_outerSup := Finset.univ.sup fun z : BitString inp.1.1 =>
    unifSmallT_outer E t ℓ Tℓ Tv ct de dChk ((idxBits E ℓ inp.1.1, inp.1.2), List.ofFn z)
  T_kOf + (2 ^ inp.1.1 + 1) *
      ((encPair encUnary encSample (idxBits E ℓ inp.1.1, inp.1.2)).length +
        (inp.1.1 + 2) ^ 2 + T_outerSup) +
    Finset.univ.sup fun z : BitString inp.1.1 => unifSmallT_cw t ℓ Tℓ Tv ct de (List.ofFn z)

private theorem unifSmallLearnFn_computableInO {t ℓ : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} (E : EfficientBinaryECC)
    {Tℓ Sℓ : List Bool → ℕ} {Tv Sv : List Bool × List Bool → ℕ} {ct : ℕ}
    (hℓ_raw : ComputableInO (fun a : List Bool => ℓ (encBits a).length) encBits encUnary Tℓ Sℓ)
    (hV_raw : ComputableInO V (encPair encBits encBits) encBool Tv Sv)
    (htime : ∀ a w, w.length = ℓ (encBits a).length →
      (encBits a).length + Tℓ a + Tv (a, w) ≤ ct * t (encBits a).length + ct)
    {de ee dChk eChk : ℕ}
    (henc_deg : ComputableInDegree E.enc encBits encBits de ee)
    (hchk_deg : ComputableInDegree unifCheckConsistent
      (encPair (encPair encUnary encBits) encSample) encBool dChk eChk) :
    ComputableInO (unifSmallLearnFn E V ℓ) encLearnIn encBits
      (unifSmallT_learn E t ℓ Tℓ Tv ct de dChk)
      (unifSmallT_learn E t ℓ Tℓ Tv ct de dChk) := by
  classical
  have hℓ_inO : ComputableInO (fun a : List Bool => ℓ (encBits a).length) encBits encUnary Tℓ Tℓ :=
    computableInO_space_le_time hℓ_raw
  have hV_inO : ComputableInO V (encPair encBits encBits) encBool Tv Tv :=
    computableInO_space_le_time hV_raw
  let T_ver := unifSmallT_ver t ℓ Tv ct
  have hT_ver_le : ∀ q w, w.length = q.2 → Tv (q.1, w) ≤ T_ver q := fun q w hw => by
    dsimp only [T_ver, unifSmallT_ver]
    split_ifs with hq
    · have h1 := htime q.1 w (hw.trans hq); simp only [encBits_apply] at h1; omega
    · have hw' : w = List.ofFn (fun i : Fin q.2 => w[i.val]'(by omega)) :=
        List.ext_getElem (by simp [hw]) fun i _ _ => by simp
      conv_lhs => rw [hw']
      exact Finset.le_sup (f := fun u : BitString q.2 => Tv (q.1, List.ofFn u)) (Finset.mem_univ _)
  have hfindW := computableInO_findFirstWitness (C := List Bool) (encC := encBits) hV_inO
    (T := T_ver) (S := T_ver) hT_ver_le hT_ver_le
  let cwOf (z : List Bool) : List Bool :=
    match lexFirstWitness V ℓ z with
    | none => []
    | some w => E.enc w
  let T_cw := unifSmallT_cw t ℓ Tℓ Tv ct de
  have hcw_inO : ComputableInO cwOf encBits encBits T_cw T_cw := by
    have hz_id : ComputableInO (fun z : List Bool => z) encBits encBits
        (fun z => z.length) (fun z => z.length) :=
      (ComputableInO.of_eq (f := fun z : List Bool => z) (encIn := encBits) (encMid := encBits)
        fun _ => rfl).mono 1 (fun _ => by simp) (fun _ => by simp)
    have hq_inO : ComputableInO (fun z : List Bool => ℓ z.length) encBits encUnary Tℓ Tℓ :=
      hℓ_inO.of_enc_eq fun _ => rfl
    have hwOpt : ComputableInO (lexFirstWitness V ℓ) encBits (encOption encBits)
        (fun z => z.length + Tℓ z +
          (2 ^ ℓ z.length + 1) * (z.length + (ℓ z.length + 2) ^ 2 + T_ver (z, ℓ z.length)))
        (fun z => z.length + Tℓ z +
          (2 ^ ℓ z.length + 1) * (z.length + (ℓ z.length + 2) ^ 2 + T_ver (z, ℓ z.length))) := by
      have hraw := computableInO_space_le_time (hfindW.comp (hz_id.prod hq_inO))
      refine (hraw.mono 4 (fun z => ?_) (fun z => ?_)).of_enc_eq fun _ => rfl
      all_goals
        have h1 : ℓ z.length ≤ (2 ^ ℓ z.length + 1) *
            (z.length + (ℓ z.length + 2) ^ 2 + T_ver (z, ℓ z.length)) := by
          have ha : ℓ z.length ≤ (ℓ z.length + 2) ^ 2 := by nlinarith only []
          exact ha.trans ((Nat.le_add_left _ _).trans
            ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
        simp only [encBits_apply]
        omega
    have hw_none := ComputableInO.optionIsNone hwOpt
    have hw_get := (ComputableInDegree.optionGetD encBits []).inO_one.comp_linear hwOpt
    have henc_w := computableInO_space_le_time (henc_deg.inO.comp hw_get)
    have hnil := ComputableInO.const (encIn := encBits) (encMid := encBits) ([] : List Bool)
    have hite := computableInO_space_le_time (hw_none.ite hnil henc_w)
    refine (hite.mono 4 (fun z => ?_) (fun z => ?_)).of_enc_eq fun z => ?_
    · have hle_w : ((lexFirstWitness V ℓ z).getD []).length ≤ ℓ z.length := by
        cases hw : lexFirstWitness V ℓ z with
        | none => simp
        | some w => exact (lexFirstWitness_eq_some_iff.mp hw).1.le
      have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hle_w 1) de
      simp only [Function.comp_apply, encBits_apply, T_cw, unifSmallT_cw, T_ver]
      split_ifs <;> omega
    · have hle_w : ((lexFirstWitness V ℓ z).getD []).length ≤ ℓ z.length := by
        cases hw : lexFirstWitness V ℓ z with
        | none => simp
        | some w => exact (lexFirstWitness_eq_some_iff.mp hw).1.le
      have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hle_w 1) de
      simp only [Function.comp_apply, encBits_apply, T_cw, unifSmallT_cw, T_ver]
      split_ifs <;> omega
    · simp only [cwOf]
      cases hw : lexFirstWitness V ℓ z <;> simp [hw]
  let COut := ℕ × List (List Bool × Bool)
  let encCOut : COut ↪ List Bool := encPair encUnary encSample
  let V_outer (q : COut × List Bool) : Bool := unifCheckConsistent ((q.1.1, cwOf q.2), q.1.2)
  let T_outer := unifSmallT_outer E t ℓ Tℓ Tv ct de dChk
  have hV_outer : ComputableInO V_outer (encPair encCOut encBits) encBool T_outer T_outer := by
    have h1 := ComputableInO.fst encCOut encBits
    have h2 := ComputableInO.snd encCOut encBits
    have hk := (ComputableInO.fst encUnary encSample).comp_linear h1
    have hS := (ComputableInO.snd encUnary encSample).comp_linear h1
    have hcw2 := hcw_inO.comp h2
    have harg := (hk.prod hcw2).prod hS
    have hraw := computableInO_space_le_time (hchk_deg.inO.comp harg)
    have hcw_len : ∀ z, (cwOf z).length ≤ E.rateConst * ℓ z.length := fun z => by
      dsimp only [cwOf]
      cases hw : lexFirstWitness V ℓ z with
      | none => exact Nat.zero_le _
      | some w =>
        have hlen := (lexFirstWitness_eq_some_iff.mp hw).1
        rw [E.enc_length, hlen]
    refine hraw.mono 4 (fun q => ?_) (fun q => ?_)
    all_goals
      rcases q with ⟨⟨k, S⟩, z⟩
      have hcw_q := hcw_len z
      have harg_le : (encPair (encPair encUnary encBits) encSample ((k, cwOf z), S)).length + 1 ≤
          4 * (encCOut (k, S)).length + 2 * (E.rateConst * ℓ z.length) + 10 := by
        dsimp only [COut, encCOut]
        simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
        omega
      have hpow := Nat.pow_le_pow_left harg_le dChk
      dsimp only [encCOut] at hpow
      simp only [Function.comp_apply, T_outer, unifSmallT_outer, T_cw, encCOut]
      omega
  let T_outerSup (q : COut × ℕ) : ℕ :=
    Finset.univ.sup fun z : BitString q.2 => T_outer (q.1, List.ofFn z)
  have hfindZ := computableInO_findFirstWitness (C := COut) (encC := encCOut) hV_outer
    (T := T_outerSup) (S := T_outerSup)
    (fun q z hz => by
      have hz' : z = List.ofFn (fun i : Fin q.2 => z[i.val]'(by omega)) :=
        List.ext_getElem (by simp [hz]) fun i _ _ => by simp
      conv_lhs => rw [hz']
      exact Finset.le_sup (f := fun u : BitString q.2 => T_outer (q.1, List.ofFn u))
        (Finset.mem_univ _))
    (fun q z hz => by
      have hz' : z = List.ofFn (fun i : Fin q.2 => z[i.val]'(by omega)) :=
        List.ext_getElem (by simp [hz]) fun i _ _ => by simp
      conv_lhs => rw [hz']
      exact Finset.le_sup (f := fun u : BitString q.2 => T_outer (q.1, List.ofFn u))
        (Finset.mem_univ _))
  have hℓ_un : ComputableInO (fun n : ℕ => ℓ n) encUnary encUnary
      (fun n => n + Tℓ (List.replicate n true)) (fun n => n + Tℓ (List.replicate n true)) := by
    refine ((hℓ_inO.comp (ComputableInO.of_eq (f := fun n : ℕ => List.replicate n true)
      (encIn := encUnary) (encMid := encBits) fun _ => rfl)).of_enc_eq fun n => by
        simp only [Function.comp_apply, encBits_apply, List.length_replicate]).mono 2
      (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
      (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
  have hkIdx_un : ComputableInO (idxBits E ℓ) encUnary encUnary
      (fun n => n + Tℓ (List.replicate n true) + ℓ n + E.rateConst * ℓ n)
      (fun n => n + Tℓ (List.replicate n true) + ℓ n + E.rateConst * ℓ n) := by
    have hR := (computableInO_const_mul_unary E.rateConst).comp hℓ_un
    have hRnat := ComputableInO.unaryToNat.comp hR
    have hk := (ComputableInO.lengthUnary.comp_linear
      (ComputableInO.of_eq (f := encNat) (encIn := encNat) (encMid := encBits) fun _ => rfl)).comp
      hRnat
    refine (hk.mono 4 (fun n => ?_) (fun n => ?_)).of_enc_eq fun n => by
      simp only [Function.comp_apply, idxBits_eq_length_encNat]
    all_goals
      have h1 : (encNat (E.rateConst * ℓ n)).length ≤ E.rateConst * ℓ n := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [Function.comp_apply]; omega
  let L_in (inp : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ := (encLearnIn inp).length
  let T_kOf (inp : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ :=
    L_in inp + Tℓ (List.replicate inp.1.1 true) + ℓ inp.1.1 + E.rateConst * ℓ inp.1.1
  have hn_in : ComputableInO (fun inp : (ℕ × List (List Bool × Bool)) × List Bool => inp.1.1)
      encLearnIn encUnary L_in L_in :=
    (ComputableInO.fst encUnary encSample).comp_linear (ComputableInO.fst _ _)
  have hS_in : ComputableInO (fun inp : (ℕ × List (List Bool × Bool)) × List Bool => inp.1.2)
      encLearnIn encSample L_in L_in :=
    (ComputableInO.snd encUnary encSample).comp_linear (ComputableInO.fst _ _)
  have hk_in : ComputableInO (fun inp : (ℕ × List (List Bool × Bool)) × List Bool =>
      idxBits E ℓ inp.1.1) encLearnIn encUnary T_kOf T_kOf := by
    refine (hkIdx_un.comp hn_in).mono 2 (fun inp => ?_) (fun inp => ?_)
    all_goals
      have hnL : inp.1.1 ≤ L_in inp := by
        simp only [L_in, length_encLearnIn]; omega
      dsimp only [T_kOf]; omega
  let T_zSearch (inp : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ :=
    T_kOf inp + (2 ^ inp.1.1 + 1) *
      ((encCOut (idxBits E ℓ inp.1.1, inp.1.2)).length + (inp.1.1 + 2) ^ 2 +
        T_outerSup ((idxBits E ℓ inp.1.1, inp.1.2), inp.1.1))
  have hzOpt_inO : ComputableInO
      (fun inp : (ℕ × List (List Bool × Bool)) × List Bool =>
        if h : ∃ m < 2 ^ inp.1.1,
            V_outer ((idxBits E ℓ inp.1.1, inp.1.2), BitString.binaryWord inp.1.1 m) = true then
          some (BitString.binaryWord inp.1.1 (Nat.find h))
        else none)
      encLearnIn (encOption encBits) T_zSearch T_zSearch := by
    have hraw := computableInO_space_le_time (hfindZ.comp ((hk_in.prod hS_in).prod hn_in))
    exact hraw.mono 4 (fun inp => by dsimp only [T_zSearch, T_kOf]; omega)
      (fun inp => by dsimp only [T_zSearch, T_kOf]; omega)
  have hz_none := ComputableInO.optionIsNone hzOpt_inO
  have hz_get := (ComputableInDegree.optionGetD encBits []).inO_one.comp_linear hzOpt_inO
  have hcw_z := hcw_inO.comp hz_get
  have hnil_b := ComputableInO.const (encIn := encLearnIn) (encMid := encBits) ([] : List Bool)
  have hcw_fin := computableInO_space_le_time (hz_none.ite hnil_b hcw_z)
  have hpair := hk_in.prod hcw_fin
  have hraw := (ComputableInO.of_eq (f := encPair encUnary encBits)
    (encIn := encPair encUnary encBits) (encMid := encBits) fun _ => rfl).comp_linear hpair
  have hbd_step : ∀ inp : (ℕ × List (List Bool × Bool)) × List Bool,
      T_kOf inp + (T_zSearch inp +
        if (if h : ∃ m < 2 ^ inp.1.1,
            V_outer ((idxBits E ℓ inp.1.1, inp.1.2), BitString.binaryWord inp.1.1 m) = true
          then some (BitString.binaryWord inp.1.1 (Nat.find h))
          else none).isNone = true then (encLearnIn inp).length
        else T_zSearch inp + T_cw ((if h : ∃ m < 2 ^ inp.1.1,
            V_outer ((idxBits E ℓ inp.1.1, inp.1.2), BitString.binaryWord inp.1.1 m) = true
          then some (BitString.binaryWord inp.1.1 (Nat.find h))
          else none).getD [])) ≤ 4 * (unifSmallT_learn E t ℓ Tℓ Tv ct de dChk inp + 1) := by
    intro inp
    by_cases hex : ∃ m < 2 ^ inp.1.1,
        V_outer ((idxBits E ℓ inp.1.1, inp.1.2), BitString.binaryWord inp.1.1 m) = true
    · simp only [hex, ↓reduceDIte, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        Option.getD_some]
      set zFound := BitString.binaryWord inp.1.1 (Nat.find hex)
      have hlen_get : zFound.length = inp.1.1 := BitString.length_binaryWord (Nat.find_spec hex).1
      have hz_eq : zFound = List.ofFn (fun i : Fin inp.1.1 => zFound[i.val]'(by omega)) :=
        List.ext_getElem (by simp [hlen_get]) fun i _ _ => by simp
      have hsup : T_cw zFound ≤
          Finset.univ.sup fun z : BitString inp.1.1 => T_cw (List.ofFn z) := by
        conv_lhs => rw [hz_eq]
        exact Finset.le_sup (f := fun z : BitString inp.1.1 => T_cw (List.ofFn z))
          (Finset.mem_univ _)
      dsimp only [T_cw] at hsup
      dsimp only [unifSmallT_learn, T_zSearch, T_kOf, T_outerSup, T_outer, T_cw, encCOut, L_in]
      omega
    · simp only [hex, ↓reduceDIte, Option.isNone_none, ↓reduceIte]
      dsimp only [unifSmallT_learn, T_zSearch, T_kOf, T_outerSup, T_outer, T_cw, encCOut, L_in]
      omega
  refine (hraw.mono 4 (fun inp => hbd_step inp) (fun inp => hbd_step inp)).of_enc_eq fun inp => ?_
  simp only [unifSmallLearnFn, encBits_apply, Function.comp_apply, V_outer, cwOf]
  by_cases hex : ∃ m < 2 ^ inp.1.1,
      unifCheckConsistent ((idxBits E ℓ inp.1.1,
        match lexFirstWitness V ℓ (BitString.binaryWord inp.1.1 m) with
        | none => [] | some w => E.enc w), inp.1.2) = true
  · simp only [hex, ↓reduceDIte, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      Option.getD_some]
  · simp only [hex, ↓reduceDIte, Option.isNone_none, ↓reduceIte]

private theorem unifSmall_poly_le_exp (a k : ℕ) : (a + 1) ^ k ≤ 2 ^ (k * a + k) := by
  have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.le_of_lt (Nat.lt_two_pow_self.trans_le' (by omega))
  calc (a + 1) ^ k ≤ (2 ^ (a + 1)) ^ k := Nat.pow_le_pow_left h1 k
    _ = 2 ^ ((a + 1) * k) := (pow_mul 2 (a + 1) k).symm
    _ = 2 ^ (k * a + k) := by ring_nf

private theorem unifSmallT_cw_bound {t p ℓ : ℕ → ℕ} {Tℓ : List Bool → ℕ}
    {Tv : List Bool × List Bool → ℕ} {ct cp de M : ℕ}
    (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n) (hℓ_le : ∀ n, ℓ n ≤ cp * p n + cp)
    (htime : ∀ a w, w.length = ℓ (encBits a).length →
      (encBits a).length + Tℓ a + Tv (a, w) ≤ ct * t (encBits a).length + ct)
    (hM1 : 1 ≤ M) (hM_ge_ct : ct + 1 ≤ M) (hM_ge_cp : cp + 1 ≤ M) (n : ℕ) (z : BitString n) :
    unifSmallT_cw t ℓ Tℓ Tv ct de (List.ofFn z) ≤
      16 * M ^ (de + 2) * ((t n + 1) * 2 ^ ((cp + de + 2) * p n + (cp + de + 3))) := by
  have hlen_z : (List.ofFn z).length = n := List.length_ofFn
  have hTℓz : Tℓ (List.ofFn z) ≤ M * (t n + 1) := by
    have h0 := htime (List.ofFn z) (List.replicate (ℓ n) false)
      (by simp [encBits_apply, hlen_z])
    simp only [encBits_apply, hlen_z] at h0
    have h1 : ct * t n + ct ≤ (ct + 1) * (t n + 1) := by nlinarith only []
    exact (by linarith only [h0, h1] : Tℓ (List.ofFn z) ≤ (ct + 1) * (t n + 1)).trans
      (Nat.mul_le_mul_right _ hM_ge_ct)
  have hTv : unifSmallT_ver t ℓ Tv ct (List.ofFn z, ℓ n) = ct * t n + ct := by
    simp [unifSmallT_ver, hlen_z]
  have hℓn := hℓ_le n; have hpn := hp_ge n; have hptn := hpt n
  have h2ℓ : 2 ^ ℓ n + 1 ≤ 2 ^ (cp * p n + (cp + 1)) := by
    have h1 : 2 ^ ℓ n + 1 ≤ 2 ^ (ℓ n + 1) := by
      rw [pow_succ']; have := @Nat.one_le_two_pow (ℓ n); omega
    exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hℓsq : (ℓ n + 2) ^ 2 ≤ 4 * M ^ 2 * (p n + 1) ^ 2 := by
    have hb : ℓ n + 2 ≤ 2 * (cp + 1) * (p n + 1) := by nlinarith only [hℓn]
    calc (ℓ n + 2) ^ 2 ≤ (2 * (cp + 1) * (p n + 1)) ^ 2 := Nat.pow_le_pow_left hb 2
      _ = 4 * (cp + 1) ^ 2 * (p n + 1) ^ 2 := by ring
      _ ≤ 4 * M ^ 2 * (p n + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hM_ge_cp 2))
  have hinner : n + (ℓ n + 2) ^ 2 + (ct * t n + ct) ≤ 8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 := by
    have h1 : n + (ct * t n + ct) ≤ 2 * M * (t n + 1) := by
      have hct1 : ct * t n + ct ≤ (ct + 1) * (t n + 1) := by nlinarith only []
      have hct2 := Nat.mul_le_mul_right (t n + 1) hM_ge_ct
      have hnM : n ≤ M * (t n + 1) :=
        (hpn.trans (hptn.trans (Nat.le_succ _))).trans (Nat.le_mul_of_pos_left _ hM1)
      linarith only [hct1, hct2, hnM]
    have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hM1
    have hp2 : 1 ≤ (p n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hA : 2 * M * (t n + 1) ≤ 2 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM2)).trans (Nat.le_mul_of_pos_right _ hp2)
    have hB : 4 * M ^ 2 * (p n + 1) ^ 2 ≤ 4 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    set X := M ^ 2 * (t n + 1) * (p n + 1) ^ 2
    have h2x : 2 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 = 2 * X := by dsimp only [X]; ring
    have h4x : 4 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 = 4 * X := by dsimp only [X]; ring
    have h8x : 8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 = 8 * X := by dsimp only [X]; ring
    linarith only [h1, hℓsq, hA, hB, h2x, h4x, h8x, Nat.zero_le X]
  have hmid : (2 ^ ℓ n + 1) * (n + (ℓ n + 2) ^ 2 + (ct * t n + ct)) ≤
      8 * M ^ 2 * ((t n + 1) * 2 ^ ((cp + 2) * p n + (cp + 3))) := by
    calc _ ≤ 2 ^ (cp * p n + (cp + 1)) * (8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2) :=
          Nat.mul_le_mul h2ℓ hinner
      _ ≤ 2 ^ (cp * p n + (cp + 1)) * (8 * M ^ 2 * (t n + 1) * 2 ^ (2 * p n + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (unifSmall_poly_le_exp (p n) 2))
      _ = 8 * M ^ 2 * ((t n + 1) * 2 ^ ((cp + 2) * p n + (cp + 3))) := by
          rw [show (cp + 2) * p n + (cp + 3) = (cp * p n + (cp + 1)) + (2 * p n + 2) by ring,
            pow_add]; ring
  have henc : (ℓ n + 1) ^ de ≤ M ^ de * 2 ^ (de * p n + de) := by
    have h1 : ℓ n + 1 ≤ M * (p n + 1) :=
      (by nlinarith only [hℓn] : ℓ n + 1 ≤ (cp + 1) * (p n + 1)).trans
        (Nat.mul_le_mul_right _ hM_ge_cp)
    calc (ℓ n + 1) ^ de ≤ (M * (p n + 1)) ^ de := Nat.pow_le_pow_left h1 de
      _ = M ^ de * (p n + 1) ^ de := mul_pow ..
      _ ≤ M ^ de * 2 ^ (de * p n + de) := Nat.mul_le_mul_left _ (unifSmall_poly_le_exp (p n) de)
  have hM_le1 : M ≤ M ^ (de + 2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ de + 2)
  have hM_le2 : M ^ 2 ≤ M ^ (de + 2) := Nat.pow_le_pow_right hM1 (by omega)
  have hM_led : M ^ de ≤ M ^ (de + 2) := Nat.pow_le_pow_right hM1 (by omega)
  have hpow1 : 2 ^ ((cp + 2) * p n + (cp + 3)) ≤ 2 ^ ((cp + de + 2) * p n + (cp + de + 3)) :=
    Nat.pow_le_pow_right (by decide) (by nlinarith only [])
  have hpow2 : 2 ^ (de * p n + de) ≤ 2 ^ ((cp + de + 2) * p n + (cp + de + 3)) :=
    Nat.pow_le_pow_right (by decide) (by nlinarith only [])
  have hpow0 : 1 ≤ 2 ^ ((cp + de + 2) * p n + (cp + de + 3)) := Nat.one_le_two_pow
  dsimp only [unifSmallT_cw]; rw [hlen_z, hTv]
  have hnt : n ≤ M * (t n + 1) :=
    (hpn.trans (hptn.trans (Nat.le_succ _))).trans (Nat.le_mul_of_pos_left _ hM1)
  set Y := M ^ (de + 2) * ((t n + 1) * 2 ^ ((cp + de + 2) * p n + (cp + de + 3)))
  have h1 : n + Tℓ (List.ofFn z) ≤ 2 * Y := by
    have h1a : n + Tℓ (List.ofFn z) ≤ 2 * M * (t n + 1) := by linarith only [hnt, hTℓz]
    have h1b := h1a.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM_le1)
      (Nat.le_mul_of_pos_right _ hpow0))
    have heq : 2 * M ^ (de + 2) * ((t n + 1) * 2 ^ ((cp + de + 2) * p n + (cp + de + 3))) =
        2 * Y := by dsimp only [Y]; ring
    exact heq ▸ h1b
  have h2 : (2 ^ ℓ n + 1) * (n + (ℓ n + 2) ^ 2 + (ct * t n + ct)) ≤ 8 * Y := by
    have h2b := hmid.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hM_le2)
      (Nat.mul_le_mul_left _ hpow1))
    have heq : 8 * M ^ (de + 2) * ((t n + 1) * 2 ^ ((cp + de + 2) * p n + (cp + de + 3))) =
        8 * Y := by dsimp only [Y]; ring
    exact heq ▸ h2b
  have h3 : (ℓ n + 1) ^ de ≤ Y :=
    henc.trans (Nat.mul_le_mul hM_led (hpow2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  have h16 : 16 * M ^ (de + 2) * ((t n + 1) * 2 ^ ((cp + de + 2) * p n + (cp + de + 3))) =
      16 * Y := by dsimp only [Y]; ring
  rw [h16]; linarith only [h1, h2, h3, Nat.zero_le Y]

private theorem unifSmallT_outer_bound {t p ℓ : ℕ → ℕ} (E : EfficientBinaryECC)
    {Tℓ : List Bool → ℕ} {Tv : List Bool × List Bool → ℕ} {ct cp de dChk M : ℕ}
    (hp_ge : ∀ n, n ≤ p n) (hℓ_le : ∀ n, ℓ n ≤ cp * p n + cp)
    (hM1 : 1 ≤ M) (hM64 : 64 ≤ M)
    {n : ℕ} {S : List (List Bool × Bool)}
    (hM_ge_Ecp_p1 : (E.rateConst + 1) * (cp + 1) * (p n + 1) ≤ M * (p n + 1))
    (hCOut_le : (encPair encUnary encSample (idxBits E ℓ n, S)).length ≤ 2 * M * (p n + 1) ^ 2)
    (hT_cw_bd : ∀ z : BitString n, unifSmallT_cw t ℓ Tℓ Tv ct de (List.ofFn z) ≤
      16 * M ^ (de + 2) * ((t n + 1) * 2 ^ ((cp + de + 2) * p n + (cp + de + 3)))) :
    let Ebig := 2 ^ ((cp + de + 2 * dChk + 2) * p n + (cp + de + 6 * dChk + 5))
    (Finset.univ.sup fun z : BitString n =>
      unifSmallT_outer E t ℓ Tℓ Tv ct de dChk ((idxBits E ℓ n, S), List.ofFn z)) ≤
      32 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) := by
  intro Ebig
  have hpn := hp_ge n; have hℓn := hℓ_le n
  refine Finset.sup_le fun z _ => ?_
  dsimp only [unifSmallT_outer]
  have hlen_z : (List.ofFn z).length = n := List.length_ofFn
  have hpair_le : (encPair (encPair encUnary encSample) encBits
      ((idxBits E ℓ n, S), List.ofFn z)).length ≤ 5 * M * (p n + 1) ^ 2 := by
    simp only [length_encPair, encBits_apply, hlen_z]
    have hn_p2 : n ≤ (p n + 1) ^ 2 :=
      (hpn.trans (Nat.le_succ _)).trans (Nat.le_self_pow (by decide) _)
    have h2M : 2 * (p n + 1) ^ 2 ≤ M * (p n + 1) ^ 2 :=
      Nat.mul_le_mul_right _ ((by decide : 2 ≤ 64).trans hM64)
    have hp2_1 : 1 ≤ (p n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2eq : 2 * M * (p n + 1) ^ 2 = 2 * (M * (p n + 1) ^ 2) := by ring
    have h5eq : 5 * M * (p n + 1) ^ 2 = 5 * (M * (p n + 1) ^ 2) := by ring
    simp only [length_encPair, encUnary_apply, List.length_replicate] at hCOut_le ⊢
    linarith only [hCOut_le, hn_p2, h2M, hp2_1, h2eq, h5eq]
  have hchk_base : 4 * (encPair encUnary encSample (idxBits E ℓ n, S)).length +
      2 * (E.rateConst * ℓ n) + 10 ≤ 12 * M * (p n + 1) ^ 2 := by
    have hEℓ : E.rateConst * ℓ n ≤ M * (p n + 1) ^ 2 := by
      have ha : E.rateConst * ℓ n ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := by
        have := Nat.mul_le_mul_left E.rateConst hℓn; nlinarith only [this]
      exact ha.trans (hM_ge_Ecp_p1.trans (Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) _)))
    have hp2_1 : 1 ≤ (p n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h10M : 10 ≤ M * (p n + 1) ^ 2 :=
      ((by decide : 10 ≤ 64).trans hM64).trans (Nat.le_mul_of_pos_right _ hp2_1)
    have h2eq : 2 * M * (p n + 1) ^ 2 = 2 * (M * (p n + 1) ^ 2) := by ring
    have h12eq : 12 * M * (p n + 1) ^ 2 = 12 * (M * (p n + 1) ^ 2) := by ring
    linarith only [hCOut_le, hEℓ, h10M, h2eq, h12eq]
  set Y := M ^ (de + dChk + 2) * ((t n + 1) * Ebig)
  have hchk_pow : (4 * (encPair encUnary encSample (idxBits E ℓ n, S)).length +
      2 * (E.rateConst * ℓ n) + 10) ^ dChk ≤ Y := by
    have h1 : (12 * M * (p n + 1) ^ 2) ^ dChk = 12 ^ dChk * M ^ dChk * ((p n + 1) ^ 2) ^ dChk :=
      by rw [mul_pow, mul_pow]
    have h2 : 12 ^ dChk ≤ 2 ^ (4 * dChk) :=
      (Nat.pow_le_pow_left (by decide : 12 ≤ 2 ^ 4) dChk).trans_eq (pow_mul ..).symm
    have h3 : ((p n + 1) ^ 2) ^ dChk ≤ 2 ^ (2 * dChk * p n + 2 * dChk) := by
      rw [← pow_mul]; exact unifSmall_poly_le_exp (p n) (2 * dChk)
    have h4 : M ^ dChk ≤ M ^ (de + dChk + 2) := Nat.pow_le_pow_right hM1 (by omega)
    have h5 : 2 ^ (2 * dChk * p n + 6 * dChk) ≤ Ebig :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [])
    calc _ ≤ (12 * M * (p n + 1) ^ 2) ^ dChk := Nat.pow_le_pow_left hchk_base dChk
      _ = 12 ^ dChk * M ^ dChk * ((p n + 1) ^ 2) ^ dChk := h1
      _ ≤ 2 ^ (4 * dChk) * M ^ (de + dChk + 2) * 2 ^ (2 * dChk * p n + 2 * dChk) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2 h4) h3
      _ = M ^ (de + dChk + 2) * 2 ^ (2 * dChk * p n + 6 * dChk) := by
          rw [show 2 * dChk * p n + 6 * dChk = 4 * dChk + (2 * dChk * p n + 2 * dChk) by ring,
            pow_add]; ring
      _ ≤ Y := Nat.mul_le_mul_left _ (h5.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hpair_exp : 5 * M * (p n + 1) ^ 2 ≤ 5 * Y := by
    have hMle : M ≤ M ^ (de + dChk + 2) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ de + dChk + 2)
    have hpow : (p n + 1) ^ 2 ≤ Ebig :=
      (unifSmall_poly_le_exp (p n) 2).trans
        (Nat.pow_le_pow_right (by decide) (by nlinarith only []))
    have h1 : 5 * M * (p n + 1) ^ 2 ≤ 5 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 5 hMle)
        (hpow.trans (Nat.le_mul_of_pos_left Ebig (Nat.succ_pos (t n))))
    have heq : 5 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) = 5 * Y := by dsimp only [Y]; ring
    exact h1.trans_eq heq
  have hcw_exp : unifSmallT_cw t ℓ Tℓ Tv ct de (List.ofFn z) ≤ 16 * Y := by
    have hMle : M ^ (de + 2) ≤ M ^ (de + dChk + 2) := Nat.pow_le_pow_right hM1 (by omega)
    have hpow : 2 ^ ((cp + de + 2) * p n + (cp + de + 3)) ≤ Ebig :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [])
    have h1 := (hT_cw_bd z).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hMle)
      (Nat.mul_le_mul_left _ hpow))
    have heq : 16 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) = 16 * Y := by dsimp only [Y]; ring
    exact h1.trans_eq heq
  have h32Y : 32 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) = 32 * Y := by dsimp only [Y]; ring
  rw [hlen_z, h32Y]
  linarith only [hpair_le, hpair_exp, hcw_exp, hchk_pow, Nat.zero_le Y]

private theorem unifSmallT_learn_bound {t p ℓ : ℕ → ℕ} (E : EfficientBinaryECC)
    {Tℓ : List Bool → ℕ} {Tv : List Bool × List Bool → ℕ} {ct cp de dChk dEv Cm : ℕ}
    (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n) (hℓ_le : ∀ n, ℓ n ≤ cp * p n + cp)
    (htime : ∀ a w, w.length = ℓ (encBits a).length →
      (encBits a).length + Tℓ a + Tv (a, w) ≤ ct * t (encBits a).length + ct)
    {n : ℕ} {S : List (List Bool × Bool)} {r : List Bool}
    (hS_le : S.length ≤ Cm * (n + 1) + Cm)
    (hdimS : ∀ e ∈ S, e.1.length = unifDim E ℓ n) (hr : r.length = 0) :
    let c := cp + de + 6 * dChk + 3 * dEv + 16
    let M := 64 * ((Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1)) + 64
    let K := 64 * M ^ (de + dChk + dEv + 4) + 64
    unifSmallT_learn E t ℓ Tℓ Tv ct de dChk ((n, S), r) ≤
      K * ((t n + 1) * 2 ^ (c * p n + c)) + K := by
  intro c M K
  have hM1 : 1 ≤ M := (by decide : 1 ≤ 64).trans (Nat.le_add_left 64 _)
  have hM64 : 64 ≤ M := Nat.le_add_left 64 _
  have hK_ge_Mpow : ∀ r' ≤ de + dChk + dEv + 4, 64 * M ^ r' ≤ K := fun r' hr' =>
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right hM1 hr')).trans (Nat.le_add_right _ 64)
  have hpow_mon : ∀ {a b : ℕ}, a ≤ c → b ≤ c → 2 ^ (a * p n + b) ≤ 2 ^ (c * p n + c) :=
    fun ha hb => Nat.pow_le_pow_right (by decide) (by nlinarith only [ha, hb])
  have hpn := hp_ge n; have hptn := hpt n; have hℓn := hℓ_le n
  have hM_ge_Ecp : 4 * ((E.rateConst + 1) * (cp + 1)) ≤ M := by
    have hpos : 0 < (Cm + 1) * (ct + 1) := by positivity
    have h1 : (E.rateConst + 1) * (cp + 1) ≤
        (Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1) := by
      calc (E.rateConst + 1) * (cp + 1)
          ≤ ((E.rateConst + 1) * (cp + 1)) * ((Cm + 1) * (ct + 1)) :=
            Nat.le_mul_of_pos_right _ hpos
        _ = (Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1) := by ring
    exact (Nat.mul_le_mul (by decide : 4 ≤ 64) h1).trans (Nat.le_add_right _ 64)
  have hM_ge_Ecp_p : 4 * ((E.rateConst + 1) * (cp + 1) * (p n + 1)) ≤ M * (p n + 1) := by
    have h := Nat.mul_le_mul_right (p n + 1) hM_ge_Ecp
    have heq : 4 * ((E.rateConst + 1) * (cp + 1)) * (p n + 1) =
        4 * ((E.rateConst + 1) * (cp + 1) * (p n + 1)) := by ring
    exact heq ▸ h
  have hM_ge_Ecp_p1 : (E.rateConst + 1) * (cp + 1) * (p n + 1) ≤ M * (p n + 1) :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hM_ge_Ecp_p
  have hM_ge_ct : ct + 1 ≤ M := by
    have h1 : ct + 1 ≤ (Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact (h1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))).trans (Nat.le_add_right _ 64)
  have hM_ge_cp : cp + 1 ≤ M := by
    have hpos : 0 < (Cm + 1) * (E.rateConst + 1) * (ct + 1) := by positivity
    have h1 : cp + 1 ≤ (Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1) := by
      calc cp + 1 ≤ (cp + 1) * ((Cm + 1) * (E.rateConst + 1) * (ct + 1)) :=
            Nat.le_mul_of_pos_right _ hpos
        _ = (Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1) := by ring
    exact (h1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))).trans (Nat.le_add_right _ 64)
  have hd : unifDim E ℓ n ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := by
    have hsz : idxBits E ℓ n ≤ E.rateConst * ℓ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have hmul := Nat.mul_le_mul_left E.rateConst hℓn
    unfold unifDim; nlinarith only [hsz, hmul, hpn]
  have hS_len : (encSample S).length ≤ M * (p n + 1) ^ 2 := by
    have hlen1 := length_encList_le encExample S (b := 2 * unifDim E ℓ n + 2) fun e he => by
      have := hdimS e he
      rw [length_encExample]; omega
    have h45 : 2 * (2 * unifDim E ℓ n + 2) + 1 ≤
        9 * ((E.rateConst + 1) * (cp + 1) * (p n + 1)) := by
      have h1 : 1 ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) :=
        Nat.succ_le_of_lt (by positivity)
      linarith only [hd, h1]
    have hm1 : S.length ≤ 2 * (Cm + 1) * (p n + 1) := by nlinarith only [hS_le, hpn]
    have hcoef : 18 * (Cm + 1) * (E.rateConst + 1) * (cp + 1) ≤ M := by
      have h1 : (Cm + 1) * (E.rateConst + 1) * (cp + 1) ≤
          (Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h2 := Nat.mul_le_mul (by decide : 18 ≤ 64) h1
      have heq : 18 * ((Cm + 1) * (E.rateConst + 1) * (cp + 1)) =
          18 * (Cm + 1) * (E.rateConst + 1) * (cp + 1) := by ring
      exact (heq ▸ h2).trans (Nat.le_add_right _ 64)
    calc (encSample S).length ≤ S.length * (2 * (2 * unifDim E ℓ n + 2) + 1) := hlen1
      _ ≤ (2 * (Cm + 1) * (p n + 1)) * (9 * ((E.rateConst + 1) * (cp + 1) * (p n + 1))) :=
          Nat.mul_le_mul hm1 h45
      _ = (18 * (Cm + 1) * (E.rateConst + 1) * (cp + 1)) * (p n + 1) ^ 2 := by ring
      _ ≤ M * (p n + 1) ^ 2 := Nat.mul_le_mul_right _ hcoef
  have hLin_le : (encLearnIn ((n, S), r)).length ≤ 3 * M * (p n + 1) ^ 2 := by
    rw [length_encLearnIn, hr]
    have hp2_1 : 1 ≤ (p n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hn_p2 : n ≤ (p n + 1) ^ 2 :=
      (hpn.trans (Nat.le_succ _)).trans (Nat.le_self_pow (by decide) _)
    have h7M : 7 * (p n + 1) ^ 2 ≤ M * (p n + 1) ^ 2 :=
      Nat.mul_le_mul_right _ ((by decide : 7 ≤ 64).trans hM64)
    have h3eq : 3 * M * (p n + 1) ^ 2 = 3 * (M * (p n + 1) ^ 2) := by ring
    linarith only [hS_len, hp2_1, hn_p2, h7M, h3eq]
  have hCOut_le : (encPair encUnary encSample (idxBits E ℓ n, S)).length ≤ 2 * M * (p n + 1) ^ 2 :=
    by
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    have hk : idxBits E ℓ n ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := by
      rw [idxBits_eq_size]
      have h1 := Nat.size_le.mpr (Nat.lt_two_pow_self (n := E.rateConst * ℓ n))
      have h2 := Nat.mul_le_mul_left E.rateConst hℓn
      nlinarith only [h1, h2]
    have h1 : 2 * idxBits E ℓ n + 1 ≤ M * (p n + 1) ^ 2 := by
      have h2 : p n + 1 ≤ (p n + 1) ^ 2 := Nat.le_self_pow (by decide) _
      have h4 := Nat.mul_le_mul_left M h2
      have h5 : 1 ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := Nat.succ_le_of_lt (by positivity)
      linarith only [hk, hM_ge_Ecp_p, h4, h5]
    have h2eq : 2 * M * (p n + 1) ^ 2 = 2 * (M * (p n + 1) ^ 2) := by ring
    linarith only [hS_len, h1, h2eq]
  have hTℓ_rep : Tℓ (List.replicate n true) ≤ M * (t n + 1) := by
    have h0 := htime (List.replicate n true) (List.replicate (ℓ n) false) (by simp [encBits_apply])
    simp only [encBits_apply, List.length_replicate] at h0
    have h1 : ct * t n + ct ≤ (ct + 1) * (t n + 1) := by nlinarith only []
    exact (by linarith only [h0, h1] : Tℓ (List.replicate n true) ≤ (ct + 1) * (t n + 1)).trans
      (Nat.mul_le_mul_right _ hM_ge_ct)
  have hTk_bd : (encLearnIn ((n, S), r)).length + Tℓ (List.replicate n true) + ℓ n +
      E.rateConst * ℓ n ≤ 5 * M * ((t n + 1) * (p n + 1) ^ 2) := by
    have h1 : ℓ n + E.rateConst * ℓ n ≤ M * (p n + 1) ^ 2 := by
      have ha : ℓ n + E.rateConst * ℓ n ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := by
        have := Nat.mul_le_mul_left (E.rateConst + 1) hℓn; nlinarith only [this]
      exact ha.trans (hM_ge_Ecp_p1.trans (Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) _)))
    have hp2_1 : 1 ≤ (p n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hA : M * (p n + 1) ^ 2 ≤ M * ((t n + 1) * (p n + 1) ^ 2) :=
      Nat.mul_le_mul_left M (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hB : M * (t n + 1) ≤ M * ((t n + 1) * (p n + 1) ^ 2) :=
      Nat.mul_le_mul_left M (Nat.le_mul_of_pos_right _ hp2_1)
    have h3eq : 3 * M * (p n + 1) ^ 2 = 3 * (M * (p n + 1) ^ 2) := by ring
    have h5eq : 5 * M * ((t n + 1) * (p n + 1) ^ 2) = 5 * (M * ((t n + 1) * (p n + 1) ^ 2)) := by
      ring
    linarith only [hLin_le, hTℓ_rep, h1, hA, hB, h3eq, h5eq]
  have hT_cw_bd : ∀ z : BitString n, unifSmallT_cw t ℓ Tℓ Tv ct de (List.ofFn z) ≤
      16 * M ^ (de + 2) * ((t n + 1) * 2 ^ ((cp + de + 2) * p n + (cp + de + 3))) :=
    unifSmallT_cw_bound hp_ge hpt hℓ_le htime hM1 hM_ge_ct hM_ge_cp n
  have hSup_cw : (Finset.univ.sup fun z : BitString n =>
      unifSmallT_cw t ℓ Tℓ Tv ct de (List.ofFn z)) ≤
      16 * M ^ (de + 2) * ((t n + 1) * 2 ^ ((cp + de + 2) * p n + (cp + de + 3))) :=
    Finset.sup_le fun z _ => hT_cw_bd z
  set Ebig := 2 ^ ((cp + de + 2 * dChk + 2) * p n + (cp + de + 6 * dChk + 5))
  have hSup_out : (Finset.univ.sup fun z : BitString n =>
      unifSmallT_outer E t ℓ Tℓ Tv ct de dChk ((idxBits E ℓ n, S), List.ofFn z)) ≤
      32 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) :=
    unifSmallT_outer_bound E hp_ge hℓ_le hM1 hM64 hM_ge_Ecp_p1 hCOut_le hT_cw_bd
  have hM_le : M ≤ M ^ (de + dChk + 2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ de + dChk + 2)
  have hM2_le : M ^ (de + 2) ≤ M ^ (de + dChk + 2) := Nat.pow_le_pow_right hM1 (by omega)
  have hp2_E : (p n + 1) ^ 2 ≤ Ebig :=
    (unifSmall_poly_le_exp (p n) 2).trans (Nat.pow_le_pow_right (by decide) (by nlinarith only []))
  have hn2_E : (n + 2) ^ 2 ≤ 4 * (p n + 1) ^ 2 := by
    have : n + 2 ≤ 2 * (p n + 1) := by omega
    calc (n + 2) ^ 2 ≤ (2 * (p n + 1)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 4 * (p n + 1) ^ 2 := by ring
  have hinner : (encPair encUnary encSample (idxBits E ℓ n, S)).length + (n + 2) ^ 2 +
      (Finset.univ.sup fun z : BitString n =>
        unifSmallT_outer E t ℓ Tℓ Tv ct de dChk ((idxBits E ℓ n, S), List.ofFn z)) ≤
      40 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) := by
    set Q := M * (p n + 1) ^ 2
    have h4M : 4 * (p n + 1) ^ 2 ≤ 4 * Q :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hM1)).trans_eq (by dsimp only [Q]; ring)
    have h2Q : 2 * M * (p n + 1) ^ 2 = 2 * Q := by dsimp only [Q]; ring
    have h6Q : 6 * M * (p n + 1) ^ 2 = 6 * Q := by dsimp only [Q]; ring
    have h1 : (encPair encUnary encSample (idxBits E ℓ n, S)).length + (n + 2) ^ 2 ≤
        6 * M * (p n + 1) ^ 2 := by linarith only [hCOut_le, hn2_E, h4M, h2Q, h6Q]
    set Y := M ^ (de + dChk + 2) * ((t n + 1) * Ebig)
    have h2 : 6 * M * (p n + 1) ^ 2 ≤ 6 * Y := by
      have ha : 6 * M * (p n + 1) ^ 2 ≤ 6 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 6 hM_le)
          (hp2_E.trans (Nat.le_mul_of_pos_left Ebig (Nat.succ_pos (t n))))
      have heq : 6 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) = 6 * Y := by dsimp only [Y]; ring
      exact ha.trans_eq heq
    have h32Y : 32 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) = 32 * Y := by dsimp only [Y]; ring
    have h40Y : 40 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig) = 40 * Y := by dsimp only [Y]; ring
    rw [h40Y]; linarith only [h1, h2, hSup_out, h32Y, Nat.zero_le Y]
  have h2n : 2 ^ n + 1 ≤ 2 ^ (p n + 1) := by
    have h1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
      rw [pow_succ']; have := @Nat.one_le_two_pow n; omega
    exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  set Z := M ^ (de + dChk + 2) * ((t n + 1) * 2 ^ (c * p n + c))
  have hloop : (2 ^ n + 1) * ((encPair encUnary encSample (idxBits E ℓ n, S)).length + (n + 2) ^ 2 +
      (Finset.univ.sup fun z : BitString n =>
        unifSmallT_outer E t ℓ Tℓ Tv ct de dChk ((idxBits E ℓ n, S), List.ofFn z))) ≤ 40 * Z := by
    have h1 : (2 ^ n + 1) * ((encPair encUnary encSample (idxBits E ℓ n, S)).length + (n + 2) ^ 2 +
        (Finset.univ.sup fun z : BitString n =>
          unifSmallT_outer E t ℓ Tℓ Tv ct de dChk ((idxBits E ℓ n, S), List.ofFn z))) ≤
        40 * M ^ (de + dChk + 2) * ((t n + 1) * 2 ^ (c * p n + c)) := by
      calc _ ≤ 2 ^ (p n + 1) * (40 * M ^ (de + dChk + 2) * ((t n + 1) * Ebig)) :=
            Nat.mul_le_mul h2n hinner
        _ = 40 * M ^ (de + dChk + 2) * ((t n + 1) * (2 ^ (p n + 1) * Ebig)) := by ring
        _ = 40 * M ^ (de + dChk + 2) * ((t n + 1) *
              2 ^ ((cp + de + 2 * dChk + 3) * p n + (cp + de + 6 * dChk + 6))) := by
            dsimp only [Ebig]; rw [← pow_add]; congr 3; ring
        _ ≤ 40 * M ^ (de + dChk + 2) * ((t n + 1) * 2 ^ (c * p n + c)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (hpow_mon (a := cp + de + 2 * dChk + 3) (b := cp + de + 6 * dChk + 6)
                (by dsimp only [c]; omega) (by dsimp only [c]; omega)))
    have heq : 40 * M ^ (de + dChk + 2) * ((t n + 1) * 2 ^ (c * p n + c)) = 40 * Z := by
      dsimp only [Z]; ring
    exact h1.trans_eq heq
  have hTk_exp : (encLearnIn ((n, S), r)).length + Tℓ (List.replicate n true) + ℓ n +
      E.rateConst * ℓ n ≤ 5 * Z := by
    have hp2_c : (p n + 1) ^ 2 ≤ 2 ^ (c * p n + c) :=
      (unifSmall_poly_le_exp (p n) 2).trans
        (hpow_mon (a := 2) (b := 2) (by dsimp only [c]; omega) (by dsimp only [c]; omega))
    have h1 := hTk_bd.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 5 hM_le)
      (Nat.mul_le_mul_left _ hp2_c))
    have heq : 5 * M ^ (de + dChk + 2) * ((t n + 1) * 2 ^ (c * p n + c)) = 5 * Z := by
      dsimp only [Z]; ring
    exact h1.trans_eq heq
  have hSup_exp : (Finset.univ.sup fun z : BitString n =>
      unifSmallT_cw t ℓ Tℓ Tv ct de (List.ofFn z)) ≤ 16 * Z := by
    have h1 := hSup_cw.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hM2_le)
      (Nat.mul_le_mul_left _
        (hpow_mon (a := cp + de + 2) (b := cp + de + 3)
          (by dsimp only [c]; omega) (by dsimp only [c]; omega))))
    have heq : 16 * M ^ (de + dChk + 2) * ((t n + 1) * 2 ^ (c * p n + c)) = 16 * Z := by
      dsimp only [Z]; ring
    exact h1.trans_eq heq
  have hK64 : 64 * M ^ (de + dChk + 2) ≤ K := hK_ge_Mpow (de + dChk + 2) (by linarith only [])
  have hsum : unifSmallT_learn E t ℓ Tℓ Tv ct de dChk ((n, S), r) ≤ 64 * Z := by
    dsimp only [unifSmallT_learn]
    linarith only [hTk_exp, hloop, hSup_exp, Nat.zero_le Z]
  have h64eq : 64 * Z = (64 * M ^ (de + dChk + 2)) * ((t n + 1) * 2 ^ (c * p n + c)) := by
    dsimp only [Z]; ring
  exact hsum.trans ((h64eq.trans_le (Nat.mul_le_mul_right _ hK64)).trans (Nat.le_add_right ..))

/-- **Small-sample `2^{O(p(n))}`-time learner for `U_{L,V}`** (`extensions.tex:39`): for every
`ε, δ > 0`, learns `U_{L,V}` over every distribution using `⌈(n * log 2 + log (1 / δ)) / ε⌉₊`
samples (`O(n / ε)`) in time `O((t n + 1) * 2^{O(p n)})`. -/
theorem unifCertConceptClass_small_samples_learner {t p ℓ : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L)
    (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    ∃ (alg : CompPACLearner (unifDim E ℓ)) (c : ℕ),
      (∀ n, alg.samples n = ⌈(n * Real.log 2 + Real.log δ⁻¹) / ε⌉₊) ∧
      alg.RunsInTime (fun n => (t n + 1) * 2 ^ (c * p n + c)) ∧
      alg.LearnsPAC (unifCertConceptClass E V ℓ) ε δ := by
  classical
  obtain ⟨Tℓ, Sℓ, Tv, Sv, ct, cp, hℓ_raw, hV_raw, hℓ_le, htime, -⟩ := hV
  obtain ⟨de, ee, henc_deg⟩ := E.enc_poly.exists_degree
  obtain ⟨dChk, eChk, hchk_deg⟩ := computableInPolyTime_unifCheckConsistent.exists_degree
  obtain ⟨dEv, _, hev_deg⟩ := computableInPolyTime_unifSmallEvalFn.exists_degree
  let mFn (n : ℕ) : ℕ := ⌈(n * Real.log 2 + Real.log δ⁻¹) / ε⌉₊
  let alg : CompPACLearner (unifDim E ℓ) :=
    { samples := mFn
      coins := fun _ => 0
      learn := unifSmallLearnFn E V ℓ
      evalHyp := unifSmallEvalFn }
  have hlearn_inO := unifSmallLearnFn_computableInO E hℓ_raw hV_raw htime henc_deg hchk_deg
  let c : ℕ := cp + de + 6 * dChk + 3 * dEv + 16
  have hpow_mon : ∀ {a b : ℕ}, a ≤ c → b ≤ c → ∀ n, 2 ^ (a * p n + b) ≤ 2 ^ (c * p n + c) :=
    fun ha hb n => Nat.pow_le_pow_right (by decide) (by nlinarith only [ha, hb])
  have hmFn_lin : ∃ Cm : ℕ, ∀ n, mFn n ≤ Cm * (n + 1) + Cm := by
    refine ⟨⌈(Real.log 2 + |Real.log δ⁻¹|) / ε⌉₊ + 1, fun n => ?_⟩
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : (n : ℝ) * Real.log 2 + Real.log δ⁻¹ ≤
        ((n : ℝ) + 1) * (Real.log 2 + |Real.log δ⁻¹|) := by
      have habs : Real.log δ⁻¹ ≤ |Real.log δ⁻¹| := le_abs_self _
      have habs0 : 0 ≤ |Real.log δ⁻¹| := abs_nonneg _
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith only [hlog2, habs, habs0, hn0]
    have h2 : ((n : ℝ) * Real.log 2 + Real.log δ⁻¹) / ε ≤
        ((n : ℝ) + 1) * ((Real.log 2 + |Real.log δ⁻¹|) / ε) := by
      have heq : ((n : ℝ) + 1) * ((Real.log 2 + |Real.log δ⁻¹|) / ε) =
          (((n : ℝ) + 1) * (Real.log 2 + |Real.log δ⁻¹|)) / ε := by ring
      rw [heq]; exact div_le_div_of_nonneg_right h1 hε0.le
    have hceil : (Real.log 2 + |Real.log δ⁻¹|) / ε ≤
        (⌈(Real.log 2 + |Real.log δ⁻¹|) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((n : ℝ) * Real.log 2 + Real.log δ⁻¹) / ε ≤
        (((⌈(Real.log 2 + |Real.log δ⁻¹|) / ε⌉₊ + 1) * (n + 1) +
          (⌈(Real.log 2 + |Real.log δ⁻¹|) / ε⌉₊ + 1) : ℕ) : ℝ) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith only [h2, hmul, hn0]
    exact Nat.ceil_le.mpr h3
  obtain ⟨Cm, hCm⟩ := hmFn_lin
  have hRuns : alg.RunsInTime (fun n => (t n + 1) * 2 ^ (c * p n + c)) := by
    have hcoins_inO : ComputableInO alg.coins encUnary encUnary (fun n => (encUnary n).length)
        (fun n => (encUnary n).length) :=
      ComputableInO.const (encIn := encUnary) (encMid := encUnary) 0
    set M := 64 * ((Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1)) + 64
    set K := 64 * M ^ (de + dChk + dEv + 4) + 64
    have hM1 : 1 ≤ M := (by decide : 1 ≤ 64).trans (Nat.le_add_left 64 _)
    have hK_ge_Mpow : ∀ r ≤ de + dChk + dEv + 4, 64 * M ^ r ≤ K := fun r hr =>
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right hM1 hr)).trans (Nat.le_add_right _ 64)
    have hdim_bd : ∀ n, unifDim E ℓ n ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := fun n => by
      have hsz : idxBits E ℓ n ≤ E.rateConst * ℓ n := Nat.size_le.mpr Nat.lt_two_pow_self
      have hmul := Nat.mul_le_mul_left E.rateConst (hℓ_le n)
      have hpn := hp_ge n
      unfold unifDim; nlinarith only [hsz, hmul, hpn]
    have hM_ge_Ecp : 4 * ((E.rateConst + 1) * (cp + 1)) ≤ M := by
      have hpos : 0 < (Cm + 1) * (ct + 1) := by positivity
      have h1 : (E.rateConst + 1) * (cp + 1) ≤
          (Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1) := by
        calc (E.rateConst + 1) * (cp + 1)
            ≤ ((E.rateConst + 1) * (cp + 1)) * ((Cm + 1) * (ct + 1)) :=
              Nat.le_mul_of_pos_right _ hpos
          _ = (Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1) := by ring
      exact (Nat.mul_le_mul (by decide : 4 ≤ 64) h1).trans (Nat.le_add_right _ 64)
    have hM_ge_Ecp_p : ∀ n, 4 * ((E.rateConst + 1) * (cp + 1) * (p n + 1)) ≤ M * (p n + 1) := by
      intro n
      have h := Nat.mul_le_mul_right (p n + 1) hM_ge_Ecp
      have heq : 4 * ((E.rateConst + 1) * (cp + 1)) * (p n + 1) =
          4 * ((E.rateConst + 1) * (cp + 1) * (p n + 1)) := by ring
      exact heq ▸ h
    have hM_ge_Ecp_p1 : ∀ n, (E.rateConst + 1) * (cp + 1) * (p n + 1) ≤ M * (p n + 1) :=
      fun n => (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (hM_ge_Ecp_p n)
    have hM_ge_Cm : Cm + 1 ≤ M := by
      have hpos : 0 < (E.rateConst + 1) * (cp + 1) * (ct + 1) := by positivity
      have h1 : Cm + 1 ≤ (Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1) := by
        calc Cm + 1 ≤ (Cm + 1) * ((E.rateConst + 1) * (cp + 1) * (ct + 1)) :=
              Nat.le_mul_of_pos_right _ hpos
          _ = (Cm + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1) := by ring
      exact (h1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))).trans (Nat.le_add_right _ 64)
    have hhyp_len : ∀ n S r, (alg.learn ((n, S), r)).length ≤ M * (p n + 1) := by
      intro n S r
      simp only [alg, unifSmallLearnFn, length_encPair, encUnary_apply, List.length_replicate,
        encBits_apply]
      have hk_le : idxBits E ℓ n ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := by
        have h1 : idxBits E ℓ n ≤ E.rateConst * ℓ n := Nat.size_le.mpr Nat.lt_two_pow_self
        have h2 := Nat.mul_le_mul_left E.rateConst (hℓ_le n)
        nlinarith only [h1, h2]
      have hcw_le : (match (if h : ∃ m < 2 ^ n, unifCheckConsistent ((idxBits E ℓ n,
          match lexFirstWitness V ℓ (BitString.binaryWord n m) with
          | none => [] | some w => E.enc w),
          S) = true then some (BitString.binaryWord n (Nat.find h)) else none) with
        | none => ([] : List Bool)
        | some z => match lexFirstWitness V ℓ z with | none => [] | some w => E.enc w).length ≤
          (E.rateConst + 1) * (cp + 1) * (p n + 1) := by
        split_ifs with hex
        · dsimp only
          have hlen_z : (BitString.binaryWord n (Nat.find hex)).length = n :=
            BitString.length_binaryWord (Nat.find_spec hex).1
          cases hw : lexFirstWitness V ℓ (BitString.binaryWord n (Nat.find hex)) with
          | none => exact Nat.zero_le _
          | some w =>
            have hw_len : w.length = ℓ n := by
              have := (lexFirstWitness_eq_some_iff.mp hw).1; rwa [hlen_z] at this
            rw [E.enc_length, hw_len]
            have h2 := Nat.mul_le_mul_left E.rateConst (hℓ_le n)
            nlinarith only [h2]
        · exact Nat.zero_le _
      have hmul := hM_ge_Ecp_p n
      have h1 : 1 ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := Nat.succ_le_of_lt (by positivity)
      linarith only [hk_le, hcw_le, hmul, h1]
    refine ⟨K, _, _, _, _, _, _, hcoins_inO, hlearn_inO, hev_deg.inO, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      have h1 := hCm n; have hpn := hp_ge n; have hptn := hpt n
      have h2 : mFn n ≤ 2 * M * (p n + 1) := by
        have hCm_le : Cm * (n + 1) + Cm ≤ 2 * (Cm + 1) * (p n + 1) := by nlinarith only [hpn]
        have hM2 := Nat.mul_le_mul_right (p n + 1) (Nat.mul_le_mul_left 2 hM_ge_Cm)
        linarith only [h1, hCm_le, hM2]
      have h3 : 2 * M ≤ K := by
        have h1K := hK_ge_Mpow 1 (by linarith only [])
        simp only [pow_one] at h1K; linarith only [h1K, Nat.zero_le M]
      have h4 : p n + 1 ≤ (t n + 1) * 2 ^ (c * p n + c) :=
        (Nat.add_le_add_right hptn 1).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      exact (h2.trans (Nat.mul_le_mul h3 h4)).trans (Nat.le_add_right ..)
    · intro _; exact Nat.zero_le _
    · intro n
      simp only [encUnary_apply, List.length_replicate]
      have h1 : n ≤ (t n + 1) * 2 ^ (c * p n + c) :=
        ((hp_ge n).trans (hpt n)).trans
          ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
      have hK1 : 1 ≤ K := (by decide : 1 ≤ 64).trans (Nat.le_add_left 64 _)
      have hKn : n ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) + K :=
        ((Nat.le_mul_of_pos_left n hK1).trans (Nat.mul_le_mul_left K h1)).trans
          (Nat.le_add_right ..)
      exact ⟨hKn, hKn⟩
    · intro n S r hS hdimS hr
      have hTlearn_bd := unifSmallT_learn_bound (de := de) (dChk := dChk) (dEv := dEv)
        E hp_ge hpt hℓ_le htime (by rw [hS]; exact hCm n) hdimS hr
      have hlen_K : (alg.learn ((n, S), r)).length ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) + K := by
        have hMK : M ≤ K := by
          have h1K := hK_ge_Mpow 1 (by linarith only [])
          simp only [pow_one] at h1K; linarith only [h1K, Nat.zero_le M]
        have hp_le : p n + 1 ≤ (t n + 1) * 2 ^ (c * p n + c) :=
          (Nat.add_le_add_right (hpt n) 1).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
        exact (hhyp_len n S r).trans ((Nat.mul_le_mul hMK hp_le).trans (Nat.le_add_right ..))
      exact ⟨hTlearn_bd, hTlearn_bd, hlen_K⟩
    · intro n S r x _ _ _ hx
      have hlen_hyp := hhyp_len n S r
      have hdim_M : unifDim E ℓ n ≤ M * (p n + 1) := (hdim_bd n).trans (hM_ge_Ecp_p1 n)
      have hev_in_le : (encEvalIn ((n, alg.learn ((n, S), r)), x)).length + 1 ≤
          4 * M * (p n + 1) := by
        rw [length_encEvalIn, hx]
        have hpn := hp_ge n
        have h4M : 4 ≤ M := (by decide : 4 ≤ 64).trans (Nat.le_add_left 64 _)
        have h4n : 4 * n + 4 ≤ M * (p n + 1) := by
          have ha : 4 * n + 4 = 4 * (n + 1) := by ring
          rw [ha]; exact Nat.mul_le_mul h4M (Nat.add_le_add_right hpn 1)
        have h4mul : 4 * M * (p n + 1) = 4 * (M * (p n + 1)) := by ring
        linarith only [hlen_hyp, hdim_M, h4n, h4mul]
      have hpow_ev : ((encEvalIn ((n, alg.learn ((n, S), r)), x)).length + 1) ^ dEv ≤
          K * (((t n + 1) * 2 ^ (c * p n + c) + 1) *
            (Nat.log 2 ((t n + 1) * 2 ^ (c * p n + c) + 1) + 1)) + K := by
        have h4d : 4 ^ dEv ≤ 2 ^ (2 * dEv) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
        have hMd_le : M ^ dEv ≤ K := by
          have h1K := hK_ge_Mpow dEv (by linarith only [])
          linarith only [h1K, Nat.zero_le (M ^ dEv)]
        have hexp_le : (p n + 1) ^ dEv * 2 ^ (2 * dEv) ≤ 2 ^ (c * p n + c) := by
          calc (p n + 1) ^ dEv * 2 ^ (2 * dEv)
              ≤ 2 ^ (dEv * p n + dEv) * 2 ^ (2 * dEv) :=
                Nat.mul_le_mul_right _ (unifSmall_poly_le_exp (p n) dEv)
            _ = 2 ^ (dEv * p n + 3 * dEv) := by rw [← pow_add]; congr 1; ring
            _ ≤ 2 ^ (c * p n + c) :=
              hpow_mon (by dsimp only [c]; linarith only [])
                (by dsimp only [c]; linarith only []) n
        have hbound : ((encEvalIn ((n, alg.learn ((n, S), r)), x)).length + 1) ^ dEv ≤
            K * ((t n + 1) * 2 ^ (c * p n + c)) := by
          calc ((encEvalIn ((n, alg.learn ((n, S), r)), x)).length + 1) ^ dEv
              ≤ (4 * M * (p n + 1)) ^ dEv := Nat.pow_le_pow_left hev_in_le dEv
            _ = M ^ dEv * ((p n + 1) ^ dEv * 4 ^ dEv) := by rw [mul_pow, mul_pow]; ring
            _ ≤ K * ((p n + 1) ^ dEv * 2 ^ (2 * dEv)) :=
                Nat.mul_le_mul hMd_le (Nat.mul_le_mul_left _ h4d)
            _ ≤ K * 2 ^ (c * p n + c) := Nat.mul_le_mul_left K hexp_le
            _ ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) :=
                Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        have hmono : (t n + 1) * 2 ^ (c * p n + c) ≤
            ((t n + 1) * 2 ^ (c * p n + c) + 1) *
              (Nat.log 2 ((t n + 1) * 2 ^ (c * p n + c) + 1) + 1) :=
          (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        exact hbound.trans ((Nat.mul_le_mul_left K hmono).trans (Nat.le_add_right ..))
      exact ⟨hpow_ev, hpow_ev⟩
  exact ⟨alg, c, fun _ => rfl, hRuns, unifSmallLearner_learnsPAC E V hε0 hδ0⟩

end Papers.arxiv_2507_13222
