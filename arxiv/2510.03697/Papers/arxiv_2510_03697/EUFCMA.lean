module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, Paolo Serafino, "A
   Time-Bound Signature Scheme for Blockchains", arXiv:2510.03697v1,
   https://arxiv.org/abs/2510.03697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03697.Defs
public import Papers.arxiv_2510_03697.HashAndConsensus
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import Mathlib.Data.Nat.Size

/-!
# Asymptotic Uniform Strict-PPT EUF-CMA Security of TB-Sig (Theorem 1)

Formalizes Theorem 1 (`main.tex:374-399`) of Benjamin Marsh and Paolo Serafino,
*"A Time-Bound Signature Scheme for Blockchains"* (`arXiv:2510.03697`): under the
discrete-logarithm assumption (`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`), the native
word-level time-bound Schnorr signature scheme `tbSchnorrNativeROMScheme` is EUF-CMA secure in
the random-oracle model (`ROMSignature.EUFCMA`) against all uniform oracle-PPT adversaries—and
in particular against all Algebraic Group Model (AGM) adversaries (`AlgebraicTBForger`).

The proof constructs a uniform strict oracle-PPT reduction `tbToSchnorrForger` translating any
TB-Sig word forger into a vanilla Schnorr word forger via a globally injective polynomial-time
random-oracle relabeling `tbTranslateHash`, then applies
`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme`.

## Main definitions

* `Papers.arxiv_2510_03697.tbTranslateHash`: globally injective polynomial-time translator
  from TB-Sig random-oracle queries to vanilla Schnorr queries.
* `Papers.arxiv_2510_03697.tbSchnorrNativeROMScheme`: native word-level TB-Sig scheme over a
  `PrimeOrderGroupFamily`.
* `Papers.arxiv_2510_03697.tbToSchnorrForger`: uniform oracle-PPT reduction from TB-Sig to
  vanilla Schnorr.
* `Papers.arxiv_2510_03697.AlgebraicTBForger`: an oracle-PPT TB-Sig forger equipped with AGM
  linear-combination representations (`main.tex:335`).

## Main results

* `Papers.arxiv_2510_03697.tbTranslateHash_injective`: global injectivity of
  `tbTranslateHash`.
* `Papers.arxiv_2510_03697.isOraclePPT_tbToSchnorrForger`: polynomial-time efficiency of the
  reduction.
* `Papers.arxiv_2510_03697.discreteLog_implies_tbRom_eufCma`: full uniform strict-PPT ROM
  EUF-CMA security of TB-Sig under `PrimeOrderGroupFamily.DiscreteLog`.
* `Papers.arxiv_2510_03697.agm_tbSig_eufCma_of_discreteLog`,
  `Papers.arxiv_2510_03697.exists_dlog_solver_of_tbForger`: AGM security and contrapositive
  existence of a uniform strict-PPT discrete-logarithm solver (`main.tex:375-377`).
-/

public section

namespace Papers.arxiv_2510_03697

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.OracleComp Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section NativeAsymptotic

variable (F : PrimeOrderGroupFamily)

/-- Decode the committed expiry height `t_e` from an encoded `(m, t_e)` message word. -/
def expiryOfMsgWord (w : List Bool) : ℕ :=
  ((Decoder.bits.pair Decoder.nat).decode w).2

/-- Injectively wrap a TB-Sig message word `w` with its validity bit `b` under a `false`
domain-separation tag for reduction to `schnorrNativeROMScheme`. -/
def wrapTBMsg (b : Bool) (w : List Bool) : List Bool :=
  false :: encPair encBool encBits (b, w)

/-- `wrapTBMsg` is injective in both `b` and `w`. -/
theorem wrapTBMsg_injective {b₁ b₂ : Bool} {w₁ w₂ : List Bool}
    (h : wrapTBMsg b₁ w₁ = wrapTBMsg b₂ w₂) : b₁ = b₂ ∧ w₁ = w₂ := by
  simp only [wrapTBMsg, List.cons.injEq, true_and] at h
  have hp := (encPair encBool encBits).injective h
  exact Prod.mk.inj hp

/-- Polynomial-time decoder for a 5-tuple `TBChallengeInput` word `(R, pk, w, te, b)`. -/
def tbChallengeDecoder :
    Decoder (encPair encBits (encPair encBits (encPair encBits (encPair encNat encBool)))) :=
  Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair (Decoder.nat.pair Decoder.bool)))

/-- Polynomial-time injective translator mapping arbitrary TB-Sig random-oracle queries into
vanilla Schnorr random-oracle queries: canonical queries
`encTBChallengeWord R pk w (expiryOfMsgWord w) b` map to
`encPair encBits encBits (wrapTBMsg b w, R)`, while all other words `q` map to
`encPair encBits encBits (true :: q, [])`. -/
def tbTranslateHash (pk q : List Bool) : List Bool :=
  let dec := tbChallengeDecoder.decode q
  let R := dec.1
  let pk' := dec.2.1
  let w := dec.2.2.1
  let te := dec.2.2.2.1
  let b := dec.2.2.2.2
  if pk' == pk && te == expiryOfMsgWord w && q == encTBChallengeWord R pk' w te b then
    encPair encBits encBits (wrapTBMsg b w, R)
  else
    encPair encBits encBits (true :: q, [])

/-- On canonical TB-Sig challenge words for public key `pk` and `te = expiryOfMsgWord w`,
`tbTranslateHash pk` produces the exact Schnorr hash point
`encPair encBits encBits (wrapTBMsg b w, R)`. -/
theorem tbTranslateHash_canonical (pk R w : List Bool) (b : Bool) :
    tbTranslateHash pk (encTBChallengeWord R pk w (expiryOfMsgWord w) b) =
      encPair encBits encBits (wrapTBMsg b w, R) := by
  unfold tbTranslateHash
  have hdec : tbChallengeDecoder.decode (encTBChallengeWord R pk w (expiryOfMsgWord w) b) =
      (R, pk, w, expiryOfMsgWord w, b) := by
    rw [encTBChallengeWord_eq]
    exact tbChallengeDecoder.decode_enc (R, pk, w, expiryOfMsgWord w, b)
  simp [hdec]

/-- `tbTranslateHash pk` is globally injective on all bit strings `List Bool`. -/
theorem tbTranslateHash_injective (pk : List Bool) :
    Function.Injective (tbTranslateHash pk) := by
  intro q₁ q₂ h
  unfold tbTranslateHash at h
  dsimp only at h
  split_ifs at h with h₁ h₂ h₂
  · have hp := (encPair encBits encBits).injective h
    have ⟨hb, hw⟩ := wrapTBMsg_injective (congrArg Prod.fst hp)
    have hR : (tbChallengeDecoder.decode q₁).1 = (tbChallengeDecoder.decode q₂).1 :=
      congrArg Prod.snd hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h₁ h₂
    rw [h₁.2, h₂.2, hR, h₁.1.1, h₂.1.1, h₁.1.2, h₂.1.2, hw, hb]
  · have hp := (encPair encBits encBits).injective h
    have hfst := congrArg Prod.fst hp
    simp [wrapTBMsg] at hfst
  · have hp := (encPair encBits encBits).injective h
    have hfst := congrArg Prod.fst hp
    simp [wrapTBMsg] at hfst
  · have hp := (encPair encBits encBits).injective h
    have hfst := congrArg Prod.fst hp
    simpa only [List.cons.injEq, true_and] using hfst

/-- **Native word-level TB-Sig scheme** over a `PrimeOrderGroupFamily`, using the actual key
generator `schnorrSigKeyGen`, actual nonce sampler `sampleExp`, 5-tuple challenge hashing
`(R, pk, w, te, f_t(tc, te))`, and 3-component signature `(R, z, te)` (`main.tex:155-171,
272-311`). -/
noncomputable def tbSchnorrNativeROMScheme (n : ℕ) (d : F.Desc) (m tcStar : ℕ) :
    ROMSignature.Scheme (List Bool) (List Bool × List Bool) (List Bool) (List Bool)
      (List Bool) (BitString m) where
  keyGen := (ProbComp.eval (F.schnorrSigKeyGen n d)).map fun ks => (ks.1, ks)
  SignCoins := ZMod (F.order d)
  signCoins _ _ := (ProbComp.eval (F.sampleExp n d)).map Nat.cast
  sign pksk w r :=
    let te := expiryOfMsgWord w
    let R := F.schnorrCommitBits (d, F.encScalar d r)
    (fun c =>
      let rz := encPair encBits encBits
        (F.schnorrSignCoins (d, pksk.2, w, F.encScalar d r, List.ofFn c))
      encPair encBits encNat (rz, te)) <$>
      OracleComp.query (spec := fun _ : List Bool => BitString m)
        (encTBChallengeWord R pksk.1 w te true)
  verify pk w sig :=
    let rzte := (Decoder.bits.pair Decoder.nat).decode sig
    let tz := (Decoder.bits.pair Decoder.bits).decode rzte.1
    let te := rzte.2
    (fun c => decide (te = expiryOfMsgWord w) &&
        F.schnorrSigVerifyBits (d, pk, w, tz, List.ofFn c)) <$>
      OracleComp.query (spec := fun _ : List Bool => BitString m)
        (encTBChallengeWord tz.1 pk w te (timeCheck tcStar te))

/-- Lookup in a mapped association list commutes with any injective key map `f`. -/
private theorem lookup_map_injective {α β γ : Type*} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β] {f : α → β} (hf : Function.Injective f)
    (l : List (α × γ)) (x : α) :
    (l.map (Prod.map f id)).lookup (f x) = l.lookup x := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases h : x = k
    · subst h; simp
    · have hne : f x ≠ f k := fun heq => h (hf heq)
      simp only [List.map_cons, Prod.map_apply, id_eq, List.lookup_cons,
        show (f x == f k) = false by simpa using hne,
        show (x == k) = false by simpa using h]
      exact ih

/-- Calling the lazy random oracle on `f q` agrees with calling it on `q` under injective key
relabeling `cache ↦ cache.map (Prod.map f id)`. -/
private theorem oracle_map_injective {m : ℕ} {f : List Bool → List Bool}
    (hf : Function.Injective f) (q : List Bool) (cache : List (List Bool × BitString m)) :
    (oracle (BitString m) q cache).map (fun x => (x.1, x.2.map (Prod.map f id))) =
      oracle (BitString m) (f q) (cache.map (Prod.map f id)) := by
  cases hl : @List.lookup (List Bool) (BitString m) instBEqOfDecidableEq q cache with
  | none =>
    have hl' : @List.lookup (List Bool) (BitString m) instBEqOfDecidableEq (f q)
        (cache.map (Prod.map f id)) = none := by
      rw [@lookup_map_injective _ _ _ instBEqOfDecidableEq _ instBEqOfDecidableEq _ _ hf, hl]
    change ((oracle (BitString m) q).run cache).map _ =
      (oracle (BitString m) (f q)).run (cache.map (Prod.map f id))
    rw [run_oracle_of_lookup_eq_none hl, run_oracle_of_lookup_eq_none hl', PMF.map_bind]
    congr 1; funext c; simp
  | some c =>
    have hl' : @List.lookup (List Bool) (BitString m) instBEqOfDecidableEq (f q)
        (cache.map (Prod.map f id)) = some c := by
      rw [@lookup_map_injective _ _ _ instBEqOfDecidableEq _ instBEqOfDecidableEq _ _ hf, hl]
    change ((oracle (BitString m) q).run cache).map _ =
      (oracle (BitString m) (f q)).run (cache.map (Prod.map f id))
    rw [run_oracle_of_lookup_eq_some hl, run_oracle_of_lookup_eq_some hl', PMF.pure_map]

/-- Single-channel handler translating a TB-Sig word forger's signing/hash calls into vanilla
Schnorr signing/hash calls, truncating external replies to polynomial bounds `sigBound n` and
`width n`. -/
def tbToSchnorrHandler (width sigBound : ℕ → ℕ) (input : ℕ × List Bool)
    (request : Bool × List Bool) : WordOracleComp Bool (List Bool) :=
  let (n, pk) := input
  if request.1 then
    List.take (width n) <$> ProbOracleComp.query (true, tbTranslateHash pk request.2)
  else
    (fun rz => encPair encBits encNat (rz, expiryOfMsgWord request.2)) <$>
      (List.take (sigBound n) <$> ProbOracleComp.query (false, wrapTBMsg true request.2))

/-- Uniform oracle-PPT reduction wrapping a TB-Sig word forger `forger` into a vanilla Schnorr
word forger attacking `F.schnorrNativeROMScheme`. -/
def tbToSchnorrForger (width sigBound : ℕ → ℕ) (tcStar : ℕ)
    (forger : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool))
    (n : ℕ) (pk : List Bool) : WordOracleComp Bool (List Bool × List Bool) :=
  (fun out : List Bool × List Bool =>
    let te := expiryOfMsgWord out.1
    (wrapTBMsg (timeCheck tcStar te) out.1, ((Decoder.bits.pair Decoder.nat).decode out.2).1)) <$>
    OracleComp.interpret
      (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        (tbToSchnorrHandler width sigBound (n, pk)))
      (forger n pk)

private theorem computableInPolyTime_expiryOfMsgWord :
    ComputableInPolyTime expiryOfMsgWord encBits encNat := by
  unfold expiryOfMsgWord
  have hdec := (Decoder.bits.pair Decoder.nat).computableInPolyTime
  fun_prop

private theorem computableInPolyTime_wrapTBMsg :
    ComputableInPolyTime (fun p : Bool × List Bool => wrapTBMsg p.1 p.2)
      (encPair encBool encBits) encBits := by
  unfold wrapTBMsg
  fun_prop

private theorem computableInPolyTime_tbTranslateHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => tbTranslateHash p.1 p.2)
      (encPair encBits encBits) encBits := by
  let E := encPair encBits encBits
  have hdec : ComputableInPolyTime
      (fun p : List Bool × List Bool => tbChallengeDecoder.decode p.2) E
      (encPair encBits (encPair encBits (encPair encBits (encPair encNat encBool)))) :=
    tbChallengeDecoder.computableInPolyTime.comp (by dsimp only [E]; fun_prop)
  have hR : ComputableInPolyTime
      (fun p : List Bool × List Bool => (tbChallengeDecoder.decode p.2).1) E encBits := by
    fun_prop
  have hpk' : ComputableInPolyTime
      (fun p : List Bool × List Bool => (tbChallengeDecoder.decode p.2).2.1) E encBits := by
    fun_prop
  have hw : ComputableInPolyTime
      (fun p : List Bool × List Bool => (tbChallengeDecoder.decode p.2).2.2.1) E encBits := by
    fun_prop
  have hte : ComputableInPolyTime
      (fun p : List Bool × List Bool => (tbChallengeDecoder.decode p.2).2.2.2.1) E encNat := by
    fun_prop
  have hb : ComputableInPolyTime
      (fun p : List Bool × List Bool => (tbChallengeDecoder.decode p.2).2.2.2.2) E encBool := by
    fun_prop
  have hexp : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        expiryOfMsgWord (tbChallengeDecoder.decode p.2).2.2.1) E encNat :=
    computableInPolyTime_expiryOfMsgWord.comp hw
  have hreenc : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        encTBChallengeWord (tbChallengeDecoder.decode p.2).1
          (tbChallengeDecoder.decode p.2).2.1 (tbChallengeDecoder.decode p.2).2.2.1
          (tbChallengeDecoder.decode p.2).2.2.2.1 (tbChallengeDecoder.decode p.2).2.2.2.2)
      E encBits := by
    have hEq : (fun p : List Bool × List Bool =>
        encTBChallengeWord (tbChallengeDecoder.decode p.2).1
          (tbChallengeDecoder.decode p.2).2.1 (tbChallengeDecoder.decode p.2).2.2.1
          (tbChallengeDecoder.decode p.2).2.2.2.1 (tbChallengeDecoder.decode p.2).2.2.2.2) =
        fun p =>
          encPair encBits (encPair encBits (encPair encBits (encPair encNat encBool)))
            (tbChallengeDecoder.decode p.2) := by
      funext p
      exact encTBChallengeWord_eq _ _ _ _ _
    rw [hEq]
    exact hdec.of_enc_eq fun _ => rfl
  have hcond1 : ComputableInPolyTime
      (fun p : List Bool × List Bool => (tbChallengeDecoder.decode p.2).2.1 == p.1) E encBool :=
    hpk'.beq (by dsimp only [E]; fun_prop)
  have hcond2 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (tbChallengeDecoder.decode p.2).2.2.2.1 ==
          expiryOfMsgWord (tbChallengeDecoder.decode p.2).2.2.1) E encBool :=
    hte.beq hexp
  have hcond3 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        p.2 == encTBChallengeWord (tbChallengeDecoder.decode p.2).1
          (tbChallengeDecoder.decode p.2).2.1 (tbChallengeDecoder.decode p.2).2.2.1
          (tbChallengeDecoder.decode p.2).2.2.2.1 (tbChallengeDecoder.decode p.2).2.2.2.2)
      E encBool :=
    (show ComputableInPolyTime (fun p : List Bool × List Bool => p.2) E encBits by
      dsimp only [E]; fun_prop).beq hreenc
  have hcond12 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ((tbChallengeDecoder.decode p.2).2.1 == p.1) &&
          ((tbChallengeDecoder.decode p.2).2.2.2.1 ==
            expiryOfMsgWord (tbChallengeDecoder.decode p.2).2.2.1)) E encBool := by
    have hEq : (fun p : List Bool × List Bool =>
        ((tbChallengeDecoder.decode p.2).2.1 == p.1) &&
          ((tbChallengeDecoder.decode p.2).2.2.2.1 ==
            expiryOfMsgWord (tbChallengeDecoder.decode p.2).2.2.1)) =
        fun p => if (tbChallengeDecoder.decode p.2).2.1 == p.1 then
          (tbChallengeDecoder.decode p.2).2.2.2.1 ==
            expiryOfMsgWord (tbChallengeDecoder.decode p.2).2.2.1
        else false := by
      funext p; cases ((tbChallengeDecoder.decode p.2).2.1 == p.1) <;> rfl
    rw [hEq]
    exact hcond1.ite hcond2 (by dsimp only [E]; fun_prop)
  have hcond : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ((tbChallengeDecoder.decode p.2).2.1 == p.1) &&
          ((tbChallengeDecoder.decode p.2).2.2.2.1 ==
            expiryOfMsgWord (tbChallengeDecoder.decode p.2).2.2.1) &&
          (p.2 == encTBChallengeWord (tbChallengeDecoder.decode p.2).1
            (tbChallengeDecoder.decode p.2).2.1 (tbChallengeDecoder.decode p.2).2.2.1
            (tbChallengeDecoder.decode p.2).2.2.2.1 (tbChallengeDecoder.decode p.2).2.2.2.2))
      E encBool := by
    have hEq : (fun p : List Bool × List Bool =>
        ((tbChallengeDecoder.decode p.2).2.1 == p.1) &&
          ((tbChallengeDecoder.decode p.2).2.2.2.1 ==
            expiryOfMsgWord (tbChallengeDecoder.decode p.2).2.2.1) &&
          (p.2 == encTBChallengeWord (tbChallengeDecoder.decode p.2).1
            (tbChallengeDecoder.decode p.2).2.1 (tbChallengeDecoder.decode p.2).2.2.1
            (tbChallengeDecoder.decode p.2).2.2.2.1 (tbChallengeDecoder.decode p.2).2.2.2.2)) =
        fun p => if ((tbChallengeDecoder.decode p.2).2.1 == p.1) &&
            ((tbChallengeDecoder.decode p.2).2.2.2.1 ==
              expiryOfMsgWord (tbChallengeDecoder.decode p.2).2.2.1) then
          p.2 == encTBChallengeWord (tbChallengeDecoder.decode p.2).1
            (tbChallengeDecoder.decode p.2).2.1 (tbChallengeDecoder.decode p.2).2.2.1
            (tbChallengeDecoder.decode p.2).2.2.2.1 (tbChallengeDecoder.decode p.2).2.2.2.2
        else false := by
      funext p
      cases (((tbChallengeDecoder.decode p.2).2.1 == p.1) &&
        ((tbChallengeDecoder.decode p.2).2.2.2.1 ==
          expiryOfMsgWord (tbChallengeDecoder.decode p.2).2.2.1)) <;> rfl
    rw [hEq]
    exact hcond12.ite hcond3 (by dsimp only [E]; fun_prop)
  have hthen : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        encPair encBits encBits
          (wrapTBMsg (tbChallengeDecoder.decode p.2).2.2.2.2
            (tbChallengeDecoder.decode p.2).2.2.1,
           (tbChallengeDecoder.decode p.2).1)) E encBits := by
    have hwrap : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          wrapTBMsg (tbChallengeDecoder.decode p.2).2.2.2.2
            (tbChallengeDecoder.decode p.2).2.2.1) E encBits :=
      computableInPolyTime_wrapTBMsg.comp (hb.prod hw)
    dsimp only [E] at hwrap hR ⊢
    fun_prop
  have helse : ComputableInPolyTime
      (fun p : List Bool × List Bool => encPair encBits encBits (true :: p.2, [])) E encBits := by
    dsimp only [E]
    fun_prop
  have hfun : (fun p : List Bool × List Bool => tbTranslateHash p.1 p.2) =
      fun p =>
        if (((tbChallengeDecoder.decode p.2).2.1 == p.1) &&
            ((tbChallengeDecoder.decode p.2).2.2.2.1 ==
              expiryOfMsgWord (tbChallengeDecoder.decode p.2).2.2.1) &&
            (p.2 == encTBChallengeWord (tbChallengeDecoder.decode p.2).1
              (tbChallengeDecoder.decode p.2).2.1 (tbChallengeDecoder.decode p.2).2.2.1
              (tbChallengeDecoder.decode p.2).2.2.2.1
              (tbChallengeDecoder.decode p.2).2.2.2.2)) = true then
          encPair encBits encBits
            (wrapTBMsg (tbChallengeDecoder.decode p.2).2.2.2.2
              (tbChallengeDecoder.decode p.2).2.2.1,
             (tbChallengeDecoder.decode p.2).1)
        else encPair encBits encBits (true :: p.2, []) := by
    funext ⟨pk, q⟩
    rfl
  rw [hfun]
  exact hcond.ite hthen helse

/-- `tbToSchnorrForger` preserves uniform strict oracle-PPT whenever `width` and `sigBound`
are computable in polynomial time. -/
theorem isOraclePPT_tbToSchnorrForger {width sigBound : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hsigBound : ComputableInPolyTime sigBound encUnary encUnary)
    (tcStar : ℕ) {forger : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)}
    (hforger : IsOraclePPT (encPair encBits encBits) forger) :
    IsOraclePPT (encPair encBits encBits)
      (tbToSchnorrForger width sigBound tcStar forger) := by
  let EIn := encPair encUnary encBits
  have hdecPair := (Decoder.bits.pair Decoder.nat).computableInPolyTime
  have hexp := computableInPolyTime_expiryOfMsgWord
  have hwrap := computableInPolyTime_wrapTBMsg
  have htrans := computableInPolyTime_tbTranslateHash
  have hhandler : IsOraclePPTOn (encPair EIn (encPair encBool encBits)) encBits
      (fun pair : (ℕ × List Bool) × (Bool × List Bool) =>
        tbToSchnorrHandler width sigBound pair.1 pair.2) := by
    have hfun : (fun pair : (ℕ × List Bool) × (Bool × List Bool) =>
        tbToSchnorrHandler width sigBound pair.1 pair.2) = fun pair =>
        if pair.2.1 then
          List.take (width pair.1.1) <$>
            ProbOracleComp.query (true, tbTranslateHash pair.1.2 pair.2.2)
        else
          (fun rz => encPair encBits encNat (rz, expiryOfMsgWord pair.2.2)) <$>
            (List.take (sigBound pair.1.1) <$>
              ProbOracleComp.query (false, wrapTBMsg true pair.2.2)) := by
      funext ⟨⟨n, pk⟩, ⟨op, w⟩⟩
      cases op <;> rfl
    rw [hfun]
    have hcond : ComputableInPolyTime
        (fun pair : (ℕ × List Bool) × (Bool × List Bool) => pair.2.1)
        (encPair EIn (encPair encBool encBits)) encBool := by
      dsimp only [EIn]; fun_prop
    refine IsOraclePPTOn.cond hcond ?_ ?_
    · have hreqT : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × (Bool × List Bool) => tbTranslateHash p.1.2 p.2.2)
          (encPair EIn (encPair encBool encBits)) encBits :=
        htrans.comp (show ComputableInPolyTime (fun p : (ℕ × List Bool) × (Bool × List Bool) =>
          (p.1.2, p.2.2)) (encPair EIn (encPair encBool encBits)) (encPair encBits encBits) by
            dsimp only [EIn]; fun_prop)
      have hlimT : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × (Bool × List Bool) => width p.1.1)
          (encPair EIn (encPair encBool encBits)) encUnary :=
        hwidth.comp (by dsimp only [EIn]; fun_prop)
      exact IsOraclePPTOn.query_take true hreqT hlimT
    · have hreqF : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × (Bool × List Bool) => wrapTBMsg true p.2.2)
          (encPair EIn (encPair encBool encBits)) encBits :=
        hwrap.comp (show ComputableInPolyTime (fun p : (ℕ × List Bool) × (Bool × List Bool) =>
          (true, p.2.2)) (encPair EIn (encPair encBool encBits)) (encPair encBool encBits) by
            dsimp only [EIn]; fun_prop)
      have hlimF : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × (Bool × List Bool) => sigBound p.1.1)
          (encPair EIn (encPair encBool encBits)) encUnary :=
        hsigBound.comp (by dsimp only [EIn]; fun_prop)
      have hqF : IsOraclePPTOn (encPair EIn (encPair encBool encBits)) encBits
          (fun pair : (ℕ × List Bool) × (Bool × List Bool) =>
            List.take (sigBound pair.1.1) <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
                (false, wrapTBMsg true pair.2.2)) :=
        IsOraclePPTOn.query_take false hreqF hlimF
      have hfst1 := ComputableInPolyTime.fst (encPair EIn (encPair encBool encBits)) encBits
      have hsnd1 := ComputableInPolyTime.snd EIn (encPair encBool encBits)
      have hsnd2 := ComputableInPolyTime.snd encBool encBits
      have hexp' : ComputableInPolyTime
          (fun x : ((ℕ × List Bool) × (Bool × List Bool)) × List Bool =>
            expiryOfMsgWord x.1.2.2)
          (encPair (encPair EIn (encPair encBool encBits)) encBits) encNat :=
        hexp.comp ((hsnd2.comp hsnd1).comp hfst1)
      have hpairF : ComputableInPolyTime
          (fun x : ((ℕ × List Bool) × (Bool × List Bool)) × List Bool =>
            encPair encBits encNat (x.2, expiryOfMsgWord x.1.2.2))
          (encPair (encPair EIn (encPair encBool encBits)) encBits) encBits :=
        ((ComputableInPolyTime.snd (encPair EIn (encPair encBool encBits)) encBits).prod
          hexp').of_enc_eq fun _ => rfl
      have hno := IsOraclePPTOn.map_with
        (f := fun (p : (ℕ × List Bool) × (Bool × List Bool)) (rz : List Bool) =>
          encPair encBits encNat (rz, expiryOfMsgWord p.2.2)) hqF hpairF
      exact hno
  obtain ⟨cE, dE, hcE⟩ := hexp.isPPTOn.length_le
  have hexpLen : ∀ w : List Bool,
      (encNat (expiryOfMsgWord w)).length ≤ cE * (w.length + 1) ^ dE := by
    intro w
    have := hcE w (expiryOfMsgWord w) (by simp)
    simpa only [encBits_apply] using this
  let resources : ℕ × List Bool → List Bool → ℕ :=
    fun input w => width input.1 + (2 * sigBound input.1 + 1 + cE * (w.length + 1) ^ dE)
  have hresources : ComputableInPolyTime (fun pair : (ℕ × List Bool) × List Bool =>
      resources pair.1 pair.2) (encPair EIn encBits) encUnary := by
    dsimp only [resources, EIn]
    have hw : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => width p.1.1)
        (encPair (encPair encUnary encBits) encBits) encUnary := hwidth.comp (by fun_prop)
    have hs : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => sigBound p.1.1)
        (encPair (encPair encUnary encBits) encBits) encUnary := hsigBound.comp (by fun_prop)
    have hl : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.length)
        (encPair (encPair encUnary encBits) encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (by fun_prop)
    fun_prop
  have hbound : ∀ input request reply,
      reply ∈ OracleComp.support (tbToSchnorrHandler width sigBound input request) →
      reply.length ≤ resources input request.2 := by
    intro ⟨n, pk⟩ ⟨op, w⟩ reply hmem
    cases op with
    | true =>
      simp only [tbToSchnorrHandler, ↓reduceIte, OracleComp.support,
        OracleComp.mem_supportWith_map_iff] at hmem
      obtain ⟨r, -, rfl⟩ := hmem
      have h1 : (List.take (width n) r).length ≤ width n := List.length_take_le _ _
      dsimp only [resources]
      omega
    | false =>
      simp only [tbToSchnorrHandler, Bool.false_eq_true, ↓reduceIte, OracleComp.support,
        OracleComp.mem_supportWith_map_iff] at hmem
      obtain ⟨rz, ⟨r, -, rfl⟩, rfl⟩ := hmem
      have h1 : (List.take (sigBound n) r).length ≤ sigBound n := List.length_take_le _ _
      have h2 := hexpLen w
      rw [length_encPair, encBits_apply]
      dsimp only [resources]
      omega
  have hinterp := IsOraclePPTOn.interpret_preprocess_open'
    (source := EIn) (input := EIn) (output := encPair encBits encBits)
    (operationEncoding := encBool)
    (program := fun p : ℕ × List Bool => forger p.1 p.2)
    (handler := tbToSchnorrHandler width sigBound)
    (prepare := id) (resources := resources)
    hforger ComputableInPolyTime.id' hhandler hresources hbound
  have hpost : ComputableInPolyTime
      (fun out : List Bool × List Bool =>
        (wrapTBMsg (timeCheck tcStar (expiryOfMsgWord out.1)) out.1,
          ((Decoder.bits.pair Decoder.nat).decode out.2).1))
      (encPair encBits encBits) (encPair encBits encBits) := by
    have htc : ComputableInPolyTime (fun n : ℕ => timeCheck tcStar n) encNat encBool := by
      have hfun : (fun n : ℕ => timeCheck tcStar n) = fun n => decide (tcStar ≤ n) :=
        funext (timeCheck_eq_decide tcStar)
      rw [hfun]
      fun_prop
    have hexp1 : ComputableInPolyTime (fun out : List Bool × List Bool => expiryOfMsgWord out.1)
        (encPair encBits encBits) encNat := hexp.comp (by fun_prop)
    have hbit : ComputableInPolyTime
        (fun out : List Bool × List Bool => timeCheck tcStar (expiryOfMsgWord out.1))
        (encPair encBits encBits) encBool := htc.comp hexp1
    have hfst : ComputableInPolyTime
        (fun out : List Bool × List Bool =>
          wrapTBMsg (timeCheck tcStar (expiryOfMsgWord out.1)) out.1)
        (encPair encBits encBits) encBits :=
      hwrap.comp (hbit.prod (by fun_prop))
    have hsnd : ComputableInPolyTime
        (fun out : List Bool × List Bool => ((Decoder.bits.pair Decoder.nat).decode out.2).1)
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.fst encBits encNat).comp (hdecPair.comp (by fun_prop))
    exact hfst.prod hsnd
  exact hinterp.map hpost

/-- Uniform polynomial length bound on signatures returned by `F.schnorrNativeROMScheme`. -/
private theorem exists_polyBound_schnorrNativeROMSign
    {description : ℕ → F.Desc}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ sigBound : ℕ → ℕ, ComputableInPolyTime sigBound encUnary encUnary ∧
      ∀ n keys, keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support →
        ∀ (w : List Bool) (r : ZMod (F.order (description n))) (c : BitString (width n)),
          (encPair encBits encBits (F.schnorrSignCoins (description n, keys.2, w,
            F.encScalar (description n) r, List.ofFn c))).length ≤ sigBound n := by
  obtain ⟨cD, dD, hcD⟩ := polynomiallyBounded_iff_le.mp hdescription
  obtain ⟨cW, dW, hcW⟩ := hwidth.isPPTOn.length_le
  have hwidthLen : ∀ n, width n ≤ cW * (n + 1) ^ dW := by
    intro n
    have := hcW n (width n) (by simp)
    simpa only [encUnary_apply, List.length_replicate] using this
  obtain ⟨cK, dK, hcK⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨cO, dO, hcO⟩ := F.computableInPolyTime_order.isPPTOn.length_le
  obtain ⟨cS, dS, hcS⟩ := F.computableInPolyTime_schnorrSignCoins.isPPTOn.length_le
  let descB : ℕ → ℕ := fun n => cD * (n + 1) ^ dD
  let skB : ℕ → ℕ := fun n => cK * ((2 * n + 1 + descB n) + 1) ^ dK
  let ordB : ℕ → ℕ := fun n => cO * (descB n + 1) ^ dO
  let widthB : ℕ → ℕ := fun n => cW * (n + 1) ^ dW
  let inB : ℕ → ℕ := fun n =>
    2 * descB n + 1 + (2 * skB n + 1 + (1 + (2 * ordB n + 1 + widthB n)))
  let sigBound : ℕ → ℕ := fun n => cS * (inB n + 1) ^ dS
  refine ⟨sigBound, ?_, fun n keys hkeys w r c => ?_⟩
  · dsimp only [sigBound, inB, descB, skB, ordB, widthB]
    fun_prop
  · have hdesc : (F.encDesc (description n)).length ≤ descB n := hcD n
    have hsk : keys.2.length ≤ skB n := by
      have h1 := hcK (n, description n) keys hkeys
      have h2 := length_le_encPair_right encBits encBits keys
      have h3 : (encPair encUnary F.encDesc (n, description n)).length ≤ 2 * n + 1 + descB n := by
        rw [length_encPair]
        dsimp only
        rw [encUnary_apply, List.length_replicate]
        omega
      exact h2.trans (h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    have hord : (encNat (F.order (description n))).length ≤ ordB n := by
      have h1 := hcO (description n) (F.order (description n)) (by simp)
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hnonce : (F.encScalar (description n) r).length ≤ ordB n := by
      have hlt : r.val < F.order (description n) := ZMod.val_lt r
      have hbits : r.val.bits.length ≤ (F.order (description n)).bits.length := by
        rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size (le_of_lt hlt)
      simpa only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply] using
        hbits.trans hord
    have hro : (List.ofFn c).length ≤ widthB n := by
      rw [List.length_ofFn]
      exact hwidthLen n
    have hsign_msg : F.schnorrSignCoins (description n, keys.2, w,
        F.encScalar (description n) r, List.ofFn c) =
        F.schnorrSignCoins (description n, keys.2, [],
          F.encScalar (description n) r, List.ofFn c) := rfl
    rw [hsign_msg]
    have hres := hcS (description n, keys.2, [], F.encScalar (description n) r, List.ofFn c)
      (F.schnorrSignCoins (description n, keys.2, [], F.encScalar (description n) r, List.ofFn c))
      (by simp)
    have hin : (encPair F.encDesc (encPair encBits (encPair encBits (encPair encBits encBits)))
        (description n, keys.2, [], F.encScalar (description n) r, List.ofFn c)).length ≤
        inB n := by
      simp only [length_encPair, encBits_apply, List.length_nil, mul_zero, zero_add]
      dsimp only [inB]
      omega
    exact hres.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- Exact game-probability comparison: for any security parameter `n` where `sigBound n`
dominates all signature lengths of `F.schnorrNativeROMScheme`, the native TB-Sig EUF-CMA
success probability of `forger` is at most the vanilla Schnorr EUF-CMA success probability
of `tbToSchnorrForger (fun _ => m) sigBound tcStar forger`. -/
private theorem wordEufCmaGame_tbSchnorr_le_schnorr (n : ℕ) (d : F.Desc) (m tcStar : ℕ)
    (sigBound : ℕ → ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ (w : List Bool) (r : ZMod (F.order d)) (c : BitString m),
        (encPair encBits encBits (F.schnorrSignCoins (d, keys.2, w, F.encScalar d r,
          List.ofFn c))).length ≤ sigBound n)
    (forger : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) :
    wordEufCmaGame (encBitString m) (tbSchnorrNativeROMScheme F n d m tcStar) (forger n) true ≤
      wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m)
        (tbToSchnorrForger (fun _ => m) sigBound tcStar forger n) true := by
  rw [wordEufCmaGame, wordEufCmaGame, ROMSignature.worldGame, ROMSignature.worldGame]
  change (PMF.map (fun ks => (ks.1, ks)) (ProbComp.eval (F.schnorrSigKeyGen n d))).bind _ true ≤
    (ProbComp.eval (F.schnorrSigKeyGen n d)).bind _ true
  rw [PMF.bind_map]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ _ fun keys hkeys => ?_
  rcases keys with ⟨pk, sk⟩
  dsimp only [Function.comp_apply]
  rw [eval_world_worldRealize, eval_world_worldRealize]
  let repState : List (List Bool × List Bool) × List (List Bool × BitString m) →
      List (List Bool × List Bool) × List (List Bool × BitString m) :=
    fun ⟨pairs, cache⟩ =>
      (pairs.map (fun p => (wrapTBMsg true p.1, ((Decoder.bits.pair Decoder.nat).decode p.2).1)),
        cache.map (Prod.map (tbTranslateHash pk) id))
  let stepTB : (req : Bool × List Bool) →
      StateT (List (List Bool × List Bool))
        (ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)))
        (List Bool) :=
    fun req pairs =>
      match req.1 with
      | false => do
        let sig ← ProbOracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (List Bool) (BitString m)) (Sum.inl req.2)
        return (sig, (req.2, sig) :: pairs)
      | true => do
        let c ← ProbOracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (List Bool) (BitString m)) (Sum.inr req.2)
        return (encBitString m c, pairs)
  let stepSch : (req : Bool × List Bool) →
      StateT (List (List Bool × List Bool))
        (ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)))
        (List Bool) :=
    fun req pairs =>
      match req.1 with
      | false => do
        let rz ← ProbOracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (List Bool) (BitString m)) (Sum.inl (wrapTBMsg true req.2))
        return (encPair encBits encNat (List.take (sigBound n) rz, expiryOfMsgWord req.2),
          (wrapTBMsg true req.2, rz) :: pairs)
      | true => do
        let c ← ProbOracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (List Bool) (BitString m)) (Sum.inr (tbTranslateHash pk req.2))
        return (List.take m (encBitString m c), pairs)
  have hsim :
      (ProbOracleComp.runWith
          (forgerWorldImpl (tbSchnorrNativeROMScheme F n d m tcStar) (pk, sk))
          (runLoggedForger (routeWordProgram (encBitString m) (forger n pk))) []).map
        (fun x =>
          let ((out, pairs), cache) := x
          let te := expiryOfMsgWord out.1
          (((wrapTBMsg (timeCheck tcStar te) out.1,
              ((Decoder.bits.pair Decoder.nat).decode out.2).1),
            (repState (pairs, cache)).1),
          (repState (pairs, cache)).2)) =
      ProbOracleComp.runWith (forgerWorldImpl (F.schnorrNativeROMScheme n d m) sk)
        (runLoggedForger (routeWordProgram (encBitString m)
          (tbToSchnorrForger (fun _ => m) sigBound tcStar forger n pk))) [] := by
    have hroute_tb :
        runLoggedForger (routeWordProgram (encBitString m) (forger n pk)) =
        (OracleComp.interpret (sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) stepTB)
          (forger n pk)).run [] := by
      simp only [runLoggedForger, routeWordProgram, OracleComp.interpret_interpret]
      congr 1
      congr 1
      funext q
      cases q with
      | inl k => rfl
      | inr req =>
        rcases req with ⟨op, w⟩
        cases op with
        | false =>
          funext pairs
          simp [sumHandler, stepTB, liftOracleForger, wordQuery, logSigning]
        | true =>
          funext pairs
          simp only [sumHandler, stepTB, liftOracleForger, wordQuery]
          change StateT.run (⇑(encBitString m) <$> logSigning (Sum.inr w)) pairs = _
          rw [StateT.run_map]
          simp [logSigning, StateT.run, encBitString_apply]
    have hroute_sch :
        runLoggedForger (routeWordProgram (encBitString m)
          (tbToSchnorrForger (fun _ => m) sigBound tcStar forger n pk)) =
        (fun x : (List Bool × List Bool) × List (List Bool × List Bool) =>
          let te := expiryOfMsgWord x.1.1
          ((wrapTBMsg (timeCheck tcStar te) x.1.1,
            ((Decoder.bits.pair Decoder.nat).decode x.1.2).1), x.2)) <$>
        (OracleComp.interpret (sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) stepSch)
          (forger n pk)).run [] := by
      simp only [runLoggedForger, routeWordProgram, tbToSchnorrForger,
        OracleComp.interpret_map, StateT.run_map, OracleComp.interpret_interpret]
      congr 1
      congr 1
      congr 1
      funext q
      cases q with
      | inl k => rfl
      | inr req =>
        rcases req with ⟨op, w⟩
        cases op with
        | false =>
          simp only [sumHandler, tbToSchnorrHandler, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_map, OracleComp.interpret_query, ProbOracleComp.query,
            liftOracleForger, wordQuery]
          funext pairs
          change StateT.run (_ <$> (_ <$> logSigning (Sum.inl (wrapTBMsg true w)))) pairs = _
          rw [StateT.run_map, StateT.run_map]
          simp [stepSch, logSigning, StateT.run]
        | true =>
          simp only [sumHandler, tbToSchnorrHandler, ↓reduceIte,
            OracleComp.interpret_map, OracleComp.interpret_query, ProbOracleComp.query,
            liftOracleForger, wordQuery]
          funext pairs
          change StateT.run (_ <$> (⇑(encBitString m) <$>
            logSigning (Sum.inr (tbTranslateHash pk w)))) pairs = _
          rw [StateT.run_map, StateT.run_map]
          simp [stepSch, logSigning, StateT.run, encBitString_apply]
    rw [hroute_tb, hroute_sch, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret, PMF.map_comp]
    have hstep := ProbOracleComp.runWith_map_state
      (oracle := fun (req : Bool × List Bool) (st : List (List Bool × List Bool) ×
          List (List Bool × BitString m)) =>
        (ProbOracleComp.runWith (forgerWorldImpl (tbSchnorrNativeROMScheme F n d m tcStar) (pk, sk))
          (stepTB req st.1) st.2).map (fun z => (z.1.1, (z.1.2, z.2))))
      (oracle' := fun (req : Bool × List Bool) (st : List (List Bool × List Bool) ×
          List (List Bool × BitString m)) =>
        (ProbOracleComp.runWith (forgerWorldImpl (F.schnorrNativeROMScheme n d m) sk)
          (stepSch req st.1) st.2).map (fun z => (z.1.1, (z.1.2, z.2))))
      (represent := repState)
      (step := fun req ⟨pairs, cache⟩ => by
        rcases req with ⟨op, w⟩
        cases op with
        | false =>
          simp only [stepTB, stepSch, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, forgerWorldImpl, sumHandler, tbSchnorrNativeROMScheme,
            PrimeOrderGroupFamily.schnorrNativeROMScheme,
            PrimeOrderGroupFamily.schnorrEncodedROMScheme, interpret_map, interpret_query,
            StateT.run_map, PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.map_bind,
            PMF.bind_map, PMF.pure_map, PMF.bind_bind, Function.comp_apply]
          refine congrArg (PMF.bind _) (funext fun r => ?_)
          have hor := oracle_map_injective (tbTranslateHash_injective pk)
            (encTBChallengeWord (F.schnorrCommitBits (d, F.encScalar d r)) pk w
              (expiryOfMsgWord w) true) cache
          rw [tbTranslateHash_canonical] at hor
          dsimp only [repState, StateT.run]
          rw [← hor, PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun x => ?_)
          rcases x with ⟨c, cache'⟩
          have htake : List.take (sigBound n) (encPair encBits encBits
              (F.schnorrSignCoins (d, sk, wrapTBMsg true w, F.encScalar d r, List.ofFn c))) =
              encPair encBits encBits (F.schnorrSignCoins (d, sk, w, F.encScalar d r,
                List.ofFn c)) :=
            List.take_of_length_le (hsigBound (pk, sk) hkeys (wrapTBMsg true w) r c)
          have hdec : ((Decoder.bits.pair Decoder.nat).decode
              (encPair encBits encNat (encPair encBits encBits
                (F.schnorrSignCoins (d, sk, w, F.encScalar d r, List.ofFn c)),
                expiryOfMsgWord w))).1 =
              encPair encBits encBits (F.schnorrSignCoins (d, sk, w, F.encScalar d r,
                List.ofFn c)) := by
            rw [(Decoder.bits.pair Decoder.nat).decode_enc]
          simp only [Function.comp_def, List.map_cons, htake, hdec]
          rfl
        | true =>
          simp only [stepTB, stepSch, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, forgerWorldImpl, sumHandler, PMF.monad_bind_eq_bind,
            PMF.map_bind, PMF.pure_map]
          have hor := oracle_map_injective (tbTranslateHash_injective pk) w cache
          rw [← hor, PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun x => ?_)
          rcases x with ⟨c, cache'⟩
          have htake : List.take m (List.ofFn c) = List.ofFn c :=
            List.take_of_length_le (by simp)
          simp [repState, htake])
      (program := forger n pk) (s := ([], []))
    simp only [repState, List.map_nil] at hstep
    dsimp only [StateT.run]
    rw [← hstep, PMF.map_comp, PMF.map_comp]
    rfl
  simp only [PMF.monad_bind_eq_bind]
  rw [← hsim, PMF.bind_map]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  rcases x with ⟨⟨⟨w, sig⟩, pairs⟩, cache⟩
  dsimp only [Function.comp_apply, tbSchnorrNativeROMScheme,
    PrimeOrderGroupFamily.schnorrNativeROMScheme,
    PrimeOrderGroupFamily.schnorrEncodedROMScheme, repState]
  set rzte := (Decoder.bits.pair Decoder.nat).decode sig
  set tz := (Decoder.bits.pair Decoder.bits).decode rzte.1
  by_cases hte : rzte.2 = expiryOfMsgWord w
  · simp only [interpret_map, interpret_query, StateT.run_map, PMF.monad_map_eq_map,
      PMF.monad_pure_eq_pure, PMF.bind_map, hte, decide_true, Bool.true_and]
    dsimp only [StateT.run]
    have hor := oracle_map_injective (tbTranslateHash_injective pk)
      (encTBChallengeWord tz.1 pk w (expiryOfMsgWord w) (timeCheck tcStar (expiryOfMsgWord w)))
      cache
    rw [tbTranslateHash_canonical] at hor
    rw [← hor, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_apply_mono_on_support _ _ fun res _ => ?_
    rcases res with ⟨c, cache'⟩
    dsimp only [Function.comp_apply]
    have hver_eq : F.schnorrSigVerifyBits (d, pk, w, tz, List.ofFn c) =
        F.schnorrSigVerifyBits (d, pk, wrapTBMsg (timeCheck tcStar (expiryOfMsgWord w)) w,
          tz, List.ofFn c) := by
      rw [show tz = (tz.1, tz.2) from rfl,
        PrimeOrderGroupFamily.schnorrSigVerifyBits_eq_decide_recover,
        PrimeOrderGroupFamily.schnorrSigVerifyBits_eq_decide_recover]
    rw [hver_eq]
    by_cases hmem : w ∈ pairs.map Prod.fst
    · simp [List.contains_eq_mem, hmem]
    · have hmem' : wrapTBMsg (timeCheck tcStar (expiryOfMsgWord w)) w ∉
          (pairs.map fun p => (wrapTBMsg true p.1,
            ((Decoder.bits.pair Decoder.nat).decode p.2).1)).map Prod.fst := by
        intro hm
        rw [List.map_map] at hm
        obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
        have ⟨_, hw⟩ := wrapTBMsg_injective heq
        exact hmem (List.mem_map.mpr ⟨p, hp, hw⟩)
      rw [List.contains_eq_mem, List.contains_eq_mem, decide_eq_false hmem, decide_eq_false hmem']
  · simp only [interpret_map, interpret_query, StateT.run_map, PMF.monad_map_eq_map,
      PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def, hte, decide_false,
      Bool.false_and, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

/-- **Theorem 1 (Full Uniform Strict-PPT ROM EUF-CMA Security, `main.tex:375-399`)**:
Assuming the discrete logarithm problem in `F` is hard (`F.DiscreteLog`), the native
time-bound Schnorr signature scheme `tbSchnorrNativeROMScheme F n (description n) (width n) tcStar`
is EUF-CMA secure in the random-oracle model (`ROMSignature.EUFCMA`): every uniform
oracle-PPT word forger succeeds with negligible probability. -/
theorem discreteLog_implies_tbRom_eufCma {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (tcStar : ℕ) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => tbSchnorrNativeROMScheme F n (description n) (width n) tcStar) := by
  have hsch := PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme
    hDL hdescription hwidth hwq hchallenge
  obtain ⟨sigBound, hsigBoundPPT, hsigBound⟩ :=
    exists_polyBound_schnorrNativeROMSign F hdescription hwidth
  refine ROMSignature.EUFCMA.of_negligible fun forger hforger => ?_
  have hB := isOraclePPT_tbToSchnorrForger hwidth hsigBoundPPT tcStar hforger
  have hneg := hsch.negligible (tbToSchnorrForger width sigBound tcStar forger) hB
  refine negligible_of_le hneg fun n => ?_
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  exact wordEufCmaGame_tbSchnorr_le_schnorr F n (description n) (width n) tcStar sigBound
    (hsigBound n) forger

/-- An **algebraic TB-Sig forger** in the Algebraic Group Model (`main.tex:335, 375-377`):
a uniform oracle-PPT TB-Sig word forger `forger` accompanied by an algebraic representation
mapping every encoded group element `R` to coefficients `(a₀, a₁)` with
`R = a₀ • g + a₁ • Y`. -/
structure AlgebraicTBForger (description : ℕ → F.Desc) where
  /-- The underlying oracle-PPT TB-Sig word forger. -/
  forger : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)
  /-- Uniform strict oracle-PPT certificate for `forger`. -/
  isOraclePPT : IsOraclePPT (encPair encBits encBits) forger
  /-- Algebraic representation extractor producing `(a₀, a₁)` with `R = a₀ • g + a₁ • Y`
  whenever the commitment word encodes a group element `R`. -/
  reprCoeffs : (n : ℕ) → F.Carrier (description n) → List Bool →
    ZMod (F.order (description n)) × ZMod (F.order (description n))
  /-- Soundness of the algebraic representation on every encoded group element `R`. -/
  repr_sound : ∀ n (Y R : F.Carrier (description n)),
    let c := reprCoeffs n Y (F.encode (description n) R)
    R = c.1 • F.generator (description n) + c.2 • Y

/-- **Theorem 1 (AGM Security, `main.tex:375-377`)**: assuming the discrete logarithm problem
is hard in `F`, every algebraic oracle-PPT adversary `A : AlgebraicTBForger F description`
wins the TB-Sig EUF-CMA experiment with negligible probability. -/
theorem agm_tbSig_eufCma_of_discreteLog {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (tcStar : ℕ) (A : AlgebraicTBForger F description) :
    Negligible fun n =>
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (tbSchnorrNativeROMScheme F n (description n) (width n) tcStar) (A.forger n)) :=
  (discreteLog_implies_tbRom_eufCma F hDL hdescription hwidth hwq hchallenge tcStar).negligible
    A.forger A.isOraclePPT

/-- **Theorem 1 (Contrapositive reduction, `main.tex:375-377`)**: if there exists an
algebraic oracle-PPT forger `A` producing a valid TB-Sig forgery with non-negligible
probability, then there exists a uniform strict-PPT algorithm `S` solving the discrete
logarithm problem in `F` with non-negligible probability. -/
theorem exists_dlog_solver_of_tbForger {description : ℕ → F.Desc}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (tcStar : ℕ) (A : AlgebraicTBForger F description)
    (hforge : ¬ Negligible fun n =>
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (tbSchnorrNativeROMScheme F n (description n) (width n) tcStar) (A.forger n))) :
    ∃ S : ℕ → F.Desc × List Bool → ProbComp (List Bool),
      IsPPTOn (encPair encUnary (encPair F.encDesc encBits)) encBits
        (fun input => S input.1 input.2) ∧
      ¬ Negligible fun n =>
        Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n)) S n) := by
  by_contra hno
  push Not at hno
  exact hforge
    (agm_tbSig_eufCma_of_discreteLog F hno hdescription hwidth hwq hchallenge tcStar A)

end NativeAsymptotic

end Papers.arxiv_2510_03697
