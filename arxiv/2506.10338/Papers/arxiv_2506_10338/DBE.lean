module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptive Chosen-Ciphertext
   Security of Distributed Broadcast Encryption", arXiv:2506.10338,
   https://arxiv.org/abs/2506.10338. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10338.Primitives
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import Mathlib.Data.Finset.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind

/-!
# Distributed Broadcast Encryption: Syntax, Security Models, and AD-CCA to AA-CCA Reduction

This module formalizes Section 3 ("Distributed Broadcast Encryption") of Kwangsu Lee, *Adaptive
Chosen-Ciphertext Security of Distributed Broadcast Encryption* (`arXiv:2506.10338`):

- Section 3.1 (Definition 3.1 and Remark 1): Syntax and correctness of a distributed broadcast
  encryption (DBE) scheme `(Setup, GenKey, IsValid, Encaps, Decaps)` accepting an auxiliary input
  (label) `AU`.
- Section 3.2 (Definition 3.2, `def:dbe-sscca-sec`): Semi-static chosen-ciphertext attack (SS-CCA)
  security.
- Section 3.2 (Definition 3.3, `def:dbe-adcca-sec`): Adaptive chosen-ciphertext attack (AD-CCA)
  security, tracking key-generation (`KQ`), corruption (`CQ`), and decryption (`DQ`) query sets.
- Section 3.2 (Definition 3.4, `def:dbe-aacca-sec`): Active-adaptive chosen-ciphertext attack
  (AA-CCA) security, additionally allowing malicious public-key registrations (`MQ`).
- Section 3.2 (Lemma 3.1, `lem:conv-ad-to-aa`, citing Kolonelos–Malavolta–Wee): Every AD-CCA
  secure DBE scheme is also AA-CCA secure, proved here as an exact zero-loss reduction
  `aaCcaAdvantage Π A = adCcaAdvantage Π (aaToAdAdversary A)`.

## Main definitions

- `Papers.arxiv_2506_10338.DBEScheme`, `DBEScheme.IsAlwaysValid`, `DBEScheme.Correct`: syntax
  and correctness of DBE (Definition 3.1, Remark 1).
- `Papers.arxiv_2506_10338.SSCCAAdversary`, `ssCcaWorld`, `ssCcaExperiment`, `ssCcaAdvantage`:
  semi-static CCA security model (Definition 3.2).
- `Papers.arxiv_2506_10338.ADCCAAdversary`, `adCcaWorld`, `adCcaExperiment`, `adCcaAdvantage`:
  adaptive CCA security model (Definition 3.3).
- `Papers.arxiv_2506_10338.AACCAAdversary`, `aaCcaWorld`, `aaCcaExperiment`, `aaCcaAdvantage`:
  active-adaptive CCA security model (Definition 3.4).
- `Papers.arxiv_2506_10338.aaToAdAdversary`: exact black-box reduction from AA-CCA to AD-CCA.

## Main results

- `Papers.arxiv_2506_10338.eval_aaCcaWorld_eq_adCcaWorld`: the AA-CCA world with `A` has the
  exact same distribution as the AD-CCA world with `aaToAdAdversary A`.
- `Papers.arxiv_2506_10338.aaCcaAdvantage_eq_adCcaAdvantage`: Lemma 3.1 (`lem:conv-ad-to-aa`),
  exact zero-loss equality of AA-CCA and AD-CCA advantages.
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Helper Operations on Finite Key Tables -/

/-- Restrict a partial key table `pks : Fin L → Option UPK` to a recipient subset `S`, modeling
the set `{(j, UPK_j)}_{j ∈ S}` passed to `Encaps` and `Decaps` in Definition 3.1. -/
@[expose] def restrictKeys {L : ℕ} {UPK : Type} (S : Finset (Fin L))
    (pks : Fin L → Option UPK) : Fin L → Option UPK :=
  fun j ↦ if j ∈ S then pks j else none

/-- Evaluating `restrictKeys` at a member `j ∈ S` returns `pks j`. -/
@[simp] theorem restrictKeys_of_mem {L : ℕ} {UPK : Type} {S : Finset (Fin L)}
    (pks : Fin L → Option UPK) {j : Fin L} (hj : j ∈ S) :
    restrictKeys S pks j = pks j := by
  simp [restrictKeys, hj]

/-- Evaluating `restrictKeys` outside `S` returns `none`. -/
@[simp] theorem restrictKeys_of_not_mem {L : ℕ} {UPK : Type} {S : Finset (Fin L)}
    (pks : Fin L → Option UPK) {j : Fin L} (hj : j ∉ S) :
    restrictKeys S pks j = none := by
  simp [restrictKeys, hj]

/-- Pointwise evaluation of `restrictKeys`. -/
theorem restrictKeys_apply {L : ℕ} {UPK : Type} (S : Finset (Fin L))
    (pks : Fin L → Option UPK) (j : Fin L) :
    restrictKeys S pks j = if j ∈ S then pks j else none :=
  rfl

/-- Update a function at a single point `i`. -/
@[expose] def updateFin {L : ℕ} {α : Type} (f : Fin L → α) (i : Fin L) (a : α) : Fin L → α :=
  fun j ↦ if j = i then a else f j

/-- Evaluating `updateFin` at the updated index returns the new value. -/
@[simp] theorem updateFin_self {L : ℕ} {α : Type} (f : Fin L → α) (i : Fin L) (a : α) :
    updateFin f i a i = a := by
  simp [updateFin]

/-- Evaluating `updateFin` at a distinct index returns the original value. -/
@[simp] theorem updateFin_of_ne {L : ℕ} {α : Type} (f : Fin L → α) {i j : Fin L}
    (h : j ≠ i) (a : α) : updateFin f i a j = f j := by
  simp [updateFin, h]

/-- Pointwise evaluation of `updateFin`. -/
theorem updateFin_apply {L : ℕ} {α : Type} (f : Fin L → α) (i : Fin L) (a : α) (j : Fin L) :
    updateFin f i a j = if j = i then a else f j :=
  rfl

/-- Sample an array of `n` independent probabilistic values indexed by `Fin n`. -/
@[expose] def sampleFin {α : Type} : (n : ℕ) → (Fin n → ProbComp α) → ProbComp (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
    let head ← f 0
    let tail ← sampleFin n (fun j ↦ f j.succ)
    return Fin.cons head tail

/-- Base-case evaluation law for `sampleFin 0`. -/
@[simp] theorem eval_sampleFin_zero {α : Type} (f : Fin 0 → ProbComp α) :
    ProbComp.eval (sampleFin 0 f) = PMF.pure Fin.elim0 := by
  simp only [sampleFin, ProbComp.eval_pure]

/-- Inductive evaluation law for `sampleFin (n + 1)`. -/
theorem eval_sampleFin_succ {α : Type} (n : ℕ) (f : Fin (n + 1) → ProbComp α) :
    ProbComp.eval (sampleFin (n + 1) f) =
      (ProbComp.eval (f 0)).bind fun head ↦
        (ProbComp.eval (sampleFin n (fun j ↦ f j.succ))).bind fun tail ↦
          PMF.pure (Fin.cons head tail) := by
  simp only [sampleFin, ProbComp.eval_bind, ProbComp.eval_pure]

/-! ### Section 3.1: Distributed Broadcast Encryption (Definition 3.1 and Remark 1) -/

/-- Definition 3.1 and Remark 1: A distributed broadcast encryption (DBE) scheme for `L` users
with public parameters `PP`, user private keys `USK`, user public keys `UPK`, ciphertext headers
`CH`, session keys `CK`, and auxiliary input (label) `AU`. -/
structure DBEScheme (L : ℕ) (PP USK UPK CH CK AU : Type) where
  /-- Setup algorithm `Setup(1^λ, 1^L)` producing public parameters `PP`. -/
  setup : ProbComp PP
  /-- Distributed user key generation `GenKey(i, PP)` producing `(USK_i, UPK_i)`. -/
  genKey : Fin L → PP → ProbComp (USK × UPK)
  /-- Public key validity test `IsValid(j, UPK_j, PP) → {0, 1}`. -/
  isValid : Fin L → UPK → PP → ProbComp Bool
  /-- Encapsulation `Encaps(S, {(j, UPK_j)}_{j ∈ S}, PP, AU) → (CH, CK)`. -/
  encaps : Finset (Fin L) → (Fin L → Option UPK) → PP → AU → ProbComp (CH × CK)
  /-- Decapsulation `Decaps(S, CH, i, USK_i, {(j, UPK_j)}_{j ∈ S}, PP, AU) → CK ∪ {⊥}`. -/
  decaps : Finset (Fin L) → CH → Fin L → USK → (Fin L → Option UPK) → PP → AU →
    ProbComp (Option CK)

namespace DBEScheme

variable {L : ℕ} {PP USK UPK CH CK AU : Type}

/-- A public key `upk` for user `j` under `pp` is unconditionally valid when `IsValid(j, upk, pp)`
accepts with probability 1. -/
@[expose] def IsAlwaysValid (dbe : DBEScheme L PP USK UPK CH CK AU) (j : Fin L) (upk : UPK)
    (pp : PP) : Prop :=
  ProbComp.eval (dbe.isValid j upk pp) = PMF.pure true

/-- Characterization of `DBEScheme.IsAlwaysValid`. -/
theorem isAlwaysValid_iff (dbe : DBEScheme L PP USK UPK CH CK AU) (j : Fin L) (upk : UPK)
    (pp : PP) :
    dbe.IsAlwaysValid j upk pp ↔ ProbComp.eval (dbe.isValid j upk pp) = PMF.pure true :=
  Iff.rfl

/-- Definition 3.1 (Correctness of DBE):
1. Every honestly generated public key passes `IsValid` with probability 1.
2. For every `pp` from `Setup`, every `(usk_i, upk_i)` from `GenKey(i, pp)`, every key table
   `pks` assigning `upk_i` to `i` and valid keys to all `j ∈ S`, every `S` with `i ∈ S`, and
   every auxiliary input `au`, decapsulation recovers the encapsulated session key `ck`. -/
structure Correct (dbe : DBEScheme L PP USK UPK CH CK AU) : Prop where
  /-- Honestly generated public keys always pass `IsValid`. -/
  honest_valid :
    ∀ pp ∈ (ProbComp.eval dbe.setup).support,
      ∀ i, ∀ kp ∈ (ProbComp.eval (dbe.genKey i pp)).support,
        dbe.IsAlwaysValid i kp.2 pp
  /-- Decapsulation recovers the encapsulated session key whenever `i ∈ S` and all recipient
  public keys are valid. -/
  decaps_eq :
    ∀ pp ∈ (ProbComp.eval dbe.setup).support,
      ∀ (i : Fin L), ∀ kp ∈ (ProbComp.eval (dbe.genKey i pp)).support,
      ∀ (S : Finset (Fin L)), i ∈ S →
      ∀ (pks : Fin L → Option UPK),
        pks i = some kp.2 →
        (∀ j ∈ S, ∃ upk, pks j = some upk ∧ dbe.IsAlwaysValid j upk pp) →
      ∀ (au : AU),
      ∀ enc ∈ (ProbComp.eval (dbe.encaps S (restrictKeys S pks) pp au)).support,
      ∀ res ∈ (ProbComp.eval
        (dbe.decaps S enc.1 i kp.1 (restrictKeys S pks) pp au)).support,
        res = some enc.2

end DBEScheme

/-! ### Section 3.2: Semi-Static CCA Security (Definition 3.2, `def:dbe-sscca-sec`) -/

/-- Decryption oracle query in the SS-CCA experiment: `(S, CH, i, extKeys, AU)` where `extKeys`
supplies valid public keys for any recipients `j ∈ S \ S̃`. -/
structure SSDecQuery (L : ℕ) (UPK CH AU : Type) where
  /-- Recipient set `S ⊆ [L]`. -/
  users : Finset (Fin L)
  /-- Ciphertext header `CH`. -/
  header : CH
  /-- Decapsulating user index `i ∈ S ∩ S̃`. -/
  idx : Fin L
  /-- Public keys for users `j ∈ S \ S̃` outside the committed set. -/
  extKeys : Fin L → Option UPK
  /-- Auxiliary input (label) `AU`. -/
  aux : AU

/-- Oracle specification for SS-CCA decryption queries. -/
abbrev SSDecSpec (L : ℕ) (UPK CH CK AU : Type) :
    OracleSpec (SSDecQuery L UPK CH AU) :=
  fun _ ↦ Option CK

/-- An adversary against the SS-CCA experiment (Definition 3.2) with internal states `σ₀, σ₁`. -/
structure SSCCAAdversary (L : ℕ) (PP UPK CH CK AU σ₀ σ₁ : Type) where
  /-- Init phase: commit an initial set `S̃ ⊆ [L]` and challenge label `AU*`. -/
  init : ProbComp (Finset (Fin L) × AU × σ₀)
  /-- Query Phase 1: given `PP` and `{UPK_j}_{j ∈ S̃}`, make decryption queries and output a
  challenge set `S* ⊆ S̃` and saved state `σ₁`. -/
  phase1 : σ₀ → PP → (Fin L → Option UPK) →
    ProbOracleComp (SSDecSpec L UPK CH CK AU) (Finset (Fin L) × σ₁)
  /-- Query Phase 2 and Guess: given `(CH*, CK_μ*)`, make decryption queries and output `μ'`. -/
  phase2 : σ₁ → CH × CK → ProbOracleComp (SSDecSpec L UPK CH CK AU) Bool

section SSCCA

variable {L : ℕ} {PP USK UPK CH CK AU σ₀ σ₁ : Type}

/-- Merge challenger-generated public keys on `sTilde` with adversary-supplied keys outside
`sTilde`, restricted to `S`. -/
@[expose] def mergeSSKeys (sTilde S : Finset (Fin L)) (chalPks extPks : Fin L → Option UPK) :
    Fin L → Option UPK :=
  restrictKeys S (fun j ↦ if j ∈ sTilde then chalPks j else extPks j)

/-- Evaluating `mergeSSKeys` at `j ∈ S ∩ sTilde` returns `chalPks j`. -/
@[simp] theorem mergeSSKeys_of_mem_left {sTilde S : Finset (Fin L)}
    (chalPks extPks : Fin L → Option UPK) {j : Fin L} (hjS : j ∈ S) (hjT : j ∈ sTilde) :
    mergeSSKeys sTilde S chalPks extPks j = chalPks j := by
  simp [mergeSSKeys, hjS, hjT]

/-- Evaluating `mergeSSKeys` at `j ∈ S \ sTilde` returns `extPks j`. -/
@[simp] theorem mergeSSKeys_of_mem_right {sTilde S : Finset (Fin L)}
    (chalPks extPks : Fin L → Option UPK) {j : Fin L} (hjS : j ∈ S) (hjT : j ∉ sTilde) :
    mergeSSKeys sTilde S chalPks extPks j = extPks j := by
  simp [mergeSSKeys, hjS, hjT]

/-- Evaluating `mergeSSKeys` outside `S` returns `none`. -/
@[simp] theorem mergeSSKeys_of_not_mem {sTilde S : Finset (Fin L)}
    (chalPks extPks : Fin L → Option UPK) {j : Fin L} (hjS : j ∉ S) :
    mergeSSKeys sTilde S chalPks extPks j = none := by
  simp [mergeSSKeys, hjS]

/-- Pointwise evaluation of `mergeSSKeys`. -/
theorem mergeSSKeys_apply (sTilde S : Finset (Fin L)) (chalPks extPks : Fin L → Option UPK)
    (j : Fin L) :
    mergeSSKeys sTilde S chalPks extPks j =
      if j ∈ S then (if j ∈ sTilde then chalPks j else extPks j) else none :=
  rfl

/-- Sample keys for all `j ∈ sTilde` under `dbe.genKey`. -/
@[expose] def sampleSSKeys (dbe : DBEScheme L PP USK UPK CH CK AU) (sTilde : Finset (Fin L))
    (pp : PP) : ProbComp (Fin L → Option (USK × UPK)) :=
  sampleFin L fun j ↦
    if j ∈ sTilde then some <$> dbe.genKey j pp else pure none

/-- Decryption oracle for the SS-CCA experiment. The predicate `allow q` enforces Phase-2
non-challenge admissibility (`True` in Phase 1). External keys outside `sTilde` must satisfy
`IsAlwaysValid`. -/
@[expose] noncomputable def ssDecOracle (dbe : DBEScheme L PP USK UPK CH CK AU)
    (sTilde : Finset (Fin L)) (pp : PP) (keys : Fin L → Option (USK × UPK))
    (allow : SSDecQuery L UPK CH AU → Bool) (q : SSDecQuery L UPK CH AU) :
    ProbComp (Option CK) := by
  classical
  exact if allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ dbe.IsAlwaysValid j upk pp) then
    match keys q.idx with
    | some (sk, _) =>
      dbe.decaps q.users q.header q.idx sk
        (mergeSSKeys sTilde q.users (fun j ↦ (keys j).map Prod.snd) q.extKeys) pp q.aux
    | none => pure none
  else
    pure none

/-- On an admissible query, `ssDecOracle` invokes `dbe.decaps` using `keys q.idx`. -/
theorem ssDecOracle_of_adm (dbe : DBEScheme L PP USK UPK CH CK AU)
    (sTilde : Finset (Fin L)) (pp : PP) (keys : Fin L → Option (USK × UPK))
    (allow : SSDecQuery L UPK CH AU → Bool) (q : SSDecQuery L UPK CH AU)
    (hadm : allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde →
        ∃ upk, q.extKeys j = some upk ∧ dbe.IsAlwaysValid j upk pp)) :
    ssDecOracle dbe sTilde pp keys allow q =
      match keys q.idx with
      | some (sk, _) =>
        dbe.decaps q.users q.header q.idx sk
          (mergeSSKeys sTilde q.users (fun j ↦ (keys j).map Prod.snd) q.extKeys) pp q.aux
      | none => pure none := by
  classical
  dsimp only [ssDecOracle]
  exact ite_eq_left hadm

/-- On an inadmissible query, `ssDecOracle` returns `pure none`. -/
theorem ssDecOracle_of_not_adm (dbe : DBEScheme L PP USK UPK CH CK AU)
    (sTilde : Finset (Fin L)) (pp : PP) (keys : Fin L → Option (USK × UPK))
    (allow : SSDecQuery L UPK CH AU → Bool) (q : SSDecQuery L UPK CH AU)
    (hnadm : ¬(allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde →
        ∃ upk, q.extKeys j = some upk ∧ dbe.IsAlwaysValid j upk pp))) :
    ssDecOracle dbe sTilde pp keys allow q = pure none := by
  classical
  dsimp only [ssDecOracle]
  exact ite_eq_right hnadm

/-- The `μ`-world of the SS-CCA experiment (Definition 3.2, `def:dbe-sscca-sec`), parameterized by
the Phase-2 admissibility predicate `allowPhase2 chStar auStar q`. When `μ = false` the real
session key `CK*` is given; when `μ = true` a fresh uniform key `RK ← $ᵗ CK` is given. On an
inadmissible challenge `S* ⊈ S̃`, returns `false` in both worlds (so the hidden-bit game has zero
advantage). -/
@[expose] noncomputable def ssCcaWorld [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU)
    (allowPhase2 : CH → AU → SSDecQuery L UPK CH AU → Bool)
    (A : SSCCAAdversary L PP UPK CH CK AU σ₀ σ₁) (μ : Bool) : Experiment := do
  let (sTilde, auStar, st₀) ← A.init
  let pp ← dbe.setup
  let keys ← sampleSSKeys dbe sTilde pp
  let pks : Fin L → Option UPK := fun j ↦ (keys j).map Prod.snd
  let (sStar, st₁) ← (A.phase1 st₀ pp pks).run (ssDecOracle dbe sTilde pp keys (fun _ ↦ true))
  if sStar ⊆ sTilde then
    let (chStar, ckReal) ← dbe.encaps sStar (restrictKeys sStar pks) pp auStar
    let ckRand ← $ᵗ CK
    let ckChal := if μ then ckRand else ckReal
    (A.phase2 st₁ (chStar, ckChal)).run
      (ssDecOracle dbe sTilde pp keys (allowPhase2 chStar auStar))
  else
    return false

/-- Evaluation law for `ssCcaWorld`. -/
theorem eval_ssCcaWorld [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU)
    (allowPhase2 : CH → AU → SSDecQuery L UPK CH AU → Bool)
    (A : SSCCAAdversary L PP UPK CH CK AU σ₀ σ₁) (μ : Bool) :
    ProbComp.eval (ssCcaWorld dbe allowPhase2 A μ) =
      (ProbComp.eval A.init).bind fun ⟨sTilde, auStar, st₀⟩ ↦
        (ProbComp.eval dbe.setup).bind fun pp ↦
          (ProbComp.eval (sampleSSKeys dbe sTilde pp)).bind fun keys ↦
            let pks : Fin L → Option UPK := fun j ↦ (keys j).map Prod.snd
            (ProbComp.eval ((A.phase1 st₀ pp pks).run
              (ssDecOracle dbe sTilde pp keys (fun _ ↦ true)))).bind fun ⟨sStar, st₁⟩ ↦
              if sStar ⊆ sTilde then
                (ProbComp.eval (dbe.encaps sStar (restrictKeys sStar pks) pp auStar)).bind
                  fun ⟨chStar, ckReal⟩ ↦
                    (PMF.uniformOfFintype CK).bind fun ckRand ↦
                      ProbComp.eval ((A.phase2 st₁ (chStar, if μ then ckRand else ckReal)).run
                        (ssDecOracle dbe sTilde pp keys (allowPhase2 chStar auStar)))
              else
                PMF.pure false := by
  simp only [ssCcaWorld, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨sTilde, auStar, st₀⟩ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun keys ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun ⟨sStar, st₁⟩ ↦ ?_)
  by_cases hs : sStar ⊆ sTilde
  · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
  · simp only [hs, ↓reduceIte, ProbComp.eval_pure]

/-- Definition 3.2 (`def:dbe-sscca-sec`): the SS-CCA bit-guessing experiment `μ ← {0, 1}`,
outputting `μ' == μ`. -/
@[expose] noncomputable def ssCcaExperiment [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU)
    (allowPhase2 : CH → AU → SSDecQuery L UPK CH AU → Bool)
    (A : SSCCAAdversary L PP UPK CH CK AU σ₀ σ₁) : Experiment :=
  Experiment.guessBit (ssCcaWorld dbe allowPhase2 A)

/-- SS-CCA guessing advantage `Adv^{SS-CCA}_{DBE, A} = |Pr[μ = μ'] - 1/2|` (Definition 3.2). -/
@[expose] noncomputable def ssCcaAdvantage [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU)
    (allowPhase2 : CH → AU → SSDecQuery L UPK CH AU → Bool)
    (A : SSCCAAdversary L PP UPK CH CK AU σ₀ σ₁) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (ssCcaExperiment dbe allowPhase2 A))

/-- Exact bridge between two-world SS-CCA distinguishing advantage and twice the SS-CCA guessing
advantage. -/
theorem two_mul_ssCcaAdvantage_eq [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU)
    (allowPhase2 : CH → AU → SSDecQuery L UPK CH AU → Bool)
    (A : SSCCAAdversary L PP UPK CH CK AU σ₀ σ₁) :
    2 * ssCcaAdvantage dbe allowPhase2 A =
      Experiment.advantage (ssCcaWorld dbe allowPhase2 A false)
        (ssCcaWorld dbe allowPhase2 A true) :=
  (Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit (ssCcaWorld dbe allowPhase2 A)).symm

/-- Standard Phase-2 admissibility requiring `CH ≠ CH*`. -/
@[expose] def ssAllowNeHeader [DecidableEq CH] (chStar : CH) (_ : AU)
    (q : SSDecQuery L UPK CH AU) : Bool :=
  decide (q.header ≠ chStar)

/-- Label-distinct Phase-2 admissibility requiring `AU ≠ AU*`. -/
@[expose] def ssAllowNeAux [DecidableEq AU] (_ : CH) (auStar : AU)
    (q : SSDecQuery L UPK CH AU) : Bool :=
  decide (q.aux ≠ auStar)

/-- Characterization of `ssAllowNeAux`. -/
theorem ssAllowNeAux_eq_true_iff [DecidableEq AU] (chStar : CH) (auStar : AU)
    (q : SSDecQuery L UPK CH AU) :
    ssAllowNeAux chStar auStar q = true ↔ q.aux ≠ auStar := by
  simp [ssAllowNeAux]

/-- `ssAllowNeAux` holds whenever `q.aux ≠ auStar`. -/
@[simp] theorem ssAllowNeAux_of_ne [DecidableEq AU] (chStar : CH) (auStar : AU)
    (q : SSDecQuery L UPK CH AU) (h : q.aux ≠ auStar) :
    ssAllowNeAux chStar auStar q = true := by
  simp [ssAllowNeAux, h]

end SSCCA

/-! ### Section 3.2: Adaptive CCA Security (Definition 3.3, `def:dbe-adcca-sec`) -/

/-- Phase-1 queries in the AD-CCA experiment: key generation, key corruption, and decryption. -/
inductive ADQuery1 (L : ℕ) (CH AU : Type) : Type where
  /-- Key generation query on user index `i`. -/
  | genKey (i : Fin L) : ADQuery1 L CH AU
  /-- Key corruption query on user index `i`. -/
  | corrupt (i : Fin L) : ADQuery1 L CH AU
  /-- Decryption query on `(S, CH, i, AU)`. -/
  | decaps (users : Finset (Fin L)) (header : CH) (idx : Fin L) (aux : AU) : ADQuery1 L CH AU

/-- Response types for Phase-1 AD-CCA queries. -/
@[expose] def ADQuery1Resp (L : ℕ) (USK UPK CH CK AU : Type) : ADQuery1 L CH AU → Type
  | .genKey _ => Option UPK
  | .corrupt _ => Option USK
  | .decaps _ _ _ _ => Option CK

/-- Phase-2 decryption query `(S, CH, i, AU)` in AD-CCA and AA-CCA experiments. -/
structure ADQuery2 (L : ℕ) (CH AU : Type) where
  /-- Recipient set `S`. -/
  users : Finset (Fin L)
  /-- Ciphertext header `CH`. -/
  header : CH
  /-- Decapsulating user index `i`. -/
  idx : Fin L
  /-- Auxiliary input `AU`. -/
  aux : AU

/-- Oracle specification for Phase-2 decryption queries. -/
abbrev ADQuery2Spec (L : ℕ) (CH CK AU : Type) : OracleSpec (ADQuery2 L CH AU) :=
  fun _ ↦ Option CK

/-- An adversary against the AD-CCA experiment (Definition 3.3) with saved state `σ`. -/
structure ADCCAAdversary (L : ℕ) (PP USK UPK CH CK AU σ : Type) where
  /-- Query Phase 1: given `PP`, query `GenKey`/`Corrupt`/`Decaps` and submit `S*` and state. -/
  phase1 : PP → ProbOracleComp (ADQuery1Resp L USK UPK CH CK AU) (Finset (Fin L) × σ)
  /-- Query Phase 2 and Guess: given `(CH*, CK_μ*)`, query `Decaps` and output guess `μ'`. -/
  phase2 : σ → CH × CK → ProbOracleComp (ADQuery2Spec L CH CK AU) Bool

/-- Challenger state in the AD-CCA experiment: query sets `KQ`, `CQ`, `DQ` and stored keys. -/
@[ext] structure ADState (L : ℕ) (USK UPK : Type) where
  /-- Set `KQ` of users whose keys were generated. -/
  kq : Finset (Fin L)
  /-- Set `CQ` of corrupted users. -/
  cq : Finset (Fin L)
  /-- Set `DQ` of users queried to the decryption oracle. -/
  dq : Finset (Fin L)
  /-- Private keys indexed by user. -/
  sks : Fin L → Option USK
  /-- Public keys indexed by user. -/
  pks : Fin L → Option UPK

/-- Initial empty AD-CCA challenger state (`KQ = CQ = DQ = ∅`). -/
@[expose, simps] def ADState.empty (L : ℕ) (USK UPK : Type) : ADState L USK UPK where
  kq := ∅
  cq := ∅
  dq := ∅
  sks := fun _ ↦ none
  pks := fun _ ↦ none

section ADCCA

variable {L : ℕ} {PP USK UPK CH CK AU σ : Type}

/-- Phase-1 stateful oracle handler for AD-CCA (Definition 3.3, `def:dbe-adcca-sec`). -/
@[expose] def adPhase1Oracle (dbe : DBEScheme L PP USK UPK CH CK AU) (pp : PP)
    (q : ADQuery1 L CH AU) :
    StateT (ADState L USK UPK) ProbComp (ADQuery1Resp L USK UPK CH CK AU q) := fun st ↦
  match q with
  | .genKey i =>
    if i ∉ st.kq then do
      let (sk, pk) ← dbe.genKey i pp
      let st' : ADState L USK UPK := {
        st with
        kq := insert i st.kq
        sks := updateFin st.sks i (some sk)
        pks := updateFin st.pks i (some pk)
      }
      return (some pk, st')
    else
      return (none, st)
  | .corrupt i =>
    if i ∈ st.kq ∧ i ∉ st.cq ∧ i ∉ st.dq then
      return (st.sks i, { st with cq := insert i st.cq })
    else
      return (none, st)
  | .decaps S ch i au =>
    if S ⊆ st.kq \ st.cq ∧ i ∈ S then
      match st.sks i with
      | some sk => do
        let res ← dbe.decaps S ch i sk (restrictKeys S st.pks) pp au
        return (res, { st with dq := insert i st.dq })
      | none => return (none, st)
    else
      return (none, st)

/-- `adPhase1Oracle` behavior on key-generation queries. -/
theorem adPhase1Oracle_genKey (dbe : DBEScheme L PP USK UPK CH CK AU) (pp : PP) (i : Fin L)
    (st : ADState L USK UPK) :
    (adPhase1Oracle dbe pp (.genKey i)).run st =
      if i ∉ st.kq then do
        let (sk, pk) ← dbe.genKey i pp
        let st' : ADState L USK UPK := {
          st with
          kq := insert i st.kq
          sks := updateFin st.sks i (some sk)
          pks := updateFin st.pks i (some pk)
        }
        return (some pk, st')
      else
        return (none, st) :=
  rfl

/-- `adPhase1Oracle` behavior on corruption queries. -/
theorem adPhase1Oracle_corrupt (dbe : DBEScheme L PP USK UPK CH CK AU) (pp : PP) (i : Fin L)
    (st : ADState L USK UPK) :
    (adPhase1Oracle dbe pp (.corrupt i)).run st =
      if i ∈ st.kq ∧ i ∉ st.cq ∧ i ∉ st.dq then
        return (st.sks i, { st with cq := insert i st.cq })
      else
        return (none, st) :=
  rfl

/-- `adPhase1Oracle` behavior on decryption queries. -/
theorem adPhase1Oracle_decaps (dbe : DBEScheme L PP USK UPK CH CK AU) (pp : PP)
    (S : Finset (Fin L)) (ch : CH) (i : Fin L) (au : AU) (st : ADState L USK UPK) :
    (adPhase1Oracle dbe pp (.decaps S ch i au)).run st =
      if S ⊆ st.kq \ st.cq ∧ i ∈ S then
        match st.sks i with
        | some sk => do
          let res ← dbe.decaps S ch i sk (restrictKeys S st.pks) pp au
          return (res, { st with dq := insert i st.dq })
        | none => return (none, st)
      else
        return (none, st) :=
  rfl

/-- Phase-2 stateful oracle handler for AD-CCA: rejects queries with `CH = CH*`. -/
@[expose] def adPhase2Oracle [DecidableEq CH] (dbe : DBEScheme L PP USK UPK CH CK AU) (pp : PP)
    (chStar : CH) (q : ADQuery2 L CH AU) :
    StateT (ADState L USK UPK) ProbComp (Option CK) := fun st ↦
  if q.users ⊆ st.kq \ st.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then
    match st.sks q.idx with
    | some sk => do
      let res ← dbe.decaps q.users q.header q.idx sk (restrictKeys q.users st.pks) pp q.aux
      return (res, { st with dq := insert q.idx st.dq })
    | none => return (none, st)
  else
    return (none, st)

/-- State-transition law for `adPhase2Oracle`. -/
theorem adPhase2Oracle_run [DecidableEq CH] (dbe : DBEScheme L PP USK UPK CH CK AU) (pp : PP)
    (chStar : CH) (q : ADQuery2 L CH AU) (st : ADState L USK UPK) :
    (adPhase2Oracle dbe pp chStar q).run st =
      if q.users ⊆ st.kq \ st.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then
        match st.sks q.idx with
        | some sk => do
          let res ← dbe.decaps q.users q.header q.idx sk (restrictKeys q.users st.pks) pp q.aux
          return (res, { st with dq := insert q.idx st.dq })
        | none => return (none, st)
      else
        return (none, st) :=
  rfl

/-- The `μ`-world of the AD-CCA experiment (Definition 3.3, `def:dbe-adcca-sec`). The challenge
uses default auxiliary input `au₀` (modeling `-`). -/
@[expose] noncomputable def adCcaWorld [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : ADCCAAdversary L PP USK UPK CH CK AU σ) (μ : Bool) : Experiment := do
  let pp ← dbe.setup
  let ((sStar, stA), st) ← ((A.phase1 pp).runState (adPhase1Oracle dbe pp)).run
    (ADState.empty L USK UPK)
  if sStar ⊆ st.kq \ st.cq then
    let (chStar, ckReal) ← dbe.encaps sStar (restrictKeys sStar st.pks) pp au₀
    let ckRand ← $ᵗ CK
    let ckChal := if μ then ckRand else ckReal
    let (guess, _) ←
      ((A.phase2 stA (chStar, ckChal)).runState (adPhase2Oracle dbe pp chStar)).run st
    return guess
  else
    return false

/-- Evaluation law for `adCcaWorld`. -/
theorem eval_adCcaWorld [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : ADCCAAdversary L PP USK UPK CH CK AU σ) (μ : Bool) :
    ProbComp.eval (adCcaWorld dbe au₀ A μ) =
      (ProbComp.eval dbe.setup).bind fun pp ↦
        (ProbComp.eval (((A.phase1 pp).runState (adPhase1Oracle dbe pp)).run
          (ADState.empty L USK UPK))).bind fun ⟨⟨sStar, stA⟩, st⟩ ↦
            if sStar ⊆ st.kq \ st.cq then
              (ProbComp.eval (dbe.encaps sStar (restrictKeys sStar st.pks) pp au₀)).bind
                fun ⟨chStar, ckReal⟩ ↦
                  (PMF.uniformOfFintype CK).bind fun ckRand ↦
                    (ProbComp.eval (((A.phase2 stA
                      (chStar, if μ then ckRand else ckReal)).runState
                        (adPhase2Oracle dbe pp chStar)).run st)).bind fun x ↦ PMF.pure x.1
            else
              PMF.pure false := by
  simp only [adCcaWorld, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun ⟨⟨sStar, stA⟩, st⟩ ↦ ?_)
  by_cases hs : sStar ⊆ st.kq \ st.cq
  · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  · simp only [hs, ↓reduceIte, ProbComp.eval_pure]

/-- Definition 3.3 (`def:dbe-adcca-sec`): the AD-CCA bit-guessing experiment `μ ← {0, 1}`,
outputting `μ' == μ`. -/
@[expose] noncomputable def adCcaExperiment [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : ADCCAAdversary L PP USK UPK CH CK AU σ) : Experiment :=
  Experiment.guessBit (adCcaWorld dbe au₀ A)

/-- Evaluation law for `adCcaExperiment`. -/
theorem eval_adCcaExperiment [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : ADCCAAdversary L PP USK UPK CH CK AU σ) :
    ProbComp.eval (adCcaExperiment dbe au₀ A) =
      (PMF.uniformOfFintype Bool).bind fun μ ↦
        (ProbComp.eval (adCcaWorld dbe au₀ A μ)).map (· == μ) := by
  simp only [adCcaExperiment, Experiment.eval_guessBit]

/-- AD-CCA guessing advantage `Adv^{AD-CCA}_{DBE, A} = |Pr[μ = μ'] - 1/2|` (Definition 3.3). -/
@[expose] noncomputable def adCcaAdvantage [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : ADCCAAdversary L PP USK UPK CH CK AU σ) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (adCcaExperiment dbe au₀ A))

/-- Express `adCcaAdvantage` via any distributionally equivalent bit-guessing experiment. -/
theorem adCcaAdvantage_eq_guessingAdvantage_of_eval_eq [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : ADCCAAdversary L PP USK UPK CH CK AU σ) {E : Experiment}
    (h : ProbComp.eval E = ProbComp.eval (adCcaExperiment dbe au₀ A)) :
    adCcaAdvantage dbe au₀ A = Game.guessingAdvantage (ProbComp.eval E) := by
  rw [adCcaAdvantage, h]

end ADCCA

/-! ### Section 3.2: Active-Adaptive CCA Security (Definition 3.4) and Lemma 3.1 -/

/-- Phase-1 queries in the AA-CCA experiment: key generation, key corruption, malicious key
registration, and decryption. -/
inductive AAQuery1 (L : ℕ) (UPK CH AU : Type) : Type where
  /-- Honest key generation query on `i ∉ KQ ∪ MQ`. -/
  | genKey (i : Fin L) : AAQuery1 L UPK CH AU
  /-- Key corruption query on `i ∈ KQ \ (CQ ∪ DQ)`. -/
  | corrupt (i : Fin L) : AAQuery1 L UPK CH AU
  /-- Malicious key registration query on `i ∉ KQ ∪ MQ` with adversary-chosen `UPK_i`. -/
  | malicious (i : Fin L) (upk : UPK) : AAQuery1 L UPK CH AU
  /-- Decryption query on `(S, CH, i, AU)` with `S ⊆ KQ \ (CQ ∪ MQ)` and `i ∈ S`. -/
  | decaps (users : Finset (Fin L)) (header : CH) (idx : Fin L) (aux : AU) :
      AAQuery1 L UPK CH AU

/-- Response types for Phase-1 AA-CCA queries. -/
@[expose] def AAQuery1Resp (L : ℕ) (USK UPK CH CK AU : Type) : AAQuery1 L UPK CH AU → Type
  | .genKey _ => Option UPK
  | .corrupt _ => Option USK
  | .malicious _ _ => Bool
  | .decaps _ _ _ _ => Option CK

/-- An adversary against the AA-CCA experiment (Definition 3.4) with saved state `σ`. -/
structure AACCAAdversary (L : ℕ) (PP USK UPK CH CK AU σ : Type) where
  /-- Query Phase 1: given `PP`, query `GenKey`/`Corrupt`/`Malicious`/`Decaps` and output `S*`. -/
  phase1 : PP → ProbOracleComp (AAQuery1Resp L USK UPK CH CK AU) (Finset (Fin L) × σ)
  /-- Query Phase 2 and Guess: given `(CH*, CK_μ*)`, query `Decaps` and output guess `μ'`. -/
  phase2 : σ → CH × CK → ProbOracleComp (ADQuery2Spec L CH CK AU) Bool

/-- Challenger state in the AA-CCA experiment: query sets `KQ`, `CQ`, `MQ`, `DQ` and keys. -/
structure AAState (L : ℕ) (USK UPK : Type) where
  /-- Honest key generation query set `KQ`. -/
  kq : Finset (Fin L)
  /-- Corrupted key set `CQ`. -/
  cq : Finset (Fin L)
  /-- Maliciously registered key set `MQ`. -/
  mq : Finset (Fin L)
  /-- Decryption query set `DQ`. -/
  dq : Finset (Fin L)
  /-- Private keys indexed by user. -/
  sks : Fin L → Option USK
  /-- Public keys indexed by user (honest on `KQ`, malicious on `MQ`). -/
  pks : Fin L → Option UPK

/-- Initial empty AA-CCA challenger state (`KQ = CQ = MQ = DQ = ∅`). -/
@[expose] def AAState.empty (L : ℕ) (USK UPK : Type) : AAState L USK UPK where
  kq := ∅
  cq := ∅
  mq := ∅
  dq := ∅
  sks := fun _ ↦ none
  pks := fun _ ↦ none

section AACCA

variable {L : ℕ} {PP USK UPK CH CK AU σ : Type}

/-- Phase-1 stateful oracle handler for AA-CCA (Definition 3.4, `def:dbe-aacca-sec`), tracking `DQ`
consistently with Definition 3.3 and the initialization of `DQ` in Definition 3.4. -/
@[expose] def aaPhase1Oracle (dbe : DBEScheme L PP USK UPK CH CK AU) (pp : PP)
    (q : AAQuery1 L UPK CH AU) :
    StateT (AAState L USK UPK) ProbComp (AAQuery1Resp L USK UPK CH CK AU q) := fun st ↦
  match q with
  | .genKey i =>
    if i ∉ st.kq ∧ i ∉ st.mq then do
      let (sk, pk) ← dbe.genKey i pp
      let st' : AAState L USK UPK := {
        st with
        kq := insert i st.kq
        sks := updateFin st.sks i (some sk)
        pks := updateFin st.pks i (some pk)
      }
      return (some pk, st')
    else
      return (none, st)
  | .corrupt i =>
    if i ∈ st.kq ∧ i ∉ st.cq ∧ i ∉ st.dq then
      return (st.sks i, { st with cq := insert i st.cq })
    else
      return (none, st)
  | .malicious i upk =>
    if i ∉ st.kq ∧ i ∉ st.mq then
      let st' : AAState L USK UPK := {
        st with
        mq := insert i st.mq
        pks := updateFin st.pks i (some upk)
      }
      return (true, st')
    else
      return (false, st)
  | .decaps S ch i au =>
    if S ⊆ st.kq \ (st.cq ∪ st.mq) ∧ i ∈ S then
      match st.sks i with
      | some sk => do
        let res ← dbe.decaps S ch i sk (restrictKeys S st.pks) pp au
        return (res, { st with dq := insert i st.dq })
      | none => return (none, st)
    else
      return (none, st)

/-- Phase-2 stateful oracle handler for AA-CCA: rejects queries with `CH = CH*`. -/
@[expose] def aaPhase2Oracle [DecidableEq CH] (dbe : DBEScheme L PP USK UPK CH CK AU) (pp : PP)
    (chStar : CH) (q : ADQuery2 L CH AU) :
    StateT (AAState L USK UPK) ProbComp (Option CK) := fun st ↦
  if q.users ⊆ st.kq \ (st.cq ∪ st.mq) ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then
    match st.sks q.idx with
    | some sk => do
      let res ← dbe.decaps q.users q.header q.idx sk (restrictKeys q.users st.pks) pp q.aux
      return (res, { st with dq := insert q.idx st.dq })
    | none => return (none, st)
  else
    return (none, st)

/-- The `μ`-world of the AA-CCA experiment (Definition 3.4, `def:dbe-aacca-sec`). -/
@[expose] noncomputable def aaCcaWorld [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : AACCAAdversary L PP USK UPK CH CK AU σ) (μ : Bool) : Experiment := do
  let pp ← dbe.setup
  let ((sStar, stA), st) ← ((A.phase1 pp).runState (aaPhase1Oracle dbe pp)).run
    (AAState.empty L USK UPK)
  if sStar ⊆ st.kq \ (st.cq ∪ st.mq) then
    let (chStar, ckReal) ← dbe.encaps sStar (restrictKeys sStar st.pks) pp au₀
    let ckRand ← $ᵗ CK
    let ckChal := if μ then ckRand else ckReal
    let (guess, _) ←
      ((A.phase2 stA (chStar, ckChal)).runState (aaPhase2Oracle dbe pp chStar)).run st
    return guess
  else
    return false

/-- Definition 3.4 (`def:dbe-aacca-sec`): the AA-CCA bit-guessing experiment. -/
@[expose] noncomputable def aaCcaExperiment [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : AACCAAdversary L PP USK UPK CH CK AU σ) : Experiment :=
  Experiment.guessBit (aaCcaWorld dbe au₀ A)

/-- AA-CCA guessing advantage `Adv^{AA-CCA}_{DBE, A} = |Pr[μ = μ'] - 1/2|` (Definition 3.4). -/
@[expose] noncomputable def aaCcaAdvantage [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : AACCAAdversary L PP USK UPK CH CK AU σ) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (aaCcaExperiment dbe au₀ A))

/-! ### Lemma 3.1 (`lem:conv-ad-to-aa`): AD-CCA Security Implies AA-CCA Security -/

/-- Translate Phase-1 AA-CCA queries into AD-CCA queries while locally tracking `(KQ, MQ)`. -/
private def aaToAdHandler (q : AAQuery1 L UPK CH AU) :
    StateT (Finset (Fin L) × Finset (Fin L))
      (ProbOracleComp (ADQuery1Resp L USK UPK CH CK AU))
      (AAQuery1Resp L USK UPK CH CK AU q) := fun (kq, mq) ↦
  match q with
  | .genKey i =>
    if i ∉ kq ∧ i ∉ mq then do
      let res ← ProbOracleComp.query (ADQuery1.genKey i)
      return (res, (insert i kq, mq))
    else
      return (none, (kq, mq))
  | .corrupt i => do
    let res ← ProbOracleComp.query (ADQuery1.corrupt i)
    return (res, (kq, mq))
  | .malicious i _ =>
    if i ∉ kq ∧ i ∉ mq then
      return (true, (kq, insert i mq))
    else
      return (false, (kq, mq))
  | .decaps S ch i au => do
    let res ← ProbOracleComp.query (ADQuery1.decaps S ch i au)
    return (res, (kq, mq))

/-- Run an AA-CCA Phase-1 program inside the AD-CCA Phase-1 oracle interface. -/
private def translateAAPhase1 {α : Type}
    (prog : ProbOracleComp (AAQuery1Resp L USK UPK CH CK AU) α) :
    StateT (Finset (Fin L) × Finset (Fin L))
      (ProbOracleComp (ADQuery1Resp L USK UPK CH CK AU)) α :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun n ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (aaToAdHandler (L := L) (USK := USK) (UPK := UPK) (CH := CH) (CK := CK) (AU := AU)))
    prog

/-- Explicit black-box reduction turning any AA-CCA adversary `A` into an AD-CCA adversary. -/
def aaToAdAdversary (A : AACCAAdversary L PP USK UPK CH CK AU σ) :
    ADCCAAdversary L PP USK UPK CH CK AU σ where
  phase1 pp := do
    let (out, _) ← (translateAAPhase1 (A.phase1 pp)).run (∅, ∅)
    return out
  phase2 := A.phase2

/-- Coupling invariant between an `AAState` and the corresponding `(ADState, localKq, localMq)`
pair during the AD-to-AA simulation. -/
private structure AAADRelated (aa : AAState L USK UPK) (ad : ADState L USK UPK)
    (localKq localMq : Finset (Fin L)) : Prop where
  kq_eq : aa.kq = ad.kq
  cq_eq : aa.cq = ad.cq
  dq_eq : aa.dq = ad.dq
  localKq_eq : localKq = aa.kq
  localMq_eq : localMq = aa.mq
  disjoint_kq_mq : Disjoint aa.kq aa.mq
  sks_eq : aa.sks = ad.sks
  pks_on_kq : ∀ j ∈ aa.kq, aa.pks j = ad.pks j

private theorem AAADRelated.sdiff_eq {aa : AAState L USK UPK} {ad : ADState L USK UPK}
    {lkq lmq : Finset (Fin L)} (h : AAADRelated aa ad lkq lmq) :
    aa.kq \ (aa.cq ∪ aa.mq) = ad.kq \ ad.cq := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or, h.kq_eq, h.cq_eq]
  constructor
  · intro ⟨hk, hc, _⟩; exact ⟨hk, hc⟩
  · intro ⟨hk, hc⟩
    refine ⟨hk, hc, fun hm ↦ ?_⟩
    exact Finset.disjoint_left.mp h.disjoint_kq_mq (h.kq_eq ▸ hk) hm

private theorem AAADRelated.restrictKeys_eq {aa : AAState L USK UPK} {ad : ADState L USK UPK}
    {lkq lmq : Finset (Fin L)} (h : AAADRelated aa ad lkq lmq) {S : Finset (Fin L)}
    (hS : S ⊆ ad.kq \ ad.cq) :
    restrictKeys S aa.pks = restrictKeys S ad.pks := by
  funext j
  simp only [restrictKeys]
  split_ifs with hj
  · exact h.pks_on_kq j (h.kq_eq ▸ (Finset.mem_sdiff.mp (hS hj)).1)
  · rfl

/-- Running a private uniform draw inside `ProbOracleComp.runState` lifts `ProbComp.unifFin`. -/
private theorem runState_query_inl {Query σ : Type} {spec : OracleSpec Query}
    (O : (q : Query) → StateT σ ProbComp (spec q)) (n : ℕ) :
    ProbOracleComp.runState (OracleComp.query (Sum.inl n) : ProbOracleComp spec _) O =
      StateT.lift (ProbComp.unifFin n) := by
  rw [ProbOracleComp.runState, OracleComp.interpret_query]

/-- Running an external query inside `ProbOracleComp.runState` invokes the handler `O`. -/
private theorem runState_query_inr {Query σ : Type} {spec : OracleSpec Query}
    (O : (q : Query) → StateT σ ProbComp (spec q)) (q : Query) :
    ProbOracleComp.runState (OracleComp.query (Sum.inr q) : ProbOracleComp spec _) O = O q := by
  rw [ProbOracleComp.runState, OracleComp.interpret_query]

/-- Running `StateT.lift p >>= f` from state `s` binds `p` and passes `s` unchanged to `f`. -/
private theorem run_stateT_lift_bind {σ α β : Type} (p : ProbComp α)
    (f : α → StateT σ ProbComp β) (s : σ) :
    (StateT.lift p >>= f).run s = p >>= fun x ↦ (f x).run s := by
  simp [StateT.run_bind]

/-- Phase-2 oracle runs have identical distributions from related states. -/
private theorem eval_aaPhase2_eq_adPhase2 [DecidableEq CH]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (pp : PP) (chStar : CH)
    {α : Type} (prog : ProbOracleComp (ADQuery2Spec L CH CK AU) α)
    {aa : AAState L USK UPK} {ad : ADState L USK UPK} {lkq lmq : Finset (Fin L)}
    (hrel : AAADRelated aa ad lkq lmq) :
    (ProbComp.eval ((ProbOracleComp.runState prog (aaPhase2Oracle dbe pp chStar)).run aa)).map
        Prod.fst =
      (ProbComp.eval ((ProbOracleComp.runState prog (adPhase2Oracle dbe pp chStar)).run ad)).map
        Prod.fst := by
  induction prog using OracleComp.induction generalizing aa ad lkq lmq with
  | pure a =>
    simp [ProbOracleComp.runState]
  | query_bind q cont ih =>
    rcases q with n | q
    · rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind, ProbOracleComp.runState_bind,
        runState_query_inl, runState_query_inl, run_stateT_lift_bind, run_stateT_lift_bind]
      simp only [ProbComp.eval_bind, PMF.map_bind]
      congr 1; funext x
      exact ih x hrel
    · rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind, ProbOracleComp.runState_bind,
        runState_query_inr, runState_query_inr, StateT.run_bind, StateT.run_bind]
      simp only [ProbComp.eval_bind, PMF.map_bind, StateT.run, aaPhase2Oracle, adPhase2Oracle,
        hrel.sdiff_eq, hrel.sks_eq]
      split_ifs with hcond
      · rw [hrel.restrictKeys_eq hcond.1]
        cases hsk : ad.sks q.idx with
        | none =>
          simp only [ProbComp.eval_pure, PMF.pure_bind]
          exact ih none hrel
        | some sk =>
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          congr 1; funext res
          refine ih res (lkq := lkq) (lmq := lmq) ?_
          exact {
            kq_eq := hrel.kq_eq
            cq_eq := hrel.cq_eq
            dq_eq := by simp [hrel.dq_eq]
            localKq_eq := hrel.localKq_eq
            localMq_eq := hrel.localMq_eq
            disjoint_kq_mq := hrel.disjoint_kq_mq
            sks_eq := rfl
            pks_on_kq := hrel.pks_on_kq
          }
      · simp only [ProbComp.eval_pure, PMF.pure_bind]
        exact ih none hrel

/-- Evaluating `StateT` `pure` on state `s`. -/
private theorem stateT_pure_apply {σ α : Type} (a : α) (s : σ) :
    ((pure a : StateT σ ProbComp α) s) = pure (a, s) := rfl

/-- Evaluating `StateT` `bind` on state `s`. -/
private theorem stateT_bind_apply {σ α β : Type} (x : StateT σ ProbComp α)
    (f : α → StateT σ ProbComp β) (s : σ) :
    ((x >>= f : StateT σ ProbComp β) s) = x s >>= fun p ↦ f p.1 p.2 := rfl

/-- Phase-1 simulation preserves the coupling invariant and induces identical continuation laws. -/
private theorem eval_aaPhase1_eq_adPhase1
    (dbe : DBEScheme L PP USK UPK CH CK AU) (pp : PP)
    {α β : Type} (prog : ProbOracleComp (AAQuery1Resp L USK UPK CH CK AU) α)
    (kAA : α × AAState L USK UPK → PMF β)
    (kAD : α × ADState L USK UPK → PMF β)
    (hk : ∀ a aa ad lkq lmq, AAADRelated aa ad lkq lmq → kAA (a, aa) = kAD (a, ad))
    {aa : AAState L USK UPK} {ad : ADState L USK UPK} {lkq lmq : Finset (Fin L)}
    (hrel : AAADRelated aa ad lkq lmq) :
    (ProbComp.eval ((ProbOracleComp.runState prog (aaPhase1Oracle dbe pp)).run aa)).bind kAA =
      (ProbComp.eval ((ProbOracleComp.runState ((translateAAPhase1 prog).run (lkq, lmq))
        (adPhase1Oracle dbe pp)).run ad)).bind (fun x ↦ kAD (x.1.1, x.2)) := by
  induction prog using OracleComp.induction generalizing aa ad lkq lmq with
  | pure a =>
    simp only [translateAAPhase1, OracleComp.interpret_pure, StateT.run_pure,
      ProbOracleComp.runState_pure, ProbComp.eval_pure, PMF.pure_bind]
    exact hk a aa ad lkq lmq hrel
  | query_bind q cont ih =>
    rcases q with n | q
    · have hL : (ProbOracleComp.runState
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont)
          (aaPhase1Oracle dbe pp)).run aa =
          ProbComp.unifFin n >>= fun x ↦
            (ProbOracleComp.runState (cont x) (aaPhase1Oracle dbe pp)).run aa := by
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind, runState_query_inl,
          run_stateT_lift_bind]
      have hR : (ProbOracleComp.runState
          ((translateAAPhase1
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont)).run (lkq, lmq))
          (adPhase1Oracle dbe pp)).run ad =
          ProbComp.unifFin n >>= fun x ↦
            (ProbOracleComp.runState ((translateAAPhase1 (cont x)).run (lkq, lmq))
              (adPhase1Oracle dbe pp)).run ad := by
        rw [PFunctor.FreeM.bind_eq_bind, translateAAPhase1, OracleComp.interpret_bind,
          OracleComp.interpret_query]
        change (ProbOracleComp.runState
          (((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))).run (lkq, lmq)) >>=
            fun y ↦ (translateAAPhase1 (cont y.1)).run y.2)
          (adPhase1Oracle dbe pp)).run ad = _
        have hstep :
            (StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)) :
              StateT (Finset (Fin L) × Finset (Fin L))
                (ProbOracleComp (ADQuery1Resp L USK UPK CH CK AU)) (Fin (n + 1))).run (lkq, lmq) =
              ProbOracleComp.sample (ProbComp.unifFin n) >>= fun a ↦ pure (a, (lkq, lmq)) := rfl
        rw [hstep, bind_assoc]
        simp only [pure_bind, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          run_stateT_lift_bind]
      rw [hL, hR]
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      congr 1; funext x
      exact ih x hrel
    · have hL : ProbOracleComp.runState
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont)
          (aaPhase1Oracle dbe pp) =
          aaPhase1Oracle dbe pp q >>= fun x ↦
            ProbOracleComp.runState (cont x) (aaPhase1Oracle dbe pp) := by
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind, runState_query_inr]
      have hR : ProbOracleComp.runState
          ((translateAAPhase1
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont)).run (lkq, lmq))
          (adPhase1Oracle dbe pp) =
          ProbOracleComp.runState ((aaToAdHandler q).run (lkq, lmq)) (adPhase1Oracle dbe pp) >>=
            fun y ↦ ProbOracleComp.runState ((translateAAPhase1 (cont y.1)).run y.2)
              (adPhase1Oracle dbe pp) := by
        rw [PFunctor.FreeM.bind_eq_bind, translateAAPhase1, OracleComp.interpret_bind,
          OracleComp.interpret_query]
        simp only [OracleComp.sumHandler, StateT.run_bind, ProbOracleComp.runState_bind]
        rfl
      rw [hL, hR, StateT.run_bind, StateT.run_bind]
      cases q with
      | genKey i =>
        simp only [StateT.run, aaPhase1Oracle, aaToAdHandler, hrel.localKq_eq, hrel.localMq_eq]
        by_cases hi : i ∉ aa.kq ∧ i ∉ aa.mq
        · simp only [ite_eq_left hi, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
            ProbOracleComp.runState_pure]
          simp only [stateT_bind_apply, stateT_pure_apply, adPhase1Oracle,
            ite_eq_left (hrel.kq_eq ▸ hi.1), ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind]
          congr 1; funext kp
          refine ih (some kp.2) ?_
          refine {
            kq_eq := by simp [hrel.kq_eq]
            cq_eq := hrel.cq_eq
            dq_eq := hrel.dq_eq
            localKq_eq := rfl
            localMq_eq := rfl
            disjoint_kq_mq := Finset.disjoint_insert_left.mpr ⟨hi.2, hrel.disjoint_kq_mq⟩
            sks_eq := by simp [hrel.sks_eq]
            pks_on_kq := fun j hj ↦ ?_
          }
          simp only [updateFin]
          split_ifs with hji
          · rfl
          · exact hrel.pks_on_kq j (by simpa [hji] using hj)
        · simp only [hi, ↓reduceIte, ProbOracleComp.runState_pure, stateT_pure_apply,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
          rw [← hrel.localKq_eq, ← hrel.localMq_eq]
          exact ih none hrel
      | corrupt i =>
        simp only [StateT.run, aaPhase1Oracle, aaToAdHandler, ProbOracleComp.runState_bind,
          ProbOracleComp.runState_query, ProbOracleComp.runState_pure, stateT_bind_apply,
          stateT_pure_apply, adPhase1Oracle, hrel.kq_eq, hrel.cq_eq, hrel.dq_eq, hrel.sks_eq]
        split_ifs with hi
        · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
          refine ih (ad.sks i) ?_
          exact {
            kq_eq := rfl
            cq_eq := rfl
            dq_eq := rfl
            localKq_eq := hrel.localKq_eq.trans hrel.kq_eq
            localMq_eq := hrel.localMq_eq
            disjoint_kq_mq := hrel.kq_eq ▸ hrel.disjoint_kq_mq
            sks_eq := rfl
            pks_on_kq := fun j hj ↦ hrel.pks_on_kq j (hrel.kq_eq ▸ hj)
          }
        · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
          exact ih none hrel
      | malicious i upk =>
        simp only [StateT.run, aaPhase1Oracle, aaToAdHandler, hrel.localKq_eq, hrel.localMq_eq]
        split_ifs with hi
        · simp only [ProbOracleComp.runState_pure, stateT_pure_apply, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.pure_bind]
          refine ih true ?_
          refine {
            kq_eq := hrel.kq_eq
            cq_eq := hrel.cq_eq
            dq_eq := hrel.dq_eq
            localKq_eq := rfl
            localMq_eq := rfl
            disjoint_kq_mq := Finset.disjoint_insert_right.mpr ⟨hi.1, hrel.disjoint_kq_mq⟩
            sks_eq := hrel.sks_eq
            pks_on_kq := fun j hj ↦ ?_
          }
          have hji : j ≠ i := fun h ↦ hi.1 (h ▸ hj)
          simp only [updateFin, hji, ↓reduceIte]
          exact hrel.pks_on_kq j hj
        · simp only [ProbOracleComp.runState_pure, stateT_pure_apply, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.pure_bind]
          rw [← hrel.localKq_eq, ← hrel.localMq_eq]
          exact ih false hrel
      | decaps S ch i au =>
        simp only [StateT.run, aaPhase1Oracle, aaToAdHandler, ProbOracleComp.runState_bind,
          ProbOracleComp.runState_query, ProbOracleComp.runState_pure, stateT_bind_apply,
          stateT_pure_apply, adPhase1Oracle, hrel.sdiff_eq, hrel.sks_eq]
        split_ifs with hcond
        · rw [hrel.restrictKeys_eq hcond.1]
          cases hsk : ad.sks i with
          | none =>
            simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
            exact ih none hrel
          | some sk =>
            simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
            congr 1; funext res
            refine ih res ?_
            exact {
              kq_eq := hrel.kq_eq
              cq_eq := hrel.cq_eq
              dq_eq := by simp [hrel.dq_eq]
              localKq_eq := hrel.localKq_eq
              localMq_eq := hrel.localMq_eq
              disjoint_kq_mq := hrel.disjoint_kq_mq
              sks_eq := rfl
              pks_on_kq := hrel.pks_on_kq
            }
        · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
          exact ih none hrel

/-- Lemma 3.1 (`lem:conv-ad-to-aa`, distribution equality): for every DBE scheme `dbe`, every
AA-CCA adversary `A`, and every challenge bit `μ`, the AA-CCA world with `A` has the exact same
output distribution as the AD-CCA world with `aaToAdAdversary A`. -/
theorem eval_aaCcaWorld_eq_adCcaWorld [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : AACCAAdversary L PP USK UPK CH CK AU σ) (μ : Bool) :
    ProbComp.eval (aaCcaWorld dbe au₀ A μ) =
      ProbComp.eval (adCcaWorld dbe au₀ (aaToAdAdversary A) μ) := by
  simp only [aaCcaWorld, adCcaWorld, aaToAdAdversary, ProbComp.eval_bind]
  congr 1; funext pp
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind,
    StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine eval_aaPhase1_eq_adPhase1 dbe pp (A.phase1 pp)
    (fun x ↦ ProbComp.eval (if x.1.1 ⊆ x.2.kq \ (x.2.cq ∪ x.2.mq) then do
        let (chStar, ckReal) ← dbe.encaps x.1.1 (restrictKeys x.1.1 x.2.pks) pp au₀
        let ckRand ← $ᵗ CK
        let (guess, _) ← ((A.phase2 x.1.2 (chStar, if μ then ckRand else ckReal)).runState
          (aaPhase2Oracle dbe pp chStar)).run x.2
        return guess
      else return false))
    (fun x ↦ ProbComp.eval (if x.1.1 ⊆ x.2.kq \ x.2.cq then do
        let (chStar, ckReal) ← dbe.encaps x.1.1 (restrictKeys x.1.1 x.2.pks) pp au₀
        let ckRand ← $ᵗ CK
        let (guess, _) ← ((A.phase2 x.1.2 (chStar, if μ then ckRand else ckReal)).runState
          (adPhase2Oracle dbe pp chStar)).run x.2
        return guess
      else return false))
    ?_
    (hrel := (⟨rfl, rfl, rfl, rfl, rfl, Finset.disjoint_empty_left _, rfl,
      fun _ hj ↦ absurd hj (Finset.notMem_empty _)⟩ :
      AAADRelated (AAState.empty L USK UPK) (ADState.empty L USK UPK) ∅ ∅))
  · intro ⟨sStar, stA⟩ aa ad lkq lmq hrel
    dsimp only
    rw [hrel.sdiff_eq]
    by_cases hs : sStar ⊆ ad.kq \ ad.cq
    · simp only [hs, ↓reduceIte, hrel.restrictKeys_eq hs, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure]
      congr 1; funext enc
      congr 1; funext ckRand
      have h2 := eval_aaPhase2_eq_adPhase2 dbe pp enc.1
        (A.phase2 stA (enc.1, if μ then ckRand else enc.2)) hrel
      simpa only [PMF.map, Function.comp_def] using h2
    · simp only [hs, ↓reduceIte]

/-- Lemma 3.1 (`lem:conv-ad-to-aa`, Kolonelos–Malavolta–Wee): every adaptively CCA-secure DBE
scheme is also active-adaptively CCA-secure with zero security loss. -/
theorem aaCcaAdvantage_eq_adCcaAdvantage [DecidableEq CH] [Fintype CK] [Nonempty CK]
    (dbe : DBEScheme L PP USK UPK CH CK AU) (au₀ : AU)
    (A : AACCAAdversary L PP USK UPK CH CK AU σ) :
    aaCcaAdvantage dbe au₀ A = adCcaAdvantage dbe au₀ (aaToAdAdversary A) := by
  simp only [aaCcaAdvantage, adCcaAdvantage, aaCcaExperiment, adCcaExperiment,
    Experiment.eval_guessBit, eval_aaCcaWorld_eq_adCcaWorld]

end AACCA

end Papers.arxiv_2506_10338
