module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William J Buchanan, Jamie Gilchrist,
   "Anamorphic Cryptography using Baby-Step Giant-Step Recovery", arXiv:2505.23772,
   https://arxiv.org/abs/2505.23772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Game.Experiment
public import Papers.arxiv_2505_23772.Recovery
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel

/-!
# Security Analysis: Anamorphic Indistinguishability, Plausible Deniability, and ECDLP Reductions

This module formalizes the security claims of *Anamorphic Cryptography using Baby-Step Giant-Step
Recovery* (`arXiv:2505.23772`, `main.tex`), covering:

1. **Perfect anamorphic indistinguishability from standard ElGamal** (`main.tex:54`, `main.tex:62`):
   when Alice's key `t` is uniform in `ZMod q`, the ciphertext distribution of Algorithm 1 is
   identical (`=`) to standard ElGamal encryption of the cover message `m₀` — completely
   independent of the covert message `cm`, even against an unbounded Dictator holding `(sk₀, pk)`.
2. **Plausible deniability** (`main.tex:66`): for any valid ciphertext produced by Algorithm 1 and
   any alternative claimed covert message `cm'`, there exists a unique Alice key `t'` explaining
   that ciphertext as an encryption of `(m₀, cm')`.
3. **Exact finite-group and asymptotic discrete-logarithm reductions** (`main.tex:206`): recovering
   either the ephemeral nonce `r = cm + t` from `c₁`, Alice's scalar key `t` from `(c₁, cm)`, or
   `t` from `tc = t • G` is equivalent to the discrete-logarithm problem
   (`Cslib.Crypto.dlExperiment` / `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`).
4. **Cover-message IND-CPA security under DDH**: the group-element bit-encryption anamorphic game
   coincides identically with `Cslib.Crypto.PrimeOrderGroupFamily.elGamalCPAGame`, inheriting
   IND-CPA security from `Cslib.Crypto.PrimeOrderGroupFamily.DDH.elGamalIdealINDCPA`.
5. **Key-reuse difference leakage**: reusing the same Alice key `t` across two ciphertexts exposes
   `(cm₂ - cm₁) • G = c₁' - c₁`, allowing BSGS recovery of `cm₂ - cm₁` without knowing `t` or `tc`
   (and full recovery of `tc` given a single known covert message).

## Main definitions

* `Papers.arxiv_2505_23772.anamorphicEncryptComp`,
  `Papers.arxiv_2505_23772.standardElGamalComp`: probabilistic encryption samplers over `ZMod q`.
* `Papers.arxiv_2505_23772.dictatorAnamorphicExperiment`,
  `Papers.arxiv_2505_23772.dictatorStandardExperiment`: unbounded Dictator distinguishing games.
* `Papers.arxiv_2505_23772.covertKeyRecoveryExperiment`,
  `Papers.arxiv_2505_23772.covertNonceRecoveryExperiment`: finite-group key/nonce DL games.
* `Papers.arxiv_2505_23772.anamorphicNonceRecoveryGame`,
  `Papers.arxiv_2505_23772.anamorphicBitCPAGame`: asymptotic `PrimeOrderGroupFamily` security
  games.

## Main results

* `Papers.arxiv_2505_23772.eval_anamorphicEncryptComp_eq_standardElGamalComp`: exact ciphertext
  distribution equality with standard ElGamal (`main.tex:62`).
* `Papers.arxiv_2505_23772.dictatorAnamorphicAdvantage_eq_zero`,
  `Papers.arxiv_2505_23772.dictatorCovertAdvantage_eq_zero`: zero distinguishing advantage for
  any unbounded Dictator adversary.
* `Papers.arxiv_2505_23772.plausible_deniability_unique_key`: unique opening key `t'` for every
  alternative covert message `cm'` (`main.tex:66`).
* `Papers.arxiv_2505_23772.covertKeyRecoveryAdvantage_eq_dlAdvantage`,
  `Papers.arxiv_2505_23772.covertNonceRecoveryAdvantage_eq_dlAdvantage`,
  `Papers.arxiv_2505_23772.discreteLog_implies_nonceRecovery_negligible`: exact finite and
  asymptotic ECDLP reductions (`main.tex:206`).
* `Papers.arxiv_2505_23772.ddh_implies_anamorphicBitINDCPA`: cover-message IND-CPA under DDH.
* `Papers.arxiv_2505_23772.aliceRecoverDiff_of_keyReuse`,
  `Papers.arxiv_2505_23772.recoverPublicPoint_of_known_covert`: key-reuse leakage theorems.
-/

public section

namespace Papers.arxiv_2505_23772

open Cslib (ProbComp)
open Cslib.Probability Cslib.Crypto
open scoped NNReal

/-! ### Perfect Anamorphic Indistinguishability & Plausible Deniability -/

section PerfectIndistinguishability

variable {E M : Type} [AddCommGroup E] [AddCommGroup M] (q : ℕ) [NeZero q] [Module (ZMod q) E]

/-- Randomized Algorithm 1 encryption sampling Alice's key `t ← $ᵗ ZMod q` uniformly
(`main.tex:140-152`, `main.tex:215-228`). -/
noncomputable def anamorphicEncryptComp (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (cm : ZMod q) : ProbComp (M × E) := do
  let t ← $ᵗ ZMod q
  return anamorphicEncryptZMod G intEnc pk m₀ cm t

/-- Randomized standard encoded ElGamal encryption sampling nonce `r ← $ᵗ ZMod q` uniformly. -/
noncomputable def standardElGamalComp (G : E) (intEnc : E → M) (pk : E) (m₀ : M) :
    ProbComp (M × E) := do
  let r ← $ᵗ ZMod q
  return standardEncodedElGamalZMod G intEnc pk m₀ r

/-- **Exact ciphertext indistinguishability from standard ElGamal** (`main.tex:54`, `main.tex:62`):
for every public key `pk`, cover message `m₀`, and covert message `cm : ZMod q`, Algorithm 1 with
uniform Alice key `t` induces the exact same ciphertext distribution as standard ElGamal with
uniform nonce `r`. -/
theorem eval_anamorphicEncryptComp_eq_standardElGamalComp (G : E) (intEnc : E → M) (pk : E)
    (m₀ : M) (cm : ZMod q) :
    ProbComp.eval (anamorphicEncryptComp q G intEnc pk m₀ cm) =
      ProbComp.eval (standardElGamalComp q G intEnc pk m₀) := by
  simp only [anamorphicEncryptComp, standardElGamalComp,
    anamorphicEncryptZMod_eq_standardEncodedElGamalZMod, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform]
  exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft cm)
    (fun r => PMF.pure (standardEncodedElGamalZMod G intEnc pk m₀ r))

/-- **Perfect covert-message hiding**: for any two covert messages `cm₁ cm₂ : ZMod q`, Algorithm 1
produces identical ciphertext distributions. -/
theorem eval_anamorphicEncryptComp_indep_covert (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (cm₁ cm₂ : ZMod q) :
    ProbComp.eval (anamorphicEncryptComp q G intEnc pk m₀ cm₁) =
      ProbComp.eval (anamorphicEncryptComp q G intEnc pk m₀ cm₂) := by
  rw [eval_anamorphicEncryptComp_eq_standardElGamalComp,
    eval_anamorphicEncryptComp_eq_standardElGamalComp]

/-- Dictator distinguishing experiment in the anamorphic world: generates Dictator key pair
`(sk₀, sk₀ • G)`, encrypts `(m₀, cm)` with uniform Alice key `t`, and passes `(sk₀, ct)` to an
arbitrary (unbounded) Dictator distinguisher `D`. -/
noncomputable def dictatorAnamorphicExperiment (G : E) (intEnc : E → M) (m₀ : M) (cm : ZMod q)
    (D : ZMod q → M × E → Experiment) : Experiment := do
  let sk₀ ← $ᵗ ZMod q
  let ct ← anamorphicEncryptComp q G intEnc (sk₀ • G) m₀ cm
  D sk₀ ct

/-- Dictator distinguishing experiment in the standard ElGamal world: generates Dictator key pair
`(sk₀, sk₀ • G)`, encrypts `m₀` with uniform nonce `r`, and passes `(sk₀, ct)` to `D`. -/
noncomputable def dictatorStandardExperiment (G : E) (intEnc : E → M) (m₀ : M)
    (D : ZMod q → M × E → Experiment) : Experiment := do
  let sk₀ ← $ᵗ ZMod q
  let ct ← standardElGamalComp q G intEnc (sk₀ • G) m₀
  D sk₀ ct

/-- **Zero Dictator distinguishing advantage (anamorphic vs. normal ElGamal)** (`main.tex:62`):
even knowing `sk₀` and `m₀`, no Dictator distinguisher `D` (even computationally unbounded) has
nonzero advantage distinguishing Algorithm 1 from standard ElGamal. -/
theorem dictatorAnamorphicAdvantage_eq_zero (G : E) (intEnc : E → M) (m₀ : M) (cm : ZMod q)
    (D : ZMod q → M × E → Experiment) :
    Experiment.advantage (dictatorAnamorphicExperiment q G intEnc m₀ cm D)
      (dictatorStandardExperiment q G intEnc m₀ D) = 0 := by
  have heq : ProbComp.eval (dictatorAnamorphicExperiment q G intEnc m₀ cm D) =
      ProbComp.eval (dictatorStandardExperiment q G intEnc m₀ D) := by
    simp only [dictatorAnamorphicExperiment, dictatorStandardExperiment, ProbComp.eval_bind,
      eval_anamorphicEncryptComp_eq_standardElGamalComp]
  rw [Experiment.advantage, heq, Game.advantage_self]

/-- **Zero Dictator distinguishing advantage between any two covert messages** (`main.tex:54`,
`main.tex:62`): even knowing `sk₀` and `m₀`, no Dictator distinguisher `D` can distinguish covert
message `cm₁` from `cm₂`. -/
theorem dictatorCovertAdvantage_eq_zero (G : E) (intEnc : E → M) (m₀ : M) (cm₁ cm₂ : ZMod q)
    (D : ZMod q → M × E → Experiment) :
    Experiment.advantage (dictatorAnamorphicExperiment q G intEnc m₀ cm₁ D)
      (dictatorAnamorphicExperiment q G intEnc m₀ cm₂ D) = 0 := by
  have heq : ProbComp.eval (dictatorAnamorphicExperiment q G intEnc m₀ cm₁ D) =
      ProbComp.eval (dictatorAnamorphicExperiment q G intEnc m₀ cm₂ D) := by
    simp only [dictatorAnamorphicExperiment, ProbComp.eval_bind,
      eval_anamorphicEncryptComp_indep_covert q G intEnc _ m₀ cm₁ cm₂]
  rw [Experiment.advantage, heq, Game.advantage_self]

omit [NeZero q] in
/-- **Plausible deniability** (`main.tex:66`): given any ciphertext produced by Algorithm 1 under
`(m₀, cm, t)` and any alternative claimed covert message `cm' : ZMod q`, there exists a unique
Alice key `t' : ZMod q` (namely `t' = cm + t - cm'`) that produces the exact same ciphertext for
`(m₀, cm')`, whenever `β ↦ β • G` is injective. -/
theorem plausible_deniability_unique_key {G : E}
    (hG : Function.Injective fun β : ZMod q ↦ β • G) (intEnc : E → M) (pk : E) (m₀ : M)
    (cm t cm' : ZMod q) :
    ∃! t' : ZMod q,
      anamorphicEncryptZMod G intEnc pk m₀ cm' t' =
        anamorphicEncryptZMod G intEnc pk m₀ cm t := by
  refine ⟨cm + t - cm', ?_, ?_⟩
  · have hsum : cm' + (cm + t - cm') = cm + t := by abel
    ext <;> simp only [anamorphicEncryptZMod_fst, anamorphicEncryptZMod_snd, hsum]
  · intro t' ht'
    have h2 : (cm' + t') • G = (cm + t) • G := by
      simpa only [anamorphicEncryptZMod_snd] using congrArg Prod.snd ht'
    have hscalar : cm' + t' = cm + t := hG h2
    exact eq_sub_of_add_eq' hscalar

end PerfectIndistinguishability

/-! ### Finite-Group Discrete-Logarithm Reductions (`main.tex:206`) -/

section FiniteDLogReduction

variable {E : Type} [AddCommGroup E] (q : ℕ) [NeZero q] [Module (ZMod q) E] (G : E)

/-- Experiment in which an adversary receives `c₁ = (cm + t) • G` (for a fixed covert message `cm`
and uniform secret key `t ← $ᵗ ZMod q`) and tries to recover Alice's secret key `t`. -/
noncomputable def covertKeyRecoveryExperiment (cm : ZMod q) (A : E → ProbComp (ZMod q)) :
    Experiment := do
  let t ← $ᵗ ZMod q
  let guess ← A ((cm + t) • G)
  return guess = t

/-- Experiment in which an adversary receives `c₁ = (cm + t) • G` and tries to recover the
ephemeral nonce `r = cm + t`. -/
noncomputable def covertNonceRecoveryExperiment (cm : ZMod q) (A : E → ProbComp (ZMod q)) :
    Experiment := do
  let t ← $ᵗ ZMod q
  let guess ← A ((cm + t) • G)
  return guess = cm + t

/-- Reduction turning an adversary `A` that recovers Alice's secret key `t` from `c₁ = (cm + t) • G`
into a discrete-logarithm solver for `Cslib.Crypto.dlExperiment`. -/
def covertKeyToDLAdversary (cm : ZMod q) (A : E → ProbComp (ZMod q)) (u : E) :
    ProbComp (ZMod q) := do
  let tGuess ← A u
  return cm + tGuess

/-- **Exact ECDLP equivalence for recovering Alice's scalar key `t`** (`main.tex:206`):
recovering `t` from `c₁ = (cm + t) • G` has the exact same success probability as solving the
discrete-logarithm experiment `Cslib.Crypto.dlExperiment q G` via `covertKeyToDLAdversary`. -/
theorem covertKeyRecoveryAdvantage_eq_dlAdvantage (cm : ZMod q) (A : E → ProbComp (ZMod q)) :
    Experiment.succProbability (covertKeyRecoveryExperiment q G cm A) =
      dlAdvantage q G (covertKeyToDLAdversary q cm A) := by
  have heq : ProbComp.eval (covertKeyRecoveryExperiment q G cm A) =
      ProbComp.eval (dlExperiment q G (covertKeyToDLAdversary q cm A)) := by
    simp only [covertKeyRecoveryExperiment, dlExperiment, covertKeyToDLAdversary,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
    have hshift :
        (PMF.uniformOfFintype (ZMod q)).bind (fun t =>
          (ProbComp.eval (A ((cm + t) • G))).bind fun guess => PMF.pure (decide (guess = t))) =
        (PMF.uniformOfFintype (ZMod q)).bind (fun t =>
          (ProbComp.eval (A ((cm + t) • G))).bind fun guess =>
            PMF.pure (decide (cm + guess = cm + t))) := by
      congr 1
      funext t
      congr 1
      funext guess
      simp
    rw [hshift]
    exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft cm)
      (fun a => (ProbComp.eval (A (a • G))).bind fun guess => PMF.pure (decide (cm + guess = a)))
  simp only [Experiment.succProbability, dlAdvantage, heq]

/-- **Exact ECDLP equivalence for recovering the ephemeral nonce `r = cm + t`** (`main.tex:206`):
recovering `r = cm + t` from `c₁ = (cm + t) • G` has the exact same success probability as
`Cslib.Crypto.dlExperiment q G`. -/
theorem covertNonceRecoveryAdvantage_eq_dlAdvantage (cm : ZMod q) (A : E → ProbComp (ZMod q)) :
    Experiment.succProbability (covertNonceRecoveryExperiment q G cm A) =
      dlAdvantage q G A := by
  have heq : ProbComp.eval (covertNonceRecoveryExperiment q G cm A) =
      ProbComp.eval (dlExperiment q G A) := by
    simp only [covertNonceRecoveryExperiment, dlExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform]
    exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft cm)
      (fun a => (ProbComp.eval (A (a • G))).bind fun guess => PMF.pure (decide (guess = a)))
  simp only [Experiment.succProbability, dlAdvantage, heq]

end FiniteDLogReduction

/-! ### Asymptotic `PrimeOrderGroupFamily` Security under `DiscreteLog` and `DDH` -/

section AsymptoticSecurity

open Turing.MultiTapeTM

variable (F : PrimeOrderGroupFamily)

/-- Asymptotic ephemeral-nonce recovery game over a `PrimeOrderGroupFamily`: draws group
parameters `d ← setup n` and uniform Alice key `t ← ZMod (F.order d)`, hands the adversary
`(d, encode d ((cm d + t) • g))`, and accepts iff the adversary recovers `cm d + t`. -/
noncomputable def anamorphicNonceRecoveryGame (setup : ℕ → PMF F.Desc)
    (cm : ∀ d, ZMod (F.order d))
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (n : ℕ) : Game := do
  let d ← setup n
  let t ← PMF.uniformOfFintype (ZMod (F.order d))
  let guess ← ProbComp.eval (adversary n (d, F.encode d ((cm d + t) • F.generator d)))
  return decide ((ofBits guess : ZMod (F.order d)) = cm d + t)

/-- `anamorphicNonceRecoveryGame` is identically equal to `F.discreteLogGame`. -/
theorem anamorphicNonceRecoveryGame_eq_discreteLogGame (setup : ℕ → PMF F.Desc)
    (cm : ∀ d, ZMod (F.order d))
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (n : ℕ) :
    anamorphicNonceRecoveryGame F setup cm adversary n =
      F.discreteLogGame setup adversary n := by
  simp only [anamorphicNonceRecoveryGame, PrimeOrderGroupFamily.discreteLogGame]
  congr 1
  funext d
  exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (cm d))
    (fun α => (ProbComp.eval (adversary n (d, F.encode d (α • F.generator d)))).bind fun guess =>
      PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = α)))

/-- **Asymptotic ECDLP hardness of nonce recovery** (`main.tex:206`): under
`F.DiscreteLog setup`, every uniform strict PPT adversary given `(d, encode d c₁)` recovers
`r = cm + t` with negligible probability. -/
theorem discreteLog_implies_nonceRecovery_negligible {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup) (cm : ∀ d, ZMod (F.order d))
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool))
    (hPPT : IsPPTOn (encPair encUnary (encPair F.encDesc encBits)) encBits
      (fun input => adversary input.1 input.2)) :
    Negligible fun n =>
      Game.succProbability (anamorphicNonceRecoveryGame F setup cm adversary n) := by
  simpa only [anamorphicNonceRecoveryGame_eq_discreteLogGame] using hDL adversary hPPT

/-- Asymptotic IND-CPA game for the cover message in anamorphic ElGamal bit encryption over a
`PrimeOrderGroupFamily`, hiding an arbitrary covert scalar schedule `cm d` inside the ephemeral
nonce `r = cm d + t` with uniform Alice key `t`. -/
noncomputable def anamorphicBitCPAGame (setup : ℕ → PMF F.Desc) (cm : ∀ d, ZMod (F.order d))
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let pk := encPair F.encDesc encBits (d, F.encode d (α • F.generator d))
  let choice ← ProbComp.eval (adversary.choose n pk)
  let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
  let t ← PMF.uniformOfFintype (ZMod (F.order d))
  let r := cm d + t
  let ct := encPair encBits encBits
    (F.encode d (r • F.generator d),
      F.encode d ((α * r) • F.generator d + F.bitElement d m))
  ProbComp.eval (adversary.guess n choice.2 ct)

/-- `anamorphicBitCPAGame` coincides identically with `F.elGamalCPAGame`. -/
theorem anamorphicBitCPAGame_eq_elGamalCPAGame (setup : ℕ → PMF F.Desc)
    (cm : ∀ d, ZMod (F.order d)) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    anamorphicBitCPAGame F setup cm adversary bit n =
      F.elGamalCPAGame setup adversary bit n := by
  simp only [anamorphicBitCPAGame, PrimeOrderGroupFamily.elGamalCPAGame]
  congr 1; funext d
  congr 1; funext α
  congr 1; funext choice
  exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (cm d))
    (fun r => ProbComp.eval (adversary.guess n choice.2 (encPair encBits encBits
      (F.encode d (r • F.generator d),
        F.encode d ((α * r) • F.generator d +
          F.bitElement d
            (if bit then Encryption.ChoiceOut.msg₁ choice
              else Encryption.ChoiceOut.msg₀ choice))))))

/-- **Cover-message IND-CPA security under DDH**: under `F.DDH setup`, hiding a covert scalar
`cm d` in the ephemeral nonce preserves IND-CPA security of the cover message against every
uniform strict PPT eavesdropper, directly via
`Cslib.Crypto.PrimeOrderGroupFamily.DDH.elGamalIdealINDCPA`. -/
theorem ddh_implies_anamorphicBitINDCPA {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) (cm : ∀ d, ZMod (F.order d)) :
    Game.Indistinguishable
      (fun adversary n => anamorphicBitCPAGame F setup cm adversary false n)
      (fun adversary n => anamorphicBitCPAGame F setup cm adversary true n)
      Encryption.Adversary.IsPPT := by
  intro adversary hA
  have h := PrimeOrderGroupFamily.DDH.elGamalIdealINDCPA hDDH adversary hA
  simpa only [anamorphicBitCPAGame_eq_elGamalCPAGame] using h

end AsymptoticSecurity

/-! ### Key-Reuse Vulnerability Analysis -/

section KeyReuse

variable {E M : Type*} [AddCommGroup E] [AddCommGroup M]

/-- Subtracting the `c₁` components of two ciphertexts encrypted with the same Alice key `t`
cancels `t • G` and exposes `(cm₂ - cm₁) • G`. -/
theorem ciphertext_sub_of_keyReuse (G : E) (intEnc : E → M) (pk₁ pk₂ : E) (m₁ m₂ : M)
    (cm₁ cm₂ t : ℤ) :
    (anamorphicEncrypt G intEnc pk₂ m₂ cm₂ t).2 -
      (anamorphicEncrypt G intEnc pk₁ m₁ cm₁ t).2 = (cm₂ - cm₁) • G := by
  simp only [anamorphicEncrypt_snd, add_zsmul, sub_zsmul]
  abel

/-- **BSGS recovery of covert message differences under key reuse**: if Alice's key `t` is reused
across two ciphertexts encrypting nonnegative covert messages `cm₁ ≤ cm₂` with
`cm₂ - cm₁ < bound` and `addOrderOf G = 0 ∨ cm₂ - cm₁ < addOrderOf G`, an eavesdropper knowing
neither `t` nor `t • G` recovers `cm₂ - cm₁` via `bsgsRecoverBound`. -/
theorem aliceRecoverDiff_of_keyReuse [DecidableEq E] {bound cm₁ cm₂ : ℕ} (G : E) (intEnc : E → M)
    (pk₁ pk₂ : E) (m₁ m₂ : M) (t : ℤ) (hle : cm₁ ≤ cm₂) (hdiff : cm₂ - cm₁ < bound)
    (hord : addOrderOf G = 0 ∨ cm₂ - cm₁ < addOrderOf G) :
    bsgsRecoverBound bound G
      ((anamorphicEncrypt G intEnc pk₂ m₂ (cm₂ : ℤ) t).2 -
        (anamorphicEncrypt G intEnc pk₁ m₁ (cm₁ : ℤ) t).2) =
      some (cm₂ - cm₁) := by
  rw [ciphertext_sub_of_keyReuse]
  have hcast : ((cm₂ : ℤ) - (cm₁ : ℤ)) • G = (cm₂ - cm₁) • G := by
    rw [← natCast_zsmul, Int.ofNat_sub hle]
  rw [hcast]
  exact bsgsRecoverBound_complete hdiff hord

/-- **Known-covert-plaintext compromise of Alice's public point `tc = t • G`**: knowing a single
pair `(cm, c₁)` immediately yields Alice's public point `t • G = c₁ - cm • G`, which by
`aliceDecryptFromPublicPoint_anamorphicEncrypt` compromises all other ciphertexts encrypted under
the same `t`. -/
theorem recoverPublicPoint_of_known_covert (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (cm t : ℤ) :
    (anamorphicEncrypt G intEnc pk m₀ cm t).2 - cm • G = t • G := by
  simp only [anamorphicEncrypt_snd, add_zsmul, add_sub_cancel_left]

end KeyReuse

end Papers.arxiv_2505_23772
