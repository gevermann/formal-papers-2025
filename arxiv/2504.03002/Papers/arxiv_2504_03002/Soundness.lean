module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feiran Yang, "Improving Efficiency in
   Federated Learning with Optimized Homomorphic Encryption", arXiv:2504.03002,
   https://arxiv.org/abs/2504.03002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03002.Defs
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import CslibFrontier.Probability.Concentration
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness Refutations and Auditing Bounds (`arXiv:2504.03002`, §3.2.3 & §6.2)

Formalizes the security analysis of Theorem 3.15 (`\label{thm:he_soundness}`, `main.tex:257-265`)
and Theorem 6.2 (`\label{thm:HE_soundness}`, `main.tex:623-655`) of Feiran Yang, *Improving
Efficiency in Federated Learning with Optimized Homomorphic Encryption* (`arXiv:2504.03002`).

## Main results

* `Papers.arxiv_2504_03002.refute_he_soundness_of_correct_and_ppt` and
  `Papers.arxiv_2504_03002.refute_he_soundness_by_homomorphic_malleability`:
  refutation of Theorem 3.15 (`\label{thm:he_soundness}`, `main.tex:257-265`). Any correct
  public-key homomorphic encryption scheme with PPT encryption (whether or not it is IND-CPA
  secure) admits a uniform strict PPT adversary producing a ciphertext that decrypts to an
  unintended plaintext with probability `1` (not negligible); likewise for homomorphic `NOT`
  mauling without calling `encrypt`.
* `Papers.arxiv_2504_03002.otp_perfectlySecret_and_malleable`:
  unconditional information-theoretic separation using `Cslib`'s one-time pad (`otp`): perfect
  secrecy holds alongside probability-`1` additive ciphertext malleability.
* `Papers.arxiv_2504_03002.refute_ciphertext_only_fl_soundness_of_indcpa`:
  refutation of the ciphertext-only server detection claim of Theorem 6.2
  (`\label{thm:HE_soundness}`, `main.tex:623-655`): under `INDCPAOn` security, no uniform strict
  PPT server verifier receiving only `(pk, ct)` (without `sk`) can both accept honest updates and
  reject dishonest updates except with negligible error.
* `Papers.arxiv_2504_03002.not_indcpa_of_deterministic_encrypt`:
  proof that deterministic public-key encryption (claimed in `main.tex:672`) is incompatible with
  `INDCPA` security.
* `Papers.arxiv_2504_03002.ciphertext_discrepancy_eq_plaintext_discrepancy`,
  `Papers.arxiv_2504_03002.random_coordinate_audit_miss_le_exp`,
  `Papers.arxiv_2504_03002.batched_linear_verification_false_accept_prob`,
  `Papers.arxiv_2504_03002.batched_linear_verification_detect_prob`, and
  `Papers.arxiv_2504_03002.hoeffding_coordinate_audit_bound`:
  positive auditing and random-sampling detection guarantees formalized from the proof of
  Theorem 6.2 (`main.tex:630-652`).
-/

public section

namespace Papers.arxiv_2504_03002

open scoped ENNReal NNReal

/-! ### Theorem 3.15: Refutation of IND-CPA ⇒ HE Soundness -/

section HESoundnessRefutation

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

private theorem pmf_bind_eq_pure {α β : Type*} (p : _root_.PMF α) (f : α → _root_.PMF β) (b : β)
    (h : ∀ a ∈ p.support, f a = _root_.PMF.pure b) : p.bind f = _root_.PMF.pure b := by
  rw [← _root_.PMF.bind_const p (_root_.PMF.pure b)]
  exact Cslib.Probability.PMF.bind_congr_on_support p f (fun _ => _root_.PMF.pure b) h

/-- Forgery experiment for Theorem 3.15 (`\label{thm:he_soundness}`, `main.tex:257-265`):
generate `(pk, sk) ← E.keyGen n`, encrypt a legitimate bit `m` into `ct ← E.encrypt n pk m`,
give `(pk, ct)` to adversary `A`, and output `true` iff `A`'s forged ciphertext `ct*` decrypts to
a plaintext different from `m`. -/
def heForgeryGame (E : Cslib.Crypto.Homomorphic.Scheme) (m : Bool)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) (n : ℕ) : ProbComp Bool := do
  let keys ← E.keyGen n
  let ct ← E.encrypt n keys.1 m
  let ctStar ← A n keys.1 ct
  return (E.decrypt n keys.2 ctStar != m)

/-- Formalization of Theorem 3.15's soundness property (`\label{thm:he_soundness}`,
`main.tex:257-265`): for every plaintext `m` and every uniform strict PPT adversary `A` receiving
`(1ⁿ, pk, ct)`, the probability of producing a ciphertext `ct*` decrypting to an unintended message
`m* ≠ m` is negligible in `n`. -/
def HESoundness (E : Cslib.Crypto.Homomorphic.Scheme) : Prop :=
  ∀ (m : Bool) (A : ℕ → List Bool → List Bool → ProbComp (List Bool)),
    IsPPTOn Encryption.encGuessInput encBits (fun p => A p.1 p.2.1 p.2.2) →
    Negligible (fun n => Game.succProbability (ProbComp.eval (heForgeryGame E m A n)))

/-- **Refutation of Theorem 3.15** (`\label{thm:he_soundness}`, `main.tex:257-265`):
for EVERY correct public-key homomorphic encryption scheme `E` with uniform strict PPT encryption
— even when `E` is `INDCPA` secure — there exists a uniform strict PPT adversary that produces a
ciphertext decrypting to `!m ≠ m` with probability `1` at every security parameter `n`. Hence
`HESoundness E` is false. -/
theorem refute_he_soundness_of_correct_and_ppt (E : Cslib.Crypto.Homomorphic.Scheme)
    (hCorr : E.Correct)
    (hEncPPT : IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
      (fun p => E.encrypt p.1 p.2.1 p.2.2)) :
    ¬ HESoundness E := by
  intro hSound
  let A : ℕ → List Bool → List Bool → ProbComp (List Bool) :=
    fun n pk _ct => E.encrypt n pk true
  have hAPPT : IsPPTOn Encryption.encGuessInput encBits (fun p => A p.1 p.2.1 p.2.2) := by
    have hprep : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1, true))
        Encryption.encGuessInput (encPair encUnary (encPair encBits encBool)) := by
      fun_prop
    exact hEncPPT.preprocess hprep
  have hNeg := hSound false A hAPPT
  have hOne : ∀ n : ℕ,
      Game.succProbability (ProbComp.eval (heForgeryGame E false A n)) = 1 := by
    intro n
    have heval : ProbComp.eval (heForgeryGame E false A n) = _root_.PMF.pure true := by
      simp only [heForgeryGame, A, ProbComp.eval_bind, ProbComp.eval_pure]
      refine pmf_bind_eq_pure _ _ true fun keys hkeys => ?_
      refine pmf_bind_eq_pure _ _ true fun _ct _hct => ?_
      refine pmf_bind_eq_pure _ _ true fun ctStar hctStar => ?_
      rw [hCorr.decrypt_encrypt n keys hkeys true ctStar hctStar]
      rfl
    rw [heval]
    simp [Game.succProbability]
  have hConst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    have heq : (fun n => Game.succProbability (ProbComp.eval (heForgeryGame E false A n))) =
        fun _ => (1 : ℝ≥0) := funext hOne
    rwa [heq] at hNeg
  exact not_negligible_const one_ne_zero hConst

/-- Conditional-existence form directly refuting the implication of Theorem 3.15
(`\label{thm:he_soundness}`, `main.tex:257-265`): if any correct uniform-PPT IND-CPA homomorphic
encryption scheme exists, then IND-CPA security does not imply `HESoundness`. -/
theorem not_indcpa_implies_he_soundness_of_exists
    (hExists : ∃ E : Cslib.Crypto.Homomorphic.Scheme,
      E.Correct ∧
      Encryption.INDCPA E.keyGen E.encrypt ∧
      IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
        (fun p => E.encrypt p.1 p.2.1 p.2.2)) :
    ¬ (∀ E : Cslib.Crypto.Homomorphic.Scheme,
      E.Correct →
      Encryption.INDCPA E.keyGen E.encrypt →
      IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
        (fun p => E.encrypt p.1 p.2.1 p.2.2) →
      HESoundness E) := by
  obtain ⟨E, hCorr, hINDCPA, hEncPPT⟩ := hExists
  intro hImplies
  exact refute_he_soundness_of_correct_and_ppt E hCorr hEncPPT
    (hImplies E hCorr hINDCPA hEncPPT)

/-- **Homomorphic-malleability refutation of Theorem 3.15** (`\label{thm:he_soundness}`,
`main.tex:257-265`): even without calling `E.encrypt`, if `E` is correct, has uniform strict PPT
`evaluate`, and permits a 1-input Boolean circuit `C` computing negation `Bool.not`, then
homomorphically applying `C` to the challenge ciphertext produces a valid ciphertext decrypting
to `!m ≠ m` with probability `1`. -/
theorem refute_he_soundness_by_homomorphic_malleability (E : Cslib.Crypto.Homomorphic.Scheme)
    (hCorr : E.Correct)
    (hEvalPPT : IsPPTOn
      (encPair encUnary
        (encPair encBits (encPair (Circuits.Boolean.encCircuit 1) (encList encBits))))
      encBits (fun p => E.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2))
    (notCircuit : Σ m, Circuits.Circuit Circuits.Boolean.signature m 1)
    (hArity : notCircuit.1 = 1)
    (hPerm : ∀ n, E.permitted n notCircuit)
    (hNot : ∀ b : Bool,
      notCircuit.2.eval Circuits.Boolean.interpretation
        (BitString.ofList notCircuit.1 [b]) 0 = !b) :
    ¬ HESoundness E := by
  intro hSound
  let A : ℕ → List Bool → List Bool → ProbComp (List Bool) :=
    fun n pk ct => E.evaluate n pk notCircuit [ct]
  have hAPPT : IsPPTOn Encryption.encGuessInput encBits (fun p => A p.1 p.2.1 p.2.2) := by
    have hprep : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1, notCircuit, [p.2.2]))
        Encryption.encGuessInput
        (encPair encUnary
          (encPair encBits (encPair (Circuits.Boolean.encCircuit 1) (encList encBits)))) := by
      have h1 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1)
          Encryption.encGuessInput encUnary := by fun_prop
      have h2 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1)
          Encryption.encGuessInput encBits := by fun_prop
      have h3 : ComputableInPolyTime
          (fun _ : ℕ × List Bool × List Bool => notCircuit)
          Encryption.encGuessInput (Circuits.Boolean.encCircuit 1) := by fun_prop
      have h4 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => [p.2.2])
          Encryption.encGuessInput (encList encBits) := by
        have hsnd : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
            Encryption.encGuessInput encBits := by fun_prop
        have hnil : ComputableInPolyTime
            (fun _ : ℕ × List Bool × List Bool => ([] : List (List Bool)))
            Encryption.encGuessInput (encList encBits) := by fun_prop
        exact (ComputableInPolyTime.cons encBits).comp (hsnd.prod hnil)
      exact h1.prod (h2.prod (h3.prod h4))
    exact hEvalPPT.preprocess hprep
  have hNeg := hSound false A hAPPT
  have hOne : ∀ n : ℕ,
      Game.succProbability (ProbComp.eval (heForgeryGame E false A n)) = 1 := by
    intro n
    have heval : ProbComp.eval (heForgeryGame E false A n) = _root_.PMF.pure true := by
      simp only [heForgeryGame, A, ProbComp.eval_bind, ProbComp.eval_pure]
      refine pmf_bind_eq_pure _ _ true fun keys hkeys => ?_
      refine pmf_bind_eq_pure _ _ true fun ct hct => ?_
      have hfresh : E.FreshInputs n keys.1 [false] [ct] := List.Forall₂.cons hct List.Forall₂.nil
      refine pmf_bind_eq_pure _ _ true fun ctStar hctStar => ?_
      rw [hCorr.decrypt_evaluate n keys hkeys notCircuit (hPerm n) [false] [ct]
        (by simpa [List.length] using hArity.symm) hfresh ctStar hctStar, hNot false]
      rfl
    rw [heval]
    simp [Game.succProbability]
  have hConst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    have heq : (fun n => Game.succProbability (ProbComp.eval (heForgeryGame E false A n))) =
        fun _ => (1 : ℝ≥0) := funext hOne
    rwa [heq] at hNeg
  exact not_negligible_const one_ne_zero hConst

/-- Unconditional concrete non-vacuity witness showing the hypotheses of
`refute_he_soundness_of_correct_and_ppt` (`Correct` and uniform strict PPT `encrypt`) are jointly
inhabited on a `Cslib.Crypto.Homomorphic.Scheme`. -/
theorem correct_ppt_homomorphic_scheme_nonvacuity :
    ∃ E : Cslib.Crypto.Homomorphic.Scheme,
      E.Correct ∧
      IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
        (fun p => E.encrypt p.1 p.2.1 p.2.2) ∧
      ¬ HESoundness E := by
  let E : Cslib.Crypto.Homomorphic.Scheme := {
    keyGen := fun _ => pure ([], [])
    encrypt := fun _ _ b => pure [b]
    decrypt := fun _ _ ct => ct.headD false
    evaluate := fun _ _ C inputs =>
      pure [C.2.eval Circuits.Boolean.interpretation
        (BitString.ofList C.1 (inputs.map (fun ct => ct.headD false))) 0]
    permitted := fun _ _ => True
  }
  have hCorr : E.Correct := {
    decrypt_encrypt := fun _ _ _ b c hc => by
      simp only [E, ProbComp.eval_pure, _root_.PMF.support_pure, Set.mem_singleton_iff] at hc
      subst hc
      rfl
    decrypt_evaluate := fun n keys _ C _ bits inputs _ hfresh c hc => by
      simp only [E, ProbComp.eval_pure, _root_.PMF.support_pure, Set.mem_singleton_iff] at hc
      subst hc
      have hmap : ∀ {bs : List Bool} {ins : List (List Bool)},
          E.FreshInputs n keys.1 bs ins → ins.map (fun ct => ct.headD false) = bs := by
        intro bs ins hf
        induction hf with
        | nil => rfl
        | cons hhead _ ih =>
          simp only [E, ProbComp.eval_pure, _root_.PMF.support_pure, Set.mem_singleton_iff] at hhead
          subst hhead
          simp only [List.map_cons, List.headD_cons, ih]
      simp only [E, List.headD_cons, hmap hfresh]
  }
  have hEncPPT : IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
      (fun p => E.encrypt p.1 p.2.1 p.2.2) := by
    have hcomp : ComputableInPolyTime (fun p : ℕ × List Bool × Bool => [p.2.2])
        (encPair encUnary (encPair encBits encBool)) encBits := by
      have hb : ComputableInPolyTime (fun p : ℕ × List Bool × Bool => p.2.2)
          (encPair encUnary (encPair encBits encBool)) encBool := by fun_prop
      have hnil : ComputableInPolyTime (fun _ : ℕ × List Bool × Bool => ([] : List Bool))
          (encPair encUnary (encPair encBits encBool)) encBits := by fun_prop
      exact ComputableInPolyTime.bitsCons hb hnil
    exact hcomp.isPPTOn
  exact ⟨E, hCorr, hEncPPT, refute_he_soundness_of_correct_and_ppt E hCorr hEncPPT⟩

/-- Information-theoretic separation between secrecy and non-malleability using `Cslib`'s one-time
pad (`Cslib.Crypto.Protocols.PerfectSecrecy.otp`): `otp l` is unconditionally perfectly secret
(`otp_perfectlySecret`), yet XOR-ing any ciphertext with a nonzero mask `δ ≠ 0` deterministically
produces a ciphertext that decrypts to `m ^^^ δ ≠ m`. -/
theorem otp_perfectlySecret_and_malleable (l : ℕ) (m k δ : BitVec l) (hδ : δ ≠ 0) :
    (Cslib.Crypto.Protocols.PerfectSecrecy.otp l).PerfectlySecret ∧
      (k ^^^ ((k ^^^ m) ^^^ δ) = m ^^^ δ ∧ m ^^^ δ ≠ m) := by
  refine ⟨Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret l, ?_, ?_⟩
  · rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · intro heq
    have h1 := congrArg (fun x => m ^^^ x) heq
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h1
    exact hδ h1

end HESoundnessRefutation

/-! ### Theorem 6.2: Ciphertext-Only Refutation & Auditing Bounds -/

section FLSoundness

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- Server-side ciphertext-only acceptance experiment (without the secret key `sk`):
generate `(pk, sk) ← keyGen n`, encrypt `msg n pk`, and run the server's verification algorithm
`verify n pk ct`. -/
def serverAcceptGame {Msg : Type}
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (verify : ℕ → List Bool → List Bool → ProbComp Bool)
    (msg : ℕ → List Bool → Msg) (n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let ct ← encrypt n keys.1 (msg n keys.1)
  verify n keys.1 ct

/-- **Refutation of Ciphertext-Only Server Detection in Theorem 6.2** (`\label{thm:HE_soundness}`,
`main.tex:623-655`): under `INDCPAOn` security of `(keyGen, encrypt)`, for any two polynomial-time
computable admissible messages `honestMsg` and `dishonestMsg`, NO uniform strict PPT ciphertext-only
server verifier `verify n pk ct` (operating without `sk`) can simultaneously accept honest
encryptions except with negligible error and reject dishonest encryptions except with negligible
error. -/
theorem refute_ciphertext_only_fl_soundness_of_indcpa {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hINDCPA : Encryption.INDCPAOn valid encMsg keyGen encrypt)
    (honestMsg dishonestMsg : ℕ → List Bool → Msg)
    (hHonestPoly : ComputableInPolyTime (fun p : ℕ × List Bool => honestMsg p.1 p.2)
      (encPair encUnary encBits) encMsg)
    (hDishonestPoly : ComputableInPolyTime (fun p : ℕ × List Bool => dishonestMsg p.1 p.2)
      (encPair encUnary encBits) encMsg)
    (hValid : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      valid n keys.1 (honestMsg n keys.1) (dishonestMsg n keys.1) = true)
    (verify : ℕ → List Bool → List Bool → ProbComp Bool)
    (hVerifyPPT : IsPPTOn Encryption.encGuessInput encBool
      (fun p => verify p.1 p.2.1 p.2.2)) :
    ¬ (Negligible (fun n => Game.failProbability
          (ProbComp.eval (serverAcceptGame keyGen encrypt verify honestMsg n))) ∧
       Negligible (fun n => Game.succProbability
          (ProbComp.eval (serverAcceptGame keyGen encrypt verify dishonestMsg n)))) := by
  rintro ⟨hFalseNeg, hFalsePos⟩
  let adv : Encryption.AdversaryOf Msg := {
    choose := fun n pk => pure ((honestMsg n pk, dishonestMsg n pk), pk)
    guess := fun n pk ct => verify n pk ct
  }
  have hAdvPPT : adv.IsPPT encMsg := {
    choose := by
      have hcomp : ComputableInPolyTime
          (fun p : ℕ × List Bool => ((honestMsg p.1 p.2, dishonestMsg p.1 p.2), p.2))
          (encPair encUnary encBits) (Encryption.encChoiceOut encMsg) :=
        (hHonestPoly.prod hDishonestPoly).prod (ComputableInPolyTime.snd encUnary encBits)
      exact hcomp.isPPTOn
    guess := hVerifyPPT
  }
  have hAdvNeg : Negligible (fun n =>
      Game.advantage
        (ProbComp.eval (Encryption.gameOn valid keyGen encrypt adv false n))
        (ProbComp.eval (Encryption.gameOn valid keyGen encrypt adv true n))) :=
    hINDCPA adv hAdvPPT
  have hGameFalse : ∀ n,
      ProbComp.eval (Encryption.gameOn valid keyGen encrypt adv false n) =
        ProbComp.eval (serverAcceptGame keyGen encrypt verify honestMsg n) := by
    intro n
    simp only [Encryption.gameOn, serverAcceptGame, adv, ProbComp.eval_bind, ProbComp.eval_pure,
      _root_.PMF.pure_bind, Encryption.ChoiceOut.msg₀_mk, Encryption.ChoiceOut.msg₁_mk]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    simp only [hValid n keys hkeys, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind]
  have hGameTrue : ∀ n,
      ProbComp.eval (Encryption.gameOn valid keyGen encrypt adv true n) =
        ProbComp.eval (serverAcceptGame keyGen encrypt verify dishonestMsg n) := by
    intro n
    simp only [Encryption.gameOn, serverAcceptGame, adv, ProbComp.eval_bind, ProbComp.eval_pure,
      _root_.PMF.pure_bind, Encryption.ChoiceOut.msg₀_mk, Encryption.ChoiceOut.msg₁_mk]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    simp only [hValid n keys hkeys, ↓reduceIte, ProbComp.eval_bind]
  have hSumNeg : Negligible (fun n =>
      Game.failProbability (ProbComp.eval (serverAcceptGame keyGen encrypt verify honestMsg n)) +
      Game.succProbability (ProbComp.eval (serverAcceptGame keyGen encrypt verify dishonestMsg n)) +
      Game.advantage
        (ProbComp.eval (Encryption.gameOn valid keyGen encrypt adv false n))
        (ProbComp.eval (Encryption.gameOn valid keyGen encrypt adv true n))) :=
    (hFalseNeg.add hFalsePos).add hAdvNeg
  have hGeOne : ∀ n : ℕ, (1 : ℝ≥0) ≤
      Game.failProbability (ProbComp.eval (serverAcceptGame keyGen encrypt verify honestMsg n)) +
      Game.succProbability (ProbComp.eval (serverAcceptGame keyGen encrypt verify dishonestMsg n)) +
      Game.advantage
        (ProbComp.eval (Encryption.gameOn valid keyGen encrypt adv false n))
        (ProbComp.eval (Encryption.gameOn valid keyGen encrypt adv true n)) := by
    intro n
    rw [hGameFalse n, hGameTrue n]
    set gH := ProbComp.eval (serverAcceptGame keyGen encrypt verify honestMsg n)
    set gD := ProbComp.eval (serverAcceptGame keyGen encrypt verify dishonestMsg n)
    have hreal : (1 : ℝ) ≤ (Game.failProbability gH : ℝ) + (Game.succProbability gD : ℝ) +
        (Game.advantage gH gD : ℝ) := by
      rw [Game.coe_advantage]
      have hsumH : (Game.succProbability gH : ℝ) + (Game.failProbability gH : ℝ) = 1 := by
        exact_mod_cast Game.succProbability_add_failProbability gH
      have habs : (Game.succProbability gH : ℝ) - (Game.succProbability gD : ℝ) ≤
          |(Game.succProbability gH : ℝ) - (Game.succProbability gD : ℝ)| := le_abs_self _
      linarith
    exact_mod_cast hreal
  exact not_negligible_const one_ne_zero (negligible_of_le hSumNeg hGeOne)

/-- Proof that deterministic public-key encryption (asserted in `main.tex:672`) is incompatible
with `INDCPA` security whenever `detEnc` is polynomial-time and distinguishes `false` from `true`
on supported public keys. -/
theorem not_indcpa_of_deterministic_encrypt
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (detEnc : ℕ → List Bool → Bool → List Bool)
    (hPoly : ComputableInPolyTime (fun p : ℕ × List Bool × Bool => detEnc p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBool)) encBits)
    (hInj : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      detEnc n keys.1 false ≠ detEnc n keys.1 true) :
    ¬ Encryption.INDCPA keyGen (fun n pk b => pure (detEnc n pk b)) := by
  intro hINDCPA
  let adv : Encryption.Adversary := {
    choose := fun _ pk => pure ((false, true), pk)
    guess := fun n pk ct => pure (ct == detEnc n pk true)
  }
  have hAdvPPT : adv.IsPPT := {
    choose := by
      have hcomp : ComputableInPolyTime
          (fun p : ℕ × List Bool => ((false, true), p.2))
          (encPair encUnary encBits) (Encryption.encChoiceOut encBool) := by
        fun_prop
      exact hcomp.isPPTOn
    guess := by
      have hct : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
          Encryption.encGuessInput encBits := by fun_prop
      have hdet : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool => detEnc p.1 p.2.1 true)
          Encryption.encGuessInput encBits :=
        hPoly.comp (by fun_prop : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1, true))
          Encryption.encGuessInput (encPair encUnary (encPair encBits encBool)))
      exact (hct.beq hdet).isPPTOn
  }
  have hNeg := hINDCPA adv hAdvPPT
  have hAdvOne : ∀ n,
      Game.advantage
        (ProbComp.eval (Encryption.game keyGen (fun n pk b => pure (detEnc n pk b)) adv false n))
        (ProbComp.eval (Encryption.game keyGen (fun n pk b => pure (detEnc n pk b)) adv true n)) =
      1 := by
    intro n
    have hf :
        ProbComp.eval (Encryption.game keyGen (fun n pk b => pure (detEnc n pk b)) adv false n) =
          _root_.PMF.pure false := by
      simp only [Encryption.game, Encryption.gameOn, adv, ↓reduceIte, Bool.false_eq_true,
        ProbComp.eval_bind, ProbComp.eval_pure, _root_.PMF.pure_bind,
        Encryption.ChoiceOut.msg₀_mk]
      refine pmf_bind_eq_pure _ _ false fun keys hkeys => ?_
      have hne : (detEnc n keys.1 false == detEnc n keys.1 true) = false :=
        beq_eq_false_iff_ne.mpr (hInj n keys hkeys)
      rw [hne]
    have ht :
        ProbComp.eval (Encryption.game keyGen (fun n pk b => pure (detEnc n pk b)) adv true n) =
          _root_.PMF.pure true := by
      simp only [Encryption.game, Encryption.gameOn, adv, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, _root_.PMF.pure_bind,
        Encryption.ChoiceOut.msg₁_mk]
      refine pmf_bind_eq_pure _ _ true fun keys _hkeys => ?_
      simp
    rw [hf, ht]
    rw [← NNReal.coe_inj, Game.coe_advantage]
    simp [Game.succProbability]
  have hConst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    have heq : (fun n => Game.advantage
        (ProbComp.eval (Encryption.game keyGen (fun n pk b => pure (detEnc n pk b)) adv false n))
        (ProbComp.eval (Encryption.game keyGen (fun n pk b => pure (detEnc n pk b)) adv true n))) =
        fun _ => (1 : ℝ≥0) := funext hAdvOne
    rwa [heq] at hNeg
  exact not_negligible_const one_ne_zero hConst

/-! ### Positive Auditing and Random-Sampling Bounds (Proof of Theorem 6.2, `main.tex:630-652`) -/

/-- **Ciphertext-to-plaintext discrepancy identity** (`main.tex:638-644`):
for any correct `LinearHEScheme` over a normed space `E`, the decrypted ciphertext discrepancy
`Δ_c(c, c*) = ‖Dec(sk, c) - Dec(sk, c*)‖` equals the plaintext discrepancy `Δ(m, m*) = ‖m - m*‖`.
-/
theorem ciphertext_discrepancy_eq_plaintext_discrepancy
    {R PK SK C : Type*} [Semiring R] {E : Type*} [NormedAddCommGroup E] [Module R E]
    (S : LinearHEScheme R PK SK E C) (hS : S.Correct)
    (lam : ℕ) (keys : PK × SK) (hkeys : keys ∈ (S.keyGen lam).support)
    (m mStar : E) (c cStar : C)
    (hc : c ∈ (S.encrypt keys.1 m).support)
    (hcStar : cStar ∈ (S.encrypt keys.1 mStar).support) :
    ‖S.decrypt keys.2 c - S.decrypt keys.2 cStar‖ = ‖m - mStar‖ := by
  rw [hS.decrypt_encrypt lam keys hkeys m c hc,
    hS.decrypt_encrypt lam keys hkeys mStar cStar hcStar]

/-- **Random coordinate-sampling audit bound** (`main.tex:646-652`):
suppose `d > 0` (`[NeZero d]`) and at least an `α`-fraction of coordinates of `mStar : ℝ^d` deviate
from `m` by more than `η` (`α * d ≤ |{j | η < |m j - mStar j|}|`). If an auditor draws `k`
coordinate indices independently and uniformly at random from `Fin d`, the probability that all `k`
sampled coordinates stay within `η` is at most `(1 - α)^k ≤ exp(-k * α)`. -/
theorem random_coordinate_audit_miss_le_exp {d : ℕ} [NeZero d]
    (m mStar : EuclideanSpace ℝ (Fin d)) {η α : ℝ}
    (hfrac : α * (d : ℝ) ≤
      ((Finset.univ.filter fun j : Fin d => η < |m j - mStar j|).card : ℝ))
    (k : ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin d)).toOuterMeasure
      {idx | ∀ r : Fin k, |m (idx r) - mStar (idx r)| ≤ η} ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) * α)) := by
  have hd : 0 < d := NeZero.pos d
  set bad : Finset (Fin d) := Finset.univ.filter fun j => η < |m j - mStar j|
  set good : Finset (Fin d) := Finset.univ.filter fun j => |m j - mStar j| ≤ η
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [good, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    linarith
  have hunion : good ∪ bad = Finset.univ := by
    ext j
    simp only [Finset.mem_union, good, bad, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt _ _
  have hsum : good.card + bad.card = d := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  set missSet : Finset (Fin k → Fin d) :=
    Finset.univ.filter fun idx => ∀ r : Fin k, |m (idx r) - mStar (idx r)| ≤ η
  have hmissCard : missSet.card = good.card ^ k := by
    have hEq : missSet = Fintype.piFinset (fun _ : Fin k => good) := by
      ext idx
      simp only [missSet, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and, good]
    rw [hEq, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmeas :
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin d)).toOuterMeasure
        {idx | ∀ r : Fin k, |m (idx r) - mStar (idx r)| ≤ η} =
      ((good.card : ℝ≥0∞) ^ k) / ((d : ℝ≥0∞) ^ k) := by
    rw [_root_.PMF.toOuterMeasure_apply]
    have htsum :
        ∑' idx : Fin k → Fin d,
          ({idx : Fin k → Fin d | ∀ r, |m (idx r) - mStar (idx r)| ≤ η}).indicator
            (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin d)) idx =
        ∑ _idx ∈ missSet, ((Fintype.card (Fin k → Fin d) : ℝ≥0∞)⁻¹) := by
      rw [tsum_fintype]
      simp only [missSet, Finset.sum_filter, Set.indicator, Set.mem_ofPred_eq]
      refine Finset.sum_congr rfl fun idx _ => ?_
      split_ifs
      · exact Cslib.Probability.PMF.uniformOfFintype_apply _
      · rfl
    rw [htsum, Finset.sum_const, nsmul_eq_mul, hmissCard, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, div_eq_mul_inv]
    norm_cast
  rw [hmeas]
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hgoodRatio : (good.card : ℝ) / (d : ℝ) ≤ 1 - α := by
    have hsumR : (good.card : ℝ) + (bad.card : ℝ) = (d : ℝ) := by exact_mod_cast hsum
    rw [div_le_iff₀ hdPos]
    linarith
  have hgoodNonneg : 0 ≤ (good.card : ℝ) / (d : ℝ) := by positivity
  have h1subNonneg : 0 ≤ 1 - α := hgoodNonneg.trans hgoodRatio
  have hpowLe : ((good.card : ℝ) / (d : ℝ)) ^ k ≤ Real.exp (-(k : ℝ) * α) := by
    calc ((good.card : ℝ) / (d : ℝ)) ^ k
        ≤ (1 - α) ^ k := pow_le_pow_left₀ hgoodNonneg hgoodRatio k
      _ ≤ (Real.exp (-α)) ^ k := by
          refine pow_le_pow_left₀ h1subNonneg ?_ k
          linarith [Real.add_one_le_exp (-α)]
      _ = Real.exp (-(k : ℝ) * α) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hEqENN : ((good.card : ℝ≥0∞) ^ k) / ((d : ℝ≥0∞) ^ k) =
      ENNReal.ofReal (((good.card : ℝ) / (d : ℝ)) ^ k) := by
    rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos hdPos k),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hEqENN]
  exact ENNReal.ofReal_le_ofReal hpowLe

/-- **Batched random linear verification over `ℤ/pℤ`** (`main.tex:636, 646`):
for any prime `p` and distinct vectors `m ≠ mStar` in `(ℤ/pℤ)^d`, drawing a uniformly random
challenge vector `r ∈ (ℤ/pℤ)^d` produces a false match `∑ j, r j * m j = ∑ j, r j * mStar j` with
exact probability `1 / p`. -/
theorem batched_linear_verification_false_accept_prob {p d : ℕ} [Fact (Nat.Prime p)]
    {m mStar : Fin d → ZMod p} (hne : m ≠ mStar) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin d → ZMod p)).toOuterMeasure
      {r | ∑ j : Fin d, r j * m j = ∑ j : Fin d, r j * mStar j} = (p : ℝ≥0∞)⁻¹ := by
  classical
  have hpPos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero p := ⟨hpPos.ne'⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, m j₀ ≠ mStar j₀ := Function.ne_iff.mp hne
  set δ : ZMod p := m j₀ - mStar j₀
  have hδNe : δ ≠ 0 := sub_ne_zero.mpr hj₀
  set matchSet : Finset (Fin d → ZMod p) :=
    Finset.univ.filter fun r => ∑ j : Fin d, r j * m j = ∑ j : Fin d, r j * mStar j
  have hcardMatch : matchSet.card = p ^ (d - 1) := by
    let e : {r : Fin d → ZMod p // r ∈ matchSet} ≃ ({j : Fin d // j ≠ j₀} → ZMod p) := {
      toFun := fun ⟨r, _⟩ j => r j.1
      invFun := fun f =>
        let r : Fin d → ZMod p := fun j =>
          if hj : j = j₀ then
            -(∑ k : {j : Fin d // j ≠ j₀}, f k * (m k.1 - mStar k.1)) * δ⁻¹
          else
            f ⟨j, hj⟩
        ⟨r, by
          simp only [matchSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
          have hsub : ∀ j : Fin d, r j * m j - r j * mStar j = r j * (m j - mStar j) :=
            fun j => by ring
          simp_rw [hsub]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have herase :
              ∑ k ∈ Finset.univ.erase j₀, r k * (m k - mStar k) =
                ∑ k : {j : Fin d // j ≠ j₀}, f k * (m k.1 - mStar k.1) := by
            refine Finset.sum_bij (fun k hk => ⟨k, Finset.ne_of_mem_erase hk⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro a₁ _ a₂ _ h
              exact congrArg Subtype.val h
            · intro ⟨k, hk⟩ _
              exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩
            · intro k hk
              have hkne : k ≠ j₀ := Finset.ne_of_mem_erase hk
              simp only [r, hkne, ↓reduceDIte]
          have hr0 : r j₀ =
              -(∑ k : {j : Fin d // j ≠ j₀}, f k * (m k.1 - mStar k.1)) * δ⁻¹ := by
            simp only [r, ↓reduceDIte]
          rw [hr0, herase]
          change (-(∑ k : {j : Fin d // j ≠ j₀}, f k * (m k.1 - mStar k.1)) * δ⁻¹) * δ +
            ∑ k : {j : Fin d // j ≠ j₀}, f k * (m k.1 - mStar k.1) = 0
          rw [mul_assoc, inv_mul_cancel₀ hδNe, mul_one, neg_add_cancel]⟩
      left_inv := fun ⟨r, hr⟩ => by
        apply Subtype.ext
        funext j
        by_cases hj : j = j₀
        · subst hj
          simp only [↓reduceDIte]
          simp only [matchSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hzero : ∑ k : Fin d, r k * (m k - mStar k) = 0 := by
            have h1 : ∑ k : Fin d, (r k * m k - r k * mStar k) = 0 := by
              rw [Finset.sum_sub_distrib, sub_eq_zero]
              exact hr
            simpa only [mul_sub] using h1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hzero
          have herase :
              ∑ k : {k : Fin d // k ≠ j}, r k.1 * (m k.1 - mStar k.1) =
                ∑ k ∈ Finset.univ.erase j, r k * (m k - mStar k) := by
            symm
            refine Finset.sum_bij (fun k hk => ⟨k, Finset.ne_of_mem_erase hk⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro a₁ _ a₂ _ h
              exact congrArg Subtype.val h
            · intro ⟨k, hk⟩ _
              exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩
            · intro _ _
              rfl
          rw [herase]
          have hsol : r j * δ = -(∑ k ∈ Finset.univ.erase j, r k * (m k - mStar k)) :=
            eq_neg_of_add_eq_zero_left hzero
          calc -(∑ k ∈ Finset.univ.erase j, r k * (m k - mStar k)) * δ⁻¹
              = (r j * δ) * δ⁻¹ := by rw [← hsol]
            _ = r j := by rw [mul_assoc, mul_inv_cancel₀ hδNe, mul_one]
        · simp only [hj, ↓reduceDIte]
      right_inv := fun f => by
        funext ⟨j, hj⟩
        simp only [hj, ↓reduceDIte]
    }
    have h1 : matchSet.card = Fintype.card {r : Fin d → ZMod p // r ∈ matchSet} :=
      (Fintype.card_coe matchSet).symm
    rw [h1, Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  have hdPos : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos j₀)
  rw [_root_.PMF.toOuterMeasure_apply, tsum_fintype]
  have hsumEq :
      ∑ r : Fin d → ZMod p,
        ({r : Fin d → ZMod p | ∑ j, r j * m j = ∑ j, r j * mStar j}).indicator
          (Cslib.Probability.PMF.uniformOfFintype (Fin d → ZMod p)) r =
      (matchSet.card : ℝ≥0∞) * ((Fintype.card (Fin d → ZMod p) : ℝ≥0∞)⁻¹) := by
    have hcongr :
        ∑ r : Fin d → ZMod p,
          ({r : Fin d → ZMod p | ∑ j, r j * m j = ∑ j, r j * mStar j}).indicator
            (Cslib.Probability.PMF.uniformOfFintype (Fin d → ZMod p)) r =
        ∑ _r ∈ matchSet, (Fintype.card (Fin d → ZMod p) : ℝ≥0∞)⁻¹ := by
      simp only [matchSet, Finset.sum_filter, Set.indicator, Set.mem_ofPred_eq]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · exact Cslib.Probability.PMF.uniformOfFintype_apply _
      · rfl
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hsumEq, hcardMatch, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hpPow : (p : ℝ≥0∞) ^ d = (p : ℝ≥0∞) ^ (d - 1) * (p : ℝ≥0∞) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
  have hpPowNe0 : (p : ℝ≥0∞) ^ (d - 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hpPos.ne')
  have hpPowNeTop : (p : ℝ≥0∞) ^ (d - 1) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  push_cast
  rw [hpPow, ENNReal.mul_inv (Or.inl hpPowNe0) (Or.inl hpPowNeTop), ← mul_assoc,
    ENNReal.mul_inv_cancel hpPowNe0 hpPowNeTop, one_mul]

/-- Complementary detection probability for batched random linear verification over `ℤ/pℤ`
(`main.tex:636, 646`): any dishonest vector `mStar ≠ m` is detected with exact probability
`1 - 1 / p`. -/
theorem batched_linear_verification_detect_prob {p d : ℕ} [Fact (Nat.Prime p)]
    {m mStar : Fin d → ZMod p} (hne : m ≠ mStar) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin d → ZMod p)).toOuterMeasure
      {r | ∑ j : Fin d, r j * m j ≠ ∑ j : Fin d, r j * mStar j} = 1 - (p : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace (Fin d → ZMod p) := ⊤
  set μ := Cslib.Probability.PMF.uniformOfFintype (Fin d → ZMod p)
  set S : Set (Fin d → ZMod p) := {r | ∑ j : Fin d, r j * m j = ∑ j : Fin d, r j * mStar j}
  have hcomp :
      {r : Fin d → ZMod p | ∑ j, r j * m j ≠ ∑ j, r j * mStar j} = Sᶜ := rfl
  rw [hcomp, ← _root_.PMF.toMeasure_apply_eq_toOuterMeasure_apply μ (MeasurableSet.of_discrete)]
  have h1 : μ.toMeasure Sᶜ = 1 - μ.toMeasure S := by
    rw [MeasureTheory.prob_compl_eq_one_sub MeasurableSet.of_discrete]
  rw [h1, _root_.PMF.toMeasure_apply_eq_toOuterMeasure_apply μ MeasurableSet.of_discrete,
    batched_linear_verification_false_accept_prob hne]

/-- Coordinatewise `{0, 1}` deviation indicator: `1` if `|m_j - m*_j| > η` and `0` otherwise
(Proof of Theorem 6.2, `main.tex:646-652`). -/
noncomputable def deviationIndicator {d : ℕ} (m mStar : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (j : Fin d) : ℝ := by
  classical
  exact if η < |m j - mStar j| then 1 else 0

/-- Hoeffding/Chernoff concentration bound for uniform coordinate sampling (`main.tex:646-652`),
directly recalling `Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le` from
`CslibFrontier.Probability.Concentration`. -/
theorem hoeffding_coordinate_audit_bound {d k : ℕ} [NeZero d]
    (m mStar : EuclideanSpace ℝ (Fin d)) (η : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin d)).toOuterMeasure
      {idx | γ ≤ |(∑ r : Fin k, deviationIndicator m mStar η (idx r)) / k -
        (∑ j : Fin d, deviationIndicator m mStar η j) / d|} ≤
      ENNReal.ofReal (2 * Real.exp (-((k : ℝ) * γ ^ 2) / 2)) := by
  have hind : ∀ j : Fin d, |deviationIndicator m mStar η j| ≤ 1 := by
    intro j
    classical
    simp only [deviationIndicator]
    split_ifs <;> norm_num
  have h := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := k)
    (deviationIndicator m mStar η) hind hγ
  have hexp : Finset.univ.expect (deviationIndicator m mStar η) =
      (∑ j : Fin d, deviationIndicator m mStar η j) / (d : ℝ) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
  simpa only [hexp] using h

end FLSoundness

end Papers.arxiv_2504_03002
