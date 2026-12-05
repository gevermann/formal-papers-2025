module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Frery, Roman Bredehoft, Jakub
   Klemsa, Arthur Meyre, Andrei Stoian, "Private LoRA Fine-tuning of Open-Source LLMs with
   Homomorphic Encryption", arXiv:2505.07329, https://arxiv.org/abs/2505.07329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Traverse
public import CslibFrontier.Probability.IID
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_07329.LoRAAndSizing
public import Papers.arxiv_2505_07329.RLWE
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Honest-but-Curious Security Model & Non-Vacuity Witness

Formalizes Section 5 (`Security Model`, `main.tex:326-352`) of arXiv:2505.07329 using the
canonical `CslibFrontier` cryptographic framework (`Cslib.Crypto.PKE`, `Cslib.Crypto.Game`,
`Cslib.Crypto.Game.Hybrid`, `Cslib.ProbComp`, and
`Cslib.Crypto.advantage_realEncryptionView_msg_le`):
* Multi-round interactive client-server private LoRA protocol `InteractiveHEProtocol`
  (`main.tex:156-165, 330-352`), proving that under honest-but-curious evaluation correctness
  `EvalCorrect`, the client recovers the exact cleartext LoRA trajectory while the server's view
  reduces to `(pk, mapM (encrypt pk) plaintexts)` independent of `sk` and LoRA weights `(U, D)`;
* Multi-round hybrid reduction from single-challenge IND-CPA (`Cslib.Crypto.PKE.cpaExperiment`)
  bounding the honest-but-curious server's distinguishing advantage against a zero-message
  simulator by `T * ε`, two-run indistinguishability of private data and LoRA weights by
  `2 * (T * ε)`, and asymptotic `Cslib.Crypto.Negligible` security via
  `Cslib.Crypto.Game.negligible_hybrid`;
* Direct tight reduction for `T`-sample symmetric-key RLWE encryption (`main.tex:110, 345`) to
  `T`-sample Decision-RLWE over `Cslib.Negacyclic (ZMod q) N`, plus the public-key rank-1
  Ring-LWE semantic security specialization from
  `Cslib.Crypto.advantage_realEncryptionView_msg_le`;
* Unconditional non-degenerate concrete witness inhabiting `InteractiveHEProtocol`, `EvalCorrect`,
  `encDotProduct`, `packRotate`, `gpuKeySwitchRow`, and `splitLora_endToEnd_quantized_correct` on
  `N = 4, dIn = 5, dOut = 3, r = 2, p = 16, Δ = 4096`.
-/

public section

namespace Papers.arxiv_2505_07329

open Cslib Cslib.Crypto
open scoped NNReal Matrix

/-! ### Interactive Client-Server Private LoRA Protocol (`main.tex:156-165, 330-352`) -/

/-- An interactive client-server homomorphic protocol (`main.tex:156-165, 330-352`):
at each step, the client extracts a plaintext query from its private state (holding private
training data and private LoRA weights `U, D`), encrypts it under `pk`, sends the ciphertext to
the honest-but-curious server, receives the homomorphically evaluated ciphertext `serverEval pk c`,
decrypts it locally using `sk`, and updates its private state. -/
structure InteractiveHEProtocol (PK SK M C Y St : Type) where
  /-- Underlying public-key encryption scheme `E` (`main.tex:345`). -/
  scheme : PKE PK SK M C
  /-- Plaintext activation/gradient derived by the client from its private state. -/
  clientQuery : St → M
  /-- Deterministic server-side HE linear evaluation using the public base weights `W`. -/
  serverEval : PK → C → C
  /-- Corresponding cleartext linear map `W x` on plaintexts. -/
  plainEval : M → Y
  /-- Client decryption of the server's evaluated ciphertext. -/
  decryptEval : SK → C → Option Y
  /-- Client local state update (LoRA branch `U D x + b`, non-linearities, optimizer step). -/
  clientUpdate : St → Option Y → St

namespace InteractiveHEProtocol

variable {PK SK M C Y St : Type}

/-- Exact homomorphic evaluation correctness for the honest-but-curious server
(`main.tex:331`): for every key pair in the support of `keyGen`, every plaintext `m`, and every
fresh ciphertext `c` of `m`, decrypting `serverEval pk c` recovers `plainEval m`. -/
def EvalCorrect (P : InteractiveHEProtocol PK SK M C Y St) : Prop :=
  ∀ keys ∈ (ProbComp.eval P.scheme.keyGen).support, ∀ m,
    ∀ c ∈ (ProbComp.eval (P.scheme.encrypt keys.1 m)).support,
      P.decryptEval keys.2 (P.serverEval keys.1 c) = some (P.plainEval m)

/-- `T` rounds of interaction given `(pk, sk)` and initial private client state `st`, returning
the list of `T` client-to-server ciphertexts and the final private client state. -/
def runRounds (P : InteractiveHEProtocol PK SK M C Y St) (pk : PK) (sk : SK) :
    ℕ → St → ProbComp (List C × St)
  | 0, st => pure ([], st)
  | t + 1, st => do
      let c ← P.scheme.encrypt pk (P.clientQuery st)
      let y := P.decryptEval sk (P.serverEval pk c)
      let (cs, st') ← P.runRounds pk sk t (P.clientUpdate st y)
      pure (c :: cs, st')

/-- Full real-world execution of `T` protocol rounds: generate keys `(pk, sk)` and run `T`
interactive rounds from initial client state `st₀`, returning `((pk, ciphertexts), finalState)`. -/
def realExecution (P : InteractiveHEProtocol PK SK M C Y St) (T : ℕ) (st₀ : St) :
    ProbComp ((PK × List C) × St) := do
  let keys ← P.scheme.keyGen
  let (cs, stFinal) ← P.runRounds keys.1 keys.2 T st₀
  pure ((keys.1, cs), stFinal)

/-- The honest-but-curious server's view `(pk, ciphertexts)` over `T` rounds (`main.tex:331, 351`).
Server-computed outputs `cs.map (P.serverEval pk)` are deterministic functions of this view. -/
def realServerView (P : InteractiveHEProtocol PK SK M C Y St) (T : ℕ) (st₀ : St) :
    ProbComp (PK × List C) := do
  let res ← P.realExecution T st₀
  pure res.1

/-- Reference cleartext client trajectory over `T` rounds, returning the list of `T` queried
plaintexts and the final client state (trained LoRA weights). -/
def cleartextTrajectory (P : InteractiveHEProtocol PK SK M C Y St) :
    ℕ → St → List M × St
  | 0, st => ([], st)
  | t + 1, st =>
      let m := P.clientQuery st
      let (ms, st') := P.cleartextTrajectory t (P.clientUpdate st (some (P.plainEval m)))
      (m :: ms, st')

/-- The cleartext trajectory always emits exactly `T` plaintext queries. -/
@[simp] theorem cleartextTrajectory_length (P : InteractiveHEProtocol PK SK M C Y St) :
    ∀ (T : ℕ) (st : St), (P.cleartextTrajectory T st).1.length = T
  | 0, _ => rfl
  | t + 1, st => by
      simp only [cleartextTrajectory, List.length_cons]
      exact congrArg Nat.succ (P.cleartextTrajectory_length t _)

/-- Under `EvalCorrect`, `T` interactive rounds have the exact same distribution as computing the
cleartext trajectory first and then independently encrypting each queried plaintext under `pk`. -/
theorem eval_runRounds_eq_cleartext (P : InteractiveHEProtocol PK SK M C Y St)
    (hcorr : P.EvalCorrect) {keys : PK × SK}
    (hkeys : keys ∈ (ProbComp.eval P.scheme.keyGen).support) :
    ∀ (T : ℕ) (st : St),
      ProbComp.eval (P.runRounds keys.1 keys.2 T st) =
        ProbComp.eval (do
          let (ms, stFinal) := P.cleartextTrajectory T st
          let cs ← ms.mapM (P.scheme.encrypt keys.1)
          pure (cs, stFinal))
  | 0, st => by
      simp [runRounds, cleartextTrajectory]
  | t + 1, st => by
      simp only [runRounds, cleartextTrajectory, ProbComp.eval_bind, List.mapM_cons,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
      rw [hcorr keys hkeys (P.clientQuery st) c hc]
      rw [P.eval_runRounds_eq_cleartext hcorr hkeys t
        (P.clientUpdate st (some (P.plainEval (P.clientQuery st))))]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- Real-execution factoring theorem (`main.tex:156-165, 350-351`): under honest-but-curious
evaluation correctness `EvalCorrect`, `realExecution` equals running the cleartext LoRA trajectory
and encrypting its plaintext sequence under a fresh public key (independent of `sk` and LoRA
weights). -/
theorem eval_realExecution_eq_cleartext (P : InteractiveHEProtocol PK SK M C Y St)
    (hcorr : P.EvalCorrect) (T : ℕ) (st₀ : St) :
    ProbComp.eval (P.realExecution T st₀) =
      ProbComp.eval (do
        let keys ← P.scheme.keyGen
        let cs ← (P.cleartextTrajectory T st₀).1.mapM (P.scheme.encrypt keys.1)
        pure ((keys.1, cs), (P.cleartextTrajectory T st₀).2)) := by
  simp only [realExecution, ProbComp.eval_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [P.eval_runRounds_eq_cleartext hcorr hkeys T st₀]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- Functional correctness of private LoRA fine-tuning: under `EvalCorrect`, the client's final
private state (trained LoRA weights) in the HE protocol equals the cleartext trajectory output
with probability `1`. -/
theorem eval_realExecution_finalState (P : InteractiveHEProtocol PK SK M C Y St)
    (hcorr : P.EvalCorrect) (T : ℕ) (st₀ : St) :
    (ProbComp.eval (P.realExecution T st₀)).map Prod.snd =
      PMF.pure (P.cleartextTrajectory T st₀).2 := by
  rw [P.eval_realExecution_eq_cleartext hcorr T st₀]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def, PMF.bind_const]

/-- Server view factoring: under `EvalCorrect`, the honest-but-curious server's view is identically
distributed to `(pk, mapM (encrypt pk) ms)` where `ms = (P.cleartextTrajectory T st₀).1`. -/
theorem eval_realServerView_eq (P : InteractiveHEProtocol PK SK M C Y St)
    (hcorr : P.EvalCorrect) (T : ℕ) (st₀ : St) :
    ProbComp.eval (P.realServerView T st₀) =
      ProbComp.eval (do
        let keys ← P.scheme.keyGen
        let cs ← (P.cleartextTrajectory T st₀).1.mapM (P.scheme.encrypt keys.1)
        pure (keys.1, cs)) := by
  simp only [realServerView, ProbComp.eval_bind, P.eval_realExecution_eq_cleartext hcorr T st₀,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

end InteractiveHEProtocol

/-! ### Multi-Round Hybrid Reduction to Single-Challenge IND-CPA (`main.tex:345-351`) -/

/-- Ideal simulator for the honest-but-curious server (`main.tex:350-351`): generates a fresh key
pair and encrypts `T` copies of a public dummy message `mDummy`, using no private data or LoRA
weights. -/
def idealServerView {PK SK M C : Type} (E : PKE PK SK M C) (mDummy : M) (T : ℕ) :
    ProbComp (PK × List C) := do
  let keys ← E.keyGen
  let cs ← (List.replicate T mDummy).mapM (E.encrypt keys.1)
  pure (keys.1, cs)

/-- Hybrid transcript at index `i`: encrypts `mDummy` in the first `min i ms.length` positions and
the real plaintexts `ms.drop i` in the remaining positions. -/
def hybridTranscript {PK SK M C : Type} (E : PKE PK SK M C) (mDummy : M) (ms : List M)
    (i : ℕ) : ProbComp (PK × List C) := do
  let keys ← E.keyGen
  let cs ← (List.replicate (min i ms.length) mDummy ++ ms.drop i).mapM (E.encrypt keys.1)
  pure (keys.1, cs)

/-- At `i = 0`, `hybridTranscript` encrypts the full real plaintext list `ms`. -/
theorem hybridTranscript_zero {PK SK M C : Type} (E : PKE PK SK M C) (mDummy : M) (ms : List M) :
    hybridTranscript E mDummy ms 0 = (do
      let keys ← E.keyGen
      let cs ← ms.mapM (E.encrypt keys.1)
      pure (keys.1, cs)) := by
  simp [hybridTranscript]

/-- At `i = ms.length`, `hybridTranscript` equals `idealServerView E mDummy ms.length`. -/
theorem hybridTranscript_length {PK SK M C : Type} (E : PKE PK SK M C) (mDummy : M)
    (ms : List M) :
    hybridTranscript E mDummy ms ms.length = idealServerView E mDummy ms.length := by
  simp [hybridTranscript, idealServerView]

/-- Explicit `TwoStage` single-challenge IND-CPA adversary reducing distinguishing hybrid `i` from
hybrid `i + 1` to breaking `E.cpaExperiment` (`main.tex:345-351`). -/
def hopAdversary {PK SK M C : Type} (E : PKE PK SK M C) (mDummy : M) (ms : List M)
    (i : ℕ) (hi : i < ms.length) (D : PK × List C → ProbComp Bool) :
    TwoStage PK (MessagePair M) C Bool PK where
  choose pk := pure (⟨ms[i], mDummy⟩, pk)
  guess pk challenge := do
    let front ← (List.replicate i mDummy).mapM (E.encrypt pk)
    let back ← (ms.drop (i + 1)).mapM (E.encrypt pk)
    D (pk, front ++ challenge :: back)

/-- On challenge bit `false`, `E.cpaExperiment` with `hopAdversary` reproduces hybrid `i`. -/
theorem eval_cpaExperiment_hopAdversary_false {PK SK M C : Type}
    (E : PKE PK SK M C) (valid : PK → M → M → Bool) (mDummy : M) (ms : List M)
    (i : ℕ) (hi : i < ms.length) (D : PK × List C → ProbComp Bool)
    (hvalid : ∀ keys ∈ (ProbComp.eval E.keyGen).support, valid keys.1 ms[i] mDummy = true) :
    ProbComp.eval (E.cpaExperiment valid (hopAdversary E mDummy ms i hi D) false) =
      ProbComp.eval (hybridTranscript E mDummy ms i >>= D) := by
  simp only [PKE.cpaExperiment, lrExperiment, hopAdversary, hybridTranscript, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, MessagePair.select_false]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [hvalid keys hkeys]
  simp only [↓reduceIte]
  have hmin : min i ms.length = i := Nat.min_eq_left (le_of_lt hi)
  have hdrop : ms.drop i = ms[i] :: ms.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hmin, hdrop]
  have hsplice := ProbComp.eval_mapM_splice (E.encrypt keys.1)
    (List.replicate i mDummy) ms[i] (ms.drop (i + 1))
  have hbind := congrArg (fun μ => μ.bind fun cs => ProbComp.eval (D (keys.1, cs))) hsplice
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind] using hbind

/-- On challenge bit `true`, `E.cpaExperiment` with `hopAdversary` reproduces hybrid `i + 1`. -/
theorem eval_cpaExperiment_hopAdversary_true {PK SK M C : Type}
    (E : PKE PK SK M C) (valid : PK → M → M → Bool) (mDummy : M) (ms : List M)
    (i : ℕ) (hi : i < ms.length) (D : PK × List C → ProbComp Bool)
    (hvalid : ∀ keys ∈ (ProbComp.eval E.keyGen).support, valid keys.1 ms[i] mDummy = true) :
    ProbComp.eval (E.cpaExperiment valid (hopAdversary E mDummy ms i hi D) true) =
      ProbComp.eval (hybridTranscript E mDummy ms (i + 1) >>= D) := by
  simp only [PKE.cpaExperiment, lrExperiment, hopAdversary, hybridTranscript, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, MessagePair.select_true]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [hvalid keys hkeys]
  simp only [↓reduceIte]
  have hmin : min (i + 1) ms.length = i + 1 := Nat.min_eq_left hi
  have hrep : List.replicate (i + 1) mDummy ++ ms.drop (i + 1) =
      List.replicate i mDummy ++ mDummy :: ms.drop (i + 1) := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hmin, hrep]
  have hsplice := ProbComp.eval_mapM_splice (E.encrypt keys.1)
    (List.replicate i mDummy) mDummy (ms.drop (i + 1))
  have hbind := congrArg (fun μ => μ.bind fun cs => ProbComp.eval (D (keys.1, cs))) hsplice
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind] using hbind

/-- Concrete honest-but-curious server privacy bound (`main.tex:345-351`):
under `EvalCorrect`, if every single-challenge `hopAdversary` achieves IND-CPA advantage at most
`ε`, then any server distinguisher `D` distinguishes the real `T`-round private LoRA execution from
the data- and LoRA-independent `idealServerView` with advantage at most `T * ε`. -/
theorem semiHonest_server_privacy_concrete {PK SK M C Y St : Type}
    (P : InteractiveHEProtocol PK SK M C Y St) (hcorr : P.EvalCorrect)
    (valid : PK → M → M → Bool) (mDummy : M) (T : ℕ) (st₀ : St)
    (D : PK × List C → ProbComp Bool) (ε : ℝ≥0)
    (hvalid : ∀ keys ∈ (ProbComp.eval P.scheme.keyGen).support,
      ∀ m ∈ (P.cleartextTrajectory T st₀).1, valid keys.1 m mDummy = true)
    (hcpa : ∀ (i : ℕ) (hi : i < (P.cleartextTrajectory T st₀).1.length),
      Game.advantage
        (ProbComp.eval (P.scheme.cpaExperiment valid
          (hopAdversary P.scheme mDummy (P.cleartextTrajectory T st₀).1 i hi D) false))
        (ProbComp.eval (P.scheme.cpaExperiment valid
          (hopAdversary P.scheme mDummy (P.cleartextTrajectory T st₀).1 i hi D) true)) ≤ ε) :
    Game.advantage
      (ProbComp.eval (P.realServerView T st₀ >>= D))
      (ProbComp.eval (idealServerView P.scheme mDummy T >>= D)) ≤
      T * ε := by
  set ms := (P.cleartextTrajectory T st₀).1
  have hlen : ms.length = T := P.cleartextTrajectory_length T st₀
  let games : ℕ → Game := fun i => ProbComp.eval (hybridTranscript P.scheme mDummy ms i >>= D)
  have h0 : ProbComp.eval (P.realServerView T st₀ >>= D) = games 0 := by
    simp only [games, ProbComp.eval_bind, P.eval_realServerView_eq hcorr T st₀,
      hybridTranscript_zero]
    rfl
  have hT : ProbComp.eval (idealServerView P.scheme mDummy T >>= D) = games T := by
    simp only [games, ← hlen, hybridTranscript_length]
  rw [h0, hT]
  refine Game.advantage_hybrid_le games T ε fun i hi => ?_
  have hi' : i < ms.length := by omega
  have hv : ∀ keys ∈ (ProbComp.eval P.scheme.keyGen).support,
      valid keys.1 ms[i] mDummy = true :=
    fun keys hkeys => hvalid keys hkeys ms[i] (List.getElem_mem hi')
  dsimp only [games]
  rw [← eval_cpaExperiment_hopAdversary_false P.scheme valid mDummy ms i hi' D hv,
    ← eval_cpaExperiment_hopAdversary_true P.scheme valid mDummy ms i hi' D hv]
  exact hcpa i hi'

/-- Two-run indistinguishability of private data and private LoRA weights (`main.tex:333-351`):
for any two private client initial states `st₀, st₁` (differing in private training data and/or
LoRA weights `U, D`) run for the same public round count `T`, the honest-but-curious server's
advantage in distinguishing the two executions is at most `2 * (T * ε)`. -/
theorem semiHonest_two_runs_indistinguishable {PK SK M C Y St : Type}
    (P : InteractiveHEProtocol PK SK M C Y St) (hcorr : P.EvalCorrect)
    (valid : PK → M → M → Bool) (mDummy : M) (T : ℕ) (st₀ st₁ : St)
    (D : PK × List C → ProbComp Bool) (ε : ℝ≥0)
    (hvalid₀ : ∀ keys ∈ (ProbComp.eval P.scheme.keyGen).support,
      ∀ m ∈ (P.cleartextTrajectory T st₀).1, valid keys.1 m mDummy = true)
    (hvalid₁ : ∀ keys ∈ (ProbComp.eval P.scheme.keyGen).support,
      ∀ m ∈ (P.cleartextTrajectory T st₁).1, valid keys.1 m mDummy = true)
    (hcpa₀ : ∀ (i : ℕ) (hi : i < (P.cleartextTrajectory T st₀).1.length),
      Game.advantage
        (ProbComp.eval (P.scheme.cpaExperiment valid
          (hopAdversary P.scheme mDummy (P.cleartextTrajectory T st₀).1 i hi D) false))
        (ProbComp.eval (P.scheme.cpaExperiment valid
          (hopAdversary P.scheme mDummy (P.cleartextTrajectory T st₀).1 i hi D) true)) ≤ ε)
    (hcpa₁ : ∀ (i : ℕ) (hi : i < (P.cleartextTrajectory T st₁).1.length),
      Game.advantage
        (ProbComp.eval (P.scheme.cpaExperiment valid
          (hopAdversary P.scheme mDummy (P.cleartextTrajectory T st₁).1 i hi D) false))
        (ProbComp.eval (P.scheme.cpaExperiment valid
          (hopAdversary P.scheme mDummy (P.cleartextTrajectory T st₁).1 i hi D) true)) ≤ ε) :
    Game.advantage
      (ProbComp.eval (P.realServerView T st₀ >>= D))
      (ProbComp.eval (P.realServerView T st₁ >>= D)) ≤
      2 * (T * ε) := by
  have h₀ := semiHonest_server_privacy_concrete P hcorr valid mDummy T st₀ D ε hvalid₀ hcpa₀
  have h₁ := semiHonest_server_privacy_concrete P hcorr valid mDummy T st₁ D ε hvalid₁ hcpa₁
  have htri := Game.advantage_triangle
    (ProbComp.eval (P.realServerView T st₀ >>= D))
    (ProbComp.eval (idealServerView P.scheme mDummy T >>= D))
    (ProbComp.eval (P.realServerView T st₁ >>= D))
  rw [Game.advantage_comm (ProbComp.eval (idealServerView P.scheme mDummy T >>= D))] at htri
  calc
    Game.advantage (ProbComp.eval (P.realServerView T st₀ >>= D))
        (ProbComp.eval (P.realServerView T st₁ >>= D))
      ≤ Game.advantage (ProbComp.eval (P.realServerView T st₀ >>= D))
          (ProbComp.eval (idealServerView P.scheme mDummy T >>= D)) +
        Game.advantage (ProbComp.eval (P.realServerView T st₁ >>= D))
          (ProbComp.eval (idealServerView P.scheme mDummy T >>= D)) := htri
    _ ≤ T * ε + T * ε := add_le_add h₀ h₁
    _ = 2 * (T * ε) := by ring

/-- Asymptotic honest-but-curious security (`main.tex:345-351`): for a security-parameter family of
protocols with polynomially bounded round count `T : ℕ → ℕ` and a common negligible single-challenge
IND-CPA bound `ε : ℕ → ℝ≥0`, the server's distinguishing advantage against `idealServerView` is
`Cslib.Crypto.Negligible`. -/
theorem semiHonest_server_privacy_negligible {PK SK M C Y St : ℕ → Type}
    (P : (n : ℕ) → InteractiveHEProtocol (PK n) (SK n) (M n) (C n) (Y n) (St n))
    (hcorr : ∀ n, (P n).EvalCorrect)
    (valid : (n : ℕ) → PK n → M n → M n → Bool)
    (mDummy : (n : ℕ) → M n) (T : ℕ → ℕ) (st₀ : (n : ℕ) → St n)
    (D : (n : ℕ) → PK n × List (C n) → ProbComp Bool)
    (ε : ℕ → ℝ≥0) (hpoly : PolynomiallyBounded T) (hε : Negligible ε)
    (hvalid : ∀ n, ∀ keys ∈ (ProbComp.eval (P n).scheme.keyGen).support,
      ∀ m ∈ ((P n).cleartextTrajectory (T n) (st₀ n)).1, valid n keys.1 m (mDummy n) = true)
    (hcpa : ∀ n (i : ℕ) (hi : i < ((P n).cleartextTrajectory (T n) (st₀ n)).1.length),
      Game.advantage
        (ProbComp.eval ((P n).scheme.cpaExperiment (valid n)
          (hopAdversary (P n).scheme (mDummy n)
            ((P n).cleartextTrajectory (T n) (st₀ n)).1 i hi (D n)) false))
        (ProbComp.eval ((P n).scheme.cpaExperiment (valid n)
          (hopAdversary (P n).scheme (mDummy n)
            ((P n).cleartextTrajectory (T n) (st₀ n)).1 i hi (D n)) true)) ≤ ε n) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval ((P n).realServerView (T n) (st₀ n) >>= D n))
      (ProbComp.eval (idealServerView (P n).scheme (mDummy n) (T n) >>= D n))) := by
  refine negligible_of_le (hε.polynomiallyBounded_mul hpoly) fun n => ?_
  simpa [mul_comm] using
    semiHonest_server_privacy_concrete (P n) (hcorr n) (valid n) (mDummy n) (T n) (st₀ n)
      (D n) (ε n) (hvalid n) (hcpa n)

/-! ### Direct Decision-RLWE Semantic Security (`main.tex:110, 345`) -/

/-- Equivalence between `RLWECiphertext q N` and pairs of negacyclic polynomials. -/
def rlweCiphertextEquiv (q N : ℕ) :
    RLWECiphertext q N ≃ Cslib.Negacyclic (ZMod q) N × Cslib.Negacyclic (ZMod q) N where
  toFun ct := (ct.mask, ct.body)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeRLWECiphertext (q N : ℕ) [NeZero q] : Fintype (RLWECiphertext q N) :=
  Fintype.ofEquiv _ (rlweCiphertextEquiv q N).symm

instance instNonemptyRLWECiphertext (q N : ℕ) : Nonempty (RLWECiphertext q N) :=
  ⟨0⟩

/-- `T`-sample RLWE distribution under secret law `secretLaw` and noise law `noiseLaw`
(`main.tex:110`): sample `S ← secretLaw`, then `T` i.i.d. pairs `(A_t, A_t * S + E_t)`. -/
noncomputable def rlweSampleLaw (q N : ℕ) [NeZero q]
    (secretLaw noiseLaw : PMF (Cslib.Negacyclic (ZMod q) N)) (T : ℕ) :
    PMF (Fin T → RLWECiphertext q N) :=
  secretLaw.bind fun S =>
    Cslib.Probability.PMF.iid
      ((Cslib.Probability.PMF.uniformOfFintype (Cslib.Negacyclic (ZMod q) N)).bind fun A =>
        noiseLaw.map fun E => RLWECiphertext.mk A (A * S + E)) T

/-- `T`-sample symmetric-key RLWE encryption distribution of messages `msgs` (`main.tex:110`):
sample `S ← secretLaw`, then encrypt each `msgs t` independently as
`(A_t, A_t * S + E_t + Δ • msgs t)`. -/
noncomputable def rlweMultiEncryptLaw (q N : ℕ) [NeZero q]
    (secretLaw noiseLaw : PMF (Cslib.Negacyclic (ZMod q) N)) (Δ : ZMod q) {T : ℕ}
    (msgs : Fin T → Cslib.Negacyclic (ZMod q) N) :
    PMF (Fin T → RLWECiphertext q N) :=
  secretLaw.bind fun S =>
    Cslib.Probability.PMF.piFin fun t =>
      (Cslib.Probability.PMF.uniformOfFintype (Cslib.Negacyclic (ZMod q) N)).bind fun A =>
        noiseLaw.map fun E => RLWECiphertext.encrypt S A E Δ (msgs t)

/-- Uniform ciphertext distribution over `Fin T → RLWECiphertext q N`. -/
noncomputable def rlweUniformLaw (q N : ℕ) [NeZero q] (T : ℕ) :
    PMF (Fin T → RLWECiphertext q N) :=
  Cslib.Probability.PMF.uniformOfFintype (Fin T → RLWECiphertext q N)

/-- Bijection adding `Δ • msgs t` to the body of each ciphertext `t`. -/
def rlweShiftEquiv {q N T : ℕ} (Δ : ZMod q)
    (msgs : Fin T → Cslib.Negacyclic (ZMod q) N) :
    (Fin T → RLWECiphertext q N) ≃ (Fin T → RLWECiphertext q N) where
  toFun cts t := ⟨(cts t).mask, (cts t).body + Δ • msgs t⟩
  invFun cts t := ⟨(cts t).mask, (cts t).body - Δ • msgs t⟩
  left_inv cts := by ext t <;> simp
  right_inv cts := by ext t <;> simp

/-- `rlweMultiEncryptLaw` is the pushforward of `rlweSampleLaw` under `rlweShiftEquiv`. -/
theorem rlweMultiEncryptLaw_eq_map_sampleLaw (q N : ℕ) [NeZero q]
    (secretLaw noiseLaw : PMF (Cslib.Negacyclic (ZMod q) N)) (Δ : ZMod q) {T : ℕ}
    (msgs : Fin T → Cslib.Negacyclic (ZMod q) N) :
    rlweMultiEncryptLaw q N secretLaw noiseLaw Δ msgs =
      (rlweSampleLaw q N secretLaw noiseLaw T).map (rlweShiftEquiv Δ msgs) := by
  simp only [rlweMultiEncryptLaw, rlweSampleLaw, PMF.map_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun S _ => ?_
  rw [← Cslib.Probability.PMF.piFin_const]
  have hpi := Cslib.Probability.PMF.piFin_map
    (p := fun _ : Fin T =>
      (Cslib.Probability.PMF.uniformOfFintype (Cslib.Negacyclic (ZMod q) N)).bind fun A =>
        noiseLaw.map fun E => RLWECiphertext.mk A (A * S + E))
    (g := fun t ct => RLWECiphertext.mk ct.mask (ct.body + Δ • msgs t))
  rw [show ⇑(rlweShiftEquiv Δ msgs) =
      fun v t => RLWECiphertext.mk (v t).mask ((v t).body + Δ • msgs t) from rfl, ← hpi]
  congr 1
  funext t
  simp only [PMF.map_bind, PMF.map_comp]
  congr 1
  funext A
  congr 1
  funext E
  ext <;> simp

/-- Pushing the uniform distribution on `Fin T → RLWECiphertext q N` through any bijection
preserves uniformity. -/
theorem rlweUniformLaw_map_shiftEquiv (q N : ℕ) [NeZero q] (Δ : ZMod q) {T : ℕ}
    (msgs : Fin T → Cslib.Negacyclic (ZMod q) N) :
    (rlweUniformLaw q N T).map (rlweShiftEquiv Δ msgs) = rlweUniformLaw q N T :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv (rlweShiftEquiv Δ msgs)

/-- Tight reduction from symmetric-key RLWE encryption privacy to `T`-sample Decision-RLWE
(`main.tex:110, 345`): the advantage of any distinguisher between `T` RLWE encryptions of `msgs`
and uniform random ciphertexts equals the exact `T`-sample Decision-RLWE advantage of the shifted
distinguisher. -/
theorem rlweMultiEncrypt_advantage_uniform_eq (q N : ℕ) [NeZero q]
    (secretLaw noiseLaw : PMF (Cslib.Negacyclic (ZMod q) N)) (Δ : ZMod q) {T : ℕ}
    (msgs : Fin T → Cslib.Negacyclic (ZMod q) N)
    (D : (Fin T → RLWECiphertext q N) → Game) :
    Game.advantage
        ((rlweMultiEncryptLaw q N secretLaw noiseLaw Δ msgs).bind D)
        ((rlweUniformLaw q N T).bind D) =
      Game.advantage
        ((rlweSampleLaw q N secretLaw noiseLaw T).bind (D ∘ rlweShiftEquiv Δ msgs))
        ((rlweUniformLaw q N T).bind (D ∘ rlweShiftEquiv Δ msgs)) := by
  rw [rlweMultiEncryptLaw_eq_map_sampleLaw, PMF.bind_map]
  conv_lhs => rw [← rlweUniformLaw_map_shiftEquiv q N Δ msgs, PMF.bind_map]

/-- Two-message-sequence semantic security for symmetric-key RLWE (`main.tex:110, 345, 351`):
any distinguisher's advantage between `T` RLWE encryptions of `msgs₀` and `msgs₁` is bounded by
the sum of two `T`-sample Decision-RLWE advantages. -/
theorem rlweMultiEncrypt_two_msgs_advantage_le (q N : ℕ) [NeZero q]
    (secretLaw noiseLaw : PMF (Cslib.Negacyclic (ZMod q) N)) (Δ : ZMod q) {T : ℕ}
    (msgs₀ msgs₁ : Fin T → Cslib.Negacyclic (ZMod q) N)
    (D : (Fin T → RLWECiphertext q N) → Game) :
    Game.advantage
        ((rlweMultiEncryptLaw q N secretLaw noiseLaw Δ msgs₀).bind D)
        ((rlweMultiEncryptLaw q N secretLaw noiseLaw Δ msgs₁).bind D) ≤
      Game.advantage
        ((rlweSampleLaw q N secretLaw noiseLaw T).bind (D ∘ rlweShiftEquiv Δ msgs₀))
        ((rlweUniformLaw q N T).bind (D ∘ rlweShiftEquiv Δ msgs₀)) +
      Game.advantage
        ((rlweSampleLaw q N secretLaw noiseLaw T).bind (D ∘ rlweShiftEquiv Δ msgs₁))
        ((rlweUniformLaw q N T).bind (D ∘ rlweShiftEquiv Δ msgs₁)) := by
  rw [← rlweMultiEncrypt_advantage_uniform_eq q N secretLaw noiseLaw Δ msgs₀ D,
    ← rlweMultiEncrypt_advantage_uniform_eq q N secretLaw noiseLaw Δ msgs₁ D,
    Game.advantage_comm ((rlweMultiEncryptLaw q N secretLaw noiseLaw Δ msgs₁).bind D)]
  exact Game.advantage_triangle _ ((rlweUniformLaw q N T).bind D) _

/-- Public-key Ring-LWE (`k = 1` Module-LWE) semantic security recalled directly from
`Cslib.Crypto.advantage_realEncryptionView_msg_le` (`main.tex:110, 345`). -/
theorem pkRLWE_two_msgs_advantage_le {N q : ℕ} [NeZero q]
    (noise : PMF (Fin N → ZMod q)) (m₀ m₁ : Fin N → Bool)
    (D : ModuleLWEPublicKey 1 N q × ModuleLWECiphertext 1 N q → Game) :
    Game.advantage ((realEncryptionView 1 N q noise m₀).bind D)
        ((realEncryptionView 1 N q noise m₁).bind D) ≤
      Game.advantage ((realEncryptionView 1 N q noise m₀).bind D)
        ((uniformEncryptionView 1 N q).bind D) +
      Game.advantage ((realEncryptionView 1 N q noise m₁).bind D)
        ((uniformEncryptionView 1 N q).bind D) :=
  advantage_realEncryptionView_msg_le noise m₀ m₁ D

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate concrete instantiation (`N = 4, dIn = 5, dOut = 3, r = 2, p = 16, Δ = 4096`,
`q = 65536 = 2^16`, `L = 2` blocks, nonzero keys, nonzero noise, nonzero base matrix `W`, nonzero
LoRA adapters `U, D`) demonstrating joint satisfiability of `RLWE`, `EncVecMatMul`,
`LoRAAndSizing`, and `InteractiveHEProtocol.EvalCorrect` on genuine intended-domain objects with
nontrivial two-round LoRA state updates. -/
theorem protocol_nonvacuity_witness :
    ∃ (P : InteractiveHEProtocol Unit (Cslib.Negacyclic (ZMod (4096 * 16)) 4)
        (Fin 5 → ℤ) (Fin (numBlocks 5 4) → RLWECiphertext (4096 * 16) 4)
        (Fin 3 → ZMod 16) ((Fin 5 → ℤ) × (Fin 3 → ZMod 16)))
      (st₀ : (Fin 5 → ℤ) × (Fin 3 → ZMod 16)),
      P.EvalCorrect ∧
      P.plainEval (P.clientQuery st₀) ≠ 0 ∧
      (P.cleartextTrajectory 2 st₀).2.2 ≠ 0 := by
  let S : Cslib.Negacyclic (ZMod (4096 * 16)) 4 :=
    Cslib.Negacyclic.ofCoeffs ![1, 0, 1, 0]
  let A : Cslib.Negacyclic (ZMod (4096 * 16)) 4 :=
    Cslib.Negacyclic.ofCoeffs ![3, 5, 7, 11]
  let E : Cslib.Negacyclic (ZMod (4096 * 16)) 4 :=
    Cslib.Negacyclic.ofCoeffs ![1, 0, 0, 0]
  let W : Matrix (Fin 3) (Fin 5) ℤ :=
    Matrix.of fun j t => if j.val = t.val then 1 else 0
  let U : Matrix (Fin 3) (Fin 2) (ZMod 16) :=
    Matrix.of fun j k => if j.val = k.val then 1 else 0
  let D : Matrix (Fin 2) (Fin 5) (ZMod 16) :=
    Matrix.of fun k t => if k.val = t.val then 1 else 0
  let ksk : KeySwitchKey (4096 * 16) 4 4 16 :=
    ⟨fun i t => RLWECiphertext.encrypt S A 0 1
      (algebraMap (ZMod (4096 * 16)) _
        (LWE.Trapdoor.gadgetVector 16 t * S.coeffs i))⟩
  let decomp : ZMod (4096 * 16) → Fin 16 → ℤ := LWE.Trapdoor.scalarDecomp 16
  let encFn : Unit → (Fin 5 → ℤ) →
      ProbComp (Fin (numBlocks 5 4) → RLWECiphertext (4096 * 16) 4) :=
    fun _ x => pure fun i =>
      RLWECiphertext.encrypt S A E (4096 : ZMod (4096 * 16))
        (encodeInputBlock 5 4 (fun t => (x t : ZMod (4096 * 16))) i.val)
  let evalFn : Unit → (Fin (numBlocks 5 4) → RLWECiphertext (4096 * 16) 4) →
      (Fin (numBlocks 5 4) → RLWECiphertext (4096 * 16) 4) :=
    fun _ cts => fun _ =>
      packRotate decomp ksk (fun j =>
        encDotProduct (by omega : 0 < 4) cts (fun t => (W j t : ZMod (4096 * 16))))
  have hnbPos : 0 < numBlocks 5 4 := by
    have hcov := le_numBlocks_mul (d := 5) (N := 4) (by omega)
    omega
  let decEval : Cslib.Negacyclic (ZMod (4096 * 16)) 4 →
      (Fin (numBlocks 5 4) → RLWECiphertext (4096 * 16) 4) → Option (Fin 3 → ZMod 16) :=
    fun sk cts => some fun j =>
      ZMod.modulusSwitch 16 (((cts ⟨0, hnbPos⟩).phase sk).coeffs ⟨j.val, by omega⟩)
  let P : InteractiveHEProtocol Unit (Cslib.Negacyclic (ZMod (4096 * 16)) 4)
      (Fin 5 → ℤ) (Fin (numBlocks 5 4) → RLWECiphertext (4096 * 16) 4)
      (Fin 3 → ZMod 16) ((Fin 5 → ℤ) × (Fin 3 → ZMod 16)) :=
    { scheme :=
        { keyGen := pure ((), S)
          encrypt := encFn
          decrypt := fun _ _ => none }
      clientQuery := Prod.fst
      serverEval := evalFn
      plainEval := fun x j => (((W *ᵥ x) j : ℤ) : ZMod 16)
      decryptEval := decEval
      clientUpdate := fun st optY =>
        match optY with
        | none => st
        | some y => (st.1, splitLoraLinear y U D st.2 (fun t => (st.1 t : ZMod 16))) }
  let x₀ : Fin 5 → ℤ := ![1, 2, 3, 1, 1]
  refine ⟨P, (x₀, 0), ?_, ?_, ?_⟩
  · intro keys hkeys m c hc
    simp only [P, encFn, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hc
    subst hkeys
    subst hc
    simp only [P, decEval, evalFn, Option.some.injEq]
    ext j
    have hdecomp : ∀ u : ZMod (4096 * 16),
        ∑ t : Fin 16, (decomp u t : ZMod (4096 * 16)) * LWE.Trapdoor.gadgetVector 16 t = u := by
      intro u
      have h := LWE.Trapdoor.gadgetVector_dotProduct_scalarDecomp 16 u
      simpa [decomp, dotProduct, mul_comm] using h
    have hksk : ∀ i t, (ksk.entry i t).phase S =
        0 + algebraMap (ZMod (4096 * 16)) _
          (LWE.Trapdoor.gadgetVector 16 t * S.coeffs i) := by
      intro i t
      simp [ksk, RLWECiphertext.phase_encrypt]
    have hphase : ∀ i : Fin (numBlocks 5 4),
        (RLWECiphertext.encrypt S A E (4096 : ZMod (4096 * 16))
          (encodeInputBlock 5 4 (fun t => (m t : ZMod (4096 * 16))) i.val)).phase S =
        E + (4096 : ZMod (4096 * 16)) •
          encodeInputBlock 5 4 (fun t => (m t : ZMod (4096 * 16))) i.val := by
      intro i
      exact RLWECiphertext.phase_encrypt _ _ _ _ _
    have hpack := encVecMatMul_preModSwitch_phase (q := 4096 * 16) (dIn := 5) (dOut := 3)
      (N := 4) (l := 16) (by omega) (by omega) decomp (LWE.Trapdoor.gadgetVector 16) hdecomp
      S S (4096 : ZMod (4096 * 16)) ksk (fun _ _ => 0) hksk
      (W.map Int.cast) (fun t => (m t : ZMod (4096 * 16)))
      (fun i => RLWECiphertext.encrypt S A E (4096 : ZMod (4096 * 16))
        (encodeInputBlock 5 4 (fun t => (m t : ZMod (4096 * 16))) i.val))
      (fun _ => E) hphase
    have hcoeff := congrArg (fun poly : Cslib.Negacyclic (ZMod (4096 * 16)) 4 =>
      poly.coeffs ⟨j.val, by omega⟩) hpack
    simp only [Cslib.Negacyclic.coeffs_add, Cslib.Negacyclic.coeffs_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      j.isLt, ↓reduceDIte, smul_zero, Finset.sum_const_zero, zero_mul, sub_zero] at hcoeff
    have hnoise_le : ∀ j' : Fin 3,
        ∃ eInt : ℤ,
          (∑ i : Fin (numBlocks 5 4),
              (E * encodeWeightBlockRev 5 4
                (fun t => (W j' t : ZMod (4096 * 16))) i.val).coeffs ⟨4 - 1, by omega⟩) =
            (eInt : ZMod (4096 * 16)) ∧ 2 * |eInt| < (4096 : ℤ) := by
      intro j'
      let EInt : Cslib.Negacyclic ℤ 4 := Cslib.Negacyclic.ofCoeffs ![1, 0, 0, 0]
      let eInt : ℤ := ∑ i : Fin (numBlocks 5 4),
        (EInt * encodeWeightBlockRev 5 4 (W j') i.val).coeffs ⟨4 - 1, by omega⟩
      refine ⟨eInt, ?_, ?_⟩
      · have hEcast : E = negacyclicIntCast (4096 * 16) 4 EInt := by
          ext k; fin_cases k <;> simp [E, EInt, coeffs_negacyclicIntCast]
        have hWcast : ∀ i : ℕ,
            encodeWeightBlockRev 5 4 (fun t => (W j' t : ZMod (4096 * 16))) i =
              negacyclicIntCast (4096 * 16) 4 (encodeWeightBlockRev 5 4 (W j') i) := by
          intro i; ext k; simp only [coeffs_encodeWeightBlockRev, coeffs_negacyclicIntCast]
          split_ifs <;> simp
        simp only [eInt, Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hEcast, hWcast i.val, ← negacyclicIntCast_mul, coeffs_negacyclicIntCast]
      · have hbd := encDotProduct_noise_bound (dIn := 5) (N := 4) (by omega)
          (fun _ => EInt) (W j') (Be := 1) (Bw := 1) (by norm_num)
          (fun _ k => by fin_cases k <;> norm_num [EInt])
          (fun t => by simp only [W, Matrix.of_apply]; split_ifs <;> norm_num)
        change |eInt| ≤ (5 : ℤ) * 1 * 1 at hbd
        linarith
    obtain ⟨eInt, heCast, heLt⟩ := hnoise_le j
    have hWZ : ((W.map Int.cast) *ᵥ fun t => (m t : ZMod (4096 * 16))) j =
        (((W *ᵥ m) j : ℤ) : ZMod (4096 * 16)) := by
      simp [Matrix.mulVec, dotProduct]
    have hEq :
        ((packRotate decomp ksk (fun j' =>
            encDotProduct (by omega : 0 < 4)
              (fun i : Fin (numBlocks 5 4) =>
                RLWECiphertext.encrypt S A E (4096 : ZMod (4096 * 16))
                  (encodeInputBlock 5 4 (fun t => (m t : ZMod (4096 * 16))) i.val))
              (fun t => (W j' t : ZMod (4096 * 16))))).phase S).coeffs ⟨j.val, by omega⟩ =
          (((4096 : ℤ) * (W *ᵥ m) j + eInt : ℤ) : ZMod (4096 * 16)) := by
      have hsame : (fun j' => encDotProduct (by omega : 0 < 4)
            (fun i : Fin (numBlocks 5 4) =>
              RLWECiphertext.encrypt S A E (4096 : ZMod (4096 * 16))
                (encodeInputBlock 5 4 (fun t => (m t : ZMod (4096 * 16))) i.val))
            ((W.map Int.cast) j')) =
          (fun j' => encDotProduct (by omega : 0 < 4)
            (fun i : Fin (numBlocks 5 4) =>
              RLWECiphertext.encrypt S A E (4096 : ZMod (4096 * 16))
                (encodeInputBlock 5 4 (fun t => (m t : ZMod (4096 * 16))) i.val))
            (fun t => (W j' t : ZMod (4096 * 16)))) := by rfl
      rw [← hsame, hcoeff, hWZ]
      push_cast
      rw [← heCast]
      rfl
    rw [hEq]
    exact decode_exact_of_noise_lt (p := 16) (Δ := 4096) (by omega) (by omega)
      ((W *ᵥ m) j) eInt heLt
  · intro h0
    have hval := congrFun h0 ⟨0, by omega⟩
    simp only [P, W, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply,
      Pi.zero_apply] at hval
    norm_num at hval
    exact absurd hval (by decide)
  · intro h0
    have hval := congrFun h0 ⟨0, by omega⟩
    simp only [InteractiveHEProtocol.cleartextTrajectory, P, splitLoraLinear_coord, W, U, D, x₀,
      Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, Matrix.of_apply,
      Pi.zero_apply] at hval
    norm_num at hval
    exact absurd hval (by decide)

end Papers.arxiv_2505_07329
