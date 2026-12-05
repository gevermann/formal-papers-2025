module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikas Srivastava, Debasish Roy, Sihem
   Mesnager, Nibedita Kundu, Sumit Kumar Debnath, Sourav Mukhopadhyay, "A Post-Quantum Secure
   End-to-End Verifiable E-Voting Protocol Based on Multivariate Polynomials", arXiv:2512.17613,
   https://arxiv.org/abs/2512.17613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2512_17613.CollusionSecurity
public import Papers.arxiv_2512_17613.MaliciousCCAndVC
public import Papers.arxiv_2512_17613.MaliciousPO
public import Papers.arxiv_2512_17613.MaliciousVoterAndOutsider
import CslibFrontier.Probability.PMF.Uniform

/-!
# Unconditional Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, unconditional, non-degenerate intended-domain inhabitants over
the binary field `ZMod 2` (characteristic two, `main.tex:110, 201`) and `3` candidates (`Fin 3`)
witnessing joint satisfiability of every custom structure and headline theorem in the
formalization:

* `witnessMQSystem`: a nonlinear `MQSystem (ZMod 2) 4 2` (`nId = 2`, `nRand = 2`, `mP = 2`) with
  nonzero quadratic part (`witnessMQSystem_nontrivial`).
* `witnessMQEncryptionTrapdoor` and `witnessMQSignatureTrapdoor`: genuine nonlinear degree-2
  Feistel trapdoors over `(ZMod 2)^3` with nontrivial `AffineEquiv` masks, proving both
  `PKE.Correct` and `Signature.Scheme.Correct` and witnessing
  `deterministic_pke_cpaAdvantage_eq_one` (`witness_deterministic_pke_breaks_cpa`).
* `witnessPQEVot`: a concrete `PQEVot` instance over `ZMod 2` and `Fin 3` candidates with
  randomized `PKE`, message-binding `Signature.Scheme`, and `Commitment.Scheme`, proving
  `witnessPQEVot.Correct` unconditionally (`witnessPQEVot_correct`) and executing the full
  end-to-end election pipeline (`witness_e2e_election_fin3`).
* `witness_theorem_1_perfect_hiding_fin3`: a concrete modular commitment on `Fin 3` whose
  malicious `PO` guessing probability is identically `1 / 3`.
* `witness_theorem_5_abstention_flips_tie`: a concrete `3`-registered-voter, `3`-candidate
  election with `2` honest ballots (`1–1` tie) and `1` abstaining voter in which colluding
  `(PO, VC, CC)` inject `1` valid fake ballot that passes all public checks while changing the
  tally to `2–1`.

## Main results

* `Papers.arxiv_2512_17613.witnessMQSystem_nontrivial`
* `Papers.arxiv_2512_17613.witnessMQEncryptionTrapdoor_toPKE_correct`
* `Papers.arxiv_2512_17613.witness_deterministic_pke_breaks_cpa`
* `Papers.arxiv_2512_17613.witnessMQSignatureTrapdoor_toSignatureScheme_correct`
* `Papers.arxiv_2512_17613.witnessPQEVot_correct`
* `Papers.arxiv_2512_17613.witness_e2e_election_fin3`
* `Papers.arxiv_2512_17613.witness_theorem_1_perfect_hiding_fin3`
* `Papers.arxiv_2512_17613.witness_theorem_5_abstention_flips_tie`
-/

public section

namespace Papers.arxiv_2512_17613

open Cslib Cslib.Crypto Cslib.Probability

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Concrete Nonlinear MQ System Over `ZMod 2` (`nId = 2`, `nRand = 2`, `mP = 2`) -/

/-- Coefficient matrices for a nonlinear `4`-variable, `2`-equation MQ system over `ZMod 2`:
`Q₀(x) = x₀ x₂ + x₁ x₃`, `Q₁(x) = x₀ x₃ + x₁ x₂`. -/
def witnessMQMatrices : Fin 2 → Matrix (Fin 4) (Fin 4) (ZMod 2)
  | ⟨0, _⟩ => Matrix.of fun i j =>
      if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun i j =>
      if (i.val = 0 ∧ j.val = 3) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0

/-- Linear part `(x₀, x₁, x₂, x₃) ↦ (x₀, x₃)` over `ZMod 2`. -/
def witnessMQLin : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun x := ![x 0, x 3]
  map_add' x y := by
    ext i; fin_cases i <;> simp
  map_smul' c x := by
    ext i; fin_cases i <;> simp

/-- Concrete inhomogeneous multivariate quadratic system `P : (ZMod 2)^4 → (ZMod 2)^2`
(`p₀(x) = x₀ x₂ + x₁ x₃ + x₀ + 1`, `p₁(x) = x₀ x₃ + x₁ x₂ + x₃`). -/
def witnessMQSystem : MQSystem (ZMod 2) 4 2 where
  quad := MultivariateQuadraticMap.ofMatrices witnessMQMatrices
  lin := witnessMQLin
  const := ![1, 0]

/-- Non-degeneracy witness: `witnessMQSystem` has a genuinely nonzero quadratic part and takes
distinct outputs on distinct inputs (`![1, 0, 0, 0]` vs. `![0, 0, 0, 0]`). -/
theorem witnessMQSystem_nontrivial :
    witnessMQSystem.quad ≠ 0 ∧
      witnessMQSystem.eval ![1, 0, 0, 0] ≠ witnessMQSystem.eval ![0, 0, 0, 0] := by
  constructor
  · intro h0
    have hval := congrFun (congrArg (fun q => q ![1, 0, 1, 0]) h0) 0
    have hne : witnessMQSystem.quad ![1, 0, 1, 0] 0 = 1 := by decide
    simp [hne] at hval
  · intro heq
    have h0 := congrFun heq 0
    have h1 : witnessMQSystem.eval ![1, 0, 0, 0] 0 = 0 := by decide
    have h2 : witnessMQSystem.eval ![0, 0, 0, 0] 0 = 1 := by decide
    rw [h1, h2] at h0
    exact zero_ne_one h0

/-! ### 2. Concrete Nonlinear Feistel Trapdoor `MQE` and `MQS` Over `(ZMod 2)^3` -/

/-- Coefficient matrices for the degree-2 Feistel central map `(w₀, w₁, w₂) ↦ (0, 0, w₀ w₁)`
over `ZMod 2`. -/
def feistelQuadMatrices (k : Fin 3) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  if k.val = 2 then Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0 else 0

/-- Central nonlinear multivariate quadratic involution `F(w₀, w₁, w₂) = (w₀, w₁, w₂ + w₀ w₁)`
over `ZMod 2`. -/
def feistelCentralSystem : MQSystem (ZMod 2) 3 3 where
  quad := MultivariateQuadraticMap.ofMatrices feistelQuadMatrices
  lin := LinearMap.id
  const := 0

/-- Evaluation formula for `feistelCentralSystem`. -/
private theorem feistelCentralSystem_eval (w : Fin 3 → ZMod 2) :
    feistelCentralSystem.eval w = ![w 0, w 1, w 2 + w 0 * w 1] := by
  ext i
  rw [feistelCentralSystem, MQSystem.eval_mk]
  fin_cases i
  · simp [feistelQuadMatrices]
  · simp [feistelQuadMatrices]
  · simp [feistelQuadMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- `feistelCentralSystem.eval` is an exact involution in characteristic two (`2 = 0`). -/
theorem feistelCentralSystem_involutive (w : Fin 3 → ZMod 2) :
    feistelCentralSystem.eval (feistelCentralSystem.eval w) = w := by
  rw [feistelCentralSystem_eval, feistelCentralSystem_eval]
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons]
    have hchar : w 0 * w 1 + w 0 * w 1 = 0 := by
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [← two_mul, h2, zero_mul]
    rw [add_assoc, hchar, add_zero]
    rfl

/-- Non-identity affine translation `x ↦ x + (1, 0, 1)` on `(ZMod 2)^3`. -/
def witnessAffineShift : (Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2) :=
  AffineEquiv.constVAdd (ZMod 2) (Fin 3 → ZMod 2) (![1, 0, 1] : Fin 3 → ZMod 2)

/-- Non-identity linear involution swapping coordinates `0` and `1` on `(ZMod 2)^3`. -/
def witnessLinearSwap : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun x := ![x 1, x 0, x 2]
  invFun x := ![x 1, x 0, x 2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Concrete nonlinear `MQEncryptionTrapdoor` over `(ZMod 2)^3` with nontrivial affine masks
`L = witnessAffineShift` and `T = witnessLinearSwap.toAffineEquiv`. -/
def witnessMQEncryptionTrapdoor : MQEncryptionTrapdoor (ZMod 2) 3 3 where
  outerAffine := witnessAffineShift
  innerAffine := witnessLinearSwap.toAffineEquiv
  central := feistelCentralSystem.eval
  centralInv := feistelCentralSystem.eval
  central_left_inv := feistelCentralSystem_involutive

/-- The `PKE` induced by `witnessMQEncryptionTrapdoor` satisfies `PKE.Correct`. -/
theorem witnessMQEncryptionTrapdoor_toPKE_correct :
    (MQEncryptionTrapdoor.toPKE (pure witnessMQEncryptionTrapdoor)).Correct :=
  MQEncryptionTrapdoor.toPKE_correct (pure witnessMQEncryptionTrapdoor)

/-- Concrete witness of `deterministic_pke_cpaAdvantage_eq_one` on `witnessMQEncryptionTrapdoor`:
plain deterministic `MQE.Enc(x) = P(x)` has IND-CPA advantage `1` on distinct messages
`![0, 0, 0] ≠ ![1, 1, 0]`. -/
theorem witness_deterministic_pke_breaks_cpa :
    ∃ A : TwoStage ((Fin 3 → ZMod 2) → (Fin 3 → ZMod 2))
        (MessagePair (Fin 3 → ZMod 2)) (Fin 3 → ZMod 2) Bool
        ((Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)),
      Experiment.advantage
        ((MQEncryptionTrapdoor.toPKE (pure witnessMQEncryptionTrapdoor)).cpaExperiment
          (fun _ _ _ => true) A false)
        ((MQEncryptionTrapdoor.toPKE (pure witnessMQEncryptionTrapdoor)).cpaExperiment
          (fun _ _ _ => true) A true) = 1 :=
  deterministic_pke_cpaAdvantage_eq_one
    (MQEncryptionTrapdoor.toPKE (pure witnessMQEncryptionTrapdoor))
    (fun pk x => pk x) (fun _ _ _ => true)
    (MQEncryptionTrapdoor.toPKE_encrypt (pure witnessMQEncryptionTrapdoor))
    witnessMQEncryptionTrapdoor_toPKE_correct
    (m₀ := ![0, 0, 0]) (m₁ := ![1, 1, 0])
    (by decide) (fun _ _ => rfl)

/-- Concrete nonlinear `MQSignatureTrapdoor` over `(ZMod 2)^3` whose public verification key is
an explicit masked `MQSystem (ZMod 2) 3 3`. -/
def witnessMQSignatureTrapdoor : MQSignatureTrapdoor (ZMod 2) 3 3 where
  outerAffine := witnessAffineShift
  innerAffine := witnessLinearSwap.toAffineEquiv
  central := feistelCentralSystem
  centralPreimage y := pure (feistelCentralSystem.eval y)
  centralPreimage_spec y z hz := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact feistelCentralSystem_involutive y

/-- The `Signature.Scheme` induced by `witnessMQSignatureTrapdoor` satisfies
`Signature.Scheme.Correct`. -/
theorem witnessMQSignatureTrapdoor_toSignatureScheme_correct :
    (MQSignatureTrapdoor.toSignatureScheme (pure witnessMQSignatureTrapdoor)).Correct :=
  MQSignatureTrapdoor.toSignatureScheme_correct (pure witnessMQSignatureTrapdoor)

/-! ### 3. Concrete Non-Degenerate `PQEVot` Election Instance (`ZMod 2`, `Fin 3` Candidates) -/

/-- Simple randomized salted `PKE` on any message type `M`: draws a fresh random salt in `Fin 4`
so encryption is genuinely probabilistic while decryption strips the salt. -/
def saltedPKE (M : Type) : PKE (Fin 4) (Fin 4) M (M × Fin 4) where
  keyGen := (fun k => (k, k)) <$> ProbComp.unifFin 3
  encrypt _ m := (fun r => (m, r)) <$> ProbComp.unifFin 3
  decrypt _ c := some c.1

/-- Correctness of `saltedPKE`. -/
theorem saltedPKE_correct (M : Type) : (saltedPKE M).Correct := by
  intro keys _ m c hc
  simp only [saltedPKE, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
  obtain ⟨r, -, rfl⟩ := hc
  rfl

/-- Concrete keyed signature scheme over any message type `M` with `[DecidableEq M]`:
key pair `(k, k)` with `k : Fin 4`, signature `(k, m)`, verified by exact match. -/
def keyedSigScheme (M : Type) [DecidableEq M] :
    Signature.Scheme (Fin 4) (Fin 4) M (Fin 4 × M) where
  keyGen := (fun k => (k, k)) <$> ProbComp.unifFin 3
  sign sk m := pure (sk, m)
  verify pk m sig := decide (sig = (pk, m))

/-- Correctness of `keyedSigScheme`. -/
theorem keyedSigScheme_correct (M : Type) [DecidableEq M] : (keyedSigScheme M).Correct := by
  intro keys hkeys m sig hsig
  simp only [keyedSigScheme, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨k, -, rfl⟩ := hkeys
  simp only [keyedSigScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
  subst hsig
  simp [keyedSigScheme]

/-- Concrete perfectly-hiding modular commitment scheme on `Fin 3` (`commit _ m` samples uniform
`r : Fin 3` and returns `((m + r : Fin 3), r)`). -/
def modThreeCommitment : Commitment.Scheme Unit (Fin 3) (Fin 3) (Fin 3) where
  keyGen := pure ()
  commit _ m := (fun r => (m + r, r)) <$> ProbComp.unifFin 2
  verify _ m c r := decide (c = m + r)

/-- Correctness of `modThreeCommitment`. -/
theorem modThreeCommitment_correct : modThreeCommitment.Correct := by
  intro _ _ m c r hcr
  simp only [modThreeCommitment, ProbComp.eval_map, PMF.mem_support_map_iff] at hcr
  obtain ⟨r', -, heq⟩ := hcr
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  simp [modThreeCommitment]

/-- `modThreeCommitment` is perfectly hiding at every key `()`. -/
theorem modThreeCommitment_perfectlyHidingAt : modThreeCommitment.PerfectlyHidingAt () := by
  intro m₀ m₁
  have hUnif (m : Fin 3) :
      ProbComp.eval (modThreeCommitment.commitment () m) = PMF.uniformOfFintype (Fin 3) := by
    simp only [Commitment.Scheme.commitment, modThreeCommitment, Functor.map_map, ProbComp.eval_map,
      ProbComp.eval_unifFin]
    exact PMF.uniformOfFintype_map_equiv (Equiv.addLeft m)
  rw [hUnif m₀, hUnif m₁]

/-- **Unconditional non-degenerate Theorem 1 witness (`Fin 3` candidates)**: under
`modThreeCommitment`, every malicious `Poll-Officer` adversary guesses the voter's candidate
index `j : Fin 3` with probability identically `1 / 3`. -/
theorem witness_theorem_1_perfect_hiding_fin3 {σ : Type}
    (A : MaliciousPOAdversary Unit (Fin 4) (Fin 4) (Fin 3) (Fin 3) σ 3) :
    (Experiment.succProbability
        (poCandidateGuessExperiment modThreeCommitment
          (keyedSigScheme (POMessage (Fin 3) (Fin 3) Unit)) 2 A) : ℝ) = 1 / 3 := by
  have h := theorem_1_malicious_po_perfect_hiding modThreeCommitment
    (keyedSigScheme (POMessage (Fin 3) (Fin 3) Unit)) (pure 0) 2
    (fun ck _ => by cases ck; exact modThreeCommitment_perfectlyHidingAt) A
  norm_num at h
  exact h

/-- Message digest into `(ZMod 2)^2` for `Poll-Officer` signatures in `witnessPQEVot`. -/
def witnessPODigest {EVCT : Type} : POMessage (Fin 3) (Fin 3) EVCT → (Fin 2 → ZMod 2)
  | .ballot j c => ![(j.val : ZMod 2), (c.val : ZMod 2)]
  | .receipt _ => ![1, 1]

/-- Concrete non-degenerate `PQEVot` protocol instance over `ZMod 2`, `nId = 2`, `nRand = 2`,
`mP = 2`, and `3` candidates (`Fin 3`), using `witnessMQSystem`, randomized `saltedPKE`,
message-binding keyed signatures, and `modThreeCommitment`, satisfying all seven obligations of
`PQEVot.Correct`. -/
def witnessPQEVot :
    PQEVot (ZMod 2) 2 2 2 (Fin 3) ℕ (Fin 4) (Fin 4) (Fin 4) (Fin 4) Unit (Fin 3) (Fin 3)
      (Fin 4 × (Fin 2 → ZMod 2))
      (((Fin 2 → ZMod 2) ⊕ (Ticket (ZMod 2) 2 (Fin 4 × (Fin 2 → ZMod 2)) × ℕ)) × Fin 4)
      ((ObliviousSig (Fin 4 × (Fin 2 → ZMod 2)) (Fin 3) (Fin 3) × Fin 3) × Fin 4)
      ((Ticket (ZMod 2) 2 (Fin 4 × (Fin 2 → ZMod 2)) ×
        ((ObliviousSig (Fin 4 × (Fin 2 → ZMod 2)) (Fin 3) (Fin 3) × Fin 3) × Fin 4)) × Fin 4)
    where
  sampleMQ := pure witnessMQSystem
  pkeRC :=
    { keyGen := (fun k => (k, k)) <$> ProbComp.unifFin 3
      encrypt _ m := (fun r => (Sum.inl m, r)) <$> ProbComp.unifFin 3
      decrypt _ c := match c.1 with | Sum.inl m => some m | Sum.inr _ => none }
  pkePO :=
    { keyGen := (fun k => (k, k)) <$> ProbComp.unifFin 3
      encrypt _ m := (fun r => (Sum.inr m, r)) <$> ProbComp.unifFin 3
      decrypt _ c := match c.1 with | Sum.inr m => some m | Sum.inl _ => none }
  pkeCC := saltedPKE (ObliviousSig (Fin 4 × (Fin 2 → ZMod 2)) (Fin 3) (Fin 3) × Fin 3)
  pkeVC := saltedPKE (Ticket (ZMod 2) 2 (Fin 4 × (Fin 2 → ZMod 2)) ×
    ((ObliviousSig (Fin 4 × (Fin 2 → ZMod 2)) (Fin 3) (Fin 3) × Fin 3) × Fin 4))
  sigRC := keyedSigScheme (Fin 2 → ZMod 2)
  sigPO :=
    { keyGen := (fun k => (k, k)) <$> ProbComp.unifFin 3
      sign sk m := pure (sk, witnessPODigest m)
      verify pk m sig := decide (sig = (pk, witnessPODigest m)) }
  sigCC :=
    { keyGen := (fun k => (k, k)) <$> ProbComp.unifFin 3
      sign sk b := pure (sk, ![(b.1.2.val : ZMod 2), (b.1.1.comm.val : ZMod 2)])
      verify pk b sig :=
        decide (sig = (pk, ![(b.1.2.val : ZMod 2), (b.1.1.comm.val : ZMod 2)])) }
  sigVC :=
    { keyGen := (fun k => (k, k)) <$> ProbComp.unifFin 3
      sign sk ev := pure (sk, ev.1.1.pseudonym)
      verify pk ev sig := decide (sig = (pk, ev.1.1.pseudonym)) }
  commitScheme := modThreeCommitment

/-- **Unconditional joint non-vacuity of `PQEVot.Correct`**: all seven correctness obligations of
`PQEVot.Correct` hold simultaneously on the non-degenerate `ZMod 2` / `Fin 3` instance
`witnessPQEVot`. -/
theorem witnessPQEVot_correct : witnessPQEVot.Correct where
  pkePO := by
    intro _ _ m c hc
    simp only [witnessPQEVot, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
    obtain ⟨r, -, rfl⟩ := hc
    rfl
  pkeCC := saltedPKE_correct _
  pkeVC := saltedPKE_correct _
  sigRC := keyedSigScheme_correct _
  sigPO := by
    intro keys hkeys _ sig hsig
    simp only [witnessPQEVot, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
    obtain ⟨k, -, rfl⟩ := hkeys
    simp only [witnessPQEVot, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    simp [witnessPQEVot]
  sigVC := by
    intro keys hkeys _ sig hsig
    simp only [witnessPQEVot, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
    obtain ⟨k, -, rfl⟩ := hkeys
    simp only [witnessPQEVot, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    simp [witnessPQEVot]
  commit := modThreeCommitment_correct

/-- **Unconditional non-degenerate E2E election witness (`Fin 3` candidates)**: executes
Preparation, Registration, Voting (cast-as-intended), Verification (recorded-as-cast), and Tally
(tallied-as-recorded) end-to-end on `witnessPQEVot` for a concrete voter identity `![1, 0]` and
choice `2 : Fin 3`. -/
theorem witness_e2e_election_fin3 :
    ∃ (pp : PQEVot.PublicParams (ZMod 2) 2 2 2 (Fin 4) (Fin 4) Unit)
      (sk : PQEVot.SecretKeys (Fin 4) (Fin 4))
      (ticket : Ticket (ZMod 2) 2 (Fin 4 × (Fin 2 → ZMod 2)))
      (ballot : (ObliviousSig (Fin 4 × (Fin 2 → ZMod 2)) (Fin 3) (Fin 3) × Fin 3) × Fin 4)
      (ev : (Ticket (ZMod 2) 2 (Fin 4 × (Fin 2 → ZMod 2)) ×
        ((ObliviousSig (Fin 4 × (Fin 2 → ZMod 2)) (Fin 3) (Fin 3) × Fin 3) × Fin 4)) × Fin 4)
      (stVC : PQEVot.VotCenterState (ZMod 2) 2 (Fin 4 × (Fin 2 → ZMod 2))
        ((ObliviousSig (Fin 4 × (Fin 2 → ZMod 2)) (Fin 3) (Fin 3) × Fin 3) × Fin 4)),
      (pp, sk) ∈ (ProbComp.eval witnessPQEVot.preparationPhase).support ∧
      witnessPQEVot.ticketValid pp ticket = true ∧
      witnessPQEVot.vcVerifyAndPublish pp sk.skEncVC ⟨[], []⟩ ev = some (ballot, stVC) ∧
      PQEVot.voterCheckRecorded stVC.bulletinBoard ballot = true ∧
      witnessPQEVot.computeTally pp sk.skEncCC stVC.bulletinBoard 2 = 1 ∧
      witnessPQEVot.computeTally pp sk.skEncCC stVC.bulletinBoard 0 = 0 ∧
      witnessPQEVot.publicVerifyTally pp sk.skEncCC stVC.bulletinBoard
        (fun cand => ([2] : List (Fin 3)).count cand) = true := by
  obtain ⟨⟨pp, sk⟩, hPrep⟩ := (ProbComp.eval witnessPQEVot.preparationPhase).support_nonempty
  obtain ⟨resReg, hReg⟩ :=
    (ProbComp.eval (witnessPQEVot.registerVoter (fun _ => true) pp sk.skSigRC ⟨[], []⟩
      ![1, 0] ![0, 1])).support_nonempty
  obtain ⟨ticket, _, rfl, -, hTick, -⟩ :=
    witnessPQEVot.registration_correct witnessPQEVot_correct hPrep (fun _ => true) ⟨[], []⟩
      ![1, 0] ![0, 1] rfl (by simp) hReg
  obtain ⟨resCast, hCast⟩ :=
    (ProbComp.eval (witnessPQEVot.castBallot pp sk.skSigPO ticket id 2)).support_nonempty
  obtain ⟨out, rfl, hDecCC, hDecVC, -⟩ :=
    witnessPQEVot.castAsIntended_correct witnessPQEVot_correct hPrep ticket id 2 hCast
  obtain ⟨stVC, hVC, hRec⟩ :=
    witnessPQEVot.recordedAsCast_correct pp sk.skEncVC ⟨[], []⟩ ticket out.ballotCT out.castVoteCT
      hDecVC hTick (by simp)
  obtain ⟨_, -, -, -, hstVC⟩ :=
    (witnessPQEVot.vcVerifyAndPublish_eq_some_iff pp sk.skEncVC ⟨[], []⟩ out.castVoteCT
      out.ballotCT stVC).mp hVC
  have hBB : stVC.bulletinBoard = [out.ballotCT] := by rw [hstVC]
  have hMatch : List.Forall₂
      (fun b c => witnessPQEVot.decryptAndVerifyBallot pp sk.skEncCC b = some c)
      stVC.bulletinBoard [2] := by
    rw [hBB]
    exact List.Forall₂.cons hDecCC List.Forall₂.nil
  obtain ⟨hCount, hPub⟩ :=
    witnessPQEVot.talliedAsRecorded_correct pp sk.skEncCC stVC.bulletinBoard [2] hMatch
  exact ⟨pp, sk, ticket, out.ballotCT, out.castVoteCT, stVC, hPrep, hTick, hVC, hRec,
    by rw [hCount 2]; decide, by rw [hCount 0]; decide, hPub⟩

/-- Concrete non-degenerate witness of the **Theorem 5 abstention-gap counterexample**
(`main.tex:329`): on `witnessPQEVot` with `3` registered voters (publishing `3` certified
pseudonyms), `2` honest ballots forming a `1–1` tie between candidates `0` and `1` (and `1`
abstaining voter), colluding `(PO, VC, CC)` inject `1` valid fake ballot for candidate `0` that
passes every public Verification and Tally check while flipping the tally from `1–1` to `2–1`. -/
theorem witness_theorem_5_abstention_flips_tie :
    ∃ (pp : PQEVot.PublicParams (ZMod 2) 2 2 2 (Fin 4) (Fin 4) Unit)
      (sk : PQEVot.SecretKeys (Fin 4) (Fin 4))
      (certifiedPseudonyms : List (Fin 2 → ZMod 2))
      (honestBB : List ((ObliviousSig (Fin 4 × (Fin 2 → ZMod 2)) (Fin 3) (Fin 3) × Fin 3) × Fin 4))
      (bFake : (ObliviousSig (Fin 4 × (Fin 2 → ZMod 2)) (Fin 3) (Fin 3) × Fin 3) × Fin 4),
      (pp, sk) ∈ (ProbComp.eval witnessPQEVot.preparationPhase).support ∧
      certifiedPseudonyms.length = 3 ∧
      honestBB.length = 2 ∧
      witnessPQEVot.computeTally pp sk.skEncCC honestBB 0 = 1 ∧
      witnessPQEVot.computeTally pp sk.skEncCC honestBB 1 = 1 ∧
      (∀ b ∈ honestBB, PQEVot.voterCheckRecorded (bFake :: honestBB) b = true) ∧
      (bFake :: honestBB).length ≤ certifiedPseudonyms.length ∧
      witnessPQEVot.publicVerifyTally pp sk.skEncCC (bFake :: honestBB)
        (witnessPQEVot.computeTally pp sk.skEncCC (bFake :: honestBB)) = true ∧
      witnessPQEVot.computeTally pp sk.skEncCC (bFake :: honestBB) 0 = 2 ∧
      witnessPQEVot.computeTally pp sk.skEncCC (bFake :: honestBB) 1 = 1 := by
  obtain ⟨⟨pp, sk⟩, hPrep⟩ := (ProbComp.eval witnessPQEVot.preparationPhase).support_nonempty
  have hKeys := witnessPQEVot.mem_support_preparationPhase hPrep
  have hECC := hKeys.2.1
  have hSPO := hKeys.2.2.2.2.1
  have hCK := hKeys.2.2.2.2.2.2
  -- Two honest ballots: one for candidate 0, one for candidate 1
  obtain ⟨⟨c₀, r₀⟩, hcr₀⟩ :=
    (ProbComp.eval (witnessPQEVot.commitScheme.commit pp.commitKey 0)).support_nonempty
  obtain ⟨σ₀, hσ₀⟩ :=
    (ProbComp.eval (witnessPQEVot.sigPO.sign sk.skSigPO (.ballot 0 c₀))).support_nonempty
  obtain ⟨b₀, hb₀⟩ :=
    (ProbComp.eval (witnessPQEVot.pkeCC.encrypt pp.pkEncCC (⟨σ₀, c₀, r₀⟩, 0))).support_nonempty
  obtain ⟨⟨c₁, r₁⟩, hcr₁⟩ :=
    (ProbComp.eval (witnessPQEVot.commitScheme.commit pp.commitKey 1)).support_nonempty
  obtain ⟨σ₁, hσ₁⟩ :=
    (ProbComp.eval (witnessPQEVot.sigPO.sign sk.skSigPO (.ballot 1 c₁))).support_nonempty
  obtain ⟨b₁, hb₁⟩ :=
    (ProbComp.eval (witnessPQEVot.pkeCC.encrypt pp.pkEncCC (⟨σ₁, c₁, r₁⟩, 1))).support_nonempty
  have hDec₀ : witnessPQEVot.decryptAndVerifyBallot pp sk.skEncCC b₀ = some 0 :=
    witnessPQEVot.decryptAndVerifyBallot_eq_some_of_decrypt pp sk.skEncCC b₀ ⟨σ₀, c₀, r₀⟩ 0
      (witnessPQEVot_correct.pkeCC (pp.pkEncCC, sk.skEncCC) hECC _ b₀ hb₀)
      (witnessPQEVot.verifyObliviousSig_eq_true_of_verify pp 0 ⟨σ₀, c₀, r₀⟩
        (witnessPQEVot_correct.commit pp.commitKey hCK 0 c₀ r₀ hcr₀)
        (witnessPQEVot_correct.sigPO (pp.pkSigPO, sk.skSigPO) hSPO _ σ₀ hσ₀))
  have hDec₁ : witnessPQEVot.decryptAndVerifyBallot pp sk.skEncCC b₁ = some 1 :=
    witnessPQEVot.decryptAndVerifyBallot_eq_some_of_decrypt pp sk.skEncCC b₁ ⟨σ₁, c₁, r₁⟩ 1
      (witnessPQEVot_correct.pkeCC (pp.pkEncCC, sk.skEncCC) hECC _ b₁ hb₁)
      (witnessPQEVot.verifyObliviousSig_eq_true_of_verify pp 1 ⟨σ₁, c₁, r₁⟩
        (witnessPQEVot_correct.commit pp.commitKey hCK 1 c₁ r₁ hcr₁)
        (witnessPQEVot_correct.sigPO (pp.pkSigPO, sk.skSigPO) hSPO _ σ₁ hσ₁))
  let certifiedPseudonyms : List (Fin 2 → ZMod 2) := [![0, 0], ![1, 0], ![0, 1]]
  let honestBB := [b₀, b₁]
  have hTally0 : witnessPQEVot.computeTally pp sk.skEncCC honestBB 0 = 1 := by
    rw [witnessPQEVot.computeTally_cons_some pp sk.skEncCC [b₁] b₀ 0 0 hDec₀,
      witnessPQEVot.computeTally_cons_some pp sk.skEncCC [] b₁ 1 0 hDec₁]
    simp
  have hTally1 : witnessPQEVot.computeTally pp sk.skEncCC honestBB 1 = 1 := by
    rw [witnessPQEVot.computeTally_cons_some pp sk.skEncCC [b₁] b₀ 0 1 hDec₀,
      witnessPQEVot.computeTally_cons_some pp sk.skEncCC [] b₁ 1 1 hDec₁]
    simp
  obtain ⟨bFake, hRec, hLen, hDecFake, hPub, hCount0⟩ :=
    witnessPQEVot.theorem_5_collusion_abstention_stuffing_counterexample
      witnessPQEVot_correct hPrep certifiedPseudonyms honestBB (by simp [certifiedPseudonyms,
        honestBB]) 0
  have hCount1 : witnessPQEVot.computeTally pp sk.skEncCC (bFake :: honestBB) 1 = 1 := by
    rw [witnessPQEVot.computeTally_cons_some pp sk.skEncCC honestBB bFake 0 1 hDecFake, hTally1]
    simp
  exact ⟨pp, sk, certifiedPseudonyms, honestBB, bFake, hPrep, rfl, rfl, hTally0, hTally1, hRec,
    hLen, hPub, by rw [hCount0, hTally0], hCount1⟩

end Papers.arxiv_2512_17613
