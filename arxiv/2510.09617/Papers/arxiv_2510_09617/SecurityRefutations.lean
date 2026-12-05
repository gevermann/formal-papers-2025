module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii A. Gerasimov, "ChipmunkRing: A
   Practical Post-Quantum Ring Signature Scheme for Blockchain Applications", arXiv:2510.09617,
   https://arxiv.org/abs/2510.09617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09617.AcornZK
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ChipmunkRing: Case-2 Refutations of EUF-CMA Unforgeability and Ring Anonymity

This module formally refutes (under standard Lean axioms, retaining all standing and local
hypotheses of `arXiv:2510.09617`) the unforgeability and ring-anonymity security theorems of
Sections 4.4 and 6.2 (`main.tex:412-425, 644-677`):

1. **Theorem 1 (EUF-CMA Unforgeability, `main.tex:644-663`)** — **Refuted**:
   Chipmunk HOTS signs a digest `c` via the affine equation `σ = s₀ · H(c) + s₁` (Equation (4),
   `main.tex:168`), and Algorithm 2 (`main.tex:215`) outputs `σ_chip = chipmunk_sign(sk_π, c)`
   directly. Two signing-oracle queries yielding challenges `c₁, c₂` with invertible difference
   `H(c₁) - H(c₂) ∈ R_qˣ` allow exact recovery of `(s₀, s₁)` in three ring operations
   (`hots_two_signature_key_recovery`) and universal forgery on any unqueried message `M*`
   passing all checks of Algorithm 3 (`chipmunkRing_two_query_forgery`). In the random oracle
   model on the paper's exact parameters (`n = 512, q = 3,168,257`), the unit probability is
   `((q - 1) / q)^512 > 0.9998` (`chipmunkRq_two_query_rom_forgery_prob_gt`), and across any
   asymptotic family with `2 * n(λ) ≤ q(λ)`, the 2-query advantage stays `≥ 1/2` and is not
   `Cslib.Crypto.Negligible` (`not_negligible_two_query_forgery_prob`).

2. **Theorem 2 (Computational Anonymity, `main.tex:665-677`), Strong Anonymity (Definition 5,
   `main.tex:63`), and the overall ring-anonymity clause of Theorem 5 (`main.tex:412-425`)** —
   **Refuted**:
   Because Algorithm 2 embeds the raw core HOTS signature `σ_chip = s_{0,π} · H(c) + s_{1,π}`
   in the ring signature and Algorithm 3 (`main.tex:245`) verifies `σ_chip` against the ring
   public keys, the deterministic distinguisher `chipmunkRingIdentifySigner` simply evaluates
   `hotsVerify` on `ring i`. It accepts the true signer with probability `1`, achieves
   distinguishing advantage `1` on verification-distinct keys
   (`chipmunkRing_anonymity_advantage_one`), collapses the anonymity set to the singleton `{π}`
   of size `1 < k` (`chipmunkRing_anonymitySet_singleton`, `chipmunkRing_not_strong_anonymity`),
   and achieves expected distinguishing advantage `1 - 1 / |ChipmunkRq| > 1 / 2` (not
   `Cslib.Crypto.Negligible`) even over independently uniformly sampled secret keys
   (`chipmunkRing_not_computationally_anonymous`).

3. **Unconditional Non-Degenerate Joint-Hypothesis Witness**
   (`chipmunkRing_standing_hypotheses_nonvacuity`): simultaneously inhabits valid `HasSmallCoeffs 1`
   keypairs on the exact Chipmunk parameters (`n = 512, q = 3,168,257`, ring size `k = 4`),
   honest verification, 2-query EUF-CMA forgery on a fresh message, signer-identification
   advantage `1`, and failure of strong anonymity.

## Main definitions

- `hotsRecoverSecret`: explicit linear key-recovery extractor from two HOTS signatures.
- `chipmunkRingTwoQueryForger`: explicit 2-query EUF-CMA forger for ChipmunkRing.
- `chipmunkRingIdentifySigner`: explicit deterministic signer-identification distinguisher.
- `twoQueryUnitEvent`: ROM event that two independent uniformly drawn `R_q` digests differ by a
  unit.

## Main results

- `hots_two_signature_key_recovery`, `chipmunkRing_two_query_forgery`,
  `chipmunkRq_two_query_rom_forgery_prob_gt`, `not_negligible_two_query_forgery_prob`:
  Case-2 refutation of Theorem 1 (`main.tex:644-663`).
- `chipmunkRing_anonymity_advantage_one`, `chipmunkRing_anonymitySet_singleton`,
  `chipmunkRing_not_strong_anonymity`, `chipmunkRing_random_key_collision_prob`,
  `chipmunkRing_not_computationally_anonymous`: Case-2 refutation of Theorem 2 (`main.tex:665`),
  Strong Anonymity (`main.tex:63`), and the overall-anonymity clause of Theorem 5 (`main.tex:412`).
- `chipmunkRing_standing_hypotheses_nonvacuity`: unconditional non-degenerate witness on
  `n = 512, q = 3,168,257, k = 4`.
-/

public section

namespace Papers.arxiv_2510_09617

open scoped NNReal ENNReal

/-! ### Part 1: Case-2 Refutation of Theorem 1 (EUF-CMA Unforgeability, `main.tex:644-663`) -/

/-- Exact linear secret-key recovery extractor for Chipmunk HOTS: given digest `h₁`, two
signatures `σ₁, σ₂`, and a ring inverse `u` of `h₁ - h₂`, computes `s₀ = (σ₁ - σ₂) · u` and
`s₁ = σ₁ - s₀ · h₁`. -/
@[expose] def hotsRecoverSecret {n q : ℕ}
    (h₁ σ₁ σ₂ u : ChipmunkRingPoly n q) :
    ChipmunkRingPoly n q × ChipmunkRingPoly n q :=
  let s0 := (σ₁ - σ₂) * u
  let s1 := σ₁ - s0 * h₁
  (s0, s1)

/-- **Two-signature HOTS key recovery**: from any two HOTS signatures `σ₁ = s₀ · h₁ + s₁` and
`σ₂ = s₀ · h₂ + s₁` whose digest difference `h₁ - h₂` admits a multiplicative inverse `u` in
`R_q`, `hotsRecoverSecret` recovers the exact secret polynomials `(s₀, s₁)`. -/
theorem hots_two_signature_key_recovery {Seed Transcript Msg : Type*} {n q : ℕ}
    (hashToPoly : Msg → ChipmunkRingPoly n q)
    (sk : HotsSecretKey Seed Transcript n q) (m₁ m₂ : Msg) (u : ChipmunkRingPoly n q)
    (hu : (hashToPoly m₁ - hashToPoly m₂) * u = 1) :
    hotsRecoverSecret (hashToPoly m₁) (hotsSign hashToPoly sk m₁)
      (hotsSign hashToPoly sk m₂) u = (sk.s0, sk.s1) := by
  have hs0 : (hotsSign hashToPoly sk m₁ - hotsSign hashToPoly sk m₂) * u = sk.s0 := by
    calc (hotsSign hashToPoly sk m₁ - hotsSign hashToPoly sk m₂) * u
        = sk.s0 * ((hashToPoly m₁ - hashToPoly m₂) * u) := by
          rw [hotsSign_eq, hotsSign_eq]
          ring
      _ = sk.s0 * 1 := by rw [hu]
      _ = sk.s0 := mul_one _
  have hs1 : hotsSign hashToPoly sk m₁ - sk.s0 * hashToPoly m₁ = sk.s1 := by
    rw [hotsSign_eq]
    ring
  simp only [hotsRecoverSecret, hs0, hs1]

/-- Explicit 2-query EUF-CMA forger against ChipmunkRing (Algorithms 2--3): given two observed
honest signatures `sig₁, sig₂` from the signing oracle and an inverse `u` of
`H(sig₁.challenge) - H(sig₂.challenge)`, extracts `(s₀, s₁)`, generates fresh witness-free Acorn
proofs for any target message `msgStar`, and signs the new challenge `c*`. -/
@[expose] def chipmunkRingTwoQueryForger
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*} {n q k : ℕ}
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q)
    (sig₁ sig₂ : ChipmunkRingSignature Rand Proof Challenge n q k)
    (u : ChipmunkRingPoly n q)
    (msgStar : Msg) (randStar : Fin k → Rand) :
    ChipmunkRingSignature Rand Proof Challenge n q k :=
  let recovered := hotsRecoverSecret
    (sys.hashToPoly sig₁.challenge) sig₁.coreSig sig₂.coreSig u
  let proofsStar : Fin k → Proof := fun i => acornProof sys.acorn (ring i) msgStar (randStar i)
  let cStar : Challenge := sys.hashChallenge msgStar (sys.hashRing ring) proofsStar
  let coreStar : ChipmunkRingPoly n q := recovered.1 * sys.hashToPoly cStar + recovered.2
  ⟨1, cStar, randStar, proofsStar, coreStar⟩

/-- **Case-2 Refutation of Theorem 1 (deterministic 2-query EUF-CMA universal forgery,
`main.tex:644-663`)**: given ANY two honest ChipmunkRing signatures `sig₁, sig₂` by signer `π`
whose challenge digests differ by a unit (`(H(c₁) - H(c₂)) * u = 1`), the explicit 2-query forger
`chipmunkRingTwoQueryForger` produces on **every** fresh unqueried message `msgStar` a signature
`sigStar` that:
1. passes all checks of Algorithm 3 (`chipmunkRingVerify sys ring msgStar sigStar = true`); and
2. has core HOTS component `sigStar.coreSig` identical to an honest signature from `sk`. -/
theorem chipmunkRing_two_query_forgery
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof] [DecidableEq Challenge] [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (π : Fin k)
    (sk : HotsSecretKey Seed Transcript n q)
    (hValid : IsValidHotsKeyPair sys.deriveA (ring π) sk)
    (msg₁ msg₂ msgStar : Msg) (rand₁ rand₂ randStar : Fin k → Rand)
    (u : ChipmunkRingPoly n q)
    (hu :
      (sys.hashToPoly (chipmunkRingSign sys ring sk msg₁ rand₁).challenge -
        sys.hashToPoly (chipmunkRingSign sys ring sk msg₂ rand₂).challenge) * u = 1) :
    let sig₁ := chipmunkRingSign sys ring sk msg₁ rand₁
    let sig₂ := chipmunkRingSign sys ring sk msg₂ rand₂
    let sigStar := chipmunkRingTwoQueryForger sys ring sig₁ sig₂ u msgStar randStar
    sigStar = chipmunkRingSign sys ring sk msgStar randStar ∧
    chipmunkRingVerify sys ring msgStar sigStar = true ∧
    sigStar.coreSig = hotsSign sys.hashToPoly sk sigStar.challenge := by
  let sig₁ := chipmunkRingSign sys ring sk msg₁ rand₁
  let sig₂ := chipmunkRingSign sys ring sk msg₂ rand₂
  have hRec :
      hotsRecoverSecret (sys.hashToPoly sig₁.challenge) sig₁.coreSig sig₂.coreSig u =
        (sk.s0, sk.s1) :=
    hots_two_signature_key_recovery sys.hashToPoly sk sig₁.challenge sig₂.challenge u hu
  have hEq :
      chipmunkRingTwoQueryForger sys ring sig₁ sig₂ u msgStar randStar =
        chipmunkRingSign sys ring sk msgStar randStar := by
    ext <;> simp only [chipmunkRingTwoQueryForger, hRec, chipmunkRingSign_requiredSigners,
      chipmunkRingSign_challenge, chipmunkRingSign_randomness, chipmunkRingSign_acornProofs,
      chipmunkRingSign_coreSig, hotsSign_eq]
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]
    exact chipmunkRing_single_correctness sys ring π sk hValid msgStar randStar
  · rw [hEq]
    rfl

/-- Random-oracle event that two independently uniformly drawn digests `h₁, h₂ : R` have an
invertible difference `IsUnit (h₁ - h₂)` in a finite commutative ring `R`. -/
noncomputable def twoQueryUnitEvent (R : Type*) [CommRing R] [Fintype R] [Nonempty R] :
    Cslib.Crypto.Game :=
  (Cslib.Probability.PMF.uniformOfFintype R).bind fun h₁ =>
    (Cslib.Probability.PMF.uniformOfFintype R).map fun h₂ =>
      @decide (IsUnit (h₁ - h₂)) (Classical.propDecidable _)

private theorem twoQueryUnitEvent_true_eq (R : Type*) [CommRing R] [Fintype R] [Nonempty R] :
    twoQueryUnitEvent R true =
      ((Finset.univ.filter fun d : R =>
          @decide (IsUnit d) (Classical.propDecidable _)).card : ℝ≥0∞) /
        (Fintype.card R : ℝ≥0∞) := by
  have hinner : ∀ h₁ : R,
      ((Cslib.Probability.PMF.uniformOfFintype R).map fun h₂ =>
          @decide (IsUnit (h₁ - h₂)) (Classical.propDecidable _)) true =
        ((Finset.univ.filter fun d : R =>
            @decide (IsUnit d) (Classical.propDecidable _)).card : ℝ≥0∞) /
          (Fintype.card R : ℝ≥0∞) := by
    intro h₁
    let e : R ≃ R := Equiv.subLeft h₁
    have hmap :
        (Cslib.Probability.PMF.uniformOfFintype R).map
            (fun h₂ => @decide (IsUnit (h₁ - h₂)) (Classical.propDecidable _)) =
          (Cslib.Probability.PMF.uniformOfFintype R).map
            (fun d => @decide (IsUnit d) (Classical.propDecidable _)) := by
      calc (Cslib.Probability.PMF.uniformOfFintype R).map
              (fun h₂ => @decide (IsUnit (h₁ - h₂)) (Classical.propDecidable _))
          = ((Cslib.Probability.PMF.uniformOfFintype R).map e).map
              (fun d => @decide (IsUnit d) (Classical.propDecidable _)) := by
                rw [PMF.map_comp]
                rfl
        _ = (Cslib.Probability.PMF.uniformOfFintype R).map
              (fun d => @decide (IsUnit d) (Classical.propDecidable _)) := by
                rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv]
    rw [hmap, PMF.map_apply, tsum_fintype]
    have hsum :
        ∑ d : R, (if true = @decide (IsUnit d) (Classical.propDecidable _) then
            Cslib.Probability.PMF.uniformOfFintype R d else 0) =
          ∑ d ∈ Finset.univ.filter (fun d : R =>
              @decide (IsUnit d) (Classical.propDecidable _)),
            (Fintype.card R : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : @decide (IsUnit d) (Classical.propDecidable _) = true
      · simp [hd, Cslib.Probability.PMF.uniformOfFintype_apply]
      · simp [hd]
    have hsum' :
        ∑ d : R, (if true = @decide (IsUnit d) (Classical.propDecidable _) then
            Cslib.Probability.PMF.uniformOfFintype R d else 0) =
          ((Finset.univ.filter fun d : R =>
              @decide (IsUnit d) (Classical.propDecidable _)).card : ℝ≥0∞) /
            (Fintype.card R : ℝ≥0∞) := by
      rw [hsum, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    convert hsum'
  rw [twoQueryUnitEvent, PMF.bind_apply]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, (Cslib.Probability.PMF.uniformOfFintype R).tsum_coe, one_mul]

/-- Exact real-valued success probability of the 2-query ROM key-recovery condition
`IsUnit (h₁ - h₂)` over any splitting negacyclic ring `F[X] / (X^n + 1)`: equals
`((|F| - 1) / |F|) ^ n`. -/
theorem negacyclic_two_query_rom_succProbability {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 0 < n) (ζ : F) (hζ : ζ ^ n = -1)
    (hInj : Function.Injective fun j : Fin n => ζ ^ (2 * (j : ℕ) + 1)) :
    (Cslib.Crypto.Game.succProbability (twoQueryUnitEvent (Cslib.Negacyclic F n)) : ℝ) =
      (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) ^ n := by
  have hcard : Fintype.card (Cslib.Negacyclic F n) = Fintype.card F ^ n := by
    rw [Fintype.card_congr Cslib.Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin]
  have hqPos : 1 ≤ Fintype.card F := Fintype.card_pos
  have htrue := twoQueryUnitEvent_true_eq (Cslib.Negacyclic F n)
  rw [card_isUnit_negacyclic hn ζ hζ hInj, hcard] at htrue
  change (twoQueryUnitEvent (Cslib.Negacyclic F n) true).toReal = _
  rw [htrue, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp only [Nat.cast_pow, Nat.cast_sub hqPos, Nat.cast_one, div_pow]

/-- **Case-2 Refutation of Theorem 1 on concrete Chipmunk parameters (`n = 512, q = 3,168,257`)**:
in the random oracle model, two signing-oracle queries yield an invertible digest difference
(and hence exact secret-key recovery and universal forgery) with probability strictly exceeding
`0.9998`. -/
theorem chipmunkRq_two_query_rom_forgery_prob_gt :
    (9998 : ℝ) / 10000 <
      (Cslib.Crypto.Game.succProbability (twoQueryUnitEvent ChipmunkRq) : ℝ) := by
  have _ : Fact (Nat.Prime chipmunkQ) := ⟨prime_chipmunkQ⟩
  have hEq := negacyclic_two_query_rom_succProbability chipmunkN_pos
    chipmunkZeta chipmunkZeta_pow_n chipmunkZeta_odd_powers_injective
  have hEq' :
      (Cslib.Crypto.Game.succProbability (twoQueryUnitEvent ChipmunkRq) : ℝ) =
        ((chipmunkQ - 1 : ℝ) / (chipmunkQ : ℝ)) ^ chipmunkN := by
    rw [ZMod.card] at hEq
    exact hEq
  rw [hEq']
  have hq : (((9998 : ℚ) / 10000 : ℚ) : ℝ) <
      ((((chipmunkQ - 1 : ℚ) / (chipmunkQ : ℚ)) ^ chipmunkN : ℚ) : ℝ) :=
    Rat.cast_lt.mpr chipmunkRq_unit_fraction_gt
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_div,
    Rat.cast_sub, Rat.cast_natCast, Rat.cast_one] at hq
  exact hq

/-- **Asymptotic Case-2 Refutation of Theorem 1**: for any family of splitting negacyclic rings
`(n λ, q λ)` with prime `q λ ≥ 2 * n λ`, the 2-query ROM key-recovery success probability is at
least `1 / 2` for every security parameter `λ`, and hence is **not** `Cslib.Crypto.Negligible`. -/
theorem not_negligible_two_query_forgery_prob
    (n q : ℕ → ℕ) [∀ lam, Fact (Nat.Prime (q lam))]
    (hn : ∀ lam, 0 < n lam)
    (hq : ∀ lam, 2 * n lam ≤ q lam)
    (ζ : ∀ lam, ZMod (q lam))
    (hζ : ∀ lam, ζ lam ^ n lam = -1)
    (hInj : ∀ lam, Function.Injective fun j : Fin (n lam) => ζ lam ^ (2 * (j : ℕ) + 1)) :
    ¬ Cslib.Crypto.Negligible fun lam =>
      Cslib.Crypto.Game.succProbability (twoQueryUnitEvent (ChipmunkRingPoly (n lam) (q lam))) := by
  rw [Cslib.Crypto.negligible_iff]
  intro hNeg
  obtain ⟨m, hm⟩ := hNeg 0 (1 / 2) (by norm_num)
  have hlt := hm m le_rfl
  simp only [pow_zero, one_mul] at hlt
  have hge : (1 / 2 : ℝ) ≤
      (Cslib.Crypto.Game.succProbability
        (twoQueryUnitEvent (ChipmunkRingPoly (n m) (q m))) : ℝ) := by
    have hEq := negacyclic_two_query_rom_succProbability (hn m) (ζ m) (hζ m) (hInj m)
    rw [ZMod.card] at hEq
    rw [hEq]
    have hqPos : (0 : ℝ) < (q m : ℝ) := by
      have : 0 < q m := (Fact.out : Nat.Prime (q m)).pos
      exact_mod_cast this
    have hbase : ((q m : ℝ) - 1) / (q m : ℝ) = 1 + -(1 / (q m : ℝ)) := by
      field_simp
      ring
    rw [hbase]
    have hle : (-2 : ℝ) ≤ -(1 / (q m : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (q m : ℝ) := by
        have : 1 ≤ q m := (Fact.out : Nat.Prime (q m)).one_le
        exact_mod_cast this
      have hdiv : 1 / (q m : ℝ) ≤ 1 := by
        rw [div_le_one hqPos]
        exact h1
      linarith
    have hbern := one_add_mul_le_pow hle (n m)
    have hhalf : (1 / 2 : ℝ) ≤ 1 + (n m : ℝ) * -(1 / (q m : ℝ)) := by
      have h2n : (2 : ℝ) * (n m : ℝ) ≤ (q m : ℝ) := by exact_mod_cast hq m
      have hdiv : (n m : ℝ) / (q m : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hqPos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have heq : 1 + (n m : ℝ) * -(1 / (q m : ℝ)) = 1 - (n m : ℝ) / (q m : ℝ) := by ring
      rw [heq]
      linarith
    exact le_trans hhalf hbern
  have hltR :
      (Cslib.Crypto.Game.succProbability
        (twoQueryUnitEvent (ChipmunkRingPoly (n m) (q m))) : ℝ) < 1 / 2 := by
    exact_mod_cast hlt
  linarith

/-! ### Part 2: Case-2 Refutation of Theorem 2, Strong Anonymity, & Theorem 5 (Overall Anonymity) -/

/-- Deterministic polynomial-time signer-identification distinguisher against ChipmunkRing
(Algorithms 2--3, `main.tex:215, 245`): tests whether the signature's raw core HOTS component
`sig.coreSig` satisfies the HOTS verification equation of public key `ring i`. -/
@[expose] def chipmunkRingIdentifySigner
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (i : Fin k)
    (sig : ChipmunkRingSignature Rand Proof Challenge n q k) : Bool :=
  hotsVerify sys.deriveA sys.hashToPoly (ring i) sig.challenge sig.coreSig

/-- `chipmunkRingIdentifySigner` always outputs `true` on the true signer `i`. -/
theorem chipmunkRing_distinguisher_accepts_real_signer
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (i : Fin k)
    (sk_i : HotsSecretKey Seed Transcript n q)
    (hValid : IsValidHotsKeyPair sys.deriveA (ring i) sk_i)
    (msg : Msg) (rand : Fin k → Rand) :
    chipmunkRingIdentifySigner sys ring i (chipmunkRingSign sys ring sk_i msg rand) = true := by
  rw [chipmunkRingIdentifySigner, chipmunkRingSign_coreSig]
  exact hots_verify_sign sys.deriveA sys.hashToPoly hValid
    (chipmunkRingSign sys ring sk_i msg rand).challenge

/-- Sufficient algebraic condition under which signer `j`'s signature fails `ring i`'s HOTS check:
if `A = deriveA (ring i).rhoSeed` is a unit and `s_{0,j} · H(c) + s_{1,j} ≠ s_{0,i} · H(c) +
s_{1,i}`, then `chipmunkRingIdentifySigner sys ring i` returns `false`. -/
theorem hots_cross_verify_false_of_unit
    {Seed Transcript Msg : Type*} {n q : ℕ} [DecidableEq (ZMod q)]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (hashToPoly : Msg → ChipmunkRingPoly n q)
    {pk_i : HotsPublicKey Seed n q} {sk_i sk_j : HotsSecretKey Seed Transcript n q}
    (hValid_i : IsValidHotsKeyPair deriveA pk_i sk_i)
    (hUnit : IsUnit (deriveA pk_i.rhoSeed))
    (msg : Msg)
    (hNe : hotsSign hashToPoly sk_j msg ≠ hotsSign hashToPoly sk_i msg) :
    hotsVerify deriveA hashToPoly pk_i msg (hotsSign hashToPoly sk_j msg) = false := by
  rw [Bool.eq_false_iff]
  intro hTrue
  rw [hotsVerify_eq_true_iff, hValid_i.v0_eq, hValid_i.v1_eq] at hTrue
  have hFactor :
      deriveA pk_i.rhoSeed * hotsSign hashToPoly sk_j msg =
        deriveA pk_i.rhoSeed * hotsSign hashToPoly sk_i msg := by
    rw [hTrue, hotsSign_eq]
    ring
  rcases hUnit with ⟨u, hu⟩
  have hEq : hotsSign hashToPoly sk_j msg = hotsSign hashToPoly sk_i msg := by
    have := congr_arg (fun x => ((u⁻¹ : (ChipmunkRingPoly n q)ˣ) : ChipmunkRingPoly n q) * x)
      hFactor
    simpa [← hu, ← mul_assoc] using this
  exact hNe hEq

private theorem succProbability_map_const_false {α : Type*} (p : PMF α) (f : α → Bool)
    (hf : ∀ a ∈ p.support, f a = false) :
    Cslib.Crypto.Game.succProbability (p.map f) = 0 := by
  have htrue : (p.map f) true = 0 := by
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun a => ?_
    by_cases ha : a ∈ p.support
    · simp [hf a ha]
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  simp [Cslib.Crypto.Game.succProbability, htrue]

private theorem succProbability_map_const_true {α : Type*} (p : PMF α) (f : α → Bool)
    (hf : ∀ a ∈ p.support, f a = true) :
    Cslib.Crypto.Game.succProbability (p.map f) = 1 := by
  have htrue : (p.map f) true = 1 := by
    rw [PMF.map_apply]
    refine (tsum_congr fun a => ?_).trans p.tsum_coe
    by_cases ha : a ∈ p.support
    · simp [hf a ha]
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  simp [Cslib.Crypto.Game.succProbability, htrue]

/-- **Case-2 Refutation of Theorem 2 (`main.tex:665-677`) and overall-anonymity clause of
Theorem 5 (`main.tex:412-425`)**: whenever signers `i` and `j` produce verification-distinct core
HOTS signatures on `msg` across the randomness support, `chipmunkRingIdentifySigner` achieves
maximum distinguishing advantage `1`. -/
theorem chipmunkRing_anonymity_advantage_one
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof] [DecidableEq Challenge] [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (keyGen : PMF (HotsPublicKey Seed n q × HotsSecretKey Seed Transcript n q))
    (randDist : PMF (Fin k → Rand))
    (ring : Fin k → HotsPublicKey Seed n q) (i j : Fin k)
    (sk_i sk_j : HotsSecretKey Seed Transcript n q)
    (hValid_i : IsValidHotsKeyPair sys.deriveA (ring i) sk_i)
    (msg : Msg)
    (hDistinct : ∀ rand ∈ randDist.support,
      chipmunkRingIdentifySigner sys ring i (chipmunkRingSign sys ring sk_j msg rand) = false) :
    anonymityDistinguishingAdvantage (chipmunkRingScheme sys keyGen randDist)
      ring i j sk_i sk_j msg (chipmunkRingIdentifySigner sys ring i) = 1 := by
  have hi :
      Cslib.Crypto.Game.succProbability
        (((chipmunkRingScheme sys keyGen randDist).sign ring i sk_i msg).map
          (chipmunkRingIdentifySigner sys ring i)) = 1 := by
    refine succProbability_map_const_true _ _ fun sig hsig => ?_
    rw [chipmunkRingScheme_sign, PMF.mem_support_map_iff] at hsig
    rcases hsig with ⟨rand, _, rfl⟩
    exact chipmunkRing_distinguisher_accepts_real_signer sys ring i sk_i hValid_i msg rand
  have hj :
      Cslib.Crypto.Game.succProbability
        (((chipmunkRingScheme sys keyGen randDist).sign ring j sk_j msg).map
          (chipmunkRingIdentifySigner sys ring i)) = 0 := by
    refine succProbability_map_const_false _ _ fun sig hsig => ?_
    rw [chipmunkRingScheme_sign, PMF.mem_support_map_iff] at hsig
    rcases hsig with ⟨rand, hrand, rfl⟩
    exact hDistinct rand hrand
  rw [anonymityDistinguishingAdvantage_eq]
  simp only [Cslib.Crypto.Game.advantage, hi, hj]
  apply NNReal.coe_injective
  simp

/-- **Collapse of the anonymity set to `{π}` (`main.tex:63`)**: whenever no other ring key `j ≠ π`
verifies signer `π`'s core HOTS signature, the set of ring keys consistent with the signature is
the singleton `{π}`. -/
theorem chipmunkRing_anonymitySet_singleton
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (π : Fin k)
    (sk : HotsSecretKey Seed Transcript n q)
    (hValid : IsValidHotsKeyPair sys.deriveA (ring π) sk)
    (msg : Msg) (rand : Fin k → Rand)
    (hUnique : ∀ j : Fin k, j ≠ π →
      chipmunkRingIdentifySigner sys ring j (chipmunkRingSign sys ring sk msg rand) = false) :
    anonymitySet (fun idx =>
      chipmunkRingIdentifySigner sys ring idx (chipmunkRingSign sys ring sk msg rand)) = {π} := by
  ext j
  simp only [mem_anonymitySet_iff, Finset.mem_singleton]
  constructor
  · intro hj
    by_contra hne
    have hfalse := hUnique j hne
    rw [hfalse] at hj
    exact Bool.false_ne_true hj
  · intro hj
    rw [hj]
    exact chipmunkRing_distinguisher_accepts_real_signer sys ring π sk hValid msg rand

/-- **Failure of strong anonymity (Definition 5, `main.tex:63`)**: for any ring of size `k ≥ 2`
satisfying `hUnique`, `|𝒜| = 1 < k`, so `HasStrongAnonymity` fails. -/
theorem chipmunkRing_not_strong_anonymity
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq (ZMod q)]
    (hk : 2 ≤ k)
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (π : Fin k)
    (sk : HotsSecretKey Seed Transcript n q)
    (hValid : IsValidHotsKeyPair sys.deriveA (ring π) sk)
    (msg : Msg) (rand : Fin k → Rand)
    (hUnique : ∀ j : Fin k, j ≠ π →
      chipmunkRingIdentifySigner sys ring j (chipmunkRingSign sys ring sk msg rand) = false) :
    ¬ HasStrongAnonymity (fun idx =>
      chipmunkRingIdentifySigner sys ring idx (chipmunkRingSign sys ring sk msg rand)) := by
  rw [hasStrongAnonymity_iff,
    chipmunkRing_anonymitySet_singleton sys ring π sk hValid msg rand hUnique,
    Finset.card_singleton]
  omega

/-- Over independently uniformly sampled `s₁_j ∈ R_q` (given any fixed `s₀_i, s₁_i, s₀_j, h` and
any invertible `A`), the probability that signer `j`'s signature accidentally passes signer `i`'s
HOTS verification check is exactly `1 / |R_q|`. -/
theorem chipmunkRing_random_key_collision_prob
    {n q : ℕ} [NeZero q]
    (A s0_i s1_i s0_j h : ChipmunkRingPoly n q) (hUnit : IsUnit A) :
    ((Cslib.Probability.PMF.uniformOfFintype (ChipmunkRingPoly n q)).map fun s1_j =>
      decide (A * (s0_j * h + s1_j) = (A * s0_i) * h + A * s1_i)) true =
      (Fintype.card (ChipmunkRingPoly n q) : ℝ≥0∞)⁻¹ := by
  let target : ChipmunkRingPoly n q := s0_i * h + s1_i - s0_j * h
  have hiff : ∀ s1_j : ChipmunkRingPoly n q,
      (A * (s0_j * h + s1_j) = (A * s0_i) * h + A * s1_i) ↔ s1_j = target := by
    intro s1_j
    constructor
    · intro hEq
      have hFactor : A * (s0_j * h + s1_j) = A * (s0_i * h + s1_i) := by
        rw [hEq]
        ring
      rcases hUnit with ⟨u, hu⟩
      have hCancel : s0_j * h + s1_j = s0_i * h + s1_i := by
        have := congr_arg
          (fun x => ((u⁻¹ : (ChipmunkRingPoly n q)ˣ) : ChipmunkRingPoly n q) * x) hFactor
        simpa [← hu, ← mul_assoc] using this
      simp only [target]
      rw [← hCancel]
      ring
    · rintro rfl
      simp only [target]
      ring
  rw [PMF.map_apply, tsum_eq_single target]
  · simp [hiff target, Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro s1_j hne
    have hfalse : decide (A * (s0_j * h + s1_j) = (A * s0_i) * h + A * s1_i) = false :=
      decide_eq_false (mt (hiff s1_j).mp hne)
    simp [hfalse]

/-- **Random-key anonymity break (Case-2 refutation of Theorem 2 & Theorem 5)**: when signer `j`'s
secret `s₁_j` is drawn uniformly from `R_q = ChipmunkRingPoly n q` (`2 ≤ |R_q|`), the average
distinguishing advantage of `chipmunkRingIdentifySigner` between signer `i` and signer `j` is
`1 - 1 / |R_q| ≥ 1 / 2`, which is not `Cslib.Crypto.Negligible` across any asymptotic family. -/
theorem chipmunkRing_not_computationally_anonymous
    (n q : ℕ → ℕ) [∀ lam, NeZero (q lam)]
    (hn : ∀ lam, 0 < n lam) (hq : ∀ lam, 2 ≤ q lam)
    (A s0_i s1_i s0_j h : ∀ lam, ChipmunkRingPoly (n lam) (q lam))
    (hUnit : ∀ lam, IsUnit (A lam)) :
    ¬ Cslib.Crypto.Negligible fun lam =>
      Cslib.Crypto.Game.advantage (PMF.pure true)
        ((Cslib.Probability.PMF.uniformOfFintype (ChipmunkRingPoly (n lam) (q lam))).map
          fun s1_j =>
            decide (A lam * (s0_j lam * h lam + s1_j) =
              (A lam * s0_i lam) * h lam + A lam * s1_i lam)) := by
  rw [Cslib.Crypto.negligible_iff]
  intro hNeg
  obtain ⟨m, hm⟩ := hNeg 0 (1 / 2) (by norm_num)
  have hlt := hm m le_rfl
  simp only [pow_zero, one_mul] at hlt
  have hcoll := chipmunkRing_random_key_collision_prob
    (A m) (s0_i m) (s1_i m) (s0_j m) (h m) (hUnit m)
  have hcardGe2 : 2 ≤ Fintype.card (ChipmunkRingPoly (n m) (q m)) := by
    rw [Fintype.card_congr Cslib.Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin,
      ZMod.card]
    have hq_ge1 : 1 ≤ q m := le_trans (by decide : 1 ≤ 2) (hq m)
    calc 2 ≤ q m := hq m
      _ = q m ^ 1 := (pow_one _).symm
      _ ≤ q m ^ n m := Nat.pow_le_pow_right hq_ge1 (hn m)
  have hprob :
      (Cslib.Crypto.Game.succProbability
        ((Cslib.Probability.PMF.uniformOfFintype (ChipmunkRingPoly (n m) (q m))).map
          fun s1_j =>
            decide (A m * (s0_j m * h m + s1_j) =
              (A m * s0_i m) * h m + A m * s1_i m)) : ℝ) ≤ 1 / 2 := by
    change (((Cslib.Probability.PMF.uniformOfFintype (ChipmunkRingPoly (n m) (q m))).map
      fun s1_j =>
        decide (A m * (s0_j m * h m + s1_j) =
          (A m * s0_i m) * h m + A m * s1_i m)) true).toReal ≤ 1 / 2
    rw [hcoll, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hcardGe2)
  have hadv :
      (1 / 2 : ℝ) ≤
        (Cslib.Crypto.Game.advantage (PMF.pure true)
          ((Cslib.Probability.PMF.uniformOfFintype (ChipmunkRingPoly (n m) (q m))).map
            fun s1_j =>
              decide (A m * (s0_j m * h m + s1_j) =
                (A m * s0_i m) * h m + A m * s1_i m)) : ℝ) := by
    rw [Cslib.Crypto.Game.coe_advantage]
    have hp1 : (Cslib.Crypto.Game.succProbability (PMF.pure true) : ℝ) = 1 := by
      simp [Cslib.Crypto.Game.succProbability]
    rw [hp1]
    have hle1 :
        (Cslib.Crypto.Game.succProbability
          ((Cslib.Probability.PMF.uniformOfFintype (ChipmunkRingPoly (n m) (q m))).map
            fun s1_j =>
              decide (A m * (s0_j m * h m + s1_j) =
                (A m * s0_i m) * h m + A m * s1_i m)) : ℝ) ≤ 1 := by
      linarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hltR :
      (Cslib.Crypto.Game.advantage (PMF.pure true)
        ((Cslib.Probability.PMF.uniformOfFintype (ChipmunkRingPoly (n m) (q m))).map
          fun s1_j =>
            decide (A m * (s0_j m * h m + s1_j) =
              (A m * s0_i m) * h m + A m * s1_i m)) : ℝ) < 1 / 2 := by
    exact_mod_cast hlt
  linarith

/-! ### Part 3: Unconditional Non-Degenerate Joint-Hypothesis Witness (`n = 512, q = 3,168,257`) -/

private def witnessPolyBasis (idx : Fin 4) : ChipmunkRq :=
  Cslib.Negacyclic.ofCoeffs fun c => if c.val = idx.val then 1 else 0

private theorem witnessPolyBasis_small (idx : Fin 4) :
    HasSmallCoeffs 1 (witnessPolyBasis idx) := by
  rw [hasSmallCoeffs_iff]
  refine ⟨fun c => if c.val = idx.val then 1 else 0, ?_, ?_⟩
  · intro c
    by_cases h : c.val = idx.val <;> simp [h]
  · intro c
    by_cases h : c.val = idx.val <;> simp [witnessPolyBasis, h]

private theorem witnessPolyBasis_injective : Function.Injective witnessPolyBasis := by
  intro i j hij
  have hc := congr_arg
    (fun p : ChipmunkRq => p.coeffs ⟨i.val, lt_trans i.isLt four_lt_chipmunkN⟩) hij
  simp only [witnessPolyBasis, Cslib.Negacyclic.coeffs_ofCoeffs, ↓reduceIte] at hc
  by_contra hne
  have hvalNe : i.val ≠ j.val := fun h => hne (Fin.ext h)
  simp only [hvalNe, ↓reduceIte] at hc
  exact absurd hc (by decide)

/-- **Unconditional non-degenerate joint-hypothesis witness** on the exact Chipmunk parameters
(`n = 512`, `q = 3,168,257`, ring size `k = 4`, `HasSmallCoeffs 1` secret keys, invertible
non-trivial `A = 2`): simultaneously exhibits
1. valid HOTS keypairs with small nonzero secret polynomials for all `4` ring members;
2. honest Algorithm 2--3 verification acceptance;
3. exact 2-query EUF-CMA key recovery and universal forgery on an unqueried message `msgStar = 2`
   (inhabiting all hypotheses of Theorem 1's refutation);
4. signer-identification advantage `1` between signers `0` and `1` and singleton anonymity set
   of cardinality `1 < 4` (inhabiting all hypotheses of Theorem 2's and Theorem 5's refutations). -/
theorem chipmunkRing_standing_hypotheses_nonvacuity :
    ∃ (sys : ChipmunkRingSystem Unit Unit ℕ ℕ ℕ ℕ Unit ℕ chipmunkN chipmunkQ 4)
      (ring : Fin 4 → HotsPublicKey Unit chipmunkN chipmunkQ)
      (sks : Fin 4 → HotsSecretKey Unit Unit chipmunkN chipmunkQ)
      (u : ChipmunkRq),
      (∀ i : Fin 4, IsValidHotsKeyPair sys.deriveA (ring i) (sks i) ∧
        HasSmallCoeffs 1 (sks i).s0 ∧ HasSmallCoeffs 1 (sks i).s1) ∧
      sys.deriveA () ≠ 0 ∧
      chipmunkRingVerify sys ring 0 (chipmunkRingSign sys ring (sks 0) 0 (fun _ => 0)) = true ∧
      chipmunkRingVerify sys ring 2
        (chipmunkRingTwoQueryForger sys ring
          (chipmunkRingSign sys ring (sks 0) 0 (fun _ => 0))
          (chipmunkRingSign sys ring (sks 0) 1 (fun _ => 0))
          u 2 (fun _ => 0)) = true ∧
      anonymityDistinguishingAdvantage
        (chipmunkRingScheme sys (PMF.pure (ring 0, sks 0)) (PMF.pure (fun _ => 0)))
        ring 0 1 (sks 0) (sks 1) 0 (chipmunkRingIdentifySigner sys ring 0) = 1 ∧
      ¬ HasStrongAnonymity (fun idx =>
        chipmunkRingIdentifySigner sys ring idx
          (chipmunkRingSign sys ring (sks 0) 0 (fun _ => 0))) := by
  have h2ne : (2 : ZMod chipmunkQ) ≠ 0 := by decide
  have h12 : ((0 + 1 : ℕ) : ZMod chipmunkQ) - ((1 + 1 : ℕ) : ZMod chipmunkQ) = -1 := by decide
  have hPrime : Fact (Nat.Prime chipmunkQ) := ⟨prime_chipmunkQ⟩
  let A : ChipmunkRq := algebraMap (ZMod chipmunkQ) ChipmunkRq 2
  have hAUnit : IsUnit A :=
    (isUnit_iff_ne_zero.mpr h2ne).map (algebraMap (ZMod chipmunkQ) ChipmunkRq)
  have hAne : A ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : ChipmunkRq => p.coeffs ⟨0, chipmunkN_pos⟩) h0
    simp only [A, Cslib.Negacyclic.coeffs_algebraMap, ↓reduceIte,
      Cslib.Negacyclic.coeffs_zero, Pi.zero_apply] at hc
    exact h2ne hc
  let acorn : AcornSystem (HotsPublicKey Unit chipmunkN chipmunkQ) ℕ ℕ ℕ ℕ :=
    { serializeInput := fun _ m r => m + r
      hash := fun x => x + 1
      truncate := id
      iterations := acornDefaultIterations }
  let sys : ChipmunkRingSystem Unit Unit ℕ ℕ ℕ ℕ Unit ℕ chipmunkN chipmunkQ 4 :=
    { deriveA := fun _ => A
      hashToPoly := fun c => algebraMap (ZMod chipmunkQ) ChipmunkRq ((c + 1 : ℕ) : ZMod chipmunkQ)
      acorn := acorn
      hashRing := fun _ => ()
      hashChallenge := fun m _ _ => m }
  let s0Const : ChipmunkRq := witnessPolyBasis 0
  let ring : Fin 4 → HotsPublicKey Unit chipmunkN chipmunkQ :=
    fun i => ⟨(), A * s0Const, A * witnessPolyBasis i⟩
  let sks : Fin 4 → HotsSecretKey Unit Unit chipmunkN chipmunkQ :=
    fun i => ⟨(), (), ring i, s0Const, witnessPolyBasis i⟩
  have hValid : ∀ i : Fin 4, IsValidHotsKeyPair sys.deriveA (ring i) (sks i) :=
    fun _ => IsValidHotsKeyPair.mk rfl rfl rfl
  let u : ChipmunkRq := -1
  have hu :
      (sys.hashToPoly (chipmunkRingSign sys ring (sks 0) 0 (fun _ => 0)).challenge -
        sys.hashToPoly (chipmunkRingSign sys ring (sks 0) 1 (fun _ => 0)).challenge) * u = 1 := by
    rw [chipmunkRingSign_challenge, chipmunkRingSign_challenge]
    simp only [sys, u]
    have hsub :
        algebraMap (ZMod chipmunkQ) ChipmunkRq ((0 + 1 : ℕ) : ZMod chipmunkQ) -
          algebraMap (ZMod chipmunkQ) ChipmunkRq ((1 + 1 : ℕ) : ZMod chipmunkQ) = -1 := by
      rw [← map_sub, h12, map_neg, map_one]
    rw [hsub]
    ring
  refine ⟨sys, ring, sks, u, ?_, hAne, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hValid i, witnessPolyBasis_small 0, witnessPolyBasis_small i⟩
  · exact chipmunkRing_single_correctness sys ring 0 (sks 0) (hValid 0) 0 (fun _ => 0)
  · exact (chipmunkRing_two_query_forgery sys ring 0 (sks 0) (hValid 0)
      0 1 2 (fun _ => 0) (fun _ => 0) (fun _ => 0) u hu).2.1
  · refine chipmunkRing_anonymity_advantage_one sys
      (PMF.pure (ring 0, sks 0)) (PMF.pure (fun _ => 0)) ring 0 1 (sks 0) (sks 1)
      (hValid 0) 0 ?_
    intro rand _
    refine hots_cross_verify_false_of_unit sys.deriveA sys.hashToPoly (hValid 0) hAUnit _ ?_
    intro hEq
    rw [hotsSign_eq, hotsSign_eq] at hEq
    simp only [sks] at hEq
    have hBasis : witnessPolyBasis 1 = witnessPolyBasis 0 := add_left_cancel hEq
    exact absurd (witnessPolyBasis_injective hBasis) (by decide)
  · refine chipmunkRing_not_strong_anonymity (by decide) sys ring 0 (sks 0) (hValid 0)
      0 (fun _ => 0) ?_
    intro j hj
    refine hots_cross_verify_false_of_unit sys.deriveA sys.hashToPoly (hValid j) hAUnit _ ?_
    intro hEq
    rw [hotsSign_eq, hotsSign_eq] at hEq
    simp only [sks] at hEq
    have hBasis : witnessPolyBasis 0 = witnessPolyBasis j := add_left_cancel hEq
    exact hj (witnessPolyBasis_injective hBasis).symm

end Papers.arxiv_2510_09617
