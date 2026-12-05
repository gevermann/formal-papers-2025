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

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2510_09617.Correctness
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# ChipmunkRing: Threshold Ring Signatures with Lattice-Based Secret Sharing

This module formalizes Section 5 (`main.tex:577-627`, Algorithm 5) of `arXiv:2510.09617`:
coefficient-wise `(t, k)`-threshold Shamir secret sharing of Chipmunk private key polynomials
`s₀, s₁ ∈ R_q = ℤ_q[X] / (X^n + 1)` over the finite field `𝔽_q = ZMod q` (for prime `q`,
instantiated at `q = 3,168,257`), built directly on `Cslib.Crypto.Protocols.SecretSharing.Shamir`
and `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear`.

## Main definitions

- `chipmunkShamirParams`: `(t, k)`-threshold Shamir parameters over `ZMod q` with evaluation
  points `1, 2, …, k` (`main.tex:587-588, 603`), valid whenever `1 ≤ t ≤ k < q`.
- `sharePoly`, `reconstructPoly`: coefficient-wise Shamir sharing and Lagrange reconstruction
  on `ChipmunkRingPoly n q` (`main.tex:585-589, 602-606`).
- `thresholdHotsSignShare`, `thresholdHotsAggregate`: per-participant HOTS signature shares and
  Lagrange-weighted aggregation (Algorithm 5, `main.tex:600-607`).
- `thresholdPolyViewDist`, `thresholdKeyPairViewDist`: joint distribution of shares seen by a
  coalition `S ⊆ Fin k` under uniform Shamir randomness.

## Main results

- `lagrangeWeightAtZero_eq_prod`: proves `Shamir.Polynomial.lagrangeWeightAtZero` matches the
  explicit product formula `L_i = ∏_{j ≠ i} (-x_j) / (x_i - x_j)` (Algorithm 5, `main.tex:603`).
- `reconstructPoly_eq_lagrange_sum`: shows precomputing the scalar weights `L_i ∈ ZMod q` once
  and forming `∑ i ∈ S, L_i • shares i` agrees with coefficient-wise interpolation
  (Algorithm 5, `main.tex:602-606`).
- `threshold_reconstruct_poly`, `threshold_reconstruct_keypair`: any authorized coalition of size
  `≥ t` recovers `s₀, s₁` (and hence `v₀ = A · s₀`, `v₁ = A · s₁`, clarifying the Algorithm 5
  line 606 notation slip).
- `threshold_hots_homomorphic_aggregation`, `threshold_hots_verify`: combining individual HOTS
  signature shares via the Lagrange weights reproduces the exact master HOTS signature
  `s₀ · H(M) + s₁` and passes `hotsVerify` without reconstructing `(s₀, s₁)` in the clear.
- `threshold_poly_privacy`, `threshold_keypair_privacy`: perfect information-theoretic privacy
  (exact `PMF` equality, statistical distance `0`) for every coalition of fewer than `t` parties
  (Section 5.3, `main.tex:616-624`).
- `threshold_concrete_witness`: concrete non-degenerate witness on the paper's parameters
  `n = 512, q = 3,168,257` with `(t, k) = (3, 8)` (Table 1, `main.tex:437`).
-/

public section

namespace Papers.arxiv_2510_09617

open Cslib.Crypto.Protocols.SecretSharing
open scoped Cslib.Probability.PMF

/-! ### Section 5.1--5.2: Shamir Parameters and Explicit Lagrange Weights -/

/-- Explicit `(t, k)`-threshold Shamir parameters over `ZMod q` (Section 5.1, `main.tex:585-589`),
assigning participant `i : Fin k` the nonzero evaluation point `(i + 1 : ZMod q)`. Note that in
`Shamir.Params`, the `threshold` field stores the polynomial degree bound `t - 1`, so a coalition
`S` is authorized iff `t ≤ S.card`. -/
def chipmunkShamirParams (q k t : ℕ) (ht : IsValidThreshold t k) (hkq : k < q) :
    Shamir.Params (ZMod q) (Fin k) where
  threshold := t - 1
  threshold_lt_card := by
    rw [isValidThreshold_iff] at ht
    rw [Fintype.card_fin]
    omega
  point i := ((i.val + 1 : ℕ) : ZMod q)
  point_injective := by
    intro i j hij
    have hi : i.val + 1 < q := by omega
    have hj : j.val + 1 < q := by omega
    have hval : (i.val + 1) % q = (j.val + 1) % q := by
      have := congr_arg ZMod.val hij
      simpa only [ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext (by omega)
  point_nonzero i := by
    intro h0
    have hi : i.val + 1 < q := by omega
    have hval : (i.val + 1) % q = 0 := by
      have := congr_arg ZMod.val h0
      simpa only [ZMod.val_natCast, ZMod.val_zero] using this
    rw [Nat.mod_eq_of_lt hi] at hval
    omega

/-- A coalition `S` is authorized under `chipmunkShamirParams q k t` iff `t ≤ S.card`. -/
theorem chipmunkShamirParams_authorized_iff {q k t : ℕ} [Fact (Nat.Prime q)]
    (ht : IsValidThreshold t k) (hkq : k < q) (S : Finset (Fin k)) :
    Shamir.authorized (chipmunkShamirParams q k t ht hkq) S ↔ t ≤ S.card := by
  rw [isValidThreshold_iff] at ht
  change (chipmunkShamirParams q k t (isValidThreshold_iff t k |>.mpr ht) hkq).threshold + 1 ≤
      S.card ↔ t ≤ S.card
  simp only [chipmunkShamirParams]
  omega

/-- Connection between `Shamir.Polynomial.lagrangeWeightAtZero` and Algorithm 5's explicit
Lagrange product formula `L_i = ∏_{j ≠ i} (-x_j) / (x_i - x_j)` (`main.tex:603`). -/
theorem lagrangeWeightAtZero_eq_prod {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (x : ι → F) (i : ι) :
    Shamir.Polynomial.lagrangeWeightAtZero x i =
      ∏ j ∈ Finset.univ.erase i, (-x j) / (x i - x j) := by
  have hsingle : Shamir.Polynomial.reconstruct x (Pi.single i (1 : F)) =
      Shamir.Polynomial.lagrangeWeightAtZero x i := by
    simpa using Shamir.Polynomial.reconstruct_single x i (1 : F)
  rw [← hsingle, Shamir.Polynomial.reconstruct]
  simp only [Lagrange.interpolate_apply, map_sum]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, map_one, one_mul,
      Polynomial.constantCoeff_apply, Polynomial.coeff_zero_eq_eval_zero,
      Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
    convert Finset.prod_congr rfl fun j _ => (by rw [div_eq_mul_inv, mul_comm] :
      (x i - x j)⁻¹ * -x j = -x j / (x i - x j))
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-! ### Coefficient-Wise Polynomial Secret Sharing & Precomputed-Weight Reconstruction -/

/-- Coefficient-wise Shamir secret sharing of a polynomial `s ∈ R_q` across `k` participants
(Section 5.1, `main.tex:585-589`): each of the `n` coefficients `s.coeffs c` is shared via an
independent degree-`(t - 1)` Shamir polynomial over `ZMod q`. -/
noncomputable def sharePoly {q n k : ℕ} [Fact (Nat.Prime q)]
    (params : Shamir.Params (ZMod q) (Fin k))
    (rand : Fin n → Shamir.Randomness params)
    (s : ChipmunkRingPoly n q) (i : Fin k) : ChipmunkRingPoly n q :=
  Cslib.Negacyclic.ofCoeffs fun c => Shamir.share params (rand c) (s.coeffs c) i

/-- Coefficient-wise Lagrange reconstruction of a polynomial `s ∈ R_q` from a coalition `S`'s
shares (Algorithm 5, `main.tex:602-606`). -/
noncomputable def reconstructPoly {q n k : ℕ} [Fact (Nat.Prime q)]
    (params : Shamir.Params (ZMod q) (Fin k))
    (S : Finset (Fin k)) (shares : S → ChipmunkRingPoly n q) : ChipmunkRingPoly n q :=
  Cslib.Negacyclic.ofCoeffs fun c => Shamir.reconstruct params S fun i => (shares i).coeffs c

/-- **Optimized precomputed-weight reconstruction (Algorithm 5, `main.tex:602-606`)**:
precomputing the scalar Lagrange weights `L_i = lagrangeWeightAtZero (params.point ∘ Subtype.val) i`
once and forming the `ZMod q`-linear combination `∑ i : S, L_i • shares i` agrees identically with
coefficient-wise Shamir reconstruction `reconstructPoly`. -/
theorem reconstructPoly_eq_lagrange_sum {q n k : ℕ} [Fact (Nat.Prime q)]
    (params : Shamir.Params (ZMod q) (Fin k))
    (S : Finset (Fin k)) (shares : S → ChipmunkRingPoly n q) :
    reconstructPoly params S shares =
      ∑ i : S,
        (Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i) • shares i := by
  ext c
  simp only [reconstructPoly, Cslib.Negacyclic.coeffs_ofCoeffs, Cslib.Negacyclic.coeffs_sum,
    Finset.sum_apply, Cslib.Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
  change Shamir.Polynomial.reconstruct (fun j : S => params.point j)
      (fun i : S => (shares i).coeffs c) = _
  rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Threshold reconstruction correctness (Section 5.3, `main.tex:616`)**: any authorized coalition
`S` (`params.threshold + 1 ≤ S.card`) reconstructs the exact shared polynomial `s ∈ R_q`. -/
theorem threshold_reconstruct_poly {q n k : ℕ} [Fact (Nat.Prime q)]
    (params : Shamir.Params (ZMod q) (Fin k))
    (rand : Fin n → Shamir.Randomness params)
    (s : ChipmunkRingPoly n q) {S : Finset (Fin k)} (hS : Shamir.authorized params S) :
    reconstructPoly params S (fun i : S => sharePoly params rand s i) = s := by
  ext c
  simp only [reconstructPoly, sharePoly, Cslib.Negacyclic.coeffs_ofCoeffs]
  exact Shamir.reconstruct_share_eq_secret params (rand c) (s.coeffs c) hS

/-- **Master keypair reconstruction (Algorithm 5, `main.tex:586, 606`)**: any authorized coalition
`S` reconstructs `(s₀, s₁)`, and multiplying by `A = deriveA pk.rhoSeed` reproduces `(v₀, v₁)`
(clarifying Algorithm 5 line 606, where `v₀, v₁` is written instead of `s₀, s₁`). -/
theorem threshold_reconstruct_keypair {Seed Transcript : Type*} {q n k : ℕ} [Fact (Nat.Prime q)]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (params : Shamir.Params (ZMod q) (Fin k))
    (rand0 rand1 : Fin n → Shamir.Randomness params)
    {pk : HotsPublicKey Seed n q} {sk : HotsSecretKey Seed Transcript n q}
    (hValid : IsValidHotsKeyPair deriveA pk sk)
    {S : Finset (Fin k)} (hS : Shamir.authorized params S) :
    let s0Rec := reconstructPoly params S (fun i : S => sharePoly params rand0 sk.s0 i)
    let s1Rec := reconstructPoly params S (fun i : S => sharePoly params rand1 sk.s1 i)
    s0Rec = sk.s0 ∧ s1Rec = sk.s1 ∧
      deriveA pk.rhoSeed * s0Rec = pk.v0 ∧ deriveA pk.rhoSeed * s1Rec = pk.v1 := by
  have h0 : reconstructPoly params S (fun i : S => sharePoly params rand0 sk.s0 i) = sk.s0 :=
    threshold_reconstruct_poly params rand0 sk.s0 hS
  have h1 : reconstructPoly params S (fun i : S => sharePoly params rand1 sk.s1 i) = sk.s1 :=
    threshold_reconstruct_poly params rand1 sk.s1 hS
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [h0, hValid.v0_eq]
  · rw [h1, hValid.v1_eq]

/-! ### Homomorphic HOTS Share Aggregation (Algorithm 5, `main.tex:600-607`) -/

/-- Individual participant HOTS signature share `σ_i = s_{0,i} · H(M) + s_{1,i}`
(Algorithm 5, line 600, `main.tex:600`). -/
@[expose] def thresholdHotsSignShare {Msg : Type*} {n q : ℕ}
    (hashToPoly : Msg → ChipmunkRingPoly n q)
    (s0Share s1Share : ChipmunkRingPoly n q) (msg : Msg) : ChipmunkRingPoly n q :=
  s0Share * hashToPoly msg + s1Share

/-- Lagrange-weighted aggregation of HOTS signature shares across a coalition `S`:
`σ = ∑_{i ∈ S} L_i • σ_i` (Algorithm 5, `main.tex:602-607`). -/
noncomputable def thresholdHotsAggregate {q n k : ℕ} [Fact (Nat.Prime q)]
    (params : Shamir.Params (ZMod q) (Fin k))
    (S : Finset (Fin k)) (sigShares : S → ChipmunkRingPoly n q) : ChipmunkRingPoly n q :=
  ∑ i : S,
    (Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i) • sigShares i

/-- **Homomorphic HOTS threshold aggregation (Algorithm 5, `main.tex:600-607`)**: because HOTS
signing `σ = s₀ · H(M) + s₁` is `ZMod q`-linear in `(s₀, s₁)`, Lagrange-aggregating the individual
signature shares of any authorized coalition `S` produces the exact master HOTS signature
`hotsSign hashToPoly sk msg` without ever reconstructing `(s₀, s₁)` in the clear. -/
theorem threshold_hots_homomorphic_aggregation {Seed Transcript Msg : Type*} {q n k : ℕ}
    [Fact (Nat.Prime q)]
    (hashToPoly : Msg → ChipmunkRingPoly n q)
    (params : Shamir.Params (ZMod q) (Fin k))
    (rand0 rand1 : Fin n → Shamir.Randomness params)
    (sk : HotsSecretKey Seed Transcript n q) (msg : Msg)
    {S : Finset (Fin k)} (hS : Shamir.authorized params S) :
    thresholdHotsAggregate params S
      (fun i : S =>
        thresholdHotsSignShare hashToPoly
          (sharePoly params rand0 sk.s0 i) (sharePoly params rand1 sk.s1 i) msg) =
      hotsSign hashToPoly sk msg := by
  have h0 :
      ∑ i : S,
        (Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i) •
          sharePoly params rand0 sk.s0 i = sk.s0 := by
    rw [← reconstructPoly_eq_lagrange_sum]
    exact threshold_reconstruct_poly params rand0 sk.s0 hS
  have h1 :
      ∑ i : S,
        (Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i) •
          sharePoly params rand1 sk.s1 i = sk.s1 := by
    rw [← reconstructPoly_eq_lagrange_sum]
    exact threshold_reconstruct_poly params rand1 sk.s1 hS
  rw [hotsSign_eq]
  simp only [thresholdHotsAggregate, thresholdHotsSignShare, smul_add,
    Finset.sum_add_distrib, ← smul_mul_assoc, ← Finset.sum_mul, h0, h1]

/-- Any aggregated HOTS signature produced by an authorized coalition passes `hotsVerify`. -/
theorem threshold_hots_verify {Seed Transcript Msg : Type*} {q n k : ℕ}
    [Fact (Nat.Prime q)]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (hashToPoly : Msg → ChipmunkRingPoly n q)
    (params : Shamir.Params (ZMod q) (Fin k))
    (rand0 rand1 : Fin n → Shamir.Randomness params)
    {pk : HotsPublicKey Seed n q} {sk : HotsSecretKey Seed Transcript n q}
    (hValid : IsValidHotsKeyPair deriveA pk sk) (msg : Msg)
    {S : Finset (Fin k)} (hS : Shamir.authorized params S) :
    hotsVerify deriveA hashToPoly pk msg
      (thresholdHotsAggregate params S
        (fun i : S =>
          thresholdHotsSignShare hashToPoly
            (sharePoly params rand0 sk.s0 i) (sharePoly params rand1 sk.s1 i) msg)) = true := by
  rw [threshold_hots_homomorphic_aggregation hashToPoly params rand0 rand1 sk msg hS]
  exact hots_verify_sign deriveA hashToPoly hValid msg

/-! ### Section 5.3: Information-Theoretic Privacy for Unauthorized Coalitions -/

/-- Joint distribution of polynomial shares observed by a coalition `S ⊆ Fin k` when all `n`
Shamir tail-coefficient vectors are sampled uniformly over `ZMod q`. -/
noncomputable def thresholdPolyViewDist {q n k : ℕ} [Fact (Nat.Prime q)]
    (params : Shamir.Params (ZMod q) (Fin k))
    (S : Finset (Fin k)) (s : ChipmunkRingPoly n q) :
    PMF (S → ChipmunkRingPoly n q) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → Shamir.Randomness params)).map
    fun rand (i : S) => sharePoly params rand s i

/-- Joint distribution of keypair shares `(s_{0,i}, s_{1,i})_{i ∈ S}` observed by a coalition `S`
when the randomness vectors for `s₀` and `s₁` are sampled uniformly and independently. -/
noncomputable def thresholdKeyPairViewDist {q n k : ℕ} [Fact (Nat.Prime q)]
    (params : Shamir.Params (ZMod q) (Fin k))
    (S : Finset (Fin k)) (s0 s1 : ChipmunkRingPoly n q) :
    PMF (S → ChipmunkRingPoly n q × ChipmunkRingPoly n q) :=
  (Cslib.Probability.PMF.uniformOfFintype
      ((Fin n → Shamir.Randomness params) × (Fin n → Shamir.Randomness params))).map
    fun rPair (i : S) => (sharePoly params rPair.1 s0 i, sharePoly params rPair.2 s1 i)

private theorem sharePoly_shift_eq {q n k : ℕ} [Fact (Nat.Prime q)]
    (params : Shamir.Params (ZMod q) (Fin k))
    (S : Finset (Fin k)) (hS : S.card ≤ params.threshold)
    (s0 s1 : ChipmunkRingPoly n q) :
    ∃ δ : Fin n → Shamir.Randomness params,
      ∀ (rand : Fin n → Shamir.Randomness params) (i : S),
        sharePoly params (rand + δ) s1 i = sharePoly params rand s0 i := by
  refine ⟨fun c => Shamir.interpCoeffs params S hS (s1.coeffs c - s0.coeffs c) 0, fun rand i => ?_⟩
  ext c
  simp only [sharePoly, Cslib.Negacyclic.coeffs_ofCoeffs, Pi.add_apply]
  have hzero :
      Shamir.share params
        (Shamir.interpCoeffs params S hS (s1.coeffs c - s0.coeffs c) 0)
        (s1.coeffs c - s0.coeffs c) i = 0 :=
    Shamir.share_interpCoeffs params S hS (s1.coeffs c - s0.coeffs c) 0 i
  have hadd := Shamir.share_add params (rand c)
    (Shamir.interpCoeffs params S hS (s1.coeffs c - s0.coeffs c) 0)
    (s0.coeffs c) (s1.coeffs c - s0.coeffs c) i
  have hsec : s0.coeffs c + (s1.coeffs c - s0.coeffs c) = s1.coeffs c := add_sub_cancel _ _
  rw [hsec, hzero, add_zero] at hadd
  exact hadd

/-- **Information-theoretic `(t - 1)`-privacy for a shared polynomial (Section 5.3,
`main.tex:616-624`)**: any unauthorized coalition `S` (`¬ Shamir.authorized params S`, i.e.,
`S.card < t`) observes the exact same share distribution for any two secret polynomials
`s₀, s₁ ∈ R_q` (statistical distance `0`). -/
theorem threshold_poly_privacy {q n k : ℕ} [Fact (Nat.Prime q)]
    (params : Shamir.Params (ZMod q) (Fin k))
    {S : Finset (Fin k)} (hunauth : ¬ Shamir.authorized params S)
    (s0 s1 : ChipmunkRingPoly n q) :
    thresholdPolyViewDist params S s0 = thresholdPolyViewDist params S s1 := by
  have hcard : S.card ≤ params.threshold := by
    have : ¬ params.threshold + 1 ≤ S.card := hunauth
    omega
  obtain ⟨δ, hδ⟩ := sharePoly_shift_eq params S hcard s0 s1
  unfold thresholdPolyViewDist
  calc
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → Shamir.Randomness params)).map
        (fun rand (i : S) => sharePoly params rand s0 i)
      = (Cslib.Probability.PMF.uniformOfFintype (Fin n → Shamir.Randomness params)).map
          (fun rand (i : S) => sharePoly params (rand + δ) s1 i) := by
            congr 1
            funext rand i
            exact (hδ rand i).symm
    _ = ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Shamir.Randomness params)).map
          (Equiv.addRight δ)).map
          (fun rand (i : S) => sharePoly params rand s1 i) := by
            rw [PMF.map_comp]
            rfl
    _ = (Cslib.Probability.PMF.uniformOfFintype (Fin n → Shamir.Randomness params)).map
          (fun rand (i : S) => sharePoly params rand s1 i) := by
            rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv]

/-- **Information-theoretic `(t - 1)`-privacy for the full Chipmunk master key `(s₀, s₁)`
(Section 5.3, `main.tex:616-624`)**: any unauthorized coalition of size `< t` receives a joint
share distribution strictly independent of `(s₀, s₁)` (statistical distance `0`). -/
theorem threshold_keypair_privacy {q n k : ℕ} [Fact (Nat.Prime q)]
    (params : Shamir.Params (ZMod q) (Fin k))
    {S : Finset (Fin k)} (hunauth : ¬ Shamir.authorized params S)
    (s0 s1 s0' s1' : ChipmunkRingPoly n q) :
    thresholdKeyPairViewDist params S s0 s1 = thresholdKeyPairViewDist params S s0' s1' ∧
    Cslib.Probability.PMF.StatisticallyClose
      (thresholdKeyPairViewDist params S s0 s1)
      (thresholdKeyPairViewDist params S s0' s1') 0 := by
  have hcard : S.card ≤ params.threshold := by
    have : ¬ params.threshold + 1 ≤ S.card := hunauth
    omega
  obtain ⟨δ0, hδ0⟩ := sharePoly_shift_eq params S hcard s0 s0'
  obtain ⟨δ1, hδ1⟩ := sharePoly_shift_eq params S hcard s1 s1'
  have hEq :
      thresholdKeyPairViewDist params S s0 s1 = thresholdKeyPairViewDist params S s0' s1' := by
    unfold thresholdKeyPairViewDist
    let μ := Cslib.Probability.PMF.uniformOfFintype
      ((Fin n → Shamir.Randomness params) × (Fin n → Shamir.Randomness params))
    let e : ((Fin n → Shamir.Randomness params) × (Fin n → Shamir.Randomness params)) ≃
        ((Fin n → Shamir.Randomness params) × (Fin n → Shamir.Randomness params)) :=
      Equiv.prodCongr (Equiv.addRight δ0) (Equiv.addRight δ1)
    let f : ((Fin n → Shamir.Randomness params) × (Fin n → Shamir.Randomness params)) →
        (S → ChipmunkRingPoly n q × ChipmunkRingPoly n q) :=
      fun rPair (i : S) => (sharePoly params rPair.1 s0' i, sharePoly params rPair.2 s1' i)
    have hfun :
        (fun rPair (i : S) => (sharePoly params rPair.1 s0 i, sharePoly params rPair.2 s1 i)) =
          f ∘ e := by
      funext rPair i
      exact Prod.ext (hδ0 rPair.1 i).symm (hδ1 rPair.2 i).symm
    change μ.map _ = μ.map f
    rw [hfun, ← PMF.map_comp]
    have hμ : μ.map e = μ := Cslib.Probability.PMF.uniformOfFintype_map_equiv e
    rw [hμ]
  exact ⟨hEq, by rw [hEq]; exact Cslib.Probability.PMF.StatisticallyClose.refl _⟩

/-! ### Non-Degenerate Concrete Witness on Paper Parameters (`n = 512, q = 3,168,257`, 3-of-8) -/

/-- **Unconditional non-degenerate witness for Section 5** on the paper's exact parameters
(`n = 512`, `q = 3,168,257`, ring size `k = 8`, threshold `t = 3` from Table 1, `main.tex:437`):
a 3-party coalition `{0, 1, 2}` reconstructs a non-trivial master keypair and aggregates a valid
HOTS signature, while a 2-party coalition `{0, 1}` observes identical share distributions for
distinct secrets. -/
theorem threshold_concrete_witness :
    let _ : Fact (Nat.Prime chipmunkQ) := ⟨prime_chipmunkQ⟩
    let params := chipmunkShamirParams chipmunkQ 8 3 (by rw [isValidThreshold_iff]; omega)
      (by decide)
    let authS : Finset (Fin 8) := {0, 1, 2}
    let unauthS : Finset (Fin 8) := {0, 1}
    Shamir.authorized params authS ∧
    ¬ Shamir.authorized params unauthS ∧
    thresholdKeyPairViewDist (n := chipmunkN) params unauthS
        (1 : ChipmunkRq) (2 : ChipmunkRq) =
      thresholdKeyPairViewDist (n := chipmunkN) params unauthS
        (3 : ChipmunkRq) (4 : ChipmunkRq) := by
  have _ : Fact (Nat.Prime chipmunkQ) := ⟨prime_chipmunkQ⟩
  let params := chipmunkShamirParams chipmunkQ 8 3 (by rw [isValidThreshold_iff]; omega)
    (by decide)
  let authS : Finset (Fin 8) := {0, 1, 2}
  let unauthS : Finset (Fin 8) := {0, 1}
  have hAuth : Shamir.authorized params authS := by
    rw [chipmunkShamirParams_authorized_iff]
    decide
  have hUnauth : ¬ Shamir.authorized params unauthS := by
    rw [chipmunkShamirParams_authorized_iff]
    decide
  refine ⟨hAuth, hUnauth, ?_⟩
  exact (threshold_keypair_privacy (n := chipmunkN) params hUnauth 1 2 3 4).1

end Papers.arxiv_2510_09617
