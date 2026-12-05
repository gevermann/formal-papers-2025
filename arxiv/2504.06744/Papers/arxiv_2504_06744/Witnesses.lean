module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marija Mikic, Mihajlo Srbakoski, Strahinja
   Praska, "More Efficient Stealth Address Protocol", arXiv:2504.06744,
   https://arxiv.org/abs/2504.06744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Papers.arxiv_2504_06744.EfficientCurvy
public import Papers.arxiv_2504_06744.LatticeFoundations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Intended-Domain Witnesses

This module provides unconditional, non-degenerate, intended-domain joint-hypothesis witnesses for
the main structures and theorems of `Papers.arxiv_2504_06744`:

1. **Elliptic Curve Witness (`witnessCurve`, `witnessGenerator`)**: the short-Weierstrass elliptic
   curve `E : y² = x³ + 3` over `𝔽₇` (`WeierstrassCurve (ZMod 7)`), with nonsingular generator
   `g = (1, 2)` of prime order `13`, concrete spending key `k = 5`, XOF scalar `4`, distinct
   nonzero public keys `K = 5 • g = (3, 3)` and `P = 9 • g = (4, 2)`, and concrete end-to-end
   Kyber/ML-KEM (`q = 3329, k = 2, d_u = 10, d_v = 4`) + Efficient Curvy execution verifying
   `polyInfNorm decryptionNoise < 3329 / 4`, `scanAnnouncement = some (P, S)`, and `p • g = P`.
2. **Prime-Order Group Family Witness (`witnessSchnorrDesc`)**: the concrete Schnorr prime-order
   group `(p = 23, q = 11, g = 2)` in `Cslib.Crypto.schnorrGroups`, demonstrating non-vacuity of
   the unlinkability and Discrete-Logarithm security theorems on distinct recipients `K₀ ≠ K₁`.
3. **Lattice, SVP, and SIS Witnesses**: a rank-2 non-orthogonal lattice `ℒ((2, 0), (1, 3)) ⊆ ℝ²`
   with proved exact SVP solution `(2, 0)`, and a concrete `SIS_{2, 7, 2, 3}` instance with nonzero
   short integer kernel vector `![1, 1, 1]`.
-/

public section

namespace Papers.arxiv_2504_06744

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Probability
open scoped _root_.Matrix

/-! ### 1. Elliptic Curve over `𝔽₇` (`y² = x³ + 3`, prime order `13`) -/

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Short-Weierstrass elliptic curve `E : y² = x³ + 3` over `𝔽₇` (matching the `y² = x³ + b`
secp256k1 form used on Ethereum). -/
@[expose] def witnessCurve : WeierstrassCurve (ZMod 7) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 3 }

/-- The point `(1, 2)` is nonsingular on `E : y² = x³ + 3` over `𝔽₇`. -/
theorem witnessPoint_nonsingular : witnessCurve.toAffine.Nonsingular 1 2 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  decide

/-- The nonsingular generator point `g = (1, 2)` on `E(𝔽₇)`. -/
@[expose] noncomputable def witnessGenerator : witnessCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 1 2 witnessPoint_nonsingular

private theorem pt_ns_6_3 : witnessCurve.toAffine.Nonsingular 6 3 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]; decide

private theorem pt_ns_2_2 : witnessCurve.toAffine.Nonsingular 2 2 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]; decide

private theorem pt_ns_4_5 : witnessCurve.toAffine.Nonsingular 4 5 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]; decide

private theorem pt_ns_3_3 : witnessCurve.toAffine.Nonsingular 3 3 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]; decide

private theorem pt_ns_5_3 : witnessCurve.toAffine.Nonsingular 5 3 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]; decide

private theorem pt_ns_5_4 : witnessCurve.toAffine.Nonsingular 5 4 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]; decide

private theorem pt_ns_4_2 : witnessCurve.toAffine.Nonsingular 4 2 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]; decide

private theorem witness_add_self {x y x' y' s : ZMod 7}
    {h : witnessCurve.toAffine.Nonsingular x y} {h' : witnessCurve.toAffine.Nonsingular x' y'}
    (hy : y ≠ witnessCurve.toAffine.negY x y)
    (hs : s * (y - witnessCurve.toAffine.negY x y) = 3 * x ^ 2)
    (hx' : s ^ 2 - x - x = x') (hy' : -(s * (x' - x) + y) = y') :
    WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some x' y' h' := by
  have hslope : witnessCurve.toAffine.slope x x y y = s := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    have hden : y - witnessCurve.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
    rw [div_eq_iff hden, hs]
    simp [witnessCurve]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
  congr 1
  · rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, witnessCurve]
    simpa only [zero_mul, add_zero, sub_zero] using hx'
  · rw [hslope]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, witnessCurve,
      zero_mul, add_zero, sub_zero]
    rw [hx', hy']

private theorem witness_add_ne {x₁ y₁ x₂ y₂ x' y' s : ZMod 7}
    {h₁ : witnessCurve.toAffine.Nonsingular x₁ y₁}
    {h₂ : witnessCurve.toAffine.Nonsingular x₂ y₂}
    {h' : witnessCurve.toAffine.Nonsingular x' y'}
    (hx : x₁ ≠ x₂) (hs : s * (x₁ - x₂) = y₁ - y₂)
    (hx' : s ^ 2 - x₁ - x₂ = x') (hy' : -(s * (x' - x₁) + y₁) = y') :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x' y' h' := by
  have hslope : witnessCurve.toAffine.slope x₁ x₂ y₁ y₂ = s := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    rw [div_eq_iff (sub_ne_zero.mpr hx), hs]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  congr 1
  · rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, witnessCurve]
    simpa only [zero_mul, add_zero, sub_zero] using hx'
  · rw [hslope]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, witnessCurve,
      zero_mul, add_zero, sub_zero]
    rw [hx', hy']

private theorem witnessGenerator_two :
    (2 : ℤ) • witnessGenerator = WeierstrassCurve.Affine.Point.some 6 3 pt_ns_6_3 := by
  rw [two_zsmul, witnessGenerator]
  exact witness_add_self (s := 6)
    (by simp only [witnessCurve, WeierstrassCurve.Affine.negY]; decide)
    (by simp only [witnessCurve, WeierstrassCurve.Affine.negY]; decide) (by decide) (by decide)

private theorem witnessGenerator_three :
    (3 : ℤ) • witnessGenerator = WeierstrassCurve.Affine.Point.some 2 2 pt_ns_2_2 := by
  have h3 : (3 : ℤ) • witnessGenerator = (2 : ℤ) • witnessGenerator + witnessGenerator := by
    have h := add_zsmul witnessGenerator 2 1
    rw [one_zsmul] at h
    exact h
  rw [h3, witnessGenerator_two, witnessGenerator]
  exact witness_add_ne (s := 3) (by decide) (by decide) (by decide) (by decide)

private theorem witnessGenerator_four :
    (4 : ℤ) • witnessGenerator = WeierstrassCurve.Affine.Point.some 4 5 pt_ns_4_5 := by
  have h4 : (4 : ℤ) • witnessGenerator =
      (2 : ℤ) • witnessGenerator + (2 : ℤ) • witnessGenerator := by
    rw [← add_zsmul]; norm_num
  rw [h4, witnessGenerator_two]
  exact witness_add_self (s := 4)
    (by simp only [witnessCurve, WeierstrassCurve.Affine.negY]; decide)
    (by simp only [witnessCurve, WeierstrassCurve.Affine.negY]; decide) (by decide) (by decide)

private theorem witnessGenerator_five :
    (5 : ℤ) • witnessGenerator = WeierstrassCurve.Affine.Point.some 3 3 pt_ns_3_3 := by
  have h5 : (5 : ℤ) • witnessGenerator = (4 : ℤ) • witnessGenerator + witnessGenerator := by
    have h := add_zsmul witnessGenerator 4 1
    rw [one_zsmul] at h
    exact h
  rw [h5, witnessGenerator_four, witnessGenerator]
  exact witness_add_ne (s := 1) (by decide) (by decide) (by decide) (by decide)

private theorem witnessGenerator_six :
    (6 : ℤ) • witnessGenerator = WeierstrassCurve.Affine.Point.some 5 3 pt_ns_5_3 := by
  have h6 : (6 : ℤ) • witnessGenerator =
      (3 : ℤ) • witnessGenerator + (3 : ℤ) • witnessGenerator := by
    rw [← add_zsmul]; norm_num
  rw [h6, witnessGenerator_three]
  exact witness_add_self (s := 3)
    (by simp only [witnessCurve, WeierstrassCurve.Affine.negY]; decide)
    (by simp only [witnessCurve, WeierstrassCurve.Affine.negY]; decide) (by decide) (by decide)

private theorem witnessGenerator_seven :
    (7 : ℤ) • witnessGenerator = WeierstrassCurve.Affine.Point.some 5 4 pt_ns_5_4 := by
  have h7 : (7 : ℤ) • witnessGenerator = (6 : ℤ) • witnessGenerator + witnessGenerator := by
    have h := add_zsmul witnessGenerator 6 1
    rw [one_zsmul] at h
    exact h
  rw [h7, witnessGenerator_six, witnessGenerator]
  exact witness_add_ne (s := 2) (by decide) (by decide) (by decide) (by decide)

private theorem witnessGenerator_nine :
    (9 : ℤ) • witnessGenerator = WeierstrassCurve.Affine.Point.some 4 2 pt_ns_4_2 := by
  have h9 : (9 : ℤ) • witnessGenerator =
      (5 : ℤ) • witnessGenerator + (4 : ℤ) • witnessGenerator := by
    rw [← add_zsmul]; norm_num
  rw [h9, witnessGenerator_five, witnessGenerator_four]
  exact witness_add_ne (s := 2) (by decide) (by decide) (by decide) (by decide)

/-- The point `g = (1, 2)` on `E : y² = x³ + 3` over `𝔽₇` is nonzero and has order `13` (a prime
number): `g ≠ 0` and `13 • g = 0`. -/
theorem witnessGenerator_order_thirteen :
    witnessGenerator ≠ 0 ∧ (13 : ℤ) • witnessGenerator = 0 := by
  refine ⟨?_, ?_⟩
  · simp [witnessGenerator]
  · have h13 : (13 : ℤ) • witnessGenerator =
        (6 : ℤ) • witnessGenerator + (7 : ℤ) • witnessGenerator := by
      rw [← add_zsmul]; norm_num
    rw [h13, witnessGenerator_six, witnessGenerator_seven]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
      simp only [witnessCurve, WeierstrassCurve.Affine.negY]; decide)

/-! ### 2. Concrete End-to-End ML-KEM + Efficient Curvy Witness on `E(𝔽₇)` -/

/-- Concrete Kyber-modulus ML-KEM parameter set (`q = 3329, k = 2, d_u = 10, d_v = 4`, degree
`n = 4`) for kernel-verified end-to-end execution. -/
abbrev witnessMLKEMParams : Params :=
  { n := 4, q := 3329, k := 2, η₁ := 3, η₂ := 2, du := 10, dv := 4 }

/-- **Unconditional non-degenerate end-to-end witness** for
`mlkem_efficientCurvy_correct_of_noise_lt_quarter` and `stealth_keypair_consistency` on the
genuine elliptic curve `E : y² = x³ + 3` over `𝔽₇` and an ML-KEM instance at modulus `q = 3329`
with nonzero matrix, nonzero secret/error/coin vectors, nonzero message, nonzero spending key
`K = (3, 3)`, and distinct nonzero stealth key `P = (4, 2)`. -/
theorem efficientCurvy_ellipticCurve_mlkem_witness :
    let P := witnessMLKEMParams
    let A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q) :=
      Matrix.of fun i j l => (((i.val + 1) * (j.val + 2) + l.val + 1 : ℕ) : ZMod P.q)
    let s : Fin P.k → Fin P.n → ZMod P.q := fun i l =>
      if (i.val + l.val) % 2 = 0 then (1 : ZMod P.q) else (-1 : ZMod P.q)
    let e : Fin P.k → Fin P.n → ZMod P.q := fun i l =>
      if l.val = 0 then (1 : ZMod P.q) else if i.val = 0 then (-1 : ZMod P.q) else 0
    let r : Fin P.k → Fin P.n → ZMod P.q := fun i l =>
      if l.val = i.val then (1 : ZMod P.q) else 0
    let e₁ : Fin P.k → Fin P.n → ZMod P.q := fun _ l => if l.val = 1 then (1 : ZMod P.q) else 0
    let e₂ : Fin P.n → ZMod P.q := fun l => if l.val = 2 then (1 : ZMod P.q) else 0
    let m : Fin P.n → Bool := fun l => decide (l.val % 2 = 0)
    let S : Fin 256 → Bool := fun i => decide (i.val < 4)
    let G_hash : (Fin P.n → Bool) × (Fin 256 → Bool) → (Fin 256 → Bool) × Coins P :=
      fun _ => (S, (r, e₁, e₂))
    let H_hash : PublicKey P → Fin 256 → Bool := fun _ i => decide (i.val = 0)
    let J_hash : (Fin 256 → Bool) × Ciphertext P → Fin 256 → Bool := fun _ _ => false
    let xof : (Fin 256 → Bool) → ℤ := fun bits =>
      ∑ i : Fin 8, if bits ⟨i.val, by omega⟩ then (1 : ℤ) else 0
    let viewTag : (Fin 256 → Bool) → Fin 8 → Bool :=
      prefixViewTag (by omega : 8 ≤ 256)
    let pk := moduleLWEKeyGen A s e
    let dk : MLKEM.DecapsKey P := { sk := s, pk := pk, pkHash := H_hash pk, seed := fun _ => true }
    let kem := KEMScheme.ofMLKEM P G_hash H_hash J_hash
    let R := encrypt P pk m (G_hash (m, H_hash pk)).2
    let k : ℤ := 5
    let Kpub := deriveSpendPub witnessGenerator k
    let P_stealth := senderDeriveStealthPub witnessGenerator xof Kpub S
    polyInfNorm (decryptionNoise P A s e r e₁ e₂ m) < P.q / 4 ∧
      Kpub ≠ 0 ∧ P_stealth ≠ 0 ∧ P_stealth ≠ Kpub ∧
      scanAnnouncement witnessGenerator kem xof viewTag
          (recipientViewingMaterial witnessGenerator ⟨k, dk⟩)
          (senderAnnouncement viewTag R S) = some (P_stealth, S) ∧
      recipientDeriveStealthKey xof k S • witnessGenerator = P_stealth := by
  intro P A s e r e₁ e₂ m S G_hash H_hash J_hash xof viewTag pk dk kem R k Kpub P_stealth
  have hnoise : polyInfNorm (decryptionNoise P A s e r e₁ e₂ m) < P.q / 4 := by
    decide
  have hxof : xof S = 4 := by decide
  have hK : Kpub = WeierstrassCurve.Affine.Point.some 3 3 pt_ns_3_3 := witnessGenerator_five
  have hP : P_stealth = WeierstrassCurve.Affine.Point.some 4 2 pt_ns_4_2 := by
    have hcons : P_stealth = (k + xof S) • witnessGenerator :=
      stealth_keypair_consistency witnessGenerator xof k S
    rw [hcons, hxof]
    exact witnessGenerator_nine
  have hcor := mlkem_efficientCurvy_correct_of_noise_lt_quarter witnessGenerator P rfl
    G_hash H_hash J_hash xof viewTag k A s e (fun _ => true) m r e₁ e₂ rfl hnoise
  refine ⟨hnoise, ?_, ?_, ?_, hcor.1, hcor.2⟩
  · rw [hK]; simp
  · rw [hP]; simp
  · rw [hP, hK]
    intro heq
    have hx : (4 : ZMod 7) = 3 := by
      injection heq
    exact (by decide : (4 : ZMod 7) ≠ 3) hx

/-! ### 3. Prime-Order Group Family Witness (`Cslib.Crypto.schnorrGroups`) -/

/-- Concrete Schnorr prime-order group `(p = 23, q = 11, g = 2)` in `Cslib.Crypto.schnorrGroups`. -/
@[expose] def witnessSchnorrDesc : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

/-- **Non-degenerate `PrimeOrderGroupFamily` unlinkability witness**: in the order-11 Schnorr
group `(p = 23, q = 11, g = 2)`, two distinct nonzero recipients `K₀ = 3 • g` and `K₁ = 7 • g`
produce identical uniform stealth public-key distributions under any uniform-output XOF. -/
theorem schnorrGroup_unlinkability_witness :
    let d := witnessSchnorrDesc
    let g : SchnorrGroup.Carrier d := SchnorrGroup.generator d
    let K₀ : SchnorrGroup.Carrier d := (3 : ZMod d.order) • g
    let K₁ : SchnorrGroup.Carrier d := (7 : ZMod d.order) • g
    K₀ ≠ 0 ∧ K₁ ≠ 0 ∧ K₀ ≠ K₁ ∧
      (PMF.uniformOfFintype (ZMod d.order)).map
          (fun S => senderDeriveStealthPub g id K₀ S) =
        (PMF.uniformOfFintype (ZMod d.order)).map
          (fun S => senderDeriveStealthPub g id K₁ S) := by
  intro d g K₀ K₁
  have hbi : Function.Bijective (fun α : ZMod d.order => α • g) :=
    schnorrGroups.smul_generator_bijective d
  have hinj := hbi.1
  have h0 : (0 : ZMod d.order) • g = 0 := zero_smul _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h3 : (3 : ZMod 11) = 0 := hinj (heq.trans h0.symm)
    exact (by decide : (3 : ZMod 11) ≠ 0) h3
  · intro heq
    have h7 : (7 : ZMod 11) = 0 := hinj (heq.trans h0.symm)
    exact (by decide : (7 : ZMod 11) ≠ 0) h7
  · intro heq
    have h37 : (3 : ZMod 11) = 7 := hinj heq
    exact (by decide : (3 : ZMod 11) ≠ 7) h37
  · exact stealthPub_unlinkable_of_uniform_xof hbi id
      (PMF.uniformOfFintype (ZMod d.order)) (PMF.map_id _) K₀ K₁

/-! ### 4. Lattice, SVP, and SIS Non-Degenerate Witnesses (Section 3) -/

/-- Non-orthogonal rank-2 lattice basis `b₀ = (2, 0)`, `b₁ = (1, 3)` in `ℝ²`. -/
@[expose] noncomputable def witnessLatticeBasis : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i =>
    if i = 0 then WithLp.toLp 2 ![2, 0] else WithLp.toLp 2 ![1, 3]

/-- **Non-degenerate Lattice & SVP witness** (Definitions 1 & 3): `b₀ = (2, 0)`, `b₁ = (1, 3)` is
an `ℝ`-linearly independent basis of a discrete rank-2 lattice in `ℝ²`, and `b₀` is an exact
shortest nonzero vector (`‖b₀‖ = 2 = λ₁(ℒ)`). -/
theorem lattice_svp_witness :
    IsLatticeBasis witnessLatticeBasis ∧
      IsSVPSolution (basisLattice witnessLatticeBasis) (witnessLatticeBasis 0) := by
  have hli : IsLatticeBasis witnessLatticeBasis := by
    rw [isLatticeBasis_iff, Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun (congrArg WithLp.ofLp hc) 0
    have h1 := congrFun (congrArg WithLp.ofLp hc) 1
    simp only [Fin.sum_univ_two, witnessLatticeBasis, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      WithLp.ofLp_zero, Pi.zero_apply] at h0 h1
    intro i
    fin_cases i <;> dsimp <;> linarith
  refine ⟨hli, ?_⟩
  have hmem : witnessLatticeBasis 0 ∈ basisLattice witnessLatticeBasis :=
    Submodule.subset_span (Set.mem_range_self 0)
  have hne : witnessLatticeBasis 0 ≠ 0 := by
    intro h0
    have := congrFun (congrArg WithLp.ofLp h0) 0
    simp [witnessLatticeBasis] at this
  have hnorm0 : ‖witnessLatticeBasis 0‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, witnessLatticeBasis]
  have hLne : basisLattice witnessLatticeBasis ≠ ⊥ := fun hbot =>
    hne (by rw [hbot] at hmem; exact hmem)
  have hmin : (2 : ℝ) ≤ ZLattice.minimum (basisLattice witnessLatticeBasis) := by
    rw [ZLattice.le_minimum_iff hLne]
    intro v hv hv0
    obtain ⟨x, rfl⟩ := (mem_basisLattice_iff witnessLatticeBasis v).mp hv
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv0
      simp [Fin.sum_univ_two, h.1, h.2]
    have hsq : (4 : ℝ) ≤ ‖∑ i : Fin 2, x i • witnessLatticeBasis i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, witnessLatticeBasis, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, WithLp.ofLp_add, Pi.add_apply, Real.norm_eq_abs, sq_abs]
      have hcoord0 : ((x 0 • WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ)).ofLp 0 +
          (x 1 • WithLp.toLp 2 (![1, 3] : Fin 2 → ℝ)).ofLp 0) =
          (2 * (x 0 : ℝ) + (x 1 : ℝ)) := by
        rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
        simp [mul_comm]
      have hcoord1 : ((x 0 • WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ)).ofLp 1 +
          (x 1 • WithLp.toLp 2 (![1, 3] : Fin 2 → ℝ)).ofLp 1) =
          (3 * (x 1 : ℝ)) := by
        rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
        simp [mul_comm]
      rw [hcoord0, hcoord1]
      rcases eq_or_ne (x 1) 0 with hx1 | hx1
      · have hx0 : x 0 ≠ 0 := hx_ne.resolve_right (not_not.mpr hx1)
        have hx0_sq : (1 : ℤ) ≤ x 0 ^ 2 := by rcases lt_or_gt_of_ne hx0 with h | h <;> nlinarith
        have hx0_r : (1 : ℝ) ≤ (x 0 : ℝ) ^ 2 := by exact_mod_cast hx0_sq
        rw [hx1]
        simp only [Int.cast_zero, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        nlinarith
      · have hx1_sq : (1 : ℤ) ≤ x 1 ^ 2 := by rcases lt_or_gt_of_ne hx1 with h | h <;> nlinarith
        have hx1_r : (1 : ℝ) ≤ (x 1 : ℝ) ^ 2 := by exact_mod_cast hx1_sq
        nlinarith [sq_nonneg (2 * (x 0 : ℝ) + (x 1 : ℝ))]
    nlinarith [norm_nonneg (∑ i : Fin 2, x i • witnessLatticeBasis i)]
  exact ⟨hmem, hne, by linarith⟩

/-- **Non-degenerate `SIS_{2, 7, 2, 3}` witness** (Definition 5): for the matrix
`A = [[1, 2, 4], [3, 2, 2]] ∈ ℤ₇^{2 × 3}`, the nonzero integer vector `z = (1, 1, 1)` satisfies
`‖z‖₂ = √3 ≤ 2` and `A z = 0 ∈ ℤ₇²`. -/
theorem sis_witness :
    let A : Matrix (Fin 2) (Fin 3) (ZMod 7) :=
      Matrix.of fun i j =>
        match i.val, j.val with
        | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 4
        | 1, 0 => 3 | 1, 1 => 2 | _, _ => 2
    let z : Fin 3 → ℤ := fun _ => 1
    IsSISSolution A (2 : ℝ) z := by
  intro A z
  have hsol : SIS.IsEll2Solution A ((2 : ℕ) : ℝ) z := by
    rw [SIS.isEll2Solution_nat_iff]
    refine ⟨?_, by decide, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp [z] at this
    · ext i
      fin_cases i <;> decide
  simpa only [Nat.cast_ofNat] using hsol

end Papers.arxiv_2504_06744
