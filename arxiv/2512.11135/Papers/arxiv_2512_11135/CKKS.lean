module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Negar Neda, Austin Ebel,
   Nandan Kumar Jha, Brandon Reagen, "Network and Compiler Optimizations for Efficient Linear
   Algebra Kernels in Private Transformer Inference", arXiv:2512.11135,
   https://arxiv.org/abs/2512.11135. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CKKS Polynomial Ring, RNS Decomposition, and SIMD Circuit Model

Formalizes the CKKS algebraic foundations from Section 2.1 (Table 1, `main.tex:158-204`) of
Garimella, Neda, Ebel, Jha, and Reagen, *Network and Compiler Optimizations for Efficient Linear
Algebra Kernels in Private Transformer Inference* (`arXiv:2512.11135`):

- **Plaintext ring**: `CKKSPlaintextRing Q N`, reusing `Cslib.Negacyclic (ZMod Q) N` and its
  algebra isomorphism `Cslib.Crypto.negacyclicEquiv` to `AdjoinRoot (X^N + 1)` (`main.tex:169`).
- **RNS decomposition and limb dropping**: `rnsRingEquiv` proves the Chinese Remainder Theorem ring
  isomorphism `R_{Q_L} ≃+* ∀ i, R_{q_i}` for pairwise coprime moduli `q_0, ..., q_L`
  (`main.tex:200`), and `rnsLimbDropEquiv` proves the single-limb rescaling factorization
  `R_{Q_{ℓ+1}} ≃+* R_{Q_ℓ} × R_{q_{ℓ+1}}` (`main.tex:203`).
- **Slot encoding and RLWE pair encryption**: `slotEvalHom` proves that evaluating `R[X]/(X^N + 1)`
  at `N`-th roots of `-1` yields a SIMD ring homomorphism (`main.tex:171, 175`), inhabited over `ℂ`
  by `canonicalComplexRoots`; `scaleDecode_scaleEncode_abs_sub_le` bounds rounding error by
  `1 / (2 * Δ)` (`main.tex:171`); `ckksDecrypt_encrypt` verifies `decrypt(encrypt([m])) = [m] + [e]`
  (`main.tex:173`).
- **Cyclic slot rotation and straight-line SIMD programs**: `cyclicRot` models CKKS cyclic left
  rotation (`main.tex:176, 324`), and `SimdProg` provides a straight-line CKKS program model with
  exact semantic evaluation `evalProg`, multiplicative depth `multDepth`, rotation count `rotCount`,
  distinct rotation-key set `rotKeys`, and PT-CT / CT-CT multiplication counts.
-/

public section

namespace Papers.arxiv_2512_11135

open scoped BigOperators

/-! ### Section 2.1: Negacyclic Plaintext Ring `R_Q = ℤ_Q[X]/(X^N + 1)` -/

/-- The CKKS plaintext ring `R_Q = ℤ_Q[X] / (X^N + 1)` (`main.tex:169`, Table 1),
represented canonically via `Cslib.Negacyclic (ZMod Q) N`. -/
abbrev CKKSPlaintextRing (Q N : ℕ) : Type :=
  Cslib.Negacyclic (ZMod Q) N

/-- Canonical `ZMod Q`-algebra isomorphism between `CKKSPlaintextRing Q N` and
`AdjoinRoot (X^N + 1)` over `ZMod Q` for `N ≠ 0` and nontrivial `ZMod Q` (`main.tex:169`). -/
noncomputable abbrev ckksRingEquivAdjoinRoot (Q : ℕ) [Nontrivial (ZMod Q)] {N : ℕ} (hN : N ≠ 0) :
    CKKSPlaintextRing Q N ≃ₐ[ZMod Q]
      AdjoinRoot ((Polynomial.X : Polynomial (ZMod Q)) ^ N + 1) :=
  Cslib.Crypto.negacyclicEquiv hN

/-- Lift a ring homomorphism `f : R →+* S` coefficientwise to `Cslib.Negacyclic`. -/
def negacyclicMapRingHom {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) : Cslib.Negacyclic R N →+* Cslib.Negacyclic S N where
  toFun a := Cslib.Negacyclic.ofCoeffs (f ∘ a.coeffs)
  map_one' := by
    apply Cslib.Negacyclic.coeffs_injective
    ext i
    simp only [Function.comp_apply, Cslib.Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' a b := by
    apply Cslib.Negacyclic.coeffs_injective
    simp only [Cslib.Negacyclic.coeffs_mul]
    exact Cslib.map_negacyclicMul f a.coeffs b.coeffs
  map_zero' := by
    apply Cslib.Negacyclic.coeffs_injective
    ext i
    simp [Cslib.Negacyclic.coeffs_zero]
  map_add' a b := by
    apply Cslib.Negacyclic.coeffs_injective
    ext i
    simp [Cslib.Negacyclic.coeffs_add]

/-- Coefficient formula for `negacyclicMapRingHom`. -/
@[simp] theorem negacyclicMapRingHom_coeffs {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (a : Cslib.Negacyclic R N) (i : Fin N) :
    (negacyclicMapRingHom f a).coeffs i = f (a.coeffs i) := by
  rfl

/-- Lift a ring equivalence `e : R ≃+* S` coefficientwise to `Cslib.Negacyclic`. -/
def negacyclicMapRingEquiv {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (e : R ≃+* S) : Cslib.Negacyclic R N ≃+* Cslib.Negacyclic S N where
  toFun a := negacyclicMapRingHom e.toRingHom a
  invFun b := negacyclicMapRingHom e.symm.toRingHom b
  left_inv a := by
    apply Cslib.Negacyclic.coeffs_injective
    ext i
    simp
  right_inv b := by
    apply Cslib.Negacyclic.coeffs_injective
    ext i
    simp
  map_mul' a b := map_mul (negacyclicMapRingHom e.toRingHom) a b
  map_add' a b := map_add (negacyclicMapRingHom e.toRingHom) a b

/-- Coefficient formula for `negacyclicMapRingEquiv`. -/
@[simp] theorem negacyclicMapRingEquiv_coeffs {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (e : R ≃+* S) (a : Cslib.Negacyclic R N) (i : Fin N) :
    (negacyclicMapRingEquiv e a).coeffs i = e (a.coeffs i) := by
  rfl

/-- The negacyclic ring over a product ring `∀ i, R i` is isomorphic to the product of
negacyclic rings `∀ i, Cslib.Negacyclic (R i) N`. -/
def negacyclicPiRingEquiv {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] (N : ℕ) :
    Cslib.Negacyclic (∀ i, R i) N ≃+* ∀ i, Cslib.Negacyclic (R i) N where
  toFun a i := negacyclicMapRingHom (Pi.evalRingHom R i) a
  invFun f := Cslib.Negacyclic.ofCoeffs (fun k i ↦ (f i).coeffs k)
  left_inv a := by
    apply Cslib.Negacyclic.coeffs_injective
    ext k i
    rfl
  right_inv f := by
    ext i k
    rfl
  map_mul' a b := by
    ext i k
    simp [map_mul]
  map_add' a b := by
    ext i k
    simp [map_add]

/-- Coefficient formula for `negacyclicPiRingEquiv`. -/
@[simp] theorem negacyclicPiRingEquiv_coeffs {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    (N : ℕ) (a : Cslib.Negacyclic (∀ i, R i) N) (i : ι) (k : Fin N) :
    (negacyclicPiRingEquiv R N a i).coeffs k = a.coeffs k i := by
  rfl

/-- The negacyclic ring over a binary product `R × S` is isomorphic to
`Cslib.Negacyclic R N × Cslib.Negacyclic S N`. -/
def negacyclicProdRingEquiv (R S : Type*) [CommRing R] [CommRing S] (N : ℕ) :
    Cslib.Negacyclic (R × S) N ≃+* Cslib.Negacyclic R N × Cslib.Negacyclic S N where
  toFun a := (negacyclicMapRingHom (RingHom.fst R S) a, negacyclicMapRingHom (RingHom.snd R S) a)
  invFun p := Cslib.Negacyclic.ofCoeffs (fun k ↦ (p.1.coeffs k, p.2.coeffs k))
  left_inv a := by
    apply Cslib.Negacyclic.coeffs_injective
    ext k <;> rfl
  right_inv p := by
    cases p with
    | mk a b =>
      ext k <;> rfl
  map_mul' a b := by
    ext k <;> simp [map_mul]
  map_add' a b := by
    ext k <;> simp [map_add]

/-! ### Section 2.1 (RNS & Bootstrapping): RNS Chain and Limb-Drop Isomorphisms -/

/-- Full RNS modulus `Q = Q_L = ∏_{i=0}^{L} q_i` (`main.tex:194, 200`). -/
abbrev rnsFullModulus {L : ℕ} (q : Fin (L + 1) → ℕ) : ℕ :=
  ∏ i : Fin (L + 1), q i

/-- Level-`ℓ` RNS modulus `Q_ℓ = ∏_{i=0}^{ℓ} q_i` (`main.tex:203`). -/
@[expose] def rnsLevelModulus {L : ℕ} (q : Fin (L + 1) → ℕ) (ℓ : Fin (L + 1)) : ℕ :=
  ∏ i : Fin (ℓ.val + 1), q ⟨i.val, by omega⟩

/-- At level `0`, the RNS modulus is `Q_0 = q_0` (`main.tex:203`). -/
theorem rnsLevelModulus_zero {L : ℕ} (q : Fin (L + 1) → ℕ) :
    rnsLevelModulus q ⟨0, Nat.succ_pos L⟩ = q ⟨0, Nat.succ_pos L⟩ := by
  simp [rnsLevelModulus]

/-- At the maximum level `L`, `Q_L` equals the full modulus `Q = ∏_{i=0}^{L} q_i`
(`main.tex:200`). -/
theorem rnsLevelModulus_last {L : ℕ} (q : Fin (L + 1) → ℕ) :
    rnsLevelModulus q ⟨L, Nat.lt_succ_self L⟩ = rnsFullModulus q := by
  rfl

/-- Increasing the level from `ℓ` to `ℓ + 1` multiplies the modulus by `q_{ℓ+1}`
(`main.tex:203`). -/
theorem rnsLevelModulus_succ {L : ℕ} (q : Fin (L + 1) → ℕ) {ℓ : ℕ} (hℓ : ℓ + 1 < L + 1) :
    rnsLevelModulus q ⟨ℓ + 1, hℓ⟩ =
      rnsLevelModulus q ⟨ℓ, by omega⟩ * q ⟨ℓ + 1, hℓ⟩ := by
  unfold rnsLevelModulus
  rw [Fin.prod_univ_castSucc]
  rfl

/-- RNS ring isomorphism (`main.tex:200`): for pairwise coprime moduli `q_0, ..., q_L`,
`R_Q ≃+* (R_{q_0}, ..., R_{q_L})`. -/
noncomputable def rnsRingEquiv {L : ℕ} (q : Fin (L + 1) → ℕ)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) (N : ℕ) :
    CKKSPlaintextRing (rnsFullModulus q) N ≃+*
      ∀ i : Fin (L + 1), CKKSPlaintextRing (q i) N :=
  (negacyclicMapRingEquiv (ZMod.prodEquivPi q hcop)).trans
    (negacyclicPiRingEquiv (fun i ↦ ZMod (q i)) N)

/-- Each RNS limb of `rnsRingEquiv` is obtained by reducing polynomial coefficients modulo `q_i`. -/
theorem rnsRingEquiv_coeffs {L : ℕ} (q : Fin (L + 1) → ℕ)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) (N : ℕ)
    (a : CKKSPlaintextRing (rnsFullModulus q) N) (i : Fin (L + 1)) (k : Fin N) :
    (rnsRingEquiv q hcop N a i).coeffs k =
      ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) (ZMod (q i)) (a.coeffs k) := by
  unfold rnsRingEquiv
  simp only [RingEquiv.trans_apply, negacyclicPiRingEquiv_coeffs, negacyclicMapRingEquiv_coeffs]
  exact ZMod.prodEquivPi_apply q hcop (a.coeffs k) i

/-- The partial modulus `Q_ℓ` is coprime to the next limb modulus `q_{ℓ+1}` when the RNS moduli
are pairwise coprime. -/
theorem rnsLevelModulus_coprime_succ {L : ℕ} (q : Fin (L + 1) → ℕ)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) {ℓ : ℕ} (hℓ : ℓ + 1 < L + 1) :
    Nat.Coprime (rnsLevelModulus q ⟨ℓ, by omega⟩) (q ⟨ℓ + 1, hℓ⟩) := by
  unfold rnsLevelModulus
  refine Nat.Coprime.prod_left fun i _ ↦ ?_
  exact hcop (by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    omega)

/-- Single-limb factorization for rescaling (`main.tex:203`): for pairwise coprime RNS moduli,
`R_{Q_{ℓ+1}} ≃+* R_{Q_ℓ} × R_{q_{ℓ+1}}`, separating the dropped limb `q_{ℓ+1}` from the
remaining modulus `Q_ℓ`. -/
noncomputable def rnsLimbDropEquiv {L : ℕ} (q : Fin (L + 1) → ℕ)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) {ℓ : ℕ} (hℓ : ℓ + 1 < L + 1) (N : ℕ) :
    CKKSPlaintextRing (rnsLevelModulus q ⟨ℓ + 1, hℓ⟩) N ≃+*
      CKKSPlaintextRing (rnsLevelModulus q ⟨ℓ, by omega⟩) N ×
        CKKSPlaintextRing (q ⟨ℓ + 1, hℓ⟩) N := by
  have heq : rnsLevelModulus q ⟨ℓ + 1, hℓ⟩ =
      rnsLevelModulus q ⟨ℓ, by omega⟩ * q ⟨ℓ + 1, hℓ⟩ :=
    rnsLevelModulus_succ q hℓ
  have hcrt : ZMod (rnsLevelModulus q ⟨ℓ + 1, hℓ⟩) ≃+*
      ZMod (rnsLevelModulus q ⟨ℓ, by omega⟩) × ZMod (q ⟨ℓ + 1, hℓ⟩) :=
    (ZMod.ringEquivCongr heq).trans
      (ZMod.chineseRemainder (rnsLevelModulus_coprime_succ q hcop hℓ))
  exact (negacyclicMapRingEquiv hcrt).trans (negacyclicProdRingEquiv _ _ N)

/-- Canonical ring homomorphism projecting `R_{Q_{ℓ+1}}` onto `R_{Q_ℓ}` by dropping the last
RNS limb `q_{ℓ+1}` (`main.tex:203`). -/
noncomputable def rnsDropLastLimbHom {L : ℕ} (q : Fin (L + 1) → ℕ)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) {ℓ : ℕ} (hℓ : ℓ + 1 < L + 1) (N : ℕ) :
    CKKSPlaintextRing (rnsLevelModulus q ⟨ℓ + 1, hℓ⟩) N →+*
      CKKSPlaintextRing (rnsLevelModulus q ⟨ℓ, by omega⟩) N :=
  (RingHom.fst _ _).comp (rnsLimbDropEquiv q hcop hℓ N).toRingHom

/-- The limb-drop projection `R_{Q_{ℓ+1}} →+* R_{Q_ℓ}` is surjective. -/
theorem rnsDropLastLimbHom_surjective {L : ℕ} (q : Fin (L + 1) → ℕ)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) {ℓ : ℕ} (hℓ : ℓ + 1 < L + 1) (N : ℕ) :
    Function.Surjective (rnsDropLastLimbHom q hcop hℓ N) := by
  intro y
  refine ⟨(rnsLimbDropEquiv q hcop hℓ N).symm (y, 0), ?_⟩
  simp [rnsDropLastLimbHom]

/-! ### Section 2.1 (Slot Encoding & Encryption): SIMD Ring Homomorphism, Rounding, and RLWE Pair -/

/-- Evaluation of `R[X]/(X^N + 1)` at a single root `z` with `z^N = -1` is a ring homomorphism. -/
private noncomputable def negacyclicEvalSingle {R : Type*} [CommRing R] [Nontrivial R]
    {N : ℕ} (hN : N ≠ 0) (z : R) (hz : z ^ N = -1) : Cslib.Negacyclic R N →+* R :=
  let liftHom : AdjoinRoot ((Polynomial.X : Polynomial R) ^ N + 1) →+* R :=
    AdjoinRoot.lift (RingHom.id R) z (by
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hz]
      ring)
  liftHom.comp (Cslib.Crypto.negacyclicEquiv hN).toRingHom

private theorem negacyclicEvalSingle_apply {R : Type*} [CommRing R] [Nontrivial R]
    {N : ℕ} (hN : N ≠ 0) (z : R) (hz : z ^ N = -1) (a : Cslib.Negacyclic R N) :
    negacyclicEvalSingle hN z hz a = ∑ i : Fin N, a.coeffs i * z ^ (i : ℕ) := by
  unfold negacyclicEvalSingle
  have hcomp :
      (AdjoinRoot.lift (RingHom.id R) z (by
          simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hz]
          ring))
        ((Cslib.Crypto.negacyclicEquiv hN) a) =
      ∑ i : Fin N, a.coeffs i * z ^ (i : ℕ) := by
    rw [Cslib.Crypto.negacyclicEquiv_apply]
    simp only [map_sum, map_mul, map_pow, AdjoinRoot.lift_root]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hof : (algebraMap R (AdjoinRoot ((Polynomial.X : Polynomial R) ^ N + 1))) (a.coeffs i) =
        AdjoinRoot.of _ (a.coeffs i) := rfl
    rw [hof, AdjoinRoot.lift_of]
    rfl
  exact hcomp

/-- Canonical slot-evaluation ring homomorphism (`main.tex:171, 175`): evaluating a polynomial in
`R[X]/(X^N + 1)` at `n` roots `ζ_0, ..., ζ_{n-1}` satisfying `ζ_j^N = -1` translates polynomial
addition and multiplication into exact SIMD slotwise addition and multiplication. -/
noncomputable def slotEvalHom {R : Type*} [CommRing R] [Nontrivial R] {N n : ℕ} (hN : N ≠ 0)
    (ζ : Fin n → R) (hζ : ∀ j, ζ j ^ N = -1) :
    Cslib.Negacyclic R N →+* (Fin n → R) :=
  RingHom.pi fun j ↦ negacyclicEvalSingle hN (ζ j) (hζ j)

/-- Explicit evaluation formula for `slotEvalHom` at slot `j`. -/
theorem slotEvalHom_apply {R : Type*} [CommRing R] [Nontrivial R] {N n : ℕ} (hN : N ≠ 0)
    (ζ : Fin n → R) (hζ : ∀ j, ζ j ^ N = -1) (a : Cslib.Negacyclic R N) (j : Fin n) :
    slotEvalHom hN ζ hζ a j = ∑ i : Fin N, a.coeffs i * (ζ j) ^ (i : ℕ) :=
  negacyclicEvalSingle_apply hN (ζ j) (hζ j) a

/-- Canonical complex evaluation roots `ζ_j = exp(i π (2j + 1) / (2n))` for `N = 2n`
(`main.tex:169, 171`). -/
noncomputable def canonicalComplexRoots (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (↑Real.pi * Complex.I * (2 * (j.val : ℂ) + 1) / (2 * (n : ℂ)))

/-- Every canonical complex root satisfies `ζ_j^{2n} = -1` for `n > 0`. -/
theorem canonicalComplexRoots_pow_two_mul {n : ℕ} (hn : 0 < n) (j : Fin n) :
    canonicalComplexRoots n j ^ (2 * n) = -1 := by
  unfold canonicalComplexRoots
  rw [← Complex.exp_nat_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hexp : ((2 * n : ℕ) : ℂ) *
      (↑Real.pi * Complex.I * (2 * (j.val : ℂ) + 1) / (2 * (n : ℂ))) =
      ↑Real.pi * Complex.I + (j.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    field_simp [hnC]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- Scalar scaling-and-rounding step of CKKS slot encoding (`main.tex:171`): multiply by `Δ`
and round to the nearest integer. -/
@[expose] noncomputable def scaleEncode {n : ℕ} (Δ : ℝ) (m : Fin n → ℝ) : Fin n → ℤ :=
  fun j ↦ round (Δ * m j)

/-- Scalar decoding step of CKKS slot encoding (`main.tex:171`): divide by `Δ`. -/
@[expose] noncomputable def scaleDecode {n : ℕ} (Δ : ℝ) (z : Fin n → ℤ) : Fin n → ℝ :=
  fun j ↦ (z j : ℝ) / Δ

/-- Rounding accuracy of CKKS scaling/decoding (`main.tex:171`): for any `Δ > 0`,
`decode(encode(m))` approximates `m` within `1 / (2 * Δ)` in every slot. -/
theorem scaleDecode_scaleEncode_abs_sub_le {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (m : Fin n → ℝ) (j : Fin n) :
    |scaleDecode Δ (scaleEncode Δ m) j - m j| ≤ 1 / (2 * Δ) := by
  unfold scaleDecode scaleEncode
  have hΔne : Δ ≠ 0 := ne_of_gt hΔ
  have hrewrite : ((round (Δ * m j) : ℝ) / Δ) - m j =
      ((round (Δ * m j) : ℝ) - Δ * m j) / Δ := by
    field_simp [hΔne]
  rw [hrewrite, abs_div, abs_of_pos hΔ, abs_sub_comm]
  have hround : |Δ * m j - (round (Δ * m j) : ℝ)| ≤ 1 / 2 := abs_sub_round (Δ * m j)
  calc
    |Δ * m j - (round (Δ * m j) : ℝ)| / Δ ≤ (1 / 2) / Δ := by
      exact div_le_div_of_nonneg_right hround (le_of_lt hΔ)
    _ = 1 / (2 * Δ) := by
      field_simp [hΔne]

/-- Multiplicative scale squaring and rescaling identity (`main.tex:203`): multiplying two
`Δ`-scaled values produces scale `Δ^2`, and rescaling by `q` yields scale `Δ^2 / q`. -/
theorem scale_mul_rescale {Δ q : ℝ} (hq : q ≠ 0) (x y : ℝ) :
    ((Δ * x) * (Δ * y)) / q = (Δ ^ 2 / q) * (x * y) := by
  field_simp [hq]

/-- A CKKS ciphertext `[[m]]` is a pair of polynomials `(c0, c1)` in `R_Q` (`main.tex:173`,
Table 1). -/
@[ext] structure CKKSCiphertext (Q N : ℕ) where
  /-- Constant ciphertext component `c0 ∈ R_Q`. -/
  c0 : CKKSPlaintextRing Q N
  /-- Mask ciphertext component `c1 ∈ R_Q`. -/
  c1 : CKKSPlaintextRing Q N

/-- RLWE pair encryption of a plaintext `m ∈ R_Q` with secret key `sk`, mask `a`, and noise `e`
(`main.tex:173`). -/
@[expose] def ckksEncrypt {Q N : ℕ} (sk a e m : CKKSPlaintextRing Q N) : CKKSCiphertext Q N :=
  ⟨m + e - a * sk, a⟩

/-- Linear RLWE decryption of a ciphertext `(c0, c1)` under secret key `sk` (`main.tex:173`). -/
@[expose] def ckksDecrypt {Q N : ℕ} (sk : CKKSPlaintextRing Q N)
    (ct : CKKSCiphertext Q N) : CKKSPlaintextRing Q N :=
  ct.c0 + ct.c1 * sk

/-- Ciphertext-ciphertext addition in `R_Q` (`main.tex:175`). -/
@[expose] def ckksAddCt {Q N : ℕ} (ct₁ ct₂ : CKKSCiphertext Q N) : CKKSCiphertext Q N :=
  ⟨ct₁.c0 + ct₂.c0, ct₁.c1 + ct₂.c1⟩

/-- Ciphertext-plaintext addition in `R_Q` (`main.tex:175`). -/
@[expose] def ckksAddPt {Q N : ℕ} (ct : CKKSCiphertext Q N)
    (pt : CKKSPlaintextRing Q N) : CKKSCiphertext Q N :=
  ⟨ct.c0 + pt, ct.c1⟩

/-- Approximate decryption identity (`main.tex:173`): `decrypt(encrypt([m])) = [m] + [e]`. -/
theorem ckksDecrypt_encrypt {Q N : ℕ} (sk a e m : CKKSPlaintextRing Q N) :
    ckksDecrypt sk (ckksEncrypt sk a e m) = m + e := by
  simp only [ckksDecrypt, ckksEncrypt]
  ring

/-- Homomorphic ciphertext-ciphertext addition commutes with decryption (`main.tex:175`). -/
theorem ckksDecrypt_addCt {Q N : ℕ} (sk : CKKSPlaintextRing Q N)
    (ct₁ ct₂ : CKKSCiphertext Q N) :
    ckksDecrypt sk (ckksAddCt ct₁ ct₂) = ckksDecrypt sk ct₁ + ckksDecrypt sk ct₂ := by
  simp only [ckksDecrypt, ckksAddCt]
  ring

/-- Homomorphic ciphertext-plaintext addition commutes with decryption (`main.tex:175`). -/
theorem ckksDecrypt_addPt {Q N : ℕ} (sk : CKKSPlaintextRing Q N)
    (ct : CKKSCiphertext Q N) (pt : CKKSPlaintextRing Q N) :
    ckksDecrypt sk (ckksAddPt ct pt) = ckksDecrypt sk ct + pt := by
  simp only [ckksDecrypt, ckksAddPt]
  ring

/-! ### Section 2.1 (Operations): Cyclic Slot Rotation -/

/-- Helper computing the cyclically shifted slot index `(j + k) mod n` as a `Fin n`. -/
@[expose] def cyclicIndex {n : ℕ} (j : Fin n) (k : ℤ) : Fin n :=
  have hn : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  ⟨(((j.val : ℤ) + k) % (n : ℤ)).toNat, by
    have hnn : 0 ≤ ((j.val : ℤ) + k) % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn)
    have hlt : ((j.val : ℤ) + k) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn
    omega⟩

/-- Cyclic left rotation of an `n`-slot vector by `k : ℤ` positions (`main.tex:176, 324`):
`(cyclicRot x k) j = x_{(j + k) mod n}`. Negative `k` performs a right shift (matching
`roll(|k|)` in `main.tex:398-399`). -/
@[expose] def cyclicRot {n : ℕ} {R : Type*} (x : Fin n → R) (k : ℤ) : Fin n → R :=
  fun j ↦ x (cyclicIndex j k)

/-- Pointwise evaluation of `cyclicRot` via `cyclicIndex`. -/
theorem cyclicRot_apply_index {n : ℕ} {R : Type*} (x : Fin n → R) (k : ℤ) (j : Fin n) :
    cyclicRot x k j = x (cyclicIndex j k) :=
  rfl

/-- Explicit value of `cyclicIndex j k` as a natural number. -/
theorem cyclicIndex_val {n : ℕ} (j : Fin n) (k : ℤ) :
    (cyclicIndex j k).val = (((j.val : ℤ) + k) % (n : ℤ)).toNat :=
  rfl

/-- Natural-shift index formula for `cyclicIndex`. -/
theorem cyclicIndex_natCast {n : ℕ} (j : Fin n) (k : ℕ) :
    (cyclicIndex j (k : ℤ)).val = (j.val + k) % n := by
  rw [cyclicIndex_val]
  have hcast : ((j.val : ℤ) + (k : ℤ)) % (n : ℤ) = (((j.val + k) % n : ℕ) : ℤ) := by
    rw [← Int.natCast_add, Int.natCast_emod]
  rw [hcast, Int.toNat_natCast]

/-- Natural-shift slot formula for `cyclicRot`. -/
theorem cyclicRot_nat_apply {n : ℕ} {R : Type*} (x : Fin n → R) (k : ℕ) (j : Fin n) :
    cyclicRot x (k : ℤ) j =
      x ⟨(j.val + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ := by
  unfold cyclicRot
  congr 1

/-- Right-shift (`-k`) slot formula for `cyclicRot`. -/
theorem cyclicRot_neg_nat_apply {n : ℕ} {R : Type*} (x : Fin n → R) (k : ℕ) (j : Fin n) :
    cyclicRot x (-(k : ℤ)) j =
      x ⟨(((j.val : ℤ) - (k : ℤ)) % (n : ℤ)).toNat, by
        have hn : (0 : ℤ) < (n : ℤ) :=
          Int.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
        have hlt : ((j.val : ℤ) - (k : ℤ)) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn
        omega⟩ := by
  unfold cyclicRot
  congr 1

/-- Zero cyclic shift is the identity. -/
@[simp] theorem cyclicRot_zero {n : ℕ} {R : Type*} (x : Fin n → R) :
    cyclicRot x 0 = x := by
  funext j
  unfold cyclicRot
  congr 1
  apply Fin.ext
  rw [cyclicIndex_val]
  have hlt : (j.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr j.isLt
  have hmod : ((j.val : ℤ) + 0) % (n : ℤ) = (j.val : ℤ) := by
    rw [add_zero]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg j.val) hlt
  rw [hmod, Int.toNat_natCast]

/-- Shifting twice adds the shift amounts: `Rot(Rot(x, a), b) = Rot(x, a + b)`. -/
theorem cyclicRot_add_shift {n : ℕ} {R : Type*} (x : Fin n → R) (a b : ℤ) :
    cyclicRot (cyclicRot x a) b = cyclicRot x (a + b) := by
  funext j
  unfold cyclicRot
  congr 1
  apply Fin.ext
  have hn : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hnn : 0 ≤ ((j.val : ℤ) + b) % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn)
  simp only [cyclicIndex_val]
  have h1 : ((((j.val : ℤ) + b) % (n : ℤ)).toNat : ℤ) = ((j.val : ℤ) + b) % (n : ℤ) :=
    Int.toNat_of_nonneg hnn
  have h2 : (((j.val : ℤ) + b) % (n : ℤ) + a) % (n : ℤ) = ((j.val : ℤ) + (a + b)) % (n : ℤ) := by
    rw [Int.emod_add_emod]
    congr 1
    ring
  rw [h1, h2]

/-- Zero shift leaves `cyclicIndex` unchanged. -/
@[simp] theorem cyclicIndex_zero {n : ℕ} (j : Fin n) :
    cyclicIndex j 0 = j := by
  apply Fin.ext
  rw [cyclicIndex_val]
  have hlt : (j.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr j.isLt
  have hmod : ((j.val : ℤ) + 0) % (n : ℤ) = (j.val : ℤ) := by
    rw [add_zero]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg j.val) hlt
  rw [hmod, Int.toNat_natCast]

/-- Shifting `cyclicIndex` twice adds the shifts. -/
theorem cyclicIndex_add_shift {n : ℕ} (j : Fin n) (a b : ℤ) :
    cyclicIndex (cyclicIndex j a) b = cyclicIndex j (a + b) := by
  have h := congrFun (cyclicRot_add_shift (fun i : Fin n ↦ i) b a) j
  simpa only [cyclicRot, add_comm] using h

/-- Cyclic index addition by a fixed `j` is a bijection on `Fin n`. -/
def cyclicIndexEquiv {n : ℕ} (j : Fin n) : Fin n ≃ Fin n where
  toFun r := cyclicIndex j (r.val : ℤ)
  invFun c := cyclicIndex c (-(j.val : ℤ))
  left_inv r := by
    change cyclicIndex (cyclicIndex j (r.val : ℤ)) (-(j.val : ℤ)) = r
    rw [cyclicIndex_add_shift]
    apply Fin.ext
    rw [cyclicIndex_val]
    have heq : (j.val : ℤ) + ((r.val : ℤ) + -(j.val : ℤ)) = (r.val : ℤ) := by ring
    rw [heq, Int.emod_eq_of_lt (Int.natCast_nonneg r.val) (Int.ofNat_lt.mpr r.isLt),
      Int.toNat_natCast]
  right_inv c := by
    change cyclicIndex j ((cyclicIndex c (-(j.val : ℤ))).val : ℤ) = c
    apply Fin.ext
    simp only [cyclicIndex_val]
    have hn : (0 : ℤ) < (n : ℤ) :=
      Int.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)
    have hnn : 0 ≤ ((c.val : ℤ) + -(j.val : ℤ)) % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn)
    have h1 : ((((c.val : ℤ) + -(j.val : ℤ)) % (n : ℤ)).toNat : ℤ) =
        ((c.val : ℤ) + -(j.val : ℤ)) % (n : ℤ) := Int.toNat_of_nonneg hnn
    rw [h1, Int.add_emod_emod]
    have heq : (j.val : ℤ) + ((c.val : ℤ) + -(j.val : ℤ)) = (c.val : ℤ) := by ring
    rw [heq, Int.emod_eq_of_lt (Int.natCast_nonneg c.val) (Int.ofNat_lt.mpr c.isLt),
      Int.toNat_natCast]

/-- Evaluation formula for `cyclicIndexEquiv`. -/
@[simp] theorem cyclicIndexEquiv_apply {n : ℕ} (j r : Fin n) :
    cyclicIndexEquiv j r = cyclicIndex j (r.val : ℤ) := by
  rfl

/-- Shifting by `k` depends only on `k mod n`. -/
theorem cyclicRot_emod {n : ℕ} {R : Type*} (x : Fin n → R) (k : ℤ) :
    cyclicRot x (k % (n : ℤ)) = cyclicRot x k := by
  funext j
  unfold cyclicRot
  congr 1
  apply Fin.ext
  simp only [cyclicIndex_val, Int.add_emod_emod]

/-- Shifting by a multiple of `n` is the identity. -/
theorem cyclicRot_add_len {n : ℕ} {R : Type*} (x : Fin n → R) (k : ℤ) :
    cyclicRot x (k + (n : ℤ)) = cyclicRot x k := by
  rw [← cyclicRot_emod, Int.add_emod_right, cyclicRot_emod]

/-- Inverse shift cancellation: `Rot(Rot(x, -k), k) = x`. -/
@[simp] theorem cyclicRot_neg_cancel {n : ℕ} {R : Type*} (x : Fin n → R) (k : ℤ) :
    cyclicRot (cyclicRot x (-k)) k = x := by
  rw [cyclicRot_add_shift, neg_add_cancel, cyclicRot_zero]

/-- Forward-inverse shift cancellation: `Rot(Rot(x, k), -k) = x`. -/
@[simp] theorem cyclicRot_cancel_neg {n : ℕ} {R : Type*} (x : Fin n → R) (k : ℤ) :
    cyclicRot (cyclicRot x k) (-k) = x := by
  rw [cyclicRot_add_shift, add_neg_cancel, cyclicRot_zero]

/-- Cyclic rotation distributes over pointwise vector addition. -/
theorem cyclicRot_add {n : ℕ} {R : Type*} [Add R] (x y : Fin n → R) (k : ℤ) :
    cyclicRot (x + y) k = cyclicRot x k + cyclicRot y k :=
  rfl

/-- Cyclic rotation distributes over pointwise SIMD multiplication. -/
theorem cyclicRot_mul {n : ℕ} {R : Type*} [Mul R] (x y : Fin n → R) (k : ℤ) :
    cyclicRot (x * y) k = cyclicRot x k * cyclicRot y k :=
  rfl

/-- Cyclic rotation commutes with finite sums of vectors. -/
theorem cyclicRot_sum {n : ℕ} {R ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Fin n → R) (k : ℤ) :
    cyclicRot (∑ i ∈ s, f i) k = ∑ i ∈ s, cyclicRot (f i) k := by
  funext j
  simp [cyclicRot, Finset.sum_apply]

/-- Cyclic rotation preserves constant vectors. -/
@[simp] theorem cyclicRot_const {n : ℕ} {R : Type*} (c : R) (k : ℤ) :
    cyclicRot (fun _ : Fin n ↦ c) k = fun _ ↦ c :=
  rfl

/-- Concrete verification of the paper's rotation example (`main.tex:324`):
`Rot([1, 2, 3, 4], 1) = [2, 3, 4, 1]`. -/
theorem cyclicRot_example_four :
    cyclicRot (![(1 : ℤ), 2, 3, 4]) 1 = ![2, 3, 4, 1] := by
  funext j
  fin_cases j <;> decide

/-! ### Straight-Line CKKS SIMD Program Model with Semantic Evaluation and Cost Metrics -/

/-- A single CKKS SIMD homomorphic instruction operating on `n`-slot vectors over `R`
(`main.tex:175-176`). Register indices reference previously computed slots in a straight-line
program (enabling exact accounting of shared intermediate ciphertexts such as BSGS baby steps). -/
inductive SimdInst (R : Type*) (n numInputs : ℕ) where
  /-- Load the `idx`-th encrypted input ciphertext (0 ops, depth 0). -/
  | input (idx : Fin numInputs)
  /-- Load a cleartext constant vector (0 ops, depth 0). -/
  | ptConst (p : Fin n → R)
  /-- SIMD addition of registers `i` and `j` (depth `max d_i d_j`). -/
  | add (i j : ℕ)
  /-- Plaintext-ciphertext SIMD multiplication of cleartext `p` and register `i`
  (+1 PT-CT mul, depth `d_i + 1`). -/
  | ptMul (p : Fin n → R) (i : ℕ)
  /-- Ciphertext-ciphertext SIMD multiplication of registers `i` and `j`
  (+1 CT-CT mul, depth `max d_i d_j + 1`). -/
  | ctMul (i j : ℕ)
  /-- Cyclic left rotation of register `i` by `k` slots (+1 rotation, key `k mod n`,
  depth `d_i`). -/
  | rot (k : ℤ) (i : ℕ)

/-- A straight-line CKKS SIMD program is a finite sequence of `SimdInst` steps. -/
abbrev SimdProg (R : Type*) (n numInputs : ℕ) : Type _ :=
  List (SimdInst R n numInputs)

/-- Semantic evaluation of a single CKKS SIMD instruction given encrypted inputs and current
register contents. -/
@[expose] def execInst {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (regs : ℕ → Fin n → R) :
    SimdInst R n numInputs → (Fin n → R)
  | .input idx => inputs idx
  | .ptConst p => p
  | .add i j => regs i + regs j
  | .ptMul p i => p * regs i
  | .ctMul i j => regs i * regs j
  | .rot k i => cyclicRot (regs i) k

/-- Execute a straight-line program `p` writing consecutive registers starting at `base`. -/
@[expose] def execFrom {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) :
    ℕ → (ℕ → Fin n → R) → SimdProg R n numInputs → (ℕ → Fin n → R)
  | _, regs, [] => regs
  | base, regs, inst :: rest =>
    execFrom inputs (base + 1) (Function.update regs base (execInst inputs regs inst)) rest

/-- Final output vector produced by a straight-line CKKS program (read from the last written
register `p.length - 1`). -/
@[expose] def evalProg {R : Type*} [Zero R] [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (p : SimdProg R n numInputs) : Fin n → R :=
  execFrom inputs 0 (fun _ ↦ 0) p (p.length - 1)

/-- Multiplicative depth produced by a single CKKS instruction (`main.tex:203, 287, 406`):
PT-CT and CT-CT multiplications consume one multiplicative level; additions and rotations consume
zero levels. -/
@[expose] def depthInst {R : Type*} {n numInputs : ℕ} (depths : ℕ → ℕ) :
    SimdInst R n numInputs → ℕ
  | .input _ => 0
  | .ptConst _ => 0
  | .add i j => max (depths i) (depths j)
  | .ptMul _ i => depths i + 1
  | .ctMul i j => max (depths i) (depths j) + 1
  | .rot _ i => depths i

/-- Track multiplicative depths of all registers written by `p` starting at `base`. -/
@[expose] def depthFrom {R : Type*} {n numInputs : ℕ} :
    ℕ → (ℕ → ℕ) → SimdProg R n numInputs → (ℕ → ℕ)
  | _, depths, [] => depths
  | base, depths, inst :: rest =>
    depthFrom (base + 1) (Function.update depths base (depthInst depths inst)) rest

/-- Multiplicative level consumption of a straight-line CKKS program (depth of its output
register). -/
@[expose] def multDepth {R : Type*} {n numInputs : ℕ} (p : SimdProg R n numInputs) : ℕ :=
  depthFrom 0 (fun _ ↦ 0) p (p.length - 1)

/-- Well-formedness of a straight-line program starting at register offset `base`: every
instruction reads only previously written registers `< current`. -/
@[expose] def SimdProgWF {R : Type*} {n numInputs : ℕ} :
    ℕ → SimdProg R n numInputs → Prop
  | _, [] => True
  | base, inst :: rest =>
    (match inst with
      | .input _ | .ptConst _ => True
      | .add i j | .ctMul i j => i < base ∧ j < base
      | .ptMul _ i | .rot _ i => i < base) ∧
    SimdProgWF (base + 1) rest

/-- Total number of homomorphic rotations in a `SimdProg`. -/
@[expose] def rotCount {R : Type*} {n numInputs : ℕ} : SimdProg R n numInputs → ℕ
  | [] => 0
  | .rot _ _ :: rest => 1 + rotCount rest
  | _ :: rest => rotCount rest

/-- Total number of plaintext-ciphertext multiplications in a `SimdProg`. -/
@[expose] def ptMulCount {R : Type*} {n numInputs : ℕ} : SimdProg R n numInputs → ℕ
  | [] => 0
  | .ptMul _ _ :: rest => 1 + ptMulCount rest
  | _ :: rest => ptMulCount rest

/-- Total number of ciphertext-ciphertext multiplications in a `SimdProg`. -/
@[expose] def ctMulCount {R : Type*} {n numInputs : ℕ} : SimdProg R n numInputs → ℕ
  | [] => 0
  | .ctMul _ _ :: rest => 1 + ctMulCount rest
  | _ :: rest => ctMulCount rest

/-- Set of distinct canonical rotation keys `k mod n` required by a `SimdProg` (`main.tex:176`). -/
@[expose] def rotKeys {R : Type*} {n numInputs : ℕ} : SimdProg R n numInputs → Finset ℤ
  | [] => ∅
  | .rot k _ :: rest => insert (k % (n : ℤ)) (rotKeys rest)
  | _ :: rest => rotKeys rest

/-! #### Constructor Equation and Semantic API Lemmas for `SimdProg` -/

/-- Semantic evaluation of `SimdInst.input`. -/
@[simp] theorem execInst_input {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (regs : ℕ → Fin n → R) (idx : Fin numInputs) :
    execInst inputs regs (.input idx) = inputs idx := rfl

/-- Semantic evaluation of `SimdInst.ptConst`. -/
@[simp] theorem execInst_ptConst {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (regs : ℕ → Fin n → R) (p : Fin n → R) :
    execInst inputs regs (.ptConst p) = p := rfl

/-- Semantic evaluation of `SimdInst.add`. -/
@[simp] theorem execInst_add {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (regs : ℕ → Fin n → R) (i j : ℕ) :
    execInst inputs regs (.add i j) = regs i + regs j := rfl

/-- Semantic evaluation of `SimdInst.ptMul`. -/
@[simp] theorem execInst_ptMul {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (regs : ℕ → Fin n → R) (p : Fin n → R) (i : ℕ) :
    execInst inputs regs (.ptMul p i) = p * regs i := rfl

/-- Semantic evaluation of `SimdInst.ctMul`. -/
@[simp] theorem execInst_ctMul {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (regs : ℕ → Fin n → R) (i j : ℕ) :
    execInst inputs regs (.ctMul i j) = regs i * regs j := rfl

/-- Semantic evaluation of `SimdInst.rot`. -/
@[simp] theorem execInst_rot {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (regs : ℕ → Fin n → R) (k : ℤ) (i : ℕ) :
    execInst inputs regs (.rot k i) = cyclicRot (regs i) k := rfl

/-- Executing the empty program leaves registers unchanged. -/
@[simp] theorem execFrom_nil {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (base : ℕ) (regs : ℕ → Fin n → R) :
    execFrom inputs base regs [] = regs := rfl

/-- Executing a non-empty program updates `base` and recurses on the tail. -/
@[simp] theorem execFrom_cons {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (base : ℕ) (regs : ℕ → Fin n → R)
    (inst : SimdInst R n numInputs) (rest : SimdProg R n numInputs) :
    execFrom inputs base regs (inst :: rest) =
      execFrom inputs (base + 1) (Function.update regs base (execInst inputs regs inst)) rest := rfl

/-- Characterization of `evalProg` via `execFrom`. -/
theorem evalProg_eq_execFrom {R : Type*} [Zero R] [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (p : SimdProg R n numInputs) :
    evalProg inputs p = execFrom inputs 0 (fun _ ↦ 0) p (p.length - 1) := rfl

/-- Multiplicative depth of `SimdInst.input`. -/
@[simp] theorem depthInst_input {R : Type*} {n numInputs : ℕ} (depths : ℕ → ℕ)
    (idx : Fin numInputs) :
    depthInst (R := R) (n := n) depths (.input idx) = 0 := rfl

/-- Multiplicative depth of `SimdInst.ptConst`. -/
@[simp] theorem depthInst_ptConst {R : Type*} {n numInputs : ℕ} (depths : ℕ → ℕ)
    (p : Fin n → R) :
    depthInst (numInputs := numInputs) depths (.ptConst p) = 0 := rfl

/-- Multiplicative depth of `SimdInst.add`. -/
@[simp] theorem depthInst_add {R : Type*} {n numInputs : ℕ} (depths : ℕ → ℕ) (i j : ℕ) :
    depthInst (R := R) (n := n) (numInputs := numInputs) depths (.add i j) =
      max (depths i) (depths j) := rfl

/-- Multiplicative depth of `SimdInst.ptMul`. -/
@[simp] theorem depthInst_ptMul {R : Type*} {n numInputs : ℕ} (depths : ℕ → ℕ)
    (p : Fin n → R) (i : ℕ) :
    depthInst (numInputs := numInputs) depths (.ptMul p i) = depths i + 1 := rfl

/-- Multiplicative depth of `SimdInst.ctMul`. -/
@[simp] theorem depthInst_ctMul {R : Type*} {n numInputs : ℕ} (depths : ℕ → ℕ) (i j : ℕ) :
    depthInst (R := R) (n := n) (numInputs := numInputs) depths (.ctMul i j) =
      max (depths i) (depths j) + 1 := rfl

/-- Multiplicative depth of `SimdInst.rot`. -/
@[simp] theorem depthInst_rot {R : Type*} {n numInputs : ℕ} (depths : ℕ → ℕ) (k : ℤ) (i : ℕ) :
    depthInst (R := R) (n := n) (numInputs := numInputs) depths (.rot k i) = depths i := rfl

/-- Depth tracking on the empty program leaves depths unchanged. -/
@[simp] theorem depthFrom_nil {R : Type*} {n numInputs : ℕ} (base : ℕ) (depths : ℕ → ℕ) :
    depthFrom (R := R) (n := n) (numInputs := numInputs) base depths [] = depths := rfl

/-- Depth tracking on a non-empty program updates `base` and recurses on the tail. -/
@[simp] theorem depthFrom_cons {R : Type*} {n numInputs : ℕ} (base : ℕ) (depths : ℕ → ℕ)
    (inst : SimdInst R n numInputs) (rest : SimdProg R n numInputs) :
    depthFrom base depths (inst :: rest) =
      depthFrom (base + 1) (Function.update depths base (depthInst depths inst)) rest := rfl

/-- Characterization of `multDepth` via `depthFrom`. -/
theorem multDepth_eq_depthFrom {R : Type*} {n numInputs : ℕ} (p : SimdProg R n numInputs) :
    multDepth p = depthFrom 0 (fun _ ↦ 0) p (p.length - 1) := rfl

/-- The empty program is well-formed at any base offset. -/
@[simp] theorem simdProgWF_nil {R : Type*} {n numInputs : ℕ} (base : ℕ) :
    SimdProgWF (R := R) (n := n) (numInputs := numInputs) base [] := trivial

/-- Well-formedness constructor for `SimdInst.input`. -/
theorem SimdProgWF.cons_input {R : Type*} {n numInputs : ℕ} {base : ℕ} {idx : Fin numInputs}
    {rest : SimdProg R n numInputs} (h : SimdProgWF (base + 1) rest) :
    SimdProgWF base (.input idx :: rest) := ⟨trivial, h⟩

/-- Well-formedness constructor for `SimdInst.add`. -/
theorem SimdProgWF.cons_add {R : Type*} {n numInputs : ℕ} {base i j : ℕ}
    {rest : SimdProg R n numInputs} (hi : i < base) (hj : j < base)
    (h : SimdProgWF (base + 1) rest) :
    SimdProgWF base (.add i j :: rest) := ⟨⟨hi, hj⟩, h⟩

/-- Well-formedness constructor for `SimdInst.ptMul`. -/
theorem SimdProgWF.cons_ptMul {R : Type*} {n numInputs : ℕ} {base i : ℕ} {p : Fin n → R}
    {rest : SimdProg R n numInputs} (hi : i < base) (h : SimdProgWF (base + 1) rest) :
    SimdProgWF base (.ptMul p i :: rest) := ⟨hi, h⟩

/-- Well-formedness constructor for `SimdInst.ctMul`. -/
theorem SimdProgWF.cons_ctMul {R : Type*} {n numInputs : ℕ} {base i j : ℕ}
    {rest : SimdProg R n numInputs} (hi : i < base) (hj : j < base)
    (h : SimdProgWF (base + 1) rest) :
    SimdProgWF base (.ctMul i j :: rest) := ⟨⟨hi, hj⟩, h⟩

/-- Well-formedness constructor for `SimdInst.rot`. -/
theorem SimdProgWF.cons_rot {R : Type*} {n numInputs : ℕ} {base i : ℕ} {k : ℤ}
    {rest : SimdProg R n numInputs} (hi : i < base) (h : SimdProgWF (base + 1) rest) :
    SimdProgWF base (.rot k i :: rest) := ⟨hi, h⟩

/-- Rotation count of the empty program is `0`. -/
@[simp] theorem rotCount_nil {R : Type*} {n numInputs : ℕ} :
    rotCount ([] : SimdProg R n numInputs) = 0 := rfl

/-- Rotation count skips `input`. -/
@[simp] theorem rotCount_cons_input {R : Type*} {n numInputs : ℕ} (idx : Fin numInputs)
    (rest : SimdProg R n numInputs) : rotCount (.input idx :: rest) = rotCount rest := rfl

/-- Rotation count skips `ptConst`. -/
@[simp] theorem rotCount_cons_ptConst {R : Type*} {n numInputs : ℕ} (p : Fin n → R)
    (rest : SimdProg R n numInputs) : rotCount (.ptConst p :: rest) = rotCount rest := rfl

/-- Rotation count skips `add`. -/
@[simp] theorem rotCount_cons_add {R : Type*} {n numInputs : ℕ} (i j : ℕ)
    (rest : SimdProg R n numInputs) : rotCount (.add i j :: rest) = rotCount rest := rfl

/-- Rotation count skips `ptMul`. -/
@[simp] theorem rotCount_cons_ptMul {R : Type*} {n numInputs : ℕ} (p : Fin n → R) (i : ℕ)
    (rest : SimdProg R n numInputs) : rotCount (.ptMul p i :: rest) = rotCount rest := rfl

/-- Rotation count skips `ctMul`. -/
@[simp] theorem rotCount_cons_ctMul {R : Type*} {n numInputs : ℕ} (i j : ℕ)
    (rest : SimdProg R n numInputs) : rotCount (.ctMul i j :: rest) = rotCount rest := rfl

/-- Rotation count increments on `rot`. -/
@[simp] theorem rotCount_cons_rot {R : Type*} {n numInputs : ℕ} (k : ℤ) (i : ℕ)
    (rest : SimdProg R n numInputs) : rotCount (.rot k i :: rest) = 1 + rotCount rest := rfl

/-- PT-CT multiplication count of the empty program is `0`. -/
@[simp] theorem ptMulCount_nil {R : Type*} {n numInputs : ℕ} :
    ptMulCount ([] : SimdProg R n numInputs) = 0 := rfl

/-- PT-CT multiplication count skips `input`. -/
@[simp] theorem ptMulCount_cons_input {R : Type*} {n numInputs : ℕ} (idx : Fin numInputs)
    (rest : SimdProg R n numInputs) : ptMulCount (.input idx :: rest) = ptMulCount rest := rfl

/-- PT-CT multiplication count skips `ptConst`. -/
@[simp] theorem ptMulCount_cons_ptConst {R : Type*} {n numInputs : ℕ} (p : Fin n → R)
    (rest : SimdProg R n numInputs) : ptMulCount (.ptConst p :: rest) = ptMulCount rest := rfl

/-- PT-CT multiplication count skips `add`. -/
@[simp] theorem ptMulCount_cons_add {R : Type*} {n numInputs : ℕ} (i j : ℕ)
    (rest : SimdProg R n numInputs) : ptMulCount (.add i j :: rest) = ptMulCount rest := rfl

/-- PT-CT multiplication count increments on `ptMul`. -/
@[simp] theorem ptMulCount_cons_ptMul {R : Type*} {n numInputs : ℕ} (p : Fin n → R) (i : ℕ)
    (rest : SimdProg R n numInputs) : ptMulCount (.ptMul p i :: rest) = 1 + ptMulCount rest := rfl

/-- PT-CT multiplication count skips `ctMul`. -/
@[simp] theorem ptMulCount_cons_ctMul {R : Type*} {n numInputs : ℕ} (i j : ℕ)
    (rest : SimdProg R n numInputs) : ptMulCount (.ctMul i j :: rest) = ptMulCount rest := rfl

/-- PT-CT multiplication count skips `rot`. -/
@[simp] theorem ptMulCount_cons_rot {R : Type*} {n numInputs : ℕ} (k : ℤ) (i : ℕ)
    (rest : SimdProg R n numInputs) : ptMulCount (.rot k i :: rest) = ptMulCount rest := rfl

/-- CT-CT multiplication count of the empty program is `0`. -/
@[simp] theorem ctMulCount_nil {R : Type*} {n numInputs : ℕ} :
    ctMulCount ([] : SimdProg R n numInputs) = 0 := rfl

/-- CT-CT multiplication count skips `input`. -/
@[simp] theorem ctMulCount_cons_input {R : Type*} {n numInputs : ℕ} (idx : Fin numInputs)
    (rest : SimdProg R n numInputs) : ctMulCount (.input idx :: rest) = ctMulCount rest := rfl

/-- CT-CT multiplication count skips `ptConst`. -/
@[simp] theorem ctMulCount_cons_ptConst {R : Type*} {n numInputs : ℕ} (p : Fin n → R)
    (rest : SimdProg R n numInputs) : ctMulCount (.ptConst p :: rest) = ctMulCount rest := rfl

/-- CT-CT multiplication count skips `add`. -/
@[simp] theorem ctMulCount_cons_add {R : Type*} {n numInputs : ℕ} (i j : ℕ)
    (rest : SimdProg R n numInputs) : ctMulCount (.add i j :: rest) = ctMulCount rest := rfl

/-- CT-CT multiplication count skips `ptMul`. -/
@[simp] theorem ctMulCount_cons_ptMul {R : Type*} {n numInputs : ℕ} (p : Fin n → R) (i : ℕ)
    (rest : SimdProg R n numInputs) : ctMulCount (.ptMul p i :: rest) = ctMulCount rest := rfl

/-- CT-CT multiplication count increments on `ctMul`. -/
@[simp] theorem ctMulCount_cons_ctMul {R : Type*} {n numInputs : ℕ} (i j : ℕ)
    (rest : SimdProg R n numInputs) : ctMulCount (.ctMul i j :: rest) = 1 + ctMulCount rest := rfl

/-- CT-CT multiplication count skips `rot`. -/
@[simp] theorem ctMulCount_cons_rot {R : Type*} {n numInputs : ℕ} (k : ℤ) (i : ℕ)
    (rest : SimdProg R n numInputs) : ctMulCount (.rot k i :: rest) = ctMulCount rest := rfl

/-- Rotation keys of the empty program are empty. -/
@[simp] theorem rotKeys_nil {R : Type*} {n numInputs : ℕ} :
    rotKeys ([] : SimdProg R n numInputs) = ∅ := rfl

/-- Rotation keys skip `input`. -/
@[simp] theorem rotKeys_cons_input {R : Type*} {n numInputs : ℕ} (idx : Fin numInputs)
    (rest : SimdProg R n numInputs) : rotKeys (.input idx :: rest) = rotKeys rest := rfl

/-- Rotation keys skip `ptConst`. -/
@[simp] theorem rotKeys_cons_ptConst {R : Type*} {n numInputs : ℕ} (p : Fin n → R)
    (rest : SimdProg R n numInputs) : rotKeys (.ptConst p :: rest) = rotKeys rest := rfl

/-- Rotation keys skip `add`. -/
@[simp] theorem rotKeys_cons_add {R : Type*} {n numInputs : ℕ} (i j : ℕ)
    (rest : SimdProg R n numInputs) : rotKeys (.add i j :: rest) = rotKeys rest := rfl

/-- Rotation keys skip `ptMul`. -/
@[simp] theorem rotKeys_cons_ptMul {R : Type*} {n numInputs : ℕ} (p : Fin n → R) (i : ℕ)
    (rest : SimdProg R n numInputs) : rotKeys (.ptMul p i :: rest) = rotKeys rest := rfl

/-- Rotation keys skip `ctMul`. -/
@[simp] theorem rotKeys_cons_ctMul {R : Type*} {n numInputs : ℕ} (i j : ℕ)
    (rest : SimdProg R n numInputs) : rotKeys (.ctMul i j :: rest) = rotKeys rest := rfl

/-- Rotation keys record `k mod n` on `rot`. -/
@[simp] theorem rotKeys_cons_rot {R : Type*} {n numInputs : ℕ} (k : ℤ) (i : ℕ)
    (rest : SimdProg R n numInputs) :
    rotKeys (.rot k i :: rest) = insert (k % (n : ℤ)) (rotKeys rest) := rfl

/-- Executing concatenated programs executes the first and then the second from the advanced
register offset. -/
theorem execFrom_append {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (base : ℕ) (regs : ℕ → Fin n → R)
    (p₁ p₂ : SimdProg R n numInputs) :
    execFrom inputs base regs (p₁ ++ p₂) =
      execFrom inputs (base + p₁.length) (execFrom inputs base regs p₁) p₂ := by
  induction p₁ generalizing base regs with
  | nil => simp [execFrom]
  | cons inst rest ih =>
    simp only [List.cons_append, execFrom, List.length_cons]
    rw [ih (base + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]

/-- Executing a program starting at `base` never overwrites registers `< base`. -/
theorem execFrom_eq_of_lt {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (base : ℕ) (regs : ℕ → Fin n → R)
    (p : SimdProg R n numInputs) {r : ℕ} (hr : r < base) :
    execFrom inputs base regs p r = regs r := by
  induction p generalizing base regs with
  | nil => rfl
  | cons inst rest ih =>
    simp only [execFrom]
    rw [ih (base + 1) _ (by omega), Function.update_of_ne (by omega)]

/-- Depth tracking over concatenated programs. -/
theorem depthFrom_append {R : Type*} {n numInputs : ℕ}
    (base : ℕ) (depths : ℕ → ℕ) (p₁ p₂ : SimdProg R n numInputs) :
    depthFrom base depths (p₁ ++ p₂) =
      depthFrom (base + p₁.length) (depthFrom base depths p₁) p₂ := by
  induction p₁ generalizing base depths with
  | nil => simp [depthFrom]
  | cons inst rest ih =>
    simp only [List.cons_append, depthFrom, List.length_cons]
    rw [ih (base + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]

/-- Depth tracking starting at `base` never overwrites registers `< base`. -/
theorem depthFrom_eq_of_lt {R : Type*} {n numInputs : ℕ}
    (base : ℕ) (depths : ℕ → ℕ) (p : SimdProg R n numInputs) {r : ℕ} (hr : r < base) :
    depthFrom base depths p r = depths r := by
  induction p generalizing base depths with
  | nil => rfl
  | cons inst rest ih =>
    simp only [depthFrom]
    rw [ih (base + 1) _ (by omega), Function.update_of_ne (by omega)]

/-- Well-formedness over concatenated programs. -/
theorem simdProgWF_append {R : Type*} {n numInputs : ℕ}
    (base : ℕ) (p₁ p₂ : SimdProg R n numInputs) :
    SimdProgWF base (p₁ ++ p₂) ↔ SimdProgWF base p₁ ∧ SimdProgWF (base + p₁.length) p₂ := by
  induction p₁ generalizing base with
  | nil => simp [SimdProgWF]
  | cons inst rest ih =>
    simp only [List.cons_append, SimdProgWF, List.length_cons]
    rw [ih (base + 1), Nat.add_assoc, Nat.add_comm 1 rest.length, and_assoc]

/-- Rotation count is additive over program concatenation. -/
@[simp] theorem rotCount_append {R : Type*} {n numInputs : ℕ}
    (p₁ p₂ : SimdProg R n numInputs) :
    rotCount (p₁ ++ p₂) = rotCount p₁ + rotCount p₂ := by
  induction p₁ with
  | nil => simp [rotCount]
  | cons inst rest ih =>
    cases inst <;> simp [rotCount, ih, Nat.add_assoc]

/-- PT-CT multiplication count is additive over program concatenation. -/
@[simp] theorem ptMulCount_append {R : Type*} {n numInputs : ℕ}
    (p₁ p₂ : SimdProg R n numInputs) :
    ptMulCount (p₁ ++ p₂) = ptMulCount p₁ + ptMulCount p₂ := by
  induction p₁ with
  | nil => simp [ptMulCount]
  | cons inst rest ih =>
    cases inst <;> simp [ptMulCount, ih, Nat.add_assoc]

/-- CT-CT multiplication count is additive over program concatenation. -/
@[simp] theorem ctMulCount_append {R : Type*} {n numInputs : ℕ}
    (p₁ p₂ : SimdProg R n numInputs) :
    ctMulCount (p₁ ++ p₂) = ctMulCount p₁ + ctMulCount p₂ := by
  induction p₁ with
  | nil => simp [ctMulCount]
  | cons inst rest ih =>
    cases inst <;> simp [ctMulCount, ih, Nat.add_assoc]

/-- Rotation key sets take unions under program concatenation. -/
@[simp] theorem rotKeys_append {R : Type*} {n numInputs : ℕ}
    (p₁ p₂ : SimdProg R n numInputs) :
    rotKeys (p₁ ++ p₂) = rotKeys p₁ ∪ rotKeys p₂ := by
  induction p₁ with
  | nil => simp [rotKeys]
  | cons inst rest ih =>
    cases inst <;> simp [rotKeys, ih, Finset.insert_union]

/-- The number of distinct rotation keys never exceeds the total rotation count. -/
theorem rotKeys_card_le_rotCount {R : Type*} {n numInputs : ℕ}
    (p : SimdProg R n numInputs) :
    (rotKeys p).card ≤ rotCount p := by
  induction p with
  | nil => simp [rotKeys, rotCount]
  | cons inst rest ih =>
    cases inst with
    | rot k i =>
      simp only [rotKeys, rotCount]
      exact le_trans (Finset.card_insert_le _ _) (by omega)
    | _ =>
      simpa [rotKeys, rotCount] using ih

/-! ### Non-Vacuity Witness for CKKS Ring, RNS Decomposition, and Complex Slot Homomorphism -/

/-- Non-degenerate intended-domain witness for Section 2.1: three pairwise coprime RNS moduli
`q = [5, 7, 11]` (`Q = 385`), ring degree `N = 8` (`n = 4` slots), nontrivial complex slot
evaluation homomorphism, and exact RNS limb chain `Q_0 = 5`, `Q_1 = 35`, `Q_2 = 385`. -/
theorem ckks_nonvacuity_witness :
    ∃ (q : Fin 3 → ℕ),
      Pairwise (Function.onFun Nat.Coprime q) ∧
      rnsFullModulus q = 385 ∧
      rnsLevelModulus q ⟨0, by omega⟩ = 5 ∧
      rnsLevelModulus q ⟨1, by omega⟩ = 35 ∧
      rnsLevelModulus q ⟨2, by omega⟩ = 385 ∧
      Nonempty (CKKSPlaintextRing (rnsFullModulus q) 8 ≃+*
        ∀ i : Fin 3, CKKSPlaintextRing (q i) 8) ∧
      (∀ j : Fin 4, canonicalComplexRoots 4 j ^ 8 = -1) := by
  have hcop : Pairwise (Function.onFun Nat.Coprime (![5, 7, 11] : Fin 3 → ℕ)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  refine ⟨![5, 7, 11], hcop, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rnsFullModulus, Fin.prod_univ_three]
  · simp [rnsLevelModulus]
  · simp [rnsLevelModulus, Fin.prod_univ_two]
  · simp [rnsLevelModulus, Fin.prod_univ_three]
  · exact ⟨rnsRingEquiv ![5, 7, 11] hcop 8⟩
  · intro j
    exact canonicalComplexRoots_pow_two_mul (by omega) j

end Papers.arxiv_2512_11135
