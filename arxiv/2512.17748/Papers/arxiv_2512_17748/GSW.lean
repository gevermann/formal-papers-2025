module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurelia Kusumastuti, Nikolay Tcholtchev,
   Philipp Lämmel, Sebastian Bock, Manfred Hauswirth, "Methods and Tools for Secure Quantum
   Clouds with a specific Case Study on Homomorphic Encryption", arXiv:2512.17748,
   https://arxiv.org/abs/2512.17748. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Basic
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Gadget
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gentry–Sahai–Waters (GSW) Lattice-Based Homomorphic Encryption

This module formalizes Section 4.2 (`ch:concept:gsw`, lines 373–450) and Section 5.3 (lines
582–627) of `arXiv:2512.17748`: the Minelli-style GSW homomorphic encryption construction over
`ZMod q` with Sophie Germain prime modulus `q`, gadget matrix `G`, additive ciphertext
homomorphism, and minimum-distance decryption, together with an explicit bridge to
`Cslib.Crypto.Homomorphic.GSW`.

## Main definitions

* `Papers.arxiv_2512_17748.IsSophieGermainPrime`: predicate `q.Prime ∧ (2 * q + 1).Prime`.
* `Papers.arxiv_2512_17748.gswSecretKey`, `Papers.arxiv_2512_17748.gswPublicKey`: secret vector
  `ŝ = (s ‖ 1)` and LWE public key `pk = [-A ; sᵀ A + eᵀ]`.
* `Papers.arxiv_2512_17748.gswGadgetMatrix`: the `n × (n * l)` powers-of-two block-diagonal
  gadget matrix `G = I_n ⊗ [1, 2, …, 2^(l-1)]`.
* `Papers.arxiv_2512_17748.GSWKey`, `.encrypt`, `.minDistDecrypt`: key bundle, encryption
  `C = pk * R + μ * G` (Equation (2)), and minimum-distance decoding over a candidate list.
* `Papers.arxiv_2512_17748.centeredVal`, `Papers.arxiv_2512_17748.gswNorm`,
  `Papers.arxiv_2512_17748.gswDist`: centered modular Euclidean norm and distance on
  `ι → ZMod q`.

## Main results

* `Papers.arxiv_2512_17748.gswSecretKey_vecMul_gswPublicKey`: exact LWE cancellation
  `ŝ ᵥ* pk = e`.
* `Papers.arxiv_2512_17748.gswGadgetMatrix_transpose_eq_cslib`: exact bridge relating
  `gswGadgetMatrix` at modulus `2 ^ l` to `Cslib.Crypto.Homomorphic.GSW.gadgetMatrix`.
* `Papers.arxiv_2512_17748.smul_gswSecretKey_vecMul_gswGadgetMatrix_injective`: for `0 < l`,
  the message encoding `μ ↦ μ • (ŝ ᵥ* G)` is injective on `ZMod q`.
* `Papers.arxiv_2512_17748.GSWKey.secretKey_vecMul_encrypt`: decryption phase equation
  `ŝ ᵥ* C = e ᵥ* R + μ • (ŝ ᵥ* G)` (Equation (3), `eq:gsw_dec`).
* `Papers.arxiv_2512_17748.GSWKey.secretKey_vecMul_add` and `.secretKey_vecMul_sum`:
  homomorphic addition equations (Equation (4), lines 445–447).
* `Papers.arxiv_2512_17748.GSWKey.decrypt_unique_minimizer`, `.minDistDecrypt_encrypt`, and
  `.minDistDecrypt_add`: minimum-distance decryption correctness under explicit noise margins.
* `Papers.arxiv_2512_17748.gsw_cslib_encryptWithCoins_correct`: recall bridge to
  `Cslib.Crypto.Homomorphic.GSW.decrypt_encryptWithCoins`.
* `Papers.arxiv_2512_17748.gsw_sophieGermain11_nonvacuity` and `.gsw_noisy_add_nonvacuity`:
  concrete non-degenerate noise-free and nonzero-noise witnesses for Sophie Germain prime `q = 11`
  (safe prime `23`) with homomorphic sum `2 + 3 = 5`.
-/

public section

namespace Papers.arxiv_2512_17748

open Matrix Cslib.Crypto.Homomorphic.GSW

/-! ### Sophie Germain Primes (Section 4.2, line 391) -/

/-- A natural number `q` is a **Sophie Germain prime** if both `q` and its safe prime `2q + 1`
are prime (Section 4.2, line 391 of `arXiv:2512.17748`). -/
def IsSophieGermainPrime (q : ℕ) : Prop :=
  q.Prime ∧ (2 * q + 1).Prime

/-- Unfolding characterization of `IsSophieGermainPrime`. -/
theorem isSophieGermainPrime_iff (q : ℕ) :
    IsSophieGermainPrime q ↔ q.Prime ∧ (2 * q + 1).Prime :=
  Iff.rfl

/-- Every Sophie Germain prime is nonzero. -/
theorem IsSophieGermainPrime.neZero {q : ℕ} (hq : IsSophieGermainPrime q) : NeZero q :=
  ⟨hq.1.ne_zero⟩

/-- `11` is a Sophie Germain prime (safe prime `23`). -/
theorem isSophieGermainPrime_eleven : IsSophieGermainPrime 11 := by
  refine ⟨by decide, by decide⟩

/-- `23` is a Sophie Germain prime (safe prime `47`). -/
theorem isSophieGermainPrime_twentyThree : IsSophieGermainPrime 23 := by
  refine ⟨by decide, by decide⟩

/-! ### Secret Key, Public Key, and Gadget Matrix (Section 4.2, lines 393–418) -/

/-- The expanded GSW secret vector `ŝ = (s ‖ 1) ∈ (ZMod q)^(n' + 1)`
(Section 4.2, line 393). -/
def gswSecretKey {n' q : ℕ} (s : Fin n' → ZMod q) : Fin (n' + 1) → ZMod q :=
  Fin.snoc s 1

/-- Leading coordinates of `gswSecretKey s` recover `s`. -/
@[simp]
theorem gswSecretKey_castSucc {n' q : ℕ} (s : Fin n' → ZMod q) (i : Fin n') :
    gswSecretKey s i.castSucc = s i := by
  simp [gswSecretKey]

/-- The final coordinate of `gswSecretKey s` is `1`. -/
@[simp]
theorem gswSecretKey_last {n' q : ℕ} (s : Fin n' → ZMod q) :
    gswSecretKey s (Fin.last n') = 1 := by
  simp [gswSecretKey]

/-- The Minelli-style GSW public key matrix `pk = [-A ; sᵀ A + eᵀ] ∈ (ZMod q)^((n'+1) × ι)`
(Section 4.2, lines 393–399). -/
def gswPublicKey {n' q : ℕ} {ι : Type*} (A : Matrix (Fin n') ι (ZMod q))
    (s : Fin n' → ZMod q) (e : ι → ZMod q) : Matrix (Fin (n' + 1)) ι (ZMod q) :=
  Matrix.of fun i j ↦
    Fin.lastCases ((s ᵥ* A) j + e j) (fun i' ↦ -A i' j) i

/-- Top `n'` rows of `gswPublicKey` equal `-A`. -/
@[simp]
theorem gswPublicKey_castSucc {n' q : ℕ} {ι : Type*} (A : Matrix (Fin n') ι (ZMod q))
    (s : Fin n' → ZMod q) (e : ι → ZMod q) (i : Fin n') (j : ι) :
    gswPublicKey A s e i.castSucc j = -A i j := by
  simp [gswPublicKey]

/-- Bottom row of `gswPublicKey` equals `s ᵥ* A + e`. -/
@[simp]
theorem gswPublicKey_last {n' q : ℕ} {ι : Type*} (A : Matrix (Fin n') ι (ZMod q))
    (s : Fin n' → ZMod q) (e : ι → ZMod q) (j : ι) :
    gswPublicKey A s e (Fin.last n') j = (s ᵥ* A) j + e j := by
  simp [gswPublicKey]

/-- **Fundamental LWE key cancellation**: multiplying the public key on the left by `ŝ = (s ‖ 1)`
cancels `A` and leaves exactly the error vector `e`. -/
theorem gswSecretKey_vecMul_gswPublicKey {n' q : ℕ} {ι : Type*}
    (A : Matrix (Fin n') ι (ZMod q)) (s : Fin n' → ZMod q) (e : ι → ZMod q) :
    gswSecretKey s ᵥ* gswPublicKey A s e = e := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, gswSecretKey_castSucc,
    gswSecretKey_last, gswPublicKey_castSucc, gswPublicKey_last, one_mul, mul_neg,
    Finset.sum_neg_distrib]
  ring

/-- The `n × (n * l)` block-diagonal powers-of-two gadget matrix `G`
(Section 4.2, lines 401–418): entry `(i, (j, r))` is `2 ^ r` when `i = j` and `0` otherwise. -/
def gswGadgetMatrix (n l q : ℕ) : Matrix (Fin n) (Fin n × Fin l) (ZMod q) :=
  Matrix.of fun i p ↦ if i = p.1 then (2 : ZMod q) ^ (p.2 : ℕ) else 0

/-- Entry formula for `gswGadgetMatrix`. -/
theorem gswGadgetMatrix_apply (n l q : ℕ) (i j : Fin n) (r : Fin l) :
    gswGadgetMatrix n l q i (j, r) = if i = j then (2 : ZMod q) ^ (r : ℕ) else 0 := by
  rfl

/-- **Upstream bridge**: when `q = 2 ^ l`, the transpose of `gswGadgetMatrix (n' + 1) l (2 ^ l)`
equals `Cslib.Crypto.Homomorphic.GSW.gadgetMatrix n' l` entry-for-entry. -/
theorem gswGadgetMatrix_transpose_eq_cslib (n' l : ℕ) :
    (gswGadgetMatrix (n' + 1) l (2 ^ l))ᵀ = Cslib.Crypto.Homomorphic.GSW.gadgetMatrix n' l := by
  ext ⟨j, r⟩ i
  rw [Matrix.transpose_apply, gswGadgetMatrix_apply,
    Cslib.Crypto.Homomorphic.GSW.gadgetMatrix_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Left multiplication of `gswGadgetMatrix` by a row vector `v` multiplies coordinate `j` by
`2 ^ r` in column `(j, r)`. -/
theorem vecMul_gswGadgetMatrix_apply {n l q : ℕ} (v : Fin n → ZMod q) (j : Fin n) (r : Fin l) :
    (v ᵥ* gswGadgetMatrix n l q) (j, r) = v j * (2 : ZMod q) ^ (r : ℕ) := by
  simp only [Matrix.vecMul, dotProduct, gswGadgetMatrix_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The `(last, 0)` coordinate of `ŝ ᵥ* G` is identically `1` whenever `0 < l`. -/
theorem gswSecretKey_vecMul_gswGadgetMatrix_last_zero {n' l q : ℕ} (hl : 0 < l)
    (s : Fin n' → ZMod q) :
    (gswSecretKey s ᵥ* gswGadgetMatrix (n' + 1) l q) (Fin.last n', ⟨0, hl⟩) = 1 := by
  rw [vecMul_gswGadgetMatrix_apply, gswSecretKey_last, pow_zero, mul_one]

/-- Because `(ŝ ᵥ* G) (last, 0) = 1`, the scalar encoding `μ ↦ μ • (ŝ ᵥ* G)` is injective on
`ZMod q` whenever `0 < l`. -/
theorem smul_gswSecretKey_vecMul_gswGadgetMatrix_injective {n' l q : ℕ} (hl : 0 < l)
    (s : Fin n' → ZMod q) :
    Function.Injective fun μ : ZMod q ↦ μ • (gswSecretKey s ᵥ* gswGadgetMatrix (n' + 1) l q) := by
  intro μ₁ μ₂ h
  have hcoord := congrFun h (Fin.last n', ⟨0, hl⟩)
  simp only [Pi.smul_apply, smul_eq_mul,
    gswSecretKey_vecMul_gswGadgetMatrix_last_zero hl s, mul_one] at hcoord
  exact hcoord

/-! ### Centered Modular Norm and Euclidean Distance on `ι → ZMod q` -/

/-- Centered integer representative of `x : ZMod q` in `(-q/2, q/2]`. -/
def centeredVal {q : ℕ} (x : ZMod q) : ℤ :=
  if 2 * x.val ≤ q then (x.val : ℤ) else (x.val : ℤ) - (q : ℤ)

/-- Casting `centeredVal x` back to `ZMod q` recovers `x`. -/
theorem intCast_centeredVal {q : ℕ} [NeZero q] (x : ZMod q) :
    (centeredVal x : ZMod q) = x := by
  unfold centeredVal
  split_ifs
  · push_cast
    exact ZMod.natCast_zmod_val x
  · push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]

/-- `centeredVal 0 = 0`. -/
@[simp]
theorem centeredVal_zero {q : ℕ} : centeredVal (0 : ZMod q) = 0 := by
  simp [centeredVal]

/-- `centeredVal x` achieves the minimum absolute value among all integer lifts `k : ℤ` of `x`. -/
theorem centeredVal_natAbs_le_of_intCast_eq {q : ℕ} [NeZero q] {x : ZMod q} {k : ℤ}
    (hk : (k : ZMod q) = x) :
    (centeredVal x).natAbs ≤ k.natAbs := by
  have hq : 0 < q := NeZero.pos q
  have hlt : x.val < q := ZMod.val_lt x
  have hdvd : (q : ℤ) ∣ k - (x.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hk, ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨t, ht⟩
  have hkeq : k = (x.val : ℤ) + (q : ℤ) * t := by omega
  unfold centeredVal
  split_ifs with hle
  · by_cases ht0 : t = 0
    · subst ht0; omega
    · by_cases htpos : 1 ≤ t
      · have hqt : (q : ℤ) ≤ (q : ℤ) * t := by nlinarith
        omega
      · have htneg : t ≤ -1 := by omega
        have hqt : (q : ℤ) * t ≤ -(q : ℤ) := by nlinarith
        omega
  · by_cases ht0 : t = 0
    · subst ht0; omega
    · by_cases ht1 : t = -1
      · subst ht1; omega
      · by_cases htpos : 1 ≤ t
        · have hqt : (q : ℤ) ≤ (q : ℤ) * t := by nlinarith
          omega
        · have htneg : t ≤ -2 := by omega
          have hqt : (q : ℤ) * t ≤ -2 * (q : ℤ) := by nlinarith
          omega

/-- Subadditivity of `|(centeredVal ·)|` on `ZMod q`. -/
theorem centeredVal_add_natAbs_le {q : ℕ} [NeZero q] (x y : ZMod q) :
    (centeredVal (x + y)).natAbs ≤ (centeredVal x).natAbs + (centeredVal y).natAbs := by
  have hcast : ((centeredVal x + centeredVal y : ℤ) : ZMod q) = x + y := by
    push_cast
    rw [intCast_centeredVal, intCast_centeredVal]
  have hmin := centeredVal_natAbs_le_of_intCast_eq hcast
  omega

/-- Negation symmetry of `|(centeredVal ·)|` on `ZMod q`. -/
theorem centeredVal_neg_natAbs {q : ℕ} [NeZero q] (x : ZMod q) :
    (centeredVal (-x)).natAbs = (centeredVal x).natAbs := by
  have h1 : (centeredVal (-x)).natAbs ≤ (centeredVal x).natAbs := by
    have hcast : ((-centeredVal x : ℤ) : ZMod q) = -x := by
      push_cast; rw [intCast_centeredVal]
    simpa only [Int.natAbs_neg] using centeredVal_natAbs_le_of_intCast_eq hcast
  have h2 : (centeredVal x).natAbs ≤ (centeredVal (-x)).natAbs := by
    have hcast : ((-centeredVal (-x) : ℤ) : ZMod q) = x := by
      push_cast; rw [intCast_centeredVal, neg_neg]
    simpa only [Int.natAbs_neg] using centeredVal_natAbs_le_of_intCast_eq hcast
  exact le_antisymm h1 h2

/-- `(centeredVal x).natAbs = 0` iff `x = 0`. -/
theorem centeredVal_natAbs_eq_zero_iff {q : ℕ} [NeZero q] (x : ZMod q) :
    (centeredVal x).natAbs = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hz : centeredVal x = 0 := Int.natAbs_eq_zero.mp h
    rw [← intCast_centeredVal x, hz, Int.cast_zero]
  · rintro rfl
    simp

/-- Squared centered Euclidean norm `∑ i, |centeredVal (v i)|²` on `ι → ZMod q` (computable). -/
def gswNormSq {ι : Type*} [Fintype ι] {q : ℕ} (v : ι → ZMod q) : ℕ :=
  ∑ i : ι, (centeredVal (v i)).natAbs ^ 2

/-- Centered Euclidean norm `‖centeredVal ∘ v‖₂` on `ι → ZMod q` in `EuclideanSpace ℝ ι`
(matching the Euclidean distance `‖·‖` in Section 4.2 line 441 and Section 5.3). -/
noncomputable def gswNorm {ι : Type*} [Fintype ι] {q : ℕ} (v : ι → ZMod q) : ℝ :=
  ‖(WithLp.toLp 2 (fun i ↦ ((centeredVal (v i)).natAbs : ℝ)) : EuclideanSpace ℝ ι)‖

/-- Centered modular Euclidean distance between two vectors in `ι → ZMod q`. -/
noncomputable def gswDist {ι : Type*} [Fintype ι] {q : ℕ} (u v : ι → ZMod q) : ℝ :=
  gswNorm (u - v)

/-- `gswNorm v ^ 2 = (gswNormSq v : ℝ)`. -/
theorem gswNorm_sq {ι : Type*} [Fintype ι] {q : ℕ} (v : ι → ZMod q) :
    gswNorm v ^ 2 = (gswNormSq v : ℝ) := by
  rw [gswNorm, EuclideanSpace.norm_sq_eq]
  unfold gswNormSq
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- `0 ≤ gswNorm v`. -/
theorem gswNorm_nonneg {ι : Type*} [Fintype ι] {q : ℕ} (v : ι → ZMod q) :
    0 ≤ gswNorm v :=
  norm_nonneg _

/-- `gswNorm v = 0 ↔ v = 0`. -/
theorem gswNorm_eq_zero_iff {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (v : ι → ZMod q) :
    gswNorm v = 0 ↔ v = 0 := by
  rw [gswNorm, norm_eq_zero]
  constructor
  · intro h
    funext i
    have hi : ((centeredVal (v i)).natAbs : ℝ) = 0 := by
      have := congrFun (congrArg WithLp.ofLp h) i
      simpa using this
    exact (centeredVal_natAbs_eq_zero_iff (v i)).mp (Nat.cast_eq_zero.mp hi)
  · rintro rfl
    ext i
    simp

/-- `gswNorm (-v) = gswNorm v`. -/
theorem gswNorm_neg {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (v : ι → ZMod q) :
    gswNorm (-v) = gswNorm v := by
  unfold gswNorm
  congr 1
  ext i
  simp [centeredVal_neg_natAbs]

/-- Triangle inequality for `gswNorm` on `ι → ZMod q`. -/
theorem gswNorm_add_le {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (u v : ι → ZMod q) :
    gswNorm (u + v) ≤ gswNorm u + gswNorm v := by
  let xu : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ ((centeredVal (u i)).natAbs : ℝ))
  let xv : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ ((centeredVal (v i)).natAbs : ℝ))
  let xuv : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ ((centeredVal ((u + v) i)).natAbs : ℝ))
  have hle : ‖xuv‖ ≤ ‖xu + xv‖ := by
    have hsq : ‖xuv‖ ^ 2 ≤ ‖xu + xv‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord :
          ((centeredVal ((u + v) i)).natAbs : ℝ) ≤
            ((centeredVal (u i)).natAbs : ℝ) + ((centeredVal (v i)).natAbs : ℝ) := by
        exact_mod_cast centeredVal_add_natAbs_le (u i) (v i)
      have hnn : 0 ≤ ((centeredVal ((u + v) i)).natAbs : ℝ) := by positivity
      have hnn2 :
          0 ≤ ((centeredVal (u i)).natAbs : ℝ) + ((centeredVal (v i)).natAbs : ℝ) := by
        positivity
      simp only [xuv, xu, xv, PiLp.add_apply, Real.norm_eq_abs,
        abs_of_nonneg hnn, abs_of_nonneg hnn2]
      nlinarith
    nlinarith [norm_nonneg xuv, norm_nonneg (xu + xv)]
  exact hle.trans (norm_add_le xu xv)

/-- Symmetry of `gswDist`. -/
theorem gswDist_comm {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (u v : ι → ZMod q) :
    gswDist u v = gswDist v u := by
  unfold gswDist
  rw [← neg_sub v u, gswNorm_neg]

/-- Triangle inequality for `gswDist`. -/
theorem gswDist_triangle {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (u v w : ι → ZMod q) :
    gswDist u w ≤ gswDist u v + gswDist v w := by
  unfold gswDist
  have hsub : u - w = (u - v) + (v - w) := by abel
  rw [hsub]
  exact gswNorm_add_le (u - v) (v - w)

/-- Strict comparison equivalence between `gswDist` and computable `gswNormSq`. -/
theorem gswNormSq_lt_iff_gswDist_lt {ι : Type*} [Fintype ι] {q : ℕ}
    (u₁ v₁ u₂ v₂ : ι → ZMod q) :
    gswNormSq (u₁ - v₁) < gswNormSq (u₂ - v₂) ↔ gswDist u₁ v₁ < gswDist u₂ v₂ := by
  have h1 : (gswNormSq (u₁ - v₁) : ℝ) = gswDist u₁ v₁ ^ 2 := (gswNorm_sq (u₁ - v₁)).symm
  have h2 : (gswNormSq (u₂ - v₂) : ℝ) = gswDist u₂ v₂ ^ 2 := (gswNorm_sq (u₂ - v₂)).symm
  have hn1 : 0 ≤ gswDist u₁ v₁ := gswNorm_nonneg _
  have hn2 : 0 ≤ gswDist u₂ v₂ := gswNorm_nonneg _
  constructor
  · intro hlt
    have hltR : gswDist u₁ v₁ ^ 2 < gswDist u₂ v₂ ^ 2 := by
      rw [← h1, ← h2]
      exact_mod_cast hlt
    nlinarith
  · intro hlt
    have hltR : (gswNormSq (u₁ - v₁) : ℝ) < (gswNormSq (u₂ - v₂) : ℝ) := by
      rw [h1, h2]
      nlinarith
    exact_mod_cast hltR

/-! ### GSW Key Bundle, Encryption, Homomorphic Addition & Minimum-Distance Decryption -/

/-- Key bundle for the Minelli-style GSW homomorphic encryption scheme over `ZMod q`
(Section 4.2, lines 391–449 of `arXiv:2512.17748`), with dimension `n = n' + 1`, gadget width
`l` (set to `⌈log₂ q⌉` in the paper), and `m = (n' + 1) * l` indexed by `Fin (n' + 1) × Fin l`. -/
@[ext]
structure GSWKey (n' l q : ℕ) where
  /-- Public random matrix `A ∈ (ZMod q)^(n' × ((n' + 1) * l))`. -/
  matA : Matrix (Fin n') (Fin (n' + 1) × Fin l) (ZMod q)
  /-- Secret vector `s ∈ (ZMod q)^n'`. -/
  secret : Fin n' → ZMod q
  /-- LWE error vector `e ∈ (ZMod q)^((n' + 1) * l)`. -/
  error : Fin (n' + 1) × Fin l → ZMod q

namespace GSWKey

/-- Expanded secret vector `ŝ = (s ‖ 1)`. -/
def secretKey {n' l q : ℕ} (key : GSWKey n' l q) : Fin (n' + 1) → ZMod q :=
  gswSecretKey key.secret

/-- Public key matrix `pk = [-A ; sᵀ A + eᵀ]`. -/
def publicKey {n' l q : ℕ} (key : GSWKey n' l q) :
    Matrix (Fin (n' + 1)) (Fin (n' + 1) × Fin l) (ZMod q) :=
  gswPublicKey key.matA key.secret key.error

/-- Target vector `ŝᵀ G` used in decryption (Section 4.2, lines 439–441). -/
def secretGadget {n' l q : ℕ} (key : GSWKey n' l q) : Fin (n' + 1) × Fin l → ZMod q :=
  key.secretKey ᵥ* gswGadgetMatrix (n' + 1) l q

/-- **GSW encryption** (Section 4.2, Equation (2) `eq:gsw_enc`, lines 422–429):
given message `μ : ZMod q` and random binary matrix `R : Matrix _ _ Bool`,
`C = pk * R + μ • G ∈ (ZMod q)^(n × m)`. -/
def encrypt {n' l q : ℕ} (key : GSWKey n' l q) (μ : ZMod q)
    (R : Matrix (Fin (n' + 1) × Fin l) (Fin (n' + 1) × Fin l) Bool) :
    Matrix (Fin (n' + 1)) (Fin (n' + 1) × Fin l) (ZMod q) :=
  key.publicKey * bitMatrix (ZMod q) R + μ • gswGadgetMatrix (n' + 1) l q

/-- **GSW decryption phase identity** (Section 4.2, Equation (3) `eq:gsw_dec`, lines 433–440):
`ŝᵀ C = eᵀ R + μ (ŝᵀ G)`. -/
theorem secretKey_vecMul_encrypt {n' l q : ℕ} (key : GSWKey n' l q) (μ : ZMod q)
    (R : Matrix (Fin (n' + 1) × Fin l) (Fin (n' + 1) × Fin l) Bool) :
    key.secretKey ᵥ* key.encrypt μ R =
      key.error ᵥ* bitMatrix (ZMod q) R + μ • key.secretGadget := by
  unfold encrypt secretGadget
  rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, Matrix.vecMul_smul]
  simp only [secretKey, publicKey, gswSecretKey_vecMul_gswPublicKey]

/-- **Ciphertext-level additive homomorphism**: adding two ciphertexts sums both their randomness
matrices and their plaintexts. -/
theorem encrypt_add_encrypt {n' l q : ℕ} (key : GSWKey n' l q) (μ₁ μ₂ : ZMod q)
    (R₁ R₂ : Matrix (Fin (n' + 1) × Fin l) (Fin (n' + 1) × Fin l) Bool) :
    key.encrypt μ₁ R₁ + key.encrypt μ₂ R₂ =
      key.publicKey * (bitMatrix (ZMod q) R₁ + bitMatrix (ZMod q) R₂) +
        (μ₁ + μ₂) • gswGadgetMatrix (n' + 1) l q := by
  unfold encrypt
  rw [Matrix.mul_add, add_smul]
  abel

/-- **Homomorphic addition phase equation** (Section 4.2, Equation (4), lines 443–449):
for `C⁺ = C₁ + C₂`, `ŝᵀ C⁺ = (eᵀ R₁ + eᵀ R₂) + (μ₁ + μ₂) (ŝᵀ G)`. -/
theorem secretKey_vecMul_add {n' l q : ℕ} (key : GSWKey n' l q) (μ₁ μ₂ : ZMod q)
    (R₁ R₂ : Matrix (Fin (n' + 1) × Fin l) (Fin (n' + 1) × Fin l) Bool) :
    key.secretKey ᵥ* (key.encrypt μ₁ R₁ + key.encrypt μ₂ R₂) =
      (key.error ᵥ* bitMatrix (ZMod q) R₁ + key.error ᵥ* bitMatrix (ZMod q) R₂) +
        (μ₁ + μ₂) • key.secretGadget := by
  rw [Matrix.vecMul_add, key.secretKey_vecMul_encrypt, key.secretKey_vecMul_encrypt, add_smul]
  abel

/-- Multi-summand homomorphic addition phase equation for any finite family of ciphertexts. -/
theorem secretKey_vecMul_sum {n' l q : ℕ} {ι : Type*} (key : GSWKey n' l q) (s : Finset ι)
    (μ : ι → ZMod q)
    (R : ι → Matrix (Fin (n' + 1) × Fin l) (Fin (n' + 1) × Fin l) Bool) :
    key.secretKey ᵥ* (∑ i ∈ s, key.encrypt (μ i) (R i)) =
      (∑ i ∈ s, key.error ᵥ* bitMatrix (ZMod q) (R i)) +
        (∑ i ∈ s, μ i) • key.secretGadget := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      Matrix.vecMul_add, key.secretKey_vecMul_encrypt, ih, add_smul]
    abel

/-- Coordinatewise noise bound for a binary subset sum `e ᵥ* R` when the key error lifts to
integers bounded in absolute value by `B`. -/
theorem centeredVal_error_vecMul_bitMatrix_le {n' l q B : ℕ} [NeZero q]
    (eInt : Fin (n' + 1) × Fin l → ℤ)
    (he : ∀ j, (eInt j).natAbs ≤ B)
    (R : Matrix (Fin (n' + 1) × Fin l) (Fin (n' + 1) × Fin l) Bool)
    (i : Fin (n' + 1) × Fin l) :
    (centeredVal (((fun j ↦ (eInt j : ZMod q)) ᵥ* bitMatrix (ZMod q) R) i)).natAbs ≤
      (n' + 1) * l * B := by
  let k : ℤ := ∑ j : Fin (n' + 1) × Fin l, eInt j * ((R j i).toNat : ℤ)
  have hcast : (k : ZMod q) = ((fun j ↦ (eInt j : ZMod q)) ᵥ* bitMatrix (ZMod q) R) i := by
    simp only [k, Matrix.vecMul, dotProduct, bitMatrix_apply, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast]
  have hmin := centeredVal_natAbs_le_of_intCast_eq hcast
  have hsum : k.natAbs ≤ ∑ j : Fin (n' + 1) × Fin l, B := by
    calc
      k.natAbs ≤ ∑ j : Fin (n' + 1) × Fin l, (eInt j * ((R j i).toNat : ℤ)).natAbs :=
        Int.natAbs_sum_le _ _
      _ ≤ ∑ j : Fin (n' + 1) × Fin l, B := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        cases R j i
        · simp
        · simpa using he j
  have hcard : (∑ _j : Fin (n' + 1) × Fin l, B) = (n' + 1) * l * B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul]
  omega

/-- **Unique minimum-distance decryption theorem** (Section 4.2, line 441): for any ciphertext `C`
satisfying `ŝᵀ C = err + μ (ŝᵀ G)`, if `2 * gswNorm err` is strictly smaller than the distance
from `μ (ŝᵀ G)` to `μ' (ŝᵀ G)` for every other candidate `μ' ≠ μ`, then `μ` uniquely minimizes
the modular Euclidean distance `gswDist (μ' • (ŝᵀ G)) (ŝᵀ C)`. -/
theorem decrypt_unique_minimizer {n' l q : ℕ} [NeZero q] (key : GSWKey n' l q)
    (C : Matrix (Fin (n' + 1)) (Fin (n' + 1) × Fin l) (ZMod q))
    (μ : ZMod q) (err : Fin (n' + 1) × Fin l → ZMod q)
    (hphase : key.secretKey ᵥ* C = err + μ • key.secretGadget)
    (μ' : ZMod q)
    (hmargin : 2 * gswNorm err < gswDist (μ' • key.secretGadget) (μ • key.secretGadget)) :
    gswDist (μ • key.secretGadget) (key.secretKey ᵥ* C) <
      gswDist (μ' • key.secretGadget) (key.secretKey ᵥ* C) := by
  have hd1 : gswDist (μ • key.secretGadget) (key.secretKey ᵥ* C) = gswNorm err := by
    rw [hphase, gswDist]
    have hsub : μ • key.secretGadget - (err + μ • key.secretGadget) = -err := by abel
    rw [hsub, gswNorm_neg]
  have htri :
      gswDist (μ' • key.secretGadget) (μ • key.secretGadget) ≤
        gswDist (μ' • key.secretGadget) (key.secretKey ᵥ* C) +
          gswDist (key.secretKey ᵥ* C) (μ • key.secretGadget) :=
    gswDist_triangle _ _ _
  rw [gswDist_comm (key.secretKey ᵥ* C) (μ • key.secretGadget), hd1] at htri
  linarith

private def minStep {α : Type*} (score : α → ℕ) (acc : Option α) (y : α) : Option α :=
  match acc with
  | none => some y
  | some b => if score y < score b then some y else some b

/-- Computable minimum-distance GSW decoder over a finite list of candidate plaintexts
(matching Section 5.3, lines 616–626 of `arXiv:2512.17748`). -/
def minDistDecrypt {n' l q : ℕ} (key : GSWKey n' l q) (candidates : List (ZMod q))
    (C : Matrix (Fin (n' + 1)) (Fin (n' + 1) × Fin l) (ZMod q)) : Option (ZMod q) :=
  candidates.foldl
    (minStep fun μ ↦ gswNormSq (μ • key.secretGadget - key.secretKey ᵥ* C))
    none

private theorem foldl_min_eq_some {α : Type*} (score : α → ℕ) :
    ∀ (xs : List α) (best : α),
      (∀ x ∈ xs, score best < score x ∨ x = best) →
      xs.foldl (minStep score) (some best) = some best := by
  intro xs
  induction xs with
  | nil => intro _ _; rfl
  | cons y ys ih =>
    intro best h
    have hy := h y (by simp)
    have hnotlt : ¬ score y < score best := by
      rcases hy with hlt | rfl
      · omega
      · exact Nat.lt_irrefl _
    simp only [List.foldl_cons, minStep, hnotlt, ↓reduceIte]
    exact ih best fun x hx ↦ h x (by simp [hx])

private theorem foldl_min_find_unique {α : Type*} (score : α → ℕ) (μ : α) :
    ∀ (xs : List α) (acc : Option α),
      μ ∈ xs →
      (∀ x ∈ xs, x ≠ μ → score μ < score x) →
      (∀ b, acc = some b → b ≠ μ → score μ < score b) →
      xs.foldl (minStep score) acc = some μ := by
  intro xs
  induction xs with
  | nil => intro _ hmem; simp at hmem
  | cons y ys ih =>
    intro acc hmem huniq hacc
    rcases List.mem_cons.mp hmem with hμy | hmemys
    · subst hμy
      cases acc with
      | none =>
        simp only [List.foldl_cons, minStep]
        exact foldl_min_eq_some score ys μ fun x hx ↦ by
          by_cases hxy : x = μ
          · exact Or.inr hxy
          · exact Or.inl (huniq x (by simp [hx]) hxy)
      | some b =>
        simp only [List.foldl_cons, minStep]
        by_cases hby : b = μ
        · subst hby
          simp only [Nat.lt_irrefl, ↓reduceIte]
          exact foldl_min_eq_some score ys b fun x hx ↦ by
            by_cases hxb : x = b
            · exact Or.inr hxb
            · exact Or.inl (huniq x (by simp [hx]) hxb)
        · have hlt : score μ < score b := hacc b rfl hby
          simp only [hlt, ↓reduceIte]
          exact foldl_min_eq_some score ys μ fun x hx ↦ by
            by_cases hxy : x = μ
            · exact Or.inr hxy
            · exact Or.inl (huniq x (by simp [hx]) hxy)
    · simp only [List.foldl_cons]
      refine ih (minStep score acc y) hmemys (fun x hx ↦ huniq x (by simp [hx])) ?_
      intro c hc hcne
      cases acc with
      | none =>
        simp only [minStep, Option.some.injEq] at hc
        subst hc
        exact huniq y (by simp) hcne
      | some a =>
        simp only [minStep] at hc
        by_cases hlt : score y < score a
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact huniq y (by simp) hcne
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact hacc a rfl hcne

/-- **Exact minimum-distance decryption of a fresh ciphertext** under an explicit noise margin
(Section 4.2 line 441 & Section 5.3 lines 616–626). -/
theorem minDistDecrypt_encrypt {n' l q : ℕ} [NeZero q] (key : GSWKey n' l q)
    (candidates : List (ZMod q)) (μ : ZMod q)
    (R : Matrix (Fin (n' + 1) × Fin l) (Fin (n' + 1) × Fin l) Bool)
    (hmem : μ ∈ candidates)
    (hmargin : ∀ μ' ∈ candidates, μ' ≠ μ →
      2 * gswNorm (key.error ᵥ* bitMatrix (ZMod q) R) <
        gswDist (μ' • key.secretGadget) (μ • key.secretGadget)) :
    key.minDistDecrypt candidates (key.encrypt μ R) = some μ := by
  unfold minDistDecrypt
  refine foldl_min_find_unique
    (fun m ↦ gswNormSq (m • key.secretGadget - key.secretKey ᵥ* key.encrypt μ R))
    μ candidates none hmem ?_ (by intro b hb; cases hb)
  intro μ' hμ' hne
  exact (gswNormSq_lt_iff_gswDist_lt _ _ _ _).mpr
    (key.decrypt_unique_minimizer (key.encrypt μ R) μ (key.error ᵥ* bitMatrix (ZMod q) R)
      (key.secretKey_vecMul_encrypt μ R) μ' (hmargin μ' hμ' hne))

/-- **Exact minimum-distance decryption of a homomorphic sum `C₁ + C₂`** (Section 4.2, lines
443–449): whenever the combined error satisfies the margin condition, `minDistDecrypt` recovers
`μ₁ + μ₂`. -/
theorem minDistDecrypt_add {n' l q : ℕ} [NeZero q] (key : GSWKey n' l q)
    (candidates : List (ZMod q)) (μ₁ μ₂ : ZMod q)
    (R₁ R₂ : Matrix (Fin (n' + 1) × Fin l) (Fin (n' + 1) × Fin l) Bool)
    (hmem : μ₁ + μ₂ ∈ candidates)
    (hmargin : ∀ μ' ∈ candidates, μ' ≠ μ₁ + μ₂ →
      2 * (gswNorm (key.error ᵥ* bitMatrix (ZMod q) R₁) +
          gswNorm (key.error ᵥ* bitMatrix (ZMod q) R₂)) <
        gswDist (μ' • key.secretGadget) ((μ₁ + μ₂) • key.secretGadget)) :
    key.minDistDecrypt candidates (key.encrypt μ₁ R₁ + key.encrypt μ₂ R₂) = some (μ₁ + μ₂) := by
  unfold minDistDecrypt
  refine foldl_min_find_unique
    (fun m ↦
      gswNormSq (m • key.secretGadget - key.secretKey ᵥ* (key.encrypt μ₁ R₁ + key.encrypt μ₂ R₂)))
    (μ₁ + μ₂) candidates none hmem ?_ (by intro b hb; cases hb)
  intro μ' hμ' hne
  have hsum_le :
      gswNorm (key.error ᵥ* bitMatrix (ZMod q) R₁ + key.error ᵥ* bitMatrix (ZMod q) R₂) ≤
        gswNorm (key.error ᵥ* bitMatrix (ZMod q) R₁) +
          gswNorm (key.error ᵥ* bitMatrix (ZMod q) R₂) :=
    gswNorm_add_le _ _
  have hm :
      2 * gswNorm (key.error ᵥ* bitMatrix (ZMod q) R₁ + key.error ᵥ* bitMatrix (ZMod q) R₂) <
        gswDist (μ' • key.secretGadget) ((μ₁ + μ₂) • key.secretGadget) := by
    linarith [hmargin μ' hμ' hne]
  exact (gswNormSq_lt_iff_gswDist_lt _ _ _ _).mpr
    (key.decrypt_unique_minimizer (key.encrypt μ₁ R₁ + key.encrypt μ₂ R₂) (μ₁ + μ₂) _
      (key.secretKey_vecMul_add μ₁ μ₂ R₁ R₂) μ' hm)

/-- In the noise-free specialization (`key.error = 0`, matching Section 5.3 line 583 where `B` is
formed from `-A` and `s * A`), homomorphic addition decrypts exact sums over any candidate list
containing `μ₁ + μ₂` whenever `0 < l`. -/
theorem minDistDecrypt_add_noisefree {n' l q : ℕ} [NeZero q] (hl : 0 < l)
    (key : GSWKey n' l q) (hzero : key.error = 0)
    (candidates : List (ZMod q)) (μ₁ μ₂ : ZMod q)
    (R₁ R₂ : Matrix (Fin (n' + 1) × Fin l) (Fin (n' + 1) × Fin l) Bool)
    (hmem : μ₁ + μ₂ ∈ candidates) :
    key.minDistDecrypt candidates (key.encrypt μ₁ R₁ + key.encrypt μ₂ R₂) = some (μ₁ + μ₂) := by
  refine key.minDistDecrypt_add candidates μ₁ μ₂ R₁ R₂ hmem ?_
  intro μ' _ hne
  have herr1 : key.error ᵥ* bitMatrix (ZMod q) R₁ = 0 := by rw [hzero, Matrix.zero_vecMul]
  have herr2 : key.error ᵥ* bitMatrix (ZMod q) R₂ = 0 := by rw [hzero, Matrix.zero_vecMul]
  have hn1 : gswNorm (key.error ᵥ* bitMatrix (ZMod q) R₁) = 0 := by
    rw [herr1, gswNorm_eq_zero_iff]
  have hn2 : gswNorm (key.error ᵥ* bitMatrix (ZMod q) R₂) = 0 := by
    rw [herr2, gswNorm_eq_zero_iff]
  rw [hn1, hn2, add_zero, mul_zero]
  have hdist_ne : gswDist (μ' • key.secretGadget) ((μ₁ + μ₂) • key.secretGadget) ≠ 0 := by
    intro h0
    have heq : μ' • key.secretGadget - (μ₁ + μ₂) • key.secretGadget = 0 :=
      (gswNorm_eq_zero_iff _).mp h0
    have heq' : μ' • key.secretGadget = (μ₁ + μ₂) • key.secretGadget := sub_eq_zero.mp heq
    exact hne (smul_gswSecretKey_vecMul_gswGadgetMatrix_injective hl key.secret heq')
  exact lt_of_le_of_ne (gswNorm_nonneg _) hdist_ne.symm

end GSWKey

/-! ### Upstream `Cslib.Crypto.Homomorphic.GSW` Recall Bridge -/

/-- Direct recall of the upstream `CslibFrontier` power-of-two GSW encryption correctness theorem
(`Cslib.Crypto.Homomorphic.GSW.decrypt_encryptWithCoins`) for Boolean plaintexts under an explicit
integer error margin. -/
theorem gsw_cslib_encryptWithCoins_correct {n m w bound : ℕ}
    (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (t : Fin n → ZMod (2 ^ w))
    (error : Fin m → ℤ) (μ : Bool) (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool)
    (hw : 0 < w) (herror : ∀ j, (error j).natAbs ≤ bound)
    (hmargin : 4 * (m * bound) < 2 ^ w) :
    Cslib.Crypto.Homomorphic.GSW.decrypt t
      (Cslib.Crypto.Homomorphic.GSW.encryptWithCoins
        (Cslib.Crypto.LWE.publicMatrixInt B t error) μ R) = μ :=
  Cslib.Crypto.Homomorphic.GSW.decrypt_encryptWithCoins B t error μ R hw herror hmargin

/-! ### Non-Degenerate Sophie Germain Prime Witness (`q = 11`, `n = 3`, `l = 4`) -/

/-- Concrete non-degenerate GSW key with Sophie Germain prime `q = 11` (safe prime `23`),
`n' = 2` (so `n = 3`), `l = 4 = ⌈log₂ 11⌉`, non-zero secret `s = ![3, 7]`, non-zero matrix `A`,
and zero key error. -/
def witnessGSWKey11 : GSWKey 2 4 11 where
  matA := Matrix.of fun i p ↦ ((i.val + 1) * (p.1.val + 2) + p.2.val : ZMod 11)
  secret := ![3, 7]
  error := 0

/-- Concrete non-zero binary encryption randomness matrices `R₁`, `R₂`. -/
def witnessGSWRand1 : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) Bool :=
  Matrix.of fun p q ↦ decide ((p.1.val + p.2.val + q.1.val) % 2 = 0)

/-- Second concrete non-zero binary encryption randomness matrix `R₂`. -/
def witnessGSWRand2 : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) Bool :=
  Matrix.of fun p q ↦ decide ((p.1.val + q.2.val) % 3 = 1)

/-- Joint non-vacuity and concrete homomorphic addition witness for GSW over Sophie Germain prime
`q = 11` (safe prime `23`): `witnessGSWKey11` has `s ≠ 0`, `A ≠ 0`, and homomorphically adds
`2 + 3 = 5` with exact minimum-distance decryption over `[0, 1, …, 10]`. -/
theorem gsw_sophieGermain11_nonvacuity :
    IsSophieGermainPrime 11 ∧
      witnessGSWKey11.secret ≠ 0 ∧
      witnessGSWKey11.matA ≠ 0 ∧
      witnessGSWKey11.minDistDecrypt
        (List.finRange 11 |>.map fun i ↦ (i.val : ZMod 11))
        (witnessGSWKey11.encrypt 2 witnessGSWRand1 +
          witnessGSWKey11.encrypt 3 witnessGSWRand2) = some 5 := by
  have hs : witnessGSWKey11.secret ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    exact absurd h0 (by decide)
  have hA : witnessGSWKey11.matA ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) (0, 0)
    exact absurd h0 (by decide)
  have hmem : ((2 : ZMod 11) + 3) ∈ List.map (fun i : Fin 11 ↦ (i.val : ZMod 11))
      (List.finRange 11) := by
    rw [List.mem_map]
    refine ⟨⟨5, by decide⟩, List.mem_finRange _, by decide⟩
  refine ⟨isSophieGermainPrime_eleven, hs, hA, ?_⟩
  have hdec := witnessGSWKey11.minDistDecrypt_add_noisefree (by decide) rfl
    (List.finRange 11 |>.map fun i ↦ (i.val : ZMod 11)) 2 3
    witnessGSWRand1 witnessGSWRand2 hmem
  simpa only [show (2 : ZMod 11) + 3 = 5 by decide] using hdec

/-- Non-degenerate noisy GSW key over Sophie Germain prime `q = 11` with nonzero LWE error
`e = Pi.single (0, 0) 1`. -/
def witnessGSWKey11Noisy : GSWKey 2 4 11 where
  matA := witnessGSWKey11.matA
  secret := witnessGSWKey11.secret
  error := Pi.single (0, 0) 1

/-- Joint non-vacuity witness for noisy GSW homomorphic addition (`GSWKey.minDistDecrypt_add`):
`witnessGSWKey11Noisy` has nonzero LWE error `e ≠ 0`, nonzero ciphertext errors `e ᵥ* R₁ ≠ 0`
and `e ᵥ* R₂ ≠ 0`, and still uniquely recovers `2 + 3 = 5` via minimum-distance decryption over
all residues modulo `11`. -/
theorem gsw_noisy_add_nonvacuity :
    let R₁ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) Bool :=
      Matrix.of fun p q ↦ decide (p = q)
    let R₂ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) Bool :=
      Matrix.of fun p q ↦ decide (p = (0, 0) ∧ q = (0, 1))
    witnessGSWKey11Noisy.error ≠ 0 ∧
      witnessGSWKey11Noisy.error ᵥ* bitMatrix (ZMod 11) R₁ ≠ 0 ∧
      witnessGSWKey11Noisy.error ᵥ* bitMatrix (ZMod 11) R₂ ≠ 0 ∧
      witnessGSWKey11Noisy.minDistDecrypt
        (List.finRange 11 |>.map fun i ↦ (i.val : ZMod 11))
        (witnessGSWKey11Noisy.encrypt 2 R₁ + witnessGSWKey11Noisy.encrypt 3 R₂) = some 5 := by
  intro R₁ R₂
  have he : witnessGSWKey11Noisy.error ≠ 0 := by
    intro h
    exact absurd (congrFun h (0, 0)) (by decide)
  have he1_eq : witnessGSWKey11Noisy.error ᵥ* bitMatrix (ZMod 11) R₁ = Pi.single (0, 0) 1 := by
    funext p
    simp only [Matrix.vecMul, dotProduct, witnessGSWKey11Noisy, bitMatrix, R₁]
    rw [Finset.sum_eq_single (0, 0)]
    · by_cases hp : p = (0, 0)
      · subst hp; simp
      · simp [Ne.symm hp]
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have he2_eq : witnessGSWKey11Noisy.error ᵥ* bitMatrix (ZMod 11) R₂ = Pi.single (0, 1) 1 := by
    funext p
    simp only [Matrix.vecMul, dotProduct, witnessGSWKey11Noisy, bitMatrix, R₂]
    rw [Finset.sum_eq_single (0, 0)]
    · by_cases hp : p = (0, 1)
      · subst hp; simp
      · simp [hp]
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have he1 : witnessGSWKey11Noisy.error ᵥ* bitMatrix (ZMod 11) R₁ ≠ 0 := by
    rw [he1_eq]
    intro h
    exact absurd (congrFun h (0, 0)) (by decide)
  have he2 : witnessGSWKey11Noisy.error ᵥ* bitMatrix (ZMod 11) R₂ ≠ 0 := by
    rw [he2_eq]
    intro h
    exact absurd (congrFun h (0, 1)) (by decide)
  have hnorm_single : ∀ p : Fin 3 × Fin 4, gswNorm (Pi.single p (1 : ZMod 11)) = 1 := by
    intro p
    have hsq : gswNormSq (Pi.single p (1 : ZMod 11)) = 1 := by
      unfold gswNormSq
      rw [Finset.sum_eq_single p]
      · simp only [Pi.single_eq_same]
        decide
      · intro x _ hx
        simp [Pi.single_eq_of_ne hx]
      · intro h
        exact absurd (Finset.mem_univ p) h
    have hnn := gswNorm_nonneg (Pi.single p (1 : ZMod 11))
    have hpow := gswNorm_sq (Pi.single p (1 : ZMod 11))
    rw [hsq, Nat.cast_one] at hpow
    generalize gswNorm (Pi.single p (1 : ZMod 11)) = y at hnn hpow ⊢
    nlinarith only [hnn, hpow]
  have hnorm1 : gswNorm (witnessGSWKey11Noisy.error ᵥ* bitMatrix (ZMod 11) R₁) = 1 := by
    rw [he1_eq]
    exact hnorm_single (0, 0)
  have hnorm2 : gswNorm (witnessGSWKey11Noisy.error ᵥ* bitMatrix (ZMod 11) R₂) = 1 := by
    rw [he2_eq]
    exact hnorm_single (0, 1)
  have hmem : ((2 : ZMod 11) + 3) ∈ List.map (fun i : Fin 11 ↦ (i.val : ZMod 11))
      (List.finRange 11) := by
    rw [List.mem_map]
    refine ⟨⟨5, by decide⟩, List.mem_finRange _, by decide⟩
  have h4 : ∀ d : ZMod 11, d ≠ 0 →
      16 < ∑ r : Fin 4, (centeredVal (d * (2 : ZMod 11) ^ (r : ℕ))).natAbs ^ 2 := by
    decide
  have hdec := witnessGSWKey11Noisy.minDistDecrypt_add
    (List.finRange 11 |>.map fun i ↦ (i.val : ZMod 11)) 2 3 R₁ R₂ hmem (by
      intro μ' _ hne
      rw [hnorm1, hnorm2]
      have hd : μ' - ((2 : ZMod 11) + 3) ≠ 0 := sub_ne_zero.mpr hne
      have hsq_nat :
          16 < gswNormSq (μ' • witnessGSWKey11Noisy.secretGadget -
            ((2 : ZMod 11) + 3) • witnessGSWKey11Noisy.secretGadget) := by
        rw [← sub_smul]
        unfold gswNormSq
        rw [Fintype.sum_prod_type]
        have hle :
            ∑ r : Fin 4,
                (centeredVal (((μ' - ((2 : ZMod 11) + 3)) •
                  witnessGSWKey11Noisy.secretGadget) (Fin.last 2, r))).natAbs ^ 2 ≤
              ∑ i : Fin 3, ∑ r : Fin 4,
                (centeredVal (((μ' - ((2 : ZMod 11) + 3)) •
                  witnessGSWKey11Noisy.secretGadget) (i, r))).natAbs ^ 2 :=
          Finset.single_le_sum
            (f := fun i : Fin 3 ↦ ∑ r : Fin 4,
              (centeredVal (((μ' - ((2 : ZMod 11) + 3)) •
                witnessGSWKey11Noisy.secretGadget) (i, r))).natAbs ^ 2)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last 2))
        have heq_last :
            ∑ r : Fin 4,
                (centeredVal (((μ' - ((2 : ZMod 11) + 3)) •
                  witnessGSWKey11Noisy.secretGadget) (Fin.last 2, r))).natAbs ^ 2 =
              ∑ r : Fin 4,
                (centeredVal ((μ' - ((2 : ZMod 11) + 3)) *
                  (2 : ZMod 11) ^ (r : ℕ))).natAbs ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, GSWKey.secretGadget, GSWKey.secretKey,
            vecMul_gswGadgetMatrix_apply, gswSecretKey_last, one_mul]
        rw [heq_last] at hle
        exact lt_of_lt_of_le (h4 _ hd) hle
      have hsq : (16 : ℝ) <
          gswDist (μ' • witnessGSWKey11Noisy.secretGadget)
            (((2 : ZMod 11) + 3) • witnessGSWKey11Noisy.secretGadget) ^ 2 := by
        rw [gswDist, gswNorm_sq]
        exact_mod_cast hsq_nat
      have hnn : 0 ≤ gswDist (μ' • witnessGSWKey11Noisy.secretGadget)
          (((2 : ZMod 11) + 3) • witnessGSWKey11Noisy.secretGadget) :=
        gswNorm_nonneg _
      generalize gswDist (μ' • witnessGSWKey11Noisy.secretGadget)
        (((2 : ZMod 11) + 3) • witnessGSWKey11Noisy.secretGadget) = z at hsq hnn ⊢
      nlinarith only [hsq, hnn])
  refine ⟨he, he1, he2, ?_⟩
  simpa only [show (2 : ZMod 11) + 3 = 5 by decide] using hdec

end Papers.arxiv_2512_17748
