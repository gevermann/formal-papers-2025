module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "Encrypted
   Vector Similarity Computations Using Partially Homomorphic Encryption: Applications and
   Performance Analysis", arXiv:2503.05850, https://arxiv.org/abs/2503.05850. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Partially Homomorphic Encryption Interfaces and Encrypted Dot Product

This module defines the abstract additively and multiplicatively homomorphic encryption interfaces
from Section 2 of Serengil and Ozpinar (`arXiv:2503.05850`, `main.tex:126-154`, Equations
`eq:homomorphic_computation_add`, `eq:homomorphic_computation_scalar`, and
`eq:homomorphic_computation_multiply`), together with Algorithm 1 (`alg:compute_similarity`,
`main.tex:443-456`) for computing encrypted vector inner products over any additively homomorphic
scheme.

## Main definitions

* `Papers.arxiv_2503_05850.AdditivePHE`: an additively homomorphic encryption scheme supporting
  ciphertext addition and scalar multiplication by plaintext scalars.
* `Papers.arxiv_2503_05850.MultiplicativePHE`: a multiplicatively homomorphic encryption scheme.
* `Papers.arxiv_2503_05850.algComputeSimilarity`: Algorithm 1 (`alg:compute_similarity`),
  iteratively accumulating encrypted scalar-ciphertext products over `n > 0` coordinates.

## Main results

* `Papers.arxiv_2503_05850.AdditivePHE.dec_cAdd_enc`: Equation `eq:homomorphic_computation_add`.
* `Papers.arxiv_2503_05850.AdditivePHE.dec_cSmul_enc`: Equation
  `eq:homomorphic_computation_scalar`.
* `Papers.arxiv_2503_05850.MultiplicativePHE.dec_cMul_enc`: Equation
  `eq:homomorphic_computation_multiply`.
* `Papers.arxiv_2503_05850.dec_algComputeSimilarity_enc`: correctness of Algorithm 1 for any
  additively homomorphic encryption scheme.
* `Papers.arxiv_2503_05850.algComputeSimilarity_eq_prod`: equivalence of Algorithm 1 with the
  `Finset.univ` product when ciphertext addition is commutative monoid multiplication.
-/

public section

namespace Papers.arxiv_2503_05850

/-- An additively homomorphic encryption scheme (`main.tex:130-145`) with plaintext commutative
semiring `M`, randomness type `R`, and ciphertext space `C`. It supports homomorphic addition
`cAdd` (`eq:homomorphic_computation_add`) and homomorphic scalar multiplication `cSmul`
(`eq:homomorphic_computation_scalar`). -/
@[ext]
structure AdditivePHE (M R C : Type*) [CommSemiring M] where
  /-- Encrypt a plaintext `m : M` using randomness `r : R`. -/
  enc : M → R → C
  /-- Decrypt a ciphertext `c : C` to a plaintext in `M`. -/
  dec : C → M
  /-- Homomorphic ciphertext addition corresponding to plaintext addition. -/
  cAdd : C → C → C
  /-- Homomorphic scalar multiplication of a ciphertext by a plaintext scalar. -/
  cSmul : M → C → C
  /-- Decryption inverts encryption for every plaintext and randomness. -/
  dec_enc : ∀ (m : M) (r : R), dec (enc m r) = m
  /-- Decrypting the homomorphic sum yields the sum of decrypted plaintexts. -/
  dec_cAdd : ∀ (c₁ c₂ : C), dec (cAdd c₁ c₂) = dec c₁ + dec c₂
  /-- Decrypting a scalar-multiplied ciphertext yields the scaled plaintext. -/
  dec_cSmul : ∀ (k : M) (c : C), dec (cSmul k c) = k * dec c

/-- **Equation `eq:homomorphic_computation_add`** (`main.tex:132-135`):
`D(E(a) + E(b)) = a + b` for any additively homomorphic encryption scheme. -/
theorem AdditivePHE.dec_cAdd_enc {M R C : Type*} [CommSemiring M] (S : AdditivePHE M R C)
    (a b : M) (r₁ r₂ : R) :
    S.dec (S.cAdd (S.enc a r₁) (S.enc b r₂)) = a + b := by
  rw [S.dec_cAdd, S.dec_enc, S.dec_enc]

/-- **Equation `eq:homomorphic_computation_scalar`** (`main.tex:141-144`):
`D(k × E(a)) = k × a` for any additively homomorphic encryption scheme. -/
theorem AdditivePHE.dec_cSmul_enc {M R C : Type*} [CommSemiring M] (S : AdditivePHE M R C)
    (k a : M) (r : R) :
    S.dec (S.cSmul k (S.enc a r)) = k * a := by
  rw [S.dec_cSmul, S.dec_enc]

/-- A multiplicatively homomorphic encryption scheme (`main.tex:146-151`,
`eq:homomorphic_computation_multiply`) with plaintext commutative monoid `M`, randomness type `R`,
and ciphertext space `C`. -/
@[ext]
structure MultiplicativePHE (M R C : Type*) [CommMonoid M] where
  /-- Encrypt a plaintext `m : M` using randomness `r : R`. -/
  enc : M → R → C
  /-- Decrypt a ciphertext `c : C` to a plaintext in `M`. -/
  dec : C → M
  /-- Homomorphic ciphertext multiplication corresponding to plaintext multiplication. -/
  cMul : C → C → C
  /-- Decryption inverts encryption for every plaintext and randomness. -/
  dec_enc : ∀ (m : M) (r : R), dec (enc m r) = m
  /-- Decrypting the homomorphic product yields the product of decrypted plaintexts. -/
  dec_cMul : ∀ (c₁ c₂ : C), dec (cMul c₁ c₂) = dec c₁ * dec c₂

/-- **Equation `eq:homomorphic_computation_multiply`** (`main.tex:148-151`):
`D(E(a) · E(b)) = a × b` for any multiplicatively homomorphic encryption scheme. -/
theorem MultiplicativePHE.dec_cMul_enc {M R C : Type*} [CommMonoid M]
    (S : MultiplicativePHE M R C) (a b : M) (r₁ r₂ : R) :
    S.dec (S.cMul (S.enc a r₁) (S.enc b r₂)) = a * b := by
  rw [S.dec_cMul, S.dec_enc, S.dec_enc]

/-- Iterative prefix accumulator for Algorithm 1 (`alg:compute_similarity`, `main.tex:450-454`):
initializes at index `0` with `target[0] ⊙ encSource[0]` and accumulates
`acc ⊕ (target[i] ⊙ encSource[i])` through index `k < n`. -/
def algComputeSimilarityLoop {M R C : Type*} [CommSemiring M] (S : AdditivePHE M R C)
    {n : ℕ} (encSource : Fin n → C) (target : Fin n → M) :
    (k : ℕ) → k < n → C
  | 0, h => S.cSmul (target ⟨0, h⟩) (encSource ⟨0, h⟩)
  | k + 1, h =>
    S.cAdd (algComputeSimilarityLoop S encSource target k (Nat.lt_of_succ_lt h))
      (S.cSmul (target ⟨k + 1, h⟩) (encSource ⟨k + 1, h⟩))

/-- Base step (`k = 0`) of `algComputeSimilarityLoop`. -/
@[simp]
theorem algComputeSimilarityLoop_zero {M R C : Type*} [CommSemiring M] (S : AdditivePHE M R C)
    {n : ℕ} (encSource : Fin n → C) (target : Fin n → M) (h : 0 < n) :
    algComputeSimilarityLoop S encSource target 0 h =
      S.cSmul (target ⟨0, h⟩) (encSource ⟨0, h⟩) := by
  rfl

/-- Recursive step (`k + 1`) of `algComputeSimilarityLoop`. -/
@[simp]
theorem algComputeSimilarityLoop_succ {M R C : Type*} [CommSemiring M] (S : AdditivePHE M R C)
    {n : ℕ} (encSource : Fin n → C) (target : Fin n → M) (k : ℕ) (h : k + 1 < n) :
    algComputeSimilarityLoop S encSource target (k + 1) h =
      S.cAdd (algComputeSimilarityLoop S encSource target k (Nat.lt_of_succ_lt h))
        (S.cSmul (target ⟨k + 1, h⟩) (encSource ⟨k + 1, h⟩)) := by
  rfl

/-- **Algorithm 1 (`alg:compute_similarity`, `main.tex:443-456`)**: computes the encrypted dot
product between an encrypted `n`-dimensional source embedding (`0 < n`) and a plaintext
`n`-dimensional target embedding by initializing with coordinate `0` and accumulating coordinates
`1, ..., n - 1`. -/
def algComputeSimilarity {M R C : Type*} [CommSemiring M] (S : AdditivePHE M R C)
    {n : ℕ} (hn : 0 < n) (encSource : Fin n → C) (target : Fin n → M) : C :=
  algComputeSimilarityLoop S encSource target (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)

/-- Decryption invariant for the prefix accumulator of Algorithm 1: after processing indices
`0, ..., k`, decrypting yields the partial inner product over `Fin (k + 1)`. -/
theorem dec_algComputeSimilarityLoop {M R C : Type*} [CommSemiring M] (S : AdditivePHE M R C)
    {n : ℕ} (encSource : Fin n → C) (target : Fin n → M) (k : ℕ) (hk : k < n) :
    S.dec (algComputeSimilarityLoop S encSource target k hk) =
      ∑ i : Fin (k + 1),
        S.dec (encSource ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) *
          target ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
  induction k with
  | zero =>
    rw [algComputeSimilarityLoop_zero, S.dec_cSmul, mul_comm, Fin.sum_univ_one]
    rfl
  | succ k ih =>
    rw [algComputeSimilarityLoop_succ, S.dec_cAdd, S.dec_cSmul, mul_comm,
      Fin.sum_univ_castSucc, ih (Nat.lt_of_succ_lt hk)]
    simp only [Fin.val_castSucc, Fin.val_last]

/-- Decrypting the output of Algorithm 1 yields the inner product of the decrypted source vector
and the plaintext target vector. -/
theorem dec_algComputeSimilarity {M R C : Type*} [CommSemiring M] (S : AdditivePHE M R C)
    {n : ℕ} (hn : 0 < n) (encSource : Fin n → C) (target : Fin n → M) :
    S.dec (algComputeSimilarity S hn encSource target) =
      ∑ i : Fin n, S.dec (encSource i) * target i := by
  unfold algComputeSimilarity
  rw [dec_algComputeSimilarityLoop]
  refine Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hn)) _ _ fun i ↦ ?_
  rfl

/-- **Correctness of Algorithm 1 (`alg:compute_similarity`, `main.tex:443-456`)**: when
`encSource i = S.enc (source i) (rand i)` for every coordinate `i : Fin n`, decrypting
`algComputeSimilarity S hn encSource target` recovers the exact dot product
`∑ i : Fin n, source i * target i`. -/
theorem dec_algComputeSimilarity_enc {M R C : Type*} [CommSemiring M] (S : AdditivePHE M R C)
    {n : ℕ} (hn : 0 < n) (source target : Fin n → M) (rand : Fin n → R) :
    S.dec (algComputeSimilarity S hn (fun i ↦ S.enc (source i) (rand i)) target) =
      ∑ i : Fin n, source i * target i := by
  rw [dec_algComputeSimilarity]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [S.dec_enc]

/-- Prefix product characterization when homomorphic addition is commutative monoid multiplication
on the ciphertext space (as in Paillier, Damgård–Jurik, and Okamoto–Uchiyama). -/
theorem algComputeSimilarityLoop_eq_prod {M R C : Type*} [CommSemiring M] [CommMonoid C]
    (S : AdditivePHE M R C) (hAdd : ∀ c₁ c₂, S.cAdd c₁ c₂ = c₁ * c₂)
    {n : ℕ} (encSource : Fin n → C) (target : Fin n → M) (k : ℕ) (hk : k < n) :
    algComputeSimilarityLoop S encSource target k hk =
      ∏ i : Fin (k + 1),
        S.cSmul (target ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
          (encSource ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
  induction k with
  | zero =>
    rw [algComputeSimilarityLoop_zero, Fin.prod_univ_one]
    rfl
  | succ k ih =>
    rw [algComputeSimilarityLoop_succ, hAdd, Fin.prod_univ_castSucc, ih (Nat.lt_of_succ_lt hk)]
    simp only [Fin.val_castSucc, Fin.val_last]

/-- When ciphertext addition is commutative monoid multiplication (`cAdd = (· * ·)`), Algorithm 1
equals the `Finset.univ` product of homomorphically scaled ciphertexts. -/
theorem algComputeSimilarity_eq_prod {M R C : Type*} [CommSemiring M] [CommMonoid C]
    (S : AdditivePHE M R C) (hAdd : ∀ c₁ c₂, S.cAdd c₁ c₂ = c₁ * c₂)
    {n : ℕ} (hn : 0 < n) (encSource : Fin n → C) (target : Fin n → M) :
    algComputeSimilarity S hn encSource target =
      ∏ i : Fin n, S.cSmul (target i) (encSource i) := by
  unfold algComputeSimilarity
  rw [algComputeSimilarityLoop_eq_prod S hAdd]
  refine Fintype.prod_equiv (finCongr (Nat.sub_add_cancel hn)) _ _ fun i ↦ ?_
  rfl

/-- Formalization note witness for Algorithm 1 (`alg:compute_similarity`, `main.tex:450-453`):
initializing at `0` and looping inclusively over `1, ..., n` yields `n + 1` iterations rather than
`n` for any `1 ≤ n`, with final index `n` out of bounds for a `0`-indexed `n`-dimensional array. -/
theorem alg1_inclusive_loop_exceeds_dim (n : ℕ) (hn : 1 ≤ n) :
    1 + (Finset.Icc 1 n).card = n + 1 ∧ ¬ (n < n) := by
  refine ⟨?_, Nat.lt_irrefl n⟩
  rw [Nat.card_Icc]
  omega

end Papers.arxiv_2503_05850
