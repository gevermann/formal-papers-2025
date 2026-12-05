module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "CipherFace:
   A Fully Homomorphic Encryption-Driven Framework for Secure Cloud-Based Facial Recognition",
   arXiv:2502.18514, https://arxiv.org/abs/2502.18514. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# CipherFace: Core Definitions

Core algebraic and geometric definitions for the formalization of Sefik Serengil and Alper Ozpinar,
"CipherFace: A Fully Homomorphic Encryption-Driven Framework for Secure Cloud-Based Facial
Recognition" (`arXiv:2502.18514`), covering Sections 4 and 5 (`main.tex`).

## Main definitions

* `Papers.arxiv_2502_18514.AdditiveHE`: additively homomorphic encryption scheme satisfying
  Equation (1) (`eq:homomorphic_computation`, `main.tex:132-135`).
* `Papers.arxiv_2502_18514.MultiplicativeHE`: multiplicatively homomorphic encryption scheme
  satisfying Equation (2) (`eq:homomorphic_computation_multiply`, `main.tex:141-144`).
* `Papers.arxiv_2502_18514.RingFHE`: fully homomorphic encryption over a commutative ring
  supporting addition, subtraction, and multiplication (`main.tex:146`).
* `Papers.arxiv_2502_18514.VectorFHE`: vector/scalar homomorphic encryption interface matching
  the encrypted vector subtraction, inner product, and scalar subtraction operations of
  Algorithms 1–3 (`main.tex:190-274`).
* `Papers.arxiv_2502_18514.DistanceMetric`: Euclidean vs. cosine distance selector.
* `Papers.arxiv_2502_18514.euclideanDist`, `squaredEuclideanDist`, `cosineSimilarity`,
  `cosineDist`, `unitNormalize`, `minMaxNormalize`: distance metrics and normalizations on
  `EuclideanSpace ℝ (Fin n)` matching Equations (3)–(8) and Algorithm 1 (`main.tex:152-205`).
* `Papers.arxiv_2502_18514.firstMatchIndex`, `plainDistance`, `plainVerify`, `plainIdentify`:
  plaintext verification and sequential first-match identification (`main.tex:107, 257-272`).
-/

public section

namespace Papers.arxiv_2502_18514

/-! ### Section 4: Homomorphic Encryption Schemes (`main.tex:126-147`) -/

/-- An additively homomorphic encryption scheme (`main.tex:130-137`, Equation (1),
`eq:homomorphic_computation`) with public keys `PK`, secret keys `SK`, encryption randomness
`Rand`, additive plaintext carrier `P`, and ciphertext carrier `C`. -/
@[ext]
structure AdditiveHE (PK SK Rand P C : Type*) [Add P] where
  /-- Key-pair validity relation between a public key and a secret key. -/
  validKey : PK → SK → Prop
  /-- Randomized encryption under a public key. -/
  encrypt : PK → Rand → P → C
  /-- Deterministic decryption under a secret key. -/
  decrypt : SK → C → P
  /-- Homomorphic ciphertext combination corresponding to plaintext addition. -/
  addCipher : PK → C → C → C
  /-- Decryption inverts encryption for every valid key pair and randomness. -/
  decrypt_encrypt : ∀ {pk sk}, validKey pk sk → ∀ r m, decrypt sk (encrypt pk r m) = m
  /-- Decryption is additive with respect to `addCipher` for every valid key pair. -/
  decrypt_addCipher : ∀ {pk sk}, validKey pk sk → ∀ c₁ c₂,
    decrypt sk (addCipher pk c₁ c₂) = decrypt sk c₁ + decrypt sk c₂

/-- **Equation (1) (`eq:homomorphic_computation`, `main.tex:132-135`)**:
`D(E(A) + E(B)) = A + B` for any additively homomorphic encryption scheme, valid key pair,
plaintexts `a, b`, and encryption randomness `r₁, r₂`. -/
theorem AdditiveHE.decrypt_add_encrypt {PK SK Rand P C : Type*} [Add P]
    (H : AdditiveHE PK SK Rand P C) {pk : PK} {sk : SK} (hk : H.validKey pk sk)
    (r₁ r₂ : Rand) (a b : P) :
    H.decrypt sk (H.addCipher pk (H.encrypt pk r₁ a) (H.encrypt pk r₂ b)) = a + b := by
  rw [H.decrypt_addCipher hk, H.decrypt_encrypt hk, H.decrypt_encrypt hk]

/-- A multiplicatively homomorphic encryption scheme (`main.tex:139-145`, Equation (2),
`eq:homomorphic_computation_multiply`) with public keys `PK`, secret keys `SK`, encryption
randomness `Rand`, multiplicative plaintext carrier `P`, and ciphertext carrier `C`. -/
@[ext]
structure MultiplicativeHE (PK SK Rand P C : Type*) [Mul P] where
  /-- Key-pair validity relation between a public key and a secret key. -/
  validKey : PK → SK → Prop
  /-- Randomized encryption under a public key. -/
  encrypt : PK → Rand → P → C
  /-- Deterministic decryption under a secret key. -/
  decrypt : SK → C → P
  /-- Homomorphic ciphertext combination corresponding to plaintext multiplication. -/
  mulCipher : PK → C → C → C
  /-- Decryption inverts encryption for every valid key pair and randomness. -/
  decrypt_encrypt : ∀ {pk sk}, validKey pk sk → ∀ r m, decrypt sk (encrypt pk r m) = m
  /-- Decryption is multiplicative with respect to `mulCipher` for every valid key pair. -/
  decrypt_mulCipher : ∀ {pk sk}, validKey pk sk → ∀ c₁ c₂,
    decrypt sk (mulCipher pk c₁ c₂) = decrypt sk c₁ * decrypt sk c₂

/-- **Equation (2) (`eq:homomorphic_computation_multiply`, `main.tex:141-144`)**:
`D(E(A) · E(B)) = A * B` for any multiplicatively homomorphic encryption scheme, valid key pair,
plaintexts `a, b`, and encryption randomness `r₁, r₂`. -/
theorem MultiplicativeHE.decrypt_mul_encrypt {PK SK Rand P C : Type*} [Mul P]
    (H : MultiplicativeHE PK SK Rand P C) {pk : PK} {sk : SK} (hk : H.validKey pk sk)
    (r₁ r₂ : Rand) (a b : P) :
    H.decrypt sk (H.mulCipher pk (H.encrypt pk r₁ a) (H.encrypt pk r₂ b)) = a * b := by
  rw [H.decrypt_mulCipher hk, H.decrypt_encrypt hk, H.decrypt_encrypt hk]

/-- A fully homomorphic encryption scheme over a commutative ring `P` (`main.tex:146`), supporting
homomorphic addition, subtraction, multiplication, and a distinguished encrypted zero. -/
@[ext]
structure RingFHE (PK SK Rand P C : Type*) [CommRing P] where
  /-- Key-pair validity relation between a public key and a secret key. -/
  validKey : PK → SK → Prop
  /-- Randomized encryption under a public key. -/
  encrypt : PK → Rand → P → C
  /-- Deterministic decryption under a secret key. -/
  decrypt : SK → C → P
  /-- Ciphertext representing the additive identity `0` under a public key. -/
  zeroCipher : PK → C
  /-- Homomorphic ciphertext addition. -/
  addCipher : PK → C → C → C
  /-- Homomorphic ciphertext subtraction. -/
  subCipher : PK → C → C → C
  /-- Homomorphic ciphertext multiplication. -/
  mulCipher : PK → C → C → C
  /-- Decryption inverts encryption for every valid key pair and randomness. -/
  decrypt_encrypt : ∀ {pk sk}, validKey pk sk → ∀ r m, decrypt sk (encrypt pk r m) = m
  /-- The zero ciphertext decrypts to `0`. -/
  decrypt_zeroCipher : ∀ {pk sk}, validKey pk sk → decrypt sk (zeroCipher pk) = 0
  /-- Homomorphic addition law. -/
  decrypt_addCipher : ∀ {pk sk}, validKey pk sk → ∀ c₁ c₂,
    decrypt sk (addCipher pk c₁ c₂) = decrypt sk c₁ + decrypt sk c₂
  /-- Homomorphic subtraction law. -/
  decrypt_subCipher : ∀ {pk sk}, validKey pk sk → ∀ c₁ c₂,
    decrypt sk (subCipher pk c₁ c₂) = decrypt sk c₁ - decrypt sk c₂
  /-- Homomorphic multiplication law. -/
  decrypt_mulCipher : ∀ {pk sk}, validKey pk sk → ∀ c₁ c₂,
    decrypt sk (mulCipher pk c₁ c₂) = decrypt sk c₁ * decrypt sk c₂

/-- A vector-and-scalar fully homomorphic encryption interface on `EuclideanSpace ℝ (Fin n)`,
capturing the encrypted vector subtraction, encrypted inner product, and encrypted scalar
subtraction primitives used by CipherFace Algorithms 1–3 (`main.tex:190-274`). -/
@[ext]
structure VectorFHE (PK SK RandVec RandScalar : Type*) (n : ℕ) (CV CS : Type*) where
  /-- Key-pair validity relation between a public key and a secret key. -/
  validKey : PK → SK → Prop
  /-- Randomized encryption of an `n`-dimensional real embedding vector. -/
  encryptVec : PK → RandVec → EuclideanSpace ℝ (Fin n) → CV
  /-- Randomized encryption of a real scalar (used e.g. for `encrypt(1, pk)` in Algorithm 2). -/
  encryptScalar : PK → RandScalar → ℝ → CS
  /-- Decryption of an encrypted vector. -/
  decryptVec : SK → CV → EuclideanSpace ℝ (Fin n)
  /-- Decryption of an encrypted scalar. -/
  decryptScalar : SK → CS → ℝ
  /-- Homomorphic subtraction of two encrypted vectors. -/
  subVec : PK → CV → CV → CV
  /-- Homomorphic dot/inner product of two encrypted vectors returning an encrypted scalar. -/
  dotVec : PK → CV → CV → CS
  /-- Homomorphic subtraction of two encrypted scalars. -/
  subScalar : PK → CS → CS → CS
  /-- Vector decryption inverts vector encryption. -/
  decryptVec_encryptVec : ∀ {pk sk}, validKey pk sk → ∀ r v,
    decryptVec sk (encryptVec pk r v) = v
  /-- Scalar decryption inverts scalar encryption. -/
  decryptScalar_encryptScalar : ∀ {pk sk}, validKey pk sk → ∀ r x,
    decryptScalar sk (encryptScalar pk r x) = x
  /-- Vector decryption preserves subtraction. -/
  decryptVec_subVec : ∀ {pk sk}, validKey pk sk → ∀ c₁ c₂,
    decryptVec sk (subVec pk c₁ c₂) = decryptVec sk c₁ - decryptVec sk c₂
  /-- Encrypted inner product decrypts to the Euclidean inner product of the decrypted vectors. -/
  decryptScalar_dotVec : ∀ {pk sk}, validKey pk sk → ∀ c₁ c₂,
    decryptScalar sk (dotVec pk c₁ c₂) = inner ℝ (decryptVec sk c₁) (decryptVec sk c₂)
  /-- Scalar decryption preserves subtraction. -/
  decryptScalar_subScalar : ∀ {pk sk}, validKey pk sk → ∀ s₁ s₂,
    decryptScalar sk (subScalar pk s₁ s₂) = decryptScalar sk s₁ - decryptScalar sk s₂

/-! ### Section 5: Distance Metrics and Normalizations (`main.tex:148-205`) -/

/-- Distance metric selector used by CipherFace Algorithms 1–3 (`main.tex:194, 219, 254`). -/
inductive DistanceMetric : Type
  /-- Euclidean distance `d(α, β)` (Equations (3) and (5)). -/
  | euclidean
  /-- Cosine distance `θ(α, β)` (Equations (4) and (6)–(8)). -/
  | cosine
  deriving DecidableEq

/-- **Equation (3) (`eq:euclidean`, `main.tex:152-155`)**: Euclidean distance between two
`n`-dimensional real embeddings in Mathlib's canonical `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanDist {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dist α β

/-- Semantic characterization of `euclideanDist` as Mathlib's `dist`. -/
theorem euclideanDist_eq_dist {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    euclideanDist α β = dist α β := by rfl

/-- **Equation (5) (`eq:euclidean_v2`, `main.tex:164-167`)**: Squared Euclidean distance
`∑ i, (α i - β i) ^ 2` computed in encrypted form by CipherFace to avoid encrypted square roots. -/
noncomputable def squaredEuclideanDist {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (α i - β i) ^ 2

/-- Coordinate-sum formula for `squaredEuclideanDist`. -/
theorem squaredEuclideanDist_eq_sum {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    squaredEuclideanDist α β = ∑ i : Fin n, (α i - β i) ^ 2 := by rfl

/-- Cosine similarity `(α · β) / (‖α‖ * ‖β‖)` of two `n`-dimensional real embeddings
(`main.tex:158-160`). -/
noncomputable def cosineSimilarity {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ α β / (‖α‖ * ‖β‖)

/-- Ratio formula for `cosineSimilarity`. -/
theorem cosineSimilarity_eq {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    cosineSimilarity α β = inner ℝ α β / (‖α‖ * ‖β‖) := by rfl

/-- **Equation (4) (`eq:cosine`, `main.tex:157-160`)**: Cosine distance
`θ(α, β) = 1 - (α · β) / (‖α‖ * ‖β‖)`. -/
noncomputable def cosineDist {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - cosineSimilarity α β

/-- Formula for `cosineDist` in terms of `cosineSimilarity`. -/
theorem cosineDist_eq_one_sub_cosineSimilarity {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    cosineDist α β = 1 - cosineSimilarity α β := by rfl

/-- **Equations (7)–(8) (`eq:cosine_updated_v2`, `eq:cosine_updated_v3`, `main.tex:178-186`)**:
`L²`-normalization `v ↦ v / ‖v‖`, backed directly by Mathlib's canonical `NormedSpace.normalize`. -/
noncomputable def unitNormalize {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  NormedSpace.normalize α

/-- `unitNormalize` coincides with Mathlib's `NormedSpace.normalize`. -/
theorem unitNormalize_eq_normalize {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) :
    unitNormalize α = NormedSpace.normalize α := by rfl

/-- Coordinatewise min-max normalization `x ↦ (x - gMin) / (gMax - gMin)` from Algorithm 1,
line 6 (`main.tex:202`). -/
noncomputable def minMaxNormalize {n : ℕ} (gMin gMax : ℝ) (α : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ (α i - gMin) / (gMax - gMin))

/-- Coordinate projection of `minMaxNormalize`. -/
@[simp]
theorem minMaxNormalize_apply {n : ℕ} (gMin gMax : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    minMaxNormalize gMin gMax α i = (α i - gMin) / (gMax - gMin) := by rfl

/-! ### Plaintext Verification and Sequential Identification (`main.tex:107, 257-272`) -/

/-- Plaintext distance selected by `metric`: Euclidean distance `d(α, β)` or cosine distance
`θ(α, β)`. -/
noncomputable def plainDistance {n : ℕ} (metric : DistanceMetric)
    (α β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  match metric with
  | .euclidean => euclideanDist α β
  | .cosine => cosineDist α β

/-- Plaintext distance for the Euclidean metric is `euclideanDist`. -/
@[simp]
theorem plainDistance_euclidean {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    plainDistance .euclidean α β = euclideanDist α β := by rfl

/-- Plaintext distance for the cosine metric is `cosineDist`. -/
@[simp]
theorem plainDistance_cosine {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    plainDistance .cosine α β = cosineDist α β := by rfl

/-- Plaintext pairwise verification predicate: two embeddings match iff their distance is
strictly below `threshold` (`main.tex:107, 162, 188, 261-271`). -/
def plainVerify {n : ℕ} (metric : DistanceMetric) (threshold : ℝ)
    (α β : EuclideanSpace ℝ (Fin n)) : Prop :=
  plainDistance metric α β < threshold

/-- Characterization of `plainVerify`. -/
theorem plainVerify_iff {n : ℕ} (metric : DistanceMetric) (threshold : ℝ)
    (α β : EuclideanSpace ℝ (Fin n)) :
    plainVerify metric threshold α β ↔ plainDistance metric α β < threshold := by rfl

/-- First 0-based index in `xs` satisfying predicate `p`, or `none` if no element satisfies `p`.
Models the sequential `for` loop with early `break` in Algorithm 3 (`main.tex:257-272`). -/
noncomputable def firstMatchIndex {α : Type*} (p : α → Prop) : List α → Option ℕ
  | [] => none
  | x :: xs =>
    @ite (Option ℕ) (p x) (Classical.propDecidable (p x))
      (some 0) ((firstMatchIndex p xs).map (· + 1))

/-- On the empty list, `firstMatchIndex` returns `none`. -/
@[simp]
theorem firstMatchIndex_nil {α : Type*} (p : α → Prop) :
    firstMatchIndex p [] = none := by rfl

/-- Step equation for `firstMatchIndex` on a cons list. -/
theorem firstMatchIndex_cons {α : Type*} (p : α → Prop) (x : α) (xs : List α) :
    firstMatchIndex p (x :: xs) =
      @ite (Option ℕ) (p x) (Classical.propDecidable (p x))
        (some 0) ((firstMatchIndex p xs).map (· + 1)) := by rfl

/-- If `firstMatchIndex p xs = some i`, then `i < xs.length`. -/
theorem firstMatchIndex_lt_length {α : Type*} {p : α → Prop} {xs : List α} {i : ℕ}
    (h : firstMatchIndex p xs = some i) : i < xs.length := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    rw [firstMatchIndex_cons] at h
    split_ifs at h with hx
    · cases h
      exact Nat.zero_lt_succ _
    · cases hxs : firstMatchIndex p xs with
      | none => simp [hxs] at h
      | some j =>
        simp only [hxs, Option.map_some, Option.some.injEq] at h
        subst h
        exact Nat.succ_lt_succ (ih hxs)

/-- Exact characterization of `firstMatchIndex p xs = some i`: index `i` is in bounds, satisfies
`p`, and no earlier index satisfies `p`. -/
theorem firstMatchIndex_eq_some_iff {α : Type*} {p : α → Prop} {xs : List α} {i : ℕ} :
    firstMatchIndex p xs = some i ↔
      ∃ hi : i < xs.length, p (xs[i]'hi) ∧
        ∀ j (hj : j < i), ¬ p (xs[j]'(Nat.lt_trans hj hi)) := by
  induction xs generalizing i with
  | nil =>
    simp [firstMatchIndex_nil]
  | cons x xs ih =>
    rw [firstMatchIndex_cons]
    split_ifs with hx
    · constructor
      · intro h
        cases h
        exact ⟨Nat.zero_lt_succ _, hx, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      · rintro ⟨_, _, hprev⟩
        cases i with
        | zero => rfl
        | succ k =>
          exact absurd hx (hprev 0 (Nat.zero_lt_succ k))
    · constructor
      · intro h
        cases hxs : firstMatchIndex p xs with
        | none => simp [hxs] at h
        | some k =>
          simp only [hxs, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hk, hpk, hprev⟩ := ih.mp hxs
          refine ⟨Nat.succ_lt_succ hk, hpk, fun j hj ↦ ?_⟩
          cases j with
          | zero => exact hx
          | succ m => exact hprev m (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨hi, hpi, hprev⟩
        cases i with
        | zero => exact absurd hpi hx
        | succ k =>
          have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
          have hxs : firstMatchIndex p xs = some k :=
            ih.mpr ⟨hk, hpi, fun j hj ↦ hprev (j + 1) (Nat.succ_lt_succ hj)⟩
          simp [hxs]

/-- Exact characterization of `firstMatchIndex p xs = none`: no element of `xs` satisfies `p`. -/
theorem firstMatchIndex_eq_none_iff {α : Type*} {p : α → Prop} {xs : List α} :
    firstMatchIndex p xs = none ↔ ∀ x ∈ xs, ¬ p x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [firstMatchIndex_cons]
    split_ifs with hx
    · constructor
      · intro h; simp at h
      · intro hall; exact absurd hx (hall x (List.mem_cons_self ..))
    · simp only [Option.map_eq_none_iff, ih, List.mem_cons, forall_eq_or_imp, hx, not_false_eq_true,
        true_and]

/-- `firstMatchIndex` agrees on equal-length lists with pointwise equivalent predicates. -/
theorem firstMatchIndex_congr {α β : Type*} {p : α → Prop} {q : β → Prop}
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length)
    (heq : ∀ i (hx : i < xs.length) (hy : i < ys.length), p (xs[i]'hx) ↔ q (ys[i]'hy)) :
    firstMatchIndex p xs = firstMatchIndex q ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have h0 : p x ↔ q y := heq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have htail : firstMatchIndex p xs = firstMatchIndex q ys :=
        ih (Nat.succ.inj hlen) (fun i hx hy ↦
          heq (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))
      rw [firstMatchIndex_cons, firstMatchIndex_cons, htail]
      by_cases hp : p x
      · have hq : q y := h0.mp hp
        simp [hp, hq]
      · have hq : ¬ q y := fun h ↦ hp (h0.mpr h)
        simp [hp, hq]

/-- Plaintext sequential facial identification returning the first matching index in the embedding
database `db` (or `none` if no embedding has distance strictly below `threshold`). -/
noncomputable def plainIdentify {n : ℕ} (metric : DistanceMetric) (threshold : ℝ)
    (db : List (EuclideanSpace ℝ (Fin n))) (target : EuclideanSpace ℝ (Fin n)) : Option ℕ :=
  firstMatchIndex (fun emb ↦ plainVerify metric threshold emb target) db

/-- Characterization of `plainIdentify` in terms of `firstMatchIndex`. -/
theorem plainIdentify_eq_firstMatchIndex {n : ℕ} (metric : DistanceMetric) (threshold : ℝ)
    (db : List (EuclideanSpace ℝ (Fin n))) (target : EuclideanSpace ℝ (Fin n)) :
    plainIdentify metric threshold db target =
      firstMatchIndex (fun emb ↦ plainVerify metric threshold emb target) db := by rfl

end Papers.arxiv_2502_18514
