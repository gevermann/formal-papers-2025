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

public import Papers.arxiv_2502_18514.Distances
public import Papers.arxiv_2502_18514.Homomorphic

/-!
# CipherFace: Algorithms 1–3 and End-to-End Protocol Correctness

Formalization of the three-stage CipherFace protocol from Section 5 of Sefik Serengil and Alper
Ozpinar, "CipherFace: A Fully Homomorphic Encryption-Driven Framework for Secure Cloud-Based
Facial Recognition" (`arXiv:2502.18514`, `main.tex:190-283`):

* **Algorithm 1 (`alg:compute_embeddings`, `main.tex:190-211`)**: on-premises embedding
  extraction, optional normalization, and public-key encryption for cloud storage.
* **Algorithm 2 (`alg:homomorphic_computations`, `main.tex:215-246`)**: cloud-side homomorphic
  computation of encrypted squared Euclidean distances or encrypted cosine distances.
* **Algorithm 3 (`alg:face_recognition`, `main.tex:250-274`)**: on-premises sequential decryption
  and threshold comparison with early exit on first match.

## Main definitions

* `preprocessEmbedding`, `preprocessEmbeddingMinMax`: embedding preprocessing for Equations (6)–(8)
  (`L²`-only on cosine) vs. Algorithm 1 lines 201–205 (min-max + `L²` on cosine).
* `alg1ComputeEmbeddings`, `alg1ComputeEmbeddingsMinMax`: Algorithm 1 (`alg:compute_embeddings`).
* `alg2EncryptedStep`, `alg2HomomorphicComputations`, `alg2HomomorphicComputationsMinMax`:
  Algorithm 2 (`alg:homomorphic_computations`) and its min-max-consistent counterpart.
* `alg3ThresholdMatch`, `alg3FaceRecognition`: Algorithm 3 (`alg:face_recognition`).

## Main results

* `alg2_decrypt_euclidean`, `alg2_decrypt_cosine`: exact decryption of encrypted distances from
  Algorithms 1 and 2 to squared Euclidean distance (Eq. 5) and cosine distance (Eqs. 4, 6–8).
* `alg2_decrypt_cosine_minMax_consistent`: exact decryption and encrypted dot-product positivity
  when both Algorithm 1 and Algorithm 2 apply min-max normalization consistently.
* `cipherFace_endToEnd_correct`, `cipherFace_ringFHE_endToEnd_correct`,
  `cipherFace_endToEnd_cosine_nonzero`, `cipherFace_endToEnd_minMax_consistent`: end-to-end
  equivalence between the encrypted three-stage CipherFace protocol and plaintext identification.
* `alg1MinMax_alg2Literal_self_mismatch`: concrete formalization-note counterexample showing that
  the literal asymmetry between Algorithm 1 (with min-max) and Algorithm 2 (without min-max)
  causes self-match rejection on a genuine randomized `VectorFHE`.
* `cipherFace_nonvacuity_witness`: unconditional non-degenerate 3D witness instantiating both
  Euclidean and cosine CipherFace pipelines on `polyIdealVectorFHE 3`.
-/

public section

namespace Papers.arxiv_2502_18514

/-! ### Embedding Preprocessing (`main.tex:171-227`) -/

/-- Embedding preprocessing matching Equations (6)–(8) (`main.tex:173-186`), Algorithm 2 lines
224–227, and the summary prose (`main.tex:278-282`): identity for Euclidean distance and
`unitNormalize` for cosine distance. -/
noncomputable def preprocessEmbedding {n : ℕ} (metric : DistanceMetric)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  match metric with
  | .euclidean => v
  | .cosine => unitNormalize v

/-- `preprocessEmbedding` on `.euclidean` is the identity. -/
@[simp]
theorem preprocessEmbedding_euclidean {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    preprocessEmbedding .euclidean v = v := by rfl

/-- `preprocessEmbedding` on `.cosine` is `unitNormalize`. -/
@[simp]
theorem preprocessEmbedding_cosine {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    preprocessEmbedding .cosine v = unitNormalize v := by rfl

/-- Embedding preprocessing matching literal Algorithm 1 lines 201–205 (`main.tex:201-205`):
identity for Euclidean distance and min-max normalization followed by `unitNormalize` for cosine
distance. -/
noncomputable def preprocessEmbeddingMinMax {n : ℕ} (gMin gMax : ℝ) (metric : DistanceMetric)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  match metric with
  | .euclidean => v
  | .cosine => unitNormalize (minMaxNormalize gMin gMax v)

/-- `preprocessEmbeddingMinMax` on `.euclidean` is the identity. -/
@[simp]
theorem preprocessEmbeddingMinMax_euclidean {n : ℕ} (gMin gMax : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    preprocessEmbeddingMinMax gMin gMax .euclidean v = v := by rfl

/-- `preprocessEmbeddingMinMax` on `.cosine` applies min-max then `unitNormalize`. -/
@[simp]
theorem preprocessEmbeddingMinMax_cosine {n : ℕ} (gMin gMax : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    preprocessEmbeddingMinMax gMin gMax .cosine v =
      unitNormalize (minMaxNormalize gMin gMax v) := by rfl

/-! ### Algorithm 1 (`alg:compute_embeddings`, `main.tex:190-211`) -/

/-- **Algorithm 1 (`alg:compute_embeddings`, Equations (6)–(8) / `L²`-normalized cosine mode,
`main.tex:190-211, 278`)**: extract embeddings via `represent`, apply `preprocessEmbedding metric`,
and encrypt each database entry under `pk` using randomness `rands i`. -/
noncomputable def alg1ComputeEmbeddings {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (metric : DistanceMetric)
    (faces : List Face) (rands : ℕ → RandVec) : List CV :=
  faces.zipIdx.map fun ⟨f, i⟩ ↦
    V.encryptVec pk (rands i) (preprocessEmbedding metric (represent f))

/-- Length preservation for `alg1ComputeEmbeddings`. -/
@[simp]
theorem alg1ComputeEmbeddings_length {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (metric : DistanceMetric)
    (faces : List Face) (rands : ℕ → RandVec) :
    (alg1ComputeEmbeddings V pk represent metric faces rands).length = faces.length := by
  simp [alg1ComputeEmbeddings]

/-- Indexing lemma for `alg1ComputeEmbeddings`. -/
theorem alg1ComputeEmbeddings_getElem {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (metric : DistanceMetric)
    (faces : List Face) (rands : ℕ → RandVec) {i : ℕ}
    (hi : i < (alg1ComputeEmbeddings V pk represent metric faces rands).length) :
    (alg1ComputeEmbeddings V pk represent metric faces rands)[i]'hi =
      V.encryptVec pk (rands i)
        (preprocessEmbedding metric (represent (faces[i]'(by simpa using hi)))) := by
  simp [alg1ComputeEmbeddings]

/-- **Literal Algorithm 1 (`alg:compute_embeddings`, lines 201–205, `main.tex:190-211`)**:
applies `minMaxNormalize gMin gMax` before `unitNormalize` on cosine distance, then encrypts each
database embedding under `pk`. -/
noncomputable def alg1ComputeEmbeddingsMinMax {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (gMin gMax : ℝ) (metric : DistanceMetric)
    (faces : List Face) (rands : ℕ → RandVec) : List CV :=
  faces.zipIdx.map fun ⟨f, i⟩ ↦
    V.encryptVec pk (rands i) (preprocessEmbeddingMinMax gMin gMax metric (represent f))

/-- Length preservation for `alg1ComputeEmbeddingsMinMax`. -/
@[simp]
theorem alg1ComputeEmbeddingsMinMax_length {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (gMin gMax : ℝ) (metric : DistanceMetric)
    (faces : List Face) (rands : ℕ → RandVec) :
    (alg1ComputeEmbeddingsMinMax V pk represent gMin gMax metric faces rands).length =
      faces.length := by
  simp [alg1ComputeEmbeddingsMinMax]

/-- Indexing lemma for `alg1ComputeEmbeddingsMinMax`. -/
theorem alg1ComputeEmbeddingsMinMax_getElem {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (gMin gMax : ℝ) (metric : DistanceMetric)
    (faces : List Face) (rands : ℕ → RandVec) {i : ℕ}
    (hi : i < (alg1ComputeEmbeddingsMinMax V pk represent gMin gMax metric faces rands).length) :
    (alg1ComputeEmbeddingsMinMax V pk represent gMin gMax metric faces rands)[i]'hi =
      V.encryptVec pk (rands i)
        (preprocessEmbeddingMinMax gMin gMax metric (represent (faces[i]'(by simpa using hi)))) :=
  by simp [alg1ComputeEmbeddingsMinMax]

/-! ### Algorithm 2 (`alg:homomorphic_computations`, `main.tex:215-246`) -/

/-- Per-entry encrypted distance step inside Algorithm 2 (`main.tex:235-240`):
* `.euclidean`: `diff := encSource - encTarget`, returning `diff · diff`;
* `.cosine`: `encOne - (encSource · encTarget)`. -/
def alg2EncryptedStep {PK SK RandVec RandScalar CV CS : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK) (encOne : CS)
    (metric : DistanceMetric) (encSource encTarget : CV) : CS :=
  match metric with
  | .euclidean =>
    let diff := V.subVec pk encSource encTarget
    V.dotVec pk diff diff
  | .cosine =>
    V.subScalar pk encOne (V.dotVec pk encSource encTarget)

/-- Expansion of `alg2EncryptedStep` on `.euclidean`. -/
@[simp]
theorem alg2EncryptedStep_euclidean {PK SK RandVec RandScalar CV CS : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK) (encOne : CS)
    (encSource encTarget : CV) :
    alg2EncryptedStep V pk encOne .euclidean encSource encTarget =
      V.dotVec pk (V.subVec pk encSource encTarget) (V.subVec pk encSource encTarget) := by rfl

/-- Expansion of `alg2EncryptedStep` on `.cosine`. -/
@[simp]
theorem alg2EncryptedStep_cosine {PK SK RandVec RandScalar CV CS : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK) (encOne : CS)
    (encSource encTarget : CV) :
    alg2EncryptedStep V pk encOne .cosine encSource encTarget =
      V.subScalar pk encOne (V.dotVec pk encSource encTarget) := by rfl

/-- **Algorithm 2 (`alg:homomorphic_computations`, `main.tex:215-246`)**:
extract target embedding, apply `L²` normalization when `metric = .cosine` (lines 224–227),
encrypt the target and scalar `1` under `pk` (lines 229, 231), and compute encrypted distances
against every stored ciphertext in `encDB` (lines 233–242). -/
noncomputable def alg2HomomorphicComputations {PK SK RandVec RandScalar CV CS Face : Type*}
    {n : ℕ} (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (metric : DistanceMetric)
    (encDB : List CV) (target : Face) (rTarget : RandVec) (rOne : RandScalar) : List CS :=
  let encTarget := V.encryptVec pk rTarget (preprocessEmbedding metric (represent target))
  let encOne := V.encryptScalar pk rOne 1
  encDB.map fun encSource ↦ alg2EncryptedStep V pk encOne metric encSource encTarget

/-- Length preservation for `alg2HomomorphicComputations`. -/
@[simp]
theorem alg2HomomorphicComputations_length {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (metric : DistanceMetric)
    (encDB : List CV) (target : Face) (rTarget : RandVec) (rOne : RandScalar) :
    (alg2HomomorphicComputations V pk represent metric encDB target rTarget rOne).length =
      encDB.length := by
  simp [alg2HomomorphicComputations]

/-- Indexing lemma for `alg2HomomorphicComputations`. -/
theorem alg2HomomorphicComputations_getElem {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (metric : DistanceMetric)
    (encDB : List CV) (target : Face) (rTarget : RandVec) (rOne : RandScalar) {i : ℕ}
    (hi : i < (alg2HomomorphicComputations V pk represent metric encDB target rTarget
      rOne).length) :
    (alg2HomomorphicComputations V pk represent metric encDB target rTarget rOne)[i]'hi =
      alg2EncryptedStep V pk (V.encryptScalar pk rOne 1) metric
        (encDB[i]'(by simpa using hi))
        (V.encryptVec pk rTarget (preprocessEmbedding metric (represent target))) := by
  simp [alg2HomomorphicComputations]

/-- **Repaired Algorithm 2 (min-max-consistent mode)**: applies the same
`minMaxNormalize gMin gMax` preprocessing as Algorithm 1 before `unitNormalize` on cosine
distance, matching `alg1ComputeEmbeddingsMinMax` symmetrically. -/
noncomputable def alg2HomomorphicComputationsMinMax {PK SK RandVec RandScalar CV CS Face : Type*}
    {n : ℕ} (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (gMin gMax : ℝ) (metric : DistanceMetric)
    (encDB : List CV) (target : Face) (rTarget : RandVec) (rOne : RandScalar) : List CS :=
  let encTarget :=
    V.encryptVec pk rTarget (preprocessEmbeddingMinMax gMin gMax metric (represent target))
  let encOne := V.encryptScalar pk rOne 1
  encDB.map fun encSource ↦ alg2EncryptedStep V pk encOne metric encSource encTarget

/-- Length preservation for `alg2HomomorphicComputationsMinMax`. -/
@[simp]
theorem alg2HomomorphicComputationsMinMax_length {PK SK RandVec RandScalar CV CS Face : Type*}
    {n : ℕ} (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (gMin gMax : ℝ) (metric : DistanceMetric)
    (encDB : List CV) (target : Face) (rTarget : RandVec) (rOne : RandScalar) :
    (alg2HomomorphicComputationsMinMax V pk represent gMin gMax metric encDB target rTarget
        rOne).length = encDB.length := by
  simp [alg2HomomorphicComputationsMinMax]

/-- Indexing lemma for `alg2HomomorphicComputationsMinMax`. -/
theorem alg2HomomorphicComputationsMinMax_getElem {PK SK RandVec RandScalar CV CS Face : Type*}
    {n : ℕ} (V : VectorFHE PK SK RandVec RandScalar n CV CS) (pk : PK)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (gMin gMax : ℝ) (metric : DistanceMetric)
    (encDB : List CV) (target : Face) (rTarget : RandVec) (rOne : RandScalar) {i : ℕ}
    (hi : i < (alg2HomomorphicComputationsMinMax V pk represent gMin gMax metric encDB target
      rTarget rOne).length) :
    (alg2HomomorphicComputationsMinMax V pk represent gMin gMax metric encDB target rTarget
        rOne)[i]'hi =
      alg2EncryptedStep V pk (V.encryptScalar pk rOne 1) metric
        (encDB[i]'(by simpa using hi))
        (V.encryptVec pk rTarget
          (preprocessEmbeddingMinMax gMin gMax metric (represent target))) := by
  simp [alg2HomomorphicComputationsMinMax]

/-! ### Algorithm 3 (`alg:face_recognition`, `main.tex:250-274`) -/

/-- Threshold comparison predicate in Algorithm 3 (`main.tex:261-271`):
`decryptedDist < threshold * threshold` for Euclidean distance and
`decryptedDist < threshold` for cosine distance. -/
def alg3ThresholdMatch (metric : DistanceMetric) (threshold decryptedDist : ℝ) : Prop :=
  match metric with
  | .euclidean => decryptedDist < threshold * threshold
  | .cosine => decryptedDist < threshold

/-- `alg3ThresholdMatch` on `.euclidean`. -/
@[simp]
theorem alg3ThresholdMatch_euclidean (threshold decryptedDist : ℝ) :
    alg3ThresholdMatch .euclidean threshold decryptedDist ↔
      decryptedDist < threshold * threshold := by rfl

/-- `alg3ThresholdMatch` on `.cosine`. -/
@[simp]
theorem alg3ThresholdMatch_cosine (threshold decryptedDist : ℝ) :
    alg3ThresholdMatch .cosine threshold decryptedDist ↔ decryptedDist < threshold := by rfl

/-- **Algorithm 3 (`alg:face_recognition`, `main.tex:250-274`)**:
decrypt encrypted distances sequentially using `sk` and return the first 0-based database index
satisfying `alg3ThresholdMatch`, or `none` if no item matches. -/
noncomputable def alg3FaceRecognition {PK SK RandVec RandScalar CV CS : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (sk : SK) (metric : DistanceMetric)
    (threshold : ℝ) (encResults : List CS) : Option ℕ :=
  firstMatchIndex (fun c ↦ alg3ThresholdMatch metric threshold (V.decryptScalar sk c)) encResults

/-- Characterization of `alg3FaceRecognition` via `firstMatchIndex`. -/
theorem alg3FaceRecognition_eq_firstMatchIndex {PK SK RandVec RandScalar CV CS : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) (sk : SK) (metric : DistanceMetric)
    (threshold : ℝ) (encResults : List CS) :
    alg3FaceRecognition V sk metric threshold encResults =
      firstMatchIndex (fun c ↦ alg3ThresholdMatch metric threshold (V.decryptScalar sk c))
        encResults := by rfl

/-! ### Decryption Correctness of Encrypted Distances (`main.tex:150-246`) -/

/-- **Encrypted squared Euclidean distance correctness (`main.tex:162-167, 235-237`)**:
under any valid key pair, decrypting the `i`-th ciphertext produced by Algorithm 2 on Algorithm 1's
encrypted database recovers the exact squared Euclidean distance `d(α, β)²` (Equation (5)). -/
theorem alg2_decrypt_euclidean {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) {pk : PK} {sk : SK}
    (hk : V.validKey pk sk) (represent : Face → EuclideanSpace ℝ (Fin n))
    (faces : List Face) (rands : ℕ → RandVec) (target : Face)
    (rTarget : RandVec) (rOne : RandScalar) {i : ℕ} (hi : i < faces.length) :
    let encDB := alg1ComputeEmbeddings V pk represent .euclidean faces rands
    let encRes := alg2HomomorphicComputations V pk represent .euclidean encDB target rTarget rOne
    V.decryptScalar sk (encRes[i]'(by simpa [encRes, encDB] using hi)) =
      squaredEuclideanDist (represent (faces[i]'hi)) (represent target) := by
  intro encDB encRes
  rw [alg2HomomorphicComputations_getElem, alg2EncryptedStep_euclidean,
    alg1ComputeEmbeddings_getElem, V.decryptScalar_dotVec hk, V.decryptVec_subVec hk,
    V.decryptVec_encryptVec hk, V.decryptVec_encryptVec hk, preprocessEmbedding_euclidean,
    preprocessEmbedding_euclidean, squaredEuclideanDist_eq_inner_sub]

/-- **Encrypted cosine distance correctness (`main.tex:171-188, 238-239`)**:
under any valid key pair, decrypting the `i`-th ciphertext produced by Algorithm 2 on Algorithm 1's
`L²`-normalized encrypted database recovers the exact cosine distance `θ(α, β)` (Equations (4) and
(6)–(8)). -/
theorem alg2_decrypt_cosine {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) {pk : PK} {sk : SK}
    (hk : V.validKey pk sk) (represent : Face → EuclideanSpace ℝ (Fin n))
    (faces : List Face) (rands : ℕ → RandVec) (target : Face)
    (rTarget : RandVec) (rOne : RandScalar) {i : ℕ} (hi : i < faces.length) :
    let encDB := alg1ComputeEmbeddings V pk represent .cosine faces rands
    let encRes := alg2HomomorphicComputations V pk represent .cosine encDB target rTarget rOne
    V.decryptScalar sk (encRes[i]'(by simpa [encRes, encDB] using hi)) =
      cosineDist (represent (faces[i]'hi)) (represent target) := by
  intro encDB encRes
  rw [alg2HomomorphicComputations_getElem, alg2EncryptedStep_cosine,
    alg1ComputeEmbeddings_getElem, V.decryptScalar_subScalar hk,
    V.decryptScalar_encryptScalar hk, V.decryptScalar_dotVec hk,
    V.decryptVec_encryptVec hk, V.decryptVec_encryptVec hk,
    preprocessEmbedding_cosine, preprocessEmbedding_cosine,
    cosineDist_eq_one_sub_inner_normalize]

/-- **Consistent min-max cosine distance correctness and non-negativity (`main.tex:169, 201-205`)**:
when both Algorithm 1 and the repaired Algorithm 2 apply `minMaxNormalize gMin gMax` before
`unitNormalize`, decrypting the `i`-th result yields the exact cosine distance between the
min-max-normalized embeddings; moreover, whenever `gMin < gMax` and all coordinates lie in
`[gMin, gMax]`, the intermediate encrypted inner product decrypts into `[0, 1]` and the decrypted
cosine distance lies in `[0, 1]`. -/
theorem alg2_decrypt_cosine_minMax_consistent {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) {pk : PK} {sk : SK}
    (hk : V.validKey pk sk) (represent : Face → EuclideanSpace ℝ (Fin n))
    {gMin gMax : ℝ} (hRange : gMin < gMax)
    (faces : List Face) (rands : ℕ → RandVec) (target : Face)
    (rTarget : RandVec) (rOne : RandScalar) {i : ℕ} (hi : i < faces.length)
    (hFaceIcc : ∀ k : Fin n, represent (faces[i]'hi) k ∈ Set.Icc gMin gMax)
    (hTargetIcc : ∀ k : Fin n, represent target k ∈ Set.Icc gMin gMax) :
    let encDB := alg1ComputeEmbeddingsMinMax V pk represent gMin gMax .cosine faces rands
    let encTarget :=
      V.encryptVec pk rTarget (preprocessEmbeddingMinMax gMin gMax .cosine (represent target))
    let encRes :=
      alg2HomomorphicComputationsMinMax V pk represent gMin gMax .cosine encDB target rTarget rOne
    V.decryptScalar sk (encRes[i]'(by simpa [encRes, encDB] using hi)) =
        cosineDist (minMaxNormalize gMin gMax (represent (faces[i]'hi)))
          (minMaxNormalize gMin gMax (represent target)) ∧
      V.decryptScalar sk (V.dotVec pk (encDB[i]'(by simpa [encDB] using hi)) encTarget) ∈
        Set.Icc (0 : ℝ) 1 ∧
      V.decryptScalar sk (encRes[i]'(by simpa [encRes, encDB] using hi)) ∈ Set.Icc (0 : ℝ) 1 := by
  intro encDB encTarget encRes
  have hdec :
      V.decryptScalar sk (encRes[i]'(by simpa [encRes, encDB] using hi)) =
        cosineDist (minMaxNormalize gMin gMax (represent (faces[i]'hi)))
          (minMaxNormalize gMin gMax (represent target)) := by
    rw [alg2HomomorphicComputationsMinMax_getElem, alg2EncryptedStep_cosine,
      alg1ComputeEmbeddingsMinMax_getElem, V.decryptScalar_subScalar hk,
      V.decryptScalar_encryptScalar hk, V.decryptScalar_dotVec hk,
      V.decryptVec_encryptVec hk, V.decryptVec_encryptVec hk,
      preprocessEmbeddingMinMax_cosine, preprocessEmbeddingMinMax_cosine,
      cosineDist_eq_one_sub_inner_normalize]
  have hdot :
      V.decryptScalar sk (V.dotVec pk (encDB[i]'(by simpa [encDB] using hi)) encTarget) ∈
        Set.Icc (0 : ℝ) 1 := by
    rw [alg1ComputeEmbeddingsMinMax_getElem, V.decryptScalar_dotVec hk,
      V.decryptVec_encryptVec hk, V.decryptVec_encryptVec hk,
      preprocessEmbeddingMinMax_cosine, preprocessEmbeddingMinMax_cosine]
    exact inner_unitNormalize_minMaxNormalize_mem_Icc hRange hFaceIcc hTargetIcc
  refine ⟨hdec, hdot, ?_⟩
  rw [hdec]
  exact cosineDist_minMaxNormalize_mem_Icc hRange hFaceIcc hTargetIcc

/-! ### Algorithm 3 and End-to-End CipherFace Correctness (`main.tex:250-283`) -/

/-- **Pairwise Euclidean verification equivalence (`main.tex:162, 261-265`)**:
for any nonnegative threshold `0 ≤ threshold`, Algorithm 3's squared-threshold comparison on the
decrypted ciphertext is equivalent to plaintext Euclidean verification. -/
theorem alg3_match_iff_plainVerify_euclidean {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) {pk : PK} {sk : SK}
    (hk : V.validKey pk sk) (represent : Face → EuclideanSpace ℝ (Fin n))
    (faces : List Face) (rands : ℕ → RandVec) (target : Face)
    (rTarget : RandVec) (rOne : RandScalar) {threshold : ℝ} (hth : 0 ≤ threshold)
    {i : ℕ} (hi : i < faces.length) :
    let encDB := alg1ComputeEmbeddings V pk represent .euclidean faces rands
    let encRes := alg2HomomorphicComputations V pk represent .euclidean encDB target rTarget rOne
    alg3ThresholdMatch .euclidean threshold
        (V.decryptScalar sk (encRes[i]'(by simpa [encRes, encDB] using hi))) ↔
      plainVerify .euclidean threshold (represent (faces[i]'hi)) (represent target) := by
  intro encDB encRes
  rw [alg3ThresholdMatch_euclidean, alg2_decrypt_euclidean V hk, plainVerify_iff,
    plainDistance_euclidean, ← sq, ← euclideanDist_lt_iff_squared_lt _ _ hth]

/-- **Pairwise cosine verification equivalence (`main.tex:171-188, 266-270`)**:
Algorithm 3's threshold comparison on the decrypted cosine ciphertext is equivalent to plaintext
cosine verification. -/
theorem alg3_match_iff_plainVerify_cosine {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) {pk : PK} {sk : SK}
    (hk : V.validKey pk sk) (represent : Face → EuclideanSpace ℝ (Fin n))
    (faces : List Face) (rands : ℕ → RandVec) (target : Face)
    (rTarget : RandVec) (rOne : RandScalar) (threshold : ℝ)
    {i : ℕ} (hi : i < faces.length) :
    let encDB := alg1ComputeEmbeddings V pk represent .cosine faces rands
    let encRes := alg2HomomorphicComputations V pk represent .cosine encDB target rTarget rOne
    alg3ThresholdMatch .cosine threshold
        (V.decryptScalar sk (encRes[i]'(by simpa [encRes, encDB] using hi))) ↔
      plainVerify .cosine threshold (represent (faces[i]'hi)) (represent target) := by
  intro encDB encRes
  rw [alg3ThresholdMatch_cosine, alg2_decrypt_cosine V hk, plainVerify_iff, plainDistance_cosine]

/-- **Main Headline Theorem — CipherFace End-to-End Correctness (Algorithms 1–3,
`main.tex:190-283`)**:
Under any valid key pair `(pk, sk)` of a `VectorFHE` scheme and any threshold satisfying
`metric = .euclidean → 0 ≤ threshold`, running Algorithm 1 (on-premises encryption), Algorithm 2
(cloud homomorphic distance evaluation), and Algorithm 3 (on-premises decryption and first-match
search) yields the exact same identification outcome as plaintext facial recognition. -/
theorem cipherFace_endToEnd_correct {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) {pk : PK} {sk : SK}
    (hk : V.validKey pk sk) (represent : Face → EuclideanSpace ℝ (Fin n))
    (metric : DistanceMetric) (threshold : ℝ)
    (hth : metric = .euclidean → 0 ≤ threshold)
    (faces : List Face) (rands : ℕ → RandVec) (target : Face)
    (rTarget : RandVec) (rOne : RandScalar) :
    let encDB := alg1ComputeEmbeddings V pk represent metric faces rands
    let encRes := alg2HomomorphicComputations V pk represent metric encDB target rTarget rOne
    alg3FaceRecognition V sk metric threshold encRes =
      plainIdentify metric threshold (faces.map represent) (represent target) := by
  intro encDB encRes
  rw [alg3FaceRecognition_eq_firstMatchIndex, plainIdentify_eq_firstMatchIndex]
  refine firstMatchIndex_congr (by simp [encRes, encDB]) ?_
  intro i hEnc hPlain
  have hi : i < faces.length := by simpa [encRes, encDB] using hEnc
  simp only [List.getElem_map]
  cases metric with
  | euclidean =>
    exact alg3_match_iff_plainVerify_euclidean V hk represent faces rands target rTarget rOne
      (hth rfl) hi
  | cosine =>
    exact alg3_match_iff_plainVerify_cosine V hk represent faces rands target rTarget rOne
      threshold hi

/-- **Scalar `RingFHE` End-to-End Correctness**: specialization of `cipherFace_endToEnd_correct`
to any real commutative-ring FHE scheme lifted coordinatewise via `RingFHE.toVectorFHE`. -/
theorem cipherFace_ringFHE_endToEnd_correct {PK SK Rand C Face : Type*} {n : ℕ}
    (S : RingFHE PK SK Rand ℝ C) {pk : PK} {sk : SK} (hk : S.validKey pk sk)
    (represent : Face → EuclideanSpace ℝ (Fin n)) (metric : DistanceMetric) (threshold : ℝ)
    (hth : metric = .euclidean → 0 ≤ threshold)
    (faces : List Face) (rands : ℕ → Fin n → Rand) (target : Face)
    (rTarget : Fin n → Rand) (rOne : Rand) :
    let V := S.toVectorFHE n
    let encDB := alg1ComputeEmbeddings V pk represent metric faces rands
    let encRes := alg2HomomorphicComputations V pk represent metric encDB target rTarget rOne
    alg3FaceRecognition V sk metric threshold encRes =
      plainIdentify metric threshold (faces.map represent) (represent target) :=
  cipherFace_endToEnd_correct (S.toVectorFHE n) ((S.toVectorFHE_validKey n pk sk).mpr hk)
    represent metric threshold hth faces rands target rTarget rOne

/-- **Nonzero Cosine End-to-End Correctness with Geometric Angle Bounds**:
when every database embedding and the target embedding are nonzero, the encrypted cosine pipeline
matches plaintext identification and every decrypted encrypted distance equals
`1 - cos(∠ α β)` and lies in `[0, 2]`. -/
theorem cipherFace_endToEnd_cosine_nonzero {PK SK RandVec RandScalar CV CS Face : Type*} {n : ℕ}
    (V : VectorFHE PK SK RandVec RandScalar n CV CS) {pk : PK} {sk : SK}
    (hk : V.validKey pk sk) (represent : Face → EuclideanSpace ℝ (Fin n))
    (threshold : ℝ) (faces : List Face) (rands : ℕ → RandVec) (target : Face)
    (rTarget : RandVec) (rOne : RandScalar)
    (hFaces : ∀ f ∈ faces, represent f ≠ 0) (hTarget : represent target ≠ 0) :
    let encDB := alg1ComputeEmbeddings V pk represent .cosine faces rands
    let encRes := alg2HomomorphicComputations V pk represent .cosine encDB target rTarget rOne
    alg3FaceRecognition V sk .cosine threshold encRes =
        plainIdentify .cosine threshold (faces.map represent) (represent target) ∧
      ∀ (i : ℕ) (hi : i < faces.length),
        let d := V.decryptScalar sk (encRes[i]'(by simpa [encRes, encDB] using hi))
        d = 1 - Real.cos (InnerProductGeometry.angle (represent (faces[i]'hi)) (represent target)) ∧
          0 ≤ d ∧ d ≤ 2 := by
  intro encDB encRes
  refine ⟨cipherFace_endToEnd_correct V hk represent .cosine threshold
    (fun h ↦ nomatch h) faces rands target rTarget rOne, ?_⟩
  intro i hi
  have hf : represent (faces[i]'hi) ≠ 0 := hFaces _ (List.getElem_mem hi)
  have hdec : V.decryptScalar sk (encRes[i]'(by simpa [encRes, encDB] using hi)) =
      cosineDist (represent (faces[i]'hi)) (represent target) :=
    alg2_decrypt_cosine V hk represent faces rands target rTarget rOne hi
  refine ⟨hdec.trans (cosineDist_eq_one_sub_cos_angle hf hTarget), ?_, ?_⟩
  · rw [hdec]; exact cosineDist_nonneg hf hTarget
  · rw [hdec]; exact cosineDist_le_two hf hTarget

/-- **End-to-End Correctness for Min-Max-Consistent Cosine Identification**:
when both Algorithm 1 and repaired Algorithm 2 apply `minMaxNormalize gMin gMax` before
`unitNormalize`, Algorithm 3 matches plaintext cosine identification on the min-max-normalized
embeddings and guarantees nonnegative encrypted dot products when `gMin < gMax` and all
coordinates lie in `[gMin, gMax]`. -/
theorem cipherFace_endToEnd_minMax_consistent {PK SK RandVec RandScalar CV CS Face : Type*}
    {n : ℕ} (V : VectorFHE PK SK RandVec RandScalar n CV CS) {pk : PK} {sk : SK}
    (hk : V.validKey pk sk) (represent : Face → EuclideanSpace ℝ (Fin n))
    {gMin gMax : ℝ} (hRange : gMin < gMax) (threshold : ℝ)
    (faces : List Face) (rands : ℕ → RandVec) (target : Face)
    (rTarget : RandVec) (rOne : RandScalar)
    (hFacesIcc : ∀ f ∈ faces, ∀ k : Fin n, represent f k ∈ Set.Icc gMin gMax)
    (hTargetIcc : ∀ k : Fin n, represent target k ∈ Set.Icc gMin gMax) :
    let encDB := alg1ComputeEmbeddingsMinMax V pk represent gMin gMax .cosine faces rands
    let encTarget :=
      V.encryptVec pk rTarget (preprocessEmbeddingMinMax gMin gMax .cosine (represent target))
    let encRes :=
      alg2HomomorphicComputationsMinMax V pk represent gMin gMax .cosine encDB target rTarget rOne
    alg3FaceRecognition V sk .cosine threshold encRes =
        plainIdentify .cosine threshold
          (faces.map fun f ↦ minMaxNormalize gMin gMax (represent f))
          (minMaxNormalize gMin gMax (represent target)) ∧
      ∀ (i : ℕ) (hi : i < faces.length),
        V.decryptScalar sk (V.dotVec pk (encDB[i]'(by simpa [encDB] using hi)) encTarget) ∈
          Set.Icc (0 : ℝ) 1 := by
  intro encDB encTarget encRes
  constructor
  · rw [alg3FaceRecognition_eq_firstMatchIndex, plainIdentify_eq_firstMatchIndex]
    refine firstMatchIndex_congr (by simp [encRes, encDB]) ?_
    intro i hEnc hPlain
    have hi : i < faces.length := by simpa [encRes, encDB] using hEnc
    have hfi := hFacesIcc _ (List.getElem_mem hi)
    have hcons :=
      (alg2_decrypt_cosine_minMax_consistent V hk represent hRange faces rands target rTarget rOne
        hi hfi hTargetIcc).1
    simp only [List.getElem_map, alg3ThresholdMatch_cosine, plainVerify_iff, plainDistance_cosine]
    rw [hcons]
  · intro i hi
    have hfi := hFacesIcc _ (List.getElem_mem hi)
    exact (alg2_decrypt_cosine_minMax_consistent V hk represent hRange faces rands target rTarget
      rOne hi hfi hTargetIcc).2.1

/-! ### Formalization-Note Counterexample and Non-Degenerate Joint Witness -/

/-- **Formalization note end-to-end counterexample (Algorithm 1 vs. Algorithm 2 min-max asymmetry,
`main.tex:201-205` vs. `main.tex:224-227`)**:
On the randomized polynomial ideal-masking `VectorFHE` over `ℝ²` with `sk = 7`, `pk = X - C 7`,
`gMin = -1`, `gMax = 1`, `threshold = 1 / 2`, and identical database and target embedding
`α = (-1, 0) ∈ [-1, 1]²`, plaintext cosine identification accepts (`some 0`), whereas combining
literal Algorithm 1 (with min-max) and literal Algorithm 2 (without min-max) produces decrypted
distance `1` and rejects (`none`). -/
theorem alg1MinMax_alg2Literal_self_mismatch :
    let V := polyIdealVectorFHE 2
    let sk : ℝ := 7
    let pk : Polynomial ℝ := Polynomial.X - Polynomial.C sk
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let rands : ℕ → Fin 2 → Polynomial ℝ := fun _ _ ↦ Polynomial.X
    let rTarget : Fin 2 → Polynomial ℝ := fun _ ↦ Polynomial.C 3
    let rOne : Polynomial ℝ := Polynomial.X + 1
    let encDB := alg1ComputeEmbeddingsMinMax V pk id (-1) 1 .cosine [α] rands
    let encRes := alg2HomomorphicComputations V pk id .cosine encDB α rTarget rOne
    V.validKey pk sk ∧
      α ≠ 0 ∧
      (∀ i : Fin 2, α i ∈ Set.Icc (-1 : ℝ) 1) ∧
      plainIdentify .cosine (1 / 2) [α] α = some 0 ∧
      alg3FaceRecognition V sk .cosine (1 / 2) encRes = none := by
  intro V sk pk α rands rTarget rOne encDB encRes
  have hk : V.validKey pk sk := polyIdealVectorFHE_validKey_X_sub_C 2 sk
  have hα0 : α ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [α] at this
  have hαIcc : ∀ i : Fin 2, α i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [α]
  have hPlain : plainIdentify .cosine (1 / 2) [α] α = some 0 := by
    rw [plainIdentify_eq_firstMatchIndex, firstMatchIndex_eq_some_iff]
    refine ⟨Nat.zero_lt_one, ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    rw [List.getElem_cons_zero, plainVerify_iff, plainDistance_cosine, cosineDist_self hα0]
    norm_num
  have hEncDec :
      V.decryptScalar sk (encRes[0]'(by simp [encRes, encDB])) = 1 := by
    rw [alg2HomomorphicComputations_getElem, alg2EncryptedStep_cosine,
      alg1ComputeEmbeddingsMinMax_getElem, V.decryptScalar_subScalar hk,
      V.decryptScalar_encryptScalar hk, V.decryptScalar_dotVec hk,
      V.decryptVec_encryptVec hk, V.decryptVec_encryptVec hk,
      preprocessEmbeddingMinMax_cosine, preprocessEmbedding_cosine]
    have hinner :
        inner ℝ (unitNormalize (minMaxNormalize (-1) 1 α)) (unitNormalize α) = 0 := by
      rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, unitNormalize_apply,
        minMaxNormalize_apply, α, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    simp only [List.getElem_cons_zero, id_eq, hinner]
    norm_num
  have hReject : alg3FaceRecognition V sk .cosine (1 / 2) encRes = none := by
    rw [alg3FaceRecognition_eq_firstMatchIndex, firstMatchIndex_eq_none_iff]
    intro c hc
    have hlen : encRes.length = 1 := by simp [encRes, encDB]
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hj0 : j = 0 := by omega
    subst hj0
    rw [alg3ThresholdMatch_cosine, hEncDec]
    norm_num
  exact ⟨hk, hα0, hαIcc, hPlain, hReject⟩

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness for CipherFace (`main.tex:190-283`)**:
Instantiates `cipherFace_endToEnd_correct` and `cipherFace_endToEnd_cosine_nonzero` on
`polyIdealVectorFHE 3` (`n = 3`, `sk = 7`, `pk = X - C 7`) with a 2-entry non-collinear facial
database `[e₀, e₁]`, distinct nontrivial encryption randomness yielding distinct ciphertexts,
matching entry `1` (while rejecting entry `0`) for both Euclidean and cosine distance metrics. -/
theorem cipherFace_nonvacuity_witness :
    let V := polyIdealVectorFHE 3
    let sk : ℝ := 7
    let pk : Polynomial ℝ := Polynomial.X - Polynomial.C sk
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3, 4]
    let tEuc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3, 9 / 2]
    let tCos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 6, 8]
    let rands : ℕ → Fin 3 → Polynomial ℝ := fun k _ ↦ Polynomial.X ^ (k + 1)
    let rTarget : Fin 3 → Polynomial ℝ := fun _ ↦ Polynomial.C 5 + Polynomial.X
    let rOne : Polynomial ℝ := Polynomial.X ^ 2 + 1
    let faces : List (EuclideanSpace ℝ (Fin 3)) := [e₀, e₁]
    V.validKey pk sk ∧
      e₀ ≠ 0 ∧ e₁ ≠ 0 ∧ tCos ≠ 0 ∧
      V.encryptVec pk (rands 0) e₀ ≠ V.encryptVec pk (rands 1) e₀ ∧
      alg3FaceRecognition V sk .euclidean 1
          (alg2HomomorphicComputations V pk id .euclidean
            (alg1ComputeEmbeddings V pk id .euclidean faces rands) tEuc rTarget rOne) =
        some 1 ∧
      plainIdentify .euclidean 1 faces tEuc = some 1 ∧
      alg3FaceRecognition V sk .cosine (1 / 4)
          (alg2HomomorphicComputations V pk id .cosine
            (alg1ComputeEmbeddings V pk id .cosine faces rands) tCos rTarget rOne) =
        some 1 ∧
      plainIdentify .cosine (1 / 4) faces tCos = some 1 := by
  intro V sk pk e₀ e₁ tEuc tCos rands rTarget rOne faces
  have hk : V.validKey pk sk := polyIdealVectorFHE_validKey_X_sub_C 3 sk
  have he0 : e₀ ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp [e₀] at this
  have he1 : e₁ ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; simp [e₁] at this
  have htCos0 : tCos ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; simp [tCos] at this
  have hRandDistinct : V.encryptVec pk (rands 0) e₀ ≠ V.encryptVec pk (rands 1) e₀ := by
    have hrne : rands 0 0 ≠ rands 1 0 := by
      intro hX
      have hv := congrArg (Polynomial.eval (2 : ℝ)) hX
      norm_num [rands] at hv
    exact polyIdealVectorFHE_encryptVec_ne hk hrne e₀
  have hEucPlain : plainIdentify .euclidean 1 faces tEuc = some 1 := by
    rw [plainIdentify_eq_firstMatchIndex, firstMatchIndex_eq_some_iff]
    have hd1 : euclideanDist e₁ tEuc < 1 := by
      rw [euclideanDist_lt_iff_squared_lt _ _ (by norm_num), squaredEuclideanDist_eq_sum]
      simp only [Fin.sum_univ_three, e₁, tEuc, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
    have hd0 : ¬ euclideanDist e₀ tEuc < 1 := by
      rw [euclideanDist_lt_iff_squared_lt _ _ (by norm_num), squaredEuclideanDist_eq_sum]
      simp only [Fin.sum_univ_three, e₀, tEuc, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
    refine ⟨by simp [faces], ?_, ?_⟩
    · simpa [faces, plainVerify_iff, plainDistance_euclidean] using hd1
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [faces, plainVerify_iff, plainDistance_euclidean] using hd0
  have hEucEnc :
      alg3FaceRecognition V sk .euclidean 1
        (alg2HomomorphicComputations V pk id .euclidean
          (alg1ComputeEmbeddings V pk id .euclidean faces rands) tEuc rTarget rOne) = some 1 := by
    rw [cipherFace_endToEnd_correct V hk id .euclidean 1 (fun _ ↦ by norm_num) faces rands tEuc
      rTarget rOne, List.map_id]
    exact hEucPlain
  have hCosPlain : plainIdentify .cosine (1 / 4) faces tCos = some 1 := by
    rw [plainIdentify_eq_firstMatchIndex, firstMatchIndex_eq_some_iff]
    have htScale : tCos = (2 : ℝ) • e₁ := by
      ext i
      fin_cases i <;> simp [tCos, e₁] <;> norm_num
    have hc1 : cosineDist e₁ tCos < 1 / 4 := by
      rw [htScale, cosineDist_smul_right (by norm_num), cosineDist_self he1]
      norm_num
    have hc0 : ¬ cosineDist e₀ tCos < 1 / 4 := by
      rw [cosineDist_eq_one_sub_cosineSimilarity, cosineSimilarity_eq, PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, e₀, tCos,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    refine ⟨by simp [faces], ?_, ?_⟩
    · simpa [faces, plainVerify_iff, plainDistance_cosine] using hc1
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [faces, plainVerify_iff, plainDistance_cosine] using hc0
  have hCosEnc :
      alg3FaceRecognition V sk .cosine (1 / 4)
        (alg2HomomorphicComputations V pk id .cosine
          (alg1ComputeEmbeddings V pk id .cosine faces rands) tCos rTarget rOne) = some 1 := by
    rw [cipherFace_endToEnd_correct V hk id .cosine (1 / 4) (fun h ↦ nomatch h) faces rands tCos
      rTarget rOne, List.map_id]
    exact hCosPlain
  exact ⟨hk, he0, he1, htCos0, hRandDistinct, hEucEnc, hEucPlain, hCosEnc, hCosPlain⟩

end Papers.arxiv_2502_18514
