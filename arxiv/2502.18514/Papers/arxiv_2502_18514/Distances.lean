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

public import Papers.arxiv_2502_18514.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# CipherFace: Euclidean Distance, Cosine Distance, and Normalization Theory

Mathematical properties of the Euclidean distance, squared Euclidean distance, cosine distance,
`L²`-normalization, and min-max normalization analyzed in Section 5 of Sefik Serengil and Alper
Ozpinar, "CipherFace: A Fully Homomorphic Encryption-Driven Framework for Secure Cloud-Based
Facial Recognition" (`arXiv:2502.18514`, `main.tex:148-205`).

## Main results

* `euclideanDist_eq_sqrt_sum`: Equation (3) (`eq:euclidean`, `main.tex:152-155`).
* `squaredEuclideanDist_eq_dist_sq`, `squaredEuclideanDist_eq_inner_sub`: Equation (5)
  (`eq:euclidean_v2`, `main.tex:164-167`) and inner-product form (Algorithm 2, lines 236–237).
* `euclideanDist_lt_iff_squared_lt`: threshold equivalence `d(α, β) < τ ↔ d(α, β)² < τ²` for
  `0 ≤ τ` (`main.tex:162, 262`), plus sharpness witness `exists_neg_threshold_euclidean_mismatch`.
* `cosineDist_eq_one_sub_inner_normalize`: Equation (6) (`eq:cosine_updated`,
  `main.tex:173-186`) reducing cosine distance to `1 - ⟨α̂, β̂⟩`.
* `cosineDist_eq_one_sub_cos_angle`, `cosineDist_nonneg`, `cosineDist_le_two`,
  `cosineDist_eq_zero_iff_sameRay`, `squaredEuclideanDist_unitNormalize_eq_two_mul_cosineDist`:
  geometric properties on `EuclideanSpace ℝ (Fin n)`.
* `inner_unitNormalize_minMaxNormalize_mem_Icc`: non-negativity of dot products after min-max
  normalization (`main.tex:169`).
* `cosineDist_minMaxNormalize_of_zero`, `exists_minMaxNormalize_cosineDist_ne`,
  `exists_minMaxNormalize_reverses_cosineOrder`, `exists_asymmetric_minMax_self_dist_pos`,
  `exists_asymmetric_minMax_negative_inner`: invariance when `gMin = 0` and counterexamples when
  `gMin ≠ 0` or when min-max normalization is applied asymmetrically (Algorithm 1 vs. Algorithm 2).
-/

public section

namespace Papers.arxiv_2502_18514

/-! ### Euclidean Distance and Squared Euclidean Distance (`main.tex:152-167`) -/

/-- **Equation (3) (`eq:euclidean`, `main.tex:152-155`)**:
`d(α, β) = √(∑ i, (α i - β i) ^ 2)`. -/
theorem euclideanDist_eq_sqrt_sum {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    euclideanDist α β = √(∑ i : Fin n, (α i - β i) ^ 2) := by
  rw [euclideanDist_eq_dist, EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- Euclidean distance is nonnegative. -/
theorem euclideanDist_nonneg {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    0 ≤ euclideanDist α β := by
  rw [euclideanDist_eq_dist]
  exact dist_nonneg

/-- Euclidean distance is symmetric. -/
theorem euclideanDist_comm {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    euclideanDist α β = euclideanDist β α := by
  rw [euclideanDist_eq_dist, euclideanDist_eq_dist]
  exact dist_comm α β

/-- Euclidean distance from a vector to itself is zero. -/
@[simp]
theorem euclideanDist_self {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) :
    euclideanDist α α = 0 := by
  rw [euclideanDist_eq_dist]
  exact dist_self α

/-- Euclidean distance vanishes iff the two vectors coincide. -/
theorem euclideanDist_eq_zero {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    euclideanDist α β = 0 ↔ α = β := by
  rw [euclideanDist_eq_dist]
  exact dist_eq_zero

/-- Squared Euclidean distance is nonnegative. -/
theorem squaredEuclideanDist_nonneg {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    0 ≤ squaredEuclideanDist α β := by
  rw [squaredEuclideanDist_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Squared Euclidean distance is symmetric. -/
theorem squaredEuclideanDist_comm {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    squaredEuclideanDist α β = squaredEuclideanDist β α := by
  rw [squaredEuclideanDist_eq_sum, squaredEuclideanDist_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Squared Euclidean distance from a vector to itself is zero. -/
@[simp]
theorem squaredEuclideanDist_self {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) :
    squaredEuclideanDist α α = 0 := by
  rw [squaredEuclideanDist_eq_sum]
  simp

/-- **Equation (5) (`eq:euclidean_v2`, `main.tex:164-167`)**:
`squaredEuclideanDist α β = euclideanDist α β ^ 2`. -/
theorem squaredEuclideanDist_eq_dist_sq {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    squaredEuclideanDist α β = euclideanDist α β ^ 2 := by
  rw [euclideanDist_eq_sqrt_sum, squaredEuclideanDist_eq_sum,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]

/-- **Algorithm 2, lines 236–237 (`main.tex:236-237`)**:
Squared Euclidean distance equals the inner product `(α - β) · (α - β)`. -/
theorem squaredEuclideanDist_eq_inner_sub {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    squaredEuclideanDist α β = inner ℝ (α - β) (α - β) := by
  rw [squaredEuclideanDist_eq_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  ring

/-- **Euclidean threshold equivalence (`main.tex:162, 261-265`)**:
For any nonnegative threshold `0 ≤ τ`, comparing `d(α, β) < τ` is equivalent to comparing
`d(α, β)² < τ²`. -/
theorem euclideanDist_lt_iff_squared_lt {n : ℕ} (α β : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    euclideanDist α β < τ ↔ squaredEuclideanDist α β < τ ^ 2 := by
  rw [squaredEuclideanDist_eq_dist_sq]
  have hd : 0 ≤ euclideanDist α β := euclideanDist_nonneg α β
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Non-strict Euclidean threshold equivalence for any nonnegative threshold `0 ≤ τ`. -/
theorem euclideanDist_le_iff_squared_le {n : ℕ} (α β : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    euclideanDist α β ≤ τ ↔ squaredEuclideanDist α β ≤ τ ^ 2 := by
  rw [squaredEuclideanDist_eq_dist_sq]
  have hd : 0 ≤ euclideanDist α β := euclideanDist_nonneg α β
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Sharpness of the non-negativity guard `0 ≤ τ` in Algorithm 3 (`main.tex:262`):
for a negative threshold `τ = -1`, `squaredEuclideanDist α β < τ * τ` holds for identical
embeddings while `euclideanDist α β < τ` is false. -/
theorem exists_neg_threshold_euclidean_mismatch :
    ∃ (α β : EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      τ < 0 ∧ α ≠ 0 ∧ squaredEuclideanDist α β < τ * τ ∧ ¬ euclideanDist α β < τ := by
  let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨α, α, -1, by norm_num, ?_, ?_, ?_⟩
  · intro h
    have h0 : α 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [α] at h0
  · rw [squaredEuclideanDist_self]
    norm_num
  · rw [euclideanDist_self]
    norm_num

/-! ### Cosine Distance and `L²`-Normalization (`main.tex:157-160, 171-189`) -/

/-- **Equations (7)–(8) coordinatewise (`main.tex:178-186`)**:
`(unitNormalize α) i = α i / ‖α‖`. -/
theorem unitNormalize_apply {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    unitNormalize α i = α i / ‖α‖ := by
  rw [unitNormalize_eq_normalize, NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- Every nonzero vector has unit `L²`-norm after `unitNormalize`. -/
theorem norm_unitNormalize {n : ℕ} {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) :
    ‖unitNormalize α‖ = 1 := by
  rw [unitNormalize_eq_normalize, NormedSpace.norm_normalize_eq_one_iff]
  exact hα

/-- Cosine similarity equals the inner product of the `L²`-normalized vectors. -/
theorem cosineSimilarity_eq_inner_normalize {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    cosineSimilarity α β = inner ℝ (unitNormalize α) (unitNormalize β) := by
  rw [cosineSimilarity_eq, unitNormalize_eq_normalize, unitNormalize_eq_normalize,
    NormedSpace.normalize, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Equation (6) (`eq:cosine_updated`, `main.tex:173-186`)**:
`θ(α, β) = 1 - α̂ · β̂`, where `α̂ = α / ‖α‖` and `β̂ = β / ‖β‖`. -/
theorem cosineDist_eq_one_sub_inner_normalize {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    cosineDist α β = 1 - inner ℝ (unitNormalize α) (unitNormalize β) := by
  rw [cosineDist_eq_one_sub_cosineSimilarity, cosineSimilarity_eq_inner_normalize]

/-- **Cosine threshold equivalence (`main.tex:171-188, 239, 267`)**:
Comparing `θ(α, β) < τ` is equivalent to comparing `1 - ⟨α̂, β̂⟩ < τ`. -/
theorem cosineDist_lt_iff_one_sub_inner_lt {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    cosineDist α β < τ ↔ 1 - inner ℝ (unitNormalize α) (unitNormalize β) < τ := by
  rw [cosineDist_eq_one_sub_inner_normalize]

/-- Cosine distance equals `1 - cos(∠ α β)` for nonzero vectors (`InnerProductGeometry.angle`). -/
theorem cosineDist_eq_one_sub_cos_angle {n : ℕ} {α β : EuclideanSpace ℝ (Fin n)}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    cosineDist α β = 1 - Real.cos (InnerProductGeometry.angle α β) := by
  rw [cosineDist_eq_one_sub_cosineSimilarity, cosineSimilarity_eq]
  congr 1
  have hmul : ‖α‖ * ‖β‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hα) (norm_ne_zero_iff.mpr hβ)
  rw [div_eq_iff hmul, InnerProductGeometry.cos_angle_mul_norm_mul_norm]

/-- Cosine distance is symmetric. -/
theorem cosineDist_comm {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) :
    cosineDist α β = cosineDist β α := by
  rw [cosineDist_eq_one_sub_cosineSimilarity, cosineDist_eq_one_sub_cosineSimilarity,
    cosineSimilarity_eq, cosineSimilarity_eq, real_inner_comm, mul_comm]

/-- Cosine distance of a nonzero vector to itself is zero. -/
theorem cosineDist_self {n : ℕ} {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) :
    cosineDist α α = 0 := by
  rw [cosineDist_eq_one_sub_inner_normalize, real_inner_self_eq_norm_sq,
    norm_unitNormalize hα]
  norm_num

/-- Cosine distance of nonzero vectors is nonnegative (via Cauchy–Schwarz). -/
theorem cosineDist_nonneg {n : ℕ} {α β : EuclideanSpace ℝ (Fin n)}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    0 ≤ cosineDist α β := by
  rw [cosineDist_eq_one_sub_cos_angle hα hβ]
  linarith [Real.cos_le_one (InnerProductGeometry.angle α β)]

/-- Cosine distance of nonzero vectors is at most `2`. -/
theorem cosineDist_le_two {n : ℕ} {α β : EuclideanSpace ℝ (Fin n)}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    cosineDist α β ≤ 2 := by
  rw [cosineDist_eq_one_sub_cos_angle hα hβ]
  linarith [Real.neg_one_le_cos (InnerProductGeometry.angle α β)]

/-- Cosine distance is invariant under positive scalar multiplication on the left. -/
theorem cosineDist_smul_left {n : ℕ} {c : ℝ} (hc : 0 < c) (α β : EuclideanSpace ℝ (Fin n)) :
    cosineDist (c • α) β = cosineDist α β := by
  rw [cosineDist_eq_one_sub_inner_normalize, cosineDist_eq_one_sub_inner_normalize,
    unitNormalize_eq_normalize, unitNormalize_eq_normalize,
    NormedSpace.normalize_smul_of_pos hc, ← unitNormalize_eq_normalize]

/-- Cosine distance is invariant under positive scalar multiplication on the right. -/
theorem cosineDist_smul_right {n : ℕ} {c : ℝ} (hc : 0 < c) (α β : EuclideanSpace ℝ (Fin n)) :
    cosineDist α (c • β) = cosineDist α β := by
  rw [cosineDist_comm, cosineDist_smul_left hc, cosineDist_comm]

/-- On the unit sphere, squared Euclidean distance equals twice the cosine distance:
`d(α̂, β̂)² = 2 · θ(α, β)` for nonzero `α, β`. -/
theorem squaredEuclideanDist_unitNormalize_eq_two_mul_cosineDist {n : ℕ}
    {α β : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) (hβ : β ≠ 0) :
    squaredEuclideanDist (unitNormalize α) (unitNormalize β) = 2 * cosineDist α β := by
  rw [squaredEuclideanDist_eq_inner_sub, cosineDist_eq_one_sub_inner_normalize,
    real_inner_sub_sub_self, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_unitNormalize hα, norm_unitNormalize hβ]
  ring

/-- Cosine distance between nonzero vectors vanishes iff they have identical unit normalizations. -/
theorem cosineDist_eq_zero_iff_unitNormalize_eq {n : ℕ} {α β : EuclideanSpace ℝ (Fin n)}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    cosineDist α β = 0 ↔ unitNormalize α = unitNormalize β := by
  have hsq := squaredEuclideanDist_unitNormalize_eq_two_mul_cosineDist hα hβ
  rw [squaredEuclideanDist_eq_dist_sq] at hsq
  constructor
  · intro h
    have h0 : euclideanDist (unitNormalize α) (unitNormalize β) ^ 2 = 0 := by linarith
    have hd : euclideanDist (unitNormalize α) (unitNormalize β) = 0 := sq_eq_zero_iff.mp h0
    exact (euclideanDist_eq_zero _ _).mp hd
  · intro h
    rw [h, euclideanDist_self] at hsq
    linarith

/-- Cosine distance between nonzero vectors vanishes iff they lie on the same ray. -/
theorem cosineDist_eq_zero_iff_sameRay {n : ℕ} {α β : EuclideanSpace ℝ (Fin n)}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    cosineDist α β = 0 ↔ SameRay ℝ α β := by
  rw [cosineDist_eq_zero_iff_unitNormalize_eq hα hβ, unitNormalize_eq_normalize,
    unitNormalize_eq_normalize, NormedSpace.sameRay_iff_normalize_eq_of_ne hα hβ]

/-! ### Min-Max Normalization, Positivity, and Formalization-Note Counterexamples -/

/-- If `gMin < gMax` and every coordinate of `α` lies in `[gMin, gMax]`, then every coordinate of
`minMaxNormalize gMin gMax α` lies in `[0, 1]` (`main.tex:169, 202`). -/
theorem minMaxNormalize_mem_Icc {n : ℕ} {gMin gMax : ℝ} (hRange : gMin < gMax)
    {α : EuclideanSpace ℝ (Fin n)} (hα : ∀ i : Fin n, α i ∈ Set.Icc gMin gMax) :
    ∀ i : Fin n, minMaxNormalize gMin gMax α i ∈ Set.Icc 0 1 := by
  intro i
  have hden : 0 < gMax - gMin := sub_pos.mpr hRange
  obtain ⟨hlo, hhi⟩ := hα i
  rw [minMaxNormalize_apply]
  refine ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le, ?_⟩
  rw [div_le_one hden]
  linarith

/-- The inner product of two coordinatewise nonnegative vectors is nonnegative. -/
theorem inner_nonneg_of_coord_nonneg {n : ℕ} {α β : EuclideanSpace ℝ (Fin n)}
    (hα : ∀ i : Fin n, 0 ≤ α i) (hβ : ∀ i : Fin n, 0 ≤ β i) :
    0 ≤ inner ℝ α β := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_nonneg (hβ i) (hα i)

/-- `unitNormalize` preserves coordinatewise non-negativity. -/
theorem unitNormalize_coord_nonneg {n : ℕ} {α : EuclideanSpace ℝ (Fin n)}
    (hα : ∀ i : Fin n, 0 ≤ α i) :
    ∀ i : Fin n, 0 ≤ unitNormalize α i := by
  intro i
  rw [unitNormalize_apply]
  exact div_nonneg (hα i) (norm_nonneg α)

/-- **Positivity guarantee of min-max normalization (`main.tex:169`)**:
When `gMin < gMax` and all coordinates of `α, β` lie in `[gMin, gMax]`, the inner product of
the `L²`-normalized min-max-normalized vectors lies in `[0, 1]`, avoiding negative dot products. -/
theorem inner_unitNormalize_minMaxNormalize_mem_Icc {n : ℕ} {gMin gMax : ℝ} (hRange : gMin < gMax)
    {α β : EuclideanSpace ℝ (Fin n)}
    (hα : ∀ i : Fin n, α i ∈ Set.Icc gMin gMax)
    (hβ : ∀ i : Fin n, β i ∈ Set.Icc gMin gMax) :
    inner ℝ (unitNormalize (minMaxNormalize gMin gMax α))
      (unitNormalize (minMaxNormalize gMin gMax β)) ∈ Set.Icc 0 1 := by
  set α' := minMaxNormalize gMin gMax α
  set β' := minMaxNormalize gMin gMax β
  have hα' : ∀ i, 0 ≤ unitNormalize α' i :=
    unitNormalize_coord_nonneg fun i ↦ (minMaxNormalize_mem_Icc hRange hα i).1
  have hβ' : ∀ i, 0 ≤ unitNormalize β' i :=
    unitNormalize_coord_nonneg fun i ↦ (minMaxNormalize_mem_Icc hRange hβ i).1
  refine ⟨inner_nonneg_of_coord_nonneg hα' hβ', ?_⟩
  have hcs : inner ℝ (unitNormalize α') (unitNormalize β') ≤
      ‖unitNormalize α'‖ * ‖unitNormalize β'‖ := real_inner_le_norm _ _
  have hna : ‖unitNormalize α'‖ ≤ 1 := by
    by_cases h0 : α' = 0
    · rw [h0, unitNormalize_eq_normalize, NormedSpace.normalize_zero_eq_zero, norm_zero]
      norm_num
    · rw [norm_unitNormalize h0]
  have hnb : ‖unitNormalize β'‖ ≤ 1 := by
    by_cases h0 : β' = 0
    · rw [h0, unitNormalize_eq_normalize, NormedSpace.normalize_zero_eq_zero, norm_zero]
      norm_num
    · rw [norm_unitNormalize h0]
  nlinarith [norm_nonneg (unitNormalize α'), norm_nonneg (unitNormalize β')]

/-- Consequently, cosine distance between min-max-normalized embeddings in `[gMin, gMax]`
lies in `[0, 1]`. -/
theorem cosineDist_minMaxNormalize_mem_Icc {n : ℕ} {gMin gMax : ℝ} (hRange : gMin < gMax)
    {α β : EuclideanSpace ℝ (Fin n)}
    (hα : ∀ i : Fin n, α i ∈ Set.Icc gMin gMax)
    (hβ : ∀ i : Fin n, β i ∈ Set.Icc gMin gMax) :
    cosineDist (minMaxNormalize gMin gMax α) (minMaxNormalize gMin gMax β) ∈ Set.Icc 0 1 := by
  rw [cosineDist_eq_one_sub_inner_normalize]
  obtain ⟨h0, h1⟩ := inner_unitNormalize_minMaxNormalize_mem_Icc hRange hα hβ
  exact ⟨by linarith, by linarith⟩

/-- When `gMin = 0` and `0 < gMax`, min-max normalization is pure positive scaling and therefore
preserves cosine distance exactly. -/
theorem cosineDist_minMaxNormalize_of_zero {n : ℕ} {gMax : ℝ} (hgMax : 0 < gMax)
    (α β : EuclideanSpace ℝ (Fin n)) :
    cosineDist (minMaxNormalize 0 gMax α) (minMaxNormalize 0 gMax β) = cosineDist α β := by
  have hscale : ∀ v : EuclideanSpace ℝ (Fin n), minMaxNormalize 0 gMax v = gMax⁻¹ • v := by
    intro v
    ext i
    simp [minMaxNormalize_apply, div_eq_inv_mul]
  rw [hscale α, hscale β, cosineDist_smul_left (inv_pos.mpr hgMax),
    cosineDist_smul_right (inv_pos.mpr hgMax)]

/-- **Formalization note counterexample (`main.tex:169, 202`)**:
When `gMin ≠ 0`, min-max normalization shifts coordinates affinely and does **not** preserve
cosine distance, even when applied identically to both vectors and all coordinates lie in
`[gMin, gMax]`. For `gMin = -1, gMax = 1`, `α = (1, 0)`, `β = (0, 1)`, the original cosine
distance is `1` whereas the min-max-normalized cosine distance is `1 / 5`. -/
theorem exists_minMaxNormalize_cosineDist_ne :
    ∃ (α β : EuclideanSpace ℝ (Fin 2)),
      α ≠ 0 ∧ β ≠ 0 ∧
      (∀ i, α i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ i, β i ∈ Set.Icc (-1 : ℝ) 1) ∧
      minMaxNormalize (-1) 1 α ≠ 0 ∧ minMaxNormalize (-1) 1 β ≠ 0 ∧
      cosineDist α β = 1 ∧
      cosineDist (minMaxNormalize (-1) 1 α) (minMaxNormalize (-1) 1 β) = 1 / 5 ∧
      cosineDist (minMaxNormalize (-1) 1 α) (minMaxNormalize (-1) 1 β) ≠ cosineDist α β := by
  let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hα0 : α ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [α] at this
  have hβ0 : β ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [β] at this
  have hαIcc : ∀ i, α i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [α]
  have hβIcc : ∀ i, β i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [β]
  have hmα0 : minMaxNormalize (-1) 1 α ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [minMaxNormalize_apply, α] at this
  have hmβ0 : minMaxNormalize (-1) 1 β ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [minMaxNormalize_apply, β] at this
  have hOrig : cosineDist α β = 1 := by
    rw [cosineDist_eq_one_sub_cosineSimilarity, cosineSimilarity_eq, PiLp.inner_apply]
    simp [Fin.sum_univ_two, α, β]
  have hNormA : ‖minMaxNormalize (-1) 1 α‖ = √(5 / 4 : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, minMaxNormalize_apply, α, Real.norm_eq_abs, sq_abs]
    norm_num
  have hNormB : ‖minMaxNormalize (-1) 1 β‖ = √(5 / 4 : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, minMaxNormalize_apply, β, Real.norm_eq_abs, sq_abs]
    norm_num
  have hInner : inner ℝ (minMaxNormalize (-1) 1 α) (minMaxNormalize (-1) 1 β) = 1 := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, minMaxNormalize_apply, α, β]
    norm_num
  have hAfter : cosineDist (minMaxNormalize (-1) 1 α) (minMaxNormalize (-1) 1 β) = 1 / 5 := by
    rw [cosineDist_eq_one_sub_cosineSimilarity, cosineSimilarity_eq, hInner, hNormA, hNormB,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨α, β, hα0, hβ0, hαIcc, hβIcc, hmα0, hmβ0, hOrig, hAfter, ?_⟩
  rw [hOrig, hAfter]
  norm_num

/-- **Formalization note counterexample (cosine ranking reversal under min-max normalization)**:
When `gMin = -1, gMax = 1`, min-max normalization can strictly reverse the ordering of cosine
distances among embeddings in `[-1, 1]²`: for `α = (1, 0)`, `β₁ = (0, 1)`, `β₂ = (-1/2, -1/2)`,
we have `θ(α, β₁) < θ(α, β₂)`, yet `θ(α̃, β̃₂) < θ(α̃, β̃₁)`. -/
theorem exists_minMaxNormalize_reverses_cosineOrder :
    ∃ (α β₁ β₂ : EuclideanSpace ℝ (Fin 2)),
      α ≠ 0 ∧ β₁ ≠ 0 ∧ β₂ ≠ 0 ∧
      (∀ i, α i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ i, β₁ i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ i, β₂ i ∈ Set.Icc (-1 : ℝ) 1) ∧
      cosineDist α β₁ < cosineDist α β₂ ∧
      cosineDist (minMaxNormalize (-1) 1 α) (minMaxNormalize (-1) 1 β₂) <
        cosineDist (minMaxNormalize (-1) 1 α) (minMaxNormalize (-1) 1 β₁) := by
  let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let β₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let β₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -1 / 2]
  have hα0 : α ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [α] at this
  have hβ₁0 : β₁ ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [β₁] at this
  have hβ₂0 : β₂ ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [β₂] at this
  have hαIcc : ∀ i, α i ∈ Set.Icc (-1 : ℝ) 1 := by intro i; fin_cases i <;> simp [α]
  have hβ₁Icc : ∀ i, β₁ i ∈ Set.Icc (-1 : ℝ) 1 := by intro i; fin_cases i <;> simp [β₁]
  have hβ₂Icc : ∀ i, β₂ i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; fin_cases i <;> (simp [β₂]; norm_num)
  have hOrig1 : cosineDist α β₁ = 1 := by
    rw [cosineDist_eq_one_sub_cosineSimilarity, cosineSimilarity_eq, PiLp.inner_apply]
    simp [Fin.sum_univ_two, α, β₁]
  have hOrig2_gt : 1 < cosineDist α β₂ := by
    rw [cosineDist_eq_one_sub_cosineSimilarity, cosineSimilarity_eq]
    have hinner : inner ℝ α β₂ = -1 / 2 := by
      rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, α, β₂]
      norm_num
    have hpos : 0 < ‖α‖ * ‖β₂‖ :=
      mul_pos (norm_pos_iff.mpr hα0) (norm_pos_iff.mpr hβ₂0)
    have hneg : inner ℝ α β₂ / (‖α‖ * ‖β₂‖) < 0 := by
      rw [hinner]
      exact div_neg_of_neg_of_pos (by norm_num) hpos
    linarith
  have hNormA : ‖minMaxNormalize (-1) 1 α‖ = √(5 / 4 : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, minMaxNormalize_apply, α, Real.norm_eq_abs, sq_abs]
    norm_num
  have hNormB1 : ‖minMaxNormalize (-1) 1 β₁‖ = √(5 / 4 : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, minMaxNormalize_apply, β₁, Real.norm_eq_abs, sq_abs]
    norm_num
  have hNormB2 : ‖minMaxNormalize (-1) 1 β₂‖ = √(1 / 8 : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, minMaxNormalize_apply, β₂, Real.norm_eq_abs, sq_abs]
    norm_num
  have hIn1 : inner ℝ (minMaxNormalize (-1) 1 α) (minMaxNormalize (-1) 1 β₁) = 1 := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, minMaxNormalize_apply, α, β₁]
    norm_num
  have hIn2 : inner ℝ (minMaxNormalize (-1) 1 α) (minMaxNormalize (-1) 1 β₂) = 3 / 8 := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, minMaxNormalize_apply, α, β₂]
    norm_num
  have hAfter1 : cosineDist (minMaxNormalize (-1) 1 α) (minMaxNormalize (-1) 1 β₁) = 1 / 5 := by
    rw [cosineDist_eq_one_sub_cosineSimilarity, cosineSimilarity_eq, hIn1, hNormA, hNormB1,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hAfter2 : cosineDist (minMaxNormalize (-1) 1 α) (minMaxNormalize (-1) 1 β₂) < 1 / 5 := by
    rw [cosineDist_eq_one_sub_cosineSimilarity, cosineSimilarity_eq, hIn2, hNormA, hNormB2]
    have hmul : √(5 / 4 : ℝ) * √(1 / 8 : ℝ) = √(5 / 32 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [hmul]
    have hsqrt_pos : 0 < √(5 / 32 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_lt : √(5 / 32 : ℝ) < 15 / 32 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hfrac : (4 : ℝ) / 5 < (3 / 8 : ℝ) / √(5 / 32 : ℝ) := by
      rw [lt_div_iff₀ hsqrt_pos]
      linarith
    linarith
  refine ⟨α, β₁, β₂, hα0, hβ₁0, hβ₂0, hαIcc, hβ₁Icc, hβ₂Icc, ?_, ?_⟩
  · linarith
  · linarith

/-- **Formalization note counterexample (Algorithm 1 vs. Algorithm 2 asymmetry on self-match,
`main.tex:201-205` vs. `main.tex:224-227`)**:
Applying min-max + `L²` normalization to a database embedding `α` while applying only `L²`
normalization to the identical target embedding `α` produces computed distance `1 ≠ 0` for
`α = (-1, 0)` with `gMin = -1, gMax = 1`. -/
theorem exists_asymmetric_minMax_self_dist_pos :
    ∃ (α : EuclideanSpace ℝ (Fin 2)),
      α ≠ 0 ∧ (∀ i, α i ∈ Set.Icc (-1 : ℝ) 1) ∧
      minMaxNormalize (-1) 1 α ≠ 0 ∧
      cosineDist α α = 0 ∧
      1 - inner ℝ (unitNormalize (minMaxNormalize (-1) 1 α)) (unitNormalize α) = 1 := by
  let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hα0 : α ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [α] at this
  have hαIcc : ∀ i, α i ∈ Set.Icc (-1 : ℝ) 1 := by intro i; fin_cases i <;> simp [α]
  have hm0 : minMaxNormalize (-1) 1 α ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [minMaxNormalize_apply, α] at this
  have hinner : inner ℝ (unitNormalize (minMaxNormalize (-1) 1 α)) (unitNormalize α) = 0 := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, unitNormalize_apply,
      minMaxNormalize_apply, α]
    norm_num
  refine ⟨α, hα0, hαIcc, hm0, cosineDist_self hα0, ?_⟩
  rw [hinner]
  norm_num

/-- **Formalization note counterexample (negative encrypted inner product under Algorithm 1/2
asymmetry)**:
Because Algorithm 2 (`main.tex:224-227`) omits min-max normalization on the target embedding,
the encrypted dot product `⟨unitNormalize (minMaxNormalize (-1) 1 α), unitNormalize β⟩` can
still be strictly negative even when all coordinates of `α, β` lie in `[-1, 1]`. -/
theorem exists_asymmetric_minMax_negative_inner :
    ∃ (α β : EuclideanSpace ℝ (Fin 2)),
      α ≠ 0 ∧ β ≠ 0 ∧
      (∀ i, α i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ i, β i ∈ Set.Icc (-1 : ℝ) 1) ∧
      inner ℝ (unitNormalize (minMaxNormalize (-1) 1 α)) (unitNormalize β) < 0 := by
  let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hα0 : α ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [α] at this
  have hβ0 : β ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [β] at this
  have hαIcc : ∀ i, α i ∈ Set.Icc (-1 : ℝ) 1 := by intro i; fin_cases i <;> simp [α]
  have hβIcc : ∀ i, β i ∈ Set.Icc (-1 : ℝ) 1 := by intro i; fin_cases i <;> simp [β]
  have hNormA : 0 < ‖minMaxNormalize (-1) 1 α‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [minMaxNormalize_apply, α] at this
  have hNormB : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
  refine ⟨α, β, hα0, hβ0, hαIcc, hβIcc, ?_⟩
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, unitNormalize_apply,
    minMaxNormalize_apply, α, β, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h1 : -1 / ‖β‖ < 0 := div_neg_of_neg_of_pos (by norm_num) hNormB
  have h2 : 0 < (1 - -1) / (1 - -1) / ‖minMaxNormalize (-1) 1 α‖ :=
    div_pos (by norm_num) hNormA
  have hneg : (-1 / ‖β‖) * ((1 - -1) / (1 - -1) / ‖minMaxNormalize (-1) 1 α‖) < 0 :=
    mul_neg_of_neg_of_pos h1 h2
  have hzero : (0 : ℝ) / ‖β‖ * ((0 - -1) / (1 - -1) / ‖minMaxNormalize (-1) 1 α‖) = 0 := by
    rw [zero_div, zero_mul]
  simpa only [α, β, hzero, add_zero] using hneg

end Papers.arxiv_2502_18514
