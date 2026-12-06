module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzhao Liang, Sizhe Xu, Chenggang Xie,
   Jingru Chen, Feiyang Ren, Shu Yang, and Takahiro Yabe, "Abstain Mask Retain Core: Time Series
   Prediction by Adaptive Masking Loss with Representation Consistency", arXiv:2510.19980 (v1),
   https://arxiv.org/abs/2510.19980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Embedding Similarity Penalty (ESP) and Feature Normalization (`arXiv:2510.19980v1`)

Lean 4 formalization of min-max feature normalization and the Embedding-Similarity Penalty (ESP)
from Liang, Xu, Xie, Chen, Ren, Yang, and Yabe, *Abstain Mask Retain Core: Time Series Prediction by
Adaptive Masking Loss with Representation Consistency* (`arXiv:2510.19980v1`,
`neurips_2025.tex`).

## Main declarations

* `Optimization.minMaxNormalize`, `Optimization.minMaxNormalize_mem_Icc`,
  `Optimization.exists_minMaxNormalize_eq_zero`, `Optimization.exists_minMaxNormalize_eq_one`,
  `Optimization.minMaxNormalize_affine`: min-max feature normalization to `[0, 1]`, attainment of
  boundary extrema on non-constant vectors, and invariance under positive affine rescalings.
* `Optimization.normSqFrobPairDist`, `Optimization.normSqFrobPairDist_nonneg`,
  `Optimization.normSqFrobPairDist_self`, `Optimization.normSqFrobPairDist_symm`,
  `Optimization.normSqFrobPairDist_eq_zero_iff`, `Optimization.normSqFrobPairDist_smul`,
  `Optimization.sum_normSqFrobPairDist_eq_sum_sub_mean`,
  `Optimization.normSqFrobPairDist_orthogonal_invariant`: normalized pairwise squared Frobenius
  distances on batches of real matrices, batch dispersion variance identity, and invariance under
  left and right orthogonal transformations.
* `Optimization.relu`, `Optimization.relu_nonneg`, `Optimization.relu_add_relu_neg`,
  `Optimization.pairwiseConsistencyPenalty`, `Optimization.pairwiseConsistencyPenalty_eq_abs`,
  `Optimization.pairwiseConsistencyPenalty_nonneg`, `Optimization.pairwiseConsistencyPenalty_self`,
  `Optimization.pairwiseConsistencyPenalty_symm`,
  `Optimization.pairwiseConsistencyPenalty_eq_zero_iff`,
  `Optimization.sq_abs_sqrt_sub_sqrt_le_pairwiseConsistencyPenalty`: rectified linear unit,
  element-wise pairwise consistency penalty `P_{ij}`, and metric square-root deviation bound.
* `Optimization.espLoss`, `Optimization.algEspPairDist`, `Optimization.algEspLoss`,
  `Optimization.algEspPairDist_eq_normSqFrobPairDist`, `Optimization.espLoss_eq_algEspLoss`,
  `Optimization.espLoss_eq_two_div_sq_sum_lt`, `Optimization.espLoss_nonneg`,
  `Optimization.espLoss_eq_zero_iff`, `Optimization.espLoss_of_const_embeddings`,
  `Optimization.espLoss_pos_of_collapse`, `Optimization.normSqFrobPairDist_le_add_sq_mul_espLoss`,
  `Optimization.eq_iff_of_espLoss_eq_zero`,
  `Optimization.abs_mean_normSqFrobPairDist_sub_le_espLoss`,
  `Optimization.espLoss_orthogonal_invariant`,
  `Optimization.exists_espLoss_collapse_vs_aligned_witness`: Embedding-Similarity Penalty loss,
  verification of the upper-triangular symmetric fill algorithm, upper-triangular sum reduction,
  anti-collapse and semantic-consistency theorems, orthogonal invariance, and concrete witness.

## Source correspondence

* Section 3.2 (line 302): `Optimization.minMaxNormalize`,
  `Optimization.minMaxNormalize_mem_Icc`, `Optimization.exists_minMaxNormalize_eq_zero`,
  `Optimization.exists_minMaxNormalize_eq_one`, `Optimization.minMaxNormalize_affine`.
* Section 4.2 (lines 411–421): `Optimization.normSqFrobPairDist` and its API,
  `Optimization.sum_normSqFrobPairDist_eq_sum_sub_mean`,
  `Optimization.normSqFrobPairDist_orthogonal_invariant`.
* Section 4.2 (lines 427–435): `Optimization.relu`,
  `Optimization.pairwiseConsistencyPenalty`,
  `Optimization.sq_abs_sqrt_sub_sqrt_le_pairwiseConsistencyPenalty`.
* Section 4.2, Equation (13) (lines 436–444) and Appendix C.1
  (Algorithm 1, lines 793–831): `Optimization.espLoss`, `Optimization.algEspPairDist`,
  `Optimization.algEspLoss`, `Optimization.espLoss_eq_algEspLoss`,
  `Optimization.espLoss_eq_two_div_sq_sum_lt`, `Optimization.espLoss_of_const_embeddings`,
  `Optimization.espLoss_pos_of_collapse`, `Optimization.normSqFrobPairDist_le_add_sq_mul_espLoss`,
  `Optimization.eq_iff_of_espLoss_eq_zero`,
  `Optimization.abs_mean_normSqFrobPairDist_sub_le_espLoss`,
  `Optimization.espLoss_orthogonal_invariant`,
  `Optimization.exists_espLoss_collapse_vs_aligned_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_19980.Optimization

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Min-max feature normalization -/

/-- Min-max normalization of a finite real feature vector `v : Fin n → ℝ` (`0 < n`) into
`[0, 1]`, mapping `v i` to `(v i - min v) / (max v - min v)` when `min v < max v` and explicitly
returning `0` when `v` is constant (`max v ≤ min v`). -/
def minMaxNormalize {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  let s := Finset.univ.image v
  let hs : s.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v
  let lo := s.min' hs
  let hi := s.max' hs
  if hi ≤ lo then 0 else (v i - lo) / (hi - lo)

/-- Definitional equation for `minMaxNormalize`. -/
theorem minMaxNormalize_def {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (i : Fin n) :
    minMaxNormalize hn v i =
      let s := Finset.univ.image v
      let hs : s.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v
      let lo := s.min' hs
      let hi := s.max' hs
      if hi ≤ lo then 0 else (v i - lo) / (hi - lo) := by
  unfold minMaxNormalize
  rfl

private lemma min_lt_max_of_exists_lt {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (h : ∃ i j, v i < v j) :
    (Finset.univ.image v).min' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v) <
      (Finset.univ.image v).max' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v) := by
  rcases h with ⟨i₀, j₀, hij⟩
  exact lt_of_le_of_lt
    (Finset.min'_le _ (v i₀) (Finset.mem_image_of_mem v (Finset.mem_univ i₀)))
    (lt_of_lt_of_le hij
      (Finset.le_max' _ (v j₀) (Finset.mem_image_of_mem v (Finset.mem_univ j₀))))

/-- On any non-constant vector (`∃ i j, v i < v j`), `minMaxNormalize` evaluates directly to
`(v i - min v) / (max v - min v)`. -/
theorem minMaxNormalize_eq_div_of_exists_lt {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (h : ∃ i j, v i < v j) (i : Fin n) :
    minMaxNormalize hn v i =
      (v i - (Finset.univ.image v).min' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v)) /
        ((Finset.univ.image v).max' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v) -
          (Finset.univ.image v).min' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v)) := by
  rw [minMaxNormalize_def]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd (min_lt_max_of_exists_lt hn v h) (not_lt.mpr hle)

/-- Every entry produced by `minMaxNormalize` lies in `[0, 1]`, including when `v` is constant. -/
theorem minMaxNormalize_mem_Icc {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (i : Fin n) :
    minMaxNormalize hn v i ∈ Set.Icc 0 1 := by
  rw [minMaxNormalize_def]
  set s := Finset.univ.image v
  set hs : s.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v
  dsimp only
  split_ifs with hle
  · exact ⟨le_rfl, zero_le_one⟩
  · have hmem : v i ∈ s := Finset.mem_image_of_mem v (Finset.mem_univ i)
    have hmin : s.min' hs ≤ v i := Finset.min'_le s (v i) hmem
    have hmax : v i ≤ s.max' hs := Finset.le_max' s (v i) hmem
    have hden : 0 < s.max' hs - s.min' hs := sub_pos.mpr (lt_of_not_ge hle)
    exact ⟨div_nonneg (sub_nonneg.mpr hmin) hden.le,
      div_le_one_of_le₀ (sub_le_sub_right hmax _) hden.le⟩

/-- When `v` attains strictly distinct values, `minMaxNormalize` attains `0` at a minimum
coordinate. -/
theorem exists_minMaxNormalize_eq_zero {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (h : ∃ i j, v i < v j) : ∃ i, minMaxNormalize hn v i = 0 := by
  set s := Finset.univ.image v
  set hs : s.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v
  have hne : s.max' hs - s.min' hs ≠ 0 := sub_ne_zero.mpr (min_lt_max_of_exists_lt hn v h).ne'
  rcases Finset.mem_image.mp (Finset.min'_mem s hs) with ⟨i, _, hi⟩
  refine ⟨i, ?_⟩
  rw [minMaxNormalize_eq_div_of_exists_lt hn v h, hi, eq_comm, eq_div_iff hne, zero_mul, sub_self]

/-- When `v` attains strictly distinct values, `minMaxNormalize` attains `1` at a maximum
coordinate. -/
theorem exists_minMaxNormalize_eq_one {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (h : ∃ i j, v i < v j) : ∃ i, minMaxNormalize hn v i = 1 := by
  set s := Finset.univ.image v
  set hs : s.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v
  have hne : s.max' hs - s.min' hs ≠ 0 := sub_ne_zero.mpr (min_lt_max_of_exists_lt hn v h).ne'
  rcases Finset.mem_image.mp (Finset.max'_mem s hs) with ⟨i, _, hi⟩
  refine ⟨i, ?_⟩
  rw [minMaxNormalize_eq_div_of_exists_lt hn v h, hi, div_self hne]

/-- `minMaxNormalize` is invariant under strictly positive affine rescalings
`k ↦ a * v k + b` (`0 < a`). -/
theorem minMaxNormalize_affine {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) {a b : ℝ} (ha : 0 < a)
    (i : Fin n) :
    minMaxNormalize hn (fun k ↦ a * v k + b) i = minMaxNormalize hn v i := by
  rw [minMaxNormalize_def, minMaxNormalize_def]
  set s := Finset.univ.image v
  set hs : s.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image v
  let f : ℝ → ℝ := fun x ↦ a * x + b
  have hf : Monotone f := fun x y hxy ↦ add_le_add_left (mul_le_mul_of_nonneg_left hxy ha.le) b
  have himg : Finset.univ.image (fun k ↦ a * v k + b) = s.image f := by
    ext
    simp [s, f]
  have hmin :
      (Finset.univ.image (fun k ↦ a * v k + b)).min'
          ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image _) =
        f (s.min' hs) := by
    simp only [himg]
    exact (hf.map_finset_min' hs).symm
  have hmax :
      (Finset.univ.image (fun k ↦ a * v k + b)).max'
          ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image _) =
        f (s.max' hs) := by
    simp only [himg]
    exact (hf.map_finset_max' hs).symm
  dsimp only
  rw [hmin, hmax]
  split_ifs with h1 h2 h2
  · rfl
  · have hlt : s.min' hs < s.max' hs := lt_of_not_ge h2
    have hlt' : f (s.min' hs) < f (s.max' hs) := by
      dsimp [f]
      nlinarith
    exact absurd h1 (not_le.mpr hlt')
  · exact absurd (hf h2) h1
  · have hnum : a * v i + b - f (s.min' hs) = a * (v i - s.min' hs) := by dsimp [f]; ring
    have hden : f (s.max' hs) - f (s.min' hs) = a * (s.max' hs - s.min' hs) := by dsimp [f]; ring
    rw [hnum, hden, mul_div_mul_left _ _ ha.ne']

/-! ### Normalized pairwise squared Frobenius distances -/

/-- Normalized pairwise squared Frobenius distance
`(1 / (R * C)) * ‖M i - M j‖ ^ 2` between two `R × C` real matrices in a batch. -/
def normSqFrobPairDist {n R C : ℕ}
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i j : Fin n) : ℝ :=
  (1 / ((R * C : ℕ) : ℝ)) * ‖M i - M j‖ ^ 2

/-- Definitional equation for `normSqFrobPairDist`. -/
theorem normSqFrobPairDist_def {n R C : ℕ}
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i j : Fin n) :
    normSqFrobPairDist M i j = (1 / ((R * C : ℕ) : ℝ)) * ‖M i - M j‖ ^ 2 := by
  unfold normSqFrobPairDist
  rfl

/-- Normalized pairwise squared Frobenius distance is non-negative. -/
theorem normSqFrobPairDist_nonneg {n R C : ℕ}
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i j : Fin n) :
    0 ≤ normSqFrobPairDist M i j := by
  rw [normSqFrobPairDist_def]
  positivity

@[simp, grind =]
theorem normSqFrobPairDist_self {n R C : ℕ}
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i : Fin n) :
    normSqFrobPairDist M i i = 0 := by
  simp [normSqFrobPairDist_def]

/-- Normalized pairwise squared Frobenius distance is symmetric in the sample indices. -/
theorem normSqFrobPairDist_symm {n R C : ℕ}
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i j : Fin n) :
    normSqFrobPairDist M i j = normSqFrobPairDist M j i := by
  rw [normSqFrobPairDist_def, normSqFrobPairDist_def, norm_sub_rev]

/-- For positive matrix dimensions `0 < R` and `0 < C`, `normSqFrobPairDist M i j = 0` if and
only if `M i = M j`. -/
theorem normSqFrobPairDist_eq_zero_iff {n R C : ℕ} (hR : 0 < R) (hC : 0 < C)
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i j : Fin n) :
    normSqFrobPairDist M i j = 0 ↔ M i = M j := by
  have hpos : (0 : ℝ) < ((R * C : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hR hC)
  rw [normSqFrobPairDist_def, mul_eq_zero, one_div, inv_eq_zero, or_iff_right hpos.ne',
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

@[simp]
theorem normSqFrobPairDist_smul {n R C : ℕ} (c : ℝ)
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i j : Fin n) :
    normSqFrobPairDist (fun k ↦ c • M k) i j = c ^ 2 * normSqFrobPairDist M i j := by
  rw [normSqFrobPairDist_def, normSqFrobPairDist_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- Exact batch dispersion identity: for `0 < n`, the average normalized pairwise squared Frobenius
distance over all `n ^ 2` pairs equals `2 / (n * R * C)` times the sum of squared Frobenius
deviations from the batch mean matrix. -/
theorem sum_normSqFrobPairDist_eq_sum_sub_mean {n R C : ℕ} (hn : 0 < n)
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) :
    let meanMat : Matrix (Fin R) (Fin C) ℝ := (1 / (n : ℝ)) • ∑ i : Fin n, M i
    (1 / ((n ^ 2 : ℕ) : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n, normSqFrobPairDist M i j =
      (2 / ((n * R * C : ℕ) : ℝ)) * ∑ i : Fin n, ‖M i - meanMat‖ ^ 2 := by
  intro meanMat
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_zero : ∑ i : Fin n, (M i - meanMat) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [meanMat]
    rw [smul_smul, mul_one_div_cancel hn0, one_smul, sub_self]
  have hpair_sum :
      ∑ i : Fin n, ∑ j : Fin n, ‖M i - M j‖ ^ 2 =
        2 * (n : ℝ) * ∑ i : Fin n, ‖M i - meanMat‖ ^ 2 := by
    have hexp : ∀ i j : Fin n,
        ‖M i - M j‖ ^ 2 =
          ‖M i - meanMat‖ ^ 2 - 2 * ⟪M i - meanMat, M j - meanMat⟫_ℝ + ‖M j - meanMat‖ ^ 2 := by
      intro i j
      rw [← sub_sub_sub_cancel_right (M i) (M j) meanMat]
      exact norm_sub_sq_real (M i - meanMat) (M j - meanMat)
    have hcross :
        ∑ i : Fin n, ∑ j : Fin n, ⟪M i - meanMat, M j - meanMat⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← inner_sum, hsum_zero, inner_zero_right]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hcross, mul_zero, sub_zero]
    ring
  simp_rw [normSqFrobPairDist_def, ← Finset.mul_sum, hpair_sum]
  have hscale :
      (1 / ((n ^ 2 : ℕ) : ℝ)) * (1 / ((R * C : ℕ) : ℝ)) * (2 * (n : ℝ)) =
        2 / ((n * R * C : ℕ) : ℝ) := by
    push_cast
    have hnn : (n : ℝ) / (n : ℝ) ^ 2 = 1 / (n : ℝ) := by
      rw [sq, div_mul_eq_div_div, div_self hn0]
    calc
      (1 / (n : ℝ) ^ 2) * (1 / ((R : ℝ) * (C : ℝ))) * (2 * (n : ℝ))
        = 2 * ((n : ℝ) / (n : ℝ) ^ 2) * (1 / ((R : ℝ) * (C : ℝ))) := by ring
      _ = 2 * (1 / (n : ℝ)) * (1 / ((R : ℝ) * (C : ℝ))) := by rw [hnn]
      _ = 2 / ((n : ℝ) * (R : ℝ) * (C : ℝ)) := by ring
  calc
    (1 / ((n ^ 2 : ℕ) : ℝ)) *
        ((1 / ((R * C : ℕ) : ℝ)) * (2 * (n : ℝ) * ∑ i : Fin n, ‖M i - meanMat‖ ^ 2))
      = ((1 / ((n ^ 2 : ℕ) : ℝ)) * (1 / ((R * C : ℕ) : ℝ)) * (2 * (n : ℝ))) *
          ∑ i : Fin n, ‖M i - meanMat‖ ^ 2 := by ring
    _ = (2 / ((n * R * C : ℕ) : ℝ)) * ∑ i : Fin n, ‖M i - meanMat‖ ^ 2 := by rw [hscale]

private lemma frobenius_norm_sq_mul_orthogonal {R C : ℕ}
    (U : Matrix (Fin R) (Fin R) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin R) ℝ)
    (V : Matrix (Fin C) (Fin C) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin C) ℝ)
    (A : Matrix (Fin R) (Fin C) ℝ) :
    ‖U * A * V‖ ^ 2 = ‖A‖ ^ 2 := by
  have hU' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin R) ℝ).mp hU
  have hV' : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin C) ℝ).mp hV
  have hnorm : ∀ B : Matrix (Fin R) (Fin C) ℝ, ‖B‖ ^ 2 = (Bᵀ * B).trace := fun B ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    rfl
  rw [hnorm, hnorm]
  have hmul : (U * A * V)ᵀ * (U * A * V) = Vᵀ * (Aᵀ * A) * V := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU', Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_cycle, hV', Matrix.one_mul]

/-- Orthogonal transformations `Z i ↦ U * Z i * V` (`U ∈ O(R)`, `V ∈ O(C)`) leave normalized
pairwise squared Frobenius distances invariant. -/
theorem normSqFrobPairDist_orthogonal_invariant {n R C : ℕ}
    (U : Matrix (Fin R) (Fin R) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin R) ℝ)
    (V : Matrix (Fin C) (Fin C) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin C) ℝ)
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i j : Fin n) :
    normSqFrobPairDist (fun k ↦ U * M k * V) i j = normSqFrobPairDist M i j := by
  rw [normSqFrobPairDist_def, normSqFrobPairDist_def]
  have hsub : U * M i * V - U * M j * V = U * (M i - M j) * V := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, frobenius_norm_sq_mul_orthogonal U hU V hV]

/-! ### Pairwise consistency penalty -/

/-- Rectified linear unit `ReLU(x) = max 0 x`. -/
def relu (x : ℝ) : ℝ :=
  max 0 x

/-- Definitional equation for `relu`. -/
theorem relu_def (x : ℝ) : relu x = max 0 x := by
  unfold relu
  rfl

@[simp, grind <=]
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x :=
  le_max_left 0 x

@[simp, grind =]
theorem relu_add_relu_neg (x : ℝ) : relu x + relu (-x) = |x| := by
  rw [relu_def, relu_def]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), abs_of_nonneg hx, add_zero]
  · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]

/-- Element-wise pairwise consistency penalty `relu (dE - dO) + relu (dO - dE)` comparing
embedding and output pairwise distances. -/
def pairwiseConsistencyPenalty (dE dO : ℝ) : ℝ :=
  relu (dE - dO) + relu (dO - dE)

/-- Definitional equation for `pairwiseConsistencyPenalty`. -/
theorem pairwiseConsistencyPenalty_def (dE dO : ℝ) :
    pairwiseConsistencyPenalty dE dO = relu (dE - dO) + relu (dO - dE) := by
  unfold pairwiseConsistencyPenalty
  rfl

@[simp, grind =]
theorem pairwiseConsistencyPenalty_eq_abs (dE dO : ℝ) :
    pairwiseConsistencyPenalty dE dO = |dE - dO| := by
  rw [pairwiseConsistencyPenalty_def, ← neg_sub dE dO, relu_add_relu_neg]

/-- Pairwise consistency penalty is non-negative. -/
theorem pairwiseConsistencyPenalty_nonneg (dE dO : ℝ) :
    0 ≤ pairwiseConsistencyPenalty dE dO := by
  rw [pairwiseConsistencyPenalty_eq_abs]
  exact abs_nonneg _

/-- Pairwise consistency penalty vanishes when both pairwise distances are equal. -/
@[grind =]
theorem pairwiseConsistencyPenalty_self (d : ℝ) :
    pairwiseConsistencyPenalty d d = 0 := by
  simp

/-- Pairwise consistency penalty is symmetric in its two distance arguments. -/
theorem pairwiseConsistencyPenalty_symm (dE dO : ℝ) :
    pairwiseConsistencyPenalty dE dO = pairwiseConsistencyPenalty dO dE := by
  rw [pairwiseConsistencyPenalty_eq_abs, pairwiseConsistencyPenalty_eq_abs, abs_sub_comm]

/-- Pairwise consistency penalty vanishes if and only if the two pairwise distances agree. -/
theorem pairwiseConsistencyPenalty_eq_zero_iff (dE dO : ℝ) :
    pairwiseConsistencyPenalty dE dO = 0 ↔ dE = dO := by
  rw [pairwiseConsistencyPenalty_eq_abs, abs_eq_zero, sub_eq_zero]

/-- Metric square-root deviation bound: for non-negative `dE` and `dO`, the squared difference
`|Real.sqrt dE - Real.sqrt dO| ^ 2` is bounded above by `pairwiseConsistencyPenalty dE dO`. -/
theorem sq_abs_sqrt_sub_sqrt_le_pairwiseConsistencyPenalty {dE dO : ℝ}
    (hdE : 0 ≤ dE) (hdO : 0 ≤ dO) :
    |Real.sqrt dE - Real.sqrt dO| ^ 2 ≤ pairwiseConsistencyPenalty dE dO := by
  rw [pairwiseConsistencyPenalty_eq_abs]
  set a := Real.sqrt dE
  set b := Real.sqrt dO
  have ha : 0 ≤ a := Real.sqrt_nonneg dE
  have hb : 0 ≤ b := Real.sqrt_nonneg dO
  have hab : |a - b| ≤ a + b := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc
    |a - b| ^ 2 = |a - b| * |a - b| := sq _
    _ ≤ |a - b| * (a + b) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    _ = |a - b| * |a + b| := by rw [abs_of_nonneg (add_nonneg ha hb)]
    _ = |(a - b) * (a + b)| := (abs_mul _ _).symm
    _ = |a ^ 2 - b ^ 2| := by ring_nf
    _ = |dE - dO| := by rw [Real.sq_sqrt hdE, Real.sq_sqrt hdO]

/-! ### Embedding-Similarity Penalty (ESP) and algorithm verification -/

/-- Embedding-Similarity Penalty (ESP) loss comparing normalized pairwise squared Frobenius
distances of embeddings `Z` and targets `Y`. -/
def espLoss {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) : ℝ :=
  (1 / ((n ^ 2 : ℕ) : ℝ)) *
    ∑ i : Fin n, ∑ j : Fin n,
      pairwiseConsistencyPenalty (normSqFrobPairDist Z i j) (normSqFrobPairDist Y i j)

/-- Definitional equation for `espLoss`. -/
theorem espLoss_def {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) :
    espLoss Z Y =
      (1 / ((n ^ 2 : ℕ) : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n,
          pairwiseConsistencyPenalty (normSqFrobPairDist Z i j) (normSqFrobPairDist Y i j) := by
  unfold espLoss
  rfl

/-- Upper-triangular symmetric fill matrix of normalized pairwise squared Frobenius distances,
computing `normSqFrobPairDist M i j` for `i ≤ j` and mirroring `normSqFrobPairDist M j i` for
`j < i`. -/
def algEspPairDist {n R C : ℕ}
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i j : Fin n) : ℝ :=
  if (i : ℕ) ≤ (j : ℕ) then normSqFrobPairDist M i j else normSqFrobPairDist M j i

/-- Definitional equation for `algEspPairDist`. -/
theorem algEspPairDist_def {n R C : ℕ}
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i j : Fin n) :
    algEspPairDist M i j =
      if (i : ℕ) ≤ (j : ℕ) then normSqFrobPairDist M i j else normSqFrobPairDist M j i := by
  unfold algEspPairDist
  rfl

/-- Embedding-Similarity Penalty computed via the upper-triangular symmetric fill matrices
`algEspPairDist Z` and `algEspPairDist Y`. -/
def algEspLoss {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) : ℝ :=
  (1 / ((n ^ 2 : ℕ) : ℝ)) *
    ∑ i : Fin n, ∑ j : Fin n,
      pairwiseConsistencyPenalty (algEspPairDist Z i j) (algEspPairDist Y i j)

/-- Definitional equation for `algEspLoss`. -/
theorem algEspLoss_def {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) :
    algEspLoss Z Y =
      (1 / ((n ^ 2 : ℕ) : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n,
          pairwiseConsistencyPenalty (algEspPairDist Z i j) (algEspPairDist Y i j) := by
  unfold algEspLoss
  rfl

@[simp, grind =]
theorem algEspPairDist_eq_normSqFrobPairDist {n R C : ℕ}
    (M : Fin n → Matrix (Fin R) (Fin C) ℝ) (i j : Fin n) :
    algEspPairDist M i j = normSqFrobPairDist M i j := by
  rw [algEspPairDist_def]
  split_ifs
  · rfl
  · exact normSqFrobPairDist_symm M j i

/-- Equivalence between `espLoss` and the upper-triangular symmetric fill formulation
`algEspLoss`. -/
theorem espLoss_eq_algEspLoss {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) :
    espLoss Z Y = algEspLoss Z Y := by
  simp [espLoss_def, algEspLoss_def]

/-- Upper-triangular reduction of `espLoss`: since diagonal terms vanish and off-diagonal terms
are symmetric, `espLoss Z Y` equals `2 / n ^ 2` times the sum over strict upper pairs `i < j`. -/
theorem espLoss_eq_two_div_sq_sum_lt {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) :
    espLoss Z Y =
      (2 / ((n ^ 2 : ℕ) : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n with i < j,
          |normSqFrobPairDist Z i j - normSqFrobPairDist Y i j| := by
  let f : Fin n → Fin n → ℝ := fun i j ↦ |normSqFrobPairDist Z i j - normSqFrobPairDist Y i j|
  have hf_diag : ∀ i : Fin n, f i i = 0 := fun i ↦ by
    change |normSqFrobPairDist Z i i - normSqFrobPairDist Y i i| = 0
    rw [normSqFrobPairDist_self, normSqFrobPairDist_self, sub_self, abs_zero]
  have hf_symm : ∀ i j : Fin n, f i j = f j i := fun i j ↦ by
    simp only [f, normSqFrobPairDist_symm Z i j, normSqFrobPairDist_symm Y i j]
  have hsplit : ∀ i j : Fin n,
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    by_cases h1 : i < j <;> by_cases h2 : j < i
    · exact False.elim (h1.asymm h2)
    · split_ifs
      exact (add_zero _).symm
    · split_ifs
      exact (zero_add _).symm
    · obtain rfl : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      split_ifs
      rw [zero_add, hf_diag i]
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n, f i j =
        2 * ∑ i : Fin n, ∑ j : Fin n with i < j, f i j := by
    have hsplit_sum :
        ∑ i : Fin n, ∑ j : Fin n, f i j =
          ∑ i : Fin n, ∑ j : Fin n,
            ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    rw [hsplit_sum]
    simp_rw [Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · exact hf_symm j i
      · rfl
    rw [hswap, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  rw [espLoss_def]
  simp_rw [pairwiseConsistencyPenalty_eq_abs]
  change (1 / ((n ^ 2 : ℕ) : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, f i j =
    (2 / ((n ^ 2 : ℕ) : ℝ)) * ∑ i : Fin n, ∑ j : Fin n with i < j, f i j
  rw [hsum]
  ring

/-- The Embedding-Similarity Penalty `espLoss Z Y` is non-negative. -/
theorem espLoss_nonneg {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) :
    0 ≤ espLoss Z Y := by
  rw [espLoss_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      pairwiseConsistencyPenalty_nonneg _ _)

/-- For a non-empty batch (`0 < n`), `espLoss Z Y = 0` if and only if every pair `(i, j)` has
equal normalized squared Frobenius distance in embedding space and output space. -/
theorem espLoss_eq_zero_iff {n L P D : ℕ} (hn : 0 < n)
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) :
    espLoss Z Y = 0 ↔ ∀ i j : Fin n, normSqFrobPairDist Z i j = normSqFrobPairDist Y i j := by
  have hn2 : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (sq_pos_of_pos hn)
  rw [espLoss_def, mul_eq_zero, one_div, inv_eq_zero, or_iff_right hn2.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ pairwiseConsistencyPenalty_nonneg _ _]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ pairwiseConsistencyPenalty_nonneg _ _,
    pairwiseConsistencyPenalty_eq_zero_iff, Finset.mem_univ, forall_true_left]

/-- When all encoder embeddings collapse (`∀ i j, Z i = Z j`), `espLoss Z Y` equals the mean
normalized pairwise squared Frobenius distance of `Y`. -/
theorem espLoss_of_const_embeddings {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ)
    (hZ : ∀ i j : Fin n, Z i = Z j) :
    espLoss Z Y =
      (1 / ((n ^ 2 : ℕ) : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n, normSqFrobPairDist Y i j := by
  rw [espLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hzero : normSqFrobPairDist Z i j = 0 := by
    rw [normSqFrobPairDist_def, hZ i j, sub_self, norm_zero, sq, mul_zero, mul_zero]
  rw [hzero, pairwiseConsistencyPenalty_eq_abs, zero_sub, abs_neg,
    abs_of_nonneg (normSqFrobPairDist_nonneg Y i j)]

/-- Representation collapse incurs strictly positive ESP penalty: if all embeddings collapse
(`∀ i j, Z i = Z j`) while target matrices have positive dimensions (`0 < P`, `0 < D`) and
at least two distinct targets (`∃ i j, Y i ≠ Y j`), then `0 < espLoss Z Y`. -/
theorem espLoss_pos_of_collapse {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ)
    (hZ : ∀ i j : Fin n, Z i = Z j) (hP : 0 < P) (hD : 0 < D)
    (hY : ∃ i j : Fin n, Y i ≠ Y j) :
    0 < espLoss Z Y := by
  rw [espLoss_of_const_embeddings Z Y hZ]
  rcases hY with ⟨i₀, j₀, hij⟩
  have hpos_scale : (0 : ℝ) < 1 / ((n ^ 2 : ℕ) : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (sq_pos_of_pos i₀.pos))
  have hpos_ij : 0 < normSqFrobPairDist Y i₀ j₀ :=
    lt_of_le_of_ne (normSqFrobPairDist_nonneg Y i₀ j₀)
      (Ne.symm ((normSqFrobPairDist_eq_zero_iff hP hD Y i₀ j₀).not.mpr hij))
  have hle_inner : normSqFrobPairDist Y i₀ j₀ ≤ ∑ j : Fin n, normSqFrobPairDist Y i₀ j :=
    Finset.single_le_sum (fun j _ ↦ normSqFrobPairDist_nonneg Y i₀ j) (Finset.mem_univ j₀)
  have hle_outer :
      (∑ j : Fin n, normSqFrobPairDist Y i₀ j) ≤
        ∑ i : Fin n, ∑ j : Fin n, normSqFrobPairDist Y i j :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ normSqFrobPairDist_nonneg Y i j)
      (Finset.mem_univ i₀)
  exact mul_pos hpos_scale (lt_of_lt_of_le hpos_ij (hle_inner.trans hle_outer))

/-- Pairwise distance distortion bound: for every pair `(i, j)`, the normalized squared Frobenius
distance in embedding space is bounded above by the target distance plus `n ^ 2 * espLoss Z Y`. -/
theorem normSqFrobPairDist_le_add_sq_mul_espLoss {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) (i j : Fin n) :
    normSqFrobPairDist Z i j ≤ normSqFrobPairDist Y i j + (n ^ 2 : ℝ) * espLoss Z Y := by
  have hn2 : (n ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr i.pos.ne')
  have hpen :
      pairwiseConsistencyPenalty (normSqFrobPairDist Z i j) (normSqFrobPairDist Y i j) ≤
        (n ^ 2 : ℝ) * espLoss Z Y := by
    rw [espLoss_def, ← mul_assoc]
    have hmul1 : (n ^ 2 : ℝ) * (1 / ((n ^ 2 : ℕ) : ℝ)) = 1 := by
      push_cast
      exact mul_one_div_cancel hn2
    rw [hmul1, one_mul]
    exact (Finset.single_le_sum (fun b _ ↦ pairwiseConsistencyPenalty_nonneg _ _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        pairwiseConsistencyPenalty_nonneg _ _) (Finset.mem_univ i))
  rw [pairwiseConsistencyPenalty_eq_abs] at hpen
  linarith [le_abs_self (normSqFrobPairDist Z i j - normSqFrobPairDist Y i j)]

/-- Simultaneous semantic consistency and non-collapse at zero ESP loss: if `espLoss Z Y = 0`
and `0 < L`, `0 < P`, `0 < D`, then two samples have equal embeddings if and only if they have
equal targets. -/
theorem eq_iff_of_espLoss_eq_zero {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ)
    (h0 : espLoss Z Y = 0) (hL : 0 < L) (hP : 0 < P) (hD : 0 < D) :
    ∀ i j : Fin n, Z i = Z j ↔ Y i = Y j := by
  intro i j
  have hdist : normSqFrobPairDist Z i j = normSqFrobPairDist Y i j :=
    (espLoss_eq_zero_iff i.pos Z Y).mp h0 i j
  rw [← normSqFrobPairDist_eq_zero_iff hL hD Z i j, hdist,
    normSqFrobPairDist_eq_zero_iff hP hD Y i j]

/-- Total batch dispersion discrepancy bound: the absolute difference between the mean normalized
pairwise squared Frobenius distances of `Z` and `Y` is at most `espLoss Z Y`. -/
theorem abs_mean_normSqFrobPairDist_sub_le_espLoss {n L P D : ℕ}
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) :
    |(1 / ((n ^ 2 : ℕ) : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, normSqFrobPairDist Z i j -
      (1 / ((n ^ 2 : ℕ) : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, normSqFrobPairDist Y i j| ≤
      espLoss Z Y := by
  have hc : (0 : ℝ) ≤ 1 / ((n ^ 2 : ℕ) : ℝ) := by positivity
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hc, espLoss_def]
  refine mul_le_mul_of_nonneg_left ?_ hc
  calc
    |∑ i : Fin n, (∑ j : Fin n, normSqFrobPairDist Z i j -
        ∑ j : Fin n, normSqFrobPairDist Y i j)|
      ≤ ∑ i : Fin n, |∑ j : Fin n, normSqFrobPairDist Z i j -
          ∑ j : Fin n, normSqFrobPairDist Y i j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |∑ j : Fin n,
          (normSqFrobPairDist Z i j - normSqFrobPairDist Y i j)| := by
        simp_rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          |normSqFrobPairDist Z i j - normSqFrobPairDist Y i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, ∑ j : Fin n,
          pairwiseConsistencyPenalty (normSqFrobPairDist Z i j) (normSqFrobPairDist Y i j) := by
        simp_rw [pairwiseConsistencyPenalty_eq_abs]

/-- Orthogonal invariance of `espLoss`: left and right multiplication of the encoder embeddings
by orthogonal matrices `U ∈ O(L)` and `V ∈ O(D)` preserves `espLoss Z Y`. -/
theorem espLoss_orthogonal_invariant {n L P D : ℕ}
    (U : Matrix (Fin L) (Fin L) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin L) ℝ)
    (V : Matrix (Fin D) (Fin D) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (Z : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin P) (Fin D) ℝ) :
    espLoss (fun i ↦ U * Z i * V) Y = espLoss Z Y := by
  simp only [espLoss_def, normSqFrobPairDist_orthogonal_invariant U hU V hV]

/-- Non-vacuity witness on `Fin 3 → Matrix (Fin 2) (Fin 2) ℝ`: exhibits a non-degenerate target
batch `Y` together with a collapsed embedding batch `Z_collapse` having `0 < espLoss Z_collapse Y`
and a geometrically aligned embedding batch `Z_aligned` having `espLoss Z_aligned Y = 0`. -/
theorem exists_espLoss_collapse_vs_aligned_witness :
    ∃ (Z_collapse Z_aligned Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j : Fin 3, Z_collapse i = Z_collapse j) ∧
      (∃ i j : Fin 3, Z_aligned i ≠ Z_aligned j) ∧
      0 < espLoss Z_collapse Y ∧
      espLoss Z_aligned Y = 0 := by
  let Z_collapse : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ (i : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hne : Y 0 ≠ Y 1 := by
    intro h
    have h00 : Y 0 0 0 = Y 1 0 0 := congr_fun (congr_fun h 0) 0
    norm_num [Y] at h00
  exact ⟨Z_collapse, Y, Y, fun _ _ ↦ rfl, ⟨0, 1, hne⟩,
    espLoss_pos_of_collapse Z_collapse Y (fun _ _ ↦ rfl) (by decide) (by decide) ⟨0, 1, hne⟩,
    (espLoss_eq_zero_iff (by decide) Y Y).mpr (fun _ _ ↦ rfl)⟩

end Papers.arxiv_2510_19980.Optimization

end

end
