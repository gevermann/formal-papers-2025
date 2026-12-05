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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cosine Similarity, L2 Normalization, and Min-Max Normalization

This module formalizes Section 3 of Serengil and Ozpinar (`arXiv:2503.05850`,
`main.tex:396-423`, Equations `eq:cosine`, `eq:alpha_norm`, `eq:beta_norm`, and
`eq:cosine_updated`), together with the min-max coordinate normalization discussed in the abstract
(`main.tex:93`) for handling negative embedding entries.

## Main definitions

* `Papers.arxiv_2503_05850.cosineSimilarity`: Equation `eq:cosine`,
  `θ(α, β) = ⟪α, β⟫ / (‖α‖ * ‖β‖)` on any real inner product space.
* `Papers.arxiv_2503_05850.l2Normalize`: Equations `eq:alpha_norm` and `eq:beta_norm`,
  defined via Mathlib's `NormedSpace.normalize`.
* `Papers.arxiv_2503_05850.minMaxNormalize`: coordinatewise min-max normalization into `[0, 1]`.

## Main results

* `Papers.arxiv_2503_05850.cosineSimilarity_eq_cos_angle`: identification with
  `Real.cos (InnerProductGeometry.angle α β)`.
* `Papers.arxiv_2503_05850.cosineSimilarity_eq_inner_l2Normalize`: Equation `eq:cosine_updated`,
  reducing cosine similarity of nonzero vectors to the inner product of their L2 normalizations.
* `Papers.arxiv_2503_05850.cosineSimilarity_eq_sum_l2Normalize`: coordinate dot-product form on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2503_05850.sum_abs_l2Normalize_le_sqrt`: Cauchy–Schwarz L1 bound on unit vectors
  used for quantization error analysis.
* `Papers.arxiv_2503_05850.minMaxNormalize_mem_Icc`: min-max normalized coordinates lie in
  `[0, 1]`.
-/

public section

namespace Papers.arxiv_2503_05850

open scoped RealInnerProductSpace

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Equation `eq:cosine`** (`main.tex:400-403`): cosine similarity
`θ(α, β) = ⟪α, β⟫ / (‖α‖ * ‖β‖)` in a real inner product space. -/
noncomputable def cosineSimilarity (α β : E) : ℝ :=
  ⟪α, β⟫ / (‖α‖ * ‖β‖)

/-- **Equations `eq:alpha_norm` and `eq:beta_norm`** (`main.tex:407-415`): L2 normalization
`α̂ = α / ‖α‖`, reusing Mathlib's `NormedSpace.normalize`. -/
noncomputable abbrev l2Normalize (α : E) : E :=
  NormedSpace.normalize α

/-- Explicit scalar-division form `l2Normalize α = ‖α‖⁻¹ • α` (`eq:alpha_norm`). -/
theorem l2Normalize_eq_inv_norm_smul (α : E) :
    l2Normalize α = ‖α‖⁻¹ • α := by
  rfl

/-- Any nonzero vector has unit L2 norm after `l2Normalize`. -/
theorem norm_l2Normalize {α : E} (hα : α ≠ 0) : ‖l2Normalize α‖ = 1 :=
  NormedSpace.norm_normalize_eq_one_iff.mpr hα

/-- Cosine similarity coincides with `Real.cos (InnerProductGeometry.angle α β)`. -/
theorem cosineSimilarity_eq_cos_angle (α β : E) :
    cosineSimilarity α β = Real.cos (InnerProductGeometry.angle α β) := by
  rw [cosineSimilarity, InnerProductGeometry.cos_angle]

/-- **Equation `eq:cosine_updated`** (`main.tex:417-420`): for nonzero vectors `α, β`,
cosine similarity equals the inner product of the L2-normalized vectors `α̂` and `β̂`. -/
theorem cosineSimilarity_eq_inner_l2Normalize {α β : E} (hα : α ≠ 0) (hβ : β ≠ 0) :
    cosineSimilarity α β = ⟪l2Normalize α, l2Normalize β⟫ := by
  rw [cosineSimilarity, l2Normalize_eq_inv_norm_smul, l2Normalize_eq_inv_norm_smul,
    real_inner_smul_left, real_inner_smul_right]
  have hαn : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα
  have hβn : ‖β‖ ≠ 0 := norm_ne_zero_iff.mpr hβ
  field_simp

/-- Cosine similarity is symmetric: `θ(α, β) = θ(β, α)`. -/
theorem cosineSimilarity_symm (α β : E) :
    cosineSimilarity α β = cosineSimilarity β α := by
  rw [cosineSimilarity, cosineSimilarity, real_inner_comm, mul_comm ‖α‖ ‖β‖]

/-- Every nonzero vector has cosine similarity `1` with itself. -/
theorem cosineSimilarity_self {α : E} (hα : α ≠ 0) :
    cosineSimilarity α α = 1 := by
  rw [cosineSimilarity_eq_inner_l2Normalize hα hα, real_inner_self_eq_norm_sq,
    norm_l2Normalize hα, one_pow]

/-- Cauchy–Schwarz range bound: `|θ(α, β)| ≤ 1`. -/
theorem abs_cosineSimilarity_le_one (α β : E) :
    |cosineSimilarity α β| ≤ 1 := by
  rw [cosineSimilarity_eq_cos_angle]
  exact Real.abs_cos_le_one _

/-- Positive scaling invariance in the first argument: `θ(c • α, β) = θ(α, β)` for `0 < c`. -/
theorem cosineSimilarity_smul_left_of_pos (α β : E) {c : ℝ} (hc : 0 < c) :
    cosineSimilarity (c • α) β = cosineSimilarity α β := by
  rw [cosineSimilarity_eq_cos_angle, cosineSimilarity_eq_cos_angle,
    InnerProductGeometry.angle_smul_left_of_pos α β hc]

/-- Positive scaling invariance in the second argument: `θ(α, c • β) = θ(α, β)` for `0 < c`. -/
theorem cosineSimilarity_smul_right_of_pos (α β : E) {c : ℝ} (hc : 0 < c) :
    cosineSimilarity α (c • β) = cosineSimilarity α β := by
  rw [cosineSimilarity_eq_cos_angle, cosineSimilarity_eq_cos_angle,
    InnerProductGeometry.angle_smul_right_of_pos α β hc]

end InnerProduct

section Euclidean

/-- Coordinate dot-product form of **Equation `eq:cosine_updated`** (`main.tex:417-420`) on
`EuclideanSpace ℝ (Fin d)`. -/
theorem cosineSimilarity_eq_sum_l2Normalize {d : ℕ} {α β : EuclideanSpace ℝ (Fin d)}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    cosineSimilarity α β = ∑ i : Fin d, l2Normalize α i * l2Normalize β i := by
  rw [cosineSimilarity_eq_inner_l2Normalize hα hβ, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Coordinatewise formula for `l2Normalize` on `EuclideanSpace ℝ (Fin d)`. -/
theorem l2Normalize_apply {d : ℕ} (α : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    l2Normalize α i = α i / ‖α‖ := by
  rw [l2Normalize_eq_inv_norm_smul, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Nonnegative coordinates remain nonnegative after L2 normalization. -/
theorem l2Normalize_nonneg {d : ℕ} {α : EuclideanSpace ℝ (Fin d)}
    (hnonneg : ∀ i, 0 ≤ α i) (i : Fin d) :
    0 ≤ l2Normalize α i := by
  rw [l2Normalize_apply]
  exact div_nonneg (hnonneg i) (norm_nonneg α)

/-- Every coordinate of an L2-normalized vector has absolute value at most `1`. -/
theorem abs_l2Normalize_coord_le_one {d : ℕ} (α : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |l2Normalize α i| ≤ 1 := by
  by_cases hα : α = 0
  · subst hα
    simp [l2Normalize]
  · have hle : |l2Normalize α i| ≤ ‖l2Normalize α‖ := PiLp.norm_apply_le (l2Normalize α) i
    rwa [norm_l2Normalize hα] at hle

/-- Cauchy–Schwarz L1 bound for a normalized vector in `ℝ^d`: `∑ i, |α̂ i| ≤ √d`. -/
theorem sum_abs_l2Normalize_le_sqrt {d : ℕ} (α : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, |l2Normalize α i| ≤ Real.sqrt d := by
  have hcs : (∑ i : Fin d, |l2Normalize α i| * (1 : ℝ)) ^ 2 ≤
      (∑ i : Fin d, |l2Normalize α i| ^ 2) * (∑ _i : Fin d, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |l2Normalize α i|) (fun _ ↦ (1 : ℝ))
  have hnorm_sq : ∑ i : Fin d, |l2Normalize α i| ^ 2 = ‖l2Normalize α‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs]
  have hnorm_le : ‖l2Normalize α‖ ≤ 1 := by
    by_cases hα : α = 0
    · subst hα; simp [l2Normalize]
    · rw [norm_l2Normalize hα]
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, |l2Normalize α i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hsq : (∑ i : Fin d, |l2Normalize α i|) ^ 2 ≤ (d : ℝ) := by
    have hones : (∑ _i : Fin d, (1 : ℝ) ^ 2) = (d : ℝ) := by simp
    have h1 : (∑ i : Fin d, |l2Normalize α i|) ^ 2 ≤ ‖l2Normalize α‖ ^ 2 * (d : ℝ) := by
      simpa only [mul_one, hnorm_sq, hones] using hcs
    have h2 : ‖l2Normalize α‖ ^ 2 * (d : ℝ) ≤ 1 ^ 2 * (d : ℝ) := by
      gcongr
    linarith
  calc
    ∑ i : Fin d, |l2Normalize α i|
      = Real.sqrt ((∑ i : Fin d, |l2Normalize α i|) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
    _ ≤ Real.sqrt d := Real.sqrt_le_sqrt hsq

/-! ### Min-Max Coordinate Normalization (`main.tex:93`) -/

/-- Minimum coordinate value of a vector in `EuclideanSpace ℝ (Fin d)` (`0 < d`). -/
noncomputable def vecMin {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ x i)

/-- Maximum coordinate value of a vector in `EuclideanSpace ℝ (Fin d)` (`0 < d`). -/
noncomputable def vecMax {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ x i)

/-- Min-max coordinate normalization (`main.tex:93`), mapping every coordinate into `[0, 1]` to
eliminate negative embedding values prior to unsigned additive PHE encoding. -/
noncomputable def minMaxNormalize {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (x i - vecMin hd x) / (vecMax hd x - vecMin hd x)

/-- Every coordinate is bounded below by `vecMin` and above by `vecMax`. -/
theorem vecMin_le_apply_le_vecMax {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    vecMin hd x ≤ x i ∧ x i ≤ vecMax hd x :=
  ⟨Finset.inf'_le (fun j ↦ x j) (Finset.mem_univ i),
    Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)⟩

/-- Min-max normalization maps all coordinates into `[0, 1]` (`main.tex:93`). -/
theorem minMaxNormalize_mem_Icc {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    0 ≤ minMaxNormalize hd x i ∧ minMaxNormalize hd x i ≤ 1 := by
  have hbounds := vecMin_le_apply_le_vecMax hd x i
  have hle : vecMin hd x ≤ vecMax hd x := hbounds.1.trans hbounds.2
  simp only [minMaxNormalize, WithLp.ofLp_toLp]
  refine ⟨div_nonneg (sub_nonneg.mpr hbounds.1) (sub_nonneg.mpr hle), ?_⟩
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq, sub_self, div_zero]
    exact zero_le_one
  · rw [div_le_one (sub_pos.mpr hlt)]
    linarith

/-- For any non-constant vector (`vecMin < vecMax`), `minMaxNormalize` attains `0` and `1` and is
nonzero. -/
theorem minMaxNormalize_attains_zero_and_one {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hnc : vecMin hd x < vecMax hd x) :
    (∃ i, minMaxNormalize hd x i = 0) ∧ (∃ j, minMaxNormalize hd x j = 1) ∧
      minMaxNormalize hd x ≠ 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun k ↦ x k)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun k ↦ x k)
  have h0 : minMaxNormalize hd x i = 0 := by
    simp only [minMaxNormalize, WithLp.ofLp_toLp]
    have hi' : vecMin hd x = x i := hi
    rw [← hi', sub_self, zero_div]
  have h1 : minMaxNormalize hd x j = 1 := by
    simp only [minMaxNormalize, WithLp.ofLp_toLp]
    have hj' : vecMax hd x = x j := hj
    have hpos : 0 < vecMax hd x - vecMin hd x := sub_pos.mpr hnc
    rw [← hj', div_self hpos.ne']
  refine ⟨⟨i, h0⟩, ⟨j, h1⟩, ?_⟩
  intro hzero
  have : minMaxNormalize hd x j = 0 := by rw [hzero]; rfl
  linarith

/-! ### Non-Vacuity Witness -/

/-- Unconditional concrete witness in `ℝ^3`: `α = (3, 4, 0)` and `β = (0, 3, 4)` are nonzero
vectors with exact cosine similarity `12 / 25`, matching `⟪l2Normalize α, l2Normalize β⟫`. -/
theorem vectorSimilarity_nonvacuity_witness :
    let α : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 4, 0]
    let β : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3, 4]
    α ≠ 0 ∧ β ≠ 0 ∧ cosineSimilarity α β = 12 / 25 ∧
      cosineSimilarity α β = ∑ i : Fin 3, l2Normalize α i * l2Normalize β i := by
  let α : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 4, 0]
  let β : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3, 4]
  have hα : α ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [α] at this
  have hβ : β ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    norm_num [β] at this
  have hnormα : ‖α‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [α, Fin.sum_univ_three]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnormβ : ‖β‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [β, Fin.sum_univ_three]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinner : ⟪α, β⟫ = 12 := by
    rw [PiLp.inner_apply]
    norm_num [α, β, Fin.sum_univ_three]
  refine ⟨hα, hβ, ?_, cosineSimilarity_eq_sum_l2Normalize hα hβ⟩
  rw [cosineSimilarity, hinner, hnormα, hnormβ]
  norm_num

end Euclidean

end Papers.arxiv_2503_05850
