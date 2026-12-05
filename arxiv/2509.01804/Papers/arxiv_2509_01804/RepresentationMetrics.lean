module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Lan, Xin Cai, Jun Cheng, Shan Tan,
   "Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition",
   arXiv:2509.01804 (v1), https://arxiv.org/abs/2509.01804v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Posterior Calibration and Euclidean Representation Compactness Metrics

Formalizes the evaluation metrics used in Sections 4.5 and 4.6 of
Yifan Lan, Xin Cai, Jun Cheng, and Shan Tan,
*Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition*
(`arXiv:2509.01804v1`):

* Mean positive posterior probability $\overline{q}(y_i \mid x) = \frac{1}{n_i} \sum_{j=1}^{n_i}
  q(y_i \mid x_j)$ (Section 4.5, Equation (10)).
* Euclidean intra-class representation distance $D_{\mathrm{Intra}}$, inter-class centroid
  distance $D_{\mathrm{Inter}}$, and compactness ratio $\rho = D_{\mathrm{Intra}} /
  D_{\mathrm{Inter}}$ on `EuclideanSpace ℝ (Fin d)` (Section 4.6, Equations (11)–(13)).

## Main declarations

* `Papers.arxiv_2509_01804.meanPosPosterior`,
  `Papers.arxiv_2509_01804.meanPosPosterior_nonneg`,
  `Papers.arxiv_2509_01804.meanPosPosterior_le_one`,
  `Papers.arxiv_2509_01804.meanPosPosterior_eq_one_iff`: per-class mean positive posterior
  probability and characterization of the ideal calibration value `1`.
* `Papers.arxiv_2509_01804.classCenter`,
  `Papers.arxiv_2509_01804.intraClassDistance`,
  `Papers.arxiv_2509_01804.interClassDistance`,
  `Papers.arxiv_2509_01804.representationRatio`: class representation centroids and Euclidean
  intra-class and inter-class compactness metrics.
* `Papers.arxiv_2509_01804.intraClassDistance_nonneg`,
  `Papers.arxiv_2509_01804.interClassDistance_nonneg`,
  `Papers.arxiv_2509_01804.representationRatio_nonneg`,
  `Papers.arxiv_2509_01804.intraClassDistance_eq_zero_iff`,
  `Papers.arxiv_2509_01804.representationRatio_translate`,
  `Papers.arxiv_2509_01804.representationRatio_isometry`: non-negativity, intra-class collapse
  characterization, and full Euclidean translation and orthogonal-isometry invariance.

## Source correspondence

* Section 4.5 (`\label{eq post}`, Equation (10) in `main.tex`,
  lines 568–575): `meanPosPosterior`, `meanPosPosterior_nonneg`, `meanPosPosterior_le_one`,
  `meanPosPosterior_eq_one_iff`.
* Section 4.6 (`\label{eq11}`, Equations (11)–(13) in
  `main.tex`, lines 577–591): `classCenter`,
  `intraClassDistance`, `interClassDistance`, `representationRatio`,
  `intraClassDistance_eq_zero_iff`, `representationRatio_translate`,
  `representationRatio_isometry`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2509_01804

section PosteriorCalibration

variable {J : Type*} [Fintype J]

/-- Mean positive posterior probability $\overline{q}(y_i \mid x) = \frac{1}{n_i}
\sum_{j=1}^{n_i} q(y_i \mid x_j)$. -/
@[expose] noncomputable def meanPosPosterior (q : J → ℝ) : ℝ :=
  (∑ j : J, q j) / (Fintype.card J : ℝ)

/-- Definitional unfolding of `meanPosPosterior`. -/
lemma meanPosPosterior_def (q : J → ℝ) :
    meanPosPosterior q = (∑ j : J, q j) / (Fintype.card J : ℝ) :=
  rfl

/-- If each sample posterior is non-negative, the mean positive posterior is non-negative. -/
theorem meanPosPosterior_nonneg {q : J → ℝ} (hq : ∀ j, 0 ≤ q j) :
    0 ≤ meanPosPosterior q :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦ hq j) (Nat.cast_nonneg _)

/-- If each sample posterior is at most `1`, the mean positive posterior is at most `1`. -/
theorem meanPosPosterior_le_one [Nonempty J] {q : J → ℝ} (hq : ∀ j, q j ≤ 1) :
    meanPosPosterior q ≤ 1 := by
  have hcard : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  rw [meanPosPosterior_def, div_le_one hcard]
  calc ∑ j : J, q j ≤ ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hq j
    _ = (Fintype.card J : ℝ) := by simp

/-- Under $q(y_i \mid x_j) \le 1$, the mean positive posterior attains the ideal value `1` if
and only if every sample in the class has posterior probability `1`. -/
theorem meanPosPosterior_eq_one_iff [Nonempty J] {q : J → ℝ} (hq : ∀ j, q j ≤ 1) :
    meanPosPosterior q = 1 ↔ ∀ j : J, q j = 1 := by
  have hcard : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [meanPosPosterior_def, div_eq_one_iff_eq hcard]
  have h1 : (Fintype.card J : ℝ) = ∑ _j : J, (1 : ℝ) := by simp
  rw [eq_comm, h1, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.2 (hq j)]
  simp only [Finset.mem_univ, forall_true_left, sub_eq_zero]
  exact ⟨fun h j ↦ (h j).symm, fun h j ↦ (h j).symm⟩

end PosteriorCalibration

section CompactnessMetrics

variable {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)] {d : ℕ}

/-- Class representation centroid $c_i = \frac{1}{|R_i|} \sum_{r_j \in R_i} r_j$ in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def classCenter {J₀ : Type*} [Fintype J₀]
    (r : J₀ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Fintype.card J₀ : ℝ)⁻¹ • ∑ j : J₀, r j

/-- Definitional unfolding of `classCenter`. -/
lemma classCenter_def {J₀ : Type*} [Fintype J₀] (r : J₀ → EuclideanSpace ℝ (Fin d)) :
    classCenter r = (Fintype.card J₀ : ℝ)⁻¹ • ∑ j : J₀, r j :=
  rfl

/-- Mean intra-class Euclidean distance
$D_{\mathrm{Intra}} = \frac{1}{K} \sum_{i=1}^K \frac{1}{|R_i|^2}
\sum_{r_j, r_k \in R_i} \|r_j - r_k\|_2$. -/
@[expose] noncomputable def intraClassDistance
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ *
    ∑ i : ι, ((Fintype.card (J i) : ℝ) ^ 2)⁻¹ * ∑ j : J i, ∑ k : J i, ‖r i j - r i k‖

/-- Definitional unfolding of `intraClassDistance`. -/
lemma intraClassDistance_def (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) :
    intraClassDistance r = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, ((Fintype.card (J i) : ℝ) ^ 2)⁻¹ * ∑ j : J i, ∑ k : J i, ‖r i j - r i k‖ :=
  rfl

/-- Mean inter-class centroid Euclidean distance
$D_{\mathrm{Inter}} = \frac{1}{K(K-1)} \sum_{i=1}^K \sum_{j \ne i} \|c_i - c_j\|_2$. -/
@[expose] noncomputable def interClassDistance [DecidableEq ι]
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ *
    ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖classCenter (r i) - classCenter (r j)‖

/-- Definitional unfolding of `interClassDistance`. -/
lemma interClassDistance_def [DecidableEq ι]
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) :
    interClassDistance r = ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ *
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖classCenter (r i) - classCenter (r j)‖ :=
  rfl

/-- Intra-to-inter class distance ratio $\rho = D_{\mathrm{Intra}} / D_{\mathrm{Inter}}$. -/
@[expose] noncomputable def representationRatio [DecidableEq ι]
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) : ℝ :=
  intraClassDistance r / interClassDistance r

/-- Definitional unfolding of `representationRatio`. -/
lemma representationRatio_def [DecidableEq ι]
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) :
    representationRatio r = intraClassDistance r / interClassDistance r :=
  rfl

/-- `intraClassDistance` is always non-negative. -/
theorem intraClassDistance_nonneg (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) :
    0 ≤ intraClassDistance r := by
  rw [intraClassDistance_def]
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (inv_nonneg.2 (sq_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _)

/-- When there are at least two classes ($2 \le |\iota|$), `interClassDistance` is non-negative.
-/
theorem interClassDistance_nonneg [DecidableEq ι] (hK : 2 ≤ Fintype.card ι)
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) :
    0 ≤ interClassDistance r := by
  have hK' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  rw [interClassDistance_def]
  refine mul_nonneg (inv_nonneg.2 (mul_nonneg (by linarith) (by linarith))) ?_
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _

/-- When there are at least two classes ($2 \le |\iota|$), the compactness ratio $\rho$ is
non-negative. -/
theorem representationRatio_nonneg [DecidableEq ι] (hK : 2 ≤ Fintype.card ι)
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) :
    0 ≤ representationRatio r :=
  div_nonneg (intraClassDistance_nonneg r) (interClassDistance_nonneg hK r)

/-- When `ι` and every class sample set `J i` are nonempty, `intraClassDistance` vanishes if and
only if all representations within each class coincide. -/
theorem intraClassDistance_eq_zero_iff [Nonempty ι] [∀ i, Nonempty (J i)]
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) :
    intraClassDistance r = 0 ↔ ∀ (i : ι) (j k : J i), r i j = r i k := by
  have hK : ((Fintype.card ι : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hJ : ∀ i, (((Fintype.card (J i) : ℝ) ^ 2)⁻¹) ≠ 0 := fun i ↦
    inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  rw [intraClassDistance_def, mul_eq_zero, or_iff_right hK,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _)]
  simp_rw [Finset.mem_univ, forall_true_left, mul_eq_zero, or_iff_right (hJ _),
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _,
    Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg _,
    Finset.mem_univ, forall_true_left, norm_eq_zero, sub_eq_zero]

/-- Shifting all representations in a nonempty class by a constant vector `v` shifts `classCenter`
by `v`. -/
theorem classCenter_translate {J₀ : Type*} [Fintype J₀] [Nonempty J₀]
    (r : J₀ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    classCenter (fun j ↦ r j + v) = classCenter r + v := by
  have hcard : (Fintype.card J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [classCenter_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- `intraClassDistance` is invariant under global translation of all representations. -/
theorem intraClassDistance_translate (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    intraClassDistance (fun i j ↦ r i j + v) = intraClassDistance r := by
  simp only [intraClassDistance_def, add_sub_add_right_eq_sub]

/-- `interClassDistance` is invariant under global translation when every class is nonempty. -/
theorem interClassDistance_translate [DecidableEq ι] [∀ i, Nonempty (J i)]
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    interClassDistance (fun i j ↦ r i j + v) = interClassDistance r := by
  simp only [interClassDistance_def, classCenter_translate, add_sub_add_right_eq_sub]

/-- The compactness ratio $\rho$ is invariant under global translation of all representations. -/
theorem representationRatio_translate [DecidableEq ι] [∀ i, Nonempty (J i)]
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    representationRatio (fun i j ↦ r i j + v) = representationRatio r := by
  rw [representationRatio_def, representationRatio_def,
    intraClassDistance_translate, interClassDistance_translate]

/-- Applying a linear isometry `U` commutes with `classCenter`. -/
theorem classCenter_isometry {J₀ : Type*} [Fintype J₀]
    (U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : J₀ → EuclideanSpace ℝ (Fin d)) :
    classCenter (fun j ↦ U (r j)) = U (classCenter r) := by
  simp only [classCenter_def, map_smul, map_sum]

/-- `intraClassDistance` is invariant under orthogonal / linear isometric transformations. -/
theorem intraClassDistance_isometry
    (U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) :
    intraClassDistance (fun i j ↦ U (r i j)) = intraClassDistance r := by
  simp only [intraClassDistance_def, ← map_sub, LinearIsometry.norm_map]

/-- `interClassDistance` is invariant under orthogonal / linear isometric transformations. -/
theorem interClassDistance_isometry [DecidableEq ι]
    (U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) :
    interClassDistance (fun i j ↦ U (r i j)) = interClassDistance r := by
  simp only [interClassDistance_def, classCenter_isometry, ← map_sub, LinearIsometry.norm_map]

/-- The compactness ratio $\rho$ is invariant under orthogonal / linear isometric
transformations. -/
theorem representationRatio_isometry [DecidableEq ι]
    (U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : ∀ i : ι, J i → EuclideanSpace ℝ (Fin d)) :
    representationRatio (fun i j ↦ U (r i j)) = representationRatio r := by
  rw [representationRatio_def, representationRatio_def,
    intraClassDistance_isometry, interClassDistance_isometry]

end CompactnessMetrics

end Papers.arxiv_2509_01804

end
