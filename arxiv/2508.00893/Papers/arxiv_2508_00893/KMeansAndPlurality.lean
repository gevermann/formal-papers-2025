module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Konstantin Avrachenkov,
   Carlos Hoppen, Hariprasad Manjunath, Lucas Siviero Sibemberg, "Multi-Community Spectral
   Clustering for Geometric Graphs", arXiv:2508.00893 (v1), https://arxiv.org/abs/2508.00893.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00893.Defs
public import Papers.arxiv_2508_00893.SpectralStructure

import all Papers.arxiv_2508_00893.Defs
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Approximate `k`-Means Stability and Neighbor-Plurality Refinement

Section 5 (`\label{sec:consistency}`, `main.tex:1110-1349`) of *Multi-Community Spectral
Clustering for Geometric Graphs* (`arXiv:2508.00893v1`), proved under standard Lean axioms:

1. **Approximate `k`-means stability** (`absClassificationError_le_of_isApproxKMeans`,
   `absClassificationError_le_of_procrustes_bound`): self-contained misclassification bound for
   any `(1 + ε)`-approximate `k`-means solution in arbitrary dimension `r`, and its Procrustes
   bridge for orthonormal `λ_*`-eigenbases of `B_σ`.
2. **Optimal permutation extraction** (`exists_perm_hammingDist_eq_absClassificationError`): any
   labeling within `d_H*(σ, σ_tilde) < n_min` realizes `d_H*` through an explicit `Perm (Fin k)`.
3. **Algorithm 2 neighbor-plurality refinement** (`HasStrongNeighborProperty`,
   `localRefinement_eq_perm_symm_of_strongNeighborProperty`,
   `sgbmJointMeasure_not_strongNeighborProperty_le`): unconditional star-edge Chernoff
   concentration under `sgbmJointMeasure` and exact zero-error deterministic recovery.
4. **Source erratum witness** (`errata_plurality_vs_majority`): explicit `12`-vertex,
   `3`-community graph where Algorithm 2's plurality rule recovers `σ` exactly even though every
   vertex has strictly fewer than `50%` of its neighbors in its own community (`3` of `7`).

## Source correspondence

- `main.tex:1123-1147` (`\label{kmeans}`, Lemma 5.1):
  `absClassificationError_le_of_isApproxKMeans`.
- `main.tex:1184-1206` (Theorem 5.1 bridge): `absClassificationError_le_of_procrustes_bound`.
- `main.tex:1307-1349` (Theorem 5.2 core): `HasStrongNeighborProperty`,
  `exists_perm_hammingDist_eq_absClassificationError`,
  `localRefinement_eq_perm_symm_of_strongNeighborProperty`,
  `sgbmJointMeasure_not_strongNeighborProperty_le`.

## Formalization Notes

- `main.tex:281, 436`: Theorems 1.2(c) and 2.3(c) state strict majority (`> 50%`) rather than
  plurality (`k ≥ 3`), refuted by `errata_plurality_vs_majority`.
-/

public section

namespace Papers.arxiv_2508_00893

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

private lemma absClassificationError_eq_sInf {n k : ℕ} (σ σ_hat : Fin n → Fin k) :
    absClassificationError σ σ_hat =
      sInf { m : ℕ | ∃ σ' : Fin n → Fin k, AssignmentEquiv σ_hat σ' ∧ hammingDist σ σ' = m } :=
  rfl

private lemma canonicalAssignment_apply (k m : ℕ) (hm : 0 < m) (i : Fin (k * m)) :
    canonicalAssignment k m hm i = ⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).2 i.isLt⟩ := rfl

/-! ### 1. Approximate `k`-Means Stability and Procrustes Bridge -/

private lemma two_mul_card_mul_clusterWCSS_centroid {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (y : ι → E) :
    2 * (s.card : ℝ) * clusterWCSS s y (s.centroid ℝ y) =
      ∑ i ∈ s, ∑ j ∈ s, ‖y i - y j‖ ^ 2 := by
  by_cases hs : s.Nonempty
  · let μ : E := s.centroid ℝ y
    have hcent : ∑ j ∈ s, (y j - μ) = 0 := Finset.sum_sub_centroid ℝ hs y
    have hcross : ∑ i ∈ s, ∑ j ∈ s, ⟪y i - μ, y j - μ⟫ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← inner_sum, hcent, inner_zero_right]
    have hexp : ∀ i ∈ s, ∀ j ∈ s, ‖y i - y j‖ ^ 2 =
        ‖y i - μ‖ ^ 2 - 2 * ⟪y i - μ, y j - μ⟫ + ‖y j - μ‖ ^ 2 := fun i _ j _ ↦ by
      rw [show y i - y j = (y i - μ) - (y j - μ) by abel]
      exact norm_sub_sq_real (y i - μ) (y j - μ)
    have hsum_ij : ∑ i ∈ s, ∑ j ∈ s, ‖y i - y j‖ ^ 2 =
        (∑ i ∈ s, ∑ _j ∈ s, ‖y i - μ‖ ^ 2) - 2 * (∑ i ∈ s, ∑ j ∈ s, ⟪y i - μ, y j - μ⟫) +
          ∑ _i ∈ s, ∑ j ∈ s, ‖y j - μ‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hexp i hi j hj]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    have h1 : ∑ i ∈ s, ∑ _j ∈ s, ‖y i - μ‖ ^ 2 = (s.card : ℝ) * clusterWCSS s y μ := by
      rw [clusterWCSS_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ _i ∈ s, ∑ j ∈ s, ‖y j - μ‖ ^ 2 = (s.card : ℝ) * clusterWCSS s y μ := by
      rw [clusterWCSS_apply, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ij, hcross, mul_zero, sub_zero, h1, h2]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

private lemma half_sq_sep_mul_le_clusterWCSS {n k r : ℕ}
    {σ : Fin n → Fin k} {X_bar : Fin k → EuclideanSpace ℝ (Fin r)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsep : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → δ ≤ ‖X_bar c₁ - X_bar c₂‖)
    (K : Finset (Fin n)) (c_star : Fin k)
    (hc_star : ∀ c : Fin k,
      (K.filter fun i ↦ σ i = c).card ≤ (K.filter fun i ↦ σ i = c_star).card)
    (μ : EuclideanSpace ℝ (Fin r)) :
    (δ ^ 2 / 2) * ((K.card - (K.filter fun i ↦ σ i = c_star).card : ℕ) : ℝ) ≤
      clusterWCSS K (fun i ↦ X_bar (σ i)) μ := by
  let m : Fin k → ℕ := fun c ↦ (K.filter fun i ↦ σ i = c).card
  have hm_le : m c_star ≤ K.card := Finset.card_filter_le K _
  rw [Nat.cast_sub hm_le]
  by_cases hK : K.Nonempty
  · have hpos : 0 < 2 * (K.card : ℝ) := by
      have : 0 < K.card := hK.card_pos
      positivity
    have hcent : clusterWCSS K (fun i ↦ X_bar (σ i)) (K.centroid ℝ fun i ↦ X_bar (σ i)) ≤
        clusterWCSS K (fun i ↦ X_bar (σ i)) μ :=
      clusterWCSS_centroid_le K (fun i ↦ X_bar (σ i)) μ
    have hid := two_mul_card_mul_clusterWCSS_centroid K (fun i ↦ X_bar (σ i))
    have hpair : ∀ i ∈ K, ∀ j ∈ K,
        (if σ i ≠ σ j then δ ^ 2 else 0) ≤ ‖X_bar (σ i) - X_bar (σ j)‖ ^ 2 := by
      intro i _ j _
      by_cases h : σ i = σ j
      · rw [ite_eq_right_iff.mpr fun hne ↦ absurd h hne]
        exact sq_nonneg _
      · rw [ite_eq_left_iff.mpr fun hnp ↦ absurd h hnp]
        exact (sq_le_sq₀ hδ (norm_nonneg _)).mpr (hsep _ _ h)
    have hsum_pair :
        ∑ i ∈ K, ∑ j ∈ K, (if σ i ≠ σ j then δ ^ 2 else (0 : ℝ)) =
          δ ^ 2 * ((K.card : ℝ) ^ 2 - ∑ c : Fin k, (m c : ℝ) ^ 2) := by
      have hterm : ∀ i j : Fin n,
          (if σ i ≠ σ j then δ ^ 2 else (0 : ℝ)) =
            δ ^ 2 * (1 - if σ i = σ j then (1 : ℝ) else 0) := fun i j ↦ by
        by_cases h : σ i = σ j <;> simp [h]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      have heq_sum : ∑ i ∈ K, ∑ j ∈ K, (if σ i = σ j then (1 : ℝ) else 0) =
          ∑ c : Fin k, (m c : ℝ) ^ 2 := by
        have hinner : ∀ i : Fin n,
            ∑ j ∈ K, (if σ i = σ j then (1 : ℝ) else 0) = (m (σ i) : ℝ) := fun i ↦ by
          simp only [m, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
            eq_comm (a := σ i)]
        simp_rw [hinner]
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := σ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hfc : ∑ i ∈ K.filter (fun i ↦ σ i = c), (m (σ i) : ℝ) =
            ∑ _i ∈ K.filter (fun i ↦ σ i = c), (m c : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
        rw [hfc, Finset.sum_const, nsmul_eq_mul]
        change (m c : ℝ) * (m c : ℝ) = (m c : ℝ) ^ 2
        ring
      rw [heq_sum]
      ring_nf
    have hm_sum : ∑ c : Fin k, m c = K.card :=
      (Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)).symm
    have hcs : ∑ c : Fin k, (m c : ℝ) ^ 2 ≤ (K.card : ℝ) * (m c_star : ℝ) := by
      calc ∑ c : Fin k, (m c : ℝ) ^ 2
          = ∑ c : Fin k, (m c : ℝ) * (m c : ℝ) := by
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ ≤ ∑ c : Fin k, (m c : ℝ) * (m c_star : ℝ) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hc_star c)) (Nat.cast_nonneg _)
        _ = (K.card : ℝ) * (m c_star : ℝ) := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, hm_sum]
    have hmul_le :
        2 * (K.card : ℝ) * ((δ ^ 2 / 2) * ((K.card : ℝ) - (m c_star : ℝ))) ≤
          2 * (K.card : ℝ) * clusterWCSS K (fun i ↦ X_bar (σ i)) μ := by
      have h1 : 2 * (K.card : ℝ) * ((δ ^ 2 / 2) * ((K.card : ℝ) - (m c_star : ℝ))) =
          δ ^ 2 * ((K.card : ℝ) ^ 2 - (K.card : ℝ) * (m c_star : ℝ)) := by ring
      rw [h1]
      calc δ ^ 2 * ((K.card : ℝ) ^ 2 - (K.card : ℝ) * (m c_star : ℝ))
          ≤ δ ^ 2 * ((K.card : ℝ) ^ 2 - ∑ c : Fin k, (m c : ℝ) ^ 2) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
        _ = ∑ i ∈ K, ∑ j ∈ K, (if σ i ≠ σ j then δ ^ 2 else 0) := hsum_pair.symm
        _ ≤ ∑ i ∈ K, ∑ j ∈ K, ‖X_bar (σ i) - X_bar (σ j)‖ ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair i hi j hj
        _ = 2 * (K.card : ℝ) * clusterWCSS K (fun i ↦ X_bar (σ i))
              (K.centroid ℝ fun i ↦ X_bar (σ i)) := hid.symm
        _ ≤ 2 * (K.card : ℝ) * clusterWCSS K (fun i ↦ X_bar (σ i)) μ :=
            mul_le_mul_of_nonneg_left hcent hpos.le
    exact le_of_mul_le_mul_left hmul_le hpos
  · have hKe : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hK
    simp [m, hKe]

private lemma hammingDist_eq_card_filter {n k : ℕ} (f g : Fin n → Fin k) :
    hammingDist f g = (Finset.univ.filter fun i : Fin n ↦ f i ≠ g i).card := rfl

/-- Approximate `k`-means stability (Lemma 5.1, `main.tex:1123-1147`),
proved for arbitrary embedding dimension `r : ℕ`. If
`4 * (2 + ε) * ‖V - V_bar‖_F² / δ² ≤ n_min` with centroid separation `δ > 0`, then
`d_H*(σ, σ_hat) ≤ 4 * (2 + ε) * ‖V - V_bar‖_F² / δ²`. -/
theorem absClassificationError_le_of_isApproxKMeans {n k r : ℕ}
    {V : Matrix (Fin n) (Fin r) ℝ} {σ σ_hat : Fin n → Fin k}
    {X_bar X_hat : Fin k → EuclideanSpace ℝ (Fin r)} {ε δ : ℝ} {n_min : ℕ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hsep : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → δ ≤ ‖X_bar c₁ - X_bar c₂‖)
    (hn_min_pos : 0 < n_min)
    (hn_min : ∀ c : Fin k, n_min ≤ (Finset.univ.filter fun i : Fin n ↦ σ i = c).card)
    (hkm : IsApproxKMeans ε V σ_hat X_hat)
    (hle : 4 * (2 + ε) * ‖V - Matrix.of (fun i j ↦ (X_bar (σ i)) j)‖ ^ 2 / δ ^ 2 ≤
      (n_min : ℝ)) :
    (absClassificationError σ σ_hat : ℝ) ≤
      4 * (2 + ε) * ‖V - Matrix.of (fun i j ↦ (X_bar (σ i)) j)‖ ^ 2 / δ ^ 2 := by
  classical
  by_cases hn : n = 0
  · subst hn
    have heq : AssignmentEquiv σ_hat σ := fun i ↦ Fin.elim0 i
    have herr0 : absClassificationError σ σ_hat = 0 := by
      refine Nat.eq_zero_of_le_zero ((absClassificationError_le_of_equiv heq).trans_eq ?_)
      exact hammingDist_self σ
    rw [herr0, Nat.cast_zero]
    positivity
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hk_pos : 0 < k := (σ ⟨0, hn_pos⟩).pos
    have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    let V_bar : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ (X_bar (σ i)) j
    let M_hat : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ (X_hat (σ_hat i)) j
    have hwcss : ‖V - M_hat‖ ^ 2 ≤ (1 + ε) * ‖V - V_bar‖ ^ 2 := by
      have h0 := (isApproxKMeans_def ε V σ_hat X_hat).mp hkm σ X_bar
      simpa only [kMeansWCSS_eq_frobenius_sq] using h0
    have hnorm1 : ‖V - M_hat‖ ≤ Real.sqrt (1 + ε) * ‖V - V_bar‖ := by
      have hsq : ‖V - M_hat‖ ^ 2 ≤ (Real.sqrt (1 + ε) * ‖V - V_bar‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        exact hwcss
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    have hnorm_diff : ‖M_hat - V_bar‖ ≤ (1 + Real.sqrt (1 + ε)) * ‖V - V_bar‖ := by
      calc ‖M_hat - V_bar‖
          = ‖(M_hat - V) + (V - V_bar)‖ := by congr 1; abel
        _ ≤ ‖M_hat - V‖ + ‖V - V_bar‖ := norm_add_le _ _
        _ = ‖V - M_hat‖ + ‖V - V_bar‖ := by rw [norm_sub_rev]
        _ ≤ Real.sqrt (1 + ε) * ‖V - V_bar‖ + ‖V - V_bar‖ := by gcongr
        _ = (1 + Real.sqrt (1 + ε)) * ‖V - V_bar‖ := by ring
    by_cases hzero : ‖V - V_bar‖ = 0
    · have hMzero : ‖M_hat - V_bar‖ = 0 :=
        le_antisymm (by simpa [hzero] using hnorm_diff) (norm_nonneg _)
      have hMeq : M_hat = V_bar := sub_eq_zero.mp (norm_eq_zero.mp hMzero)
      have hpt : ∀ i : Fin n, X_hat (σ_hat i) = X_bar (σ i) := fun i ↦ by
        ext j
        exact congrFun (congrFun hMeq i) j
      have hsurj : Function.Surjective σ := fun c ↦ by
        have hcard : 0 < (Finset.univ.filter fun i : Fin n ↦ σ i = c).card :=
          lt_of_lt_of_le hn_min_pos (hn_min c)
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      have hinj_bar : Function.Injective X_bar := fun c₁ c₂ h ↦ by
        by_contra hne
        have hpos := lt_of_lt_of_le hδ (hsep c₁ c₂ hne)
        rw [h, sub_self, norm_zero] at hpos
        exact lt_irrefl 0 hpos
      have hsub_img : Finset.univ.image X_bar ⊆ Finset.univ.image X_hat := by
        intro y hy
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨i, rfl⟩ := hsurj c
        exact Finset.mem_image.mpr ⟨σ_hat i, Finset.mem_univ _, hpt i⟩
      have hcard_hat : (Finset.univ.image X_hat).card = (Finset.univ : Finset (Fin k)).card := by
        refine le_antisymm Finset.card_image_le ?_
        calc (Finset.univ : Finset (Fin k)).card
            = (Finset.univ.image X_bar).card :=
              (Finset.card_image_of_injective _ hinj_bar).symm
          _ ≤ (Finset.univ.image X_hat).card := Finset.card_le_card hsub_img
      have hinj_hat : Function.Injective X_hat := by
        intro c₁ c₂ h
        exact (Finset.card_image_iff.mp hcard_hat) (Finset.mem_coe.mpr (Finset.mem_univ c₁))
          (Finset.mem_coe.mpr (Finset.mem_univ c₂)) h
      have hequiv : AssignmentEquiv σ_hat σ := fun i j ↦ by
        rw [← hinj_hat.eq_iff, hpt i, hpt j, hinj_bar.eq_iff]
      have herr0 : absClassificationError σ σ_hat = 0 := by
        refine Nat.eq_zero_of_le_zero ((absClassificationError_le_of_equiv hequiv).trans_eq ?_)
        exact hammingDist_self σ
      rw [herr0, Nat.cast_zero]
      positivity
    · have hVpos : 0 < ‖V - V_bar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hs1 : 1 < Real.sqrt (1 + ε) := Real.lt_sqrt_of_sq_lt (by linarith)
      have hsq_s : Real.sqrt (1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
      have hsq_pos : 0 < (Real.sqrt (1 + ε) - 1) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hs1.ne')
      have hcoeff_lt : (1 + Real.sqrt (1 + ε)) ^ 2 < 2 * (2 + ε) := by
        nlinarith [hsq_s, hsq_pos]
      have hnorm_sq_lt : ‖M_hat - V_bar‖ ^ 2 < 2 * (2 + ε) * ‖V - V_bar‖ ^ 2 := by
        have hsq : ‖M_hat - V_bar‖ ^ 2 ≤ (1 + Real.sqrt (1 + ε)) ^ 2 * ‖V - V_bar‖ ^ 2 := by
          rw [← mul_pow]
          exact (sq_le_sq₀ (norm_nonneg _)
            (mul_nonneg (by positivity) (norm_nonneg _))).mpr hnorm_diff
        exact lt_of_le_of_lt hsq (mul_lt_mul_of_pos_right hcoeff_lt (sq_pos_of_pos hVpos))
      let K : Fin k → Finset (Fin n) := fun c' ↦ Finset.univ.filter fun i : Fin n ↦ σ_hat i = c'
      let m : Fin k → Fin k → ℕ := fun c' c ↦ ((K c').filter fun i ↦ σ i = c).card
      have hex_max : ∀ c' : Fin k, ∃ c_star : Fin k, ∀ c : Fin k, m c' c ≤ m c' c_star :=
        fun c' ↦ by
          obtain ⟨c_star, _, hmax⟩ := Finset.univ.exists_max_image (m c') Finset.univ_nonempty
          exact ⟨c_star, fun c ↦ hmax c (Finset.mem_univ c)⟩
      let c_star : Fin k → Fin k := fun c' ↦ Classical.choose (hex_max c')
      have hc_star : ∀ c' c : Fin k, m c' c ≤ m c' (c_star c') :=
        fun c' c ↦ Classical.choose_spec (hex_max c') c
      have hsum_wcss :
          ∑ c' : Fin k, clusterWCSS (K c') (fun i ↦ X_bar (σ i)) (X_hat c') =
            ‖M_hat - V_bar‖ ^ 2 := by
        have hVbar_eq : ∀ i : Fin n, WithLp.toLp 2 (V_bar i) = X_bar (σ i) := fun i ↦ by
          ext j; rfl
        have hw := kMeansWCSS_eq_frobenius_sq V_bar σ_hat X_hat
        rw [kMeansWCSS_def, partitionWCSS_apply] at hw
        simp_rw [voronoiCluster_apply] at hw
        have hfun : (fun i : Fin n ↦ WithLp.toLp 2 (V_bar i)) = fun i ↦ X_bar (σ i) :=
          funext hVbar_eq
        rw [hfun, norm_sub_rev] at hw
        exact hw
      let T : ℕ := ∑ c' : Fin k, ((K c').card - m c' (c_star c'))
      have hT_bound : (δ ^ 2 / 2) * (T : ℝ) ≤ ‖M_hat - V_bar‖ ^ 2 := by
        have hT_eq :
            (T : ℝ) = ∑ c' : Fin k, (((K c').card - m c' (c_star c') : ℕ) : ℝ) :=
          Nat.cast_sum _ _
        rw [← hsum_wcss, hT_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun c' _ ↦ ?_
        exact half_sq_sep_mul_le_clusterWCSS hδ.le hsep (K c') (c_star c') (hc_star c')
          (X_hat c')
      have hT_lt_real : (T : ℝ) < 4 * (2 + ε) * ‖V - V_bar‖ ^ 2 / δ ^ 2 := by
        have h1 : (δ ^ 2 / 2) * (T : ℝ) < 2 * (2 + ε) * ‖V - V_bar‖ ^ 2 :=
          lt_of_le_of_lt hT_bound hnorm_sq_lt
        have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
        rw [lt_div_iff₀ hδ2]
        linarith
      have hT_lt : T < n_min := Nat.cast_lt.mp (lt_of_lt_of_le hT_lt_real hle)
      have hsurj_star : Function.Surjective c_star := by
        by_contra hnsurj
        simp only [Function.Surjective, not_forall, not_exists] at hnsurj
        obtain ⟨c₀, hc₀⟩ := hnsurj
        have hdisj_le : ∀ c' : Fin k, m c' c₀ ≤ (K c').card - m c' (c_star c') := fun c' ↦ by
          have hdisj : Disjoint ((K c').filter fun i ↦ σ i = c₀)
              ((K c').filter fun i ↦ σ i = c_star c') := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            exact (hc₀ c') ((Finset.mem_filter.mp hi2).2.symm.trans (Finset.mem_filter.mp hi1).2)
          have hsub : ((K c').filter fun i ↦ σ i = c₀) ∪
              ((K c').filter fun i ↦ σ i = c_star c') ⊆ K c' :=
            Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hcard := (Finset.card_union_of_disjoint hdisj).symm.trans_le
            (Finset.card_le_card hsub)
          change m c' c₀ + m c' (c_star c') ≤ (K c').card at hcard
          omega
        have hfib_c₀ :
            (Finset.univ.filter fun i : Fin n ↦ σ i = c₀).card = ∑ c' : Fin k, m c' c₀ := by
          have hcard := Finset.card_eq_sum_card_fiberwise
            (s := Finset.univ.filter fun i : Fin n ↦ σ i = c₀)
            (t := (Finset.univ : Finset (Fin k))) (f := σ_hat)
            (fun _ _ ↦ Finset.mem_univ _)
          rw [hcard]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          congr 1; ext i
          simp [K, and_comm]
        have hcontr : n_min ≤ T :=
          (hn_min c₀).trans (hfib_c₀.trans_le (Finset.sum_le_sum fun c' _ ↦ hdisj_le c'))
        omega
      have hbij : Function.Bijective c_star := hsurj_star.bijective_of_finite
      let π : Equiv.Perm (Fin k) := Equiv.ofBijective c_star hbij
      have hdist_eq : hammingDist σ (fun i ↦ π (σ_hat i)) = T := by
        rw [hammingDist_eq_card_filter]
        have hcard := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun i : Fin n ↦ σ i ≠ π (σ_hat i))
          (t := (Finset.univ : Finset (Fin k))) (f := σ_hat) (fun _ _ ↦ Finset.mem_univ _)
        rw [hcard]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        have hfilt_eq :
            (Finset.univ.filter fun i : Fin n ↦ σ i ≠ π (σ_hat i)).filter
                (fun i ↦ σ_hat i = c') =
              (K c').filter fun i ↦ σ i ≠ c_star c' := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, K, π,
            Equiv.ofBijective_apply]
          exact ⟨fun ⟨hne, heq⟩ ↦ ⟨heq, by rwa [heq] at hne⟩,
            fun ⟨heq, hne⟩ ↦ ⟨by rwa [heq], heq⟩⟩
        rw [hfilt_eq]
        have hpart := Finset.card_filter_add_card_filter_not (s := K c') (fun i ↦ σ i = c_star c')
        change m c' (c_star c') + ((K c').filter fun i ↦ σ i ≠ c_star c').card = (K c').card
          at hpart
        omega
      have herr_le : absClassificationError σ σ_hat ≤ T :=
        hdist_eq ▸ absClassificationError_le_of_perm σ σ_hat π
      exact (Nat.cast_le.mpr herr_le).trans hT_lt_real.le

/-- Procrustes bridge for Theorem 5.1 (`main.tex:1184-1206`): bounds `d_H*(σ, σ_hat)` in terms of
the orthogonal Procrustes error `‖V * Q - U‖_F ≤ R` for any orthonormal `λ_*`-eigenbasis `U` of
`B_σ`. -/
theorem absClassificationError_le_of_procrustes_bound {n k : ℕ}
    {σ σ_hat : Fin n → Fin k} (hk : 2 ≤ k) (hn : 0 < n) (hσ : IsBalancedAssignment σ)
    {μ_in μ_out : ℝ} (hμ : μ_out < μ_in) (hμ_out : 0 < μ_out)
    {U V : Matrix (Fin n) (Fin (k - 1)) ℝ} (hUtU : Uᵀ * U = 1)
    (hBU : expectedBlockMatrix μ_in μ_out σ * U = ((μ_in - μ_out) / (k : ℝ) * (n : ℝ)) • U)
    {Q : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ} (hQtQ : Qᵀ * Q = 1)
    {ε_km : ℝ} (hε : 0 < ε_km) {X_hat : Fin k → EuclideanSpace ℝ (Fin (k - 1))}
    (hkm : IsApproxKMeans ε_km V σ_hat X_hat)
    {R : ℝ} (hR : ‖V * Q - U‖ ≤ R) (hR_le : 4 * (2 + ε_km) * R ^ 2 ≤ 1) :
    (absClassificationError σ σ_hat : ℝ) ≤
      4 * (2 + ε_km) * R ^ 2 * ((n : ℝ) / (k : ℝ)) := by
  have hstruct := orthonormal_eigenbasis_structure hσ hn hk hμ hμ_out hUtU hBU
  obtain ⟨rep, hrep_eq, _, _⟩ := hstruct.2.2.1
  let X_bar : Fin k → EuclideanSpace ℝ (Fin (k - 1)) :=
    fun c ↦ WithLp.toLp 2 (fun j ↦ ∑ r : Fin (k - 1), rep r c * Q j r)
  let δ : ℝ := Real.sqrt ((k : ℝ) / (n : ℝ))
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hk_pos hn_pos)
  have hδ_sq : δ ^ 2 = (k : ℝ) / (n : ℝ) := Real.sq_sqrt (div_nonneg hk_pos.le hn_pos.le)
  have hVbar : Matrix.of (fun i j ↦ (X_bar (σ i)) j) = U * Qᵀ := by
    ext i j
    simp only [X_bar, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hrep_eq]
  have hQ_unit : Q ∈ unitaryGroup (Fin (k - 1)) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hQtQ
  have hnorm_eq : ‖V - U * Qᵀ‖ = ‖V * Q - U‖ := by
    have h1 := Matrix.frobenius_norm_mul_unitary (V - U * Qᵀ) ⟨Q, hQ_unit⟩
    have hmul : (V - U * Qᵀ) * Q = V * Q - U := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hQtQ, Matrix.mul_one]
    simpa only [hmul] using h1.symm
  have hsep : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → δ ≤ ‖X_bar c₁ - X_bar c₂‖ := by
    intro c₁ c₂ hne
    have hex : ∀ c : Fin k, ∃ i : Fin n, σ i = c := fun c ↦ by
      have hc0 := (isBalancedAssignment_def σ).mp hσ c
      have hpos : 0 < (Finset.univ.filter fun i : Fin n ↦ σ i = c).card := by
        by_contra h0
        have hzero : (Finset.univ.filter fun i : Fin n ↦ σ i = c).card = 0 := by omega
        rw [hzero, zero_mul] at hc0
        omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    obtain ⟨i₁, hi₁⟩ := hex c₁
    obtain ⟨i₂, hi₂⟩ := hex c₂
    have hσ_ne : σ i₁ ≠ σ i₂ := by rwa [hi₁, hi₂]
    have hdist_ge := orthonormal_eigenbasis_row_dist_ge hσ hn hk hμ hμ_out hUtU hBU hσ_ne
    have hnorm_orth : ‖X_bar c₁ - X_bar c₂‖ =
        ‖WithLp.toLp 2 (U i₁) - WithLp.toLp 2 (U i₂)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, X_bar]
      have hsub1 : ∀ j : Fin (k - 1),
          (∑ r, rep r c₁ * Q j r) - (∑ r, rep r c₂ * Q j r) =
            ∑ r, (U i₁ r - U i₂ r) * Q j r := fun j ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← hi₁, ← hi₂, ← hrep_eq i₁ r, ← hrep_eq i₂ r]
        ring
      simp_rw [hsub1, sq, Finset.sum_mul, Finset.mul_sum]
      calc ∑ j : Fin (k - 1), ∑ r₁ : Fin (k - 1), ∑ r₂ : Fin (k - 1),
              ((U i₁ r₁ - U i₂ r₁) * Q j r₁) * ((U i₁ r₂ - U i₂ r₂) * Q j r₂)
          = ∑ r₁ : Fin (k - 1), ∑ r₂ : Fin (k - 1),
              (U i₁ r₁ - U i₂ r₁) * (U i₁ r₂ - U i₂ r₂) * (Qᵀ * Q) r₁ r₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ r₁ : Fin (k - 1), (U i₁ r₁ - U i₂ r₁) * (U i₁ r₁ - U i₂ r₁) := by
            refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
            simp only [hQtQ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]
    rw [hnorm_orth]
    exact hdist_ge
  let n_min : ℕ := n / k
  have hn_min_mul : n_min * k = n := by
    have h1 := (isBalancedAssignment_def σ).mp hσ ⟨0, by omega⟩
    rwa [isBalancedAssignment_card_eq hσ ⟨0, by omega⟩] at h1
  have hn_min_pos : 0 < n_min :=
    Nat.pos_of_ne_zero fun hz ↦ by rw [hz, zero_mul] at hn_min_mul; omega
  have hn_min_real : (n_min : ℝ) = (n : ℝ) / (k : ℝ) := by
    exact eq_div_of_mul_eq hk_pos.ne' (by exact_mod_cast hn_min_mul)
  have hn_min_le : ∀ c : Fin k, n_min ≤ (Finset.univ.filter fun i : Fin n ↦ σ i = c).card :=
    fun c ↦ (isBalancedAssignment_card_eq hσ c).ge
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hnorm_sq : ‖V - Matrix.of (fun i j ↦ (X_bar (σ i)) j)‖ ^ 2 ≤ R ^ 2 := by
    rw [hVbar, hnorm_eq]
    exact (sq_le_sq₀ (norm_nonneg _) hR0).mpr hR
  have hbound_le :
      4 * (2 + ε_km) * ‖V - Matrix.of (fun i j ↦ (X_bar (σ i)) j)‖ ^ 2 / δ ^ 2 ≤
        4 * (2 + ε_km) * R ^ 2 * ((n : ℝ) / (k : ℝ)) := by
    rw [hδ_sq, div_div_eq_mul_div]
    have h1 :
        4 * (2 + ε_km) * ‖V - Matrix.of (fun i j ↦ (X_bar (σ i)) j)‖ ^ 2 * (n : ℝ) / (k : ℝ) =
          4 * (2 + ε_km) *
            (‖V - Matrix.of (fun i j ↦ (X_bar (σ i)) j)‖ ^ 2 * ((n : ℝ) / (k : ℝ))) := by
      ring
    have h2 :
        4 * (2 + ε_km) * R ^ 2 * ((n : ℝ) / (k : ℝ)) =
          4 * (2 + ε_km) * (R ^ 2 * ((n : ℝ) / (k : ℝ))) := by ring
    rw [h1, h2]
    gcongr
  have hle : 4 * (2 + ε_km) * ‖V - Matrix.of (fun i j ↦ (X_bar (σ i)) j)‖ ^ 2 / δ ^ 2 ≤
      (n_min : ℝ) := by
    rw [hn_min_real]
    calc 4 * (2 + ε_km) * ‖V - Matrix.of (fun i j ↦ (X_bar (σ i)) j)‖ ^ 2 / δ ^ 2
        ≤ 4 * (2 + ε_km) * R ^ 2 * ((n : ℝ) / (k : ℝ)) := hbound_le
      _ ≤ 1 * ((n : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hR_le (div_nonneg hn_pos.le hk_pos.le)
      _ = (n : ℝ) / (k : ℝ) := one_mul _
  exact (absClassificationError_le_of_isApproxKMeans hε hδ_pos hsep hn_min_pos hn_min_le hkm
    hle).trans hbound_le

/-! ### 2. Permutation Witness from Small `absClassificationError` -/

/-- Any labeling `σ_tilde` with `absClassificationError σ σ_tilde < n_min` realizes
`absClassificationError σ σ_tilde` via an explicit permutation `π : Equiv.Perm (Fin k)`. -/
theorem exists_perm_hammingDist_eq_absClassificationError {n k : ℕ}
    {σ σ_tilde : Fin n → Fin k} {n_min : ℕ}
    (hn_min : ∀ c : Fin k, n_min ≤ (Finset.univ.filter fun i : Fin n ↦ σ i = c).card)
    (hlt : absClassificationError σ σ_tilde < n_min) :
    ∃ π : Equiv.Perm (Fin k),
      hammingDist σ (fun i ↦ π (σ_tilde i)) = absClassificationError σ σ_tilde := by
  classical
  let S : Set ℕ :=
    { m : ℕ | ∃ σ' : Fin n → Fin k, AssignmentEquiv σ_tilde σ' ∧ hammingDist σ σ' = m }
  have hS_ne : S.Nonempty := ⟨hammingDist σ σ_tilde, σ_tilde, assignmentEquiv_refl σ_tilde, rfl⟩
  have hmem : absClassificationError σ σ_tilde ∈ S := by
    rw [absClassificationError_eq_sInf]
    exact Nat.sInf_mem hS_ne
  obtain ⟨σ', hEq, hdist⟩ := hmem
  have hsurj : Function.Surjective σ' := fun c ↦ by
    by_contra hno
    simp only [not_exists] at hno
    have hsub : (Finset.univ.filter fun i : Fin n ↦ σ i = c) ⊆
        Finset.univ.filter fun i : Fin n ↦ σ i ≠ σ' i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro heq
      exact hno i (heq.symm.trans hi)
    have hcard : n_min ≤ hammingDist σ σ' := by
      rw [hammingDist_eq_card_filter]
      exact (hn_min c).trans (Finset.card_le_card hsub)
    omega
  let i₀ : Fin k → Fin n := fun c ↦ Classical.choose (hsurj c)
  have hi₀ : ∀ c : Fin k, σ' (i₀ c) = c := fun c ↦ Classical.choose_spec (hsurj c)
  let g : Fin k → Fin k := fun c ↦ σ_tilde (i₀ c)
  have hginj : Function.Injective g := fun c₁ c₂ h ↦ by
    have h' : σ' (i₀ c₁) = σ' (i₀ c₂) := ((assignmentEquiv_def σ_tilde σ').mp hEq _ _).mp h
    rwa [hi₀ c₁, hi₀ c₂] at h'
  have hgbij : Function.Bijective g := Finite.injective_iff_bijective.mp hginj
  let g_perm : Equiv.Perm (Fin k) := Equiv.ofBijective g hgbij
  let π : Equiv.Perm (Fin k) := g_perm.symm
  refine ⟨π, ?_⟩
  have hfun : (fun i ↦ π (σ_tilde i)) = σ' := by
    funext i
    have hσ'_eq : σ' (i₀ (σ' i)) = σ' i := hi₀ (σ' i)
    have htilde_eq : g (σ' i) = σ_tilde i :=
      ((assignmentEquiv_def σ_tilde σ').mp hEq _ _).mpr hσ'_eq
    calc π (σ_tilde i)
        = g_perm.symm (g_perm (σ' i)) := by rw [← htilde_eq]; rfl
      _ = σ' i := g_perm.symm_apply_apply (σ' i)
  rw [hfun, hdist]

/-! ### 3. Algorithm 2 Local Refinement: Neighbor Concentration and Zero-Error Recovery -/

/-- Strong neighbor-concentration property: every vertex `i` has at least `N * (μ_in - ε_gap)`
edges to its own community `σ i` and at most `(N + 1) * (μ_out + ε_gap)` edges to every other
community `ℓ ≠ σ i`. -/
def HasStrongNeighborProperty {n k : ℕ} (ω : EdgeConfig n) (σ : Fin n → Fin k)
    (N : ℕ) (μ_in μ_out ε_gap : ℝ) : Prop :=
  ∀ i : Fin n,
    (N : ℝ) * (μ_in - ε_gap) ≤ (neighborCount ω σ i (σ i) : ℝ) ∧
      ∀ ℓ : Fin k, ℓ ≠ σ i → (neighborCount ω σ i ℓ : ℝ) ≤ ((N : ℝ) + 1) * (μ_out + ε_gap)

theorem hasStrongNeighborProperty_def {n k : ℕ} (ω : EdgeConfig n) (σ : Fin n → Fin k)
    (N : ℕ) (μ_in μ_out ε_gap : ℝ) :
    HasStrongNeighborProperty ω σ N μ_in μ_out ε_gap =
      (∀ i : Fin n,
        (N : ℝ) * (μ_in - ε_gap) ≤ (neighborCount ω σ i (σ i) : ℝ) ∧
          ∀ ℓ : Fin k, ℓ ≠ σ i →
            (neighborCount ω σ i ℓ : ℝ) ≤ ((N : ℝ) + 1) * (μ_out + ε_gap)) := by rfl

@[simp]
theorem hasStrongNeighborProperty_iff {n k : ℕ} (ω : EdgeConfig n) (σ : Fin n → Fin k)
    (N : ℕ) (μ_in μ_out ε_gap : ℝ) :
    HasStrongNeighborProperty ω σ N μ_in μ_out ε_gap ↔
      ∀ i : Fin n,
        (N : ℝ) * (μ_in - ε_gap) ≤ (neighborCount ω σ i (σ i) : ℝ) ∧
          ∀ ℓ : Fin k, ℓ ≠ σ i →
            (neighborCount ω σ i ℓ : ℝ) ≤ ((N : ℝ) + 1) * (μ_out + ε_gap) := by exact Iff.rfl

private lemma neighborCount_perm_eq {n k : ℕ} (ω : EdgeConfig n) (σ_tilde : Fin n → Fin k)
    (π : Equiv.Perm (Fin k)) (i : Fin n) (ℓ : Fin k) :
    neighborCount ω σ_tilde i ℓ = neighborCount ω (fun j ↦ π (σ_tilde j)) i (π ℓ) := by
  simp only [neighborCount_def]
  congr 1; ext j
  simp [π.apply_eq_iff_eq]

private lemma neighborCount_sub_le_hammingDist {n k : ℕ} (ω : EdgeConfig n)
    (σ₁ σ₂ : Fin n → Fin k) (i : Fin n) (c : Fin k) :
    neighborCount ω σ₁ i c ≤ neighborCount ω σ₂ i c + hammingDist σ₁ σ₂ := by
  classical
  simp only [neighborCount_def, hammingDist_eq_card_filter]
  have hsub : (Finset.univ.filter fun j : Fin n ↦ edgeBit ω i j = true ∧ σ₁ j = c) ⊆
      (Finset.univ.filter fun j : Fin n ↦ edgeBit ω i j = true ∧ σ₂ j = c) ∪
        (Finset.univ.filter fun j : Fin n ↦ σ₁ j ≠ σ₂ j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
    by_cases h : σ₂ j = c
    · left; exact ⟨hj.1, h⟩
    · right; intro heq; exact h (heq.symm.trans hj.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Deterministic zero-error recovery for Algorithm 2 (`main.tex:1331-1349`): under
`HasStrongNeighborProperty` at gap `(μ_in - μ_out) / 3`, whenever `2 * d_H(σ, π ∘ σ_tilde)` is
strictly below the neighbor-count gap, `localRefinement ω σ_tilde` recovers `π⁻¹ ∘ σ` at every
vertex, yielding `absClassificationError = 0` and `hammingLossRate = 0`. -/
theorem localRefinement_eq_perm_symm_of_strongNeighborProperty {n k N : ℕ} [NeZero k]
    {ω : EdgeConfig n} {σ σ_tilde : Fin n → Fin k} {μ_in μ_out : ℝ}
    (hstrong : HasStrongNeighborProperty ω σ N μ_in μ_out ((μ_in - μ_out) / 3))
    (π : Equiv.Perm (Fin k))
    (hdist : 2 * (hammingDist σ (fun i ↦ π (σ_tilde i)) : ℝ) <
      (N : ℝ) * ((μ_in - μ_out) / 3) - (μ_out + (μ_in - μ_out) / 3)) :
    (∀ i : Fin n, ∀ ℓ : Fin k, ℓ ≠ π.symm (σ i) →
        neighborCount ω σ_tilde i ℓ < neighborCount ω σ_tilde i (π.symm (σ i))) ∧
      (∀ i : Fin n, localRefinement ω σ_tilde i = π.symm (σ i)) ∧
      absClassificationError σ (localRefinement ω σ_tilde) = 0 ∧
      hammingLossRate σ (localRefinement ω σ_tilde) = 0 := by
  let σ_perm : Fin n → Fin k := fun j ↦ π (σ_tilde j)
  have hdist' : 2 * (hammingDist σ σ_perm : ℝ) <
      (N : ℝ) * ((μ_in - μ_out) / 3) - (μ_out + (μ_in - μ_out) / 3) := hdist
  have hstrict : ∀ i : Fin n, ∀ ℓ : Fin k, ℓ ≠ π.symm (σ i) →
      neighborCount ω σ_tilde i ℓ < neighborCount ω σ_tilde i (π.symm (σ i)) := by
    intro i ℓ hℓ
    have hπℓ : π ℓ ≠ σ i := fun h ↦ hℓ (by rw [← h, π.symm_apply_apply])
    have hi := (hasStrongNeighborProperty_iff ω σ N μ_in μ_out ((μ_in - μ_out) / 3)).mp hstrong i
    have hlo : (N : ℝ) * (μ_in - (μ_in - μ_out) / 3) - (hammingDist σ σ_perm : ℝ) ≤
        (neighborCount ω σ_tilde i (π.symm (σ i)) : ℝ) := by
      have h1 : neighborCount ω σ i (σ i) ≤
          neighborCount ω σ_perm i (σ i) + hammingDist σ σ_perm :=
        neighborCount_sub_le_hammingDist ω σ σ_perm i (σ i)
      have h2 : neighborCount ω σ_tilde i (π.symm (σ i)) = neighborCount ω σ_perm i (σ i) := by
        rw [neighborCount_perm_eq, π.apply_symm_apply]
      have h1R : (neighborCount ω σ i (σ i) : ℝ) ≤
          (neighborCount ω σ_perm i (σ i) : ℝ) + (hammingDist σ σ_perm : ℝ) := by
        exact_mod_cast h1
      rw [h2]
      linarith [hi.1]
    have hhi : (neighborCount ω σ_tilde i ℓ : ℝ) ≤
        ((N : ℝ) + 1) * (μ_out + (μ_in - μ_out) / 3) + (hammingDist σ σ_perm : ℝ) := by
      have h1 : neighborCount ω σ_perm i (π ℓ) ≤
          neighborCount ω σ i (π ℓ) + hammingDist σ_perm σ :=
        neighborCount_sub_le_hammingDist ω σ_perm σ i (π ℓ)
      have hsym : hammingDist σ_perm σ = hammingDist σ σ_perm := hammingDist_comm σ_perm σ
      have h2 : neighborCount ω σ_tilde i ℓ = neighborCount ω σ_perm i (π ℓ) :=
        neighborCount_perm_eq ω σ_tilde π i ℓ
      have h1R : (neighborCount ω σ_perm i (π ℓ) : ℝ) ≤
          (neighborCount ω σ i (π ℓ) : ℝ) + (hammingDist σ σ_perm : ℝ) := by
        rw [← hsym]
        exact_mod_cast h1
      rw [h2]
      linarith [hi.2 (π ℓ) hπℓ]
    have hgap : (N : ℝ) * (μ_in - (μ_in - μ_out) / 3) -
        ((N : ℝ) + 1) * (μ_out + (μ_in - μ_out) / 3) =
        (N : ℝ) * ((μ_in - μ_out) / 3) - (μ_out + (μ_in - μ_out) / 3) := by ring
    have hltR :
        (neighborCount ω σ_tilde i ℓ : ℝ) < (neighborCount ω σ_tilde i (π.symm (σ i)) : ℝ) := by
      linarith
    exact Nat.cast_lt.mp hltR
  have href : ∀ i : Fin n, localRefinement ω σ_tilde i = π.symm (σ i) := fun i ↦
    localRefinement_eq_of_strict_plurality ω σ_tilde i (hstrict i)
  have herr : absClassificationError σ (localRefinement ω σ_tilde) = 0 := by
    refine Nat.eq_zero_of_le_zero ((absClassificationError_le_of_perm σ _ π).trans_eq ?_)
    have hfun : (fun i : Fin n ↦ π (localRefinement ω σ_tilde i)) = σ := funext fun i ↦ by
      rw [href i, π.apply_symm_apply]
    rw [hfun, hammingDist_self]
  have hloss : hammingLossRate σ (localRefinement ω σ_tilde) = 0 := by
    rw [hammingLossRate_def, herr, Nat.cast_zero, zero_div]
  exact ⟨hstrict, href, herr, hloss⟩

private lemma star_filter_card_self {n k N : ℕ} (hk : 0 < k) {σ : Fin n → Fin k}
    (hbal : IsBalancedAssignment σ) (hn : n = k * (N + 1)) (i : Fin n) :
    (Finset.univ.filter fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = σ i).card = N := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ σ j = σ i
  have hdiv : n / k = N + 1 := by rw [hn, Nat.mul_div_cancel_left _ hk]
  have hcard : s.card = N + 1 := by
    rw [← hdiv]
    exact isBalancedAssignment_card_eq hbal (σ i)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  let f : { j : Fin n // j ≠ i } → Fin n := Subtype.val
  have himg : (Finset.univ.filter fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = σ i).image f =
      s.erase i := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      s, f]
    constructor
    · rintro ⟨⟨j', hj'⟩, hσ, rfl⟩
      exact ⟨hj', hσ⟩
    · rintro ⟨hj, hσ⟩
      exact ⟨⟨j, hj⟩, hσ, rfl⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, Finset.card_erase_of_mem hi,
    hcard, Nat.add_sub_cancel]

private lemma star_filter_card_ne {n k N : ℕ} (hk : 0 < k) {σ : Fin n → Fin k}
    (hbal : IsBalancedAssignment σ) (hn : n = k * (N + 1)) (i : Fin n) {c : Fin k}
    (hc : c ≠ σ i) :
    (Finset.univ.filter fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = c).card = N + 1 := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ σ j = c
  have hdiv : n / k = N + 1 := by rw [hn, Nat.mul_div_cancel_left _ hk]
  have hcard : s.card = N + 1 := by
    rw [← hdiv]
    exact isBalancedAssignment_card_eq hbal c
  let f : { j : Fin n // j ≠ i } → Fin n := Subtype.val
  have himg : (Finset.univ.filter fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = c).image f = s := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, s, f]
    constructor
    · rintro ⟨⟨j', _⟩, hσ, rfl⟩; exact hσ
    · intro hσ
      have hj : j ≠ i := fun h ↦ hc (by rw [← h, hσ])
      exact ⟨⟨j, hj⟩, hσ, rfl⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hcard]

private lemma neighborCount_eq_sum_star {n k : ℕ} (ω : EdgeConfig n) (σ : Fin n → Fin k)
    (i : Fin n) (c : Fin k) :
    (neighborCount ω σ i c : ℝ) =
      ∑ m ∈ Finset.univ.filter (fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = c),
        if edgeBit ω i m.1 then (1 : ℝ) else 0 := by
  classical
  rw [neighborCount_def]
  let f : { j : Fin n // j ≠ i } → Fin n := Subtype.val
  have himg : (Finset.univ.filter fun m : { j : Fin n // j ≠ i } ↦
        edgeBit ω i m.1 = true ∧ σ m.1 = c).image f =
      Finset.univ.filter fun j : Fin n ↦ edgeBit ω i j = true ∧ σ j = c := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨⟨j', _⟩, h, rfl⟩; exact h
    · rintro ⟨h1, h2⟩
      have hne : j ≠ i := by
        intro h; subst h; simp at h1
      exact ⟨⟨j, hne⟩, ⟨h1, h2⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_eq_sum_ones,
    Nat.cast_sum]
  simp_rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h1 : edgeBit ω i m.1 = true <;> by_cases h2 : σ m.1 = c <;> simp [h1, h2]

private lemma integral_starEdgeIndicator {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) (m : { j : Fin n // j ≠ i }) :
    (sgbmJointMeasure σ hm_in hm_out h_in h_out)[
        fun p ↦ if edgeBit p.2 i m.1 then (1 : ℝ) else 0] =
      if σ i = σ m.1 then expectedDensity F_in else expectedDensity F_out := by
  classical
  have hl := hasLaw_starEdge σ hm_in hm_out h_in h_out i
  let ind : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else 0
  have hind_meas : Measurable ind := measurable_of_countable ind
  let g : ({ j : Fin n // j ≠ i } → Bool) → ℝ := fun c ↦ ind (c m)
  have hg : AEStronglyMeasurable g
      (Measure.pi fun m' ↦ ProbabilityTheory.bernoulliMeasure true false
        (starExpectedProb σ hm_in hm_out h_in h_out i m')) :=
    (hind_meas.comp (measurable_pi_apply m)).aestronglyMeasurable
  have hint :
      (sgbmJointMeasure σ hm_in hm_out h_in h_out)[
          fun p ↦ if edgeBit p.2 i m.1 then (1 : ℝ) else 0] =
        ∫ c, g c ∂Measure.pi fun m' ↦ ProbabilityTheory.bernoulliMeasure true false
          (starExpectedProb σ hm_in hm_out h_in h_out i m') :=
    hl.integral_comp hg
  rw [hint]
  let proj : ({ j : Fin n // j ≠ i } → Bool) → Bool := fun c ↦ c m
  have hproj : Measurable proj := measurable_pi_apply m
  have hmp := measurePreserving_eval (fun m' ↦ ProbabilityTheory.bernoulliMeasure true false
    (starExpectedProb σ hm_in hm_out h_in h_out i m')) m
  have hcomp :
      ∫ c, ind (proj c) ∂Measure.pi (fun m' ↦ ProbabilityTheory.bernoulliMeasure true false
        (starExpectedProb σ hm_in hm_out h_in h_out i m')) =
      ∫ b : Bool, ind b ∂ProbabilityTheory.bernoulliMeasure true false
        (starExpectedProb σ hm_in hm_out h_in h_out i m) := by
    rw [← hmp.map_eq, integral_map hproj.aemeasurable hind_meas.aestronglyMeasurable]
  dsimp only [g]
  dsimp only [proj] at hcomp
  rw [hcomp]
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have hT : (ProbabilityTheory.bernoulliMeasure true false
      (starExpectedProb σ hm_in hm_out h_in h_out i m)).real {true} =
      (starExpectedProb σ hm_in hm_out h_in h_out i m : ℝ) :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by simp)
  simp only [ind, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, hT]
  exact starExpectedProb_coe σ hm_in hm_out h_in h_out i m

/-- Unconditional star-edge Chernoff concentration for Algorithm 2 (`main.tex:1312-1329`): under
`sgbmJointMeasure` on `k * (N + 1)` vertices with `μ_in > μ_out > 0`, the failure probability of
`HasStrongNeighborProperty` at gap `ε_gap = (μ_in - μ_out) / 3` is at most
`2 * k * (k * (N + 1)) * exp (-c_rate * N / 3)`. -/
theorem sgbmJointMeasure_not_strongNeighborProperty_le {d k N : ℕ}
    {σ : Fin (k * (N + 1)) → Fin k} (hσ : IsBalancedAssignment σ)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (hμ_out : 0 < expectedDensity F_out)
    (hμ : expectedDensity F_out < expectedDensity F_in) :
    let μ_in := expectedDensity F_in
    let μ_out := expectedDensity F_out
    let ε_gap := (μ_in - μ_out) / 3
    let c_rate := min μ_out (ε_gap ^ 2)
    (sgbmJointMeasure σ hm_in hm_out h_in h_out).real
        {p | ¬ HasStrongNeighborProperty p.2 σ N μ_in μ_out ε_gap} ≤
      2 * (k : ℝ) * ((k * (N + 1) : ℕ) : ℝ) * Real.exp (-c_rate * (N : ℝ) / 3) := by
  classical
  intro μ_in μ_out ε_gap c_rate
  by_cases hk : k = 0
  · subst hk
    have hemp : {p : (Fin (0 * (N + 1)) → UnitAddTorus (Fin d)) × EdgeConfig (0 * (N + 1)) |
        ¬ HasStrongNeighborProperty p.2 σ N μ_in μ_out ε_gap} = ∅ := by
      ext p; simp
    rw [hemp, measureReal_empty]
    simp
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    let P := sgbmJointMeasure σ hm_in hm_out h_in h_out
    have hμ_in_Icc := expectedDensity_mem_Icc hm_in h_in
    have hμ_out_Icc := expectedDensity_mem_Icc hm_out h_out
    have hμ_in_pos : 0 < μ_in := hμ_out.trans hμ
    have hε_pos : 0 < ε_gap := div_pos (sub_pos.mpr hμ) (by norm_num)
    have hc_nn : 0 ≤ c_rate := le_min hμ_out.le (sq_nonneg _)
    let bad : Fin (k * (N + 1)) → Fin k →
        Set ((Fin (k * (N + 1)) → UnitAddTorus (Fin d)) × EdgeConfig (k * (N + 1))) :=
      fun i c ↦
        if c = σ i then {p | (neighborCount p.2 σ i (σ i) : ℝ) < (N : ℝ) * (μ_in - ε_gap)}
        else {p | ((N : ℝ) + 1) * (μ_out + ε_gap) < (neighborCount p.2 σ i c : ℝ)}
    have hsub : {p | ¬ HasStrongNeighborProperty p.2 σ N μ_in μ_out ε_gap} ⊆
        ⋃ i : Fin (k * (N + 1)), ⋃ c : Fin k, bad i c := by
      intro p hp
      simp only [Set.mem_ofPred_eq, hasStrongNeighborProperty_iff, not_forall, not_and] at hp
      obtain ⟨i, hi⟩ := hp
      simp only [Set.mem_iUnion]
      by_cases hself : ¬ (N : ℝ) * (μ_in - ε_gap) ≤ (neighborCount p.2 σ i (σ i) : ℝ)
      · refine ⟨i, σ i, ?_⟩
        dsimp only [bad]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact lt_of_not_ge hself
      · push Not at hself
        obtain ⟨ℓ, hℓne, hℓgt⟩ := hi hself
        refine ⟨i, ℓ, ?_⟩
        dsimp only [bad]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hℓne]
        exact lt_of_not_ge hℓgt
    have hbad_le : ∀ (i : Fin (k * (N + 1))) (c : Fin k),
        P.real (bad i c) ≤ Real.exp (-c_rate * (N : ℝ) / 3) := by
      intro i c
      have hindep := iIndepFun_starEdge σ hm_in hm_out h_in h_out i
      let ind : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else 0
      have hind_meas : Measurable ind := measurable_of_countable ind
      let X : { j : Fin (k * (N + 1)) // j ≠ i } →
          (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) × EdgeConfig (k * (N + 1)) → ℝ :=
        fun m p ↦ if edgeBit p.2 i m.1 then (1 : ℝ) else 0
      change iIndepFun X P at hindep
      have hX_meas : ∀ m, AEMeasurable (X m) P := fun m ↦
        (hind_meas.comp ((measurable_edgeBit i m.1).comp measurable_snd)).aemeasurable
      have hX_01 : ∀ m, ∀ᵐ p ∂P, X m p ∈ Set.Icc (0 : ℝ) 1 := fun m ↦
        ae_of_all _ fun p ↦ by
          dsimp [X]; split_ifs <;> norm_num
      have h_int : ∀ m, P[X m] = if σ i = σ m.1 then μ_in else μ_out := fun m ↦
        integral_starEdgeIndicator σ hm_in hm_out h_in h_out i m
      let s_c : Finset { j : Fin (k * (N + 1)) // j ≠ i } :=
        Finset.univ.filter fun m ↦ σ m.1 = c
      by_cases hc : c = σ i
      · subst hc
        dsimp only [bad]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hsc_card : s_c.card = N := star_filter_card_self hk_pos hσ rfl i
        have hsum_exp : ∑ m ∈ s_c, P[X m] = (N : ℝ) * μ_in := by
          have hterm : ∀ m ∈ s_c, P[X m] = μ_in := fun m hm ↦ by
            have hm_eq : σ m.1 = σ i := (Finset.mem_filter.mp hm).2
            rw [h_int m, ite_eq_left_iff.mpr fun h ↦ absurd hm_eq.symm h]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hsc_card, nsmul_eq_mul]
        let γ : ℝ := ε_gap / μ_in
        have hγ0 : 0 ≤ γ := div_nonneg hε_pos.le hμ_in_pos.le
        have hsub_ev :
            {p | (neighborCount p.2 σ i (σ i) : ℝ) < (N : ℝ) * (μ_in - ε_gap)} ⊆
              {p | ∑ m ∈ s_c, X m p ≤ (1 - γ) * ∑ m ∈ s_c, P[X m]} := by
          intro p hp
          simp only [Set.mem_ofPred_eq] at hp ⊢
          rw [neighborCount_eq_sum_star] at hp
          rw [hsum_exp]
          have h1γ : (1 - γ) * ((N : ℝ) * μ_in) = (N : ℝ) * (μ_in - ε_gap) := by
            dsimp [γ]; field_simp [hμ_in_pos.ne']
          rw [h1γ]
          exact hp.le
        have hcher := hindep.measureReal_sum_le_one_sub_mul_le_exp (s := s_c)
          (fun m _ ↦ hX_meas m) (fun m _ ↦ hX_01 m) hγ0
        refine (measureReal_mono hsub_ev (measure_ne_top P _)).trans
          (hcher.trans (Real.exp_le_exp.mpr ?_))
        rw [hsum_exp]
        have hμ1 : μ_in ≤ 1 := hμ_in_Icc.2
        have hrate : c_rate ≤ ε_gap ^ 2 / μ_in := by
          have h1 : c_rate ≤ ε_gap ^ 2 := min_le_right _ _
          have h2 : ε_gap ^ 2 ≤ ε_gap ^ 2 / μ_in :=
            (le_div_iff₀ hμ_in_pos).mpr (mul_le_of_le_one_right (sq_nonneg _) hμ1)
          exact h1.trans h2
        have hrate2 : c_rate * (N : ℝ) / 3 ≤ (N : ℝ) * μ_in * γ ^ 2 / 2 := by
          have halg : (N : ℝ) * μ_in * γ ^ 2 = (ε_gap ^ 2 / μ_in) * (N : ℝ) := by
            dsimp [γ]; field_simp [hμ_in_pos.ne']
          rw [halg]
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have h3 : c_rate * (N : ℝ) ≤ (ε_gap ^ 2 / μ_in) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hrate hN0
          have h4 : 0 ≤ c_rate * (N : ℝ) := mul_nonneg hc_nn hN0
          linarith
        rw [show -((N : ℝ) * μ_in) * γ ^ 2 / 2 = -((N : ℝ) * μ_in * γ ^ 2 / 2) by ring,
          show -c_rate * (N : ℝ) / 3 = -(c_rate * (N : ℝ) / 3) by ring]
        linarith
      · dsimp only [bad]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        have hsc_card : s_c.card = N + 1 := star_filter_card_ne hk_pos hσ rfl i hc
        have hsum_exp : ∑ m ∈ s_c, P[X m] = ((N : ℝ) + 1) * μ_out := by
          have hterm : ∀ m ∈ s_c, P[X m] = μ_out := fun m hm ↦ by
            have hm_eq : σ m.1 = c := (Finset.mem_filter.mp hm).2
            rw [h_int m, ite_eq_right_iff.mpr fun h ↦ absurd (hm_eq.symm.trans h.symm) hc]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hsc_card, nsmul_eq_mul]
          push_cast; rfl
        let γ : ℝ := min 1 (ε_gap / μ_out)
        have hγ0 : 0 ≤ γ := le_min zero_le_one (div_nonneg hε_pos.le hμ_out.le)
        have hγ1 : γ ≤ 1 := min_le_left _ _
        have hsub_ev :
            {p | ((N : ℝ) + 1) * (μ_out + ε_gap) < (neighborCount p.2 σ i c : ℝ)} ⊆
              {p | (1 + γ) * ∑ m ∈ s_c, P[X m] ≤ ∑ m ∈ s_c, X m p} := by
          intro p hp
          simp only [Set.mem_ofPred_eq] at hp ⊢
          rw [neighborCount_eq_sum_star] at hp
          rw [hsum_exp]
          have hle_exp :
              (1 + γ) * (((N : ℝ) + 1) * μ_out) ≤ ((N : ℝ) + 1) * (μ_out + ε_gap) := by
            have hγ_le : γ ≤ ε_gap / μ_out := min_le_right _ _
            have hmul : (1 + γ) * μ_out ≤ μ_out + ε_gap := by
              have h1 : γ * μ_out ≤ ε_gap := (le_div_iff₀ hμ_out).mp hγ_le
              linarith
            rw [← mul_assoc, mul_comm (1 + γ) ((N : ℝ) + 1), mul_assoc]
            exact mul_le_mul_of_nonneg_left hmul (by positivity)
          exact hle_exp.trans hp.le
        have hcher := hindep.measureReal_sum_ge_one_add_mul_le_exp_div_three (s := s_c)
          (fun m _ ↦ hX_meas m) (fun m _ ↦ hX_01 m) hγ0 hγ1
        refine (measureReal_mono hsub_ev (measure_ne_top P _)).trans
          (hcher.trans (Real.exp_le_exp.mpr ?_))
        rw [hsum_exp]
        have hrate : c_rate ≤ μ_out * γ ^ 2 := by
          by_cases hcase : ε_gap / μ_out ≤ 1
          · have hγ_eq : γ = ε_gap / μ_out := min_eq_right hcase
            rw [hγ_eq]
            have hμ1 : μ_out ≤ 1 := hμ_out_Icc.2
            have halg : μ_out * (ε_gap / μ_out) ^ 2 = ε_gap ^ 2 / μ_out := by
              field_simp [hμ_out.ne']
            rw [halg]
            exact (min_le_right _ _).trans
              ((le_div_iff₀ hμ_out).mpr (mul_le_of_le_one_right (sq_nonneg _) hμ1))
          · have hγ_eq : γ = 1 := min_eq_left (le_of_not_ge hcase)
            rw [hγ_eq, one_pow, mul_one]
            exact min_le_left _ _
        have hN_le : (N : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        have h1 : c_rate * (N : ℝ) ≤ c_rate * ((N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hN_le hc_nn
        have h2 : c_rate * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) * μ_out * γ ^ 2 := by
          rw [mul_assoc ((N : ℝ) + 1), mul_comm ((N : ℝ) + 1)]
          exact mul_le_mul_of_nonneg_right hrate (by positivity)
        rw [show -(((N : ℝ) + 1) * μ_out) * γ ^ 2 / 3 =
              -(((N : ℝ) + 1) * μ_out * γ ^ 2) / 3 by ring,
          show -c_rate * (N : ℝ) / 3 = -(c_rate * (N : ℝ)) / 3 by ring]
        linarith
    have hunion : P.real (⋃ i : Fin (k * (N + 1)), ⋃ c : Fin k, bad i c) ≤
        ∑ i : Fin (k * (N + 1)), ∑ c : Fin k, P.real (bad i c) := by
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact measureReal_iUnion_fintype_le _
    refine (measureReal_mono hsub).trans (hunion.trans ?_)
    calc ∑ i : Fin (k * (N + 1)), ∑ c : Fin k, P.real (bad i c)
        ≤ ∑ _i : Fin (k * (N + 1)), ∑ _c : Fin k, Real.exp (-c_rate * (N : ℝ) / 3) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ hbad_le i c
      _ = (k : ℝ) * ((k * (N + 1) : ℕ) : ℝ) * Real.exp (-c_rate * (N : ℝ) / 3) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 2 * (k : ℝ) * ((k * (N + 1) : ℕ) : ℝ) * Real.exp (-c_rate * (N : ℝ) / 3) := by
          have hnn :
              0 ≤ (k : ℝ) * ((k * (N + 1) : ℕ) : ℝ) * Real.exp (-c_rate * (N : ℝ) / 3) := by
            positivity
          linarith

/-! ### 4. Source Erratum Witness: Plurality vs Strict `> 50%` Majority -/

private def errataSigma : Fin 12 → Fin 3 := fun i ↦ ⟨i.1 / 4, by omega⟩

private def errataOmega : EdgeConfig 12 := fun p ↦
  decide (errataSigma p.1.1 = errataSigma p.1.2 ∨
    (p.1.1.1 + 1) % 4 = p.1.2.1 % 4 ∨ (p.1.2.1 + 1) % 4 = p.1.1.1 % 4)

/-- Source erratum witness (`main.tex:281, 436`): explicit `12`-vertex, `3`-community graph where
every vertex connects to all `3` other vertices in its own community and `2` vertices in each of
the other two communities (degree `7`), so `localRefinement` recovers `σ` exactly even though
`2 * 3 < 7` (strictly below `50%` majority at every vertex). -/
theorem errata_plurality_vs_majority :
    ∃ (ω : EdgeConfig 12) (σ : Fin 12 → Fin 3),
      IsBalancedAssignment σ ∧
        (∀ i : Fin 12, localRefinement ω σ i = σ i) ∧
        absClassificationError σ (localRefinement ω σ) = 0 ∧
        (∀ i : Fin 12,
          2 * neighborCount ω σ i (σ i) <
            (Finset.univ.filter fun j : Fin 12 ↦ edgeBit ω i j = true).card) := by
  let σ : Fin 12 → Fin 3 := canonicalAssignment 3 4 (by omega)
  have hσ_eq : σ = errataSigma := funext fun i ↦ canonicalAssignment_apply 3 4 (by omega) i
  have hbal : IsBalancedAssignment σ := isBalancedAssignment_canonicalAssignment 3 4 (by omega)
  have hstrict : ∀ i : Fin 12, ∀ ℓ : Fin 3, ℓ ≠ σ i →
      neighborCount errataOmega σ i ℓ < neighborCount errataOmega σ i (σ i) := by
    rw [hσ_eq]
    simp_rw [neighborCount_def, edgeBit_def]
    decide
  have href : ∀ i : Fin 12, localRefinement errataOmega σ i = σ i := fun i ↦
    localRefinement_eq_of_strict_plurality errataOmega σ i (hstrict i)
  have herr : absClassificationError σ (localRefinement errataOmega σ) = 0 := by
    have heq : AssignmentEquiv (localRefinement errataOmega σ) σ := fun i j ↦ by
      rw [href i, href j]
    refine Nat.eq_zero_of_le_zero ((absClassificationError_le_of_equiv heq).trans_eq ?_)
    exact hammingDist_self σ
  have hmaj : ∀ i : Fin 12,
      2 * neighborCount errataOmega σ i (σ i) <
        (Finset.univ.filter fun j : Fin 12 ↦ edgeBit errataOmega i j = true).card := by
    rw [hσ_eq]
    simp_rw [neighborCount_def, edgeBit_def]
    decide
  exact ⟨errataOmega, σ, hbal, href, herr, hmaj⟩

end Papers.arxiv_2508_00893
