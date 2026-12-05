module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, Yuqian Zhang, Qiaosheng Zhang,
   "Community Detection for Contextual-LSBM: Theoretical Limitations of Misclassification Rate
   and Efficient Algorithms", arXiv:2501.11139 (v3), https://arxiv.org/abs/2501.11139. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11139.Defs
public import Papers.arxiv_2501_11139.Spectral
public import Papers.arxiv_2501_11139.SpectralCounterexampleSetup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Refutation of `lem:spec` (Algorithm 1 Consistency and Rate Bound)

Constructs a deterministic lower bound on `spectralEstMisclassified` on the `K = 2, L = 1, d = 2`
CLSBM family `(ceAlpha, ceP, ceMu)` satisfying every standing and asymptotic hypothesis of
`thm:main` and `lem:spec` (`main.tex:522-528`), showing `1 / 4000000 ≤ spectralEstMisclassified`
for all `n ≥ 300000` (because `w ∈ [0, (100n)⁻¹]` causes `S ≈ n⁻¹ X^T X` to align along node
attributes rather than community labels when `μ₀ = μ₁ = 0`).

## Main declarations

* `Papers.arxiv_2501_11139.lem_spec_counterexample_lower_bound`: explicit counterexample
  family satisfying all hypotheses of `thm:main` and `lem:spec` with
  `spectralEstMisclassified ≥ 1/4000000`.
* `Papers.arxiv_2501_11139.lem_spec_disproof`: formal refutation of `lem:spec` under all
  standing and asymptotic hypotheses, using only standard Lean axioms.
* `Papers.arxiv_2501_11139.lem_spec_standing_hypotheses_nonvacuous`: non-vacuity witness showing
  all hypotheses of `lem:spec` hold jointly on a nontrivial model sequence.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11139

/-! ### 1. Matrix Perturbation and K-Means Cost Stability -/

private lemma kmeansPartitionCost_comp_perm {m n K : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (perm : Equiv.Perm (Fin K)) (σ : Fin n → Fin K) :
    kmeansPartitionCost M (perm ∘ σ) = kmeansPartitionCost M σ := by
  simp only [kmeansPartitionCost_def, partitionWCSS_apply]
  refine Finset.sum_equiv perm.symm (fun _ ↦ by simp) fun k _ ↦ ?_
  have hcl : voronoiCluster Finset.univ (perm ∘ σ) k =
      voronoiCluster Finset.univ σ (perm.symm k) := by
    ext j; simp [voronoiCluster_apply, Equiv.eq_symm_apply]
  rw [hcl]

private lemma partitionWCSS_eq_norm_sq_flat {m n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin m))
    (τ : Fin n → Fin K) (c : Fin K → EuclideanSpace ℝ (Fin m)) :
    partitionWCSS Finset.univ (voronoiCluster Finset.univ τ) y c =
      ‖WithLp.toLp 2 (fun p : Fin n × Fin m ↦ y p.1 p.2) -
        WithLp.toLp 2 (fun p : Fin n × Fin m ↦ c (τ p.1) p.2)‖ ^ 2 := by
  have hP := isClusterPartition_voronoiCluster (S := (Finset.univ : Finset (Fin n)))
    (C := (Finset.univ : Finset (Fin K))) (assign := τ) fun _ _ ↦ Finset.mem_univ _
  have hL : partitionWCSS Finset.univ (voronoiCluster Finset.univ τ) y c =
      ∑ j : Fin n, ‖y j - c (τ j)‖ ^ 2 := by
    calc partitionWCSS Finset.univ (voronoiCluster Finset.univ τ) y c
        = ∑ k : Fin K, ∑ j ∈ voronoiCluster Finset.univ τ k, ‖y j - c k‖ ^ 2 := by
          simp [partitionWCSS_apply, clusterWCSS_apply]
      _ = ∑ k : Fin K, ∑ j ∈ voronoiCluster Finset.univ τ k, ‖y j - c (τ j)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          rw [(mem_voronoiCluster_iff _ _ _ _).mp hj |>.2]
      _ = ∑ j : Fin n, ‖y j - c (τ j)‖ ^ 2 := (hP.sum_biUnion _).symm
  rw [hL, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [PiLp.sub_apply]

private lemma norm_flat_sub_eq_matrixFrobNorm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ‖WithLp.toLp 2 (fun p : Fin n × Fin m ↦ A p.2 p.1) -
      WithLp.toLp 2 (fun p : Fin n × Fin m ↦ B p.2 p.1)‖ = Matrix.matrixFrobNorm (A - B) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Matrix.matrixFrobNorm_sq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [PiLp.sub_apply]

private lemma abs_sqrt_kmeansPartitionCost_sub_le {m n K : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → Fin K) :
    |Real.sqrt (kmeansPartitionCost A τ) - Real.sqrt (kmeansPartitionCost B τ)| ≤
      Matrix.matrixFrobNorm (A - B) := by
  have h1 (X Y : Matrix (Fin m) (Fin n) ℝ) :
      Real.sqrt (kmeansPartitionCost X τ) - Real.sqrt (kmeansPartitionCost Y τ) ≤
        Matrix.matrixFrobNorm (X - Y) := by
    let cY : Fin K → EuclideanSpace ℝ (Fin m) :=
      fun k ↦ (voronoiCluster Finset.univ τ k).centroid ℝ (colVec Y)
    have hle : kmeansPartitionCost X τ ≤
        partitionWCSS Finset.univ (voronoiCluster Finset.univ τ) (colVec X) cY :=
      kmeansPartitionCost_le_partitionWCSS X τ cY
    have hsqrt : Real.sqrt (kmeansPartitionCost X τ) ≤
        Real.sqrt (partitionWCSS Finset.univ (voronoiCluster Finset.univ τ) (colVec X) cY) :=
      Real.sqrt_le_sqrt hle
    let fX : EuclideanSpace ℝ (Fin n × Fin m) :=
      WithLp.toLp 2 fun p ↦ colVec X p.1 p.2
    let fY : EuclideanSpace ℝ (Fin n × Fin m) :=
      WithLp.toLp 2 fun p ↦ colVec Y p.1 p.2
    let gY : EuclideanSpace ℝ (Fin n × Fin m) :=
      WithLp.toLp 2 fun p ↦ cY (τ p.1) p.2
    have hW1 : Real.sqrt (partitionWCSS Finset.univ (voronoiCluster Finset.univ τ) (colVec X) cY) =
        ‖fX - gY‖ := by
      rw [partitionWCSS_eq_norm_sq_flat, Real.sqrt_sq (norm_nonneg _)]
    have hW2 : Real.sqrt (kmeansPartitionCost Y τ) = ‖fY - gY‖ := by
      rw [kmeansPartitionCost_def]; dsimp only
      rw [partitionWCSS_eq_norm_sq_flat, Real.sqrt_sq (norm_nonneg _)]
    have htri : ‖fX - gY‖ ≤ ‖fX - fY‖ + ‖fY - gY‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (fX - fY) (fY - gY)
    have hfrob : ‖fX - fY‖ = Matrix.matrixFrobNorm (X - Y) := by
      simpa [fX, fY, colVec_apply] using norm_flat_sub_eq_matrixFrobNorm X Y
    linarith
  have h2 := h1 B A
  rw [← neg_sub A B, Matrix.matrixFrobNorm_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1 A B⟩

/-! ### 2. Linear Embedding from Attributes to Normalized Gram Columns -/

private noncomputable def ceProj (n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 fun i ↦ (n : ℝ)⁻¹ * ⟪X i, v⟫
  map_add' u v := by ext i; simp [inner_add_right, mul_add]
  map_smul' c v := by ext i; simp [inner_smul_right]; ring

private lemma ceProj_colVec {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) (j : Fin n) :
    colVec ((n : ℝ)⁻¹ • attrGramMatrix X) j = ceProj n X (X j) := by
  ext i; simp [colVec_apply, attrGramMatrix_apply, ceProj]

private lemma ceProj_norm_sq_bounds {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : X ∈ ceGoodX n)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (98 / 100 : ℝ) / (n : ℝ) * ‖v‖ ^ 2 ≤ ‖ceProj n X v‖ ^ 2 ∧
      ‖ceProj n X v‖ ^ 2 ≤ (102 / 100 : ℝ) / (n : ℝ) * ‖v‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (X i 0) ^ 2
  let b : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (X i 1) ^ 2
  let c : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1
  rw [ceGoodX_def] at hX
  have ha := abs_le.mp (hX.2.1 0)
  have hb := abs_le.mp (hX.2.1 1)
  have hc' : |c| ≤ 1 / 100 := hX.2.2.1
  have hnorm_v : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hnorm_P : ‖ceProj n X v‖ ^ 2 =
      (n : ℝ)⁻¹ * (a * v 0 ^ 2 + 2 * c * (v 0 * v 1) + b * v 1 ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin n) : ‖(ceProj n X v) i‖ ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 *
          ((X i 0) ^ 2 * v 0 ^ 2 + 2 * (X i 0 * X i 1) * (v 0 * v 1) + (X i 1) ^ 2 * v 1 ^ 2) := by
      have hi : ⟪X i, v⟫ = X i 0 * v 0 + X i 1 * v 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring
      change |(n : ℝ)⁻¹ * ⟪X i, v⟫| ^ 2 = _
      rw [sq_abs, hi]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    dsimp only [a, b, c]
    field_simp [hn_pos.ne']
  have hdiff : |(a * v 0 ^ 2 + 2 * c * (v 0 * v 1) + b * v 1 ^ 2) - (v 0 ^ 2 + v 1 ^ 2)| ≤
      (1 / 50 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
    have heq : (a * v 0 ^ 2 + 2 * c * (v 0 * v 1) + b * v 1 ^ 2) - (v 0 ^ 2 + v 1 ^ 2) =
        (a - 1) * v 0 ^ 2 + (b - 1) * v 1 ^ 2 + 2 * c * (v 0 * v 1) := by ring
    have habs : |2 * c * (v 0 * v 1)| ≤ (1 / 100 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
      have h2v : 2 * (|v 0| * |v 1|) ≤ v 0 ^ 2 + v 1 ^ 2 := by
        nlinarith [sq_nonneg (|v 0| - |v 1|), sq_abs (v 0), sq_abs (v 1)]
      calc |2 * c * (v 0 * v 1)| = |2 * c| * |v 0 * v 1| := abs_mul _ _
        _ = |c| * (2 * (|v 0| * |v 1|)) := by rw [abs_mul 2 c, abs_two, abs_mul (v 0) (v 1)]; ring
        _ ≤ (1 / 100 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) :=
            mul_le_mul hc' h2v (by positivity) (by norm_num)
    rw [heq]
    calc |(a - 1) * v 0 ^ 2 + (b - 1) * v 1 ^ 2 + 2 * c * (v 0 * v 1)|
        ≤ |(a - 1) * v 0 ^ 2 + (b - 1) * v 1 ^ 2| + |2 * c * (v 0 * v 1)| := abs_add_le _ _
      _ ≤ |(a - 1) * v 0 ^ 2| + |(b - 1) * v 1 ^ 2| + |2 * c * (v 0 * v 1)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |a - 1| * v 0 ^ 2 + |b - 1| * v 1 ^ 2 + |2 * c * (v 0 * v 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (v 0)), abs_of_nonneg (sq_nonneg (v 1))]
      _ ≤ (1 / 100 : ℝ) * v 0 ^ 2 + (1 / 100 : ℝ) * v 1 ^ 2 +
            (1 / 100 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
          gcongr <;> [exact abs_le.mpr ha; exact abs_le.mpr hb]
      _ = (1 / 50 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by ring
  have hbd := abs_le.mp hdiff
  have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
  rw [hnorm_P, hnorm_v]
  constructor
  · calc (98 / 100 : ℝ) / (n : ℝ) * (v 0 ^ 2 + v 1 ^ 2)
        = (n : ℝ)⁻¹ * ((98 / 100 : ℝ) * (v 0 ^ 2 + v 1 ^ 2)) := by ring
      _ ≤ (n : ℝ)⁻¹ * (a * v 0 ^ 2 + 2 * c * (v 0 * v 1) + b * v 1 ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hbd.1]) hinv
  · calc (n : ℝ)⁻¹ * (a * v 0 ^ 2 + 2 * c * (v 0 * v 1) + b * v 1 ^ 2)
        ≤ (n : ℝ)⁻¹ * ((102 / 100 : ℝ) * (v 0 ^ 2 + v 1 ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith [hbd.2]) hinv
      _ = (102 / 100 : ℝ) / (n : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by ring

private lemma kmeansPartitionCost_gram_bounds {n K : ℕ} (hn : 1 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : X ∈ ceGoodX n) (τ : Fin n → Fin K) :
    let MX : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun r j ↦ X j r
    let G : Matrix (Fin n) (Fin n) ℝ := (n : ℝ)⁻¹ • attrGramMatrix X
    (98 / 100 : ℝ) / (n : ℝ) * kmeansPartitionCost MX τ ≤ kmeansPartitionCost G τ ∧
      kmeansPartitionCost G τ ≤ (102 / 100 : ℝ) / (n : ℝ) * kmeansPartitionCost MX τ := by
  intro MX G
  have hcolMX (j : Fin n) : colVec MX j = X j := by ext r; simp [colVec_apply, MX]
  have hcolG (j : Fin n) : colVec G j = ceProj n X (colVec MX j) := by
    rw [hcolMX j]; exact ceProj_colVec X j
  have hcent_map (V : Finset (Fin n)) (hV : V.Nonempty) :
      V.centroid ℝ (colVec G) = ceProj n X (V.centroid ℝ (colVec MX)) := by
    have h1 : V.centroid ℝ (colVec G) = (V.card : ℝ)⁻¹ • ∑ j ∈ V, colVec G j := by
      simpa using V.centroid_vsub_eq_smul_sum_vsub ℝ (p := colVec G) hV 0
    have h2 : V.centroid ℝ (colVec MX) = (V.card : ℝ)⁻¹ • ∑ j ∈ V, colVec MX j := by
      simpa using V.centroid_vsub_eq_smul_sum_vsub ℝ (p := colVec MX) hV 0
    rw [h1, h2, map_smul, map_sum, Finset.sum_congr rfl fun j _ ↦ hcolG j]
  simp only [kmeansPartitionCost_def, partitionWCSS_apply, clusterWCSS_apply, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun k _ ↦ ?_
  · by_cases hV : (voronoiCluster Finset.univ τ k).Nonempty
    · rw [hcent_map _ hV]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hcolG j, ← map_sub]
      exact (ceProj_norm_sq_bounds hn hX _).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hV]; simp
  · by_cases hV : (voronoiCluster Finset.univ τ k).Nonempty
    · rw [hcent_map _ hV]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hcolG j, ← map_sub]
      exact (ceProj_norm_sq_bounds hn hX _).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hV]; simp

/-! ### 3. Deterministic Misclassification Lower Bound on `(ceWSmall, ceGoodX, ceGoodSigma)` -/

private theorem ce_badEvent_misclassified_gt {n : ℕ} (hn : 300000 ≤ n)
    {w : Fin 1 → ℝ} (hw : w ∈ ceWSmall n) (e : UpperPair n → Fin 2)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : X ∈ ceGoodX n)
    {σ : Fin n → Fin 2} (hσ : σ ∈ ceGoodSigma n X) (perm : Equiv.Perm (Fin 2)) :
    (1 / 10000 : ℝ) * n <
      (misclassifiedCount perm
        (spectralEstPred (by decide : 0 < 2) w (adjMatrices 1 n e) X) σ : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  let S := spectralAggMatrix w (adjMatrices 1 n e) X
  let G := (n : ℝ)⁻¹ • attrGramMatrix X
  let S₂ := Matrix.bestRankApprox 2 S
  let MX : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun r j ↦ X j r
  have hcolMX (j : Fin n) : colVec MX j = X j := by ext r; simp [colVec_apply, MX]
  have hGrk : G.rank ≤ 2 := by
    have hG_eq : G = ((n : ℝ)⁻¹ • MXᵀ) * MX := by
      ext i j
      simp [G, Matrix.mul_apply, MX, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    rw [hG_eq]
    exact (Matrix.rank_mul_le_right _ _).trans
      ((MX.rank_le_card_height).trans_eq (Fintype.card_fin 2))
  have hFrob_SG : Matrix.matrixFrobNorm (S - G) ≤ 1 / 100 := by
    rw [ceWSmall_def] at hw
    have hw0 : 0 ≤ w 0 := hw.1
    have hw1 : w 0 ≤ (100 * (n : ℝ))⁻¹ := hw.2
    have hsq : Matrix.matrixFrobNorm (S - G) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [Matrix.matrixFrobNorm_sq]
      have hent (i j : Fin n) : ‖(S - G) i j‖ ^ 2 ≤ ((100 * (n : ℝ))⁻¹) ^ 2 := by
        have hij : (S - G) i j = w 0 * adjMatrices 1 n e 1 i j := by
          simp [S, G, spectralAggMatrix_apply]
        rw [hij, Real.norm_eq_abs, sq_abs, mul_pow]
        have hadj : adjMatrices 1 n e 1 i j ^ 2 ≤ 1 := by
          rcases adjMatrices_zero_or_one 1 n e 1 i j with h0 | h1
          · simp [h0]
          · simp [h1]
        have hwsq : w 0 ^ 2 ≤ ((100 * (n : ℝ))⁻¹) ^ 2 :=
          pow_le_pow_left₀ hw0 hw1 2
        nlinarith [sq_nonneg (w 0)]
      calc ∑ i : Fin n, ∑ j : Fin n, ‖(S - G) i j‖ ^ 2
          ≤ ∑ _ : Fin n, ∑ _ : Fin n, ((100 * (n : ℝ))⁻¹) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hent i j
        _ = (n : ℝ) ^ 2 * ((100 * (n : ℝ))⁻¹) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ = (1 / 100 : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    exact (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (by norm_num)).mp hsq
  have hFrob_S2G : Matrix.matrixFrobNorm (S₂ - G) ≤ 1 / 50 :=
    (Matrix.matrixFrobNorm_bestRankApprox_sub_le_two_mul_of_rank_le S hGrk).trans
      (by linarith)
  have hX_prop := hX
  rw [ceGoodX_def] at hX_prop
  -- Upper bound on optimal K-means cost of `G` via sign threshold `τ₀`
  let τ₀ : Fin n → Fin 2 := fun i ↦ if 0 ≤ X i 0 then 0 else 1
  let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 ![if k = 0 then (3 / 4 : ℝ) else -(3 / 4 : ℝ), 0]
  have hMX_ub : (n : ℝ)⁻¹ * kmeansPartitionCost MX τ₀ ≤ (14575 / 10000 : ℝ) := by
    have hle : kmeansPartitionCost MX τ₀ ≤
        partitionWCSS Finset.univ (voronoiCluster Finset.univ τ₀) (colVec MX) θ₀ :=
      kmeansPartitionCost_le_partitionWCSS MX τ₀ θ₀
    have hP := isClusterPartition_voronoiCluster (S := (Finset.univ : Finset (Fin n)))
      (C := (Finset.univ : Finset (Fin 2))) (assign := τ₀) fun _ _ ↦ Finset.mem_univ _
    have hsum_wcss : partitionWCSS Finset.univ (voronoiCluster Finset.univ τ₀) (colVec MX) θ₀ =
        ∑ i : Fin n, ‖X i - θ₀ (τ₀ i)‖ ^ 2 := by
      calc partitionWCSS Finset.univ (voronoiCluster Finset.univ τ₀) (colVec MX) θ₀
          = ∑ k : Fin 2, ∑ i ∈ voronoiCluster Finset.univ τ₀ k, ‖X i - θ₀ k‖ ^ 2 := by
            simp only [partitionWCSS_apply, clusterWCSS_apply, hcolMX]
        _ = ∑ k : Fin 2, ∑ i ∈ voronoiCluster Finset.univ τ₀ k, ‖X i - θ₀ (τ₀ i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            rw [(mem_voronoiCluster_iff _ _ _ _).mp hi |>.2]
        _ = ∑ i : Fin n, ‖X i - θ₀ (τ₀ i)‖ ^ 2 := (hP.sum_biUnion _).symm
    have hterm (i : Fin n) : ‖X i - θ₀ (τ₀ i)‖ ^ 2 =
        (X i 0) ^ 2 + (X i 1) ^ 2 - (3 / 2 : ℝ) * |X i 0| + (9 / 16 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      by_cases h0 : 0 ≤ X i 0
      · simp [PiLp.sub_apply, θ₀, τ₀, h0, abs_of_nonneg h0]; ring
      · simp [PiLp.sub_apply, θ₀, τ₀, h0, abs_of_neg (not_le.mp h0)]; ring
    have hsum_tot : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i - θ₀ (τ₀ i)‖ ^ 2 =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i 0) ^ 2) + ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i 1) ^ 2) -
          (3 / 2 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0|) + (9 / 16 : ℝ) := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hn_pos.ne']
    have h0 := abs_le.mp (hX_prop.2.1 0)
    have h1 := abs_le.mp (hX_prop.2.1 1)
    have ha := hX_prop.2.2.2.2
    calc (n : ℝ)⁻¹ * kmeansPartitionCost MX τ₀
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i - θ₀ (τ₀ i)‖ ^ 2 := by
          rw [← hsum_wcss]; exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
      _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i 0) ^ 2) + ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i 1) ^ 2) -
            (3 / 2 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0|) + (9 / 16 : ℝ) := hsum_tot
      _ ≤ (1 + 1 / 100) + (1 + 1 / 100) - (3 / 2) * (3 / 4) + (9 / 16) := by linarith
      _ = 14575 / 10000 := by norm_num
  have hG_ub0 : kmeansPartitionCost G τ₀ ≤ (148665 / 100000 : ℝ) := by
    have hG := (kmeansPartitionCost_gram_bounds hn1 hX τ₀).2
    rw [div_eq_mul_inv, mul_assoc] at hG
    exact hG.trans (by linarith)
  have hsqrt_G0 : Real.sqrt (kmeansPartitionCost G τ₀) < (122 / 100 : ℝ) := by
    refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
    linarith
  let σHat := spectralEstPred (by decide : 0 < 2) w (adjMatrices 1 n e) X
  have hS2_opt : kmeansPartitionCost S₂ σHat ≤ kmeansPartitionCost S₂ τ₀ :=
    (isOptimalKMeansPartition_iff _ _).mp
      (spectralEstPred_isOptimal (by decide : 0 < 2) w (adjMatrices 1 n e) X) τ₀
  have hdiff1 := abs_le.mp (abs_sqrt_kmeansPartitionCost_sub_le G S₂ σHat)
  have hdiff2 := abs_le.mp (abs_sqrt_kmeansPartitionCost_sub_le S₂ G τ₀)
  have hS2G' : Matrix.matrixFrobNorm (G - S₂) ≤ 1 / 50 := by
    rw [← neg_sub S₂ G, Matrix.matrixFrobNorm_neg]; exact hFrob_S2G
  have hsqrt_G_hat : Real.sqrt (kmeansPartitionCost G σHat) < (126 / 100 : ℝ) := by
    have hrt : Real.sqrt (kmeansPartitionCost S₂ σHat) ≤
        Real.sqrt (kmeansPartitionCost S₂ τ₀) := Real.sqrt_le_sqrt hS2_opt
    linarith [hdiff1.2, hdiff2.2]
  have hG_hat_lt : kmeansPartitionCost G σHat < (15876 / 10000 : ℝ) := by
    have hnn := kmeansPartitionCost_nonneg G σHat
    have hsq := pow_lt_pow_left₀ hsqrt_G_hat (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt hnn] at hsq
    linarith
  -- Lower bound under ≤ 10⁻⁴ n misclassifications
  by_contra hnot
  have hbad_le : (misclassifiedCount perm σHat σ : ℝ) ≤ (1 / 10000 : ℝ) * n := not_lt.mp hnot
  have hσ_prop := hσ
  rw [ceGoodSigma_def] at hσ_prop
  let τ : Fin n → Fin 2 := perm ∘ σHat
  have hG_τ_eq : kmeansPartitionCost G τ = kmeansPartitionCost G σHat :=
    kmeansPartitionCost_comp_perm G perm σHat
  let C (k : Fin 2) : Finset (Fin n) := voronoiCluster Finset.univ τ k
  let Sk (k : Fin 2) : Finset (Fin n) := Finset.univ.filter fun i ↦ σ i = k
  let B : Finset (Fin n) := Finset.univ.filter fun i ↦ τ i ≠ σ i
  have hB_card : (B.card : ℝ) ≤ (1 / 10000 : ℝ) * n := by
    simpa only [B, τ, Function.comp_apply, misclassifiedCount_def] using hbad_le
  have hC_card (k : Fin 2) : (48 / 100 : ℝ) * n ≤ (C k).card := by
    have hsub : Sk k ⊆ C k ∪ B := by
      intro i hi
      simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hτi : τ i = σ i
      · exact Finset.mem_union_left _ (by simp [C, voronoiCluster_apply, hτi, hi])
      · exact Finset.mem_union_right _ (by simp [B, hτi])
    have hle : (Sk k).card ≤ (C k).card + B.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hσsz := abs_le.mp (hσ_prop.1 k)
    have hS_ge : (49 / 100 : ℝ) * n ≤ (Sk k).card := by
      have h' := hσsz.1
      rw [← div_eq_inv_mul] at h'
      have heq : (Sk k).card = (Finset.univ.filter fun i : Fin n ↦ σ i = k).card := rfl
      rw [← heq] at h'
      exact (le_div_iff₀ hn_pos).mp (by linarith)
    have hle' : ((Sk k).card : ℝ) ≤ (C k).card + B.card := by exact_mod_cast hle
    linarith
  have hC_ne (k : Fin 2) : (C k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h0 := hC_card k
    rw [he, Finset.card_empty, Nat.cast_zero] at h0
    linarith
  have hB_abs (r : Fin 2) : ∑ i ∈ B, |X i r| ≤ (11 / 1000 : ℝ) * n := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1 : ℝ)) (fun i ↦ |X i r|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsum_X : ∑ i ∈ B, (X i r) ^ 2 ≤ (101 / 100 : ℝ) * n := by
      calc ∑ i ∈ B, (X i r) ^ 2 ≤ ∑ i : Fin n, (X i r) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ ↦ sq_nonneg _
        _ ≤ (101 / 100 : ℝ) * n := by
            have h2 := (abs_le.mp (hX_prop.2.1 r)).2
            rw [← div_eq_inv_mul] at h2
            exact (div_le_iff₀ hn_pos).mp (by linarith)
    have hsq : (∑ i ∈ B, |X i r|) ^ 2 ≤ ((11 / 1000 : ℝ) * n) ^ 2 := by
      calc (∑ i ∈ B, |X i r|) ^ 2 ≤ (B.card : ℝ) * ∑ i ∈ B, (X i r) ^ 2 := hcs
        _ ≤ ((1 / 10000 : ℝ) * n) * ((101 / 100 : ℝ) * n) :=
            mul_le_mul hB_card hsum_X (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ ≤ ((11 / 1000 : ℝ) * n) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp hsq
  have hSk_sum (k r : Fin 2) : |∑ i ∈ Sk k, X i r| ≤ (25 / 1000 : ℝ) * n := by
    have heq : ∑ i ∈ Sk k, X i r =
        (∑ i : Fin n, ((if σ i = k then (1 : ℝ) else 0) - 1 / 2) * X i r) +
          (1 / 2 : ℝ) * ∑ i : Fin n, X i r := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hL : ∑ i ∈ Sk k, X i r = ∑ i : Fin n, if σ i = k then X i r else 0 := by
        simp [Sk, Finset.sum_filter]
      rw [hL]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have h1 : |∑ i : Fin n, ((if σ i = k then (1 : ℝ) else 0) - 1 / 2) * X i r| ≤
        (20 / 1000 : ℝ) * n := by
      have hσp := hσ_prop.2 k r
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← div_eq_inv_mul, div_le_iff₀ hn_pos] at hσp
      linarith
    have h2 : |∑ i : Fin n, X i r| ≤ (10 / 1000 : ℝ) * n := by
      have hXp := hX_prop.1 r
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← div_eq_inv_mul, div_le_iff₀ hn_pos] at hXp
      linarith
    rw [heq]
    calc |∑ i : Fin n, ((if σ i = k then (1 : ℝ) else 0) - 1 / 2) * X i r +
            (1 / 2 : ℝ) * ∑ i : Fin n, X i r|
        ≤ |∑ i : Fin n, ((if σ i = k then (1 : ℝ) else 0) - 1 / 2) * X i r| +
            |(1 / 2 : ℝ) * ∑ i : Fin n, X i r| := abs_add_le _ _
      _ = |∑ i : Fin n, ((if σ i = k then (1 : ℝ) else 0) - 1 / 2) * X i r| +
            (1 / 2 : ℝ) * |∑ i : Fin n, X i r| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (20 / 1000 : ℝ) * n + (1 / 2 : ℝ) * ((10 / 1000 : ℝ) * n) := by gcongr
      _ = (25 / 1000 : ℝ) * n := by ring
  have hCk_sum (k r : Fin 2) : |∑ i ∈ C k, X i r| ≤ (36 / 1000 : ℝ) * n := by
    have hdiff : ∑ i ∈ C k, X i r - ∑ i ∈ Sk k, X i r =
        (∑ i ∈ C k \ Sk k, X i r) - (∑ i ∈ Sk k \ C k, X i r) := by
      classical
      have hs (s : Finset (Fin n)) :
          ∑ i ∈ s, X i r = ∑ i : Fin n, if i ∈ s then X i r else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      rw [hs (C k), hs (Sk k), hs (C k \ Sk k), hs (Sk k \ C k),
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : i ∈ C k <;> by_cases h2 : i ∈ Sk k <;> simp [h1, h2]
    have hsub1 : C k \ Sk k ⊆ B := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      simp only [C, voronoiCluster_apply, Finset.mem_filter, Finset.mem_univ, true_and, Sk] at hi
      simp [B, hi.1, Ne.symm hi.2]
    have hsub2 : Sk k \ C k ⊆ B := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      simp only [C, voronoiCluster_apply, Finset.mem_filter, Finset.mem_univ, true_and, Sk] at hi
      simp [B, hi.1, hi.2]
    have hdisj : Disjoint (C k \ Sk k) (Sk k \ C k) := disjoint_sdiff_sdiff
    have hdiff_le : |∑ i ∈ C k, X i r - ∑ i ∈ Sk k, X i r| ≤ (11 / 1000 : ℝ) * n := by
      rw [hdiff]
      calc |∑ i ∈ C k \ Sk k, X i r - ∑ i ∈ Sk k \ C k, X i r|
          ≤ |∑ i ∈ C k \ Sk k, X i r| + |∑ i ∈ Sk k \ C k, X i r| := abs_sub _ _
        _ ≤ (∑ i ∈ C k \ Sk k, |X i r|) + (∑ i ∈ Sk k \ C k, |X i r|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ i ∈ (C k \ Sk k) ∪ (Sk k \ C k), |X i r| :=
            (Finset.sum_union hdisj).symm
        _ ≤ ∑ i ∈ B, |X i r| := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.union_subset hsub1 hsub2) fun _ _ _ ↦ abs_nonneg _
        _ ≤ (11 / 1000 : ℝ) * n := hB_abs r
    have htri : |∑ i ∈ C k, X i r| ≤ |∑ i ∈ C k, X i r - ∑ i ∈ Sk k, X i r| +
        |∑ i ∈ Sk k, X i r| := by
      simpa only [sub_add_cancel] using abs_add_le (∑ i ∈ C k, X i r - ∑ i ∈ Sk k, X i r)
        (∑ i ∈ Sk k, X i r)
    linarith [hSk_sum k r]
  have hCk_term (k : Fin 2) :
      clusterWCSS (C k) X ((C k).centroid ℝ X) =
        (∑ i ∈ C k, ‖X i‖ ^ 2) - ((C k).card : ℝ)⁻¹ * ‖∑ i ∈ C k, X i‖ ^ 2 := by
    have hpyth := clusterWCSS_eq_centroid_add (hC_ne k) X 0
    have h0 : clusterWCSS (C k) X 0 = ∑ i ∈ C k, ‖X i‖ ^ 2 := by
      simp [clusterWCSS_apply]
    have hcent : (C k).centroid ℝ X = ((C k).card : ℝ)⁻¹ • ∑ i ∈ C k, X i := by
      simpa using (C k).centroid_vsub_eq_smul_sum_vsub ℝ (p := X) (hC_ne k) 0
    have hcard_pos : (0 : ℝ) < (C k).card := Nat.cast_pos.mpr (hC_ne k).card_pos
    have hnorm : ((C k).card : ℝ) * ‖(C k).centroid ℝ X - 0‖ ^ 2 =
        ((C k).card : ℝ)⁻¹ * ‖∑ i ∈ C k, X i‖ ^ 2 := by
      rw [sub_zero, hcent, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcard_pos),
        mul_pow]
      field_simp [hcard_pos.ne']
    linarith
  have hCk_pen (k : Fin 2) :
      ((C k).card : ℝ)⁻¹ * ‖∑ i ∈ C k, X i‖ ^ 2 ≤ (54 / 10000 : ℝ) * n := by
    have hnorm_le : ‖∑ i ∈ C k, X i‖ ^ 2 ≤ (2592 / 1000000 : ℝ) * n ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hsum_apply (r : Fin 2) : (∑ i ∈ C k, X i) r = ∑ i ∈ C k, X i r := by
        induction C k using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hsum_apply 0, hsum_apply 1]
      have hq0 := pow_le_pow_left₀ (abs_nonneg _) (hCk_sum k 0) 2
      have hq1 := pow_le_pow_left₀ (abs_nonneg _) (hCk_sum k 1) 2
      rw [sq_abs] at hq0 hq1
      linarith
    have hinv_le : ((C k).card : ℝ)⁻¹ ≤ ((48 / 100 : ℝ) * n)⁻¹ :=
      inv_anti₀ (by positivity) (hC_card k)
    calc ((C k).card : ℝ)⁻¹ * ‖∑ i ∈ C k, X i‖ ^ 2
        ≤ ((48 / 100 : ℝ) * n)⁻¹ * ((2592 / 1000000 : ℝ) * n ^ 2) :=
          mul_le_mul hinv_le hnorm_le (sq_nonneg _) (by positivity)
      _ = (54 / 10000 : ℝ) * n := by field_simp [hn_pos.ne']; norm_num
  have hP := isClusterPartition_voronoiCluster (S := (Finset.univ : Finset (Fin n)))
    (C := (Finset.univ : Finset (Fin 2))) (assign := τ) fun _ _ ↦ Finset.mem_univ _
  have hsum_sq : ∑ i : Fin n, ‖X i‖ ^ 2 ≥ (198 / 100 : ℝ) * n := by
    have h0 : (99 / 100 : ℝ) * n ≤ ∑ i : Fin n, (X i 0) ^ 2 := by
      have h := (abs_le.mp (hX_prop.2.1 0)).1
      rw [← div_eq_inv_mul] at h
      exact (le_div_iff₀ hn_pos).mp (by linarith)
    have h1 : (99 / 100 : ℝ) * n ≤ ∑ i : Fin n, (X i 1) ^ 2 := by
      have h := (abs_le.mp (hX_prop.2.1 1)).1
      rw [← div_eq_inv_mul] at h
      exact (le_div_iff₀ hn_pos).mp (by linarith)
    have heq : ∑ i : Fin n, ‖X i‖ ^ 2 =
        (∑ i : Fin n, (X i 0) ^ 2) + ∑ i : Fin n, (X i 1) ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Finset.sum_add_distrib]
    linarith
  have hMX_lb : (19692 / 10000 : ℝ) * n ≤ kmeansPartitionCost MX τ := by
    rw [kmeansPartitionCost_def]; dsimp only; rw [partitionWCSS_apply]
    have hcolMX_fun : colVec MX = X := funext hcolMX
    rw [hcolMX_fun]
    change ∑ k : Fin 2, clusterWCSS (C k) X ((C k).centroid ℝ X) ≥ _
    simp_rw [hCk_term, Finset.sum_sub_distrib]
    have hsplit : ∑ k : Fin 2, ∑ i ∈ C k, ‖X i‖ ^ 2 = ∑ i : Fin n, ‖X i‖ ^ 2 :=
      (hP.sum_biUnion fun i ↦ ‖X i‖ ^ 2).symm
    have hpen_sum : ∑ k : Fin 2, ((C k).card : ℝ)⁻¹ * ‖∑ i ∈ C k, X i‖ ^ 2 ≤
        (108 / 10000 : ℝ) * n := by
      calc ∑ k : Fin 2, ((C k).card : ℝ)⁻¹ * ‖∑ i ∈ C k, X i‖ ^ 2
          ≤ ∑ _ : Fin 2, (54 / 10000 : ℝ) * n := Finset.sum_le_sum fun k _ ↦ hCk_pen k
        _ = (108 / 10000 : ℝ) * n := by simp; ring
    linarith
  have hG_lb : (1929816 / 1000000 : ℝ) ≤ kmeansPartitionCost G τ := by
    have h1 := (kmeansPartitionCost_gram_bounds hn1 hX τ).1
    calc (1929816 / 1000000 : ℝ) = (98 / 100 : ℝ) / n * ((19692 / 10000 : ℝ) * n) := by
          field_simp [hn_pos.ne']; norm_num
      _ ≤ (98 / 100 : ℝ) / n * kmeansPartitionCost MX τ :=
          mul_le_mul_of_nonneg_left hMX_lb (by positivity)
      _ ≤ kmeansPartitionCost G τ := h1
  linarith [hG_τ_eq, hG_hat_lt]

/-! ### 4. Event Probability Lower Bound and `spectralEstMisclassified` Lower Bound -/

private noncomputable def ceBadEvent (n : ℕ) : Set ((Fin 1 → ℝ) × CLSBMSpace 1 2 n 2) :=
  { p | p.1 ∈ ceWSmall n ∧ p.2.2.2 ∈ ceGoodX n ∧ p.2.1 ∈ ceGoodSigma n p.2.2.2 }

private lemma measurableSet_ceGoodSigma_prod (n : ℕ) :
    MeasurableSet { q : CLSBMSpace 1 2 n 2 | q.1 ∈ ceGoodSigma n q.2.2 } := by
  let S_σ (σ : Fin n → Fin 2) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    { X | σ ∈ ceGoodSigma n X }
  have hS_meas (σ : Fin n → Fin 2) : MeasurableSet (S_σ σ) := by
    have hc (i : Fin n) (r : Fin 2) :
        Measurable fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i r :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) r).measurable.comp (measurable_pi_apply i)
    have hm1 (k : Fin 2) : MeasurableSet
        { X : Fin n → EuclideanSpace ℝ (Fin 2) |
          |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ σ i = k).card : ℝ) - 1 / 2| ≤
            (1 / 100 : ℝ) } :=
      measurableSet_le measurable_const measurable_const
    have hm2 (k r : Fin 2) : MeasurableSet
        { X : Fin n → EuclideanSpace ℝ (Fin 2) |
          |(n : ℝ)⁻¹ * ∑ i : Fin n,
            ((if σ i = k then (1 : ℝ) else 0) - 1 / 2) * X i r| ≤ (1 / 50 : ℝ) } :=
      measurableSet_le (_root_.continuous_abs.measurable.comp (Measurable.const_mul
        (Finset.measurable_sum _ fun i _ ↦ (hc i r).const_mul _) _)) measurable_const
    have heq : S_σ σ =
        (⋂ k : Fin 2, { X | |(n : ℝ)⁻¹ *
          ((Finset.univ.filter fun i : Fin n ↦ σ i = k).card : ℝ) - 1 / 2| ≤ (1 / 100 : ℝ) }) ∩
        (⋂ k : Fin 2, ⋂ r : Fin 2, { X | |(n : ℝ)⁻¹ * ∑ i : Fin n,
          ((if σ i = k then (1 : ℝ) else 0) - 1 / 2) * X i r| ≤ (1 / 50 : ℝ) }) := by
      ext X; simp [S_σ, ceGoodSigma_def]
    rw [heq]
    exact (MeasurableSet.iInter hm1).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter (hm2 k))
  have hunion : { q : CLSBMSpace 1 2 n 2 | q.1 ∈ ceGoodSigma n q.2.2 } =
      ⋃ σ : Fin n → Fin 2, ({σ} : Set (Fin n → Fin 2)) ×ˢ (Set.univ ×ˢ S_σ σ) := by
    ext ⟨σ, e, X⟩; simp [S_σ]
  rw [hunion]
  exact MeasurableSet.iUnion fun σ ↦ (measurableSet_singleton σ).prod
    (MeasurableSet.univ.prod (hS_meas σ))

private lemma measurableSet_ceBadEvent (n : ℕ) : MeasurableSet (ceBadEvent n) := by
  have heq : ceBadEvent n = ceWSmall n ×ˢ
      ((Set.univ ×ˢ (Set.univ ×ˢ ceGoodX n)) ∩
        { q : CLSBMSpace 1 2 n 2 | q.1 ∈ ceGoodSigma n q.2.2 }) := by
    ext ⟨w, σ, e, X⟩; simp [ceBadEvent]
  rw [heq]
  exact (measurableSet_ceWSmall n).prod
    ((MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_ceGoodX n))).inter
      (measurableSet_ceGoodSigma_prod n))

private lemma spectralJointMeasure_ceBadEvent_ge {n : ℕ} (hn : 300000 ≤ n) :
    ENNReal.ofReal ((400 * (n : ℝ))⁻¹) ≤
      spectralJointMeasure (n := n) (isValidEdgeProb_ceP n) ceAlpha ceMu (ceBadEvent n) := by
  have := isProbabilityMeasure_clsbmMeasure (n := n) (isValidEdgeProb_ceP n)
    isValidAlpha_ceAlpha ceMu
  let G : Set (CLSBMSpace 1 2 n 2) :=
    { q | q.2.2 ∈ ceGoodX n ∧ q.1 ∈ ceGoodSigma n q.2.2 }
  have hGm : MeasurableSet G := by
    rw [show G = (Set.univ ×ˢ (Set.univ ×ˢ ceGoodX n)) ∩
        { q : CLSBMSpace 1 2 n 2 | q.1 ∈ ceGoodSigma n q.2.2 } by ext ⟨σ, e, X⟩; simp [G]]
    exact (MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_ceGoodX n))).inter
      (measurableSet_ceGoodSigma_prod n)
  have hprod : ceBadEvent n = ceWSmall n ×ˢ G := by
    ext ⟨w, q⟩; simp [ceBadEvent, G]
  have hmS (σ : Fin n → Fin 2) :
      MeasurableSet { X : Fin n → EuclideanSpace ℝ (Fin 2) | σ ∈ ceGoodSigma n X } := by
    have hm := (measurableSet_ceGoodSigma_prod n).preimage
      (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
        Measurable fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦
          (σ, (fun _ : UpperPair n ↦ (0 : Fin 2)), X))
    simpa using hm
  have hclsbm : ENNReal.ofReal (1 / 4 : ℝ) ≤
      clsbmMeasure (n := n) (isValidEdgeProb_ceP n) ceAlpha ceMu G := by
    rw [clsbmMeasure_apply (isValidEdgeProb_ceP n) ceAlpha ceMu hGm]
    have hattr (σ : Fin n → Fin 2) : attrCondMeasure ceMu σ = ceGaussN n := by
      rw [attrCondMeasure_def, ceGaussN_def, ceMu_def]; rfl
    have hPrior (σ : Fin n → Fin 2) :
        ENNReal.ofReal (∏ j : Fin n, ceAlpha (σ j)) = cePriorMeasure n {σ} := by
      rw [cePriorMeasure_def, Measure.pi_singleton,
        ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by norm_num [ceAlpha_def]]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), alphaPMF_apply]
    let f (σ : Fin n → Fin 2) (X : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
      (ceGoodX n ∩ { X | σ ∈ ceGoodSigma n X }).indicator 1 X
    have hf_meas (σ : Fin n → Fin 2) : Measurable (f σ) :=
      measurable_const.indicator ((measurableSet_ceGoodX n).inter (hmS σ))
    have hterm (σ : Fin n → Fin 2) :
        ((graphCondMeasure (isValidEdgeProb_ceP n) σ).prod (attrCondMeasure ceMu σ))
          { obs | (σ, obs) ∈ G } = ∫⁻ X, f σ X ∂(ceGaussN n) := by
      have hpre : { obs : (UpperPair n → Fin 2) × (Fin n → EuclideanSpace ℝ (Fin 2)) |
          (σ, obs) ∈ G } = Set.univ ×ˢ (ceGoodX n ∩ { X | σ ∈ ceGoodSigma n X }) := by
        ext ⟨e, X⟩; simp [G]
      rw [hpre, Measure.prod_prod, measure_univ, one_mul, hattr σ,
        ← lintegral_indicator_one ((measurableSet_ceGoodX n).inter (hmS σ))]
    simp_rw [hPrior, hterm]
    have h1 (σ : Fin n → Fin 2) :
        cePriorMeasure n {σ} * ∫⁻ X, f σ X ∂(ceGaussN n) =
          ∫⁻ X, cePriorMeasure n {σ} * f σ X ∂(ceGaussN n) :=
      (lintegral_const_mul _ (hf_meas σ)).symm
    simp_rw [h1]
    rw [← lintegral_finsetSum Finset.univ fun σ _ ↦ (hf_meas σ).const_mul _]
    have hpt : (ceGoodX n).indicator (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) ≤
        fun X ↦ ∑ σ : Fin n → Fin 2, cePriorMeasure n {σ} * f σ X := by
      intro X
      by_cases hX : X ∈ ceGoodX n
      · rw [Set.indicator_of_mem hX]
        have hsum_eq : ∑ σ : Fin n → Fin 2, cePriorMeasure n {σ} * f σ X =
            cePriorMeasure n (ceGoodSigma n X) := by
          classical
          have hterm_eq (σ : Fin n → Fin 2) :
              cePriorMeasure n {σ} * f σ X =
                if σ ∈ ceGoodSigma n X then cePriorMeasure n {σ} else 0 := by
            dsimp only [f]
            by_cases hσ : σ ∈ ceGoodSigma n X <;> simp [hX, hσ]
          simp_rw [hterm_eq, ← Finset.sum_filter]
          rw [← measure_biUnion_finset (fun σ₁ _ σ₂ _ hne ↦ by simp [hne])
            fun _ _ ↦ measurableSet_singleton _]
          congr 1; ext σ; simp
        calc ENNReal.ofReal (1 / 2)
            ≤ cePriorMeasure n (ceGoodSigma n X) := cePriorMeasure_ceGoodSigma_ge_half hn hX
          _ = ∑ σ : Fin n → Fin 2, cePriorMeasure n {σ} * f σ X := hsum_eq.symm
      · rw [Set.indicator_of_notMem hX]
        exact zero_le
    calc ENNReal.ofReal (1 / 4 : ℝ)
        = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * ceGaussN n (ceGoodX n) :=
          mul_le_mul_of_nonneg_left (ceGaussN_ceGoodX_ge_half hn) zero_le
      _ = ∫⁻ X, (ceGoodX n).indicator (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) X ∂(ceGaussN n) := by
          rw [lintegral_indicator (measurableSet_ceGoodX n), lintegral_const,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      _ ≤ ∫⁻ X, ∑ σ : Fin n → Fin 2, cePriorMeasure n {σ} * f σ X ∂(ceGaussN n) :=
          lintegral_mono hpt
  rw [spectralJointMeasure_def, hprod, Measure.prod_prod, weightMeasure_ceWSmall (by omega)]
  calc ENNReal.ofReal ((400 * (n : ℝ))⁻¹)
      = ENNReal.ofReal ((100 * (n : ℝ))⁻¹ * (1 / 4 : ℝ)) := by congr 1; ring
    _ = ENNReal.ofReal ((100 * (n : ℝ))⁻¹) * ENNReal.ofReal (1 / 4 : ℝ) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal ((100 * (n : ℝ))⁻¹) *
          clsbmMeasure (n := n) (isValidEdgeProb_ceP n) ceAlpha ceMu G :=
        mul_le_mul_of_nonneg_left hclsbm zero_le

/-- Explicit constant lower bound `spectralEstMisclassified ≥ 1 / 4000000` on the counterexample
model `(ceAlpha, ceP n, ceMu)` for all `n ≥ 300000`. -/
theorem spectralEstMisclassified_ceP_ge {n : ℕ} (hn : 300000 ≤ n) :
    (1 / 4000000 : ℝ) ≤
      spectralEstMisclassified (n := n) (by decide : 0 < 2)
        (isValidEdgeProb_ceP n) ceAlpha ceMu := by
  let μJ := spectralJointMeasure (n := n) (isValidEdgeProb_ceP n) ceAlpha ceMu
  have : IsProbabilityMeasure μJ :=
    isProbabilityMeasure_spectralJointMeasure (n := n) (isValidEdgeProb_ceP n)
      isValidAlpha_ceAlpha ceMu
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [spectralEstMisclassified_def]
  refine Finset.le_inf' _ _ fun perm _ ↦ ?_
  let f (p : (Fin 1 → ℝ) × CLSBMSpace 1 2 n 2) : ℝ :=
    (misclassifiedCount perm
      (spectralEstPred (by decide : 0 < 2) p.1 (adjMatrices 1 n p.2.2.1) p.2.2.2) p.2.1 : ℝ)
  have hf_int : Integrable f μJ := by
    refine Integrable.of_bound ?_ (n : ℝ) (Filter.Eventually.of_forall fun p ↦ ?_)
    · have hc : Measurable (fun q : (Fin n → Fin 2) × (Fin n → Fin 2) ↦
          (misclassifiedCount perm q.1 q.2 : ℝ)) :=
        measurable_from_top.comp (measurable_of_finite _)
      have hobs : Measurable (fun p : (Fin 1 → ℝ) × CLSBMSpace 1 2 n 2 ↦
          (spectralEstPred (by decide : 0 < 2) p.1 (adjMatrices 1 n p.2.2.1) p.2.2.2, p.2.1)) :=
        ((measurable_spectralEstPred (by decide : 0 < 2)).comp
          (measurable_fst.prodMk
            (((measurable_adjMatrices 1 n).comp (by fun_prop)).prodMk (by fun_prop)))).prodMk
          (by fun_prop)
      exact (hc.comp hobs).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast misclassifiedCount_le perm _ _
  have hf_nn : 0 ≤ᵐ[μJ] f := Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
  have hmark := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int ((1 / 10000 : ℝ) * n)
  rw [Measure.real_def] at hmark
  have hsub : ceBadEvent n ⊆ { p | (1 / 10000 : ℝ) * n ≤ f p } := fun p hp ↦
    (ce_badEvent_misclassified_gt hn hp.1 p.2.2.1 hp.2.1 hp.2.2 perm).le
  have hmeas_ge : (400 * (n : ℝ))⁻¹ ≤ (μJ { p | (1 / 10000 : ℝ) * n ≤ f p }).toReal := by
    have hle := (spectralJointMeasure_ceBadEvent_ge hn).trans (measure_mono hsub)
    have hto := ENNReal.toReal_mono (measure_ne_top μJ _) hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  calc (1 / 4000000 : ℝ) = ((1 / 10000 : ℝ) * n) * (400 * (n : ℝ))⁻¹ := by
        field_simp [hn_pos.ne']; norm_num
    _ ≤ ((1 / 10000 : ℝ) * n) * (μJ { p | (1 / 10000 : ℝ) * n ≤ f p }).toReal :=
        mul_le_mul_of_nonneg_left hmeas_ge (by positivity)
    _ ≤ ∫ p, f p ∂μJ := hmark

/-! ### 5. Counterexample Package and Refutation of `lem:spec` -/

/-- Counterexample package witnessing that `(ceAlpha, ceP, ceMu, ceS)` satisfies all standing and
asymptotic hypotheses of `thm:main` and `lem:spec` (`main.tex:522-528`) while
`spectralEstMisclassified ≥ 1 / 4000000` for all `n ≥ 300000`, refuting both
`s(σ̄) ≲ K / (n · SNR)` and `s(σ̄) = o(1)`. -/
theorem lem_spec_counterexample_lower_bound :
    ∃ (K L d : ℕ) (hK : 2 ≤ K) (_hL : 1 ≤ L) (_hd : 1 ≤ d) (α : Fin K → ℝ)
      (P : ℕ → Fin K → Fin K → Fin (L + 1) → ℝ) (hP : ∀ n, IsValidEdgeProb (P n))
      (μ : ℕ → Fin K → EuclideanSpace ℝ (Fin d)) (η₁ : ℝ) (η₂ s : ℕ → ℝ),
      IsValidAlpha α ∧
      (∀ n, Assumption1 (P n) (μ n) η₁ (η₂ n)) ∧
      Tendsto (fun (n : ℕ) ↦ (n : ℝ) * @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n))
        atTop atTop ∧
      Tendsto (fun n ↦ @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ η₂ n / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < s n) ∧
      Tendsto (fun n ↦ s n / (n : ℝ)) atTop (𝓝 0) ∧
      Filter.limsup (fun n ↦
        ((misclassificationRate (n := n) (hP n) α (μ n) / s n : ℝ) : EReal)) atTop ≤ 1 ∧
      Tendsto (fun (n : ℕ) ↦ @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n) / (Real.log n / n))
        atTop atTop ∧
      Tendsto (fun (n : ℕ) ↦ (n : ℝ) * spectralSNR hK (P n) (μ n) n) atTop atTop ∧
      (∀ {n : ℕ}, 300000 ≤ n →
        (1 / 4000000 : ℝ) ≤
          spectralEstMisclassified (n := n) (by omega : 0 < K) (hP n) α (μ n)) ∧
      (¬ ∃ C : ℝ, ∀ᶠ (n : ℕ) in atTop,
        spectralEstMisclassified (n := n) (by omega : 0 < K) (hP n) α (μ n) ≤
          C * ((K : ℝ) / ((n : ℝ) * spectralSNR hK (P n) (μ n) n))) ∧
      ¬ Tendsto (fun n ↦ spectralEstMisclassified (n := n) (by omega : 0 < K) (hP n) α (μ n))
        atTop (𝓝 0) := by
  refine ⟨2, 1, 2, by decide, by decide, by decide, ceAlpha, ceP, isValidEdgeProb_ceP,
    fun _ ↦ ceMu, 2, fun _ ↦ 1, ceS, isValidAlpha_ceAlpha, fun n ↦ assumption1_ceP n,
    tendsto_ceP_mul_n, tendsto_ceP_zero,
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_, tendsto_ceS_div_n,
    ce_misclassificationRate_limsup_le, tendsto_ceP_div_log_div_n, tendsto_n_mul_spectralSNR_ceP,
    fun hn ↦ spectralEstMisclassified_ceP_ge hn, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [ceS_def]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  · rintro ⟨C, hC⟩
    have hzero : Tendsto (fun n : ℕ ↦
        C * ((2 : ℝ) / ((n : ℝ) * spectralSNR (by decide : 2 ≤ 2) (ceP n) ceMu n)))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_const_nhds.div_atTop tendsto_n_mul_spectralSNR_ceP)
    have hlt := (hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4000000)))
    obtain ⟨n, hn3, hnC, hnlt⟩ :=
      ((eventually_ge_atTop 300000).and (hC.and hlt)).exists
    have hge := spectralEstMisclassified_ceP_ge hn3
    linarith
  · intro ht
    have hlt := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4000000))
    obtain ⟨n, hn3, hnlt⟩ := ((eventually_ge_atTop 300000).and hlt).exists
    have hge := spectralEstMisclassified_ceP_ge hn3
    linarith

/-- Direct refutation of Lemma 1 (`lem:spec`, `main.tex:522-528`, `arXiv:2501.11139v3`) under all
standing and asymptotic hypotheses of `thm:main` and `lem:spec`, using only standard Lean
axioms. -/
theorem lem_spec_disproof :
    ¬ (∀ (K L d : ℕ) (hK : 2 ≤ K) (_hL : 1 ≤ L) (_hd : 1 ≤ d) (α : Fin K → ℝ)
      (P : ℕ → Fin K → Fin K → Fin (L + 1) → ℝ) (hP : ∀ n, IsValidEdgeProb (P n))
      (μ : ℕ → Fin K → EuclideanSpace ℝ (Fin d)) (η₁ : ℝ) (η₂ s : ℕ → ℝ),
      IsValidAlpha α →
      (∀ n, Assumption1 (P n) (μ n) η₁ (η₂ n)) →
      Tendsto (fun (n : ℕ) ↦ (n : ℝ) * @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n))
        atTop atTop →
      Tendsto (fun n ↦ @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ η₂ n / (n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, 0 < s n) →
      Tendsto (fun n ↦ s n / (n : ℝ)) atTop (𝓝 0) →
      Filter.limsup (fun n ↦
        ((misclassificationRate (n := n) (hP n) α (μ n) / s n : ℝ) : EReal)) atTop ≤ 1 →
      Tendsto (fun (n : ℕ) ↦ @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n) / (Real.log n / n))
        atTop atTop →
      Tendsto (fun (n : ℕ) ↦ (n : ℝ) * spectralSNR hK (P n) (μ n) n) atTop atTop →
      (∃ C : ℝ, ∀ᶠ (n : ℕ) in atTop,
        spectralEstMisclassified (n := n) (by omega : 0 < K) (hP n) α (μ n) ≤
          C * ((K : ℝ) / ((n : ℝ) * spectralSNR hK (P n) (μ n) n))) ∨
      Tendsto (fun n ↦ spectralEstMisclassified (n := n) (by omega : 0 < K) (hP n) α (μ n))
        atTop (𝓝 0)) := by
  intro hspec
  obtain ⟨K, L, d, hK, hL, hd, α, P, hP, μ, η₁, η₂, s, hα, hA, hpm, hp0, hη, hspos, hssub,
    hlim, hlog, hsnr, _, hnotC, hnot0⟩ := lem_spec_counterexample_lower_bound
  rcases hspec K L d hK hL hd α P hP μ η₁ η₂ s hα hA hpm hp0 hη hspos hssub hlim hlog hsnr
    with hC | h0
  · exact hnotC hC
  · exact hnot0 h0

/-- Non-vacuity witness showing all standing and asymptotic hypotheses of `lem_spec_disproof`
are jointly inhabited on a concrete CLSBM model sequence. -/
theorem lem_spec_standing_hypotheses_nonvacuous :
    ∃ (K L d : ℕ) (hK : 2 ≤ K) (_hL : 1 ≤ L) (_hd : 1 ≤ d) (α : Fin K → ℝ)
      (P : ℕ → Fin K → Fin K → Fin (L + 1) → ℝ) (_hP : ∀ n, IsValidEdgeProb (P n))
      (μ : ℕ → Fin K → EuclideanSpace ℝ (Fin d)) (η₁ : ℝ) (η₂ s : ℕ → ℝ),
      IsValidAlpha α ∧
      (∀ n, Assumption1 (P n) (μ n) η₁ (η₂ n)) ∧
      Tendsto (fun (n : ℕ) ↦ (n : ℝ) * @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n))
        atTop atTop ∧
      Tendsto (fun n ↦ @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ η₂ n / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < s n) ∧
      Tendsto (fun n ↦ s n / (n : ℝ)) atTop (𝓝 0) ∧
      Filter.limsup (fun n ↦
        ((misclassificationRate (n := n) (_hP n) α (μ n) / s n : ℝ) : EReal)) atTop ≤ 1 ∧
      Tendsto (fun (n : ℕ) ↦ @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n) / (Real.log n / n))
        atTop atTop ∧
      Tendsto (fun (n : ℕ) ↦ (n : ℝ) * spectralSNR hK (P n) (μ n) n) atTop atTop := by
  obtain ⟨K, L, d, hK, hL, hd, α, P, hP, μ, η₁, η₂, s, hα, hA, hpm, hp0, hη, hspos, hssub,
    hlim, hlog, hsnr, _⟩ := lem_spec_counterexample_lower_bound
  exact ⟨K, L, d, hK, hL, hd, α, P, hP, μ, η₁, η₂, s, hα, hA, hpm, hp0, hη, hspos, hssub,
    hlim, hlog, hsnr⟩

end Papers.arxiv_2501_11139

