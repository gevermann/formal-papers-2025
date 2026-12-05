

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Morotti, Davide Evangelista, Andrea
   Sebastiani, Elena Loli Piccolomini, "Adaptive Weighted Total Variation boosted by learning
   techniques in few-view tomographic imaging", arXiv:2501.09845v1,
   https://arxiv.org/abs/2501.09845v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09845.Existence

/-!
# Stability of Adaptive Weighted Total Variation Reconstruction

Noise stability, reconstructor stability, ray-recession boundedness of minimizer sequences, and
loss-driven convergence corollaries for the adaptive weighted TV variational model
(`arXiv:2501.09845v1`, Sections 2.2, 3 and Appendix A.4--A.7).

## Main declarations

* `Papers.arxiv_2501_09845.weightedTVObj_le_weightedTVObj_noise` — data-perturbation
  comparison inequality (Lemma 7).
* `Papers.arxiv_2501_09845.isBounded_range_of_mem_minimizerSet`,
  `Papers.arxiv_2501_09845.isBounded_range_of_mem_minimizerSet_noise`,
  `Papers.arxiv_2501_09845.isBounded_range_of_mem_minimizerSet_reconstructor` —
  ray-recession boundedness of minimizer sequences (Lemma 8, Lemma 10).
* `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_mem_minimizerSet_noise`,
  `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_mem_minimizerSet_noise_reconstructor`,
  `Papers.arxiv_2501_09845.tendsto_of_mem_minimizerSet_noise_of_eq_singleton` — noise
  stability (Theorem 3).
* `Papers.arxiv_2501_09845.weightedTVObj_le_weightedTVObj_reconstructor` —
  reconstructor-perturbation comparison inequality (Lemma 9).
* `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_tendsto_gradMag`,
  `Papers.arxiv_2501_09845.tendsto_of_tendsto_gradMag_of_eq_singleton`,
  `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_tendsto_reconstructor_apply`,
  `Papers.arxiv_2501_09845.tendsto_of_tendsto_reconstructor_apply_of_eq_singleton`,
  `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_mem_minimizerSet_reconstructor`,
  `Papers.arxiv_2501_09845.tendsto_of_mem_minimizerSet_reconstructor_of_eq_singleton`,
  `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_mem_minimizerSet_reconstructor_grad`,
  `Papers.arxiv_2501_09845.tendsto_of_mem_minimizerSet_reconstructor_grad_of_eq_singleton`,
  `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_tendsto_gt`,
  `Papers.arxiv_2501_09845.tendsto_of_tendsto_gt_of_eq_singleton`,
  `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_tendsto_loss`,
  `Papers.arxiv_2501_09845.tendsto_of_tendsto_loss_of_eq_singleton` — reconstructor
  stability and supervised image and gradient loss convergence corollaries
  (Theorem 4, Corollary 1, Corollary 2, Equations (2.12)--(2.13)).

## Source correspondence

* Section 2.2 (`3_our-proposal.tex`): Equations (2.12) (`imageLoss`) and (2.13) (`gradLoss`).
* Section 3 (`4_well-posedness.tex`): Lemma 7, Lemma 8, Theorem 3, Lemma 9, Lemma 10,
  Theorem 4, Corollary 1, and Corollary 2.
* Appendix A (`7_appendix_proof.tex`): Appendix A.4--A.7 proofs of Lemmas 7--10.

## Implementation notes

* Lemmas 8 and 10 (Appendix A.5 and A.7): boundedness is proved via a ray-recession contradiction
  using Assumption (A.1), holding for all `p : ℝ` and arbitrary `(Ψ_k)` with bounded `(y_k)`.
* Theorem 4 and Corollary 1: the theorems include `y ∈ consistentDataSet K δ` so that uniform
  convergence on `Y^δ` controls `Ψ_k(y)`, avoiding `Real.sSup` on the unbounded domain.
* Theorems 3--4 and Corollaries 1--2: unconditional subsequence convergence into `minimizerSet`
  is proved alongside full-sequence convergence under the explicit singleton-limit hypothesis
  `minimizerSet = {xStar}`, generalized to all `p : ℝ`, `ContinuousAt Ψ y₀`, and vanishing
  supervised `imageLoss` / `gradLoss`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2501_09845

section ComparisonInequalities

private lemma weightedTVReg_le_weightedTVReg_sub {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ)
    (Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedTVReg D_h D_v η p Ψ₁ y₁ x ≤
      weightedTVReg D_h D_v η p Ψ₂ y₂ x +
        (∑ i : Fin n,
          |adaptiveWeights D_h D_v η p (Ψ₁ y₁) i - adaptiveWeights D_h D_v η p (Ψ₂ y₂) i|) *
            tvFunctional D_h D_v x := by
  rw [weightedTVReg_def, weightedTVReg_def, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hg : 0 ≤ gradMag D_h D_v x i := gradMag_nonneg D_h D_v x i
  have hw₁ : 0 ≤ adaptiveWeights D_h D_v η p (Ψ₁ y₁) i :=
    adaptiveWeights_nonneg D_h D_v hη p (Ψ₁ y₁) i
  have hw₂ : 0 ≤ adaptiveWeights D_h D_v η p (Ψ₂ y₂) i :=
    adaptiveWeights_nonneg D_h D_v hη p (Ψ₂ y₂) i
  have hsplit :
      adaptiveWeights D_h D_v η p (Ψ₁ y₁) i * gradMag D_h D_v x i =
        adaptiveWeights D_h D_v η p (Ψ₂ y₂) i * gradMag D_h D_v x i +
          (adaptiveWeights D_h D_v η p (Ψ₁ y₁) i -
            adaptiveWeights D_h D_v η p (Ψ₂ y₂) i) * gradMag D_h D_v x i := by
    ring
  have htri :
      |adaptiveWeights D_h D_v η p (Ψ₁ y₁) i * gradMag D_h D_v x i| ≤
        |adaptiveWeights D_h D_v η p (Ψ₂ y₂) i * gradMag D_h D_v x i| +
          |(adaptiveWeights D_h D_v η p (Ψ₁ y₁) i -
            adaptiveWeights D_h D_v η p (Ψ₂ y₂) i) * gradMag D_h D_v x i| := by
    rw [hsplit]
    exact abs_add_le _ _
  rw [abs_of_nonneg (mul_nonneg hw₁ hg), abs_of_nonneg (mul_nonneg hw₂ hg), abs_mul,
    abs_of_nonneg hg] at htri
  have hle_tv : gradMag D_h D_v x i ≤ tvFunctional D_h D_v x := by
    rw [tvFunctional_def]
    exact Finset.single_le_sum (fun j _ ↦ gradMag_nonneg D_h D_v x j) (Finset.mem_univ i)
  calc
    adaptiveWeights D_h D_v η p (Ψ₁ y₁) i * gradMag D_h D_v x i
        ≤ adaptiveWeights D_h D_v η p (Ψ₂ y₂) i * gradMag D_h D_v x i +
            |adaptiveWeights D_h D_v η p (Ψ₁ y₁) i -
              adaptiveWeights D_h D_v η p (Ψ₂ y₂) i| * gradMag D_h D_v x i := htri
    _ ≤ adaptiveWeights D_h D_v η p (Ψ₂ y₂) i * gradMag D_h D_v x i +
          |adaptiveWeights D_h D_v η p (Ψ₁ y₁) i -
            adaptiveWeights D_h D_v η p (Ψ₂ y₂) i| * tvFunctional D_h D_v x := by
      gcongr

/-- Data-perturbation comparison inequality for `weightedTVObj` when `0 < η` and `0 ≤ lam`. -/
theorem weightedTVObj_le_weightedTVObj_noise {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedTVObj K D_h D_v η p lam Ψ y₁ x ≤
      2 * weightedTVObj K D_h D_v η p lam Ψ y₂ x + 2 * ‖y₁ - y₂‖ ^ 2 +
        lam * (∑ i : Fin n,
          |adaptiveWeights D_h D_v η p (Ψ y₁) i - adaptiveWeights D_h D_v η p (Ψ y₂) i|) *
            tvFunctional D_h D_v x := by
  have hnorm_tri : ‖K x - y₁‖ ≤ ‖K x - y₂‖ + ‖y₁ - y₂‖ := by
    calc
      ‖K x - y₁‖ = ‖(K x - y₂) + (y₂ - y₁)‖ := by congr 1; abel
      _ ≤ ‖K x - y₂‖ + ‖y₂ - y₁‖ := norm_add_le _ _
      _ = ‖K x - y₂‖ + ‖y₁ - y₂‖ := by rw [norm_sub_rev y₂ y₁]
  have hfid : ‖K x - y₁‖ ^ 2 ≤ 2 * ‖K x - y₂‖ ^ 2 + 2 * ‖y₁ - y₂‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_tri 2
    nlinarith [sq_nonneg (‖K x - y₂‖ - ‖y₁ - y₂‖)]
  have hreg := mul_le_mul_of_nonneg_left
    (weightedTVReg_le_weightedTVReg_sub D_h D_v hη p Ψ Ψ y₁ y₂ x) hlam
  have hreg_nonneg : 0 ≤ lam * weightedTVReg D_h D_v η p Ψ y₂ x :=
    mul_nonneg hlam (weightedTVReg_nonneg D_h D_v hη p Ψ y₂ x)
  rw [weightedTVObj_def, weightedTVObj_def]
  linarith

/-- Reconstructor-perturbation comparison inequality for `weightedTVObj` when `0 < η` and
`0 ≤ lam`. -/
theorem weightedTVObj_le_weightedTVObj_reconstructor {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (p : ℝ)
    (Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedTVObj K D_h D_v η p lam Ψ₁ y x ≤
      weightedTVObj K D_h D_v η p lam Ψ₂ y x +
        lam * (∑ i : Fin n,
          |adaptiveWeights D_h D_v η p (Ψ₁ y) i - adaptiveWeights D_h D_v η p (Ψ₂ y) i|) *
            tvFunctional D_h D_v x := by
  have hreg := mul_le_mul_of_nonneg_left
    (weightedTVReg_le_weightedTVReg_sub D_h D_v hη p Ψ₁ Ψ₂ y y x) hlam
  rw [weightedTVObj_def, weightedTVObj_def]
  linarith

end ComparisonInequalities

section Boundedness

private lemma exists_strictMono_norm_ge {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} (hnbd : ¬ Bornology.IsBounded (Set.range x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖x (φ k)‖ := by
  have hstep : ∀ (N : ℕ) (C : ℝ), ∃ k ≥ N, C < ‖x k‖ := by
    intro N C
    by_contra hle
    push Not at hle
    refine hnbd (isBounded_iff_forall_norm_le.2
      ⟨max C (∑ j ∈ Finset.range N, ‖x j‖), ?_⟩)
    rintro z ⟨k, rfl⟩
    by_cases hk : k < N
    · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j))
        (Finset.mem_range.2 hk)).trans (le_max_right _ _)
    · exact (hle k (not_lt.1 hk)).trans (le_max_left _ _)
  classical
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 1))
    (fun k prev ↦ Classical.choose (hstep (prev + 1) ((k : ℝ) + 2)))
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    exact Nat.lt_of_succ_le (Classical.choose_spec (hstep (φ k + 1) ((k : ℝ) + 2))).1
  have hφ_norm : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖x (φ k)‖ := by
    intro k
    cases k with
    | zero =>
      simpa [φ] using (Classical.choose_spec (hstep 0 1)).2.le
    | succ k =>
      have hgt := (Classical.choose_spec (hstep (φ k + 1) ((k : ℝ) + 2))).2
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      exact hgt.le
  exact ⟨φ, hφ_mono, hφ_norm⟩

private lemma recession_dir_mem_ker_and_cone {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy : Bornology.IsBounded (Set.range y))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) (y k))
    {sub : ℕ → ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hx_pos : ∀ k, 0 < ‖x (sub k)‖)
    (hsub_atTop : Tendsto (fun k ↦ ‖x (sub k)‖) atTop atTop)
    (hunit_tend : Tendsto (fun k ↦ ‖x (sub k)‖⁻¹ • x (sub k)) atTop (𝓝 v)) :
    v ∈ nonnegCone n ∧ v ∈ LinearMap.ker K := by
  have hu_cone : ∀ k, ‖x (sub k)‖⁻¹ • x (sub k) ∈ nonnegCone n := fun k ↦
    smul_mem_nonnegCone (inv_nonneg.2 (hx_pos k).le)
      ((mem_minimizerSet_iff K D_h D_v η p lam (Ψ (sub k)) (y (sub k))).1 (hx (sub k))).1
  have hv_cone : v ∈ nonnegCone n :=
    (isClosed_nonnegCone n).mem_of_tendsto hunit_tend (Eventually.of_forall hu_cone)
  obtain ⟨Ry, hRy⟩ := isBounded_iff_forall_norm_le.1 hy
  let R : ℝ := max Ry 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hy_bound : ∀ k, ‖y k‖ ≤ R := fun k ↦ (hRy (y k) ⟨k, rfl⟩).trans (le_max_left _ _)
  have hK_bound : ∀ k, ‖K (x (sub k))‖ ≤ 2 * R := by
    intro k
    have hmin :
        weightedTVObj K D_h D_v η p lam (Ψ (sub k)) (y (sub k)) (x (sub k)) ≤
          weightedTVObj K D_h D_v η p lam (Ψ (sub k)) (y (sub k)) 0 :=
      ((mem_minimizerSet_iff K D_h D_v η p lam (Ψ (sub k)) (y (sub k))).1
        (hx (sub k))).2 (zero_mem_nonnegCone n)
    rw [weightedTVObj_def, weightedTVObj_def, map_zero, zero_sub, norm_neg,
      weightedTVReg_zero, mul_zero, add_zero] at hmin
    have hreg_nn : 0 ≤ lam * weightedTVReg D_h D_v η p (Ψ (sub k)) (y (sub k)) (x (sub k)) :=
      mul_nonneg hlam.le (weightedTVReg_nonneg D_h D_v hη p (Ψ (sub k)) (y (sub k)) (x (sub k)))
    have hsq : ‖K (x (sub k)) - y (sub k)‖ ^ 2 ≤ R ^ 2 := by
      have hy_sq : ‖y (sub k)‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hy_bound (sub k)) 2
      linarith
    have hdiff : ‖K (x (sub k)) - y (sub k)‖ ≤ R := by
      nlinarith [norm_nonneg (K (x (sub k)) - y (sub k)), hR_nonneg]
    calc
      ‖K (x (sub k))‖ = ‖(K (x (sub k)) - y (sub k)) + y (sub k)‖ := by congr 1; abel
      _ ≤ ‖K (x (sub k)) - y (sub k)‖ + ‖y (sub k)‖ := norm_add_le _ _
      _ ≤ R + R := add_le_add hdiff (hy_bound (sub k))
      _ = 2 * R := by ring
  have hKu_norm_le : ∀ k, ‖K (‖x (sub k)‖⁻¹ • x (sub k))‖ ≤ (2 * R) / ‖x (sub k)‖ := by
    intro k
    have hpos := hx_pos k
    calc
      ‖K (‖x (sub k)‖⁻¹ • x (sub k))‖ = ‖x (sub k)‖⁻¹ * ‖K (x (sub k))‖ := by
        simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hpos.le)]
      _ ≤ ‖x (sub k)‖⁻¹ * (2 * R) :=
        mul_le_mul_of_nonneg_left (hK_bound k) (inv_nonneg.2 hpos.le)
      _ = (2 * R) / ‖x (sub k)‖ := by rw [div_eq_inv_mul]
  have hKu_zero : Tendsto (fun k ↦ K (‖x (sub k)‖⁻¹ • x (sub k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hsub_atTop.const_div_atTop (2 * R)) (fun _ ↦ norm_nonneg _) hKu_norm_le
  have hKu_v : Tendsto (fun k ↦ K (‖x (sub k)‖⁻¹ • x (sub k))) atTop (𝓝 (K v)) :=
    (K.continuous_of_finiteDimensional.tendsto v).comp hunit_tend
  exact ⟨hv_cone, LinearMap.mem_ker.2 (tendsto_nhds_unique hKu_v hKu_zero)⟩

private lemma recession_perturbation_decreases_grad {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {x_sub : ℕ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hx_cone : ∀ k, x_sub k ∈ nonnegCone n)
    (hx_pos : ∀ k, 0 < ‖x_sub k‖)
    (hunit_tend : Tendsto (fun k ↦ ‖x_sub k‖⁻¹ • x_sub k) atTop (𝓝 v))
    (hv_cone : v ∈ nonnegCone n) {i₀ : Fin n} (hi₀ : 0 < gradMag D_h D_v v i₀) :
    let x' := fun k ↦ x_sub k - (‖x_sub k‖ / 2) • v
    ∃ k : ℕ, x' k ∈ nonnegCone n ∧
      (∀ i : Fin n, gradMag D_h D_v (x' k) i ≤ gradMag D_h D_v (x_sub k) i) ∧
      gradMag D_h D_v (x' k) i₀ < gradMag D_h D_v (x_sub k) i₀ := by
  intro x'
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x_sub k‖⁻¹ • x_sub k
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ u k - (1 / 2 : ℝ) • v
  have hx'_cone : ∀ᶠ k in atTop, x' k ∈ nonnegCone n := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    have hvi_nn : 0 ≤ v i := (mem_nonnegCone_iff.1 hv_cone) i
    rcases eq_or_lt_of_le hvi_nn with hvi0 | hvi_pos
    · exact Eventually.of_forall fun k ↦ by simpa [x', ← hvi0] using hx_cone k i
    · have hu_i : Tendsto (fun k ↦ u k i) atTop (𝓝 (v i)) :=
        ((EuclideanSpace.proj i).continuous.tendsto v).comp hunit_tend
      refine (hu_i.eventually (Ioi_mem_nhds (half_lt_self hvi_pos))).mono fun k hk ↦ ?_
      have hpos := hx_pos k
      have hmul : 0 < ‖x_sub k‖ * (u k i - v i / 2) := mul_pos hpos (sub_pos.2 hk)
      have heq : ‖x_sub k‖ * (u k i - v i / 2) = x' k i := by
        simp only [x', u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hpos.ne']
      exact heq ▸ hmul.le
  have hw_tend : Tendsto w atTop (𝓝 ((1 / 2 : ℝ) • v)) := by
    have hhalf : v - (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • v := by ext i; simp; ring
    rw [← hhalf]
    exact hunit_tend.sub tendsto_const_nhds
  have hx'_smul : ∀ k, x' k = ‖x_sub k‖ • w k := fun k ↦ by
    have hpos := hx_pos k
    ext i
    simp only [x', w, u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hpos.ne']
  have hx_smul : ∀ k, x_sub k = ‖x_sub k‖ • u k := fun k ↦ by
    have hpos := hx_pos k
    ext i
    simp only [u, PiLp.smul_apply, smul_eq_mul]
    field_simp [hpos.ne']
  have hgrad_lt : ∀ i : Fin n, 0 < gradMag D_h D_v v i →
      ∀ᶠ k in atTop, gradMag D_h D_v (x' k) i < gradMag D_h D_v (x_sub k) i := by
    intro i hi
    have h1 : Tendsto (fun k ↦ gradMag D_h D_v (w k) i) atTop
        (𝓝 ((1 / 2 : ℝ) * gradMag D_h D_v v i)) := by
      have hlim := ((EuclideanSpace.proj i).continuous.comp
        (continuous_gradMag D_h D_v)).tendsto ((1 / 2 : ℝ) • v) |>.comp hw_tend
      have hval : gradMag D_h D_v ((1 / 2 : ℝ) • v) i = (1 / 2 : ℝ) * gradMag D_h D_v v i := by
        rw [gradMag_smul, abs_of_nonneg (by norm_num)]
      exact hval ▸ hlim
    have h2 : Tendsto (fun k ↦ gradMag D_h D_v (u k) i) atTop (𝓝 (gradMag D_h D_v v i)) :=
      ((EuclideanSpace.proj i).continuous.comp (continuous_gradMag D_h D_v)).tendsto v |>.comp
        hunit_tend
    refine (h1.eventually_lt h2 (by linarith)).mono fun k hk ↦ ?_
    have hpos := hx_pos k
    have hx'_mag : gradMag D_h D_v (x' k) i = ‖x_sub k‖ * gradMag D_h D_v (w k) i := by
      rw [hx'_smul k, gradMag_smul, abs_of_pos hpos]
    have hx_mag : gradMag D_h D_v (x_sub k) i = ‖x_sub k‖ * gradMag D_h D_v (u k) i := by
      conv_lhs => rw [hx_smul k]
      rw [gradMag_smul, abs_of_pos hpos]
    rw [hx'_mag, hx_mag]
    exact mul_lt_mul_of_pos_left hk hpos
  have hgrad_le :
      ∀ᶠ k in atTop, ∀ i : Fin n, gradMag D_h D_v (x' k) i ≤ gradMag D_h D_v (x_sub k) i := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    rcases eq_or_lt_of_le (gradMag_nonneg D_h D_v v i) with hgi0 | hgi_pos
    · refine Eventually.of_forall fun k ↦ ?_
      obtain ⟨hDh, hDv⟩ := (gradMag_eq_zero_iff D_h D_v).1 hgi0.symm
      rw [gradMag_apply, gradMag_apply]
      have hDh_eq : D_h (x' k) i = D_h (x_sub k) i := by simp [x', map_sub, map_smul, hDh]
      have hDv_eq : D_v (x' k) i = D_v (x_sub k) i := by simp [x', map_sub, map_smul, hDv]
      rw [hDh_eq, hDv_eq]
    · exact (hgrad_lt i hgi_pos).mono fun _ hk ↦ hk.le
  exact (hx'_cone.and (hgrad_le.and (hgrad_lt i₀ hi₀))).exists

/-- Ray-recession boundedness for arbitrary sequences of minimizers `x k` with bounded
observations `y k` and arbitrary reconstructors `Ψ k`, under `(A.1)`, `0 < η`, and `0 < lam`. -/
theorem isBounded_range_of_mem_minimizerSet {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy : Bornology.IsBounded (Set.range y))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) (y k)) :
    Bornology.IsBounded (Set.range x) := by
  by_contra hnbd
  obtain ⟨φ, -, hφ_norm⟩ := exists_strictMono_norm_ge hnbd
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x (φ k)‖⁻¹ • x (φ k)
  have hx_pos_φ : ∀ k, 0 < ‖x (φ k)‖ := fun k ↦ lt_of_lt_of_le (by positivity) (hφ_norm k)
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (hx_pos_φ k).le)]
    field_simp [(hx_pos_φ k).ne']
  obtain ⟨v, hv_sphere, ψ, hψ_mono, hψ_tend⟩ := (isCompact_sphere 0 1).tendsto_subseq hu_mem
  have hv_norm : ‖v‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hv_sphere
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  let sub : ℕ → ℕ := fun k ↦ φ (ψ k)
  have hsub_atTop : Tendsto (fun k ↦ ‖x (sub k)‖) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro C
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge C
    refine Filter.eventually_atTop.2 ⟨K₀, fun k hk ↦ ?_⟩
    have h1 : C ≤ (ψ k : ℝ) + 1 := by
      have hk' : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
      have hψk : (k : ℝ) ≤ (ψ k : ℝ) := Nat.cast_le.2 (hψ_mono.id_le k)
      linarith
    exact h1.trans (hφ_norm (ψ k))
  obtain ⟨hv_cone, hv_kerK⟩ := recession_dir_mem_ker_and_cone K D_h D_v hη hlam p Ψ y hy hx
    (fun k ↦ hx_pos_φ (ψ k)) hsub_atTop hψ_tend
  have hv_not_kerD : v ∉ LinearMap.ker (gradOp D_h D_v) := fun hv_kerD ↦ by
    have hv_bot : v ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
      rw [← hker]; exact ⟨hv_kerK, hv_kerD⟩
    exact hv_ne ((Submodule.mem_bot ℝ).1 hv_bot)
  have hi₀_ex : ∃ i₀ : Fin n, 0 < gradMag D_h D_v v i₀ := by
    rw [mem_ker_gradOp_iff_gradMag_eq_zero] at hv_not_kerD
    push Not at hv_not_kerD
    obtain ⟨i₀, hi₀⟩ := hv_not_kerD
    exact ⟨i₀, lt_of_le_of_ne (gradMag_nonneg D_h D_v v i₀) hi₀.symm⟩
  obtain ⟨i₀, hi₀⟩ := hi₀_ex
  obtain ⟨k, hk_cone, hk_le, hk_lt⟩ := recession_perturbation_decreases_grad D_h D_v
    (fun k ↦ ((mem_minimizerSet_iff K D_h D_v η p lam (Ψ (sub k)) (y (sub k))).1
      (hx (sub k))).1)
    (fun k ↦ hx_pos_φ (ψ k)) hψ_tend hv_cone hi₀
  have hK_eq : K (x (sub k) - (‖x (sub k)‖ / 2) • v) = K (x (sub k)) := by
    have hKv : K v = 0 := LinearMap.mem_ker.1 hv_kerK
    simp [map_sub, map_smul, hKv]
  have hreg_lt :
      weightedTVReg D_h D_v η p (Ψ (sub k)) (y (sub k)) (x (sub k) - (‖x (sub k)‖ / 2) • v) <
        weightedTVReg D_h D_v η p (Ψ (sub k)) (y (sub k)) (x (sub k)) := by
    rw [weightedTVReg_def, weightedTVReg_def]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hk_le i)
        (adaptiveWeights_nonneg D_h D_v hη p (Ψ (sub k) (y (sub k))) i)
    · exact mul_lt_mul_of_pos_left hk_lt
        (adaptiveWeights_pos D_h D_v hη p (Ψ (sub k) (y (sub k))) i₀)
  have hobj_lt :
      weightedTVObj K D_h D_v η p lam (Ψ (sub k)) (y (sub k))
          (x (sub k) - (‖x (sub k)‖ / 2) • v) <
        weightedTVObj K D_h D_v η p lam (Ψ (sub k)) (y (sub k)) (x (sub k)) := by
    rw [weightedTVObj_def, weightedTVObj_def, hK_eq]
    linarith [mul_lt_mul_of_pos_left hreg_lt hlam]
  exact hobj_lt.not_ge
    (((mem_minimizerSet_iff K D_h D_v η p lam (Ψ (sub k)) (y (sub k))).1
      (hx (sub k))).2 hk_cone)

private lemma tendsto_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {δ : ℕ → ℝ} {y : ℕ → E} {y₀ : E}
    (hδ : Tendsto δ atTop (𝓝 0)) (hy : ∀ k, ‖y k - y₀‖ ≤ δ k) :
    Tendsto y atTop (𝓝 y₀) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun _ ↦ dist_nonneg) fun k ↦ ?_
  rw [dist_eq_norm]
  exact hy k

/-- Boundedness of minimizers under vanishing data perturbations `‖y k - y₀‖ ≤ δ k` when
`ker K ⊓ ker (gradOp D_h D_v) = ⊥`, `0 < η`, and `0 < lam`. -/
theorem isBounded_range_of_mem_minimizerSet_noise {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {δ : ℕ → ℝ} (y : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin m))
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hy : ∀ k, ‖y k - y₀‖ ≤ δ k)
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam Ψ (y k)) :
    Bornology.IsBounded (Set.range x) :=
  isBounded_range_of_mem_minimizerSet K D_h D_v hker hη hlam p (fun _ ↦ Ψ) y
    (tendsto_of_norm_sub_le hδ hy).cauchySeq.isBounded_range hx

/-- Boundedness of minimizers for any sequence of reconstructors at a fixed observation `y` when
`ker K ⊓ ker (gradOp D_h D_v) = ⊥`, `0 < η`, and `0 < lam`. -/
theorem isBounded_range_of_mem_minimizerSet_reconstructor {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y) :
    Bornology.IsBounded (Set.range x) :=
  isBounded_range_of_mem_minimizerSet K D_h D_v hker hη hlam p Ψ (fun _ ↦ y)
    (tendsto_const_nhds.cauchySeq.isBounded_range) hx

end Boundedness

section StabilityInfrastructure

private lemma tendsto_weightedTVObj {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p lam : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ΨStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin n))
    (hy : Tendsto y atTop (𝓝 y₀))
    (hu : Tendsto u atTop (𝓝 u₀))
    (hw : ∀ i : Fin n,
      Tendsto (fun k ↦ adaptiveWeights D_h D_v η p (Ψ k (y k)) i) atTop
        (𝓝 (adaptiveWeights D_h D_v η p (ΨStar y₀) i))) :
    Tendsto (fun k ↦ weightedTVObj K D_h D_v η p lam (Ψ k) (y k) (u k)) atTop
      (𝓝 (weightedTVObj K D_h D_v η p lam ΨStar y₀ u₀)) := by
  have hfid : Tendsto (fun k ↦ ‖K (u k) - y k‖ ^ 2) atTop (𝓝 (‖K u₀ - y₀‖ ^ 2)) :=
    (((K.continuous_of_finiteDimensional.tendsto u₀).comp hu).sub hy).norm.pow 2
  have hreg : Tendsto (fun k ↦ weightedTVReg D_h D_v η p (Ψ k) (y k) (u k)) atTop
      (𝓝 (weightedTVReg D_h D_v η p ΨStar y₀ u₀)) := by
    simp only [weightedTVReg_def]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hgrad : Tendsto (fun k ↦ gradMag D_h D_v (u k) i) atTop
        (𝓝 (gradMag D_h D_v u₀ i)) :=
      (((EuclideanSpace.proj i).continuous.comp (continuous_gradMag D_h D_v)).tendsto u₀).comp hu
    exact (hw i).mul hgrad
  simpa only [weightedTVObj_def] using hfid.add (tendsto_const_nhds.mul hreg)

private lemma exists_tendsto_subseq_of_tendsto_weights {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ΨStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin m))
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy : Tendsto y atTop (𝓝 y₀))
    (hw : ∀ i : Fin n,
      Tendsto (fun k ↦ adaptiveWeights D_h D_v η p (Ψ k (y k)) i) atTop
        (𝓝 (adaptiveWeights D_h D_v η p (ΨStar y₀) i)))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) (y k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xStar ∈ minimizerSet K D_h D_v η p lam ΨStar y₀,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  have hx_bd := isBounded_range_of_mem_minimizerSet K D_h D_v hker hη hlam p Ψ y
    hy.cauchySeq.isBounded_range hx
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hx_bd
  have hx_ball : ∀ k, x k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro k
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR (x k) ⟨k, rfl⟩
  obtain ⟨xStar, -, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall 0 R).tendsto_subseq hx_ball
  have hxStar_cone : xStar ∈ nonnegCone n :=
    (isClosed_nonnegCone n).mem_of_tendsto hφ_tend
      (Eventually.of_forall fun k ↦
        ((mem_minimizerSet_iff K D_h D_v η p lam (Ψ (φ k)) (y (φ k))).1 (hx (φ k))).1)
  refine ⟨φ, hφ_mono, xStar, ?_, hφ_tend⟩
  rw [mem_minimizerSet_iff]
  refine ⟨hxStar_cone, fun z hz ↦ ?_⟩
  have hy_sub : Tendsto (y ∘ φ) atTop (𝓝 y₀) := hy.comp hφ_mono.tendsto_atTop
  have hw_sub : ∀ i : Fin n,
      Tendsto (fun k ↦ adaptiveWeights D_h D_v η p (Ψ (φ k) (y (φ k))) i) atTop
        (𝓝 (adaptiveWeights D_h D_v η p (ΨStar y₀) i)) :=
    fun i ↦ (hw i).comp hφ_mono.tendsto_atTop
  have hlhs := tendsto_weightedTVObj K D_h D_v η p lam (Ψ ∘ φ) ΨStar (y ∘ φ) y₀
    (x ∘ φ) xStar hy_sub hφ_tend hw_sub
  have hrhs := tendsto_weightedTVObj K D_h D_v η p lam (Ψ ∘ φ) ΨStar (y ∘ φ) y₀
    (fun _ ↦ z) z hy_sub tendsto_const_nhds hw_sub
  exact le_of_tendsto_of_tendsto' hlhs hrhs fun k ↦
    ((mem_minimizerSet_iff K D_h D_v η p lam (Ψ (φ k)) (y (φ k))).1 (hx (φ k))).2 hz

private lemma tendsto_of_tendsto_weights_of_eq_singleton {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ΨStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin m))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hy : Tendsto y atTop (𝓝 y₀))
    (hw : ∀ i : Fin n,
      Tendsto (fun k ↦ adaptiveWeights D_h D_v η p (Ψ k (y k)) i) atTop
        (𝓝 (adaptiveWeights D_h D_v η p (ΨStar y₀) i)))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) (y k))
    (huniq : minimizerSet K D_h D_v η p lam ΨStar y₀ = {xStar}) :
    Tendsto x atTop (𝓝 xStar) := by
  by_contra hnot
  rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot
  obtain ⟨U, hU_nhds, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ_notMem⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨φ, -, x', hx'_mem, hφ_tend⟩ :=
    exists_tendsto_subseq_of_tendsto_weights K D_h D_v hker hη hlam p
      (Ψ ∘ ψ) ΨStar (y ∘ ψ) y₀ (hy.comp hψ_mono.tendsto_atTop)
      (fun i ↦ (hw i).comp hψ_mono.tendsto_atTop) (fun k ↦ hx (ψ k))
  rw [huniq, Set.mem_singleton_iff] at hx'_mem
  subst hx'_mem
  obtain ⟨k, hk⟩ := (hφ_tend.eventually hU_nhds).exists
  exact hψ_notMem (φ k) hk

private lemma minimizerSet_const_apply {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p lam : ℝ) (ΨStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    minimizerSet K D_h D_v η p lam (fun _ ↦ ΨStar y) y =
      minimizerSet K D_h D_v η p lam ΨStar y := by
  have hobj :
      weightedTVObj K D_h D_v η p lam (fun _ ↦ ΨStar y) y =
        weightedTVObj K D_h D_v η p lam ΨStar y := by
    ext z
    simp only [weightedTVObj_def, weightedTVReg_def]
  rw [minimizerSet_def, minimizerSet_def, hobj]

end StabilityInfrastructure

section NoiseStability

private lemma tendsto_adaptiveWeights_of_continuousAt {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hΨ : ContinuousAt Ψ y₀) (hy : Tendsto y atTop (𝓝 y₀)) (i : Fin n) :
    Tendsto (fun k ↦ adaptiveWeights D_h D_v η p (Ψ (y k)) i) atTop
      (𝓝 (adaptiveWeights D_h D_v η p (Ψ y₀) i)) :=
  (((EuclideanSpace.proj i).continuous.continuousAt.comp
    ((continuous_adaptiveWeights D_h D_v hη p).continuousAt)).comp hΨ).tendsto.comp hy

/-- Subsequence noise stability of adaptive weighted TV minimizers under
`ker K ⊓ ker (gradOp D_h D_v) = ⊥`, `0 < η`, `0 < lam`, and pointwise continuity
`ContinuousAt Ψ y₀`. -/
theorem exists_tendsto_subseq_of_mem_minimizerSet_noise {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {δ : ℕ → ℝ} (y : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin m))
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContinuousAt Ψ y₀)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hy : ∀ k, ‖y k - y₀‖ ≤ δ k)
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam Ψ (y k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xStar ∈ minimizerSet K D_h D_v η p lam Ψ y₀,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) :=
  have hy_tend := tendsto_of_norm_sub_le hδ hy
  exists_tendsto_subseq_of_tendsto_weights K D_h D_v hker hη hlam p (fun _ ↦ Ψ) Ψ y y₀ hy_tend
    (tendsto_adaptiveWeights_of_continuousAt D_h D_v hη p Ψ hΨ hy_tend) hx

/-- Subsequence noise stability for Lipschitz reconstructors in `reconstructorSet m n` under
`ker K ⊓ ker (gradOp D_h D_v) = ⊥`, `0 < η`, and `0 < lam`. -/
theorem exists_tendsto_subseq_of_mem_minimizerSet_noise_reconstructor {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {δ : ℕ → ℝ} (y : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin m))
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hΨ : Ψ ∈ reconstructorSet m n)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hy : ∀ k, ‖y k - y₀‖ ≤ δ k)
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam Ψ (y k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xStar ∈ minimizerSet K D_h D_v η p lam Ψ y₀,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) :=
  exists_tendsto_subseq_of_mem_minimizerSet_noise K D_h D_v hker hη hlam p Ψ y y₀
    (continuous_of_mem_reconstructorSet hΨ).continuousAt hδ hy hx

/-- Full-sequence noise stability when `minimizerSet K D_h D_v η p lam Ψ y₀ = {xStar}`. -/
theorem tendsto_of_mem_minimizerSet_noise_of_eq_singleton {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {δ : ℕ → ℝ} (y : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin m))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hΨ : ContinuousAt Ψ y₀)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hy : ∀ k, ‖y k - y₀‖ ≤ δ k)
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam Ψ (y k))
    (huniq : minimizerSet K D_h D_v η p lam Ψ y₀ = {xStar}) :
    Tendsto x atTop (𝓝 xStar) :=
  have hy_tend := tendsto_of_norm_sub_le hδ hy
  tendsto_of_tendsto_weights_of_eq_singleton K D_h D_v hker hη hlam p (fun _ ↦ Ψ) Ψ y y₀ hy_tend
    (tendsto_adaptiveWeights_of_continuousAt D_h D_v hη p Ψ hΨ hy_tend) hx huniq

end NoiseStability

section ReconstructorStability

private lemma tendsto_adaptiveWeights_of_tendsto_gradMag {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xTilStar : EuclideanSpace ℝ (Fin n))
    (hgrad : Tendsto (fun k ↦ ∑ i : Fin n,
      |gradMag D_h D_v (Ψ k y) i - gradMag D_h D_v xTilStar i|) atTop (𝓝 0))
    (i : Fin n) :
    Tendsto (fun k ↦ adaptiveWeights D_h D_v η p (Ψ k y) i) atTop
      (𝓝 (adaptiveWeights D_h D_v η p xTilStar i)) := by
  have hcoord : Tendsto (fun k ↦ gradMag D_h D_v (Ψ k y) i) atTop
      (𝓝 (gradMag D_h D_v xTilStar i)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad
      (fun _ ↦ dist_nonneg) fun k ↦ ?_
    rw [Real.dist_eq]
    refine Finset.single_le_sum (f := fun j ↦
      |gradMag D_h D_v (Ψ k y) j - gradMag D_h D_v xTilStar j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  simp only [adaptiveWeights_apply]
  exact (continuous_adaptiveWeightScalar hη p).continuousAt.tendsto.comp hcoord

private lemma tendsto_gradMag_of_tendsto_apply {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xTilStar : EuclideanSpace ℝ (Fin n))
    (hΨ : Tendsto (fun k ↦ ∑ i : Fin n, |Ψ k y i - xTilStar i|) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin n,
      |gradMag D_h D_v (Ψ k y) i - gradMag D_h D_v xTilStar i|) atTop (𝓝 0) := by
  have hcoord : ∀ i : Fin n, Tendsto (fun k ↦ Ψ k y i) atTop (𝓝 (xTilStar i)) := by
    intro i
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΨ
      (fun _ ↦ dist_nonneg) fun k ↦ ?_
    rw [Real.dist_eq]
    refine Finset.single_le_sum (f := fun j ↦ |Ψ k y j - xTilStar j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hvec : Tendsto (fun k ↦ Ψ k y) atTop (𝓝 xTilStar) := by
    have h1 : Tendsto (fun k ↦ WithLp.toLp 2 (Ψ k y).ofLp) atTop
        (𝓝 (WithLp.toLp 2 xTilStar.ofLp)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.2 hcoord)
    simpa only [WithLp.toLp_ofLp] using h1
  have hsum : Tendsto (fun k ↦ ∑ i : Fin n,
      |gradMag D_h D_v (Ψ k y) i - gradMag D_h D_v xTilStar i|) atTop
      (𝓝 (∑ _i : Fin n, (0 : ℝ))) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hi : Tendsto (fun k ↦ gradMag D_h D_v (Ψ k y) i) atTop
        (𝓝 (gradMag D_h D_v xTilStar i)) :=
      (((EuclideanSpace.proj i).continuous.comp (continuous_gradMag D_h D_v)).tendsto
        xTilStar).comp hvec
    simpa only [sub_self, abs_zero] using
      (hi.sub (tendsto_const_nhds (x := gradMag D_h D_v xTilStar i))).abs
  simpa only [Finset.sum_const_zero] using hsum

private lemma tendsto_sum_abs_sub_of_tendsto_norm_sq {n : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hsq : Tendsto (fun k ↦ ‖v - u k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin n, |u k i - v i|) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun k ↦ ‖u k - v‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ √(‖v - u k‖ ^ 2)) atTop (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [norm_sub_rev, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hmul : Tendsto (fun k ↦ (n : ℝ) * ‖u k - v‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hnorm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun k ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun k ↦ ?_
  calc
    ∑ i : Fin n, |u k i - v i| ≤ ∑ _i : Fin n, ‖u k - v‖ :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u k - v) i
    _ = (n : ℝ) * ‖u k - v‖ := by simp [nsmul_eq_mul]

/-- Subsequence stability under `ℓ₁` convergence of gradient magnitudes `|D (Ψ_k y)|` at a fixed
observation `y` (for arbitrary `p : ℝ`). -/
theorem exists_tendsto_subseq_of_tendsto_gradMag {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xTilStar : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hgrad : Tendsto (fun k ↦ ∑ i : Fin n,
      |gradMag D_h D_v (Ψ k y) i - gradMag D_h D_v xTilStar i|) atTop (𝓝 0))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xStar ∈ minimizerSet K D_h D_v η p lam (fun _ ↦ xTilStar) y,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) :=
  exists_tendsto_subseq_of_tendsto_weights K D_h D_v hker hη hlam p Ψ (fun _ ↦ xTilStar)
    (fun _ ↦ y) y tendsto_const_nhds
    (tendsto_adaptiveWeights_of_tendsto_gradMag D_h D_v hη p Ψ y xTilStar hgrad) hx

/-- Full-sequence stability under `ℓ₁` convergence of gradient magnitudes when the limiting
`minimizerSet` is a singleton `{xStar}`. -/
theorem tendsto_of_tendsto_gradMag_of_eq_singleton {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xTilStar : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hgrad : Tendsto (fun k ↦ ∑ i : Fin n,
      |gradMag D_h D_v (Ψ k y) i - gradMag D_h D_v xTilStar i|) atTop (𝓝 0))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y)
    (huniq : minimizerSet K D_h D_v η p lam (fun _ ↦ xTilStar) y = {xStar}) :
    Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_tendsto_weights_of_eq_singleton K D_h D_v hker hη hlam p Ψ (fun _ ↦ xTilStar)
    (fun _ ↦ y) y tendsto_const_nhds
    (tendsto_adaptiveWeights_of_tendsto_gradMag D_h D_v hη p Ψ y xTilStar hgrad) hx huniq

/-- Subsequence stability under pointwise `ℓ₁` convergence `∑ i, |Ψ k y i - xTilStar i| → 0`. -/
theorem exists_tendsto_subseq_of_tendsto_reconstructor_apply {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xTilStar : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hΨ : Tendsto (fun k ↦ ∑ i : Fin n, |Ψ k y i - xTilStar i|) atTop (𝓝 0))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xStar ∈ minimizerSet K D_h D_v η p lam (fun _ ↦ xTilStar) y,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) :=
  exists_tendsto_subseq_of_tendsto_gradMag K D_h D_v hker hη hlam p Ψ y xTilStar
    (tendsto_gradMag_of_tendsto_apply D_h D_v Ψ y xTilStar hΨ) hx

/-- Full-sequence stability under pointwise `ℓ₁` convergence `∑ i, |Ψ k y i - xTilStar i| → 0`
when the limiting `minimizerSet` is a singleton `{xStar}`. -/
theorem tendsto_of_tendsto_reconstructor_apply_of_eq_singleton {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xTilStar : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hΨ : Tendsto (fun k ↦ ∑ i : Fin n, |Ψ k y i - xTilStar i|) atTop (𝓝 0))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y)
    (huniq : minimizerSet K D_h D_v η p lam (fun _ ↦ xTilStar) y = {xStar}) :
    Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_tendsto_gradMag_of_eq_singleton K D_h D_v hker hη hlam p Ψ y xTilStar
    (tendsto_gradMag_of_tendsto_apply D_h D_v Ψ y xTilStar hΨ) hx huniq

private lemma tendsto_of_uniform_consistentDataSet {m n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    {δ : ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ consistentDataSet K δ)
    {f : ℕ → EuclideanSpace ℝ (Fin m) → Fin n → ℝ}
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ consistentDataSet K δ,
      ∑ i : Fin n, |f k z i| ≤ ε) :
    Tendsto (fun k ↦ ∑ i : Fin n, |f k y i|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact (hN k hk y hy).trans_lt (half_lt_self hε)

/-- Subsequence reconstructor stability under uniform convergence on `consistentDataSet K δ`
when `y ∈ consistentDataSet K δ`, `ker K ⊓ ker (gradOp D_h D_v) = ⊥`, `0 < η`, and `0 < lam`. -/
theorem exists_tendsto_subseq_of_mem_minimizerSet_reconstructor {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ΨStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (y : EuclideanSpace ℝ (Fin m)) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ consistentDataSet K δ)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ consistentDataSet K δ,
      ∑ i : Fin n, |Ψ k z i - ΨStar z i| ≤ ε)
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xStar ∈ minimizerSet K D_h D_v η p lam ΨStar y,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  have hΨ : Tendsto (fun k ↦ ∑ i : Fin n, |Ψ k y i - ΨStar y i|) atTop (𝓝 0) :=
    tendsto_of_uniform_consistentDataSet hy hunif
  simpa only [minimizerSet_const_apply] using
    exists_tendsto_subseq_of_tendsto_reconstructor_apply K D_h D_v hker hη hlam p Ψ y (ΨStar y)
      hΨ hx

/-- Full-sequence reconstructor stability under uniform convergence on `consistentDataSet K δ`
when `y ∈ consistentDataSet K δ` and `minimizerSet K D_h D_v η p lam ΨStar y = {xStar}`. -/
theorem tendsto_of_mem_minimizerSet_reconstructor_of_eq_singleton {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ΨStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (y : EuclideanSpace ℝ (Fin m))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ consistentDataSet K δ)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ consistentDataSet K δ,
      ∑ i : Fin n, |Ψ k z i - ΨStar z i| ≤ ε)
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y)
    (huniq : minimizerSet K D_h D_v η p lam ΨStar y = {xStar}) :
    Tendsto x atTop (𝓝 xStar) := by
  have hΨ : Tendsto (fun k ↦ ∑ i : Fin n, |Ψ k y i - ΨStar y i|) atTop (𝓝 0) :=
    tendsto_of_uniform_consistentDataSet hy hunif
  rw [← minimizerSet_const_apply K D_h D_v η p lam ΨStar y] at huniq
  exact tendsto_of_tendsto_reconstructor_apply_of_eq_singleton K D_h D_v hker hη hlam p
    Ψ y (ΨStar y) hΨ hx huniq

/-- Subsequence gradient-domain reconstructor stability under uniform gradient-magnitude convergence
on `consistentDataSet K δ` when `y ∈ consistentDataSet K δ`, `ker K ⊓ ker (gradOp D_h D_v) = ⊥`,
`0 < η`, and `0 < lam`. -/
theorem exists_tendsto_subseq_of_mem_minimizerSet_reconstructor_grad {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ΨStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (y : EuclideanSpace ℝ (Fin m)) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ consistentDataSet K δ)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ consistentDataSet K δ,
      ∑ i : Fin n, |gradMag D_h D_v (Ψ k z) i - gradMag D_h D_v (ΨStar z) i| ≤ ε)
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xStar ∈ minimizerSet K D_h D_v η p lam ΨStar y,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  have hgrad : Tendsto (fun k ↦ ∑ i : Fin n,
      |gradMag D_h D_v (Ψ k y) i - gradMag D_h D_v (ΨStar y) i|) atTop (𝓝 0) :=
    tendsto_of_uniform_consistentDataSet hy hunif
  simpa only [minimizerSet_const_apply] using
    exists_tendsto_subseq_of_tendsto_gradMag K D_h D_v hker hη hlam p Ψ y (ΨStar y) hgrad hx

/-- Full-sequence gradient-domain reconstructor stability under uniform gradient-magnitude
convergence on `consistentDataSet K δ` when `y ∈ consistentDataSet K δ` and
`minimizerSet K D_h D_v η p lam ΨStar y = {xStar}`. -/
theorem tendsto_of_mem_minimizerSet_reconstructor_grad_of_eq_singleton {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ΨStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (y : EuclideanSpace ℝ (Fin m))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ consistentDataSet K δ)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ consistentDataSet K δ,
      ∑ i : Fin n, |gradMag D_h D_v (Ψ k z) i - gradMag D_h D_v (ΨStar z) i| ≤ ε)
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y)
    (huniq : minimizerSet K D_h D_v η p lam ΨStar y = {xStar}) :
    Tendsto x atTop (𝓝 xStar) := by
  have hgrad : Tendsto (fun k ↦ ∑ i : Fin n,
      |gradMag D_h D_v (Ψ k y) i - gradMag D_h D_v (ΨStar y) i|) atTop (𝓝 0) :=
    tendsto_of_uniform_consistentDataSet hy hunif
  rw [← minimizerSet_const_apply K D_h D_v η p lam ΨStar y] at huniq
  exact tendsto_of_tendsto_gradMag_of_eq_singleton K D_h D_v hker hη hlam p
    Ψ y (ΨStar y) hgrad hx huniq

/-- Subsequence stability toward ground-truth weights when `Ψ k y` approaches `xGT` in image `ℓ₁`
or gradient-magnitude `ℓ₁`. -/
theorem exists_tendsto_subseq_of_tendsto_gt {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xGT : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hgt : Tendsto (fun k ↦ ∑ i : Fin n, |Ψ k y i - xGT i|) atTop (𝓝 0) ∨
      Tendsto (fun k ↦ ∑ i : Fin n, |gradMag D_h D_v (Ψ k y) i - gradMag D_h D_v xGT i|)
        atTop (𝓝 0))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xStar ∈ minimizerSet K D_h D_v η p lam (fun _ ↦ xGT) y,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  rcases hgt with himg | hgrad
  · exact exists_tendsto_subseq_of_tendsto_reconstructor_apply K D_h D_v hker hη hlam p
      Ψ y xGT himg hx
  · exact exists_tendsto_subseq_of_tendsto_gradMag K D_h D_v hker hη hlam p Ψ y xGT hgrad hx

/-- Full-sequence stability toward ground-truth weights when `Ψ k y` approaches `xGT` in image `ℓ₁`
or gradient-magnitude `ℓ₁` and `minimizerSet K D_h D_v η p lam (fun _ ↦ xGT) y = {xStar}`. -/
theorem tendsto_of_tendsto_gt_of_eq_singleton {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xGT : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hgt : Tendsto (fun k ↦ ∑ i : Fin n, |Ψ k y i - xGT i|) atTop (𝓝 0) ∨
      Tendsto (fun k ↦ ∑ i : Fin n, |gradMag D_h D_v (Ψ k y) i - gradMag D_h D_v xGT i|)
        atTop (𝓝 0))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y)
    (huniq : minimizerSet K D_h D_v η p lam (fun _ ↦ xGT) y = {xStar}) :
    Tendsto x atTop (𝓝 xStar) := by
  rcases hgt with himg | hgrad
  · exact tendsto_of_tendsto_reconstructor_apply_of_eq_singleton K D_h D_v hker hη hlam p
      Ψ y xGT himg hx huniq
  · exact tendsto_of_tendsto_gradMag_of_eq_singleton K D_h D_v hker hη hlam p
      Ψ y xGT hgrad hx huniq

private lemma tendsto_gt_of_tendsto_loss {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xGT : EuclideanSpace ℝ (Fin n))
    (hloss : Tendsto (fun k ↦ imageLoss 1 (fun _ ↦ xGT) (fun _ ↦ Ψ k y)) atTop (𝓝 0) ∨
      Tendsto (fun k ↦ gradLoss 1 D_h D_v (fun _ ↦ xGT) (fun _ ↦ Ψ k y)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin n, |Ψ k y i - xGT i|) atTop (𝓝 0) ∨
      Tendsto (fun k ↦ ∑ i : Fin n, |gradMag D_h D_v (Ψ k y) i - gradMag D_h D_v xGT i|)
        atTop (𝓝 0) := by
  rcases hloss with himg | hgrad
  · left
    have hsq : Tendsto (fun k ↦ ‖xGT - Ψ k y‖ ^ 2) atTop (𝓝 0) := by
      simpa only [imageLoss_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] using himg
    exact tendsto_sum_abs_sub_of_tendsto_norm_sq hsq
  · right
    have hsq :
        Tendsto (fun k ↦ ‖gradMag D_h D_v xGT - gradMag D_h D_v (Ψ k y)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [gradLoss_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] using hgrad
    exact tendsto_sum_abs_sub_of_tendsto_norm_sq hsq

/-- Subsequence stability toward ground-truth weights driven by vanishing `imageLoss` or
`gradLoss` on the single training pair `(xGT, Ψ k y)`. -/
theorem exists_tendsto_subseq_of_tendsto_loss {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xGT : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hloss : Tendsto (fun k ↦ imageLoss 1 (fun _ ↦ xGT) (fun _ ↦ Ψ k y)) atTop (𝓝 0) ∨
      Tendsto (fun k ↦ gradLoss 1 D_h D_v (fun _ ↦ xGT) (fun _ ↦ Ψ k y)) atTop (𝓝 0))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xStar ∈ minimizerSet K D_h D_v η p lam (fun _ ↦ xGT) y,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) :=
  exists_tendsto_subseq_of_tendsto_gt K D_h D_v hker hη hlam p Ψ y xGT
    (tendsto_gt_of_tendsto_loss D_h D_v Ψ y xGT hloss) hx

/-- Full-sequence stability toward ground-truth weights driven by vanishing `imageLoss` or
`gradLoss` when `minimizerSet K D_h D_v η p lam (fun _ ↦ xGT) y = {xStar}`. -/
theorem tendsto_of_tendsto_loss_of_eq_singleton {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (xGT : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hloss : Tendsto (fun k ↦ imageLoss 1 (fun _ ↦ xGT) (fun _ ↦ Ψ k y)) atTop (𝓝 0) ∨
      Tendsto (fun k ↦ gradLoss 1 D_h D_v (fun _ ↦ xGT) (fun _ ↦ Ψ k y)) atTop (𝓝 0))
    (hx : ∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y)
    (huniq : minimizerSet K D_h D_v η p lam (fun _ ↦ xGT) y = {xStar}) :
    Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_tendsto_gt_of_eq_singleton K D_h D_v hker hη hlam p Ψ y xGT
    (tendsto_gt_of_tendsto_loss D_h D_v Ψ y xGT hloss) hx huniq

end ReconstructorStability

end Papers.arxiv_2501_09845
