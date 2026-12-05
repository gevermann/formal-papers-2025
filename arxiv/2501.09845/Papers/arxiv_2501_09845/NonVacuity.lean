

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

public import Papers.arxiv_2501_09845.Optimality
public import Papers.arxiv_2501_09845.Stability

import Papers.arxiv_2501_09845.ErrataWitnesses

/-!
# Joint Intended-Domain Non-Vacuity Witness for Sparse-View Tomography

Simultaneous verification of all main hypotheses and uniqueness conclusions on an underdetermined
`3 × 4` sparse-view 2D tomography problem with non-trivial `ker K`, standard `2 × 2` forward
differences, ray-sum Assumption (A.1), non-constant Lipschitz reconstructor `Ψ ∈ Rec_{3,4}`,
heterogeneous adaptive weights, strictly positive observation inside `consistentDataSet K 1`, and
interior non-flat unique minimizer `xStar`.

## Main declarations

* `Papers.arxiv_2501_09845.joint_nonvacuity_sparse_tomography_witness` — simultaneous
  intended-domain sparse-view 2D tomography witness.
* `Papers.arxiv_2501_09845.nonvacuity_corollaries_sparse_tomography` — non-vacuous instantiation
  of Corollary 1 and Corollary 2 on a varying sequence of reconstructors.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2501_09845

section JointNonVacuity

private def nvMkEuc3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private def nvMkEuc4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![a, b, c, d]

private def nvFwdDiff2x2H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := nvMkEuc4 (x 1 - x 0) 0 (x 3 - x 2) 0
  map_add' x y := by ext i; fin_cases i <;> simp [nvMkEuc4] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [nvMkEuc4] <;> ring

private def nvFwdDiff2x2V : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := nvMkEuc4 (x 2 - x 0) (x 3 - x 1) 0 0
  map_add' x y := by ext i; fin_cases i <;> simp [nvMkEuc4] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [nvMkEuc4] <;> ring

private def nvCt3x4 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := nvMkEuc3 (x 0 + x 1) (x 0 + x 2) (x 2 + x 3)
  map_add' x y := by ext i; fin_cases i <;> simp [nvMkEuc3] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [nvMkEuc3] <;> ring

private def nvPsi : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
  fun z ↦ nvMkEuc4 (z 1) (z 1) 0 0

private def nvW0 : ℝ :=
  adaptiveWeights nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) (nvPsi (nvMkEuc3 0 3 0)) 0

private lemma nvKerFwdDiff2x2_const (x : EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ LinearMap.ker (gradOp nvFwdDiff2x2H nvFwdDiff2x2V)) :
    ∃ c : ℝ, ∀ j : Fin 4, x j = c := by
  obtain ⟨hh, hv⟩ := (mem_ker_gradOp_iff nvFwdDiff2x2H nvFwdDiff2x2V).1 hx
  have h1 : x 1 = x 0 := sub_eq_zero.1 <| by
    simpa [nvFwdDiff2x2H, nvMkEuc4] using congr_arg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 0) hh
  have h2 : x 2 = x 0 := sub_eq_zero.1 <| by
    simpa [nvFwdDiff2x2V, nvMkEuc4] using congr_arg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 0) hv
  have h3 : x 3 = x 2 := sub_eq_zero.1 <| by
    simpa [nvFwdDiff2x2H, nvMkEuc4] using congr_arg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 2) hh
  refine ⟨x 0, fun j ↦ ?_⟩
  fin_cases j <;> simp [h1, h2, h3]

private lemma nvPsi_mem_reconstructorSet : nvPsi ∈ reconstructorSet 3 4 := by
  rw [mem_reconstructorSet_iff]
  let C : NNReal := ⟨√2, Real.sqrt_nonneg 2⟩
  refine ⟨C, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [nvPsi, nvMkEuc4, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, sub_self, abs_zero, zero_pow two_ne_zero, add_zero]
  have hsq : |a 1 - b 1| ^ 2 + |a 1 - b 1| ^ 2 = 2 * |a 1 - b 1| ^ 2 := by ring
  rw [hsq, Real.sqrt_mul zero_le_two, Real.sqrt_sq (abs_nonneg _)]
  have hC : (C : ℝ) = √2 := rfl
  rw [hC]
  have hle : |a 1 - b 1| ≤ √(|a 0 - b 0| ^ 2 + |a 1 - b 1| ^ 2 + |a 2 - b 2| ^ 2) := by
    calc
      |a 1 - b 1| = √(|a 1 - b 1| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ √(|a 0 - b 0| ^ 2 + |a 1 - b 1| ^ 2 + |a 2 - b 2| ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg |a 0 - b 0|, sq_nonneg |a 2 - b 2|])
  exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 2)

private lemma nvStrict_cert
    (y : EuclideanSpace ℝ (Fin 3)) (hy : y = nvMkEuc3 (4 + nvW0 / 2) 3 (2 - nvW0 / 2)) :
    let xStar : EuclideanSpace ℝ (Fin 4) := nvMkEuc4 2 2 1 1
    let g : EuclideanSpace ℝ (Fin 4 ⊕ Fin 4) := gradPair 0 (nvMkEuc4 (-1) (-1) 0 0)
    (∀ i : Fin 4,
      (gradMag nvFwdDiff2x2H nvFwdDiff2x2V xStar i ≠ 0 →
        g (Sum.inl i) = nvFwdDiff2x2H xStar i / gradMag nvFwdDiff2x2H nvFwdDiff2x2V xStar i ∧
        g (Sum.inr i) = nvFwdDiff2x2V xStar i / gradMag nvFwdDiff2x2H nvFwdDiff2x2V xStar i) ∧
      (gradMag nvFwdDiff2x2H nvFwdDiff2x2V xStar i = 0 →
        g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 < 1)) ∧
    (0 : EuclideanSpace ℝ (Fin 4)) ∈
      VariationalAnalysis.innerFrechetNormalCone (nonnegCone 4) xStar ∧
    2 • (LinearMap.toContinuousLinearMap nvCt3x4).adjoint (nvCt3x4 xStar - y) +
      (1 : ℝ) • (LinearMap.toContinuousLinearMap (gradOp nvFwdDiff2x2H nvFwdDiff2x2V)).adjoint
        (diagWeightOp (adaptiveWeights nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) (nvPsi y)) g) +
      0 = 0 := by
  intro xStar g
  have hPsi_y : nvPsi y = nvPsi (nvMkEuc3 0 3 0) := by simp [nvPsi, hy, nvMkEuc3]
  have hw0_eq : adaptiveWeights nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) (nvPsi y) 0 = nvW0 := by
    rw [hPsi_y]; rfl
  have hw1_eq : adaptiveWeights nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) (nvPsi y) 1 = nvW0 := by
    have hgm : gradMag nvFwdDiff2x2H nvFwdDiff2x2V (nvPsi y) 1 =
        gradMag nvFwdDiff2x2H nvFwdDiff2x2V (nvPsi (nvMkEuc3 0 3 0)) 0 := by
      rw [hPsi_y, gradMag_apply, gradMag_apply]
      norm_num [nvPsi, nvFwdDiff2x2H, nvFwdDiff2x2V, nvMkEuc3, nvMkEuc4]
    rw [adaptiveWeights_apply, hgm, ← adaptiveWeights_apply]; rfl
  have hgradStar :
      gradMag nvFwdDiff2x2H nvFwdDiff2x2V xStar 0 = 1 ∧
      gradMag nvFwdDiff2x2H nvFwdDiff2x2V xStar 1 = 1 ∧
      gradMag nvFwdDiff2x2H nvFwdDiff2x2V xStar 2 = 0 ∧
      gradMag nvFwdDiff2x2H nvFwdDiff2x2V xStar 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [gradMag_apply]; norm_num [nvFwdDiff2x2H, nvFwdDiff2x2V, xStar, nvMkEuc4]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨fun _ ↦ by
        norm_num [g, hgradStar.1, nvFwdDiff2x2H, nvFwdDiff2x2V, xStar, nvMkEuc4],
        fun h ↦ False.elim (one_ne_zero (hgradStar.1 ▸ h))⟩
    · exact ⟨fun _ ↦ by
        norm_num [g, hgradStar.2.1, nvFwdDiff2x2H, nvFwdDiff2x2V, xStar, nvMkEuc4],
        fun h ↦ False.elim (one_ne_zero (hgradStar.2.1 ▸ h))⟩
    · exact ⟨fun h ↦ False.elim (h hgradStar.2.2.1), fun _ ↦ by norm_num [g, nvMkEuc4]⟩
    · exact ⟨fun h ↦ False.elim (h hgradStar.2.2.2), fun _ ↦ by norm_num [g, nvMkEuc4]⟩
  · rw [mem_innerFrechetNormalCone_nonnegCone_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [xStar, nvMkEuc4], fun _ ↦ ⟨le_rfl, fun _ ↦ rfl⟩⟩
  · apply ext_inner_right ℝ
    intro z
    rw [inner_zero_left, add_zero, inner_add_left, ← Nat.cast_smul_eq_nsmul ℝ 2,
      real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      LinearMap.coe_toContinuousLinearMap', real_inner_smul_left, inner_adjoint_gradOp_left]
    have hK_val : ⟪nvCt3x4 xStar - y, nvCt3x4 z⟫ =
        -(nvW0 / 2) * (z 0 + z 1) + (nvW0 / 2) * (z 2 + z 3) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [nvCt3x4, xStar, hy, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, nvMkEuc3,
        nvMkEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_trivial,
        dotProduct, Fin.sum_univ_three]
      ring
    have hD_val : ∑ i : Fin 4,
        (diagWeightOp (adaptiveWeights nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) (nvPsi y)) g
            (Sum.inl i) * nvFwdDiff2x2H z i +
          diagWeightOp (adaptiveWeights nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) (nvPsi y)) g
            (Sum.inr i) * nvFwdDiff2x2V z i) =
        nvW0 * (z 0 - z 2) + nvW0 * (z 1 - z 3) := by
      rw [Fin.sum_univ_four]
      simp only [diagWeightOp_apply_inl, diagWeightOp_apply_inr, g, gradPair_apply_inl,
        gradPair_apply_inr, PiLp.zero_apply, zero_mul, mul_zero, zero_add]
      rw [hw0_eq, hw1_eq]
      simp only [nvFwdDiff2x2V, LinearMap.coe_mk, AddHom.coe_mk, nvMkEuc4, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [one_mul, hK_val, hD_val]
    simp only [Nat.cast_ofNat]
    ring

/-- Simultaneous intended-domain witness for sparse-view 2D tomography (`m = 3 < 4 = n` with
non-trivial `ker K`, standard `2 × 2` forward differences, ray-sum `(A.1)`, non-constant Lipschitz
reconstructor `Ψ ∈ Rec_{3,4}`, `0 < η`, `p ∈ (0, 1)`, `0 < lam`, `y ∈ consistentDataSet K 1`,
strict adaptive edge weights `< 1` alongside flat weights `= 1`, non-zero total variation and
non-empty flat region `zeroGradIndices`, strict dual certificate with normal-cone multiplier `0`,
and unique minimizer `minimizerSet = {xStar}`). -/
theorem joint_nonvacuity_sparse_tomography_witness :
    ∃ (K : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (D_h D_v : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
      (y : EuclideanSpace ℝ (Fin 3)) (xStar : EuclideanSpace ℝ (Fin 4)),
      LinearMap.ker K ≠ ⊥ ∧
      LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ ∧
      0 < η ∧ 0 < p ∧ p < 1 ∧ 0 < lam ∧
      Ψ ∈ reconstructorSet 3 4 ∧ (∃ y₁ y₂, Ψ y₁ ≠ Ψ y₂) ∧
      (∀ i, adaptiveWeights D_h D_v η p (Ψ y) i ∈ Set.Ioc 0 1) ∧
      (∃ i, adaptiveWeights D_h D_v η p (Ψ y) i < 1) ∧
      (∃ i, adaptiveWeights D_h D_v η p (Ψ y) i = 1) ∧
      (∀ i, 0 < y i) ∧ y ∈ consistentDataSet K 1 ∧
      (∀ i, 0 < xStar i) ∧ 0 < tvFunctional D_h D_v xStar ∧
      (zeroGradIndices D_h D_v xStar).Nonempty ∧
      LinearMap.ker K ⊓ constGradSubspace D_h D_v xStar = ⊥ ∧
      (∃ (g : EuclideanSpace ℝ (Fin 4 ⊕ Fin 4)) (ν : EuclideanSpace ℝ (Fin 4)),
        (∀ i : Fin 4,
          (gradMag D_h D_v xStar i ≠ 0 →
            g (Sum.inl i) = D_h xStar i / gradMag D_h D_v xStar i ∧
            g (Sum.inr i) = D_v xStar i / gradMag D_h D_v xStar i) ∧
          (gradMag D_h D_v xStar i = 0 → g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 < 1)) ∧
        ν ∈ VariationalAnalysis.innerFrechetNormalCone (nonnegCone 4) xStar ∧
        2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) +
          lam • (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
            (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) + ν = 0) ∧
      minimizerSet K D_h D_v η p lam Ψ y = {xStar} := by
  let y1 : EuclideanSpace ℝ (Fin 3) := nvMkEuc3 0 3 0
  let y : EuclideanSpace ℝ (Fin 3) := nvMkEuc3 (4 + nvW0 / 2) 3 (2 - nvW0 / 2)
  let xStar : EuclideanSpace ℝ (Fin 4) := nvMkEuc4 2 2 1 1
  have hPsi_y : nvPsi y = nvPsi y1 := by simp [nvPsi, y, y1, nvMkEuc3]
  have hw_spec := adaptiveWeights_mem_Ioc_and_eq_one_iff nvFwdDiff2x2H nvFwdDiff2x2V
    one_pos (by norm_num : (1 / 2 : ℝ) < 1) (nvPsi y)
  have hw0_eq : adaptiveWeights nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) (nvPsi y) 0 = nvW0 := by
    rw [hPsi_y]; rfl
  have hw0_pos : 0 < nvW0 := hw0_eq ▸ (hw_spec.1 0).1
  have hw0_le : nvW0 ≤ 1 := hw0_eq ▸ (hw_spec.1 0).2
  have hw0_lt : nvW0 < 1 := by
    refine lt_of_le_of_ne hw0_le fun h1 ↦ ?_
    have hg0 : gradMag nvFwdDiff2x2H nvFwdDiff2x2V (nvPsi y) 0 = 0 :=
      (hw_spec.2 0).1 (hw0_eq.trans h1)
    rw [hPsi_y, gradMag_apply] at hg0
    norm_num [nvPsi, y1, nvFwdDiff2x2H, nvFwdDiff2x2V, nvMkEuc3, nvMkEuc4] at hg0
  have hw2_eq : adaptiveWeights nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) (nvPsi y) 2 = 1 := by
    refine (hw_spec.2 2).2 ?_
    rw [hPsi_y, gradMag_apply]
    norm_num [nvPsi, y1, nvFwdDiff2x2H, nvFwdDiff2x2V, nvMkEuc3, nvMkEuc4]
  have hker_ne : LinearMap.ker nvCt3x4 ≠ ⊥ := fun hbot ↦ by
    let v : EuclideanSpace ℝ (Fin 4) := nvMkEuc4 1 (-1) (-1) 1
    have hv_ker : v ∈ LinearMap.ker nvCt3x4 := by
      rw [LinearMap.mem_ker]
      ext i; fin_cases i <;> norm_num [nvCt3x4, v, nvMkEuc3, nvMkEuc4]
    rw [hbot, Submodule.mem_bot] at hv_ker
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) hv_ker
    norm_num [v, nvMkEuc4] at h0
  have hkerA1 : LinearMap.ker nvCt3x4 ⊓ LinearMap.ker (gradOp nvFwdDiff2x2H nvFwdDiff2x2V) = ⊥ :=
    ker_inter_gradOp_eq_bot_of_ray_sum nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V
      (fun i ↦ if i = 0 then {0, 1} else if i = 1 then {0, 2} else {2, 3})
      ⟨0, ⟨0, by simp⟩⟩
      (fun x i ↦ by fin_cases i <;> simp [nvCt3x4, nvMkEuc3]) nvKerFwdDiff2x2_const
  have hPsi_nontriv : ∃ a b, nvPsi a ≠ nvPsi b := ⟨0, y1, fun h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h
    norm_num [nvPsi, y1, nvMkEuc3, nvMkEuc4] at h0⟩
  have hy_cons : y ∈ consistentDataSet nvCt3x4 1 := by
    refine mem_consistentDataSet_of_exists nvCt3x4 ⟨xStar,
      fun i ↦ by fin_cases i <;> norm_num [xStar, nvMkEuc4], ?_⟩
    have hnorm_sq : ‖nvCt3x4 xStar - y‖ ^ 2 = nvW0 ^ 2 / 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [nvCt3x4, xStar, y, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, nvMkEuc3,
        nvMkEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith [hw0_pos, hw0_le]⟩
  have hgrad0 : gradMag nvFwdDiff2x2H nvFwdDiff2x2V xStar 0 = 1 := by
    rw [gradMag_apply]; norm_num [nvFwdDiff2x2H, nvFwdDiff2x2V, xStar, nvMkEuc4]
  have hgrad2 : gradMag nvFwdDiff2x2H nvFwdDiff2x2V xStar 2 = 0 := by
    rw [gradMag_apply]; norm_num [nvFwdDiff2x2H, nvFwdDiff2x2V, xStar, nvMkEuc4]
  have htv_pos : 0 < tvFunctional nvFwdDiff2x2H nvFwdDiff2x2V xStar := by
    rw [tvFunctional_def, Fin.sum_univ_four]
    linarith [hgrad0, gradMag_nonneg nvFwdDiff2x2H nvFwdDiff2x2V xStar 1,
      gradMag_nonneg nvFwdDiff2x2H nvFwdDiff2x2V xStar 2,
      gradMag_nonneg nvFwdDiff2x2H nvFwdDiff2x2V xStar 3]
  have hkerS : LinearMap.ker nvCt3x4 ⊓ constGradSubspace nvFwdDiff2x2H nvFwdDiff2x2V xStar = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvK, hvS⟩
    rw [SetLike.mem_coe, mem_constGradSubspace_iff] at hvS
    have hvh2 : nvFwdDiff2x2H v 2 = 0 :=
      ((gradMag_eq_zero_iff nvFwdDiff2x2H nvFwdDiff2x2V).1 (hvS 2 hgrad2)).1
    have hv23 : v 3 = v 2 := sub_eq_zero.1 (by simpa [nvFwdDiff2x2H, nvMkEuc4] using hvh2)
    have hKv : nvCt3x4 v = 0 := LinearMap.mem_ker.1 hvK
    have hv01 : v 0 + v 1 = 0 := by
      simpa [nvCt3x4, nvMkEuc3] using congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hKv
    have hv02 : v 0 + v 2 = 0 := by
      simpa [nvCt3x4, nvMkEuc3] using congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hKv
    have hv23' : v 2 + v 3 = 0 := by
      simpa [nvCt3x4, nvMkEuc3] using congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hKv
    have hv2 : v 2 = 0 := by linarith
    have hv3 : v 3 = 0 := by linarith
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    rw [Submodule.mem_bot]
    ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]
  have hcert := nvStrict_cert y rfl
  let g : EuclideanSpace ℝ (Fin 4 ⊕ Fin 4) := gradPair 0 (nvMkEuc4 (-1) (-1) 0 0)
  have hmin : xStar ∈ minimizerSet nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) 1 nvPsi y := by
    rw [mem_minimizerSet_iff_exists_gradDual_normalCone _ _ _ one_pos zero_le_one]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xStar, nvMkEuc4], g, 0, fun i ↦ ?_,
      hcert.2.1, hcert.2.2⟩
    exact ⟨(hcert.1 i).1, fun hi ↦ ((hcert.1 i).2 hi).le⟩
  have huniq :
      minimizerSet nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) 1 nvPsi y = {xStar} :=
    minimizerSet_eq_singleton nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V one_pos one_pos (1 / 2) nvPsi y
      hmin hkerS ⟨g, 0, hcert⟩
  refine ⟨nvCt3x4, nvFwdDiff2x2H, nvFwdDiff2x2V, 1, 1 / 2, 1, nvPsi, y, xStar,
    hker_ne, hkerA1, one_pos, by norm_num, by norm_num, one_pos, nvPsi_mem_reconstructorSet,
    hPsi_nontriv, hw_spec.1, ⟨0, hw0_eq ▸ hw0_lt⟩, ⟨2, hw2_eq⟩, fun i ↦ ?_, hy_cons,
    fun i ↦ by fin_cases i <;> norm_num [xStar, nvMkEuc4], htv_pos, ⟨2, hgrad2⟩, hkerS,
    ⟨g, 0, hcert⟩, huniq⟩
  fin_cases i
  · dsimp [y, nvMkEuc3]; linarith
  · norm_num [y, nvMkEuc3]
  · dsimp [y, nvMkEuc3]; linarith

/-- Non-vacuous instantiation of Corollary 1
(`exists_tendsto_subseq_of_mem_minimizerSet_reconstructor_grad`) and Corollary 2
(`exists_tendsto_subseq_of_tendsto_gt`, `exists_tendsto_subseq_of_tendsto_loss`) on the
underdetermined `3 × 4` sparse-view 2D tomography witness with a non-constant sequence of
reconstructors converging in gradient magnitude and loss. -/
theorem nonvacuity_corollaries_sparse_tomography :
    ∃ (K : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (D_h D_v : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (η p lam δ : ℝ)
      (Ψ : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
      (ΨStar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
      (y : EuclideanSpace ℝ (Fin 3)) (x : ℕ → EuclideanSpace ℝ (Fin 4)),
      LinearMap.ker K ≠ ⊥ ∧
      LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ ∧
      0 < η ∧ 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < δ ∧
      (∀ k, Ψ k ∈ reconstructorSet 3 4) ∧ ΨStar ∈ reconstructorSet 3 4 ∧
      (∀ k, Ψ k ≠ ΨStar) ∧
      y ∈ consistentDataSet K δ ∧
      (∀ k, x k ∈ minimizerSet K D_h D_v η p lam (Ψ k) y) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ xLim ∈ minimizerSet K D_h D_v η p lam ΨStar y,
          Tendsto (x ∘ φ) atTop (𝓝 xLim)) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ xLim ∈ minimizerSet K D_h D_v η p lam (fun _ ↦ ΨStar y) y,
          Tendsto (x ∘ φ) atTop (𝓝 xLim)) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ xLim ∈ minimizerSet K D_h D_v η p lam (fun _ ↦ ΨStar y) y,
          Tendsto (x ∘ φ) atTop (𝓝 xLim)) := by
  let y : EuclideanSpace ℝ (Fin 3) := nvMkEuc3 (4 + nvW0 / 2) 3 (2 - nvW0 / 2)
  let xStar : EuclideanSpace ℝ (Fin 4) := nvMkEuc4 2 2 1 1
  let Ψ : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun k z ↦ nvPsi z + ((1 : ℝ) / ((k : ℝ) + 1)) • nvMkEuc4 1 1 1 1
  have hker_ne : LinearMap.ker nvCt3x4 ≠ ⊥ := fun hbot ↦ by
    let v : EuclideanSpace ℝ (Fin 4) := nvMkEuc4 1 (-1) (-1) 1
    have hv_ker : v ∈ LinearMap.ker nvCt3x4 := by
      rw [LinearMap.mem_ker]
      ext i; fin_cases i <;> norm_num [nvCt3x4, v, nvMkEuc3, nvMkEuc4]
    rw [hbot, Submodule.mem_bot] at hv_ker
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) hv_ker
    norm_num [v, nvMkEuc4] at h0
  have hkerA1 : LinearMap.ker nvCt3x4 ⊓ LinearMap.ker (gradOp nvFwdDiff2x2H nvFwdDiff2x2V) = ⊥ :=
    ker_inter_gradOp_eq_bot_of_ray_sum nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V
      (fun i ↦ if i = 0 then {0, 1} else if i = 1 then {0, 2} else {2, 3})
      ⟨0, ⟨0, by simp⟩⟩
      (fun x i ↦ by fin_cases i <;> simp [nvCt3x4, nvMkEuc3]) nvKerFwdDiff2x2_const
  have hw_spec := adaptiveWeights_mem_Ioc_and_eq_one_iff nvFwdDiff2x2H nvFwdDiff2x2V
    one_pos (by norm_num : (1 / 2 : ℝ) < 1) (nvPsi (nvMkEuc3 0 3 0))
  have hw0_pos : 0 < nvW0 := (hw_spec.1 0).1
  have hw0_le : nvW0 ≤ 1 := (hw_spec.1 0).2
  have hy_cons : y ∈ consistentDataSet nvCt3x4 1 := by
    refine mem_consistentDataSet_of_exists nvCt3x4 ⟨xStar,
      fun i ↦ by fin_cases i <;> norm_num [xStar, nvMkEuc4], ?_⟩
    have hnorm_sq : ‖nvCt3x4 xStar - y‖ ^ 2 = nvW0 ^ 2 / 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [nvCt3x4, xStar, y, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, nvMkEuc3,
        nvMkEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith [hw0_pos, hw0_le]⟩
  have hcert := nvStrict_cert y rfl
  let g : EuclideanSpace ℝ (Fin 4 ⊕ Fin 4) := gradPair 0 (nvMkEuc4 (-1) (-1) 0 0)
  have hmin : xStar ∈ minimizerSet nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) 1 nvPsi y := by
    rw [mem_minimizerSet_iff_exists_gradDual_normalCone _ _ _ one_pos zero_le_one]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xStar, nvMkEuc4], g, 0, fun i ↦ ?_,
      hcert.2.1, hcert.2.2⟩
    exact ⟨(hcert.1 i).1, fun hi ↦ ((hcert.1 i).2 hi).le⟩
  have hΨ_rec : ∀ k, Ψ k ∈ reconstructorSet 3 4 := fun k ↦ by
    obtain ⟨C, hC⟩ := mem_reconstructorSet_iff.1 nvPsi_mem_reconstructorSet
    rw [mem_reconstructorSet_iff]
    refine ⟨C, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    have hdist : dist (Ψ k a) (Ψ k b) = dist (nvPsi a) (nvPsi b) := by
      simp only [Ψ, dist_eq_norm, add_sub_add_right_eq_sub]
    rw [hdist]
    exact hC.dist_le_mul a b
  have hH_ones : nvFwdDiff2x2H (nvMkEuc4 1 1 1 1) = 0 := by
    ext i; fin_cases i <;> norm_num [nvFwdDiff2x2H, nvMkEuc4]
  have hV_ones : nvFwdDiff2x2V (nvMkEuc4 1 1 1 1) = 0 := by
    ext i; fin_cases i <;> norm_num [nvFwdDiff2x2V, nvMkEuc4]
  have hgrad_eq : ∀ k z, gradMag nvFwdDiff2x2H nvFwdDiff2x2V (Ψ k z) =
      gradMag nvFwdDiff2x2H nvFwdDiff2x2V (nvPsi z) := fun k z ↦ by
    ext i
    rw [gradMag_apply, gradMag_apply]
    simp only [Ψ, map_add, map_smul, hH_ones, hV_ones, smul_zero, add_zero]
  have hw_eq : ∀ k, adaptiveWeights nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) (Ψ k y) =
      adaptiveWeights nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) (nvPsi y) := fun k ↦ by
    ext i
    simp only [adaptiveWeights_apply, hgrad_eq k y]
  have hx_min : ∀ k,
      xStar ∈ minimizerSet nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) 1 (Ψ k) y := fun k ↦ by
    have hobj : weightedTVObj nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) 1 (Ψ k) y =
        weightedTVObj nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V 1 (1 / 2) 1 nvPsi y := by
      ext u
      simp only [weightedTVObj_def, weightedTVReg_def, hw_eq k]
    simpa only [minimizerSet_def, hobj] using hmin
  have hne : ∀ k, Ψ k ≠ nvPsi := fun k heq ↦ by
    have h0 := congr_arg (fun f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) ↦ f 0 0) heq
    simp only [Ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nvMkEuc4,
      Matrix.cons_val_zero, mul_one, add_eq_left] at h0
    exact (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne' h0
  have hcor1 := exists_tendsto_subseq_of_mem_minimizerSet_reconstructor_grad nvCt3x4
    nvFwdDiff2x2H nvFwdDiff2x2V hkerA1 one_pos one_pos (1 / 2) Ψ nvPsi y
    (x := fun _ ↦ xStar) hy_cons
    (fun ε hε ↦ ⟨0, fun k _ z _ ↦ by
      simp only [hgrad_eq k z, sub_self, abs_zero, Finset.sum_const_zero]
      exact hε.le⟩)
    hx_min
  have hcor2_gt := exists_tendsto_subseq_of_tendsto_gt nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V
    hkerA1 one_pos one_pos (1 / 2) Ψ y (nvPsi y) (x := fun _ ↦ xStar)
    (Or.inr (by
      simp only [hgrad_eq, sub_self, abs_zero, Finset.sum_const_zero]
      exact tendsto_const_nhds))
    hx_min
  have hcor2_loss := exists_tendsto_subseq_of_tendsto_loss nvCt3x4 nvFwdDiff2x2H nvFwdDiff2x2V
    hkerA1 one_pos one_pos (1 / 2) Ψ y (nvPsi y) (x := fun _ ↦ xStar)
    (Or.inr (by
      simp only [gradLoss_def, hgrad_eq, sub_self, norm_zero, zero_pow two_ne_zero,
        Finset.sum_const_zero]
      exact tendsto_const_nhds))
    hx_min
  exact ⟨nvCt3x4, nvFwdDiff2x2H, nvFwdDiff2x2V, 1, 1 / 2, 1, 1, Ψ, nvPsi, y,
    fun _ ↦ xStar, hker_ne, hkerA1, one_pos, by norm_num, by norm_num, one_pos, one_pos,
    hΨ_rec, nvPsi_mem_reconstructorSet, hne, hy_cons, hx_min, hcor1, hcor2_gt, hcor2_loss⟩

end JointNonVacuity

end Papers.arxiv_2501_09845
