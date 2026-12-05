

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
# Unicity and Stability Counterexamples for Adaptive Weighted TV

This module supplies compiling Lean 4 counterexamples for the uniqueness certificate and stability
discrepancies in `arXiv:2501.09845v1`.

## Main declarations

* `Papers.arxiv_2501_09845.counterexample_unicity_source_c_lt_one_false` — non-uniqueness
  counterexample showing `c ∈ (-1, 1)` on `(c, c)` (`c = 1 / √2`) does not force uniqueness in
  Theorem 2.
* `Papers.arxiv_2501_09845.counterexample_reconstructor_stability_outside_Y_delta` —
  failure of Theorem 4 and Corollary 1 when `y ∉ consistentDataSet K δ`.
* `Papers.arxiv_2501_09845.counterexample_noise_stability_nonuniqueness` — non-uniqueness
  and non-convergence counterexample to Theorem 3 under Assumption (A.1), `Ψ ∈ Rec`, and
  `y₀ = K x₀` (`x₀ ∈ X`).
* `Papers.arxiv_2501_09845.counterexample_reconstructor_stability_nonuniqueness` —
  non-uniqueness and non-convergence counterexample to Theorem 4, Corollary 1, and Corollary 2
  even under Assumption (A.1), `y₀ ∈ consistentDataSet K δ`, `Ψ_k, Ψ* ∈ Rec`, uniform image and
  gradient convergence, and vanishing `imageLoss` / `gradLoss`.

## Source correspondence

* Section 3 (`4_well-posedness.tex`): Theorem 2 (`counterexample_unicity_source_c_lt_one_false`),
  Theorem 3 (`counterexample_noise_stability_nonuniqueness`), Theorem 4, Corollary 1, and
  Corollary 2 (`counterexample_reconstructor_stability_outside_Y_delta`,
  `counterexample_reconstructor_stability_nonuniqueness`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2501_09845

/-! ### Local Tomographic Operators, Kernel Helpers, and Gradient Evaluations -/

section Helpers

private def stMkEuc2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private def stMkEuc3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private def stFwdDiff1D2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := stMkEuc2 (x 1 - x 0) 0
  map_add' x y := by ext i; fin_cases i <;> simp [stMkEuc2]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [stMkEuc2]; ring

private def stFwdDiff1D3 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := stMkEuc3 (x 1 - x 0) (x 2 - x 1) 0
  map_add' x y := by ext i; fin_cases i <;> simp [stMkEuc3] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [stMkEuc3] <;> ring

private def stCt2x3 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := stMkEuc2 (x 0 + x 2) (x 1)
  map_add' x y := by ext i; fin_cases i <;> simp [stMkEuc2]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [stMkEuc2]; ring

private lemma stKer_fwdDiff1D3_const
    (D_v : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ LinearMap.ker (gradOp stFwdDiff1D3 D_v)) :
    ∃ c : ℝ, ∀ j : Fin 3, x j = c := by
  obtain ⟨hh, _⟩ := (mem_ker_gradOp_iff stFwdDiff1D3 D_v).1 hx
  have h1 : x 1 = x 0 := sub_eq_zero.1 <| by
    simpa [stFwdDiff1D3, stMkEuc3] using congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hh
  have h2 : x 2 = x 1 := sub_eq_zero.1 <| by
    simpa [stFwdDiff1D3, stMkEuc3] using congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hh
  refine ⟨x 0, fun j ↦ ?_⟩
  fin_cases j <;> simp [h1, h2]

private lemma stKer_ct2x3_fwdDiff1D3_eq_bot
    (D_v : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.ker stCt2x3 ⊓ LinearMap.ker (gradOp stFwdDiff1D3 D_v) = ⊥ :=
  ker_inter_gradOp_eq_bot_of_ray_sum stCt2x3 stFwdDiff1D3 D_v
    (fun i ↦ if i = 0 then {0, 2} else {1}) ⟨0, ⟨0, by simp⟩⟩
    (fun x i ↦ by fin_cases i <;> simp [stCt2x3, stMkEuc2]) (stKer_fwdDiff1D3_const D_v)

private lemma stKer_ct2x3_constGradSubspace_eq_bot_of_flat0
    (D_v : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx0 : gradMag stFwdDiff1D3 D_v x 0 = 0) :
    LinearMap.ker stCt2x3 ⊓ constGradSubspace stFwdDiff1D3 D_v x = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hvK, hvS⟩
  rw [SetLike.mem_coe, mem_constGradSubspace_iff] at hvS
  have hvh0 : stFwdDiff1D3 v 0 = 0 := ((gradMag_eq_zero_iff stFwdDiff1D3 D_v).1 (hvS 0 hx0)).1
  have hv10 : v 1 = v 0 := sub_eq_zero.1 (by simpa [stFwdDiff1D3, stMkEuc3] using hvh0)
  have hKv : stCt2x3 v = 0 := LinearMap.mem_ker.1 hvK
  have hv1 : v 1 = 0 := by
    simpa [stCt2x3, stMkEuc2] using congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hKv
  have hv02 : v 0 + v 2 = 0 := by
    simpa [stCt2x3, stMkEuc2] using congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hKv
  have hv0 : v 0 = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  rw [Submodule.mem_bot]
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2]

private lemma stKer_ct2x3_constGradSubspace_eq_bot_of_flat1
    (D_v : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : gradMag stFwdDiff1D3 D_v x 1 = 0) :
    LinearMap.ker stCt2x3 ⊓ constGradSubspace stFwdDiff1D3 D_v x = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hvK, hvS⟩
  rw [SetLike.mem_coe, mem_constGradSubspace_iff] at hvS
  have hvh1 : stFwdDiff1D3 v 1 = 0 := ((gradMag_eq_zero_iff stFwdDiff1D3 D_v).1 (hvS 1 hx1)).1
  have hv21 : v 2 = v 1 := sub_eq_zero.1 (by simpa [stFwdDiff1D3, stMkEuc3] using hvh1)
  have hKv : stCt2x3 v = 0 := LinearMap.mem_ker.1 hvK
  have hv1 : v 1 = 0 := by
    simpa [stCt2x3, stMkEuc2] using congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hKv
  have hv02 : v 0 + v 2 = 0 := by
    simpa [stCt2x3, stMkEuc2] using congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hKv
  have hv2 : v 2 = 0 := by linarith
  have hv0 : v 0 = 0 := by linarith
  rw [Submodule.mem_bot]
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2]

private lemma stMinimizerSet_eq_singleton_of_strict_cert {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_cone : xStar ∈ nonnegCone n)
    (hkerS : LinearMap.ker K ⊓ constGradSubspace D_h D_v xStar = ⊥)
    (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (ν : EuclideanSpace ℝ (Fin n))
    (hg : ∀ i : Fin n,
      (gradMag D_h D_v xStar i ≠ 0 →
        g (Sum.inl i) = D_h xStar i / gradMag D_h D_v xStar i ∧
        g (Sum.inr i) = D_v xStar i / gradMag D_h D_v xStar i) ∧
      (gradMag D_h D_v xStar i = 0 → g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 < 1))
    (hν : ν ∈ VariationalAnalysis.innerFrechetNormalCone (nonnegCone n) xStar)
    (hkkt : 2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) +
      lam • (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
        (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) + ν = 0) :
    minimizerSet K D_h D_v η p lam Ψ y = {xStar} := by
  have hmin : xStar ∈ minimizerSet K D_h D_v η p lam Ψ y := by
    rw [mem_minimizerSet_iff_exists_gradDual_normalCone K D_h D_v hη hlam.le p Ψ y]
    exact ⟨hx_cone, g, ν, fun i ↦ ⟨(hg i).1, fun hi ↦ ((hg i).2 hi).le⟩, hν, hkkt⟩
  exact minimizerSet_eq_singleton K D_h D_v hη hlam p Ψ y hmin hkerS ⟨g, ν, hg, hν, hkkt⟩

private lemma stLipschitz_const {m n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (fun _ : EuclideanSpace ℝ (Fin m) ↦ v) ∈ reconstructorSet m n := by
  rw [mem_reconstructorSet_iff]
  exact ⟨0, LipschitzWith.const' v⟩

private lemma stInner_adjoint_euc2 {m : ℕ}
    (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (r : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪(LinearMap.toContinuousLinearMap K).adjoint r, z⟫ = ⟪r, K z⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap']

private lemma stAbs_max_sub_max_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  have h1 : max a 0 ≤ max b 0 + |a - b| := by
    rw [max_le_iff]
    exact ⟨by linarith [le_max_left b 0, le_abs_self (a - b)], by positivity⟩
  have h2 : max b 0 ≤ max a 0 + |a - b| := by
    rw [max_le_iff]
    exact ⟨by linarith [le_max_left a 0, neg_le_abs (a - b)], by positivity⟩
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private lemma stGradMag_00r {r : ℝ} (hr : 0 ≤ r) :
    gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 0 0 r) 0 = 0 ∧
    gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 0 0 r) 1 = r * √2 ∧
    gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 0 0 r) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gradMag_apply]; norm_num [stFwdDiff1D3, stMkEuc3]
  · rw [gradMag_apply]
    simp only [stFwdDiff1D3, LinearMap.coe_mk, AddHom.coe_mk, stMkEuc3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
    rw [show r ^ 2 + r ^ 2 = r ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]
  · rw [gradMag_apply]; norm_num [stFwdDiff1D3, stMkEuc3]

private lemma stGradMag_r00 {r : ℝ} (hr : 0 ≤ r) :
    gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 r 0 0) 0 = r * √2 ∧
    gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 r 0 0) 1 = 0 ∧
    gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 r 0 0) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gradMag_apply]
    simp only [stFwdDiff1D3, LinearMap.coe_mk, AddHom.coe_mk, stMkEuc3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_sub, neg_sq]
    rw [show r ^ 2 + r ^ 2 = r ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]
  · rw [gradMag_apply]; norm_num [stFwdDiff1D3, stMkEuc3]
  · rw [gradMag_apply]; norm_num [stFwdDiff1D3, stMkEuc3]

end Helpers

/-! ### Unicity Erratum and Dual-Minimum Limit Regime -/

section UnicityErratum

private def stabY0 : EuclideanSpace ℝ (Fin 2) :=
  stMkEuc2 (4 - √2 / 2) (3 + √2)

private def stabXA0 : EuclideanSpace ℝ (Fin 3) :=
  stMkEuc3 3 3 1

private def stabXB0 : EuclideanSpace ℝ (Fin 3) :=
  stMkEuc3 1 3 3

private def stabG0 : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
  gradPair (stMkEuc3 (1 / √2) (-(1 / √2)) (1 / √2))
    (stMkEuc3 (1 / √2) (-(1 / √2)) (1 / √2))

private lemma unicity_y0_dual_and_min :
    let Ψ0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let w := adaptiveWeights stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) (Ψ0 stabY0)
    (∀ i : Fin 3,
      (gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 i ≠ 0 →
        stabG0 (Sum.inl i) =
          stFwdDiff1D3 stabXA0 i / gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 i ∧
        stabG0 (Sum.inr i) =
          stFwdDiff1D3 stabXA0 i / gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 i) ∧
      (gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 i = 0 →
        stabG0 (Sum.inl i) = 1 / √2 ∧ stabG0 (Sum.inr i) = 1 / √2)) ∧
    WithLp.toLp 2 (fun i ↦ w i *
      ((LinearMap.toContinuousLinearMap (gradOp stFwdDiff1D3 stFwdDiff1D3)).adjoint stabG0) i) =
      -(2 / (1 : ℝ)) • (LinearMap.toContinuousLinearMap stCt2x3).adjoint
        (stCt2x3 stabXA0 - stabY0) ∧
    (LinearMap.toContinuousLinearMap (gradOp stFwdDiff1D3 stFwdDiff1D3)).adjoint
        (diagWeightOp w stabG0) =
      -(2 / (1 : ℝ)) • (LinearMap.toContinuousLinearMap stCt2x3).adjoint
        (stCt2x3 stabXA0 - stabY0) ∧
    stabXA0 ∈ minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 Ψ0 stabY0 := by
  intro Ψ0 w
  have hgrad0 : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 0 = 0 := by
    rw [gradMag_apply]; norm_num [stFwdDiff1D3, stabXA0, stMkEuc3]
  have hgrad1 : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 1 = 2 * √2 := by
    rw [gradMag_apply]
    have hsum : stFwdDiff1D3 stabXA0 1 ^ 2 + stFwdDiff1D3 stabXA0 1 ^ 2 = 2 ^ 2 * 2 := by
      norm_num [stFwdDiff1D3, stabXA0, stMkEuc3]
    rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hgrad2 : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 2 = 0 := by
    rw [gradMag_apply]; norm_num [stFwdDiff1D3, stabXA0, stMkEuc3]
  have hg_cond : ∀ i : Fin 3,
      (gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 i ≠ 0 →
        stabG0 (Sum.inl i) =
          stFwdDiff1D3 stabXA0 i / gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 i ∧
        stabG0 (Sum.inr i) =
          stFwdDiff1D3 stabXA0 i / gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 i) ∧
      (gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 i = 0 →
        stabG0 (Sum.inl i) = 1 / √2 ∧ stabG0 (Sum.inr i) = 1 / √2) := by
    intro i; fin_cases i
    · exact ⟨fun h ↦ False.elim (h hgrad0), fun _ ↦ by simp [stabG0, stMkEuc3]⟩
    · refine ⟨fun _ ↦ ?_, fun h ↦ False.elim ((by positivity : 0 < 2 * √2).ne' (hgrad1 ▸ h))⟩
      have hval : stFwdDiff1D3 stabXA0 1 = -2 := by norm_num [stFwdDiff1D3, stabXA0, stMkEuc3]
      have hdiv : (-2 : ℝ) / (2 * √2) = -(1 / √2) := by ring
      change stabG0 (Sum.inl 1) =
          stFwdDiff1D3 stabXA0 1 / gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 1 ∧
        stabG0 (Sum.inr 1) =
          stFwdDiff1D3 stabXA0 1 / gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 1
      rw [hgrad1, hval, hdiv]; simp [stabG0, stMkEuc3]
    · exact ⟨fun h ↦ False.elim (h hgrad2), fun _ ↦ by simp [stabG0, stMkEuc3]⟩
  have hw_ones : w = stMkEuc3 1 1 1 := by
    ext i; rw [adaptiveWeights_apply, adaptiveWeightScalar_def]
    fin_cases i <;> norm_num [Ψ0, gradMag_zero, stMkEuc3]
  have hDg_eq :
      (LinearMap.toContinuousLinearMap (gradOp stFwdDiff1D3 stFwdDiff1D3)).adjoint stabG0 =
        stMkEuc3 (-√2) (2 * √2) (-√2) := by
    apply ext_inner_right ℝ; intro z
    rw [inner_adjoint_gradOp_left, EuclideanSpace.inner_eq_star_dotProduct]
    have hc_eq : (1 / √2 : ℝ) = √2 / 2 := by
      rw [div_eq_div_iff (Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)) two_ne_zero]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [stabG0, gradPair_apply_inl, gradPair_apply_inr, stFwdDiff1D3, LinearMap.coe_mk,
      AddHom.coe_mk, stMkEuc3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      star_trivial, dotProduct, Fin.sum_univ_three, hc_eq]
    ring
  have hfid_eq :
      -(2 / (1 : ℝ)) • (LinearMap.toContinuousLinearMap stCt2x3).adjoint
          (stCt2x3 stabXA0 - stabY0) =
        stMkEuc3 (-√2) (2 * √2) (-√2) := by
    apply ext_inner_right ℝ; intro z
    rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      LinearMap.coe_toContinuousLinearMap', EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [stCt2x3, stabXA0, stabY0, PiLp.sub_apply, stMkEuc2, stMkEuc3, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_trivial,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have hdiag_eq : diagWeightOp w stabG0 = stabG0 := by
    ext j
    rcases j with i | i
    · rw [diagWeightOp_apply_inl, hw_ones]
      fin_cases i <;> simp [stMkEuc3]
    · rw [diagWeightOp_apply_inr, hw_ones]
      fin_cases i <;> simp [stMkEuc3]
  have hW_eq : (LinearMap.toContinuousLinearMap (gradOp stFwdDiff1D3 stFwdDiff1D3)).adjoint
      (diagWeightOp w stabG0) =
      -(2 / (1 : ℝ)) • (LinearMap.toContinuousLinearMap stCt2x3).adjoint
        (stCt2x3 stabXA0 - stabY0) := by
    rw [hdiag_eq, hDg_eq, hfid_eq]
  have hhad_eq : WithLp.toLp 2 (fun i ↦ w i *
        ((LinearMap.toContinuousLinearMap (gradOp stFwdDiff1D3 stFwdDiff1D3)).adjoint stabG0) i) =
      -(2 / (1 : ℝ)) • (LinearMap.toContinuousLinearMap stCt2x3).adjoint
        (stCt2x3 stabXA0 - stabY0) := by
    rw [hw_ones, hDg_eq, hfid_eq]
    ext i
    fin_cases i <;> simp [stMkEuc3]
  have hmin : stabXA0 ∈ minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 Ψ0 stabY0 := by
    rw [mem_minimizerSet_iff_exists_gradDual_normalCone _ _ _ one_pos zero_le_one]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [stabXA0, stMkEuc3], stabG0, 0, fun i ↦ ?_,
      ?_, ?_⟩
    · refine ⟨fun hi ↦ (hg_cond i).1 hi, fun hi ↦ ?_⟩
      obtain ⟨hgl, hgr⟩ := (hg_cond i).2 hi
      rw [hgl, hgr, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [mem_innerFrechetNormalCone_nonnegCone_iff]
      exact ⟨fun i ↦ by fin_cases i <;> norm_num [stabXA0, stMkEuc3], fun _ ↦ ⟨le_rfl, fun _ ↦ rfl⟩⟩
    · rw [hW_eq, one_smul, add_zero]
      have h21 : -(2 / (1 : ℝ)) = -((2 : ℕ) : ℝ) := by norm_num
      rw [h21, ← Nat.cast_smul_eq_nsmul ℝ 2, neg_smul, add_neg_cancel]
  exact ⟨hg_cond, hhad_eq, hW_eq, hmin⟩

private lemma min_of_eq_obj_stabXA0 (x' : EuclideanSpace ℝ (Fin 3))
    (hx'_cone : x' ∈ nonnegCone 3)
    (hKeq : stCt2x3 x' = stCt2x3 stabXA0)
    (hTV : tvFunctional stFwdDiff1D3 stFwdDiff1D3 x' =
      tvFunctional stFwdDiff1D3 stFwdDiff1D3 stabXA0) :
    x' ∈ minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 (fun _ ↦ 0) stabY0 := by
  have hw_ones : adaptiveWeights stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) ((fun _ ↦ 0) stabY0) =
      stMkEuc3 1 1 1 := by
    ext i; rw [adaptiveWeights_apply, adaptiveWeightScalar_def]
    fin_cases i <;> norm_num [gradMag_zero, stMkEuc3]
  have hR_eq_tv (z : EuclideanSpace ℝ (Fin 3)) :
      weightedTVReg stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) (fun _ ↦ 0) stabY0 z =
        tvFunctional stFwdDiff1D3 stFwdDiff1D3 z := by
    rw [weightedTVReg_def, hw_ones, tvFunctional_def]
    exact Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> simp [stMkEuc3]
  have hReq :
      weightedTVReg stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) (fun _ ↦ 0) stabY0 x' =
        weightedTVReg stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) (fun _ ↦ 0) stabY0 stabXA0 := by
    rw [hR_eq_tv x', hR_eq_tv stabXA0, hTV]
  rw [mem_minimizerSet_iff, isMinOn_iff]
  refine ⟨hx'_cone, fun z hz ↦ ?_⟩
  rw [weightedTVObj_def, weightedTVObj_def, hKeq, hReq]
  exact (isMinOn_iff.1 ((mem_minimizerSet_iff ..).1 unicity_y0_dual_and_min.2.2.2).2) z hz

/-- Non-uniqueness counterexample showing that restricting flat-pixel dual components to equal
values `(c, c)` with `c ∈ (-1, 1)` (`c = 1 / √2`, Euclidean norm `1`) does not force uniqueness
even when `m ≤ n`, `ker K ⊓ ker (gradOp D_h D_v) = ⊥`, `ker K ⊓ constGradSubspace D_h D_v x* = ⊥`,
`0 < η`, `0 < p < 1`, `0 < lam`, `Ψ ∈ reconstructorSet m n`, and both `w ⊙ D† g` and `D† (W g)`
equal `-(2 / lam) • K† (K x* - y)`. -/
theorem counterexample_unicity_source_c_lt_one_false :
    ∃ (m n : ℕ) (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (yObs : EuclideanSpace ℝ (Fin m)) (xStar x' : EuclideanSpace ℝ (Fin n))
      (c : ℝ) (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      m ≤ n ∧ LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ ∧
      0 < η ∧ 0 < p ∧ p < 1 ∧ 0 < lam ∧ Ψ ∈ reconstructorSet m n ∧
      c ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (∀ i : Fin n,
        (gradMag D_h D_v xStar i ≠ 0 →
          g (Sum.inl i) = D_h xStar i / gradMag D_h D_v xStar i ∧
          g (Sum.inr i) = D_v xStar i / gradMag D_h D_v xStar i) ∧
        (gradMag D_h D_v xStar i = 0 → g (Sum.inl i) = c ∧ g (Sum.inr i) = c)) ∧
      WithLp.toLp 2 (fun i ↦ adaptiveWeights D_h D_v η p (Ψ yObs) i *
        ((LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint g) i) =
        -(2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - yObs) ∧
      (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
          (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ yObs)) g) =
        -(2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - yObs) ∧
      LinearMap.ker K ⊓ constGradSubspace D_h D_v xStar = ⊥ ∧
      xStar ∈ minimizerSet K D_h D_v η p lam Ψ yObs ∧
      x' ∈ minimizerSet K D_h D_v η p lam Ψ yObs ∧ x' ≠ xStar := by
  let Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let x' : EuclideanSpace ℝ (Fin 3) := stMkEuc3 2 3 2
  let c : ℝ := 1 / √2
  have hc_mem : c ∈ Set.Ioo (-1 : ℝ) 1 := by
    have h1lt2 : (1 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have hsqrt_pos : 0 < √2 := by positivity
    have hclt1 : c < 1 := (div_lt_one hsqrt_pos).2 h1lt2
    exact ⟨by linarith [(by positivity : 0 < c)], hclt1⟩
  have hgrad0 : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 0 = 0 := by
    rw [gradMag_apply]; norm_num [stFwdDiff1D3, stabXA0, stMkEuc3]
  have htv_eq : tvFunctional stFwdDiff1D3 stFwdDiff1D3 x' =
      tvFunctional stFwdDiff1D3 stFwdDiff1D3 stabXA0 := by
    rw [tvFunctional_def, tvFunctional_def, Fin.sum_univ_three, Fin.sum_univ_three]
    have hg0' : gradMag stFwdDiff1D3 stFwdDiff1D3 x' 0 = √2 := by
      rw [gradMag_apply]; norm_num [stFwdDiff1D3, x', stMkEuc3]
    have hg1' : gradMag stFwdDiff1D3 stFwdDiff1D3 x' 1 = √2 := by
      rw [gradMag_apply]; norm_num [stFwdDiff1D3, x', stMkEuc3]
    have hg2' : gradMag stFwdDiff1D3 stFwdDiff1D3 x' 2 = 0 := by
      rw [gradMag_apply]; norm_num [stFwdDiff1D3, x', stMkEuc3]
    have hg1s : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 1 = 2 * √2 := by
      rw [gradMag_apply]
      have hsum : stFwdDiff1D3 stabXA0 1 ^ 2 + stFwdDiff1D3 stabXA0 1 ^ 2 = 2 ^ 2 * 2 := by
        norm_num [stFwdDiff1D3, stabXA0, stMkEuc3]
      rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hg2s : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 2 = 0 := by
      rw [gradMag_apply]; norm_num [stFwdDiff1D3, stabXA0, stMkEuc3]
    rw [hg0', hg1', hg2', hgrad0, hg1s, hg2s]; ring
  have hmin' := min_of_eq_obj_stabXA0 x'
    (fun i ↦ by fin_cases i <;> norm_num [x', stMkEuc3])
    (by ext i; fin_cases i <;> norm_num [stCt2x3, x', stabXA0, stMkEuc2, stMkEuc3]) htv_eq
  have hne : x' ≠ stabXA0 := fun heq ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) heq
    norm_num [x', stabXA0, stMkEuc3] at h0
  obtain ⟨hg_cond, hhad_eq, hW_eq, hminStar⟩ := unicity_y0_dual_and_min
  exact ⟨2, 3, stCt2x3, stFwdDiff1D3, stFwdDiff1D3, 1, 1 / 2, 1, Ψ, stabY0, stabXA0, x', c,
    stabG0, by omega, stKer_ct2x3_fwdDiff1D3_eq_bot stFwdDiff1D3, one_pos, by norm_num,
    by norm_num, one_pos, stLipschitz_const _, hc_mem, hg_cond, hhad_eq, hW_eq,
    stKer_ct2x3_constGradSubspace_eq_bot_of_flat0 stFwdDiff1D3 hgrad0, hminStar, hmin', hne⟩

end UnicityErratum

/-! ### Reconstructor Stability Outside `Y^δ` -/

section OutsideYDeltaErratum

private lemma outsideY_reconstructor_mem :
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ stMkEuc2 0 (max (-z 0 - 1) 0)) ∈ reconstructorSet 2 2 := by
  rw [mem_reconstructorSet_iff]
  refine ⟨1, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [stMkEuc2, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
    abs_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (abs_nonneg _)]
  have hmax : |max (-z₁ 0 - 1) 0 - max (-z₂ 0 - 1) 0| ≤ |z₁ 0 - z₂ 0| :=
    (stAbs_max_sub_max_le (-z₁ 0 - 1) (-z₂ 0 - 1)).trans_eq <| by
      have hid : (-z₁ 0 - 1) - (-z₂ 0 - 1) = -(z₁ 0 - z₂ 0) := by ring
      rw [hid, abs_neg]
  have hsqrt : |z₁ 0 - z₂ 0| ≤ √(|z₁ 0 - z₂ 0| ^ 2 + |z₁ 1 - z₂ 1| ^ 2) :=
    (Real.sqrt_sq (abs_nonneg _)).symm.le.trans <|
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact hmax.trans hsqrt

private lemma outsideY_zero_on_consistent :
    ∀ z ∈ consistentDataSet (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) 1,
      stMkEuc2 0 (max (-z 0 - 1) 0) = 0 := by
  intro z hz
  rw [mem_consistentDataSet_iff] at hz
  have hz0 : -1 ≤ z 0 := by
    by_contra hlt
    push Not at hlt
    have hlb : -z 0 ≤ sInf ((fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u - z‖) '' nonnegCone 2) := by
      refine le_csInf ⟨‖(0 : EuclideanSpace ℝ (Fin 2)) - z‖, 0, zero_mem_nonnegCone 2, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      have hcomp : |u 0 - z 0| ≤ ‖u - z‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - z) 0
      have hpos : 0 ≤ u 0 - z 0 := by linarith [hu 0]
      exact (show -z 0 ≤ |u 0 - z 0| by rw [abs_of_nonneg hpos]; linarith [hu 0]).trans hcomp
    simp only [LinearMap.id_apply] at hz
    linarith
  ext i
  fin_cases i
  · simp [stMkEuc2]
  · simp [stMkEuc2]; linarith

private lemma outsideY_minimizer_eq :
    let K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
    let Ψ1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ stMkEuc2 0 (max (-z 0 - 1) 0)
    let y : EuclideanSpace ℝ (Fin 2) := stMkEuc2 (-2) 2
    let w := adaptiveWeights stFwdDiff1D2 0 1 (1 / 2) (Ψ1 y)
    minimizerSet K stFwdDiff1D2 0 1 (1 / 2) 1 Ψ1 y = {stMkEuc2 0 (2 - w 0 / 2)} := by
  intro K Ψ1 y w
  let xLim : EuclideanSpace ℝ (Fin 2) := stMkEuc2 0 (2 - w 0 / 2)
  have hw0_le : w 0 ≤ 1 := (adaptiveWeights_mem_Ioc_and_eq_one_iff stFwdDiff1D2 (0 : _ →ₗ[ℝ] _)
    one_pos (by norm_num : (1 / 2 : ℝ) < 1) (Ψ1 y) |>.1 0).2
  have hx_mem : xLim ∈ nonnegCone 2 := fun i ↦ by
    fin_cases i
    · norm_num [xLim, stMkEuc2]
    · dsimp [xLim, stMkEuc2]; linarith
  have hgrad0 : gradMag stFwdDiff1D2 0 xLim 0 = 2 - w 0 / 2 := by
    rw [gradMag_apply]
    simp only [stFwdDiff1D2, LinearMap.coe_mk, AddHom.coe_mk, xLim, stMkEuc2,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, LinearMap.zero_apply,
      PiLp.zero_apply, zero_pow two_ne_zero, add_zero]
    exact Real.sqrt_sq (by linarith)
  have hgrad1 : gradMag stFwdDiff1D2 0 xLim 1 = 0 := by
    rw [gradMag_apply]; norm_num [stFwdDiff1D2, xLim, stMkEuc2]
  let g : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := gradPair (stMkEuc2 1 0) 0
  let ν : EuclideanSpace ℝ (Fin 2) := stMkEuc2 (w 0 - 4) 0
  refine stMinimizerSet_eq_singleton_of_strict_cert K stFwdDiff1D2 0 one_pos one_pos (1 / 2) Ψ1 y
    hx_mem (by simp [K, LinearMap.ker_id]) g ν (fun i ↦ ?_) ?_ ?_
  · fin_cases i
    · refine ⟨fun _ ↦ ?_, fun h ↦ False.elim (by linarith [hgrad0 ▸ h])⟩
      change g (Sum.inl 0) = stFwdDiff1D2 xLim 0 / gradMag stFwdDiff1D2 0 xLim 0 ∧
        g (Sum.inr 0) =
          (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) xLim 0 /
            gradMag stFwdDiff1D2 0 xLim 0
      rw [hgrad0]
      simp [g, stFwdDiff1D2, xLim, stMkEuc2, div_self (by linarith : (2 - w 0 / 2 : ℝ) ≠ 0)]
    · exact ⟨fun h ↦ False.elim (h hgrad1), fun _ ↦ by norm_num [g, stMkEuc2]⟩
  · rw [mem_innerFrechetNormalCone_nonnegCone_iff]
    refine ⟨hx_mem, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨by simp [ν, stMkEuc2]; linarith, fun hpos ↦ False.elim (by simp [stMkEuc2] at hpos)⟩
    · exact ⟨by simp [ν, stMkEuc2], fun _ ↦ by simp [ν, stMkEuc2]⟩
  · have hKadj : (LinearMap.toContinuousLinearMap K).adjoint (K xLim - y) =
        stMkEuc2 2 (-(w 0 / 2)) := by
      apply ext_inner_right ℝ; intro z
      rw [stInner_adjoint_euc2, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [K, LinearMap.id_apply, PiLp.sub_apply, xLim, y, stMkEuc2,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, dotProduct, Fin.sum_univ_two]
      ring
    have hDadj : (LinearMap.toContinuousLinearMap (gradOp stFwdDiff1D2 0)).adjoint
        (diagWeightOp w g) = stMkEuc2 (-w 0) (w 0) := by
      apply ext_inner_right ℝ; intro z
      rw [inner_adjoint_gradOp_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [diagWeightOp_apply_inl, diagWeightOp_apply_inr, g, gradPair_apply_inl,
        gradPair_apply_inr, PiLp.zero_apply, zero_mul, mul_zero, add_zero, stFwdDiff1D2,
        LinearMap.coe_mk, AddHom.coe_mk, stMkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_trivial, dotProduct, Fin.sum_univ_two]
      ring
    rw [hKadj, hDadj, one_smul]
    ext i
    fin_cases i <;> simp [ν, stMkEuc2] <;> ring

/-- Counterexample showing that omitting `y ∈ consistentDataSet K δ` breaks uniform-on-`Y^δ`
reconstructor stability in both image and gradient-magnitude norms: all other hypotheses
(including `m ≤ n`, `ker K ⊓ ker (gradOp D_h D_v) = ⊥`, `0 < η`, `0 < p < 1`, `0 < lam`, `0 < δ`,
`Ψ_k, ΨStar ∈ reconstructorSet m n`, uniform convergence on `consistentDataSet K δ` in image and
gradient magnitude, and unique minimizers) hold, yet `x` converges outside
`minimizerSet K D_h D_v η p lam ΨStar y`. -/
theorem counterexample_reconstructor_stability_outside_Y_delta :
    ∃ (m n : ℕ) (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (η p lam δ : ℝ)
      (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (ΨStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (y : EuclideanSpace ℝ (Fin m)) (x : ℕ → EuclideanSpace ℝ (Fin n))
      (xLim : EuclideanSpace ℝ (Fin n)),
      m ≤ n ∧ LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ ∧
      0 < η ∧ 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < δ ∧
      (∀ k, Ψ k ∈ reconstructorSet m n) ∧ ΨStar ∈ reconstructorSet m n ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ consistentDataSet K δ,
        ∑ i : Fin n, |Ψ k z i - ΨStar z i| ≤ ε) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ consistentDataSet K δ,
        ∑ i : Fin n, |gradMag D_h D_v (Ψ k z) i - gradMag D_h D_v (ΨStar z) i| ≤ ε) ∧
      (∀ k, minimizerSet K D_h D_v η p lam (Ψ k) y = {x k}) ∧
      y ∉ consistentDataSet K δ ∧
      Tendsto x atTop (𝓝 xLim) ∧
      xLim ∉ minimizerSet K D_h D_v η p lam ΨStar y := by
  let K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
  let Ψ1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ stMkEuc2 0 (max (-z 0 - 1) 0)
  let Ψ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ Ψ1
  let ΨStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let y : EuclideanSpace ℝ (Fin 2) := stMkEuc2 (-2) 2
  let w : EuclideanSpace ℝ (Fin 2) := adaptiveWeights stFwdDiff1D2 0 1 (1 / 2) (Ψ1 y)
  let xLim : EuclideanSpace ℝ (Fin 2) := stMkEuc2 0 (2 - w 0 / 2)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xLim
  have hw0_spec := adaptiveWeights_mem_Ioc_and_eq_one_iff stFwdDiff1D2 (0 : _ →ₗ[ℝ] _)
    one_pos (by norm_num : (1 / 2 : ℝ) < 1) (Ψ1 y)
  have hw0_lt : w 0 < 1 := lt_of_le_of_ne (hw0_spec.1 0).2 fun h1 ↦ by
    have hg0 : gradMag stFwdDiff1D2 0 (Ψ1 y) 0 = 0 := (hw0_spec.2 0).1 h1
    rw [gradMag_apply] at hg0; norm_num [Ψ1, y, stFwdDiff1D2, stMkEuc2] at hg0
  have hy_not : y ∉ consistentDataSet K 1 := fun hy ↦ by
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (outsideY_zero_on_consistent y hy)
    norm_num [Ψ1, y, stMkEuc2] at h1
  have hnot_lim : xLim ∉ minimizerSet K stFwdDiff1D2 0 1 (1 / 2) 1 ΨStar y := by
    intro hmem
    have hcmp := (isMinOn_iff.1 ((mem_minimizerSet_iff ..).1 hmem).2) (stMkEuc2 0 (3 / 2))
      (fun i ↦ by fin_cases i <;> norm_num [stMkEuc2])
    have hwStar : ∀ i, adaptiveWeights stFwdDiff1D2 0 1 (1 / 2) (ΨStar y) i = 1 := fun i ↦ by
      rw [adaptiveWeights_apply, adaptiveWeightScalar_def]; norm_num [ΨStar, gradMag_zero]
    have hJx : weightedTVObj K stFwdDiff1D2 0 1 (1 / 2) 1 ΨStar y xLim =
        4 + (w 0 / 2) ^ 2 + (2 - w 0 / 2) := by
      rw [weightedTVObj_def, weightedTVReg_def, Fin.sum_univ_two,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hgm0 : gradMag stFwdDiff1D2 0 xLim 0 = 2 - w 0 / 2 := by
        rw [gradMag_apply]
        simp only [stFwdDiff1D2, LinearMap.coe_mk, AddHom.coe_mk, xLim, stMkEuc2,
          Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, LinearMap.zero_apply,
          PiLp.zero_apply, zero_pow two_ne_zero, add_zero]
        exact Real.sqrt_sq (by linarith [(hw0_spec.1 0).2])
      have hgm1 : gradMag stFwdDiff1D2 0 xLim 1 = 0 := by
        rw [gradMag_apply]; norm_num [stFwdDiff1D2, xLim, stMkEuc2]
      rw [hwStar 0, hwStar 1, hgm0, hgm1]; norm_num [K, xLim, y, stMkEuc2]
    have hJz : weightedTVObj K stFwdDiff1D2 0 1 (1 / 2) 1 ΨStar y (stMkEuc2 0 (3 / 2)) =
        23 / 4 := by
      rw [weightedTVObj_def, weightedTVReg_def, Fin.sum_univ_two,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hgm0 : gradMag stFwdDiff1D2 0 (stMkEuc2 0 (3 / 2)) 0 = 3 / 2 := by
        rw [gradMag_apply]
        have hsub : stFwdDiff1D2 (stMkEuc2 0 (3 / 2)) 0 ^ 2 +
            ((0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
              (stMkEuc2 0 (3 / 2)) 0) ^ 2 = (3 / 2 : ℝ) ^ 2 := by norm_num [stFwdDiff1D2, stMkEuc2]
        rw [hsub, Real.sqrt_sq (by norm_num)]
      have hgm1 : gradMag stFwdDiff1D2 0 (stMkEuc2 0 (3 / 2)) 1 = 0 := by
        rw [gradMag_apply]; norm_num [stFwdDiff1D2, stMkEuc2]
      rw [hwStar 0, hwStar 1, hgm0, hgm1]; norm_num [K, y, stMkEuc2]
    rw [hJx, hJz] at hcmp
    have hsq : (1 - w 0) ^ 2 ≤ 0 := by linarith
    exact hw0_lt.ne (by nlinarith [sq_nonneg (1 - w 0)])
  refine ⟨2, 2, K, stFwdDiff1D2, 0, 1, 1 / 2, 1, 1, Ψ, ΨStar, y, x, xLim,
    le_rfl, by simp [K, LinearMap.ker_id], one_pos, by norm_num, by norm_num, one_pos, one_pos,
    fun _ ↦ outsideY_reconstructor_mem, stLipschitz_const _,
    fun ε hε ↦ ⟨0, fun _ _ z hz ↦ ?_⟩, fun ε hε ↦ ⟨0, fun _ _ z hz ↦ ?_⟩,
    fun _ ↦ outsideY_minimizer_eq, hy_not, tendsto_const_nhds, hnot_lim⟩
  · have hz0 : Ψ1 z = 0 := outsideY_zero_on_consistent z hz
    dsimp only [Ψ, ΨStar]
    rw [hz0]
    simp [hε.le]
  · have hz0 : Ψ1 z = 0 := outsideY_zero_on_consistent z hz
    dsimp only [Ψ, ΨStar]
    rw [hz0]
    simp [hε.le]

end OutsideYDeltaErratum

/-! ### Non-Uniqueness and Non-Convergence Counterexamples to Stability -/

section StabilityNonUniquenessErrata

private lemma stability_w_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    4 / 5 < adaptiveWeightScalar 1 (1 / 2) (r * √2) ∧
      adaptiveWeightScalar 1 (1 / 2) (r * √2) < 1 := by
  have hu : 0 < r * √2 := by positivity
  have hspec := adaptiveWeightScalar_mem_Ioc_and_eq_one_iff (u := r * √2)
    one_pos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨?_, lt_of_le_of_ne hspec.1.2 fun h1 ↦ hu.ne' (hspec.2.1 h1)⟩
  set w := adaptiveWeightScalar 1 (1 / 2) (r * √2)
  have hw_pos : 0 < w := hspec.1.1
  have hden_pos : 0 < √(1 ^ 2 + (r * √2) ^ 2) := by positivity
  have hdiv_nn : 0 ≤ 1 / √(1 ^ 2 + (r * √2) ^ 2) := by positivity
  have hpow4 : w ^ 4 = (1 / (1 + 2 * r ^ 2)) := by
    have hw_def : w = (1 / √(1 ^ 2 + (r * √2) ^ 2)) ^ (1 / 2 : ℝ) := by
      simp [w, adaptiveWeightScalar_def]; norm_num
    rw [hw_def, ← Real.rpow_natCast, ← Real.rpow_mul hdiv_nn]
    norm_num [Real.rpow_two, div_pow]
    rw [Real.sq_sqrt (by positivity)]
    have hsq : (r * √2) ^ 2 = 2 * r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hsq]
  have hr2 : 1 + 2 * r ^ 2 ≤ 9 / 8 := by nlinarith
  have hlt : (4 / 5 : ℝ) ^ 4 < w ^ 4 := by
    rw [hpow4, lt_div_iff₀ (by positivity)]
    nlinarith
  by_contra hle
  push Not at hle
  have : w ^ 4 ≤ (4 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hw_pos.le hle 4
  linarith

private lemma stability_kkt_eq_zero (w s : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hxK : stCt2x3 x = stMkEuc2 (4 - (1 / 2) * (1 - w) * √2 + s) (3 + (1 - w) * √2))
    (W : EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3))
    (hWg : diagWeightOp W g =
      gradPair (stMkEuc3 (w / √2) (-(w / √2)) 0) (stMkEuc3 (w / √2) (-(w / √2)) 0)) :
    2 • (LinearMap.toContinuousLinearMap stCt2x3).adjoint
        (stCt2x3 x - stMkEuc2 (4 - √2 / 2 + s) (3 + √2)) +
      (1 : ℝ) • (LinearMap.toContinuousLinearMap (gradOp stFwdDiff1D3 stFwdDiff1D3)).adjoint
        (diagWeightOp W g) + 0 = 0 := by
  apply ext_inner_right ℝ; intro z
  rw [inner_zero_left, add_zero, inner_add_left, ← Nat.cast_smul_eq_nsmul ℝ 2,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    LinearMap.coe_toContinuousLinearMap', real_inner_smul_left, one_mul,
    inner_adjoint_gradOp_left, hxK]
  have hKval : ⟪stMkEuc2 (4 - (1 / 2) * (1 - w) * √2 + s) (3 + (1 - w) * √2) -
        stMkEuc2 (4 - √2 / 2 + s) (3 + √2), stCt2x3 z⟫ =
      (w * √2 / 2) * (z 0 + z 2) - w * √2 * z 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [PiLp.sub_apply, stCt2x3, LinearMap.coe_mk, AddHom.coe_mk, stMkEuc2,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  have hDval : ∑ i : Fin 3, (diagWeightOp W g (Sum.inl i) * stFwdDiff1D3 z i +
      diagWeightOp W g (Sum.inr i) * stFwdDiff1D3 z i) =
      -(w * √2) * (z 0 + z 2) + 2 * (w * √2) * z 1 := by
    rw [hWg, Fin.sum_univ_three]
    have h2div : 2 / √2 = √2 := by
      rw [div_eq_iff (Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2))]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [gradPair_apply_inl, gradPair_apply_inr, stFwdDiff1D3, LinearMap.coe_mk,
      AddHom.coe_mk, stMkEuc3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc
      w / √2 * (z 1 - z 0) + w / √2 * (z 1 - z 0) +
          (-(w / √2) * (z 2 - z 1) + -(w / √2) * (z 2 - z 1)) + (0 * 0 + 0 * 0)
          = w * (2 / √2) * (2 * z 1 - z 0 - z 2) := by ring
      _ = w * √2 * (2 * z 1 - z 0 - z 2) := by rw [h2div]
      _ = -(w * √2) * (z 0 + z 2) + 2 * (w * √2) * z 1 := by ring
  rw [hKval, hDval]
  simp only [Nat.cast_ofNat]
  ring

private lemma stability_even_minimizer_eq {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4)
    (hs : |s| ≤ 1 / 4) (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hΨ : Ψ (stMkEuc2 (4 - √2 / 2 + s) (3 + √2)) = stMkEuc3 0 0 r) :
    let w := adaptiveWeightScalar 1 (1 / 2) (r * √2)
    let x := stMkEuc3 (3 + (1 - w) * √2) (3 + (1 - w) * √2) (1 - (3 / 2) * (1 - w) * √2 + s)
    minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 Ψ
      (stMkEuc2 (4 - √2 / 2 + s) (3 + √2)) = {x} := by
  intro w x
  set y := stMkEuc2 (4 - √2 / 2 + s) (3 + √2)
  obtain ⟨hw_gt, hw_lt⟩ := stability_w_bounds hr0 hr1
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsqrt2_pos : 0 < √2 := by positivity
  have hs_ge : -(1 / 4 : ℝ) ≤ s := (abs_le.1 hs).1
  have hs_le : s ≤ 1 / 4 := (abs_le.1 hs).2
  have hb_pos : 0 < 3 + (1 - w) * √2 := by nlinarith
  have hc_pos : 0 < 1 - (3 / 2) * (1 - w) * √2 + s := by nlinarith
  have hx_cone : x ∈ nonnegCone 3 := fun i ↦ by
    fin_cases i
    · exact hb_pos.le
    · exact hb_pos.le
    · exact hc_pos.le
  have hbc : 0 < (3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s) := by nlinarith
  have hgm0 : gradMag stFwdDiff1D3 stFwdDiff1D3 x 0 = 0 := by
    rw [gradMag_apply]; norm_num [stFwdDiff1D3, x, stMkEuc3]
  have hgm1 : gradMag stFwdDiff1D3 stFwdDiff1D3 x 1 =
      ((3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s)) * √2 := by
    rw [gradMag_apply]
    have hdiff : stFwdDiff1D3 x 1 =
        -((3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s)) := by
      simp [stFwdDiff1D3, x, stMkEuc3]
    rw [hdiff, show (-((3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s))) ^ 2 +
        (-((3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s))) ^ 2 =
        ((3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s)) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbc.le]
  have hgm2 : gradMag stFwdDiff1D3 stFwdDiff1D3 x 2 = 0 := by
    rw [gradMag_apply]; norm_num [stFwdDiff1D3, x, stMkEuc3]
  have hW : adaptiveWeights stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) (Ψ y) = stMkEuc3 1 w 1 := by
    have hgm := stGradMag_00r hr0.le
    ext i; rw [adaptiveWeights_apply, hΨ]
    fin_cases i
    · change adaptiveWeightScalar 1 (1 / 2)
          (gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 0 0 r) 0) = 1
      rw [hgm.1]; simp [adaptiveWeightScalar_def]
    · change adaptiveWeightScalar 1 (1 / 2)
          (gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 0 0 r) 1) = w
      rw [hgm.2.1]
    · change adaptiveWeightScalar 1 (1 / 2)
          (gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 0 0 r) 2) = 1
      rw [hgm.2.2]; simp [adaptiveWeightScalar_def]
  let g : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
    gradPair (stMkEuc3 (w / √2) (-(1 / √2)) 0) (stMkEuc3 (w / √2) (-(1 / √2)) 0)
  refine stMinimizerSet_eq_singleton_of_strict_cert stCt2x3 stFwdDiff1D3 stFwdDiff1D3 one_pos
    one_pos (1 / 2) Ψ y hx_cone (stKer_ct2x3_constGradSubspace_eq_bot_of_flat0 stFwdDiff1D3 hgm0)
    g 0 (fun i ↦ ?_) ?_ ?_
  · fin_cases i
    · refine ⟨fun h ↦ False.elim (h hgm0), fun _ ↦ ?_⟩
      change g (Sum.inl 0) ^ 2 + g (Sum.inr 0) ^ 2 < 1
      have hsq : g (Sum.inl 0) ^ 2 + g (Sum.inr 0) ^ 2 = w ^ 2 := by
        simp only [g, gradPair_apply_inl, gradPair_apply_inr, stMkEuc3, Matrix.cons_val_zero]
        rw [← two_mul, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hsq]; nlinarith
    · refine ⟨fun _ ↦ ?_, fun h ↦ False.elim ((mul_pos hbc hsqrt2_pos).ne' (hgm1 ▸ h))⟩
      have hdv : stFwdDiff1D3 x 1 =
          -((3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s)) := by
        simp [stFwdDiff1D3, x, stMkEuc3]
      change g (Sum.inl 1) = stFwdDiff1D3 x 1 / gradMag stFwdDiff1D3 stFwdDiff1D3 x 1 ∧
        g (Sum.inr 1) = stFwdDiff1D3 x 1 / gradMag stFwdDiff1D3 stFwdDiff1D3 x 1
      rw [hgm1, hdv, neg_div, div_mul_eq_div_div, div_self hbc.ne', one_div]
      simp [g, gradPair_apply_inl, gradPair_apply_inr, stMkEuc3]
    · exact ⟨fun h ↦ False.elim (h hgm2), fun _ ↦ by norm_num [g, stMkEuc3]⟩
  · rw [mem_innerFrechetNormalCone_nonnegCone_iff]
    exact ⟨hx_cone, fun _ ↦ ⟨le_rfl, fun _ ↦ rfl⟩⟩
  · refine stability_kkt_eq_zero w s x ?_ _ g ?_
    · ext i; fin_cases i
      · simp [stCt2x3, x, stMkEuc2, stMkEuc3]; ring
      · simp [stCt2x3, x, stMkEuc2, stMkEuc3]
    · ext j; rcases j with i | i
      · rw [diagWeightOp_apply_inl, hW]
        fin_cases i <;> simp [g, stMkEuc3]; ring
      · rw [diagWeightOp_apply_inr, hW]
        fin_cases i <;> simp [g, stMkEuc3]; ring

private lemma stability_odd_minimizer_eq {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4)
    (hs : |s| ≤ 1 / 4) (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hΨ : Ψ (stMkEuc2 (4 - √2 / 2 + s) (3 + √2)) = stMkEuc3 r 0 0) :
    let w := adaptiveWeightScalar 1 (1 / 2) (r * √2)
    let x := stMkEuc3 (1 - (3 / 2) * (1 - w) * √2 + s) (3 + (1 - w) * √2) (3 + (1 - w) * √2)
    minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 Ψ
      (stMkEuc2 (4 - √2 / 2 + s) (3 + √2)) = {x} := by
  intro w x
  set y := stMkEuc2 (4 - √2 / 2 + s) (3 + √2)
  obtain ⟨hw_gt, hw_lt⟩ := stability_w_bounds hr0 hr1
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsqrt2_pos : 0 < √2 := by positivity
  have hs_ge : -(1 / 4 : ℝ) ≤ s := (abs_le.1 hs).1
  have hs_le : s ≤ 1 / 4 := (abs_le.1 hs).2
  have hb_pos : 0 < 3 + (1 - w) * √2 := by nlinarith
  have ha_pos : 0 < 1 - (3 / 2) * (1 - w) * √2 + s := by nlinarith
  have hx_cone : x ∈ nonnegCone 3 := fun i ↦ by
    fin_cases i
    · exact ha_pos.le
    · exact hb_pos.le
    · exact hb_pos.le
  have hba : 0 < (3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s) := by nlinarith
  have hgm0 : gradMag stFwdDiff1D3 stFwdDiff1D3 x 0 =
      ((3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s)) * √2 := by
    rw [gradMag_apply]
    have hdiff : stFwdDiff1D3 x 0 =
        (3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s) := by
      simp [stFwdDiff1D3, x, stMkEuc3]
    rw [hdiff, show ((3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s)) ^ 2 +
        ((3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s)) ^ 2 =
        ((3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s)) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hba.le]
  have hgm1 : gradMag stFwdDiff1D3 stFwdDiff1D3 x 1 = 0 := by
    rw [gradMag_apply]; norm_num [stFwdDiff1D3, x, stMkEuc3]
  have hgm2 : gradMag stFwdDiff1D3 stFwdDiff1D3 x 2 = 0 := by
    rw [gradMag_apply]; norm_num [stFwdDiff1D3, x, stMkEuc3]
  have hW : adaptiveWeights stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) (Ψ y) = stMkEuc3 w 1 1 := by
    have hgm := stGradMag_r00 hr0.le
    ext i; rw [adaptiveWeights_apply, hΨ]
    fin_cases i
    · change adaptiveWeightScalar 1 (1 / 2)
          (gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 r 0 0) 0) = w
      rw [hgm.1]
    · change adaptiveWeightScalar 1 (1 / 2)
          (gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 r 0 0) 1) = 1
      rw [hgm.2.1]; simp [adaptiveWeightScalar_def]
    · change adaptiveWeightScalar 1 (1 / 2)
          (gradMag stFwdDiff1D3 stFwdDiff1D3 (stMkEuc3 r 0 0) 2) = 1
      rw [hgm.2.2]; simp [adaptiveWeightScalar_def]
  let g : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
    gradPair (stMkEuc3 (1 / √2) (-(w / √2)) 0) (stMkEuc3 (1 / √2) (-(w / √2)) 0)
  refine stMinimizerSet_eq_singleton_of_strict_cert stCt2x3 stFwdDiff1D3 stFwdDiff1D3 one_pos
    one_pos (1 / 2) Ψ y hx_cone (stKer_ct2x3_constGradSubspace_eq_bot_of_flat1 stFwdDiff1D3 hgm1)
    g 0 (fun i ↦ ?_) ?_ ?_
  · fin_cases i
    · refine ⟨fun _ ↦ ?_, fun h ↦ False.elim ((mul_pos hba hsqrt2_pos).ne' (hgm0 ▸ h))⟩
      have hdv : stFwdDiff1D3 x 0 =
          (3 + (1 - w) * √2) - (1 - (3 / 2) * (1 - w) * √2 + s) := by
        simp [stFwdDiff1D3, x, stMkEuc3]
      change g (Sum.inl 0) = stFwdDiff1D3 x 0 / gradMag stFwdDiff1D3 stFwdDiff1D3 x 0 ∧
        g (Sum.inr 0) = stFwdDiff1D3 x 0 / gradMag stFwdDiff1D3 stFwdDiff1D3 x 0
      rw [hgm0, hdv, div_mul_eq_div_div, div_self hba.ne', one_div]
      simp [g, gradPair_apply_inl, gradPair_apply_inr, stMkEuc3]
    · refine ⟨fun h ↦ False.elim (h hgm1), fun _ ↦ ?_⟩
      change g (Sum.inl 1) ^ 2 + g (Sum.inr 1) ^ 2 < 1
      have hsq : g (Sum.inl 1) ^ 2 + g (Sum.inr 1) ^ 2 = w ^ 2 := by
        simp only [g, gradPair_apply_inl, gradPair_apply_inr, stMkEuc3, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        rw [neg_sq, ← two_mul, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hsq]; nlinarith
    · exact ⟨fun h ↦ False.elim (h hgm2), fun _ ↦ by norm_num [g, stMkEuc3]⟩
  · rw [mem_innerFrechetNormalCone_nonnegCone_iff]
    exact ⟨hx_cone, fun _ ↦ ⟨le_rfl, fun _ ↦ rfl⟩⟩
  · refine stability_kkt_eq_zero w s x ?_ _ g ?_
    · ext i; fin_cases i
      · simp [stCt2x3, x, stMkEuc2, stMkEuc3]; ring
      · simp [stCt2x3, x, stMkEuc2, stMkEuc3]
    · ext j; rcases j with i | i
      · rw [diagWeightOp_apply_inl, hW]
        fin_cases i <;> simp [g, stMkEuc3]; ring
      · rw [diagWeightOp_apply_inr, hW]
        fin_cases i <;> simp [g, stMkEuc3]; ring

private lemma stability_limit_two_minimizers :
    stabXA0 ∈ minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 (fun _ ↦ 0) stabY0 ∧
      stabXB0 ∈ minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 (fun _ ↦ 0) stabY0 ∧
      stabXA0 ≠ stabXB0 ∧
      ∃ x₀ ∈ nonnegCone 3, stCt2x3 x₀ = stabY0 := by
  have hA := unicity_y0_dual_and_min.2.2.2
  have htvB : tvFunctional stFwdDiff1D3 stFwdDiff1D3 stabXB0 =
      tvFunctional stFwdDiff1D3 stFwdDiff1D3 stabXA0 := by
    rw [tvFunctional_def, tvFunctional_def, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0B : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXB0 0 = 2 * √2 := by
      rw [gradMag_apply]
      have hs : stFwdDiff1D3 stabXB0 0 ^ 2 + stFwdDiff1D3 stabXB0 0 ^ 2 = 2 ^ 2 * 2 := by
        norm_num [stFwdDiff1D3, stabXB0, stMkEuc3]
      rw [hs, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h1B : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXB0 1 = 0 := by
      rw [gradMag_apply]; norm_num [stFwdDiff1D3, stabXB0, stMkEuc3]
    have h2B : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXB0 2 = 0 := by
      rw [gradMag_apply]; norm_num [stFwdDiff1D3, stabXB0, stMkEuc3]
    have h0A : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 0 = 0 := by
      rw [gradMag_apply]; norm_num [stFwdDiff1D3, stabXA0, stMkEuc3]
    have h1A : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 1 = 2 * √2 := by
      rw [gradMag_apply]
      have hs : stFwdDiff1D3 stabXA0 1 ^ 2 + stFwdDiff1D3 stabXA0 1 ^ 2 = 2 ^ 2 * 2 := by
        norm_num [stFwdDiff1D3, stabXA0, stMkEuc3]
      rw [hs, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h2A : gradMag stFwdDiff1D3 stFwdDiff1D3 stabXA0 2 = 0 := by
      rw [gradMag_apply]; norm_num [stFwdDiff1D3, stabXA0, stMkEuc3]
    rw [h0B, h1B, h2B, h0A, h1A, h2A]; ring
  have hB := min_of_eq_obj_stabXA0 stabXB0
    (fun i ↦ by fin_cases i <;> norm_num [stabXB0, stMkEuc3])
    (by ext i; fin_cases i <;> norm_num [stCt2x3, stabXB0, stabXA0, stMkEuc2, stMkEuc3]) htvB
  have hne : stabXA0 ≠ stabXB0 := fun h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
    norm_num [stabXA0, stabXB0, stMkEuc3] at h0
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨hA, hB, hne, stMkEuc3 (4 - √2 / 2) (3 + √2) 0, ?_, ?_⟩
  · intro i; fin_cases i
    · norm_num [stMkEuc3]; linarith
    · norm_num [stMkEuc3]; positivity
    · norm_num [stMkEuc3]
  · ext i; fin_cases i <;> simp [stCt2x3, stabY0, stMkEuc2, stMkEuc3]

private lemma tendsto_r_seq_zero :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (4 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
  have h1 : 1 / ε < 4 * ((k : ℝ) + 1) := by linarith
  calc
    (1 : ℝ) / (4 * ((k : ℝ) + 1)) < 1 / (1 / ε) :=
      one_div_lt_one_div_of_lt (one_div_pos.2 hε) h1
    _ = ε := one_div_one_div ε

private lemma stability_subseq_convergence
    (r s : ℕ → ℝ) (hr_tend : Tendsto r atTop (𝓝 0)) (hs_tend : Tendsto s atTop (𝓝 0))
    (x : ℕ → EuclideanSpace ℝ (Fin 3))
    (hx_even : ∀ j, let w := adaptiveWeightScalar 1 (1 / 2) (r (2 * j) * √2)
      x (2 * j) = stMkEuc3 (3 + (1 - w) * √2) (3 + (1 - w) * √2)
        (1 - (3 / 2) * (1 - w) * √2 + s (2 * j)))
    (hx_odd : ∀ j, let w := adaptiveWeightScalar 1 (1 / 2) (r (2 * j + 1) * √2)
      x (2 * j + 1) = stMkEuc3 (1 - (3 / 2) * (1 - w) * √2 + s (2 * j + 1))
        (3 + (1 - w) * √2) (3 + (1 - w) * √2)) :
    Tendsto (fun j ↦ x (2 * j)) atTop (𝓝 stabXA0) ∧
      Tendsto (fun j ↦ x (2 * j + 1)) atTop (𝓝 stabXB0) ∧
      ¬ ∃ xLim, Tendsto x atTop (𝓝 xLim) := by
  let wSeq : ℕ → ℝ := fun k ↦ adaptiveWeightScalar 1 (1 / 2) (r k * √2)
  have hw_tend : Tendsto wSeq atTop (𝓝 1) := by
    have h0 : adaptiveWeightScalar 1 (1 / 2) 0 = 1 := by simp [adaptiveWeightScalar_def]
    rw [← h0]
    have hmul := hr_tend.mul_const √2
    rw [zero_mul] at hmul
    exact ((continuous_adaptiveWeightScalar one_pos (1 / 2)).continuousAt.tendsto).comp hmul
  have hb_tend : Tendsto (fun k ↦ 3 + (1 - wSeq k) * √2) atTop (𝓝 3) := by
    have hlim : Tendsto (fun k ↦ 3 + (1 - wSeq k) * √2) atTop (𝓝 (3 + (1 - 1) * √2)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.sub hw_tend).mul_const √2)
    simpa only [sub_self, zero_mul, add_zero] using hlim
  have hc_tend : Tendsto (fun k ↦ 1 - (3 / 2) * (1 - wSeq k) * √2 + s k) atTop (𝓝 1) := by
    have hlim : Tendsto (fun k ↦ 1 - (3 / 2) * (1 - wSeq k) * √2 + s k) atTop
        (𝓝 (1 - (3 / 2) * (1 - 1) * √2 + 0)) :=
      (tendsto_const_nhds.sub
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hw_tend)).mul_const √2)).add hs_tend
    simpa only [sub_self, mul_zero, zero_mul, sub_zero, add_zero] using hlim
  have heven_sub : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
    Filter.tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_left j two_pos) tendsto_id
  have hodd_sub : Tendsto (fun j : ℕ ↦ 2 * j + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun j : ℕ ↦ Nat.le_succ_of_le (Nat.le_mul_of_pos_left j two_pos))
      tendsto_id
  have hxA : Tendsto (fun j ↦ x (2 * j)) atTop (𝓝 stabXA0) := by
    have hpi : Tendsto (fun j ↦ stMkEuc3 (3 + (1 - wSeq (2 * j)) * √2)
        (3 + (1 - wSeq (2 * j)) * √2)
        (1 - (3 / 2) * (1 - wSeq (2 * j)) * √2 + s (2 * j))) atTop (𝓝 stabXA0) := by
      refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto).comp
        (tendsto_pi_nhds.2 fun i ↦ ?_)
      fin_cases i
      · exact hb_tend.comp heven_sub
      · exact hb_tend.comp heven_sub
      · exact hc_tend.comp heven_sub
    have heq : (fun j ↦ x (2 * j)) = fun j ↦ stMkEuc3 (3 + (1 - wSeq (2 * j)) * √2)
        (3 + (1 - wSeq (2 * j)) * √2)
        (1 - (3 / 2) * (1 - wSeq (2 * j)) * √2 + s (2 * j)) :=
      funext fun j ↦ hx_even j
    rwa [heq]
  have hxB : Tendsto (fun j ↦ x (2 * j + 1)) atTop (𝓝 stabXB0) := by
    have hpi : Tendsto (fun j ↦ stMkEuc3 (1 - (3 / 2) * (1 - wSeq (2 * j + 1)) * √2 +
        s (2 * j + 1)) (3 + (1 - wSeq (2 * j + 1)) * √2)
        (3 + (1 - wSeq (2 * j + 1)) * √2)) atTop (𝓝 stabXB0) := by
      refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto).comp
        (tendsto_pi_nhds.2 fun i ↦ ?_)
      fin_cases i
      · exact hc_tend.comp hodd_sub
      · exact hb_tend.comp hodd_sub
      · exact hb_tend.comp hodd_sub
    have heq : (fun j ↦ x (2 * j + 1)) = fun j ↦
        stMkEuc3 (1 - (3 / 2) * (1 - wSeq (2 * j + 1)) * √2 + s (2 * j + 1))
          (3 + (1 - wSeq (2 * j + 1)) * √2) (3 + (1 - wSeq (2 * j + 1)) * √2) :=
      funext fun j ↦ hx_odd j
    rwa [heq]
  refine ⟨hxA, hxB, fun ⟨xLim, hxLim⟩ ↦ ?_⟩
  have hlimA : stabXA0 = xLim := tendsto_nhds_unique hxA (hxLim.comp heven_sub)
  have hlimB : stabXB0 = xLim := tendsto_nhds_unique hxB (hxLim.comp hodd_sub)
  exact stability_limit_two_minimizers.2.2.1 (hlimA.trans hlimB.symm)

/-- Non-uniqueness and non-convergence counterexample to unconditional noise stability: even when
`m ≤ n`, `ker K ⊓ ker (gradOp D_h D_v) = ⊥`, `0 < η`, `0 < p < 1`, `0 < lam`,
`Ψ ∈ reconstructorSet m n`, `y₀ = K x₀` (`x₀ ∈ nonnegCone n`), `0 < δ k → 0`, `‖y k - y₀‖ ≤ δ k`,
and every `y k` admits a unique minimizer `x k`, the noiseless objective can admit two distinct
minimizers `xA ≠ xB` with `x (2 * j) → xA` and `x (2 * j + 1) → xB`, so `x` does not converge. -/
theorem counterexample_noise_stability_nonuniqueness :
    ∃ (m n : ℕ) (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (y₀ : EuclideanSpace ℝ (Fin m)) (δ : ℕ → ℝ)
      (y : ℕ → EuclideanSpace ℝ (Fin m)) (x : ℕ → EuclideanSpace ℝ (Fin n))
      (xA xB : EuclideanSpace ℝ (Fin n)),
      m ≤ n ∧ LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ ∧
      0 < η ∧ 0 < p ∧ p < 1 ∧ 0 < lam ∧ Ψ ∈ reconstructorSet m n ∧
      (∃ x₀ ∈ nonnegCone n, K x₀ = y₀) ∧
      (∀ k, 0 < δ k ∧ ‖y k - y₀‖ ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ k, minimizerSet K D_h D_v η p lam Ψ (y k) = {x k}) ∧
      xA ∈ minimizerSet K D_h D_v η p lam Ψ y₀ ∧
      xB ∈ minimizerSet K D_h D_v η p lam Ψ y₀ ∧
      xA ≠ xB ∧
      Tendsto (fun j ↦ x (2 * j)) atTop (𝓝 xA) ∧
      Tendsto (fun j ↦ x (2 * j + 1)) atTop (𝓝 xB) ∧
      ¬ ∃ xLim, Tendsto x atTop (𝓝 xLim) := by
  let Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ stMkEuc3 (max (-(z 0 - stabY0 0)) 0) 0 (max (z 0 - stabY0 0) 0)
  let r : ℕ → ℝ := fun k ↦ 1 / (4 * ((k : ℝ) + 1))
  let s : ℕ → ℝ := fun k ↦ if k % 2 = 0 then r k else -(r k)
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ stMkEuc2 (4 - √2 / 2 + s k) (3 + √2)
  let x : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦
    let w := adaptiveWeightScalar 1 (1 / 2) (r k * √2)
    if k % 2 = 0 then
      stMkEuc3 (3 + (1 - w) * √2) (3 + (1 - w) * √2) (1 - (3 / 2) * (1 - w) * √2 + s k)
    else
      stMkEuc3 (1 - (3 / 2) * (1 - w) * √2 + s k) (3 + (1 - w) * √2) (3 + (1 - w) * √2)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by positivity
  have hr_le : ∀ k, r k ≤ 1 / 4 := fun k ↦ by
    dsimp [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs_le : ∀ k, |s k| ≤ 1 / 4 := fun k ↦ by
    by_cases hk : k % 2 = 0
    · simp only [s, hk, ↓reduceIte, abs_of_pos (hr_pos k)]; exact hr_le k
    · simp only [s, hk, ↓reduceIte, abs_neg, abs_of_pos (hr_pos k)]; exact hr_le k
  have hΨ_rec : Ψ ∈ reconstructorSet 2 3 := by
    rw [mem_reconstructorSet_iff]
    refine ⟨2, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [NNReal.coe_ofNat, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]
    simp only [Ψ, stMkEuc3, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
      abs_zero, zero_pow two_ne_zero]
    have h1 := stAbs_max_sub_max_le (-(z₁ 0 - stabY0 0)) (-(z₂ 0 - stabY0 0))
    have h2 := stAbs_max_sub_max_le (z₁ 0 - stabY0 0) (z₂ 0 - stabY0 0)
    rw [show -(z₁ 0 - stabY0 0) - -(z₂ 0 - stabY0 0) = -(z₁ 0 - z₂ 0) by ring, abs_neg] at h1
    rw [show (z₁ 0 - stabY0 0) - (z₂ 0 - stabY0 0) = z₁ 0 - z₂ 0 by ring] at h2
    have hsq : |max (-(z₁ 0 - stabY0 0)) 0 - max (-(z₂ 0 - stabY0 0)) 0| ^ 2 + 0 +
        |max (z₁ 0 - stabY0 0) 0 - max (z₂ 0 - stabY0 0) 0| ^ 2 ≤
        4 * (|z₁ 0 - z₂ 0| ^ 2 + |z₁ 1 - z₂ 1| ^ 2) := by
      have hp1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hp2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith [sq_nonneg |z₁ 0 - z₂ 0|, sq_nonneg |z₁ 1 - z₂ 1|]
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    calc
      √(_ + _ + _) ≤ √(4 * (|z₁ 0 - z₂ 0| ^ 2 + |z₁ 1 - z₂ 1| ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = 2 * √(|z₁ 0 - z₂ 0| ^ 2 + |z₁ 1 - z₂ 1| ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), h4]
  have hy_norm : ∀ k, ‖y k - stabY0‖ ≤ r k := fun k ↦ by
    have hsq : ‖y k - stabY0‖ ^ 2 = s k ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [y, stabY0, stMkEuc2]
    have hs2 : s k ^ 2 = r k ^ 2 := by by_cases hk : k % 2 = 0 <;> simp [s, hk]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, hs2, Real.sqrt_sq (hr_pos k).le]
  have huniq : ∀ k, minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 Ψ (y k) =
      {x k} := fun k ↦ by
    by_cases hk : k % 2 = 0
    · have h0 : y k 0 - stabY0 0 = r k := by
        simp only [y, s, hk, ↓reduceIte, stabY0, stMkEuc2, Matrix.cons_val_zero]
        ring
      have hΨk : Ψ (y k) = stMkEuc3 0 0 (r k) := by
        dsimp only [Ψ]
        rw [h0, max_eq_right (neg_nonpos.2 (hr_pos k).le), max_eq_left (hr_pos k).le]
      simpa only [x, y, hk, ↓reduceIte] using
        stability_even_minimizer_eq (hr_pos k) (hr_le k) (hs_le k) Ψ hΨk
    · have h0 : y k 0 - stabY0 0 = -r k := by
        simp only [y, s, hk, ↓reduceIte, stabY0, stMkEuc2, Matrix.cons_val_zero]
        ring
      have hΨk : Ψ (y k) = stMkEuc3 (r k) 0 0 := by
        dsimp only [Ψ]
        rw [h0, neg_neg, max_eq_left (hr_pos k).le, max_eq_right (neg_nonpos.2 (hr_pos k).le)]
      simpa only [x, y, hk, ↓reduceIte] using
        stability_odd_minimizer_eq (hr_pos k) (hr_le k) (hs_le k) Ψ hΨk
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_r_seq_zero
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hk : k % 2 = 0
    · dsimp only [s]; rw [ite_eq_left hk, abs_of_pos (hr_pos k)]
    · dsimp only [s]; rw [ite_eq_right hk, abs_neg, abs_of_pos (hr_pos k)]
  have hsub := stability_subseq_convergence r s tendsto_r_seq_zero hs_tend x
    (fun j ↦ by simp [x]) (fun j ↦ by simp [x])
  have hΨ_y0 : Ψ stabY0 = 0 := by
    ext i; fin_cases i <;> simp [Ψ, stMkEuc3]
  have hminA : stabXA0 ∈ minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 Ψ stabY0 := by
    have h0 := stability_limit_two_minimizers.1
    rw [mem_minimizerSet_iff, isMinOn_iff] at h0 ⊢
    refine ⟨h0.1, fun z hz ↦ ?_⟩
    have hcmp := h0.2 z hz
    simp only [weightedTVObj_def, weightedTVReg_def, hΨ_y0] at hcmp ⊢
    exact hcmp
  have hminB : stabXB0 ∈ minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 Ψ stabY0 := by
    have h0 := stability_limit_two_minimizers.2.1
    rw [mem_minimizerSet_iff, isMinOn_iff] at h0 ⊢
    refine ⟨h0.1, fun z hz ↦ ?_⟩
    have hcmp := h0.2 z hz
    simp only [weightedTVObj_def, weightedTVReg_def, hΨ_y0] at hcmp ⊢
    exact hcmp
  exact ⟨2, 3, stCt2x3, stFwdDiff1D3, stFwdDiff1D3, 1, 1 / 2, 1, Ψ, stabY0, r, y, x, stabXA0,
    stabXB0, by omega, stKer_ct2x3_fwdDiff1D3_eq_bot stFwdDiff1D3, one_pos, by norm_num,
    by norm_num, one_pos, hΨ_rec, stability_limit_two_minimizers.2.2.2,
    fun k ↦ ⟨hr_pos k, hy_norm k⟩, tendsto_r_seq_zero, huniq, hminA, hminB,
    stability_limit_two_minimizers.2.2.1, hsub⟩

/-- Non-uniqueness and non-convergence counterexample to unconditional reconstructor stability and
ground-truth convergence: even when `m ≤ n`, `ker K ⊓ ker (gradOp D_h D_v) = ⊥`, `0 < η`,
`0 < p < 1`, `0 < lam`, `0 < δ`, `y₀ ∈ consistentDataSet K δ`, `Ψ k, ΨStar ∈ reconstructorSet m n`,
`Ψ k → ΨStar` uniformly on `consistentDataSet K δ` in both image and gradient-magnitude norms,
`imageLoss, gradLoss → 0` against `xGT = 0` at `y₀`, and every `Ψ k` admits a unique minimizer
`x k`, the limit objective can still admit two distinct minimizers `xA ≠ xB` with distinct
convergent subsequences `x (2 * j) → xA` and `x (2 * j + 1) → xB`, so `x` fails to converge. -/
theorem counterexample_reconstructor_stability_nonuniqueness :
    ∃ (m n : ℕ) (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (η p lam δ : ℝ)
      (Ψ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (ΨStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (xGT : EuclideanSpace ℝ (Fin n))
      (y₀ : EuclideanSpace ℝ (Fin m)) (x : ℕ → EuclideanSpace ℝ (Fin n))
      (xA xB : EuclideanSpace ℝ (Fin n)),
      m ≤ n ∧ LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ ∧
      0 < η ∧ 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < δ ∧
      (∀ k, Ψ k ∈ reconstructorSet m n) ∧ ΨStar ∈ reconstructorSet m n ∧
      xGT ∈ nonnegCone n ∧ ΨStar = (fun _ ↦ xGT) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ consistentDataSet K δ,
        ∑ i : Fin n, |Ψ k z i - ΨStar z i| ≤ ε) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ consistentDataSet K δ,
        ∑ i : Fin n, |gradMag D_h D_v (Ψ k z) i - gradMag D_h D_v (ΨStar z) i| ≤ ε) ∧
      Tendsto (fun k ↦ ∑ i : Fin n, |Ψ k y₀ i - xGT i|) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∑ i : Fin n, |gradMag D_h D_v (Ψ k y₀) i - gradMag D_h D_v xGT i|)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ imageLoss 1 (fun _ ↦ xGT) (fun _ ↦ Ψ k y₀)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ gradLoss 1 D_h D_v (fun _ ↦ xGT) (fun _ ↦ Ψ k y₀)) atTop (𝓝 0) ∧
      y₀ ∈ consistentDataSet K δ ∧
      (∀ k, minimizerSet K D_h D_v η p lam (Ψ k) y₀ = {x k}) ∧
      xA ∈ minimizerSet K D_h D_v η p lam ΨStar y₀ ∧
      xB ∈ minimizerSet K D_h D_v η p lam ΨStar y₀ ∧
      xA ≠ xB ∧
      Tendsto (fun j ↦ x (2 * j)) atTop (𝓝 xA) ∧
      Tendsto (fun j ↦ x (2 * j + 1)) atTop (𝓝 xB) ∧
      ¬ ∃ xLim, Tendsto x atTop (𝓝 xLim) := by
  let r : ℕ → ℝ := fun k ↦ 1 / (4 * ((k : ℝ) + 1))
  let Ψ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun k _ ↦ if k % 2 = 0 then stMkEuc3 0 0 (r k) else stMkEuc3 (r k) 0 0
  let ΨStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let x : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦
    let w := adaptiveWeightScalar 1 (1 / 2) (r k * √2)
    if k % 2 = 0 then
      stMkEuc3 (3 + (1 - w) * √2) (3 + (1 - w) * √2) (1 - (3 / 2) * (1 - w) * √2)
    else
      stMkEuc3 (1 - (3 / 2) * (1 - w) * √2) (3 + (1 - w) * √2) (3 + (1 - w) * √2)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by positivity
  have hr_le : ∀ k, r k ≤ 1 / 4 := fun k ↦ by
    dsimp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have himg_eq : ∀ k (z : EuclideanSpace ℝ (Fin 2)),
      ∑ i : Fin 3, |Ψ k z i - 0| = r k := fun k _ ↦ by
    rw [Fin.sum_univ_three]
    by_cases hk : k % 2 = 0
    · dsimp only [Ψ]; rw [ite_eq_left hk]; simp [stMkEuc3, abs_of_pos (hr_pos k)]
    · dsimp only [Ψ]; rw [ite_eq_right hk]; simp [stMkEuc3, abs_of_pos (hr_pos k)]
  have hgrad_eq : ∀ k (z : EuclideanSpace ℝ (Fin 2)),
      ∑ i : Fin 3, |gradMag stFwdDiff1D3 stFwdDiff1D3 (Ψ k z) i -
        gradMag stFwdDiff1D3 stFwdDiff1D3 0 i| = r k * √2 := fun k _ ↦ by
    rw [Fin.sum_univ_three]
    simp only [gradMag_zero, PiLp.zero_apply, sub_zero, abs_of_nonneg (gradMag_nonneg ..)]
    by_cases hk : k % 2 = 0
    · have hg := stGradMag_00r (hr_pos k).le
      dsimp only [Ψ]; rw [ite_eq_left hk, hg.1, hg.2.1, hg.2.2]; ring
    · have hg := stGradMag_r00 (hr_pos k).le
      dsimp only [Ψ]; rw [ite_eq_right hk, hg.1, hg.2.1, hg.2.2]; ring
  have hr2_tend : Tendsto (fun k ↦ r k * √2) atTop (𝓝 0) := by
    have h := tendsto_r_seq_zero.mul_const √2
    rwa [zero_mul] at h
  have himg_tend : Tendsto (fun k ↦ ∑ i : Fin 3, |Ψ k stabY0 i - 0|) atTop (𝓝 0) := by
    rw [show (fun k ↦ ∑ i : Fin 3, |Ψ k stabY0 i - 0|) = r from funext fun k ↦ himg_eq k stabY0]
    exact tendsto_r_seq_zero
  have hgrad_tend :
      Tendsto (fun k ↦ ∑ i : Fin 3, |gradMag stFwdDiff1D3 stFwdDiff1D3 (Ψ k stabY0) i -
        gradMag stFwdDiff1D3 stFwdDiff1D3 0 i|) atTop (𝓝 0) := by
    rw [show (fun k ↦ ∑ i : Fin 3, |gradMag stFwdDiff1D3 stFwdDiff1D3 (Ψ k stabY0) i -
        gradMag stFwdDiff1D3 stFwdDiff1D3 0 i|) = fun k ↦ r k * √2 from
      funext fun k ↦ hgrad_eq k stabY0]
    exact hr2_tend
  have hloss_img : Tendsto (fun k ↦ imageLoss 1 (fun _ ↦ 0) (fun _ ↦ Ψ k stabY0)) atTop (𝓝 0) := by
    have heq : (fun k ↦ imageLoss 1 (fun _ ↦ 0) (fun _ ↦ Ψ k stabY0)) = fun k ↦ r k ^ 2 :=
      funext fun k ↦ by
        rw [imageLoss_def, Fin.sum_univ_one, zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three]
        by_cases hk : k % 2 = 0
        · dsimp only [Ψ]; rw [ite_eq_left hk]; simp [stMkEuc3]
        · dsimp only [Ψ]; rw [ite_eq_right hk]; simp [stMkEuc3]
    rw [heq]
    have h := tendsto_r_seq_zero.pow 2
    rwa [zero_pow two_ne_zero] at h
  have hloss_grad :
      Tendsto (fun k ↦ gradLoss 1 stFwdDiff1D3 stFwdDiff1D3 (fun _ ↦ 0) (fun _ ↦ Ψ k stabY0))
        atTop (𝓝 0) := by
    have heq : (fun k ↦ gradLoss 1 stFwdDiff1D3 stFwdDiff1D3 (fun _ ↦ 0) (fun _ ↦ Ψ k stabY0)) =
        fun k ↦ 2 * r k ^ 2 := funext fun k ↦ by
      rw [gradLoss_def, Fin.sum_univ_one, gradMag_zero, zero_sub, norm_neg,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      by_cases hk : k % 2 = 0
      · have hg := stGradMag_00r (hr_pos k).le
        dsimp only [Ψ]; rw [ite_eq_left hk, hg.1, hg.2.1, hg.2.2]
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      · have hg := stGradMag_r00 (hr_pos k).le
        dsimp only [Ψ]; rw [ite_eq_right hk, hg.1, hg.2.1, hg.2.2]
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [heq]
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_r_seq_zero.pow 2)
    simpa only [zero_pow two_ne_zero, mul_zero] using h
  obtain ⟨x₀, hx₀_cone, hx₀_eq⟩ := stability_limit_two_minimizers.2.2.2
  have hy_cons : stabY0 ∈ consistentDataSet stCt2x3 1 :=
    mem_consistentDataSet_of_exists stCt2x3
      ⟨x₀, hx₀_cone, by rw [hx₀_eq, sub_self, norm_zero]; exact zero_le_one⟩
  have huniq : ∀ k, minimizerSet stCt2x3 stFwdDiff1D3 stFwdDiff1D3 1 (1 / 2) 1 (Ψ k) stabY0 =
      {x k} := fun k ↦ by
    have hs0 : |(0 : ℝ)| ≤ 1 / 4 := by norm_num
    have hY : stabY0 = stMkEuc2 (4 - √2 / 2 + 0) (3 + √2) := by
      ext i; fin_cases i <;> simp [stabY0, stMkEuc2]
    by_cases hk : k % 2 = 0
    · have hΨk : Ψ k (stMkEuc2 (4 - √2 / 2 + 0) (3 + √2)) = stMkEuc3 0 0 (r k) := by
        dsimp only [Ψ]; rw [ite_eq_left hk]
      have hres := stability_even_minimizer_eq (hr_pos k) (hr_le k) hs0 (Ψ k) hΨk
      simpa [hY, x, hk] using hres
    · have hΨk : Ψ k (stMkEuc2 (4 - √2 / 2 + 0) (3 + √2)) = stMkEuc3 (r k) 0 0 := by
        dsimp only [Ψ]; rw [ite_eq_right hk]
      have hres := stability_odd_minimizer_eq (hr_pos k) (hr_le k) hs0 (Ψ k) hΨk
      simpa [hY, x, hk] using hres
  have hsub := stability_subseq_convergence r (fun _ ↦ 0) tendsto_r_seq_zero tendsto_const_nhds x
    (fun j ↦ by simp [x]) (fun j ↦ by simp [x])
  refine ⟨2, 3, stCt2x3, stFwdDiff1D3, stFwdDiff1D3, 1, 1 / 2, 1, 1, Ψ, ΨStar, 0, stabY0, x,
    stabXA0, stabXB0, by omega, stKer_ct2x3_fwdDiff1D3_eq_bot stFwdDiff1D3, one_pos, by norm_num,
    by norm_num, one_pos, one_pos, fun _ ↦ stLipschitz_const _, stLipschitz_const _,
    zero_mem_nonnegCone 3, rfl, ?_, ?_, himg_tend, hgrad_tend, hloss_img, hloss_grad, hy_cons,
    huniq, stability_limit_two_minimizers.1, stability_limit_two_minimizers.2.1,
    stability_limit_two_minimizers.2.2.1, hsub⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 tendsto_r_seq_zero) ε hε
    refine ⟨N, fun k hk z _ ↦ ?_⟩
    have hΨz : ΨStar z = 0 := rfl
    rw [hΨz]
    simp only [PiLp.zero_apply]
    rw [himg_eq k z]
    have hk' := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos k)] at hk'
    exact hk'.le
  · intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hr2_tend) ε hε
    refine ⟨N, fun k hk z _ ↦ ?_⟩
    have hΨz : ΨStar z = 0 := rfl
    rw [hΨz, hgrad_eq k z]
    have hk' := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk'
    exact hk'.le

end StabilityNonUniquenessErrata

end Papers.arxiv_2501_09845
