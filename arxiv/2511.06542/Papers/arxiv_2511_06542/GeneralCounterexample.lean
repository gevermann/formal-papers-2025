module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaegeun Song, Zhong Zheng, Bing Li,
   Lingzhou Xue, "Collapsing Categories for Regression with Mixed Predictors", arXiv:2511.06542
   (v1), https://arxiv.org/abs/2511.06542. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06542.ConsistencyGeneral
public import Papers.arxiv_2511_06542.LinearIrrepresentable

/-!
# Counterexample to Unweighted Projection/Irrepresentability in Nonlinear Regression

Constructs an explicit noiseless heteroskedastic Gaussian GLM instance (`m = 4`, `p = 1`, `s = 3`,
`sizes = ![2, 1, 1]`, `X = I_4`, weights `h = ![1, 4, 1, 1]`, true group coefficients
`γ₀ = (4, 2, 0)`, `β₀ = (4, 4, 2, 0)`, `Y = X β₀`) showing that the unweighted orthogonal
projection `Q_{XA}` and unweighted Assumption 1 (`irrepVector`, printed in Theorem 3.1,
`\label{theorem:category collapsing: nonlinear case}`) do **not** suffice for category collapsing
consistency:
1. Unweighted Assumption 1 holds trivially (`irrepVector X sizes γ₀ = 0`).
2. The Hessian-weighted irrepresentable condition fails (`P_H v₀ - v₀ ∉ sameGroupSubdiffSum sizes`).
3. For every tuning parameter `lam ∈ (0, 1 / 4)`, no global minimizer `βHat` of the GPVF-LASSO
   objective collapses categories `0` and `1` (`βHat 0 ≠ βHat 1`).

## Main declarations

- `heteroskedasticGaussianLoss`, `heteroskedasticGaussianLoss_def`: heteroskedastic Gaussian GLM
  negative log-likelihood `(1 / 2) ∑_u ∑_i h_{ui} (Y_{ui} - η_{ui})²`.
- `theorem_nonlinear_unweighted_irrep_counterexample`: full counterexample showing unweighted
  Assumption 1 holds while Hessian-weighted irrepresentability and category collapsing fail for all
  `lam ∈ (0, 1 / 4)`.

## Source correspondence

Counterexample to the unweighted conditions in Theorem 3.1
(`\label{theorem:category collapsing: nonlinear case}`, Section 3.1 of
`Collapsing_Categories_for_Regression_with_Mixed_Predictors.tex`).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius NNReal Pointwise

namespace Papers.arxiv_2511_06542

section HeteroskedasticCounterexample

/-- Heteroskedastic Gaussian negative log-likelihood loss
`ρ(Y, η) = (1 / 2) ∑_{u=1}^m ∑_{i=1}^{n_u} h_{ui} (Y_{ui} - η_{ui})²`. -/
noncomputable def heteroskedasticGaussianLoss {m : ℕ} {n : Fin m → ℕ}
    (h : ∀ u : Fin m, Fin (n u) → ℝ) (Y η : RespVec n) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin m, ∑ i : Fin (n u), h u i * (Y u i - η u i) ^ 2

/-- Definitional unfolding of `heteroskedasticGaussianLoss`. -/
theorem heteroskedasticGaussianLoss_def {m : ℕ} {n : Fin m → ℕ}
    (h : ∀ u : Fin m, Fin (n u) → ℝ) (Y η : RespVec n) :
    heteroskedasticGaussianLoss h Y η =
      (1 / 2 : ℝ) * ∑ u : Fin m, ∑ i : Fin (n u), h u i * (Y u i - η u i) ^ 2 := rfl

private noncomputable def cxVec (a b c d : ℝ) : BlockVec 4 1 :=
  WithLp.toLp 2 ![EuclideanSpace.single 0 a, EuclideanSpace.single 0 b,
    EuclideanSpace.single 0 c, EuclideanSpace.single 0 d]

private noncomputable def cxSizes : Fin 3 → ℕ := ![2, 1, 1]

private noncomputable def cxDesign : ∀ _ : Fin 4, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

private noncomputable def cxWeights : ∀ _ : Fin 4, Fin 1 → ℝ :=
  ![fun _ ↦ 1, fun _ ↦ 4, fun _ ↦ 1, fun _ ↦ 1]

private noncomputable def cxHessOp :
    RespVec (fun _ : Fin 4 ↦ 1) →ₗ[ℝ] RespVec (fun _ : Fin 4 ↦ 1) where
  toFun v := WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun i ↦ cxWeights u i * v u i
  map_add' _ _ := by ext a i; simp [mul_add]
  map_smul' _ _ := by ext a i; simp; ring

private noncomputable def cxGamma0 : BlockVec 3 1 :=
  WithLp.toLp 2 ![EuclideanSpace.single 0 4, EuclideanSpace.single 0 2, EuclideanSpace.single 0 0]

private lemma cx_part : IsContiguousPartition (m := 4) 1 cxSizes :=
  ⟨fun u ↦ by fin_cases u <;> decide, by decide, by decide, fun u ↦ by fin_cases u <;> decide⟩

private lemma cx_collapse_apply (γ : BlockVec 3 1) :
    collapseOp (m := 4) cxSizes γ = cxVec (γ 0 0) (γ 0 0) (γ 1 0) (γ 2 0) := by
  ext u i
  fin_cases i
  have h0 : groupIdx cxSizes cx_part.sum_eq 0 = 0 := by
    rw [← mem_groupMembers_iff_groupIdx_eq cxSizes cx_part.sum_eq, mem_groupMembers]; decide
  have h1 : groupIdx cxSizes cx_part.sum_eq 1 = 0 := by
    rw [← mem_groupMembers_iff_groupIdx_eq cxSizes cx_part.sum_eq, mem_groupMembers]; decide
  have h2 : groupIdx cxSizes cx_part.sum_eq 2 = 1 := by
    rw [← mem_groupMembers_iff_groupIdx_eq cxSizes cx_part.sum_eq, mem_groupMembers]; decide
  have h3 : groupIdx cxSizes cx_part.sum_eq 3 = 2 := by
    rw [← mem_groupMembers_iff_groupIdx_eq cxSizes cx_part.sum_eq, mem_groupMembers]; decide
  fin_cases u <;>
    simp [collapseOp_apply cxSizes cx_part.sum_eq, h0, h1, h2, h3, cxVec]

private lemma cx_betweenSubgrad :
    betweenSubgrad (m := 4) cxSizes cxGamma0 = cxVec 2 2 (-1) (-3) := by
  rw [betweenSubgrad_def, cx_collapse_apply]
  have hact : activePairs (m := 4) cxSizes = {(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    decide
  have hnorm_pos : ∀ c : ℝ, 0 < c →
      ‖EuclideanSpace.single (0 : Fin 1) c‖⁻¹ * c = 1 := by
    intro c hc
    rw [PiLp.norm_single, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hc.ne']
  rw [hact]
  simp only [Finset.sum_insert (by decide : (0, 2) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (0, 3) ∉ ({(1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (1, 2) ∉ ({(1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (1, 3) ∉ ({(2, 3)} : Finset (Fin 4 × Fin 4))),
    Finset.sum_singleton]
  ext u i
  fin_cases i
  fin_cases u <;>
    simp [cxVec, cxGamma0, ← PiLp.single_sub, blockEmbed_apply_self,
      blockEmbed_apply_of_ne] <;>
    norm_num

private lemma cx_unweighted_irrep :
    irrepVector cxDesign cxSizes cxGamma0 = 0 ∧
      irrepVector cxDesign cxSizes cxGamma0 ∈ (1 - (1 / 2 : ℝ)) • sameGroupSubdiffSum cxSizes := by
  have hgram_id : ∀ z : BlockVec 4 1, gramOp cxDesign z = z := by
    intro z
    rw [gramOp_def]
    ext u i
    fin_cases i; fin_cases u <;> simp [cxDesign, Matrix.toEuclideanLin]
  let γ_v : BlockVec 3 1 := WithLp.toLp 2
    ![EuclideanSpace.single 0 2, EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 (-3)]
  have hA_v : collapseOp (m := 4) cxSizes γ_v = betweenSubgrad (m := 4) cxSizes cxGamma0 := by
    rw [cx_betweenSubgrad, cx_collapse_apply]
    simp [γ_v]
  have hred_apply : reducedGramOp cxDesign cxSizes γ_v =
      (collapseOp (m := 4) cxSizes).adjoint (betweenSubgrad (m := 4) cxSizes cxGamma0) := by
    rw [← hA_v]
    change (collapseOp (m := 4) cxSizes).adjoint
      (gramOp cxDesign (collapseOp (m := 4) cxSizes γ_v)) = _
    rw [hgram_id]
  have hinv : linMapInv (reducedGramOp cxDesign cxSizes)
      ((collapseOp (m := 4) cxSizes).adjoint (betweenSubgrad (m := 4) cxSizes cxGamma0)) = γ_v := by
    have hbij := bijective_reducedGramOp (m := 4) (s := 3) (p := 1)
      (n := fun _ ↦ 1) cx_part.pos cx_part.sum_eq
      (fun u v₁ v₂ hv ↦ by
        ext i; fin_cases i
        have h0 := congrFun hv ⟨0, by decide⟩
        change (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec v₁ ⟨0, by decide⟩ =
          (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec v₂ ⟨0, by decide⟩ at h0
        simpa only [Matrix.one_mulVec] using h0)
    rw [← hred_apply]
    exact linMapInv_apply_apply hbij γ_v
  have hzero : irrepVector cxDesign cxSizes cxGamma0 = 0 := by
    rw [irrepVector_def, irrepProj_def, hinv, hgram_id, hA_v, sub_self]
  exact ⟨hzero, by rw [hzero]; exact ⟨0, zero_mem_sameGroupSubdiffSum cxSizes, smul_zero _⟩⟩

private lemma cx_weighted_irrep_fails :
    hessianProjOp cxSizes cxDesign cxHessOp (betweenSubgrad (m := 4) cxSizes cxGamma0) -
      betweenSubgrad (m := 4) cxSizes cxGamma0 ∉ sameGroupSubdiffSum cxSizes := by
  intro hmem
  let M : BlockVec 3 1 →ₗ[ℝ] BlockVec 3 1 :=
    (collapseOp (m := 4) cxSizes).adjoint ∘ₗ (blockDesignOp cxDesign).adjoint ∘ₗ cxHessOp ∘ₗ
      blockDesignOp cxDesign ∘ₗ collapseOp cxSizes
  let γ_H : BlockVec 3 1 := WithLp.toLp 2
    ![EuclideanSpace.single 0 (4 / 5), EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 (-3)]
  have hM_val : M γ_H =
      (collapseOp (m := 4) cxSizes).adjoint (betweenSubgrad (m := 4) cxSizes cxGamma0) := by
    rw [cx_betweenSubgrad]
    ext u i
    fin_cases i
    have hgm0 : groupMembers (m := 4) cxSizes 0 = {0, 1} := by decide
    have hgm1 : groupMembers (m := 4) cxSizes 1 = {2} := by decide
    have hgm2 : groupMembers (m := 4) cxSizes 2 = {3} := by decide
    fin_cases u <;>
      simp [M, cxHessOp, cxDesign, cxWeights, γ_H, cxVec, adjoint_collapseOp_apply,
        hgm0, hgm1, hgm2, cx_collapse_apply, Matrix.toEuclideanLin]
    norm_num
  have hM_unit : IsUnit M := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro γ hγ
    rw [LinearMap.mem_ker] at hγ
    have hinner : ⟪γ, M γ⟫_ℝ = 0 := by rw [hγ, inner_zero_right]
    have hquad : 5 * (γ 0 0) ^ 2 + (γ 1 0) ^ 2 + (γ 2 0) ^ 2 = 0 := by
      rw [← hinner]
      simp only [M, LinearMap.comp_apply, LinearMap.adjoint_inner_right, PiLp.inner_apply,
        Fin.sum_univ_four, cxHessOp, LinearMap.coe_mk, AddHom.coe_mk, cxWeights,
        cx_collapse_apply, cxVec, Fin.sum_univ_one, blockDesignOp_apply, cxDesign,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        RCLike.inner_apply, conj_trivial, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, PiLp.single_apply, ↓reduceIte]
      ring
    have hg0 : γ 0 0 = 0 := by nlinarith [sq_nonneg (γ 0 0), sq_nonneg (γ 1 0), sq_nonneg (γ 2 0)]
    have hg1 : γ 1 0 = 0 := by nlinarith [sq_nonneg (γ 0 0), sq_nonneg (γ 1 0), sq_nonneg (γ 2 0)]
    have hg2 : γ 2 0 = 0 := by nlinarith [sq_nonneg (γ 0 0), sq_nonneg (γ 1 0), sq_nonneg (γ 2 0)]
    ext u i
    fin_cases i; fin_cases u <;> simp [hg0, hg1, hg2]
  have hinv_H : Ring.inverse M
      ((collapseOp (m := 4) cxSizes).adjoint (betweenSubgrad (m := 4) cxSizes cxGamma0)) = γ_H := by
    rw [← hM_val]
    change (Ring.inverse M * M) γ_H = γ_H
    rw [Ring.inverse_mul_cancel M hM_unit, one_apply_eq_self]
  have hPH_val : hessianProjOp cxSizes cxDesign cxHessOp
      (betweenSubgrad (m := 4) cxSizes cxGamma0) =
      cxVec (4 / 5) (16 / 5) (-1) (-3) := by
    change (blockDesignOp cxDesign).adjoint (cxHessOp (blockDesignOp cxDesign
      (collapseOp (m := 4) cxSizes (Ring.inverse M ((collapseOp (m := 4) cxSizes).adjoint
        (betweenSubgrad (m := 4) cxSizes cxGamma0)))))) = _
    rw [hinv_H]
    ext u i
    fin_cases i
    fin_cases u <;>
      (simp only [cxHessOp, LinearMap.coe_mk, AddHom.coe_mk, cxWeights, γ_H, cxVec,
        cx_collapse_apply, adjoint_blockDesignOp_apply, blockDesignOp_apply, cxDesign,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
       norm_num)
  rw [hPH_val, cx_betweenSubgrad, mem_sameGroupSubdiffSum_iff] at hmem
  obtain ⟨α, hα_le, hα_sum⟩ := hmem
  have hinact : inactivePairs (m := 4) cxSizes = {(0, 1)} := by decide
  rw [hinact, Finset.sum_singleton] at hα_sum
  have hcoord0 := congrArg (fun z : BlockVec 4 1 ↦ z 0 0) hα_sum
  simp only [cxVec, PiLp.sub_apply, Matrix.cons_val_zero, blockEmbed_apply_self,
    blockEmbed_apply_of_ne (by decide : (0 : Fin 4) ≠ 1), sub_zero,
    PiLp.single_apply, ↓reduceIte] at hcoord0
  have hnorm01 : |α (0, 1) 0| ≤ 1 := by
    have h1 : |α (0, 1) 0| ≤ ‖α (0, 1)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (α (0, 1)) 0
    exact h1.trans (hα_le (0, 1) (by decide))
  rw [hcoord0] at hnorm01
  norm_num at hnorm01

private lemma pairPenalty_cxVec (lam a b c d : ℝ) :
    pairPenalty (fun _ _ ↦ lam) (cxVec a b c d) =
      lam * (|a - b| + |a - c| + |a - d| + |b - c| + |b - d| + |c - d|) := by
  rw [pairPenalty_def]
  have hord : orderedPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hnorm : ∀ x y : ℝ,
      ‖EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) y‖ = |x - y| := by
    intro x y
    rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
  rw [hord]
  simp only [Finset.sum_insert (by decide : (0, 1) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (0, 2) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (0, 3) ∉ ({(1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (1, 2) ∉ ({(1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (1, 3) ∉ ({(2, 3)} : Finset (Fin 4 × Fin 4))),
    Finset.sum_singleton, pairNorm_apply, cxVec, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hnorm]
  ring

private noncomputable def cxObj (lam a b c d : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - b) ^ 2 + (2 - c) ^ 2 + (0 - d) ^ 2) +
    lam * (|a - b| + |a - c| + |a - d| + |b - c| + |b - d| + |c - d|)

private lemma cxObj_eq (lam a b c d : ℝ) :
    gpvfObj (heteroskedasticGaussianLoss cxWeights) cxDesign
      (blockDesignOp cxDesign (collapseOp cxSizes cxGamma0)) (fun _ _ ↦ lam) (cxVec a b c d) =
      cxObj lam a b c d := by
  rw [gpvfObj_def, heteroskedasticGaussianLoss_def, pairPenalty_cxVec, cxObj]
  congr 1
  rw [Fin.sum_univ_four]
  simp [cxWeights, cxDesign, cxGamma0, cx_collapse_apply, cxVec, Matrix.toEuclideanLin]

private lemma eq_cxVec (z : BlockVec 4 1) :
    z = cxVec (z 0 0) (z 1 0) (z 2 0) (z 3 0) := by
  ext u i
  fin_cases i
  fin_cases u <;> simp [cxVec]

private lemma cx_bound_a_lo {lam a b c : ℝ} (hlam0 : 0 < lam)
    (hmin : ∀ u v w z, cxObj lam a a b c ≤ cxObj lam u v w z) :
    4 - (3 / 4 : ℝ) * lam ≤ a := by
  by_contra hlt
  push Not at hlt
  let δ : ℝ := -(4 * (a - 4) + 3 * lam) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hle := hmin a (a + δ) b c
  dsimp [cxObj] at hle
  have ht1 : |a - (a + δ)| = δ := by rw [show a - (a + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
  have ht2 : |(a + δ) - b| ≤ |a - b| + δ := by
    have := abs_add_le (a - b) δ; rw [abs_of_pos hδ] at this
    rwa [show a - b + δ = (a + δ) - b by ring] at this
  have ht3 : |(a + δ) - c| ≤ |a - c| + δ := by
    have := abs_add_le (a - c) δ; rw [abs_of_pos hδ] at this
    rwa [show a - c + δ = (a + δ) - c by ring] at this
  have hpen_le : lam * (|a - (a + δ)| + |a - b| + |a - c| + |(a + δ) - b| +
      |(a + δ) - c| + |b - c|) ≤
      lam * (|a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c|) + 3 * lam * δ := by
    have : |a - (a + δ)| + |a - b| + |a - c| + |(a + δ) - b| + |(a + δ) - c| + |b - c| ≤
        |a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c| + 3 * δ := by
      simp only [sub_self, abs_zero]; linarith
    nlinarith
  have hquad_diff :
      (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - (a + δ)) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) -
      (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
      4 * (a - 4) * δ + 2 * δ ^ 2 := by ring
  have hneg : (4 * (a - 4) + 3 * lam) * δ + 2 * δ ^ 2 < 0 := by dsimp [δ]; nlinarith
  linarith

private lemma cx_bound_b {lam a b c : ℝ} (hlam0 : 0 < lam)
    (hmin : ∀ u v w z, cxObj lam a a b c ≤ cxObj lam u v w z) :
    2 - 3 * lam ≤ b ∧ b ≤ 2 + 3 * lam := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    let δ : ℝ := -(b - 2 + 3 * lam)
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hle := hmin a a (b + δ) c
    dsimp [cxObj] at hle
    have ht1 : |a - (b + δ)| ≤ |a - b| + δ := by
      have := abs_add_le (a - b) (-δ); rw [abs_neg, abs_of_pos hδ] at this
      rwa [show a - b + -δ = a - (b + δ) by ring] at this
    have ht2 : |(b + δ) - c| ≤ |b - c| + δ := by
      have := abs_add_le (b - c) δ; rw [abs_of_pos hδ] at this
      rwa [show b - c + δ = (b + δ) - c by ring] at this
    have hpen_le : lam * (|a - a| + |a - (b + δ)| + |a - c| + |a - (b + δ)| +
        |a - c| + |(b + δ) - c|) ≤
        lam * (|a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c|) + 3 * lam * δ := by
      nlinarith
    have hquad_diff :
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - (b + δ)) ^ 2 + (0 - c) ^ 2) -
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
        (b - 2) * δ + (1 / 2 : ℝ) * δ ^ 2 := by ring
    have hneg : (b - 2 + 3 * lam) * δ + (1 / 2 : ℝ) * δ ^ 2 < 0 := by dsimp [δ]; nlinarith
    linarith
  · by_contra hgt
    push Not at hgt
    let δ : ℝ := b - 2 - 3 * lam
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hle := hmin a a (b - δ) c
    dsimp [cxObj] at hle
    have ht1 : |a - (b - δ)| ≤ |a - b| + δ := by
      have := abs_add_le (a - b) δ; rw [abs_of_pos hδ] at this
      rwa [show a - b + δ = a - (b - δ) by ring] at this
    have ht2 : |(b - δ) - c| ≤ |b - c| + δ := by
      have := abs_add_le (b - c) (-δ); rw [abs_neg, abs_of_pos hδ] at this
      rwa [show b - c + -δ = (b - δ) - c by ring] at this
    have hpen_le : lam * (|a - a| + |a - (b - δ)| + |a - c| + |a - (b - δ)| +
        |a - c| + |(b - δ) - c|) ≤
        lam * (|a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c|) + 3 * lam * δ := by
      nlinarith
    have hquad_diff :
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - (b - δ)) ^ 2 + (0 - c) ^ 2) -
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
        -(b - 2) * δ + (1 / 2 : ℝ) * δ ^ 2 := by ring
    have hneg : (-(b - 2) + 3 * lam) * δ + (1 / 2 : ℝ) * δ ^ 2 < 0 := by dsimp [δ]; nlinarith
    linarith

private lemma cx_bound_c_hi {lam a b c : ℝ} (hlam0 : 0 < lam)
    (hmin : ∀ u v w z, cxObj lam a a b c ≤ cxObj lam u v w z) :
    c ≤ 3 * lam := by
  by_contra hgt
  push Not at hgt
  let δ : ℝ := c - 3 * lam
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hle := hmin a a b (c - δ)
  dsimp [cxObj] at hle
  have ht1 : |a - (c - δ)| ≤ |a - c| + δ := by
    have := abs_add_le (a - c) δ; rw [abs_of_pos hδ] at this
    rwa [show a - c + δ = a - (c - δ) by ring] at this
  have ht2 : |b - (c - δ)| ≤ |b - c| + δ := by
    have := abs_add_le (b - c) δ; rw [abs_of_pos hδ] at this
    rwa [show b - c + δ = b - (c - δ) by ring] at this
  have hpen_le : lam * (|a - a| + |a - b| + |a - (c - δ)| + |a - b| +
      |a - (c - δ)| + |b - (c - δ)|) ≤
      lam * (|a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c|) + 3 * lam * δ := by
    nlinarith
  have hquad_diff :
      (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - (c - δ)) ^ 2) -
      (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
      -c * δ + (1 / 2 : ℝ) * δ ^ 2 := by ring
  have hneg : (-c + 3 * lam) * δ + (1 / 2 : ℝ) * δ ^ 2 < 0 := by dsimp [δ]; nlinarith
  linarith

private lemma cx_sharp_bc {lam a b c : ℝ} (hcb : c < b) (hba : b < a)
    (hmin : ∀ u v w z, cxObj lam a a b c ≤ cxObj lam u v w z) :
    3 * lam ≤ c ∧ 2 + lam ≤ b := by
  have hc_sharp : 3 * lam ≤ c := by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := min ((b - c) / 2) (3 * lam - c)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_bc : c + δ ≤ b := by
      have := min_le_left ((b - c) / 2) (3 * lam - c); dsimp [δ] at *; linarith
    have hδ_ac : c + δ ≤ a := by linarith
    have hle := hmin a a b (c + δ)
    dsimp [cxObj] at hle
    rw [abs_of_nonneg (by linarith : 0 ≤ a - c), abs_of_nonneg (by linarith : 0 ≤ b - c),
      abs_of_nonneg (by linarith : 0 ≤ a - (c + δ)),
      abs_of_nonneg (by linarith : 0 ≤ b - (c + δ))] at hle
    have hquad_diff :
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - (c + δ)) ^ 2) -
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
        c * δ + (1 / 2 : ℝ) * δ ^ 2 := by ring
    have hpen_diff : lam * (|a - a| + |a - b| + (a - (c + δ)) + |a - b| +
        (a - (c + δ)) + (b - (c + δ))) -
        lam * (|a - a| + |a - b| + (a - c) + |a - b| + (a - c) + (b - c)) = -3 * lam * δ := by ring
    have hδ_le : δ ≤ 3 * lam - c := min_le_right _ _
    have hneg : (c - 3 * lam) * δ + (1 / 2 : ℝ) * δ ^ 2 < 0 := by nlinarith
    linarith
  have hb_sharp : 2 + lam ≤ b := by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := min ((a - b) / 2) (2 + lam - b)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_ab : b + δ ≤ a := by
      have := min_le_left ((a - b) / 2) (2 + lam - b); dsimp [δ] at *; linarith
    have hle := hmin a a (b + δ) c
    dsimp [cxObj] at hle
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b), abs_of_nonneg (by linarith : 0 ≤ b - c),
      abs_of_nonneg (by linarith : 0 ≤ a - (b + δ)),
      abs_of_nonneg (by linarith : 0 ≤ (b + δ) - c)] at hle
    have hquad_diff :
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - (b + δ)) ^ 2 + (0 - c) ^ 2) -
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
        (b - 2) * δ + (1 / 2 : ℝ) * δ ^ 2 := by ring
    have hpen_diff : lam * (|a - a| + (a - (b + δ)) + |a - c| + (a - (b + δ)) +
        |a - c| + ((b + δ) - c)) -
        lam * (|a - a| + (a - b) + |a - c| + (a - b) + |a - c| + (b - c)) = -lam * δ := by ring
    have hδ_le : δ ≤ 2 + lam - b := min_le_right _ _
    have hneg : (b - 2 - lam) * δ + (1 / 2 : ℝ) * δ ^ 2 < 0 := by nlinarith
    linarith
  exact ⟨hc_sharp, hb_sharp⟩

private lemma cx_minimizer_not_collapsed {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4)
    {βHat : BlockVec 4 1}
    (hmin : IsMinOn (gpvfObj (heteroskedasticGaussianLoss cxWeights) cxDesign
      (blockDesignOp cxDesign (collapseOp cxSizes cxGamma0)) (fun _ _ ↦ lam)) Set.univ βHat) :
    βHat 0 ≠ βHat 1 := by
  intro hcoll
  let a := βHat 0 0
  let b := βHat 2 0
  let c := βHat 3 0
  have hβHat_eq : βHat = cxVec a a b c := by
    have hb1 : βHat 1 0 = a := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hcoll.symm
    calc βHat = cxVec (βHat 0 0) (βHat 1 0) (βHat 2 0) (βHat 3 0) := eq_cxVec βHat
      _ = cxVec a a b c := by simp [a, b, c, hb1]
  have hmin_obj : ∀ u v w z, cxObj lam a a b c ≤ cxObj lam u v w z := fun u v w z ↦ by
    have h1 := hmin (Set.mem_univ (cxVec u v w z))
    change gpvfObj (heteroskedasticGaussianLoss cxWeights) cxDesign
      (blockDesignOp cxDesign (collapseOp cxSizes cxGamma0)) (fun _ _ ↦ lam) βHat ≤ _ at h1
    rwa [hβHat_eq, cxObj_eq, cxObj_eq] at h1
  have ha_lo := cx_bound_a_lo hlam0 hmin_obj
  obtain ⟨hb_lo, hb_hi⟩ := cx_bound_b hlam0 hmin_obj
  have hc_hi := cx_bound_c_hi hlam0 hmin_obj
  obtain ⟨hc_sharp, hb_sharp⟩ := cx_sharp_bc (by linarith) (by linarith) hmin_obj
  let δ : ℝ := lam / 28
  have hδ : 0 < δ := by positivity
  have hle := hmin_obj (a - δ) (a - δ) (b - δ) (c - δ)
  dsimp [cxObj] at hle
  have hpen_inv : |a - δ - (a - δ)| + |a - δ - (b - δ)| + |a - δ - (c - δ)| +
      |a - δ - (b - δ)| + |a - δ - (c - δ)| + |b - δ - (c - δ)| =
      |a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c| := by
    simp only [sub_sub_sub_cancel_right]
  rw [hpen_inv] at hle
  have hquad_shift :
      (1 / 2 : ℝ) * ((4 - (a - δ)) ^ 2 + 4 * (4 - (a - δ)) ^ 2 +
        (2 - (b - δ)) ^ 2 + (0 - (c - δ)) ^ 2) -
      (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
      -(5 * (a - 4) + (b - 2) + c) * δ + (7 / 2 : ℝ) * δ ^ 2 := by ring
  have hsum_pos : (1 / 4 : ℝ) * lam ≤ 5 * (a - 4) + (b - 2) + c := by linarith
  have hneg : -(5 * (a - 4) + (b - 2) + c) * δ + (7 / 2 : ℝ) * δ ^ 2 < 0 := by
    dsimp [δ]; nlinarith
  linarith

/-- **Counterexample to unweighted Assumption 1 in nonlinear regression (Theorem 3.1)**:
On the 4-category, 3-group, `p = 1` heteroskedastic Gaussian GLM with contiguous partition
`sizes = ![2, 1, 1]`, identity block designs `X_u = (1)`, observation weights `h = (1, 4, 1, 1)`,
true group vector `γ₀ = (4, 2, 0)` (`β₀ = (4, 4, 2, 0)`), and noiseless response `Y = X β₀`:
1. `sizes = ![2, 1, 1]` is a valid contiguous partition (`IsContiguousPartition 1 sizes`).
2. Unweighted Assumption 1 (`irrepVector X sizes γ₀ ∈ (1 - 1/2) • sameGroupSubdiffSum sizes`)
   holds with `irrepVector X sizes γ₀ = 0`.
3. The Hessian-weighted irrepresentable condition fails (`P_H v₀ - v₀ ∉ sameGroupSubdiffSum sizes`).
4. For every `lam ∈ (0, 1 / 4)`, any global minimizer `βHat` of the GPVF-LASSO objective satisfies
   `βHat 0 ≠ βHat 1`, so `βHat` fails to collapse categories `0` and `1`. -/
theorem theorem_nonlinear_unweighted_irrep_counterexample :
    let sizes : Fin 3 → ℕ := ![2, 1, 1]
    let X : ∀ _ : Fin 4, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let h : ∀ _ : Fin 4, Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 4, fun _ ↦ 1, fun _ ↦ 1]
    let H : RespVec (fun _ : Fin 4 ↦ 1) →ₗ[ℝ] RespVec (fun _ : Fin 4 ↦ 1) :=
      { toFun := fun v ↦ WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun i ↦ h u i * v u i
        map_add' := fun u v ↦ by ext a i; simp [mul_add]
        map_smul' := fun r v ↦ by ext a i; simp; ring }
    let γ₀ : BlockVec 3 1 := WithLp.toLp 2
      ![EuclideanSpace.single 0 4, EuclideanSpace.single 0 2, EuclideanSpace.single 0 0]
    let β₀ : BlockVec 4 1 := collapseOp sizes γ₀
    let Y : RespVec (fun _ : Fin 4 ↦ 1) := blockDesignOp X β₀
    IsContiguousPartition (m := 4) 1 sizes ∧
      irrepVector X sizes γ₀ = 0 ∧
      irrepVector X sizes γ₀ ∈ (1 - (1 / 2 : ℝ)) • sameGroupSubdiffSum sizes ∧
      hessianProjOp sizes X H (betweenSubgrad (m := 4) sizes γ₀) -
        betweenSubgrad (m := 4) sizes γ₀ ∉ sameGroupSubdiffSum sizes ∧
      ∀ lam : ℝ, 0 < lam → lam < 1 / 4 →
        ∀ βHat : BlockVec 4 1,
          IsMinOn (gpvfObj (heteroskedasticGaussianLoss h) X Y (fun _ _ ↦ lam)) Set.univ βHat →
            βHat 0 ≠ βHat 1 :=
  ⟨cx_part, cx_unweighted_irrep.1, cx_unweighted_irrep.2, cx_weighted_irrep_fails,
    fun _ hlam0 hlam1 _ hmin ↦ cx_minimizer_not_collapsed hlam0 hlam1 hmin⟩

end HeteroskedasticCounterexample

end Papers.arxiv_2511_06542
