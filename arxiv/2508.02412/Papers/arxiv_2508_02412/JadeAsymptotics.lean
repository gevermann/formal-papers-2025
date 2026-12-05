module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.JadeLagrangianExpansion
public import Papers.arxiv_2508_02412.SignAlignedTransfer
public import Papers.arxiv_2508_02412.TobiSampleRegularity

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Asymptotic Normality of the Sample 3-JADE Discriminant Estimator

Formalizes Section 6 (`\label{theo:limiting_3}`, Appendix A) and Erratum #3 of Una Radojičić,
Klaus Nordhausen, and Joni Virta, *Unsupervised linear
discrimination using skewness* (`arXiv:2508.02412v1`).
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Matrix, Inner Product, and Hessian Inverse Identities -/

private lemma toEuclideanLin_ofLp_ja {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
private lemma toEuclideanLin_smul_ja {p q : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  ext i; simp only [toEuclideanLin_ofLp_ja, Matrix.smul_mulVec, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul]
private lemma toEuclideanLin_sub_ja {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  ext i; simp only [PiLp.sub_apply, toEuclideanLin_ofLp_ja, Matrix.sub_mulVec, Pi.sub_apply]
private lemma toEuclideanLin_one_ja {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i; rw [toEuclideanLin_ofLp_ja, Matrix.one_mulVec]
private lemma inner_eq_dotProduct_ja {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma orthComplProjMatrix_mul_jadeHessianLimit_inv {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)}
    (hm : m ≠ 0) : let β := mixtureBeta α₁ α₂; let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2; let Δ := (Real.sqrt (1 + β * τ))⁻¹
    orthComplProjMatrix m * (jadeHessianLimit α₁ α₂ m)⁻¹ =
      (-4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3)⁻¹ • orthComplProjMatrix m := by
  dsimp only; have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le; set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂; set τ := ‖m‖ ^ 2; set Δ := (Real.sqrt (1 + β * τ))⁻¹
  set H := jadeHessianLimit α₁ α₂ m; set Q := orthComplProjMatrix m
  set c : ℝ := -4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3
  have hβ : 0 < β := mixtureBeta_pos hα₂ hα; have hγ : 0 < γ := mixtureGamma_pos hα
  have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hc_ne : c ≠ 0 := by dsimp only [c]; positivity
  have hQH : Q * H = c • Q := by
    have hΔ_rpow : (1 + β * τ) ^ (-(1 : ℝ) / 2) = Δ := by
      dsimp only [Δ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; congr 1; ring
    rw [show H = c • ((1 : Matrix (Fin p) (Fin p) ℝ) + lineProjMatrix m) from by
      dsimp only [H, c]; rw [jadeHessianLimit_eq hα₁ hα₂.le hsum hm, hΔ_rpow, lineProjMatrix_def],
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, orthComplProjMatrix_mul_lineProjMatrix,
      add_zero]
  have hdet := (Matrix.isUnit_iff_isUnit_det H).mp (jadeHessianLimit_isUnit hα₂ hα hsum hm)
  have hid : Q = c • (Q * H⁻¹) := by
    calc Q = Q * (H * H⁻¹) := by rw [Matrix.mul_nonsing_inv H hdet, Matrix.mul_one]
      _ = c • (Q * H⁻¹) := by rw [← Matrix.mul_assoc, hQH, Matrix.smul_mul]
  calc Q * H⁻¹ = (c⁻¹ * c) • (Q * H⁻¹) := by rw [inv_mul_cancel₀ hc_ne, one_smul]
    _ = c⁻¹ • Q := by rw [← smul_smul, ← hid]

/-! ### 2. Standardized Orthogonal Gradient Expansion and Linearization -/

private lemma jadeLagrangianGrad_whitenMeasure_std_eq_zero_ja {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)}
    (hm : m ≠ 0) : let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let T₀ := thirdMomentSliceMatrix (whitenMeasure μ_z)
    jadeLagrangianGrad T₀ (‖m‖⁻¹ • m) (2 * jadeObjective T₀ (‖m‖⁻¹ • m)) = 0 := by
  intro μ_z T₀; set u := ‖m‖⁻¹ • m; set τ := ‖m‖ ^ 2; set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂; set Δ := (1 + β * τ) ^ (-(1 : ℝ) / 2)
  have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hu_rpow : u = τ ^ (-(1 : ℝ) / 2) • m := by dsimp only [u, τ]; rw [inv_norm_eq_rpow_sq]
  have hsum_m : ∑ k : Fin p, m.ofLp k ^ 2 = τ := by
    dsimp only [τ]; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hTk_u (k : Fin p) : (T₀ k).toEuclideanLin u =
      (β * γ * Δ ^ 3 * τ ^ ((1 : ℝ) / 2) * m.ofLp k) • m := by
    ext i; rw [toEuclideanLin_ofLp_ja, hu_rpow]; simpa only [Pi.smul_apply, PiLp.smul_apply,
      smul_eq_mul] using congrFun (thirdMomentSliceMatrix_whitened_mulVec hα₁ hα₂ hsum hm k) i
  have huTku (k : Fin p) : u.ofLp ⬝ᵥ (T₀ k).mulVec u.ofLp = β * γ * Δ ^ 3 * τ * m.ofLp k := by
    rw [hu_rpow]; exact thirdMomentSliceMatrix_whitened_quad hα₁ hα₂ hsum hm k
  have hrpow : τ * τ ^ (-(1 : ℝ) / 2) = τ ^ ((1 : ℝ) / 2) := by
    nth_rw 1 [← Real.rpow_one τ]; rw [← Real.rpow_add hτ]; norm_num
  have hobj : jadeObjective T₀ u = β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 := by
    rw [jadeObjective_def]; simp_rw [huTku, show ∀ k, (β * γ * Δ ^ 3 * τ * m.ofLp k) ^ 2 =
      m.ofLp k ^ 2 * (β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 2) from fun _ ↦ by ring,
      ← Finset.sum_mul, hsum_m]; ring
  have hR : ∑ k : Fin p, (u.ofLp ⬝ᵥ (T₀ k).mulVec u.ofLp) • (T₀ k).toEuclideanLin u =
      (jadeObjective T₀ u) • u := by
    rw [hobj]; ext i; simp_rw [huTku, hTk_u]; rw [hu_rpow]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rw [show ∑ k : Fin p, β * γ * Δ ^ 3 * τ * m.ofLp k * (β * γ * Δ ^ 3 * τ ^ ((1 : ℝ) / 2) *
        m.ofLp k * m.ofLp i) = (β ^ 2 * γ ^ 2 * Δ ^ 6 * τ * τ ^ ((1 : ℝ) / 2) * m.ofLp i) *
        ∑ k : Fin p, m.ofLp k ^ 2 from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_m, ← hrpow]; ring
  rw [jadeLagrangianGrad_def, hR, smul_smul]; ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring

private lemma std_jadeLagrangianGrad_isBigOInProb_ja {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let u := ‖m‖⁻¹ • m; let T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))
    IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u)) := by
  dsimp only; have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le; set u := ‖m‖⁻¹ • m
  set T₀ := thirdMomentSliceMatrix
    (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
  set T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))
  have hg₀ : jadeLagrangianGrad T₀ u (2 * jadeObjective T₀ u) = 0 :=
    jadeLagrangianGrad_whitenMeasure_std_eq_zero_ja hα₁ hα₂.le hsum hm
  let a : Fin p → ℝ := fun k ↦ u.ofLp ⬝ᵥ (T₀ k).mulVec u.ofLp
  have hterm_O (k : Fin p) : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      a k • ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin u) +
      (u.ofLp ⬝ᵥ (Real.sqrt n • (T_hat n ω k - T₀ k)).mulVec u.ofLp) • ((T₀ k).toEuclideanLin u) +
      (u.ofLp ⬝ᵥ (Real.sqrt n • (T_hat n ω k - T₀ k)).mulVec u.ofLp) •
        ((T_hat n ω k - T₀ k).toEuclideanLin u) -
      ((u.ofLp ⬝ᵥ (Real.sqrt n • (T_hat n ω k - T₀ k)).mulVec u.ofLp) *
          (u.ofLp ⬝ᵥ (T_hat n ω k - T₀ k).mulVec u.ofLp) +
        2 * (u.ofLp ⬝ᵥ (Real.sqrt n • (T_hat n ω k - T₀ k)).mulVec u.ofLp) * a k) • u) := by
    have ⟨hT_O, hT_o⟩ := std_sampleThirdMomentSlice_isBigOInProb hα₁ hα₂.le hsum m hz k
    have hd_O := isBigOInProb_dotProduct_mulVec u u hT_O
    have hd_o := isLittleOInProb_dotProduct_mulVec u u hT_o
    exact ((((isBigOInProb_toEuclideanLin u hT_O).const_smul (a k)).add
        (hd_O.smul (IsBigOInProb.const _))).add (IsBigOInProb.of_isLittleOInProb
        (hd_O.smul_isLittleOInProb (isLittleOInProb_toEuclideanLin u hT_o)))).sub
      (((IsBigOInProb.of_isLittleOInProb (hd_O.mul_isLittleOInProb hd_o)).add
        ((hd_O.const_smul 2).mul (IsBigOInProb.const (a k)))).smul (IsBigOInProb.const u))
  refine ((isBigOInProb_sum hterm_O).const_smul 4).congr_ae_eventually
    (.of_forall fun n ↦ .of_forall fun ω ↦ ?_)
  change _ = Real.sqrt n • jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u)
  symm
  have hq (k : Fin p) : u.ofLp ⬝ᵥ (T_hat n ω k).mulVec u.ofLp =
      a k + u.ofLp ⬝ᵥ (T_hat n ω k - T₀ k).mulVec u.ofLp := by
    dsimp only [a]; rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  have hl (k : Fin p) : (T_hat n ω k).toEuclideanLin u =
      (T₀ k).toEuclideanLin u + (T_hat n ω k - T₀ k).toEuclideanLin u := by
    ext i; simp only [PiLp.add_apply, toEuclideanLin_ofLp_ja, Matrix.sub_mulVec, Pi.sub_apply]; ring
  rw [← sub_zero (jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u)), ← hg₀,
    jadeLagrangianGrad_def, jadeLagrangianGrad_def, jadeObjective_def, jadeObjective_def]
  simp_rw [hq, hl]; ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, toEuclideanLin_ofLp_ja, Matrix.smul_mulVec, dotProduct_smul, Pi.smul_apply,
    mul_add, mul_sub, add_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [a]; ring

private lemma jade_orthCompl_grad_expansion {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let u := ‖m‖⁻¹ • m; let β := mixtureBeta α₁ α₂; let γ := mixtureGamma α₁ α₂
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    let T₀ := thirdMomentSliceMatrix (whitenMeasure
      (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
    let T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))
    IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ (orthComplProjMatrix m).toEuclideanLin
        (-Real.sqrt n • jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u)) -
      (-4 * β * γ * Δ ^ 3 * ‖m‖) • ∑ k : Fin p, m.ofLp k •
        (orthComplProjMatrix m).toEuclideanLin
          ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m)) := by
  dsimp only; have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le; set u := ‖m‖⁻¹ • m
  set β := mixtureBeta α₁ α₂; set γ := mixtureGamma α₁ α₂; set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹; set Q := orthComplProjMatrix m
  set T₀ := thirdMomentSliceMatrix
    (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
  set T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hΔ_rpow : (1 + β * τ) ^ (-(1 : ℝ) / 2) = Δ := by
    have hβ : 0 < β := mixtureBeta_pos hα₂ hα
    dsimp only [Δ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; congr 1; ring
  have huTku (k : Fin p) : u.ofLp ⬝ᵥ (T₀ k).mulVec u.ofLp = β * γ * Δ ^ 3 * τ * m.ofLp k := by
    rw [show u = τ ^ (-(1 : ℝ) / 2) • m from by dsimp only [u, τ]; rw [inv_norm_eq_rpow_sq]]
    simpa only [β, γ, τ, hΔ_rpow] using thirdMomentSliceMatrix_whitened_quad hα₁ hα₂.le hsum hm k
  have hterm_o (k : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (u.ofLp ⬝ᵥ (T_hat n ω k - T₀ k).mulVec u.ofLp) •
        Q.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin u)) := by
    have ⟨hT_O, hT_o⟩ := std_sampleThirdMomentSlice_isBigOInProb hα₁ hα₂.le hsum m hz k
    exact (isLittleOInProb_dotProduct_mulVec u u hT_o).smul_of_isBigOInProb
      ((isBigOInProb_toEuclideanLin u hT_O).of_norm_le (norm_nonneg Q)
        (.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _))
  refine ((isLittleOInProb_sum hterm_o).const_smul (-4)).congr_eventually (.of_forall fun n ω ↦ ?_)
  have hQu : Q.toEuclideanLin u = 0 := by
    dsimp only [u]; rw [map_smul, toEuclideanLin_orthComplProjMatrix_self, smul_zero]
  have hgrad : Q.toEuclideanLin (-Real.sqrt n • jadeLagrangianGrad (T_hat n ω) u
      (2 * jadeObjective (T_hat n ω) u)) =
      (-4 : ℝ) • ∑ k : Fin p, (u.ofLp ⬝ᵥ (T_hat n ω k).mulVec u.ofLp) •
        Q.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin u) := by
    rw [jadeLagrangianGrad_def, smul_sub, smul_smul, map_sub, map_smul, map_smul, map_smul, hQu,
      smul_zero, smul_zero, sub_zero, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hQT₀ : Q.toEuclideanLin ((T₀ k).toEuclideanLin u) = 0 := by
      dsimp only [T₀, Q]; rw [thirdMomentSliceMatrix_whitened_eq hα₁ hα₂.le hsum m k,
        toEuclideanLin_smul_ja, map_smul, show (Matrix.vecMulVec m.ofLp m.ofLp).toEuclideanLin u =
          (m.ofLp ⬝ᵥ u.ofLp) • m from by
            ext i; simp only [toEuclideanLin_ofLp_ja, Matrix.vecMulVec_mulVec, Pi.smul_apply,
              PiLp.smul_apply, smul_eq_mul, op_smul_eq_smul],
        map_smul, toEuclideanLin_orthComplProjMatrix_self, smul_zero, smul_zero]
    rw [toEuclideanLin_smul_ja, toEuclideanLin_sub_ja]
    simp only [map_smul, map_sub, hQT₀, sub_zero, smul_smul]; congr 1; ring
  have hq (k : Fin p) : u.ofLp ⬝ᵥ (T_hat n ω k).mulVec u.ofLp =
      β * γ * Δ ^ 3 * τ * m.ofLp k + u.ofLp ⬝ᵥ (T_hat n ω k - T₀ k).mulVec u.ofLp := by
    rw [← huTku k, Matrix.sub_mulVec, dotProduct_sub]; ring
  have hmain : (-4 : ℝ) • ∑ k : Fin p, (β * γ * Δ ^ 3 * τ * m.ofLp k) •
        Q.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin u) =
      (-4 * β * γ * Δ ^ 3 * ‖m‖) • ∑ k : Fin p, m.ofLp k •
        Q.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m) := by
    rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Q.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin u) =
      ‖m‖⁻¹ • Q.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m) from by
        dsimp only [u]; rw [map_smul, map_smul]]
    simp only [smul_smul]; congr 1; dsimp only [τ]; field_simp [hm_norm]
  rw [hgrad]; simp_rw [hq, add_smul, Finset.sum_add_distrib, smul_add, hmain]
  rw [add_comm, add_sub_cancel_right]

/-- **Rate and orthogonal-complement linearization of sample 3-JADE**: for any unit maximizer
sequence $\mathbf{u}_n$ of the whitened sample 3-JADE objective,
$\hat{\boldsymbol{\theta}}_{\mathbf{z}} := \hat{\mathbf{C}}_2(\mathbf{z})^{-1/2}\mathbf{u}_n$ and
$H := \Delta/\|\mathbf{m}\|$ satisfy $\sqrt{n}(s_n \hat{\boldsymbol{\theta}}_{\mathbf{z}} -
H\mathbf{m}) = O_P(1)$ and $\mathbf{Q}_{\mathbf{m}}\sqrt{n}(s_n
\hat{\boldsymbol{\theta}}_{\mathbf{z}} - H\mathbf{m}) = \sqrt{n}\,\bar{G}_T(\mathbf{z}) +
o_P(1)$. -/
theorem jade_sample_orth_linearization {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z)
    {u_n : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hu_n : ∀ n ω, IsJadeUnitMaximizer
      (sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))) (u_n n ω)) :
    let u := ‖m‖⁻¹ • m; let β := mixtureBeta α₁ α₂; let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2; let Δ := (Real.sqrt (1 + β * τ))⁻¹; let H := Δ / ‖m‖
    let s_z : ℕ → Ω → ℝ := fun n ω ↦ if 0 ≤ ⟪u_n n ω, u⟫ then 1 else -1
    let θ_z : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦
      (posDefInvSqrt (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω))).toEuclideanLin (u_n n ω)
    let Q := orthComplProjMatrix m
    let G_T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
      (-(β * γ * Δ ^ 3 * τ ^ ((3 : ℝ) / 2))⁻¹ - Δ * ⟪u, y⟫ +
          (β * γ * Δ * τ ^ ((3 : ℝ) / 2))⁻¹ * ⟪u, y⟫ ^ 2) • Q.toEuclideanLin y
    IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (s_z n ω • θ_z n ω - H • m)) ∧
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Q.toEuclideanLin
        (Real.sqrt n • (s_z n ω • θ_z n ω - H • m)) -
          Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, G_T (z i.1 ω))) := by
  dsimp only; have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le; set u := ‖m‖⁻¹ • m
  set β := mixtureBeta α₁ α₂; set γ := mixtureGamma α₁ α₂; set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹; set H_sc := Δ / ‖m‖; set Q := orthComplProjMatrix m
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1; set C₂ := popCovMatrix μ_z
  set A₀ := posDefInvSqrt C₂; set T₀ := thirdMomentSliceMatrix (whitenMeasure μ_z)
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  set A_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ posDefInvSqrt (sampleCovMatrix (zFin n ω))
  set T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (zFin n ω))
  set s_z : ℕ → Ω → ℝ := fun n ω ↦ if 0 ≤ ⟪u_n n ω, u⟫ then 1 else -1
  set δ : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦ s_z n ω • u_n n ω - u
  set θ_z : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦ (A_hat n ω).toEuclideanLin (u_n n ω)
  have hβ : 0 < β := mixtureBeta_pos hα₂ hα; have hγ : 0 < γ := mixtureGamma_pos hα
  have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hC₂_eq : C₂ = (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂.le hsum m Matrix.PosSemidef.one
  have hA₀_eq : A₀ =
      posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) := by
    change posDefInvSqrt C₂ = _; rw [hC₂_eq]
  have hA₀u : A₀.toEuclideanLin u = H_sc • m := by
    ext i; rw [toEuclideanLin_ofLp_ja, show u = ‖m‖⁻¹ • m from rfl, WithLp.ofLp_smul,
      Matrix.mulVec_smul, hA₀_eq, posDefInvSqrt_mulVec_self m hβ.le]
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, H_sc, div_eq_mul_inv]; ring
  have hQA₀_lin (v : EuclideanSpace ℝ (Fin p)) :
      Q.toEuclideanLin (A₀.toEuclideanLin v) = Q.toEuclideanLin v := by
    rw [← toEuclideanLin_mul_apply, hA₀_eq, orthComplProjMatrix_mul_posDefInvSqrt_eq m hβ.le]
  have hlag := jade_lagrangian_expansion hα₂ hα hsum hm hz hu_n
  have hgrad_O := std_jadeLagrangianGrad_isBigOInProb_ja hα₂ hα hsum hm hz
  have hA := posDefInvSqrt_std_linearization hα₁ hα₂.le hsum m hz
  have hA_o := posDefInvSqrt_std_sub_isLittleOInProb hα₁ hα₂.le hsum m hz
  dsimp only at hlag hgrad_O hA hA_o
  have hH_det := (Matrix.isUnit_iff_isUnit_det _).mp (jadeHessianLimit_isUnit hα₂ hα hsum hm)
  have hδ_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • δ n ω) := by
    have hHδ_O : IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ (jadeHessianLimit α₁ α₂ m).toEuclideanLin (Real.sqrt n • δ n ω)) := by
      refine ((IsBigOInProb.of_isLittleOInProb hlag.neg).add hgrad_O.neg).congr_ae_eventually
        (.of_forall fun _ ↦ .of_forall fun _ ↦ ?_)
      dsimp only [δ, T_hat, zFin, s_z, u]
      rw [neg_smul]
      abel
    let L_inv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      (jadeHessianLimit α₁ α₂ m)⁻¹.toEuclideanLin.toContinuousLinearMap
    refine (hHδ_O.continuousLinearMap_comp L_inv).congr_ae_eventually
      (.of_forall fun _ ↦ .of_forall fun _ ↦ ?_)
    change (jadeHessianLimit α₁ α₂ m)⁻¹.toEuclideanLin
      ((jadeHessianLimit α₁ α₂ m).toEuclideanLin _) = _
    rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hH_det, toEuclideanLin_one_ja]
  have hquad_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ (A_hat n ω - A₀).toEuclideanLin (Real.sqrt n • δ n ω)) :=
    ((isLittleOInProb_norm_iff.mpr hA_o).mul_of_isBigOInProb
      (isBigOInProb_norm_iff.mpr hδ_O)).of_norm_le zero_le_one (.of_forall fun _ _ ↦ by
        rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact norm_toEuclideanLin_le _ _)
  have hsplit (n : ℕ) (ω : Ω) : Real.sqrt n • (s_z n ω • θ_z n ω - H_sc • m) =
      (A_hat n ω - A₀).toEuclideanLin (Real.sqrt n • δ n ω) +
        (Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin u +
        A₀.toEuclideanLin (Real.sqrt n • δ n ω) := by
    dsimp only [θ_z]; rw [← hA₀u]; ext i
    simp only [δ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toEuclideanLin_ofLp_ja,
      WithLp.ofLp_smul, WithLp.ofLp_sub, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hbigO : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (s_z n ω • θ_z n ω - H_sc • m)) :=
    (((IsBigOInProb.of_isLittleOInProb hquad_o).add (isBigOInProb_toEuclideanLin u hA.2)).add
      (hδ_O.of_norm_le (norm_nonneg A₀) (.of_forall fun _ _ ↦
        norm_toEuclideanLin_le _ _))).congr_ae_eventually
      (.of_forall fun n ↦ .of_forall fun ω ↦ (hsplit n ω).symm)
  set cH : ℝ := -4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3
  have hQHinv : Q * (jadeHessianLimit α₁ α₂ m)⁻¹ = cH⁻¹ • Q :=
    orthComplProjMatrix_mul_jadeHessianLimit_inv hα₂ hα hsum hm
  have hQδ_grad : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Q.toEuclideanLin (Real.sqrt n • δ n ω) - cH⁻¹ • Q.toEuclideanLin
        (-Real.sqrt n • jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u))) := by
    let L := (Q * (jadeHessianLimit α₁ α₂ m)⁻¹).toEuclideanLin.toContinuousLinearMap
    refine (hlag.neg.continuousLinearMap_comp L).congr_eventually (.of_forall fun n ω ↦ ?_)
    change (Q * (jadeHessianLimit α₁ α₂ m)⁻¹).toEuclideanLin (-((-Real.sqrt n •
      jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u)) -
      (jadeHessianLimit α₁ α₂ m).toEuclideanLin (Real.sqrt n • δ n ω))) = _
    rw [neg_sub, map_sub]; nth_rw 2 [hQHinv]; rw [toEuclideanLin_smul_ja]
    rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH_det,
      Matrix.mul_one]
  have hgrad_Q : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Q.toEuclideanLin (-Real.sqrt n • jadeLagrangianGrad (T_hat n ω) u
        (2 * jadeObjective (T_hat n ω) u)) - (-4 * β * γ * Δ ^ 3 * ‖m‖) • ∑ k : Fin p,
          m.ofLp k • Q.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m)) :=
    jade_orthCompl_grad_expansion hα₂ hα hsum hm hz
  have hsl_orth : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      ∑ k : Fin p, m.ofLp k •
          Q.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m) -
        ((β * γ * Δ ^ 2 * τ ^ 2) •
          Q.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m) -
        τ • Q.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) + Δ ^ 2 • Q.toEuclideanLin
          (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω -
            (β * γ * τ ^ 2) • m)))) :=
    std_sampleThirdMomentSlice_weighted_orth_linearization hα₁ hα₂.le hsum m hz
  have hQ_syl : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Q.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m) - (-Δ ^ 2 / (Δ + 1)) •
        Q.toEuclideanLin
          ((Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)).toEuclideanLin m)) := by
    refine ((isLittleOInProb_toEuclideanLin m hA.1).of_norm_le (norm_nonneg Q)
        (.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).congr_eventually
      (.of_forall fun n ω ↦ ?_)
    rw [toEuclideanLin_sub_ja, map_sub, show Q.toEuclideanLin ((sylvesterLinA A₀ Δ
        (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin m) =
        (-Δ ^ 2 / (Δ + 1)) • Q.toEuclideanLin
          ((Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)).toEuclideanLin m) from by
      ext i; rw [toEuclideanLin_ofLp_ja, toEuclideanLin_ofLp_ja, PiLp.smul_apply,
        toEuclideanLin_ofLp_ja, toEuclideanLin_ofLp_ja, hA₀_eq]
      exact congrFun (orthComplProj_sylvesterLinA_mulVec_self m hβ.le _) i]
  let α := (β * γ * Δ ^ 3 * τ ^ 3)⁻¹ * ‖m‖
  have hc_g : cH⁻¹ * (-4 * β * γ * Δ ^ 3 * ‖m‖) = α := by dsimp only [cH, α]; field_simp
  have hc1 : α * (β * γ * Δ ^ 2 * τ ^ 2) = (Δ * ‖m‖)⁻¹ := by dsimp only [α, τ]; field_simp
  have hc2 : α * τ = (β * γ * Δ ^ 3 * τ ^ 2)⁻¹ * ‖m‖ := by dsimp only [α]; field_simp
  have hc3 : α * Δ ^ 2 = (β * γ * Δ * τ ^ 3)⁻¹ * ‖m‖ := by dsimp only [α]; field_simp
  have hc_sum : ‖m‖⁻¹ + (Δ * ‖m‖)⁻¹ = (Δ + 1) / (Δ * ‖m‖) := by field_simp
  have hc_syl' : (‖m‖⁻¹ + (Δ * ‖m‖)⁻¹) * (-Δ ^ 2 / (Δ + 1)) = -Δ / ‖m‖ := by
    have hΔ1 : Δ + 1 ≠ 0 := by positivity
    rw [hc_sum]
    field_simp
  refine ⟨hbigO, ((hquad_o.of_norm_le (norm_nonneg Q) (.of_forall fun _ _ ↦
      norm_toEuclideanLin_le _ _)).add (hQδ_grad.add ((hgrad_Q.const_smul cH⁻¹).add
      ((hsl_orth.const_smul α).add (hQ_syl.const_smul ((Δ + 1) / (Δ * ‖m‖))))))).congr_eventually
      (.of_forall fun n ω ↦ ?_)⟩
  have hQ_lhs : Q.toEuclideanLin (Real.sqrt n • (s_z n ω • θ_z n ω - H_sc • m)) =
      Q.toEuclideanLin ((A_hat n ω - A₀).toEuclideanLin (Real.sqrt n • δ n ω)) +
        ‖m‖⁻¹ • Q.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m) +
        Q.toEuclideanLin (Real.sqrt n • δ n ω) := by
    rw [hsplit n ω, map_add, map_add, hQA₀_lin]; congr 1; congr 1
    change Q.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin (‖m‖⁻¹ • m)) = _
    rw [LinearMap.map_smul, LinearMap.map_smul]
  have hQm : Q.toEuclideanLin m = 0 := toEuclideanLin_orthComplProjMatrix_self m
  have hmz (i : Fin n) : m.ofLp ⬝ᵥ (z i.1 ω).ofLp = ‖m‖ * ⟪u, z i.1 ω⟫ := by
    dsimp only [u]
    rw [inner_smul_left, starRingEnd_apply, star_trivial, ← mul_assoc, mul_inv_cancel₀ hm_norm,
      one_mul, inner_eq_dotProduct_ja]
  have hτ32 : τ * ‖m‖ = τ ^ ((3 : ℝ) / 2) := by
    rw [show ‖m‖ = τ ^ ((1 : ℝ) / 2) from by
      dsimp only [τ]; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg m)]]
    nth_rw 1 [← Real.rpow_one τ]; rw [← Real.rpow_add hτ]; congr 1; norm_num
  have hrawC2_m : (rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) • z i.1 ω := by
    ext r; rw [toEuclideanLin_ofLp_ja, Matrix.mulVec]; simp only [rawSecondMomentMatrix_apply,
      dotProduct, Finset.mul_sum, Finset.sum_mul, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, zFin]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring
  have hC₂_m : C₂.toEuclideanLin m = (1 + β * τ) • m := by
    ext i; rw [toEuclideanLin_ofLp_ja, hC₂_eq, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      show m.ofLp ⬝ᵥ m.ofLp = τ from by rw [← inner_eq_dotProduct_ja, real_inner_self_eq_norm_sq]]
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, op_smul_eq_smul]; ring
  have hGT_sum : (-Δ / ‖m‖) • Q.toEuclideanLin
        ((Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)).toEuclideanLin m) -
      ((β * γ * Δ ^ 3 * τ ^ 2)⁻¹ * ‖m‖) •
        Q.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) +
      ((β * γ * Δ * τ ^ 3)⁻¹ * ‖m‖) • Q.toEuclideanLin (Real.sqrt n • ((n : ℝ)⁻¹ •
        ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω - (β * γ * τ ^ 2) • m)) =
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (-(β * γ * Δ ^ 3 * τ ^ ((3 : ℝ) / 2))⁻¹ - Δ * ⟪u, z i.1 ω⟫ +
          (β * γ * Δ * τ ^ ((3 : ℝ) / 2))⁻¹ * ⟪u, z i.1 ω⟫ ^ 2) • Q.toEuclideanLin (z i.1 ω)) := by
    rw [toEuclideanLin_smul_ja, toEuclideanLin_sub_ja, hrawC2_m, hC₂_m, sampleMeanVec_def]
    dsimp only [zFin]
    simp only [map_smul, map_sub, map_sum, hQm, smul_zero, sub_zero, hmz, Finset.smul_sum,
      smul_smul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← sub_smul, ← add_smul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • Q.toEuclideanLin (z i.1 ω)) ?_
    rw [mul_pow, show ‖m‖ ^ 2 = τ from rfl, ← hτ32]
    field_simp [hm_norm, hβ.ne', hγ.ne', hΔ.ne', hτ.ne']; dsimp only [τ]; ring
  rw [hQ_lhs, ← hGT_sum]; simp only [smul_add, smul_sub, smul_smul, hc_g, hc1, hc2, hc3, ← hc_sum,
    hc_syl', add_smul]; abel

/-! ### 3. Main Theorem: Limiting Distribution of Sample 3-JADE -/

/-- **Limiting distribution of the sample 3-JADE estimator**: for an
i.i.d. sample $\mathbf{X}_i \sim \alpha_1 \mathcal{N}_p(\boldsymbol{\mu}_1, \boldsymbol{\Sigma})
+ \alpha_2 \mathcal{N}_p(\boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ ($0 < \alpha_2 < \alpha_1$,
$\alpha_1 + \alpha_2 = 1$, $\boldsymbol{\mu}_1 \ne \boldsymbol{\mu}_2$,
$\boldsymbol{\Sigma} > 0$), the hemisphere-aligned normalized sample 3-JADE estimator converges in
distribution to $\mathcal{N}_p(\mathbf{0}, C_0 (\tau/\|\boldsymbol{\theta}\|^2)
\mathbf{Q}_{\boldsymbol{\theta}} \boldsymbol{\Sigma}^{-1}
\mathbf{Q}_{\boldsymbol{\theta}})$. -/
theorem limiting_jadeEstimator {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    let h := μ₂ - μ₁; let β := mixtureBeta α₁ α₂
    let τ := mahalanobisTau h S; let θ := discriminantDir h S; let C := limitingConstC0 β τ
    let s_X : ℕ → Ω → ℝ := fun n ω ↦
      if 0 ≤ ⟪jadeSampleEstimator (fun i : Fin n ↦ X i.1 ω), ‖θ‖⁻¹ • θ⟫ then 1 else -1
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n • (s_X n ω •
        (‖jadeSampleEstimator (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
          jadeSampleEstimator (fun i : Fin n ↦ X i.1 ω)) - ‖θ‖⁻¹ • θ))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0
        ((C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) := by
  dsimp only
  classical
  have : NeZero p := ⟨by rintro rfl; exact hμ (Subsingleton.elim _ _)⟩
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le; set h := μ₂ - μ₁
  set m := (posDefInvSqrt S).toEuclideanLin h; set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂; set τ := mahalanobisTau h S
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹; set H := Δ / ‖m‖; set θ := discriminantDir h S
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hm : m ≠ 0 := fun h0 ↦ hh (WithLp.ofLp_injective 2 (by
    have hmul : posDefInvSqrt S *ᵥ h.ofLp = 0 := by
      rw [← toEuclideanLin_ofLp_ja]; exact congrArg WithLp.ofLp h0
    calc h.ofLp = (covSqrt S * posDefInvSqrt S) *ᵥ h.ofLp := by
          rw [hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
      _ = covSqrt S *ᵥ (posDefInvSqrt S *ᵥ h.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]))
  have hm_sq : ‖m‖ ^ 2 = τ := by dsimp only [τ]; rw [← real_inner_self_eq_norm_sq,
    inner_toEuclideanLin_left, hS.isSymm_posDefInvSqrt.eq, ← toEuclideanLin_mul_apply,
    hS.posDefInvSqrt_mul_self, mahalanobisTau_eq_inner_discriminantDir, discriminantDir_def]
  have hβ_pos : 0 < β := mixtureBeta_pos hα₂ hα; have hγ_pos : 0 < γ := mixtureGamma_pos hα
  have hτ_pos : 0 < τ := mahalanobisTau_pos hh hS; have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hΔ_pos : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hH_pos : 0 < H := div_pos hΔ_pos hm_pos
  obtain ⟨hz, hX_eq⟩ := hX.whiten hsum hS
  obtain ⟨_, hX_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hX
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun k ω ↦ (posDefInvSqrt S).toEuclideanLin (X k ω - (α₁ • μ₁ + α₂ • μ₂))
  let θ_X_raw : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ jadeSampleEstimator (fun i : Fin n ↦ X i.1 ω)
  have hθ_X_aemeas (n : ℕ) : AEMeasurable (θ_X_raw n) P :=
    measurable_jadeSampleEstimator.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hX_law i.1).aemeasurable)
  let θ_X : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ↦ (hθ_X_aemeas n).mk (θ_X_raw n)
  have hmeas_n (n : ℕ) : Measurable (θ_X n) := (hθ_X_aemeas n).measurable_mk
  have hex (n : ℕ) (ω : Ω) (hCz : (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω)).PosDef) :
      ∃ u, IsJadeUnitMaximizer (sampleThirdMomentSliceMatrix (whitenSample fun i : Fin n ↦
          z i.1 ω)) u ∧ θ_X_raw n ω = (posDefInvSqrt S).toEuclideanLin
        ((posDefInvSqrt (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω))).toEuclideanLin u) := by
    obtain ⟨θ₀, hθ₀_est, hθ_eq⟩ := (isSampleJadeEstimator_affineEquivariant
      (fun i : Fin n ↦ z i.1 ω) hCz hS.posDef_covSqrt.isUnit (α₁ • μ₁ + α₂ • μ₂)
      (θ_X_raw n ω)).mp ((show (fun i : Fin n ↦ X i.1 ω) = fun i ↦
        (covSqrt S)ᵀ.toEuclideanLin (z i.1 ω) + (α₁ • μ₁ + α₂ • μ₂) from by
          funext i; rw [(isSymm_covSqrt S).eq]; exact hX_eq i.1 ω) ▸
        isSampleJadeEstimator_jadeSampleEstimator (fun i : Fin n ↦ X i.1 ω))
    obtain ⟨u, hu_max, rfl⟩ := (isSampleJadeEstimator_iff _ _).mp hθ₀_est
    exact ⟨u, hu_max, by rw [hθ_eq, show (covSqrt S)⁻¹ = posDefInvSqrt S from rfl]⟩
  let u_n : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦
    if hCz : (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω)).PosDef then (hex n ω hCz).choose
    else measurableUnitSphereMaximizer (fun (y : Fin n → EuclideanSpace ℝ (Fin p)) v ↦
        jadeObjective (sampleThirdMomentSliceMatrix y) v) (whitenSample (fun i : Fin n ↦ z i.1 ω))
  have hu_n : ∀ n ω, IsJadeUnitMaximizer
      (sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))) (u_n n ω) := by
    intro n ω; dsimp only [u_n]; split_ifs with hCz
    · exact (hex n ω hCz).choose_spec.1
    · rw [isJadeUnitMaximizer_def]; exact isUnitSphereMaximizer_measurableUnitSphereMaximizer
        (fun y ↦ continuous_jadeObjective (sampleThirdMomentSliceMatrix y)) _
  let θ_z : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦
    (posDefInvSqrt (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω))).toEuclideanLin (u_n n ω)
  let s_z : ℕ → Ω → ℝ := fun n ω ↦ if 0 ≤ ⟪u_n n ω, ‖m‖⁻¹ • m⟫ then 1 else -1
  have hAE_as : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      θ_X n ω = s • (posDefInvSqrt S).toEuclideanLin (θ_z n ω) := by
    refine (eventually_ge_atTop (p + 1)).mono fun n hn ↦ ?_
    have hCz_ae := sampleCovMatrix_posDef_ae hα₁ hα₂.le hsum (-α₂ • m) (α₁ • m)
      Matrix.PosDef.one (Or.inr hn) hz
    filter_upwards [(hθ_X_aemeas n).ae_eq_mk, hCz_ae] with ω hω_mk hCz
    refine ⟨1, Or.inl rfl, ?_⟩; change (hθ_X_aemeas n).mk (θ_X_raw n) ω = _
    rw [← hω_mk, one_smul]; dsimp only [θ_z, u_n]; rw [dite_eq_left hCz]
    exact (hex n ω hCz).choose_spec.2
  have hlin_J := jade_sample_orth_linearization hα₂ hα hsum hm hz hu_n
  have hcov_0 := tobi_jade_orthCompl_cov_eq hα₂ hα hsum hm; dsimp only at hlin_J hcov_0
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  let a₀ : ℝ := -(β * γ * Δ ^ 3 * τ ^ ((3 : ℝ) / 2))⁻¹; let a₁ : ℝ := -Δ
  let a₂ : ℝ := (β * γ * Δ * τ ^ ((3 : ℝ) / 2))⁻¹
  let G_T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
    (a₀ + a₁ * ⟪‖m‖⁻¹ • m, y⟫ + a₂ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 +
        (0 : ℝ) * ‖(orthComplProjMatrix m).toEuclideanLin y‖ ^ 2) •
      (orthComplProjMatrix m).toEuclideanLin y
  let G₀ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
    (-(β * γ * Δ ^ 4 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ - ⟪‖m‖⁻¹ • m, y⟫ +
        (β * γ * Δ ^ 2 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2) •
      (orthComplProjMatrix m).toEuclideanLin y
  have hG_smul (y : EuclideanSpace ℝ (Fin p)) : G_T y = Δ • G₀ y := by
    dsimp only [G_T, G₀, a₀, a₁, a₂]; rw [smul_smul, hm_sq]; congr 1
    have hτ3 : τ ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hτ_pos _).ne'
    field_simp [hβ_pos.ne', hγ_pos.ne', hΔ_pos.ne', hτ3]; ring
  have hcov : ∫ y, G_T y ∂μ_z = 0 ∧ TauCeti.covMatrix (μ_z.map G_T) =
      (Δ ^ 2 * limitingConstC0 β τ) • orthComplProjMatrix m := by
    refine ⟨by rw [show G_T = fun y ↦ Δ • G₀ y from funext hG_smul, integral_smul, hcov_0.1,
      smul_zero], ?_⟩
    have hprob :=
      isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂.le hsum (-α₂ • m) (α₁ • m) 1
    obtain ⟨_, hGT_mem⟩ :=
      integrable_orthComplProj_poly_gaussianLocationMixture hα₁ hα₂.le m a₀ a₁ a₂ 0
    have hG₀_mem : MemLp G₀ 2 μ_z := (show G₀ = fun y ↦
        (-(β * γ * Δ ^ 4 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ + (-1 : ℝ) * ⟪‖m‖⁻¹ • m, y⟫ +
          (β * γ * Δ ^ 2 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 +
          (0 : ℝ) * ‖(orthComplProjMatrix m).toEuclideanLin y‖ ^ 2) •
        (orthComplProjMatrix m).toEuclideanLin y from by
          ext y i; simp only [G₀, PiLp.smul_apply, smul_eq_mul]; ring) ▸
      (integrable_orthComplProj_poly_gaussianLocationMixture hα₁ hα₂.le m
        (-(β * γ * Δ ^ 4 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹) (-1)
        ((β * γ * Δ ^ 2 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹) 0).2
    ext r s; rw [ProbabilityTheory.covMatrix_map_apply hGT_mem r s]
    have hG_entry (q : Fin p) : (fun y ↦ (G_T y).ofLp q) = fun y ↦ (G₀ y).ofLp q * Δ := by
      ext y; rw [hG_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [hG_entry r, hG_entry s, ProbabilityTheory.covariance_mul_const_left,
      ProbabilityTheory.covariance_mul_const_right,
      ← ProbabilityTheory.covMatrix_map_apply hG₀_mem r s, hcov_0.2]
    simp only [Matrix.smul_apply, smul_eq_mul, hm_sq]; ring
  have hlin_proj : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (orthComplProjMatrix m).toEuclideanLin
        (Real.sqrt n • (s_z n ω • θ_z n ω - H • m)) -
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, G_T (z i.1 ω))) := by
    refine hlin_J.2.congr_eventually (.of_forall fun n ω ↦ ?_)
    rw [sub_right_inj]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [G_T, a₀, a₁, a₂, Δ, τ, β, γ, z]
    rw [hm_sq]
    congr 1
    simp only [mul_inv, zero_mul, add_zero]
    ring
  have htr := signAligned_orthCompl_clt_transfer hα₁ hα₂.le hsum hμ hS hX hmeas_n
    (fun n ω ↦ by split_ifs <;> simp) hAE_as hH_pos (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (c := 0)
    (V_C := Δ ^ 2 * limitingConstC0 β τ) hlin_J.1 hcov hlin_proj
  have hC_eq : (Δ ^ 2 * limitingConstC0 β τ) / (H ^ 2 * τ) = limitingConstC0 β τ := by
    dsimp only [H]; rw [← hm_sq]; field_simp [hΔ_pos.ne', hm_pos.ne']
  dsimp only at htr; rw [hC_eq] at htr
  have hs_meas : Measurable (fun v : EuclideanSpace ℝ (Fin p) ↦
      if 0 ≤ ⟪v, ‖θ‖⁻¹ • θ⟫ then (1 : ℝ) else -1) := Measurable.ite
    (measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable)
    measurable_const measurable_const
  have hfin_aemeas (n : ℕ) : AEMeasurable (fun ω ↦ Real.sqrt n •
      ((if 0 ≤ ⟪θ_X_raw n ω, ‖θ‖⁻¹ • θ⟫ then (1 : ℝ) else -1) •
        (‖θ_X_raw n ω‖⁻¹ • θ_X_raw n ω) - ‖θ‖⁻¹ • θ)) P :=
    (((hs_meas.comp_aemeasurable (hθ_X_aemeas n)).smul
      ((continuous_norm.measurable.comp_aemeasurable (hθ_X_aemeas n)).inv.smul
        (hθ_X_aemeas n))).sub aemeasurable_const).const_smul (Real.sqrt n)
  refine TendstoInDistribution.of_isLittleOInProb_sub htr hfin_aemeas
    (IsLittleOInProb.of_tendsto_ae (fun n ↦ (hfin_aemeas n).sub ((((hs_meas.comp
      (hmeas_n n)).smul ((continuous_norm.measurable.comp (hmeas_n n)).inv.smul (hmeas_n n))).sub
      measurable_const).const_smul (Real.sqrt n)).aemeasurable) ?_)
  filter_upwards [ae_all_iff.mpr fun n ↦ (hθ_X_aemeas n).ae_eq_mk] with ω hω
  refine tendsto_const_nhds.congr fun n ↦ ?_
  have h_eq : θ_X n ω = θ_X_raw n ω := (hω n).symm
  dsimp only [θ_X_raw, θ_X, θ, h] at h_eq ⊢; simp only [h_eq, sub_self]

/-! ### 4. Erratum #3 Counterexamples -/

/-- **Erratum #3 (omitted whitening matrix)**: without whitening $\hat{\mathbf{C}}_2^{-1/2}$, no
unit-sphere selector $\hat{\boldsymbol{\theta}}$ satisfies literal equivariance
$\hat{\boldsymbol{\theta}}(\mathbf{A}^\top\mathbf{x}_i+\mathbf{b}) =
\mathbf{A}^{-1}\hat{\boldsymbol{\theta}}(\mathbf{x}_i)$ at $\mathbf{A} = 2\mathbf{I}_p$. -/
theorem not_literal_jade_ae_without_whitening {p n : ℕ}
    (θ_hat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p))
    (hnorm : ∀ x, ‖θ_hat x‖ = 1) :
    ¬ ∀ (x : Fin n → EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ)
      (_hA : IsUnit A) (b : EuclideanSpace ℝ (Fin p)),
      θ_hat (fun i ↦ Aᵀ.toEuclideanLin (x i) + b) = A⁻¹.toEuclideanLin (θ_hat x) := by
  intro h; let A : Matrix (Fin p) (Fin p) ℝ := (2 : ℝ) • 1
  have hA_unit : IsUnit A := IsUnit.of_mul_eq_one ((2⁻¹ : ℝ) • 1)
    (by simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num)
  have hA_inv : A⁻¹ = (2⁻¹ : ℝ) • 1 := Matrix.inv_eq_right_inv
    (by simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num)
  have h1 : ‖θ_hat (fun i ↦ Aᵀ.toEuclideanLin ((0 : Fin n → EuclideanSpace ℝ (Fin p)) i) + 0)‖ =
      1 := hnorm _
  rw [h 0 A hA_unit 0, show A⁻¹.toEuclideanLin (θ_hat 0) = (2⁻¹ : ℝ) • θ_hat 0 from by
    ext i; simp only [toEuclideanLin_ofLp_ja, hA_inv, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, PiLp.smul_apply, smul_eq_mul],
    norm_smul, Real.norm_of_nonneg (by norm_num), hnorm 0, mul_one] at h1
  norm_num at h1

/-- **Erratum #3 (omitted $\pm 1$ sign ambiguity)**: even with whitening
$\hat{\mathbf{C}}_2^{-1/2}$, any estimator $\hat{\boldsymbol{\theta}}(\mathbf{x}) =
\hat{\mathbf{C}}_2(\mathbf{x})^{-1/2} u(f_{\mathrm{J}}(\hat{\mathbf{T}}(\hat{\mathbf{x}}_w),
\cdot))$ factoring through the 3-JADE objective fails literal signless equivariance at $\mathbf{A}
= -\mathbf{I}_p$ whenever $\hat{\mathbf{C}}_2(\mathbf{x}) > \mathbf{0}$. -/
theorem not_literal_jade_ae_without_sign_of_objective {p n : ℕ}
    (u : (EuclideanSpace ℝ (Fin p) → ℝ) → EuclideanSpace ℝ (Fin p))
    (hu : ∀ T : Fin p → Matrix (Fin p) (Fin p) ℝ,
      IsUnitSphereMaximizer (jadeObjective T) (u (jadeObjective T)))
    {x : Fin n → EuclideanSpace ℝ (Fin p)} (hC : (sampleCovMatrix x).PosDef) :
    let θ_hat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) := fun y ↦
      (posDefInvSqrt (sampleCovMatrix y)).toEuclideanLin
        (u (jadeObjective (sampleThirdMomentSliceMatrix (whitenSample y))))
    θ_hat (fun i ↦ (-1 : Matrix (Fin p) (Fin p) ℝ)ᵀ.toEuclideanLin (x i)) ≠
      (-1 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (θ_hat x) := by
  dsimp only; let θ_hat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) :=
    fun y ↦ (posDefInvSqrt (sampleCovMatrix y)).toEuclideanLin
      (u (jadeObjective (sampleThirdMomentSliceMatrix (whitenSample y))))
  let negA : Matrix (Fin p) (Fin p) ℝ := -1
  let y : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦ negAᵀ.toEuclideanLin (x i)
  have hy_eq : y = fun i ↦ -x i := by funext i; ext r; simp only [y, negA, toEuclideanLin_ofLp_ja,
    transpose_neg, transpose_one, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply,
    PiLp.neg_apply]
  have hmean_y : sampleMeanVec y = -sampleMeanVec x := by
    rw [hy_eq, sampleMeanVec_def, sampleMeanVec_def, Finset.sum_neg_distrib, smul_neg]
  have hC_y : sampleCovMatrix y = sampleCovMatrix x := by
    have h := sampleCovMatrix_affine x (-1 : Matrix (Fin p) (Fin p) ℝ) 0
    change sampleCovMatrix y = sampleCovMatrix x; dsimp only [y, negA]
    simpa only [add_zero, transpose_neg, transpose_one, Matrix.neg_mul, Matrix.one_mul,
      Matrix.mul_neg, Matrix.mul_one, neg_neg] using h
  have hw_y : whitenSample y = fun i ↦ -(whitenSample x i) := by
    funext i; rw [whitenSample_def, whitenSample_def, hC_y, hmean_y, hy_eq]; dsimp only
    rw [sub_neg_eq_add, show -x i + sampleMeanVec x = -(x i - sampleMeanVec x) by abel, map_neg]
  have hT_y (k : Fin p) : sampleThirdMomentSliceMatrix (whitenSample y) k =
      -sampleThirdMomentSliceMatrix (whitenSample x) k := by
    ext r s; rw [Matrix.neg_apply, sampleThirdMomentSliceMatrix_apply,
      sampleThirdMomentSliceMatrix_apply, hw_y]
    simp only [PiLp.neg_apply, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
  have hobj_y : jadeObjective (sampleThirdMomentSliceMatrix (whitenSample y)) =
      jadeObjective (sampleThirdMomentSliceMatrix (whitenSample x)) := by
    ext v; rw [jadeObjective_def, jadeObjective_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hT_y k, Matrix.neg_mulVec, dotProduct_neg, neg_sq]
  have hnegA_inv : negA⁻¹ = -1 :=
    Matrix.inv_eq_right_inv (by simp only [negA, neg_mul_neg, mul_one])
  change θ_hat y ≠ negA⁻¹.toEuclideanLin (θ_hat x)
  rw [show θ_hat y = θ_hat x from by dsimp only [θ_hat]; rw [hC_y, hobj_y],
    show negA⁻¹.toEuclideanLin (θ_hat x) = -θ_hat x from by
      ext r; simp only [hnegA_inv, toEuclideanLin_ofLp_ja, Matrix.neg_mulVec, Matrix.one_mulVec,
        Pi.neg_apply, PiLp.neg_apply]]
  intro heq
  have hθ0 : θ_hat x = 0 := (smul_eq_zero.mp (show (2 : ℝ) • θ_hat x = 0 by
    calc (2 : ℝ) • θ_hat x = θ_hat x + θ_hat x := two_smul _ _
      _ = θ_hat x + -θ_hat x := by nth_rw 2 [heq]
      _ = 0 := add_neg_cancel _)).resolve_left (by norm_num)
  have hu₀_norm := ((isUnitSphereMaximizer_iff _ _).mp
    (hu (sampleThirdMomentSliceMatrix (whitenSample x)))).1
  have hu₀_eq : u (jadeObjective (sampleThirdMomentSliceMatrix (whitenSample x))) =
      (covSqrt (sampleCovMatrix x)).toEuclideanLin (θ_hat x) := by
    dsimp only [θ_hat]; rw [← toEuclideanLin_mul_apply, hC.covSqrt_mul_posDefInvSqrt,
      toEuclideanLin_one_ja]
  rw [hθ0, map_zero] at hu₀_eq; rw [hu₀_eq, norm_zero] at hu₀_norm; norm_num at hu₀_norm

end Papers.arxiv_2508_02412
