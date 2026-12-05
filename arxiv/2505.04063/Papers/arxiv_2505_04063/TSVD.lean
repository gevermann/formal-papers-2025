module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiwen Zheng, Yifei Lou, Guoliang Tian,
   Chao Wang, "Tensor robust principal component analysis via the tensor nuclear over Frobenius
   norm", arXiv:2505.04063 (v1), https://arxiv.org/abs/2505.04063, DOI:
   https://doi.org/10.1007/s10915-025-02944-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04063/README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.LogProximal
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2505_04063.Norms
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Trace Duality, Tangent Projections, Skinny t-SVD Subgradients, and Lemma S.11

This module proves:
* Trace duality `|⟨G, A⟩| ≤ ‖G‖ · ‖A‖_*` and dual witness existence for `tensorNuclearNorm`.
* Fourier-space algebra, orthogonality, idempotence, and operator bounds for `projT` and
  `projTPerp`.
* Existence of `IsSkinnyTSVD` with rank `tubalRank A`, skinny t-SVD nuclear norm formula, and
  subdifferential (`VariationalAnalysis.frechetGrad`) witnesses.
* Lemma S.11 (`con:lemmaA4`): Lipschitz gradient and first-order descent of `‖·‖⁻¹` away from `0`.
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix
open Matrix

/-! ### Trace Duality and Nuclear Dual Witnesses -/

section TraceDuality
open scoped Matrix.Norms.L2Operator

lemma abs_tFrobInner_le_tensorSpectralNorm_mul_tensorNuclearNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (G A : Tensor3 n₁ n₂ n₃) :
    |tFrobInner G A| ≤ tensorSpectralNorm G * tensorNuclearNorm A := by
  obtain ⟨U, S, V, hSVD⟩ := exists_orderedFullTSVD A
  rw [tFrobInner_eq_tFftReal, tensorNuclearNorm_eq_sum_orderedFullTSVD hSVD]
  have hn3 : (0 : ℝ) < n₃ := Nat.cast_pos.mpr (NeZero.pos n₃)
  rw [abs_mul, abs_inv, Nat.abs_cast, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn3.le)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ _ ↦ ?_)
  let Uξ := tFftReal U ξ
  let Sξ := tFftReal S ξ
  let Vξ := tFftReal V ξ
  let Hξ := Uξᴴ * tFftReal G ξ * Vξ
  have hU_mem := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.1 ξ
  have hV_mem := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.2.2.1 ξ
  have hU_l : Uξᴴ * Uξ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Uξ] using mem_unitaryGroup_iff'.mp hU_mem
  have hV_l : Vξᴴ * Vξ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Vξ] using mem_unitaryGroup_iff'.mp hV_mem
  have hAξ : tFftReal A ξ = Uξ * Sξ * Vξᴴ := by
    rw [hSVD.1.2.2.2, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
  have htr : ((tFftReal G ξ)ᴴ * tFftReal A ξ).trace = (Hξᴴ * Sξ).trace := by
    rw [hAξ]
    calc ((tFftReal G ξ)ᴴ * (Uξ * Sξ * Vξᴴ)).trace
        = (Vξᴴ * ((tFftReal G ξ)ᴴ * (Uξ * Sξ))).trace := by
          rw [← Matrix.mul_assoc ((tFftReal G ξ)ᴴ), Matrix.trace_mul_comm]
      _ = ((Vξᴴ * (tFftReal G ξ)ᴴ * Uξ) * Sξ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Hξᴴ * Sξ).trace := by
          simp [Hξ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [htr, RCLike.re_to_complex]
  let iL := Fin.castLE (Nat.min_le_left n₁ n₂)
  let iR := Fin.castLE (Nat.min_le_right n₁ n₂)
  have hdiag : (Hξᴴ * Sξ).trace = ∑ j : Fin (min n₁ n₂), Hξᴴ (iR j) (iL j) * Sξ (iL j) (iR j) := by
    change ∑ i : Fin n₂, ∑ k : Fin n₁, Hξᴴ i k * Sξ k i = _
    rw [sum_fin_castLE (Nat.min_le_right n₁ n₂)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (iL j)]
      · intro k _ hk
        have hne : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hk (Fin.ext (by simpa [iL] using h))
        dsimp only [Sξ]
        rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ k (iR j) hne, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro i hi
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp only [Sξ]
      rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ k i (by omega), mul_zero]
  rw [hdiag, Complex.re_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have him : (Sξ (iL j) (iR j)).im = 0 := (hSVD.2.1 ξ j).2
  have hnn : 0 ≤ (Sξ (iL j) (iR j)).re := (hSVD.2.1 ξ j).1
  have hre : (Hξᴴ (iR j) (iL j) * Sξ (iL j) (iR j)).re =
      (Hξᴴ (iR j) (iL j)).re * (Sξ (iL j) (iR j)).re := by
    simp [Complex.mul_re, him]
  rw [hre, abs_mul, abs_of_nonneg hnn]
  refine mul_le_mul_of_nonneg_right ?_ hnn
  have hH_norm : ‖Hξᴴ‖ ≤ tensorSpectralNorm G := by
    rw [Matrix.l2_opNorm_conjTranspose]
    have hUn : ‖Uξᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact l2_opNorm_le_one_of_conjTranspose_mul_self hU_l
    have hVn : ‖Vξ‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self hV_l
    calc ‖Hξ‖ ≤ ‖Uξᴴ * tFftReal G ξ‖ * ‖Vξ‖ := l2_opNorm_mul_le _ _
      _ ≤ (‖Uξᴴ‖ * ‖tFftReal G ξ‖) * ‖Vξ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * tensorSpectralNorm G) * 1 :=
          mul_le_mul (mul_le_mul hUn (norm_tFftReal_le_tensorSpectralNorm G ξ) (norm_nonneg _)
            zero_le_one) hVn (norm_nonneg _) (mul_nonneg zero_le_one (tensorSpectralNorm_nonneg G))
      _ = tensorSpectralNorm G := by ring
  exact (Complex.abs_re_le_norm _).trans ((Matrix.norm_apply_le_l2_opNorm Hξᴴ _ _).trans hH_norm)

lemma tFrobInner_le_tensorSpectralNorm_mul_tensorNuclearNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (G A : Tensor3 n₁ n₂ n₃) :
    tFrobInner G A ≤ tensorSpectralNorm G * tensorNuclearNorm A :=
  (le_abs_self _).trans (abs_tFrobInner_le_tensorSpectralNorm_mul_tensorNuclearNorm G A)

lemma exists_dual_witness_tensorNuclearNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (W : Tensor3 n₁ n₂ n₃) :
    ∃ G : Tensor3 n₁ n₂ n₃,
      tensorSpectralNorm G ≤ 1 ∧ tFrobInner G W = tensorNuclearNorm W := by
  classical
  obtain ⟨U₀, S₀, V₀, hSVD⟩ := exists_orderedFullTSVD W
  let iL := Fin.castLE (Nat.min_le_left n₁ n₂)
  let iR := Fin.castLE (Nat.min_le_right n₁ n₂)
  let M : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℂ := fun ξ ↦
    Matrix.of fun i j ↦
      if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < min n₁ n₂ ∧ 0 < (tFftReal S₀ ξ i j).re then 1 else 0
  have hM_symm : IsConjSymmFreq M := by
    intro ξ; ext i j
    have hS := congrFun (congrFun (isConjSymmFreq_tFftReal S₀ ξ) i) j
    have hre : (tFftReal S₀ (-ξ) i j).re = (tFftReal S₀ ξ i j).re := by
      simpa using congrArg Complex.re hS
    dsimp only [M, Matrix.map_apply, Matrix.of_apply]
    simp only [hre]
    split_ifs <;> simp
  let F : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℂ := fun ξ ↦
    tFftReal U₀ ξ * M ξ * (tFftReal V₀ ξ)ᴴ
  have hF_symm : IsConjSymmFreq F :=
    ((isConjSymmFreq_tFftReal U₀).mul hM_symm).mul (isConjSymmFreq_tFftReal V₀).conjTranspose
  refine ⟨tIfftReal F, ?_, ?_⟩
  · rw [tensorSpectralNorm_le_iff]
    intro ξ
    rw [tFftReal_tIfftReal_of_isConjSymmFreq hF_symm]
    have hU_mem := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.1 ξ
    have hV_mem := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.2.2.1 ξ
    have hU_l : (tFftReal U₀ ξ)ᴴ * tFftReal U₀ ξ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU_mem
    have hV_r : ((tFftReal V₀ ξ)ᴴ)ᴴ * (tFftReal V₀ ξ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV_mem
    have hUn : ‖tFftReal U₀ ξ‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self hU_l
    have hVn : ‖(tFftReal V₀ ξ)ᴴ‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self hV_r
    have hMn : ‖M ξ‖ ≤ 1 := by
      refine l2_opNorm_le_of_bound (M ξ) zero_le_one fun x ↦ ?_
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Real.sqrt_le_sqrt ?_
      have hcast : ∑ i : Fin n₁, ‖(M ξ).toEuclideanLin x i‖ ^ 2 =
          ∑ k : Fin (min n₁ n₂), ‖(M ξ).toEuclideanLin x (iL k)‖ ^ 2 := by
        refine sum_fin_castLE (Nat.min_le_left n₁ n₂)
          (fun i : Fin n₁ ↦ ‖(M ξ).toEuclideanLin x i‖ ^ 2) fun i hi ↦ ?_
        have hzero : (M ξ).toEuclideanLin x i = 0 := by
          change ∑ j : Fin n₂, M ξ i j * x j = 0
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          dsimp [M]
          split_ifs with h
          · exact absurd h.2.1 (not_lt.mpr hi)
          · rw [zero_mul]
        simp [hzero]
      rw [hcast]
      calc ∑ k : Fin (min n₁ n₂), ‖(M ξ).toEuclideanLin x (iL k)‖ ^ 2
          ≤ ∑ k : Fin (min n₁ n₂), ‖x (iR k)‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hrow : (M ξ).toEuclideanLin x (iL k) =
                (if 0 < (tFftReal S₀ ξ (iL k) (iR k)).re then x (iR k) else 0) := by
              change ∑ j : Fin n₂, M ξ (iL k) j * x j = _
              rw [Finset.sum_eq_single (iR k)]
              · dsimp [M, iL, iR]
                simp [k.isLt]
              · intro j _ hj
                have hne : (iL k : ℕ) ≠ (j : ℕ) :=
                  fun h ↦ hj (Fin.ext (by simpa [iL, iR] using h.symm))
                dsimp [M]
                simp [hne]
              · exact fun h ↦ absurd (Finset.mem_univ _) h
            rw [hrow]; split_ifs <;> simp [norm_nonneg]
        _ = ∑ j ∈ Finset.univ.image iR, ‖x j‖ ^ 2 := by
            rw [Finset.sum_image fun a _ b _ hab ↦
              Fin.castLE_injective (Nat.min_le_right n₁ n₂) hab]
        _ ≤ ∑ j : Fin n₂, ‖x j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    calc ‖F ξ‖ = ‖tFftReal U₀ ξ * M ξ * (tFftReal V₀ ξ)ᴴ‖ := rfl
      _ ≤ ‖tFftReal U₀ ξ * M ξ‖ * ‖(tFftReal V₀ ξ)ᴴ‖ := l2_opNorm_mul_le _ _
      _ ≤ (‖tFftReal U₀ ξ‖ * ‖M ξ‖) * ‖(tFftReal V₀ ξ)ᴴ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul (mul_le_mul hUn hMn (norm_nonneg _) zero_le_one) hVn (norm_nonneg _)
            (by norm_num)
      _ = 1 := by ring
  · rw [tFrobInner_eq_tFftReal, tensorNuclearNorm_eq_sum_orderedFullTSVD hSVD]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [tFftReal_tIfftReal_of_isConjSymmFreq hF_symm]
    let Uξ := tFftReal U₀ ξ
    let Sξ := tFftReal S₀ ξ
    let Vξ := tFftReal V₀ ξ
    have hU_mem := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.1 ξ
    have hV_mem := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.2.2.1 ξ
    have hU_l : Uξᴴ * Uξ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Uξ] using mem_unitaryGroup_iff'.mp hU_mem
    have hV_l : Vξᴴ * Vξ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Vξ] using mem_unitaryGroup_iff'.mp hV_mem
    have hWξ : tFftReal W ξ = Uξ * Sξ * Vξᴴ := by
      rw [hSVD.1.2.2.2, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
    have htr : ((F ξ)ᴴ * tFftReal W ξ).trace = ((M ξ)ᴴ * Sξ).trace := by
      rw [hWξ]
      have hprod : (F ξ)ᴴ * (Uξ * Sξ * Vξᴴ) = Vξ * ((M ξ)ᴴ * Sξ) * Vξᴴ := by
        calc (Uξ * M ξ * Vξᴴ)ᴴ * (Uξ * Sξ * Vξᴴ)
            = Vξ * ((M ξ)ᴴ * ((Uξᴴ * Uξ) * Sξ)) * Vξᴴ := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Vξ * ((M ξ)ᴴ * Sξ) * Vξᴴ := by rw [hU_l, Matrix.one_mul]
      rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_l, Matrix.one_mul]
    rw [htr, RCLike.re_to_complex]
    have hdiag : ((M ξ)ᴴ * Sξ).trace =
        ∑ j : Fin (min n₁ n₂), (M ξ)ᴴ (iR j) (iL j) * Sξ (iL j) (iR j) := by
      change ∑ i : Fin n₂, ∑ k : Fin n₁, (M ξ)ᴴ i k * Sξ k i = _
      rw [sum_fin_castLE (Nat.min_le_right n₁ n₂)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single (iL j)]
        · intro k _ hk
          have hne : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hk (Fin.ext (by simpa [iL] using h))
          dsimp only [Sξ]
          rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ k (iR j) hne, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro i hi
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp only [Sξ]
        rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ k i (by omega), mul_zero]
    rw [hdiag, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply]
    dsimp only [M, iL, iR, Sξ]
    rw [Matrix.of_apply]
    simp only [Fin.val_castLE, j.isLt, true_and]
    split_ifs with hpos
    · simp
    · have h0 : (tFftReal S₀ ξ (Fin.castLE (Nat.min_le_left n₁ n₂) j)
          (Fin.castLE (Nat.min_le_right n₁ n₂) j)).re = 0 :=
        le_antisymm (not_lt.mp hpos) (hSVD.2.1 ξ j).1
      simpa using h0.symm

end TraceDuality

/-! ### Tangent Space Projections and Skinny t-SVD Subgradients -/

section ProjectionsAndSubdiff
open scoped Matrix.Norms.L2Operator

lemma tFftReal_projT {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (Z : Tensor3 n₁ n₂ n₃) (ξ : Fin n₃) :
    tFftReal (projT U V Z) ξ =
      (tFftReal U ξ * (tFftReal U ξ)ᴴ) * tFftReal Z ξ +
        tFftReal Z ξ * (tFftReal V ξ * (tFftReal V ξ)ᴴ) -
        ((tFftReal U ξ * (tFftReal U ξ)ᴴ) * tFftReal Z ξ) *
          (tFftReal V ξ * (tFftReal V ξ)ᴴ) := by
  simp [projT_def, tFftReal_sub, tFftReal_add, tFftReal_tMul, tFftReal_tTranspose]

lemma tFftReal_projTPerp {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (Z : Tensor3 n₁ n₂ n₃) (ξ : Fin n₃) :
    tFftReal (projTPerp U V Z) ξ =
      ((1 : Matrix (Fin n₁) (Fin n₁) ℂ) - tFftReal U ξ * (tFftReal U ξ)ᴴ) *
        tFftReal Z ξ *
        ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) - tFftReal V ξ * (tFftReal V ξ)ᴴ) := by
  rw [projTPerp_def, tFftReal_sub, Pi.sub_apply, tFftReal_projT]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

lemma projT_add {n₁ n₂ n₃ r : ℕ} (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃)
    (A B : Tensor3 n₁ n₂ n₃) :
    projT U V (A + B) = projT U V A + projT U V B := by
  by_cases hn3 : n₃ = 0
  · subst hn3; exact funext fun k ↦ k.elim0
  · have : NeZero n₃ := ⟨hn3⟩
    refine tFftReal_injective (funext fun ξ ↦ ?_)
    simp only [tFftReal_add, Pi.add_apply, tFftReal_projT, Matrix.mul_add, Matrix.add_mul]
    abel

lemma projT_sub {n₁ n₂ n₃ r : ℕ} (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃)
    (A B : Tensor3 n₁ n₂ n₃) :
    projT U V (A - B) = projT U V A - projT U V B := by
  by_cases hn3 : n₃ = 0
  · subst hn3; exact funext fun k ↦ k.elim0
  · have : NeZero n₃ := ⟨hn3⟩
    refine tFftReal_injective (funext fun ξ ↦ ?_)
    simp only [tFftReal_sub, Pi.sub_apply, tFftReal_projT, Matrix.mul_sub, Matrix.sub_mul]
    abel

lemma projT_smul {n₁ n₂ n₃ r : ℕ} (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃)
    (c : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    projT U V (c • A) = c • projT U V A := by
  by_cases hn3 : n₃ = 0
  · subst hn3; exact funext fun k ↦ k.elim0
  · have : NeZero n₃ := ⟨hn3⟩
    refine tFftReal_injective (funext fun ξ ↦ ?_)
    simp only [tFftReal_smul, Pi.smul_apply, tFftReal_projT, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_sub]

lemma projT_add_projTPerp {n₁ n₂ n₃ r : ℕ} (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃)
    (Z : Tensor3 n₁ n₂ n₃) :
    projT U V Z + projTPerp U V Z = Z := by
  simp only [projTPerp_def]; abel

lemma projTPerp_eq_tMul {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (Z : Tensor3 n₁ n₂ n₃) :
    projTPerp U V Z =
      tMul (tMul (tIdentity (Fin n₁) n₃ ℝ - tMul U (tTranspose U)) Z)
        (tIdentity (Fin n₂) n₃ ℝ - tMul V (tTranspose V)) := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_projTPerp, tFftReal_tMul, tFftReal_tMul, tFftReal_sub, tFftReal_sub,
    Pi.sub_apply, Pi.sub_apply, tFftReal_tIdentity, tFftReal_tIdentity, tFftReal_tMul,
    tFftReal_tMul, tFftReal_tTranspose, tFftReal_tTranspose]

lemma tFrobInner_projT_left {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (A B : Tensor3 n₁ n₂ n₃) :
    tFrobInner (projT U V A) B = tFrobInner A (projT U V B) := by
  simp only [projT_def, tFrobInner_sub_left, tFrobInner_add_left,
    tFrobInner_sub_right, tFrobInner_add_right]
  have hPU : tTranspose (tMul U (tTranspose U)) = tMul U (tTranspose U) := by
    rw [tTranspose_tMul, tTranspose_tTranspose]
  have hPV : tTranspose (tMul V (tTranspose V)) = tMul V (tTranspose V) := by
    rw [tTranspose_tMul, tTranspose_tTranspose]
  have h1 : tFrobInner (tMul (tMul U (tTranspose U)) A) B =
      tFrobInner A (tMul (tMul U (tTranspose U)) B) := by
    rw [tFrobInner_tMul_left, hPU]
  have h2 : tFrobInner (tMul A (tMul V (tTranspose V))) B =
      tFrobInner A (tMul B (tMul V (tTranspose V))) := by
    rw [tFrobInner_tMul_right, hPV]
  have h3 : tFrobInner (tMul (tMul (tMul U (tTranspose U)) A) (tMul V (tTranspose V))) B =
      tFrobInner A (tMul (tMul (tMul U (tTranspose U)) B) (tMul V (tTranspose V))) := by
    rw [tFrobInner_tMul_right, hPV, tFrobInner_tMul_left, hPU]
    simp only [tMul_assoc]
  linarith

lemma tFrobInner_projTPerp_left {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (A B : Tensor3 n₁ n₂ n₃) :
    tFrobInner (projTPerp U V A) B = tFrobInner A (projTPerp U V B) := by
  simp only [projTPerp_def, tFrobInner_sub_left, tFrobInner_sub_right, tFrobInner_projT_left]

lemma projT_projT {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) (Z : Tensor3 n₁ n₂ n₃) :
    projT U V (projT U V Z) = projT U V Z := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  have hUU : (tFftReal U ξ)ᴴ * tFftReal U ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hU ξ
  have hVV : (tFftReal V ξ)ᴴ * tFftReal V ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hV ξ
  let PU := tFftReal U ξ * (tFftReal U ξ)ᴴ
  let PV := tFftReal V ξ * (tFftReal V ξ)ᴴ
  let Zξ := tFftReal Z ξ
  have hPU : PU * PU = PU := by
    calc (tFftReal U ξ * (tFftReal U ξ)ᴴ) * (tFftReal U ξ * (tFftReal U ξ)ᴴ)
        = tFftReal U ξ * (((tFftReal U ξ)ᴴ * tFftReal U ξ) * (tFftReal U ξ)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = PU := by rw [hUU, Matrix.one_mul]
  have hPV : PV * PV = PV := by
    calc (tFftReal V ξ * (tFftReal V ξ)ᴴ) * (tFftReal V ξ * (tFftReal V ξ)ᴴ)
        = tFftReal V ξ * (((tFftReal V ξ)ᴴ * tFftReal V ξ) * (tFftReal V ξ)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = PV := by rw [hVV, Matrix.one_mul]
  rw [tFftReal_projT, tFftReal_projT]
  change PU * (PU * Zξ + Zξ * PV - PU * Zξ * PV) +
      (PU * Zξ + Zξ * PV - PU * Zξ * PV) * PV -
      PU * (PU * Zξ + Zξ * PV - PU * Zξ * PV) * PV = PU * Zξ + Zξ * PV - PU * Zξ * PV
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  have a1 : PU * (PU * Zξ) = PU * Zξ := by rw [← Matrix.mul_assoc, hPU]
  have a2 : Zξ * PV * PV = Zξ * PV := by rw [Matrix.mul_assoc, hPV]
  have a3 : PU * (PU * Zξ * PV) = PU * Zξ * PV := by
    rw [← Matrix.mul_assoc PU (PU * Zξ) PV, ← Matrix.mul_assoc PU PU Zξ, hPU]
  have a4 : PU * Zξ * PV * PV = PU * Zξ * PV := by rw [Matrix.mul_assoc (PU * Zξ), hPV]
  have a5 : PU * (Zξ * PV) = PU * Zξ * PV := (Matrix.mul_assoc _ _ _).symm
  simp only [a1, a2, a3, a4, a5]
  abel

lemma tFrobInner_projT_projTPerp {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) (A B : Tensor3 n₁ n₂ n₃) :
    tFrobInner (projT U V A) (projTPerp U V B) = 0 := by
  calc tFrobInner (projT U V A) (projTPerp U V B)
      = tFrobInner (projT U V A) B - tFrobInner (projT U V A) (projT U V B) := by
        rw [projTPerp_def, tFrobInner_sub_right]
    _ = tFrobInner (projT U V A) B - tFrobInner (projT U V (projT U V A)) B := by
        rw [← tFrobInner_projT_left]
    _ = 0 := by rw [projT_projT hU hV, sub_self]

lemma projTPerp_projTPerp {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) (Z : Tensor3 n₁ n₂ n₃) :
    projTPerp U V (projTPerp U V Z) = projTPerp U V Z := by
  simp only [projTPerp_def, projT_sub, projT_projT hU hV]; abel

lemma tFrobNormSq_eq_projT_add_projTPerp {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) (Z : Tensor3 n₁ n₂ n₃) :
    tFrobNormSq Z = tFrobNormSq (projT U V Z) + tFrobNormSq (projTPerp U V Z) := by
  have hz : Z = projT U V Z + projTPerp U V Z := (projT_add_projTPerp U V Z).symm
  calc tFrobNormSq Z = tFrobInner (projT U V Z + projTPerp U V Z)
        (projT U V Z + projTPerp U V Z) := by rw [tFrobNormSq_def, ← hz]
    _ = tFrobNormSq (projT U V Z) + 2 * tFrobInner (projT U V Z) (projTPerp U V Z) +
        tFrobNormSq (projTPerp U V Z) := by
        simp only [tFrobNormSq_def, tFrobInner_add_left, tFrobInner_add_right,
          tFrobInner_comm (projTPerp U V Z)]
        ring
    _ = tFrobNormSq (projT U V Z) + tFrobNormSq (projTPerp U V Z) := by
        rw [tFrobInner_projT_projTPerp hU hV, mul_zero, add_zero]

lemma tFrobNorm_projT_le {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) (Z : Tensor3 n₁ n₂ n₃) :
    tFrobNorm (projT U V Z) ≤ tFrobNorm Z := by
  rw [tFrobNorm_def, tFrobNorm_def, tFrobNormSq_eq_projT_add_projTPerp hU hV Z]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (tFrobNormSq_nonneg _))

lemma tFrobNorm_projTPerp_le {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) (Z : Tensor3 n₁ n₂ n₃) :
    tFrobNorm (projTPerp U V Z) ≤ tFrobNorm Z := by
  rw [tFrobNorm_def, tFrobNorm_def, tFrobNormSq_eq_projT_add_projTPerp hU hV Z]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (tFrobNormSq_nonneg _))

lemma projT_self_tMul_tTranspose {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) :
    projT U V (tMul U (tTranspose V)) = tMul U (tTranspose V) := by
  have hPU : tMul (tMul U (tTranspose U)) (tMul U (tTranspose V)) = tMul U (tTranspose V) := by
    rw [← tMul_assoc, tMul_assoc U, isTOrthonormalCols_iff.mp hU, tMul_tIdentity]
  have hPV : tMul (tMul U (tTranspose V)) (tMul V (tTranspose V)) = tMul U (tTranspose V) := by
    rw [tMul_assoc, ← tMul_assoc (tTranspose V), isTOrthonormalCols_iff.mp hV, tIdentity_tMul]
  rw [projT_def, hPU, hPV]; abel

lemma tFrobInner_eq_zero_of_isSkinnyTSVD_projTPerp {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {L₀ : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {S : Tensor3 r r n₃} {V : Tensor3 n₂ r n₃}
    (hTSVD : IsSkinnyTSVD L₀ U S V) (Z : Tensor3 n₁ n₂ n₃) :
    tFrobInner L₀ (projTPerp U V Z) = 0 := by
  rw [isSkinnyTSVD_def] at hTSVD
  rcases hTSVD with ⟨hU, hV, _, _, rfl⟩
  have hPU : projT U V (tMul (tMul U S) (tTranspose V)) = tMul (tMul U S) (tTranspose V) := by
    have h1 : tMul (tMul U (tTranspose U)) (tMul (tMul U S) (tTranspose V)) =
        tMul (tMul U S) (tTranspose V) := by
      rw [← tMul_assoc, ← tMul_assoc, tMul_assoc U (tTranspose U) U,
        isTOrthonormalCols_iff.mp hU, tMul_tIdentity]
    have h2 : tMul (tMul (tMul U S) (tTranspose V)) (tMul V (tTranspose V)) =
        tMul (tMul U S) (tTranspose V) := by
      rw [tMul_assoc, ← tMul_assoc (tTranspose V) V, isTOrthonormalCols_iff.mp hV, tIdentity_tMul]
    rw [projT_def, h1, h2]; abel
  rw [← hPU]
  exact tFrobInner_projT_projTPerp hU hV _ Z

lemma tMul_tTranspose_projTPerp_eq_zero {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (Z : Tensor3 n₁ n₂ n₃) :
    tMul (tTranspose U) (projTPerp U V Z) = 0 := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  have hUU : (tFftReal U ξ)ᴴ * tFftReal U ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hU ξ
  rw [tFftReal_tMul, tFftReal_tTranspose, tFftReal_projTPerp, tFftReal_zero]
  have hzero : (tFftReal U ξ)ᴴ *
      ((1 : Matrix (Fin n₁) (Fin n₁) ℂ) - tFftReal U ξ * (tFftReal U ξ)ᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUU, Matrix.one_mul, sub_self]
  calc (tFftReal U ξ)ᴴ *
        (((1 : Matrix (Fin n₁) (Fin n₁) ℂ) - tFftReal U ξ * (tFftReal U ξ)ᴴ) * tFftReal Z ξ *
          ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) - tFftReal V ξ * (tFftReal V ξ)ᴴ))
      = ((tFftReal U ξ)ᴴ *
          ((1 : Matrix (Fin n₁) (Fin n₁) ℂ) - tFftReal U ξ * (tFftReal U ξ)ᴴ)) *
          (tFftReal Z ξ *
            ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) - tFftReal V ξ * (tFftReal V ξ)ᴴ)) := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hzero, Matrix.zero_mul]

lemma projTPerp_tMul_eq_zero {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hV : IsTOrthonormalCols V) (Z : Tensor3 n₁ n₂ n₃) :
    tMul (projTPerp U V Z) V = 0 := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  have hVV : (tFftReal V ξ)ᴴ * tFftReal V ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hV ξ
  rw [tFftReal_tMul, tFftReal_projTPerp, tFftReal_zero]
  have hzero : ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) - tFftReal V ξ * (tFftReal V ξ)ᴴ) *
      tFftReal V ξ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVV, Matrix.mul_one, sub_self]
  calc (((1 : Matrix (Fin n₁) (Fin n₁) ℂ) - tFftReal U ξ * (tFftReal U ξ)ᴴ) * tFftReal Z ξ *
          ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) - tFftReal V ξ * (tFftReal V ξ)ᴴ)) * tFftReal V ξ
      = (((1 : Matrix (Fin n₁) (Fin n₁) ℂ) - tFftReal U ξ * (tFftReal U ξ)ᴴ) * tFftReal Z ξ) *
          (((1 : Matrix (Fin n₂) (Fin n₂) ℂ) - tFftReal V ξ * (tFftReal V ξ)ᴴ) * tFftReal V ξ) := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hzero, Matrix.mul_zero]

private lemma toEuclideanLin_one_apply {r : ℕ} (x : EuclideanSpace ℂ (Fin r)) :
    (1 : Matrix (Fin r) (Fin r) ℂ).toEuclideanLin x = x := by
  ext i
  change (WithLp.toLp 2 ((1 : Matrix (Fin r) (Fin r) ℂ) *ᵥ x.ofLp)) i = x i
  rw [Matrix.one_mulVec]

private lemma toEuclideanLin_add_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  ext i
  change ((A + B) *ᵥ x.ofLp) i = (A *ᵥ x.ofLp) i + (B *ᵥ x.ofLp) i
  simp [Matrix.add_mulVec]

private lemma toEuclideanLin_zero_apply {m n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    (0 : Matrix (Fin m) (Fin n) ℂ).toEuclideanLin x = 0 := by
  ext i
  change ((0 : Matrix (Fin m) (Fin n) ℂ) *ᵥ x.ofLp) i = 0
  simp

lemma tensorSpectralNorm_projTPerp_le {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) (Z : Tensor3 n₁ n₂ n₃) :
    tensorSpectralNorm (projTPerp U V Z) ≤ tensorSpectralNorm Z := by
  rw [projTPerp_eq_tMul]
  have hnorm_proj : ∀ {m k : ℕ} (Q : Tensor3 m k n₃), IsTOrthonormalCols Q →
      tensorSpectralNorm (tIdentity (Fin m) n₃ ℝ - tMul Q (tTranspose Q)) ≤ 1 := by
    intro m k Q hQ
    rw [tensorSpectralNorm_le_iff]
    intro ξ
    rw [tFftReal_sub, Pi.sub_apply, tFftReal_tIdentity, tFftReal_tMul, tFftReal_tTranspose]
    have hQQ : (tFftReal Q ξ)ᴴ * tFftReal Q ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hQ ξ
    let P := (1 : Matrix (Fin m) (Fin m) ℂ) - tFftReal Q ξ * (tFftReal Q ξ)ᴴ
    refine l2_opNorm_le_of_bound P zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hP_herm : P.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hP_idem : P * P = P := by
      have h1 : (tFftReal Q ξ * (tFftReal Q ξ)ᴴ) * (tFftReal Q ξ * (tFftReal Q ξ)ᴴ) =
          tFftReal Q ξ * (tFftReal Q ξ)ᴴ := by
        calc (tFftReal Q ξ * (tFftReal Q ξ)ᴴ) * (tFftReal Q ξ * (tFftReal Q ξ)ᴴ)
            = tFftReal Q ξ * (((tFftReal Q ξ)ᴴ * tFftReal Q ξ) * (tFftReal Q ξ)ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = tFftReal Q ξ * (tFftReal Q ξ)ᴴ := by rw [hQQ, Matrix.one_mul]
      calc P * P = (1 - tFftReal Q ξ * (tFftReal Q ξ)ᴴ) *
              (1 - tFftReal Q ξ * (tFftReal Q ξ)ᴴ) := rfl
        _ = 1 - tFftReal Q ξ * (tFftReal Q ξ)ᴴ -
              (tFftReal Q ξ * (tFftReal Q ξ)ᴴ -
                (tFftReal Q ξ * (tFftReal Q ξ)ᴴ) * (tFftReal Q ξ * (tFftReal Q ξ)ᴴ)) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
        _ = P := by rw [h1]; dsimp [P]; abel
    have hP_sub : Pᴴ * (1 - P) = 0 := by
      rw [hP_herm.eq, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
    have hperp : ⟪P.toEuclideanLin x, (1 - P).toEuclideanLin x⟫_ℂ = 0 := by
      have hadj : (Pᴴ * (1 - P)).toEuclideanLin x =
          LinearMap.adjoint P.toEuclideanLin ((1 - P).toEuclideanLin x) := by
        rw [Matrix.toLpLin_mul 2 2 2 Pᴴ (1 - P), LinearMap.comp_apply,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      calc ⟪P.toEuclideanLin x, (1 - P).toEuclideanLin x⟫_ℂ
          = ⟪x, LinearMap.adjoint P.toEuclideanLin ((1 - P).toEuclideanLin x)⟫_ℂ :=
            (LinearMap.adjoint_inner_right P.toEuclideanLin x _).symm
        _ = ⟪x, (Pᴴ * (1 - P)).toEuclideanLin x⟫_ℂ := by rw [← hadj]
        _ = 0 := by rw [hP_sub, toEuclideanLin_zero_apply, inner_zero_right]
    have hx : P.toEuclideanLin x + (1 - P).toEuclideanLin x = x := by
      rw [← toEuclideanLin_add_apply, add_sub_cancel, toEuclideanLin_one_apply]
    have hpyth : ‖P.toEuclideanLin x‖ ^ 2 + ‖(1 - P).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      conv_rhs => rw [← hx]
      simp only [sq]
      exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp).symm
    have hsq : ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      linarith [hpyth, sq_nonneg ‖(1 - P).toEuclideanLin x‖]
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2
  calc tensorSpectralNorm (tMul (tMul (tIdentity (Fin n₁) n₃ ℝ - tMul U (tTranspose U)) Z)
          (tIdentity (Fin n₂) n₃ ℝ - tMul V (tTranspose V)))
      ≤ tensorSpectralNorm (tMul (tIdentity (Fin n₁) n₃ ℝ - tMul U (tTranspose U)) Z) *
          tensorSpectralNorm (tIdentity (Fin n₂) n₃ ℝ - tMul V (tTranspose V)) :=
        tensorSpectralNorm_tMul_le _ _
    _ ≤ (tensorSpectralNorm (tIdentity (Fin n₁) n₃ ℝ - tMul U (tTranspose U)) *
          tensorSpectralNorm Z) * 1 :=
        mul_le_mul (tensorSpectralNorm_tMul_le _ _) (hnorm_proj V hV)
          (tensorSpectralNorm_nonneg _) (mul_nonneg (tensorSpectralNorm_nonneg _)
          (tensorSpectralNorm_nonneg _))
    _ ≤ (1 * tensorSpectralNorm Z) * 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hnorm_proj U hU)
          (tensorSpectralNorm_nonneg Z)) zero_le_one
    _ = tensorSpectralNorm Z := by ring

private lemma matrix_add_witness_l2_opNorm_le_one {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℂ) (V : Matrix (Fin n₂) (Fin r) ℂ)
    (J : Matrix (Fin n₁) (Fin n₂) ℂ)
    (hUU : Uᴴ * U = 1) (hVV : Vᴴ * V = 1)
    (hUJ : Uᴴ * J = 0) (hJV : J * V = 0) (hJ : ‖J‖ ≤ 1) :
    ‖U * Vᴴ + J‖ ≤ 1 := by
  refine l2_opNorm_le_of_bound (U * Vᴴ + J) zero_le_one fun x ↦ ?_
  rw [one_mul]
  set x₁ := (V * Vᴴ).toEuclideanLin x
  set x₂ := (1 - V * Vᴴ).toEuclideanLin x
  have hx : x₁ + x₂ = x := by
    rw [← toEuclideanLin_add_apply, add_sub_cancel, toEuclideanLin_one_apply]
  have hxperp : ⟪x₁, x₂⟫_ℂ = 0 := by
    have hadj : ((V * Vᴴ)ᴴ * (1 - V * Vᴴ)).toEuclideanLin x =
        LinearMap.adjoint (V * Vᴴ).toEuclideanLin ((1 - V * Vᴴ).toEuclideanLin x) := by
      rw [Matrix.toLpLin_mul 2 2 2 (V * Vᴴ)ᴴ (1 - V * Vᴴ), LinearMap.comp_apply,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hprod0 : (V * Vᴴ)ᴴ * (1 - V * Vᴴ) = 0 := by
      have h1 : (V * Vᴴ)ᴴ = V * Vᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have h2 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
        calc (V * Vᴴ) * (V * Vᴴ) = V * ((Vᴴ * V) * Vᴴ) := by simp only [Matrix.mul_assoc]
          _ = V * Vᴴ := by rw [hVV, Matrix.one_mul]
      rw [h1, Matrix.mul_sub, Matrix.mul_one, h2, sub_self]
    calc ⟪x₁, x₂⟫_ℂ
        = ⟪x, LinearMap.adjoint (V * Vᴴ).toEuclideanLin x₂⟫_ℂ :=
          (LinearMap.adjoint_inner_right (V * Vᴴ).toEuclideanLin x x₂).symm
      _ = ⟪x, ((V * Vᴴ)ᴴ * (1 - V * Vᴴ)).toEuclideanLin x⟫_ℂ := by rw [← hadj]
      _ = 0 := by rw [hprod0, toEuclideanLin_zero_apply, inner_zero_right]
  have hxnorm : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = ‖x‖ ^ 2 := by
    conv_rhs => rw [← hx]
    simp only [sq]
    exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x₁ x₂ hxperp).symm
  have hUVx₂ : (U * Vᴴ).toEuclideanLin x₂ = 0 := by
    have hlin : (U * Vᴴ).toEuclideanLin x₂ = ((U * Vᴴ) * (1 - V * Vᴴ)).toEuclideanLin x := by
      change (U * Vᴴ).toEuclideanLin ((1 - V * Vᴴ).toEuclideanLin x) = _
      rw [Matrix.toLpLin_mul 2 2 2 (U * Vᴴ) (1 - V * Vᴴ), LinearMap.comp_apply]
    have hm : (U * Vᴴ) * (1 - V * Vᴴ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc U Vᴴ, ← Matrix.mul_assoc Vᴴ V Vᴴ,
        hVV, Matrix.one_mul, sub_self]
    rw [hlin, hm, toEuclideanLin_zero_apply]
  have hJx₁ : J.toEuclideanLin x₁ = 0 := by
    have hlin : J.toEuclideanLin x₁ = (J * (V * Vᴴ)).toEuclideanLin x := by
      change J.toEuclideanLin ((V * Vᴴ).toEuclideanLin x) = _
      rw [Matrix.toLpLin_mul 2 2 2 J (V * Vᴴ), LinearMap.comp_apply]
    rw [hlin, ← Matrix.mul_assoc, hJV, Matrix.zero_mul, toEuclideanLin_zero_apply]
  have hy : (U * Vᴴ + J).toEuclideanLin x =
      (U * Vᴴ).toEuclideanLin x₁ + J.toEuclideanLin x₂ := by
    calc (U * Vᴴ + J).toEuclideanLin x
        = (U * Vᴴ + J).toEuclideanLin (x₁ + x₂) :=
          congrArg (U * Vᴴ + J).toEuclideanLin hx.symm
      _ = (U * Vᴴ).toEuclideanLin (x₁ + x₂) + J.toEuclideanLin (x₁ + x₂) :=
          toEuclideanLin_add_apply _ _ _
      _ = ((U * Vᴴ).toEuclideanLin x₁ + (U * Vᴴ).toEuclideanLin x₂) +
            (J.toEuclideanLin x₁ + J.toEuclideanLin x₂) := by
          rw [map_add, map_add]
      _ = (U * Vᴴ).toEuclideanLin x₁ + J.toEuclideanLin x₂ := by
          rw [hUVx₂, hJx₁, add_zero, zero_add]
  have hyperp : ⟪(U * Vᴴ).toEuclideanLin x₁, J.toEuclideanLin x₂⟫_ℂ = 0 := by
    have hadj : ((U * Vᴴ)ᴴ * J).toEuclideanLin x₂ =
        LinearMap.adjoint (U * Vᴴ).toEuclideanLin (J.toEuclideanLin x₂) := by
      rw [Matrix.toLpLin_mul 2 2 2 (U * Vᴴ)ᴴ J, LinearMap.comp_apply,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hprod0 : (U * Vᴴ)ᴴ * J = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hUJ,
        Matrix.mul_zero]
    calc ⟪(U * Vᴴ).toEuclideanLin x₁, J.toEuclideanLin x₂⟫_ℂ
        = ⟪x₁, LinearMap.adjoint (U * Vᴴ).toEuclideanLin (J.toEuclideanLin x₂)⟫_ℂ :=
          (LinearMap.adjoint_inner_right (U * Vᴴ).toEuclideanLin x₁ _).symm
      _ = ⟪x₁, ((U * Vᴴ)ᴴ * J).toEuclideanLin x₂⟫_ℂ := by rw [← hadj]
      _ = 0 := by rw [hprod0, toEuclideanLin_zero_apply, inner_zero_right]
  have hUV_le : ‖(U * Vᴴ).toEuclideanLin x₁‖ ≤ ‖x₁‖ := by
    have hVnorm : ‖Vᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact l2_opNorm_le_one_of_conjTranspose_mul_self hVV
    have hUnorm : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self hUU
    calc ‖(U * Vᴴ).toEuclideanLin x₁‖ ≤ ‖U * Vᴴ‖ * ‖x₁‖ := norm_toEuclideanLin_le _ _
      _ ≤ (‖U‖ * ‖Vᴴ‖) * ‖x₁‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * ‖x₁‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hUnorm hVnorm (norm_nonneg _) zero_le_one)
            (norm_nonneg _)
      _ = ‖x₁‖ := by ring
  have hJ_le : ‖J.toEuclideanLin x₂‖ ≤ ‖x₂‖ := by
    calc ‖J.toEuclideanLin x₂‖ ≤ ‖J‖ * ‖x₂‖ := norm_toEuclideanLin_le _ _
      _ ≤ 1 * ‖x₂‖ := mul_le_mul_of_nonneg_right hJ (norm_nonneg _)
      _ = ‖x₂‖ := one_mul _
  rw [hy]
  have hsq : ‖(U * Vᴴ).toEuclideanLin x₁ + J.toEuclideanLin x₂‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hadd : ‖(U * Vᴴ).toEuclideanLin x₁ + J.toEuclideanLin x₂‖ ^ 2 =
        ‖(U * Vᴴ).toEuclideanLin x₁‖ ^ 2 + ‖J.toEuclideanLin x₂‖ ^ 2 := by
      simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hyperp
    rw [hadd, ← hxnorm]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hUV_le 2)
      (pow_le_pow_left₀ (norm_nonneg _) hJ_le 2)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

lemma tensorSpectralNorm_add_witness_le_one {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃} {J : Tensor3 n₁ n₂ n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V)
    (hUJ : tMul (tTranspose U) J = 0) (hJV : tMul J V = 0)
    (hJ : tensorSpectralNorm J ≤ 1) :
    tensorSpectralNorm (tMul U (tTranspose V) + J) ≤ 1 := by
  rw [tensorSpectralNorm_le_iff]
  intro ξ
  have hUU : (tFftReal U ξ)ᴴ * tFftReal U ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hU ξ
  have hVV : (tFftReal V ξ)ᴴ * tFftReal V ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hV ξ
  have hUJξ : (tFftReal U ξ)ᴴ * tFftReal J ξ = 0 := by
    have := congrFun (congrArg tFftReal hUJ) ξ
    simpa [tFftReal_tMul, tFftReal_tTranspose, tFftReal_zero] using this
  have hJVξ : tFftReal J ξ * tFftReal V ξ = 0 := by
    have := congrFun (congrArg tFftReal hJV) ξ
    simpa [tFftReal_tMul, tFftReal_zero] using this
  rw [tFftReal_add, Pi.add_apply, tFftReal_tMul, tFftReal_tTranspose]
  exact matrix_add_witness_l2_opNorm_le_one (tFftReal U ξ) (tFftReal V ξ) (tFftReal J ξ)
    hUU hVV hUJξ hJVξ ((norm_tFftReal_le_tensorSpectralNorm J ξ).trans hJ)

lemma exists_isSkinnyTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    ∃ (U : Tensor3 n₁ (tubalRank A) n₃) (S : Tensor3 (tubalRank A) (tubalRank A) n₃)
      (V : Tensor3 n₂ (tubalRank A) n₃), IsSkinnyTSVD A U S V := by
  obtain ⟨U₀, S₀, V₀, hSVD⟩ := exists_orderedFullTSVD A
  let r := tubalRank A
  have hr1 : r ≤ n₁ := (tubalRank_le_min A).trans (min_le_left _ _)
  have hr2 : r ≤ n₂ := (tubalRank_le_min A).trans (min_le_right _ _)
  let Ur : Tensor3 n₁ r n₃ := fun k ↦ (U₀ k).submatrix id (Fin.castLE hr1)
  let Vr : Tensor3 n₂ r n₃ := fun k ↦ (V₀ k).submatrix id (Fin.castLE hr2)
  let Sr : Tensor3 r r n₃ := fun k ↦ (S₀ k).submatrix (Fin.castLE hr1) (Fin.castLE hr2)
  refine ⟨Ur, Sr, Vr, ?_⟩
  rw [isSkinnyTSVD_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isTOrthonormalCols_iff_tFftReal]
    intro ξ; ext a b
    have hU := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.1 ξ
    have hUl : (tFftReal U₀ ξ)ᴴ * tFftReal U₀ ξ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    have hmul := congrFun (congrFun hUl (Fin.castLE hr1 a)) (Fin.castLE hr1 b)
    simpa [Ur, tFftReal_submatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff] using hmul
  · rw [isTOrthonormalCols_iff_tFftReal]
    intro ξ; ext a b
    have hV := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.2.2.1 ξ
    have hVl : (tFftReal V₀ ξ)ᴴ * tFftReal V₀ ξ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV
    have hmul := congrFun (congrFun hVl (Fin.castLE hr2 a)) (Fin.castLE hr2 b)
    simpa [Vr, tFftReal_submatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff] using hmul
  · intro k a b hab
    exact hSVD.1.2.1 k (Fin.castLE hr1 a) (Fin.castLE hr2 b) (by simpa using hab)
  · intro ξ j
    have hj : (j : ℕ) < min n₁ n₂ := lt_of_lt_of_le j.isLt (tubalRank_le_min A)
    have hi : Fin.castLE (Nat.min_le_left n₁ n₂) ⟨j, hj⟩ = Fin.castLE hr1 j := Fin.ext rfl
    have hk : Fin.castLE (Nat.min_le_right n₁ n₂) ⟨j, hj⟩ = Fin.castLE hr2 j := Fin.ext rfl
    have hS := hSVD.2.1 ξ ⟨j, hj⟩
    rw [hi, hk] at hS
    simpa [Sr, tFftReal_submatrix, Matrix.submatrix_apply] using hS
  · refine tFftReal_injective (funext fun ξ ↦ ?_)
    conv_lhs => rw [hSVD.1.2.2.2, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
    rw [tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
    ext a b
    have hzero : ∀ (i : Fin n₁) (j : Fin n₂), ¬ ((i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r) →
        tFftReal S₀ ξ i j = 0 := by
      intro i j hij
      by_cases heq : (i : ℕ) = (j : ℕ)
      · have hge : r ≤ (i : ℕ) := by omega
        by_cases hmin : (i : ℕ) < min n₁ n₂
        · have hle : Module.finrank ℂ (tFftReal A ξ).toEuclideanLin.range ≤ (i : ℕ) := by
            rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
            exact (rank_tFftReal_le_tubalRank A ξ).trans hge
          rw [← LinearMap.singularValues_eq_zero_iff_le_finrank_range] at hle
          have hre := (hSVD.fourier_singularValue_eq ξ ⟨i, hmin⟩).trans hle
          have him := (hSVD.2.1 ξ ⟨i, hmin⟩).2
          have hi_eq : Fin.castLE (Nat.min_le_left n₁ n₂) ⟨i, hmin⟩ = i := Fin.ext rfl
          have hj_eq : Fin.castLE (Nat.min_le_right n₁ n₂) ⟨i, hmin⟩ = j := Fin.ext heq
          apply Complex.ext
          · simpa [hi_eq, hj_eq] using hre
          · simpa [hi_eq, hj_eq] using him
        · exact isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i j (by omega)
      · exact isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i j heq
    have hRHS : ∀ y : Fin n₂,
        (∑ x : Fin n₁, tFftReal U₀ ξ a x * tFftReal S₀ ξ x y) *
            star (tFftReal V₀ ξ b y) =
          if hy : (y : ℕ) < r then
            tFftReal U₀ ξ a (Fin.castLE hr1 ⟨y, hy⟩) *
              tFftReal S₀ ξ (Fin.castLE hr1 ⟨y, hy⟩) y *
              star (tFftReal V₀ ξ b y)
          else 0 := by
      intro y
      split_ifs with hy
      · rw [Finset.sum_eq_single (Fin.castLE hr1 ⟨y, hy⟩)]
        · intro x _ hx
          have hne : ¬ ((x : ℕ) = (y : ℕ) ∧ (x : ℕ) < r) := by
            intro ⟨hxy, _⟩; exact hx (Fin.ext hxy)
          rw [hzero x y hne, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · have hs0 : ∑ x : Fin n₁, tFftReal U₀ ξ a x * tFftReal S₀ ξ x y = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [hzero x y (by omega), mul_zero]
        rw [hs0, zero_mul]
    simp only [Ur, Sr, Vr, tFftReal_submatrix, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply, id_eq]
    rw [Finset.sum_congr rfl fun y _ ↦ hRHS y,
      sum_fin_castLE hr2 _ (fun y hy ↦ by simp [not_lt.mpr hy])]
    symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hLHS : ∑ x : Fin r, tFftReal U₀ ξ a (Fin.castLE hr1 x) *
        tFftReal S₀ ξ (Fin.castLE hr1 x) (Fin.castLE hr2 j) =
        tFftReal U₀ ξ a (Fin.castLE hr1 j) *
          tFftReal S₀ ξ (Fin.castLE hr1 j) (Fin.castLE hr2 j) := by
      rw [Finset.sum_eq_single j]
      · intro x _ hx
        rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ _ _ (fun h ↦ hx (Fin.ext (by simpa using h))),
          mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hLHS]
    simp

lemma tFrobInner_tMul_tTranspose_of_isSkinnyTSVD {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {A : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {S : Tensor3 r r n₃} {V : Tensor3 n₂ r n₃}
    (hTSVD : IsSkinnyTSVD A U S V) :
    tFrobInner (tMul U (tTranspose V)) A =
      (n₃ : ℝ)⁻¹ * ∑ ξ : Fin n₃, ∑ j : Fin r, (tFftReal S ξ j j).re := by
  rw [isSkinnyTSVD_def] at hTSVD
  rcases hTSVD with ⟨hU, hV, _, _, rfl⟩
  rw [tFrobInner_eq_tFftReal]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hUU : (tFftReal U ξ)ᴴ * tFftReal U ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hU ξ
  have hVV : (tFftReal V ξ)ᴴ * tFftReal V ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hV ξ
  have htr : ((tFftReal (tMul U (tTranspose V)) ξ)ᴴ *
        tFftReal (tMul (tMul U S) (tTranspose V)) ξ).trace = (tFftReal S ξ).trace := by
    simp only [tFftReal_tMul, tFftReal_tTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hprod : (tFftReal V ξ * (tFftReal U ξ)ᴴ) *
          (tFftReal U ξ * tFftReal S ξ * (tFftReal V ξ)ᴴ) =
        tFftReal V ξ * tFftReal S ξ * (tFftReal V ξ)ᴴ := by
      calc (tFftReal V ξ * (tFftReal U ξ)ᴴ) * (tFftReal U ξ * tFftReal S ξ * (tFftReal V ξ)ᴴ)
          = tFftReal V ξ * (((tFftReal U ξ)ᴴ * tFftReal U ξ) * tFftReal S ξ) *
              (tFftReal V ξ)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = tFftReal V ξ * tFftReal S ξ * (tFftReal V ξ)ᴴ := by rw [hUU, Matrix.one_mul]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  rw [htr, RCLike.re_to_complex]
  change (∑ j : Fin r, tFftReal S ξ j j).re = ∑ j : Fin r, (tFftReal S ξ j j).re
  exact Complex.re_sum _ _

lemma tensorNuclearNorm_eq_sum_skinnyTSVD {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {A : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {S : Tensor3 r r n₃} {V : Tensor3 n₂ r n₃}
    (hTSVD : IsSkinnyTSVD A U S V) :
    tensorNuclearNorm A = (n₃ : ℝ)⁻¹ * ∑ ξ : Fin n₃, ∑ j : Fin r, (tFftReal S ξ j j).re := by
  have hinner := tFrobInner_tMul_tTranspose_of_isSkinnyTSVD hTSVD
  rw [isSkinnyTSVD_def] at hTSVD
  rcases hTSVD with ⟨hU, hV, hSdiag, hSnn, hAeq⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨G, hG, hGA⟩ := exists_dual_witness_tensorNuclearNorm A
    rw [← hGA, tFrobInner_eq_tFftReal]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    let Uξ := tFftReal U ξ
    let Sξ := tFftReal S ξ
    let Vξ := tFftReal V ξ
    let Hξ := Uξᴴ * tFftReal G ξ * Vξ
    have htr : ((tFftReal G ξ)ᴴ * tFftReal A ξ).trace = (Hξᴴ * Sξ).trace := by
      rw [hAeq, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
      calc ((tFftReal G ξ)ᴴ * (Uξ * Sξ * Vξᴴ)).trace
          = (Vξᴴ * ((tFftReal G ξ)ᴴ * (Uξ * Sξ))).trace := by
            rw [← Matrix.mul_assoc ((tFftReal G ξ)ᴴ), Matrix.trace_mul_comm]
        _ = ((Vξᴴ * (tFftReal G ξ)ᴴ * Uξ) * Sξ).trace := by simp only [Matrix.mul_assoc]
        _ = (Hξᴴ * Sξ).trace := by simp [Hξ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [htr, RCLike.re_to_complex]
    have hdiag : (Hξᴴ * Sξ).trace = ∑ j : Fin r, Hξᴴ j j * Sξ j j := by
      change ∑ i : Fin r, ∑ k : Fin r, Hξᴴ i k * Sξ k i = _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · intro k _ hk
        dsimp only [Sξ]
        rw [isFDiagonal_iff_tFftReal.mp hSdiag ξ k j (Fin.val_ne_of_ne hk), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hdiag, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have him := (hSnn ξ j).2
    have hnn := (hSnn ξ j).1
    have hre : (Hξᴴ j j * Sξ j j).re = (Hξᴴ j j).re * (Sξ j j).re := by
      dsimp only [Sξ]
      simp [Complex.mul_re, him]
    rw [hre]
    have hH : ‖Hξᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      have hUn : ‖Uξᴴ‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact l2_opNorm_le_one_of_conjTranspose_mul_self
          (isTOrthonormalCols_iff_tFftReal.mp hU ξ)
      have hVn : ‖Vξ‖ ≤ 1 :=
        l2_opNorm_le_one_of_conjTranspose_mul_self (isTOrthonormalCols_iff_tFftReal.mp hV ξ)
      have hGn : ‖tFftReal G ξ‖ ≤ 1 := (norm_tFftReal_le_tensorSpectralNorm G ξ).trans hG
      calc ‖Hξ‖ ≤ ‖Uξᴴ * tFftReal G ξ‖ * ‖Vξ‖ := l2_opNorm_mul_le _ _
        _ ≤ (‖Uξᴴ‖ * ‖tFftReal G ξ‖) * ‖Vξ‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 :=
            mul_le_mul (mul_le_mul hUn hGn (norm_nonneg _) zero_le_one) hVn (norm_nonneg _)
              (by norm_num)
        _ = 1 := by ring
    have hj_le : (Hξᴴ j j).re ≤ 1 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        ((Matrix.norm_apply_le_l2_opNorm Hξᴴ j j).trans hH))
    exact mul_le_of_le_one_left hnn hj_le
  · rw [← hinner]
    calc tFrobInner (tMul U (tTranspose V)) A
        ≤ tensorSpectralNorm (tMul U (tTranspose V)) * tensorNuclearNorm A :=
          tFrobInner_le_tensorSpectralNorm_mul_tensorNuclearNorm _ _
      _ ≤ 1 * tensorNuclearNorm A :=
          mul_le_mul_of_nonneg_right
            (tensorSpectralNorm_tMul_isTOrthonormalCols_le_one hU hV)
            (tensorNuclearNorm_nonneg A)
      _ = tensorNuclearNorm A := one_mul _

lemma tFrobInner_tMul_tTranspose_eq_tensorNuclearNorm {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {A : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {S : Tensor3 r r n₃} {V : Tensor3 n₂ r n₃}
    (hTSVD : IsSkinnyTSVD A U S V) :
    tFrobInner (tMul U (tTranspose V)) A = tensorNuclearNorm A :=
  (tFrobInner_tMul_tTranspose_of_isSkinnyTSVD hTSVD).trans
    (tensorNuclearNorm_eq_sum_skinnyTSVD hTSVD).symm

lemma tFrobNormSq_tMul_tTranspose_eq {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) :
    tFrobNormSq (tMul U (tTranspose V)) = (r : ℝ) := by
  rw [tFrobNormSq_def, tFrobInner_eq_tFftReal]
  have hn3 : (0 : ℝ) < n₃ := Nat.cast_pos.mpr (NeZero.pos n₃)
  have htr : ∀ ξ : Fin n₃,
      ((tFftReal (tMul U (tTranspose V)) ξ)ᴴ * tFftReal (tMul U (tTranspose V)) ξ).trace.re =
        (r : ℝ) := by
    intro ξ
    have hUU : (tFftReal U ξ)ᴴ * tFftReal U ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hU ξ
    have hVV : (tFftReal V ξ)ᴴ * tFftReal V ξ = 1 := isTOrthonormalCols_iff_tFftReal.mp hV ξ
    rw [tFftReal_tMul, tFftReal_tTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hprod : (tFftReal V ξ * (tFftReal U ξ)ᴴ) * (tFftReal U ξ * (tFftReal V ξ)ᴴ) =
        tFftReal V ξ * (tFftReal V ξ)ᴴ := by
      calc (tFftReal V ξ * (tFftReal U ξ)ᴴ) * (tFftReal U ξ * (tFftReal V ξ)ᴴ)
          = tFftReal V ξ * (((tFftReal U ξ)ᴴ * tFftReal U ξ) * (tFftReal V ξ)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = tFftReal V ξ * (tFftReal V ξ)ᴴ := by rw [hUU, Matrix.one_mul]
    rw [hprod, Matrix.trace_mul_comm, hVV]
    simp [Matrix.trace_one, Fintype.card_fin]
  simp only [RCLike.re_to_complex, htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn3.ne', one_mul]

lemma tFrobNorm_tMul_tTranspose_eq_sqrt {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) :
    tFrobNorm (tMul U (tTranspose V)) = Real.sqrt (r : ℝ) := by
  rw [tFrobNorm_def, tFrobNormSq_tMul_tTranspose_eq hU hV]

lemma exists_dual_witness_projTPerp {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {A : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {S : Tensor3 r r n₃} {V : Tensor3 n₂ r n₃}
    (hTSVD : IsSkinnyTSVD A U S V) (Z : Tensor3 n₁ n₂ n₃) :
    ∃ J : Tensor3 n₁ n₂ n₃,
      tMul (tTranspose U) J = 0 ∧ tMul J V = 0 ∧
      tensorSpectralNorm J ≤ 1 ∧
      tFrobInner J (projTPerp U V Z) = tensorNuclearNorm (projTPerp U V Z) ∧
      tensorSpectralNorm (tMul U (tTranspose V) + J) ≤ 1 ∧
      tFrobInner (tMul U (tTranspose V) + J) A = tensorNuclearNorm A := by
  have hinner := tFrobInner_tMul_tTranspose_eq_tensorNuclearNorm hTSVD
  have hzero := tFrobInner_eq_zero_of_isSkinnyTSVD_projTPerp hTSVD
  rw [isSkinnyTSVD_def] at hTSVD
  rcases hTSVD with ⟨hU, hV, _, _, _⟩
  obtain ⟨G, hG, hGZ⟩ := exists_dual_witness_tensorNuclearNorm (projTPerp U V Z)
  refine ⟨projTPerp U V G, tMul_tTranspose_projTPerp_eq_zero hU G,
    projTPerp_tMul_eq_zero hV G, (tensorSpectralNorm_projTPerp_le hU hV G).trans hG, ?_, ?_, ?_⟩
  · rw [tFrobInner_projTPerp_left, projTPerp_projTPerp hU hV, hGZ]
  · exact tensorSpectralNorm_add_witness_le_one hU hV
      (tMul_tTranspose_projTPerp_eq_zero hU G) (projTPerp_tMul_eq_zero hV G)
      ((tensorSpectralNorm_projTPerp_le hU hV G).trans hG)
  · rw [tFrobInner_add_left, hinner, tFrobInner_comm (projTPerp U V G) A, hzero G, add_zero]

lemma tensorNuclearNorm_ge_of_dual {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {Q A : Tensor3 n₁ n₂ n₃} (hQ : tensorSpectralNorm Q ≤ 1)
    (hQA : tFrobInner Q A = tensorNuclearNorm A) (B : Tensor3 n₁ n₂ n₃) :
    tensorNuclearNorm A + tFrobInner Q (B - A) ≤ tensorNuclearNorm B := by
  calc tensorNuclearNorm A + tFrobInner Q (B - A)
      = tFrobInner Q A + (tFrobInner Q B - tFrobInner Q A) := by
        rw [← hQA, tFrobInner_sub_right]
    _ = tFrobInner Q B := by ring
    _ ≤ tensorSpectralNorm Q * tensorNuclearNorm B :=
        tFrobInner_le_tensorSpectralNorm_mul_tensorNuclearNorm Q B
    _ ≤ 1 * tensorNuclearNorm B :=
        mul_le_mul_of_nonneg_right hQ (tensorNuclearNorm_nonneg B)
    _ = tensorNuclearNorm B := one_mul _

lemma mem_frechetGrad_tensorNuclearNorm_of_dual {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {Q A : Tensor3 n₁ n₂ n₃} (hQ : tensorSpectralNorm Q ≤ 1)
    (hQA : tFrobInner Q A = tensorNuclearNorm A) :
    toVec Q ∈ VariationalAnalysis.frechetGrad
      (fun x : Tensor3Vec n₁ n₂ n₃ ↦ tensorNuclearNorm (ofVec x)) (toVec A) := by
  rw [VariationalAnalysis.mem_frechetGrad_iff_eventually]
  intro ε hε
  refine Filter.Eventually.of_forall fun y ↦ ?_
  have hsub := tensorNuclearNorm_ge_of_dual hQ hQA (ofVec y)
  have hinner : ⟪toVec Q, y - toVec A⟫_ℝ = tFrobInner Q (ofVec y - A) := by
    conv_lhs => rw [← toVec_ofVec y]
    rw [← toVec_sub, inner_toVec]
  rw [ofVec_toVec, hinner]
  have hε_nn : 0 ≤ ε * ‖y - toVec A‖ := mul_nonneg hε.le (norm_nonneg _)
  linarith

lemma exists_frechetGrad_tensorNuclearNorm_bound {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (L : Tensor3 n₁ n₂ n₃) :
    ∃ Q : Tensor3 n₁ n₂ n₃,
      toVec Q ∈ VariationalAnalysis.frechetGrad
        (fun x : Tensor3Vec n₁ n₂ n₃ ↦ tensorNuclearNorm (ofVec x)) (toVec L) ∧
      tFrobNorm Q ≤ Real.sqrt (min n₁ n₂ : ℝ) := by
  obtain ⟨Q, hQ, hQL⟩ := exists_dual_witness_tensorNuclearNorm L
  refine ⟨Q, mem_frechetGrad_tensorNuclearNorm_of_dual hQ hQL, ?_⟩
  calc tFrobNorm Q ≤ Real.sqrt (min n₁ n₂ : ℝ) * tensorSpectralNorm Q :=
        tFrobNorm_le_sqrt_min_mul_tensorSpectralNorm Q
    _ ≤ Real.sqrt (min n₁ n₂ : ℝ) * 1 := mul_le_mul_of_nonneg_left hQ (Real.sqrt_nonneg _)
    _ = Real.sqrt (min n₁ n₂ : ℝ) := mul_one _

end ProjectionsAndSubdiff

/-! ### Lemma S.11 (`con:lemmaA4`): Lipschitz Gradient and Descent of `‖·‖⁻¹` -/

section InverseNormLipschitz

lemma norm_inv_norm_cubed_smul_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) {x y : E} (hx : δ ≤ ‖x‖) (hy : δ ≤ ‖y‖) :
    ‖(‖x‖⁻¹ ^ 3) • x - (‖y‖⁻¹ ^ 3) • y‖ ≤ (2 / δ ^ 3) * ‖x - y‖ := by
  set a := ‖x‖
  set b := ‖y‖
  set d := ‖x - y‖
  have ha : 0 < a := lt_of_lt_of_le hδ hx
  have hb : 0 < b := lt_of_lt_of_le hδ hy
  have hdiff_sq := norm_sub_sq_real x y
  have hsq : ‖(a⁻¹ ^ 3) • x - (b⁻¹ ^ 3) • y‖ ^ 2 =
      d ^ 2 / (a ^ 3 * b ^ 3) + (b - a) ^ 2 * (a ^ 2 + a * b + b ^ 2) / (a ^ 4 * b ^ 4) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), inner_smul_left, inner_smul_right]
    have hxy : 2 * ⟪x, y⟫_ℝ = a ^ 2 + b ^ 2 - d ^ 2 := by
      have : d ^ 2 = a ^ 2 - 2 * ⟪x, y⟫_ℝ + b ^ 2 := hdiff_sq
      linarith
    calc ((a⁻¹ ^ 3 * a) ^ 2 - 2 * (a⁻¹ ^ 3 * (b⁻¹ ^ 3 * ⟪x, y⟫_ℝ)) + (b⁻¹ ^ 3 * b) ^ 2)
        = (a⁻¹ ^ 2) ^ 2 + (b⁻¹ ^ 2) ^ 2 - a⁻¹ ^ 3 * b⁻¹ ^ 3 * (2 * ⟪x, y⟫_ℝ) := by
          field_simp [ha.ne', hb.ne']; ring
      _ = (a⁻¹ ^ 2) ^ 2 + (b⁻¹ ^ 2) ^ 2 - a⁻¹ ^ 3 * b⁻¹ ^ 3 * (a ^ 2 + b ^ 2 - d ^ 2) := by
          rw [hxy]
      _ = d ^ 2 / (a ^ 3 * b ^ 3) +
          (b - a) ^ 2 * (a ^ 2 + a * b + b ^ 2) / (a ^ 4 * b ^ 4) := by
          field_simp [ha.ne', hb.ne']; ring
  have hba : (b - a) ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs (b - a)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [a, b, d, norm_sub_rev] using abs_norm_sub_norm_le y x) 2
  have hle : ‖(a⁻¹ ^ 3) • x - (b⁻¹ ^ 3) • y‖ ^ 2 ≤ ((2 / δ ^ 3) * d) ^ 2 := by
    rw [hsq]
    have h1 : (b - a) ^ 2 * (a ^ 2 + a * b + b ^ 2) / (a ^ 4 * b ^ 4) ≤
        d ^ 2 * (a ^ 2 + a * b + b ^ 2) / (a ^ 4 * b ^ 4) := by gcongr
    have h2 : d ^ 2 / (a ^ 3 * b ^ 3) + d ^ 2 * (a ^ 2 + a * b + b ^ 2) / (a ^ 4 * b ^ 4) =
        d ^ 2 * (1 / (a ^ 2 * b) + 1 / (a * b ^ 2)) ^ 2 := by
      field_simp [ha.ne', hb.ne']; ring
    have h3 : 1 / (a ^ 2 * b) + 1 / (a * b ^ 2) ≤ 2 / δ ^ 3 := by
      have ha2 : δ ^ 2 ≤ a ^ 2 := by nlinarith
      have hb2 : δ ^ 2 ≤ b ^ 2 := by nlinarith
      have ha2b : δ ^ 3 ≤ a ^ 2 * b := by nlinarith
      have hab2 : δ ^ 3 ≤ a * b ^ 2 := by nlinarith
      have hδ3 : 0 < δ ^ 3 := pow_pos hδ 3
      calc 1 / (a ^ 2 * b) + 1 / (a * b ^ 2)
          ≤ 1 / δ ^ 3 + 1 / δ ^ 3 := add_le_add
            (one_div_le_one_div_of_le hδ3 ha2b) (one_div_le_one_div_of_le hδ3 hab2)
        _ = 2 / δ ^ 3 := by ring
    calc d ^ 2 / (a ^ 3 * b ^ 3) + (b - a) ^ 2 * (a ^ 2 + a * b + b ^ 2) / (a ^ 4 * b ^ 4)
        ≤ d ^ 2 * (1 / (a ^ 2 * b) + 1 / (a * b ^ 2)) ^ 2 := by linarith [h1, h2]
      _ ≤ d ^ 2 * (2 / δ ^ 3) ^ 2 := by gcongr
      _ = ((2 / δ ^ 3) * d) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hle (mul_nonneg (by positivity) (norm_nonneg _))).2

lemma inv_norm_le_linear_add_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) {x y : E} (hx : δ ≤ ‖x‖) (hy : δ ≤ ‖y‖) :
    ‖y‖⁻¹ ≤ ‖x‖⁻¹ - ⟪(‖x‖⁻¹ ^ 3) • x, y - x⟫_ℝ + (1 / δ ^ 3) * ‖y - x‖ ^ 2 := by
  set a := ‖x‖
  set b := ‖y‖
  set d := ‖y - x‖
  have ha : 0 < a := lt_of_lt_of_le hδ hx
  have hb : 0 < b := lt_of_lt_of_le hδ hy
  have hid : 2 * ⟪x, y - x⟫_ℝ = b ^ 2 - a ^ 2 - d ^ 2 := by
    have hnorm := norm_sub_sq_real y x
    have hinner : ⟪y, x⟫_ℝ = ⟪x, x⟫_ℝ + ⟪y - x, x⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    rw [real_inner_self_eq_norm_sq] at hinner
    have : 2 * ⟪x, y - x⟫_ℝ = 2 * ⟪y - x, x⟫_ℝ := by rw [real_inner_comm]
    linarith [hnorm]
  have hexact : b⁻¹ - a⁻¹ + ⟪(a⁻¹ ^ 3) • x, y - x⟫_ℝ =
      (b - a) ^ 2 * (b + 2 * a) / (2 * a ^ 3 * b) - d ^ 2 / (2 * a ^ 3) := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    have : a⁻¹ ^ 3 * ⟪x, y - x⟫_ℝ = a⁻¹ ^ 3 * ((b ^ 2 - a ^ 2 - d ^ 2) / 2) := by
      rw [← hid]; ring
    rw [this]
    field_simp [ha.ne', hb.ne']; ring
  have hba : (b - a) ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs (b - a)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [a, b, d] using abs_norm_sub_norm_le y x) 2
  have hbound : b⁻¹ - a⁻¹ + ⟪(a⁻¹ ^ 3) • x, y - x⟫_ℝ ≤ d ^ 2 / (a ^ 2 * b) := by
    rw [hexact]
    have h1 : (b - a) ^ 2 * (b + 2 * a) / (2 * a ^ 3 * b) ≤
        d ^ 2 * (b + 2 * a) / (2 * a ^ 3 * b) := by gcongr
    have h2 : d ^ 2 * (b + 2 * a) / (2 * a ^ 3 * b) - d ^ 2 / (2 * a ^ 3) =
        d ^ 2 / (a ^ 2 * b) := by field_simp [ha.ne', hb.ne']; ring
    linarith
  have ha2 : δ ^ 2 ≤ a ^ 2 := by nlinarith
  have ha2b : 1 / (a ^ 2 * b) ≤ 1 / δ ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hδ 3) (by nlinarith)
  have h3 : d ^ 2 / (a ^ 2 * b) ≤ (1 / δ ^ 3) * d ^ 2 := by
    rw [div_eq_mul_inv, mul_comm (d ^ 2)]
    simpa [one_div] using mul_le_mul_of_nonneg_right ha2b (sq_nonneg d)
  linarith

lemma hasFDerivAt_inv_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖⁻¹)
      (InnerProductSpace.toDual ℝ E (-((‖x‖⁻¹ ^ 3) • x))) x := by
  have hr : HasFDerivAt (fun y : E ↦ ‖y‖ ^ (-1 : ℝ))
      (((-1 : ℝ) * ‖x‖ ^ ((-1 : ℝ) - 2)) • innerSL ℝ x) x :=
    TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hx
  have hfn : (fun y : E ↦ ‖y‖ ^ (-1 : ℝ)) = fun y : E ↦ ‖y‖⁻¹ := by
    ext y; exact Real.rpow_neg_one ‖y‖
  rw [hfn] at hr
  convert hr using 1
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_neg_left, inner_smul_left,
    starRingEnd_apply, star_trivial, innerSL_apply_apply, smul_eq_mul]
  have hpow : ‖x‖ ^ ((-1 : ℝ) - 2) = ‖x‖⁻¹ ^ 3 := by
    rw [show (-1 : ℝ) - 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
      Real.rpow_natCast, inv_pow]
  rw [hpow]
  ring

lemma contDiffAt_inv_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y : E ↦ ‖y‖⁻¹) x :=
  (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)

end InverseNormLipschitz

end Papers.arxiv_2505_04063
