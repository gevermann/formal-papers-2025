module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04905.ClassicalForecasting
public import Papers.arxiv_2511_04905.Defs
public import Papers.arxiv_2511_04905.FactorizedMSE
public import Papers.arxiv_2511_04905.OperatorFactorization
public import Papers.arxiv_2511_04905.SpectralTheory

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Factorized and Seasonally Cointegrated GM-Increment Forecasting

Formalizes Theorem 3.3 (`thm3_e_st.n_d`, L1530--1536) and Section 3.4 (`classical_extrap_coint`,
Theorems 3.6--3.8, L1669--1961) of Luz and Moklyachuk (`arXiv:2511.04905`), plus the compiling
Erratum 2 counterexample (`counterexample_cointegrated_alpha_scaling`) for the missing $\alpha^{-2}$
scaling factor in the printed cointegrated operator MSE (`poh A_co_e_st.n_d`, L1802--1804).
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Theorem 3.3 — Factorized Optimal Forecasting -/

section Theorem33
variable {r T q q' : ℕ}

private lemma ae_Ioc_of_Icc {P : ℝ → Prop}
    (h : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), P lam) :
    ∀ᵐ lam ∂volume.restrict (Set.uIoc (-Real.pi) Real.pi), P lam := by
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
  exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self h
private lemma tsum_const_smul_vec {m : ℕ} (c : ℂ) (v : ℕ → Fin m → ℂ) :
    (∑' k : ℕ, c • v k) = c • ∑' k : ℕ, v k := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hv : Summable v
    · exact hv.tsum_const_smul c
    · have hcv : ¬ Summable (fun k ↦ c • v k) := fun h ↦ hv <|
        (h.const_smul c⁻¹).congr fun _ ↦ by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [tsum_eq_zero_of_not_summable hcv, tsum_eq_zero_of_not_summable hv, smul_zero]
private lemma summable_norm_of_coord {m : ℕ} {v : ℕ → Fin m → ℂ}
    (hv : ∀ p : Fin m, Summable fun k ↦ ‖v k p‖) : Summable fun k ↦ ‖v k‖ :=
  (summable_sum fun p _ ↦ hv p).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun p ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p)
private lemma spectralMSE_congr_ae {d s μ : Fin r → ℕ} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {a : ℕ → Fin T → ℂ} {h₁ h₂ : ℝ → Fin T → ℂ}
    (hae : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), h₁ lam = h₂ lam) :
    spectralMSE d s μ f g a h₁ = spectralMSE d s μ f g a h₂ := by
  simp only [spectralMSE_def, spectralSesq_def]; congr 1
  exact congrArg₂ (· + ·) (congrArg _ <| intervalIntegral_congr_ae_Icc <| hae.mono fun _ h ↦ by
    rw [h]) (congrArg _ <| intervalIntegral_congr_ae_Icc <| hae.mono fun _ h ↦ by rw [h])
private lemma fourierSeriesVec_eq_antiCausal {m : ℕ} {v : ℕ → Fin m → ℂ}
    (hv : ∀ p, Summable fun k ↦ ‖v k p‖) (lam : ℝ) :
    fourierSeriesVec v lam = antiCausalVecSeries v lam := by
  have hs : ∀ p, Summable fun k : ℕ ↦ Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * v k p :=
    fun p ↦ Summable.of_norm <| (hv p).congr fun k ↦ by
      rw [norm_mul, show Complex.I * (lam : ℂ) * (k : ℂ) = Complex.I * (k : ℂ) * (lam : ℂ) by ring,
        norm_exp_I_nat, one_mul]
  ext p; rw [fourierSeriesVec_apply, antiCausalVecSeries_apply]
  have h1 : (∑' k : ℕ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) • v k) p =
      ∑' k : ℕ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * v k p := vec_tsum_entry hs p
  rw [h1]; exact tsum_congr fun _ ↦ by rw [mul_comm]; congr 2; ring
private lemma summable_gmFilteredCoeff_coord {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    (ha : ∀ p : Fin T, Summable fun j ↦ ‖a j p‖) (p : Fin T) :
    Summable fun m ↦ ‖gmFilteredCoeff d s μ a m p‖ := by
  refine (summable_sum (s := Finset.range (gmLagDegree d s μ + 1))
      (f := fun k m ↦ if k ≤ m then ‖(gmCoeff d s μ k : ℂ)‖ * ‖a (m - k) p‖ else 0) fun k _ ↦
        (summable_nat_add_iff k).mp <| ((ha p).mul_left ‖(gmCoeff d s μ k : ℂ)‖).congr fun _ ↦ by
          simp).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [gmFilteredCoeff_eq_sum_range, show (∑ l ∈ Finset.range (m + 1),
      (gmCoeff d s μ (m - l) : ℂ) * a l p) = ∑ k ∈ Finset.range (gmLagDegree d s μ + 1),
        if k ≤ m then (gmCoeff d s μ k : ℂ) * a (m - k) p else 0 by
      rw [← Finset.sum_range_reflect (fun k ↦ (gmCoeff d s μ (m - k) : ℂ) * a k p) (m + 1),
        ← Finset.sum_filter]
      exact (Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk; simp [Nat.sub_sub_self (show k ≤ m by omega)]).trans
        (Finset.sum_subset (fun _ hk ↦ by simp_all) fun _ hk hn ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hk hn
          rw [gmCoeff_eq_zero_of_gt d s μ (by omega)]; simp).symm]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp)
private lemma continuous_causalMatrixSeries {m n : ℕ} {c : ℕ → Matrix (Fin m) (Fin n) ℂ}
    (hc : IsSummableMatrixSeq c) (a : Fin m) (b : Fin n) :
    Continuous fun lam : ℝ ↦ causalMatrixSeries c lam a b := by
  rw [show (fun lam : ℝ ↦ causalMatrixSeries c lam a b) = fun lam : ℝ ↦ ∑' k : ℕ,
    Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) * c k a b from
    funext fun lam ↦ causalMatrixSeries_entry hc lam a b]
  exact continuous_tsum (fun _ ↦ by fun_prop) (hc.summable_entry_norm a b) fun k lam ↦ by
    rw [norm_mul, show -Complex.I * (lam : ℂ) * (k : ℂ) = ((-(lam * k) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
private lemma continuous_mul_conjTranspose {m : ℕ} {c : ℕ → Matrix (Fin T) (Fin m) ℂ}
    (hc : IsSummableMatrixSeq c) (a b : Fin T) :
    Continuous fun lam ↦ (causalMatrixSeries c lam * (causalMatrixSeries c lam)ᴴ) a b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact continuous_finsetSum _ fun k _ ↦ (continuous_causalMatrixSeries hc a k).mul
    (continuous_star.comp (continuous_causalMatrixSeries hc b k))
private lemma posDef_mul_conjTranspose_of_right_inv {M : Matrix (Fin T) (Fin q) ℂ}
    {N : Matrix (Fin q) (Fin T) ℂ} (h : M * N = 1) : (M * Mᴴ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_mul_conjTranspose_self M, fun v hv ↦ ?_⟩
  have hu : Mᴴ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    have := congrArg (Nᴴ *ᵥ ·) h0
    rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, h,
      Matrix.conjTranspose_one, Matrix.one_mulVec] at this
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, show star v ᵥ* M = star (Mᴴ *ᵥ v) by
    ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]]
  exact (Matrix.PosDef.one.dotProduct_mulVec_pos hu).trans_eq (by simp)
private lemma norm_sum_tsum_mul_le {m : ℕ} {f g : Fin m → ℕ → ℂ}
    (hs : ∀ u, Summable fun l ↦ ‖f u l‖ * ‖g u l‖) :
    ‖∑ u : Fin m, ∑' l : ℕ, f u l * g u l‖ ≤ ∑ u : Fin m, ∑' l : ℕ, ‖f u l‖ * ‖g u l‖ :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun u _ ↦ (norm_tsum_le_tsum_norm
    ((hs u).congr fun _ ↦ (norm_mul _ _).symm)).trans (le_of_eq (tsum_congr fun _ ↦ norm_mul _ _))
private lemma blockMulVec_blockMatMul_assoc_of_row_bd {m n p : ℕ}
    {A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ} {B : ℕ → ℕ → Matrix (Fin n) (Fin p) ℂ}
    {v : ℕ → Fin p → ℂ} {i : ℕ} (hrow : ∀ a u, Summable fun l ↦ ‖A i l a u‖)
    {C : Fin n → Fin p → ℝ} (hB : ∀ u b l k, ‖B l k u b‖ ≤ C u b)
    (hv : ∀ b, Summable fun k ↦ ‖v k b‖) :
    blockMulVec (blockMatMul A B) v i = blockMulVec A (blockMulVec B v) i := by
  have hsum : ∀ a u b, Summable fun lk : ℕ × ℕ ↦ ‖A i lk.1 a u‖ * ‖B lk.1 lk.2 u b‖ * ‖v lk.2 b‖ :=
    fun a u b ↦ (((hrow a u).mul_right (C u b)).mul_of_nonneg (hv b)
      (fun _ ↦ mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hB u b 0 0)))
      (fun _ ↦ norm_nonneg _)).of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨l, k⟩ ↦
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB u b l k) (norm_nonneg _))
          (norm_nonneg _)
  have hAB : ∀ k a u b, Summable fun l ↦ ‖A i l a u‖ * ‖B l k u b‖ := fun _ a u b ↦
    summable_norm_mul_right (hrow a u) fun l ↦ hB u b l _
  have hBv : ∀ l u b, Summable fun k ↦ ‖B l k u b‖ * ‖v k b‖ := fun l u b ↦
    summable_norm_mul_left (hv b) fun k ↦ hB u b l k
  have hLs : ∀ a b, Summable fun k ↦ ‖blockMatMul A B i k a b‖ * ‖v k b‖ := fun a b ↦
    (summable_sum fun u _ ↦ ((summable_prod_of_nonneg fun _ ↦ by dsimp; positivity).mp
      ((Equiv.prodComm ℕ ℕ).summable_iff.mpr (hsum a u b))).2).of_nonneg_of_le
        (fun _ ↦ by positivity) fun k ↦ by
      rw [blockMatMul_apply, matrix_tsum_mul_entry (hAB k) a b]
      refine (mul_le_mul_of_nonneg_right (norm_sum_tsum_mul_le fun u ↦ hAB k a u b)
        (norm_nonneg _)).trans ?_
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun _ _ ↦ by rw [← tsum_mul_right]; rfl
  have hRs : ∀ a u, Summable fun l ↦ ‖A i l a u‖ * ‖blockMulVec B v l u‖ := fun a u ↦
    (summable_sum fun b _ ↦ ((summable_prod_of_nonneg fun _ ↦ by positivity).mp
      (hsum a u b)).2).of_nonneg_of_le (fun _ ↦ by positivity) fun l ↦ by
      rw [blockMulVec_apply, vec_tsum_mulVec_entry (hBv l) u]
      refine (mul_le_mul_of_nonneg_left (norm_sum_tsum_mul_le fun b ↦ hBv l u b)
        (norm_nonneg _)).trans ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦ by
        rw [← tsum_mul_left]; exact le_of_eq (tsum_congr fun _ ↦ by dsimp; ring)
  ext a; rw [blockMulVec_apply, blockMulVec_apply, vec_tsum_mulVec_entry hLs a,
    vec_tsum_mulVec_entry hRs a]
  simp_rw [blockMatMul_apply, matrix_tsum_mul_entry (hAB _) a, blockMulVec_apply,
    vec_tsum_mulVec_entry (hBv _), Finset.sum_mul, Finset.mul_sum, ← tsum_mul_right,
    ← tsum_mul_left, ← mul_assoc]
  exact scalar_triple_sum_swap fun u b ↦ (hsum a u b).congr fun _ ↦ by simp
private lemma summable_blockMulVec_toeplitz {m n : ℕ} {A : ℤ → Matrix (Fin m) (Fin n) ℂ}
    {v : ℕ → Fin n → ℂ} (hA : ∀ a u, Summable fun d : ℤ ↦ ‖A d a u‖)
    (hv : ∀ b, Summable fun k ↦ ‖v k b‖) (a : Fin m) :
    Summable fun k ↦ ‖blockMulVec (fun i j ↦ A ((i : ℤ) - (j : ℤ))) v k a‖ := by
  have hprod : ∀ u, Summable fun jk : ℕ × ℕ ↦ ‖A ((jk.2 : ℤ) - (jk.1 : ℤ)) a u‖ * ‖v jk.1 u‖ :=
    fun u ↦ (summable_prod_of_nonneg fun _ ↦ by positivity).mpr ⟨fun j ↦
      (((Equiv.subRight (j : ℤ)).summable_iff.mpr (hA a u)).comp_injective
        Int.ofNat_injective).mul_right ‖v j u‖,
      ((hv u).mul_left (∑' d : ℤ, ‖A d a u‖)).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ by
        dsimp only; rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right ((((Equiv.subRight (j : ℤ)).summable_iff.mpr
          (hA a u)).comp_injective Int.ofNat_injective).tsum_le_tsum_of_inj
          (fun k ↦ (k : ℤ) - (j : ℤ)) (fun (x y : ℕ) h ↦ Int.ofNat.inj (sub_left_inj.mp h))
          (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hA a u)) (norm_nonneg _)⟩
  refine (summable_sum (s := Finset.univ) fun u _ ↦
    ((summable_prod_of_nonneg fun _ ↦ by dsimp; positivity).mp
      ((Equiv.prodComm ℕ ℕ).summable_iff.mpr (hprod u))).2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hs : ∀ a' u, Summable fun j : ℕ ↦ ‖A ((k : ℤ) - (j : ℤ)) a' u‖ * ‖v j u‖ := fun a' u ↦
    summable_norm_mul_left (hv u) fun _ ↦ Summable.le_tsum (hA a' u) _ fun _ _ ↦ norm_nonneg _
  rw [blockMulVec_apply, vec_tsum_mulVec_entry hs a]; exact norm_sum_tsum_mul_le fun u ↦ hs a u
private lemma summable_blockMulVec_conjLower {m n : ℕ} {c : ℕ → Matrix (Fin m) (Fin n) ℂ}
    {v : ℕ → Fin n → ℂ} (hc : IsSummableMatrixSeq c) (hv : ∀ b, Summable fun k ↦ ‖v k b‖)
    (a : Fin m) : Summable fun k ↦ ‖blockMulVec (blockConj (lowerBlockToeplitz c)) v k a‖ :=
  (summable_blockMulVec_toeplitz (A := fun d ↦ (causalNegCoeff c (-d)).map star)
    (fun x u ↦ ((Equiv.neg ℤ).summable_iff.mpr (summable_causalNegCoeff hc x u)).congr fun _ ↦ by
      simp [Matrix.map_apply]) hv a).congr fun k ↦ by
    rw [blockMulVec_apply, blockMulVec_apply]
    refine congrArg (‖· a‖) (tsum_congr fun j ↦ congrArg (· *ᵥ v j) ?_)
    rw [causalNegCoeff_apply, blockConj_apply, lowerBlockToeplitz_apply]
    by_cases hjk : j ≤ k <;> simp [hjk]
private lemma norm_conjLower_le {m n : ℕ} {c : ℕ → Matrix (Fin m) (Fin n) ℂ}
    (hc : IsSummableMatrixSeq c) (u : Fin m) (b : Fin n) (l k : ℕ) :
    ‖blockConj (lowerBlockToeplitz c) l k u b‖ ≤ ∑' j, ‖c j u b‖ := by
  by_cases h : k ≤ l
  · simpa only [blockConj_apply, lowerBlockToeplitz_apply, h, ↓reduceIte, Matrix.map_apply,
      norm_star] using Summable.le_tsum (hc.summable_entry_norm u b) (l - k) fun _ _ ↦ norm_nonneg _
  · simp [h, tsum_nonneg fun _ ↦ norm_nonneg _]
private lemma summable_row_transpose_lower {m n : ℕ} {c : ℕ → Matrix (Fin m) (Fin n) ℂ}
    (hc : IsSummableMatrixSeq c) (j : ℕ) (a : Fin n) (u : Fin m) :
    Summable fun l ↦ ‖blockTranspose (lowerBlockToeplitz c) j l a u‖ :=
  (summable_nat_add_iff j).mp <| (hc.summable_entry_norm u a).congr fun _ ↦ by simp
private lemma blockMulVec_fourierP_conjLower {d s : Fin r → ℕ} {μ : Fin r → ℤ}
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ} {ψ : ℕ → Matrix (Fin q) (Fin T) ℂ}
    {θ : ℕ → Matrix (Fin T) (Fin q) ℂ} (hψ : IsCanonicalFactorInv d s μ f g ψ)
    (hθ : IsSummableMatrixSeq θ) (hinv : IsLeftInverseFactor ψ θ) {v : ℕ → Fin q → ℂ}
    (hv : ∀ a, Summable fun k ↦ ‖v k a‖) (j : ℕ) :
    blockMulVec (fourierP d s μ f g) (blockMulVec (blockConj (lowerBlockToeplitz θ)) v) j =
      blockMulVec (blockTranspose (lowerBlockToeplitz ψ)) v j := by
  have hψ1 := (isCanonicalFactorInv_iff.mp hψ).1
  rw [show fourierP d s μ f g = blockMatMul (blockTranspose (lowerBlockToeplitz ψ))
      (blockConj (lowerBlockToeplitz ψ)) from
      funext fun _ ↦ funext fun _ ↦ fourierP_eq_blockMatMul_lowerBlockToeplitz hψ _ _,
    blockMulVec_blockMatMul_assoc_of_row_bd (summable_row_transpose_lower hψ1 j)
      (norm_conjLower_le hψ1) (summable_blockMulVec_conjLower hθ hv)]
  refine congrArg (blockMulVec (blockTranspose (lowerBlockToeplitz ψ)) · j) (funext fun l ↦ ?_)
  rw [← blockMulVec_lowerTri_mul (fun _ hm ↦ by simp [not_le.mpr hm]) fun m u b ↦
    summable_norm_mul_left (hv b) fun k ↦ norm_conjLower_le hθ u b m k]
  have hdelta : ∀ k, blockMatMul (blockConj (lowerBlockToeplitz ψ))
      (blockConj (lowerBlockToeplitz θ)) l k = if l = k then 1 else 0 := fun k ↦ by
    rw [show blockMatMul (blockConj (lowerBlockToeplitz ψ))
        (blockConj (lowerBlockToeplitz θ)) l k =
        (blockMatMul (lowerBlockToeplitz ψ) (lowerBlockToeplitz θ) l k).map star by
      rw [blockMatMul_apply, blockMatMul_apply,
        tsum_eq_sum (s := Finset.range (l + 1)) fun m hm ↦ by simp_all [Nat.not_le.mpr],
        tsum_eq_sum (s := Finset.range (l + 1)) fun m hm ↦ by simp_all [Nat.not_le.mpr]]
      ext x y; simp [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply],
      blockMatMul_lowerBlockToeplitz_eq_delta hψ1 hθ hinv l k]
    by_cases hlk : l = k <;> simp [hlk]
  rw [blockMulVec_apply, tsum_eq_single l fun k hk ↦ by
    change blockMatMul _ _ l k *ᵥ v k = 0; rw [hdelta]; simp [hk.symm]]
  change blockMatMul _ _ l l *ᵥ v l = v l; rw [hdelta]; simp

/-- Explicit factorized solution $\mathbf{c}_{\overline{\mu}} = \mathbf{P}_{\overline{\mu}}^{-1}
(D^{\overline{\mu}}\mathbf{a} - \mathbf{T}_{\overline{\mu}}\mathbf{a}_{\overline{\mu}})$. -/
noncomputable def factorizedOperatorSol (d s μ : Fin r → ℕ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (θ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (a : ℕ → Fin T → ℂ) (k : ℕ) : Fin T → ℂ :=
  let Q := blockMatMul (blockConj (lowerBlockToeplitz θ)) (blockTranspose (lowerBlockToeplitz θ))
  blockMulVec Q (gmCoeffTransform d s μ a) k -
    blockMulVec (blockMatMul Q (fourierT d s (fun j ↦ (μ j : ℤ)) f g)) (gmFilteredCoeff d s μ a) k
/-- Definitional unfolding of `factorizedOperatorSol`. -/
lemma factorizedOperatorSol_def (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (a : ℕ → Fin T → ℂ) (k : ℕ) :
    factorizedOperatorSol d s μ f g θ a k =
      let Q := blockMatMul (blockConj (lowerBlockToeplitz θ))
        (blockTranspose (lowerBlockToeplitz θ))
      blockMulVec Q (gmCoeffTransform d s μ a) k -
        blockMulVec (blockMatMul Q (fourierT d s (fun j ↦ (μ j : ℤ)) f g))
          (gmFilteredCoeff d s μ a) k := by rfl

section Theorem33Thms
variable {d s μ : Fin r → ℕ} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
variable {ψ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ : ℕ → Matrix (Fin T) (Fin q) ℂ}
variable {φ : ℕ → Matrix (Fin T) (Fin q') ℂ} {a : ℕ → Fin T → ℂ}
variable (hpos : IsPosGMOrders d s) (hμ : ∀ j : Fin r, 0 < μ j)
variable (hψ : IsCanonicalFactorInv d s (fun j ↦ (μ j : ℤ)) f g ψ)
variable (hφ : IsCanonicalFactorNoise g φ) (htwo : IsTwoSidedInverseFactor ψ θ)
variable (ha : IsAdmissibleForecastCoeff a)
variable (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))

include hpos hμ hψ hφ htwo in
/-- Canonical factorizations (`fakt1`, `fakt2`, `fakt3`) with two-sided inverse factors imply the
minimality condition, noise positive semidefiniteness, and weighted spectral integrability. -/
theorem minimalityCondition_of_canonicalFactor
    (hθ : IsCanonicalFactorCombined d s (fun j ↦ (μ j : ℤ)) f g θ) :
    MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g ∧
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef) ∧
    (∀ a b : Fin T, IntegrableOn (fun lam ↦ ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ)
      * f lam a b) (Set.Icc (-Real.pi) Real.pi) volume) ∧
    (∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume) := by
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
  have ⟨hθ1, hθ2⟩ := isCanonicalFactorCombined_iff.mp hθ
  have ⟨hψ1, hψ2⟩ := isCanonicalFactorInv_iff.mp hψ
  have ⟨hφ1, hφ2⟩ := isCanonicalFactorNoise_iff.mp hφ
  refine ⟨minimalityCondition_iff.mpr (minimalityConditionDensity_iff.mpr ⟨?_, ?_⟩),
    hφ2.mono fun _ h ↦ h.symm ▸ Matrix.posSemidef_self_mul_conjTranspose _, fun a b ↦ ?_,
    fun a b ↦ (continuous_mul_conjTranspose hφ1 a b).integrableOn_Icc.congr_fun_ae
      (hφ2.mono fun _ h ↦ (congrFun (congrFun h a) b).symm)⟩
  · filter_upwards [hθ2, gmBeta_ne_zero_ae d s, gmFreqChar_ne_zero_ae hpos hμ] with lam hfac hβ hχ
    have hw : 0 < gmSpectralWeight d s μz lam := gmSpectralWeight_def d s μz lam ▸
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr hχ)) (sq_pos_of_pos (norm_pos_iff.mpr hβ))
    rw [show combinedSpectralDensity d s f g lam = ((gmSpectralWeight d s μz lam)⁻¹ : ℝ) •
        (causalMatrixSeries θ lam * (causalMatrixSeries θ lam)ᴴ) by
      rw [← hfac, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hw.ne',
        Complex.ofReal_one, one_smul]]
    exact (posDef_mul_conjTranspose_of_right_inv
      ((isTwoSidedInverseFactor_iff.mp htwo).2 lam)).smul (inv_pos.mpr hw)
  · have hψc : Continuous fun lam ↦
        (((causalMatrixSeries ψ lam)ᴴ * causalMatrixSeries ψ lam).trace).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
        continuous_finsetSum _ fun k _ ↦ (continuous_star.comp
          (continuous_causalMatrixSeries hψ1 k i)).mul (continuous_causalMatrixSeries hψ1 k i)
    exact (hψc.intervalIntegrable (-Real.pi) Real.pi).congr_ae <| (ae_Ioc_of_Icc hψ2).mono fun _ h ↦
      by have htr := congrArg (fun M : Matrix (Fin T) (Fin T) ℂ ↦ M.trace.re) h
         rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at htr; exact htr.symm
  · refine ((continuous_mul_conjTranspose hθ1 a b).sub ((Complex.continuous_ofReal.comp
        ((continuous_gmFreqChar d s μz).norm.pow 2)).mul
          (continuous_mul_conjTranspose hφ1 a b))).integrableOn_Icc.congr_fun_ae ?_
    filter_upwards [hθ2, hφ2] with lam hfac hfg
    have hpt := congrFun (congrFun hfac a) b
    rw [combinedSpectralDensity_apply, smul_add, smul_smul, ← Complex.ofReal_mul,
      gmSpectralWeight_mul_norm_gmBeta_sq hpos, hfg, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at hpt
    exact (eq_sub_of_add_eq hpt).symm

include hψ hφ htwo ha hb in
/-- Under canonical factorizations, `factorizedOperatorSol` is $\ell^1$-summable and solves
`IsSpectralOperatorSolution`. -/
theorem isSpectralOperatorSolution_factorizedOperatorSol (hθ : IsSummableMatrixSeq θ) :
    (Summable fun k : ℕ ↦ ‖factorizedOperatorSol d s μ f g θ a k‖) ∧
    IsSpectralOperatorSolution d s μ f g a (factorizedOperatorSol d s μ f g θ a) := by
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
  let Q := blockMatMul (blockConj (lowerBlockToeplitz θ)) (blockTranspose (lowerBlockToeplitz θ))
  let b := gmCoeffTransform d s μ a; let aμ := gmFilteredCoeff d s μ a
  have hψ1 := (isCanonicalFactorInv_iff.mp hψ).1; have hφ1 := (isCanonicalFactorNoise_iff.mp hφ).1
  have ⟨htwo1, htwo2⟩ := isTwoSidedInverseFactor_iff.mp htwo
  have hb1 := summable_norm_coord_of_summable_norm (isAdmissibleForecastCoeff_iff.mp hb).1
  have haμ := summable_gmFilteredCoeff_coord (d := d) (s := s) (μ := μ)
    (summable_norm_coord_of_summable_norm (isAdmissibleForecastCoeff_iff.mp ha).1)
  have ⟨hz_sum, hbz, _⟩ := psi_conj_mul_g_conj_eq_zSeq_series hψ1 hφ1
  have hbdθ : ∀ u b' l k, ‖blockTranspose (lowerBlockToeplitz θ) l k u b'‖ ≤ ∑' n, ‖θ n b' u‖ := by
    intro u b' l k; by_cases h : l ≤ k
    · simpa only [blockTranspose_apply, Matrix.transpose_apply, lowerBlockToeplitz_apply, h,
        ↓reduceIte] using Summable.le_tsum (hθ.summable_entry_norm b' u) (k - l) fun _ _ ↦
          norm_nonneg _
    · simp [h, tsum_nonneg fun _ ↦ norm_nonneg _]
  have hc1_eq : blockMulVec Q b = blockMulVec (blockConj (lowerBlockToeplitz θ))
      (blockMulVec (blockTranspose (lowerBlockToeplitz θ)) b) := funext fun _ ↦
    blockMulVec_lowerTri_mul (fun _ hm ↦ by simp [not_le.mpr hm]) fun l a' u ↦
      summable_norm_mul_left (hb1 u) fun k ↦ hbdθ a' u l k
  have hc2_eq : blockMulVec (blockMatMul Q (fourierT d s μz f g)) aμ =
      blockMulVec (blockConj (lowerBlockToeplitz θ)) (blockMulVec (blockZ ψ φ) aμ) :=
    funext fun i ↦ blockMulVec_fourierPInv_fourierT hψ hθ hφ htwo1 haμ i
  have hr_sum : ∀ a', Summable fun k ↦
      ‖blockMulVec (blockTranspose (lowerBlockToeplitz θ)) b k a'‖ := fun a' ↦
    (summable_blockMulVec_toeplitz (A := fun d ↦ (causalNegCoeff θ d)ᵀ)
      (fun x u ↦ summable_causalNegCoeff hθ u x) hb1 a').congr fun k ↦ by
        rw [blockMulVec_apply, blockMulVec_apply]
        refine congrArg (‖· a'‖) (tsum_congr fun j ↦ congrArg (· *ᵥ b j) ?_)
        rw [causalNegCoeff_apply, blockTranspose_apply, lowerBlockToeplitz_apply]
        by_cases hkj : k ≤ j <;> simp [hkj, show (k : ℤ) - (j : ℤ) ≤ 0 ↔ k ≤ j by omega]
  have hZa_sum : ∀ a', Summable fun k ↦ ‖blockMulVec (blockZ ψ φ) aμ k a'‖ := fun a' ↦
    (summable_blockMulVec_toeplitz hz_sum haμ a').congr fun k ↦ by
      rw [blockMulVec_apply, blockMulVec_apply]
      exact congrArg (fun x : Fin q → ℂ ↦ ‖x a'‖) (tsum_congr fun j ↦ by rw [hbz k j])
  have hc1_sum := hc1_eq ▸ summable_blockMulVec_conjLower hθ hr_sum
  have hc2_sum := hc2_eq ▸ summable_blockMulVec_conjLower hθ hZa_sum
  refine ⟨summable_norm_of_coord fun p ↦ ((hc1_sum p).add (hc2_sum p)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _, isSpectralOperatorSolution_iff.mpr fun j ↦
    ?_⟩
  have hrowψ := summable_row_transpose_lower hψ1 j
  have hsP : ∀ {v : ℕ → Fin T → ℂ}, (∀ u, Summable fun k ↦ ‖v k u‖) →
      Summable fun k ↦ fourierP d s μz f g j k *ᵥ v k := fun hv ↦ Pi.summable.mpr fun a' ↦ by
    simpa only [Matrix.mulVec, dotProduct] using summable_sum (s := Finset.univ) fun u _ ↦
      Summable.of_norm <| (summable_norm_mul_left (hv u)
        (C := ∑ v, (∑' l, ‖blockTranspose (lowerBlockToeplitz ψ) j l a' v‖) * (∑' n, ‖ψ n v u‖))
        fun k ↦ by
          have hs : ∀ a'' v b', Summable fun l ↦ ‖blockTranspose (lowerBlockToeplitz ψ) j l a'' v‖ *
              ‖blockConj (lowerBlockToeplitz ψ) l k v b'‖ := fun a'' v b' ↦
            summable_norm_mul_right (hrowψ a'' v) fun l ↦ norm_conjLower_le hψ1 v b' l k
          rw [fourierP_eq_blockMatMul_lowerBlockToeplitz hψ j k, blockMatMul_apply,
            matrix_tsum_mul_entry hs a' u]
          exact (norm_sum_tsum_mul_le fun v ↦ hs a' v u).trans <| Finset.sum_le_sum fun v _ ↦ by
            rw [← tsum_mul_right]; exact (hs a' v u).tsum_le_tsum (fun l ↦ mul_le_mul_of_nonneg_left
              (norm_conjLower_le hψ1 v u l k) (norm_nonneg _)) ((hrowψ a' v).mul_right _)).congr
        fun _ ↦ (norm_mul _ _).symm
  rw [show ∑' k, fourierP d s μz f g j k *ᵥ factorizedOperatorSol d s μ f g θ a k =
      blockMulVec (fourierP d s μz f g) (blockMulVec Q b) j -
        blockMulVec (fourierP d s μz f g) (blockMulVec (blockMatMul Q (fourierT d s μz f g)) aμ) j
      by rw [blockMulVec_apply, blockMulVec_apply, ← (hsP hc1_sum).tsum_sub (hsP hc2_sum)]
         exact tsum_congr fun _ ↦ by rw [factorizedOperatorSol_def, Matrix.mulVec_sub],
    show blockMulVec (fourierP d s μz f g) (blockMulVec Q b) j = b j by
      rw [hc1_eq, blockMulVec_fourierP_conjLower hψ hθ htwo1 hr_sum j,
        ← blockMulVec_blockMatMul_assoc_of_row_bd hrowψ hbdθ hb1]
      have hdel : ∀ k, blockMatMul (blockTranspose (lowerBlockToeplitz ψ))
          (blockTranspose (lowerBlockToeplitz θ)) j k = if j = k then 1 else 0 := fun k ↦ by
        rw [show blockMatMul (blockTranspose (lowerBlockToeplitz ψ))
            (blockTranspose (lowerBlockToeplitz θ)) j k =
            (blockMatMul (lowerBlockToeplitz θ) (lowerBlockToeplitz ψ) k j)ᵀ by
          rw [blockMatMul_apply, blockMatMul_apply,
            tsum_eq_sum (s := Finset.range (k + 1)) fun m hm ↦ by simp_all [Nat.not_le.mpr],
            tsum_eq_sum (s := Finset.range (k + 1)) fun m hm ↦ by simp_all [Nat.not_le.mpr]]
          ext x y; simp [Matrix.sum_apply, Matrix.mul_apply, mul_comm],
          blockMatMul_lowerBlockToeplitz_eq_delta hθ hψ1 (isLeftInverseFactor_iff.mpr htwo2) k j]
        by_cases hjk : j = k <;> simp [hjk, eq_comm]
      rw [blockMulVec_apply, tsum_eq_single j fun k hk ↦ by rw [hdel]; simp [hk.symm], hdel]
      simp [b],
    show blockMulVec (fourierP d s μz f g) (blockMulVec (blockMatMul Q (fourierT d s μz f g)) aμ) j
        = ∑' m, fourierT d s μz f g j m *ᵥ aμ m by
      rw [hc2_eq, blockMulVec_fourierP_conjLower hψ hθ htwo1 hZa_sum j,
        ← blockMulVec_blockMatMul_assoc_of_row_bd hrowψ
          (C := fun u b' ↦ ∑' n : ℤ, ‖zSeq ψ φ n u b'‖) (fun u b' l k ↦ by
            rw [hbz]; exact Summable.le_tsum (hz_sum u b') _ fun _ _ ↦ norm_nonneg _) haμ,
        blockMulVec_apply]
      exact tsum_congr fun m ↦ by rw [fourierT_eq_blockMatMul_lowerBlockToeplitz_blockZ hψ hφ j m]]
private lemma intervalIntegrable_quad_ae {M : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {u v : ℝ → Fin T → ℂ} {F : ℝ → ℂ} (hM : ∀ i j, Continuous fun lam ↦ M lam i j)
    (hu : ∀ i, Continuous fun lam ↦ u lam i) (hv : ∀ i, Continuous fun lam ↦ v lam i)
    (hae : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      F lam = u lam ⬝ᵥ (M lam *ᵥ star (v lam))) : IntervalIntegrable F volume (-Real.pi) Real.pi :=
  ((by simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
       exact continuous_finsetSum _ fun i _ ↦ (hu i).mul <| continuous_finsetSum _ fun j _ ↦
         (hM i j).mul (continuous_star.comp (hv j)) :
      Continuous fun lam ↦ u lam ⬝ᵥ (M lam *ᵥ star (v lam))).intervalIntegrable _ _).congr_ae <|
    (ae_Ioc_of_Icc hae).mono fun _ h ↦ h.symm

section Theorem33All
include hpos hμ hψ hφ htwo ha hb

/-- A.e. equivalence of `optSpectralChar` at `factorizedOperatorSol` with
`factorizedSpectralChar`. -/
theorem optSpectralChar_factorizedOperatorSol_ae_eq (hθ : IsSummableMatrixSeq θ) :
    ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      optSpectralChar d s μ f g a (factorizedOperatorSol d s μ f g θ a) lam =
        factorizedSpectralChar d s μ ψ θ φ a lam := by
  have ⟨hc_sum, _⟩ := isSpectralOperatorSolution_factorizedOperatorSol hψ hφ htwo ha hb hθ
  have ha1 := summable_norm_coord_of_summable_norm (isAdmissibleForecastCoeff_iff.mp ha).1
  have hb1 := summable_norm_coord_of_summable_norm (isAdmissibleForecastCoeff_iff.mp hb).1
  have haμ := summable_gmFilteredCoeff_coord (d := d) (s := s) (μ := μ) ha1
  have hw := (gmFreqChar_ne_zero_ae hpos hμ).and (gmBeta_ne_zero_ae d s)
  filter_upwards [factorizedSpectralChar_eq_classical hψ hθ hφ htwo ha hb hw, hw] with lam hfac hβ
  rw [← hfac, optSpectralChar_def, classicalSpectralChar_def, gmRatio_eq_div hpos μ hβ.2,
    fourierSeriesVec_eq_antiCausal hb1 lam, fourierSeriesVec_eq_antiCausal haμ lam,
    fourierSeriesVec_eq_antiCausal (summable_norm_coord_of_summable_norm hc_sum) lam,
    Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]; rfl

/-- Exact equality of `spectralMSE` at `factorizedSpectralChar` with `factorizedMSE`. -/
theorem spectralMSE_factorizedSpectralChar_eq_factorizedMSE
    (hθ : IsCanonicalFactorCombined d s (fun j ↦ (μ j : ℤ)) f g θ) :
    spectralMSE d s μ f g a (factorizedSpectralChar d s μ ψ θ φ a) =
      factorizedMSE d s μ ψ θ φ a := by
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
  have ⟨hθ1, hθ2⟩ := isCanonicalFactorCombined_iff.mp hθ
  have hψ1 := (isCanonicalFactorInv_iff.mp hψ).1
  have ⟨hφ1, hφ2⟩ := isCanonicalFactorNoise_iff.mp hφ
  have htwo1 := (isTwoSidedInverseFactor_iff.mp htwo).1
  have ⟨hc_sum, _⟩ := isSpectralOperatorSolution_factorizedOperatorSol hψ hφ htwo ha hb hθ1
  have ha1 := summable_norm_coord_of_summable_norm (isAdmissibleForecastCoeff_iff.mp ha).1
  have hb1 := summable_norm_coord_of_summable_norm (isAdmissibleForecastCoeff_iff.mp hb).1
  have haμ := summable_gmFilteredCoeff_coord (d := d) (s := s) (μ := μ) ha1
  have hw := (gmFreqChar_ne_zero_ae hpos hμ).and (gmBeta_ne_zero_ae d s)
  let ht := factorizedResidualSpectralChar d s μ ψ θ φ a
  let A := antiCausalVecSeries a; let Aμ := antiCausalVecSeries (gmFilteredCoeff d s μ a)
  let c := factorizedOperatorSol d s μ f g θ a
  let w : ℝ → Fin T → ℂ := fun lam ↦ ((causalMatrixSeries ψ lam)ᵀ * (causalMatrixSeries ψ lam).map
    star) *ᵥ ((causalMatrixSeries φ lam * (causalMatrixSeries φ lam)ᴴ)ᵀ *ᵥ
      fourierSeriesVec (gmFilteredCoeff d s μ a) lam + fourierSeriesVec c lam)
  have hcont_ac : ∀ {v : ℕ → Fin T → ℂ}, (∀ p, Summable fun k ↦ ‖v k p‖) →
      ∀ p, Continuous fun lam ↦ antiCausalVecSeries v lam p := fun {v} hv p ↦ by
    rw [show (fun lam ↦ antiCausalVecSeries v lam p) = fun lam ↦ fourierSeriesVec v lam p from
      funext fun lam ↦ congrFun (fourierSeriesVec_eq_antiCausal hv lam).symm p]
    exact (continuous_apply p).comp (continuous_fourierSeriesVec (summable_norm_of_coord hv))
  have hw_cont : ∀ i, Continuous fun lam ↦ w lam i := fun i ↦ by
    simp only [w, Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.transpose_apply, Matrix.mul_apply,
      Matrix.map_apply]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_finsetSum _ fun k _ ↦
      (continuous_causalMatrixSeries hψ1 k i).mul (continuous_star.comp
        (continuous_causalMatrixSeries hψ1 k j))).mul <| (continuous_finsetSum _ fun k _ ↦
      (continuous_mul_conjTranspose hφ1 k j).mul ((continuous_apply k).comp
        (continuous_fourierSeriesVec (summable_norm_of_coord haμ)))).add
        ((continuous_apply j).comp (continuous_fourierSeriesVec hc_sum))
  let u_f : ℝ → Fin T → ℂ := fun lam ↦ gmRatio d s μ lam • fourierSeriesVec
    (gmCoeffTransform d s μ a) lam - factorizedSpectralChar d s μ ψ θ φ a lam
  let u_g : ℝ → Fin T → ℂ := fun lam ↦ gmBeta d s lam • u_f lam - fourierSeriesVec a lam
  have huf_ae : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), u_f lam = ht lam :=
    (gmBeta_ne_zero_ae d s).mono fun lam hβ ↦ by
      dsimp only [u_f, ht]; rw [gmRatio_eq_div hpos μ hβ, fourierSeriesVec_eq_antiCausal hb1 lam,
        factorizedSpectralChar_eq_sub_residual hθ1 htwo hb1 lam, sub_sub_cancel]
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hht_ae : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ht lam = (gmFreqChar d s μz lam / gmBeta d s lam) • w lam := by
    filter_upwards [huf_ae, optSpectralChar_factorizedOperatorSol_ae_eq hpos hμ hψ hφ htwo ha hb
      hθ1, isCanonicalFactorInv_transpose hψ, hφ2, hw] with lam huf hopt hψt hfg ⟨hχ, hβ⟩
    rw [← huf]; dsimp only [u_f]
    rw [← hopt, optSpectralChar_def, sub_sub_cancel, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_add, show star (gmBeta d s lam) / star (gmFreqChar d s μz lam) =
        (gmFreqChar d s μz lam / gmBeta d s lam) *
          ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.ofReal_div, hsq, hsq, div_mul_div_comm, div_eq_div_iff (star_ne_zero.mpr hχ)
          (mul_ne_zero hβ (mul_ne_zero hχ (star_ne_zero.mpr hχ)))]; ring,
      mul_smul, ← Matrix.smul_mulVec, hψt, hfg]
  have hscale : ∀ (lam : ℝ) (M : Matrix (Fin T) (Fin T) ℂ),
      ((gmFreqChar d s μz lam / gmBeta d s lam) • w lam) ⬝ᵥ
        (M *ᵥ star ((gmFreqChar d s μz lam / gmBeta d s lam) • w lam)) =
      w lam ⬝ᵥ (((gmSpectralWeight d s μz lam : ℂ) • M) *ᵥ star (w lam)) := fun lam M ↦ by
    rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_comm (star _), show (gmFreqChar d s μz lam / gmBeta d s lam) *
        star (gmFreqChar d s μz lam / gmBeta d s lam) = (gmSpectralWeight d s μz lam : ℂ) by
        rw [← hsq, norm_div, div_pow, gmSpectralWeight_def],
      ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec]
  have hcφ := continuous_mul_conjTranspose hφ1; have hcθ := continuous_mul_conjTranspose hθ1
  have huf_int := intervalIntegrable_quad_ae (F := fun lam ↦ u_f lam ⬝ᵥ (f lam *ᵥ star (u_f lam)))
    (fun i j ↦ (hcθ i j).sub ((Complex.continuous_ofReal.comp
      ((continuous_gmFreqChar d s μz).norm.pow 2)).mul (hcφ i j))) hw_cont hw_cont <| by
    filter_upwards [huf_ae, hht_ae, hθ2, hφ2] with lam huf hht hfac hfg
    rw [combinedSpectralDensity_apply, smul_add, smul_smul, ← Complex.ofReal_mul,
      gmSpectralWeight_mul_norm_gmBeta_sq hpos, hfg] at hfac
    rw [huf, hht, hscale, eq_sub_of_add_eq hfac]; rfl
  have hug_int := intervalIntegrable_quad_ae (F := fun lam ↦ u_g lam ⬝ᵥ (g lam *ᵥ star (u_g lam)))
    hcφ (fun i ↦ ((continuous_gmFreqChar d s μz).mul (hw_cont i)).sub (hcont_ac ha1 i))
    (fun i ↦ ((continuous_gmFreqChar d s μz).mul (hw_cont i)).sub (hcont_ac ha1 i)) <| by
    filter_upwards [huf_ae, hht_ae, hφ2, hw] with lam huf hht hfg ⟨_, hβ⟩
    rw [show u_g lam = gmFreqChar d s μz lam • w lam - A lam by dsimp only [u_g, A]; rw [huf, hht,
      fourierSeriesVec_eq_antiCausal ha1 lam, smul_smul, mul_div_cancel₀ _ hβ], hfg]; rfl
  have hI1 := intervalIntegrable_quad_ae (F := fun lam ↦ A lam ⬝ᵥ (g lam *ᵥ star (A lam)))
    hcφ (hcont_ac ha1) (hcont_ac ha1) (hφ2.mono fun _ hfg ↦ by rw [hfg])
  have hI2 := intervalIntegrable_quad_ae (F := fun lam ↦ ht lam ⬝ᵥ
      (combinedSpectralDensity d s f g lam *ᵥ star (ht lam))) hcθ hw_cont hw_cont <|
    (hht_ae.and hθ2).mono fun _ ⟨hht, hfac⟩ ↦ by rw [hht, hscale, hfac]
  have hI3 := intervalIntegrable_quad_ae (F := fun lam ↦ (gmBeta d s lam / gmFreqChar d s μz lam) *
      (ht lam ⬝ᵥ (g lam *ᵥ star (Aμ lam)))) hcφ hw_cont (hcont_ac haμ) <|
    (hht_ae.and (hφ2.and hw)).mono fun lam ⟨hht, hfg, hχ, hβ⟩ ↦ by
      have hχ' : gmFreqChar d s μz lam ≠ 0 := hχ
      rw [hht, ← smul_eq_mul, ← smul_dotProduct, smul_smul, show (gmBeta d s lam /
        gmFreqChar d s μz lam) * (gmFreqChar d s μz lam / gmBeta d s lam) = 1 by
          field_simp [hχ', hβ], one_smul, hfg]
  have hI4 := intervalIntegrable_quad_ae (F := fun lam ↦ (starRingEnd ℂ (gmBeta d s lam) /
      starRingEnd ℂ (gmFreqChar d s μz lam)) * (Aμ lam ⬝ᵥ (g lam *ᵥ star (ht lam))))
    hcφ (hcont_ac haμ) hw_cont <| (hht_ae.and (hφ2.and hw)).mono fun lam ⟨hht, hfg, hχ, hβ⟩ ↦ by
      have hχ' : gmFreqChar d s μz lam ≠ 0 := hχ
      rw [hht, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc,
        (show (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) *
          star (gmFreqChar d s μz lam / gmBeta d s lam) = 1 by
            rw [RCLike.star_def, map_div₀]
            field_simp [(map_ne_zero _).mpr hχ', (map_ne_zero _).mpr hβ]), one_mul, hfg]
  have hsesq : spectralSesq f u_f u_f + spectralSesq g u_g u_g =
      factorizedMSEIntegral d s μ f g ψ θ φ a := by
    have hq : ∀ (M : Matrix (Fin T) (Fin T) ℂ) (u : Fin T → ℂ),
        (∑ i, ∑ j, star (u j) * M i j * u i) = u ⬝ᵥ (M *ᵥ star u) := fun M u ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [spectralSesq_def, spectralSesq_def, factorizedMSEIntegral_def,
      show (2 * Real.pi : ℂ)⁻¹ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ by push_cast; rfl]; simp_rw [hq]
    rw [← mul_add, ← intervalIntegral.integral_add huf_int hug_int, ← mul_add, ← mul_sub, ← mul_sub,
      ← intervalIntegral.integral_add hI1 hI2, ← intervalIntegral.integral_sub (hI1.add hI2) hI3,
      ← intervalIntegral.integral_sub ((hI1.add hI2).sub hI3) hI4]
    congr 1; refine intervalIntegral_congr_ae_Icc ?_
    filter_upwards [huf_ae, hw] with lam huf ⟨hχ, _⟩
    have hχ' : gmFreqChar d s μz lam ≠ 0 := hχ
    have hAμ_eq : Aμ lam = star (gmFreqChar d s μz lam) • A lam := by
      dsimp only [Aμ, A]; rw [← fourierSeriesVec_eq_antiCausal haμ lam,
        ← fourierSeriesVec_eq_antiCausal ha1 lam,
        fourierSeriesVec_gmFilteredCoeff d s μ (isAdmissibleForecastCoeff_iff.mp ha).1 lam]
    rw [huf, show u_g lam = gmBeta d s lam • ht lam - A lam by
        dsimp only [u_g, A]; rw [huf, fourierSeriesVec_eq_antiCausal ha1 lam],
      hAμ_eq, combinedSpectralDensity_apply]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, star_sub,
      star_smul, star_star, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc (gmBeta d s lam / _), div_mul_cancel₀ _ hχ',
      ← mul_assoc ((starRingEnd ℂ) (gmBeta d s lam) / _), RCLike.star_def,
      div_mul_cancel₀ _ ((map_ne_zero _).mpr hχ'), ← RCLike.star_def]
    linear_combination (ht lam ⬝ᵥ (g lam *ᵥ star (ht lam))) * (hsq (gmBeta d s lam)).symm
  rw [spectralMSE_def, hsesq, factorizedMSE_eq_integral hθ hψ1 hφ htwo1 ha hb hw, Complex.ofReal_re]

/-- **Theorem 3.3 (`thm3_e_st.n_d`, L1530--1536)**: under canonical factorizations `fakt1`,
`fakt2`, `fakt3`, the minimality condition holds, the optimal spectral characteristic agrees a.e.
with `factorizedSpectralChar`, and the optimal MSE equals the repaired `factorizedMSE`. -/
theorem thm_factorizedForecast
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hθ : IsCanonicalFactorCombined d s (fun j ↦ (μ j : ℤ)) f g θ) :
    let c := factorizedOperatorSol d s μ f g θ a
    MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g ∧ IsSpectralOperatorSolution d s μ f g a c ∧
    (∀ c' : ℕ → Fin T → ℂ, Summable (fun k ↦ ‖c' k‖) →
      IsSpectralOperatorSolution d s μ f g a c' → c' = c) ∧
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      optSpectralChar d s μ f g a c lam = factorizedSpectralChar d s μ ψ θ φ a lam) ∧
    spectralMSE d s μ f g a (optSpectralChar d s μ f g a c) = factorizedMSE d s μ ψ θ φ a ∧
    spectralMSE d s μ f g a (factorizedSpectralChar d s μ ψ θ φ a) =
      factorizedMSE d s μ ψ θ φ a := by
  intro c; have hθ1 := (isCanonicalFactorCombined_iff.mp hθ).1
  have ⟨hmin, hg_psd, hf_int, hg_int⟩ :=
    minimalityCondition_of_canonicalFactor hpos hμ hψ hφ htwo hθ
  have ⟨hc_sum, hsol⟩ := isSpectralOperatorSolution_factorizedOperatorSol hψ hφ htwo ha hb hθ1
  have ⟨_, huniq, _⟩ :=
    thm_classicalForecast_inf hpos hμ hf_psd hg_psd hf_int hg_int hmin ha hc_sum hsol
  have hae := optSpectralChar_factorizedOperatorSol_ae_eq hpos hμ hψ hφ htwo ha hb hθ1
  have hmse_fac := spectralMSE_factorizedSpectralChar_eq_factorizedMSE hpos hμ hψ hφ htwo ha hb hθ
  exact ⟨hmin, hsol, huniq, hae, (spectralMSE_congr_ae hae).trans hmse_fac, hmse_fac⟩
end Theorem33All
end Theorem33Thms
end Theorem33

/-! ### Section 2: Cointegrated Noise Spectral Density and Block Operator Reductions -/

section CointegratedReduction
variable {r T : ℕ} (d s : Fin r → ℕ) (μ : Fin r → ℤ) (α : ℝ)
variable (f p : ℝ → Matrix (Fin T) (Fin T) ℂ)
/-- Uncorrelated noise spectral density $g^{\alpha}(\lambda) = |\beta^{(d)}|^{-2}(p - \alpha^2 f)$
for seasonally cointegrated sequences $\vec{\zeta} = \alpha\vec{\xi} + \vec{\eta}$. -/
noncomputable def cointNoiseDensity (lam : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ • (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam)
/-- Definitional unfolding of `cointNoiseDensity`. -/
lemma cointNoiseDensity_def : cointNoiseDensity d s α f p = fun lam ↦
    ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ • (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) := by rfl
/-- Pointwise evaluation of `cointNoiseDensity`. -/
@[simp] lemma cointNoiseDensity_apply (lam : ℝ) : cointNoiseDensity d s α f p lam =
    ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ • (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) := by rfl
/-- Pointwise identity $\alpha^2 f + |\beta^{(d)}|^2 g^\alpha = p$ when $\beta^{(d)} \neq 0$. -/
theorem combinedSpectralDensity_cointNoiseDensity {lam : ℝ} (hβ : gmBeta d s lam ≠ 0) :
    combinedSpectralDensity d s (fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω)
      (cointNoiseDensity d s α f p) lam = p lam := by
  rw [combinedSpectralDensity_apply, cointNoiseDensity_apply, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ))),
    one_smul, add_sub_cancel]
/-- A.e. spectral-density reduction on $[-\pi, \pi]$. -/
theorem combinedSpectralDensity_cointNoiseDensity_ae :
    ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      combinedSpectralDensity d s (fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω)
        (cointNoiseDensity d s α f p) lam = p lam :=
  (gmBeta_ne_zero_ae d s).mono fun _ hβ ↦ combinedSpectralDensity_cointNoiseDensity d s α f p hβ
/-- Equivalence of `MinimalityCondition` on $(\alpha^2 f, g^\alpha)$ with
`MinimalityConditionDensity` (`umova111_e_st.n_d`) on $p$. -/
theorem minimalityCondition_coint_iff :
    MinimalityCondition d s μ (fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω) (cointNoiseDensity d s α f p) ↔
      MinimalityConditionDensity d s μ p := by
  have hae := combinedSpectralDensity_cointNoiseDensity_ae d s α f p
  rw [minimalityCondition_iff, minimalityConditionDensity_iff, minimalityConditionDensity_iff]
  exact and_congr ⟨fun h ↦ (h.and hae).mono fun _ ⟨hp, he⟩ ↦ he ▸ hp,
    fun h ↦ (h.and hae).mono fun _ ⟨hp, he⟩ ↦ he.symm ▸ hp⟩
    (intervalIntegrable_congr_ae ((ae_Ioc_of_Icc hae).mono fun _ h ↦ by dsimp only; rw [h]))
/-- Operator reduction $\mathbf{P}_{\overline{\mu}}(\alpha^2 f, g^\alpha) =
\mathbf{P}_{\overline{\mu}}^{\alpha}(p)$. -/
theorem fourierP_coint_eq (k j : ℕ) :
    fourierP d s μ (fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω) (cointNoiseDensity d s α f p) k j =
      fourierPAlpha d s μ p k j := by
  ext a b; rw [fourierP_def, fourierPAlpha_def, matrixFourierCoeff_apply, matrixFourierCoeff_apply]
  exact congrArg _ (intervalIntegral_congr_ae_Icc <|
    (combinedSpectralDensity_cointNoiseDensity_ae d s α f p).mono fun _ h ↦ by rw [h])
/-- Operator reduction $\mathbf{T}_{\overline{\mu}}(\alpha^2 f, g^\alpha) =
\mathbf{T}_{\overline{\mu}}^{\alpha}(f, p)$. -/
theorem fourierT_coint_eq (k j : ℕ) :
    fourierT d s μ (fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω) (cointNoiseDensity d s α f p) k j =
      fourierTAlpha d s μ α f p k j := by
  ext a b; rw [fourierT_def, fourierTAlpha_def, matrixFourierCoeff_apply, matrixFourierCoeff_apply]
  refine congrArg _ (intervalIntegral_congr_ae_Icc <| (gmBeta_ne_zero_ae d s).mono fun lam hβ ↦ ?_)
  rw [combinedSpectralDensity_cointNoiseDensity d s α f p hβ, cointNoiseDensity_apply,
    Matrix.smul_mul, Matrix.transpose_smul, smul_smul,
    show ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) *
      ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ = (((‖gmFreqChar d s μ lam‖ ^ 2)⁻¹ : ℝ) : ℂ) by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_mul_inv, mul_right_comm,
        mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)), one_mul]]
/-- Operator reduction $\mathbf{Q}(\alpha^2 f, g^\alpha) = \alpha^2\,\mathbf{Q}^{\alpha}(f, p)$. -/
theorem fourierQ_coint_eq (k j : ℕ) :
    fourierQ d s (fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω) (cointNoiseDensity d s α f p) k j =
      ((α ^ 2 : ℝ) : ℂ) • fourierQAlpha d s α f p k j := by
  ext a b; rw [fourierQ_def, fourierQAlpha_def, Matrix.smul_apply, matrixFourierCoeff_apply,
    matrixFourierCoeff_apply, smul_eq_mul, mul_left_comm]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_ae_Icc <| (gmBeta_ne_zero_ae d s).mono fun lam hβ ↦ ?_
  rw [combinedSpectralDensity_cointNoiseDensity d s α f p hβ, cointNoiseDensity_apply,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Complex.ofReal_inv]; ring
end CointegratedReduction

/-! ### Section 3: Theorems 3.6, 3.7, and 3.8 — Seasonally Cointegrated Forecasting -/

section CointegratedTheorems
variable {r T q q' : ℕ}

/-- Scalar rescaling of `gmCoeffTransform`. -/
theorem gmCoeffTransform_smul (d s μ : Fin r → ℕ) (c : ℂ) (a : ℕ → Fin T → ℂ) (k : ℕ) :
    gmCoeffTransform d s μ (fun j ↦ c • a j) k = c • gmCoeffTransform d s μ a k := by
  ext p; rw [gmCoeffTransform_def, Pi.smul_apply, smul_eq_mul, gmCoeffTransform_def,
    ← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Scalar rescaling of `gmFilteredCoeff`. -/
theorem gmFilteredCoeff_smul (d s μ : Fin r → ℕ) (c : ℂ) (a : ℕ → Fin T → ℂ) (m : ℕ) :
    gmFilteredCoeff d s μ (fun j ↦ c • a j) m = c • gmFilteredCoeff d s μ a m := by
  ext p; rw [gmFilteredCoeff_def, Pi.smul_apply, smul_eq_mul, gmFilteredCoeff_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Scalar rescaling of `fourierSeriesVec`. -/
theorem fourierSeriesVec_smul (c : ℂ) (v : ℕ → Fin T → ℂ) (lam : ℝ) :
    fourierSeriesVec (fun k ↦ c • v k) lam = c • fourierSeriesVec v lam := by
  ext p; rw [fourierSeriesVec_apply, Pi.smul_apply, smul_eq_mul, fourierSeriesVec_apply,
    ← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Scalar rescaling preserves `IsAdmissibleForecastCoeff`. -/
theorem isAdmissibleForecastCoeff_smul (c : ℂ) {a : ℕ → Fin T → ℂ}
    (ha : IsAdmissibleForecastCoeff a) : IsAdmissibleForecastCoeff (fun k ↦ c • a k) :=
  isAdmissibleForecastCoeff_iff.mpr
    ⟨((isAdmissibleForecastCoeff_iff.mp ha).1.mul_left ‖c‖).congr fun _ ↦ (norm_smul c _).symm,
      ((isAdmissibleForecastCoeff_iff.mp ha).2.mul_left (‖c‖ ^ 2)).congr fun _ ↦ by
        rw [norm_smul, mul_pow]; ring⟩

/-- Hilbert-space rescaling $A\vec{\xi} = (\alpha^{-1} A)(\alpha \vec{\xi})$ ($\alpha \neq 0$). -/
theorem forecastFunctional_coint_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : ℝ} (hα : α ≠ 0) (a : ℕ → Fin T → ℂ) (ξ : ℤ → Fin T → H) :
    forecastFunctional a ξ =
      forecastFunctional (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • a k) (fun m p ↦ (α : ℂ) • ξ m p) := by
  rw [forecastFunctional_def, forecastFunctional_def]
  exact tsum_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Pi.smul_apply, smul_eq_mul, smul_smul, Complex.ofReal_inv, mul_comm (α : ℂ)⁻¹, mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα), mul_one]
/-- Finite-horizon rescaling $A_N\vec{\xi} = (\alpha^{-1} A_N)(\alpha \vec{\xi})$. -/
theorem forecastFunctionalFin_coint_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : ℝ} (hα : α ≠ 0) (N : ℕ) (a : ℕ → Fin T → ℂ) (ξ : ℤ → Fin T → H) :
    forecastFunctionalFin N a ξ =
      forecastFunctionalFin N (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • a k) (fun m p ↦ (α : ℂ) • ξ m p) := by
  rw [forecastFunctionalFin_def, forecastFunctionalFin_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Pi.smul_apply, smul_eq_mul, smul_smul, Complex.ofReal_inv, mul_comm (α : ℂ)⁻¹, mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα), mul_one]

section CointDefs
variable (d s μ : Fin r → ℕ) (N : ℕ) (α : ℝ) (f p : ℝ → Matrix (Fin T) (Fin T) ℂ)
variable (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (θ : ℕ → Matrix (Fin T) (Fin q) ℂ)
variable (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a c : ℕ → Fin T → ℂ)

/-- Cointegrated linear operator equation $D^{\overline{\mu}}\mathbf{a} -
\mathbf{T}_{\overline{\mu}}^{\alpha}\mathbf{a}_{\overline{\mu}} =
\mathbf{P}_{\overline{\mu}}^{\alpha}\mathbf{c}^{\alpha}$. -/
def IsCointOperatorSolution : Prop :=
  ∀ j : ℕ, gmCoeffTransform d s μ a j -
      ∑' m : ℕ, fourierTAlpha d s (fun i ↦ (μ i : ℤ)) α f p j m *ᵥ gmFilteredCoeff d s μ a m =
    ∑' k : ℕ, fourierPAlpha d s (fun i ↦ (μ i : ℤ)) p j k *ᵥ c k
/-- Optimal spectral characteristic $\vec{h}_{\overline{\mu}}^{\alpha}(\lambda)$ of Theorem 3.6
with exact $\alpha^{-1}$ scaling (recovering `spectr A_co_e_st.n_d` verbatim at $\alpha = 1$). -/
noncomputable def cointSpectralChar (lam : ℝ) : Fin T → ℂ :=
  ((α⁻¹ : ℝ) : ℂ) • (gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
    (star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) * gmBeta d s lam)⁻¹ •
      (((p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) * (p lam)⁻¹)ᵀ *ᵥ
        fourierSeriesVec (gmFilteredCoeff d s μ a) lam) -
    (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
      ((p lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam))
/-- Definitional unfolding of `cointSpectralChar`. -/
lemma cointSpectralChar_def (lam : ℝ) : cointSpectralChar d s μ α f p a c lam = ((α⁻¹ : ℝ) : ℂ) •
    (gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
      (star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) * gmBeta d s lam)⁻¹ •
        (((p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) * (p lam)⁻¹)ᵀ *ᵥ
          fourierSeriesVec (gmFilteredCoeff d s μ a) lam) -
      (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
        ((p lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam)) := by rfl
/-- At $\alpha = 1$, `cointSpectralChar` coincides verbatim with `spectr A_co_e_st.n_d` (L1741). -/
theorem cointSpectralChar_one (lam : ℝ) : cointSpectralChar d s μ 1 f p a c lam =
    gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
      (star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) * gmBeta d s lam)⁻¹ •
        (((p lam - f lam) * (p lam)⁻¹)ᵀ *ᵥ fourierSeriesVec (gmFilteredCoeff d s μ a) lam) -
      (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
        ((p lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam) := by simp [cointSpectralChar_def]
/-- A.e. identification of `cointSpectralChar` with `optSpectralChar` on the rescaled problem. -/
theorem cointSpectralChar_ae_eq_optSpectralChar :
    ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      cointSpectralChar d s μ α f p a c lam =
        optSpectralChar d s μ (fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω) (cointNoiseDensity d s α f p)
          (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • a k) (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • c k) lam := by
  filter_upwards [gmBeta_ne_zero_ae d s] with lam hβ
  rw [cointSpectralChar_def, optSpectralChar_def,
    combinedSpectralDensity_cointNoiseDensity d s α f p hβ, cointNoiseDensity_apply,
    show gmCoeffTransform d s μ (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • a k) =
      fun j ↦ ((α⁻¹ : ℝ) : ℂ) • gmCoeffTransform d s μ a j from
      funext fun j ↦ gmCoeffTransform_smul d s μ _ a j,
    show gmFilteredCoeff d s μ (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • a k) =
      fun j ↦ ((α⁻¹ : ℝ) : ℂ) • gmFilteredCoeff d s μ a j from
      funext fun j ↦ gmFilteredCoeff_smul d s μ _ a j,
    fourierSeriesVec_smul, fourierSeriesVec_smul, fourierSeriesVec_smul, Matrix.smul_mul,
    Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add,
    smul_smul, smul_smul, smul_smul, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul,
    sub_add_eq_sub_sub]
  have hsc : (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) *
      (((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹) =
      (star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) * gmBeta d s lam)⁻¹ := by
    rw [show ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) = gmBeta d s lam * star (gmBeta d s lam) by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
      div_eq_mul_inv, mul_inv, mul_inv]
    linear_combination (star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam))⁻¹ * (gmBeta d s lam)⁻¹ *
      (mul_inv_cancel₀ (star_ne_zero.mpr hβ))
  congr 1; · congr 1; · rw [mul_comm]
             · congr 1; rw [hsc, mul_comm]
  · rw [smul_smul, mul_comm]

/-- Spectral-domain MSE for cointegrated forecasting of $A\vec{\xi}$ from $\vec{\zeta}$. -/
noncomputable def cointSpectralMSE (h : ℝ → Fin T → ℂ) : ℝ :=
  spectralMSE d s μ (fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω) (cointNoiseDensity d s α f p)
    (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • a k) h
/-- Definitional unfolding of `cointSpectralMSE`. -/
lemma cointSpectralMSE_def (h : ℝ → Fin T → ℂ) : cointSpectralMSE d s μ α f p a h =
    spectralMSE d s μ (fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω) (cointNoiseDensity d s α f p)
      (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • a k) h := by rfl
/-- Exact operator-form MSE $\alpha^{-2}\mathrm{Re}\langle D^{\overline{\mu}}\mathbf{a} -
\mathbf{T}_{\overline{\mu}}^{\alpha}\mathbf{a}_{\overline{\mu}}, \mathbf{c}^{\alpha}\rangle +
\mathrm{Re}\langle \mathbf{Q}^{\alpha}\mathbf{a}, \mathbf{a}\rangle$ of Theorem 3.6. -/
noncomputable def cointMSEOperatorForm : ℝ :=
  (α ^ 2)⁻¹ * (∑' j : ℕ, (gmCoeffTransform d s μ a j - ∑' m : ℕ, fourierTAlpha d s
      (fun i ↦ (μ i : ℤ)) α f p j m *ᵥ gmFilteredCoeff d s μ a m) ⬝ᵥ star (c j)).re +
    (∑' j : ℕ, (∑' k : ℕ, fourierQAlpha d s α f p j k *ᵥ a k) ⬝ᵥ star (a j)).re
/-- Definitional unfolding of `cointMSEOperatorForm`. -/
lemma cointMSEOperatorForm_def : cointMSEOperatorForm d s μ α f p a c =
    (α ^ 2)⁻¹ * (∑' j : ℕ, (gmCoeffTransform d s μ a j - ∑' m : ℕ, fourierTAlpha d s
      (fun i ↦ (μ i : ℤ)) α f p j m *ᵥ gmFilteredCoeff d s μ a m) ⬝ᵥ star (c j)).re +
      (∑' j : ℕ, (∑' k : ℕ, fourierQAlpha d s α f p j k *ᵥ a k) ⬝ᵥ star (a j)).re := by rfl
/-- At $\alpha = 1$, `cointMSEOperatorForm` recovers `poh A_co_e_st.n_d` (L1802) verbatim. -/
theorem cointMSEOperatorForm_one : cointMSEOperatorForm d s μ 1 f p a c =
    (∑' j : ℕ, (gmCoeffTransform d s μ a j - ∑' m : ℕ, fourierTAlpha d s (fun i ↦ (μ i : ℤ))
        1 f p j m *ᵥ gmFilteredCoeff d s μ a m) ⬝ᵥ star (c j) +
      ∑' j : ℕ, (∑' k : ℕ, fourierQAlpha d s 1 f p j k *ᵥ a k) ⬝ᵥ star (a j)).re := by
  rw [cointMSEOperatorForm_def, one_pow, inv_one, one_mul, Complex.add_re]
/-- Finite-horizon cointegrated spectral characteristic of Theorem 3.7. -/
noncomputable def cointSpectralCharFin (lam : ℝ) : Fin T → ℂ :=
  cointSpectralChar d s μ α f p (truncCoeff N a) c lam
/-- Definitional unfolding of `cointSpectralCharFin`. -/
lemma cointSpectralCharFin_def : cointSpectralCharFin d s μ N α f p a c =
    cointSpectralChar d s μ α f p (truncCoeff N a) c := by rfl
/-- Finite-horizon cointegrated operator MSE of Theorem 3.7 (`poh A_N_co_e_st.n_d`). -/
noncomputable def cointMSEOperatorFormFin : ℝ :=
  (α ^ 2)⁻¹ * (∑' j : ℕ, (gmCoeffTransformFin d s μ N a j - ∑ m ∈ Finset.range
      (N + gmLagDegree d s μ + 1), fourierTAlpha d s (fun i ↦ (μ i : ℤ)) α f p j m *ᵥ
      gmFilteredCoeffFin d s μ N a m) ⬝ᵥ star (c j)).re + (∑ j ∈ Finset.range (N + 1),
      (∑ k ∈ Finset.range (N + 1), fourierQAlpha d s α f p j k *ᵥ a k) ⬝ᵥ star (a j)).re
/-- Definitional unfolding of `cointMSEOperatorFormFin`. -/
lemma cointMSEOperatorFormFin_def : cointMSEOperatorFormFin d s μ N α f p a c =
    (α ^ 2)⁻¹ * (∑' j : ℕ, (gmCoeffTransformFin d s μ N a j - ∑ m ∈ Finset.range
      (N + gmLagDegree d s μ + 1), fourierTAlpha d s (fun i ↦ (μ i : ℤ)) α f p j m *ᵥ
      gmFilteredCoeffFin d s μ N a m) ⬝ᵥ star (c j)).re + (∑ j ∈ Finset.range (N + 1),
      (∑ k ∈ Finset.range (N + 1), fourierQAlpha d s α f p j k *ᵥ a k) ⬝ᵥ star (a j)).re := by rfl
/-- At $\alpha = 1$, `cointMSEOperatorFormFin` recovers `poh A_N_co_e_st.n_d` (L1901) verbatim. -/
theorem cointMSEOperatorFormFin_one : cointMSEOperatorFormFin d s μ N 1 f p a c =
    (∑' j : ℕ, (gmCoeffTransformFin d s μ N a j - ∑ m ∈ Finset.range (N + gmLagDegree d s μ + 1),
        fourierTAlpha d s (fun i ↦ (μ i : ℤ)) 1 f p j m *ᵥ gmFilteredCoeffFin d s μ N a m) ⬝ᵥ
        star (c j) + ∑ j ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.range (N + 1), fourierQAlpha d s 1 f p j k *ᵥ a k) ⬝ᵥ star (a j)).re := by
  rw [cointMSEOperatorFormFin_def, one_pow, inv_one, one_mul, Complex.add_re]
/-- Cointegrated forward canonical factorization (`fakt1_coi`, L1921--1924). -/
def IsCointCanonicalFactorCombined (μz : Fin r → ℤ) : Prop :=
  IsSummableMatrixSeq θ ∧ ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (gmSpectralWeight d s μz lam : ℂ) • p lam =
      causalMatrixSeries θ lam * (causalMatrixSeries θ lam)ᴴ
/-- Cointegrated inverse canonical factorization (`fakt2_coi`, L1925--1929). -/
def IsCointCanonicalFactorInv (μz : Fin r → ℤ) : Prop :=
  IsSummableMatrixSeq ψ ∧ ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2 : ℝ) : ℂ) • (p lam)⁻¹ =
      (causalMatrixSeries ψ lam)ᴴ * causalMatrixSeries ψ lam
/-- Cointegrated noise canonical factorization (`fakt3_coi`, L1930--1932). -/
def IsCointCanonicalFactorNoise : Prop := IsCanonicalFactorNoise (cointNoiseDensity d s α f p) φ
/-- Factorized cointegrated spectral characteristic of Theorem 3.8. -/
noncomputable def cointFactorizedSpectralChar (lam : ℝ) : Fin T → ℂ :=
  ((α⁻¹ : ℝ) : ℂ) • factorizedSpectralChar d s μ ψ θ φ a lam
/-- Definitional unfolding of `cointFactorizedSpectralChar`. -/
lemma cointFactorizedSpectralChar_def (lam : ℝ) : cointFactorizedSpectralChar d s μ α ψ θ φ a lam =
    ((α⁻¹ : ℝ) : ℂ) • factorizedSpectralChar d s μ ψ θ φ a lam := by rfl
/-- At $\alpha = 1$, `cointFactorizedSpectralChar` recovers `factorizedSpectralChar`. -/
@[simp] theorem cointFactorizedSpectralChar_one : cointFactorizedSpectralChar d s μ 1 ψ θ φ a =
    factorizedSpectralChar d s μ ψ θ φ a := by ext lam p; simp [cointFactorizedSpectralChar_def]
/-- Repaired factorized cointegrated MSE $\alpha^{-2}\Delta_{\mathrm{fac}}$ of Theorem 3.8. -/
noncomputable def cointFactorizedMSE : ℝ := (α ^ 2)⁻¹ * factorizedMSE d s μ ψ θ φ a
/-- Definitional unfolding of `cointFactorizedMSE`. -/
lemma cointFactorizedMSE_def : cointFactorizedMSE d s μ α ψ θ φ a =
    (α ^ 2)⁻¹ * factorizedMSE d s μ ψ θ φ a := by rfl
/-- At $\alpha = 1$, `cointFactorizedMSE` recovers `factorizedMSE`. -/
@[simp] theorem cointFactorizedMSE_one : cointFactorizedMSE d s μ 1 ψ θ φ a =
    factorizedMSE d s μ ψ θ φ a := by simp [cointFactorizedMSE_def]
end CointDefs

section CointIffs
variable {d s μ : Fin r → ℕ} {μz : Fin r → ℤ} {α : ℝ} {f p : ℝ → Matrix (Fin T) (Fin T) ℂ}
variable {ψ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ : ℕ → Matrix (Fin T) (Fin q) ℂ}
variable {φ : ℕ → Matrix (Fin T) (Fin q') ℂ} {a c : ℕ → Fin T → ℂ}

/-- Unfolding characterization of `IsCointOperatorSolution`. -/
@[simp] lemma isCointOperatorSolution_iff : IsCointOperatorSolution d s μ α f p a c ↔
    ∀ j : ℕ, gmCoeffTransform d s μ a j -
        ∑' m : ℕ, fourierTAlpha d s (fun i ↦ (μ i : ℤ)) α f p j m *ᵥ gmFilteredCoeff d s μ a m =
      ∑' k : ℕ, fourierPAlpha d s (fun i ↦ (μ i : ℤ)) p j k *ᵥ c k := by rfl
/-- Rescaling equivalence between `IsSpectralOperatorSolution` and `IsCointOperatorSolution`. -/
theorem isSpectralOperatorSolution_coint_iff (hα : α ≠ 0) :
    IsSpectralOperatorSolution d s μ (fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω)
        (cointNoiseDensity d s α f p) (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • a k)
        (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • c k) ↔ IsCointOperatorSolution d s μ α f p a c := by
  rw [isSpectralOperatorSolution_iff, isCointOperatorSolution_iff]
  refine forall_congr' fun j ↦ ?_
  simp_rw [fourierP_coint_eq, fourierT_coint_eq, gmCoeffTransform_smul, gmFilteredCoeff_smul,
    Matrix.mulVec_smul, tsum_const_smul_vec, ← smul_sub]
  exact ⟨fun h ↦ smul_right_injective _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hα)) h,
    fun h ↦ congrArg (((α⁻¹ : ℝ) : ℂ) • ·) h⟩
/-- Unfolding characterization of `IsCointCanonicalFactorCombined`. -/
@[simp] lemma isCointCanonicalFactorCombined_iff : IsCointCanonicalFactorCombined d s p θ μz ↔
    IsSummableMatrixSeq θ ∧ ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (gmSpectralWeight d s μz lam : ℂ) • p lam =
        causalMatrixSeries θ lam * (causalMatrixSeries θ lam)ᴴ := by rfl
/-- Unfolding characterization of `IsCointCanonicalFactorInv`. -/
@[simp] lemma isCointCanonicalFactorInv_iff : IsCointCanonicalFactorInv d s p ψ μz ↔
    IsSummableMatrixSeq ψ ∧ ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2 : ℝ) : ℂ) • (p lam)⁻¹ =
        (causalMatrixSeries ψ lam)ᴴ * causalMatrixSeries ψ lam := by rfl
/-- Unfolding characterization of `IsCointCanonicalFactorNoise`. -/
@[simp] lemma isCointCanonicalFactorNoise_iff : IsCointCanonicalFactorNoise d s α f p φ ↔
    IsCanonicalFactorNoise (cointNoiseDensity d s α f p) φ := by rfl
end CointIffs

section CointMainThms
variable {d s μ : Fin r → ℕ} {α : ℝ} {f p : ℝ → Matrix (Fin T) (Fin T) ℂ}
variable {ψ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ : ℕ → Matrix (Fin T) (Fin q) ℂ}
variable {φ : ℕ → Matrix (Fin T) (Fin q') ℂ} {a c : ℕ → Fin T → ℂ}

private lemma factorizedSpectralChar_smul (c : ℂ) (lam : ℝ) :
    factorizedSpectralChar d s μ ψ θ φ (fun k ↦ c • a k) lam =
      c • factorizedSpectralChar d s μ ψ θ φ a lam := by
  have hsc : ∀ {m : ℕ} (v : ℕ → Fin m → ℂ),
      strictCausalVecSeries (fun k ↦ c • v k) lam = c • strictCausalVecSeries v lam := fun v ↦ by
    rw [strictCausalVecSeries_apply, strictCausalVecSeries_apply, ← tsum_const_smul_vec]
    exact tsum_congr fun _ ↦ by rw [smul_comm]
  rw [factorizedSpectralChar_def, factorizedSpectralChar_def,
    show cMu1Coeff θ d s μ (fun k ↦ c • a k) = fun m ↦ c • cMu1Coeff θ d s μ a m from funext fun _ ↦
      by simp only [cMu1Coeff_def, gmCoeffTransform_smul, Matrix.mulVec_smul, tsum_const_smul_vec],
    show cMuGCoeff ψ φ d s μ (fun k ↦ c • a k) = fun m ↦ c • cMuGCoeff ψ φ d s μ a m from funext
      fun _ ↦ by simp only [cMuGCoeff_def, gmFilteredCoeff_smul, Matrix.mulVec_smul,
        tsum_const_smul_vec], hsc, hsc, ← smul_sub, Matrix.mulVec_smul, smul_comm]

private lemma factorizedMSE_smul (c : ℝ) :
    factorizedMSE d s μ ψ θ φ (fun k ↦ (c : ℂ) • a k) = c ^ 2 * factorizedMSE d s μ ψ θ φ a := by
  have hL2 : ∀ {m : ℕ} (v : ℕ → Fin m → ℂ),
      seqL2NormSq (fun k ↦ (c : ℂ) • v k) = c ^ 2 * seqL2NormSq v := fun v ↦ by
    rw [seqL2NormSq_def, seqL2NormSq_def, ← tsum_mul_left]; refine tsum_congr fun _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
  have hL21 : ∀ {m : ℕ} (v : ℕ → Fin m → ℂ),
      seqL2NormSqOne (fun k ↦ (c : ℂ) • v k) = c ^ 2 * seqL2NormSqOne v := fun v ↦ by
    simpa only [seqL2NormSqOne_def, seqL2NormSq_def] using hL2 (fun k ↦ v (k + 1))
  have hInn : ∀ {m : ℕ} (u v : ℕ → Fin m → ℂ), (seqInner (fun k ↦ (c : ℂ) • u k)
      (fun k ↦ (c : ℂ) • v k)).re = c ^ 2 * (seqInner u v).re := fun u v ↦ by
    rw [show seqInner (fun k ↦ (c : ℂ) • u k) (fun k ↦ (c : ℂ) • v k) =
        ((c ^ 2 : ℝ) : ℂ) * seqInner u v by
      rw [seqInner_def, seqInner_def, ← tsum_mul_left]; refine tsum_congr fun _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal,
          Complex.ofReal_pow]; ring, Complex.re_ofReal_mul]
  have hBM : ∀ {m n} (A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ) (x : ℕ → Fin n → ℂ),
      blockMulVec A (fun k ↦ (c : ℂ) • x k) = fun k ↦ (c : ℂ) • blockMulVec A x k := fun _ _ ↦
    funext fun _ ↦ by simp only [blockMulVec_apply, Matrix.mulVec_smul, tsum_const_smul_vec]
  rw [factorizedMSE_def, factorizedMSE_def, hBM,
    show phiTildeCoeff φ (fun k ↦ (c : ℂ) • a k) = fun m ↦ (c : ℂ) • phiTildeCoeff φ a m from
      funext fun _ ↦ by simp only [phiTildeCoeff_def, Matrix.mulVec_smul, tsum_const_smul_vec],
    show rMuCoeff θ d s μ (fun k ↦ (c : ℂ) • a k) = fun m ↦ (c : ℂ) • rMuCoeff θ d s μ a m from
      funext fun _ ↦ by simp only [rMuCoeff_def, gmCoeffTransform_smul, Matrix.mulVec_smul,
        tsum_const_smul_vec],
    show cMuGCoeff ψ φ d s μ (fun k ↦ (c : ℂ) • a k) = fun m ↦ (c : ℂ) • cMuGCoeff ψ φ d s μ a m
      from funext fun _ ↦ by simp only [cMuGCoeff_def, gmFilteredCoeff_smul, Matrix.mulVec_smul,
        tsum_const_smul_vec],
    show gmFilteredCoeff d s μ (fun k ↦ (c : ℂ) • a k) = fun m ↦ (c : ℂ) • gmFilteredCoeff d s μ a m
      from funext fun m ↦ gmFilteredCoeff_smul d s μ _ a m, hBM, hL2, hL21, hL2, hL21, hInn]; ring

variable (hpos : IsPosGMOrders d s) (hμ : ∀ j : Fin r, 0 < μ j)
variable (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
variable (hα : α ≠ 0) (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
  (cointNoiseDensity d s α f p lam).PosSemidef)
variable (hf_int : ∀ i j : Fin T, IntegrableOn (fun lam ↦
  ((gmSpectralWeight d s (fun l ↦ (μ l : ℤ)) lam : ℝ) : ℂ) * f lam i j)
  (Set.Icc (-Real.pi) Real.pi) volume)
variable (hg_int : ∀ i j : Fin T, IntegrableOn (fun lam ↦ cointNoiseDensity d s α f p lam i j)
  (Set.Icc (-Real.pi) Real.pi) volume)
variable (hmin : MinimalityConditionDensity d s (fun j ↦ (μ j : ℤ)) p)

include hpos hμ hf_psd hα hg_psd hf_int hg_int hmin in
/-- **Theorem 3.6 (`thm4_e_st.n_d`, L1811--1822)**: optimal linear forecast of $A\vec{\xi}$ from
past observations of a seasonally cointegrated sequence $\vec{\zeta}$ ($\alpha \neq 0$). -/
theorem thm_cointForecast_inf (ha : IsAdmissibleForecastCoeff a)
    (hc : Summable fun k : ℕ ↦ ‖c k‖) (hsol : IsCointOperatorSolution d s μ α f p a c) :
    (∀ (k : ℤ), k ≤ -1 → ∀ l : Fin T, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (((p lam)ᵀ *ᵥ (gmRatio d s μ lam • fourierSeriesVec (fun j ↦ ((α⁻¹ : ℝ) : ℂ) •
                gmCoeffTransform d s μ a j) lam - cointSpectralChar d s μ α f p a c lam) -
          star (gmBeta d s lam) • ((cointNoiseDensity d s α f p lam)ᵀ *ᵥ
            fourierSeriesVec (fun j ↦ ((α⁻¹ : ℝ) : ℂ) • a j) lam)) l) *
          (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) / star (gmBeta d s lam)) *
          Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) = 0) ∧
    (∀ c' : ℕ → Fin T → ℂ, Summable (fun k ↦ ‖c' k‖) →
      IsCointOperatorSolution d s μ α f p a c' → c' = c) ∧
    cointSpectralMSE d s μ α f p a (cointSpectralChar d s μ α f p a c) =
      cointMSEOperatorForm d s μ α f p a c ∧
    (∀ (h : ℝ → Fin T → ℂ) (S : Finset (ℤ × Fin T)) (γ : ℤ × Fin T → ℂ), (∀ kp ∈ S, kp.1 ≤ -1) →
      (∀ lam, cointSpectralChar d s μ α f p a c lam - h lam = ∑ kp ∈ S,
        (γ kp * Complex.exp (Complex.I * (kp.1 : ℂ) * (lam : ℂ)) * gmRatio d s μ lam) •
          Pi.single kp.2 1) →
      cointMSEOperatorForm d s μ α f p a c ≤ cointSpectralMSE d s μ α f p a h) := by
  let fα : ℝ → Matrix (Fin T) (Fin T) ℂ := fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω
  let gα := cointNoiseDensity d s α f p; let aα : ℕ → Fin T → ℂ := fun k ↦ ((α⁻¹ : ℝ) : ℂ) • a k
  let cα : ℕ → Fin T → ℂ := fun k ↦ ((α⁻¹ : ℝ) : ℂ) • c k
  have hfα_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (fα lam).PosSemidef :=
    hf_psd.mono fun _ h ↦ by dsimp only [fα]; rw [Complex.coe_smul]; exact h.smul (sq_nonneg α)
  have hfα_int : ∀ i j : Fin T, IntegrableOn (fun lam ↦ ((gmSpectralWeight d s
      (fun l ↦ (μ l : ℤ)) lam : ℝ) : ℂ) * fα lam i j) (Set.Icc (-Real.pi) Real.pi) volume :=
    fun i j ↦ ((hf_int i j).const_mul ((α ^ 2 : ℝ) : ℂ)).congr (Eventually.of_forall fun _ ↦ by
      simp only [fα, Matrix.smul_apply, smul_eq_mul]; ring)
  have hmin' := (minimalityCondition_coint_iff d s (fun j ↦ (μ j : ℤ)) α f p).mpr hmin
  have haα := isAdmissibleForecastCoeff_smul (((α⁻¹ : ℝ) : ℂ)) ha
  have hcα : Summable fun k ↦ ‖cα k‖ :=
    (hc.mul_left ‖((α⁻¹ : ℝ) : ℂ)‖).congr fun _ ↦ (norm_smul _ _).symm
  have ⟨horth, huniq, hmse⟩ := thm_classicalForecast_inf hpos hμ hfα_psd hg_psd hfα_int hg_int
    hmin' haα hcα ((isSpectralOperatorSolution_coint_iff hα).mpr hsol)
  have hae_h := cointSpectralChar_ae_eq_optSpectralChar d s μ α f p a c
  have hop_eq : (∑' j : ℕ, (gmCoeffTransform d s μ aα j -
        ∑' m : ℕ, fourierT d s (fun i ↦ (μ i : ℤ)) fα gα j m *ᵥ gmFilteredCoeff d s μ aα m) ⬝ᵥ
        star (cα j) + ∑' j : ℕ, (∑' k : ℕ, fourierQ d s fα gα j k *ᵥ aα k) ⬝ᵥ star (aα j)).re =
      cointMSEOperatorForm d s μ α f p a c := by
    have hsc1 : ((α⁻¹ : ℝ) : ℂ) * star ((α⁻¹ : ℝ) : ℂ) = (((α ^ 2)⁻¹ : ℝ) : ℂ) := by simp [sq]
    rw [show ∑' j : ℕ, (gmCoeffTransform d s μ aα j -
          ∑' m : ℕ, fourierT d s (fun i ↦ (μ i : ℤ)) fα gα j m *ᵥ gmFilteredCoeff d s μ aα m) ⬝ᵥ
          star (cα j) = (((α ^ 2)⁻¹ : ℝ) : ℂ) * ∑' j : ℕ, (gmCoeffTransform d s μ a j -
          ∑' m : ℕ, fourierTAlpha d s (fun i ↦ (μ i : ℤ)) α f p j m *ᵥ gmFilteredCoeff d s μ a m)
          ⬝ᵥ star (c j) by
        rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; dsimp only [fα, gα, aα, cα]
        simp_rw [fourierT_coint_eq, gmCoeffTransform_smul, gmFilteredCoeff_smul, Matrix.mulVec_smul,
          tsum_const_smul_vec, ← smul_sub]
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, mul_comm _ (star _), ← hsc1]; ring,
      show ∑' j : ℕ, (∑' k : ℕ, fourierQ d s fα gα j k *ᵥ aα k) ⬝ᵥ star (aα j) =
        ∑' j : ℕ, (∑' k : ℕ, fourierQAlpha d s α f p j k *ᵥ a k) ⬝ᵥ star (a j) from
        tsum_congr fun j ↦ by
          dsimp only [fα, gα, aα]; simp_rw [fourierQ_coint_eq, Matrix.smul_mulVec,
            Matrix.mulVec_smul, smul_smul, tsum_const_smul_vec]
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            mul_assoc ((α ^ 2 : ℝ) : ℂ), hsc1, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (pow_ne_zero 2 hα), Complex.ofReal_one, one_mul],
      Complex.add_re, Complex.re_ofReal_mul, cointMSEOperatorForm_def]
  refine ⟨fun k hk l ↦ ?_, fun c' hc' hsolc' ↦ ?_,
    (spectralMSE_congr_ae hae_h).trans (hmse.trans hop_eq), fun h S γ hS hδ ↦ ?_⟩
  · rw [← horth k hk l]; refine congrArg _ (intervalIntegral_congr_ae_Icc ?_)
    filter_upwards [combinedSpectralDensity_cointNoiseDensity_ae d s α f p, hae_h] with lam hp hch
    rw [hp, hch, show gmCoeffTransform d s μ aα = fun j ↦ ((α⁻¹ : ℝ) : ℂ) • gmCoeffTransform d s μ a
      j from funext fun j ↦ gmCoeffTransform_smul d s μ _ a j]
  · have heq := huniq (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • c' k)
      ((hc'.mul_left ‖((α⁻¹ : ℝ) : ℂ)‖).congr fun _ ↦ (norm_smul _ _).symm)
      ((isSpectralOperatorSolution_coint_iff hα).mpr hsolc')
    exact funext fun k ↦ smul_right_injective _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hα))
      (congrFun heq k)
  · let h' : ℝ → Fin T → ℂ := fun lam ↦
      optSpectralChar d s μ fα gα aα cα lam - (cointSpectralChar d s μ α f p a c lam - h lam)
    have hEq : spectralMSE d s μ fα gα aα h' = cointSpectralMSE d s μ α f p a h :=
      spectralMSE_congr_ae (hae_h.mono fun _ hch ↦ by dsimp only [h']; rw [← hch, sub_sub_cancel])
    rw [← hEq, ← hop_eq, ← hmse]
    exact (optSpectralChar_minimizes_spectralMSE hpos hμ hfα_psd hg_psd hfα_int hg_int hmin'
      (isAdmissibleForecastCoeff_iff.mp haα).1 hcα (h := h') hS fun lam ↦ by
        change optSpectralChar d s μ fα gα aα cα lam - (optSpectralChar d s μ fα gα aα cα lam - _)
          = _; rw [sub_sub_cancel]; exact hδ lam).2

include hpos hμ hf_psd hf_int hmin in
/-- **$\alpha = 1$ specialization of Theorem 3.6** (`spectr A_co_e_st.n_d`, `poh A_co_e_st.n_d`). -/
theorem cor_cointForecast_inf_one (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (cointNoiseDensity d s 1 f p lam).PosSemidef)
    (hg_int : ∀ i j : Fin T, IntegrableOn (fun lam ↦ cointNoiseDensity d s 1 f p lam i j)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (ha : IsAdmissibleForecastCoeff a) (hc : Summable fun k : ℕ ↦ ‖c k‖)
    (hsol : IsCointOperatorSolution d s μ 1 f p a c) :
    (∀ lam, cointSpectralChar d s μ 1 f p a c lam =
      gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
        (star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) * gmBeta d s lam)⁻¹ •
          (((p lam - f lam) * (p lam)⁻¹)ᵀ *ᵥ fourierSeriesVec (gmFilteredCoeff d s μ a) lam) -
        (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
          ((p lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam)) ∧
    cointSpectralMSE d s μ 1 f p a (cointSpectralChar d s μ 1 f p a c) =
      (∑' j : ℕ, (gmCoeffTransform d s μ a j - ∑' m : ℕ, fourierTAlpha d s (fun i ↦ (μ i : ℤ))
          1 f p j m *ᵥ gmFilteredCoeff d s μ a m) ⬝ᵥ star (c j) +
        ∑' j : ℕ, (∑' k : ℕ, fourierQAlpha d s 1 f p j k *ᵥ a k) ⬝ᵥ star (a j)).re :=
  ⟨cointSpectralChar_one d s μ f p a c,
    ((thm_cointForecast_inf hpos hμ hf_psd one_ne_zero hg_psd hf_int hg_int hmin ha hc
      hsol).2.2.1).trans (cointMSEOperatorForm_one d s μ f p a c)⟩

include hpos hμ hf_psd hα hg_psd hf_int hg_int hmin in
/-- **Theorem 3.7 (`thm5_e_st.n_d`, L1909--1917)**: finite-horizon optimal linear forecast of
$A_N\vec{\xi}$ from past observations of $\vec{\zeta}$ ($\alpha \neq 0$). -/
theorem thm_cointForecast_fin (N : ℕ) (hc : Summable fun k : ℕ ↦ ‖c k‖)
    (hsol : ∀ j : ℕ, gmCoeffTransformFin d s μ N a j -
        ∑ m ∈ Finset.range (N + gmLagDegree d s μ + 1),
          fourierTAlpha d s (fun i ↦ (μ i : ℤ)) α f p j m *ᵥ gmFilteredCoeffFin d s μ N a m =
      ∑' k : ℕ, fourierPAlpha d s (fun i ↦ (μ i : ℤ)) p j k *ᵥ c k) :
    (∀ c' : ℕ → Fin T → ℂ, Summable (fun k ↦ ‖c' k‖) →
      IsCointOperatorSolution d s μ α f p (truncCoeff N a) c' → c' = c) ∧
    cointSpectralMSE d s μ α f p (truncCoeff N a) (cointSpectralCharFin d s μ N α f p a c) =
      cointMSEOperatorFormFin d s μ N α f p a c := by
  have htr0 : ∀ k, N < k → truncCoeff N a k = 0 := fun k hk ↦ funext fun _ ↦ by
    simp [show ¬ k ≤ N by omega]
  have htr1 : ∀ k, k ≤ N → truncCoeff N a k = a k := fun _ hk ↦ funext fun _ ↦ by simp [hk]
  have hT_fin : ∀ j : ℕ, ∑' m : ℕ, fourierTAlpha d s (fun i ↦ (μ i : ℤ)) α f p j m *ᵥ
      gmFilteredCoeff d s μ (truncCoeff N a) m = ∑ m ∈ Finset.range (N + gmLagDegree d s μ + 1),
        fourierTAlpha d s (fun i ↦ (μ i : ℤ)) α f p j m *ᵥ gmFilteredCoeffFin d s μ N a m :=
    fun j ↦ (tsum_eq_sum fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm
      rw [show gmFilteredCoeff d s μ (truncCoeff N a) m = 0 by
        ext q'; rw [gmFilteredCoeff_eq_sum_range]; refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Finset.mem_range] at hl; by_cases hN : l ≤ N
        · rw [gmCoeff_eq_zero_of_gt d s μ (by omega)]; simp
        · simp [hN], Matrix.mulVec_zero]).trans (Finset.sum_congr rfl fun m _ ↦
        congrArg _ (funext fun q' ↦ gmFilteredCoeff_truncCoeff d s μ N a m q'))
  have htr_eq : ∀ j, gmCoeffTransform d s μ (truncCoeff N a) j = gmCoeffTransformFin d s μ N a j :=
    fun j ↦ funext fun q' ↦ gmCoeffTransform_truncCoeff d s μ N a j q'
  have ⟨_, huniq, hmse, _⟩ := thm_cointForecast_inf hpos hμ hf_psd hα hg_psd hf_int hg_int hmin
    (isAdmissibleForecastCoeff_of_finite_support N htr0) hc fun j ↦ by
      rw [hT_fin j, htr_eq j]; exact hsol j
  refine ⟨huniq, ?_⟩
  rw [cointSpectralCharFin_def, hmse, cointMSEOperatorForm_def, cointMSEOperatorFormFin_def]
  congr 1; · congr 2; exact tsum_congr fun j ↦ by rw [hT_fin j, htr_eq j]
  · congr 1
    exact (tsum_eq_sum fun j hj ↦ by
      rw [htr0 j (by rw [Finset.mem_range, not_lt] at hj; omega), star_zero, dotProduct_zero]).trans
      (Finset.sum_congr rfl fun j hj ↦ by
        rw [htr1 j (by rw [Finset.mem_range] at hj; omega)]
        exact congrArg (· ⬝ᵥ _) <| (tsum_eq_sum fun k hk ↦ by
          rw [htr0 k (by rw [Finset.mem_range, not_lt] at hk; omega), Matrix.mulVec_zero]).trans
          (Finset.sum_congr rfl fun k hk ↦ by rw [htr1 k (by rw [Finset.mem_range] at hk; omega)]))

include hpos hμ hf_psd hα in
/-- **Theorem 3.8 (`thm6_e_st.n_d`, L1953--1961)**: factorized optimal forecasting of $A\vec{\xi}$
from past observations of $\vec{\zeta}$ under `fakt1_coi`, `fakt2_coi`, `fakt3_coi`. -/
theorem thm_cointFactorizedForecast
    (hθ : IsCointCanonicalFactorCombined d s p θ (fun j ↦ (μ j : ℤ)))
    (hψ : IsCointCanonicalFactorInv d s p ψ (fun j ↦ (μ j : ℤ)))
    (hφ : IsCointCanonicalFactorNoise d s α f p φ) (htwo : IsTwoSidedInverseFactor ψ θ)
    (ha : IsAdmissibleForecastCoeff a)
    (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a)) :
    MinimalityConditionDensity d s (fun j ↦ (μ j : ℤ)) p ∧
    (∃ c : ℕ → Fin T → ℂ, (Summable fun k ↦ ‖c k‖) ∧ IsCointOperatorSolution d s μ α f p a c ∧
      (∀ c' : ℕ → Fin T → ℂ, Summable (fun k ↦ ‖c' k‖) →
        IsCointOperatorSolution d s μ α f p a c' → c' = c) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), cointSpectralChar d s μ α f p a c lam
        = cointFactorizedSpectralChar d s μ α ψ θ φ a lam) ∧
      cointSpectralMSE d s μ α f p a (cointSpectralChar d s μ α f p a c) =
        cointFactorizedMSE d s μ α ψ θ φ a) ∧
    cointSpectralMSE d s μ α f p a (cointFactorizedSpectralChar d s μ α ψ θ φ a) =
      cointFactorizedMSE d s μ α ψ θ φ a := by
  let fα : ℝ → Matrix (Fin T) (Fin T) ℂ := fun ω ↦ ((α ^ 2 : ℝ) : ℂ) • f ω
  let gα := cointNoiseDensity d s α f p; let aα : ℕ → Fin T → ℂ := fun k ↦ ((α⁻¹ : ℝ) : ℂ) • a k
  have hae_p := combinedSpectralDensity_cointNoiseDensity_ae d s α f p
  have hθ' : IsCanonicalFactorCombined d s (fun j ↦ (μ j : ℤ)) fα gα θ :=
    isCanonicalFactorCombined_iff.mpr ⟨hθ.1, (hθ.2.and hae_p).mono fun _ ⟨h1, h2⟩ ↦ by rwa [h2]⟩
  have hψ' : IsCanonicalFactorInv d s (fun j ↦ (μ j : ℤ)) fα gα ψ :=
    isCanonicalFactorInv_iff.mpr ⟨hψ.1, (hψ.2.and hae_p).mono fun _ ⟨h1, h2⟩ ↦ by rwa [h2]⟩
  have haα := isAdmissibleForecastCoeff_smul (((α⁻¹ : ℝ) : ℂ)) ha
  have hbα : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ aα) := by
    rw [show gmCoeffTransform d s μ aα = fun k ↦ ((α⁻¹ : ℝ) : ℂ) • gmCoeffTransform d s μ a k from
      funext fun k ↦ gmCoeffTransform_smul d s μ _ a k]; exact isAdmissibleForecastCoeff_smul _ hb
  have ⟨hmin', hsol', huniq', hae', _, hmse_fac'⟩ := thm_factorizedForecast hpos hμ hψ' hφ htwo haα
    hbα (hf_psd.mono fun _ h ↦ by
      dsimp only [fα]; rw [Complex.coe_smul]; exact h.smul (sq_nonneg α)) hθ'
  have ⟨hc_sum', _⟩ := isSpectralOperatorSolution_factorizedOperatorSol hψ' hφ htwo haα hbα hθ.1
  let c : ℕ → Fin T → ℂ := fun k ↦ (α : ℂ) • factorizedOperatorSol d s μ fα gα θ aα k
  have hc_sc : (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • c k) = factorizedOperatorSol d s μ fα gα θ aα :=
    funext fun _ ↦ by simp only [c, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα), one_smul]
  have hfac_char : factorizedSpectralChar d s μ ψ θ φ aα =
      cointFactorizedSpectralChar d s μ α ψ θ φ a :=
    funext fun lam ↦ factorizedSpectralChar_smul ((α⁻¹ : ℝ) : ℂ) lam
  have hae_c : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      cointSpectralChar d s μ α f p a c lam = cointFactorizedSpectralChar d s μ α ψ θ φ a lam :=
    ((cointSpectralChar_ae_eq_optSpectralChar d s μ α f p a c).and hae').mono fun _ ⟨h1, h2⟩ ↦ by
      rw [h1, hc_sc, h2, hfac_char]
  have hmse_cfac : cointSpectralMSE d s μ α f p a (cointFactorizedSpectralChar d s μ α ψ θ φ a) =
      cointFactorizedMSE d s μ α ψ θ φ a := by
    rw [cointSpectralMSE_def, ← hfac_char, hmse_fac', factorizedMSE_smul, inv_pow,
      cointFactorizedMSE_def]
  exact ⟨(minimalityCondition_coint_iff d s (fun j ↦ (μ j : ℤ)) α f p).mp hmin',
    ⟨c, (hc_sum'.mul_left ‖(α : ℂ)‖).congr fun _ ↦ (norm_smul _ _).symm,
      (isSpectralOperatorSolution_coint_iff hα).mp (hc_sc.symm ▸ hsol'), fun c' hc' hsolc' ↦
        have heq := huniq' (fun k ↦ ((α⁻¹ : ℝ) : ℂ) • c' k)
          ((hc'.mul_left ‖((α⁻¹ : ℝ) : ℂ)‖).congr fun _ ↦ (norm_smul _ _).symm)
          ((isSpectralOperatorSolution_coint_iff hα).mpr hsolc')
        funext fun k ↦ smul_right_injective _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hα))
          ((congrFun heq k).trans (congrFun hc_sc.symm k)),
      hae_c, (spectralMSE_congr_ae hae_c).trans hmse_cfac⟩, hmse_cfac⟩
end CointMainThms
end CointegratedTheorems

/-! ### Section 4: Erratum 2 Counterexample — Missing $\alpha^{-2}$ Scaling -/

section Erratum2Counterexample
variable {r T : ℕ}

section PrintedCointDefs
variable (d s μ : Fin r → ℕ) (α : ℝ) (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) (a c : ℕ → Fin T → ℂ)
/-- Printed cointegrated operator MSE (`poh A_co_e_st.n_d`, L1802--1804) omitting $\alpha^{-2}$. -/
noncomputable def printedCointMSE : ℝ :=
  (∑' j : ℕ, (gmCoeffTransform d s μ a j - ∑' m : ℕ, fourierTAlpha d s (fun i ↦ (μ i : ℤ)) α f p j
      m *ᵥ gmFilteredCoeff d s μ a m) ⬝ᵥ star (c j) +
    ∑' j : ℕ, (∑' k : ℕ, fourierQAlpha d s α f p j k *ᵥ a k) ⬝ᵥ star (a j)).re
/-- Definitional unfolding of `printedCointMSE`. -/
lemma printedCointMSE_def : printedCointMSE d s μ α f p a c =
    (∑' j : ℕ, (gmCoeffTransform d s μ a j - ∑' m : ℕ, fourierTAlpha d s (fun i ↦ (μ i : ℤ)) α f p
        j m *ᵥ gmFilteredCoeff d s μ a m) ⬝ᵥ star (c j) +
      ∑' j : ℕ, (∑' k : ℕ, fourierQAlpha d s α f p j k *ᵥ a k) ⬝ᵥ star (a j)).re := by rfl
/-- The paper's printed two-integral cointegrated MSE display (L1761--1799). -/
noncomputable def printedCointMSEIntegral : ℝ :=
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
  let Aμ := fourierSeriesVec (gmFilteredCoeff d s μ a); let C := fourierSeriesVec c
  let u₁ := fun lam ↦ (((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ •
    ((p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) * (p lam)⁻¹))ᵀ *ᵥ Aμ lam + (p lam)⁻¹ᵀ *ᵥ C lam
  let u₂ := fun lam ↦ (f lam * (p lam)⁻¹)ᵀ *ᵥ Aμ lam -
    ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • ((p lam)⁻¹ᵀ *ᵥ C lam)
  (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ lam in (-Real.pi)..Real.pi, ((‖gmBeta d s lam‖ ^ 2 /
      ‖gmFreqChar d s μz lam‖ ^ 2 : ℝ) : ℂ) * (u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam)))) +
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ lam in (-Real.pi)..Real.pi,
      (((‖gmFreqChar d s μz lam‖ ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹) *
        (u₂ lam ⬝ᵥ ((p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) *ᵥ star (u₂ lam))))).re
/-- Definitional unfolding of `printedCointMSEIntegral`. -/
lemma printedCointMSEIntegral_def : printedCointMSEIntegral d s μ α f p a c =
    let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
    let Aμ := fourierSeriesVec (gmFilteredCoeff d s μ a); let C := fourierSeriesVec c
    let u₁ := fun lam ↦ (((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ •
      ((p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) * (p lam)⁻¹))ᵀ *ᵥ Aμ lam + (p lam)⁻¹ᵀ *ᵥ C lam
    let u₂ := fun lam ↦ (f lam * (p lam)⁻¹)ᵀ *ᵥ Aμ lam -
      ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • ((p lam)⁻¹ᵀ *ᵥ C lam)
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ lam in (-Real.pi)..Real.pi, ((‖gmBeta d s lam‖ ^ 2 /
        ‖gmFreqChar d s μz lam‖ ^ 2 : ℝ) : ℂ) * (u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam)))) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ lam in (-Real.pi)..Real.pi,
        (((‖gmFreqChar d s μz lam‖ ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹) *
          (u₂ lam ⬝ᵥ ((p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) *ᵥ star (u₂ lam))))).re := by rfl
end PrintedCointDefs

/-- **Erratum 2 counterexample (`poh A_co_e_st.n_d`, L1802--1804)**: on genuine $T = r = 1$,
$d = s = \mu = ![1], \alpha = 2$ with $f = |\beta|^2/|\chi|^2$, $p = 4 f$, $a = \delta_{0}$, every
hypothesis of Theorem 3.6 holds, the true optimal MSE and two-integral display equal $1$, while the
printed operator formula without $\alpha^{-2}$ evaluates to $4 \neq 1$. -/
theorem counterexample_cointegrated_alpha_scaling :
    let d : Fin 1 → ℕ := ![1]; let s : Fin 1 → ℕ := ![1]; let μ : Fin 1 → ℕ := ![1]
    let μz : Fin 1 → ℤ := fun j ↦ (μ j : ℤ); let α : ℝ := 2
    let f : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun lam ↦ (gmUnitWeightInv d s lam : ℂ) • 1
    let p : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun lam ↦ (4 : ℂ) • f lam
    let a : ℕ → Fin 1 → ℂ := fun k _ ↦ if k = 0 then 1 else 0
    let c : ℕ → Fin 1 → ℂ := fun k _ ↦ if k = 0 then 4 else 0
    α ≠ 0 ∧ MinimalityConditionDensity d s μz p ∧ IsAdmissibleForecastCoeff a ∧
      cointNoiseDensity d s α f p = 0 ∧
      (∀ k j, fourierPAlpha d s μz p k j = if k = j then (4 : ℂ)⁻¹ • 1 else 0) ∧
      (∀ k j, fourierTAlpha d s μz α f p k j = 0) ∧ (∀ k j, fourierQAlpha d s α f p k j = 0) ∧
      IsCointOperatorSolution d s μ α f p a c ∧
      cointSpectralMSE d s μ α f p a (cointSpectralChar d s μ α f p a c) = 1 ∧
      cointMSEOperatorForm d s μ α f p a c = 1 ∧ printedCointMSE d s μ α f p a c = 4 ∧
      printedCointMSEIntegral d s μ α f p a c = 1 ∧
      printedCointMSE d s μ α f p a c ≠ cointMSEOperatorForm d s μ α f p a c ∧
      printedCointMSE d s μ α f p a c ≠ printedCointMSEIntegral d s μ α f p a c := by
  intro d s μ μz α f p a c
  have hpos : IsPosGMOrders d s := isPosGMOrders_iff.mpr fun j ↦ by
    fin_cases j; exact ⟨Nat.one_pos, Nat.one_pos⟩
  have hμ : ∀ j : Fin 1, 0 < μ j := fun j ↦ by fin_cases j; exact Nat.one_pos
  have hμz_eq : μz = fun _ ↦ (1 : ℤ) := funext fun j ↦ by fin_cases j; rfl
  have hα : α ≠ 0 := by norm_num [α]
  have hdiff0 (lam : ℝ) : p lam - ((α ^ 2 : ℝ) : ℂ) • f lam = 0 := by dsimp only [p, α]; norm_num
  have hg0 : cointNoiseDensity d s α f p = 0 := funext fun lam ↦ by
    rw [cointNoiseDensity_apply, hdiff0 lam, smul_zero]; rfl
  have hp_inv : ∀ lam ∈ Set.Icc (-Real.pi) Real.pi, (p lam)⁻¹ =
      (((4 * gmUnitWeightInv d s lam)⁻¹ : ℝ) : ℂ) • 1 := fun lam hlam ↦ Matrix.inv_eq_right_inv <|
    by have hwpos := gmUnitWeightInv_pos hpos hlam
       dsimp only [p, f]; rw [smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
         Matrix.one_mul, show (4 : ℂ) * (gmUnitWeightInv d s lam : ℂ) *
           (((4 * gmUnitWeightInv d s lam)⁻¹ : ℝ) : ℂ) = 1 by norm_cast; field_simp [hwpos.ne'],
         one_smul]
  have hP_sym : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2 : ℝ) : ℂ) • (p lam)⁻¹ = (4 : ℂ)⁻¹ • 1 :=
    by filter_upwards [ae_restrict_mem measurableSet_Icc, gmBeta_ne_zero_ae d s] with lam hlam hβ
       have hwpos := gmUnitWeightInv_pos hpos hlam
       rw [hp_inv lam hlam, smul_smul, hμz_eq, ← gmUnitWeightInv_eq_div hpos hβ,
         ← Complex.ofReal_mul, show gmUnitWeightInv d s lam * (4 * gmUnitWeightInv d s lam)⁻¹ =
           (4 : ℝ)⁻¹ by field_simp [hwpos.ne']]; simp
  have hmin : MinimalityConditionDensity d s μz p := minimalityConditionDensity_iff.mpr ⟨
    (ae_restrict_mem measurableSet_Icc).mono fun lam hlam ↦ by
      have hwpos := gmUnitWeightInv_pos hpos hlam
      rw [show p lam = ((4 * gmUnitWeightInv d s lam : ℝ) : ℂ) • 1 by
        dsimp only [p, f]; rw [smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat],
        Complex.coe_smul]; exact Matrix.PosDef.one.smul (by positivity),
    (intervalIntegrable_const (c := (4 : ℝ)⁻¹)).congr_ae <| (ae_Ioc_of_Icc hP_sym).mono fun _ h ↦ by
      have htr := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M.trace.re) h
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul,
        mul_one, Complex.re_ofReal_mul] at htr; dsimp only; rw [htr]; norm_num⟩
  have hP_eq : ∀ k j, fourierPAlpha d s μz p k j = if k = j then (4 : ℂ)⁻¹ • 1 else 0 := fun k j ↦
    by ext x y; rw [Subsingleton.elim x 0, Subsingleton.elim y 0, fourierPAlpha_def,
         matrixFourierCoeff_apply, show ∫ lam in (-Real.pi)..Real.pi,
           Complex.exp (-Complex.I * (lam : ℂ) * ((k : ℂ) - (j : ℂ))) *
             (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2 : ℝ) : ℂ) • (p lam)⁻¹ᵀ) 0 0 =
           (4 : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
             Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (lam : ℂ)) by
           rw [← intervalIntegral.integral_const_mul]
           refine intervalIntegral_congr_ae_Icc (hP_sym.mono fun lam h ↦ ?_)
           rw [← Matrix.transpose_smul, h, Matrix.transpose_smul, Matrix.transpose_one,
             Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_comm]
           congr 2; push_cast; ring, mul_left_comm, integral_exp_int_two_pi ((j : ℤ) - (k : ℤ))]
       by_cases hkj : k = j
       · subst hkj; simp
       · simp [hkj, show (j : ℤ) - (k : ℤ) ≠ 0 by omega]
  have hT_eq : ∀ k j, fourierTAlpha d s μz α f p k j = 0 := fun _ _ ↦ by
    ext _ _; rw [fourierTAlpha_def, matrixFourierCoeff_apply]; simp_rw [hdiff0]; simp
  have hQ_eq : ∀ k j, fourierQAlpha d s α f p k j = 0 := fun _ _ ↦ by
    ext _ _; rw [fourierQAlpha_def, matrixFourierCoeff_apply]; simp_rw [hdiff0]; simp
  have ha_adm : IsAdmissibleForecastCoeff a :=
    isAdmissibleForecastCoeff_of_finite_support 0 fun k hk ↦ by ext _; simp [a, Nat.ne_of_gt hk]
  have hc_sum : Summable fun k ↦ ‖c k‖ :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [c, mt Finset.mem_singleton.mpr hk]
  have hb_eq : gmCoeffTransform d s μ a = a := funext fun k ↦ funext fun _ ↦ by
    rw [gmCoeffTransform_def]; simp_rw [show ∀ j, gmInvCoeff d s μ j = 1 from fun _ ↦ by
      simp [gmInvCoeff_def, gmInvSeries_def, d, s, μ], Int.cast_one, one_mul]
    cases k with | zero => rw [tsum_eq_single 0 fun m hm ↦ by simp [a, hm]] | succ _ => simp [a]
  have hsol : IsCointOperatorSolution d s μ α f p a c := isCointOperatorSolution_iff.mpr fun j ↦ by
    change gmCoeffTransform d s μ a j - ∑' m, fourierTAlpha d s μz α f p j m *ᵥ _ =
      ∑' k, fourierPAlpha d s μz p j k *ᵥ c k
    simp_rw [hT_eq, hP_eq, Matrix.zero_mulVec, tsum_zero, sub_zero, hb_eq]
    rw [tsum_eq_single j fun k hk ↦ by simp [Ne.symm hk]]
    by_cases hj : j = 0 <;> (ext q'; fin_cases q'; simp [a, c, hj, Matrix.mulVec, dotProduct])
  have hmse_spec := (thm_cointForecast_inf hpos hμ ((ae_restrict_mem measurableSet_Icc).mono fun lam
      hlam ↦ by dsimp only [f]; rw [Complex.coe_smul]
                exact Matrix.PosDef.one.posSemidef.smul (gmUnitWeightInv_pos hpos hlam).le) hα
    (Eventually.of_forall fun _ ↦ by rw [hg0]; exact Matrix.PosSemidef.zero) (fun x y ↦ by
      fin_cases x; fin_cases y; refine (integrableOn_const (C := (1 : ℂ)) (by simp)).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, gmBeta_ne_zero_ae d s] with lam hlam hβ
      dsimp only [f]; rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        show (fun l ↦ (μ l : ℤ)) = μz from rfl, hμz_eq, ← Complex.ofReal_mul, mul_comm,
        gmUnitWeightInv_mul_spectralWeight hpos hlam hβ, Complex.ofReal_one])
    (fun _ _ ↦ by simp only [hg0, Pi.zero_apply, Matrix.zero_apply]; exact integrableOn_zero)
    hmin ha_adm hc_sum hsol).2.2.1
  have hdot : ∑' j : ℕ, (gmCoeffTransform d s μ a j -
      ∑' m : ℕ, fourierTAlpha d s μz α f p j m *ᵥ gmFilteredCoeff d s μ a m) ⬝ᵥ star (c j) = 4 := by
    simp_rw [hT_eq, Matrix.zero_mulVec, tsum_zero, sub_zero, hb_eq]
    rw [tsum_eq_single 0 fun j hj ↦ by simp [a, hj]]; simp [a, c, dotProduct]
  have hQterm : ∑' j : ℕ, (∑' k : ℕ, fourierQAlpha d s α f p j k *ᵥ a k) ⬝ᵥ star (a j) = 0 := by
    simp [hQ_eq]
  have hmse_op : cointMSEOperatorForm d s μ α f p a c = 1 := by
    rw [cointMSEOperatorForm_def, hdot, hQterm]; norm_num [α]
  have hpr : printedCointMSE d s μ α f p a c = 4 := by
    rw [printedCointMSE_def, hdot, hQterm]; norm_num
  have hpr_int : printedCointMSEIntegral d s μ α f p a c = 1 := by
    rw [printedCointMSEIntegral_def]; dsimp only
    simp_rw [hdiff0, Matrix.zero_mul, smul_zero, Matrix.transpose_zero, Matrix.zero_mulVec,
      zero_add, dotProduct_zero, mul_zero, intervalIntegral.integral_zero, mul_zero, add_zero]
    have hC : ∀ lam, fourierSeriesVec c lam = fun _ ↦ (4 : ℂ) := fun lam ↦ funext fun q' ↦ by
      fin_cases q'; rw [fourierSeriesVec_apply, tsum_eq_single 0 fun k hk ↦ by simp [c, hk]]
      simp [c]
    rw [show ∫ lam in (-Real.pi)..Real.pi, ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2 : ℝ)
        : ℂ) * (((p lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam) ⬝ᵥ
          (f lam *ᵥ star ((p lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam))) =
        ∫ lam in (-Real.pi)..Real.pi, (1 : ℂ) by
      refine intervalIntegral_congr_ae_Icc ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, gmBeta_ne_zero_ae d s] with lam hlam hβ
      have hwpos := gmUnitWeightInv_pos hpos hlam
      rw [hp_inv lam hlam, hC lam, hμz_eq, ← gmUnitWeightInv_eq_div hpos hβ]
      simp only [f, dotProduct, Matrix.mulVec, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Pi.star_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, RCLike.star_def, map_mul,
        map_one, Complex.conj_ofReal, map_ofNat]
      norm_cast; field_simp [hwpos.ne'], intervalIntegral.integral_const, sub_neg_eq_add,
      ← two_mul, Complex.real_smul, mul_one,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), Complex.one_re]
  exact ⟨hα, hmin, ha_adm, hg0, hP_eq, hT_eq, hQ_eq, hsol, hmse_spec.trans hmse_op, hmse_op, hpr,
    hpr_int, by rw [hpr, hmse_op]; norm_num, by rw [hpr, hpr_int]; norm_num⟩
end Erratum2Counterexample

end Papers.arxiv_2511_04905
