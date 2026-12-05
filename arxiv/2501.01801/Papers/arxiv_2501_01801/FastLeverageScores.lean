module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.CountSketch
public import Papers.arxiv_2501_01801.ChiSquaredProd
public import Papers.arxiv_2501_01801.FastMatMul
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fast and Linear-Time Leverage Score Estimation

This module formalizes:
1. **Theorem `thm:fast-leverage-scores` (`main.tex:318-325`)**: input-sparsity `(1 ± ε)`-
   approximate leverage scores in `O(ε⁻² nnz(A) log(n / δ)) + poly(d ε⁻¹ log(n / δ))` arithmetic
   operations with probability at least `1 - δ`, combining boosted CountSketch (`CountSketch.lean`)
   with Gaussian Johnson–Lindenstrauss projections (`ChiSquaredProd.lean`).
2. **Theorem `thm:linear-time-leverage-scores` (`main.tex:329-336, 355`)**:
   - `linear_time_leverage_scores_of_embedding`: given any `(1 ± ε / 4)` spectral approximation `Q̃`
     of `Aᵀ * A`, computes `(1 ± ε)`-approximate leverage scores via fast rectangular matrix
     multiplication (`FastMatMul.fast_rectangular_matmul`) in
     `O(nd) polylog(ε⁻¹ log(n / δ)) + O(n) poly(ε⁻¹ log(n / δ))` real field operations with
     probability at least `1 - δ`.
   - `linear_time_leverage_scores`: end-to-end algorithm combining boosted CountSketch with fast
     rectangular matrix multiplication on the product probability space.

## Main results

* `Papers.arxiv_2501_01801.sketchJLLeverageScores`: approximate leverage scores computed from a
  spectral sketch `Q̃` and Gaussian JL matrix `G`.
* `Papers.arxiv_2501_01801.fast_leverage_scores`: **Theorem `thm:fast-leverage-scores`**.
* `Papers.arxiv_2501_01801.linear_time_leverage_scores_of_embedding`: fast rectangular matrix
  multiplication stage of **Theorem `thm:linear-time-leverage-scores`**.
* `Papers.arxiv_2501_01801.linear_time_leverage_scores`: end-to-end boosted CountSketch + fast
  rectangular matrix multiplication leverage score algorithm.
-/

public section

namespace Papers.arxiv_2501_01801

open MeasureTheory
open scoped Matrix MatrixOrder

/-! ### Section 1: Leverage-score approximation from spectral sketch + Gaussian JL -/

/-- Approximate leverage score estimates computed from a `d × d` spectral sketch `Q̃` and an
`m × d` Gaussian JL matrix `G`: `τ'_i = (1 / m) ‖(A * √(Q̃⁻¹) * Gᵀ) i‖₂²`. -/
noncomputable def sketchJLLeverageScores {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (Qtilde : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin m) (Fin d) ℝ) (i : Fin n) : ℝ :=
  let R : Matrix (Fin d) (Fin m) ℝ := CFC.sqrt Qtilde⁻¹ * Gᵀ
  (((A * R) i) ⬝ᵥ ((A * R) i)) / (m : ℝ)

theorem sketchJLLeverageScores_eq_jl {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (Qtilde : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin m) (Fin d) ℝ)
    (i : Fin n) :
    let C : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Qtilde⁻¹
    sketchJLLeverageScores A Qtilde G i =
      ((G *ᵥ (C *ᵥ A i)) ⬝ᵥ (G *ᵥ (C *ᵥ A i))) / (m : ℝ) := by
  intro C
  have hC_symm : Cᵀ = C := by
    have hH : C.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Qtilde⁻¹)).isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  have hrow : (A * (C * Gᵀ)) i = G *ᵥ (C *ᵥ A i) := by
    ext k
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc ∑ r : Fin d, A i r * ∑ j : Fin d, C r j * G k j
        = ∑ j : Fin d, G k j * ∑ r : Fin d, C j r * A i r := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          have hCrj : C r j = C j r := by
            have := congrFun (congrFun hC_symm j) r
            simpa [Matrix.transpose_apply] using this
          rw [hCrj]; ring
      _ = _ := rfl
  unfold sketchJLLeverageScores
  dsimp only
  rw [hrow]

theorem norm_sq_sqrt_inv_mulVec {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (v : Fin d → ℝ) :
    (CFC.sqrt Q⁻¹ *ᵥ v) ⬝ᵥ (CFC.sqrt Q⁻¹ *ᵥ v) = v ⬝ᵥ (Q⁻¹ *ᵥ v) := by
  have hC_symm : (CFC.sqrt Q⁻¹)ᵀ = CFC.sqrt Q⁻¹ := by
    have hH := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q⁻¹)).isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  have hsq : CFC.sqrt Q⁻¹ * (CFC.sqrt Q⁻¹)ᵀ = Q⁻¹ :=
    Matrix.PosSemidef.sqrt_mul_transpose_sqrt hQ.inv.posSemidef
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC_symm, Matrix.mulVec_mulVec]
  have hsq' : CFC.sqrt Q⁻¹ * CFC.sqrt Q⁻¹ = Q⁻¹ := by rwa [hC_symm] at hsq
  rw [hsq', dotProduct_comm]

theorem approx_quad_of_loewner_and_jl {n d m : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : (Aᵀ * A).PosDef) {Qtilde : Matrix (Fin d) (Fin d) ℝ}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hQlo : IsApproxLoewner (ε / 4) Qtilde (Aᵀ * A))
    {G : Matrix (Fin m) (Fin d) ℝ}
    (hjl : ∀ i : Fin n, IsApproxScalar (ε / 4)
      (((G *ᵥ (CFC.sqrt Qtilde⁻¹ *ᵥ A i)) ⬝ᵥ (G *ᵥ (CFC.sqrt Qtilde⁻¹ *ᵥ A i))) / (m : ℝ))
      ((CFC.sqrt Qtilde⁻¹ *ᵥ A i) ⬝ᵥ (CFC.sqrt Qtilde⁻¹ *ᵥ A i))) :
    ∀ i : Fin n, IsApproxScalar ε (sketchJLLeverageScores A Qtilde G i) (leverageScore A i) := by
  have h1m : 0 < 1 - ε / 4 := by linarith
  have h1p : 0 < 1 + ε / 4 := by linarith
  obtain ⟨hQ_pd, hinv1, hinv2⟩ := IsApproxLoewner.inv_bounds (by linarith) (by linarith) hA hQlo
  intro i
  rw [sketchJLLeverageScores_eq_jl A Qtilde G i]
  have hji := hjl i
  rw [norm_sq_sqrt_inv_mulVec hQ_pd (A i), isApproxScalar_iff] at hji
  have htau : leverageScore A i = A i ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ A i) := by
    rw [leverageScore_of_posDef hA]
  have hinv_lo := (Matrix.le_iff.mp hinv1).dotProduct_mulVec_nonneg (A i)
  have hinv_hi := (Matrix.le_iff.mp hinv2).dotProduct_mulVec_nonneg (A i)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hinv_lo hinv_hi
  have htau_nn : 0 ≤ leverageScore A i := leverageScore_nonneg A i
  rw [htau] at htau_nn ⊢
  rw [isApproxScalar_iff]
  have hlo_coef : 1 - ε ≤ (1 - ε / 4) * (1 + ε / 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h1p]; nlinarith
  have hhi_coef : (1 + ε / 4) * (1 - ε / 4)⁻¹ ≤ 1 + ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ h1m]; nlinarith
  constructor
  · calc (1 - ε) * (A i ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ A i))
        ≤ (1 - ε / 4) * (1 + ε / 4)⁻¹ * (A i ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ A i)) :=
          mul_le_mul_of_nonneg_right hlo_coef htau_nn
      _ ≤ (1 - ε / 4) * (A i ⬝ᵥ (Qtilde⁻¹ *ᵥ A i)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) h1m.le
      _ ≤ _ := hji.1
  · calc _ ≤ (1 + ε / 4) * (A i ⬝ᵥ (Qtilde⁻¹ *ᵥ A i)) := hji.2
      _ ≤ (1 + ε / 4) * ((1 - ε / 4)⁻¹ * (A i ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ A i))) :=
          mul_le_mul_of_nonneg_left (by linarith) h1p.le
      _ = ((1 + ε / 4) * (1 - ε / 4)⁻¹) * (A i ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ A i)) := by ring
      _ ≤ (1 + ε) * (A i ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ A i)) :=
          mul_le_mul_of_nonneg_right hhi_coef htau_nn

/-! ### Section 2: Theorem `thm:fast-leverage-scores` -/

/-- Explicit real-arithmetic operation count for sparse CountSketch + JL leverage score estimation:
`2 L nnz(A)` (apply `L` CountSketches sparsely) `+ 4 m nnz(A)` (sparse `A * R` and nonzero row
squared norms) `+ 2 L s d² + L² d³ + d³ + 2 d² m` (`d`-only Gram/median/projection work). -/
noncomputable def fastLeverageScoreOps {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (s L m : ℕ) : ℕ :=
  2 * L * nnz A + 4 * m * nnz A +
    (2 * L * s * d * d + L * L * d * d * d + d * d * d + 2 * d * d * m)

/-- `d`-only arithmetic ops for building `L` Gram matrices of size `s × d`, computing the pairwise
PSD median, inverting/taking the square root of `Q̃`, and forming `R = √(Q̃⁻¹) * Gᵀ`. -/
def sketchGramAndProjOps (d s L m : ℕ) : ℕ :=
  2 * L * s * d * d + L * L * d * d * d + d * d * d + 2 * d * d * m

private lemma log_four_n_div_delta_bounds {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    1 ≤ Real.log (4 * (n : ℝ) / δ) ∧ Real.log (2 / δ) ≤ Real.log (4 * (n : ℝ) / δ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · have h4 : Real.exp 1 ≤ 4 * (n : ℝ) / δ := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : 4 ≤ 4 * (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * (n : ℝ) / δ) := Real.log_le_log (Real.exp_pos 1) h4
  · refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith

private theorem sketchGramAndProjOps_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ε₀ : ℝ := ε / 16
    let s : ℕ := max 1 ⌈8 * (d : ℝ) ^ 2 / ε₀ ^ 2⌉₊
    let L : ℕ := max 1 ⌈16 * Real.log (2 / δ)⌉₊
    let m : ℕ := max 1 ⌈128 * ε ^ (-2 : ℤ) * Real.log (4 * (n : ℝ) / δ)⌉₊
    (sketchGramAndProjOps d s L m : ℝ) ≤
      (10 : ℝ) ^ 5 * ((d : ℝ) * ε⁻¹ * (Real.log (4 * (n : ℝ) / δ) + 1)) ^ 4 := by
  intro ε₀ s L m
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
  set Λ : ℝ := Real.log (4 * (n : ℝ) / δ)
  obtain ⟨hΛ1, hlog2_le⟩ := log_four_n_div_delta_bounds hn hδ0 hδ1
  have hε2_eq : ε ^ (-2 : ℤ) = (ε⁻¹) ^ 2 := by
    rw [_root_.zpow_neg, zpow_ofNat, inv_pow]
  have hs_le : (s : ℝ) ≤ 2048 * (d : ℝ) ^ 2 * (ε⁻¹) ^ 2 + 2 := by
    have harg : 8 * (d : ℝ) ^ 2 / ε₀ ^ 2 = 2048 * (d : ℝ) ^ 2 * (ε⁻¹) ^ 2 := by
      dsimp only [ε₀]; field_simp [hε0.ne']; ring
    have hnn : 0 ≤ 8 * (d : ℝ) ^ 2 / ε₀ ^ 2 := by positivity
    have hceil := Nat.ceil_lt_add_one hnn
    have hmax : (s : ℝ) = max (1 : ℝ) (⌈8 * (d : ℝ) ^ 2 / ε₀ ^ 2⌉₊ : ℝ) := by
      dsimp only [s]; push_cast; rfl
    rw [hmax]
    refine max_le ?_ (by linarith [harg, hceil])
    have h0 : 0 ≤ (d : ℝ) ^ 2 * (ε⁻¹) ^ 2 := by positivity
    linarith
  have hL_le : (L : ℝ) ≤ 16 * Λ + 2 := by
    have hnn : 0 ≤ 16 * Real.log (2 / δ) := by
      have : 1 < 2 / δ := by rw [one_lt_div hδ0]; linarith
      exact mul_nonneg (by norm_num) (Real.log_pos this).le
    have hceil := Nat.ceil_lt_add_one hnn
    have hmax : (L : ℝ) = max (1 : ℝ) (⌈16 * Real.log (2 / δ)⌉₊ : ℝ) := by
      dsimp only [L]; push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith [hlog2_le, hceil])
  have hm_le : (m : ℝ) ≤ 128 * (ε⁻¹) ^ 2 * Λ + 2 := by
    have hnn : 0 ≤ 128 * ε ^ (-2 : ℤ) * Λ := by rw [hε2_eq]; positivity
    have hceil := Nat.ceil_lt_add_one hnn
    have hmax : (m : ℝ) = max (1 : ℝ) (⌈128 * ε ^ (-2 : ℤ) * Λ⌉₊ : ℝ) := by
      dsimp only [m]; push_cast; rfl
    rw [hmax]
    refine max_le ?_ (by rw [hε2_eq] at hceil ⊢; linarith)
    have h0 : 0 ≤ (ε⁻¹) ^ 2 * Λ := by positivity
    linarith
  set X : ℝ := (d : ℝ) * ε⁻¹ * (Λ + 1)
  have hΛp1 : 1 ≤ Λ + 1 := by linarith
  have hdε1 : 1 ≤ (d : ℝ) * ε⁻¹ := one_le_mul_of_one_le_of_one_le hd1 hεinv1
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hdε1 hΛp1
  have hd_le_X : (d : ℝ) ≤ X := by
    calc (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) * (ε⁻¹ * (Λ + 1)) :=
          mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hεinv1 hΛp1) (by positivity)
      _ = X := by dsimp only [X]; ring
  have hX4_1 : 1 ≤ X ^ 4 := one_le_pow₀ hX1
  have hd2_1 : 1 ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have hε2_1 : 1 ≤ (ε⁻¹) ^ 2 := one_le_pow₀ hεinv1
  have hε4_1 : 1 ≤ (ε⁻¹) ^ 4 := one_le_pow₀ hεinv1
  have hΛ2_1 : 1 ≤ (Λ + 1) ^ 2 := one_le_pow₀ hΛp1
  have hΛ3_1 : 1 ≤ (Λ + 1) ^ 3 := one_le_pow₀ hΛp1
  have hterm1 : 2 * (L : ℝ) * (s : ℝ) * (d : ℝ) * (d : ℝ) ≤ 2 * 18 * 2050 * X ^ 4 := by
    have h1 : (s : ℝ) ≤ 2050 * (d : ℝ) ^ 2 * (ε⁻¹) ^ 2 := by
      have : 1 ≤ (d : ℝ) ^ 2 * (ε⁻¹) ^ 2 := one_le_mul_of_one_le_of_one_le hd2_1 hε2_1
      linarith [hs_le]
    have h2 : (L : ℝ) ≤ 18 * (Λ + 1) := by linarith [hL_le]
    have h3 : (d : ℝ) ^ 4 * (ε⁻¹) ^ 2 * (Λ + 1) ≤ X ^ 4 := by
      calc (d : ℝ) ^ 4 * (ε⁻¹) ^ 2 * (Λ + 1)
          = (d : ℝ) ^ 4 * (ε⁻¹) ^ 2 * (Λ + 1) * 1 := (mul_one _).symm
        _ ≤ (d : ℝ) ^ 4 * (ε⁻¹) ^ 2 * (Λ + 1) * ((ε⁻¹) ^ 2 * (Λ + 1) ^ 3) :=
            mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hε2_1 hΛ3_1) (by positivity)
        _ = X ^ 4 := by dsimp only [X]; ring
    calc 2 * (L : ℝ) * (s : ℝ) * (d : ℝ) * (d : ℝ)
        ≤ 2 * (18 * (Λ + 1)) * (2050 * (d : ℝ) ^ 2 * (ε⁻¹) ^ 2) * (d : ℝ) * (d : ℝ) := by gcongr
      _ = 2 * 18 * 2050 * ((d : ℝ) ^ 4 * (ε⁻¹) ^ 2 * (Λ + 1)) := by ring
      _ ≤ 2 * 18 * 2050 * X ^ 4 := by gcongr
  have hterm2 : (L : ℝ) * (L : ℝ) * (d : ℝ) * (d : ℝ) * (d : ℝ) ≤ 18 * 18 * X ^ 4 := by
    have hL2 : (L : ℝ) ≤ 18 * (Λ + 1) := by linarith [hL_le]
    have h3 : (Λ + 1) ^ 2 * (d : ℝ) ^ 3 ≤ X ^ 4 := by
      calc (Λ + 1) ^ 2 * (d : ℝ) ^ 3
          = (Λ + 1) ^ 2 * (d : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (Λ + 1) ^ 2 * (d : ℝ) ^ 3 * ((d : ℝ) * (ε⁻¹) ^ 4 * (Λ + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 hε4_1) hΛ2_1)
              (by positivity)
        _ = X ^ 4 := by dsimp only [X]; ring
    calc (L : ℝ) * (L : ℝ) * (d : ℝ) * (d : ℝ) * (d : ℝ)
        ≤ (18 * (Λ + 1)) * (18 * (Λ + 1)) * (d : ℝ) * (d : ℝ) * (d : ℝ) := by gcongr
      _ = 18 * 18 * ((Λ + 1) ^ 2 * (d : ℝ) ^ 3) := by ring
      _ ≤ 18 * 18 * X ^ 4 := by gcongr
  have hterm3 : (d : ℝ) * (d : ℝ) * (d : ℝ) ≤ X ^ 4 := by
    calc (d : ℝ) * (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 3 := by ring
      _ ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hd_le_X 3
      _ ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have hterm4 : 2 * (d : ℝ) * (d : ℝ) * (m : ℝ) ≤ 2 * 130 * X ^ 4 := by
    have hm2 : (m : ℝ) ≤ 130 * (ε⁻¹) ^ 2 * (Λ + 1) := by
      have : 1 ≤ (ε⁻¹) ^ 2 * (Λ + 1) := one_le_mul_of_one_le_of_one_le hε2_1 hΛp1
      have : (ε⁻¹) ^ 2 * Λ ≤ (ε⁻¹) ^ 2 * (Λ + 1) := by gcongr; linarith
      linarith [hm_le]
    have h3 : (d : ℝ) ^ 2 * ((ε⁻¹) ^ 2 * (Λ + 1)) ≤ X ^ 4 := by
      calc (d : ℝ) ^ 2 * ((ε⁻¹) ^ 2 * (Λ + 1))
          = (d : ℝ) ^ 2 * ((ε⁻¹) ^ 2 * (Λ + 1)) * 1 := (mul_one _).symm
        _ ≤ (d : ℝ) ^ 2 * ((ε⁻¹) ^ 2 * (Λ + 1)) * ((d : ℝ) ^ 2 * (ε⁻¹) ^ 2 * (Λ + 1) ^ 3) :=
            mul_le_mul_of_nonneg_left
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd2_1 hε2_1) hΛ3_1)
              (by positivity)
        _ = X ^ 4 := by dsimp only [X]; ring
    calc 2 * (d : ℝ) * (d : ℝ) * (m : ℝ)
        ≤ 2 * (d : ℝ) * (d : ℝ) * (130 * (ε⁻¹) ^ 2 * (Λ + 1)) := by gcongr
      _ = 2 * 130 * ((d : ℝ) ^ 2 * ((ε⁻¹) ^ 2 * (Λ + 1))) := by ring
      _ ≤ 2 * 130 * X ^ 4 := by gcongr
  unfold sketchGramAndProjOps
  push_cast
  linarith [hterm1, hterm2, hterm3, hterm4, hX4_1]

/-- **Theorem `thm:fast-leverage-scores` (`main.tex:318-325`)**:
Given full-column-rank `A : Matrix (Fin n) (Fin d) ℝ` (`1 ≤ d`, `1 ≤ n`), `ε ∈ (0, 1)`, and
`δ ∈ (0, 1)`, the boosted CountSketch + Gaussian JL algorithm on the product probability space
`(countSketchMultiMeasure n s L).prod (gaussianMatMeasure m d)` outputs estimates `τ'_i` such that
`IsApproxScalar ε τ'_i (leverageScore A i)` simultaneously for all `i : Fin n` with probability at
least `1 - δ`, using `O(ε⁻² nnz(A) log(n / δ)) + poly(d ε⁻¹ log(n / δ))` arithmetic operations. -/
theorem fast_leverage_scores {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {A : Matrix (Fin n) (Fin d) ℝ} (hA : (Aᵀ * A).PosDef)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ε₀ : ℝ := ε / 16
    let s : ℕ := max 1 ⌈8 * (d : ℝ) ^ 2 / ε₀ ^ 2⌉₊
    let L : ℕ := max 1 ⌈16 * Real.log (2 / δ)⌉₊
    let hL : 1 ≤ L := le_max_left 1 _
    let m : ℕ := max 1 ⌈128 * ε ^ (-2 : ℤ) * Real.log (4 * (n : ℝ) / δ)⌉₊
    let μ := (countSketchMultiMeasure n s L).prod (gaussianMatMeasure m d)
    let Qtilde : (Fin L → (Fin n → Fin s) × (Fin n → Bool)) → Matrix (Fin d) (Fin d) ℝ :=
      fun ω ↦
        let G : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ ↦
          (countSketchMatrix (ω ℓ).1 (ω ℓ).2 * A)ᵀ * (countSketchMatrix (ω ℓ).1 (ω ℓ).2 * A)
        G (psdMedianIdx hL G ε₀)
    IsProbabilityMeasure μ ∧
    1 - δ ≤ μ.real {p | ∀ i : Fin n,
      IsApproxScalar ε (sketchJLLeverageScores A (Qtilde p.1) p.2 i) (leverageScore A i)} ∧
    (fastLeverageScoreOps A s L m : ℝ) ≤
      600 * (ε ^ (-2 : ℤ) * (nnz A : ℝ) * Real.log (4 * (n : ℝ) / δ) + (nnz A : ℝ)) +
      (10 : ℝ) ^ 5 * ((d : ℝ) * ε⁻¹ * (Real.log (4 * (n : ℝ) / δ) + 1)) ^ 4 := by
  classical
  intro ε₀ s L hL m μ Qtilde
  have hboost := countSketch_boosted_embedding A hε0 hε1 hδ0
  have hm1 : 1 ≤ m := le_max_left 1 _
  have : IsProbabilityMeasure (countSketchMultiMeasure n s L) := hboost.2.2.1
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  set E_cs : Set (Fin L → (Fin n → Fin s) × (Fin n → Bool)) :=
    {ω | IsApproxLoewner (ε / 4) (Qtilde ω) (Aᵀ * A)}
  set E_joint : Set ((Fin L → (Fin n → Fin s) × (Fin n → Bool)) × Matrix (Fin m) (Fin d) ℝ) :=
    {p | ∀ i : Fin n,
      IsApproxScalar ε (sketchJLLeverageScores A (Qtilde p.1) p.2 i) (leverageScore A i)}
  have hjl_each : ∀ ω ∈ E_cs,
      ENNReal.ofReal (1 - δ / 2) ≤
        gaussianMatMeasure m d {G | ∀ i : Fin n,
          IsApproxScalar ε (sketchJLLeverageScores A (Qtilde ω) G i) (leverageScore A i)} := by
    intro ω hω
    have hε4_0 : 0 < ε / 4 := by linarith
    have hε4_1 : ε / 4 < 1 := by linarith
    have hδ2_0 : 0 < δ / 2 := half_pos hδ0
    have hm_ge : 8 * (ε / 4) ^ (-2 : ℤ) * Real.log (2 * (n : ℝ) / (δ / 2)) ≤ (m : ℝ) := by
      have heq : 8 * (ε / 4) ^ (-2 : ℤ) * Real.log (2 * (n : ℝ) / (δ / 2)) =
          128 * ε ^ (-2 : ℤ) * Real.log (4 * (n : ℝ) / δ) := by
        have h1 : (ε / 4) ^ (-2 : ℤ) = 16 * ε ^ (-2 : ℤ) := by
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_ofNat, zpow_ofNat]
          field_simp [hε0.ne']; ring
        have h2 : 2 * (n : ℝ) / (δ / 2) = 4 * (n : ℝ) / δ := by field_simp [hδ0.ne']; ring
        rw [h1, h2]; ring
      rw [heq]
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
    have hjl := gaussian_johnson_lindenstrauss (n := n) (d := d) (m := m) hm1 hε4_0 hε4_1 hδ2_0
      hm_ge (fun i ↦ CFC.sqrt (Qtilde ω)⁻¹ *ᵥ A i)
    have hsub : {G : Matrix (Fin m) (Fin d) ℝ |
        ∀ i : Fin n, IsApproxScalar (ε / 4)
          (((G *ᵥ (CFC.sqrt (Qtilde ω)⁻¹ *ᵥ A i)) ⬝ᵥ (G *ᵥ (CFC.sqrt (Qtilde ω)⁻¹ *ᵥ A i))) /
            (m : ℝ))
          ((CFC.sqrt (Qtilde ω)⁻¹ *ᵥ A i) ⬝ᵥ (CFC.sqrt (Qtilde ω)⁻¹ *ᵥ A i))} ⊆
        {G | ∀ i : Fin n,
          IsApproxScalar ε (sketchJLLeverageScores A (Qtilde ω) G i) (leverageScore A i)} :=
      fun G hG ↦ approx_quad_of_loewner_and_jl hA hε0 hε1 hω hG
    have hge : 1 - δ / 2 ≤
        (gaussianMatMeasure m d).real {G | ∀ i : Fin n,
          IsApproxScalar ε (sketchJLLeverageScores A (Qtilde ω) G i) (leverageScore A i)} :=
      le_trans hjl (measureReal_mono hsub)
    rw [Measure.real] at hge
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hge
  have hE_meas : MeasurableSet E_joint := by
    have hfin_u : E_joint = ⋃ ω : Fin L → (Fin n → Fin s) × (Fin n → Bool),
        ({ω} : Set _) ×ˢ {G : Matrix (Fin m) (Fin d) ℝ | ∀ i : Fin n,
          IsApproxScalar ε (sketchJLLeverageScores A (Qtilde ω) G i) (leverageScore A i)} := by
      ext ⟨ω, G⟩
      simp [E_joint]
    rw [hfin_u]
    refine MeasurableSet.iUnion fun ω ↦ MeasurableSet.prod MeasurableSet.of_discrete ?_
    have hset : {G : Matrix (Fin m) (Fin d) ℝ | ∀ i : Fin n,
        IsApproxScalar ε (sketchJLLeverageScores A (Qtilde ω) G i) (leverageScore A i)} =
        ⋂ i : Fin n,
          ({G | (1 - ε) * leverageScore A i ≤ sketchJLLeverageScores A (Qtilde ω) G i} ∩
           {G | sketchJLLeverageScores A (Qtilde ω) G i ≤ (1 + ε) * leverageScore A i}) := by
      ext G; simp [isApproxScalar_iff]
    rw [hset]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hm_i : Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦
        sketchJLLeverageScores A (Qtilde ω) G i) := by
      unfold sketchJLLeverageScores
      have hcoord : ∀ k : Fin m, Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦
          (A * (CFC.sqrt (Qtilde ω)⁻¹ * Gᵀ)) i k) := by
        intro k
        have hsum : (fun G : Matrix (Fin m) (Fin d) ℝ ↦
            (A * (CFC.sqrt (Qtilde ω)⁻¹ * Gᵀ)) i k) =
            fun G ↦ ∑ r : Fin d, ∑ j : Fin d, A i r * (CFC.sqrt (Qtilde ω)⁻¹ r j * G k j) := by
          ext G; simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
        rw [hsum]
        refine Finset.measurable_sum Finset.univ fun r _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact measurable_const.mul (measurable_const.mul
          ((measurable_pi_apply j).comp (measurable_pi_apply k)))
      have hdot : Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦
          ((A * (CFC.sqrt (Qtilde ω)⁻¹ * Gᵀ)) i) ⬝ᵥ ((A * (CFC.sqrt (Qtilde ω)⁻¹ * Gᵀ)) i)) :=
        Finset.measurable_sum Finset.univ fun k _ ↦ (hcoord k).mul (hcoord k)
      exact hdot.div_const (m : ℝ)
    exact (measurableSet_le measurable_const hm_i).inter
      (measurableSet_le hm_i measurable_const)
  have hprob_joint : 1 - δ ≤ μ.real E_joint := by
    rw [Measure.real]
    have hprod := Measure.prod_apply (μ := countSketchMultiMeasure n s L)
      (ν := gaussianMatMeasure m d) hE_meas
    have hge_enn : ENNReal.ofReal (1 - δ / 2) * countSketchMultiMeasure n s L E_cs ≤ μ E_joint := by
      dsimp only [μ]
      rw [hprod]
      have hle_int :
          ∫⁻ ω, (E_cs.indicator (fun _ ↦ ENNReal.ofReal (1 - δ / 2))) ω
            ∂(countSketchMultiMeasure n s L) ≤
          ∫⁻ ω, gaussianMatMeasure m d (Prod.mk ω ⁻¹' E_joint)
            ∂(countSketchMultiMeasure n s L) := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ E_cs
        · simp only [Set.indicator_of_mem hω]
          exact hjl_each ω hω
        · simp [Set.indicator_of_notMem hω]
      refine le_trans ?_ hle_int
      rw [lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
        Measure.restrict_apply_univ]
    have htoReal :
        (1 - δ / 2) * (countSketchMultiMeasure n s L E_cs).toReal ≤ (μ E_joint).toReal := by
      have h1 := ENNReal.toReal_mono (measure_ne_top μ E_joint) hge_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h1
      exact h1
    have hprod_le : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith
    have hmul_ge : (1 - δ / 2) * (1 - δ / 2) ≤
        (1 - δ / 2) * (countSketchMultiMeasure n s L E_cs).toReal :=
      mul_le_mul_of_nonneg_left hboost.2.2.2 (by linarith)
    linarith
  have hops :
      (fastLeverageScoreOps A s L m : ℝ) ≤
        600 * (ε ^ (-2 : ℤ) * (nnz A : ℝ) * Real.log (4 * (n : ℝ) / δ) + (nnz A : ℝ)) +
        (10 : ℝ) ^ 5 * ((d : ℝ) * ε⁻¹ * (Real.log (4 * (n : ℝ) / δ) + 1)) ^ 4 := by
    have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
    set Λ : ℝ := Real.log (4 * (n : ℝ) / δ)
    obtain ⟨hΛ1, hlog2_le⟩ := log_four_n_div_delta_bounds hn hδ0 hδ1
    have hε2_eq : ε ^ (-2 : ℤ) = (ε⁻¹) ^ 2 := by
      rw [_root_.zpow_neg, zpow_ofNat, inv_pow]
    have hL_le : (L : ℝ) ≤ 16 * Λ + 2 := by
      have hnn : 0 ≤ 16 * Real.log (2 / δ) := by
        have : 1 < 2 / δ := by rw [one_lt_div hδ0]; linarith
        exact mul_nonneg (by norm_num) (Real.log_pos this).le
      have hceil := Nat.ceil_lt_add_one hnn
      have hmax : (L : ℝ) ≤ max (1 : ℝ) (⌈16 * Real.log (2 / δ)⌉₊ : ℝ) := by
        dsimp only [L]; exact_mod_cast le_refl _
      exact le_trans hmax (max_le (by linarith) (by linarith [hlog2_le, hceil]))
    have hm_le : (m : ℝ) ≤ 128 * (ε⁻¹) ^ 2 * Λ + 2 := by
      have hnn : 0 ≤ 128 * ε ^ (-2 : ℤ) * Λ := by rw [hε2_eq]; positivity
      have hceil := Nat.ceil_lt_add_one hnn
      have hmax : (m : ℝ) = max (1 : ℝ) (⌈128 * ε ^ (-2 : ℤ) * Λ⌉₊ : ℝ) := by
        dsimp only [m]; push_cast; rfl
      rw [hmax]
      refine max_le ?_ (by rw [hε2_eq] at hceil ⊢; linarith)
      have h0 : 0 ≤ (ε⁻¹) ^ 2 * Λ := by positivity
      linarith
    have hnnz_nn : (0 : ℝ) ≤ (nnz A : ℝ) := Nat.cast_nonneg _
    have hsparse :
        2 * (L : ℝ) * (nnz A : ℝ) + 4 * (m : ℝ) * (nnz A : ℝ) ≤
        600 * (ε ^ (-2 : ℤ) * (nnz A : ℝ) * Λ + (nnz A : ℝ)) := by
      rw [hε2_eq]
      have h1 : 2 * (L : ℝ) + 4 * (m : ℝ) ≤ 600 * ((ε⁻¹) ^ 2 * Λ + 1) := by
        have hε2_ge : 1 ≤ (ε⁻¹) ^ 2 := by nlinarith
        nlinarith [hL_le, hm_le, hΛ1, hε2_ge]
      have h2 := mul_le_mul_of_nonneg_right h1 hnnz_nn
      linarith [h2, show 600 * ((ε⁻¹) ^ 2 * Λ + 1) * (nnz A : ℝ) =
        600 * ((ε⁻¹) ^ 2 * (nnz A : ℝ) * Λ + (nnz A : ℝ)) by ring]
    have hgram := sketchGramAndProjOps_bound hn hd hε0 hε1 hδ0 hδ1
    have hsplit : fastLeverageScoreOps A s L m =
        2 * L * nnz A + 4 * m * nnz A + sketchGramAndProjOps d s L m := rfl
    rw [hsplit]
    push_cast
    linarith [hsparse, hgram]
  exact ⟨hμ_prob, hprob_joint, hops⟩

/-! ### Section 3: Theorem `thm:linear-time-leverage-scores` -/

private theorem rect_matmul_leverage_cost_bound {n d m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_def : m = max 1 ⌈128 * ε ^ (-2 : ℤ) * Real.log (4 * (n : ℝ) / δ)⌉₊)
    {C : ℝ} (hC : 0 < C) {ops : ℕ}
    (hops : (ops : ℝ) ≤ C * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (m : ℝ) ^ 11) *
      (Real.log ((m : ℝ) + 2)) ^ 2) :
    ((ops + 2 * n * m : ℕ) : ℝ) ≤
      (C + 2) * (4 * (130 : ℝ) ^ 13) *
        ((n : ℝ) * (d : ℝ) * (Real.log (ε⁻¹ * Real.log (4 * (n : ℝ) / δ) + 2)) ^ 2 +
          (n : ℝ) * (ε⁻¹ * Real.log (4 * (n : ℝ) / δ)) ^ 26) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
  set Λ : ℝ := Real.log (4 * (n : ℝ) / δ)
  have hΛ1 : 1 ≤ Λ := (log_four_n_div_delta_bounds hn hδ0 hδ1).1
  set X : ℝ := ε⁻¹ * Λ
  have hX1 : 1 ≤ X := by dsimp only [X]; nlinarith
  have hε2_eq : ε ^ (-2 : ℤ) = (ε⁻¹) ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, inv_pow]
  have hm_le : (m : ℝ) ≤ 130 * X ^ 2 := by
    have hnn : 0 ≤ 128 * ε ^ (-2 : ℤ) * Λ := by rw [hε2_eq]; positivity
    have hceil := Nat.ceil_lt_add_one hnn
    have hmax : (m : ℝ) = max (1 : ℝ) (⌈128 * ε ^ (-2 : ℤ) * Λ⌉₊ : ℝ) := by
      rw [hm_def]; push_cast; rfl
    have hX2_ge : (ε⁻¹) ^ 2 * Λ ≤ X ^ 2 := by
      calc (ε⁻¹) ^ 2 * Λ = (ε⁻¹) ^ 2 * Λ * 1 := (mul_one _).symm
        _ ≤ (ε⁻¹) ^ 2 * Λ * Λ := mul_le_mul_of_nonneg_left hΛ1 (by positivity)
        _ = X ^ 2 := by dsimp only [X]; ring
    have hX2_1 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    rw [hmax]
    exact max_le (by linarith) (by rw [hε2_eq] at hceil ⊢; linarith)
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log ((m : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (m : ℝ) + 2 := by
      linarith [lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((m : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) h3
  have hlogm_sq_ge1 : (1 : ℝ) ≤ (Real.log ((m : ℝ) + 2)) ^ 2 := by nlinarith
  have h2nm : 2 * (n : ℝ) * (m : ℝ) ≤
      2 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (m : ℝ) ^ 11) * (Real.log ((m : ℝ) + 2)) ^ 2 := by
    have hm_pow : (m : ℝ) ≤ (m : ℝ) ^ 11 := by
      have : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ 11 := pow_le_pow_right₀ hm1 (by norm_num)
      simpa using this
    have h1 : (n : ℝ) * (m : ℝ) ≤ (n : ℝ) * (d : ℝ) + (n : ℝ) * (m : ℝ) ^ 11 := by
      have hnd : 0 ≤ (n : ℝ) * (d : ℝ) := by positivity
      have hnm : (n : ℝ) * (m : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ 11 :=
        mul_le_mul_of_nonneg_left hm_pow (by positivity)
      linarith
    have h2 : 2 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (m : ℝ) ^ 11) ≤
        2 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (m : ℝ) ^ 11) * (Real.log ((m : ℝ) + 2)) ^ 2 := by
      calc 2 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (m : ℝ) ^ 11)
          = 2 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (m : ℝ) ^ 11) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogm_sq_ge1 (by positivity)
    linarith
  have htot : ((ops + 2 * n * m : ℕ) : ℝ) ≤
      (C + 2) * ((n : ℝ) * (d : ℝ) * (Real.log ((m : ℝ) + 2)) ^ 2 +
        (n : ℝ) * (m : ℝ) ^ 11 * (Real.log ((m : ℝ) + 2)) ^ 2) := by
    push_cast
    linarith [hops, h2nm, show (C + 2) * ((n : ℝ) * (d : ℝ) * (Real.log ((m : ℝ) + 2)) ^ 2 +
      (n : ℝ) * (m : ℝ) ^ 11 * (Real.log ((m : ℝ) + 2)) ^ 2) =
      C * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (m : ℝ) ^ 11) * (Real.log ((m : ℝ) + 2)) ^ 2 +
      2 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (m : ℝ) ^ 11) * (Real.log ((m : ℝ) + 2)) ^ 2 by ring]
  have hlogm_le : Real.log ((m : ℝ) + 2) ≤ 7 * Real.log (X + 2) := by
    have hX2_3 : (3 : ℝ) ≤ X + 2 := by linarith
    have hpow5 : (132 : ℝ) ≤ (X + 2) ^ 5 := by
      have h1 : (3 : ℝ) ^ 5 ≤ (X + 2) ^ 5 := pow_le_pow_left₀ (by norm_num) hX2_3 5
      linarith [show (3 : ℝ) ^ 5 = 243 by norm_num]
    have hpow2 : X ^ 2 ≤ (X + 2) ^ 2 := by nlinarith
    have harg : (m : ℝ) + 2 ≤ (X + 2) ^ 7 := by
      have h1 : (m : ℝ) + 2 ≤ 132 * X ^ 2 := by nlinarith [hm_le, show 1 ≤ X ^ 2 by nlinarith]
      have h2 : 132 * X ^ 2 ≤ (X + 2) ^ 5 * (X + 2) ^ 2 :=
        mul_le_mul hpow5 hpow2 (sq_nonneg X) (by positivity)
      have h3 : (X + 2) ^ 5 * (X + 2) ^ 2 = (X + 2) ^ 7 := by ring
      linarith
    calc Real.log ((m : ℝ) + 2) ≤ Real.log ((X + 2) ^ 7) :=
          Real.log_le_log (by positivity) harg
      _ = 7 * Real.log (X + 2) := by rw [Real.log_pow]; norm_num
  have hlogm_sq : (Real.log ((m : ℝ) + 2)) ^ 2 ≤ 49 * (Real.log (X + 2)) ^ 2 := by
    have h0 : 0 ≤ Real.log ((m : ℝ) + 2) := by linarith
    nlinarith [hlogm_le]
  have hterm_nd :
      (n : ℝ) * (d : ℝ) * (Real.log ((m : ℝ) + 2)) ^ 2 ≤
      4 * (130 : ℝ) ^ 13 * ((n : ℝ) * (d : ℝ) * (Real.log (X + 2)) ^ 2) := by
    have h1 : (n : ℝ) * (d : ℝ) * (Real.log ((m : ℝ) + 2)) ^ 2 ≤
        49 * ((n : ℝ) * (d : ℝ) * (Real.log (X + 2)) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hlogm_sq (show 0 ≤ (n : ℝ) * (d : ℝ) by positivity)
      linarith
    have h49 : (49 : ℝ) ≤ 4 * (130 : ℝ) ^ 13 := by norm_num
    have hnn : 0 ≤ (n : ℝ) * (d : ℝ) * (Real.log (X + 2)) ^ 2 := by positivity
    nlinarith
  have hterm_nm :
      (n : ℝ) * (m : ℝ) ^ 11 * (Real.log ((m : ℝ) + 2)) ^ 2 ≤
      4 * (130 : ℝ) ^ 13 * ((n : ℝ) * X ^ 26) := by
    have hlog_lin : Real.log ((m : ℝ) + 2) ≤ 2 * (m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) + 2 by positivity)
      linarith
    have hlog_sq_lin : (Real.log ((m : ℝ) + 2)) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
      have h0 : 0 ≤ Real.log ((m : ℝ) + 2) := by linarith
      nlinarith
    have hm13 : (m : ℝ) ^ 13 ≤ (130 : ℝ) ^ 13 * X ^ 26 := by
      have h1 : (m : ℝ) ^ 13 ≤ (130 * X ^ 2) ^ 13 :=
        pow_le_pow_left₀ (by positivity) hm_le 13
      have h2 : (130 * X ^ 2) ^ 13 = (130 : ℝ) ^ 13 * X ^ 26 := by ring
      linarith
    calc (n : ℝ) * (m : ℝ) ^ 11 * (Real.log ((m : ℝ) + 2)) ^ 2
        ≤ (n : ℝ) * (m : ℝ) ^ 11 * (4 * (m : ℝ) ^ 2) := by gcongr
      _ = 4 * (n : ℝ) * (m : ℝ) ^ 13 := by ring
      _ ≤ 4 * (n : ℝ) * ((130 : ℝ) ^ 13 * X ^ 26) := by gcongr
      _ = 4 * (130 : ℝ) ^ 13 * ((n : ℝ) * X ^ 26) := by ring
  have hsum :
      (n : ℝ) * (d : ℝ) * (Real.log ((m : ℝ) + 2)) ^ 2 +
        (n : ℝ) * (m : ℝ) ^ 11 * (Real.log ((m : ℝ) + 2)) ^ 2 ≤
      4 * (130 : ℝ) ^ 13 *
        ((n : ℝ) * (d : ℝ) * (Real.log (X + 2)) ^ 2 + (n : ℝ) * X ^ 26) := by
    linarith [hterm_nd, hterm_nm]
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ C + 2 by linarith)
  linarith [htot, hmul]

/-- **Theorem `thm:linear-time-leverage-scores` (`main.tex:329-336, 355`) — fast rectangular matrix
multiplication stage**: there is an absolute constant `C > 0` such that for all `n ≥ d ≥ 1`,
full-column-rank `A : Matrix (Fin n) (Fin d) ℝ`, `ε, δ ∈ (0, 1)`, and any `(1 ± ε / 4)` spectral
approximation `Q̃` of `Aᵀ * A`, there is a verified straight-line algorithm
`alg : MatMulAlgorithm n d m` (`m = O(ε⁻² log(n / δ))`) computing `A * R` (`R = √(Q̃⁻¹) * Gᵀ`) and
row squared norms `(1 / m) ‖(A * R) i‖₂²` in
`O(nd) polylog(ε⁻¹ log(n / δ)) + O(n) poly(ε⁻¹ log(n / δ))` real field operations, outputting
`(1 ± ε)`-approximate leverage scores of `A` with probability at least `1 - δ`. -/
theorem linear_time_leverage_scores_of_embedding :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (_hd : 1 ≤ d) (_hdn : d ≤ n)
      {A : Matrix (Fin n) (Fin d) ℝ} (_hA : (Aᵀ * A).PosDef)
      {ε δ : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1)
      {Qtilde : Matrix (Fin d) (Fin d) ℝ} (_hQlo : IsApproxLoewner (ε / 4) Qtilde (Aᵀ * A)),
      let m : ℕ := max 1 ⌈128 * ε ^ (-2 : ℤ) * Real.log (4 * (n : ℝ) / δ)⌉₊
      ∃ (alg : MatMulAlgorithm n d m),
        (1 - δ ≤ (gaussianMatMeasure m d).real {G : Matrix (Fin m) (Fin d) ℝ |
          ∀ i : Fin n,
            let Y := decodeMat (alg.prog.eval (encodeMatPair A (CFC.sqrt Qtilde⁻¹ * Gᵀ)))
            IsApproxScalar ε ((Y i ⬝ᵥ Y i) / (m : ℝ)) (leverageScore A i)}) ∧
        ((alg.prog.numOps + 2 * n * m : ℕ) : ℝ) ≤
          C * ((n : ℝ) * (d : ℝ) * (Real.log (ε⁻¹ * Real.log (4 * (n : ℝ) / δ) + 2)) ^ 2 +
            (n : ℝ) * (ε⁻¹ * Real.log (4 * (n : ℝ) / δ)) ^ 26) := by
  rcases fast_rectangular_matmul with ⟨C, hCpos, hrect⟩
  refine ⟨(C + 2) * (4 * (130 : ℝ) ^ 13), by positivity, ?_⟩
  intro n d hd hdn A hA ε δ hε0 hε1 hδ0 hδ1 Qtilde hQlo m
  have hn : 1 ≤ n := le_trans hd hdn
  have hm1 : 1 ≤ m := le_max_left 1 _
  rcases hrect n d m hd hdn hm1 with ⟨alg, halg_ops⟩
  refine ⟨alg, ?_, rect_matmul_leverage_cost_bound hn hm1 hε0 hε1 hδ0 hδ1 rfl hCpos halg_ops⟩
  have hε4_0 : 0 < ε / 4 := by linarith
  have hε4_1 : ε / 4 < 1 := by linarith
  have hm_ge : 8 * (ε / 4) ^ (-2 : ℤ) * Real.log (2 * (n : ℝ) / δ) ≤ (m : ℝ) := by
    have h1 : (ε / 4) ^ (-2 : ℤ) = 16 * ε ^ (-2 : ℤ) := by
      rw [_root_.zpow_neg, _root_.zpow_neg, zpow_ofNat, zpow_ofNat]
      field_simp [hε0.ne']; ring
    have hlog_le : Real.log (2 * (n : ℝ) / δ) ≤ Real.log (4 * (n : ℝ) / δ) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hδ0 hδ0]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hstep : 8 * (ε / 4) ^ (-2 : ℤ) * Real.log (2 * (n : ℝ) / δ) ≤
        128 * ε ^ (-2 : ℤ) * Real.log (4 * (n : ℝ) / δ) := by
      rw [h1]
      have hε2_nn : 0 ≤ ε ^ (-2 : ℤ) := by rw [_root_.zpow_neg, zpow_ofNat]; positivity
      have := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 128 * ε ^ (-2 : ℤ) by positivity)
      linarith
    exact le_trans hstep (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _)))
  have hjl := gaussian_johnson_lindenstrauss (n := n) (d := d) (m := m) hm1 hε4_0 hε4_1 hδ0
    hm_ge (fun i ↦ CFC.sqrt Qtilde⁻¹ *ᵥ A i)
  have hsub : {G : Matrix (Fin m) (Fin d) ℝ |
      ∀ i : Fin n, IsApproxScalar (ε / 4)
        (((G *ᵥ (CFC.sqrt Qtilde⁻¹ *ᵥ A i)) ⬝ᵥ (G *ᵥ (CFC.sqrt Qtilde⁻¹ *ᵥ A i))) / (m : ℝ))
        ((CFC.sqrt Qtilde⁻¹ *ᵥ A i) ⬝ᵥ (CFC.sqrt Qtilde⁻¹ *ᵥ A i))} ⊆
      {G : Matrix (Fin m) (Fin d) ℝ | ∀ i : Fin n,
        let Y := decodeMat (alg.prog.eval (encodeMatPair A (CFC.sqrt Qtilde⁻¹ * Gᵀ)))
        IsApproxScalar ε ((Y i ⬝ᵥ Y i) / (m : ℝ)) (leverageScore A i)} := by
    intro G hG i
    have happrox := approx_quad_of_loewner_and_jl hA hε0 hε1 hQlo hG i
    dsimp only
    rw [alg.correct]
    exact happrox
  exact le_trans hjl (measureReal_mono hsub)

/-- **End-to-end `thm:linear-time-leverage-scores` (`main.tex:329-336`)**:
Combining boosted CountSketch (`L = max 1 ⌈16 log(2 / δ)⌉₊` trials) with fast rectangular matrix
multiplication (`FastMatMul.fast_rectangular_matmul`), outputs `(1 ± ε)`-approximate leverage
scores of `A` simultaneously for all `i : Fin n` with probability at least `1 - δ`. The total
arithmetic operation count explicitly tracks all three stages:
1. `2 * L * nnz A` (applying `L` CountSketches, `O(nd)` for constant `δ` and `O(nnz(A) log(1/δ))`
   in general),
2. `alg.prog.numOps + 2 * n * m ≤ C * (nd * (log(ε⁻¹ log(4 n / δ) + 2))² +`
   `n * (ε⁻¹ log(4 n / δ))^26)` (fast rectangular `A * R` multiplication and row squared norms),
3. `sketchGramAndProjOps d s L m ≤ 10^5 * (d * ε⁻¹ * (log(4 n / δ) + 1))^4` (`d`-only Gram/median/
   square-root/projection stage). -/
theorem linear_time_leverage_scores :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (_hd : 1 ≤ d) (_hdn : d ≤ n)
      {A : Matrix (Fin n) (Fin d) ℝ} (_hA : (Aᵀ * A).PosDef)
      {ε δ : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1),
      let ε₀ : ℝ := ε / 16
      let s : ℕ := max 1 ⌈8 * (d : ℝ) ^ 2 / ε₀ ^ 2⌉₊
      let L : ℕ := max 1 ⌈16 * Real.log (2 / δ)⌉₊
      let hL : 1 ≤ L := le_max_left 1 _
      let m : ℕ := max 1 ⌈128 * ε ^ (-2 : ℤ) * Real.log (4 * (n : ℝ) / δ)⌉₊
      let μ := (countSketchMultiMeasure n s L).prod (gaussianMatMeasure m d)
      let Qtilde : (Fin L → (Fin n → Fin s) × (Fin n → Bool)) → Matrix (Fin d) (Fin d) ℝ :=
        fun ω ↦
          let G : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ ↦
            (countSketchMatrix (ω ℓ).1 (ω ℓ).2 * A)ᵀ * (countSketchMatrix (ω ℓ).1 (ω ℓ).2 * A)
          G (psdMedianIdx hL G ε₀)
      ∃ (alg : MatMulAlgorithm n d m),
        IsProbabilityMeasure μ ∧
        1 - δ ≤ μ.real {p | ∀ i : Fin n,
          let Y := decodeMat (alg.prog.eval (encodeMatPair A (CFC.sqrt (Qtilde p.1)⁻¹ * p.2ᵀ)))
          IsApproxScalar ε ((Y i ⬝ᵥ Y i) / (m : ℝ)) (leverageScore A i)} ∧
        ((2 * L * nnz A + (alg.prog.numOps + 2 * n * m) +
            sketchGramAndProjOps d s L m : ℕ) : ℝ) ≤
          2 * (L : ℝ) * (nnz A : ℝ) +
          C * ((n : ℝ) * (d : ℝ) * (Real.log (ε⁻¹ * Real.log (4 * (n : ℝ) / δ) + 2)) ^ 2 +
            (n : ℝ) * (ε⁻¹ * Real.log (4 * (n : ℝ) / δ)) ^ 26) +
          (10 : ℝ) ^ 5 * ((d : ℝ) * ε⁻¹ * (Real.log (4 * (n : ℝ) / δ) + 1)) ^ 4 := by
  rcases fast_rectangular_matmul with ⟨C, hCpos, hrect⟩
  refine ⟨(C + 2) * (4 * (130 : ℝ) ^ 13), by positivity, ?_⟩
  intro n d hd hdn A hA ε δ hε0 hε1 hδ0 hδ1 ε₀ s L hL m μ Qtilde
  have hn : 1 ≤ n := le_trans hd hdn
  have hm1 : 1 ≤ m := le_max_left 1 _
  rcases hrect n d m hd hdn hm1 with ⟨alg, halg_ops⟩
  have hfast := fast_leverage_scores hn hd hA hε0 hε1 hδ0 hδ1
  have hgram := sketchGramAndProjOps_bound hn hd hε0 hε1 hδ0 hδ1
  have hmul_ops := rect_matmul_leverage_cost_bound hn hm1 hε0 hε1 hδ0 hδ1 rfl hCpos halg_ops
  refine ⟨alg, hfast.1, ?_, ?_⟩
  · have heq :
        {p : (Fin L → (Fin n → Fin s) × (Fin n → Bool)) × Matrix (Fin m) (Fin d) ℝ |
          ∀ i : Fin n,
            let Y := decodeMat (alg.prog.eval (encodeMatPair A (CFC.sqrt (Qtilde p.1)⁻¹ * p.2ᵀ)))
            IsApproxScalar ε ((Y i ⬝ᵥ Y i) / (m : ℝ)) (leverageScore A i)} =
        {p | ∀ i : Fin n,
          IsApproxScalar ε (sketchJLLeverageScores A (Qtilde p.1) p.2 i) (leverageScore A i)} := by
      ext p
      simp only [Set.mem_ofPred_eq, alg.correct]
      rfl
    rw [heq]
    exact hfast.2.1
  · push_cast at hmul_ops ⊢
    linarith [hmul_ops, hgram]

end Papers.arxiv_2501_01801

end
