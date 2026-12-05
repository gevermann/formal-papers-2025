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

public import Papers.arxiv_2501_01801.FastMatMul
public import Papers.arxiv_2501_01801.FixedPointAndStreaming
public import Papers.arxiv_2501_01801.ApproxQuadraticPrelims
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries for Algorithm 3 (`alg:john-ellipsoid`) and Theorem `thm:john-ellipsoid-algorithm`

This module provides deterministic algebraic, spectral, batched-JL, counterexample, and runtime
building blocks for **Algorithm 3 (`alg:john-ellipsoid`, `main.tex:567-585`)** and
**Theorem `thm:john-ellipsoid-algorithm` (`main.tex:362-369`)**:

- `lazy_reset_unweighted_counterexample`: Case-1 counterexample showing that omitting the initial
  block weight factor `w̃^(0)_i` in Line 578 of Algorithm 3 violates
  `P ⊆ √d • Q` even with exact (zero-error) quadratic evaluations.
- Loewner and John-ellipsoid stability lemmas (`weightedGram_loewner_of_weight_bounds`,
  `isApproxLoewner_trans_weights`, `isApproxScalar_lazy_step`, `pow_one_add_div_le`,
  `isApproxLoewner_sum_smul`, `isApproxJohnEllipsoid_of_loewner_avg`).
- Batched JL reset matrix `stackResetMat` and exact row-norm extraction from any verified
  `MatMulAlgorithm n d (T * m)` (`mul_stackResetMat_row_norm_sq`).
- Runtime combination bounds for both the exact deterministic fallback (`lazy_fallback_ops_bound`)
  and the main fast-matrix-multiplication regime (`lazy_main_ops_bound`).
-/

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2501_01801

public section

/-! ### Section 1: Case-1 counterexample for unweighted Line 578 reset in Algorithm 3 -/

/-- Case-1 counterexample for Algorithm 3 Line 578 (`main.tex:578`): omitting the initial block
weight factor `w̃^(0)_i = d / n` in `w̃^(b,t)_i = ∏_{t'=1}^t (1/m) ‖e_iᵀ A (Q̃^(t'-1))⁻¹/² G‖_2²`
fails even with exact (zero-error) quadratic forms on the `2 × 1` full-column-rank matrix
`A = !![1; 1]`: starting from `w̃^(0) = (1/2, 1/2)` gives `Q̃^(0) = !![1]`, so the unweighted
product yields `w̃^(1, 1) = (1, 1)` and `Aᵀ diag(w̃^(1, 1)) A = !![2]`, violating
`polytope A ⊆ √1 • quadEllipsoid !![2]` at `x = (1)`. -/
theorem lazy_reset_unweighted_counterexample :
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let w0 : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / (2 : ℝ)
    let Q0 : Matrix (Fin 1) (Fin 1) ℝ := weightedGram A w0
    let w1_unweighted : Fin 2 → ℝ := fun i ↦ A i ⬝ᵥ (Q0⁻¹ *ᵥ A i)
    let Q_out : Matrix (Fin 1) (Fin 1) ℝ := weightedGram A w1_unweighted
    (Aᵀ * A).PosDef ∧ ∀ ε : ℝ, 0 < ε → ¬ IsApproxJohnEllipsoid A ε Q_out := by
  intro A w0 Q0 w1_unweighted Q_out
  have hAA : Aᵀ * A = !![(2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hApd : (Aᵀ * A).PosDef := by
    rw [hAA, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hq : star x ⬝ᵥ (!![(2 : ℝ)] *ᵥ x) = 2 * (x 0) ^ 2 := by
      simp [Matrix.mulVec, dotProduct, sq]; ring
    rw [hq]; positivity
  have hQ0 : Q0 = 1 := by
    ext i j; fin_cases i; fin_cases j
    dsimp only [Q0]
    rw [weightedGram_eq, Matrix.mul_assoc, Matrix.mul_apply]
    simp [A, w0, Matrix.diagonal_mul, Fin.sum_univ_two]; norm_num
  have hw1 : w1_unweighted = fun _ ↦ (1 : ℝ) := by
    funext i; dsimp only [w1_unweighted]; rw [hQ0, inv_one]
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
  have hQout : Q_out = !![(2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j
    dsimp only [Q_out]
    rw [hw1, weightedGram_eq, Matrix.mul_assoc, Matrix.mul_apply]
    simp [A, Fin.sum_univ_two]; norm_num
  refine ⟨hApd, fun ε _ hjohn ↦ ?_⟩
  rw [isApproxJohnEllipsoid_iff] at hjohn
  have hmemP : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ polytope A := by
    rw [mem_polytope_iff]; intro i; fin_cases i <;> simp [A, dotProduct]
  have hmemQ := hjohn.2 hmemP
  rw [Nat.cast_one, Real.sqrt_one, mem_smul_quadEllipsoid_iff zero_lt_one] at hmemQ
  rw [hQout] at hmemQ
  have hq : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (!![(2 : ℝ)] *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) = 2 := by
    simp [Matrix.mulVec, dotProduct]
  linarith

/-! ### Section 2: Loewner, scalar approximation, and John-ellipsoid stability lemmas -/

private theorem isHermitian_smul_real {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (c : ℝ) : (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM]

/-- Monotonicity of `weightedGram` under pointwise two-sided weight bounds. -/
theorem weightedGram_loewner_of_weight_bounds {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {v w : Fin n → ℝ} {c₁ c₂ : ℝ}
    (hlo : ∀ i, c₁ * v i ≤ w i) (hhi : ∀ i, w i ≤ c₂ * v i) :
    c₁ • weightedGram A v ≤ weightedGram A w ∧
    weightedGram A w ≤ c₂ • weightedGram A v := by
  have hsym : ∀ u : Fin n → ℝ, (weightedGram A u).IsHermitian := fun u ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, weightedGram_eq]
    simp [Matrix.mul_assoc]
  constructor
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hsym w).sub (isHermitian_smul_real (hsym v) c₁), fun x ↦ ?_⟩
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, sub_nonneg, quadForm_weightedGram, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_smul_real (hsym v) c₂).sub (hsym w), fun x ↦ ?_⟩
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, sub_nonneg, quadForm_weightedGram, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)

/-- Exponential/Bernoulli bounds for `T`-step JL drift: for `ε ∈ (0, 1)`, `1 ≤ T`, and `t ≤ T`,
`1 - ε / 80 ≤ (1 - ε / (80 * T))^t` and `(1 + ε / (80 * T))^t ≤ 1 + ε / 60`. -/
theorem pow_one_add_div_le {T t : ℕ} (hT : 1 ≤ T) (ht : t ≤ T) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - ε / 80 ≤ (1 - ε / (80 * (T : ℝ))) ^ t ∧
    (1 + ε / (80 * (T : ℝ))) ^ t ≤ 1 + ε / 60 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have ht_le : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hstep_pos : 0 < ε / (80 * (T : ℝ)) := by positivity
  have hstep_le : ε / (80 * (T : ℝ)) ≤ ε / 80 :=
    div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
  constructor
  · have hbern : 1 + (t : ℝ) * (-(ε / (80 * (T : ℝ)))) ≤ (1 + -(ε / (80 * (T : ℝ)))) ^ t :=
      one_add_mul_le_pow (by linarith) t
    have hsub : 1 + -(ε / (80 * (T : ℝ))) = 1 - ε / (80 * (T : ℝ)) := by ring
    rw [hsub] at hbern
    have hmul : (t : ℝ) * (ε / (80 * (T : ℝ))) ≤ ε / 80 := by
      have : (t : ℝ) * (ε / (80 * (T : ℝ))) ≤ (T : ℝ) * (ε / (80 * (T : ℝ))) :=
        mul_le_mul_of_nonneg_right ht_le hstep_pos.le
      have hsimp : (T : ℝ) * (ε / (80 * (T : ℝ))) = ε / 80 := by field_simp [hTpos.ne']
      linarith
    linarith [
      show 1 + (t : ℝ) * (-(ε / (80 * (T : ℝ)))) = 1 - (t : ℝ) * (ε / (80 * (T : ℝ))) by ring]
  · have h1 : (1 + ε / (80 * (T : ℝ))) ^ t ≤ (1 + ε / (80 * (T : ℝ))) ^ T :=
      pow_le_pow_right₀ (by linarith) ht
    have h2 : 1 + ε / (80 * (T : ℝ)) ≤ Real.exp (ε / (80 * (T : ℝ))) := by
      linarith [Real.add_one_le_exp (ε / (80 * (T : ℝ)))]
    have h3 : (1 + ε / (80 * (T : ℝ))) ^ T ≤ Real.exp (ε / 80) := by
      calc (1 + ε / (80 * (T : ℝ))) ^ T
          ≤ (Real.exp (ε / (80 * (T : ℝ)))) ^ T := pow_le_pow_left₀ (by linarith) h2 T
        _ = Real.exp ((T : ℝ) * (ε / (80 * (T : ℝ)))) := (Real.exp_nat_mul _ T).symm
        _ = Real.exp (ε / 80) := by congr 1; field_simp [hTpos.ne']
    have h4 : Real.exp (ε / 80) ≤ 1 + ε / 60 := by
      have hq := Real.exp_bound (x := ε / 80) (n := 2)
        (by rw [abs_of_pos (by positivity)]; linarith) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at hq
      have hle := (abs_sub_le_iff.mp hq).1
      rw [abs_of_pos (by positivity)] at hle
      have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [hfac] at hle
      nlinarith
    exact le_trans (le_trans h1 h3) h4

/-- Combining `IsApproxLoewner (ε / 80) Q (weightedGram A v)` with weight drift
`(1 - ε / 80) v ≤ w ≤ (1 + ε / 60) v` yields `IsApproxLoewner (ε / 30) Q (weightedGram A w)`. -/
theorem isApproxLoewner_trans_weights {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} {v w : Fin n → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hv : ∀ i, 0 ≤ v i) (hQ : IsApproxLoewner (ε / 80) Q (weightedGram A v))
    (hlo : ∀ i, (1 - ε / 80) * v i ≤ w i) (hhi : ∀ i, w i ≤ (1 + ε / 60) * v i) :
    IsApproxLoewner (ε / 30) Q (weightedGram A w) := by
  have hQ' := (isApproxLoewner_iff.mp hQ)
  have hwg := weightedGram_loewner_of_weight_bounds A hlo hhi
  have hQsym : Q.IsHermitian := by
    have h := (Matrix.le_iff.mp hQ'.1).1
    have hsym_v : (weightedGram A v).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, weightedGram_eq]
      simp [Matrix.mul_assoc]
    have hadd := h.add (isHermitian_smul_real hsym_v (1 - ε / 80))
    simpa [sub_add_cancel] using hadd
  have hsym_w : (weightedGram A w).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, weightedGram_eq]
    simp [Matrix.mul_assoc]
  rw [isApproxLoewner_iff]
  constructor
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hQsym.sub (isHermitian_smul_real hsym_w (1 - ε / 30)), fun x ↦ ?_⟩
    have h1 := (Matrix.le_iff.mp hQ'.1).dotProduct_mulVec_nonneg x
    have h2 := (Matrix.le_iff.mp hwg.2).dotProduct_mulVec_nonneg x
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, sub_nonneg] at h1 h2 ⊢
    have hqv_nn : 0 ≤ x ⬝ᵥ (weightedGram A v *ᵥ x) := by
      rw [quadForm_weightedGram]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (sq_nonneg _)
    have hc : (1 - ε / 30) * (1 + ε / 60) ≤ 1 - ε / 80 := by nlinarith
    calc (1 - ε / 30) * (x ⬝ᵥ (weightedGram A w *ᵥ x))
        ≤ (1 - ε / 30) * ((1 + ε / 60) * (x ⬝ᵥ (weightedGram A v *ᵥ x))) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = ((1 - ε / 30) * (1 + ε / 60)) * (x ⬝ᵥ (weightedGram A v *ᵥ x)) := by ring
      _ ≤ (1 - ε / 80) * (x ⬝ᵥ (weightedGram A v *ᵥ x)) := mul_le_mul_of_nonneg_right hc hqv_nn
      _ ≤ x ⬝ᵥ (Q *ᵥ x) := h1
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_smul_real hsym_w (1 + ε / 30)).sub hQsym, fun x ↦ ?_⟩
    have h1 := (Matrix.le_iff.mp hQ'.2).dotProduct_mulVec_nonneg x
    have h2 := (Matrix.le_iff.mp hwg.1).dotProduct_mulVec_nonneg x
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, sub_nonneg] at h1 h2 ⊢
    have hqv_nn : 0 ≤ x ⬝ᵥ (weightedGram A v *ᵥ x) := by
      rw [quadForm_weightedGram]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (sq_nonneg _)
    have hc : 1 + ε / 80 ≤ (1 + ε / 30) * (1 - ε / 80) := by nlinarith
    calc x ⬝ᵥ (Q *ᵥ x)
        ≤ (1 + ε / 80) * (x ⬝ᵥ (weightedGram A v *ᵥ x)) := h1
      _ ≤ ((1 + ε / 30) * (1 - ε / 80)) * (x ⬝ᵥ (weightedGram A v *ᵥ x)) :=
          mul_le_mul_of_nonneg_right hc hqv_nn
      _ = (1 + ε / 30) * ((1 - ε / 80) * (x ⬝ᵥ (weightedGram A v *ᵥ x))) := by ring
      _ ≤ (1 + ε / 30) * (x ⬝ᵥ (weightedGram A w *ᵥ x)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)

/-- One lazy-reset weight step `w_i * r` is a `(1 ± ε / 20)`-approximation to
`leverageScore (√W A) i` whenever `Q = (1 ± ε / 30) (Aᵀ W A)` and
`r = (1 ± ε / 80) (a_iᵀ Q⁻¹ a_i)`. -/
theorem isApproxScalar_lazy_step {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} {w : Fin n → ℝ} {ε r : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hw_nn : ∀ i, 0 ≤ w i) (hW_pd : (weightedGram A w).PosDef)
    (hQ : IsApproxLoewner (ε / 30) Q (weightedGram A w)) (i : Fin n)
    (hr : IsApproxScalar (ε / 80) r (A i ⬝ᵥ (Q⁻¹ *ᵥ A i))) :
    IsApproxScalar (ε / 20) (w i * r)
      (leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w j)) * A) i) := by
  have hinv := hQ.inv_bounds (by linarith) (by linarith) hW_pd
  have hinv_lo := (Matrix.le_iff.mp hinv.2.1).dotProduct_mulVec_nonneg (A i)
  have hinv_hi := (Matrix.le_iff.mp hinv.2.2).dotProduct_mulVec_nonneg (A i)
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_trivial, sub_nonneg] at hinv_lo hinv_hi
  have htau_eq : leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w j)) * A) i =
      w i * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i)) := by
    rw [leverageScore_weighted A hw_nn i, Matrix.covariancePseudoInverse_of_posDef hW_pd]
  have hqW_nn : 0 ≤ A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i) := by
    simpa using hW_pd.inv.posSemidef.dotProduct_mulVec_nonneg (A i)
  have hr' := isApproxScalar_iff.mp hr
  rw [isApproxScalar_iff, htau_eq]
  have h1p30 : 0 < 1 + ε / 30 := by linarith
  have h1m30 : 0 < 1 - ε / 30 := by linarith
  have hc_lo : 1 - ε / 20 ≤ (1 - ε / 80) * (1 + ε / 30)⁻¹ := by
    rw [le_mul_inv_iff₀ h1p30]; nlinarith
  have hc_hi : (1 + ε / 80) * (1 - ε / 30)⁻¹ ≤ 1 + ε / 20 := by
    rw [mul_inv_le_iff₀ h1m30]; nlinarith
  constructor
  · have hq : (1 - ε / 20) * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i)) ≤ r := by
      calc (1 - ε / 20) * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i))
          ≤ ((1 - ε / 80) * (1 + ε / 30)⁻¹) * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i)) :=
            mul_le_mul_of_nonneg_right hc_lo hqW_nn
        _ = (1 - ε / 80) * ((1 + ε / 30)⁻¹ * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i))) := by ring
        _ ≤ (1 - ε / 80) * (A i ⬝ᵥ (Q⁻¹ *ᵥ A i)) :=
            mul_le_mul_of_nonneg_left hinv_lo (by linarith)
        _ ≤ r := hr'.1
    calc (1 - ε / 20) * (w i * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i)))
        = w i * ((1 - ε / 20) * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i))) := by ring
      _ ≤ w i * r := mul_le_mul_of_nonneg_left hq (hw_nn i)
  · have hq : r ≤ (1 + ε / 20) * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i)) := by
      calc r ≤ (1 + ε / 80) * (A i ⬝ᵥ (Q⁻¹ *ᵥ A i)) := hr'.2
        _ ≤ (1 + ε / 80) * ((1 - ε / 30)⁻¹ * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i))) :=
            mul_le_mul_of_nonneg_left hinv_hi (by linarith)
        _ = ((1 + ε / 80) * (1 - ε / 30)⁻¹) * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i)) := by ring
        _ ≤ (1 + ε / 20) * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i)) :=
            mul_le_mul_of_nonneg_right hc_hi hqW_nn
    calc w i * r ≤ w i * ((1 + ε / 20) * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i))) :=
          mul_le_mul_of_nonneg_left hq (hw_nn i)
      _ = (1 + ε / 20) * (w i * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i))) := by ring

/-- Positive scalar multiples of finite sums preserve `IsApproxLoewner η`. -/
theorem isApproxLoewner_sum_smul {ι : Type*} [Fintype ι] {d : ℕ} {η c : ℝ} (hc : 0 ≤ c)
    {Q R : ι → Matrix (Fin d) (Fin d) ℝ} (hRsym : ∀ i : ι, (R i).IsHermitian)
    (hQR : ∀ i : ι, IsApproxLoewner η (Q i) (R i)) :
    IsApproxLoewner η (c • ∑ i : ι, Q i) (c • ∑ i : ι, R i) := by
  have hQsym : ∀ i : ι, (Q i).IsHermitian := fun i ↦ by
    have h1 := (Matrix.le_iff.mp (isApproxLoewner_iff.mp (hQR i)).1).1
    have hadd := h1.add (isHermitian_smul_real (hRsym i) (1 - η))
    simpa [sub_add_cancel] using hadd
  have hsumQ : (∑ i : ι, Q i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hQsym i
  have hsumR : (∑ i : ι, R i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hRsym i
  rw [isApproxLoewner_iff]
  constructor
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_smul_real hsumQ c).sub
      (isHermitian_smul_real (isHermitian_smul_real hsumR c) (1 - η)), fun x ↦ ?_⟩
    have hpt : ∀ i : ι, (1 - η) * (x ⬝ᵥ (R i *ᵥ x)) ≤ x ⬝ᵥ (Q i *ᵥ x) := fun i ↦ by
      have h := (Matrix.le_iff.mp (isApproxLoewner_iff.mp (hQR i)).1).dotProduct_mulVec_nonneg x
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, star_trivial, sub_nonneg] using h
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, sub_nonneg, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hc
    simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hmul
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_smul_real (isHermitian_smul_real hsumR c) (1 + η)).sub
      (isHermitian_smul_real hsumQ c), fun x ↦ ?_⟩
    have hpt : ∀ i : ι, x ⬝ᵥ (Q i *ᵥ x) ≤ (1 + η) * (x ⬝ᵥ (R i *ᵥ x)) := fun i ↦ by
      have h := (Matrix.le_iff.mp (isApproxLoewner_iff.mp (hQR i)).2).dotProduct_mulVec_nonneg x
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, star_trivial, sub_nonneg] using h
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, sub_nonneg, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hc
    simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hmul

/-- Rescaling an averaged approximate quadratic `Qavg = (1 ± ε / 30) Qbar` by `(1 + ε / 30)⁻¹`
turns an `(ε / 4)`-approximate John ellipsoid `Qbar` into an `ε`-approximate John ellipsoid
`Qhat = (1 + ε / 30)⁻¹ • Qavg` (computed in `O(B T d^2)` ops without forming `Aᵀ W̃ A`). -/
theorem isApproxJohnEllipsoid_of_loewner_avg {n d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin n) (Fin d) ℝ) {Qavg Qbar : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hQbar_pd : Qbar.PosDef)
    (hJohn : IsApproxJohnEllipsoid A (ε / 4) Qbar)
    (hLoew : IsApproxLoewner (ε / 30) Qavg Qbar) :
    let Qhat : Matrix (Fin d) (Fin d) ℝ := (1 + ε / 30)⁻¹ • Qavg
    Qhat.PosDef ∧ IsApproxJohnEllipsoid A ε Qhat := by
  intro Qhat
  have h1p : 0 < 1 + ε / 30 := by linarith
  have h1m : 0 < 1 - ε / 30 := by linarith
  have hQavg_pd : Qavg.PosDef := (hLoew.inv_bounds (by linarith) (by linarith) hQbar_pd).1
  have hQhat_pd : Qhat.PosDef := hQavg_pd.smul (inv_pos.mpr h1p)
  have hLoew' := isApproxLoewner_iff.mp hLoew
  have hquad_bounds : ∀ x : Fin d → ℝ,
      ((1 - ε / 30) / (1 + ε / 30)) * (x ⬝ᵥ (Qbar *ᵥ x)) ≤ x ⬝ᵥ (Qhat *ᵥ x) ∧
      x ⬝ᵥ (Qhat *ᵥ x) ≤ x ⬝ᵥ (Qbar *ᵥ x) := fun x ↦ by
    have hlo := (Matrix.le_iff.mp hLoew'.1).dotProduct_mulVec_nonneg x
    have hhi := (Matrix.le_iff.mp hLoew'.2).dotProduct_mulVec_nonneg x
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, sub_nonneg] at hlo hhi
    have hqhat : x ⬝ᵥ (Qhat *ᵥ x) = (1 + ε / 30)⁻¹ * (x ⬝ᵥ (Qavg *ᵥ x)) := by
      dsimp only [Qhat]; simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hqhat]
    constructor
    · rw [div_eq_mul_inv, mul_comm (1 - ε / 30), mul_assoc]
      exact mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr h1p.le)
    · calc (1 + ε / 30)⁻¹ * (x ⬝ᵥ (Qavg *ᵥ x))
          ≤ (1 + ε / 30)⁻¹ * ((1 + ε / 30) * (x ⬝ᵥ (Qbar *ᵥ x))) :=
            mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr h1p.le)
        _ = x ⬝ᵥ (Qbar *ᵥ x) := by field_simp [h1p.ne']
  rw [isApproxJohnEllipsoid_iff] at hJohn ⊢
  refine ⟨hQhat_pd, ?_, ?_⟩
  · intro x hx
    have hscale_pos : 0 < 1 / Real.sqrt (1 + ε) := by positivity
    rw [mem_smul_quadEllipsoid_iff hscale_pos] at hx
    have hqhat_le : x ⬝ᵥ (Qhat *ᵥ x) ≤ 1 / (1 + ε) := by
      have hsq : (1 / Real.sqrt (1 + ε)) ^ 2 = 1 / (1 + ε) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
      linarith [hx, hsq]
    have hqbar_le : x ⬝ᵥ (Qbar *ᵥ x) ≤ 1 / (1 + ε / 4) := by
      have hlo := (hquad_bounds x).1
      have hratio_pos : 0 < (1 - ε / 30) / (1 + ε / 30) := div_pos h1m h1p
      have h1 : x ⬝ᵥ (Qbar *ᵥ x) ≤ ((1 + ε / 30) / (1 - ε / 30)) * (x ⬝ᵥ (Qhat *ᵥ x)) := by
        have hmul := mul_le_mul_of_nonneg_left hlo (div_nonneg h1p.le h1m.le)
        have hcancel : (1 + ε / 30) / (1 - ε / 30) * ((1 - ε / 30) / (1 + ε / 30)) = 1 := by
          rw [div_mul_div_comm, mul_comm (1 + ε / 30)]
          exact div_self (mul_pos h1m h1p).ne'
        rw [← mul_assoc, hcancel, one_mul] at hmul
        exact hmul
      have h2 : ((1 + ε / 30) / (1 - ε / 30)) * (1 / (1 + ε)) ≤ 1 / (1 + ε / 4) := by
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hqhat_le (by positivity)) h2)
    have hscale4_pos : 0 < 1 / Real.sqrt (1 + ε / 4) := by positivity
    refine hJohn.1 ?_
    rw [mem_smul_quadEllipsoid_iff hscale4_pos]
    have hsq : (1 / Real.sqrt (1 + ε / 4)) ^ 2 = 1 / (1 + ε / 4) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    linarith
  · intro x hx
    have hmem := hJohn.2 hx
    have hd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      positivity
    rw [mem_smul_quadEllipsoid_iff hd_pos] at hmem ⊢
    exact le_trans (hquad_bounds x).2 hmem

/-! ### Section 3: Batched JL reset matrix and fast rectangular matrix multiplication extraction -/

/-- Horizontally stacked `d × (T * m)` reset matrix
`R = [(Q̃^(0))⁺^{1/2} (G^(0))ᵀ, ..., (Q̃^(T-1))⁺^{1/2} (G^(T-1))ᵀ]` (Line 577 of Algorithm 3). -/
noncomputable def stackResetMat {d T m : ℕ}
    (Q : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (G : Fin T → Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin (T * m)) ℝ :=
  fun j col ↦
    let tr := finProdFinEquiv.symm col
    ((CFC.sqrt (Q tr.1).covariancePseudoInverse)ᵀ * (G tr.1)ᵀ) j tr.2

/-- Exact entry identity: for any verified `alg : MatMulAlgorithm n d (T * m)` computing `A * R`,
entry `(i, finProdFinEquiv (t, r))` equals `(G t *ᵥ (√(Q t⁺) *ᵥ A i)) r`. -/
theorem mul_stackResetMat_entry {n d T m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (Q : Fin T → Matrix (Fin d) (Fin d) ℝ) (G : Fin T → Matrix (Fin m) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (T * m)) (i : Fin n) (t : Fin T) (r : Fin m) :
    decodeMat (alg.prog.eval (encodeMatPair A (stackResetMat Q G))) i (finProdFinEquiv (t, r)) =
      (G t *ᵥ (CFC.sqrt (Q t).covariancePseudoInverse *ᵥ A i)) r := by
  rw [alg.correct A (stackResetMat Q G), Matrix.mul_apply]
  have hcol : ∀ j : Fin d,
      stackResetMat Q G j (finProdFinEquiv (t, r)) =
        ∑ c : Fin d, CFC.sqrt (Q t).covariancePseudoInverse c j * G t r c := fun j ↦ by
    unfold stackResetMat
    rw [Equiv.symm_apply_apply, Matrix.mul_apply]
    simp [Matrix.transpose_apply]
  simp_rw [hcol, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact row-norm-squared extraction from any verified `MatMulAlgorithm n d (T * m)` on
`A * stackResetMat Q G`. -/
theorem mul_stackResetMat_row_norm_sq {n d T m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (Q : Fin T → Matrix (Fin d) (Fin d) ℝ) (G : Fin T → Matrix (Fin m) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (T * m)) (i : Fin n) (t : Fin T) :
    (∑ r : Fin m,
        (decodeMat (alg.prog.eval (encodeMatPair A (stackResetMat Q G))) i
          (finProdFinEquiv (t, r))) ^ 2) =
      (G t *ᵥ (CFC.sqrt (Q t).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
        (G t *ᵥ (CFC.sqrt (Q t).covariancePseudoInverse *ᵥ A i)) := by
  simp_rw [mul_stackResetMat_entry, dotProduct, sq]

/-! ### Section 4: Runtime combination bounds for Theorem `thm:john-ellipsoid-algorithm` -/

/-- Helper: `log n ≤ k * n ^ (1 / k)` for any `k > 0` and `n ≥ 1`. -/
theorem log_le_mul_rpow_inv {x k : ℝ} (hx : 0 < x) (hk : 0 < k) :
    Real.log x ≤ k * x ^ (1 / k) := by
  have h1 : Real.log (x ^ (1 / k)) ≤ x ^ (1 / k) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hk.le
  have hmul : k * ((1 / k) * Real.log x) = Real.log x := by field_simp [hk.ne']
  rw [hmul] at h2
  linarith

/-- Runtime bound in the deterministic fallback regime (`n < N0` or `(n : ℝ) ≤ ε⁻¹`):
exact deterministic `streaming_john_ellipsoid` uses `O_{N0}(n * (ε⁻¹ * (log n + 1))^50)` ops. -/
theorem lazy_fallback_ops_bound {n d N0 T_s : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcase : n < N0 ∨ (n : ℝ) ≤ ε⁻¹)
    (hTs_le : (T_s : ℝ) ≤ 5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) + 2) :
    ((T_s * (n * ((2 * T_s + 3) * (d * d) + 2 * T_s * d + T_s + 2) + 2 * d * d * d) +
        d * d : ℕ) : ℝ) ≤
      (40000 * ((N0 : ℝ) + 1) ^ 2) *
        ((n : ℝ) * (ε⁻¹ * (Real.log (n : ℝ) + 1)) ^ 50) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hεinv : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  have hL_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) (le_trans h1 hn2)
  set X : ℝ := ε⁻¹ * (Real.log (n : ℝ) + 1)
  have hX1 : 1 ≤ X := by dsimp only [X]; nlinarith
  have hlog2nd : Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    have hle : 2 * (n : ℝ) / (d : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hTs_X : (T_s : ℝ) ≤ 12 * X := by
    have h1 : 5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ 10 * X := by
      have := mul_le_mul_of_nonneg_left hlog2nd (show 0 ≤ 5 * ε⁻¹ by positivity)
      dsimp only [X]; nlinarith
    linarith
  have hd_le_NX : (d : ℝ) ≤ ((N0 : ℝ) + 1) * X := by
    rcases hcase with hlt | hle
    · have hdN : (d : ℝ) ≤ (N0 : ℝ) + 1 := by
        have : d ≤ N0 := by omega
        have : (d : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast this
        linarith
      calc (d : ℝ) ≤ (N0 : ℝ) + 1 := hdN
        _ = ((N0 : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((N0 : ℝ) + 1) * X := mul_le_mul_of_nonneg_left hX1 (by positivity)
    · have h1 : (d : ℝ) ≤ X := by dsimp only [X]; nlinarith
      calc (d : ℝ) ≤ 1 * X := by linarith
        _ ≤ ((N0 : ℝ) + 1) * X :=
          mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N0]) (by positivity)
  have hX4_le : X ^ 4 ≤ X ^ 50 := pow_le_pow_right₀ hX1 (by norm_num)
  have hX2_le : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have hX3_le : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have h1_le : (1 : ℝ) ≤ X ^ 4 := one_le_pow₀ hX1
  have hd2_le : (d : ℝ) ^ 2 ≤ ((N0 : ℝ) + 1) ^ 2 * X ^ 2 := by
    have := mul_le_mul hd_le_NX hd_le_NX (by positivity) (by positivity)
    nlinarith only [this]
  have hd3_le : (d : ℝ) ^ 3 ≤ (n : ℝ) * ((N0 : ℝ) + 1) ^ 2 * X ^ 2 := by
    have := mul_le_mul hdn_r hd2_le (by positivity) (by positivity)
    linarith only [this, show (d : ℝ) ^ 3 = (d : ℝ) * (d : ℝ) ^ 2 by ring]
  have hrow : ((2 * (T_s : ℝ) + 3) * ((d : ℝ) * (d : ℝ)) + 2 * (T_s : ℝ) * (d : ℝ) +
      (T_s : ℝ) + 2) ≤ (6 * (T_s : ℝ) + 5) * (d : ℝ) ^ 2 := by
    have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd1]
    have h1_sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd1]
    have hTs_nn : (0 : ℝ) ≤ (T_s : ℝ) := Nat.cast_nonneg _
    nlinarith only [hd_sq, h1_sq, hTs_nn]
  have hrow2 : (6 * (T_s : ℝ) + 5) * (d : ℝ) ^ 2 ≤ 77 * ((N0 : ℝ) + 1) ^ 2 * X ^ 3 := by
    have h1 : 6 * (T_s : ℝ) + 5 ≤ 77 * X := by linarith only [hTs_X, hX1]
    have := mul_le_mul h1 hd2_le (by positivity) (by positivity)
    linarith only [this, show 77 * X * (((N0 : ℝ) + 1) ^ 2 * X ^ 2) =
      77 * ((N0 : ℝ) + 1) ^ 2 * X ^ 3 by ring]
  have hterm1 : (T_s : ℝ) * ((n : ℝ) * ((2 * (T_s : ℝ) + 3) * ((d : ℝ) * (d : ℝ)) +
      2 * (T_s : ℝ) * (d : ℝ) + (T_s : ℝ) + 2)) ≤
      924 * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 4) := by
    have hinner : (n : ℝ) * ((2 * (T_s : ℝ) + 3) * ((d : ℝ) * (d : ℝ)) +
        2 * (T_s : ℝ) * (d : ℝ) + (T_s : ℝ) + 2) ≤
        (n : ℝ) * (77 * ((N0 : ℝ) + 1) ^ 2 * X ^ 3) :=
      mul_le_mul_of_nonneg_left (le_trans hrow hrow2) hn_pos.le
    have := mul_le_mul hTs_X hinner (by positivity) (by positivity)
    linarith only [this, show 12 * X * ((n : ℝ) * (77 * ((N0 : ℝ) + 1) ^ 2 * X ^ 3)) =
      924 * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 4) by ring]
  have hterm2 : (T_s : ℝ) * (2 * (d : ℝ) * (d : ℝ) * (d : ℝ)) ≤
      24 * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 4) := by
    have h1 : 2 * (d : ℝ) * (d : ℝ) * (d : ℝ) ≤ 2 * ((n : ℝ) * ((N0 : ℝ) + 1) ^ 2 * X ^ 2) := by
      linarith only [hd3_le, show (d : ℝ) ^ 3 = (d : ℝ) * (d : ℝ) * (d : ℝ) by ring]
    have h2 := mul_le_mul hTs_X h1 (by positivity) (by positivity)
    have h3 : 24 * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 3) ≤
        24 * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 4) := by gcongr
    linarith only [h2, h3, show 12 * X * (2 * ((n : ℝ) * ((N0 : ℝ) + 1) ^ 2 * X ^ 2)) =
      24 * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 3) by ring]
  have hterm3 : (d : ℝ) * (d : ℝ) ≤ ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 4) := by
    have h1 : (d : ℝ) ^ 2 ≤ (n : ℝ) * (((N0 : ℝ) + 1) ^ 2 * X ^ 2) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (n : ℝ) by linarith only [hn2])
        (show 0 ≤ ((N0 : ℝ) + 1) ^ 2 * X ^ 2 by positivity)
      linarith only [hd2_le, this]
    have h2 : ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 2) ≤
        ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 4) := by gcongr
    linarith only [h1, h2, show (d : ℝ) ^ 2 = (d : ℝ) * (d : ℝ) by ring,
      show (n : ℝ) * (((N0 : ℝ) + 1) ^ 2 * X ^ 2) =
        ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 2) by ring]
  have htot : (949 : ℝ) * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 4) ≤
      40000 * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 50) := by
    have h1 : (n : ℝ) * X ^ 4 ≤ (n : ℝ) * X ^ 50 := mul_le_mul_of_nonneg_left hX4_le hn_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 949 * ((N0 : ℝ) + 1) ^ 2 by positivity)
    have h3 : (0 : ℝ) ≤ ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 50) := by positivity
    have h4 := mul_le_mul_of_nonneg_right (show (949 : ℝ) ≤ 40000 by norm_num) h3
    calc (949 : ℝ) * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 4)
        ≤ 949 * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 50) := h2
      _ = 949 * (((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 50)) := by ring
      _ ≤ 40000 * (((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 50)) := h4
      _ = 40000 * ((N0 : ℝ) + 1) ^ 2 * ((n : ℝ) * X ^ 50) := by ring
  push_cast
  have hrew : (T_s : ℝ) * ((n : ℝ) * ((2 * (T_s : ℝ) + 3) * ((d : ℝ) * (d : ℝ)) +
      2 * (T_s : ℝ) * (d : ℝ) + (T_s : ℝ) + 2) + 2 * (d : ℝ) * (d : ℝ) * (d : ℝ)) +
      (d : ℝ) * (d : ℝ) =
      (T_s : ℝ) * ((n : ℝ) * ((2 * (T_s : ℝ) + 3) * ((d : ℝ) * (d : ℝ)) +
        2 * (T_s : ℝ) * (d : ℝ) + (T_s : ℝ) + 2)) +
      (T_s : ℝ) * (2 * (d : ℝ) * (d : ℝ) * (d : ℝ)) + (d : ℝ) * (d : ℝ) := by ring
  linarith only [hrew, hterm1, hterm2, hterm3, htot]

/-- Shared bound `T ≤ log n` and `1 ≤ log n` from `T ≤ c log n` and `c ≤ 1`. -/
private lemma lazy_T_le_log_n {n T : ℕ} {c : ℝ} (hn : 2 ≤ n) (hT : 1 ≤ T) (hc1 : c ≤ 1)
    (hT_logn : (T : ℝ) ≤ c * Real.log (n : ℝ)) :
    (T : ℝ) ≤ Real.log (n : ℝ) ∧ 1 ≤ Real.log (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hL_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hT_L : (T : ℝ) ≤ Real.log (n : ℝ) := by
    calc (T : ℝ) ≤ c * Real.log (n : ℝ) := hT_logn
      _ ≤ 1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hc1 hL_nn
      _ = Real.log (n : ℝ) := one_mul _
  exact ⟨hT_L, le_trans hT1 hT_L⟩

/-- Helper 1 for `lazy_main_ops_bound`: bounds the Algorithm 2 (`ApproxQuadratic`) cost. -/
private theorem lazy_main_aq_bound {n d B T : ℕ} {c C_aq ε aq_ops : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n) (hT : 1 ≤ T)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hCaq : 0 < C_aq) (hε0 : 0 < ε)
    (hT_logn : (T : ℝ) ≤ c * Real.log (n : ℝ))
    (hT_nd : (T : ℝ) ≤ (c / 2) * Real.log (2 * (n : ℝ) / (d : ℝ)) + 1)
    (hB_le : (B : ℝ) ≤ (82 / c) * ε⁻¹)
    (haq : aq_ops ≤ (B : ℝ) * ((T : ℝ) + 1) * (C_aq * ((n : ℝ) * (d : ℝ) +
      (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ)))) :
    let L := Real.log (n : ℝ)
    let L_nd := Real.log ((n : ℝ) / (d : ℝ))
    let L_log := Real.log (ε⁻¹ * L + 2)
    let Term1 := ε⁻¹ * (n : ℝ) * (d : ℝ) * (L_nd + L_log ^ 2 + 1)
    let Term3 := (n : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (matMulExponent + 1) * ε ^ (-3 : ℤ) * L ^ 2
    aq_ops ≤ (246 * C_aq / c) * Term1 + (42000000 * C_aq / c) * Term3 := by
  intro L L_nd L_log Term1 Term3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  obtain ⟨hT_L, hL1⟩ := lazy_T_le_log_n hn hT hc1 hT_logn
  have hLnd_nn : 0 ≤ L_nd := Real.log_nonneg ((one_le_div (by positivity)).mpr hdn_r)
  have hTp1_nd : (T : ℝ) + 1 ≤ 3 * (L_nd + 1) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hsplit : Real.log (2 * (n : ℝ) / (d : ℝ)) = Real.log 2 + L_nd := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
    have h1 : (c / 2) * Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ (1 / 2) * (1 + L_nd) := by
      rw [hsplit]
      have hpos : 0 ≤ Real.log 2 + L_nd := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
      calc (c / 2) * (Real.log 2 + L_nd)
          ≤ (1 / 2) * (Real.log 2 + L_nd) := mul_le_mul_of_nonneg_right (by linarith) hpos
        _ ≤ (1 / 2) * (1 + L_nd) := by linarith
    linarith
  have hTp1_L : (T : ℝ) + 1 ≤ 2 * L := by linarith
  have hL_40 : L ≤ 40 * (n : ℝ) ^ (1 / 40 : ℝ) := by
    simpa [one_div] using log_le_mul_rpow_inv hn_pos (show (0 : ℝ) < 40 by norm_num)
  have hn340_L : (n : ℝ) ^ (3 / 40 : ℝ) * L ≤ 40 * (n : ℝ) ^ (1 / 10 : ℝ) := by
    have hrpow : (n : ℝ) ^ (3 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) = (n : ℝ) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    calc (n : ℝ) ^ (3 / 40 : ℝ) * L
        ≤ (n : ℝ) ^ (3 / 40 : ℝ) * (40 * (n : ℝ) ^ (1 / 40 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_40 (Real.rpow_nonneg hn_pos.le _)
      _ = 40 * ((n : ℝ) ^ (3 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ)) := by ring
      _ = 40 * (n : ℝ) ^ (1 / 10 : ℝ) := by rw [hrpow]
  have hd3_om : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ (matMulExponent + 1) :=
    approx_quadratic_d3_le_omega_succ hd
  have hεinv3 : ε ^ (-3 : ℤ) = ε⁻¹ ^ 3 := by rw [_root_.zpow_neg, zpow_ofNat, inv_pow]
  have hεinv2_80 : (ε / 80) ^ (-2 : ℤ) = 6400 * ε⁻¹ ^ 2 := by
    rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hε0.ne']; ring
  have haq_1 : (B : ℝ) * ((T : ℝ) + 1) * (C_aq * ((n : ℝ) * (d : ℝ))) ≤
      (246 * C_aq / c) * Term1 := by
    have hBT : (B : ℝ) * ((T : ℝ) + 1) ≤ (246 / c) * ε⁻¹ * (L_nd + 1) := by
      have h1 := mul_le_mul hB_le hTp1_nd (by positivity) (by positivity)
      linarith [show (82 / c) * ε⁻¹ * (3 * (L_nd + 1)) = (246 / c) * ε⁻¹ * (L_nd + 1) by ring]
    have hmul := mul_le_mul_of_nonneg_right hBT (by positivity : 0 ≤ C_aq * ((n : ℝ) * (d : ℝ)))
    have hle : ε⁻¹ * (n : ℝ) * (d : ℝ) * (L_nd + 1) ≤ Term1 := by
      dsimp only [Term1]; have : 0 ≤ ε⁻¹ * (n : ℝ) * (d : ℝ) * L_log ^ 2 := by positivity
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 246 * C_aq / c)
    linarith [show (246 / c) * ε⁻¹ * (L_nd + 1) * (C_aq * ((n : ℝ) * (d : ℝ))) =
      (246 * C_aq / c) * (ε⁻¹ * (n : ℝ) * (d : ℝ) * (L_nd + 1)) by ring]
  have haq_2 : (B : ℝ) * ((T : ℝ) + 1) * (C_aq * ((n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) *
      (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 * L)) ≤ (42000000 * C_aq / c) * Term3 := by
    rw [hεinv2_80]
    have hBT2 : (B : ℝ) * ((T : ℝ) + 1) * (T : ℝ) ≤ (164 / c) * ε⁻¹ * L ^ 2 := by
      have h1 := mul_le_mul hB_le hTp1_L (by positivity) (by positivity)
      have h2 := mul_le_mul h1 hT_L (by positivity) (by positivity)
      linarith [show (82 / c) * ε⁻¹ * (2 * L) * L = (164 / c) * ε⁻¹ * L ^ 2 by ring]
    have hnn1 : 0 ≤ (n : ℝ) ^ (3 / 40 : ℝ) * L :=
      mul_nonneg (Real.rpow_nonneg hn_pos.le _) (by linarith)
    have hnn2 : 0 ≤ (164 / c) * ε⁻¹ * L ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc0.le) (inv_nonneg.mpr hε0.le))
        (sq_nonneg L)
    have h1 := mul_le_mul hBT2 hn340_L hnn1 hnn2
    have hprod := mul_le_mul h1 hd3_om (pow_nonneg (Nat.cast_nonneg d) 3)
      (mul_nonneg hnn2 (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _)))
    have hmul := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ 6400 * C_aq * ε⁻¹ ^ 2 by positivity)
    have hT3_nn : 0 ≤ Term3 := by
      dsimp only [Term3]; rw [hεinv3]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
        (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (pow_nonneg (inv_nonneg.mpr hε0.le) 3))
        (sq_nonneg L)
    have hstep := mul_le_mul_of_nonneg_right (show (6400 * (164 * 40 : ℝ)) ≤ 42000000 by norm_num)
      (mul_nonneg (div_nonneg hCaq.le hc0.le) hT3_nn)
    have hlhs : (B : ℝ) * ((T : ℝ) + 1) * (C_aq * ((n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) *
        (6400 * ε⁻¹ ^ 2) * (d : ℝ) ^ 3 * L)) =
        6400 * C_aq * ε⁻¹ ^ 2 *
          ((B : ℝ) * ((T : ℝ) + 1) * (T : ℝ) * ((n : ℝ) ^ (3 / 40 : ℝ) * L) * (d : ℝ) ^ 3) := by
      ring
    have hrhs : 6400 * C_aq * ε⁻¹ ^ 2 *
        ((164 / c) * ε⁻¹ * L ^ 2 * (40 * (n : ℝ) ^ (1 / 10 : ℝ)) *
          (d : ℝ) ^ (matMulExponent + 1)) =
        6400 * (164 * 40 : ℝ) * (C_aq / c * Term3) := by
      dsimp only [Term3]; rw [hεinv3]; ring
    linarith [show 42000000 * (C_aq / c * Term3) = (42000000 * C_aq / c) * Term3 by ring]
  have hexp : (B : ℝ) * ((T : ℝ) + 1) * (C_aq * ((n : ℝ) * (d : ℝ) +
      (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 * L)) =
      (B : ℝ) * ((T : ℝ) + 1) * (C_aq * ((n : ℝ) * (d : ℝ))) +
      (B : ℝ) * ((T : ℝ) + 1) * (C_aq * ((n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) *
        (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 * L)) := by ring
  linarith

/-- Helper 2 for `lazy_main_ops_bound`: bounds the batched fast rectangular matmul cost. -/
private theorem lazy_main_mm_bound {n d B T m : ℕ} {p c C_mm ε mm_ops : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n) (hT : 1 ≤ T)
    (hp : 1 ≤ p) (hc0 : 0 < c) (hc1 : c ≤ 1) (hCmm : 0 < C_mm) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hT_logn : (T : ℝ) ≤ c * Real.log (n : ℝ))
    (hB_le : (B : ℝ) ≤ (82 / c) * ε⁻¹)
    (hm_le : (m : ℝ) ≤ 8 * (80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * Real.log (n : ℝ)) + 2)
    (hmm : mm_ops ≤ (B : ℝ) * (C_mm * ((n : ℝ) * (d : ℝ) + (n : ℝ) * ((T * m : ℕ) : ℝ) ^ 11) *
      (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2)) :
    let L := Real.log (n : ℝ)
    let L_nd := Real.log ((n : ℝ) / (d : ℝ))
    let L_log := Real.log (ε⁻¹ * L + 2)
    let X := ε⁻¹ * (L + 1)
    let K_m := 51202 * (p + 6)
    let K_log := 2 * Real.log (81 * (K_m + 2)) + 4
    let Term1 := ε⁻¹ * (n : ℝ) * (d : ℝ) * (L_nd + L_log ^ 2 + 1)
    let Term2 := (n : ℝ) * X ^ 50
    mm_ops ≤ ((82 / c) * C_mm * K_log ^ 2) * Term1 +
      ((738 / c) * C_mm * K_m ^ 11 * K_log ^ 2) * Term2 := by
  intro L L_nd L_log X K_m K_log Term1 Term2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hεinv : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  obtain ⟨hT_L, hL1⟩ := lazy_T_le_log_n hn hT hc1 hT_logn
  have hLnd_nn : 0 ≤ L_nd := Real.log_nonneg ((one_le_div (by positivity)).mpr hdn_r)
  have hLlog_ge : (1 / 2 : ℝ) ≤ L_log := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log (ε⁻¹ * L + 2) := Real.log_le_log (Real.exp_pos _) (by nlinarith)
  have hX1 : 1 ≤ X := by dsimp only [X]; nlinarith
  have hKm1 : 1 ≤ K_m := by dsimp only [K_m]; linarith
  have hKlog_pos : 0 ≤ K_log := by
    have : 0 ≤ Real.log (81 * (K_m + 2)) := Real.log_nonneg (by linarith)
    dsimp only [K_log]; linarith
  have hm_bound : (m : ℝ) ≤ K_m * ε⁻¹ ^ 2 * L ^ 3 := by
    have hT2 : (T : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith only [hT1, hT_L]
    have h1 : 8 * (80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * L) ≤
        51200 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 := by
      have : 8 * (80 * (T : ℝ)) ^ 2 = 51200 * (T : ℝ) ^ 2 := by ring
      rw [this]
      have hmul := mul_le_mul_of_nonneg_right hT2
        (show 0 ≤ 51200 * ε⁻¹ ^ 2 * ((p + 6) * L) by positivity)
      linarith only [hmul,
        show 51200 * (T : ℝ) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * L) =
          (T : ℝ) ^ 2 * (51200 * ε⁻¹ ^ 2 * ((p + 6) * L)) by ring,
        show L ^ 2 * (51200 * ε⁻¹ ^ 2 * ((p + 6) * L)) =
          51200 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 by ring]
    have h2 : (2 : ℝ) ≤ 2 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 := by
      have h1c : (1 : ℝ) ≤ ε⁻¹ ^ 2 * L ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hεinv.le) (one_le_pow₀ hL1)
      have h1d : (1 : ℝ) ≤ (p + 6) * (ε⁻¹ ^ 2 * L ^ 3) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hp]) h1c
      linarith only [h1d,
        show (p + 6) * (ε⁻¹ ^ 2 * L ^ 3) = (p + 6) * ε⁻¹ ^ 2 * L ^ 3 by ring]
    have hKm_eq : K_m = 51202 * (p + 6) := rfl
    linarith only [hm_le, h1, h2, hKm_eq,
      show 51202 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 =
        51200 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 + 2 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 by ring]
  have hTm_L : ((T * m : ℕ) : ℝ) ≤ K_m * ε⁻¹ ^ 2 * L ^ 4 := by
    push_cast
    have h1 := mul_le_mul hT_L hm_bound (Nat.cast_nonneg m) (by linarith only [hL1])
    linarith only [h1, show L * (K_m * ε⁻¹ ^ 2 * L ^ 3) = K_m * ε⁻¹ ^ 2 * L ^ 4 by ring]
  have hTm_X : ((T * m : ℕ) : ℝ) ≤ K_m * X ^ 4 := by
    have h1 : ε⁻¹ ^ 2 ≤ ε⁻¹ ^ 4 := pow_le_pow_right₀ hεinv.le (by norm_num)
    have h2 : L ^ 4 ≤ (L + 1) ^ 4 := pow_le_pow_left₀ (by linarith only [hL1]) (by linarith only) 4
    have h3 : ε⁻¹ ^ 2 * L ^ 4 ≤ X ^ 4 := by
      rw [show X ^ 4 = ε⁻¹ ^ 4 * (L + 1) ^ 4 by dsimp only [X]; ring]
      exact mul_le_mul h1 h2 (pow_nonneg (by linarith only [hL1]) 4)
        (pow_nonneg (inv_nonneg.mpr hε0.le) 4)
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hKm1] : 0 ≤ K_m)
    linarith only [hTm_L, h4, show K_m * (ε⁻¹ ^ 2 * L ^ 4) = K_m * ε⁻¹ ^ 2 * L ^ 4 by ring]
  have hlogTm : Real.log (((T * m : ℕ) : ℝ) + 2) ≤ K_log * L_log := by
    have hX_le : X ≤ 3 * (ε⁻¹ * L + 2) := by
      have hL2 : L + 1 ≤ 2 * L := by linarith only [hL1]
      have hXeq : X = ε⁻¹ * (L + 1) := rfl
      have h1 := mul_le_mul_of_nonneg_left hL2 (inv_nonneg.mpr hε0.le)
      have h2 : 0 ≤ ε⁻¹ * L := mul_nonneg (inv_nonneg.mpr hε0.le) (by linarith only [hL1])
      linarith only [hXeq, h1, h2]
    have harg : ((T * m : ℕ) : ℝ) + 2 ≤ 81 * (K_m + 2) * (ε⁻¹ * L + 2) ^ 4 := by
      have hX4 : X ^ 4 ≤ 81 * (ε⁻¹ * L + 2) ^ 4 := by
        have h1 := pow_le_pow_left₀ (by linarith only [hX1]) hX_le 4
        linarith only [h1, show (3 * (ε⁻¹ * L + 2)) ^ 4 = 81 * (ε⁻¹ * L + 2) ^ 4 by ring]
      have h1 : (1 : ℝ) ≤ (ε⁻¹ * L + 2) ^ 4 := one_le_pow₀ (by
        have : 0 ≤ ε⁻¹ * L := mul_nonneg (inv_nonneg.mpr hε0.le) (by linarith only [hL1])
        linarith only [this])
      have hK_mul := mul_le_mul_of_nonneg_left hX4 (by linarith only [hKm1] : 0 ≤ K_m)
      linarith only [hTm_X, hK_mul, h1,
        show K_m * (81 * (ε⁻¹ * L + 2) ^ 4) + 2 * (81 * (ε⁻¹ * L + 2) ^ 4) =
          81 * (K_m + 2) * (ε⁻¹ * L + 2) ^ 4 by ring]
    have h1 : Real.log (((T * m : ℕ) : ℝ) + 2) ≤ Real.log (81 * (K_m + 2)) + 4 * L_log := by
      have hpos1 : (0 : ℝ) < ((T * m : ℕ) : ℝ) + 2 := by
        have : (0 : ℝ) ≤ ((T * m : ℕ) : ℝ) := Nat.cast_nonneg _; linarith only [this]
      have hpos2 : (0 : ℝ) < 81 * (K_m + 2) := by linarith only [hKm1]
      have hpos3 : (0 : ℝ) < (ε⁻¹ * L + 2) ^ 4 := pow_pos (by
        have : 0 ≤ ε⁻¹ * L := mul_nonneg (inv_nonneg.mpr hε0.le) (by linarith only [hL1])
        linarith only [this]) 4
      calc Real.log (((T * m : ℕ) : ℝ) + 2)
          ≤ Real.log (81 * (K_m + 2) * (ε⁻¹ * L + 2) ^ 4) := Real.log_le_log hpos1 harg
        _ = Real.log (81 * (K_m + 2)) + Real.log ((ε⁻¹ * L + 2) ^ 4) :=
            Real.log_mul hpos2.ne' hpos3.ne'
        _ = Real.log (81 * (K_m + 2)) + 4 * L_log := by
            rw [Real.log_pow]; dsimp only [L_log]; norm_num
    have hlogK_nn : 0 ≤ Real.log (81 * (K_m + 2)) := Real.log_nonneg (by linarith only [hKm1])
    have hKlog_eq : K_log = 2 * Real.log (81 * (K_m + 2)) + 4 := rfl
    nlinarith only [h1, hlogK_nn, hLlog_ge, hKlog_eq]
  have hlogTm_sq : (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2 ≤ K_log ^ 2 * L_log ^ 2 := by
    have hnn : 0 ≤ Real.log (((T * m : ℕ) : ℝ) + 2) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ ((T * m : ℕ) : ℝ) := Nat.cast_nonneg _; linarith only [this])
    have h1 := mul_le_mul hlogTm hlogTm hnn (mul_nonneg hKlog_pos (by linarith only [hLlog_ge]))
    linarith only [h1,
      show Real.log (((T * m : ℕ) : ℝ) + 2) * Real.log (((T * m : ℕ) : ℝ) + 2) =
        (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2 by ring,
      show K_log * L_log * (K_log * L_log) = K_log ^ 2 * L_log ^ 2 by ring]
  have hmm_1 : (B : ℝ) * (C_mm * ((n : ℝ) * (d : ℝ)) *
      (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2) ≤ ((82 / c) * C_mm * K_log ^ 2) * Term1 := by
    have h1 := mul_le_mul hB_le hlogTm_sq (sq_nonneg _)
      (mul_nonneg (div_nonneg (by norm_num) hc0.le) (inv_nonneg.mpr hε0.le))
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg hCmm.le (mul_nonneg hn_pos.le (Nat.cast_nonneg d)))
    have hle : ε⁻¹ * (n : ℝ) * (d : ℝ) * L_log ^ 2 ≤ Term1 := by
      have hTerm1 : Term1 = ε⁻¹ * (n : ℝ) * (d : ℝ) * (L_nd + L_log ^ 2 + 1) := rfl
      have hnn : 0 ≤ ε⁻¹ * (n : ℝ) * (d : ℝ) * (L_nd + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hε0.le) hn_pos.le) (Nat.cast_nonneg d))
          (by linarith only [hLnd_nn])
      linarith only [hTerm1, hnn,
        show ε⁻¹ * (n : ℝ) * (d : ℝ) * (L_nd + L_log ^ 2 + 1) =
          ε⁻¹ * (n : ℝ) * (d : ℝ) * L_log ^ 2 + ε⁻¹ * (n : ℝ) * (d : ℝ) * (L_nd + 1) by ring]
    have h3 := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ (82 / c) * C_mm * K_log ^ 2 by positivity)
    linarith only [h2, h3,
      show (82 / c) * ε⁻¹ * (K_log ^ 2 * L_log ^ 2) * (C_mm * ((n : ℝ) * (d : ℝ))) =
        (82 / c) * C_mm * K_log ^ 2 * (ε⁻¹ * (n : ℝ) * (d : ℝ) * L_log ^ 2) by ring,
      show (B : ℝ) * (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2 * (C_mm * ((n : ℝ) * (d : ℝ))) =
        (B : ℝ) * (C_mm * ((n : ℝ) * (d : ℝ)) * (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2) by ring]
  have hmm_2 : (B : ℝ) * (C_mm * ((n : ℝ) * ((T * m : ℕ) : ℝ) ^ 11) *
      (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2) ≤
      ((738 / c) * C_mm * K_m ^ 11 * K_log ^ 2) * Term2 := by
    have hB_X : (B : ℝ) ≤ (82 / c) * X := by
      have hεX : ε⁻¹ ≤ X := by
        have hXeq : X = ε⁻¹ * (L + 1) := rfl
        have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L + 1 by linarith only [hL1])
          (inv_nonneg.mpr hε0.le)
        linarith only [hXeq, h1]
      exact le_trans hB_le (mul_le_mul_of_nonneg_left hεX (show (0 : ℝ) ≤ 82 / c by positivity))
    have hLlog_X : L_log ≤ 3 * X := by
      have hpos : 0 < ε⁻¹ * L + 2 := by
        have : 0 ≤ ε⁻¹ * L := mul_nonneg (inv_nonneg.mpr hε0.le) (by linarith only [hL1])
        linarith only [this]
      have h1 : L_log ≤ ε⁻¹ * L + 2 - 1 := Real.log_le_sub_one_of_pos hpos
      have hXeq : X = ε⁻¹ * (L + 1) := rfl
      linarith only [h1, hXeq, hX1, hεinv, show ε⁻¹ * (L + 1) = ε⁻¹ * L + ε⁻¹ by ring]
    have hLlog_sq_X : L_log ^ 2 ≤ 9 * X ^ 2 := by
      have h1 := mul_le_mul hLlog_X hLlog_X (by linarith only [hLlog_ge]) (by linarith only [hX1])
      linarith only [h1, show L_log * L_log = L_log ^ 2 by ring,
        show 3 * X * (3 * X) = 9 * X ^ 2 by ring]
    have hTm11 : ((T * m : ℕ) : ℝ) ^ 11 ≤ K_m ^ 11 * X ^ 44 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTm_X 11
      rw [mul_pow, ← pow_mul] at h1
      exact h1
    have h82c_nn : (0 : ℝ) ≤ 82 / c := div_nonneg (by norm_num) hc0.le
    have hX_nn : 0 ≤ X := by linarith only [hX1]
    have hKm_nn : 0 ≤ K_m := by linarith only [hKm1]
    have h1 := mul_le_mul hB_X hTm11 (pow_nonneg (Nat.cast_nonneg _) 11) (mul_nonneg h82c_nn hX_nn)
    have h2 := mul_le_mul h1 (le_trans hlogTm_sq
      (mul_le_mul_of_nonneg_left hLlog_sq_X (sq_nonneg K_log))) (sq_nonneg _)
      (mul_nonneg (mul_nonneg h82c_nn hX_nn)
        (mul_nonneg (pow_nonneg hKm_nn 11) (pow_nonneg hX_nn 44)))
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCmm.le hn_pos.le)
    have hX47 : X ^ 47 ≤ X ^ 50 := pow_le_pow_right₀ hX1 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left hX47
      (show 0 ≤ (738 / c) * C_mm * K_m ^ 11 * K_log ^ 2 * (n : ℝ) by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (div_nonneg (by norm_num) hc0.le) hCmm.le) (pow_nonneg hKm_nn 11))
          (sq_nonneg K_log)) hn_pos.le)
    have hlhs : (B : ℝ) * (C_mm * ((n : ℝ) * ((T * m : ℕ) : ℝ) ^ 11) *
        (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2) =
        C_mm * (n : ℝ) * ((B : ℝ) * ((T * m : ℕ) : ℝ) ^ 11 *
          (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2) := by ring
    have hrhs : C_mm * (n : ℝ) * ((82 / c) * X * (K_m ^ 11 * X ^ 44) *
        (K_log ^ 2 * (9 * X ^ 2))) =
        (738 / c) * C_mm * K_m ^ 11 * K_log ^ 2 * (n : ℝ) * X ^ 47 := by
      generalize X = y; generalize K_m = km; generalize K_log = kl; ring
    have hrhs2 : (738 / c) * C_mm * K_m ^ 11 * K_log ^ 2 * (n : ℝ) * X ^ 50 =
        ((738 / c) * C_mm * K_m ^ 11 * K_log ^ 2) * Term2 := by
      dsimp only [Term2]; generalize X ^ 50 = y; generalize K_m ^ 11 = km; generalize K_log ^ 2 = kl
      ring
    rw [hlhs, ← hrhs2]
    exact le_trans h3 (by rw [hrhs]; exact h4)
  have hexp : (B : ℝ) * (C_mm * ((n : ℝ) * (d : ℝ) + (n : ℝ) * ((T * m : ℕ) : ℝ) ^ 11) *
      (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2) =
      (B : ℝ) * (C_mm * ((n : ℝ) * (d : ℝ)) * (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2) +
      (B : ℝ) * (C_mm * ((n : ℝ) * ((T * m : ℕ) : ℝ) ^ 11) *
        (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2) := by ring
  linarith only [hmm, hexp, hmm_1, hmm_2]

/-- Helper 3 for `lazy_main_ops_bound`: bounds reset matrix formation, row norms, and averaging. -/
private theorem lazy_main_misc_bound {n d B T m : ℕ} {p c ε : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hp : 1 ≤ p) (hc0 : 0 < c) (hc1 : c ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hT_logn : (T : ℝ) ≤ c * Real.log (n : ℝ))
    (hB_le : (B : ℝ) ≤ (82 / c) * ε⁻¹)
    (hm_le : (m : ℝ) ≤ 8 * (80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * Real.log (n : ℝ)) + 2) :
    let L := Real.log (n : ℝ)
    let X := ε⁻¹ * (L + 1)
    let K_m := 51202 * (p + 6)
    let Term2 := (n : ℝ) * X ^ 50
    let Term3 := (n : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (matMulExponent + 1) * ε ^ (-3 : ℤ) * L ^ 2
    (B : ℝ) * ((T : ℝ) * (2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (m : ℝ)) +
        2 * (n : ℝ) * (T : ℝ) * (m : ℝ) + (n : ℝ) * (T : ℝ)) +
      (B : ℝ) * (T : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 ≤
      ((82 / c) * (2 * K_m + 1)) * Term2 + (66000 * K_m / c + 400 / c) * Term3 := by
  intro L X K_m Term2 Term3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hεinv : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  obtain ⟨hT_L, hL1⟩ := lazy_T_le_log_n hn hT hc1 hT_logn
  have hX1 : 1 ≤ X := by dsimp only [X]; nlinarith
  have hKm1 : 1 ≤ K_m := by dsimp only [K_m]; linarith
  have hd3_om : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ (matMulExponent + 1) :=
    approx_quadratic_d3_le_omega_succ hd
  have hd2_om : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (matMulExponent + 1) :=
    le_trans (by nlinarith only [hd1] : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3) hd3_om
  have hεinv3 : ε ^ (-3 : ℤ) = ε⁻¹ ^ 3 := by rw [_root_.zpow_neg, zpow_ofNat, inv_pow]
  have hT3_nn : 0 ≤ Term3 := by
    dsimp only [Term3]; rw [hεinv3]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (pow_nonneg (inv_nonneg.mpr hε0.le) 3))
      (sq_nonneg L)
  have hL2_10 : L ^ 2 ≤ 400 * (n : ℝ) ^ (1 / 10 : ℝ) := by
    have h20 : L ≤ 20 * (n : ℝ) ^ (1 / 20 : ℝ) := by
      simpa [one_div] using log_le_mul_rpow_inv hn_pos (show (0 : ℝ) < 20 by norm_num)
    have hsq := mul_le_mul h20 h20 (by linarith only [hL1])
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _))
    have hrpow : (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) = (n : ℝ) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    linarith only [hsq, hrpow, show L * L = L ^ 2 by ring,
      show 20 * (n : ℝ) ^ (1 / 20 : ℝ) * (20 * (n : ℝ) ^ (1 / 20 : ℝ)) =
        400 * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ)) by ring]
  have hm_bound : (m : ℝ) ≤ K_m * ε⁻¹ ^ 2 * L ^ 3 := by
    have hT2 : (T : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith only [hT1, hT_L]
    have h1 : 8 * (80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * L) ≤
        51200 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 := by
      have : 8 * (80 * (T : ℝ)) ^ 2 = 51200 * (T : ℝ) ^ 2 := by ring
      rw [this]
      have hmul := mul_le_mul_of_nonneg_right hT2
        (show 0 ≤ 51200 * ε⁻¹ ^ 2 * ((p + 6) * L) by positivity)
      linarith only [hmul,
        show 51200 * (T : ℝ) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * L) =
          (T : ℝ) ^ 2 * (51200 * ε⁻¹ ^ 2 * ((p + 6) * L)) by ring,
        show L ^ 2 * (51200 * ε⁻¹ ^ 2 * ((p + 6) * L)) =
          51200 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 by ring]
    have h2 : (2 : ℝ) ≤ 2 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 := by
      have h1c : (1 : ℝ) ≤ ε⁻¹ ^ 2 * L ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hεinv.le) (one_le_pow₀ hL1)
      have h1d : (1 : ℝ) ≤ (p + 6) * (ε⁻¹ ^ 2 * L ^ 3) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hp]) h1c
      linarith only [h1d, show (p + 6) * (ε⁻¹ ^ 2 * L ^ 3) = (p + 6) * ε⁻¹ ^ 2 * L ^ 3 by ring]
    have hKm_eq : K_m = 51202 * (p + 6) := rfl
    linarith only [hm_le, h1, h2, hKm_eq,
      show 51202 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 =
        51200 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 + 2 * (p + 6) * ε⁻¹ ^ 2 * L ^ 3 by ring]
  have hTm_L : (T : ℝ) * (m : ℝ) ≤ K_m * ε⁻¹ ^ 2 * L ^ 4 := by
    have h1 := mul_le_mul hT_L hm_bound (Nat.cast_nonneg m) (by linarith only [hL1])
    linarith only [h1, show L * (K_m * ε⁻¹ ^ 2 * L ^ 3) = K_m * ε⁻¹ ^ 2 * L ^ 4 by ring]
  have hTm_X : (T : ℝ) * (m : ℝ) ≤ K_m * X ^ 4 := by
    have h1 : ε⁻¹ ^ 2 ≤ ε⁻¹ ^ 4 := pow_le_pow_right₀ hεinv.le (by norm_num)
    have h2 : L ^ 4 ≤ (L + 1) ^ 4 := pow_le_pow_left₀ (by linarith only [hL1]) (by linarith only) 4
    have h3 : ε⁻¹ ^ 2 * L ^ 4 ≤ X ^ 4 := by
      rw [show X ^ 4 = ε⁻¹ ^ 4 * (L + 1) ^ 4 by dsimp only [X]; ring]
      exact mul_le_mul h1 h2 (pow_nonneg (by linarith only [hL1]) 4)
        (pow_nonneg (inv_nonneg.mpr hε0.le) 4)
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hKm1] : 0 ≤ K_m)
    linarith only [hTm_L, h4, show K_m * (ε⁻¹ ^ 2 * L ^ 4) = K_m * ε⁻¹ ^ 2 * L ^ 4 by ring]
  have hBTd3 : (B : ℝ) * (T : ℝ) * (2 * (d : ℝ) ^ 3) + (B : ℝ) * (T : ℝ) * (d : ℝ) ^ 2 +
      (d : ℝ) ^ 2 ≤ (400 / c) * Term3 := by
    have hBT : (B : ℝ) * (T : ℝ) ≤ (82 / c) * ε⁻¹ * L :=
      mul_le_mul hB_le hT_L (Nat.cast_nonneg T)
        (mul_nonneg (div_nonneg (by norm_num) hc0.le) (inv_nonneg.mpr hε0.le))
    have h1_n10 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
      Real.one_le_rpow (by linarith only [hn2]) (by norm_num)
    have hε13 : ε⁻¹ ≤ ε ^ (-3 : ℤ) := by
      rw [hεinv3]
      calc ε⁻¹ = ε⁻¹ ^ 1 := (pow_one _).symm
        _ ≤ ε⁻¹ ^ 3 := pow_le_pow_right₀ hεinv.le (by norm_num)
    have hL12 : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hcore : ε⁻¹ * L * (d : ℝ) ^ 3 ≤ Term3 := by
      have hTerm3 : Term3 =
          (n : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (matMulExponent + 1) * ε ^ (-3 : ℤ) * L ^ 2 := rfl
      have h1 := mul_le_mul hε13 hL12 (by linarith only [hL1])
        (by rw [hεinv3]; exact pow_nonneg (inv_nonneg.mpr hε0.le) 3)
      have h2 := mul_le_mul h1 hd3_om (pow_nonneg (Nat.cast_nonneg d) 3)
        (mul_nonneg (by rw [hεinv3]; exact pow_nonneg (inv_nonneg.mpr hε0.le) 3) (sq_nonneg L))
      have h3 := mul_le_mul_of_nonneg_right h1_n10
        (show 0 ≤ (d : ℝ) ^ (matMulExponent + 1) * ε ^ (-3 : ℤ) * L ^ 2 by
          rw [hεinv3]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
            (pow_nonneg (inv_nonneg.mpr hε0.le) 3)) (sq_nonneg L))
      linarith only [hTerm3, h2, h3,
        show ε ^ (-3 : ℤ) * L ^ 2 * (d : ℝ) ^ (matMulExponent + 1) =
          (d : ℝ) ^ (matMulExponent + 1) * ε ^ (-3 : ℤ) * L ^ 2 by ring,
        show (n : ℝ) ^ (1 / 10 : ℝ) * ((d : ℝ) ^ (matMulExponent + 1) * ε ^ (-3 : ℤ) * L ^ 2) =
          (n : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (matMulExponent + 1) * ε ^ (-3 : ℤ) * L ^ 2 by ring]
    have hd2_le_d3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith only [hd1]
    have hBT1 : (1 : ℝ) ≤ (B : ℝ) * (T : ℝ) := one_le_mul_of_one_le_of_one_le hB1 hT1
    have hd2_nn : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
    have hsum_le : (B : ℝ) * (T : ℝ) * (2 * (d : ℝ) ^ 3) + (B : ℝ) * (T : ℝ) * (d : ℝ) ^ 2 +
        (d : ℝ) ^ 2 ≤ 4 * ((B : ℝ) * (T : ℝ) * (d : ℝ) ^ 3) := by
      nlinarith only [hd2_le_d3, hBT1, hd2_nn]
    have hmul := mul_le_mul_of_nonneg_right hBT (pow_nonneg (Nat.cast_nonneg d) 3)
    have hstep := mul_le_mul_of_nonneg_left hcore (show (0 : ℝ) ≤ 328 / c by positivity)
    have h328 : (328 / c) * Term3 ≤ (400 / c) * Term3 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc0.le) hT3_nn
    linarith only [hsum_le, hmul, hstep, h328,
      show 4 * ((82 / c) * ε⁻¹ * L * (d : ℝ) ^ 3) = (328 / c) * (ε⁻¹ * L * (d : ℝ) ^ 3) by ring]
  have hBTd2m : (B : ℝ) * (T : ℝ) * (2 * (d : ℝ) ^ 2 * (m : ℝ)) ≤ (66000 * K_m / c) * Term3 := by
    have h1 := mul_le_mul hB_le hTm_L (mul_nonneg (Nat.cast_nonneg T) (Nat.cast_nonneg m))
      (mul_nonneg (div_nonneg (by norm_num) hc0.le) (inv_nonneg.mpr hε0.le))
    have hKm_nn : 0 ≤ K_m := by linarith only [hKm1]
    have h2 := mul_le_mul h1 hd2_om (sq_nonneg _)
      (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc0.le) (inv_nonneg.mpr hε0.le))
        (mul_nonneg (mul_nonneg hKm_nn (sq_nonneg ε⁻¹)) (pow_nonneg (by linarith only [hL1]) 4)))
    have h3 : L ^ 4 ≤ 400 * (n : ℝ) ^ (1 / 10 : ℝ) * L ^ 2 := by
      have h2' := mul_le_mul_of_nonneg_right hL2_10 (sq_nonneg L)
      linarith only [h2', show L ^ 2 * L ^ 2 = L ^ 4 by ring]
    have h4 := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ 2 * (82 / c) * K_m * ε⁻¹ ^ 3 * (d : ℝ) ^ (matMulExponent + 1) by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (div_nonneg (by norm_num) hc0.le)) hKm_nn) (pow_nonneg (inv_nonneg.mpr hε0.le) 3))
          (Real.rpow_nonneg (Nat.cast_nonneg d) _))
    have h5 := mul_le_mul_of_nonneg_right (show (2 * 82 * 400 : ℝ) ≤ 66000 by norm_num)
      (mul_nonneg (div_nonneg hKm_nn hc0.le) hT3_nn)
    have hlhs : (B : ℝ) * (T : ℝ) * (2 * (d : ℝ) ^ 2 * (m : ℝ)) =
        2 * ((B : ℝ) * ((T : ℝ) * (m : ℝ)) * (d : ℝ) ^ 2) := by ring
    have hrhs1 : 2 * ((82 / c) * ε⁻¹ * (K_m * ε⁻¹ ^ 2 * L ^ 4) *
        (d : ℝ) ^ (matMulExponent + 1)) =
        2 * (82 / c) * K_m * ε⁻¹ ^ 3 * (d : ℝ) ^ (matMulExponent + 1) * L ^ 4 := by ring
    have hrhs2 : 2 * (82 / c) * K_m * ε⁻¹ ^ 3 * (d : ℝ) ^ (matMulExponent + 1) *
        (400 * (n : ℝ) ^ (1 / 10 : ℝ) * L ^ 2) =
        (2 * 82 * 400 : ℝ) * (K_m / c * Term3) := by dsimp only [Term3]; rw [hεinv3]; ring
    linarith only [hlhs, h2, hrhs1, h4, hrhs2, h5,
      show 66000 * (K_m / c * Term3) = (66000 * K_m / c) * Term3 by ring]
  have hBrows : (B : ℝ) * (2 * (n : ℝ) * (T : ℝ) * (m : ℝ) + (n : ℝ) * (T : ℝ)) ≤
      ((82 / c) * (2 * K_m + 1)) * Term2 := by
    have hB_X : (B : ℝ) ≤ (82 / c) * X := by
      have hεX : ε⁻¹ ≤ X := by
        have hXeq : X = ε⁻¹ * (L + 1) := rfl
        have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L + 1 by linarith only [hL1])
          (inv_nonneg.mpr hε0.le)
        linarith only [hXeq, h1]
      exact le_trans hB_le (mul_le_mul_of_nonneg_left hεX (show (0 : ℝ) ≤ 82 / c by positivity))
    have hT_X4 : (T : ℝ) ≤ X ^ 4 := by
      have h1 : (T : ℝ) ≤ X := by
        have hXeq : X = ε⁻¹ * (L + 1) := rfl
        have h2 := mul_le_mul hεinv.le (show L ≤ L + 1 by linarith only) (by linarith only [hL1])
          (inv_nonneg.mpr hε0.le)
        linarith only [hT_L, hXeq, h2]
      calc (T : ℝ) ≤ X := h1
        _ = X ^ 1 := (pow_one _).symm
        _ ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
    have hinner : 2 * (n : ℝ) * (T : ℝ) * (m : ℝ) + (n : ℝ) * (T : ℝ) ≤
        (2 * K_m + 1) * (n : ℝ) * X ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left hTm_X (show 0 ≤ 2 * (n : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hT_X4 hn_pos.le
      linarith only [h1, h2,
        show 2 * (n : ℝ) * ((T : ℝ) * (m : ℝ)) = 2 * (n : ℝ) * (T : ℝ) * (m : ℝ) by ring,
        show 2 * (n : ℝ) * (K_m * X ^ 4) + (n : ℝ) * X ^ 4 =
          (2 * K_m + 1) * (n : ℝ) * X ^ 4 by ring]
    have h1 := mul_le_mul hB_X hinner
      (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn_pos.le) (Nat.cast_nonneg T))
        (Nat.cast_nonneg m)) (mul_nonneg hn_pos.le (Nat.cast_nonneg T)))
      (mul_nonneg (div_nonneg (by norm_num) hc0.le) (by linarith only [hX1]))
    have hX5 : X ^ 5 ≤ X ^ 50 := pow_le_pow_right₀ hX1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hX5
      (show 0 ≤ (82 / c) * (2 * K_m + 1) * (n : ℝ) by
        exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc0.le)
          (by linarith only [hKm1])) hn_pos.le)
    have hrhs1 : (82 / c) * X * ((2 * K_m + 1) * (n : ℝ) * X ^ 4) =
        (82 / c) * (2 * K_m + 1) * (n : ℝ) * X ^ 5 := by ring
    have hrhs2 : (82 / c) * (2 * K_m + 1) * (n : ℝ) * X ^ 50 =
        ((82 / c) * (2 * K_m + 1)) * Term2 := by dsimp only [Term2]; ring
    exact le_trans h1 (by rw [hrhs1, ← hrhs2]; exact h2)
  have hlhs_eq :
      (B : ℝ) * ((T : ℝ) * (2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (m : ℝ)) +
          2 * (n : ℝ) * (T : ℝ) * (m : ℝ) + (n : ℝ) * (T : ℝ)) +
        (B : ℝ) * (T : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 =
      ((B : ℝ) * (T : ℝ) * (2 * (d : ℝ) ^ 3) + (B : ℝ) * (T : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) ^ 2) +
      (B : ℝ) * (T : ℝ) * (2 * (d : ℝ) ^ 2 * (m : ℝ)) +
      (B : ℝ) * (2 * (n : ℝ) * (T : ℝ) * (m : ℝ) + (n : ℝ) * (T : ℝ)) := by ring
  linarith only [hlhs_eq, hBTd3, hBTd2m, hBrows]

/-- Main-regime runtime combination lemma for Algorithm 3 (`thm:john-ellipsoid-algorithm`):
combines all 5 cost components (Algorithm 2 steps, reset matrix formation, batched fast rectangular
matrix multiplication, row-norm reset weight computation, and averaged quadratic output) into the
exact target complexity of `main.tex:366`. -/
theorem lazy_main_ops_bound {n d B T m : ℕ} {p c C_aq C_mm ε aq_ops mm_ops : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n) (hB : 1 ≤ B) (hT : 1 ≤ T) (_hm : 1 ≤ m)
    (hp : 1 ≤ p) (hc0 : 0 < c) (hc1 : c ≤ 1) (hCaq : 0 < C_aq) (hCmm : 0 < C_mm)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hT_logn : (T : ℝ) ≤ c * Real.log (n : ℝ))
    (hT_nd : (T : ℝ) ≤ (c / 2) * Real.log (2 * (n : ℝ) / (d : ℝ)) + 1)
    (hB_le : (B : ℝ) ≤ (82 / c) * ε⁻¹)
    (hm_le : (m : ℝ) ≤ 8 * (80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * Real.log (n : ℝ)) + 2)
    (haq : aq_ops ≤ (B : ℝ) * ((T : ℝ) + 1) * (C_aq * ((n : ℝ) * (d : ℝ) +
      (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ))))
    (hmm : mm_ops ≤ (B : ℝ) * (C_mm * ((n : ℝ) * (d : ℝ) + (n : ℝ) * ((T * m : ℕ) : ℝ) ^ 11) *
      (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2)) :
    let K_m : ℝ := 51202 * (p + 6)
    let K_log : ℝ := 2 * Real.log (81 * (K_m + 2)) + 4
    let C_tot : ℝ :=
      (246 * C_aq / c) + (82 / c) * C_mm * K_log ^ 2 +
      (738 / c) * C_mm * K_m ^ 11 * K_log ^ 2 + (82 / c) * (2 * K_m + 1) +
      (42000000 * C_aq / c) + (66000 * K_m / c) + (400 / c)
    aq_ops + mm_ops + (B : ℝ) * ((T : ℝ) * (2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (m : ℝ)) +
        2 * (n : ℝ) * (T : ℝ) * (m : ℝ) + (n : ℝ) * (T : ℝ)) +
      (B : ℝ) * (T : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 ≤
    C_tot * (ε⁻¹ * (n : ℝ) * (d : ℝ) *
        (Real.log ((n : ℝ) / (d : ℝ)) + (Real.log (ε⁻¹ * Real.log (n : ℝ) + 2)) ^ 2 + 1) +
      (n : ℝ) * (ε⁻¹ * (Real.log (n : ℝ) + 1)) ^ 50 +
      (n : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (matMulExponent + 1) *
        ε ^ (-3 : ℤ) * (Real.log (n : ℝ)) ^ 2) := by
  intro K_m K_log C_tot
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hKm_nn : 0 ≤ K_m := by dsimp only [K_m]; linarith
  have h1 := lazy_main_aq_bound hn hd hdn hT hc0 hc1 hCaq hε0 hT_logn hT_nd hB_le haq
  have h2 := lazy_main_mm_bound hn hd hdn hT hp hc0 hc1 hCmm hε0 hε1 hT_logn hB_le hm_le hmm
  have h3 := lazy_main_misc_bound hn hd hB hT hp hc0 hc1 hε0 hε1 hT_logn hB_le hm_le
  set Term1 : ℝ := ε⁻¹ * (n : ℝ) * (d : ℝ) *
    (Real.log ((n : ℝ) / (d : ℝ)) + (Real.log (ε⁻¹ * Real.log (n : ℝ) + 2)) ^ 2 + 1)
  set Term2 : ℝ := (n : ℝ) * (ε⁻¹ * (Real.log (n : ℝ) + 1)) ^ 50
  set Term3 : ℝ := (n : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (matMulExponent + 1) *
    ε ^ (-3 : ℤ) * (Real.log (n : ℝ)) ^ 2
  set Target : ℝ := Term1 + Term2 + Term3
  have hT1_nn : 0 ≤ Term1 := by
    dsimp only [Term1]
    have hLnd : 0 ≤ Real.log ((n : ℝ) / (d : ℝ)) :=
      Real.log_nonneg ((one_le_div (by exact_mod_cast (by omega : 0 < d))).mpr hdn_r)
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hε0.le) hn_pos.le) (Nat.cast_nonneg d))
      (by linarith [sq_nonneg (Real.log (ε⁻¹ * Real.log (n : ℝ) + 2))])
  have hT2_nn : 0 ≤ Term2 := by
    dsimp only [Term2]
    have hLnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    exact mul_nonneg hn_pos.le (pow_nonneg (mul_nonneg (inv_nonneg.mpr hε0.le) (by linarith)) 50)
  have hT3_nn : 0 ≤ Term3 := by
    dsimp only [Term3]
    rw [_root_.zpow_neg, zpow_ofNat]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (inv_nonneg.mpr (pow_nonneg hε0.le 3)))
      (sq_nonneg _)
  have hc1_nn : 0 ≤ 246 * C_aq / c + (82 / c) * C_mm * K_log ^ 2 :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) hCaq.le) hc0.le)
      (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc0.le) hCmm.le) (sq_nonneg _))
  have hc2_nn : 0 ≤ (738 / c) * C_mm * K_m ^ 11 * K_log ^ 2 + (82 / c) * (2 * K_m + 1) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc0.le) hCmm.le)
      (pow_nonneg hKm_nn 11)) (sq_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num) hc0.le) (by linarith))
  have hc3_nn : 0 ≤ 42000000 * C_aq / c + (66000 * K_m / c + 400 / c) :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) hCaq.le) hc0.le)
      (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hKm_nn) hc0.le)
        (div_nonneg (by norm_num) hc0.le))
  have hTgt_eq : Target = Term1 + Term2 + Term3 := rfl
  have hs1 := mul_le_mul_of_nonneg_left
    (show Term1 ≤ Target by linarith only [hTgt_eq, hT2_nn, hT3_nn]) hc1_nn
  have hs2 := mul_le_mul_of_nonneg_left
    (show Term2 ≤ Target by linarith only [hTgt_eq, hT1_nn, hT3_nn]) hc2_nn
  have hs3 := mul_le_mul_of_nonneg_left
    (show Term3 ≤ Target by linarith only [hTgt_eq, hT1_nn, hT2_nn]) hc3_nn
  have hCtot_eq : C_tot =
      (246 * C_aq / c + (82 / c) * C_mm * K_log ^ 2) +
      ((738 / c) * C_mm * K_m ^ 11 * K_log ^ 2 + (82 / c) * (2 * K_m + 1)) +
      (42000000 * C_aq / c + (66000 * K_m / c + 400 / c)) := by dsimp only [C_tot]; ring
  change _ ≤ C_tot * Target
  linarith only [h1, h2, h3, hs1, hs2, hs3,
    show C_tot * Target =
      (246 * C_aq / c + (82 / c) * C_mm * K_log ^ 2) * Target +
      ((738 / c) * C_mm * K_m ^ 11 * K_log ^ 2 + (82 / c) * (2 * K_m + 1)) * Target +
      (42000000 * C_aq / c + (66000 * K_m / c + 400 / c)) * Target by rw [hCtot_eq]; ring]

end

end Papers.arxiv_2501_01801
