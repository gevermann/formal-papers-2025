module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2512_06137.EntropyHessian

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pairwise Block Definiteness and Euclidean Concavity of DLN Entropy

Definiteness and rank analysis of the `2 × 2` pairwise Hessian blocks `B_N^{(ij)}(σ)` across
distinct and repeated singular values, general definiteness and kernel/rank criteria for embedded
`2 × 2` block sums, and strict Euclidean concavity of the deep linear network (DLN) Boltzmann
entropy `S_N` on `svChamber d` for all `(N, d) ≠ (2, 2)` together with rank-one affine degeneracy
when `(N, d) = (2, 2)` (`arXiv:2512.06137v1`).

## Main declarations

* `Papers.«arxiv-2512.06137».hessianBlock_two`,
  `Papers.«arxiv-2512.06137».hessianBlock_two_eq_vecMulVec`,
  `Papers.«arxiv-2512.06137».posSemidef_neg_hessianBlock_two`,
  `Papers.«arxiv-2512.06137».rank_hessianBlock_two`: explicit rank-one negative semidefinite form
  of `B_2^{(ij)}(σ)` for `σ_i, σ_j > 0`.
* `Papers.«arxiv-2512.06137».det_hessianBlock_pos`,
  `Papers.«arxiv-2512.06137».posDef_neg_hessianBlock`,
  `Papers.«arxiv-2512.06137».qStar_add_pStar`, `Papers.«arxiv-2512.06137».qStar_sub_pStar`:
  strict positivity of `det B_N^{(ij)}(σ)`, strict negative definiteness of `B_N^{(ij)}(σ)` for
  `3 ≤ N`, and diagonal-block eigenvalues `q ± p`.
* `Papers.«arxiv-2512.06137».posDef_neg_sum_blocks`,
  `Papers.«arxiv-2512.06137».posSemidef_neg_sum_rankOne_blocks`,
  `Papers.«arxiv-2512.06137».posDef_neg_sum_rankOne_blocks_of_three_le`,
  `Papers.«arxiv-2512.06137».ker_sum_rankOne_blocks_two`,
  `Papers.«arxiv-2512.06137».rank_sum_rankOne_blocks_two`: definiteness, kernel, and rank criteria
  for sums of embedded `2 × 2` blocks `∑_{i < j} ι_{ij} B^{(ij)} ι_{ij}ᵀ`.
* `Papers.«arxiv-2512.06137».posDef_neg_entropyEuclideanHessian`,
  `Papers.«arxiv-2512.06137».posSemidef_neg_entropyEuclideanHessian`,
  `Papers.«arxiv-2512.06137».concaveOn_dlnEntropyChamber`,
  `Papers.«arxiv-2512.06137».strictConcaveOn_dlnEntropyChamber`,
  `Papers.«arxiv-2512.06137».rank_entropyEuclideanHessian_two_two`,
  `Papers.«arxiv-2512.06137».not_strictConcaveOn_dlnEntropyChamber_two_two`: Euclidean concavity
  dichotomy of `S_N` on `svChamber d`.

## Source correspondence

* Section 1 (`\label{subsec:results}`, `chen_kotwal_menon-v2.tex`):
  - Theorem 1.9 (`\label{thm:concavity-gap}`): `posDef_neg_entropyEuclideanHessian`,
    `posSemidef_neg_entropyEuclideanHessian`, `concaveOn_dlnEntropyChamber`,
    `strictConcaveOn_dlnEntropyChamber`, `rank_entropyEuclideanHessian_two_two`,
    `ker_entropyEuclideanHessian_two_two`, `not_strictConcaveOn_dlnEntropyChamber_two_two`.
* Section 4 (`\label{sec:euclid-concavity}`, `chen_kotwal_menon-v2.tex`):
  - Lemma 4.4 (`\label{lem:block-def}`, `\label{eq:N2-rank1-correct}`): `hessianBlock_two`,
    `hessianBlock_two_eq_vecMulVec`, `posSemidef_neg_hessianBlock_two`, `rank_hessianBlock_two`,
    `det_hessianBlock_pos`, `posDef_neg_hessianBlock`, `qStar_add_pStar`, `qStar_sub_pStar`,
    `qStar_add_pStar_neg`, `qStar_sub_pStar_neg`.
  - Lemma 4.5 (`\label{lem:criterion}`): `posDef_neg_sum_blocks`,
    `posSemidef_neg_sum_rankOne_blocks`, `posDef_neg_sum_rankOne_blocks_of_three_le`,
    `sum_rankOne_blocks_two`, `ker_sum_rankOne_blocks_two`, `rank_sum_rankOne_blocks_two`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2512_06137

open Filter Matrix Topology
open scoped BigOperators

/-! ### 1. Definiteness and Rank of `2 × 2` Pairwise Blocks -/

/-- For `N = 2` and `σ_i, σ_j > 0`, `hessianBlock 2 i j σ` equals
`-(1 / (2 (σ_i + σ_j)^2))` times the all-ones `2 × 2` matrix. -/
theorem hessianBlock_two {d : ℕ} (i j : Fin d) {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    hessianBlock 2 i j σ =
      -(1 / (2 * (σ i + σ j) ^ 2)) • Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
  have hp2 : ∀ a b : ℝ, 0 < a → 0 < b → pN 2 a b = -(1 / (2 * (a + b) ^ 2)) := by
    intro a b ha hb
    rw [← pNSmooth_eq_pN (by decide : 1 ≤ 2) ha hb, pNSmooth_def]
    have hu : (a / b) ^ ((2 : ℝ) / (2 : ℕ)) = a / b := by norm_num
    rw [hu, polyW_def, polyG_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    push_cast
    have hapb : a + b ≠ 0 := (add_pos ha hb).ne'
    field_simp [ha.ne', hb.ne', hapb]; ring
  have hq2 : ∀ a b : ℝ, 0 < a → 0 < b → qN 2 a b = -(1 / (2 * (a + b) ^ 2)) := by
    intro a b ha hb
    rw [← qNSmooth_eq_qN (by decide : 1 ≤ 2) ha hb, qNSmooth_def]
    have hu : (a / b) ^ ((2 : ℝ) / (2 : ℕ)) = a / b := by norm_num
    rw [hu, polyW_def, polyH_def, polyG_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    push_cast
    have hapb : a + b ≠ 0 := (add_pos ha hb).ne'
    field_simp [ha.ne', hb.ne', hapb]; ring
  ext r c
  fin_cases r <;> fin_cases c
  · simp [hq2 (σ i) (σ j) hi hj]
  · simp [hp2 (σ i) (σ j) hi hj]
  · simp [hp2 (σ i) (σ j) hi hj]
  · simp [hq2 (σ j) (σ i) hj hi, add_comm (σ j) (σ i)]

/-- Outer-product form
`hessianBlock 2 i j σ = -(1 / (2 (σ_i + σ_j)^2)) • vecMulVec ![1, 1] ![1, 1]`
for `σ_i, σ_j > 0`. -/
theorem hessianBlock_two_eq_vecMulVec {d : ℕ} (i j : Fin d) {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    hessianBlock 2 i j σ =
      -(1 / (2 * (σ i + σ j) ^ 2)) • Matrix.vecMulVec ![1, 1] ![1, 1] := by
  rw [hessianBlock_two i j hi hj]
  congr 1; ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.vecMulVec_apply]

/-- For `N = 2` and `σ_i, σ_j > 0`, `-hessianBlock 2 i j σ` is positive semidefinite. -/
theorem posSemidef_neg_hessianBlock_two {d : ℕ} (i j : Fin d) {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    (-hessianBlock 2 i j σ).PosSemidef := by
  rw [hessianBlock_two_eq_vecMulVec i j hi hj, neg_smul, neg_neg]
  have hpsd : (Matrix.vecMulVec (![1, 1] : Fin 2 → ℝ) (star (![1, 1] : Fin 2 → ℝ))).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  rw [star_trivial] at hpsd
  exact hpsd.smul (by positivity)

private lemma rank_smul_real {m n : Type*} [Fintype n] {c : ℝ} (hc : c ≠ 0) (M : Matrix m n ℝ) :
    (c • M).rank = M.rank := by
  have hrange : LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨c • v, by rw [Matrix.mulVec_smul, hv]⟩,
      fun ⟨v, hv⟩ ↦ ⟨c⁻¹ • v, by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc,
        one_smul, hv]⟩⟩
  rw [Matrix.rank, Matrix.rank, hrange]

private lemma rank_vecMulVec_ones_two :
    (Matrix.vecMulVec (![1, 1] : Fin 2 → ℝ) ![1, 1]).rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
  by_contra hlt
  have h0 : (Matrix.vecMulVec (![1, 1] : Fin 2 → ℝ) ![1, 1]).rank = 0 := by omega
  rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
  have hmem : (Matrix.vecMulVec (![1, 1] : Fin 2 → ℝ) ![1, 1]).mulVecLin ![1, 0] ∈
      LinearMap.range (Matrix.vecMulVec (![1, 1] : Fin 2 → ℝ) ![1, 1]).mulVecLin :=
    ⟨![1, 0], rfl⟩
  rw [h0, Submodule.mem_bot] at hmem
  have h10 := congrFun hmem 0
  simp [Matrix.mulVec, dotProduct] at h10

/-- For `N = 2` and `σ_i, σ_j > 0`, `hessianBlock 2 i j σ` has rank `1`. -/
theorem rank_hessianBlock_two {d : ℕ} (i j : Fin d) {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    (hessianBlock 2 i j σ).rank = 1 := by
  rw [hessianBlock_two_eq_vecMulVec i j hi hj]
  have hs : 0 < σ i + σ j := add_pos hi hj
  have hc : -(1 / (2 * (σ i + σ j) ^ 2)) ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [rank_smul_real hc]
  exact rank_vecMulVec_ones_two

private lemma poly_inv_identities {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : u ≠ 0) :
    u ^ (N - 1) * polyG N u⁻¹ = polyG N u ∧
      u ^ (N - 1) * polyH N u⁻¹ = ((N : ℝ) - 1) * polyG N u - polyH N u ∧
      u ^ (2 * N - 2) * polyW N u⁻¹ = polyW N u := by
  refine ⟨?_, ?_, ?_⟩
  · rw [polyG_def, Finset.mul_sum, polyG_def, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt : m < N := Finset.mem_range.mp hm
    have hpow : u ^ (N - 1) = u ^ m * u ^ (N - 1 - m) := by
      rw [← pow_add, show m + (N - 1 - m) = N - 1 by omega]
    rw [hpow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu), mul_one]
  · have hdiff : ((N : ℝ) - 1) * polyG N u - polyH N u =
        ∑ m ∈ Finset.range N, ((N : ℝ) - 1 - (m : ℝ)) * u ^ m := by
      rw [polyG_def, polyH_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff, polyH_def, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt : m < N := Finset.mem_range.mp hm
    have hpow : u ^ (N - 1) = u ^ m * u ^ (N - 1 - m) := by
      rw [← pow_add, show m + (N - 1 - m) = N - 1 by omega]
    rw [Nat.cast_sub (by omega : m ≤ N - 1), Nat.cast_sub hN]; push_cast
    rw [hpow, inv_pow]
    calc
      (u ^ m * u ^ (N - 1 - m)) * (((N : ℝ) - 1 - (m : ℝ)) * (u ^ (N - 1 - m))⁻¹)
          = ((N : ℝ) - 1 - (m : ℝ)) * u ^ m *
              (u ^ (N - 1 - m) * (u ^ (N - 1 - m))⁻¹) := by ring
      _ = ((N : ℝ) - 1 - (m : ℝ)) * u ^ m := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hu), mul_one]
  · rw [polyW_def, Finset.mul_sum, ← Finset.sum_range_reflect, polyW_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hpow : u ^ (2 * N - 2) = u ^ (j + k) * u ^ (N - 1 - j + (N - 1 - k)) := by
      rw [← pow_add, show (j + k) + (N - 1 - j + (N - 1 - k)) = 2 * N - 2 by omega]
    rw [Nat.cast_sub (by omega : k ≤ N - 1), Nat.cast_sub (by omega : j ≤ N - 1)]
    rw [hpow, inv_pow]
    calc
      (u ^ (j + k) * u ^ (N - 1 - j + (N - 1 - k))) *
          ((((N - 1 : ℕ) : ℝ) - (k : ℝ) - (((N - 1 : ℕ) : ℝ) - (j : ℝ))) ^ 2 *
            (u ^ (N - 1 - j + (N - 1 - k)))⁻¹)
          = ((k : ℝ) - (j : ℝ)) ^ 2 * u ^ (j + k) *
              (u ^ (N - 1 - j + (N - 1 - k)) * (u ^ (N - 1 - j + (N - 1 - k)))⁻¹) := by ring
      _ = ((k : ℝ) - (j : ℝ)) ^ 2 * u ^ (j + k) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hu), mul_one]

/-- Positive determinant `det (hessianBlock N i j σ) > 0` for `3 ≤ N` and `σ_i, σ_j > 0`
(across both distinct and equal singular values). -/
theorem det_hessianBlock_pos {N d : ℕ} (hN : 3 ≤ N) (i j : Fin d) {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    0 < (hessianBlock N i j σ).det := by
  rw [Matrix.det_fin_two, hessianBlock_zero_zero, hessianBlock_one_one, hessianBlock_zero_one,
    hessianBlock_one_zero, ← sq]
  set a := σ i; set b := σ j
  have hN1 : 1 ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set u := (a / b) ^ ((2 : ℝ) / N)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos hi hj) ((2 : ℝ) / N)
  have hg_pos : 0 < polyG N u := polyG_pos hN1 hu_pos
  obtain ⟨hG_inv, hH_inv, hW_inv⟩ := poly_inv_identities hN1 hu_pos.ne'
  set v := u ^ (N - 1)
  have hv_ne : v ≠ 0 := pow_ne_zero _ hu_pos.ne'
  have hGv : polyG N u⁻¹ = polyG N u / v := by rw [← hG_inv, mul_div_cancel_left₀ _ hv_ne]
  have hHv : polyH N u⁻¹ = (((N : ℝ) - 1) * polyG N u - polyH N u) / v := by
    rw [← hH_inv, mul_div_cancel_left₀ _ hv_ne]
  have hWv : polyW N u⁻¹ = polyW N u / v ^ 2 := by
    have hv2 : u ^ (2 * N - 2) = v ^ 2 := by
      dsimp only [v]; rw [← pow_mul, show (N - 1) * 2 = 2 * N - 2 by omega]
    rw [← hW_inv, hv2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hv_ne)]
  have hu_inv : (b / a) ^ ((2 : ℝ) / N) = u⁻¹ := by
    dsimp only [u]; rw [← inv_div, Real.inv_rpow (div_nonneg hi.le hj.le)]
  have hqba : qN N b a =
      (-(N : ℝ) * (((N : ℝ) - 1) * polyG N u - polyH N u) * polyG N u + polyW N u) /
        ((N : ℝ) ^ 2 * b ^ 2 * polyG N u ^ 2) := by
    rw [← qNSmooth_eq_qN hN1 hj hi, qNSmooth_def, hu_inv, hGv, hHv, hWv]
    field_simp [hN0, hj.ne', hg_pos.ne', hv_ne]
  have hdet_eq : qN N a b * qN N b a - pN N a b ^ 2 =
      ((N : ℝ) * polyH N u * (((N : ℝ) - 1) * polyG N u - polyH N u) -
        ((N : ℝ) - 1) * polyW N u) / ((N : ℝ) ^ 3 * a ^ 2 * b ^ 2 * polyG N u ^ 2) := by
    rw [← qNSmooth_eq_qN hN1 hi hj, qNSmooth_def, hqba, ← pNSmooth_eq_pN hN1 hi hj, pNSmooth_def]
    change _ * _ - (-polyW N u / ((N : ℝ) ^ 2 * a * b * polyG N u ^ 2)) ^ 2 = _
    have hqab : (-(N : ℝ) * polyH N ((a / b) ^ ((2 : ℝ) / N)) *
          polyG N ((a / b) ^ ((2 : ℝ) / N)) + polyW N ((a / b) ^ ((2 : ℝ) / N))) /
        ((N : ℝ) ^ 2 * a ^ 2 * polyG N ((a / b) ^ ((2 : ℝ) / N)) ^ 2) =
      (-(N : ℝ) * polyH N u * polyG N u + polyW N u) / ((N : ℝ) ^ 2 * a ^ 2 * polyG N u ^ 2) := rfl
    rw [hqab]
    field_simp [hN0, hi.ne', hj.ne', hg_pos.ne']; ring
  rw [hdet_eq]
  let fdet : ℕ → ℕ → ℝ := fun p q ↦
    (N : ℝ) * (p : ℝ) * ((N : ℝ) - 1 - (q : ℝ)) - ((N : ℝ) - 1) * ((q : ℝ) - (p : ℝ)) ^ 2
  have hnum_eq :
      (N : ℝ) * polyH N u * (((N : ℝ) - 1) * polyG N u - polyH N u) -
          ((N : ℝ) - 1) * polyW N u =
        ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, fdet p q * u ^ (p + q) := by
    have hdiff : ((N : ℝ) - 1) * polyG N u - polyH N u =
        ∑ q ∈ Finset.range N, ((N : ℝ) - 1 - (q : ℝ)) * u ^ q := by
      rw [polyG_def, polyH_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hprod : (N : ℝ) * polyH N u * (((N : ℝ) - 1) * polyG N u - polyH N u) =
        ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
          ((N : ℝ) * (p : ℝ) * ((N : ℝ) - 1 - (q : ℝ))) * u ^ (p + q) := by
      rw [hdiff, polyH_def, mul_assoc]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
    rw [hprod, polyW_def]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [fdet]; ring
  rw [hnum_eq, double_sum_eq_sum_antidiag hN1 fdet u]
  let cCoeff : ℕ → ℝ := fun M ↦
    ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, if p + q = M then fdet p q else 0
  have hc_lt : ∀ M : ℕ, M < N →
      cCoeff M = (M : ℝ) * ((M : ℝ) + 1) *
        (3 * (N : ℝ) ^ 2 - 6 * (N : ℝ) + 4 - (3 * (N : ℝ) - 2) * (M : ℝ)) / 6 := fun M hM ↦ by
    dsimp only [cCoeff]; rw [antidiag_coeff_of_lt hM fdet]
    have hrew : ∀ p ∈ Finset.range (M + 1),
        fdet p (M - p) = -((N : ℝ) - 1) * (M : ℝ) ^ 2 +
          ((N : ℝ) * ((N : ℝ) - 1 - (M : ℝ)) + 4 * ((N : ℝ) - 1) * (M : ℝ)) * (p : ℝ) +
          (4 - 3 * (N : ℝ)) * (p : ℝ) ^ 2 := fun p hp ↦ by
      dsimp only [fdet]; rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ p ∈ Finset.range (M + 1), (p : ℝ) = ((M : ℝ) + 1) * (M : ℝ) / 2 := by
      have h := sum_range_cast_mul_two (M + 1); push_cast at h; linarith
    have h2 : ∑ p ∈ Finset.range (M + 1), (p : ℝ) ^ 2 =
        ((M : ℝ) + 1) * (M : ℝ) * (2 * (M : ℝ) + 1) / 6 := by
      have h := sum_range_cast_sq_mul_six (M + 1); push_cast at h; linarith
    rw [h1, h2]; push_cast; ring
  have hc_symm : ∀ M : ℕ, M < 2 * N - 1 → cCoeff M = cCoeff (2 * N - 2 - M) := fun M hM ↦ by
    have hrefl := antidiag_coeff_reflect hN1 hM fdet
    change cCoeff M = _ at hrefl; rw [hrefl]
    have hswap : ∀ p ∈ Finset.range N, ∀ q ∈ Finset.range N,
        (if p + q = 2 * N - 2 - M then fdet (N - 1 - p) (N - 1 - q) else 0) =
          if q + p = 2 * N - 2 - M then fdet q p else 0 := fun p hp q hq ↦ by
      have hp_lt : p < N := Finset.mem_range.mp hp
      have hq_lt : q < N := Finset.mem_range.mp hq
      rw [add_comm p q]
      split_ifs with hcond
      · dsimp only [fdet]
        rw [Nat.cast_sub (by omega : p ≤ N - 1), Nat.cast_sub (by omega : q ≤ N - 1),
          Nat.cast_sub hN1]; push_cast; ring
      · rfl
    rw [Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ hswap p hp q hq,
      Finset.sum_comm]
  have hc_nonneg_lt : ∀ M : ℕ, M < N - 1 → 0 ≤ cCoeff M := fun M hM ↦ by
    rw [hc_lt M (by omega)]
    have hM_le : (M : ℝ) ≤ (N : ℝ) - 2 := by
      have hc : ((M + 2 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hc; linarith
    have hN_real : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hquad : 0 ≤ 3 * (N : ℝ) ^ 2 - 6 * (N : ℝ) + 4 - (3 * (N : ℝ) - 2) * (M : ℝ) := by
      nlinarith
    have hprod : 0 ≤ (M : ℝ) * ((M : ℝ) + 1) *
        (3 * (N : ℝ) ^ 2 - 6 * (N : ℝ) + 4 - (3 * (N : ℝ) - 2) * (M : ℝ)) := by positivity
    linarith
  let Smid : Finset ℕ := {N - 2, N - 1, N}
  have hSmid_sub : Smid ⊆ Finset.range (2 * N - 1) := by
    intro m hm
    simp only [Smid, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum_split := (Finset.sum_sdiff (f := fun M ↦ cCoeff M * u ^ M) hSmid_sub).symm
  change ∑ M ∈ Finset.range (2 * N - 1), cCoeff M * u ^ M = _ at hsum_split
  rw [hsum_split]
  have hsdiff_nonneg : 0 ≤ ∑ M ∈ Finset.range (2 * N - 1) \ Smid, cCoeff M * u ^ M := by
    refine Finset.sum_nonneg fun M hM ↦ ?_
    obtain ⟨hM_range, hM_not⟩ := Finset.mem_sdiff.mp hM
    have hM_lt : M < 2 * N - 1 := Finset.mem_range.mp hM_range
    have hM_ne : M ≠ N - 1 := fun h ↦ hM_not (by simp [Smid, h])
    have hcM : 0 ≤ cCoeff M := by
      by_cases hlt : M < N - 1
      · exact hc_nonneg_lt M hlt
      · rw [hc_symm M hM_lt]; exact hc_nonneg_lt (2 * N - 2 - M) (by omega)
    exact mul_nonneg hcM (pow_nonneg hu_pos.le M)
  have hmid_pos : 0 < ∑ M ∈ Smid, cCoeff M * u ^ M := by
    have hne1 : N - 2 ∉ ({N - 1, N} : Finset ℕ) := by simp; omega
    have hne2 : N - 1 ∉ ({N} : Finset ℕ) := by simp; omega
    dsimp only [Smid]
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have hc_N2 : cCoeff (N - 2) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 3 := by
      rw [hc_lt (N - 2) (by omega), Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; ring
    have hc_N1 : cCoeff (N - 1) = -(N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
      rw [hc_lt (N - 1) (by omega), Nat.cast_sub hN1]; push_cast; ring
    have hc_N : cCoeff N = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 3 := by
      rw [hc_symm N (by omega), show 2 * N - 2 - N = N - 2 by omega, hc_N2]
    have huN1 : u ^ (N - 1) = u ^ (N - 2) * u := by
      rw [← pow_succ, show N - 2 + 1 = N - 1 by omega]
    have huN : u ^ N = u ^ (N - 2) * u ^ 2 := by
      rw [← pow_add, show N - 2 + 2 = N by omega]
    rw [hc_N2, hc_N1, hc_N, huN1, huN, ← add_assoc]
    have hfac : ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 3) * u ^ (N - 2) +
          (-(N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6) * (u ^ (N - 2) * u) +
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 3) * (u ^ (N - 2) * u ^ 2) =
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 3) * u ^ (N - 2) *
          ((u - 1 / 4) ^ 2 + 15 / 16) := by ring
    rw [hfac]
    have hN_real : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hN_coeff : 0 < (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 3 := by nlinarith
    have hu_pow : 0 < u ^ (N - 2) := pow_pos hu_pos (N - 2)
    have hquad_u : 0 < (u - 1 / 4) ^ 2 + 15 / 16 := by positivity
    positivity
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos (add_pos_of_nonneg_of_pos hsdiff_nonneg hmid_pos) (by positivity)

/-- For `3 ≤ N` and `σ_i, σ_j > 0`, `-hessianBlock N i j σ` is positive definite
(across both distinct and equal singular values). -/
theorem posDef_neg_hessianBlock {N d : ℕ} (hN : 3 ≤ N) (i j : Fin d) {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    (-hessianBlock N i j σ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_hessianBlock N i j σ).neg fun v hv ↦ ?_
  have hquad_eq : star v ⬝ᵥ ((-hessianBlock N i j σ) *ᵥ v) =
      -qN N (σ i) (σ j) * v 0 ^ 2 - 2 * pN N (σ i) (σ j) * v 0 * v 1 -
        qN N (σ j) (σ i) * v 1 ^ 2 := by
    rw [Matrix.neg_mulVec, dotProduct_neg]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, hessianBlock_zero_zero,
      hessianBlock_zero_one, hessianBlock_one_zero, hessianBlock_one_one]
    ring
  rw [hquad_eq]
  set q₀ := qN N (σ i) (σ j); set q₁ := qN N (σ j) (σ i); set p := pN N (σ i) (σ j)
  have hq₀ : q₀ < 0 := qN_neg (by omega) hi hj
  have hdet : 0 < q₀ * q₁ - p ^ 2 := by
    have hd := det_hessianBlock_pos hN i j hi hj
    rwa [Matrix.det_fin_two, hessianBlock_zero_zero, hessianBlock_one_one, hessianBlock_zero_one,
      hessianBlock_one_zero, ← sq] at hd
  have hid : (-q₀) * (-q₀ * v 0 ^ 2 - 2 * p * v 0 * v 1 - q₁ * v 1 ^ 2) =
      (q₀ * v 0 + p * v 1) ^ 2 + (q₀ * q₁ - p ^ 2) * v 1 ^ 2 := by ring
  have hrhs_pos : 0 < (q₀ * v 0 + p * v 1) ^ 2 + (q₀ * q₁ - p ^ 2) * v 1 ^ 2 := by
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro hv0; apply hv; ext c; fin_cases c <;> simp [hv0, hv1]
      rw [hv1]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by simp [hq₀.ne, hv0])) (by simp)
    · have hv1_sq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet hv1_sq)
  nlinarith

/-- Symmetric eigenvalue `qStar N s + pStar N s = -(1 / (2 s^2)) (1 - 1 / N)` of the limiting
isotropic `2 × 2` block (`1 ≤ N`, `s ≠ 0`). -/
theorem qStar_add_pStar {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≠ 0) :
    qStar N s + pStar N s = -(1 / (2 * s ^ 2)) * (1 - 1 / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [qStar_def, pStar_def]; field_simp [hs, hN0]; ring

/-- Antisymmetric eigenvalue `qStar N s - pStar N s = -(1 / (6 s^2)) (1 - 3 / N + 2 / N^2)` of the
limiting isotropic `2 × 2` block (`1 ≤ N`, `s ≠ 0`). -/
theorem qStar_sub_pStar {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≠ 0) :
    qStar N s - pStar N s =
      -(1 / (6 * s ^ 2)) * (1 - 3 / (N : ℝ) + 2 / (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [qStar_def, pStar_def]; field_simp [hs, hN0]; ring

/-- Strict negativity `qStar N s + pStar N s < 0` for `2 ≤ N` and `0 < s`. -/
theorem qStar_add_pStar_neg {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s) :
    qStar N s + pStar N s < 0 :=
  add_neg (qStar_neg hN hs) (pStar_neg hN hs)

/-- Strict negativity `qStar N s - pStar N s < 0` for `3 ≤ N` and `0 < s`. -/
theorem qStar_sub_pStar_neg {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s) :
    qStar N s - pStar N s < 0 := by
  rw [qStar_sub_pStar (by omega) hs.ne']
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hfac : 1 - 3 / (N : ℝ) + 2 / (N : ℝ) ^ 2 =
      (((N : ℝ) - 1) * ((N : ℝ) - 2)) / (N : ℝ) ^ 2 := by
    field_simp [hN_pos.ne']; ring
  rw [hfac]
  have hpos1 : 0 < 1 / (6 * s ^ 2) := by positivity
  have hnum : 0 < ((N : ℝ) - 1) * ((N : ℝ) - 2) := by nlinarith
  have hpos2 : 0 < (((N : ℝ) - 1) * ((N : ℝ) - 2)) / (N : ℝ) ^ 2 := div_pos hnum (by positivity)
  nlinarith

/-! ### 2. Definiteness and Rank Criteria for Embedded `2 × 2` Block Sums -/

private lemma isHermitian_neg_sum_blocks {d : ℕ} (B : Fin d → Fin d → Matrix (Fin 2) (Fin 2) ℝ)
    (hB : ∀ i j : Fin d, i < j → (B i j).IsHermitian) :
    (-(∑ i : Fin d, ∑ j ∈ Finset.Ioi i, iotaPair i j * B i j * (iotaPair i j)ᵀ)).IsHermitian := by
  refine (isSelfAdjoint_sum Finset.univ fun i _ ↦
    isSelfAdjoint_sum (Finset.Ioi i) fun j hj ↦ ?_).neg
  change (iotaPair i j * B i j * (iotaPair i j)ᵀ)ᴴ = iotaPair i j * B i j * (iotaPair i j)ᵀ
  have hBij : (B i j)ᵀ = B i j := by
    have h := hB i j (Finset.mem_Ioi.mp hj)
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  simp only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose, hBij, Matrix.mul_assoc]

private lemma dotProduct_neg_sum_blocks {d : ℕ} (B : Fin d → Fin d → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin d → ℝ) :
    star x ⬝ᵥ ((-(∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        iotaPair i j * B i j * (iotaPair i j)ᵀ)) *ᵥ x) =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        star ![x i, x j] ⬝ᵥ ((-B i j) *ᵥ ![x i, x j]) := by
  rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.sum_mulVec, dotProduct_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.sum_mulVec, dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_trivial, star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, iotaPair_transpose_mulVec, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, iotaPair_transpose_mulVec, Matrix.neg_mulVec, dotProduct_neg]

/-- If `2 ≤ d` and every `2 × 2` block `B i j` (`i < j`) is negative definite (`(-B i j).PosDef`),
then the embedded sum `A = ∑_{i < j} ι_{ij} B^{(ij)} ι_{ij}ᵀ` is negative definite
(`(-A).PosDef`). -/
theorem posDef_neg_sum_blocks {d : ℕ} (hd : 2 ≤ d)
    {B : Fin d → Fin d → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i j : Fin d, i < j → (-B i j).PosDef) :
    (-(∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        iotaPair i j * B i j * (iotaPair i j)ᵀ)).PosDef := by
  have hHerm : ∀ i j : Fin d, i < j → (B i j).IsHermitian := fun i j hij ↦ by
    simpa using (hB i j hij).isHermitian.neg
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_neg_sum_blocks B hHerm) fun x hx ↦ ?_
  rw [dotProduct_neg_sum_blocks]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, x i₀ ≠ 0 := Function.ne_iff.mp hx
  let j₀ : Fin d := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [j₀] at hval
    split_ifs at hval with h0
    · simp only at hval; omega
    · simp only at hval; exact h0 hval
  let a : Fin d := min i₀ j₀
  let b : Fin d := max i₀ j₀
  have hab : a < b := min_lt_max.mpr hij₀
  have hv_ne : (![x a, x b] : Fin 2 → ℝ) ≠ 0 := by
    rcases min_choice i₀ j₀ with ha | hb
    · intro h0
      have hxa : x a = 0 := congrFun h0 0
      rw [show a = i₀ from ha] at hxa
      exact hi₀ hxa
    · intro h0
      have hxb : x b = 0 := congrFun h0 1
      have hmax : b = i₀ := max_eq_left (min_eq_right_iff.mp hb)
      rw [hmax] at hxb
      exact hi₀ hxb
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j hj ↦
    (hB i j (Finset.mem_Ioi.mp hj)).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨a, Finset.mem_univ a, Finset.sum_pos' (fun j hj ↦
      (hB a j (Finset.mem_Ioi.mp hj)).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨b, Finset.mem_Ioi.mpr hab, (hB a b hab).dotProduct_mulVec_pos hv_ne⟩⟩

private lemma dotProduct_rankOne_ones (c : ℝ) (y : Fin 2 → ℝ) :
    star y ⬝ᵥ ((c • Matrix.vecMulVec ![1, 1] ![1, 1]) *ᵥ y) = c * (y 0 + y 1) ^ 2 := by
  rw [Matrix.smul_mulVec]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Pi.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma isHermitian_rankOne_ones (c : ℝ) :
    (c • Matrix.vecMulVec (![1, 1] : Fin 2 → ℝ) ![1, 1]).IsHermitian := by
  ext r col; fin_cases r <;> fin_cases col <;> simp

/-- If `B i j = -γ i j • vecMulVec ![1, 1] ![1, 1]` with `0 < γ i j` for all `i < j`, then
`-(∑_{i < j} ι_{ij} B^{(ij)} ι_{ij}ᵀ)` is positive semidefinite. -/
theorem posSemidef_neg_sum_rankOne_blocks {d : ℕ}
    {B : Fin d → Fin d → Matrix (Fin 2) (Fin 2) ℝ} {γ : Fin d → Fin d → ℝ}
    (hB : ∀ i j : Fin d, i < j → B i j = -γ i j • Matrix.vecMulVec ![1, 1] ![1, 1])
    (hγ : ∀ i j : Fin d, i < j → 0 < γ i j) :
    (-(∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        iotaPair i j * B i j * (iotaPair i j)ᵀ)).PosSemidef := by
  have hHerm : ∀ i j : Fin d, i < j → (B i j).IsHermitian := fun i j hij ↦ by
    rw [hB i j hij]; exact isHermitian_rankOne_ones (-γ i j)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_neg_sum_blocks B hHerm) fun x ↦ ?_
  rw [dotProduct_neg_sum_blocks]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  rw [hB i j hij, neg_smul, neg_neg, dotProduct_rankOne_ones]
  exact mul_nonneg (hγ i j hij).le (sq_nonneg _)

/-- When `3 ≤ d`, a sum of embedded rank-one blocks `B i j = -γ i j • vecMulVec ![1, 1] ![1, 1]`
with `0 < γ i j` is strictly negative definite (`(-A).PosDef`). -/
theorem posDef_neg_sum_rankOne_blocks_of_three_le {d : ℕ} (hd : 3 ≤ d)
    {B : Fin d → Fin d → Matrix (Fin 2) (Fin 2) ℝ} {γ : Fin d → Fin d → ℝ}
    (hB : ∀ i j : Fin d, i < j → B i j = -γ i j • Matrix.vecMulVec ![1, 1] ![1, 1])
    (hγ : ∀ i j : Fin d, i < j → 0 < γ i j) :
    (-(∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        iotaPair i j * B i j * (iotaPair i j)ᵀ)).PosDef := by
  have hpsd := posSemidef_neg_sum_rankOne_blocks hB hγ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ ((-(∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        iotaPair i j * B i j * (iotaPair i j)ᵀ)) *ᵥ x) =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, γ i j * (x i + x j) ^ 2 := by
    rw [dotProduct_neg_sum_blocks]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hB i j (Finset.mem_Ioi.mp hj), neg_smul, neg_neg, dotProduct_rankOne_ones]
    simp
  rw [hquad]
  have hnonneg : 0 ≤ ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, γ i j * (x i + x j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hγ i j (Finset.mem_Ioi.mp hj)).le (sq_nonneg _)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  have hall_outer := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hγ i j (Finset.mem_Ioi.mp hj)).le
      (sq_nonneg _))).mp hzero.symm
  have hpair : ∀ i j : Fin d, i < j → x i + x j = 0 := fun i j hij ↦ by
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk ↦
      mul_nonneg (hγ i k (Finset.mem_Ioi.mp hk)).le (sq_nonneg _))).mp
      (hall_outer i (Finset.mem_univ i)) j (Finset.mem_Ioi.mpr hij)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hinner).resolve_left (hγ i j hij).ne')
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let i₂ : Fin d := ⟨2, by omega⟩
  have h01 : x i₀ + x i₁ = 0 := hpair i₀ i₁ (by change (0 : ℕ) < 1; omega)
  have h02 : x i₀ + x i₂ = 0 := hpair i₀ i₂ (by change (0 : ℕ) < 2; omega)
  have h12 : x i₁ + x i₂ = 0 := hpair i₁ i₂ (by change (1 : ℕ) < 2; omega)
  have hx0 : x i₀ = 0 := by linarith
  ext m
  by_cases hm : m = i₀
  · simp [hm, hx0]
  · have hlt : i₀ < m := Nat.pos_of_ne_zero fun hval ↦ hm (Fin.ext hval)
    have h0m := hpair i₀ m hlt
    simp only [Pi.zero_apply]; linarith

/-- Explicit evaluation of `∑_{i < j} ι_{ij} B^{(ij)} ι_{ij}ᵀ` for `d = 2` and rank-one blocks. -/
theorem sum_rankOne_blocks_two {B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {γ : Fin 2 → Fin 2 → ℝ}
    (hB : ∀ i j : Fin 2, i < j → B i j = -γ i j • Matrix.vecMulVec ![1, 1] ![1, 1]) :
    (∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, iotaPair i j * B i j * (iotaPair i j)ᵀ) =
      -γ 0 1 • Matrix.vecMulVec ![1, 1] ![1, 1] := by
  have hiota : iotaPair (0 : Fin 2) 1 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [Fin.sum_univ_two, hIoi0, hIoi1, Finset.sum_singleton, Finset.sum_empty, add_zero, hiota,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hB 0 1 (by decide)]

/-- For `d = 2`, the kernel of `∑_{i < j} ι_{ij} B^{(ij)} ι_{ij}ᵀ` with rank-one blocks
`-γ_{ij} v vᵀ` (`γ_{ij} > 0`, `v = (1, 1)ᵀ`) is `span {(1, -1)ᵀ}`. -/
theorem ker_sum_rankOne_blocks_two {B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {γ : Fin 2 → Fin 2 → ℝ}
    (hB : ∀ i j : Fin 2, i < j → B i j = -γ i j • Matrix.vecMulVec ![1, 1] ![1, 1])
    (hγ : ∀ i j : Fin 2, i < j → 0 < γ i j) :
    LinearMap.ker (∑ i : Fin 2, ∑ j ∈ Finset.Ioi i,
        iotaPair i j * B i j * (iotaPair i j)ᵀ).mulVecLin =
      Submodule.span ℝ {![1, -1]} := by
  rw [sum_rankOne_blocks_two hB]
  have hγ01 : γ 0 1 ≠ 0 := (hγ 0 1 (by decide)).ne'
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hx
    rw [Matrix.smul_mulVec] at hx
    have hx0 := congrFun hx 0
    simp only [Pi.smul_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, one_mul,
      neg_mul, neg_eq_zero, mul_eq_zero] at hx0
    have hsum : x 0 + x 1 = 0 := hx0.resolve_left hγ01
    refine ⟨x 0, ?_⟩
    ext c; fin_cases c
    · simp
    · simp; linarith
  · rintro ⟨c, rfl⟩
    ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct]

/-- For `d = 2`, the embedded sum `∑_{i < j} ι_{ij} B^{(ij)} ι_{ij}ᵀ` of rank-one blocks
`-γ_{ij} v vᵀ` (`γ_{ij} > 0`) has rank `1`. -/
theorem rank_sum_rankOne_blocks_two {B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {γ : Fin 2 → Fin 2 → ℝ}
    (hB : ∀ i j : Fin 2, i < j → B i j = -γ i j • Matrix.vecMulVec ![1, 1] ![1, 1])
    (hγ : ∀ i j : Fin 2, i < j → 0 < γ i j) :
    (∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, iotaPair i j * B i j * (iotaPair i j)ᵀ).rank = 1 := by
  rw [sum_rankOne_blocks_two hB, rank_smul_real (neg_ne_zero.mpr (hγ 0 1 (by decide)).ne')]
  exact rank_vecMulVec_ones_two

/-! ### 3. Euclidean Concavity Dichotomy of DLN Entropy -/

/-- For `2 ≤ N`, `2 ≤ d`, `(N, d) ≠ (2, 2)`, and any `σ` with `∀ i, 0 < σ i`, the negated
Euclidean Hessian `-entropyEuclideanHessian N d σ` is positive definite. -/
theorem posDef_neg_entropyEuclideanHessian {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    (hNd : (N, d) ≠ (2, 2)) {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    (-entropyEuclideanHessian N d σ).PosDef := by
  rw [entropyEuclideanHessian_eq_sum_blocks (by omega) hpos]
  by_cases hN2 : N = 2
  · subst hN2
    have hd3 : 3 ≤ d := by
      by_contra hlt
      exact hNd (Prod.ext rfl (by omega))
    refine posDef_neg_sum_rankOne_blocks_of_three_le hd3
      (γ := fun i j ↦ 1 / (2 * (σ i + σ j) ^ 2))
      (fun i j _ ↦ ?_) (fun i j _ ↦ ?_)
    · rw [hessianBlock_two_eq_vecMulVec i j (hpos i) (hpos j), neg_smul]
    · have hs : 0 < σ i + σ j := add_pos (hpos i) (hpos j)
      positivity
  · exact posDef_neg_sum_blocks hd fun i j _ ↦
      posDef_neg_hessianBlock (by omega) i j (hpos i) (hpos j)

private lemma entropyEuclideanHessian_one {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    entropyEuclideanHessian 1 d σ = 0 := by
  rw [entropyEuclideanHessian_eq_sum_blocks le_rfl hpos]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hp1 : ∀ a b : ℝ, 0 < a → 0 < b → pN 1 a b = 0 := fun a b ha hb ↦ by
    rw [← pNSmooth_eq_pN le_rfl ha hb, pNSmooth_def, polyW_def]
    simp
  have hq1 : ∀ a b : ℝ, 0 < a → 0 < b → qN 1 a b = 0 := fun a b ha hb ↦ by
    rw [← qNSmooth_eq_qN le_rfl ha hb, qNSmooth_def, polyH_def, polyW_def]
    simp
  have hblk : hessianBlock 1 i j σ = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [hp1 _ _ (hpos _) (hpos _), hq1 _ _ (hpos _) (hpos _)]
  simp [hblk]

/-- For `1 ≤ N` and any `σ` with `∀ i, 0 < σ i`, `-entropyEuclideanHessian N d σ` is positive
semidefinite. -/
theorem posSemidef_neg_entropyEuclideanHessian {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) :
    (-entropyEuclideanHessian N d σ).PosSemidef := by
  by_cases hN1 : N = 1
  · subst hN1; rw [entropyEuclideanHessian_one hpos, neg_zero]; exact Matrix.PosSemidef.zero
  · by_cases hd1 : d ≤ 1
    · rw [entropyEuclideanHessian_eq_sum_blocks hN hpos]
      have hzero : (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
          iotaPair i j * hessianBlock N i j σ * (iotaPair i j)ᵀ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
          have hij : i < j := Finset.mem_Ioi.mp hj
          omega
      rw [hzero, neg_zero]; exact Matrix.PosSemidef.zero
    · by_cases hNd : (N, d) = (2, 2)
      · injection hNd with hN2 _
        subst hN2
        rw [entropyEuclideanHessian_eq_sum_blocks (by decide) hpos]
        refine posSemidef_neg_sum_rankOne_blocks
          (γ := fun i j ↦ 1 / (2 * (σ i + σ j) ^ 2))
          (fun i j _ ↦ ?_) (fun i j _ ↦ ?_)
        · rw [hessianBlock_two_eq_vecMulVec i j (hpos i) (hpos j), neg_smul]
        · have hs : 0 < σ i + σ j := add_pos (hpos i) (hpos j)
          positivity
      · exact (posDef_neg_entropyEuclideanHessian (by omega) (by omega) hNd hpos).posSemidef

private lemma segment_derivs_dlnEntropyChamber {N d : ℕ} (hN : 1 ≤ N) {x y : Fin d → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ dlnEntropyChamber N d ((1 - s) • x + s • y))
        (fderiv ℝ (dlnEntropyChamber N d) ((1 - t) • x + t • y) (y - x)) t ∧
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ (dlnEntropyChamber N d) ((1 - s) • x + s • y) (y - x))
        (-(star (y - x) ⬝ᵥ
          ((-entropyEuclideanHessian N d ((1 - t) • x + t • y)) *ᵥ (y - x)))) t := by
  let γ : ℝ → Fin d → ℝ := fun s ↦ (1 - s) • x + s • y
  have hpos : ∀ i, 0 < γ t i := fun i ↦ by
    rcases Set.mem_Icc.mp ht with ⟨ht0, ht1⟩
    dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hxi := hx i; have hyi := hy i
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simpa using hxi
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hxi.le) (mul_pos ht0' hyi)
  have hγ : HasDerivAt γ (y - x) t := by
    have hraw : HasDerivAt γ (((0 : ℝ) - 1) • x + (1 : ℝ) • y) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x).add
        ((hasDerivAt_id t).smul_const y)
    have hvec : ((0 : ℝ) - 1) • x + (1 : ℝ) • y = y - x := by ext i; simp; ring
    rwa [hvec] at hraw
  have hf1 := hasFDerivAt_dlnEntropyChamber hN hpos
  have hd1 : HasDerivAt (fun s ↦ dlnEntropyChamber N d (γ s))
      (fderiv ℝ (dlnEntropyChamber N d) (γ t) (y - x)) t := by
    rw [hf1.fderiv]
    exact hf1.comp_hasDerivAt t hγ
  let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (y - x)
  have hf2 := hasFDerivAt_fderiv_dlnEntropyChamber hN hpos
  have hd2_raw : HasDerivAt (fun s ↦ ev (fderiv ℝ (dlnEntropyChamber N d) (γ s)))
      (ev (fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) (γ t) (y - x))) t := by
    have hc := (ev.hasFDerivAt.comp (γ t) hf2).comp_hasDerivAt t hγ
    rwa [← hf2.fderiv] at hc
  have hquad : ev (fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) (γ t) (y - x)) =
      -(star (y - x) ⬝ᵥ ((-entropyEuclideanHessian N d (γ t)) *ᵥ (y - x))) := by
    change fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) (γ t) (y - x) (y - x) = _
    rw [fderiv_fderiv_dlnEntropyChamber_apply, Matrix.neg_mulVec, dotProduct_neg, neg_neg,
      star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad] at hd2_raw
  exact ⟨hd1, hd2_raw⟩

/-- Euclidean concavity of `dlnEntropyChamber N d` on `svChamber d` for all `1 ≤ N`. -/
theorem concaveOn_dlnEntropyChamber {N d : ℕ} (hN : 1 ≤ N) :
    ConcaveOn ℝ (svChamber d) (dlnEntropyChamber N d) := by
  refine ⟨convex_svChamber d, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx_pos := (mem_svChamber_iff.mp hx).2
  have hy_pos := (mem_svChamber_iff.mp hy).2
  let g : ℝ → ℝ := fun s ↦ dlnEntropyChamber N d ((1 - s) • x + s • y)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦
    (segment_derivs_dlnEntropyChamber hN hx_pos hy_pos ht).1.continuousAt.continuousWithinAt
  have hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) hg_cont
      (fun t ht ↦ (segment_derivs_dlnEntropyChamber hN hx_pos hy_pos
        (interior_subset ht)).1.hasDerivWithinAt)
      (fun t ht ↦ (segment_derivs_dlnEntropyChamber hN hx_pos hy_pos
        (interior_subset ht)).2.hasDerivWithinAt)
      fun t ht ↦ by
        have hseg_mem := convex_svChamber d hx hy
          (sub_nonneg.mpr (Set.mem_Icc.mp (interior_subset ht)).2)
          (Set.mem_Icc.mp (interior_subset ht)).1 (sub_add_cancel 1 t)
        have hpsd := posSemidef_neg_entropyEuclideanHessian hN (mem_svChamber_iff.mp hseg_mem).2
        exact neg_nonpos.mpr (hpsd.dotProduct_mulVec_nonneg (y - x))
  have hineq := hg_conc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have hg0 : g 0 = dlnEntropyChamber N d x := by simp [g]
  have hg1 : g 1 = dlnEntropyChamber N d y := by simp [g]
  have hgb : g (a • (0 : ℝ) + b • (1 : ℝ)) = dlnEntropyChamber N d (a • x + b • y) := by
    have h1b : 1 - (a • (0 : ℝ) + b • (1 : ℝ)) = a := by simp; linarith
    have hb' : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
    dsimp only [g]; rw [h1b, hb']
  rwa [hg0, hg1, hgb] at hineq

/-- Strict Euclidean concavity of `dlnEntropyChamber N d` on `svChamber d` for `2 ≤ N`, `2 ≤ d`,
and `(N, d) ≠ (2, 2)`. -/
theorem strictConcaveOn_dlnEntropyChamber {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    (hNd : (N, d) ≠ (2, 2)) :
    StrictConcaveOn ℝ (svChamber d) (dlnEntropyChamber N d) := by
  have hN1 : 1 ≤ N := by omega
  refine ⟨convex_svChamber d, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx_pos := (mem_svChamber_iff.mp hx).2
  have hy_pos := (mem_svChamber_iff.mp hy).2
  have hv_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  let g : ℝ → ℝ := fun s ↦ dlnEntropyChamber N d ((1 - s) • x + s • y)
  let g₁ : ℝ → ℝ := fun s ↦ fderiv ℝ (dlnEntropyChamber N d) ((1 - s) • x + s • y) (y - x)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦
    (segment_derivs_dlnEntropyChamber hN1 hx_pos hy_pos ht).1.continuousAt.continuousWithinAt
  have hg₁_anti : StrictAntiOn g₁ (Set.Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun t ht ↦ (segment_derivs_dlnEntropyChamber hN1 hx_pos hy_pos
        (Set.Ioo_subset_Icc_self ht)).2.continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (interior_subset ht)
    rw [(segment_derivs_dlnEntropyChamber hN1 hx_pos hy_pos ht_icc).2.deriv]
    have hseg_mem := convex_svChamber d hx hy (sub_nonneg.mpr (Set.mem_Icc.mp ht_icc).2)
      (Set.mem_Icc.mp ht_icc).1 (sub_add_cancel 1 t)
    have hpd := posDef_neg_entropyEuclideanHessian hN hd hNd (mem_svChamber_iff.mp hseg_mem).2
    exact neg_lt_zero.mpr (hpd.dotProduct_mulVec_pos hv_ne)
  have hderiv_anti : StrictAntiOn (deriv g) (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    exact hg₁_anti.congr fun t ht ↦
      ((segment_derivs_dlnEntropyChamber hN1 hx_pos hy_pos
        (Set.Ioo_subset_Icc_self ht)).1.deriv).symm
  have hg_sconc : StrictConcaveOn ℝ (Set.Icc 0 1) g :=
    hderiv_anti.strictConcaveOn_of_deriv (convex_Icc 0 1) hg_cont
  have hineq := hg_sconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  have hg0 : g 0 = dlnEntropyChamber N d x := by simp [g]
  have hg1 : g 1 = dlnEntropyChamber N d y := by simp [g]
  have hgb : g (a • (0 : ℝ) + b • (1 : ℝ)) = dlnEntropyChamber N d (a • x + b • y) := by
    have h1b : 1 - (a • (0 : ℝ) + b • (1 : ℝ)) = a := by simp; linarith
    have hb' : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
    dsimp only [g]; rw [h1b, hb']
  rwa [hg0, hg1, hgb] at hineq

/-- In the exceptional case `(N, d) = (2, 2)`, the kernel of `entropyEuclideanHessian 2 2 σ` on
`svChamber 2` is `span {(1, -1)ᵀ}`. -/
theorem ker_entropyEuclideanHessian_two_two {σ : Fin 2 → ℝ} (hσ : σ ∈ svChamber 2) :
    LinearMap.ker (entropyEuclideanHessian 2 2 σ).mulVecLin =
      Submodule.span ℝ {![1, -1]} := by
  have hpos := (mem_svChamber_iff.mp hσ).2
  rw [entropyEuclideanHessian_eq_sum_blocks (by decide) hpos]
  refine ker_sum_rankOne_blocks_two (γ := fun i j ↦ 1 / (2 * (σ i + σ j) ^ 2))
    (fun i j _ ↦ ?_) (fun i j _ ↦ ?_)
  · rw [hessianBlock_two_eq_vecMulVec i j (hpos i) (hpos j), neg_smul]
  · have hs : 0 < σ i + σ j := add_pos (hpos i) (hpos j)
    positivity

/-- In the exceptional case `(N, d) = (2, 2)`, `entropyEuclideanHessian 2 2 σ` has rank `1` at
every point `σ ∈ svChamber 2`. -/
theorem rank_entropyEuclideanHessian_two_two {σ : Fin 2 → ℝ} (hσ : σ ∈ svChamber 2) :
    (entropyEuclideanHessian 2 2 σ).rank = 1 := by
  have hpos := (mem_svChamber_iff.mp hσ).2
  rw [entropyEuclideanHessian_eq_sum_blocks (by decide) hpos]
  refine rank_sum_rankOne_blocks_two (γ := fun i j ↦ 1 / (2 * (σ i + σ j) ^ 2))
    (fun i j _ ↦ ?_) (fun i j _ ↦ ?_)
  · rw [hessianBlock_two_eq_vecMulVec i j (hpos i) (hpos j), neg_smul]
  · have hs : 0 < σ i + σ j := add_pos (hpos i) (hpos j)
    positivity

private lemma dlnEntropyChamber_two_two_eq {σ : Fin 2 → ℝ} (h0 : 0 ≤ σ 0) (h1 : 0 ≤ σ 1) :
    dlnEntropyChamber 2 2 σ =
      TauCeti.orthogonalGroupVolume 2 + (1 / 2 : ℝ) * Real.log (σ 0 + σ 1) := by
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have hphi : phiN 2 (σ 0 ^ ((1 : ℝ) / 2)) (σ 1 ^ ((1 : ℝ) / 2)) = σ 0 + σ 1 := by
    rw [phiN_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hp0 : (σ 0 ^ ((1 : ℝ) / 2)) ^ 2 = σ 0 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
    have hp1 : (σ 1 ^ ((1 : ℝ) / 2)) ^ 2 = σ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1]; norm_num
    norm_num at hp0 hp1 ⊢
    linarith
  rw [dlnEntropyChamber_def, Fin.sum_univ_two, hIoi0, hIoi1, Finset.sum_singleton,
    Finset.sum_empty, add_zero]
  push_cast; rw [hphi]; ring

/-- Failure of strict Euclidean concavity in the exceptional case `(N, d) = (2, 2)`:
`dlnEntropyChamber 2 2` is constant along segments of constant trace `σ_1 + σ_2 = const` inside
`svChamber 2`. -/
theorem not_strictConcaveOn_dlnEntropyChamber_two_two :
    ¬ StrictConcaveOn ℝ (svChamber 2) (dlnEntropyChamber 2 2) := by
  intro hsconc
  let x : Fin 2 → ℝ := ![3, 1]
  let y : Fin 2 → ℝ := ![2, 2]
  have hx : x ∈ svChamber 2 := by
    rw [mem_svChamber_iff]
    exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢,
      fun i ↦ by fin_cases i <;> norm_num [x]⟩
  have hy : y ∈ svChamber 2 := by
    rw [mem_svChamber_iff]
    exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢,
      fun i ↦ by fin_cases i <;> norm_num [y]⟩
  have hxy : x ≠ y := fun h ↦ by have h0 := congrFun h 0; norm_num [x, y] at h0
  have hlt := hsconc.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hx_val : dlnEntropyChamber 2 2 x =
      TauCeti.orthogonalGroupVolume 2 + (1 / 2 : ℝ) * Real.log 4 := by
    rw [dlnEntropyChamber_two_two_eq (by norm_num [x]) (by norm_num [x])]
    norm_num [x]
  have hy_val : dlnEntropyChamber 2 2 y =
      TauCeti.orthogonalGroupVolume 2 + (1 / 2 : ℝ) * Real.log 4 := by
    rw [dlnEntropyChamber_two_two_eq (by norm_num [y]) (by norm_num [y])]
    norm_num [y]
  have hmid : ((1 : ℝ) / 2) • x + ((1 : ℝ) / 2) • y = ![5 / 2, 3 / 2] := by
    ext i; fin_cases i <;> norm_num [x, y]
  have hmid_val : dlnEntropyChamber 2 2 (((1 : ℝ) / 2) • x + ((1 : ℝ) / 2) • y) =
      TauCeti.orthogonalGroupVolume 2 + (1 / 2 : ℝ) * Real.log 4 := by
    rw [hmid, dlnEntropyChamber_two_two_eq (by norm_num) (by norm_num)]
    norm_num
  rw [hx_val, hy_val, hmid_val, smul_eq_mul] at hlt
  linarith

end Papers.arxiv_2512_06137
