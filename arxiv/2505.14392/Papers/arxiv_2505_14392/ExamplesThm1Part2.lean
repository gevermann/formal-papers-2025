module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2505_14392.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Papers.arxiv_2505_14392.BaseSums
import Papers.arxiv_2505_14392.BauerRamanujanPattern12
import Papers.arxiv_2505_14392.BauerRamanujanRem2
import Papers.arxiv_2505_14392.BivariateTheorems
import Papers.arxiv_2505_14392.GammaKernel
import Papers.arxiv_2505_14392.HypergeometricSums
import Papers.arxiv_2505_14392.MainTheorems
import Papers.arxiv_2505_14392.PochhammerBridge

/-!
# Theorem 1 Accelerations: Examples 19–33 and Remarks 1–2

This module proves under standard Lean axioms Examples 19–33 and Remarks 1–2 from Section 4.1 of
John M. Campbell, *An iterative approach toward hypergeometric accelerations*
(`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.example_19`–`Papers.arxiv_2505_14392.example_32`: fourteen
  convergence-rate-`-1/4` accelerated series for algebraic radicals, nested radicals, and `π`
  derived from Theorem 1 (`thm1_hasSum_of_term_eq`).
* `Papers.arxiv_2505_14392.remark_1_chu_1`, `Papers.arxiv_2505_14392.remark_1_chu_2`: the
  two recovered Chu series from Remark 1.
* `Papers.arxiv_2505_14392.example_33`: the conditionally convergent Bauer–Ramanujan-rate
  (`z = -1`) series for `8 * log 2 / 3` via pattern `(1, 2)` (`thm1_pattern12_tendsto_of_term_eq`).
* `Papers.arxiv_2505_14392.remark_2_mapleBR1`, `Papers.arxiv_2505_14392.remark_2_mapleBR2`:
  the two Bauer–Ramanujan-rate series for `8 * √2 / π` from Remark 2 via
  `rem2_tendsto_of_term_eq` and `rem2_hasSum_of_term_eq`.

## Source correspondence

* Section 4.1 (`IterativeV227.tex`, lines 449–498, 529–556, 566–595, 894–1015, 1370–1555).

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2505_14392

/-! ### Internal Gamma, Pochhammer, and base-sum helpers -/

private theorem add_nat_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x + m ≠ 0 := by
  positivity

private theorem ne_neg_nat_of_pos' {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem add_nat_ne_zero_of_neg_unit {x : ℝ} (hx0 : -1 < x) (hx1 : x < 0) (m : ℕ) :
    x + m ≠ 0 := by
  rcases m with _ | m
  · simp only [Nat.cast_zero, add_zero]; exact hx1.ne
  · push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem ne_neg_nat_of_neg_unit {x : ℝ} (hx0 : -1 < x) (hx1 : x < 0) (m : ℕ) :
    x ≠ -(m : ℝ) := fun hm ↦ add_nat_ne_zero_of_neg_unit hx0 hx1 m (by linarith)

private theorem gamma_add_two_of_pos {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 2) = (x + 1) * x * Real.Gamma x := by
  rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
    Real.Gamma_add_one hx.ne']
  ring

private theorem gamma_add_three_of_pos {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 3) = (x + 2) * (x + 1) * x * Real.Gamma x := by
  rw [show x + 3 = (x + 2) + 1 by ring, Real.Gamma_add_one (by positivity),
    gamma_add_two_of_pos hx]
  ring

private theorem gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

private theorem gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_two, mul_one]

private theorem gamma_four : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_three]
  norm_num

private theorem gamma_five : Real.Gamma 5 = 24 := by
  rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_four]
  norm_num

private theorem hp_1_1 (a b : ℝ) (j : ℕ) :
    hyperPochhammer [a] [b] j = pochhammer a j / pochhammer b j := by
  simp only [hyperPochhammer_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]

private theorem hp_2_2 (a₁ a₂ b₁ b₂ : ℝ) (j : ℕ) :
    hyperPochhammer [a₁, a₂] [b₁, b₂] j =
      pochhammer a₁ j * pochhammer a₂ j / (pochhammer b₁ j * pochhammer b₂ j) := by
  simp only [hyperPochhammer_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]

private theorem hp_3_3 (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (j : ℕ) :
    hyperPochhammer [a₁, a₂, a₃] [b₁, b₂, b₃] j =
      pochhammer a₁ j * pochhammer a₂ j * pochhammer a₃ j /
        (pochhammer b₁ j * pochhammer b₂ j * pochhammer b₃ j) := by
  simp only [hyperPochhammer_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  ring

private theorem hp_4_4 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) (j : ℕ) :
    hyperPochhammer [a₁, a₂, a₃, a₄] [b₁, b₂, b₃, b₄] j =
      pochhammer a₁ j * pochhammer a₂ j * pochhammer a₃ j * pochhammer a₄ j /
        (pochhammer b₁ j * pochhammer b₂ j * pochhammer b₃ j * pochhammer b₄ j) := by
  simp only [hyperPochhammer_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  ring

private theorem poch_shift1 {x : ℝ} (hx : 0 < x) (j : ℕ) :
    pochhammer (x + 1) j = pochhammer x j * ((x + j) / x) :=
  pochhammer_add_one hx.ne' j

private theorem poch_shift2 {x : ℝ} (hx : 0 < x) (j : ℕ) :
    pochhammer (x + 2) j = pochhammer x j * ((x + j) * (x + 1 + j) / (x * (x + 1))) :=
  pochhammer_add_two hx.ne' (by positivity) j

private theorem gammaKernelSum_one_left {u₁ u₂ l₂ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ ≠ -(k : ℝ)) (hu₂ : ∀ k : ℕ, u₂ ≠ -(k : ℝ))
    (hl₂ : ∀ k : ℕ, l₂ + k ≠ 0) (hconv : 0 < l₂ - u₁ - u₂) :
    gammaKernelSum u₁ u₂ 1 l₂ =
      Real.Gamma u₁ * Real.Gamma u₂ * Real.Gamma (l₂ - u₁ - u₂) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂)) := by
  simpa only [gammaKernelSum_def, gammaKernelTerm_def] using
    tsum_gammaKernel_one_left hu₁ hu₂ hl₂ hconv

private theorem gammaKernelSum_one_right {u₁ u₂ l₁ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ ≠ -(k : ℝ)) (hu₂ : ∀ k : ℕ, u₂ ≠ -(k : ℝ))
    (hl₁ : ∀ k : ℕ, l₁ + k ≠ 0) (hconv : 0 < l₁ - u₁ - u₂) :
    gammaKernelSum u₁ u₂ l₁ 1 =
      Real.Gamma u₁ * Real.Gamma u₂ * Real.Gamma (l₁ - u₁ - u₂) /
        (Real.Gamma (l₁ - u₁) * Real.Gamma (l₁ - u₂)) := by
  simpa only [gammaKernelSum_def, gammaKernelTerm_def] using
    tsum_gammaKernel_one_right hu₁ hu₂ hl₁ hconv

private theorem gammaKernelSum_reciprocal_pair_eq {x y l₁ l₂ S : ℝ}
    (hx0 : 0 < x) (hy0 : 0 < y) (hl₁ : l₁ = x + 1) (hl₂ : l₂ = y + 1)
    (hs : HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + x) * ((k : ℝ) + y))) S) :
    gammaKernelSum x y l₁ l₂ = S := by
  subst hl₁; subst hl₂
  rw [gammaKernelSum_def, ← hs.tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def,
    show x + 1 + (k : ℝ) = (x + k) + 1 by ring,
    show y + 1 + (k : ℝ) = (y + k) + 1 by ring]
  have h1 : 0 < x + (k : ℝ) := by positivity
  have h2 : 0 < y + (k : ℝ) := by positivity
  have h3 : (k : ℝ) + x ≠ 0 := by positivity
  have h4 : (k : ℝ) + y ≠ 0 := by positivity
  rw [Real.Gamma_add_one h1.ne', Real.Gamma_add_one h2.ne']
  have hg1 : Real.Gamma (x + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos h1).ne'
  have hg2 : Real.Gamma (y + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos h2).ne'
  field_simp [hg1, hg2, h1.ne', h2.ne', h3, h4]
  ring

private theorem gammaKernelSum_watson_eq {r q W : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hs : HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval r /
      (((k : ℝ) + 1) * (ascPochhammer ℝ k).eval q)) W) :
    gammaKernelSum r 1 2 q = (Real.Gamma r / Real.Gamma q) * W := by
  rw [gammaKernelSum_def, ← (hs.mul_left (Real.Gamma r / Real.Gamma q)).tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def,
    Gamma_add_nat_eq_mul_pochhammer (add_nat_ne_zero_of_pos hr) k,
    Gamma_add_nat_eq_mul_pochhammer (add_nat_ne_zero_of_pos hq) k,
    add_comm (1 : ℝ) (k : ℝ), Real.Gamma_nat_eq_factorial k,
    show (2 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial (k + 1), Nat.factorial_succ, Nat.cast_mul]
  simp_rw [← pochhammer_def]
  have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hp : pochhammer q k ≠ 0 := pochhammer_ne_zero_of_pos hq k
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hGq, hp, hk, hk1]
  push_cast; ring

private theorem gammaKernelSum_one_half_two_three_halves :
    gammaKernelSum 1 (1 / 2) 2 (3 / 2) = 4 * Real.log 2 := by
  rw [gammaKernelSum_def, ← (hasSum_alternatingHarmonic_paired.mul_left 4).tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def,
    add_comm (1 : ℝ) (k : ℝ), Real.Gamma_nat_eq_factorial k,
    show (2 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial (k + 1), Nat.factorial_succ, Nat.cast_mul,
    show (3 / 2 : ℝ) + (k : ℝ) = (1 / 2 + (k : ℝ)) + 1 by ring,
    Real.Gamma_add_one (by positivity : (1 / 2 : ℝ) + k ≠ 0)]
  have hg : Real.Gamma (1 / 2 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 1 / 2 + (k : ℝ) ≠ 0 := by positivity
  have h3 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h4 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hg, hk, h1, h2, h3, h4]
  push_cast; ring

/-! ### Examples 19–32 (`HasSum` evaluations via Theorem 1) -/

/-- Example 19 (`IterativeV227.tex`, line 1370; eq. `20250420323PM1A` at line 449):
`13 * 32^(1/6) = ∑' j, (-1/4)^j * hyperPochhammer [-1/24, 5/12, 11/24] [1, 25/24, 37/24] j *`
`(120*j + 23)`. -/
theorem example_19 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [-1 / 24, 5 / 12, 11 / 24] [1, 25 / 24, 37 / 24] j *
          (120 * (j : ℝ) + 23))
      (13 * (32 : ℝ) ^ (1 / 6 : ℝ)) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 6) (b := 5 / 6) (c := 3 / 4) (d := 0) (e := 1 / 4)
    (f := 1 / 4) (n := 5 / 6) (K := 156 / 133) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (5 / 12) (13 / 12) 1 (19 / 12) =
        Real.Gamma (5 / 12) * Real.Gamma (13 / 12) * Real.Gamma (1 / 12) /
          (Real.Gamma (7 / 6) * Real.Gamma (1 / 2)) := by
      have h := gammaKernelSum_one_left (u₁ := 5 / 12) (u₂ := 13 / 12) (l₂ := 19 / 12)
        (ne_neg_nat_of_pos' (by norm_num)) (ne_neg_nat_of_pos' (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG31 : Real.Gamma (31 / 12 : ℝ) = (19 / 12) * (7 / 12) * Real.Gamma (7 / 12) := by
      rw [show (31 / 12 : ℝ) = 7 / 12 + 2 by norm_num, gamma_add_two_of_pos (by norm_num)]
      ring
    have hG76 : Real.Gamma (7 / 6 : ℝ) = (1 / 6) * Real.Gamma (1 / 6) := by
      rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG512 : Real.Gamma (5 / 12 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG1312 : Real.Gamma (13 / 12 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG16 : Real.Gamma (1 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2pow : (2 : ℝ) ^ (5 / 6 : ℝ) = (32 : ℝ) ^ (1 / 6 : ℝ) := by
      refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 6 ≠ 0)).mp ?_
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hbase, gamma_three, hG31, hG76, Real.Gamma_one_half_eq]
    field_simp [hG512, hG1312, hG16, hpi]
    rw [mul_assoc _ (Real.Gamma (7 / 12)) (Real.Gamma (1 / 12)),
      mul_comm (Real.Gamma (7 / 12)), Gamma_one_twelfth_mul_Gamma_seven_twelfths, h2pow]
    ring
  · rw [thm1KernelPoly_def, hp_3_3]
    norm_num only
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, poch_shift1 (by norm_num) j,
      pochhammer_two_eq j,
      show (25 / 24 : ℝ) = 1 / 24 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (37 / 24 : ℝ) = 13 / 24 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (31 / 12 : ℝ) = 7 / 12 + 2 by norm_num, poch_shift2 (by norm_num) j]
    have h1 : pochhammer (5 / 12 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (1 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (7 / 12 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (1 / 24 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (13 / 24 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h6 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5, h6]
    ring

/-- Example 20 (`IterativeV227.tex`, line 1376; eq. `fourth20250420` at line 462):
`64 * 108^(1/6) / 3 = ∑' j, (-1/4)^j * hyperPochhammer [1/12, 7/12, 5/6] [1, 4/3, 5/3] j *`
`(60*j + 47)`. -/
theorem example_20 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [1 / 12, 7 / 12, 5 / 6] [1, 4 / 3, 5 / 3] j *
          (60 * (j : ℝ) + 47))
      (64 * (108 : ℝ) ^ (1 / 6 : ℝ) / 3) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 6) (b := 1 / 6) (c := 2 / 3) (d := 1 / 6) (e := 2 / 3)
    (f := 0) (n := 2 / 3) (K := 12) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (1 / 6) (5 / 6) 1 (4 / 3) =
        Real.Gamma (1 / 6) * Real.Gamma (5 / 6) * Real.Gamma (1 / 3) /
          (Real.Gamma (7 / 6) * Real.Gamma (1 / 2)) := by
      have h := gammaKernelSum_one_left (u₁ := 1 / 6) (u₂ := 5 / 6) (l₂ := 4 / 3)
        (ne_neg_nat_of_pos' (by norm_num)) (ne_neg_nat_of_pos' (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG73 : Real.Gamma (7 / 3 : ℝ) = (4 / 3) * (1 / 3) * Real.Gamma (1 / 3) := by
      rw [show (7 / 3 : ℝ) = 1 / 3 + 2 by norm_num, gamma_add_two_of_pos (by norm_num)]
      ring
    have hG76 : Real.Gamma (7 / 6 : ℝ) = (1 / 6) * Real.Gamma (1 / 6) := by
      rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG16 : Real.Gamma (1 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG56 : Real.Gamma (5 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG13 : Real.Gamma (1 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have h2p : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    have h108 : (108 : ℝ) ^ (1 / 6 : ℝ) = 6 / (Real.sqrt 3 * (2 : ℝ) ^ (2 / 3 : ℝ)) := by
      refine (eq_div_iff (by positivity)).mpr ?_
      refine (pow_left_inj₀ (by positivity) (by norm_num) (by norm_num : 6 ≠ 0)).mp ?_
      have ha : ((108 : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = 108 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hb : (Real.sqrt 3) ^ (6 : ℕ) = 27 := by
        rw [show (Real.sqrt 3) ^ (6 : ℕ) = (Real.sqrt 3 ^ 2) ^ 3 by ring,
          Real.sq_sqrt (by norm_num)]
        norm_num
      have hc : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (6 : ℕ) = 16 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [mul_pow, mul_pow, ha, hb, hc]
      norm_num
    rw [hbase, gamma_three, hG73, hG76, Real.Gamma_one_half_eq, Gamma_one_sixth, h108]
    field_simp [hG16, hG56, hG13, hpi, hs3, h2p]
    ring
  · rw [thm1KernelPoly_def, hp_3_3]
    norm_num only
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, poch_shift1 (by norm_num) j,
      pochhammer_two_eq j,
      show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (1 / 6 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (1 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (2 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (4 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 21 (`IterativeV227.tex`, line 1382; eq. `20250508731AM1A` at line 474):
`24 / √(2 - √2) = ∑' j, (-1/4)^j * hyperPochhammer [3/16, 5/8, 11/16] [7/8, 1, 11/8] j *`
`(80*j + 33)`. -/
theorem example_21 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [3 / 16, 5 / 8, 11 / 16] [7 / 8, 1, 11 / 8] j *
          (80 * (j : ℝ) + 33))
      (24 / Real.sqrt (2 - Real.sqrt 2)) := by
  refine thm1_hasSum_of_term_eq (a := -1 / 8) (b := -1 / 8) (c := 0) (d := -1 / 8) (e := 1 / 2)
    (f := 1 / 4) (n := 1) (K := 128 / 7) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (1 / 8) (3 / 8) (3 / 4) 1 =
        Real.Gamma (1 / 8) * Real.Gamma (3 / 8) * Real.Gamma (1 / 4) /
          (Real.Gamma (5 / 8) * Real.Gamma (3 / 8)) := by
      have h := gammaKernelSum_one_right (u₁ := 1 / 8) (u₂ := 3 / 8) (l₁ := 3 / 4)
        (ne_neg_nat_of_pos' (by norm_num)) (ne_neg_nat_of_pos' (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG114 : Real.Gamma (11 / 4 : ℝ) = (7 / 4) * (3 / 4) * Real.Gamma (3 / 4) := by
      rw [show (11 / 4 : ℝ) = 3 / 4 + 2 by norm_num, gamma_add_two_of_pos (by norm_num)]
      ring
    have hG18 : Real.Gamma (1 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG38 : Real.Gamma (3 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG58 : Real.Gamma (5 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsub : Real.sqrt (2 - Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hadd : Real.sqrt (2 + Real.sqrt 2) ≠ 0 := by positivity
    have hab : Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (2 + Real.sqrt 2) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by linarith)]
      congr 1; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hrad_inv : Real.sqrt (2 - Real.sqrt 2) = Real.sqrt 2 / Real.sqrt (2 + Real.sqrt 2) :=
      (eq_div_iff hadd).mpr hab
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hbase, hG114, gamma_two]
    field_simp [hG18, hG38, hG58, hsub]
    rw [mul_assoc _ (Real.Gamma (3 / 8)) (Real.Gamma (5 / 8)),
      Gamma_three_eighths_mul_Gamma_five_eighths,
      mul_assoc _ (Real.Gamma (3 / 4)) (Real.Gamma (1 / 4)),
      mul_comm (Real.Gamma (3 / 4)) (Real.Gamma (1 / 4)),
      Gamma_one_fourth_mul_Gamma_three_fourths, hrad_inv]
    field_simp [hadd]
    ring_nf
    rw [h2sq]
    ring
  · rw [thm1KernelPoly_def, hp_3_3]
    norm_num only
    rw [pochhammer_two_eq j,
      show (15 / 8 : ℝ) = 7 / 8 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (1 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (5 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (7 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (11 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 22 (`IterativeV227.tex`, line 1388; eq. `20250508747MSAMA1A` at line 480):
`48 * √(4 - 2*√2) = ∑' j, (-1/4)^j * hyperPochhammer [15/16, 9/8, 23/16] [1, 11/8, 15/8] j *`
`(80*j + 69)`. -/
theorem example_22 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [15 / 16, 9 / 8, 23 / 16] [1, 11 / 8, 15 / 8] j *
          (80 * (j : ℝ) + 69))
      (48 * Real.sqrt (4 - 2 * Real.sqrt 2)) := by
  refine thm1_hasSum_of_term_eq (a := -1 / 8) (b := -1 / 8) (c := 0) (d := 7 / 8) (e := 0)
    (f := 3 / 4) (n := 1) (K := 128 / 11) (by norm_num)
    (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; exact add_nat_ne_zero_of_neg_unit (by norm_num) (by norm_num) m)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (5 / 8) (-(1 / 8)) (7 / 4) 1 =
        Real.Gamma (5 / 8) * Real.Gamma (-(1 / 8)) * Real.Gamma (5 / 4) /
          (Real.Gamma (9 / 8) * Real.Gamma (15 / 8)) := by
      have h := gammaKernelSum_one_right (u₁ := 5 / 8) (u₂ := -(1 / 8)) (l₁ := 7 / 4)
        (ne_neg_nat_of_pos' (by norm_num))
        (ne_neg_nat_of_neg_unit (by norm_num) (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG154 : Real.Gamma (15 / 4 : ℝ) =
        (11 / 4) * (7 / 4) * (3 / 4) * Real.Gamma (3 / 4) := by
      rw [show (15 / 4 : ℝ) = 3 / 4 + 3 by norm_num, gamma_add_three_of_pos (by norm_num)]
      ring
    have hG54 : Real.Gamma (5 / 4 : ℝ) = (1 / 4) * Real.Gamma (1 / 4) := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG98 : Real.Gamma (9 / 8 : ℝ) = (1 / 8) * Real.Gamma (1 / 8) := by
      rw [show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG158 : Real.Gamma (15 / 8 : ℝ) = (7 / 8) * Real.Gamma (7 / 8) := by
      rw [show (15 / 8 : ℝ) = 7 / 8 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hGm18 : Real.Gamma (-(1 / 8 : ℝ)) ≠ 0 :=
      Real.Gamma_ne_zero (ne_neg_nat_of_neg_unit (by norm_num) (by norm_num))
    have hG58 : Real.Gamma (5 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG18 : Real.Gamma (1 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG78 : Real.Gamma (7 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hsq_rad : Real.sqrt 2 * Real.sqrt (2 - Real.sqrt 2) =
        Real.sqrt (4 - 2 * Real.sqrt 2) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hsub : Real.sqrt (2 - Real.sqrt 2) ≠ 0 := by
      have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    rw [hbase, hG154, gamma_two, hG54, hG98, hG158]
    field_simp [hGm18, hG58, hG18, hG78]
    rw [mul_assoc _ (Real.Gamma (1 / 8)) (Real.Gamma (7 / 8)),
      Gamma_one_eighth_mul_Gamma_seven_eighths,
      show 128 * 3 * Real.Gamma (3 / 4) * 8 ^ 2 * Real.Gamma (1 / 4) =
          128 * 3 * 8 ^ 2 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring,
      Gamma_one_fourth_mul_Gamma_three_fourths]
    field_simp [hsub]
    rw [← hsq_rad]; ring
  · rw [thm1KernelPoly_def, hp_3_3]
    norm_num only
    rw [pochhammer_two_eq j,
      show (19 / 8 : ℝ) = 11 / 8 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (5 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (9 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (11 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (15 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 23 (`IterativeV227.tex`, line 1394; eq. `202354305038755A4M1A` at line 486):
`40 * √(4 - 2*√2) = ∑' j, (-1/4)^j * hyperPochhammer [9/16, 7/8, 17/16] [1, 9/8, 13/8] j *`
`(80*j + 51)`. -/
theorem example_23 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [9 / 16, 7 / 8, 17 / 16] [1, 9 / 8, 13 / 8] j *
          (80 * (j : ℝ) + 51))
      (40 * Real.sqrt (4 - 2 * Real.sqrt 2)) := by
  refine thm1_hasSum_of_term_eq (a := -1 / 8) (b := -1 / 8) (c := 0) (d := 7 / 8) (e := 3 / 4)
    (f := 1) (n := 1) (K := 640 / 231) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (7 / 8) (5 / 8) (7 / 4) 1 =
        Real.Gamma (7 / 8) * Real.Gamma (5 / 8) * Real.Gamma (1 / 4) /
          (Real.Gamma (7 / 8) * Real.Gamma (9 / 8)) := by
      have h := gammaKernelSum_one_right (u₁ := 7 / 8) (u₂ := 5 / 8) (l₁ := 7 / 4)
        (ne_neg_nat_of_pos' (by norm_num)) (ne_neg_nat_of_pos' (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG154 : Real.Gamma (15 / 4 : ℝ) =
        (11 / 4) * (7 / 4) * (3 / 4) * Real.Gamma (3 / 4) := by
      rw [show (15 / 4 : ℝ) = 3 / 4 + 3 by norm_num, gamma_add_three_of_pos (by norm_num)]
      ring
    have hG98 : Real.Gamma (9 / 8 : ℝ) = (1 / 8) * Real.Gamma (1 / 8) := by
      rw [show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG58 : Real.Gamma (5 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG18 : Real.Gamma (1 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG78 : Real.Gamma (7 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hsq_rad : Real.sqrt 2 * Real.sqrt (2 - Real.sqrt 2) =
        Real.sqrt (4 - 2 * Real.sqrt 2) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hsub : Real.sqrt (2 - Real.sqrt 2) ≠ 0 := by
      have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    rw [hbase, hG154, gamma_two, hG98]
    field_simp [hG58, hG18, hG78]
    rw [mul_assoc _ (Real.Gamma (7 / 8)) (Real.Gamma (1 / 8)),
      mul_comm (Real.Gamma (7 / 8)), Gamma_one_eighth_mul_Gamma_seven_eighths,
      show 640 * 11 * 7 * 3 * Real.Gamma (3 / 4) * 8 * Real.Gamma (1 / 4) =
          640 * 11 * 7 * 3 * 8 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring,
      Gamma_one_fourth_mul_Gamma_three_fourths]
    field_simp [hsub]
    rw [← hsq_rad]; ring
  · rw [thm1KernelPoly_def, hp_3_3]
    norm_num only
    rw [pochhammer_two_eq j,
      show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (13 / 8 : ℝ) = 5 / 8 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (15 / 8 : ℝ) = 7 / 8 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (19 / 8 : ℝ) = 3 / 8 + 2 by norm_num, poch_shift2 (by norm_num) j]
    have h1 : pochhammer (1 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (3 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (5 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (7 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 24 (`IterativeV227.tex`, line 1400; eq. `202501111508888088AM1A` at line 492):
`(48 / 5) * √(2*√2 - 2) = ∑' j, (-1/4)^j * hyperPochhammer [3/16, 11/16, 3/4] [1, 11/8, 3/2] j *`
`(16*j + 9)`. -/
theorem example_24 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [3 / 16, 11 / 16, 3 / 4] [1, 11 / 8, 3 / 2] j *
          (16 * (j : ℝ) + 9))
      (48 / 5 * Real.sqrt (2 * Real.sqrt 2 - 2)) := by
  refine thm1_hasSum_of_term_eq (a := -1 / 8) (b := -1 / 8) (c := 3 / 8) (d := 1 / 8) (e := 3 / 4)
    (f := 3 / 8) (n := 1) (K := 128 / 55) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (1 / 4) (5 / 8) 1 (11 / 8) =
        Real.Gamma (1 / 4) * Real.Gamma (5 / 8) * Real.Gamma (1 / 2) /
          (Real.Gamma (9 / 8) * Real.Gamma (3 / 4)) := by
      have h := gammaKernelSum_one_left (u₁ := 1 / 4) (u₂ := 5 / 8) (l₂ := 11 / 8)
        (ne_neg_nat_of_pos' (by norm_num)) (ne_neg_nat_of_pos' (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG198 : Real.Gamma (19 / 8 : ℝ) = (11 / 8) * (3 / 8) * Real.Gamma (3 / 8) := by
      rw [show (19 / 8 : ℝ) = 3 / 8 + 2 by norm_num, gamma_add_two_of_pos (by norm_num)]
      ring
    have hG98 : Real.Gamma (9 / 8 : ℝ) = (1 / 8) * Real.Gamma (1 / 8) := by
      rw [show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG14 : Real.Gamma (1 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG58 : Real.Gamma (5 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG18 : Real.Gamma (1 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG34 : Real.Gamma (3 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG78 : Real.Gamma (7 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hrad : (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 - Real.sqrt 2) =
        Real.sqrt (2 * Real.sqrt 2 - 2) := by
      have hs2_gt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hs2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      have ha : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
        congr 1; norm_num
      rw [mul_pow, ha, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi_rt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hgam : Real.Gamma (3 / 8) =
        Real.Gamma (1 / 8) * Real.Gamma (3 / 4) * Real.sqrt (2 * Real.sqrt 2 - 2) /
          (2 * Real.sqrt Real.pi) := by
      have hs2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hsub : Real.sqrt (2 - Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hpisq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      have hmul : (Real.Gamma (3 / 8) * Real.sqrt Real.pi) *
            (Real.Gamma (1 / 8) * Real.Gamma (7 / 8)) =
          (Real.Gamma (3 / 8) * Real.Gamma (7 / 8)) *
            Real.Gamma (1 / 8) * Real.sqrt Real.pi := by ring
      rw [Gamma_one_eighth_mul_Gamma_seven_eighths,
        Gamma_three_eighths_mul_Gamma_seven_eighths] at hmul
      field_simp [hsub] at hmul
      have hmul' : Real.Gamma (3 / 8) * 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) =
          Real.sqrt Real.pi *
            (Real.Gamma (1 / 8) * Real.Gamma (3 / 4) *
              ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 - Real.sqrt 2))) := by
        rw [hpisq, hmul]; ring
      rw [hrad] at hmul'
      have hcancel : Real.Gamma (3 / 8) * (2 * Real.sqrt Real.pi) =
          Real.Gamma (1 / 8) * Real.Gamma (3 / 4) * Real.sqrt (2 * Real.sqrt 2 - 2) :=
        mul_left_cancel₀ hpi_rt (by rw [← hmul']; ring)
      exact (eq_div_iff (mul_ne_zero (by norm_num) hpi_rt)).mpr hcancel
    rw [hbase, gamma_three, hG198, hG98, Real.Gamma_one_half_eq, hgam]
    field_simp [hG14, hG58, hG18, hG34, hpi_rt]
    ring
  · rw [thm1KernelPoly_def, hp_3_3]
    norm_num only
    rw [pochhammer_two_eq j,
      show (19 / 8 : ℝ) = 11 / 8 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (1 / 4 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (3 / 4 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (11 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (3 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 25 (`IterativeV227.tex`, line 1406; eq. `recover1` at line 566, recovering
Chu–Zhang 2014 Ex. 7):
`5 * π / 8 = ∑' j, (-1/4)^j * hyperPochhammer [1/4, 1/4, 1] [9/8, 3/2, 13/8] j * (5*j + 2)`. -/
theorem example_25 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [1 / 4, 1 / 4, 1] [9 / 8, 3 / 2, 13 / 8] j *
          (5 * (j : ℝ) + 2))
      (5 * Real.pi / 8) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 2) (b := 1 / 2) (c := 3 / 2) (d := 1 / 2) (e := 1 / 4)
    (f := -1 / 4) (n := 1 / 4) (K := 64 / 189) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (1 / 4) (3 / 4) (5 / 4) (7 / 4) = 2 * Real.pi :=
      gammaKernelSum_reciprocal_pair_eq (x := 1 / 4) (y := 3 / 4) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hasSum_reciprocal_pair_one_fourth
    have hG134 : Real.Gamma (13 / 4 : ℝ) =
        (9 / 4) * (5 / 4) * (1 / 4) * Real.Gamma (1 / 4) := by
      rw [show (13 / 4 : ℝ) = 1 / 4 + 3 by norm_num, gamma_add_three_of_pos (by norm_num)]
      ring
    have hG114 : Real.Gamma (11 / 4 : ℝ) = (7 / 4) * (3 / 4) * Real.Gamma (3 / 4) := by
      rw [show (11 / 4 : ℝ) = 3 / 4 + 2 by norm_num, gamma_add_two_of_pos (by norm_num)]
      ring
    have hG14 : Real.Gamma (1 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG34 : Real.Gamma (3 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [hbase, hG134, hG114]
    field_simp [hG14, hG34]
    ring
  · rw [thm1KernelPoly_def, hp_3_3]
    norm_num only
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (17 / 8 : ℝ) = 9 / 8 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (11 / 4 : ℝ) = 3 / 4 + 2 by norm_num, poch_shift2 (by norm_num) j]
    have h1 : pochhammer (1 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (3 / 4 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (9 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (13 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 26 (`IterativeV227.tex`, line 1413; eq. `third20250420` at line 588, recovering
Chu 2021 Ex. 92):
`64 * √3 / 3 = ∑' j, (-1/4)^j * hyperPochhammer [5/12, 5/6, 11/12] [2/3, 1, 5/3] j *`
`(60*j + 43)`. -/
theorem example_26 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [5 / 12, 5 / 6, 11 / 12] [2 / 3, 1, 5 / 3] j *
          (60 * (j : ℝ) + 43))
      (64 * Real.sqrt 3 / 3) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 6) (b := 1 / 6) (c := 0) (d := 1 / 6) (e := 0)
    (f := 0) (n := 2 / 3) (K := 24) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (1 / 6) (1 / 6) 1 (2 / 3) =
        Real.Gamma (1 / 6) * Real.Gamma (1 / 6) * Real.Gamma (1 / 3) /
          (Real.Gamma (1 / 2) * Real.Gamma (1 / 2)) := by
      have h := gammaKernelSum_one_left (u₁ := 1 / 6) (u₂ := 1 / 6) (l₂ := 2 / 3)
        (ne_neg_nat_of_pos' (by norm_num)) (ne_neg_nat_of_pos' (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG53 : Real.Gamma (5 / 3 : ℝ) = (2 / 3) * Real.Gamma (2 / 3) := by
      rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG16 : Real.Gamma (1 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpisq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [hbase, gamma_three, hG53, Real.Gamma_one_half_eq]
    field_simp [hG16, hpi]
    rw [mul_assoc _ (Real.Gamma (2 / 3)) (Real.Gamma (1 / 3)),
      mul_comm (Real.Gamma (2 / 3)), Gamma_one_third_mul_Gamma_two_thirds, hpisq]
    field_simp [h3]
    nlinarith [h3sq]
  · rw [thm1KernelPoly_def, hp_3_3]
    norm_num only
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, poch_shift1 (by norm_num) j,
      pochhammer_two_eq j]
    have h1 : pochhammer (1 / 6 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (1 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (2 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (5 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 27 (`IterativeV227.tex`, line 1419; eq. `motia2025015128P2Mtin` at line 894):
`21 * π / 8 = ∑' j, (-1/4)^j * hyperPochhammer [3/4, 3/4, 1] [11/8, 3/2, 15/8] j *`
`(20*j^2 + 29*j + 10)`. -/
theorem example_27 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [3 / 4, 3 / 4, 1] [11 / 8, 3 / 2, 15 / 8] j *
          (20 * (j : ℝ) ^ 2 + 29 * (j : ℝ) + 10))
      (21 * Real.pi / 8) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 2) (b := 1 / 2) (c := 3 / 2) (d := 3 / 2) (e := -1 / 4)
    (f := 1 / 4) (n := -1 / 4) (K := 64 / 55) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (3 / 4) (1 / 4) (7 / 4) (5 / 4) = 2 * Real.pi := by
      rw [gammaKernelSum_swap_upper, gammaKernelSum_swap_lower]
      exact gammaKernelSum_reciprocal_pair_eq (x := 1 / 4) (y := 3 / 4) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hasSum_reciprocal_pair_one_fourth
    have hG154 : Real.Gamma (15 / 4 : ℝ) =
        (11 / 4) * (7 / 4) * (3 / 4) * Real.Gamma (3 / 4) := by
      rw [show (15 / 4 : ℝ) = 3 / 4 + 3 by norm_num, gamma_add_three_of_pos (by norm_num)]
      ring
    have hG94 : Real.Gamma (9 / 4 : ℝ) = (5 / 4) * (1 / 4) * Real.Gamma (1 / 4) := by
      rw [show (9 / 4 : ℝ) = 1 / 4 + 2 by norm_num, gamma_add_two_of_pos (by norm_num)]
      ring
    have hG34 : Real.Gamma (3 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG14 : Real.Gamma (1 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [hbase, hG154, hG94]
    field_simp [hG34, hG14]
    ring
  · rw [thm1KernelPoly_def, hp_3_3]
    norm_num only
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (19 / 8 : ℝ) = 11 / 8 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (1 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (5 / 4 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (11 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (15 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 28 (`IterativeV227.tex`, line 1425; eq. `20250423motivatingfive523` at line 920):
`55 * π / (8 * √3) = ∑' j, (-1/4)^j * hyperPochhammer [5/6, 5/6, 1, 4/3] [7/6, 17/12, 3/2, 23/12] j`
`* (30*j^2 + 45*j + 16)`. -/
theorem example_28 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          hyperPochhammer [5 / 6, 5 / 6, 1, 4 / 3] [7 / 6, 17 / 12, 3 / 2, 23 / 12] j *
          (30 * (j : ℝ) ^ 2 + 45 * (j : ℝ) + 16))
      (55 * Real.pi / (8 * Real.sqrt 3)) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 6) (b := 1 / 6) (c := 1 / 3) (d := 5 / 6) (e := 0)
    (f := 2 / 3) (n := 5 / 6) (K := 216 / 119) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (5 / 6) (1 / 6) (11 / 6) (7 / 6) =
        3 * Real.sqrt 3 * Real.pi / 2 := by
      rw [gammaKernelSum_swap_upper, gammaKernelSum_swap_lower]
      exact gammaKernelSum_reciprocal_pair_eq (x := 1 / 6) (y := 5 / 6) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hasSum_reciprocal_pair_one_sixth
    have hG236 : Real.Gamma (23 / 6 : ℝ) =
        (17 / 6) * (11 / 6) * (5 / 6) * Real.Gamma (5 / 6) := by
      rw [show (23 / 6 : ℝ) = 5 / 6 + 3 by norm_num, gamma_add_three_of_pos (by norm_num)]
      ring
    have hG136 : Real.Gamma (13 / 6 : ℝ) = (7 / 6) * (1 / 6) * Real.Gamma (1 / 6) := by
      rw [show (13 / 6 : ℝ) = 1 / 6 + 2 by norm_num, gamma_add_two_of_pos (by norm_num)]
      ring
    have hG56 : Real.Gamma (5 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG16 : Real.Gamma (1 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hbase, hG236, hG136]
    field_simp [hG56, hG16, h3]
    nlinarith [h3sq]
  · rw [thm1KernelPoly_def, hp_4_4]
    norm_num only
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (29 / 12 : ℝ) = 17 / 12 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (13 / 6 : ℝ) = 7 / 6 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (1 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (7 / 6 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (17 / 12 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (23 / 12 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 29 (`IterativeV227.tex`, line 1431; eq. `20250323516motivating` at line 940):
`5 * π / 2 = ∑' j, (-1/4)^j * hyperPochhammer [1/2, 1/2] [9/8, 13/8] j *`
`((80*j^3 + 168*j^2 + 115*j + 26) / ((j + 1) * (4*j + 3)))`. -/
theorem example_29 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [1 / 2, 1 / 2] [9 / 8, 13 / 8] j *
          ((80 * (j : ℝ) ^ 3 + 168 * (j : ℝ) ^ 2 + 115 * (j : ℝ) + 26) /
            (((j : ℝ) + 1) * (4 * (j : ℝ) + 3))))
      (5 * Real.pi / 2) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 2) (b := 1 / 2) (c := 1) (d := 3 / 4) (e := 1 / 2)
    (f := 1) (n := 3 / 4) (K := 10 / 63) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (3 / 2) 1 2 (7 / 4) =
        (Real.Gamma (3 / 2) / Real.Gamma (7 / 4)) * (3 * Real.pi / 2) :=
      gammaKernelSum_watson_eq (r := 3 / 2) (q := 7 / 4) (by norm_num) (by norm_num)
        hasSum_watson_three_halves
    have hG114 : Real.Gamma (11 / 4 : ℝ) = (7 / 4) * Real.Gamma (7 / 4) := by
      rw [show (11 / 4 : ℝ) = 7 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG74 : Real.Gamma (7 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [hbase, gamma_four, hG114, Real.Gamma_one]
    field_simp [hG32, hG74]
    ring
  · rw [thm1KernelPoly_def, hp_2_2]
    norm_num only
    rw [pochhammer_two_eq j,
      show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (13 / 8 : ℝ) = 5 / 8 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (11 / 4 : ℝ) = 3 / 4 + 2 by norm_num, poch_shift2 (by norm_num) j]
    have h1 : pochhammer (3 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (3 / 4 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (1 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (5 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 30 (`IterativeV227.tex`, line 1437; eq. `2707250757071727576AM1A` at line 967):
`20 * π / √3 = ∑' j, (-1/4)^j * hyperPochhammer [2/3] [11/6] j *`
`((90*j^3 + 219*j^2 + 165*j + 38) / ((j + 1) * (2*j + 1) * (3*j + 1)))`. -/
theorem example_30 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [2 / 3] [11 / 6] j *
          ((90 * (j : ℝ) ^ 3 + 219 * (j : ℝ) ^ 2 + 165 * (j : ℝ) + 38) /
            (((j : ℝ) + 1) * (2 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1))))
      (20 * Real.pi / Real.sqrt 3) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := 2 / 3) (e := 1 / 2)
    (f := 1 / 6) (n := 5 / 6) (K := 5 / 2) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (2 / 3) 1 2 (4 / 3) =
        (Real.Gamma (2 / 3) / Real.Gamma (4 / 3)) * (Real.pi / Real.sqrt 3) :=
      gammaKernelSum_watson_eq (r := 2 / 3) (q := 4 / 3) (by norm_num) (by norm_num)
        hasSum_watson_two_thirds
    have hG73 : Real.Gamma (7 / 3 : ℝ) = (4 / 3) * Real.Gamma (4 / 3) := by
      rw [show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG23 : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG43 : Real.Gamma (4 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [hbase, gamma_four, hG73, Real.Gamma_one]
    field_simp [hG23, hG43, h3]
    ring
  · rw [thm1KernelPoly_def, hp_1_1]
    norm_num only
    rw [pochhammer_two_eq j,
      show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, poch_shift2 (by norm_num) j,
      show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (11 / 6 : ℝ) = 5 / 6 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (1 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (1 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (4 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (5 / 6 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 31 (`IterativeV227.tex`, line 1443; eq. `280828505808183018A8M8A` at line 976):
`165 * π / (8 * √3) = ∑' j, (-1/4)^j * hyperPochhammer [1/3, 5/3] [17/12, 23/12] j *`
`((90*j^3 + 231*j^2 + 174*j + 38) / ((j + 1) * (2*j + 1) * (6*j + 1)))`. -/
theorem example_31 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [1 / 3, 5 / 3] [17 / 12, 23 / 12] j *
          ((90 * (j : ℝ) ^ 3 + 231 * (j : ℝ) ^ 2 + 174 * (j : ℝ) + 38) /
            (((j : ℝ) + 1) * (2 * (j : ℝ) + 1) * (6 * (j : ℝ) + 1))))
      (165 * Real.pi / (8 * Real.sqrt 3)) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 3) (b := 1 / 3) (c := 1 / 3) (d := 5 / 6) (e := 2 / 3)
    (f := 0) (n := 5 / 6) (K := 55 / 14) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (1 / 3) 1 2 (7 / 6) =
        (Real.Gamma (1 / 3) / Real.Gamma (7 / 6)) * (Real.sqrt 3 * Real.pi / 4) :=
      gammaKernelSum_watson_eq (r := 1 / 3) (q := 7 / 6) (by norm_num) (by norm_num)
        hasSum_watson_one_third
    have hG136 : Real.Gamma (13 / 6 : ℝ) = (7 / 6) * Real.Gamma (7 / 6) := by
      rw [show (13 / 6 : ℝ) = 7 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG13 : Real.Gamma (1 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG76 : Real.Gamma (7 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hbase, gamma_four, hG136, Real.Gamma_one]
    field_simp [hG13, hG76, h3]
    nlinarith [h3sq]
  · rw [thm1KernelPoly_def, hp_2_2]
    norm_num only
    rw [pochhammer_two_eq j,
      show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, poch_shift2 (by norm_num) j,
      show (13 / 6 : ℝ) = 1 / 6 + 2 by norm_num, poch_shift2 (by norm_num) j,
      show (17 / 12 : ℝ) = 5 / 12 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (23 / 12 : ℝ) = 11 / 12 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (1 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (1 / 6 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (5 / 12 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (11 / 12 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Example 32 (`IterativeV227.tex`, line 1449; eq. `20250513916AM1A` at line 1007):
`8 * 2^(1/3) = ∑' j, (-1/4)^j * hyperPochhammer [1/3, 5/6] [1, 5/3] j * (15*j + 11)`. -/
theorem example_32 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [1 / 3, 5 / 6] [1, 5 / 3] j * (15 * (j : ℝ) + 11))
      (8 * (2 : ℝ) ^ (1 / 3 : ℝ)) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 6) (b := 1 / 6) (c := 1 / 6) (d := 1 / 6) (e := 1 / 6)
    (f := 0) (n := 2 / 3) (K := 24 / 5) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (1 / 6) (1 / 3) 1 (5 / 6) =
        Real.Gamma (1 / 6) * Real.Gamma (1 / 3) * Real.Gamma (1 / 3) /
          (Real.Gamma (2 / 3) * Real.Gamma (1 / 2)) := by
      have h := gammaKernelSum_one_left (u₁ := 1 / 6) (u₂ := 1 / 3) (l₂ := 5 / 6)
        (ne_neg_nat_of_pos' (by norm_num)) (ne_neg_nat_of_pos' (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG116 : Real.Gamma (11 / 6 : ℝ) = (5 / 6) * Real.Gamma (5 / 6) := by
      rw [show (11 / 6 : ℝ) = 5 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG16 : Real.Gamma (1 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG13 : Real.Gamma (1 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h243 : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hbase, gamma_three, hG116, Real.Gamma_one_half_eq, Gamma_five_sixths, Gamma_two_thirds,
      h243, hpi32]
    field_simp [hG16, hG13, hpi, h3, Real.pi_ne_zero]
    ring
  · rw [thm1KernelPoly_def, hp_2_2]
    norm_num only
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, poch_shift1 (by norm_num) j,
      pochhammer_two_eq j,
      show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (11 / 6 : ℝ) = 5 / 6 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (1 / 6 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (5 / 6 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (1 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (2 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-! ### Remark 1: Recovered Chu Series -/

/-- First recovered Chu series from Remark 1 (`IterativeV227.tex`, lines 1461–1476,
recovering Chu 2021 Ex. 21):
`40 * π / (9 * √3) = ∑' j, (-1/4)^j * hyperPochhammer [1/2, 1] [7/6, 11/6] j * (10*j + 9)`. -/
theorem remark_1_chu_1 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [1 / 2, 1] [7 / 6, 11 / 6] j * (10 * (j : ℝ) + 9))
      (40 * Real.pi / (9 * Real.sqrt 3)) := by
  refine thm1_hasSum_of_term_eq (a := 1 / 6) (b := 1 / 6) (c := 2 / 3) (d := 5 / 6) (e := 1 / 6)
    (f := 1 / 6) (n := 1 / 3) (K := 15 / 7) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (1 / 3) (1 / 3) (4 / 3) 1 =
        Real.Gamma (1 / 3) * Real.Gamma (1 / 3) * Real.Gamma (2 / 3) /
          (Real.Gamma 1 * Real.Gamma 1) := by
      have h := gammaKernelSum_one_right (u₁ := 1 / 3) (u₂ := 1 / 3) (l₁ := 4 / 3)
        (ne_neg_nat_of_pos' (by norm_num)) (ne_neg_nat_of_pos' (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG103 : Real.Gamma (10 / 3 : ℝ) =
        (7 / 3) * (4 / 3) * (1 / 3) * Real.Gamma (1 / 3) := by
      rw [show (10 / 3 : ℝ) = 1 / 3 + 3 by norm_num, gamma_add_three_of_pos (by norm_num)]
      ring
    have hG13 : Real.Gamma (1 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [hbase, hG103, gamma_two, Real.Gamma_one]
    field_simp [hG13]
    rw [mul_assoc _ (Real.Gamma (1 / 3)) (Real.Gamma (2 / 3)), Gamma_one_third_mul_Gamma_two_thirds]
    field_simp [h3]
    ring
  · rw [thm1KernelPoly_def, hp_2_2]
    norm_num only
    rw [pochhammer_two_eq j,
      show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (11 / 6 : ℝ) = 5 / 6 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (13 / 6 : ℝ) = 7 / 6 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (1 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (2 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (5 / 6 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (7 / 6 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- Second recovered Chu series from Remark 1 (`IterativeV227.tex`, lines 1478–1497,
recovering Chu 2021 eq. (B19)):
`π / (2 * √2) = ∑' j, (-1/4)^j * hyperPochhammer [1/4] [3/2] j *`
`((160*j^3 + 220*j^2 + 101*j + 17) / ((4*j + 3) * (8*j + 1) * (8*j + 5)))`. -/
theorem remark_1_chu_2 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * hyperPochhammer [1 / 4] [3 / 2] j *
          ((160 * (j : ℝ) ^ 3 + 220 * (j : ℝ) ^ 2 + 101 * (j : ℝ) + 17) /
            ((4 * (j : ℝ) + 3) * (8 * (j : ℝ) + 1) * (8 * (j : ℝ) + 5))))
      (Real.pi / (2 * Real.sqrt 2)) := by
  refine thm1_hasSum_of_term_eq (a := -1 / 8) (b := -1 / 8) (c := 7 / 8) (d := 1 / 4)
    (e := 7 / 8) (f := 7 / 8) (n := 7 / 8) (K := 2 / 21) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (3 / 4) (3 / 4) 1 (7 / 4) =
        Real.Gamma (3 / 4) * Real.Gamma (3 / 4) * Real.Gamma (1 / 4) /
          (Real.Gamma 1 * Real.Gamma 1) := by
      have h := gammaKernelSum_one_left (u₁ := 3 / 4) (u₂ := 3 / 4) (l₂ := 7 / 4)
        (ne_neg_nat_of_pos' (by norm_num)) (ne_neg_nat_of_pos' (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG114 : Real.Gamma (11 / 4 : ℝ) = (7 / 4) * (3 / 4) * Real.Gamma (3 / 4) := by
      rw [show (11 / 4 : ℝ) = 3 / 4 + 2 by norm_num, gamma_add_two_of_pos (by norm_num)]
      ring
    have hG34 : Real.Gamma (3 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hbase, gamma_three, hG114, Real.Gamma_one]
    field_simp [hG34]
    rw [mul_assoc _ (Real.Gamma (3 / 4)) (Real.Gamma (1 / 4)),
      mul_comm (Real.Gamma (3 / 4)), Gamma_one_fourth_mul_Gamma_three_fourths]
    field_simp [hs2]
    nlinarith [h2sq]
  · rw [thm1KernelPoly_def, hp_1_1]
    norm_num only
    rw [pochhammer_two_eq j,
      show (11 / 4 : ℝ) = 3 / 4 + 2 by norm_num, poch_shift2 (by norm_num) j]
    have h1 : pochhammer (1 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer (5 / 8 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (3 / 4 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (3 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-! ### Example 33 and Remark 2 (Bauer–Ramanujan-Rate Series) -/

/-- Example 33 (`IterativeV227.tex`, line 1530; eq. `notMapleBR0` at line 529):
conditionally convergent pattern-`(1, 2)` Bauer–Ramanujan series for `8 * log 2 / 3`. -/
theorem example_33 :
    Tendsto
      (fun m : ℕ ↦
        ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ j * hyperPochhammer [5 / 6, 1, 7 / 6] [4 / 3, 3 / 2, 5 / 3] j *
            (4 * (j : ℝ) + 3))
      atTop (𝓝 (8 * Real.log 2 / 3)) := by
  refine thm1_pattern12_tendsto_of_term_eq (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := 1 / 2)
    (e := 0) (f := 1 / 2) (n := 1) (K := 1 / 27) (by norm_num) (by norm_num)
    (fun m ↦ by norm_num; positivity) (fun i ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 2) * (1 / 2) * Real.Gamma (1 / 2) := by
      rw [show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, gamma_add_two_of_pos (by norm_num)]
      ring
    have hGhalf : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [gammaKernelSum_one_half_two_three_halves, gamma_five, hG52, Real.Gamma_one]
    field_simp [hGhalf]
    ring
  · rw [thm1Pattern12Poly_def, hp_3_3]
    norm_num only
    rw [pochhammer_two_eq j,
      show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, poch_shift1 (by norm_num) j,
      show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, poch_shift1 (by norm_num) j]
    have h1 : pochhammer (1 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h2 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h3 : pochhammer (4 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h4 : pochhammer (3 / 2 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    have h5 : pochhammer (5 / 3 : ℝ) j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1, h2, h3, h4, h5]
    ring

/-- First Bauer–Ramanujan series from Remark 2 (`IterativeV227.tex`, line 1546; eq. `MapleBR1` at
line 540): conditionally convergent partial sums tending to `8 * √2 / π`. -/
theorem remark_2_mapleBR1 :
    Tendsto
      (fun m : ℕ ↦
        ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ j * hyperPochhammer [1 / 4, 5 / 4, 5 / 4] [1, 1, 2] j * (8 * (j : ℝ) + 5))
      atTop (𝓝 (8 * Real.sqrt 2 / Real.pi)) := by
  refine rem2_tendsto_of_term_eq (a := -1 / 4) (b := -1 / 4) (c := 1 / 4) (d := 1 / 4) (e := 0)
    (f := 1 / 2) (n := 3 / 4) (K := 4) (by norm_num) (by norm_num)
    (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; exact add_nat_ne_zero_of_neg_unit (by norm_num) (by norm_num) m)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (1 / 4) (-(1 / 4)) 1 1 =
        Real.Gamma (1 / 4) * Real.Gamma (-(1 / 4)) * Real.Gamma 1 /
          (Real.Gamma (3 / 4) * Real.Gamma (5 / 4)) := by
      have h := gammaKernelSum_one_left (u₁ := 1 / 4) (u₂ := -(1 / 4)) (l₂ := 1)
        (ne_neg_nat_of_pos' (by norm_num))
        (ne_neg_nat_of_neg_unit (by norm_num) (by norm_num))
        (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG54 : Real.Gamma (5 / 4 : ℝ) = (1 / 4) * Real.Gamma (1 / 4) := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG14 : Real.Gamma (1 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hGm14 : Real.Gamma (-(1 / 4 : ℝ)) ≠ 0 :=
      Real.Gamma_ne_zero (ne_neg_nat_of_neg_unit (by norm_num) (by norm_num))
    have hG34 : Real.Gamma (3 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hbase, gamma_two, hG54, Real.Gamma_one]
    field_simp [hG14, hGm14, hG34, Real.pi_ne_zero]
    rw [mul_assoc _ (Real.Gamma (1 / 4)) (Real.Gamma (3 / 4)),
      Gamma_one_fourth_mul_Gamma_three_fourths]
    ring_nf
    rw [h2sq]
    ring
  · rw [hp_3_3]
    norm_num only
    rw [pochhammer_two_eq j]
    have h1 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1]
    ring

/-- Second Bauer–Ramanujan series from Remark 2 (`IterativeV227.tex`, line 1548; eq. `MapleBR2` at
line 550): absolutely summable `HasSum` evaluation equal to `8 * √2 / π`. -/
theorem remark_2_mapleBR2 :
    HasSum
      (fun j : ℕ ↦
        (-1 : ℝ) ^ j * hyperPochhammer [-1 / 4, 3 / 4, 3 / 4] [1, 1, 2] j * (8 * (j : ℝ) + 3))
      (8 * Real.sqrt 2 / Real.pi) := by
  refine rem2_hasSum_of_term_eq (a := -1 / 4) (b := -1 / 4) (c := 1 / 4) (d := 1 / 4) (e := 1 / 2)
    (f := 0) (n := 3 / 4) (K := 4) (by norm_num) (by norm_num)
    (fun m ↦ by norm_num; exact add_nat_ne_zero_of_neg_unit (by norm_num) (by norm_num) m)
    (fun m ↦ by norm_num; positivity)
    (fun m ↦ by norm_num; positivity) (fun m ↦ by norm_num; positivity) rfl ?_ fun j ↦ ?_
  · norm_num only
    have hbase : gammaKernelSum (-(1 / 4)) (1 / 4) 1 1 =
        Real.Gamma (-(1 / 4)) * Real.Gamma (1 / 4) * Real.Gamma 1 /
          (Real.Gamma (5 / 4) * Real.Gamma (3 / 4)) := by
      have h := gammaKernelSum_one_left (u₁ := -(1 / 4)) (u₂ := 1 / 4) (l₂ := 1)
        (ne_neg_nat_of_neg_unit (by norm_num) (by norm_num))
        (ne_neg_nat_of_pos' (by norm_num)) (add_nat_ne_zero_of_pos (by norm_num)) (by norm_num)
      norm_num only at h
      exact h
    have hG54 : Real.Gamma (5 / 4 : ℝ) = (1 / 4) * Real.Gamma (1 / 4) := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG14 : Real.Gamma (1 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hGm14 : Real.Gamma (-(1 / 4 : ℝ)) ≠ 0 :=
      Real.Gamma_ne_zero (ne_neg_nat_of_neg_unit (by norm_num) (by norm_num))
    have hG34 : Real.Gamma (3 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hbase, gamma_two, hG54, Real.Gamma_one]
    field_simp [hG14, hGm14, hG34, Real.pi_ne_zero]
    rw [mul_assoc _ (Real.Gamma (1 / 4)) (Real.Gamma (3 / 4)),
      Gamma_one_fourth_mul_Gamma_three_fourths]
    ring_nf
    rw [h2sq]
    ring
  · rw [hp_3_3]
    norm_num only
    rw [pochhammer_two_eq j]
    have h1 : pochhammer 1 j ≠ 0 := pochhammer_ne_zero_of_pos (by norm_num) j
    field_simp [h1]
    ring

end Papers.arxiv_2505_14392
