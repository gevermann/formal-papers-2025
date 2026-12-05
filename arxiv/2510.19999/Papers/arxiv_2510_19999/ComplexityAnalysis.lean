module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixiao Wang, Zishan Shao, Ting Jiang,
   Aditya Devarakonda, "Enhanced Cyclic Coordinate Descent Methods for Elastic Net Penalized
   Linear Models", arXiv:2510.19999 (v1), https://arxiv.org/abs/2510.19999. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Computational Complexity Analysis of Enhanced Cyclic Coordinate Descent

Formalization of the time and space complexity analysis for Enhanced Cyclic Coordinate Descent
(ECCD) from Wang, Shao, Jiang, and Devarakonda, *Enhanced Cyclic Coordinate Descent Methods for
Elastic Net Penalized Linear Models* (`arXiv:2510.19999v1`), under standard Lean axioms.

## Main declarations

- **Continuous Per-Epoch Time Complexity**:
  - `epochWorkReal`, `epochWorkReal_def`: continuous per-epoch operation count
    `n * p * C / s + n * p * s`.
  - `epochWorkReal_ge_two_mul_sqrt`: AM-GM lower bound
    `2 * n * p * Real.sqrt C ≤ epochWorkReal n p C s` for `0 < n, p, C, s`.
  - `epochWorkReal_sqrt_eq`, `epochWorkReal_eq_min_iff`: exact attainment and uniqueness of the
    global minimum at `s = Real.sqrt C`.
  - `epochWorkReal_one`, `epochWorkReal_speedup_ratio`, `epochWorkReal_speedup_ge_half_sqrt`,
    `one_le_epochWorkReal_speedup`: comparison with standard coordinate descent (`s = 1`),
    establishing the speedup ratio `(C + 1) / (2 * Real.sqrt C) ≥ Real.sqrt C / 2` and `≥ 1`.
- **Discrete Integer Block-Count Operation Model**:
  - `numBlocks`, `numBlocks_def`, `le_numBlocks_mul`, `numBlocks_mul_le`: ceiling block count
    `(p + s - 1) / s` and its two-sided linear bounds `p ≤ numBlocks p s * s ≤ 2 * p`.
  - `blockOps`, `blockOps_def`, `epochOpsNat`, `epochOpsNat_def`, `epochOpsNat_one`,
    `epochOpsNat_le_two_mul_real`: integer per-block (`n * C + n * s ^ 2`) and per-epoch
    operation counts bounded by `2 * epochWorkReal n p C s`.
  - `optBlockNat`, `optBlockNat_def`, `epochOpsNat_optBlockNat_le`, `epochOpsNat_isBigO_sqrt`,
    `epochOpsNat_one_isBigO`: integer square-root block size `max 1 (Nat.sqrt C)` achieving
    `(epochOpsNat n p C (optBlockNat C) : ℝ) ≤ 5 * n * p * Real.sqrt C` and `O(n * p * √C)`
    asymptotic complexity versus `O(n * p * C)` at `s = 1`.
- **Working-Memory Space Complexity & Active-Set Block Capping**:
  - `eccdWorkingSpace`, `eccdWorkingSpace_def`, `np_le_eccdWorkingSpace`,
    `eccdWorkingSpace_le_nine_mul`, `eccdWorkingSpace_bounds`, `eccdWorkingSpace_isBigO`,
    `eccdWorkingSpace_isTheta`: aggregate working-memory footprint dominated by `n * p`
    (`n * p ≤ eccdWorkingSpace n p s ≤ 9 * (n * p)`) for `1 ≤ n`, `1 ≤ p`, `s ≤ min n p`.
  - `cappedBlockSize`, `cappedBlockSize_def`, `cappedBlockSize_sq_le_p`,
    `cappedBlockSize_sq_le_mul`, `eccdWorkingSpace_capped_le_nine_mul`,
    `cappedBlockSize_large_s_witness`: active-set block capping `min s (Nat.sqrt activeCard)`
    preventing `s ^ 2` memory blow-up even when `s > min n p`.

## Source correspondence

- **Section 5, Theorem 2 (`thm:time-complexity`) & Appendix A.4 (`prf:time-complexity`, Eq. 52)**:
  `epochWorkReal`, `epochWorkReal_ge_two_mul_sqrt`, `epochWorkReal_sqrt_eq`,
  `epochWorkReal_eq_min_iff`, `epochWorkReal_one`, `epochWorkReal_speedup_ratio`,
  `epochWorkReal_speedup_ge_half_sqrt`, `numBlocks`, `blockOps`, `epochOpsNat`,
  `optBlockNat`, `epochOpsNat_optBlockNat_le`, `epochOpsNat_isBigO_sqrt`,
  `epochOpsNat_one_isBigO`.
- **Section 5, Theorem 3 (`thm:space-complexity`) & Appendix A.5 (`prf:space-complexity`, Eq. 53)**:
  `eccdWorkingSpace`, `np_le_eccdWorkingSpace`, `eccdWorkingSpace_le_nine_mul`,
  `eccdWorkingSpace_bounds`, `eccdWorkingSpace_isBigO`, `eccdWorkingSpace_isTheta`.
- **Section 6 & Appendix D (Active-Set Block Capping)**:
  `cappedBlockSize`, `cappedBlockSize_sq_le_p`, `cappedBlockSize_sq_le_mul`,
  `eccdWorkingSpace_capped_le_nine_mul`, `cappedBlockSize_large_s_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2510_19999

/-! ### Continuous Per-Epoch Time Complexity -/

/-- Continuous per-epoch floating-point operation count for enhanced cyclic coordinate descent
with `n` observations, `p` predictors, mean-link evaluation cost `C`, and block size `s`. -/
noncomputable def epochWorkReal (n p C s : ℝ) : ℝ := n * p * C / s + n * p * s

theorem epochWorkReal_def (n p C s : ℝ) :
    epochWorkReal n p C s = n * p * C / s + n * p * s := rfl

private lemma epochWorkReal_sub_two_mul_sqrt {n p C s : ℝ} (hC : 0 ≤ C) (hs : s ≠ 0) :
    epochWorkReal n p C s - 2 * n * p * Real.sqrt C = n * p / s * (s - Real.sqrt C) ^ 2 := by
  rw [epochWorkReal_def]
  have hsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
  calc
    n * p * C / s + n * p * s - 2 * n * p * Real.sqrt C
        = n * p * Real.sqrt C ^ 2 / s + n * p * s - 2 * n * p * Real.sqrt C := by
      rw [hsq]
    _ = n * p / s * (s - Real.sqrt C) ^ 2 := by
      field_simp
      ring

/-- Arithmetic-geometric mean lower bound on the continuous per-epoch operation count:
for positive `n`, `p`, `C`, and `s`, the per-epoch work is at least `2 * n * p * Real.sqrt C`. -/
theorem epochWorkReal_ge_two_mul_sqrt {n p C s : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hC : 0 < C) (hs : 0 < s) :
    2 * n * p * Real.sqrt C ≤ epochWorkReal n p C s := by
  have hdiff := epochWorkReal_sub_two_mul_sqrt (n := n) (p := p) hC.le hs.ne'
  have hnonneg : 0 ≤ n * p / s * (s - Real.sqrt C) ^ 2 := by positivity
  linarith

/-- Attainment of the continuous per-epoch work lower bound at the square-root block size
`s = Real.sqrt C` for positive link cost `C`. -/
theorem epochWorkReal_sqrt_eq (n p : ℝ) {C : ℝ} (hC : 0 < C) :
    epochWorkReal n p C (Real.sqrt C) = 2 * n * p * Real.sqrt C := by
  rw [epochWorkReal_def]
  have hsqrt : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  have hsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  calc
    n * p * C / Real.sqrt C + n * p * Real.sqrt C
        = n * p * Real.sqrt C ^ 2 / Real.sqrt C + n * p * Real.sqrt C := by
      rw [hsq]
    _ = 2 * n * p * Real.sqrt C := by
      field_simp
      ring

/-- Uniqueness of the optimal continuous block size: for positive `n`, `p`, `C`, and `s`,
the per-epoch work equals `2 * n * p * Real.sqrt C` if and only if `s = Real.sqrt C`. -/
theorem epochWorkReal_eq_min_iff {n p C s : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hC : 0 < C) (hs : 0 < s) :
    epochWorkReal n p C s = 2 * n * p * Real.sqrt C ↔ s = Real.sqrt C := by
  constructor
  · intro heq
    have hdiff := epochWorkReal_sub_two_mul_sqrt (n := n) (p := p) hC.le hs.ne'
    have hzero : n * p / s * (s - Real.sqrt C) ^ 2 = 0 := by linarith
    have hpos : 0 < n * p / s := by positivity
    have hsq : (s - Real.sqrt C) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hpos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    exact epochWorkReal_sqrt_eq n p hC

/-- Continuous per-epoch work for single-coordinate updates (`s = 1`), recovering the
classical `n * p * (C + 1)` operation count. -/
theorem epochWorkReal_one (n p C : ℝ) :
    epochWorkReal n p C 1 = n * p * (C + 1) := by
  rw [epochWorkReal_def]
  ring

/-- Exact continuous speedup ratio of optimal square-root blocking (`s = Real.sqrt C`) over
standard coordinate descent (`s = 1`). -/
theorem epochWorkReal_speedup_ratio {n p C : ℝ} (hn : 0 < n) (hp : 0 < p) (hC : 0 < C) :
    epochWorkReal n p C 1 / epochWorkReal n p C (Real.sqrt C) = (C + 1) / (2 * Real.sqrt C) := by
  rw [epochWorkReal_one, epochWorkReal_sqrt_eq n p hC]
  have hn0 : n ≠ 0 := hn.ne'
  have hp0 : p ≠ 0 := hp.ne'
  have hsqrt0 : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  field_simp

/-- Lower bound `Real.sqrt C / 2` on the continuous speedup ratio of `s = Real.sqrt C` over
standard coordinate descent (`s = 1`). -/
theorem epochWorkReal_speedup_ge_half_sqrt {n p C : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hC : 0 < C) :
    Real.sqrt C / 2 ≤ epochWorkReal n p C 1 / epochWorkReal n p C (Real.sqrt C) := by
  rw [epochWorkReal_speedup_ratio hn hp hC]
  have hsqrt : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  have hpos : 0 < 1 / (2 * Real.sqrt C) := by positivity
  have hid : (C + 1) / (2 * Real.sqrt C) - Real.sqrt C / 2 = 1 / (2 * Real.sqrt C) := by
    have h1 :
        (Real.sqrt C ^ 2 + 1) / (2 * Real.sqrt C) - Real.sqrt C / 2 = 1 / (2 * Real.sqrt C) := by
      field_simp
      ring
    rwa [hsq] at h1
  linarith

/-- Optimal square-root blocking never requires more continuous per-epoch operations than
standard single-coordinate updates (`s = 1`) for any `0 < C`. -/
theorem one_le_epochWorkReal_speedup {n p C : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hC : 0 < C) :
    1 ≤ epochWorkReal n p C 1 / epochWorkReal n p C (Real.sqrt C) := by
  have hge := epochWorkReal_ge_two_mul_sqrt hn hp hC zero_lt_one
  rw [← epochWorkReal_sqrt_eq n p hC] at hge
  have hpos : 0 < epochWorkReal n p C (Real.sqrt C) := by
    rw [epochWorkReal_sqrt_eq n p hC]
    have hsqrt : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
    positivity
  exact (one_le_div hpos).mpr hge

/-! ### Discrete Integer Block-Count Operation Model -/

/-- Number of coordinate blocks of size at most `s` needed to cover `p` features,
representing the ceiling quotient `⌈p / s⌉`. -/
def numBlocks (p s : ℕ) : ℕ := (p + s - 1) / s

theorem numBlocks_def (p s : ℕ) : numBlocks p s = (p + s - 1) / s := rfl

@[simp]
theorem numBlocks_one (p : ℕ) : numBlocks p 1 = p := by
  rw [numBlocks_def]
  omega

@[simp]
theorem numBlocks_zero_left (s : ℕ) : numBlocks 0 s = 0 := by
  rw [numBlocks_def]
  rcases s with _ | s
  · rfl
  · exact Nat.div_eq_of_lt (by omega)

/-- Ceiling block coverage lower bound: `numBlocks p s` blocks of size `s` cover at least `p`
coordinates whenever `1 ≤ s`. -/
theorem le_numBlocks_mul {p s : ℕ} (hs : 1 ≤ s) : p ≤ numBlocks p s * s := by
  rw [numBlocks_def]
  have hmod : (p + s - 1) % s < s := Nat.mod_lt _ hs
  have hdiv : (p + s - 1) / s * s + (p + s - 1) % s = p + s - 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  omega

/-- Ceiling block coverage upper bound: when `s ≤ p`, the total padded coordinate count
`numBlocks p s * s` is at most `2 * p`. -/
theorem numBlocks_mul_le {p s : ℕ} (hsp : s ≤ p) : numBlocks p s * s ≤ 2 * p := by
  rw [numBlocks_def]
  have hdiv : (p + s - 1) / s * s ≤ p + s - 1 := Nat.div_mul_le_self (p + s - 1) s
  omega

/-- Per-block operation count in the discrete model: `n * C` operations to evaluate the mean
link function on the linear predictor plus `n * s ^ 2` operations for the weighted Gram matrix. -/
def blockOps (n C s : ℕ) : ℕ := n * C + n * s ^ 2

theorem blockOps_def (n C s : ℕ) : blockOps n C s = n * C + n * s ^ 2 := rfl

/-- Discrete per-epoch operation count across `numBlocks p s` blocks of size at most `s`. -/
def epochOpsNat (n p C s : ℕ) : ℕ := numBlocks p s * blockOps n C s

theorem epochOpsNat_def (n p C s : ℕ) :
    epochOpsNat n p C s = numBlocks p s * blockOps n C s := rfl

/-- Discrete per-epoch operation count for standard single-coordinate updates (`s = 1`). -/
theorem epochOpsNat_one (n p C : ℕ) : epochOpsNat n p C 1 = p * (n * C + n) := by
  rw [epochOpsNat_def, numBlocks_one, blockOps_def]
  ring

/-- Factored form `n * p * (C + 1)` of the discrete per-epoch operation count at `s = 1`. -/
theorem epochOpsNat_one_eq_mul (n p C : ℕ) : epochOpsNat n p C 1 = n * p * (C + 1) := by
  rw [epochOpsNat_one]
  ring

/-- Upper comparison between the discrete integer operation count and the continuous per-epoch
work function: for `1 ≤ s ≤ p`, `epochOpsNat n p C s ≤ 2 * epochWorkReal n p C s`. -/
theorem epochOpsNat_le_two_mul_real {n p C s : ℕ} (hs : 1 ≤ s) (hsp : s ≤ p) :
    (epochOpsNat n p C s : ℝ) ≤ 2 * epochWorkReal n p C s := by
  rw [epochOpsNat_def, blockOps_def, epochWorkReal_def]
  push_cast
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hnb_nat : numBlocks p s * s ≤ 2 * p := numBlocks_mul_le hsp
  have hnb_real : (numBlocks p s : ℝ) * (s : ℝ) ≤ 2 * (p : ℝ) := by
    exact_mod_cast hnb_nat
  have hnb_div : (numBlocks p s : ℝ) ≤ 2 * (p : ℝ) / (s : ℝ) :=
    (le_div_iff₀ hs_pos).mpr hnb_real
  have hblock_nonneg : (0 : ℝ) ≤ (n : ℝ) * (C : ℝ) + (n : ℝ) * (s : ℝ) ^ 2 := by
    positivity
  calc
    (numBlocks p s : ℝ) * ((n : ℝ) * (C : ℝ) + (n : ℝ) * (s : ℝ) ^ 2)
        ≤ (2 * (p : ℝ) / (s : ℝ)) * ((n : ℝ) * (C : ℝ) + (n : ℝ) * (s : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hnb_div hblock_nonneg
    _ = 2 * ((n : ℝ) * (p : ℝ) * (C : ℝ) / (s : ℝ) + (n : ℝ) * (p : ℝ) * (s : ℝ)) := by
      field_simp

/-- Integer square-root block size `max 1 ⌊√C⌋` used for discrete per-epoch complexity bounds. -/
def optBlockNat (C : ℕ) : ℕ := max 1 (Nat.sqrt C)

theorem optBlockNat_def (C : ℕ) : optBlockNat C = max 1 (Nat.sqrt C) := rfl

private lemma one_le_optBlockNat (C : ℕ) : 1 ≤ optBlockNat C :=
  le_max_left 1 (Nat.sqrt C)

private lemma optBlockNat_eq_sqrt {C : ℕ} (hC : 1 ≤ C) : optBlockNat C = Nat.sqrt C := by
  rw [optBlockNat_def]
  have h1 : 1 ≤ Nat.sqrt C := by
    simpa only [Nat.sqrt_one] using Nat.sqrt_le_sqrt hC
  exact max_eq_right h1

/-- Explicit finite-sample upper bound for the integer square-root block size `optBlockNat C`:
whenever `1 ≤ C` and `optBlockNat C ≤ p`, the discrete per-epoch operation count satisfies
`(epochOpsNat n p C (optBlockNat C) : ℝ) ≤ 5 * n * p * Real.sqrt C`. -/
theorem epochOpsNat_optBlockNat_le {n p C : ℕ} (hC : 1 ≤ C) (hp : optBlockNat C ≤ p) :
    (epochOpsNat n p C (optBlockNat C) : ℝ) ≤ 5 * (n : ℝ) * (p : ℝ) * Real.sqrt C := by
  have hs1 : 1 ≤ optBlockNat C := one_le_optBlockNat C
  have hstep1 :
      (epochOpsNat n p C (optBlockNat C) : ℝ) ≤ 2 * epochWorkReal n p C (optBlockNat C) :=
    epochOpsNat_le_two_mul_real hs1 hp
  have hseq : optBlockNat C = Nat.sqrt C := optBlockNat_eq_sqrt hC
  set s : ℕ := optBlockNat C
  have hsq_le : s ^ 2 ≤ C := by
    rw [hseq, sq]
    exact Nat.sqrt_le C
  have hlt_succ : C < (s + 1) * (s + 1) := by
    rw [hseq]
    exact Nat.lt_succ_sqrt C
  have hle_four_sq : C ≤ (2 * s) ^ 2 := by
    have h2 : s + 1 ≤ 2 * s := by omega
    calc
      C ≤ (s + 1) * (s + 1) := Nat.le_of_lt hlt_succ
      _ ≤ (2 * s) * (2 * s) := Nat.mul_le_mul h2 h2
      _ = (2 * s) ^ 2 := by ring
  have ht_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have ht_le_r : (s : ℝ) ≤ Real.sqrt (C : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast hsq_le
  have hr_le_two_t : Real.sqrt (C : ℝ) ≤ 2 * (s : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact_mod_cast hle_four_sq
  have hr_sq : Real.sqrt (C : ℝ) ^ 2 = (C : ℝ) := Real.sq_sqrt hC_nonneg
  have hfrac : (C : ℝ) / (s : ℝ) + (s : ℝ) ≤ (5 / 2) * Real.sqrt (C : ℝ) := by
    have hnonneg :
        0 ≤ (2 * (s : ℝ) - Real.sqrt (C : ℝ)) * (2 * Real.sqrt (C : ℝ) - (s : ℝ)) /
          (2 * (s : ℝ)) := by
      have ha : 0 ≤ 2 * (s : ℝ) - Real.sqrt (C : ℝ) := by linarith
      have hb : 0 ≤ 2 * Real.sqrt (C : ℝ) - (s : ℝ) := by linarith
      positivity
    have hid :
        (5 / 2) * Real.sqrt (C : ℝ) - ((C : ℝ) / (s : ℝ) + (s : ℝ)) =
          (2 * (s : ℝ) - Real.sqrt (C : ℝ)) * (2 * Real.sqrt (C : ℝ) - (s : ℝ)) /
            (2 * (s : ℝ)) := by
      have h1 :
          (5 / 2) * Real.sqrt (C : ℝ) - (Real.sqrt (C : ℝ) ^ 2 / (s : ℝ) + (s : ℝ)) =
            (2 * (s : ℝ) - Real.sqrt (C : ℝ)) * (2 * Real.sqrt (C : ℝ) - (s : ℝ)) /
              (2 * (s : ℝ)) := by
        field_simp
        ring
      rwa [hr_sq] at h1
    linarith
  have hnp_nonneg : (0 : ℝ) ≤ (n : ℝ) * (p : ℝ) := by positivity
  calc
    (epochOpsNat n p C s : ℝ) ≤ 2 * epochWorkReal n p C s := hstep1
    _ = 2 * ((n : ℝ) * (p : ℝ)) * ((C : ℝ) / (s : ℝ) + (s : ℝ)) := by
      rw [epochWorkReal_def]
      ring
    _ ≤ 2 * ((n : ℝ) * (p : ℝ)) * ((5 / 2) * Real.sqrt (C : ℝ)) := by
      gcongr
    _ = 5 * (n : ℝ) * (p : ℝ) * Real.sqrt (C : ℝ) := by ring

/-- Asymptotic per-epoch time complexity `O(n * p * √C)` for enhanced cyclic coordinate descent
with integer square-root block size `optBlockNat C` (`1 ≤ C`). -/
theorem epochOpsNat_isBigO_sqrt {C : ℕ} (hC : 1 ≤ C) :
    (fun x : ℕ × ℕ ↦ (epochOpsNat x.1 x.2 C (optBlockNat C) : ℝ)) =O[Filter.atTop]
      (fun x : ℕ × ℕ ↦ (x.1 : ℝ) * (x.2 : ℝ) * Real.sqrt C) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  refine Filter.eventually_atTop.mpr ⟨(0, optBlockNat C), fun x hx ↦ ?_⟩
  have hp : optBlockNat C ≤ x.2 := (Prod.le_def.mp hx).2
  have hle := epochOpsNat_optBlockNat_le (n := x.1) hC hp
  have hnonneg₁ : (0 : ℝ) ≤ (epochOpsNat x.1 x.2 C (optBlockNat C) : ℝ) :=
    Nat.cast_nonneg _
  have hnonneg₂ : (0 : ℝ) ≤ (x.1 : ℝ) * (x.2 : ℝ) * Real.sqrt C := by positivity
  rw [Real.norm_of_nonneg hnonneg₁, Real.norm_of_nonneg hnonneg₂]
  linarith

/-- Asymptotic per-epoch time complexity `O(n * p * C)` for standard single-coordinate
updates (`s = 1`, `1 ≤ C`). -/
theorem epochOpsNat_one_isBigO {C : ℕ} (hC : 1 ≤ C) :
    (fun x : ℕ × ℕ ↦ (epochOpsNat x.1 x.2 C 1 : ℝ)) =O[Filter.atTop]
      (fun x : ℕ × ℕ ↦ (x.1 : ℝ) * (x.2 : ℝ) * (C : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun x ↦ ?_)
  have heq : (epochOpsNat x.1 x.2 C 1 : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) * ((C : ℝ) + 1) := by
    exact_mod_cast epochOpsNat_one_eq_mul x.1 x.2 C
  have hnonneg₁ : (0 : ℝ) ≤ (epochOpsNat x.1 x.2 C 1 : ℝ) := Nat.cast_nonneg _
  have hnonneg₂ : (0 : ℝ) ≤ (x.1 : ℝ) * (x.2 : ℝ) * (C : ℝ) := by positivity
  rw [Real.norm_of_nonneg hnonneg₁, Real.norm_of_nonneg hnonneg₂, heq]
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hnp : (0 : ℝ) ≤ (x.1 : ℝ) * (x.2 : ℝ) := by positivity
  nlinarith

/-! ### Working-Memory Space Complexity & Active-Set Block Capping -/

/-- Working-memory scalar word count of enhanced cyclic coordinate descent for an `n × p`
design matrix and block size `s`, summing the design matrix (`n * p`), response (`n`),
coefficient iterate (`p`), block index list (`s`), working submatrix (`n * s`), cached first
and second derivative vectors (`2 * n`), and block Gram matrix and right-hand side (`s ^ 2 + s`). -/
def eccdWorkingSpace (n p s : ℕ) : ℕ :=
  n * p + n + p + s + n * s + 2 * n + s ^ 2 + s

theorem eccdWorkingSpace_def (n p s : ℕ) :
    eccdWorkingSpace n p s = n * p + n + p + s + n * s + 2 * n + s ^ 2 + s := rfl

/-- Storage of the `n × p` design matrix is a lower bound on total ECCD working memory. -/
theorem np_le_eccdWorkingSpace (n p s : ℕ) : n * p ≤ eccdWorkingSpace n p s := by
  rw [eccdWorkingSpace_def]
  omega

/-- Design-matrix dominance upper bound: whenever `1 ≤ n`, `1 ≤ p`, and `s ≤ min n p`,
the total ECCD working-memory footprint is at most `9 * (n * p)`. -/
theorem eccdWorkingSpace_le_nine_mul {n p s : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hs : s ≤ min n p) :
    eccdWorkingSpace n p s ≤ 9 * (n * p) := by
  rw [eccdWorkingSpace_def]
  have hsn : s ≤ n := le_trans hs (min_le_left n p)
  have hsp : s ≤ p := le_trans hs (min_le_right n p)
  have hn_le : n ≤ n * p := Nat.le_mul_of_pos_right n hp
  have hp_le : p ≤ n * p := Nat.le_mul_of_pos_left p hn
  have hns_le : n * s ≤ n * p := Nat.mul_le_mul_left n hsp
  have hs2_le : s ^ 2 ≤ n * p := by
    rw [sq]
    exact Nat.mul_le_mul hsn hsp
  omega

/-- Two-sided working-memory bounds `n * p ≤ eccdWorkingSpace n p s ≤ 9 * (n * p)` for
`1 ≤ n`, `1 ≤ p`, and `s ≤ min n p`. -/
theorem eccdWorkingSpace_bounds {n p s : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hs : s ≤ min n p) :
    n * p ≤ eccdWorkingSpace n p s ∧ eccdWorkingSpace n p s ≤ 9 * (n * p) :=
  ⟨np_le_eccdWorkingSpace n p s, eccdWorkingSpace_le_nine_mul hn hp hs⟩

/-- Asymptotic `O(n * p)` space complexity of enhanced cyclic coordinate descent for any block
size schedule satisfying `s (n, p) ≤ min n p`. -/
theorem eccdWorkingSpace_isBigO {s : ℕ × ℕ → ℕ} (hs : ∀ x : ℕ × ℕ, s x ≤ min x.1 x.2) :
    (fun x : ℕ × ℕ ↦ (eccdWorkingSpace x.1 x.2 (s x) : ℝ)) =O[Filter.atTop]
      (fun x : ℕ × ℕ ↦ (x.1 : ℝ) * (x.2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 9 ?_
  refine Filter.eventually_atTop.mpr ⟨(1, 1), fun x hx ↦ ?_⟩
  have h1 : 1 ≤ x.1 := (Prod.le_def.mp hx).1
  have h2 : 1 ≤ x.2 := (Prod.le_def.mp hx).2
  have hle : (eccdWorkingSpace x.1 x.2 (s x) : ℝ) ≤ 9 * ((x.1 : ℝ) * (x.2 : ℝ)) := by
    exact_mod_cast eccdWorkingSpace_le_nine_mul h1 h2 (hs x)
  have hnonneg₁ : (0 : ℝ) ≤ (eccdWorkingSpace x.1 x.2 (s x) : ℝ) := Nat.cast_nonneg _
  have hnonneg₂ : (0 : ℝ) ≤ (x.1 : ℝ) * (x.2 : ℝ) := by positivity
  rw [Real.norm_of_nonneg hnonneg₁, Real.norm_of_nonneg hnonneg₂]
  exact hle

/-- Exact asymptotic `Θ(n * p)` space complexity of enhanced cyclic coordinate descent for any
block size schedule satisfying `s (n, p) ≤ min n p`. -/
theorem eccdWorkingSpace_isTheta {s : ℕ × ℕ → ℕ} (hs : ∀ x : ℕ × ℕ, s x ≤ min x.1 x.2) :
    (fun x : ℕ × ℕ ↦ (eccdWorkingSpace x.1 x.2 (s x) : ℝ)) =Θ[Filter.atTop]
      (fun x : ℕ × ℕ ↦ (x.1 : ℝ) * (x.2 : ℝ)) := by
  refine ⟨eccdWorkingSpace_isBigO hs, ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  have hle : (x.1 : ℝ) * (x.2 : ℝ) ≤ (eccdWorkingSpace x.1 x.2 (s x) : ℝ) := by
    exact_mod_cast np_le_eccdWorkingSpace x.1 x.2 (s x)
  have hnonneg₁ : (0 : ℝ) ≤ (x.1 : ℝ) * (x.2 : ℝ) := by positivity
  have hnonneg₂ : (0 : ℝ) ≤ (eccdWorkingSpace x.1 x.2 (s x) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hnonneg₁, Real.norm_of_nonneg hnonneg₂, one_mul]
  exact hle

/-- Active-set capped block size `min s ⌊√|A|⌋`, bounding the working block size by the
integer square root of the active coordinate count `activeCard`. -/
def cappedBlockSize (s activeCard : ℕ) : ℕ := min s (Nat.sqrt activeCard)

theorem cappedBlockSize_def (s activeCard : ℕ) :
    cappedBlockSize s activeCard = min s (Nat.sqrt activeCard) := rfl

private lemma cappedBlockSize_le_sqrt (s activeCard : ℕ) :
    cappedBlockSize s activeCard ≤ Nat.sqrt activeCard :=
  min_le_right s (Nat.sqrt activeCard)

private lemma cappedBlockSize_le_activeCard (s activeCard : ℕ) :
    cappedBlockSize s activeCard ≤ activeCard :=
  le_trans (cappedBlockSize_le_sqrt s activeCard) (Nat.sqrt_le_self activeCard)

/-- Quadratic Gram storage bound under active-set capping: for any nominal block size `s` and
any active set of size `activeCard ≤ p`, the squared capped block size is at most `p`. -/
theorem cappedBlockSize_sq_le_p {activeCard p : ℕ} (s : ℕ) (hcard : activeCard ≤ p) :
    (cappedBlockSize s activeCard) ^ 2 ≤ p := by
  have h1 : cappedBlockSize s activeCard ≤ Nat.sqrt activeCard :=
    cappedBlockSize_le_sqrt s activeCard
  calc
    (cappedBlockSize s activeCard) ^ 2 ≤ (Nat.sqrt activeCard) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    _ ≤ activeCard := by
      rw [sq]
      exact Nat.sqrt_le activeCard
    _ ≤ p := hcard

/-- Design-matrix dominance of the squared capped block size: whenever `1 ≤ n` and
`activeCard ≤ p`, `(cappedBlockSize s activeCard) ^ 2 ≤ n * p` for every `s`, including
nominal block sizes `s > min n p`. -/
theorem cappedBlockSize_sq_le_mul {n p activeCard : ℕ} (s : ℕ)
    (hn : 1 ≤ n) (hcard : activeCard ≤ p) :
    (cappedBlockSize s activeCard) ^ 2 ≤ n * p :=
  le_trans (cappedBlockSize_sq_le_p s hcard) (Nat.le_mul_of_pos_left p hn)

/-- Working-memory dominance under active-set capping: for `1 ≤ n`, `1 ≤ p`, and
`activeCard ≤ p`, the capped working space `eccdWorkingSpace n p (cappedBlockSize s activeCard)`
remains at most `9 * (n * p)` for every nominal block size `s : ℕ`, even when `s > min n p`. -/
theorem eccdWorkingSpace_capped_le_nine_mul {n p activeCard : ℕ} (s : ℕ)
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hcard : activeCard ≤ p) :
    eccdWorkingSpace n p (cappedBlockSize s activeCard) ≤ 9 * (n * p) := by
  rw [eccdWorkingSpace_def]
  have hsp : cappedBlockSize s activeCard ≤ p :=
    le_trans (cappedBlockSize_le_activeCard s activeCard) hcard
  have hn_le : n ≤ n * p := Nat.le_mul_of_pos_right n hp
  have hp_le : p ≤ n * p := Nat.le_mul_of_pos_left p hn
  have hns_le : n * cappedBlockSize s activeCard ≤ n * p := Nat.mul_le_mul_left n hsp
  have hs2_le : (cappedBlockSize s activeCard) ^ 2 ≤ n * p :=
    cappedBlockSize_sq_le_mul s hn hcard
  omega

/-- Concrete wide-regime witness (`n = 10`, `p = 5000`, `s = 4096`): the nominal block size
exceeds `min n p` and its square `4096 ^ 2` exceeds `n * p`, whereas active-set capping keeps
both `(cappedBlockSize 4096 activeCard) ^ 2 ≤ p` and `eccdWorkingSpace` within `9 * (n * p)`
for every active set `activeCard ≤ 5000`. -/
theorem cappedBlockSize_large_s_witness :
    min 10 5000 < 4096 ∧
      10 * 5000 < 4096 ^ 2 ∧
      ∀ activeCard ≤ 5000,
        (cappedBlockSize 4096 activeCard) ^ 2 ≤ 5000 ∧
          eccdWorkingSpace 10 5000 (cappedBlockSize 4096 activeCard) ≤ 9 * (10 * 5000) := by
  refine ⟨by omega, by omega, fun activeCard hcard ↦ ?_⟩
  exact ⟨cappedBlockSize_sq_le_p 4096 hcard,
    eccdWorkingSpace_capped_le_nine_mul 4096 (by omega) (by omega) hcard⟩

end Papers.arxiv_2510_19999
