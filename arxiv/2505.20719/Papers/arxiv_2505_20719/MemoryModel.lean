module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kengo Suzuki and Takeshi Iwashita, "A Nested Krylov Method Using Half-Precision Arithmetic",
arXiv:2505.20719 (2025-05-27), https://arxiv.org/abs/2505.20719v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Memory-Access Cost Analysis of Nested FGMRES and F3R

Formalization of the memory-access cost model for single-level and nested Krylov/stationary
solvers from Sections 4.1 and 4.2 of
Suzuki and Iwashita, *A Nested Krylov Method Using Half-Precision Arithmetic* (`arXiv:2505.20719`).

## Main declarations

- **Base solver memory-access models (Eq. (1))**:
  - `Papers.arxiv_2505_20719.fgmresMemAccess`, `Papers.arxiv_2505_20719.fgmresMemAccess_def`,
    `Papers.arxiv_2505_20719.fgmresMemAccess_zero`,
    `Papers.arxiv_2505_20719.fgmresMemAccess_one`:
    $O_{(F_m, M)} = c_A m + c_M m + \frac{5}{2} m^2$.
  - `Papers.arxiv_2505_20719.richardsonMemAccess`,
    `Papers.arxiv_2505_20719.richardsonMemAccess_def`,
    `Papers.arxiv_2505_20719.richardsonMemAccess_zero`,
    `Papers.arxiv_2505_20719.richardsonMemAccess_one`:
    $O_{(R_m, M)} = c_A (m - 1) + c_M m + 4(m - 1)$, reducing to $c_M$ at $m = 1$ due to the
    zero initial guess $z_0 = 0$.
- **Two-level nested FGMRES memory-access model (Eq. (2))**:
  - `Papers.arxiv_2505_20719.nestedFgmresMemAccess`,
    `Papers.arxiv_2505_20719.nestedFgmresMemAccess_def`,
    `Papers.arxiv_2505_20719.nestedFgmresMemAccess_zero_left`,
    `Papers.arxiv_2505_20719.nestedFgmresMemAccess_eq`.
  - Analysis at $c_A = 45, m = 64$:
    `Papers.arxiv_2505_20719.nestedFgmresMemAccess_64_lt_of_mem_divisors`,
    `Papers.arxiv_2505_20719.fgmresMemAccess_64_lt_of_mem_divisors`,
    `Papers.arxiv_2505_20719.nestedFgmresMemAccess_64_lt_of_mem_Icc`,
    `Papers.arxiv_2505_20719.fgmresMemAccess_64_lt_of_mem_Icc`,
    `Papers.arxiv_2505_20719.isLeast_nestedFgmresMemAccess_64_int`,
    `Papers.arxiv_2505_20719.nestedFgmresMemAccess_64_ten_lt`,
    `Papers.arxiv_2505_20719.isLeast_nestedFgmresMemAccess_64_divisors`,
    `Papers.arxiv_2505_20719.nestedFgmresMemAccess_64_eight_lt`.
  - Small-$m$ nesting overhead:
    `Papers.arxiv_2505_20719.fgmresMemAccess_eight_lt_nestedFgmresMemAccess`,
    `Papers.arxiv_2505_20719.nestedFgmresMemAccess_45_four_two_eq`,
    `Papers.arxiv_2505_20719.fgmresMemAccess_lt_nestedFgmresMemAccess_of_le_three`, and the $m =
    4$ sharpness
    witness `Papers.arxiv_2505_20719.nestedFgmresMemAccess_one_two_two_lt`.
- **Two-level nested FGMRES–Richardson memory-access model (Eq. (3))**:
  - `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess`,
    `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess_def`,
    `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess_zero_left`,
    `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess_one_right`,
    `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess_eq`.
  - Universal strict reduction:
    `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess_lt_fgmresMemAccess`
    (for all real $m \ge 2$ and $0 < \bar{m} < m$),
    `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess_lt_fgmresMemAccess_nat` (integer
    factorizations),
    threshold sharpness
    `Papers.arxiv_2505_20719.fgmresMemAccess_lt_nestedFgmresRichardsonMemAccess_one`, and
    the F3R inner step $(F_4, R_2, M)$ vs $(F_8, M)$ check
    `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess_four_two_eq` and
    `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess_four_two_lt` (exact gain $-104$).
- **Four-level F3R memory-access model and inner-loop call count**:
  - `Papers.arxiv_2505_20719.f3rMemAccess`, `Papers.arxiv_2505_20719.f3rMemAccess_def`,
    `Papers.arxiv_2505_20719.f3rMemAccess_eq`, `Papers.arxiv_2505_20719.f3rMemAccess_default`,
    `Papers.arxiv_2505_20719.f3rMemAccess_lt_threeLevelFgmres`,
    `Papers.arxiv_2505_20719.f3rMemAccess_default_lt_twoLevelFgmres`,
    `Papers.arxiv_2505_20719.f3rInnerPrecondCalls`,
    `Papers.arxiv_2505_20719.f3rInnerPrecondCalls_def`,
    `Papers.arxiv_2505_20719.f3rInnerPrecondCalls_default`,
    `Papers.arxiv_2505_20719.f3rMemAccess_cM_coeff`.

## Source correspondence

- `fxr.tex` (`arXiv:2505.20719`):
  - Section 4.1: Eqs. (1)–(3), `c_A = 45, m = 64` optimality (`\bar{m} = 10` on `[1, 64]`
    and `\bar{m} = 8` on divisors), small-$m$ overhead, and universal Richardson gain for $m \ge 3$
    (sharpened here to $m \ge 2$).
  - Section 4.2: 4-level F3R architecture $(F_{m_1}, F_{m_2}, F_{m_3},
    R_{m_4}, M)$ with default parameters $(100, 8, 4, 2)$, $(F_8, M)$ to $(F_4, R_2, M)$
    replacement, and inner-loop preconditioner/Richardson iteration count $m_2 m_3 m_4 = 64$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_20719

/-! ### 1. Base solver memory-access cost models (Eq. (1)) -/

/-- Rough model of memory accesses per row $n$ for $m$-step FGMRES preconditioned by $M$:
$O_{(F_m, M)} = c_A m + c_M m + \frac{5}{2} m^2$. -/
noncomputable def fgmresMemAccess (cA cM m : ℝ) : ℝ :=
  cA * m + cM * m + (5 / 2 : ℝ) * m ^ 2

/-- Definitional expansion of `Papers.arxiv_2505_20719.fgmresMemAccess`. -/
theorem fgmresMemAccess_def (cA cM m : ℝ) :
    fgmresMemAccess cA cM m = cA * m + cM * m + (5 / 2 : ℝ) * m ^ 2 := rfl

/-- Evaluation of `Papers.arxiv_2505_20719.fgmresMemAccess` at $m = 0$. -/
@[simp, grind =]
theorem fgmresMemAccess_zero (cA cM : ℝ) : fgmresMemAccess cA cM 0 = 0 := by
  rw [fgmresMemAccess_def]
  ring

/-- Evaluation of `Papers.arxiv_2505_20719.fgmresMemAccess` at $m = 1$. -/
@[simp, grind =]
theorem fgmresMemAccess_one (cA cM : ℝ) : fgmresMemAccess cA cM 1 = cA + cM + 5 / 2 := by
  rw [fgmresMemAccess_def]
  ring

/-- Rough model of memory accesses per row $n$ for $m$-step Richardson preconditioned by $M$
with zero initial guess $z_0 = 0$: $O_{(R_m, M)} = c_A (m - 1) + c_M m + 4 (m - 1)$. -/
noncomputable def richardsonMemAccess (cA cM m : ℝ) : ℝ :=
  cA * (m - 1) + cM * m + 4 * (m - 1)

/-- Definitional expansion of `Papers.arxiv_2505_20719.richardsonMemAccess`. -/
theorem richardsonMemAccess_def (cA cM m : ℝ) :
    richardsonMemAccess cA cM m = cA * (m - 1) + cM * m + 4 * (m - 1) := rfl

/-- Evaluation of `Papers.arxiv_2505_20719.richardsonMemAccess` at $m = 0$. -/
@[simp, grind =]
theorem richardsonMemAccess_zero (cA cM : ℝ) :
    richardsonMemAccess cA cM 0 = -cA - 4 := by
  rw [richardsonMemAccess_def]
  ring

/-- Evaluation of `Papers.arxiv_2505_20719.richardsonMemAccess` at $m = 1$, leaving only the
preconditioner
access $c_M$ because the zero initial guess $z_0 = 0$ avoids the initial matrix-vector product
and vector update. -/
@[simp, grind =]
theorem richardsonMemAccess_one (cA cM : ℝ) : richardsonMemAccess cA cM 1 = cM := by
  rw [richardsonMemAccess_def]
  ring

/-! ### 2. Two-level nested FGMRES memory-access model (Eq. (2)) -/

/-- Rough model of memory accesses per row $n$ for two-level nested FGMRES
$(F_{\bar{m}}, F_{\dbar{m}}, M)$, given by
$c_A \bar{m} + O_{(F_{\dbar{m}}, M)} \bar{m} + \frac{5}{2} \bar{m}^2$. -/
noncomputable def nestedFgmresMemAccess (cA cM mBar mBarBar : ℝ) : ℝ :=
  cA * mBar + fgmresMemAccess cA cM mBarBar * mBar + (5 / 2 : ℝ) * mBar ^ 2

/-- Definitional expansion of `Papers.arxiv_2505_20719.nestedFgmresMemAccess`. -/
theorem nestedFgmresMemAccess_def (cA cM mBar mBarBar : ℝ) :
    nestedFgmresMemAccess cA cM mBar mBarBar =
      cA * mBar + fgmresMemAccess cA cM mBarBar * mBar + (5 / 2 : ℝ) * mBar ^ 2 := rfl

/-- Evaluation of `Papers.arxiv_2505_20719.nestedFgmresMemAccess` at $\bar{m} = 0$. -/
@[simp, grind =]
theorem nestedFgmresMemAccess_zero_left (cA cM mBarBar : ℝ) :
    nestedFgmresMemAccess cA cM 0 mBarBar = 0 := by
  rw [nestedFgmresMemAccess_def]
  ring

/-- Comparison identity for two-level nested FGMRES against single-level FGMRES when
$m = \bar{m} \dbar{m}$, expressing $O_{(F_{\bar{m}}, F_{\dbar{m}}, M)}$ as
$O_{(F_m, M)} + c_A \bar{m} + \frac{5}{2} \dbar{m}^2 \bar{m} + \frac{5}{2} \bar{m}^2 -
\frac{5}{2} m^2$. -/
theorem nestedFgmresMemAccess_eq {cA cM m mBar mBarBar : ℝ} (hm : m = mBar * mBarBar) :
    nestedFgmresMemAccess cA cM mBar mBarBar =
      fgmresMemAccess cA cM m + cA * mBar + (5 / 2 : ℝ) * mBarBar ^ 2 * mBar +
        (5 / 2 : ℝ) * mBar ^ 2 - (5 / 2 : ℝ) * m ^ 2 := by
  rw [nestedFgmresMemAccess_def, fgmresMemAccess_def, fgmresMemAccess_def, hm]
  ring

private theorem nestedFgmresMemAccess_64_sub (cM : ℝ) {k : ℝ} (hk : k ≠ 0) :
    nestedFgmresMemAccess 45 cM k (64 / k) - fgmresMemAccess 45 cM 64 =
      (5 * k ^ 3 + 90 * k ^ 2 - 20480 * k + 20480) / (2 * k) := by
  have hm : (64 : ℝ) = k * (64 / k) := by field_simp
  rw [nestedFgmresMemAccess_eq hm]
  field_simp
  ring

/-- For $c_A = 45$ and $m = 64$, every proper divisor $\bar{m} \in \{2, 4, 8, 16, 32\}$ gives
strictly fewer memory accesses in $(F_{\bar{m}}, F_{64/\bar{m}}, M)$ than in $(F_{64}, M)$. -/
theorem nestedFgmresMemAccess_64_lt_of_mem_divisors (cM : ℝ) {mBar : ℕ}
    (hmBar : mBar ∈ ({2, 4, 8, 16, 32} : Finset ℕ)) :
    nestedFgmresMemAccess 45 cM mBar (64 / (mBar : ℝ)) < fgmresMemAccess 45 cM 64 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmBar
  rcases hmBar with rfl | rfl | rfl | rfl | rfl <;>
    · rw [← sub_lt_zero, nestedFgmresMemAccess_64_sub cM (by norm_num)]
      norm_num

/-- For $c_A = 45$ and $m = 64$, the trivial divisors $\bar{m} \in \{1, 64\}$ increase memory
accesses in $(F_{\bar{m}}, F_{64/\bar{m}}, M)$ compared to $(F_{64}, M)$. -/
theorem fgmresMemAccess_64_lt_of_mem_divisors (cM : ℝ) {mBar : ℕ}
    (hmBar : mBar ∈ ({1, 64} : Finset ℕ)) :
    fgmresMemAccess 45 cM 64 < nestedFgmresMemAccess 45 cM mBar (64 / (mBar : ℝ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmBar
  rcases hmBar with rfl | rfl <;>
    · rw [← sub_pos, nestedFgmresMemAccess_64_sub cM (by norm_num)]
      norm_num

/-- Across integers $k \in [2, 55]$ ($54$ of the $64$ integer choices in $[1, 64]$), two-level
nested FGMRES with $c_A = 45, m = 64, \dbar{m} = 64 / k$ strictly improves on $(F_{64}, M)$. -/
theorem nestedFgmresMemAccess_64_lt_of_mem_Icc (cM : ℝ) {k : ℕ}
    (hk : k ∈ Finset.Icc 2 55) :
    nestedFgmresMemAccess 45 cM k (64 / (k : ℝ)) < fgmresMemAccess 45 cM 64 := by
  rw [Finset.mem_Icc] at hk
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hk55 : (k : ℝ) ≤ 55 := by exact_mod_cast hk.2
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  rw [← sub_lt_zero, nestedFgmresMemAccess_64_sub cM hk0]
  apply div_neg_of_neg_of_pos _ (by linarith)
  have hpoly :
      (5 * (k : ℝ) ^ 3 + 90 * (k : ℝ) ^ 2 - 20480 * (k : ℝ) + 20480) =
        5 * ((k : ℝ) - 2) * ((k : ℝ) - 55) * ((k : ℝ) + 75) + (345 * (k : ℝ) - 20770) := by
    ring
  have hquad : 5 * ((k : ℝ) - 2) * ((k : ℝ) - 55) ≤ 0 := by nlinarith
  have hlin : 0 ≤ (k : ℝ) + 75 := by linarith
  have hprod : 5 * ((k : ℝ) - 2) * ((k : ℝ) - 55) * ((k : ℝ) + 75) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hquad hlin
  linarith

/-- For $c_A = 45, m = 64$, the remaining integer choices $k = 1$ and $k \in [56, 64]$ increase
memory accesses relative to $(F_{64}, M)$. -/
theorem fgmresMemAccess_64_lt_of_mem_Icc (cM : ℝ) {k : ℕ}
    (hk : k = 1 ∨ k ∈ Finset.Icc 56 64) :
    fgmresMemAccess 45 cM 64 < nestedFgmresMemAccess 45 cM k (64 / (k : ℝ)) := by
  rcases hk with rfl | hk
  · rw [← sub_pos, nestedFgmresMemAccess_64_sub cM (by norm_num)]
    norm_num
  · rw [Finset.mem_Icc] at hk
    have hk56 : (56 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    rw [← sub_pos, nestedFgmresMemAccess_64_sub cM hk0]
    apply div_pos _ (by linarith)
    have hpoly :
        (5 * (k : ℝ) ^ 3 + 90 * (k : ℝ) ^ 2 - 20480 * (k : ℝ) + 20480) =
          ((k : ℝ) - 56) * (5 * (k : ℝ) ^ 2 + 370 * (k : ℝ) + 240) + 33920 := by
      ring
    have hq : 0 ≤ 5 * (k : ℝ) ^ 2 + 370 * (k : ℝ) + 240 := by nlinarith
    have hprod : 0 ≤ ((k : ℝ) - 56) * (5 * (k : ℝ) ^ 2 + 370 * (k : ℝ) + 240) :=
      mul_nonneg (by linarith) hq
    linarith

private theorem nestedFgmresMemAccess_64_sub_ten (cM : ℝ) {k : ℕ} (hk1 : 1 ≤ k) :
    nestedFgmresMemAccess 45 cM k (64 / (k : ℝ)) -
        nestedFgmresMemAccess 45 cM 10 (64 / (10 : ℝ)) =
      ((k : ℝ) - 10) * (5 * (k : ℝ) ^ 2 + 140 * (k : ℝ) - 2048) / (2 * (k : ℝ)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h1 : nestedFgmresMemAccess 45 cM k (64 / (k : ℝ)) - fgmresMemAccess 45 cM 64 =
      (5 * (k : ℝ) ^ 3 + 90 * (k : ℝ) ^ 2 - 20480 * (k : ℝ) + 20480) / (2 * (k : ℝ)) :=
    nestedFgmresMemAccess_64_sub cM hkpos.ne'
  have h2 : nestedFgmresMemAccess 45 cM 10 (64 / (10 : ℝ)) - fgmresMemAccess 45 cM 64 =
      -8516 := by
    rw [nestedFgmresMemAccess_64_sub cM (by norm_num)]
    norm_num
  linarith [show (5 * (k : ℝ) ^ 3 + 90 * (k : ℝ) ^ 2 - 20480 * (k : ℝ) + 20480) / (2 * (k : ℝ)) -
      (-8516) =
      ((k : ℝ) - 10) * (5 * (k : ℝ) ^ 2 + 140 * (k : ℝ) - 2048) / (2 * (k : ℝ)) by
    field_simp
    ring]

/-- Uniqueness of the integer minimizer $\bar{m} = 10$ for $c_A = 45, m = 64$: every integer
$k \ge 1$ with $k \ne 10$ yields strictly larger memory accesses than $k = 10$. -/
theorem nestedFgmresMemAccess_64_ten_lt (cM : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hne : k ≠ 10) :
    nestedFgmresMemAccess 45 cM 10 (64 / (10 : ℝ)) <
      nestedFgmresMemAccess 45 cM k (64 / (k : ℝ)) := by
  rw [← sub_pos, nestedFgmresMemAccess_64_sub_ten cM hk1]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  refine div_pos ?_ (by positivity)
  rcases lt_or_gt_of_ne hne with hklt | hkgt
  · have hle9 : (k : ℝ) ≤ 9 := by
      have : k ≤ 9 := by omega
      exact_mod_cast this
    have hq : 5 * (k : ℝ) ^ 2 + 140 * (k : ℝ) - 2048 < 0 := by nlinarith
    nlinarith
  · have hge11 : (11 : ℝ) ≤ k := by
      have : 11 ≤ k := by omega
      exact_mod_cast this
    have hq : 0 < 5 * (k : ℝ) ^ 2 + 140 * (k : ℝ) - 2048 := by nlinarith
    nlinarith

/-- Over all integers $k \in [1, 64]$ (with $\dbar{m} = 64 / k$), $k = 10$ minimizes the two-level
nested FGMRES memory access cost at $c_A = 45$. -/
theorem isLeast_nestedFgmresMemAccess_64_int (cM : ℝ) :
    IsLeast
      ((fun k : ℕ ↦ nestedFgmresMemAccess 45 cM k (64 / (k : ℝ))) '' (Finset.Icc 1 64 : Set ℕ))
      (nestedFgmresMemAccess 45 cM 10 (64 / (10 : ℝ))) := by
  refine ⟨⟨10, Finset.mem_coe.mpr (by decide), rfl⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  rw [Finset.mem_coe, Finset.mem_Icc] at hk
  rcases eq_or_ne k 10 with rfl | hne
  · exact le_rfl
  · exact (nestedFgmresMemAccess_64_ten_lt cM hk.1 hne).le

private theorem nestedFgmresMemAccess_64_eight_lt_of_sub (cM : ℝ) {d : ℝ} (hd0 : d ≠ 0)
    (hcmp : -8440 < (5 * d ^ 3 + 90 * d ^ 2 - 20480 * d + 20480) / (2 * d)) :
    nestedFgmresMemAccess 45 cM 8 (64 / (8 : ℝ)) < nestedFgmresMemAccess 45 cM d (64 / d) := by
  have h8 := nestedFgmresMemAccess_64_sub cM (k := 8) (by norm_num)
  have hd' := nestedFgmresMemAccess_64_sub cM hd0
  norm_num at h8
  linarith

/-- Among the divisors $\{1, 2, 4, 8, 16, 32, 64\}$ of $64$, $d = 8$ achieves strictly fewer memory
accesses in $(F_d, F_{64/d}, M)$ at $c_A = 45$ than every other divisor $d \ne 8$. -/
theorem nestedFgmresMemAccess_64_eight_lt (cM : ℝ) {d : ℕ}
    (hd : d ∈ ({1, 2, 4, 8, 16, 32, 64} : Finset ℕ)) (hne : d ≠ 8) :
    nestedFgmresMemAccess 45 cM 8 (64 / (8 : ℝ)) <
      nestedFgmresMemAccess 45 cM d (64 / (d : ℝ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nestedFgmresMemAccess_64_eight_lt_of_sub cM (by norm_num) (by norm_num)
  · exact nestedFgmresMemAccess_64_eight_lt_of_sub cM (by norm_num) (by norm_num)
  · exact nestedFgmresMemAccess_64_eight_lt_of_sub cM (by norm_num) (by norm_num)
  · exact absurd rfl hne
  · exact nestedFgmresMemAccess_64_eight_lt_of_sub cM (by norm_num) (by norm_num)
  · exact nestedFgmresMemAccess_64_eight_lt_of_sub cM (by norm_num) (by norm_num)
  · exact nestedFgmresMemAccess_64_eight_lt_of_sub cM (by norm_num) (by norm_num)

/-- Over all divisors $d \in \{1, 2, 4, 8, 16, 32, 64\}$ of $64$, $d = 8$ minimizes the two-level
nested FGMRES memory access cost at $c_A = 45$. -/
theorem isLeast_nestedFgmresMemAccess_64_divisors (cM : ℝ) :
    IsLeast
      ((fun d : ℕ ↦ nestedFgmresMemAccess 45 cM d (64 / (d : ℝ))) ''
        (({1, 2, 4, 8, 16, 32, 64} : Finset ℕ) : Set ℕ))
      (nestedFgmresMemAccess 45 cM 8 (64 / (8 : ℝ))) := by
  refine ⟨⟨8, Finset.mem_coe.mpr (by decide), rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  rw [Finset.mem_coe] at hd
  rcases eq_or_ne d 8 with rfl | hne
  · exact le_rfl
  · exact (nestedFgmresMemAccess_64_eight_lt cM hd hne).le

/-- Exact overhead $+100$ of splitting $(F_8, M)$ into two-level FGMRES $(F_4, F_2, M)$ at
$c_A = 45$, independent of $c_M$. -/
theorem nestedFgmresMemAccess_45_four_two_eq (cM : ℝ) :
    nestedFgmresMemAccess 45 cM 4 2 = fgmresMemAccess 45 cM 8 + 100 := by
  rw [nestedFgmresMemAccess_eq (m := 8) (by norm_num)]
  ring

/-- At $m = 8$ and $c_A = 45$, every integer factorization $m = \bar{m} \dbar{m}$ with
$1 \le \bar{m}$ strictly increases memory accesses when nesting FGMRES, justifying why $(F_8, M)$
is not split into $(F_4, F_2, M)$. -/
theorem fgmresMemAccess_eight_lt_nestedFgmresMemAccess {cM : ℝ} {mBar mBarBar : ℕ}
    (hmBar : 1 ≤ mBar) (hm : mBar * mBarBar = 8) :
    fgmresMemAccess 45 cM 8 < nestedFgmresMemAccess 45 cM mBar mBarBar := by
  have hmbbPos : 1 ≤ mBarBar := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
  have hmBarLe : mBar ≤ 8 := by nlinarith
  have hcast : (8 : ℝ) = (mBar : ℝ) * (mBarBar : ℝ) := by exact_mod_cast hm.symm
  rw [← sub_pos, nestedFgmresMemAccess_eq hcast]
  interval_cases mBar <;> try omega
  · have hmbb : mBarBar = 8 := by omega
    subst hmbb; ring_nf; norm_num
  · have hmbb : mBarBar = 4 := by omega
    subst hmbb; ring_nf; norm_num
  · have hmbb : mBarBar = 2 := by omega
    subst hmbb; ring_nf; norm_num
  · have hmbb : mBarBar = 1 := by omega
    subst hmbb; ring_nf; norm_num

/-- General small-$m$ overhead threshold: for every integer factorization $m = \bar{m} \dbar{m}$
with $1 \le \bar{m}$, $1 \le \dbar{m}$, $m \le 3$, and any $c_A > 0$, two-level nested FGMRES
strictly increases memory accesses over single-level FGMRES. -/
theorem fgmresMemAccess_lt_nestedFgmresMemAccess_of_le_three
    {cA cM : ℝ} {m mBar mBarBar : ℕ}
    (hcA : 0 < cA) (hmBar : 1 ≤ mBar) (hmBarBar : 1 ≤ mBarBar)
    (hm : m = mBar * mBarBar) (hm3 : m ≤ 3) :
    fgmresMemAccess cA cM m < nestedFgmresMemAccess cA cM mBar mBarBar := by
  have hcast : (m : ℝ) = (mBar : ℝ) * (mBarBar : ℝ) := by exact_mod_cast hm
  have hcases : mBar = 1 ∨ mBarBar = 1 := by
    by_contra hne
    push Not at hne
    have h1 : 2 ≤ mBar := by omega
    have h2 : 2 ≤ mBarBar := by omega
    nlinarith
  rw [← sub_pos, nestedFgmresMemAccess_eq hcast]
  rcases hcases with rfl | rfl
  · have hm' : (m : ℝ) = mBarBar := by exact_mod_cast (by omega : m = mBarBar)
    rw [hm']
    ring_nf
    linarith
  · have hm' : (m : ℝ) = mBar := by exact_mod_cast (by omega : m = mBar)
    have hmBarPos : (0 : ℝ) < mBar := by exact_mod_cast hmBar
    rw [hm']
    have hdiff :
        fgmresMemAccess cA cM mBar + cA * mBar + (5 / 2 : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * mBar +
            (5 / 2 : ℝ) * (mBar : ℝ) ^ 2 - (5 / 2 : ℝ) * (mBar : ℝ) ^ 2 -
            fgmresMemAccess cA cM mBar =
          (cA + 5 / 2) * mBar := by
      ring
    rw [hdiff]
    positivity

/-- Sharpness of the small-$m$ overhead bound $m \le 3$: at $m = 4 = 2 \cdot 2$ and $c_A = 1$,
two-level nested FGMRES $(F_2, F_2, M)$ already saves $8$ accesses over $(F_4, M)$. -/
theorem nestedFgmresMemAccess_one_two_two_lt (cM : ℝ) :
    nestedFgmresMemAccess 1 cM 2 2 < fgmresMemAccess 1 cM 4 := by
  rw [← sub_lt_zero, nestedFgmresMemAccess_eq (m := 4) (by norm_num)]
  ring_nf
  norm_num

/-! ### 3. Two-level nested FGMRES–Richardson memory-access model (Eq. (3)) -/

/-- Rough model of memory accesses per row $n$ for two-level nested FGMRES–Richardson
$(F_{\bar{m}}, R_{\dbar{m}}, M)$, given by
$c_A \bar{m} + O_{(R_{\dbar{m}}, M)} \bar{m} + \frac{5}{2} \bar{m}^2$. -/
noncomputable def nestedFgmresRichardsonMemAccess (cA cM mBar mBarBar : ℝ) : ℝ :=
  cA * mBar + richardsonMemAccess cA cM mBarBar * mBar + (5 / 2 : ℝ) * mBar ^ 2

/-- Definitional expansion of `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess`. -/
theorem nestedFgmresRichardsonMemAccess_def (cA cM mBar mBarBar : ℝ) :
    nestedFgmresRichardsonMemAccess cA cM mBar mBarBar =
      cA * mBar + richardsonMemAccess cA cM mBarBar * mBar + (5 / 2 : ℝ) * mBar ^ 2 := rfl

/-- Evaluation of `Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess` at $\bar{m} = 0$. -/
@[simp, grind =]
theorem nestedFgmresRichardsonMemAccess_zero_left (cA cM mBarBar : ℝ) :
    nestedFgmresRichardsonMemAccess cA cM 0 mBarBar = 0 := by
  rw [nestedFgmresRichardsonMemAccess_def]
  ring

/-- Sharpness at the trivial boundary $\bar{m} = m, \dbar{m} = 1$: one step of inner Richardson
with zero initial guess adds zero overhead over $(F_m, M)$. -/
@[simp, grind =]
theorem nestedFgmresRichardsonMemAccess_one_right (cA cM m : ℝ) :
    nestedFgmresRichardsonMemAccess cA cM m 1 = fgmresMemAccess cA cM m := by
  rw [nestedFgmresRichardsonMemAccess_def, richardsonMemAccess_one, fgmresMemAccess_def]

/-- Comparison identity for two-level nested FGMRES–Richardson against single-level FGMRES when
$m = \bar{m} \dbar{m}$, expressing $O_{(F_{\bar{m}}, R_{\dbar{m}}, M)}$ as
$O_{(F_m, M)} + 4(\dbar{m} - 1)\bar{m} + \frac{5}{2}\bar{m}^2 - \frac{5}{2}m^2$,
where both $c_A$ and $c_M$ cancel completely from the difference. -/
theorem nestedFgmresRichardsonMemAccess_eq {cA cM m mBar mBarBar : ℝ} (hm : m = mBar * mBarBar) :
    nestedFgmresRichardsonMemAccess cA cM mBar mBarBar =
      fgmresMemAccess cA cM m + 4 * (mBarBar - 1) * mBar +
        (5 / 2 : ℝ) * mBar ^ 2 - (5 / 2 : ℝ) * m ^ 2 := by
  rw [nestedFgmresRichardsonMemAccess_def, richardsonMemAccess_def, fgmresMemAccess_def, hm]
  ring

/-- Universal memory-access reduction from replacing $(F_m, M)$ with
$(F_{\bar{m}}, R_{\dbar{m}}, M)$: for arbitrary $c_A, c_M \in \mathbb{R}$, any real $m \ge 2$
(hence in particular $m \ge 3$), and any $0 < \bar{m} < m$ with $\dbar{m} = m / \bar{m}$, nested
FGMRES–Richardson strictly reduces memory accesses. -/
theorem nestedFgmresRichardsonMemAccess_lt_fgmresMemAccess
    {cA cM m mBar mBarBar : ℝ}
    (hm : 2 ≤ m) (hmBarPos : 0 < mBar) (hmBarLt : mBar < m)
    (hmBarBar : mBarBar = m / mBar) :
    nestedFgmresRichardsonMemAccess cA cM mBar mBarBar < fgmresMemAccess cA cM m := by
  have hmProd : m = mBar * mBarBar := by
    rw [hmBarBar]
    field_simp
  rw [← sub_lt_zero, nestedFgmresRichardsonMemAccess_eq hmProd]
  have hdiff :
      fgmresMemAccess cA cM m + 4 * (mBarBar - 1) * mBar + (5 / 2 : ℝ) * mBar ^ 2 -
          (5 / 2 : ℝ) * m ^ 2 - fgmresMemAccess cA cM m =
        (m - mBar) * (4 - (5 / 2 : ℝ) * (m + mBar)) := by
    have hmul : mBarBar * mBar = m := by linarith
    calc
      fgmresMemAccess cA cM m + 4 * (mBarBar - 1) * mBar + (5 / 2 : ℝ) * mBar ^ 2 -
          (5 / 2 : ℝ) * m ^ 2 - fgmresMemAccess cA cM m
        = 4 * (mBarBar * mBar - mBar) + (5 / 2 : ℝ) * mBar ^ 2 - (5 / 2 : ℝ) * m ^ 2 := by ring
      _ = 4 * (m - mBar) + (5 / 2 : ℝ) * mBar ^ 2 - (5 / 2 : ℝ) * m ^ 2 := by rw [hmul]
      _ = (m - mBar) * (4 - (5 / 2 : ℝ) * (m + mBar)) := by ring
  rw [hdiff]
  have hpos : 0 < m - mBar := by linarith
  have hneg : 4 - (5 / 2 : ℝ) * (m + mBar) < 0 := by linarith
  nlinarith

/-- Integer factorization version of
`Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess_lt_fgmresMemAccess`: for any natural
numbers
$1 \le \bar{m} < m$ (which forces $2 \le m$) with $\bar{m} \dbar{m} = m$, nested FGMRES–Richardson
strictly reduces memory accesses. -/
theorem nestedFgmresRichardsonMemAccess_lt_fgmresMemAccess_nat
    {cA cM : ℝ} {m mBar mBarBar : ℕ}
    (hmBar : 1 ≤ mBar) (hmBarLt : mBar < m) (hm : mBar * mBarBar = m) :
    nestedFgmresRichardsonMemAccess cA cM mBar mBarBar < fgmresMemAccess cA cM m := by
  have hm2 : 2 ≤ m := by omega
  have hmBarPos : (0 : ℝ) < mBar := by exact_mod_cast hmBar
  have hmBarBar : (mBarBar : ℝ) = (m : ℝ) / (mBar : ℝ) := by
    have hcast : (mBar : ℝ) * (mBarBar : ℝ) = (m : ℝ) := by exact_mod_cast hm
    field_simp
    linarith
  exact nestedFgmresRichardsonMemAccess_lt_fgmresMemAccess
    (by exact_mod_cast hm2) hmBarPos (by exact_mod_cast hmBarLt) hmBarBar

/-- Sharpness of the threshold $m \ge 2$ in
`Papers.arxiv_2505_20719.nestedFgmresRichardsonMemAccess_lt_fgmresMemAccess`: for $m = 1 < 8/5$
with
$\bar{m} = 1/2$ and $\dbar{m} = 2$, nested FGMRES–Richardson costs strictly more than $(F_1, M)$. -/
theorem fgmresMemAccess_lt_nestedFgmresRichardsonMemAccess_one (cA cM : ℝ) :
    fgmresMemAccess cA cM 1 < nestedFgmresRichardsonMemAccess cA cM (1 / 2) 2 := by
  rw [← sub_pos, nestedFgmresRichardsonMemAccess_eq (m := 1) (by norm_num)]
  ring_nf
  norm_num

/-- Exact memory-access gain $-104$ of replacing $(F_8, M)$ with $(F_4, R_2, M)$ in F3R,
independent of $c_A$ and $c_M$. -/
theorem nestedFgmresRichardsonMemAccess_four_two_eq (cA cM : ℝ) :
    nestedFgmresRichardsonMemAccess cA cM 4 2 = fgmresMemAccess cA cM 8 - 104 := by
  rw [nestedFgmresRichardsonMemAccess_eq (m := 8) (by norm_num)]
  ring

/-- Specific F3R check: replacing $(F_8, M)$ with $(F_4, R_2, M)$ strictly reduces memory accesses
for all $c_A, c_M \in \mathbb{R}$. -/
theorem nestedFgmresRichardsonMemAccess_four_two_lt (cA cM : ℝ) :
    nestedFgmresRichardsonMemAccess cA cM 4 2 < fgmresMemAccess cA cM 8 := by
  rw [nestedFgmresRichardsonMemAccess_four_two_eq]
  linarith

/-! ### 4. Four-level F3R memory-access model and inner call count -/

/-- Rough model of memory accesses per row $n$ for one cycle of the four-level nested solver
F3R $(F_{m_1}, F_{m_2}, F_{m_3}, R_{m_4}, M)$. -/
noncomputable def f3rMemAccess (cA cM m1 m2 m3 m4 : ℝ) : ℝ :=
  cA * m1 +
    (cA * m2 + nestedFgmresRichardsonMemAccess cA cM m3 m4 * m2 + (5 / 2 : ℝ) * m2 ^ 2) * m1 +
    (5 / 2 : ℝ) * m1 ^ 2

/-- Definitional expansion of `Papers.arxiv_2505_20719.f3rMemAccess`. -/
theorem f3rMemAccess_def (cA cM m1 m2 m3 m4 : ℝ) :
    f3rMemAccess cA cM m1 m2 m3 m4 =
      cA * m1 +
        (cA * m2 + nestedFgmresRichardsonMemAccess cA cM m3 m4 * m2 + (5 / 2 : ℝ) * m2 ^ 2) *
          m1 +
        (5 / 2 : ℝ) * m1 ^ 2 := rfl

/-- Closed-form polynomial expansion of `Papers.arxiv_2505_20719.f3rMemAccess`, isolating the
$A$-SpMV count
$m_1 + m_1 m_2 + m_1 m_2 m_3 m_4$, primary preconditioner call count $m_1 m_2 m_3 m_4$, and
Richardson/Arnoldi vector access terms. -/
theorem f3rMemAccess_eq (cA cM m1 m2 m3 m4 : ℝ) :
    f3rMemAccess cA cM m1 m2 m3 m4 =
      cA * (m1 + m1 * m2 + m1 * m2 * m3 * m4) +
        cM * (m1 * m2 * m3 * m4) +
        4 * (m1 * m2 * m3 * (m4 - 1)) +
        (5 / 2 : ℝ) * (m1 * m2 * m3 ^ 2 + m1 * m2 ^ 2 + m1 ^ 2) := by
  rw [f3rMemAccess_def, nestedFgmresRichardsonMemAccess_def, richardsonMemAccess_def]
  ring

/-- Evaluation of `Papers.arxiv_2505_20719.f3rMemAccess` at the default F3R parameters
$(m_1, m_2, m_3, m_4) = (100, 8, 4, 2)$. -/
theorem f3rMemAccess_default (cA cM : ℝ) :
    f3rMemAccess cA cM 100 8 4 2 = 7300 * cA + 6400 * cM + 85800 := by
  rw [f3rMemAccess_eq]
  ring

/-- Comparing 4-level F3R $(F_{m_1}, F_{m_2}, F_{m_3}, R_{m_4}, M)$ against 3-level nested FGMRES
$(F_{m_1}, F_{m_2}, F_{m_3 m_4}, M)$: replacing the inner FGMRES solver with FGMRES–Richardson
strictly reduces memory accesses whenever $0 < m_1, 0 < m_2, 1 \le m_3$, and $2 \le m_4$. -/
theorem f3rMemAccess_lt_threeLevelFgmres
    {cA cM : ℝ} {m1 m2 m3 m4 : ℕ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 1 ≤ m3) (hm4 : 2 ≤ m4) :
    f3rMemAccess cA cM m1 m2 m3 m4 <
      cA * m1 + nestedFgmresMemAccess cA cM m2 (m3 * m4) * m1 + (5 / 2 : ℝ) * (m1 : ℝ) ^ 2 := by
  have hm3Lt : m3 < m3 * m4 := by nlinarith
  have hinner := nestedFgmresRichardsonMemAccess_lt_fgmresMemAccess_nat
    (cA := cA) (cM := cM) hm3 hm3Lt rfl
  have hm1Pos : (0 : ℝ) < m1 := by exact_mod_cast hm1
  have hm2Pos : (0 : ℝ) < m2 := by exact_mod_cast hm2
  have hinnerCast :
      nestedFgmresRichardsonMemAccess cA cM m3 m4 <
        fgmresMemAccess cA cM ((m3 : ℝ) * m4) := by
    push_cast at hinner
    exact hinner
  have h2 :
      nestedFgmresRichardsonMemAccess cA cM m3 m4 * m2 <
        fgmresMemAccess cA cM ((m3 : ℝ) * m4) * m2 :=
    mul_lt_mul_of_pos_right hinnerCast hm2Pos
  have h1 :
      (cA * m2 + nestedFgmresRichardsonMemAccess cA cM m3 m4 * m2 +
          (5 / 2 : ℝ) * (m2 : ℝ) ^ 2) * m1 <
        (cA * m2 + fgmresMemAccess cA cM ((m3 : ℝ) * m4) * m2 +
          (5 / 2 : ℝ) * (m2 : ℝ) ^ 2) * m1 :=
    mul_lt_mul_of_pos_right (by linarith) hm1Pos
  rw [f3rMemAccess_def, nestedFgmresMemAccess_def]
  linarith

/-- At $c_A = 45$ and default F3R parameters $(100, 8, 4, 2)$, 4-level F3R strictly reduces memory
accesses relative to the 2-level reference $(F_{100}, F_{64}, M)$ (saving $927{,}200$ accesses per
$m_1$-cycle). -/
theorem f3rMemAccess_default_lt_twoLevelFgmres (cM : ℝ) :
    f3rMemAccess 45 cM 100 8 4 2 <
      45 * 100 + fgmresMemAccess 45 cM 64 * 100 + (5 / 2 : ℝ) * 100 ^ 2 := by
  rw [f3rMemAccess_default, fgmresMemAccess_def]
  linarith

/-- Number of primary preconditioner calls (equivalently, innermost Richardson iterations)
executed per outermost FGMRES iteration in F3R: $m_2 m_3 m_4$. -/
def f3rInnerPrecondCalls (m2 m3 m4 : ℕ) : ℕ :=
  m2 * m3 * m4

/-- Definitional expansion of `Papers.arxiv_2505_20719.f3rInnerPrecondCalls`. -/
theorem f3rInnerPrecondCalls_def (m2 m3 m4 : ℕ) :
    f3rInnerPrecondCalls m2 m3 m4 = m2 * m3 * m4 := rfl

/-- At the default F3R configuration $(m_2, m_3, m_4) = (8, 4, 2)$, the innermost Richardson solver
performs $8 \cdot 4 \cdot 2 = 64$ iterations (and calls to $M$) per outermost iteration. -/
theorem f3rInnerPrecondCalls_default : f3rInnerPrecondCalls 8 4 2 = 64 := rfl

/-- The coefficient of $c_M$ in `Papers.arxiv_2505_20719.f3rMemAccess` is $m_1$ times
`Papers.arxiv_2505_20719.f3rInnerPrecondCalls m2 m3 m4`. -/
theorem f3rMemAccess_cM_coeff (cA cM : ℝ) (m1 m2 m3 m4 : ℕ) :
    f3rMemAccess cA (cM + 1) m1 m2 m3 m4 - f3rMemAccess cA cM m1 m2 m3 m4 =
      (m1 : ℝ) * (f3rInnerPrecondCalls m2 m3 m4 : ℝ) := by
  rw [f3rMemAccess_eq, f3rMemAccess_eq, f3rInnerPrecondCalls_def]
  push_cast
  ring

end Papers.arxiv_2505_20719

end
