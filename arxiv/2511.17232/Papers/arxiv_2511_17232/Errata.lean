module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Guo, Wanfeng Qi, "Two kinds of
   parametric piecewise rational interpolation kernels for image magnification",
   arXiv:2511.17232 (v1), https://arxiv.org/abs/2511.17232v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17232.Defs
public import Papers.arxiv_2511_17232.ClassicalKernels
public import Papers.arxiv_2511_17232.CubicLinearKernel
public import Papers.arxiv_2511_17232.QuarticZeroDeriv
public import Papers.arxiv_2511_17232.QuarticZeroSecond
public import Papers.arxiv_2511_17232.QuarticNonzeroDeriv
public import Papers.arxiv_2511_17232.QuarticNonzeroFifth

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Source Discrepancies, Counterexamples, and Repaired References

Compiling counterexamples and sharp repaired theorem references for the six statement
discrepancies in `arXiv:2511.17232v1` documented in `README.md#formalization-notes`:

1. **Cubic kernel outer sign (`S3Printed`, eq. (396))**: at $a_{02} = -2$, the printed outer
   sign produces a slope jump ($-1$ vs. $+1$) at $t = 1$ (so `S3Printed (-2)` is neither
   differentiable at `1` nor $C^1$) and breaks partition of unity at $t = 1/2$ (stencil sum
   $3/2 \ne 1$); the repaired kernel `S3 (-2)` is $C^1$, satisfies partition of unity, and
   matches `deriv normSinc 1 = -1`.
2. **Cubic/linear kernel `S31` (Section 3 & Table 1)**: `S31 1` fails approximation order `2`;
   `S31 0` is $C^1$ and equals `S3 (-2)` despite the printed `a01 ≠ 0` exclusion; and
   branches `(i)` and `(iii)` of `S31PUSystem` contain parameter tuples outside branch `(v)`
   while their kernels coincide with `S3 (-3)` and `S3 (-1)`.
3. **Branch 2 outer denominator parameter (`branch2B11Printed`, `S41Branch2Printed`, lines 812
   and 948)**: omitting `+ 3 * a10` yields a non-$C^1$ kernel at `(0, 0, 0, 4, 16)` (left/right
   slopes $-4 \ne -7$ at $t = 1$) even though all denominators on $[0, 1]$ and $[1, 2]$ are
   positive and the 23-term denominator polynomial equals `560 ≠ 0`; the repaired `S41Branch2`
   at `(0, 0, 0, 4, 16)` is globally $C^1$ with slope `-4` at $t = 1$.
4. **Third zero-derivative quartic/linear kernel (`S41_3Printed`, line 929)**: printing
   `(2 * a01 + 4)` instead of `(2 * a02 + 4)` breaks partition of unity at `(a01, a02) = (0, -3)`
   (stencil sum $3/2 \ne 1$ at $t = 1/2$); the repaired `S41_3 (-3)` is $C^1$ and satisfies
   partition of unity.
5. **Global $C^3$ impossibility for `S41_4` (lines 1006–1007, 1058, 1069)**: the degree-4
   polynomial of line 1006 has a root $r_0 \in (0, 1)$, yet the corresponding `S41_4` kernel
   fails even $C^2$ continuity for every `a03`, and `S41_4` is never $C^3$ for any `-1 < a01`.
6. **Approximation order $> 1$ for `S41_5` with `a01 ≠ 0` (lines 1035–1037)**: at
   `(a01, a02, a03) = (1, -5/2, -1)` (`a01 ≠ 0`), `S41_5` degenerates to `S3 (-5 / 2)` and
   attains approximation order `3` (and `2`).

## Main declarations

* `S3Printed`, `S3Printed_def`, `not_differentiableAt_S3Printed_neg_two_one`,
  `not_contDiff_one_S3Printed_neg_two`, `not_hasPartitionOfUnity_S3Printed_neg_two`,
  `S3_repaired_at_neg_two`
* `not_hasApproxOrder_two_S31_one`, `S31_zero_valid`, `S31_branch_i_not_branch_v`,
  `S31_branch_iii_not_branch_v`, `S31_branch_i_iii_eq_S3`
* `branch2B11Printed`, `branch2B11Printed_def`, `S41Branch2Printed`, `S41Branch2Printed_def`,
  `S41Branch2Printed_ex_denoms`, `not_differentiableAt_S41Branch2Printed_ex`,
  `not_contDiff_one_S41Branch2Printed_ex`, `differentiableAt_S41Branch2_ex`,
  `deriv_S41Branch2_ex_one`
* `S41_3Printed`, `S41_3Printed_def`, `not_hasPartitionOfUnity_S41_3Printed_ex`,
  `S41_3_repaired_ex`
* `exists_root_poly1006_not_contDiff_two`, `S41_4_C2_not_C3_all`
* `S41_5_order_three_nonzero_a01`, `S41_5_order_three_line`

## Source correspondence

`elsarticle-template-numV20241216.tex` (`arXiv:2511.17232v1`):
* Equation (396) and lines 403–406 ($S_3$); lines 512, 581, and Table 1 line 1054 ($S_{3/1}$);
  lines 812, 818–825, and 948 (Branch 2 $b_{11}$); line 929 ($S_{4/1}^3$); lines 1005–1007,
  1058, and 1069 ($S_{4/1}^4$); lines 1035–1037 ($S_{4/1}^5$).
-/

namespace Papers.arxiv_2511_17232

public section

open Set

/-! ### Private Helpers -/

private lemma hasDerivAt_quartic (c0 c1 c2 c3 c4 r : ℝ) :
    HasDerivAt (fun x ↦ c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
      (c1 + 2 * c2 * r + 3 * c3 * r ^ 2 + 4 * c4 * r ^ 3) r := by
  have h01 := ((hasDerivAt_id' r).const_mul c1).const_add c0
  have h2 := (hasDerivAt_pow 2 r).const_mul c2
  have h3 := (hasDerivAt_pow 3 r).const_mul c3
  have h4 := (hasDerivAt_pow 4 r).const_mul c4
  refine (((h01.add h2).add h3).add h4).congr_deriv ?_
  simp only [Nat.add_one_sub_one]
  ring

private lemma not_hasPartitionOfUnity_radialKernel_half {p₀ p₁ : ℝ → ℝ}
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (hne : p₁ (3 / 2) + p₀ (1 / 2) + p₀ (1 - 1 / 2) + p₁ (2 - 1 / 2) ≠ 1) :
    ¬ HasPartitionOfUnity (radialKernel p₀ p₁) := by
  intro hpu
  rw [hasPartitionOfUnity_def] at hpu
  have hs := hasSum_int_sub_of_support_two
    (fun r hr ↦ radialKernel_eq_zero_of_two_le p₀ p₁ hr) (1 / 2)
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (by constructor <;> norm_num)
  rw [hfl, Int.cast_zero, sub_zero] at hs
  have hsum1 : ∑ m ∈ Finset.Icc (-1 : ℤ) 2,
      radialKernel p₀ p₁ ((1 / 2 : ℝ) - (m : ℝ)) = 1 :=
    ((hpu (1 / 2)).unique hs).symm
  have hmom := radialKernel_moment_eq h01 h12 0 (t := 1 / 2) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul] at hmom
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hmom
  exact hne (hmom.symm.trans hsum1)

/-! ### 1. Equation (396): Outer Sign of `S3` -/

/-- The cubic kernel expression literally printed in equation (396) of `arXiv:2511.17232v1`,
with outer piece `-(3 + a02) * (2 - |t|) ^ 2 * (1 - |t|)` on `1 ≤ |t| < 2`. -/
noncomputable def S3Printed (a02 t : ℝ) : ℝ :=
  radialKernel (fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2))
    (fun r ↦ -(3 + a02) * (2 - r) ^ 2 * (1 - r)) t

/-- Definitional unfolding of `S3Printed`. -/
theorem S3Printed_def (a02 t : ℝ) :
    S3Printed a02 t =
      radialKernel (fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2))
        (fun r ↦ -(3 + a02) * (2 - r) ^ 2 * (1 - r)) t := by rfl

/-- At `a02 = -2`, `S3Printed (-2)` is not differentiable at `t = 1`: its left derivative is `-1`
while its right derivative is `+1`. -/
theorem not_differentiableAt_S3Printed_neg_two_one :
    ¬ DifferentiableAt ℝ (S3Printed (-2)) 1 := by
  rw [show S3Printed (-2) = _ from funext (S3Printed_def (-2))]
  have hp₀ : HasDerivAt
      (fun r : ℝ ↦ (1 - r) * (1 + r + (1 + (-2 : ℝ)) * r ^ 2)) (-1) 1 := by
    have hfn : (fun r : ℝ ↦ (1 - r) * (1 + r + (1 + (-2 : ℝ)) * r ^ 2)) =
        fun r ↦ 1 + 0 * r + (-2) * r ^ 2 + 1 * r ^ 3 + 0 * r ^ 4 := by
      ext r; ring
    rw [hfn]
    convert hasDerivAt_quartic 1 0 (-2) 1 0 1 using 1
    norm_num
  have hp₁ : HasDerivAt
      (fun r : ℝ ↦ -(3 + (-2 : ℝ)) * (2 - r) ^ 2 * (1 - r)) 1 1 := by
    have hfn : (fun r : ℝ ↦ -(3 + (-2 : ℝ)) * (2 - r) ^ 2 * (1 - r)) =
        fun r ↦ -4 + 8 * r + (-5) * r ^ 2 + 1 * r ^ 3 + 0 * r ^ 4 := by
      ext r; ring
    rw [hfn]
    convert hasDerivAt_quartic (-4) 8 (-5) 1 0 1 using 1
    norm_num
  exact not_differentiableAt_radialKernel_one_of_deriv_ne (by norm_num) (by norm_num)
    hp₀ hp₁ (by norm_num)

/-- At `a02 = -2`, `S3Printed (-2)` is not globally $C^1(\mathbb{R})$. -/
theorem not_contDiff_one_S3Printed_neg_two : ¬ ContDiff ℝ 1 (S3Printed (-2)) :=
  fun h ↦ not_differentiableAt_S3Printed_neg_two_one ((h.differentiable one_ne_zero) 1)

/-- At `a02 = -2`, `S3Printed (-2)` fails the pointwise partition of unity property (at `t = 1/2`,
the 4-term stencil sum equals `3 / 2 ≠ 1`). -/
theorem not_hasPartitionOfUnity_S3Printed_neg_two :
    ¬ HasPartitionOfUnity (S3Printed (-2)) := by
  rw [show S3Printed (-2) = _ from funext (S3Printed_def (-2))]
  refine not_hasPartitionOfUnity_radialKernel_half (by norm_num) (by norm_num) ?_
  norm_num

/-- Sharp repaired statement for `S3 (-2)` (with positive outer sign): it is globally
$C^1(\mathbb{R})$, satisfies `deriv (S3 (-2)) 1 = deriv normSinc 1` (matching lines 403–406), and
satisfies pointwise partition of unity. -/
theorem S3_repaired_at_neg_two :
    ContDiff ℝ 1 (S3 (-2)) ∧
      deriv (S3 (-2)) 1 = deriv normSinc 1 ∧
      HasPartitionOfUnity (S3 (-2)) :=
  ⟨contDiff_one_S3 (-2), deriv_S3_neg_two_one, hasPartitionOfUnity_S3 (-2)⟩

/-! ### 2. Section 3 & Table 1: Approximation Order and Branches of `S31` -/

/-- Counterexample to Table 1 (line 1054): at `a01 = 1`, `S31 1` does not attain approximation
order `2` (every `-1 < a01` has exact approximation order `1`). -/
theorem not_hasApproxOrder_two_S31_one : ¬ HasApproxOrder (S31 1) 2 :=
  not_hasApproxOrder_two_S31 (by norm_num)

/-- Despite the `a01 ≠ 0` exclusion on line 512, `S31 0` is globally $C^1(\mathbb{R})$ and
coincides with the cubic kernel `S3 (-2)`. -/
theorem S31_zero_valid : ContDiff ℝ 1 (S31 0) ∧ S31 0 = S3 (-2) :=
  ⟨contDiff_one_S31 (by norm_num), S31_zero_eq_S3⟩

/-- Counterexample to parameter-space inclusion on line 581: `(0, 2, 0, 1)` satisfies
`S31PUSystem` in branch `(i)` while failing the branch `(v)` condition `a01 = 0 ∧ b11 = 0`. -/
theorem S31_branch_i_not_branch_v :
    S31PUSystem 0 2 0 1 ∧ ¬ (0 = (0 : ℝ) ∧ (1 : ℝ) = 0) := by
  refine ⟨?_, by norm_num⟩
  rw [S31PUSystem_def]
  norm_num

/-- Counterexample to parameter-space inclusion on line 581: `(1, -1, -2, 0)` satisfies
`S31PUSystem` in branch `(iii)` while failing the branch `(v)` condition `a01 = 0 ∧ b11 = 0`. -/
theorem S31_branch_iii_not_branch_v :
    S31PUSystem 1 (-1) (-2) 0 ∧ ¬ ((1 : ℝ) = 0 ∧ (0 : ℝ) = 0) := by
  refine ⟨?_, by norm_num⟩
  rw [S31PUSystem_def]
  norm_num

/-- At the kernel level, the branch `(i)` and `(iii)` parameter witnesses `S31C1 0 0 1` and
`S31C1 1 (-2) 0` still coincide with the cubic kernels `S3 (-3)` and `S3 (-1)`. -/
theorem S31_branch_i_iii_eq_S3 :
    S31C1 0 0 1 = S3 (-3) ∧ S31C1 1 (-2) 0 = S3 (-1) :=
  ⟨S31C1_branch_i (by norm_num), S31C1_branch_iii (fun r hr ↦ by linarith [hr.1])⟩

/-! ### 3. Section 4 (Lines 812 & 948): Branch 2 `b11` Parameter -/

/-- The outer denominator parameter $b_{11}$ literally printed in lines 812 and 948 of
`arXiv:2511.17232v1`, omitting `+ 3 * a10` in the numerator. -/
noncomputable def branch2B11Printed (a01 a02 a03 a10 a11 : ℝ) : ℝ :=
  (-16 - 12 * a01 - 8 * a02 - 4 * a03 + 3 * a01 * a10 + a11 + a01 * a11) /
    (4 * branch2Denom a01 a02 a03)

/-- Definitional unfolding of `branch2B11Printed`. -/
theorem branch2B11Printed_def (a01 a02 a03 a10 a11 : ℝ) :
    branch2B11Printed a01 a02 a03 a10 a11 =
      (-16 - 12 * a01 - 8 * a02 - 4 * a03 + 3 * a01 * a10 + a11 + a01 * a11) /
        (4 * branch2Denom a01 a02 a03) := by rfl

/-- The Branch 2 kernel `S41Branch2Printed` using the printed parameter `branch2B11Printed`. -/
noncomputable def S41Branch2Printed (a01 a02 a03 a10 a11 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
      (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r))
    (fun r ↦ (1 - r) * (2 - r) ^ 2 * (a10 + (2 * a10 + a11) * r) /
      (4 * (1 + branch2B11Printed a01 a02 a03 a10 a11 * r))) t

/-- Definitional unfolding of `S41Branch2Printed`. -/
theorem S41Branch2Printed_def (a01 a02 a03 a10 a11 t : ℝ) :
    S41Branch2Printed a01 a02 a03 a10 a11 t =
      radialKernel
        (fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
          (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r))
        (fun r ↦ (1 - r) * (2 - r) ^ 2 * (a10 + (2 * a10 + a11) * r) /
          (4 * (1 + branch2B11Printed a01 a02 a03 a10 a11 * r))) t := by rfl

/-- At `(0, 0, 0, 4, 16)`, `branch2Denom 0 0 0 = 4 ≠ 0`, `branch2B11Printed 0 0 0 4 16 = 0` (so all
denominators on $[0, 1]$ and $[1, 2]$ equal `1` or `4` and never vanish), and the 23-term
nonvanishing denominator polynomial of lines 818–824 evaluates to `560 ≠ 0`. -/
theorem S41Branch2Printed_ex_denoms :
    branch2Denom 0 0 0 = 4 ∧
      branch2B11Printed 0 0 0 4 16 = 0 ∧
      (∀ r : ℝ, 1 + (0 : ℝ) * r = 1) ∧
      (∀ r : ℝ, 4 * (1 + branch2B11Printed 0 0 0 4 16 * r) = 4) ∧
      (-24 * (4 : ℝ) - 42 * 0 * 4 - 18 * 0 ^ 2 * 4 - 12 * 0 * 4 -
        12 * 0 * 0 * 4 - 6 * 0 * 4 - 6 * 0 * 0 * 4 + 9 * 4 ^ 2 + 18 * 0 * 4 ^ 2 +
        9 * 0 ^ 2 * 4 ^ 2 - 8 * 16 - 14 * 0 * 16 - 6 * 0 ^ 2 * 16 - 4 * 0 * 16 -
        4 * 0 * 0 * 16 - 2 * 0 * 16 - 2 * 0 * 0 * 16 + 6 * 4 * 16 + 12 * 0 * 4 * 16 +
        6 * 0 ^ 2 * 4 * 16 + 16 ^ 2 + 2 * 0 * 16 ^ 2 + 0 ^ 2 * 16 ^ 2 = 560) := by
  have hb : branch2B11Printed 0 0 0 4 16 = 0 := by
    rw [branch2B11Printed_def, branch2Denom_def]
    norm_num
  refine ⟨by rw [branch2Denom_def]; norm_num, hb, fun r ↦ by ring, ?_, by norm_num⟩
  intro r
  rw [hb]
  ring

/-- Counterexample at `(0, 0, 0, 4, 16)`: `S41Branch2Printed 0 0 0 4 16` is not differentiable at
`t = 1`, having left derivative `-4` and right derivative `-7`. -/
theorem not_differentiableAt_S41Branch2Printed_ex :
    ¬ DifferentiableAt ℝ (S41Branch2Printed 0 0 0 4 16) 1 := by
  have hb : branch2B11Printed 0 0 0 4 16 = 0 := S41Branch2Printed_ex_denoms.2.1
  rw [show S41Branch2Printed 0 0 0 4 16 = _ from funext (S41Branch2Printed_def 0 0 0 4 16)]
  have hp₀ : HasDerivAt
      (fun r : ℝ ↦ (1 - r) * (1 + (1 + 0) * r + (1 + 0 + 0) * r ^ 2 +
        (1 + 0 + 0 + 0) * r ^ 3) / (1 + 0 * r)) (-4) 1 := by
    have hfn : (fun r : ℝ ↦ (1 - r) * (1 + (1 + 0) * r + (1 + 0 + 0) * r ^ 2 +
          (1 + 0 + 0 + 0) * r ^ 3) / (1 + 0 * r)) =
        fun r ↦ 1 + 0 * r + 0 * r ^ 2 + 0 * r ^ 3 + (-1) * r ^ 4 := by
      ext r; simp only [zero_mul, add_zero, div_one]; ring
    rw [hfn]
    convert hasDerivAt_quartic 1 0 0 0 (-1) 1 using 1
    norm_num
  have hp₁ : HasDerivAt
      (fun r : ℝ ↦ (1 - r) * (2 - r) ^ 2 * (4 + (2 * 4 + 16) * r) /
        (4 * (1 + branch2B11Printed 0 0 0 4 16 * r))) (-7) 1 := by
    have hfn : (fun r : ℝ ↦ (1 - r) * (2 - r) ^ 2 * (4 + (2 * 4 + 16) * r) /
          (4 * (1 + branch2B11Printed 0 0 0 4 16 * r))) =
        fun r ↦ 4 + 16 * r + (-43) * r ^ 2 + 29 * r ^ 3 + (-6) * r ^ 4 := by
      ext r; rw [hb]; ring
    rw [hfn]
    convert hasDerivAt_quartic 4 16 (-43) 29 (-6) 1 using 1
    norm_num
  exact not_differentiableAt_radialKernel_one_of_deriv_ne (by rw [hb]; norm_num)
    (by rw [hb]; norm_num) hp₀ hp₁ (by norm_num)

/-- At `(0, 0, 0, 4, 16)`, `S41Branch2Printed 0 0 0 4 16` is not $C^1(\mathbb{R})$. -/
theorem not_contDiff_one_S41Branch2Printed_ex :
    ¬ ContDiff ℝ 1 (S41Branch2Printed 0 0 0 4 16) :=
  fun h ↦ not_differentiableAt_S41Branch2Printed_ex ((h.differentiable one_ne_zero) 1)

private lemma s41Branch2_ex_profiles :
    let p₀ : ℝ → ℝ := fun r ↦ (1 - r) * (1 + (1 + 0) * r + (1 + 0 + 0) * r ^ 2 +
      (1 + 0 + 0 + 0) * r ^ 3) / (1 + 0 * r)
    let p₁ : ℝ → ℝ := fun r ↦ (1 - r) * (2 - r) ^ 2 * (4 + (2 * 4 + 16) * r) /
      (4 * (1 + branch2B11 0 0 0 4 16 * r))
    let N₀ : ℝ → ℝ := fun r ↦ 1 + 0 * r + 0 * r ^ 2 + 0 * r ^ 3 + (-1) * r ^ 4
    let N₀' : ℝ → ℝ := fun r ↦ 0 + 2 * 0 * r + 3 * 0 * r ^ 2 + 4 * (-1) * r ^ 3
    let N₁ : ℝ → ℝ := fun r ↦ 16 + 64 * r + (-172) * r ^ 2 + 116 * r ^ 3 + (-24) * r ^ 4
    let N₁' : ℝ → ℝ := fun r ↦ 64 + 2 * (-172) * r + 3 * 116 * r ^ 2 + 4 * (-24) * r ^ 3
    p₀ = (fun r ↦ N₀ r / (1 + 0 * r)) ∧
      p₁ = (fun r ↦ N₁ r / (4 + 3 * r)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (divLinearDeriv1 N₀ N₀' 1 0 r) r) ∧
      (∀ r ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (divLinearDeriv1 N₁ N₁' 4 3 r) r) ∧
      p₀ 1 = p₁ 1 ∧ p₁ 2 = 0 ∧
      divLinearDeriv1 N₀ N₀' 1 0 0 = 0 ∧
      divLinearDeriv1 N₀ N₀' 1 0 1 = divLinearDeriv1 N₁ N₁' 4 3 1 ∧
      divLinearDeriv1 N₁ N₁' 4 3 2 = 0 ∧
      divLinearDeriv1 N₁ N₁' 4 3 1 = -4 := by
  intro p₀ p₁ N₀ N₀' N₁ N₁'
  have hb : branch2B11 0 0 0 4 16 = 3 / 4 := by
    rw [branch2B11_def, branch2Denom_def]
    norm_num
  have hp0 : p₀ = (fun r ↦ N₀ r / (1 + 0 * r)) := by
    ext r; dsimp [p₀, N₀]; congr 1; ring
  have hp1 : p₁ = (fun r ↦ N₁ r / (4 + 3 * r)) := by
    ext r; dsimp [p₁, N₁]; rw [hb]
    have hden : 4 * (1 + (3 / 4 : ℝ) * r) = 4 + 3 * r := by ring
    rw [hden]; congr 1; ring
  have hd0_ne : ∀ r ∈ Icc (0 : ℝ) 1, (1 : ℝ) + 0 * r ≠ 0 := fun _ _ ↦ by norm_num
  have hd1_ne : ∀ r ∈ Icc (1 : ℝ) 2, (4 : ℝ) + 3 * r ≠ 0 := fun r hr ↦ by linarith [hr.1]
  refine ⟨hp0, hp1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [hp0]
    exact divLinear_hasDerivAt (hasDerivAt_quartic 1 0 0 0 (-1) r) (hd0_ne r hr)
  · intro r hr
    rw [hp1]
    exact divLinear_hasDerivAt (hasDerivAt_quartic 16 64 (-172) 116 (-24) r) (hd1_ne r hr)
  · rw [hp0, hp1]; dsimp [N₀, N₁]; norm_num
  · rw [hp1]; dsimp [N₁]; norm_num
  · simp [divLinearDeriv1_def, N₀, N₀']
  · simp [divLinearDeriv1_def, N₀, N₀', N₁, N₁']; norm_num
  · simp [divLinearDeriv1_def, N₁, N₁']; norm_num
  · simp [divLinearDeriv1_def, N₁, N₁']; norm_num

/-- Contrast with the repaired kernel `S41Branch2`: at `(0, 0, 0, 4, 16)`, `branch2B11` equals
`3 / 4` (giving positive denominator `4 + 3 * r` on `[1, 2]`), and `S41Branch2 0 0 0 4 16` is
globally $C^1(\mathbb{R})$. -/
theorem differentiableAt_S41Branch2_ex : ContDiff ℝ 1 (S41Branch2 0 0 0 4 16) := by
  rw [show S41Branch2 0 0 0 4 16 = _ from funext (S41Branch2_def 0 0 0 4 16)]
  obtain ⟨_, _, hp₀, hp₁, h01, h12, hd0, hd1, hd2, _⟩ := s41Branch2_ex_profiles
  refine contDiff_one_radialKernel hp₀ hp₁ ?_ ?_ h01 h12 hd0 hd1 hd2
  · exact continuousOn_divLinearDeriv1 (by fun_prop) (by fun_prop) fun _ _ ↦ by norm_num
  · exact continuousOn_divLinearDeriv1 (by fun_prop) (by fun_prop) fun r hr ↦ by linarith [hr.1]

/-- First derivative of the repaired kernel `S41Branch2 0 0 0 4 16` at `t = 1` equals `-4`. -/
theorem deriv_S41Branch2_ex_one : deriv (S41Branch2 0 0 0 4 16) 1 = -4 := by
  rw [show S41Branch2 0 0 0 4 16 = _ from funext (S41Branch2_def 0 0 0 4 16)]
  obtain ⟨_, _, hp₀, hp₁, h01, h12, hd0, hd1, hd2, hslope⟩ := s41Branch2_ex_profiles
  rw [deriv_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 1, radialDeriv_one]
  exact hslope

/-! ### 4. Section 4.1 (Line 929): Inner Coefficient of `S41_3` -/

/-- The kernel expression literally printed on lines 928–932 of `arXiv:2511.17232v1`, with
inner quadratic coefficient `(2 * a01 + 4)` in place of `(2 * a02 + 4)`. -/
noncomputable def S41_3Printed (a01 a02 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) ^ 2 * (2 + 3 * r + (2 * a01 + 4) * r ^ 2) / (2 - r))
    (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (6 + 2 * a02) / (-3 + r)) t

/-- Definitional unfolding of `S41_3Printed`. -/
theorem S41_3Printed_def (a01 a02 t : ℝ) :
    S41_3Printed a01 a02 t =
      radialKernel
        (fun r ↦ (1 - r) ^ 2 * (2 + 3 * r + (2 * a01 + 4) * r ^ 2) / (2 - r))
        (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (6 + 2 * a02) / (-3 + r)) t := by rfl

/-- Counterexample at `a01 = 0, a02 = -3`: `S41_3Printed 0 (-3)` fails the pointwise partition
of unity property (at `t = 1/2`, the 4-term stencil sum equals `3 / 2 ≠ 1`). -/
theorem not_hasPartitionOfUnity_S41_3Printed_ex :
    ¬ HasPartitionOfUnity (S41_3Printed 0 (-3)) := by
  rw [show S41_3Printed 0 (-3) = _ from funext (S41_3Printed_def 0 (-3))]
  refine not_hasPartitionOfUnity_radialKernel_half (by norm_num) (by norm_num) ?_
  norm_num

/-- Sharp repaired statement at `a02 = -3`: `S41_3 (-3)` is globally $C^1(\mathbb{R})$,
satisfies pointwise partition of unity, and coincides with `S41_2 (-1 / 2) (-3)`. -/
theorem S41_3_repaired_ex :
    ContDiff ℝ 1 (S41_3 (-3)) ∧
      HasPartitionOfUnity (S41_3 (-3)) ∧
      S41_3 (-3) = S41_2 (-1 / 2) (-3) :=
  ⟨contDiff_one_S41_3 (-3), hasPartitionOfUnity_S41_3 (-3), S41_3_eq_S41_2_neg_half (-3)⟩

/-! ### 5. Section 4.2 & Table 1 (Lines 1006–1007, 1058, 1069): `S41_4` Regularity -/

/-- Counterexample to lines 1006–1007: the polynomial `-12 + 10 * r + 26 * r ^ 2 + 14 * r ^ 3 +
3 * r ^ 4` has a root `r₀ ∈ Ioo 0 1`, yet for every `a03 : ℝ` the kernel
`S41_4 r₀ (-3 * (94 + 2 * r₀ - 4 * r₀ ^ 2 + 3 * r₀ ^ 3) / 136) a03` fails both
`ContDiff ℝ 2` and `ContDiff ℝ 3`. -/
theorem exists_root_poly1006_not_contDiff_two :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1,
      (-12 + 10 * r₀ + 26 * r₀ ^ 2 + 14 * r₀ ^ 3 + 3 * r₀ ^ 4 = 0) ∧
      ∀ a03 : ℝ,
        ¬ ContDiff ℝ 2
            (S41_4 r₀ (-3 * (94 + 2 * r₀ - 4 * r₀ ^ 2 + 3 * r₀ ^ 3) / 136) a03) ∧
          ¬ ContDiff ℝ 3
            (S41_4 r₀ (-3 * (94 + 2 * r₀ - 4 * r₀ ^ 2 + 3 * r₀ ^ 3) / 136) a03) := by
  let f : ℝ → ℝ := fun r ↦ -12 + 10 * r + 26 * r ^ 2 + 14 * r ^ 3 + 3 * r ^ 4
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) := by dsimp [f]; fun_prop
  have hf0 : f 0 = -12 := by dsimp [f]; norm_num
  have hf1 : f 1 = 41 := by dsimp [f]; norm_num
  have h0_mem : (0 : ℝ) ∈ Icc (f 0) (f 1) := by rw [hf0, hf1]; constructor <;> norm_num
  obtain ⟨r₀, hr₀_icc, hr₀_root⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont h0_mem
  have hr₀_ne0 : r₀ ≠ 0 := fun h ↦ by rw [h, hf0] at hr₀_root; norm_num at hr₀_root
  have hr₀_ne1 : r₀ ≠ 1 := fun h ↦ by rw [h, hf1] at hr₀_root; norm_num at hr₀_root
  have hr₀ : r₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hr₀_icc.1 hr₀_ne0.symm, lt_of_le_of_ne hr₀_icc.2 hr₀_ne1⟩
  have ha : -1 < r₀ := by linarith [hr₀.1]
  refine ⟨r₀, hr₀, hr₀_root, fun a03 ↦ ⟨fun hc2 ↦ ?_, not_contDiff_three_S41_4 ha _ a03⟩⟩
  have ha02 := ((contDiff_two_S41_4_iff ha _ a03).mp hc2).1
  have h6 : 6 + r₀ ≠ 0 := by linarith [hr₀.1]
  rw [div_eq_div_iff (by norm_num) h6] at ha02
  have hdiff : 756 + 498 * r₀ + 66 * r₀ ^ 2 - 42 * r₀ ^ 3 - 9 * r₀ ^ 4 = 0 := by
    linear_combination ha02
  have hr3 : r₀ ^ 3 < 1 := by
    have hsq : r₀ ^ 2 < 1 := by nlinarith [hr₀.1, hr₀.2]
    nlinarith [hr₀.1, hr₀.2]
  have hr4 : r₀ ^ 4 < 1 := by nlinarith [hr₀.1, hr₀.2]
  linarith [hr₀.1]

/-- Complete $C^2$/$C^3$ classification for `S41_4` when `-1 < a01`: global $C^2(\mathbb{R})$
regularity holds on the explicit curve `(a02, a03)` of line 1005, while global $C^3(\mathbb{R})$
regularity never holds (correcting lines 1006–1007, Table 1 line 1058, and line 1069). -/
theorem S41_4_C2_not_C3_all {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    (ContDiff ℝ 2 (S41_4 a01 a02 a03) ↔
      a02 = -6 * (3 + a01) / (6 + a01) ∧ a03 = (-36 - 18 * a01 - 17 * a02) / 6) ∧
      ¬ ContDiff ℝ 3 (S41_4 a01 a02 a03) :=
  ⟨contDiff_two_S41_4_iff ha a02 a03, not_contDiff_three_S41_4 ha a02 a03⟩

/-! ### 6. Section 4.2 (Lines 1035–1037): `S41_5` Approximation Order $> 1$ -/

/-- Counterexample to lines 1035–1037: at `(a01, a02, a03) = (1, -5/2, -1)` (`a01 = 1 ≠ 0`),
`S41_5` still degenerates to Keys's cubic kernel `S3 (-5 / 2)` by common-factor cancellation and
attains approximation order `3` (and hence `2`). -/
theorem S41_5_order_three_nonzero_a01 :
    (1 : ℝ) > -1 ∧ (1 : ℝ) ≠ 0 ∧ S41_5 1 (-5 / 2) (-1) = S3 (-5 / 2) ∧
      HasApproxOrder (S41_5 1 (-5 / 2) (-1)) 3 ∧
      HasApproxOrder (S41_5 1 (-5 / 2) (-1)) 2 := by
  have h3 : HasApproxOrder (S41_5 1 (-5 / 2) (-1)) 3 :=
    (hasApproxOrder_three_S41_5_iff (by norm_num) (-5 / 2) (-1)).mpr ⟨rfl, by norm_num⟩
  have heq : S41_5 1 (-5 / 2) (-1) = S3 (-5 / 2) := by
    rw [show (-1 : ℝ) = -1 - (-5 / 2) + 1 * (-5 / 2) by norm_num]
    exact S41_5_eq_S3 (by norm_num) (-5 / 2)
  exact ⟨by norm_num, by norm_num, heq, h3, hasApproxOrder_mono (by norm_num) h3⟩

/-- Sharp repaired characterization along the entire line `-1 < a01`: for every `-1 < a01`,
choosing `(a02, a03) = (-5/2, 3/2 - 5 * a01 / 2)` degenerates `S41_5` to `S3 (-5 / 2)` with
approximation order `3`, and approximation orders `2` and `3` are characterized by
`hasApproxOrder_two_S41_5_iff` and `hasApproxOrder_three_S41_5_iff`. -/
theorem S41_5_order_three_line {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    S41_5 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2) = S3 (-5 / 2) ∧
      HasApproxOrder (S41_5 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2)) 3 ∧
      (HasApproxOrder (S41_5 a01 a02 a03) 2 ↔
        (a01 = 0 ∧ a03 = (-7 - 4 * a02) / 2) ∨
          (a02 = -5 / 2 ∧ a03 = 3 / 2 - 5 * a01 / 2)) := by
  have heq : S41_5 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2) = S3 (-5 / 2) := by
    rw [show (3 / 2 - 5 * a01 / 2 : ℝ) = -1 - (-5 / 2) + a01 * (-5 / 2) by ring]
    exact S41_5_eq_S3 ha (-5 / 2)
  exact ⟨heq, (hasApproxOrder_three_S41_5_iff ha (-5 / 2) _).mpr ⟨rfl, rfl⟩,
    hasApproxOrder_two_S41_5_iff ha a02 a03⟩

end

end Papers.arxiv_2511_17232
