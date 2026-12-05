module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselSextic.Integrals
public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import PaperLib.Analysis.SpecialFunctions.BesselCardinal.PlancherelSeries
import PaperLib.Analysis.SpecialFunctions.BesselCardinal.ZeroBounds
import PaperLib.Analysis.SpecialFunctions.BesselMcMahon
import PaperLib.Analysis.SpecialFunctions.BesselSextic.PointwiseBounds
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sextic Bessel Ratios, Quadrature Approximation, and Tail Bounds

This module defines the normalized sextic Bessel ratio $F(n_1, n_2, n_3)$ and the 1001-term
Grozev–Rahman cardinal quadrature approximation $\widetilde{\mathcal{I}}(k, m, n)$ to the
diagonal sextic integral $\mathcal{I}(k, m, n)$, and proves Lemma 8 of the source paper under
standard Lean axioms:

1. **Normalized sextic Bessel ratio `sexticF`**: definition
   $F(n_1, n_2, n_3) = \mathcal{I}(0, 0, 0) / \mathcal{I}(n_1, n_2, n_3)$, positivity,
   normalization $F(0, 0, 0) = 1$, sign and permutation symmetries, and anti-monotonicity in
   `Real.besselSexticDiag`.
2. **Cardinal quadrature approximation `sexticQuadApprox`**: finite sum over the first 1001
   nonnegative zeros $j_{1,0} = 0 < j_{1,1} < \cdots < j_{1,1000}$ of $J_1$, together with the
   exact tail representation $\mathcal{I}(k, m, n) - \widetilde{\mathcal{I}}(k, m, n) =$
   $\frac{2}{9} \sum_{s = 0}^{\infty} T(s + 1001)$.
3. **Lemma 8 (`sexticQuadApprox_gap_lt`)**: for all $k, m, n \in \mathbb{N}$ with
   $\max\{k, m, n\} \le 532$,
   $0 < \mathcal{I}(k, m, n) - \widetilde{\mathcal{I}}(k, m, n) < 10^{-2}$.
   The upper bound combines the WKB bound on $J_p^2$, $J_0(j_{1,r})^{-2} \le 4 j_{1,r}$,
   $r \pi \le j_{1,r}$, and a telescoping $\sum_{s \ge 0} \frac{1}{(s+1000)(s+1001)} = 10^{-3}$
   bound; strict positivity uses McMahon and Hankel asymptotics at indices $r = 3q$.

## Main declarations

- `Papers.arxiv_2510_20934.sexticF`, `Papers.arxiv_2510_20934.sexticF_def`,
  `Papers.arxiv_2510_20934.sexticF_zero`, `Papers.arxiv_2510_20934.sexticF_pos`,
  `Papers.arxiv_2510_20934.sexticF_le_sexticF_iff`,
  `Papers.arxiv_2510_20934.sexticF_lt_sexticF_iff`.
- `Papers.arxiv_2510_20934.sexticQuadApprox`, `Papers.arxiv_2510_20934.sexticQuadApprox_def`,
  `Papers.arxiv_2510_20934.besselSexticDiag_sub_sexticQuadApprox_eq_tsum`.
- `Papers.arxiv_2510_20934.sexticDiag_sub_sexticQuadApprox_gt_zero`,
  `Papers.arxiv_2510_20934.sexticDiag_sub_sexticQuadApprox_lt`,
  `Papers.arxiv_2510_20934.sexticQuadApprox_gap_lt`.

## Source correspondence

Formalizes `SFE.tex` (`arXiv:2510.20934v1`):
- Section 2 definition of $F(n_1, n_2, n_3)$: `sexticF`.
- `\label{Lema8}` (Lemma 8): `sexticQuadApprox`, `sexticDiag_sub_sexticQuadApprox_gt_zero`,
  `sexticDiag_sub_sexticQuadApprox_lt`, `sexticQuadApprox_gap_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

open Filter
open scoped Topology Real

/-! ### Normalized Sextic Bessel Ratio `sexticF` -/

/-- The normalized sextic Bessel ratio
`F(n₁, n₂, n₃) = besselSexticDiag 0 0 0 / besselSexticDiag n₁ n₂ n₃`. -/
noncomputable def sexticF (n₁ n₂ n₃ : ℤ) : ℝ :=
  Real.besselSexticDiag 0 0 0 / Real.besselSexticDiag n₁ n₂ n₃

/-- Unfolding formula for `sexticF`. -/
lemma sexticF_def (n₁ n₂ n₃ : ℤ) :
    sexticF n₁ n₂ n₃ = Real.besselSexticDiag 0 0 0 / Real.besselSexticDiag n₁ n₂ n₃ := by
  rfl

/-- Normalization `F(0, 0, 0) = 1`. -/
@[simp] theorem sexticF_zero : sexticF 0 0 0 = 1 := by
  rw [sexticF_def, div_self (Real.besselSexticDiag_pos 0 0 0).ne']

/-- Strict positivity of `sexticF` for all integer orders. -/
theorem sexticF_pos (n₁ n₂ n₃ : ℤ) : 0 < sexticF n₁ n₂ n₃ :=
  div_pos (Real.besselSexticDiag_pos 0 0 0) (Real.besselSexticDiag_pos n₁ n₂ n₃)

/-- Nonnegativity of `sexticF` for all integer orders. -/
theorem sexticF_nonneg (n₁ n₂ n₃ : ℤ) : 0 ≤ sexticF n₁ n₂ n₃ :=
  (sexticF_pos n₁ n₂ n₃).le

/-- Sign invariance of `sexticF` in its first order. -/
@[simp] theorem sexticF_neg_left (n₁ n₂ n₃ : ℤ) :
    sexticF (-n₁) n₂ n₃ = sexticF n₁ n₂ n₃ := by
  simp only [sexticF_def, Real.besselSexticDiag_neg_left]

/-- Sign invariance of `sexticF` in its middle order. -/
@[simp] theorem sexticF_neg_mid (n₁ n₂ n₃ : ℤ) :
    sexticF n₁ (-n₂) n₃ = sexticF n₁ n₂ n₃ := by
  simp only [sexticF_def, Real.besselSexticDiag_neg_mid]

/-- Sign invariance of `sexticF` in its third order. -/
@[simp] theorem sexticF_neg_right (n₁ n₂ n₃ : ℤ) :
    sexticF n₁ n₂ (-n₃) = sexticF n₁ n₂ n₃ := by
  simp only [sexticF_def, Real.besselSexticDiag_neg_right]

/-- Reduction of `sexticF` to nonnegative orders via `Int.natAbs`. -/
theorem sexticF_natAbs (n₁ n₂ n₃ : ℤ) :
    sexticF (n₁.natAbs : ℤ) (n₂.natAbs : ℤ) (n₃.natAbs : ℤ) = sexticF n₁ n₂ n₃ := by
  have h1 : ∀ a b c : ℤ, sexticF (a.natAbs : ℤ) b c = sexticF a b c := fun a b c ↦ by
    rcases Int.natAbs_eq a with h | h
    · rw [← h]
    · rw [← sexticF_neg_left (a.natAbs : ℤ), ← h]
  have h2 : ∀ a b c : ℤ, sexticF a (b.natAbs : ℤ) c = sexticF a b c := fun a b c ↦ by
    rcases Int.natAbs_eq b with h | h
    · rw [← h]
    · rw [← sexticF_neg_mid a (b.natAbs : ℤ), ← h]
  have h3 : ∀ a b c : ℤ, sexticF a b (c.natAbs : ℤ) = sexticF a b c := fun a b c ↦ by
    rcases Int.natAbs_eq c with h | h
    · rw [← h]
    · rw [← sexticF_neg_right a b (c.natAbs : ℤ), ← h]
  rw [h1, h2, h3]

/-- Commutativity of the first two orders of `sexticF`. -/
theorem sexticF_comm_left_mid (n₁ n₂ n₃ : ℤ) :
    sexticF n₁ n₂ n₃ = sexticF n₂ n₁ n₃ := by
  simp only [sexticF_def, Real.besselSexticDiag_comm_left_mid]

/-- Commutativity of the last two orders of `sexticF`. -/
theorem sexticF_comm_mid_right (n₁ n₂ n₃ : ℤ) :
    sexticF n₁ n₂ n₃ = sexticF n₁ n₃ n₂ := by
  simp only [sexticF_def, Real.besselSexticDiag_comm_mid_right]

/-- Commutativity of the first and third orders of `sexticF`. -/
theorem sexticF_comm_left_right (n₁ n₂ n₃ : ℤ) :
    sexticF n₁ n₂ n₃ = sexticF n₃ n₂ n₁ := by
  simp only [sexticF_def, Real.besselSexticDiag_comm_left_right]

/-- Anti-monotonicity equivalence for `sexticF` with respect to `Real.besselSexticDiag` (`≤`). -/
theorem sexticF_le_sexticF_iff {m₁ m₂ m₃ n₁ n₂ n₃ : ℤ} :
    sexticF m₁ m₂ m₃ ≤ sexticF n₁ n₂ n₃ ↔
      Real.besselSexticDiag n₁ n₂ n₃ ≤ Real.besselSexticDiag m₁ m₂ m₃ := by
  have h0 := Real.besselSexticDiag_pos 0 0 0
  have hm := Real.besselSexticDiag_pos m₁ m₂ m₃
  have hn := Real.besselSexticDiag_pos n₁ n₂ n₃
  simp only [sexticF_def, div_le_div_iff₀ hm hn]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Anti-monotonicity equivalence for `sexticF` with respect to `Real.besselSexticDiag` (`<`). -/
theorem sexticF_lt_sexticF_iff {m₁ m₂ m₃ n₁ n₂ n₃ : ℤ} :
    sexticF m₁ m₂ m₃ < sexticF n₁ n₂ n₃ ↔
      Real.besselSexticDiag n₁ n₂ n₃ < Real.besselSexticDiag m₁ m₂ m₃ := by
  have h0 := Real.besselSexticDiag_pos 0 0 0
  have hm := Real.besselSexticDiag_pos m₁ m₂ m₃
  have hn := Real.besselSexticDiag_pos n₁ n₂ n₃
  simp only [sexticF_def, div_lt_div_iff₀ hm hn]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Anti-monotonicity of `sexticF` with respect to `Real.besselSexticDiag` (`≤`). -/
theorem sexticF_le_sexticF_of_le {m₁ m₂ m₃ n₁ n₂ n₃ : ℤ}
    (h : Real.besselSexticDiag n₁ n₂ n₃ ≤ Real.besselSexticDiag m₁ m₂ m₃) :
    sexticF m₁ m₂ m₃ ≤ sexticF n₁ n₂ n₃ :=
  sexticF_le_sexticF_iff.mpr h

/-- Strict anti-monotonicity of `sexticF` with respect to `Real.besselSexticDiag` (`<`). -/
theorem sexticF_lt_sexticF_of_lt {m₁ m₂ m₃ n₁ n₂ n₃ : ℤ}
    (h : Real.besselSexticDiag n₁ n₂ n₃ < Real.besselSexticDiag m₁ m₂ m₃) :
    sexticF m₁ m₂ m₃ < sexticF n₁ n₂ n₃ :=
  sexticF_lt_sexticF_iff.mpr h

/-- Clearing the denominator in `sexticF`. -/
theorem sexticF_mul_besselSexticDiag (n₁ n₂ n₃ : ℤ) :
    sexticF n₁ n₂ n₃ * Real.besselSexticDiag n₁ n₂ n₃ = Real.besselSexticDiag 0 0 0 := by
  rw [sexticF_def, div_mul_cancel₀ _ (Real.besselSexticDiag_pos n₁ n₂ n₃).ne']

/-- Characterization of `c ≤ sexticF n₁ n₂ n₃` for positive `c`. -/
theorem le_sexticF_iff_diag_le {n₁ n₂ n₃ : ℤ} {c : ℝ} (hc : 0 < c) :
    c ≤ sexticF n₁ n₂ n₃ ↔
      Real.besselSexticDiag n₁ n₂ n₃ ≤ Real.besselSexticDiag 0 0 0 / c := by
  rw [sexticF_def, le_div_iff₀ (Real.besselSexticDiag_pos n₁ n₂ n₃),
    le_div_iff₀ hc, mul_comm]

/-- Characterization of `c < sexticF n₁ n₂ n₃` for positive `c`. -/
theorem lt_sexticF_iff_diag_lt {n₁ n₂ n₃ : ℤ} {c : ℝ} (hc : 0 < c) :
    c < sexticF n₁ n₂ n₃ ↔
      Real.besselSexticDiag n₁ n₂ n₃ < Real.besselSexticDiag 0 0 0 / c := by
  rw [sexticF_def, lt_div_iff₀ (Real.besselSexticDiag_pos n₁ n₂ n₃),
    lt_div_iff₀ hc, mul_comm]

/-- Characterization of `sexticF n₁ n₂ n₃ ≤ c` for positive `c`. -/
theorem sexticF_le_iff_le_diag {n₁ n₂ n₃ : ℤ} {c : ℝ} (hc : 0 < c) :
    sexticF n₁ n₂ n₃ ≤ c ↔
      Real.besselSexticDiag 0 0 0 / c ≤ Real.besselSexticDiag n₁ n₂ n₃ := by
  rw [sexticF_def, div_le_iff₀ (Real.besselSexticDiag_pos n₁ n₂ n₃),
    div_le_iff₀ hc, mul_comm]

/-- Characterization of `sexticF n₁ n₂ n₃ < c` for positive `c`. -/
theorem sexticF_lt_iff_lt_diag {n₁ n₂ n₃ : ℤ} {c : ℝ} (hc : 0 < c) :
    sexticF n₁ n₂ n₃ < c ↔
      Real.besselSexticDiag 0 0 0 / c < Real.besselSexticDiag n₁ n₂ n₃ := by
  rw [sexticF_def, div_lt_iff₀ (Real.besselSexticDiag_pos n₁ n₂ n₃),
    div_lt_iff₀ hc, mul_comm]

/-! ### Cardinal Quadrature Approximation `sexticQuadApprox` and Tail Identity -/

/-- The 1001-term Grozev–Rahman cardinal quadrature approximation `\widetilde{I}(k, m, n)`
to `Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ)`, summed over the nonnegative zeros
`j_{1, r}` of `J₁` for `0 ≤ r ≤ 1000`. -/
@[irreducible] noncomputable def sexticQuadApprox (k m n : ℕ) : ℝ :=
  (2 / 9 : ℝ) * ∑ r ∈ Finset.range 1001,
    Real.besselJ (k : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
      Real.besselJ (m : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
      Real.besselJ (n : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 /
      Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2

/-- Unfolding formula for `sexticQuadApprox`. -/
lemma sexticQuadApprox_def (k m n : ℕ) :
    sexticQuadApprox k m n =
      (2 / 9 : ℝ) * ∑ r ∈ Finset.range 1001,
        Real.besselJ (k : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
          Real.besselJ (m : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
          Real.besselJ (n : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 /
          Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 := by
  unfold sexticQuadApprox
  rfl

/-- Nonnegativity of `sexticQuadApprox`. -/
theorem sexticQuadApprox_nonneg (k m n : ℕ) : 0 ≤ sexticQuadApprox k m n := by
  rw [sexticQuadApprox_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Commutativity of the first two orders of `sexticQuadApprox`. -/
theorem sexticQuadApprox_comm_left_mid (k m n : ℕ) :
    sexticQuadApprox k m n = sexticQuadApprox m k n := by
  simp only [sexticQuadApprox_def]; congr 2; ext r; ring

/-- Commutativity of the last two orders of `sexticQuadApprox`. -/
theorem sexticQuadApprox_comm_mid_right (k m n : ℕ) :
    sexticQuadApprox k m n = sexticQuadApprox k n m := by
  simp only [sexticQuadApprox_def]; congr 2; ext r; ring

/-- Commutativity of the first and third orders of `sexticQuadApprox`. -/
theorem sexticQuadApprox_comm_left_right (k m n : ℕ) :
    sexticQuadApprox k m n = sexticQuadApprox n m k := by
  simp only [sexticQuadApprox_def]; congr 2; ext r; ring

private noncomputable def quadTerm (k m n r : ℕ) : ℝ :=
  Real.besselJ (k : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
    Real.besselJ (m : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
    Real.besselJ (n : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 /
    Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2

private lemma quadTerm_nonneg (k m n r : ℕ) : 0 ≤ quadTerm k m n r := by
  dsimp [quadTerm]; positivity

private lemma quadTerm_pos {k m n r : ℕ}
    (hk : Real.besselJ (k : ℝ) (Real.besselJNatZero 1 r / 3) ≠ 0)
    (hm : Real.besselJ (m : ℝ) (Real.besselJNatZero 1 r / 3) ≠ 0)
    (hn : Real.besselJ (n : ℝ) (Real.besselJNatZero 1 r / 3) ≠ 0) :
    0 < quadTerm k m n r := by
  have hj0 : Real.besselJ 0 (Real.besselJNatZero 1 r) ≠ 0 :=
    Real.besselJ_zero_besselJNatZero_one_ne_zero r
  exact div_pos
    (mul_pos (mul_pos (sq_pos_of_ne_zero hk) (sq_pos_of_ne_zero hm)) (sq_pos_of_ne_zero hn))
    (sq_pos_of_ne_zero hj0)

/-- Cardinal series representation of `Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ)` for
nonnegative integer orders. -/
theorem besselSexticDiag_natCast_eq_tsum (k m n : ℕ) :
    Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) =
      (2 / 9 : ℝ) * ∑' r : ℕ,
        Real.besselJ (k : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
          Real.besselJ (m : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
          Real.besselJ (n : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 /
          Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 := by
  rw [Real.besselSexticDiag_def]
  simp only [Int.cast_natCast]
  exact Real.integral_Ioi_besselJ_sextic_eq_tsum_besselJNatZero_one k m n

/-- Exact tail representation of the quadrature error
`Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) - sexticQuadApprox k m n`. -/
theorem besselSexticDiag_sub_sexticQuadApprox_eq_tsum (k m n : ℕ) :
    Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) - sexticQuadApprox k m n =
      (2 / 9 : ℝ) * ∑' s : ℕ,
        Real.besselJ (k : ℝ) (Real.besselJNatZero 1 (s + 1001) / 3) ^ 2 *
          Real.besselJ (m : ℝ) (Real.besselJNatZero 1 (s + 1001) / 3) ^ 2 *
          Real.besselJ (n : ℝ) (Real.besselJNatZero 1 (s + 1001) / 3) ^ 2 /
          Real.besselJ 0 (Real.besselJNatZero 1 (s + 1001)) ^ 2 := by
  rw [besselSexticDiag_natCast_eq_tsum, sexticQuadApprox_def]
  have hsum : Summable (quadTerm k m n) := Real.summable_besselJ_sextic_besselJNatZero_one k m n
  have hsplit := (Summable.sum_add_tsum_nat_add 1001 hsum).symm
  change (2 / 9 : ℝ) * ∑' r : ℕ, quadTerm k m n r -
      (2 / 9 : ℝ) * ∑ r ∈ Finset.range 1001, quadTerm k m n r =
    (2 / 9 : ℝ) * ∑' s : ℕ, quadTerm k m n (s + 1001)
  rw [hsplit]; ring

/-! ### Upper Bound on the Quadrature Tail (Lemma 8, Upper Half) -/

private lemma two_ninths_mul_quadTerm_le {k m n : ℕ} (hk : k ≤ 532) (hm : m ≤ 532)
    (hn : n ≤ 532) {r : ℕ} (hr : 1001 ≤ r) :
    (2 / 9 : ℝ) * quadTerm k m n r ≤ 1 / (r : ℝ) ^ 2 := by
  set j : ℝ := Real.besselJNatZero 1 r
  set t : ℝ := j / 3
  have hr1 : 1 ≤ r := by omega
  have hr_ge : (1001 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hj_ge : (r : ℝ) * π ≤ j := Real.pi_mul_le_besselJNatZero_one r
  have hj_ge_const : (1001 : ℝ) * 3.1415 < j := by nlinarith [Real.pi_gt_d4]
  have hj_pos : 0 < j := by linarith
  have ht_ge : (1001 : ℝ) * 3.1415 / 3 < t := by dsimp [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hbessel_sq_bound (p : ℕ) (hp : p ≤ 532) :
      Real.besselJ (p : ℝ) t ^ 2 ≤ 6 / ((86 / 100 : ℝ) * π * j) := by
    have hp_le : (p : ℝ) ≤ 532 := by exact_mod_cast hp
    have hpt : (p : ℝ) < t := by linarith
    have h532 : (532 : ℝ) ^ 2 ≤ (26 / 100 : ℝ) * ((1001 : ℝ) * 3.1415 / 3) ^ 2 := by norm_num
    have ht_sq : ((1001 : ℝ) * 3.1415 / 3) ^ 2 < t ^ 2 := by nlinarith
    have hp_sq : (p : ℝ) ^ 2 ≤ (532 : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) p]
    have hsub : ((86 / 100 : ℝ) * t) ^ 2 ≤ t ^ 2 - (p : ℝ) ^ 2 := by nlinarith
    have hsqrt : (86 / 100 : ℝ) * t ≤ √(t ^ 2 - (p : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (86 / 100 : ℝ) * t)]
      exact Real.sqrt_le_sqrt hsub
    have h1 := Real.besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub_all p ht_pos hpt
    have hden_pos : 0 < π * ((86 / 100 : ℝ) * t) := mul_pos Real.pi_pos (by positivity)
    have h2 : 2 / (π * √(t ^ 2 - (p : ℝ) ^ 2)) ≤ 2 / (π * ((86 / 100 : ℝ) * t)) :=
      div_le_div_of_nonneg_left zero_le_two hden_pos
        (mul_le_mul_of_nonneg_left hsqrt Real.pi_pos.le)
    refine h1.trans (h2.trans_eq ?_)
    dsimp [t]; field_simp [Real.pi_ne_zero, hj_pos.ne']; ring
  have hk_bd := hbessel_sq_bound k hk
  have hm_bd := hbessel_sq_bound m hm
  have hn_bd := hbessel_sq_bound n hn
  have hinv : 1 / Real.besselJ 0 j ^ 2 ≤ 4 * j :=
    Real.inv_besselJ_zero_sq_besselJNatZero_one_le hr1
  have hprod3 :
      Real.besselJ (k : ℝ) t ^ 2 * Real.besselJ (m : ℝ) t ^ 2 * Real.besselJ (n : ℝ) t ^ 2 ≤
        (6 / ((86 / 100 : ℝ) * π * j)) ^ 3 := by
    have hkm :
        Real.besselJ (k : ℝ) t ^ 2 * Real.besselJ (m : ℝ) t ^ 2 ≤
          (6 / ((86 / 100 : ℝ) * π * j)) * (6 / ((86 / 100 : ℝ) * π * j)) :=
      mul_le_mul hk_bd hm_bd (sq_nonneg _) (by positivity)
    have hkmn := mul_le_mul hkm hn_bd (sq_nonneg _) (by positivity)
    exact hkmn.trans_eq (by ring)
  have hterm :
      quadTerm k m n r ≤ (6 / ((86 / 100 : ℝ) * π * j)) ^ 3 * (4 * j) := by
    dsimp [quadTerm]
    change Real.besselJ (k : ℝ) t ^ 2 * Real.besselJ (m : ℝ) t ^ 2 *
        Real.besselJ (n : ℝ) t ^ 2 / Real.besselJ 0 j ^ 2 ≤ _
    rw [div_eq_mul_one_div]
    exact mul_le_mul hprod3 hinv (by positivity) (by positivity)
  have hscaled :
      (2 / 9 : ℝ) * quadTerm k m n r ≤
        192 / ((86 / 100 : ℝ) ^ 3 * π ^ 3 * j ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hterm (by norm_num : (0 : ℝ) ≤ 2 / 9)
    refine hmul.trans_eq ?_
    field_simp [Real.pi_ne_zero, hj_pos.ne']; ring
  have hj_sq : ((r : ℝ) * π) ^ 2 ≤ j ^ 2 := pow_le_pow_left₀ (by positivity) hj_ge 2
  have hstep_r :
      192 / ((86 / 100 : ℝ) ^ 3 * π ^ 3 * j ^ 2) ≤
        192 / ((86 / 100 : ℝ) ^ 3 * π ^ 5 * (r : ℝ) ^ 2) := by
    have hden_pos : 0 < (86 / 100 : ℝ) ^ 3 * π ^ 5 * (r : ℝ) ^ 2 := by positivity
    refine div_le_div_of_nonneg_left (by norm_num) hden_pos ?_
    have heq : (86 / 100 : ℝ) ^ 3 * π ^ 5 * (r : ℝ) ^ 2 =
        (86 / 100 : ℝ) ^ 3 * π ^ 3 * ((r : ℝ) * π) ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hj_sq (by positivity)
  have hpi5 : (3.1415 : ℝ) ^ 5 < π ^ 5 :=
    pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by norm_num)
  have hconst_num : (192 : ℝ) < (86 / 100 : ℝ) ^ 3 * (3.1415 : ℝ) ^ 5 := by norm_num
  have hconst : (192 : ℝ) ≤ (86 / 100 : ℝ) ^ 3 * π ^ 5 := by nlinarith
  have hfinal :
      192 / ((86 / 100 : ℝ) ^ 3 * π ^ 5 * (r : ℝ) ^ 2) ≤ 1 / (r : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hr_pos]
  exact hscaled.trans (hstep_r.trans hfinal)

private lemma hasSum_tele_offset :
    HasSum (fun s : ℕ ↦ 1 / ((s : ℝ) + 1000) - 1 / ((s : ℝ) + 1001)) (1 / 1000 : ℝ) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ (1 / 1000 : ℝ)).mpr ?_
  · intro s
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  · have hsum_eq : ∀ N : ℕ,
        ∑ s ∈ Finset.range N, (1 / ((s : ℝ) + 1000) - 1 / ((s : ℝ) + 1001)) =
          1 / 1000 - 1 / ((N : ℝ) + 1000) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    simp_rw [hsum_eq]
    have htend : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1000)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub htend

/-- Upper half of Lemma 8: for all `k, m, n ≤ 532`,
`Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) - sexticQuadApprox k m n < 1 / 100`. -/
theorem sexticDiag_sub_sexticQuadApprox_lt {k m n : ℕ} (hk : k ≤ 532) (hm : m ≤ 532)
    (hn : n ≤ 532) :
    Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) - sexticQuadApprox k m n < (1 / 100 : ℝ) := by
  rw [besselSexticDiag_sub_sexticQuadApprox_eq_tsum]
  have hsum : Summable (quadTerm k m n) := Real.summable_besselJ_sextic_besselJNatZero_one k m n
  have htail_sum : Summable (fun s : ℕ ↦ (2 / 9 : ℝ) * quadTerm k m n (s + 1001)) :=
    ((summable_nat_add_iff 1001).mpr hsum).mul_left (2 / 9 : ℝ)
  have htele := hasSum_tele_offset
  have hle : ∀ s : ℕ,
      (2 / 9 : ℝ) * quadTerm k m n (s + 1001) ≤
        1 / ((s : ℝ) + 1000) - 1 / ((s : ℝ) + 1001) := by
    intro s
    have h1 := two_ninths_mul_quadTerm_le hk hm hn (by omega : 1001 ≤ s + 1001)
    have hcast : ((s + 1001 : ℕ) : ℝ) = (s : ℝ) + 1001 := by push_cast; ring
    rw [hcast] at h1
    have h2 : 1 / ((s : ℝ) + 1001) ^ 2 ≤ 1 / ((s : ℝ) + 1000) - 1 / ((s : ℝ) + 1001) := by
      have heq : 1 / ((s : ℝ) + 1000) - 1 / ((s : ℝ) + 1001) =
          1 / (((s : ℝ) + 1000) * ((s : ℝ) + 1001)) := by
        field_simp; ring
      rw [heq]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
    exact h1.trans h2
  change (2 / 9 : ℝ) * ∑' s : ℕ, quadTerm k m n (s + 1001) < 1 / 100
  rw [← tsum_mul_left]
  have htsum_le := htail_sum.tsum_le_tsum hle htele.summable
  rw [htele.tsum_eq] at htsum_le
  linarith

/-! ### Strict Positivity of the Quadrature Tail (Lemma 8, Lower Half) -/

private lemma abs_cos_add_nat_mul_pi (θ : ℝ) (k : ℕ) :
    |Real.cos (θ + (k : ℝ) * π)| = |Real.cos θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, abs_neg, ih]

private lemma abs_cos_sub_nat_mul_pi (θ : ℝ) (k : ℕ) :
    |Real.cos (θ - (k : ℝ) * π)| = |Real.cos θ| := by
  have h := abs_cos_add_nat_mul_pi (θ - (k : ℝ) * π) k
  simpa [sub_add_cancel] using h.symm

private lemma half_le_abs_cos_nat_mul_pi_div_two_add_pi_div_six (p : ℕ) :
    (1 / 2 : ℝ) ≤ |Real.cos ((p : ℝ) * π / 2 + π / 6)| := by
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have harg : ((k + k : ℕ) : ℝ) * π / 2 + π / 6 = π / 6 + (k : ℝ) * π := by
      push_cast; ring
    rw [harg, abs_cos_add_nat_mul_pi, Real.cos_pi_div_six]
    have hsqrt3 : (1 : ℝ) ≤ √3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [abs_of_nonneg (by positivity)]
    linarith
  · have harg : ((2 * k + 1 : ℕ) : ℝ) * π / 2 + π / 6 = (π / 2 + π / 6) + (k : ℝ) * π := by
      push_cast; ring
    rw [harg, abs_cos_add_nat_mul_pi, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_pi_div_six]
    norm_num

private lemma eventually_besselJ_three_mul_ne_zero (p : ℕ) :
    ∀ᶠ q : ℕ in atTop,
      Real.besselJ (p : ℝ) (Real.besselJNatZero 1 (3 * q) / 3) ≠ 0 := by
  let x : ℕ → ℝ := fun q ↦ Real.besselJNatZero 1 (3 * q) / 3
  have hx_ge : ∀ q : ℕ, (q : ℝ) * π ≤ x q := fun q ↦ by
    have h := Real.pi_mul_le_besselJNatZero_one (3 * q)
    dsimp [x]; push_cast at h; linarith
  have hx_atTop : Tendsto x atTop atTop :=
    tendsto_atTop_mono hx_ge (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
  have hx_ge_one : ∀ᶠ q : ℕ in atTop, 1 ≤ x q :=
    hx_atTop.eventually (eventually_ge_atTop 1)
  have h3q_atTop : Tendsto (fun q : ℕ ↦ 3 * q) atTop atTop :=
    tendsto_atTop_mono (fun q : ℕ ↦ (by omega : q ≤ 3 * q)) tendsto_id
  have hmc_raw := (Real.tendsto_besselJNatZero_sub_besselMcMahonApprox_atTop 1).comp h3q_atTop
  have hmc_eq : ∀ q : ℕ,
      (Real.besselJNatZero 1 (3 * q) - Real.besselMcMahonApprox 1 (3 * q)) / 3 =
        x q - ((q : ℝ) * π + π / 12) := fun q ↦ by
    dsimp [x]; rw [Real.besselMcMahonApprox_def]; push_cast; ring
  have hx_diff : Tendsto (fun q : ℕ ↦ x q - ((q : ℝ) * π + π / 12)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun q : ℕ ↦
        (Real.besselJNatZero 1 (3 * q) - Real.besselMcMahonApprox 1 (3 * q)) / 3) atTop (𝓝 0) := by
      simpa using hmc_raw.div_const 3
    exact hdiv.congr (fun q ↦ hmc_eq q)
  have hcos_lim : Tendsto (fun q : ℕ ↦ |Real.cos (Real.hankelPhase (p : ℝ) (x q))|) atTop
      (𝓝 |Real.cos ((p : ℝ) * π / 2 + π / 6)|) := by
    have harg_eq : ∀ q : ℕ,
        |Real.cos (Real.hankelPhase (p : ℝ) (x q))| =
          |Real.cos ((x q - ((q : ℝ) * π + π / 12)) - ((p : ℝ) * π / 2 + π / 6))| := fun q ↦ by
      rw [← abs_cos_sub_nat_mul_pi (Real.hankelPhase (p : ℝ) (x q)) q, Real.hankelPhase_def]
      ring_nf
    simp_rw [harg_eq]
    have hcont : Continuous (fun y : ℝ ↦ |Real.cos y|) := Real.continuous_cos.abs
    have hlim : |Real.cos (0 - ((p : ℝ) * π / 2 + π / 6))| =
        |Real.cos ((p : ℝ) * π / 2 + π / 6)| := by
      rw [zero_sub, Real.cos_neg]
    rw [← hlim]
    exact hcont.continuousAt.tendsto.comp (hx_diff.sub_const ((p : ℝ) * π / 2 + π / 6))
  obtain ⟨C, hC, hbd⟩ :=
    Real.exists_abs_besselJ_sub_hankelCosApprox_le (ν := (p : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) p]) 1
  let D : ℕ → ℝ := fun q ↦
    √(π * x q / 2) * Real.besselJ (p : ℝ) (x q) -
      Real.cos (Real.hankelPhase (p : ℝ) (x q))
  have hD_bound : ∀ᶠ q : ℕ in atTop,
      |D q| ≤ √(π / 2) * C * (x q) ^ (-2 : ℝ) + |Real.hankelCoeff (p : ℝ) 1| * (x q)⁻¹ := by
    filter_upwards [hx_ge_one] with q hxq
    have hxq0 : 0 < x q := by linarith
    have heven : Real.hankelEvenPoly (p : ℝ) 1 (x q) = 1 := by
      rw [Real.hankelEvenPoly_succ, Real.hankelEvenPoly_zero, Real.hankelCoeff_zero]; simp
    have hodd : Real.hankelOddPoly (p : ℝ) 1 (x q) = Real.hankelCoeff (p : ℝ) 1 * (x q)⁻¹ := by
      rw [Real.hankelOddPoly_succ, Real.hankelOddPoly_zero]; simp
    have hscale_mul : √(π * x q / 2) * √(2 / (π * x q)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : (π * x q / 2) * (2 / (π * x q)) = 1 := by
        field_simp [Real.pi_ne_zero, hxq0.ne']
      rw [heq, Real.sqrt_one]
    have happrox :
        √(π * x q / 2) * Real.hankelCosApprox (p : ℝ) 1 (x q) =
          Real.cos (Real.hankelPhase (p : ℝ) (x q)) -
            Real.sin (Real.hankelPhase (p : ℝ) (x q)) *
              (Real.hankelCoeff (p : ℝ) 1 * (x q)⁻¹) := by
      rw [Real.hankelCosApprox_def, heven, hodd, mul_one, ← mul_assoc, hscale_mul, one_mul]
    have hD_eq :
        D q =
          √(π * x q / 2) *
              (Real.besselJ (p : ℝ) (x q) - Real.hankelCosApprox (p : ℝ) 1 (x q)) -
            Real.sin (Real.hankelPhase (p : ℝ) (x q)) *
              (Real.hankelCoeff (p : ℝ) 1 * (x q)⁻¹) := by
      dsimp [D]; rw [mul_sub, happrox]; ring
    have h1 :
        |√(π * x q / 2) *
            (Real.besselJ (p : ℝ) (x q) - Real.hankelCosApprox (p : ℝ) 1 (x q))| ≤
          √(π / 2) * C * (x q) ^ (-2 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1a := mul_le_mul_of_nonneg_left (hbd (x q) hxq) (Real.sqrt_nonneg (π * x q / 2))
      refine h1a.trans_eq ?_
      have hsqrt_x : √(π * x q / 2) = √(π / 2) * (x q) ^ ((1 : ℝ) / 2) := by
        rw [show π * x q / 2 = (π / 2) * x q by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow (x q)]
      rw [hsqrt_x]
      calc √(π / 2) * (x q) ^ ((1 : ℝ) / 2) * (C * (x q) ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)))
          = √(π / 2) * C * ((x q) ^ ((1 : ℝ) / 2) * (x q) ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) := by
            ring
        _ = √(π / 2) * C * (x q) ^ (-2 : ℝ) := by
            rw [← Real.rpow_add hxq0]; congr 2; norm_num
    have h2 :
        |Real.sin (Real.hankelPhase (p : ℝ) (x q)) *
            (Real.hankelCoeff (p : ℝ) 1 * (x q)⁻¹)| ≤
          |Real.hankelCoeff (p : ℝ) 1| * (x q)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hxq0.le)]
      have hsin := Real.abs_sin_le_one (Real.hankelPhase (p : ℝ) (x q))
      have hnonneg : 0 ≤ |Real.hankelCoeff (p : ℝ) 1| * (x q)⁻¹ := by positivity
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hsin hnonneg
    rw [hD_eq]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hinv_tend : Tendsto (fun q : ℕ ↦ (x q)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hx_atTop
  have hrpow_tend : Tendsto (fun q : ℕ ↦ (x q) ^ (-2 : ℝ)) atTop (𝓝 0) := by
    have hrpow_eq : ∀ᶠ q : ℕ in atTop, ((x q)⁻¹) ^ 2 = (x q) ^ (-2 : ℝ) := by
      filter_upwards [hx_ge_one] with q hxq
      have hxq0 : 0 < x q := by linarith
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxq0.le,
        Real.rpow_natCast, inv_pow]
    have hsq : Tendsto (fun q : ℕ ↦ ((x q)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using hinv_tend.pow 2
    exact hsq.congr' hrpow_eq
  have hrhs_tend :
      Tendsto (fun q : ℕ ↦ √(π / 2) * C * (x q) ^ (-2 : ℝ) +
          |Real.hankelCoeff (p : ℝ) 1| * (x q)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hrpow_tend.const_mul (√(π / 2) * C)).add
      (hinv_tend.const_mul |Real.hankelCoeff (p : ℝ) 1|)
  have hD_abs_tend : Tendsto (fun q : ℕ ↦ |D q|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hD_bound
  have hdiff_tend :
      Tendsto (fun q : ℕ ↦ |Real.cos (Real.hankelPhase (p : ℝ) (x q))| - |D q|) atTop
        (𝓝 |Real.cos ((p : ℝ) * π / 2 + π / 6)|) := by
    simpa only [sub_zero] using hcos_lim.sub hD_abs_tend
  have hpos_lim : 0 < |Real.cos ((p : ℝ) * π / 2 + π / 6)| :=
    lt_of_lt_of_le (by norm_num) (half_le_abs_cos_nat_mul_pi_div_two_add_pi_div_six p)
  filter_upwards [hdiff_tend.eventually (lt_mem_nhds hpos_lim)] with q hq
  have htri : |Real.cos (Real.hankelPhase (p : ℝ) (x q))| - |D q| ≤
      |√(π * x q / 2) * Real.besselJ (p : ℝ) (x q)| := by
    have hcos_eq : Real.cos (Real.hankelPhase (p : ℝ) (x q)) =
        √(π * x q / 2) * Real.besselJ (p : ℝ) (x q) - D q := by
      dsimp [D]; ring
    have hcos_le : |Real.cos (Real.hankelPhase (p : ℝ) (x q))| ≤
        |√(π * x q / 2) * Real.besselJ (p : ℝ) (x q)| + |D q| := by
      rw [hcos_eq]
      exact abs_sub _ _
    linarith
  have hprod_ne : √(π * x q / 2) * Real.besselJ (p : ℝ) (x q) ≠ 0 :=
    abs_pos.mp (hq.trans_le htri)
  exact right_ne_zero_of_mul hprod_ne

/-- Lower half of Lemma 8: the quadrature tail is strictly positive for all `k, m, n : ℕ`. -/
theorem sexticDiag_sub_sexticQuadApprox_gt_zero (k m n : ℕ) :
    0 < Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) - sexticQuadApprox k m n := by
  rw [besselSexticDiag_sub_sexticQuadApprox_eq_tsum]
  change 0 < (2 / 9 : ℝ) * ∑' s : ℕ, quadTerm k m n (s + 1001)
  have hsum : Summable (fun s : ℕ ↦ quadTerm k m n (s + 1001)) :=
    (summable_nat_add_iff 1001).mpr (Real.summable_besselJ_sextic_besselJNatZero_one k m n)
  have hev : ∀ᶠ q : ℕ in atTop,
      334 ≤ q ∧
        Real.besselJ (k : ℝ) (Real.besselJNatZero 1 (3 * q) / 3) ≠ 0 ∧
        Real.besselJ (m : ℝ) (Real.besselJNatZero 1 (3 * q) / 3) ≠ 0 ∧
        Real.besselJ (n : ℝ) (Real.besselJNatZero 1 (3 * q) / 3) ≠ 0 :=
    (eventually_ge_atTop 334).and
      ((eventually_besselJ_three_mul_ne_zero k).and
        ((eventually_besselJ_three_mul_ne_zero m).and
          (eventually_besselJ_three_mul_ne_zero n)))
  obtain ⟨q, hq, hjk, hjm, hjn⟩ := hev.exists
  let s₀ : ℕ := 3 * q - 1001
  have hs₀ : s₀ + 1001 = 3 * q := by omega
  have hpos_term : 0 < quadTerm k m n (s₀ + 1001) := by
    rw [hs₀]
    exact quadTerm_pos hjk hjm hjn
  have hle_tsum : quadTerm k m n (s₀ + 1001) ≤ ∑' s : ℕ, quadTerm k m n (s + 1001) :=
    hsum.le_tsum s₀ (fun s _ ↦ quadTerm_nonneg k m n (s + 1001))
  exact mul_pos (by norm_num) (hpos_term.trans_le hle_tsum)

/-- **Lemma 8**: for all `k, m, n : ℕ` with `max k (max m n) ≤ 532`,
`0 < Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) - sexticQuadApprox k m n < 10⁻²`. -/
theorem sexticQuadApprox_gap_lt {k m n : ℕ} (hmax : max k (max m n) ≤ 532) :
    0 < Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) - sexticQuadApprox k m n ∧
      Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) - sexticQuadApprox k m n < (1 / 100 : ℝ) :=
  ⟨sexticDiag_sub_sexticQuadApprox_gt_zero k m n,
    sexticDiag_sub_sexticQuadApprox_lt (le_trans (le_max_left _ _) hmax)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hmax))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hmax))⟩

/-- Lower bound on `Real.besselSexticDiag` by its 1001-term quadrature approximation. -/
theorem sexticQuadApprox_lt_besselSexticDiag (k m n : ℕ) :
    sexticQuadApprox k m n < Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) :=
  sub_pos.mp (sexticDiag_sub_sexticQuadApprox_gt_zero k m n)

/-- Upper bound on `Real.besselSexticDiag` by its 1001-term quadrature approximation plus `10⁻²`
when `k, m, n ≤ 532`. -/
theorem besselSexticDiag_lt_sexticQuadApprox_add {k m n : ℕ} (hk : k ≤ 532) (hm : m ≤ 532)
    (hn : n ≤ 532) :
    Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) < sexticQuadApprox k m n + (1 / 100 : ℝ) :=
  sub_lt_iff_lt_add'.mp (sexticDiag_sub_sexticQuadApprox_lt hk hm hn)

end Papers.arxiv_2510_20934
