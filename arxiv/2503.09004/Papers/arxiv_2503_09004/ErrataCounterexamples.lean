module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09004.EllipticEval
public import Papers.arxiv_2503_09004.PicardFuchs
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Explicit Counterexamples Documenting Source Statement Discrepancies

This module formalizes explicit counterexamples, strictly under all standing assumptions of
Jihua Yang and Qipeng Zhang (`arXiv:2503.09004`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), documenting statement discrepancies in the source
manuscript:

1. **Generating integrals `I_{1, 1}` and `I_{3, 1}`**: `paperI11 h = -periodIntegral 1 1 h < 0`
   for all `h > 0` (`counterexample_paperI11` at `h = 1`), and
   `paperI31 (9 / 64) ≠ periodIntegral 3 1 (9 / 64)` (`counterexample_paperI31`).
2. **Elliptic-integral zero bound**: counterexamples on `(-1, 1)` for `(n, m) = (0, 0)` with two
   distinct zeros (`counterexample_prop31_symm`), and on `(0, 1)` for `(n, m) = (1, 1)` with four
   strict sign changes and four distinct zeros (`counterexample_prop31_one_one`).
3. **Higher-order derivative formula (Lemma 3.1)**: `z = 0` logarithmic singularity on `(-1, 1)`
   for `(P, Q) = (1, 1)` (`counterexample_lemma31_singularity`), failure of the unbalanced
   `m + 4l` / `n + 4l` degree bound (`counterexample_lemma31_unbalanced`), and failure of exact
   degree equality under balanced nonzero polynomials `(1 - X^4, 1)`
   (`counterexample_lemma31_exact_degree`).
4. **Explicit `n = 1, 2, 3` coefficient tuples**: the printed tuples do not produce the claimed
   zeros at `u = 1 / √5`, `u = 1 / 2`, or `u = 1 / 3` (`counterexample_sec32_n1`,
   `counterexample_sec32_n2`, `counterexample_sec32_n3`); in fact `I(h) > 0` for all `h > 0` in
   the `n = 1` tuple and `I(h) < 0` for all `h > 0` in the `n = 2` tuple.

## Main declarations

* `KOfZ_eq_two_step_landen`, `EOfZ_eq_two_step_landen`
* `paperI11`, `paperI11_eq_neg_periodIntegral`, `paperI11_neg_of_pos`, `counterexample_paperI11`
* `paperI31`, `counterexample_paperI31`
* `c₀`, `Φ₀`, `counterexample_prop31_symm`
* `φ₁`, `ψ₁`, `Φ₁`, `counterexample_prop31_one_one`
* `counterexample_lemma31_singularity`, `counterexample_lemma31_unbalanced`,
  `counterexample_lemma31_exact_degree`
* `a_paper1`, `counterexample_sec32_n1`, `a_paper2`, `counterexample_sec32_n2`, `a_paper3`,
  `counterexample_sec32_n3`

## Source correspondence

* `main.tex`: Lemma 2.4 (`L220-226`), Proposition 3.1 (`L309-312`),
  Lemma 3.1 (`L349-353`), and Section 3.2 (`L389-428`).

## Formalization Notes

* **`main.tex:222`, Lemma 2.4 (`I_{1,1}`)**: sign discrepancy in the printed formula (`paperI11`),
  which equals `-periodIntegral 1 1 h < 0` for every `h > 0`.
* **`main.tex:223, 242, 246`, Lemma 2.4 (`I_{3,1}`)**: sign and missing `b` factor statement
  discrepancy in `paperI31`, refuted at `h = 9 / 64` (`u = 1 / 2`).
* **`main.tex:309-312`, Proposition 3.1**: the claimed `n + m + 1` zero bound on `(-1, 1)` fails
  both by parity at `(n, m) = (0, 0)` on `(-1, 1)` (2 zeros) and on `(0, 1)` at `(n, m) = (1, 1)`
  (4 zeros).
* **`main.tex:349-353`, Lemma 3.1**: overlooks the logarithmic singularity of `K(√(1 - z⁴))` at
  `z = 0 ∈ (-1, 1)`, prints `u^l (1 - u^4)^l` for `z^l (1 - z^4)^l`, and states exact degrees
  `m + 4l` and `n + 4l` without degree-balance hypotheses.
* **`main.tex:393-396, 412, 425`, Section 3.2**: statement discrepancies in the printed coefficient
  tuples for `n = 1, 2, 3`, arising from propagated sign/coefficient errors in `I_{1,1}` and
  `I_{3,1}`: the `n = 1` tuple is strictly positive for all `h > 0`, the `n = 2` tuple is strictly
  negative for all `h > 0`, and the `n = 3` tuple is strictly negative at `h = 4 / 9`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Polynomial Real Set TauCeti.Real
open scoped Topology

namespace Papers.arxiv_2503_09004

/-! ### 1. Parity and Landen Reduction Helpers -/

section LandenHelpers

/-- Evenness of `KOfZ` on `ℝ`. -/
lemma KOfZ_neg (z : ℝ) : KOfZ (-z) = KOfZ z := by
  rw [KOfZ_def, KOfZ_def]; ring_nf

/-- Evenness of `EOfZ` on `ℝ`. -/
lemma EOfZ_neg (z : ℝ) : EOfZ (-z) = EOfZ z := by
  rw [EOfZ_def, EOfZ_def]; ring_nf

/-- Exact one-step Landen identity for any linear combination `A * K(r) + B * E(r)` with
`r² < 1`, expressed in `s = √(1 - r²)` and `r' = (1 - s) / (1 + s)`. -/
private lemma linear_comb_landen_step {r : ℝ} (hr : r ^ 2 < 1) (A B : ℝ) :
    let s := Real.sqrt (1 - r ^ 2)
    let r' := (1 - s) / (1 + s)
    A * legendreK r + B * legendreEc r =
      (-2 * B + 2 * (A + B) / (1 + s)) * legendreK r' + B * (1 + s) * legendreEc r' := by
  intro s r'
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 + s ≠ 0 := by positivity
  have hK := legendreK_eq_one_add_mul_legendreK hr
  have hE := legendreEc_eq_one_add_mul_legendreEc hr
  change legendreK r = (1 + r') * legendreK r' at hK
  change legendreEc r = (1 + s) * legendreEc r' - s * legendreK r at hE
  rw [hE, hK]
  have hr' : 1 + r' = 2 / (1 + s) := by
    dsimp only [r']; field_simp [hs1]; ring
  rw [hr']
  field_simp [hs1]
  ring

private lemma two_step_landen_params {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    let k := Real.sqrt (1 - z ^ 4)
    let r₁ := (1 - z ^ 2) / (1 + z ^ 2)
    let r₂ := ((1 - z) / (1 + z)) ^ 2
    k ^ 2 < 1 ∧ Real.sqrt (1 - k ^ 2) = z ^ 2 ∧
      (1 - Real.sqrt (1 - k ^ 2)) / (1 + Real.sqrt (1 - k ^ 2)) = r₁ ∧
      r₁ ^ 2 < 1 ∧ Real.sqrt (1 - r₁ ^ 2) = 2 * z / (1 + z ^ 2) ∧
      (1 - Real.sqrt (1 - r₁ ^ 2)) / (1 + Real.sqrt (1 - r₁ ^ 2)) = r₂ := by
  intro k r₁ r₂
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hz4 : z ^ 4 < 1 := by nlinarith
  have hk_sq : k ^ 2 = 1 - z ^ 4 := Real.sq_sqrt (by linarith)
  have hk_lt : k ^ 2 < 1 := by rw [hk_sq]; linarith [pow_pos hz0 4]
  have h1k : Real.sqrt (1 - k ^ 2) = z ^ 2 := by
    rw [show 1 - k ^ 2 = (z ^ 2) ^ 2 by rw [hk_sq]; ring, Real.sqrt_sq (sq_nonneg z)]
  have hr₁_eq : (1 - Real.sqrt (1 - k ^ 2)) / (1 + Real.sqrt (1 - k ^ 2)) = r₁ := by rw [h1k]
  have hr₁_pos : 0 < r₁ := div_pos (by linarith) (by positivity)
  have hr₁_lt1 : r₁ < 1 := by rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hz0]
  have hr₁_sq_lt : r₁ ^ 2 < 1 := by nlinarith
  have h1r₁ : Real.sqrt (1 - r₁ ^ 2) = 2 * z / (1 + z ^ 2) := by
    rw [show 1 - r₁ ^ 2 = (2 * z / (1 + z ^ 2)) ^ 2 by
      dsimp only [r₁]; field_simp [(by positivity : 1 + z ^ 2 ≠ 0)]; ring]
    exact Real.sqrt_sq (by positivity)
  have hr₂_eq : (1 - Real.sqrt (1 - r₁ ^ 2)) / (1 + Real.sqrt (1 - r₁ ^ 2)) = r₂ := by
    rw [h1r₁]
    dsimp only [r₂]
    field_simp [(by positivity : 1 + z ^ 2 ≠ 0), (by positivity : 1 + z ≠ 0)]
    ring
  exact ⟨hk_lt, h1k, hr₁_eq, hr₁_sq_lt, h1r₁, hr₂_eq⟩

/-- Two-step Landen reduction for `KOfZ z` on `(0, 1)` to modulus `((1 - z) / (1 + z))²`. -/
theorem KOfZ_eq_two_step_landen {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    KOfZ z = (4 / (1 + z) ^ 2) * legendreK (((1 - z) / (1 + z)) ^ 2) := by
  obtain ⟨hk_lt, _, hr₁_eq, hr₁_sq_lt, _, hr₂_eq⟩ := two_step_landen_params hz0 hz1
  have hK1 := legendreK_eq_one_add_mul_legendreK hk_lt
  have hK2 := legendreK_eq_one_add_mul_legendreK hr₁_sq_lt
  rw [hr₁_eq] at hK1; rw [hr₂_eq] at hK2
  rw [KOfZ_def, hK1, hK2]
  field_simp [(by positivity : 1 + z ^ 2 ≠ 0), (by positivity : 1 + z ≠ 0)]
  ring

/-- Two-step Landen reduction for `EOfZ z` on `(0, 1)` to modulus `((1 - z) / (1 + z))²`. -/
theorem EOfZ_eq_two_step_landen {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    EOfZ z = (1 + z) ^ 2 * legendreEc (((1 - z) / (1 + z)) ^ 2) -
      (4 * z * (1 + z + z ^ 2) / (1 + z) ^ 2) * legendreK (((1 - z) / (1 + z)) ^ 2) := by
  obtain ⟨hk_lt, h1k, hr₁_eq, hr₁_sq_lt, h1r₁, hr₂_eq⟩ := two_step_landen_params hz0 hz1
  have hK1 := legendreK_eq_one_add_mul_legendreK hk_lt
  have hK2 := legendreK_eq_one_add_mul_legendreK hr₁_sq_lt
  have hE1 := legendreEc_eq_one_add_mul_legendreEc hk_lt
  have hE2 := legendreEc_eq_one_add_mul_legendreEc hr₁_sq_lt
  rw [hr₁_eq] at hE1 hK1; rw [h1k] at hE1
  rw [hr₂_eq] at hE2 hK2; rw [h1r₁] at hE2
  rw [EOfZ_def, hE1, hK1, hE2, hK2]
  field_simp [(by positivity : 1 + z ^ 2 ≠ 0), (by positivity : 1 + z ≠ 0)]
  ring

end LandenHelpers

/-! ### 2. Counterexamples for `I_{1, 1}` and `I_{3, 1}` -/

section GeneratingCounterexamples

/-- Source radical expression for `I_{1, 1}(h)` with modulus
`k = 2 √2 √(√(4h² + h) / (8h + 1 + 4√(4h² + h)))`. -/
def paperI11 (h : ℝ) : ℝ :=
  let k := 2 * Real.sqrt 2 *
    Real.sqrt (Real.sqrt (4 * h ^ 2 + h) / (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h)))
  2 / Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h)) * legendreEc k -
    (16 * h + 2) / Real.sqrt (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h)) * legendreK k

lemma paperI11_def (h : ℝ) :
    paperI11 h =
      2 / Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h)) *
          legendreEc (2 * Real.sqrt 2 *
            Real.sqrt (Real.sqrt (4 * h ^ 2 + h) / (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h)))) -
        (16 * h + 2) / Real.sqrt (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h)) *
          legendreK (2 * Real.sqrt 2 *
            Real.sqrt (Real.sqrt (4 * h ^ 2 + h) /
              (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h)))) := by
  rw [paperI11]

/-- For every `h > 0`, `paperI11 h` equals `-periodIntegral 1 1 h`. -/
theorem paperI11_eq_neg_periodIntegral {h : ℝ} (hh : 0 < h) :
    paperI11 h = -periodIntegral 1 1 h := by
  rw [paperI11_def, ← sqrt_one_sub_uOfH_pow_four_eq hh, periodIntegral_one_one_eq_h_form hh]
  ring

/-- For every `h > 0`, `paperI11 h < 0 < periodIntegral 1 1 h`. -/
theorem paperI11_neg_of_pos {h : ℝ} (hh : 0 < h) :
    paperI11 h < 0 ∧ 0 < periodIntegral 1 1 h := by
  have hp := periodIntegral_one_one_pos hh
  rw [paperI11_eq_neg_periodIntegral hh]
  exact ⟨neg_lt_zero.mpr hp, hp⟩

/-- Explicit counterexample at `h = 1` refuting the printed `I_{1, 1}` equality. -/
theorem counterexample_paperI11 :
    paperI11 1 < 0 ∧ 0 < periodIntegral 1 1 1 ∧ paperI11 1 ≠ periodIntegral 1 1 1 := by
  obtain ⟨h1, h2⟩ := paperI11_neg_of_pos one_pos
  exact ⟨h1, h2, h1.trans h2 |>.ne⟩

/-- Source radical expression for `I_{3, 1}(h)` with modulus
`k = 2 √2 √(√(4h² + h) / (8h + 1 + 4√(4h² + h)))`. -/
def paperI31 (h : ℝ) : ℝ :=
  let k := 2 * Real.sqrt 2 *
    Real.sqrt (Real.sqrt (4 * h ^ 2 + h) / (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h)))
  ((16 * h + 2 - 8 * Real.sqrt (4 * h ^ 2 + h) *
      Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h))) * legendreK k -
    (16 * h + 2) * legendreEc k) /
    (3 * Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h)))

lemma paperI31_def (h : ℝ) :
    paperI31 h =
      ((16 * h + 2 - 8 * Real.sqrt (4 * h ^ 2 + h) *
          Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h))) *
          legendreK (2 * Real.sqrt 2 *
            Real.sqrt (Real.sqrt (4 * h ^ 2 + h) /
              (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h)))) -
        (16 * h + 2) *
          legendreEc (2 * Real.sqrt 2 *
            Real.sqrt (Real.sqrt (4 * h ^ 2 + h) /
              (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h))))) /
        (3 * Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h))) := by
  rw [paperI31]

private lemma uOfH_nine_div_sixtyFour : uOfH (9 / 64) = 1 / 2 := by
  rw [show (9 / 64 : ℝ) = hOfU (1 / 2) by rw [hOfU_def]; norm_num]
  exact uOfH_hOfU (by norm_num) (by norm_num)

private lemma uOfH_four_div_nine : uOfH (4 / 9) = 1 / 3 := by
  rw [show (4 / 9 : ℝ) = hOfU (1 / 3) by rw [hOfU_def]; norm_num]
  exact uOfH_hOfU (by norm_num) (by norm_num)

/-- Explicit counterexample at `h = 9 / 64` (`u = 1 / 2`, `r₁ = 3 / 5`, `r₂ = 1 / 9`) proving
`paperI31 (9 / 64) ≠ periodIntegral 3 1 (9 / 64)`. -/
theorem counterexample_paperI31 :
    paperI31 (9 / 64) < periodIntegral 3 1 (9 / 64) ∧
      paperI31 (9 / 64) ≠ periodIntegral 3 1 (9 / 64) := by
  have hh : (0 : ℝ) < 9 / 64 := by norm_num
  have h1 : paperI31 (9 / 64) =
      (19 / 12 : ℝ) * KOfZ (1 / 2) - (17 / 6 : ℝ) * EOfZ (1 / 2) := by
    rw [paperI31_def, ← sqrt_one_sub_uOfH_pow_four_eq hh, ← uOfH_def, uOfH_nine_div_sixtyFour]
    rw [← KOfZ_def, ← EOfZ_def]
    have hsqrt : Real.sqrt (4 * (9 / 64 : ℝ) ^ 2 + 9 / 64) = 15 / 32 := by
      rw [show (4 * (9 / 64 : ℝ) ^ 2 + 9 / 64) = (15 / 32) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    ring
  have h2 : periodIntegral 3 1 (9 / 64) =
      -(1 / 3 : ℝ) * KOfZ (1 / 2) + (17 / 6 : ℝ) * EOfZ (1 / 2) := by
    rw [periodIntegral_three_one_eq hh, uOfH_nine_div_sixtyFour, ← KOfZ_def, ← EOfZ_def]
    ring
  have hK : KOfZ (1 / 2) = (16 / 9 : ℝ) * legendreK (1 / 9) := by
    have h := KOfZ_eq_two_step_landen (z := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hE : EOfZ (1 / 2) = (9 / 4 : ℝ) * legendreEc (1 / 9) - (14 / 9 : ℝ) * legendreK (1 / 9) := by
    have h := EOfZ_eq_two_step_landen (z := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hdiff : periodIntegral 3 1 (9 / 64) - paperI31 (9 / 64) =
      (51 / 4 : ℝ) * legendreEc (1 / 9) - (110 / 9 : ℝ) * legendreK (1 / 9) := by
    rw [h1, h2, hK, hE]; ring
  have hKE := one_sub_sq_mul_legendreK_le_legendreEc (k := (1 / 9 : ℝ)) (by norm_num)
  have hKpos := legendreK_pos (k := (1 / 9 : ℝ)) (by norm_num)
  have hpos : 0 < periodIntegral 3 1 (9 / 64) - paperI31 (9 / 64) := by
    rw [hdiff]
    nlinarith
  exact ⟨sub_pos.mp hpos, (sub_pos.mp hpos).ne⟩

end GeneratingCounterexamples

/-! ### 3. Counterexamples to the `n + m + 1` Elliptic Zero Bound -/

section Prop31Counterexamples

/-- Constant coefficient `-KOfZ (1 / 2) / EOfZ (1 / 2)` vanishing at `z = ±1 / 2`. -/
def c₀ : ℝ := -KOfZ (1 / 2) / EOfZ (1 / 2)

lemma c₀_def : c₀ = -KOfZ (1 / 2) / EOfZ (1 / 2) := by rw [c₀]

/-- Linear combination `KOfZ z + c₀ * EOfZ z` of degree `(0, 0)` on `(-1, 1)`. -/
def Φ₀ (z : ℝ) : ℝ := KOfZ z + c₀ * EOfZ z

lemma Φ₀_def (z : ℝ) : Φ₀ z = KOfZ z + c₀ * EOfZ z := by rw [Φ₀]

/-- Counterexample on `(-1, 1)` for `(n, m) = (0, 0)` with two distinct zeros (`±1 / 2`),
exceeding `0 + 0 + 1 = 1`, while remaining non-identically-zero on `(-1, 1)`. -/
theorem counterexample_prop31_symm :
    (Polynomial.C (1 : ℝ)).natDegree ≤ 0 ∧ (Polynomial.C c₀).natDegree ≤ 0 ∧
      (∀ z : ℝ, Φ₀ z = (Polynomial.C (1 : ℝ)).eval z * KOfZ z +
        (Polynomial.C c₀).eval z * EOfZ z) ∧
      (∃ z ∈ Ioo (-1 : ℝ) 1, Φ₀ z ≠ 0) ∧
      Φ₀ (-1 / 2) = 0 ∧ Φ₀ (1 / 2) = 0 ∧
      (-1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ (-1 / 2 : ℝ) ≠ 1 / 2 := by
  have hE_ne : EOfZ (1 / 2) ≠ 0 := (EOfZ_pos (1 / 2)).ne'
  have hz_pos : Φ₀ (1 / 2) = 0 := by rw [Φ₀_def, c₀_def]; field_simp [hE_ne]; ring
  have hz_neg : Φ₀ (-1 / 2) = 0 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Φ₀_def, KOfZ_neg, EOfZ_neg, ← Φ₀_def, hz_pos]
  have hnz : ∃ z ∈ Ioo (-1 : ℝ) 1, Φ₀ z ≠ 0 := by
    by_contra hvan
    push Not at hvan
    have hlin : ∀ s ∈ Ioo (0 : ℝ) 1,
        (Polynomial.C (1 : ℝ)).eval s * KStar s + (Polynomial.C c₀).eval s * EStar s = 0 := by
      intro s hs
      have hz_mem : Real.sqrt s ∈ Ioo (-1 : ℝ) 1 := by
        have hsp := Real.sqrt_pos.mpr hs.1
        have hsl : Real.sqrt s < 1 := by rw [Real.sqrt_lt' one_pos, one_pow]; exact hs.2
        exact ⟨by linarith, hsl⟩
      have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.1.le
      have hv := hvan (Real.sqrt s) hz_mem
      rw [Φ₀_def, KOfZ_eq_KStar, EOfZ_eq_EStar, hsq] at hv
      simpa using hv
    have hzero := (linearIndependent_KStar_EStar_poly (Polynomial.C 1) (Polynomial.C c₀) hlin).1
    rw [← Polynomial.C_0] at hzero
    exact one_ne_zero (Polynomial.C_inj.mp hzero)
  refine ⟨by simp, by simp, fun z ↦ by simp [Φ₀_def], hnz, hz_neg, hz_pos,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- First rational linear polynomial `φ₁(z) = -64 / 500 - 141 / 500 * z`. -/
def φ₁ : Polynomial ℝ := Polynomial.C (-64 / 500) + Polynomial.C (-141 / 500) * Polynomial.X

private lemma φ₁_def :
    φ₁ = Polynomial.C (-64 / 500) + Polynomial.C (-141 / 500) * Polynomial.X := by rw [φ₁]

/-- Second rational linear polynomial `ψ₁(z) = 1 - 296 / 500 * z`. -/
def ψ₁ : Polynomial ℝ := Polynomial.C 1 + Polynomial.C (-296 / 500) * Polynomial.X

private lemma ψ₁_def : ψ₁ = Polynomial.C 1 + Polynomial.C (-296 / 500) * Polynomial.X := by rw [ψ₁]

/-- Rational `(1, 1)` elliptic combination `φ₁(z) KOfZ(z) + ψ₁(z) EOfZ(z)` on `(0, 1)`. -/
def Φ₁ (z : ℝ) : ℝ := φ₁.eval z * KOfZ z + ψ₁.eval z * EOfZ z

lemma Φ₁_def (z : ℝ) : Φ₁ z = φ₁.eval z * KOfZ z + ψ₁.eval z * EOfZ z := by rw [Φ₁]

lemma Φ₁_eq (z : ℝ) :
    Φ₁ z = (-64 / 500 + (-141 / 500) * z) * KOfZ z + (1 + (-296 / 500) * z) * EOfZ z := by
  simp [Φ₁_def, φ₁_def, ψ₁_def]

private lemma nine_lt_KOfZ_one_div_hundred : (9 : ℝ) < KOfZ (1 / 100) := by
  set c : ℝ := (1 / 100 : ℝ) ^ 4
  have hc_pos : 0 < c := by norm_num [c]
  have hpi3 : (3 / 2 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
  have hK_refl : KOfZ (1 / 100) =
      ∫ α in (0 : ℝ)..(π / 2), (Real.sin α ^ 2 + c * Real.cos α ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [KOfZ_def, legendreK_def, legendreF_def]
    have hsq : Real.sqrt (1 - (1 / 100 : ℝ) ^ 4) ^ 2 = 1 - c := by
      dsimp only [c]; rw [Real.sq_sqrt (by norm_num)]
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2)
      (fun θ ↦ (1 - (1 - c) * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) (π / 2)
    rw [sub_zero, sub_self] at hcomp
    calc
      ∫ θ in (0 : ℝ)..(π / 2),
          (1 - Real.sqrt (1 - (1 / 100 : ℝ) ^ 4) ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)
          = ∫ θ in (0 : ℝ)..(π / 2), (1 - (1 - c) * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_; rw [hsq]
      _ = ∫ α in (0 : ℝ)..(π / 2), (1 - (1 - c) * Real.sin (π / 2 - α) ^ 2) ^ (-1 / 2 : ℝ) :=
            hcomp.symm
      _ = ∫ α in (0 : ℝ)..(π / 2), (Real.sin α ^ 2 + c * Real.cos α ^ 2) ^ (-1 / 2 : ℝ) := by
            refine intervalIntegral.integral_congr fun α _ ↦ ?_
            rw [Real.sin_pi_div_two_sub]
            congr 1; nlinarith [Real.sin_sq_add_cos_sq α]
  have hcont_trig : Continuous fun α : ℝ ↦ (Real.sin α ^ 2 + c * Real.cos α ^ 2) ^ (-1 / 2 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun α ↦ Or.inl (by
      have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      have hc1 : c ≤ 1 := by norm_num [c]
      nlinarith [sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)])
  have hcont_alg : Continuous fun α : ℝ ↦ (α ^ 2 + c) ^ (-1 / 2 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun α ↦ Or.inl (by positivity)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont_trig.intervalIntegrable (μ := volume) 0 (3 / 2))
    (hcont_trig.intervalIntegrable (μ := volume) (3 / 2) (π / 2))
  have htail : 0 ≤ ∫ α in (3 / 2 : ℝ)..(π / 2),
      (Real.sin α ^ 2 + c * Real.cos α ^ 2) ^ (-1 / 2 : ℝ) :=
    intervalIntegral.integral_nonneg hpi3 fun α _ ↦ Real.rpow_nonneg (by positivity) _
  have hmono : (∫ α in (0 : ℝ)..(3 / 2), (α ^ 2 + c) ^ (-1 / 2 : ℝ)) ≤
      ∫ α in (0 : ℝ)..(3 / 2), (Real.sin α ^ 2 + c * Real.cos α ^ 2) ^ (-1 / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hcont_alg.intervalIntegrable 0 (3 / 2)) (hcont_trig.intervalIntegrable 0 (3 / 2))
      fun α hα ↦ ?_
    have hsin_nn : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (hα.2.trans (by linarith [Real.pi_gt_three]))
    have hsin_le : Real.sin α ≤ α := Real.sin_le hα.1
    have hsin_sq : Real.sin α ^ 2 ≤ α ^ 2 := sq_le_sq' (by linarith) hsin_le
    have hden_pos : 0 < Real.sin α ^ 2 + c * Real.cos α ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      have hc1 : c ≤ 1 := by norm_num [c]
      nlinarith [sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]
    have hden_le : Real.sin α ^ 2 + c * Real.cos α ^ 2 ≤ α ^ 2 + c := by
      nlinarith [Real.cos_sq_le_one α]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_neg hden_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hden_pos) (Real.sqrt_le_sqrt hden_le)
  let F : ℝ → ℝ := fun α ↦ Real.log (α + Real.sqrt (α ^ 2 + c))
  have hF_deriv : ∀ α ∈ uIcc (0 : ℝ) (3 / 2),
      HasDerivAt F ((α ^ 2 + c) ^ (-1 / 2 : ℝ)) α := fun α _ ↦ by
    have hrad_pos : 0 < α ^ 2 + c := by positivity
    have harg_pos : 0 < α + Real.sqrt (α ^ 2 + c) := by
      have hlt : |α| < Real.sqrt (α ^ 2 + c) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg α) (by linarith)
      linarith [neg_abs_le α]
    have hinner : HasDerivAt (fun t ↦ t + Real.sqrt (t ^ 2 + c))
        (1 + (2 * α) / (2 * Real.sqrt (α ^ 2 + c))) α := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + c) (2 * α) α := by
        simpa using (hasDerivAt_pow 2 α).add_const c
      exact (hasDerivAt_id' α).add (hd.sqrt hrad_pos.ne')
    refine (hinner.log harg_pos.ne').congr_deriv ?_
    have hsr : Real.sqrt (α ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hrad_pos.le,
      ← Real.sqrt_eq_rpow]
    field_simp [hsr, harg_pos.ne']
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont_alg.intervalIntegrable 0 (3 / 2))
  have hsqrt_c : Real.sqrt c = 1 / 10000 := by
    rw [show c = (1 / 10000 : ℝ) ^ 2 by norm_num [c], Real.sqrt_sq (by norm_num)]
  have hlog_lb : 9 < Real.log (3 / 2 + Real.sqrt ((3 / 2) ^ 2 + c)) - Real.log (Real.sqrt c) := by
    have harg1 : 3 < 3 / 2 + Real.sqrt ((3 / 2) ^ 2 + c) := by
      have hs : 3 / 2 < Real.sqrt ((3 / 2) ^ 2 + c) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      linarith
    rw [hsqrt_c, ← Real.log_div (by linarith) (by norm_num),
      show (3 / 2 + Real.sqrt ((3 / 2) ^ 2 + c)) / (1 / 10000 : ℝ) =
        (3 / 2 + Real.sqrt ((3 / 2) ^ 2 + c)) * 10000 by ring]
    have h9 : (9 : ℝ) < Real.log 30000 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have hexp : Real.exp (9 : ℝ) = Real.exp 1 ^ 9 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp]
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2 : Real.exp 1 ^ 9 < (3 : ℝ) ^ 9 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      linarith [show (3 : ℝ) ^ 9 = 19683 by norm_num]
    exact h9.trans (Real.log_lt_log (by norm_num) (by linarith))
  have hF0 : F 0 = Real.log (Real.sqrt c) := by simp [F]
  rw [hF0] at hFTC
  dsimp only [F] at hFTC
  rw [hK_refl, ← hsplit]
  linarith [hmono, htail, hFTC, hlog_lb]

private lemma EOfZ_one_div_hundred_le : EOfZ (1 / 100) ≤ 10002 / 10000 := by
  have hE : EOfZ (1 / 100) =
      ∫ θ in (0 : ℝ)..(π / 2), Real.sqrt (Real.cos θ ^ 2 + (1 / 100 : ℝ) ^ 4 * Real.sin θ ^ 2) := by
    rw [EOfZ_def, legendreEc_def, legendreE_def, Real.sq_sqrt (by norm_num)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← Real.sqrt_eq_rpow]
    congr 1; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hcos_int : ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ Real.hasDerivAt_sin θ)
      (Real.continuous_cos.intervalIntegrable _ _)]; simp
  have hup_int : ∫ θ in (0 : ℝ)..(π / 2), (Real.cos θ + (1 / 100 : ℝ) ^ 2) =
      1 + π / 2 * (1 / 100 : ℝ) ^ 2 := by
    rw [intervalIntegral.integral_add (Real.continuous_cos.intervalIntegrable _ _)
      intervalIntegrable_const, hcos_int, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcont : Continuous fun θ : ℝ ↦
      Real.sqrt (Real.cos θ ^ 2 + (1 / 100 : ℝ) ^ 4 * Real.sin θ ^ 2) :=
    ((Real.continuous_cos.pow 2).add (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt
  have hmono : EOfZ (1 / 100) ≤ 1 + π / 2 * (1 / 100 : ℝ) ^ 2 := by
    rw [hE, ← hup_int]
    refine intervalIntegral.integral_mono_on (by positivity) (hcont.intervalIntegrable _ _)
      ((Real.continuous_cos.add continuous_const).intervalIntegrable _ _) fun θ hθ ↦ ?_
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hle : Real.cos θ ^ 2 + (1 / 100 : ℝ) ^ 4 * Real.sin θ ^ 2 ≤
        (Real.cos θ + (1 / 100 : ℝ) ^ 2) ^ 2 := by
      have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      nlinarith [mul_nonneg hc (by norm_num : (0 : ℝ) ≤ (1 / 100 : ℝ) ^ 2)]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  linarith [Real.pi_lt_four]

private lemma Φ₁_at_one_div_hundred_neg : Φ₁ (1 / 100) < 0 := by
  rw [Φ₁_eq]
  have hK := nine_lt_KOfZ_one_div_hundred
  have hE := EOfZ_one_div_hundred_le
  linarith

private lemma Φ₁_at_one_div_five_pos : 0 < Φ₁ (1 / 5) := by
  have hK : KOfZ (1 / 5) = (25 / 9 : ℝ) * legendreK (4 / 9) := by
    have h := KOfZ_eq_two_step_landen (z := 1 / 5) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hE : EOfZ (1 / 5) =
      (36 / 25 : ℝ) * legendreEc (4 / 9) - (31 / 45 : ℝ) * legendreK (4 / 9) := by
    have h := EOfZ_eq_two_step_landen (z := 1 / 5) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hcomb : Φ₁ (1 / 5) =
      (-41983 / 37500 : ℝ) * legendreK (4 / 9) + (19836 / 15625 : ℝ) * legendreEc (4 / 9) := by
    rw [Φ₁_eq, hK, hE]; ring
  rw [hcomb, linear_comb_landen_step (r := 4 / 9) (by norm_num)]
  set s := Real.sqrt (1 - (4 / 9 : ℝ) ^ 2)
  set r' := (1 - s) / (1 + s)
  have hs_lo : (8 / 9 : ℝ) ≤ s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 9)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs_hi : s ≤ 9 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hr'_nn : 0 ≤ r' := div_nonneg (sub_nonneg.mpr (hs_hi.trans (by norm_num))) (by linarith)
  have hr'_le : r' ≤ 1 / 17 := by
    dsimp only [r']; rw [div_le_iff₀ (by linarith)]; linarith
  have hr'_sq_le : r' ^ 2 ≤ (1 / 17 : ℝ) ^ 2 := by nlinarith
  have hr'_sq_lt : r' ^ 2 < 1 := by linarith
  have hKE := one_sub_sq_mul_legendreK_le_legendreEc hr'_sq_lt
  have hKpos := legendreK_pos hr'_sq_lt
  have hK_coeff : (-2 * (19836 / 15625 : ℝ) +
      2 * (-41983 / 37500 + 19836 / 15625) / (1 + 9 / 10)) ≤
      (-2 * (19836 / 15625 : ℝ) + 2 * (-41983 / 37500 + 19836 / 15625) / (1 + s)) := by
    have hnum : (0 : ℝ) < 2 * (-41983 / 37500 + 19836 / 15625) := by norm_num
    have hdiv := div_le_div_of_nonneg_left hnum.le (by positivity : (0 : ℝ) < 1 + s)
      (by linarith : 1 + s ≤ 1 + 9 / 10)
    linarith
  have hE_coeff : (19836 / 15625 : ℝ) * (1 + 8 / 9) ≤ (19836 / 15625 : ℝ) * (1 + s) := by
    linarith
  have hE_lb : (1 - (1 / 17 : ℝ) ^ 2) * legendreK r' ≤ legendreEc r' := by nlinarith
  nlinarith

private lemma Φ₁_at_three_div_five_neg : Φ₁ (3 / 5) < 0 := by
  have hK : KOfZ (3 / 5) = (25 / 16 : ℝ) * legendreK (1 / 16) := by
    have h := KOfZ_eq_two_step_landen (z := 3 / 5) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hE : EOfZ (3 / 5) =
      (64 / 25 : ℝ) * legendreEc (1 / 16) - (147 / 80 : ℝ) * legendreK (1 / 16) := by
    have h := EOfZ_eq_two_step_landen (z := 3 / 5) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hcomb : Φ₁ (3 / 5) =
      (-329839 / 200000 : ℝ) * legendreK (1 / 16) + (25792 / 15625 : ℝ) * legendreEc (1 / 16) := by
    rw [Φ₁_eq, hK, hE]; ring
  rw [hcomb, linear_comb_landen_step (r := 1 / 16) (by norm_num)]
  set s := Real.sqrt (1 - (1 / 16 : ℝ) ^ 2)
  set r' := (1 - s) / (1 + s)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_hi : s ≤ 511 / 512 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 511 / 512)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hr'_lt : r' < 1 := by
    dsimp only [r']; rw [div_lt_one (by linarith)]; linarith
  have hr'_nn : 0 ≤ r' := div_nonneg (sub_nonneg.mpr (hs_hi.trans (by norm_num))) (by linarith)
  have hr'_sq_lt : r' ^ 2 < 1 := by nlinarith
  have hK_lb := pi_div_two_le_legendreK hr'_sq_lt
  have hE_ub := legendreEc_le_pi_div_two r'
  have hCK_neg : -2 * (25792 / 15625 : ℝ) +
      2 * (-329839 / 200000 + 25792 / 15625) / (1 + s) ≤ 0 := by
    have hdiv : 2 * (-329839 / 200000 + 25792 / 15625 : ℝ) / (1 + s) ≤
        2 * (-329839 / 200000 + 25792 / 15625) :=
      div_le_self (by norm_num) (by linarith)
    linarith
  have hCE_nn : (0 : ℝ) ≤ (25792 / 15625) * (1 + s) := by positivity
  have hsum_neg : (-2 * (25792 / 15625 : ℝ) +
      2 * (-329839 / 200000 + 25792 / 15625) / (1 + s)) +
      (25792 / 15625) * (1 + s) < 0 := by
    have hdiv : 2 * (-329839 / 200000 + 25792 / 15625 : ℝ) / (1 + s) ≤
        2 * (-329839 / 200000 + 25792 / 15625) :=
      div_le_self (by norm_num) (by linarith)
    linarith
  have h1 : (-2 * (25792 / 15625 : ℝ) +
        2 * (-329839 / 200000 + 25792 / 15625) / (1 + s)) * legendreK r' +
      (25792 / 15625) * (1 + s) * legendreEc r' ≤
      ((-2 * (25792 / 15625 : ℝ) +
          2 * (-329839 / 200000 + 25792 / 15625) / (1 + s)) +
        (25792 / 15625) * (1 + s)) * (π / 2) := by
    nlinarith
  have hpi_pos : (0 : ℝ) < π / 2 := by linarith [Real.pi_pos]
  nlinarith

private lemma Φ₁_at_nine_div_ten_pos : 0 < Φ₁ (9 / 10) := by
  have hK : KOfZ (9 / 10) = (400 / 361 : ℝ) * legendreK (1 / 361) := by
    have h := KOfZ_eq_two_step_landen (z := 9 / 10) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hE : EOfZ (9 / 10) =
      (361 / 100 : ℝ) * legendreEc (1 / 361) - (4878 / 1805 : ℝ) * legendreK (1 / 361) := by
    have h := EOfZ_eq_two_step_landen (z := 9 / 10) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hcomb : Φ₁ (9 / 10) =
      (-1901626 / 1128125 : ℝ) * legendreK (1 / 361) +
        (26353 / 15625 : ℝ) * legendreEc (1 / 361) := by
    rw [Φ₁_eq, hK, hE]; ring
  rw [hcomb]
  have hKE := one_sub_sq_mul_legendreK_le_legendreEc (k := (1 / 361 : ℝ)) (by norm_num)
  have hKpos := legendreK_pos (k := (1 / 361 : ℝ)) (by norm_num)
  nlinarith

private lemma Φ₁_at_ninetyNine_div_hundred_neg : Φ₁ (99 / 100) < 0 := by
  have hK : KOfZ (99 / 100) = (40000 / 39601 : ℝ) * legendreK (1 / 39601) := by
    have h := KOfZ_eq_two_step_landen (z := 99 / 100) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hE : EOfZ (99 / 100) =
      (39601 / 10000 : ℝ) * legendreEc (1 / 39601) -
        (2940399 / 990025 : ℝ) * legendreK (1 / 39601) := by
    have h := EOfZ_eq_two_step_landen (z := 99 / 100) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hcomb : Φ₁ (99 / 100) =
      (-10151687213 / 6187656250 : ℝ) * legendreK (1 / 39601) +
        (102447787 / 62500000 : ℝ) * legendreEc (1 / 39601) := by
    rw [Φ₁_eq, hK, hE]; ring
  rw [hcomb]
  have hK_lb := pi_div_two_le_legendreK (k := (1 / 39601 : ℝ)) (by norm_num)
  have hE_ub := legendreEc_le_pi_div_two (1 / 39601 : ℝ)
  have hpi_pos : (0 : ℝ) < π / 2 := by linarith [Real.pi_pos]
  nlinarith

private lemma continuousOn_Φ₁ : ContinuousOn Φ₁ (Ioo 0 1) := by
  have heq : Φ₁ = fun z ↦ φ₁.eval z * KOfZ z + ψ₁.eval z * EOfZ z := funext Φ₁_def
  rw [heq]
  exact ((φ₁.continuous.continuousOn).mul analyticOnNhd_KOfZ.continuousOn).add
    ((ψ₁.continuous.continuousOn).mul analyticOnNhd_EOfZ.continuousOn)

/-- Explicit counterexample on `(0, 1)` for `(n, m) = (1, 1)` with four strictly increasing roots
in `(0, 1)`, exceeding `1 + 1 + 1 = 3`. -/
theorem counterexample_prop31_one_one :
    φ₁.natDegree ≤ 1 ∧ ψ₁.natDegree ≤ 1 ∧
      (∃ z ∈ Ioo (0 : ℝ) 1, Φ₁ z ≠ 0) ∧
      ∃ z₁ z₂ z₃ z₄ : ℝ,
        0 < z₁ ∧ z₁ < z₂ ∧ z₂ < z₃ ∧ z₃ < z₄ ∧ z₄ < 1 ∧
        Φ₁ z₁ = 0 ∧ Φ₁ z₂ = 0 ∧ Φ₁ z₃ = 0 ∧ Φ₁ z₄ = 0 := by
  have hdφ : φ₁.natDegree ≤ 1 := by
    rw [φ₁_def]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdψ : ψ₁.natDegree ≤ 1 := by
    rw [ψ₁_def]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hnz : ∃ z ∈ Ioo (0 : ℝ) 1, Φ₁ z ≠ 0 :=
    ⟨1 / 5, ⟨by norm_num, by norm_num⟩, Φ₁_at_one_div_five_pos.ne'⟩
  have h1 := intermediate_value_Ioo (by norm_num : (1 / 100 : ℝ) ≤ 1 / 5)
    (continuousOn_Φ₁.mono (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    ⟨Φ₁_at_one_div_hundred_neg, Φ₁_at_one_div_five_pos⟩
  have h2 := intermediate_value_Ioo' (by norm_num : (1 / 5 : ℝ) ≤ 3 / 5)
    (continuousOn_Φ₁.mono (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    ⟨Φ₁_at_three_div_five_neg, Φ₁_at_one_div_five_pos⟩
  have h3 := intermediate_value_Ioo (by norm_num : (3 / 5 : ℝ) ≤ 9 / 10)
    (continuousOn_Φ₁.mono (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    ⟨Φ₁_at_three_div_five_neg, Φ₁_at_nine_div_ten_pos⟩
  have h4 := intermediate_value_Ioo' (by norm_num : (9 / 10 : ℝ) ≤ 99 / 100)
    (continuousOn_Φ₁.mono (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    ⟨Φ₁_at_ninetyNine_div_hundred_neg, Φ₁_at_nine_div_ten_pos⟩
  rcases h1 with ⟨z₁, hz₁, hΦ₁⟩
  rcases h2 with ⟨z₂, hz₂, hΦ₂⟩
  rcases h3 with ⟨z₃, hz₃, hΦ₃⟩
  rcases h4 with ⟨z₄, hz₄, hΦ₄⟩
  exact ⟨hdφ, hdψ, hnz, z₁, z₂, z₃, z₄, by linarith [hz₁.1], by linarith [hz₁.2, hz₂.1],
    by linarith [hz₂.2, hz₃.1], by linarith [hz₃.2, hz₄.1], by linarith [hz₄.2],
    hΦ₁, hΦ₂, hΦ₃, hΦ₄⟩

end Prop31Counterexamples

/-! ### 4. Counterexamples for `n = 1, 2, 3` Perturbation Coefficient Tuples -/

section Section32Counterexamples

/-- Source `n = 1` perturbation coefficient sequence. -/
def a_paper1 : ℕ → ℝ
  | 0 => 25 * legendreEc (2 * Real.sqrt 6 / 5) - 13 * legendreK (2 * Real.sqrt 6 / 5)
  | 1 => 2 * Real.sqrt 5 * π
  | _ => 0

lemma a_paper1_zero :
    a_paper1 0 = 25 * legendreEc (2 * Real.sqrt 6 / 5) - 13 * legendreK (2 * Real.sqrt 6 / 5) := by
  rw [a_paper1]

lemma a_paper1_one : a_paper1 1 = 2 * Real.sqrt 5 * π := by rw [a_paper1]

/-- Strict negative upper bound `a_paper1 0 < -3 π` obtained via Landen transformation at
`k₀ = 2 √6 / 5` (`r₁ = 2 / 3 > 3 / 5`) and `r₂(3 / 5) = 1 / 9`. -/
theorem a_paper1_zero_lt : a_paper1 0 < -6 * (π / 2) := by
  have hk0_sq : (2 * Real.sqrt 6 / 5 : ℝ) ^ 2 = 24 / 25 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk0_lt : (2 * Real.sqrt 6 / 5 : ℝ) ^ 2 < 1 := by rw [hk0_sq]; norm_num
  have h1k : Real.sqrt (1 - (2 * Real.sqrt 6 / 5 : ℝ) ^ 2) = 1 / 5 := by
    rw [hk0_sq, show (1 - 24 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hK := legendreK_eq_one_add_mul_legendreK hk0_lt
  have hE := legendreEc_eq_one_add_mul_legendreEc hk0_lt
  rw [h1k, show (1 - (1 / 5 : ℝ)) / (1 + 1 / 5) = 2 / 3 by norm_num] at hK hE
  have ha0 : a_paper1 0 = 30 * (legendreEc (2 / 3) - legendreK (2 / 3)) := by
    rw [a_paper1_zero, hE, hK]; ring
  have hK_mono := strictMonoOn_legendreK ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (3 / 5 : ℝ) < 2 / 3)
  have hE_anti := strictAntiOn_legendreEc (by norm_num) (by norm_num)
    (by norm_num : (3 / 5 : ℝ) < 2 / 3)
  have h1r35 : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hK35 := legendreK_eq_one_add_mul_legendreK (k := (3 / 5 : ℝ)) (by norm_num)
  have hE35 := legendreEc_eq_one_add_mul_legendreEc (k := (3 / 5 : ℝ)) (by norm_num)
  rw [h1r35, show (1 - (4 / 5 : ℝ)) / (1 + 4 / 5) = 1 / 9 by norm_num] at hK35 hE35
  have hK19 := pi_div_two_le_legendreK (k := (1 / 9 : ℝ)) (by norm_num)
  have hE19 := legendreEc_le_pi_div_two (1 / 9 : ℝ)
  have hK35_lb : (10 / 9 : ℝ) * (π / 2) ≤ legendreK (3 / 5) := by rw [hK35]; linarith
  have hE35_ub : legendreEc (3 / 5) ≤ (41 / 45 : ℝ) * (π / 2) := by
    rw [hE35, hK35]; linarith
  rw [ha0]
  linarith

/-- For the source `n = 1` coefficients, `abelianIntegral a_paper1 1 h > 0` for all `h > 0`. -/
theorem counterexample_sec32_n1 (h : ℝ) (hh : 0 < h) :
    0 < abelianIntegral a_paper1 1 h ∧ abelianIntegral a_paper1 1 h ≠ 0 := by
  have ha0 : a_paper1 0 < 0 := a_paper1_zero_lt.trans (by linarith [Real.pi_pos])
  have ha1 : 0 < a_paper1 1 := by
    rw [a_paper1_one]; positivity [Real.pi_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  have hI1 := periodIntegral_one_one_pos hh
  have heq : abelianIntegral a_paper1 1 h =
      -2 * π * a_paper1 0 * h + (1 / 2) * a_paper1 1 * periodIntegral 1 1 h := by
    rw [abelianIntegral_def, Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero,
      Nat.cast_one, periodIntegral_zero_one_eq hh]
    ring
  have hpos : 0 < abelianIntegral a_paper1 1 h := by
    rw [heq]
    have ht1 : 0 < -2 * π * a_paper1 0 * h := by
      have : 0 < -a_paper1 0 := neg_pos.mpr ha0
      nlinarith [mul_pos Real.pi_pos this]
    have ht2 : 0 < (1 / 2 : ℝ) * a_paper1 1 * periodIntegral 1 1 h := by positivity
    linarith
  exact ⟨hpos, hpos.ne'⟩

/-- Source `n = 2` perturbation coefficient sequence. -/
def a_paper2 : ℕ → ℝ
  | 0 => -(1 / 2 : ℝ) * legendreEc (Real.sqrt 15 / 4)
  | 1 => -(9 * π / 128)
  | 2 => (17 / 64 : ℝ) * legendreK (Real.sqrt 15 / 4)
  | _ => 0

lemma a_paper2_zero : a_paper2 0 = -(1 / 2 : ℝ) * legendreEc (Real.sqrt 15 / 4) := by rw [a_paper2]
lemma a_paper2_one : a_paper2 1 = -(9 * π / 128) := by rw [a_paper2]
lemma a_paper2_two : a_paper2 2 = (17 / 64 : ℝ) * legendreK (Real.sqrt 15 / 4) := by rw [a_paper2]

/-- Positivity `0 < a_paper2 0 + a_paper2 2` via two-step Landen reduction at `u = 1 / 2`. -/
theorem a_paper2_zero_add_two_pos : 0 < a_paper2 0 + a_paper2 2 := by
  have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 4) = Real.sqrt 15 / 4 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 4) = 15 / (4 : ℝ) ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hK := KOfZ_eq_two_step_landen (z := 1 / 2) (by norm_num) (by norm_num)
  have hE := EOfZ_eq_two_step_landen (z := 1 / 2) (by norm_num) (by norm_num)
  rw [KOfZ_def, hsqrt] at hK; rw [EOfZ_def, hsqrt] at hE
  norm_num at hK hE
  have hcomb : a_paper2 0 + a_paper2 2 =
      (5 / 4 : ℝ) * legendreK (1 / 9) - (9 / 8 : ℝ) * legendreEc (1 / 9) := by
    rw [a_paper2_zero, a_paper2_two, hK, hE]; ring
  rw [hcomb]
  have hK19 := pi_div_two_le_legendreK (k := (1 / 9 : ℝ)) (by norm_num)
  have hE19 := legendreEc_le_pi_div_two (1 / 9 : ℝ)
  linarith [Real.pi_pos]

/-- For the source `n = 2` coefficients, `abelianIntegral a_paper2 2 h < 0` for all `h > 0`. -/
theorem counterexample_sec32_n2 (h : ℝ) (hh : 0 < h) :
    abelianIntegral a_paper2 2 h < 0 ∧ abelianIntegral a_paper2 2 h ≠ 0 := by
  have hsum : 0 < a_paper2 0 + a_paper2 2 := a_paper2_zero_add_two_pos
  have ha1 : a_paper2 1 < 0 := by rw [a_paper2_one]; linarith [Real.pi_pos]
  have hI1 := periodIntegral_one_one_pos hh
  have heq : abelianIntegral a_paper2 2 h =
      -2 * π * (a_paper2 0 + a_paper2 2) * h + (1 / 2) * a_paper2 1 * periodIntegral 1 1 h := by
    rw [abelianIntegral_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, periodIntegral_zero_one_eq hh,
      periodIntegral_two_one_eq hh]
    ring
  have hneg : abelianIntegral a_paper2 2 h < 0 := by
    rw [heq]
    have ht1 : -2 * π * (a_paper2 0 + a_paper2 2) * h < 0 := by
      nlinarith [mul_pos Real.pi_pos hsum]
    have ht2 : (1 / 2 : ℝ) * a_paper2 1 * periodIntegral 1 1 h < 0 := by nlinarith
    linarith
  exact ⟨hneg, hneg.ne⟩

/-- Source `n = 3` perturbation coefficient sequence. -/
def a_paper3 : ℕ → ℝ
  | 0 => (8019 * legendreEc (4 * Real.sqrt 5 / 9) ^ 2 -
      13020 * legendreK (4 * Real.sqrt 5 / 9) * legendreEc (4 * Real.sqrt 5 / 9) +
      4121 * legendreK (4 * Real.sqrt 5 / 9) ^ 2) / (6 * π) - 1
  | 1 => -149 * legendreK (4 * Real.sqrt 5 / 9) - 219 * legendreEc (4 * Real.sqrt 5 / 9)
  | 2 => 1
  | 3 => 125 * legendreK (4 * Real.sqrt 5 / 9) - 405 * legendreEc (4 * Real.sqrt 5 / 9)
  | _ => 0

lemma a_paper3_zero :
    a_paper3 0 = (8019 * legendreEc (4 * Real.sqrt 5 / 9) ^ 2 -
      13020 * legendreK (4 * Real.sqrt 5 / 9) * legendreEc (4 * Real.sqrt 5 / 9) +
      4121 * legendreK (4 * Real.sqrt 5 / 9) ^ 2) / (6 * π) - 1 := by
  rw [a_paper3]

lemma a_paper3_one :
    a_paper3 1 =
      -149 * legendreK (4 * Real.sqrt 5 / 9) - 219 * legendreEc (4 * Real.sqrt 5 / 9) := by
  rw [a_paper3]

lemma a_paper3_two : a_paper3 2 = 1 := by rw [a_paper3]

lemma a_paper3_three :
    a_paper3 3 =
      125 * legendreK (4 * Real.sqrt 5 / 9) - 405 * legendreEc (4 * Real.sqrt 5 / 9) := by
  rw [a_paper3]

/-- For the source `n = 3` coefficients, `abelianIntegral a_paper3 3 (4 / 9) < 0` (`≠ 0`),
refuting the claimed root at `h = 4 / 9` (`u = 1 / 3`). -/
theorem counterexample_sec32_n3 :
    abelianIntegral a_paper3 3 (4 / 9) < 0 ∧ abelianIntegral a_paper3 3 (4 / 9) ≠ 0 := by
  have hh : (0 : ℝ) < 4 / 9 := by norm_num
  have hsqrt : Real.sqrt (1 - (1 / 3 : ℝ) ^ 4) = 4 * Real.sqrt 5 / 9 := by
    rw [show (1 - (1 / 3 : ℝ) ^ 4) = ((4 : ℝ) ^ 2 * 5) / (9 : ℝ) ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hK := KOfZ_eq_two_step_landen (z := 1 / 3) (by norm_num) (by norm_num)
  have hE := EOfZ_eq_two_step_landen (z := 1 / 3) (by norm_num) (by norm_num)
  rw [KOfZ_def, hsqrt] at hK; rw [EOfZ_def, hsqrt] at hE
  norm_num at hK hE
  have hI0 : periodIntegral 0 1 (4 / 9) = -16 * π / 9 := by
    rw [periodIntegral_zero_one_eq hh]; ring
  have hI2 : periodIntegral 2 1 (4 / 9) = -16 * π / 9 := by
    rw [periodIntegral_two_one_eq hh]; ring
  have hI1 : periodIntegral 1 1 (4 / 9) =
      (82 / 27 : ℝ) * legendreK (4 * Real.sqrt 5 / 9) - 6 * legendreEc (4 * Real.sqrt 5 / 9) := by
    rw [periodIntegral_one_one_eq hh, uOfH_four_div_nine, hsqrt]; ring
  have hI3 : periodIntegral 3 1 (4 / 9) =
      -(2 / 9 : ℝ) * legendreK (4 * Real.sqrt 5 / 9) +
        (82 / 9 : ℝ) * legendreEc (4 * Real.sqrt 5 / 9) := by
    rw [periodIntegral_three_one_eq hh, uOfH_four_div_nine, hsqrt]; ring
  have hab : abelianIntegral a_paper3 3 (4 / 9) =
      -(40720 / 3 : ℝ) * legendreK (1 / 4) ^ 2 +
        (178048 / 9 : ℝ) * legendreK (1 / 4) * legendreEc (1 / 4) -
        (22528 / 3 : ℝ) * legendreEc (1 / 4) ^ 2 := by
    rw [abelianIntegral_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [hI0, hI1, hI2, hI3, a_paper3_zero, a_paper3_one, a_paper3_two, a_paper3_three, hK, hE]
    have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi_ne]
    ring
  have hsos : abelianIntegral a_paper3 3 (4 / 9) =
      -(16 / (9 * 7635 : ℝ)) *
        ((7635 * legendreK (1 / 4) - 5564 * legendreEc (1 / 4)) ^ 2 +
          1292144 * legendreEc (1 / 4) ^ 2) := by
    rw [hab]; ring
  have hEpos : 0 < legendreEc (1 / 4) := legendreEc_pos (1 / 4)
  have hneg : abelianIntegral a_paper3 3 (4 / 9) < 0 := by
    rw [hsos]
    have hsq1 : 0 ≤ (7635 * legendreK (1 / 4) - 5564 * legendreEc (1 / 4)) ^ 2 := sq_nonneg _
    have hsq2 : 0 < 1292144 * legendreEc (1 / 4) ^ 2 := by positivity
    nlinarith
  exact ⟨hneg, hneg.ne⟩

end Section32Counterexamples

/-! ### 5. Counterexamples to Source Lemma 3.1 (Singularity and Unbalanced / Exact Degrees) -/

section Lemma31Counterexamples

private lemma eq_elliptic_deriv_coeffs {P Q Pex Qex P₁ Q₁ : Polynomial ℝ}
    (hexact : ∀ z ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 1 (fun w ↦ P.eval w * KOfZ w + Q.eval w * EOfZ w) z =
        (Pex.eval z * KOfZ z + Qex.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1))
    (hclaim : ∀ z ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 1 (fun w ↦ P.eval w * KOfZ w + Q.eval w * EOfZ w) z =
        (P₁.eval z * KOfZ z + Q₁.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1)) :
    P₁ = Pex ∧ Q₁ = Qex := by
  have hlin : ∀ z ∈ Ioo (0 : ℝ) 1,
      (P₁ - Pex).eval z * KOfZ z + (Q₁ - Qex).eval z * EOfZ z = 0 := by
    intro z hz
    have hden : z ^ 1 * (1 - z ^ 4) ^ 1 ≠ 0 := by
      have hz2 : z ^ 2 < 1 := by nlinarith [hz.1, hz.2]
      have hz4 : 1 - z ^ 4 ≠ 0 := by nlinarith [hz2, sq_nonneg z]
      exact mul_ne_zero (by simpa using hz.1.ne') (by simpa using hz4)
    have hEq := (hexact z hz).symm.trans (hclaim z hz)
    have hnum := mul_right_cancel₀ hden ((div_eq_div_iff hden hden).mp hEq)
    simp only [Polynomial.eval_sub]
    linarith
  obtain ⟨hP, hQ⟩ := linearIndependent_KOfZ_EOfZ_poly (P₁ - Pex) (Q₁ - Qex) hlin
  exact ⟨sub_eq_zero.mp hP, sub_eq_zero.mp hQ⟩

/-- Disproof of continuity and differentiability at `z = 0 ∈ (-1, 1)` in source Lemma 3.1:
for nonzero `P = 1`, `Q = 1`, `Ψ(z) = KOfZ z + EOfZ z` diverges to `+∞` as `z → 0⁺` and is not
continuous at `0`. -/
theorem counterexample_lemma31_singularity :
    let P : Polynomial ℝ := 1
    let Q : Polynomial ℝ := 1
    P ≠ 0 ∧ Q ≠ 0 ∧
      Tendsto (fun z ↦ P.eval z * KOfZ z + Q.eval z * EOfZ z) (𝓝[>] 0) atTop ∧
      ¬ ContinuousAt (fun z ↦ P.eval z * KOfZ z + Q.eval z * EOfZ z) 0 := by
  intro P Q
  have hP0 : P ≠ 0 := one_ne_zero
  have hQ0 : Q ≠ 0 := one_ne_zero
  have heq : (fun z : ℝ ↦ P.eval z * KOfZ z + Q.eval z * EOfZ z) =
      fun z ↦ KOfZ z + EOfZ z := by
    ext z; simp [P, Q]
  rw [heq]
  have hdiv : Tendsto (fun z : ℝ ↦ KOfZ z + EOfZ z) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun z ↦ le_add_of_nonneg_right (EOfZ_pos z).le) tendsto_KOfZ_nhdsGT_zero
  refine ⟨hP0, hQ0, hdiv, fun hc ↦ ?_⟩
  exact not_tendsto_nhds_of_tendsto_atTop hdiv (KOfZ 0 + EOfZ 0)
    (hc.tendsto.mono_left nhdsWithin_le_nhds)

/-- Explicit counterexamples refuting the unbalanced degree claim `m + 4l`, `n + 4l` of
Lemma 3.1 (`l = 1`): for `(P, Q) = (1, X^5)` no polynomial `P₁` of degree `≤ 4` satisfies the
identity on `(0, 1)`, and symmetrically for `(P, Q) = (X^5, 1)` no polynomial `Q₁` of degree
`≤ 4` satisfies the identity on `(0, 1)`. -/
theorem counterexample_lemma31_unbalanced :
    (¬ ∃ P₁ Q₁ : Polynomial ℝ,
        P₁.natDegree ≤ (1 : Polynomial ℝ).natDegree + 4 * 1 ∧
        ∀ z ∈ Ioo (0 : ℝ) 1,
          iteratedDeriv 1 (fun w ↦ (1 : Polynomial ℝ).eval w * KOfZ w +
            (Polynomial.X ^ 5 : Polynomial ℝ).eval w * EOfZ w) z =
            (P₁.eval z * KOfZ z + Q₁.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1)) ∧
    (¬ ∃ P₁ Q₁ : Polynomial ℝ,
        Q₁.natDegree ≤ (1 : Polynomial ℝ).natDegree + 4 * 1 ∧
        ∀ z ∈ Ioo (0 : ℝ) 1,
          iteratedDeriv 1 (fun w ↦ (Polynomial.X ^ 5 : Polynomial ℝ).eval w * KOfZ w +
            (1 : Polynomial ℝ).eval w * EOfZ w) z =
            (P₁.eval z * KOfZ z + Q₁.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1)) := by
  constructor
  · rintro ⟨P₁, Q₁, hdeg, hclaim⟩
    let Pex : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 9 + Polynomial.C 2 * Polynomial.X ^ 4
    let Qex : Polynomial ℝ := Polynomial.C (-7) * Polynomial.X ^ 9 +
      Polynomial.C 5 * Polynomial.X ^ 5 - Polynomial.C 2
    have hexact : ∀ z ∈ Ioo (0 : ℝ) 1,
        iteratedDeriv 1 (fun w ↦ (1 : Polynomial ℝ).eval w * KOfZ w +
          (Polynomial.X ^ 5 : Polynomial ℝ).eval w * EOfZ w) z =
          (Pex.eval z * KOfZ z + Qex.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1) := by
      intro z hz
      have hz_sq : z ^ 2 < 1 := by nlinarith [hz.1, hz.2]
      have hz4 : 1 - z ^ 4 ≠ 0 := by nlinarith [hz_sq, sq_nonneg z]
      have hdK := hasDerivAt_KOfZ hz.1.ne' hz_sq
      have hdE := ((hasDerivAt_pow 5 z).mul (hasDerivAt_EOfZ hz_sq))
      have hd : HasDerivAt (fun w ↦ (1 : Polynomial ℝ).eval w * KOfZ w +
            (Polynomial.X ^ 5 : Polynomial ℝ).eval w * EOfZ w)
          ((Pex.eval z * KOfZ z + Qex.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1)) z := by
        have hsum : HasDerivAt (fun w ↦ KOfZ w + w ^ 5 * EOfZ w)
            ((2 * z ^ 4 * KOfZ z - 2 * EOfZ z) / (z * (1 - z ^ 4)) +
              (5 * z ^ 4 * EOfZ z + z ^ 5 * (2 * z ^ 3 * (KOfZ z - EOfZ z) / (1 - z ^ 4)))) z :=
          hdK.add hdE
        refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp)
        simp only [Pex, Qex, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
        field_simp [hz.1.ne', hz4]; ring
      rw [iteratedDeriv_one, hd.deriv]
    have hP_eq : P₁ = Pex := (eq_elliptic_deriv_coeffs hexact hclaim).1
    have h9 : Pex.coeff 9 = 2 := by
      simp [Pex, Polynomial.coeff_X_pow]
    have hle9 : 9 ≤ Pex.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [h9]; norm_num)
    have hdeg1 : (1 : Polynomial ℝ).natDegree = 0 := by simp
    rw [hP_eq, hdeg1] at hdeg
    omega
  · rintro ⟨P₁, Q₁, hdeg, hclaim⟩
    let Pex : Polynomial ℝ := Polynomial.C (-3) * Polynomial.X ^ 9 +
      Polynomial.C 5 * Polynomial.X ^ 5 + Polynomial.C 2 * Polynomial.X ^ 4
    let Qex : Polynomial ℝ := Polynomial.C (-2) * Polynomial.X ^ 5 -
      Polynomial.C 2 * Polynomial.X ^ 4
    have hexact : ∀ z ∈ Ioo (0 : ℝ) 1,
        iteratedDeriv 1 (fun w ↦ (Polynomial.X ^ 5 : Polynomial ℝ).eval w * KOfZ w +
          (1 : Polynomial ℝ).eval w * EOfZ w) z =
          (Pex.eval z * KOfZ z + Qex.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1) := by
      intro z hz
      have hz_sq : z ^ 2 < 1 := by nlinarith [hz.1, hz.2]
      have hz4 : 1 - z ^ 4 ≠ 0 := by nlinarith [hz_sq, sq_nonneg z]
      have hdK := (hasDerivAt_pow 5 z).mul (hasDerivAt_KOfZ hz.1.ne' hz_sq)
      have hdE := hasDerivAt_EOfZ hz_sq
      have hd : HasDerivAt (fun w ↦ (Polynomial.X ^ 5 : Polynomial ℝ).eval w * KOfZ w +
            (1 : Polynomial ℝ).eval w * EOfZ w)
          ((Pex.eval z * KOfZ z + Qex.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1)) z := by
        have hsum : HasDerivAt (fun w ↦ w ^ 5 * KOfZ w + EOfZ w)
            ((5 * z ^ 4 * KOfZ z +
                z ^ 5 * ((2 * z ^ 4 * KOfZ z - 2 * EOfZ z) / (z * (1 - z ^ 4)))) +
              2 * z ^ 3 * (KOfZ z - EOfZ z) / (1 - z ^ 4)) z :=
          hdK.add hdE
        refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp)
        simp only [Pex, Qex, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
        field_simp [hz.1.ne', hz4]; ring
      rw [iteratedDeriv_one, hd.deriv]
    have hQ_eq : Q₁ = Qex := (eq_elliptic_deriv_coeffs hexact hclaim).2
    have h5 : Qex.coeff 5 = -2 := by
      simp [Qex, Polynomial.coeff_X_pow]
    have hle5 : 5 ≤ Qex.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [h5]; norm_num)
    have hdeg1 : (1 : Polynomial ℝ).natDegree = 0 := by simp
    rw [hQ_eq, hdeg1] at hdeg
    omega

/-- Explicit counterexample refuting exact degree equality `Q₁.natDegree = Q.natDegree + 4 * l`
for balanced nonzero polynomials `P = 1 - X^4` (`natDegree = 4`) and `Q = 1` (`natDegree = 0`) at
`l = 1`, where genuine cancellation drops `Q₁ = C (-2) ≠ 0` to `natDegree = 0 ≠ 0 + 4 * 1`. -/
theorem counterexample_lemma31_exact_degree :
    let P : Polynomial ℝ := 1 - Polynomial.X ^ 4
    let Q : Polynomial ℝ := 1
    P ≠ 0 ∧ Q ≠ 0 ∧ Q.natDegree ≤ P.natDegree ∧ P.natDegree ≤ Q.natDegree + 4 ∧
      ¬ ∃ P₁ Q₁ : Polynomial ℝ,
        Q₁.natDegree = Q.natDegree + 4 * 1 ∧
        ∀ z ∈ Ioo (0 : ℝ) 1,
          iteratedDeriv 1 (fun w ↦ P.eval w * KOfZ w + Q.eval w * EOfZ w) z =
            (P₁.eval z * KOfZ z + Q₁.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1) := by
  intro P Q
  have hP4 : P.coeff 4 = -1 := by simp [P, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP4
  have hQ0 : Q ≠ 0 := one_ne_zero
  have hP_deg : P.natDegree = 4 := by
    have hle : P.natDegree ≤ 4 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hge : 4 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hP4]; norm_num)
    omega
  have hQ_deg : Q.natDegree = 0 := Polynomial.natDegree_one
  refine ⟨hP0, hQ0, by omega, by omega, ?_⟩
  rintro ⟨P₁, Q₁, hdeg, hclaim⟩
  let Pex : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 8
  let Qex : Polynomial ℝ := Polynomial.C (-2)
  have hexact : ∀ z ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 1 (fun w ↦ P.eval w * KOfZ w + Q.eval w * EOfZ w) z =
        (Pex.eval z * KOfZ z + Qex.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1) := by
    intro z hz
    have hz_sq : z ^ 2 < 1 := by nlinarith [hz.1, hz.2]
    have hz4 : 1 - z ^ 4 ≠ 0 := by nlinarith [hz_sq, sq_nonneg z]
    have hdP : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 4) (-(4 * z ^ 3)) z := by
      simpa using (hasDerivAt_pow 4 z).const_sub 1
    have hd : HasDerivAt (fun w ↦ P.eval w * KOfZ w + Q.eval w * EOfZ w)
        ((Pex.eval z * KOfZ z + Qex.eval z * EOfZ z) / (z ^ 1 * (1 - z ^ 4) ^ 1)) z := by
      have hsum : HasDerivAt (fun w ↦ (1 - w ^ 4) * KOfZ w + EOfZ w)
          ((-(4 * z ^ 3) * KOfZ z +
              (1 - z ^ 4) * ((2 * z ^ 4 * KOfZ z - 2 * EOfZ z) / (z * (1 - z ^ 4)))) +
            2 * z ^ 3 * (KOfZ z - EOfZ z) / (1 - z ^ 4)) z :=
        (hdP.mul (hasDerivAt_KOfZ hz.1.ne' hz_sq)).add (hasDerivAt_EOfZ hz_sq)
      refine (hsum.congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp [P, Q])
      simp only [Pex, Qex, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      field_simp [hz.1.ne', hz4]; ring
    rw [iteratedDeriv_one, hd.deriv]
  have hQ_eq : Q₁ = Qex := (eq_elliptic_deriv_coeffs hexact hclaim).2
  have hQex_deg : Qex.natDegree = 0 := Polynomial.natDegree_C (-2)
  rw [hQ_eq, hQex_deg, hQ_deg] at hdeg
  omega

end Lemma31Counterexamples

end Papers.arxiv_2503_09004
