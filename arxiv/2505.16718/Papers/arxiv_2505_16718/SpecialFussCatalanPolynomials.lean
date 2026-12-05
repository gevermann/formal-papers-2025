module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2505_16718.DOrthogonalPolynomials
public import Papers.arxiv_2505_16718.FussCatalanMatrices

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Special $(r - 1)$-Orthogonal Fuss–Catalan Polynomials (Section 4)

This module formalizes Section 4 of Paul Barry, *$d$-orthogonal polynomials, Fuss-Catalan matrices
and lattice paths* (`arXiv:2505.16718v1`), under standard Lean axioms, together with the
compiling counterexample witness for the sign/exponent erratum in Section 3 (`lines 267–279`, also
reflected in Section 4 `lines 387–396`).

## Main declarations

- **General `(r - 1)`-orthogonal Fuss–Catalan polynomials (`r : ℤ`, `r ≥ 1`)**:
  `Papers.arxiv_2505_16718.fussCatalanPoly`,
  `Papers.arxiv_2505_16718.polyCoeffMatrix_fussCatalanPoly`,
  `Papers.arxiv_2505_16718.isMonicGradedSeq_fussCatalanPoly`,
  `Papers.arxiv_2505_16718.momentMatrix_fussCatalanPoly`,
  `Papers.arxiv_2505_16718.productionMatrix_momentMatrix_fussCatalanPoly`,
  `Papers.arxiv_2505_16718.nat_raneyCatalan_eq_choose_div`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_natCast_add_eq`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_natCast_eq_dOrthRecSeq`.
- **Example `r = 1` (Pascal / inverse binomial)**:
  `Papers.arxiv_2505_16718.preFussCatalanRiordan_one_eq_pascal`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_one_eq_X_sub_one_pow`,
  `Papers.arxiv_2505_16718.invPreFussCatalanRiordan_one_entry`.
- **Example `r = 2` (Catalan moment matrix, formal and real radical closed forms, `1`-orthogonal
  polynomials)**:
  `Papers.arxiv_2505_16718.two_mul_X_mul_fussCatalanSeries_two`,
  `Papers.arxiv_2505_16718.summable_catalan_mul_pow`,
  `Papers.arxiv_2505_16718.two_mul_tsum_catalan_mul_pow`,
  `Papers.arxiv_2505_16718.tsum_catalan_mul_pow_eq`,
  `Papers.arxiv_2505_16718.preFussCatalanRiordan_two_tables`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_two_eq_dOrthOneSeq`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_two_recurrence`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_two_initial`.
- **Example `r = 3` (ternary moment matrix, real trigonometric formula, `2`-orthogonal
  polynomials, and Section 3/4 erratum witness)**:
  `Papers.arxiv_2505_16718.coeff_fussCatalanSeries_three`,
  `Papers.arxiv_2505_16718.summable_ternary_mul_pow`,
  `Papers.arxiv_2505_16718.tsum_ternary_mul_pow_eq_one_add`,
  `Papers.arxiv_2505_16718.tsum_ternary_mul_pow_eq_trig`,
  `Papers.arxiv_2505_16718.preFussCatalanRiordan_three_table`,
  `Papers.arxiv_2505_16718.erratum_lines_267_279_int`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_three_eq_dOrthTwoSeq`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_three_recurrence`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_three_initial`.
- **Example `r = 4` (quaternary moment matrix and `3`-orthogonal polynomials)**:
  `Papers.arxiv_2505_16718.coeff_fussCatalanSeries_four`,
  `Papers.arxiv_2505_16718.preFussCatalanRiordan_four_tables`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_four_eq_dOrthThreeSeq`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_four_recurrence`,
  `Papers.arxiv_2505_16718.fussCatalanPoly_four_initial`.

## Source correspondence

- Section 3 (`lines 267–279`) & Section 4 (`lines 387–396`): `erratum_lines_267_279_int`.
- Section 4, `lines 340–342`: `fussCatalanPoly`, `polyCoeffMatrix_fussCatalanPoly`,
  `momentMatrix_fussCatalanPoly`, `productionMatrix_momentMatrix_fussCatalanPoly`,
  `fussCatalanPoly_natCast_add_eq`, `fussCatalanPoly_natCast_eq_dOrthRecSeq`.
- Section 4, `line 343` (`r = 1`): `preFussCatalanRiordan_one_eq_pascal`,
  `fussCatalanPoly_one_eq_X_sub_one_pow`, `invPreFussCatalanRiordan_one_entry`.
- Section 4, `lines 345–370` (`r = 2`): `two_mul_X_mul_fussCatalanSeries_two`,
  `summable_catalan_mul_pow`, `two_mul_tsum_catalan_mul_pow`, `tsum_catalan_mul_pow_eq`,
  `preFussCatalanRiordan_two_tables`, `fussCatalanPoly_two_eq_dOrthOneSeq`,
  `fussCatalanPoly_two_recurrence`, `fussCatalanPoly_two_initial`.
- Section 4, `lines 371–400` (`r = 3`): `coeff_fussCatalanSeries_three`,
  `summable_ternary_mul_pow`, `tsum_ternary_mul_pow_eq_one_add`, `tsum_ternary_mul_pow_eq_trig`,
  `preFussCatalanRiordan_three_table`, `fussCatalanPoly_three_eq_dOrthTwoSeq`,
  `fussCatalanPoly_three_recurrence`, `fussCatalanPoly_three_initial`.
- Section 4, `lines 401–428` (`r = 4`): `coeff_fussCatalanSeries_four`,
  `preFussCatalanRiordan_four_tables`, `fussCatalanPoly_four_eq_dOrthThreeSeq`,
  `fussCatalanPoly_four_recurrence`, `fussCatalanPoly_four_initial`.

## Formalization Notes

- In Section 3 (`lines 267–279`), the text writes $Z(x) = (1 - x)^4$ and $A(x) = (1 + x)^3$ for the
  $r = 3$ production matrix whose $7 \times 7$ leading principal submatrix is printed on
  `lines 270–279` (and repeated on `lines 387–396`). The displayed $7 \times 7$ production matrix is
  the production matrix of `(preFussCatalanRiordan ℤ 3).toMatrix` (moment matrix of the $r = 3$
  family), which has $Z(x) = (1 + x)^2$ and $A(x) = (1 + x)^3$; the Bell array
  `fussCatalanRiordan ℤ 3` has $A(x) = g_2(x)$, while `preFussCatalanRiordan ℤ 3` has
  $Z(x) = (1 + x)^2 \neq (1 - x)^4$. Witnessed in `erratum_lines_267_279_int`.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-! ### 1. Special `(r - 1)`-Orthogonal Fuss–Catalan Polynomials for All `r` -/

section GeneralFussCatalanPoly

private theorem coeff_finset_sum' {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem ps_coeff_cubic' {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C c₀ + PowerSeries.C c₁ * PowerSeries.X +
        PowerSeries.C c₂ * PowerSeries.X ^ 2 + PowerSeries.C c₃ * PowerSeries.X ^ 3) =
      if k = 0 then c₀ else if k = 1 then c₁ else if k = 2 then c₂
      else if k = 3 then c₃ else 0 := by
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, PowerSeries.coeff_C]
  rcases k with _ | _ | _ | _ | k <;> simp

private theorem ps_coeff_quartic' {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ c₄ : R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C c₀ + PowerSeries.C c₁ * PowerSeries.X +
        PowerSeries.C c₂ * PowerSeries.X ^ 2 + PowerSeries.C c₃ * PowerSeries.X ^ 3 +
        PowerSeries.C c₄ * PowerSeries.X ^ 4) =
      if k = 0 then c₀ else if k = 1 then c₁ else if k = 2 then c₂
      else if k = 3 then c₃ else if k = 4 then c₄ else 0 := by
  rw [map_add, ps_coeff_cubic', PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | k <;> simp

private theorem productionMatrix_congr {R : Type*} [CommRing R] {M₁ M₂ : Matrix ℕ ℕ R}
    (hM : M₁ = M₂) (hLT₁ : M₁.IsLowerTriangular) (hd₁ : ∀ n, IsUnit (M₁ n n))
    (hLT₂ : M₂.IsLowerTriangular) (hd₂ : ∀ n, IsUnit (M₂ n n)) :
    productionMatrix M₁ hLT₁ hd₁ = productionMatrix M₂ hLT₂ hd₂ := by
  subst hM; rfl

/-- The special `(r - 1)`-orthogonal polynomial sequence whose
coefficient matrix is `invPreFussCatalanRiordan R r = ((1 + X)⁻¹, X * (1 + X)⁻ʳ)` and whose
moment matrix is `preFussCatalanRiordan R r = (g_r(X), X * g_r(X)ʳ)`. -/
noncomputable def fussCatalanPoly (R : Type*) [CommRing R] (r : ℤ) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((invPreFussCatalanRiordan R r).entry n k) * Polynomial.X ^ k

/-- Unfolding formula for `fussCatalanPoly`. -/
theorem fussCatalanPoly_def (R : Type*) [CommRing R] (r : ℤ) (n : ℕ) :
    fussCatalanPoly R r n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((invPreFussCatalanRiordan R r).entry n k) * Polynomial.X ^ k := rfl

/-- Coefficient extraction for `fussCatalanPoly`: for all `n, k : ℕ`,
`(fussCatalanPoly R r n).coeff k = (invPreFussCatalanRiordan R r).entry n k`. -/
@[simp, grind =]
theorem coeff_fussCatalanPoly (R : Type*) [CommRing R] (r : ℤ) (n k : ℕ) :
    (fussCatalanPoly R r n).coeff k = (invPreFussCatalanRiordan R r).entry n k := by
  rw [fussCatalanPoly_def, coeff_finset_sum']
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; rw [ite_eq_right hbk.symm]
    · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
  · rw [(invPreFussCatalanRiordan R r).entry_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [ite_eq_right (by omega)]

/-- `polyCoeffMatrix (fussCatalanPoly R r)` equals `(invPreFussCatalanRiordan R r).toMatrix`. -/
theorem polyCoeffMatrix_fussCatalanPoly (R : Type*) [CommRing R] (r : ℤ) :
    polyCoeffMatrix (fussCatalanPoly R r) = (invPreFussCatalanRiordan R r).toMatrix := by
  ext n k; simp [polyCoeffMatrix_apply]

/-- Every `fussCatalanPoly R r` is monic degree-graded. -/
theorem isMonicGradedSeq_fussCatalanPoly (R : Type*) [CommRing R] (r : ℤ) :
    IsMonicGradedSeq (fussCatalanPoly R r) := by
  intro n
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [coeff_fussCatalanPoly, Combinatorics.RiordanArray.entry_diag,
      invPreFussCatalanRiordan_g, invPreFussCatalanRiordan_f,
      PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_zpow_oneAddXUnit]
    simp
  · rw [coeff_fussCatalanPoly, (invPreFussCatalanRiordan R r).entry_eq_zero_of_lt hk]

/-- The moment matrix of `fussCatalanPoly R r` equals `(preFussCatalanRiordan R r).toMatrix`. -/
theorem momentMatrix_fussCatalanPoly (R : Type*) [CommRing R] (r : ℤ) :
    momentMatrix (fussCatalanPoly R r) (isMonicGradedSeq_fussCatalanPoly R r) =
      (preFussCatalanRiordan R r).toMatrix := by
  have hmul :
      (polyCoeffMatrix (fussCatalanPoly R r)).ltMul (preFussCatalanRiordan R r).toMatrix = 1 := by
    rw [polyCoeffMatrix_fussCatalanPoly, ← Combinatorics.RiordanArray.toMatrix_mul,
      invPreFussCatalanRiordan_mul_preFussCatalanRiordan, Combinatorics.RiordanArray.toMatrix_one]
  exact (eq_ltInv_of_ltMul_eq_one
    (isMonicGradedSeq_fussCatalanPoly R r).isLowerTriangular_polyCoeffMatrix
    (isMonicGradedSeq_fussCatalanPoly R r).isUnit_polyCoeffMatrix_diag hmul).symm

/-- The production matrix of the moment matrix of `fussCatalanPoly R r` equals the production
matrix of `(preFussCatalanRiordan R r).toMatrix`. -/
theorem productionMatrix_momentMatrix_fussCatalanPoly (R : Type*) [CommRing R] (r : ℤ) :
    productionMatrix
        (momentMatrix (fussCatalanPoly R r) (isMonicGradedSeq_fussCatalanPoly R r))
        (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) =
      productionMatrix (preFussCatalanRiordan R r).toMatrix
        (preFussCatalanRiordan R r).isLowerTriangular_toMatrix
        (preFussCatalanRiordan R r).isUnit_entry_diag :=
  productionMatrix_congr (momentMatrix_fussCatalanPoly R r) _ _ _ _

/-- Closed-form entry formula for `(invPreFussCatalanRiordan R r).entry n k` in terms of
`genBinomInt`: `[X^n] ((1 + X)⁻¹ * (X (1 + X)⁻ʳ)^k) = genBinomInt (-(r * k + 1)) (n - k)`. -/
theorem invPreFussCatalanRiordan_entry_eq_genBinomInt (R : Type*) [CommRing R] (r : ℤ)
    (n k : ℕ) :
    (invPreFussCatalanRiordan R r).entry n k =
      if k ≤ n then (genBinomInt (-(r * (k : ℤ) + 1)) (n - k) : R) else 0 := by
  split_ifs with hkn
  · have hpow :
        (((oneAddXUnit R)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
          (PowerSeries.X * ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧)) ^ k =
            PowerSeries.X ^ k *
              ((oneAddXUnit R ^ (-(r * (k : ℤ) + 1)) : R⟦X⟧ˣ) : R⟦X⟧) := by
      rw [mul_pow, mul_left_comm, ← Units.val_pow_eq_pow_val, ← zpow_neg_one, ← zpow_natCast _ k,
        ← zpow_mul, ← Units.val_mul, ← zpow_add]
      congr 3; ring
    rw [Combinatorics.RiordanArray.entry_def, invPreFussCatalanRiordan_g,
      invPreFussCatalanRiordan_f, hpow, PowerSeries.coeff_X_pow_mul', ite_eq_left hkn,
      coeff_zpow_oneAddXUnit]
  · exact (invPreFussCatalanRiordan R r).entry_eq_zero_of_lt (Nat.lt_of_not_ge hkn)

/-- Exact integer quotient formula for `genBinomInt N k`. -/
theorem genBinomInt_eq_div (N : ℤ) (k : ℕ) :
    genBinomInt N k = (∏ j ∈ Finset.range k, (N - (j : ℤ))) / (k.factorial : ℤ) := by
  have hk : (k.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact (Int.ediv_eq_of_eq_mul_right hk (factorial_mul_genBinomInt N k).symm).symm

/-- For every `m ≥ 1` and `n : ℕ`, `Nat.raneyCatalan m n = (m * n).choose n / ((m - 1) * n + 1)`.
-/
theorem nat_raneyCatalan_eq_choose_div {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Nat.raneyCatalan m n = (m * n).choose n / ((m - 1) * n + 1) := by
  have h1 := preFussCatalanRiordan_entry_natCast ℤ hm n 0
  rw [Combinatorics.RiordanArray.entry_def, pow_zero, mul_one, preFussCatalanRiordan_g,
    show (m : ℤ) = ((m : ℕ) : ℤ) from rfl, fussCatalanSeries_natCast ℤ m,
    PowerSeries.coeff_map, Nat.coe_castRingHom, PowerSeries.coeff_raneyCatalanSeries] at h1
  simpa only [Nat.zero_le, ↓reduceIte, mul_zero, zero_add, one_mul, Nat.sub_zero,
    Nat.cast_inj] using h1

/-- **General `(r - 1)`-orthogonality recurrence:** for every integer
`m ≥ 1` and every `n : ℕ`, `fussCatalanPoly R (m : ℤ)` satisfies the `(m + 1)`-term
constant-coefficient recurrence
`P_{n + m} = (X - m) * P_{n + m - 1} - ∑_{j=0}^{m-2} choose(m, j + 2) * P_{n + m - 2 - j}`. -/
theorem fussCatalanPoly_natCast_add_eq (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    fussCatalanPoly R (m : ℤ) (n + m) =
      (Polynomial.X - Polynomial.C (m : R)) * fussCatalanPoly R (m : ℤ) (n + m - 1) -
        ∑ j : Fin (m - 1),
          Polynomial.C ((m.choose (j.1 + 2) : R)) *
            fussCatalanPoly R (m : ℤ) (n + m - 2 - j.1) := by
  let P := fussCatalanPoly R (m : ℤ)
  have hP := isMonicGradedSeq_fussCatalanPoly R (m : ℤ)
  have hX := X_mul_eq_sum_productionMatrix_momentMatrix P hP (n + m - 1)
  simp only [Polynomial.smul_eq_C_mul] at hX
  have hprod :
      ∀ a b : ℕ,
        productionMatrix (momentMatrix P hP) (isLowerTriangular_momentMatrix _ _)
            (isUnit_momentMatrix_diag _ _) a b =
          match b with
          | 0 => ((m - 1).choose a : R)
          | k + 1 => if k ≤ a then (m.choose (a - k) : R) else 0 := by
    intro a b
    have h1 := congrFun (congrFun (productionMatrix_momentMatrix_fussCatalanPoly R (m : ℤ)) a) b
    change productionMatrix (momentMatrix P hP) _ _ a b =
      productionMatrix (preFussCatalanRiordan R (m : ℤ)).toMatrix _ _ a b at h1
    rw [h1]
    exact productionMatrix_preFussCatalanRiordan_natCast R hm a b
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [Nat.add_sub_cancel, Nat.cast_one] at hX ⊢
    rw [Finset.sum_range_succ, hprod n (n + 1)] at hX
    dsimp only at hX
    rw [ite_eq_left (le_refl _), Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, map_one,
      one_mul, Finset.sum_range_succ] at hX
    have hnn :
        productionMatrix (momentMatrix P hP) (isLowerTriangular_momentMatrix _ _)
            (isUnit_momentMatrix_diag _ _) n n = 1 := by
      rw [hprod n n]
      cases n with
      | zero => simp
      | succ n' => simp
    have htail :
        ∑ j ∈ Finset.range n,
            Polynomial.C (productionMatrix (momentMatrix P hP)
              (isLowerTriangular_momentMatrix _ _)
              (isUnit_momentMatrix_diag _ _) n j) * P j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [hprod n j]
      cases j with
      | zero =>
        simp [Nat.choose_eq_zero_of_lt (by omega : 0 < n)]
      | succ k =>
        dsimp only
        rw [ite_eq_left (by omega : k ≤ n),
          Nat.choose_eq_zero_of_lt (by omega : 1 < n - k), Nat.cast_zero, map_zero, zero_mul]
    rw [hnn, map_one, one_mul, htail, zero_add] at hX
    change Polynomial.X * fussCatalanPoly R 1 n =
      fussCatalanPoly R 1 n + fussCatalanPoly R 1 (n + 1) at hX
    calc
      fussCatalanPoly R 1 (n + 1)
        = Polynomial.X * fussCatalanPoly R 1 n - fussCatalanPoly R 1 n := by
            linear_combination -hX
      _ = (Polynomial.X - Polynomial.C 1) * fussCatalanPoly R 1 n := by
            simp only [map_one]; ring
      _ = (Polynomial.X - Polynomial.C 1) * fussCatalanPoly R 1 n -
            ∑ j : Fin (1 - 1), Polynomial.C ((Nat.choose 1 (j.1 + 2) : R)) *
              fussCatalanPoly R 1 (n + 1 - 2 - j.1) := by simp
  · have hm2 : 2 ≤ m := by omega
    let N := n + m - 1
    have hN : N + 1 = n + m := by omega
    have hN1 : 1 ≤ N := by omega
    change Polynomial.X * P N =
      ∑ j ∈ Finset.range (N + 2),
        Polynomial.C (productionMatrix (momentMatrix P hP)
          (isLowerTriangular_momentMatrix _ _)
          (isUnit_momentMatrix_diag _ _) N j) * P j at hX
    rw [Finset.sum_range_succ, hprod N (N + 1)] at hX
    dsimp only at hX
    rw [ite_eq_left (le_refl _), Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, map_one,
      one_mul, Finset.sum_range_succ, hN] at hX
    have hlead :
        productionMatrix (momentMatrix P hP) (isLowerTriangular_momentMatrix _ _)
            (isUnit_momentMatrix_diag _ _) N N = (m : R) := by
      rw [show N = (N - 1) + 1 by omega, hprod ((N - 1) + 1) ((N - 1) + 1)]
      dsimp only
      rw [ite_eq_left (by omega : N - 1 ≤ N - 1 + 1),
        show (N - 1) + 1 - (N - 1) = 1 by omega, Nat.choose_one_right]
    rw [hlead] at hX
    have htail :
        ∑ j ∈ Finset.range N,
            Polynomial.C (productionMatrix (momentMatrix P hP)
              (isLowerTriangular_momentMatrix _ _)
              (isUnit_momentMatrix_diag _ _) N j) * P j =
          ∑ j : Fin (m - 1),
            Polynomial.C ((m.choose (j.1 + 2) : R)) * P (n + m - 2 - j.1) := by
      have hsum_tail :
          ∑ j ∈ Finset.range N,
              Polynomial.C (productionMatrix (momentMatrix P hP)
                (isLowerTriangular_momentMatrix _ _)
                (isUnit_momentMatrix_diag _ _) N j) * P j =
            ∑ s ∈ Finset.range (m - 1),
              Polynomial.C ((m.choose (m - s) : R)) * P (n + s) := by
        cases n with
        | zero =>
          have hNm : N = m - 1 := by omega
          rw [hNm]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hslt : s < m - 1 := Finset.mem_range.mp hs
          rw [hprod (m - 1) s, zero_add]
          cases s with
          | zero => rw [Nat.choose_self, Nat.sub_zero, Nat.choose_self, Nat.cast_one]
          | succ k =>
            dsimp only
            rw [ite_eq_left (by omega : k ≤ m - 1), show m - 1 - k = m - (k + 1) by omega]
        | succ n' =>
          have hNsplit : N = (n' + 1) + (m - 1) := by omega
          rw [hNsplit, Finset.sum_range_add]
          have hz :
              ∑ j ∈ Finset.range (n' + 1),
                  Polynomial.C (productionMatrix (momentMatrix P hP)
                    (isLowerTriangular_momentMatrix _ _)
                    (isUnit_momentMatrix_diag _ _) ((n' + 1) + (m - 1)) j) * P j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjlt : j < n' + 1 := Finset.mem_range.mp hj
            rw [hprod ((n' + 1) + (m - 1)) j]
            cases j with
            | zero =>
              rw [Nat.choose_eq_zero_of_lt (by omega : m - 1 < (n' + 1) + (m - 1)),
                Nat.cast_zero, map_zero, zero_mul]
            | succ k =>
              dsimp only
              rw [ite_eq_left (by omega : k ≤ (n' + 1) + (m - 1)),
                Nat.choose_eq_zero_of_lt (by omega : m < (n' + 1) + (m - 1) - k),
                Nat.cast_zero, map_zero, zero_mul]
          rw [hz, zero_add]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hslt : s < m - 1 := Finset.mem_range.mp hs
          rw [show n' + 1 + s = (n' + s) + 1 by omega,
            hprod ((n' + 1) + (m - 1)) ((n' + s) + 1)]
          dsimp only
          rw [ite_eq_left (by omega : n' + s ≤ (n' + 1) + (m - 1)),
            show (n' + 1) + (m - 1) - (n' + s) = m - s by omega]
      rw [hsum_tail, Fin.sum_univ_eq_sum_range
        (fun j ↦ Polynomial.C ((m.choose (j + 2) : R)) * P (n + m - 2 - j)) (m - 1),
        ← Finset.sum_range_reflect
          (fun s ↦ Polynomial.C ((m.choose (m - s) : R)) * P (n + s)) (m - 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m - 1 := Finset.mem_range.mp hj
      rw [show m - (m - 1 - 1 - j) = j + 2 by omega,
        show n + (m - 1 - 1 - j) = n + m - 2 - j by omega]
    rw [htail] at hX
    dsimp only [N] at hX
    calc
      fussCatalanPoly R (m : ℤ) (n + m)
        = Polynomial.X * P (n + m - 1) - Polynomial.C (m : R) * P (n + m - 1) -
            ∑ j : Fin (m - 1), Polynomial.C ((m.choose (j.1 + 2) : R)) * P (n + m - 2 - j.1) := by
            linear_combination -hX
      _ = (Polynomial.X - Polynomial.C (m : R)) * P (n + m - 1) -
            ∑ j : Fin (m - 1), Polynomial.C ((m.choose (j.1 + 2) : R)) * P (n + m - 2 - j.1) := by
            ring

/-- For every `m ≥ 1`, `fussCatalanPoly R (m : ℤ)` agrees with the general constant-coefficient
recurrence sequence `dOrthRecSeq (m - 1)` with recurrence coefficients `choose m (i + 1)` and
initial polynomials `fussCatalanPoly R (m : ℤ) i`. -/
theorem fussCatalanPoly_natCast_eq_dOrthRecSeq (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    fussCatalanPoly R (m : ℤ) =
      dOrthRecSeq (m - 1) (fun i ↦ (m.choose (i.1 + 1) : R))
        (fun i ↦ fussCatalanPoly R (m : ℤ) i.1) := by
  ext n : 1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < (m - 1) + 1
    · rw [dOrthRecSeq_of_lt (m - 1) _ _ hn]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + (m - 1) + 1 := ⟨n - ((m - 1) + 1), by omega⟩
      rw [dOrthRecSeq_add_succ (m - 1)]
      have hrec := fussCatalanPoly_natCast_add_eq R hm k
      have hk : k + (m - 1) + 1 = k + m := by omega
      rw [hk] at *
      rw [hrec]
      have hc0 : (m.choose ((⟨0, hm⟩ : Fin m).1 + 1) : R) = (m : R) := by simp
      have h0eq : (0 : Fin ((m - 1) + 1)).1 = (⟨0, hm⟩ : Fin m).1 := rfl
      have hm1 : k + m - 1 = k + (m - 1) := by omega
      rw [h0eq, hc0, hm1, ih (k + (m - 1)) (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih (k + m - 2 - j.1) (by omega),
        show k + (m - 1) - 1 - j.1 = k + m - 2 - j.1 by omega, Fin.val_succ]

end GeneralFussCatalanPoly

/-! ### 2. Example `r = 1`: Binomial Moment Matrix and Inverse Binomial Polynomials -/

section ExampleOne

/-- At `r = 1`, the moment matrix `preFussCatalanRiordan R 1` is Pascal's binomial matrix
`((n.choose k : R))`. -/
theorem preFussCatalanRiordan_one_eq_pascal (R : Type*) [CommRing R] (n k : ℕ) :
    (preFussCatalanRiordan R 1).entry n k = (n.choose k : R) := by
  have h := preFussCatalanRiordan_entry_natCast R (r := 1) (by decide) n k
  rw [Nat.cast_one] at h
  rw [h]
  split_ifs with hkn
  · simp [Nat.choose_symm hkn]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]

/-- At `r = 1`, `fussCatalanPoly R 1 n = (Polynomial.X - 1) ^ n`. -/
theorem fussCatalanPoly_one_eq_X_sub_one_pow (R : Type*) [CommRing R] (n : ℕ) :
    fussCatalanPoly R 1 n = (Polynomial.X - 1) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, fussCatalanPoly_def, Finset.range_one, Finset.sum_singleton]
    simp
  | succ n ih =>
    have hrec := fussCatalanPoly_natCast_add_eq R (m := 1) (by decide) n
    simp only [Nat.cast_one, map_one, Nat.add_sub_cancel] at hrec
    rw [hrec, ih, pow_succ']
    simp

/-- At `r = 1`, the coefficient matrix `invPreFussCatalanRiordan R 1` is the inverse binomial
matrix `((-1)^(n - k) * n.choose k)`. -/
theorem invPreFussCatalanRiordan_one_entry (R : Type*) [CommRing R] (n k : ℕ) :
    (invPreFussCatalanRiordan R 1).entry n k = (-1 : R) ^ (n - k) * (n.choose k : R) := by
  rw [← coeff_fussCatalanPoly, fussCatalanPoly_one_eq_X_sub_one_pow,
    sub_eq_add_neg, ← Polynomial.C_1, ← Polynomial.C_neg,
    Polynomial.coeff_X_add_C_pow]

end ExampleOne

/-! ### 3. Example `r = 2`: Catalan Numbers, Radical Closed Form, and `1`-Orthogonal Polynomials -/

section ExampleTwo

/-- At `r = 2`, the production series of `preFussCatalanRiordan R 2` are `A(X) = (1 + X)^2` and
`Z(X) = 1 + X`. -/
theorem aSeries_and_zSeries_preFussCatalanRiordan_two (R : Type*) [CommRing R] :
    (preFussCatalanRiordan R 2).aSeries = (1 + PowerSeries.X) ^ 2 ∧
      (preFussCatalanRiordan R 2).zSeries (isNormalized_preFussCatalanRiordan R 2) =
        1 + PowerSeries.X := by
  refine ⟨?_, ?_⟩
  · rw [aSeries_preFussCatalanRiordan, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      zpow_natCast, Units.val_pow_eq_pow_val, val_oneAddXUnit]
  · rw [zSeries_preFussCatalanRiordan, show (2 : ℤ) - 1 = 1 from rfl, zpow_one, val_oneAddXUnit]

/-- Formal power-series radical identity `2 * X * g_2(X) = 1 - sqrt(1 - 4 X)` over any commutative
ring in which `2` is invertible. -/
theorem two_mul_X_mul_fussCatalanSeries_two (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X * fussCatalanSeries R 2 =
      1 - PowerSeries.posSqrt (1 - 4 * PowerSeries.X) := by
  rw [fussCatalanSeries_two, PowerSeries.posSqrt_one_sub_four_mul_X]
  ring

private theorem sum_range_cauchy_le_mul {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), u k * v (n - k)) ≤
      (∑ i ∈ Finset.range N, u i) * (∑ j ∈ Finset.range N, v j) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S := (Finset.range N).sigma (fun n ↦ Finset.range (n + 1))
  let f : (n : ℕ) × ℕ → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
  have hsigma :
      ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), u k * v (n - k)) =
        ∑ p ∈ S, u (f p).1 * v (f p).2 := by
    rw [Finset.sum_sigma']
  have hinj : Set.InjOn f (S : Set ((n : ℕ) × ℕ)) := by
    intro a ha b hb hab
    rcases Finset.mem_sigma.mp ha with ⟨_, ha2⟩
    rcases Finset.mem_sigma.mp hb with ⟨_, hb2⟩
    have hak : a.2 ≤ a.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    have hbk : b.2 ≤ b.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb2)
    have h1 : a.2 = b.2 := congrArg Prod.fst hab
    have h2 : a.1 - a.2 = b.1 - b.2 := congrArg Prod.snd hab
    have ha1 : a.1 = b.1 := by omega
    exact Sigma.ext ha1 (heq_of_eq h1)
  have him : S.image f ⊆ Finset.range N ×ˢ Finset.range N := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    have hn : p.1 < N := Finset.mem_range.mp hp1
    have hk : p.2 < p.1 + 1 := Finset.mem_range.mp hp2
    dsimp [f]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [hsigma, ← Finset.sum_image (f := fun q : ℕ × ℕ ↦ u q.1 * v q.2) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg him (fun q _ _ ↦ mul_nonneg (hu q.1) (hv q.2))

private theorem coeff_fussCatalanSeries_real_nonneg (r : ℕ) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (fussCatalanSeries ℝ (r : ℤ)) := by
  rw [fussCatalanSeries_natCast, PowerSeries.coeff_map, Nat.coe_castRingHom,
    PowerSeries.coeff_raneyCatalanSeries]
  exact Nat.cast_nonneg _

private theorem partialSum_catalan_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) (N : ℕ) :
    ∑ n ∈ Finset.range N, (catalan n : ℝ) * x ^ n ≤ 2 := by
  let G : ℝ⟦X⟧ := fussCatalanSeries ℝ 2
  have ha_eq : ∀ n : ℕ, (catalan n : ℝ) = PowerSeries.coeff n G := fun n ↦ by
    simp [G, fussCatalanSeries_two]
  have hGe : G = 1 + PowerSeries.X * G ^ 2 := by
    simpa [G] using fussCatalanSeries_eq ℝ 2
  have hw2 : ∀ n : ℕ, PowerSeries.coeff (n + 1) G * x ^ (n + 1) =
      x * ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.coeff k G * x ^ k) * (PowerSeries.coeff (n - k) G * x ^ (n - k)) := by
    intro n
    have hcoeff : PowerSeries.coeff (n + 1) G =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k G * PowerSeries.coeff (n - k) G := by
      conv_lhs => rw [hGe]
      rw [map_add, PowerSeries.coeff_one, ite_eq_right n.succ_ne_zero, zero_add,
        PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ PowerSeries.coeff a G * PowerSeries.coeff b G) n]
    rw [hcoeff, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : x ^ (n + 1) = x * (x ^ k * x ^ (n - k)) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn, pow_succ']
    rw [hpow]; ring
  simp_rw [ha_eq]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ', pow_zero, mul_one, coeff_zero_fussCatalanSeries]
    simp_rw [hw2]
    rw [← Finset.mul_sum]
    have hcau := sum_range_cauchy_le_mul
      (u := fun k ↦ PowerSeries.coeff k G * x ^ k)
      (v := fun k ↦ PowerSeries.coeff k G * x ^ k)
      (fun k ↦ mul_nonneg (coeff_fussCatalanSeries_real_nonneg 2 k) (pow_nonneg hx0 k))
      (fun k ↦ mul_nonneg (coeff_fussCatalanSeries_real_nonneg 2 k) (pow_nonneg hx0 k)) N
    have hS0 : 0 ≤ ∑ i ∈ Finset.range N, PowerSeries.coeff i G * x ^ i :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (coeff_fussCatalanSeries_real_nonneg 2 i) (pow_nonneg hx0 i)
    have hsq : (∑ i ∈ Finset.range N, PowerSeries.coeff i G * x ^ i) *
        (∑ j ∈ Finset.range N, PowerSeries.coeff j G * x ^ j) ≤ 4 := by
      nlinarith
    nlinarith

/-- For every real `x` with `|x| ≤ 1 / 4`, the Catalan power series `∑ n, C_n * x^n` is
absolutely summable. -/
theorem summable_catalan_mul_pow {x : ℝ} (hx : |x| ≤ 1 / 4) :
    Summable fun n : ℕ ↦ (catalan n : ℝ) * x ^ n := by
  have habs : Summable fun n : ℕ ↦ ‖(catalan n : ℝ) * x ^ n‖ := by
    refine summable_of_sum_range_le (c := (2 : ℝ)) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    calc
      ∑ n ∈ Finset.range N, ‖(catalan n : ℝ) * x ^ n‖
        = ∑ n ∈ Finset.range N, (catalan n : ℝ) * |x| ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      _ ≤ 2 := partialSum_catalan_le_two (abs_nonneg x) hx N
  exact habs.of_norm

/-- Division-free real Catalan series equation `2 * x * c(x) = 1 - √(1 - 4 * x)` for all
`|x| ≤ 1 / 4`. -/
theorem two_mul_tsum_catalan_mul_pow {x : ℝ} (hx : |x| ≤ 1 / 4) :
    2 * x * (∑' n : ℕ, (catalan n : ℝ) * x ^ n) = 1 - Real.sqrt (1 - 4 * x) := by
  let a : ℕ → ℝ := fun n ↦ (catalan n : ℝ) * x ^ n
  let T : ℝ := ∑' n : ℕ, a n
  have ha_abs : Summable fun n : ℕ ↦ ‖a n‖ := by
    refine summable_of_sum_range_le (c := (2 : ℝ)) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    calc
      ∑ n ∈ Finset.range N, ‖a n‖
        = ∑ n ∈ Finset.range N, (catalan n : ℝ) * |x| ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [a, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      _ ≤ 2 := partialSum_catalan_le_two (abs_nonneg x) hx N
  have ha_sum : Summable a := ha_abs.of_norm
  have hT_sq : T * T = ∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ n := by
    have hcau := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_abs ha_abs
    change T * T = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), a k * a (n - k) at hcau
    rw [hcau]
    refine tsum_congr fun n ↦ ?_
    have hGe : fussCatalanSeries ℝ 2 = 1 + PowerSeries.X * fussCatalanSeries ℝ 2 ^ 2 := by
      simpa using fussCatalanSeries_eq ℝ 2
    have hcoeff : (catalan (n + 1) : ℝ) =
        ∑ k ∈ Finset.range (n + 1), (catalan k : ℝ) * (catalan (n - k) : ℝ) := by
      have h1 := congrArg (PowerSeries.coeff (n + 1)) hGe
      rw [map_add, PowerSeries.coeff_one, ite_eq_right n.succ_ne_zero, zero_add,
        PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i (fussCatalanSeries ℝ 2) *
            PowerSeries.coeff j (fussCatalanSeries ℝ 2)) n] at h1
      simpa [fussCatalanSeries_two] using h1
    rw [hcoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [a]
    calc
      (catalan k : ℝ) * x ^ k * ((catalan (n - k) : ℝ) * x ^ (n - k))
        = (catalan k : ℝ) * (catalan (n - k) : ℝ) * (x ^ k * x ^ (n - k)) := by ring
      _ = (catalan k : ℝ) * (catalan (n - k) : ℝ) * x ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hkn]
  have hshift : T = 1 + x * (T * T) := by
    have h0 := ha_sum.tsum_eq_zero_add
    have hx_mul : x * (T * T) = ∑' n : ℕ, a (n + 1) := by
      rw [hT_sq, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simp only [a, pow_succ']; ring
    have ha0 : a 0 = 1 := by simp [a]
    linarith [h0, hx_mul, ha0]
  have hTabs : |T| ≤ 2 := by
    calc
      |T| ≤ ∑' n : ℕ, ‖a n‖ := norm_tsum_le_tsum_norm ha_abs
      _ ≤ 2 := Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun N ↦ by
          calc
            ∑ n ∈ Finset.range N, ‖a n‖
              = ∑ n ∈ Finset.range N, (catalan n : ℝ) * |x| ^ n := by
                refine Finset.sum_congr rfl fun n _ ↦ ?_
                simp only [a, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
            _ ≤ 2 := partialSum_catalan_le_two (abs_nonneg x) hx N
  have hsq : (1 - 2 * x * T) ^ 2 = 1 - 4 * x := by
    calc
      (1 - 2 * x * T) ^ 2 = 1 - 4 * x + 4 * x * (1 + x * (T * T) - T) := by ring
      _ = 1 - 4 * x := by rw [← hshift, sub_self, mul_zero, add_zero]
  have hnonneg : 0 ≤ 1 - 2 * x * T := by
    have h4x : |x| ≤ 1 / 4 := hx
    have h1 : -(1 / 4 : ℝ) ≤ x := (abs_le.mp h4x).1
    have h2 : x ≤ 1 / 4 := (abs_le.mp h4x).2
    have hT1 : -2 ≤ T := (abs_le.mp hTabs).1
    have hT2 : T ≤ 2 := (abs_le.mp hTabs).2
    nlinarith
  have hsqrt : Real.sqrt (1 - 4 * x) = 1 - 2 * x * T := by
    rw [← hsq, Real.sqrt_sq hnonneg]
  linarith

/-- Real analytic Catalan radical formula: for every nonzero real `x` with
`|x| ≤ 1 / 4`, `∑' n, C_n * x^n = (1 - √(1 - 4x)) / (2x)`. -/
theorem tsum_catalan_mul_pow_eq {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 4) :
    (∑' n : ℕ, (catalan n : ℝ) * x ^ n) = (1 - Real.sqrt (1 - 4 * x)) / (2 * x) := by
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx0
  exact (eq_div_iff_mul_eq h2x).mpr (by rw [mul_comm]; exact two_mul_tsum_catalan_mul_pow hx)

/-- Exact `7 × 7` leading principal matrices for `r = 2`: moment matrix A039599 and its
tridiagonal production matrix. -/
theorem preFussCatalanRiordan_two_tables :
    ((preFussCatalanRiordan ℤ 2).leadPrincipal 6 =
      !![1, 0, 0, 0, 0, 0, 0;
         1, 1, 0, 0, 0, 0, 0;
         2, 3, 1, 0, 0, 0, 0;
         5, 9, 5, 1, 0, 0, 0;
         14, 28, 20, 7, 1, 0, 0;
         42, 90, 75, 35, 9, 1, 0;
         132, 297, 275, 154, 54, 11, 1]) ∧
    ((productionMatrix (preFussCatalanRiordan ℤ 2).toMatrix
        (preFussCatalanRiordan ℤ 2).isLowerTriangular_toMatrix
        (preFussCatalanRiordan ℤ 2).isUnit_entry_diag).leadPrincipal 6 =
      !![(1 : ℤ), 1, 0, 0, 0, 0, 0;
         1, 2, 1, 0, 0, 0, 0;
         0, 1, 2, 1, 0, 0, 0;
         0, 0, 1, 2, 1, 0, 0;
         0, 0, 0, 1, 2, 1, 0;
         0, 0, 0, 0, 1, 2, 1;
         0, 0, 0, 0, 0, 1, 2]) := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Combinatorics.RiordanArray.leadPrincipal_apply, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      preFussCatalanRiordan_entry_natCast ℤ (r := 2) (by decide)]
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    rw [Matrix.leadPrincipal_apply]
    have hm := productionMatrix_preFussCatalanRiordan_natCast ℤ (m := 2) (by decide) i.1 j.1
    change productionMatrix (preFussCatalanRiordan ℤ 2).toMatrix _ _ i.1 j.1 = _ at hm
    rw [hm]
    fin_cases i <;> fin_cases j <;> decide

/-- At `r = 2`, `fussCatalanPoly R 2 = dOrthOneSeq 1 2 1`. -/
theorem fussCatalanPoly_two_eq_dOrthOneSeq (R : Type*) [CommRing R] :
    fussCatalanPoly R 2 = dOrthOneSeq 1 2 1 := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [dOrthOneSeq_zero, fussCatalanPoly_def]
      simp [invPreFussCatalanRiordan_entry_eq_genBinomInt, genBinomInt_eq_div]
    · rw [dOrthOneSeq_one, fussCatalanPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp [invPreFussCatalanRiordan_entry_eq_genBinomInt, genBinomInt_eq_div]; ring
    · have hrec := fussCatalanPoly_natCast_add_eq R (m := 2) (by decide) n
      change fussCatalanPoly R 2 (n + 2) =
        (Polynomial.X - Polynomial.C 2) * fussCatalanPoly R 2 (n + 2 - 1) -
          ∑ j : Fin 1, Polynomial.C ((Nat.choose 2 (j.1 + 2) : R)) *
            fussCatalanPoly R 2 (n + 2 - 2 - j.1) at hrec
      rw [show n + 1 + 1 = n + 2 from rfl, hrec, Fin.sum_univ_one, Fin.val_zero, zero_add,
        Nat.choose_self, Nat.cast_one, map_one, one_mul,
        show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, Nat.sub_zero,
        ih (n + 1) (by omega), ih n (by omega), dOrthOneSeq_add_two]
      simp only [map_one, one_mul]

/-- Recurrence `P_{n + 2} = (X - 2) * P_{n + 1} - P_n` for `fussCatalanPoly R 2`. -/
theorem fussCatalanPoly_two_recurrence (R : Type*) [CommRing R] (n : ℕ) :
    fussCatalanPoly R 2 (n + 2) =
      (Polynomial.X - 2) * fussCatalanPoly R 2 (n + 1) - fussCatalanPoly R 2 n := by
  rw [fussCatalanPoly_two_eq_dOrthOneSeq, dOrthOneSeq_add_two]
  simp [map_ofNat]

/-- First five `1`-orthogonal polynomials at `r = 2`. -/
theorem fussCatalanPoly_two_initial (R : Type*) [CommRing R] :
    fussCatalanPoly R 2 0 = 1 ∧
      fussCatalanPoly R 2 1 = Polynomial.X - 1 ∧
      fussCatalanPoly R 2 2 = Polynomial.X ^ 2 - 3 * Polynomial.X + 1 ∧
      fussCatalanPoly R 2 3 = Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 6 * Polynomial.X - 1 ∧
      fussCatalanPoly R 2 4 = Polynomial.X ^ 4 - 7 * Polynomial.X ^ 3 +
        15 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1 := by
  have h0 : fussCatalanPoly R 2 0 = 1 := by
    rw [fussCatalanPoly_two_eq_dOrthOneSeq, dOrthOneSeq_zero]
  have h1 : fussCatalanPoly R 2 1 = Polynomial.X - 1 := by
    rw [fussCatalanPoly_two_eq_dOrthOneSeq, dOrthOneSeq_one]; simp
  have h2 : fussCatalanPoly R 2 2 = Polynomial.X ^ 2 - 3 * Polynomial.X + 1 := by
    rw [fussCatalanPoly_two_recurrence, h0, h1]; ring
  have h3 : fussCatalanPoly R 2 3 =
      Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 6 * Polynomial.X - 1 := by
    rw [fussCatalanPoly_two_recurrence, h1, h2]; ring
  have h4 : fussCatalanPoly R 2 4 =
      Polynomial.X ^ 4 - 7 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1 := by
    rw [fussCatalanPoly_two_recurrence, h2, h3]; ring
  exact ⟨h0, h1, h2, h3, h4⟩

end ExampleTwo

/-! ### 4. Example `r = 3`: Ternary Numbers, Trigonometric Formula, and `2`-Orthogonal Polynomials
-/

section ExampleThree

/-- At `r = 3`, the production series of `preFussCatalanRiordan R 3` are `A(X) = (1 + X)^3` and
`Z(X) = (1 + X)^2`. -/
theorem aSeries_and_zSeries_preFussCatalanRiordan_three (R : Type*) [CommRing R] :
    (preFussCatalanRiordan R 3).aSeries = (1 + PowerSeries.X) ^ 3 ∧
      (preFussCatalanRiordan R 3).zSeries (isNormalized_preFussCatalanRiordan R 3) =
        (1 + PowerSeries.X) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [aSeries_preFussCatalanRiordan, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      zpow_natCast, Units.val_pow_eq_pow_val, val_oneAddXUnit]
  · rw [zSeries_preFussCatalanRiordan, show (3 : ℤ) - 1 = ((2 : ℕ) : ℤ) from rfl,
      zpow_natCast, Units.val_pow_eq_pow_val, val_oneAddXUnit]

/-- At `r = 3`, `[X^n] fussCatalanSeries R 3` equals the ternary number
`(3 * n).choose n / (2 * n + 1)`. -/
theorem coeff_fussCatalanSeries_three (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (fussCatalanSeries R 3) = (((3 * n).choose n / (2 * n + 1) : ℕ) : R) := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, fussCatalanSeries_natCast, PowerSeries.coeff_map,
    Nat.coe_castRingHom, PowerSeries.coeff_raneyCatalanSeries,
    nat_raneyCatalan_eq_choose_div (by decide)]

private theorem partialSum_ternary_le_three_halves {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 4 / 27)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, (Nat.raneyCatalan 3 n : ℝ) * x ^ n ≤ 3 / 2 := by
  let G : ℝ⟦X⟧ := fussCatalanSeries ℝ 3
  let a : ℕ → ℝ := fun n ↦ PowerSeries.coeff n G * x ^ n
  let w₂ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * a (n - k)
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    mul_nonneg (coeff_fussCatalanSeries_real_nonneg 3 k) (pow_nonneg hx0 k)
  have hw2_nonneg : ∀ k : ℕ, 0 ≤ w₂ k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nonneg i) (ha_nonneg (k - i))
  have ha_eq : ∀ n : ℕ, (Nat.raneyCatalan 3 n : ℝ) * x ^ n = a n := fun n ↦ by
    dsimp [a, G]
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, fussCatalanSeries_natCast, PowerSeries.coeff_map,
      Nat.coe_castRingHom, PowerSeries.coeff_raneyCatalanSeries]
  have hGe : G = 1 + PowerSeries.X * G ^ 3 := by
    simpa [G] using fussCatalanSeries_eq ℝ 3
  have hw3 : ∀ n : ℕ, a (n + 1) = x * ∑ k ∈ Finset.range (n + 1), a k * w₂ (n - k) := by
    intro n
    have hcoeff : PowerSeries.coeff (n + 1) G =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k G *
          ∑ j ∈ Finset.range (n - k + 1),
            PowerSeries.coeff j G * PowerSeries.coeff (n - k - j) G := by
      conv_lhs => rw [hGe]
      rw [map_add, PowerSeries.coeff_one, ite_eq_right n.succ_ne_zero, zero_add,
        PowerSeries.coeff_succ_X_mul, show G ^ 3 = G * (G * G) by ring, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun u v ↦ PowerSeries.coeff u G * PowerSeries.coeff v (G * G)) n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun u v ↦ PowerSeries.coeff u G * PowerSeries.coeff v G) (n - k)]
    simp only [a, w₂]
    rw [hcoeff, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hL :
        (PowerSeries.coeff k G *
            ∑ j ∈ Finset.range (n - k + 1),
              PowerSeries.coeff j G * PowerSeries.coeff (n - k - j) G) * x ^ (n + 1) =
          ∑ j ∈ Finset.range (n - k + 1),
            PowerSeries.coeff k G * (PowerSeries.coeff j G * PowerSeries.coeff (n - k - j) G) *
              x ^ (n + 1) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have hR :
        x * (PowerSeries.coeff k G * x ^ k *
            ∑ j ∈ Finset.range (n - k + 1),
              PowerSeries.coeff j G * x ^ j *
                (PowerSeries.coeff (n - k - j) G * x ^ (n - k - j))) =
          ∑ j ∈ Finset.range (n - k + 1),
            x * (PowerSeries.coeff k G * x ^ k *
              (PowerSeries.coeff j G * x ^ j *
                (PowerSeries.coeff (n - k - j) G * x ^ (n - k - j)))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjnk : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : x ^ (n + 1) = x * (x ^ k * (x ^ j * x ^ (n - k - j))) := by
      rw [← pow_add, Nat.add_sub_cancel' hjnk, ← pow_add, Nat.add_sub_cancel' hkn, pow_succ']
    rw [hpow]; ring
  simp_rw [ha_eq]
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have ha0 : a 0 = 1 := by simp [a, G]
    rw [ha0]
    simp_rw [hw3]
    rw [← Finset.mul_sum]
    have hc1 := sum_range_cauchy_le_mul ha_nonneg hw2_nonneg N
    have hc2 := sum_range_cauchy_le_mul ha_nonneg ha_nonneg N
    have hS0 : 0 ≤ ∑ i ∈ Finset.range N, a i := Finset.sum_nonneg fun i _ ↦ ha_nonneg i
    have hcub :
        (∑ i ∈ Finset.range N, a i) * ∑ j ∈ Finset.range N, w₂ j ≤ (3 / 2 : ℝ) ^ 3 := by
      have h2le : ∑ j ∈ Finset.range N, w₂ j ≤ (3 / 2 : ℝ) ^ 2 :=
        hc2.trans (by nlinarith)
      nlinarith
    have hle : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), a k * w₂ (n - k) ≤ 27 / 8 :=
      (hc1.trans hcub).trans (by norm_num)
    nlinarith

/-- For every real `x` with `|x| ≤ 4 / 27`, the ternary Fuss–Catalan power series
`∑ n, t_n * x^n` is absolutely summable. -/
theorem summable_ternary_mul_pow {x : ℝ} (hx : |x| ≤ 4 / 27) :
    Summable fun n : ℕ ↦ (Nat.raneyCatalan 3 n : ℝ) * x ^ n := by
  have habs : Summable fun n : ℕ ↦ ‖(Nat.raneyCatalan 3 n : ℝ) * x ^ n‖ := by
    refine summable_of_sum_range_le (c := (3 / 2 : ℝ)) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    calc
      ∑ n ∈ Finset.range N, ‖(Nat.raneyCatalan 3 n : ℝ) * x ^ n‖
        = ∑ n ∈ Finset.range N, (Nat.raneyCatalan 3 n : ℝ) * |x| ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      _ ≤ 3 / 2 := partialSum_ternary_le_three_halves (abs_nonneg x) hx N
  exact habs.of_norm

/-- Real cubic functional equation `T(x) = 1 + x * T(x)^3` for all `|x| ≤ 4 / 27`. -/
theorem tsum_ternary_mul_pow_eq_one_add {x : ℝ} (hx : |x| ≤ 4 / 27) :
    let T : ℝ := ∑' n : ℕ, (Nat.raneyCatalan 3 n : ℝ) * x ^ n
    T = 1 + x * T ^ 3 := by
  intro T
  let G : ℝ⟦X⟧ := fussCatalanSeries ℝ 3
  let a : ℕ → ℝ := fun n ↦ (Nat.raneyCatalan 3 n : ℝ) * x ^ n
  let b : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * a (n - k)
  have ha_abs : Summable fun n : ℕ ↦ ‖a n‖ := by
    refine summable_of_sum_range_le (c := (3 / 2 : ℝ)) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    calc
      ∑ n ∈ Finset.range N, ‖a n‖
        = ∑ n ∈ Finset.range N, (Nat.raneyCatalan 3 n : ℝ) * |x| ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [a, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      _ ≤ 3 / 2 := partialSum_ternary_le_three_halves (abs_nonneg x) hx N
  have ha_sum : Summable a := ha_abs.of_norm
  have hb_abs : Summable fun n : ℕ ↦ ‖b n‖ :=
    summable_norm_sum_mul_range_of_summable_norm ha_abs ha_abs
  have hTT : T * T = ∑' n : ℕ, b n :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_abs ha_abs
  have hTTT : T * (T * T) = ∑' n : ℕ, (Nat.raneyCatalan 3 (n + 1) : ℝ) * x ^ n := by
    have hc := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_abs hb_abs
    change T * (∑' n : ℕ, b n) = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), a k * b (n - k) at hc
    rw [← hTT] at hc
    rw [hc]
    refine tsum_congr fun n ↦ ?_
    have hGe : G = 1 + PowerSeries.X * G ^ 3 := by
      simpa [G] using fussCatalanSeries_eq ℝ 3
    have hGcoeff : ∀ m : ℕ, PowerSeries.coeff m G = (Nat.raneyCatalan 3 m : ℝ) := fun m ↦ by
      dsimp [G]
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, fussCatalanSeries_natCast, PowerSeries.coeff_map,
        Nat.coe_castRingHom, PowerSeries.coeff_raneyCatalanSeries]
    have hcoeff : (Nat.raneyCatalan 3 (n + 1) : ℝ) =
        ∑ k ∈ Finset.range (n + 1), (Nat.raneyCatalan 3 k : ℝ) *
          ∑ j ∈ Finset.range (n - k + 1),
            (Nat.raneyCatalan 3 j : ℝ) * (Nat.raneyCatalan 3 (n - k - j) : ℝ) := by
      have h1 := congrArg (PowerSeries.coeff (n + 1)) hGe
      rw [map_add, PowerSeries.coeff_one, ite_eq_right n.succ_ne_zero, zero_add,
        PowerSeries.coeff_succ_X_mul, show G ^ 3 = G * (G * G) by ring, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun u v ↦ PowerSeries.coeff u G * PowerSeries.coeff v (G * G)) n] at h1
      have hsub : ∀ k : ℕ,
          PowerSeries.coeff k (G * G) =
            ∑ j ∈ Finset.range (k + 1),
              PowerSeries.coeff j G * PowerSeries.coeff (k - j) G := fun k ↦ by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun u v ↦ PowerSeries.coeff u G * PowerSeries.coeff v G) k]
      simp_rw [hsub, hGcoeff] at h1
      exact h1
    rw [hcoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [a, b]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjnk : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : x ^ n = x ^ k * (x ^ j * x ^ (n - k - j)) := by
      rw [← pow_add, Nat.add_sub_cancel' hjnk, ← pow_add, Nat.add_sub_cancel' hkn]
    rw [hpow]; ring
  have hx_mul : x * T ^ 3 = ∑' n : ℕ, a (n + 1) := by
    rw [show T ^ 3 = T * (T * T) by ring, hTTT, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [a, pow_succ']; ring
  have h0 := ha_sum.tsum_eq_zero_add
  have ha0 : a 0 = 1 := by simp [a]
  have hT_eq : T = ∑' n : ℕ, a n := rfl
  rw [← hT_eq] at h0
  linarith [h0, hx_mul, ha0]

/-- **Real trigonometric closed form for the ternary numbers:** for all
`x : ℝ` with `0 < x` and `x ≤ 4 / 27`,
`∑' n, t_n * x^n = (2 / √(3x)) * sin((1 / 3) * arcsin(√(27x / 4)))`. -/
theorem tsum_ternary_mul_pow_eq_trig {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 4 / 27) :
    (∑' n : ℕ, (Nat.raneyCatalan 3 n : ℝ) * x ^ n) =
      (2 / Real.sqrt (3 * x)) * Real.sin ((1 / 3 : ℝ) * Real.arcsin (Real.sqrt (27 * x / 4))) := by
  let T : ℝ := ∑' n : ℕ, (Nat.raneyCatalan 3 n : ℝ) * x ^ n
  let r : ℝ := Real.sqrt (27 * x / 4)
  let θ : ℝ := (1 / 3 : ℝ) * Real.arcsin r
  let y : ℝ := (2 / Real.sqrt (3 * x)) * Real.sin θ
  have hxabs : |x| ≤ 4 / 27 := by rw [abs_of_pos hx0]; exact hx
  have hTeq : T = 1 + x * T ^ 3 := tsum_ternary_mul_pow_eq_one_add hxabs
  have hTsum : Summable fun n : ℕ ↦ (Nat.raneyCatalan 3 n : ℝ) * x ^ n :=
    summable_ternary_mul_pow hxabs
  have hTlo : 1 ≤ T := by
    have hle := hTsum.le_tsum 0 (fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le n))
    simpa [T] using hle
  have hThi : T ≤ 3 / 2 := Real.tsum_le_of_sum_range_le
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le n))
    (partialSum_ternary_le_three_halves hx0.le hx)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrle1 : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have h3θ : 3 * θ = Real.arcsin r := by dsimp [θ]; ring
  have hθpos : 0 < θ := by
    dsimp [θ]
    exact mul_pos (by norm_num) (Real.arcsin_pos.mpr hrpos)
  have hθle : θ ≤ Real.pi / 6 := by
    have ha : Real.arcsin r ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two r
    dsimp [θ]; linarith
  have hsin3θ : Real.sin (3 * θ) = r := by
    rw [h3θ, Real.sin_arcsin (by linarith) hrle1]
  have hr_eq : r = (3 * Real.sqrt (3 * x)) / 2 := by
    have hsq : r ^ 2 = ((3 * Real.sqrt (3 * x)) / 2) ^ 2 := by
      dsimp [r]
      rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hrhs_pos : 0 ≤ (3 * Real.sqrt (3 * x)) / 2 := by positivity
    nlinarith [sq_nonneg (r - (3 * Real.sqrt (3 * x)) / 2)]
  have hsqrt_pos : 0 < Real.sqrt (3 * x) := Real.sqrt_pos.mpr (by positivity)
  have hsin_eq : Real.sin θ = (Real.sqrt (3 * x) / 2) * y := by
    dsimp [y]
    field_simp [hsqrt_pos.ne']
  have hsin3_eq : 3 * Real.sqrt (3 * x) / 2 = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
    rw [← hr_eq, ← hsin3θ, Real.sin_three_mul]
  have hy_eq : y = 1 + x * y ^ 3 := by
    have h3m := hsin3_eq
    rw [hsin_eq] at h3m
    have hsq : Real.sqrt (3 * x) ^ 2 = 3 * x := Real.sq_sqrt (by positivity)
    have hpow3 : ((Real.sqrt (3 * x) / 2) * y) ^ 3 =
        Real.sqrt (3 * x) * (Real.sqrt (3 * x) ^ 2 * y ^ 3 / 8) := by ring
    rw [hpow3, hsq] at h3m
    have hfac : (3 * Real.sqrt (3 * x)) / 2 * (y - x * y ^ 3 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hz | hdone
    · exfalso; linarith
    · linarith
  have hsinθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθpos (lt_of_le_of_lt hθle (by linarith [Real.pi_pos]))
  have hsinθ_le : Real.sin θ ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθle
  have hylo : 1 ≤ y := by
    have hsin_lt : 3 * Real.sqrt (3 * x) / 2 < 3 * Real.sin θ := by
      rw [hsin3_eq]
      nlinarith [pow_pos hsinθ_pos 3]
    rw [hsin_eq] at hsin_lt
    have hprod_le : (3 * Real.sqrt (3 * x) / 2) ≤ (3 * Real.sqrt (3 * x) / 2) * y := by nlinarith
    nlinarith
  have hyhi : y ≤ 3 / 2 := by
    have h2 : 2 * Real.sin θ ≤ 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
      have hsq : Real.sin θ ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [mul_nonneg hsinθ_pos.le (sub_nonneg.mpr hsq)]
    have hcmp : 2 * ((Real.sqrt (3 * x) / 2) * y) ≤ 3 * Real.sqrt (3 * x) / 2 := by
      calc
        2 * ((Real.sqrt (3 * x) / 2) * y) = 2 * Real.sin θ := by rw [← hsin_eq]
        _ ≤ 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := h2
        _ = 3 * Real.sqrt (3 * x) / 2 := hsin3_eq.symm
    have hdiv : Real.sqrt (3 * x) * y ≤ 3 / 2 * Real.sqrt (3 * x) := by linarith
    nlinarith
  rcases lt_or_eq_of_le hx with hxlt | rfl
  · have hdiff : (T - y) * (1 - x * (T ^ 2 + T * y + y ^ 2)) = 0 := by
      calc
        (T - y) * (1 - x * (T ^ 2 + T * y + y ^ 2)) = (T - x * T ^ 3) - (y - x * y ^ 3) := by ring
        _ = 1 - 1 := by
          have hT1 : T - x * T ^ 3 = 1 := by linarith
          have hy1 : y - x * y ^ 3 = 1 := by linarith
          rw [hT1, hy1]
        _ = 0 := sub_self 1
    have hpos : 0 < 1 - x * (T ^ 2 + T * y + y ^ 2) := by
      have hT2 : T ^ 2 ≤ 9 / 4 := by nlinarith
      have hTy : T * y ≤ 9 / 4 := by nlinarith
      have hy2 : y ^ 2 ≤ 9 / 4 := by nlinarith
      nlinarith
    rcases mul_eq_zero.mp hdiff with hzero | hpos0
    · exact sub_eq_zero.mp hzero
    · exfalso; linarith
  · have hT32 : (4 / 27 : ℝ) * (T - 3 / 2) ^ 2 * (T + 3) = 0 := by
      have hfac : (4 / 27 : ℝ) * (T - 3 / 2) ^ 2 * (T + 3) =
          (4 / 27 : ℝ) * T ^ 3 - T + 1 := by ring
      rw [hfac]; linarith
    have hy32 : (4 / 27 : ℝ) * (y - 3 / 2) ^ 2 * (y + 3) = 0 := by
      have hfac : (4 / 27 : ℝ) * (y - 3 / 2) ^ 2 * (y + 3) =
          (4 / 27 : ℝ) * y ^ 3 - y + 1 := by ring
      rw [hfac]; linarith
    have hTval : T = 3 / 2 := by
      rcases mul_eq_zero.mp hT32 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h4 | hsq
        · norm_num at h4
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      · exfalso; linarith
    have hyval : y = 3 / 2 := by
      rcases mul_eq_zero.mp hy32 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h4 | hsq
        · norm_num at h4
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      · exfalso; linarith
    exact hTval.trans hyval.symm

/-- Exact `7 × 7` leading principal moment matrix for `r = 3` (A109956 unsigned). -/
theorem preFussCatalanRiordan_three_table :
    (preFussCatalanRiordan ℤ 3).leadPrincipal 6 =
      !![1, 0, 0, 0, 0, 0, 0;
         1, 1, 0, 0, 0, 0, 0;
         3, 4, 1, 0, 0, 0, 0;
         12, 18, 7, 1, 0, 0, 0;
         55, 88, 42, 10, 1, 0, 0;
         273, 455, 245, 75, 13, 1, 0;
         1428, 2448, 1428, 510, 117, 16, 1] := by
  ext i j
  rw [Combinatorics.RiordanArray.leadPrincipal_apply, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    preFussCatalanRiordan_entry_natCast ℤ (r := 3) (by decide)]
  fin_cases i <;> fin_cases j <;> decide

/-- **Source erratum witness for the ternary moment production series**: over `ℤ` at
`r = 3`, `(preFussCatalanRiordan ℤ 3).zSeries _ = (1 + X)^2 ≠ (1 - X)^4`,
`(fussCatalanRiordan ℤ 3).aSeries ≠ (1 + X)^3`, and the `7 × 7` leading principal submatrix of
`productionMatrix (preFussCatalanRiordan ℤ 3).toMatrix` equals the binomial-band matrix. -/
theorem erratum_lines_267_279_int :
    (preFussCatalanRiordan ℤ 3).zSeries (isNormalized_preFussCatalanRiordan ℤ 3) =
      (1 + PowerSeries.X : ℤ⟦X⟧) ^ 2 ∧
    (preFussCatalanRiordan ℤ 3).zSeries (isNormalized_preFussCatalanRiordan ℤ 3) ≠
      (1 - PowerSeries.X : ℤ⟦X⟧) ^ 4 ∧
    (fussCatalanRiordan ℤ 3).aSeries ≠ (1 + PowerSeries.X : ℤ⟦X⟧) ^ 3 ∧
    (productionMatrix (preFussCatalanRiordan ℤ 3).toMatrix
        (preFussCatalanRiordan ℤ 3).isLowerTriangular_toMatrix
        (preFussCatalanRiordan ℤ 3).isUnit_entry_diag).leadPrincipal 6 =
      !![(1 : ℤ), 1, 0, 0, 0, 0, 0;
         2, 3, 1, 0, 0, 0, 0;
         1, 3, 3, 1, 0, 0, 0;
         0, 1, 3, 3, 1, 0, 0;
         0, 0, 1, 3, 3, 1, 0;
         0, 0, 0, 1, 3, 3, 1;
         0, 0, 0, 0, 1, 3, 3] := by
  have hz : (preFussCatalanRiordan ℤ 3).zSeries (isNormalized_preFussCatalanRiordan ℤ 3) =
      (1 + PowerSeries.X : ℤ⟦X⟧) ^ 2 :=
    (aSeries_and_zSeries_preFussCatalanRiordan_three ℤ).2
  refine ⟨hz, ?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (PowerSeries.coeff 1) (hz.symm.trans h)
    have hL : (1 + PowerSeries.X : ℤ⟦X⟧) ^ 2 =
        PowerSeries.C 1 + PowerSeries.C 2 * PowerSeries.X + PowerSeries.C 1 * PowerSeries.X ^ 2 +
          PowerSeries.C 0 * PowerSeries.X ^ 3 + PowerSeries.C 0 * PowerSeries.X ^ 4 := by
      simp; ring
    have hR : (1 - PowerSeries.X : ℤ⟦X⟧) ^ 4 =
        PowerSeries.C 1 + PowerSeries.C (-4) * PowerSeries.X +
          PowerSeries.C 6 * PowerSeries.X ^ 2 + PowerSeries.C (-4) * PowerSeries.X ^ 3 +
          PowerSeries.C 1 * PowerSeries.X ^ 4 := by
      simp; ring
    rw [hL, hR, ps_coeff_quartic', ps_coeff_quartic'] at hc
    norm_num at hc
  · intro h
    have hc := congrArg (PowerSeries.coeff 1) h
    rw [aSeries_fussCatalanRiordan, show (3 : ℤ) - 1 = 2 by decide,
      coeff_one_fussCatalanSeries] at hc
    have hR : (1 + PowerSeries.X : ℤ⟦X⟧) ^ 3 =
        PowerSeries.C 1 + PowerSeries.C 3 * PowerSeries.X +
          PowerSeries.C 3 * PowerSeries.X ^ 2 + PowerSeries.C 1 * PowerSeries.X ^ 3 := by
      simp; ring
    rw [hR, ps_coeff_cubic'] at hc
    norm_num at hc
  · ext i j
    rw [Matrix.leadPrincipal_apply]
    have hm := productionMatrix_preFussCatalanRiordan_natCast ℤ (m := 3) (by decide) i.1 j.1
    change productionMatrix (preFussCatalanRiordan ℤ 3).toMatrix _ _ i.1 j.1 = _ at hm
    rw [hm]
    fin_cases i <;> fin_cases j <;> decide

/-- At `r = 3`, `fussCatalanPoly R 3 = dOrthTwoSeq 1 4 (-1) 3 3 1`. -/
theorem fussCatalanPoly_three_eq_dOrthTwoSeq (R : Type*) [CommRing R] :
    fussCatalanPoly R 3 = dOrthTwoSeq 1 4 (-1) 3 3 1 := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · rw [dOrthTwoSeq_zero, fussCatalanPoly_def]
      simp [invPreFussCatalanRiordan_entry_eq_genBinomInt, genBinomInt_eq_div]
    · rw [dOrthTwoSeq_one, fussCatalanPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp [invPreFussCatalanRiordan_entry_eq_genBinomInt, genBinomInt_eq_div]; ring
    · rw [dOrthTwoSeq_two, fussCatalanPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [invPreFussCatalanRiordan_entry_eq_genBinomInt, genBinomInt_eq_div,
        Nat.zero_le, ↓reduceIte, le_refl]
      norm_num; ring
    · have hrec := fussCatalanPoly_natCast_add_eq R (m := 3) (by decide) n
      change fussCatalanPoly R 3 (n + 3) =
        (Polynomial.X - Polynomial.C 3) * fussCatalanPoly R 3 (n + 3 - 1) -
          ∑ j : Fin 2, Polynomial.C ((Nat.choose 3 (j.1 + 2) : R)) *
            fussCatalanPoly R 3 (n + 3 - 2 - j.1) at hrec
      rw [show n + 1 + 1 + 1 = n + 3 from rfl, hrec, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        zero_add, show (1 + 2 : ℕ) = 3 by decide, Nat.choose_self, Nat.cast_one, map_one, one_mul,
        show (3 : ℕ).choose 2 = 3 by decide, Nat.cast_ofNat,
        show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 - 0 = n + 1 by omega,
        show n + 3 - 2 - 1 = n by omega,
        ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega), dOrthTwoSeq_add_three]
      simp only [map_one, one_mul]; ring

/-- Recurrence `P_{n + 3} = (X - 3) * P_{n + 2} - 3 * P_{n + 1} - P_n` for `fussCatalanPoly R 3`. -/
theorem fussCatalanPoly_three_recurrence (R : Type*) [CommRing R] (n : ℕ) :
    fussCatalanPoly R 3 (n + 3) =
      (Polynomial.X - 3) * fussCatalanPoly R 3 (n + 2) -
        3 * fussCatalanPoly R 3 (n + 1) - fussCatalanPoly R 3 n := by
  rw [fussCatalanPoly_three_eq_dOrthTwoSeq, dOrthTwoSeq_add_three]
  simp [map_ofNat]

/-- First five `2`-orthogonal polynomials at `r = 3`. -/
theorem fussCatalanPoly_three_initial (R : Type*) [CommRing R] :
    fussCatalanPoly R 3 0 = 1 ∧
      fussCatalanPoly R 3 1 = Polynomial.X - 1 ∧
      fussCatalanPoly R 3 2 = Polynomial.X ^ 2 - 4 * Polynomial.X + 1 ∧
      fussCatalanPoly R 3 3 = Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 + 10 * Polynomial.X - 1 ∧
      fussCatalanPoly R 3 4 = Polynomial.X ^ 4 - 10 * Polynomial.X ^ 3 +
        28 * Polynomial.X ^ 2 - 20 * Polynomial.X + 1 := by
  have h0 : fussCatalanPoly R 3 0 = 1 := by
    rw [fussCatalanPoly_three_eq_dOrthTwoSeq, dOrthTwoSeq_zero]
  have h1 : fussCatalanPoly R 3 1 = Polynomial.X - 1 := by
    rw [fussCatalanPoly_three_eq_dOrthTwoSeq, dOrthTwoSeq_one]; simp
  have h2 : fussCatalanPoly R 3 2 = Polynomial.X ^ 2 - 4 * Polynomial.X + 1 := by
    rw [fussCatalanPoly_three_eq_dOrthTwoSeq, dOrthTwoSeq_two]
    simp only [map_neg, map_one, map_ofNat]; ring
  have h3 : fussCatalanPoly R 3 3 =
      Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 + 10 * Polynomial.X - 1 := by
    rw [fussCatalanPoly_three_recurrence, h0, h1, h2]; ring
  have h4 : fussCatalanPoly R 3 4 =
      Polynomial.X ^ 4 - 10 * Polynomial.X ^ 3 + 28 * Polynomial.X ^ 2 - 20 * Polynomial.X + 1 := by
    rw [fussCatalanPoly_three_recurrence, h1, h2, h3]; ring
  exact ⟨h0, h1, h2, h3, h4⟩

end ExampleThree

/-! ### 5. Example `r = 4`: Quaternary Numbers and `3`-Orthogonal Polynomials -/

section ExampleFour

/-- At `r = 4`, the production series of `preFussCatalanRiordan R 4` are `A(X) = (1 + X)^4` and
`Z(X) = (1 + X)^3`. -/
theorem aSeries_and_zSeries_preFussCatalanRiordan_four (R : Type*) [CommRing R] :
    (preFussCatalanRiordan R 4).aSeries = (1 + PowerSeries.X) ^ 4 ∧
      (preFussCatalanRiordan R 4).zSeries (isNormalized_preFussCatalanRiordan R 4) =
        (1 + PowerSeries.X) ^ 3 := by
  refine ⟨?_, ?_⟩
  · rw [aSeries_preFussCatalanRiordan, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,
      zpow_natCast, Units.val_pow_eq_pow_val, val_oneAddXUnit]
  · rw [zSeries_preFussCatalanRiordan, show (4 : ℤ) - 1 = ((3 : ℕ) : ℤ) from rfl,
      zpow_natCast, Units.val_pow_eq_pow_val, val_oneAddXUnit]

/-- At `r = 4`, `[X^n] fussCatalanSeries R 4` equals the quaternary number
`(4 * n).choose n / (3 * n + 1)`. -/
theorem coeff_fussCatalanSeries_four (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (fussCatalanSeries R 4) = (((4 * n).choose n / (3 * n + 1) : ℕ) : R) := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, fussCatalanSeries_natCast, PowerSeries.coeff_map,
    Nat.coe_castRingHom, PowerSeries.coeff_raneyCatalanSeries,
    nat_raneyCatalan_eq_choose_div (by decide)]

/-- Exact `7 × 7` leading principal matrices for `r = 4`: moment matrix A109962 unsigned and its
$5$-diagonal production matrix. -/
theorem preFussCatalanRiordan_four_tables :
    ((preFussCatalanRiordan ℤ 4).leadPrincipal 6 =
      !![1, 0, 0, 0, 0, 0, 0;
         1, 1, 0, 0, 0, 0, 0;
         4, 5, 1, 0, 0, 0, 0;
         22, 30, 9, 1, 0, 0, 0;
         140, 200, 72, 13, 1, 0, 0;
         969, 1425, 570, 130, 17, 1, 0;
         7084, 10626, 4554, 1196, 204, 21, 1]) ∧
    ((productionMatrix (preFussCatalanRiordan ℤ 4).toMatrix
        (preFussCatalanRiordan ℤ 4).isLowerTriangular_toMatrix
        (preFussCatalanRiordan ℤ 4).isUnit_entry_diag).leadPrincipal 6 =
      !![(1 : ℤ), 1, 0, 0, 0, 0, 0;
         3, 4, 1, 0, 0, 0, 0;
         3, 6, 4, 1, 0, 0, 0;
         1, 4, 6, 4, 1, 0, 0;
         0, 1, 4, 6, 4, 1, 0;
         0, 0, 1, 4, 6, 4, 1;
         0, 0, 0, 1, 4, 6, 4]) := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Combinatorics.RiordanArray.leadPrincipal_apply, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,
      preFussCatalanRiordan_entry_natCast ℤ (r := 4) (by decide)]
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    rw [Matrix.leadPrincipal_apply]
    have hm := productionMatrix_preFussCatalanRiordan_natCast ℤ (m := 4) (by decide) i.1 j.1
    change productionMatrix (preFussCatalanRiordan ℤ 4).toMatrix _ _ i.1 j.1 = _ at hm
    rw [hm]
    fin_cases i <;> fin_cases j <;> decide

/-- At `r = 4`, `fussCatalanPoly R 4 = dOrthThreeSeq 1 5 (-1) 9 (-15) 1 4 6 4 1`. -/
theorem fussCatalanPoly_four_eq_dOrthThreeSeq (R : Type*) [CommRing R] :
    fussCatalanPoly R 4 = dOrthThreeSeq 1 5 (-1) 9 (-15) 1 4 6 4 1 := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | n
    · rw [dOrthThreeSeq_zero, fussCatalanPoly_def]
      simp [invPreFussCatalanRiordan_entry_eq_genBinomInt, genBinomInt_eq_div]
    · rw [dOrthThreeSeq_one, fussCatalanPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp [invPreFussCatalanRiordan_entry_eq_genBinomInt, genBinomInt_eq_div]; ring
    · rw [dOrthThreeSeq_two, fussCatalanPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [invPreFussCatalanRiordan_entry_eq_genBinomInt, genBinomInt_eq_div,
        Nat.zero_le, ↓reduceIte, le_refl]
      norm_num; ring
    · rw [dOrthThreeSeq_three, fussCatalanPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [invPreFussCatalanRiordan_entry_eq_genBinomInt, genBinomInt_eq_div,
        Nat.zero_le, ↓reduceIte, show (2 : ℕ) ≤ 3 by decide, le_refl]
      norm_num; ring
    · have hrec := fussCatalanPoly_natCast_add_eq R (m := 4) (by decide) n
      change fussCatalanPoly R 4 (n + 4) =
        (Polynomial.X - Polynomial.C 4) * fussCatalanPoly R 4 (n + 4 - 1) -
          ∑ j : Fin 3, Polynomial.C ((Nat.choose 4 (j.1 + 2) : R)) *
            fussCatalanPoly R 4 (n + 4 - 2 - j.1) at hrec
      rw [show n + 1 + 1 + 1 + 1 = n + 4 from rfl, hrec, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two, zero_add,
        show (1 + 2 : ℕ) = 3 by decide, show (2 + 2 : ℕ) = 4 by decide,
        show (4 : ℕ).choose 2 = 6 by decide, show (4 : ℕ).choose 3 = 4 by decide,
        Nat.choose_self, Nat.cast_one, map_one, one_mul, Nat.cast_ofNat,
        show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 - 0 = n + 2 by omega,
        show n + 4 - 2 - 1 = n + 1 by omega, show n + 4 - 2 - 2 = n by omega,
        ih (n + 3) (by omega), ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega),
        dOrthThreeSeq_add_four]
      simp only [map_one, one_mul, Nat.cast_ofNat]; ring

/-- Recurrence `P_{n + 4} = (X - 4) * P_{n + 3} - 6 * P_{n + 2} - 4 * P_{n + 1} - P_n` for
`fussCatalanPoly R 4`. -/
theorem fussCatalanPoly_four_recurrence (R : Type*) [CommRing R] (n : ℕ) :
    fussCatalanPoly R 4 (n + 4) =
      (Polynomial.X - 4) * fussCatalanPoly R 4 (n + 3) -
        6 * fussCatalanPoly R 4 (n + 2) - 4 * fussCatalanPoly R 4 (n + 1) -
        fussCatalanPoly R 4 n := by
  rw [fussCatalanPoly_four_eq_dOrthThreeSeq, dOrthThreeSeq_add_four]
  simp [map_ofNat]

/-- First six `3`-orthogonal polynomials at `r = 4`. -/
theorem fussCatalanPoly_four_initial (R : Type*) [CommRing R] :
    fussCatalanPoly R 4 0 = 1 ∧
      fussCatalanPoly R 4 1 = Polynomial.X - 1 ∧
      fussCatalanPoly R 4 2 = Polynomial.X ^ 2 - 5 * Polynomial.X + 1 ∧
      fussCatalanPoly R 4 3 = Polynomial.X ^ 3 - 9 * Polynomial.X ^ 2 + 15 * Polynomial.X - 1 ∧
      fussCatalanPoly R 4 4 = Polynomial.X ^ 4 - 13 * Polynomial.X ^ 3 +
        45 * Polynomial.X ^ 2 - 35 * Polynomial.X + 1 ∧
      fussCatalanPoly R 4 5 =
        Polynomial.X ^ 5 - 17 * Polynomial.X ^ 4 + 91 * Polynomial.X ^ 3 -
          165 * Polynomial.X ^ 2 + 70 * Polynomial.X - 1 := by
  have h0 : fussCatalanPoly R 4 0 = 1 := by
    rw [fussCatalanPoly_four_eq_dOrthThreeSeq, dOrthThreeSeq_zero]
  have h1 : fussCatalanPoly R 4 1 = Polynomial.X - 1 := by
    rw [fussCatalanPoly_four_eq_dOrthThreeSeq, dOrthThreeSeq_one]; simp
  have h2 : fussCatalanPoly R 4 2 = Polynomial.X ^ 2 - 5 * Polynomial.X + 1 := by
    rw [fussCatalanPoly_four_eq_dOrthThreeSeq, dOrthThreeSeq_two]
    simp only [map_neg, map_one, map_ofNat]; ring
  have h3 : fussCatalanPoly R 4 3 =
      Polynomial.X ^ 3 - 9 * Polynomial.X ^ 2 + 15 * Polynomial.X - 1 := by
    rw [fussCatalanPoly_four_eq_dOrthThreeSeq, dOrthThreeSeq_three]
    simp only [map_neg, map_one, map_ofNat]; ring
  have h4 : fussCatalanPoly R 4 4 =
      Polynomial.X ^ 4 - 13 * Polynomial.X ^ 3 + 45 * Polynomial.X ^ 2 -
        35 * Polynomial.X + 1 := by
    rw [fussCatalanPoly_four_recurrence, h0, h1, h2, h3]; ring
  have h5 : fussCatalanPoly R 4 5 =
      Polynomial.X ^ 5 - 17 * Polynomial.X ^ 4 + 91 * Polynomial.X ^ 3 -
        165 * Polynomial.X ^ 2 + 70 * Polynomial.X - 1 := by
    rw [fussCatalanPoly_four_recurrence, h1, h2, h3, h4]; ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

end ExampleFour

end Papers.arxiv_2505_16718
