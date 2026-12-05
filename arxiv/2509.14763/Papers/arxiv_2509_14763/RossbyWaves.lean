module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2509_14763.SpecialFunctions

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2509_14763.FactorialBounds
import Papers.arxiv_2509_14763.RossbyRecurrenceBounds

/-!
# Example 3: Simplified Rossby Waves (`arXiv:2509.14763`, Section 4)

Formalization of the matched-asymptotic eigenvalue perturbation analysis for the simplified
equatorially-trapped Rossby wave problem
`ψ'' - 2x ψ' + ε² ψ / (1 + ε x) = λ ψ` (`e^{-x²/2} ψ → 0` as `x → ±∞`, `ψ(0) = 1`).

## Main declarations

- `rwOddCoeff`, `rwEvenCoeff`, `rwEigenvalue`, `rwPoly`: inner-region odd and even polynomial
  series coefficients `a_{2n+1, k}` and `a_{2n, k}`, eigenvalue perturbation coefficients `λ_n`,
  and polynomial eigenfunctions `ψ_n(x)` satisfying the base cases (`ψ_0 = 1, λ_0 = 0, ψ_1 = 0,
  ψ_2 = 0, λ_1 = 1, ψ_3 = -x/2, λ_2 = 1/2`), the coefficient recurrences (`rwOddCoeff_recurrence`,
  `rwEvenCoeff_recurrence`), and the coupled odd/even polynomial differential recurrences
  (`rwPoly_odd_ode`, `rwPoly_even_ode`).
- `rwSingulant`, `rwAmplitude`, `rwOuterOne`: outer-region singulant `χ(X) = 1 - X²`, amplitude
  `G(Λ, X) = Λ / X`, and first-order mode `ψ_1(X) = -(1/2) log(1 + X)` solving their respective
  eikonal, transport, and first-order outer ODEs (`deriv_rwSingulant`, `rwAmplitude_ode`,
  `rwOuterOne_ode`).
- `rwInnerZero`, `rwStokesMultiplier`: inner-region leading solution `ψ̂_0(x̂)` near `X = -1`
  solving `ψ̂_0'' + 2ψ̂_0' + 1/x̂ = 0` (`rwInnerZero_ode`) and its large-`x̂` expansion
  (`tendsto_rwInnerZero_particular_mul`) determining `Λ = -1 / 2`
  (`rwStokesMultiplier_eq_of_matching`).
- `rwBoundaryLayer`, `rwStokesMatching_from_limits`, `rossbyWaveEigenvalueAsymptotic`:
  boundary-layer solution `H(ξ)` near `X = 0` solving `H'' - 2ξ H' = 1`
  (`rwBoundaryLayer_ode_applied`), its real-axis Stokes limits (`tendsto_rwBoundaryLayer_div_atBot`,
  `tendsto_rwBoundaryLayer_div_atTop`, `tendsto_deriv_rwBoundaryLayer_matched`), the Stokes
  matching theorem forcing `α_2 = -√π / 2` and `Ω = 1 / √π` (`rwStokesMatching_from_limits`),
  and the proved large-order asymptotic theorem `λ_n ~ Γ(n - 1/2) / √π`
  (`rossbyWaveEigenvalueAsymptotic`, `rossbyWaveEigenvalueAsymptotic_matched`,
  `stokesAmplitude_eq_of_rossbyWaveAsymptotic`).

## Source correspondence

* `DivergentEigenvaluesRevision.tex`:
  - Section 4.1 (`\label{rossby:inner}`, `\eqref{ex4:exp}`–`\eqref{ex4:rec2}`, lines 854–913):
    `rwOddCoeff`, `rwEvenCoeff`, `rwEigenvalue`, `rwPoly`, `rwEigenvalue_zero`,
    `rwEigenvalue_one`, `rwEigenvalue_two`, `rwPoly_zero`, `rwPoly_one`, `rwPoly_two`,
    `rwPoly_three`, `rwPoly_odd_ode`, `rwPoly_even_ode`.
  - Section 4.2 (`\eqref{ex4:outexp}`–`\eqref{ex4:outer}`, lines 914–988): `rwSingulant`,
    `rwAmplitude`, `rwOuterOne`, `deriv_rwSingulant`, `rwAmplitude_ode`, `rwOuterOne_ode`.
  - Section 4.3 (`\eqref{ex4:outin0}`–`\eqref{outin}`, lines 989–1014): `rwInnerZero`,
    `rwInnerZero_ode`, `tendsto_rwInnerZero_particular_mul`, `rwStokesMultiplier`,
    `rwStokesMultiplier_matching`, `rwStokesMultiplier_eq_of_matching`.
  - Section 4.4 & Section 4.5 (`\eqref{ex4:in2}`–`\eqref{ex4omegan}`, lines 1016–1075):
    `rwBoundaryLayer`, `rwBoundaryLayer_ode_applied`, `tendsto_rwBoundaryLayer_div_atBot`,
    `tendsto_rwBoundaryLayer_div_atTop`, `tendsto_deriv_rwBoundaryLayer_matched`,
    `rwStokesMatching_system`, `rwStokesMatching_from_limits`,
    `rossbyWaveEigenvalueAsymptotic`, `rossbyWaveEigenvalueAsymptotic_matched`,
    `stokesAmplitude_eq_of_rossbyWaveAsymptotic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Polynomial Set Topology
open scoped Real

namespace Papers.arxiv_2509_14763

/-! ### Section 4.1: Inner perturbation even/odd recurrence and polynomial ODEs -/

private def rwRec (kind : ℕ) (n k : ℕ) : ℝ :=
  if kind = 2 then
    if n = 0 then 0
    else if n = 1 then 1
    else 2 * rwRec 1 n 1
  else if kind = 0 then
    if n = 0 ∨ k = 0 ∨ n < k then 0
    else
      (2 * (k : ℝ) * (2 * (k : ℝ) + 1) * rwRec 0 n (k + 1) +
        ∑ m ∈ Finset.Icc 1 n,
          (if m ≤ k then rwRec 0 (min (n - 1) (n - m)) (k - m + 1) else 0) -
        ∑ m ∈ Finset.Icc 1 n,
          (if m ≤ k then rwRec 1 (min (n - 1) (n - m)) (k - m) else 0) -
        ∑ m ∈ Finset.Icc 0 (n - 1),
          rwRec 2 (min (n - 1) m) 0 * rwRec 0 (min (n - 1) (n - m)) k) /
        (2 * (2 * (k : ℝ) - 1))
  else
    if n = 0 then
      if k = 0 then 1 else 0
    else if k = 0 ∨ n ≤ k then 0
    else
      ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * rwRec 1 n (k + 1) +
        ∑ m ∈ Finset.Icc 1 n,
          (if m ≤ k + 1 then rwRec 1 (min (n - 1) (n - m)) (k + 1 - m) else 0) -
        ∑ m ∈ Finset.Icc 1 (n - 1),
          (if m ≤ k then rwRec 0 (min (n - 1) (n - m - 1)) (k - m + 1) else 0) -
        ∑ m ∈ Finset.Icc 0 (n - 1),
          rwRec 2 (min (n - 1) m) 0 * rwRec 1 (min (n - 1) (n - m)) k) /
        (4 * (k : ℝ))
termination_by (n, if kind = 2 then n + 2 else n + 1 - k)
decreasing_by
  all_goals simp_wf
  all_goals split_ifs; omega

/-- Odd-order inner-region polynomial coefficients `a_{2n+1, k}` of
`ψ_{2n+1}(x) = ∑_{k=1}^n a_{2n+1, k} x^{2k-1}` (`\eqref{ex4:rec1}`). -/
def rwOddCoeff (n k : ℕ) : ℝ :=
  rwRec 0 n k

/-- Even-order inner-region polynomial coefficients `a_{2n, k}` of
`ψ_{2n}(x) = ∑_{k=0}^{n-1} a_{2n, k} x^{2k}` (`\eqref{ex4:rec2}`). -/
def rwEvenCoeff (n k : ℕ) : ℝ :=
  rwRec 1 n k

/-- Perturbation coefficients `λ_n` of the leading Rossby-wave eigenvalue
`λ ~ ∑_{n=0}^∞ ε^{2n} λ_n` (`\eqref{ex4:exp}`). -/
def rwEigenvalue (n : ℕ) : ℝ :=
  rwRec 2 n 0

@[simp]
theorem rwOddCoeff_zero (k : ℕ) : rwOddCoeff 0 k = 0 := by
  rw [rwOddCoeff, rwRec]; simp

@[simp]
theorem rwOddCoeff_of_zero_idx (n : ℕ) : rwOddCoeff n 0 = 0 := by
  rw [rwOddCoeff, rwRec]; simp

@[simp]
theorem rwOddCoeff_of_lt {n k : ℕ} (hk : n < k) : rwOddCoeff n k = 0 := by
  rw [rwOddCoeff, rwRec]
  simp only [show (0 : ℕ) ≠ 2 by decide, ↓reduceIte]
  split_ifs <;> simp_all

@[simp]
theorem rwEvenCoeff_zero_zero : rwEvenCoeff 0 0 = 1 := by
  rw [rwEvenCoeff, rwRec]; simp

@[simp]
theorem rwEvenCoeff_zero_of_ne_zero {k : ℕ} (hk : k ≠ 0) : rwEvenCoeff 0 k = 0 := by
  rw [rwEvenCoeff, rwRec]; simp [hk]

@[simp]
theorem rwEvenCoeff_of_ne_zero_zero {n : ℕ} (hn : n ≠ 0) : rwEvenCoeff n 0 = 0 := by
  rw [rwEvenCoeff, rwRec]; simp [hn]

@[simp]
theorem rwEvenCoeff_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) : rwEvenCoeff n k = 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [rwEvenCoeff, rwRec]
  simp [hn0, hk]

@[simp]
theorem rwEigenvalue_zero : rwEigenvalue 0 = 0 := by
  rw [rwEigenvalue, rwRec]; simp

@[simp]
theorem rwEigenvalue_one : rwEigenvalue 1 = 1 := by
  rw [rwEigenvalue, rwRec]; simp

theorem rwEigenvalue_of_two_le {n : ℕ} (hn : 2 ≤ n) : rwEigenvalue n = 2 * rwEvenCoeff n 1 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  rw [rwEigenvalue, rwRec, rwEvenCoeff]
  simp [hn0, hn1]

/-- Coupled odd-order coefficient recurrence (`\eqref{ex4:rec1}`) determining `a_{2n+1, k}` for
`1 ≤ k ≤ n` from `k = n` down to `1`. -/
theorem rwOddCoeff_recurrence {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    2 * (2 * (k : ℝ) - 1) * rwOddCoeff n k =
      2 * (k : ℝ) * (2 * (k : ℝ) + 1) * rwOddCoeff n (k + 1) +
        ∑ m ∈ Finset.Icc 1 n, (if m ≤ k then rwOddCoeff (n - m) (k - m + 1) else 0) -
        ∑ m ∈ Finset.Icc 1 n, (if m ≤ k then rwEvenCoeff (n - m) (k - m) else 0) -
        ∑ m ∈ Finset.Icc 0 (n - 1), rwEigenvalue m * rwOddCoeff (n - m) k := by
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hnk : ¬ n < k := Nat.not_lt.mpr hkn
  have hden' : 2 * (k : ℝ) - 1 ≠ 0 := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    linarith
  simp only [rwOddCoeff, rwEvenCoeff, rwEigenvalue]
  rw [rwRec]
  simp only [show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, hn0, hk0, hnk, or_self]
  have hs1 : ∑ m ∈ Finset.Icc 1 n,
      (if m ≤ k then rwRec 0 (min (n - 1) (n - m)) (k - m + 1) else 0) =
      ∑ m ∈ Finset.Icc 1 n, (if m ≤ k then rwRec 0 (n - m) (k - m + 1) else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [Nat.min_eq_right (by omega)]
  have hs2 : ∑ m ∈ Finset.Icc 1 n,
      (if m ≤ k then rwRec 1 (min (n - 1) (n - m)) (k - m) else 0) =
      ∑ m ∈ Finset.Icc 1 n, (if m ≤ k then rwRec 1 (n - m) (k - m) else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [Nat.min_eq_right (by omega)]
  have hs3 : ∑ m ∈ Finset.Icc 0 (n - 1),
      rwRec 2 (min (n - 1) m) 0 * rwRec 0 (min (n - 1) (n - m)) k =
      ∑ m ∈ Finset.Icc 0 (n - 1), rwRec 2 m 0 * rwRec 0 (n - m) k := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    by_cases hm0 : m = 0
    · subst hm0
      have hz : rwRec 2 0 0 = 0 := by rw [rwRec]; simp
      simp [hz]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  rw [hs1, hs2, hs3]
  field_simp [hden']

/-- Coupled even-order coefficient recurrence (`\eqref{ex4:rec2}`) determining `a_{2n, k}` for
`1 ≤ k ≤ n - 1` from `k = n - 1` down to `1`. -/
theorem rwEvenCoeff_recurrence {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    4 * (k : ℝ) * rwEvenCoeff n k =
      (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * rwEvenCoeff n (k + 1) +
        ∑ m ∈ Finset.Icc 1 n, (if m ≤ k + 1 then rwEvenCoeff (n - m) (k + 1 - m) else 0) -
        ∑ m ∈ Finset.Icc 1 (n - 1),
          (if m ≤ k then rwOddCoeff (n - m - 1) (k - m + 1) else 0) -
        ∑ m ∈ Finset.Icc 0 (n - 1), rwEigenvalue m * rwEvenCoeff (n - m) k := by
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hnk : ¬ n ≤ k := by omega
  have hden : (k : ℝ) ≠ 0 := by positivity
  simp only [rwOddCoeff, rwEvenCoeff, rwEigenvalue]
  rw [rwRec]
  simp only [show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
    hn0, hk0, hnk, or_self]
  have hs1 : ∑ m ∈ Finset.Icc 1 n,
      (if m ≤ k + 1 then rwRec 1 (min (n - 1) (n - m)) (k + 1 - m) else 0) =
      ∑ m ∈ Finset.Icc 1 n, (if m ≤ k + 1 then rwRec 1 (n - m) (k + 1 - m) else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [Nat.min_eq_right (by omega)]
  have hs2 : ∑ m ∈ Finset.Icc 1 (n - 1),
      (if m ≤ k then rwRec 0 (min (n - 1) (n - m - 1)) (k - m + 1) else 0) =
      ∑ m ∈ Finset.Icc 1 (n - 1), (if m ≤ k then rwRec 0 (n - m - 1) (k - m + 1) else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [Nat.min_eq_right (by omega)]
  have hs3 : ∑ m ∈ Finset.Icc 0 (n - 1),
      rwRec 2 (min (n - 1) m) 0 * rwRec 1 (min (n - 1) (n - m)) k =
      ∑ m ∈ Finset.Icc 0 (n - 1), rwRec 2 m 0 * rwRec 1 (n - m) k := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    by_cases hm0 : m = 0
    · subst hm0
      have hz : rwRec 2 0 0 = 0 := by rw [rwRec]; simp
      simp [hz]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  rw [hs1, hs2, hs3]
  field_simp [hden]

/-- Inner-region perturbation polynomial `ψ_n(x)` (`\eqref{ex4:exp}`): `ψ_0 = 1`, `ψ_1 = 0`,
`ψ_{2n+1}(x) = ∑_{k=1}^n a_{2n+1, k} x^{2k-1}`, and
`ψ_{2n+2}(x) = ∑_{k=1}^n a_{2n+2, k} x^{2k}`. -/
def rwPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 0
  | n + 2 =>
      if Odd n then
        ∑ k ∈ Finset.Icc 1 (n / 2 + 1),
          Polynomial.monomial (2 * k - 1) (rwOddCoeff (n / 2 + 1) k)
      else
        ∑ k ∈ Finset.Icc 1 (n / 2),
          Polynomial.monomial (2 * k) (rwEvenCoeff (n / 2 + 1) k)

@[simp]
theorem rwPoly_zero : rwPoly 0 = 1 := by
  rw [rwPoly]

@[simp]
theorem rwPoly_one : rwPoly 1 = 0 := by
  rw [rwPoly]

theorem rwPoly_two_mul_add_one (n : ℕ) :
    rwPoly (2 * n + 1) =
      ∑ k ∈ Finset.Icc 1 n, Polynomial.monomial (2 * k - 1) (rwOddCoeff n k) := by
  cases n with
  | zero => simp [rwPoly]
  | succ m =>
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hdiv : (2 * m + 1) / 2 + 1 = m + 1 := by omega
    rw [hidx, rwPoly, ite_eq_left_iff.mpr fun h ↦ absurd hodd h, hdiv]

theorem rwPoly_two_mul_add_two (n : ℕ) :
    rwPoly (2 * n + 2) =
      ∑ k ∈ Finset.Icc 1 n, Polynomial.monomial (2 * k) (rwEvenCoeff (n + 1) k) := by
  have hidx : 2 * n + 2 = (2 * n) + 2 := by omega
  have hnodd : ¬ Odd (2 * n) := Nat.not_odd_iff_even.mpr ⟨n, by omega⟩
  have hdiv : (2 * n) / 2 = n := by omega
  rw [hidx, rwPoly, ite_eq_right_iff.mpr fun h ↦ absurd h hnodd, hdiv]

@[simp]
theorem rwPoly_two : rwPoly 2 = 0 := by
  simpa using rwPoly_two_mul_add_two 0

@[simp]
theorem rwPoly_three : rwPoly 3 = -(1 / 2 : ℝ) • Polynomial.X := by
  have hrec := rwOddCoeff_recurrence (n := 1) (k := 1) le_rfl le_rfl
  simp only [Nat.cast_one, Nat.reduceAdd, Nat.sub_self, Finset.Icc_self,
    Finset.sum_singleton, le_rfl, ↓reduceIte, rwOddCoeff_of_lt (by omega : (1 : ℕ) < 2),
    rwOddCoeff_zero, rwEvenCoeff_zero_zero, rwEigenvalue_zero, zero_mul] at hrec
  have ha31 : rwOddCoeff 1 1 = -1 / 2 := by linarith
  have h3 := rwPoly_two_mul_add_one 1
  simp only [Finset.Icc_self, Finset.sum_singleton, ha31] at h3
  rw [h3]
  ext d
  change (Polynomial.monomial 1 (-1 / 2 : ℝ)).coeff d = _
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply,
    Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  split_ifs
  · ring
  · ring

@[simp]
theorem rwEigenvalue_two : rwEigenvalue 2 = 1 / 2 := by
  have hrec := rwEvenCoeff_recurrence (n := 2) (k := 1) le_rfl (by omega : 1 ≤ 2 - 1)
  have hsum1 : ∑ m ∈ Finset.Icc 1 2,
      (if m ≤ 1 + 1 then rwEvenCoeff (2 - m) (1 + 1 - m) else 0) = 1 := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
    simp
  have hsum2 : ∑ m ∈ Finset.Icc 1 (2 - 1),
      (if m ≤ 1 then rwOddCoeff (2 - m - 1) (1 - m + 1) else 0) = 0 := by
    simp
  have hsum3 : ∑ m ∈ Finset.Icc 0 (2 - 1), rwEigenvalue m * rwEvenCoeff (2 - m) 1 = 0 := by
    rw [Finset.sum_Icc_succ_top (by omega : 0 ≤ 1)]
    simp
  rw [hsum1, hsum2, hsum3, rwEvenCoeff_of_le (by omega : 1 ≤ 2) (by omega : 2 ≤ 2)] at hrec
  push_cast at hrec
  have ha41 : rwEvenCoeff 2 1 = 1 / 4 := by linarith
  rw [rwEigenvalue_of_two_le (by omega : 2 ≤ 2), ha41]
  norm_num

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem coeff_rwPoly_odd (r d : ℕ) :
    (rwPoly (2 * r + 1)).coeff d = if Odd d then rwOddCoeff r ((d + 1) / 2) else 0 := by
  rw [rwPoly_two_mul_add_one, coeff_finset_sum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hd : Odd d
  · simp only [hd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hd
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    by_cases hm : m + 1 ∈ Finset.Icc 1 r
    · rw [Finset.sum_eq_single (m + 1)]
      · simp [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      · intro k _ hne
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : k = m + 1) hne
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · refine (rwOddCoeff_of_lt ?_).symm
        rw [Finset.mem_Icc] at hm
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk hm
        exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨by omega, by omega⟩ hm
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨k - 1, by omega⟩ hd

private theorem coeff_rwPoly_even (r d : ℕ) :
    (rwPoly (2 * r)).coeff d = if Even d then rwEvenCoeff r (d / 2) else 0 := by
  cases r with
  | zero =>
    simp only [mul_zero, rwPoly_zero]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · simp only [Polynomial.coeff_one, hd0, ↓reduceIte]
      split_ifs with hev
      · obtain ⟨k, rfl⟩ := hev
        have hk0 : k + k ≠ 0 := hd0
        exact (rwEvenCoeff_zero_of_ne_zero (by omega : (k + k) / 2 ≠ 0)).symm
      · rfl
  | succ r' =>
    have hidx : 2 * (r' + 1) = 2 * r' + 2 := by omega
    rw [hidx, rwPoly_two_mul_add_two, coeff_finset_sum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hd : Even d
    · simp only [hd, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hd
      have hdiv : (k + k) / 2 = k := by omega
      rw [hdiv]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [rwEvenCoeff_of_ne_zero_zero (by omega : r' + 1 ≠ 0)]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        exact ite_eq_right_iff.mpr fun heq ↦ by omega
      · by_cases hkr : k ∈ Finset.Icc 1 r'
        · rw [Finset.sum_eq_single k]
          · simp [show 2 * k = k + k by omega]
          · intro j _ hne
            exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : j = k) hne
          · intro hnot; exact absurd hkr hnot
        · rw [Finset.sum_eq_zero]
          · refine (rwEvenCoeff_of_le (by omega : 1 ≤ r' + 1) ?_).symm
            rw [Finset.mem_Icc] at hkr
            omega
          · intro j hj
            rw [Finset.mem_Icc] at hj hkr
            exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨by omega, by omega⟩ hkr
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨j, by omega⟩ hd

private theorem coeff_neg_X_pow_mul (p : ℕ) (P : ℝ[X]) (d : ℕ) :
    ((-Polynomial.X) ^ p * P).coeff d =
      if p ≤ d then (-1 : ℝ) ^ p * P.coeff (d - p) else 0 := by
  have hneg : (-Polynomial.X : ℝ[X]) ^ p = Polynomial.C ((-1 : ℝ) ^ p) * Polynomial.X ^ p := by
    rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
  rw [hneg, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> ring

private theorem coeff_deriv2_sub_two_X_deriv (P : ℝ[X]) (d : ℕ) :
    (Polynomial.derivative (Polynomial.derivative P) -
        2 * Polynomial.X * Polynomial.derivative P).coeff d =
      (d + 2 : ℝ) * (d + 1 : ℝ) * P.coeff (d + 2) - 2 * (d : ℝ) * P.coeff d := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  cases d with
  | zero =>
    rw [mul_assoc (2 : ℝ[X]), Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul_zero]
    push_cast
    ring
  | succ d' =>
    rw [mul_assoc (2 : ℝ[X]), Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative]
    push_cast
    ring

/-- Coupled odd-order polynomial differential recurrence (line 880) satisfied by `ψ_{2n+1}` for
all `n ≥ 1`. -/
theorem rwPoly_odd_ode {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (Polynomial.derivative (rwPoly (2 * n + 1))) -
        2 * Polynomial.X * Polynomial.derivative (rwPoly (2 * n + 1)) +
        ∑ m ∈ Finset.Icc 1 n, (-Polynomial.X) ^ (2 * m - 2) * rwPoly (2 * (n - m) + 1) +
        ∑ m ∈ Finset.Icc 1 n, (-Polynomial.X) ^ (2 * m - 1) * rwPoly (2 * (n - m)) =
      ∑ m ∈ Finset.Icc 0 n, Polynomial.C (rwEigenvalue m) * rwPoly (2 * (n - m) + 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  ext d
  rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_deriv2_sub_two_X_deriv,
    coeff_finset_sum, coeff_finset_sum, coeff_finset_sum]
  simp only [coeff_neg_X_pow_mul, Polynomial.coeff_C_mul]
  by_cases hd : Odd d
  · obtain ⟨r, rfl⟩ := hd
    set k := r + 1
    have hd2_odd : Odd (2 * r + 1 + 2) := ⟨r + 1, by omega⟩
    have hd_odd : Odd (2 * r + 1) := ⟨r, rfl⟩
    rw [coeff_rwPoly_odd, coeff_rwPoly_odd,
      ite_eq_left_iff.mpr fun h ↦ absurd hd2_odd h,
      ite_eq_left_iff.mpr fun h ↦ absurd hd_odd h]
    have hdiv2 : (2 * r + 1 + 2 + 1) / 2 = k + 1 := by omega
    have hdiv0 : (2 * r + 1 + 1) / 2 = k := by omega
    rw [hdiv2, hdiv0]
    have hsum1 : ∑ m ∈ Finset.Icc 1 (n' + 1),
        (if 2 * m - 2 ≤ 2 * r + 1 then
          (-1 : ℝ) ^ (2 * m - 2) * (rwPoly (2 * (n' + 1 - m) + 1)).coeff (2 * r + 1 - (2 * m - 2))
        else 0) =
        ∑ m ∈ Finset.Icc 1 (n' + 1),
          (if m ≤ k then rwOddCoeff (n' + 1 - m) (k - m + 1) else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hcond : (2 * m - 2 ≤ 2 * r + 1) ↔ (m ≤ k) := by omega
      by_cases hmk : m ≤ k
      · have h2m : 2 * m - 2 ≤ 2 * r + 1 := hcond.mpr hmk
        have hsub_odd : Odd (2 * r + 1 - (2 * m - 2)) := ⟨r + 1 - m, by omega⟩
        have hsub_div : (2 * r + 1 - (2 * m - 2) + 1) / 2 = k - m + 1 := by omega
        have hpow_even : (-1 : ℝ) ^ (2 * m - 2) = 1 := Even.neg_one_pow ⟨m - 1, by omega⟩
        simp only [h2m, hmk, ↓reduceIte, coeff_rwPoly_odd, hsub_odd, hsub_div, hpow_even, one_mul]
      · have hn2m : ¬ 2 * m - 2 ≤ 2 * r + 1 := mt hcond.mp hmk
        simp only [hn2m, hmk, ↓reduceIte]
    have hsum2 : ∑ m ∈ Finset.Icc 1 (n' + 1),
        (if 2 * m - 1 ≤ 2 * r + 1 then
          (-1 : ℝ) ^ (2 * m - 1) * (rwPoly (2 * (n' + 1 - m))).coeff (2 * r + 1 - (2 * m - 1))
        else 0) =
        -∑ m ∈ Finset.Icc 1 (n' + 1),
          (if m ≤ k then rwEvenCoeff (n' + 1 - m) (k - m) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hcond : (2 * m - 1 ≤ 2 * r + 1) ↔ (m ≤ k) := by omega
      by_cases hmk : m ≤ k
      · have h2m : 2 * m - 1 ≤ 2 * r + 1 := hcond.mpr hmk
        have hsub_even : Even (2 * r + 1 - (2 * m - 1)) := ⟨r + 1 - m, by omega⟩
        have hsub_div : (2 * r + 1 - (2 * m - 1)) / 2 = k - m := by omega
        have hpow_odd : (-1 : ℝ) ^ (2 * m - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
        simp only [h2m, hmk, ↓reduceIte, coeff_rwPoly_even, hsub_even, hsub_div, hpow_odd]
        ring
      · have hn2m : ¬ 2 * m - 1 ≤ 2 * r + 1 := mt hcond.mp hmk
        simp only [hn2m, hmk, ↓reduceIte, neg_zero]
    have hsum3 : ∑ m ∈ Finset.Icc 0 (n' + 1),
        rwEigenvalue m * (rwPoly (2 * (n' + 1 - m) + 1)).coeff (2 * r + 1) =
        ∑ m ∈ Finset.Icc 0 (n' + 1 - 1), rwEigenvalue m * rwOddCoeff (n' + 1 - m) k := by
      rw [Finset.sum_Icc_succ_top (Nat.zero_le (n' + 1)), Nat.add_sub_cancel]
      simp only [Nat.sub_self, mul_zero, zero_add, rwPoly_one, Polynomial.coeff_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [coeff_rwPoly_odd, hd_odd, hdiv0, ↓reduceIte]
    rw [hsum1, hsum2, hsum3]
    have hlhs_cast :
        (((2 * r + 1 : ℕ) : ℝ) + 2) * (((2 * r + 1 : ℕ) : ℝ) + 1) * rwOddCoeff (n' + 1) (k + 1) -
          2 * ((2 * r + 1 : ℕ) : ℝ) * rwOddCoeff (n' + 1) k =
          2 * (k : ℝ) * (2 * (k : ℝ) + 1) * rwOddCoeff (n' + 1) (k + 1) -
            2 * (2 * (k : ℝ) - 1) * rwOddCoeff (n' + 1) k := by
      have hk_cast : (k : ℝ) = (r : ℝ) + 1 := by simp [k]
      push_cast
      rw [hk_cast]
      ring
    by_cases hkn : k ≤ n' + 1
    · have hrec := rwOddCoeff_recurrence (by omega : 1 ≤ k) hkn
      rw [hlhs_cast]
      linarith
    · have hnk1 : n' + 1 < k + 1 := by omega
      have hnk : n' + 1 < k := by omega
      rw [rwOddCoeff_of_lt hnk1, rwOddCoeff_of_lt hnk]
      have hs1_zero : ∑ m ∈ Finset.Icc 1 (n' + 1),
          (if m ≤ k then rwOddCoeff (n' + 1 - m) (k - m + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        split_ifs with hmk
        · dsimp only [k] at *
          exact rwOddCoeff_of_lt (by omega)
        · rfl
      have hs2_zero : ∑ m ∈ Finset.Icc 1 (n' + 1),
          (if m ≤ k then rwEvenCoeff (n' + 1 - m) (k - m) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        split_ifs with hmk
        · rcases eq_or_ne (n' + 1 - m) 0 with hnm0 | hnm0
          · rw [hnm0]
            exact rwEvenCoeff_zero_of_ne_zero (by omega)
          · exact rwEvenCoeff_of_le (by omega) (by omega)
        · rfl
      have hs3_zero : ∑ m ∈ Finset.Icc 0 (n' + 1 - 1),
          rwEigenvalue m * rwOddCoeff (n' + 1 - m) k = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        rw [rwOddCoeff_of_lt (by omega), mul_zero]
      rw [hs1_zero, hs2_zero, hs3_zero]
      ring
  · have hd2_nodd : ¬ Odd (d + 2) := fun ⟨m, hm⟩ ↦ hd ⟨m - 1, by omega⟩
    rw [coeff_rwPoly_odd, coeff_rwPoly_odd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd2_nodd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    have hsum1 : ∑ m ∈ Finset.Icc 1 (n' + 1),
        (if 2 * m - 2 ≤ d then
          (-1 : ℝ) ^ (2 * m - 2) * (rwPoly (2 * (n' + 1 - m) + 1)).coeff (d - (2 * m - 2))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      split_ifs with h2m
      · have hsub_nodd : ¬ Odd (d - (2 * m - 2)) := fun ⟨r, hr⟩ ↦ hd ⟨r + m - 1, by omega⟩
        simp [coeff_rwPoly_odd, hsub_nodd]
      · rfl
    have hsum2 : ∑ m ∈ Finset.Icc 1 (n' + 1),
        (if 2 * m - 1 ≤ d then
          (-1 : ℝ) ^ (2 * m - 1) * (rwPoly (2 * (n' + 1 - m))).coeff (d - (2 * m - 1))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      split_ifs with h2m
      · have hsub_neven : ¬ Even (d - (2 * m - 1)) := fun ⟨r, hr⟩ ↦ hd ⟨r + m - 1, by omega⟩
        simp [coeff_rwPoly_even, hsub_neven]
      · rfl
    have hsum3 : ∑ m ∈ Finset.Icc 0 (n' + 1),
        rwEigenvalue m * (rwPoly (2 * (n' + 1 - m) + 1)).coeff d = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [coeff_rwPoly_odd, hd]
    rw [hsum1, hsum2, hsum3]
    ring

/-- Coupled even-order polynomial differential recurrence (line 882) satisfied by `ψ_{2n}` for
all `n ≥ 1`. -/
theorem rwPoly_even_ode {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (Polynomial.derivative (rwPoly (2 * n))) -
        2 * Polynomial.X * Polynomial.derivative (rwPoly (2 * n)) +
        ∑ m ∈ Finset.Icc 1 n, (-Polynomial.X) ^ (2 * m - 2) * rwPoly (2 * (n - m)) +
        ∑ m ∈ Finset.Icc 1 (n - 1), (-Polynomial.X) ^ (2 * m - 1) * rwPoly (2 * (n - m) - 1) =
      ∑ m ∈ Finset.Icc 0 n, Polynomial.C (rwEigenvalue m) * rwPoly (2 * (n - m)) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  ext d
  rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_deriv2_sub_two_X_deriv,
    coeff_finset_sum, coeff_finset_sum, coeff_finset_sum]
  simp only [coeff_neg_X_pow_mul, Polynomial.coeff_C_mul]
  by_cases hd : Even d
  · obtain ⟨k, rfl⟩ := hd
    have hd2_even : Even (k + k + 2) := ⟨k + 1, by omega⟩
    have hd_even : Even (k + k) := ⟨k, rfl⟩
    rw [coeff_rwPoly_even, coeff_rwPoly_even,
      ite_eq_left_iff.mpr fun h ↦ absurd hd2_even h,
      ite_eq_left_iff.mpr fun h ↦ absurd hd_even h]
    have hdiv2 : (k + k + 2) / 2 = k + 1 := by omega
    have hdiv0 : (k + k) / 2 = k := by omega
    rw [hdiv2, hdiv0]
    have hsum1 : ∑ m ∈ Finset.Icc 1 (n' + 1),
        (if 2 * m - 2 ≤ k + k then
          (-1 : ℝ) ^ (2 * m - 2) * (rwPoly (2 * (n' + 1 - m))).coeff (k + k - (2 * m - 2))
        else 0) =
        ∑ m ∈ Finset.Icc 1 (n' + 1),
          (if m ≤ k + 1 then rwEvenCoeff (n' + 1 - m) (k + 1 - m) else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hcond : (2 * m - 2 ≤ k + k) ↔ (m ≤ k + 1) := by omega
      by_cases hmk : m ≤ k + 1
      · have h2m : 2 * m - 2 ≤ k + k := hcond.mpr hmk
        have hsub_even : Even (k + k - (2 * m - 2)) := ⟨k + 1 - m, by omega⟩
        have hsub_div : (k + k - (2 * m - 2)) / 2 = k + 1 - m := by omega
        have hpow_even : (-1 : ℝ) ^ (2 * m - 2) = 1 := Even.neg_one_pow ⟨m - 1, by omega⟩
        simp only [h2m, hmk, ↓reduceIte, coeff_rwPoly_even, hsub_even, hsub_div, hpow_even, one_mul]
      · have hn2m : ¬ 2 * m - 2 ≤ k + k := mt hcond.mp hmk
        simp only [hn2m, hmk, ↓reduceIte]
    have hsum2 : ∑ m ∈ Finset.Icc 1 (n' + 1 - 1),
        (if 2 * m - 1 ≤ k + k then
          (-1 : ℝ) ^ (2 * m - 1) * (rwPoly (2 * (n' + 1 - m) - 1)).coeff (k + k - (2 * m - 1))
        else 0) =
        -∑ m ∈ Finset.Icc 1 (n' + 1 - 1),
          (if m ≤ k then rwOddCoeff (n' + 1 - m - 1) (k - m + 1) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hcond : (2 * m - 1 ≤ k + k) ↔ (m ≤ k) := by omega
      by_cases hmk : m ≤ k
      · have h2m : 2 * m - 1 ≤ k + k := hcond.mpr hmk
        have hidx_odd : 2 * (n' + 1 - m) - 1 = 2 * (n' + 1 - m - 1) + 1 := by omega
        have hsub_odd : Odd (k + k - (2 * m - 1)) := ⟨k - m, by omega⟩
        have hsub_div : (k + k - (2 * m - 1) + 1) / 2 = k - m + 1 := by omega
        have hpow_odd : (-1 : ℝ) ^ (2 * m - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
        simp only [h2m, hmk, ↓reduceIte, hidx_odd, coeff_rwPoly_odd, hsub_odd, hsub_div, hpow_odd]
        ring
      · have hn2m : ¬ 2 * m - 1 ≤ k + k := mt hcond.mp hmk
        simp only [hn2m, hmk, ↓reduceIte, neg_zero]
    rw [hsum1, hsum2]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [zero_add, CharP.cast_eq_zero, mul_zero, sub_zero, ↓reduceIte,
        rwEvenCoeff_of_ne_zero_zero (by omega : n' + 1 ≠ 0), coeff_rwPoly_even, hd_even, hdiv0]
      have hs1_zero : ∑ m ∈ Finset.Icc 1 (n' + 1),
          (if m ≤ 1 then rwEvenCoeff (n' + 1 - m) (1 - m) else 0) =
          if n' = 0 then 1 else 0 := by
        rw [Finset.sum_eq_single 1]
        · simp only [le_rfl, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self]
          cases n' with
          | zero => simp
          | succ m' => simp [rwEvenCoeff_of_ne_zero_zero (by omega : m' + 1 ≠ 0)]
        · intro m hm hne
          rw [Finset.mem_Icc] at hm
          simp [show ¬ m ≤ 1 by omega]
        · intro hnot
          exact absurd (Finset.left_mem_Icc.mpr (by omega : 1 ≤ n' + 1)) hnot
      have hs2_zero : ∑ m ∈ Finset.Icc 1 (n' + 1 - 1),
          (if m ≤ 0 then rwOddCoeff (n' + 1 - m - 1) (0 - m + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        simp [show ¬ m ≤ 0 by omega]
      have hs3_zero : ∑ m ∈ Finset.Icc 0 (n' + 1), rwEigenvalue m * rwEvenCoeff (n' + 1 - m) 0 =
          rwEigenvalue (n' + 1) := by
        rw [Finset.sum_Icc_succ_top (Nat.zero_le (n' + 1))]
        have hhead : ∑ m ∈ Finset.Icc 0 n', rwEigenvalue m * rwEvenCoeff (n' + 1 - m) 0 = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          rw [rwEvenCoeff_of_ne_zero_zero (by omega : n' + 1 - m ≠ 0), mul_zero]
        rw [hhead, zero_add, Nat.sub_self, rwEvenCoeff_zero_zero, mul_one]
      rw [hs1_zero, hs2_zero, hs3_zero]
      cases n' with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [rwEigenvalue_of_two_le (by omega : 2 ≤ m' + 1 + 1)]
        ring
    · have hsum3 : ∑ m ∈ Finset.Icc 0 (n' + 1),
          rwEigenvalue m * (rwPoly (2 * (n' + 1 - m))).coeff (k + k) =
          ∑ m ∈ Finset.Icc 0 (n' + 1 - 1), rwEigenvalue m * rwEvenCoeff (n' + 1 - m) k := by
        rw [Finset.sum_Icc_succ_top (Nat.zero_le (n' + 1)), Nat.add_sub_cancel]
        simp only [Nat.sub_self, mul_zero, rwPoly_zero, Polynomial.coeff_one,
          Nat.add_eq_zero_iff, hk0, and_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [coeff_rwPoly_even, hd_even, hdiv0, ↓reduceIte]
      rw [hsum3]
      have hlhs_cast :
          (((k + k : ℕ) : ℝ) + 2) * (((k + k : ℕ) : ℝ) + 1) * rwEvenCoeff (n' + 1) (k + 1) -
            2 * ((k + k : ℕ) : ℝ) * rwEvenCoeff (n' + 1) k =
            (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * rwEvenCoeff (n' + 1) (k + 1) -
              4 * (k : ℝ) * rwEvenCoeff (n' + 1) k := by
        push_cast
        ring
      by_cases hkn : k ≤ n' + 1 - 1
      · have hrec := rwEvenCoeff_recurrence (by omega : 1 ≤ k) hkn
        rw [hlhs_cast]
        linarith
      · rw [rwEvenCoeff_of_le (by omega : 1 ≤ n' + 1) (by omega : n' + 1 ≤ k + 1),
          rwEvenCoeff_of_le (by omega : 1 ≤ n' + 1) (by omega : n' + 1 ≤ k)]
        have hs1_zero : ∑ m ∈ Finset.Icc 1 (n' + 1),
            (if m ≤ k + 1 then rwEvenCoeff (n' + 1 - m) (k + 1 - m) else 0) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          split_ifs with hmk
          · rcases eq_or_ne (n' + 1 - m) 0 with hnm0 | hnm0
            · rw [hnm0]
              exact rwEvenCoeff_zero_of_ne_zero (by omega)
            · exact rwEvenCoeff_of_le (by omega) (by omega)
          · rfl
        have hs2_zero : ∑ m ∈ Finset.Icc 1 (n' + 1 - 1),
            (if m ≤ k then rwOddCoeff (n' + 1 - m - 1) (k - m + 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          split_ifs with hmk
          · exact rwOddCoeff_of_lt (by omega)
          · rfl
        have hs3_zero : ∑ m ∈ Finset.Icc 0 (n' + 1 - 1),
            rwEigenvalue m * rwEvenCoeff (n' + 1 - m) k = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          rw [rwEvenCoeff_of_le (by omega) (by omega), mul_zero]
        rw [hs1_zero, hs2_zero, hs3_zero]
        ring
  · have hd2_neven : ¬ Even (d + 2) := fun ⟨k, hk⟩ ↦ hd ⟨k - 1, by omega⟩
    rw [coeff_rwPoly_even, coeff_rwPoly_even,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd2_neven,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    have hsum1 : ∑ m ∈ Finset.Icc 1 (n' + 1),
        (if 2 * m - 2 ≤ d then
          (-1 : ℝ) ^ (2 * m - 2) * (rwPoly (2 * (n' + 1 - m))).coeff (d - (2 * m - 2))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      split_ifs with h2m
      · have hsub_neven : ¬ Even (d - (2 * m - 2)) := fun ⟨k, hk⟩ ↦ hd ⟨k + m - 1, by omega⟩
        simp [coeff_rwPoly_even, hsub_neven]
      · rfl
    have hsum2 : ∑ m ∈ Finset.Icc 1 (n' + 1 - 1),
        (if 2 * m - 1 ≤ d then
          (-1 : ℝ) ^ (2 * m - 1) * (rwPoly (2 * (n' + 1 - m) - 1)).coeff (d - (2 * m - 1))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      split_ifs with h2m
      · have hidx_odd : 2 * (n' + 1 - m) - 1 = 2 * (n' + 1 - m - 1) + 1 := by omega
        have hsub_nodd : ¬ Odd (d - (2 * m - 1)) := fun ⟨k, hk⟩ ↦ hd ⟨k + m, by omega⟩
        simp [hidx_odd, coeff_rwPoly_odd, hsub_nodd]
      · rfl
    have hsum3 : ∑ m ∈ Finset.Icc 0 (n' + 1),
        rwEigenvalue m * (rwPoly (2 * (n' + 1 - m))).coeff d = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [coeff_rwPoly_even, hd]
    rw [hsum1, hsum2, hsum3]
    ring

/-! ### Section 4.2: Outer region singulant, amplitude, and first-order mode -/

/-- Outer-region singulant `χ(X) = 1 - X²` governing the factorial/power divergence of `ψ_n`
(`\eqref{ex4part1}`). -/
def rwSingulant (X : ℝ) : ℝ :=
  1 - X ^ 2

@[simp]
theorem rwSingulant_neg_one : rwSingulant (-1) = 0 := by
  simp [rwSingulant]

@[simp]
theorem rwSingulant_one : rwSingulant 1 = 0 := by
  simp [rwSingulant]

theorem hasDerivAt_rwSingulant (X : ℝ) :
    HasDerivAt rwSingulant (-2 * X) X := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * X) X := by
    have h0 := hasDerivAt_pow 2 X
    norm_num at h0
    exact h0
  refine ((hasDerivAt_const X (1 : ℝ)).sub hpow).congr_deriv ?_
  ring

/-- Singulant eikonal equation `χ'(X) = -2X` (line 948). -/
theorem deriv_rwSingulant (X : ℝ) : deriv rwSingulant X = -2 * X :=
  (hasDerivAt_rwSingulant X).deriv

/-- Outer-region late-term amplitude `G(Λ, X) = Λ / X` (`\eqref{ex4part1}`). -/
def rwAmplitude (Λ X : ℝ) : ℝ :=
  Λ / X

theorem hasDerivAt_rwAmplitude (Λ : ℝ) {X : ℝ} (hX : X ≠ 0) :
    HasDerivAt (rwAmplitude Λ) (-Λ / X ^ 2) X := by
  refine ((hasDerivAt_const X Λ).div (hasDerivAt_id X) hX).congr_deriv ?_
  simp only [id_eq]
  ring

/-- Outer-region amplitude transport equation `G + X G' = 0` for `X ≠ 0` (line 954). -/
theorem rwAmplitude_ode (Λ : ℝ) {X : ℝ} (hX : X ≠ 0) :
    rwAmplitude Λ X + X * deriv (rwAmplitude Λ) X = 0 := by
  rw [(hasDerivAt_rwAmplitude Λ hX).deriv]
  simp only [rwAmplitude]
  field_simp [hX]
  ring

/-- First-order outer-region mode `ψ_1(X) = -(1/2) log(1 + X)` for `X > -1` (line 935). -/
def rwOuterOne (X : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 + X)

@[simp]
theorem rwOuterOne_zero : rwOuterOne 0 = 0 := by
  simp [rwOuterOne]

theorem hasDerivAt_rwOuterOne {X : ℝ} (hX : -1 < X) :
    HasDerivAt rwOuterOne (-(1 / (2 * (1 + X)))) X := by
  have h1X : 1 + X ≠ 0 := by linarith
  have hd : HasDerivAt (fun x : ℝ ↦ 1 + x) (0 + 1) X :=
    (hasDerivAt_const X (1 : ℝ)).add (hasDerivAt_id X)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((0 + 1) / (1 + X)) X :=
    hd.log h1X
  refine (hlog.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  field_simp [h1X]
  ring

/-- First-order outer ODE `-2X ψ_1'(X) + 1 / (1 + X) = 1` for `X > -1` (line 932). -/
theorem rwOuterOne_ode {X : ℝ} (hX : -1 < X) :
    -2 * X * deriv rwOuterOne X + 1 / (1 + X) = 1 := by
  have h1X : 1 + X ≠ 0 := by linarith
  rw [(hasDerivAt_rwOuterOne hX).deriv]
  field_simp [h1X]
  ring

/-! ### Section 4.3: Inner region near `X = -1` and Stokes multiplier `Λ = -1/2` -/

/-- Leading inner-region solution near `X = -1`:
`ψ̂_0(x̂) = β_1 + β_2 e^{-2x̂} - (1/2) log x̂ + (1/2) e^{-2x̂} Ei(2x̂)` (line 1009). -/
def rwInnerZero (β₁ β₂ x : ℝ) : ℝ :=
  β₁ + β₂ * Real.exp (-2 * x) - (1 / 2) * Real.log x +
    (1 / 2) * Real.exp (-2 * x) * expIntegral (2 * x)

theorem hasDerivAt_rwInnerZero (β₁ β₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rwInnerZero β₁ β₂)
      (-2 * β₂ * Real.exp (-2 * x) - Real.exp (-2 * x) * expIntegral (2 * x)) x := by
  have h2x : 2 * x ≠ 0 := by positivity
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * x)) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2 * 1) x :=
      (hasDerivAt_id x).const_mul (-2)
    have hc := (Real.hasDerivAt_exp (-2 * x)).comp x hl
    refine hc.congr_deriv ?_
    ring
  have hei : HasDerivAt (fun t : ℝ ↦ expIntegral (2 * t)) (Real.exp (2 * x) / x) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x :=
      (hasDerivAt_id x).const_mul 2
    have hc := (hasDerivAt_expIntegral h2x).comp x hl
    refine hc.congr_deriv ?_
    field_simp [hx.ne']
  have hprod : HasDerivAt (fun t : ℝ ↦ (1 / 2) * Real.exp (-2 * t) * expIntegral (2 * t))
      (-Real.exp (-2 * x) * expIntegral (2 * x) + 1 / (2 * x)) x := by
    have hp := (hexp.const_mul (1 / 2 : ℝ)).mul hei
    refine hp.congr_deriv ?_
    have hexp_cancel : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc
      1 / 2 * (-2 * Real.exp (-2 * x)) * expIntegral (2 * x) +
          1 / 2 * Real.exp (-2 * x) * (Real.exp (2 * x) / x)
        = -Real.exp (-2 * x) * expIntegral (2 * x) +
            (Real.exp (-2 * x) * Real.exp (2 * x)) / (2 * x) := by ring
      _ = -Real.exp (-2 * x) * expIntegral (2 * x) + 1 / (2 * x) := by
            rw [hexp_cancel]
  have htot := (((hasDerivAt_const x β₁).add (hexp.const_mul β₂)).sub
    ((Real.hasDerivAt_log hx.ne').const_mul (1 / 2 : ℝ))).add hprod
  refine htot.congr_deriv ?_
  field_simp [hx.ne']
  ring

/-- Inner-region leading ODE `ψ̂_0''(x̂) + 2 ψ̂_0'(x̂) + 1 / x̂ = 0` for all `x̂ > 0`
(line 1005). -/
theorem rwInnerZero_ode (β₁ β₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (rwInnerZero β₁ β₂)) x + 2 * deriv (rwInnerZero β₁ β₂) x + 1 / x = 0 := by
  have hd1 : deriv (rwInnerZero β₁ β₂) x =
      -2 * β₂ * Real.exp (-2 * x) - Real.exp (-2 * x) * expIntegral (2 * x) :=
    (hasDerivAt_rwInnerZero β₁ β₂ hx).deriv
  have hev : deriv (rwInnerZero β₁ β₂) =ᶠ[𝓝 x]
      (fun t : ℝ ↦ -2 * β₂ * Real.exp (-2 * t) - Real.exp (-2 * t) * expIntegral (2 * t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    exact (hasDerivAt_rwInnerZero β₁ β₂ ht).deriv
  have h2x : 2 * x ≠ 0 := by positivity
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * x)) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2 * 1) x :=
      (hasDerivAt_id x).const_mul (-2)
    refine ((Real.hasDerivAt_exp (-2 * x)).comp x hl).congr_deriv ?_
    ring
  have hei : HasDerivAt (fun t : ℝ ↦ expIntegral (2 * t)) (Real.exp (2 * x) / x) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x :=
      (hasDerivAt_id x).const_mul 2
    refine ((hasDerivAt_expIntegral h2x).comp x hl).congr_deriv ?_
    field_simp [hx.ne']
  have hd2_rhs : HasDerivAt
      (fun t : ℝ ↦ -2 * β₂ * Real.exp (-2 * t) - Real.exp (-2 * t) * expIntegral (2 * t))
      (4 * β₂ * Real.exp (-2 * x) + 2 * Real.exp (-2 * x) * expIntegral (2 * x) - 1 / x) x := by
    have h1 := hexp.const_mul (-2 * β₂)
    have h2 := hexp.mul hei
    refine (h1.sub h2).congr_deriv ?_
    have hexp_cancel : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc
      -2 * β₂ * (-2 * Real.exp (-2 * x)) -
          ((-2 * Real.exp (-2 * x)) * expIntegral (2 * x) +
            Real.exp (-2 * x) * (Real.exp (2 * x) / x))
        = 4 * β₂ * Real.exp (-2 * x) + 2 * Real.exp (-2 * x) * expIntegral (2 * x) -
            (Real.exp (-2 * x) * Real.exp (2 * x)) / x := by ring
      _ = 4 * β₂ * Real.exp (-2 * x) + 2 * Real.exp (-2 * x) * expIntegral (2 * x) - 1 / x := by
            rw [hexp_cancel]
  have hd2 : deriv (deriv (rwInnerZero β₁ β₂)) x =
      4 * β₂ * Real.exp (-2 * x) + 2 * Real.exp (-2 * x) * expIntegral (2 * x) - 1 / x :=
    (hd2_rhs.congr_of_eventuallyEq hev).deriv
  rw [hd2, hd1]
  ring

/-- Leading large-`x̂` asymptotic `(1/2) e^{-2x̂} Ei(2x̂) · (4x̂) → 1` as `x̂ → +∞` (line 1009). -/
theorem tendsto_rwInnerZero_particular_mul :
    Tendsto (fun x : ℝ ↦ (1 / 2) * Real.exp (-2 * x) * expIntegral (2 * x) * (4 * x))
      atTop (𝓝 1) := by
  have hcomp := tendsto_expIntegral_div_exp_div_self.comp (tendsto_id.const_mul_atTop zero_lt_two)
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, id_eq]
  have h2x : 2 * x ≠ 0 := by positivity
  have hexp_neg : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [hexp_neg]
  field_simp [h2x, Real.exp_ne_zero]
  ring

/-- Stokes multiplier `Λ = -1 / 2` determined by matching near `X = -1` (line 1012). -/
def rwStokesMultiplier : ℝ :=
  -1 / 2

/-- Inner-outer matching identity `-Λ Γ(1) / 2 = 1 / 4` at `n = 2` (lines 996, 1009–1012). -/
theorem rwStokesMultiplier_matching :
    -rwStokesMultiplier * Real.Gamma 1 / 2 = 1 / 4 := by
  rw [rwStokesMultiplier, Real.Gamma_one]
  norm_num

/-- Uniqueness of the Stokes multiplier `Λ = -1 / 2` from `-Λ Γ(1) / 2 = 1 / 4` (line 1012). -/
theorem rwStokesMultiplier_eq_of_matching {Λ : ℝ}
    (hmatch : -Λ * Real.Gamma 1 / 2 = 1 / 4) :
    Λ = rwStokesMultiplier := by
  rw [Real.Gamma_one] at hmatch
  rw [rwStokesMultiplier]
  linarith

/-! ### Section 4.4 & Section 4.5: Boundary layer near `X = 0` and eigenvalue asymptotics -/

/-- General boundary-layer solution
`H(ξ) = α_1 + α_2 ∫₀^ξ e^{t²} dt + ∫₀^ξ e^{t²} ∫₀^t e^{-p²} dp dt` near `X = 0` (line 1037). -/
def rwBoundaryLayer (α₁ α₂ ξ : ℝ) : ℝ :=
  α₁ + α₂ * rwComplementary ξ + rwParticular ξ

/-- Boundary-layer differential equation `H''(ξ) - 2ξ H'(ξ) = 1` on `ℝ` (line 1035). -/
theorem rwBoundaryLayer_ode_applied (α₁ α₂ ξ : ℝ) :
    deriv (deriv (rwBoundaryLayer α₁ α₂)) ξ - 2 * ξ * deriv (rwBoundaryLayer α₁ α₂) ξ = 1 :=
  rwBoundaryLayer_ode α₁ α₂ ξ

private theorem tendsto_mul_exp_neg_sq_atTop :
    Tendsto (fun ξ : ℝ ↦ ξ * Real.exp (-(ξ ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun ξ : ℝ ↦ ξ * Real.exp (-ξ)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)

/-- Positive-axis Stokes asymptotic `H(ξ) / (e^{ξ²} / ξ) → α_2 / 2 + √π / 4` as `ξ → +∞`
(line 1050). -/
theorem tendsto_rwBoundaryLayer_div_atTop (α₁ α₂ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ rwBoundaryLayer α₁ α₂ ξ / (Real.exp (ξ ^ 2) / ξ))
      atTop (𝓝 (α₂ / 2 + Real.sqrt Real.pi / 4)) := by
  have h0 : Tendsto (fun ξ : ℝ ↦ α₁ * (ξ * Real.exp (-(ξ ^ 2)))) atTop (𝓝 0) := by
    simpa using tendsto_mul_exp_neg_sq_atTop.const_mul α₁
  have hsum := (h0.add (tendsto_rwComplementary_div_atTop.const_mul α₂)).add
    tendsto_rwParticular_div_atTop
  have hlim : 0 + α₂ * (1 / 2) + Real.sqrt Real.pi / 4 = α₂ / 2 + Real.sqrt Real.pi / 4 := by ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  simp only [rwBoundaryLayer]
  rw [Real.exp_neg]
  field_simp [hξ.ne', Real.exp_ne_zero]

/-- Negative-axis Stokes asymptotic `H(ξ) / (e^{ξ²} / ξ) → α_2 / 2 - √π / 4` as `ξ → -∞`
(line 1047). -/
theorem tendsto_rwBoundaryLayer_div_atBot (α₁ α₂ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ rwBoundaryLayer α₁ α₂ ξ / (Real.exp (ξ ^ 2) / ξ))
      atBot (𝓝 (α₂ / 2 - Real.sqrt Real.pi / 4)) := by
  have h0 : Tendsto (fun ξ : ℝ ↦ α₁ * (ξ * Real.exp (-(ξ ^ 2)))) atBot (𝓝 0) := by
    have hneg := (tendsto_mul_exp_neg_sq_atTop.comp tendsto_neg_atBot_atTop).neg
    have hneg' : Tendsto (fun ξ : ℝ ↦ ξ * Real.exp (-(ξ ^ 2))) atBot (𝓝 0) := by
      rw [neg_zero] at hneg
      exact hneg.congr fun ξ ↦ by simp
    simpa using hneg'.const_mul α₁
  have hsum := (h0.add (tendsto_rwComplementary_div_atBot.const_mul α₂)).add
    tendsto_rwParticular_div_atBot
  have hlim : 0 + α₂ * (1 / 2) + -(Real.sqrt Real.pi / 4) =
      α₂ / 2 - Real.sqrt Real.pi / 4 := by ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with ξ hξ
  simp only [rwBoundaryLayer]
  rw [Real.exp_neg]
  field_simp [hξ.ne, Real.exp_ne_zero]

/-- Matched positive-axis algebraic tail `H'(ξ) / (-1 / (2ξ)) → 1` as `ξ → +∞` when
`α_2 = -√π / 2` cancels the `e^{ξ²} / ξ` exponential growth (line 1050). -/
theorem tendsto_deriv_rwBoundaryLayer_matched (α₁ : ℝ) :
    Tendsto (fun ξ : ℝ ↦
      deriv (rwBoundaryLayer α₁ (-Real.sqrt Real.pi / 2)) ξ / (-(1 / (2 * ξ))))
      atTop (𝓝 1) := by
  have heq : rwBoundaryLayer α₁ (-Real.sqrt Real.pi / 2) =
      fun x ↦ α₁ - (Real.sqrt Real.pi / 2) * rwComplementary x + rwParticular x := by
    ext x; unfold rwBoundaryLayer; ring
  rw [heq]
  exact tendsto_deriv_rwBoundaryLayer_matched_mul_atTop α₁

/-- Stokes matching system near `X = 0` across `ξ → -∞` and `ξ → +∞` (lines 1065, 1069, 1071),
uniquely forcing `α_2 = -√π / 2` and `Ω = -2 Λ / √π = 1 / √π`. -/
theorem rwStokesMatching_system {α₂ Ω : ℝ}
    (hneg : Ω * (α₂ / 2 - Real.sqrt Real.pi / 4) = -1 / 2)
    (hpos : Ω * (α₂ / 2 + Real.sqrt Real.pi / 4) = 0) :
    α₂ = -Real.sqrt Real.pi / 2 ∧
      Ω = -2 * rwStokesMultiplier / Real.sqrt Real.pi ∧
      Ω = 1 / Real.sqrt Real.pi := by
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hdiff : Ω * (Real.sqrt Real.pi / 2) = 1 / 2 := by
    linarith [show Ω * (α₂ / 2 + Real.sqrt Real.pi / 4) -
        Ω * (α₂ / 2 - Real.sqrt Real.pi / 4) = Ω * (Real.sqrt Real.pi / 2) by ring]
  have hΩ : Ω = 1 / Real.sqrt Real.pi := by
    apply mul_left_cancel₀ (show Real.sqrt Real.pi / 2 ≠ 0 by positivity)
    calc
      Real.sqrt Real.pi / 2 * Ω = Ω * (Real.sqrt Real.pi / 2) := by ring
      _ = 1 / 2 := hdiff
      _ = Real.sqrt Real.pi / 2 * (1 / Real.sqrt Real.pi) := by
            field_simp [hpi_ne]
  have hΩ_lam : Ω = -2 * rwStokesMultiplier / Real.sqrt Real.pi := by
    rw [hΩ, rwStokesMultiplier]
    ring
  have hΩ_ne : Ω ≠ 0 := by
    rw [hΩ]
    exact div_ne_zero one_ne_zero hpi_ne
  have hsum_zero : α₂ / 2 + Real.sqrt Real.pi / 4 = 0 :=
    (mul_eq_zero.mp hpos).resolve_left hΩ_ne
  have hα₂ : α₂ = -Real.sqrt Real.pi / 2 := by
    linarith
  exact ⟨hα₂, hΩ_lam, hΩ⟩

/-- Derivation of the Stokes parameters `α_2 = -√π / 2` and `Ω = 1 / √π` directly from the
asymptotic Van Dyke matching limits as `ξ → -∞` (matching `Λ = -1/2`) and `ξ → +∞` (matching `0`)
(lines 1063–1071). -/
theorem rwStokesMatching_from_limits {α₁ α₂ Ω : ℝ}
    (hlim_neg : Tendsto (fun ξ : ℝ ↦ Ω * rwBoundaryLayer α₁ α₂ ξ / (Real.exp (ξ ^ 2) / ξ))
      atBot (𝓝 rwStokesMultiplier))
    (hlim_pos : Tendsto (fun ξ : ℝ ↦ Ω * rwBoundaryLayer α₁ α₂ ξ / (Real.exp (ξ ^ 2) / ξ))
      atTop (𝓝 0)) :
    α₂ = -Real.sqrt Real.pi / 2 ∧
      Ω = -2 * rwStokesMultiplier / Real.sqrt Real.pi ∧
      Ω = 1 / Real.sqrt Real.pi := by
  have hb_neg : Tendsto (fun ξ : ℝ ↦ Ω * rwBoundaryLayer α₁ α₂ ξ / (Real.exp (ξ ^ 2) / ξ))
      atBot (𝓝 (Ω * (α₂ / 2 - Real.sqrt Real.pi / 4))) := by
    refine ((tendsto_rwBoundaryLayer_div_atBot α₁ α₂).const_mul Ω).congr fun ξ ↦ ?_
    ring
  have hb_pos : Tendsto (fun ξ : ℝ ↦ Ω * rwBoundaryLayer α₁ α₂ ξ / (Real.exp (ξ ^ 2) / ξ))
      atTop (𝓝 (Ω * (α₂ / 2 + Real.sqrt Real.pi / 4))) := by
    refine ((tendsto_rwBoundaryLayer_div_atTop α₁ α₂).const_mul Ω).congr fun ξ ↦ ?_
    ring
  have hneg := tendsto_nhds_unique hb_neg hlim_neg
  rw [rwStokesMultiplier] at hneg
  exact rwStokesMatching_system hneg (tendsto_nhds_unique hb_pos hlim_pos)

/-! ### Proof of the large-order Rossby-wave eigenvalue asymptotic (`\eqref{ex4omegan}`) -/

private def rwOddRhs (n j : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 n, if m ≤ j then rwOddCoeff (n - m) (j - m + 1) else 0) -
    (∑ m ∈ Finset.Icc 1 n, if m ≤ j then rwEvenCoeff (n - m) (j - m) else 0) -
    ∑ m ∈ Finset.Icc 0 (n - 1), rwEigenvalue m * rwOddCoeff (n - m) j

private def rwEvenRhs (n j : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 n, if m ≤ j + 1 then rwEvenCoeff (n - m) (j + 1 - m) else 0) -
    (∑ m ∈ Finset.Icc 1 (n - 1), if m ≤ j then rwOddCoeff (n - m - 1) (j - m + 1) else 0) -
    ∑ m ∈ Finset.Icc 0 (n - 1), rwEigenvalue m * rwEvenCoeff (n - m) j

private theorem rwOddCoeff_telescope {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    2 * (2 * (k : ℝ) - 1) * ((k - 1).factorial : ℝ) * rwOddCoeff n k =
      ∑ j ∈ Finset.Icc k n, ((j - 1).factorial : ℝ) * rwOddRhs n j := by
  obtain ⟨d, hd⟩ : ∃ d, k = n - d := ⟨n - k, by omega⟩
  induction d generalizing k with
  | zero =>
    rw [Nat.sub_zero] at hd
    subst k
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hrec := rwOddCoeff_recurrence hk1 le_rfl
    rw [rwOddCoeff_of_lt (by omega : n < n + 1)] at hrec
    unfold rwOddRhs
    linarith [congrArg (((n - 1).factorial : ℝ) * ·) hrec]
  | succ d ih =>
    have hk1_lt : k + 1 ≤ n := by omega
    have hnext := ih (k := k + 1) (by omega) hk1_lt (by omega)
    rw [Nat.add_sub_cancel] at hnext
    have hrec := rwOddCoeff_recurrence hk1 hkn
    have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.factorial_succ, Nat.sub_add_cancel hk1]
      push_cast; ring
    have hstep :
        2 * (k : ℝ) * (2 * (k : ℝ) + 1) * ((k - 1).factorial : ℝ) * rwOddCoeff n (k + 1) =
          2 * (2 * ((k + 1 : ℕ) : ℝ) - 1) * (k.factorial : ℝ) * rwOddCoeff n (k + 1) := by
      rw [hfac]; push_cast; ring
    have hIcc : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ← hnext]
    unfold rwOddRhs
    have hmul := congrArg (((k - 1).factorial : ℝ) * ·) hrec
    linarith [hstep, hmul]

private theorem rwEvenCoeff_telescope {n k : ℕ} (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    4 * (k : ℝ) * rwRho k * rwEvenCoeff n k =
      ∑ j ∈ Finset.Icc k (n - 1), rwRho j * rwEvenRhs n j := by
  obtain ⟨d, hd⟩ : ∃ d, k = n - 1 - d := ⟨n - 1 - k, by omega⟩
  induction d generalizing k with
  | zero =>
    rw [Nat.sub_zero] at hd
    subst hd
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hrec := rwEvenCoeff_recurrence hk1 le_rfl
    have htop : rwEvenCoeff n (n - 1 + 1) = 0 := by
      rw [show n - 1 + 1 = n by omega]
      exact rwEvenCoeff_of_le (by omega) le_rfl
    rw [htop] at hrec
    unfold rwEvenRhs
    linarith [congrArg (rwRho (n - 1) * ·) hrec]
  | succ d ih =>
    have hk1_le : k + 1 ≤ n - 1 := by omega
    have hnext := ih (k := k + 1) (by omega) hk1_le (by omega)
    have hrec := rwEvenCoeff_recurrence hk1 hkn
    have hstep :
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * rwRho k * rwEvenCoeff n (k + 1) =
          4 * ((k + 1 : ℕ) : ℝ) * rwRho (k + 1) * rwEvenCoeff n (k + 1) := by
      have hr := rwRho_step_mul k
      push_cast
      linarith [congrArg (· * rwEvenCoeff n (k + 1)) hr]
    have hIcc : Finset.Icc k (n - 1) = insert k (Finset.Icc (k + 1) (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ← hnext]
    unfold rwEvenRhs
    linarith [congrArg (rwRho k * ·) hrec]

private theorem rwOddRhs_top {n : ℕ} (hn1 : 1 ≤ n) : rwOddRhs n n = -1 := by
  unfold rwOddRhs
  have hs1 : ∑ m ∈ Finset.Icc 1 n,
      (if m ≤ n then rwOddCoeff (n - m) (n - m + 1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    simp [hm.2]
  have hs2 : ∑ m ∈ Finset.Icc 1 n,
      (if m ≤ n then rwEvenCoeff (n - m) (n - m) else 0) = 1 := by
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    have hrest : ∑ m ∈ Finset.Icc 1 (n - 1),
        (if m ≤ n then rwEvenCoeff (n - m) (n - m) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      simp [show m ≤ n by omega, rwEvenCoeff_of_le (by omega : 1 ≤ n - m) le_rfl]
    simp [hrest]
  have hs3 : ∑ m ∈ Finset.Icc 0 (n - 1), rwEigenvalue m * rwOddCoeff (n - m) n = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp [rwOddCoeff_of_lt (by omega : n - m < n)]
  rw [hs1, hs2, hs3]; ring

private theorem rwEvenRhs_top {n : ℕ} (hn2 : 2 ≤ n) : rwEvenRhs n (n - 1) = 1 := by
  unfold rwEvenRhs
  have hs1 : ∑ m ∈ Finset.Icc 1 n,
      (if m ≤ n - 1 + 1 then rwEvenCoeff (n - m) (n - 1 + 1 - m) else 0) = 1 := by
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    have hrest : ∑ m ∈ Finset.Icc 1 (n - 1),
        (if m ≤ n - 1 + 1 then rwEvenCoeff (n - m) (n - 1 + 1 - m) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hidx : n - 1 + 1 - m = n - m := by omega
      simp [show m ≤ n - 1 + 1 by omega, hidx, rwEvenCoeff_of_le (by omega : 1 ≤ n - m) le_rfl]
    rw [hrest, show n - 1 + 1 = n by omega]
    simp
  have hs2 : ∑ m ∈ Finset.Icc 1 (n - 1),
      (if m ≤ n - 1 then rwOddCoeff (n - m - 1) (n - 1 - m + 1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    simp [hm.2, rwOddCoeff_of_lt (by omega : n - m - 1 < n - 1 - m + 1)]
  have hs3 : ∑ m ∈ Finset.Icc 0 (n - 1), rwEigenvalue m * rwEvenCoeff (n - m) (n - 1) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp [rwEvenCoeff_of_le (by omega : 1 ≤ n - m) (by omega : n - m ≤ n - 1)]
  rw [hs1, hs2, hs3]; ring

private theorem rwStep_bounds {n : ℕ} (hn3 : 3 ≤ n)
    (hodd : ∀ r, 1 ≤ r → r < n → ∀ k ∈ Finset.Icc 1 r,
      2 * (2 * (k : ℝ) - 1) * ((k - 1).factorial : ℝ) * |rwOddCoeff r k| ≤
        rwCoCap r * ((r - 1).factorial : ℝ))
    (heven : ∀ r, 1 ≤ r → r < n → ∀ k ∈ Finset.Icc 1 (r - 1),
      4 * (k : ℝ) * rwRho k * |rwEvenCoeff r k| ≤ rwCeCap r * rwRho (r - 1)) :
    (∑ j ∈ Finset.Icc 1 (n - 1), |((j - 1).factorial : ℝ) * rwOddRhs n j| ≤
        ((n - 1).factorial : ℝ) * (rwOddMajorant rwCoCap rwCeCap n - 1)) ∧
      (∑ j ∈ Finset.Icc 1 (n - 2), |rwRho j * rwEvenRhs n j| ≤
        rwRho (n - 1) * rwEvenRemMajorant rwCoCap rwCeCap n) :=
  rwStep_bounds_gen rwOddCoeff_of_lt rwEvenCoeff_of_ne_zero_zero rwEvenCoeff_of_le
    rwEigenvalue_zero rwEigenvalue_one rwEigenvalue_of_two_le hn3 hodd heven

private theorem rwCoeff_cap_bounds (n : ℕ) :
    1 ≤ n →
      (∀ k ∈ Finset.Icc 1 n,
        2 * (2 * (k : ℝ) - 1) * ((k - 1).factorial : ℝ) * |rwOddCoeff n k| ≤
          rwCoCap n * ((n - 1).factorial : ℝ)) ∧
      (∀ k ∈ Finset.Icc 1 (n - 1),
        4 * (k : ℝ) * rwRho k * |rwEvenCoeff n k| ≤ rwCeCap n * rwRho (n - 1)) ∧
      (3 ≤ n → |2 * rwEigenvalue n - rwRho (n - 1)| ≤
        rwRho (n - 1) * rwEvenRemMajorant rwCoCap rwCeCap n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    by_cases hn2 : n ≤ 2
    · rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
      · refine ⟨fun k hk ↦ ?_, fun k hk ↦ by simp at hk, fun h3 ↦ by omega⟩
        have hk1 : k = 1 := by rw [Finset.mem_Icc] at hk; omega
        rw [hk1]
        have ht := rwOddCoeff_telescope (n := 1) (k := 1) le_rfl le_rfl
        simp only [Finset.Icc_self, Finset.sum_singleton, rwOddRhs_top le_rfl,
          Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, mul_neg] at ht
        have ha11 : rwOddCoeff 1 1 = -1 / 2 := by linarith
        rw [ha11]; simp; norm_num
      · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun h3 ↦ by omega⟩
        · have ht2 := rwOddCoeff_telescope (n := 2) (k := 2) (by omega) le_rfl
          simp only [Finset.Icc_self, Finset.sum_singleton, rwOddRhs_top (by omega : 1 ≤ 2),
            Nat.reduceSub, Nat.factorial_one, Nat.cast_one, Nat.cast_ofNat, mul_one, mul_neg] at ht2
          have ha22 : rwOddCoeff 2 2 = -1 / 6 := by linarith
          have hr1 := rwOddCoeff_recurrence (n := 1) (k := 1) le_rfl le_rfl
          simp only [Nat.cast_one, Nat.reduceAdd, Nat.sub_self, Finset.Icc_self,
            Finset.sum_singleton, le_rfl, ↓reduceIte, rwOddCoeff_of_lt (by omega : 1 < 2),
            rwOddCoeff_zero, rwEvenCoeff_zero_zero, rwEigenvalue_zero, zero_mul] at hr1
          have ha11 : rwOddCoeff 1 1 = -1 / 2 := by linarith
          have hr21 := rwOddCoeff_recurrence (n := 2) (k := 1) le_rfl (by omega)
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
            Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
            Finset.sum_Icc_succ_top (by omega : 0 ≤ 1)] at hr21
          simp only [Finset.Icc_self, Finset.sum_singleton, le_rfl, ↓reduceIte,
            show ¬ (2 : ℕ) ≤ 1 by omega, Nat.sub_self, Nat.reduceSub, Nat.reduceAdd,
            ha22, ha11, rwEvenCoeff_of_ne_zero_zero (by omega : 1 ≠ 0),
            rwEigenvalue_zero, rwEigenvalue_one, zero_mul, one_mul, Nat.cast_one] at hr21
          have ha21 : rwOddCoeff 2 1 = -1 / 2 := by linarith
          rcases (show k = 1 ∨ k = 2 by rw [Finset.mem_Icc] at hk; omega) with rfl | rfl
          · rw [ha21]; simp; norm_num
          · rw [ha22]; simp; norm_num
        · have hk1 : k = 1 := by rw [Finset.mem_Icc] at hk; omega
          rw [hk1]
          have he2 := rwEigenvalue_two
          rw [rwEigenvalue_of_two_le le_rfl] at he2
          have hae21 : rwEvenCoeff 2 1 = 1 / 4 := by linarith
          rw [hae21]; simp
    · have hn3 : 3 ≤ n := by omega
      have hstep := rwStep_bounds hn3
        (fun r hr1 hrlt ↦ (ih r hrlt hr1).1) (fun r hr1 hrlt ↦ (ih r hrlt hr1).2.1)
      have hmaj := rwMajorants_le_cap hn3
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun _ ↦ ?_⟩
      · rw [Finset.mem_Icc] at hk
        have htel := rwOddCoeff_telescope hk.1 hk.2
        have hpos_pre : 0 < 2 * (2 * (k : ℝ) - 1) * ((k - 1).factorial : ℝ) := by
          have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
          exact mul_pos (by linarith) (by positivity)
        have habs : 2 * (2 * (k : ℝ) - 1) * ((k - 1).factorial : ℝ) * |rwOddCoeff n k| =
            |∑ j ∈ Finset.Icc k n, ((j - 1).factorial : ℝ) * rwOddRhs n j| := by
          rw [← htel, abs_mul, abs_of_pos hpos_pre]
        calc
          2 * (2 * (k : ℝ) - 1) * ((k - 1).factorial : ℝ) * |rwOddCoeff n k|
            = |((n - 1).factorial : ℝ) * (-1) +
                ∑ j ∈ Finset.Icc k (n - 1), ((j - 1).factorial : ℝ) * rwOddRhs n j| := by
              rw [habs, show Finset.Icc k n = insert n (Finset.Icc k (n - 1)) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp; omega), rwOddRhs_top (by omega)]
          _ ≤ |((n - 1).factorial : ℝ) * (-1)| +
              |∑ j ∈ Finset.Icc k (n - 1), ((j - 1).factorial : ℝ) * rwOddRhs n j| :=
              abs_add_le _ _
          _ ≤ ((n - 1).factorial : ℝ) +
              ∑ j ∈ Finset.Icc k (n - 1), |((j - 1).factorial : ℝ) * rwOddRhs n j| := by
              refine add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _)
              rw [mul_neg_one, abs_neg, abs_of_nonneg (by positivity)]
          _ ≤ ((n - 1).factorial : ℝ) +
              ∑ j ∈ Finset.Icc 1 (n - 1), |((j - 1).factorial : ℝ) * rwOddRhs n j| := by
              refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
                fun _ _ _ ↦ abs_nonneg _)
              intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          _ ≤ rwCoCap n * ((n - 1).factorial : ℝ) := by
              have hcap := mul_le_mul_of_nonneg_right hmaj.1
                (by positivity : (0 : ℝ) ≤ ((n - 1).factorial : ℝ))
              linarith [hstep.1]
      · rw [Finset.mem_Icc] at hk
        have htel := rwEvenCoeff_telescope (by omega) hk.1 hk.2
        have hpos_pre : 0 < 4 * (k : ℝ) * rwRho k :=
          mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hk.1)) (rwRho_pos k)
        have habs : 4 * (k : ℝ) * rwRho k * |rwEvenCoeff n k| =
            |∑ j ∈ Finset.Icc k (n - 1), rwRho j * rwEvenRhs n j| := by
          rw [← htel, abs_mul, abs_of_pos hpos_pre]
        calc
          4 * (k : ℝ) * rwRho k * |rwEvenCoeff n k|
            = |rwRho (n - 1) +
                ∑ j ∈ Finset.Icc k (n - 2), rwRho j * rwEvenRhs n j| := by
              rw [habs, show Finset.Icc k (n - 1) = insert (n - 1) (Finset.Icc k (n - 2)) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp; omega), rwEvenRhs_top (by omega), mul_one]
          _ ≤ |rwRho (n - 1)| +
              |∑ j ∈ Finset.Icc k (n - 2), rwRho j * rwEvenRhs n j| :=
              abs_add_le _ _
          _ ≤ rwRho (n - 1) +
              ∑ j ∈ Finset.Icc k (n - 2), |rwRho j * rwEvenRhs n j| := by
              refine add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _)
              rw [abs_of_pos (rwRho_pos _)]
          _ ≤ rwRho (n - 1) +
              ∑ j ∈ Finset.Icc 1 (n - 2), |rwRho j * rwEvenRhs n j| := by
              refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
                fun _ _ _ ↦ abs_nonneg _)
              intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          _ ≤ rwCeCap n * rwRho (n - 1) := by
              have hcap := mul_le_mul_of_nonneg_right hmaj.2 (rwRho_pos (n - 1)).le
              linarith [hstep.2]
      · have htel := rwEvenCoeff_telescope (n := n) (k := 1) (by omega) le_rfl (by omega)
        rw [Nat.cast_one, mul_one, rwRho_one, mul_one,
          show 4 * rwEvenCoeff n 1 = 2 * rwEigenvalue n by
            rw [rwEigenvalue_of_two_le (by omega)]; ring,
          show Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp; omega), rwEvenRhs_top (by omega), mul_one] at htel
        have hdiff : 2 * rwEigenvalue n - rwRho (n - 1) =
            ∑ j ∈ Finset.Icc 1 (n - 2), rwRho j * rwEvenRhs n j := by linarith
        rw [hdiff]
        exact (Finset.abs_sum_le_sum_abs _ _).trans hstep.2

/-- Leading large-order asymptotic formula (`\eqref{ex4omegan}`) for the simplified Rossby-wave
eigenvalue perturbation coefficients: `λ_n / (Γ(n - 1/2) / √π) → 1` as `n → ∞`. -/
theorem rossbyWaveEigenvalueAsymptotic :
    Tendsto (fun n : ℕ ↦ rwEigenvalue n / (Real.Gamma (n - 1 / 2) / Real.sqrt Real.pi))
      atTop (𝓝 1) := by
  suffices hsub : Tendsto (fun n : ℕ ↦
      rwEigenvalue n / (Real.Gamma (n - 1 / 2) / Real.sqrt Real.pi) - 1) atTop (𝓝 0) by
    simpa using hsub.add_const (1 : ℝ)
  refine squeeze_zero_norm' ?_ tendsto_rwEvenRemMajorant_cap_zero
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [Real.norm_eq_abs, gamma_sub_half_div_sqrt_pi (by omega : 1 ≤ n)]
  have hr_pos := rwRho_pos (n - 1)
  have hrew : rwEigenvalue n / (rwRho (n - 1) / 2) - 1 =
      (2 * rwEigenvalue n - rwRho (n - 1)) / rwRho (n - 1) := by
    field_simp [hr_pos.ne']
  rw [hrew, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
  exact ((rwCoeff_cap_bounds n (by omega)).2.2 hn).trans_eq (mul_comm _ _)

/-- Matched-amplitude form of the Rossby-wave large-order eigenvalue asymptotic
`λ_n / (Ω Γ(n - 1/2)) → 1` for `Ω = 1 / √π` (`\eqref{ex4omegan}`, line 1071). -/
theorem rossbyWaveEigenvalueAsymptotic_matched {Ω : ℝ}
    (hΩ : Ω = 1 / Real.sqrt Real.pi) :
    Tendsto (fun n : ℕ ↦ rwEigenvalue n / (Ω * Real.Gamma (n - 1 / 2))) atTop (𝓝 1) := by
  refine rossbyWaveEigenvalueAsymptotic.congr fun n ↦ ?_
  rw [hΩ]
  ring

/-- Uniqueness of the matched boundary-layer amplitude `Ω = 1 / √π` from the large-order
Rossby-wave eigenvalue asymptotic formula (`\eqref{ex4omegan}`). -/
theorem stokesAmplitude_eq_of_rossbyWaveAsymptotic {Ω : ℝ}
    (hΩ_asymp : Tendsto (fun n : ℕ ↦ rwEigenvalue n / (Ω * Real.Gamma (n - 1 / 2)))
      atTop (𝓝 1)) :
    Ω = 1 / Real.sqrt Real.pi := by
  set c := 1 / Real.sqrt Real.pi
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hc_ne : c ≠ 0 := div_ne_zero one_ne_zero hpi_ne
  have hΩ_ne : Ω ≠ 0 := by
    intro h0
    subst h0
    have hzero : Tendsto (fun n : ℕ ↦ rwEigenvalue n / ((0 : ℝ) * Real.Gamma (n - 1 / 2)))
        atTop (𝓝 0) := by
      simp
    exact zero_ne_one (tendsto_nhds_unique hzero hΩ_asymp)
  have hscaled : Tendsto (fun n : ℕ ↦
      (Ω / c) * (rwEigenvalue n / (Ω * Real.Gamma (n - 1 / 2))))
      atTop (𝓝 ((Ω / c) * 1)) :=
    hΩ_asymp.const_mul (Ω / c)
  rw [mul_one] at hscaled
  have hcongr : Tendsto (fun n : ℕ ↦
      (Ω / c) * (rwEigenvalue n / (Ω * Real.Gamma (n - 1 / 2))))
      atTop (𝓝 1) := by
    have hrw := rossbyWaveEigenvalueAsymptotic
    rw [← tendsto_add_atTop_iff_nat 1] at hrw ⊢
    refine hrw.congr fun m ↦ ?_
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 1 / 2 := by
      push_cast
      linarith
    have hgam : Real.Gamma (((m + 1 : ℕ) : ℝ) - 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos hm_pos).ne'
    dsimp only [c]
    field_simp [hc_ne, hΩ_ne, hgam]
  have hratio : Ω / c = 1 := tendsto_nhds_unique hscaled hcongr
  exact (div_eq_one_iff_eq hc_ne).mp hratio

end Papers.arxiv_2509_14763
