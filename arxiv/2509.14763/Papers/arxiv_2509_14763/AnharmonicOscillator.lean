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

public import PaperLib.Analysis.SpecialFunctions.PochhammerAsymptotics
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2509_14763.AnharmonicConvergence
public import Papers.arxiv_2509_14763.ComplexSpecialFunctions
public import Papers.arxiv_2509_14763.SpecialFunctions

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 2: Anharmonic Oscillator Large-Order Eigenvalue Asymptotics

Formalization of Section 3 of `arXiv:2509.14763`: the quartic anharmonic
oscillator `(-d²/dx² + x²/4 + ε x⁴/4) Ψ = λ Ψ`, covering the inner Bender–Wu perturbation
recurrence and polynomial ODEs, the outer WKB eikonal and transport equations, the inner
turning-point expansion near `X = i` determining the Stokes multiplier `Λ = 1 / (π √2)`, and the
complex boundary-layer Stokes matching near `X = 0` alongside the unconditional proof of the
Bender–Wu asymptotic formula `λ_n ~ (-1)^{n+1} √6 / π^{3/2} · 3^n Γ(n + 1/2)`.

## Main declarations

- `aoCoeff`, `aoEigenvalue`, `aoPoly`: perturbation coefficients `a_{n,k}`, eigenvalues `λ_n`, and
  polynomials `g_n(X) = ∑_{k=0}^{2n} a_{n,k} X^{2k}` satisfying the Bender–Wu recurrence
  (`aoCoeff_rec`, `aoEigenvalue_succ`) and polynomial ODE (`aoPoly_ode`).
- `aoWkbPhase`, `aoWkbAmp`, `aoSingulant`: outer WKB phase `φ(X)`, leading amplitude `A_0(X)`, and
  singulant `χ(X)` solving the eikonal (`aoWkbPhase_eikonal`) and transport (`aoWkbAmp_transport`)
  equations.
- `aoInnerCoeff`, `aoStokesMultiplier`: inner turning-point coefficients `g_n` near `X = i`, their
  Pochhammer closed form (`aoInnerCoeff_eq_pochhammer`), and the Stokes multiplier limit
  `Λ = 1 / (π √2)` (`tendsto_aoStokesMultiplier`).
- `aoBoundaryLayerComplex`, `tendsto_aoBoundaryLayerComplex_q1`,
  `tendsto_aoBoundaryLayerComplex_q3`, `aoStokesMatching_from_limits`: complex boundary-layer
  solution `H(ξ)` in `ℂ`, its Q1 and Q3 Stokes ray asymptotics (`\eqref{ex3xiplus}`–
  `\eqref{ex3ximinus}`), and derivation of `α₂ = 0` and `Ω = -√6 / π^{3/2}` directly from ray
  matching limits.
- `aoPosCoeff`, `anharmonicOscillatorBenderWuAsymptotic`: positive-normalized coefficients
  `p_{n,k} = (-1)^n a_{n,k}` and the proved Bender–Wu eigenvalue asymptotic theorem
  `λ_n / ((-1)^{n+1} √6 / π^{3/2} · 3^n Γ(n + 1/2)) → 1` (`\eqref{ex3lambdan}`).

## Source correspondence

* `DivergentEigenvaluesRevision.tex`:
  - Section 3.1 (`\eqref{ex3exp}`–`\eqref{ex3rec2}`, lines 499–544): `aoCoeff`, `aoEigenvalue`,
    `aoPoly`, `aoCoeff_rec`, `aoEigenvalue_one`, `aoPoly_zero`, `aoPoly_one`, `aoPoly_ode`.
  - Section 3.2 (`\eqref{ex3outeqn}`–`\eqref{ex3outAn}`, lines 546–648): `aoWkbPhase`, `aoWkbAmp`,
    `aoSingulant`, `aoWkbPhase_eikonal`, `aoWkbAmp_transport`, `deriv_aoSingulant`.
  - Section 3.3 (`\eqref{ex3A0inout}`–`\eqref{ex3outin}`, lines 650–684): `aoInnerCoeff`,
    `aoInnerCoeff_eq_pochhammer`, `aoStokesMultiplier`, `tendsto_aoStokesMultiplier`.
  - Section 3.4 (`\eqref{ex3H}`–`\eqref{ex3lambdan}`, lines 686–816):
    `aoBoundaryLayer_ode_applied`, `aoBoundaryLayerComplex`,
    `aoBoundaryLayerComplex_ode_applied`, `tendsto_aoBoundaryLayerComplex_q1`,
    `tendsto_aoBoundaryLayerComplex_q3`, `aoStokesMatching_system`,
    `aoStokesMatching_from_limits`, `anharmonicOscillatorBenderWuAsymptotic`,
    `anharmonicOscillatorBenderWuAsymptotic_matched`,
    `stokesAmplitude_eq_of_benderWuAsymptotic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology Real

namespace Papers.arxiv_2509_14763

/-! ### Section 3.1: Inner perturbation Bender–Wu recurrence and polynomial ODE -/

/-- Auxiliary downward-stepped row computation for `a_{m,k}` from `k = 2m` down to `1`. -/
private def aoRow (m : ℕ) (prevC : ∀ j < m, ℕ → ℝ) (prevL : ∀ j < m, ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
    let k := 2 * m - d
    if k = 0 then 0
    else
      (((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * aoRow m prevC prevL d -
        (if hk2 : 2 ≤ k then
          if hm : 0 < m then (1 / 4 : ℝ) * prevC (m - 1) (by omega) (k - 2) else 0
        else 0) +
        ∑ i ∈ (Finset.Icc 1 (m - 1)).attach,
          have hi : i.1 ∈ Finset.Icc 1 (m - 1) := i.2
          have hlt1 : i.1 < m := by rw [Finset.mem_Icc] at hi; omega
          have hlt2 : m - i.1 < m := by rw [Finset.mem_Icc] at hi; omega
          prevL i.1 hlt1 * prevC (m - i.1) hlt2 k) / (2 * (k : ℝ))

/-- Inner perturbation polynomial coefficients `a_{n,k}` (`\eqref{ex3rec1}`). -/
def aoCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k =>
    if 2 * (n + 1) < k then 0
    else aoRow (n + 1) (fun j _ ↦ aoCoeff j)
      (fun j _ ↦ if j = 0 then 1 / 2 else -2 * aoCoeff j 1) (2 * (n + 1) + 1 - k)
termination_by n _ => n

/-- Ground-state eigenvalue perturbation coefficients `λ_n` (`\eqref{ex3rec2}`). -/
def aoEigenvalue : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => -2 * aoCoeff (n + 1) 1

@[simp]
theorem aoCoeff_zero_zero : aoCoeff 0 0 = 1 := by
  rw [aoCoeff]

@[simp]
theorem aoCoeff_zero_succ (k : ℕ) : aoCoeff 0 (k + 1) = 0 := by
  rw [aoCoeff]

theorem aoCoeff_zero_of_pos {k : ℕ} (hk : 1 ≤ k) : aoCoeff 0 k = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact aoCoeff_zero_succ k'

@[simp]
theorem aoEigenvalue_zero : aoEigenvalue 0 = 1 / 2 := by
  rw [aoEigenvalue]

@[simp]
theorem aoEigenvalue_succ (n : ℕ) : aoEigenvalue (n + 1) = -2 * aoCoeff (n + 1) 1 := by
  rw [aoEigenvalue]

theorem aoEigenvalue_of_pos {n : ℕ} (hn : 1 ≤ n) : aoEigenvalue n = -2 * aoCoeff n 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact aoEigenvalue_succ m

@[simp]
theorem aoCoeff_succ_zero (n : ℕ) : aoCoeff (n + 1) 0 = 0 := by
  have hnot : ¬ 2 * (n + 1) < 0 := Nat.not_lt_zero _
  have hsub : 2 * (n + 1) + 1 - 0 = 2 * (n + 1) + 1 := by omega
  rw [aoCoeff]
  simp [hnot, hsub, aoRow]

theorem aoCoeff_of_gt {n k : ℕ} (hk : 2 * n < k) : aoCoeff n k = 0 := by
  cases n with
  | zero =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact aoCoeff_zero_succ k'
  | succ m =>
    rw [aoCoeff]
    simp [hk]

private theorem aoRow_eq_aoCoeff (m d : ℕ) (hd : d ≤ 2 * (m + 1)) :
    aoRow (m + 1) (fun j _ ↦ aoCoeff j)
        (fun j _ ↦ if j = 0 then 1 / 2 else -2 * aoCoeff j 1) d =
      aoCoeff (m + 1) (2 * (m + 1) + 1 - d) := by
  cases d with
  | zero =>
    have hgt : 2 * (m + 1) < 2 * (m + 1) + 1 - 0 := by omega
    rw [aoRow, aoCoeff_of_gt hgt]
  | succ d' =>
    have hnot : ¬ 2 * (m + 1) < 2 * (m + 1) - d' := by omega
    have hidx : 2 * (m + 1) + 1 - (2 * (m + 1) - d') = d' + 1 := by omega
    have hsub : 2 * (m + 1) + 1 - (d' + 1) = 2 * (m + 1) - d' := by omega
    rw [hsub, aoCoeff, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hidx]

/-- Bender–Wu upward/downward coefficient recurrence (`\eqref{ex3rec1}`) for `n ≥ 1` and
`1 ≤ k ≤ 2n`. -/
theorem aoCoeff_rec {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    2 * (k : ℝ) * aoCoeff n k =
      ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * aoCoeff n (k + 1) -
        (if 2 ≤ k then (1 / 4 : ℝ) * aoCoeff (n - 1) (k - 2) else 0) +
        ∑ i ∈ Finset.Icc 1 n, aoEigenvalue i * aoCoeff (n - i) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  set d := 2 * (m + 1) - k
  have hd : d ≤ 2 * (m + 1) := by omega
  have hsub : 2 * (m + 1) + 1 - k = d + 1 := by omega
  have hk_eq : 2 * (m + 1) - d = k := by omega
  have hk_ne : k ≠ 0 := by omega
  have hk_real : (2 : ℝ) * (k : ℝ) ≠ 0 := by positivity
  have hnot : ¬ 2 * (m + 1) < k := by omega
  have hrow := aoRow_eq_aoCoeff m d hd
  have hsub_d : 2 * (m + 1) + 1 - d = k + 1 := by omega
  rw [hsub_d] at hrow
  have hsum :
      ∑ i ∈ Finset.Icc 1 (m + 1), aoEigenvalue i * aoCoeff (m + 1 - i) k =
        ∑ i ∈ (Finset.Icc 1 m).attach,
          (if i.1 = 0 then (1 / 2 : ℝ) else -2 * aoCoeff i.1 1) * aoCoeff (m + 1 - i.1) k := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have htop : aoEigenvalue (m + 1) * aoCoeff (m + 1 - (m + 1)) k = 0 := by
      rw [Nat.sub_self, aoCoeff_zero_of_pos hk1, mul_zero]
    rw [htop, add_zero, ← Finset.sum_attach (Finset.Icc 1 m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.2
    rw [Finset.mem_Icc] at hi
    have hi0 : i.1 ≠ 0 := by omega
    simp only [hi0, ↓reduceIte, aoEigenvalue_of_pos hi.1]
  have hdef : aoCoeff (m + 1) k =
      (((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * aoCoeff (m + 1) (k + 1) -
        (if 2 ≤ k then (1 / 4 : ℝ) * aoCoeff m (k - 2) else 0) +
        ∑ i ∈ Finset.Icc 1 (m + 1), aoEigenvalue i * aoCoeff (m + 1 - i) k) / (2 * (k : ℝ)) := by
    have hsub_m : m + 1 - 1 = m := by omega
    rw [aoCoeff, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hsub, aoRow]
    simp only [hk_eq, hk_ne, ↓reduceIte, hrow, Nat.add_sub_cancel, Nat.succ_pos, dite_eq_ite]
    rw [hsub_m, hsum]
  rw [hdef, Nat.succ_sub_one]
  field_simp [hk_real]

/-- Perturbation polynomial `g_n(X) = ∑_{k=0}^{2n} a_{n,k} X^{2k}` (`\eqref{ex3exp}`). -/
def aoPoly (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (2 * n + 1), Polynomial.monomial (2 * k) (aoCoeff n k)

theorem aoPoly_zero : aoPoly 0 = 1 := by
  simp [aoPoly]

theorem aoEigenvalue_one : aoEigenvalue 1 = 3 / 4 := by
  have h2 := aoCoeff_rec (n := 1) (k := 2) (by omega) (by omega) (by omega)
  have h3 : aoCoeff 1 3 = 0 := aoCoeff_of_gt (by omega)
  have h1 := aoCoeff_rec (n := 1) (k := 1) (by omega) (by omega) (by omega)
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    aoCoeff_zero_zero, aoCoeff_zero_of_pos (by omega : 1 ≤ 2),
    aoCoeff_zero_of_pos (by omega : 1 ≤ 1), h3] at h2 h1
  norm_num at h2 h1
  rw [aoEigenvalue_succ]
  linarith

theorem aoPoly_one :
    aoPoly 1 = Polynomial.monomial 4 (-1 / 16) + Polynomial.monomial 2 (-3 / 8) := by
  have h2 := aoCoeff_rec (n := 1) (k := 2) (by omega) (by omega) (by omega)
  have h3 : aoCoeff 1 3 = 0 := aoCoeff_of_gt (by omega)
  have h1 := aoCoeff_rec (n := 1) (k := 1) (by omega) (by omega) (by omega)
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    aoCoeff_zero_zero, aoCoeff_zero_of_pos (by omega : 1 ≤ 2),
    aoCoeff_zero_of_pos (by omega : 1 ≤ 1), h3] at h2 h1
  norm_num at h2 h1
  have ha2 : aoCoeff 1 2 = -1 / 16 := by linarith
  have ha1 : aoCoeff 1 1 = -3 / 8 := by linarith
  simp only [aoPoly, show 2 * 1 + 1 = 3 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero,
    aoCoeff_succ_zero, Polynomial.monomial_zero_right, ha1, ha2]
  norm_num
  abel

private theorem aoPoly_coeff (r m : ℕ) :
    (aoPoly r).coeff m = if Even m then aoCoeff r (m / 2) else 0 := by
  change (Polynomial.lcoeff ℝ m) (aoPoly r) = _
  rw [aoPoly, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte]
    obtain ⟨k₀, rfl⟩ := hm
    have hdiv : (k₀ + k₀) / 2 = k₀ := by omega
    rw [hdiv]
    by_cases hk₀ : k₀ ∈ Finset.range (2 * r + 1)
    · rw [Finset.sum_eq_single k₀]
      · simp [show 2 * k₀ = k₀ + k₀ by omega]
      · intro k _ hne
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : k = k₀) hne
      · intro hnot; exact absurd hk₀ hnot
    · rw [Finset.sum_eq_zero]
      · exact (aoCoeff_of_gt (by simp only [Finset.mem_range] at hk₀; omega)).symm
      · intro k hk
        simp only [Finset.mem_range] at hk hk₀
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : k₀ < 2 * r + 1) hk₀
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨k, by omega⟩ hm

/-- Polynomial ODE recurrence (`\eqref{ex3exp}`–`\eqref{ex3rec2}`, line 515) satisfied by
`aoPoly n` for every `n ≥ 1`: `-g_n'' + X g_n' = -(X⁴/4) g_{n-1} + ∑_{i=1}^n λ_i g_{n-i}`. -/
theorem aoPoly_ode {n : ℕ} (hn : 1 ≤ n) :
    -Polynomial.derivative (Polynomial.derivative (aoPoly n)) +
        Polynomial.X * Polynomial.derivative (aoPoly n) =
      -((1 / 4 : ℝ) • Polynomial.X ^ 4) * aoPoly (n - 1) +
        ∑ i ∈ Finset.Icc 1 n, Polynomial.C (aoEigenvalue i) * aoPoly (n - i) := by
  ext m
  have hlhs :
      (-Polynomial.derivative (Polynomial.derivative (aoPoly n)) +
        Polynomial.X * Polynomial.derivative (aoPoly n)).coeff m =
        -((aoPoly n).coeff (m + 2) * (m + 2 : ℝ) * (m + 1 : ℝ)) +
          (m : ℝ) * (aoPoly n).coeff m := by
    rw [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative]
    cases m with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero]
      push_cast
      ring
    | succ m' =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  have hrhs :
      (-((1 / 4 : ℝ) • Polynomial.X ^ 4) * aoPoly (n - 1) +
        ∑ i ∈ Finset.Icc 1 n, Polynomial.C (aoEigenvalue i) * aoPoly (n - i)).coeff m =
        -(if 4 ≤ m then (1 / 4 : ℝ) * (aoPoly (n - 1)).coeff (m - 4) else 0) +
          ∑ i ∈ Finset.Icc 1 n, aoEigenvalue i * (aoPoly (n - i)).coeff m := by
    rw [Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg,
      smul_mul_assoc, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul']
    have hsum_coeff :
        (∑ i ∈ Finset.Icc 1 n, Polynomial.C (aoEigenvalue i) * aoPoly (n - i)).coeff m =
          ∑ i ∈ Finset.Icc 1 n, (Polynomial.C (aoEigenvalue i) * aoPoly (n - i)).coeff m := by
      change (Polynomial.lcoeff ℝ m)
        (∑ i ∈ Finset.Icc 1 n, Polynomial.C (aoEigenvalue i) * aoPoly (n - i)) = _
      rw [map_sum]
      rfl
    rw [hsum_coeff]
    congr 1
    · split_ifs <;> ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul]
  rw [hlhs, hrhs, aoPoly_coeff, aoPoly_coeff]
  by_cases hm : Even m
  · obtain ⟨k, rfl⟩ := hm
    have hm2 : Even (k + k + 2) := ⟨k + 1, by omega⟩
    have hm_even : Even (k + k) := ⟨k, rfl⟩
    simp only [hm2, hm_even, ↓reduceIte]
    have hd1 : (k + k + 2) / 2 = k + 1 := by omega
    have hd0 : (k + k) / 2 = k := by omega
    rw [hd1, hd0]
    have h4 : (4 ≤ k + k) ↔ (2 ≤ k) := by omega
    have hr1 : (if 4 ≤ k + k then (1 / 4 : ℝ) * (aoPoly (n - 1)).coeff (k + k - 4) else 0) =
        if 2 ≤ k then (1 / 4 : ℝ) * aoCoeff (n - 1) (k - 2) else 0 := by
      by_cases hk2 : 2 ≤ k
      · have hk4 : 4 ≤ k + k := h4.mpr hk2
        have hm4_even : Even (k + k - 4) := ⟨k - 2, by omega⟩
        have hd2 : (k + k - 4) / 2 = k - 2 := by omega
        simp only [hk4, hk2, aoPoly_coeff, hm4_even, hd2, ↓reduceIte]
      · have hnk4 : ¬ 4 ≤ k + k := mt h4.mp hk2
        simp only [hnk4, hk2, ↓reduceIte]
    have hr2 :
        ∑ i ∈ Finset.Icc 1 n, aoEigenvalue i * (aoPoly (n - i)).coeff (k + k) =
          ∑ i ∈ Finset.Icc 1 n, aoEigenvalue i * aoCoeff (n - i) k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [aoPoly_coeff, hm_even, hd0, ↓reduceIte]
    rw [hr1, hr2]
    push_cast
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hzero_sum :
          ∑ i ∈ Finset.Icc 1 m, aoEigenvalue i * aoCoeff (m + 1 - i) 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m + 1 - i ≠ 0)
        rw [hd, aoCoeff_succ_zero, mul_zero]
      rw [hzero_sum, zero_add, Nat.sub_self, aoCoeff_zero_zero, aoEigenvalue_succ]
      simp only [CharP.cast_eq_zero, zero_add, mul_one, not_le_of_gt (by omega : 0 < 2),
        ↓reduceIte, neg_zero, zero_mul]
      ring
    · by_cases hk2n : k ≤ 2 * n
      · have hrec := aoCoeff_rec hn (by omega : 1 ≤ k) hk2n
        linarith
      · have hk1 : 2 * n < k + 1 := by omega
        have hkn : 2 * n < k := by omega
        rw [aoCoeff_of_gt hk1, aoCoeff_of_gt hkn]
        have hr1_zero : (if 2 ≤ k then (1 / 4 : ℝ) * aoCoeff (n - 1) (k - 2) else 0) = 0 := by
          split_ifs with hk2
          · rw [aoCoeff_of_gt (by omega), mul_zero]
          · rfl
        have hr2_zero : ∑ i ∈ Finset.Icc 1 n, aoEigenvalue i * aoCoeff (n - i) k = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [aoCoeff_of_gt (by omega), mul_zero]
        rw [hr1_zero, hr2_zero]
        ring
  · have hm2 : ¬ Even (m + 2) := fun ⟨k, hk⟩ ↦ hm ⟨k - 1, by omega⟩
    simp only [hm2, hm, ↓reduceIte]
    have hr1_zero : (if 4 ≤ m then (1 / 4 : ℝ) * (aoPoly (n - 1)).coeff (m - 4) else 0) = 0 := by
      split_ifs with h4
      · have hm4 : ¬ Even (m - 4) := fun ⟨k, hk⟩ ↦ hm ⟨k + 2, by omega⟩
        simp only [aoPoly_coeff, hm4, ↓reduceIte, mul_zero]
      · rfl
    have hr2_zero : ∑ i ∈ Finset.Icc 1 n, aoEigenvalue i * (aoPoly (n - i)).coeff m = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [aoPoly_coeff, hm, ↓reduceIte, mul_zero]
    rw [hr1_zero, hr2_zero]
    ring

/-! ### Section 3.2: Outer WKB eikonal, transport, and singulant equations -/

/-- Outer WKB phase `φ(X) = 1/6 + X²/4 - (1 + X²)^{3/2}/6` (`\eqref{ex3outA0}`). -/
def aoWkbPhase (X : ℝ) : ℝ :=
  1 / 6 + X ^ 2 / 4 - (1 + X ^ 2) ^ (3 / 2 : ℝ) / 6

/-- Outer WKB leading amplitude `A_0(X) = √2 / ((1 + X²)^{1/4} √(1 + √(1 + X²)))`
(`\eqref{ex3outA0}`). -/
def aoWkbAmp (X : ℝ) : ℝ :=
  Real.sqrt 2 / ((1 + X ^ 2) ^ (1 / 4 : ℝ) * Real.sqrt (1 + Real.sqrt (1 + X ^ 2)))

/-- Singulant `χ(X) = -(1 + X²)^{3/2} / 3` governing the factorial/power divergence of `A_n`
(Section 3.2). -/
def aoSingulant (X : ℝ) : ℝ :=
  -(1 + X ^ 2) ^ (3 / 2 : ℝ) / 3

@[simp]
theorem aoWkbPhase_zero : aoWkbPhase 0 = 0 := by
  simp [aoWkbPhase]

@[simp]
theorem aoWkbAmp_zero : aoWkbAmp 0 = 1 := by
  simp only [aoWkbAmp, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.one_rpow, Real.sqrt_one, one_mul]
  have htwo : (1 : ℝ) + 1 = 2 := by norm_num
  rw [htwo, div_self (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]

private theorem hasDerivAt_one_add_sq (X : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * X) X := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * X) X := by
    have h0 := hasDerivAt_pow 2 X
    norm_num at h0
    exact h0
  exact ((hasDerivAt_const X (1 : ℝ)).add hpow).congr_deriv (by ring)

private theorem hasDerivAt_sqrt_one_add_sq (X : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) (X / Real.sqrt (1 + X ^ 2)) X := by
  have hpos : 0 < 1 + X ^ 2 := by positivity
  have hfn : (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) = fun x : ℝ ↦ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
    ext x
    exact Real.sqrt_eq_rpow _
  rw [hfn]
  have hd := (hasDerivAt_one_add_sq X).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
  refine hd.congr_deriv ?_
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

private theorem hasDerivAt_rpow_three_halves (X : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ (3 / 2 : ℝ)) (3 * X * Real.sqrt (1 + X ^ 2)) X := by
  have hpos : 0 < 1 + X ^ 2 := by positivity
  have hd := (hasDerivAt_one_add_sq X).rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos.ne')
  refine hd.congr_deriv ?_
  have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow]
  ring

theorem deriv_aoSingulant (X : ℝ) :
    deriv aoSingulant X = -X * Real.sqrt (1 + X ^ 2) := by
  have hd : HasDerivAt aoSingulant (-X * Real.sqrt (1 + X ^ 2)) X :=
    ((hasDerivAt_rpow_three_halves X).neg.div_const 3).congr_deriv (by ring)
  exact hd.deriv

private theorem hasDerivAt_aoWkbPhase (X : ℝ) :
    HasDerivAt aoWkbPhase (X / 2 - X * Real.sqrt (1 + X ^ 2) / 2) X := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) (X / 2) X := by
    have h0 := hasDerivAt_pow 2 X
    norm_num at h0
    exact (h0.div_const 4).congr_deriv (by ring)
  have h1 := (hasDerivAt_const X (1 / 6 : ℝ)).add hpow
  have h2 := h1.sub ((hasDerivAt_rpow_three_halves X).div_const 6)
  refine h2.congr_deriv ?_
  ring

/-- Outer WKB eikonal equation `-(φ')² + X φ' + X⁴ / 4 = 0` for all `X : ℝ`
(`\eqref{ex3outeqn}`). -/
theorem aoWkbPhase_eikonal (X : ℝ) :
    -(deriv aoWkbPhase X) ^ 2 + X * deriv aoWkbPhase X + X ^ 4 / 4 = 0 := by
  rw [(hasDerivAt_aoWkbPhase X).deriv]
  have hsq : Real.sqrt (1 + X ^ 2) ^ 2 = 1 + X ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination -(X ^ 2 / 4) * hsq

/-- Outer WKB transport equation `(X - 2 φ') A_0' - φ'' A_0 = 0` for all `X : ℝ`
(`\eqref{ex3outA0}`). -/
theorem aoWkbAmp_transport (X : ℝ) :
    (X - 2 * deriv aoWkbPhase X) * deriv aoWkbAmp X -
      deriv (deriv aoWkbPhase) X * aoWkbAmp X = 0 := by
  have hφ' : deriv aoWkbPhase = fun x : ℝ ↦ x / 2 - x * Real.sqrt (1 + x ^ 2) / 2 := by
    ext x
    exact (hasDerivAt_aoWkbPhase x).deriv
  have hφ'' :
      deriv (deriv aoWkbPhase) X =
        1 / 2 - (Real.sqrt (1 + X ^ 2) + X * (X / Real.sqrt (1 + X ^ 2))) / 2 := by
    rw [hφ']
    have hmul := (hasDerivAt_id X).mul (hasDerivAt_sqrt_one_add_sq X)
    have hsub := ((hasDerivAt_id X).div_const 2).sub (hmul.div_const 2)
    refine hsub.deriv.trans ?_
    simp only [id_eq, one_mul]
  have hu_pos : 0 < 1 + X ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + X ^ 2) := Real.sqrt_pos.mpr hu_pos
  have h1s_pos : 0 < 1 + Real.sqrt (1 + X ^ 2) := by positivity
  set u := 1 + X ^ 2
  set s := Real.sqrt u
  set p := u ^ (1 / 4 : ℝ)
  set q := Real.sqrt (1 + s)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hu_pos _
  have hq_pos : 0 < q := Real.sqrt_pos.mpr h1s_pos
  have hD_pos : 0 < p * q := mul_pos hp_pos hq_pos
  have hp_deriv :
      HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ (1 / 4 : ℝ)) ((X / (2 * u)) * p) X := by
    have hd := (hasDerivAt_one_add_sq X).rpow_const (p := (1 / 4 : ℝ)) (Or.inl hu_pos.ne')
    refine hd.congr_deriv ?_
    have hsub_exp : u ^ ((1 / 4 : ℝ) - 1) = p / u := by
      rw [Real.rpow_sub hu_pos, Real.rpow_one]
    dsimp only [u, p] at hsub_exp ⊢
    rw [hsub_exp]
    field_simp [hu_pos.ne']
    ring
  have hq_deriv :
      HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + Real.sqrt (1 + x ^ 2)))
        ((X / (2 * s * (1 + s))) * q) X := by
    have hfn :
        (fun x : ℝ ↦ Real.sqrt (1 + Real.sqrt (1 + x ^ 2))) =
          fun x : ℝ ↦ (1 + Real.sqrt (1 + x ^ 2)) ^ (1 / 2 : ℝ) := by
      ext x
      exact Real.sqrt_eq_rpow _
    rw [hfn]
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 + Real.sqrt (1 + x ^ 2)) (X / s) X :=
      ((hasDerivAt_const X (1 : ℝ)).add (hasDerivAt_sqrt_one_add_sq X)).congr_deriv (by ring)
    refine (hinner.rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1s_pos.ne')).congr_deriv ?_
    have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    have hq_sq : Real.sqrt (1 + s) ^ 2 = 1 + s := Real.sq_sqrt h1s_pos.le
    rw [hexp, Real.rpow_neg h1s_pos.le, ← Real.sqrt_eq_rpow]
    change X / s * (1 / 2) * (Real.sqrt (1 + s))⁻¹ = X / (2 * s * (1 + s)) * q
    calc
      X / s * (1 / 2) * (Real.sqrt (1 + s))⁻¹
        = (X * Real.sqrt (1 + s)) / (2 * s * Real.sqrt (1 + s) ^ 2) := by
            field_simp [hs_pos.ne', hq_pos.ne']
      _ = X / (2 * s * (1 + s)) * q := by
            rw [hq_sq]
            dsimp only [q]
            ring
  have hD_deriv :
      HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ (1 / 4 : ℝ) * Real.sqrt (1 + Real.sqrt (1 + x ^ 2)))
        ((X / (2 * u) + X / (2 * s * (1 + s))) * (p * q)) X := by
    refine (hp_deriv.mul hq_deriv).congr_deriv ?_
    ring
  have hA_deriv :
      HasDerivAt aoWkbAmp (-(X / (2 * u) + X / (2 * s * (1 + s))) * aoWkbAmp X) X := by
    have hdiv := (hasDerivAt_const X (Real.sqrt 2)).div hD_deriv hD_pos.ne'
    refine hdiv.congr_deriv ?_
    dsimp only [aoWkbAmp, u, s, p, q] at hD_pos ⊢
    field_simp [hD_pos.ne']
    ring
  rw [(hasDerivAt_aoWkbPhase X).deriv, hA_deriv.deriv, hφ'']
  change (X - 2 * (X / 2 - X * s / 2)) *
      (-(X / (2 * u) + X / (2 * s * (1 + s))) * aoWkbAmp X) -
      (1 / 2 - (s + X * (X / s)) / 2) * aoWkbAmp X = 0
  have hs_sq : s ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hu_def : u = 1 + X ^ 2 := rfl
  have hcancel :
      (X - 2 * (X / 2 - X * s / 2)) * (-(X / (2 * u) + X / (2 * s * (1 + s)))) -
        (1 / 2 - (s + X * (X / s)) / 2) = 0 := by
    field_simp [hu_pos.ne', hs_pos.ne', h1s_pos.ne']
    nlinarith [hs_sq, hu_def]
  calc
    (X - 2 * (X / 2 - X * s / 2)) * (-(X / (2 * u) + X / (2 * s * (1 + s))) * aoWkbAmp X) -
        (1 / 2 - (s + X * (X / s)) / 2) * aoWkbAmp X
      = ((X - 2 * (X / 2 - X * s / 2)) * (-(X / (2 * u) + X / (2 * s * (1 + s)))) -
          (1 / 2 - (s + X * (X / s)) / 2)) * aoWkbAmp X := by ring
    _ = 0 * aoWkbAmp X := by rw [hcancel]
    _ = 0 := zero_mul _

/-! ### Section 3.3: Inner region near `X = i` and Stokes multiplier `Λ` -/

/-- Inner turning-point series coefficients `g_n` near `X = i` (line 668). -/
def aoInnerCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => -((6 * (n + 1 : ℝ) - 1) * (6 * (n + 1 : ℝ) - 5)) / (12 * (n + 1 : ℝ)) *
      aoInnerCoeff n

@[simp]
theorem aoInnerCoeff_zero : aoInnerCoeff 0 = 1 := by
  rw [aoInnerCoeff]

@[simp]
theorem aoInnerCoeff_succ (n : ℕ) :
    aoInnerCoeff (n + 1) =
      -((6 * (n + 1 : ℝ) - 1) * (6 * (n + 1 : ℝ) - 5)) / (12 * (n + 1 : ℝ)) *
        aoInnerCoeff n := by
  rw [aoInnerCoeff]

/-- Closed-form Pochhammer representation of `aoInnerCoeff n` for all `n ≥ 1` (line 672). -/
theorem aoInnerCoeff_eq_pochhammer {n : ℕ} (hn : 1 ≤ n) :
    aoInnerCoeff n =
      (5 * (-1 : ℝ) ^ n * (3 : ℝ) ^ ((n : ℤ) - 2) *
        (ascPochhammer ℝ (n - 1)).eval (7 / 6) *
        (ascPochhammer ℝ (n - 1)).eval (11 / 6)) /
      (4 * (ascPochhammer ℝ (n - 1)).eval 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    simp only [aoInnerCoeff_succ, aoInnerCoeff_zero, Nat.cast_zero, zero_add, Nat.sub_self,
      pow_one, ascPochhammer_zero, Polynomial.eval_one, mul_one]
    have hexp : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
    rw [hexp]
    norm_num
  | succ m ih =>
    rw [aoInnerCoeff_succ, ih (by omega : 1 ≤ m.succ)]
    simp only [Nat.succ_sub_one, ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one]
    have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hp2 : (ascPochhammer ℝ m).eval 2 ≠ 0 :=
      (ascPochhammer_pos m 2 (by norm_num)).ne'
    have hexp : (((m.succ + 1 : ℕ) : ℤ) - 2) = (((m.succ : ℕ) : ℤ) - 2) + 1 := by
      push_cast
      ring
    rw [hexp, zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), pow_succ (-1 : ℝ) m.succ]
    field_simp [hm2, hp2]
    ring

/-- Stokes multiplier `Λ = 1 / (π √2)` governing the outer factorial/power divergence
(`\eqref{ex3outAn}`, line 682). -/
def aoStokesMultiplier : ℝ :=
  1 / (Real.pi * Real.sqrt 2)

/-- Exact Stokes multiplier limit `√2 · g_n / ((-1)^n 3^n Γ(n)) → Λ = 1 / (π √2)` (line 682). -/
theorem tendsto_aoStokesMultiplier :
    Tendsto (fun n : ℕ ↦
      Real.sqrt 2 * (aoInnerCoeff n / ((-1 : ℝ) ^ n * (3 : ℝ) ^ n * Real.Gamma n)))
      atTop (𝓝 aoStokesMultiplier) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hnat_inv : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((m : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hnat_inv
    rw [add_zero] at hinv
    have hinv' := hinv.inv₀ one_ne_zero
    rw [inv_one] at hinv'
    refine hinv'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm0]
  have h76 := Real.tendsto_ascPochhammer_div_factorial_mul_rpow (by norm_num : (0 : ℝ) < 7 / 6)
  have h116 := Real.tendsto_ascPochhammer_div_factorial_mul_rpow (by norm_num : (0 : ℝ) < 11 / 6)
  have hprod := ((hratio.mul h76).mul h116).const_mul (5 * Real.sqrt 2 / 36)
  have hlim : (5 * Real.sqrt 2 / 36) *
      (1 * (Real.Gamma (7 / 6))⁻¹ * (Real.Gamma (11 / 6))⁻¹) = aoStokesMultiplier := by
    rw [one_mul, ← mul_inv, Real.gamma_seven_sixths_mul_eleven_sixths, aoStokesMultiplier]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hsq]
    ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [aoInnerCoeff_eq_pochhammer (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
    Polynomial.ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ]
  have hgamma_eq : Real.Gamma ((m + 1 : ℕ) : ℝ) = (Nat.factorial m : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial m
  rw [hgamma_eq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm10 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hfact0 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsign : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hthree : (3 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrpow_a : (m : ℝ) ^ ((7 / 6 : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have hrpow_b : (m : ℝ) ^ ((11 / 6 : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have hrpow_prod : (m : ℝ) ^ ((7 / 6 : ℝ) - 1) * (m : ℝ) ^ ((11 / 6 : ℝ) - 1) = (m : ℝ) := by
    rw [← Real.rpow_add hm_pos]
    have hexp : (7 / 6 : ℝ) - 1 + ((11 / 6 : ℝ) - 1) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  have hzpow : (3 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 2) = (3 : ℝ) ^ (m + 1) / 9 := by
    have hsub : (((m + 1 : ℕ) : ℤ) - 2) = (m + 1 : ℕ) + (-2 : ℤ) := by push_cast; ring
    rw [hsub, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
    norm_num
    ring
  rw [hzpow]
  push_cast
  calc
    5 * Real.sqrt 2 / 36 *
        ((m : ℝ) / ((m : ℝ) + 1) *
          ((ascPochhammer ℝ m).eval (7 / 6) /
            ((Nat.factorial m : ℝ) * (m : ℝ) ^ ((7 / 6 : ℝ) - 1))) *
          ((ascPochhammer ℝ m).eval (11 / 6) /
            ((Nat.factorial m : ℝ) * (m : ℝ) ^ ((11 / 6 : ℝ) - 1))))
      = (5 * Real.sqrt 2 / 36) * ((m : ℝ) * (ascPochhammer ℝ m).eval (7 / 6) *
          (ascPochhammer ℝ m).eval (11 / 6)) /
          (((m : ℝ) + 1) * (Nat.factorial m : ℝ) * (Nat.factorial m : ℝ) *
            ((m : ℝ) ^ ((7 / 6 : ℝ) - 1) * (m : ℝ) ^ ((11 / 6 : ℝ) - 1))) := by
          field_simp [hm10, hfact0, hrpow_a, hrpow_b]
    _ = Real.sqrt 2 *
          (5 * (-1 : ℝ) ^ (m + 1) * ((3 : ℝ) ^ (m + 1) / 9) *
            (ascPochhammer ℝ m).eval (7 / 6) * (ascPochhammer ℝ m).eval (11 / 6) /
            (4 * (((m : ℝ) + 1) * (Nat.factorial m : ℝ))) /
            ((-1 : ℝ) ^ (m + 1) * (3 : ℝ) ^ (m + 1) * (Nat.factorial m : ℝ))) := by
          rw [hrpow_prod]
          field_simp [hm0, hm10, hfact0, hsign, hthree]
          ring

/-! ### Section 3.4: Boundary layer near `X = 0` and Bender–Wu eigenvalue asymptotic -/

/-- General real boundary-layer solution `H(ξ) = α₁ + α₂ aoComplementary ξ + aoParticular ξ`
(`\eqref{ex3H}`) satisfies `3ξ H'(ξ) + H''(ξ) - 3 = 0` for all `ξ : ℝ`. -/
theorem aoBoundaryLayer_ode_applied (α₁ α₂ ξ : ℝ) :
    let H : ℝ → ℝ := fun x ↦ α₁ + α₂ * aoComplementary x + aoParticular x
    3 * ξ * deriv H ξ + deriv (deriv H) ξ - 3 = 0 :=
  aoBoundaryLayer_ode α₁ α₂ ξ

/-- Entire complex continuation `H(ξ) = α₁ + α₂ aoComplementaryComplex ξ + aoParticularComplex ξ`
of the boundary-layer solution near `X = 0` (`\eqref{ex3H}`, line 758). -/
def aoBoundaryLayerComplex (α₁ α₂ ξ : ℂ) : ℂ :=
  α₁ + α₂ * aoComplementaryComplex ξ + aoParticularComplex ξ

/-- Restriction of `aoBoundaryLayerComplex` to the real axis agrees with the real boundary-layer
solution (`\eqref{ex3H}`). -/
theorem aoBoundaryLayerComplex_ofReal (α₁ α₂ x : ℝ) :
    aoBoundaryLayerComplex (α₁ : ℂ) (α₂ : ℂ) (x : ℂ) =
      ((α₁ + α₂ * aoComplementary x + aoParticular x : ℝ) : ℂ) := by
  unfold aoBoundaryLayerComplex
  rw [aoComplementaryComplex_ofReal, aoParticularComplex_ofReal]
  push_cast
  ring

/-- Complex boundary-layer differential equation `3ξ H'(ξ) + H''(ξ) - 3 = 0` on `ℂ`
(`\eqref{ex3H}`, line 755). -/
theorem aoBoundaryLayerComplex_ode_applied (α₁ α₂ ξ : ℂ) :
    3 * ξ * deriv (aoBoundaryLayerComplex α₁ α₂) ξ +
      deriv (deriv (aoBoundaryLayerComplex α₁ α₂)) ξ - 3 = 0 :=
  aoBoundaryLayerComplex_ode α₁ α₂ ξ

/-- First-quadrant Stokes ray asymptotic (`\eqref{ex3xiplus}`, lines 775–780): along any ray
`ξ = r ζ` with `0 < Re ζ < Im ζ` (`Re(3ξ²/2) < 0`),
`H(r ζ) / (e^{-3(r ζ)²/2} / (r ζ)) → -α₂ / 3 - i √π / √6` as `r → +∞`. -/
theorem tendsto_aoBoundaryLayerComplex_q1 (α₁ α₂ : ℂ) {ζ : ℂ}
    (hre : 0 < ζ.re) (him : ζ.re < ζ.im) :
    Tendsto
      (fun r : ℝ ↦
        aoBoundaryLayerComplex α₁ α₂ ((r : ℂ) * ζ) /
          (Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)))
      atTop (𝓝 (-α₂ / 3 - Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ))) :=
  tendsto_aoBoundaryLayerComplex_div_q1 α₁ α₂ hre him

/-- Third-quadrant Stokes ray asymptotic (`\eqref{ex3ximinus}`, lines 783–788): along any ray
`ξ = r ζ` with `Im ζ < Re ζ < 0` (`Re(3ξ²/2) < 0`),
`H(r ζ) / (e^{-3(r ζ)²/2} / (r ζ)) → -α₂ / 3 + i √π / √6` as `r → +∞`. -/
theorem tendsto_aoBoundaryLayerComplex_q3 (α₁ α₂ : ℂ) {ζ : ℂ}
    (him : ζ.im < ζ.re) (hre : ζ.re < 0) :
    Tendsto
      (fun r : ℝ ↦
        aoBoundaryLayerComplex α₁ α₂ ((r : ℂ) * ζ) /
          (Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)))
      atTop (𝓝 (-α₂ / 3 + Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ))) :=
  tendsto_aoBoundaryLayerComplex_div_q3 α₁ α₂ him hre

private theorem stokesAmplitude_real_eq :
    -(2 * Real.sqrt 3 / Real.sqrt Real.pi) * aoStokesMultiplier =
      -Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ) := by
  rw [aoStokesMultiplier]
  have hsqrt6 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have h12 : (6 : ℝ) * 2 = 2 ^ 2 * 3 := by norm_num
    rw [h12, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    have hadd : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hadd, Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpi32, ← hsqrt6]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hpi_ne, hspi_ne, hs2_ne]

/-- Stokes matching system in `ℂ` across the higher-order Stokes lines in the first and third
quadrants (lines 797, 803, 809–811), uniquely forcing `α₂ = 0` and
`Ω = -(2 √3 / √π) Λ = -√6 / π^{3/2}`. -/
theorem aoStokesMatching_system {α₂ Ω : ℂ}
    (hq1 : (-α₂ / 3 - Complex.I * Real.sqrt Real.pi / Real.sqrt 6) * Ω =
      Complex.I * Real.sqrt 2 * aoStokesMultiplier)
    (hq3 : (-α₂ / 3 + Complex.I * Real.sqrt Real.pi / Real.sqrt 6) * Ω =
      -Complex.I * Real.sqrt 2 * aoStokesMultiplier) :
    α₂ = 0 ∧
      Ω = -((2 * Real.sqrt 3 / Real.sqrt Real.pi) * aoStokesMultiplier : ℝ) ∧
      Ω = (-Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ) : ℝ) := by
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs6_ne : (Real.sqrt 6 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hlam_ne : (aoStokesMultiplier : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    rw [aoStokesMultiplier]
    positivity
  have hdiff : (2 * Complex.I * Real.sqrt Real.pi / Real.sqrt 6) * Ω =
      -2 * Complex.I * Real.sqrt 2 * aoStokesMultiplier := by
    linear_combination hq3 - hq1
  have hsqrt_rel : (Real.sqrt 6 : ℂ) * (Real.sqrt 2 : ℂ) = 2 * (Real.sqrt 3 : ℂ) := by
    exact_mod_cast (show Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      have h12 : (6 : ℝ) * 2 = 2 ^ 2 * 3 := by norm_num
      rw [h12, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)])
  have hΩ1 : Ω = -((2 * Real.sqrt 3 / Real.sqrt Real.pi) * aoStokesMultiplier : ℝ) := by
    push_cast
    have hcoeff_ne : 2 * Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ) ≠ 0 := by
      simp [Complex.I_ne_zero, hpi_ne, hs6_ne]
    apply mul_left_cancel₀ hcoeff_ne
    rw [hdiff]
    field_simp [Complex.I_ne_zero, hpi_ne, hs6_ne]
    calc
      -((Real.sqrt 2 : ℂ) * (Real.sqrt 6 : ℂ))
        = -((Real.sqrt 6 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
      _ = -(2 * (Real.sqrt 3 : ℂ)) := by rw [hsqrt_rel]
  have hΩ2 : Ω = (-Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ) : ℝ) := by
    rw [hΩ1, ← Complex.ofReal_neg]
    exact congrArg Complex.ofReal
      (show -((2 * Real.sqrt 3 / Real.sqrt Real.pi) * aoStokesMultiplier) =
        -Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ) by
        linarith [stokesAmplitude_real_eq])
  have hsum : (-2 * α₂ / 3) * Ω = 0 := by
    linear_combination hq1 + hq3
  have hΩ_ne : Ω ≠ 0 := by
    rw [hΩ1]
    push_cast
    simp [hs3_ne, hpi_ne, hlam_ne]
  have hα₂ : α₂ = 0 := by
    have hzero : -2 * α₂ / 3 = 0 := (mul_eq_zero.mp hsum).resolve_right hΩ_ne
    linear_combination -(3 / 2 : ℂ) * hzero
  exact ⟨hα₂, hΩ1, hΩ2⟩

/-- Derivation of `α₂ = 0` and `Ω = -(2 √3 / √π) Λ = -√6 / π^{3/2}` directly from Van Dyke
asymptotic matching limits along complex rays in the first and third quadrants
(`\eqref{ex3xiplus}`–`\eqref{ex3ximinus}`, lines 795–811), discharging the algebraic hypotheses
of `aoStokesMatching_system`. -/
theorem aoStokesMatching_from_limits {α₁ α₂ Ω ζ₁ ζ₃ : ℂ}
    (hre₁ : 0 < ζ₁.re) (him₁ : ζ₁.re < ζ₁.im)
    (him₃ : ζ₃.im < ζ₃.re) (hre₃ : ζ₃.re < 0)
    (hlim_q1 : Tendsto
      (fun r : ℝ ↦
        (Ω * aoBoundaryLayerComplex α₁ α₂ ((r : ℂ) * ζ₁)) /
          (Complex.exp (-(3 * ((r : ℂ) * ζ₁) ^ 2 / 2)) / ((r : ℂ) * ζ₁)))
      atTop (𝓝 (Complex.I * (Real.sqrt 2 : ℂ) * (aoStokesMultiplier : ℂ))))
    (hlim_q3 : Tendsto
      (fun r : ℝ ↦
        (Ω * aoBoundaryLayerComplex α₁ α₂ ((r : ℂ) * ζ₃)) /
          (Complex.exp (-(3 * ((r : ℂ) * ζ₃) ^ 2 / 2)) / ((r : ℂ) * ζ₃)))
      atTop (𝓝 (-Complex.I * (Real.sqrt 2 : ℂ) * (aoStokesMultiplier : ℂ)))) :
    α₂ = 0 ∧
      Ω = -((2 * Real.sqrt 3 / Real.sqrt Real.pi) * aoStokesMultiplier : ℝ) ∧
      Ω = (-Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ) : ℝ) := by
  have hb_q1 : Tendsto
      (fun r : ℝ ↦
        (Ω * aoBoundaryLayerComplex α₁ α₂ ((r : ℂ) * ζ₁)) /
          (Complex.exp (-(3 * ((r : ℂ) * ζ₁) ^ 2 / 2)) / ((r : ℂ) * ζ₁)))
      atTop (𝓝 ((-α₂ / 3 - Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ)) * Ω)) := by
    have h := (tendsto_aoBoundaryLayerComplex_q1 α₁ α₂ hre₁ him₁).const_mul Ω
    have hcomm : Ω * (-α₂ / 3 - Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ)) =
        (-α₂ / 3 - Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ)) * Ω := by ring
    rw [hcomm] at h
    exact h.congr fun r ↦ by ring
  have hb_q3 : Tendsto
      (fun r : ℝ ↦
        (Ω * aoBoundaryLayerComplex α₁ α₂ ((r : ℂ) * ζ₃)) /
          (Complex.exp (-(3 * ((r : ℂ) * ζ₃) ^ 2 / 2)) / ((r : ℂ) * ζ₃)))
      atTop (𝓝 ((-α₂ / 3 + Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ)) * Ω)) := by
    have h := (tendsto_aoBoundaryLayerComplex_q3 α₁ α₂ him₃ hre₃).const_mul Ω
    have hcomm : Ω * (-α₂ / 3 + Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ)) =
        (-α₂ / 3 + Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ)) * Ω := by ring
    rw [hcomm] at h
    exact h.congr fun r ↦ by ring
  exact aoStokesMatching_system
    (tendsto_nhds_unique hb_q1 hlim_q1)
    (tendsto_nhds_unique hb_q3 hlim_q3)

/-- Concrete non-vacuous witness along `ζ₁ = 1 + 2i` (Q1) and `ζ₃ = -1 - 2i` (Q3) verifying that
`α₂ = 0` and `Ω = -√6 / π^{3/2}` satisfy both complex Stokes ray matching limits. -/
theorem aoStokesMatching_limits_satisfied (α₁ : ℂ) :
    let Ω : ℂ := (-Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ) : ℝ)
    let ζ₁ : ℂ := 1 + 2 * Complex.I
    let ζ₃ : ℂ := -1 - 2 * Complex.I
    Tendsto
        (fun r : ℝ ↦
          (Ω * aoBoundaryLayerComplex α₁ 0 ((r : ℂ) * ζ₁)) /
            (Complex.exp (-(3 * ((r : ℂ) * ζ₁) ^ 2 / 2)) / ((r : ℂ) * ζ₁)))
        atTop (𝓝 (Complex.I * (Real.sqrt 2 : ℂ) * (aoStokesMultiplier : ℂ))) ∧
      Tendsto
        (fun r : ℝ ↦
          (Ω * aoBoundaryLayerComplex α₁ 0 ((r : ℂ) * ζ₃)) /
            (Complex.exp (-(3 * ((r : ℂ) * ζ₃) ^ 2 / 2)) / ((r : ℂ) * ζ₃)))
        atTop (𝓝 (-Complex.I * (Real.sqrt 2 : ℂ) * (aoStokesMultiplier : ℂ))) := by
  intro Ω ζ₁ ζ₃
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hspi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs6_ne : (Real.sqrt 6 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hΩ_eq : Ω = -(Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) := by
    dsimp [Ω]; rw [hpi32]; push_cast; ring
  have hlam_eq : (aoStokesMultiplier : ℂ) = 1 / ((Real.pi : ℂ) * (Real.sqrt 2 : ℂ)) := by
    rw [aoStokesMultiplier]; push_cast; ring
  constructor
  · have h1 := (tendsto_aoBoundaryLayerComplex_q1 α₁ 0 (ζ := ζ₁)
      (by simp [ζ₁]) (by simp [ζ₁])).const_mul Ω
    have hlim : Ω * (-0 / 3 - Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ)) =
        Complex.I * (Real.sqrt 2 : ℂ) * (aoStokesMultiplier : ℂ) := by
      rw [hΩ_eq, hlam_eq]
      field_simp [hpi_ne, hspi_ne, hs6_ne, hs2_ne]
      ring
    rw [hlim] at h1
    exact h1.congr fun r ↦ by ring
  · have h3 := (tendsto_aoBoundaryLayerComplex_q3 α₁ 0 (ζ := ζ₃)
      (by simp [ζ₃]) (by simp [ζ₃])).const_mul Ω
    have hlim : Ω * (-0 / 3 + Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ)) =
        -Complex.I * (Real.sqrt 2 : ℂ) * (aoStokesMultiplier : ℂ) := by
      rw [hΩ_eq, hlam_eq]
      field_simp [hpi_ne, hspi_ne, hs6_ne, hs2_ne]
      ring
    rw [hlim] at h3
    exact h3.congr fun r ↦ by ring

/-! ### Section 3.5: Sign-normalized recurrence and proof of the Bender–Wu asymptotic -/

/-- Sign-normalized Bender–Wu coefficient `p_{n,k} = (-1)^n a_{n,k}` (`p_{n,k} > 0` for
`n ≥ 1` and `1 ≤ k ≤ 2n`). -/
def aoPosCoeff (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * aoCoeff n k

theorem aoPosCoeff_of_gt {n k : ℕ} (hk : 2 * n < k) : aoPosCoeff n k = 0 := by
  rw [aoPosCoeff, aoCoeff_of_gt hk, mul_zero]

theorem aoPosCoeff_one_one : aoPosCoeff 1 1 = 3 / 8 := by
  have heig : aoEigenvalue 1 = 3 / 4 := aoEigenvalue_one
  rw [aoEigenvalue_of_pos le_rfl] at heig
  rw [aoPosCoeff]
  norm_num
  linarith

theorem aoPosCoeff_top {n : ℕ} (hn : 1 ≤ n) :
    aoPosCoeff n (2 * n) = 1 / ((16 : ℝ) ^ n * (n.factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    have h2 := aoCoeff_rec (n := 1) (k := 2) (by omega) (by omega) (by omega)
    have h3 : aoCoeff 1 3 = 0 := aoCoeff_of_gt (by omega)
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      aoCoeff_zero_zero, aoCoeff_zero_of_pos (by omega : 1 ≤ 2), h3] at h2
    norm_num at h2
    rw [aoPosCoeff]
    norm_num
    linarith
  | succ m ih =>
    have hrec := aoCoeff_rec (n := m + 2) (k := 2 * (m + 2)) (by omega) (by omega) le_rfl
    have hgt1 : aoCoeff (m + 2) (2 * (m + 2) + 1) = 0 := aoCoeff_of_gt (by omega)
    have hsum0 : ∑ i ∈ Finset.Icc 1 (m + 2),
        aoEigenvalue i * aoCoeff (m + 2 - i) (2 * (m + 2)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [aoCoeff_of_gt (by omega), mul_zero]
    simp only [hgt1, mul_zero, zero_sub, hsum0, add_zero,
      show 2 ≤ 2 * (m + 2) by omega, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega,
      show 2 * (m + 2) - 2 = 2 * (m + 1) by omega] at hrec
    have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : 4 * ((m + 2 : ℕ) : ℝ) * aoPosCoeff (m + 2) (2 * (m + 2)) =
        (1 / 4 : ℝ) * aoPosCoeff (m + 1) (2 * (m + 1)) := by
      unfold aoPosCoeff
      have hp : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
      have hc : (2 : ℝ) * ((2 * (m + 2) : ℕ) : ℝ) = 4 * ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hc] at hrec
      rw [hp]
      linear_combination -((-1 : ℝ) ^ (m + 1)) * hrec
    rw [ih (by omega)] at hmul
    have hf : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hp16 : (16 : ℝ) ^ (m + 2) = 16 * (16 : ℝ) ^ (m + 1) := pow_succ' 16 (m + 1)
    have hden_ne : (16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [hf, hp16]
    apply mul_left_cancel₀ (show (4 : ℝ) * ((m + 2 : ℕ) : ℝ) ≠ 0 by positivity)
    rw [hmul]
    field_simp [hm_pos.ne', hden_ne]
    ring

theorem aoPosCoeff_rec {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    2 * (k : ℝ) * aoPosCoeff n k =
      ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * aoPosCoeff n (k + 1) +
        (if 3 ≤ k then (1 / 4 : ℝ) * aoPosCoeff (n - 1) (k - 2) else 0) -
        2 * ∑ i ∈ Finset.Icc 1 (n - 1), aoPosCoeff i 1 * aoPosCoeff (n - i) k := by
  have hrec := aoCoeff_rec (by omega : 1 ≤ n) hk1 (by omega : k ≤ 2 * n)
  have hite : (if 2 ≤ k then (1 / 4 : ℝ) * aoCoeff (n - 1) (k - 2) else 0) =
      if 3 ≤ k then (1 / 4 : ℝ) * aoCoeff (n - 1) (k - 2) else 0 := by
    by_cases hk3 : 3 ≤ k
    · simp only [hk3, show 2 ≤ k by omega, ↓reduceIte]
    · simp only [hk3, ↓reduceIte]
      by_cases hk2_eq : 2 ≤ k
      · have hkeq : k = 2 := by omega
        subst hkeq
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
        simp [hm, aoCoeff_succ_zero]
      · simp [hk2_eq]
  have hsum : ∑ i ∈ Finset.Icc 1 n, aoEigenvalue i * aoCoeff (n - i) k =
      ∑ i ∈ Finset.Icc 1 (n - 1), (-2 * aoCoeff i 1) * aoCoeff (n - i) k := by
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Nat.sub_self, aoCoeff_zero_of_pos hk1,
      mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [aoEigenvalue_of_pos hi.1]
  rw [hite, hsum] at hrec
  have hp_prev : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have hconv :
      (-1 : ℝ) ^ n * ∑ i ∈ Finset.Icc 1 (n - 1), (-2 * aoCoeff i 1) * aoCoeff (n - i) k =
        -2 * ∑ i ∈ Finset.Icc 1 (n - 1), aoPosCoeff i 1 * aoPosCoeff (n - i) k := by
    unfold aoPosCoeff
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hp_split : (-1 : ℝ) ^ n = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i) := by
      rw [← pow_add, show i + (n - i) = n by omega]
    rw [hp_split]
    ring
  have hite_mul :
      (-1 : ℝ) ^ n * (if 3 ≤ k then (1 / 4 : ℝ) * aoCoeff (n - 1) (k - 2) else 0) =
        -(if 3 ≤ k then (1 / 4 : ℝ) * aoPosCoeff (n - 1) (k - 2) else 0) := by
    unfold aoPosCoeff
    split_ifs <;> [ (rw [hp_prev]; ring); ring ]
  have hm := congrArg (fun x ↦ (-1 : ℝ) ^ n * x) hrec
  rw [mul_add, mul_sub, hconv, hite_mul,
    show (-1 : ℝ) ^ n * (2 * (k : ℝ) * aoCoeff n k) = 2 * (k : ℝ) * aoPosCoeff n k by
      unfold aoPosCoeff; ring,
    show (-1 : ℝ) ^ n * (((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * aoCoeff n (k + 1)) =
      ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * aoPosCoeff n (k + 1) by
      unfold aoPosCoeff; ring] at hm
  linarith

/-- Ratio convergence `aoPosCoeff n 1 / aoTemplate n 1 → 1` as `n → ∞`. -/
theorem tendsto_aoPosCoeff_one_div_aoTemplate :
    Tendsto (fun n : ℕ ↦ aoPosCoeff n 1 / aoTemplate n 1) atTop (𝓝 1) :=
  tendsto_aoSeq_one_div_aoTemplate
    (fun hn ↦ aoPosCoeff_top hn)
    (fun hk ↦ aoPosCoeff_of_gt hk)
    aoPosCoeff_one_one
    (fun hn hk1 hk2 ↦ aoPosCoeff_rec hn hk1 hk2)

/-- Bender–Wu large-order asymptotic formula (`\eqref{ex3lambdan}`, line 814) for the ground-state
anharmonic oscillator eigenvalue perturbation coefficients:
`λ_n / ((-1)^{n+1} √6 / π^{3/2} · 3^n Γ(n + 1/2)) → 1` as `n → ∞`. -/
theorem anharmonicOscillatorBenderWuAsymptotic :
    Tendsto (fun n : ℕ ↦ aoEigenvalue n /
      ((-1 : ℝ) ^ (n + 1) * Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ) *
        (3 : ℝ) ^ n * Real.Gamma (n + 1 / 2))) atTop (𝓝 1) := by
  have hprod :=
    tendsto_aoPosCoeff_one_div_aoTemplate.mul tendsto_two_mul_aoTemplate_one_div_benderWu
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have htn_ne : aoTemplate n 1 ≠ 0 := (aoTemplate_pos hn le_rfl (by omega)).ne'
  have hsign_ne : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have heig : aoEigenvalue n = (-1 : ℝ) ^ (n + 1) * (2 * aoPosCoeff n 1) := by
    rw [aoEigenvalue_of_pos hn, aoPosCoeff]
    have hp : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
      rw [← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul]
    linear_combination -2 * aoCoeff n 1 * hp
  rw [heig]
  have hden_eq :
      (-1 : ℝ) ^ (n + 1) * Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ) *
        (3 : ℝ) ^ n * Real.Gamma ((n : ℝ) + 1 / 2) =
      (-1 : ℝ) ^ (n + 1) *
        ((Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ)) * (3 : ℝ) ^ n * Real.Gamma ((n : ℝ) + 1 / 2)) := by
    ring
  rw [hden_eq]
  generalize hB :
    (Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ)) * (3 : ℝ) ^ n * Real.Gamma ((n : ℝ) + 1 / 2) = B
  by_cases hB0 : B = 0
  · simp [hB0]
  · field_simp [htn_ne, hsign_ne, hB0]

/-- Matched-amplitude form of the Bender–Wu eigenvalue asymptotic (`\eqref{ex3lambdan}`) for the
matched Stokes amplitude `Ω = -(2 √3 / √π) Λ = -√6 / π^{3/2}`. -/
theorem anharmonicOscillatorBenderWuAsymptotic_matched {Ω : ℝ}
    (hΩ : Ω = -(2 * Real.sqrt 3 / Real.sqrt Real.pi) * aoStokesMultiplier) :
    Tendsto (fun n : ℕ ↦ aoEigenvalue n /
      (Ω * (-1 : ℝ) ^ n * (3 : ℝ) ^ n * Real.Gamma (n + 1 / 2))) atTop (𝓝 1) := by
  have hΩ' : Ω = -Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ) := hΩ.trans stokesAmplitude_real_eq
  refine anharmonicOscillatorBenderWuAsymptotic.congr fun n ↦ ?_
  rw [hΩ', pow_succ (-1 : ℝ) n]
  ring

/-- Uniqueness of the boundary-layer amplitude `Ω = -(2 √3 / √π) Λ` from the proved Bender–Wu
asymptotic formula (`\eqref{ex3lambdan}`). -/
theorem stokesAmplitude_eq_of_benderWuAsymptotic {Ω : ℝ}
    (hΩ_asymp : Tendsto (fun n : ℕ ↦ aoEigenvalue n /
      (Ω * (-1 : ℝ) ^ n * (3 : ℝ) ^ n * Real.Gamma (n + 1 / 2))) atTop (𝓝 1)) :
    Ω = -(2 * Real.sqrt 3 / Real.sqrt Real.pi) * aoStokesMultiplier := by
  rw [stokesAmplitude_real_eq]
  set c := -Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
    have hpi : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    exact div_ne_zero (neg_ne_zero.mpr hs6) hpi
  have hΩ_ne : Ω ≠ 0 := by
    intro h0
    subst h0
    have hzero : Tendsto (fun n : ℕ ↦ aoEigenvalue n /
        ((0 : ℝ) * (-1 : ℝ) ^ n * (3 : ℝ) ^ n * Real.Gamma (n + 1 / 2))) atTop (𝓝 0) := by
      simp
    exact zero_ne_one (tendsto_nhds_unique hzero hΩ_asymp)
  have hscaled : Tendsto (fun n : ℕ ↦ (Ω / c) * (aoEigenvalue n /
      (Ω * (-1 : ℝ) ^ n * (3 : ℝ) ^ n * Real.Gamma (n + 1 / 2)))) atTop (𝓝 ((Ω / c) * 1)) :=
    hΩ_asymp.const_mul (Ω / c)
  rw [mul_one] at hscaled
  have hcongr : Tendsto (fun n : ℕ ↦ (Ω / c) * (aoEigenvalue n /
      (Ω * (-1 : ℝ) ^ n * (3 : ℝ) ^ n * Real.Gamma (n + 1 / 2)))) atTop (𝓝 1) := by
    refine anharmonicOscillatorBenderWuAsymptotic.congr fun n ↦ ?_
    have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hthree : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hgam : Real.Gamma (n + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2)).ne'
    have hpow : (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ n * (-1 : ℝ) := pow_succ (-1 : ℝ) n
    dsimp only [c]
    rw [hpow]
    field_simp [hc_ne, hΩ_ne, hsign, hthree, hgam]
  have hratio : Ω / c = 1 := tendsto_nhds_unique hscaled hcongr
  exact div_eq_one_iff_eq hc_ne |>.mp hratio

end Papers.arxiv_2509_14763
