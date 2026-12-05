module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Fejér–Riesz Complementary Polynomials (`arXiv:2503.18696`)

Self-contained proof under standard Lean axioms of the real Fejér–Riesz complementary polynomial
factorization used in Quantum Signal Processing (Gilyén–Su–Low–Wiebe 2019, Theorem 4 & Corollary 5).

## Main definitions

* `Papers.«arxiv-2503.18696».HasParityDegree`: parity-and-degree bound on a polynomial's
  coefficients (`∀ k, P.coeff k ≠ 0 → k % 2 = d % 2 ∧ k ≤ d`).
* `Papers.«arxiv-2503.18696».HasStrictParityDegree`: strict degree variant for complementary QSP
  polynomials (`∀ k, Q.coeff k ≠ 0 → k % 2 = (d + 1) % 2 ∧ k < d`).

## Main results

* `exists_fejerRiesz_real`: for any real polynomial `P` with parity `d % 2`, degree `≤ d`, and
  `|P(x)| ≤ 1` on `[-1, 1]`, there exist real polynomials `A, B` with `HasParityDegree d A`,
  `HasStrictParityDegree d B`, and `A(x)² + (1 - x²) B(x)² = 1 - P(x)²` on `[-1, 1]`.
-/

public section

namespace Papers.arxiv_2503_18696

open Polynomial Complex Finset
open scoped Real

/-! ### Parity-degree predicate and 2×2 QSP matrices -/

/-- A polynomial `P` has parity `d % 2` and degree at most `d`: every nonzero coefficient index `k`
satisfies `k % 2 = d % 2` and `k ≤ d`. -/
@[expose] def HasParityDegree {R : Type*} [Semiring R] (d : ℕ) (P : R[X]) : Prop :=
  ∀ k, P.coeff k ≠ 0 → k % 2 = d % 2 ∧ k ≤ d

/-- Strict degree variant used for the complementary QSP polynomial `Q` (degree `< d`, parity
`(d + 1) % 2`); note that for `d = 0` this forces `Q = 0`. -/
@[expose] def HasStrictParityDegree {R : Type*} [Semiring R] (d : ℕ) (Q : R[X]) : Prop :=
  ∀ k, Q.coeff k ≠ 0 → k % 2 = (d + 1) % 2 ∧ k < d

theorem HasParityDegree.natDegree_le {R : Type*} [Semiring R] {d : ℕ} {P : R[X]}
    (hP : HasParityDegree d P) : P.natDegree ≤ d := by
  by_cases h0 : P = 0
  · simp [h0]
  · exact (hP P.natDegree (Polynomial.leadingCoeff_ne_zero.mpr h0)).2

theorem HasParityDegree.coeff_eq_zero_of_gt {R : Type*} [Semiring R] {d : ℕ} {P : R[X]}
    (hP : HasParityDegree d P) {k : ℕ} (hk : d < k) : P.coeff k = 0 := by
  by_contra hne
  exact absurd (hP k hne).2 (not_le.mpr hk)

theorem HasStrictParityDegree.coeff_eq_zero_of_ge {R : Type*} [Semiring R] {d : ℕ} {Q : R[X]}
    (hQ : HasStrictParityDegree d Q) {k : ℕ} (hk : d ≤ k) : Q.coeff k = 0 := by
  by_contra hne
  exact absurd (hQ k hne).2 (not_lt.mpr hk)

theorem HasStrictParityDegree.eq_zero_of_zero {R : Type*} [Semiring R] {Q : R[X]}
    (hQ : HasStrictParityDegree 0 Q) : Q = 0 := by
  ext k
  exact hQ.coeff_eq_zero_of_ge (Nat.zero_le k)


theorem poly_eq_zero_of_eval_Icc (F : ℂ[X])
    (hF : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → F.eval (x : ℂ) = 0) : F = 0 := by
  by_contra hne
  have hinf : ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1).Infinite :=
    (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
  have hsub : ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1) ⊆ (F.roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    exact hF x hx
  exact hinf ((F.roots.toFinset.finite_toSet).subset hsub)


/-! ### Part 3: Fejér–Riesz Complementary Polynomials -/

private theorem finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp [← Polynomial.lcoeff_apply]

private theorem even_parity_T (n : ℕ) : HasParityDegree n (Polynomial.Chebyshev.T ℝ (n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      intro k hk
      simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.coeff_one] at hk
      split_ifs at hk with h0
      · subst h0; simp
      · exact absurd rfl hk
    | 1 =>
      intro k hk
      simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.coeff_X] at hk
      split_ifs at hk with h1
      · subst h1; simp
      · exact absurd rfl hk
    | m + 2 =>
      have hrec : Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (m : ℤ) := by
        have h := Polynomial.Chebyshev.T_add_one ℝ ((m + 1 : ℕ) : ℤ)
        have h1 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by omega
        have h2 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [h1, h2] at h
        exact h
      rw [hrec]
      intro k hk
      have hih1 := ih (m + 1) (by omega)
      have hih0 := ih m (by omega)
      simp only [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_ofNat_mul] at hk
      cases k with
      | zero =>
        simp only [Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, neg_ne_zero] at hk
        have := hih0 0 hk
        exact ⟨by omega, by omega⟩
      | succ j =>
        simp only [Polynomial.coeff_X_mul] at hk
        by_cases h1 : (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).coeff j ≠ 0
        · have := hih1 j h1
          exact ⟨by omega, by omega⟩
        · push Not at h1
          rw [h1, mul_zero, zero_sub, neg_ne_zero] at hk
          have := hih0 (j + 1) hk
          exact ⟨by omega, by omega⟩

private theorem even_parity_U (n : ℕ) : HasParityDegree n (Polynomial.Chebyshev.U ℝ (n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      intro k hk
      simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.coeff_one] at hk
      split_ifs at hk with h0
      · subst h0; simp
      · exact absurd rfl hk
    | 1 =>
      intro k hk
      simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_X] at hk
      split_ifs at hk with h1
      · subst h1; simp
      · simp at hk
    | m + 2 =>
      have hrec : Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (m : ℤ) := by
        have h := Polynomial.Chebyshev.U_add_one ℝ ((m + 1 : ℕ) : ℤ)
        have h1 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by omega
        have h2 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [h1, h2] at h
        exact h
      rw [hrec]
      intro k hk
      have hih1 := ih (m + 1) (by omega)
      have hih0 := ih m (by omega)
      simp only [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_ofNat_mul] at hk
      cases k with
      | zero =>
        simp only [Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, neg_ne_zero] at hk
        have := hih0 0 hk
        exact ⟨by omega, by omega⟩
      | succ j =>
        simp only [Polynomial.coeff_X_mul] at hk
        by_cases h1 : (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).coeff j ≠ 0
        · have := hih1 j h1
          exact ⟨by omega, by omega⟩
        · push Not at h1
          rw [h1, mul_zero, zero_sub, neg_ne_zero] at hk
          have := hih0 (j + 1) hk
          exact ⟨by omega, by omega⟩

private theorem hasParityDegree_of_le_same_mod {d m : ℕ} {P : ℝ[X]}
    (hm : m ≤ d) (hmod : m % 2 = d % 2) (hP : HasParityDegree m P) : HasParityDegree d P :=
  fun k hk ↦ ⟨(hP k hk).1.trans hmod, (hP k hk).2.trans hm⟩

private theorem hasParityDegree_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, HasParityDegree d (f i)) : HasParityDegree d (∑ i ∈ s, f i) := by
  intro k hk
  rw [finset_sum_coeff] at hk
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact hf i hi k hne

private theorem hasParityDegree_smul (d : ℕ) (c : ℝ) {P : ℝ[X]} (hP : HasParityDegree d P) :
    HasParityDegree d (Polynomial.C c * P) := by
  intro k hk
  rw [Polynomial.coeff_C_mul] at hk
  exact hP k (right_ne_zero_of_mul hk)

/-- Unit-circle roots of a Laurent polynomial nonnegative on the unit circle have even
multiplicity. -/
private theorem even_rootMultiplicity_on_unit_circle {F : ℂ[X]} (hF : F ≠ 0) (d' : ℕ)
    (hnonneg : ∀ θ : ℝ, ∃ y : ℝ, 0 ≤ y ∧
      Complex.exp (-(2 * (d' : ℂ)) * Complex.I * (θ : ℂ)) *
        F.eval (Complex.exp (2 * Complex.I * (θ : ℂ))) = (y : ℂ))
    {r : ℂ} (hr : ‖r‖ = 1) :
    Even (F.rootMultiplicity r) := by
  classical
  set m := F.rootMultiplicity r
  by_contra hnot
  have hodd : Odd m := Nat.not_even_iff_odd.mp hnot
  -- Factor `F = (X - C r) ^ m * J` with `J.eval r ≠ 0`
  have hdvd : (X - Polynomial.C r) ^ m ∣ F := Polynomial.pow_rootMultiplicity_dvd F r
  rcases hdvd with ⟨J, hJeq⟩
  have hJr : J.eval r ≠ 0 := by
    intro h0
    have hdvd1 : (X - Polynomial.C r) ∣ J := Polynomial.dvd_iff_isRoot.mpr h0
    rcases hdvd1 with ⟨K, rfl⟩
    have hdvd_succ : (X - Polynomial.C r) ^ (m + 1) ∣ F := by
      refine ⟨K, ?_⟩
      rw [hJeq, pow_succ]; ring
    have hle := (Polynomial.le_rootMultiplicity_iff hF).mpr hdvd_succ
    omega
  -- Write `r = exp (2 * I * θ₀)` with `θ₀ = arg r / 2`
  let θ₀ : ℝ := Complex.arg r / 2
  have hr_eq : Complex.exp (2 * Complex.I * (θ₀ : ℂ)) = r := by
    have h := Complex.norm_mul_exp_arg_mul_I r
    rw [hr, Complex.ofReal_one, one_mul] at h
    convert h using 2
    simp only [θ₀, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  -- Let `g(t) = exp(-2 d' I (θ₀ + t)) * F(exp(2 I (θ₀ + t)))`, which is a nonnegative real for all
  -- t
  -- Divide by `t^m`: as t → 0, `g(t) / t^m → c₀ = exp(-2 d' I θ₀) * (2 I r)^m * J(r) ≠ 0`.
  let c₀ : ℂ := Complex.exp (-(2 * (d' : ℂ)) * Complex.I * (θ₀ : ℂ)) *
    (2 * Complex.I * r) ^ m * J.eval r
  have hc₀_ne : c₀ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) hJr
    exact pow_ne_zero m (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (norm_ne_zero_iff.mp (by rw [hr]; norm_num)))
  -- Show `Tendsto (fun t : ℝ ↦ ((exp (2 I (θ₀ + t)) - r) / t)) (𝓝[≠] 0) (𝓝 (2 I r))`
  have hslope : Filter.Tendsto (fun t : ℝ ↦ (Complex.exp (2 * Complex.I * ((θ₀ +
    t : ℝ) : ℂ)) - r) / (t : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * Complex.I * r)) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ((θ₀ + t : ℝ) : ℂ)))
        (2 * Complex.I * r) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (θ₀ + t : ℝ)) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add θ₀
      have h2 : HasDerivAt (fun t : ℝ ↦ ((θ₀ + t : ℝ) : ℂ)) (1 : ℂ) 0 := by
        simpa using h1.ofReal_comp
      have h3 : HasDerivAt (fun t : ℝ ↦ 2 * Complex.I * ((θ₀ + t : ℝ) : ℂ)) (2 * Complex.I) 0 := by
        simpa using h2.const_mul (2 * Complex.I)
      have h4 := h3.cexp
      convert h4 using 1
      simp only [add_zero, hr_eq]
      ring
    have hlim := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope, vsub_eq_sub, sub_zero, add_zero, hr_eq]
    rw [div_eq_inv_mul, Complex.real_smul, Complex.ofReal_inv]
  have hcont_exp : Filter.Tendsto
      (fun t : ℝ ↦ Complex.exp (-(2 * (d' : ℂ)) * Complex.I * ((θ₀ + t : ℝ) : ℂ)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (Complex.exp (-(2 * (d' : ℂ)) * Complex.I * (θ₀ : ℂ)))) := by
    have hc : Continuous (fun t : ℝ ↦ Complex.exp (-(2 * (d' : ℂ)) * Complex.I * ((θ₀ +
      t : ℝ) : ℂ))) := by
      fun_prop
    have ht0 :=
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa [add_zero] using ht0
  have hcont_J : Filter.Tendsto
      (fun t : ℝ ↦ J.eval (Complex.exp (2 * Complex.I * ((θ₀ + t : ℝ) : ℂ))))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (J.eval r)) := by
    have hc : Continuous (fun t : ℝ ↦ J.eval (Complex.exp (2 * Complex.I * ((θ₀ +
      t : ℝ) : ℂ)))) := by
      have h1 : Continuous (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ((θ₀ + t : ℝ) : ℂ))) := by
        fun_prop
      exact J.continuous.comp h1
    have ht0 :=
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa [add_zero, hr_eq] using ht0
  have hlim_all : Filter.Tendsto
      (fun t : ℝ ↦ (Complex.exp (-(2 * (d' : ℂ)) * Complex.I * ((θ₀ + t : ℝ) : ℂ)) *
        F.eval (Complex.exp (2 * Complex.I * ((θ₀ + t : ℝ) : ℂ)))) / ((t : ℂ) ^ m))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds c₀) := by
    have hprod := (hcont_exp.mul (hslope.pow m)).mul hcont_J
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [hJeq]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [div_pow]
    field_simp [pow_ne_zero m ht0]
  -- Evaluate along `t > 0` (gives `c₀.re ≥ 0` and `c₀.im = 0`) and `t < 0` (gives `c₀.re ≤ 0`)
  have hpos_lim := hlim_all.mono_left (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
    ne_of_gt ht))
  have hneg_lim := hlim_all.mono_left (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Iio (0 : ℝ)) ↦
    ne_of_lt ht))
  have hre_nonneg : 0 ≤ c₀.re := by
    have hre := (Complex.continuous_re.tendsto c₀).comp hpos_lim
    refine ge_of_tendsto hre ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rcases hnonneg (θ₀ + t) with ⟨y, hy, hyeq⟩
    simp only [Function.comp_apply, hyeq]
    have htm : 0 < t ^ m := pow_pos ht m
    have hdiv : ((y : ℂ) / ((t : ℂ) ^ m)) = ((y / t ^ m : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.ofReal_re]
    exact div_nonneg hy htm.le
  have hre_nonpos : c₀.re ≤ 0 := by
    have hre := (Complex.continuous_re.tendsto c₀).comp hneg_lim
    refine le_of_tendsto hre ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rcases hnonneg (θ₀ + t) with ⟨y, hy, hyeq⟩
    simp only [Function.comp_apply, hyeq]
    have htm : t ^ m < 0 := hodd.pow_neg ht
    have hdiv : ((y : ℂ) / ((t : ℂ) ^ m)) = ((y / t ^ m : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.ofReal_re]
    exact div_nonpos_of_nonneg_of_nonpos hy htm.le
  have him_zero : c₀.im = 0 := by
    have him := (Complex.continuous_im.tendsto c₀).comp hpos_lim
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ((Complex.exp (-(2 * (d' : ℂ)) * Complex.I * ((θ₀ + t : ℝ) : ℂ)) *
          F.eval (Complex.exp (2 * Complex.I * ((θ₀ + t : ℝ) : ℂ)))) / ((t : ℂ) ^ m)).im = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t _
      rcases hnonneg (θ₀ + t) with ⟨y, _, hyeq⟩
      rw [hyeq]
      have hdiv : ((y : ℂ) / ((t : ℂ) ^ m)) = ((y / t ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, Complex.ofReal_im]
    exact tendsto_nhds_unique him (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  exact hc₀_ne (Complex.ext (le_antisymm hre_nonpos hre_nonneg) him_zero)

/-- Root multiplicity symmetry under reciprocal `z ↦ z⁻¹` for palindromic polynomials
`z ^ (2 * d') * F(z⁻¹) = F(z)` with `F(0) ≠ 0`. -/
private theorem rootMultiplicity_inv_of_palindromic {F : ℂ[X]} (hF : F ≠ 0) (d' : ℕ)
    (hdeg : F.natDegree = 2 * d')
    (hpal : ∀ z : ℂ, z ≠ 0 → z ^ (2 * d') * F.eval z⁻¹ = F.eval z)
    {r : ℂ} (hr : r ≠ 0) :
    F.rootMultiplicity r⁻¹ = F.rootMultiplicity r := by
  -- Prove `m ≤ rootMultiplicity r⁻¹` from `(X - C r)^m ∣ F`, then apply twice!
  have hle : ∀ {a : ℂ}, a ≠ 0 → F.rootMultiplicity a ≤ F.rootMultiplicity a⁻¹ := by
    intro a ha
    set m := F.rootMultiplicity a
    rcases Polynomial.pow_rootMultiplicity_dvd F a with ⟨J, hJeq⟩
    have hJne : J ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hJeq; exact hF hJeq
    have hJdeg : J.natDegree ≤ 2 * d' - m := by
      have h1 : F.natDegree = m + J.natDegree := by
        rw [hJeq, Polynomial.natDegree_mul (pow_ne_zero m (Polynomial.X_sub_C_ne_zero a)) hJne,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      omega
    have hm_le : m ≤ 2 * d' := by
      have h1 : F.natDegree = m + J.natDegree := by
        rw [hJeq, Polynomial.natDegree_mul (pow_ne_zero m (Polynomial.X_sub_C_ne_zero a)) hJne,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      omega
    -- Construct the reciprocal polynomial `J_rev` of degree `≤ 2 * d' - m`
    let J_rev : ℂ[X] := ∑ k ∈ Finset.range (2 * d' - m + 1),
      Polynomial.C (J.coeff k) * X ^ (2 * d' - m - k)
    have hJrev_eval : ∀ z : ℂ, z ≠ 0 → J_rev.eval z = z ^ (2 * d' - m) * J.eval z⁻¹ := by
      intro z hz
      simp only [J_rev, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hJdeg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ 2 * d' - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [inv_pow]
      have hpow : z ^ (2 * d' - m) * (z ^ k)⁻¹ = z ^ (2 * d' - m - k) := by
        rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k hz), ← pow_add, Nat.sub_add_cancel hkle]
      calc
        J.coeff k * z ^ (2 * d' - m - k)
            = J.coeff k * (z ^ (2 * d' - m) * (z ^ k)⁻¹) := by rw [hpow]
        _ = z ^ (2 * d' - m) * (J.coeff k * (z ^ k)⁻¹) := by ring
    have hF_eq : F = (X - Polynomial.C a⁻¹) ^ m * (Polynomial.C ((-a) ^ m) * J_rev) := by
      rw [← sub_eq_zero]
      refine poly_eq_zero_of_eval_Icc _ fun x hx ↦ ?_
      -- Evaluate at nonzero points; actually we need all x ∈ [-1, 1], handle x = 0 by continuity!
      -- Even simpler: use `Polynomial.funext`? No, check nonzero points in (0, 1]!
      have hnz : ∀ y : ℝ, y ∈ Set.Icc (1 / 2 : ℝ) 1 →
          (F - (X - Polynomial.C a⁻¹) ^ m * (Polynomial.C ((-a) ^ m) * J_rev)).eval (y : ℂ) =
            0 := by
        intro y hy
        have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.1])
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, hJrev_eval (y : ℂ) hy0]
        rw [← hpal (y : ℂ) hy0, hJeq]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        have hlin : (y : ℂ) * ((y : ℂ)⁻¹ - a) = ((y : ℂ) - a⁻¹) * (-a) := by
          field_simp [hy0, ha]
          ring
        have hsplit : (y : ℂ) ^ (2 * d') = (y : ℂ) ^ m * (y : ℂ) ^ (2 * d' - m) := by
          rw [← pow_add, Nat.add_sub_of_le hm_le]
        rw [hsplit]
        calc
          (y : ℂ) ^ m * (y : ℂ) ^ (2 * d' - m) * (((y : ℂ)⁻¹ - a) ^ m * J.eval (y : ℂ)⁻¹) -
              ((y : ℂ) - a⁻¹) ^ m * ((-a) ^ m * ((y : ℂ) ^ (2 * d' - m) * J.eval (y : ℂ)⁻¹))
              = ((y : ℂ) * ((y : ℂ)⁻¹ - a)) ^ m * ((y : ℂ) ^ (2 * d' - m) * J.eval (y : ℂ)⁻¹) -
                  (((y : ℂ) - a⁻¹) * (-a)) ^ m * ((y : ℂ) ^ (2 * d' - m) * J.eval (y : ℂ)⁻¹) := by
                rw [mul_pow, mul_pow]; ring
          _ = 0 := by rw [hlin, sub_self]
      have hpoly0 : F - (X - Polynomial.C a⁻¹) ^ m * (Polynomial.C ((-a) ^ m) * J_rev) = 0 := by
        by_contra hne
        have hinf : ((fun y : ℝ ↦ (y : ℂ)) '' Set.Icc (1 / 2 : ℝ) 1).Infinite :=
          (Set.Icc_infinite (by norm_num : (1 / 2 : ℝ) < 1)).image Complex.ofReal_injective.injOn
        have hsub : ((fun y : ℝ ↦ (y : ℂ)) '' Set.Icc (1 / 2 : ℝ) 1) ⊆
            ((F - (X - Polynomial.C a⁻¹) ^ m * (Polynomial.C ((-a) ^ m) * J_rev)).roots.toFinset :
              Set ℂ) := by
          rintro _ ⟨y, hy, rfl⟩
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
            Polynomial.IsRoot]
          exact hnz y hy
        exact hinf (((F - (X - Polynomial.C a⁻¹) ^ m *
          (Polynomial.C ((-a) ^ m) * J_rev)).roots.toFinset.finite_toSet).subset hsub)
      rw [hpoly0, Polynomial.eval_zero]
    exact (Polynomial.le_rootMultiplicity_iff hF).mpr ⟨Polynomial.C ((-a) ^ m) * J_rev, hF_eq⟩
  exact le_antisymm (by simpa using hle (inv_ne_zero hr)) (hle hr)

/-- Conjugate root multiplicity symmetry for real-coefficient polynomials in `ℂ[X]`. -/
private theorem rootMultiplicity_conj_of_real {F : ℂ[X]} (hF : F ≠ 0)
    (hreal : F.map (starRingEnd ℂ) = F) (r : ℂ) :
    F.rootMultiplicity (star r) = F.rootMultiplicity r := by
  have hle : ∀ a : ℂ, F.rootMultiplicity a ≤ F.rootMultiplicity (star a) := by
    intro a
    set m := F.rootMultiplicity a
    rcases Polynomial.pow_rootMultiplicity_dvd F a with ⟨J, hJeq⟩
    have hmap := congr_arg (Polynomial.map (starRingEnd ℂ)) hJeq
    rw [hreal, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at hmap
    exact (Polynomial.le_rootMultiplicity_iff hF).mpr ⟨J.map (starRingEnd ℂ), hmap⟩
  exact le_antisymm (by simpa using hle (star r)) (hle r)

/-- **Real Fejér–Riesz complementary polynomial theorem**: for any real polynomial `P` with parity
`d % 2`, degree `≤ d`, and `|P(x)| ≤ 1` for all `x ∈ [-1, 1]`, there exist real polynomials `A, B`
with `HasParityDegree d A`, `HasStrictParityDegree d B`, and
`(A.eval x)² + (1 - x²) (B.eval x)² = 1 - (P.eval x)²` for all `x ∈ [-1, 1]`. -/
theorem exists_fejerRiesz_real (d : ℕ) (P : ℝ[X]) (hP : HasParityDegree d P)
    (hbound : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → |P.eval x| ≤ 1) :
    ∃ A B : ℝ[X], HasParityDegree d A ∧ HasStrictParityDegree d B ∧
      ∀ x : ℝ, x ∈ Set.Icc (-1) 1 →
        (A.eval x) ^ 2 + (1 - x ^ 2) * (B.eval x) ^ 2 = 1 - (P.eval x) ^ 2 := by
  classical
  let R : ℝ[X] := 1 - P ^ 2
  have hR_par : ∀ k, R.coeff k ≠ 0 → k % 2 = 0 ∧ k ≤ 2 * d := by
    intro k hk
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_one, sq, Polynomial.coeff_mul] at hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte, zero_sub, neg_ne_zero] at hk
      obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      simp only [Finset.mem_antidiagonal] at hab
      have ha := hP a (left_ne_zero_of_mul hterm)
      have hb := hP b (right_ne_zero_of_mul hterm)
      exact ⟨by omega, by omega⟩
  have hR_nonneg : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → 0 ≤ R.eval x := by
    intro x hx
    simp only [R, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]
    have h1 := abs_le.mp (hbound x hx)
    nlinarith
  -- Construct `H(w) = ∑ k ∈ range (d + 1), (R.coeff (2*k) / 4^k) * w^(d - k) * (w + 1)^(2*k)`
  let H : ℝ[X] := ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (R.coeff (2 * k) / (4 : ℝ) ^ k) * X ^ (d - k) * (X + 1) ^ (2 * k)
  let Hc : ℂ[X] := H.map (algebraMap ℝ ℂ)
  have hHc_real : Hc.map (starRingEnd ℂ) = Hc := by
    simp only [Hc, Polynomial.map_map]
    congr 1
    ext x
    simp
  have hHc_deg : Hc.natDegree ≤ 2 * d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      (Polynomial.C (R.coeff (2 * k) / (4 : ℝ) ^ k) * X ^ (d - k) * (X + 1) ^ (2 * k)).natDegree
          ≤ (Polynomial.C (R.coeff (2 * k) / (4 : ℝ) ^ k) * X ^ (d - k)).natDegree +
              ((X + 1 : ℝ[X]) ^ (2 * k)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (Polynomial.C (R.coeff (2 * k) / (4 : ℝ) ^ k)).natDegree +
        (X ^ (d - k) : ℝ[X]).natDegree +
            2 * k * (X + 1 : ℝ[X]).natDegree :=
          add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
      _ ≤ 0 + (d - k) + 2 * k * 1 := by
          have hX1 : (X + 1 : ℝ[X]).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_add_le _ _).trans ?_
            simp
          have h2k : 2 * k * (X + 1 : ℝ[X]).natDegree ≤ 2 * k * 1 :=
            Nat.mul_le_mul_left (2 * k) hX1
          have hXk : (X ^ (d - k) : ℝ[X]).natDegree ≤ d - k := by simp
          simp only [Polynomial.natDegree_C]
          omega
      _ ≤ 2 * d := by omega
  have hHc_pal : ∀ z : ℂ, z ≠ 0 → z ^ (2 * d) * Hc.eval z⁻¹ = Hc.eval z := by
    intro z hz
    have hcoe : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ ↦ rfl
    simp only [Hc, H, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Finset.mul_sum, hcoe]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : z ^ (2 * d) * ((z⁻¹) ^ (d - k) * (z⁻¹ + 1) ^ (2 * k)) =
        z ^ (d - k) * (z + 1) ^ (2 * k) := by
      have h1 : z⁻¹ + 1 = z⁻¹ * (1 + z) := by field_simp [hz]
      rw [h1, mul_pow, inv_pow, inv_pow]
      have hsplit : z ^ (2 * d) = z ^ (d - k) * z ^ (d - k) * z ^ (2 * k) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hsplit]
      have hnz1 : z ^ (d - k) ≠ 0 := pow_ne_zero _ hz
      have hnz2 : z ^ (2 * k) ≠ 0 := pow_ne_zero _ hz
      field_simp [hnz1, hnz2]
      ring
    calc
      z ^ (2 * d) * (↑(R.coeff (2 * k) / 4 ^ k) * (z⁻¹) ^ (d - k) * (z⁻¹ + 1) ^ (2 * k))
          = ↑(R.coeff (2 * k) / 4 ^ k) * (z ^ (2 * d) * ((z⁻¹) ^ (d - k) * (z⁻¹ +
            1) ^ (2 * k))) := by
            ring
      _ = ↑(R.coeff (2 * k) / 4 ^ k) * z ^ (d - k) * (z + 1) ^ (2 * k) := by rw [hpow]; ring
  have hHc_unit : ∀ θ : ℝ,
      Complex.exp (-(2 * (d : ℂ)) * Complex.I * (θ : ℂ)) *
        Hc.eval (Complex.exp (2 * Complex.I * (θ : ℂ))) = ((R.eval (Real.cos θ) : ℝ) : ℂ) := by
    intro θ
    set w : ℂ := Complex.exp (2 * Complex.I * (θ : ℂ))
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hexp_neg_d : Complex.exp (-(2 * (d : ℂ)) * Complex.I * (θ : ℂ)) = (w ^ d)⁻¹ := by
      dsimp only [w]
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; ring
    have hcos_sq : (w + 1) ^ 2 / (4 * w) = ((Real.cos θ : ℂ) ^ 2) := by
      have hcos : (Real.cos θ : ℂ) = (Complex.exp (Complex.I * (θ : ℂ)) +
          Complex.exp (-Complex.I * (θ : ℂ))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos]
        congr 1; ring_nf
      have hw_eq : w = Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
        dsimp only [w]
        rw [← Complex.exp_add]; congr 1; ring
      have he_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      have he_inv : Complex.exp (-Complex.I * (θ : ℂ)) = (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      rw [hcos, hw_eq, he_inv]
      field_simp [he_ne]
      ring
    rw [hexp_neg_d]
    have hcoe : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ ↦ rfl
    simp only [Hc, H, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Finset.mul_sum, hcoe]
    have hReval : ((R.eval (Real.cos θ) : ℝ) : ℂ) =
        ∑ k ∈ Finset.range (d + 1), (R.coeff (2 * k) : ℂ) * (Real.cos θ : ℂ) ^ (2 * k) := by
      have hRdeg : R.natDegree ≤ 2 * d := by
        by_cases h0 : R = 0
        · simp [h0]
        · exact (hR_par R.natDegree (Polynomial.leadingCoeff_ne_zero.mpr h0)).2
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hRdeg), Complex.ofReal_sum]
      -- Split sum over `range (2 * d + 1)` into even and odd indices
      have hsum_even : ∀ n : ℕ,
          (∑ j ∈ Finset.range (2 * n + 1), (R.coeff j : ℂ) * (Real.cos θ : ℂ) ^ j) =
          ∑ k ∈ Finset.range (n + 1), (R.coeff (2 * k) : ℂ) * (Real.cos θ : ℂ) ^ (2 * k) := by
        intro n
        induction n with
        | zero => simp
        | succ m ihm =>
          have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
          rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ihm]
          have hodd : R.coeff (2 * m + 1) = 0 := by
            by_contra hne
            have := (hR_par (2 * m + 1) hne).1
            omega
          simp only [hodd, Complex.ofReal_zero, zero_mul, add_zero]
          have h2m : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
          rw [h2m, Finset.sum_range_succ (n := m + 1)]
      simpa using hsum_even d
    rw [hReval]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hw_split : w ^ d = w ^ (d - k) * w ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkd]
    have hterm : (w ^ d)⁻¹ * (↑(R.coeff (2 * k) / (4 : ℝ) ^ k) * w ^ (d - k) * (w + 1) ^ (2 * k)) =
        (R.coeff (2 * k) : ℂ) * (((w + 1) ^ 2 / (4 * w)) ^ k) := by
      rw [hw_split, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, div_pow,
        mul_pow, ← pow_mul]
      have hnz1 : w ^ (d - k) ≠ 0 := pow_ne_zero _ hw_ne
      have hnz2 : w ^ k ≠ 0 := pow_ne_zero _ hw_ne
      have hnz4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hnz1, hnz2, hnz4]
    rw [hterm, hcos_sq, ← pow_mul]
  -- Case 1: Hc = 0 → R(x) = 0 on [-1, 1] → A = 0, B = 0
  by_cases hHc0 : Hc = 0
  · refine ⟨0, 0, fun _ h ↦ absurd (by simp) h, fun _ h ↦ absurd (by simp) h, fun x hx ↦ ?_⟩
    have h0 := hHc_unit (Real.arccos x)
    rw [hHc0, Polynomial.eval_zero, mul_zero, Real.cos_arccos hx.1 hx.2] at h0
    have hRx : R.eval x = 0 := by exact_mod_cast h0.symm
    simp only [R, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow] at hRx
    simp [hRx]
  -- Case 2: Hc ≠ 0. Factor out X ^ m₀ where m₀ = Hc.rootMultiplicity 0.
  · set m₀ := Hc.rootMultiplicity 0
    rcases Polynomial.pow_rootMultiplicity_dvd Hc 0 with ⟨Htilde, hHtilde_eq⟩
    simp only [map_zero, sub_zero] at hHtilde_eq
    change Hc = X ^ m₀ * Htilde at hHtilde_eq
    have hHt_ne : Htilde ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hHtilde_eq; exact hHc0 hHtilde_eq
    have hHt_zero : Htilde.eval 0 ≠ 0 := by
      intro h0
      have hdvd : X ∣ Htilde := by simpa using Polynomial.dvd_iff_isRoot.mpr h0
      rcases hdvd with ⟨K, rfl⟩
      have hdvd' : (X - Polynomial.C (0 : ℂ)) ^ (m₀ + 1) ∣ Hc := by
        refine ⟨K, ?_⟩
        simp only [map_zero, sub_zero]
        rw [hHtilde_eq, pow_succ]; ring
      have hle := (Polynomial.le_rootMultiplicity_iff hHc0).mpr hdvd'
      omega
    -- Show m₀ ≤ d and Htilde.natDegree = 2 * (d - m₀) using palindromicity!
    have hm0_deg : m₀ + Htilde.natDegree = Hc.natDegree := by
      rw [hHtilde_eq, Polynomial.natDegree_mul (pow_ne_zero m₀ Polynomial.X_ne_zero) hHt_ne,
        Polynomial.natDegree_X_pow]
    -- Reciprocal polynomial `Hc_rev = ∑ k ≤ 2d, C (Hc.coeff k) * X^(2d - k)` equals `Hc`!
    have hHc_rev : Hc = ∑ k ∈ Finset.range (2 * d + 1),
        Polynomial.C (Hc.coeff k) * X ^ (2 * d - k) := by
      rw [← sub_eq_zero]
      refine poly_eq_zero_of_eval_Icc _ fun x hx ↦ ?_
      have hnz : ∀ y : ℝ, y ∈ Set.Icc (1 / 2 : ℝ) 1 →
          (Hc - ∑ k ∈ Finset.range (2 * d + 1),
            Polynomial.C (Hc.coeff k) * X ^ (2 * d - k)).eval (y : ℂ) = 0 := by
        intro y hy
        have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.1])
        simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← hHc_pal (y : ℂ) hy0,
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hHc_deg), Finset.mul_sum]
        rw [sub_eq_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkle : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [inv_pow]
        have hpow : (y : ℂ) ^ (2 * d) * ((y : ℂ) ^ k)⁻¹ = (y : ℂ) ^ (2 * d - k) := by
          rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k hy0), ← pow_add, Nat.sub_add_cancel hkle]
        calc
          (y : ℂ) ^ (2 * d) * (Hc.coeff k * ((y : ℂ) ^ k)⁻¹)
              = Hc.coeff k * ((y : ℂ) ^ (2 * d) * ((y : ℂ) ^ k)⁻¹) := by ring
          _ = Hc.coeff k * (y : ℂ) ^ (2 * d - k) := by rw [hpow]
      have hpoly0 : Hc - ∑ k ∈ Finset.range (2 * d + 1),
          Polynomial.C (Hc.coeff k) * X ^ (2 * d - k) = 0 := by
        by_contra hne
        have hinf : ((fun y : ℝ ↦ (y : ℂ)) '' Set.Icc (1 / 2 : ℝ) 1).Infinite :=
          (Set.Icc_infinite (by norm_num : (1 / 2 : ℝ) < 1)).image Complex.ofReal_injective.injOn
        have hsub : ((fun y : ℝ ↦ (y : ℂ)) '' Set.Icc (1 / 2 : ℝ) 1) ⊆
            ((Hc - ∑ k ∈ Finset.range (2 * d + 1),
              Polynomial.C (Hc.coeff k) * X ^ (2 * d - k)).roots.toFinset : Set ℂ) := by
          rintro _ ⟨y, hy, rfl⟩
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
            Polynomial.IsRoot]
          exact hnz y hy
        exact hinf (((Hc - ∑ k ∈ Finset.range (2 * d + 1),
          Polynomial.C (Hc.coeff k) * X ^ (2 * d - k)).roots.toFinset.finite_toSet).subset hsub)
      rw [hpoly0, Polynomial.eval_zero]
    have hcoeff_symm : ∀ k ≤ 2 * d, Hc.coeff (2 * d - k) = Hc.coeff k := by
      intro k hk
      conv_lhs => rw [hHc_rev]
      rw [finset_sum_coeff, Finset.sum_eq_single k]
      · simp
      · intro j hj hne
        have hjle : j ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Polynomial.coeff_C_mul_X_pow]
        have : 2 * d - k ≠ 2 * d - j := by omega
        simp [this]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
    -- Therefore `Hc.coeff (2 * d - Hc.natDegree) = Hc.leadingCoeff ≠ 0`, and for `j < 2*d -
    -- natDegree` it's 0!
    have hm0_eq : m₀ = 2 * d - Hc.natDegree := by
      have hnz : Hc.coeff (2 * d - Hc.natDegree) ≠ 0 := by
        rw [hcoeff_symm Hc.natDegree hHc_deg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hHc0
      have hle1 : m₀ ≤ 2 * d - Hc.natDegree := by
        by_contra hgt
        push Not at hgt
        have hzero : (X ^ m₀ * Htilde).coeff (2 * d - Hc.natDegree) = 0 := by
          rw [Polynomial.coeff_X_pow_mul']
          simp [not_le.mpr hgt]
        exact hnz (hHtilde_eq ▸ hzero)
      have hge1 : 2 * d - Hc.natDegree ≤ m₀ := by
        by_contra hlt
        push Not at hlt
        have hm0_lt : m₀ < 2 * d - Hc.natDegree := hlt
        have h0 : Hc.coeff m₀ ≠ 0 := by
          rw [hHtilde_eq, Polynomial.coeff_X_pow_mul']
          simp only [le_refl, ↓reduceIte, Nat.sub_self,
            Polynomial.coeff_zero_eq_eval_zero]
          exact hHt_zero
        have hsym := hcoeff_symm (2 * d - m₀) (by omega)
        have hsub : 2 * d - (2 * d - m₀) = m₀ := by omega
        rw [hsub] at hsym
        rw [hsym] at h0
        exact h0 (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
      omega
    have hm0_le_d : m₀ ≤ d := by omega
    set d' := d - m₀
    have hHt_deg : Htilde.natDegree = 2 * d' := by omega
    have hHt_real : Htilde.map (starRingEnd ℂ) = Htilde := by
      have h1 := congr_arg (Polynomial.map (starRingEnd ℂ)) hHtilde_eq
      rw [hHc_real, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at h1
      have h2 : X ^ m₀ * Htilde = X ^ m₀ * Htilde.map (starRingEnd ℂ) := hHtilde_eq.symm.trans h1
      exact (mul_left_cancel₀ (pow_ne_zero m₀ Polynomial.X_ne_zero) h2).symm
    have hHt_pal : ∀ z : ℂ, z ≠ 0 → z ^ (2 * d') * Htilde.eval z⁻¹ = Htilde.eval z := by
      intro z hz
      have h1 := hHc_pal z hz
      rw [hHtilde_eq] at h1
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1
      have hpow : z ^ (2 * d) * (z⁻¹) ^ m₀ = z ^ m₀ * z ^ (2 * d') := by
        rw [inv_pow]
        have hsplit : z ^ (2 * d) = z ^ m₀ * z ^ (2 * d') * z ^ m₀ := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hsplit]
        field_simp [pow_ne_zero m₀ hz]
      have h2 : z ^ m₀ * (z ^ (2 * d') * Htilde.eval z⁻¹) = z ^ m₀ * Htilde.eval z := by
        calc
          z ^ m₀ * (z ^ (2 * d') * Htilde.eval z⁻¹)
              = (z ^ m₀ * z ^ (2 * d')) * Htilde.eval z⁻¹ := by ring
          _ = (z ^ (2 * d) * (z⁻¹) ^ m₀) * Htilde.eval z⁻¹ := by rw [← hpow]
          _ = z ^ (2 * d) * ((z⁻¹) ^ m₀ * Htilde.eval z⁻¹) := by ring
          _ = z ^ m₀ * Htilde.eval z := h1
      exact mul_left_cancel₀ (pow_ne_zero m₀ hz) h2
    have hHt_unit : ∀ θ : ℝ,
        Complex.exp (-(2 * (d' : ℂ)) * Complex.I * (θ : ℂ)) *
          Htilde.eval (Complex.exp (2 * Complex.I * (θ : ℂ))) =
          ((R.eval (Real.cos θ) : ℝ) : ℂ) := by
      intro θ
      have h1 := hHc_unit θ
      rw [hHtilde_eq] at h1
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1
      rw [← h1]
      rw [← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 2
      have hd_eq : (d : ℂ) = (d' : ℂ) + (m₀ : ℂ) := by
        have : d = d' + m₀ := by omega
        exact_mod_cast this
      rw [hd_eq]; ring
    have hHt_nonneg : ∀ θ : ℝ, ∃ y : ℝ, 0 ≤ y ∧
        Complex.exp (-(2 * (d' : ℂ)) * Complex.I * (θ : ℂ)) *
          Htilde.eval (Complex.exp (2 * Complex.I * (θ : ℂ))) = (y : ℂ) := by
      intro θ
      refine ⟨R.eval (Real.cos θ), hR_nonneg (Real.cos θ)
        ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩, hHt_unit θ⟩
    -- Build the half-multiset `S_half` of roots of `Htilde`
    let S_half : Multiset ℂ :=
      ∑ r ∈ Htilde.roots.toFinset,
        if ‖r‖ < 1 then Multiset.replicate (Htilde.roots.count r) r
        else if ‖r‖ = 1 then Multiset.replicate (Htilde.roots.count r / 2) r
        else 0
    have hcount_Shalf : ∀ a : ℂ, S_half.count a =
        if ‖a‖ < 1 then Htilde.roots.count a
        else if ‖a‖ = 1 then Htilde.roots.count a / 2
        else 0 := by
      intro a
      simp only [S_half, Multiset.count_sum']
      by_cases ha : a ∈ Htilde.roots.toFinset
      · rw [Finset.sum_eq_single a]
        · split_ifs <;> simp
        · intro r _ hne
          split_ifs
          · simp [Multiset.count_replicate, hne]
          · simp [Multiset.count_replicate, hne]
          · simp
        · intro h; exact absurd ha h
      · have h0 : Htilde.roots.count a = 0 :=
          Multiset.count_eq_zero.mpr (by simpa using ha)
        rw [h0]
        trans (0 : ℕ)
        · refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hne : r ≠ a := fun h ↦ ha (h ▸ hr)
          split_ifs
          · simp [Multiset.count_replicate, hne]
          · simp [Multiset.count_replicate, hne]
          · simp
        · split_ifs <;> simp
    have hzero_not_root : ∀ r ∈ Htilde.roots, r ≠ 0 := by
      intro r hr h0
      subst h0
      exact hHt_zero ((Polynomial.mem_roots hHt_ne).mp hr)
    have hShalf_nz : ∀ r ∈ S_half, r ≠ 0 := by
      intro r hr
      have hpos : 0 < S_half.count r := Multiset.count_pos.mpr hr
      rw [hcount_Shalf] at hpos
      have hrt : 0 < Htilde.roots.count r := by
        split_ifs at hpos <;> omega
      exact hzero_not_root r (Multiset.count_pos.mp hrt)
    -- `S_half` is closed under conjugation `star`
    have hShalf_conj : S_half.map star = S_half := by
      ext a
      have hinj : Function.Injective (star : ℂ → ℂ) := star_injective
      have hcount_map : (S_half.map star).count a = S_half.count (star a) := by
        have := Multiset.count_map_eq_count' star S_half hinj (star a)
        simpa using this
      rw [hcount_map, hcount_Shalf, hcount_Shalf, norm_star, Polynomial.count_roots,
        Polynomial.count_roots, rootMultiplicity_conj_of_real hHt_ne hHt_real]
    -- `S_half + S_half.map (fun r ↦ (star r)⁻¹) = Htilde.roots`
    have hShalf_pair : S_half + S_half.map (fun r ↦ (star r)⁻¹) = Htilde.roots := by
      ext a
      rw [Multiset.count_add]
      have hcount_inv : (S_half.map (fun r ↦ (star r)⁻¹)).count a =
          if a = 0 then 0 else S_half.count (star a)⁻¹ := by
        by_cases ha0 : a = 0
        · subst ha0
          simp only [↓reduceIte, Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨r, hr, hreq⟩
          have hr0 := hShalf_nz r hr
          exact (inv_ne_zero (star_ne_zero.mpr hr0)) hreq
        · simp only [ha0, ↓reduceIte]
          have hinj : Function.Injective (fun r : ℂ ↦ (star r)⁻¹) := fun x y hxy ↦ by
            exact star_injective (inv_injective hxy)
          have h1 := Multiset.count_map_eq_count' (fun r : ℂ ↦ (star r)⁻¹) S_half hinj (star a)⁻¹
          have hinv : (star (star a)⁻¹)⁻¹ = a := by simp
          simpa [hinv] using h1
      rw [hcount_inv, hcount_Shalf]
      by_cases ha0 : a = 0
      · subst ha0
        have h0 : Htilde.roots.count 0 = 0 :=
          Multiset.count_eq_zero.mpr fun h ↦ hzero_not_root 0 h rfl
        simp [h0]
      · simp only [ha0, ↓reduceIte, hcount_Shalf, norm_inv, norm_star]
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        have hrc_eq : Htilde.roots.count (star a)⁻¹ = Htilde.roots.count a := by
          rw [Polynomial.count_roots, Polynomial.count_roots,
            rootMultiplicity_inv_of_palindromic hHt_ne d' hHt_deg hHt_pal (star_ne_zero.mpr ha0),
            rootMultiplicity_conj_of_real hHt_ne hHt_real]
        rw [hrc_eq]
        rcases lt_trichotomy ‖a‖ 1 with hlt | heq | hgt
        · have hinv_gt : ¬ ‖a‖⁻¹ < 1 := not_lt.mpr ((one_le_inv₀ ha_pos).mpr hlt.le)
          have hinv_ne : ‖a‖⁻¹ ≠ 1 := ne_of_gt ((one_lt_inv₀ ha_pos).mpr hlt)
          simp [hlt, hinv_gt, hinv_ne]
        · have heven : Even (Htilde.roots.count a) := by
            rw [Polynomial.count_roots]
            exact even_rootMultiplicity_on_unit_circle hHt_ne d' hHt_nonneg heq
          simp only [heq, inv_one, lt_self_iff_false, ↓reduceIte]
          rcases heven with ⟨k, hk⟩
          omega
        · have hinv_lt : ‖a‖⁻¹ < 1 := (inv_lt_one₀ ha_pos).mpr hgt
          have hnot_lt : ¬ ‖a‖ < 1 := not_lt.mpr hgt.le
          have hne1 : ‖a‖ ≠ 1 := ne_of_gt hgt
          simp [hnot_lt, hne1, hinv_lt]
    -- Card of S_half is d'
    have hHt_splits : Multiset.card Htilde.roots = Htilde.natDegree :=
      Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Htilde) |>.symm
    have hShalf_card : Multiset.card S_half = d' := by
      have hcard := congr_arg Multiset.card hShalf_pair
      rw [Multiset.card_add, Multiset.card_map, hHt_splits, hHt_deg] at hcard
      omega
    -- Define monic polynomial `G₀ = ∏ r ∈ S_half, (X - C r)` with REAL coefficients
    let G₀ : ℂ[X] := (S_half.map fun r ↦ X - Polynomial.C r).prod
    have hG₀_real : G₀.map (starRingEnd ℂ) = G₀ := by
      simp only [G₀, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have : (S_half.map fun x ↦ X - Polynomial.C ((starRingEnd ℂ) x)) =
          (S_half.map star).map fun r ↦ X - Polynomial.C r := by
        rw [Multiset.map_map]; rfl
      rw [this, hShalf_conj]
    have hG₀_deg : G₀.natDegree ≤ d' := by
      have hdeg := Polynomial.natDegree_multiset_prod_le (S_half.map fun r ↦ X - Polynomial.C r)
      have hsum : ((S_half.map fun r ↦ X - Polynomial.C r).map Polynomial.natDegree).sum = d' := by
        rw [Multiset.map_map]
        have : (Polynomial.natDegree ∘ fun r : ℂ ↦ X - Polynomial.C r) = fun _ ↦ 1 := by
          ext r; simp
        rw [this, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, hShalf_card]
      exact hdeg.trans_eq hsum
    -- Compute `‖G₀(e^{2iθ})‖² = α * R(cos θ)` for `α = (∏ r ∈ S_half, (-star r)) /
    -- Htilde.leadingCoeff`
    let αc : ℂ := (S_half.map fun r ↦ -star r).prod / Htilde.leadingCoeff
    have hαc_ne : αc ≠ 0 := by
      refine div_ne_zero ?_ (Polynomial.leadingCoeff_ne_zero.mpr hHt_ne)
      intro hprod0
      rw [Multiset.prod_eq_zero_iff] at hprod0
      rcases Multiset.mem_map.mp hprod0 with ⟨r, hr, hr0⟩
      exact neg_ne_zero.mpr (star_ne_zero.mpr (hShalf_nz r hr)) hr0
    have hG₀_norm : ∀ θ : ℝ,
        ((‖G₀.eval (Complex.exp (2 * Complex.I * (θ : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
          αc * ((R.eval (Real.cos θ) : ℝ) : ℂ) := by
      intro θ
      set z : ℂ := Complex.exp (2 * Complex.I * (θ : ℂ))
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hz_star : star z = z⁻¹ := by
        simp only [z, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, map_ofNat, ← Complex.exp_neg]
        congr 1; ring
      have hfactor : ∀ r ∈ S_half,
          (z - r) * star (z - r) = (-star r) * z⁻¹ * ((z - r) * (z - (star r)⁻¹)) := by
        intro r hr
        have hr0 : star r ≠ 0 := star_ne_zero.mpr (hShalf_nz r hr)
        rw [star_sub, hz_star]
        field_simp [hz_ne, hr0]
        ring
      have hG₀_eval : G₀.eval z = (S_half.map fun r ↦ z - r).prod := by
        simp [G₀, Polynomial.eval_multiset_prod, Multiset.map_map]
      have hsq : ((‖G₀.eval z‖ ^ 2 : ℝ) : ℂ) = G₀.eval z * star (G₀.eval z) := by
        rw [Complex.star_def, Complex.mul_conj']; norm_cast
      rw [hsq, hG₀_eval, Complex.star_def, map_multiset_prod (starRingEnd ℂ)]
      have hprod_mul : (S_half.map fun r ↦ z - r).prod *
          ((S_half.map fun r ↦ z - r).map (starRingEnd ℂ)).prod =
          (S_half.map fun r ↦ (z - r) * star (z - r)).prod := by
        rw [Multiset.map_map, ← Multiset.prod_map_mul]
        rfl
      rw [hprod_mul]
      have hmap_eq : (S_half.map fun r ↦ (z - r) * star (z - r)) =
          S_half.map fun r ↦ (-star r) * z⁻¹ * ((z - r) * (z - (star r)⁻¹)) :=
        Multiset.map_congr rfl fun r hr ↦ hfactor r hr
      rw [hmap_eq]
      have hsplit1 : (S_half.map fun r ↦ (-star r) * z⁻¹ * ((z - r) * (z - (star r)⁻¹))).prod =
          (S_half.map fun r ↦ -star r).prod * (z⁻¹) ^ d' *
            ((S_half.map fun r ↦ z - r).prod * (S_half.map fun r ↦ z - (star r)⁻¹).prod) := by
        rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.prod_map_mul]
        have hzpow : (S_half.map fun _ ↦ z⁻¹).prod = (z⁻¹) ^ d' := by
          rw [Multiset.map_const', Multiset.prod_replicate, hShalf_card]
        rw [hzpow]
      rw [hsplit1]
      have hHt_prod : (S_half.map fun r ↦ z - r).prod * (S_half.map fun r ↦ z - (star r)⁻¹).prod =
          Htilde.eval z / Htilde.leadingCoeff := by
        have hfact := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hHt_splits
        have hev := congr_arg (Polynomial.eval z) hfact
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
          Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X] at hev
        rw [← hShalf_pair, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at hev
        have hlc : Htilde.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hHt_ne
        exact eq_div_of_mul_eq hlc (by simpa [Function.comp_def, mul_comm] using hev)
      rw [hHt_prod]
      have hz_inv_d' : (z⁻¹) ^ d' = Complex.exp (-(2 * (d' : ℂ)) * Complex.I * (θ : ℂ)) := by
        rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 1; ring
      rw [hz_inv_d', ← hHt_unit θ]
      simp only [αc]
      ring
    -- Deduce `αc` is a positive real number!
    have hR_pos_ex : ∃ θ₁ : ℝ, 0 < R.eval (Real.cos θ₁) := by
      by_contra hall
      push Not at hall
      have hzero : ∀ θ : ℝ, Htilde.eval (Complex.exp (2 * Complex.I * (θ : ℂ))) = 0 := by
        intro θ
        have hle := hall θ
        have hge := hR_nonneg (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
        have h0 : R.eval (Real.cos θ) = 0 := le_antisymm hle hge
        have hu := hHt_unit θ
        rw [h0, Complex.ofReal_zero] at hu
        exact (mul_eq_zero.mp hu).resolve_left (Complex.exp_ne_zero _)
      -- Infinite roots on unit circle contradict `Htilde ≠ 0`
      have hinf :
          ((fun θ : ℝ ↦ Complex.exp (2 * Complex.I * (θ : ℂ))) '' Set.Ioo (0 : ℝ)
            (π / 2)).Infinite := by
        refine (Set.Ioo_infinite (by positivity : (0 : ℝ) < π / 2)).image ?_
        intro a ha b hb hab
        have harg : 2 * a = 2 * b := by
          have h1 := Complex.exp_eq_exp_iff_exists_int.mp hab
          rcases h1 with ⟨k, hk⟩
          have him : 2 * a = 2 * b + (k : ℝ) * (2 * π) := by
            have h0 := congr_arg Complex.im hk
            simpa [Complex.mul_im, Complex.mul_re] using h0
          have hpi : 0 < π := Real.pi_pos
          have hk0 : k = 0 := by
            by_contra hk_ne
            have h1k : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
            have habs : |2 * a - 2 * b| < π := by
              rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
            have h2pi : |2 * a - 2 * b| = |(k : ℝ)| * (2 * π) := by
              have : 2 * a - 2 * b = (k : ℝ) * (2 * π) := by linarith
              rw [this, abs_mul, abs_of_pos (mul_pos two_pos hpi)]
            nlinarith
          subst hk0
          simp only [Int.cast_zero, zero_mul, add_zero] at him
          linarith
        linarith
      have hsub :
          ((fun θ : ℝ ↦ Complex.exp (2 * Complex.I * (θ : ℂ))) '' Set.Ioo (0 : ℝ) (π / 2)) ⊆
          (Htilde.roots.toFinset : Set ℂ) := by
        rintro _ ⟨θ, _, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hHt_ne,
          Polynomial.IsRoot]
        exact hzero θ
      exact hinf ((Htilde.roots.toFinset.finite_toSet).subset hsub)
    rcases hR_pos_ex with ⟨θ₁, hRθ₁⟩
    have hα_real : αc = ((αc.re : ℝ) : ℂ) := by
      have h1 := hG₀_norm θ₁
      have him := congr_arg Complex.im h1
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
      have him0 : αc.im = 0 := (mul_eq_zero.mp him.symm).resolve_right hRθ₁.ne'
      exact Complex.ext rfl (by simp [him0])
    have hα_pos : 0 < αc.re := by
      have h1 := hG₀_norm θ₁
      rw [hα_real] at h1
      have hre : ‖G₀.eval (Complex.exp (2 * Complex.I * (θ₁ : ℂ)))‖ ^ 2 =
          αc.re * R.eval (Real.cos θ₁) := by
        exact_mod_cast h1
      have hne : αc.re ≠ 0 := by
        intro h0; apply hαc_ne; rw [hα_real, h0]; simp
      have hnn : 0 ≤ αc.re := by
        by_contra hlt
        push Not at hlt
        have : αc.re * R.eval (Real.cos θ₁) < 0 := mul_neg_of_neg_of_pos hlt hRθ₁
        nlinarith [sq_nonneg ‖G₀.eval (Complex.exp (2 * Complex.I * (θ₁ : ℂ)))‖]
      exact lt_of_le_of_ne hnn hne.symm
    -- Real coefficients `g k := (G₀.coeff k).re / √(αc.re)`
    let g : ℕ → ℝ := fun k ↦ (G₀.coeff k).re / Real.sqrt αc.re
    have hG₀_coeff_real : ∀ k, G₀.coeff k = ((G₀.coeff k).re : ℂ) := by
      intro k
      have hk := congr_arg (fun F : ℂ[X] ↦ F.coeff k) hG₀_real
      rw [Polynomial.coeff_map] at hk
      exact Complex.ext rfl (by
        have him := congr_arg Complex.im hk
        simp only [Complex.conj_im] at him
        simp only [Complex.ofReal_im]
        linarith)
    -- Construct `A` and `B` from `∑ k ∈ range (d' + 1), g k * exp(i * (2k + m₀ - d') * θ)`!
    let nk : ℕ → ℤ := fun k ↦ (2 * k + m₀ : ℤ) - (d' : ℤ)
    let A : ℝ[X] := ∑ k ∈ Finset.range (d' + 1),
      Polynomial.C (g k) * Polynomial.Chebyshev.T ℝ ((nk k).natAbs : ℤ)
    let B : ℝ[X] := ∑ k ∈ Finset.range (d' + 1),
      if nk k = 0 then 0
      else if 0 < nk k then
        Polynomial.C (g k) * Polynomial.Chebyshev.U ℝ (((nk k).natAbs - 1 : ℕ) : ℤ)
      else
        Polynomial.C (-g k) * Polynomial.Chebyshev.U ℝ (((nk k).natAbs - 1 : ℕ) : ℤ)
    have hnk_bounds : ∀ k ∈ Finset.range (d' + 1),
        (nk k).natAbs ≤ d ∧ (nk k).natAbs % 2 = d % 2 := by
      intro k hk
      have hkd' : k ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine ⟨by dsimp [nk]; omega, by dsimp [nk]; omega⟩
    have hA_par : HasParityDegree d A := by
      refine hasParityDegree_sum _ d _ fun k hk ↦ ?_
      have hb := hnk_bounds k hk
      exact hasParityDegree_smul d (g k)
        (hasParityDegree_of_le_same_mod hb.1 hb.2 (even_parity_T (nk k).natAbs))
    have hB_par : HasStrictParityDegree d B := by
      intro j hj
      rw [finset_sum_coeff] at hj
      obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      have hb := hnk_bounds k hk
      split_ifs at hne with h0 hpos
      · exact absurd rfl hne
      · have hpos_abs : 1 ≤ (nk k).natAbs := by omega
        have hU := hasParityDegree_smul ((nk k).natAbs - 1) (g k)
          (even_parity_U ((nk k).natAbs - 1)) j hne
        exact ⟨by omega, by omega⟩
      · have hpos_abs : 1 ≤ (nk k).natAbs := by omega
        have hU := hasParityDegree_smul ((nk k).natAbs - 1) (-g k)
          (even_parity_U ((nk k).natAbs - 1)) j hne
        exact ⟨by omega, by omega⟩
    refine ⟨A, B, hA_par, hB_par, fun x hx ↦ ?_⟩
    set θ := Real.arccos x
    have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    have hsinθ_sq : Real.sin θ ^ 2 = 1 - x ^ 2 := by
      rw [← hcosθ]; linarith [Real.sin_sq_add_cos_sq θ]
    -- Show `(A.eval (cos θ) : ℂ) + I * (sin θ * B.eval (cos θ)) = exp(I * (m₀ - d') * θ) *
    -- G₀(exp(2Iθ)) / √(αc.re)`
    let W : ℂ := Complex.exp (Complex.I * (((m₀ : ℤ) - (d' : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
      (G₀.eval (Complex.exp (2 * Complex.I * (θ : ℂ))) / (Real.sqrt αc.re : ℂ))
    have hW_eq : ((A.eval (Real.cos θ) : ℝ) : ℂ) +
        Complex.I * ((Real.sin θ * B.eval (Real.cos θ) : ℝ) : ℂ) = W := by
      have hG₀_sum : G₀.eval (Complex.exp (2 * Complex.I * (θ : ℂ))) =
          ∑ k ∈ Finset.range (d' + 1),
            ((G₀.coeff k).re : ℂ) * Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ)) := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hG₀_deg)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hG₀_coeff_real k, ← Complex.exp_nat_mul]
        congr 2; ring
      have hW_sum : W = ∑ k ∈ Finset.range (d' + 1),
          (g k : ℂ) * Complex.exp (Complex.I * ((nk k : ℤ) : ℂ) * (θ : ℂ)) := by
        simp only [W, hG₀_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [g, Complex.ofReal_div]
        have hexp : Complex.exp (Complex.I * (((m₀ : ℤ) - (d' : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * ((nk k : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          simp only [nk]
          push_cast
          ring
        calc
          Complex.exp (Complex.I * (((m₀ : ℤ) - (d' : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
              (((G₀.coeff k).re : ℂ) * Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ)) /
                (Real.sqrt αc.re : ℂ))
              = ((G₀.coeff k).re : ℂ) / (Real.sqrt αc.re : ℂ) *
                (Complex.exp (Complex.I * (((m₀ : ℤ) - (d' : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
                  Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ))) := by ring
          _ = ((G₀.coeff k).re : ℂ) / (Real.sqrt αc.re : ℂ) *
                Complex.exp (Complex.I * ((nk k : ℤ) : ℂ) * (θ : ℂ)) := by rw [hexp]
      rw [hW_sum]
      simp only [A, B, Polynomial.eval_finsetSum, Finset.mul_sum, Complex.ofReal_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hT : (Polynomial.Chebyshev.T ℝ ((nk k).natAbs : ℤ)).eval (Real.cos θ) =
          Real.cos (((nk k : ℤ) : ℝ) * θ) := by
        rw [Polynomial.Chebyshev.T_real_cos]
        rcases le_or_gt 0 (nk k) with hge | hlt
        · have habs : ((nk k).natAbs : ℤ) = nk k := Int.natAbs_of_nonneg hge
          rw [habs]
        · have habs : ((nk k).natAbs : ℤ) = -(nk k) := Int.ofNat_natAbs_of_nonpos hlt.le
          rw [habs]; push_cast; rw [neg_mul, Real.cos_neg]
      have hU_term : Real.sin θ * (if nk k = 0 then (0 : ℝ[X])
          else if 0 < nk k then
            Polynomial.C (g k) * Polynomial.Chebyshev.U ℝ (((nk k).natAbs - 1 : ℕ) : ℤ)
          else
            Polynomial.C (-g k) * Polynomial.Chebyshev.U ℝ (((nk k).natAbs - 1 : ℕ) : ℤ)).eval
            (Real.cos θ) = g k * Real.sin (((nk k : ℤ) : ℝ) * θ) := by
        split_ifs with h0 hpos
        · simp [h0]
        · simp only [Polynomial.eval_mul, Polynomial.eval_C]
          have h1 : ((((nk k).natAbs - 1 : ℕ) : ℤ) : ℝ) + 1 = ((nk k : ℤ) : ℝ) := by
            exact_mod_cast (by omega : (((nk k).natAbs - 1 : ℕ) : ℤ) + 1 = nk k)
          have hU := Polynomial.Chebyshev.U_real_cos (n := (((nk k).natAbs - 1 : ℕ) : ℤ)) (θ := θ)
          rw [h1] at hU
          calc
            Real.sin θ * (g k * (Polynomial.Chebyshev.U ℝ (((nk k).natAbs - 1 : ℕ) : ℤ)).eval
                (Real.cos θ))
                = g k * ((Polynomial.Chebyshev.U ℝ (((nk k).natAbs - 1 : ℕ) : ℤ)).eval
                    (Real.cos θ) * Real.sin θ) := by ring
            _ = g k * Real.sin (((nk k : ℤ) : ℝ) * θ) := by rw [hU]
        · simp only [Polynomial.eval_mul, Polynomial.eval_C]
          have hneg : nk k < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
          have h1 : ((((nk k).natAbs - 1 : ℕ) : ℤ) : ℝ) + 1 = ((-(nk k) : ℤ) : ℝ) := by
            exact_mod_cast (by omega : (((nk k).natAbs - 1 : ℕ) : ℤ) + 1 = -(nk k))
          have hU := Polynomial.Chebyshev.U_real_cos (n := (((nk k).natAbs - 1 : ℕ) : ℤ)) (θ := θ)
          rw [h1] at hU
          calc
            Real.sin θ * (-g k * (Polynomial.Chebyshev.U ℝ (((nk k).natAbs - 1 : ℕ) : ℤ)).eval
                (Real.cos θ))
                = -g k * ((Polynomial.Chebyshev.U ℝ (((nk k).natAbs - 1 : ℕ) : ℤ)).eval
                    (Real.cos θ) * Real.sin θ) := by ring
            _ = -g k * Real.sin (((-(nk k) : ℤ) : ℝ) * θ) := by rw [hU]
            _ = g k * Real.sin (((nk k : ℤ) : ℝ) * θ) := by
                push_cast; rw [neg_mul ((nk k : ℤ) : ℝ) θ, Real.sin_neg]; ring
      rw [Polynomial.eval_mul, Polynomial.eval_C, hT, hU_term]
      have heuler : Complex.exp (Complex.I * ((nk k : ℤ) : ℂ) * (θ : ℂ)) =
          (Real.cos (((nk k : ℤ) : ℝ) * θ) : ℂ) +
            Complex.I * (Real.sin (((nk k : ℤ) : ℝ) * θ) : ℂ) := by
        have harg : Complex.I * ((nk k : ℤ) : ℂ) * (θ : ℂ) =
            ((((nk k : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp only [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]
      rw [heuler]
      push_cast
      ring
    -- Take squared norms of both sides of `hW_eq`!
    have hnorm_W : ‖W‖ ^ 2 = R.eval (Real.cos θ) := by
      have hexp_norm : ‖Complex.exp (Complex.I * (((m₀ : ℤ) - (d' : ℤ) : ℤ) : ℂ) * (θ : ℂ))‖ =
        1 := by
        have harg : Complex.I * (((m₀ : ℤ) - (d' : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
            ((((((m₀ : ℤ) - (d' : ℤ) : ℤ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg]
        exact Complex.norm_exp_ofReal_mul_I _
      have hGnorm : ‖G₀.eval (Complex.exp (2 * Complex.I * (θ : ℂ)))‖ ^ 2 =
          αc.re * R.eval (Real.cos θ) := by
        have h1 := hG₀_norm θ
        rw [hα_real] at h1
        exact_mod_cast h1
      simp only [W, norm_mul, hexp_norm, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hα_pos.le, hGnorm]
      exact mul_div_cancel_left₀ _ hα_pos.ne'
    have hnorm_lhs : ‖((A.eval (Real.cos θ) : ℝ) : ℂ) +
        Complex.I * ((Real.sin θ * B.eval (Real.cos θ) : ℝ) : ℂ)‖ ^ 2 =
        (A.eval x) ^ 2 + (1 - x ^ 2) * (B.eval x) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul, hcosθ]
      calc
        A.eval x * A.eval x + Real.sin θ * B.eval x * (Real.sin θ * B.eval x)
            = (A.eval x) ^ 2 + (Real.sin θ ^ 2) * (B.eval x) ^ 2 := by ring
        _ = (A.eval x) ^ 2 + (1 - x ^ 2) * (B.eval x) ^ 2 := by rw [hsinθ_sq]
    rw [← hnorm_lhs, hW_eq, hnorm_W, hcosθ]
    simp [R]


end Papers.arxiv_2503_18696
