module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2510_25948.QultrasphericalScalar

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Root Vanishing, Discrete Weights, Norms, and Chebyshev Specialization

Root-of-unity vanishing, discrete orthogonality weights, squared norms, and the $\beta = 1$
discrete Chebyshev specialization for Section 5 (*Discrete Chebyshev type polynomials*,
`MVOP_algebrav4.tex`, `lines 870–918`) of Labriet–Morey–Vinet, *Algebraic interpretation of
discrete families of matrix valued orthogonal polynomials* (`arXiv:2510.25948v2`).

## Main declarations
- Root vanishing at $x_j = 2\cos(\omega(j+\beta))$: `qUltrasphericalPoly_eval_root` for
  $j \le d \le N - 1$.
- Discrete weight and squared norm: `soq3Weight`, `soq3Weight_pos`, `soq3Weight_ratio`,
  `soq3Norm`, `soq3Norm_pos`.
- Discrete Chebyshev specialization ($\beta = 1$, $d = N - 2$): `soq3Beta_chebyshev`,
  `soq3Rho_chebyshev`, `soq3Rho_chebyshev_counterexample`, `soq3Weight_chebyshev`,
  `qUltrasphericalPoly_chebyshev_eq_U`, `qUltrasphericalPoly_chebyshev_eval`, and
  `soq3Norm_chebyshev`.

## Source correspondence
- `lines 898–906`: `qUltrasphericalPoly_eval_root`,
  `soq3Weight`, `soq3Norm`.
- `lines 909–917`: `soq3Beta_chebyshev`, `soq3Rho_chebyshev` (repaired), `soq3Weight_chebyshev`,
  `qUltrasphericalPoly_chebyshev_eval`, `soq3Norm_chebyshev`.

## Formalization Notes
- `line 910`: at `β = 1`, `ρ_k` (printed as `\rho_{k+1}^+`) specializes to `1 / (2 sin(π/N))`
  (`soq3Rho_chebyshev`) rather than `1 / 2`, refuted at `N = 3, d = 1, k = 1` by
  `soq3Rho_chebyshev_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Complex Real Polynomial
open scoped Topology

/-! ### 1. Root Vanishing at Interpolation Nodes -/
section RootVanishing

private lemma one_sub_exp_two_mul_I_ne_zero {t : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi) :
    1 - Complex.exp (2 * I * (t : ℂ)) ≠ 0 := by
  intro h
  have hexp : Complex.exp (((2 * t : ℝ) : ℂ) * I) = 1 := by
    rw [show ((2 * t : ℝ) : ℂ) * I = 2 * I * (t : ℂ) by push_cast; ring]
    exact (sub_eq_zero.mp h).symm
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hexp
  have him : Real.sin (2 * t) = 0 := by
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, Complex.one_im] using
      congrArg Complex.im hexp
  have hre : Real.cos (2 * t) = 1 := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.one_re] using
      congrArg Complex.re hexp
  rw [Real.sin_two_mul, mul_assoc] at him
  rcases mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_left two_ne_zero) with hs | hc
  · exact (Real.sin_pos_of_pos_of_lt_pi ht0 htπ).ne' hs
  · rw [Real.cos_two_mul, hc] at hre; norm_num at hre

private lemma coeff_comp_C_mul_X (P : Polynomial ℂ) (q : ℂ) (n : ℕ) :
    (P.comp (Polynomial.C q * Polynomial.X)).coeff n = q ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' generalizing n with
  | add P Q ihP ihQ => simp [Polynomial.add_comp, ihP, ihQ, mul_add]
  | monomial k a =>
    simp only [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases h : n = k
    · subst h; simp only [↓reduceIte, mul_one, mul_comm a]
    · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]

private lemma qUSum_top_eq_zero_of_roots {d j : ℕ} (hj : j ≤ d) {q γ u v : ℂ}
    (huv : u * v = 1) (hqu : q ^ j * γ * v = u) (hqv : q ^ (d - j) * γ * u = v)
    (hq_ne : ∀ s ∈ Finset.Icc 1 (d + 1), 1 - q ^ s ≠ 0) :
    qUSum q γ u v (d + 1) = 0 := by
  let A : Polynomial ℂ := ∏ m ∈ Finset.range j, (1 - Polynomial.C (q ^ m * γ * v) * Polynomial.X)
  let B : Polynomial ℂ :=
    ∏ m ∈ Finset.range (d - j), (1 - Polynomial.C (q ^ m * γ * u) * Polynomial.X)
  let Q : Polynomial ℂ := A * B
  have hshift (c : ℂ) (k : ℕ) :
      (1 - Polynomial.C (q ^ k * c) * Polynomial.X) *
        (∏ m ∈ Finset.range k, (1 - Polynomial.C (q ^ m * c) * Polynomial.X)) =
      (1 - Polynomial.C c * Polynomial.X) *
        (∏ m ∈ Finset.range k,
          (1 - Polynomial.C (q ^ m * c) * (Polynomial.C q * Polynomial.X))) := by
    rw [mul_comm (1 - Polynomial.C (q ^ k * c) * Polynomial.X), ← Finset.prod_range_succ]
    have hprod : ∏ m ∈ Finset.range k,
        (1 - Polynomial.C (q ^ m * c) * (Polynomial.C q * Polynomial.X)) =
        ∏ m ∈ Finset.range k, (1 - Polynomial.C (q ^ (m + 1) * c) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, ← map_mul, pow_succ]; ring_nf
    rw [hprod, show 1 - Polynomial.C c * Polynomial.X =
      1 - Polynomial.C (q ^ 0 * c) * Polynomial.X by simp,
      Finset.prod_range_succ' (fun m ↦ 1 - Polynomial.C (q ^ m * c) * Polynomial.X) k, mul_comm]
  have hcomp (c : ℂ) (k : ℕ) :
      (∏ m ∈ Finset.range k, (1 - Polynomial.C (q ^ m * c) * (Polynomial.C q * Polynomial.X))) =
        (∏ m ∈ Finset.range k, (1 - Polynomial.C (q ^ m * c) * Polynomial.X)).comp
          (Polynomial.C q * Polynomial.X) := by
    simp [Polynomial.prod_comp]
  have hA := hshift (γ * v) j
  rw [hcomp (γ * v) j, show q ^ j * (γ * v) = q ^ j * γ * v by ring, hqu] at hA
  have hB := hshift (γ * u) (d - j)
  rw [hcomp (γ * u) (d - j), show q ^ (d - j) * (γ * u) = q ^ (d - j) * γ * u by ring, hqv] at hB
  have hA' : (1 - Polynomial.C u * Polynomial.X) * A =
      (1 - Polynomial.C (γ * v) * Polynomial.X) * A.comp (Polynomial.C q * Polynomial.X) := by
    simpa [A, mul_assoc] using hA
  have hB' : (1 - Polynomial.C v * Polynomial.X) * B =
      (1 - Polynomial.C (γ * u) * Polynomial.X) * B.comp (Polynomial.C q * Polynomial.X) := by
    simpa [B, mul_assoc] using hB
  have hQeq : (1 - Polynomial.C (u + v) * Polynomial.X + Polynomial.X ^ 2) * Q =
      (1 - Polynomial.C (γ * (u + v)) * Polynomial.X + Polynomial.C (γ ^ 2) * Polynomial.X ^ 2) *
        Q.comp (Polynomial.C q * Polynomial.X) := by
    have h1 : (1 - Polynomial.C (u + v) * Polynomial.X + Polynomial.X ^ 2) =
        (1 - Polynomial.C u * Polynomial.X) * (1 - Polynomial.C v * Polynomial.X) := by
      simp only [map_add]; ring_nf; rw [← Polynomial.C.map_mul, huv, map_one]; ring
    have h2 : (1 - Polynomial.C (γ * (u + v)) * Polynomial.X +
        Polynomial.C (γ ^ 2) * Polynomial.X ^ 2) =
        (1 - Polynomial.C (γ * v) * Polynomial.X) * (1 - Polynomial.C (γ * u) * Polynomial.X) := by
      rw [show γ ^ 2 = (γ * v) * (γ * u) by calc γ ^ 2 = γ ^ 2 * (u * v) := by rw [huv, mul_one]
        _ = (γ * v) * (γ * u) := by ring]
      simp only [map_add, map_mul]; ring
    rw [h1, h2, Polynomial.mul_comp]
    calc ((1 - Polynomial.C u * Polynomial.X) * (1 - Polynomial.C v * Polynomial.X)) * (A * B)
        = ((1 - Polynomial.C u * Polynomial.X) * A) *
            ((1 - Polynomial.C v * Polynomial.X) * B) := by ring
      _ = ((1 - Polynomial.C (γ * v) * Polynomial.X) * A.comp (Polynomial.C q * Polynomial.X)) *
            ((1 - Polynomial.C (γ * u) * Polynomial.X) *
              B.comp (Polynomial.C q * Polynomial.X)) := by rw [hA', hB']
      _ = _ := by ring
  have hQ0 : Q.coeff 0 = 1 := by
    have hA0 : A.coeff 0 = 1 := by
      simp [A, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    have hB0 : B.coeff 0 = 1 := by
      simp [B, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp [Q, Polynomial.coeff_mul, hA0, hB0]
  have hQ_eq : ∀ n ≤ d + 1, Q.coeff n = qUSum q γ u v n := by
    intro n; induction n using Nat.twoStepInduction with
    | zero => intro _; rw [hQ0, qUSum_zero]
    | one =>
      intro hn1
      have hc := congrArg (fun P : Polynomial ℂ ↦ P.coeff 1) hQeq
      rw [show (1 : ℕ) = 0 + 1 from rfl] at hc
      simp only [add_mul, sub_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul',
        show ¬ (2 ≤ 0 + 1) by omega, ↓reduceIte, mul_zero, add_zero,
        coeff_comp_C_mul_X, pow_zero, hQ0] at hc
      have hne1 : 1 - q ≠ 0 := by
        simpa using hq_ne 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      rw [qUSum_one]; apply mul_left_cancel₀ hne1
      calc (1 - q) * Q.coeff 1 = (1 - γ) * (u + v) := by linear_combination hc
        _ = (1 - q) * ((1 - γ) / (1 - q) * (u + v)) := by field_simp [hne1]
    | more k ih0 ih1 =>
      intro hk2
      have hc := congrArg (fun P : Polynomial ℂ ↦ P.coeff (k + 2)) hQeq
      simp only [add_mul, sub_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul,
        coeff_comp_C_mul_X] at hc
      have hrec := qUSum_recurrence (γ := γ) huv k (fun s hs ↦ hq_ne s (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans hk2⟩))
      rw [← ih0 (by omega), ← ih1 (by omega)] at hrec
      apply mul_left_cancel₀ (hq_ne (k + 2) (Finset.mem_Icc.mpr ⟨by omega, hk2⟩))
      linear_combination hc - hrec
  have hdegQ : Q.natDegree ≤ d := by
    have hlin (c : ℂ) : (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simp)))
    have hprod_deg (k : ℕ) (c₁ c₂ : ℂ) :
        (∏ m ∈ Finset.range k, (1 - Polynomial.C (q ^ m * c₁ * c₂) * Polynomial.X)).natDegree ≤
          k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ]
        exact Polynomial.natDegree_mul_le.trans (add_le_add ih (hlin _))
    calc Q.natDegree ≤ A.natDegree + B.natDegree := Polynomial.natDegree_mul_le
      _ ≤ j + (d - j) := add_le_add (hprod_deg j γ v) (hprod_deg (d - j) γ u)
      _ = d := Nat.add_sub_of_le hj
  rw [← hQ_eq (d + 1) le_rfl]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegQ (Nat.lt_succ_self d))

private lemma qUltraspherical_eval_root_lt {N d j : ℕ} (hN : 2 ≤ N) (hdN : d < N - 1)
    (hj : j ≤ d) : (qUltrasphericalPoly N d (d + 1)).eval (soq3Point N d j) = 0 := by
  let ω := soq3Omega N; let β := soq3Beta N d
  let q := Complex.exp (2 * I * (ω : ℂ)); let γ := Complex.exp (2 * I * (ω : ℂ) * (β : ℂ))
  let θ := ω * ((j : ℝ) + β)
  let u := Complex.exp (I * (θ : ℂ)); let v := Complex.exp (-(I * (θ : ℂ)))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hω : 0 < ω := div_pos Real.pi_pos hNpos
  have hβ : 0 < β := div_pos (by exact_mod_cast (by omega : 0 < N - d)) two_pos
  have hn : ω * ((d + 1 : ℕ) : ℝ) < Real.pi := by
    rw [show ω = Real.pi / N from soq3Omega_def N, div_mul_eq_mul_div, div_lt_iff₀ hNpos]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : d + 1 < N)) Real.pi_pos
  have hnβ : ∀ r < d + 1, ω * ((r : ℝ) + β) < Real.pi := by
    intro r hr
    rw [show ω = Real.pi / N from soq3Omega_def N, div_mul_eq_mul_div, div_lt_iff₀ hNpos]
    have hsub : ((N - d : ℕ) : ℝ) = (N : ℝ) - d := Nat.cast_sub (by omega)
    have hr' : (r : ℝ) ≤ d := by exact_mod_cast (by omega : r ≤ d)
    have hdN' : (d : ℝ) + 1 < N := by exact_mod_cast (by omega : d + 1 < N)
    exact mul_lt_mul_of_pos_left (by simp only [β, soq3Beta_def, hsub]; linarith) Real.pi_pos
  have hC := qUSum_eq_qUCoeff_mul_eval hω hβ hn hnβ θ
  have huv : u * v = 1 := by simp [u, v, ← Complex.exp_add]
  have hqN : Complex.exp ((2 * Real.pi : ℂ) * I) = 1 := Complex.exp_two_pi_mul_I
  have hqu : q ^ j * γ * v = u := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [θ]; push_cast; ring
  have hqv : q ^ (d - j) * γ * u = v := by
    have hreal : ((d - j : ℕ) : ℝ) * (2 * ω) + 2 * ω * β + θ = 2 * Real.pi - θ := by
      simp only [θ, ω, β, soq3Omega_def, soq3Beta_def, Nat.cast_sub hj,
        Nat.cast_sub (by omega : d ≤ N)]
      field_simp [hNpos.ne']; ring
    have hcmplx : ((d - j : ℕ) : ℂ) * (2 * I * ↑ω) + 2 * I * ↑ω * ↑β + I * ↑θ =
        (2 * Real.pi : ℂ) * I + -(I * ↑θ) := by
      have hc := congrArg (fun x : ℝ ↦ (x : ℂ) * I) hreal
      push_cast at hc ⊢; linear_combination hc
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, hcmplx,
      Complex.exp_add, hqN, one_mul]
  have hq_ne : ∀ s ∈ Finset.Icc 1 (d + 1), 1 - q ^ s ≠ 0 := by
    intro s hs; obtain ⟨hs1, hsd⟩ := Finset.mem_Icc.mp hs
    rw [show q ^ s = Complex.exp (2 * I * ((ω * (s : ℝ) : ℝ) : ℂ)) by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    exact one_sub_exp_two_mul_I_ne_zero (mul_pos hω (by exact_mod_cast hs1))
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hsd) hω.le) hn)
  have hzero : qUSum q γ u v (d + 1) = 0 := qUSum_top_eq_zero_of_roots hj huv hqu hqv hq_ne
  rw [hzero] at hC
  have hprod_ne : qUCoeffC q γ (d + 1) ≠ 0 := by
    rw [qUCoeffC_def, Finset.prod_ne_zero_iff]; intro s hs
    have hs' := Finset.mem_range.mp hs
    refine div_ne_zero ?_ (hq_ne (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    rw [show γ * q ^ s = Complex.exp (2 * I * ((ω * ((s : ℝ) + β) : ℝ) : ℂ)) by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring]
    exact one_sub_exp_two_mul_I_ne_zero (mul_pos hω (by positivity)) (hnβ s hs')
  rw [qUltrasphericalPoly_def, soq3Point_def]
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left hprod_ne)

private lemma continuousAt_finset_prod_aux {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (x : ℝ)
    (hf : ∀ a ∈ s, ContinuousAt (f a) x) : ContinuousAt (fun y ↦ ∏ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun y ↦ ∏ b ∈ insert a s, f b y) = fun y ↦ f a y * ∏ b ∈ s, f b y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_finset_sum_aux {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (L : α → ℝ)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (L a))) :
    Filter.Tendsto (fun m ↦ ∑ a ∈ s, f a m) Filter.atTop (nhds (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun m ↦ ∑ b ∈ insert a s, f b m) = fun m ↦ f a m + ∑ b ∈ s, f b m := by
      ext m; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma qUltraspherical_half_continuousAt {N : ℕ} (hN : 2 ≤ N) (θ : ℝ) :
    ∀ n ≤ N, ContinuousAt
      (fun ω' : ℝ ↦ (qUltraspherical (1 / 2) ω' n).eval (2 * Real.cos θ)) (soq3Omega N) := by
  intro n; induction n using Nat.twoStepInduction with
  | zero => intro _; simpa [qUltraspherical_zero] using continuousAt_const
  | one => intro _; simpa [qUltraspherical_one] using continuousAt_const
  | more k ih0 ih1 =>
    intro hk2
    have hcont : ContinuousAt
        (fun ω' : ℝ ↦ 2 * Real.cos θ * (qUltraspherical (1 / 2) ω' (k + 1)).eval (2 * Real.cos θ) -
          qUltrasphericalCoeff (1 / 2) ω' (k + 1) *
            (qUltraspherical (1 / 2) ω' k).eval (2 * Real.cos θ)) (soq3Omega N) := by
      refine (continuousAt_const.mul (ih1 (by omega))).sub (ContinuousAt.mul ?_ (ih0 (by omega)))
      have h1 : 0 < Real.sin (soq3Omega N * ((k + 1 : ℕ) + (1 / 2 : ℝ))) :=
        sin_soq3Omega_mul_pos hN (by positivity) (by
          have : (k : ℝ) + 2 ≤ N := by exact_mod_cast hk2
          push_cast; linarith)
      have h2 : 0 < Real.sin (soq3Omega N * ((k + 1 : ℕ) + (1 / 2 : ℝ) - 1)) :=
        sin_soq3Omega_mul_pos hN (by push_cast; linarith) (by
          have : (k : ℝ) + 2 ≤ N := by exact_mod_cast hk2
          push_cast; linarith)
      simp_rw [qUltrasphericalCoeff_def]
      refine ContinuousAt.div ?_ ?_ (mul_ne_zero h1.ne' h2.ne')
      · exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt.mul
          (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt
      · exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt.mul
          (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt
    simpa [qUltraspherical_add_two] using hcont

private lemma qUltraspherical_eval_half {N : ℕ} (hN : 2 ≤ N) (θ : ℝ) :
    (qUltraspherical (1 / 2) (soq3Omega N) N).eval (2 * Real.cos θ) = 2 * Real.cos (N * θ) := by
  let ω₀ := soq3Omega N
  let ωseq (m : ℕ) : ℝ := ω₀ * (1 - 1 / ((m : ℝ) + 2))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hω₀ : 0 < ω₀ := div_pos Real.pi_pos hNpos
  have hω_pos (m : ℕ) : 0 < ωseq m := by
    have : (0 : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    exact mul_pos hω₀ this
  have hω_lt (m : ℕ) : ωseq m < ω₀ := by
    have : 1 - 1 / ((m : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
    exact mul_lt_of_lt_one_right hω₀ this
  have hω_tend : Filter.Tendsto ωseq Filter.atTop (nhds ω₀) := by
    have ht : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa [ωseq] using Filter.Tendsto.const_mul ω₀ (Filter.Tendsto.const_sub 1 ht)
  let P (ω' : ℝ) (r : ℕ) : ℝ :=
    ∏ s ∈ Finset.range r, Real.sin (ω' * ((s : ℝ) + 1 / 2)) / Real.sin (ω' * ((s : ℝ) + 1))
  have hsum_eq (m : ℕ) :
      (qUltraspherical (1 / 2) (ωseq m) N).eval (2 * Real.cos θ) =
        2 * Real.cos ((N : ℝ) * θ) +
          ∑ s ∈ Finset.range (N - 1),
            (P (ωseq m) (s + 1) * P (ωseq m) (N - (s + 1)) / P (ωseq m) N) *
              Real.cos (((N : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) * θ) := by
    have hn : ωseq m * (N : ℝ) < Real.pi := by
      have := mul_lt_mul_of_pos_right (hω_lt m) hNpos
      rwa [show ω₀ * N = Real.pi by simp [ω₀, soq3Omega_def]; field_simp [hNpos.ne']] at this
    have hnβ : ∀ r < N, ωseq m * ((r : ℝ) + 1 / 2) < Real.pi := by
      intro r hr
      have hr' : (r : ℝ) + 1 / 2 < N := by
        have : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr
        linarith
      exact lt_trans (mul_lt_mul_of_pos_left hr' (hω_pos m)) hn
    have htrig := qUltraspherical_trig_sum (hω_pos m) (by norm_num : (0 : ℝ) < 1 / 2) hn hnβ θ
    have hPN : P (ωseq m) N ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro s hs
      have hs' := Finset.mem_range.mp hs
      have h1 : 0 < Real.sin (ωseq m * ((s : ℝ) + 1 / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos (hω_pos m) (by positivity)) (hnβ s hs')
      have h2 : 0 < Real.sin (ωseq m * ((s : ℝ) + 1)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos (hω_pos m) (by positivity))
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hs') (hω_pos m).le) hn)
      exact div_ne_zero h1.ne' h2.ne'
    have hsplit : ∑ r ∈ Finset.range (N + 1), P (ωseq m) r * P (ωseq m) (N - r) *
        Real.cos (((N : ℝ) - 2 * r) * θ) =
        P (ωseq m) N * (2 * Real.cos ((N : ℝ) * θ)) +
          ∑ s ∈ Finset.range (N - 1), P (ωseq m) (s + 1) * P (ωseq m) (N - (s + 1)) *
            Real.cos (((N : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) * θ) := by
      have hN1 : N = (N - 1) + 1 := by omega
      rw [Finset.sum_range_succ, Nat.sub_self, show P (ωseq m) 0 = 1 by simp [P]]
      rw [show Finset.range N = Finset.range ((N - 1) + 1) by nth_rw 1 [hN1],
        Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, sub_zero, mul_one, one_mul,
        show P (ωseq m) 0 = 1 by simp [P]]
      rw [show ((N : ℝ) - 2 * N) * θ = -((N : ℝ) * θ) by ring, Real.cos_neg]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    change P (ωseq m) N * (qUltraspherical (1 / 2) (ωseq m) N).eval (2 * Real.cos θ) = _ at htrig
    rw [hsplit] at htrig
    have hdiv := congrArg (· / P (ωseq m) N) htrig
    rw [mul_div_cancel_left₀ _ hPN, add_div, mul_div_cancel_left₀ _ hPN, Finset.sum_div] at hdiv
    simp_rw [mul_div_right_comm _ (Real.cos _)] at hdiv
    exact hdiv
  have hLHS : Filter.Tendsto
      (fun m : ℕ ↦ (qUltraspherical (1 / 2) (ωseq m) N).eval (2 * Real.cos θ)) Filter.atTop
      (nhds ((qUltraspherical (1 / 2) ω₀ N).eval (2 * Real.cos θ))) :=
    (qUltraspherical_half_continuousAt hN θ N le_rfl).tendsto.comp hω_tend
  have hRHS_term (s : ℕ) (hs : s ∈ Finset.range (N - 1)) : Filter.Tendsto
      (fun m : ℕ ↦ (P (ωseq m) (s + 1) * P (ωseq m) (N - (s + 1)) / P (ωseq m) N) *
        Real.cos (((N : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) * θ)) Filter.atTop (nhds 0) := by
    have hs' : s < N - 1 := Finset.mem_range.mp hs
    have hPcont (r : ℕ) (hr : r < N) : ContinuousAt (fun ω' : ℝ ↦ P ω' r) ω₀ := by
      refine continuousAt_finset_prod_aux _ _ ω₀ fun t ht ↦ ?_
      have ht' : t < r := Finset.mem_range.mp ht
      have hsin : Real.sin (ω₀ * ((t : ℝ) + 1)) ≠ 0 :=
        (sin_soq3Omega_mul_pos hN (by positivity) (by exact_mod_cast (by omega : t + 1 < N))).ne'
      exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt.div
        (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt hsin
    have hinv_cont : ContinuousAt (fun ω' : ℝ ↦ (P ω' N)⁻¹) ω₀ := by
      have heq : (fun ω' : ℝ ↦ (P ω' N)⁻¹) = fun ω' : ℝ ↦
          Real.sin (ω' * N) * (∏ t ∈ Finset.range (N - 1), Real.sin (ω' * ((t : ℝ) + 1))) /
            (∏ t ∈ Finset.range N, Real.sin (ω' * ((t : ℝ) + 1 / 2))) := by
        ext ω'; simp only [P, Finset.prod_div_distrib, inv_div]
        have hN1 : N = (N - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hN1, Finset.prod_range_succ]
        rw [show ((N - 1 : ℕ) : ℝ) + 1 = N by exact_mod_cast hN1.symm, mul_comm]
      rw [heq]
      have hden : (∏ t ∈ Finset.range N, Real.sin (ω₀ * ((t : ℝ) + 1 / 2))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro t ht
        have ht' : t < N := Finset.mem_range.mp ht
        exact (sin_soq3Omega_mul_pos hN (by positivity) (by
          have : (t : ℝ) + 1 ≤ N := by exact_mod_cast ht'
          linarith)).ne'
      refine ContinuousAt.div ?_ ?_ hden
      · exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt.mul
          (continuousAt_finset_prod_aux _ _ ω₀ fun _ _ ↦
            (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt)
      · exact continuousAt_finset_prod_aux _ _ ω₀ fun _ _ ↦
          (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt
    have hinv_zero : (P ω₀ N)⁻¹ = 0 := by
      have hN1 : N = (N - 1) + 1 := by omega
      have hsinN : Real.sin (ω₀ * (((N - 1 : ℕ) : ℝ) + 1)) = 0 := by
        rw [show ((N - 1 : ℕ) : ℝ) + 1 = N by exact_mod_cast hN1.symm,
          show ω₀ * N = Real.pi by simp [ω₀, soq3Omega_def]; field_simp [hNpos.ne'], Real.sin_pi]
      have hPN0 : P ω₀ N = 0 := by
        dsimp only [P]; rw [hN1, Finset.prod_range_succ, hsinN, div_zero, mul_zero]
      rw [hPN0, inv_zero]
    have hlim : Filter.Tendsto (fun m : ℕ ↦
        (P (ωseq m) (s + 1) * P (ωseq m) (N - (s + 1)) / P (ωseq m) N) *
          Real.cos (((N : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) * θ)) Filter.atTop
        (nhds ((P ω₀ (s + 1) * P ω₀ (N - (s + 1)) * (P ω₀ N)⁻¹) *
          Real.cos (((N : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) * θ))) := by
      have hc := (((hPcont (s + 1) (by omega)).mul (hPcont (N - (s + 1)) (by omega))).mul
        hinv_cont).mul (continuousAt_const
          (y := Real.cos (((N : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) * θ)))
      exact (hc.tendsto.comp hω_tend).congr fun m ↦ by simp [Pi.mul_apply, div_eq_mul_inv]
    rwa [hinv_zero, mul_zero, zero_mul] at hlim
  have hRHS : Filter.Tendsto (fun m : ℕ ↦ 2 * Real.cos ((N : ℝ) * θ) +
      ∑ s ∈ Finset.range (N - 1),
        (P (ωseq m) (s + 1) * P (ωseq m) (N - (s + 1)) / P (ωseq m) N) *
          Real.cos (((N : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) * θ))
      Filter.atTop (nhds (2 * Real.cos ((N : ℝ) * θ))) := by
    simpa using tendsto_const_nhds.add (tendsto_finset_sum_aux _ _ _ hRHS_term)
  have hLHS' : Filter.Tendsto (fun m : ℕ ↦ 2 * Real.cos ((N : ℝ) * θ) +
      ∑ s ∈ Finset.range (N - 1),
        (P (ωseq m) (s + 1) * P (ωseq m) (N - (s + 1)) / P (ωseq m) N) *
          Real.cos (((N : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) * θ))
      Filter.atTop (nhds ((qUltraspherical (1 / 2) ω₀ N).eval (2 * Real.cos θ))) :=
    hLHS.congr (fun m ↦ hsum_eq m)
  exact tendsto_nhds_unique hLHS' hRHS

/-- Root vanishing `P_{d+1}(x_j) = 0` at every discrete node `x_j = 2 cos(ω(j + β))` for
`2 ≤ N` and `j ≤ d ≤ N - 1`. -/
theorem qUltrasphericalPoly_eval_root {N d j : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hj : j ≤ d) :
    (qUltrasphericalPoly N d (d + 1)).eval (soq3Point N d j) = 0 := by
  rcases lt_or_eq_of_le hdN with hlt | rfl
  · exact qUltraspherical_eval_root_lt hN hlt hj
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hβ : soq3Beta N (N - 1) = 1 / 2 := by
      simp [soq3Beta_def, show N - (N - 1) = 1 by omega]
    rw [qUltrasphericalPoly_def, hβ, show (N - 1) + 1 = N by omega, soq3Point_def, hβ,
      qUltraspherical_eval_half hN]
    have harg : (N : ℝ) * (soq3Omega N * ((j : ℝ) + 1 / 2)) = (j : ℝ) * Real.pi + Real.pi / 2 := by
      rw [soq3Omega_def]; field_simp [hNpos.ne']
    rw [harg, Real.cos_add, Real.cos_pi_div_two, mul_zero, Real.sin_nat_mul_pi, zero_mul,
      sub_zero, mul_zero]

end RootVanishing

/-! ### 2. Discrete Weight Function and Squared Norm -/
section WeightAndNorm

/-- Discrete orthogonality weight:
`w_j = sin(ω(j + β)) ∏_{ℓ=1}^{2β-1} sin(ω(j + ℓ))`. -/
noncomputable def soq3Weight (N d j : ℕ) : ℝ :=
  Real.sin (soq3Omega N * ((j : ℝ) + soq3Beta N d)) *
    ∏ ℓ ∈ Finset.Icc 1 (N - d - 1), Real.sin (soq3Omega N * ((j : ℝ) + ℓ))

/-- Positivity `0 < w_j` for `2 ≤ N` and `j ≤ d ≤ N - 1`. -/
theorem soq3Weight_pos {N d j : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hj : j ≤ d) :
    0 < soq3Weight N d j := by
  have hsub : ((N - d : ℕ) : ℝ) = (N : ℝ) - d := Nat.cast_sub (by omega)
  have hj' : (j : ℝ) ≤ d := by exact_mod_cast hj
  have hdN' : (d : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : d + 1 ≤ N)
  have h1 : 0 < Real.sin (soq3Omega N * ((j : ℝ) + soq3Beta N d)) :=
    sin_soq3Omega_mul_pos hN (by simp only [soq3Beta_def, hsub]; linarith)
      (by simp only [soq3Beta_def, hsub]; linarith)
  have h2 : 0 < ∏ ℓ ∈ Finset.Icc 1 (N - d - 1), Real.sin (soq3Omega N * ((j : ℝ) + ℓ)) := by
    refine Finset.prod_pos fun ℓ hℓ ↦ ?_
    obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp hℓ
    exact sin_soq3Omega_mul_pos hN (by exact_mod_cast (by omega : 0 < j + ℓ))
      (by exact_mod_cast (by omega : j + ℓ < N))
  exact mul_pos h1 h2

/-- Adjacent weight ratio `w_{j+1} / w_j` for `2 ≤ N` and `j + 1 ≤ d ≤ N - 1`. -/
theorem soq3Weight_ratio {N d j : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hj : j + 1 ≤ d) :
    soq3Weight N d (j + 1) / soq3Weight N d j =
      (Real.sin (soq3Omega N * ((j : ℝ) + soq3Beta N d + 1)) *
        Real.sin (soq3Omega N * ((j : ℝ) + 2 * soq3Beta N d))) /
      (Real.sin (soq3Omega N * ((j : ℝ) + soq3Beta N d)) *
        Real.sin (soq3Omega N * ((j : ℝ) + 1))) := by
  have hsub : ((N - d : ℕ) : ℝ) = (N : ℝ) - d := Nat.cast_sub (by omega)
  have h2β : ((j : ℝ) + 2 * soq3Beta N d) = (j : ℝ) + ((N - d : ℕ) : ℝ) := by
    simp only [soq3Beta_def]; ring
  have hw0 := (soq3Weight_pos hN hdN (by omega : j ≤ d)).ne'
  have hsj1 : Real.sin (soq3Omega N * ((j : ℝ) + 1)) ≠ 0 :=
    (sin_soq3Omega_mul_pos hN (by positivity) (by exact_mod_cast (by omega : j + 1 < N))).ne'
  have hsjb : Real.sin (soq3Omega N * ((j : ℝ) + soq3Beta N d)) ≠ 0 := by
    have hj' : (j : ℝ) ≤ d := by exact_mod_cast (by omega : j ≤ d)
    have hdN' : (d : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : d + 1 ≤ N)
    exact (sin_soq3Omega_mul_pos hN (by simp only [soq3Beta_def, hsub]; linarith)
      (by simp only [soq3Beta_def, hsub]; linarith)).ne'
  rcases eq_or_lt_of_le hdN with rfl | hd_lt
  · simp only [soq3Weight, show N - (N - 1) - 1 = 0 by omega, Finset.Icc_eq_empty_of_lt
      (by omega : 1 > 0), Finset.prod_empty, mul_one, Nat.cast_add, Nat.cast_one]
    rw [h2β, show N - (N - 1) = 1 by omega, Nat.cast_one,
      show (j : ℝ) + 1 + soq3Beta N (N - 1) = (j : ℝ) + soq3Beta N (N - 1) + 1 by ring]
    field_simp [hsj1, hsjb]
  · let M := N - d - 1
    have hM1 : 1 ≤ M := by omega
    have hprod : Real.sin (soq3Omega N * ((j : ℝ) + 1)) *
        (∏ ℓ ∈ Finset.Icc 1 M, Real.sin (soq3Omega N * (((j + 1 : ℕ) : ℝ) + ℓ))) =
        (∏ ℓ ∈ Finset.Icc 1 M, Real.sin (soq3Omega N * ((j : ℝ) + ℓ))) *
          Real.sin (soq3Omega N * ((j : ℝ) + (N - d : ℕ))) := by
      have hshift : ∏ ℓ ∈ Finset.Icc 1 M, Real.sin (soq3Omega N * (((j + 1 : ℕ) : ℝ) + ℓ)) =
          ∏ ℓ ∈ Finset.Icc 2 (M + 1), Real.sin (soq3Omega N * ((j : ℝ) + ℓ)) := by
        refine Finset.prod_bij (fun ℓ _ ↦ ℓ + 1) ?_ ?_ ?_ ?_
        · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ ⊢; omega
        · intro a _ b _ h; omega
        · intro b hb; rw [Finset.mem_Icc] at hb
          exact ⟨b - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro ℓ _; congr 2; push_cast; ring
      have hL : Real.sin (soq3Omega N * ((j : ℝ) + 1)) *
          ∏ ℓ ∈ Finset.Icc 2 (M + 1), Real.sin (soq3Omega N * ((j : ℝ) + ℓ)) =
          ∏ ℓ ∈ Finset.Icc 1 (M + 1), Real.sin (soq3Omega N * ((j : ℝ) + ℓ)) := by
        rw [show Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.prod_insert (by simp)]
        simp
      have hR : ∏ ℓ ∈ Finset.Icc 1 (M + 1), Real.sin (soq3Omega N * ((j : ℝ) + ℓ)) =
          (∏ ℓ ∈ Finset.Icc 1 M, Real.sin (soq3Omega N * ((j : ℝ) + ℓ))) *
            Real.sin (soq3Omega N * ((j : ℝ) + (N - d : ℕ))) := by
        rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.prod_insert (by simp), show M + 1 = N - d by omega, mul_comm]
      rw [hshift, hL, hR]
    have hPne : (∏ ℓ ∈ Finset.Icc 1 M, Real.sin (soq3Omega N * ((j : ℝ) + ℓ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro ℓ hℓ; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
      exact (sin_soq3Omega_mul_pos hN (by positivity)
        (by exact_mod_cast (by omega : j + ℓ < N))).ne'
    rw [div_eq_iff hw0]; simp only [soq3Weight]
    rw [Nat.cast_add, Nat.cast_one,
      show (j : ℝ) + 1 + soq3Beta N d = (j : ℝ) + soq3Beta N d + 1 by ring, h2β]
    calc Real.sin (soq3Omega N * ((j : ℝ) + soq3Beta N d + 1)) *
          ∏ ℓ ∈ Finset.Icc 1 M, Real.sin (soq3Omega N * (((j : ℝ) + 1) + ℓ))
        = Real.sin (soq3Omega N * ((j : ℝ) + soq3Beta N d + 1)) *
            (Real.sin (soq3Omega N * ((j : ℝ) + 1)) *
              ∏ ℓ ∈ Finset.Icc 1 M, Real.sin (soq3Omega N * (((j + 1 : ℕ) : ℝ) + ℓ))) /
            Real.sin (soq3Omega N * ((j : ℝ) + 1)) := by
            push_cast; field_simp [hsj1]
      _ = Real.sin (soq3Omega N * ((j : ℝ) + soq3Beta N d + 1)) *
            ((∏ ℓ ∈ Finset.Icc 1 M, Real.sin (soq3Omega N * ((j : ℝ) + ℓ))) *
              Real.sin (soq3Omega N * ((j : ℝ) + ↑(N - d)))) /
            Real.sin (soq3Omega N * ((j : ℝ) + 1)) := by rw [hprod]
      _ = _ := by field_simp [hsj1, hsjb, hPne]; ring

/-- Squared discrete norm `h_k = ∑_{j=0}^d P_k(x_j)^2 w_j` (`line 900`). -/
noncomputable def soq3Norm (N d k : ℕ) : ℝ :=
  ∑ j : Fin (d + 1), ((qUltrasphericalPoly N d k).eval (soq3Point N d j.1)) ^ 2 * soq3Weight N d j.1

/-- Equational definition of `soq3Norm`. -/
theorem soq3Norm_def (N d k : ℕ) :
    soq3Norm N d k =
      ∑ j : Fin (d + 1),
        ((qUltrasphericalPoly N d k).eval (soq3Point N d j.1)) ^ 2 * soq3Weight N d j.1 := rfl

/-- Positivity `0 < h_k` for `2 ≤ N` and `k ≤ d ≤ N - 1`. -/
theorem soq3Norm_pos {N d k : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hkd : k ≤ d) :
    0 < soq3Norm N d k := by
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))),
      0 ≤ ((qUltrasphericalPoly N d k).eval (soq3Point N d j.1)) ^ 2 * soq3Weight N d j.1 :=
    fun j _ ↦ mul_nonneg (sq_nonneg _) (soq3Weight_pos hN hdN (Nat.lt_succ_iff.mp j.isLt)).le
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun heq ↦ ?_
  have hzero : ∀ j : Fin (d + 1), (qUltrasphericalPoly N d k).eval (soq3Point N d j.1) = 0 := by
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp heq.symm j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_right
      (soq3Weight_pos hN hdN (Nat.lt_succ_iff.mp j.isLt)).ne')
  have hne : qUltrasphericalPoly N d k ≠ 0 := (qUltraspherical_monic _ _ k).ne_zero
  have hinj : Function.Injective (fun j : Fin (d + 1) ↦ soq3Point N d j.1) := by
    intro a b hab; by_contra hne_ab
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact (soq3Point_strictAnti hN hdN (Nat.lt_succ_iff.mp a.isLt)
        (Nat.lt_succ_iff.mp b.isLt) h).ne hab.symm
    · exact hne_ab (Fin.ext h)
    · exact (soq3Point_strictAnti hN hdN (Nat.lt_succ_iff.mp b.isLt)
        (Nat.lt_succ_iff.mp a.isLt) h).ne hab
  have hsub : Finset.image (fun j : Fin (d + 1) ↦ soq3Point N d j.1) Finset.univ ⊆
      (qUltrasphericalPoly N d k).roots.toFinset := by
    intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hzero j))
  have hcard : d + 1 ≤ k := by
    calc d + 1 = (Finset.univ : Finset (Fin (d + 1))).card := by simp
      _ = (Finset.image (fun j : Fin (d + 1) ↦ soq3Point N d j.1) Finset.univ).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (qUltrasphericalPoly N d k).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (qUltrasphericalPoly N d k).roots.card := Multiset.toFinset_card_le _
      _ ≤ (qUltrasphericalPoly N d k).natDegree := Polynomial.card_roots' _
      _ = k := qUltraspherical_natDegree _ _ k
  omega

end WeightAndNorm

/-! ### 3. Discrete Chebyshev Specialization (`β = 1`, `d = N - 2`) -/
section DiscreteChebyshev

/-- At `d = N - 2` (`N ≥ 3`), the parameter specializes to `β = 1`. -/
theorem soq3Beta_chebyshev {N : ℕ} (hN : 3 ≤ N) : soq3Beta N (N - 2) = 1 := by
  simp [soq3Beta_def, show N - (N - 2) = 2 by omega]

/-- Repaired off-diagonal coefficient at `β = 1` (`line 910`):
`ρ_k = 1 / (2 sin(π / N))` for `1 ≤ k ≤ N - 2`. -/
theorem soq3Rho_chebyshev {N k : ℕ} (hN : 3 ≤ N) (hk1 : 1 ≤ k) (hkd : k ≤ N - 2) :
    soq3Rho N (N - 2) k = 1 / (2 * Real.sin (Real.pi / N)) := by
  have hsq := soq3Rho_sq (by omega : 2 ≤ N) (by omega : N - 2 ≤ N - 1) hk1 hkd
  have hs := soq3Rho_sine_pos (by omega : 2 ≤ N) (by omega : N - 2 ≤ N - 1) hk1 hkd
  have hβ : soq3Beta N (N - 2) = 1 := soq3Beta_chebyshev hN
  have hsin := sin_soq3Omega_pos (by omega : 2 ≤ N)
  rw [hβ] at hsq hs
  have h1 : (k : ℝ) + 2 * 1 - 1 = k + 1 := by ring
  have h2 : (k : ℝ) + 1 - 1 = k := by ring
  rw [h1, h2] at hsq hs
  have hs1 : Real.sin (soq3Omega N * k) ≠ 0 := hs.1.ne'
  have hs2 : Real.sin (soq3Omega N * ((k : ℝ) + 1)) ≠ 0 := hs.2.1.ne'
  have hsq' : soq3Rho N (N - 2) k ^ 2 = (1 / (2 * Real.sin (soq3Omega N))) ^ 2 := by
    rw [hsq]; field_simp [hs1, hs2, hsin.ne']; ring
  have hpos1 : 0 ≤ soq3Rho N (N - 2) k :=
    (soq3Rho_pos (by omega : 2 ≤ N) (by omega : N - 2 ≤ N - 1) hk1 hkd).le
  have hpos2 : 0 ≤ 1 / (2 * Real.sin (soq3Omega N)) := by positivity
  rw [← soq3Omega_def]; exact (sq_eq_sq₀ hpos1 hpos2).mp hsq'

/-- Erratum counterexample for `line 910`: at `N = 3, d = 1, k = 1` (`β = 1`),
`ρ₁ = 1 / √3 ≠ 1 / 2`. -/
theorem soq3Rho_chebyshev_counterexample : soq3Rho 3 1 1 ≠ 1 / 2 := by
  have h := soq3Rho_chebyshev (N := 3) (k := 1) le_rfl le_rfl le_rfl
  norm_num at h; intro heq
  have hsq : soq3Rho 3 1 1 ^ 2 = (1 / 2 : ℝ) ^ 2 := congrArg (· ^ 2) heq
  rw [h] at hsq; norm_num [Real.sq_sqrt] at hsq

/-- Discrete Chebyshev weight (`line 916`): `w_j = sin²(ω(j + 1))` at `β = 1`. -/
theorem soq3Weight_chebyshev {N : ℕ} (hN : 3 ≤ N) (j : ℕ) :
    soq3Weight N (N - 2) j = Real.sin (soq3Omega N * ((j : ℝ) + 1)) ^ 2 := by
  simp only [soq3Weight, soq3Beta_chebyshev hN, show N - (N - 2) - 1 = 1 by omega,
    Finset.Icc_self, Finset.prod_singleton, Nat.cast_one, sq]

/-- Identification of `β = 1` $q$-ultraspherical polynomials with Chebyshev polynomials of the
second kind `U_k(cos θ)` for `k ≤ N - 1`. -/
theorem qUltrasphericalPoly_chebyshev_eq_U {N k : ℕ} (hN : 3 ≤ N) (hk : k ≤ N - 1) (θ : ℝ) :
    (qUltrasphericalPoly N (N - 2) k).eval (2 * Real.cos θ) =
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) := by
  rw [qUltrasphericalPoly_def, soq3Beta_chebyshev hN]
  induction k using Nat.twoStepInduction with
  | zero => simp [qUltraspherical_zero]
  | one => simp [qUltraspherical_one]
  | more m ih0 ih1 =>
    have hm : m + 1 ≤ N - 2 := by omega
    have hcoeff : qUltrasphericalCoeff 1 (soq3Omega N) (m + 1) = 1 := by
      have hsin1 : Real.sin (soq3Omega N * ((m : ℝ) + 1)) ≠ 0 :=
        (sin_soq3Omega_mul_pos (by omega) (by positivity)
          (by exact_mod_cast (by omega : m + 1 < N))).ne'
      have hsin2 : Real.sin (soq3Omega N * ((m : ℝ) + 2)) ≠ 0 :=
        (sin_soq3Omega_mul_pos (by omega) (by positivity)
          (by exact_mod_cast (by omega : m + 2 < N))).ne'
      simp only [qUltrasphericalCoeff_def, Nat.cast_add, Nat.cast_one]
      rw [show (m : ℝ) + 1 + 2 * 1 - 1 = (m : ℝ) + 2 by ring,
        show (m : ℝ) + 1 + 1 - 1 = (m : ℝ) + 1 by ring,
        show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      field_simp [hsin1, hsin2]
    have hU := congrArg (Polynomial.eval (Real.cos θ)) (Polynomial.Chebyshev.U_add_two ℝ (m : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, show ((m : ℤ) + 2 : ℤ) = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((m : ℤ) + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hU
    rw [qUltraspherical_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, hcoeff, one_mul,
      ih1 (by omega), ih0 (by omega), hU]

/-- Discrete Chebyshev formula (`line 912`):
`P_k(2 cos(ω(j + 1))) = sin(ω(k + 1)(j + 1)) / sin(ω(j + 1))` for `k ≤ N - 1`, `j ≤ N - 2`. -/
theorem qUltrasphericalPoly_chebyshev_eval {N k j : ℕ} (hN : 3 ≤ N) (hk : k ≤ N - 1)
    (hj : j ≤ N - 2) :
    (qUltrasphericalPoly N (N - 2) k).eval (soq3Point N (N - 2) j) =
      Real.sin (soq3Omega N * ((k : ℝ) + 1) * ((j : ℝ) + 1)) /
        Real.sin (soq3Omega N * ((j : ℝ) + 1)) := by
  have hsin : Real.sin (soq3Omega N * ((j : ℝ) + 1)) ≠ 0 :=
    (sin_soq3Omega_mul_pos (by omega) (by positivity)
      (by exact_mod_cast (by omega : j + 1 < N))).ne'
  rw [soq3Point_def, soq3Beta_chebyshev hN, qUltrasphericalPoly_chebyshev_eq_U hN hk,
    eq_div_iff hsin, Polynomial.Chebyshev.U_real_cos]
  congr 1; push_cast; ring

/-- Squared discrete Chebyshev norm: `h_k = N / 2` for `3 ≤ N` and `k ≤ N - 2`. -/
theorem soq3Norm_chebyshev {N k : ℕ} (hN : 3 ≤ N) (hk : k ≤ N - 2) :
    soq3Norm N (N - 2) k = (N : ℝ) / 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hterm (j : Fin (N - 2 + 1)) :
      ((qUltrasphericalPoly N (N - 2) k).eval (soq3Point N (N - 2) j.1)) ^ 2 *
        soq3Weight N (N - 2) j.1 =
      Real.sin (soq3Omega N * ((k : ℝ) + 1) * ((j.1 : ℝ) + 1)) ^ 2 := by
    have hj : j.1 ≤ N - 2 := Nat.lt_succ_iff.mp j.isLt
    have hsin : Real.sin (soq3Omega N * ((j.1 : ℝ) + 1)) ≠ 0 :=
      (sin_soq3Omega_mul_pos (by omega) (by positivity)
        (by exact_mod_cast (by omega : j.1 + 1 < N))).ne'
    rw [qUltrasphericalPoly_chebyshev_eval hN (by omega) hj, soq3Weight_chebyshev hN, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 hsin)]
  rw [soq3Norm_def, Finset.sum_congr rfl fun j _ ↦ hterm j, Fin.sum_univ_eq_sum_range
    (fun j ↦ Real.sin (soq3Omega N * ((k : ℝ) + 1) * ((j : ℝ) + 1)) ^ 2)]
  have hshift : ∑ j ∈ Finset.range (N - 2 + 1),
      Real.sin (soq3Omega N * ((k : ℝ) + 1) * ((j : ℝ) + 1)) ^ 2 =
      ∑ m ∈ Finset.range N, Real.sin (soq3Omega N * ((k : ℝ) + 1) * (m : ℝ)) ^ 2 := by
    have hN1 : N = (N - 2 + 1) + 1 := by omega
    symm
    rw [show Finset.range N = Finset.range ((N - 2 + 1) + 1) by nth_rw 1 [hN1],
      Finset.sum_range_succ']
    have h0 : Real.sin (soq3Omega N * ((k : ℝ) + 1) * ((0 : ℕ) : ℝ)) ^ 2 = 0 := by simp
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.cast_add, Nat.cast_one]
  let α : ℝ := soq3Omega N * ((k : ℝ) + 1)
  let z : ℂ := Complex.exp (2 * I * (α : ℂ))
  have hzN : z ^ N = 1 := by
    rw [← Complex.exp_nat_mul, show (N : ℂ) * (2 * I * α) =
        (2 * ((k + 1 : ℕ) : ℝ) * Real.pi : ℝ) * I by
      simp only [α, soq3Omega_def]; push_cast
      field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast (by omega : N ≠ 0)]]
    rw [show ((2 * ((k + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I =
      ((k + 1 : ℕ) : ℂ) * ((2 * Real.pi : ℂ) * I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hzne : 1 - z ≠ 0 := one_sub_exp_two_mul_I_ne_zero
    (mul_pos (div_pos Real.pi_pos hNpos) (by positivity))
    (by
      rw [show α = Real.pi * ((k : ℝ) + 1) / N by simp [α, soq3Omega_def]; ring, div_lt_iff₀ hNpos]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : k + 1 < N)) Real.pi_pos)
  have hgeom : (1 - z) * ∑ m ∈ Finset.range N, z ^ m = 0 := by
    have htele : ∑ m ∈ Finset.range N, (z ^ m - z ^ (m + 1)) = 1 - z ^ N := by
      simpa using Finset.sum_range_sub' (fun m ↦ z ^ m) N
    calc (1 - z) * ∑ m ∈ Finset.range N, z ^ m
        = ∑ m ∈ Finset.range N, (z ^ m - z ^ (m + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ]; ring
      _ = 0 := by rw [htele, hzN, sub_self]
  have hsum_cos : ∑ m ∈ Finset.range N, Real.cos (2 * α * (m : ℝ)) = 0 := by
    have hz0 := (mul_eq_zero.mp hgeom).resolve_left hzne
    have hre := congrArg Complex.re hz0
    rw [Complex.zero_re, Complex.re_sum] at hre
    rw [← hre]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Complex.exp_nat_mul, show (m : ℂ) * (2 * I * α) = ((2 * α * m : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  rw [hshift]; simp_rw [show ∀ m : ℕ, Real.sin (soq3Omega N * ((k : ℝ) + 1) * (m : ℝ)) ^ 2 =
    1 / 2 - (1 / 2) * Real.cos (2 * α * (m : ℝ)) by
    intro m; have h := Real.cos_two_mul (α * (m : ℝ))
    have h1 := Real.sin_sq_add_cos_sq (α * (m : ℝ))
    dsimp [α]; rw [show 2 * (α * (m : ℝ)) = 2 * α * m by ring] at h; linarith]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, hsum_cos, mul_zero, sub_zero]; ring

end DiscreteChebyshev

end Papers.arxiv_2510_25948
