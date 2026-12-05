module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Palindromic Fejér–Riesz Spectral Factorization

Self-contained zero-axiom formalization of the real palindromic Fejér–Riesz factorization theorem
(`fejer_riesz_real_palindromic`) used to synthesize QSVT complementary polynomials in Section 4.1
of `arXiv:2509.16777`.
-/

public section

open Polynomial
open scoped BigOperators

namespace Papers.arxiv_2509_16777

section FejerRiesz

/-- Degree-`N` reciprocal (reversed) polynomial `∑_{k=0}^N a_{N-k} X^k`. -/
noncomputable def reversePoly (N : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (P.coeff (N - k)) * Polynomial.X ^ k

/-- Coefficient formula for `reversePoly N P`. -/
theorem coeff_reversePoly (N : ℕ) (P : Polynomial ℝ) (k : ℕ) :
    (reversePoly N P).coeff k = if k ≤ N then P.coeff (N - k) else 0 := by
  rw [reversePoly]
  change (Polynomial.lcoeff ℝ k) (∑ j ∈ Finset.range (N + 1), _) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hk : k ≤ N
  · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hk]
  · simp [Finset.mem_range, hk, show ¬k < N + 1 by omega]

/-- `reversePoly N P` has degree at most `N`. -/
theorem reversePoly_natDegree_le (N : ℕ) (P : Polynomial ℝ) :
    (reversePoly N P).natDegree ≤ N := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hk'

/-- Evaluation of `reversePoly N P` at a nonzero real `r`. -/
theorem eval_reversePoly_real {N : ℕ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ N)
    {r : ℝ} (hr : r ≠ 0) :
    (reversePoly N P).eval r = r ^ N * P.eval r⁻¹ := by
  have hev_sum : (reversePoly N P).eval r =
      ∑ k ∈ Finset.range (N + 1),
        (Polynomial.C (P.coeff (N - k)) * Polynomial.X ^ k).eval r := by
    change (Polynomial.evalRingHom r) (reversePoly N P) = _
    rw [reversePoly, map_sum]; rfl
  rw [hev_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  calc ∑ k ∈ Finset.range (N + 1), P.coeff (N - k) * r ^ k
      = ∑ k ∈ Finset.range (N + 1), P.coeff (N - k) * r ^ (N - (N - k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ = ∑ k ∈ Finset.range (N + 1), P.coeff k * r ^ (N - k) := by
        simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun k ↦ P.coeff k * r ^ (N - k)) (N + 1))
    _ = ∑ k ∈ Finset.range (N + 1), r ^ N * (P.coeff k * r⁻¹ ^ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : r ^ N * r⁻¹ ^ k = r ^ (N - k) := by
          rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k hr), ← pow_add,
            Nat.sub_add_cancel hk']
        linear_combination P.coeff k * hpow.symm

/-- Evaluation of `(reversePoly N P).map (algebraMap ℝ ℂ)` at a nonzero complex `z`. -/
theorem eval_reversePoly_complex {N : ℕ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ N)
    {z : ℂ} (hz : z ≠ 0) :
    ((reversePoly N P).map (algebraMap ℝ ℂ)).eval z =
      z ^ N * (P.map (algebraMap ℝ ℂ)).eval z⁻¹ := by
  have hev_sum : ((reversePoly N P).map (algebraMap ℝ ℂ)).eval z =
      ∑ k ∈ Finset.range (N + 1),
        ((Polynomial.C (P.coeff (N - k)) * Polynomial.X ^ k).map (algebraMap ℝ ℂ)).eval z := by
    change (Polynomial.evalRingHom z) ((reversePoly N P).map (algebraMap ℝ ℂ)) = _
    rw [reversePoly, Polynomial.map_sum, map_sum]; rfl
  rw [hev_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Complex.coe_algebraMap]
  have hdegC : (P.map (algebraMap ℝ ℂ)).natDegree ≤ N :=
    le_trans Polynomial.natDegree_map_le hdeg
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegC), Finset.mul_sum]
  calc ∑ k ∈ Finset.range (N + 1), (P.coeff (N - k) : ℂ) * z ^ k
      = ∑ k ∈ Finset.range (N + 1), (P.coeff (N - k) : ℂ) * z ^ (N - (N - k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ = ∑ k ∈ Finset.range (N + 1), (P.coeff k : ℂ) * z ^ (N - k) := by
        simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun k ↦ (P.coeff k : ℂ) * z ^ (N - k)) (N + 1))
    _ = ∑ k ∈ Finset.range (N + 1), z ^ N * ((P.map (algebraMap ℝ ℂ)).coeff k * z⁻¹ ^ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : z ^ N * z⁻¹ ^ k = z ^ (N - k) := by
          rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k hz), ← pow_add,
            Nat.sub_add_cancel hk']
        simp only [Polynomial.coeff_map, Complex.coe_algebraMap]
        linear_combination (P.coeff k : ℂ) * hpow.symm

/-- Two real polynomials agreeing at all nonzero real numbers are equal. -/
theorem poly_eq_of_eval_nonzero_real {P Q : Polynomial ℝ}
    (h : ∀ r : ℝ, r ≠ 0 → P.eval r = Q.eval r) : P = Q := by
  have hX : Polynomial.X * (P - Q) = 0 := by
    refine Polynomial.funext fun r ↦ ?_
    by_cases hr : r = 0
    · simp [hr]
    · simp [h r hr]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left Polynomial.X_ne_zero)

/-- Multiplicativity of `reversePoly`. -/
theorem reversePoly_mul {N M : ℕ} {P Q : Polynomial ℝ}
    (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ M) :
    reversePoly (N + M) (P * Q) = reversePoly N P * reversePoly M Q := by
  refine poly_eq_of_eval_nonzero_real fun r hr ↦ ?_
  have hPQ : (P * Q).natDegree ≤ N + M := le_trans Polynomial.natDegree_mul_le (add_le_add hP hQ)
  rw [eval_reversePoly_real hPQ hr, Polynomial.eval_mul, Polynomial.eval_mul,
    eval_reversePoly_real hP hr, eval_reversePoly_real hQ hr, pow_add]
  ring

private lemma star_eval_map_real (P : Polynomial ℝ) (z : ℂ) :
    star ((P.map (algebraMap ℝ ℂ)).eval z) = (P.map (algebraMap ℝ ℂ)).eval (star z) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.coeff_map]

private lemma eval_map_real_pt (P : Polynomial ℝ) (r : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((P.eval r : ℝ) : ℂ) := by
  have hdeg : (P.map (algebraMap ℝ ℂ)).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Polynomial.eval_eq_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.coeff_map]

private lemma exp_I_injOn_small {a b : ℝ} (hdiff : |a - b| < 2 * Real.pi)
    (heq : Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ))) :
    a = b := by
  rcases Complex.exp_eq_exp_iff_exists_int.mp heq with ⟨n, hn⟩
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    one_mul, add_zero, mul_zero, zero_add, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at him
  have hab : a - b = (n : ℝ) * (2 * Real.pi) := by linarith
  have hn_lt : |(n : ℝ)| < 1 := by
    rw [hab, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hdiff
    nlinarith [Real.pi_pos]
  have hn0 : n = 0 := by
    have h1 : |n| < 1 := by exact_mod_cast hn_lt
    rw [abs_lt] at h1; omega
  rw [hn0, Int.cast_zero, zero_mul] at hab
  linarith

private lemma unitCircle_real_of_palindromic {d : ℕ} {S : Polynomial ℝ}
    (hdeg : S.natDegree ≤ 2 * d) (hpal : reversePoly (2 * d) S = S) (φ : ℝ) :
    Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
        (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
      (((Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
        (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_star : star z = z⁻¹ := by
    simp [z, ← Complex.exp_conj, Complex.exp_neg]
  have hexp_star : star (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ))) =
      Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) * z ^ (2 * d) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [z, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; simp; ring
  have hrev := eval_reversePoly_complex hdeg hz_ne
  rw [hpal] at hrev
  have hconj_eq : star (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
      (S.map (algebraMap ℝ ℂ)).eval z) =
      Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) * (S.map (algebraMap ℝ ℂ)).eval z := by
    calc star (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) * (S.map (algebraMap ℝ ℂ)).eval z)
        = (S.map (algebraMap ℝ ℂ)).eval z⁻¹ *
            (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) * z ^ (2 * d)) := by
          rw [star_mul', star_eval_map_real, hz_star, hexp_star, mul_comm]
      _ = Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
            (z ^ (2 * d) * (S.map (algebraMap ℝ ℂ)).eval z⁻¹) := by ring
      _ = Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) * (S.map (algebraMap ℝ ℂ)).eval z := by
          rw [← hrev]
  have him : (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
      (S.map (algebraMap ℝ ℂ)).eval z).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj_eq)
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)

private lemma real_quadratic_natDegree (a b c : ℝ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c : Polynomial ℝ).natDegree = 2 := by
  have hdeg2 : (Polynomial.C a * Polynomial.X ^ 2 : Polynomial ℝ).degree = (2 : ℕ) :=
    Polynomial.degree_C_mul_X_pow 2 ha
  have hlt : (Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ).degree < (2 : ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_
      (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)))
    calc (Polynomial.C b * Polynomial.X).degree
        ≤ (Polynomial.C b).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
      _ < (2 : ℕ) := by norm_num
  have hEq : Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c =
      Polynomial.C a * Polynomial.X ^ 2 + (Polynomial.C b * Polynomial.X + Polynomial.C c) := by
    ring
  refine Polynomial.natDegree_eq_of_degree_eq_some ?_
  rw [hEq, Polynomial.degree_add_eq_left_of_degree_lt (by rw [hdeg2]; exact hlt), hdeg2]

private lemma real_quadratic_dvd_of_nonreal_root {S : Polynomial ℝ} {z₀ : ℂ}
    (hroot : (S.map (algebraMap ℝ ℂ)).eval z₀ = 0) (him : z₀.im ≠ 0) :
    (Polynomial.X ^ 2 - Polynomial.C (2 * z₀.re) * Polynomial.X +
      Polynomial.C (Complex.normSq z₀)) ∣ S := by
  set G : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (2 * z₀.re) * Polynomial.X +
    Polynomial.C (Complex.normSq z₀)
  have hG_eq : G = Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (-(2 * z₀.re)) * Polynomial.X + Polynomial.C (Complex.normSq z₀) := by
    simp only [G, map_one, one_mul, map_neg, neg_mul]; ring
  have hG_deg : G.natDegree = 2 := by
    rw [hG_eq]; exact real_quadratic_natDegree 1 (-(2 * z₀.re)) (Complex.normSq z₀) one_ne_zero
  have hG_monic : G.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hG_deg]
    simp [G]
  have hGz : (G.map (algebraMap ℝ ℂ)).eval z₀ = 0 := by
    simp only [G, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Complex.coe_algebraMap]
    apply Complex.ext <;> simp [sq, Complex.normSq_apply] <;> ring
  set R : Polynomial ℝ := S %ₘ G
  have hR_lt : R.natDegree < 2 := by
    have hG_ne1 : G ≠ 1 := fun h1 ↦ by rw [h1] at hG_deg; simp at hG_deg
    simpa [hG_deg] using Polynomial.natDegree_modByMonic_lt S hG_monic hG_ne1
  have hR_eq : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
    ext k
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k =>
        have hgt : R.natDegree < k + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hRz : (R.map (algebraMap ℝ ℂ)).eval z₀ = 0 := by
    have hdiv := Polynomial.modByMonic_add_div S G
    have hev := congrArg (fun P : Polynomial ℝ ↦ (P.map (algebraMap ℝ ℂ)).eval z₀) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hGz, zero_mul, add_zero, hroot] at hev
    exact hev
  rw [hR_eq] at hRz
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Complex.coe_algebraMap] at hRz
  have hb : R.coeff 1 = 0 := by
    have h := congrArg Complex.im hRz
    simp at h
    exact h.resolve_right him
  have ha : R.coeff 0 = 0 := by
    have h := congrArg Complex.re hRz
    have h' : R.coeff 0 = 0 := by simpa [hb] using h
    exact h'
  have hR0 : R = 0 := by rw [hR_eq, ha, hb]; simp
  refine ⟨S /ₘ G, ?_⟩
  have hdiv := Polynomial.modByMonic_add_div S G
  simpa [R, hR0] using hdiv.symm

/-- Real-root factorization step for `fejer_riesz_real_palindromic`: given a real nonzero root `r`
of a palindromic polynomial `S` of degree `2d`, produces a degree-2 palindromic factor `F ∣ S`
with `e^{-iφ} F(e^{iφ}) = ‖e^{iφ} - r‖²`. -/
private lemma fejer_riesz_real_root_factor {d : ℕ} {S : Polynomial ℝ}
    (hdeg : S.natDegree ≤ 2 * d) (hpal : reversePoly (2 * d) S = S)
    {r : ℝ} (hr_ne : r ≠ 0) (hSr : S.eval r = 0) :
    ∃ (F g : Polynomial ℝ),
      F.natDegree = 2 ∧
      reversePoly 2 F = F ∧
      F ∣ S ∧
      g.natDegree ≤ 1 ∧
      ∀ φ : ℝ,
        Complex.exp (-((1 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
          (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
        ((‖(g.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 : ℝ) : ℂ) := by
  set F : Polynomial ℝ := Polynomial.C (-r) * Polynomial.X ^ 2 +
    Polynomial.C (r ^ 2 + 1) * Polynomial.X + Polynomial.C (-r)
  set g : Polynomial ℝ := Polynomial.X - Polynomial.C r
  have hF_fac : F = Polynomial.C (-r) * ((Polynomial.X - Polynomial.C r) *
      (Polynomial.X - Polynomial.C r⁻¹)) := by
    have hmul : -r * -(r + r⁻¹) = r ^ 2 + 1 := by field_simp [hr_ne]
    have hconst : -r * (r * r⁻¹) = -r := by field_simp [hr_ne]
    have h1 : Polynomial.C (-r) * ((Polynomial.X - Polynomial.C r) *
        (Polynomial.X - Polynomial.C r⁻¹)) =
        Polynomial.C (-r) * Polynomial.X ^ 2 +
        Polynomial.C (-r * -(r + r⁻¹)) * Polynomial.X +
        Polynomial.C (-r * (r * r⁻¹)) := by
      simp only [map_mul, map_neg, map_add]; ring
    rw [h1, hmul, hconst]
  have hF_deg : F.natDegree = 2 :=
    real_quadratic_natDegree (-r) (r ^ 2 + 1) (-r) (neg_ne_zero.mpr hr_ne)
  have hF_pal : reversePoly 2 F = F := by
    ext k
    rw [coeff_reversePoly]
    by_cases hk : k ≤ 2
    · simp only [hk, ↓reduceIte]
      interval_cases k <;>
        simp only [F, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_C] <;> norm_num
    · simp only [hk, ↓reduceIte]
      symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hFg : ∀ φ : ℝ, Complex.exp (-((1 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
      ((‖(g.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 : ℝ) : ℂ) := by
    intro φ
    set z : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    have hz_mul : star z * z = 1 := by
      simp [z, ← Complex.exp_conj, ← Complex.exp_add]
    have hz_star : star z = Complex.exp (-((1 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) := by
      simp [z, ← Complex.exp_conj]
    have hns : ((‖z - (r : ℂ)‖ ^ 2 : ℝ) : ℂ) = star (z - (r : ℂ)) * (z - (r : ℂ)) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    simp only [F, g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Complex.coe_algebraMap]
    rw [hns, star_sub, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← hz_star]
    push_cast
    linear_combination (-(r : ℂ) * z + (r : ℂ) ^ 2) * hz_mul
  have hFdvd : F ∣ S := by
    rw [hF_fac]
    have hC_unit : IsUnit (Polynomial.C (-r) : Polynomial ℝ) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hr_ne))
    rw [hC_unit.mul_left_dvd]
    rcases Polynomial.dvd_iff_isRoot.mpr hSr with ⟨S₀, hS₀⟩
    by_cases hr1 : r = r⁻¹
    · have hr_sq : r ^ 2 = 1 := by
        have := congrArg (· * r) hr1
        rw [inv_mul_cancel₀ hr_ne] at this; linarith
      have hS'r : (Polynomial.derivative S).eval r = 0 := by
        have hcoeff_sym : ∀ k ≤ 2 * d, S.coeff (2 * d - k) = S.coeff k := fun k hk ↦ by
          have h := congrArg (fun P : Polynomial ℝ ↦ P.coeff k) hpal
          rw [coeff_reversePoly] at h
          simpa [hk] using h
        have hsum : (Polynomial.derivative S).eval r =
            ∑ k ∈ Finset.range (2 * d + 1), (k : ℝ) * S.coeff k * r ^ (k - 1) := by
          have hd_le : (Polynomial.derivative S).natDegree ≤ 2 * d :=
            le_trans (Polynomial.natDegree_derivative_le S) (by omega)
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd_le)]
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
          conv_lhs => rw [Finset.sum_range_succ]
          simp only [Polynomial.coeff_derivative]
          have htop : S.coeff (2 * d + 1) * ((2 * d : ℝ) + 1) * r ^ (2 * d) = 0 := by
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt
              (by omega : S.natDegree < 2 * d + 1)]
          rw [show ((2 * d : ℕ) : ℝ) = (2 * d : ℝ) by push_cast; rfl, htop, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
        have hr_pow : ∀ k : ℕ, k ≤ 2 * d → r ^ (2 * d - k) = r ^ k := fun k hk ↦ by
          have h2 : r ^ (2 * d) = 1 := by rw [pow_mul, hr_sq, one_pow]
          have h3 : r ^ k * r ^ k = 1 := by rw [← mul_pow, ← sq, hr_sq, one_pow]
          calc r ^ (2 * d - k) = r ^ (2 * d - k) * (r ^ k * r ^ k) := by rw [h3, mul_one]
            _ = (r ^ (2 * d - k) * r ^ k) * r ^ k := by ring
            _ = r ^ (2 * d) * r ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
            _ = r ^ k := by rw [h2, one_mul]
        have h2S' : 2 * (r * (Polynomial.derivative S).eval r) = (2 * d : ℝ) * S.eval r := by
          have hr_mul : r * (Polynomial.derivative S).eval r =
              ∑ k ∈ Finset.range (2 * d + 1), (k : ℝ) * S.coeff k * r ^ k := by
            rw [hsum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            cases k with
            | zero => simp
            | succ k => simp [pow_succ]; ring
          have hrefl : ∑ k ∈ Finset.range (2 * d + 1), (k : ℝ) * S.coeff k * r ^ k =
              ∑ k ∈ Finset.range (2 * d + 1),
                ((2 * d - k : ℕ) : ℝ) * S.coeff k * r ^ k := by
            have h1 := Finset.sum_range_reflect
              (fun k ↦ (k : ℝ) * S.coeff k * r ^ k) (2 * d + 1)
            rw [← h1]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            simp only [Nat.add_sub_cancel]
            rw [hcoeff_sym k hk', hr_pow k hk']
          rw [hr_mul, two_mul]
          conv_lhs => rhs; rw [hrefl]
          rw [← Finset.sum_add_distrib,
            Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Nat.cast_sub hk']; push_cast; ring
        rw [hSr, mul_zero] at h2S'
        have hprod0 : r * (Polynomial.derivative S).eval r = 0 := by linarith
        exact (mul_eq_zero.mp hprod0).resolve_left hr_ne
      have hS₀r : S₀.eval r = 0 := by
        have hdS := congrArg (fun P ↦ P.eval r) (congrArg Polynomial.derivative hS₀)
        simp [hS'r] at hdS
        exact hdS.symm
      rcases Polynomial.dvd_iff_isRoot.mpr hS₀r with ⟨S₂, hS₂⟩
      exact ⟨S₂, by rw [hS₀, hS₂, ← hr1]; ring⟩
    · have hSrinv : S.eval r⁻¹ = 0 := by
        have h := eval_reversePoly_real hdeg hr_ne
        rw [hpal, hSr] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hr_ne)
      have hS₀rinv : S₀.eval r⁻¹ = 0 := by
        have h := congrArg (fun P ↦ P.eval r⁻¹) hS₀
        simp only [hSrinv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr (Ne.symm hr1))
      rcases Polynomial.dvd_iff_isRoot.mpr hS₀rinv with ⟨S₂, hS₂⟩
      exact ⟨S₂, by rw [hS₀, hS₂]; ring⟩
  exact ⟨F, g, hF_deg, hF_pal, hFdvd, by simp [g], hFg⟩

/-- Non-real root factorization step for `fejer_riesz_real_palindromic`: given a non-real root `z₀`
of a nonnegative palindromic polynomial `S` of degree `2d` (`S(0) ≠ 0`), produces a degree-4
palindromic factor `F = G * Gtilde ∣ S` with `e^{-2iφ} F(e^{iφ}) = ‖G(e^{iφ})‖²`. -/
private lemma fejer_riesz_nonreal_root_factor {d : ℕ} (hd0 : d ≠ 0) {S : Polynomial ℝ}
    (hS0 : S.coeff 0 ≠ 0) (hS_natDeg : S.natDegree = 2 * d)
    (hpal : reversePoly (2 * d) S = S)
    (hnn : ∀ φ : ℝ, 0 ≤ (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
      (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re)
    {z₀ : ℂ} (hz₀_root : (S.map (algebraMap ℝ ℂ)).eval z₀ = 0)
    (hz₀_ne : z₀ ≠ 0) (hz_im : z₀.im ≠ 0) :
    2 ≤ d ∧ ∃ (F g : Polynomial ℝ),
      F.natDegree = 4 ∧
      reversePoly 4 F = F ∧
      F ∣ S ∧
      g.natDegree ≤ 2 ∧
      ∀ φ : ℝ,
        Complex.exp (-((2 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
          (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
        ((‖(g.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 : ℝ) : ℂ) := by
  set G : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (2 * z₀.re) * Polynomial.X +
    Polynomial.C (Complex.normSq z₀)
  have hG_deg : G.natDegree = 2 := by
    have hEq : G = Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (-(2 * z₀.re)) * Polynomial.X + Polynomial.C (Complex.normSq z₀) := by
      simp only [G, map_one, one_mul, map_neg, neg_mul]; ring
    rw [hEq]; exact real_quadratic_natDegree 1 (-(2 * z₀.re)) (Complex.normSq z₀) one_ne_zero
  rcases real_quadratic_dvd_of_nonreal_root hz₀_root hz_im with ⟨S₀, hS₀⟩
  set Gtilde : Polynomial ℝ := Polynomial.C (Complex.normSq z₀) * Polynomial.X ^ 2 -
    Polynomial.C (2 * z₀.re) * Polynomial.X + 1
  have hns_pos : 0 < Complex.normSq z₀ := Complex.normSq_pos.mpr hz₀_ne
  have hGtilde_deg : Gtilde.natDegree = 2 := by
    have hEq : Gtilde = Polynomial.C (Complex.normSq z₀) * Polynomial.X ^ 2 +
        Polynomial.C (-(2 * z₀.re)) * Polynomial.X + Polynomial.C 1 := by
      simp only [Gtilde, map_one, map_neg, neg_mul]; ring
    rw [hEq]
    exact real_quadratic_natDegree (Complex.normSq z₀) (-(2 * z₀.re)) 1 hns_pos.ne'
  have hGtilde_rev : reversePoly 2 G = Gtilde := by
    ext k
    rw [coeff_reversePoly]
    by_cases hk : k ≤ 2
    · simp only [hk, ↓reduceIte]
      interval_cases k <;>
        simp only [G, Gtilde, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] <;> norm_num
    · simp only [hk, ↓reduceIte]
      symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hS_ne : S ≠ 0 := fun h ↦ by simp [h] at hS0
  have hS₀' : S = G * S₀ := hS₀
  have hGt_dvd : Gtilde ∣ S₀ := by
    by_cases hnorm1 : Complex.normSq z₀ = 1
    · have hG_eq_Gt : Gtilde = G := by simp only [G, Gtilde, hnorm1, map_one, one_mul]
      rw [hG_eq_Gt]
      have hG_ne : G ≠ 0 := fun h ↦ hS_ne (by simp [hS₀', h])
      have hS₀_ne : S₀ ≠ 0 := fun h ↦ hS_ne (by simp [hS₀', h])
      have hdegS₀ : S₀.natDegree ≤ 2 * (d - 1) := by
        have hmul := Polynomial.natDegree_mul hG_ne hS₀_ne
        rw [← hS₀', hS_natDeg, hG_deg] at hmul; omega
      have hpalS₀ : reversePoly (2 * (d - 1)) S₀ = S₀ := by
        have h2d : 2 + 2 * (d - 1) = 2 * d := by omega
        have hmul : G * reversePoly (2 * (d - 1)) S₀ = G * S₀ := by
          calc G * reversePoly (2 * (d - 1)) S₀
              = reversePoly 2 G * reversePoly (2 * (d - 1)) S₀ := by rw [hGtilde_rev, hG_eq_Gt]
            _ = reversePoly (2 + 2 * (d - 1)) (G * S₀) :=
                (reversePoly_mul (le_of_eq hG_deg) hdegS₀).symm
            _ = reversePoly (2 * d) S := by rw [h2d, ← hS₀']
            _ = S := hpal
            _ = G * S₀ := hS₀'
        exact mul_left_cancel₀ hG_ne hmul
      set φ₀ : ℝ := Complex.arg z₀
      have hz_norm1 : ‖z₀‖ = 1 := by rw [Complex.norm_def, hnorm1, Real.sqrt_one]
      have hz₀_exp : Complex.exp (Complex.I * (φ₀ : ℂ)) = z₀ := by
        have h := Complex.norm_mul_exp_arg_mul_I z₀
        rw [hz_norm1, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
      have hcos0 : Real.cos φ₀ = z₀.re := by
        have h := congrArg Complex.re hz₀_exp
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin] at h
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero] at h
        linarith
      have hsin0 : Real.sin φ₀ = z₀.im := by
        have h := congrArg Complex.im hz₀_exp
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin] at h
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at h
        exact h
      set h : ℝ → ℝ := fun φ ↦ (Complex.exp (-((d - 1 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
        (S₀.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re
      have hfactor : ∀ φ : ℝ, 0 ≤ 2 * (Real.cos φ - Real.cos φ₀) * h φ := by
        intro φ
        have hGval : Complex.exp (-(1 : ℂ) * Complex.I * (φ : ℂ)) *
            (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
            ((2 * (Real.cos φ - Real.cos φ₀) : ℝ) : ℂ) := by
          simp only [G, hnorm1, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
            Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
            Polynomial.eval_X, Complex.coe_algebraMap, ← hcos0]
          have he1 : Complex.exp (-(1 : ℂ) * Complex.I * (φ : ℂ)) *
              Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
            rw [← Complex.exp_add]; simp
          have hcos_eq : Complex.exp (Complex.I * (φ : ℂ)) +
              Complex.exp (-(1 : ℂ) * Complex.I * (φ : ℂ)) =
              2 * (Real.cos φ : ℂ) := by
            have h1 : Complex.exp (Complex.I * (φ : ℂ)) =
                (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
              rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
                ← Complex.ofReal_sin]
            have h2 : Complex.exp (-(1 : ℂ) * Complex.I * (φ : ℂ)) =
                (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
              have : -(1 : ℂ) * Complex.I * (φ : ℂ) = (-(φ : ℂ)) * Complex.I := by ring
              rw [this, Complex.exp_mul_I]
              have hc : Complex.cos (-(φ : ℂ)) = (Real.cos φ : ℂ) := by
                rw [Complex.cos_neg, ← Complex.ofReal_cos]
              have hs : Complex.sin (-(φ : ℂ)) = -(Real.sin φ : ℂ) := by
                rw [Complex.sin_neg, ← Complex.ofReal_sin]
              rw [hc, hs]; ring
            rw [h1, h2]; ring
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
            Complex.ofReal_one]
          linear_combination
            (Complex.exp (Complex.I * (φ : ℂ)) - 2 * (Real.cos φ₀ : ℂ)) * he1 + hcos_eq
        have hsplit : Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
            (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
            (Complex.exp (-(1 : ℂ) * Complex.I * (φ : ℂ)) *
              (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))) *
            (Complex.exp (-((d - 1 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
              (S₀.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))) := by
          rw [hS₀, Polynomial.map_mul, Polynomial.eval_mul]
          have hexp : Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) =
              Complex.exp (-(1 : ℂ) * Complex.I * (φ : ℂ)) *
              Complex.exp (-((d - 1 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) := by
            rw [← Complex.exp_add]; congr 1
            have hd1 : (d : ℂ) = 1 + ((d - 1 : ℕ) : ℂ) := by
              exact_mod_cast (Nat.add_sub_of_le (Nat.pos_of_ne_zero hd0)).symm
            rw [hd1]; ring
          rw [hexp]; ring
        have hre := hnn φ
        rw [hsplit, hGval, unitCircle_real_of_palindromic hdegS₀ hpalS₀ φ,
          ← Complex.ofReal_mul, Complex.ofReal_re] at hre
        exact hre
      have hh0 : h φ₀ = 0 := by
        have hh_cont : Continuous h := by
          refine Complex.continuous_re.comp ?_
          have hcexp : Continuous (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
          exact (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).mul
            ((S₀.map (algebraMap ℝ ℂ)).continuous.comp hcexp)
        by_contra hh_ne
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt
          (|h φ₀| / 2) (by positivity)
        have hsin_cont : Continuous (fun ε : ℝ ↦ Real.sin (φ₀ + ε / 2)) :=
          Real.continuous_sin.comp (continuous_const.add (continuous_id.div_const 2))
        obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hsin_cont.continuousAt
          (|Real.sin φ₀| / 2) (by rw [hsin0]; positivity)
        set ε : ℝ := min (δ / 2) (min (η / 2) Real.pi)
        have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) Real.pi_pos)
        have hε_lt_pi : ε / 2 < Real.pi := by
          have : ε ≤ Real.pi := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith [Real.pi_pos]
        have hsin_eps : 0 < Real.sin (ε / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) hε_lt_pi
        have hdiff_plus : Real.cos (φ₀ + ε) - Real.cos φ₀ =
            -2 * Real.sin (φ₀ + ε / 2) * Real.sin (ε / 2) := by
          have h1 : (φ₀ + ε + φ₀) / 2 = φ₀ + ε / 2 := by ring
          have h2 : (φ₀ + ε - φ₀) / 2 = ε / 2 := by ring
          rw [Real.cos_sub_cos, h1, h2]
        have hdiff_minus : Real.cos (φ₀ - ε) - Real.cos φ₀ =
            2 * Real.sin (φ₀ - ε / 2) * Real.sin (ε / 2) := by
          have h1 : (φ₀ - ε + φ₀) / 2 = φ₀ - ε / 2 := by ring
          have h2 : (φ₀ - ε - φ₀) / 2 = -(ε / 2) := by ring
          rw [Real.cos_sub_cos, h1, h2, Real.sin_neg]; ring
        have hdist_p : dist (φ₀ + ε) φ₀ < δ := by
          rw [Real.dist_eq, show φ₀ + ε - φ₀ = ε by ring, abs_of_pos hε_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hdist_m : dist (φ₀ - ε) φ₀ < δ := by
          rw [Real.dist_eq, show φ₀ - ε - φ₀ = -ε by ring, abs_neg, abs_of_pos hε_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hdist_ep : dist ε 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
          exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
        have hdist_em : dist (-ε) 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]
          exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
        have hsp := hη hdist_ep
        have hsm := hη hdist_em
        have hhp := hδ hdist_p
        have hhm := hδ hdist_m
        simp only [Real.dist_eq, zero_div, add_zero, neg_div] at hsp hsm hhp hhm
        have hsm' : |Real.sin (φ₀ - ε / 2) - Real.sin φ₀| < |Real.sin φ₀| / 2 := by
          rwa [sub_eq_add_neg]
        have hf_p := hfactor (φ₀ + ε)
        have hf_m := hfactor (φ₀ - ε)
        rw [hdiff_plus] at hf_p
        rw [hdiff_minus] at hf_m
        rcases lt_or_gt_of_ne (by rwa [← hsin0] at hz_im : Real.sin φ₀ ≠ 0) with hsn | hsp'
        · have h1 : Real.sin (φ₀ + ε / 2) < 0 := by
            rw [abs_of_neg hsn, abs_lt] at hsp; linarith
          have h2 : Real.sin (φ₀ - ε / 2) < 0 := by
            rw [abs_of_neg hsn, abs_lt] at hsm'; linarith
          rcases lt_or_gt_of_ne hh_ne with hhn | hhp'
          · have hhp2 : h (φ₀ + ε) < 0 := by rw [abs_of_neg hhn, abs_lt] at hhp; linarith
            have hpos_c : 0 < 2 * (-2 * Real.sin (φ₀ + ε / 2) * Real.sin (ε / 2)) := by
              have : 0 < -2 * Real.sin (φ₀ + ε / 2) := by linarith
              positivity
            linarith [mul_neg_of_pos_of_neg hpos_c hhp2]
          · have hhm2 : 0 < h (φ₀ - ε) := by rw [abs_of_pos hhp', abs_lt] at hhm; linarith
            have hneg_c : 2 * (2 * Real.sin (φ₀ - ε / 2) * Real.sin (ε / 2)) < 0 := by
              have : 2 * Real.sin (φ₀ - ε / 2) < 0 := by linarith
              have : 2 * Real.sin (φ₀ - ε / 2) * Real.sin (ε / 2) < 0 :=
                mul_neg_of_neg_of_pos this hsin_eps
              linarith
            linarith [mul_neg_of_neg_of_pos hneg_c hhm2]
        · have h1 : 0 < Real.sin (φ₀ + ε / 2) := by
            rw [abs_of_pos hsp', abs_lt] at hsp; linarith
          have h2 : 0 < Real.sin (φ₀ - ε / 2) := by
            rw [abs_of_pos hsp', abs_lt] at hsm'; linarith
          rcases lt_or_gt_of_ne hh_ne with hhn | hhp'
          · have hhm2 : h (φ₀ - ε) < 0 := by rw [abs_of_neg hhn, abs_lt] at hhm; linarith
            have hpos_c : 0 < 2 * (2 * Real.sin (φ₀ - ε / 2) * Real.sin (ε / 2)) := by
              positivity
            linarith [mul_neg_of_pos_of_neg hpos_c hhm2]
          · have hhp2 : 0 < h (φ₀ + ε) := by rw [abs_of_pos hhp', abs_lt] at hhp; linarith
            have hneg_c : 2 * (-2 * Real.sin (φ₀ + ε / 2) * Real.sin (ε / 2)) < 0 := by
              have : 0 < 2 * Real.sin (φ₀ + ε / 2) * Real.sin (ε / 2) := by positivity
              linarith
            linarith [mul_neg_of_neg_of_pos hneg_c hhp2]
      have hS₀z : (S₀.map (algebraMap ℝ ℂ)).eval z₀ = 0 := by
        have hval := unitCircle_real_of_palindromic hdegS₀ hpalS₀ φ₀
        rw [hz₀_exp] at hval
        have hh0' : (Complex.exp (-((d - 1 : ℕ) : ℂ) * Complex.I * (φ₀ : ℂ)) *
            (S₀.map (algebraMap ℝ ℂ)).eval z₀).re = 0 := by
          simpa [h, hz₀_exp] using hh0
        rw [hh0', Complex.ofReal_zero] at hval
        exact (mul_eq_zero.mp hval).resolve_left (Complex.exp_ne_zero _)
      exact real_quadratic_dvd_of_nonreal_root hS₀z hz_im
    · have hSz_inv : (S.map (algebraMap ℝ ℂ)).eval z₀⁻¹ = 0 := by
        have h := eval_reversePoly_complex (le_of_eq hS_natDeg) hz₀_ne
        rw [hpal, hz₀_root] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hz₀_ne)
      have hGz_inv_ne : (G.map (algebraMap ℝ ℂ)).eval z₀⁻¹ ≠ 0 := by
        intro hG0
        have hfac : (G.map (algebraMap ℝ ℂ)).eval z₀⁻¹ =
            (z₀⁻¹ - z₀) * (z₀⁻¹ - star z₀) := by
          simp only [G, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
            Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
            Polynomial.eval_X, Complex.coe_algebraMap]
          have h1 : z₀ + star z₀ = (2 * z₀.re : ℝ) := by
            apply Complex.ext <;> simp; ring
          have h2 : z₀ * star z₀ = (Complex.normSq z₀ : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          linear_combination z₀⁻¹ * h1 - h2
        rw [hfac, mul_eq_zero] at hG0
        rcases hG0 with h1 | h2
        · have heq : z₀⁻¹ = z₀ := sub_eq_zero.mp h1
          have hsq : z₀ * z₀ = 1 := by
            calc z₀ * z₀ = z₀⁻¹ * z₀ := by rw [heq]
              _ = 1 := inv_mul_cancel₀ hz₀_ne
          have hn : Complex.normSq (z₀ * z₀) = 1 := by rw [hsq, map_one]
          rw [map_mul] at hn
          exact hnorm1 (by nlinarith [Complex.normSq_nonneg z₀])
        · have heq : z₀⁻¹ = star z₀ := sub_eq_zero.mp h2
          have hmul : z₀ * star z₀ = 1 := by rw [← heq, mul_inv_cancel₀ hz₀_ne]
          rw [Complex.star_def, Complex.mul_conj] at hmul
          exact hnorm1 (by exact_mod_cast hmul)
      have hS₀z_inv : (S₀.map (algebraMap ℝ ℂ)).eval z₀⁻¹ = 0 := by
        have h := congrArg (fun P : Polynomial ℝ ↦ (P.map (algebraMap ℝ ℂ)).eval z₀⁻¹) hS₀
        rw [hSz_inv, Polynomial.map_mul, Polynomial.eval_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hGz_inv_ne
      have him_inv : z₀⁻¹.im ≠ 0 := by
        rw [Complex.inv_im]
        exact div_ne_zero (neg_ne_zero.mpr hz_im) hns_pos.ne'
      have hdvd_inv := real_quadratic_dvd_of_nonreal_root hS₀z_inv him_inv
      have hGt_eq : Gtilde = Polynomial.C (Complex.normSq z₀) *
          (Polynomial.X ^ 2 - Polynomial.C (2 * z₀⁻¹.re) * Polynomial.X +
            Polynomial.C (Complex.normSq z₀⁻¹)) := by
        have hre_inv : Complex.normSq z₀ * (2 * z₀⁻¹.re) = 2 * z₀.re := by
          rw [Complex.inv_re]; field_simp [hns_pos.ne']
        have hns_inv : Complex.normSq z₀ * Complex.normSq z₀⁻¹ = 1 := by
          rw [map_inv₀, mul_inv_cancel₀ hns_pos.ne']
        simp only [Gtilde, mul_add, mul_sub, ← mul_assoc, ← Polynomial.C_mul, hre_inv,
          hns_inv, map_one]
      rw [hGt_eq]
      exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hns_pos.ne')).mul_left_dvd.mpr
        hdvd_inv
  have hFdvd : G * Gtilde ∣ S := by
    rcases hGt_dvd with ⟨S₂, hS₂⟩
    exact ⟨S₂, by rw [hS₀, hS₂]; ring⟩
  have hF_ne : G * Gtilde ≠ 0 := fun h ↦ by
    rcases hFdvd with ⟨S₂, hS₂⟩; exact hS_ne (by simp [hS₂, h])
  have hG_ne : G ≠ 0 := left_ne_zero_of_mul hF_ne
  have hGt_ne : Gtilde ≠ 0 := right_ne_zero_of_mul hF_ne
  have hF_deg : (G * Gtilde).natDegree = 4 := by
    rw [Polynomial.natDegree_mul hG_ne hGt_ne, hG_deg, hGtilde_deg]
  have hd2 : 2 ≤ d := by
    rcases hFdvd with ⟨S₂, hS₂⟩
    have hS₂_ne : S₂ ≠ 0 := fun h ↦ hS_ne (by simp [hS₂, h])
    have hmul := Polynomial.natDegree_mul hF_ne hS₂_ne
    rw [← hS₂, hS_natDeg, hF_deg] at hmul; omega
  have hF_pal : reversePoly 4 (G * Gtilde) = G * Gtilde := by
    have hrev_Gt : reversePoly 2 Gtilde = G := by
      ext k
      rw [coeff_reversePoly]
      by_cases hk : k ≤ 2
      · simp only [hk, ↓reduceIte]
        interval_cases k <;>
          simp only [G, Gtilde, Polynomial.coeff_add, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] <;> norm_num
      · simp only [hk, ↓reduceIte]
        symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [show (4 : ℕ) = 2 + 2 by norm_num,
      reversePoly_mul (le_of_eq hG_deg) (le_of_eq hGtilde_deg), hGtilde_rev, hrev_Gt, mul_comm]
  have hFg : ∀ φ : ℝ, Complex.exp (-((2 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
      ((G * Gtilde).map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
      ((‖(G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 : ℝ) : ℂ) := by
    intro φ
    set z : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz_star : star z = z⁻¹ := by simp [z, ← Complex.exp_conj, Complex.exp_neg]
    have hGt_eval : Complex.exp (-((2 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
        (Gtilde.map (algebraMap ℝ ℂ)).eval z = star ((G.map (algebraMap ℝ ℂ)).eval z) := by
      have hrev := eval_reversePoly_complex (le_of_eq hG_deg) hz_ne
      rw [hGtilde_rev] at hrev
      have he2 : Complex.exp (-((2 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) * z ^ 2 = 1 := by
        simp only [z, ← Complex.exp_nat_mul, ← Complex.exp_add]
        have : -((2 : ℕ) : ℂ) * Complex.I * (φ : ℂ) + (2 : ℕ) * (Complex.I * (φ : ℂ)) = 0 := by
          push_cast; ring
        rw [this, Complex.exp_zero]
      rw [hrev, ← mul_assoc, he2, one_mul, ← hz_star, ← star_eval_map_real]
    rw [Polynomial.map_mul, Polynomial.eval_mul, mul_comm ((G.map _).eval z), ← mul_assoc,
      hGt_eval, Complex.star_def, Complex.conj_mul']
    push_cast; rfl
  exact ⟨hd2, G * Gtilde, G, hF_deg, hF_pal, hFdvd, le_of_eq hG_deg, hFg⟩

/-- Nonnegativity transfer across a palindromic square factor `F ∣ S` on the unit circle. -/
private lemma fejer_riesz_quotient_nonneg {d m : ℕ} (hmd : m ≤ d) {S F g S₁ : Polynomial ℝ}
    (hF_ne : F ≠ 0) (hS_eq : S = F * S₁)
    (hdegS₁ : S₁.natDegree ≤ 2 * (d - m)) (hpalS₁ : reversePoly (2 * (d - m)) S₁ = S₁)
    (hnn : ∀ φ : ℝ, 0 ≤ (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
      (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re)
    (hFg : ∀ φ : ℝ, Complex.exp (-(m : ℂ) * Complex.I * (φ : ℂ)) *
      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
      ((‖(g.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 : ℝ) : ℂ)) :
    (∀ φ : ℝ,
      (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
        (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re =
      ‖(g.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 *
        (Complex.exp (-((d - m : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
          (S₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re) ∧
    (∀ φ : ℝ, 0 ≤ (Complex.exp (-((d - m : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
      (S₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re) := by
  have hprod_re : ∀ φ : ℝ,
      (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
        (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re =
      ‖(g.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 *
        (Complex.exp (-((d - m : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
          (S₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re := by
    intro φ
    have hsplit : Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
        (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
        (Complex.exp (-(m : ℂ) * Complex.I * (φ : ℂ)) *
          (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))) *
        (Complex.exp (-((d - m : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
          (S₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))) := by
      rw [hS_eq, Polynomial.map_mul, Polynomial.eval_mul]
      have hexp : Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) =
          Complex.exp (-(m : ℂ) * Complex.I * (φ : ℂ)) *
          Complex.exp (-((d - m : ℕ) : ℂ) * Complex.I * (φ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        have hdm : (d : ℂ) = (m : ℂ) + ((d - m : ℕ) : ℂ) := by
          exact_mod_cast (Nat.add_sub_of_le hmd).symm
        rw [hdm]; ring
      rw [hexp]; ring
    conv_lhs =>
      rw [hsplit, hFg φ, unitCircle_real_of_palindromic hdegS₁ hpalS₁ φ, ← Complex.ofReal_mul,
        Complex.ofReal_re]
  refine ⟨hprod_re, ?_⟩
  set h : ℝ → ℝ := fun φ ↦ (Complex.exp (-((d - m : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
    (S₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re
  have hh_cont : Continuous h := by
    refine Complex.continuous_re.comp ?_
    have hcexp : Continuous (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul
      ((S₁.map (algebraMap ℝ ℂ)).continuous.comp hcexp)
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hF0 : ∀ φ : ℝ,
        (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) = 0 := by
      intro φ
      have h1 := hFg φ
      simp only [hg0, Polynomial.map_zero, Polynomial.eval_zero, norm_zero, sq, mul_zero,
        Complex.ofReal_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
    have hFC_ne : F.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hF_ne
    set M : ℕ := (F.map (algebraMap ℝ ℂ)).natDegree + 1
    let f : ℕ → ℂ := fun k ↦
      Complex.exp (Complex.I * Complex.ofReal (((k : ℝ) / (M : ℝ)) * Real.pi))
    have hf_inj : Set.InjOn f (Finset.range M : Set ℕ) := by
      intro a ha b hb hab
      have ha' : (a : ℝ) < M := by exact_mod_cast Finset.mem_range.mp ha
      have hb' : (b : ℝ) < M := by exact_mod_cast Finset.mem_range.mp hb
      have hpos : (0 : ℝ) < M := by positivity
      have hdiff : |((a : ℝ) / (M : ℝ)) * Real.pi - ((b : ℝ) / (M : ℝ)) * Real.pi| <
          2 * Real.pi := by
        rw [← sub_mul, abs_mul, abs_of_pos Real.pi_pos, ← sub_div, abs_div, abs_of_pos hpos]
        have hab_lt : |(a : ℝ) - (b : ℝ)| < M := by
          rw [abs_lt]; constructor <;>
            linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
        have hd1 : |(a : ℝ) - (b : ℝ)| / (M : ℝ) < 1 := (div_lt_one hpos).mpr hab_lt
        nlinarith [Real.pi_pos]
      have harg := exp_I_injOn_small hdiff hab
      have hdiv : (a : ℝ) / (M : ℝ) = (b : ℝ) / (M : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero harg
      have hEq : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hpos.ne').mp hdiv
      exact_mod_cast hEq
    have hsub : (Finset.range M).image f ⊆ (F.map (algebraMap ℝ ℂ)).roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hFC_ne, Polynomial.IsRoot.def]
      exact hF0 _
    have hle := le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_range] at hle
    omega
  intro φ
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt (-h φ / 2)
    (by linarith)
  set N : ℕ := (g.map (algebraMap ℝ ℂ)).natDegree + 1
  set step : ℝ := min (δ / 2) Real.pi
  have hstep_pos : 0 < step := lt_min (by linarith) Real.pi_pos
  have hstep_le_pi : step ≤ Real.pi := min_le_right _ _
  have hnotall : ∃ k ∈ Finset.range (N + 1),
      (g.map (algebraMap ℝ ℂ)).eval
        (Complex.exp (Complex.I * Complex.ofReal (φ + ((k : ℝ) / (N + 1 : ℝ)) * step))) ≠ 0 := by
    by_contra hall
    push Not at hall
    let pts : ℕ → ℂ := fun k ↦
      Complex.exp (Complex.I * Complex.ofReal (φ + ((k : ℝ) / (N + 1 : ℝ)) * step))
    have hinj : Set.InjOn pts (Finset.range (N + 1) : Set ℕ) := by
      intro a ha b hb hab
      have ha' : (a : ℝ) < N + 1 := by exact_mod_cast Finset.mem_range.mp ha
      have hb' : (b : ℝ) < N + 1 := by exact_mod_cast Finset.mem_range.mp hb
      have hpos : (0 : ℝ) < N + 1 := by positivity
      have hdiff : |(φ + ((a : ℝ) / (N + 1 : ℝ)) * step) -
          (φ + ((b : ℝ) / (N + 1 : ℝ)) * step)| < 2 * Real.pi := by
        rw [show (φ + ((a : ℝ) / (N + 1 : ℝ)) * step) - (φ + ((b : ℝ) / (N + 1 : ℝ)) * step) =
          (((a : ℝ) - (b : ℝ)) / (N + 1 : ℝ)) * step by ring, abs_mul, abs_of_pos hstep_pos,
          abs_div, abs_of_pos hpos]
        have hab_lt : |(a : ℝ) - (b : ℝ)| < N + 1 := by
          rw [abs_lt]; constructor <;>
            linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
        have hd1 : |(a : ℝ) - (b : ℝ)| / (N + 1 : ℝ) < 1 := (div_lt_one hpos).mpr hab_lt
        nlinarith [Real.pi_pos]
      have harg := exp_I_injOn_small hdiff hab
      have hmul : ((a : ℝ) / (N + 1 : ℝ)) * step = ((b : ℝ) / (N + 1 : ℝ)) * step := by linarith
      have hdiv : (a : ℝ) / (N + 1 : ℝ) = (b : ℝ) / (N + 1 : ℝ) :=
        mul_right_cancel₀ hstep_pos.ne' hmul
      have hEq : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hpos.ne').mp hdiv
      exact_mod_cast hEq
    have hgC_ne : g.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hg_ne
    have hsub : (Finset.range (N + 1)).image pts ⊆
        (g.map (algebraMap ℝ ℂ)).roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hgC_ne, Polynomial.IsRoot.def]
      exact hall k hk
    have hle := le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
    omega
  rcases hnotall with ⟨k, hk, hgk_ne⟩
  set φ' : ℝ := φ + ((k : ℝ) / (N + 1 : ℝ)) * step
  have hdist : dist φ' φ < δ := by
    rw [Real.dist_eq, show φ' - φ = ((k : ℝ) / (N + 1 : ℝ)) * step by ring]
    have hk' : (k : ℝ) < N + 1 := by exact_mod_cast Finset.mem_range.mp hk
    have hpos : (0 : ℝ) < N + 1 := by positivity
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg k) hpos.le) hstep_pos.le)]
    have hd1 : (k : ℝ) / (N + 1 : ℝ) < 1 := (div_lt_one hpos).mpr hk'
    have hstep_le : step ≤ δ / 2 := min_le_left _ _
    nlinarith
  have hh_neg : h φ' < 0 := by
    have h1 := hδ hdist
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hprod_neg : ‖(g.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ' : ℂ)))‖ ^ 2 *
      h φ' < 0 :=
    mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hgk_ne) 2) hh_neg
  have hprod_nn : 0 ≤ ‖(g.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ' : ℂ)))‖ ^ 2 *
      h φ' := by
    rw [← hprod_re φ']; exact hnn φ'
  linarith

/-- **Real palindromic Fejér–Riesz theorem**:
Every real palindromic polynomial `S ∈ ℝ[X]` of degree `≤ 2d` that is nonnegative on the unit
circle (`e^{-idφ} S(e^{iφ}) ≥ 0` for all `φ : ℝ`) admits a real polynomial `q ∈ ℝ[X]` of degree
`≤ d` such that `‖q(e^{iφ})‖² = (e^{-idφ} S(e^{iφ})).re` for all `φ : ℝ`. -/
theorem fejer_riesz_real_palindromic :
    ∀ (d : ℕ) (S : Polynomial ℝ),
      S.natDegree ≤ 2 * d →
      reversePoly (2 * d) S = S →
      (∀ φ : ℝ, 0 ≤ (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
        (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re) →
      ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
        ∀ φ : ℝ,
          ‖(q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 =
            (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
              (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro S hdeg hpal hnn
    by_cases hd0 : d = 0
    · subst hd0
      set c : ℝ := S.coeff 0
      have hS_const : S = Polynomial.C c :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      have hc0 : 0 ≤ c := by
        have h := hnn 0
        rw [hS_const] at h
        simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
          Polynomial.map_C, Polynomial.eval_C, Complex.coe_algebraMap, Complex.ofReal_re] at h
        exact h
      refine ⟨Polynomial.C (Real.sqrt c), by simp, fun φ ↦ ?_⟩
      rw [hS_const]
      simp only [Polynomial.map_C, Polynomial.eval_C, Complex.coe_algebraMap,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc0,
        Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_re]
    · by_cases hS0 : S.coeff 0 = 0
      · -- Case 1: `0` is a root of `S`, so `S = X * S₁` with `S₁` palindromic of degree `≤ 2(d-1)`
        rcases Polynomial.X_dvd_iff.mpr hS0 with ⟨S₁, hS_eq⟩
        have htop0 : S.coeff (2 * d) = 0 := by
          have h := congrArg (fun P : Polynomial ℝ ↦ P.coeff (2 * d)) hpal.symm
          rw [coeff_reversePoly] at h
          simpa [hS0] using h
        have hdegS₁ : S₁.natDegree ≤ 2 * (d - 1) := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
          have h1 : S.coeff (k + 1) = S₁.coeff k := by rw [hS_eq, Polynomial.coeff_X_mul]
          rw [← h1]
          by_cases hk' : k + 1 = 2 * d
          · rw [hk', htop0]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hpalS₁ : reversePoly (2 * (d - 1)) S₁ = S₁ := by
          have hrevX : reversePoly 2 Polynomial.X = Polynomial.X := by
            ext k
            rw [coeff_reversePoly]
            by_cases hk : k ≤ 2
            · simp only [hk, ↓reduceIte]
              interval_cases k <;> simp [Polynomial.coeff_X]
            · simp only [hk, ↓reduceIte]
              symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simp; omega)
          have hmul : Polynomial.X * reversePoly (2 * (d - 1)) S₁ = Polynomial.X * S₁ := by
            have h2d : 2 + 2 * (d - 1) = 2 * d := by omega
            calc Polynomial.X * reversePoly (2 * (d - 1)) S₁
                = reversePoly 2 Polynomial.X * reversePoly (2 * (d - 1)) S₁ := by rw [hrevX]
              _ = reversePoly (2 + 2 * (d - 1)) (Polynomial.X * S₁) :=
                  (reversePoly_mul (by simp) hdegS₁).symm
              _ = reversePoly (2 * d) S := by rw [h2d, ← hS_eq]
              _ = S := hpal
              _ = Polynomial.X * S₁ := hS_eq
          exact mul_left_cancel₀ Polynomial.X_ne_zero hmul
        have hshift_eval : ∀ φ : ℝ,
            Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
              (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
            Complex.exp (-((d - 1 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
              (S₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) := fun φ ↦ by
          rw [hS_eq, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul,
            Polynomial.eval_X, ← mul_assoc, ← Complex.exp_add]
          congr 2
          have hd1 : (d : ℂ) = ((d - 1 : ℕ) : ℂ) + 1 := by
            exact_mod_cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)).symm
          rw [hd1]; ring
        have hnnS₁ : ∀ φ : ℝ, 0 ≤ (Complex.exp (-((d - 1 : ℕ) : ℂ) * Complex.I * (φ : ℂ)) *
            (S₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re := fun φ ↦ by
          rw [← hshift_eval φ]; exact hnn φ
        obtain ⟨q, hq_deg, hq_eq⟩ := ih (d - 1) (by omega) S₁ hdegS₁ hpalS₁ hnnS₁
        exact ⟨q, by omega, fun φ ↦ by rw [hq_eq φ, hshift_eval φ]⟩
      · -- Case 2: `S.coeff 0 ≠ 0`, so `S.natDegree = 2 * d ≥ 2` and `S_ℂ` has a nonzero root `z₀`
        have hS_top_ne : S.coeff (2 * d) ≠ 0 := by
          have h := congrArg (fun P : Polynomial ℝ ↦ P.coeff (2 * d)) hpal.symm
          rw [coeff_reversePoly] at h
          simp only [le_refl, ↓reduceIte, Nat.sub_self] at h
          exact h ▸ hS0
        have hS_natDeg : S.natDegree = 2 * d :=
          le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hS_top_ne)
        have hSC_deg : (S.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
          have hnd : (S.map (algebraMap ℝ ℂ)).natDegree = 2 * d := by
            rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hS_natDeg]
          intro h0
          have : (S.map (algebraMap ℝ ℂ)).natDegree = 0 :=
            Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
          omega
        obtain ⟨z₀, hz₀_root⟩ := IsAlgClosed.exists_root (S.map (algebraMap ℝ ℂ)) hSC_deg
        have hz₀_ne : z₀ ≠ 0 := by
          intro h0; subst h0
          rw [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_at_zero] at hz₀_root
          simp only [Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hz₀_root
          exact hS0 hz₀_root
        have hfactor_step : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ d) (F g : Polynomial ℝ),
            F.natDegree = 2 * m →
            reversePoly (2 * m) F = F →
            F ∣ S →
            g.natDegree ≤ m →
            (∀ φ : ℝ, Complex.exp (-(m : ℂ) * Complex.I * (φ : ℂ)) *
              (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
              ((‖(g.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 : ℝ) : ℂ)) →
            ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
              ∀ φ : ℝ,
                ‖(q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 =
                  (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
                    (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re := by
          intro m hm1 hmd F g hF_deg hF_pal hFdvd hg_deg hFg
          rcases hFdvd with ⟨S₁, hS_eq⟩
          have hS_ne : S ≠ 0 := fun h ↦ by simp [h] at hS0
          have hF_ne : F ≠ 0 := fun h ↦ hS_ne (by simp [hS_eq, h])
          have hS₁_ne : S₁ ≠ 0 := fun h ↦ hS_ne (by simp [hS_eq, h])
          have hdegS₁ : S₁.natDegree ≤ 2 * (d - m) := by
            have hmul := Polynomial.natDegree_mul hF_ne hS₁_ne
            rw [← hS_eq, hS_natDeg, hF_deg] at hmul; omega
          have hpalS₁ : reversePoly (2 * (d - m)) S₁ = S₁ := by
            have h2d : 2 * m + 2 * (d - m) = 2 * d := by omega
            have hmul : F * reversePoly (2 * (d - m)) S₁ = F * S₁ := by
              calc F * reversePoly (2 * (d - m)) S₁
                  = reversePoly (2 * m) F * reversePoly (2 * (d - m)) S₁ := by rw [hF_pal]
                _ = reversePoly (2 * m + 2 * (d - m)) (F * S₁) :=
                    (reversePoly_mul (le_of_eq hF_deg) hdegS₁).symm
                _ = reversePoly (2 * d) S := by rw [h2d, ← hS_eq]
                _ = S := hpal
                _ = F * S₁ := hS_eq
            exact mul_left_cancel₀ hF_ne hmul
          obtain ⟨hprod_re, hnnS₁⟩ :=
            fejer_riesz_quotient_nonneg hmd hF_ne hS_eq hdegS₁ hpalS₁ hnn hFg
          obtain ⟨q₁, hq₁_deg, hq₁_eq⟩ := ih (d - m) (by omega) S₁ hdegS₁ hpalS₁ hnnS₁
          refine ⟨g * q₁, le_trans Polynomial.natDegree_mul_le (by omega), fun φ ↦ ?_⟩
          rw [Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow, hq₁_eq φ, hprod_re φ]
        by_cases hz_im : z₀.im = 0
        · set r : ℝ := z₀.re
          have hz_eq : z₀ = (r : ℂ) := Complex.ext rfl (by simp [hz_im])
          have hr_ne : r ≠ 0 := fun h ↦ hz₀_ne (by rw [hz_eq, h, Complex.ofReal_zero])
          have hSr : S.eval r = 0 := by
            rw [Polynomial.IsRoot.def, hz_eq, eval_map_real_pt] at hz₀_root
            exact_mod_cast hz₀_root
          obtain ⟨F, g, hF_deg, hF_pal, hFdvd, hg_deg, hFg⟩ :=
            fejer_riesz_real_root_factor hdeg hpal hr_ne hSr
          exact hfactor_step 1 le_rfl (Nat.pos_of_ne_zero hd0) F g hF_deg hF_pal hFdvd hg_deg hFg
        · obtain ⟨hd2, F, g, hF_deg, hF_pal, hFdvd, hg_deg, hFg⟩ :=
            fejer_riesz_nonreal_root_factor hd0 hS0 hS_natDeg hpal hnn hz₀_root hz₀_ne hz_im
          exact hfactor_step 2 (by omega) hd2 F g hF_deg hF_pal hFdvd hg_deg hFg

end FejerRiesz

end Papers.arxiv_2509_16777
