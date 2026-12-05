module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Krylov Polynomials and
   Quantum Query Complexity", arXiv:2510.11786, https://arxiv.org/abs/2510.11786. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11786.QueryDuality
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# State-Aware HHL: Chebyshev Approximation Bounds for Matrix Inversion

This module formalizes Subsection 4.1 (`subsec:state-aware-hhl`, `main.tex:592-614`) of
Kiran Adhikari, *Krylov Polynomials and Quantum Query Complexity* (`arXiv:2510.11786`):

* Explicit degree-`d` Chebyshev approximation of `1/x` on positive intervals `[a, b]` (`0 < a < b`),
  yielding the sharp `O(√κ_eff log(2/(aε)))` (hence also `O(κ_eff log(2/(aε)))`) upper bound for
  every probability spectral measure supported on `[a, b]`.
* Explicit odd Chebyshev approximation on two-sided symmetric spectra `[-b, -a] ∪ [a, b]`,
  yielding the `O(κ_eff log(2b/(a²ε)))` upper bound (`main.tex:608`).
* Matching Chebyshev-measure `L²` lower bounds (`Ω(√κ_eff log(1/ε))` on `[a, b]` and
  `Ω(κ_eff log(1/ε))` on `[-b, -a] ∪ [a, b]`), together with a point-spectrum counterexample
  showing support inclusion `S_b ⊆ [a, b]` alone does not force `Ω(κ_eff log(1/ε))`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Polynomial TauCeti
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2510_11786

section StateAwareHHL

/-- Effective condition number `κ_eff = λ_max / λ_min` (`main.tex:610`). -/
def effCondNumber (a b : ℝ) : ℝ := b / a

/-- Reciprocal target function `x ↦ (x⁻¹ : ℂ)` for HHL (`main.tex:596`). -/
def invTarget : ℝ → ℂ := fun x ↦ ((x⁻¹ : ℝ) : ℂ)

/-- Chebyshev decay ratio `r(a, b) = (√(b/a) - 1) / (√(b/a) + 1) ∈ (0, 1)` for `0 < a < b`. -/
def chebRatio (a b : ℝ) : ℝ :=
  (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)

theorem chebRatio_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < chebRatio a b := by
  unfold chebRatio
  have h1 : 1 < b / a := (one_lt_div ha).mpr hab
  have hsq : 1 < Real.sqrt (b / a) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h1
  exact div_pos (by linarith) (by linarith)

theorem chebRatio_lt_one (a b : ℝ) : chebRatio a b < 1 := by
  unfold chebRatio
  have hpos : 0 < Real.sqrt (b / a) + 1 := by positivity
  rw [div_lt_one hpos]
  linarith

/-- Explicit degree-`d` Chebyshev polynomial approximating `1 / x` on `[a, b]` (`0 < a < b`):
`p_d(x) = (1 / √(ab)) * (1 + 2 ∑_{k=1}^d r^k T_k((b + a - 2x) / (b - a)))`. -/
def chebyshevInvPoly (a b : ℝ) (d : ℕ) : ℝ[X] :=
  Polynomial.C ((Real.sqrt (a * b))⁻¹) *
    (1 + ∑ k ∈ Finset.Icc 1 d,
      Polynomial.C (2 * (chebRatio a b) ^ k) *
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp
          (Polynomial.C ((b + a) / (b - a)) - Polynomial.C (2 / (b - a)) * Polynomial.X))

/-- `chebyshevInvPoly a b d` has degree at most `d`. -/
theorem natDegree_chebyshevInvPoly_le (a b : ℝ) (d : ℕ) :
    (chebyshevInvPoly a b d).natDegree ≤ d := by
  unfold chebyshevInvPoly
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_comp_le.trans ?_
  have hT : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree ≤ k := by
    rw [Polynomial.Chebyshev.natDegree_T]; simp
  have hlin : (Polynomial.C ((b +
    a) / (b - a)) - Polynomial.C (2 / (b - a)) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  calc (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree *
        (Polynomial.C ((b + a) / (b - a)) - Polynomial.C (2 / (b - a)) * Polynomial.X).natDegree
      ≤ k * 1 := Nat.mul_le_mul hT hlin
    _ = k := mul_one k
    _ ≤ d := hkd

/-- Finite Poisson-kernel identity for `r ∈ (0, 1)` and `θ ∈ ℝ`:
`|(1 - r²) / (1 - 2r cos θ + r²) - (1 + 2 ∑_{k=1}^d r^k cos(kθ))| ≤ 2 r^{d+1} / (1 - r)`. -/
private theorem abs_poisson_sub_partial_sum_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (θ : ℝ) (d : ℕ) :
    |(1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) -
      (1 + ∑ k ∈ Finset.Icc 1 d, 2 * r ^ k * Real.cos ((k : ℝ) * θ))| ≤
      2 * r ^ (d + 1) / (1 - r) := by
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ = r := by
    simp [z, Complex.norm_exp_I_mul_ofReal, abs_of_pos hr0]
  have hz_ne : z ≠ 1 := by
    intro h
    have : ‖z‖ = 1 := by rw [h]; simp
    linarith
  have h1mz_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  -- Geometric sum: `1 + 2 ∑_{k=1}^d z^k = (1 + z) / (1 - z) - 2 z^{d+1} / (1 - z)`.
  have hgeom : (1 : ℂ) + 2 * ∑ k ∈ Finset.Icc 1 d, z ^ k =
      (1 + z) / (1 - z) - 2 * z ^ (d + 1) / (1 - z) := by
    have hsum : ∑ k ∈ Finset.range (d + 1), z ^ k = (z ^ (d + 1) - 1) / (z - 1) :=
      geom_sum_eq hz_ne (d + 1)
    have hsplit : ∑ k ∈ Finset.range (d + 1), z ^ k = 1 + ∑ k ∈ Finset.Icc 1 d, z ^ k := by
      have hrange : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp
    have h1 : ∑ k ∈ Finset.Icc 1 d, z ^ k = (1 - z ^ (d + 1)) / (1 - z) - 1 := by
      have hdiv : (z ^ (d + 1) - 1) / (z - 1) = (1 - z ^ (d + 1)) / (1 - z) := by
        rw [← neg_sub (1 : ℂ) (z ^ (d + 1)), ← neg_sub (1 : ℂ) z, neg_div_neg_eq]
      rw [hdiv] at hsum
      linear_combination hsum - hsplit
    rw [h1]
    field_simp [h1mz_ne]
    ring
  -- Compute real parts of both sides.
  have hre_lhs : ((1 : ℂ) + 2 * ∑ k ∈ Finset.Icc 1 d, z ^ k).re =
      1 + ∑ k ∈ Finset.Icc 1 d, 2 * r ^ k * Real.cos ((k : ℝ) * θ) := by
    rw [Complex.add_re, Complex.one_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk : z ^ k = ((r ^ k : ℝ) : ℂ) *
        Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      simp only [z, mul_pow, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    rw [hzk, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre_pois : ((1 + z) / (1 - z)).re = (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
    have hz_re : z.re = r * Real.cos θ := by
      rw [show z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [z, mul_comm],
        Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hz_im : z.im = r * Real.sin θ := by
      rw [show z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [z, mul_comm],
        Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnsq : Complex.normSq (1 - z) = 1 - 2 * r * Real.cos θ + r ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        hz_re, hz_im, zero_sub]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [Complex.div_re, hnsq]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, zero_add, zero_sub, hz_re, hz_im]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hnum : (1 + r * Real.cos θ) * (1 - r * Real.cos θ) + r * Real.sin θ * -(r * Real.sin θ) =
        1 - r ^ 2 := by nlinarith
    rw [← add_div, hnum]
  have hdiff : (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) -
      (1 + ∑ k ∈ Finset.Icc 1 d, 2 * r ^ k * Real.cos ((k : ℝ) * θ)) =
      (2 * z ^ (d + 1) / (1 - z)).re := by
    rw [← hre_pois, ← hre_lhs, hgeom, Complex.sub_re]
    ring
  rw [hdiff]
  have hnorm_ge : 1 - r ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    simp [hz_norm] at this
    linarith
  calc |(2 * z ^ (d + 1) / (1 - z)).re|
      ≤ ‖2 * z ^ (d + 1) / (1 - z)‖ := Complex.abs_re_le_norm _
    _ = 2 * r ^ (d + 1) / ‖1 - z‖ := by
        rw [norm_div, norm_mul, norm_pow, hz_norm]; norm_num
    _ ≤ 2 * r ^ (d + 1) / (1 - r) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hnorm_ge

/-- Pointwise uniform error bound of `chebyshevInvPoly a b d` for `1 / x` on `[a, b]`
(`0 < a < b`): `|x⁻¹ - p_d(x)| ≤ (2 / a) * r(a, b)^{d+1}`. -/
theorem abs_inv_sub_chebyshevInvPoly_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |x⁻¹ - (chebyshevInvPoly a b d).eval x| ≤ (2 / a) * (chebRatio a b) ^ (d + 1) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  set r := chebRatio a b
  have hr0 : 0 < r := chebRatio_pos ha hab
  have hr1 : r < 1 := chebRatio_lt_one a b
  set t : ℝ := (b + a - 2 * x) / (b - a)
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · rw [le_div_iff₀ hba]; linarith [hx.2]
    · rw [div_le_iff₀ hba]; linarith [hx.1]
  set θ : ℝ := Real.arccos t
  have hcos : Real.cos θ = t := Real.cos_arccos ht_mem.1 ht_mem.2
  -- Algebraic identity: `x⁻¹ = (√(ab))⁻¹ * ((1 - r²) / (1 - 2r cos θ + r²))`.
  have hsq_pos : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  have hsq_sq : Real.sqrt (b / a) ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb.le ha.le)
  have hden1 : Real.sqrt (b / a) + 1 ≠ 0 := by linarith
  have hsq_ab : Real.sqrt (a * b) = a * Real.sqrt (b / a) := by
    have hmul : a ^ 2 * (b / a) = a * b := by field_simp [ha.ne']
    rw [← hmul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hinv_eq : x⁻¹ = (Real.sqrt (a * b))⁻¹ *
      ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) := by
    rw [hcos, hsq_ab]
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : 1 - r ^ 2 = 4 * Real.sqrt (b / a) / (Real.sqrt (b / a) + 1) ^ 2 := by
      dsimp [r, chebRatio]; field_simp [hden1]; ring
    have h2 : 1 - 2 * r * t + r ^ 2 =
        4 * x / (a * (Real.sqrt (b / a) + 1) ^ 2) := by
      dsimp [r, chebRatio, t]
      set s := Real.sqrt (b / a)
      have hb_eq : b = a * s ^ 2 := by rw [hsq_sq]; field_simp [ha.ne']
      field_simp [hden1, hba.ne', ha.ne']
      rw [hb_eq]; ring
    rw [h1, h2]
    field_simp [ha.ne', hsq_pos.ne', hx_pos.ne', hden1]
  -- Evaluate `chebyshevInvPoly a b d` at `x`.
  have heval : (chebyshevInvPoly a b d).eval x = (Real.sqrt (a * b))⁻¹ *
      (1 + ∑ k ∈ Finset.Icc 1 d, 2 * r ^ k * Real.cos ((k : ℝ) * θ)) := by
    unfold chebyshevInvPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : (b + a) / (b - a) - 2 / (b - a) * x = Real.cos θ := by
      rw [hcos]; dsimp [t]; ring
    rw [harg]
    have hT := Polynomial.Chebyshev.T_real_cos (n := (k : ℤ)) (θ := θ)
    simp only [Int.cast_natCast] at hT
    rw [hT]
  rw [hinv_eq, heval, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos ha hb)))]
  have hpois := abs_poisson_sub_partial_sum_le hr0 hr1 θ d
  have h1mr : 1 - r = 2 / (Real.sqrt (b / a) + 1) := by
    dsimp [r, chebRatio]; field_simp [hden1]; ring
  calc (Real.sqrt (a * b))⁻¹ *
        |(1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) -
          (1 + ∑ k ∈ Finset.Icc 1 d, 2 * r ^ k * Real.cos ((k : ℝ) * θ))|
      ≤ (Real.sqrt (a * b))⁻¹ * (2 * r ^ (d + 1) / (1 - r)) := by
          gcongr
    _ = ((Real.sqrt (b / a) + 1) / (a * Real.sqrt (b / a))) * r ^ (d + 1) := by
          rw [hsq_ab, h1mr]; field_simp [ha.ne', hsq_pos.ne', hden1]
    _ ≤ (2 / a) * r ^ (d + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le _)
          rw [div_le_div_iff₀ (mul_pos ha hsq_pos) ha]
          have h1 : 1 < Real.sqrt (b / a) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div ha).mpr hab)
          nlinarith

/-- State-aware HHL upper bound on a positive interval `[a, b]` (`0 < a < b`, `main.tex:604-610`):
for ANY probability measure `μ` supported on `[a, b]` and `0 < ε`,
`n_μ(1/x, ε) ≤ ⌈((√κ_eff + 1) / 2) * log(2 / (a * ε))⌉` (sharpening `O(κ_eff log(1/ε))` to
`O(√κ_eff log(1/ε))` on positive spectra). -/
theorem stateAwareHHL_posInterval_upper_sqrt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b ε : ℝ} (ha : 0 < a) (hab : a < b) (hε : 0 < ε)
    (hsupp : μ (Set.Icc a b)ᶜ = 0) :
    stateAwareDegree μ invTarget ε ≤
      (Nat.ceil (((Real.sqrt (effCondNumber a b) + 1) / 2) * Real.log (2 / (a * ε))) : ℕ∞) := by
  set d := Nat.ceil (((Real.sqrt (effCondNumber a b) + 1) / 2) * Real.log (2 / (a * ε)))
  set pC : ℂ[X] := (chebyshevInvPoly a b d).map (algebraMap ℝ ℂ)
  rw [stateAwareDegree_eq_sInf_of_eq μ invTarget ε _ (fun _ ↦ rfl)]
  refine csInf_le (OrderBot.bddBelow _) ⟨d, rfl, pC,
    (Polynomial.natDegree_map_le).trans (natDegree_chebyshevInvPoly_le a b d), ?_⟩
  -- Show `(2 / a) * r^(d+1) ≤ ε`.
  set r := chebRatio a b
  have hr0 : 0 < r := chebRatio_pos ha hab
  have hsq_pos : 0 < Real.sqrt (effCondNumber a b) :=
    Real.sqrt_pos.mpr (div_pos (ha.trans hab) ha)
  have hden : Real.sqrt (b / a) + 1 ≠ 0 := by
    have : 0 ≤ Real.sqrt (b / a) := Real.sqrt_nonneg _
    linarith
  have hr_exp : r ≤ Real.exp (-(2 / (Real.sqrt (effCondNumber a b) + 1))) := by
    have heq : r = 1 + -(2 / (Real.sqrt (effCondNumber a b) + 1)) := by
      dsimp [r, chebRatio, effCondNumber]
      field_simp [hden]
      ring
    rw [heq]
    linarith [Real.add_one_le_exp (-(2 / (Real.sqrt (effCondNumber a b) + 1)))]
  have hbound : (2 / a) * r ^ (d + 1) ≤ ε := by
    by_cases hlog : 2 / (a * ε) ≤ 1
    · have h2a : 2 / a ≤ ε := by
        rw [div_le_iff₀ (mul_pos ha hε)] at hlog
        rw [div_le_iff₀ ha]; linarith
      have hr_pow : r ^ (d + 1) ≤ 1 := pow_le_one₀ hr0.le (chebRatio_lt_one a b).le
      nlinarith [div_pos zero_lt_two ha]
    · push Not at hlog
      have hd_ge : ((Real.sqrt (effCondNumber a b) + 1) / 2) * Real.log (2 / (a * ε)) ≤ (d : ℝ) :=
        Nat.le_ceil _
      have hexp_le : r ^ (d + 1) ≤ Real.exp (-Real.log (2 / (a * ε))) := by
        calc r ^ (d + 1)
            ≤ (Real.exp (-(2 / (Real.sqrt (effCondNumber a b) + 1)))) ^ (d + 1) :=
                pow_le_pow_left₀ hr0.le hr_exp (d + 1)
          _ = Real.exp (((d + 1 : ℕ) : ℝ) * (-(2 / (Real.sqrt (effCondNumber a b) + 1)))) := by
                rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (-Real.log (2 / (a * ε))) := by
                apply Real.exp_le_exp.mpr
                have hden : 0 < Real.sqrt (effCondNumber a b) + 1 := by linarith
                have h1 : Real.log (2 / (a * ε)) ≤
                    (d : ℝ) * (2 / (Real.sqrt (effCondNumber a b) + 1)) := by
                  rw [← div_le_iff₀ (by positivity : 0 < 2 / (Real.sqrt (effCondNumber a b) + 1))]
                  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hd_ge
                push_cast
                have h2 : (0 : ℝ) < 2 / (Real.sqrt (effCondNumber a b) + 1) := by positivity
                nlinarith
      rw [Real.exp_neg, Real.exp_log (by positivity)] at hexp_le
      calc (2 / a) * r ^ (d + 1)
          ≤ (2 / a) * (2 / (a * ε))⁻¹ := by gcongr
        _ = ε := by field_simp [ha.ne', hε.ne']
  -- Integrate pointwise error bound `≤ ε²` over `μ`.
  have hae : ∀ᵐ x ∂μ, ‖invTarget x - pC.eval (x : ℂ)‖ ^ 2 ≤ ε ^ 2 := by
    filter_upwards [ae_iff.mpr hsupp] with x hx
    have hev : pC.eval (x : ℂ) = (((chebyshevInvPoly a b d).eval x : ℝ) : ℂ) := by
      dsimp [pC]
      simpa using Polynomial.eval_map_apply (algebraMap ℝ ℂ)
        (p := chebyshevInvPoly a b d) (x := x)
    rw [invTarget, hev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hpt := (abs_inv_sub_chebyshevInvPoly_le ha hab d hx).trans hbound
    nlinarith [abs_nonneg (x⁻¹ - (chebyshevInvPoly a b d).eval x)]
  calc ∫ x : ℝ, ‖invTarget x - pC.eval (x : ℂ)‖ ^ 2 ∂μ
      ≤ ∫ _x : ℝ, ε ^ 2 ∂μ := by
          refine integral_mono_ae ?_ (integrable_const _) hae
          refine Integrable.of_bound ?_ (ε ^ 2) ?_
          · have hmeas : Measurable (fun x : ℝ ↦ ‖invTarget x - pC.eval (x : ℂ)‖ ^ 2) :=
              ((continuous_pow 2).comp continuous_norm).measurable.comp
                ((Complex.continuous_ofReal.measurable.comp measurable_inv).sub
                  (pC.continuous.comp Complex.continuous_ofReal).measurable)
            exact hmeas.aestronglyMeasurable
          · filter_upwards [hae] with x hx
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact hx
    _ = ε ^ 2 := by simp [Measure.real]

/-- State-aware HHL `O(κ_eff log(1/ε))` upper bound on a positive interval (`main.tex:608`). -/
theorem stateAwareHHL_posInterval_upper_kappa {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b ε : ℝ} (ha : 0 < a) (hab : a < b) (hε : 0 < ε)
    (hsupp : μ (Set.Icc a b)ᶜ = 0) :
    stateAwareDegree μ invTarget ε ≤
      (Nat.ceil (effCondNumber a b * Real.log (2 / (a * ε))) : ℕ∞) := by
  refine (stateAwareHHL_posInterval_upper_sqrt ha hab hε hsupp).trans ?_
  rw [Nat.cast_le]
  have hκ : 1 < effCondNumber a b := (one_lt_div ha).mpr hab
  have hsq : Real.sqrt (effCondNumber a b) ≤ effCondNumber a b := by
    have h1 : 1 ≤ Real.sqrt (effCondNumber a b) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ.le
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ effCondNumber a b)]
  by_cases hlog : 0 ≤ Real.log (2 / (a * ε))
  · apply Nat.ceil_mono
    nlinarith
  · push Not at hlog
    have hneg1 : ((Real.sqrt (effCondNumber a b) + 1) / 2) * Real.log (2 / (a * ε)) ≤ 0 := by
      have : 0 < (Real.sqrt (effCondNumber a b) + 1) / 2 := by positivity
      nlinarith
    rw [Nat.ceil_eq_zero.mpr hneg1]
    exact Nat.zero_le _

/-- Explicit odd degree-`(2d + 1)` Chebyshev polynomial approximating `1 / x` on a two-sided
symmetric interval `[-b, -a] ∪ [a, b]` (`0 < a < b`). -/
def chebyshevInvOddPoly (a b : ℝ) (d : ℕ) : ℝ[X] :=
  Polynomial.X * (chebyshevInvPoly (a ^ 2) (b ^ 2) d).comp (Polynomial.X ^ 2)

/-- `chebyshevInvOddPoly a b d` has degree at most `2 * d + 1`. -/
theorem natDegree_chebyshevInvOddPoly_le (a b : ℝ) (d : ℕ) :
    (chebyshevInvOddPoly a b d).natDegree ≤ 2 * d + 1 := by
  unfold chebyshevInvOddPoly
  refine Polynomial.natDegree_mul_le.trans ?_
  have hcomp : ((chebyshevInvPoly (a ^ 2) (b ^ 2) d).comp (Polynomial.X ^ 2)).natDegree ≤
    2 * d := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have h1 := natDegree_chebyshevInvPoly_le (a ^ 2) (b ^ 2) d
    have h2 : ((Polynomial.X : ℝ[X]) ^ 2).natDegree = 2 := by simp
    rw [h2]; omega
  simp only [Polynomial.natDegree_X]
  omega

/-- State-aware HHL `O(κ_eff log(2b/(a²ε)))` upper bound on a two-sided symmetric spectrum
`[-b, -a] ∪ [a, b]` (`0 < a < b`, indefinite Hermitian `A`, `main.tex:608`). -/
theorem stateAwareHHL_twoSided_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b ε : ℝ} (ha : 0 < a) (hab : a < b) (hε : 0 < ε)
    (hsupp : μ { x : ℝ | |x| ∈ Set.Icc a b }ᶜ = 0) :
    stateAwareDegree μ invTarget ε ≤
      ((2 * Nat.ceil (((effCondNumber a b + 1) / 2) * Real.log (2 * b / (a ^ 2 * ε))) + 1 : ℕ) :
        ℕ∞) := by
  have hb : 0 < b := ha.trans hab
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hab2 : a ^ 2 < b ^ 2 := by nlinarith
  have hsqκ : Real.sqrt (b ^ 2 / a ^ 2) = effCondNumber a b := by
    rw [← div_pow, Real.sqrt_sq (div_nonneg hb.le ha.le)]; rfl
  set d := Nat.ceil (((effCondNumber a b + 1) / 2) * Real.log (2 * b / (a ^ 2 * ε)))
  set pC : ℂ[X] := (chebyshevInvOddPoly a b d).map (algebraMap ℝ ℂ)
  rw [stateAwareDegree_eq_sInf_of_eq μ invTarget ε _ (fun _ ↦ rfl)]
  refine csInf_le (OrderBot.bddBelow _) ⟨2 * d + 1, rfl, pC,
    (Polynomial.natDegree_map_le).trans (natDegree_chebyshevInvOddPoly_le a b d), ?_⟩
  -- For `|x| ∈ [a, b]`, `x^2 ∈ [a^2, b^2]` and `|1/x - x p(x^2)| = |x| * |1/x^2 - p(x^2)|`.
  set r := chebRatio (a ^ 2) (b ^ 2)
  have hr0 : 0 < r := chebRatio_pos ha2 hab2
  have hr_eq : r = (effCondNumber a b - 1) / (effCondNumber a b + 1) := by
    dsimp [r, chebRatio]; rw [hsqκ]
  have hr_exp : r ≤ Real.exp (-(2 / (effCondNumber a b + 1))) := by
    have heq : r = 1 + -(2 / (effCondNumber a b + 1)) := by
      rw [hr_eq]
      have hden : effCondNumber a b + 1 ≠ 0 := by
        have : 0 < effCondNumber a b := div_pos hb ha; linarith
      field_simp [hden]; ring
    rw [heq]
    linarith [Real.add_one_le_exp (-(2 / (effCondNumber a b + 1)))]
  have hbound : (2 * b / a ^ 2) * r ^ (d + 1) ≤ ε := by
    by_cases hlog : 2 * b / (a ^ 2 * ε) ≤ 1
    · have h2 : 2 * b / a ^ 2 ≤ ε := by
        rw [div_le_iff₀ (mul_pos ha2 hε)] at hlog
        rw [div_le_iff₀ ha2]; linarith
      have hr_pow : r ^ (d + 1) ≤ 1 := pow_le_one₀ hr0.le (chebRatio_lt_one (a ^ 2) (b ^ 2)).le
      nlinarith [div_pos (mul_pos zero_lt_two hb) ha2]
    · push Not at hlog
      have hd_ge : ((effCondNumber a b + 1) / 2) * Real.log (2 * b / (a ^ 2 * ε)) ≤ (d : ℝ) :=
        Nat.le_ceil _
      have hexp_le : r ^ (d + 1) ≤ Real.exp (-Real.log (2 * b / (a ^ 2 * ε))) := by
        calc r ^ (d + 1)
            ≤ (Real.exp (-(2 / (effCondNumber a b + 1)))) ^ (d + 1) :=
                pow_le_pow_left₀ hr0.le hr_exp (d + 1)
          _ = Real.exp (((d + 1 : ℕ) : ℝ) * (-(2 / (effCondNumber a b + 1)))) := by
                rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (-Real.log (2 * b / (a ^ 2 * ε))) := by
                apply Real.exp_le_exp.mpr
                have hκ_pos : 0 < effCondNumber a b := div_pos hb ha
                have h1 : Real.log (2 * b / (a ^ 2 * ε)) ≤
                    (d : ℝ) * (2 / (effCondNumber a b + 1)) := by
                  rw [← div_le_iff₀ (by positivity : 0 < 2 / (effCondNumber a b + 1))]
                  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hd_ge
                push_cast
                have h2 : (0 : ℝ) < 2 / (effCondNumber a b + 1) := by positivity
                nlinarith
      rw [Real.exp_neg, Real.exp_log (by positivity)] at hexp_le
      calc (2 * b / a ^ 2) * r ^ (d + 1)
          ≤ (2 * b / a ^ 2) * (2 * b / (a ^ 2 * ε))⁻¹ := by gcongr
        _ = ε := by field_simp [ha2.ne', hb.ne', hε.ne']
  have hae : ∀ᵐ x ∂μ, ‖invTarget x - pC.eval (x : ℂ)‖ ^ 2 ≤ ε ^ 2 := by
    filter_upwards [ae_iff.mpr hsupp] with x hx
    have hx_mem : |x| ∈ Set.Icc a b := hx
    have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx_mem; linarith [hx_mem.1]
    have hx2_mem : x ^ 2 ∈ Set.Icc (a ^ 2) (b ^ 2) := by
      rw [← sq_abs x]
      exact ⟨by nlinarith [hx_mem.1, ha], by nlinarith [hx_mem.2, abs_nonneg x]⟩
    have hev : pC.eval (x : ℂ) = (((chebyshevInvOddPoly a b d).eval x : ℝ) : ℂ) := by
      dsimp [pC]
      simpa using Polynomial.eval_map_apply (algebraMap ℝ ℂ)
        (p := chebyshevInvOddPoly a b d) (x := x)
    rw [invTarget, hev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hdiff : x⁻¹ - (chebyshevInvOddPoly a b d).eval x =
        x * ((x ^ 2)⁻¹ - (chebyshevInvPoly (a ^ 2) (b ^ 2) d).eval (x ^ 2)) := by
      unfold chebyshevInvOddPoly
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow]
      field_simp [hx_ne]
    have hpt : |x⁻¹ - (chebyshevInvOddPoly a b d).eval x| ≤ ε := by
      rw [hdiff, abs_mul]
      calc |x| * |(x ^ 2)⁻¹ - (chebyshevInvPoly (a ^ 2) (b ^ 2) d).eval (x ^ 2)|
          ≤ b * ((2 / a ^ 2) * r ^ (d + 1)) :=
              mul_le_mul hx_mem.2 (abs_inv_sub_chebyshevInvPoly_le ha2 hab2 d hx2_mem)
                (abs_nonneg _) hb.le
        _ = (2 * b / a ^ 2) * r ^ (d + 1) := by ring
        _ ≤ ε := hbound
    nlinarith [abs_nonneg (x⁻¹ - (chebyshevInvOddPoly a b d).eval x)]
  calc ∫ x : ℝ, ‖invTarget x - pC.eval (x : ℂ)‖ ^ 2 ∂μ
      ≤ ∫ _x : ℝ, ε ^ 2 ∂μ := by
          refine integral_mono_ae ?_ (integrable_const _) hae
          refine Integrable.of_bound ?_ (ε ^ 2) ?_
          · have hmeas : Measurable (fun x : ℝ ↦ ‖invTarget x - pC.eval (x : ℂ)‖ ^ 2) :=
              ((continuous_pow 2).comp continuous_norm).measurable.comp
                ((Complex.continuous_ofReal.measurable.comp measurable_inv).sub
                  (pC.continuous.comp Complex.continuous_ofReal).measurable)
            exact hmeas.aestronglyMeasurable
          · filter_upwards [hae] with x hx
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact hx
    _ = ε ^ 2 := by simp [Measure.real]

/-- Counterexample showing that support inclusion `S_b ⊆ [a, b]` (`main.tex:604-610`) alone does
not force an `Ω(κ_eff log(1/ε))` lower bound: for any `a < b` and `ε : ℝ` (in particular any
`0 < a < b` and `ε ≥ 0`), the unit eigenstate spectral measure `μ = δ_b` (realized by
`H = b • id` on `ℂ`, `ψ₀ = 1`) has `supp(μ) = {b} ⊆ [a, b]` yet `n_μ(1/x, ε) = 0`. -/
theorem stateAwareHHL_lower_counterexample_point {a b ε : ℝ} (hab : a < b) :
    let H : ℂ →L[ℂ] ℂ := (b : ℂ) • ContinuousLinearMap.id ℂ ℂ
    ∃ (hH : IsSelfAdjoint H),
      (spectralMeasure H hH (1 : ℂ)) (Set.Icc a b)ᶜ = 0 ∧
      stateAwareDegree (spectralMeasure H hH (1 : ℂ)) invTarget ε = 0 := by
  let H : ℂ →L[ℂ] ℂ := (b : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hH : IsSelfAdjoint H := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [H, Complex.conj_ofReal]
    ring
  have hμ : spectralMeasure H hH (1 : ℂ) = Measure.dirac b := by
    symm
    refine eq_spectralMeasure_of_moments H hH (1 : ℂ) (Measure.dirac b) ?_ ?_
    · have hb_spec : b ∈ spectrum ℝ H := by
        rw [spectrum.mem_iff]
        intro hunit
        have h0 : (algebraMap ℝ (ℂ →L[ℂ] ℂ) b - H) (1 : ℂ) = 0 := by
          simp [H, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
        rcases hunit with ⟨u, hu⟩
        have h1 : (1 : ℂ) = 0 := by
          have := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ (↑u⁻¹ : ℂ →L[ℂ] ℂ) (T 1)) hu
          rw [h0, map_zero, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at this
          exact this
        exact one_ne_zero h1
      have hcl : IsClosed (spectrum ℝ H) :=
        (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) H).isClosed
      rw [Measure.dirac_apply' _ hcl.measurableSet.compl]
      simp [hb_spec]
    · intro k
      rw [integral_dirac, moment_eq_inner]
      simp [H, smul_pow, ← ContinuousLinearMap.one_def]
  refine ⟨hH, ?_, ?_⟩
  · rw [hμ, Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl]
    simp [hab.le]
  · rw [hμ]
    apply le_antisymm _ bot_le
    rw [stateAwareDegree_eq_sInf_of_eq (Measure.dirac b) invTarget ε _ (fun _ ↦ rfl)]
    refine csInf_le (OrderBot.bddBelow _) ⟨0, rfl, Polynomial.C ((b⁻¹ : ℝ) : ℂ), by simp, ?_⟩
    rw [integral_dirac]
    simp [invTarget, sq_nonneg]

/-- Rescaled Chebyshev probability measure supported on `[a, b]` (`0 < a < b`), obtained as the
affine pushforward of `π⁻¹ • Polynomial.Chebyshev.measureT`. -/
def chebyshevIntervalMeasure (a b : ℝ) : Measure ℝ :=
  Measure.map (fun t : ℝ ↦ ((b + a) - (b - a) * t) / 2)
    ((ENNReal.ofReal Real.pi)⁻¹ • Polynomial.Chebyshev.measureT)

/-- `chebyshevIntervalMeasure a b` is a probability measure. -/
theorem isProbabilityMeasure_chebyshevIntervalMeasure (a b : ℝ) :
    IsProbabilityMeasure (chebyshevIntervalMeasure a b) := by
  refine ⟨?_⟩
  have hmeas : Measurable (fun t : ℝ ↦ ((b + a) - (b - a) * t) / 2) := by fun_prop
  rw [chebyshevIntervalMeasure, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
    smul_apply, smul_eq_mul, TauCeti.chebyshevMeasureT_univ]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top

/-- `chebyshevIntervalMeasure a b` is supported on `[a, b]`. -/
theorem chebyshevIntervalMeasure_compl_Icc {a b : ℝ} (hab : a < b) :
    chebyshevIntervalMeasure a b (Set.Icc a b)ᶜ = 0 := by
  have hmeas : Measurable (fun t : ℝ ↦ ((b + a) - (b - a) * t) / 2) := by fun_prop
  rw [chebyshevIntervalMeasure, Measure.map_apply hmeas isClosed_Icc.measurableSet.compl,
    smul_apply, smul_eq_mul]
  have h0 : Polynomial.Chebyshev.measureT
      ((fun t : ℝ ↦ ((b + a) - (b - a) * t) / 2) ⁻¹' (Set.Icc a b)ᶜ) = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp TauCeti.ae_mem_Icc_measureT)
    intro htIcc
    exact ht ⟨by nlinarith [htIcc.2, hab], by nlinarith [htIcc.1, hab]⟩
  rw [h0, mul_zero]

/-- Matching Chebyshev-measure lower bound on `[a, b]` (`0 < a < b`):
for every polynomial `q : ℂ[X]` of degree `≤ d`,
`∫ |1/x - q(x)|² ∂(chebyshevIntervalMeasure a b) ≥ (2 / (a * b)) * chebRatio a b ^ (2 * d + 2)`. -/
theorem chebyshevIntervalMeasure_inv_lower_sq {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (d : ℕ) {q : ℂ[X]} (hq : q.natDegree ≤ d) :
    (2 / (a * b)) * (chebRatio a b) ^ (2 * d + 2) ≤
      ∫ x : ℝ, ‖invTarget x - q.eval (x : ℂ)‖ ^ 2 ∂(chebyshevIntervalMeasure a b) := by
  have hb : 0 < b := ha.trans hab
  set φ : ℝ → ℝ := fun t ↦ ((b + a) - (b - a) * t) / 2
  have hφ_cont : Continuous φ := by fun_prop
  set r := chebRatio a b
  have hr0 : 0 < r := chebRatio_pos ha hab
  have hr1 : r < 1 := chebRatio_lt_one a b
  set μT := Polynomial.Chebyshev.measureT
  set ψ : ℝ → ℝ := fun t ↦ (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).eval t
  -- Step 1: `∫ t, q(φ(t)) * T_{d+1}(t) ∂μT = 0` because `q ∘ φ` has degree `≤ d`.
  have hq_orth : ∫ t : ℝ, q.eval (φ t : ℂ) * (ψ t : ℂ) ∂μT = 0 := by
    -- Every real polynomial `p` of degree `≤ d` is a linear combination of `T_0, ..., T_d`,
    -- hence orthogonal to `T_{d+1}` under `μT`.
    have horth_real : ∀ p : ℝ[X], p.natDegree ≤ d →
        ∫ t : ℝ, p.eval t * ψ t ∂μT = 0 := by
      intro p hp
      -- Induction on `n = p.natDegree ≤ d`.
      suffices h : ∀ n : ℕ, n ≤ d → ∀ s : ℝ[X], s.natDegree ≤ n →
          ∫ t : ℝ, s.eval t * ψ t ∂μT = 0 from h d le_rfl p hp
      intro n
      induction n with
      | zero =>
        intro _ s hs
        have hsC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hs)
        rw [hsC]
        simp only [Polynomial.eval_C, integral_const_mul]
        have h0 := TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite 0 (d + 1)
        simp only [Nat.zero_ne_add_one, ↓reduceIte] at h0
        simpa [ψ] using congrArg (s.coeff 0 * ·) h0
      | succ k ih =>
        intro hk1 s hs
        have hTdeg : (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).natDegree = k + 1 := by
          rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
        have hTlc : (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).leadingCoeff ≠ 0 := by
          rw [Polynomial.Chebyshev.leadingCoeff_T]; positivity
        let α : ℝ := s.coeff (k + 1) / (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).leadingCoeff
        let rem : ℝ[X] := s - Polynomial.C α * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)
        have hrem_deg : rem.natDegree ≤ k := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hgt
          · have hTcoeff : (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).coeff (k + 1) =
                (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).leadingCoeff := by
              rw [← Polynomial.coeff_natDegree, hTdeg]
            simp only [rem, Polynomial.coeff_sub, Polynomial.coeff_C_mul, α, Nat.succ_eq_add_one,
              hTcoeff, div_mul_cancel₀ _ hTlc, sub_self]
          · have hs0 : s.coeff j = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hs hgt)
            have hT0 : (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).coeff j = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hs0, hT0, mul_zero, sub_zero]
        have hsplit : ∀ t : ℝ, s.eval t * ψ t =
            rem.eval t * ψ t + α * ((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval t * ψ t) := by
          intro t; simp [rem]; ring
        simp_rw [hsplit]
        have hint_poly : ∀ u : ℝ[X], Integrable (fun t : ℝ ↦ u.eval t * ψ t) μT := by
          intro u
          have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
          obtain ⟨M, -, hM⟩ := hcomp.exists_isMaxOn ⟨0, by norm_num⟩
            (continuous_norm.comp_continuousOn (u.continuous.mul
              (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).continuous).continuousOn)
          refine Integrable.of_bound
            (u.continuous.mul (Polynomial.Chebyshev.T ℝ ((d +
              1 : ℕ) : ℤ)).continuous).aestronglyMeasurable
            ‖u.eval M * ψ M‖ ?_
          filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht
          exact hM ht
        rw [integral_add (hint_poly rem) ((hint_poly _).const_mul α),
          integral_const_mul, ih (Nat.le_of_succ_le hk1) rem hrem_deg, zero_add]
        have horth := TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite (k + 1) (d + 1)
        have hne : k + 1 ≠ d + 1 := by omega
        simp only [hne, ↓reduceIte] at horth
        simpa [ψ] using congrArg (α * ·) horth
    -- Split `q` into monomials `c * X^j` (`j ≤ d`) composed with `φPoly`.
    let φPoly : ℝ[X] := Polynomial.C ((b + a) / 2) - Polynomial.C ((b - a) / 2) * Polynomial.X
    have hmon : ∀ j : ℕ, j ≤ d → ∫ t : ℝ, (φ t : ℂ) ^ j * (ψ t : ℂ) ∂μT = 0 := by
      intro j hj
      have hcast : ∫ t : ℝ, (φ t : ℂ) ^ j * (ψ t : ℂ) ∂μT =
          ((∫ t : ℝ, (φPoly ^ j).eval t * ψ t ∂μT : ℝ) : ℂ) := by
        have hrew : (fun t : ℝ ↦ (φ t : ℂ) ^ j * (ψ t : ℂ)) =
            fun t : ℝ ↦ (((φPoly ^ j).eval t * ψ t : ℝ) : ℂ) := by
          ext t
          have hφp : φPoly.eval t = φ t := by simp [φPoly, φ]; ring
          simp [hφp]
        rw [hrew]
        exact integral_ofReal
      rw [hcast]
      have hdeg : (φPoly ^ j).natDegree ≤ d := by
        refine Polynomial.natDegree_pow_le.trans ?_
        have hφdeg : φPoly.natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
        calc j * φPoly.natDegree ≤ j * 1 := Nat.mul_le_mul_left j hφdeg
          _ = j := mul_one j
          _ ≤ d := hj
      rw [horth_real (φPoly ^ j) hdeg]
      simp
    rw [Polynomial.as_sum_range_C_mul_X_pow q]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hq
      simp_rw [mul_assoc]
      rw [integral_const_mul, hmon j hjd, mul_zero]
    · intro j _
      have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
      have hcont : Continuous (fun t : ℝ ↦ q.coeff j * (φ t : ℂ) ^ j * (ψ t : ℂ)) :=
        (continuous_const.mul ((Complex.continuous_ofReal.comp hφ_cont).pow j)).mul
          (Complex.continuous_ofReal.comp (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).continuous)
      obtain ⟨M, -, hM⟩ := hcomp.exists_isMaxOn ⟨0, by norm_num⟩
        (continuous_norm.comp_continuousOn hcont.continuousOn)
      refine Integrable.of_bound hcont.aestronglyMeasurable
        ‖q.coeff j * (φ M : ℂ) ^ j * (ψ M : ℂ)‖ ?_
      filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht
      exact hM ht
  -- Step 2: Compute `∫ t, (φ t)⁻¹ * T_{d+1}(t) ∂μT = (π / √(a * b)) * r^(d+1)` by letting
  -- `N → ∞` in our finite Poisson-kernel identity!
  have hinv_coeff : ∫ t : ℝ, (φ t)⁻¹ * ψ t ∂μT = (Real.pi / Real.sqrt (a * b)) * r ^ (d + 1) := by
    have hN_err : ∀ N : ℕ, d + 1 ≤ N →
        |(∫ t : ℝ, (φ t)⁻¹ * ψ t ∂μT) - (Real.pi / Real.sqrt (a * b)) * r ^ (d + 1)| ≤
          (Real.pi * (2 / a)) * r ^ (N + 1) := by
      intro N hN
      -- `∫ (chebyshevInvPoly a b N).eval (φ t) * ψ t ∂μT = (π / √(ab)) * r^(d+1)`!
      have hpN_int : ∫ t : ℝ, (chebyshevInvPoly a b N).eval (φ t) * ψ t ∂μT =
          (Real.pi / Real.sqrt (a * b)) * r ^ (d + 1) := by
        have hcomp_eq : ∀ t : ℝ,
            (chebyshevInvPoly a b N).eval (φ t) =
              (Real.sqrt (a * b))⁻¹ *
                (1 + ∑ k ∈ Finset.Icc 1 N,
                  2 * r ^ k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t) := by
          intro t
          unfold chebyshevInvPoly
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
            Polynomial.eval_one, Polynomial.eval_finsetSum, Polynomial.eval_comp,
            Polynomial.eval_sub, Polynomial.eval_X]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hlin : (b + a) / (b - a) - 2 / (b - a) * φ t = t := by
            dsimp [φ]; field_simp [(sub_pos.mpr hab).ne']; ring
          rw [hlin]
        have hintT : ∀ k : ℕ, Integrable (fun t : ℝ ↦
            (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t * ψ t) μT := by
          intro k
          have hcont : Continuous (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t * ψ t) :=
            (Polynomial.Chebyshev.T ℝ (k : ℤ)).continuous.mul
              (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).continuous
          obtain ⟨M, -, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
            ⟨0, by norm_num⟩ (continuous_norm.comp_continuousOn hcont.continuousOn)
          refine Integrable.of_bound hcont.aestronglyMeasurable
            ‖(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval M * ψ M‖ ?_
          filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht
          exact hM ht
        have hint_sum : Integrable (fun t : ℝ ↦
            ∑ k ∈ Finset.Icc 1 N,
              2 * r ^ k * ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t * ψ t)) μT :=
          integrable_finsetSum _ fun k _ ↦ (hintT k).const_mul _
        have hψ_int : Integrable ψ μT := by
          simpa [Polynomial.Chebyshev.T_zero] using hintT 0
        have hrew : (fun t : ℝ ↦ (chebyshevInvPoly a b N).eval (φ t) * ψ t) =
            fun t : ℝ ↦ (Real.sqrt (a * b))⁻¹ * (ψ t + ∑ k ∈ Finset.Icc 1 N,
              2 * r ^ k * ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t * ψ t)) := by
          ext t
          rw [hcomp_eq, mul_assoc, add_mul, one_mul, Finset.sum_mul]
          congr 2
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hrew, integral_const_mul, integral_add hψ_int hint_sum]
        have h0 : ∫ t : ℝ, ψ t ∂μT = 0 := by
          have := TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite 0 (d + 1)
          simpa [ψ, Polynomial.Chebyshev.T_zero] using this
        rw [h0, zero_add, integral_finsetSum _ fun k _ ↦ (hintT k).const_mul _]
        rw [Finset.sum_eq_single (d + 1)]
        · rw [integral_const_mul]
          have hd1 := TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite (d + 1) (d + 1)
          simp only [↓reduceIte, TauCeti.chebyshevTNormSq_of_ne_zero (Nat.succ_ne_zero d)] at hd1
          rw [show ∫ t : ℝ, (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).eval t * ψ t ∂μT =
            Real.pi / 2 from hd1]
          ring
        · intro k _ hkd1
          rw [integral_const_mul]
          have horth := TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite k (d + 1)
          simp only [hkd1, ↓reduceIte] at horth
          rw [show ∫ t : ℝ, (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t * ψ t ∂μT = 0 from horth,
            mul_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_Icc.mpr ⟨Nat.succ_pos d, hN⟩))
      rw [← hpN_int]
      have hint_inv : Integrable (fun t : ℝ ↦ (φ t)⁻¹ * ψ t) μT := by
        have hcontOn : ContinuousOn (fun t : ℝ ↦ (φ t)⁻¹ * ψ t) (Set.Icc (-1 : ℝ) 1) := by
          refine ContinuousOn.mul ?_ (Polynomial.Chebyshev.T ℝ ((d +
            1 : ℕ) : ℤ)).continuous.continuousOn
          refine hφ_cont.continuousOn.inv₀ fun t ht ↦ ?_
          have hφ_pos : a ≤ φ t := by dsimp [φ]; nlinarith [ht.2, hab]
          linarith
        obtain ⟨M, -, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩
          (continuous_norm.comp_continuousOn hcontOn)
        refine Integrable.of_bound ?_ ‖(φ M)⁻¹ * ψ M‖ ?_
        · exact ((measurable_inv.comp hφ_cont.measurable).mul
            (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).continuous.measurable).aestronglyMeasurable
        · filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht
          exact hM ht
      have hint_pN : Integrable (fun t : ℝ ↦ (chebyshevInvPoly a b N).eval (φ t) * ψ t) μT := by
        have hcont : Continuous (fun t : ℝ ↦ (chebyshevInvPoly a b N).eval (φ t) * ψ t) :=
          ((chebyshevInvPoly a b N).continuous.comp hφ_cont).mul
            (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).continuous
        obtain ⟨M, -, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
          ⟨0, by norm_num⟩ (continuous_norm.comp_continuousOn hcont.continuousOn)
        refine Integrable.of_bound hcont.aestronglyMeasurable
          ‖(chebyshevInvPoly a b N).eval (φ M) * ψ M‖ ?_
        filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht
        exact hM ht
      rw [← integral_sub hint_inv hint_pN]
      calc |∫ t : ℝ, ((φ t)⁻¹ * ψ t - (chebyshevInvPoly a b N).eval (φ t) * ψ t) ∂μT|
          ≤ ∫ t : ℝ, |(φ t)⁻¹ * ψ t - (chebyshevInvPoly a b N).eval (φ t) * ψ t| ∂μT :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _t : ℝ, (2 / a) * r ^ (N + 1) ∂μT := by
              refine integral_mono_ae ((hint_inv.sub hint_pN).abs) (integrable_const _) ?_
              filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht
              rw [← sub_mul, abs_mul]
              have hφ_mem : φ t ∈ Set.Icc a b := ⟨by dsimp [φ]; nlinarith [ht.2, hab],
                by dsimp [φ]; nlinarith [ht.1, hab]⟩
              have hψ_le : |ψ t| ≤ 1 := by
                have hcos := Real.cos_arccos ht.1 ht.2
                dsimp [ψ]
                rw [← hcos, Polynomial.Chebyshev.T_real_cos]
                exact Real.abs_cos_le_one _
              calc |(φ t)⁻¹ - (chebyshevInvPoly a b N).eval (φ t)| * |ψ t|
                  ≤ ((2 / a) * r ^ (N + 1)) * 1 :=
                      mul_le_mul (abs_inv_sub_chebyshevInvPoly_le ha hab N hφ_mem) hψ_le
                        (abs_nonneg _) (by positivity)
                _ = (2 / a) * r ^ (N + 1) := mul_one _
        _ = (Real.pi * (2 / a)) * r ^ (N + 1) := by
              simp only [integral_const, Measure.real, μT, TauCeti.chebyshevMeasureT_univ,
                ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
              ring
    -- Let `N → ∞`: since `r ∈ (0, 1)`, `r^(N+1) → 0`.
    have htend : Tendsto (fun N : ℕ ↦ (Real.pi * (2 / a)) * r ^ (N + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ r ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
      have h2 : Tendsto (fun N : ℕ ↦ r ^ (N + 1)) atTop (𝓝 0) :=
        h1.comp (tendsto_add_atTop_nat 1)
      simpa using h2.const_mul (Real.pi * (2 / a))
    have h0 : |(∫ t : ℝ, (φ t)⁻¹ * ψ t ∂μT) - (Real.pi / Real.sqrt (a * b)) * r ^ (d + 1)| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      exact ge_of_tendsto htend (eventually_atTop.mpr ⟨d + 1, fun N hN ↦ hN_err N hN⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  -- Step 3: Cauchy–Schwarz on `μT`:
  -- `|∫ (invTarget (φ t) - q(φ t)) * ψ t ∂μT|² ≤ (∫ ‖invTarget (φ t) - q(φ t)‖² ∂μT) * (∫ ψ² ∂μT)`.
  have hLHS : ‖∫ t : ℝ, (invTarget (φ t) - q.eval (φ t : ℂ)) * (ψ t : ℂ) ∂μT‖ =
      (Real.pi / Real.sqrt (a * b)) * r ^ (d + 1) := by
    have hint1 : Integrable (fun t : ℝ ↦ invTarget (φ t) * (ψ t : ℂ)) μT := by
      have hcontOn : ContinuousOn (fun t : ℝ ↦ invTarget (φ t) * (ψ t : ℂ)) (Set.Icc (-1 : ℝ) 1)
        := by
        refine ContinuousOn.mul ?_
          (Complex.continuous_ofReal.comp (Polynomial.Chebyshev.T ℝ ((d +
            1 : ℕ) : ℤ)).continuous).continuousOn
        refine Complex.continuous_ofReal.continuousOn.comp
          (hφ_cont.continuousOn.inv₀ fun t ht ↦ ?_) (Set.mapsTo_univ _ _)
        have : a ≤ φ t := by dsimp [φ]; nlinarith [ht.2, hab]
        linarith
      obtain ⟨M, -, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩
        (continuous_norm.comp_continuousOn hcontOn)
      refine Integrable.of_bound ?_ ‖invTarget (φ M) * (ψ M : ℂ)‖ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
            (measurable_inv.comp hφ_cont.measurable)).mul
          (Complex.continuous_ofReal.measurable.comp
            (Polynomial.Chebyshev.T ℝ ((d +
              1 : ℕ) : ℤ)).continuous.measurable)).aestronglyMeasurable
      · filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht; exact hM ht
    have hint2 : Integrable (fun t : ℝ ↦ q.eval (φ t : ℂ) * (ψ t : ℂ)) μT := by
      have hcont : Continuous (fun t : ℝ ↦ q.eval (φ t : ℂ) * (ψ t : ℂ)) :=
        (q.continuous.comp (Complex.continuous_ofReal.comp hφ_cont)).mul
          (Complex.continuous_ofReal.comp (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).continuous)
      obtain ⟨M, -, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
        ⟨0, by norm_num⟩ (continuous_norm.comp_continuousOn hcont.continuousOn)
      refine Integrable.of_bound hcont.aestronglyMeasurable ‖q.eval (φ M : ℂ) * (ψ M : ℂ)‖ ?_
      filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht; exact hM ht
    simp_rw [sub_mul]
    rw [integral_sub hint1 hint2, hq_orth, sub_zero]
    have hcast : ∫ t : ℝ, invTarget (φ t) * (ψ t : ℂ) ∂μT =
        ((∫ t : ℝ, (φ t)⁻¹ * ψ t ∂μT : ℝ) : ℂ) := by
      have hrew : (fun t : ℝ ↦ invTarget (φ t) * (ψ t : ℂ)) =
          fun t : ℝ ↦ (((φ t)⁻¹ * ψ t : ℝ) : ℂ) := by ext t; simp [invTarget]
      rw [hrew]
      exact integral_ofReal
    rw [hcast, hinv_coeff, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  -- Apply elementary Cauchy–Schwarz `2 α β ≤ α² + β²` (i.e. `∫ (t * ‖err‖ - |ψ|)² ≥ 0` for all
  -- `t`).
  set E_err : ℝ := ∫ t : ℝ, ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ ^ 2 ∂μT
  have hE_eq : ∫ x : ℝ, ‖invTarget x - q.eval (x : ℂ)‖ ^ 2 ∂(chebyshevIntervalMeasure a b) =
      Real.pi⁻¹ * E_err := by
    unfold chebyshevIntervalMeasure
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ‖invTarget x - q.eval (x : ℂ)‖ ^ 2)
        (Measure.map φ ((ENNReal.ofReal Real.pi)⁻¹ • μT)) :=
      (((continuous_pow 2).comp continuous_norm).measurable.comp
        ((Complex.continuous_ofReal.measurable.comp measurable_inv).sub
          (q.continuous.comp Complex.continuous_ofReal).measurable)).aestronglyMeasurable
    rw [integral_map hφ_cont.measurable.aemeasurable hmeas, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  have hCS : (∫ t : ℝ, ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t| ∂μT) ^ 2 ≤
      E_err * (Real.pi / 2) := by
    have hint_E : Integrable (fun t : ℝ ↦ ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ ^ 2) μT := by
      have hcontOn : ContinuousOn (fun t : ℝ ↦ ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ ^ 2)
          (Set.Icc (-1 : ℝ) 1) := by
        refine (continuous_pow 2).comp_continuousOn (continuous_norm.comp_continuousOn ?_)
        refine ContinuousOn.sub ?_
          (q.continuous.comp (Complex.continuous_ofReal.comp hφ_cont)).continuousOn
        refine Complex.continuous_ofReal.continuousOn.comp
          (hφ_cont.continuousOn.inv₀ fun t ht ↦ ?_) (Set.mapsTo_univ _ _)
        have : a ≤ φ t := by dsimp [φ]; nlinarith [ht.2, hab]
        linarith
      obtain ⟨M, -, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩
        (continuous_norm.comp_continuousOn hcontOn)
      refine Integrable.of_bound ?_ ‖‖invTarget (φ M) - q.eval (φ M : ℂ)‖ ^ 2‖ ?_
      · exact (((continuous_pow 2).comp continuous_norm).measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_inv.comp hφ_cont.measurable)).sub
            (q.continuous.comp
              (Complex.continuous_ofReal.comp hφ_cont)).measurable)).aestronglyMeasurable
      · filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht; exact hM ht
    have hint_ψ2 : Integrable (fun t : ℝ ↦ ψ t * ψ t) μT := by
      have hcont : Continuous (fun t : ℝ ↦ ψ t * ψ t) :=
        (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).continuous.mul
          (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).continuous
      obtain ⟨M, -, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
        ⟨0, by norm_num⟩ (continuous_norm.comp_continuousOn hcont.continuousOn)
      refine Integrable.of_bound hcont.aestronglyMeasurable ‖ψ M * ψ M‖ ?_
      filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht; exact hM ht
    have hint_cross : Integrable (fun t : ℝ ↦ ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t|) μT := by
      refine Integrable.mono' (hint_E.add hint_ψ2) ?_ (ae_of_all _ fun t ↦ ?_)
      · exact ((continuous_norm.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp (measurable_inv.comp hφ_cont.measurable)).sub
            (q.continuous.comp (Complex.continuous_ofReal.comp hφ_cont)).measurable)).mul
          (continuous_abs.measurable.comp
            (Polynomial.Chebyshev.T ℝ ((d +
              1 : ℕ) : ℤ)).continuous.measurable)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
        dsimp only [Pi.add_apply]
        have := sq_nonneg (‖invTarget (φ t) - q.eval (φ t : ℂ)‖ - |ψ t|)
        nlinarith [sq_abs (ψ t)]
    have hψ2_int : ∫ t : ℝ, ψ t * ψ t ∂μT = Real.pi / 2 := by
      have h := TauCeti.integral_eval_T_real_mul_self_measureT (d + 1)
      simpa [ψ, TauCeti.chebyshevTNormSq_of_ne_zero (Nat.succ_ne_zero d)] using h
    -- Discriminant of nonnegative quadratic `s ↦ ∫ (s * |ψ| - ‖err‖)² ∂μT ≥ 0`.
    have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * (Real.pi / 2) -
        2 * s * (∫ t : ℝ, ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t| ∂μT) + E_err := by
      intro s
      have hnn : 0 ≤ ∫ t : ℝ, (s * |ψ t| - ‖invTarget (φ t) - q.eval (φ t : ℂ)‖) ^ 2 ∂μT :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∀ t : ℝ, (s * |ψ t| - ‖invTarget (φ t) - q.eval (φ t : ℂ)‖) ^ 2 =
          s ^ 2 * (ψ t * ψ t) - 2 * s * (‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t|) +
            ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ ^ 2 := by
        intro t; nlinarith [sq_abs (ψ t)]
      simp_rw [hexp] at hnn
      have hsub_int : Integrable (fun t : ℝ ↦ s ^ 2 * (ψ t * ψ t) -
          2 * s * (‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t|)) μT :=
        (hint_ψ2.const_mul (s ^ 2)).sub (hint_cross.const_mul (2 * s))
      rw [integral_add hsub_int hint_E,
        integral_sub (hint_ψ2.const_mul (s ^ 2)) (hint_cross.const_mul (2 * s)),
        integral_const_mul, integral_const_mul, hψ2_int] at hnn
      exact hnn
    have hpick := hquad ((∫ t : ℝ, ‖invTarget (φ t) -
      q.eval (φ t : ℂ)‖ * |ψ t| ∂μT) / (Real.pi / 2))
    have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
    have hsimp : ((∫ t : ℝ, ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t| ∂μT) / (Real.pi / 2)) ^ 2 *
        (Real.pi / 2) - 2 * ((∫ t : ℝ, ‖invTarget (φ t) -
          q.eval (φ t : ℂ)‖ * |ψ t| ∂μT) / (Real.pi / 2)) *
        (∫ t : ℝ, ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t| ∂μT) =
        -((∫ t : ℝ, ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t| ∂μT) ^ 2 / (Real.pi / 2)) := by
      field_simp [hpi2.ne']; ring
    rw [hsimp] at hpick
    have hdiv : (∫ t : ℝ, ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t| ∂μT) ^ 2 / (Real.pi / 2) ≤
      E_err := by
      linarith
    exact (div_le_iff₀ hpi2).mp hdiv
  have hnorm_le : (Real.pi / Real.sqrt (a * b)) * r ^ (d + 1) ≤
      ∫ t : ℝ, ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t| ∂μT := by
    rw [← hLHS]
    calc ‖∫ t : ℝ, (invTarget (φ t) - q.eval (φ t : ℂ)) * (ψ t : ℂ) ∂μT‖
        ≤ ∫ t : ℝ, ‖(invTarget (φ t) - q.eval (φ t : ℂ)) * (ψ t : ℂ)‖ ∂μT :=
            norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, ‖invTarget (φ t) - q.eval (φ t : ℂ)‖ * |ψ t| ∂μT := by
            refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq_le : ((Real.pi / Real.sqrt (a * b)) * r ^ (d + 1)) ^ 2 ≤ E_err * (Real.pi / 2) :=
    (pow_le_pow_left₀ (by positivity) hnorm_le 2).trans hCS
  rw [hE_eq]
  have hsq_ab : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have hpow : (r ^ (d + 1)) ^ 2 = r ^ (2 * d + 2) := by rw [← pow_mul]; congr 1; ring
  have hLHS_sq : ((Real.pi / Real.sqrt (a * b)) * r ^ (d + 1)) ^ 2 =
      Real.pi ^ 2 / (a * b) * r ^ (2 * d + 2) := by
    rw [mul_pow, div_pow, hsq_ab, hpow]
  rw [hLHS_sq] at hsq_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr (mul_pos hpi (half_pos hpi)).le)
  have h1 : (Real.pi * (Real.pi / 2))⁻¹ * (Real.pi ^ 2 / (a * b) * r ^ (2 * d + 2)) =
      (2 / (a * b)) * r ^ (2 * d + 2) := by field_simp [hpi.ne', (mul_pos ha hb).ne']
  have h2 : (Real.pi * (Real.pi / 2))⁻¹ * (E_err * (Real.pi / 2)) = Real.pi⁻¹ * E_err := by
    field_simp [hpi.ne']
  linarith

/-- Symmetric two-sided Chebyshev probability measure supported on `[-b, -a] ∪ [a, b]`
(`0 < a < b`), matching the indefinite Hermitian HHL regime (`main.tex:608`). -/
def chebyshevTwoSidedMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2⁻¹ : ℝ)) •
    (Measure.map Real.sqrt (chebyshevIntervalMeasure (a ^ 2) (b ^ 2)) +
      Measure.map (fun y : ℝ ↦ -Real.sqrt y) (chebyshevIntervalMeasure (a ^ 2) (b ^ 2)))

/-- Matching two-sided Chebyshev lower bound (`Ω(κ_eff log(1/ε))` regime of `main.tex:608`):
for any `0 < a < b` and any polynomial `q : ℂ[X]` of degree `≤ 2 * d + 1`,
`∫ |1/x - q(x)|² ∂(chebyshevTwoSidedMeasure a b) ≥ (2 / b²) * ((κ - 1) / (κ + 1)) ^ (2 * d + 2)`. -/
theorem chebyshevTwoSidedMeasure_inv_lower_sq {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (d : ℕ) {q : ℂ[X]} (hq : q.natDegree ≤ 2 * d + 1) :
    (2 / b ^ 2) * ((effCondNumber a b - 1) / (effCondNumber a b + 1)) ^ (2 * d + 2) ≤
      ∫ x : ℝ, ‖invTarget x - q.eval (x : ℂ)‖ ^ 2 ∂(chebyshevTwoSidedMeasure a b) := by
  have hb : 0 < b := ha.trans hab
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hab2 : a ^ 2 < b ^ 2 := by nlinarith
  set μ2 := chebyshevIntervalMeasure (a ^ 2) (b ^ 2)
  have _ : IsProbabilityMeasure μ2 := isProbabilityMeasure_chebyshevIntervalMeasure (a ^ 2) (b ^ 2)
  -- Define the odd-part polynomial `qOdd : ℂ[X]` of degree `≤ d` such that
  -- `(q(x) - q(-x)) / (2x) = qOdd(x²)`.
  let qOdd : ℂ[X] :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (q.coeff (2 * k + 1)) * Polynomial.X ^ k
  have hqOdd_deg : qOdd.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    exact ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hqOdd_eval : ∀ x : ℝ, x ≠ 0 →
      (q.eval (x : ℂ) - q.eval ((-x : ℝ) : ℂ)) / (2 * (x : ℂ)) = qOdd.eval ((x ^ 2 : ℝ) : ℂ) := by
    intro x hx
    have h2x : 2 * (x : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hx)
    rw [div_eq_iff h2x]
    have hq_exp : q =
      ∑ j ∈ Finset.range (2 * d + 2), Polynomial.C (q.coeff j) * Polynomial.X ^ j :=
      Polynomial.as_sum_range_C_mul_X_pow' q (n := 2 * d + 2) (by omega)
    conv_lhs => rw [hq_exp]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_neg, ← Finset.sum_sub_distrib, qOdd]
    rw [Finset.sum_mul]
    have hsplit : ∀ n : ℕ, ∑ j ∈ Finset.range (2 * n + 2),
        (q.coeff j * (x : ℂ) ^ j - q.coeff j * (-(x : ℂ)) ^ j) =
        ∑ k ∈ Finset.range (n + 1),
          ((q.coeff (2 * k) * (x : ℂ) ^ (2 * k) - q.coeff (2 * k) * (-(x : ℂ)) ^ (2 * k)) +
           (q.coeff (2 * k + 1) * (x : ℂ) ^ (2 * k + 1) -
            q.coeff (2 * k + 1) * (-(x : ℂ)) ^ (2 * k + 1))) := by
      intro n
      induction n with
      | zero => simp [Finset.sum_range_succ]
      | succ m ihm =>
        have h2m : 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 := by omega
        have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
        have h2 : 2 * m + 2 + 1 = 2 * m + 3 := by omega
        rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, ihm]
        conv_rhs => rw [Finset.sum_range_succ]
        rw [h1, h2]
        ring
    rw [hsplit d]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heven : (-(x : ℂ)) ^ (2 * k) = (x : ℂ) ^ (2 * k) := by
      rw [neg_pow, pow_mul]; norm_num
    have hodd : (-(x : ℂ)) ^ (2 * k + 1) = -(x : ℂ) ^ (2 * k + 1) := by
      rw [pow_succ, heven]; ring
    rw [heven, hodd, sub_self, zero_add]
    push_cast
    rw [← pow_mul, mul_comm 2 k, pow_succ]
    ring
  -- By parallelogram / midpoint inequality:
  -- `(1/2)(‖u‖² + ‖v‖²) ≥ ‖(u - v)/2‖²` applied to `u = 1/√y - q(√y)` and `v = -1/√y - q(-√y)`
  -- gives `(1/2)(‖1/√y - q(√y)‖² + ‖1/(-√y) - q(-√y)‖²) ≥ y * ‖1/y - qOdd(y)‖² ≥ a² * ‖1/y -
  -- qOdd(y)‖²`!
  have hmeas_err : Measurable (fun x : ℝ ↦ ‖invTarget x - q.eval (x : ℂ)‖ ^ 2) :=
    ((continuous_pow 2).comp continuous_norm).measurable.comp
      ((Complex.continuous_ofReal.measurable.comp measurable_inv).sub
        (q.continuous.comp Complex.continuous_ofReal).measurable)
  have hint_pos : Integrable (fun y : ℝ ↦ ‖invTarget (Real.sqrt y) -
    q.eval (Real.sqrt y : ℂ)‖ ^ 2) μ2 := by
    have hcontOn : ContinuousOn (fun y : ℝ ↦ ‖invTarget (Real.sqrt y) -
      q.eval (Real.sqrt y : ℂ)‖ ^ 2)
        (Set.Icc (a ^ 2) (b ^ 2)) := by
      refine (continuous_pow 2).comp_continuousOn (continuous_norm.comp_continuousOn ?_)
      refine ContinuousOn.sub ?_
        (q.continuous.comp (Complex.continuous_ofReal.comp Real.continuous_sqrt)).continuousOn
      refine Complex.continuous_ofReal.continuousOn.comp
        (Real.continuous_sqrt.continuousOn.inv₀ fun y hy ↦
          (Real.sqrt_pos.mpr (lt_of_lt_of_le ha2 hy.1)).ne')
        (Set.mapsTo_univ _ _)
    obtain ⟨M, -, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨a ^ 2, le_rfl, hab2.le⟩
      (continuous_norm.comp_continuousOn hcontOn)
    refine Integrable.of_bound (hmeas_err.comp Real.continuous_sqrt.measurable).aestronglyMeasurable
      ‖‖invTarget (Real.sqrt M) - q.eval (Real.sqrt M : ℂ)‖ ^ 2‖ ?_
    filter_upwards [ae_iff.mpr (chebyshevIntervalMeasure_compl_Icc hab2)] with y hy
    exact hM hy
  have hint_neg : Integrable (fun y : ℝ ↦ ‖invTarget (-Real.sqrt y) -
    q.eval ((-Real.sqrt y : ℝ) : ℂ)‖ ^ 2) μ2 := by
    have hcontOn : ContinuousOn (fun y : ℝ ↦ ‖invTarget (-Real.sqrt y) -
      q.eval ((-Real.sqrt y : ℝ) : ℂ)‖ ^ 2)
        (Set.Icc (a ^ 2) (b ^ 2)) := by
      refine (continuous_pow 2).comp_continuousOn (continuous_norm.comp_continuousOn ?_)
      refine ContinuousOn.sub ?_
        (q.continuous.comp (Complex.continuous_ofReal.comp Real.continuous_sqrt.neg)).continuousOn
      refine Complex.continuous_ofReal.continuousOn.comp
        (Real.continuous_sqrt.neg.continuousOn.inv₀ fun y hy ↦
          neg_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le ha2 hy.1)).ne')
        (Set.mapsTo_univ _ _)
    obtain ⟨M, -, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨a ^ 2, le_rfl, hab2.le⟩
      (continuous_norm.comp_continuousOn hcontOn)
    refine Integrable.of_bound
      (hmeas_err.comp Real.continuous_sqrt.neg.measurable).aestronglyMeasurable
      ‖‖invTarget (-Real.sqrt M) - q.eval ((-Real.sqrt M : ℝ) : ℂ)‖ ^ 2‖ ?_
    filter_upwards [ae_iff.mpr (chebyshevIntervalMeasure_compl_Icc hab2)] with y hy
    exact hM hy
  have hRHS_eq : ∫ x : ℝ, ‖invTarget x - q.eval (x : ℂ)‖ ^ 2 ∂(chebyshevTwoSidedMeasure a b) =
      ∫ y : ℝ, (2⁻¹ : ℝ) * (‖invTarget (Real.sqrt y) - q.eval (Real.sqrt y : ℂ)‖ ^ 2 +
        ‖invTarget (-Real.sqrt y) - q.eval ((-Real.sqrt y : ℝ) : ℂ)‖ ^ 2) ∂μ2 := by
    unfold chebyshevTwoSidedMeasure
    have hneg_meas : AEMeasurable (fun y : ℝ ↦ -Real.sqrt y) μ2 :=
      (continuous_neg.comp Real.continuous_sqrt).measurable.aemeasurable
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2⁻¹), smul_eq_mul,
      integral_add_measure, integral_map Real.continuous_sqrt.measurable.aemeasurable
        hmeas_err.aestronglyMeasurable,
      integral_map hneg_meas hmeas_err.aestronglyMeasurable,
      ← integral_add hint_pos hint_neg, ← integral_const_mul]
    · exact (integrable_map_measure hmeas_err.aestronglyMeasurable
        Real.continuous_sqrt.measurable.aemeasurable).mpr hint_pos
    · exact (integrable_map_measure hmeas_err.aestronglyMeasurable hneg_meas).mpr hint_neg
  rw [hRHS_eq]
  have hint_odd : Integrable (fun y : ℝ ↦ a ^ 2 * ‖invTarget y - qOdd.eval (y : ℂ)‖ ^ 2) μ2 := by
    have hcontOn : ContinuousOn (fun y : ℝ ↦ a ^ 2 * ‖invTarget y - qOdd.eval (y : ℂ)‖ ^ 2)
        (Set.Icc (a ^ 2) (b ^ 2)) := by
      refine continuousOn_const.mul
        ((continuous_pow 2).comp_continuousOn (continuous_norm.comp_continuousOn ?_))
      refine ContinuousOn.sub ?_ (qOdd.continuous.comp Complex.continuous_ofReal).continuousOn
      exact Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_id.inv₀ fun y hy ↦ (lt_of_lt_of_le ha2 hy.1).ne') (Set.mapsTo_univ _ _)
    obtain ⟨M, -, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨a ^ 2, le_rfl, hab2.le⟩
      (continuous_norm.comp_continuousOn hcontOn)
    refine Integrable.of_bound
      (measurable_const.mul (((continuous_pow 2).comp continuous_norm).measurable.comp
        ((Complex.continuous_ofReal.measurable.comp measurable_inv).sub
          (qOdd.continuous.comp Complex.continuous_ofReal).measurable))).aestronglyMeasurable
      ‖a ^ 2 * ‖invTarget M - qOdd.eval (M : ℂ)‖ ^ 2‖ ?_
    filter_upwards [ae_iff.mpr (chebyshevIntervalMeasure_compl_Icc hab2)] with y hy
    exact hM hy
  have hmono : ∫ y : ℝ, a ^ 2 * ‖invTarget y - qOdd.eval (y : ℂ)‖ ^ 2 ∂μ2 ≤
      ∫ y : ℝ, (2⁻¹ : ℝ) * (‖invTarget (Real.sqrt y) - q.eval (Real.sqrt y : ℂ)‖ ^ 2 +
        ‖invTarget (-Real.sqrt y) - q.eval ((-Real.sqrt y : ℝ) : ℂ)‖ ^ 2) ∂μ2 := by
    refine integral_mono_ae hint_odd ((hint_pos.add hint_neg).const_mul _) ?_
    filter_upwards [ae_iff.mpr (chebyshevIntervalMeasure_compl_Icc hab2)] with y hy
    have hy_pos : 0 < y := lt_of_lt_of_le ha2 hy.1
    set s := Real.sqrt y
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_pos
    have hs_sq : s ^ 2 = y := Real.sq_sqrt hy_pos.le
    set u : ℂ := invTarget s - q.eval (s : ℂ)
    set v : ℂ := invTarget (-s) - q.eval ((-s : ℝ) : ℂ)
    have hmid : ‖(u - v) / 2‖ ^ 2 ≤ 2⁻¹ * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      have h1 : ‖(u - v) / 2‖ ≤ (‖u‖ + ‖v‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_right (norm_sub_le u v) zero_le_two
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    have huv : (u - v) / 2 = (s : ℂ) * (invTarget y - qOdd.eval (y : ℂ)) := by
      have hqO := hqOdd_eval s hs_pos.ne'
      rw [hs_sq] at hqO
      rw [← hqO]
      dsimp [u, v, invTarget]
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hyC : (y : ℂ) = (s : ℂ) ^ 2 := by rw [← hs_sq]; push_cast; rfl
      push_cast
      rw [hyC]
      field_simp [hsC]
      ring
    rw [huv, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hs_sq] at hmid
    calc a ^ 2 * ‖invTarget y - qOdd.eval (y : ℂ)‖ ^ 2
        ≤ y * ‖invTarget y - qOdd.eval (y : ℂ)‖ ^ 2 := by gcongr; exact hy.1
      _ ≤ 2⁻¹ * (‖u‖ ^ 2 + ‖v‖ ^ 2) := hmid
  rw [integral_const_mul] at hmono
  have hlow := chebyshevIntervalMeasure_inv_lower_sq ha2 hab2 d hqOdd_deg
  have hratio : chebRatio (a ^ 2) (b ^ 2) = (effCondNumber a b - 1) / (effCondNumber a b + 1) := by
    unfold chebRatio effCondNumber
    rw [← div_pow, Real.sqrt_sq (div_nonneg hb.le ha.le)]
  rw [hratio] at hlow
  have hmul := mul_le_mul_of_nonneg_left hlow ha2.le
  have hsimp : a ^ 2 * (2 / (a ^ 2 * b ^ 2) *
      ((effCondNumber a b - 1) / (effCondNumber a b + 1)) ^ (2 * d + 2)) =
      (2 / b ^ 2) * ((effCondNumber a b - 1) / (effCondNumber a b + 1)) ^ (2 * d + 2) := by
    field_simp [ha2.ne', (sq_pos_of_pos hb).ne']
  linarith

end StateAwareHHL

end Papers.arxiv_2510_11786
