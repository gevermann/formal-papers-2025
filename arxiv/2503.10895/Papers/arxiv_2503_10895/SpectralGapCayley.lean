/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Jacob Johnston, Carl
   Schildkraut, Michael Tait, "Expansion in Distance Matrices", arXiv:2503.10895,
   https://arxiv.org/abs/2503.10895. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10895.AbelianCirculant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2503_10895.SpectralGapGeneral
import Mathlib.Analysis.Complex.Arg
import Mathlib.GroupTheory.OrderOfElement

/-!
# Spectral Gap for Abelian Cayley Graphs and Translation-Invariant Metrics (`arXiv:2503.10895`)

Formalizes Section 4.2, Theorem 1.4 (`\label{2/3 theorem}`, `latex.tex:150-151`), and
Theorem 5.2 (`\label{2/3 theorem metric spaces}`, `latex.tex:529-530`) of John Byrne, Jacob
Johnston, Carl Schildkraut, and Michael Tait, *Expansion in Distance Matrices*
(`arXiv:2503.10895`), under standard Lean axioms.

## Main declarations

- **Optimization constant `C₁`**: `cayleyOptimizationConst`, `cayleyOptimizationConst_isRoot`,
  `le_cayleyOptimizationConst_of_isRoot`, `cayleyOptimizationConst_gt`,
  `one_sub_inv_cayleyOptimizationConst_gt`.
- **Trigonometric weight & Lemma 4.4**: `cayleyTrigWeight`,
  `avg_cos_add_zsmul_eq` (Eq. (5)), `g_computation`.
- **Lemma 4.3**: `cayley_optimization_order_two` (part (a)),
  `cayley_optimization_order_gt_two` (part (b)).
- **Theorem 5.2**: `two_thirds_theorem_metric_spaces`.
- **Theorem 1.4**: `two_thirds_theorem_addCayley`,
  `two_thirds_theorem_mulCayley`.
- **Non-vacuity witnesses**: `nonvacuity_cheeger_and_spectral_gap`,
  `nonvacuity_odd_abelian_cayley`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2503_10895

/-! ### 1. The Algebraic Constant `C₁ ≈ 3.554` -/

section CayleyConstant

/-- The algebraic constant `C₁ = (2 √2 + 1 + √(57 + 36 √2)) / 4 ≈ 3.554`, the largest real root
of `4 x^4 - 4 x^3 - 31 x^2 - 20 x + 4`. -/
noncomputable def cayleyOptimizationConst : ℝ :=
  (2 * Real.sqrt 2 + 1 + Real.sqrt (57 + 36 * Real.sqrt 2)) / 4

theorem cayleyOptimizationConst_def :
    cayleyOptimizationConst = (2 * Real.sqrt 2 + 1 + Real.sqrt (57 + 36 * Real.sqrt 2)) / 4 := by
  rfl

/-- `C₁` satisfies the quadratic equation `C₁^2 = (√2 + 1/2) C₁ + (1 + √2)^2`. -/
theorem cayleyOptimizationConst_sq :
    cayleyOptimizationConst ^ 2 =
      (Real.sqrt 2 + 1 / 2) * cayleyOptimizationConst + (1 + Real.sqrt 2) ^ 2 := by
  rw [cayleyOptimizationConst_def]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrad_nn : 0 ≤ 57 + 36 * Real.sqrt 2 := by positivity
  have hrad : Real.sqrt (57 + 36 * Real.sqrt 2) ^ 2 = 57 + 36 * Real.sqrt 2 :=
    Real.sq_sqrt hrad_nn
  set s := Real.sqrt 2
  set r := Real.sqrt (57 + 36 * s)
  nlinarith [hs2, hrad]

/-- `C₁` is a root of the quartic `4 x^4 - 4 x^3 - 31 x^2 - 20 x + 4`. -/
theorem cayleyOptimizationConst_isRoot :
    4 * cayleyOptimizationConst ^ 4 - 4 * cayleyOptimizationConst ^ 3 -
      31 * cayleyOptimizationConst ^ 2 - 20 * cayleyOptimizationConst + 4 = 0 := by
  have hq := cayleyOptimizationConst_sq
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set c := cayleyOptimizationConst
  set s := Real.sqrt 2
  have hlin : c ^ 2 - (1 / 2) * c - 3 = s * (c + 2) := by
    nlinarith [hq, hs2]
  have hsq : (c ^ 2 - (1 / 2) * c - 3) ^ 2 = (s * (c + 2)) ^ 2 := congrArg (· ^ 2) hlin
  have hrhs : (s * (c + 2)) ^ 2 = 2 * (c + 2) ^ 2 := by
    calc (s * (c + 2)) ^ 2 = s ^ 2 * (c + 2) ^ 2 := by ring
      _ = 2 * (c + 2) ^ 2 := by rw [hs2]
  rw [hrhs] at hsq
  linarith

/-- Numerical lower bound `3.554 < C₁`. -/
theorem cayleyOptimizationConst_gt : (3554 / 1000 : ℝ) < cayleyOptimizationConst := by
  rw [cayleyOptimizationConst_def]
  have hs2 : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hrad : (10388 / 1000 : ℝ) < Real.sqrt (57 + 36 * Real.sqrt 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  linarith

/-- `C₁` is the largest real root of `4 x^4 - 4 x^3 - 31 x^2 - 20 x + 4`. -/
theorem le_cayleyOptimizationConst_of_isRoot {x : ℝ}
    (hx : 4 * x ^ 4 - 4 * x ^ 3 - 31 * x ^ 2 - 20 * x + 4 = 0) :
    x ≤ cayleyOptimizationConst := by
  by_contra hlt
  push Not at hlt
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hq := cayleyOptimizationConst_sq
  have hc_gt : (3554 / 1000 : ℝ) < cayleyOptimizationConst := cayleyOptimizationConst_gt
  set c := cayleyOptimizationConst
  set s := Real.sqrt 2
  have hfac : 4 * x ^ 4 - 4 * x ^ 3 - 31 * x ^ 2 - 20 * x + 4 =
      4 * ((x ^ 2 - (s + 1 / 2) * x - (1 + s) ^ 2) *
        (x ^ 2 - (-s + 1 / 2) * x - (1 - s) ^ 2)) := by
    have hdiff : (x ^ 2 - (s + 1 / 2) * x - (1 + s) ^ 2) *
        (x ^ 2 - (-s + 1 / 2) * x - (1 - s) ^ 2) =
        (x ^ 2 - (1 / 2) * x - (1 + s ^ 2)) ^ 2 - s ^ 2 * (x + 2) ^ 2 := by ring
    rw [hdiff, hs2]
    ring
  have hf1 : 0 < x ^ 2 - (s + 1 / 2) * x - (1 + s) ^ 2 := by
    have hsub : x ^ 2 - (s + 1 / 2) * x - (1 + s) ^ 2 =
        (x - c) * (x + c - (s + 1 / 2)) := by linarith [hq]
    rw [hsub]
    exact mul_pos (by linarith) (by linarith)
  have hf2 : 0 < x ^ 2 - (-s + 1 / 2) * x - (1 - s) ^ 2 := by
    have h1 : (1 - s) ^ 2 < 1 := by nlinarith
    nlinarith
  have hpos : 0 < 4 * x ^ 4 - 4 * x ^ 3 - 31 * x ^ 2 - 20 * x + 4 := by
    rw [hfac]
    exact mul_pos (by norm_num) (mul_pos hf1 hf2)
  linarith

/-- Numerical bound `0.718 < 1 - 1 / C₁` (`latex.tex:150, 458`). -/
theorem one_sub_inv_cayleyOptimizationConst_gt :
    (718 / 1000 : ℝ) < 1 - 1 / cayleyOptimizationConst := by
  have hc : (3554 / 1000 : ℝ) < cayleyOptimizationConst := cayleyOptimizationConst_gt
  have hc_pos : 0 < cayleyOptimizationConst := by linarith
  have hinv : 1 / cayleyOptimizationConst < 1000 / 3554 := by
    rw [div_lt_div_iff₀ hc_pos (by norm_num)]
    linarith
  linarith

end CayleyConstant

/-! ### 2. Character Orthogonality and Cosine Sums (Eq. (5) & Lemma 4.4) -/

section CharacterCosineSums

private lemma addChar_pow_card_eq_one {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (χ : AddChar Γ ℂ) (v : Γ) :
    (χ v) ^ Fintype.card Γ = 1 := by
  have hcard : Fintype.card (Multiplicative Γ) = Fintype.card Γ :=
    Fintype.card_congr Multiplicative.toAdd
  have hpow : (Multiplicative.ofAdd v) ^ Fintype.card (Multiplicative Γ) = 1 := pow_card_eq_one
  have hmap := congrArg χ.toMonoidHom hpow
  rw [map_pow, map_one, AddChar.toMonoidHom_apply, toAdd_ofAdd, hcard] at hmap
  exact hmap

private lemma addChar_norm_eq_one {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    (χ : AddChar Γ ℂ) (v : Γ) : ‖χ v‖ = 1 := by
  have := Fintype.ofFinite Γ
  have hpow := congrArg norm (addChar_pow_card_eq_one χ v)
  rw [norm_pow, norm_one] at hpow
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hpow

private lemma addChar_ne_zero {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    (χ : AddChar Γ ℂ) (v : Γ) : χ v ≠ 0 := by
  intro h0
  have h := addChar_norm_eq_one χ v
  rw [h0, norm_zero] at h
  norm_num at h

private lemma addChar_neg_eq_conj {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    (χ : AddChar Γ ℂ) (v : Γ) :
    χ (-v) = starRingEnd ℂ (χ v) := by
  have hmul : χ v * χ (-v) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hconj : χ v * starRingEnd ℂ (χ v) = 1 := by
    rw [Complex.mul_conj', addChar_norm_eq_one χ v]
    simp
  exact mul_left_cancel₀ (addChar_ne_zero χ v) (hmul.trans hconj.symm)

private lemma addChar_eq_exp_arg {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    (χ : AddChar Γ ℂ) (v : Γ) :
    χ v = Complex.exp (Complex.I * (Complex.arg (χ v) : ℂ)) := by
  have h := Complex.norm_mul_exp_arg_mul_I (χ v)
  rw [addChar_norm_eq_one χ v, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h.symm

private lemma cos_eq_exp_re (x : ℝ) :
    Real.cos x = (Complex.exp (Complex.I * (x : ℂ))).re := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

/-- For an even function `d : Γ → ℝ` on a finite abelian group, `∑ v, d v * χ v` is real and
equals `∑ v, d v * (χ v).re` (`latex.tex:447`). -/
theorem sum_mul_addChar_eq_re {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {d : Γ → ℝ} (heven : ∀ v : Γ, d (-v) = d v) (χ : AddChar Γ ℂ) :
    ∑ v : Γ, (d v : ℂ) * χ v = ((∑ v : Γ, d v * (χ v).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.re_sum]
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    have hneg : ∑ v : Γ, d v * (χ v).im = -∑ v : Γ, d v * (χ v).im := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.neg Γ) _ _ fun v ↦ ?_
      simp only [Equiv.neg_apply, heven v, addChar_neg_eq_conj, Complex.conj_im]
      ring
    linarith

private lemma addChar_zsmul_eq_exp {Γ : Type*} [AddCommGroup Γ] {χ : AddChar Γ ℂ} {θ : Γ → ℝ}
    (hθ : ∀ v : Γ, χ v = Complex.exp (Complex.I * (θ v : ℂ))) (m : ℤ) (v : Γ) :
    χ (m • v) = Complex.exp (Complex.I * ((m : ℝ) * θ v : ℂ)) := by
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, Int.cast_natCast, AddChar.map_nsmul_eq_pow,
      hθ v, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  | negSucc n =>
    rw [negSucc_zsmul]
    have hinv : χ (-((n + 1) • v)) = (χ ((n + 1) • v))⁻¹ := by
      have hmul : χ ((n + 1) • v) * χ (-((n + 1) • v)) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      exact eq_inv_of_mul_eq_one_right hmul
    rw [hinv, AddChar.map_nsmul_eq_pow, hθ v, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; push_cast; ring

/-- Orthogonality of cosine sums for a character on a finite abelian group
(Eq. (5), `latex.tex:489`). -/
theorem avg_cos_add_zsmul_eq {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {χ : AddChar Γ ℂ} {θ : Γ → ℝ}
    (hθ : ∀ v : Γ, χ v = Complex.exp (Complex.I * (θ v : ℂ))) (γ : ℝ) (m : ℤ) :
    (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (γ + (m : ℝ) * θ v) =
      if ∀ v : Γ, χ (m • v) = 1 then Real.cos γ else 0 := by
  classical
  let ψ : AddChar Γ ℂ :=
    { toFun := fun v ↦ χ (m • v)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by rw [smul_add, AddChar.map_add_eq_mul] }
  have hsum_ψ : ∑ v : Γ, χ (m • v) = if ψ = 0 then (Fintype.card Γ : ℂ) else 0 :=
    AddChar.sum_eq_ite ψ
  have hre_sum : ∑ v : Γ, Real.cos (γ + (m : ℝ) * θ v) =
      (Complex.exp (Complex.I * (γ : ℂ)) * ∑ v : Γ, χ (m • v)).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [cos_eq_exp_re, addChar_zsmul_eq_exp hθ m v, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hiff : ψ = 0 ↔ ∀ v : Γ, χ (m • v) = 1 := AddChar.eq_zero_iff
  have hcard_ne : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hre_sum, hsum_ψ]
  by_cases hall : ∀ v : Γ, χ (m • v) = 1
  · have hψ0 : ψ = 0 := hiff.mpr hall
    simp only [hψ0, ↓reduceIte, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, ← cos_eq_exp_re]
    field_simp [hcard_ne]
  · have hψ_ne : ψ ≠ 0 := fun h ↦ hall (hiff.mp h)
    simp [hψ_ne, hall]

/-- The trigonometric weight `g(A, B, α, β) = (A + B cos(α + β) - B (cos α + cos β) / √2)^2`
used in Section 4.2 (`latex.tex:475`). -/
noncomputable def cayleyTrigWeight (A B α β : ℝ) : ℝ :=
  (A + B * Real.cos (α + β) - B * (Real.cos α + Real.cos β) / Real.sqrt 2) ^ 2

theorem cayleyTrigWeight_def (A B α β : ℝ) :
    cayleyTrigWeight A B α β =
      (A + B * Real.cos (α + β) - B * (Real.cos α + Real.cos β) / Real.sqrt 2) ^ 2 := by rfl

theorem cayleyTrigWeight_nonneg (A B α β : ℝ) : 0 ≤ cayleyTrigWeight A B α β := by
  rw [cayleyTrigWeight_def]
  exact sq_nonneg _

theorem cayleyTrigWeight_comm (A B α β : ℝ) :
    cayleyTrigWeight A B α β = cayleyTrigWeight A B β α := by
  rw [cayleyTrigWeight_def, cayleyTrigWeight_def, add_comm α β, add_comm (Real.cos α) (Real.cos β)]

private lemma cos_sq_eq (x : ℝ) : Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 := by
  linarith [Real.cos_two_mul x]

private lemma two_mul_cos_mul_cos (x y : ℝ) :
    2 * Real.cos x * Real.cos y = Real.cos (x + y) + Real.cos (x - y) := by
  rw [Real.cos_add, Real.cos_sub]; ring

private lemma inv_sqrt_two_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [inv_eq_one_div, div_eq_div_iff hs2_ne (by norm_num)]
  nlinarith [hs2_sq]

private lemma cayleyTrigWeight_expansion (A B α β : ℝ) :
    cayleyTrigWeight A B α β =
      (A ^ 2 + B ^ 2) - (A * B * Real.sqrt 2 + B ^ 2 / Real.sqrt 2) * (Real.cos α + Real.cos β) +
      (2 * A * B + B ^ 2 / 2) * Real.cos (α + β) +
      (B ^ 2 / 4) * (Real.cos (2 * α) + Real.cos (2 * β)) +
      (B ^ 2 / 2) * (Real.cos (α - β) + Real.cos (2 * α + 2 * β)) -
      (B ^ 2 / Real.sqrt 2) * (Real.cos (2 * α + β) + Real.cos (α + 2 * β)) := by
  rw [cayleyTrigWeight_def]
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiv : ∀ x : ℝ, x / Real.sqrt 2 = x * (Real.sqrt 2 / 2) := fun x ↦ by
    rw [div_eq_mul_inv, inv_sqrt_two_eq]
  simp only [hdiv]
  have hc1 : Real.cos α ^ 2 = (1 + Real.cos (2 * α)) / 2 := cos_sq_eq α
  have hc2 : Real.cos β ^ 2 = (1 + Real.cos (2 * β)) / 2 := cos_sq_eq β
  have hc12 : Real.cos (α + β) ^ 2 = (1 + Real.cos (2 * α + 2 * β)) / 2 := by
    rw [cos_sq_eq (α + β), show 2 * (α + β) = 2 * α + 2 * β by ring]
  have h12 : 2 * Real.cos α * Real.cos β = Real.cos (α + β) + Real.cos (α - β) :=
    two_mul_cos_mul_cos α β
  have h12_1 : 2 * Real.cos (α + β) * Real.cos α = Real.cos (2 * α + β) + Real.cos β := by
    have h := two_mul_cos_mul_cos (α + β) α
    rw [show α + β - α = β by ring, show α + β + α = 2 * α + β by ring] at h
    exact h
  have h12_2 : 2 * Real.cos (α + β) * Real.cos β = Real.cos (α + 2 * β) + Real.cos α := by
    have h := two_mul_cos_mul_cos (α + β) β
    rw [show α + β - β = α by ring, show α + β + β = α + 2 * β by ring] at h
    exact h
  linear_combination
    B ^ 2 * hc12 +
    (B ^ 2 / 2) * hc1 +
    (B ^ 2 / 2) * hc2 +
    (B ^ 2 / 2) * h12 -
    (B ^ 2 * Real.sqrt 2 / 2) * h12_1 -
    (B ^ 2 * Real.sqrt 2 / 2) * h12_2 +
    (B ^ 2 * (Real.cos α + Real.cos β) ^ 2 / 4) * hs2_sq

private lemma not_forall_zsmul_eq_one_of_sq_ne_one {Γ : Type*} [AddCommGroup Γ]
    {χ : AddChar Γ ℂ} (hχ2 : χ ^ 2 ≠ 1)
    {m : ℤ} (hm : m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2) :
    ¬ ∀ v : Γ, χ (m • v) = 1 := by
  intro hall
  apply hχ2
  rw [AddChar.eq_one_iff]
  intro v
  rw [pow_apply]
  rcases hm with rfl | rfl | rfl | rfl
  · have hv : χ v = 1 := by simpa using hall v
    simp [hv]
  · have hv : χ v = 1 := by
      have h := hall (-v)
      simpa using h
    simp [hv]
  · have h := hall v
    simpa [two_zsmul, AddChar.map_add_eq_mul, sq] using h
  · have h := hall (-v)
    have h2 : (-2 : ℤ) • (-v) = v + v := by abel
    rw [h2, AddChar.map_add_eq_mul, ← sq] at h
    exact h

private lemma avg_cos_vanish {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {χ : AddChar Γ ℂ} {θ : Γ → ℝ} (hχ2 : χ ^ 2 ≠ 1)
    (hθ : ∀ v : Γ, χ v = Complex.exp (Complex.I * (θ v : ℂ)))
    (γ : ℝ) {m : ℤ} (hm : m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2) :
    (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (γ + (m : ℝ) * θ v) = 0 := by
  rw [avg_cos_add_zsmul_eq hθ γ m]
  simp [not_forall_zsmul_eq_one_of_sq_ne_one hχ2 hm]

private lemma avg_const {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (c : ℝ) :
    (1 / (Fintype.card Γ : ℝ)) * ∑ _v : Γ, c = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hne]

/-- First averaged trigonometric sum (Eq. (6), `latex.tex:499`). -/
theorem cayleyTrigWeight_first_sum {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {χ : AddChar Γ ℂ} {θ : Γ → ℝ} (hχ2 : χ ^ 2 ≠ 1)
    (hθ : ∀ v : Γ, χ v = Complex.exp (Complex.I * (θ v : ℂ))) (A B φ : ℝ) :
    (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, cayleyTrigWeight A B φ (θ v) =
      (A ^ 2 + B ^ 2) - (A * B * Real.sqrt 2 + B ^ 2 / Real.sqrt 2) * Real.cos φ +
        (B ^ 2 / 4) * Real.cos (2 * φ) := by
  have hz1 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (θ v) = 0 := by
    simpa using avg_cos_vanish hχ2 hθ 0 (m := 1) (Or.inl rfl)
  have hz2 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (φ + θ v) = 0 := by
    simpa using avg_cos_vanish hχ2 hθ φ (m := 1) (Or.inl rfl)
  have hz3 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (2 * θ v) = 0 := by
    simpa using avg_cos_vanish hχ2 hθ 0 (m := 2) (Or.inr (Or.inr (Or.inl rfl)))
  have hz4 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (φ - θ v) = 0 := by
    simpa [sub_eq_add_neg] using avg_cos_vanish hχ2 hθ φ (m := -1) (Or.inr (Or.inl rfl))
  have hz5 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (2 * φ + 2 * θ v) = 0 := by
    simpa using avg_cos_vanish hχ2 hθ (2 * φ) (m := 2) (Or.inr (Or.inr (Or.inl rfl)))
  have hz6 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (2 * φ + θ v) = 0 := by
    simpa using avg_cos_vanish hχ2 hθ (2 * φ) (m := 1) (Or.inl rfl)
  have hz7 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (φ + 2 * θ v) = 0 := by
    simpa using avg_cos_vanish hχ2 hθ φ (m := 2) (Or.inr (Or.inr (Or.inl rfl)))
  have hcA := avg_const (Γ := Γ) (A ^ 2)
  have hcB := avg_const (Γ := Γ) (B ^ 2)
  have hc2 := avg_const (Γ := Γ) (Real.cos φ)
  have hc3 := avg_const (Γ := Γ) (Real.cos (2 * φ))
  have hm : ∀ (k : ℝ) (f : Γ → ℝ),
      (1 / (Fintype.card Γ : ℝ)) * (k * ∑ v : Γ, f v) =
        k * ((1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, f v) := fun k f ↦ by ring
  simp only [cayleyTrigWeight_expansion, mul_add, sub_add_eq_sub_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [mul_sub, mul_add, hcA, hcB, hm, hc2, hc3, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
  ring

/-- Second averaged trigonometric sum (Eq. (7), `latex.tex:503`). -/
theorem cayleyTrigWeight_second_sum {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {χ : AddChar Γ ℂ} {θ : Γ → ℝ} (hχ2 : χ ^ 2 ≠ 1)
    (hθ : ∀ v : Γ, χ v = Complex.exp (Complex.I * (θ v : ℂ))) (A B φ : ℝ) :
    (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, cayleyTrigWeight A B (φ - θ v) (θ v) =
      (A ^ 2 + B ^ 2) + (2 * A * B + B ^ 2 / 2) * Real.cos φ +
        (B ^ 2 / 2) * Real.cos (2 * φ) := by
  have hz1 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (φ - θ v) = 0 := by
    simpa [sub_eq_add_neg] using avg_cos_vanish hχ2 hθ φ (m := -1) (Or.inr (Or.inl rfl))
  have hz2 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (θ v) = 0 := by
    simpa using avg_cos_vanish hχ2 hθ 0 (m := 1) (Or.inl rfl)
  have hz3 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (2 * φ - 2 * θ v) = 0 := by
    have h := avg_cos_vanish hχ2 hθ (2 * φ) (m := -2) (Or.inr (Or.inr (Or.inr rfl)))
    have heq : ∀ v : Γ, 2 * φ - 2 * θ v = 2 * φ + (-2 : ℤ) * θ v := fun v ↦ by push_cast; ring
    simpa [heq] using h
  have hz4 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (2 * θ v) = 0 := by
    simpa using avg_cos_vanish hχ2 hθ 0 (m := 2) (Or.inr (Or.inr (Or.inl rfl)))
  have hz5 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (φ - 2 * θ v) = 0 := by
    have h := avg_cos_vanish hχ2 hθ φ (m := -2) (Or.inr (Or.inr (Or.inr rfl)))
    have heq : ∀ v : Γ, φ - 2 * θ v = φ + (-2 : ℤ) * θ v := fun v ↦ by push_cast; ring
    simpa [heq] using h
  have hz6 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (2 * φ - θ v) = 0 := by
    have h := avg_cos_vanish hχ2 hθ (2 * φ) (m := -1) (Or.inr (Or.inl rfl))
    have heq : ∀ v : Γ, 2 * φ - θ v = 2 * φ + (-1 : ℤ) * θ v := fun v ↦ by push_cast; ring
    simpa [heq] using h
  have hz7 : (1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, Real.cos (φ + θ v) = 0 := by
    simpa using avg_cos_vanish hχ2 hθ φ (m := 1) (Or.inl rfl)
  have hsimpl : ∀ v : Γ, cayleyTrigWeight A B (φ - θ v) (θ v) =
      (A ^ 2 + B ^ 2) -
      (A * B * Real.sqrt 2 + B ^ 2 / Real.sqrt 2) * (Real.cos (φ - θ v) + Real.cos (θ v)) +
      (2 * A * B + B ^ 2 / 2) * Real.cos φ +
      (B ^ 2 / 4) * (Real.cos (2 * φ - 2 * θ v) + Real.cos (2 * θ v)) +
      (B ^ 2 / 2) * (Real.cos (φ - 2 * θ v) + Real.cos (2 * φ)) -
      (B ^ 2 / Real.sqrt 2) *
        (Real.cos (2 * φ - θ v) + Real.cos (φ + θ v)) := fun v ↦ by
    rw [cayleyTrigWeight_expansion]
    rw [show φ - θ v + θ v = φ by ring, show 2 * (φ - θ v) + 2 * θ v = 2 * φ by ring,
      show 2 * (φ - θ v) = 2 * φ - 2 * θ v by ring, show φ - θ v - θ v = φ - 2 * θ v by ring,
      show 2 * φ - 2 * θ v + θ v = 2 * φ - θ v by ring,
      show φ - θ v + 2 * θ v = φ + θ v by ring]
  have hcA := avg_const (Γ := Γ) (A ^ 2)
  have hcB := avg_const (Γ := Γ) (B ^ 2)
  have hc2 := avg_const (Γ := Γ) (Real.cos φ)
  have hc3 := avg_const (Γ := Γ) (Real.cos (2 * φ))
  have hm : ∀ (k : ℝ) (f : Γ → ℝ),
      (1 / (Fintype.card Γ : ℝ)) * (k * ∑ v : Γ, f v) =
        k * ((1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, f v) := fun k f ↦ by ring
  simp only [hsimpl, mul_add, sub_add_eq_sub_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp only [mul_sub, mul_add, hcA, hcB, hm, hc2, hc3, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
  ring

/-- Cancellation of `cos(2 φ)` in the averaged trigonometric weight difference
(Lemma 4.4, `latex.tex:484-506`). -/
theorem g_computation {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {χ : AddChar Γ ℂ} {θ : Γ → ℝ} (hχ2 : χ ^ 2 ≠ 1)
    (hθ : ∀ v : Γ, χ v = Complex.exp (Complex.I * (θ v : ℂ))) (A B φ : ℝ) :
    (1 / (Fintype.card Γ : ℝ)) *
      ∑ v : Γ, (2 * cayleyTrigWeight A B φ (θ v) - cayleyTrigWeight A B (φ - θ v) (θ v)) =
      (A ^ 2 + B ^ 2) -
        (2 * A * B * (1 + Real.sqrt 2) + B ^ 2 * (Real.sqrt 2 + 1 / 2)) * Real.cos φ := by
  have h1 := cayleyTrigWeight_first_sum hχ2 hθ A B φ
  have h2 := cayleyTrigWeight_second_sum hχ2 hθ A B φ
  have hsplit : (1 / (Fintype.card Γ : ℝ)) *
      ∑ v : Γ, (2 * cayleyTrigWeight A B φ (θ v) - cayleyTrigWeight A B (φ - θ v) (θ v)) =
      2 * ((1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, cayleyTrigWeight A B φ (θ v)) -
        ((1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, cayleyTrigWeight A B (φ - θ v) (θ v)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit, h1, h2, div_eq_mul_inv (B ^ 2) (Real.sqrt 2), inv_sqrt_two_eq]
  ring

end CharacterCosineSums

/-! ### 3. Lemma 4.3: Character Optimization Inequalities -/

section CayleyOptimization

/-- Lemma 4.3(a) (`\label{Cayley optimization}`, `latex.tex:440-441, 465-470`): for any nontrivial
order-`2` character `χ` (`χ ^ 2 = 1`) and subadditive function `d : Γ → ℝ`,
`0 ≤ ∑ v, d v * (1 - 3 * (χ v).re)`. -/
theorem cayley_optimization_order_two {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {d : Γ → ℝ}
    (hd_tri : ∀ u v : Γ, d (u + v) ≤ d u + d v)
    {χ : AddChar Γ ℂ} (hχ_ne : χ ≠ 0) (hχ2 : χ ^ 2 = 1) :
    0 ≤ ∑ v : Γ, d v * (1 - 3 * (χ v).re) := by
  classical
  have hpm : ∀ v : Γ, χ v = 1 ∨ χ v = -1 := fun v ↦ by
    have h := congrFun (congrArg DFunLike.coe hχ2) v
    simp only [pow_apply, one_apply] at h
    exact sq_eq_one_iff.mp h
  let S : Finset Γ := Finset.univ.filter fun v ↦ χ v = 1
  let Sc : Finset Γ := Finset.univ.filter fun v ↦ χ v = -1
  have hdisj : Disjoint S Sc := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 : χ v = 1 := (Finset.mem_filter.mp hv1).2
    have h2 : χ v = -1 := (Finset.mem_filter.mp hv2).2
    rw [h1] at h2
    norm_num at h2
  have hunion : S ∪ Sc = Finset.univ := by
    ext v
    simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hpm v
  have hSc_ne : Sc.Nonempty := by
    obtain ⟨u, hu⟩ := AddChar.ne_zero_iff.mp hχ_ne
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hpm u).resolve_left hu⟩⟩
  obtain ⟨u₀, hu₀Sc, hu₀_min⟩ := Finset.exists_min_image Sc d hSc_ne
  have hu₀_val : χ u₀ = -1 := (Finset.mem_filter.mp hu₀Sc).2
  have hsum_S_le : ∑ v ∈ S, d v ≤ 2 * ∑ u ∈ Sc, d u := by
    have hbij : ∑ v ∈ S, d v = ∑ u ∈ Sc, d (u₀ + u) := by
      symm
      refine Finset.sum_bij (fun u _ ↦ u₀ + u) ?_ ?_ ?_ ?_
      · intro u hu
        have hu_val : χ u = -1 := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [AddChar.map_add_eq_mul, hu₀_val, hu_val]
        norm_num
      · intro u₁ _ u₂ _ heq
        exact add_left_cancel heq
      · intro v hv
        have hv_val : χ v = 1 := (Finset.mem_filter.mp hv).2
        refine ⟨v - u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel u₀ v⟩
        have hmul : χ u₀ * χ (v - u₀) = χ v := by
          rw [← AddChar.map_add_eq_mul, add_sub_cancel]
        rw [hu₀_val, hv_val] at hmul
        linear_combination -hmul
      · intro _ _; rfl
    have h1 : ∑ u ∈ Sc, d (u₀ + u) ≤ ∑ u ∈ Sc, (d u₀ + d u) :=
      Finset.sum_le_sum fun u _ ↦ hd_tri u₀ u
    have h2 : ∑ u ∈ Sc, (d u₀ + d u) = (Sc.card : ℝ) * d u₀ + ∑ u ∈ Sc, d u := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h3 : (Sc.card : ℝ) * d u₀ ≤ ∑ u ∈ Sc, d u := by
      calc (Sc.card : ℝ) * d u₀ = ∑ _u ∈ Sc, d u₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Sc, d u := Finset.sum_le_sum fun u hu ↦ hu₀_min u hu
    linarith
  have hsplit : ∑ v : Γ, d v * (1 - 3 * (χ v).re) =
      (-2) * (∑ v ∈ S, d v) + 4 * (∑ u ∈ Sc, d u) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hS_part : ∑ v ∈ S, d v * (1 - 3 * (χ v).re) = (-2) * ∑ v ∈ S, d v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 : χ v = 1 := (Finset.mem_filter.mp hv).2
      rw [hv1, Complex.one_re]; ring
    have hSc_part : ∑ u ∈ Sc, d u * (1 - 3 * (χ u).re) = 4 * ∑ u ∈ Sc, d u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu1 : χ u = -1 := (Finset.mem_filter.mp hu).2
      rw [hu1, Complex.neg_re, Complex.one_re]; ring
    rw [hS_part, hSc_part]
  linarith

private lemma cayleyTrigWeight_arg_sub {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    (χ : AddChar Γ ℂ) (A B : ℝ) (w v : Γ) :
    cayleyTrigWeight A B (Complex.arg (χ (w - v))) (Complex.arg (χ v)) =
      cayleyTrigWeight A B (Complex.arg (χ w) - Complex.arg (χ v)) (Complex.arg (χ v)) := by
  rw [cayleyTrigWeight_def, cayleyTrigWeight_def]
  have hc1 : Real.cos (Complex.arg (χ (w - v)) + Complex.arg (χ v)) =
      Real.cos (Complex.arg (χ w) - Complex.arg (χ v) + Complex.arg (χ v)) := by
    rw [sub_add_cancel, cos_eq_exp_re, cos_eq_exp_re]
    congr 1
    calc Complex.exp (Complex.I * ((Complex.arg (χ (w - v)) + Complex.arg (χ v) : ℝ) : ℂ))
        = Complex.exp (Complex.I * (Complex.arg (χ (w - v)) : ℂ)) *
            Complex.exp (Complex.I * (Complex.arg (χ v) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = χ (w - v) * χ v := by rw [← addChar_eq_exp_arg, ← addChar_eq_exp_arg]
      _ = χ w := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
      _ = Complex.exp (Complex.I * (Complex.arg (χ w) : ℂ)) := addChar_eq_exp_arg χ w
  have hc2 : Real.cos (Complex.arg (χ (w - v))) =
      Real.cos (Complex.arg (χ w) - Complex.arg (χ v)) := by
    have hneg : χ (-v) = Complex.exp (-(Complex.I * (Complex.arg (χ v) : ℂ))) := by
      have hmul : χ v * χ (-v) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      calc χ (-v) = (χ v)⁻¹ := eq_inv_of_mul_eq_one_right hmul
        _ = (Complex.exp (Complex.I * (Complex.arg (χ v) : ℂ)))⁻¹ := by
          rw [← addChar_eq_exp_arg χ v]
        _ = Complex.exp (-(Complex.I * (Complex.arg (χ v) : ℂ))) := (Complex.exp_neg _).symm
    rw [cos_eq_exp_re, cos_eq_exp_re]
    congr 1
    calc Complex.exp (Complex.I * (Complex.arg (χ (w - v)) : ℂ))
        = χ (w - v) := (addChar_eq_exp_arg χ (w - v)).symm
      _ = χ w * χ (-v) := by rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
      _ = Complex.exp (Complex.I * (Complex.arg (χ w) : ℂ)) *
            Complex.exp (-(Complex.I * (Complex.arg (χ v) : ℂ))) := by
          rw [← addChar_eq_exp_arg χ w, hneg]
      _ = Complex.exp (Complex.I * ((Complex.arg (χ w) - Complex.arg (χ v) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hc1, hc2]

/-- Lemma 4.3(b) (`\label{Cayley optimization}`, `latex.tex:443-446, 508-513`): for any character
`χ` with `χ ^ 2 ≠ 1` and subadditive `d : Γ → ℝ`, `0 ≤ ∑ v, d v * (1 - C₁ * (χ v).re)`. -/
theorem cayley_optimization_order_gt_two {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {d : Γ → ℝ}
    (hd_tri : ∀ u v : Γ, d (u + v) ≤ d u + d v)
    {χ : AddChar Γ ℂ} (hχ2 : χ ^ 2 ≠ 1) :
    0 ≤ ∑ v : Γ, d v * (1 - cayleyOptimizationConst * (χ v).re) := by
  let θ : Γ → ℝ := fun v ↦ Complex.arg (χ v)
  have hθ : ∀ v : Γ, χ v = Complex.exp (Complex.I * (θ v : ℂ)) := fun v ↦ addChar_eq_exp_arg χ v
  have hcos_re : ∀ u : Γ, Real.cos (θ u) = (χ u).re := fun u ↦ by
    rw [cos_eq_exp_re, ← hθ u]
  let A : ℝ := 1 + Real.sqrt 2
  let B : ℝ := cayleyOptimizationConst
  have h0 : 0 ≤ (1 / (Fintype.card Γ : ℝ)) *
      ∑ u : Γ, ∑ v : Γ, (d u + d v - d (u + v)) * cayleyTrigWeight A B (θ u) (θ v) :=
    mul_nonneg (by positivity) <|
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (sub_nonneg.mpr (hd_tri u v)) (cayleyTrigWeight_nonneg A B (θ u) (θ v))
  have hpart1 : (1 / (Fintype.card Γ : ℝ)) *
      ∑ u : Γ, ∑ v : Γ, d u * cayleyTrigWeight A B (θ u) (θ v) =
      ∑ u : Γ, d u * ((1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, cayleyTrigWeight A B (θ u) (θ v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum]; ring
  have hpart2 : (1 / (Fintype.card Γ : ℝ)) *
      ∑ u : Γ, ∑ v : Γ, d v * cayleyTrigWeight A B (θ u) (θ v) =
      ∑ u : Γ, d u * ((1 / (Fintype.card Γ : ℝ)) * ∑ v : Γ, cayleyTrigWeight A B (θ u) (θ v)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsym : ∑ v : Γ, cayleyTrigWeight A B (θ v) (θ u) =
        ∑ v : Γ, cayleyTrigWeight A B (θ u) (θ v) :=
      Finset.sum_congr rfl fun v _ ↦ cayleyTrigWeight_comm A B (θ v) (θ u)
    rw [hsym]; ring
  have hpart3 : (1 / (Fintype.card Γ : ℝ)) *
      ∑ u : Γ, ∑ v : Γ, d (u + v) * cayleyTrigWeight A B (θ u) (θ v) =
      ∑ u : Γ, d u * ((1 / (Fintype.card Γ : ℝ)) *
        ∑ v : Γ, cayleyTrigWeight A B (θ u - θ v) (θ v)) := by
    have hshift : ∑ u : Γ, ∑ v : Γ, d (u + v) * cayleyTrigWeight A B (θ u) (θ v) =
        ∑ w : Γ, ∑ v : Γ, d w * cayleyTrigWeight A B (θ (w - v)) (θ v) := by
      rw [Finset.sum_comm]
      calc ∑ v : Γ, ∑ u : Γ, d (u + v) * cayleyTrigWeight A B (θ u) (θ v)
          = ∑ v : Γ, ∑ w : Γ, d w * cayleyTrigWeight A B (θ (w - v)) (θ v) :=
            Finset.sum_congr rfl fun v _ ↦
              Fintype.sum_equiv (Equiv.addRight v) _ _ fun u ↦ by
                simp only [Equiv.coe_addRight, add_sub_cancel_right]
        _ = ∑ w : Γ, ∑ v : Γ, d w * cayleyTrigWeight A B (θ (w - v)) (θ v) := Finset.sum_comm
    rw [hshift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum]
    have harg : ∑ v : Γ, cayleyTrigWeight A B (θ (u - v)) (θ v) =
        ∑ v : Γ, cayleyTrigWeight A B (θ u - θ v) (θ v) :=
      Finset.sum_congr rfl fun v _ ↦ cayleyTrigWeight_arg_sub χ A B u v
    rw [harg]; ring
  have hrearr : (1 / (Fintype.card Γ : ℝ)) *
      ∑ u : Γ, ∑ v : Γ, (d u + d v - d (u + v)) * cayleyTrigWeight A B (θ u) (θ v) =
      ∑ u : Γ, d u * ((1 / (Fintype.card Γ : ℝ)) *
        ∑ v : Γ, (2 * cayleyTrigWeight A B (θ u) (θ v) -
          cayleyTrigWeight A B (θ u - θ v) (θ v))) := by
    have hexp : ∑ u : Γ, ∑ v : Γ, (d u + d v - d (u + v)) * cayleyTrigWeight A B (θ u) (θ v) =
        (∑ u : Γ, ∑ v : Γ, d u * cayleyTrigWeight A B (θ u) (θ v)) +
        (∑ u : Γ, ∑ v : Γ, d v * cayleyTrigWeight A B (θ u) (θ v)) -
        (∑ u : Γ, ∑ v : Γ, d (u + v) * cayleyTrigWeight A B (θ u) (θ v)) := by
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hexp, mul_sub, mul_add, hpart1, hpart2, hpart3, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hrearr] at h0
  have hAB_pos : 0 < A ^ 2 + B ^ 2 := by
    have hB : 0 < B := by linarith [cayleyOptimizationConst_gt]
    positivity
  have hcoef : 2 * A * B * (1 + Real.sqrt 2) + B ^ 2 * (Real.sqrt 2 + 1 / 2) =
      cayleyOptimizationConst * (A ^ 2 + B ^ 2) := by
    have hq := cayleyOptimizationConst_sq
    simp only [A, B]
    linear_combination -cayleyOptimizationConst * hq
  have hsum_eq : ∑ u : Γ, d u * ((1 / (Fintype.card Γ : ℝ)) *
      ∑ v : Γ, (2 * cayleyTrigWeight A B (θ u) (θ v) -
        cayleyTrigWeight A B (θ u - θ v) (θ v))) =
      (A ^ 2 + B ^ 2) * ∑ u : Γ, d u * (1 - cayleyOptimizationConst * (χ u).re) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [g_computation hχ2 hθ A B (θ u), hcoef, hcos_re u]
    ring
  rw [hsum_eq] at h0
  exact nonneg_of_mul_nonneg_right h0 hAB_pos

end CayleyOptimization

/-! ### 4. Theorems 5.2 and 1.4: Spectral Gap Bounds for Translation-Invariant Metrics and Abelian
Cayley Graphs -/

section MainCayleyTheorems

private lemma sq_ne_one_of_odd_card {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (hodd : Odd (Fintype.card Γ)) {χ : AddChar Γ ℂ} (hχ_ne : χ ≠ 0) :
    χ ^ 2 ≠ 1 := by
  intro hχ2
  apply hχ_ne
  rw [AddChar.eq_zero_iff]
  intro v
  obtain ⟨k, hk⟩ := hodd
  have hcard : (χ v) ^ Fintype.card Γ = 1 := addChar_pow_card_eq_one χ v
  have hsq : (χ v) ^ 2 = 1 := by
    have h := congrFun (congrArg DFunLike.coe hχ2) v
    simpa [pow_apply, one_apply] using h
  rw [hk, pow_succ, pow_mul, hsq, one_pow, one_mul] at hcard
  exact hcard

/-- Spectral gap lower bound for translation-invariant metrics on finite abelian groups:
`∂_2(Γ, d) ≥ 2 / 3`, and if `|Γ|` is odd then `∂_2(Γ, d) > 0.718`
(Theorem 5.2, `latex.tex:529-530`). -/
theorem two_thirds_theorem_metric_spaces {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [Nontrivial Γ]
    [MetricSpace Γ] (hinv : ∀ u v w : Γ, dist (u + w) (v + w) = dist u v) :
    (2 / 3 : ℝ) ≤ metricSpectralGap Γ ∧
      (Odd (Fintype.card Γ) → (718 / 1000 : ℝ) < metricSpectralGap Γ) := by
  obtain ⟨χ, hχ_ne, hgapC⟩ := metricNormDistLap_eigenvalue_translation_invariant hinv
  let d : Γ → ℝ := fun v ↦ dist 0 v
  have hd_even : ∀ v : Γ, d (-v) = d v := fun v ↦ by
    simp only [d]
    have h := hinv 0 (-v) v
    simp only [zero_add, neg_add_cancel] at h
    rw [← h, dist_comm]
  have hd_tri : ∀ u v : Γ, d (u + v) ≤ d u + d v := fun u v ↦ by
    simp only [d]
    have h := dist_triangle (0 : Γ) u (u + v)
    have hshift : dist u (u + v) = dist 0 v := by
      have h1 := hinv 0 v u
      simpa [add_comm] using h1
    linarith
  have ht₀_pos : 0 < metricTransmission Γ 0 := metricTransmission_pos 0
  have ht₀_eq : metricTransmission Γ 0 = ∑ v : Γ, d v := metricTransmission_def 0
  have hgap_re : metricSpectralGap Γ =
      1 - (metricTransmission Γ 0)⁻¹ * ∑ v : Γ, d v * (χ v).re := by
    have hre := congrArg Complex.re hgapC
    rw [sum_mul_addChar_eq_re hd_even χ, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at hre
    simpa only [Complex.ofReal_re, Complex.sub_re, Complex.one_re] using hre
  have hgt2_bound : χ ^ 2 ≠ 1 → 1 - 1 / cayleyOptimizationConst ≤ metricSpectralGap Γ := by
    intro hχ2
    have hopt := cayley_optimization_order_gt_two hd_tri hχ2
    have hsum_le : cayleyOptimizationConst * ∑ v : Γ, d v * (χ v).re ≤ metricTransmission Γ 0 := by
      rw [ht₀_eq]
      have hexp : ∑ v : Γ, d v * (1 - cayleyOptimizationConst * (χ v).re) =
          (∑ v : Γ, d v) - cayleyOptimizationConst * ∑ v : Γ, d v * (χ v).re := by
        calc ∑ v : Γ, d v * (1 - cayleyOptimizationConst * (χ v).re)
            = ∑ v : Γ, (d v - cayleyOptimizationConst * (d v * (χ v).re)) :=
              Finset.sum_congr rfl fun v _ ↦ by ring
          _ = (∑ v : Γ, d v) - cayleyOptimizationConst * ∑ v : Γ, d v * (χ v).re := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hc_pos : 0 < cayleyOptimizationConst := by linarith [cayleyOptimizationConst_gt]
    have hdiv : (metricTransmission Γ 0)⁻¹ * ∑ v : Γ, d v * (χ v).re ≤
        1 / cayleyOptimizationConst := by
      rw [inv_mul_eq_div, div_le_div_iff₀ ht₀_pos hc_pos]
      linarith
    linarith [hgap_re]
  constructor
  · by_cases hχ2 : χ ^ 2 = 1
    · have hopt := cayley_optimization_order_two hd_tri hχ_ne hχ2
      have hsum_le : 3 * ∑ v : Γ, d v * (χ v).re ≤ metricTransmission Γ 0 := by
        rw [ht₀_eq]
        have hexp : ∑ v : Γ, d v * (1 - 3 * (χ v).re) =
            (∑ v : Γ, d v) - 3 * ∑ v : Γ, d v * (χ v).re := by
          calc ∑ v : Γ, d v * (1 - 3 * (χ v).re)
              = ∑ v : Γ, (d v - 3 * (d v * (χ v).re)) :=
                Finset.sum_congr rfl fun v _ ↦ by ring
            _ = (∑ v : Γ, d v) - 3 * ∑ v : Γ, d v * (χ v).re := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        linarith
      have hdiv : (metricTransmission Γ 0)⁻¹ * ∑ v : Γ, d v * (χ v).re ≤ 1 / 3 := by
        rw [inv_mul_eq_div, div_le_div_iff₀ ht₀_pos (by norm_num)]
        linarith
      linarith [hgap_re]
    · have hge := hgt2_bound hχ2
      have hgt := one_sub_inv_cayleyOptimizationConst_gt
      linarith
  · intro hodd
    have hge := hgt2_bound (sq_ne_one_of_odd_card hodd hχ_ne)
    exact lt_of_lt_of_le one_sub_inv_cayleyOptimizationConst_gt hge

private lemma addCayley_dist_add_right {Γ : Type*} [AddCommGroup Γ] {S : Set Γ}
    (hconn : (SimpleGraph.addCayley S).Connected) (u v w : Γ) :
    (SimpleGraph.addCayley S).dist (u + w) (v + w) = (SimpleGraph.addCayley S).dist u v := by
  let e : SimpleGraph.addCayley S ≃g SimpleGraph.addCayley S :=
    { toEquiv := Equiv.addRight w
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_addRight, add_comm a w, add_comm b w]
        exact SimpleGraph.addCayley_adj_add_iff_right }
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    have hle := (SimpleGraph.addCayley S).dist_le (p.map e.toHom)
    rw [SimpleGraph.Walk.length_map, hp] at hle
    exact hle
  · obtain ⟨p, hp⟩ := (hconn (u + w) (v + w)).exists_walk_length_eq_dist
    have hle := (SimpleGraph.addCayley S).dist_le (p.map e.symm.toHom)
    rw [SimpleGraph.Walk.length_map, hp] at hle
    have hu : e.symm.toHom (u + w) = u := by
      change (Equiv.addRight w).symm (u + w) = u
      simp
    have hv : e.symm.toHom (v + w) = v := by
      change (Equiv.addRight w).symm (v + w) = v
      simp
    rwa [hu, hv] at hle

/-- Conjecture 1.3 holds for Cayley graphs on finite abelian groups (additive convention):
`∂_2(Cay(Γ, S)) ≥ 2 / 3`, and if `|Γ|` is odd then `∂_2(Cay(Γ, S)) > 0.718`
(Theorem 1.4, `latex.tex:150-151`). -/
theorem two_thirds_theorem_addCayley {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [Nontrivial Γ]
    {S : Set Γ} (hconn : (SimpleGraph.addCayley S).Connected) :
    (2 / 3 : ℝ) ≤ (SimpleGraph.addCayley S).normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ∧
      (Odd (Fintype.card Γ) →
        (718 / 1000 : ℝ) <
          (SimpleGraph.addCayley S).normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩) := by
  let _ : MetricSpace Γ := graphMetricSpace hconn
  rw [← metricSpectralGap_graphMetricSpace hconn]
  refine two_thirds_theorem_metric_spaces (Γ := Γ) fun u v w ↦ ?_
  rw [graphMetricSpace_dist hconn, graphMetricSpace_dist hconn]
  exact_mod_cast addCayley_dist_add_right hconn u v w

/-- Conjecture 1.3 holds for Cayley graphs on finite abelian groups (multiplicative convention,
matching Definition 2.3): `∂_2(Cay(Γ, S)) ≥ 2 / 3`, and if `|Γ|` is odd then
`∂_2(Cay(Γ, S)) > 0.718` (Theorem 1.4, `latex.tex:150-151`). -/
theorem two_thirds_theorem_mulCayley {Γ : Type*} [CommGroup Γ] [Fintype Γ] [Nontrivial Γ]
    {S : Set Γ} (hconn : (SimpleGraph.mulCayley S).Connected) :
    (2 / 3 : ℝ) ≤ (SimpleGraph.mulCayley S).normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ∧
      (Odd (Fintype.card Γ) →
        (718 / 1000 : ℝ) <
          (SimpleGraph.mulCayley S).normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩) := by
  let S' : Set (Additive Γ) := Additive.toMul ⁻¹' S
  let e : SimpleGraph.mulCayley S ≃g SimpleGraph.addCayley S' :=
    { toEquiv := Additive.ofMul
      map_rel_iff' := fun {a b} ↦ by
        simp only [SimpleGraph.mulCayley_adj', SimpleGraph.addCayley_adj', S', Set.mem_preimage,
          ne_eq, EmbeddingLike.apply_eq_iff_eq]
        constructor
        · rintro ⟨hne, g, hg, h⟩
          exact ⟨hne, Additive.toMul g, hg, h⟩
        · rintro ⟨hne, g, hg, h⟩
          exact ⟨hne, Additive.ofMul g, hg, h⟩ }
  have hconn' : (SimpleGraph.addCayley S').Connected :=
    SimpleGraph.Connected.mk fun u v ↦
      ((hconn (Additive.toMul u) (Additive.toMul v)).map e.toHom)
  have hdist_eq : ∀ u v : Γ,
      (SimpleGraph.mulCayley S).dist u v =
        (SimpleGraph.addCayley S').dist (Additive.ofMul u) (Additive.ofMul v) := fun u v ↦ by
    apply le_antisymm
    · obtain ⟨p, hp⟩ := (hconn' (Additive.ofMul u) (Additive.ofMul v)).exists_walk_length_eq_dist
      have hle := (SimpleGraph.mulCayley S).dist_le (p.map e.symm.toHom)
      rw [SimpleGraph.Walk.length_map, hp] at hle
      exact hle
    · obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
      have hle := (SimpleGraph.addCayley S').dist_le (p.map e.toHom)
      rw [SimpleGraph.Walk.length_map, hp] at hle
      exact hle
  have htrans_eq : ∀ u : Γ,
      (SimpleGraph.mulCayley S).transmission u =
        (SimpleGraph.addCayley S').transmission (Additive.ofMul u) := fun u ↦ by
    rw [SimpleGraph.transmission_def, SimpleGraph.transmission_def]
    exact Fintype.sum_equiv Additive.ofMul _ _ fun v ↦ hdist_eq u v
  have hcard : Fintype.card (Additive Γ) = Fintype.card Γ := Fintype.card_congr Additive.toMul
  have heig_eq :
      (SimpleGraph.mulCayley S).normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ =
        (SimpleGraph.addCayley S').normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
    classical
    have hmat : (SimpleGraph.mulCayley S).normDistLapMatrix =
        Matrix.reindex Additive.ofMul.symm Additive.ofMul.symm
          (SimpleGraph.addCayley S').normDistLapMatrix := by
      ext u v
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      by_cases huv : u = v
      · subst huv
        rw [(SimpleGraph.mulCayley S).normDistLapMatrix_apply_self_of_transmission_pos
            (hconn.transmission_pos u),
          (SimpleGraph.addCayley S').normDistLapMatrix_apply_self_of_transmission_pos
            (hconn'.transmission_pos (Additive.ofMul u))]
      · have huv' : Additive.ofMul u ≠ Additive.ofMul v := fun h ↦ huv (Additive.ofMul.injective h)
        rw [(SimpleGraph.mulCayley S).normDistLapMatrix_apply_of_ne huv,
          (SimpleGraph.addCayley S').normDistLapMatrix_apply_of_ne huv',
          hdist_eq u v, htrans_eq u, htrans_eq v]
    have hspec := Matrix.IsHermitian.eigenvaluesInc_reindex
      (SimpleGraph.addCayley S').isHermitian_normDistLapMatrix Additive.ofMul.symm
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmat
      (SimpleGraph.mulCayley S).isHermitian_normDistLapMatrix
      ((SimpleGraph.addCayley S').isHermitian_normDistLapMatrix.reindex Additive.ofMul.symm)
    rw [SimpleGraph.normDistLapEigenvalue_def, SimpleGraph.normDistLapEigenvalue_def]
    have h1 := congrFun hcongr ⟨1, Fintype.one_lt_card⟩
    have h2 := hspec ⟨1, Fintype.one_lt_card⟩
    simpa only [Fin.cast_mk] using h1.trans h2
  rw [heig_eq, ← hcard]
  exact two_thirds_theorem_addCayley hconn'

end MainCayleyTheorems

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness for Theorems 1.1, 1.2, 2.2, and 5.1: the complete bipartite graph
`K_{2, 2}` on `Fin 2 ⊕ Fin 2` is finite, nontrivial, and connected. -/
theorem nonvacuity_cheeger_and_spectral_gap :
    ∃ G : SimpleGraph (Fin 2 ⊕ Fin 2), G.Connected ∧
      (4 : ℝ) / (3 * 4 - 4) = distCheeger G ∧
      (9 - 4 * Real.sqrt 2) / 7 ≤ G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  have hG : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have h0 : ∀ z : Fin 2 ⊕ Fin 2, G.Reachable z (.inr 0) := fun z ↦ by
      cases z with
      | inl i => exact SimpleGraph.Adj.reachable (by simp [G])
      | inr j =>
        exact (SimpleGraph.Adj.reachable (v := .inl 0) (by simp [G])).trans
          (SimpleGraph.Adj.reachable (by simp [G]))
    exact (h0 x).trans (h0 y).symm
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 2 * 2 := by decide
  have heq := (minimum_cheeger_constant_even_eq_iff hG (m := 2) (by omega) hcard).mpr
    ⟨SimpleGraph.Iso.refl⟩
  have h4 : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 4 := by norm_num [hcard]
  rw [h4] at heq
  exact ⟨G, hG, heq.symm, spectral_gap_theorem hG⟩

/-- Non-vacuity witness for Theorems 1.4 and 5.2 (including the odd-order sharpening `> 0.718`):
the 5-cycle `Cay(ZMod 5, {1, -1})` is a connected Cayley graph on an odd-order abelian group. -/
theorem nonvacuity_odd_abelian_cayley :
    let _ : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
    let S : Set (ZMod 5) := {1, -1}
    (SimpleGraph.addCayley S).Connected ∧
      Odd (Fintype.card (ZMod 5)) ∧
      (718 / 1000 : ℝ) <
        (SimpleGraph.addCayley S).normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
  intro _ S
  have hconn : (SimpleGraph.addCayley S).Connected := by
    have hadj : ∀ x : ZMod 5, (SimpleGraph.addCayley S).Adj x (x + 1) := fun x ↦ by
      rw [SimpleGraph.addCayley_adj']
      refine ⟨?_, 1, Or.inl rfl, Or.inl rfl⟩
      intro h
      have h1 : (1 : ZMod 5) = 0 := by linear_combination -h
      exact absurd h1 (by decide)
    have hreach0 : ∀ k : ℕ, (SimpleGraph.addCayley S).Reachable (0 : ZMod 5) (k : ZMod 5) := by
      intro k
      induction k with
      | zero => exact SimpleGraph.Reachable.refl 0
      | succ k ih =>
        rw [Nat.cast_succ]
        exact ih.trans (hadj (k : ZMod 5)).reachable
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hu : (SimpleGraph.addCayley S).Reachable (0 : ZMod 5) u := by
      simpa only [ZMod.natCast_zmod_val] using hreach0 u.val
    have hv : (SimpleGraph.addCayley S).Reachable (0 : ZMod 5) v := by
      simpa only [ZMod.natCast_zmod_val] using hreach0 v.val
    exact hu.symm.trans hv
  have hodd : Odd (Fintype.card (ZMod 5)) := ⟨2, by decide⟩
  exact ⟨hconn, hodd, (two_thirds_theorem_addCayley hconn).2 hodd⟩

end NonVacuity

end Papers.arxiv_2503_10895
