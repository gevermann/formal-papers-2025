module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szymon Pliś, Emil Zak, "Quantum Discrete
   Variable Representations", arXiv:2504.15841, https://arxiv.org/abs/2504.15841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2504_15841.GaussianDVR

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Laguerre and Laguerre Orthogonal Polynomials (Appendix B.I)

This module formalizes Appendix B.I (`main.tex:556-574`) of Pliś and Zak (arXiv:2504.15841):
generalized Laguerre polynomials `L_n^{(α)}` and standard Laguerre polynomials `L_n = L_n^{(0)}`.

## Main definitions
* `Papers.arxiv_2504_15841.realChoose`: real generalized binomial coefficient `r.choose k`.
* `Papers.arxiv_2504_15841.genLaguerre`: generalized Laguerre polynomial `L_n^{(α)} ∈ ℝ[X]`.
* `Papers.arxiv_2504_15841.laguerre`: standard Laguerre polynomial `L_n = L_n^{(0)} ∈ ℝ[X]`.
* `Papers.arxiv_2504_15841.laguerreMeasure`: weight measure `x^α e^{-x} χ_{(0,∞)} dx`.

## Main results
* `Papers.arxiv_2504_15841.genLaguerre_rodrigues`: Rodrigues formula (`main.tex:559`).
* `Papers.arxiv_2504_15841.genLaguerre_recurrence`: three-term recurrence (`main.tex:561`).
* `Papers.arxiv_2504_15841.genLaguerre_orthogonal` and `genLaguerre_l2Norm`:
  `L²(μ)` orthogonality and norm `√(Γ(α + n + 1) / Γ(n + 1))` for `α > -1` (`main.tex:562`).
* `Papers.arxiv_2504_15841.genLaguerre_orthoPolySystem`: `OrthogonalPolySystem` instance.
* `Papers.arxiv_2504_15841.sourceNote_genLaguerre_dvr_recurrence_counterexample` and
  `genLaguerre_dvr_recurrence`: disproof of the inverted norm-ratio typo in `main.tex:563` and
  the exact repaired DVR recurrence.
* `Papers.arxiv_2504_15841.laguerre_rodrigues`, `laguerre_recurrence`, `laguerre_l2Norm`,
  and `laguerre_dvr_recurrence`: `α = 0` specialization (`main.tex:567-574`).
-/

public section

namespace Papers.arxiv_2504_15841

open MeasureTheory Polynomial Set Filter
open scoped Topology ENNReal

/-- Generalized real binomial coefficient `C(r, k) = r(r - 1)⋯(r - k + 1) / k!`. -/
noncomputable def realChoose (r : ℝ) (k : ℕ) : ℝ :=
  (descPochhammer ℝ k).eval r / (k.factorial : ℝ)

/-- `realChoose r 0 = 1`. -/
@[simp]
theorem realChoose_zero (r : ℝ) : realChoose r 0 = 1 := by
  simp [realChoose]

/-- `realChoose r 1 = r`. -/
@[simp]
theorem realChoose_one (r : ℝ) : realChoose r 1 = r := by
  simp [realChoose]

/-- Relation between `realChoose` and the descending Pochhammer polynomial:
`realChoose r k = (descPochhammer ℝ k).eval r / k!`. -/
theorem realChoose_eq_descPochhammer_div (r : ℝ) (k : ℕ) :
    realChoose r k = (descPochhammer ℝ k).eval r / (k.factorial : ℝ) := by rfl

/-- Recurrence `(k + 1) * realChoose r (k + 1) = (r - k) * realChoose r k`. -/
theorem succ_mul_realChoose (r : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * realChoose r (k + 1) = (r - (k : ℝ)) * realChoose r k := by
  simp only [realChoose, descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast,
    Nat.factorial_succ, Nat.cast_mul]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hk, hf]

/-- Step relation `realChoose r (k + 1) = realChoose r k * (r - k) / (k + 1)`. -/
theorem realChoose_succ (r : ℝ) (k : ℕ) :
    realChoose r (k + 1) = realChoose r k * (r - (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
  have h := succ_mul_realChoose r k
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hk]
  linarith

/-- On natural numbers `n`, `realChoose (n : ℝ) k` equals `(n.choose k : ℝ)`. -/
theorem realChoose_natCast (n k : ℕ) : realChoose (n : ℝ) k = (n.choose k : ℝ) := by
  simp only [realChoose, descPochhammer_eval_eq_descFactorial]
  have h := Nat.descFactorial_eq_factorial_mul_choose n k
  have hcast : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast h
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [hcast, mul_div_cancel_left₀ _ hf]

/-- Pascal's identity for `realChoose`:
`realChoose (r + 1) (k + 1) = realChoose r (k + 1) + realChoose r k`. -/
theorem realChoose_pascal (r : ℝ) (k : ℕ) :
    realChoose (r + 1) (k + 1) = realChoose r (k + 1) + realChoose r k := by
  induction k with
  | zero =>
    simp only [zero_add, realChoose_one, realChoose_zero]
  | succ k ih =>
    have h1 := succ_mul_realChoose (r + 1) (k + 1)
    have h2 := succ_mul_realChoose r (k + 1)
    have h3 := succ_mul_realChoose r k
    have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk
    have hsub : (r + 1) - ((k + 1 : ℕ) : ℝ) = r - (k : ℝ) := by push_cast; ring
    have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1, hsub, ih]
    have hexp : ((k + 2 : ℕ) : ℝ) * (realChoose r (k + 2) + realChoose r (k + 1)) =
        ((k + 2 : ℕ) : ℝ) * realChoose r (k + 2) +
          (((k + 1 : ℕ) : ℝ) + 1) * realChoose r (k + 1) := by
      rw [← hk2]; ring
    rw [hexp, h2]
    have hlin : (r - (k : ℝ)) * (realChoose r (k + 1) + realChoose r k) =
        (r - ((k + 1 : ℕ) : ℝ)) * realChoose r (k + 1) +
          (((k + 1 : ℕ) : ℝ) + 1) * realChoose r (k + 1) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) * realChoose r (k + 1) = (r - (k : ℝ)) * realChoose r k := h3
      push_cast at hk1 ⊢
      linarith
    exact hlin

/-- Absorption identity `(k + 1) * realChoose (r + 1) (k + 1) = (r + 1) * realChoose r k`. -/
theorem succ_mul_realChoose_add_one (r : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * realChoose (r + 1) (k + 1) = (r + 1) * realChoose r k := by
  rw [realChoose_pascal, mul_add, succ_mul_realChoose]
  push_cast
  ring

/-- `k`-th iterated derivative of `t ↦ t ^ a` at `x > 0`:
`iteratedDeriv k (fun t ↦ t ^ a) x = (descPochhammer ℝ k).eval a * x ^ (a - k)`. -/
theorem iteratedDeriv_rpow_pos {a x : ℝ} (hx : 0 < x) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ a) x = (descPochhammer ℝ k).eval a * x ^ (a - (k : ℝ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun t : ℝ ↦ t ^ a) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (descPochhammer ℝ k).eval a * t ^ (a - (k : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact ih ht
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ (descPochhammer ℝ k).eval a * t ^ (a - (k : ℝ)))
        ((descPochhammer ℝ k).eval a * ((a - (k : ℝ)) * x ^ (a - (k : ℝ) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _
    rw [hd.deriv, descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
    have hexp : a - ((k + 1 : ℕ) : ℝ) = a - (k : ℝ) - 1 := by push_cast; ring
    rw [hexp]
    ring

/-- Explicit generalized Laguerre polynomial `L_n^{(α)} ∈ ℝ[X]` (`main.tex:559`):
`L_n^{(α)}(x) = ∑_{k=0}^n (-1)^k * C(n + α, n - k) / k! * x^k`. -/
noncomputable def genLaguerre (α : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    C ((-1 : ℝ) ^ k * realChoose ((n : ℝ) + α) (n - k) / (k.factorial : ℝ)) * X ^ k

/-- Coefficient formula for `genLaguerre α n`. -/
theorem genLaguerre_coeff (α : ℝ) (n k : ℕ) :
    (genLaguerre α n).coeff k =
      if k ≤ n then (-1 : ℝ) ^ k * realChoose ((n : ℝ) + α) (n - k) / (k.factorial : ℝ)
      else 0 := by
  simp only [genLaguerre, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [hkn]
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hkmem; exact absurd (Finset.mem_range.mpr (by omega)) hkmem
  · simp only [hkn, ite_false]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < n + 1 := Finset.mem_range.mp hj
    have hne : k ≠ j := by omega
    simp [hne]

/-- `L_0^{(α)} = 1`. -/
@[simp]
theorem genLaguerre_zero (α : ℝ) : genLaguerre α 0 = 1 := by
  simp [genLaguerre]

/-- `L_1^{(α)} = (α + 1) - X`. -/
theorem genLaguerre_one (α : ℝ) : genLaguerre α 1 = C (α + 1) - X := by
  simp only [genLaguerre, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [pow_zero, one_mul, Nat.sub_zero, realChoose_one, Nat.factorial_zero, Nat.cast_one,
    div_one, mul_one, pow_one, Nat.sub_self, realChoose_zero, Nat.factorial_one]
  ext k
  cases k with
  | zero => simp; ring
  | succ k => cases k <;> simp [sub_eq_add_neg]

/-- Degree of `genLaguerre α n` is `n` for every `α : ℝ`. -/
theorem genLaguerre_natDegree (α : ℝ) (n : ℕ) : (genLaguerre α n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [genLaguerre_coeff]
    simp [show ¬ k ≤ n by omega]
  · apply le_natDegree_of_ne_zero
    rw [genLaguerre_coeff]
    simp only [le_refl, ite_true, Nat.sub_self, realChoose_zero, mul_one]
    exact div_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Leading coefficient of `genLaguerre α n` is `(-1)^n / n!` (`main.tex:559`). -/
theorem genLaguerre_leadingCoeff (α : ℝ) (n : ℕ) :
    (genLaguerre α n).leadingCoeff = (-1 : ℝ) ^ n / (n.factorial : ℝ) := by
  rw [leadingCoeff, genLaguerre_natDegree, genLaguerre_coeff]
  simp

private lemma leibniz_rpow_exp (a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ a * Real.exp (-t)) x =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (descPochhammer ℝ i).eval a * (-1 : ℝ) ^ (k - i) *
          x ^ (a - (i : ℝ)) * Real.exp (-x) := by
  have hf : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ a) x :=
    Real.contDiffAt_rpow_const (Or.inl hx.ne')
  have hg : ContDiffAt ℝ k (fun t : ℝ ↦ Real.exp (-t)) x :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  have hmul : (fun t : ℝ ↦ t ^ a * Real.exp (-t)) =
      (fun t : ℝ ↦ t ^ a) * (fun t : ℝ ↦ Real.exp (-t)) := rfl
  rw [hmul, iteratedDeriv_mul hf hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp_eq : (fun t : ℝ ↦ Real.exp (-t)) = fun t : ℝ ↦ Real.exp ((-1 : ℝ) * t) := by
    ext t; ring_nf
  rw [iteratedDeriv_rpow_pos hx i, hexp_eq, iteratedDeriv_exp_const_mul (k - i) (-1)]
  simp only [neg_one_mul]
  ring

/-- Rodrigues' formula for generalized Laguerre polynomials (`main.tex:559`):
`L_n^{(α)}(x) = (x^{-α} e^x / n!) * (d/dx)^n (x^{n + α} e^{-x})` for `x > 0`. -/
theorem genLaguerre_rodrigues (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (genLaguerre α n).eval x =
      x ^ (-α) * Real.exp x / (n.factorial : ℝ) *
        iteratedDeriv n (fun t : ℝ ↦ t ^ ((n : ℝ) + α) * Real.exp (-t)) x := by
  rw [leibniz_rpow_exp ((n : ℝ) + α) n hx, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  simp only [genLaguerre, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub, hsub2]
  have hrpow : x ^ (-α) * x ^ ((n : ℝ) + α - ((n - k : ℕ) : ℝ)) = x ^ k := by
    rw [← Real.rpow_add hx]
    have hexp : -α + ((n : ℝ) + α - ((n - k : ℕ) : ℝ)) = (k : ℝ) := by
      have : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      rw [this]; ring
    rw [hexp, Real.rpow_natCast]
  have hexp_cancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hch : (n.choose (n - k) : ℝ) / (n.factorial : ℝ) =
      1 / (((n - k).factorial : ℝ) * (k.factorial : ℝ)) := by
    have hnat : n.choose (n - k) * ((n - k).factorial * k.factorial) = n.factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hkn
      rw [← Nat.choose_symm hkn] at h1
      calc n.choose (n - k) * ((n - k).factorial * k.factorial)
          = n.choose (n - k) * k.factorial * (n - k).factorial := by ring
        _ = n.factorial := h1
    have hcast : (n.choose (n - k) : ℝ) * (((n - k).factorial : ℝ) * (k.factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast hnat
    have hf1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hf3 : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hf1, hf2, hf3]
    linarith
  have hterm : x ^ (-α) * Real.exp x / (n.factorial : ℝ) *
      ((n.choose (n - k) : ℝ) * (descPochhammer ℝ (n - k)).eval ((n : ℝ) + α) * (-1 : ℝ) ^ k *
        x ^ ((n : ℝ) + α - ((n - k : ℕ) : ℝ)) * Real.exp (-x)) =
      ((-1 : ℝ) ^ k * ((descPochhammer ℝ (n - k)).eval ((n : ℝ) + α) *
        ((n.choose (n - k) : ℝ) / (n.factorial : ℝ)))) *
        (x ^ (-α) * x ^ ((n : ℝ) + α - ((n - k : ℕ) : ℝ))) *
        (Real.exp x * Real.exp (-x)) := by ring
  rw [hterm, hrpow, hexp_cancel, mul_one, hch]
  simp only [realChoose]
  ring

/-- Three-term recurrence for generalized Laguerre polynomials (`main.tex:561`):
`(n + 2) L_{n+2}^{(α)}(x) = (-x + 2(n+2) + α - 1) L_{n+1}^{(α)}(x) - (n + 2 + α - 1) L_n^{(α)}(x)`.
-/
theorem genLaguerre_recurrence (α : ℝ) (n : ℕ) :
    C (((n + 2 : ℕ) : ℝ)) * genLaguerre α (n + 2) =
      (-X + C (2 * ((n + 2 : ℕ) : ℝ) + α - 1)) * genLaguerre α (n + 1) -
        C (((n + 2 : ℕ) : ℝ) + α - 1) * genLaguerre α n := by
  ext k
  simp only [coeff_sub, coeff_C_mul, add_mul, neg_mul, coeff_add, coeff_neg]
  rw [genLaguerre_coeff, genLaguerre_coeff, genLaguerre_coeff]
  cases k with
  | zero =>
    simp only [Nat.zero_le, ite_true, Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero,
      Nat.cast_one, div_one, coeff_X_mul_zero, neg_zero, zero_add]
    have h1 := succ_mul_realChoose_add_one (((n + 1 : ℕ) : ℝ) + α) (n + 1)
    have h3 := succ_mul_realChoose_add_one ((n : ℝ) + α) n
    have ha1 : (((n + 2 : ℕ) : ℝ) + α) = (((n + 1 : ℕ) : ℝ) + α) + 1 := by push_cast; ring
    have ha2 : (((n + 1 : ℕ) : ℝ) + α) = ((n : ℝ) + α) + 1 := by push_cast; ring
    rw [ha1, h1]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrel : realChoose (((n + 1 : ℕ) : ℝ) + α) (n + 1) =
        (((n + 1 : ℕ) : ℝ) + α) / ((n + 1 : ℕ) : ℝ) * realChoose ((n : ℝ) + α) n := by
      rw [ha2]; field_simp [hn1]; linarith [h3]
    rw [hrel]
    have hgoal : (((n + 1 : ℕ) : ℝ) + α + 1) *
          ((((n + 1 : ℕ) : ℝ) + α) / ((n + 1 : ℕ) : ℝ) * realChoose ((n : ℝ) + α) n) =
        (2 * ((n + 2 : ℕ) : ℝ) + α - 1) *
            ((((n + 1 : ℕ) : ℝ) + α) / ((n + 1 : ℕ) : ℝ) * realChoose ((n : ℝ) + α) n) -
          (((n + 1 : ℕ) : ℝ) + α + 1 - 1) * realChoose ((n : ℝ) + α) n := by
      field_simp [hn1]
      push_cast
      ring
    exact hgoal
  | succ k =>
    rw [coeff_X_mul, genLaguerre_coeff]
    by_cases hk0 : k + 1 ≤ n
    · have hk1 : k + 1 ≤ n + 1 := by omega
      have hk2 : k + 1 ≤ n + 2 := by omega
      have hkk : k ≤ n + 1 := by omega
      simp only [hk0, hk1, hk2, hkk, ite_true]
      set m := n - (k + 1) with hm
      have hsub1 : n + 1 - (k + 1) = m + 1 := by omega
      have hsub2 : n + 2 - (k + 1) = m + 2 := by omega
      have hsubk : n + 1 - k = m + 2 := by omega
      rw [hsub1, hsub2, hsubk]
      set r := (n : ℝ) + α
      have hr1 : ((n + 1 : ℕ) : ℝ) + α = r + 1 := by dsimp [r]; push_cast; ring
      have hr2 : ((n + 2 : ℕ) : ℝ) + α = r + 2 := by dsimp [r]; push_cast; ring
      rw [hr1, hr2]
      have hc1 : realChoose (r + 1) (m + 1) = (r + 1) / ((m + 1 : ℕ) : ℝ) * realChoose r m := by
        have := succ_mul_realChoose_add_one r m
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm1]; linarith
      have hc2 : realChoose (r + 1) (m + 2) =
          realChoose (r + 1) (m + 1) * (r + 1 - ((m + 1 : ℕ) : ℝ)) / ((m + 2 : ℕ) : ℝ) :=
        realChoose_succ (r + 1) (m + 1)
      have hc3 : realChoose (r + 2) (m + 2) =
          (r + 2) / ((m + 2 : ℕ) : ℝ) * realChoose (r + 1) (m + 1) := by
        have := succ_mul_realChoose_add_one (r + 1) (m + 1)
        have hadd : r + 1 + 1 = r + 2 := by ring
        rw [hadd] at this
        have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm2]; linarith
      rw [hc3, hc2, hc1]
      have hn_eq : (n : ℝ) = (m : ℝ) + (k : ℝ) + 1 := by
        have : n = m + (k + 1) := by omega
        exact_mod_cast this
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
      have hk1f : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hk1f, pow_succ]
      have hk1ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hm2, hkf, hk1ne]
      dsimp only [r]
      push_cast
      rw [hn_eq]
      ring
    · by_cases hk1 : k + 1 = n + 1
      · have hkn : k = n := by omega
        subst hkn
        simp only [show ¬ k + 1 ≤ k by omega, le_refl, show k + 1 ≤ k + 2 by omega,
          show k ≤ k + 1 by omega, ite_false, ite_true, mul_zero, sub_zero, Nat.sub_self,
          realChoose_zero, mul_one, show k + 2 - (k + 1) = 1 by omega,
          show k + 1 - k = 1 by omega, realChoose_one]
        have hk1f : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hk1f, pow_succ]
        have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
        have hk1ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hkf, hk1ne]
        push_cast
        ring
      · by_cases hk2 : k + 1 = n + 2
        · have hkn : k = n + 1 := by omega
          subst hkn
          simp only [show ¬ n + 1 + 1 ≤ n by omega, show ¬ n + 1 + 1 ≤ n + 1 by omega,
            le_refl, ite_false, ite_true, mul_zero, sub_zero, add_zero, Nat.sub_self,
            realChoose_zero, mul_one]
          have hkf : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hpow : (-1 : ℝ) ^ (n + 2) = -((-1 : ℝ) ^ (n + 1)) := by rw [pow_succ]; ring
          change ((n + 2 : ℕ) : ℝ) * ((-1 : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ)) =
            -((-1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))
          rw [hkf, hpow]
          have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
          have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hf, hn2]
        · have h1 : ¬ k + 1 ≤ n := by omega
          have h2 : ¬ k + 1 ≤ n + 1 := by omega
          have h3 : ¬ k + 1 ≤ n + 2 := by omega
          have h4 : ¬ k ≤ n + 1 := by omega
          simp [h1, h2, h3, h4]

/-- Evaluated form of the generalized Laguerre three-term recurrence (`main.tex:561`). -/
theorem genLaguerre_eval_recurrence (α : ℝ) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (genLaguerre α n).eval x =
      ((-x + 2 * (n : ℝ) + α - 1) * (genLaguerre α (n - 1)).eval x -
        ((n : ℝ) + α - 1) * (genLaguerre α (n - 2)).eval x) / (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (fun p ↦ p.eval x) (genLaguerre_recurrence α m)
  simp only [eval_sub, eval_mul, eval_add, eval_neg, eval_X, eval_C] at h
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1, hsub2]
  have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-- Generalized Laguerre weight measure `μ_α = x^α e^{-x} χ_{(0,∞)} dx` (`main.tex:557`). -/
noncomputable def laguerreMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun x ↦ ENNReal.ofReal (x ^ α * Real.exp (-x))

/-- Integral with respect to `laguerreMeasure α` equals the weighted Lebesgue integral on
`(0, ∞)`. -/
theorem integral_laguerreMeasure_eq (α : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(laguerreMeasure α) = ∫ x in Ioi (0 : ℝ), f x * (x ^ α * Real.exp (-x)) := by
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ α * Real.exp (-x))) :=
    ((measurable_id.pow_const α).mul (Real.measurable_exp.comp measurable_neg)).ennreal_ofReal
  have hlt : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (x ^ α * Real.exp (-x)) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [laguerreMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hpos : 0 ≤ x ^ α * Real.exp (-x) :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) α) (Real.exp_pos _).le
  rw [ENNReal.toReal_ofReal hpos, smul_eq_mul, mul_comm]

private lemma integrableOn_poly_rpow_exp {s : ℝ} (hs : -1 < s) (p : Polynomial ℝ) :
    IntegrableOn (fun x : ℝ ↦ p.eval x * (x ^ s * Real.exp (-x))) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun x : ℝ ↦ (p + q).eval x * (x ^ s * Real.exp (-x))) =
        (fun x ↦ p.eval x * (x ^ s * Real.exp (-x))) +
          (fun x ↦ q.eval x * (x ^ s * Real.exp (-x))) := by
      ext x; simp [add_mul]
    rw [heq]
    exact hp.add hq
  | monomial n a =>
    have hgt : 0 < (n : ℝ) + s + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hG : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((n : ℝ) + s + 1 - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent hgt
    refine IntegrableOn.congr_fun (hG.const_mul a) (fun x hx ↦ ?_) measurableSet_Ioi
    simp only [eval_monomial]
    have hpow : x ^ n * x ^ s = x ^ ((n : ℝ) + s + 1 - 1) := by
      rw [show (n : ℝ) + s + 1 - 1 = (n : ℝ) + s by ring, Real.rpow_add hx, Real.rpow_natCast]
    calc a * (Real.exp (-x) * x ^ ((n : ℝ) + s + 1 - 1))
        = a * (x ^ n * x ^ s) * Real.exp (-x) := by rw [← hpow]; ring
      _ = a * x ^ n * (x ^ s * Real.exp (-x)) := by ring

private lemma tendsto_poly_rpow_exp_atTop (s : ℝ) (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ ↦ p.eval x * (x ^ s * Real.exp (-x))) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun x : ℝ ↦ (p + q).eval x * (x ^ s * Real.exp (-x))) =
        fun x ↦ p.eval x * (x ^ s * Real.exp (-x)) + q.eval x * (x ^ s * Real.exp (-x)) := by
      ext x; simp [add_mul]
    rw [heq]
    simpa using hp.add hq
  | monomial n a =>
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) + s) 1 one_pos).const_mul a
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [eval_monomial, neg_one_mul]
    rw [Real.rpow_add hx, Real.rpow_natCast]
    ring

private lemma ibp_iteratedDeriv_rpow_exp {α : ℝ} (hα : -1 < α) :
    ∀ (k m : ℕ) (p : Polynomial ℝ),
      ∫ x in Ioi (0 : ℝ),
          p.eval x * iteratedDeriv k (fun t : ℝ ↦ t ^ (((k + m : ℕ) : ℝ) + α) * Real.exp (-t)) x =
        (-1 : ℝ) ^ k * ∫ x in Ioi (0 : ℝ),
          (derivative^[k] p).eval x * (x ^ (((k + m : ℕ) : ℝ) + α) * Real.exp (-x))
  | 0, m, p => by simp
  | k + 1, m, p => by
    set a : ℝ := ((k + 1 + m : ℕ) : ℝ) + α
    let g : ℝ → ℝ := fun t ↦
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (descPochhammer ℝ i).eval a * (-1 : ℝ) ^ (k - i) *
          (t ^ (a - (i : ℝ)) * Real.exp (-t))
    let g' : ℝ → ℝ := fun t ↦
      ∑ i ∈ Finset.range (k + 2),
        ((k + 1).choose i : ℝ) * (descPochhammer ℝ i).eval a * (-1 : ℝ) ^ (k + 1 - i) *
          (t ^ (a - (i : ℝ)) * Real.exp (-t))
    have hg_eq : ∀ t ∈ Ioi (0 : ℝ),
        iteratedDeriv k (fun s : ℝ ↦ s ^ a * Real.exp (-s)) t = g t := by
      intro t ht
      rw [leibniz_rpow_exp a k ht]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hg'_eq : ∀ t ∈ Ioi (0 : ℝ),
        iteratedDeriv (k + 1) (fun s : ℝ ↦ s ^ a * Real.exp (-s)) t = g' t := by
      intro t ht
      rw [leibniz_rpow_exp a (k + 1) ht]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hg_hasDeriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
      intro t ht
      have hdiff : DifferentiableAt ℝ g t := by
        refine DifferentiableAt.fun_sum fun i _ ↦ ?_
        have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (a - (i : ℝ))) t :=
          (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).differentiableAt
        have hd2 : DifferentiableAt ℝ (fun s : ℝ ↦ Real.exp (-s)) t :=
          Real.differentiableAt_exp.comp t differentiableAt_id.neg
        exact (hd1.mul hd2).const_mul _
      have hev : g =ᶠ[𝓝 t] iteratedDeriv k (fun s : ℝ ↦ s ^ a * Real.exp (-s)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact (hg_eq s hs).symm
      have hd_eq : deriv g t = g' t := by
        rw [hev.deriv_eq, ← iteratedDeriv_succ, hg'_eq t ht]
      rw [← hd_eq]
      exact hdiff.hasDerivAt
    let F : ℝ → ℝ := fun t ↦ p.eval t * g t
    have hF0 : F 0 = 0 := by
      simp only [F, g, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpos : 0 < a - (i : ℝ) := by
        dsimp only [a]
        have : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [Real.zero_rpow hpos.ne', zero_mul, mul_zero, mul_zero]
    have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
      have hcont_sum : ∀ (s : Finset ℕ) (h : ℕ → ℝ → ℝ),
          (∀ i ∈ s, Continuous (h i)) → Continuous (fun t ↦ ∑ i ∈ s, h i t) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro h _; simpa using continuous_const
        | cons b s hb ih =>
          intro h hh
          have h1 := hh b (Finset.mem_cons_self b s)
          have h2 := ih h (fun i hi ↦ hh i (Finset.mem_cons_of_mem hi))
          have hadd : (fun t ↦ ∑ i ∈ Finset.cons b s hb, h i t) =
              fun t ↦ h b t + ∑ i ∈ s, h i t := by
            ext t; exact Finset.sum_cons hb
          rw [hadd]
          exact h1.add h2
      have hg_cont : Continuous g := by
        refine hcont_sum _ _ fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hnn : 0 ≤ a - (i : ℝ) := by
          dsimp only [a]
          have : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact continuous_const.mul
          ((Real.continuous_rpow_const hnn).mul (Real.continuous_exp.comp continuous_neg))
      exact (p.continuous.mul hg_cont).continuousWithinAt
    have hF_top : Tendsto F atTop (𝓝 0) := by
      have htend_sum : ∀ (s : Finset ℕ) (h : ℕ → ℝ → ℝ),
          (∀ i ∈ s, Tendsto (h i) atTop (𝓝 0)) → Tendsto (fun t ↦ ∑ i ∈ s, h i t) atTop (𝓝 0) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro h _; simp
        | cons b s hb ih =>
          intro h hh
          have h1 := hh b (Finset.mem_cons_self b s)
          have h2 := ih h (fun i hi ↦ hh i (Finset.mem_cons_of_mem hi))
          simpa only [Finset.sum_cons, add_zero] using h1.add h2
      have hsum : F = fun t ↦ ∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℝ) * (descPochhammer ℝ i).eval a * (-1 : ℝ) ^ (k - i)) *
            (p.eval t * (t ^ (a - (i : ℝ)) * Real.exp (-t))) := by
        ext t; simp only [F, g, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      exact htend_sum _ _ fun i _ ↦ by
        simpa using (tendsto_poly_rpow_exp_atTop (a - (i : ℝ)) p).const_mul _
    have hint1 : IntegrableOn (fun t : ℝ ↦ p.derivative.eval t * g t) (Ioi 0) := by
      have hsum : (fun t : ℝ ↦ p.derivative.eval t * g t) = fun t ↦ ∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℝ) * (descPochhammer ℝ i).eval a * (-1 : ℝ) ^ (k - i)) *
            (p.derivative.eval t * (t ^ (a - (i : ℝ)) * Real.exp (-t))) := by
        ext t; simp only [g, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      refine integrable_finsetSum _ fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs : -1 < a - (i : ℝ) := by
        dsimp only [a]
        have : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (integrableOn_poly_rpow_exp hs p.derivative).const_mul _
    have hint2 : IntegrableOn (fun t : ℝ ↦ p.eval t * g' t) (Ioi 0) := by
      have hsum : (fun t : ℝ ↦ p.eval t * g' t) = fun t ↦ ∑ i ∈ Finset.range (k + 2),
          (((k + 1).choose i : ℝ) * (descPochhammer ℝ i).eval a * (-1 : ℝ) ^ (k + 1 - i)) *
            (p.eval t * (t ^ (a - (i : ℝ)) * Real.exp (-t))) := by
        ext t; simp only [g', Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      refine integrable_finsetSum _ fun i hi ↦ ?_
      have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs : -1 < a - (i : ℝ) := by
        dsimp only [a]
        have : (i : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hik
        push_cast at this ⊢
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (integrableOn_poly_rpow_exp hs p).const_mul _
    have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont
      (fun t ht ↦ (p.hasDerivAt t).mul (hg_hasDeriv t ht)) (hint1.add hint2) hF_top
    rw [hF0, sub_zero, integral_add hint1 hint2] at hFTC
    have hstep : ∫ x in Ioi (0 : ℝ), p.eval x * g' x =
        -(∫ x in Ioi (0 : ℝ), p.derivative.eval x * g x) := by linarith
    have hcongr1 : ∫ x in Ioi (0 : ℝ),
          p.eval x * iteratedDeriv (k + 1) (fun t : ℝ ↦ t ^ a * Real.exp (-t)) x =
        ∫ x in Ioi (0 : ℝ), p.eval x * g' x :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hg'_eq t ht]
    have hcongr2 : ∫ x in Ioi (0 : ℝ), p.derivative.eval x * g x =
        ∫ x in Ioi (0 : ℝ),
          p.derivative.eval x * iteratedDeriv k (fun t : ℝ ↦ t ^ a * Real.exp (-t)) x :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hg_eq t ht]
    have ha_eq : a = ((k + (m + 1) : ℕ) : ℝ) + α := by
      dsimp only [a]; congr 1; norm_cast; omega
    have hih := ibp_iteratedDeriv_rpow_exp hα k (m + 1) p.derivative
    rw [hcongr1, hstep, hcongr2]
    have hrewrite : (fun t : ℝ ↦ t ^ a * Real.exp (-t)) =
        fun t : ℝ ↦ t ^ (((k + (m + 1) : ℕ) : ℝ) + α) * Real.exp (-t) := by
      ext t; rw [ha_eq]
    rw [hrewrite, hih]
    have hiter : derivative^[k] p.derivative = derivative^[k + 1] p :=
      (Function.iterate_succ_apply derivative k p).symm
    have hpow : -((-1 : ℝ) ^ k) = (-1 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    rw [hiter, ← neg_mul, hpow]
    congr 2
    ext x
    rw [← ha_eq]

/-- Integration-by-parts identity for generalized Laguerre polynomials (`α > -1`):
`∫_0^∞ p(x) L_n^{(α)}(x) x^α e^{-x} dx = ((-1)^n / n!) ∫_0^∞ p^{(n)}(x) x^{n+α} e^{-x} dx`. -/
theorem integral_poly_mul_genLaguerre_Ioi {α : ℝ} (hα : -1 < α) (n : ℕ) (p : Polynomial ℝ) :
    ∫ x in Ioi (0 : ℝ), p.eval x * (genLaguerre α n).eval x * (x ^ α * Real.exp (-x)) =
      ((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
        ∫ x in Ioi (0 : ℝ), (derivative^[n] p).eval x * (x ^ ((n : ℝ) + α) * Real.exp (-x)) := by
  have hcongr : ∫ x in Ioi (0 : ℝ),
        p.eval x * (genLaguerre α n).eval x * (x ^ α * Real.exp (-x)) =
      (n.factorial : ℝ)⁻¹ * ∫ x in Ioi (0 : ℝ),
        p.eval x * iteratedDeriv n (fun t : ℝ ↦ t ^ ((n : ℝ) + α) * Real.exp (-t)) x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [genLaguerre_rodrigues α n hx]
    have hxpow : x ^ (-α) * x ^ α = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    have hexp : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc p.eval x * (x ^ (-α) * Real.exp x / (n.factorial : ℝ) *
            iteratedDeriv n (fun t ↦ t ^ ((n : ℝ) + α) * Real.exp (-t)) x) *
            (x ^ α * Real.exp (-x))
        = (n.factorial : ℝ)⁻¹ * (p.eval x *
            iteratedDeriv n (fun t ↦ t ^ ((n : ℝ) + α) * Real.exp (-t)) x) *
            (x ^ (-α) * x ^ α) * (Real.exp x * Real.exp (-x)) := by ring
      _ = (n.factorial : ℝ)⁻¹ * (p.eval x *
            iteratedDeriv n (fun t ↦ t ^ ((n : ℝ) + α) * Real.exp (-t)) x) := by
          rw [hxpow, hexp, mul_one, mul_one]
  rw [hcongr]
  have hibp := ibp_iteratedDeriv_rpow_exp hα n 0 p
  simp only [add_zero] at hibp
  rw [hibp]
  ring

private lemma iterate_derivative_eq_C_factorial_mul_coeff (p : Polynomial ℝ) (n : ℕ)
    (hdeg : p.natDegree ≤ n) :
    derivative^[n] p = C ((n.factorial : ℝ) * p.coeff n) := by
  have hsum : p = ∑ i ∈ Finset.range (n + 1), C (p.coeff i) * X ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun i _ hi ↦ ?_
    have hgt : p.natDegree < i := by
      simp only [Finset.mem_range, not_lt] at hi
      omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
  have hlin : ∀ (m : ℕ) (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
      derivative^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, derivative^[m] (f i) := by
    intro m
    induction m with
    | zero => intro s f; simp
    | succ k ih =>
      intro s f
      simp only [Function.iterate_succ_apply']
      rw [ih, map_sum]
  have hC : ∀ (m : ℕ) (c : ℝ) (q : Polynomial ℝ),
      derivative^[m] (C c * q) = C c * derivative^[m] q := by
    intro m
    induction m with
    | zero => intro c q; simp
    | succ k ih => intro c q; simp only [Function.iterate_succ_apply', ih, derivative_C_mul]
  conv_lhs => rw [hsum]
  rw [hlin, Finset.sum_eq_single n]
  · rw [hC, iterate_derivative_X_pow_eq_C_mul, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self, ← map_mul, mul_comm]
  · intro i hi hne
    have hilt : i < n := by
      have := Finset.mem_range.mp hi
      omega
    rw [hC, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_eq_zero_iff_lt.mpr hilt]
    simp
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- `L²(μ_α)` orthogonality of generalized Laguerre polynomials for `α > -1` (`main.tex:557`). -/
theorem genLaguerre_orthogonal {α : ℝ} (hα : -1 < α) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, (genLaguerre α m).eval x * (genLaguerre α n).eval x ∂(laguerreMeasure α) = 0 := by
  rw [integral_laguerreMeasure_eq]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · rw [integral_poly_mul_genLaguerre_Ioi hα n (genLaguerre α m)]
    have hdeg : (genLaguerre α m).natDegree < n := by rw [genLaguerre_natDegree]; exact hlt
    rw [iterate_derivative_eq_zero hdeg]
    simp
  · have hcomm : (fun x : ℝ ↦ (genLaguerre α m).eval x * (genLaguerre α n).eval x *
        (x ^ α * Real.exp (-x))) =
      fun x : ℝ ↦ (genLaguerre α n).eval x * (genLaguerre α m).eval x *
        (x ^ α * Real.exp (-x)) := by ext x; ring
    rw [hcomm, integral_poly_mul_genLaguerre_Ioi hα m (genLaguerre α n)]
    have hdeg : (genLaguerre α n).natDegree < m := by rw [genLaguerre_natDegree]; exact hgt
    rw [iterate_derivative_eq_zero hdeg]
    simp

/-- Squared `L²(μ_α)` norm of generalized Laguerre polynomials for `α > -1` (`main.tex:562`):
`‖L_n^{(α)}‖²_{L²(μ_α)} = Γ(α + n + 1) / Γ(n + 1)`. -/
theorem genLaguerre_l2NormSq {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∫ x, (genLaguerre α n).eval x * (genLaguerre α n).eval x ∂(laguerreMeasure α) =
      Real.Gamma (α + (n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1) := by
  rw [integral_laguerreMeasure_eq, integral_poly_mul_genLaguerre_Ioi hα n (genLaguerre α n)]
  have hdeg : (genLaguerre α n).natDegree ≤ n := (genLaguerre_natDegree α n).le
  rw [iterate_derivative_eq_C_factorial_mul_coeff _ n hdeg]
  have hcoeff : (genLaguerre α n).coeff n = (-1 : ℝ) ^ n / (n.factorial : ℝ) := by
    rw [genLaguerre_coeff]; simp
  rw [hcoeff]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hconst : (n.factorial : ℝ) * ((-1 : ℝ) ^ n / (n.factorial : ℝ)) = (-1 : ℝ) ^ n := by
    field_simp [hf]
  rw [hconst]
  simp only [eval_C, integral_const_mul]
  have hGamma_pos : 0 < α + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint : ∫ x in Ioi (0 : ℝ), x ^ ((n : ℝ) + α) * Real.exp (-x) =
      Real.Gamma (α + (n : ℝ) + 1) := by
    rw [Real.Gamma_eq_integral hGamma_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hexp : α + (n : ℝ) + 1 - 1 = (n : ℝ) + α := by ring
    rw [hexp, mul_comm]
  rw [hint, Real.Gamma_nat_eq_factorial]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ n / (n.factorial : ℝ) * ((-1 : ℝ) ^ n * Real.Gamma (α + (n : ℝ) + 1))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.Gamma (α + (n : ℝ) + 1) / (n.factorial : ℝ)) := by
        ring
    _ = Real.Gamma (α + (n : ℝ) + 1) / (n.factorial : ℝ) := by rw [hsq, one_mul]

/-- `L²(μ_α)` norm of generalized Laguerre polynomials for `α > -1` (`main.tex:562`):
`‖L_n^{(α)}‖_{L²(μ_α)} = √(Γ(α + n + 1) / Γ(n + 1))`. -/
theorem genLaguerre_l2Norm {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Real.sqrt (∫ x, (genLaguerre α n).eval x ^ 2 ∂(laguerreMeasure α)) =
      Real.sqrt (Real.Gamma (α + (n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1)) := by
  have hsq : (fun x : ℝ ↦ (genLaguerre α n).eval x ^ 2) =
      fun x : ℝ ↦ (genLaguerre α n).eval x * (genLaguerre α n).eval x := by
    ext x; ring
  rw [hsq, genLaguerre_l2NormSq hα n]

/-- Generalized Laguerre polynomials form a genuine `OrthogonalPolySystem` with respect to
`laguerreMeasure α` for every `α > -1`. -/
noncomputable def genLaguerre_orthoPolySystem {α : ℝ} (hα : -1 < α) :
    OrthogonalPolySystem (laguerreMeasure α) where
  poly := genLaguerre α
  natDegree_eq := genLaguerre_natDegree α
  integrable_poly f := by
    let wNN : ℝ → NNReal := fun x ↦ Real.toNNReal (x ^ α * Real.exp (-x))
    have hwNN : Measurable wNN :=
      ((measurable_id.pow_const α).mul (Real.measurable_exp.comp measurable_neg)).real_toNNReal
    change Integrable (fun x ↦ f.eval x)
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun x ↦ (wNN x : ℝ≥0∞))
    rw [integrable_withDensity_iff_integrable_smul₀ hwNN.aemeasurable]
    refine IntegrableOn.congr_fun (integrableOn_poly_rpow_exp hα f)
      (fun x hx ↦ ?_) measurableSet_Ioi
    have hpos : 0 ≤ x ^ α * Real.exp (-x) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hx) α) (Real.exp_pos _).le
    change f.eval x * (x ^ α * Real.exp (-x)) = (wNN x : ℝ) * f.eval x
    rw [Real.coe_toNNReal _ hpos, mul_comm]
  normSq_pos n := by
    rw [genLaguerre_l2NormSq hα n]
    have h1 : 0 < Real.Gamma (α + (n : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : 0 < Real.Gamma ((n : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    exact div_pos h1 h2
  orthogonal hmn := genLaguerre_orthogonal hα hmn

/-- Repaired generalized Laguerre DVR matrix recurrence (`main.tex:563`, correcting the inverted
norm ratio): for `α > -1`, `w ≥ 0`, `q ≥ 2`, and `t_k = N_k √w L_k^{(α)}(x)` with
`N_k = √(Γ(k + 1) / Γ(α + k + 1))`,
`t_q = ((-x + 2q + α - 1) / √(q (α + q))) t_{q-1} - √((q - 1)(q + α - 1) / (q (q + α))) t_{q-2}`.
-/
theorem genLaguerre_dvr_recurrence {α : ℝ} (hα : -1 < α) {w : ℝ} (x : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    let t : ℕ → ℝ := fun k ↦
      Real.sqrt (Real.Gamma ((k : ℝ) + 1) / Real.Gamma (α + (k : ℝ) + 1)) *
        Real.sqrt w * (genLaguerre α k).eval x
    t q = ((-x + 2 * (q : ℝ) + α - 1) / Real.sqrt ((q : ℝ) * (α + (q : ℝ)))) * t (q - 1) -
      Real.sqrt ((((q : ℝ) - 1) * ((q : ℝ) + α - 1)) / ((q : ℝ) * ((q : ℝ) + α))) * t (q - 2) := by
  intro t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1, hsub2]
  have hrec := genLaguerre_eval_recurrence α (show 2 ≤ m + 2 by omega) x
  rw [hsub1, hsub2] at hrec
  dsimp only [t]
  rw [hrec]
  have hG1 : Real.Gamma (α + ((m + 2 : ℕ) : ℝ) + 1) =
      (α + ((m + 2 : ℕ) : ℝ)) * Real.Gamma (α + ((m + 1 : ℕ) : ℝ) + 1) := by
    have heq : α + ((m + 2 : ℕ) : ℝ) + 1 = (α + ((m + 1 : ℕ) : ℝ) + 1) + 1 := by push_cast; ring
    have heq2 : α + ((m + 1 : ℕ) : ℝ) + 1 = α + ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m]), heq2]
  have hG0 : Real.Gamma (α + ((m + 1 : ℕ) : ℝ) + 1) =
      (α + ((m + 1 : ℕ) : ℝ)) * Real.Gamma (α + (m : ℝ) + 1) := by
    have heq : α + ((m + 1 : ℕ) : ℝ) + 1 = (α + (m : ℝ) + 1) + 1 := by push_cast; ring
    have heq2 : α + (m : ℝ) + 1 = α + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m]), heq2]
  have hF1 : Real.Gamma (((m + 2 : ℕ) : ℝ) + 1) =
      ((m + 2 : ℕ) : ℝ) * Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) := by
    have heq : ((m + 2 : ℕ) : ℝ) + 1 = (((m + 1 : ℕ) : ℝ) + 1) + 1 := by push_cast; ring
    have heq2 : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Real.Gamma_add_one (by positivity), heq2]
  have hF0 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) =
      ((m + 1 : ℕ) : ℝ) * Real.Gamma ((m : ℝ) + 1) := by
    have heq : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 := by push_cast; ring
    have heq2 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Real.Gamma_add_one (by positivity), heq2]
  have hpos_m2 : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
  have hpos_m1 : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpos_a2 : 0 < α + ((m + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpos_a1 : 0 < α + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpos_Gm : 0 < Real.Gamma ((m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpos_Gam : 0 < Real.Gamma (α + (m : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hratio1 : Real.sqrt (Real.Gamma (((m + 2 : ℕ) : ℝ) + 1) /
        Real.Gamma (α + ((m + 2 : ℕ) : ℝ) + 1)) / ((m + 2 : ℕ) : ℝ) =
      Real.sqrt (Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) /
        Real.Gamma (α + ((m + 1 : ℕ) : ℝ) + 1)) /
        Real.sqrt (((m + 2 : ℕ) : ℝ) * (α + ((m + 2 : ℕ) : ℝ))) := by
    rw [hF1, hG1]
    have hsplit : ((m + 2 : ℕ) : ℝ) * Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) /
          ((α + ((m + 2 : ℕ) : ℝ)) * Real.Gamma (α + ((m + 1 : ℕ) : ℝ) + 1)) =
        (((m + 2 : ℕ) : ℝ) / (α + ((m + 2 : ℕ) : ℝ))) *
          (Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) / Real.Gamma (α + ((m + 1 : ℕ) : ℝ) + 1)) := by
      rw [mul_div_mul_comm]
    rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_div (le_of_lt hpos_m2),
      Real.sqrt_mul (le_of_lt hpos_m2)]
    have hsq : Real.sqrt ((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hpos_m2)
    have hs1 : Real.sqrt ((m + 2 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos_m2).ne'
    have hs2 : Real.sqrt (α + ((m + 2 : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hpos_a2).ne'
    field_simp [hpos_m2.ne', hs1, hs2]
    nlinarith [hsq]
  have hratio2 : Real.sqrt (Real.Gamma (((m + 2 : ℕ) : ℝ) + 1) /
        Real.Gamma (α + ((m + 2 : ℕ) : ℝ) + 1)) *
        ((((m + 2 : ℕ) : ℝ) + α - 1) / ((m + 2 : ℕ) : ℝ)) =
      Real.sqrt (((((m + 2 : ℕ) : ℝ) - 1) * (((m + 2 : ℕ) : ℝ) + α - 1)) /
          (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + α))) *
        Real.sqrt (Real.Gamma ((m : ℝ) + 1) / Real.Gamma (α + (m : ℝ) + 1)) := by
    have h1 : (((m + 2 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : (((m + 2 : ℕ) : ℝ) + α - 1) = α + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have h3 : (((m + 2 : ℕ) : ℝ) + α) = α + ((m + 2 : ℕ) : ℝ) := by ring
    rw [h1, h2, h3, hF1, hF0, hG1, hG0]
    have hsplit : ((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * Real.Gamma ((m : ℝ) + 1)) /
          ((α + ((m + 2 : ℕ) : ℝ)) * ((α + ((m + 1 : ℕ) : ℝ)) * Real.Gamma (α + (m : ℝ) + 1))) =
        ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) /
          ((α + ((m + 2 : ℕ) : ℝ)) * (α + ((m + 1 : ℕ) : ℝ)))) *
        (Real.Gamma ((m : ℝ) + 1) / Real.Gamma (α + (m : ℝ) + 1)) := by
      rw [← mul_assoc, ← mul_assoc, mul_div_mul_comm]
    rw [hsplit, Real.sqrt_mul (by positivity), mul_right_comm]
    congr 1
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (le_of_lt hpos_m2), Real.sqrt_mul (le_of_lt hpos_a2),
      Real.sqrt_mul (le_of_lt hpos_m1), Real.sqrt_mul (le_of_lt hpos_m2)]
    have hs1 : Real.sqrt ((m + 2 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos_m2).ne'
    have hs2 : Real.sqrt (α + ((m + 2 : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hpos_a2).ne'
    have hs3 : Real.sqrt (α + ((m + 1 : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hpos_a1).ne'
    field_simp [hpos_m2.ne', hs1, hs2, hs3]
    rw [Real.sq_sqrt hpos_m2.le, Real.sq_sqrt hpos_a1.le]
  have hring : Real.sqrt (Real.Gamma (((m + 2 : ℕ) : ℝ) + 1) /
        Real.Gamma (α + ((m + 2 : ℕ) : ℝ) + 1)) * Real.sqrt w *
      (((-x + 2 * ((m + 2 : ℕ) : ℝ) + α - 1) * (genLaguerre α (m + 1)).eval x -
        (((m + 2 : ℕ) : ℝ) + α - 1) * (genLaguerre α m).eval x) / ((m + 2 : ℕ) : ℝ)) =
      (-x + 2 * ((m + 2 : ℕ) : ℝ) + α - 1) *
        (Real.sqrt (Real.Gamma (((m + 2 : ℕ) : ℝ) + 1) /
          Real.Gamma (α + ((m + 2 : ℕ) : ℝ) + 1)) / ((m + 2 : ℕ) : ℝ)) *
        Real.sqrt w * (genLaguerre α (m + 1)).eval x -
      (Real.sqrt (Real.Gamma (((m + 2 : ℕ) : ℝ) + 1) /
          Real.Gamma (α + ((m + 2 : ℕ) : ℝ) + 1)) *
        ((((m + 2 : ℕ) : ℝ) + α - 1) / ((m + 2 : ℕ) : ℝ))) *
        Real.sqrt w * (genLaguerre α m).eval x := by ring
  rw [hring, hratio1, hratio2]
  ring

/-- Source note disproof (`main.tex:563`): at `α = 1`, `q = 2`, `x = 1`, `w = 1`, the true
generalized Laguerre DVR entry `t_{p2} = N_2 L_2^{(1)}(1)` equals `1 / (2 √3)`, whereas the
inverted-ratio expression written in `main.tex:563` evaluates to `-√3 / 4 ≠ 1 / (2 √3)`. -/
theorem sourceNote_genLaguerre_dvr_recurrence_counterexample :
    let α : ℝ := 1
    let x : ℝ := 1
    let t : ℕ → ℝ := fun k ↦
      Real.sqrt (Real.Gamma ((k : ℝ) + 1) / Real.Gamma (α + (k : ℝ) + 1)) *
        (genLaguerre α k).eval x
    let paperRhs : ℝ :=
      ((α + 2) ^ ((1 : ℝ) / 2) * (-x + 2 * 2 + α - 1) * t 1) / (2 : ℝ) ^ ((3 : ℝ) / 2) -
        (((2 + α - 1) / 2) ^ ((3 : ℝ) / 2)) * Real.sqrt ((2 + α) / (2 - 1)) * t 0
    t 2 = 1 / (2 * Real.sqrt 3) ∧ paperRhs = -(Real.sqrt 3 / 4) ∧ t 2 ≠ paperRhs := by
  intro α x t paperRhs
  have hG1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hG4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hL0 : (genLaguerre 1 0).eval 1 = 1 := by simp
  have hL1 : (genLaguerre 1 1).eval 1 = 1 := by rw [genLaguerre_one]; simp
  have hL2 : (genLaguerre 1 2).eval 1 = 1 / 2 := by
    rw [genLaguerre_eval_recurrence 1 (le_refl 2) 1]
    simp only [Nat.reduceSub, hL1, hL0]
    norm_num
  have ht0 : t 0 = 1 := by
    dsimp only [t, α, x]
    rw [show (0 : ℕ) = 0 from rfl]
    norm_num [hG1, hG2, hL0]
  have ht1 : t 1 = 1 / Real.sqrt 2 := by
    dsimp only [t, α, x]
    norm_num [hG2, hG3, hL1, Real.sqrt_div]
  have ht2 : t 2 = 1 / (2 * Real.sqrt 3) := by
    dsimp only [t, α, x]
    have hnorm : (Real.Gamma ((2 : ℕ) + 1) / Real.Gamma (1 + (2 : ℕ) + 1)) = 1 / 3 := by
      norm_num [hG3, hG4]
    rw [hnorm, hL2, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    ring
  have hpaper : paperRhs = -(Real.sqrt 3 / 4) := by
    dsimp only [paperRhs, α, x]
    rw [ht1, ht0]
    have h3half : (3 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 3 := (Real.sqrt_eq_rpow 3).symm
    have h2three : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
      have h1 : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
      rw [h1, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hnorm1 : (1 : ℝ) + 2 = 3 := by norm_num
    have hnorm2 : ((2 : ℝ) + 1 - 1) / 2 = 1 := by norm_num
    have hnorm3 : ((2 : ℝ) + 1) / (2 - 1) = 3 := by norm_num
    rw [hnorm1, hnorm2, hnorm3, h3half, h2three, Real.one_rpow]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hs2]
    nlinarith [hsq2]
  refine ⟨ht2, hpaper, ?_⟩
  rw [ht2, hpaper]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpos : 0 < 1 / (2 * Real.sqrt 3) := by positivity
  have hneg : -(Real.sqrt 3 / 4) < 0 := by linarith
  linarith

/-- Standard Laguerre polynomials `L_n = L_n^{(0)} ∈ ℝ[X]` (`main.tex:567-570`). -/
noncomputable def laguerre (n : ℕ) : Polynomial ℝ := genLaguerre 0 n

/-- Rodrigues' formula for standard Laguerre polynomials (`main.tex:570`). -/
theorem laguerre_rodrigues (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (laguerre n).eval x =
      Real.exp x / (n.factorial : ℝ) * iteratedDeriv n (fun t : ℝ ↦ t ^ n * Real.exp (-t)) x := by
  have h := genLaguerre_rodrigues 0 n hx
  simpa only [laguerre, neg_zero, Real.rpow_zero, one_mul, add_zero, Real.rpow_natCast] using h

/-- Three-term recurrence for standard Laguerre polynomials (`main.tex:572`). -/
theorem laguerre_eval_recurrence {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (laguerre n).eval x =
      ((-x + 2 * (n : ℝ) - 1) * (laguerre (n - 1)).eval x -
        ((n : ℝ) - 1) * (laguerre (n - 2)).eval x) / (n : ℝ) := by
  simpa only [laguerre, add_zero] using genLaguerre_eval_recurrence 0 hn x

/-- Standard Laguerre polynomials are orthonormal (`‖L_n‖_{L²(e^{-x} χ_{(0,∞)})} = 1`,
`main.tex:573`). -/
theorem laguerre_l2Norm (n : ℕ) :
    Real.sqrt (∫ x, (laguerre n).eval x ^ 2 ∂(laguerreMeasure 0)) = 1 := by
  rw [laguerre, genLaguerre_l2Norm (by norm_num : (-1 : ℝ) < 0) n]
  have hne : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp [zero_add, div_self hne]

/-- Standard Laguerre DVR matrix recurrence (`main.tex:574`):
`t_{pq} = ((-x_p + 2q - 1) / q) t_{p,q-1} - ((q - 1) / q) t_{p,q-2}`. -/
theorem laguerre_dvr_recurrence (w x : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    let t : ℕ → ℝ := fun k ↦ Real.sqrt w * (laguerre k).eval x
    t q = ((-x + 2 * (q : ℝ) - 1) / (q : ℝ)) * t (q - 1) -
      (((q : ℝ) - 1) / (q : ℝ)) * t (q - 2) := by
  intro t
  dsimp only [t]
  rw [laguerre_eval_recurrence hq x]
  ring

end Papers.arxiv_2504_15841
