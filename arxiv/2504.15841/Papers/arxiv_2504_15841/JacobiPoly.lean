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
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2504_15841.GaussianDVR
public import Papers.arxiv_2504_15841.LaguerrePoly

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Jacobi Orthogonal Polynomials (Appendix B.II)

This module formalizes the Jacobi polynomial family (`main.tex:579-592`) of Pliś and Zak
(arXiv:2504.15841): explicit binomial-sum definition `P_n^{(α,β)}` (`α, β > -1`), Rodrigues'
formula, `L²(μ_{α,β})` orthogonality and Gamma/Beta norm formulas, the `OrthogonalPolySystem`
instance, and the general three-term recurrence.

## Main definitions
* `Papers.arxiv_2504_15841.jacobiPoly`: Jacobi polynomial `P_n^{(α,β)} ∈ ℝ[X]` (`main.tex:584`).
* `Papers.arxiv_2504_15841.jacobiMeasure`: weight measure `(1 - x)^α (1 + x)^β χ_{(-1,1)} dx`.
* `Papers.arxiv_2504_15841.jacobiPoly_orthoPolySystem`: `OrthogonalPolySystem` for `α, β > -1`.

## Main results
* `Papers.arxiv_2504_15841.realChoose_vandermonde`: Chu–Vandermonde identity for `realChoose`.
* `Papers.arxiv_2504_15841.jacobiPoly_rodrigues`: Rodrigues formula (`main.tex:583`).
* `Papers.arxiv_2504_15841.jacobiPoly_orthogonal`, `jacobiPoly_l2NormSq`, and
  `jacobiPoly_l2Norm`: `L²(μ)` orthogonality and norm formula (`main.tex:589`).
* `Papers.arxiv_2504_15841.jacobiPoly_recurrence`: three-term recurrence (`main.tex:586-588`).
-/

public section

namespace Papers.arxiv_2504_15841

open MeasureTheory Polynomial Set Filter
open scoped Topology ENNReal

private lemma poly_eq_zero_of_eval_natCast {p : Polynomial ℝ}
    (h : ∀ m : ℕ, p.eval (m : ℝ) = 0) : p = 0 := by
  by_contra hp
  have hinf : (Set.range (Nat.cast : ℕ → ℝ)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hsub : Set.range (Nat.cast : ℕ → ℝ) ⊆ (p.roots.toFinset : Set ℝ) := by
    rintro _ ⟨m, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact h m
  exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)

/-- Chu–Vandermonde identity for generalized real binomial coefficients:
`∑_{s=0}^n realChoose a (n - s) * realChoose b s = realChoose (a + b) n`. -/
theorem realChoose_vandermonde (a b : ℝ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), realChoose a (n - s) * realChoose b s = realChoose (a + b) n := by
  have hnat : ∀ (m k : ℕ),
      ∑ s ∈ Finset.range (n + 1), realChoose (m : ℝ) (n - s) * realChoose (k : ℝ) s =
        realChoose ((m : ℝ) + (k : ℝ)) n := by
    intro m k
    simp_rw [realChoose_natCast, ← Nat.cast_add, realChoose_natCast]
    have hv := Nat.add_choose_eq m k n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ m.choose i * k.choose j) n] at hv
    have hv' : ((m + k).choose n : ℝ) =
        ∑ s ∈ Finset.range (n + 1), (m.choose s : ℝ) * (k.choose (n - s) : ℝ) := by
      exact_mod_cast hv
    rw [hv', ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h1 : n + 1 - 1 - s = n - s := by omega
    have h2 : n - (n - s) = s := by omega
    rw [h1, h2]
  have hleft : ∀ (x : ℝ) (k : ℕ),
      ∑ s ∈ Finset.range (n + 1), realChoose x (n - s) * realChoose (k : ℝ) s =
        realChoose (x + (k : ℝ)) n := by
    intro x k
    let P : Polynomial ℝ :=
      (∑ s ∈ Finset.range (n + 1),
        C (realChoose (k : ℝ) s / ((n - s).factorial : ℝ)) * descPochhammer ℝ (n - s)) -
      C ((n.factorial : ℝ)⁻¹) * (descPochhammer ℝ n).comp (X + C (k : ℝ))
    have hP0 : P = 0 := by
      apply poly_eq_zero_of_eval_natCast
      intro m
      simp only [P, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X]
      have hm := hnat m k
      simp only [realChoose_eq_descPochhammer_div] at hm
      have hL : ∑ s ∈ Finset.range (n + 1),
            realChoose (k : ℝ) s / ((n - s).factorial : ℝ) *
              (descPochhammer ℝ (n - s)).eval (m : ℝ) =
          ∑ s ∈ Finset.range (n + 1),
            (descPochhammer ℝ (n - s)).eval (m : ℝ) / ((n - s).factorial : ℝ) *
              realChoose (k : ℝ) s := by
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hL]
      have hhm : ∑ s ∈ Finset.range (n + 1),
            (descPochhammer ℝ (n - s)).eval (m : ℝ) / ((n - s).factorial : ℝ) *
              realChoose (k : ℝ) s =
          (descPochhammer ℝ n).eval ((m : ℝ) + (k : ℝ)) / (n.factorial : ℝ) := by
        simpa [realChoose_eq_descPochhammer_div] using hm
      rw [hhm]
      ring
    have hx := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hP0
    simp only [P, eval_zero, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add,
      eval_X] at hx
    have hL : ∑ s ∈ Finset.range (n + 1),
          realChoose (k : ℝ) s / ((n - s).factorial : ℝ) * (descPochhammer ℝ (n - s)).eval x =
        ∑ s ∈ Finset.range (n + 1), realChoose x (n - s) * realChoose (k : ℝ) s := by
      refine Finset.sum_congr rfl fun s _ ↦ by simp only [realChoose_eq_descPochhammer_div]; ring
    rw [hL] at hx
    rw [realChoose_eq_descPochhammer_div (x + (k : ℝ)) n, div_eq_mul_inv, mul_comm]
    linarith
  let Q : Polynomial ℝ :=
    (∑ s ∈ Finset.range (n + 1),
      C (realChoose a (n - s) / (s.factorial : ℝ)) * descPochhammer ℝ s) -
    C ((n.factorial : ℝ)⁻¹) * (descPochhammer ℝ n).comp (C a + X)
  have hQ0 : Q = 0 := by
    apply poly_eq_zero_of_eval_natCast
    intro k
    simp only [Q, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    have hk := hleft a k
    have hL : ∑ s ∈ Finset.range (n + 1),
          realChoose a (n - s) / (s.factorial : ℝ) * (descPochhammer ℝ s).eval (k : ℝ) =
        ∑ s ∈ Finset.range (n + 1), realChoose a (n - s) * realChoose (k : ℝ) s := by
      refine Finset.sum_congr rfl fun s _ ↦ by simp only [realChoose_eq_descPochhammer_div]; ring
    rw [hL, hk]
    simp only [realChoose_eq_descPochhammer_div]
    ring
  have hb := congrArg (fun p : Polynomial ℝ ↦ p.eval b) hQ0
  simp only [Q, eval_zero, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add,
    eval_X] at hb
  have hL : ∑ s ∈ Finset.range (n + 1),
        realChoose a (n - s) / (s.factorial : ℝ) * (descPochhammer ℝ s).eval b =
      ∑ s ∈ Finset.range (n + 1), realChoose a (n - s) * realChoose b s := by
    refine Finset.sum_congr rfl fun s _ ↦ by simp only [realChoose_eq_descPochhammer_div]; ring
  rw [hL] at hb
  rw [realChoose_eq_descPochhammer_div (a + b) n, div_eq_mul_inv, mul_comm]
  linarith

/-- Explicit Jacobi polynomial `P_n^{(α,β)} ∈ ℝ[X]` (`main.tex:584`):
`P_n^{(α,β)}(x) = ∑_{s=0}^n C(n + α, n - s) C(n + β, s) ((x - 1)/2)^s ((x + 1)/2)^{n - s}`. -/
noncomputable def jacobiPoly (α β : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (n + 1),
    C (realChoose ((n : ℝ) + α) (n - s) * realChoose ((n : ℝ) + β) s) *
      ((X - 1) * C (2⁻¹ : ℝ)) ^ s * ((X + 1) * C (2⁻¹ : ℝ)) ^ (n - s)

/-- `P_0^{(α,β)} = 1`. -/
@[simp]
theorem jacobiPoly_zero (α β : ℝ) : jacobiPoly α β 0 = 1 := by
  simp [jacobiPoly]

/-- `P_1^{(α,β)}(x) = ((α + β + 2)/2) x + (α - β)/2`. -/
theorem jacobiPoly_one (α β : ℝ) :
    jacobiPoly α β 1 = C ((α + β + 2) / 2) * X + C ((α - β) / 2) := by
  simp only [jacobiPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, realChoose_zero, realChoose_one,
    one_mul, Nat.cast_one]
  have h1 : C ((α + β + 2) / 2) = (C (1 + α) + C (1 + β)) * C (2⁻¹ : ℝ) := by
    rw [← map_add, ← map_mul]; congr 1; ring
  have h2 : C ((α - β) / 2) = (C (1 + α) - C (1 + β)) * C (2⁻¹ : ℝ) := by
    rw [← map_sub, ← map_mul]; congr 1; ring
  rw [h1, h2]
  ring

/-- Endpoint value `P_n^{(α,β)}(1) = realChoose (n + α) n`. -/
theorem jacobiPoly_eval_one (α β : ℝ) (n : ℕ) :
    (jacobiPoly α β n).eval 1 = realChoose ((n : ℝ) + α) n := by
  simp only [jacobiPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_add,
    eval_X, eval_one]
  rw [Finset.sum_eq_single 0]
  · simp; norm_num
  · intro s _ hs0
    have hpow : (((1 : ℝ) - 1) * (2⁻¹ : ℝ)) ^ s = 0 := by
      rw [sub_self, zero_mul, zero_pow hs0]
    rw [hpow, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

/-- Endpoint value `P_n^{(α,β)}(-1) = (-1)^n realChoose (n + β) n`. -/
theorem jacobiPoly_eval_neg_one (α β : ℝ) (n : ℕ) :
    (jacobiPoly α β n).eval (-1) = (-1 : ℝ) ^ n * realChoose ((n : ℝ) + β) n := by
  simp only [jacobiPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_add,
    eval_X, eval_one]
  rw [Finset.sum_eq_single n]
  · simp only [Nat.sub_self, realChoose_zero, one_mul, pow_zero, mul_one]
    have hval : ((-1 : ℝ) - 1) * (2⁻¹ : ℝ) = -1 := by norm_num
    rw [hval, mul_comm]
  · intro s hs hsn
    have hslt : s < n := by have := Finset.mem_range.mp hs; omega
    have hpow : (((-1 : ℝ) + 1) * (2⁻¹ : ℝ)) ^ (n - s) = 0 := by
      rw [neg_add_cancel, zero_mul, zero_pow (by omega)]
    rw [hpow, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- Reflection symmetry `P_n^{(α,β)}(-x) = (-1)^n P_n^{(β,α)}(x)`. -/
theorem jacobiPoly_eval_neg (α β : ℝ) (n : ℕ) (x : ℝ) :
    (jacobiPoly α β n).eval (-x) = (-1 : ℝ) ^ n * (jacobiPoly β α n).eval x := by
  simp only [jacobiPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_add,
    eval_X, eval_one, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h1 : n + 1 - 1 - s = n - s := by omega
  have h2 : n - (n - s) = s := by omega
  rw [h1, h2]
  have ha : ((-x - 1) * (2⁻¹ : ℝ)) ^ (n - s) =
      (-1 : ℝ) ^ (n - s) * ((x + 1) * (2⁻¹ : ℝ)) ^ (n - s) := by
    rw [← mul_pow]; congr 1; ring
  have hb : ((-x + 1) * (2⁻¹ : ℝ)) ^ s = (-1 : ℝ) ^ s * ((x - 1) * (2⁻¹ : ℝ)) ^ s := by
    rw [← mul_pow]; congr 1; ring
  have hpow : (-1 : ℝ) ^ (n - s) * (-1 : ℝ) ^ s = (-1 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hsn]
  rw [ha, hb]
  calc realChoose ((n : ℝ) + α) s * realChoose ((n : ℝ) + β) (n - s) *
        ((-1 : ℝ) ^ (n - s) * ((x + 1) * (2⁻¹ : ℝ)) ^ (n - s)) *
        ((-1 : ℝ) ^ s * ((x - 1) * (2⁻¹ : ℝ)) ^ s)
      = ((-1 : ℝ) ^ (n - s) * (-1 : ℝ) ^ s) *
          (realChoose ((n : ℝ) + β) (n - s) * realChoose ((n : ℝ) + α) s *
            ((x - 1) * (2⁻¹ : ℝ)) ^ s * ((x + 1) * (2⁻¹ : ℝ)) ^ (n - s)) := by ring
    _ = (-1 : ℝ) ^ n * (realChoose ((n : ℝ) + β) (n - s) * realChoose ((n : ℝ) + α) s *
          ((x - 1) * (2⁻¹ : ℝ)) ^ s * ((x + 1) * (2⁻¹ : ℝ)) ^ (n - s)) := by rw [hpow]

/-- `jacobiPoly α β n` has degree at most `n`. -/
theorem jacobiPoly_natDegree_le (α β : ℝ) (n : ℕ) : (jacobiPoly α β n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro s hs
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hd1 : ((X - 1) * C (2⁻¹ : ℝ)).natDegree ≤ 1 := by
    have hX : (X - 1 : Polynomial ℝ).natDegree = 1 := by
      rw [show (1 : Polynomial ℝ) = C 1 from C_1.symm, natDegree_X_sub_C]
    calc ((X - 1) * C (2⁻¹ : ℝ)).natDegree
        ≤ (X - 1 : Polynomial ℝ).natDegree + (C (2⁻¹ : ℝ)).natDegree := natDegree_mul_le
      _ ≤ 1 + 0 := by rw [hX, natDegree_C]
      _ = 1 := rfl
  have hd2 : ((X + 1) * C (2⁻¹ : ℝ)).natDegree ≤ 1 := by
    have hX : (X + 1 : Polynomial ℝ).natDegree = 1 := by
      rw [show (1 : Polynomial ℝ) = C 1 from C_1.symm, natDegree_X_add_C]
    calc ((X + 1) * C (2⁻¹ : ℝ)).natDegree
        ≤ (X + 1 : Polynomial ℝ).natDegree + (C (2⁻¹ : ℝ)).natDegree := natDegree_mul_le
      _ ≤ 1 + 0 := by rw [hX, natDegree_C]
      _ = 1 := rfl
  calc (C (realChoose ((n : ℝ) + α) (n - s) * realChoose ((n : ℝ) + β) s) *
          ((X - 1) * C (2⁻¹ : ℝ)) ^ s * ((X + 1) * C (2⁻¹ : ℝ)) ^ (n - s)).natDegree
      ≤ (C (realChoose ((n : ℝ) + α) (n - s) * realChoose ((n : ℝ) + β) s) *
          ((X - 1) * C (2⁻¹ : ℝ)) ^ s).natDegree +
          (((X + 1) * C (2⁻¹ : ℝ)) ^ (n - s)).natDegree := natDegree_mul_le
    _ ≤ (0 + s * 1) + (n - s) * 1 := by
        have ha : (C (realChoose ((n : ℝ) + α) (n - s) * realChoose ((n : ℝ) + β) s) *
              ((X - 1) * C (2⁻¹ : ℝ)) ^ s).natDegree ≤ 0 + s * 1 :=
          le_trans natDegree_mul_le (add_le_add (natDegree_C _).le
            (le_trans (natDegree_pow_le) (Nat.mul_le_mul_left s hd1)))
        have hb : (((X + 1) * C (2⁻¹ : ℝ)) ^ (n - s)).natDegree ≤ (n - s) * 1 :=
          le_trans natDegree_pow_le (Nat.mul_le_mul_left (n - s) hd2)
        exact add_le_add ha hb
    _ = n := by omega

/-- Degree-`n` coefficient of `jacobiPoly α β n`:
`coeff (jacobiPoly α β n) n = realChoose (2n + α + β) n / 2^n`. -/
theorem jacobiPoly_coeff_self (α β : ℝ) (n : ℕ) :
    (jacobiPoly α β n).coeff n = realChoose (2 * (n : ℝ) + α + β) n / (2 : ℝ) ^ n := by
  simp only [jacobiPoly, finsetSum_coeff]
  have hterm : ∀ s ∈ Finset.range (n + 1),
      (C (realChoose ((n : ℝ) + α) (n - s) * realChoose ((n : ℝ) + β) s) *
        ((X - 1) * C (2⁻¹ : ℝ)) ^ s * ((X + 1) * C (2⁻¹ : ℝ)) ^ (n - s)).coeff n =
      realChoose ((n : ℝ) + α) (n - s) * realChoose ((n : ℝ) + β) s / (2 : ℝ) ^ n := by
    intro s hs
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hfactor : ((X - 1) * C (2⁻¹ : ℝ)) ^ s * ((X + 1) * C (2⁻¹ : ℝ)) ^ (n - s) =
        C ((2⁻¹ : ℝ) ^ n) * ((X - 1) ^ s * (X + 1) ^ (n - s)) := by
      rw [mul_pow, mul_pow, ← C_pow, ← C_pow]
      have hpow : C ((2⁻¹ : ℝ) ^ s) * C ((2⁻¹ : ℝ) ^ (n - s)) = C ((2⁻¹ : ℝ) ^ n) := by
        rw [← map_mul, ← pow_add, Nat.add_sub_of_le hsn]
      calc (X - 1) ^ s * C ((2⁻¹ : ℝ) ^ s) * ((X + 1) ^ (n - s) * C ((2⁻¹ : ℝ) ^ (n - s)))
          = (C ((2⁻¹ : ℝ) ^ s) * C ((2⁻¹ : ℝ) ^ (n - s))) * ((X - 1) ^ s * (X + 1) ^ (n - s)) := by
            ring
        _ = C ((2⁻¹ : ℝ) ^ n) * ((X - 1) ^ s * (X + 1) ^ (n - s)) := by rw [hpow]
    rw [mul_assoc, hfactor, ← mul_assoc, ← map_mul, coeff_C_mul]
    have hC1 : (1 : Polynomial ℝ) = C (1 : ℝ) := C_1.symm
    have hmonic : ((X - 1 : Polynomial ℝ) ^ s * (X + 1) ^ (n - s)).Monic := by
      rw [hC1]
      exact ((monic_X_sub_C (1 : ℝ)).pow s).mul ((monic_X_add_C (1 : ℝ)).pow (n - s))
    have hdeg : ((X - 1 : Polynomial ℝ) ^ s * (X + 1) ^ (n - s)).natDegree = n := by
      rw [hC1,
        ((monic_X_sub_C (1 : ℝ)).pow s).natDegree_mul ((monic_X_add_C (1 : ℝ)).pow (n - s)),
        natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_add_C]
      omega
    have hc1 : ((X - 1 : Polynomial ℝ) ^ s * (X + 1) ^ (n - s)).coeff n = 1 := by
      have hlc := hmonic.leadingCoeff
      rw [leadingCoeff, hdeg] at hlc
      exact hlc
    rw [hc1, mul_one, inv_pow, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, realChoose_vandermonde]
  congr 2
  ring

/-- For `α, β > -1`, `jacobiPoly α β n` has exact degree `n`. -/
theorem jacobiPoly_natDegree {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly α β n).natDegree = n := by
  apply le_antisymm (jacobiPoly_natDegree_le α β n)
  apply le_natDegree_of_ne_zero
  rw [jacobiPoly_coeff_self]
  have hpos : 0 < realChoose (2 * (n : ℝ) + α + β) n := by
    simp only [realChoose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
    apply div_pos _ (by positivity)
    apply Finset.prod_pos
    intro j hj
    have hjlt : j < n := Finset.mem_range.mp hj
    have hle : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjlt
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  exact div_ne_zero hpos.ne' (by positivity)

/-- Leading coefficient of `jacobiPoly α β n` for `α, β > -1`:
`leadingCoeff (jacobiPoly α β n) = realChoose (2n + α + β) n / 2^n`. -/
theorem jacobiPoly_leadingCoeff {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly α β n).leadingCoeff = realChoose (2 * (n : ℝ) + α + β) n / (2 : ℝ) ^ n := by
  rw [leadingCoeff, jacobiPoly_natDegree hα hβ n, jacobiPoly_coeff_self]

private lemma iteratedDeriv_one_sub_rpow {a x : ℝ} (hx : x < 1) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ a) x =
      (-1 : ℝ) ^ k * (descPochhammer ℝ k).eval a * (1 - x) ^ (a - (k : ℝ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ a) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (-1 : ℝ) ^ k * (descPochhammer ℝ k).eval a * (1 - t) ^ (a - (k : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      exact ih ht
    rw [heq.deriv_eq]
    have hpos : 0 < 1 - x := sub_pos.mpr hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) x :=
      (hasDerivAt_id' x).const_sub (1 : ℝ)
    have h2 := h1.rpow_const (p := a - (k : ℝ)) (Or.inl hpos.ne')
    have h3 := h2.const_mul ((-1 : ℝ) ^ k * (descPochhammer ℝ k).eval a)
    rw [h3.deriv, descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
    have hexp : a - ((k + 1 : ℕ) : ℝ) = a - (k : ℝ) - 1 := by push_cast; ring
    rw [hexp, pow_succ]
    ring

private lemma iteratedDeriv_one_add_rpow {b x : ℝ} (hx : -1 < x) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ (1 + t) ^ b) x =
      (descPochhammer ℝ k).eval b * (1 + x) ^ (b - (k : ℝ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun t : ℝ ↦ (1 + t) ^ b) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (descPochhammer ℝ k).eval b * (1 + t) ^ (b - (k : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact ih ht
    rw [heq.deriv_eq]
    have hpos : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) (1 : ℝ) x :=
      (hasDerivAt_id' x).const_add (1 : ℝ)
    have h2 := h1.rpow_const (p := b - (k : ℝ)) (Or.inl hpos.ne')
    have h3 := h2.const_mul ((descPochhammer ℝ k).eval b)
    rw [h3.deriv, descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
    have hexp : b - ((k + 1 : ℕ) : ℝ) = b - (k : ℝ) - 1 := by push_cast; ring
    rw [hexp]
    ring

private lemma leibniz_one_sub_one_add (a b : ℝ) (k : ℕ) {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ a * (1 + t) ^ b) x =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (-1 : ℝ) ^ i * (descPochhammer ℝ i).eval a *
          (descPochhammer ℝ (k - i)).eval b *
          (1 - x) ^ (a - (i : ℝ)) * (1 + x) ^ (b - ((k - i : ℕ) : ℝ)) := by
  have h1 : ContDiffAt ℝ k (fun t : ℝ ↦ (1 - t) ^ a) x :=
    (Real.contDiffAt_rpow_const (Or.inl (sub_pos.mpr hx2).ne')).comp x
      (contDiff_const.sub contDiff_id).contDiffAt
  have h2 : ContDiffAt ℝ k (fun t : ℝ ↦ (1 + t) ^ b) x :=
    (Real.contDiffAt_rpow_const (Or.inl (by linarith : (1 + x) ≠ 0))).comp x
      (contDiff_const.add contDiff_id).contDiffAt
  have hmul : (fun t : ℝ ↦ (1 - t) ^ a * (1 + t) ^ b) =
      (fun t : ℝ ↦ (1 - t) ^ a) * (fun t : ℝ ↦ (1 + t) ^ b) := rfl
  rw [hmul, iteratedDeriv_mul h1 h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_one_sub_rpow hx2 i, iteratedDeriv_one_add_rpow hx1 (k - i)]
  ring

private lemma rodrigues_weight_eq (α β : ℝ) (n : ℕ) {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    (1 - t) ^ α * (1 + t) ^ β * (1 - t ^ 2) ^ n =
      (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β) := by
  have hpos1 : 0 < 1 - t := sub_pos.mpr ht2
  have hpos2 : 0 < 1 + t := by linarith
  have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  rw [hfac, mul_pow, Real.rpow_add hpos1, Real.rpow_add hpos2, Real.rpow_natCast,
    Real.rpow_natCast]
  ring

/-- Rodrigues' formula for Jacobi polynomials (`main.tex:583`):
`P_n^{(α,β)}(x) = ((-1)^n / (2^n n!)) (1 - x)^{-α} (1 + x)^{-β}
  (d/dx)^n ((1 - x)^α (1 + x)^β (1 - x^2)^n)` for `x ∈ (-1, 1)`. -/
theorem jacobiPoly_rodrigues (α β : ℝ) (n : ℕ) {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    (jacobiPoly α β n).eval x =
      ((-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
        (1 - x) ^ (-α) * (1 + x) ^ (-β) *
        iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * (1 - t ^ 2) ^ n) x := by
  have hev : (fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * (1 - t ^ 2) ^ n) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β) := by
    filter_upwards [Ioo_mem_nhds hx1 hx2] with t ⟨ht1, ht2⟩
    exact rodrigues_weight_eq α β n ht1 ht2
  rw [hev.iteratedDeriv_eq n, leibniz_one_sub_one_add ((n : ℝ) + α) ((n : ℝ) + β) n hx1 hx2]
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  simp only [jacobiPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_add,
    eval_X, eval_one]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h1 : n + 1 - 1 - s = n - s := by omega
  have h2 : n - (n - s) = s := by omega
  rw [h1, h2]
  have hpos1 : 0 < 1 - x := sub_pos.mpr hx2
  have hpos2 : 0 < 1 + x := by linarith
  have hr1 : (1 - x) ^ (-α) * (1 - x) ^ ((n : ℝ) + α - ((n - s : ℕ) : ℝ)) = (1 - x) ^ s := by
    rw [← Real.rpow_add hpos1]
    have hexp : -α + ((n : ℝ) + α - ((n - s : ℕ) : ℝ)) = (s : ℝ) := by
      have : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn
      rw [this]; ring
    rw [hexp, Real.rpow_natCast]
  have hr2 : (1 + x) ^ (-β) * (1 + x) ^ ((n : ℝ) + β - (s : ℝ)) = (1 + x) ^ (n - s) := by
    rw [← Real.rpow_add hpos2]
    have hexp : -β + ((n : ℝ) + β - (s : ℝ)) = ((n - s : ℕ) : ℝ) := by
      have : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn
      rw [this]; ring
    rw [hexp, Real.rpow_natCast]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - s) * (1 - x) ^ s = (x - 1) ^ s := by
    have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - s) = (-1 : ℝ) ^ s := by
      rw [← pow_add]
      have hpar : n + (n - s) = s + 2 * (n - s) := by omega
      rw [hpar, pow_add, pow_mul]
      norm_num
    rw [hpow, ← mul_pow]
    congr 1; ring
  have hch : (n.choose (n - s) : ℝ) / (n.factorial : ℝ) =
      1 / (((n - s).factorial : ℝ) * (s.factorial : ℝ)) := by
    have hnat : n.choose (n - s) * ((n - s).factorial * s.factorial) = n.factorial := by
      have h0 := Nat.choose_mul_factorial_mul_factorial hsn
      rw [← Nat.choose_symm hsn] at h0
      calc n.choose (n - s) * ((n - s).factorial * s.factorial)
          = n.choose (n - s) * s.factorial * (n - s).factorial := by ring
        _ = n.factorial := h0
    have hcast : (n.choose (n - s) : ℝ) * (((n - s).factorial : ℝ) * (s.factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast hnat
    have hf1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((n - s).factorial : ℝ) ≠ 0 := by positivity
    have hf3 : (s.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hf1, hf2, hf3]
    linarith
  have h2pow : ((2⁻¹ : ℝ) ^ s) * ((2⁻¹ : ℝ) ^ (n - s)) = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← pow_add, Nat.add_sub_of_le hsn, inv_pow]
  have hLHS : realChoose ((n : ℝ) + α) (n - s) * realChoose ((n : ℝ) + β) s *
        ((x - 1) * (2⁻¹ : ℝ)) ^ s * ((x + 1) * (2⁻¹ : ℝ)) ^ (n - s) =
      ((descPochhammer ℝ (n - s)).eval ((n : ℝ) + α) * (descPochhammer ℝ s).eval ((n : ℝ) + β)) *
        (1 / (((n - s).factorial : ℝ) * (s.factorial : ℝ))) *
        ((2⁻¹ : ℝ) ^ s * (2⁻¹ : ℝ) ^ (n - s)) * (x - 1) ^ s * (1 + x) ^ (n - s) := by
    simp only [realChoose_eq_descPochhammer_div, mul_pow]
    have hx1' : x + 1 = 1 + x := by ring
    rw [hx1']
    ring
  rw [hLHS, ← hch, h2pow, ← hsign, ← hr1, ← hr2]
  ring

/-- Jacobi weight measure `μ_{α,β} = (1 - x)^α (1 + x)^β χ_{(-1,1)} dx` (`main.tex:580`). -/
noncomputable def jacobiMeasure (α β : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
    fun x ↦ ENNReal.ofReal ((1 - x) ^ α * (1 + x) ^ β)

/-- Integral with respect to `jacobiMeasure α β` equals the weighted integral on `(-1, 1)`. -/
theorem integral_jacobiMeasure_eq (α β : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(jacobiMeasure α β) =
      ∫ x in Ioo (-1 : ℝ) 1, f x * ((1 - x) ^ α * (1 + x) ^ β) := by
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((1 - x) ^ α * (1 + x) ^ β)) :=
    (((measurable_const.sub measurable_id).pow_const α).mul
      ((measurable_const.add measurable_id).pow_const β)).ennreal_ofReal
  have hlt : ∀ᵐ x ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
      ENNReal.ofReal ((1 - x) ^ α * (1 + x) ^ β) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [jacobiMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine setIntegral_congr_fun measurableSet_Ioo fun x ⟨hx1, hx2⟩ ↦ ?_
  have hpos : 0 ≤ (1 - x) ^ α * (1 + x) ^ β :=
    mul_nonneg (Real.rpow_nonneg (by linarith) α) (Real.rpow_nonneg (by linarith) β)
  rw [ENNReal.toReal_ofReal hpos, smul_eq_mul, mul_comm]

private lemma integrableOn_Ioo_one_sub_one_add {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ a * (1 + x) ^ b) (Ioo (-1) 1) := by
  have hint := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
    (p := (-1 : ℝ)) (q := (1 : ℝ)) hb ha
  have hint' : IntegrableOn (fun x : ℝ ↦ |x - (-1 : ℝ)| ^ b * |x - 1| ^ a) (Ioc (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hint
  refine IntegrableOn.congr_fun (hint'.mono_set Ioo_subset_Ioc_self)
    (fun x ⟨hx1, hx2⟩ ↦ ?_) measurableSet_Ioo
  have h1 : |x - (-1 : ℝ)| = 1 + x := by
    rw [show x - (-1 : ℝ) = 1 + x by ring, abs_of_pos (by linarith)]
  have h2 : |x - 1| = 1 - x := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
  rw [h1, h2, mul_comm]

private lemma integrableOn_poly_jacobi {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (p : Polynomial ℝ) :
    IntegrableOn (fun x : ℝ ↦ p.eval x * ((1 - x) ^ a * (1 + x) ^ b)) (Ioo (-1) 1) := by
  have hbase := integrableOn_Ioo_one_sub_one_add ha hb
  have hbdd : ∃ C : ℝ, ∀ x ∈ Icc (-1 : ℝ) 1, ‖p.eval x‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
    exact ⟨C, hC⟩
  rcases hbdd with ⟨C, hC⟩
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioo (-1 : ℝ) 1)), ‖p.eval x‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Ioo_subset_Icc_self hx)
  exact Integrable.bdd_mul hbase p.continuous.aestronglyMeasurable hbound

/-- Beta-integral evaluation on `(-1, 1)`:
`∫ x in Ioo (-1) 1, (1 - x)^a * (1 + x)^b = 2^(a + b + 1) * beta (a + 1) (b + 1)`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∫ x in Ioo (-1 : ℝ) 1, (1 - x) ^ a * (1 + x) ^ b =
      (2 : ℝ) ^ (a + b + 1) * ProbabilityTheory.beta (a + 1) (b + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun x : ℝ ↦ (1 - x) ^ a * (1 + x) ^ b) (a := (0 : ℝ)) (b := 1) (c := 2) (d := 1)
    (by norm_num : (2 : ℝ) ≠ 0)
  norm_num at hsub
  rw [show (∫ x in (-1 : ℝ)..1, (1 - x) ^ a * (1 + x) ^ b) =
      2 * ∫ t in (0 : ℝ)..1, (1 - (2 * t - 1)) ^ a * (2 * t) ^ b by linarith]
  have hcongr : ∫ t in (0 : ℝ)..1, (1 - (2 * t - 1)) ^ a * (2 * t) ^ b =
      (2 : ℝ) ^ (a + b) * ∫ t in (0 : ℝ)..1, t ^ ((b + 1) - 1) * (1 - t) ^ ((a + 1) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 ∧ t ≠ 1 := by
      have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
        rw [ae_iff]; simp
      have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
        rw [ae_iff]; simp
      exact h0.and h1
    filter_upwards [hae] with t ⟨ht0, ht1⟩ htI
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htI
    have ht_pos : 0 < t := lt_of_le_of_ne (le_of_lt htI.1) ht0.symm
    have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne htI.2 ht1)
    have h1 : 1 - (2 * t - 1) = 2 * (1 - t) := by ring
    rw [h1, Real.mul_rpow (by norm_num) h1t_pos.le, Real.mul_rpow (by norm_num) ht_pos.le,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp only [add_sub_cancel_right]
    ring
  rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith),
    ProbabilityTheory.beta_comm]
  have h2pow : (2 : ℝ) ^ (a + b + 1) = 2 * (2 : ℝ) ^ (a + b) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
  rw [h2pow]
  ring

private lemma ibp_iteratedDeriv_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∀ (k m : ℕ) (p : Polynomial ℝ),
      ∫ x in Ioo (-1 : ℝ) 1,
          p.eval x *
            iteratedDeriv k
              (fun t : ℝ ↦ (1 - t) ^ (((k + m : ℕ) : ℝ) + α) *
                (1 + t) ^ (((k + m : ℕ) : ℝ) + β)) x =
        (-1 : ℝ) ^ k * ∫ x in Ioo (-1 : ℝ) 1,
          (derivative^[k] p).eval x *
            ((1 - x) ^ (((k + m : ℕ) : ℝ) + α) * (1 + x) ^ (((k + m : ℕ) : ℝ) + β))
  | 0, m, p => by simp
  | k + 1, m, p => by
    set a : ℝ := ((k + 1 + m : ℕ) : ℝ) + α
    set b : ℝ := ((k + 1 + m : ℕ) : ℝ) + β
    let g : ℝ → ℝ := fun t ↦
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (-1 : ℝ) ^ i * (descPochhammer ℝ i).eval a *
          (descPochhammer ℝ (k - i)).eval b *
          ((1 - t) ^ (a - (i : ℝ)) * (1 + t) ^ (b - ((k - i : ℕ) : ℝ)))
    let g' : ℝ → ℝ := fun t ↦
      ∑ i ∈ Finset.range (k + 2),
        ((k + 1).choose i : ℝ) * (-1 : ℝ) ^ i * (descPochhammer ℝ i).eval a *
          (descPochhammer ℝ (k + 1 - i)).eval b *
          ((1 - t) ^ (a - (i : ℝ)) * (1 + t) ^ (b - ((k + 1 - i : ℕ) : ℝ)))
    have hg_eq : ∀ t ∈ Ioo (-1 : ℝ) 1,
        iteratedDeriv k (fun s : ℝ ↦ (1 - s) ^ a * (1 + s) ^ b) t = g t := by
      intro t ⟨ht1, ht2⟩
      rw [leibniz_one_sub_one_add a b k ht1 ht2]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hg'_eq : ∀ t ∈ Ioo (-1 : ℝ) 1,
        iteratedDeriv (k + 1) (fun s : ℝ ↦ (1 - s) ^ a * (1 + s) ^ b) t = g' t := by
      intro t ⟨ht1, ht2⟩
      rw [leibniz_one_sub_one_add a b (k + 1) ht1 ht2]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hg_hasDeriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t ⟨ht1, ht2⟩
      have hdiff : DifferentiableAt ℝ g t := by
        refine DifferentiableAt.fun_sum fun i _ ↦ ?_
        have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ (1 - s) ^ (a - (i : ℝ))) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).rpow_const
            (Or.inl (sub_pos.mpr ht2).ne')).differentiableAt
        have hd2 : DifferentiableAt ℝ (fun s : ℝ ↦ (1 + s) ^ (b - ((k - i : ℕ) : ℝ))) t :=
          (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).rpow_const
            (Or.inl (by linarith : (1 + t) ≠ 0))).differentiableAt
        exact (hd1.mul hd2).const_mul _
      have hev : g =ᶠ[𝓝 t] iteratedDeriv k (fun s : ℝ ↦ (1 - s) ^ a * (1 + s) ^ b) := by
        filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
        exact (hg_eq s hs).symm
      have hd_eq : deriv g t = g' t := by
        rw [hev.deriv_eq, ← iteratedDeriv_succ, hg'_eq t ⟨ht1, ht2⟩]
      rw [← hd_eq]
      exact hdiff.hasDerivAt
    let F : ℝ → ℝ := fun t ↦ p.eval t * g t
    have hF_cont : Continuous F := by
      have hcont_sum : ∀ (s : Finset ℕ) (h : ℕ → ℝ → ℝ),
          (∀ i ∈ s, Continuous (h i)) → Continuous (fun t ↦ ∑ i ∈ s, h i t) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro h _; simpa using continuous_const
        | cons c s hc ih =>
          intro h hh
          have h1 := hh c (Finset.mem_cons_self c s)
          have h2 := ih h (fun i hi ↦ hh i (Finset.mem_cons_of_mem hi))
          have hadd : (fun t ↦ ∑ i ∈ Finset.cons c s hc, h i t) =
              fun t ↦ h c t + ∑ i ∈ s, h i t := by
            ext t; exact Finset.sum_cons hc
          rw [hadd]
          exact h1.add h2
      refine p.continuous.mul (hcont_sum _ _ fun i hi ↦ ?_)
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hnn1 : 0 ≤ a - (i : ℝ) := by
        dsimp only [a]; have : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hnn2 : 0 ≤ b - ((k - i : ℕ) : ℝ) := by
        dsimp only [b]; have : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k i)
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      exact continuous_const.mul
        (((Real.continuous_rpow_const hnn1).comp (continuous_const.sub continuous_id)).mul
          ((Real.continuous_rpow_const hnn2).comp (continuous_const.add continuous_id)))
    have hF_neg1 : F (-1) = 0 := by
      simp only [F, g, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hpos : 0 < b - ((k - i : ℕ) : ℝ) := by
        dsimp only [b]; have : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k i)
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [show (1 : ℝ) + (-1) = 0 by norm_num, Real.zero_rpow hpos.ne', mul_zero, mul_zero,
        mul_zero]
    have hF_pos1 : F 1 = 0 := by
      simp only [F, g, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpos : 0 < a - (i : ℝ) := by
        dsimp only [a]; have : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [sub_self, Real.zero_rpow hpos.ne', zero_mul, mul_zero, mul_zero]
    have hint1 : IntegrableOn (fun t : ℝ ↦ p.derivative.eval t * g t) (Ioo (-1) 1) := by
      have hsum : (fun t : ℝ ↦ p.derivative.eval t * g t) = fun t ↦ ∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℝ) * (-1 : ℝ) ^ i * (descPochhammer ℝ i).eval a *
            (descPochhammer ℝ (k - i)).eval b) *
            (p.derivative.eval t *
              ((1 - t) ^ (a - (i : ℝ)) * (1 + t) ^ (b - ((k - i : ℕ) : ℝ)))) := by
        ext t; simp only [g, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      refine integrable_finsetSum _ fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have ha' : -1 < a - (i : ℝ) := by
        dsimp only [a]; have : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hb' : -1 < b - ((k - i : ℕ) : ℝ) := by
        dsimp only [b]; have : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k i)
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (integrableOn_poly_jacobi ha' hb' p.derivative).const_mul _
    have hint2 : IntegrableOn (fun t : ℝ ↦ p.eval t * g' t) (Ioo (-1) 1) := by
      have hsum : (fun t : ℝ ↦ p.eval t * g' t) = fun t ↦ ∑ i ∈ Finset.range (k + 2),
          (((k + 1).choose i : ℝ) * (-1 : ℝ) ^ i * (descPochhammer ℝ i).eval a *
            (descPochhammer ℝ (k + 1 - i)).eval b) *
            (p.eval t *
              ((1 - t) ^ (a - (i : ℝ)) * (1 + t) ^ (b - ((k + 1 - i : ℕ) : ℝ)))) := by
        ext t; simp only [g', Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      refine integrable_finsetSum _ fun i hi ↦ ?_
      have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have ha' : -1 < a - (i : ℝ) := by
        dsimp only [a]; have : (i : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hik
        push_cast at this ⊢; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hb' : -1 < b - ((k + 1 - i : ℕ) : ℝ) := by
        dsimp only [b]
        have : ((k + 1 - i : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le (k + 1) i)
        push_cast at this ⊢; linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (integrableOn_poly_jacobi ha' hb' p).const_mul _
    have hint_ii : IntervalIntegrable
        (fun t : ℝ ↦ p.derivative.eval t * g t + p.eval t * g' t) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hint1.add hint2
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (fa := (0 : ℝ)) (fb := (0 : ℝ))
      (by norm_num : (-1 : ℝ) < 1)
      (fun t ht ↦ (p.hasDerivAt t).mul (hg_hasDeriv t ht))
      hint_ii
      (show Tendsto F (𝓝[>] (-1)) (𝓝 0) by
        rw [← hF_neg1]; exact hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (show Tendsto F (𝓝[<] 1) (𝓝 0) by
        rw [← hF_pos1]; exact hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, sub_self,
      integral_add hint1 hint2] at hFTC
    have hstep : ∫ x in Ioo (-1 : ℝ) 1, p.eval x * g' x =
        -(∫ x in Ioo (-1 : ℝ) 1, p.derivative.eval x * g x) := by linarith
    have hcongr1 : ∫ x in Ioo (-1 : ℝ) 1,
          p.eval x * iteratedDeriv (k + 1) (fun t : ℝ ↦ (1 - t) ^ a * (1 + t) ^ b) x =
        ∫ x in Ioo (-1 : ℝ) 1, p.eval x * g' x :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hg'_eq t ht]
    have hcongr2 : ∫ x in Ioo (-1 : ℝ) 1, p.derivative.eval x * g x =
        ∫ x in Ioo (-1 : ℝ) 1,
          p.derivative.eval x * iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ a * (1 + t) ^ b) x :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hg_eq t ht]
    have ha_eq : a = ((k + (m + 1) : ℕ) : ℝ) + α := by
      dsimp only [a]; congr 1; norm_cast; omega
    have hb_eq : b = ((k + (m + 1) : ℕ) : ℝ) + β := by
      dsimp only [b]; congr 1; norm_cast; omega
    have hih := ibp_iteratedDeriv_jacobi hα hβ k (m + 1) p.derivative
    rw [hcongr1, hstep, hcongr2]
    have hrewrite : (fun t : ℝ ↦ (1 - t) ^ a * (1 + t) ^ b) =
        fun t : ℝ ↦ (1 - t) ^ (((k + (m + 1) : ℕ) : ℝ) + α) *
          (1 + t) ^ (((k + (m + 1) : ℕ) : ℝ) + β) := by
      ext t; rw [ha_eq, hb_eq]
    rw [hrewrite, hih]
    have hiter : derivative^[k] p.derivative = derivative^[k + 1] p :=
      (Function.iterate_succ_apply derivative k p).symm
    have hpow : -((-1 : ℝ) ^ k) = (-1 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    rw [hiter, ← neg_mul, hpow]
    congr 2
    ext x
    rw [← ha_eq, ← hb_eq]

/-- Integration-by-parts identity for Jacobi polynomials (`α, β > -1`):
`∫_{-1}^1 p(x) P_n^{(α,β)}(x) (1 - x)^α (1 + x)^β dx
  = (1 / (2^n n!)) ∫_{-1}^1 p^{(n)}(x) (1 - x)^{n+α} (1 + x)^{n+β} dx`. -/
theorem integral_poly_mul_jacobiPoly_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (p : Polynomial ℝ) :
    ∫ x in Ioo (-1 : ℝ) 1, p.eval x * (jacobiPoly α β n).eval x *
        ((1 - x) ^ α * (1 + x) ^ β) =
      (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
        ∫ x in Ioo (-1 : ℝ) 1,
          (derivative^[n] p).eval x * ((1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β)) := by
  have hcongr : ∫ x in Ioo (-1 : ℝ) 1,
        p.eval x * (jacobiPoly α β n).eval x * ((1 - x) ^ α * (1 + x) ^ β) =
      ((-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
        ∫ x in Ioo (-1 : ℝ) 1,
          p.eval x * iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ ((n : ℝ) + α) *
            (1 + t) ^ ((n : ℝ) + β)) x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x ⟨hx1, hx2⟩ ↦ ?_
    rw [jacobiPoly_rodrigues α β n hx1 hx2]
    have hev : (fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * (1 - t ^ 2) ^ n) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β) := by
      filter_upwards [Ioo_mem_nhds hx1 hx2] with t ⟨ht1, ht2⟩
      exact rodrigues_weight_eq α β n ht1 ht2
    rw [hev.iteratedDeriv_eq n]
    have h1 : (1 - x) ^ (-α) * (1 - x) ^ α = 1 := by
      rw [← Real.rpow_add (sub_pos.mpr hx2), neg_add_cancel, Real.rpow_zero]
    have h2 : (1 + x) ^ (-β) * (1 + x) ^ β = 1 := by
      rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
    calc p.eval x * (((-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
            (1 - x) ^ (-α) * (1 + x) ^ (-β) *
            iteratedDeriv n (fun t ↦ (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x) *
            ((1 - x) ^ α * (1 + x) ^ β)
        = ((-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
            (p.eval x * iteratedDeriv n
              (fun t ↦ (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x) *
            ((1 - x) ^ (-α) * (1 - x) ^ α) * ((1 + x) ^ (-β) * (1 + x) ^ β) := by ring
      _ = ((-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
            (p.eval x * iteratedDeriv n
              (fun t ↦ (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x) := by
          rw [h1, h2, mul_one, mul_one]
  rw [hcongr]
  have hibp := ibp_iteratedDeriv_jacobi hα hβ n 0 p
  simp only [add_zero] at hibp
  rw [hibp]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
        ((-1 : ℝ) ^ n * ∫ x in Ioo (-1 : ℝ) 1,
          (derivative^[n] p).eval x * ((1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β)))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
          ∫ x in Ioo (-1 : ℝ) 1,
            (derivative^[n] p).eval x * ((1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β)) := by
        ring
    _ = 1 / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
          ∫ x in Ioo (-1 : ℝ) 1,
            (derivative^[n] p).eval x * ((1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β)) := by
        rw [hsq]

private lemma iterate_derivative_eq_C_factorial_mul_coeff' (p : Polynomial ℝ) (n : ℕ)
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
    | succ k ih => intro s f; simp only [Function.iterate_succ_apply']; rw [ih, map_sum]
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
    have hilt : i < n := by have := Finset.mem_range.mp hi; omega
    rw [hC, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_eq_zero_iff_lt.mpr hilt]
    simp
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- `L²(μ_{α,β})` orthogonality of Jacobi polynomials (`main.tex:580`). -/
theorem jacobiPoly_orthogonal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, (jacobiPoly α β m).eval x * (jacobiPoly α β n).eval x ∂(jacobiMeasure α β) = 0 := by
  rw [integral_jacobiMeasure_eq]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · rw [integral_poly_mul_jacobiPoly_Ioo hα hβ n (jacobiPoly α β m)]
    have hdeg : (jacobiPoly α β m).natDegree < n := by
      rw [jacobiPoly_natDegree hα hβ m]; exact hlt
    rw [iterate_derivative_eq_zero hdeg]
    simp
  · have hcomm : (fun x : ℝ ↦ (jacobiPoly α β m).eval x * (jacobiPoly α β n).eval x *
        ((1 - x) ^ α * (1 + x) ^ β)) =
      fun x : ℝ ↦ (jacobiPoly α β n).eval x * (jacobiPoly α β m).eval x *
        ((1 - x) ^ α * (1 + x) ^ β) := by ext x; ring
    rw [hcomm, integral_poly_mul_jacobiPoly_Ioo hα hβ m (jacobiPoly α β n)]
    have hdeg : (jacobiPoly α β n).natDegree < m := by
      rw [jacobiPoly_natDegree hα hβ n]; exact hgt
    rw [iterate_derivative_eq_zero hdeg]
    simp

/-- Unconditional squared `L²(μ_{α,β})` norm of Jacobi polynomials in Beta form (valid for all
`α, β > -1` and all `n : ℕ`, including `n = 0, α + β = -1`):
`‖P_n^{(α,β)}‖² = 2^(α + β + 1) * realChoose (2n + α + β) n * beta (n + α + 1) (n + β + 1)`. -/
theorem jacobiPoly_l2NormSq_beta {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∫ x, (jacobiPoly α β n).eval x * (jacobiPoly α β n).eval x ∂(jacobiMeasure α β) =
      (2 : ℝ) ^ (α + β + 1) * realChoose (2 * (n : ℝ) + α + β) n *
        ProbabilityTheory.beta ((n : ℝ) + α + 1) ((n : ℝ) + β + 1) := by
  rw [integral_jacobiMeasure_eq, integral_poly_mul_jacobiPoly_Ioo hα hβ n (jacobiPoly α β n)]
  rw [iterate_derivative_eq_C_factorial_mul_coeff' _ n (jacobiPoly_natDegree_le α β n),
    jacobiPoly_coeff_self]
  simp only [eval_C, integral_const_mul]
  rw [integral_one_sub_rpow_mul_one_add_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  have h2pow : (2 : ℝ) ^ (((n : ℝ) + α) + ((n : ℝ) + β) + 1) =
      (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ (α + β + 1) := by
    have hexp : ((n : ℝ) + α) + ((n : ℝ) + β) + 1 = ((n : ℝ) + (n : ℝ)) + (α + β + 1) := by ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast]
  rw [h2pow]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hf, h2ne]

private lemma descPochhammer_mul_gamma (s : ℝ) (n : ℕ) (hs : ∀ j < n, s + (j : ℝ) ≠ 0) :
    (descPochhammer ℝ n).eval (s + (n : ℝ) - 1) * Real.Gamma s = Real.Gamma (s + (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hprev : ∀ j < k, s + (j : ℝ) ≠ 0 := fun j hj ↦ hs j (by omega)
    have hlast : s + (k : ℝ) ≠ 0 := hs k (Nat.lt_succ_self k)
    have hdp : (descPochhammer ℝ (k + 1)).eval (s + ((k + 1 : ℕ) : ℝ) - 1) =
        (s + (k : ℝ)) * (descPochhammer ℝ k).eval (s + (k : ℝ) - 1) := by
      simp only [descPochhammer_eval_eq_prod_range, Finset.prod_range_succ']
      have h0 : s + ((k + 1 : ℕ) : ℝ) - 1 - (0 : ℕ) = s + (k : ℝ) := by push_cast; ring
      rw [h0, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast; ring
    rw [hdp, mul_assoc, ih hprev]
    have hadd : s + ((k + 1 : ℕ) : ℝ) = (s + (k : ℝ)) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one hlast]

/-- Squared `L²(μ_{α,β})` norm of Jacobi polynomials in Gamma form (`main.tex:589`),
valid for `α, β > -1` whenever `n ≥ 1 ∨ α + β + 1 ≠ 0`:
`‖P_n^{(α,β)}‖² = (2^{α+β+1} / (2n + α + β + 1)) * (Γ(α+n+1) Γ(β+n+1) / (Γ(α+β+n+1) n!))`. -/
theorem jacobiPoly_l2NormSq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n ∨ α + β + 1 ≠ 0) :
    ∫ x, (jacobiPoly α β n).eval x * (jacobiPoly α β n).eval x ∂(jacobiMeasure α β) =
      ((2 : ℝ) ^ (α + β + 1) / (2 * (n : ℝ) + α + β + 1)) *
        (Real.Gamma (α + (n : ℝ) + 1) * Real.Gamma (β + (n : ℝ) + 1) /
          (Real.Gamma (α + β + (n : ℝ) + 1) * (n.factorial : ℝ))) := by
  rw [jacobiPoly_l2NormSq_beta hα hβ n]
  simp only [ProbabilityTheory.beta, realChoose_eq_descPochhammer_div]
  have hs_ne : ∀ j < n, (α + β + (n : ℝ) + 1) + (j : ℝ) ≠ 0 := by
    intro j hj
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hG1 := descPochhammer_mul_gamma (α + β + (n : ℝ) + 1) n hs_ne
  have harg1 : (α + β + (n : ℝ) + 1) + (n : ℝ) - 1 = 2 * (n : ℝ) + α + β := by ring
  have harg2 : (α + β + (n : ℝ) + 1) + (n : ℝ) = 2 * (n : ℝ) + α + β + 1 := by ring
  rw [harg1, harg2] at hG1
  have h2n_ne : 2 * (n : ℝ) + α + β + 1 ≠ 0 := by
    rcases hn with h1 | h0
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    · cases n with
      | zero => simpa using h0
      | succ k =>
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
        linarith
  have hG2 : Real.Gamma (((n : ℝ) + α + 1) + ((n : ℝ) + β + 1)) =
      (2 * (n : ℝ) + α + β + 1) * Real.Gamma (2 * (n : ℝ) + α + β + 1) := by
    have heq : ((n : ℝ) + α + 1) + ((n : ℝ) + β + 1) = (2 * (n : ℝ) + α + β + 1) + 1 := by ring
    rw [heq, Real.Gamma_add_one h2n_ne]
  have hGa_pos : Real.Gamma (α + β + (n : ℝ) + 1) ≠ 0 := by
    rcases hn with h1 | h0
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      exact (Real.Gamma_pos_of_pos (by linarith)).ne'
    · cases n with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        have hgt : -1 < α + β + 1 := by linarith
        by_cases hpos : 0 < α + β + 1
        · exact (Real.Gamma_pos_of_pos hpos).ne'
        · have hneg : α + β + 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
          have hadd := Real.Gamma_add_one h0
          have hpos2 : 0 < Real.Gamma (α + β + 1 + 1) := Real.Gamma_pos_of_pos (by linarith)
          intro hzero
          rw [hzero, mul_zero] at hadd
          linarith
      | succ k =>
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
        exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2n_ne : Real.Gamma (2 * (n : ℝ) + α + β + 1) ≠ 0 := by
    rw [← hG1]
    have hdp_pos : 0 < (descPochhammer ℝ n).eval (2 * (n : ℝ) + α + β) := by
      rw [descPochhammer_eval_eq_prod_range]
      apply Finset.prod_pos
      intro j hj
      have hjlt : j < n := Finset.mem_range.mp hj
      have hle : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjlt
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    exact mul_ne_zero hdp_pos.ne' hGa_pos
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [hG2, ← hG1]
  have ha_comm : (n : ℝ) + α + 1 = α + (n : ℝ) + 1 := by ring
  have hb_comm : (n : ℝ) + β + 1 = β + (n : ℝ) + 1 := by ring
  rw [ha_comm, hb_comm]
  have hdp_ne : (descPochhammer ℝ n).eval (2 * (n : ℝ) + α + β) ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hG1; exact hG2n_ne hG1.symm
  field_simp [h2n_ne, hGa_pos, hdp_ne, hf]

/-- `L²(μ_{α,β})` norm of Jacobi polynomials (`main.tex:589`). -/
theorem jacobiPoly_l2Norm {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n ∨ α + β + 1 ≠ 0) :
    Real.sqrt (∫ x, (jacobiPoly α β n).eval x ^ 2 ∂(jacobiMeasure α β)) =
      Real.sqrt (((2 : ℝ) ^ (α + β + 1) / (2 * (n : ℝ) + α + β + 1)) *
        (Real.Gamma (α + (n : ℝ) + 1) * Real.Gamma (β + (n : ℝ) + 1) /
          (Real.Gamma (α + β + (n : ℝ) + 1) * (n.factorial : ℝ)))) := by
  have hsq : (fun x : ℝ ↦ (jacobiPoly α β n).eval x ^ 2) =
      fun x : ℝ ↦ (jacobiPoly α β n).eval x * (jacobiPoly α β n).eval x := by ext x; ring
  rw [hsq, jacobiPoly_l2NormSq hα hβ hn]

/-- Jacobi polynomials form an `OrthogonalPolySystem` for `jacobiMeasure α β` (`α, β > -1`). -/
noncomputable def jacobiPoly_orthoPolySystem {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    OrthogonalPolySystem (jacobiMeasure α β) where
  poly := jacobiPoly α β
  natDegree_eq := jacobiPoly_natDegree hα hβ
  integrable_poly f := by
    let wNN : ℝ → NNReal := fun x ↦ Real.toNNReal ((1 - x) ^ α * (1 + x) ^ β)
    have hwNN : Measurable wNN :=
      (((measurable_const.sub measurable_id).pow_const α).mul
        ((measurable_const.add measurable_id).pow_const β)).real_toNNReal
    change Integrable (fun x ↦ f.eval x)
      ((volume.restrict (Ioo (-1 : ℝ) 1)).withDensity fun x ↦ (wNN x : ℝ≥0∞))
    rw [integrable_withDensity_iff_integrable_smul₀ hwNN.aemeasurable]
    refine IntegrableOn.congr_fun (integrableOn_poly_jacobi hα hβ f)
      (fun x ⟨hx1, hx2⟩ ↦ ?_) measurableSet_Ioo
    have hpos : 0 ≤ (1 - x) ^ α * (1 + x) ^ β :=
      mul_nonneg (Real.rpow_nonneg (by linarith) α) (Real.rpow_nonneg (by linarith) β)
    change f.eval x * ((1 - x) ^ α * (1 + x) ^ β) = (wNN x : ℝ) * f.eval x
    rw [Real.coe_toNNReal _ hpos, mul_comm]
  normSq_pos n := by
    rw [jacobiPoly_l2NormSq_beta hα hβ n]
    have h1 : 0 < (2 : ℝ) ^ (α + β + 1) := by positivity
    have h2 : 0 < realChoose (2 * (n : ℝ) + α + β) n := by
      simp only [realChoose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
      apply div_pos _ (by positivity)
      apply Finset.prod_pos
      intro j hj
      have hjlt : j < n := Finset.mem_range.mp hj
      have hle : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjlt
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    have h3 : 0 < ProbabilityTheory.beta ((n : ℝ) + α + 1) ((n : ℝ) + β + 1) :=
      ProbabilityTheory.beta_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  orthogonal hmn := jacobiPoly_orthogonal hα hβ hmn

private lemma exists_jacobi_expansion {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∀ (d : ℕ) (q : Polynomial ℝ), q.natDegree ≤ d →
      ∃ c : ℕ → ℝ, q = ∑ k ∈ Finset.range (d + 1), C (c k) * jacobiPoly α β k
  | 0, q, hdeg => by
    refine ⟨fun _ ↦ q.coeff 0, ?_⟩
    rw [Finset.sum_range_one, jacobiPoly_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hdeg
  | d + 1, q, hdeg => by
    let lcoeff := (jacobiPoly α β (d + 1)).leadingCoeff
    have hlne : lcoeff ≠ 0 := by
      dsimp only [lcoeff]
      rw [leadingCoeff_ne_zero]
      intro h0
      have := jacobiPoly_natDegree hα hβ (d + 1)
      rw [h0, natDegree_zero] at this
      omega
    let a := q.coeff (d + 1) / lcoeff
    let r := q - C a * jacobiPoly α β (d + 1)
    have hr_deg : r.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [r, coeff_sub, coeff_C_mul]
      by_cases hkeq : k = d + 1
      · subst hkeq
        have hc : (jacobiPoly α β (d + 1)).coeff (d + 1) = lcoeff := by
          dsimp only [lcoeff]; rw [leadingCoeff, jacobiPoly_natDegree hα hβ (d + 1)]
        rw [hc]
        dsimp only [a]
        field_simp [hlne]
        ring
      · have hgt : d + 1 < k := by omega
        have hq0 : q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
        have hp0 : (jacobiPoly α β (d + 1)).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [jacobiPoly_natDegree hα hβ (d + 1)]; exact hgt)
        rw [hq0, hp0, mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := exists_jacobi_expansion hα hβ d r hr_deg
    refine ⟨fun k ↦ if k = d + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [ite_true]
    have hsum : ∑ k ∈ Finset.range (d + 1),
          C (if k = d + 1 then a else c k) * jacobiPoly α β k = r := by
      rw [hc]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ d + 1 := by have := Finset.mem_range.mp hk; omega
      simp [hne]
    rw [hsum]
    dsimp only [r]
    ring

/-- Three-term recurrence for Jacobi polynomials (`main.tex:586-588`, `α, β > -1`, `n ≥ 2`):
`2n(n+α+β)(2n+α+β-2) P_n^{(α,β)}(x) =
  (2n+α+β-1)((2n+α+β)(2n+α+β-2) x + α^2 - β^2) P_{n-1}^{(α,β)}(x)
  - 2(n+α-1)(n+β-1)(2n+α+β) P_{n-2}^{(α,β)}(x)`. -/
theorem jacobiPoly_recurrence {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 2 ≤ n) :
    C (2 * (n : ℝ) * ((n : ℝ) + α + β) * (2 * (n : ℝ) + α + β - 2)) * jacobiPoly α β n =
      C (2 * (n : ℝ) + α + β - 1) *
        (C ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β - 2)) * X + C (α ^ 2 - β ^ 2)) *
        jacobiPoly α β (n - 1) -
      C (2 * ((n : ℝ) + α - 1) * ((n : ℝ) + β - 1) * (2 * (n : ℝ) + α + β)) *
        jacobiPoly α β (n - 2) := by
  let S := jacobiPoly_orthoPolySystem hα hβ
  have hdegX : (X * jacobiPoly α β (n - 1)).natDegree ≤ n := by
    calc (X * jacobiPoly α β (n - 1)).natDegree
        ≤ X.natDegree + (jacobiPoly α β (n - 1)).natDegree := natDegree_mul_le
      _ = 1 + (n - 1) := by rw [natDegree_X, jacobiPoly_natDegree hα hβ (n - 1)]
      _ = n := by omega
  obtain ⟨c, hc⟩ := exists_jacobi_expansion hα hβ n (X * jacobiPoly α β (n - 1)) hdegX
  have hint_prod : ∀ (f g : Polynomial ℝ),
      Integrable (fun x ↦ f.eval x * g.eval x) (jacobiMeasure α β) := fun f g ↦ by
    simpa only [eval_mul] using S.integrable_poly (f * g)
  have hproj : ∀ j ≤ n,
      c j * (∫ x, (jacobiPoly α β j).eval x * (jacobiPoly α β j).eval x ∂(jacobiMeasure α β)) =
        ∫ x, (X * jacobiPoly α β (n - 1)).eval x * (jacobiPoly α β j).eval x
          ∂(jacobiMeasure α β) := by
    intro j hj
    have heval : (fun x ↦ (X * jacobiPoly α β (n - 1)).eval x * (jacobiPoly α β j).eval x) =
        fun x ↦ ∑ k ∈ Finset.range (n + 1),
          c k * ((jacobiPoly α β k).eval x * (jacobiPoly α β j).eval x) := by
      ext x
      rw [hc]
      simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heval, integral_finsetSum _ fun k _ ↦ (hint_prod _ _).const_mul (c k)]
    rw [Finset.sum_eq_single j]
    · rw [integral_const_mul]
    · intro k _ hkj
      rw [integral_const_mul, jacobiPoly_orthogonal hα hβ hkj, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hc_zero : ∀ j ≤ n, j + 2 < n → c j = 0 := by
    intro j hj hlt
    have hp := hproj j hj
    have hcomm : (fun x ↦ (X * jacobiPoly α β (n - 1)).eval x * (jacobiPoly α β j).eval x) =
        fun x ↦ (X * jacobiPoly α β j).eval x * (jacobiPoly α β (n - 1)).eval x := by
      ext x; simp only [eval_mul, eval_X]; ring
    conv_rhs at hp =>
      rw [hcomm, integral_jacobiMeasure_eq,
        integral_poly_mul_jacobiPoly_Ioo hα hβ (n - 1) (X * jacobiPoly α β j)]
    have hd : (X * jacobiPoly α β j).natDegree < n - 1 := by
      calc (X * jacobiPoly α β j).natDegree
          ≤ 1 + j := by
            have := natDegree_mul_le (p := (X : Polynomial ℝ)) (q := jacobiPoly α β j)
            rw [natDegree_X, jacobiPoly_natDegree hα hβ j] at this
            exact this
        _ < n - 1 := by omega
    rw [iterate_derivative_eq_zero hd] at hp
    simp only [eval_zero, zero_mul, integral_zero, mul_zero] at hp
    have hpos := S.normSq_pos j
    exact (mul_eq_zero.mp hp).resolve_right hpos.ne'
  have h3term : X * jacobiPoly α β (n - 1) =
      C (c n) * jacobiPoly α β n + C (c (n - 1)) * jacobiPoly α β (n - 1) +
        C (c (n - 2)) * jacobiPoly α β (n - 2) := by
    rw [hc]
    have hsplit : Finset.range (n + 1) = insert n (insert (n - 1) (insert (n - 2)
        (Finset.range (n - 2)))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp)]
    have hrest : ∑ k ∈ Finset.range (n - 2), C (c k) * jacobiPoly α β k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : k < n - 2 := Finset.mem_range.mp hk
      rw [hc_zero k (by omega) (by omega), map_zero, zero_mul]
    rw [hrest, add_zero]
    ring
  -- Helper notation `m := n - 2` so `n = m + 2`, `n - 1 = m + 1`, `n - 2 = m`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1] at hproj
  rw [hsub1, hsub2] at h3term ⊢
  set M : ℝ := (m : ℝ)
  have hMnn : 0 ≤ M := Nat.cast_nonneg m
  have hA : 0 < 2 * M + α + β + 2 := by linarith
  have hB : 0 < 2 * M + α + β + 3 := by linarith
  have hC : 0 < 2 * M + α + β + 4 := by linarith
  have hN1 : 0 < M + α + β + 2 := by linarith
  have hN2 : 0 < M + 2 := by linarith
  have hA1 : 0 < M + α + 1 := by linarith
  have hA2 : 0 < M + α + 2 := by linarith
  have hB1 : 0 < M + β + 1 := by linarith
  have hB2 : 0 < M + β + 2 := by linarith
  -- Compute ratio of consecutive leading coefficients via `realChoose`
  have hLratio : ∀ k : ℕ,
      realChoose (2 * ((k + 1 : ℕ) : ℝ) + α + β) (k + 1) / (2 : ℝ) ^ (k + 1) *
        (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + α + β)) =
      realChoose (2 * (k : ℝ) + α + β) k / (2 : ℝ) ^ k *
        ((2 * ((k + 1 : ℕ) : ℝ) + α + β) * (2 * ((k + 1 : ℕ) : ℝ) + α + β - 1)) := by
    intro k
    have hdp : (descPochhammer ℝ (k + 1)).eval (2 * ((k + 1 : ℕ) : ℝ) + α + β) *
          (((k + 1 : ℕ) : ℝ) + α + β) =
        (2 * ((k + 1 : ℕ) : ℝ) + α + β) * (2 * ((k + 1 : ℕ) : ℝ) + α + β - 1) *
          (descPochhammer ℝ k).eval (2 * (k : ℝ) + α + β) := by
      simp only [descPochhammer_eval_eq_prod_range]
      have hLHS : ∏ j ∈ Finset.range (k + 1), (2 * ((k + 1 : ℕ) : ℝ) + α + β - (j : ℝ)) =
          (2 * ((k + 1 : ℕ) : ℝ) + α + β) *
            ∏ j ∈ Finset.range k, (2 * ((k + 1 : ℕ) : ℝ) + α + β - ((j + 1 : ℕ) : ℝ)) := by
        rw [Finset.prod_range_succ', mul_comm]
        simp
      rw [hLHS]
      cases k with
      | zero =>
        simp only [zero_add, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
          mul_zero, Nat.cast_one]
        ring
      | succ k' =>
        have hLHS2 : ∏ j ∈ Finset.range (k' + 1),
              (2 * ((k' + 1 + 1 : ℕ) : ℝ) + α + β - ((j + 1 : ℕ) : ℝ)) =
            (2 * ((k' + 1 + 1 : ℕ) : ℝ) + α + β - 1) *
              ∏ j ∈ Finset.range k',
                (2 * ((k' + 1 + 1 : ℕ) : ℝ) + α + β - ((j + 2 : ℕ) : ℝ)) := by
          rw [Finset.prod_range_succ', mul_comm]
          simp only [zero_add, Nat.cast_one]
        have hRHS : ∏ j ∈ Finset.range (k' + 1), (2 * ((k' + 1 : ℕ) : ℝ) + α + β - (j : ℝ)) =
            (∏ j ∈ Finset.range k', (2 * ((k' + 1 : ℕ) : ℝ) + α + β - (j : ℝ))) *
              (((k' + 1 + 1 : ℕ) : ℝ) + α + β) := by
          rw [Finset.prod_range_succ]
          congr 1; push_cast; ring
        have hprod_eq : ∏ j ∈ Finset.range k',
              (2 * ((k' + 1 + 1 : ℕ) : ℝ) + α + β - ((j + 2 : ℕ) : ℝ)) =
            ∏ j ∈ Finset.range k', (2 * ((k' + 1 : ℕ) : ℝ) + α + β - (j : ℝ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
        rw [hLHS2, hRHS, hprod_eq]
        ring
    simp only [realChoose_eq_descPochhammer_div, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hkf, hk1, h2k]
    linarith [hdp]
  -- 1. Solve for `c (m + 2)` by matching coefficient of `X^(m + 2)` in `h3term`.
  have hcn : c (m + 2) =
      2 * (M + 2) * (M + α + β + 2) / ((2 * M + α + β + 4) * (2 * M + α + β + 3)) := by
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (m + 2)) h3term
    simp only [coeff_X_mul, coeff_add, coeff_C_mul] at hcoeff
    have h1 : (jacobiPoly α β (m + 1)).coeff (m + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [jacobiPoly_natDegree hα hβ (m + 1)]; omega)
    have h2 : (jacobiPoly α β m).coeff (m + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [jacobiPoly_natDegree hα hβ m]; omega)
    rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero, jacobiPoly_coeff_self,
      jacobiPoly_coeff_self] at hcoeff
    have hL := hLratio (m + 1)
    have hposL : 0 < realChoose (2 * ((m + 2 : ℕ) : ℝ) + α + β) (m + 2) / (2 : ℝ) ^ (m + 2) := by
      apply div_pos _ (by positivity)
      simp only [realChoose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
      apply div_pos _ (by positivity)
      apply Finset.prod_pos
      intro j hj
      have hjlt : j < m + 2 := Finset.mem_range.mp hj
      have hle : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show j ≤ m + 1 by omega)
      push_cast; linarith
    have hL' : realChoose (2 * ((m + 2 : ℕ) : ℝ) + α + β) (m + 2) / (2 : ℝ) ^ (m + 2) *
          (2 * (M + 2) * (M + α + β + 2)) =
        realChoose (2 * ((m + 1 : ℕ) : ℝ) + α + β) (m + 1) / (2 : ℝ) ^ (m + 1) *
          ((2 * M + α + β + 4) * (2 * M + α + β + 3)) := by
      have hidx : m + 1 + 1 = m + 2 := rfl
      rw [hidx] at hL
      have hs1 : 2 * ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + α + β) =
          2 * (M + 2) * (M + α + β + 2) := by dsimp only [M]; push_cast; ring
      have hs2 : (2 * ((m + 2 : ℕ) : ℝ) + α + β) * (2 * ((m + 2 : ℕ) : ℝ) + α + β - 1) =
          (2 * M + α + β + 4) * (2 * M + α + β + 3) := by dsimp only [M]; push_cast; ring
      rw [hs1, hs2] at hL
      exact hL
    have hmul : (realChoose (2 * ((m + 2 : ℕ) : ℝ) + α + β) (m + 2) / (2 : ℝ) ^ (m + 2)) *
          (c (m + 2) * ((2 * M + α + β + 4) * (2 * M + α + β + 3))) =
        (realChoose (2 * ((m + 2 : ℕ) : ℝ) + α + β) (m + 2) / (2 : ℝ) ^ (m + 2)) *
          (2 * (M + 2) * (M + α + β + 2)) := by
      calc (realChoose (2 * ((m + 2 : ℕ) : ℝ) + α + β) (m + 2) / (2 : ℝ) ^ (m + 2)) *
            (c (m + 2) * ((2 * M + α + β + 4) * (2 * M + α + β + 3)))
          = (c (m + 2) * (realChoose (2 * ((m + 2 : ℕ) : ℝ) + α + β) (m + 2) / (2 : ℝ) ^ (m + 2))) *
              ((2 * M + α + β + 4) * (2 * M + α + β + 3)) := by ring
        _ = (realChoose (2 * ((m + 1 : ℕ) : ℝ) + α + β) (m + 1) / (2 : ℝ) ^ (m + 1)) *
              ((2 * M + α + β + 4) * (2 * M + α + β + 3)) := by rw [← hcoeff]
        _ = _ := hL'.symm
    have heq := mul_left_cancel₀ hposL.ne' hmul
    field_simp [hC.ne', hB.ne']
    linarith [heq]
  -- 2. Solve for `c m` from orthogonality `c m * ‖P_m‖² = ⟨P_{m+1}, X P_m⟩`.
  have hcm : c m =
      2 * (M + α + 1) * (M + β + 1) / ((2 * M + α + β + 3) * (2 * M + α + β + 2)) := by
    have hpm := hproj m (by omega)
    have hcomm : (fun x ↦ (X * jacobiPoly α β (m + 1)).eval x * (jacobiPoly α β m).eval x) =
        fun x ↦ (X * jacobiPoly α β m).eval x * (jacobiPoly α β (m + 1)).eval x := by
      ext x; simp only [eval_mul, eval_X]; ring
    rw [hcomm] at hpm
    -- Write `X * P_m = C r * P_{m+1} + q` with `q.natDegree < m + 1`.
    let r := (jacobiPoly α β m).leadingCoeff / (jacobiPoly α β (m + 1)).leadingCoeff
    let q := X * jacobiPoly α β m - C r * jacobiPoly α β (m + 1)
    have hq_deg : q.natDegree < m + 1 := by
      have hle : q.natDegree ≤ m := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        simp only [q, coeff_sub, coeff_C_mul]
        by_cases hkeq : k = m + 1
        · subst hkeq
          rw [coeff_X_mul]
          have hl1 : (jacobiPoly α β m).coeff m = (jacobiPoly α β m).leadingCoeff := by
            rw [leadingCoeff, jacobiPoly_natDegree hα hβ m]
          have hl2 : (jacobiPoly α β (m + 1)).coeff (m + 1) =
              (jacobiPoly α β (m + 1)).leadingCoeff := by
            rw [leadingCoeff, jacobiPoly_natDegree hα hβ (m + 1)]
          have hl2ne : (jacobiPoly α β (m + 1)).leadingCoeff ≠ 0 := by
            rw [leadingCoeff_ne_zero]
            intro h0; have := jacobiPoly_natDegree hα hβ (m + 1); rw [h0, natDegree_zero] at this
            omega
          rw [hl1, hl2]; dsimp only [r]; field_simp [hl2ne]; ring
        · have hgt : m + 1 < k := by omega
          cases k with
          | zero => omega
          | succ k' =>
            rw [coeff_X_mul]
            have h1 : (jacobiPoly α β m).coeff k' = 0 :=
              coeff_eq_zero_of_natDegree_lt (by rw [jacobiPoly_natDegree hα hβ m]; omega)
            have h2 : (jacobiPoly α β (m + 1)).coeff (k' + 1) = 0 :=
              coeff_eq_zero_of_natDegree_lt (by rw [jacobiPoly_natDegree hα hβ (m + 1)]; omega)
            rw [h1, h2, mul_zero, sub_zero]
      omega
    have hsplit : X * jacobiPoly α β m = C r * jacobiPoly α β (m + 1) + q := by
      dsimp only [q]; ring
    have hq_orth : ∫ x, q.eval x * (jacobiPoly α β (m + 1)).eval x ∂(jacobiMeasure α β) = 0 := by
      rw [integral_jacobiMeasure_eq, integral_poly_mul_jacobiPoly_Ioo hα hβ (m + 1) q,
        iterate_derivative_eq_zero hq_deg]
      simp
    have hstep : ∫ x, (X * jacobiPoly α β m).eval x * (jacobiPoly α β (m + 1)).eval x
          ∂(jacobiMeasure α β) =
        r * ∫ x, (jacobiPoly α β (m + 1)).eval x * (jacobiPoly α β (m + 1)).eval x
          ∂(jacobiMeasure α β) := by
      have heq : (fun x ↦ (X * jacobiPoly α β m).eval x * (jacobiPoly α β (m + 1)).eval x) =
          fun x ↦ r * ((jacobiPoly α β (m + 1)).eval x * (jacobiPoly α β (m + 1)).eval x) +
            q.eval x * (jacobiPoly α β (m + 1)).eval x := by
        ext x; rw [hsplit]; simp only [eval_add, eval_mul, eval_C]; ring
      rw [heq, integral_add ((hint_prod _ _).const_mul r) (hint_prod _ _), integral_const_mul,
        hq_orth, add_zero]
    rw [hstep, jacobiPoly_l2NormSq_beta hα hβ m, jacobiPoly_l2NormSq_beta hα hβ (m + 1)] at hpm
    have hbeta_ratio :
        ProbabilityTheory.beta (((m + 1 : ℕ) : ℝ) + α + 1) (((m + 1 : ℕ) : ℝ) + β + 1) =
        ((M + α + 1) * (M + β + 1) / ((2 * M + α + β + 3) * (2 * M + α + β + 2))) *
          ProbabilityTheory.beta ((m : ℝ) + α + 1) ((m : ℝ) + β + 1) := by
      have h1 : (((m + 1 : ℕ) : ℝ) + α + 1) = ((m : ℝ) + α + 1) + 1 := by push_cast; ring
      have h2 : (((m + 1 : ℕ) : ℝ) + β + 1) = ((m : ℝ) + β + 1) + 1 := by push_cast; ring
      rw [h1, h2,
        ProbabilityTheory.beta_add_one_left hA1.ne' (by dsimp only [M] at hB; linarith),
        ProbabilityTheory.beta_add_one_right hB1.ne' (by dsimp only [M] at hA; linarith)]
      dsimp only [M] at hA hB ⊢
      rw [show (m : ℝ) + α + 1 + ((m : ℝ) + β + 1 + 1) = 2 * (m : ℝ) + α + β + 3 by ring,
        show (m : ℝ) + α + 1 + ((m : ℝ) + β + 1) = 2 * (m : ℝ) + α + β + 2 by ring]
      field_simp [hA.ne', hB.ne']
    rw [hbeta_ratio] at hpm
    have hnorm_pos : 0 < (2 : ℝ) ^ (α + β + 1) *
        ProbabilityTheory.beta ((m : ℝ) + α + 1) ((m : ℝ) + β + 1) :=
      mul_pos (by positivity) (ProbabilityTheory.beta_pos (by linarith) (by linarith))
    have hL1_pos : 0 < realChoose (2 * (m : ℝ) + α + β) m := by
      simp only [realChoose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
      apply div_pos _ (by positivity)
      apply Finset.prod_pos
      intro j hj
      have hjlt : j < m := Finset.mem_range.mp hj
      have hle : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjlt
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      linarith
    have hL2_pos : 0 < realChoose (2 * ((m + 1 : ℕ) : ℝ) + α + β) (m + 1) := by
      simp only [realChoose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
      apply div_pos _ (by positivity)
      apply Finset.prod_pos
      intro j hj
      have hjlt : j < m + 1 := Finset.mem_range.mp hj
      have hle : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show j ≤ m by omega)
      push_cast; linarith
    have hr_val : r * realChoose (2 * ((m + 1 : ℕ) : ℝ) + α + β) (m + 1) =
        2 * realChoose (2 * (m : ℝ) + α + β) m := by
      dsimp only [r]
      rw [jacobiPoly_leadingCoeff hα hβ m, jacobiPoly_leadingCoeff hα hβ (m + 1), pow_succ]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m, hL2_pos.ne']
    have hpm' : (c m - 2 * (M + α + 1) * (M + β + 1) /
          ((2 * M + α + β + 3) * (2 * M + α + β + 2))) *
        (realChoose (2 * (m : ℝ) + α + β) m *
          ((2 : ℝ) ^ (α + β + 1) *
            ProbabilityTheory.beta ((m : ℝ) + α + 1) ((m : ℝ) + β + 1))) = 0 := by
      have hcancel : r * ((2 : ℝ) ^ (α + β + 1) *
            realChoose (2 * ((m + 1 : ℕ) : ℝ) + α + β) (m + 1) *
            ((M + α + 1) * (M + β + 1) / ((2 * M + α + β + 3) * (2 * M + α + β + 2)) *
              ProbabilityTheory.beta ((m : ℝ) + α + 1) ((m : ℝ) + β + 1))) =
          (2 * (M + α + 1) * (M + β + 1) / ((2 * M + α + β + 3) * (2 * M + α + β + 2))) *
            (realChoose (2 * (m : ℝ) + α + β) m *
              ((2 : ℝ) ^ (α + β + 1) *
                ProbabilityTheory.beta ((m : ℝ) + α + 1) ((m : ℝ) + β + 1))) := by
        calc r * ((2 : ℝ) ^ (α + β + 1) *
              realChoose (2 * ((m + 1 : ℕ) : ℝ) + α + β) (m + 1) *
              ((M + α + 1) * (M + β + 1) / ((2 * M + α + β + 3) * (2 * M + α + β + 2)) *
                ProbabilityTheory.beta ((m : ℝ) + α + 1) ((m : ℝ) + β + 1)))
            = (r * realChoose (2 * ((m + 1 : ℕ) : ℝ) + α + β) (m + 1)) *
                ((M + α + 1) * (M + β + 1) / ((2 * M + α + β + 3) * (2 * M + α + β + 2))) *
                ((2 : ℝ) ^ (α + β + 1) *
                  ProbabilityTheory.beta ((m : ℝ) + α + 1) ((m : ℝ) + β + 1)) := by ring
          _ = (2 * realChoose (2 * (m : ℝ) + α + β) m) *
                ((M + α + 1) * (M + β + 1) / ((2 * M + α + β + 3) * (2 * M + α + β + 2))) *
                ((2 : ℝ) ^ (α + β + 1) *
                  ProbabilityTheory.beta ((m : ℝ) + α + 1) ((m : ℝ) + β + 1)) := by rw [hr_val]
          _ = _ := by ring
      linarith [hpm, hcancel]
    have hfac_pos : 0 < realChoose (2 * (m : ℝ) + α + β) m *
        ((2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta ((m : ℝ) + α + 1) ((m : ℝ) + β + 1)) :=
      mul_pos hL1_pos hnorm_pos
    linarith [(mul_eq_zero.mp hpm').resolve_right hfac_pos.ne']
  -- 3. Solve for `c (m + 1)` by evaluating `h3term` at `x = 1`.
  have hcm1 : c (m + 1) = (β ^ 2 - α ^ 2) / ((2 * M + α + β + 4) * (2 * M + α + β + 2)) := by
    have hev1 := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) h3term
    simp only [eval_mul, eval_X, eval_add, eval_C, one_mul, jacobiPoly_eval_one] at hev1
    have hP0_pos : 0 < realChoose ((m : ℝ) + α) m := by
      simp only [realChoose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
      apply div_pos _ (by positivity)
      apply Finset.prod_pos
      intro j hj
      have hjlt : j < m := Finset.mem_range.mp hj
      have hle : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjlt
      linarith
    have hP1 : realChoose (((m + 1 : ℕ) : ℝ) + α) (m + 1) =
        (M + α + 1) / (M + 1) * realChoose ((m : ℝ) + α) m := by
      have h := succ_mul_realChoose_add_one ((m : ℝ) + α) m
      have hcast : ((m + 1 : ℕ) : ℝ) + α = (m : ℝ) + α + 1 := by push_cast; ring
      have hm1 : (M + 1) ≠ 0 := by positivity
      rw [hcast]
      dsimp only [M] at hm1 ⊢
      field_simp [hm1]
      push_cast at h
      linarith
    have hP2 : realChoose (((m + 2 : ℕ) : ℝ) + α) (m + 2) =
        (M + α + 2) / (M + 2) * realChoose (((m + 1 : ℕ) : ℝ) + α) (m + 1) := by
      have h := succ_mul_realChoose_add_one (((m + 1 : ℕ) : ℝ) + α) (m + 1)
      have hcast : ((m + 2 : ℕ) : ℝ) + α = ((m + 1 : ℕ) : ℝ) + α + 1 := by push_cast; ring
      have hidx : m + 1 + 1 = m + 2 := rfl
      rw [hidx] at h
      have hcoeff1 : ((m + 2 : ℕ) : ℝ) = M + 2 := by dsimp only [M]; push_cast; ring
      have hcoeff2 : ((m + 1 : ℕ) : ℝ) + α + 1 = M + α + 2 := by dsimp only [M]; push_cast; ring
      rw [hcoeff1, hcoeff2] at h
      rw [hcast, hcoeff2]
      field_simp [hN2.ne']
      linarith [h]
    have hP1_pos : 0 < realChoose (((m + 1 : ℕ) : ℝ) + α) (m + 1) := by
      rw [hP1]; positivity
    have hP0_eq : realChoose ((m : ℝ) + α) m =
        (M + 1) / (M + α + 1) * realChoose (((m + 1 : ℕ) : ℝ) + α) (m + 1) := by
      rw [hP1]
      have hm1 : (M + 1) ≠ 0 := by positivity
      field_simp [hm1, hA1.ne']
    rw [hP2, hP0_eq] at hev1
    have hrel : (1 - c (m + 2) * ((M + α + 2) / (M + 2)) - c (m + 1) -
          c m * ((M + 1) / (M + α + 1))) *
        realChoose (((m + 1 : ℕ) : ℝ) + α) (m + 1) = 0 := by linarith
    have hsum1 : 1 - c (m + 2) * ((M + α + 2) / (M + 2)) - c (m + 1) -
        c m * ((M + 1) / (M + α + 1)) = 0 :=
      (mul_eq_zero.mp hrel).resolve_right hP1_pos.ne'
    rw [hcn, hcm] at hsum1
    have hcm1_eq : c (m + 1) = 1 -
        2 * (M + 2) * (M + α + β + 2) / ((2 * M + α + β + 4) * (2 * M + α + β + 3)) *
          ((M + α + 2) / (M + 2)) -
        2 * (M + α + 1) * (M + β + 1) / ((2 * M + α + β + 3) * (2 * M + α + β + 2)) *
          ((M + 1) / (M + α + 1)) := by linarith
    rw [hcm1_eq]
    field_simp [hA.ne', hB.ne', hC.ne', hN2.ne', hA1.ne']
    ring
  -- 4. Substitute `c (m+2)`, `c (m+1)`, `c m` into `h3term` and clear denominators!
  have hclear : C ((2 * M + α + β + 4) * (2 * M + α + β + 3) * (2 * M + α + β + 2)) *
      (X * jacobiPoly α β (m + 1)) =
    C ((2 * M + α + β + 4) * (2 * M + α + β + 3) * (2 * M + α + β + 2)) *
      (C (c (m + 2)) * jacobiPoly α β (m + 2) +
        C (c (m + 1)) * jacobiPoly α β (m + 1) +
        C (c m) * jacobiPoly α β m) := by rw [h3term]
  rw [hcn, hcm1, hcm] at hclear
  have hc1 : (2 * M + α + β + 4) * (2 * M + α + β + 3) * (2 * M + α + β + 2) *
      (2 * (M + 2) * (M + α + β + 2) / ((2 * M + α + β + 4) * (2 * M + α + β + 3))) =
    2 * (M + 2) * (M + α + β + 2) * (2 * M + α + β + 2) := by
    field_simp [hC.ne', hB.ne']
  have hc2 : (2 * M + α + β + 4) * (2 * M + α + β + 3) * (2 * M + α + β + 2) *
      ((β ^ 2 - α ^ 2) / ((2 * M + α + β + 4) * (2 * M + α + β + 2))) =
    (2 * M + α + β + 3) * (β ^ 2 - α ^ 2) := by
    field_simp [hC.ne', hA.ne']
  have hc3 : (2 * M + α + β + 4) * (2 * M + α + β + 3) * (2 * M + α + β + 2) *
      (2 * (M + α + 1) * (M + β + 1) / ((2 * M + α + β + 3) * (2 * M + α + β + 2))) =
    2 * (M + α + 1) * (M + β + 1) * (2 * M + α + β + 4) := by
    field_simp [hB.ne', hA.ne']
  have hexpand : C ((2 * M + α + β + 4) * (2 * M + α + β + 3) * (2 * M + α + β + 2)) *
      (C (2 * (M + 2) * (M + α + β + 2) / ((2 * M + α + β + 4) * (2 * M + α + β + 3))) *
        jacobiPoly α β (m + 2) +
       C ((β ^ 2 - α ^ 2) / ((2 * M + α + β + 4) * (2 * M + α + β + 2))) *
        jacobiPoly α β (m + 1) +
       C (2 * (M + α + 1) * (M + β + 1) / ((2 * M + α + β + 3) * (2 * M + α + β + 2))) *
        jacobiPoly α β m) =
      C (2 * (M + 2) * (M + α + β + 2) * (2 * M + α + β + 2)) * jacobiPoly α β (m + 2) +
      C ((2 * M + α + β + 3) * (β ^ 2 - α ^ 2)) * jacobiPoly α β (m + 1) +
      C (2 * (M + α + 1) * (M + β + 1) * (2 * M + α + β + 4)) * jacobiPoly α β m := by
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, hc1, hc2, hc3]
  rw [hexpand] at hclear
  have hLHS : 2 * ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + α + β) *
      (2 * ((m + 2 : ℕ) : ℝ) + α + β - 2) =
    2 * (M + 2) * (M + α + β + 2) * (2 * M + α + β + 2) := by dsimp only [M]; push_cast; ring
  have hR1 : (2 * ((m + 2 : ℕ) : ℝ) + α + β - 1) *
      ((2 * ((m + 2 : ℕ) : ℝ) + α + β) * (2 * ((m + 2 : ℕ) : ℝ) + α + β - 2)) =
    (2 * M + α + β + 4) * (2 * M + α + β + 3) * (2 * M + α + β + 2) := by
    dsimp only [M]; push_cast; ring
  have hR2 : (2 * ((m + 2 : ℕ) : ℝ) + α + β - 1) * (α ^ 2 - β ^ 2) =
    -((2 * M + α + β + 3) * (β ^ 2 - α ^ 2)) := by dsimp only [M]; push_cast; ring
  have hR3 : 2 * (((m + 2 : ℕ) : ℝ) + α - 1) * (((m + 2 : ℕ) : ℝ) + β - 1) *
      (2 * ((m + 2 : ℕ) : ℝ) + α + β) =
    2 * (M + α + 1) * (M + β + 1) * (2 * M + α + β + 4) := by dsimp only [M]; push_cast; ring
  rw [hLHS, hR3]
  have hmid : C (2 * ((m + 2 : ℕ) : ℝ) + α + β - 1) *
      (C ((2 * ((m + 2 : ℕ) : ℝ) + α + β) * (2 * ((m + 2 : ℕ) : ℝ) + α + β - 2)) * X +
        C (α ^ 2 - β ^ 2)) * jacobiPoly α β (m + 1) =
    C ((2 * M + α + β + 4) * (2 * M + α + β + 3) * (2 * M + α + β + 2)) *
      (X * jacobiPoly α β (m + 1)) -
    C ((2 * M + α + β + 3) * (β ^ 2 - α ^ 2)) * jacobiPoly α β (m + 1) := by
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, hR1, hR2, map_neg, add_mul, neg_mul]
    ring
  rw [hmid, hclear]
  ring

end Papers.arxiv_2504_15841
