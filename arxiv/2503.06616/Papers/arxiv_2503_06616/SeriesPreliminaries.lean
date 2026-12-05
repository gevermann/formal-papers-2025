module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengxiang Xue, Yuankui Ma, Taekyun Kim, Dae
   San Kim, Wenpeng Zhang, "Probabilistic degenerate poly-Bell polynomials associated with
   random variables", arXiv:2503.06616, https://arxiv.org/abs/2503.06616. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Series Preliminaries for Probabilistic Degenerate Poly-Bell Polynomials

Formal algebraic, power-series, and real-analytic preliminaries supporting the formalization of
Xue--Ma--Kim--Kim--Zhang (`arXiv:2503.06616v1`).

## Main declarations

- `Papers.arxiv_2503_06616.carlitzStirlingFirst`: Carlitz degenerate Stirling numbers of the
  first kind $S_{1, \lambda}(n, k) = \sum_{m=0}^n s(n, m)\, \lambda^{m - k}
  \genfrac{\{}{\}}{0pt}{}{m}{k}$, Pochhammer basis transitions, and two-sided orthogonality with
  `degenerateStirlingSecond`.
- `Papers.arxiv_2503_06616.degStirlingFirstPow`,
  `Papers.arxiv_2503_06616.degExp_eq_exp_subst_degLog`,
  `Papers.arxiv_2503_06616.carlitzStirlingFirstPow`,
  `Papers.arxiv_2503_06616.paperDegLog`: formal power-series exponential generating functions
  for degenerate Stirling numbers of the first kind and compositional inversion between
  `PowerSeries.degExp lam 1 - 1` and `paperDegLog R lam`.
- `Papers.arxiv_2503_06616.lahPow`: formal exponential generating series for unsigned Lah numbers
  and its power identity $\frac{1}{k!} \bigl(\frac{X}{1 - X}\bigr)^k =
  \sum_{n=k}^\infty L(n, k) \frac{X^n}{n!}$.
- `Papers.arxiv_2503_06616.degPolyExpSeries`,
  `Papers.arxiv_2503_06616.degeneratePolyBellPoly`,
  `Papers.arxiv_2503_06616.degPolyExp`: formal degenerate polyexponential series
  $\mathrm{Ei}_{k, \lambda}(X)$, degenerate poly-Bell polynomials
  $\mathrm{Bel}_{n, \lambda}^{(k)}(x)$, and the convergent real-analytic function
  $\mathrm{Ei}_{k, \lambda}(x)$ on $\{|\lambda x| < 1\}$.

## Source correspondence

Formalizes the preliminary identities recalled in Section 1 of `arXiv:2503.06616v1`:
Carlitz degenerate Stirling numbers of the first kind and degenerate logarithm (eq. (10)--(11)),
degenerate polyexponential functions (eq. (13)), degenerate poly-Bell polynomials (eq. (14)), and
unsigned Lah generating series (eq. (16)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_06616

open Finset Polynomial
open scoped PowerSeries Topology

/-! ### Part A: Carlitz degenerate Stirling numbers of the first kind -/

section CarlitzStirlingFirst

variable {A : Type*} [CommRing A]

/-- Carlitz degenerate Stirling number of the first kind
$S_{1, \lambda}(n, k) = \sum_{m=0}^n s(n, m)\, \lambda^{m - k} \genfrac{\{}{\}}{0pt}{}{m}{k}$
in a commutative ring $A$, giving the coefficients of $(X)_n = \sum_{k=0}^n S_{1, \lambda}(n, k)
(X)_{k, \lambda}$. -/
def carlitzStirlingFirst (lam : A) (n k : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1),
    (Nat.signedStirlingFirst n m : A) * lam ^ (m - k) * (m.stirlingSecond k : A)

/-- Unfolding identity for `carlitzStirlingFirst`. -/
theorem carlitzStirlingFirst_def (lam : A) (n k : ℕ) :
    carlitzStirlingFirst lam n k =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n m : A) * lam ^ (m - k) * (m.stirlingSecond k : A) :=
  rfl

/-- Carlitz degenerate Stirling numbers of the first kind vanish above the diagonal ($n < k$). -/
theorem carlitzStirlingFirst_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    carlitzStirlingFirst lam n k = 0 := by
  rw [carlitzStirlingFirst_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmk : m < k := lt_of_lt_of_le (Finset.mem_range.mp hm) h
  simp [Nat.stirlingSecond_eq_zero_of_lt hmk]

@[simp, grind =] theorem carlitzStirlingFirst_zero_succ (lam : A) (k : ℕ) :
    carlitzStirlingFirst lam 0 (k + 1) = 0 :=
  carlitzStirlingFirst_eq_zero_of_lt lam (Nat.zero_lt_succ k)

@[simp, grind =] theorem carlitzStirlingFirst_succ_zero (lam : A) (n : ℕ) :
    carlitzStirlingFirst lam (n + 1) 0 = 0 := by
  rw [carlitzStirlingFirst_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  cases m <;> simp

@[simp, grind =] theorem carlitzStirlingFirst_self (lam : A) (n : ℕ) :
    carlitzStirlingFirst lam n n = 1 := by
  rw [carlitzStirlingFirst_def, Finset.sum_range_succ]
  have hlow : ∑ m ∈ Finset.range n,
      (Nat.signedStirlingFirst n m : A) * lam ^ (m - n) * (m.stirlingSecond n : A) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hm)]
  simp [hlow, Nat.stirlingSecond_self]

@[simp, grind =] theorem carlitzStirlingFirst_zero_left (n k : ℕ) :
    carlitzStirlingFirst (0 : A) n k = (Nat.signedStirlingFirst n k : A) := by
  rw [carlitzStirlingFirst_def]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [Nat.stirlingSecond_self]
    · intro m _ hmk
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
      · simp [zero_pow (by omega : m - k ≠ 0)]
    · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    rw [Nat.signedStirlingFirst_eq_zero_of_lt hnk, Int.cast_zero]
    exact Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) hnk)]

@[simp, grind =] theorem carlitzStirlingFirst_one_left (n k : ℕ) :
    carlitzStirlingFirst (1 : A) n k = if n = k then 1 else 0 := by
  rw [carlitzStirlingFirst_def]
  have h := congrArg (Int.cast (R := A)) (Nat.sum_signedStirlingFirst_mul_stirlingSecond n k)
  simpa [Int.cast_sum] using h

/-- Ring homomorphisms preserve Carlitz degenerate Stirling numbers of the first kind. -/
theorem RingHom.map_carlitzStirlingFirst {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (carlitzStirlingFirst lam n k) = carlitzStirlingFirst (f lam) n k := by
  simp [carlitzStirlingFirst_def]

/-- Degenerate falling Pochhammer expansion of monomials:
$X^n = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} \lambda^{n - k} (X)_{k, \lambda}$ in $A[X]$. -/
theorem X_pow_eq_sum_degenerateDescPochhammer (lam : A) (n : ℕ) :
    (X : A[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.stirlingSecond k : A) * lam ^ (n - k)) * degenerateDescPochhammer A lam k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        degenerateDescPochhammer A lam k * X =
          degenerateDescPochhammer A lam (k + 1) +
            C ((k : A) * lam) * degenerateDescPochhammer A lam k := fun k ↦ by
      rw [degenerateDescPochhammer_succ]; ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            C ((n.stirlingSecond k : A) * lam ^ (n - k) * ((k : A) * lam)) *
              degenerateDescPochhammer A lam k =
          ∑ k ∈ Finset.range (n + 1),
            C (((k + 1 : A) * (n.stirlingSecond (k + 1) : A)) * lam ^ (n - k)) *
              degenerateDescPochhammer A lam (k + 1) := by
      have htop :
          C ((n.stirlingSecond (n + 1) : A) * lam ^ (n - (n + 1)) * (((n + 1 : ℕ) : A) * lam)) *
              degenerateDescPochhammer A lam (n + 1) = 0 := by
        simp [Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ (fun k ↦
          C ((n.stirlingSecond k : A) * lam ^ (n - k) * ((k : A) * lam)) *
            degenerateDescPochhammer A lam k) (n + 1),
        Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases le_or_gt (k + 1) n with hkn | hlt
      · have hpow : lam ^ (n - (k + 1)) * lam = lam ^ (n - k) := by
          rw [← pow_succ, show n - (k + 1) + 1 = n - k by omega]
        congr 1; congr 1
        rw [Nat.cast_add, Nat.cast_one]
        calc (n.stirlingSecond (k + 1) : A) * lam ^ (n - (k + 1)) * (((k : A) + 1) * lam)
            = ((k : A) + 1) * (n.stirlingSecond (k + 1) : A) *
                (lam ^ (n - (k + 1)) * lam) := by ring
          _ = ((k : A) + 1) * (n.stirlingSecond (k + 1) : A) * lam ^ (n - k) := by rw [hpow]
      · simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [mul_assoc, hstep, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← map_mul]
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, map_zero, add_zero,
      Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.succ_sub_succ_eq_sub, add_mul, map_add, Finset.sum_add_distrib]
    exact add_comm _ _

/-- Carlitz degenerate Stirling inversion of the falling Pochhammer polynomial:
$(X)_n = \sum_{k=0}^n S_{1, \lambda}(n, k)\, (X)_{k, \lambda}$ in $A[X]$. -/
theorem descPochhammer_eq_sum_carlitzStirlingFirst (lam : A) (n : ℕ) :
    descPochhammer A n =
      ∑ k ∈ Finset.range (n + 1),
        C (carlitzStirlingFirst lam n k) * degenerateDescPochhammer A lam k := by
  rw [descPochhammer_eq_sum_C_signedStirlingFirst]
  calc ∑ m ∈ Finset.range (n + 1), C (Nat.signedStirlingFirst n m : A) * (X : A[X]) ^ m
      = ∑ m ∈ Finset.range (n + 1), C (Nat.signedStirlingFirst n m : A) *
          ∑ k ∈ Finset.range (n + 1),
            C ((m.stirlingSecond k : A) * lam ^ (m - k)) * degenerateDescPochhammer A lam k := by
        refine Finset.sum_congr rfl fun m hm ↦ congrArg (C _ * ·) ?_
        rw [X_pow_eq_sum_degenerateDescPochhammer lam m]
        refine Finset.sum_subset (Finset.range_mono (by
          have := Finset.mem_range.mp hm; omega)) fun k _ hk ↦ ?_
        have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
        simp [Nat.stirlingSecond_eq_zero_of_lt hmk]
    _ = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          C ((Nat.signedStirlingFirst n m : A) * lam ^ (m - k) * (m.stirlingSecond k : A)) *
            degenerateDescPochhammer A lam k := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [← mul_assoc, ← map_mul]
        congr 2; ring
    _ = ∑ k ∈ Finset.range (n + 1),
          C (carlitzStirlingFirst lam n k) * degenerateDescPochhammer A lam k := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [carlitzStirlingFirst_def, map_sum, Finset.sum_mul]

private lemma eq_of_sum_C_mul_descPochhammer_eq :
    ∀ (N : ℕ) (a b : ℕ → A),
      ∑ j ∈ Finset.range N, C (a j) * descPochhammer A j =
        ∑ j ∈ Finset.range N, C (b j) * descPochhammer A j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun p : A[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, finsetSum_coeff, coeff_add, coeff_C_mul,
      coeff_descPochhammer, Nat.signedStirlingFirst_self, Int.cast_one, mul_one] at hcoeff
    have hlow : ∀ c : ℕ → A,
        ∑ j ∈ Finset.range N, c j * (Nat.signedStirlingFirst j N : A) = 0 := fun c ↦
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hj), Int.cast_zero, mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_C_mul_descPochhammer_eq N a b (add_right_cancel h) m hlt
    · exact hcoeff

private lemma eq_of_sum_C_mul_degenerateDescPochhammer_eq (lam : A) :
    ∀ (N : ℕ) (a b : ℕ → A),
      ∑ j ∈ Finset.range N, C (a j) * degenerateDescPochhammer A lam j =
        ∑ j ∈ Finset.range N, C (b j) * degenerateDescPochhammer A lam j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun p : A[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, finsetSum_coeff, coeff_add, coeff_C_mul,
      coeff_degenerateDescPochhammer, degenerateStirlingFirst_self, mul_one] at hcoeff
    have hlow : ∀ c : ℕ → A,
        ∑ j ∈ Finset.range N, c j * degenerateStirlingFirst lam j N = 0 := fun c ↦
      Finset.sum_eq_zero fun j hj ↦ by
        rw [degenerateStirlingFirst_eq_zero_of_lt lam (Finset.mem_range.mp hj), mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_C_mul_degenerateDescPochhammer_eq lam N a b (add_right_cancel h) m hlt
    · exact hcoeff

/-- First orthogonality between Carlitz degenerate Stirling numbers of the first kind and
degenerate Stirling numbers of the second kind:
$\sum_{k=0}^n S_{1, \lambda}(n, k) \genfrac{\{}{\}}{0pt}{}{k}{m}_\lambda = \delta_{n, m}$. -/
theorem sum_carlitzStirlingFirst_mul_degenerateStirlingSecond (lam : A) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        carlitzStirlingFirst lam n k * degenerateStirlingSecond lam k m =
      if n = m then 1 else 0 := by
  by_cases hmn : m ≤ n
  · have hexp :
        ∑ r ∈ Finset.range (n + 1),
            C (∑ k ∈ Finset.range (n + 1),
              carlitzStirlingFirst lam n k * degenerateStirlingSecond lam k r) *
                descPochhammer A r =
          ∑ r ∈ Finset.range (n + 1),
            C (if n = r then (1 : A) else 0) * descPochhammer A r := by
      calc ∑ r ∈ Finset.range (n + 1),
              C (∑ k ∈ Finset.range (n + 1),
                carlitzStirlingFirst lam n k * degenerateStirlingSecond lam k r) *
                  descPochhammer A r
          = ∑ k ∈ Finset.range (n + 1), C (carlitzStirlingFirst lam n k) *
              ∑ r ∈ Finset.range (n + 1),
                C (degenerateStirlingSecond lam k r) * descPochhammer A r := by
            simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, ← map_mul]
            exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1),
              C (carlitzStirlingFirst lam n k) * degenerateDescPochhammer A lam k := by
            refine Finset.sum_congr rfl fun k hk ↦ congrArg (C _ * ·) ?_
            rw [degenerateDescPochhammer_eq_sum_degenerateStirlingSecond lam k]
            refine (Finset.sum_subset (Finset.range_mono (by
              have := Finset.mem_range.mp hk; omega)) fun r _ hr ↦ ?_).symm
            have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hr; omega
            simp [degenerateStirlingSecond_eq_zero_of_lt lam hkr]
        _ = descPochhammer A n := (descPochhammer_eq_sum_carlitzStirlingFirst lam n).symm
        _ = ∑ r ∈ Finset.range (n + 1),
              C (if n = r then (1 : A) else 0) * descPochhammer A r := by
            simp [ite_mul]
    exact eq_of_sum_C_mul_descPochhammer_eq (n + 1) _ _ hexp m (Nat.lt_succ_of_le hmn)
  · have hnm : n < m := Nat.lt_of_not_ge hmn
    rw [ite_eq_right hnm.ne]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm
    simp [degenerateStirlingSecond_eq_zero_of_lt lam hkm]

/-- Second orthogonality between degenerate Stirling numbers of the second kind and Carlitz
degenerate Stirling numbers of the first kind:
$\sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda S_{1, \lambda}(k, m) = \delta_{n, m}$. -/
theorem sum_degenerateStirlingSecond_mul_carlitzStirlingFirst (lam : A) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * carlitzStirlingFirst lam k m =
      if n = m then 1 else 0 := by
  by_cases hmn : m ≤ n
  · have hexp :
        ∑ r ∈ Finset.range (n + 1),
            C (∑ k ∈ Finset.range (n + 1),
              degenerateStirlingSecond lam n k * carlitzStirlingFirst lam k r) *
                degenerateDescPochhammer A lam r =
          ∑ r ∈ Finset.range (n + 1),
            C (if n = r then (1 : A) else 0) * degenerateDescPochhammer A lam r := by
      calc ∑ r ∈ Finset.range (n + 1),
              C (∑ k ∈ Finset.range (n + 1),
                degenerateStirlingSecond lam n k * carlitzStirlingFirst lam k r) *
                  degenerateDescPochhammer A lam r
          = ∑ k ∈ Finset.range (n + 1), C (degenerateStirlingSecond lam n k) *
              ∑ r ∈ Finset.range (n + 1),
                C (carlitzStirlingFirst lam k r) * degenerateDescPochhammer A lam r := by
            simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, ← map_mul]
            exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1),
              C (degenerateStirlingSecond lam n k) * descPochhammer A k := by
            refine Finset.sum_congr rfl fun k hk ↦ congrArg (C _ * ·) ?_
            rw [descPochhammer_eq_sum_carlitzStirlingFirst lam k]
            refine (Finset.sum_subset (Finset.range_mono (by
              have := Finset.mem_range.mp hk; omega)) fun r _ hr ↦ ?_).symm
            have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hr; omega
            simp [carlitzStirlingFirst_eq_zero_of_lt lam hkr]
        _ = degenerateDescPochhammer A lam n :=
            (degenerateDescPochhammer_eq_sum_degenerateStirlingSecond lam n).symm
        _ = ∑ r ∈ Finset.range (n + 1),
              C (if n = r then (1 : A) else 0) * degenerateDescPochhammer A lam r := by
            simp [ite_mul]
    exact eq_of_sum_C_mul_degenerateDescPochhammer_eq lam (n + 1) _ _ hexp m
      (Nat.lt_succ_of_le hmn)
  · have hnm : n < m := Nat.lt_of_not_ge hmn
    rw [ite_eq_right hnm.ne]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm
    simp [carlitzStirlingFirst_eq_zero_of_lt lam hkm]

end CarlitzStirlingFirst

/-! ### Formal EGFs for degenerate Stirling numbers and degenerate logarithm -/

section DegStirlingSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{s(n, k) \lambda^{n - k}}{n!} X^n \in R\llbracket X \rrbracket$
of `degenerateStirlingFirst`. -/
def degStirlingFirstPow (lam : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingFirst lam n k

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{S_{1, \lambda}(n, k)}{n!} X^n \in R\llbracket X \rrbracket$
of `carlitzStirlingFirst`. -/
def carlitzStirlingFirstPow (lam : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * carlitzStirlingFirst lam n k

/-- The formal Carlitz degenerate logarithm series
$\log_\lambda(1 + X) = \sum_{n=1}^{\infty} \frac{S_{1, \lambda}(n, 1)}{n!} X^n
= \frac{(1 + X)^\lambda - 1}{\lambda} \in R\llbracket X \rrbracket$. -/
def paperDegLog (lam : R) : R⟦X⟧ :=
  carlitzStirlingFirstPow R lam 1

variable {R}

/-- Unfolding identity for `degStirlingFirstPow`. -/
theorem degStirlingFirstPow_def (lam : R) (k : ℕ) :
    degStirlingFirstPow R lam k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingFirst lam n k :=
  rfl

@[simp, grind =] theorem coeff_degStirlingFirstPow (lam : R) (k n : ℕ) :
    PowerSeries.coeff n (degStirlingFirstPow R lam k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingFirst lam n k :=
  PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_degStirlingFirstPow (lam : R) (k : ℕ) :
    PowerSeries.constantCoeff (degStirlingFirstPow R lam k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degStirlingFirstPow]
  cases k <;> simp

@[simp] theorem map_degStirlingFirstPow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (k : ℕ) :
    PowerSeries.map f (degStirlingFirstPow R lam k) = degStirlingFirstPow S (f lam) k := by
  ext n
  simp [RingHom.map_rat_algebraMap, RingHom.map_degenerateStirlingFirst]

@[simp] theorem degStirlingFirstPow_zero (lam : R) :
    degStirlingFirstPow R lam 0 = 1 := by
  ext n; cases n <;> simp

omit [Algebra ℚ R] in
private lemma rescale_C_mul (a c : R) (f : R⟦X⟧) :
    PowerSeries.rescale a (PowerSeries.C c * f) = PowerSeries.C c * PowerSeries.rescale a f := by
  rw [map_mul]
  congr 1
  refine PowerSeries.ext fun n ↦ by cases n <;> simp

omit [Algebra ℚ R] in
private lemma subst_C_mul {a : R⟦X⟧} (ha : PowerSeries.HasSubst a) (c : R) (f : R⟦X⟧) :
    (PowerSeries.C c * f).subst a = PowerSeries.C c * f.subst a := by
  rw [PowerSeries.subst_mul ha, PowerSeries.subst_C]
  rfl

/-- Power identity $(L_\lambda(X))^k = k!\, \sum_{n=0}^{\infty}
\frac{s(n, k) \lambda^{n - k}}{n!} X^n$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degLog_pow_eq_factorial_smul_degStirlingFirstPow (lam : R) (k : ℕ) :
    (PowerSeries.degLog lam) ^ k = (k.factorial : R) • degStirlingFirstPow R lam k := by
  have hpoly :
      (PowerSeries.degLog (Polynomial.X : ℚ[X])) ^ k =
        PowerSeries.C (k.factorial : ℚ[X]) *
          degStirlingFirstPow ℚ[X] (Polynomial.X : ℚ[X]) k := by
    have hmul :
        PowerSeries.C (Polynomial.X ^ k : ℚ[X]) *
            (PowerSeries.degLog (Polynomial.X : ℚ[X])) ^ k =
          PowerSeries.C (Polynomial.X ^ k : ℚ[X]) *
            (PowerSeries.C (k.factorial : ℚ[X]) *
              degStirlingFirstPow ℚ[X] (Polynomial.X : ℚ[X]) k) := by
      calc PowerSeries.C (Polynomial.X ^ k : ℚ[X]) *
              (PowerSeries.degLog (Polynomial.X : ℚ[X])) ^ k
          = (PowerSeries.C (Polynomial.X : ℚ[X]) *
              PowerSeries.degLog (Polynomial.X : ℚ[X])) ^ k := by
            rw [mul_pow, ← map_pow]
        _ = (PowerSeries.rescale (Polynomial.X : ℚ[X]) (PowerSeries.log ℚ[X])) ^ k := by
            rw [PowerSeries.C_mul_degLog]
        _ = PowerSeries.rescale (Polynomial.X : ℚ[X]) ((PowerSeries.log ℚ[X]) ^ k) :=
            (map_pow (PowerSeries.rescale (Polynomial.X : ℚ[X])) _ k).symm
        _ = PowerSeries.rescale (Polynomial.X : ℚ[X])
              (PowerSeries.C (k.factorial : ℚ[X]) * PowerSeries.stirlingFirstPow ℚ[X] k) := by
            rw [PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.smul_eq_C_mul]
        _ = PowerSeries.C (k.factorial : ℚ[X]) * PowerSeries.rescale (Polynomial.X : ℚ[X])
              (PowerSeries.stirlingFirstPow ℚ[X] k) := rescale_C_mul _ _ _
        _ = PowerSeries.C (Polynomial.X ^ k : ℚ[X]) *
              (PowerSeries.C (k.factorial : ℚ[X]) *
                degStirlingFirstPow ℚ[X] (Polynomial.X : ℚ[X]) k) := by
            refine PowerSeries.ext fun n ↦ ?_
            simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
              PowerSeries.coeff_stirlingFirstPow, coeff_degStirlingFirstPow,
              degenerateStirlingFirst_def]
            rcases lt_or_ge n k with hlt | hle
            · simp [Nat.signedStirlingFirst_eq_zero_of_lt hlt]
            · rw [div_eq_mul_one_div, map_mul, map_intCast]
              have hpow : (Polynomial.X : ℚ[X]) ^ n =
                  (Polynomial.X : ℚ[X]) ^ k * (Polynomial.X : ℚ[X]) ^ (n - k) := by
                rw [← pow_add, Nat.add_sub_of_le hle]
              rw [hpow]
              ring
    refine PowerSeries.ext fun n ↦ ?_
    have hcoeff := congrArg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hcoeff
    exact mul_left_cancel₀ (pow_ne_zero k Polynomial.X_ne_zero) hcoeff
  let f : ℚ[X] →+* R := (Polynomial.aeval lam).toRingHom
  have hmap := congrArg (PowerSeries.map f) hpoly
  have hfx : f (Polynomial.X : ℚ[X]) = lam := Polynomial.aeval_X lam
  rw [map_pow, PowerSeries.map_degLog, map_mul, PowerSeries.map_C, map_natCast,
    map_degStirlingFirstPow, hfx, ← PowerSeries.smul_eq_C_mul] at hmap
  exact hmap

/-- Formal exponential-logarithmic representation
$e_\lambda^y(X) = \exp\bigl(y\, L_\lambda(X)\bigr)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem degExp_eq_exp_subst_degLog (lam y : R) :
    PowerSeries.degExp lam y =
      (PowerSeries.exp R).subst (PowerSeries.C y * PowerSeries.degLog lam) := by
  let u : R⟦X⟧ := PowerSeries.C y * PowerSeries.degLog lam
  have hu : PowerSeries.HasSubst u :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  ext n
  rw [PowerSeries.coeff_degExp, PowerSeries.coeff_subst' hu]
  have hpow_coeff : ∀ k : ℕ, PowerSeries.coeff n (u ^ k) =
      y ^ k * ((k.factorial : R) *
        (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingFirst lam n k)) := by
    intro k
    rw [show u ^ k =
        PowerSeries.C (y ^ k) * (PowerSeries.C (k.factorial : R) * degStirlingFirstPow R lam k) by
      simp [u, mul_pow, ← map_pow, degLog_pow_eq_factorial_smul_degStirlingFirstPow,
        PowerSeries.smul_eq_C_mul]]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_degStirlingFirstPow]
  have hfin : (fun d : ℕ ↦ PowerSeries.coeff d (PowerSeries.exp R) •
        PowerSeries.coeff n (u ^ d)).support ⊆ (Finset.range (n + 1) : Set ℕ) := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnk
    have hgt : n < k := by omega
    exact hk (by simp [hpow_coeff k, degenerateStirlingFirst_eq_zero_of_lt lam hgt])
  rw [finsum_eq_sum_of_support_subset _ hfin,
    degenerateDescFactorial_eq_sum_degenerateStirlingFirst, Algebra.smul_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, PowerSeries.coeff_exp, hpow_coeff k]
  have hfac : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
  symm
  calc algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        (y ^ k * ((k.factorial : R) *
          (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingFirst lam n k)))
      = (algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R)) *
          (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
            (degenerateStirlingFirst lam n k * y ^ k)) := by ring
    _ = algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (degenerateStirlingFirst lam n k * y ^ k) := by
        rw [hfac, one_mul, one_div]

/-- Unfolding identity for `carlitzStirlingFirstPow`. -/
theorem carlitzStirlingFirstPow_def (lam : R) (k : ℕ) :
    carlitzStirlingFirstPow R lam k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * carlitzStirlingFirst lam n k :=
  rfl

@[simp, grind =] theorem coeff_carlitzStirlingFirstPow (lam : R) (k n : ℕ) :
    PowerSeries.coeff n (carlitzStirlingFirstPow R lam k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * carlitzStirlingFirst lam n k :=
  PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_carlitzStirlingFirstPow (lam : R) (k : ℕ) :
    PowerSeries.constantCoeff (carlitzStirlingFirstPow R lam k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_carlitzStirlingFirstPow]
  cases k <;> simp

@[simp] theorem map_carlitzStirlingFirstPow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (k : ℕ) :
    PowerSeries.map f (carlitzStirlingFirstPow R lam k) = carlitzStirlingFirstPow S (f lam) k := by
  ext n
  simp [RingHom.map_rat_algebraMap, RingHom.map_carlitzStirlingFirst]

@[simp] theorem carlitzStirlingFirstPow_zero (lam : R) :
    carlitzStirlingFirstPow R lam 0 = 1 := by
  ext n; cases n <;> simp

@[simp] theorem carlitzStirlingFirstPow_zero_left (k : ℕ) :
    carlitzStirlingFirstPow R 0 k = PowerSeries.stirlingFirstPow R k := by
  ext n
  simp only [coeff_carlitzStirlingFirstPow, carlitzStirlingFirst_zero_left,
    PowerSeries.coeff_stirlingFirstPow]
  rw [← map_intCast (algebraMap ℚ R), ← map_mul]
  congr 1; ring

/-- Unfolding identity for `paperDegLog`. -/
theorem paperDegLog_def (lam : R) :
    paperDegLog R lam = carlitzStirlingFirstPow R lam 1 :=
  rfl

@[simp] theorem constantCoeff_paperDegLog (lam : R) :
    PowerSeries.constantCoeff (paperDegLog R lam) = 0 := by
  simp [paperDegLog_def]

@[simp] theorem paperDegLog_zero_left :
    paperDegLog R 0 = PowerSeries.log R := by
  simp [paperDegLog_def]

@[simp] theorem map_paperDegLog {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) :
    PowerSeries.map f (paperDegLog R lam) = paperDegLog S (f lam) := by
  simp [paperDegLog_def]

private lemma coeff_stirlingSecondPow_subst_C_mul_log (lam : R) (k n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.stirlingSecondPow R k).subst (PowerSeries.C lam * PowerSeries.log R)) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ∑ m ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n m : R) * lam ^ m * (m.stirlingSecond k : R) := by
  let u : R⟦X⟧ := PowerSeries.C lam * PowerSeries.log R
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.log.mul_right
  rw [PowerSeries.coeff_subst' hu]
  have hpow_coeff : ∀ m : ℕ, PowerSeries.coeff n (u ^ m) =
      lam ^ m * ((m.factorial : R) *
        (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (Nat.signedStirlingFirst n m : R))) := by
    intro m
    rw [show u ^ m = PowerSeries.C (lam ^ m) *
        (PowerSeries.C (m.factorial : R) * PowerSeries.stirlingFirstPow R m) by
      simp [u, mul_pow, ← map_pow, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
        PowerSeries.smul_eq_C_mul]]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_stirlingFirstPow,
      ← map_intCast (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R), div_eq_mul_inv,
      one_div, map_mul, mul_comm (algebraMap ℚ R (Nat.signedStirlingFirst n m : ℚ))]
  have hfin : (fun d : ℕ ↦ PowerSeries.coeff d (PowerSeries.stirlingSecondPow R k) •
        PowerSeries.coeff n (u ^ d)).support ⊆ (Finset.range (n + 1) : Set ℕ) := by
    intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnm
    have hgt : n < m := by omega
    exact hm (by simp [hpow_coeff m, Nat.signedStirlingFirst_eq_zero_of_lt hgt])
  rw [finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, PowerSeries.coeff_stirlingSecondPow, hpow_coeff m]
  have hfac : algebraMap ℚ R (1 / (m.factorial : ℚ)) * (m.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one]
  calc algebraMap ℚ R ((m.stirlingSecond k : ℚ) / (m.factorial : ℚ)) *
        (lam ^ m * ((m.factorial : R) *
          (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (Nat.signedStirlingFirst n m : R))))
      = (m.stirlingSecond k : R) *
          (algebraMap ℚ R (1 / (m.factorial : ℚ)) * (m.factorial : R)) *
          (lam ^ m * (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
            (Nat.signedStirlingFirst n m : R))) := by
        rw [div_eq_mul_one_div, map_mul, map_natCast]; ring
    _ = algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((Nat.signedStirlingFirst n m : R) * lam ^ m * (m.stirlingSecond k : R)) := by
        rw [hfac, mul_one]; ring

private lemma C_mul_paperDegLog_eq (lam : R) :
    PowerSeries.C lam * paperDegLog R lam =
      (PowerSeries.exp R).subst (PowerSeries.C lam * PowerSeries.log R) - 1 := by
  ext n
  have h1 := coeff_stirlingSecondPow_subst_C_mul_log lam 1 n
  rw [PowerSeries.stirlingSecondPow_one] at h1
  have hu : PowerSeries.HasSubst (PowerSeries.C lam * PowerSeries.log R) :=
    PowerSeries.HasSubst.log.mul_right
  rw [← PowerSeries.coe_substAlgHom hu, map_sub, map_one, PowerSeries.coe_substAlgHom hu,
    map_sub (PowerSeries.coeff n)] at h1
  rw [map_sub (PowerSeries.coeff n), h1, PowerSeries.coeff_C_mul, paperDegLog_def,
    coeff_carlitzStirlingFirstPow, carlitzStirlingFirst_def]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one, pow_succ']
    ring

/-- Power identity $(\log_\lambda(1 + X))^k = k!\, \sum_{n=0}^{\infty}
\frac{S_{1, \lambda}(n, k)}{n!} X^n$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem paperDegLog_pow_eq_factorial_smul_carlitzStirlingFirstPow (lam : R) (k : ℕ) :
    (paperDegLog R lam) ^ k = (k.factorial : R) • carlitzStirlingFirstPow R lam k := by
  have hpoly :
      (paperDegLog ℚ[X] (Polynomial.X : ℚ[X])) ^ k =
        PowerSeries.C (k.factorial : ℚ[X]) *
          carlitzStirlingFirstPow ℚ[X] (Polynomial.X : ℚ[X]) k := by
    let u : (ℚ[X])⟦X⟧ := PowerSeries.C (Polynomial.X : ℚ[X]) * PowerSeries.log ℚ[X]
    have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.log.mul_right
    have hmul :
        PowerSeries.C ((Polynomial.X : ℚ[X]) ^ k) *
            (paperDegLog ℚ[X] (Polynomial.X : ℚ[X])) ^ k =
          PowerSeries.C ((Polynomial.X : ℚ[X]) ^ k) *
            (PowerSeries.C (k.factorial : ℚ[X]) *
              carlitzStirlingFirstPow ℚ[X] (Polynomial.X : ℚ[X]) k) := by
      calc PowerSeries.C ((Polynomial.X : ℚ[X]) ^ k) *
              (paperDegLog ℚ[X] (Polynomial.X : ℚ[X])) ^ k
          = (PowerSeries.C (Polynomial.X : ℚ[X]) *
              paperDegLog ℚ[X] (Polynomial.X : ℚ[X])) ^ k := by
            rw [mul_pow, ← map_pow]
        _ = ((PowerSeries.exp ℚ[X] - 1) ^ k).subst u := by
            rw [C_mul_paperDegLog_eq, ← PowerSeries.coe_substAlgHom hu, map_pow, map_sub,
              map_one, PowerSeries.coe_substAlgHom hu]
        _ = (PowerSeries.C (k.factorial : ℚ[X]) * PowerSeries.stirlingSecondPow ℚ[X] k).subst
              u := by
            rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
              PowerSeries.smul_eq_C_mul]
        _ = PowerSeries.C (k.factorial : ℚ[X]) *
              (PowerSeries.stirlingSecondPow ℚ[X] k).subst u := subst_C_mul hu _ _
        _ = PowerSeries.C ((Polynomial.X : ℚ[X]) ^ k) *
              (PowerSeries.C (k.factorial : ℚ[X]) *
                carlitzStirlingFirstPow ℚ[X] (Polynomial.X : ℚ[X]) k) := by
            refine PowerSeries.ext fun n ↦ ?_
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
              coeff_stirlingSecondPow_subst_C_mul_log, coeff_carlitzStirlingFirstPow,
              carlitzStirlingFirst_def]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rcases lt_or_ge m k with hlt | hle
            · simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
            · have hpow : (Polynomial.X : ℚ[X]) ^ m =
                  (Polynomial.X : ℚ[X]) ^ k * (Polynomial.X : ℚ[X]) ^ (m - k) := by
                rw [← pow_add, Nat.add_sub_of_le hle]
              rw [hpow]; ring
    refine PowerSeries.ext fun n ↦ ?_
    have hcoeff := congrArg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hcoeff
    exact mul_left_cancel₀ (pow_ne_zero k Polynomial.X_ne_zero) hcoeff
  let f : ℚ[X] →+* R := (Polynomial.aeval lam).toRingHom
  have hmap := congrArg (PowerSeries.map f) hpoly
  have hfx : f (Polynomial.X : ℚ[X]) = lam := Polynomial.aeval_X lam
  rw [map_pow, map_paperDegLog, map_mul, PowerSeries.map_C, map_natCast,
    map_carlitzStirlingFirstPow, hfx, ← PowerSeries.smul_eq_C_mul] at hmap
  exact hmap

private lemma rescale_log_subst (lam : R) {p : R⟦X⟧} (hp : PowerSeries.HasSubst p) :
    (PowerSeries.rescale lam (PowerSeries.log R)).subst p =
      (PowerSeries.log R).subst (PowerSeries.C lam * p) := by
  have hcx : PowerSeries.HasSubst (PowerSeries.C lam * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul,
    PowerSeries.subst_comp_subst_apply hcx hp (PowerSeries.log R), subst_C_mul hp,
    PowerSeries.subst_X hp]

private lemma C_mul_subst_degLog_paperDegLog (lam : R) :
    PowerSeries.C lam * (PowerSeries.degLog lam).subst (paperDegLog R lam) =
      PowerSeries.C lam * PowerSeries.log R := by
  have hp : PowerSeries.HasSubst (paperDegLog R lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_paperDegLog lam)
  have hlog : PowerSeries.HasSubst (PowerSeries.C lam * PowerSeries.log R) :=
    PowerSeries.HasSubst.log.mul_right
  have hsub1 : (PowerSeries.exp R - 1).subst (PowerSeries.C lam * PowerSeries.log R) =
      (PowerSeries.exp R).subst (PowerSeries.C lam * PowerSeries.log R) - 1 := by
    rw [← PowerSeries.coe_substAlgHom (R := R) hlog, map_sub, map_one,
      PowerSeries.coe_substAlgHom (R := R) hlog]
  rw [← subst_C_mul hp, PowerSeries.C_mul_degLog, rescale_log_subst lam hp,
    C_mul_paperDegLog_eq, ← hsub1,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hlog
      (PowerSeries.log R),
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hlog]

/-- Compositional identity $L_\lambda(\log_\lambda(1 + X)) = \log(1 + X)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem subst_degLog_paperDegLog (lam : R) :
    (PowerSeries.degLog lam).subst (paperDegLog R lam) = PowerSeries.log R := by
  have hpoly :
      (PowerSeries.degLog (Polynomial.X : ℚ[X])).subst
          (paperDegLog ℚ[X] (Polynomial.X : ℚ[X])) =
        PowerSeries.log ℚ[X] := by
    refine PowerSeries.ext fun n ↦ ?_
    have hcoeff := congrArg (PowerSeries.coeff n)
      (C_mul_subst_degLog_paperDegLog (Polynomial.X : ℚ[X]))
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hcoeff
    exact mul_left_cancel₀ Polynomial.X_ne_zero hcoeff
  let f : ℚ[X] →+* R := (Polynomial.aeval lam).toRingHom
  have hp : PowerSeries.HasSubst (paperDegLog ℚ[X] (Polynomial.X : ℚ[X])) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_paperDegLog _)
  have hmap := congrArg (PowerSeries.map f) hpoly
  have hms : PowerSeries.map f
      ((PowerSeries.degLog (Polynomial.X : ℚ[X])).subst
        (paperDegLog ℚ[X] (Polynomial.X : ℚ[X]))) =
      (PowerSeries.map f (PowerSeries.degLog (Polynomial.X : ℚ[X]))).subst
        (PowerSeries.map f (paperDegLog ℚ[X] (Polynomial.X : ℚ[X]))) :=
    PowerSeries.map_subst hp _
  have hfx : f (Polynomial.X : ℚ[X]) = lam := Polynomial.aeval_X lam
  rw [hms, PowerSeries.map_degLog, map_paperDegLog, PowerSeries.map_log, hfx] at hmap
  exact hmap

/-- Right compositional inversion $e_\lambda(\log_\lambda(1 + X)) - 1 = X$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem subst_degExp_one_sub_one_paperDegLog (lam : R) :
    (PowerSeries.degExp lam 1 - 1).subst (paperDegLog R lam) = PowerSeries.X := by
  have hp : PowerSeries.HasSubst (paperDegLog R lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_paperDegLog lam)
  rw [PowerSeries.subst_sub hp, ← PowerSeries.coe_substAlgHom hp, map_one,
    PowerSeries.coe_substAlgHom hp, degExp_eq_exp_subst_degLog, map_one, one_mul,
    PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' (PowerSeries.constantCoeff_degLog lam)) hp,
    subst_degLog_paperDegLog, PowerSeries.subst_exp_log, add_sub_cancel_left]

/-- Left compositional inversion $\log_\lambda(e_\lambda(X)) = X$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem subst_paperDegLog_degExp_one_sub_one (lam : R) :
    (paperDegLog R lam).subst (PowerSeries.degExp lam 1 - 1) = PowerSeries.X := by
  have hP0 : PowerSeries.constantCoeff (PowerSeries.degExp lam 1 - 1) = 0 := by
    simp [PowerSeries.constantCoeff_degExp]
  have hP1 : IsUnit (PowerSeries.coeff 1 (PowerSeries.degExp lam 1 - 1)) := by
    simp [PowerSeries.coeff_degExp, PowerSeries.coeff_one]
  have hQ : PowerSeries.HasSubst (paperDegLog R lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_paperDegLog lam)
  exact PowerSeries.subst_eq_X_of_subst_eq_X (PowerSeries.degExp lam 1 - 1) hP0 hP1 hQ
    (subst_degExp_one_sub_one_paperDegLog lam)

end DegStirlingSeries

/-! ### Part B: Lah number exponential generating function -/

section LahSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{L(n, k)}{n!} X^n \in R\llbracket X \rrbracket$ of the unsigned Lah
numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
def lahPow (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Unfolding identity for `lahPow`. -/
theorem lahPow_def (k : ℕ) :
    lahPow R k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ)) :=
  rfl

@[simp, grind =] theorem coeff_lahPow (k n : ℕ) :
    PowerSeries.coeff n (lahPow R k) =
      algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ)) :=
  PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_lahPow (k : ℕ) :
    PowerSeries.constantCoeff (lahPow R k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lahPow]
  cases k <;> simp

@[simp] theorem map_lahPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    PowerSeries.map f (lahPow R k) = lahPow S k := by
  ext n; simp [RingHom.map_rat_algebraMap]

@[simp] theorem lahPow_zero : lahPow R 0 = 1 := by
  ext n; cases n <;> simp

/-- Exponential generating identity
$\left(\frac{X}{1 - X}\right)^k = k!\, \sum_{n=0}^{\infty} \frac{L(n, k)}{n!} X^n$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem X_mul_invOneSubPow_pow_eq_factorial_smul_lahPow (k : ℕ) :
    (PowerSeries.X * (PowerSeries.invOneSubPow R 1).val) ^ k =
      (k.factorial : R) • lahPow R k := by
  cases k with
  | zero => simp
  | succ k =>
    have hpow :
        (PowerSeries.invOneSubPow R 1).val ^ (k + 1) =
          (PowerSeries.invOneSubPow R (k + 1)).val := by
      rw [← Units.val_pow_eq_pow_val]
      congr 1
      have hpow_u : ∀ m : ℕ, PowerSeries.invOneSubPow R 1 ^ m = PowerSeries.invOneSubPow R m := by
        intro m
        induction m with
        | zero => simp [PowerSeries.invOneSubPow_zero]
        | succ m ih => rw [pow_succ, ih, ← PowerSeries.invOneSubPow_add]
      exact hpow_u (k + 1)
    rw [mul_pow, hpow, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    ext n
    rw [PowerSeries.coeff_smul, coeff_lahPow, smul_eq_mul, ← map_natCast (algebraMap ℚ R),
      ← map_mul]
    rcases lt_or_ge n (k + 1) with hlt | hle
    · rw [PowerSeries.coeff_X_pow_mul' _ _ _, ite_eq_right (not_le.mpr hlt),
        Nat.lahNumber_eq_zero_of_lt hlt]
      simp
    · rw [PowerSeries.coeff_X_pow_mul' _ _ _, ite_eq_left hle, PowerSeries.coeff_mk]
      have hfac := Nat.factorial_mul_lahNumber (by omega : 1 ≤ n) (by omega : 1 ≤ k + 1)
      have hfacq :
          ((k + 1).factorial : ℚ) * (Nat.lahNumber n (k + 1) : ℚ) =
            (n.factorial : ℚ) * ((n - 1).choose k : ℚ) := by
        exact_mod_cast hfac
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hdiv :
          ((k + 1).factorial : ℚ) * ((Nat.lahNumber n (k + 1) : ℚ) / (n.factorial : ℚ)) =
            ((n - 1).choose k : ℚ) := by
        field_simp [hn0]; exact hfacq
      rw [hdiv, map_natCast, show k + (n - (k + 1)) = n - 1 by omega]

end LahSeries

/-! ### Part C: Degenerate polyexponential series, real function, and poly-Bell polynomials -/

section DegPolyExpFormal

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal degenerate polyexponential power series
$\mathrm{Ei}_{k, \lambda}(X) = \sum_{n=1}^{\infty} \frac{(1)_{n, \lambda}}{(n - 1)!\, n^k} X^n
\in R\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra $R$. -/
def degPolyExpSeries (k : ℤ) (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else algebraMap ℚ R (1 / (((n - 1).factorial : ℚ) * (n : ℚ) ^ k)) *
      degenerateDescFactorial lam 1 n

variable {R}

/-- Unfolding identity for `degPolyExpSeries`. -/
theorem degPolyExpSeries_def (k : ℤ) (lam : R) :
    degPolyExpSeries R k lam =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else algebraMap ℚ R (1 / (((n - 1).factorial : ℚ) * (n : ℚ) ^ k)) *
          degenerateDescFactorial lam 1 n :=
  rfl

@[simp, grind =] theorem coeff_degPolyExpSeries (k : ℤ) (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degPolyExpSeries R k lam) =
      if n = 0 then 0
      else algebraMap ℚ R (1 / (((n - 1).factorial : ℚ) * (n : ℚ) ^ k)) *
        degenerateDescFactorial lam 1 n :=
  PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_degPolyExpSeries (k : ℤ) (lam : R) :
    PowerSeries.constantCoeff (degPolyExpSeries R k lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degPolyExpSeries]
  simp

@[simp] theorem map_degPolyExpSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (k : ℤ) (lam : R) :
    PowerSeries.map f (degPolyExpSeries R k lam) = degPolyExpSeries S k (f lam) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [RingHom.map_rat_algebraMap, RingHom.map_degenerateDescFactorial]

/-- Specialization $\mathrm{Ei}_{1, \lambda}(X) = e_\lambda(X) - 1$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
@[simp] theorem degPolyExpSeries_one (lam : R) :
    degPolyExpSeries R 1 lam = PowerSeries.degExp lam 1 - 1 := by
  ext n
  cases n with
  | zero => simp [PowerSeries.constantCoeff_degExp]
  | succ n =>
    simp only [coeff_degPolyExpSeries, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, zpow_one, map_sub, PowerSeries.coeff_degExp, PowerSeries.coeff_one,
      sub_zero, Algebra.smul_def, one_div]
    congr 1; congr 1
    rw [Nat.factorial_succ]
    push_cast; ring

/-- Euler operator differential identity
$X \frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Ei}_{k, \lambda}(X) = \mathrm{Ei}_{k - 1, \lambda}(X)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem X_mul_derivative_degPolyExpSeries (k : ℤ) (lam : R) :
    (PowerSeries.X : R⟦X⟧) * d⁄dX (degPolyExpSeries R k lam) =
      degPolyExpSeries R (k - 1) lam := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_degPolyExpSeries,
      coeff_degPolyExpSeries]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
    rw [mul_right_comm _ (degenerateDescFactorial lam 1 (n + 1)), hcast, ← map_mul]
    congr 2
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    rw [zpow_sub₀ hn1, zpow_one]
    field_simp

/-- The degenerate poly-Bell polynomial $\mathrm{Bel}_{n, \lambda}^{(k)}(x)$ over a commutative
$\mathbb{Q}$-algebra $R$. -/
def degeneratePolyBellPoly (k : ℤ) (lam x : R) (n : ℕ) : R :=
  if n = 0 then 1
  else ∑ l ∈ Finset.Icc 1 n,
    algebraMap ℚ R (1 / ((l : ℚ) ^ (k - 1))) *
      degenerateDescFactorial lam 1 l * degenerateStirlingSecond lam n l * x ^ l

/-- Unfolding identity for `degeneratePolyBellPoly`. -/
theorem degeneratePolyBellPoly_def (k : ℤ) (lam x : R) (n : ℕ) :
    degeneratePolyBellPoly k lam x n =
      if n = 0 then 1
      else ∑ l ∈ Finset.Icc 1 n,
        algebraMap ℚ R (1 / ((l : ℚ) ^ (k - 1))) *
          degenerateDescFactorial lam 1 l * degenerateStirlingSecond lam n l * x ^ l :=
  rfl

@[simp, grind =] theorem degeneratePolyBellPoly_zero (k : ℤ) (lam x : R) :
    degeneratePolyBellPoly k lam x 0 = 1 := by
  simp [degeneratePolyBellPoly_def]

@[simp, grind =] theorem degeneratePolyBellPoly_one (k : ℤ) (lam x : R) :
    degeneratePolyBellPoly k lam x 1 = x := by
  simp [degeneratePolyBellPoly_def]

@[simp, grind =] theorem degeneratePolyBellPoly_zero_right (k : ℤ) (lam : R) (n : ℕ) :
    degeneratePolyBellPoly k lam 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [degeneratePolyBellPoly_def, ite_eq_right (Nat.succ_ne_zero n),
      ite_eq_right (Nat.succ_ne_zero n)]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl1 : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
    simp [zero_pow hl1]

/-- Formal exponential generating identity
$\mathrm{Ei}_{k, \lambda}\bigl(x (e_\lambda(X) - 1)\bigr) =
\sum_{n=1}^{\infty} \mathrm{Bel}_{n, \lambda}^{(k)}(x) \frac{X^n}{n!}$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem subst_degPolyExpSeries_degExp_sub_one (k : ℤ) (lam x : R) :
    (degPolyExpSeries R k lam).subst (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else algebraMap ℚ R (1 / (n.factorial : ℚ)) * degeneratePolyBellPoly k lam x n := by
  let u : R⟦X⟧ := PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)
  have hu : PowerSeries.HasSubst u :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u, PowerSeries.constantCoeff_degExp])
  ext n
  rw [PowerSeries.coeff_subst' hu, PowerSeries.coeff_mk]
  have hpow_coeff : ∀ l : ℕ, PowerSeries.coeff n (u ^ l) =
      x ^ l * ((l.factorial : R) *
        (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingSecond lam n l)) := by
    intro l
    rw [show u ^ l = PowerSeries.C (x ^ l) *
        (PowerSeries.C (l.factorial : R) * PowerSeries.degStirlingSecondPow R lam l) by
      simp [u, mul_pow, ← map_pow, PowerSeries.degExp_one_sub_one_pow, PowerSeries.smul_eq_C_mul]]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_degStirlingSecondPow]
  cases n with
  | zero =>
    rw [ite_eq_left rfl]
    refine finsum_eq_zero_of_forall_eq_zero fun l ↦ ?_
    cases l with
    | zero => simp
    | succ l => simp [hpow_coeff (l + 1)]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), degeneratePolyBellPoly_def,
      ite_eq_right (Nat.succ_ne_zero n), Finset.mul_sum]
    have hfin : (fun l : ℕ ↦ PowerSeries.coeff l (degPolyExpSeries R k lam) •
          PowerSeries.coeff (n + 1) (u ^ l)).support ⊆ (Finset.Icc 1 (n + 1) : Set ℕ) := by
      intro l hl
      rw [Function.mem_support] at hl
      rw [Finset.mem_coe, Finset.mem_Icc]
      rcases eq_or_ne l 0 with rfl | hl0
      · exact False.elim (hl (by simp))
      · refine ⟨Nat.one_le_iff_ne_zero.mpr hl0, ?_⟩
        by_contra hln
        have hgt : n + 1 < l := by omega
        exact hl (by simp [hpow_coeff l, degenerateStirlingSecond_eq_zero_of_lt lam hgt])
    rw [finsum_eq_sum_of_support_subset _ hfin]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hl0 : l ≠ 0 := by omega
    rw [smul_eq_mul, coeff_degPolyExpSeries, ite_eq_right hl0, hpow_coeff l]
    have hlq : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl0
    have hfacq :
        (1 / (((l - 1).factorial : ℚ) * (l : ℚ) ^ k)) * (l.factorial : ℚ) =
          1 / ((l : ℚ) ^ (k - 1)) := by
      have hfac_nat : l.factorial = l * (l - 1).factorial := by
        cases l with
        | zero => contradiction
        | succ l => simp [Nat.factorial_succ]
      rw [hfac_nat, Nat.cast_mul, zpow_sub₀ hlq, zpow_one]
      have hpred : ((l - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hlq, hpred]
    have hfacR :
        algebraMap ℚ R (1 / (((l - 1).factorial : ℚ) * (l : ℚ) ^ k)) * (l.factorial : R) =
          algebraMap ℚ R (1 / ((l : ℚ) ^ (k - 1))) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, hfacq]
    calc (algebraMap ℚ R (1 / (((l - 1).factorial : ℚ) * (l : ℚ) ^ k)) *
            degenerateDescFactorial lam 1 l) *
          (x ^ l * ((l.factorial : R) *
            (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
              degenerateStirlingSecond lam (n + 1) l)))
        = algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
            ((algebraMap ℚ R (1 / (((l - 1).factorial : ℚ) * (l : ℚ) ^ k)) *
                (l.factorial : R)) *
              degenerateDescFactorial lam 1 l * degenerateStirlingSecond lam (n + 1) l *
              x ^ l) := by ring
      _ = algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
            (algebraMap ℚ R (1 / ((l : ℚ) ^ (k - 1))) *
              degenerateDescFactorial lam 1 l * degenerateStirlingSecond lam (n + 1) l *
              x ^ l) := by rw [hfacR]

end DegPolyExpFormal

section DegPolyExpReal

/-- The real-analytic degenerate polyexponential function
$\mathrm{Ei}_{k, \lambda}(x) = \sum_{n=1}^{\infty} \frac{(1)_{n, \lambda}}{(n - 1)!\, n^k} x^n$
for $k \in \mathbb{Z}$ and $\lambda, x \in \mathbb{R}$. -/
noncomputable def degPolyExp (k : ℤ) (lam x : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else
    degenerateDescFactorial lam 1 n / (((n - 1).factorial : ℝ) * (n : ℝ) ^ k) * x ^ n

/-- Unfolding identity for `degPolyExp`. -/
theorem degPolyExp_def (k : ℤ) (lam x : ℝ) :
    degPolyExp k lam x =
      ∑' n : ℕ, if n = 0 then 0 else
        degenerateDescFactorial lam 1 n / (((n - 1).factorial : ℝ) * (n : ℝ) ^ k) * x ^ n :=
  rfl

@[simp, grind =] theorem degPolyExp_zero_right (k : ℤ) (lam : ℝ) :
    degPolyExp k lam 0 = 0 := by
  have h0 : ∀ n : ℕ, (if n = 0 then (0 : ℝ) else
      degenerateDescFactorial lam 1 n / (((n - 1).factorial : ℝ) * (n : ℝ) ^ k) *
        (0 : ℝ) ^ n) = 0 :=
    fun n ↦ by cases n <;> simp
  rw [degPolyExp_def]
  simp_rw [h0]
  exact tsum_zero

private lemma summable_norm_degPolyExp {k : ℤ} {lam x : ℝ} (hx : |lam * x| < 1) :
    Summable fun n : ℕ ↦
      ‖if n = 0 then (0 : ℝ) else
        degenerateDescFactorial lam 1 n / (((n - 1).factorial : ℝ) * (n : ℝ) ^ k) * x ^ n‖ := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else
    degenerateDescFactorial lam 1 n / (((n - 1).factorial : ℝ) * (n : ℝ) ^ k) * x ^ n
  let r : ℝ := (|lam * x| + 1) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith
  let factor : ℕ → ℝ := fun n ↦ (1 / (n : ℝ) - lam) * x * ((n : ℝ) / (n + 1 : ℝ)) ^ k
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖factor n‖) Filter.atTop (𝓝 |lam * x|) := by
    have h1 :
        Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) - lam) * x) Filter.atTop (𝓝 (-lam * x)) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 1
      simpa using ((hinv.sub tendsto_const_nhds).mul_const x)
    have h2 :
        Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n + 1 : ℝ)) ^ k) Filter.atTop (𝓝 (1 : ℝ)) := by
      have hratio : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1 : ℝ)) Filter.atTop (𝓝 1) := by
        have hrew : ∀ᶠ n : ℕ in Filter.atTop,
            (n : ℝ) / (n + 1 : ℝ) = 1 / (1 + 1 / (n : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn0]
        refine Filter.Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
        have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat 1
        have hsum : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) Filter.atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div hsum one_ne_zero
      simpa using (hratio.zpow₀ k (Or.inl one_ne_zero))
    have hmul := (h1.mul h2).norm
    simpa [factor, Real.norm_eq_abs, neg_mul] using hmul
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖factor n‖ ≤ r :=
    htend.eventually_le_const (by dsimp [r]; linarith)
  refine summable_of_ratio_norm_eventually_le hr1 ?_
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hfn hn1
  have hn0 : n ≠ 0 := by omega
  have hnr : (n : ℝ) ≠ 0 := by positivity
  have hn1r : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac_n : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => contradiction
    | succ m => simp [Nat.factorial_succ]
  have hpred : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha_step : a (n + 1) = a n * factor n := by
    dsimp [a, factor]
    rw [ite_eq_right hn0, hfac_n, degenerateDescFactorial_succ, pow_succ]
    push_cast
    rw [div_zpow]
    have hpow0 : (n : ℝ) ^ k ≠ 0 := zpow_ne_zero k hnr
    have hpow1 : ((n : ℝ) + 1) ^ k ≠ 0 := zpow_ne_zero k hn1r
    field_simp [hnr, hn1r, hpred, hpow0, hpow1]
  change ‖‖a (n + 1)‖‖ ≤ r * ‖‖a n‖‖
  rw [norm_norm, norm_norm, ha_step, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hfn (norm_nonneg _)

/-- Summability of the degenerate polyexponential series for $|\lambda x| < 1$. -/
theorem summable_degPolyExp {k : ℤ} {lam x : ℝ} (hx : |lam * x| < 1) :
    Summable fun n : ℕ ↦ if n = 0 then 0 else
      degenerateDescFactorial lam 1 n / (((n - 1).factorial : ℝ) * (n : ℝ) ^ k) * x ^ n :=
  (summable_norm_degPolyExp hx).of_norm

/-- `HasSum` expansion of `degPolyExp` for $|\lambda x| < 1$. -/
theorem hasSum_degPolyExp {k : ℤ} {lam x : ℝ} (hx : |lam * x| < 1) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else
        degenerateDescFactorial lam 1 n / (((n - 1).factorial : ℝ) * (n : ℝ) ^ k) * x ^ n)
      (degPolyExp k lam x) :=
  (summable_degPolyExp hx).hasSum

/-- Evaluation $\mathrm{Ei}_{1, \lambda}(x) = e_\lambda(x) - 1$ for $|\lambda x| < 1$. -/
theorem degPolyExp_one_eq {lam x : ℝ} (hx : |lam * x| < 1) :
    degPolyExp 1 lam x = Real.degenerateExp lam 1 x - 1 := by
  have h1 : HasSum (fun n : ℕ ↦ degenerateDescFactorial lam 1 n * (x ^ n / (n.factorial : ℝ)) -
      (if n = 0 then (1 : ℝ) else 0)) (Real.degenerateExp lam 1 x - 1) :=
    (Real.hasSum_degenerateExp hx).sub (hasSum_ite_eq 0 (1 : ℝ))
  have h2 : (fun n : ℕ ↦ degenerateDescFactorial lam 1 n * (x ^ n / (n.factorial : ℝ)) -
      (if n = 0 then (1 : ℝ) else 0)) =
      fun n : ℕ ↦ if n = 0 then 0 else
        degenerateDescFactorial lam 1 n / (((n - 1).factorial : ℝ) * (n : ℝ) ^ (1 : ℤ)) *
          x ^ n := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero,
        Nat.add_sub_cancel, zpow_one, Nat.factorial_succ]
      push_cast; ring
  rw [h2] at h1
  exact (hasSum_degPolyExp hx).unique h1

/-- Power-series expansion of `degPolyExp k lam` on its disk of convergence around $0$. -/
theorem hasFPowerSeriesOnBall_degPolyExp (k : ℤ) (lam : ℝ) :
    HasFPowerSeriesOnBall (degPolyExp k lam)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        if n = 0 then 0 else
          degenerateDescFactorial lam 1 n / (((n - 1).factorial : ℝ) * (n : ℝ) ^ k))
      0 (if lam = 0 then ⊤ else ENNReal.ofReal |lam|⁻¹) := by
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 0 else
    degenerateDescFactorial lam 1 n / (((n - 1).factorial : ℝ) * (n : ℝ) ^ k)
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  let rad : ENNReal := if lam = 0 then ⊤ else ENNReal.ofReal |lam|⁻¹
  have hrad_lt : ∀ {y : ℝ}, ‖y‖ₑ < rad → |lam * y| < 1 := by
    intro y hy
    by_cases hlam : lam = 0
    · simp [hlam]
    · simp only [rad, ite_eq_right hlam] at hy
      have hy' : |y| < |lam|⁻¹ := by
        rw [Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr (abs_pos.mpr hlam))] at hy
        exact hy
      rw [abs_mul]
      calc |lam| * |y| < |lam| * |lam|⁻¹ := mul_lt_mul_of_pos_left hy' (abs_pos.mpr hlam)
        _ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr hlam)
  refine ⟨?_, ?_, ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    refine p.le_radius_of_summable_norm ?_
    have hr' : |lam * (r : ℝ)| < 1 := hrad_lt (by simpa using hr)
    refine (summable_norm_degPolyExp (k := k) hr').congr fun n ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    cases n with
    | zero => simp [c]
    | succ n => simp [c]
  · by_cases hlam : lam = 0
    · simp [hlam]
    · simp [hlam, abs_pos.mpr hlam]
  · intro y hy
    rw [Metric.mem_eball, edist_zero_right] at hy
    rw [zero_add]
    exact (hasSum_degPolyExp (hrad_lt hy)).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      cases n <;> simp

/-- Real analyticity of `degPolyExp k lam` at $0$. -/
theorem analyticAt_degPolyExp_zero (k : ℤ) (lam : ℝ) :
    AnalyticAt ℝ (degPolyExp k lam) 0 :=
  ⟨_, _, hasFPowerSeriesOnBall_degPolyExp k lam⟩

/-- The Taylor series of `degPolyExp k lam` at $0$ agrees with `degPolyExpSeries ℝ k lam`. -/
theorem taylorSeries_degPolyExp_zero (k : ℤ) (lam : ℝ) :
    TauCeti.taylorSeries (degPolyExp k lam) 0 = degPolyExpSeries ℝ k lam := by
  have hfps : HasFPowerSeriesAt (degPolyExp k lam) _ 0 :=
    ⟨_, hasFPowerSeriesOnBall_degPolyExp k lam⟩
  ext n
  rw [hfps.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, coeff_degPolyExpSeries]
  cases n with
  | zero => simp
  | succ n => simp [eq_ratCast]; ring

end DegPolyExpReal

end Papers.arxiv_2503_06616
