module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Kyselov, "Error Analysis of
   Truncation Legendre Method for Solving Numerical Differentiation", arXiv:2506.11529,
   https://arxiv.org/abs/2506.11529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11529.Defs

import PaperLib.Analysis.Approximation.LegendreProjection

/-!
# Derivative Expansions and Bounds for Orthonormal Legendre Polynomials

Formalizes the first-derivative and iterated-derivative expansion formulas for the
$L^2([-1, 1])$-orthonormal Legendre polynomials $\varphi_k$, the combinatorial weights $B_k^r$,
and pointwise uniform and $L^2([-1, 1])$ bounds for $\varphi_k^{(r)}$.

## Main declarations

* `Papers.arxiv_2506_11529.firstDerivLegendreCoeff`: expansion coefficients of $\varphi_k'$
  in the orthonormal Legendre basis (`\ref{dif_ort}`).
* `Papers.arxiv_2506_11529.derivative_orthonormalLegendre`: first-derivative formula
  $\varphi_k'(t) = 2\sqrt{k + 1/2} \sum_{l < k,\, k+l\text{ odd}} \sqrt{l + 1/2}\,\varphi_l(t)$.
* `Papers.arxiv_2506_11529.iteratedLegendreCoeff`,
  `Papers.arxiv_2506_11529.iteratedLegendreWeight`: iterated derivative expansion coefficients
  and combinatorial weights $B_k^r$ (`\ref{first_dif}`, `\ref{second_dif}`, `\ref{Br}`).
* `Papers.arxiv_2506_11529.iterate_derivative_orthonormalLegendre`,
  `Papers.arxiv_2506_11529.iteratedLegendreWeight_le_pow`,
  `Papers.arxiv_2506_11529.abs_iterate_derivative_orthonormalLegendre_eval_le`,
  `Papers.arxiv_2506_11529.integral_sq_sum_iterate_derivative_orthonormalLegendre`,
  `Papers.arxiv_2506_11529.l2_norm_sq_iterate_derivative_orthonormalLegendre`:
  iterated derivative identity, weight upper bound $B_k^r \le k^{2r-2}$, pointwise bound, and
  $L^2([-1, 1])$ norm identity and bound.

## Source correspondence

* `Legandre_Kyselov_fin.tex`: Section 2 (lines 197–260, equations
  `\label{dif_ort}` and `\label{first_dif}`) and Section 3 (lines 374–412, equation `\label{Br}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Polynomial Real

namespace Papers.arxiv_2506_11529

/-! ### First-Derivative Legendre Expansion (`\ref{dif_ort}`) -/

/-- Expansion coefficient of $\varphi_k'$ along $\varphi_l$ in `(\ref{dif_ort})`:
$2\sqrt{k + 1/2}\sqrt{l + 1/2}$ when $l < k$ and $k + l$ is odd, and $0$ otherwise. -/
@[expose] def firstDerivLegendreCoeff (k l : ℕ) : ℝ :=
  if l < k ∧ (k + l) % 2 = 1 then
    2 * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2)
  else 0

/-- Definitional unfolding of `firstDerivLegendreCoeff`. -/
lemma firstDerivLegendreCoeff_def (k l : ℕ) :
    firstDerivLegendreCoeff k l =
      if l < k ∧ (k + l) % 2 = 1 then
        2 * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2)
      else 0 := rfl

/-- Nonnegativity of `firstDerivLegendreCoeff`. -/
theorem firstDerivLegendreCoeff_nonneg (k l : ℕ) : 0 ≤ firstDerivLegendreCoeff k l := by
  rw [firstDerivLegendreCoeff_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Vanishing of `firstDerivLegendreCoeff k l` when `k ≤ l`. -/
theorem firstDerivLegendreCoeff_eq_zero_of_ge {k l : ℕ} (h : k ≤ l) :
    firstDerivLegendreCoeff k l = 0 := by
  rw [firstDerivLegendreCoeff_def]
  exact ite_eq_right_iff.mpr fun hcond ↦ absurd hcond.1 (not_lt.mpr h)

/-- Vanishing of `firstDerivLegendreCoeff k l` when `k + l` is not odd. -/
theorem firstDerivLegendreCoeff_eq_zero_of_even {k l : ℕ} (h : (k + l) % 2 ≠ 1) :
    firstDerivLegendreCoeff k l = 0 := by
  rw [firstDerivLegendreCoeff_def]
  exact ite_eq_right_iff.mpr fun hcond ↦ absurd hcond.2 h

private lemma derivative_legendre_eq_sum (k : ℕ) :
    Polynomial.derivative (Polynomial.legendre k) =
      ∑ l ∈ Finset.range k,
        if (k + l) % 2 = 1 then
          Polynomial.C (2 * (l : ℝ) + 1) * Polynomial.legendre l
        else 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · simp
    · simp
    · have hderiv : Polynomial.derivative (Polynomial.legendre (n + 2)) =
          Polynomial.derivative (Polynomial.legendre n) +
            Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.legendre (n + 1) :=
        sub_eq_iff_eq_add'.mp (Polynomial.derivative_legendre_succ_two_sub n)
      rw [hderiv, ih n (by omega), Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [show (n + 2 + n) % 2 ≠ 1 by omega, ↓reduceIte, add_zero,
        show (n + 2 + (n + 1)) % 2 = 1 by omega, Nat.cast_add, Nat.cast_one]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ ↦ ?_) (by congr 2; ring)
      simp [show (n + 2 + l) % 2 = (n + l) % 2 by omega]

/-- First-derivative expansion of the $k$-th orthonormal Legendre polynomial (`\ref{dif_ort}`):
$\varphi_k'(t) = 2\sqrt{k + 1/2} \sum_{l < k,\, k+l\text{ odd}} \sqrt{l + 1/2}\,\varphi_l(t)$. -/
theorem derivative_orthonormalLegendre (k : ℕ) :
    Polynomial.derivative (orthonormalLegendre k) =
      ∑ l ∈ Finset.range k,
        Polynomial.C (firstDerivLegendreCoeff k l) * orthonormalLegendre l := by
  rw [orthonormalLegendre_def, Polynomial.derivative_C_mul, derivative_legendre_eq_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l < k := Finset.mem_range.mp hl
  rw [firstDerivLegendreCoeff_def, orthonormalLegendre_def]
  by_cases hpar : (k + l) % 2 = 1
  · have hcond : l < k ∧ (k + l) % 2 = 1 := ⟨hlk, hpar⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar h,
      ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1 / 2)
    rw [← mul_assoc, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    calc Real.sqrt ((k : ℝ) + 1 / 2) * (2 * (l : ℝ) + 1)
        = 2 * Real.sqrt ((k : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) := by ring
      _ = 2 * Real.sqrt ((k : ℝ) + 1 / 2) *
            (Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2)) := by rw [hsq]
      _ = 2 * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
            Real.sqrt ((l : ℝ) + 1 / 2) := by ring
  · simp [hlk, hpar]

/-! ### Iterated Derivative Coefficients and Weights (`\ref{first_dif}`, `\ref{Br}`) -/

/-- Recursive expansion coefficient of $\varphi_k^{(r)}$ along $\varphi_l$. -/
@[expose] def iteratedLegendreCoeff : ℕ → ℕ → ℕ → ℝ
  | 0, k, l => if l = k then 1 else 0
  | r + 1, k, l =>
    ∑ m ∈ Finset.range (k + 1), iteratedLegendreCoeff r k m * firstDerivLegendreCoeff m l

/-- Base case $r = 0$ of `iteratedLegendreCoeff`. -/
lemma iteratedLegendreCoeff_zero (k l : ℕ) :
    iteratedLegendreCoeff 0 k l = if l = k then 1 else 0 := rfl

/-- Recursive step $r + 1$ of `iteratedLegendreCoeff`. -/
lemma iteratedLegendreCoeff_succ (r k l : ℕ) :
    iteratedLegendreCoeff (r + 1) k l =
      ∑ m ∈ Finset.range (k + 1),
        iteratedLegendreCoeff r k m * firstDerivLegendreCoeff m l := rfl

/-- Combinatorial weight $B_k^r$ (`\ref{Br}`) for $r \ge 1$ (and $0$ at $r = 0$). -/
@[expose] def iteratedLegendreWeight : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, k, l => if l < k ∧ (k + l) % 2 = 1 then 1 else 0
  | r + 2, k, l =>
    ∑ m ∈ Finset.range (k + 1),
      iteratedLegendreWeight (r + 1) k m *
        (if l < m ∧ (m + l) % 2 = 1 then (m : ℝ) + 1 / 2 else 0)

/-- Base case $r = 0$ of `iteratedLegendreWeight`. -/
lemma iteratedLegendreWeight_zero (k l : ℕ) : iteratedLegendreWeight 0 k l = 0 := rfl

/-- Base case $r = 1$ of `iteratedLegendreWeight`. -/
lemma iteratedLegendreWeight_one (k l : ℕ) :
    iteratedLegendreWeight 1 k l = if l < k ∧ (k + l) % 2 = 1 then 1 else 0 := rfl

/-- Recursive step $r + 2$ of `iteratedLegendreWeight`. -/
lemma iteratedLegendreWeight_succ_succ (r k l : ℕ) :
    iteratedLegendreWeight (r + 2) k l =
      ∑ m ∈ Finset.range (k + 1),
        iteratedLegendreWeight (r + 1) k m *
          (if l < m ∧ (m + l) % 2 = 1 then (m : ℝ) + 1 / 2 else 0) := rfl

/-- Nonnegativity of `iteratedLegendreCoeff`. -/
theorem iteratedLegendreCoeff_nonneg (r k l : ℕ) : 0 ≤ iteratedLegendreCoeff r k l := by
  induction r generalizing l with
  | zero => rw [iteratedLegendreCoeff_zero]; split_ifs <;> norm_num
  | succ r ih =>
    rw [iteratedLegendreCoeff_succ]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih m) (firstDerivLegendreCoeff_nonneg m l)

/-- Vanishing of `iteratedLegendreCoeff r k l` when `k < l + r`. -/
theorem iteratedLegendreCoeff_eq_zero_of_gt {r k l : ℕ} (h : k < l + r) :
    iteratedLegendreCoeff r k l = 0 := by
  induction r generalizing l with
  | zero => rw [iteratedLegendreCoeff_zero]; exact ite_eq_right_iff.mpr fun hlk ↦ by omega
  | succ r ih =>
    rw [iteratedLegendreCoeff_succ]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hkm : k < m + r
    · rw [ih hkm, zero_mul]
    · rw [firstDerivLegendreCoeff_eq_zero_of_ge (by omega), mul_zero]

/-- Expansion of the $r$-th derivative $\varphi_k^{(r)}$ in the orthonormal Legendre basis. -/
theorem iterate_derivative_orthonormalLegendre (r k : ℕ) :
    Polynomial.derivative^[r] (orthonormalLegendre k) =
      ∑ l ∈ Finset.range (k + 1),
        Polynomial.C (iteratedLegendreCoeff r k l) * orthonormalLegendre l := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, iteratedLegendreCoeff_zero]
    rw [show ∑ l ∈ Finset.range (k + 1),
        Polynomial.C (if l = k then (1 : ℝ) else 0) * orthonormalLegendre l =
        ∑ l ∈ Finset.range (k + 1), if l = k then orthonormalLegendre k else 0 from
      Finset.sum_congr rfl fun l _ ↦ by split_ifs with hlk <;> simp [hlk],
      Finset.sum_ite_eq' (Finset.range (k + 1)) k (fun _ ↦ orthonormalLegendre k)]
    simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum Polynomial.derivative]
    have hstep :
        ∑ m ∈ Finset.range (k + 1),
          Polynomial.derivative
            (Polynomial.C (iteratedLegendreCoeff r k m) * orthonormalLegendre m) =
        ∑ m ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k + 1),
          Polynomial.C (iteratedLegendreCoeff r k m * firstDerivLegendreCoeff m l) *
            orthonormalLegendre l := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Polynomial.derivative_C_mul, derivative_orthonormalLegendre, Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono (by omega : m ≤ k + 1))
          (fun l _ hl_not ↦ by
            have hml : m ≤ l := Nat.not_lt.mp (Finset.mem_range.not.mp hl_not)
            simp [firstDerivLegendreCoeff_eq_zero_of_ge hml])]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← mul_assoc, ← Polynomial.C_mul]
    rw [hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [iteratedLegendreCoeff_succ, map_sum Polynomial.C, Finset.sum_mul]

/-- Factorization of `iteratedLegendreCoeff (r + 1) k l` into
$2^{r+1}\sqrt{k + 1/2}\sqrt{l + 1/2}\, B_k^{r+1}$. -/
theorem iteratedLegendreCoeff_succ_eq_weight (r k l : ℕ) :
    iteratedLegendreCoeff (r + 1) k l =
      2 ^ (r + 1) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
        iteratedLegendreWeight (r + 1) k l := by
  induction r generalizing l with
  | zero =>
    rw [iteratedLegendreCoeff_succ, iteratedLegendreWeight_one, pow_one]
    have hsum :
        ∑ m ∈ Finset.range (k + 1),
          iteratedLegendreCoeff 0 k m * firstDerivLegendreCoeff m l =
          firstDerivLegendreCoeff k l := by
      simp only [iteratedLegendreCoeff_zero, ite_mul, one_mul, zero_mul]; simp
    rw [hsum, firstDerivLegendreCoeff_def]; split_ifs <;> ring
  | succ r ih =>
    rw [iteratedLegendreCoeff_succ, iteratedLegendreWeight_succ_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ih m, firstDerivLegendreCoeff_def]
    by_cases hcond : l < m ∧ (m + l) % 2 = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1 / 2)
      calc (2 ^ (r + 1) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
              iteratedLegendreWeight (r + 1) k m) *
            (2 * Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2))
          = 2 ^ (r + 2) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
              iteratedLegendreWeight (r + 1) k m *
              (Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2)) := by
            rw [pow_succ' (2 : ℝ) (r + 1)]; ring
        _ = (2 ^ (r + 2) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2)) *
              (iteratedLegendreWeight (r + 1) k m * ((m : ℝ) + 1 / 2)) := by
            rw [hsq]; ring
    · simp [hcond]

/-- Nonnegativity of `iteratedLegendreWeight`. -/
theorem iteratedLegendreWeight_nonneg (r k l : ℕ) : 0 ≤ iteratedLegendreWeight r k l := by
  induction r generalizing l with
  | zero => simp [iteratedLegendreWeight_zero]
  | succ r ih =>
    rcases r with _ | r
    · rw [iteratedLegendreWeight_one]; split_ifs <;> norm_num
    · rw [iteratedLegendreWeight_succ_succ]
      refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih m) ?_; split_ifs <;> positivity

private lemma iteratedLegendreWeight_eq_zero_of_ge {r k l : ℕ} (h : k ≤ l) :
    iteratedLegendreWeight r k l = 0 := by
  induction r generalizing l with
  | zero => simp [iteratedLegendreWeight_zero]
  | succ r ih =>
    rcases r with _ | r
    · rw [iteratedLegendreWeight_one]
      exact ite_eq_right_iff.mpr fun hcond ↦ absurd hcond.1 (not_lt.mpr h)
    · rw [iteratedLegendreWeight_succ_succ]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp [show ¬ (l < m ∧ (m + l) % 2 = 1) from fun hcond ↦ absurd hcond.1 (by omega)]

private lemma iteratedLegendreWeight_succ_le_pow (s k l : ℕ) :
    iteratedLegendreWeight (s + 1) k l ≤ (k : ℝ) ^ (2 * (s + 1) - 2) := by
  induction s generalizing l with
  | zero =>
    rw [iteratedLegendreWeight_one]
    simp only [Nat.zero_add, Nat.mul_one, Nat.sub_self, pow_zero]
    split_ifs <;> norm_num
  | succ s ih =>
    rw [iteratedLegendreWeight_succ_succ, Finset.sum_range_succ,
      iteratedLegendreWeight_eq_zero_of_ge le_rfl, zero_mul, add_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hterm : ∀ m ∈ Finset.range k,
        iteratedLegendreWeight (s + 1) k m *
          (if l < m ∧ (m + l) % 2 = 1 then (m : ℝ) + 1 / 2 else 0) ≤
        (k : ℝ) ^ (2 * (s + 1) - 2) * (k : ℝ) := fun m hm ↦ by
      have hmk : m < k := Finset.mem_range.mp hm
      refine mul_le_mul (ih m) ?_ (by split_ifs <;> positivity) (by positivity)
      split_ifs
      · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
        linarith
      · positivity
    calc ∑ m ∈ Finset.range k,
          iteratedLegendreWeight (s + 1) k m *
            (if l < m ∧ (m + l) % 2 = 1 then (m : ℝ) + 1 / 2 else 0)
        ≤ ∑ _ ∈ Finset.range k, (k : ℝ) ^ (2 * (s + 1) - 2) * (k : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (k : ℝ) ^ (2 * (s + 1 + 1) - 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            show 2 * (s + 1 + 1) - 2 = (2 * (s + 1) - 2) + 2 by omega, pow_add, pow_two]
          ring

/-- Upper bound $B_k^r \le k^{2r - 2}$ (`\ref{Br}` with $c^* = 1$) for $r \ge 1$. -/
theorem iteratedLegendreWeight_le_pow {r : ℕ} (hr : 1 ≤ r) (k l : ℕ) :
    iteratedLegendreWeight r k l ≤ (k : ℝ) ^ (2 * r - 2) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact iteratedLegendreWeight_succ_le_pow s k l

/-- Pointwise uniform bound $\lvert \varphi_k^{(r)}(t) \rvert \le 2^{2r + 1} k^{2r + 1/2}$
for $t \in [-1, 1]$ and $r \ge 1$. -/
theorem abs_iterate_derivative_orthonormalLegendre_eval_le {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.derivative^[r] (orthonormalLegendre k)).eval t| ≤
      2 ^ (2 * r + 1) * (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) := by
  by_cases hkr : k < r
  · rw [Polynomial.iterate_derivative_eq_zero
      (by rw [natDegree_orthonormalLegendre]; exact hkr), Polynomial.eval_zero, abs_zero]
    positivity
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ k)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [iterate_derivative_orthonormalLegendre]
  have heval :
      (∑ l ∈ Finset.range (k + 1),
        Polynomial.C (iteratedLegendreCoeff (s + 1) k l) * orthonormalLegendre l).eval t =
      ∑ l ∈ Finset.range (k + 1),
        iteratedLegendreCoeff (s + 1) k l * (orthonormalLegendre l).eval t := by
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
      map_sum (Polynomial.evalRingHom t)
        (fun l ↦ Polynomial.C (iteratedLegendreCoeff (s + 1) k l) * orthonormalLegendre l)
        (Finset.range (k + 1))
  rw [heval]
  have hsum_le :
      |∑ l ∈ Finset.range (k + 1),
        iteratedLegendreCoeff (s + 1) k l * (orthonormalLegendre l).eval t| ≤
      ∑ l ∈ Finset.range k,
        iteratedLegendreCoeff (s + 1) k l * Real.sqrt ((l : ℝ) + 1 / 2) := by
    have h1 :
        |∑ l ∈ Finset.range (k + 1),
          iteratedLegendreCoeff (s + 1) k l * (orthonormalLegendre l).eval t| ≤
        ∑ l ∈ Finset.range (k + 1),
          iteratedLegendreCoeff (s + 1) k l * Real.sqrt ((l : ℝ) + 1 / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (iteratedLegendreCoeff_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (abs_orthonormalLegendre_eval_le l ht)
        (iteratedLegendreCoeff_nonneg _ _ _)
    refine h1.trans_eq ?_
    rw [Finset.sum_range_succ, iteratedLegendreCoeff_succ_eq_weight,
      iteratedLegendreWeight_eq_zero_of_ge le_rfl]
    simp
  have hsqrt_k : Real.sqrt ((k : ℝ) + 1 / 2) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
    calc Real.sqrt ((k : ℝ) + 1 / 2) ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
  have hterm_le : ∀ l ∈ Finset.range k,
      iteratedLegendreCoeff (s + 1) k l * Real.sqrt ((l : ℝ) + 1 / 2) ≤
        2 ^ (s + 2) * (k : ℝ) ^ (2 * s + 1) * (k : ℝ) ^ (1 / 2 : ℝ) := fun l hl ↦ by
    have hl_le : (l : ℝ) + 1 / 2 ≤ (k : ℝ) := by
      have : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hl
      linarith
    have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1 / 2)
    rw [iteratedLegendreCoeff_succ_eq_weight]
    have hfactor :
        2 ^ (s + 1) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
          iteratedLegendreWeight (s + 1) k l * Real.sqrt ((l : ℝ) + 1 / 2) =
        2 ^ (s + 1) * Real.sqrt ((k : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) *
          iteratedLegendreWeight (s + 1) k l := by
      calc 2 ^ (s + 1) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
            iteratedLegendreWeight (s + 1) k l * Real.sqrt ((l : ℝ) + 1 / 2)
          = 2 ^ (s + 1) * Real.sqrt ((k : ℝ) + 1 / 2) *
              (Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2)) *
              iteratedLegendreWeight (s + 1) k l := by ring
        _ = 2 ^ (s + 1) * Real.sqrt ((k : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) *
              iteratedLegendreWeight (s + 1) k l := by rw [hsq]
    rw [hfactor]
    calc 2 ^ (s + 1) * Real.sqrt ((k : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) *
          iteratedLegendreWeight (s + 1) k l
        ≤ 2 ^ (s + 1) * (2 * (k : ℝ) ^ (1 / 2 : ℝ)) * (k : ℝ) *
            (k : ℝ) ^ (2 * (s + 1) - 2) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_k (by positivity))
              hl_le (by positivity) (by positivity))
            (iteratedLegendreWeight_le_pow (by omega) k l)
            (iteratedLegendreWeight_nonneg _ _ _) (by positivity)
      _ = 2 ^ (s + 2) * (k : ℝ) ^ (2 * s + 1) * (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show 2 * (s + 1) - 2 = 2 * s by omega, pow_succ', pow_succ]; ring
  refine hsum_le.trans ((Finset.sum_le_sum hterm_le).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpow_eq :
      (k : ℝ) * (2 ^ (s + 2) * (k : ℝ) ^ (2 * s + 1) * (k : ℝ) ^ (1 / 2 : ℝ)) =
        2 ^ (s + 2) * (k : ℝ) ^ (2 * ((s + 1 : ℕ) : ℝ) + 1 / 2) := by
    calc (k : ℝ) * (2 ^ (s + 2) * (k : ℝ) ^ (2 * s + 1) * (k : ℝ) ^ (1 / 2 : ℝ))
        = 2 ^ (s + 2) * ((k : ℝ) ^ (2 * s + 2) * (k : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [pow_succ']; ring
      _ = 2 ^ (s + 2) * ((k : ℝ) ^ ((2 * s + 2 : ℕ) : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Real.rpow_natCast]
      _ = 2 ^ (s + 2) * (k : ℝ) ^ (2 * ((s + 1 : ℕ) : ℝ) + 1 / 2) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < k)]
          congr 2; push_cast; ring
  rw [hpow_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
    (Real.rpow_nonneg (by positivity) _)

private lemma continuous_finset_sum_fun (s : Finset ℕ) (F : ℕ → ℝ → ℝ)
    (hF : ∀ k ∈ s, Continuous (F k)) : Continuous (fun t ↦ ∑ k ∈ s, F k t) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hF a (Finset.mem_cons_self a s)).add (ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk))

private lemma intervalIntegral_finset_sum_fun (s : Finset ℕ) (F : ℕ → ℝ → ℝ)
    (hF : ∀ k ∈ s, IntervalIntegrable (F k) volume (-1) 1) :
    ∫ t in (-1 : ℝ)..1, ∑ k ∈ s, F k t = ∑ k ∈ s, ∫ t in (-1 : ℝ)..1, F k t := by
  have hint_s : ∀ (u : Finset ℕ), (∀ k ∈ u, IntervalIntegrable (F k) volume (-1) 1) →
      IntervalIntegrable (fun t ↦ ∑ k ∈ u, F k t) volume (-1) 1 := by
    intro u; induction u using Finset.cons_induction with
    | empty => intro _; simp
    | cons a u ha ihu =>
      intro hu; simp only [Finset.sum_cons]
      exact (hu a (Finset.mem_cons_self a u)).add
        (ihu fun k hk ↦ hu k (Finset.mem_cons_of_mem hk))
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [intervalIntegral.integral_add (hF a (Finset.mem_cons_self a s))
      (hint_s s fun k hk ↦ hF k (Finset.mem_cons_of_mem hk)),
      ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk)]

/-- Exact $L^2([-1, 1])$ norm identity for linear combinations of $r$-th derivatives
of orthonormal Legendre polynomials. -/
theorem integral_sq_sum_iterate_derivative_orthonormalLegendre (r : ℕ) (S : Finset ℕ)
    (a : ℕ → ℝ) (N : ℕ) (hN : ∀ k ∈ S, k ≤ N) :
    ∫ t in (-1 : ℝ)..1,
      (∑ k ∈ S, a k * (Polynomial.derivative^[r] (orthonormalLegendre k)).eval t) ^ 2 =
      ∑ l ∈ Finset.range (N + 1), (∑ k ∈ S, a k * iteratedLegendreCoeff r k l) ^ 2 := by
  have hrewrite : ∀ t : ℝ,
      ∑ k ∈ S, a k * (Polynomial.derivative^[r] (orthonormalLegendre k)).eval t =
      ∑ l ∈ Finset.range (N + 1),
        (∑ k ∈ S, a k * iteratedLegendreCoeff r k l) * (orthonormalLegendre l).eval t := by
    intro t
    have hinner : ∀ k ∈ S,
        a k * (Polynomial.derivative^[r] (orthonormalLegendre k)).eval t =
        ∑ l ∈ Finset.range (N + 1),
          (a k * iteratedLegendreCoeff r k l) * (orthonormalLegendre l).eval t := fun k hk ↦ by
      rw [iterate_derivative_orthonormalLegendre,
        show (∑ l ∈ Finset.range (k + 1),
          Polynomial.C (iteratedLegendreCoeff r k l) * orthonormalLegendre l).eval t =
          ∑ l ∈ Finset.range (k + 1),
            iteratedLegendreCoeff r k l * (orthonormalLegendre l).eval t by
          simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
            map_sum (Polynomial.evalRingHom t)
              (fun l ↦ Polynomial.C (iteratedLegendreCoeff r k l) * orthonormalLegendre l)
              (Finset.range (k + 1)),
        Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hN k hk)))
          (fun l _ hl_not ↦ by
            have hkl : k < l := by have := Finset.mem_range.not.mp hl_not; omega
            simp [iteratedLegendreCoeff_eq_zero_of_gt (by omega : k < l + r)])]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul]
  simp_rw [hrewrite, sq, Finset.sum_mul_sum]
  refine (intervalIntegral_finset_sum_fun (Finset.range (N + 1)) _ fun l₁ _ ↦
    (continuous_finset_sum_fun _ _ fun l₂ _ ↦ by fun_prop).intervalIntegrable _ _).trans
    (Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_)
  refine (intervalIntegral_finset_sum_fun (Finset.range (N + 1)) _ fun l₂ _ ↦
    (by fun_prop : Continuous fun t ↦ _).intervalIntegrable _ _).trans ?_
  have hdiag : ∀ l₂ ∈ Finset.range (N + 1),
      (∫ t in (-1 : ℝ)..1,
        ((∑ k ∈ S, a k * iteratedLegendreCoeff r k l₁) * (orthonormalLegendre l₁).eval t) *
        ((∑ k ∈ S, a k * iteratedLegendreCoeff r k l₂) * (orthonormalLegendre l₂).eval t)) =
      if l₂ = l₁ then
        (∑ k ∈ S, a k * iteratedLegendreCoeff r k l₁) *
          (∑ k ∈ S, a k * iteratedLegendreCoeff r k l₁)
      else 0 := fun l₂ _ ↦ by
    rw [show (fun t : ℝ ↦
        ((∑ k ∈ S, a k * iteratedLegendreCoeff r k l₁) * (orthonormalLegendre l₁).eval t) *
        ((∑ k ∈ S, a k * iteratedLegendreCoeff r k l₂) * (orthonormalLegendre l₂).eval t)) =
        fun t ↦ ((∑ k ∈ S, a k * iteratedLegendreCoeff r k l₁) *
          (∑ k ∈ S, a k * iteratedLegendreCoeff r k l₂)) *
          ((orthonormalLegendre l₁).eval t * (orthonormalLegendre l₂).eval t) by ext t; ring,
      intervalIntegral.integral_const_mul, integral_orthonormalLegendre_mul l₁ l₂]
    by_cases h12 : l₂ = l₁
    · subst h12; simp
    · simp [h12, Ne.symm h12]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' (Finset.range (N + 1)) l₁,
    ite_eq_left_iff.mpr fun h ↦ absurd hl₁ h, Finset.sum_mul_sum]

/-- Upper bound on the $L^2([-1, 1])$ squared norm of $\varphi_k^{(r)}$ for $r \ge 1$:
$\int_{-1}^1 \bigl(\varphi_k^{(r)}(t)\bigr)^2\,dt \le 2^{2r+1} k^{4r-1}$. -/
theorem l2_norm_sq_iterate_derivative_orthonormalLegendre {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t) ^ 2 ≤
      2 ^ (2 * r + 1) * (k : ℝ) ^ (4 * r - 1) := by
  by_cases hkr : k < r
  · rw [Polynomial.iterate_derivative_eq_zero
      (by rw [natDegree_orthonormalLegendre]; exact hkr)]
    simp only [Polynomial.eval_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero]
    positivity
  have hk1 : 1 ≤ k := by omega
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hid := integral_sq_sum_iterate_derivative_orthonormalLegendre (s + 1) {k} (fun _ ↦ 1) k
    (fun m hm ↦ by simp only [Finset.mem_singleton] at hm; omega)
  simp only [Finset.sum_singleton, one_mul] at hid
  rw [hid, Finset.sum_range_succ, iteratedLegendreCoeff_succ_eq_weight,
    iteratedLegendreWeight_eq_zero_of_ge le_rfl, mul_zero, zero_pow two_ne_zero, add_zero]
  have hterm : ∀ l ∈ Finset.range k,
      (iteratedLegendreCoeff (s + 1) k l) ^ 2 ≤
        2 ^ (2 * (s + 1) + 1) * (k : ℝ) ^ (4 * s + 2) := fun l hl ↦ by
    have hlk : l < k := Finset.mem_range.mp hl
    have hk_le : (k : ℝ) + 1 / 2 ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      linarith
    have hl_le : (l : ℝ) + 1 / 2 ≤ (k : ℝ) := by
      have : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlk
      linarith
    have hw_le : iteratedLegendreWeight (s + 1) k l ≤ (k : ℝ) ^ (2 * s) := by
      simpa [show 2 * (s + 1) - 2 = 2 * s by omega] using
        iteratedLegendreWeight_le_pow (by omega : 1 ≤ s + 1) k l
    rw [iteratedLegendreCoeff_succ_eq_weight, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc ((2 : ℝ) ^ (s + 1)) ^ 2 * ((k : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) *
          (iteratedLegendreWeight (s + 1) k l) ^ 2
        ≤ (2 : ℝ) ^ (2 * (s + 1)) * (2 * (k : ℝ)) * (k : ℝ) * ((k : ℝ) ^ (2 * s)) ^ 2 := by
          have h1 : (iteratedLegendreWeight (s + 1) k l) ^ 2 ≤ ((k : ℝ) ^ (2 * s)) ^ 2 :=
            pow_le_pow_left₀ (iteratedLegendreWeight_nonneg _ _ _) hw_le 2
          rw [← pow_mul, mul_comm (s + 1) 2]
          gcongr
      _ = 2 ^ (2 * (s + 1) + 1) * (k : ℝ) ^ (4 * s + 2) := by
          rw [← pow_mul, show 2 * s * 2 = 4 * s by omega, pow_succ (2 : ℝ) (2 * (s + 1)),
            pow_succ' (k : ℝ) (4 * s + 1), pow_succ' (k : ℝ) (4 * s)]
          ring
  calc ∑ l ∈ Finset.range k, (iteratedLegendreCoeff (s + 1) k l) ^ 2
      ≤ ∑ _ ∈ Finset.range k, 2 ^ (2 * (s + 1) + 1) * (k : ℝ) ^ (4 * s + 2) :=
        Finset.sum_le_sum hterm
    _ = 2 ^ (2 * (s + 1) + 1) * (k : ℝ) ^ (4 * (s + 1) - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show 4 * (s + 1) - 1 = (4 * s + 2) + 1 by omega, pow_succ]
        ring

end Papers.arxiv_2506_11529
