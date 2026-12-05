module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09931.JointSeries

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Water Capacity of $p$-Colored `{1, 2}`-Compositions

Enumeration of `p`-colored `{1, 2}`-compositions (`ColoredBinComposition`), Fibonacci polynomial
self-convolution, coefficient extraction for `((1 - p x)^2 (1 - p x - x^2)^2)^{-1}`, and the
closed rational total-capacity formula (Theorem 9) from Section 3 of Mark Shattuck, *Further
Results for the Capacity Statistic Distribution on Compositions of 1's and 2's*
(`arXiv:2501.09931v1`), proved under standard Lean axioms.

## Main declarations

* `card_coloredBinComposition`, `sum_cap_coloredBinComposition_eq_coeff`: enumeration
  `Fintype.card (ColoredBinComposition n p) = (fibPoly ℕ n).eval p` and generating-series bridge.
* `mul_sum_fibPoly_conv`, `sum_eval_fibPoly_conv_rat`: Fibonacci polynomial self-convolution
  $(p^2 + 4) \sum_{i=0}^{n-1} F_i(p) F_{n-1-i}(p) = p n F_n(p) + 2 (n + 1) F_{n-1}(p)$ over
  commutative rings and `ℚ`.
* `coeff_invOfUnit_sq_mul_fib_den_sq`: `[x^m]` of `((1 - p x)^2 (1 - p x - x^2)^2)^{-1}`.
* `mul_coeff_partialDerivY_jointGenSeries_eval_one`, `coeff_partialDerivY_jointGenSeries_eval_one`,
  `sum_cap_coloredBinComposition`: polynomial, rational, and combinatorial total-capacity
  formulas for $p$-colored `{1, 2}`-compositions of `n`.

## Source correspondence

* Section 3, colored compositions, Theorem 9, and equations `(26)`–`(28)`
  (`main.tex`, lines 464–486; labels `totcapthgen`, `totcapthgene1`, `x^ncoeff`, `Fibpolconv`):
  `card_coloredBinComposition`, `sum_cap_coloredBinComposition_eq_coeff`,
  `mul_sum_fibPoly_conv`, `sum_eval_fibPoly_conv_rat`, `coeff_invOfUnit_sq_mul_fib_den_sq`,
  `mul_coeff_partialDerivY_jointGenSeries_eval_one`, `coeff_partialDerivY_jointGenSeries_eval_one`,
  `sum_cap_coloredBinComposition`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Internal power-series and list helpers -/

private lemma eq_mul_invOfUnit_of_mul_eq {R : Type*} [CommRing R] {A B U : PowerSeries R}
    (hU : PowerSeries.constantCoeff U = 1) (h : A * U = B) :
    A = B * PowerSeries.invOfUnit U 1 := by
  calc
    A = A * (U * PowerSeries.invOfUnit U 1) := by rw [PowerSeries.mul_invOfUnit U 1 hU, mul_one]
    _ = B * PowerSeries.invOfUnit U 1 := by rw [← mul_assoc, h]

private lemma invOfUnit_mul_eq {R : Type*} [CommRing R] {U V : PowerSeries R}
    (hU : PowerSeries.constantCoeff U = 1) (hV : PowerSeries.constantCoeff V = 1) :
    PowerSeries.invOfUnit (U * V) 1 = PowerSeries.invOfUnit U 1 * PowerSeries.invOfUnit V 1 := by
  symm; refine (eq_mul_invOfUnit_of_mul_eq (by simp [hU, hV]) ?_).trans (one_mul _)
  calc
    PowerSeries.invOfUnit U 1 * PowerSeries.invOfUnit V 1 * (U * V)
      = (PowerSeries.invOfUnit U 1 * U) * (PowerSeries.invOfUnit V 1 * V) := by ring
    _ = 1 := by rw [PowerSeries.invOfUnit_mul U 1 hU, PowerSeries.invOfUnit_mul V 1 hV, one_mul]

private lemma coeff_invOfUnit_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1) =
      a ^ n := by
  have heq : PowerSeries.mk (fun m ↦ a ^ m) =
      PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 := by
    refine (eq_mul_invOfUnit_of_mul_eq (by simp) ?_).trans (one_mul _)
    ext m; cases m with
    | zero => simp
    | succ m =>
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
        show PowerSeries.mk (fun k ↦ a ^ k) * (PowerSeries.C a * PowerSeries.X) =
          PowerSeries.C a * (PowerSeries.X * PowerSeries.mk (fun k ↦ a ^ k)) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ',
        sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
  rw [← heq, PowerSeries.coeff_mk]

private lemma getLast?_eq_some_iff {α : Type*} {l : List α} {a : α} :
    l.getLast? = some a ↔ ∃ l', l = l' ++ [a] := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton t b _ =>
    have hlast : (t ++ [b]).getLast? = some b := by simp
    rw [hlast, Option.some.injEq]
    refine ⟨fun h ↦ ⟨t, by subst h; rfl⟩, fun ⟨l', h⟩ ↦ ?_⟩
    have hrev := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hrev
    exact hrev.1

private lemma dropLast_append_singleton {α : Type*} (l : List α) (a : α) :
    (l ++ [a]).dropLast = l := by simp

/-! ### Colored `{1, 2}`-compositions and generating-function bridge -/

private lemma sum_pow_tau_eq_eval_fibPoly (R : Type*) [CommSemiring R] (p : R) (n : ℕ) :
    (∑ π ∈ binCompositions n, p ^ tau π) = (fibPoly R n).eval p := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h0 : binCompositions 0 = {Composition.ones 0} := by
      ext π; simp only [mem_binCompositions_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ Composition.ext (by simp [π.blocks_eq_nil.mpr rfl]), fun h ↦ by subst h; simp⟩
    rw [h0, Finset.sum_singleton, fibPoly_zero, Polynomial.eval_one, tau_def,
      Composition.ones_blocks, List.replicate_zero, List.count_nil, pow_zero]
  | one =>
    have h1 := jointDist_eq_add_last (1 : R) p 1 (n := 1) (by omega)
    rw [jointDistLastOne_eq _ _ _ (by omega), jointDistLastTwo_one, jointDist_zero, mul_one,
      add_zero] at h1
    calc
      (∑ π ∈ binCompositions 1, p ^ tau π) = jointDist (1 : R) p 1 1 := by
        rw [jointDist_def]; exact Finset.sum_congr rfl fun π _ ↦ by simp [one_pow]
      _ = (fibPoly R 1).eval p := by rw [h1, fibPoly_one, Polynomial.eval_X]
  | more n ih0 ih1 =>
    have hrec : jointDist (1 : R) p 1 (n + 2) =
        p * jointDist (1 : R) p 1 (n + 1) + jointDist (1 : R) p 1 n := by
      rw [jointDist_eq_add_last _ _ _ (by omega), jointDistLastOne_eq _ _ _ (by omega),
        show n + 2 - 1 = n + 1 by omega]
      congr 1
      rw [jointDistLastTwo_def, jointDist_def]
      refine Finset.sum_bij
        (fun π hπ ↦ mkComposition π.blocks.dropLast
          (fun b hb ↦ π.blocks_pos (List.dropLast_subset _ hb))
          (by
            obtain ⟨l', hl'⟩ := getLast?_eq_some_iff.mp (Finset.mem_filter.mp hπ).2
            have hs : (l' ++ [2]).sum = n + 2 := hl' ▸ π.blocks_sum
            rw [hl', dropLast_append_singleton]
            simp only [List.sum_append, List.sum_singleton] at hs; omega))
        ?_ ?_ ?_ ?_
      · intro π hπ
        obtain ⟨hbin, hlast⟩ := Finset.mem_filter.mp hπ
        obtain ⟨l', hl'⟩ := getLast?_eq_some_iff.mp hlast
        rw [mem_binCompositions_iff, blocks_mkComposition, hl', dropLast_append_singleton]
        exact fun b hb ↦ (mem_binCompositions_iff π).mp hbin b (hl' ▸ List.mem_append_left _ hb)
      · intro π₁ hπ₁ π₂ hπ₂ heq
        obtain ⟨l₁, hl₁⟩ := getLast?_eq_some_iff.mp (Finset.mem_filter.mp hπ₁).2
        obtain ⟨l₂, hl₂⟩ := getLast?_eq_some_iff.mp (Finset.mem_filter.mp hπ₂).2
        have hbl := congrArg Composition.blocks heq
        simp only [blocks_mkComposition, hl₁, hl₂, dropLast_append_singleton] at hbl
        exact Composition.ext (by rw [hl₁, hl₂, hbl])
      · intro π' hπ'
        refine ⟨mkComposition (π'.blocks ++ [2])
          (fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ π'.blocks_pos h)
            (fun h ↦ by rw [List.mem_singleton.mp h]; omega))
          (by rw [List.sum_append, List.sum_singleton, π'.blocks_sum]), ?_,
          Composition.ext (by simp)⟩
        rw [Finset.mem_filter, mem_binCompositions_iff, blocks_mkComposition, getLast?_eq_some_iff]
        exact ⟨fun b hb ↦ (List.mem_append.mp hb).elim ((mem_binCompositions_iff π').mp hπ' b)
          (fun h ↦ Or.inr (List.mem_singleton.mp h)), ⟨π'.blocks, rfl⟩⟩
      · intro π hπ
        obtain ⟨_, hlast⟩ := Finset.mem_filter.mp hπ
        obtain ⟨l', hl'⟩ := getLast?_eq_some_iff.mp hlast
        simp only [one_pow, mul_one, tau_def, blocks_mkComposition, hl', dropLast_append_singleton,
          List.count_append, show ([2] : List ℕ).count 1 = 0 by decide, add_zero]
    have hj : ∀ m, jointDist (1 : R) p 1 m = ∑ π ∈ binCompositions m, p ^ tau π := fun m ↦ by
      rw [jointDist_def]; exact Finset.sum_congr rfl fun π _ ↦ by simp [one_pow]
    rw [← hj, hrec, hj, hj, ih1, ih0, fibPoly_add_two, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X]

/-- For every `n` and `p`, the number of `p`-colored `{1, 2}`-compositions of `n` (in which each
part of size `1` is assigned one of `p` colors) equals the shifted Fibonacci polynomial
`fibPoly ℕ n` evaluated at `p`. -/
theorem card_coloredBinComposition (n p : ℕ) :
    Fintype.card (ColoredBinComposition n p) = (fibPoly ℕ n).eval p := by
  rw [Fintype.card_congr (coloredBinCompositionEquiv n p), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, card_subtype_blocksFun_eq_one]
  rw [Finset.univ_eq_attach, Finset.sum_attach (binCompositions n) (fun π ↦ p ^ tau π)]
  exact sum_pow_tau_eq_eval_fibPoly ℕ p n

/-- Generating-function bridge expressing the total water capacity of all `p`-colored
`{1, 2}`-compositions of `n` as the evaluation at `p` of
$[x^n] (\partial/\partial y) F(x, y; p, 1)|_{y=1}$. -/
theorem sum_cap_coloredBinComposition_eq_coeff (n p : ℕ) :
    (∑ c : ColoredBinComposition n p, cap c.comp) =
      ((PowerSeries.coeff n
        (partialDerivY (Polynomial ℕ)
          (jointGenSeries (Polynomial.X : Polynomial (Polynomial ℕ))
            (Polynomial.C (Polynomial.X : Polynomial ℕ)) 1))).eval 1).eval p := by
  have hsum_c : (∑ c : ColoredBinComposition n p, cap c.comp) =
      ∑ π ∈ binCompositions n, p ^ tau π * cap π := by
    rw [Fintype.sum_equiv (coloredBinCompositionEquiv n p) (fun c ↦ cap c.comp)
      (fun s ↦ cap s.1.1) (fun _ ↦ rfl), Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      card_subtype_blocksFun_eq_one, smul_eq_mul]
    rw [Finset.univ_eq_attach, Finset.sum_attach (binCompositions n) (fun π ↦ p ^ tau π * cap π)]
  rw [hsum_c, coeff_partialDerivY, coeff_jointGenSeries, jointDist_def, map_sum,
    Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [one_pow, mul_one, ← Polynomial.C_pow, Polynomial.derivative_C_mul]
  have hderiv : (Polynomial.derivative
      ((Polynomial.X : Polynomial (Polynomial ℕ)) ^ cap π)).eval 1 =
      (cap π : Polynomial ℕ) := by
    rcases cap π with _ | m <;> simp
  rw [Polynomial.eval_mul, Polynomial.eval_C, hderiv, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_id]

/-! ### Fibonacci polynomial self-convolution -/

/-- Self-convolution identity for shifted Fibonacci polynomials over any commutative ring `R`
(with $F_{-1}(p) = 0$):
$(p^2 + 4) \sum_{i=0}^{n-1} F_i(p) F_{n-1-i}(p) = p n F_n(p) + 2 (n + 1) F_{n-1}(p)$. -/
theorem mul_sum_fibPoly_conv (R : Type*) [CommRing R] (n : ℕ) :
    (Polynomial.X ^ 2 + 4) *
        (∑ i ∈ Finset.range n, fibPoly R i * fibPoly R (n - 1 - i)) =
      Polynomial.X * (n : Polynomial R) * fibPoly R n +
        2 * ((n : Polynomial R) + 1) * fibPolyZ R ((n : ℤ) - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, fibPoly_zero, mul_one,
      Nat.cast_one, fibPoly_one, sub_self, fibPolyZ_zero]
    ring
  | more n ih0 ih1 =>
    have hconv : (∑ i ∈ Finset.range (n + 2), fibPoly R i * fibPoly R (n + 2 - 1 - i)) =
        Polynomial.X * (∑ i ∈ Finset.range (n + 1), fibPoly R i * fibPoly R (n - i)) +
          (∑ i ∈ Finset.range n, fibPoly R i * fibPoly R (n - 1 - i)) +
          fibPoly R (n + 1) := by
      change (∑ i ∈ Finset.range (n + 2), fibPoly R i * fibPoly R (n + 1 - i)) = _
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.mul_sum,
        Finset.sum_range_succ (fun i ↦ Polynomial.X * (fibPoly R i * fibPoly R (n - i)))]
      have hsplit : (∑ x ∈ Finset.range n, fibPoly R x * fibPoly R (n + 1 - x)) =
          (∑ x ∈ Finset.range n, Polynomial.X * (fibPoly R x * fibPoly R (n - x))) +
            (∑ x ∈ Finset.range n, fibPoly R x * fibPoly R (n - 1 - x)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        rw [show n + 1 - x = (n - 1 - x) + 2 by omega,
          show n - x = (n - 1 - x) + 1 by omega, fibPoly_add_two]
        ring
      rw [hsplit]
      simp only [show n + 1 - n = 1 by omega, Nat.sub_self, fibPoly_zero, fibPoly_one, mul_one]
      ring
    have hih1 : (Polynomial.X ^ 2 + 4) *
        (∑ i ∈ Finset.range (n + 1), fibPoly R i * fibPoly R (n - i)) =
        Polynomial.X * ((n : Polynomial R) + 1) * fibPoly R (n + 1) +
          2 * ((n : Polynomial R) + 2) * fibPoly R n := by
      simpa [Nat.cast_add, add_assoc, show (1 : Polynomial R) + 1 = 2 by ring] using ih1
    have hz_step : fibPoly R (n + 1) = Polynomial.X * fibPoly R n + fibPolyZ R ((n : ℤ) - 1) := by
      have hz := fibPolyZ_add_two R ((n : ℤ) - 1)
      rw [show (n : ℤ) - 1 + 2 = ((n + 1 : ℕ) : ℤ) by omega,
        show (n : ℤ) - 1 + 1 = (n : ℤ) by omega, fibPolyZ_natCast, fibPolyZ_natCast] at hz
      exact hz
    have hlhs : (Polynomial.X ^ 2 + 4) *
        (∑ i ∈ Finset.range (n + 2), fibPoly R i * fibPoly R (n + 2 - 1 - i)) =
        Polynomial.X * ((Polynomial.X ^ 2 + 4) *
          (∑ i ∈ Finset.range (n + 1), fibPoly R i * fibPoly R (n - i))) +
        (Polynomial.X ^ 2 + 4) *
          (∑ i ∈ Finset.range n, fibPoly R i * fibPoly R (n - 1 - i)) +
        (Polynomial.X ^ 2 + 4) * fibPoly R (n + 1) := by
      rw [hconv]; ring
    rw [hlhs, hih1, ih0, show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by omega,
      fibPolyZ_natCast, fibPoly_add_two R n]
    push_cast
    rw [show fibPolyZ R ((n : ℤ) - 1) = fibPoly R (n + 1) - Polynomial.X * fibPoly R n by
      rw [hz_step]; ring]
    ring

/-- Rational specialization of `mul_sum_fibPoly_conv`: for every `p : ℚ` and `n : ℕ`
(with $F_{-1}(p) = 0$),
$\sum_{i=0}^{n-1} F_i(p) F_{n-1-i}(p) = \frac{p n F_n(p) + 2 (n + 1) F_{n-1}(p)}{p^2 + 4}$. -/
theorem sum_eval_fibPoly_conv_rat (p : ℚ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (fibPoly ℚ i).eval p * (fibPoly ℚ (n - 1 - i)).eval p) =
      (p * n * (fibPoly ℚ n).eval p + 2 * (n + 1) * (fibPolyZ ℚ ((n : ℤ) - 1)).eval p) /
        (p ^ 2 + 4) := by
  have hp4 : p ^ 2 + 4 ≠ 0 := by positivity
  rw [eq_div_iff hp4, mul_comm _ (p ^ 2 + 4)]
  have hev := congrArg (Polynomial.eval p) (mul_sum_fibPoly_conv ℚ n)
  simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_finsetSum, Polynomial.eval_natCast,
    Polynomial.eval_one] using hev

/-! ### Coefficient extraction and total capacity of `p`-colored `{1, 2}`-compositions -/

private lemma sum_antidiagonal_eq_range {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : ℕ × ℕ → M) :
    (∑ p ∈ Finset.antidiagonal m, f p) = ∑ i ∈ Finset.range (m + 1), f (i, m - i) := by
  refine Finset.sum_bij (fun p _ ↦ p.1)
    (fun p hp ↦ Finset.mem_range.mpr (by have := Finset.mem_antidiagonal.mp hp; omega))
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      have := Finset.mem_antidiagonal.mp hp₁; have := Finset.mem_antidiagonal.mp hp₂
      ext <;> omega)
    (fun i hi ↦ ⟨(i, m - i),
      Finset.mem_antidiagonal.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩)
    fun p hp ↦ by have := Finset.mem_antidiagonal.mp hp; congr 1; ext <;> [rfl; omega]

private lemma sum_X_pow_mul_fibPoly (R : Type*) [CommRing R] (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ (n - i) * fibPoly R i) =
      fibPoly R (n + 2) - Polynomial.X ^ (n + 2) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
      fibPoly_zero, fibPoly_add_two, fibPoly_one]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hmul : (∑ x ∈ Finset.range (n + 1), Polynomial.X ^ (n + 1 - x) * fibPoly R x) =
        Polynomial.X * ∑ x ∈ Finset.range (n + 1), Polynomial.X ^ (n - x) * fibPoly R x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [show n + 1 - x = (n - x) + 1 by omega, pow_succ', mul_assoc]
    rw [hmul, ih, fibPoly_add_two R (n + 1)]
    ring

private lemma coeff_invOfUnit_fib_den (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m
      (PowerSeries.invOfUnit
        (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X -
          PowerSeries.X ^ 2) 1) =
      fibPoly R m := by
  have heq : PowerSeries.mk (fibPoly R) =
      PowerSeries.invOfUnit
        (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X -
          PowerSeries.X ^ 2) 1 := by
    refine (eq_mul_invOfUnit_of_mul_eq (by simp) ?_).trans (one_mul _)
    ext d; rcases d with _ | _ | d
    · simp
    · rw [mul_sub, mul_sub, mul_one, map_sub, map_sub, PowerSeries.coeff_mk,
        show PowerSeries.mk (fibPoly R) * (PowerSeries.C Polynomial.X * PowerSeries.X) =
          PowerSeries.C Polynomial.X * (PowerSeries.X * PowerSeries.mk (fibPoly R)) by ring,
        show PowerSeries.mk (fibPoly R) * PowerSeries.X ^ 2 =
          PowerSeries.X ^ 2 * PowerSeries.mk (fibPoly R) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (by omega), PowerSeries.coeff_mk, fibPoly_one, fibPoly_zero, mul_one,
        sub_self, sub_zero, PowerSeries.coeff_one, ite_eq_right (by omega)]
    · rw [mul_sub, mul_sub, mul_one, map_sub, map_sub, PowerSeries.coeff_mk,
        show PowerSeries.mk (fibPoly R) * (PowerSeries.C Polynomial.X * PowerSeries.X) =
          PowerSeries.C Polynomial.X * (PowerSeries.X * PowerSeries.mk (fibPoly R)) by ring,
        show PowerSeries.mk (fibPoly R) * PowerSeries.X ^ 2 =
          PowerSeries.X ^ 2 * PowerSeries.mk (fibPoly R) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
        ite_eq_left (by omega), show d + 2 - 2 = d by omega, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, fibPoly_add_two, PowerSeries.coeff_one, ite_eq_right (by omega)]
      ring
  rw [← heq, PowerSeries.coeff_mk]

private lemma coeff_invOfUnit_one_sub_C_X_mul_fib_den (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m
      (PowerSeries.invOfUnit
        ((1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) *
          (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X - PowerSeries.X ^ 2))
        1) =
      fibPoly R (m + 2) - Polynomial.X ^ (m + 2) := by
  have h1 : PowerSeries.constantCoeff
      (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) = 1 := by simp
  have h2 : PowerSeries.constantCoeff
      (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X -
        PowerSeries.X ^ 2) = 1 := by simp
  rw [invOfUnit_mul_eq h1 h2, PowerSeries.coeff_mul, sum_antidiagonal_eq_range]
  simp_rw [coeff_invOfUnit_one_sub_C_mul_X, coeff_invOfUnit_fib_den]
  rw [← sum_X_pow_mul_fibPoly R m]
  refine Finset.sum_bij (fun i _ ↦ m - i)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
    (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    fun i hi ↦ by rw [show m - (m - i) = i by have := Finset.mem_range.mp hi; omega]

/-- Coefficient extraction formula for $\bigl((1 - p x)^2 (1 - p x - x^2)^2\bigr)^{-1}$ over
any commutative ring `R`: for every `m : ℕ`,
$[x^m] \bigl((1 - p x)^2 (1 - p x - x^2)^2\bigr)^{-1} =
\sum_{i=0}^{m+4} F_i(p) F_{m+4-i}(p) - 2 F_{m+6}(p) + p^{m+4} (m + 5 + 2 p^2)$. -/
theorem coeff_invOfUnit_sq_mul_fib_den_sq (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m
      (PowerSeries.invOfUnit
        ((1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X -
            PowerSeries.X ^ 2) ^ 2) 1) =
      (∑ i ∈ Finset.range (m + 5), fibPoly R i * fibPoly R (m + 4 - i)) -
        2 * fibPoly R (m + 6) +
          Polynomial.X ^ (m + 4) * ((m : Polynomial R) + 5 + 2 * Polynomial.X ^ 2) := by
  let U := (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) *
    (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X - PowerSeries.X ^ 2)
  have hU : PowerSeries.constantCoeff U = 1 := by simp [U]
  have hsq : (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) ^ 2 *
      (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X - PowerSeries.X ^ 2) ^ 2 =
      U * U := by simp only [U]; ring
  rw [hsq, invOfUnit_mul_eq hU hU, PowerSeries.coeff_mul, sum_antidiagonal_eq_range]
  simp_rw [U, coeff_invOfUnit_one_sub_C_X_mul_fib_den]
  have hexp : (∑ i ∈ Finset.range (m + 1),
        (fibPoly R (i + 2) - Polynomial.X ^ (i + 2)) *
          (fibPoly R (m - i + 2) - Polynomial.X ^ (m - i + 2))) =
      (∑ i ∈ Finset.range (m + 1), fibPoly R (i + 2) * fibPoly R (m - i + 2)) -
        (∑ i ∈ Finset.range (m + 1), Polynomial.X ^ (i + 2) * fibPoly R (m - i + 2)) -
        (∑ i ∈ Finset.range (m + 1), fibPoly R (i + 2) * Polynomial.X ^ (m - i + 2)) +
        (∑ i ∈ Finset.range (m + 1), (Polynomial.X : Polynomial R) ^ (m + 4)) := by
    simp_rw [sub_mul, mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_sub_eq_add_sub]
    have hp : ∀ i ∈ Finset.range (m + 1),
        (Polynomial.X : Polynomial R) ^ (i + 2) * Polynomial.X ^ (m - i + 2) =
          Polynomial.X ^ (m + 4) := fun i hi ↦ by
      rw [← pow_add, show i + 2 + (m - i + 2) = m + 4 by have := Finset.mem_range.mp hi; omega]
    rw [Finset.sum_congr rfl hp]; ring
  rw [hexp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs1 : (∑ i ∈ Finset.range (m + 5), fibPoly R i * fibPoly R (m + 4 - i)) =
      fibPoly R (m + 4) + Polynomial.X * fibPoly R (m + 3) +
        (∑ i ∈ Finset.range (m + 1), fibPoly R (i + 2) * fibPoly R (m - i + 2)) +
        Polynomial.X * fibPoly R (m + 3) + fibPoly R (m + 4) := by
    rw [show m + 5 = (m + 3) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : (∑ x ∈ Finset.range (m + 3), fibPoly R x * fibPoly R (m + 4 - x)) =
        fibPoly R (m + 4) + Polynomial.X * fibPoly R (m + 3) +
          ∑ i ∈ Finset.range (m + 1), fibPoly R (i + 2) * fibPoly R (m - i + 2) := by
      rw [show m + 3 = (m + 1) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.sub_zero, fibPoly_zero, one_mul, zero_add, fibPoly_one]
      have hbody : (∑ k ∈ Finset.range (m + 1),
            fibPoly R (k + 1 + 1) * fibPoly R (m + 4 - (k + 1 + 1))) =
          ∑ i ∈ Finset.range (m + 1), fibPoly R (i + 2) * fibPoly R (m - i + 2) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_range] at hi; rw [show m + 4 - (i + 2) = m - i + 2 by omega]
      rw [hbody, show m + 4 - 1 = m + 3 by omega]; ring
    rw [hlow]
    simp only [show m + 4 - (m + 3) = 1 by omega, Nat.sub_self, fibPoly_one, fibPoly_zero, mul_one]
    ring
  have hs2 : (∑ i ∈ Finset.range (m + 1), Polynomial.X ^ (i + 2) * fibPoly R (m - i + 2)) =
      fibPoly R (m + 6) - Polynomial.X ^ (m + 6) - 2 * Polynomial.X ^ (m + 4) -
        fibPoly R (m + 4) - Polynomial.X * fibPoly R (m + 3) := by
    have hfull := sum_X_pow_mul_fibPoly R (m + 4)
    rw [show m + 4 + 1 = (m + 3) + 1 + 1 by omega, Finset.sum_range_succ',
      Finset.sum_range_succ'] at hfull
    have hrev : (∑ k ∈ Finset.range (m + 3),
          Polynomial.X ^ (m + 4 - (k + 1 + 1)) * fibPoly R (k + 1 + 1)) =
        (∑ i ∈ Finset.range (m + 1), Polynomial.X ^ (i + 2) * fibPoly R (m - i + 2)) +
          Polynomial.X * fibPoly R (m + 3) + fibPoly R (m + 4) := by
      rw [show m + 3 = (m + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [show m + 4 - (m + 1 + 1 + 1) = 1 by omega, pow_one, Nat.sub_self, pow_zero,
        one_mul]
      congr 2
      refine Finset.sum_bij (fun k _ ↦ m - k)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
        (fun i hi ↦ ⟨m - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
          by have := Finset.mem_range.mp hi; omega⟩)
        fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          rw [show m - k + 2 = m + 4 - (k + 1 + 1) by omega, show m - (m - k) = k by omega]
    rw [hrev] at hfull
    simp only [Nat.sub_zero, fibPoly_zero, mul_one, zero_add, show m + 4 - 1 = m + 3 by omega,
      fibPoly_one] at hfull
    rw [show (Polynomial.X : Polynomial R) ^ (m + 3) * Polynomial.X =
      Polynomial.X ^ (m + 4) by rw [← pow_succ]] at hfull
    linear_combination hfull
  have hs3 : (∑ i ∈ Finset.range (m + 1), fibPoly R (i + 2) * Polynomial.X ^ (m - i + 2)) =
      ∑ i ∈ Finset.range (m + 1), Polynomial.X ^ (i + 2) * fibPoly R (m - i + 2) := by
    refine Finset.sum_bij (fun i _ ↦ m - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      fun i hi ↦ by
        rw [show m - (m - i) = i by have := Finset.mem_range.mp hi; omega, mul_comm]
  have hs1' : (∑ i ∈ Finset.range (m + 1), fibPoly R (i + 2) * fibPoly R (m - i + 2)) =
      (∑ i ∈ Finset.range (m + 5), fibPoly R i * fibPoly R (m + 4 - i)) -
        2 * fibPoly R (m + 4) - 2 * (Polynomial.X * fibPoly R (m + 3)) := by
    linear_combination -hs1
  rw [hs3, hs1', hs2]; push_cast; ring

private lemma partialDerivY_X_pow (R : Type*) [CommSemiring R] (m : ℕ) :
    partialDerivY R (PowerSeries.X ^ m) = 0 := by
  induction m with
  | zero =>
    rw [pow_zero, show (1 : PowerSeries (Polynomial R)) = PowerSeries.C 1 by simp,
      partialDerivY_C, Polynomial.derivative_one, map_zero]
  | succ m ih =>
    rw [pow_succ, partialDerivY_mul, ih, partialDerivY_X, zero_mul, mul_zero, add_zero]

private lemma partialDerivY_C_mul_X_pow (R : Type*) [CommSemiring R] (q : Polynomial R) (m : ℕ) :
    partialDerivY R (PowerSeries.C q * PowerSeries.X ^ m) =
      PowerSeries.C q.derivative * PowerSeries.X ^ m := by
  rw [partialDerivY_mul, partialDerivY_C, partialDerivY_X_pow, mul_zero, add_zero]

private lemma eval_one_partialDerivY_jointGenSeries (R : Type*) [CommRing R] :
    let evalOne : PowerSeries (Polynomial (Polynomial R)) →+* PowerSeries (Polynomial R) :=
      PowerSeries.map (Polynomial.evalRingHom 1)
    evalOne
      (partialDerivY (Polynomial R)
        (jointGenSeries (Polynomial.X : Polynomial (Polynomial R))
          (Polynomial.C (Polynomial.X : Polynomial R)) 1)) =
      PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ 5 *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) ^ 2 *
            (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X -
              PowerSeries.X ^ 2) ^ 2) 1 := by
  intro evalOne
  let Y : Polynomial (Polynomial R) := Polynomial.X
  let P : Polynomial (Polynomial R) := Polynomial.C Polynomial.X
  let pX : Polynomial R := Polynomial.X
  let F := jointGenSeries Y P 1
  let D := (1 - PowerSeries.C P * PowerSeries.X) ^ 2 *
    (1 - PowerSeries.C (P * Y) * PowerSeries.X - PowerSeries.X ^ 2)
  let N := 1 - PowerSeries.C (P * (1 + Y)) * PowerSeries.X +
    PowerSeries.C (P ^ 2 * Y) * PowerSeries.X ^ 2 +
    PowerSeries.C (P * (1 - Y)) * PowerSeries.X ^ 3
  have hFD : F * D = N := by
    change jointGenSeries Y P 1 * _ = _
    rw [jointGenSeries_one_eq Y P, mul_assoc, PowerSeries.invOfUnit_mul _ 1 (by simp), mul_one]
  have hdFD := congrArg (partialDerivY (Polynomial R)) hFD
  rw [partialDerivY_mul] at hdFD
  have hev_eq : evalOne (partialDerivY (Polynomial R) F) * evalOne D +
      evalOne F * evalOne (partialDerivY (Polynomial R) D) =
      evalOne (partialDerivY (Polynomial R) N) := by
    rw [← map_mul, ← map_mul, ← map_add, hdFD]
  have hev_X : evalOne PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
  have hev_C : ∀ q : Polynomial (Polynomial R),
      evalOne (PowerSeries.C q) = PowerSeries.C (q.eval 1) := PowerSeries.map_C _
  have hev_P : P.eval 1 = pX := by simp [P, pX]
  have hev_Y : Y.eval 1 = 1 := by simp [Y]
  have hev_D : evalOne D =
      (1 - PowerSeries.C pX * PowerSeries.X) ^ 2 *
        (1 - PowerSeries.C pX * PowerSeries.X - PowerSeries.X ^ 2) := by
    dsimp only [D]
    simp only [map_mul, map_sub, map_one, map_pow, hev_C, hev_X, hev_P, hev_Y, mul_one]
  have hev_N : evalOne N = (1 - PowerSeries.C pX * PowerSeries.X) ^ 2 := by
    dsimp only [N]
    simp only [map_add, map_sub, map_one, map_mul, map_pow, hev_C, hev_X, hev_P, hev_Y,
      sub_self, mul_zero, zero_mul, add_zero, mul_one]
    ring
  have hev_F : evalOne F * (1 - PowerSeries.C pX * PowerSeries.X - PowerSeries.X ^ 2) = 1 := by
    have hmul := congrArg evalOne hFD
    rw [map_mul, hev_D, hev_N] at hmul
    have hinv := congrArg
      (· * PowerSeries.invOfUnit ((1 - PowerSeries.C pX * PowerSeries.X) ^ 2) 1) hmul
    have hlhs : evalOne F * ((1 - PowerSeries.C pX * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C pX * PowerSeries.X - PowerSeries.X ^ 2)) *
        PowerSeries.invOfUnit ((1 - PowerSeries.C pX * PowerSeries.X) ^ 2) 1 =
        evalOne F * (1 - PowerSeries.C pX * PowerSeries.X - PowerSeries.X ^ 2) *
          ((1 - PowerSeries.C pX * PowerSeries.X) ^ 2 *
            PowerSeries.invOfUnit ((1 - PowerSeries.C pX * PowerSeries.X) ^ 2) 1) := by ring
    rw [hlhs, PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one] at hinv
    exact hinv
  have hdD : evalOne (partialDerivY (Polynomial R) D) =
      -(1 - PowerSeries.C pX * PowerSeries.X) ^ 2 * PowerSeries.C pX * PowerSeries.X := by
    have h0 : partialDerivY (Polynomial R) (1 - PowerSeries.C P * PowerSeries.X) = 0 := by
      rw [show 1 - PowerSeries.C P * PowerSeries.X =
        PowerSeries.C 1 - PowerSeries.C P * PowerSeries.X ^ 1 by simp,
        LinearMap.map_sub, partialDerivY_C, partialDerivY_C_mul_X_pow]; simp [P]
    have h0_sq : partialDerivY (Polynomial R) ((1 - PowerSeries.C P * PowerSeries.X) ^ 2) = 0 := by
      rw [sq, partialDerivY_mul, h0, zero_mul, mul_zero, add_zero]
    have h1 : partialDerivY (Polynomial R)
        (1 - PowerSeries.C (P * Y) * PowerSeries.X - PowerSeries.X ^ 2) =
        -PowerSeries.C P * PowerSeries.X := by
      rw [show 1 - PowerSeries.C (P * Y) * PowerSeries.X - PowerSeries.X ^ 2 =
        PowerSeries.C 1 - PowerSeries.C (P * Y) * PowerSeries.X ^ 1 - PowerSeries.X ^ 2 by simp,
        LinearMap.map_sub, LinearMap.map_sub, partialDerivY_C, partialDerivY_C_mul_X_pow,
        partialDerivY_X_pow]; simp [P, Y, neg_mul]
    rw [show D = (1 - PowerSeries.C P * PowerSeries.X) ^ 2 *
      (1 - PowerSeries.C (P * Y) * PowerSeries.X - PowerSeries.X ^ 2) from rfl,
      partialDerivY_mul, h0_sq, zero_mul, zero_add, h1]
    simp only [map_mul, map_pow, map_sub, map_one, map_neg, hev_C, hev_X, hev_P]
    ring
  have hdN : evalOne (partialDerivY (Polynomial R) N) =
      -PowerSeries.C pX * PowerSeries.X + PowerSeries.C (pX ^ 2) * PowerSeries.X ^ 2 -
        PowerSeries.C pX * PowerSeries.X ^ 3 := by
    have hN_eq : N = PowerSeries.C 1 - PowerSeries.C (P * (1 + Y)) * PowerSeries.X ^ 1 +
        PowerSeries.C (P ^ 2 * Y) * PowerSeries.X ^ 2 +
        PowerSeries.C (P * (1 - Y)) * PowerSeries.X ^ 3 := by simp [N]
    have hd1 : (P * (1 + Y)).derivative = P := by simp [P, Y]
    have hd2 : (P ^ 2 * Y).derivative = P ^ 2 := by simp [P, Y, Polynomial.derivative_pow]
    have hd3 : (P * (1 - Y)).derivative = -P := by simp [P, Y]
    rw [hN_eq, LinearMap.map_add, LinearMap.map_add, LinearMap.map_sub, partialDerivY_C,
      Polynomial.derivative_one, map_zero, partialDerivY_C_mul_X_pow, partialDerivY_C_mul_X_pow,
      partialDerivY_C_mul_X_pow, hd1, hd2, hd3]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_zero, hev_C, hev_X, hev_P]
    ring
  rw [hev_D, hdD, hdN] at hev_eq
  refine eq_mul_invOfUnit_of_mul_eq (by simp) ?_
  have hmul := congrArg (· * (1 - PowerSeries.C pX * PowerSeries.X - PowerSeries.X ^ 2)) hev_eq
  rw [show (evalOne (partialDerivY (Polynomial R) F) *
        ((1 - PowerSeries.C pX * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C pX * PowerSeries.X - PowerSeries.X ^ 2)) +
      evalOne F * (-(1 - PowerSeries.C pX * PowerSeries.X) ^ 2 *
        PowerSeries.C pX * PowerSeries.X)) *
      (1 - PowerSeries.C pX * PowerSeries.X - PowerSeries.X ^ 2) =
      evalOne (partialDerivY (Polynomial R) F) *
        ((1 - PowerSeries.C pX * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C pX * PowerSeries.X - PowerSeries.X ^ 2) ^ 2) -
      (evalOne F * (1 - PowerSeries.C pX * PowerSeries.X - PowerSeries.X ^ 2)) *
        ((1 - PowerSeries.C pX * PowerSeries.X) ^ 2 * PowerSeries.C pX * PowerSeries.X) by ring,
    hev_F, one_mul, sub_eq_iff_eq_add] at hmul
  rw [hmul, map_pow]; ring

/-- Polynomial identity for `[x^n] (\partial/\partial y) F(x, y; p, 1)|_{y=1}` multiplied by
`p^2 + 4` over any commutative ring `R`:
$(p^2 + 4) [x^n] \frac{\partial}{\partial y} F(x, y; p, 1)\big|_{y=1} =
p^2 n F_n(p) + 2 p (n + 1) F_{n-1}(p) + (p^2 + 4)(-2 p F_{n+1}(p) + p^n (n + 2 p^2))$. -/
theorem mul_coeff_partialDerivY_jointGenSeries_eval_one (R : Type*) [CommRing R] (n : ℕ) :
    (Polynomial.X ^ 2 + 4) *
        (PowerSeries.coeff n
          (partialDerivY (Polynomial R)
            (jointGenSeries (Polynomial.X : Polynomial (Polynomial R))
              (Polynomial.C (Polynomial.X : Polynomial R)) 1))).eval 1 =
      Polynomial.X ^ 2 * (n : Polynomial R) * fibPoly R n +
        2 * Polynomial.X * ((n : Polynomial R) + 1) * fibPolyZ R ((n : ℤ) - 1) +
        (Polynomial.X ^ 2 + 4) *
          (-2 * Polynomial.X * fibPoly R (n + 1) +
            Polynomial.X ^ n * ((n : Polynomial R) + 2 * Polynomial.X ^ 2)) := by
  have hev := congrArg (PowerSeries.coeff n) (eval_one_partialDerivY_jointGenSeries R)
  rw [PowerSeries.coeff_map, Polynomial.coe_evalRingHom] at hev
  rw [hev, mul_assoc (PowerSeries.C _), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hn5 : 5 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn5
    rw [ite_eq_left (by omega), Nat.add_sub_cancel, coeff_invOfUnit_sq_mul_fib_den_sq R m]
    have hconv := mul_sum_fibPoly_conv R (m + 5)
    rw [show m + 5 - 1 = m + 4 by omega] at hconv
    rw [show (Polynomial.X ^ 2 + 4) * (Polynomial.X *
          ((∑ i ∈ Finset.range (m + 5), fibPoly R i * fibPoly R (m + 4 - i)) -
            2 * fibPoly R (m + 6) +
            Polynomial.X ^ (m + 4) * ((m : Polynomial R) + 5 + 2 * Polynomial.X ^ 2))) =
        Polynomial.X * ((Polynomial.X ^ 2 + 4) *
          (∑ i ∈ Finset.range (m + 5), fibPoly R i * fibPoly R (m + 4 - i))) +
        (Polynomial.X ^ 2 + 4) * (-2 * Polynomial.X * fibPoly R (m + 6) +
          Polynomial.X ^ (m + 5) * ((m : Polynomial R) + 5 + 2 * Polynomial.X ^ 2)) by ring,
      hconv, show ((m + 5 : ℕ) : ℤ) - 1 = ((m + 4 : ℕ) : ℤ) by omega, fibPolyZ_natCast]
    push_cast; ring
  · rw [ite_eq_right hn5, mul_zero, mul_zero]
    have hf2 : fibPoly R 2 = Polynomial.X ^ 2 + 1 := by
      rw [fibPoly_add_two R 0, fibPoly_one, fibPoly_zero]; ring
    have hf3 : fibPoly R 3 = Polynomial.X ^ 3 + 2 * Polynomial.X := by
      rw [fibPoly_add_two R 1, hf2, fibPoly_one]; ring
    have hf4 : fibPoly R 4 = Polynomial.X ^ 4 + 3 * Polynomial.X ^ 2 + 1 := by
      rw [fibPoly_add_two R 2, hf3, hf2]; ring
    have hf5 : fibPoly R 5 = Polynomial.X ^ 5 + 4 * Polynomial.X ^ 3 + 3 * Polynomial.X := by
      rw [fibPoly_add_two R 3, hf4, hf3]; ring
    interval_cases n
    · simp only [Nat.cast_zero, zero_sub, fibPolyZ_neg_one, fibPoly_zero, zero_add, fibPoly_one,
        pow_zero]; ring
    · simp only [Nat.cast_one, sub_self, fibPolyZ_zero, fibPoly_one, hf2, pow_one]; ring
    · rw [show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by omega, fibPolyZ_natCast, fibPoly_one, hf2,
        hf3]; push_cast; ring
    · rw [show ((3 : ℕ) : ℤ) - 1 = ((2 : ℕ) : ℤ) by omega, fibPolyZ_natCast, hf2, hf3, hf4]
      push_cast; ring
    · rw [show ((4 : ℕ) : ℤ) - 1 = ((3 : ℕ) : ℤ) by omega, fibPolyZ_natCast, hf3, hf4, hf5]
      push_cast; ring

/-- Rational generating-series coefficient identity: for all `p : ℚ` and `n : ℕ`
(with $F_{-1}(p) = 0$),
$[x^n] \frac{\partial}{\partial y} F(x, y; p, 1)\big|_{y=1} =
\frac{p^2 n F_n(p) + 2 p (n + 1) F_{n-1}(p)}{p^2 + 4} - 2 p F_{n+1}(p) + p^n (n + 2 p^2)$. -/
theorem coeff_partialDerivY_jointGenSeries_eval_one (p : ℚ) (n : ℕ) :
    (((PowerSeries.coeff n
        (partialDerivY (Polynomial ℚ)
          (jointGenSeries (Polynomial.X : Polynomial (Polynomial ℚ))
            (Polynomial.C (Polynomial.X : Polynomial ℚ)) 1))).eval 1).eval p) =
      (p ^ 2 * n * (fibPoly ℚ n).eval p +
          2 * p * (n + 1) * (fibPolyZ ℚ ((n : ℤ) - 1)).eval p) /
        (p ^ 2 + 4) -
        2 * p * (fibPoly ℚ (n + 1)).eval p + p ^ n * (n + 2 * p ^ 2) := by
  have hp4 : p ^ 2 + 4 ≠ 0 := by positivity
  have hev := congrArg (Polynomial.eval p) (mul_coeff_partialDerivY_jointGenSeries_eval_one ℚ n)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_natCast,
    Polynomial.eval_one] at hev
  apply mul_left_cancel₀ hp4; rw [hev]; field_simp [hp4]; ring

/-- Closed rational formula for the total water capacity of all `p`-colored `{1, 2}`-compositions
of `n` (with $F_{-1}(p) = 0$): for every `n, p : ℕ`,
$\sum_{c \in \mathrm{ColoredBinComposition}(n, p)} \mathrm{cap}(c) =
\frac{p^2 n F_n(p) + 2 p (n + 1) F_{n-1}(p)}{p^2 + 4} - 2 p F_{n+1}(p) + p^n (n + 2 p^2)$. -/
theorem sum_cap_coloredBinComposition (n p : ℕ) :
    ((∑ c : ColoredBinComposition n p, cap c.comp : ℕ) : ℚ) =
      ((p : ℚ) ^ 2 * n * (fibPoly ℚ n).eval (p : ℚ) +
          2 * p * (n + 1) * (fibPolyZ ℚ ((n : ℤ) - 1)).eval (p : ℚ)) /
        ((p : ℚ) ^ 2 + 4) -
        2 * p * (fibPoly ℚ (n + 1)).eval (p : ℚ) + (p : ℚ) ^ n * (n + 2 * (p : ℚ) ^ 2) := by
  rw [sum_cap_coloredBinComposition_eq_coeff,
    ← coeff_partialDerivY_jointGenSeries_eval_one (p : ℚ) n]
  rw [coeff_partialDerivY, coeff_jointGenSeries, coeff_partialDerivY, coeff_jointGenSeries,
    jointDist_def, jointDist_def]
  simp only [one_pow, mul_one, ← Polynomial.C_pow, map_sum, Polynomial.derivative_C_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hd1 : (Polynomial.derivative ((Polynomial.X : Polynomial (Polynomial ℕ)) ^ cap π)).eval 1 =
      (cap π : Polynomial ℕ) := by rcases cap π with _ | m <;> simp
  have hd2 : (Polynomial.derivative ((Polynomial.X : Polynomial (Polynomial ℚ)) ^ cap π)).eval 1 =
      (cap π : Polynomial ℚ) := by rcases cap π with _ | m <;> simp
  rw [hd1, hd2, Polynomial.eval_natCast, Polynomial.eval_natCast, Nat.cast_id]

end Papers.arxiv_2501_09931
