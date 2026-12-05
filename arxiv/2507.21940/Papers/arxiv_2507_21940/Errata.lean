module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Claudio A. Gallegos, "The
   interplay of $μ$-dichotomy, bounded growth, and spectral properties via growth rate
   comparisons", arXiv:2507.21940, https://arxiv.org/abs/2507.21940. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21940.SpectralEquivalence
public import Papers.arxiv_2507_21940.WeakComparisons

import Mathlib.Data.Nat.Log


/-!
# Source Discrepancies and Counterexamples (`arXiv:2507.21940`)

Compiling counterexamples on genuine growth rates and invertible linear evolution families
documenting the four mathematical statement discrepancies in `arXiv:2507.21940` (`manuscript.tex`):

1. Section 2.1 (`manuscript.tex:285`): the printed formula $p(n) = n^{\mathrm{sgn}(n)}$ ($n \neq 0$)
   takes negative values on $\mathbb{Z}_{<0}$ (for instance, $p(-3) = -1/3 < 0$) and hence is not a
   positive growth rate; the intended definition $p(n) = |n|^{\mathrm{sgn}(n)}$ is formalized as
   `discretePolyZRate`.
2. Remark `\ref{905}` (`manuscript.tex:830`): the second displayed inequality prints
   $m \cdot (\mu(s)/\omega(s)) \le \mu(t)/\omega(s)$ instead of $\mu(t)/\omega(t)$, which holds
   trivially for every growth rate $\mu$ regardless of $\omega$
   (`not_isContWeaklyFaster_of_printed_ratio_le` and
   `not_isDiscreteWeaklyFaster_of_printed_ratio_le`).
3. Section 5 (`manuscript.tex:1099`): the prose asserts that
   $\omega \precdot \mu \iff \mu \succdot \omega$ does not hold for Definition
   `\ref{almostfaster}`, whereas positive-power rescaling shows both directions are equivalent
   for all positive growth rates (`discrete_almostSlower_iff_almostFaster_on_growthRates` and
   `cont_almostSlower_iff_almostFaster_on_growthRates`).
4. Theorem `\ref{908}`(ii)(b)–(d) (`manuscript.tex:1232-1235`): for general strongly equivalent
   growth rates $\mu \approx \omega$, the number of spectral gaps, order-isomorphism of gaps, and
   associated invariant projectors are not invariant
   (`exists_discreteEquiv_gap_count_and_projector_counterexample`, where
   $\Sigma_{\omega\mathrm{D}}(A) = \{1, 2\}$ has three spectral gaps and a rank-$1$ projector,
   while $\Sigma_{\exp\mathrm{D}}(A) = [1, 4]$ has two spectral gaps and only trivial projectors).

## Main declarations

- `printedDiscretePolyZRate`, `printedDiscretePolyZRate_neg_three`,
  `not_isTwoSidedDiscreteGrowthRate_printedDiscretePolyZRate`
- `not_isContWeaklyFaster_of_printed_ratio_le`
- `discrete_almostSlower_iff_almostFaster_on_growthRates`,
  `cont_almostSlower_iff_almostFaster_on_growthRates`
- `oscStepExp`, `oscSumExp`, `oscExpZRate`, `isTwoSidedDiscreteGrowthRate_oscExpZRate`,
  `isDiscreteEquiv_exp_oscExpZRate`, `oscDiagStep`, `oscDiagEvol`,
  `discreteZSpectrum_oscDiagEvol_osc`, `discreteZSpectrum_oscDiagEvol_exp`,
  `exists_discreteEquiv_gap_count_and_projector_counterexample`

## Source correspondence

Counterexamples and repairs for `manuscript.tex` lines 285, 830, 1099, and 1232–1235 of
`arXiv:2507.21940`.

## Formalization Notes

All four items above are formalized here with compiling disproofs and sharp repairs.
-/

@[expose] public section

open Dynamics Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_21940

/-! ### 1. Printed discrete polynomial growth rate formula (`manuscript.tex:285`) -/

section PrintedDiscretePolyErratum

/-- The literal formula `n ↦ n ^ sgn(n)` (`n ≠ 0`), `0 ↦ 1` printed in Section 2.1
(`manuscript.tex:285`). -/
noncomputable def printedDiscretePolyZRate (n : ℤ) : ℝ :=
  if n = 0 then 1 else (n : ℝ) ^ (Int.sign n : ℝ)

lemma printedDiscretePolyZRate_def (n : ℤ) :
    printedDiscretePolyZRate n = if n = 0 then 1 else (n : ℝ) ^ (Int.sign n : ℝ) := rfl

/-- At `n = -3`, `printedDiscretePolyZRate (-3) = -1 / 3 < 0`. -/
theorem printedDiscretePolyZRate_neg_three : printedDiscretePolyZRate (-3) = -1 / 3 := by
  rw [printedDiscretePolyZRate_def]
  have hne : (-3 : ℤ) ≠ 0 := by decide
  have hs : Int.sign (-3) = -1 := by decide
  rw [ite_eq_right hne, hs]
  norm_num

/-- Because `printedDiscretePolyZRate (-3) = -1 / 3 < 0`, the literal printed formula is not a
positive two-sided discrete growth rate. -/
theorem not_isTwoSidedDiscreteGrowthRate_printedDiscretePolyZRate :
    ¬ IsTwoSidedDiscreteGrowthRate printedDiscretePolyZRate := by
  intro h
  have hpos := h.pos (-3)
  rw [printedDiscretePolyZRate_neg_three] at hpos
  linarith

end PrintedDiscretePolyErratum

/-! ### 2. Printed second inequality in Remark `\ref{905}` (`manuscript.tex:830`) -/

section Remark905Erratum

/-- Continuous-time disproof of the printed second inequality in Remark `\ref{905}`
(`manuscript.tex:830`): `Real.exp` and `contQuadExpRate` satisfy
`∃ m ∈ (0, 1), ∀ t ≥ s, m * (μ s / ω s) ≤ μ t / ω s` (since `ω s > 0` cancels and `μ` is
non-decreasing), even though `Real.exp` is not weakly faster than `contQuadExpRate`. -/
theorem not_isContWeaklyFaster_of_printed_ratio_le :
    ∃ μ ω : ℝ → ℝ,
      IsContGrowthRate μ ∧ IsContGrowthRate ω ∧
      (∃ m ∈ Ioo (0 : ℝ) 1, ∀ t s : ℝ, s ≤ t → m * (μ s / ω s) ≤ μ t / ω s) ∧
      ¬ IsContWeaklyFaster μ ω := by
  refine ⟨Real.exp, contQuadExpRate, isContGrowthRate_exp, isContGrowthRate_contQuadExpRate,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun t s hst ↦ ?_⟩, fun hwf ↦ ?_⟩
  · have hω : 0 < contQuadExpRate s := isContGrowthRate_contQuadExpRate.pos s
    have hμ : Real.exp s ≤ Real.exp t := Real.exp_le_exp.mpr hst
    calc (1 / 2 : ℝ) * (Real.exp s / contQuadExpRate s)
        ≤ 1 * (Real.exp s / contQuadExpRate s) :=
          mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (Real.exp_pos s).le hω.le)
      _ = Real.exp s / contQuadExpRate s := one_mul _
      _ ≤ Real.exp t / contQuadExpRate s := div_le_div_of_nonneg_right hμ hω.le
  · obtain ⟨m, ⟨hm0, _⟩, hbd⟩ :=
      (isContWeaklyFaster_iff_exists_mul_div_le isContGrowthRate_exp
        isContGrowthRate_contQuadExpRate).mp hwf
    set t : ℝ := 2 / m + 2
    have ht2 : 2 < t := by
      have : 0 < 2 / m := div_pos (by norm_num) hm0
      linarith
    have hle := hbd t 0 (by linarith)
    rw [isContGrowthRate_contQuadExpRate.apply_zero, div_one,
      isContGrowthRate_exp.apply_zero, div_one, contQuadExpRate_of_nonneg (by linarith)] at hle
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hm_ge : 2 < m * (t + 1) := by
      have h1 : 2 = m * (2 / m) := (mul_div_cancel₀ 2 hm0.ne').symm
      nlinarith
    have hm_ge1 : 1 < m * (t + 1) := by linarith
    have hmul_lt : 1 * Real.exp t < (m * (t + 1)) * Real.exp t :=
      mul_lt_mul_of_pos_right hm_ge1 (Real.exp_pos t)
    have h2t : 2 * t ≤ t ^ 2 := by nlinarith
    have hexp_2t : Real.exp (2 * t) ≤ Real.exp (t ^ 2) := Real.exp_le_exp.mpr h2t
    have hexp_split : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [two_mul, Real.exp_add]
    have hfinal : Real.exp t < m * Real.exp (t ^ 2) := by
      calc Real.exp t = 1 * Real.exp t := (one_mul _).symm
        _ < (m * (t + 1)) * Real.exp t := hmul_lt
        _ = m * ((t + 1) * Real.exp t) := by ring
        _ ≤ m * (Real.exp t * Real.exp t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos t).le)
              hm0.le
        _ = m * Real.exp (2 * t) := by rw [← hexp_split]
        _ ≤ m * Real.exp (t ^ 2) := mul_le_mul_of_nonneg_left hexp_2t hm0.le
    linarith

end Remark905Erratum

/-! ### 3. Equivalence of `ω ⋖ μ` and `μ ⋗ ω` (`manuscript.tex:1099`) -/

section AlmostFasterEquivErratum

/-- Refutation of the negative assertion in Section 5 (`manuscript.tex:1099`) for discrete growth
rates: `ω ⋖ μ ↔ μ ⋗ ω` holds unconditionally for all two-sided discrete growth rates. -/
theorem discrete_almostSlower_iff_almostFaster_on_growthRates (μ ω : ℤ → ℝ)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω) :
    IsDiscreteAlmostSlower ω μ ↔ IsDiscreteAlmostFaster μ ω :=
  isDiscreteAlmostSlower_iff_almostFaster hμ.pos hω.pos

/-- Refutation of the negative assertion in Section 5 (`manuscript.tex:1099`) for continuous growth
rates: `ω ⋖ μ ↔ μ ⋗ ω` holds unconditionally for all continuous growth rates. -/
theorem cont_almostSlower_iff_almostFaster_on_growthRates (μ ω : ℝ → ℝ)
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) :
    IsContAlmostSlower ω μ ↔ IsContAlmostFaster μ ω :=
  isContAlmostSlower_iff_almostFaster hμ.pos hω.pos

end AlmostFasterEquivErratum

/-! ### 4. Counterexample to Theorem `\ref{908}`(ii)(b)–(d) (`manuscript.tex:1232-1235`) -/

section Theorem908GapCountErratum

/-- Step exponent equal to `1` on `(-∞, 0)` and `[2^(2m), 2^(2m+1))`, and `2` on
`[2^(2m+1), 2^(2m+2))`. -/
def oscStepExp (k : ℤ) : ℝ :=
  if k < 0 then 1 else if Even (Nat.log 2 k.toNat) then 1 else 2

lemma oscStepExp_def (k : ℤ) :
    oscStepExp k = if k < 0 then 1 else if Even (Nat.log 2 k.toNat) then 1 else 2 := rfl

lemma oscStepExp_eq_one_or_two (k : ℤ) : oscStepExp k = 1 ∨ oscStepExp k = 2 := by
  rw [oscStepExp_def]
  split_ifs <;> simp

lemma one_le_oscStepExp (k : ℤ) : 1 ≤ oscStepExp k := by
  rcases oscStepExp_eq_one_or_two k with h | h <;> linarith

lemma oscStepExp_le_two (k : ℤ) : oscStepExp k ≤ 2 := by
  rcases oscStepExp_eq_one_or_two k with h | h <;> linarith

lemma oscStepExp_eq_one_of_Ico {m : ℕ} {k : ℤ}
    (hlo : (2 ^ (2 * m) : ℤ) ≤ k) (hhi : k < (2 ^ (2 * m + 1) : ℤ)) :
    oscStepExp k = 1 := by
  have hk0 : 0 ≤ k := le_trans (by positivity) hlo
  have hlo_nat : 2 ^ (2 * m) ≤ k.toNat := by
    have hlo' : ((2 ^ (2 * m) : ℕ) : ℤ) ≤ k := by exact_mod_cast hlo
    omega
  have hhi_nat : k.toNat < 2 ^ (2 * m + 1) := by
    have hhi' : k < ((2 ^ (2 * m + 1) : ℕ) : ℤ) := by exact_mod_cast hhi
    omega
  have hlog : Nat.log 2 k.toNat = 2 * m := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hhi_nat)
    · exact Nat.le_log_of_pow_le (by norm_num) hlo_nat
  simp [oscStepExp_def, not_lt.mpr hk0, hlog]

lemma oscStepExp_eq_two_of_Ico {m : ℕ} {k : ℤ}
    (hlo : (2 ^ (2 * m + 1) : ℤ) ≤ k) (hhi : k < (2 ^ (2 * m + 2) : ℤ)) :
    oscStepExp k = 2 := by
  have hk0 : 0 ≤ k := le_trans (by positivity) hlo
  have hlo_nat : 2 ^ (2 * m + 1) ≤ k.toNat := by
    have hlo' : ((2 ^ (2 * m + 1) : ℕ) : ℤ) ≤ k := by exact_mod_cast hlo
    omega
  have hhi_nat : k.toNat < 2 ^ (2 * m + 2) := by
    have hhi' : k < ((2 ^ (2 * m + 2) : ℕ) : ℤ) := by exact_mod_cast hhi
    omega
  have hk_ne : k.toNat ≠ 0 := by
    have hpos2 : 0 < 2 ^ (2 * m + 1) := by positivity
    omega
  have hlog : Nat.log 2 k.toNat = 2 * m + 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hk_ne hhi_nat)
    · exact Nat.le_log_of_pow_le (by norm_num) hlo_nat
  simp [oscStepExp_def, not_lt.mpr hk0, hlog]

/-- Cumulative sum of `oscStepExp` normalized by `oscSumExp 0 = 0`. -/
def oscSumExp (k : ℤ) : ℝ :=
  if 0 ≤ k then ∑ i ∈ Finset.range k.toNat, oscStepExp (i : ℤ) else (k : ℝ)

lemma oscSumExp_def (k : ℤ) :
    oscSumExp k = if 0 ≤ k then ∑ i ∈ Finset.range k.toNat, oscStepExp (i : ℤ) else (k : ℝ) := rfl

@[simp, grind =] lemma oscSumExp_zero : oscSumExp 0 = 0 := by simp [oscSumExp_def]

lemma oscSumExp_add_one (k : ℤ) : oscSumExp (k + 1) = oscSumExp k + oscStepExp k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hstep : oscStepExp k = 1 := by rw [oscStepExp_def, ite_eq_left hk]
    rw [hstep]
    by_cases hk1 : k = -1
    · subst hk1; simp [oscSumExp_def]
    · have hk_lt : k + 1 < 0 := by omega
      rw [oscSumExp_def, ite_eq_right (not_le.mpr hk_lt),
        oscSumExp_def, ite_eq_right (not_le.mpr hk)]
      push_cast
      ring
  · simp [oscSumExp_def, oscStepExp_def]
  · have hk0 : 0 ≤ k := hk.le
    have hk1 : 0 ≤ k + 1 := by omega
    have htoNat : (k + 1).toNat = k.toNat + 1 := by omega
    rw [oscSumExp_def, ite_eq_left hk1,
      oscSumExp_def, ite_eq_left hk0, htoNat, Finset.sum_range_succ]
    congr 2
    omega

lemma oscSumExp_sub_eq_sum {n k : ℤ} (hnk : n ≤ k) :
    oscSumExp k - oscSumExp n = ∑ i ∈ Finset.range (k - n).toNat, oscStepExp (n + (i : ℤ)) := by
  obtain ⟨d, rfl⟩ := Int.exists_add_of_le hnk
  have hd : (n + (d : ℤ) - n).toNat = d := by omega
  rw [hd]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, ← add_assoc, oscSumExp_add_one, Finset.sum_range_succ,
      add_sub_right_comm, ih (by omega) (by omega)]

lemma oscSumExp_sub_ge {n k : ℤ} (hnk : n ≤ k) :
    (k - n : ℝ) ≤ oscSumExp k - oscSumExp n := by
  rw [oscSumExp_sub_eq_sum hnk]
  have hsum : ∑ _i ∈ Finset.range (k - n).toNat, (1 : ℝ) ≤
      ∑ i ∈ Finset.range (k - n).toNat, oscStepExp (n + (i : ℤ)) :=
    Finset.sum_le_sum fun i _ ↦ one_le_oscStepExp _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have hcast : ((k - n).toNat : ℝ) = (k - n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  linarith

lemma oscSumExp_sub_le {n k : ℤ} (hnk : n ≤ k) :
    oscSumExp k - oscSumExp n ≤ 2 * (k - n : ℝ) := by
  rw [oscSumExp_sub_eq_sum hnk]
  have hsum : ∑ i ∈ Finset.range (k - n).toNat, oscStepExp (n + (i : ℤ)) ≤
      ∑ _i ∈ Finset.range (k - n).toNat, (2 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ oscStepExp_le_two _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hcast : ((k - n).toNat : ℝ) = (k - n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  linarith

lemma oscSumExp_sub_even_block (m : ℕ) :
    oscSumExp (2 ^ (2 * m + 1) : ℤ) - oscSumExp (2 ^ (2 * m) : ℤ) = (2 ^ (2 * m) : ℝ) := by
  have hle : (2 ^ (2 * m) : ℤ) ≤ (2 ^ (2 * m + 1) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [oscSumExp_sub_eq_sum hle]
  have hdiff : ((2 ^ (2 * m + 1) : ℤ) - (2 ^ (2 * m) : ℤ)).toNat = 2 ^ (2 * m) := by
    have hsub : (2 : ℤ) ^ (2 * m + 1) - (2 : ℤ) ^ (2 * m) = ((2 ^ (2 * m) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hsub, Int.toNat_natCast]
  rw [hdiff]
  have hsum : ∑ i ∈ Finset.range (2 ^ (2 * m)), oscStepExp ((2 ^ (2 * m) : ℤ) + (i : ℤ)) =
      ∑ _i ∈ Finset.range (2 ^ (2 * m)), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦
      oscStepExp_eq_one_of_Ico (le_add_of_nonneg_right (Nat.cast_nonneg i)) ?_
    have hi' : (i : ℤ) < ((2 ^ (2 * m) : ℕ) : ℤ) := by exact_mod_cast Finset.mem_range.mp hi
    push_cast at hi' ⊢
    have hpow : (2 : ℤ) ^ (2 * m + 1) = (2 : ℤ) ^ (2 * m) + (2 : ℤ) ^ (2 * m) := by ring
    linarith
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow,
    Nat.cast_ofNat]

lemma oscSumExp_sub_odd_block (m : ℕ) :
    oscSumExp (2 ^ (2 * m + 2) : ℤ) - oscSumExp (2 ^ (2 * m + 1) : ℤ) =
      2 * (2 ^ (2 * m + 1) : ℝ) := by
  have hle : (2 ^ (2 * m + 1) : ℤ) ≤ (2 ^ (2 * m + 2) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [oscSumExp_sub_eq_sum hle]
  have hdiff : ((2 ^ (2 * m + 2) : ℤ) - (2 ^ (2 * m + 1) : ℤ)).toNat = 2 ^ (2 * m + 1) := by
    have hsub : (2 : ℤ) ^ (2 * m + 2) - (2 : ℤ) ^ (2 * m + 1) = ((2 ^ (2 * m + 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hsub, Int.toNat_natCast]
  rw [hdiff]
  have hsum : ∑ i ∈ Finset.range (2 ^ (2 * m + 1)), oscStepExp ((2 ^ (2 * m + 1) : ℤ) + (i : ℤ)) =
      ∑ _i ∈ Finset.range (2 ^ (2 * m + 1)), (2 : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦
      oscStepExp_eq_two_of_Ico (le_add_of_nonneg_right (Nat.cast_nonneg i)) ?_
    have hi' : (i : ℤ) < ((2 ^ (2 * m + 1) : ℕ) : ℤ) := by
      exact_mod_cast Finset.mem_range.mp hi
    push_cast at hi' ⊢
    have hpow : (2 : ℤ) ^ (2 * m + 2) = (2 : ℤ) ^ (2 * m + 1) + (2 : ℤ) ^ (2 * m + 1) := by ring
    linarith
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Piecewise-exponential oscillating discrete growth rate `ω k = exp (oscSumExp k)`. -/
noncomputable def oscExpZRate (k : ℤ) : ℝ := Real.exp (oscSumExp k)

lemma oscExpZRate_def (k : ℤ) : oscExpZRate k = Real.exp (oscSumExp k) := rfl

lemma oscExpZRate_div (k n : ℤ) :
    oscExpZRate k / oscExpZRate n = Real.exp (oscSumExp k - oscSumExp n) := by
  rw [oscExpZRate_def, oscExpZRate_def, ← Real.exp_sub]

/-- `oscExpZRate` is a two-sided discrete growth rate on `ℤ`. -/
theorem isTwoSidedDiscreteGrowthRate_oscExpZRate :
    IsTwoSidedDiscreteGrowthRate oscExpZRate := by
  refine ⟨fun k ↦ Real.exp_pos _, by simp [oscExpZRate_def], fun m n hmn ↦ ?_, ?_, ?_⟩
  · rw [oscExpZRate_def, oscExpZRate_def, Real.exp_le_exp]
    have hge := oscSumExp_sub_ge hmn
    have h0 : (0 : ℝ) ≤ (n - m : ℝ) := by exact_mod_cast Int.sub_nonneg_of_le hmn
    linarith
  · refine tendsto_atTop_mono (fun k : ℤ ↦ ?_)
      isTwoSidedDiscreteGrowthRate_discreteExpZRate.tendsto_atTop
    rcases le_total 0 k with hk | hk
    · rw [discreteExpZRate_apply, oscExpZRate_def, Real.exp_le_exp]
      have hge := oscSumExp_sub_ge hk
      simp only [oscSumExp_zero, sub_zero, Int.cast_zero] at hge
      exact hge
    · rcases hk.eq_or_lt with rfl | hlt
      · simp [oscExpZRate_def, discreteExpZRate_apply]
      · rw [discreteExpZRate_apply, oscExpZRate_def, oscSumExp_def,
          ite_eq_right (not_le.mpr hlt)]
  · refine isTwoSidedDiscreteGrowthRate_discreteExpZRate.tendsto_atBot.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℤ)] with k hk
    rcases hk.eq_or_lt with rfl | hlt
    · simp [oscExpZRate_def, discreteExpZRate_apply]
    · rw [oscExpZRate_def, discreteExpZRate_apply, oscSumExp_def,
        ite_eq_right (not_le.mpr hlt)]

/-- `discreteExpZRate` and `oscExpZRate` are strongly equivalent (`exp ≈ ω`). -/
theorem isDiscreteEquiv_exp_oscExpZRate :
    IsDiscreteEquiv discreteExpZRate oscExpZRate := by
  have he := isTwoSidedDiscreteGrowthRate_discreteExpZRate
  have hω := isTwoSidedDiscreteGrowthRate_oscExpZRate
  have h2 : IsDiscreteAlmostFaster discreteExpZRate oscExpZRate := fun α' hα' ↦
    ⟨1, 2 * α', le_rfl, by linarith, fun k n hnk ↦ by
      rw [one_mul, oscExpZRate_div, discreteExpZRate_apply, discreteExpZRate_apply,
        ← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.exp_le_exp]
      have hle := oscSumExp_sub_le hnk
      have hmul : (oscSumExp k - oscSumExp n) * α' ≥ (2 * ((k : ℝ) - (n : ℝ))) * α' :=
        mul_le_mul_of_nonpos_right hle hα'.le
      linarith⟩
  have h3 : IsDiscreteAlmostFaster oscExpZRate discreteExpZRate := fun α' hα' ↦
    ⟨1, α', le_rfl, hα', fun k n hnk ↦ by
      rw [one_mul, oscExpZRate_div, discreteExpZRate_apply, discreteExpZRate_apply,
        ← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_right (oscSumExp_sub_ge hnk) hα'.le⟩
  have h1 : IsDiscreteAlmostSlower discreteExpZRate oscExpZRate :=
    (isDiscreteAlmostSlower_iff_almostFaster hω.pos he.pos).mpr h3
  have h4 : IsDiscreteAlmostSlower oscExpZRate discreteExpZRate :=
    (isDiscreteAlmostSlower_iff_almostFaster he.pos hω.pos).mpr h2
  exact ⟨h1, h4, h2, h3⟩

/-- Invertible diagonal step automorphism `A(k)(x, y) = (exp(r(k)) x, exp(2 r(k)) y)` on `ℝ × ℝ`. -/
noncomputable def oscDiagStep (k : ℤ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (Real.exp (oscStepExp k) * p.1, Real.exp (2 * oscStepExp k) * p.2)
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' c p := by ext <;> simp <;> ring
  invFun p := (Real.exp (-oscStepExp k) * p.1, Real.exp (-(2 * oscStepExp k)) * p.2)
  left_inv p := by
    ext <;> simp [← mul_assoc, ← Real.exp_add]
  right_inv p := by
    ext <;> simp [← mul_assoc, ← Real.exp_add]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =] lemma oscDiagStep_apply (k : ℤ) (p : ℝ × ℝ) :
    oscDiagStep k p = (Real.exp (oscStepExp k) * p.1, Real.exp (2 * oscStepExp k) * p.2) := rfl

@[simp, grind =] lemma oscDiagStep_symm_apply (k : ℤ) (p : ℝ × ℝ) :
    (oscDiagStep k).symm p =
      (Real.exp (-oscStepExp k) * p.1, Real.exp (-(2 * oscStepExp k)) * p.2) := rfl

/-- Evolution operator of `oscDiagStep` on `ℝ × ℝ`. -/
noncomputable def oscDiagEvol : ℤ → ℤ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  fun k n ↦ (discreteZEvol oscDiagStep k n : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))

lemma oscDiagEvol_def (k n : ℤ) :
    oscDiagEvol k n = (discreteZEvol oscDiagStep k n : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := rfl

lemma oscDiagEvol_apply (k n : ℤ) (p : ℝ × ℝ) :
    oscDiagEvol k n p =
      (Real.exp (oscSumExp k - oscSumExp n) * p.1,
       Real.exp (2 * (oscSumExp k - oscSumExp n)) * p.2) := by
  have hge : ∀ a b : ℤ, a ≤ b → ∀ q : ℝ × ℝ, oscDiagEvol b a q =
      (Real.exp (oscSumExp b - oscSumExp a) * q.1,
       Real.exp (2 * (oscSumExp b - oscSumExp a)) * q.2) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Int.exists_add_of_le hab
    induction d with
    | zero =>
      intro q
      simp [oscDiagEvol_def, discreteZEvol_self]
    | succ d ih =>
      intro q
      have hab' : a ≤ a + (d : ℤ) := by omega
      have hsucc : oscDiagEvol (a + (d : ℤ) + 1) a q =
          oscDiagStep (a + (d : ℤ)) (oscDiagEvol (a + (d : ℤ)) a q) := by
        have hcomp := (isInvertibleDiscreteZEvol_discreteZEvol oscDiagStep).comp_apply
          (a + (d : ℤ) + 1) (a + (d : ℤ)) a q
        have hle1 : a + (d : ℤ) ≤ a + (d : ℤ) + 1 := by omega
        have hsub1 : (a + (d : ℤ) + 1 - (a + (d : ℤ))).toNat = 1 := by omega
        have hstep1 : discreteZEvol oscDiagStep (a + (d : ℤ) + 1) (a + (d : ℤ))
            (oscDiagEvol (a + (d : ℤ)) a q) =
            oscDiagStep (a + (d : ℤ)) (oscDiagEvol (a + (d : ℤ)) a q) := by
          rw [discreteZEvol_def, ite_eq_left hle1, hsub1]
          simp [discreteZEvolAux_succ, discreteZEvolAux_zero]
        rw [oscDiagEvol_def, ← hcomp]
        exact hstep1
      rw [Nat.cast_succ, ← add_assoc, hsucc, ih hab' q, oscDiagStep_apply, oscSumExp_add_one]
      ext <;> simp only [← mul_assoc, ← Real.exp_add] <;> congr 2 <;> ring
  rcases le_total n k with hnk | hkn
  · exact hge n k hnk p
  · set q : ℝ × ℝ :=
      (Real.exp (oscSumExp k - oscSumExp n) * p.1,
       Real.exp (2 * (oscSumExp k - oscSumExp n)) * p.2)
    have hq : oscDiagEvol n k q = p := by
      rw [hge k n hkn q]
      ext <;> dsimp [q] <;> rw [← mul_assoc, ← Real.exp_add]
      · have : oscSumExp n - oscSumExp k + (oscSumExp k - oscSumExp n) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      · have : 2 * (oscSumExp n - oscSumExp k) + 2 * (oscSumExp k - oscSumExp n) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
    rw [← hq]
    exact (isInvertibleDiscreteZEvol_discreteZEvol oscDiagStep).comp_symm_apply k n q

/-- Rank-1 coordinate projector `(x, y) ↦ (x, 0)` on `ℝ × ℝ`. -/
noncomputable def fstProj2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp, grind =] lemma fstProj2D_apply (p : ℝ × ℝ) : fstProj2D p = (p.1, 0) := rfl

lemma fstProj2D_ne_zero : fstProj2D ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun f ↦ (f (1, 0)).1) h
  simp at h1

lemma fstProj2D_ne_id : fstProj2D ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ) := fun h ↦ by
  have h1 := congrArg (fun f ↦ (f (0, 1)).2) h
  simp at h1

private lemma prod_norm_le_max_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℝ × ℝ) :
    ‖(a * p.1, b * p.2)‖ ≤ max a b * ‖p‖ := by
  simp only [Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact max_le
    (mul_le_mul (le_max_left a b) (le_max_left |p.1| |p.2|) (abs_nonneg _) (le_max_of_le_left ha))
    (mul_le_mul (le_max_right a b) (le_max_right |p.1| |p.2|) (abs_nonneg _)
      (le_max_of_le_left ha))

private lemma prod_norm_ge_min_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℝ × ℝ) :
    min a b * ‖p‖ ≤ ‖(a * p.1, b * p.2)‖ := by
  simp only [Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb,
    mul_max_of_nonneg _ _ (le_min ha hb)]
  exact max_le_max
    (mul_le_mul_of_nonneg_right (min_le_left a b) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right a b) (abs_nonneg _))

private lemma tendsto_oscExpZRate_rpow_atTop {α : ℝ} (hα : α < 0) :
    Tendsto (fun k : ℤ ↦ oscExpZRate k ^ α) atTop (𝓝 0) := by
  simpa [Function.comp_def, neg_neg] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp
      isTwoSidedDiscreteGrowthRate_oscExpZRate.2.2.2.1

private lemma tendsto_oscExpZRate_rpow_atBot {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k : ℤ ↦ oscExpZRate k ^ β) atBot (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ β) 0 :=
    (Real.continuous_rpow_const hβ.le).continuousAt
  have h0 : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ.ne'
  simpa [Function.comp_def, h0] using
    hcont.tendsto.comp isTwoSidedDiscreteGrowthRate_oscExpZRate.2.2.2.2

private lemma tendsto_exp_mul_two_pow {c : ℝ} (hc : c < 0) :
    Tendsto (fun m : ℕ ↦ Real.exp (c * ((2 ^ m : ℕ) : ℝ))) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ ↦ ((2 ^ m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hc hpow)

/-- With respect to `oscExpZRate`, `oscDiagEvol` has spectrum `{1, 2}` and canonical resolvent
projector `fstProj2D` throughout the middle spectral gap `(1, 2)`. -/
theorem discreteZSpectrum_oscDiagEvol_osc :
    discreteZSpectrum oscDiagEvol oscExpZRate = {(1 : EReal), (2 : EReal)} ∧
      discreteZResolventProj oscDiagEvol oscExpZRate ((3 / 2 : ℝ) : EReal) = fun _ ↦ fstProj2D := by
  have hω := isTwoSidedDiscreteGrowthRate_oscExpZRate
  have hw_apply : ∀ γ : ℝ, ∀ k n : ℤ, ∀ p : ℝ × ℝ,
      discreteZWeightedEvol oscDiagEvol oscExpZRate γ k n p =
        ((oscExpZRate k / oscExpZRate n) ^ (1 - γ) * p.1,
         (oscExpZRate k / oscExpZRate n) ^ (2 - γ) * p.2) := by
    intro γ k n p
    rw [discreteZWeightedEvol_apply, oscDiagEvol_apply, oscExpZRate_div, Prod.smul_mk,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc]
    simp only [← Real.exp_mul, ← Real.exp_add]
    ext <;> dsimp <;> congr 2 <;> ring
  have hlt1 : ∀ γ : ℝ, γ < 1 → γ ∈ discreteZFiniteResolvent oscDiagEvol oscExpZRate := by
    intro γ hγ
    refine mem_discreteZFiniteResolvent_iff.mpr ⟨fun _ ↦ 0, 1, -1, 1 - γ,
      hasDiscreteZMuDichotomyWith_zero hω le_rfl (sub_pos.mpr hγ) fun k n hkn ↦ ?_⟩
    rw [one_mul, ContinuousLinearMap.opNorm_le_iff (Real.rpow_nonneg (hω.div_pos k n).le _)]
    intro p
    rw [hw_apply]
    have hle1 : (oscExpZRate k / oscExpZRate n) ^ (2 - γ) ≤
        (oscExpZRate k / oscExpZRate n) ^ (1 - γ) :=
      Real.rpow_le_rpow_of_exponent_ge (hω.div_pos k n) (hω.div_le_one hkn) (by linarith)
    exact (prod_norm_le_max_mul (Real.rpow_nonneg (hω.div_pos k n).le _)
      (Real.rpow_nonneg (hω.div_pos k n).le _) p).trans_eq (by rw [max_eq_left hle1])
  have hgt2 : ∀ γ : ℝ, 2 < γ → γ ∈ discreteZFiniteResolvent oscDiagEvol oscExpZRate := by
    intro γ hγ
    refine mem_discreteZFiniteResolvent_iff.mpr ⟨fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ), 1,
      2 - γ, 1, hasDiscreteZMuDichotomyWith_id hω le_rfl (sub_neg.mpr hγ) fun k n hnk ↦ ?_⟩
    rw [one_mul, ContinuousLinearMap.opNorm_le_iff (Real.rpow_nonneg (hω.div_pos k n).le _)]
    intro p
    rw [hw_apply]
    have hle1 : (oscExpZRate k / oscExpZRate n) ^ (1 - γ) ≤
        (oscExpZRate k / oscExpZRate n) ^ (2 - γ) :=
      Real.rpow_le_rpow_of_exponent_le (hω.one_le_div hnk) (by linarith)
    exact (prod_norm_le_max_mul (Real.rpow_nonneg (hω.div_pos k n).le _)
      (Real.rpow_nonneg (hω.div_pos k n).le _) p).trans_eq (by rw [max_eq_right hle1])
  have hmid_hd : ∀ {γ : ℝ}, 1 < γ → γ < 2 →
      HasDiscreteZMuDichotomyWith (discreteZWeightedEvol oscDiagEvol oscExpZRate γ)
        (fun _ ↦ fstProj2D) oscExpZRate 1 (1 - γ) (2 - γ) := by
    intro γ h1 h2
    refine hasDiscreteZMuDichotomyWith_iff.mpr
      ⟨le_rfl, sub_neg.mpr h1, sub_pos.mpr h2, fun _ ↦ ?_, fun k n ↦ ?_, fun k n hnk ↦ ?_,
       fun k n hkn ↦ ?_⟩
    · ext <;> simp
    · ext <;> simp [hw_apply]
    · rw [one_mul, ContinuousLinearMap.opNorm_le_iff (Real.rpow_nonneg (hω.div_pos k n).le _)]
      intro p
      have hnn := Real.rpow_nonneg (hω.div_pos k n).le (1 - γ)
      simp only [ContinuousLinearMap.comp_apply, fstProj2D_apply, hw_apply, mul_zero,
        Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact max_le
        (mul_le_mul_of_nonneg_left (le_max_left |p.1| |p.2|) hnn)
        (mul_nonneg hnn (le_max_of_le_left (abs_nonneg p.1)))
    · rw [one_mul, ContinuousLinearMap.opNorm_le_iff (Real.rpow_nonneg (hω.div_pos k n).le _)]
      intro p
      have hsub_apply : (ContinuousLinearMap.id ℝ (ℝ × ℝ) - fstProj2D) p = (0, p.2) := by
        ext <;> simp
      have hnn := Real.rpow_nonneg (hω.div_pos k n).le (2 - γ)
      simp only [ContinuousLinearMap.comp_apply, hsub_apply, hw_apply, mul_zero,
        Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact max_le
        (mul_nonneg hnn (le_max_of_le_left (abs_nonneg p.1)))
        (mul_le_mul_of_nonneg_left (le_max_right |p.1| |p.2|) hnn)
  have h1_mem : ((1 : ℝ) : EReal) ∈ discreteZSpectrum oscDiagEvol oscExpZRate := by
    rw [mem_discreteZSpectrum_iff, not_iff_not.mpr (hasDiscreteZExtendedDichotomy_coe_iff)]
    rintro ⟨P, K, α, β, hd⟩
    rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, _, _, hfwd, hbwd⟩
    have hp1_zero : (P 0 (1, 0)).1 = 0 := by
      by_contra hne
      have hpos1 : 0 < |(P 0 (1, 0)).1| := abs_pos.mpr hne
      have ht1 : Tendsto (fun k : ℤ ↦ K * (oscExpZRate k / oscExpZRate 0) ^ α) atTop (𝓝 0) := by
        simpa [hω.2.1, div_one] using (tendsto_oscExpZRate_rpow_atTop hα).const_mul K
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds hpos1))
      set M : ℤ := max 0 N
      have hnorm : |(P 0 (1, 0)).1| ≤ ‖discreteZWeightedEvol oscDiagEvol oscExpZRate 1 M 0
          (P 0 (1, 0))‖ := by
        rw [hw_apply, sub_self, Real.rpow_zero, one_mul, Prod.norm_def, Real.norm_eq_abs]
        exact le_max_left _ _
      have hle := hnorm.trans ((ContinuousLinearMap.le_opNorm
          (discreteZWeightedEvol oscDiagEvol oscExpZRate 1 M 0 ∘SL P 0) (1, 0)).trans
        (mul_le_mul_of_nonneg_right (hfwd M 0 (le_max_left 0 N)) (norm_nonneg _)))
      have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [he1, mul_one] at hle
      linarith [hN M (le_max_right 0 N)]
    have hq1_zero : ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)).1 = 0 := by
      by_contra hne
      have hpos1 : 0 < |((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)).1| := abs_pos.mpr hne
      have ht1 : Tendsto (fun k : ℤ ↦ K * (oscExpZRate k / oscExpZRate 0) ^ β) atBot (𝓝 0) := by
        simpa [hω.2.1, div_one] using (tendsto_oscExpZRate_rpow_atBot hβ).const_mul K
      obtain ⟨N, hN⟩ := eventually_atBot.mp (ht1.eventually (gt_mem_nhds hpos1))
      set M : ℤ := min 0 N
      have hnorm : |((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)).1| ≤
          ‖discreteZWeightedEvol oscDiagEvol oscExpZRate 1 M 0
            ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0))‖ := by
        rw [hw_apply, sub_self, Real.rpow_zero, one_mul, Prod.norm_def, Real.norm_eq_abs]
        exact le_max_left _ _
      have hle := hnorm.trans ((ContinuousLinearMap.le_opNorm
          (discreteZWeightedEvol oscDiagEvol oscExpZRate 1 M 0 ∘SL
            (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0)) (1, 0)).trans
        (mul_le_mul_of_nonneg_right (hbwd M 0 (min_le_left 0 N)) (norm_nonneg _)))
      have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [he1, mul_one] at hle
      linarith [hN M (min_le_right 0 N)]
    have h1_eq : (1 : ℝ) = 0 := by
      have h := congrArg Prod.fst
        (show P 0 (1, 0) + (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0) = (1, 0) by
          ext <;> simp)
      dsimp at h
      linarith
    norm_num at h1_eq
  have h2_mem : ((2 : ℝ) : EReal) ∈ discreteZSpectrum oscDiagEvol oscExpZRate := by
    rw [mem_discreteZSpectrum_iff, not_iff_not.mpr (hasDiscreteZExtendedDichotomy_coe_iff)]
    rintro ⟨P, K, α, β, hd⟩
    rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, _, _, hfwd, hbwd⟩
    have hp2_zero : (P 0 (0, 1)).2 = 0 := by
      by_contra hne
      have hpos2 : 0 < |(P 0 (0, 1)).2| := abs_pos.mpr hne
      have ht1 : Tendsto (fun k : ℤ ↦ K * (oscExpZRate k / oscExpZRate 0) ^ α) atTop (𝓝 0) := by
        simpa [hω.2.1, div_one] using (tendsto_oscExpZRate_rpow_atTop hα).const_mul K
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds hpos2))
      set M : ℤ := max 0 N
      have hnorm : |(P 0 (0, 1)).2| ≤ ‖discreteZWeightedEvol oscDiagEvol oscExpZRate 2 M 0
          (P 0 (0, 1))‖ := by
        rw [hw_apply, sub_self, Real.rpow_zero, one_mul, Prod.norm_def, Real.norm_eq_abs]
        exact le_max_right _ _
      have hle := hnorm.trans ((ContinuousLinearMap.le_opNorm
          (discreteZWeightedEvol oscDiagEvol oscExpZRate 2 M 0 ∘SL P 0) (0, 1)).trans
        (mul_le_mul_of_nonneg_right (hfwd M 0 (le_max_left 0 N)) (norm_nonneg _)))
      have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [he2, mul_one] at hle
      linarith [hN M (le_max_right 0 N)]
    have hq2_zero : ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (0, 1)).2 = 0 := by
      by_contra hne
      have hpos2 : 0 < |((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (0, 1)).2| := abs_pos.mpr hne
      have ht1 : Tendsto (fun k : ℤ ↦ K * (oscExpZRate k / oscExpZRate 0) ^ β) atBot (𝓝 0) := by
        simpa [hω.2.1, div_one] using (tendsto_oscExpZRate_rpow_atBot hβ).const_mul K
      obtain ⟨N, hN⟩ := eventually_atBot.mp (ht1.eventually (gt_mem_nhds hpos2))
      set M : ℤ := min 0 N
      have hnorm : |((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (0, 1)).2| ≤
          ‖discreteZWeightedEvol oscDiagEvol oscExpZRate 2 M 0
            ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (0, 1))‖ := by
        rw [hw_apply, sub_self, Real.rpow_zero, one_mul, Prod.norm_def, Real.norm_eq_abs]
        exact le_max_right _ _
      have hle := hnorm.trans ((ContinuousLinearMap.le_opNorm
          (discreteZWeightedEvol oscDiagEvol oscExpZRate 2 M 0 ∘SL
            (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0)) (0, 1)).trans
        (mul_le_mul_of_nonneg_right (hbwd M 0 (min_le_left 0 N)) (norm_nonneg _)))
      have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [he2, mul_one] at hle
      linarith [hN M (min_le_right 0 N)]
    have h1_eq : (1 : ℝ) = 0 := by
      have h := congrArg Prod.snd
        (show P 0 (0, 1) + (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (0, 1) = (0, 1) by
          ext <;> simp)
      dsimp at h
      linarith
    norm_num at h1_eq
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hx
      cases x with
      | bot =>
        exfalso
        apply hx
        refine mem_discreteZResolvent_iff.mpr (hasDiscreteZExtendedDichotomy_bot_iff.mpr
          ⟨0, 1, -1, 1, hasDiscreteZMuDichotomyWith_zero hω le_rfl one_pos fun k n hkn ↦ ?_⟩)
        rw [one_mul, ContinuousLinearMap.opNorm_le_iff (Real.rpow_nonneg (hω.div_pos k n).le _)]
        intro p
        rw [hw_apply]
        have hle1 : (oscExpZRate k / oscExpZRate n) ^ (2 - (0 : ℝ)) ≤
            (oscExpZRate k / oscExpZRate n) ^ (1 - (0 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (hω.div_pos k n) (hω.div_le_one hkn) (by norm_num)
        simp only [sub_zero, Real.rpow_one] at hle1 ⊢
        exact (prod_norm_le_max_mul (hω.div_pos k n).le
          (Real.rpow_nonneg (hω.div_pos k n).le _) p).trans_eq
          (by rw [max_eq_left hle1])
      | top =>
        exfalso
        apply hx
        refine mem_discreteZResolvent_iff.mpr (hasDiscreteZExtendedDichotomy_top_iff.mpr
          ⟨3, 1, -1, 1, hasDiscreteZMuDichotomyWith_id hω le_rfl (by norm_num : (-1 : ℝ) < 0)
            fun k n hnk ↦ ?_⟩)
        rw [one_mul, ContinuousLinearMap.opNorm_le_iff (Real.rpow_nonneg (hω.div_pos k n).le _)]
        intro p
        rw [hw_apply]
        have hle1 : (oscExpZRate k / oscExpZRate n) ^ ((1 : ℝ) - 3) ≤
            (oscExpZRate k / oscExpZRate n) ^ ((2 : ℝ) - 3) :=
          Real.rpow_le_rpow_of_exponent_le (hω.one_le_div hnk) (by norm_num)
        have hle2 : (oscExpZRate k / oscExpZRate n) ^ ((2 : ℝ) - 3) ≤
            (oscExpZRate k / oscExpZRate n) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (hω.one_le_div hnk) (by norm_num)
        exact (prod_norm_le_max_mul (Real.rpow_nonneg (hω.div_pos k n).le _)
          (Real.rpow_nonneg (hω.div_pos k n).le _) p).trans
          (mul_le_mul_of_nonneg_right (max_le (hle1.trans hle2) hle2) (norm_nonneg _))
      | coe r =>
        by_contra hne
        push Not at hne
        apply hx
        change r ∈ discreteZFiniteResolvent oscDiagEvol oscExpZRate
        rcases lt_trichotomy r 1 with hr1 | rfl | hr1
        · exact hlt1 r hr1
        · exact absurd rfl hne.1
        · rcases lt_trichotomy r 2 with hr2 | rfl | hr2
          · exact mem_discreteZFiniteResolvent_iff.mpr ⟨_, _, _, _, hmid_hd hr1 hr2⟩
          · exact absurd rfl hne.2
          · exact hgt2 r hr2
    · rintro (rfl | rfl)
      · exact h1_mem
      · exact h2_mem
  · exact discreteZResolventProj_coe_eq_of_dichotomy
      (isInvertibleDiscreteZEvol_discreteZEvol _) hω
      (hmid_hd (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2))

/-- With respect to `discreteExpZRate`, `oscDiagEvol` has spectrum `[1, 4]` and every resolvent
projector on `ρ_{expD}` is either `0` or `Id` (never `fstProj2D`). -/
theorem discreteZSpectrum_oscDiagEvol_exp :
    discreteZSpectrum oscDiagEvol discreteExpZRate = Icc (1 : EReal) (4 : EReal) ∧
      ∀ γ ∈ discreteZResolvent oscDiagEvol discreteExpZRate,
        discreteZResolventProj oscDiagEvol discreteExpZRate γ = 0 ∨
          discreteZResolventProj oscDiagEvol discreteExpZRate γ =
            fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have he := isTwoSidedDiscreteGrowthRate_discreteExpZRate
  have hinv := isInvertibleDiscreteZEvol_discreteZEvol oscDiagStep
  have hw_apply : ∀ γ : ℝ, ∀ k n : ℤ, ∀ p : ℝ × ℝ,
      discreteZWeightedEvol oscDiagEvol discreteExpZRate γ k n p =
        (Real.exp (oscSumExp k - oscSumExp n - γ * ((k : ℝ) - (n : ℝ))) * p.1,
         Real.exp (2 * (oscSumExp k - oscSumExp n) - γ * ((k : ℝ) - (n : ℝ))) * p.2) := by
    intro γ k n p
    rw [discreteZWeightedEvol_apply, oscDiagEvol_apply, discreteExpZRate_apply,
      discreteExpZRate_apply, ← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, Prod.smul_mk, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc,
      ← Real.exp_add, ← Real.exp_add]
    ext <;> dsimp <;> congr 2 <;> ring
  have hlt1_hd : ∀ {γ : ℝ}, γ < 1 →
      HasDiscreteZMuDichotomyWith (discreteZWeightedEvol oscDiagEvol discreteExpZRate γ)
        0 discreteExpZRate 1 (-1) (1 - γ) := by
    intro γ hγ
    refine hasDiscreteZMuDichotomyWith_zero he le_rfl (sub_pos.mpr hγ) fun k n hkn ↦ ?_
    rw [one_mul, ContinuousLinearMap.opNorm_le_iff (Real.rpow_nonneg (he.div_pos k n).le _)]
    intro p
    rw [hw_apply, discreteExpZRate_apply, discreteExpZRate_apply, ← Real.exp_sub,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have hsub_le : oscSumExp k - oscSumExp n ≤ (k : ℝ) - (n : ℝ) := by
      have hge := oscSumExp_sub_ge hkn
      linarith
    have hkn_np : (k : ℝ) - (n : ℝ) ≤ 0 := by
      have : k - n ≤ 0 := by omega
      exact_mod_cast this
    have he1 : Real.exp (oscSumExp k - oscSumExp n - γ * ((k : ℝ) - (n : ℝ))) ≤
        Real.exp (((k : ℝ) - (n : ℝ)) * (1 - γ)) := by
      rw [Real.exp_le_exp]
      linarith
    have he2 : Real.exp (2 * (oscSumExp k - oscSumExp n) - γ * ((k : ℝ) - (n : ℝ))) ≤
        Real.exp (((k : ℝ) - (n : ℝ)) * (1 - γ)) := by
      rw [Real.exp_le_exp]
      linarith
    exact (prod_norm_le_max_mul (Real.exp_pos _).le (Real.exp_pos _).le p).trans
      (mul_le_mul_of_nonneg_right (max_le he1 he2) (norm_nonneg _))
  have hgt4_hd : ∀ {γ : ℝ}, 4 < γ →
      HasDiscreteZMuDichotomyWith (discreteZWeightedEvol oscDiagEvol discreteExpZRate γ)
        (fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ)) discreteExpZRate 1 (4 - γ) 1 := by
    intro γ hγ
    refine hasDiscreteZMuDichotomyWith_id he le_rfl (sub_neg.mpr hγ) fun k n hnk ↦ ?_
    rw [one_mul, ContinuousLinearMap.opNorm_le_iff (Real.rpow_nonneg (he.div_pos k n).le _)]
    intro p
    rw [hw_apply, discreteExpZRate_apply, discreteExpZRate_apply, ← Real.exp_sub,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have hsub_le := oscSumExp_sub_le hnk
    have hnk_nn : 0 ≤ (k : ℝ) - (n : ℝ) := by
      have : 0 ≤ k - n := by omega
      exact_mod_cast this
    have he1 : Real.exp (oscSumExp k - oscSumExp n - γ * ((k : ℝ) - (n : ℝ))) ≤
        Real.exp (((k : ℝ) - (n : ℝ)) * (4 - γ)) := by
      rw [Real.exp_le_exp]
      linarith
    have he2 : Real.exp (2 * (oscSumExp k - oscSumExp n) - γ * ((k : ℝ) - (n : ℝ))) ≤
        Real.exp (((k : ℝ) - (n : ℝ)) * (4 - γ)) := by
      rw [Real.exp_le_exp]
      linarith
    exact (prod_norm_le_max_mul (Real.exp_pos _).le (Real.exp_pos _).le p).trans
      (mul_le_mul_of_nonneg_right (max_le he1 he2) (norm_nonneg _))
  have hIcc_sub : Icc (1 : EReal) (4 : EReal) ⊆ discreteZSpectrum oscDiagEvol discreteExpZRate := by
    intro x hx
    cases x with
    | bot => exact absurd hx.1 (not_le.mpr (EReal.bot_lt_coe 1))
    | top => exact absurd hx.2 (not_le.mpr (EReal.coe_lt_top 4))
    | coe γ =>
      have hγ1 : 1 ≤ γ := EReal.coe_le_coe_iff.mp hx.1
      have hγ4 : γ ≤ 4 := EReal.coe_le_coe_iff.mp hx.2
      rw [mem_discreteZSpectrum_iff, not_iff_not.mpr (hasDiscreteZExtendedDichotomy_coe_iff)]
      rintro ⟨P, K, α, β, hd⟩
      rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, _, _, hfwd, hbwd⟩
      have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
      have h2m1 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
      have ht_fwd : Tendsto (fun m : ℕ ↦ K * Real.exp (α * ((2 ^ (2 * m + 1) : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using ((tendsto_exp_mul_two_pow hα).comp h2m1).const_mul K
      have ht_bwd : Tendsto (fun m : ℕ ↦ K * Real.exp (-β * ((2 ^ (2 * m) : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          ((tendsto_exp_mul_two_pow (neg_lt_zero.mpr hβ)).comp h2m).const_mul K
      obtain ⟨M₁, hM₁⟩ :=
        eventually_atTop.mp (ht_fwd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
      obtain ⟨M₂, hM₂⟩ :=
        eventually_atTop.mp (ht_bwd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
      set m : ℕ := max M₁ M₂
      set n₀ : ℤ := (2 ^ (2 * m + 1) : ℤ)
      have hn₀_def : n₀ = (2 ^ (2 * m + 1) : ℤ) := rfl
      have hfwd_bound : ∀ v : ℝ × ℝ,
          ‖discreteZWeightedEvol oscDiagEvol discreteExpZRate γ
            (2 ^ (2 * m + 2) : ℤ) n₀ (P n₀ v)‖ ≤
            K * Real.exp (α * ((2 ^ (2 * m + 1) : ℕ) : ℝ)) * ‖v‖ := by
        intro v
        have hle1 : n₀ ≤ (2 ^ (2 * m + 2) : ℤ) := by
          rw [hn₀_def]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
        have h1 : ‖discreteZWeightedEvol oscDiagEvol discreteExpZRate γ
            (2 ^ (2 * m + 2) : ℤ) n₀ (P n₀ v)‖ ≤
            K * (discreteExpZRate (2 ^ (2 * m + 2) : ℤ) / discreteExpZRate n₀) ^ α * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm
              (discreteZWeightedEvol oscDiagEvol discreteExpZRate γ
                (2 ^ (2 * m + 2) : ℤ) n₀ ∘SL P n₀) v).trans
            (mul_le_mul_of_nonneg_right (hfwd (2 ^ (2 * m + 2) : ℤ) n₀ hle1) (norm_nonneg _))
        rw [discreteExpZRate_apply, discreteExpZRate_apply, ← Real.exp_sub,
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h1
        refine h1.trans_eq ?_
        congr 3; rw [hn₀_def]; push_cast; ring
      have hbwd_bound : ∀ v : ℝ × ℝ,
          ‖discreteZWeightedEvol oscDiagEvol discreteExpZRate γ
            (2 ^ (2 * m) : ℤ) n₀ ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) v)‖ ≤
            K * Real.exp (-β * ((2 ^ (2 * m) : ℕ) : ℝ)) * ‖v‖ := by
        intro v
        have hle1 : (2 ^ (2 * m) : ℤ) ≤ n₀ := by
          rw [hn₀_def]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
        have h1 : ‖discreteZWeightedEvol oscDiagEvol discreteExpZRate γ
            (2 ^ (2 * m) : ℤ) n₀ ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) v)‖ ≤
            K * (discreteExpZRate (2 ^ (2 * m) : ℤ) / discreteExpZRate n₀) ^ β * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm
              (discreteZWeightedEvol oscDiagEvol discreteExpZRate γ
                (2 ^ (2 * m) : ℤ) n₀ ∘SL (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀)) v).trans
            (mul_le_mul_of_nonneg_right (hbwd (2 ^ (2 * m) : ℤ) n₀ hle1) (norm_nonneg _))
        rw [discreteExpZRate_apply, discreteExpZRate_apply, ← Real.exp_sub,
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h1
        refine h1.trans_eq ?_
        congr 3; rw [hn₀_def]; push_cast; ring
      rcases le_or_gt γ 2 with hγ2 | hγ2
      · have hodd_all : ∀ v : ℝ × ℝ,
            ‖v‖ ≤ ‖discreteZWeightedEvol oscDiagEvol discreteExpZRate γ
              (2 ^ (2 * m + 2) : ℤ) n₀ v‖ := by
          intro v
          rw [hn₀_def, hw_apply, oscSumExp_sub_odd_block]
          have hdiff : ((2 ^ (2 * m + 2) : ℤ) : ℝ) - ((2 ^ (2 * m + 1) : ℤ) : ℝ) =
              (2 ^ (2 * m + 1) : ℝ) := by
            push_cast; ring
          rw [hdiff]
          have hpow0 : 0 ≤ (2 ^ (2 * m + 1) : ℝ) := by positivity
          have h1 : 1 ≤ Real.exp (2 * (2 ^ (2 * m + 1) : ℝ) - γ * (2 ^ (2 * m + 1) : ℝ)) := by
            rw [Real.one_le_exp_iff]; nlinarith
          have h2 : 1 ≤ Real.exp (2 * (2 * (2 ^ (2 * m + 1) : ℝ)) - γ * (2 ^ (2 * m + 1) : ℝ)) := by
            rw [Real.one_le_exp_iff]; nlinarith
          calc ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
            _ ≤ min _ _ * ‖v‖ := mul_le_mul_of_nonneg_right (le_min h1 h2) (norm_nonneg _)
            _ ≤ _ := prod_norm_ge_min_mul (Real.exp_pos _).le (Real.exp_pos _).le v
        have heven_fst : ∀ v : ℝ × ℝ,
            |v.1| ≤ ‖discreteZWeightedEvol oscDiagEvol discreteExpZRate γ
              (2 ^ (2 * m) : ℤ) n₀ v‖ := by
          intro v
          rw [hn₀_def, hw_apply]
          have hsum_sub : oscSumExp (2 ^ (2 * m) : ℤ) - oscSumExp (2 ^ (2 * m + 1) : ℤ) =
              -(2 ^ (2 * m) : ℝ) := by
            linarith [oscSumExp_sub_even_block m]
          have hdiff : ((2 ^ (2 * m) : ℤ) : ℝ) - ((2 ^ (2 * m + 1) : ℤ) : ℝ) =
              -(2 ^ (2 * m) : ℝ) := by
            push_cast; ring
          rw [hsum_sub, hdiff]
          have hpow0 : 0 ≤ (2 ^ (2 * m) : ℝ) := by positivity
          have h1 : 1 ≤ Real.exp (-(2 ^ (2 * m) : ℝ) - γ * -(2 ^ (2 * m) : ℝ)) := by
            rw [Real.one_le_exp_iff]; nlinarith
          simp only [Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          calc |v.1| = 1 * |v.1| := (one_mul _).symm
            _ ≤ Real.exp (-(2 ^ (2 * m) : ℝ) - γ * -(2 ^ (2 * m) : ℝ)) * |v.1| :=
                mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ ≤ max _ _ := le_max_left _ _
        have hp1 : |(P n₀ (1, 0)).1| ≤ K * Real.exp (α * ((2 ^ (2 * m + 1) : ℕ) : ℝ)) := by
          have h1 : |(P n₀ (1, 0)).1| ≤ ‖P n₀ (1, 0)‖ := by
            simp [Prod.norm_def, Real.norm_eq_abs]
          have h2 := hfwd_bound (1, 0)
          have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [he1, mul_one] at h2
          exact h1.trans ((hodd_all (P n₀ (1, 0))).trans h2)
        have hq1 : |((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) (1, 0)).1| ≤
            K * Real.exp (-β * ((2 ^ (2 * m) : ℕ) : ℝ)) := by
          have h2 := hbwd_bound (1, 0)
          have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [he1, mul_one] at h2
          exact (heven_fst _).trans h2
        have hsum1 : (1 : ℝ) ≤ |(P n₀ (1, 0)).1| +
            |((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) (1, 0)).1| := by
          have h := congrArg Prod.fst
            (show P n₀ (1, 0) + (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) (1, 0) = (1, 0) by
              ext <;> simp)
          dsimp at h
          calc (1 : ℝ) = |(P n₀ (1, 0)).1 +
                ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) (1, 0)).1| := by
                rw [h]; norm_num
            _ ≤ _ := abs_add_le _ _
        linarith [hM₁ m (le_max_left M₁ M₂), hM₂ m (le_max_right M₁ M₂)]
      · have heven_all : ∀ v : ℝ × ℝ,
            ‖v‖ ≤ ‖discreteZWeightedEvol oscDiagEvol discreteExpZRate γ
              (2 ^ (2 * m) : ℤ) n₀ v‖ := by
          intro v
          rw [hn₀_def, hw_apply]
          have hsum_sub : oscSumExp (2 ^ (2 * m) : ℤ) - oscSumExp (2 ^ (2 * m + 1) : ℤ) =
              -(2 ^ (2 * m) : ℝ) := by
            linarith [oscSumExp_sub_even_block m]
          have hdiff : ((2 ^ (2 * m) : ℤ) : ℝ) - ((2 ^ (2 * m + 1) : ℤ) : ℝ) =
              -(2 ^ (2 * m) : ℝ) := by
            push_cast; ring
          rw [hsum_sub, hdiff]
          have hpow0 : 0 ≤ (2 ^ (2 * m) : ℝ) := by positivity
          have h1 : 1 ≤ Real.exp (-(2 ^ (2 * m) : ℝ) - γ * -(2 ^ (2 * m) : ℝ)) := by
            rw [Real.one_le_exp_iff]; nlinarith
          have h2 : 1 ≤ Real.exp (2 * -(2 ^ (2 * m) : ℝ) - γ * -(2 ^ (2 * m) : ℝ)) := by
            rw [Real.one_le_exp_iff]; nlinarith
          calc ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
            _ ≤ min _ _ * ‖v‖ := mul_le_mul_of_nonneg_right (le_min h1 h2) (norm_nonneg _)
            _ ≤ _ := prod_norm_ge_min_mul (Real.exp_pos _).le (Real.exp_pos _).le v
        have hodd_snd : ∀ v : ℝ × ℝ,
            |v.2| ≤ ‖discreteZWeightedEvol oscDiagEvol discreteExpZRate γ
              (2 ^ (2 * m + 2) : ℤ) n₀ v‖ := by
          intro v
          rw [hn₀_def, hw_apply, oscSumExp_sub_odd_block]
          have hdiff : ((2 ^ (2 * m + 2) : ℤ) : ℝ) - ((2 ^ (2 * m + 1) : ℤ) : ℝ) =
              (2 ^ (2 * m + 1) : ℝ) := by
            push_cast; ring
          rw [hdiff]
          have hpow0 : 0 ≤ (2 ^ (2 * m + 1) : ℝ) := by positivity
          have h2 : 1 ≤ Real.exp (2 * (2 * (2 ^ (2 * m + 1) : ℝ)) - γ * (2 ^ (2 * m + 1) : ℝ)) := by
            rw [Real.one_le_exp_iff]; nlinarith
          simp only [Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          calc |v.2| = 1 * |v.2| := (one_mul _).symm
            _ ≤ Real.exp (2 * (2 * (2 ^ (2 * m + 1) : ℝ)) - γ * (2 ^ (2 * m + 1) : ℝ)) * |v.2| :=
                mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
            _ ≤ max _ _ := le_max_right _ _
        have hp2 : |(P n₀ (0, 1)).2| ≤ K * Real.exp (α * ((2 ^ (2 * m + 1) : ℕ) : ℝ)) := by
          have h2 := hfwd_bound (0, 1)
          have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [he2, mul_one] at h2
          exact (hodd_snd _).trans h2
        have hq2 : |((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) (0, 1)).2| ≤
            K * Real.exp (-β * ((2 ^ (2 * m) : ℕ) : ℝ)) := by
          have h1 : |((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) (0, 1)).2| ≤
              ‖(ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) (0, 1)‖ := by
            simp [Prod.norm_def, Real.norm_eq_abs]
          have h2 := hbwd_bound (0, 1)
          have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [he2, mul_one] at h2
          exact h1.trans ((heven_all _).trans h2)
        have hsum2 : (1 : ℝ) ≤ |(P n₀ (0, 1)).2| +
            |((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) (0, 1)).2| := by
          have h := congrArg Prod.snd
            (show P n₀ (0, 1) + (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) (0, 1) = (0, 1) by
              ext <;> simp)
          dsimp at h
          calc (1 : ℝ) = |(P n₀ (0, 1)).2 +
                ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P n₀) (0, 1)).2| := by
                rw [h]; norm_num
            _ ≤ _ := abs_add_le _ _
        linarith [hM₁ m (le_max_left M₁ M₂), hM₂ m (le_max_right M₁ M₂)]
  have hspec_eq : discreteZSpectrum oscDiagEvol discreteExpZRate = Icc (1 : EReal) (4 : EReal) := by
    refine le_antisymm ?_ hIcc_sub
    intro x hx
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    apply hx
    rcases hnot with hlt | hgt
    · cases x with
      | bot =>
        exact mem_discreteZResolvent_iff.mpr
          (hasDiscreteZExtendedDichotomy_bot_iff.mpr ⟨0, 1, -1, 1 - 0, hlt1_hd zero_lt_one⟩)
      | top => exact absurd hlt (not_lt.mpr le_top)
      | coe r =>
        exact mem_discreteZFiniteResolvent_iff.mpr
          ⟨_, _, _, _, hlt1_hd (EReal.coe_lt_coe_iff.mp hlt)⟩
    · cases x with
      | bot => exact absurd hgt (not_lt.mpr bot_le)
      | top =>
        have h5 : HasDiscreteZMuDichotomyWith
            (discreteZWeightedEvol oscDiagEvol discreteExpZRate 5)
            (fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ)) discreteExpZRate 1 (-1) 1 := by
          convert hgt4_hd (by norm_num : (4 : ℝ) < 5) using 2
          norm_num
        exact mem_discreteZResolvent_iff.mpr
          (hasDiscreteZExtendedDichotomy_top_iff.mpr ⟨5, 1, -1, 1, h5⟩)
      | coe r =>
        exact mem_discreteZFiniteResolvent_iff.mpr
          ⟨_, _, _, _, hgt4_hd (EReal.coe_lt_coe_iff.mp hgt)⟩
  refine ⟨hspec_eq, fun γ hγ ↦ ?_⟩
  cases γ with
  | bot => exact Or.inl (discreteZResolventProj_bot _ _)
  | top => exact Or.inr (discreteZResolventProj_top _ _)
  | coe r =>
    have hr_not_spec : (r : EReal) ∉ Icc (1 : EReal) (4 : EReal) := by
      rw [← hspec_eq, mem_discreteZSpectrum_iff, not_not]
      exact mem_discreteZResolvent_iff.mp hγ
    rw [mem_Icc, not_and_or, not_le, not_le] at hr_not_spec
    rcases hr_not_spec with hr1 | hr4
    · exact Or.inl (discreteZResolventProj_coe_eq_of_dichotomy hinv he
        (hlt1_hd (EReal.coe_lt_coe_iff.mp hr1)))
    · exact Or.inr (discreteZResolventProj_coe_eq_of_dichotomy hinv he
        (hgt4_hd (EReal.coe_lt_coe_iff.mp hr4)))

/-- Combined counterexample refuting Theorem `\ref{908}`(ii)(b)–(d) (`manuscript.tex:1232-1235`):
`discreteExpZRate ≈ oscExpZRate` are strongly equivalent two-sided discrete growth rates, yet for
the invertible 2-dimensional system `oscDiagEvol`, `Σ_{ωD}` is `{1, 2}` (3 spectral gaps, with
rank-1 projector `fstProj2D` on `(1, 2)`), whereas `Σ_{expD}` is `[1, 4]` (only 2 spectral gaps,
and every resolvent projector on `ρ_{expD}` is `0` or `Id`). -/
theorem exists_discreteEquiv_gap_count_and_projector_counterexample :
    ∃ (μ ω : ℤ → ℝ) (Φ : ℤ → ℤ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      IsTwoSidedDiscreteGrowthRate μ ∧ IsTwoSidedDiscreteGrowthRate ω ∧
      IsInvertibleDiscreteZEvol Φ ∧ IsDiscreteEquiv μ ω ∧
      discreteZSpectrum Φ ω = {(1 : EReal), (2 : EReal)} ∧
      discreteZSpectrum Φ μ = Icc (1 : EReal) (4 : EReal) ∧
      discreteZResolventProj Φ ω ((3 / 2 : ℝ) : EReal) = (fun _ ↦ fstProj2D) ∧
      (∀ γ ∈ discreteZResolvent Φ μ,
        discreteZResolventProj Φ μ γ = 0 ∨
          discreteZResolventProj Φ μ γ = fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
  ⟨discreteExpZRate, oscExpZRate, oscDiagEvol,
    isTwoSidedDiscreteGrowthRate_discreteExpZRate,
    isTwoSidedDiscreteGrowthRate_oscExpZRate,
    isInvertibleDiscreteZEvol_discreteZEvol oscDiagStep,
    isDiscreteEquiv_exp_oscExpZRate,
    discreteZSpectrum_oscDiagEvol_osc.1,
    discreteZSpectrum_oscDiagEvol_exp.1,
    discreteZSpectrum_oscDiagEvol_osc.2,
    discreteZSpectrum_oscDiagEvol_exp.2⟩

end Theorem908GapCountErratum

end Papers.arxiv_2507_21940
