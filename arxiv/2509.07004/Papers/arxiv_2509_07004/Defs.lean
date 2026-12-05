module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "Arithmetic and
   Asymptotic Properties of Restricted Totient Sums", arXiv:2509.07004 (v1),
   https://arxiv.org/abs/2509.07004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Definitions, Basic Properties, and Decomposition of Restricted Totient Sums

This module formalizes Section 2 (*Preliminaries and Basic Properties*) of Es-said En-naoui,
*Arithmetic and Asymptotic Properties of Restricted Totient Sums* (`arXiv:2509.07004v1`).

## Main declarations

- `totient_eq_card_Icc_gcd`, `totient_eq_mul_prod_primeFactors`: card-based characterization
  and Euler product formula for Euler's totient function $\varphi(n)$.
- `summatoryTotient`: the real-argument summatory totient function
  $\Psi(x) = \sum_{1 \le n \le \lfloor x \rfloor} \varphi(n)$, matching `Nat.totientPartialSum`
  at natural numbers.
- `exists_abs_summatoryTotient_sub_le`, `summatoryTotient_isBigO`: Dirichlet's classical
  asymptotic $\Psi(x) = \frac{3}{\pi^2} x^2 + O(x \log x)$.
- `coprimeTotientSum`, `divisibleTotientSum`, `coprimeTotientSumReal`,
  `divisibleTotientSumReal`: the restricted totient sums $\Upsilon(n, p)$ and $\Delta(n, p)$
  and their real-argument counterparts $\Upsilon(x, p)$ and $\Delta(x, p)$.
- `totientPartialSum_eq_add`, `summatoryTotient_eq_add`: the prime-divisibility decomposition
  $\Psi(x) = \Upsilon(x, p) + \Delta(x, p)$.
- `summatoryTotient_ten`, `coprimeTotientSum_ten_two`, `divisibleTotientSum_ten_two`,
  `coprimeTotientSum_ten_two_ne_sixteen`, `divisibleTotientSum_ten_two_ne_sixteen`: exact
  evaluations at $x = 10, p = 2$ (correcting the arithmetic slip $\Upsilon(10,2)=\Delta(10,2)=16$
  in Subsection 2.4 of the preprint).

## Source correspondence

- `Totient_Sums.tex` (`arXiv:2509.07004v1`):
  - Section 2.1 Definition (`Totient_Sums.tex:90-95`) and Eq. `(1)` (`\label{eq:phi-formula}`,
    `Totient_Sums.tex:102-104`): `totient_eq_card_Icc_gcd`, `totient_eq_mul_prod_primeFactors`.
  - Section 2.2 Definition (`Totient_Sums.tex:109-111`) and Lemma `\label{lem_asypto}`
    (`Totient_Sums.tex:113-118`): `summatoryTotient`, `exists_abs_summatoryTotient_sub_le`,
    `summatoryTotient_isBigO`.
  - Section 2.3 Definition (`Totient_Sums.tex:126-133`) and Eq. `(2)` (`\label{eq:decomposition}`,
    `Totient_Sums.tex:136-138`): `coprimeTotientSum`, `divisibleTotientSum`,
    `coprimeTotientSumReal`, `divisibleTotientSumReal`, `totientPartialSum_eq_add`,
    `summatoryTotient_eq_add`.
  - Section 2.4 (`Totient_Sums.tex:144-156`): `summatoryTotient_ten`,
    `coprimeTotientSum_ten_two`, `divisibleTotientSum_ten_two`, `decomposition_ten_two`.
-/

public section

namespace Papers.arxiv_2509_07004

section TotientPreliminaries

/-- Card characterization of Euler's totient function on `{1, ..., n}`:
`n.totient = #{1 ≤ k ≤ n | Nat.gcd k n = 1}`. -/
theorem totient_eq_card_Icc_gcd (n : ℕ) :
    n.totient = ((Finset.Icc 1 n).filter (fun k ↦ Nat.gcd k n = 1)).card := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · decide
    · rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun k _ ↦ k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hk0 : k ≠ 0 := by
          rintro rfl
          simp [hn1] at hk
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hk0, by omega⟩,
          Nat.coprime_iff_gcd_eq_one.mp hk.2.symm⟩
      · intro _ _ _ _ h
        exact h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        have hkne : k ≠ n := by
          rintro rfl
          simp [hn1] at hk
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
        exact (Nat.coprime_iff_gcd_eq_one.mpr hk.2).symm

/-- Euler's product formula over prime factors in `ℝ`:
`(n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))`. -/
theorem totient_eq_mul_prod_primeFactors (n : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa [one_div] using hq

end TotientPreliminaries

section SummatoryTotient

/-- The real-argument summatory totient function
$\Psi(x) = \sum_{1 \le n \le \lfloor x \rfloor} \varphi(n)$. -/
noncomputable def summatoryTotient (x : ℝ) : ℕ :=
  Nat.totientPartialSum ⌊x⌋₊

/-- Definitional unfolding of `summatoryTotient`. -/
theorem summatoryTotient_def (x : ℝ) :
    summatoryTotient x = Nat.totientPartialSum ⌊x⌋₊ := by
  simp only [summatoryTotient]

/-- At natural-number arguments `N : ℕ`, `summatoryTotient N` agrees with
`Nat.totientPartialSum N`. -/
@[simp, grind =]
theorem summatoryTotient_natCast (N : ℕ) :
    summatoryTotient (N : ℝ) = Nat.totientPartialSum N := by
  rw [summatoryTotient_def, Nat.floor_natCast]

/-- For `x < 1`, `summatoryTotient x = 0`. -/
theorem summatoryTotient_of_lt_one {x : ℝ} (hx : x < 1) :
    summatoryTotient x = 0 := by
  rw [summatoryTotient_def, Nat.floor_eq_zero.mpr hx, Nat.totientPartialSum_zero]

/-- `summatoryTotient` is monotone on `ℝ`. -/
theorem summatoryTotient_mono : Monotone summatoryTotient := by
  intro x y hxy
  rw [summatoryTotient_def, summatoryTotient_def]
  exact Nat.totientPartialSum_mono (Nat.floor_mono hxy)

/-- Quantitative Dirichlet asymptotic for the real-argument summatory totient function:
there exists `C > 0` such that for all `x ≥ 2`,
`|(summatoryTotient x : ℝ) - 3 / π ^ 2 * x ^ 2| ≤ C * x * log x`. -/
theorem exists_abs_summatoryTotient_sub_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(summatoryTotient x : ℝ) - 3 / Real.pi ^ 2 * x ^ 2| ≤ C * x * Real.log x := by
  obtain ⟨C₀, hC₀, hbound⟩ := Nat.exists_abs_totientPartialSum_sub_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₀ + 6 / (Real.pi ^ 2 * Real.log 2), by positivity [Real.pi_pos], fun x hx ↦ ?_⟩
  set N : ℕ := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hN2 : 2 ≤ N := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_le : Real.log N ≤ Real.log x := Real.log_le_log hNpos hNx
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h1 : |(Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2| ≤
      C₀ * x * Real.log x := by
    calc |(Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2|
        ≤ C₀ * (N : ℝ) * Real.log N := hbound N hN2
      _ ≤ C₀ * x * Real.log x := by gcongr
  have hsq_diff : 0 ≤ x ^ 2 - (N : ℝ) ^ 2 ∧ x ^ 2 - (N : ℝ) ^ 2 ≤ 2 * x := by
    refine ⟨by nlinarith, ?_⟩
    have hdiff1 : x - (N : ℝ) ≤ 1 := by linarith
    have hsum1 : x + (N : ℝ) ≤ 2 * x := by linarith
    nlinarith
  have h2 : |3 / Real.pi ^ 2 * (N : ℝ) ^ 2 - 3 / Real.pi ^ 2 * x ^ 2| ≤
      (6 / (Real.pi ^ 2 * Real.log 2)) * x * Real.log x := by
    have hpi : 0 < 3 / Real.pi ^ 2 := by positivity [Real.pi_pos]
    have habs : |3 / Real.pi ^ 2 * (N : ℝ) ^ 2 - 3 / Real.pi ^ 2 * x ^ 2| =
        (3 / Real.pi ^ 2) * (x ^ 2 - (N : ℝ) ^ 2) := by
      rw [← mul_sub, abs_mul, abs_of_pos hpi, abs_sub_comm, abs_of_nonneg hsq_diff.1]
    rw [habs]
    have h1_le : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
    calc (3 / Real.pi ^ 2) * (x ^ 2 - (N : ℝ) ^ 2)
        ≤ (3 / Real.pi ^ 2) * (2 * x) := mul_le_mul_of_nonneg_left hsq_diff.2 hpi.le
      _ = (6 / Real.pi ^ 2) * x * 1 := by ring
      _ ≤ (6 / Real.pi ^ 2) * x * (Real.log x / Real.log 2) := by gcongr
      _ = (6 / (Real.pi ^ 2 * Real.log 2)) * x * Real.log x := by ring
  rw [summatoryTotient_def]
  have htri : (Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * x ^ 2 =
      ((Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2) +
        (3 / Real.pi ^ 2 * (N : ℝ) ^ 2 - 3 / Real.pi ^ 2 * x ^ 2) := by ring
  rw [htri]
  calc |((Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2) +
          (3 / Real.pi ^ 2 * (N : ℝ) ^ 2 - 3 / Real.pi ^ 2 * x ^ 2)|
      ≤ |(Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2| +
          |3 / Real.pi ^ 2 * (N : ℝ) ^ 2 - 3 / Real.pi ^ 2 * x ^ 2| := abs_add_le _ _
    _ ≤ C₀ * x * Real.log x + (6 / (Real.pi ^ 2 * Real.log 2)) * x * Real.log x :=
        add_le_add h1 h2
    _ = (C₀ + 6 / (Real.pi ^ 2 * Real.log 2)) * x * Real.log x := by ring

/-- Big-O formulation of Dirichlet's asymptotic for the summatory totient function:
$\Psi(x) = \frac{3}{\pi^2} x^2 + O(x \log x)$ as $x \to \infty$. -/
theorem summatoryTotient_isBigO :
    (fun x : ℝ ↦ (summatoryTotient x : ℝ) - 3 / Real.pi ^ 2 * x ^ 2) =O[Filter.atTop]
      fun x : ℝ ↦ x * Real.log x := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_summatoryTotient_sub_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx0 hlog), ← mul_assoc]
  exact hbound x hx

end SummatoryTotient

section RestrictedTotientSums

/-- The coprime restricted totient sum
$\Upsilon(N, p) = \sum_{1 \le n \le N,\, \gcd(n,p)=1} \varphi(n)$. -/
def coprimeTotientSum (N p : ℕ) : ℕ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n p), n.totient

/-- The divisible restricted totient sum
$\Delta(N, p) = \sum_{1 \le n \le N,\, p \mid n} \varphi(n)$. -/
def divisibleTotientSum (N p : ℕ) : ℕ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n), n.totient

/-- Real-argument coprime restricted totient sum
$\Upsilon(x, p) = \Upsilon(\lfloor x \rfloor, p)$. -/
noncomputable def coprimeTotientSumReal (x : ℝ) (p : ℕ) : ℕ :=
  coprimeTotientSum ⌊x⌋₊ p

/-- Real-argument divisible restricted totient sum
$\Delta(x, p) = \Delta(\lfloor x \rfloor, p)$. -/
noncomputable def divisibleTotientSumReal (x : ℝ) (p : ℕ) : ℕ :=
  divisibleTotientSum ⌊x⌋₊ p

/-- Definitional unfolding of `coprimeTotientSum`. -/
theorem coprimeTotientSum_def (N p : ℕ) :
    coprimeTotientSum N p =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n p), n.totient := by
  simp only [coprimeTotientSum]

/-- Definitional unfolding of `divisibleTotientSum`. -/
theorem divisibleTotientSum_def (N p : ℕ) :
    divisibleTotientSum N p =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n), n.totient := by
  simp only [divisibleTotientSum]

/-- Definitional unfolding of `coprimeTotientSumReal`. -/
theorem coprimeTotientSumReal_def (x : ℝ) (p : ℕ) :
    coprimeTotientSumReal x p = coprimeTotientSum ⌊x⌋₊ p := by
  simp only [coprimeTotientSumReal]

/-- Definitional unfolding of `divisibleTotientSumReal`. -/
theorem divisibleTotientSumReal_def (x : ℝ) (p : ℕ) :
    divisibleTotientSumReal x p = divisibleTotientSum ⌊x⌋₊ p := by
  simp only [divisibleTotientSumReal]

/-- At `N = 0`, `coprimeTotientSum 0 p = 0`. -/
@[simp, grind =]
theorem coprimeTotientSum_zero (p : ℕ) : coprimeTotientSum 0 p = 0 := by
  simp [coprimeTotientSum_def]

/-- At `N = 0`, `divisibleTotientSum 0 p = 0`. -/
@[simp, grind =]
theorem divisibleTotientSum_zero (p : ℕ) : divisibleTotientSum 0 p = 0 := by
  simp [divisibleTotientSum_def]

/-- At natural-number arguments `N : ℕ`, `coprimeTotientSumReal N p = coprimeTotientSum N p`. -/
@[simp, grind =]
theorem coprimeTotientSumReal_natCast (N p : ℕ) :
    coprimeTotientSumReal (N : ℝ) p = coprimeTotientSum N p := by
  rw [coprimeTotientSumReal_def, Nat.floor_natCast]

/-- At natural-number arguments `N : ℕ`, `divisibleTotientSumReal N p = divisibleTotientSum N p`. -/
@[simp, grind =]
theorem divisibleTotientSumReal_natCast (N p : ℕ) :
    divisibleTotientSumReal (N : ℝ) p = divisibleTotientSum N p := by
  rw [divisibleTotientSumReal_def, Nat.floor_natCast]

/-- Prime-divisibility decomposition on `ℕ`: for any prime `p` and `N : ℕ`,
`Nat.totientPartialSum N = coprimeTotientSum N p + divisibleTotientSum N p`. -/
theorem totientPartialSum_eq_add {p : ℕ} (hp : p.Prime) (N : ℕ) :
    Nat.totientPartialSum N = coprimeTotientSum N p + divisibleTotientSum N p := by
  rw [Nat.totientPartialSum_def, coprimeTotientSum_def, divisibleTotientSum_def]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n ↦ Nat.Coprime n p)
    (fun n ↦ n.totient)
  have hcongr : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬Nat.Coprime n p), n.totient =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n), n.totient := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not]
  rw [← hcongr, hpart]

/-- Prime-divisibility decomposition on `ℝ`: for any prime `p` and `x : ℝ`,
$\Psi(x) = \Upsilon(x, p) + \Delta(x, p)$. -/
theorem summatoryTotient_eq_add {p : ℕ} (hp : p.Prime) (x : ℝ) :
    summatoryTotient x = coprimeTotientSumReal x p + divisibleTotientSumReal x p :=
  totientPartialSum_eq_add hp ⌊x⌋₊

end RestrictedTotientSums

section NumericalExamples

/-- Exact value $\Psi(10) = 32$ from Subsection 2.4 of the paper. -/
theorem summatoryTotient_ten : summatoryTotient 10 = 32 := by
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, summatoryTotient_natCast,
    Nat.totientPartialSum_def]
  decide

/-- Exact value $\Upsilon(10, 2) = 19$. -/
theorem coprimeTotientSum_ten_two : coprimeTotientSum 10 2 = 19 := by
  decide

/-- Exact value $\Delta(10, 2) = 13$. -/
theorem divisibleTotientSum_ten_two : divisibleTotientSum 10 2 = 13 := by
  decide

/-- Counterexample showing $\Upsilon(10, 2) \ne 16$ (correcting the value `16` stated in
Subsection 2.4 of `arXiv:2509.07004v1`). -/
theorem coprimeTotientSum_ten_two_ne_sixteen : coprimeTotientSum 10 2 ≠ 16 := by
  decide

/-- Counterexample showing $\Delta(10, 2) \ne 16$ (correcting the value `16` stated in
Subsection 2.4 of `arXiv:2509.07004v1`). -/
theorem divisibleTotientSum_ten_two_ne_sixteen : divisibleTotientSum 10 2 ≠ 16 := by
  decide

/-- Decomposition check at $x = 10, p = 2$: $\Psi(10) = \Upsilon(10, 2) + \Delta(10, 2) = 32$. -/
theorem decomposition_ten_two :
    summatoryTotient 10 = coprimeTotientSumReal 10 2 + divisibleTotientSumReal 10 2 ∧
      coprimeTotientSumReal 10 2 + divisibleTotientSumReal 10 2 = 32 := by
  have h10 : (10 : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
  rw [h10, summatoryTotient_natCast, coprimeTotientSumReal_natCast, divisibleTotientSumReal_natCast,
    coprimeTotientSum_ten_two, divisibleTotientSum_ten_two]
  refine ⟨?_, rfl⟩
  decide

end NumericalExamples

end Papers.arxiv_2509_07004
