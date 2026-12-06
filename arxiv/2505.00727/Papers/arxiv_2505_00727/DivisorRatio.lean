module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, "Ratios of consecutive
   values of the divisor function", arXiv:2505.00727, https://arxiv.org/abs/2505.00727, DOI:
   https://doi.org/10.1016/j.jnt.2025.10.002. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2505_00727.SubgroupGeneration

import PaperLib.NumberTheory.AlmostPrime.LinearTuple

/-!
# Ratios of Consecutive Values of the Divisor Function

This module formalizes the sieve-theoretic specialization and divisor-ratio identities of Sean
Eberhard's *Ratios of consecutive values of the divisor function*
(`main.tex`), combining the simultaneous squarefree-semiprime linear
form theorem from `PaperLib.NumberTheory.AlmostPrime.LinearTuple` with the multiplicative
subgroup generation theorem $G = (\mathbb{Q}_{\ge 0})^\times$ proved in
`Papers.«arxiv-2505.00727».SubgroupGeneration`.

We define the set `DivisorRatio.divisorRatioSet` ($R \subseteq \mathbb{Q}$) of rational values
attained infinitely many times by $d(n + 1) / d(n)$, prove the three-value and twisted three-value
disjunctions from consecutive linear forms $(a x + 1, (a + 1) x + 1, (a + 2) x + 1)$ for positive
even $a$, deduce the six-term ratio membership theorem and its odd-prime-power specialization
$$\frac{4}{3} \prod_{i=1}^k f(x_i, y_i) \prod_{j=1}^l f(u_j, v_j)^{-1} \in R,$$
and conclude that $R = \mathbb{Q}_{> 0}$. As immediate consequences we obtain Schinzel's theorem
$d(n + 1) = d(n)$ infinitely often and Erdős's topological density conjecture on $(0, \infty)$.

## Main declarations

- **Real-threshold simultaneous $E_2(C)$ bridge**:
  - `DivisorRatio.exists_infinite_pair_linear_succ_div_mem_e2_real`: real-threshold formulation of
    simultaneous squarefree-semiprime quotients $(a_i x + 1) / r_i = p_1 p_2$ with $p_1, p_2 > C$
    for any $C \in \mathbb{R}$ (bridging `Nat.exists_infinite_pair_dvd_and_div_mem_e2Set`).
- **Consecutive linear-form determinant identities**:
  - `DivisorRatio.linear_succ_det_first_second`, `DivisorRatio.linear_succ_det_second_third`,
    `DivisorRatio.linear_succ_det_first_third`: Bézout identities $a_2 L_1 - a_1 L_2 = 1$,
    $a_3 L_2 - a_2 L_3 = 1$, and $\frac{1}{2} a_3 L_1 - \frac{1}{2} a_1 L_3 = 1$ for
    $(a_1, a_2, a_3) = (a, a + 1, a + 2)$ with $a$ even.
- **Infinitely attained divisor-ratio set $R$**:
  - `DivisorRatio.divisorRatioSet`, `DivisorRatio.divisorRatioSet_def`,
    `DivisorRatio.mem_divisorRatioSet_iff`, `DivisorRatio.mem_divisorRatioSet_iff_unrestricted`,
    `DivisorRatio.pos_of_mem_divisorRatioSet`: the set $R \subseteq \mathbb{Q}$ of values attained
    infinitely often by $d(n + 1) / d(n)$ and strict positivity $R \subseteq (0, \infty)$.
- **Three-value disjunction, prime-power twist, and six-term ratio**:
  - `DivisorRatio.three_divisor_ratios_mem_divisorRatioSet`: at least one of
    $\frac{d(a_2 r_1)}{d(a_1 r_2)}$, $\frac{d(a_3 r_2)}{d(a_2 r_3)}$, and
    $\frac{d(a_3 r_1 / 2)}{d(a_1 r_3 / 2)}$ lies in $R$.
  - `DivisorRatio.twisted_three_divisor_ratios_mem_divisorRatioSet`: prime-power twisted
    three-value disjunction multiplying by arbitrary positive integers $e_1, e_2, e_3 > 0$.
  - `DivisorRatio.six_term_divisor_ratio_mem_divisorRatioSet`: membership of the balanced six-term
    divisor-count ratio in $R$.
  - `DivisorRatio.six_term_witness_four_one_three_five`: concrete non-vacuity witness
    $(a, r_1, r_2, r_3) = (4, 1, 3, 5)$ jointly satisfying all 11 hypotheses and yielding
    $\frac{4}{3} \in R$.
- **Odd-prime-power specialization and subgroup inclusion $G \subseteq R$**:
  - `DivisorRatio.card_divisors_prod_prime_pow`: divisor count $\prod_i (e_i + 1)$ of a product of
    prime powers along an injective prime family.
  - `DivisorRatio.four_thirds_mul_prod_mem_of_distinct_odd_primes`,
    `DivisorRatio.four_thirds_mul_prod_fKernel_mem_divisorRatioSet`: explicit odd-prime-power
    specialization placing $\frac{4}{3} \prod_i f(x_i, y_i) \prod_j f(u_j, v_j)^{-1}$ in $R$ for
    all $x_i, u_j \ge 1$ and arbitrary $y_i, v_j \in \mathbb{N}$.
  - `DivisorRatio.coe_mem_divisorRatioSet_of_mem_generatedSubgroup`: inclusion $G \subseteq R$ for
    the subgroup `DivisorRatio.generatedSubgroup` of $(\mathbb{Q}_{\ge 0})^\times$.
- **Main theorem, Schinzel's $x = 1$ case, and Erdős's topological density**:
  - `DivisorRatio.mem_divisorRatioSet_of_pos`, `DivisorRatio.divisorRatioSet_eq_Ioi`,
    `DivisorRatio.infinitely_many_consecutive_divisor_ratio`,
    `DivisorRatio.infinitely_many_consecutive_divisor_ratio_nat`,
    `DivisorRatio.infinitely_many_consecutive_sigma_zero_ratio`: every positive rational $x > 0$ is
    attained infinitely many times by $d(n + 1) / d(n) = \sigma_0(n + 1) / \sigma_0(n)$.
  - `DivisorRatio.infinitely_many_card_divisors_succ_eq`: $d(n + 1) = d(n)$ for infinitely many
    positive integers $n$.
  - `DivisorRatio.infinite_consecutive_divisor_ratio_mem_of_isOpen`,
    `DivisorRatio.closure_image_consecutive_divisor_ratio_eq_Ici`: every open subset of $\mathbb{R}$
    meeting $(0, \infty)$ contains $d(n + 1) / d(n)$ for infinitely many $n > 0$, and the closure
    of $\{d(n + 1) / d(n) : n > 0\}$ in $\mathbb{R}$ equals $[0, \infty)$.

## Source correspondence

Corresponds to `main.tex`:
- Lines 116–123 (`\label{thm:GGPY}`, simultaneous $E_2(C)$ quotients of three unit-intercept linear
  forms): `Nat.exists_infinite_pair_linear_succ_isExactE2Quotient` and
  `Nat.exists_infinite_pair_dvd_and_div_mem_e2Set` (in
  `PaperLib.NumberTheory.AlmostPrime.LinearTuple`), together with the real-threshold bridge
  `DivisorRatio.exists_infinite_pair_linear_succ_div_mem_e2_real`.
- Lines 125–128 (consecutive slopes $(a, a + 1, a + 2)$ for even $a$ and unit determinant
  identities): `DivisorRatio.linear_succ_det_first_second`,
  `DivisorRatio.linear_succ_det_second_third`, `DivisorRatio.linear_succ_det_first_third`.
- Lines 129–148 (set $R$ of infinitely attained ratios and three-value disjunction):
  `DivisorRatio.divisorRatioSet`, `DivisorRatio.three_divisor_ratios_mem_divisorRatioSet`.
- Lines 149–160 (prime-power twist $r'_i = r_i p_i^{e_i - 1}$ and balanced six-term ratio in $R$):
  `DivisorRatio.twisted_three_divisor_ratios_mem_divisorRatioSet`,
  `DivisorRatio.six_term_divisor_ratio_mem_divisorRatioSet`,
  `DivisorRatio.six_term_witness_four_one_three_five`.
- Lines 163–176 (distinct odd prime-power specialization and inclusion $G \subseteq R$):
  `DivisorRatio.card_divisors_prod_prime_pow`,
  `DivisorRatio.four_thirds_mul_prod_mem_of_distinct_odd_primes`,
  `DivisorRatio.four_thirds_mul_prod_fKernel_mem_divisorRatioSet`,
  `DivisorRatio.coe_mem_divisorRatioSet_of_mem_generatedSubgroup`.
- Lines 102–103, 112–114, and 178 (equality $R = \mathbb{Q}_{> 0}$, main theorem on infinitely many
  solutions to $d(n + 1) / d(n) = x$, and Erdős's topological density on $(0, \infty)$):
  `DivisorRatio.mem_divisorRatioSet_of_pos`, `DivisorRatio.divisorRatioSet_eq_Ioi`,
  `DivisorRatio.infinitely_many_consecutive_divisor_ratio`,
  `DivisorRatio.infinitely_many_consecutive_divisor_ratio_nat`,
  `DivisorRatio.infinitely_many_consecutive_sigma_zero_ratio`,
  `DivisorRatio.infinitely_many_card_divisors_succ_eq`,
  `DivisorRatio.infinite_consecutive_divisor_ratio_mem_of_isOpen`,
  `DivisorRatio.closure_image_consecutive_divisor_ratio_eq_Ici`.

## Formalization notes

None.
-/

public section

open scoped NNRat BigOperators ArithmeticFunction.sigma

namespace DivisorRatio

/-! ### Section 1 — Real-Threshold Bridge for Simultaneous $E_2(C)$ Linear Forms -/

/-- For positive integer slopes $a_0, a_1, a_2 > 0$, pairwise coprime positive integer moduli
$r_0, r_1, r_2 > 0$ satisfying $\gcd(r_i, a_i) = 1$ and $\gcd(r_i, |a_i - a_j|) = 1$ for $i \ne j$,
and any real threshold $C \in \mathbb{R}$, there exist indices $i < j$ in $\mathrm{Fin}\,3$ and
infinitely many positive integers $x$ such that $r_i \mid a_i x + 1$, $r_j \mid a_j x + 1$, and
both quotients $(a_i x + 1) / r_i$ and $(a_j x + 1) / r_j$ are products of two distinct primes
strictly greater than $C$. -/
theorem exists_infinite_pair_linear_succ_div_mem_e2_real
    (a r : Fin 3 → ℕ) (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i)
    (hcop_ra : ∀ i, (r i).Coprime (a i))
    (hcop_diff : ∀ i j, i ≠ j → (r i).Coprime ((a i : ℤ) - (a j : ℤ)).natAbs)
    (hcop_rr : Pairwise fun i j ↦ (r i).Coprime (r j))
    (C : ℝ) :
    ∃ i j : Fin 3, i < j ∧
      {x : ℕ | 0 < x ∧ r i ∣ a i * x + 1 ∧
        (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ C < (p₁ : ℝ) ∧ C < (p₂ : ℝ) ∧
          (a i * x + 1) / r i = p₁ * p₂) ∧
        r j ∣ a j * x + 1 ∧
        (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ C < (p₁ : ℝ) ∧ C < (p₂ : ℝ) ∧
          (a j * x + 1) / r j = p₁ * p₂)}.Infinite := by
  let C₀ : ℕ := ⌊max C 0⌋₊
  obtain ⟨i, j, hij, hinf⟩ :=
    Nat.exists_infinite_pair_dvd_and_div_mem_e2Set a r ha hr hcop_ra hcop_diff hcop_rr C₀
  refine ⟨i, j, hij, hinf.mono ?_⟩
  rintro x ⟨hx, hdvdi, hmemi, hdvdj, hmemj⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, hne₁₂, hC₁, hC₂, heqi⟩ := Nat.mem_e2Set_iff.mp hmemi
  obtain ⟨q₁, q₂, hq₁, hq₂, hne₃₄, hC₃, hC₄, heqj⟩ := Nat.mem_e2Set_iff.mp hmemj
  exact ⟨hx, hdvdi,
    ⟨p₁, p₂, hp₁, hp₂, hne₁₂,
      (le_max_left C 0).trans_lt (Nat.lt_of_floor_lt hC₁),
      (le_max_left C 0).trans_lt (Nat.lt_of_floor_lt hC₂), heqi⟩,
    hdvdj,
    ⟨q₁, q₂, hq₁, hq₂, hne₃₄,
      (le_max_left C 0).trans_lt (Nat.lt_of_floor_lt hC₃),
      (le_max_left C 0).trans_lt (Nat.lt_of_floor_lt hC₄), heqj⟩⟩

/-! ### Section 2 — Consecutive Linear-Form Determinant Identities -/

/-- First consecutive linear-form identity $(a + 1)(a x + 1) = a ((a + 1) x + 1) + 1$. -/
theorem linear_succ_det_first_second (a x : ℕ) :
    (a + 1) * (a * x + 1) = a * ((a + 1) * x + 1) + 1 := by
  ring

/-- Second consecutive linear-form identity $(a + 2)((a + 1) x + 1) = (a + 1)((a + 2) x + 1) + 1$.
-/
theorem linear_succ_det_second_third (a x : ℕ) :
    (a + 2) * ((a + 1) * x + 1) = (a + 1) * ((a + 2) * x + 1) + 1 := by
  ring

/-- Halved first-and-third linear-form identity
$(\frac{a}{2} + 1)(a x + 1) = \frac{a}{2}((a + 2) x + 1) + 1$ for even natural numbers $a$. -/
theorem linear_succ_det_first_third {a : ℕ} (heven : Even a) (x : ℕ) :
    (a / 2 + 1) * (a * x + 1) = (a / 2) * ((a + 2) * x + 1) + 1 := by
  obtain ⟨k, rfl⟩ := heven
  have hk : (k + k) / 2 = k := by omega
  rw [hk]
  ring

/-! ### Section 3 — Infinitely Attained Consecutive Divisor-Ratio Set $R$ -/

/-- The set $R \subseteq \mathbb{Q}$ of rational numbers attained infinitely many times by the
consecutive divisor-count ratio $d(n + 1) / d(n)$ over positive integers $n > 0$. -/
def divisorRatioSet : Set ℚ :=
  {q : ℚ | {n : ℕ | 0 < n ∧ ((n + 1).divisors.card : ℚ) / (n.divisors.card : ℚ) = q}.Infinite}

/-- Explicit set-builder formula for `divisorRatioSet`. -/
theorem divisorRatioSet_def :
    divisorRatioSet =
      {q : ℚ |
        {n : ℕ | 0 < n ∧ ((n + 1).divisors.card : ℚ) / (n.divisors.card : ℚ) = q}.Infinite} := by
  rfl

@[simp, grind =]
theorem mem_divisorRatioSet_iff {q : ℚ} :
    q ∈ divisorRatioSet ↔
      {n : ℕ | 0 < n ∧ ((n + 1).divisors.card : ℚ) / (n.divisors.card : ℚ) = q}.Infinite := by
  rfl

/-- Characterization of `divisorRatioSet` without the $0 < n$ positivity guard, since removing the
finite singleton $\{0\}$ does not affect infinitude. -/
theorem mem_divisorRatioSet_iff_unrestricted {q : ℚ} :
    q ∈ divisorRatioSet ↔
      {n : ℕ | ((n + 1).divisors.card : ℚ) / (n.divisors.card : ℚ) = q}.Infinite := by
  rw [mem_divisorRatioSet_iff]
  refine ⟨fun hinf ↦ hinf.mono ?_, fun hinf ↦ ?_⟩
  · rintro n ⟨-, hn⟩
    exact hn
  · refine (hinf.sdiff (Set.finite_singleton 0)).mono ?_
    rintro n ⟨hn, hn0⟩
    exact ⟨Nat.pos_of_ne_zero (Set.mem_singleton_iff.not.mp hn0), hn⟩

private lemma card_divisors_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < n.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

/-- Every rational number belonging to `divisorRatioSet` is strictly positive. -/
theorem pos_of_mem_divisorRatioSet {q : ℚ} (hq : q ∈ divisorRatioSet) : 0 < q := by
  obtain ⟨n, hn, rfl⟩ := hq.nonempty
  have hnum : 0 < ((n + 1).divisors.card : ℚ) :=
    Nat.cast_pos.mpr (card_divisors_pos_of_pos (Nat.succ_pos n))
  have hden : 0 < (n.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (card_divisors_pos_of_pos hn)
  exact div_pos hnum hden

/-! ### Section 4 — Three-Value Divisor-Ratio Disjunction -/

private lemma mem_divisorRatioSet_of_infinite_e2_pair
    {M A₁ A₂ s₁ s₂ u₁ u₂ : ℕ} (hM : M ≠ 0) (hA₂ : 0 < A₂) (hs₂ : 0 < s₂)
    (hdvd₁ : A₁ * u₁ ∣ M) (hdvd₂ : A₂ * u₂ ∣ M)
    (hdet : ∀ x : ℕ, A₁ * (s₁ * x + 1) = A₂ * (s₂ * x + 1) + 1)
    (hinf : {x : ℕ | 0 < x ∧ u₁ ∣ s₁ * x + 1 ∧
      (s₁ * x + 1) / u₁ ∈ Nat.e2Set (M.primeFactors.sup id) ∧
      u₂ ∣ s₂ * x + 1 ∧
      (s₂ * x + 1) / u₂ ∈ Nat.e2Set (M.primeFactors.sup id)}.Infinite) :
    (((A₁ * u₁).divisors.card : ℚ) / ((A₂ * u₂).divisors.card : ℚ)) ∈ divisorRatioSet := by
  rw [mem_divisorRatioSet_iff]
  have hinj : Function.Injective (fun x : ℕ ↦ A₂ * (s₂ * x + 1)) := fun x y hxy ↦
    mul_left_cancel₀ hs₂.ne' (Nat.add_right_cancel (mul_left_cancel₀ hA₂.ne' hxy))
  refine (hinf.image (Set.injOn_of_injective hinj)).mono ?_
  rintro _ ⟨x, ⟨-, hu₁, hq₁, hu₂, hq₂⟩, rfl⟩
  dsimp only
  refine ⟨Nat.mul_pos hA₂ (Nat.succ_pos _), ?_⟩
  have hn1 : A₂ * (s₂ * x + 1) + 1 = (A₁ * u₁) * ((s₁ * x + 1) / u₁) := by
    rw [← hdet x, mul_assoc, Nat.mul_div_cancel' hu₁]
  have hn0 : A₂ * (s₂ * x + 1) = (A₂ * u₂) * ((s₂ * x + 1) / u₂) := by
    rw [mul_assoc, Nat.mul_div_cancel' hu₂]
  have hcop₁ : (A₁ * u₁).Coprime ((s₁ * x + 1) / u₁) :=
    (Nat.coprime_right_of_mem_e2Set_sup_primeFactors hq₁ hM).coprime_dvd_left hdvd₁
  have hcop₂ : (A₂ * u₂).Coprime ((s₂ * x + 1) / u₂) :=
    (Nat.coprime_right_of_mem_e2Set_sup_primeFactors hq₂ hM).coprime_dvd_left hdvd₂
  rw [hn1, hn0, hcop₁.card_divisors_mul, hcop₂.card_divisors_mul,
    Nat.card_divisors_of_mem_e2Set hq₁, Nat.card_divisors_of_mem_e2Set hq₂]
  push_cast
  exact mul_div_mul_right _ _ (by norm_num)

/-- For any positive even integer $a$ and pairwise coprime odd integers $r_1, r_2, r_3$ satisfying
$\gcd(r_1, a) = \gcd(r_2, a + 1) = \gcd(r_3, a + 2) = 1$, at least one of the three divisor-count
ratios $\frac{d((a + 1) r_1)}{d(a r_2)}$, $\frac{d((a + 2) r_2)}{d((a + 1) r_3)}$, and
$\frac{d((a / 2 + 1) r_1)}{d((a / 2) r_3)}$ belongs to `divisorRatioSet`. -/
theorem three_divisor_ratios_mem_divisorRatioSet
    {a r₁ r₂ r₃ : ℕ} (ha : 0 < a) (heven : Even a)
    (ho₁ : Odd r₁) (ho₂ : Odd r₂) (ho₃ : Odd r₃)
    (hcop₁₂ : r₁.Coprime r₂) (hcop₁₃ : r₁.Coprime r₃) (hcop₂₃ : r₂.Coprime r₃)
    (hra₁ : r₁.Coprime a) (hra₂ : r₂.Coprime (a + 1)) (hra₃ : r₃.Coprime (a + 2)) :
    (((a + 1) * r₁).divisors.card : ℚ) / ((a * r₂).divisors.card : ℚ) ∈ divisorRatioSet ∨
      (((a + 2) * r₂).divisors.card : ℚ) / (((a + 1) * r₃).divisors.card : ℚ) ∈ divisorRatioSet ∨
      (((a / 2 + 1) * r₁).divisors.card : ℚ) / (((a / 2) * r₃).divisors.card : ℚ) ∈
        divisorRatioSet := by
  let aVec : Fin 3 → ℕ := fun | 0 => a | 1 => a + 1 | 2 => a + 2
  let rVec : Fin 3 → ℕ := fun | 0 => r₁ | 1 => r₂ | 2 => r₃
  have hr₁ : 0 < r₁ := ho₁.pos
  have hr₂ : 0 < r₂ := ho₂.pos
  have hr₃ : 0 < r₃ := ho₃.pos
  let M : ℕ := a * (a + 1) * (a + 2) * r₁ * r₂ * r₃
  have hM_pos : 0 < M := by positivity
  have haVec : ∀ i : Fin 3, 0 < aVec i := fun i ↦ by
    fin_cases i <;> dsimp [aVec] <;> omega
  have hrVec : ∀ i : Fin 3, 0 < rVec i := fun i ↦ by
    fin_cases i <;> dsimp [rVec] <;> assumption
  have hcop_ra : ∀ i : Fin 3, (rVec i).Coprime (aVec i) := fun i ↦ by
    fin_cases i <;> dsimp [aVec, rVec] <;> assumption
  have hcop_diff : ∀ i j : Fin 3, i ≠ j →
      (rVec i).Coprime ((aVec i : ℤ) - (aVec j : ℤ)).natAbs := by
    intro i j hij
    have hoi : Odd (rVec i) := by
      fin_cases i <;> dsimp [rVec] <;> assumption
    have hdiff : ((aVec i : ℤ) - (aVec j : ℤ)).natAbs = 1 ∨
        ((aVec i : ℤ) - (aVec j : ℤ)).natAbs = 2 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · dsimp [aVec]; omega
      · dsimp [aVec]; omega
      · dsimp [aVec]; omega
      · exact absurd rfl hij
      · dsimp [aVec]; omega
      · dsimp [aVec]; omega
      · dsimp [aVec]; omega
      · exact absurd rfl hij
    rcases hdiff with h1 | h2
    · rw [h1]; exact Nat.coprime_one_right _
    · rw [h2]; exact hoi.coprime_two_right
  have hcop_rr : Pairwise fun i j : Fin 3 ↦ (rVec i).Coprime (rVec j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcop₁₂
    · exact hcop₁₃
    · exact hcop₁₂.symm
    · exact absurd rfl hij
    · exact hcop₂₃
    · exact hcop₁₃.symm
    · exact hcop₂₃.symm
    · exact absurd rfl hij
  obtain ⟨i, j, hij, hinf⟩ :=
    Nat.exists_infinite_pair_dvd_and_div_mem_e2Set aVec rVec haVec hrVec hcop_ra hcop_diff hcop_rr
      (M.primeFactors.sup id)
  obtain ⟨k, hk⟩ := heven
  have hk_pos : 0 < a / 2 := by omega
  have hdvd_01_1 : (a + 1) * r₁ ∣ M := ⟨a * (a + 2) * r₂ * r₃, by dsimp [M]; ring⟩
  have hdvd_01_2 : a * r₂ ∣ M := ⟨(a + 1) * (a + 2) * r₁ * r₃, by dsimp [M]; ring⟩
  have hdvd_12_1 : (a + 2) * r₂ ∣ M := ⟨a * (a + 1) * r₁ * r₃, by dsimp [M]; ring⟩
  have hdvd_12_2 : (a + 1) * r₃ ∣ M := ⟨a * (a + 2) * r₁ * r₂, by dsimp [M]; ring⟩
  have hdvd_02_1 : (a / 2 + 1) * r₁ ∣ M :=
    ⟨2 * a * (a + 1) * r₂ * r₃, by
      have hdiv : a / 2 = k := by omega
      dsimp [M]; rw [hdiv, hk]; ring⟩
  have hdvd_02_2 : (a / 2) * r₃ ∣ M :=
    ⟨2 * (a + 1) * (a + 2) * r₁ * r₂, by
      have hdiv : a / 2 = k := by omega
      dsimp [M]; rw [hdiv, hk]; ring⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · left
    exact mem_divisorRatioSet_of_infinite_e2_pair hM_pos.ne' ha (Nat.succ_pos a)
      hdvd_01_1 hdvd_01_2 (linear_succ_det_first_second a) hinf
  · right; right
    exact mem_divisorRatioSet_of_infinite_e2_pair hM_pos.ne' hk_pos (by omega)
      hdvd_02_1 hdvd_02_2 (linear_succ_det_first_third ⟨k, hk⟩) hinf
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)
  · right; left
    exact mem_divisorRatioSet_of_infinite_e2_pair hM_pos.ne' (Nat.succ_pos a) (by omega)
      hdvd_12_1 hdvd_12_2 (linear_succ_det_second_third a) hinf
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

/-! ### Section 5 — Prime-Power Twist Disjunction & Six-Term Ratio Theorem -/

private lemma coprime_pow_of_dvd_of_lt_prime {M d p : ℕ} (hM : 0 < M) (hd : d ∣ M)
    (hp : p.Prime) (hMp : M < p) (m : ℕ) : d.Coprime (p ^ m) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hM
  have hd_lt : d < p := (Nat.le_of_dvd hM hd).trans_lt hMp
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm.pow_right m

private lemma card_divisors_mul_prime_pow_pred {M A r p e : ℕ} (hM : 0 < M) (hdvd : A * r ∣ M)
    (hp : p.Prime) (hMp : M < p) (he : 0 < e) :
    (A * (r * p ^ (e - 1))).divisors.card = (A * r).divisors.card * e := by
  rw [← mul_assoc, (coprime_pow_of_dvd_of_lt_prime hM hdvd hp hMp (e - 1)).card_divisors_mul,
    Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.sub_add_cancel he]

/-- Twisting the moduli $r_i$ by large prime powers $r'_i = r_i p_i^{e_i - 1}$ shows that for any
positive integers $e_1, e_2, e_3 > 0$, at least one of $\frac{d((a + 1) r_1) e_1}{d(a r_2) e_2}$,
$\frac{d((a + 2) r_2) e_2}{d((a + 1) r_3) e_3}$, and
$\frac{d((a / 2 + 1) r_1) e_1}{d((a / 2) r_3) e_3}$ belongs to `divisorRatioSet`. -/
theorem twisted_three_divisor_ratios_mem_divisorRatioSet
    {a r₁ r₂ r₃ e₁ e₂ e₃ : ℕ} (ha : 0 < a) (heven : Even a)
    (ho₁ : Odd r₁) (ho₂ : Odd r₂) (ho₃ : Odd r₃)
    (hcop₁₂ : r₁.Coprime r₂) (hcop₁₃ : r₁.Coprime r₃) (hcop₂₃ : r₂.Coprime r₃)
    (hra₁ : r₁.Coprime a) (hra₂ : r₂.Coprime (a + 1)) (hra₃ : r₃.Coprime (a + 2))
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) :
    ((((a + 1) * r₁).divisors.card * e₁ : ℕ) : ℚ) /
        (((a * r₂).divisors.card * e₂ : ℕ) : ℚ) ∈ divisorRatioSet ∨
      ((((a + 2) * r₂).divisors.card * e₂ : ℕ) : ℚ) /
        ((((a + 1) * r₃).divisors.card * e₃ : ℕ) : ℚ) ∈ divisorRatioSet ∨
      ((((a / 2 + 1) * r₁).divisors.card * e₁ : ℕ) : ℚ) /
        ((((a / 2) * r₃).divisors.card * e₃ : ℕ) : ℚ) ∈ divisorRatioSet := by
  have hr₁ : 0 < r₁ := ho₁.pos
  have hr₂ : 0 < r₂ := ho₂.pos
  have hr₃ : 0 < r₃ := ho₃.pos
  let M : ℕ := a * (a + 1) * (a + 2) * r₁ * r₂ * r₃
  obtain ⟨k, hk⟩ := heven
  have ha2 : 2 ≤ a := by omega
  have hrest : 0 < (a + 1) * (a + 2) * r₁ * r₂ * r₃ := by positivity
  have hM : 2 ≤ M := by
    have hmul : a ≤ M := by
      simpa only [M, mul_assoc] using Nat.le_mul_of_pos_right a hrest
    exact ha2.trans hmul
  have hM_pos : 0 < M := by omega
  obtain ⟨p₁, hp₁_le, hp₁⟩ := Nat.exists_infinite_primes (M + 1)
  obtain ⟨p₂, hp₂_le, hp₂⟩ := Nat.exists_infinite_primes (p₁ + 1)
  obtain ⟨p₃, hp₃_le, hp₃⟩ := Nat.exists_infinite_primes (p₂ + 1)
  have hMp₁ : M < p₁ := hp₁_le
  have hMp₂ : M < p₂ := by omega
  have hMp₃ : M < p₃ := by omega
  let r'₁ : ℕ := r₁ * p₁ ^ (e₁ - 1)
  let r'₂ : ℕ := r₂ * p₂ ^ (e₂ - 1)
  let r'₃ : ℕ := r₃ * p₃ ^ (e₃ - 1)
  have ho'₁ : Odd r'₁ := ho₁.mul ((hp₁.odd_of_ne_two (by omega)).pow)
  have ho'₂ : Odd r'₂ := ho₂.mul ((hp₂.odd_of_ne_two (by omega)).pow)
  have ho'₃ : Odd r'₃ := ho₃.mul ((hp₃.odd_of_ne_two (by omega)).pow)
  have hd_r₁ : r₁ ∣ M := ⟨a * (a + 1) * (a + 2) * r₂ * r₃, by dsimp [M]; ring⟩
  have hd_r₂ : r₂ ∣ M := ⟨a * (a + 1) * (a + 2) * r₁ * r₃, by dsimp [M]; ring⟩
  have hd_r₃ : r₃ ∣ M := ⟨a * (a + 1) * (a + 2) * r₁ * r₂, by dsimp [M]; ring⟩
  have hd_a₁ : a ∣ M := ⟨(a + 1) * (a + 2) * r₁ * r₂ * r₃, by dsimp [M]; ring⟩
  have hd_a₂ : a + 1 ∣ M := ⟨a * (a + 2) * r₁ * r₂ * r₃, by dsimp [M]; ring⟩
  have hd_a₃ : a + 2 ∣ M := ⟨a * (a + 1) * r₁ * r₂ * r₃, by dsimp [M]; ring⟩
  have hcop'₁₂ : r'₁.Coprime r'₂ :=
    (hcop₁₂.mul_right (coprime_pow_of_dvd_of_lt_prime hM_pos hd_r₁ hp₂ hMp₂ _)).mul_left
      ((coprime_pow_of_dvd_of_lt_prime hM_pos hd_r₂ hp₁ hMp₁ _).symm.mul_right
        (((Nat.coprime_primes hp₁ hp₂).mpr (by omega)).pow _ _))
  have hcop'₁₃ : r'₁.Coprime r'₃ :=
    (hcop₁₃.mul_right (coprime_pow_of_dvd_of_lt_prime hM_pos hd_r₁ hp₃ hMp₃ _)).mul_left
      ((coprime_pow_of_dvd_of_lt_prime hM_pos hd_r₃ hp₁ hMp₁ _).symm.mul_right
        (((Nat.coprime_primes hp₁ hp₃).mpr (by omega)).pow _ _))
  have hcop'₂₃ : r'₂.Coprime r'₃ :=
    (hcop₂₃.mul_right (coprime_pow_of_dvd_of_lt_prime hM_pos hd_r₂ hp₃ hMp₃ _)).mul_left
      ((coprime_pow_of_dvd_of_lt_prime hM_pos hd_r₃ hp₂ hMp₂ _).symm.mul_right
        (((Nat.coprime_primes hp₂ hp₃).mpr (by omega)).pow _ _))
  have hra'₁ : r'₁.Coprime a :=
    hra₁.mul_left (coprime_pow_of_dvd_of_lt_prime hM_pos hd_a₁ hp₁ hMp₁ _).symm
  have hra'₂ : r'₂.Coprime (a + 1) :=
    hra₂.mul_left (coprime_pow_of_dvd_of_lt_prime hM_pos hd_a₂ hp₂ hMp₂ _).symm
  have hra'₃ : r'₃.Coprime (a + 2) :=
    hra₃.mul_left (coprime_pow_of_dvd_of_lt_prime hM_pos hd_a₃ hp₃ hMp₃ _).symm
  have hdisj :=
    three_divisor_ratios_mem_divisorRatioSet ha ⟨k, hk⟩ ho'₁ ho'₂ ho'₃ hcop'₁₂ hcop'₁₃ hcop'₂₃
      hra'₁ hra'₂ hra'₃
  have hd_01_1 : (a + 1) * r₁ ∣ M := ⟨a * (a + 2) * r₂ * r₃, by dsimp [M]; ring⟩
  have hd_01_2 : a * r₂ ∣ M := ⟨(a + 1) * (a + 2) * r₁ * r₃, by dsimp [M]; ring⟩
  have hd_12_1 : (a + 2) * r₂ ∣ M := ⟨a * (a + 1) * r₁ * r₃, by dsimp [M]; ring⟩
  have hd_12_2 : (a + 1) * r₃ ∣ M := ⟨a * (a + 2) * r₁ * r₂, by dsimp [M]; ring⟩
  have hd_02_1 : (a / 2 + 1) * r₁ ∣ M :=
    ⟨2 * a * (a + 1) * r₂ * r₃, by
      have hdiv : a / 2 = k := by omega
      dsimp [M]; rw [hdiv, hk]; ring⟩
  have hd_02_2 : (a / 2) * r₃ ∣ M :=
    ⟨2 * (a + 1) * (a + 2) * r₁ * r₂, by
      have hdiv : a / 2 = k := by omega
      dsimp [M]; rw [hdiv, hk]; ring⟩
  rw [card_divisors_mul_prime_pow_pred hM_pos hd_01_1 hp₁ hMp₁ he₁,
    card_divisors_mul_prime_pow_pred hM_pos hd_01_2 hp₂ hMp₂ he₂,
    card_divisors_mul_prime_pow_pred hM_pos hd_12_1 hp₂ hMp₂ he₂,
    card_divisors_mul_prime_pow_pred hM_pos hd_12_2 hp₃ hMp₃ he₃,
    card_divisors_mul_prime_pow_pred hM_pos hd_02_1 hp₁ hMp₁ he₁,
    card_divisors_mul_prime_pow_pred hM_pos hd_02_2 hp₃ hMp₃ he₃] at hdisj
  exact hdisj

/-- Balancing the prime-power twist exponents shows that for any positive even $a$ and pairwise
coprime odd $r_1, r_2, r_3$ with $\gcd(r_1, a) = \gcd(r_2, a + 1) = \gcd(r_3, a + 2) = 1$, the
six-term divisor-count ratio
$$\frac{d((a + 1) r_1)\, d((a + 2) r_2)\, d((a / 2) r_3)}
  {d(a r_2)\, d((a + 1) r_3)\, d((a / 2 + 1) r_1)}$$
belongs to `divisorRatioSet`. -/
theorem six_term_divisor_ratio_mem_divisorRatioSet
    {a r₁ r₂ r₃ : ℕ} (ha : 0 < a) (heven : Even a)
    (ho₁ : Odd r₁) (ho₂ : Odd r₂) (ho₃ : Odd r₃)
    (hcop₁₂ : r₁.Coprime r₂) (hcop₁₃ : r₁.Coprime r₃) (hcop₂₃ : r₂.Coprime r₃)
    (hra₁ : r₁.Coprime a) (hra₂ : r₂.Coprime (a + 1)) (hra₃ : r₃.Coprime (a + 2)) :
    ((((a + 1) * r₁).divisors.card * ((a + 2) * r₂).divisors.card *
        ((a / 2) * r₃).divisors.card : ℕ) : ℚ) /
      (((a * r₂).divisors.card * ((a + 1) * r₃).divisors.card *
        ((a / 2 + 1) * r₁).divisors.card : ℕ) : ℚ) ∈ divisorRatioSet := by
  let A₁ : ℕ := ((a + 1) * r₁).divisors.card
  let B₁ : ℕ := (a * r₂).divisors.card
  let A₂ : ℕ := ((a + 2) * r₂).divisors.card
  let B₂ : ℕ := ((a + 1) * r₃).divisors.card
  let A₃ : ℕ := ((a / 2 + 1) * r₁).divisors.card
  let B₃ : ℕ := ((a / 2) * r₃).divisors.card
  obtain ⟨k, hk⟩ := heven
  have ha_half : 0 < a / 2 := by omega
  have hA₁ : 0 < A₁ := card_divisors_pos_of_pos (Nat.mul_pos (Nat.succ_pos a) ho₁.pos)
  have hB₁ : 0 < B₁ := card_divisors_pos_of_pos (Nat.mul_pos ha ho₂.pos)
  have hA₂ : 0 < A₂ := card_divisors_pos_of_pos (Nat.mul_pos (by omega) ho₂.pos)
  have hB₂ : 0 < B₂ := card_divisors_pos_of_pos (Nat.mul_pos (Nat.succ_pos a) ho₃.pos)
  have hA₃ : 0 < A₃ := card_divisors_pos_of_pos (Nat.mul_pos (Nat.succ_pos _) ho₁.pos)
  have hB₃ : 0 < B₃ := card_divisors_pos_of_pos (Nat.mul_pos ha_half ho₃.pos)
  let P₁ : ℕ := A₂ * B₃
  let Q₁ : ℕ := B₂ * A₃
  let P₂ : ℕ := A₁ * B₃
  let Q₂ : ℕ := B₁ * A₃
  let e₁ : ℕ := P₁ * P₂
  let e₂ : ℕ := Q₁ * P₂
  let e₃ : ℕ := Q₁ * Q₂
  have he₁ : 0 < e₁ := by positivity
  have he₂ : 0 < e₂ := by positivity
  have he₃ : 0 < e₃ := by positivity
  have hdisj :=
    twisted_three_divisor_ratios_mem_divisorRatioSet ha ⟨k, hk⟩ ho₁ ho₂ ho₃ hcop₁₂ hcop₁₃ hcop₂₃
      hra₁ hra₂ hra₃ he₁ he₂ he₃
  change ((A₁ * e₁ : ℕ) : ℚ) / ((B₁ * e₂ : ℕ) : ℚ) ∈ divisorRatioSet ∨
    ((A₂ * e₂ : ℕ) : ℚ) / ((B₂ * e₃ : ℕ) : ℚ) ∈ divisorRatioSet ∨
    ((A₃ * e₁ : ℕ) : ℚ) / ((B₃ * e₃ : ℕ) : ℚ) ∈ divisorRatioSet at hdisj
  change ((A₁ * A₂ * B₃ : ℕ) : ℚ) / ((B₁ * B₂ * A₃ : ℕ) : ℚ) ∈ divisorRatioSet
  have hA₁q : (A₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA₁.ne'
  have hB₁q : (B₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB₁.ne'
  have hB₂q : (B₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB₂.ne'
  have hA₃q : (A₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA₃.ne'
  have hB₃q : (B₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB₃.ne'
  rcases hdisj with h1 | h2 | h3
  · convert h1 using 1
    dsimp [e₁, e₂, P₁, Q₁, P₂]
    push_cast
    field_simp
  · convert h2 using 1
    dsimp [e₂, e₃, Q₁, P₂, Q₂]
    push_cast
    field_simp
  · convert h3 using 1
    dsimp [e₁, e₃, P₁, Q₁, P₂, Q₂]
    push_cast
    field_simp

/-- Concrete non-vacuity witness $(a, r_1, r_2, r_3) = (4, 1, 3, 5)$ jointly satisfying all 11
hypotheses of `six_term_divisor_ratio_mem_divisorRatioSet` and yielding $\frac{4}{3} \in
\mathrm{divisorRatioSet}$. -/
theorem six_term_witness_four_one_three_five :
    0 < 4 ∧ Even 4 ∧ Odd 1 ∧ Odd 3 ∧ Odd 5 ∧
      Nat.Coprime 1 3 ∧ Nat.Coprime 1 5 ∧ Nat.Coprime 3 5 ∧
      Nat.Coprime 1 4 ∧ Nat.Coprime 3 (4 + 1) ∧ Nat.Coprime 5 (4 + 2) ∧
      (4 / 3 : ℚ) ∈ divisorRatioSet := by
  have hmem :=
    six_term_divisor_ratio_mem_divisorRatioSet (a := 4) (r₁ := 1) (r₂ := 3) (r₃ := 5)
      (by decide) ⟨2, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hval :
      ((((4 + 1) * 1).divisors.card * ((4 + 2) * 3).divisors.card *
          ((4 / 2) * 5).divisors.card : ℕ) : ℚ) /
        (((4 * 3).divisors.card * ((4 + 1) * 5).divisors.card *
          ((4 / 2 + 1) * 1).divisors.card : ℕ) : ℚ) = 4 / 3 := by
    have hc :
        ((4 + 1) * 1).divisors.card = 2 ∧
        ((4 + 2) * 3).divisors.card = 6 ∧
        ((4 / 2) * 5).divisors.card = 4 ∧
        (4 * 3).divisors.card = 6 ∧
        ((4 + 1) * 5).divisors.card = 3 ∧
        ((4 / 2 + 1) * 1).divisors.card = 2 := by decide
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
    norm_num
  refine ⟨by decide, ⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rwa [← hval]

/-! ### Section 6 — Explicit Prime-Power Specialization & Subgroup Inclusion $G \subseteq R$ -/

/-- For any injective family of primes $p : \mathrm{Fin}\,m \to \mathbb{N}$ and exponents
$e : \mathrm{Fin}\,m \to \mathbb{N}$, the divisor count of $\prod_i p_i^{e_i}$ equals
$\prod_i (e_i + 1)$. -/
theorem card_divisors_prod_prime_pow :
    ∀ {m : ℕ} {p : Fin m → ℕ} {e : Fin m → ℕ},
      (∀ i, (p i).Prime) → Function.Injective p →
      (∏ i, p i ^ e i).divisors.card = ∏ i, (e i + 1)
  | 0, _, _, _, _ => by simp
  | m + 1, p, e, hp, hinj => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hcop :
        (∏ i : Fin m, p i.castSucc ^ e i.castSucc).Coprime (p (Fin.last m) ^ e (Fin.last m)) :=
      Nat.Coprime.prod_left fun i _ ↦
        (((Nat.coprime_primes (hp i.castSucc) (hp (Fin.last m))).mpr
          fun h ↦ (Fin.castSucc_ne_last i) (hinj h)).pow (e i.castSucc) (e (Fin.last m)))
    rw [hcop.card_divisors_mul,
      card_divisors_prod_prime_pow (fun i ↦ hp i.castSucc)
        (hinj.comp (Fin.castSucc_injective m)),
      Nat.divisors_prime_pow (hp (Fin.last m)), Finset.card_map, Finset.card_range]

private lemma prime_coprime_add_one_of_dvd {p a : ℕ} (hp : p.Prime) (hdvd : p ∣ a) :
    p.Coprime (a + 1) :=
  hp.coprime_iff_not_dvd.mpr fun h ↦ hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp h)

private lemma odd_prime_coprime_add_two_of_dvd {p a : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hdvd : p ∣ a) : p.Coprime (a + 2) :=
  hp.coprime_iff_not_dvd.mpr fun h ↦
    (hp.coprime_iff_not_dvd.mp hodd.coprime_two_right) ((Nat.dvd_add_right hdvd).mp h)

/-- Specializing `six_term_divisor_ratio_mem_divisorRatioSet` to
$a = 4 \prod_i p_i^{x_i} \prod_j q_j^{u_j}$ and
$(r_1, r_2, r_3) = (1, \prod_i p_i^{y_i}, \prod_j q_j^{v_j})$ for pairwise distinct odd primes
$p_i, q_j$ with $x_i, u_j \ge 1$ and arbitrary $y_i, v_j \in \mathbb{N}$ yields
$\frac{4}{3} \prod_i f(x_i, y_i) \prod_j f(u_j, v_j)^{-1} \in \mathrm{divisorRatioSet}$. -/
theorem four_thirds_mul_prod_mem_of_distinct_odd_primes
    {k l : ℕ} {p : Fin k → ℕ} {q : Fin l → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i))
    (hq_prime : ∀ j, (q j).Prime) (hq_odd : ∀ j, Odd (q j))
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hpq_ne : ∀ i j, p i ≠ q j)
    {x : Fin k → ℕ} (y : Fin k → ℕ) {u : Fin l → ℕ} (v : Fin l → ℕ)
    (hx : ∀ i, 1 ≤ x i) (hu : ∀ j, 1 ≤ u j) :
    (4 / 3 : ℚ) * (∏ i, fKernel (x i) (y i)) * (∏ j, (fKernel (u j) (v j))⁻¹) ∈
      divisorRatioSet := by
  let Px : ℕ := ∏ i, p i ^ x i
  let Py : ℕ := ∏ i, p i ^ y i
  let Qu : ℕ := ∏ j, q j ^ u j
  let Qv : ℕ := ∏ j, q j ^ v j
  let a : ℕ := 4 * Px * Qu
  have hPx_pos : 0 < Px := Finset.prod_pos fun i _ ↦ Nat.pow_pos (hp_prime i).pos
  have hQu_pos : 0 < Qu := Finset.prod_pos fun j _ ↦ Nat.pow_pos (hq_prime j).pos
  have ha_pos : 0 < a := by positivity
  have ha_even : Even a := ⟨2 * Px * Qu, by dsimp [a]; ring⟩
  have ha_half : a / 2 = 2 * Px * Qu := by
    have h2 : a = (2 * Px * Qu) * 2 := by dsimp [a]; ring
    rw [h2, Nat.mul_div_left _ zero_lt_two]
  have hcop_pq : ∀ (e₁ : Fin k → ℕ) (e₂ : Fin l → ℕ),
      (∏ i, p i ^ e₁ i).Coprime (∏ j, q j ^ e₂ j) := fun e₁ e₂ ↦
    Nat.Coprime.prod_left fun i _ ↦ Nat.Coprime.prod_right fun j _ ↦
      (((Nat.coprime_primes (hp_prime i) (hq_prime j)).mpr (hpq_ne i j)).pow (e₁ i) (e₂ j))
  have hcop_2p : ∀ (c : ℕ) (e : Fin k → ℕ), (2 ^ c).Coprime (∏ i, p i ^ e i) := fun c e ↦
    Nat.Coprime.prod_right fun i _ ↦ (hp_odd i).coprime_two_left.pow c (e i)
  have hcop_2q : ∀ (c : ℕ) (e : Fin l → ℕ), (2 ^ c).Coprime (∏ j, q j ^ e j) := fun c e ↦
    Nat.Coprime.prod_right fun j _ ↦ (hq_odd j).coprime_two_left.pow c (e j)
  have ho₂ : Odd Py := Nat.coprime_two_left.mp (by simpa using hcop_2p 1 y)
  have ho₃ : Odd Qv := Nat.coprime_two_left.mp (by simpa using hcop_2q 1 v)
  have hp_dvd_a : ∀ i, p i ∣ a := fun i ↦ by
    have hd1 : p i ∣ p i ^ x i := dvd_pow_self (p i) (Nat.ne_of_gt (hx i))
    have hd2 : p i ^ x i ∣ Px := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact (hd1.trans hd2).trans ⟨4 * Qu, by dsimp [a]; ring⟩
  have hq_dvd_a : ∀ j, q j ∣ a := fun j ↦ by
    have hd1 : q j ∣ q j ^ u j := dvd_pow_self (q j) (Nat.ne_of_gt (hu j))
    have hd2 : q j ^ u j ∣ Qu := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact (hd1.trans hd2).trans ⟨4 * Px, by dsimp [a]; ring⟩
  have hra₂ : Py.Coprime (a + 1) :=
    Nat.Coprime.prod_left fun i _ ↦
      (prime_coprime_add_one_of_dvd (hp_prime i) (hp_dvd_a i)).pow_left (y i)
  have hPy_a2 : Py.Coprime (a + 2) :=
    Nat.Coprime.prod_left fun i _ ↦
      (odd_prime_coprime_add_two_of_dvd (hp_prime i) (hp_odd i) (hp_dvd_a i)).pow_left (y i)
  have hra₃ : Qv.Coprime (a + 2) :=
    Nat.Coprime.prod_left fun j _ ↦
      (odd_prime_coprime_add_two_of_dvd (hq_prime j) (hq_odd j) (hq_dvd_a j)).pow_left (v j)
  have hQv_a1 : Qv.Coprime (a + 1) :=
    Nat.Coprime.prod_left fun j _ ↦
      (prime_coprime_add_one_of_dvd (hq_prime j) (hq_dvd_a j)).pow_left (v j)
  have hmem :=
    six_term_divisor_ratio_mem_divisorRatioSet (r₁ := 1) ha_pos ha_even odd_one ho₂ ho₃
      (Nat.coprime_one_left Py) (Nat.coprime_one_left Qv) (hcop_pq y v)
      (Nat.coprime_one_left a) hra₂ hra₃
  have h_a2_eq : (a + 2).divisors.card = 2 * (a / 2 + 1).divisors.card := by
    have hmul2 : a + 2 = 2 * (a / 2 + 1) := by rw [ha_half]; dsimp [a]; ring
    have hodd_half1 : Odd (a / 2 + 1) := ⟨Px * Qu, by rw [ha_half]; ring⟩
    rw [hmul2, (Nat.coprime_two_left.mpr hodd_half1).card_divisors_mul,
      Nat.prime_two.divisors, Finset.card_pair (by decide)]
  have h_t2 : ((a + 2) * Py).divisors.card =
      2 * (a / 2 + 1).divisors.card * ∏ i, (y i + 1) := by
    rw [hPy_a2.symm.card_divisors_mul, h_a2_eq, card_divisors_prod_prime_pow hp_prime hp_inj]
  have h_t3 : ((a / 2) * Qv).divisors.card =
      2 * (∏ i, (x i + 1)) * ∏ j, (u j + v j + 1) := by
    have heq : (a / 2) * Qv = 2 ^ 1 * Px * ∏ j, q j ^ (u j + v j) := by
      rw [ha_half, pow_one, mul_assoc (2 * Px), ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ (pow_add (q j) (u j) (v j)).symm
    have hc1 : (2 ^ 1 * Px).Coprime (∏ j, q j ^ (u j + v j)) :=
      (hcop_2q 1 (fun j ↦ u j + v j)).mul_left (hcop_pq x (fun j ↦ u j + v j))
    rw [heq, hc1.card_divisors_mul, (hcop_2p 1 x).card_divisors_mul,
      Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range,
      card_divisors_prod_prime_pow hp_prime hp_inj,
      card_divisors_prod_prime_pow hq_prime hq_inj]
  have h_t4 : (a * Py).divisors.card =
      3 * (∏ i, (x i + y i + 1)) * ∏ j, (u j + 1) := by
    have heq : a * Py = 2 ^ 2 * (∏ i, p i ^ (x i + y i)) * Qu := by
      have hcomm : a * Py = 2 ^ 2 * (Px * Py) * Qu := by dsimp [a]; ring
      rw [hcomm, ← Finset.prod_mul_distrib]
      congr 2
      exact Finset.prod_congr rfl fun i _ ↦ (pow_add (p i) (x i) (y i)).symm
    have hc1 : (2 ^ 2 * ∏ i, p i ^ (x i + y i)).Coprime Qu :=
      (hcop_2q 2 u).mul_left (hcop_pq (fun i ↦ x i + y i) u)
    rw [heq, hc1.card_divisors_mul, (hcop_2p 2 (fun i ↦ x i + y i)).card_divisors_mul,
      Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range,
      card_divisors_prod_prime_pow hp_prime hp_inj,
      card_divisors_prod_prime_pow hq_prime hq_inj]
  have h_t5 : ((a + 1) * Qv).divisors.card =
      (a + 1).divisors.card * ∏ j, (v j + 1) := by
    rw [hQv_a1.symm.card_divisors_mul, card_divisors_prod_prime_pow hq_prime hq_inj]
  rw [mul_one, mul_one, h_t2, h_t3, h_t4, h_t5] at hmem
  convert hmem using 1
  have hf_p : (∏ i, fKernel (x i) (y i)) =
      (∏ i, (x i + 1 : ℚ)) * (∏ i, (y i + 1 : ℚ)) / ∏ i, (x i + y i + 1 : ℚ) := by
    simp_rw [fKernel_def, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hf_q : (∏ j, (fKernel (u j) (v j))⁻¹) =
      (∏ j, (u j + v j + 1 : ℚ)) / ((∏ j, (u j + 1 : ℚ)) * ∏ j, (v j + 1 : ℚ)) := by
    simp_rw [fKernel_inv_eq, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hd_a1 : ((a + 1).divisors.card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_divisors_pos_of_pos (Nat.succ_pos a)).ne'
  have hd_ah1 : ((a / 2 + 1).divisors.card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_divisors_pos_of_pos (Nat.succ_pos _)).ne'
  have hden_xy : (∏ i, (x i + y i + 1 : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hden_u : (∏ j, (u j + 1 : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hden_v : (∏ j, (v j + 1 : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  rw [hf_p, hf_q]
  push_cast
  field_simp
  ring

/-- For any natural numbers $k, l$ and exponent tuples $x, y : \mathrm{Fin}\,k \to \mathbb{N}$ and
$u, v : \mathrm{Fin}\,l \to \mathbb{N}$ with $x_i \ge 1$ and $u_j \ge 1$, the rational number
$\frac{4}{3} \prod_i f(x_i, y_i) \prod_j f(u_j, v_j)^{-1}$ belongs to `divisorRatioSet`. -/
theorem four_thirds_mul_prod_fKernel_mem_divisorRatioSet
    {k l : ℕ} {x : Fin k → ℕ} (y : Fin k → ℕ) {u : Fin l → ℕ} (v : Fin l → ℕ)
    (hx : ∀ i, 1 ≤ x i) (hu : ∀ j, 1 ≤ u j) :
    (4 / 3 : ℚ) * (∏ i, fKernel (x i) (y i)) * (∏ j, (fKernel (u j) (v j))⁻¹) ∈
      divisorRatioSet := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprime_nth : ∀ m : ℕ, (Nat.nth Nat.Prime m).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have hodd_succ : ∀ m : ℕ, Odd (Nat.nth Nat.Prime (m + 1)) := fun m ↦ by
    have hgt : 2 < Nat.nth Nat.Prime (m + 1) := by
      rw [← Nat.nth_prime_zero_eq_two]
      exact hmono (Nat.succ_pos m)
    exact (hprime_nth (m + 1)).odd_of_ne_two hgt.ne'
  let p : Fin k → ℕ := fun i ↦ Nat.nth Nat.Prime (i.1 + 1)
  let q : Fin l → ℕ := fun j ↦ Nat.nth Nat.Prime (k + j.1 + 1)
  have hp_inj : Function.Injective p := fun i₁ i₂ h ↦
    Fin.ext (Nat.succ_injective (hmono.injective h))
  have hq_inj : Function.Injective q := fun j₁ j₂ h ↦
    Fin.ext (Nat.add_left_cancel (Nat.succ_injective (hmono.injective h)))
  have hpq_ne : ∀ i j, p i ≠ q j := fun i j h ↦ by
    have heq := hmono.injective h
    omega
  exact four_thirds_mul_prod_mem_of_distinct_odd_primes
    (fun i ↦ hprime_nth (i.1 + 1)) (fun i ↦ hodd_succ i.1)
    (fun j ↦ hprime_nth (k + j.1 + 1)) (fun j ↦ hodd_succ (k + j.1))
    hp_inj hq_inj hpq_ne y v hx hu

/-- Every element of `generatedSubgroup` has its underlying positive rational value in
`divisorRatioSet`, establishing the inclusion $G \subseteq R$. -/
theorem coe_mem_divisorRatioSet_of_mem_generatedSubgroup {g : (ℚ≥0)ˣ}
    (hg : g ∈ generatedSubgroup) : ((g : ℚ≥0) : ℚ) ∈ divisorRatioSet := by
  obtain ⟨k, l, x, y, u, v, hx, -, hu, -, h⟩ :=
    exists_four_thirds_mul_prod_eq_of_mem_generatedSubgroup hg
  rw [h]
  exact four_thirds_mul_prod_fKernel_mem_divisorRatioSet y v hx hu

/-! ### Section 7 — Main Theorem & Erdős's Topological Density Corollary -/

/-- Every strictly positive rational number $x > 0$ belongs to `divisorRatioSet`. -/
theorem mem_divisorRatioSet_of_pos {x : ℚ} (hx : 0 < x) : x ∈ divisorRatioSet := by
  have htop : posRatUnit x hx ∈ generatedSubgroup := by
    rw [generatedSubgroup_eq_top]
    exact Subgroup.mem_top _
  simpa only [coe_posRatUnit] using coe_mem_divisorRatioSet_of_mem_generatedSubgroup htop

/-- The set `divisorRatioSet` of rational values attained infinitely often by $d(n + 1) / d(n)$
equals the open ray $(0, \infty) \subseteq \mathbb{Q}$. -/
theorem divisorRatioSet_eq_Ioi : divisorRatioSet = Set.Ioi (0 : ℚ) := by
  ext x
  exact ⟨pos_of_mem_divisorRatioSet, mem_divisorRatioSet_of_pos⟩

/-- For every positive rational number $x > 0$, there exist infinitely many positive integers
$n > 0$ such that $d(n + 1) / d(n) = x$. -/
theorem infinitely_many_consecutive_divisor_ratio {x : ℚ} (hx : 0 < x) :
    {n : ℕ | 0 < n ∧ ((n + 1).divisors.card : ℚ) / (n.divisors.card : ℚ) = x}.Infinite :=
  mem_divisorRatioSet_iff.mp (mem_divisorRatioSet_of_pos hx)

/-- Unrestricted natural-number version of `infinitely_many_consecutive_divisor_ratio`: for every
positive rational $x > 0$, infinitely many $n \in \mathbb{N}$ satisfy $d(n + 1) / d(n) = x$. -/
theorem infinitely_many_consecutive_divisor_ratio_nat {x : ℚ} (hx : 0 < x) :
    {n : ℕ | ((n + 1).divisors.card : ℚ) / (n.divisors.card : ℚ) = x}.Infinite :=
  mem_divisorRatioSet_iff_unrestricted.mp (mem_divisorRatioSet_of_pos hx)

/-- Arithmetic-function $\sigma_0$ formulation: for every positive rational $x > 0$, infinitely
many positive integers $n > 0$ satisfy $\sigma_0(n + 1) / \sigma_0(n) = x$. -/
theorem infinitely_many_consecutive_sigma_zero_ratio {x : ℚ} (hx : 0 < x) :
    {n : ℕ | 0 < n ∧ (σ 0 (n + 1) : ℚ) / (σ 0 n : ℚ) = x}.Infinite := by
  refine (infinitely_many_consecutive_divisor_ratio hx).mono ?_
  rintro n ⟨hn, hratio⟩
  simpa only [ArithmeticFunction.sigma_zero_apply] using ⟨hn, hratio⟩

/-- There exist infinitely many positive integers $n > 0$ with $d(n + 1) = d(n)$. -/
theorem infinitely_many_card_divisors_succ_eq :
    {n : ℕ | 0 < n ∧ (n + 1).divisors.card = n.divisors.card}.Infinite := by
  refine (infinitely_many_consecutive_divisor_ratio (one_pos : 0 < (1 : ℚ))).mono ?_
  rintro n ⟨hn, hratio⟩
  have hden : (n.divisors.card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_divisors_pos_of_pos hn).ne'
  exact ⟨hn, Nat.cast_inj.mp ((div_eq_one_iff_eq hden).mp hratio)⟩

/-- Every open subset $U \subseteq \mathbb{R}$ that intersects $(0, \infty)$ contains the real
consecutive divisor-count ratio $d(n + 1) / d(n)$ for infinitely many positive integers $n > 0$. -/
theorem infinite_consecutive_divisor_ratio_mem_of_isOpen {U : Set ℝ} (hU : IsOpen U)
    (hne : (U ∩ Set.Ioi (0 : ℝ)).Nonempty) :
    {n : ℕ | 0 < n ∧ ((n + 1).divisors.card : ℝ) / (n.divisors.card : ℝ) ∈ U}.Infinite := by
  obtain ⟨_, ⟨hxU, hx0⟩, q, rfl⟩ :=
    Rat.denseRange_cast.inter_open_nonempty (U ∩ Set.Ioi (0 : ℝ)) (hU.inter isOpen_Ioi) hne
  have hq_pos : 0 < q := Rat.cast_pos.mp hx0
  refine (infinitely_many_consecutive_divisor_ratio hq_pos).mono ?_
  rintro n ⟨hn, hratio⟩
  refine ⟨hn, ?_⟩
  have hreal : ((n + 1).divisors.card : ℝ) / (n.divisors.card : ℝ) = (q : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg ((↑) : ℚ → ℝ) hratio
  rwa [hreal]

/-- The topological closure in $\mathbb{R}$ of $\{d(n + 1) / d(n) : n > 0\}$ equals $[0, \infty)$,
confirming that the sequence of consecutive divisor-function ratios is dense in $(0, \infty)$. -/
theorem closure_image_consecutive_divisor_ratio_eq_Ici :
    closure ((fun n : ℕ ↦ ((n + 1).divisors.card : ℝ) / (n.divisors.card : ℝ)) ''
      {n : ℕ | 0 < n}) = Set.Ici (0 : ℝ) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_Ici
    rintro _ ⟨n, -, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    have hx_cl : x ∈ closure (Set.Ioi (0 : ℝ)) := by
      rwa [closure_Ioi]
    have hne : (U ∩ Set.Ioi (0 : ℝ)).Nonempty :=
      (mem_closure_iff.mp hx_cl) U hU hxU
    obtain ⟨n, hn, hnU⟩ := (infinite_consecutive_divisor_ratio_mem_of_isOpen hU hne).nonempty
    exact ⟨_, hnU, n, hn, rfl⟩

end DivisorRatio
