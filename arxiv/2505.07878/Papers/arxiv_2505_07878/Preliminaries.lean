module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze, "The sufficient
   conditions for insolvability of some Diophantine equations of $n$-th degree",
   arXiv:2505.07878 (arXiv:2505.07878v1), https://arxiv.org/abs/2505.07878. Original paper
   copyright (c) 2025 Eteri Samsonadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Totient

import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Preliminaries on Power-Sum Equations, Prime-Power Congruences, and φ-Divisors

Foundational definitions, counting lemmas, factorial and binomial `p`-adic valuation bounds,
prime-power congruences, and `φ`-divisors supporting the formalization of Eteri Samsonadze,
*The sufficient conditions for insolvability of some Diophantine equations of $n$-th degree*
(`arXiv:2505.07878v1`, <https://arxiv.org/abs/2505.07878>).

## Main declarations

* **Power sums and solution counts**:
  `powerSum`, `powerSum_def`, `powerSum_two`, `powerSum_smul`, `le_powerSum`,
  `solCount`, `solCount_def`, `solCount_eq_zero_iff`, `pos_solCount_iff`,
  `solCount_eq_of_equiv`, `solCount_le_of_injective`,
  `posSolCount`, `posSolCount_def`, `posSolCount_eq_zero_iff`,
  `pos_posSolCount_iff`,
  `powerSumSolCount`, `powerSumPosSolCount`, `powerSumSolCount_def`,
  `powerSumPosSolCount_def`, `finite_powerSum_sol`, `finite_powerSum_pos_sol`,
  `powerSumSolCount_eq_zero_iff`, `pos_powerSumSolCount_iff`,
  `powerSumPosSolCount_eq_zero_iff`, `pos_powerSumPosSolCount_iff`,
  `powerSumSolCount_le_mul_pow`,
  `exists_powerSum_eq_of_le`, `exists_powerSum_eq_mul_pow_of_le`.
* **Factorial valuations, binomial divisibility, and prime-power congruences**:
  `multiplicity_factorial_lt`, `padicValNat_factorial_lt`,
  `prime_factorization_factorial_lt`, `prime_pow_succ_dvd_choose_mul_pow`,
  `le_totient_prime_pow`, `succ_le_totient_prime_pow_succ`,
  `modEq_pow_totient_one_of_not_dvd`, `modEq_pow_totient_zero_of_dvd`,
  `two_pow_modEq_one_of_not_dvd`, `two_pow_modEq_zero_of_dvd`,
  `even_totient_prime_pow`, `zmod_pow_totient_div_two_of_not_dvd`,
  `zmod_pow_totient_div_two_of_dvd`.
* **`φ`-divisors and degrees**:
  `IsPhiDivisor`, `isPhiDivisor_def`, `isPhiDivisor_iff`,
  `IsPhiDivisor.pos`, `IsPhiDivisor.even`, `IsPhiDivisor.prime`,
  `even_of_prime_pow_totient_dvd`, `isPhiDivisor_iff_exists`,
  `bddAbove_phiDivisorExps`, `phiDivisorDeg`, `phiDivisorDeg_def`,
  `phiDivisorDeg_spec`, `isPhiDivisor_two_of_even`, `isPhiDivisor_three_of_even`,
  `isPhiDivisor_30_two`, `not_isPhiDivisor_30_five`,
  `phiDivisorDeg_6_two`, `phiDivisorDeg_6_three`.

## Source correspondence

`main.tex` (`arXiv:2505.07878v1`):

* Section 1 (`\label{intro}`, ll. 64–99, `\eqref{eq-1-1}`–`\eqref{eq-1-2}`):
  `powerSum`, `solCount`, `posSolCount`, `powerSumSolCount`,
  `powerSumPosSolCount`, and the scaling monotonicity inequality
  `powerSumSolCount_le_mul_pow` (also l. 136).
* Section 2:
  * `\label{lem-2-2}` (ll. 184–192): `multiplicity_factorial_lt`,
    `padicValNat_factorial_lt`, `prime_factorization_factorial_lt`.
  * `\label{lem-2-3}` (ll. 194–206, `\eqref{eq-2-7}`): `prime_pow_succ_dvd_choose_mul_pow`.
  * `\eqref{eq-2-8}` and `\eqref{eq-2-9}` (ll. 208–216):
    `modEq_pow_totient_one_of_not_dvd`, `modEq_pow_totient_zero_of_dvd`.
  * Totient lower bound in the proof of `\label{prop-2}` (l. 243):
    `le_totient_prime_pow`, `succ_le_totient_prime_pow_succ`.
  * `\label{defn-1}` (ll. 283–285, and l. 84): `IsPhiDivisor`, `phiDivisorDeg`,
    `even_of_prime_pow_totient_dvd`, `isPhiDivisor_iff_exists`,
    `bddAbove_phiDivisorExps`, `phiDivisorDeg_spec`,
    `isPhiDivisor_two_of_even`, `isPhiDivisor_three_of_even`, and concrete witnesses
    `isPhiDivisor_30_two`, `not_isPhiDivisor_30_five`,
    `phiDivisorDeg_6_two`, `phiDivisorDeg_6_three`.
* Section 3 & Section 4:
  * Trivial solvability for `b ≤ m` (ll. 380, 488): `exists_powerSum_eq_of_le`,
    `exists_powerSum_eq_mul_pow_of_le`.
  * Congruences modulo `2 ^ (k + 2)` (ll. 434–436): `two_pow_modEq_one_of_not_dvd`,
    `two_pow_modEq_zero_of_dvd`.
  * Half-totient congruences modulo odd prime powers (l. 457):
    `even_totient_prime_pow`, `zmod_pow_totient_div_two_of_not_dvd`,
    `zmod_pow_totient_div_two_of_dvd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_07878

open scoped Nat

section PowerSum

/-- The sum of the `n`-th powers `∑ i : Fin m, x i ^ n` of an `m`-tuple of natural numbers. -/
def powerSum (m n : ℕ) (x : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, x i ^ n

/-- Definitional unfolding of `powerSum`. -/
theorem powerSum_def (m n : ℕ) (x : Fin m → ℕ) :
    powerSum m n x = ∑ i : Fin m, x i ^ n := by
  rfl

/-- Evaluation of `powerSum` in two variables. -/
@[simp]
theorem powerSum_two (n : ℕ) (x : Fin 2 → ℕ) :
    powerSum 2 n x = x 0 ^ n + x 1 ^ n := by
  simp [powerSum, Fin.sum_univ_two]

/-- Scaling a tuple by `c` multiplies its `n`-th power sum by `c ^ n`. -/
@[simp]
theorem powerSum_smul (m n c : ℕ) (x : Fin m → ℕ) :
    powerSum m n (fun i ↦ c * x i) = c ^ n * powerSum m n x := by
  simp [powerSum, mul_pow, Finset.mul_sum]

/-- Every coordinate of `x` is bounded above by `powerSum m n x` whenever `1 ≤ n`. -/
theorem le_powerSum {m n : ℕ} {x : Fin m → ℕ} (hn : 1 ≤ n) (i : Fin m) :
    x i ≤ powerSum m n x := by
  rw [powerSum_def]
  calc
    x i ≤ x i ^ n := Nat.le_self_pow (by omega) (x i)
    _ ≤ ∑ j : Fin m, x j ^ n :=
      Finset.single_le_sum (f := fun j ↦ x j ^ n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The number of nonnegative integer solutions `x : Fin m → ℕ` to `f x = d`. -/
noncomputable def solCount {α : Type*} (m : ℕ) (f : (Fin m → ℕ) → α) (d : α) : ℕ :=
  Nat.card {x : Fin m → ℕ // f x = d}

/-- Definitional unfolding of `solCount`. -/
theorem solCount_def {α : Type*} (m : ℕ) (f : (Fin m → ℕ) → α) (d : α) :
    solCount m f d = Nat.card {x : Fin m → ℕ // f x = d} := by
  rfl

/-- When the solution set `{x : Fin m → ℕ // f x = d}` is finite, `solCount m f d = 0` holds if
and only if no solution exists. -/
theorem solCount_eq_zero_iff {α : Type*} {m : ℕ} {f : (Fin m → ℕ) → α} {d : α}
    [Finite {x : Fin m → ℕ // f x = d}] :
    solCount m f d = 0 ↔ ¬ ∃ x : Fin m → ℕ, f x = d := by
  rw [solCount, Finite.card_eq_zero_iff, isEmpty_subtype, not_exists]

/-- When the solution set `{x : Fin m → ℕ // f x = d}` is finite, `0 < solCount m f d` holds if
and only if a solution exists. -/
theorem pos_solCount_iff {α : Type*} {m : ℕ} {f : (Fin m → ℕ) → α} {d : α}
    [Finite {x : Fin m → ℕ // f x = d}] :
    0 < solCount m f d ↔ ∃ x : Fin m → ℕ, f x = d := by
  rw [solCount, Finite.card_pos_iff, nonempty_subtype]

/-- Equivalent solution sets have equal `solCount`. -/
theorem solCount_eq_of_equiv {α β : Type*} {m k : ℕ} {f : (Fin m → ℕ) → α}
    {g : (Fin k → ℕ) → β} {d : α} {e : β}
    (h : {x : Fin m → ℕ // f x = d} ≃ {y : Fin k → ℕ // g y = e}) :
    solCount m f d = solCount k g e := by
  exact Nat.card_congr h

/-- An injection into a finite solution set yields an inequality on `solCount`. -/
theorem solCount_le_of_injective {α β : Type*} {m k : ℕ} {f : (Fin m → ℕ) → α}
    {g : (Fin k → ℕ) → β} {d : α} {e : β} [Finite {y : Fin k → ℕ // g y = e}]
    (ι : {x : Fin m → ℕ // f x = d} → {y : Fin k → ℕ // g y = e})
    (hι : Function.Injective ι) :
    solCount m f d ≤ solCount k g e := by
  exact Nat.card_le_card_of_injective ι hι

/-- The number of strictly positive integer solutions `x : Fin m → ℕ` (with `0 < x i` for all
`i`) to `f x = d`. -/
noncomputable def posSolCount {α : Type*} (m : ℕ) (f : (Fin m → ℕ) → α) (d : α) : ℕ :=
  Nat.card {x : Fin m → ℕ // (∀ i, 0 < x i) ∧ f x = d}

/-- Definitional unfolding of `posSolCount`. -/
theorem posSolCount_def {α : Type*} (m : ℕ) (f : (Fin m → ℕ) → α) (d : α) :
    posSolCount m f d = Nat.card {x : Fin m → ℕ // (∀ i, 0 < x i) ∧ f x = d} := by
  rfl

/-- When the positive solution set is finite, `posSolCount m f d = 0` holds if and only if no
strictly positive solution exists. -/
theorem posSolCount_eq_zero_iff {α : Type*} {m : ℕ} {f : (Fin m → ℕ) → α} {d : α}
    [Finite {x : Fin m → ℕ // (∀ i, 0 < x i) ∧ f x = d}] :
    posSolCount m f d = 0 ↔ ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ f x = d := by
  rw [posSolCount, Finite.card_eq_zero_iff, isEmpty_subtype, not_exists]

/-- When the positive solution set is finite, `0 < posSolCount m f d` holds if and only if a
strictly positive solution exists. -/
theorem pos_posSolCount_iff {α : Type*} {m : ℕ} {f : (Fin m → ℕ) → α} {d : α}
    [Finite {x : Fin m → ℕ // (∀ i, 0 < x i) ∧ f x = d}] :
    0 < posSolCount m f d ↔ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ f x = d := by
  rw [posSolCount, Finite.card_pos_iff, nonempty_subtype]

/-- The number of nonnegative integer solutions to `powerSum m n x = b`. -/
noncomputable def powerSumSolCount (m n b : ℕ) : ℕ :=
  solCount m (powerSum m n) b

/-- Definitional unfolding of `powerSumSolCount`. -/
theorem powerSumSolCount_def (m n b : ℕ) :
    powerSumSolCount m n b = solCount m (powerSum m n) b := by
  rfl

/-- The number of strictly positive integer solutions to `powerSum m n x = b`. -/
noncomputable def powerSumPosSolCount (m n b : ℕ) : ℕ :=
  posSolCount m (powerSum m n) b

/-- Definitional unfolding of `powerSumPosSolCount`. -/
theorem powerSumPosSolCount_def (m n b : ℕ) :
    powerSumPosSolCount m n b = posSolCount m (powerSum m n) b := by
  rfl

/-- For `1 ≤ n`, the set of nonnegative integer solutions to `powerSum m n x = b` is finite. -/
theorem finite_powerSum_sol (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) :
    Finite {x : Fin m → ℕ // powerSum m n x = b} := by
  refine Finite.of_injective
    (fun x : {x : Fin m → ℕ // powerSum m n x = b} ↦ fun i : Fin m ↦
      (⟨x.1 i, Nat.lt_succ_of_le ((le_powerSum hn i).trans_eq x.2)⟩ : Fin (b + 1)))
    fun x y h ↦ Subtype.ext (funext fun i ↦ Fin.ext_iff.mp (congr_fun h i))

/-- For `1 ≤ n`, the set of strictly positive integer solutions to `powerSum m n x = b` is
finite. -/
theorem finite_powerSum_pos_sol (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) :
    Finite {x : Fin m → ℕ // (∀ i, 0 < x i) ∧ powerSum m n x = b} := by
  have : Finite {x : Fin m → ℕ // powerSum m n x = b} := finite_powerSum_sol m hn b
  refine Finite.of_injective
    (fun x : {x : Fin m → ℕ // (∀ i, 0 < x i) ∧ powerSum m n x = b} ↦
      (⟨x.1, x.2.2⟩ : {x : Fin m → ℕ // powerSum m n x = b}))
    fun x y h ↦ Subtype.ext (congrArg (fun z : {x : Fin m → ℕ // powerSum m n x = b} ↦ z.1) h)

/-- For `1 ≤ n`, `powerSumSolCount m n b = 0` if and only if `powerSum m n x = b` has no
nonnegative integer solution. -/
theorem powerSumSolCount_eq_zero_iff {m n b : ℕ} (hn : 1 ≤ n) :
    powerSumSolCount m n b = 0 ↔ ¬ ∃ x : Fin m → ℕ, powerSum m n x = b := by
  have : Finite {x : Fin m → ℕ // powerSum m n x = b} := finite_powerSum_sol m hn b
  exact solCount_eq_zero_iff

/-- For `1 ≤ n`, `0 < powerSumSolCount m n b` if and only if `powerSum m n x = b` has a
nonnegative integer solution. -/
theorem pos_powerSumSolCount_iff {m n b : ℕ} (hn : 1 ≤ n) :
    0 < powerSumSolCount m n b ↔ ∃ x : Fin m → ℕ, powerSum m n x = b := by
  have : Finite {x : Fin m → ℕ // powerSum m n x = b} := finite_powerSum_sol m hn b
  exact pos_solCount_iff

/-- For `1 ≤ n`, `powerSumPosSolCount m n b = 0` if and only if `powerSum m n x = b` has no
strictly positive integer solution. -/
theorem powerSumPosSolCount_eq_zero_iff {m n b : ℕ} (hn : 1 ≤ n) :
    powerSumPosSolCount m n b = 0 ↔
      ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ powerSum m n x = b := by
  have : Finite {x : Fin m → ℕ // (∀ i, 0 < x i) ∧ powerSum m n x = b} :=
    finite_powerSum_pos_sol m hn b
  exact posSolCount_eq_zero_iff

/-- For `1 ≤ n`, `0 < powerSumPosSolCount m n b` if and only if `powerSum m n x = b` has a
strictly positive integer solution. -/
theorem pos_powerSumPosSolCount_iff {m n b : ℕ} (hn : 1 ≤ n) :
    0 < powerSumPosSolCount m n b ↔
      ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ powerSum m n x = b := by
  have : Finite {x : Fin m → ℕ // (∀ i, 0 < x i) ∧ powerSum m n x = b} :=
    finite_powerSum_pos_sol m hn b
  exact pos_posSolCount_iff

/-- Scaling solutions by `c ≥ 1` embeds the solution set of `powerSum m n x = b` into that of
`powerSum m n y = b * c ^ n`, so `powerSumSolCount m n b ≤ powerSumSolCount m n (b * c ^ n)` for
`1 ≤ n` and `1 ≤ c`. -/
theorem powerSumSolCount_le_mul_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    powerSumSolCount m n b ≤ powerSumSolCount m n (b * c ^ n) := by
  have : Finite {y : Fin m → ℕ // powerSum m n y = b * c ^ n} :=
    finite_powerSum_sol m hn (b * c ^ n)
  refine solCount_le_of_injective
    (fun x : {x : Fin m → ℕ // powerSum m n x = b} ↦
      ⟨fun i ↦ c * x.1 i, by rw [powerSum_smul, x.2, mul_comm]⟩) ?_
  intro x y h
  refine Subtype.ext (funext fun i ↦ Nat.mul_left_cancel (by omega : 0 < c) ?_)
  exact congr_fun (congrArg Subtype.val h) i

/-- When `1 ≤ n` and `b ≤ m`, the equation `powerSum m n x = b` has a `{0, 1}`-valued
solution. -/
theorem exists_powerSum_eq_of_le {m n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ m) :
    ∃ x : Fin m → ℕ, powerSum m n x = b := by
  refine ⟨fun i ↦ if (i : ℕ) < b then 1 else 0, ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [powerSum_def]
  simp only [apply_ite (· ^ n), one_pow, zero_pow hn0]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < b then 1 else 0)]
  simp only [Finset.sum_boole, Nat.cast_id]
  have hfilter : Finset.filter (fun i ↦ i < b) (Finset.range m) = Finset.range b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.card_range]

/-- When `1 ≤ n` and `b ≤ m`, the equation `powerSum m n x = b * c ^ n` has a `{0, c}`-valued
solution. -/
theorem exists_powerSum_eq_mul_pow_of_le {m n b c : ℕ} (hn : 1 ≤ n) (hb : b ≤ m) :
    ∃ x : Fin m → ℕ, powerSum m n x = b * c ^ n := by
  obtain ⟨x, hx⟩ := exists_powerSum_eq_of_le hn hb
  exact ⟨fun i ↦ c * x i, by rw [powerSum_smul, hx, mul_comm]⟩

end PowerSum

section ValuationsAndCongruences

/-- For any prime `p` and `1 ≤ n`, the `p`-adic multiplicity of `n !` is strictly less than `n`. -/
theorem multiplicity_factorial_lt {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    multiplicity p n ! < n := by
  have : Fact p.Prime := ⟨hp⟩
  exact multiplicity_factorial_lt_of_ne_zero p (by omega)

/-- For any prime `p` and `1 ≤ n`, `padicValNat p n ! < n`. -/
theorem padicValNat_factorial_lt {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    padicValNat p n ! < n := by
  rw [Nat.padicValNat_def]
  exact multiplicity_factorial_lt hn hp

/-- If `n ! = ∏ i : Fin l, p i ^ k i` is a factorization into distinct primes `p i` with
`1 ≤ n`, then every exponent satisfies `k i < n`. -/
theorem prime_factorization_factorial_lt {n l : ℕ} (hn : 1 ≤ n) {p k : Fin l → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p)
    (hfac : n ! = ∏ i, p i ^ k i) (i : Fin l) :
    k i < n := by
  have hnz : ∀ j ∈ Finset.univ, p j ^ k j ≠ 0 := fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
  have hfac_eval : (n !).factorization (p i) = (∏ j : Fin l, p j ^ k j).factorization (p i) :=
    congrArg (fun m ↦ m.factorization (p i)) hfac
  rw [Nat.factorization_prod_apply hnz] at hfac_eval
  have hsum : ∑ j : Fin l, (p j ^ k j).factorization (p i) = k i := by
    rw [Finset.sum_eq_single i]
    · simp [(hp i).factorization_self]
    · intro j _ hj
      have hne : p j ≠ p i := fun h ↦ hj (hpinj h)
      simp [Nat.factorization_pow, (hp j).factorization, hne.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum, Nat.factorization_def _ (hp i)] at hfac_eval
  rw [← hfac_eval]
  exact multiplicity_factorial_lt hn (hp i)

/-- If `p` is prime, `1 ≤ k`, `p ^ k ∣ n`, and `1 ≤ j ≤ n - 1`, then
`p ^ (k + 1) ∣ n.choose j * p ^ (n - j)`. -/
theorem prime_pow_succ_dvd_choose_mul_pow {p k n j : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hpn : p ^ k ∣ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    p ^ (k + 1) ∣ n.choose j * p ^ (n - j) := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨r, rfl⟩
  have hn2 : 2 ≤ n := by omega
  have hjn_le : j ≤ n := by omega
  have hmj : 1 ≤ n - j := by omega
  have hchoose_nz : n.choose j ≠ 0 := (Nat.choose_pos hjn_le).ne'
  have hpow_nz : p ^ (n - j) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hprod_nz : n.choose j * p ^ (n - j) ≠ 0 := mul_ne_zero hchoose_nz hpow_nz
  have hdesc : (n - j)! * n.choose j = n * (n - 1).descFactorial (n - j - 1) := by
    rw [← Nat.choose_symm hjn_le, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hsub : (n - 1 + 1).descFactorial (n - j - 1 + 1) =
        (n - 1 + 1) * (n - 1).descFactorial (n - j - 1) :=
      Nat.succ_descFactorial_succ (n - 1) (n - j - 1)
    rw [show n - 1 + 1 = n by omega, show n - j - 1 + 1 = n - j by omega] at hsub
    exact hsub
  have hid : (n - j)! * (n.choose j * p ^ (n - j)) =
      n * (n - 1).descFactorial (n - j - 1) * p ^ (n - j) := by
    calc
      (n - j)! * (n.choose j * p ^ (n - j)) = (n - j)! * n.choose j * p ^ (n - j) := by
        rw [mul_assoc]
      _ = n * (n - 1).descFactorial (n - j - 1) * p ^ (n - j) := by rw [hdesc]
  have : Fact p.Prime := ⟨hp⟩
  have hdesc_nz : (n - 1).descFactorial (n - j - 1) ≠ 0 :=
    (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hmult_eq : multiplicity p (n - j)! + multiplicity p (n.choose j * p ^ (n - j)) =
      multiplicity p n + multiplicity p ((n - 1).descFactorial (n - j - 1)) + (n - j) := by
    have h1 := congrArg (multiplicity p) hid
    rw [Nat.multiplicity_mul (Nat.factorial_ne_zero _) hprod_nz,
      Nat.multiplicity_mul (mul_ne_zero (by omega) hdesc_nz) hpow_nz,
      Nat.multiplicity_mul (by omega) hdesc_nz, Nat.multiplicity_prime_pow] at h1
    exact h1
  have hk_le : r + 1 ≤ multiplicity p n := (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mp hpn
  have hfact_lt : multiplicity p (n - j)! < n - j := multiplicity_factorial_lt hmj hp
  have hle : r + 1 + 1 ≤ multiplicity p (n.choose j * p ^ (n - j)) := by omega
  exact (multiplicity_dvd_iff_le hprod_nz).mpr hle

/-- For any prime `p` and `1 ≤ k`, `k ≤ (p ^ k).totient`. -/
theorem le_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    k ≤ (p ^ k).totient := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  rw [Nat.totient_prime_pow_succ hp m]
  have hm_lt : m < p ^ m := Nat.lt_pow_self hp.one_lt
  have hp1 : 1 ≤ p - 1 := Nat.le_sub_one_of_lt hp.one_lt
  calc
    m + 1 ≤ p ^ m := hm_lt
    _ = p ^ m * 1 := (mul_one _).symm
    _ ≤ p ^ m * (p - 1) := Nat.mul_le_mul_left _ hp1

/-- For any prime `p` and `1 ≤ k`, `k + 1 ≤ (p ^ (k + 1)).totient`. -/
theorem succ_le_totient_prime_pow_succ {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    k + 1 ≤ (p ^ (k + 1)).totient :=
  le_totient_prime_pow hp (Nat.le_succ_of_le hk)

/-- Euler's theorem at a prime power: if `p` is prime, `1 ≤ k`, and `¬ p ∣ x`, then
`x ^ (p ^ k).totient ≡ 1 [MOD p ^ k]`. -/
theorem modEq_pow_totient_one_of_not_dvd {p k x : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ p ∣ x) :
    x ^ (p ^ k).totient ≡ 1 [MOD p ^ k] := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  exact Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr hx).symm.pow_right (m + 1))

/-- If `p` is prime, `1 ≤ k`, and `p ∣ x`, then `x ^ (p ^ k).totient ≡ 0 [MOD p ^ k]`. -/
theorem modEq_pow_totient_zero_of_dvd {p k x : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hx : p ∣ x) :
    x ^ (p ^ k).totient ≡ 0 [MOD p ^ k] := by
  rw [Nat.modEq_zero_iff_dvd]
  exact (pow_dvd_pow_of_dvd hx k).trans (Nat.pow_dvd_pow x (le_totient_prime_pow hp hk))

/-- For `1 ≤ k` and odd `x` (`¬ 2 ∣ x`), `x ^ 2 ^ k ≡ 1 [MOD 2 ^ (k + 2)]`. -/
theorem two_pow_modEq_one_of_not_dvd {k x : ℕ} (hk : 1 ≤ k) (hx : ¬ 2 ∣ x) :
    x ^ 2 ^ k ≡ 1 [MOD 2 ^ (k + 2)] := by
  have hcop : Nat.Coprime x (2 ^ (k + 2)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hx).symm.pow_right (k + 2)
  have hpow := ArithmeticFunction.pow_carmichael (ZMod.unitOfCoprime x hcop)
  rw [ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega),
    show k + 2 - 2 = k by omega] at hpow
  have hval : ((x : ZMod (2 ^ (k + 2))) ^ 2 ^ k) = (1 : ℕ) := by
    simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val hpow
  rw [← Nat.cast_pow] at hval
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hval

/-- For `2 ≤ k` and even `x` (`2 ∣ x`), `x ^ 2 ^ k ≡ 0 [MOD 2 ^ (k + 2)]`. -/
theorem two_pow_modEq_zero_of_dvd {k x : ℕ} (hk : 2 ≤ k) (hx : 2 ∣ x) :
    x ^ 2 ^ k ≡ 0 [MOD 2 ^ (k + 2)] := by
  have hk_le : k + 2 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      calc
        m + 1 + 2 = (m + 2) + 1 := by omega
        _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih h1
        _ = 2 ^ (m + 1) := by ring
  rw [Nat.modEq_zero_iff_dvd]
  exact (pow_dvd_pow_of_dvd hx (k + 2)).trans (Nat.pow_dvd_pow x hk_le)

/-- For a prime `p` and `1 ≤ k` with `3 ≤ p ^ k`, `(p ^ k).totient` is even. -/
theorem even_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hpk : 3 ≤ p ^ k) (hk : 1 ≤ k) :
    Even (p ^ k).totient := by
  rw [Nat.totient_prime_pow hp hk]
  rcases hp.eq_two_or_odd with rfl | hodd
  · have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k ≤ 1 := by omega
      have hle : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hk1
      omega
    have h2 : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
    exact Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2 _))
  · have heven_pred : Even (p - 1) := by
      rw [Nat.even_iff]
      omega
    exact heven_pred.mul_left _

private theorem zmod_eq_one_or_neg_one_of_sq_eq_one {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {y : ZMod (p ^ k)} (hy : y ^ 2 = 1) : y = 1 ∨ y = -1 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set z : ℤ := (y.val : ℤ)
  have hz : (z : ZMod (p ^ k)) = y := by simp [z]
  have hzero : (((z - 1) * (z + 1) : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    rw [hz]
    linear_combination hy
  have hdvd : (p : ℤ) ^ k ∣ (z - 1) * (z + 1) := by
    simpa [Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mp hzero
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases h1 : (p : ℤ) ∣ z - 1
  · have h2 : ¬ (p : ℤ) ∣ z + 1 := by
      intro h2
      have hdiff : (p : ℤ) ∣ (z + 1) - (z - 1) := Int.dvd_sub h2 h1
      have htwo : (p : ℤ) ∣ (2 : ℕ) := by simpa using hdiff
      have hp2 : p ∣ 2 := Int.natCast_dvd_natCast.mp htwo
      have : p ≤ 2 := Nat.le_of_dvd (by omega) hp2
      omega
    have hcop : IsCoprime ((p : ℤ) ^ k) (z + 1) :=
      (hpZ.irreducible.coprime_iff_not_dvd.mpr h2).pow_left
    have hdvd1 : (p : ℤ) ^ k ∣ z - 1 := hcop.dvd_of_dvd_mul_right hdvd
    have hz1 : ((z - 1 : ℤ) : ZMod (p ^ k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hdvd1)
    left
    push_cast at hz1
    rw [hz] at hz1
    exact sub_eq_zero.mp hz1
  · have hcop : IsCoprime ((p : ℤ) ^ k) (z - 1) :=
      (hpZ.irreducible.coprime_iff_not_dvd.mpr h1).pow_left
    have hdvd2 : (p : ℤ) ^ k ∣ z + 1 := hcop.dvd_of_dvd_mul_left hdvd
    have hz2 : ((z + 1 : ℤ) : ZMod (p ^ k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hdvd2)
    right
    push_cast at hz2
    rw [hz] at hz2
    exact eq_neg_of_add_eq_zero_left hz2

/-- For a prime `p ≥ 3`, `1 ≤ k`, and `¬ p ∣ x`, the half-totient power
`(x : ZMod (p ^ k)) ^ ((p ^ k).totient / 2)` is `1` or `-1`. -/
theorem zmod_pow_totient_div_two_of_not_dvd {p k x : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : 1 ≤ k) (hx : ¬ p ∣ x) :
    (x : ZMod (p ^ k)) ^ ((p ^ k).totient / 2) = 1 ∨
      (x : ZMod (p ^ k)) ^ ((p ^ k).totient / 2) = -1 := by
  have hpk : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow (by omega : k ≠ 0) p)
  have heven : Even (p ^ k).totient := even_totient_prime_pow hp hpk hk
  have hmul : (p ^ k).totient / 2 * 2 = (p ^ k).totient := Nat.div_mul_cancel heven.two_dvd
  have hmod : x ^ (p ^ k).totient ≡ 1 [MOD p ^ k] := modEq_pow_totient_one_of_not_dvd hp hk hx
  have hsq : ((x : ZMod (p ^ k)) ^ ((p ^ k).totient / 2)) ^ 2 = 1 := by
    rw [← pow_mul, hmul, ← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff _ 1 (p ^ k)).mpr hmod
  exact zmod_eq_one_or_neg_one_of_sq_eq_one hp hp3 hsq

/-- For a prime `p ≥ 3`, `1 ≤ k`, and `p ∣ x`, `(x : ZMod (p ^ k)) ^ ((p ^ k).totient / 2) = 0`. -/
theorem zmod_pow_totient_div_two_of_dvd {p k x : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : 1 ≤ k) (hx : p ∣ x) :
    (x : ZMod (p ^ k)) ^ ((p ^ k).totient / 2) = 0 := by
  have hle : k ≤ (p ^ k).totient / 2 := by
    rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
    rw [Nat.totient_prime_pow_succ hp m]
    have hp2 : 2 ≤ p - 1 := by omega
    have hmul : 2 * p ^ m ≤ p ^ m * (p - 1) := by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ hp2
    have hlt : m < p ^ m := Nat.lt_pow_self hp.one_lt
    exact le_trans hlt ((Nat.le_div_iff_mul_le zero_lt_two).mpr (by simpa [mul_comm] using hmul))
  have hdvd : p ^ k ∣ x ^ ((p ^ k).totient / 2) :=
    (pow_dvd_pow_of_dvd hx k).trans (Nat.pow_dvd_pow x hle)
  rw [← Nat.cast_pow]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd

end ValuationsAndCongruences

section PhiDivisor

/-- A prime `p` is a `φ`-divisor of `n` if `n` is a positive even natural number and there exists
`k ≥ 1` with `p ^ k ≥ 3` such that `φ (p ^ k) ∣ n`. -/
def IsPhiDivisor (n p : ℕ) : Prop :=
  0 < n ∧ Even n ∧ p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ 3 ≤ p ^ k ∧ (p ^ k).totient ∣ n

/-- Definitional unfolding of `IsPhiDivisor`. -/
theorem isPhiDivisor_def (n p : ℕ) :
    IsPhiDivisor n p =
      (0 < n ∧ Even n ∧ p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ 3 ≤ p ^ k ∧ (p ^ k).totient ∣ n) := by
  rfl

/-- Characterization of `IsPhiDivisor`. -/
@[simp, grind =]
theorem isPhiDivisor_iff {n p : ℕ} :
    IsPhiDivisor n p ↔
      0 < n ∧ Even n ∧ p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ 3 ≤ p ^ k ∧ (p ^ k).totient ∣ n := by
  rfl

/-- Positivity of `n` from `IsPhiDivisor n p`. -/
theorem IsPhiDivisor.pos {n p : ℕ} (h : IsPhiDivisor n p) : 0 < n := by
  exact h.1

/-- Evenness of `n` from `IsPhiDivisor n p`. -/
theorem IsPhiDivisor.even {n p : ℕ} (h : IsPhiDivisor n p) : Even n := by
  exact h.2.1

/-- Primality of `p` from `IsPhiDivisor n p`. -/
theorem IsPhiDivisor.prime {n p : ℕ} (h : IsPhiDivisor n p) : p.Prime := by
  exact h.2.2.1

/-- If `p` is prime, `1 ≤ k`, `3 ≤ p ^ k`, and `(p ^ k).totient ∣ n`, then `n` is even. -/
theorem even_of_prime_pow_totient_dvd {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpk : 3 ≤ p ^ k)
    (hdvd : (p ^ k).totient ∣ n) : Even n :=
  Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd ((even_totient_prime_pow hp hpk hk).two_dvd.trans hdvd))

/-- For `0 < n`, `IsPhiDivisor n p` holds if and only if `p` is prime and there exists `k ≥ 1`
with `3 ≤ p ^ k` and `(p ^ k).totient ∣ n` (evenness of `n` is automatic). -/
theorem isPhiDivisor_iff_exists {n p : ℕ} (hn : 0 < n) :
    IsPhiDivisor n p ↔ p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ 3 ≤ p ^ k ∧ (p ^ k).totient ∣ n := by
  refine ⟨fun ⟨_, _, hp, hex⟩ ↦ ⟨hp, hex⟩, fun ⟨hp, k, hk, hpk, hdvd⟩ ↦ ?_⟩
  exact ⟨hn, even_of_prime_pow_totient_dvd hp hk hpk hdvd, hp, k, hk, hpk, hdvd⟩

/-- For `0 < n` and prime `p`, the set of exponents `k ≥ 1` with `3 ≤ p ^ k` and
`(p ^ k).totient ∣ n` is bounded above. -/
theorem bddAbove_phiDivisorExps {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    BddAbove {k : ℕ | 1 ≤ k ∧ 3 ≤ p ^ k ∧ (p ^ k).totient ∣ n} :=
  ⟨n, fun _ ⟨hk, _, hdvd⟩ ↦ (le_totient_prime_pow hp hk).trans (Nat.le_of_dvd hn hdvd)⟩

/-- The degree of a `φ`-divisor `p` of `n`: the greatest `k ≥ 1` such that `3 ≤ p ^ k` and
`(p ^ k).totient ∣ n`. -/
noncomputable def phiDivisorDeg (n p : ℕ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ 3 ≤ p ^ k ∧ (p ^ k).totient ∣ n}

/-- Definitional unfolding of `phiDivisorDeg`. -/
theorem phiDivisorDeg_def (n p : ℕ) :
    phiDivisorDeg n p = sSup {k : ℕ | 1 ≤ k ∧ 3 ≤ p ^ k ∧ (p ^ k).totient ∣ n} := by
  rfl

/-- If `IsPhiDivisor n p`, then `phiDivisorDeg n p` satisfies `1 ≤ phiDivisorDeg n p`,
`3 ≤ p ^ phiDivisorDeg n p`, `(p ^ phiDivisorDeg n p).totient ∣ n`, and is maximal among all
such exponents `k`. -/
theorem phiDivisorDeg_spec {n p : ℕ} (h : IsPhiDivisor n p) :
    1 ≤ phiDivisorDeg n p ∧ 3 ≤ p ^ phiDivisorDeg n p ∧
      (p ^ phiDivisorDeg n p).totient ∣ n ∧
      ∀ k, 1 ≤ k → 3 ≤ p ^ k → (p ^ k).totient ∣ n → k ≤ phiDivisorDeg n p := by
  rcases h with ⟨hn, _, hp, k₀, hk₀, hpk₀, hdvd₀⟩
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ 3 ≤ p ^ k ∧ (p ^ k).totient ∣ n}
  have hne : S.Nonempty := ⟨k₀, hk₀, hpk₀, hdvd₀⟩
  have hbdd : BddAbove S := bddAbove_phiDivisorExps hn hp
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun k hk hpk hdvd ↦ ?_⟩
  exact le_csSup hbdd ⟨hk, hpk, hdvd⟩

/-- The prime `2` is a `φ`-divisor of every positive even natural number (using `k = 2`). -/
theorem isPhiDivisor_two_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    IsPhiDivisor n 2 := by
  refine ⟨hn, heven, Nat.prime_two, 2, by decide, by decide, ?_⟩
  rw [Nat.totient_prime_pow Nat.prime_two (by decide)]
  norm_num
  exact heven.two_dvd

/-- The prime `3` is a `φ`-divisor of every positive even natural number (using `k = 1`). -/
theorem isPhiDivisor_three_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    IsPhiDivisor n 3 := by
  refine ⟨hn, heven, Nat.prime_three, 1, by decide, by decide, ?_⟩
  rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
  norm_num
  exact heven.two_dvd

/-- Concrete positive witness: `2` is a `φ`-divisor of `30`. -/
theorem isPhiDivisor_30_two : IsPhiDivisor 30 2 :=
  isPhiDivisor_two_of_even (by decide) (by decide)

/-- Concrete negative witness: `5` is not a `φ`-divisor of `30`. -/
theorem not_isPhiDivisor_30_five : ¬ IsPhiDivisor 30 5 := by
  rintro ⟨_, _, _, k, hk, _, hdvd⟩
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  rw [Nat.totient_prime_pow_succ Nat.prime_five m] at hdvd
  have h4 : 4 ∣ 30 := (dvd_mul_left 4 (5 ^ m)).trans hdvd
  norm_num at h4

/-- Concrete degree witness: the `φ`-divisor degree of `2` in `6` is `2`. -/
theorem phiDivisorDeg_6_two : phiDivisorDeg 6 2 = 2 := by
  have hphi : IsPhiDivisor 6 2 := isPhiDivisor_two_of_even (by decide) (by decide)
  obtain ⟨hd1, _, hdvd, hmax⟩ := phiDivisorDeg_spec hphi
  have h2 : 2 ≤ phiDivisorDeg 6 2 := hmax 2 (by decide) (by decide) (by decide)
  by_contra hne
  have h3 : 3 ≤ phiDivisorDeg 6 2 := by omega
  rcases Nat.exists_eq_add_of_le' hd1 with ⟨m, hm⟩
  have hm2 : 2 ≤ m := by omega
  rw [hm, Nat.totient_prime_pow_succ Nat.prime_two m] at hdvd
  norm_num at hdvd
  have h4 : 4 ∣ 6 := (pow_dvd_pow 2 hm2).trans hdvd
  norm_num at h4

/-- Concrete degree witness: the `φ`-divisor degree of `3` in `6` is `2`. -/
theorem phiDivisorDeg_6_three : phiDivisorDeg 6 3 = 2 := by
  have hphi : IsPhiDivisor 6 3 := isPhiDivisor_three_of_even (by decide) (by decide)
  obtain ⟨hd1, _, hdvd, hmax⟩ := phiDivisorDeg_spec hphi
  have h2 : 2 ≤ phiDivisorDeg 6 3 := hmax 2 (by decide) (by decide) (by decide)
  by_contra hne
  have h3 : 3 ≤ phiDivisorDeg 6 3 := by omega
  rcases Nat.exists_eq_add_of_le' hd1 with ⟨m, hm⟩
  have hm2 : 2 ≤ m := by omega
  rw [hm, Nat.totient_prime_pow_succ Nat.prime_three m] at hdvd
  have hle : 18 ≤ 3 ^ m * 2 := by
    have : 9 ≤ 3 ^ m := by
      calc
        9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm2
    omega
  have hdiv : 3 ^ m * 2 ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  omega

end PhiDivisor

end Papers.arxiv_2505_07878
