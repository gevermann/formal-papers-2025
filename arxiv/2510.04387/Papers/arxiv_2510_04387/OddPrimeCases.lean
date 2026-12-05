module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marc Chamberland and Karl Dilcher, "Sums of the floor
function related to class numbers of imaginary quadratic fields",
arXiv:2510.04387 (2025-10-05), https://arxiv.org/abs/2510.04387v1. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2510_04387/README.md. -/

public import PaperLib.NumberTheory.QuadraticOrder.ImaginaryClassNumber
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2510_04387.FloorSums
public import Papers.arxiv_2510_04387.QuadraticResidues

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Class Numbers of Imaginary Quadratic Fields and Evaluations at `p`, `2p`, `4p`

Lean 4 formalization of Section 4, Proposition 1.2 (Section 1), and Section 5 of
Marc Chamberland and Karl Dilcher, *Sums of the floor function related to class numbers of
imaginary quadratic fields* (`floor11.tex`, `arXiv:2510.04387`).

## Main declarations

- `Papers.arxiv_2510_04387.hStar`, `Papers.arxiv_2510_04387.hStar_def`,
  `Papers.arxiv_2510_04387.hStar_three`, `Papers.arxiv_2510_04387.hStar_of_ne_three`,
  `Papers.arxiv_2510_04387.hStar_nonneg`, `Papers.arxiv_2510_04387.hStar_le`: the modified
  class number `h^*(-d)` equal to `1/3` for `d = 3` and `h(ℚ(√(-d)))` otherwise, together with
  its `O(√d log d)` upper bound.
- `Papers.arxiv_2510_04387.dirichlet_classNumber_formula`,
  `Papers.arxiv_2510_04387.classNumber_prime_mod_four_eq_one_half_sum`,
  `Papers.arxiv_2510_04387.classNumber_prime_mod_four_eq_one_div_sum`,
  `Papers.arxiv_2510_04387.classNumber_prime_mod_four_eq_three`,
  `Papers.arxiv_2510_04387.sum_sq_mod_prime_of_mod_four_eq_three`: Dirichlet's class number
  formula for imaginary quadratic fields (Theorem 4.1) and its prime specializations
  (Corollaries 4.2 and 4.3).
- `Papers.arxiv_2510_04387.bouniakowskiDefect_prime_mod_four_eq_three`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_prime_mod_four_eq_three_hStar`: closed form
  `f(p) = (1 - p - 2 h(-p)) / 4` for primes `p ≥ 7` with `p ≡ 3 (mod 4)` (Proposition 1.2).
- `Papers.arxiv_2510_04387.bouniakowskiDefect_two_mul_prime`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_two_mul_prime_mod_four_eq_one`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_two_mul_prime_mod_four_eq_three`: exact
  evaluations of `f(2p)` for odd primes `p` (Proposition 5.1).
- `Papers.arxiv_2510_04387.quadResModFourSet`, `Papers.arxiv_2510_04387.sumQuadResModFour`,
  `Papers.arxiv_2510_04387.classNumber_eq_sub_sumQuadResModFour`,
  `Papers.arxiv_2510_04387.classNumber_eq_sum_odd_sub_sq_mod_four_mul`,
  `Papers.arxiv_2510_04387.classNumber_eq_sum_sub_sq_mod_four_mul`: class number identities for
  primes `p ≡ 1 (mod 4)` via quadratic residues modulo `4p` (Lemmas 5.3, 5.4, and 5.5).
- `Papers.arxiv_2510_04387.epsilonPrime`,
  `Papers.arxiv_2510_04387.sum_sq_mod_four_mul_of_mod_four_eq_three`,
  `Papers.arxiv_2510_04387.deltaPrime`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_four_mul_prime`: remainder sum modulo `4p` for
  primes `p ≡ 3 (mod 4)` (Lemma 5.6) and unified formula for `f(4p)` (Proposition 5.2).

## Source correspondence

`floor11.tex`:

- Section 1:
  - Proposition 1.2 (`\label{prop:1.2}`, `(1.6)`):
    `Papers.arxiv_2510_04387.bouniakowskiDefect_prime_mod_four_eq_three`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_prime_mod_four_eq_three_hStar`.
  - Table 1 (`p = 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83` and `p = 163`; `p = 7` is in
    `FloorSums.lean` and `h(-7), h(-23)` are in `ImaginaryClassNumber.lean`):
    `Papers.arxiv_2510_04387.bouniakowskiDefect_{eleven,nineteen,...,oneHundredSixtyThree}`,
    `Papers.arxiv_2510_04387.classNumber_neg_{eleven,nineteen,...,oneHundredSixtyThree}`.
- Section 4:
  - Theorem 4.1 (`\label{thm:3.1}`, `(3.2)`, Dirichlet 1839):
    `Papers.arxiv_2510_04387.dirichlet_classNumber_formula`.
  - Corollary 4.2 (`\label{cor:3.2}`, `(3.3)` & `(3.4)`):
    `Papers.arxiv_2510_04387.classNumber_prime_mod_four_eq_one_half_sum`,
    `Papers.arxiv_2510_04387.classNumber_prime_mod_four_eq_one_div_sum`.
  - Corollary 4.3 (`\label{cor:3.3}`, `(3.7)`):
    `Papers.arxiv_2510_04387.classNumber_prime_mod_four_eq_three`,
    `Papers.arxiv_2510_04387.sum_sq_mod_prime_of_mod_four_eq_three`.
- Section 5:
  - Proposition 5.1 (`\label{prop:4.2}`, `(4.2)` & `(4.3)`):
    `Papers.arxiv_2510_04387.bouniakowskiDefect_two_mul_prime`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_two_mul_prime_mod_four_eq_one`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_two_mul_prime_mod_four_eq_three`.
  - Lemma 5.3 (`\label{lem:4.4}`, `(4.5)` & `(4.6)`):
    `Papers.arxiv_2510_04387.quadResModFourSet`,
    `Papers.arxiv_2510_04387.sumQuadResModFour`,
    `Papers.arxiv_2510_04387.classNumber_eq_sub_sumQuadResModFour`.
  - Lemma 5.4 (`\label{lem:4.5}`, `(4.8)`):
    `Papers.arxiv_2510_04387.classNumber_eq_sum_odd_sub_sq_mod_four_mul`.
  - Lemma 5.5 (`\label{lem:4.6}`, `(4.9)`):
    `Papers.arxiv_2510_04387.classNumber_eq_sum_sub_sq_mod_four_mul`.
  - Lemma 5.6 (`\label{lem:4.7}`, `(4.10)`):
    `Papers.arxiv_2510_04387.epsilonPrime`,
    `Papers.arxiv_2510_04387.sum_sq_mod_four_mul_of_mod_four_eq_three`.
  - Proposition 5.2 (`\label{prop:4.3}`, `(4.4)`):
    `Papers.arxiv_2510_04387.deltaPrime`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_four_mul_prime`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_04387

open scoped Finset Real

/-! ### The modified class number `h^*(-d)` -/

/-- Modified class number `h^*(-d)` of `ℚ(√(-d))`: equals `1 / 3` when `d = 3`, and
`NumberField.classNumber (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0)` otherwise. -/
noncomputable def hStar (d : ℕ) [NeZero d] : ℚ :=
  if d = 3 then 1 / 3
  else (NumberField.classNumber (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) : ℚ)

/-- Definitional unfolding lemma for `hStar`. -/
theorem hStar_def (d : ℕ) [NeZero d] :
    hStar d = if d = 3 then 1 / 3
      else (NumberField.classNumber (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) : ℚ) :=
  rfl

/-- At `d = 3`, `hStar 3 = 1 / 3`. -/
@[simp]
theorem hStar_three : hStar 3 = 1 / 3 := by
  simp [hStar_def]

/-- For `d ≠ 3`, `hStar d` equals the class number of `ℚ(√(-d))`. -/
@[simp]
theorem hStar_of_ne_three {d : ℕ} [NeZero d] (hd : d ≠ 3) :
    hStar d = (NumberField.classNumber (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) : ℚ) := by
  simp [hStar_def, hd]

/-- `hStar d` is always nonnegative. -/
theorem hStar_nonneg (d : ℕ) [NeZero d] : 0 ≤ hStar d := by
  rw [hStar_def]
  split_ifs <;> positivity

/-- `O(√d log d)` upper bound on `(hStar d : ℝ)`. -/
theorem hStar_le (d : ℕ) [NeZero d] :
    (hStar d : ℝ) ≤ 6 * Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi := by
  rw [hStar_def]
  split_ifs with hd
  · subst hd
    have hbd := QuadraticAlgebra.classNumber_neg_le (d := 3)
    rw [QuadraticAlgebra.classNumber_neg_three] at hbd
    norm_num at hbd ⊢
    linarith
  · exact QuadraticAlgebra.classNumber_neg_le (d := d)

/-! ### Section 4: Dirichlet's class number formula and prime specializations -/

/-- **Theorem 4.1 (Dirichlet, 1839).** For every imaginary quadratic field `K`,
`h(K) = -(w(K) / (2 * |D_K|)) * ∑_{j=1}^{|D_K|-1} j * (D_K / j)`. -/
theorem dirichlet_classNumber_formula
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    [NumberField.IsTotallyComplex K] :
    (NumberField.classNumber K : ℚ) =
      -(Nat.card (NumberField.RingOfIntegers K)ˣ : ℚ) /
          (2 * ((NumberField.discr K).natAbs : ℚ)) *
        ∑ j ∈ Finset.Ico 1 (NumberField.discr K).natAbs,
          (j : ℚ) * (TauCeti.kroneckerSym (NumberField.discr K) j : ℚ) :=
  NumberField.classNumber_eq_neg_card_units_mul_sum_kroneckerSym hK

/-- **Corollary 4.2(a) (`(3.3)`).** For any prime `p ≡ 1 (mod 4)`,
`h(-p) = (1 / 2) * ∑_{1 ≤ j < 2p, j odd} (-1)^((j - 1) / 2) * (j / p)`. -/
theorem classNumber_prime_mod_four_eq_one_half_sum
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      (1 / 2 : ℚ) * ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact QuadraticAlgebra.classNumber_neg_prime_of_mod_four_eq_one_eq_half_sum hp4

/-- **Corollary 4.2(b) (`(3.4)`).** For any prime `p ≡ 1 (mod 4)`,
`h(-p) = (1 / (2p)) * ∑_{1 ≤ j < 2p, j odd} (-1)^((j - 1) / 2) * j * (j / p)`. -/
theorem classNumber_prime_mod_four_eq_one_div_sum
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      (1 / (2 * p : ℚ)) * ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact QuadraticAlgebra.classNumber_neg_prime_of_mod_four_eq_one_eq_div_sum hp4

/-- **Corollary 4.3 (`(3.7)`).** For any prime `p ≡ 3 (mod 4)` with `p ≠ 3`,
`h(-p) = -(1 / p) * ∑_{j=1}^{p-1} j * (j / p)`. -/
theorem classNumber_prime_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : p ≠ 3) :
    (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      -(1 / (p : ℚ)) * ∑ j ∈ Finset.Ico 1 p, (j : ℚ) * (legendreSym p j : ℚ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact QuadraticAlgebra.classNumber_neg_prime_of_mod_four_eq_three hp4 hp3

/-- Unified formula for `hStar p` when `p ≡ 3 (mod 4)` is prime (including `p = 3`):
`h^*(-p) = -(1 / p) * ∑_{j=1}^{p-1} j * (j / p)`. -/
theorem hStar_prime_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    hStar p = -(1 / (p : ℚ)) * ∑ j ∈ Finset.Ico 1 p, (j : ℚ) * (legendreSym p j : ℚ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  by_cases hp3 : p = 3
  · subst hp3
    rw [hStar_three]
    have h1 : legendreSym 3 1 = 1 := legendreSym.at_one 3
    have h2 : legendreSym 3 2 = -1 := by
      rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]; norm_num
    rw [show (Finset.Ico 1 3 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [h1, h2]
  · rw [hStar_of_ne_three hp3, classNumber_prime_mod_four_eq_three hp4 hp3]

/-- Equation `(4.11)` extended to all primes `p ≡ 3 (mod 4)` (including `p = 3`):
`∑_{k=1}^{p-1} (k² % p) = p(p - 1) / 2 - p * h^*(-p)`. -/
theorem sum_sq_mod_prime_of_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ k ∈ Finset.Ico 1 p, ((k ^ 2 % p : ℕ) : ℚ) =
      (p : ℚ) * ((p : ℚ) - 1) / 2 - (p : ℚ) * hStar p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hp3 : 3 ≤ p := by omega
  have hfold : ∑ k ∈ Finset.Ico 1 p, ((k ^ 2 % p : ℕ) : ℚ) =
      2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k ^ 2 % p : ℕ) : ℚ) := by
    have hnat : ∑ k ∈ Finset.Ico 1 p, (k ^ 2 % p) =
        2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k ^ 2 % p) := by
      have hpart : Finset.Ico 1 p =
          Finset.Icc 1 ((p - 1) / 2) ∪ Finset.Icc ((p - 1) / 2 + 1) (p - 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 ((p - 1) / 2))
          (Finset.Icc ((p - 1) / 2 + 1) (p - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hpart, Finset.sum_union hdisj, two_mul]
      congr 1
      refine (Finset.sum_nbij (f := fun k : ℕ ↦ k ^ 2 % p) (g := fun k : ℕ ↦ k ^ 2 % p)
        (fun k ↦ p - k) ?_ ?_ ?_ ?_).symm
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab; omega
      · intro b hb; rw [Finset.mem_coe, Finset.mem_Icc] at hb
        exact ⟨p - b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
          dsimp only; omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        set d := p - 2 * k
        have hp_eq : p = 2 * k + d := by omega
        have hsub : p - k = k + d := by omega
        have hsq : (p - k) ^ 2 = k ^ 2 + p * d := by rw [hsub, hp_eq]; ring
        rw [hsq, Nat.add_mul_mod_self_left]
    exact_mod_cast hnat
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hfold, sum_sq_mod_prime hp3, hStar_prime_mod_four_eq_three hp4]
  field_simp [hp0]
  ring

/-! ### Proposition 1.2: `f(p)` for primes `p ≡ 3 (mod 4)` -/

/-- **Proposition 1.2 (`(1.6)`).** For any prime `p ≥ 7` with `p ≡ 3 (mod 4)`,
`f(p) = (1 / 4) * (1 - p - 2 * h(-p))`. -/
theorem bouniakowskiDefect_prime_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) :
    bouniakowskiDefect p =
      (1 / 4 : ℚ) * (1 - (p : ℚ) -
        2 * (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h4 : ¬ 4 ∣ p := by omega
  have hp_eq : p = p * 1 ^ 2 := by ring
  rw [bouniakowskiDefect_eq_of_not_four_dvd (by omega) h4 hp.out.squarefree hp_eq]
  have hnu : p / 4 = (p - 3) / 4 := by omega
  have h2nu : 2 * (p / 4) = (p - 3) / 2 := by omega
  have hsplit : Finset.Icc 1 ((p - 1) / 2) =
      insert ((p - 1) / 2) (Finset.Icc 1 ((p - 3) / 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : (p - 1) / 2 ∉ Finset.Icc 1 ((p - 3) / 2) := by
    simp only [Finset.mem_Icc]; omega
  have hrem_top : ((p - 1) / 2) ^ 2 % p = (p + 1) / 4 := by
    set m := (p - 3) / 4
    have hp_eq' : p = 4 * m + 3 := by omega
    have hh : (p - 1) / 2 = 2 * m + 1 := by omega
    have hq : (p + 1) / 4 = m + 1 := by omega
    have hid : (2 * m + 1) ^ 2 = p * m + (m + 1) := by rw [hp_eq']; ring
    rw [hh, hq, hid, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsum_split :
      ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k ^ 2 % p : ℕ) : ℚ) =
        (((p + 1) / 4 : ℕ) : ℚ) +
          ∑ k ∈ Finset.Icc 1 ((p - 3) / 2), ((k ^ 2 % p : ℕ) : ℚ) := by
    rw [hsplit, Finset.sum_insert hnotmem, hrem_top]
  have hsum_part :
      ∑ k ∈ Finset.Icc 1 (2 * (p / 4)), ((k ^ 2 % p : ℕ) : ℚ) =
        (p : ℚ) * ((p : ℚ) - 1) / 4 +
          (1 / 2 : ℚ) * ∑ j ∈ Finset.Ico 1 p, (j : ℚ) * (legendreSym p j : ℚ) -
          (((p + 1) / 4 : ℕ) : ℚ) := by
    rw [h2nu]
    linarith [sum_sq_mod_prime (by omega : 3 ≤ p), hsum_split]
  have hcl := classNumber_prime_mod_four_eq_three hp4 (by omega : p ≠ 3)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hdiv_q : ((p / 4 : ℕ) : ℚ) = ((p : ℚ) - 3) / 4 := by
    have h1 : 4 * (p / 4) + 3 = p := by omega
    have h2 : (4 : ℚ) * ((p / 4 : ℕ) : ℚ) + 3 = (p : ℚ) := by exact_mod_cast h1
    linarith
  have htop_q : (((p + 1) / 4 : ℕ) : ℚ) = ((p : ℚ) + 1) / 4 := by
    have h1 : 4 * ((p + 1) / 4) = p + 1 := by omega
    have h2 : (4 : ℚ) * (((p + 1) / 4 : ℕ) : ℚ) = (p : ℚ) + 1 := by exact_mod_cast h1
    linarith
  rw [hsum_part, hdiv_q, htop_q, hcl]
  field_simp [hp0]
  ring

/-- `hStar` form of Proposition 1.2 (valid for `p = 3` as well, where `f(3) = -2/3`). -/
theorem bouniakowskiDefect_prime_mod_four_eq_three_hStar
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    bouniakowskiDefect p = (1 / 4 : ℚ) * (1 - (p : ℚ) - 2 * hStar p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  by_cases hp3 : p = 3
  · subst hp3
    rw [hStar_three, bouniakowskiDefect_def, floorSqrtSum_def]
    have h0 : (3 : ℕ) / 4 = 0 := by decide
    rw [h0]
    simp
    norm_num
  · have hp7 : 7 ≤ p := by
      have := hp.out.two_le; omega
    rw [hStar_of_ne_three hp3, bouniakowskiDefect_prime_mod_four_eq_three hp7 hp4]

private def checkSqrtList (n j : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => r ^ 2 ≤ j * n && j * n < (r + 1) ^ 2 && checkSqrtList n (j + 1) rs

private lemma sum_Ico_natSqrt_of_checkSqrtList (n : ℕ) : ∀ (j : ℕ) (L : List ℕ),
    checkSqrtList n j L = true →
    ∑ k ∈ Finset.Ico j (j + L.length), Nat.sqrt (k * n) = L.sum
  | j, [], _ => by simp
  | j, r :: rs, h => by
    simp only [checkSqrtList, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hr1, hr2⟩, hrs⟩
    have hsqrt : Nat.sqrt (j * n) = r := (Nat.eq_sqrt'.mpr ⟨hr1, hr2⟩).symm
    rw [Finset.sum_eq_sum_Ico_succ_bot (by simp), hsqrt, List.length_cons,
      show j + (rs.length + 1) = j + 1 + rs.length by omega,
      sum_Ico_natSqrt_of_checkSqrtList n (j + 1) rs hrs, List.sum_cons]

private lemma bouniakowskiDefect_eq_of_list {p : ℕ} (s : ℕ) (L : List ℕ) (f : ℚ)
    (hcert : L.length = p / 4 ∧ L.sum = s ∧ checkSqrtList p 1 L = true)
    (hval : (s : ℚ) - ((p : ℚ) ^ 2 - 1) / 12 = f) : bouniakowskiDefect p = f := by
  have hIcc : Finset.Icc 1 (p / 4) = Finset.Ico 1 (1 + L.length) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [bouniakowskiDefect_def, floorSqrtSum_def, hIcc,
    sum_Ico_natSqrt_of_checkSqrtList p 1 L hcert.2.2, hcert.2.1, hval]

private lemma classNumber_neg_of_bouniakowskiDefect {p : ℕ} [NeZero p] {f : ℚ} {h : ℕ}
    (hp : Nat.Prime p ∧ 7 ≤ p ∧ p % 4 = 3) (hf : bouniakowskiDefect p = f)
    (heq : (h : ℚ) = (1 - (p : ℚ) - 4 * f) / 2) :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) = h := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hprop := bouniakowskiDefect_prime_mod_four_eq_three hp.2.1 hp.2.2
  rw [hf] at hprop
  have hq : (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      (h : ℚ) := by linarith
  exact_mod_cast hq

/-- Table 1 evaluation: `f(11) = -3`. -/
theorem bouniakowskiDefect_eleven : bouniakowskiDefect 11 = -3 :=
  bouniakowskiDefect_eq_of_list 7 [3, 4] (-3) (by decide) (by norm_num)

/-- Table 1 evaluation: `f(19) = -5`. -/
theorem bouniakowskiDefect_nineteen : bouniakowskiDefect 19 = -5 :=
  bouniakowskiDefect_eq_of_list 25 [4, 6, 7, 8] (-5) (by decide) (by norm_num)

/-- Table 1 evaluation: `f(23) = -7`. -/
theorem bouniakowskiDefect_twentyThree : bouniakowskiDefect 23 = -7 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [bouniakowskiDefect_prime_mod_four_eq_three (p := 23) (by decide) rfl,
    QuadraticAlgebra.classNumber_neg_twenty_three]
  norm_num

/-- Table 1 evaluation: `f(31) = -9`. -/
theorem bouniakowskiDefect_thirtyOne : bouniakowskiDefect 31 = -9 :=
  bouniakowskiDefect_eq_of_list 71 [5, 7, 9, 11, 12, 13, 14] (-9) (by decide) (by norm_num)

/-- Table 1 evaluation: `f(43) = -11`. -/
theorem bouniakowskiDefect_fortyThree : bouniakowskiDefect 43 = -11 :=
  bouniakowskiDefect_eq_of_list 143 [6, 9, 11, 13, 14, 16, 17, 18, 19, 20] (-11)
    (by decide) (by norm_num)

/-- Table 1 evaluation: `f(47) = -14`. -/
theorem bouniakowskiDefect_fortySeven : bouniakowskiDefect 47 = -14 :=
  bouniakowskiDefect_eq_of_list 170 [6, 9, 11, 13, 15, 16, 18, 19, 20, 21, 22] (-14)
    (by decide) (by norm_num)

/-- Table 1 evaluation: `f(59) = -16`. -/
theorem bouniakowskiDefect_fiftyNine : bouniakowskiDefect 59 = -16 :=
  bouniakowskiDefect_eq_of_list 274 [7, 10, 13, 15, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28] (-16)
    (by decide) (by norm_num)

/-- Table 1 evaluation: `f(67) = -17`. -/
theorem bouniakowskiDefect_sixtySeven : bouniakowskiDefect 67 = -17 :=
  bouniakowskiDefect_eq_of_list 357
    [8, 11, 14, 16, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32] (-17)
    (by decide) (by norm_num)

/-- Table 1 evaluation: `f(71) = -21`. -/
theorem bouniakowskiDefect_seventyOne : bouniakowskiDefect 71 = -21 :=
  bouniakowskiDefect_eq_of_list 399
    [8, 11, 14, 16, 18, 20, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34] (-21)
    (by decide) (by norm_num)

/-- Table 1 evaluation: `f(79) = -22`. -/
theorem bouniakowskiDefect_seventyNine : bouniakowskiDefect 79 = -22 :=
  bouniakowskiDefect_eq_of_list 498
    [8, 12, 15, 17, 19, 21, 23, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38] (-22)
    (by decide) (by norm_num)

/-- Table 1 evaluation: `f(83) = -22`. -/
theorem bouniakowskiDefect_eightyThree : bouniakowskiDefect 83 = -22 :=
  bouniakowskiDefect_eq_of_list 552
    [9, 12, 15, 18, 20, 22, 24, 25, 27, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40] (-22)
    (by decide) (by norm_num)

/-- Section 1 evaluation: `f(163) = -41`. -/
theorem bouniakowskiDefect_oneHundredSixtyThree : bouniakowskiDefect 163 = -41 :=
  bouniakowskiDefect_eq_of_list 2173
    [12, 18, 22, 25, 28, 31, 33, 36, 38, 40, 42, 44, 46, 47, 49, 51, 52, 54, 55, 57,
      58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] (-41)
    (by decide) (by norm_num)

/-- Table 1 evaluation: `h(-11) = 1`. -/
theorem classNumber_neg_eleven :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((11 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 1 :=
  classNumber_neg_of_bouniakowskiDefect (by decide) bouniakowskiDefect_eleven (by norm_num)
/-- Table 1 evaluation: `h(-19) = 1`. -/
theorem classNumber_neg_nineteen :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((19 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 1 :=
  classNumber_neg_of_bouniakowskiDefect (by decide) bouniakowskiDefect_nineteen (by norm_num)
/-- Table 1 evaluation: `h(-31) = 3`. -/
theorem classNumber_neg_thirtyOne :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((31 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 3 :=
  classNumber_neg_of_bouniakowskiDefect (by decide) bouniakowskiDefect_thirtyOne (by norm_num)
/-- Table 1 evaluation: `h(-43) = 1`. -/
theorem classNumber_neg_fortyThree :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((43 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 1 :=
  classNumber_neg_of_bouniakowskiDefect (by decide) bouniakowskiDefect_fortyThree (by norm_num)
/-- Table 1 evaluation: `h(-47) = 5`. -/
theorem classNumber_neg_fortySeven :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((47 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 5 :=
  classNumber_neg_of_bouniakowskiDefect (by decide) bouniakowskiDefect_fortySeven (by norm_num)
/-- Table 1 evaluation: `h(-59) = 3`. -/
theorem classNumber_neg_fiftyNine :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((59 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 3 :=
  classNumber_neg_of_bouniakowskiDefect (by decide) bouniakowskiDefect_fiftyNine (by norm_num)
/-- Table 1 evaluation: `h(-67) = 1`. -/
theorem classNumber_neg_sixtySeven :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((67 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 1 :=
  classNumber_neg_of_bouniakowskiDefect (by decide) bouniakowskiDefect_sixtySeven (by norm_num)
/-- Table 1 evaluation: `h(-71) = 7`. -/
theorem classNumber_neg_seventyOne :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((71 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 7 :=
  classNumber_neg_of_bouniakowskiDefect (by decide) bouniakowskiDefect_seventyOne (by norm_num)
/-- Table 1 evaluation: `h(-79) = 5`. -/
theorem classNumber_neg_seventyNine :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((79 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 5 :=
  classNumber_neg_of_bouniakowskiDefect (by decide) bouniakowskiDefect_seventyNine (by norm_num)
/-- Table 1 evaluation: `h(-83) = 3`. -/
theorem classNumber_neg_eightyThree :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((83 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 3 :=
  classNumber_neg_of_bouniakowskiDefect (by decide) bouniakowskiDefect_eightyThree (by norm_num)
/-- Section 1 evaluation: `h(-163) = 1`. -/
theorem classNumber_neg_oneHundredSixtyThree :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((163 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 1 :=
  classNumber_neg_of_bouniakowskiDefect (by decide)
    bouniakowskiDefect_oneHundredSixtyThree (by norm_num)

/-! ### Section 5: Evaluating `f(2p)` and `f(4p)` -/

/-- **Proposition 5.1 (`(4.2)`).** For any odd prime `p ≥ 3`,
`f(2p) = -p / 4 + (1 / (2p)) * ∑_{j=1}^{p-1} j * (j / p)`. -/
theorem bouniakowskiDefect_two_mul_prime
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    bouniakowskiDefect (2 * p) =
      -(p : ℚ) / 4 +
        (1 / (2 * (p : ℚ))) * ∑ j ∈ Finset.Ico 1 p, (j : ℚ) * (legendreSym p j : ℚ) := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have h4 : ¬ 4 ∣ 2 * p := by obtain ⟨k, rfl⟩ := hp_odd; omega
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h2p : Squarefree (2 * p) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, Nat.prime_two.squarefree, hp.out.squarefree⟩
  rw [bouniakowskiDefect_eq_of_not_four_dvd (by omega) h4 h2p (by ring : 2 * p = (2 * p) * 1 ^ 2)]
  have h2div : 2 * ((2 * p) / 4) = p - 1 := by omega
  have hIcc : Finset.Icc 1 (p - 1) = Finset.Ico 1 p := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hdiv_q : (((2 * p) / 4 : ℕ) : ℚ) = ((p : ℚ) - 1) / 2 := by
    have h1 : 2 * ((2 * p) / 4) + 1 = p := by omega
    have h2 : (2 : ℚ) * (((2 * p) / 4 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast h1
    linarith
  rw [h2div, hIcc, sum_sq_mod_two_mul_rat hp_odd, sum_sq_mod_prime hp3, hdiv_q]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hp0]
  ring

/-- **Proposition 5.1(i) (`(4.3)`).** For any prime `p ≡ 1 (mod 4)`, `f(2p) = -p / 4`. -/
theorem bouniakowskiDefect_two_mul_prime_mod_four_eq_one
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    bouniakowskiDefect (2 * p) = -(p : ℚ) / 4 := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  rw [bouniakowskiDefect_two_mul_prime (by omega : 3 ≤ p),
    sum_mul_legendreSym_eq_zero_of_mod_four_eq_one_rat hp4]
  ring

/-- **Proposition 5.1(ii) (`(4.3)`).** For any prime `p ≥ 5` with `p ≡ 3 (mod 4)`,
`f(2p) = -p / 4 - (1 / 2) * h(-p)`. -/
theorem bouniakowskiDefect_two_mul_prime_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hp4 : p % 4 = 3) :
    bouniakowskiDefect (2 * p) =
      -(p : ℚ) / 4 -
        (1 / 2 : ℚ) *
          (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) := by
  rw [bouniakowskiDefect_two_mul_prime (by omega : 3 ≤ p),
    classNumber_prime_mod_four_eq_three hp4 (by omega : p ≠ 3)]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hp0]
  ring

/-- The set `A_r(p) = {j ∈ [1, 2p - 1] | j ≡ r (mod 4) ∧ (j / p) = 1}` from Lemma 5.3. -/
noncomputable def quadResModFourSet (p r : ℕ) [Fact p.Prime] : Finset ℕ :=
  (Finset.Icc 1 (2 * p - 1)).filter fun j ↦ j % 4 = r ∧ legendreSym p (j : ℤ) = 1

/-- The sum `S_r(p) = ∑_{j ∈ A_r(p)} j` from Lemma 5.3. -/
noncomputable def sumQuadResModFour (p r : ℕ) [Fact p.Prime] : ℚ :=
  ∑ j ∈ quadResModFourSet p r, (j : ℚ)

private lemma sum_filter_odd_neg_one_pow_eq_one_aux (m : ℕ) :
    ∑ j ∈ (Finset.Ico 1 (2 * (4 * m + 1))).filter Odd, (-1 : ℚ) ^ ((j - 1) / 2) = 1 := by
  induction m with
  | zero =>
    have hset : (Finset.Ico 1 (2 * (4 * 0 + 1))).filter Odd = {1} := by decide
    rw [hset]
    simp
  | succ m ih =>
    have hsplit : (Finset.Ico 1 (2 * (4 * (m + 1) + 1))).filter Odd =
        insert (8 * m + 9) (insert (8 * m + 7)
          (insert (8 * m + 5) (insert (8 * m + 3)
            ((Finset.Ico 1 (2 * (4 * m + 1))).filter Odd)))) := by
      have hlin : 2 * (4 * (m + 1) + 1) = 8 * m + 10 := by ring
      have hlin' : 2 * (4 * m + 1) = 8 * m + 2 := by ring
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, hlin, hlin']
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxodd⟩
        obtain ⟨k, rfl⟩ := hxodd
        rcases lt_or_ge k (4 * m + 1) with hk_lt | hk_ge
        · right; right; right; right
          exact ⟨⟨hx1, by omega⟩, ⟨k, rfl⟩⟩
        · have hk_cases : k = 4 * m + 1 ∨ k = 4 * m + 2 ∨ k = 4 * m + 3 ∨ k = 4 * m + 4 := by
            omega
          rcases hk_cases with rfl | rfl | rfl | rfl
          · right; right; right; left; omega
          · right; right; left; omega
          · right; left; omega
          · left; omega
      · rintro (rfl | rfl | rfl | rfl | ⟨⟨hx1, hx2⟩, ⟨k, rfl⟩⟩)
        · exact ⟨⟨by omega, by omega⟩, ⟨4 * m + 4, by omega⟩⟩
        · exact ⟨⟨by omega, by omega⟩, ⟨4 * m + 3, by omega⟩⟩
        · exact ⟨⟨by omega, by omega⟩, ⟨4 * m + 2, by omega⟩⟩
        · exact ⟨⟨by omega, by omega⟩, ⟨4 * m + 1, by omega⟩⟩
        · exact ⟨⟨hx1, by omega⟩, ⟨k, rfl⟩⟩
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), ih]
    have h1 : (8 * m + 9 - 1) / 2 = 2 * (2 * m + 2) := by omega
    have h2 : (8 * m + 7 - 1) / 2 = 2 * (2 * m + 1) + 1 := by omega
    have h3 : (8 * m + 5 - 1) / 2 = 2 * (2 * m + 1) := by omega
    have h4 : (8 * m + 3 - 1) / 2 = 2 * (2 * m) + 1 := by omega
    simp only [h1, h2, h3, h4, pow_add, pow_mul]
    norm_num

private lemma sum_filter_odd_neg_one_pow_eq_one {p : ℕ} (hp4 : p % 4 = 1) :
    ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd, (-1 : ℚ) ^ ((j - 1) / 2) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  exact sum_filter_odd_neg_one_pow_eq_one_aux m

private lemma sum_filter_odd_neg_one_pow_mul_eq_self_aux (m : ℕ) :
    ∑ j ∈ (Finset.Ico 1 (2 * (4 * m + 1))).filter Odd, (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) =
      ((4 * m + 1 : ℕ) : ℚ) := by
  induction m with
  | zero =>
    have hset : (Finset.Ico 1 (2 * (4 * 0 + 1))).filter Odd = {1} := by decide
    rw [hset]
    simp
  | succ m ih =>
    have hsplit : (Finset.Ico 1 (2 * (4 * (m + 1) + 1))).filter Odd =
        insert (8 * m + 9) (insert (8 * m + 7)
          (insert (8 * m + 5) (insert (8 * m + 3)
            ((Finset.Ico 1 (2 * (4 * m + 1))).filter Odd)))) := by
      have hlin : 2 * (4 * (m + 1) + 1) = 8 * m + 10 := by ring
      have hlin' : 2 * (4 * m + 1) = 8 * m + 2 := by ring
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, hlin, hlin']
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxodd⟩
        obtain ⟨k, rfl⟩ := hxodd
        rcases lt_or_ge k (4 * m + 1) with hk_lt | hk_ge
        · right; right; right; right
          exact ⟨⟨hx1, by omega⟩, ⟨k, rfl⟩⟩
        · have hk_cases : k = 4 * m + 1 ∨ k = 4 * m + 2 ∨ k = 4 * m + 3 ∨ k = 4 * m + 4 := by
            omega
          rcases hk_cases with rfl | rfl | rfl | rfl
          · right; right; right; left; omega
          · right; right; left; omega
          · right; left; omega
          · left; omega
      · rintro (rfl | rfl | rfl | rfl | ⟨⟨hx1, hx2⟩, ⟨k, rfl⟩⟩)
        · exact ⟨⟨by omega, by omega⟩, ⟨4 * m + 4, by omega⟩⟩
        · exact ⟨⟨by omega, by omega⟩, ⟨4 * m + 3, by omega⟩⟩
        · exact ⟨⟨by omega, by omega⟩, ⟨4 * m + 2, by omega⟩⟩
        · exact ⟨⟨by omega, by omega⟩, ⟨4 * m + 1, by omega⟩⟩
        · exact ⟨⟨hx1, by omega⟩, ⟨k, rfl⟩⟩
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), ih]
    have h1 : (8 * m + 9 - 1) / 2 = 2 * (2 * m + 2) := by omega
    have h2 : (8 * m + 7 - 1) / 2 = 2 * (2 * m + 1) + 1 := by omega
    have h3 : (8 * m + 5 - 1) / 2 = 2 * (2 * m + 1) := by omega
    have h4 : (8 * m + 3 - 1) / 2 = 2 * (2 * m) + 1 := by omega
    simp only [h1, h2, h3, h4, pow_add, pow_mul]
    push_cast
    norm_num
    ring

private lemma sum_filter_odd_neg_one_pow_mul_eq_self {p : ℕ} (hp4 : p % 4 = 1) :
    ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd, (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) = (p : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  exact sum_filter_odd_neg_one_pow_mul_eq_self_aux m

/-- **Lemma 5.3 (`(4.6)`).** For any prime `p ≡ 1 (mod 4)`,
`h(-p) = (1 / p) * (S_1(p) - S_3(p))`. -/
theorem classNumber_eq_sub_sumQuadResModFour
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      (1 / (p : ℚ)) * (sumQuadResModFour p 1 - sumQuadResModFour p 3) := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hIcc : Finset.Icc 1 (2 * p - 1) = Finset.Ico 1 (2 * p) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hS1 : sumQuadResModFour p 1 =
      ∑ j ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 1),
        (j : ℚ) / 2 * ((legendreSym p (j : ℤ) : ℚ) + 1) - (p : ℚ) / 2 := by
    rw [sumQuadResModFour, quadResModFourSet, hIcc]
    have hfilter :
        ((Finset.Ico 1 (2 * p)).filter fun j : ℕ ↦ j % 4 = 1 ∧ legendreSym p (j : ℤ) = 1) =
        ((Finset.Ico 1 (2 * p)).filter fun j : ℕ ↦ j % 4 = 1).filter
          (fun j : ℕ ↦ legendreSym p (j : ℤ) = 1) := by
      ext x; simp only [Finset.mem_filter]; tauto
    rw [hfilter, Finset.sum_filter]
    have hp_mem : p ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 1) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, hp4⟩
    rw [← Finset.add_sum_erase _ _ hp_mem, ← Finset.add_sum_erase _ _ hp_mem]
    have hp_leg : legendreSym p (p : ℤ) = 0 :=
      (legendreSym.eq_zero_iff p p).mpr (by simp)
    simp only [hp_leg, zero_ne_one, ↓reduceIte, Int.cast_zero, zero_add]
    have herase : ∀ j ∈ ((Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 1)).erase p,
        (if legendreSym p (j : ℤ) = 1 then (j : ℚ) else 0) =
          (j : ℚ) / 2 * ((legendreSym p (j : ℤ) : ℚ) + 1) := by
      intro j hj
      have hjne : j ≠ p := (Finset.mem_erase.mp hj).1
      have hjmem := Finset.mem_filter.mp (Finset.mem_erase.mp hj).2
      have hcop : ¬ p ∣ j := by
        intro hdvd
        rcases hdvd with ⟨c, rfl⟩
        have hc1 : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with rfl | hpos
          · simp at hjmem
          · exact hpos
        have hc_lt : c < 2 := by nlinarith [Finset.mem_Ico.mp hjmem.1]
        have : c = 1 := by omega
        subst this; simp at hjne
      have hmod0 : ((j : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast hcop
      rcases legendreSym.eq_one_or_neg_one p hmod0 with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    rw [Finset.sum_congr rfl herase]
    ring
  have hS3 : sumQuadResModFour p 3 =
      ∑ j ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 3),
        (j : ℚ) / 2 * ((legendreSym p (j : ℤ) : ℚ) + 1) := by
    rw [sumQuadResModFour, quadResModFourSet, hIcc]
    have hfilter :
        ((Finset.Ico 1 (2 * p)).filter fun j : ℕ ↦ j % 4 = 3 ∧ legendreSym p (j : ℤ) = 1) =
        ((Finset.Ico 1 (2 * p)).filter fun j : ℕ ↦ j % 4 = 3).filter
          (fun j : ℕ ↦ legendreSym p (j : ℤ) = 1) := by
      ext x; simp only [Finset.mem_filter]; tauto
    rw [hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjmem := Finset.mem_filter.mp hj
    have hjne : j ≠ p := by omega
    have hcop : ¬ p ∣ j := by
      intro hdvd
      rcases hdvd with ⟨c, rfl⟩
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with rfl | hpos
        · simp at hjmem
        · exact hpos
      have hc_lt : c < 2 := by nlinarith [Finset.mem_Ico.mp hjmem.1]
      have : c = 1 := by omega
      subst this; simp at hjne
    have hmod0 : ((j : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hcop
    rcases legendreSym.eq_one_or_neg_one p hmod0 with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hpart : (Finset.Ico 1 (2 * p)).filter Odd =
      (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 1) ∪
        (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 3) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Nat.odd_iff]
    omega
  have hdisj : Disjoint ((Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 1))
      ((Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 3)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx3
    simp only [Finset.mem_filter] at hx1 hx3; omega
  have hdiff : sumQuadResModFour p 1 - sumQuadResModFour p 3 =
      (1 / 2 : ℚ) * ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ) -
      (p : ℚ) / 2 +
      (1 / 2 : ℚ) * ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) := by
    rw [hS1, hS3]
    conv_rhs => rw [hpart, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have h1_congr :
        ∑ j ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 1),
          (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ) =
        ∑ j ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 1),
          (j : ℚ) * (legendreSym p j : ℚ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hm := (Finset.mem_filter.mp hj).2
      obtain ⟨k, hk⟩ : ∃ k, j = 4 * k + 1 := ⟨j / 4, by omega⟩
      have hev : (j - 1) / 2 = 2 * k := by omega
      rw [hev, pow_mul]; norm_num
    have h3_congr :
        ∑ j ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 3),
          (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ) =
        -∑ j ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 3),
          (j : ℚ) * (legendreSym p j : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hm := (Finset.mem_filter.mp hj).2
      obtain ⟨k, hk⟩ : ∃ k, j = 4 * k + 3 := ⟨j / 4, by omega⟩
      have hodd : (j - 1) / 2 = 2 * k + 1 := by omega
      rw [hodd, pow_succ, pow_mul]; norm_num
    have h1_lin :
        ∑ j ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 1),
          (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) =
        ∑ j ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 1), (j : ℚ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hm := (Finset.mem_filter.mp hj).2
      obtain ⟨k, hk⟩ : ∃ k, j = 4 * k + 1 := ⟨j / 4, by omega⟩
      have hev : (j - 1) / 2 = 2 * k := by omega
      rw [hev, pow_mul]; norm_num
    have h3_lin :
        ∑ j ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 3),
          (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) =
        -∑ j ∈ (Finset.Ico 1 (2 * p)).filter (fun j ↦ j % 4 = 3), (j : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hm := (Finset.mem_filter.mp hj).2
      obtain ⟨k, hk⟩ : ∃ k, j = 4 * k + 3 := ⟨j / 4, by omega⟩
      have hodd : (j - 1) / 2 = 2 * k + 1 := by omega
      rw [hodd, pow_succ, pow_mul]; norm_num
    rw [h1_congr, h3_congr, h1_lin, h3_lin]
    simp only [mul_add, mul_one, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
    ring
  rw [hdiff, sum_filter_odd_neg_one_pow_mul_eq_self hp4,
    classNumber_prime_mod_four_eq_one_div_sum hp4]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp [hp0]
  ring

/-- **Lemma 5.4 (`(4.8)`).** For any prime `p ≡ 1 (mod 4)`,
`h(-p) = (1 / p) * ∑_{1 ≤ k ≤ p - 1, k odd} (2p - Rem(k² ÷ 4p))`. -/
theorem classNumber_eq_sum_odd_sub_sq_mod_four_mul
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      (1 / (p : ℚ)) * ∑ k ∈ (Finset.Ico 1 p).filter Odd,
        (2 * (p : ℚ) - ((k ^ 2 % (4 * p) : ℕ) : ℚ)) := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hp2 : p ≠ 2 := by omega
  let A1 := quadResModFourSet p 1
  let A3 := quadResModFourSet p 3
  let K := (Finset.Ico 1 p).filter Odd
  have hcard_K : K.card = (p - 1) / 2 := by
    have hbij : K = Finset.image (fun m ↦ 2 * m + 1) (Finset.range ((p - 1) / 2)) := by
      ext k
      simp only [K, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hk1, hkp⟩, ⟨m, rfl⟩⟩; exact ⟨m, by omega, by ring⟩
      · rintro ⟨m, hm, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨m, by ring⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hcard_union : (A1 ∪ A3).card = (p - 1) / 2 := by
    have hunion : A1 ∪ A3 =
        (Finset.Ico 1 (2 * p)).filter (fun j : ℕ ↦ Odd j ∧ legendreSym p (j : ℤ) = 1) := by
      ext j
      simp only [A1, A3, quadResModFourSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_Ico, Nat.odd_iff]
      omega
    rw [hunion]
    have hbij : ((Finset.Ico 1 (2 * p)).filter (fun j : ℕ ↦ Odd j ∧ legendreSym p (j : ℤ) = 1)) =
        Finset.image (fun k ↦ if Odd (k ^ 2 % p) then k ^ 2 % p else p + k ^ 2 % p) K := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, K]
      constructor
      · rintro ⟨⟨hj1, hj2⟩, hjodd, hjleg⟩
        have hjp : ¬ p ∣ j := by
          intro hdvd
          have : ((j : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd j p).mpr
            (Int.natCast_dvd_natCast.mpr hdvd)
          rw [(legendreSym.eq_zero_iff p j).mpr this] at hjleg
          norm_num at hjleg
        have hqr : IsSquare ((j : ℤ) : ZMod p) :=
          (legendreSym.eq_one_iff p (by
            rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact_mod_cast hjp)).mp hjleg
        rcases hqr with ⟨r, hr⟩
        have hr0 : r ≠ 0 := by
          rintro rfl; simp only [mul_zero] at hr
          rw [(legendreSym.eq_zero_iff p j).mpr hr] at hjleg
          norm_num at hjleg
        let k0 := if Odd r.val then r.val else p - r.val
        have hk0_mem : (1 ≤ k0 ∧ k0 < p) ∧ Odd k0 := by
          have hr_lt : r.val < p := ZMod.val_lt r
          have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦ hr0
            (by rw [← ZMod.natCast_zmod_val r, h0, Nat.cast_zero])
          dsimp [k0]
          split_ifs with hrodd
          · exact ⟨⟨hr_pos, hr_lt⟩, hrodd⟩
          · refine ⟨⟨by omega, by omega⟩, ?_⟩
            have : r.val % 2 = 0 := Nat.not_odd_iff_even.mp hrodd |> Nat.even_iff.mp
            rw [Nat.odd_iff]; omega
        have hk0_sq : k0 ^ 2 % p = j % p := by
          have hz : ((k0 ^ 2 % p : ℕ) : ZMod p) = ((j % p : ℕ) : ZMod p) := by
            rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow]
            have hk_z : (k0 : ZMod p) = r ∨ (k0 : ZMod p) = -r := by
              dsimp [k0]; split_ifs
              · exact Or.inl (ZMod.natCast_zmod_val r)
              · right; rw [Nat.cast_sub (ZMod.val_lt r).le, ZMod.natCast_self, zero_sub,
                  ZMod.natCast_zmod_val]
            rcases hk_z with h | h <;> rw [h]
            · rw [sq, ← hr, Int.cast_natCast]
            · rw [neg_sq, sq, ← hr, Int.cast_natCast]
          have hval := congrArg ZMod.val hz
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.out.pos),
            ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.out.pos)] at hval
        refine ⟨k0, hk0_mem, ?_⟩
        rw [hk0_sq]
        rcases lt_or_ge j p with hlt | hge
        · simp [Nat.mod_eq_of_lt hlt, hjodd]
        · have hlt2 : j - p < p := by omega
          have hev : ¬ Odd (j - p) := by
            rw [Nat.odd_iff] at hjodd ⊢; omega
          simp [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2, hev]
          omega
      · rintro ⟨k, hk, rfl⟩
        have hrem_lt : k ^ 2 % p < p := Nat.mod_lt _ hp.out.pos
        have hrem_pos : 0 < k ^ 2 % p := by
          refine Nat.pos_of_ne_zero fun h0 ↦ ?_
          have hdvd : p ∣ k ^ 2 := Nat.dvd_of_mod_eq_zero h0
          have hpk : p ∣ k := hp.out.dvd_of_dvd_pow hdvd
          exact absurd (Nat.le_of_dvd hk.1.1 hpk) (by omega)
        have hleg : legendreSym p (k ^ 2 % p : ℕ) = 1 := by
          have hmod : (((k ^ 2 % p : ℕ) : ℤ) : ZMod p) = ((k : ZMod p)) ^ 2 := by
            rw [Int.cast_natCast, ZMod.natCast_mod, Nat.cast_pow]
          have hne0 : (((k ^ 2 % p : ℕ) : ℤ) : ZMod p) ≠ 0 := by
            rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact_mod_cast Nat.not_dvd_of_pos_of_lt hrem_pos hrem_lt
          refine (legendreSym.eq_one_iff p hne0).mpr ⟨(k : ZMod p), ?_⟩
          rw [hmod, sq]
        split_ifs with hodd
        · exact ⟨⟨hrem_pos, by omega⟩, hodd, hleg⟩
        · refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
          · rw [Nat.odd_iff] at hodd ⊢; omega
          · have hmod' : (((p + k ^ 2 % p : ℕ) : ℤ) : ZMod p) =
                (((k ^ 2 % p : ℕ) : ℤ) : ZMod p) := by
              push_cast; simp
            simpa only [legendreSym, hmod'] using hleg
    rw [hbij, Finset.card_image_of_injOn, hcard_K]
    intro a ha b hb hab
    simp only [K, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
    have hmod_eq : a ^ 2 % p = b ^ 2 % p := by
      dsimp only at hab
      have ha_lt := Nat.mod_lt (a ^ 2) hp.out.pos
      have hb_lt := Nat.mod_lt (b ^ 2) hp.out.pos
      split_ifs at hab <;> omega
    have hz : ((a : ZMod p)) ^ 2 = ((b : ZMod p)) ^ 2 := by
      have h' := congrArg (Nat.cast : ℕ → ZMod p) hmod_eq
      simpa [ZMod.natCast_mod, Nat.cast_pow] using h'
    have hfac : ((a : ZMod p) - (b : ZMod p)) * ((a : ZMod p) + (b : ZMod p)) = 0 := by
      linear_combination hz
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · have heq : (a : ZMod p) = (b : ZMod p) := sub_eq_zero.mp hsub
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt ha.1.2, ZMod.val_natCast_of_lt hb.1.2] at hval
    · exfalso
      have hdvd : p ∣ a + b := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
        exact hadd
      obtain ⟨ka, rfl⟩ := ha.2
      obtain ⟨kb, rfl⟩ := hb.2
      have ha2 : 2 * ka + 1 < p := ha.1.2
      have hb2 : 2 * kb + 1 < p := hb.1.2
      have hpos_ab : 0 < 2 * ka + 1 + (2 * kb + 1) := by omega
      have hle_ab : p ≤ 2 * ka + 1 + (2 * kb + 1) := Nat.le_of_dvd hpos_ab hdvd
      have hlt_2p : 2 * ka + 1 + (2 * kb + 1) < 2 * p := by omega
      have hev_ab : Even (2 * ka + 1 + (2 * kb + 1)) := ⟨ka + kb + 1, by ring⟩
      have hev_p : Even p := by
        rcases hdvd with ⟨c, hc⟩
        have hc_gt : 0 < c := by
          have hpc : 0 < p * c := by omega
          exact Nat.pos_of_mul_pos_left hpc
        have hc_lt : c < 2 := by
          have hpc : p * c < p * 2 := by omega
          exact (mul_lt_mul_iff_right₀ hp.out.pos).mp hpc
        have hc1 : c = 1 := by omega
        rw [hc1, mul_one] at hc
        rwa [hc] at hev_ab
      rcases hev_p with ⟨r, rfl⟩
      omega
  have hdisj_A : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]; intro x hx1 hx3
    simp only [A1, A3, quadResModFourSet, Finset.mem_filter] at hx1 hx3; omega
  let φ : ℕ → ℕ ⊕ ℕ := fun k ↦
    if k ^ 2 % (4 * p) < 2 * p then Sum.inl (2 * p - k ^ 2 % (4 * p))
    else Sum.inr (k ^ 2 % (4 * p) - 2 * p)
  have hφ_mem : ∀ k ∈ K, φ k ∈ A1.disjSum A3 := by
    intro k hk
    simp only [K, Finset.mem_filter, Finset.mem_Ico] at hk
    have hrem_lt : k ^ 2 % (4 * p) < 4 * p := Nat.mod_lt _ (by omega)
    have hrem_pos : 0 < k ^ 2 % (4 * p) := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      have hdvd : 4 * p ∣ k ^ 2 := Nat.dvd_of_mod_eq_zero h0
      have hpk : p ∣ k := hp.out.dvd_of_dvd_pow (dvd_trans (dvd_mul_left p 4) hdvd)
      exact absurd (Nat.le_of_dvd hk.1.1 hpk) (by omega)
    have hrem_mod4 : k ^ 2 % (4 * p) % 4 = 1 := by
      have h1 : k ^ 2 % (4 * p) % 4 = k ^ 2 % 4 := Nat.mod_mod_of_dvd (k ^ 2) (dvd_mul_right 4 p)
      obtain ⟨m, rfl⟩ := hk.2
      have hsq : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
      rw [h1, hsq, Nat.mul_add_mod]
    have hrem_leg : legendreSym p (k ^ 2 % (4 * p) : ℕ) = 1 := by
      have hmod : (((k ^ 2 % (4 * p) : ℕ) : ℤ) : ZMod p) = ((k : ZMod p)) ^ 2 := by
        rw [Int.cast_natCast, ← ZMod.natCast_mod (k ^ 2 % (4 * p)) p,
          Nat.mod_mod_of_dvd _ (dvd_mul_left p 4), ZMod.natCast_mod, Nat.cast_pow]
      have hne0 : (((k ^ 2 % (4 * p) : ℕ) : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        intro hdvd
        have hmod0 : k ^ 2 % (4 * p) % p = 0 :=
          Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hdvd)
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p 4)] at hmod0
        have hpk : p ∣ k := hp.out.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hmod0)
        exact absurd (Nat.le_of_dvd hk.1.1 hpk) (by omega)
      refine (legendreSym.eq_one_iff p hne0).mpr ⟨(k : ZMod p), ?_⟩
      rw [hmod, sq]
    dsimp [φ]
    split_ifs with hlt
    · rw [Finset.mem_disjSum]
      left
      refine ⟨2 * p - k ^ 2 % (4 * p), ?_, rfl⟩
      simp only [A1, quadResModFourSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      have hmod_r : (((2 * p - k ^ 2 % (4 * p) : ℕ) : ℤ) : ZMod p) =
          -(((k ^ 2 % (4 * p) : ℕ) : ℤ) : ZMod p) := by
        rw [Nat.cast_sub hlt.le]; push_cast; simp
      have hleg_r : legendreSym p ((2 * p - k ^ 2 % (4 * p) : ℕ) : ℤ) =
          legendreSym p (-((k ^ 2 % (4 * p) : ℕ) : ℤ)) := by
        simp only [legendreSym, hmod_r, Int.cast_neg, Int.cast_natCast]
      rw [hleg_r, neg_eq_neg_one_mul, legendreSym.mul, legendreSym.at_neg_one hp2,
        ZMod.χ₄_nat_one_mod_four hp4, one_mul, hrem_leg]
    · rw [Finset.mem_disjSum]
      right
      refine ⟨k ^ 2 % (4 * p) - 2 * p, ?_, rfl⟩
      simp only [A3, quadResModFourSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      have hmod_r : (((k ^ 2 % (4 * p) - 2 * p : ℕ) : ℤ) : ZMod p) =
          (((k ^ 2 % (4 * p) : ℕ) : ℤ) : ZMod p) := by
        rw [Nat.cast_sub (by omega)]; push_cast; simp
      simpa only [legendreSym, hmod_r] using hrem_leg
  have hφ_inj : Set.InjOn φ K := by
    intro a ha b hb hab
    simp only [K, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
    have hrem_eq : a ^ 2 % (4 * p) = b ^ 2 % (4 * p) := by
      dsimp [φ] at hab
      split_ifs at hab <;> simp at hab <;> omega
    have hdvd4p : ((4 * p : ℕ) : ℤ) ∣ (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by
      have hz : ((a ^ 2 % (4 * p) : ℕ) : ZMod (4 * p)) = ((b ^ 2 % (4 * p) : ℕ) : ZMod (4 * p)) :=
        congrArg Nat.cast hrem_eq
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow] at hz
      have hsub : (((a : ℤ) ^ 2 - (b : ℤ) ^ 2 : ℤ) : ZMod (4 * p)) = 0 := by
        push_cast; exact sub_eq_zero.mpr hz
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
    have hp_dvd : (p : ℤ) ∣ ((a : ℤ) - b) * ((a : ℤ) + b) := by
      have hfac : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = ((a : ℤ) - b) * ((a : ℤ) + b) := by ring
      rw [← hfac]
      have hdvd4p' : (4 : ℤ) * (p : ℤ) ∣ (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by exact_mod_cast hdvd4p
      exact dvd_trans (dvd_mul_left (p : ℤ) 4) hdvd4p'
    rcases Int.Prime.dvd_mul' hp.out hp_dvd with hdsub | hdadd
    · have : (a : ℤ) = b := by
        rcases hdsub with ⟨c, hc⟩
        have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha.1.1
        have ha2 : (a : ℤ) < p := by exact_mod_cast ha.1.2
        have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb.1.1
        have hb2 : (b : ℤ) < p := by exact_mod_cast hb.1.2
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
        have hc0 : c = 0 := by nlinarith
        rw [hc0, mul_zero] at hc
        omega
      exact_mod_cast this
    · exfalso
      obtain ⟨ka, rfl⟩ := ha.2
      obtain ⟨kb, rfl⟩ := hb.2
      rcases hdadd with ⟨c, hc⟩
      have ha1 : (1 : ℤ) ≤ 2 * (ka : ℤ) + 1 := by exact_mod_cast ha.1.1
      have ha2 : 2 * (ka : ℤ) + 1 < p := by exact_mod_cast ha.1.2
      have hb1 : (1 : ℤ) ≤ 2 * (kb : ℤ) + 1 := by exact_mod_cast hb.1.1
      have hb2 : 2 * (kb : ℤ) + 1 < p := by exact_mod_cast hb.1.2
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
      have hc_gt : 0 < c := by
        have hpc : 0 < (p : ℤ) * c := by omega
        exact pos_of_mul_pos_right hpc hp_pos.le
      have hc_lt : c < 2 := by
        have hpc : (p : ℤ) * c < (p : ℤ) * 2 := by omega
        exact (mul_lt_mul_iff_right₀ hp_pos).mp hpc
      have hc1 : c = 1 := by omega
      rw [hc1, mul_one] at hc
      omega
  have hcard_disj : (A1.disjSum A3).card = K.card := by
    rw [Finset.card_disjSum, ← Finset.card_union_of_disjoint hdisj_A, hcard_union, hcard_K]
  have hbij_φ : Finset.image φ K = A1.disjSum A3 :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hφ_mem)
      (by rw [Finset.card_image_of_injOn hφ_inj, hcard_disj])
  have hsum_φ : ∑ k ∈ K, (2 * (p : ℚ) - ((k ^ 2 % (4 * p) : ℕ) : ℚ)) =
      sumQuadResModFour p 1 - sumQuadResModFour p 3 := by
    have h1 : ∑ x ∈ A1.disjSum A3, Sum.elim (fun j : ℕ ↦ (j : ℚ)) (fun j : ℕ ↦ -(j : ℚ)) x =
        sumQuadResModFour p 1 - sumQuadResModFour p 3 := by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, sumQuadResModFour,
        sub_eq_add_neg]
      rfl
    rw [← h1, ← hbij_φ, Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [K, Finset.mem_filter, Finset.mem_Ico] at hk
    dsimp [φ]
    split_ifs with hlt
    · simp only [Sum.elim_inl]
      rw [Nat.cast_sub hlt.le]
      push_cast; ring
    · simp only [Sum.elim_inr]
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
  rw [classNumber_eq_sub_sumQuadResModFour hp4, hsum_φ]

/-- **Lemma 5.5 (`(4.9)`).** For any prime `p ≡ 1 (mod 4)`,
`h(-p) = (1 / p) * ∑_{k=1}^{p-1} (2p - Rem(k² ÷ 4p))`. -/
theorem classNumber_eq_sum_sub_sq_mod_four_mul
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      (1 / (p : ℚ)) * ∑ k ∈ Finset.Ico 1 p,
        (2 * (p : ℚ) - ((k ^ 2 % (4 * p) : ℕ) : ℚ)) := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 p) Odd, mul_add,
    ← classNumber_eq_sum_odd_sub_sq_mod_four_mul hp4]
  have heven_zero : ∑ k ∈ (Finset.Ico 1 p).filter (fun k ↦ ¬ Odd k),
      (2 * (p : ℚ) - ((k ^ 2 % (4 * p) : ℕ) : ℚ)) = 0 := by
    have hbij : ∑ k ∈ (Finset.Ico 1 p).filter (fun k ↦ ¬ Odd k),
        (2 * (p : ℚ) - ((k ^ 2 % (4 * p) : ℕ) : ℚ)) =
        4 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), ((p : ℚ) / 2 - ((j ^ 2 % p : ℕ) : ℚ)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_nbij (fun j ↦ 2 * j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, fun h ↦ by obtain ⟨m, hm⟩ := h; omega⟩
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hk
        have hev : Even k := Nat.not_odd_iff_even.mp hk.2
        obtain ⟨j, rfl⟩ := hev
        exact ⟨j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
          dsimp only; omega⟩
      · intro j _
        have hsq4 : (2 * j) ^ 2 % (4 * p) = 4 * (j ^ 2 % p) := by
          have : (2 * j) ^ 2 = 4 * j ^ 2 := by ring
          rw [this, Nat.mul_mod_mul_left]
        rw [hsq4]
        push_cast
        ring
    rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      sum_sq_mod_prime (by omega : 3 ≤ p),
      sum_mul_legendreSym_eq_zero_of_mod_four_eq_one_rat hp4]
    have hsub : (p - 1) / 2 + 1 - 1 = (p - 1) / 2 := by omega
    have hdiv_q : (((p - 1) / 2 : ℕ) : ℚ) = ((p : ℚ) - 1) / 2 := by
      have h1 : 2 * ((p - 1) / 2) + 1 = p := by omega
      have h2 : (2 : ℚ) * (((p - 1) / 2 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast h1
      linarith
    rw [hsub, hdiv_q]
    ring
  rw [heven_zero, mul_zero, add_zero]

/-- Auxiliary indicator `ε(p) = 0` for `p ≡ 3 (mod 8)` and `1` for `p ≡ 7 (mod 8)` in Lemma 5.6. -/
def epsilonPrime (p : ℕ) : ℚ :=
  if p % 8 = 7 then 1 else 0

/-- **Lemma 5.6 (`(4.10)`).** For any prime `p ≡ 3 (mod 4)` with `p ≠ 3`,
`(1 / (2p)) * ∑_{k=1}^{p-1} Rem(k² ÷ 4p) = p - 3 / 2 + (ε(p) - 2) * h(-p)`. -/
theorem sum_sq_mod_four_mul_of_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : p ≠ 3) :
    (1 / (2 * (p : ℚ))) * ∑ k ∈ Finset.Ico 1 p, ((k ^ 2 % (4 * p) : ℕ) : ℚ) =
      (p : ℚ) - 3 / 2 + (epsilonPrime p - 2) *
        (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) := by
  have hp7 : 7 ≤ p := by have := hp.out.two_le; omega
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 2
  have hp_eq : p = 2 * m + 1 := by omega
  have hsplit_all : ∑ k ∈ Finset.Ico 1 p, (k ^ 2 % (4 * p)) =
      4 * ∑ k ∈ Finset.Icc 1 m, (k ^ 2 % p) +
        ∑ k ∈ Finset.Icc 1 m, ((p - 2 * k) ^ 2 % (4 * p)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 p) (fun k ↦ ¬ Odd k)]
    congr 1
    · rw [Finset.mul_sum]
      refine (Finset.sum_nbij (fun j ↦ 2 * j) ?_ ?_ ?_ ?_).symm
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, fun h ↦ by obtain ⟨r, hr⟩ := h; omega⟩
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro k hk; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hk
        obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp hk.2
        exact ⟨j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
          dsimp only; omega⟩
      · intro j _
        have hsq4 : (2 * j) ^ 2 % (4 * p) = 4 * (j ^ 2 % p) := by
          have : (2 * j) ^ 2 = 4 * j ^ 2 := by ring
          rw [this, Nat.mul_mod_mul_left]
        rw [hsq4]
    · refine (Finset.sum_nbij (fun j ↦ p - 2 * j) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, not_not.mpr ⟨m - j, by omega⟩⟩
      · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
      · intro k hk; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hk
        obtain ⟨r, rfl⟩ := not_not.mp hk.2
        exact ⟨m - r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
          dsimp only; omega⟩
  have hdiff_each : ∀ k ∈ Finset.Icc 1 m,
      (((p - 2 * k) ^ 2 % (4 * p) : ℕ) : ℤ) - 4 * ((k ^ 2 % p : ℕ) : ℤ) =
        if k ^ 2 % p ≤ (p - 3) / 4 then 3 * (p : ℤ) else -(p : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    set q := k ^ 2 / p
    set r := k ^ 2 % p
    have hr_lt : r < p := Nat.mod_lt _ hp.out.pos
    have hp_sq : p ^ 2 = 4 * p * ((p - 3) / 4) + 3 * p := by
      have hdiv4 : 4 * ((p - 3) / 4) = p - 3 := Nat.mul_div_cancel' (by omega : 4 ∣ p - 3)
      have h4 : 4 * ((p - 3) / 4) + 3 = p := by
        calc
          4 * ((p - 3) / 4) + 3 = (p - 3) + 3 := by rw [hdiv4]
          _ = p := Nat.sub_add_cancel (by omega)
      calc
        p ^ 2 = p * p := sq p
        _ = p * (4 * ((p - 3) / 4) + 3) := by rw [h4]
        _ = 4 * p * ((p - 3) / 4) + 3 * p := by ring
    have hsub_sq : (p - 2 * k) ^ 2 + 4 * p * k =
        4 * p * ((p - 3) / 4 + q) + (3 * p + 4 * r) := by
      have h2 : (p - 2 * k) ^ 2 + 4 * p * k = p ^ 2 + 4 * k ^ 2 := by
        have hz : (((p - 2 * k) ^ 2 + 4 * p * k : ℕ) : ℤ) = ((p ^ 2 + 4 * k ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub (by omega)]
          push_cast
          ring
        exact_mod_cast hz
      have hk2 : k ^ 2 = p * q + r := (Nat.div_add_mod (k ^ 2) p).symm
      rw [h2, hp_sq, hk2]; ring
    split_ifs with hle
    · have hmod_eq : (p - 2 * k) ^ 2 % (4 * p) = 3 * p + 4 * r := by
        have hlt4p : 3 * p + 4 * r < 4 * p := by omega
        have hlhs : ((p - 2 * k) ^ 2 + 4 * p * k) % (4 * p) = (p - 2 * k) ^ 2 % (4 * p) := by
          rw [mul_comm (4 * p) k, Nat.add_mul_mod_self_right]
        rw [← hlhs, hsub_sq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt4p]
      rw [hmod_eq]; push_cast; ring
    · have hmod_eq : (p - 2 * k) ^ 2 % (4 * p) = 4 * r - p := by
        have hgep : p ≤ 4 * r := by omega
        have hlt4p : 4 * r - p < 4 * p := by omega
        have hlhs : ((p - 2 * k) ^ 2 + 4 * p * k) % (4 * p) = (p - 2 * k) ^ 2 % (4 * p) := by
          rw [mul_comm (4 * p) k, Nat.add_mul_mod_self_right]
        have hrhs : 4 * p * ((p - 3) / 4 + q) + (3 * p + 4 * r) =
            4 * p * ((p - 3) / 4 + q + 1) + (4 * r - p) := by
          calc
            4 * p * ((p - 3) / 4 + q) + (3 * p + 4 * r)
              = 4 * p * ((p - 3) / 4 + q) + 4 * p + (4 * r - p) := by omega
            _ = 4 * p * ((p - 3) / 4 + q + 1) + (4 * r - p) := by ring
        rw [← hlhs, hsub_sq, hrhs, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt4p]
      rw [hmod_eq, Nat.cast_sub (by omega)]; push_cast; ring
  let N := #{k ∈ Finset.Icc 1 m | k ^ 2 % p ≤ (p - 3) / 4}
  have hS_diff : (∑ k ∈ Finset.Icc 1 m, (((p - 2 * k) ^ 2 % (4 * p) : ℕ) : ℤ)) -
      4 * ∑ k ∈ Finset.Icc 1 m, ((k ^ 2 % p : ℕ) : ℤ) =
      4 * (p : ℤ) * (N : ℤ) - (p : ℤ) * (m : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff_each]
    have hsplit_ite : ∑ k ∈ Finset.Icc 1 m,
        (if k ^ 2 % p ≤ (p - 3) / 4 then 3 * (p : ℤ) else -(p : ℤ)) =
        ∑ k ∈ Finset.Icc 1 m,
          ((if k ^ 2 % p ≤ (p - 3) / 4 then (1 : ℤ) else 0) * (4 * (p : ℤ)) - (p : ℤ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit_ite, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_boole,
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1]; ring
  have hN_card : N =
      ((Finset.Icc 1 ((p - 3) / 4)).filter (fun j : ℕ ↦ legendreSym p (j : ℤ) = 1)).card := by
    refine Finset.card_nbij (fun k : ℕ ↦ k ^ 2 % p) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hrem_pos : 0 < k ^ 2 % p := by
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        have hpk : p ∣ k := hp.out.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)
        exact absurd (Nat.le_of_dvd hk.1.1 hpk) (by omega)
      refine ⟨⟨Nat.succ_le_of_lt hrem_pos, hk.2⟩, ?_⟩
      have hmod : (((k ^ 2 % p : ℕ) : ℤ) : ZMod p) = ((k : ZMod p)) ^ 2 := by
        rw [Int.cast_natCast, ZMod.natCast_mod, Nat.cast_pow]
      have hne0 : (((k ^ 2 % p : ℕ) : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast Nat.not_dvd_of_pos_of_lt hrem_pos (Nat.mod_lt _ hp.out.pos)
      exact (legendreSym.eq_one_iff p hne0).mpr ⟨(k : ZMod p), by rw [hmod, sq]⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      dsimp only at hab
      have hz : ((a : ZMod p)) ^ 2 = ((b : ZMod p)) ^ 2 := by
        have h' := congrArg (Nat.cast : ℕ → ZMod p) hab
        simpa [ZMod.natCast_mod, Nat.cast_pow] using h'
      have hfac : ((a : ZMod p) - (b : ZMod p)) * ((a : ZMod p) + (b : ZMod p)) = 0 := by
        linear_combination hz
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · have heq : (a : ZMod p) = (b : ZMod p) := sub_eq_zero.mp hsub
        have hval := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      · exfalso
        have hdvd : p ∣ a + b := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]; exact hadd
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
      have hne0 : ((j : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast Nat.not_dvd_of_pos_of_lt hj.1.1 (by omega)
      rcases (legendreSym.eq_one_iff p hne0).mp hj.2 with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        rintro rfl; simp only [mul_zero] at hr
        exact hne0 (by simpa using hr)
      have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦ hr0
        (by rw [← ZMod.natCast_zmod_val r, h0, Nat.cast_zero])
      have hr_lt : r.val < p := ZMod.val_lt r
      let k := if r.val ≤ m then r.val else p - r.val
      have hk_mem : k ∈ Finset.Icc 1 m := by
        rw [Finset.mem_Icc]; dsimp [k]; split_ifs <;> omega
      have hk_sq : k ^ 2 % p = j := by
        have hz : ((k ^ 2 % p : ℕ) : ZMod p) = (j : ZMod p) := by
          rw [ZMod.natCast_mod, Nat.cast_pow]
          have hkz : (k : ZMod p) = r ∨ (k : ZMod p) = -r := by
            dsimp [k]; split_ifs
            · exact Or.inl (ZMod.natCast_zmod_val r)
            · right; rw [Nat.cast_sub hr_lt.le, ZMod.natCast_self, zero_sub,
                ZMod.natCast_zmod_val]
          rcases hkz with h | h <;> rw [h]
          · rw [sq, ← hr, Int.cast_natCast]
          · rw [neg_sq, sq, ← hr, Int.cast_natCast]
        have hval := congrArg ZMod.val hz
        rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.out.pos),
          ZMod.val_natCast_of_lt (by omega)] at hval
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hk_mem, by rw [hk_sq]; exact hj.1.2⟩),
        hk_sq⟩
  have hN_val : (N : ℚ) = ((p : ℚ) - 3) / 8 + (1 / 2 : ℚ) * epsilonPrime p *
      (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) := by
    have hsum_leg : (∑ j ∈ (Finset.Icc 1 ((p - 3) / 4) : Finset ℕ), (legendreSym p (j : ℤ) : ℚ)) =
        epsilonPrime p *
          (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) := by
      have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases hp8 with h83 | h87
      · have h0 := legendreSym.sum_Icc_eq_zero_of_mod_eight_eq_three h83
        have h0q :
            (∑ j ∈ (Finset.Icc 1 ((p - 3) / 4) : Finset ℕ), (legendreSym p (j : ℤ) : ℚ)) = 0 := by
          exact_mod_cast h0
        simp [epsilonPrime, h83, h0q]
      · have h7 := legendreSym.sum_Icc_eq_classNumber_of_mod_eight_eq_seven h87
        have h7q : (∑ j ∈ (Finset.Icc 1 ((p - 3) / 4) : Finset ℕ), (legendreSym p (j : ℤ) : ℚ)) =
            (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) := by
          exact_mod_cast h7
        simp [epsilonPrime, h87, h7q]
    have hcard_q : (N : ℚ) =
        ∑ j ∈ (Finset.Icc 1 ((p - 3) / 4) : Finset ℕ), ((legendreSym p (j : ℤ) : ℚ) + 1) / 2 := by
      rw [hN_card, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hne0 : ((j : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast Nat.not_dvd_of_pos_of_lt hj.1 (by omega)
      rcases legendreSym.eq_one_or_neg_one p hne0 with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    rw [hcard_q]
    simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, mul_one, hsum_leg]
    have hsub_q : (((p - 3) / 4 + 1 - 1 : ℕ) : ℚ) = ((p : ℚ) - 3) / 4 := by
      have h1 : 4 * ((p - 3) / 4 + 1 - 1) + 3 = p := by omega
      have h2 : (4 : ℚ) * (((p - 3) / 4 + 1 - 1 : ℕ) : ℚ) + 3 = (p : ℚ) := by exact_mod_cast h1
      linarith
    rw [hsub_q]
    ring
  have hS_diff_q : (∑ k ∈ Finset.Icc 1 m, (((p - 2 * k) ^ 2 % (4 * p) : ℕ) : ℚ)) -
      4 * ∑ k ∈ Finset.Icc 1 m, ((k ^ 2 % p : ℕ) : ℚ) =
      4 * (p : ℚ) * (N : ℚ) - (p : ℚ) * (m : ℚ) := by
    exact_mod_cast hS_diff
  have hsplit_q : ∑ k ∈ Finset.Ico 1 p, ((k ^ 2 % (4 * p) : ℕ) : ℚ) =
      4 * ∑ k ∈ Finset.Icc 1 m, ((k ^ 2 % p : ℕ) : ℚ) +
        ∑ k ∈ Finset.Icc 1 m, (((p - 2 * k) ^ 2 % (4 * p) : ℕ) : ℚ) := by
    exact_mod_cast hsplit_all
  have hm_q : (m : ℚ) = ((p : ℚ) - 1) / 2 := by
    have h1 : (2 : ℚ) * (m : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hp_eq.symm
    linarith
  have hhalf_rem : ∑ k ∈ Finset.Icc 1 m, ((k ^ 2 % p : ℕ) : ℚ) =
      (p : ℚ) * ((p : ℚ) - 1) / 4 - (p : ℚ) / 2 *
        (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) := by
    have hcl := classNumber_prime_mod_four_eq_three hp4 hp3
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [sum_sq_mod_prime (by omega : 3 ≤ p), hcl]
    field_simp [hp0]
    ring
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hsplit_q]
  have htot : 4 * ∑ k ∈ Finset.Icc 1 m, ((k ^ 2 % p : ℕ) : ℚ) +
      ∑ k ∈ Finset.Icc 1 m, (((p - 2 * k) ^ 2 % (4 * p) : ℕ) : ℚ) =
      8 * ∑ k ∈ Finset.Icc 1 m, ((k ^ 2 % p : ℕ) : ℚ) +
        (4 * (p : ℚ) * (N : ℚ) - (p : ℚ) * (m : ℚ)) := by
    linarith
  rw [htot, hhalf_rem, hN_val, hm_q]
  field_simp [hp0]
  ring

/-- The coefficient `δ(p)` in Proposition 5.2: `1/2` for `p ≡ 1 (mod 4)`, `2` for
`p ≡ 3 (mod 8)`, and `1` for `p ≡ 7 (mod 8)`. -/
def deltaPrime (p : ℕ) : ℚ :=
  if p % 4 = 1 then 1 / 2
  else if p % 8 = 3 then 2
  else 1

/-- Definitional unfolding lemma for `deltaPrime`. -/
theorem deltaPrime_def (p : ℕ) :
    deltaPrime p = if p % 4 = 1 then 1 / 2 else if p % 8 = 3 then 2 else 1 :=
  rfl

/-- **Proposition 5.2 (`(4.4)`).** For any prime `p ≥ 5`,
`f(4p) = 1 / 4 + p / 2 - δ(p) * h(-p)`. -/
theorem bouniakowskiDefect_four_mul_prime
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    bouniakowskiDefect (4 * p) =
      1 / 4 + (p : ℚ) / 2 - deltaPrime p *
        (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have h4 : 4 ∣ 4 * p := dvd_mul_right 4 p
  have hdiv : (4 * p) / 4 = p * 1 ^ 2 := by
    rw [Nat.mul_div_right p (by decide), one_pow, mul_one]
  rw [bouniakowskiDefect_eq_of_four_dvd (by omega) h4 hp.out.squarefree hdiv]
  have hhalf : (4 * p) / 2 = 2 * p := by omega
  have hsplit1 : Finset.Icc 1 (2 * p) = insert (2 * p) (Finset.Ico 1 (2 * p)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot1 : 2 * p ∉ Finset.Ico 1 (2 * p) := by simp
  have hsplit2 : Finset.Ico 1 (2 * p) =
      Finset.Ico 1 p ∪ insert p (Finset.Ico (p + 1) (2 * p)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
  have hdisj : Disjoint (Finset.Ico 1 p) (insert p (Finset.Ico (p + 1) (2 * p))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Ico, Finset.mem_insert] at hx1 hx2; omega
  have hnot2 : p ∉ Finset.Ico (p + 1) (2 * p) := by simp
  have hupper : ∑ k ∈ Finset.Ico (p + 1) (2 * p), ((k ^ 2 % (4 * p) : ℕ) : ℚ) =
      ∑ k ∈ Finset.Ico 1 p, ((k ^ 2 % (4 * p) : ℕ) : ℚ) := by
    refine (Finset.sum_nbij (fun k ↦ 2 * p - k) ?_ ?_ ?_ ?_).symm
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at hab; omega
    · intro b hb; rw [Finset.mem_coe, Finset.mem_Ico] at hb
      exact ⟨2 * p - b, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by
        dsimp only; omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      have hsub : (2 * p - k) ^ 2 = 4 * p * (p - k) + k ^ 2 := by
        have : 2 * p - k + k = 2 * p := by omega
        zify [show k ≤ 2 * p by omega, show k ≤ p by omega]; ring
      rw [hsub, Nat.mul_add_mod]
  have htop : (2 * p) ^ 2 % (4 * p) = 0 := by
    have : (2 * p) ^ 2 = (4 * p) * p := by ring
    rw [this, Nat.mul_mod_right]
  have hmid : p ^ 2 % (4 * p) = (p % 4) * p := by
    have h4p : 4 * (p / 4) + p % 4 = p := Nat.div_add_mod p 4
    have hlt : (p % 4) * p < 4 * p :=
      Nat.mul_lt_mul_of_pos_right (Nat.mod_lt p (by decide)) hp.out.pos
    have hid : p ^ 2 = 4 * p * (p / 4) + (p % 4) * p := by
      calc
        p ^ 2 = p * (4 * (p / 4) + p % 4) := by rw [sq, h4p]
        _ = 4 * p * (p / 4) + (p % 4) * p := by ring
    rw [hid, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hhalf, hsplit1, Finset.sum_insert hnot1, htop, Nat.cast_zero, zero_add,
    hsplit2, Finset.sum_union hdisj, Finset.sum_insert hnot2, hmid, hupper]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp hp_odd; omega
  rcases hp_mod with hp1 | hp3
  · have hrem4p : ∑ k ∈ Finset.Ico 1 p, ((k ^ 2 % (4 * p) : ℕ) : ℚ) =
        2 * (p : ℚ) * ((p : ℚ) - 1) -
          (p : ℚ) * (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) := by
      have h5 := classNumber_eq_sum_sub_sq_mod_four_mul hp1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h5
      have hp1_sub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hp1_sub] at h5
      field_simp [hp0] at h5
      linarith
    simp only [deltaPrime, hp1, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
    rw [hrem4p]
    field_simp [hp0]
    ring
  · have hrem4p : ∑ k ∈ Finset.Ico 1 p, ((k ^ 2 % (4 * p) : ℕ) : ℚ) =
        2 * (p : ℚ) * ((p : ℚ) - 3 / 2 + (epsilonPrime p - 2) *
          (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ)) := by
      have h6 := sum_sq_mod_four_mul_of_mod_four_eq_three hp3 (by omega : p ≠ 3)
      field_simp [hp0] at h6
      linarith
    have hdelta_eps : deltaPrime p = 2 - epsilonPrime p := by
      simp only [deltaPrime, epsilonPrime, show p % 4 ≠ 1 by omega, ↓reduceIte]
      have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases hp8 with h83 | h87
      · simp [h83]
      · simp [h87]; norm_num
    simp only [hp3, Nat.cast_mul, Nat.cast_ofNat]
    rw [hrem4p, hdelta_eps]
    field_simp [hp0]
    ring

end Papers.arxiv_2510_04387
