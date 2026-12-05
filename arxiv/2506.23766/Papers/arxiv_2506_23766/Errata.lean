module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766 (v2), https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import Papers.arxiv_2506_23766.GramMatrices
public import Papers.arxiv_2506_23766.CarefreeLocal
public import Papers.arxiv_2506_23766.TorusOrbits
public import PaperLib.NumberTheory.NumberField.LatticeShape
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2506_23766.PureQuarticIso
import Mathlib.Data.Int.Order.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples to Source Discrepancies

This module records machine-checked counterexamples for the mathematical discrepancies in the
active source manuscript `Apr_14.tex` (`arXiv:2506.23766v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_23766.erratum_denominator_two_pow`: sign of the `2`-power exponent in the
  asymptotic denominator of Theorem 1.4 (`Apr_14.tex:443`).
* `Papers.arxiv_2506_23766.erratum_odd_carefree_per_b_count`: `(ℓ - 1) / (ℓ + 1)` typo in
  `α(n)` (`Apr_14.tex:1107`) and failure to exclude `ℓ = 2` from the Euler product and `α(b)`
  (`Apr_14.tex:430, 447, 449, 1374-1375, 1385`).
* `Papers.arxiv_2506_23766.erratum_two_carefree_n_tau`: omitted `2`-carefree condition in
  `n_τ(b)` at `τ = 4, b = 1` over `ZMod 32` (`Apr_14.tex:1230, 1237`).
* `Papers.arxiv_2506_23766.erratum_M_III_ten_vs_thirteen`: residue `10 (mod 16)` belongs to
  Type II rather than Type III, whereas `13 (mod 16)` belongs to Type III (`Apr_14.tex:456`).
* `Papers.arxiv_2506_23766.erratum_typeII_small_even_a_omitted`: normal form `(i')–(iv')` with
  `8 ∤ m` omits the even-`a` Type II field `K_{54}` (`(2, 1, 3)`) (`Apr_14.tex:613, 620, 1410`).
* `Papers.arxiv_2506_23766.erratum_theorem13_unnormalized`: Theorem 1.3 (`Apr_14.tex:416-422`)
  requires Funakura normal form (`m₁ = 2, m₂ = 8`), and `(i')–(iv')` (`Apr_14.tex:617-622`)
  without `Odd c` fails on `m₁ = 24, m₂ = -24`.
* `Papers.arxiv_2506_23766.erratum_integral_vs_sum_psi`: integrating a step function with
  Lebesgue measure over `[1, R₂]` disagrees with `ψ(R₂)` (`Apr_14.tex:1111, 1120`) and
  `[R₂', R₂)` disagrees with `ψ(R₂) - ψ(R₂')` (`Apr_14.tex:435-437, 447`).
* `Papers.arxiv_2506_23766.erratum_closed_rectangle_inclusion_exclusion`: inclusion-exclusion
  of closed rectangles fails for discrete lattice counts at integer boundaries
  (`Apr_14.tex:1414-1426`).
* `Papers.arxiv_2506_23766.erratum_gram_entries`: explicit Minkowski Gram-matrix `(4, 4)`
  discrepancies on genuine Funakura-normal pure quartic fields of Types I, IV, and V
  (`Apr_14.tex:757, 882, 939`).
* `Papers.arxiv_2506_23766.erratum_shape_matrix_slot_order`: diagonal slot-order mismatch and
  `j(1)` mixing on the genuine Type I Funakura-normal field `K_{-63}` (`(-7, 3, 1)`)
  (`Apr_14.tex:402-409, 1077-1084`).
* `Papers.arxiv_2506_23766.erratum_prop44_error_exponent`: `∑_{b=1}^{⌊R₂⌋} b^{-1/3}` grows
  strictly faster than `C * √R₂` (`Apr_14.tex:1210`).
-/

public section

namespace Papers.arxiv_2506_23766

open Matrix NumberField

/-! ### 1. Denominator `2`-power exponent (`Apr_14.tex:443`) -/

/-- In Theorem 1.4 (`Apr_14.tex:443`), the asymptotic denominator is written as
`2^{r_*/3} X^{1/3}` instead of `2^{-r_*/3} X^{1/3}` (coming from `2^{r_*} a^3 b^2 c^3 ≤ X`,
i.e. `a b^{2/3} c ≤ 2^{-r_*/3} X^{1/3}`). For every `QuarticType` (`r_* ∈ {2, 4, 8}`) and every
`X > 0`, the two denominators strictly disagree, with ratio `2^{2 r_* / 3} > 1`. -/
theorem erratum_denominator_two_pow (t : QuarticType) {X : ℝ} (hX : 0 < X) :
    (2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ (1 / 3 : ℝ) <
        (2 : ℝ) ^ ((discTwoExp t : ℝ) / 3) * X ^ (1 / 3 : ℝ) ∧
      (2 : ℝ) ^ ((discTwoExp t : ℝ) / 3) ≠ (2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) ∧
      ((2 : ℝ) ^ ((discTwoExp t : ℝ) / 3) * X ^ (1 / 3 : ℝ)) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ (1 / 3 : ℝ)) =
        (2 : ℝ) ^ (2 * (discTwoExp t : ℝ) / 3) := by
  have hr_pos : (0 : ℝ) < (discTwoExp t : ℝ) := by
    cases t <;> norm_num
  have hlt_pow :
      (2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) < (2 : ℝ) ^ ((discTwoExp t : ℝ) / 3) := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    linarith
  have hXpow_pos : (0 : ℝ) < X ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hX _
  refine ⟨mul_lt_mul_of_pos_right hlt_pow hXpow_pos, ne_of_gt hlt_pow, ?_⟩
  have hXne : X ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt hXpow_pos
  rw [mul_div_mul_right _ _ hXne, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-! ### 2. `α(n)` ratio typo and `ℓ = 2` exclusion (`Apr_14.tex:430, 1107, 1374-1385`) -/

/-- Local carefree count in `(ZMod 9)^2` for a fixed residue `b : ZMod 9`, requiring `9 ∤ ab`,
`9 ∤ bc`, and `9 ∤ ca`. -/
def carefreeCountModNine (b : ZMod 9) : ℕ :=
  ((Finset.univ : Finset (ZMod 9 × ZMod 9)).filter fun p ↦
    p.1 * b ≠ 0 ∧ b * p.2 ≠ 0 ∧ p.2 * p.1 ≠ 0).card

private lemma carefreeCountModNine_def (b : ZMod 9) :
    carefreeCountModNine b =
      ((Finset.univ : Finset (ZMod 9 × ZMod 9)).filter fun p ↦
        p.1 * b ≠ 0 ∧ b * p.2 ≠ 0 ∧ p.2 * p.1 ≠ 0).card := by
  rfl

/-- At `ℓ = 3`, for every `b : ZMod 9` with `3 ∤ b` (e.g. `b = 1`), the carefree pair count in
`(ZMod 9)^2` is `60` (density `60 / 81 = 1 - 3/3^2 + 2/3^3`), while at `b = 3` it is `36`, giving
relative weight `36 / 60 = 3 / (3 + 2)`, refuting the `(ℓ - 1)/(ℓ + 1)` factor printed in Section 4
(`Apr_14.tex:1107`). Moreover, `Apr_14.tex:430, 447, 449, 1374-1375, 1385` fail to exclude `ℓ = 2`:
`(localPrimeCarefree 2).card = 20`, and the `2`-adic condition is already inside `n_τ(b) / 32^2`,
so including `ℓ = 2` introduces spurious factors `1 - 3/2^2 + 2/2^3 = 1/2 ≠ 1` and
`2 / (2 + 2) = 1/2 ≠ 1` (whereas `alphaTrue 2 = 2^(-2/3)`). -/
theorem erratum_odd_carefree_per_b_count :
    carefreeCountModNine 1 = 60 ∧
      (∀ b : ZMod 9, b.val % 3 ≠ 0 → carefreeCountModNine b = 60) ∧
      carefreeCountModNine 3 = 36 ∧
      (carefreeCountModNine 3 : ℚ) / (carefreeCountModNine 1 : ℚ) = (3 : ℚ) / (3 + 2) ∧
      ((3 : ℚ) - 1) / (3 + 1) ≠ (3 : ℚ) / (3 + 2) ∧
      (60 : ℚ) / 81 = 1 - 3 / 3 ^ 2 + 2 / 3 ^ 3 ∧
      (1 : ℚ) - 3 / 2 ^ 2 + 2 / 2 ^ 3 = 1 / 2 ∧
      (1 : ℚ) - 3 / 2 ^ 2 + 2 / 2 ^ 3 ≠ 1 ∧
      (2 : ℚ) / (2 + 2) = 1 / 2 ∧
      (2 : ℚ) / (2 + 2) ≠ 1 ∧
      (localPrimeCarefree 2).card = 20 ∧
      alphaTrue 2 = (2 : ℝ) ^ (-(2 : ℝ) / 3) ∧
      alphaTrue 2 ≠ (2 : ℝ) ^ (-(2 : ℝ) / 3) * ((2 : ℝ) / (2 + 2)) := by
  have h1 : carefreeCountModNine 1 = 60 := by
    rw [carefreeCountModNine_def]; decide
  have h3 : carefreeCountModNine 3 = 36 := by
    rw [carefreeCountModNine_def]; decide
  have hall : ∀ b : ZMod 9, b.val % 3 ≠ 0 → carefreeCountModNine b = 60 := by
    rw [show (∀ b : ZMod 9, b.val % 3 ≠ 0 → carefreeCountModNine b = 60) ↔
      ∀ b : ZMod 9, b.val % 3 ≠ 0 →
        ((Finset.univ : Finset (ZMod 9 × ZMod 9)).filter fun p ↦
          p.1 * b ≠ 0 ∧ b * p.2 ≠ 0 ∧ p.2 * p.1 ≠ 0).card = 60 from by
        simp only [carefreeCountModNine_def]]
    decide
  have hlp2 : (localPrimeCarefree 2).card = 20 := by
    rw [card_localPrimeCarefree Nat.prime_two]
    norm_num
  have ha2 : alphaTrue 2 = (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [alphaTrue_of_squarefree Nat.prime_two.squarefree, Nat.prime_two.primeFactors]
    simp
  have ha2_ne : alphaTrue 2 ≠ (2 : ℝ) ^ (-(2 : ℝ) / 3) * ((2 : ℝ) / (2 + 2)) := by
    rw [ha2]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) / 3) := by positivity
    intro heq
    linarith
  refine ⟨h1, hall, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlp2, ha2, ha2_ne⟩
  · rw [h1, h3]; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-! ### 3. 2-adic carefree count `n_τ(b)` and Type III (`Apr_14.tex:456, 1230, 1237`) -/

private lemma zmod32_even_cube_mod8 (c : ZMod 32) (hc : c.val % 2 = 0) :
    ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8) (c ^ 3) = 0 := by
  revert c hc
  decide

private lemma zmod32_odd_cube_mul_pow5 (c : ZMod 32) (hc : c.val % 2 = 1) :
    c ^ 3 * c ^ 5 = 1 := by
  revert c hc
  decide

private lemma zmod32_sol_four_implies_odd_and_mod4 (a c : ZMod 32)
    (h : a * (1 : ZMod 32) ^ 2 * c ^ 3 = 4) :
    c.val % 2 = 1 ∧ a = 4 * c ^ 5 ∧
      ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) a = 0 := by
  have hc_odd : c.val % 2 = 1 := by
    by_contra hne
    have hceven : c.val % 2 = 0 := by omega
    have h8 : ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8) (a * (1 : ZMod 32) ^ 2 * c ^ 3) =
        ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8) 4 := congrArg _ h
    rw [map_mul, zmod32_even_cube_mod8 c hceven, mul_zero] at h8
    exact (by decide : (0 : ZMod 8) ≠ ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8) 4) h8
  have ha_eq : a = 4 * c ^ 5 := by
    have hmul := congrArg (fun x : ZMod 32 ↦ x * c ^ 5) h
    simpa [mul_assoc, zmod32_odd_cube_mul_pow5 c hc_odd] using hmul
  have ha4 : ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) a = 0 := by
    rw [ha_eq, map_mul]
    have h4zero : ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (4 : ZMod 32) = 0 := by decide
    rw [h4zero, zero_mul]
  exact ⟨hc_odd, ha_eq, ha4⟩

/-- At `τ = 4 : ZMod 32` and `b = 1 : ZMod 32`, `Apr_14.tex:1237` defines `n_τ(b)` without the
`4 ∤ a` (`2`-carefree) condition of `\mathcal{A}_2^τ` (`Apr_14.tex:1230`). The unfiltered congruence
`a * 1^2 * c^3 ≡ 4 (mod 32)` has `16` solutions in `(ZMod 32)^2`, whereas every such solution has
`4 ∣ a`, leaving `0` solutions once `4 ∤ a` (or the full `2`-carefree condition) is imposed. -/
theorem erratum_two_carefree_n_tau :
    ((Finset.univ : Finset (ZMod 32 × ZMod 32)).filter fun p ↦
        p.1 * (1 : ZMod 32) ^ 2 * p.2 ^ 3 = 4).card = 16 ∧
      ((Finset.univ : Finset (ZMod 32 × ZMod 32)).filter fun p ↦
        ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) p.1 ≠ 0 ∧
          p.1 * (1 : ZMod 32) ^ 2 * p.2 ^ 3 = 4).card = 0 ∧
      ((Finset.univ : Finset (ZMod 32 × ZMod 32)).filter fun p ↦
        ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (p.1 * 1) ≠ 0 ∧
          ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (1 * p.2) ≠ 0 ∧
          ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (p.2 * p.1) ≠ 0 ∧
          p.1 * (1 : ZMod 32) ^ 2 * p.2 ^ 3 = 4).card = 0 ∧
      (16 : ℕ) ≠ 0 := by
  have h1 :
      ((Finset.univ : Finset (ZMod 32 × ZMod 32)).filter fun p ↦
        p.1 * (1 : ZMod 32) ^ 2 * p.2 ^ 3 = 4).card = 16 := by
    let oddSet : Finset (ZMod 32) := Finset.univ.filter fun c ↦ c.val % 2 = 1
    have hcard_odd : oddSet.card = 16 := by decide
    rw [← hcard_odd]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, oddSet] at hp ⊢
      exact (zmod32_sol_four_implies_odd_and_mod4 p.1 p.2 hp).1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1' := (zmod32_sol_four_implies_odd_and_mod4 p₁.1 p₁.2 hp₁).2.1
      have h2' := (zmod32_sol_four_implies_odd_and_mod4 p₂.1 p₂.2 hp₂).2.1
      exact Prod.ext (by rw [h1', h2', heq]) heq
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, oddSet] at hc
      refine ⟨(4 * c ^ 5, c), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hinv := zmod32_odd_cube_mul_pow5 c hc
      calc
        4 * c ^ 5 * (1 : ZMod 32) ^ 2 * c ^ 3 = 4 * (c ^ 3 * c ^ 5) := by ring
        _ = 4 := by rw [hinv, mul_one]
  have h2 :
      ((Finset.univ : Finset (ZMod 32 × ZMod 32)).filter fun p ↦
        ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) p.1 ≠ 0 ∧
          p.1 * (1 : ZMod 32) ^ 2 * p.2 ^ 3 = 4).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, c⟩ _ ⟨hne, heq⟩
    exact hne (zmod32_sol_four_implies_odd_and_mod4 a c heq).2.2
  have h3 :
      ((Finset.univ : Finset (ZMod 32 × ZMod 32)).filter fun p ↦
        ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (p.1 * 1) ≠ 0 ∧
          ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (1 * p.2) ≠ 0 ∧
          ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (p.2 * p.1) ≠ 0 ∧
          p.1 * (1 : ZMod 32) ^ 2 * p.2 ^ 3 = 4).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, c⟩ _ ⟨hne, _, _, heq⟩
    rw [mul_one] at hne
    exact hne (zmod32_sol_four_implies_odd_and_mod4 a c heq).2.2
  exact ⟨h1, h2, h3, by decide⟩

/-- In the definition of `M_III(b)` (`Apr_14.tex:456`), the residue classes modulo `16` are listed
as `4, 5, 10` instead of `4, 5, 13`. Every integer `m ≡ 10 (mod 16)` satisfies `m ≡ 2 (mod 4)` and
therefore has Type II (`quarticTypeOf m = .II ≠ .III`), whereas `m ≡ 13 (mod 16)` satisfies
`m ≡ 5 (mod 8)` and has Type III (`quarticTypeOf m = .III`). -/
theorem erratum_M_III_ten_vs_thirteen :
    (10 : ℤ) % 8 = 2 ∧
      quarticTypeOf 10 = .II ∧
      quarticTypeOf 10 ≠ .III ∧
      (13 : ℤ) % 8 = 5 ∧
      quarticTypeOf 13 = .III ∧
      (∀ m : ℤ, m % 16 = 10 → quarticTypeOf m = .II) ∧
      (∀ m : ℤ, m % 16 = 13 → quarticTypeOf m = .III) := by
  have h10 : ∀ m : ℤ, m % 16 = 10 → quarticTypeOf m = .II := by
    intro m hm
    rw [quarticTypeOf_def]
    have h8 : m % 8 = 2 := by omega
    have h4 : m % 4 = 2 := by omega
    simp [h8, h4]
  have h13 : ∀ m : ℤ, m % 16 = 13 → quarticTypeOf m = .III := by
    intro m hm
    rw [quarticTypeOf_def]
    have h8 : m % 8 = 5 := by omega
    have h4 : m % 4 = 1 := by omega
    simp [h8, h4]
  refine ⟨by decide, h10 10 (by decide), ?_, by decide, h13 13 (by decide), h10, h13⟩
  rw [h10 10 (by decide)]
  decide

/-! ### 4. Small even-`a` Type II fields omitted under `(i')–(iv')` with `8 ∤ m` -/

private lemma squarefree_int_two : Squarefree (2 : ℤ) :=
  Int.prime_two.squarefree

private lemma squarefree_int_three : Squarefree (3 : ℤ) :=
  (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).squarefree

/-- Replacing Funakura's `(i)–(v)` (`c` odd; `Apr_14.tex:613`) by `(i')–(iv')` (`|a| ≥ c`;
`Apr_14.tex:620`) together with `8 ∤ m` (`Apr_14.tex:441, 1410`) omits even-`a` Type II fields with
`|a| < c`. Concretely, `(a, b, c) = (2, 1, 3)` (`m = 54`) satisfies `IsFunakuraNormal`, has Type
II, and fails `IsLargeACNormal`, while its alternative normal-form representative `(3, 1, 2)`
(`m' = 24`, satisfying `54^3 = 24 * 9^4`) satisfies `8 ∣ 24` and therefore fails `8 ∤ m`. -/
theorem erratum_typeII_small_even_a_omitted :
    tripleValue 2 1 3 = 54 ∧
      IsFunakuraNormal 2 1 3 ∧
      quarticTypeOf (tripleValue 2 1 3) = .II ∧
      ¬ IsLargeACNormal 2 1 3 ∧
      tripleValue 3 1 2 = 24 ∧
      IsLargeACNormal 3 1 2 ∧
      (8 : ℤ) ∣ tripleValue 3 1 2 ∧
      ¬ IsFunakuraNormal 3 1 2 ∧
      tripleValue 2 1 3 ^ 3 = tripleValue 3 1 2 * 9 ^ 4 := by
  have hm54 : tripleValue 2 1 3 = 54 := by rw [tripleValue_def]; norm_num
  have hm24 : tripleValue 3 1 2 = 24 := by rw [tripleValue_def]; norm_num
  have hcop23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hcop32 : IsCoprime (3 : ℤ) 2 := hcop23.symm
  have hT213 : IsTripleNorm 2 1 3 := by
    rw [isTripleNorm_iff, hm54]
    refine ⟨squarefree_int_two, squarefree_one, squarefree_int_three,
      isCoprime_one_right, isCoprime_one_left, hcop32, by decide, by decide, by decide,
      by decide, by decide⟩
  have hT312 : IsTripleNorm 3 1 2 := by
    rw [isTripleNorm_iff, hm24]
    refine ⟨squarefree_int_three, squarefree_one, squarefree_int_two,
      isCoprime_one_right, isCoprime_one_left, hcop23, by decide, by decide, by decide,
      by decide, by decide⟩
  have hF213 : IsFunakuraNormal 2 1 3 := by
    rw [isFunakuraNormal_iff]
    refine ⟨hT213, by decide, ⟨1, by norm_num⟩, ?_⟩
    rintro ⟨k, hk⟩
    omega
  have htype54 : quarticTypeOf (tripleValue 2 1 3) = .II := by
    rw [hm54, quarticTypeOf_def]
    norm_num
  have hnotL213 : ¬ IsLargeACNormal 2 1 3 := by
    rw [isLargeACNormal_iff]
    rintro ⟨_, _, hle⟩
    norm_num at hle
  have hL312 : IsLargeACNormal 3 1 2 := by
    rw [isLargeACNormal_iff]
    exact ⟨hT312, by decide, by decide⟩
  have h8 : (8 : ℤ) ∣ tripleValue 3 1 2 := by
    rw [hm24]
    exact ⟨3, by norm_num⟩
  have hnotF312 : ¬ IsFunakuraNormal 3 1 2 :=
    fun hF ↦ not_eight_dvd_of_isFunakuraNormal hF h8
  refine ⟨hm54, hF213, htype54, hnotL213, hm24, hL312, h8, hnotF312, ?_⟩
  rw [hm54, hm24]
  norm_num

/-! ### 5. Normal-form normalization in Theorem 1.3 (`Apr_14.tex:416-422, 617-622`) -/

private lemma fourth_power_free_of_abs_lt_81 {m : ℤ} (hm0 : m ≠ 0) (hm81 : m.natAbs < 81)
    (hm16 : ¬ (16 : ℕ) ∣ m.natAbs) : ∀ d : ℤ, d ^ 4 ∣ m → IsUnit d := by
  intro d hd
  have hdN : d.natAbs ^ 4 ∣ m.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_pow] using this
  have hmpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
  have hle : d.natAbs ^ 4 ≤ m.natAbs := Nat.le_of_dvd hmpos hdN
  have hd0 : d.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hdN
    exact hmpos.ne' (zero_dvd_iff.mp hdN)
  have hd_lt3 : d.natAbs < 3 := by
    by_contra hge
    have h3 : 3 ≤ d.natAbs := by omega
    have hpow : 81 ≤ d.natAbs ^ 4 := by
      calc (81 : ℕ) = 3 ^ 4 := by norm_num
        _ ≤ d.natAbs ^ 4 := Nat.pow_le_pow_left h3 4
    omega
  rcases (by omega : d.natAbs = 1 ∨ d.natAbs = 2) with h1 | h2
  · exact Int.isUnit_iff_natAbs_eq.mpr h1
  · rw [h2] at hdN
    exact absurd hdN hm16

private lemma squarefree_neg_int {a : ℤ} (ha : Squarefree a) : Squarefree (-a) :=
  fun x hx ↦ ha x (dvd_neg.mp hx)

private lemma isTripleNorm_2_1_1 : IsTripleNorm 2 1 1 := by
  rw [isTripleNorm_iff, tripleValue_def]
  exact ⟨squarefree_int_two, squarefree_one, squarefree_one, isCoprime_one_right,
    isCoprime_one_left, isCoprime_one_left, by decide, by decide, by decide, by decide,
    by decide⟩

private lemma isTripleNorm_3_1_2 : IsTripleNorm 3 1 2 := by
  rw [isTripleNorm_iff, tripleValue_def]
  exact ⟨squarefree_int_three, squarefree_one, squarefree_int_two, isCoprime_one_right,
    isCoprime_one_left, ⟨-1, 1, by norm_num⟩, by decide, by decide, by decide, by decide,
    by decide⟩

private lemma isTripleNorm_neg3_1_2 : IsTripleNorm (-3) 1 2 := by
  rw [isTripleNorm_iff, tripleValue_def]
  exact ⟨squarefree_neg_int squarefree_int_three, squarefree_one, squarefree_int_two,
    isCoprime_one_right, isCoprime_one_left, ⟨-1, -1, by norm_num⟩, by decide, by decide, by decide,
    by decide, by decide⟩

private noncomputable def pureQuarticField_ringEquiv_of_eq {m n : ℤ} (h : m = n) :
    PureQuarticField m ≃+* PureQuarticField n := by
  subst h
  exact RingEquiv.refl _

private lemma finrank_pureQuarticField_eq {a b c m : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hm : tripleValue a b c = m) :
    Module.finrank ℚ (PureQuarticField m) = 4 := by
  subst hm
  exact finrank_pureQuarticField hb hc

private lemma shapeSpace_cast3_trans {a b : ℕ} (ha : a = 4) (hb : b = 4)
    {hab : a = b} (x : ShapeSpace (a - 1)) (y : ShapeSpace (b - 1))
    (hxy : (congrArg (fun n ↦ ShapeSpace (n - 1)) hab) ▸ x = y) :
    (congrArg ShapeSpace (by omega : a - 1 = 3)) ▸ x =
      (congrArg ShapeSpace (by omega : b - 1 = 3)) ▸ y := by
  subst ha
  subst hb
  cases hab
  exact hxy

private lemma shapeSpace_sub_cast_eq_of_eq {a b : ℕ} (ha : a = 4) (hb : b = 4)
    (x : ShapeSpace (a - 1)) (y : ShapeSpace (b - 1))
    (h3 : (congrArg ShapeSpace (by omega : a - 1 = 3)) ▸ x =
      (congrArg ShapeSpace (by omega : b - 1 = 3)) ▸ y) :
    ∀ hfin : a = b, (congrArg (fun n ↦ ShapeSpace (n - 1)) hfin) ▸ x = y := by
  intro hfin
  subst ha
  subst hb
  cases hfin
  exact h3

/-- Theorem 1.3 (`Apr_14.tex:416-422`) requires Funakura normal form `(i)–(v)` (`Odd c`):
1. Without normal form, `(2, 1, 1)` (`m₁ = 2`) and `(1, 1, 2)` (`m₂ = 8`) are fourth-power-free
   with `mᵢ ≠ 0, -4` and irreducible `X^4 - mᵢ`, satisfy `PureQuarticField 2 ≃+* PureQuarticField 8`
   and equal `NumberField.shape`, yet `2 ≠ 8` and `2 ≠ -8`.
2. Even under the Section 4 normal form `(i')–(iv')` (`Apr_14.tex:617-622`, `IsLargeACNormal`,
   omitting `Odd c`), `(3, 1, 2)` (`m₁ = 24`) and `(-3, 1, 2)` (`m₂ = -24`) satisfy
   `IsLargeACNormal`, are isomorphic to `K_{54}` (`(2, 1, 3)`) and `K_{-54}` (`(-2, 1, 3)`),
   share the same `canonicalTorusShape .II (2 / 3) 1` and hence equal `NumberField.shape`, and
   satisfy `24 = -(-24)`, yet `24 % 4 = 0 ≠ 2`. -/
theorem erratum_theorem13_unnormalized :
    (tripleValue 2 1 1 = 2 ∧ tripleValue 1 1 2 = 8 ∧
      IsTripleNorm 2 1 1 ∧ IsTripleNorm 1 1 2 ∧
      (∀ d : ℤ, d ^ 4 ∣ 2 → IsUnit d) ∧ (∀ d : ℤ, d ^ 4 ∣ 8 → IsUnit d) ∧
      (2 : ℤ) ≠ 0 ∧ (2 : ℤ) ≠ -4 ∧ (8 : ℤ) ≠ 0 ∧ (8 : ℤ) ≠ -4 ∧
      Irreducible (quarticPoly 2) ∧ Irreducible (quarticPoly 8) ∧
      Nonempty (PureQuarticField 2 ≃+* PureQuarticField 8) ∧
      (∀ [Fact (Irreducible (quarticPoly 2))] [Fact (Irreducible (quarticPoly 8))]
          [NumberField (PureQuarticField 2)] [NumberField (PureQuarticField 8)],
        Module.finrank ℚ (PureQuarticField 2) = 4 ∧
        Module.finrank ℚ (PureQuarticField 8) = 4 ∧
        ∀ hfin : Module.finrank ℚ (PureQuarticField 2) = Module.finrank ℚ (PureQuarticField 8),
          (congrArg (fun n ↦ ShapeSpace (n - 1)) hfin) ▸ NumberField.shape (PureQuarticField 2) =
            NumberField.shape (PureQuarticField 8)) ∧
      (2 : ℤ) ≠ 8 ∧ (2 : ℤ) ≠ -8) ∧
    (tripleValue 3 1 2 = 24 ∧ tripleValue (-3) 1 2 = -24 ∧
      IsLargeACNormal 3 1 2 ∧ IsLargeACNormal (-3) 1 2 ∧
      (∀ d : ℤ, d ^ 4 ∣ 24 → IsUnit d) ∧ (∀ d : ℤ, d ^ 4 ∣ (-24 : ℤ) → IsUnit d) ∧
      Irreducible (quarticPoly 24) ∧ Irreducible (quarticPoly (-24)) ∧
      Nonempty (PureQuarticField 24 ≃+* PureQuarticField 54) ∧
      Nonempty (PureQuarticField (-24) ≃+* PureQuarticField (-54)) ∧
      (∀ [Fact (Irreducible (quarticPoly 24))] [Fact (Irreducible (quarticPoly (-24)))]
          [NumberField (PureQuarticField 24)] [NumberField (PureQuarticField (-24))],
        Module.finrank ℚ (PureQuarticField 24) = 4 ∧
        Module.finrank ℚ (PureQuarticField (-24)) = 4 ∧
        (∀ hfin :
            Module.finrank ℚ (PureQuarticField 24) = Module.finrank ℚ (PureQuarticField (-24)),
          (congrArg (fun n ↦ ShapeSpace (n - 1)) hfin) ▸ NumberField.shape (PureQuarticField 24) =
            NumberField.shape (PureQuarticField (-24))) ∧
        (∃ h24 : Module.finrank ℚ (PureQuarticField 24) - 1 = 3,
          (congrArg ShapeSpace h24) ▸ NumberField.shape (PureQuarticField 24) =
            canonicalTorusShape .II (2 / 3) 1) ∧
        (∃ hN24 : Module.finrank ℚ (PureQuarticField (-24)) - 1 = 3,
          (congrArg ShapeSpace hN24) ▸ NumberField.shape (PureQuarticField (-24)) =
            canonicalTorusShape .II (2 / 3) 1)) ∧
      (24 : ℤ) = -(-24 : ℤ) ∧ (24 : ℤ) % 4 = 0 ∧ (24 : ℤ) % 4 ≠ 2) := by
  have hm2 : tripleValue 2 1 1 = 2 := by rw [tripleValue_def]; norm_num
  have hm8 : tripleValue 1 1 2 = 8 := by rw [tripleValue_def]; norm_num
  have hm24 : tripleValue 3 1 2 = 24 := by rw [tripleValue_def]; norm_num
  have hmN24 : tripleValue (-3) 1 2 = -24 := by rw [tripleValue_def]; norm_num
  have hm54 : tripleValue 2 1 3 = 54 := by rw [tripleValue_def]; norm_num
  have hmN54 : tripleValue (-2) 1 3 = -54 := by rw [tripleValue_def]; norm_num
  have hsw2 : swapTriple 2 1 1 = (1, 1, 2) := by rw [swapTriple_def]; decide
  have hsw24 : swapTriple 3 1 2 = (2, 1, 3) := by rw [swapTriple_def]; decide
  have hswN24 : swapTriple (-3) 1 2 = (-2, 1, 3) := by rw [swapTriple_def]; decide
  have hT2 : IsTripleNorm 2 1 1 := isTripleNorm_2_1_1
  have hT8 : IsTripleNorm 1 1 2 := by
    have h := isTripleNorm_swap hT2
    rwa [hsw2] at h
  have hT24 : IsTripleNorm 3 1 2 := isTripleNorm_3_1_2
  have hTN24 : IsTripleNorm (-3) 1 2 := isTripleNorm_neg3_1_2
  have hT54 : IsTripleNorm 2 1 3 := by
    have h := isTripleNorm_swap hT24
    rwa [hsw24] at h
  have hTN54 : IsTripleNorm (-2) 1 3 := by
    have h := isTripleNorm_swap hTN24
    rwa [hswN24] at h
  have hIrr2 : Irreducible (quarticPoly 2) := by
    rw [← hm2]
    exact (fact_irreducible_quarticPoly_of_isTripleNorm hT2).out
  have hIrr8 : Irreducible (quarticPoly 8) := by
    rw [← hm8]
    exact (fact_irreducible_quarticPoly_of_isTripleNorm hT8).out
  have hIrr24 : Irreducible (quarticPoly 24) := by
    rw [← hm24]
    exact (fact_irreducible_quarticPoly_of_isTripleNorm hT24).out
  have hIrrN24 : Irreducible (quarticPoly (-24)) := by
    rw [← hmN24]
    exact (fact_irreducible_quarticPoly_of_isTripleNorm hTN24).out
  let e28 : PureQuarticField 2 ≃+* PureQuarticField 8 :=
    (pureQuarticField_ringEquiv_of_eq hm2.symm).trans
      ((pureQuarticField_ringEquiv_swap hT2).trans
        (pureQuarticField_ringEquiv_of_eq (by rw [hsw2]; exact hm8)))
  let e24_tv54 : PureQuarticField 24 ≃+* PureQuarticField (tripleValue 2 1 3) :=
    (pureQuarticField_ringEquiv_of_eq hm24.symm).trans
      ((pureQuarticField_ringEquiv_swap hT24).trans
        (pureQuarticField_ringEquiv_of_eq (by rw [hsw24])))
  let eN24_tvN54 : PureQuarticField (-24) ≃+* PureQuarticField (tripleValue (-2) 1 3) :=
    (pureQuarticField_ringEquiv_of_eq hmN24.symm).trans
      ((pureQuarticField_ringEquiv_swap hTN24).trans
        (pureQuarticField_ringEquiv_of_eq (by rw [hswN24])))
  let e24_54 : PureQuarticField 24 ≃+* PureQuarticField 54 :=
    e24_tv54.trans (pureQuarticField_ringEquiv_of_eq hm54)
  let eN24_N54 : PureQuarticField (-24) ≃+* PureQuarticField (-54) :=
    eN24_tvN54.trans (pureQuarticField_ringEquiv_of_eq hmN54)
  have hshape28 :
      ∀ [Fact (Irreducible (quarticPoly 2))] [Fact (Irreducible (quarticPoly 8))]
          [NumberField (PureQuarticField 2)] [NumberField (PureQuarticField 8)],
        Module.finrank ℚ (PureQuarticField 2) = 4 ∧
        Module.finrank ℚ (PureQuarticField 8) = 4 ∧
        ∀ hfin : Module.finrank ℚ (PureQuarticField 2) = Module.finrank ℚ (PureQuarticField 8),
          (congrArg (fun n ↦ ShapeSpace (n - 1)) hfin) ▸ NumberField.shape (PureQuarticField 2) =
            NumberField.shape (PureQuarticField 8) := by
    intro _ _ _ _
    refine ⟨finrank_pureQuarticField_eq (by decide) (by decide) hm2,
      finrank_pureQuarticField_eq (by decide) (by decide) hm8, fun _hfin ↦ ?_⟩
    exact NumberField.shape_eq_of_ringEquiv e28
  have hL24 : IsLargeACNormal 3 1 2 :=
    (isLargeACNormal_iff 3 1 2).mpr ⟨hT24, by decide, by decide⟩
  have hLN24 : IsLargeACNormal (-3) 1 2 :=
    (isLargeACNormal_iff (-3) 1 2).mpr ⟨hTN24, by decide, by decide⟩
  have hF54 : IsFunakuraNormal 2 1 3 := by
    rw [isFunakuraNormal_iff]
    refine ⟨hT54, by decide, ⟨1, by norm_num⟩, ?_⟩
    rintro ⟨k, hk⟩
    omega
  have hFN54 : IsFunakuraNormal (-2) 1 3 := by
    rw [isFunakuraNormal_iff]
    refine ⟨hTN54, by decide, ⟨1, by norm_num⟩, ?_⟩
    rintro ⟨k, hk⟩
    omega
  have htype54 : quarticTypeOf (tripleValue 2 1 3) = .II := by
    rw [hm54, quarticTypeOf_def]
    norm_num
  have htypeN54 : quarticTypeOf (tripleValue (-2) 1 3) = .II := by
    rw [hmN54, quarticTypeOf_def]
    norm_num
  have hshape24 :
      ∀ [Fact (Irreducible (quarticPoly 24))] [Fact (Irreducible (quarticPoly (-24)))]
          [NumberField (PureQuarticField 24)] [NumberField (PureQuarticField (-24))],
        Module.finrank ℚ (PureQuarticField 24) = 4 ∧
        Module.finrank ℚ (PureQuarticField (-24)) = 4 ∧
        (∀ hfin :
            Module.finrank ℚ (PureQuarticField 24) = Module.finrank ℚ (PureQuarticField (-24)),
          (congrArg (fun n ↦ ShapeSpace (n - 1)) hfin) ▸ NumberField.shape (PureQuarticField 24) =
            NumberField.shape (PureQuarticField (-24))) ∧
        (∃ h24 : Module.finrank ℚ (PureQuarticField 24) - 1 = 3,
          (congrArg ShapeSpace h24) ▸ NumberField.shape (PureQuarticField 24) =
            canonicalTorusShape .II (2 / 3) 1) ∧
        (∃ hN24 : Module.finrank ℚ (PureQuarticField (-24)) - 1 = 3,
          (congrArg ShapeSpace hN24) ▸ NumberField.shape (PureQuarticField (-24)) =
            canonicalTorusShape .II (2 / 3) 1) := by
    intro _ _ _ _
    have hfin24 : Module.finrank ℚ (PureQuarticField 24) = 4 :=
      finrank_pureQuarticField_eq (by decide) (by decide) hm24
    have hfinN24 : Module.finrank ℚ (PureQuarticField (-24)) = 4 :=
      finrank_pureQuarticField_eq (by decide) (by decide) hmN24
    have : Fact (Irreducible (quarticPoly (tripleValue 2 1 3))) :=
      fact_irreducible_quarticPoly_of_isTripleNorm hT54
    have : NumberField (PureQuarticField (tripleValue 2 1 3)) :=
      numberField_pureQuarticField (tripleValue 2 1 3)
    have : Fact (Irreducible (quarticPoly (tripleValue (-2) 1 3))) :=
      fact_irreducible_quarticPoly_of_isTripleNorm hTN54
    have : NumberField (PureQuarticField (tripleValue (-2) 1 3)) :=
      numberField_pureQuarticField (tripleValue (-2) 1 3)
    have hfin54 : Module.finrank ℚ (PureQuarticField (tripleValue 2 1 3)) = 4 :=
      finrank_pureQuarticField (by decide) (by decide)
    have hfinN54 : Module.finrank ℚ (PureQuarticField (tripleValue (-2) 1 3)) = 4 :=
      finrank_pureQuarticField (by decide) (by decide)
    have hsh24_54 := shapeSpace_cast3_trans hfin24 hfin54 (hab := hfin24.trans hfin54.symm)
      (NumberField.shape (PureQuarticField 24))
      (NumberField.shape (PureQuarticField (tripleValue 2 1 3)))
      (NumberField.shape_eq_of_ringEquiv e24_tv54)
    have hshN24_N54 := shapeSpace_cast3_trans hfinN24 hfinN54 (hab := hfinN24.trans hfinN54.symm)
      (NumberField.shape (PureQuarticField (-24)))
      (NumberField.shape (PureQuarticField (tripleValue (-2) 1 3)))
      (NumberField.shape_eq_of_ringEquiv eN24_tvN54)
    have htor54 := shape_pureQuarticField_eq_canonicalTorusShape hF54
    have htorN54 := shape_pureQuarticField_eq_canonicalTorusShape hFN54
    have hparam_pos : |((2 : ℤ) : ℝ)| / ((3 : ℤ) : ℝ) = (2 / 3 : ℝ) := by norm_num
    have hparam_neg : |((-2 : ℤ) : ℝ)| / ((3 : ℤ) : ℝ) = (2 / 3 : ℝ) := by norm_num
    have hone_cast : ((1 : ℤ) : ℝ) = 1 := by norm_num
    rw [htype54, hparam_pos, hone_cast] at htor54
    rw [htypeN54, hparam_neg, hone_cast] at htorN54
    have h24_tor : (congrArg ShapeSpace (by omega :
        Module.finrank ℚ (PureQuarticField 24) - 1 = 3)) ▸
        NumberField.shape (PureQuarticField 24) = canonicalTorusShape .II (2 / 3) 1 := by
      simpa using hsh24_54.trans htor54
    have hN24_tor : (congrArg ShapeSpace (by omega :
        Module.finrank ℚ (PureQuarticField (-24)) - 1 = 3)) ▸
        NumberField.shape (PureQuarticField (-24)) = canonicalTorusShape .II (2 / 3) 1 := by
      simpa using hshN24_N54.trans htorN54
    refine ⟨hfin24, hfinN24, ?_, ⟨by omega, h24_tor⟩, ⟨by omega, hN24_tor⟩⟩
    exact shapeSpace_sub_cast_eq_of_eq hfin24 hfinN24
      (NumberField.shape (PureQuarticField 24)) (NumberField.shape (PureQuarticField (-24)))
      (h24_tor.trans hN24_tor.symm)
  refine ⟨⟨hm2, hm8, hT2, hT8,
      fourth_power_free_of_abs_lt_81 (by decide) (by decide) (by decide),
      fourth_power_free_of_abs_lt_81 (by decide) (by decide) (by decide),
      by decide, by decide, by decide, by decide,
      hIrr2, hIrr8, ⟨e28⟩, hshape28, by decide, by decide⟩,
    ⟨hm24, hmN24, hL24, hLN24,
      fourth_power_free_of_abs_lt_81 (by decide) (by decide) (by decide),
      fourth_power_free_of_abs_lt_81 (by decide) (by decide) (by decide),
      hIrr24, hIrrN24, ⟨e24_54⟩, ⟨eN24_N54⟩, hshape24, by decide, by decide, by decide⟩⟩

/-! ### 6. Step-function integral vs `ψ` and closed-rectangle inclusion-exclusion -/

/-- The arithmetic weight `α(n)` defined in Section 4 (`Apr_14.tex:1106-1109`), where the
prime product uses `(ℓ - 1) / (ℓ + 1)` rather than `ℓ / (ℓ + 2)`. -/
noncomputable def paperAlpha (n : ℕ) : ℝ :=
  @ite ℝ (Squarefree n) (Classical.propDecidable _)
    ((n : ℝ) ^ (-(2 : ℝ) / 3) * ∏ p ∈ n.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) + 1))) 0

private lemma paperAlpha_def (n : ℕ) :
    paperAlpha n =
      @ite ℝ (Squarefree n) (Classical.propDecidable _)
        ((n : ℝ) ^ (-(2 : ℝ) / 3) * ∏ p ∈ n.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) + 1))) 0 := by
  rfl

private lemma paperAlpha_one : paperAlpha 1 = 1 := by
  rw [paperAlpha_def]
  simp

private lemma paperAlpha_two : paperAlpha 2 = (2 : ℝ) ^ (-(2 : ℝ) / 3) * (1 / 3) := by
  rw [paperAlpha_def]
  simp [Nat.prime_two.squarefree, Nat.prime_two.primeFactors]
  norm_num

private lemma paperAlpha_two_pos : 0 < paperAlpha 2 := by
  rw [paperAlpha_two]
  positivity

private lemma paperAlpha_two_lt_one : paperAlpha 2 < 1 := by
  rw [paperAlpha_two]
  have hpow : (2 : ℝ) ^ (-(2 : ℝ) / 3) < 1 := by
    calc
      (2 : ℝ) ^ (-(2 : ℝ) / 3) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 1 := by norm_num
  nlinarith

private lemma integral_step_left {a : ℝ} (ha : a ≤ 2) (c₁ c₂ : ℝ) :
    ∫ x in a..(2 : ℝ), (if x < 2 then c₁ else c₂) = (2 - a) * c₁ := by
  have hne2 : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 2 := by
    simp [MeasureTheory.ae_iff]
  have hcongr :
      ∀ᵐ x : ℝ ∂MeasureTheory.volume,
        x ∈ Set.uIoc a 2 → (if x < 2 then c₁ else c₂) = c₁ := by
    filter_upwards [hne2] with x hx hmem
    rw [Set.uIoc_of_le ha] at hmem
    have hlt : x < 2 := lt_of_le_of_ne hmem.2 hx
    exact ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]

private lemma integral_step_right {b : ℝ} (hb : 2 ≤ b) (c₁ c₂ : ℝ) :
    ∫ x in (2 : ℝ)..b, (if x < 2 then c₁ else c₂) = (b - 2) * c₂ := by
  have hcongr :
      ∀ᵐ x : ℝ ∂MeasureTheory.volume,
        x ∈ Set.uIoc 2 b → (if x < 2 then c₁ else c₂) = c₂ := by
    refine Filter.Eventually.of_forall fun x hmem ↦ ?_
    rw [Set.uIoc_of_le hb] at hmem
    have hnlt : ¬ x < 2 := not_lt.mpr hmem.1.le
    exact ite_eq_right_iff.mpr fun h ↦ (hnlt h).elim
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]

private lemma integral_step_half_interval (c₁ c₂ : ℝ) :
    ∫ x in (3 / 2 : ℝ)..(5 / 2 : ℝ), (if x < 2 then c₁ else c₂) = c₁ / 2 + c₂ / 2 := by
  have hne2 : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 2 := by
    simp [MeasureTheory.ae_iff]
  have hint1 :
      IntervalIntegrable (fun x : ℝ ↦ if x < 2 then c₁ else c₂)
        MeasureTheory.volume (3 / 2) 2 := by
    refine (intervalIntegrable_const (c := c₁)).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne2] with x hx hmem
    rw [Set.uIoc_of_le (by norm_num : (3 / 2 : ℝ) ≤ 2)] at hmem
    have hlt : x < 2 := lt_of_le_of_ne hmem.2 hx
    exact (ite_eq_left_iff.mpr fun h ↦ (h hlt).elim).symm
  have hint2 :
      IntervalIntegrable (fun x : ℝ ↦ if x < 2 then c₁ else c₂)
        MeasureTheory.volume 2 (5 / 2) := by
    refine (intervalIntegrable_const (c := c₂)).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun x hmem ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 5 / 2)] at hmem
    have hnlt : ¬ x < 2 := not_lt.mpr hmem.1.le
    exact (ite_eq_right_iff.mpr fun h ↦ (hnlt h).elim).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    integral_step_left (by norm_num) c₁ c₂, integral_step_right (by norm_num) c₁ c₂]
  ring

/-- In Section 4 (`Apr_14.tex:1111, 1120`), integrating `α(⌊x_2⌋)` against Lebesgue measure
`dx_2` over `[1, R_2]` does not equal `ψ(R_2)`, and in Theorem 1.4 (`Apr_14.tex:435-437, 447`),
the half-open interval `[R_2', R_2)` disagrees with `ψ_*(R_2) - ψ_*(R_2')` over `(R_2', R_2]`.
Over `[3/2, 5/2]`, `∫ (if x < 2 then c₁ else c₂) dx = (c₁ + c₂) / 2`, which differs from the
discrete jump `c₂` whenever `c₁ ≠ c₂` (in particular for `c₁ = α(1)` and `c₂ = α(2)`). Over
`[1, 2]`, the integral is `α(1) ≠ α(1) + α(2) = ψ(2)`. -/
theorem erratum_integral_vs_sum_psi :
    (∀ c₁ c₂ : ℝ,
        ∫ x in (3 / 2 : ℝ)..(5 / 2 : ℝ), (if x < 2 then c₁ else c₂) = c₁ / 2 + c₂ / 2) ∧
      (∀ c₁ c₂ : ℝ, c₁ ≠ c₂ →
        (∫ x in (3 / 2 : ℝ)..(5 / 2 : ℝ), (if x < 2 then c₁ else c₂)) ≠ c₂) ∧
      (∫ x in (3 / 2 : ℝ)..(5 / 2 : ℝ),
        (if x < 2 then paperAlpha 1 else paperAlpha 2)) ≠ paperAlpha 2 ∧
      (∫ x in (1 : ℝ)..(2 : ℝ),
        (if x < 2 then paperAlpha 1 else paperAlpha 2)) = paperAlpha 1 ∧
      paperAlpha 1 ≠ paperAlpha 1 + paperAlpha 2 := by
  have hstep := integral_step_half_interval
  have ha1 := paperAlpha_one
  have ha2_pos := paperAlpha_two_pos
  have ha2_lt := paperAlpha_two_lt_one
  have h12 :
      ∫ x in (1 : ℝ)..(2 : ℝ), (if x < 2 then paperAlpha 1 else paperAlpha 2) = paperAlpha 1 := by
    rw [integral_step_left (by norm_num)]
    ring
  refine ⟨hstep, ?_, ?_, h12, by linarith⟩
  · intro c₁ c₂ hne
    rw [hstep]
    intro heq
    apply hne
    linarith
  · rw [hstep]
    intro heq
    linarith

/-- In `Apr_14.tex:1414-1426`, the closed rectangle `[R_1', R_1] × [R_2', R_2]` is decomposed by
inclusion-exclusion of four closed rectangles `[1, R_1] × [1, R_2]`, `[1, R_1] × [1, R_2']`,
`[1, R_1'] × [1, R_2]`, and `[1, R_1'] × [1, R_2']`. For discrete integer lattice counts (and
discrete point-mass measures in `b`), the shared boundary `b = R_2'` is subtracted out when
`R_2' ∈ ℤ`: concretely, `#{2, 3} = 2 ≠ #{1, 2, 3} - #{1, 2} = 1`, and the 2D closed square
`[2, 3]^2 ∩ ℤ^2` has cardinality `4 ≠ 9 - 6 - 6 + 4 = 1`. -/
theorem erratum_closed_rectangle_inclusion_exclusion :
    ({2, 3} : Finset ℤ).card = 2 ∧
      ({1, 2, 3} : Finset ℤ).card - ({1, 2} : Finset ℤ).card = 1 ∧
      ({2, 3} : Finset ℤ).card ≠ ({1, 2, 3} : Finset ℤ).card - ({1, 2} : Finset ℤ).card ∧
      ((Finset.Icc (2 : ℤ) 3 ×ˢ Finset.Icc (2 : ℤ) 3).card : ℤ) ≠
        ((Finset.Icc (1 : ℤ) 3 ×ˢ Finset.Icc (1 : ℤ) 3).card : ℤ) -
          (Finset.Icc (1 : ℤ) 3 ×ˢ Finset.Icc (1 : ℤ) 2).card -
          (Finset.Icc (1 : ℤ) 2 ×ˢ Finset.Icc (1 : ℤ) 3).card +
          (Finset.Icc (1 : ℤ) 2 ×ˢ Finset.Icc (1 : ℤ) 2).card := by
  decide

/-! ### 7. Gram-matrix entries and shape-matrix diagonal slot order -/

private lemma squarefree_int_seven : Squarefree (7 : ℤ) :=
  (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)).squarefree

private lemma isFunakuraNormal_neg7_3_1 :
    IsFunakuraNormal (-7) 3 1 ∧ quarticTypeOf (tripleValue (-7) 3 1) = .I := by
  have hm : tripleValue (-7) 3 1 = -63 := by rw [tripleValue_def]; norm_num
  have hsq7 : Squarefree (-7 : ℤ) := fun x hx ↦ squarefree_int_seven x (dvd_neg.mp hx)
  have hcop73 : IsCoprime (-7 : ℤ) 3 := ⟨-1, -2, by norm_num⟩
  have hF : IsFunakuraNormal (-7) 3 1 := by
    rw [isFunakuraNormal_iff, isTripleNorm_iff, hm]
    refine ⟨⟨hsq7, squarefree_int_three, squarefree_one, hcop73, isCoprime_one_right,
      isCoprime_one_left, by decide, by decide, by decide, by decide, by decide⟩,
      by decide, ⟨0, by norm_num⟩, fun _ ↦ by decide⟩
  have ht : quarticTypeOf (tripleValue (-7) 3 1) = .I := by
    rw [hm, quarticTypeOf_def]; norm_num
  exact ⟨hF, ht⟩

private lemma isFunakuraNormal_3_2_1 :
    IsFunakuraNormal 3 2 1 ∧ quarticTypeOf (tripleValue 3 2 1) = .IV := by
  have hm : tripleValue 3 2 1 = 12 := by rw [tripleValue_def]; norm_num
  have hcop32 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hF : IsFunakuraNormal 3 2 1 := by
    rw [isFunakuraNormal_iff, isTripleNorm_iff, hm]
    refine ⟨⟨squarefree_int_three, squarefree_int_two, squarefree_one, hcop32, isCoprime_one_right,
      isCoprime_one_left, by decide, by decide, by decide, by decide, by decide⟩,
      by decide, ⟨0, by norm_num⟩, fun _ ↦ by decide⟩
  have ht : quarticTypeOf (tripleValue 3 2 1) = .IV := by
    rw [hm, quarticTypeOf_def]; norm_num
  exact ⟨hF, ht⟩

private lemma isFunakuraNormal_7_2_1 :
    IsFunakuraNormal 7 2 1 ∧ quarticTypeOf (tripleValue 7 2 1) = .V := by
  have hm : tripleValue 7 2 1 = 28 := by rw [tripleValue_def]; norm_num
  have hcop72 : IsCoprime (7 : ℤ) 2 := ⟨1, -3, by norm_num⟩
  have hF : IsFunakuraNormal 7 2 1 := by
    rw [isFunakuraNormal_iff, isTripleNorm_iff, hm]
    refine ⟨⟨squarefree_int_seven, squarefree_int_two, squarefree_one, hcop72, isCoprime_one_right,
      isCoprime_one_left, by decide, by decide, by decide, by decide, by decide⟩,
      by decide, ⟨0, by norm_num⟩, fun _ ↦ by decide⟩
  have ht : quarticTypeOf (tripleValue 7 2 1) = .V := by
    rw [hm, quarticTypeOf_def]; norm_num
  exact ⟨hF, ht⟩

private lemma mul_diagonal_mul_transpose_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (i j : Fin n) :
    (M * Matrix.diagonal d * Mᵀ) i j = ∑ k : Fin n, M i k * d k * M j k := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- Explicit Minkowski Gram-matrix `(3, 3)` (`(4, 4)` 1-indexed) entry discrepancies on genuine
Funakura-normal pure quartic fields of Types I, IV, and V (`Apr_14.tex:757, 882, 939`):
* Type I witness `(-7, 3, 1)` (`m = -63 ≡ 1 (mod 8)`): true entry of
  `Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .I (-7) 3 1 i))` is
  `((-7)^2 * 3^2 + |α|^2 + 3^2 * |β|^2 + |γ|^2) / 4`, strictly disagreeing with the source
  formula `((-7) * 3^2 + 3 * |α|^2 + 3^2 * |β|^2 + |γ|^2) / 4`.
* Type IV witness `(3, 2, 1)` (`m = 12 ≡ 12 (mod 32)`): true entry is `|β|^2 + |γ|^2 ≠ |γ|^2`.
* Type V witness `(7, 2, 1)` (`m = 28 ≡ 28 (mod 32)`): true entry is
  `|α|^2 + (2^2 / 16) * |β|^2 + (1 / 4) * |γ|^2 ≠ |α|^2 + (2^2 / 64) * |β|^2 + (1 / 4) * |γ|^2`. -/
theorem erratum_gram_entries :
    IsFunakuraNormal (-7) 3 1 ∧ quarticTypeOf (tripleValue (-7) 3 1) = .I ∧
      Irreducible (quarticPoly (tripleValue (-7) 3 1)) ∧
      (∀ [Fact (Irreducible (quarticPoly (tripleValue (-7) 3 1)))],
        Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .I (-7) 3 1 i)) 3 3 ≠
          (((-7 : ℝ) * (3 : ℝ) ^ 2 + (3 : ℝ) * alphaNormSq (-7) 1 +
            (3 : ℝ) ^ 2 * betaNormSq (-7) 3 1 + gammaNormSq (-7) 3 1) / 4)) ∧
    IsFunakuraNormal 3 2 1 ∧ quarticTypeOf (tripleValue 3 2 1) = .IV ∧
      Irreducible (quarticPoly (tripleValue 3 2 1)) ∧
      (∀ [Fact (Irreducible (quarticPoly (tripleValue 3 2 1)))],
        Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .IV 3 2 1 i)) 3 3 ≠
          gammaNormSq 3 2 1) ∧
    IsFunakuraNormal 7 2 1 ∧ quarticTypeOf (tripleValue 7 2 1) = .V ∧
      Irreducible (quarticPoly (tripleValue 7 2 1)) ∧
      (∀ [Fact (Irreducible (quarticPoly (tripleValue 7 2 1)))],
        Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .V 7 2 1 i)) 3 3 ≠
          (alphaNormSq 7 1 + (2 : ℝ) ^ 2 / 64 * betaNormSq 7 2 1 +
            (1 / 4 : ℝ) * gammaNormSq 7 2 1)) := by
  have hIrrI : Irreducible (quarticPoly (tripleValue (-7) 3 1)) :=
    (fact_irreducible_quarticPoly_of_isTripleNorm
      ((isFunakuraNormal_iff _ _ _).mp isFunakuraNormal_neg7_3_1.1).1).out
  have hIrrIV : Irreducible (quarticPoly (tripleValue 3 2 1)) :=
    (fact_irreducible_quarticPoly_of_isTripleNorm
      ((isFunakuraNormal_iff _ _ _).mp isFunakuraNormal_3_2_1.1).1).out
  have hIrrV : Irreducible (quarticPoly (tripleValue 7 2 1)) :=
    (fact_irreducible_quarticPoly_of_isTripleNorm
      ((isFunakuraNormal_iff _ _ _).mp isFunakuraNormal_7_2_1.1).1).out
  have hI_ne : ∀ [Fact (Irreducible (quarticPoly (tripleValue (-7) 3 1)))],
      Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .I (-7) 3 1 i)) 3 3 ≠
        (((-7 : ℝ) * (3 : ℝ) ^ 2 + (3 : ℝ) * alphaNormSq (-7) 1 +
          (3 : ℝ) ^ 2 * betaNormSq (-7) 3 1 + gammaNormSq (-7) 3 1) / 4) := by
    intro _
    have hG := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 3 3)
      (gram_funakuraBasisVec_I (a := -7) (b := 3) (c := 1) (by decide) (by decide) (by decide))
    have hI_val :
        Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .I (-7) 3 1 i)) 3 3 =
          (((-7 : ℝ) ^ 2 * (3 : ℝ) ^ 2 + alphaNormSq (-7) 1 +
            (3 : ℝ) ^ 2 * betaNormSq (-7) 3 1 + gammaNormSq (-7) 3 1) / 4) := by
      simpa [Matrix.of_apply, mul_pow] using hG
    rw [hI_val, alphaNormSq_def]
    intro h
    norm_num at h
  have hIV_ne : ∀ [Fact (Irreducible (quarticPoly (tripleValue 3 2 1)))],
      Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .IV 3 2 1 i)) 3 3 ≠
        gammaNormSq 3 2 1 := by
    intro _
    have hG := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 3 3)
      (gram_funakuraBasisVec_IV (a := 3) (b := 2) (c := 1) (by decide) (by decide) (by decide))
    have hIV_val :
        Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .IV 3 2 1 i)) 3 3 =
          betaNormSq 3 2 1 + gammaNormSq 3 2 1 := by
      simpa [Matrix.of_apply] using hG
    rw [hIV_val]
    have hb_pos : 0 < betaNormSq 3 2 1 := by
      rw [betaNormSq_def, tripleValue_def]
      norm_num
    linarith
  have hV_ne : ∀ [Fact (Irreducible (quarticPoly (tripleValue 7 2 1)))],
      Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .V 7 2 1 i)) 3 3 ≠
        (alphaNormSq 7 1 + (2 : ℝ) ^ 2 / 64 * betaNormSq 7 2 1 +
          (1 / 4 : ℝ) * gammaNormSq 7 2 1) := by
    intro _
    have hG := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 3 3)
      (gram_funakuraBasisVec_V (a := 7) (b := 2) (c := 1) (by decide) (by decide) (by decide))
    have hV_val :
        Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .V 7 2 1 i)) 3 3 =
          alphaNormSq 7 1 + (2 : ℝ) ^ 2 / 16 * betaNormSq 7 2 1 +
            (1 / 4 : ℝ) * gammaNormSq 7 2 1 := by
      simpa [Matrix.of_apply] using hG
    rw [hV_val]
    have hb_pos : 0 < betaNormSq 7 2 1 := by
      rw [betaNormSq_def, tripleValue_def]
      norm_num
    linarith
  exact ⟨isFunakuraNormal_neg7_3_1.1, isFunakuraNormal_neg7_3_1.2, hIrrI, hI_ne,
    isFunakuraNormal_3_2_1.1, isFunakuraNormal_3_2_1.2, hIrrIV, hIV_ne,
    isFunakuraNormal_7_2_1.1, isFunakuraNormal_7_2_1.2, hIrrV, hV_ne⟩

/-- In `Apr_14.tex:402-409, 1077-1084`, the shape formula conjugates
`diag(1, √(c/|a|), 1/b, √(|a|/c))` by `C_*`. Because `C_*` is written in the basis order
`(1, α, β, γ)`, where the scaled norms of `(α, β, γ)` are `(1/b, √(c/|a|), √(|a|/c))`, entries `1`
and `2` of the diagonal are swapped relative to `C_*`; moreover, row `3` of `C_I` has nonzero
column-`0` entry `ab/4`, mixing the `j(1)` component into the `4 × 4` product. On the genuine
Type I Funakura-normal pure quartic field `K_{-63}` (`(a, b, c) = (-7, 3, 1)`), both the `4 × 4`
products and their lower-right `3 × 3` trace-zero blocks strictly disagree, and the `(0, 3)` entry
of the `4 × 4` product is `-21 / 4 ≠ 0`. -/
theorem erratum_shape_matrix_slot_order :
    let C4 : Matrix (Fin 4) (Fin 4) ℝ := (changeMatrix .I (-7) 3).map ((↑) : ℚ → ℝ)
    let C3 : Matrix (Fin 3) (Fin 3) ℝ := (changeMatrixThree .I 3).map ((↑) : ℚ → ℝ)
    let dPaper4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.diagonal ![1, Real.sqrt ((1 : ℝ) / |(-7 : ℝ)|), 1 / 3,
        Real.sqrt (|(-7 : ℝ)| / 1)]
    let dTrue4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.diagonal ![1, 1 / 3, Real.sqrt ((1 : ℝ) / |(-7 : ℝ)|),
        Real.sqrt (|(-7 : ℝ)| / 1)]
    let dPaper3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal ![Real.sqrt ((1 : ℝ) / |(-7 : ℝ)|), 1 / 3,
        Real.sqrt (|(-7 : ℝ)| / 1)]
    let dTrue3 : Matrix (Fin 3) (Fin 3) ℝ := torusDiagMatrix (-7) 3 1
    IsFunakuraNormal (-7) 3 1 ∧ quarticTypeOf (tripleValue (-7) 3 1) = .I ∧
      (C4 * dPaper4 * C4ᵀ) 2 2 = 1 / 3 ∧
      (C4 * dTrue4 * C4ᵀ) 2 2 = Real.sqrt (1 / 7) ∧
      C4 * dPaper4 * C4ᵀ ≠ C4 * dTrue4 * C4ᵀ ∧
      (C4 * dTrue4 * C4ᵀ) 0 3 = -21 / 4 ∧
      (C3 * dPaper3 * C3ᵀ) 0 0 = (1 / 4) * Real.sqrt (1 / 7) ∧
      (C3 * dTrue3 * C3ᵀ) 0 0 = 1 / 12 ∧
      C3 * dPaper3 * C3ᵀ ≠ C3 * dTrue3 * C3ᵀ := by
  intro C4 C3 dPaper4 dTrue4 dPaper3 dTrue3
  have hsqrt_ne : Real.sqrt (1 / 7 : ℝ) ≠ 1 / 3 := by
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hp22 : (C4 * dPaper4 * C4ᵀ) 2 2 = 1 / 3 := by
    change ((changeMatrix .I (-7) 3).map ((↑) : ℚ → ℝ) *
      Matrix.diagonal ![1, Real.sqrt ((1 : ℝ) / |(-7 : ℝ)|), 1 / 3,
        Real.sqrt (|(-7 : ℝ)| / 1)] *
      ((changeMatrix .I (-7) 3).map ((↑) : ℚ → ℝ))ᵀ) 2 2 = 1 / 3
    rw [mul_diagonal_mul_transpose_apply]
    simp [changeMatrix_I, Fin.sum_univ_four]
  have ht22 : (C4 * dTrue4 * C4ᵀ) 2 2 = Real.sqrt (1 / 7) := by
    change ((changeMatrix .I (-7) 3).map ((↑) : ℚ → ℝ) *
      Matrix.diagonal ![1, 1 / 3, Real.sqrt ((1 : ℝ) / |(-7 : ℝ)|),
        Real.sqrt (|(-7 : ℝ)| / 1)] *
      ((changeMatrix .I (-7) 3).map ((↑) : ℚ → ℝ))ᵀ) 2 2 = Real.sqrt (1 / 7)
    rw [mul_diagonal_mul_transpose_apply]
    simp [changeMatrix_I, Fin.sum_univ_four]
  have hne4 : C4 * dPaper4 * C4ᵀ ≠ C4 * dTrue4 * C4ᵀ := by
    intro h
    have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 2 2) h
    rw [hp22, ht22] at h22
    exact hsqrt_ne h22.symm
  have h03 : (C4 * dTrue4 * C4ᵀ) 0 3 = -21 / 4 := by
    change ((changeMatrix .I (-7) 3).map ((↑) : ℚ → ℝ) *
      Matrix.diagonal ![1, 1 / 3, Real.sqrt ((1 : ℝ) / |(-7 : ℝ)|),
        Real.sqrt (|(-7 : ℝ)| / 1)] *
      ((changeMatrix .I (-7) 3).map ((↑) : ℚ → ℝ))ᵀ) 0 3 = -21 / 4
    rw [mul_diagonal_mul_transpose_apply]
    simp [changeMatrix_I, Fin.sum_univ_four]
    norm_num
  have hp00 : (C3 * dPaper3 * C3ᵀ) 0 0 = (1 / 4) * Real.sqrt (1 / 7) := by
    change ((changeMatrixThree .I 3).map ((↑) : ℚ → ℝ) *
      Matrix.diagonal ![Real.sqrt ((1 : ℝ) / |(-7 : ℝ)|), 1 / 3,
        Real.sqrt (|(-7 : ℝ)| / 1)] *
      ((changeMatrixThree .I 3).map ((↑) : ℚ → ℝ))ᵀ) 0 0 = (1 / 4) * Real.sqrt (1 / 7)
    rw [mul_diagonal_mul_transpose_apply]
    simp [changeMatrixThree_apply, changeMatrix_I, Fin.sum_univ_three]
    ring
  have ht00 : (C3 * dTrue3 * C3ᵀ) 0 0 = 1 / 12 := by
    change ((changeMatrixThree .I 3).map ((↑) : ℚ → ℝ) *
      torusDiagMatrix (-7) 3 1 *
      ((changeMatrixThree .I 3).map ((↑) : ℚ → ℝ))ᵀ) 0 0 = 1 / 12
    rw [torusDiagMatrix_def, mul_diagonal_mul_transpose_apply]
    simp [changeMatrixThree_apply, changeMatrix_I, Fin.sum_univ_three]
    norm_num
  have hne3 : C3 * dPaper3 * C3ᵀ ≠ C3 * dTrue3 * C3ᵀ := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    rw [hp00, ht00] at h00
    apply hsqrt_ne
    linarith
  exact ⟨isFunakuraNormal_neg7_3_1.1, isFunakuraNormal_neg7_3_1.2,
    hp22, ht22, hne4, h03, hp00, ht00, hne3⟩

/-! ### 8. Proof-step error exponent in Proposition 4.4 (`Apr_14.tex:1210`) -/

/-- In the proof of Proposition 4.4 (`Apr_14.tex:1210`), the sum of per-`b` Lipschitz error terms
`∑_{b=1}^{⌊R₂⌋} b^{-1/3}` is bounded as `O(√R₂)`. In fact, this sum grows like `Θ(R₂^{2/3})`
and exceeds `C * √R₂` for every constant `C : ℝ` at sufficiently large `R₂ ≥ 1`. -/
theorem erratum_prop44_error_exponent (C : ℝ) :
    ∃ R₂ : ℝ, 1 ≤ R₂ ∧
      C * Real.sqrt R₂ < ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (b : ℝ) ^ (-(1 : ℝ) / 3) := by
  let k : ℕ := max 1 (Nat.ceil (max C 0) + 1)
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hC_lt_k : C < (k : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max C 0) + 1 : ℕ) ≤ k := le_max_right _ _
    have h3' : ((Nat.ceil (max C 0) : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast h3
    linarith
  let n : ℕ := k ^ 6
  have hn_pos : 1 ≤ n := one_le_pow₀ hk_pos
  refine ⟨(n : ℝ), by exact_mod_cast hn_pos, ?_⟩
  have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [hfl]
  have hterm : ∀ b ∈ Finset.Icc 1 n, (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ (b : ℝ) ^ (-(1 : ℝ) / 3) := by
    intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbn⟩
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hb1
    have hle : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
    exact Real.rpow_le_rpow_of_nonpos hbpos hle (by norm_num)
  have hsum_ge : (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
      ∑ b ∈ Finset.Icc 1 n, (b : ℝ) ^ (-(1 : ℝ) / 3) := by
    calc (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3)
        = ∑ _b ∈ Finset.Icc 1 n, (n : ℝ) ^ (-(1 : ℝ) / 3) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : n + 1 - 1 = n := by omega
            rw [this]
      _ ≤ ∑ b ∈ Finset.Icc 1 n, (b : ℝ) ^ (-(1 : ℝ) / 3) := Finset.sum_le_sum hterm
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hn_cast : (n : ℝ) = (k : ℝ) ^ (6 : ℕ) := by push_cast [n]; rfl
  have hsqrt_n : Real.sqrt (n : ℝ) = (k : ℝ) ^ (3 : ℕ) := by
    rw [hn_cast, show (k : ℝ) ^ (6 : ℕ) = ((k : ℝ) ^ (3 : ℕ)) ^ (2 : ℕ) by ring,
      Real.sqrt_sq (by positivity)]
  have hrpow_n : (n : ℝ) ^ (-(1 : ℝ) / 3) = ((k : ℝ) ^ (2 : ℕ))⁻¹ := by
    rw [hn_cast, ← Real.rpow_natCast, ← Real.rpow_mul hkR.le]
    have hexp : ((6 : ℕ) : ℝ) * (-(1 : ℝ) / 3) = -((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hkR.le, Real.rpow_natCast]
  have hprod : (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) = (k : ℝ) * Real.sqrt (n : ℝ) := by
    rw [hsqrt_n, hrpow_n, hn_cast]
    have hk2 : (k : ℝ) ^ (2 : ℕ) ≠ 0 := by positivity
    field_simp [hk2]
  have hlt : C * Real.sqrt (n : ℝ) < (k : ℝ) * Real.sqrt (n : ℝ) := by
    apply mul_lt_mul_of_pos_right hC_lt_k
    rw [hsqrt_n]
    positivity
  linarith

end Papers.arxiv_2506_23766
