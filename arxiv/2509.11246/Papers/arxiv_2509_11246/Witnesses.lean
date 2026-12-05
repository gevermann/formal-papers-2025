module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, "Log-Concavity and Log-Convexity of Restricted Infinite Products",
   arXiv:2509.11246, https://arxiv.org/abs/2509.11246v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11246.Basic
public import Papers.arxiv_2509_11246.Lemmata
public import Papers.arxiv_2509_11246.Subleading
public import Papers.arxiv_2509_11246.Quotient
public import Papers.arxiv_2509_11246.Classification
public import Papers.arxiv_2509_11246.Examples
public import Papers.arxiv_2509_11246.SubleadingExamples
public import Papers.arxiv_2509_11246.ExampleThree

import Mathlib.Tactic.IntervalCases

/-!
# Formalization Notes Disproofs and Joint Intended-Domain Non-Vacuity Witnesses

Formal disproofs of the compiled-source discrepancies on genuine mathematical carriers
satisfying every
standing assumption of `arXiv:2509.11246v1`, together with concrete joint intended-domain
non-vacuity witnesses for every theorem family, classification regime, generalized $k$-regular
application, $A_E^\star$ threshold theorem, and worked example, under standard Lean axioms.

## Main declarations

- **Errata disproofs**: `quotientQ_primePowerExceptions_three_four`,
  `quotientQ_primePowerExceptions_two_three`, `exampleOneWeightRaw_one_two_ne_one`,
  `exampleTwoWeightRaw_one_three_and_four_ne_one`,
  `exampleThreePartTwo_paper_formula_not_isEquivalent`,
  `exampleThreePartTwo_divisorSum_seven_ne_three`,
  `exampleThreePartTwo_subleading_coeff_witness_six`,
  `exampleThreePartThree_subleading_coeff_witness_six`,
  `exampleThreePartThree_subleading_coeff_witness_seven`.
- **Joint intended-domain witnesses**: concrete non-vacuity theorems instantiating
  `thm_one_two_three`, `thm_one_two_three_four_mem`, `thm_one_two_three_mem` ($5 \notin E$ and
  $5 \in E$), `thm_one_three` ($5 \notin E$ and $5 \in E$), `thm_one_three_five`, `thm_one_r_succ`
  ($r = 5$, $n = 142, 144, 145$), `abstract_three_four_notMem_two_mem` ($E = \{2\}$, $n = 26$),
  `eventually_logConvex_of_one_two_three_four_notMem`,
  `eventually_logConcave_of_one_two_three_four_notMem`, the generalized $k$-regular partition
  specializations (`primePowerExceptions 2..5`), and Examples 1--3.

## Source correspondence (`GHN14092025.tex`)

- Errata 1--4: Section 4.2 (lines 954--966), Section 4.4 (lines 1005--1019), Section 2.1
  Examples 1--2 (lines 340--432), and Section 2.3 Example 3 (2)--(3) (lines 555--669).
- Joint non-vacuity witnesses: Abstract, Section 1, Section 2, Section 5, and Examples 1--3.
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Papers.arxiv_2509_11246

/-! ### 1. Arithmetic membership and asymptotic-disproof helpers -/

private lemma notMem_primePowerExceptions_two_of_odd {m : ℕ} (hm : m % 2 = 1) :
    m ∉ primePowerExceptions 2 := by
  rintro ⟨j, hj, rfl⟩
  have hdvd : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
  omega

private lemma lt_notMem_primePowerExceptions {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) :
    m ∉ primePowerExceptions k := by
  rintro ⟨j, hj, rfl⟩
  have hge : k ≤ k ^ j := le_self_pow₀ (by omega) (by omega)
  omega

private lemma notMem_primePowerExceptions_three_five : 5 ∉ primePowerExceptions 3 := by
  rintro ⟨j, hj, h5⟩
  rcases Nat.eq_or_lt_of_le hj with rfl | hj2
  · omega
  · have hge : 9 ≤ 3 ^ j := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hj2
    omega

private lemma tendsto_div_const_mul_of_isEquivalent {u v : ℕ → ℝ} (hu : u ~[atTop] v)
    (hv : ∀ᶠ ℓ in atTop, v ℓ ≠ 0) {c : ℝ} (hc0 : c ≠ 0) :
    Tendsto (fun ℓ ↦ u ℓ / (c * v ℓ)) atTop (𝓝 (1 / c)) ∧
      (c ≠ 1 → ¬ u ~[atTop] (fun ℓ ↦ c * v ℓ)) := by
  have h1 : Tendsto (fun ℓ ↦ u ℓ / v ℓ) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hv).mp hu
  have hdiv : Tendsto (fun ℓ ↦ u ℓ / (c * v ℓ)) atTop (𝓝 (1 / c)) :=
    (h1.div_const c).congr fun ℓ ↦ by rw [div_div, mul_comm (v ℓ) c]
  refine ⟨hdiv, fun hc1 heq ↦ ?_⟩
  have hcv : ∀ᶠ ℓ in atTop, c * v ℓ ≠ 0 := hv.mono fun _ h ↦ mul_ne_zero hc0 h
  have h2 : Tendsto (fun ℓ ↦ u ℓ / (c * v ℓ)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hcv).mp heq
  have hlim := tendsto_nhds_unique hdiv h2
  rw [div_eq_one_iff_eq hc0] at hlim
  exact hc1 hlim.symm

private lemma subleading_coeff_ratio_disprove {u S S_paper : ℕ → ℝ}
    (heq : u ~[atTop] S) (hS_ne : ∀ᶠ ℓ in atTop, S ℓ ≠ 0)
    (hrel : ∀ ℓ, S_paper ℓ = (4 / 7 : ℝ) * S ℓ) :
    Tendsto (fun ℓ ↦ u ℓ / S_paper ℓ) atTop (𝓝 (7 / 4)) ∧ ¬ u ~[atTop] S_paper := by
  obtain ⟨ht, hnot⟩ :=
    tendsto_div_const_mul_of_isEquivalent heq hS_ne (c := (4 / 7 : ℝ)) (by norm_num)
  simp_rw [← hrel] at ht hnot
  exact ⟨by simpa only [one_div, inv_div] using ht, hnot (by norm_num)⟩

private lemma restrictedDivisorSum_ex3PartTwo_three (ℓ : ℕ) :
    (restrictedDivisorSum ({2, 4, 5, 6, 8, 9} : Set ℕ) powerWeightFamily ℓ 3 : ℝ) =
      1 + 3 * (3 ^ (ℓ - 1) : ℝ) := by
  classical
  have hnot1 : (1 : ℕ) ∉ ({2, 4, 5, 6, 8, 9} : Set ℕ) := by simp
  have hnot3 : (3 : ℕ) ∉ ({2, 4, 5, 6, 8, 9} : Set ℕ) := by simp
  have hdiv : restrictedDivisorSum ({2, 4, 5, 6, 8, 9} : Set ℕ) powerWeightFamily ℓ 3 =
      1 + 3 * powerWeightFamily ℓ 3 := by
    rw [restrictedDivisorSum_def, show Nat.divisors 3 = {1, 3} by decide,
      Finset.filter_insert, ite_eq_left hnot1, Finset.filter_singleton, ite_eq_left hnot3,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      powerWeightFamily_apply, Nat.one_pow, one_mul]
  rw [hdiv, powerWeightFamily_apply]
  push_cast
  rfl

private lemma restrictedDivisorSum_ex3PartTwo_seven (ℓ : ℕ) :
    (restrictedDivisorSum ({2, 4, 5, 6, 8, 9} : Set ℕ) powerWeightFamily ℓ 7 : ℝ) =
      1 + 7 * (7 ^ (ℓ - 1) : ℝ) := by
  classical
  have hnot1 : (1 : ℕ) ∉ ({2, 4, 5, 6, 8, 9} : Set ℕ) := by simp
  have hnot7 : (7 : ℕ) ∉ ({2, 4, 5, 6, 8, 9} : Set ℕ) := by simp
  have hdiv : restrictedDivisorSum ({2, 4, 5, 6, 8, 9} : Set ℕ) powerWeightFamily ℓ 7 =
      1 + 7 * powerWeightFamily ℓ 7 := by
    rw [restrictedDivisorSum_def, show Nat.divisors 7 = {1, 7} by decide,
      Finset.filter_insert, ite_eq_left hnot1, Finset.filter_singleton, ite_eq_left hnot7,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      powerWeightFamily_apply, Nat.one_pow, one_mul]
  rw [hdiv, powerWeightFamily_apply]
  push_cast
  rfl

private lemma restrictedDivisorSum_ex3PartThree_three (ℓ : ℕ) :
    (restrictedDivisorSum ({2, 4, 5, 6, 7, 9, 10} : Set ℕ) powerWeightFamily ℓ 3 : ℝ) =
      1 + 3 * (3 ^ (ℓ - 1) : ℝ) := by
  classical
  have hnot1 : (1 : ℕ) ∉ ({2, 4, 5, 6, 7, 9, 10} : Set ℕ) := by simp
  have hnot3 : (3 : ℕ) ∉ ({2, 4, 5, 6, 7, 9, 10} : Set ℕ) := by simp
  have hdiv : restrictedDivisorSum ({2, 4, 5, 6, 7, 9, 10} : Set ℕ) powerWeightFamily ℓ 3 =
      1 + 3 * powerWeightFamily ℓ 3 := by
    rw [restrictedDivisorSum_def, show Nat.divisors 3 = {1, 3} by decide,
      Finset.filter_insert, ite_eq_left hnot1, Finset.filter_singleton, ite_eq_left hnot3,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      powerWeightFamily_apply, Nat.one_pow, one_mul]
  rw [hdiv, powerWeightFamily_apply]
  push_cast
  rfl

/-! ### 2. Formal disproofs for `README.md#formalization-notes` Items 1--4 -/

/-- Erratum 1 counterexample (`Section 4.2`, $n = 4$): for the generalized $3$-regular exception
set $E_3 = \{3^m : m \ge 1\}$ (satisfying $1, 2, 5 \notin E_3$ and $3 \in E_3$), $Q_{E_3}(4) = 8 / 5
\neq 32 / 25$. -/
theorem quotientQ_primePowerExceptions_three_four :
    quotientQ (primePowerExceptions 3) 4 = 8 / 5 ∧
      quotientQ (primePowerExceptions 3) 4 ≠ 32 / 25 := by
  have hq := quotientQ_four_of_one_two_five_notMem_three_mem
    (lt_notMem_primePowerExceptions le_rfl (by decide))
    (lt_notMem_primePowerExceptions (by decide) (by decide))
    notMem_primePowerExceptions_three_five ⟨1, le_rfl, by decide⟩
  exact ⟨hq, by rw [hq]; norm_num⟩

/-- Erratum 2 counterexample (`Section 4.4`, $n = 3$): for the generalized $2$-regular exception
set $E_2 = \{2^m : m \ge 1\}$ (satisfying $1, 3, 5 \notin E_2$ and $2, 4 \in E_2$), $Q_{E_2}(3) = 3
\neq 9 / 5$. -/
theorem quotientQ_primePowerExceptions_two_three :
    quotientQ (primePowerExceptions 2) 3 = 3 ∧
      quotientQ (primePowerExceptions 2) 3 ≠ 9 / 5 := by
  have hq := quotientQ_three_of_one_three_five_notMem
    (notMem_primePowerExceptions_two_of_odd (by decide))
    (notMem_primePowerExceptions_two_of_odd (by decide))
    (notMem_primePowerExceptions_two_of_odd (by decide))
    ⟨1, le_rfl, by decide⟩ ⟨2, by decide, by decide⟩
  exact ⟨hq, by rw [hq]; norm_num⟩

/-- Erratum 3 witness (`Example 1`, $\ell = 1$): the raw formula gives $f_1(2) = 2 \neq 1$. -/
theorem exampleOneWeightRaw_one_two_ne_one :
    exampleOneWeightRaw 1 2 = 2 ∧ exampleOneWeightRaw 1 2 ≠ 1 := by
  simp only [exampleOneWeightRaw_apply]; norm_num

/-- Erratum 3 witness (`Example 2`, $\ell = 1$): the raw formula gives $f_1(3) = 3 \neq 1$ and
$f_1(4) = 16 \neq 1$. -/
theorem exampleTwoWeightRaw_one_three_and_four_ne_one :
    exampleTwoWeightRaw 1 3 = 3 ∧ exampleTwoWeightRaw 1 3 ≠ 1 ∧
      exampleTwoWeightRaw 1 4 = 16 ∧ exampleTwoWeightRaw 1 4 ≠ 1 := by
  have hnot : ¬ Even (1 : ℕ) := by decide
  simp only [exampleTwoWeightRaw_apply, hnot]; norm_num

/-- Erratum 4(a) counterexample (`Example 3 (2)`, `GHN14092025.tex` line 607): for
$E = \{2, 4, 5, 6, 8, 9\}$, $f_\ell(k) = k^{\ell - 1}$, and $n = 7$, the ratio of
$\Delta_{E, \ell}(7)$ over the printed $g_{E, \ell}(7) / 3$ asymptotic formula converges to
$3 / 7 \neq 1$, so the two sequences are not asymptotically equivalent. -/
theorem exampleThreePartTwo_paper_formula_not_isEquivalent :
    let E : Set ℕ := {2, 4, 5, 6, 8, 9}
    let paperFormula : ℕ → ℝ := fun ℓ ↦
      (1 / ((((7 - 1) / 3).factorial : ℝ) * (((7 - 7) / 3).factorial : ℝ))) *
        ((restrictedDivisorSum E powerWeightFamily ℓ 7 : ℝ) / 3) *
        ((restrictedDivisorSum E powerWeightFamily ℓ 3 : ℝ) / 3) ^ ((2 * 7 - 8) / 3)
    Tendsto (fun ℓ ↦ (restrictedDiscr E powerWeightFamily ℓ 7 : ℝ) / paperFormula ℓ)
        atTop (𝓝 (3 / 7)) ∧
      ¬ (fun ℓ ↦ (restrictedDiscr E powerWeightFamily ℓ 7 : ℝ)) ~[atTop] paperFormula := by
  intro E paperFormula
  have heq := restrictedDiscr_exampleThreePartTwo_isEquivalent_mod_one (E := E)
    (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E])
    (by simp [E]) (by simp [E]) (by simp [E]) isNormalizedWeightFamily_powerWeightFamily
    (n := 7) (by decide) (by decide)
  have htrue_ne : ∀ᶠ ℓ in atTop,
      (1 / ((((7 - 1) / 3).factorial : ℝ) * (((7 - 7) / 3).factorial : ℝ))) *
        ((restrictedDivisorSum E powerWeightFamily ℓ 7 : ℝ) / 7) *
        ((restrictedDivisorSum E powerWeightFamily ℓ 3 : ℝ) / 3) ^ ((2 * 7 - 8) / 3) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with ℓ _
    rw [restrictedDivisorSum_ex3PartTwo_three ℓ, restrictedDivisorSum_ex3PartTwo_seven ℓ]
    positivity
  have hrel : ∀ ℓ, paperFormula ℓ = (7 / 3 : ℝ) *
      ((1 / ((((7 - 1) / 3).factorial : ℝ) * (((7 - 7) / 3).factorial : ℝ))) *
        ((restrictedDivisorSum E powerWeightFamily ℓ 7 : ℝ) / 7) *
        ((restrictedDivisorSum E powerWeightFamily ℓ 3 : ℝ) / 3) ^ ((2 * 7 - 8) / 3)) := by
    intro ℓ; dsimp only [paperFormula]; ring
  obtain ⟨ht, hnot⟩ :=
    tendsto_div_const_mul_of_isEquivalent heq htrue_ne (c := (7 / 3 : ℝ)) (by norm_num)
  simp_rw [← hrel] at ht hnot
  refine ⟨?_, hnot (by norm_num)⟩
  simpa only [one_div, inv_div] using ht

/-- Erratum 4(a) secondary witness (`Example 3 (2)`, `GHN14092025.tex` line 583): at $n = 7$ and
$\ell = 2$, $g_{E, 2}(7) / 3 = 50 / 3 \neq 10 / 3 = g_{E, 2}(3) / 3$. -/
theorem exampleThreePartTwo_divisorSum_seven_ne_three :
    let E : Set ℕ := {2, 4, 5, 6, 8, 9}
    (restrictedDivisorSum E powerWeightFamily 2 7 : ℝ) = 50 ∧
      (restrictedDivisorSum E powerWeightFamily 2 3 : ℝ) = 10 ∧
      (restrictedDivisorSum E powerWeightFamily 2 7 : ℝ) / 3 ≠
        (restrictedDivisorSum E powerWeightFamily 2 3 : ℝ) / 3 := by
  intro E
  have h7 := restrictedDivisorSum_ex3PartTwo_seven 2
  have h3 := restrictedDivisorSum_ex3PartTwo_three 2
  norm_num at h7 h3
  exact ⟨h7, h3, by linarith⟩

/-- Erratum 4(b) counterexample (`Example 3 (2)`, line 560): at $n = 6$ for
$E = \{2, 4, 5, 6, 8, 9\}$ and $f_\ell(k) = k^{\ell - 1}$, the ratio of
$p_{E, \ell}(6) - \frac{1}{2!} (g_{E, \ell}(3)/3)^2$ over the printed $2 / 3$ subleading term
converges to $7 / 4 \neq 1$, disproving the printed $2 / 3$ coefficient. -/
theorem exampleThreePartTwo_subleading_coeff_witness_six :
    let E : Set ℕ := {2, 4, 5, 6, 8, 9}
    Tendsto (fun ℓ ↦
        ((restrictedPartitionCount E powerWeightFamily ℓ 6 : ℝ) -
            exampleThreeLeading E powerWeightFamily ℓ 6) /
          exampleThreePartTwoPaperSubleading E powerWeightFamily ℓ 6)
        atTop (𝓝 (7 / 4)) ∧
      ¬ (fun ℓ ↦ (restrictedPartitionCount E powerWeightFamily ℓ 6 : ℝ) -
            exampleThreeLeading E powerWeightFamily ℓ 6) ~[atTop]
          (fun ℓ ↦ exampleThreePartTwoPaperSubleading E powerWeightFamily ℓ 6) := by
  intro E
  refine subleading_coeff_ratio_disprove
    (restrictedPartitionCount_subleading_exampleThreePartTwo_isEquivalent (E := E)
      (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E])
      (by simp [E]) (by simp [E]) (by simp [E]) isNormalizedWeightFamily_powerWeightFamily
      (n := 6) (by decide)) ?_ fun ℓ ↦ ?_
  · filter_upwards [eventually_ge_atTop 1] with ℓ _
    simp only [exampleThreePartTwoSubleading_def, show (6 : ℕ) % 3 = 0 by decide, ↓reduceIte]
    rw [restrictedDivisorSum_ex3PartTwo_three ℓ]
    positivity
  · simp only [exampleThreePartTwoPaperSubleading_def, exampleThreePartTwoSubleading_def,
      show (6 : ℕ) % 3 = 0 by decide, ↓reduceIte]
    norm_num; ring

/-- Erratum 4(b) counterexample (`Example 3 (3)`, line 627): at $n = 6$ for
$E = \{2, 4, 5, 6, 7, 9, 10\}$ and $f_\ell(k) = k^{\ell - 1}$, the ratio over the printed $2 / 3$
subleading term converges to $7 / 4 \neq 1$. -/
theorem exampleThreePartThree_subleading_coeff_witness_six :
    let E : Set ℕ := {2, 4, 5, 6, 7, 9, 10}
    Tendsto (fun ℓ ↦
        ((restrictedPartitionCount E powerWeightFamily ℓ 6 : ℝ) -
            exampleThreeLeading E powerWeightFamily ℓ 6) /
          exampleThreePartThreePaperSubleading E powerWeightFamily ℓ 6)
        atTop (𝓝 (7 / 4)) ∧
      ¬ (fun ℓ ↦ (restrictedPartitionCount E powerWeightFamily ℓ 6 : ℝ) -
            exampleThreeLeading E powerWeightFamily ℓ 6) ~[atTop]
          (fun ℓ ↦ exampleThreePartThreePaperSubleading E powerWeightFamily ℓ 6) := by
  intro E
  refine subleading_coeff_ratio_disprove
    (restrictedPartitionCount_subleading_exampleThreePartThree_isEquivalent (E := E)
      (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E])
      (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E])
      isNormalizedWeightFamily_powerWeightFamily (n := 6) (by decide)) ?_ fun ℓ ↦ ?_
  · filter_upwards [eventually_ge_atTop 1] with ℓ _
    simp only [exampleThreePartThreeSubleading_def, show (6 : ℕ) % 3 = 0 by decide, ↓reduceIte]
    rw [restrictedDivisorSum_ex3PartThree_three ℓ]
    positivity
  · simp only [exampleThreePartThreePaperSubleading_def, exampleThreePartThreeSubleading_def,
      show (6 : ℕ) % 3 = 0 by decide, ↓reduceIte]
    norm_num; ring

/-- Erratum 4(b) counterexample (`Example 3 (3)`, line 632): at $n = 7$ ($n \equiv 1 \pmod 3$) for
$E = \{2, 4, 5, 6, 7, 9, 10\}$ and $f_\ell(k) = k^{\ell - 1}$, the ratio over the printed $2 / 3$
subleading term converges to $7 / 4 \neq 1$. -/
theorem exampleThreePartThree_subleading_coeff_witness_seven :
    let E : Set ℕ := {2, 4, 5, 6, 7, 9, 10}
    Tendsto (fun ℓ ↦
        ((restrictedPartitionCount E powerWeightFamily ℓ 7 : ℝ) -
            exampleThreeLeading E powerWeightFamily ℓ 7) /
          exampleThreePartThreePaperSubleading E powerWeightFamily ℓ 7)
        atTop (𝓝 (7 / 4)) ∧
      ¬ (fun ℓ ↦ (restrictedPartitionCount E powerWeightFamily ℓ 7 : ℝ) -
            exampleThreeLeading E powerWeightFamily ℓ 7) ~[atTop]
          (fun ℓ ↦ exampleThreePartThreePaperSubleading E powerWeightFamily ℓ 7) := by
  intro E
  refine subleading_coeff_ratio_disprove
    (restrictedPartitionCount_subleading_exampleThreePartThree_isEquivalent (E := E)
      (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E])
      (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E])
      isNormalizedWeightFamily_powerWeightFamily (n := 7) (by decide)) ?_ fun ℓ ↦ ?_
  · filter_upwards [eventually_ge_atTop 1] with ℓ _
    simp only [exampleThreePartThreeSubleading_def, show (7 : ℕ) % 3 ≠ 0 by decide, ↓reduceIte,
      show (7 : ℕ) % 3 = 1 by decide]
    rw [restrictedDivisorSum_ex3PartThree_three ℓ]
    positivity
  · simp only [exampleThreePartThreePaperSubleading_def, exampleThreePartThreeSubleading_def,
      show (7 : ℕ) % 3 ≠ 0 by decide, ↓reduceIte, show (7 : ℕ) % 3 = 1 by decide]
    norm_num; ring

/-! ### 3. Joint intended-domain non-vacuity witnesses -/

/-- Joint witness for Theorem 2.1 (`thm_one_two_three`) on $E = \emptyset$ and $E_5$ at $n = 6, 7$
under `powerWeightFamily`. -/
theorem witness_thm_one_two_three :
    (∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount ∅ powerWeightFamily ℓ) 6) ∧
      (∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount ∅ powerWeightFamily ℓ) 7) ∧
      (∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions 5) powerWeightFamily ℓ 6) ∧
      (∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions 5) powerWeightFamily ℓ 7 < 0) :=
  ⟨(thm_one_two_three_strict isNormalizedWeightFamily_powerWeightFamily
      (by simp) (by simp) (by simp) (n := 6) (by decide) (by decide)).1 rfl,
    (thm_one_two_three_strict isNormalizedWeightFamily_powerWeightFamily
      (by simp) (by simp) (by simp) (n := 7) (by decide) (by decide)).2 (by decide),
    (primePowerExceptions_ge_five_powerWeightFamily (k := 5) (n := 6)
      (by decide) (by decide) (by decide)).1 rfl,
    (primePowerExceptions_ge_five_powerWeightFamily (k := 5) (n := 7)
      (by decide) (by decide) (by decide)).2 (by decide)⟩

/-- Joint witness for Theorem 2.2 (`thm_one_two_three_four_mem` and `four_mem_classification`) on
the generalized $4$-regular exception set $E_4$ at $n = 5, 6, 7$. -/
theorem witness_thm_one_two_three_four_mem :
    (∀ᶠ ℓ in atTop,
        IsStrictLogConcaveAt (restrictedPartitionCount (primePowerExceptions 4) powerWeightFamily ℓ)
          5) ∧
      (∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions 4) powerWeightFamily ℓ 6) ∧
      (∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions 4) powerWeightFamily ℓ 7 < 0) :=
  ⟨thm_one_two_three_four_mem_isStrictLogConcaveAt isNormalizedWeightFamily_powerWeightFamily
      (lt_notMem_primePowerExceptions le_rfl (by decide))
      (lt_notMem_primePowerExceptions (by decide) (by decide))
      (lt_notMem_primePowerExceptions (by decide) (by decide)) ⟨1, le_rfl, by decide⟩
      (n := 5) (by decide) (by decide),
    (primePowerExceptions_four_classification isNormalizedWeightFamily_powerWeightFamily
      (n := 6) (by decide)).1 (by decide),
    (primePowerExceptions_four_classification isNormalizedWeightFamily_powerWeightFamily
      (n := 7) (by decide)).2 (by decide)⟩

/-- Joint witness for Theorem 2.3 (`thm_one_two_three_mem`) in both branches ($5 \notin E$ via
$E_3$, and $5 \in E$ via $\{3, 5\}$) at $n = 6, 7$. -/
theorem witness_thm_one_two_three_mem :
    (∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions 3) powerWeightFamily ℓ 6) ∧
      (∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions 3) powerWeightFamily ℓ 7 < 0) ∧
      (∀ᶠ ℓ in atTop,
        IsStrictLogConcaveAt (restrictedPartitionCount {3, 5} powerWeightFamily ℓ) 6) ∧
      (∀ᶠ ℓ in atTop,
        IsStrictLogConvexAt (restrictedPartitionCount {3, 5} powerWeightFamily ℓ) 7) :=
  ⟨(primePowerExceptions_three_powerWeightFamily (n := 6) (by decide)).1 rfl,
    (primePowerExceptions_three_powerWeightFamily (n := 7) (by decide)).2 rfl,
    (thm_one_two_three_mem_strict isNormalizedWeightFamily_powerWeightFamily
      (by simp) (by simp) (by simp) (n := 6) (by decide)).1 rfl,
    (thm_one_two_three_mem_strict isNormalizedWeightFamily_powerWeightFamily
      (by simp) (by simp) (by simp) (n := 7) (by decide)).2 rfl⟩

/-- Joint witness for Theorems 2.4 and 2.5 (`thm_one_three` and `thm_one_three_five`) in both
branches ($5 \notin E$ via $E_2$, and $5 \in E$ via $\{2, 4, 5\}$) at $n = 6, 7, 8$. -/
theorem witness_thm_one_three_and_five :
    (∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions 2) powerWeightFamily ℓ 6) ∧
      (∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions 2) powerWeightFamily ℓ 7 < 0) ∧
      (∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions 2) powerWeightFamily ℓ 8 < 0) ∧
      (∀ᶠ ℓ in atTop,
        IsStrictLogConcaveAt (restrictedPartitionCount {2, 4, 5} powerWeightFamily ℓ) 6) ∧
      (∀ᶠ ℓ in atTop,
        IsStrictLogConvexAt (restrictedPartitionCount {2, 4, 5} powerWeightFamily ℓ) 8) :=
  ⟨(primePowerExceptions_two_powerWeightFamily (n := 6) (by decide)).1 rfl,
    (primePowerExceptions_two_powerWeightFamily (n := 7) (by decide)).2 (by decide),
    (primePowerExceptions_two_powerWeightFamily (n := 8) (by decide)).2 (by decide),
    (thm_one_three_strict isNormalizedWeightFamily_powerWeightFamily
      (by simp) (by simp) (by simp) (by simp) (n := 6) (by decide) (by decide)).1 rfl,
    (thm_one_three_strict isNormalizedWeightFamily_powerWeightFamily
      (by simp) (by simp) (by simp) (by simp) (n := 8) (by decide) (by decide)).2 (by decide)⟩

/-- Joint witness for Theorem 2.6 (`thm_one_r_succ`) at $r = 5$, $E = \{2, 3, 4\}$, and the exact
threshold $(5 \cdot 4 \cdot 14 + 4) / 2 = 142$ across all three residue behaviors ($n = 145$,
$n = 142$, $n = 144$). -/
theorem witness_thm_one_r_succ_five :
    (∀ᶠ ℓ in atTop,
        IsStrictLogConcaveAt (restrictedPartitionCount {2, 3, 4} powerWeightFamily ℓ) 145) ∧
      (∀ᶠ ℓ in atTop,
        IsStrictLogConcaveAt (restrictedPartitionCount {2, 3, 4} powerWeightFamily ℓ) 142) ∧
      (∀ᶠ ℓ in atTop,
        IsStrictLogConvexAt (restrictedPartitionCount {2, 3, 4} powerWeightFamily ℓ) 144) :=
  ⟨(thm_one_r_succ_strict isNormalizedWeightFamily_powerWeightFamily (E := {2, 3, 4}) (r := 5)
      (n := 145) (by simp) (by simp) (by simp) (by decide)
      (fun x hx2 hx5 ↦ by interval_cases x <;> simp) (by decide)).1 (by decide),
    (thm_one_r_succ_strict isNormalizedWeightFamily_powerWeightFamily (E := {2, 3, 4}) (r := 5)
      (n := 142) (by simp) (by simp) (by simp) (by decide)
      (fun x hx2 hx5 ↦ by interval_cases x <;> simp) (by decide)).1 (by decide),
    (thm_one_r_succ_strict isNormalizedWeightFamily_powerWeightFamily (E := {2, 3, 4}) (r := 5)
      (n := 144) (by simp) (by simp) (by simp) (by decide)
      (fun x hx2 hx5 ↦ by interval_cases x <;> simp) (by decide)).2 rfl⟩

/-- Joint witness for the abstract $r = 3$ specialization (`abstract_three_four_notMem_two_mem`) on
$E = \{2\}$ and $n = 26$. -/
theorem witness_abstract_three_four_notMem_two_mem :
    ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount {2} powerWeightFamily ℓ) 26 :=
  abstract_three_four_notMem_two_mem_strict isNormalizedWeightFamily_powerWeightFamily
    (by simp) (by simp) (by simp) (by simp) (n := 26) (by decide) (by decide)

/-- Joint witness for the Section 5.2.1 two-maximizer threshold theorem on $E = \emptyset$,
`powerWeightFamily`, $\delta = 3 / 2$, and $n = 17 > 2 (\delta + 2) / (\delta - 1) = 14$. -/
theorem witness_eventually_logConvex_one_two_three_four_notMem :
    ∀ᶠ ℓ in atTop,
      IsStrictLogConvexAt (restrictedPartitionCount ∅ powerWeightFamily ℓ) 17 := by
  refine eventually_isStrictLogConvexAt_of_one_two_three_four_notMem
    isNormalizedWeightFamily_powerWeightFamily (by simp) (by simp) (by simp) (by simp)
    (ℓ₀ := 1) (δ := (3 / 2 : ℝ)) (by norm_num) (fun ℓ hℓ ↦ ?_) (by decide) (by norm_num)
  have hg2 : (restrictedDivisorSum ∅ powerWeightFamily ℓ 2 : ℝ) = 1 + (2 : ℝ) ^ ℓ := by
    rw [restrictedDivisorSum_powerWeightFamily ∅ hℓ, restrictedSigma_empty,
      ArithmeticFunction.sigma_apply, Nat.prime_two.divisors, Finset.sum_pair (by decide), one_pow]
    push_cast; rfl
  have hg4 : (restrictedDivisorSum ∅ powerWeightFamily ℓ 4 : ℝ) =
      1 + (2 : ℝ) ^ ℓ + ((2 : ℝ) ^ ℓ) ^ 2 := by
    rw [restrictedDivisorSum_powerWeightFamily ∅ hℓ, restrictedSigma_empty,
      ArithmeticFunction.sigma_apply, show (4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, one_pow]
    push_cast
    rw [show (4 : ℝ) ^ ℓ = ((2 : ℝ) ^ ℓ) ^ 2 by rw [← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num]
    ring
  have hx2 : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    exact_mod_cast (le_self_pow₀ (by decide : 1 ≤ 2) (by omega) : 2 ≤ 2 ^ ℓ)
  rw [hg2, hg4]
  nlinarith [sq_nonneg ((2 : ℝ) ^ ℓ - 1)]

/-- Joint witness for the Section 5.2.2 two-maximizer threshold theorem on $E = \emptyset$,
`exampleOneWeight`, $\delta = 3 / 4$, and $n = 5$. -/
theorem witness_eventually_logConcave_one_two_three_four_notMem :
    ∀ᶠ ℓ in atTop,
      IsStrictLogConcaveAt (restrictedPartitionCount ∅ exampleOneWeight ℓ) 5 := by
  refine eventually_isStrictLogConcaveAt_of_one_two_three_four_notMem
    isNormalizedWeightFamily_exampleOneWeight (by simp) (by simp) (by simp) (by simp)
    (n := 5) (ℓ₀ := 2) (δ := (3 / 4 : ℝ)) (by decide) (by decide) (by norm_num)
    fun ℓ hℓ ↦ ?_
  have h24 := restrictedDivisorSum_empty_exampleOneWeightRaw_eval (by omega : 1 ≤ ℓ)
  rw [(exampleOneWeight_stats_eq_raw ∅ hℓ 2).1, (exampleOneWeight_stats_eq_raw ∅ hℓ 4).1,
    h24.1, h24.2.2]
  push_cast
  rw [pow_succ', show (4 : ℝ) ^ ℓ = ((2 : ℝ) ^ ℓ) ^ 2 by
    rw [← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num]
  have hx4 : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    exact_mod_cast (show 4 ≤ 2 ^ ℓ by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ)
  nlinarith

/-- Joint witnesses for Examples 1, 2, and 3 (1)--(3) and Section 5 remarks on their concrete
supports and weight families. -/
theorem witness_examples_and_remark :
    (∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount ∅ exampleOneWeight ℓ) 5) ∧
      ((∃ᶠ ℓ in atTop,
          IsStrictLogConcaveAt (restrictedPartitionCount ∅ exampleTwoWeight ℓ) 5) ∧
        (∃ᶠ ℓ in atTop,
          IsStrictLogConvexAt (restrictedPartitionCount ∅ exampleTwoWeight ℓ) 5)) ∧
      (quotientQ oneThreeCompl 4 = 1 ∧
        ∀ ℓ, 1 ≤ ℓ → restrictedDiscr oneThreeCompl powerWeightFamily ℓ 4 = 0) ∧
      (∀ᶠ ℓ in atTop,
        IsStrictLogConcaveAt
          (restrictedPartitionCount {2, 4, 5, 6, 8, 9} powerWeightFamily ℓ) 7) ∧
      (∀ᶠ ℓ in atTop,
        IsStrictLogConvexAt
          (restrictedPartitionCount {2, 4, 5, 6, 7, 9, 10} powerWeightFamily ℓ) 7) := by
  refine ⟨eventually_isStrictLogConcaveAt_empty_exampleOneWeight_mod_two (n := 5)
      (by decide) (by decide),
    frequently_isStrictLogConcaveAt_and_isStrictLogConvexAt_empty_exampleTwoWeight (n := 5)
      (by decide) (by decide),
    ?_, ?_, ?_⟩
  · have hr := exampleThreePartOne_sectionFive_remark partSupport_oneThreeCompl
      isNormalizedWeightFamily_powerWeightFamily (n := 4) (by decide) (by decide)
    exact ⟨hr.1, hr.2.2.2⟩
  · exact eventually_isStrictLogConcaveAt_exampleThreePartTwo_mod_one
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      isNormalizedWeightFamily_powerWeightFamily (n := 7) (by decide) (by decide)
  · exact eventually_isStrictLogConvexAt_exampleThreePartThree_mod_one
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) isNormalizedWeightFamily_powerWeightFamily (n := 7) (by decide) (by decide)

end Papers.arxiv_2509_11246
