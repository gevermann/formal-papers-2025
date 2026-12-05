module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhichao Chen, Zixu Li, "A cluster theory
   approach from mutation invariants to Diophantine equations", arXiv:2501.09435,
   https://arxiv.org/abs/2501.09435v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09435.MarkovIntegerPoints
public import Papers.arxiv_2501_09435.LampeIntegerPoints

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diophantine Equations with Cluster Algebraic Structures

Formalizes Section 6 (`\label{S6}`) and Introduction Propositions 1.5 and 1.6 of Chen--Li,
*A cluster theory approach from mutation invariants to Diophantine equations*
(`arXiv:2501.09435`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integrally closedness of `ℤ` in `ℚ`** (Lemma 6.1, `[AM69, Example 5.0]`):
   `int_eq_of_monic_aeval_rat`.
2. **Section 6.1 (Two-variable equations)**: Proposition 6.2 (`affine22_monic_poly_sols_iff`),
   Example 6.3 (`example63_affine22`), Remark 6.4 (`remark64_nonmonic_counterexamples`), and
   Proposition 6.5 (`affine14_monic_poly_sols_iff`).
3. **Section 6.2 (Three-variable equations)**: homogeneity of Markov cluster mutations under
   scaling by `3` (`markovMutate_homog_three`, `mutateWord_markov_smul_three`), Lemma 6.6
   (`markov_k_one_solutions_from_three_three_three`), Proposition 6.7 / Proposition 1.5
   (`markov_monic_poly_sols_iff`), Proposition 6.8 / Proposition 1.6
   (`lampe_monic_poly_sols_iff`), and the closing polynomial-composition note for rank-3
   Laurent mutation invariants (`poly_comp_markov_and_lampe_isLaurentMutationInvariant`).

## Main declarations

- `Papers.«arxiv-2501.09435».int_eq_of_monic_aeval_rat`
- `Papers.«arxiv-2501.09435».affine22_monic_poly_sols_iff`
- `Papers.«arxiv-2501.09435».example63_affine22`
- `Papers.«arxiv-2501.09435».remark64_nonmonic_counterexamples`
- `Papers.«arxiv-2501.09435».affine14_monic_poly_sols_iff`
- `Papers.«arxiv-2501.09435».markovMutate_homog_three`
- `Papers.«arxiv-2501.09435».mutateWord_markov_smul_three`
- `Papers.«arxiv-2501.09435».markov_k_one_solutions_from_three_three_three`
- `Papers.«arxiv-2501.09435».markov_monic_poly_sols_iff`
- `Papers.«arxiv-2501.09435».lampe_monic_poly_sols_iff`
- `Papers.«arxiv-2501.09435».poly_comp_markov_and_lampe_isLaurentMutationInvariant`

## Formalization notes

None (the proof of Proposition 6.8 in the source contains two minor LaTeX typos citing the
equation label for `A(1, -4)` and writing `\mcA_P` where Proposition 6.8 and Proposition 1.6
correctly state `\Cref{F124}` and `\mcA_L`; the mathematical statements and proofs are sound).
-/

public section

namespace Papers.arxiv_2501_09435

/-! ### 1. Integrally Closedness of `ℤ` in `ℚ` and Two-Variable Equations -/

section Section6_1

/-- Every rational root of a monic integer polynomial is an integer. -/
theorem int_eq_of_monic_aeval_rat {G : Polynomial ℤ} (hG : G.Monic) {r : ℚ}
    (hr : Polynomial.aeval r (G.map (algebraMap ℤ ℚ)) = 0) :
    r ∈ Set.range (Int.cast : ℤ → ℚ) := by
  have hint : IsIntegral ℤ r := ⟨G, hG, by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using hr⟩
  exact IsIntegrallyClosed.isIntegral_iff.mp hint

private lemma eval_map_intCast (F : Polynomial ℤ) (z : ℤ) :
    Polynomial.eval (z : ℚ) (F.map (algebraMap ℤ ℚ)) = ((F.eval z : ℤ) : ℚ) := by
  rw [Polynomial.eval_map]
  change F.eval₂ (algebraMap ℤ ℚ) (algebraMap ℤ ℚ z) = algebraMap ℤ ℚ (F.eval z)
  exact Polynomial.eval₂_at_apply (algebraMap ℤ ℚ) z

private lemma exists_pos_nat_of_monic_eval_eq {F : Polynomial ℤ} (hFm : F.Monic)
    (hFdeg : 0 < F.natDegree) {t : ℤ} {r : ℚ} (hr_pos : 0 < r)
    (heq : Polynomial.eval r (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ)) :
    ∃ k : ℕ, 0 < k ∧ (k : ℚ) = r ∧ F.eval t = F.eval (k : ℤ) := by
  let G : Polynomial ℤ := F - Polynomial.C (F.eval t)
  have hdeg : (Polynomial.C (F.eval t)).degree < F.degree :=
    lt_of_le_of_lt Polynomial.degree_C_le (Polynomial.natDegree_pos_iff_degree_pos.mp hFdeg)
  have hGm : G.Monic := hFm.sub_of_left hdeg
  have hG_root : Polynomial.aeval r (G.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.coe_aeval_eq_eval]
    simp only [G, Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_C]
    exact sub_eq_zero.mpr heq
  obtain ⟨z, hz⟩ := int_eq_of_monic_aeval_rat hGm hG_root
  have hz_pos : 0 < z := by
    have hzq : (0 : ℚ) < (z : ℚ) := hz.symm ▸ hr_pos
    exact_mod_cast hzq
  have hk_rat : ((z.toNat : ℤ) : ℚ) = r := by
    rw [← hz]; exact_mod_cast Int.toNat_of_nonneg hz_pos.le
  have hevk : ((F.eval (z.toNat : ℤ) : ℤ) : ℚ) = ((F.eval t : ℤ) : ℚ) := by
    rw [← eval_map_intCast F (z.toNat : ℤ), hk_rat]; exact heq
  exact ⟨z.toNat, by omega, by exact_mod_cast hk_rat, (Int.cast_injective hevk).symm⟩

private lemma affine22_sol_imp {F : Polynomial ℤ} (hFm : F.Monic) (hFdeg : 0 < F.natDegree)
    {t : ℤ} {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (heq : Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + 1) / ((x₁ : ℚ) * (x₂ : ℚ)))
      (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ)) :
    F.eval t = F.eval 3 ∧ x₁ ^ 2 + x₂ ^ 2 + 1 = 3 * x₁ * x₂ := by
  have hr_pos : 0 < ((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + 1) / ((x₁ : ℚ) * (x₂ : ℚ)) :=
    div_pos (by positivity) (mul_pos (Nat.cast_pos.mpr hx₁) (Nat.cast_pos.mpr hx₂))
  obtain ⟨k, _, hkr, hft⟩ := exists_pos_nat_of_monic_eval_eq hFm hFdeg hr_pos heq
  have hne : (x₁ : ℚ) * (x₂ : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hx₁.ne') (Nat.cast_ne_zero.mpr hx₂.ne')
  have hnat : x₁ ^ 2 + x₂ ^ 2 + 1 = k * x₁ * x₂ := by
    exact_mod_cast (by linear_combination (div_eq_iff hne).mp hkr.symm :
      (x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + 1 = (k : ℚ) * (x₁ : ℚ) * (x₂ : ℚ))
  have hk3 : k = 3 := (exists_reducedMarkov_sol_iff k).mp ⟨x₁, x₂, hx₁, hx₂, hnat⟩
  subst hk3; exact ⟨hft, hnat⟩

/-- For a non-constant monic integer polynomial `F` and `t : ℤ`, the equation
`F((x₁² + x₂² + 1) / (x₁ x₂)) = F(t)` has positive integer solutions if and only if
`F(t) = F(3)`, and every positive integer solution lies in the `A(2, -2)` cluster mutation
orbit of `(1, 1)`. -/
theorem affine22_monic_poly_sols_iff (F : Polynomial ℤ) (hFm : F.Monic)
    (hFdeg : 0 < F.natDegree) (t : ℤ) :
    ((∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧
        Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + 1) / ((x₁ : ℚ) * (x₂ : ℚ)))
          (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ)) ↔
      F.eval t = F.eval 3) ∧
    (∀ x₁ x₂ : ℕ, 0 < x₁ → 0 < x₂ →
      Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + 1) / ((x₁ : ℚ) * (x₂ : ℚ)))
        (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ) →
      IsAffine22Orbit (1, 1) (x₁, x₂)) := by
  refine ⟨⟨fun ⟨x₁, x₂, hx₁, hx₂, heq⟩ ↦ (affine22_sol_imp hFm hFdeg hx₁ hx₂ heq).1,
    fun ht ↦ ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩⟩,
    fun x₁ x₂ hx₁ hx₂ heq ↦ (affine22_solutions_from_one_one x₁ x₂ hx₁ hx₂).mp
      (affine22_sol_imp hFm hFdeg hx₁ hx₂ heq).2⟩
  have hq : (((1 : ℕ) : ℚ) ^ 2 + ((1 : ℕ) : ℚ) ^ 2 + 1) /
      (((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ)) = ((3 : ℤ) : ℚ) := by norm_num
  rw [hq, eval_map_intCast F 3, ht]

/-- Concrete non-constant monic instance for `F(X) = (X - 3)(X - 4)` and `t = 4`:
`F(4) = F(3)`, positive integer solutions exist, and all positive integer solutions lie in the
`A(2, -2)` cluster mutation orbit of `(1, 1)`. -/
theorem example63_affine22 :
    let F : Polynomial ℤ := (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 4)
    F.Monic ∧ 0 < F.natDegree ∧ F.eval 4 = F.eval 3 ∧
      (∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧
        Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + 1) / ((x₁ : ℚ) * (x₂ : ℚ)))
          (F.map (algebraMap ℤ ℚ)) = ((F.eval 4 : ℤ) : ℚ)) ∧
      (∀ x₁ x₂ : ℕ, 0 < x₁ → 0 < x₂ →
        Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + 1) / ((x₁ : ℚ) * (x₂ : ℚ)))
          (F.map (algebraMap ℤ ℚ)) = ((F.eval 4 : ℤ) : ℚ) →
        IsAffine22Orbit (1, 1) (x₁, x₂)) := by
  let F : Polynomial ℤ := (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 4)
  have hFm : F.Monic := (Polynomial.monic_X_sub_C 3).mul (Polynomial.monic_X_sub_C 4)
  have hFdeg : 0 < F.natDegree := by
    dsimp [F]
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C 3).ne_zero
      (Polynomial.monic_X_sub_C 4).ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    decide
  have hev : F.eval 4 = F.eval 3 := by simp [F]
  exact ⟨hFm, hFdeg, hev, (affine22_monic_poly_sols_iff F hFm hFdeg 4).1.mpr hev,
    (affine22_monic_poly_sols_iff F hFm hFdeg 4).2⟩

/-- Counterexamples demonstrating that the monicity hypothesis cannot be dropped in the
`A(2, -2)` polynomial classification:
1. `F₁(X) = 4 X² - 17 X + 18` at `t = 2` satisfies `F₁(2) ≠ F₁(3)` yet admits the positive
   integer solution `(2, 2)` outside `IsAffine22Orbit (1, 1)`.
2. `F₂(X) = 3 X² - 20 X + 36` at `t = 3` admits positive integer solutions `(1, 3)` and
   `(10, 3)` outside `IsAffine22Orbit (1, 1)`. -/
theorem remark64_nonmonic_counterexamples :
    let F₁ : Polynomial ℤ :=
      Polynomial.C 4 * Polynomial.X ^ 2 - Polynomial.C 17 * Polynomial.X + Polynomial.C 18
    let F₂ : Polynomial ℤ :=
      Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.C 20 * Polynomial.X + Polynomial.C 36
    (¬ F₁.Monic ∧ F₁.eval 2 ≠ F₁.eval 3 ∧
      Polynomial.eval (((2 : ℚ) ^ 2 + (2 : ℚ) ^ 2 + 1) / ((2 : ℚ) * (2 : ℚ)))
        (F₁.map (algebraMap ℤ ℚ)) = ((F₁.eval 2 : ℤ) : ℚ) ∧
      ¬ IsAffine22Orbit (1, 1) (2, 2)) ∧
    (¬ F₂.Monic ∧
      Polynomial.eval (((1 : ℚ) ^ 2 + (3 : ℚ) ^ 2 + 1) / ((1 : ℚ) * (3 : ℚ)))
        (F₂.map (algebraMap ℤ ℚ)) = ((F₂.eval 3 : ℤ) : ℚ) ∧
      Polynomial.eval (((10 : ℚ) ^ 2 + (3 : ℚ) ^ 2 + 1) / ((10 : ℚ) * (3 : ℚ)))
        (F₂.map (algebraMap ℤ ℚ)) = ((F₂.eval 3 : ℤ) : ℚ) ∧
      ¬ IsAffine22Orbit (1, 1) (1, 3) ∧ ¬ IsAffine22Orbit (1, 1) (10, 3)) := by
  let F₁ : Polynomial ℤ :=
    Polynomial.C 4 * Polynomial.X ^ 2 - Polynomial.C 17 * Polynomial.X + Polynomial.C 18
  let F₂ : Polynomial ℤ :=
    Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.C 20 * Polynomial.X + Polynomial.C 36
  have hsol1 : Polynomial.eval (((2 : ℚ) ^ 2 + (2 : ℚ) ^ 2 + 1) / ((2 : ℚ) * (2 : ℚ)))
      (F₁.map (algebraMap ℤ ℚ)) = ((F₁.eval 2 : ℤ) : ℚ) := by simp [F₁]; norm_num
  have hsol2a : Polynomial.eval (((1 : ℚ) ^ 2 + (3 : ℚ) ^ 2 + 1) / ((1 : ℚ) * (3 : ℚ)))
      (F₂.map (algebraMap ℤ ℚ)) = ((F₂.eval 3 : ℤ) : ℚ) := by simp [F₂]; norm_num
  have hsol2b : Polynomial.eval (((10 : ℚ) ^ 2 + (3 : ℚ) ^ 2 + 1) / ((10 : ℚ) * (3 : ℚ)))
      (F₂.map (algebraMap ℤ ℚ)) = ((F₂.eval 3 : ℤ) : ℚ) := by simp [F₂]; norm_num
  have hnm1 : ¬ F₁.Monic := fun hm ↦ by
    have hc2 : F₁.coeff 2 ≠ 0 := by simp [F₁, Polynomial.coeff_X]
    have hdeg : 0 < F₁.natDegree :=
      lt_of_lt_of_le (by decide) (Polynomial.le_natDegree_of_ne_zero hc2)
    obtain ⟨k, _, hkq, _⟩ := exists_pos_nat_of_monic_eval_eq hm hdeg (by norm_num) hsol1
    have h4k : 4 * k = 9 := by exact_mod_cast (by linarith : (4 : ℚ) * (k : ℚ) = 9)
    omega
  have hnm2 : ¬ F₂.Monic := fun hm ↦ by
    have hc2 : F₂.coeff 2 ≠ 0 := by simp [F₂, Polynomial.coeff_X]
    have hdeg : 0 < F₂.natDegree :=
      lt_of_lt_of_le (by decide) (Polynomial.le_natDegree_of_ne_zero hc2)
    obtain ⟨k, _, hkq, _⟩ := exists_pos_nat_of_monic_eval_eq hm hdeg (by norm_num) hsol2a
    have h3k : 3 * k = 11 := by exact_mod_cast (by linarith : (3 : ℚ) * (k : ℚ) = 11)
    omega
  have hne1 : F₁.eval 2 ≠ F₁.eval 3 := by simp [F₁]
  have hno22 : ¬ IsAffine22Orbit (1, 1) (2, 2) := fun h ↦ by
    have heq := (affine22_solutions_from_one_one 2 2 (by decide) (by decide)).mpr h
    revert heq; decide
  have hno13 : ¬ IsAffine22Orbit (1, 1) (1, 3) := fun h ↦ by
    have heq := (affine22_solutions_from_one_one 1 3 (by decide) (by decide)).mpr h
    revert heq; decide
  have hno103 : ¬ IsAffine22Orbit (1, 1) (10, 3) := fun h ↦ by
    have heq := (affine22_solutions_from_one_one 10 3 (by decide) (by decide)).mpr h
    revert heq; decide
  exact ⟨⟨hnm1, hne1, hsol1, hno22⟩, ⟨hnm2, hsol2a, hsol2b, hno13, hno103⟩⟩

private lemma affine14_sol_imp {F : Polynomial ℤ} (hFm : F.Monic) (hFdeg : 0 < F.natDegree)
    {t : ℤ} {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (heq : Polynomial.eval (((x₂ : ℚ) ^ 4 + (x₁ : ℚ) ^ 2 + 2 * (x₁ : ℚ) + 1) /
      ((x₁ : ℚ) * (x₂ : ℚ) ^ 2)) (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ)) :
    F.eval t = F.eval 5 ∧ x₂ ^ 4 + x₁ ^ 2 + 2 * x₁ + 1 = 5 * x₁ * x₂ ^ 2 := by
  have hr_pos : 0 < ((x₂ : ℚ) ^ 4 + (x₁ : ℚ) ^ 2 + 2 * (x₁ : ℚ) + 1) /
      ((x₁ : ℚ) * (x₂ : ℚ) ^ 2) :=
    div_pos (by positivity) (mul_pos (Nat.cast_pos.mpr hx₁) (pow_pos (Nat.cast_pos.mpr hx₂) 2))
  obtain ⟨k, _, hkr, hft⟩ := exists_pos_nat_of_monic_eval_eq hFm hFdeg hr_pos heq
  have hne : (x₁ : ℚ) * (x₂ : ℚ) ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hx₁.ne') (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hx₂.ne'))
  have hnat : x₂ ^ 4 + x₁ ^ 2 + 2 * x₁ + 1 = k * x₁ * x₂ ^ 2 := by
    exact_mod_cast (by linear_combination (div_eq_iff hne).mp hkr.symm :
      (x₂ : ℚ) ^ 4 + (x₁ : ℚ) ^ 2 + 2 * (x₁ : ℚ) + 1 = (k : ℚ) * (x₁ : ℚ) * (x₂ : ℚ) ^ 2)
  have hk5 : k = 5 := (exists_reducedLampe_sol_iff k).mp ⟨x₁, x₂, hx₁, hx₂, hnat⟩
  subst hk5; exact ⟨hft, hnat⟩

/-- For a non-constant monic integer polynomial `F` and `t : ℤ`, the equation
`F((x₂⁴ + x₁² + 2 x₁ + 1) / (x₁ x₂²)) = F(t)` has positive integer solutions if and only if
`F(t) = F(5)`, and every positive integer solution lies in the `A(1, -4)` cluster mutation
orbit of `(1, 1)`. -/
theorem affine14_monic_poly_sols_iff (F : Polynomial ℤ) (hFm : F.Monic)
    (hFdeg : 0 < F.natDegree) (t : ℤ) :
    ((∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧
        Polynomial.eval (((x₂ : ℚ) ^ 4 + (x₁ : ℚ) ^ 2 + 2 * (x₁ : ℚ) + 1) /
          ((x₁ : ℚ) * (x₂ : ℚ) ^ 2)) (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ)) ↔
      F.eval t = F.eval 5) ∧
    (∀ x₁ x₂ : ℕ, 0 < x₁ → 0 < x₂ →
      Polynomial.eval (((x₂ : ℚ) ^ 4 + (x₁ : ℚ) ^ 2 + 2 * (x₁ : ℚ) + 1) /
        ((x₁ : ℚ) * (x₂ : ℚ) ^ 2)) (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ) →
      IsAffine14Orbit (1, 1) (x₁, x₂)) := by
  refine ⟨⟨fun ⟨x₁, x₂, hx₁, hx₂, heq⟩ ↦ (affine14_sol_imp hFm hFdeg hx₁ hx₂ heq).1,
    fun ht ↦ ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩⟩,
    fun x₁ x₂ hx₁ hx₂ heq ↦ (affine14_solutions_from_one_one x₁ x₂ hx₁ hx₂).mp
      (affine14_sol_imp hFm hFdeg hx₁ hx₂ heq).2⟩
  have hq : (((1 : ℕ) : ℚ) ^ 4 + ((1 : ℕ) : ℚ) ^ 2 + 2 * ((1 : ℕ) : ℚ) + 1) /
      (((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) ^ 2) = ((5 : ℤ) : ℚ) := by norm_num
  rw [hq, eval_map_intCast F 5, ht]

end Section6_1

/-! ### 2. Three-Variable Equations and Closing Invariant Remark -/

section Section6_2

/-- Homogeneity of the three rational Markov cluster mutations under scaling by `3`. -/
theorem markovMutate_homog_three (x₁ x₂ x₃ : ℚ) :
    (3 : ℚ) * TauCeti.markovMutate₀ x₁ x₂ x₃ =
        TauCeti.markovMutate₀ (3 * x₁) (3 * x₂) (3 * x₃) ∧
      (3 : ℚ) * TauCeti.markovMutate₁ x₁ x₂ x₃ =
        TauCeti.markovMutate₁ (3 * x₁) (3 * x₂) (3 * x₃) ∧
      (3 : ℚ) * TauCeti.markovMutate₂ x₁ x₂ x₃ =
        TauCeti.markovMutate₂ (3 * x₁) (3 * x₂) (3 * x₃) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.markovMutate₀_def, TauCeti.markovMutate₀_def]
    by_cases hx : x₁ = 0 <;> [simp [hx]; field_simp]
  · rw [TauCeti.markovMutate₁_def, TauCeti.markovMutate₁_def]
    by_cases hx : x₂ = 0 <;> [simp [hx]; field_simp]
  · rw [TauCeti.markovMutate₂_def, TauCeti.markovMutate₂_def]
    by_cases hx : x₃ = 0 <;> [simp [hx]; field_simp]

/-- Iterated Markov cluster mutations commute with scaling the initial rational tuple by `3`. -/
theorem mutateWord_markov_smul_three (x₀ : Fin 3 → ℚ) (w : List (Fin 3)) :
    ((⟨fun i ↦ 3 * x₀ i, TauCeti.markovExchangeMatrix⟩ :
        TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord w).x =
      fun i ↦ 3 * ((⟨x₀, TauCeti.markovExchangeMatrix⟩ :
        TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord w).x i := by
  have hmut : ∀ k : Fin 3,
      matrixMutate TauCeti.markovExchangeMatrix k = -TauCeti.markovExchangeMatrix := fun k ↦ by
    rw [matrixMutate_def]; exact TauCeti.matrixMutation_markovExchangeMatrix k
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    rw [mutateWord_concat_x_of_mutate_eq_neg hmut,
      mutateWord_concat_x_of_mutate_eq_neg hmut, ih]
    let y : Fin 3 → ℚ :=
      ((⟨x₀, TauCeti.markovExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord u).x
    change TauCeti.clusterTupleMutation (fun i ↦ 3 * y i) TauCeti.markovExchangeMatrix k =
      fun i ↦ 3 * TauCeti.clusterTupleMutation y TauCeti.markovExchangeMatrix k i
    rw [← TauCeti.ClusterSeed.mutate_x (s := ⟨fun i ↦ 3 * y i, TauCeti.markovExchangeMatrix⟩),
      ← TauCeti.ClusterSeed.mutate_x (s := ⟨y, TauCeti.markovExchangeMatrix⟩)]
    match k with
    | 0 =>
      rw [markov_mutate_zero, markov_mutate_zero]; ext i
      fin_cases i <;> simp [(markovMutate_homog_three (y 0) (y 1) (y 2)).1]
    | 1 =>
      rw [markov_mutate_one, markov_mutate_one]; ext i
      fin_cases i <;> simp [(markovMutate_homog_three (y 0) (y 1) (y 2)).2.1]
    | 2 =>
      rw [markov_mutate_two, markov_mutate_two]; ext i
      fin_cases i <;> simp [(markovMutate_homog_three (y 0) (y 1) (y 2)).2.2]

private lemma isMarkovClusterOrbit_smul_three {x₁ x₂ x₃ : ℕ}
    (h : IsMarkovClusterOrbit (1, 1, 1) (x₁, x₂, x₃)) :
    IsMarkovClusterOrbit (3, 3, 3)
      (((3 * x₁ : ℕ) : ℚ), ((3 * x₂ : ℕ) : ℚ), ((3 * x₃ : ℕ) : ℚ)) := by
  rw [isMarkovClusterOrbit_iff] at h ⊢
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  have hx₀ : (fun i : Fin 3 ↦ if i = 0 then (3 : ℚ) else if i = 1 then 3 else 3) =
      fun i ↦ 3 * (fun j : Fin 3 ↦ if j = 0 then (1 : ℚ) else if j = 1 then 1 else 1) i := by
    ext i; fin_cases i <;> norm_num
  rw [hx₀, mutateWord_markov_smul_three, hw]
  ext i; fin_cases i <;> simp [Nat.cast_mul]

/-- Characterization of positive integer solutions to `x₁² + x₂² + x₃² = x₁ x₂ x₃` as the
Markov cluster mutation orbit of `(3, 3, 3)`. -/
theorem markov_k_one_solutions_from_three_three_three (x₁ x₂ x₃ : ℕ) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (hx₃ : 0 < x₃) :
    x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = x₁ * x₂ * x₃ ↔
      IsMarkovClusterOrbit (3, 3, 3) (x₁, x₂, x₃) := by
  constructor
  · intro heq
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, hdiv⟩ :=
      (markov_k_one_iff_div_three x₁ x₂ x₃ hx₁ hx₂ hx₃).mp heq
    simp only [Nat.mul_div_right _ (by decide : 0 < 3)] at hdiv
    exact isMarkovClusterOrbit_smul_three
      ((markov_solutions_from_one_one_one a b c (by omega) (by omega) (by omega)).mp hdiv)
  · rw [isMarkovClusterOrbit_iff]
    rintro ⟨w, hw⟩
    have hinv := markov_invariant_mutateWord
      (x₀ := fun i : Fin 3 ↦ if i = 0 then (3 : ℚ) else if i = 1 then 3 else 3)
      (fun i ↦ by fin_cases i <;> norm_num) w
    dsimp only at hinv; rw [hw] at hinv
    have h10 : ¬ ((1 : Fin 3) = 0) := by decide
    have h20 : ¬ ((2 : Fin 3) = 0) := by decide
    have h21 : ¬ ((2 : Fin 3) = 1) := by decide
    simp only [h10, h20, h21, ↓reduceIte, TauCeti.markovInvariant_def] at hinv
    have h333 : ((3 : ℚ) ^ 2 + (3 : ℚ) ^ 2 + (3 : ℚ) ^ 2) / ((3 : ℚ) * 3 * 3) = 1 := by norm_num
    rw [h333] at hinv
    have hne : (x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne')) (Nat.cast_ne_zero.mpr hx₃.ne')
    exact_mod_cast (by linear_combination (div_eq_iff hne).mp hinv :
      (x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + (x₃ : ℚ) ^ 2 = (x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ))

private lemma markov_sol_imp {F : Polynomial ℤ} (hFm : F.Monic) (hFdeg : 0 < F.natDegree)
    {t : ℤ} {x₁ x₂ x₃ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃)
    (heq : Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + (x₃ : ℚ) ^ 2) /
      ((x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ))) (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ)) :
    ∃ k : ℕ, (k = 1 ∨ k = 3) ∧ F.eval t = F.eval (k : ℤ) ∧
      x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = k * x₁ * x₂ * x₃ := by
  have hr_pos : 0 < ((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + (x₃ : ℚ) ^ 2) /
      ((x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ)) :=
    div_pos (by positivity) (mul_pos (mul_pos (Nat.cast_pos.mpr hx₁)
      (Nat.cast_pos.mpr hx₂)) (Nat.cast_pos.mpr hx₃))
  obtain ⟨k, _, hkr, hft⟩ := exists_pos_nat_of_monic_eval_eq hFm hFdeg hr_pos heq
  have hne : (x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hx₁.ne')
      (Nat.cast_ne_zero.mpr hx₂.ne')) (Nat.cast_ne_zero.mpr hx₃.ne')
  have hnat : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = k * x₁ * x₂ * x₃ := by
    exact_mod_cast (by linear_combination (div_eq_iff hne).mp hkr.symm :
      (x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + (x₃ : ℚ) ^ 2 = (k : ℚ) * (x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ))
  exact ⟨k, (exists_markov_sol_iff k).mp ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hnat⟩, hft, hnat⟩

/-- For a non-constant monic integer polynomial `F` and `t : ℤ`, the equation
`F((x₁² + x₂² + x₃²) / (x₁ x₂ x₃)) = F(t)` admits positive integer solutions if and only if
`F(t) = F(1)` or `F(t) = F(3)`. When `F(1) = F(3)`, all positive integer solutions lie in the
Markov cluster mutation orbit of `(1, 1, 1)` or `(3, 3, 3)`; when `F(1) ≠ F(3)`, all positive
integer solutions lie in the orbit of `(1, 1, 1)` (if `F(t) = F(3)`) or `(3, 3, 3)` (if
`F(t) = F(1)`). -/
theorem markov_monic_poly_sols_iff (F : Polynomial ℤ) (hFm : F.Monic)
    (hFdeg : 0 < F.natDegree) (t : ℤ) :
    ((∃ x₁ x₂ x₃ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧
        Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + (x₃ : ℚ) ^ 2) /
          ((x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ))) (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ)) ↔
      F.eval t = F.eval 1 ∨ F.eval t = F.eval 3) ∧
    (F.eval 1 = F.eval 3 →
      ∀ x₁ x₂ x₃ : ℕ, 0 < x₁ → 0 < x₂ → 0 < x₃ →
        Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + (x₃ : ℚ) ^ 2) /
          ((x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ))) (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ) →
        IsMarkovClusterOrbit (1, 1, 1) (x₁, x₂, x₃) ∨
          IsMarkovClusterOrbit (3, 3, 3) (x₁, x₂, x₃)) ∧
    (F.eval 1 ≠ F.eval 3 →
      (F.eval t = F.eval 3 →
        ∀ x₁ x₂ x₃ : ℕ, 0 < x₁ → 0 < x₂ → 0 < x₃ →
          Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + (x₃ : ℚ) ^ 2) /
            ((x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ))) (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ) →
          IsMarkovClusterOrbit (1, 1, 1) (x₁, x₂, x₃)) ∧
      (F.eval t = F.eval 1 →
        ∀ x₁ x₂ x₃ : ℕ, 0 < x₁ → 0 < x₂ → 0 < x₃ →
          Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + (x₃ : ℚ) ^ 2) /
            ((x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ))) (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ) →
          IsMarkovClusterOrbit (3, 3, 3) (x₁, x₂, x₃))) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, heq⟩
    obtain ⟨k, rfl | rfl, hft, _⟩ := markov_sol_imp hFm hFdeg hx₁ hx₂ hx₃ heq
    · exact Or.inl hft
    · exact Or.inr hft
  · rintro (ht1 | ht3)
    · refine ⟨3, 3, 3, by decide, by decide, by decide, ?_⟩
      have hq : (((3 : ℕ) : ℚ) ^ 2 + ((3 : ℕ) : ℚ) ^ 2 + ((3 : ℕ) : ℚ) ^ 2) /
          (((3 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) * ((3 : ℕ) : ℚ)) = ((1 : ℤ) : ℚ) := by norm_num
      rw [hq, eval_map_intCast F 1, ht1]
    · refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩
      have hq : (((1 : ℕ) : ℚ) ^ 2 + ((1 : ℕ) : ℚ) ^ 2 + ((1 : ℕ) : ℚ) ^ 2) /
          (((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ)) = ((3 : ℤ) : ℚ) := by norm_num
      rw [hq, eval_map_intCast F 3, ht3]
  · intro _ x₁ x₂ x₃ hx₁ hx₂ hx₃ heq
    obtain ⟨k, rfl | rfl, _, hnat⟩ := markov_sol_imp hFm hFdeg hx₁ hx₂ hx₃ heq
    · exact Or.inr ((markov_k_one_solutions_from_three_three_three x₁ x₂ x₃ hx₁ hx₂ hx₃).mp
        (by simpa using hnat))
    · exact Or.inl ((markov_solutions_from_one_one_one x₁ x₂ x₃ hx₁ hx₂ hx₃).mp hnat)
  · intro hne
    refine ⟨fun ht3 x₁ x₂ x₃ hx₁ hx₂ hx₃ heq ↦ ?_, fun ht1 x₁ x₂ x₃ hx₁ hx₂ hx₃ heq ↦ ?_⟩
    · obtain ⟨k, rfl | rfl, hft, hnat⟩ := markov_sol_imp hFm hFdeg hx₁ hx₂ hx₃ heq
      · exfalso; exact hne (hft.symm.trans ht3)
      · exact (markov_solutions_from_one_one_one x₁ x₂ x₃ hx₁ hx₂ hx₃).mp hnat
    · obtain ⟨k, rfl | rfl, hft, hnat⟩ := markov_sol_imp hFm hFdeg hx₁ hx₂ hx₃ heq
      · exact (markov_k_one_solutions_from_three_three_three x₁ x₂ x₃ hx₁ hx₂ hx₃).mp
          (by simpa using hnat)
      · exfalso; exact hne (ht1.symm.trans hft)

private lemma lampe_sol_imp {F : Polynomial ℤ} (hFm : F.Monic) (hFdeg : 0 < F.natDegree)
    {t : ℤ} {x₁ x₂ x₃ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃)
    (heq : Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 4 + (x₃ : ℚ) ^ 4 +
      2 * (x₁ : ℚ) * (x₂ : ℚ) ^ 2 + 2 * (x₁ : ℚ) * (x₃ : ℚ) ^ 2) /
      ((x₁ : ℚ) * (x₂ : ℚ) ^ 2 * (x₃ : ℚ) ^ 2)) (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ)) :
    F.eval t = F.eval 7 ∧
      x₁ ^ 2 + x₂ ^ 4 + x₃ ^ 4 + 2 * x₁ * x₂ ^ 2 + 2 * x₁ * x₃ ^ 2 =
        7 * x₁ * x₂ ^ 2 * x₃ ^ 2 := by
  have hr_pos : 0 < ((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 4 + (x₃ : ℚ) ^ 4 +
      2 * (x₁ : ℚ) * (x₂ : ℚ) ^ 2 + 2 * (x₁ : ℚ) * (x₃ : ℚ) ^ 2) /
      ((x₁ : ℚ) * (x₂ : ℚ) ^ 2 * (x₃ : ℚ) ^ 2) :=
    div_pos (by positivity) (mul_pos (mul_pos (Nat.cast_pos.mpr hx₁)
      (pow_pos (Nat.cast_pos.mpr hx₂) 2)) (pow_pos (Nat.cast_pos.mpr hx₃) 2))
  obtain ⟨k, _, hkr, hft⟩ := exists_pos_nat_of_monic_eval_eq hFm hFdeg hr_pos heq
  have hne : (x₁ : ℚ) * (x₂ : ℚ) ^ 2 * (x₃ : ℚ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hx₁.ne')
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hx₂.ne')))
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hx₃.ne'))
  have hnat : x₁ ^ 2 + x₂ ^ 4 + x₃ ^ 4 + 2 * x₁ * x₂ ^ 2 + 2 * x₁ * x₃ ^ 2 =
      k * x₁ * x₂ ^ 2 * x₃ ^ 2 := by
    exact_mod_cast (by linear_combination (div_eq_iff hne).mp hkr.symm :
      (x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 4 + (x₃ : ℚ) ^ 4 + 2 * (x₁ : ℚ) * (x₂ : ℚ) ^ 2 +
        2 * (x₁ : ℚ) * (x₃ : ℚ) ^ 2 = (k : ℚ) * (x₁ : ℚ) * (x₂ : ℚ) ^ 2 * (x₃ : ℚ) ^ 2)
  have hk7 : k = 7 := (exists_lampe_sol_iff k).mp ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hnat⟩
  subst hk7; exact ⟨hft, hnat⟩

/-- For a non-constant monic integer polynomial `F` and `t : ℤ`, the equation
`F((x₁² + x₂⁴ + x₃⁴ + 2 x₁ x₂² + 2 x₁ x₃²) / (x₁ x₂² x₃²)) = F(t)` admits positive integer
solutions if and only if `F(t) = F(7)`, and every positive integer solution lies in the
Lampe cluster mutation orbit of `(1, 1, 1)`. -/
theorem lampe_monic_poly_sols_iff (F : Polynomial ℤ) (hFm : F.Monic)
    (hFdeg : 0 < F.natDegree) (t : ℤ) :
    ((∃ x₁ x₂ x₃ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧
        Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 4 + (x₃ : ℚ) ^ 4 +
          2 * (x₁ : ℚ) * (x₂ : ℚ) ^ 2 + 2 * (x₁ : ℚ) * (x₃ : ℚ) ^ 2) /
          ((x₁ : ℚ) * (x₂ : ℚ) ^ 2 * (x₃ : ℚ) ^ 2)) (F.map (algebraMap ℤ ℚ)) =
          ((F.eval t : ℤ) : ℚ)) ↔
      F.eval t = F.eval 7) ∧
    (∀ x₁ x₂ x₃ : ℕ, 0 < x₁ → 0 < x₂ → 0 < x₃ →
      Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 4 + (x₃ : ℚ) ^ 4 +
        2 * (x₁ : ℚ) * (x₂ : ℚ) ^ 2 + 2 * (x₁ : ℚ) * (x₃ : ℚ) ^ 2) /
        ((x₁ : ℚ) * (x₂ : ℚ) ^ 2 * (x₃ : ℚ) ^ 2)) (F.map (algebraMap ℤ ℚ)) =
        ((F.eval t : ℤ) : ℚ) →
      IsLampeClusterOrbit (1, 1, 1) (x₁, x₂, x₃)) := by
  refine ⟨⟨fun ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, heq⟩ ↦ (lampe_sol_imp hFm hFdeg hx₁ hx₂ hx₃ heq).1,
    fun ht ↦ ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩⟩,
    fun x₁ x₂ x₃ hx₁ hx₂ hx₃ heq ↦ (lampe_solutions_from_one_one_one x₁ x₂ x₃ hx₁ hx₂ hx₃).mp
      (lampe_sol_imp hFm hFdeg hx₁ hx₂ hx₃ heq).2⟩
  have hq : (((1 : ℕ) : ℚ) ^ 2 + ((1 : ℕ) : ℚ) ^ 4 + ((1 : ℕ) : ℚ) ^ 4 +
      2 * ((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) ^ 2 + 2 * ((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) ^ 2) /
      (((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) ^ 2 * ((1 : ℕ) : ℚ) ^ 2) = ((7 : ℤ) : ℚ) := by norm_num
  rw [hq, eval_map_intCast F 7, ht]

/-- Partial confirmation for the closing remark on rank-3 Laurent mutation invariants: for any
non-constant integer polynomial `F`, composing `markovRatInvariant` or `lampeRatInvariant` with
`F` produces a Laurent mutation invariant of `TauCeti.markovExchangeMatrix` or
`lampeExchangeMatrix`, respectively (the converse generation claim for all irreducible rank-3
sign-equivalent exchange matrices is left as a conjecture in the source). -/
theorem poly_comp_markov_and_lampe_isLaurentMutationInvariant
    (F : Polynomial ℤ) (hFdeg : 0 < F.natDegree) :
    IsLaurentMutationInvariant TauCeti.markovExchangeMatrix
        (Polynomial.aeval markovRatInvariant (F.map (algebraMap ℤ ℚ))) ∧
      IsLaurentMutationInvariant lampeExchangeMatrix
        (Polynomial.aeval lampeRatInvariant (F.map (algebraMap ℤ ℚ))) := by
  have hdeg : 0 < (F.map (algebraMap ℤ ℚ)).natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  exact ⟨isLaurentMutationInvariant_markov.aeval_poly hdeg,
    isLaurentMutationInvariant_lampe.aeval_poly hdeg⟩

end Section6_2

end Papers.arxiv_2501_09435
