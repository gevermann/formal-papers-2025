module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Ghasemi, Murray Marshall, "Lower
   Bound for a Polynomial on a product of hyperellipsoids using geometric programming",
   arXiv:2510.03105, https://arxiv.org/abs/2510.03105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finsupp.MonomialOrder

/-!
# Preliminaries for Geometric-Programming Polynomial Lower Bounds

Core definitions and structural identities for geometric-programming lower bounds on real
multivariate polynomials (`arXiv:2510.03105`, Sections 2–4):

* **Binomials and sums of binomial squares**: `IsBinomial` (polynomials with at most two terms) and
  `IsSumOfBinomialSquares`, cone closure under addition, nonnegative scaling, and finite sums,
  pointwise nonnegativity on `Fin n → ℝ`, and binomial-square representation of square monomials.
* **Exponent index sets**: `multiIndexNorm` (`|\alpha|`), `pureDegIndex` (`\epsilon_i`),
  `diagCoeff` (`f_{d,i}`), `omegaSet` (`\Omega(f)`), `deltaSet` (`\Delta(f)`), `deltaLtSet`
  (`\Delta(f)^{<d}`), `deltaEqSet` (`\Delta(f)^{=d}`), and `deltaPrimeSet` (`\Delta'(f)`).
* **Polynomial decompositions**: splitting `f` of total degree at most `d` into constant, pure
  degree-`d`, square-monomial, and `deltaSet` parts, and partitioning `deltaPrimeSet` into
  `deltaSet` plus negative pure degree-`d` indices.

## Main declarations

* `Papers.arxiv_2510_03105.IsBinomial`,
  `Papers.arxiv_2510_03105.IsSumOfBinomialSquares`,
  `Papers.arxiv_2510_03105.IsSumOfBinomialSquares.eval_nonneg`,
  `Papers.arxiv_2510_03105.isSumOfBinomialSquares_of_isSquare_monomial`.
* `Papers.arxiv_2510_03105.multiIndexNorm`,
  `Papers.arxiv_2510_03105.pureDegIndex`,
  `Papers.arxiv_2510_03105.diagCoeff`,
  `Papers.arxiv_2510_03105.omegaSet`,
  `Papers.arxiv_2510_03105.deltaSet`,
  `Papers.arxiv_2510_03105.deltaLtSet`,
  `Papers.arxiv_2510_03105.deltaEqSet`,
  `Papers.arxiv_2510_03105.deltaPrimeSet`.
* `Papers.arxiv_2510_03105.poly_decomp_omega`,
  `Papers.arxiv_2510_03105.deltaPrimeSet_eq_deltaSet_union_neg_diag`.

## Source correspondence

Corresponds to `new_short_version3.tex` (`arXiv:2510.03105`):
- Section 2 (lines 106–117): `multiIndexNorm`, `pureDegIndex`, `diagCoeff`, `omegaSet`,
  `deltaSet`, `deltaLtSet`, `deltaEqSet`, `IsBinomial`, `IsSumOfBinomialSquares`.
- Section 4 (lines 350–355): `deltaPrimeSet` and `deltaPrimeSet_eq_deltaSet_union_neg_diag`.
-/

@[expose] public section

namespace Papers.arxiv_2510_03105

open MvPolynomial

/-! ### Binomials and sums of binomial squares -/

section BinomialSquares

variable {n : ℕ}

/-- A multivariate polynomial `g : MvPolynomial (Fin n) ℝ` is a *binomial* (in the real algebraic
geometry sense of Reznick and Ghasemi–Marshall) if it has at most two nonzero terms. -/
def IsBinomial (g : MvPolynomial (Fin n) ℝ) : Prop :=
  g.support.card ≤ 2

/-- Definitional formula for `IsBinomial`. -/
theorem isBinomial_def (g : MvPolynomial (Fin n) ℝ) :
    IsBinomial g = (g.support.card ≤ 2) := rfl

/-- Characterization of `IsBinomial`. -/
@[simp, grind =] theorem isBinomial_iff {g : MvPolynomial (Fin n) ℝ} :
    IsBinomial g ↔ g.support.card ≤ 2 := Iff.rfl

/-- Every single-term polynomial `monomial α c` is a binomial. -/
theorem isBinomial_monomial (α : Fin n →₀ ℕ) (c : ℝ) :
    IsBinomial (monomial α c : MvPolynomial (Fin n) ℝ) := by
  classical
  rw [isBinomial_iff]
  have h1 : (monomial α c : MvPolynomial (Fin n) ℝ).support.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rw [mem_support_iff, coeff_monomial] at ha hb
    split_ifs at ha with h1 <;> split_ifs at hb with h2
    · exact h1.symm.trans h2
    · exact absurd rfl hb
    · exact absurd rfl ha
    · exact absurd rfl ha
  exact h1.trans (by decide)

/-- The zero polynomial is a binomial. -/
theorem isBinomial_zero : IsBinomial (0 : MvPolynomial (Fin n) ℝ) := by
  simp [IsBinomial]

/-- Every constant polynomial is a binomial. -/
theorem isBinomial_C (c : ℝ) : IsBinomial (C c : MvPolynomial (Fin n) ℝ) := by
  rw [← monomial_zero']
  exact isBinomial_monomial 0 c

/-- Every difference of two monomials is a binomial. -/
theorem isBinomial_sub_monomial (α β : Fin n →₀ ℕ) (a b : ℝ) :
    IsBinomial (monomial α a - monomial β b : MvPolynomial (Fin n) ℝ) := by
  classical
  rw [isBinomial_iff]
  have hsub : (monomial α a - monomial β b : MvPolynomial (Fin n) ℝ).support ⊆ {α, β} := by
    intro γ hγ
    rw [mem_support_iff, coeff_sub, coeff_monomial, coeff_monomial] at hγ
    by_cases h1 : α = γ
    · rw [h1]
      exact Finset.mem_insert_self _ _
    · by_cases h2 : β = γ
      · rw [h2]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self γ)
      · simp [h1, h2] at hγ
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Scalar multiples of binomials are binomials. -/
theorem IsBinomial.smul {g : MvPolynomial (Fin n) ℝ} (hg : IsBinomial g) (c : ℝ) :
    IsBinomial (c • g) := by
  classical
  rw [isBinomial_iff] at hg ⊢
  exact (Finset.card_le_card Finsupp.support_smul).trans hg

/-- Multiplying a binomial by a single monomial yields a binomial. -/
theorem IsBinomial.mul_monomial {g : MvPolynomial (Fin n) ℝ} (hg : IsBinomial g)
    (α : Fin n →₀ ℕ) (c : ℝ) : IsBinomial (g * monomial α c) := by
  classical
  rw [isBinomial_iff] at hg ⊢
  have hsub : (g * monomial α c).support ⊆ g.support.image (· + α) := by
    intro γ hγ
    rw [mem_support_iff] at hγ
    by_contra hnot
    have hzero : (g * monomial α c).coeff γ = 0 := by
      rw [mul_comm, coeff_monomial_mul']
      split_ifs with hle
      · have hmem : γ - α ∉ g.support := fun hm ↦
          hnot (Finset.mem_image.mpr ⟨γ - α, hm, tsub_add_cancel_of_le hle⟩)
        rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
      · rfl
    exact hγ hzero
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hg)

/-- A real multivariate polynomial `p : MvPolynomial (Fin n) ℝ` is a *sum of binomial squares* if it
can be written as a finite sum `∑ j, b j ^ 2` where each `b j` is a binomial. -/
def IsSumOfBinomialSquares (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (b : Fin k → MvPolynomial (Fin n) ℝ),
    (∀ j, IsBinomial (b j)) ∧ p = ∑ j, b j ^ 2

/-- Definitional formula for `IsSumOfBinomialSquares`. -/
theorem isSumOfBinomialSquares_def (p : MvPolynomial (Fin n) ℝ) :
    IsSumOfBinomialSquares p =
      (∃ (k : ℕ) (b : Fin k → MvPolynomial (Fin n) ℝ),
        (∀ j, IsBinomial (b j)) ∧ p = ∑ j, b j ^ 2) := rfl

/-- Characterization of `IsSumOfBinomialSquares`. -/
@[simp, grind =] theorem isSumOfBinomialSquares_iff {p : MvPolynomial (Fin n) ℝ} :
    IsSumOfBinomialSquares p ↔
      ∃ (k : ℕ) (b : Fin k → MvPolynomial (Fin n) ℝ),
        (∀ j, IsBinomial (b j)) ∧ p = ∑ j, b j ^ 2 := Iff.rfl

/-- Zero is a sum of binomial squares. -/
theorem isSumOfBinomialSquares_zero :
    IsSumOfBinomialSquares (0 : MvPolynomial (Fin n) ℝ) :=
  ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp⟩

/-- The square of any binomial is a sum of binomial squares. -/
theorem isSumOfBinomialSquares_sq {b : MvPolynomial (Fin n) ℝ} (hb : IsBinomial b) :
    IsSumOfBinomialSquares (b ^ 2) :=
  ⟨1, fun _ ↦ b, fun _ ↦ hb, by simp⟩

/-- Every nonnegative real constant polynomial is a sum of binomial squares. -/
theorem isSumOfBinomialSquares_C {r : ℝ} (hr : 0 ≤ r) :
    IsSumOfBinomialSquares (C r : MvPolynomial (Fin n) ℝ) := by
  have hsq : (C r : MvPolynomial (Fin n) ℝ) = C (Real.sqrt r) ^ 2 := by
    rw [← map_pow, Real.sq_sqrt hr]
  rw [hsq]
  exact isSumOfBinomialSquares_sq (isBinomial_C _)

/-- Sums of binomial squares are closed under addition. -/
theorem IsSumOfBinomialSquares.add {p q : MvPolynomial (Fin n) ℝ}
    (hp : IsSumOfBinomialSquares p) (hq : IsSumOfBinomialSquares q) :
    IsSumOfBinomialSquares (p + q) := by
  obtain ⟨k₁, b₁, hb₁, rfl⟩ := hp
  obtain ⟨k₂, b₂, hb₂, rfl⟩ := hq
  refine ⟨k₁ + k₂, Fin.addCases b₁ b₂, fun j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [Fin.addCases_left] using hb₁ i
    · simpa only [Fin.addCases_right] using hb₂ i
  · rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp
    · exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Sums of binomial squares are closed under nonnegative real scalar multiplication. -/
theorem IsSumOfBinomialSquares.smul {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial (Fin n) ℝ}
    (hp : IsSumOfBinomialSquares p) : IsSumOfBinomialSquares (c • p) := by
  obtain ⟨k, b, hb, rfl⟩ := hp
  refine ⟨k, fun j ↦ Real.sqrt c • b j, fun j ↦ (hb j).smul _, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_pow, Real.sq_sqrt hc]

/-- Finite sums of sums of binomial squares are sums of binomial squares. -/
theorem IsSumOfBinomialSquares.sum {ι : Type*} {s : Finset ι}
    {f : ι → MvPolynomial (Fin n) ℝ} (hf : ∀ i ∈ s, IsSumOfBinomialSquares (f i)) :
    IsSumOfBinomialSquares (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isSumOfBinomialSquares_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every sum of binomial squares is a sum of squares (`IsSumSq`). -/
theorem IsSumOfBinomialSquares.isSumSq {p : MvPolynomial (Fin n) ℝ}
    (hp : IsSumOfBinomialSquares p) : IsSumSq p := by
  obtain ⟨k, b, -, hEq⟩ := hp
  rw [hEq]
  exact IsSumSq.sum_sq Finset.univ b

/-- Every sum of binomial squares evaluates nonnegatively at every point in `ℝ^n`. -/
theorem IsSumOfBinomialSquares.eval_nonneg {p : MvPolynomial (Fin n) ℝ}
    (hp : IsSumOfBinomialSquares p) (x : Fin n → ℝ) : 0 ≤ eval x p := by
  obtain ⟨k, b, -, hEq⟩ := hp
  rw [hEq, map_sum]
  exact Finset.sum_nonneg fun j _ ↦ by rw [map_pow]; exact sq_nonneg _

private lemma card_support_le_one_of_sq_eq_monomial {h : MvPolynomial (Fin n) ℝ}
    {α : Fin n →₀ ℕ} {c : ℝ} (hsq : h ^ 2 = monomial α c) : h.support.card ≤ 1 := by
  classical
  let m : MonomialOrder (Fin n) := MonomialOrder.lex
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨β₁, hβ₁, hmin⟩ := h.support.exists_min_image m.toSyn (Finset.card_pos.mp (by omega))
  have hne : (h.support.erase β₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hβ₁]
    omega
  obtain ⟨β₂, hβ₂_er, hmax⟩ := (h.support.erase β₁).exists_max_image m.toSyn hne
  have hβ₂ : β₂ ∈ h.support := Finset.erase_subset β₁ h.support hβ₂_er
  have hβ₁_lt : m.toSyn β₁ < m.toSyn β₂ :=
    lt_of_le_of_ne (hmin β₂ hβ₂) (fun heq ↦
      Finset.ne_of_mem_erase hβ₂_er (m.toSyn.injective heq).symm)
  have hcoeff_min : (h ^ 2).coeff (β₁ + β₁) = h.coeff β₁ * h.coeff β₁ := by
    rw [sq, coeff_mul]
    refine Finset.sum_eq_single (β₁, β₁) ?_ (fun hnot ↦ ?_)
    · rintro ⟨γ₁, γ₂⟩ hmem hne_pair
      rw [Finset.mem_antidiagonal] at hmem
      by_cases hγ₁ : γ₁ ∈ h.support <;> by_cases hγ₂ : γ₂ ∈ h.support
      · have hle₁ : m.toSyn β₁ ≤ m.toSyn γ₁ := hmin γ₁ hγ₁
        have hle₂ : m.toSyn β₁ ≤ m.toSyn γ₂ := hmin γ₂ hγ₂
        have hlt_sum : m.toSyn (β₁ + β₁) < m.toSyn (γ₁ + γ₂) := by
          simp only [map_add]
          rcases lt_or_eq_of_le hle₁ with hlt₁ | heq₁
          · exact add_lt_add_of_lt_of_le hlt₁ hle₂
          · rcases lt_or_eq_of_le hle₂ with hlt₂ | heq₂
            · exact add_lt_add_of_le_of_lt hle₁ hlt₂
            · exfalso
              exact hne_pair (Prod.ext (m.toSyn.injective heq₁.symm)
                (m.toSyn.injective heq₂.symm))
        rw [hmem] at hlt_sum
        exact absurd hlt_sum (lt_irrefl _)
      · simp [Finsupp.notMem_support_iff.mp hγ₂]
      · simp [Finsupp.notMem_support_iff.mp hγ₁]
      · simp [Finsupp.notMem_support_iff.mp hγ₁]
    · simp at hnot
  have hcoeff_max : (h ^ 2).coeff (β₂ + β₂) = h.coeff β₂ * h.coeff β₂ := by
    rw [sq, coeff_mul]
    refine Finset.sum_eq_single (β₂, β₂) ?_ (fun hnot ↦ ?_)
    · rintro ⟨γ₁, γ₂⟩ hmem hne_pair
      rw [Finset.mem_antidiagonal] at hmem
      by_cases hγ₁ : γ₁ ∈ h.support <;> by_cases hγ₂ : γ₂ ∈ h.support
      · have hle₁ : m.toSyn γ₁ ≤ m.toSyn β₂ := by
          by_cases hq : γ₁ = β₁
          · rw [hq]; exact hβ₁_lt.le
          · exact hmax γ₁ (Finset.mem_erase.mpr ⟨hq, hγ₁⟩)
        have hle₂ : m.toSyn γ₂ ≤ m.toSyn β₂ := by
          by_cases hq : γ₂ = β₁
          · rw [hq]; exact hβ₁_lt.le
          · exact hmax γ₂ (Finset.mem_erase.mpr ⟨hq, hγ₂⟩)
        have hlt_sum : m.toSyn (γ₁ + γ₂) < m.toSyn (β₂ + β₂) := by
          simp only [map_add]
          rcases lt_or_eq_of_le hle₁ with hlt₁ | heq₁
          · exact add_lt_add_of_lt_of_le hlt₁ hle₂
          · rcases lt_or_eq_of_le hle₂ with hlt₂ | heq₂
            · exact add_lt_add_of_le_of_lt hle₁ hlt₂
            · exfalso
              exact hne_pair (Prod.ext (m.toSyn.injective heq₁) (m.toSyn.injective heq₂))
        rw [hmem] at hlt_sum
        exact absurd hlt_sum (lt_irrefl _)
      · simp [Finsupp.notMem_support_iff.mp hγ₂]
      · simp [Finsupp.notMem_support_iff.mp hγ₁]
      · simp [Finsupp.notMem_support_iff.mp hγ₁]
    · simp at hnot
  have hmem₁ : β₁ + β₁ ∈ (h ^ 2).support := by
    rw [mem_support_iff, hcoeff_min]
    exact mul_ne_zero (mem_support_iff.mp hβ₁) (mem_support_iff.mp hβ₁)
  have hmem₂ : β₂ + β₂ ∈ (h ^ 2).support := by
    rw [mem_support_iff, hcoeff_max]
    exact mul_ne_zero (mem_support_iff.mp hβ₂) (mem_support_iff.mp hβ₂)
  rw [hsq, mem_support_iff, coeff_monomial] at hmem₁ hmem₂
  split_ifs at hmem₁ with e1 <;> split_ifs at hmem₂ with e2
  · have hsum_lt : m.toSyn (β₁ + β₁) < m.toSyn (β₂ + β₂) := by
      simp only [map_add]
      exact add_lt_add hβ₁_lt hβ₁_lt
    rw [← e1, ← e2] at hsum_lt
    exact lt_irrefl _ hsum_lt
  · exact hmem₂ rfl
  · exact hmem₁ rfl
  · exact hmem₁ rfl

/-- If a scalar multiple `C c * monomial α 1` of a monomial is a square in `MvPolynomial (Fin n) ℝ`,
then it is a sum of binomial squares (in fact, the square of a single-term binomial). -/
theorem isSumOfBinomialSquares_of_isSquare_monomial {α : Fin n →₀ ℕ} {c : ℝ}
    (hc : IsSquare (C c * monomial α 1 : MvPolynomial (Fin n) ℝ)) :
    IsSumOfBinomialSquares (C c * monomial α 1) := by
  obtain ⟨h, hh⟩ := hc
  have hsq : h ^ 2 = monomial α c := by
    rw [sq, ← hh, C_mul_monomial, mul_one]
  have hcard : h.support.card ≤ 1 := card_support_le_one_of_sq_eq_monomial hsq
  have hbin : IsBinomial h := hcard.trans (by decide)
  rw [C_mul_monomial, mul_one, ← hsq]
  exact isSumOfBinomialSquares_sq hbin

end BinomialSquares

/-! ### Exponent index sets and polynomial decomposition -/

section IndexSets

variable {n : ℕ}

/-- The total degree (l1 norm) `|\alpha| = \sum_{i=1}^n \alpha_i` of `α : Fin n →₀ ℕ`. -/
def multiIndexNorm (α : Fin n →₀ ℕ) : ℕ :=
  α.sum (fun _ e => e)

/-- Definitional formula for `multiIndexNorm`. -/
theorem multiIndexNorm_def (α : Fin n →₀ ℕ) :
    multiIndexNorm α = α.sum (fun _ e => e) := rfl

/-- Evaluation formula for `multiIndexNorm` as a finite sum over `Fin n`. -/
@[simp, grind =] theorem multiIndexNorm_eq_sum (α : Fin n →₀ ℕ) :
    multiIndexNorm α = ∑ i : Fin n, α i :=
  Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)

/-- The zero multi-index has norm `0`. -/
theorem multiIndexNorm_zero : multiIndexNorm (0 : Fin n →₀ ℕ) = 0 := by
  simp

/-- A single-coordinate multi-index `Finsupp.single i d` has norm `d`. -/
theorem multiIndexNorm_single (i : Fin n) (d : ℕ) :
    multiIndexNorm (Finsupp.single i d) = d := by
  simp

/-- `multiIndexNorm` is additive. -/
theorem multiIndexNorm_add (α β : Fin n →₀ ℕ) :
    multiIndexNorm (α + β) = multiIndexNorm α + multiIndexNorm β := by
  simp [Finset.sum_add_distrib]

/-- Every exponent in the support of `f` has `multiIndexNorm` at most `f.totalDegree`. -/
theorem mem_support_multiIndexNorm_le {f : MvPolynomial (Fin n) ℝ} {α : Fin n →₀ ℕ}
    (hα : α ∈ f.support) : multiIndexNorm α ≤ f.totalDegree :=
  Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hα

/-- The pure degree-`d` multi-index `\epsilon_i` with `d` in coordinate `i` and `0` elsewhere. -/
noncomputable def pureDegIndex (d : ℕ) (i : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single i d

/-- Definitional formula for `pureDegIndex`. -/
theorem pureDegIndex_def (d : ℕ) (i : Fin n) :
    pureDegIndex d i = Finsupp.single i d := rfl

/-- Coordinate evaluation of `pureDegIndex`. -/
@[simp, grind =] theorem pureDegIndex_apply (d : ℕ) (i j : Fin n) :
    pureDegIndex d i j = if i = j then d else 0 :=
  Finsupp.single_apply

/-- The norm of `pureDegIndex d i` is `d`. -/
theorem multiIndexNorm_pureDegIndex (d : ℕ) (i : Fin n) :
    multiIndexNorm (pureDegIndex d i) = d := by
  simp [pureDegIndex_def]

/-- For `d ≠ 0`, `pureDegIndex d i` is nonzero. -/
theorem pureDegIndex_ne_zero {d : ℕ} (hd : d ≠ 0) (i : Fin n) :
    pureDegIndex d i ≠ 0 := by
  intro h
  have h1 : pureDegIndex d i i = 0 := by rw [h]; rfl
  simp only [pureDegIndex_apply, ↓reduceIte] at h1
  exact hd h1

/-- For `d ≠ 0`, `pureDegIndex d` is injective. -/
theorem pureDegIndex_injective {d : ℕ} (hd : d ≠ 0) :
    Function.Injective (pureDegIndex d : Fin n → (Fin n →₀ ℕ)) := by
  intro i j hij
  by_contra hne
  have h1 : pureDegIndex d i i = pureDegIndex d j i := by rw [hij]
  simp only [pureDegIndex_apply, ↓reduceIte, Ne.symm hne] at h1
  exact hd h1

/-- The pure degree-`d` diagonal coefficient `f_{d,i} = f_{\epsilon_i}` of `f`. -/
noncomputable def diagCoeff (f : MvPolynomial (Fin n) ℝ) (d : ℕ) (i : Fin n) : ℝ :=
  f.coeff (pureDegIndex d i)

/-- Definitional formula for `diagCoeff`. -/
theorem diagCoeff_def (f : MvPolynomial (Fin n) ℝ) (d : ℕ) (i : Fin n) :
    diagCoeff f d i = f.coeff (pureDegIndex d i) := rfl

/-- Characterization of `diagCoeff`. -/
@[simp, grind =] theorem diagCoeff_eq_coeff (f : MvPolynomial (Fin n) ℝ) (d : ℕ) (i : Fin n) :
    diagCoeff f d i = f.coeff (Finsupp.single i d) := rfl

/-- `diagCoeff` of a difference `f - g`. -/
@[simp] theorem diagCoeff_sub (f g : MvPolynomial (Fin n) ℝ) (d : ℕ) (i : Fin n) :
    diagCoeff (f - g) d i = diagCoeff f d i - diagCoeff g d i := by
  simp

/-- `diagCoeff` of a finite sum. -/
theorem diagCoeff_sum {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) ℝ) (d : ℕ) (i : Fin n) :
    diagCoeff (∑ j ∈ s, g j) d i = ∑ j ∈ s, diagCoeff (g j) d i := by
  simp

/-- `diagCoeff` of a scalar-polynomial product `C c * g`. -/
theorem diagCoeff_C_mul (c : ℝ) (g : MvPolynomial (Fin n) ℝ) (d : ℕ) (i : Fin n) :
    diagCoeff (C c * g) d i = c * diagCoeff g d i := by
  simp

/-- The support index set `\Omega(f) = \{\alpha \in \mathbb{N}^n_d : f_\alpha \neq 0\} \setminus
\{0, \epsilon_1, \dots, \epsilon_n\}`. -/
noncomputable def omegaSet (d : ℕ) (f : MvPolynomial (Fin n) ℝ) : Finset (Fin n →₀ ℕ) :=
  (f.support.filter (fun α => multiIndexNorm α ≤ d)) \
    (insert 0 (Finset.univ.image (pureDegIndex d)))

/-- Definitional formula for `omegaSet`. -/
theorem omegaSet_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    omegaSet d f = (f.support.filter (fun α => multiIndexNorm α ≤ d)) \
      (insert 0 (Finset.univ.image (pureDegIndex d))) := rfl

/-- Membership characterization for `omegaSet`. -/
@[simp, grind =] theorem mem_omegaSet_iff {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {α : Fin n →₀ ℕ} :
    α ∈ omegaSet d f ↔
      f.coeff α ≠ 0 ∧ multiIndexNorm α ≤ d ∧ α ≠ 0 ∧ ∀ i : Fin n, α ≠ pureDegIndex d i := by
  simp only [omegaSet_def, Finset.mem_sdiff, Finset.mem_filter, mem_support_iff,
    Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
  tauto

/-- Every element of `omegaSet d f` has positive `multiIndexNorm`. -/
theorem pos_multiIndexNorm_of_mem_omegaSet {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {α : Fin n →₀ ℕ} (hα : α ∈ omegaSet d f) : 0 < multiIndexNorm α := by
  rw [mem_omegaSet_iff] at hα
  by_contra hzero
  rw [not_lt, Nat.le_zero, multiIndexNorm_eq_sum, Finset.sum_eq_zero_iff] at hzero
  apply hα.2.2.1
  ext i
  exact hzero i (Finset.mem_univ i)

/-- The non-square exponent index set `\Delta(f) = \{\alpha \in \Omega(f) :
f_\alpha \mathbf{x}^\alpha \text{ is not a square in } \mathbb{R}[\mathbf{x}]\}`. -/
noncomputable def deltaSet (d : ℕ) (f : MvPolynomial (Fin n) ℝ) : Finset (Fin n →₀ ℕ) :=
  @Finset.filter (Fin n →₀ ℕ) (fun α => ¬ IsSquare (C (f.coeff α) * monomial α 1))
    (fun _ => Classical.propDecidable _) (omegaSet d f)

/-- Definitional formula for `deltaSet`. -/
theorem deltaSet_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    deltaSet d f = @Finset.filter (Fin n →₀ ℕ)
      (fun α => ¬ IsSquare (C (f.coeff α) * monomial α 1))
      (fun _ => Classical.propDecidable _) (omegaSet d f) := rfl

/-- Membership characterization for `deltaSet`. -/
@[simp, grind =] theorem mem_deltaSet_iff {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {α : Fin n →₀ ℕ} :
    α ∈ deltaSet d f ↔
      α ∈ omegaSet d f ∧ ¬ IsSquare (C (f.coeff α) * monomial α 1) := by
  rw [deltaSet_def]
  exact @Finset.mem_filter (Fin n →₀ ℕ)
    (fun α => ¬ IsSquare (C (f.coeff α) * monomial α 1))
    (fun _ => Classical.propDecidable _) (omegaSet d f) α

/-- Every element of `deltaSet d f` lies in `omegaSet d f`. -/
theorem deltaSet_subset_omegaSet (d : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    deltaSet d f ⊆ omegaSet d f := fun _ hα ↦ (mem_deltaSet_iff.mp hα).1

/-- Every element of `deltaSet d f` has a nonzero coefficient in `f`. -/
theorem coeff_ne_zero_of_mem_deltaSet {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {α : Fin n →₀ ℕ} (hα : α ∈ deltaSet d f) : f.coeff α ≠ 0 :=
  (mem_omegaSet_iff.mp (deltaSet_subset_omegaSet d f hα)).1

/-- Every element of `deltaSet d f` has `multiIndexNorm α ≤ d`. -/
theorem multiIndexNorm_le_of_mem_deltaSet {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {α : Fin n →₀ ℕ} (hα : α ∈ deltaSet d f) : multiIndexNorm α ≤ d :=
  (mem_omegaSet_iff.mp (deltaSet_subset_omegaSet d f hα)).2.1

/-- Every element of `deltaSet d f` is nonzero. -/
theorem ne_zero_of_mem_deltaSet {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {α : Fin n →₀ ℕ} (hα : α ∈ deltaSet d f) : α ≠ 0 :=
  (mem_omegaSet_iff.mp (deltaSet_subset_omegaSet d f hα)).2.2.1

/-- The strict-degree subset `\Delta(f)^{<d} = \{\alpha \in \Delta(f) : |\alpha| < d\}`. -/
noncomputable def deltaLtSet (d : ℕ) (f : MvPolynomial (Fin n) ℝ) : Finset (Fin n →₀ ℕ) :=
  (deltaSet d f).filter (fun α => multiIndexNorm α < d)

/-- Definitional formula for `deltaLtSet`. -/
theorem deltaLtSet_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    deltaLtSet d f = (deltaSet d f).filter (fun α => multiIndexNorm α < d) := rfl

/-- Membership characterization for `deltaLtSet`. -/
@[simp, grind =] theorem mem_deltaLtSet_iff {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {α : Fin n →₀ ℕ} :
    α ∈ deltaLtSet d f ↔ α ∈ deltaSet d f ∧ multiIndexNorm α < d :=
  Finset.mem_filter

/-- The top-degree subset `\Delta(f)^{=d} = \{\alpha \in \Delta(f) : |\alpha| = d\}`. -/
noncomputable def deltaEqSet (d : ℕ) (f : MvPolynomial (Fin n) ℝ) : Finset (Fin n →₀ ℕ) :=
  (deltaSet d f).filter (fun α => multiIndexNorm α = d)

/-- Definitional formula for `deltaEqSet`. -/
theorem deltaEqSet_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    deltaEqSet d f = (deltaSet d f).filter (fun α => multiIndexNorm α = d) := rfl

/-- Membership characterization for `deltaEqSet`. -/
@[simp, grind =] theorem mem_deltaEqSet_iff {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {α : Fin n →₀ ℕ} :
    α ∈ deltaEqSet d f ↔ α ∈ deltaSet d f ∧ multiIndexNorm α = d :=
  Finset.mem_filter

/-- `deltaSet d f` partitions disjointly into `deltaLtSet d f` and `deltaEqSet d f`. -/
theorem sum_deltaSet_eq_add {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : MvPolynomial (Fin n) ℝ) (φ : (Fin n →₀ ℕ) → M) :
    ∑ α ∈ deltaSet d f, φ α =
      ∑ α ∈ deltaLtSet d f, φ α + ∑ α ∈ deltaEqSet d f, φ α := by
  rw [deltaLtSet_def, deltaEqSet_def]
  have hpart := Finset.sum_filter_add_sum_filter_not (deltaSet d f)
    (fun α => multiIndexNorm α < d) φ
  rw [← hpart]
  congr 1
  refine Finset.sum_congr (Finset.ext fun α ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, le_antisymm (multiIndexNorm_le_of_mem_deltaSet h1) (not_lt.mp h2)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩

/-- The hypercube non-square exponent index set
`\Delta'(f) = \{\alpha \in \mathbb{N}^n : |\alpha| > 0 \text{ and }
f_\alpha \mathbf{x}^\alpha \text{ is not a square in } \mathbb{R}[\mathbf{x}]\}`. -/
noncomputable def deltaPrimeSet (f : MvPolynomial (Fin n) ℝ) : Finset (Fin n →₀ ℕ) :=
  @Finset.filter (Fin n →₀ ℕ)
    (fun α => 0 < multiIndexNorm α ∧ ¬ IsSquare (C (f.coeff α) * monomial α 1))
    (fun _ => Classical.propDecidable _) f.support

/-- Definitional formula for `deltaPrimeSet`. -/
theorem deltaPrimeSet_def (f : MvPolynomial (Fin n) ℝ) :
    deltaPrimeSet f = @Finset.filter (Fin n →₀ ℕ)
      (fun α => 0 < multiIndexNorm α ∧ ¬ IsSquare (C (f.coeff α) * monomial α 1))
      (fun _ => Classical.propDecidable _) f.support := rfl

/-- Membership characterization for `deltaPrimeSet` (note `0 = 0 ^ 2` is a square, so any
non-square monomial automatically has nonzero coefficient). -/
@[simp, grind =] theorem mem_deltaPrimeSet_iff {f : MvPolynomial (Fin n) ℝ} {α : Fin n →₀ ℕ} :
    α ∈ deltaPrimeSet f ↔
      0 < multiIndexNorm α ∧ ¬ IsSquare (C (f.coeff α) * monomial α 1) := by
  rw [deltaPrimeSet_def, @Finset.mem_filter (Fin n →₀ ℕ)
    (fun α => 0 < multiIndexNorm α ∧ ¬ IsSquare (C (f.coeff α) * monomial α 1))
    (fun _ => Classical.propDecidable _)]
  refine ⟨fun h ↦ h.2, fun ⟨hpos, hnsq⟩ ↦ ⟨?_, hpos, hnsq⟩⟩
  rw [mem_support_iff]
  intro hzero
  apply hnsq
  rw [hzero, map_zero, zero_mul]
  exact ⟨0, by simp⟩

/-! ### Polynomial decompositions -/

/-- For any polynomial `f` of total degree at most `d` (`2 ≤ d`),
`f = f(0) + ∑ i, f_{d,i} X_i ^ d + ∑ α ∈ omegaSet d f, f_α x^α`. -/
theorem poly_decomp_omega {d : ℕ} (hd : 2 ≤ d) {f : MvPolynomial (Fin n) ℝ}
    (hf : f.totalDegree ≤ d) :
    f = C (eval 0 f) + ∑ i : Fin n, C (diagCoeff f d i) * X i ^ d +
      ∑ α ∈ omegaSet d f, C (f.coeff α) * monomial α 1 := by
  classical
  have hd_ne : d ≠ 0 := by omega
  have hsupport_eq : f.support.filter (fun α => multiIndexNorm α ≤ d) = f.support :=
    Finset.filter_true_of_mem fun α hα ↦ (mem_support_multiIndexNorm_le hα).trans hf
  have has_sum : f = ∑ α ∈ f.support, C (f.coeff α) * monomial α 1 := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [C_mul_monomial, mul_one]
  let S₀ : Finset (Fin n →₀ ℕ) := insert 0 (Finset.univ.image (pureDegIndex d))
  have homega : omegaSet d f = f.support \ S₀ := by
    rw [omegaSet_def, hsupport_eq]
  have hsplit : ∑ α ∈ f.support, C (f.coeff α) * monomial α 1 =
      ∑ α ∈ f.support ∩ S₀, C (f.coeff α) * monomial α 1 +
        ∑ α ∈ f.support \ S₀, C (f.coeff α) * monomial α 1 := by
    have hpart := (Finset.sum_filter_add_sum_filter_not f.support (fun α => α ∈ S₀)
      (fun α ↦ C (f.coeff α) * monomial α 1)).symm
    rw [Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff] at hpart
    exact hpart
  have hinter : ∑ α ∈ f.support ∩ S₀, C (f.coeff α) * monomial α 1 =
      ∑ α ∈ S₀, C (f.coeff α) * monomial α 1 := by
    refine Finset.sum_subset Finset.inter_subset_right fun α hαS hαnot ↦ ?_
    have hnot_supp : α ∉ f.support := fun hms ↦ hαnot (Finset.mem_inter.mpr ⟨hms, hαS⟩)
    rw [Finsupp.notMem_support_iff.mp hnot_supp, map_zero, zero_mul]
  have hzero_not_mem : (0 : Fin n →₀ ℕ) ∉ Finset.univ.image (pureDegIndex d) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact pureDegIndex_ne_zero hd_ne i hi
  have hS₀ : ∑ α ∈ S₀, C (f.coeff α) * monomial α 1 =
      C (eval 0 f) + ∑ i : Fin n, C (diagCoeff f d i) * X i ^ d := by
    rw [Finset.sum_insert hzero_not_mem, Finset.sum_image (fun i _ j _ hij ↦
      pureDegIndex_injective hd_ne hij)]
    congr 1
    · rw [monomial_zero', map_one, mul_one, eval_zero, constantCoeff_eq]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diagCoeff_def, pureDegIndex_def, ← X_pow_eq_monomial]
  calc f
      = ∑ α ∈ f.support, C (f.coeff α) * monomial α 1 := has_sum
    _ = ∑ α ∈ f.support ∩ S₀, C (f.coeff α) * monomial α 1 +
          ∑ α ∈ f.support \ S₀, C (f.coeff α) * monomial α 1 := hsplit
    _ = ∑ α ∈ S₀, C (f.coeff α) * monomial α 1 +
          ∑ α ∈ omegaSet d f, C (f.coeff α) * monomial α 1 := by rw [hinter, ← homega]
    _ = C (eval 0 f) + ∑ i : Fin n, C (diagCoeff f d i) * X i ^ d +
          ∑ α ∈ omegaSet d f, C (f.coeff α) * monomial α 1 := by rw [hS₀]

/-- Partition of `deltaPrimeSet f` into `deltaSet d f` and `{ε_i | f_{d,i} < 0}` when `d ≥ 2` is
even and `deg f ≤ d`. -/
theorem deltaPrimeSet_eq_deltaSet_union_neg_diag {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ d) :
    deltaPrimeSet f = deltaSet d f ∪
      (Finset.univ.filter (fun i : Fin n => diagCoeff f d i < 0)).image (pureDegIndex d) := by
  obtain ⟨k, hk⟩ := hd_even
  have hpure_sq_iff : ∀ i : Fin n,
      IsSquare (C (diagCoeff f d i) * monomial (pureDegIndex d i) 1 : MvPolynomial (Fin n) ℝ) ↔
        0 ≤ diagCoeff f d i := by
    intro i
    refine ⟨fun hsq ↦ ?_, fun hnn ↦ ?_⟩
    · obtain ⟨h, hh⟩ := hsq
      have heval := congrArg (eval (fun _ => (1 : ℝ))) hh
      simp only [map_mul, eval_C, eval_monomial, one_pow, Finsupp.prod,
        Finset.prod_const_one, mul_one] at heval
      rw [heval]
      exact mul_self_nonneg _
    · refine ⟨C (Real.sqrt (diagCoeff f d i)) * monomial (Finsupp.single i k) 1, ?_⟩
      rw [C_mul_monomial, mul_one, C_mul_monomial, mul_one, monomial_mul_monomial,
        Real.mul_self_sqrt hnn, ← Finsupp.single_add, ← hk]
      rfl
  ext α
  rw [mem_deltaPrimeSet_iff, Finset.mem_union, mem_deltaSet_iff, mem_omegaSet_iff, Finset.mem_image]
  refine ⟨fun ⟨hpos, hnsq⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hsupp : α ∈ f.support := by
      rw [mem_support_iff]
      intro h0
      apply hnsq
      rw [h0, map_zero, zero_mul]
      exact ⟨0, by simp⟩
    have hle : multiIndexNorm α ≤ d := (mem_support_multiIndexNorm_le hsupp).trans hf
    have hne0 : α ≠ 0 := by
      intro h0
      rw [h0, multiIndexNorm_zero] at hpos
      exact lt_irrefl 0 hpos
    by_cases hpure : ∃ i : Fin n, α = pureDegIndex d i
    · obtain ⟨i, rfl⟩ := hpure
      right
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
      rw [← diagCoeff_def] at hnsq
      rw [← not_le, ← hpure_sq_iff i]
      exact hnsq
    · left
      push Not at hpure
      exact ⟨⟨mem_support_iff.mp hsupp, hle, hne0, hpure⟩, hnsq⟩
  · rcases h with ⟨⟨_, _, hne0, _⟩, hnsq⟩ | ⟨i, hi, rfl⟩
    · refine ⟨?_, hnsq⟩
      by_contra hle0
      rw [not_lt, Nat.le_zero, multiIndexNorm_eq_sum, Finset.sum_eq_zero_iff] at hle0
      exact hne0 (Finsupp.ext fun i ↦ hle0 i (Finset.mem_univ i))
    · rw [Finset.mem_filter] at hi
      refine ⟨by rw [multiIndexNorm_pureDegIndex]; omega, ?_⟩
      rw [← diagCoeff_def, hpure_sq_iff i, not_le]
      exact hi.2

/-- The sets `deltaSet d f` and
`(Finset.univ.filter (fun i => diagCoeff f d i < 0)).image (pureDegIndex d)` are disjoint. -/
theorem disjoint_deltaSet_neg_diag (d : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    Disjoint (deltaSet d f)
      ((Finset.univ.filter (fun i : Fin n => diagCoeff f d i < 0)).image (pureDegIndex d)) := by
  rw [Finset.disjoint_left]
  intro α hα1 hα2
  have hnot := (mem_omegaSet_iff.mp (deltaSet_subset_omegaSet d f hα1)).2.2.2
  rw [Finset.mem_image] at hα2
  obtain ⟨i, _, rfl⟩ := hα2
  exact hnot i rfl

end IndexSets

end Papers.arxiv_2510_03105
