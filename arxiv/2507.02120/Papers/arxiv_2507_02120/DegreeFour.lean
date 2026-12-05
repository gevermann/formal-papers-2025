module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Dick den Hertog,
   Thodoris Koukouvinos, "A novel exact approach to polynomial optimization", arXiv:2507.02120,
   https://arxiv.org/abs/2507.02120v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2507_02120.Defs

import Mathlib.Data.Multiset.Sort

/-!
# Sum-of-Linear-Times-Convex (SLC) Decompositions for Degree-4 Polynomials

This module formalizes Section 3.1 of Dimitris Bertsimas, Dick den Hertog, and Thodoris
Koukouvinos, *"A novel exact approach to polynomial optimization"* (`arXiv:2507.02120`); the
RPT–SDP reformulation of Section 3.2 is formalized in `Papers.«arxiv-2507.02120».DegreeFourSDP`.

1. **Generic degree-4 representation**: `poly4Eval` and exact coefficient-extraction bridge
   `poly4Eval_of_mvPolynomial` for any `p : MvPolynomial (Fin n) ℝ` with `p.totalDegree ≤ 4`.
2. **Existence of degree-4 SLC decompositions**: constructive Gershgorin diagonal-dominance
   proof `exists_slc_decomp_degree4` (`\label{thm:exist_degree4}`), its multivariate-polynomial
   corollary `exists_slc_decomp_mvPolynomial_degree4`, and the quadratic-multipliers-only
   refinement `exists_slc_decomp_degree4_quadratic_only` for `1 ≤ n` (Remark 2).

## Main declarations

- `Papers.«arxiv-2507.02120».poly4Eval`, `Papers.«arxiv-2507.02120».c4OfMvPoly`,
  `Papers.«arxiv-2507.02120».c3OfMvPoly`, `Papers.«arxiv-2507.02120».c2OfMvPoly`,
  `Papers.«arxiv-2507.02120».c1OfMvPoly`, `Papers.«arxiv-2507.02120».c0OfMvPoly`,
  `Papers.«arxiv-2507.02120».poly4Eval_of_mvPolynomial`.
- `Papers.«arxiv-2507.02120».exists_slc_decomp_degree4`,
  `Papers.«arxiv-2507.02120».exists_slc_decomp_mvPolynomial_degree4`,
  `Papers.«arxiv-2507.02120».exists_slc_decomp_degree4_quadratic_only`.

## Source correspondence

- `RPT_paper1.tex`, Section 3.1 (`\label{thm:exist_degree4}`
  and Remark 2).

## Formalization notes

In `\label{thm:exist_degree4}` (`RPT_paper1.tex`, lines 397 and 406), the proof sets
$q_2^{ij}(\boldsymbol{x}) = \alpha \|\boldsymbol{x}\|^2$ for $i \ne j$ without specifying the
diagonal case $q_2^{ii}(\boldsymbol{x}) = 2\alpha \|\boldsymbol{x}\|^2$, and omits the factor
$x_i$ in $\sum_{i=1}^n p_2^i(\boldsymbol{x})$ on line 406; we formalize the corrected
identity with $q_2^{ii}(\boldsymbol{x}) = 2\alpha \|\boldsymbol{x}\|^2$ and
$\sum_{i=1}^n x_i p_2^i(\boldsymbol{x})$.
-/

public section

namespace Papers.arxiv_2507_02120

open Matrix

/-! ### Generic degree-4 polynomial representation and `MvPolynomial` bridge -/

/-- Evaluation of a generic degree-4 polynomial
$p_4(x) = \sum_{i \le j \le k \le l} c^4_{ijkl} x_i x_j x_k x_l
  + \sum_{i \le j \le k} c^3_{ijk} x_i x_j x_k + x^T c^2 x + (c^1)^T x + c^0$
on $\mathbb{R}^n$. -/
@[expose] def poly4Eval {n : ℕ} (c4 : Fin n → Fin n → Fin n → Fin n → ℝ)
    (c3 : Fin n → Fin n → Fin n → ℝ) (c2 : Matrix (Fin n) (Fin n) ℝ)
    (c1 : Fin n → ℝ) (c0 : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j, ∑ l ∈ Finset.Ici k,
    c4 i j k l * (x i * x j * x k * x l)) +
  (∑ i : Fin n, ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j, c3 i j k * (x i * x j * x k)) +
  quadEval c2 c1 c0 x

/-- Definitional expansion of `poly4Eval`. -/
lemma poly4Eval_def {n : ℕ} (c4 : Fin n → Fin n → Fin n → Fin n → ℝ)
    (c3 : Fin n → Fin n → Fin n → ℝ) (c2 : Matrix (Fin n) (Fin n) ℝ)
    (c1 : Fin n → ℝ) (c0 : ℝ) (x : Fin n → ℝ) : poly4Eval c4 c3 c2 c1 c0 x =
      (∑ i : Fin n, ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j, ∑ l ∈ Finset.Ici k,
        c4 i j k l * (x i * x j * x k * x l)) +
      (∑ i : Fin n, ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j, c3 i j k * (x i * x j * x k)) +
      quadEval c2 c1 c0 x := rfl

private noncomputable def monom1 {n : ℕ} (i : Fin n) : Fin n →₀ ℕ := Finsupp.single i 1
private noncomputable def monom2 {n : ℕ} (i j : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single i 1 + Finsupp.single j 1
private noncomputable def monom3 {n : ℕ} (i j k : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single k 1)
private noncomputable def monom4 {n : ℕ} (i j k l : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single i 1 + (Finsupp.single j 1 + (Finsupp.single k 1 + Finsupp.single l 1))

/-- Quartic tensor coefficients extracted from `p : MvPolynomial (Fin n) ℝ`. -/
@[expose] noncomputable def c4OfMvPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (i j k l : Fin n) : ℝ :=
  p.coeff (Finsupp.single i 1 + (Finsupp.single j 1 +
    (Finsupp.single k 1 + Finsupp.single l 1)))

/-- Cubic tensor coefficients extracted from `p : MvPolynomial (Fin n) ℝ`. -/
@[expose] noncomputable def c3OfMvPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (i j k : Fin n) : ℝ :=
  p.coeff (Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single k 1))

/-- Upper-triangular quadratic matrix extracted from `p : MvPolynomial (Fin n) ℝ`. -/
@[expose] noncomputable def c2OfMvPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then p.coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0

/-- Linear vector coefficients extracted from `p : MvPolynomial (Fin n) ℝ`. -/
@[expose] noncomputable def c1OfMvPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) : ℝ :=
  p.coeff (Finsupp.single i 1)

/-- Constant coefficient extracted from `p : MvPolynomial (Fin n) ℝ`. -/
@[expose] noncomputable def c0OfMvPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ := p.coeff 0

/-- Definitional expansion of `c4OfMvPoly`. -/
lemma c4OfMvPoly_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i j k l : Fin n) :
    c4OfMvPoly p i j k l =
      p.coeff (Finsupp.single i 1 + (Finsupp.single j 1 +
        (Finsupp.single k 1 + Finsupp.single l 1))) := rfl

/-- Definitional expansion of `c3OfMvPoly`. -/
lemma c3OfMvPoly_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i j k : Fin n) :
    c3OfMvPoly p i j k =
      p.coeff (Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single k 1)) := rfl

/-- Definitional expansion of `c2OfMvPoly`. -/
lemma c2OfMvPoly_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    c2OfMvPoly p =
      Matrix.of fun i j ↦ if i ≤ j then p.coeff (Finsupp.single i 1 + Finsupp.single j 1)
        else 0 := rfl

/-- Definitional expansion of `c1OfMvPoly`. -/
lemma c1OfMvPoly_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    c1OfMvPoly p i = p.coeff (Finsupp.single i 1) := rfl

/-- Definitional expansion of `c0OfMvPoly`. -/
lemma c0OfMvPoly_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    c0OfMvPoly p = p.coeff 0 := rfl

private lemma single_one_eval {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    (∏ a : Fin n, x a ^ (Finsupp.single i 1 : Fin n →₀ ℕ) a) = x i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hbi; simp [Ne.symm hbi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma monom1_eval {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    (∏ a : Fin n, x a ^ (monom1 i a)) = x i := single_one_eval i x

private lemma prod_pow_add {n : ℕ} (e₁ e₂ : Fin n → ℕ) (x : Fin n → ℝ) :
    (∏ a : Fin n, x a ^ (e₁ a + e₂ a)) =
      (∏ a : Fin n, x a ^ e₁ a) * (∏ a : Fin n, x a ^ e₂ a) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ pow_add (x a) (e₁ a) (e₂ a)

private lemma monom2_eval {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    (∏ a : Fin n, x a ^ (monom2 i j a)) = x i * x j := by
  dsimp [monom2]
  rw [prod_pow_add, single_one_eval, single_one_eval]

private lemma monom3_eval {n : ℕ} (i j k : Fin n) (x : Fin n → ℝ) :
    (∏ a : Fin n, x a ^ (monom3 i j k a)) = x i * x j * x k := by
  dsimp [monom3]
  rw [prod_pow_add, prod_pow_add, single_one_eval, single_one_eval, single_one_eval, mul_assoc]

private lemma monom4_eval {n : ℕ} (i j k l : Fin n) (x : Fin n → ℝ) :
    (∏ a : Fin n, x a ^ (monom4 i j k l a)) = x i * x j * x k * x l := by
  dsimp [monom4]
  rw [prod_pow_add, prod_pow_add, prod_pow_add, single_one_eval, single_one_eval,
    single_one_eval, single_one_eval, mul_assoc, mul_assoc]

private lemma toMultiset_inj {n : ℕ} {a b : Fin n →₀ ℕ}
    (h : a.toMultiset = b.toMultiset) : a = b := by
  ext x; simpa [Finsupp.count_toMultiset] using congrArg (Multiset.count x) h

private lemma monom1_toMultiset {n : ℕ} (i : Fin n) : (monom1 i).toMultiset = i ::ₘ 0 := by
  simp [monom1]

private lemma monom2_toMultiset {n : ℕ} (i j : Fin n) :
    (monom2 i j).toMultiset = i ::ₘ j ::ₘ 0 := by
  simp [monom2, Finsupp.toMultiset_add, Multiset.singleton_add]

private lemma monom3_toMultiset {n : ℕ} (i j k : Fin n) :
    (monom3 i j k).toMultiset = i ::ₘ j ::ₘ k ::ₘ 0 := by
  simp [monom3, Finsupp.toMultiset_add, Multiset.singleton_add, Multiset.cons_swap]

private lemma monom4_toMultiset {n : ℕ} (i j k l : Fin n) :
    (monom4 i j k l).toMultiset = i ::ₘ j ::ₘ k ::ₘ l ::ₘ 0 := by
  simp [monom4, Finsupp.toMultiset_add, Multiset.singleton_add, Multiset.cons_swap]

private lemma multiset_cons_eq_of_le_all {α : Type*} [LinearOrder α]
    {a b : α} {s t : Multiset α} (ha : ∀ x ∈ s, a ≤ x) (hb : ∀ y ∈ t, b ≤ y)
    (heq : a ::ₘ s = b ::ₘ t) : a = b ∧ s = t := by
  have hab : a = b := by
    rcases Multiset.mem_cons.mp (heq ▸ Multiset.mem_cons_self a s) with rfl | hat
    · rfl
    · rcases Multiset.mem_cons.mp (heq.symm ▸ Multiset.mem_cons_self b t) with rfl | hbs
      · rfl
      · exact le_antisymm (ha b hbs) (hb a hat)
  subst hab; exact ⟨rfl, (Multiset.cons_inj_right a).mp heq⟩

private lemma monom2_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h1 : i₁ ≤ j₁) (h2 : i₂ ≤ j₂) (heq : monom2 i₁ j₁ = monom2 i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hms : (i₁ ::ₘ j₁ ::ₘ 0 : Multiset (Fin n)) = i₂ ::ₘ j₂ ::ₘ 0 := by
    rw [← monom2_toMultiset, ← monom2_toMultiset, heq]
  obtain ⟨hi, ht⟩ := multiset_cons_eq_of_le_all (by simp [h1]) (by simp [h2]) hms
  exact ⟨hi, (Multiset.cons_inj_left 0).mp ht⟩

private lemma monom3_inj {n : ℕ} {i₁ j₁ k₁ i₂ j₂ k₂ : Fin n}
    (h1 : i₁ ≤ j₁ ∧ j₁ ≤ k₁) (h2 : i₂ ≤ j₂ ∧ j₂ ≤ k₂)
    (heq : monom3 i₁ j₁ k₁ = monom3 i₂ j₂ k₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have hms : (i₁ ::ₘ j₁ ::ₘ k₁ ::ₘ 0 : Multiset (Fin n)) = i₂ ::ₘ j₂ ::ₘ k₂ ::ₘ 0 := by
    rw [← monom3_toMultiset, ← monom3_toMultiset, heq]
  obtain ⟨hi, ht1⟩ := multiset_cons_eq_of_le_all
    (by simp [h1.1, h1.1.trans h1.2]) (by simp [h2.1, h2.1.trans h2.2]) hms
  obtain ⟨hj, ht2⟩ := multiset_cons_eq_of_le_all (by simp [h1.2]) (by simp [h2.2]) ht1
  exact ⟨hi, hj, (Multiset.cons_inj_left 0).mp ht2⟩

private lemma monom4_inj {n : ℕ} {i₁ j₁ k₁ l₁ i₂ j₂ k₂ l₂ : Fin n}
    (h1 : i₁ ≤ j₁ ∧ j₁ ≤ k₁ ∧ k₁ ≤ l₁) (h2 : i₂ ≤ j₂ ∧ j₂ ≤ k₂ ∧ k₂ ≤ l₂)
    (heq : monom4 i₁ j₁ k₁ l₁ = monom4 i₂ j₂ k₂ l₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ ∧ l₁ = l₂ := by
  have hms : (i₁ ::ₘ j₁ ::ₘ k₁ ::ₘ l₁ ::ₘ 0 : Multiset (Fin n)) =
      i₂ ::ₘ j₂ ::ₘ k₂ ::ₘ l₂ ::ₘ 0 := by rw [← monom4_toMultiset, ← monom4_toMultiset, heq]
  obtain ⟨hi, ht1⟩ := multiset_cons_eq_of_le_all
    (by simp [h1.1, h1.1.trans h1.2.1, (h1.1.trans h1.2.1).trans h1.2.2])
    (by simp [h2.1, h2.1.trans h2.2.1, (h2.1.trans h2.2.1).trans h2.2.2]) hms
  obtain ⟨hj, ht2⟩ := multiset_cons_eq_of_le_all
    (by simp [h1.2.1, h1.2.1.trans h1.2.2]) (by simp [h2.2.1, h2.2.1.trans h2.2.2]) ht1
  obtain ⟨hk, ht3⟩ := multiset_cons_eq_of_le_all (by simp [h1.2.2]) (by simp [h2.2.2]) ht2
  exact ⟨hi, hj, hk, (Multiset.cons_inj_left 0).mp ht3⟩

private lemma exists_monom_decomp_of_degree_le_four {n : ℕ} (m : Fin n →₀ ℕ) (hm : m.degree ≤ 4) :
    m = 0 ∨ (∃ i, m = monom1 i) ∨ (∃ i j, i ≤ j ∧ m = monom2 i j) ∨
      (∃ i j k, i ≤ j ∧ j ≤ k ∧ m = monom3 i j k) ∨
      (∃ i j k l, i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ m = monom4 i j k l) := by
  have hlen : (m.toMultiset.sort (· ≤ ·)).length ≤ 4 := by
    rw [Multiset.length_sort, Finsupp.card_toMultiset]; exact hm
  have hpair := Multiset.pairwise_sort m.toMultiset (· ≤ ·)
  have hms := Multiset.sort_eq m.toMultiset (· ≤ ·)
  generalize m.toMultiset.sort (· ≤ ·) = L at hlen hpair hms
  match L with
  | [] => left; exact toMultiset_inj (by rw [Finsupp.toMultiset_zero, ← hms]; rfl)
  | [i] => right; left; exact ⟨i, toMultiset_inj (by rw [monom1_toMultiset, ← hms]; rfl)⟩
  | [i, j] =>
    right; right; left; rw [List.pairwise_cons] at hpair
    exact ⟨i, j, hpair.1 j (by simp), toMultiset_inj (by rw [monom2_toMultiset, ← hms]; rfl)⟩
  | [i, j, k] =>
    right; right; right; left; rw [List.pairwise_cons] at hpair
    have hp2 := List.pairwise_cons.mp hpair.2
    exact ⟨i, j, k, hpair.1 j (by simp), hp2.1 k (by simp),
      toMultiset_inj (by rw [monom3_toMultiset, ← hms]; rfl)⟩
  | [i, j, k, l] =>
    right; right; right; right; rw [List.pairwise_cons] at hpair
    have hp2 := List.pairwise_cons.mp hpair.2; have hp3 := List.pairwise_cons.mp hp2.2
    exact ⟨i, j, k, l, hpair.1 j (by simp), hp2.1 k (by simp), hp3.1 l (by simp),
      toMultiset_inj (by rw [monom4_toMultiset, ← hms]; rfl)⟩
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen; omega

/-- Every multivariate polynomial `p : MvPolynomial (Fin n) ℝ` of total degree at most `4` is
represented identically on $\mathbb{R}^n$ by `poly4Eval`. -/
theorem poly4Eval_of_mvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ 4) (x : Fin n → ℝ) :
    poly4Eval (c4OfMvPoly p) (c3OfMvPoly p) (c2OfMvPoly p)
      (c1OfMvPoly p) (c0OfMvPoly p) x = MvPolynomial.eval x p := by
  classical
  let term (m : Fin n →₀ ℕ) : ℝ := p.coeff m * ∏ a : Fin n, x a ^ m a
  let S0 : Finset (Fin n →₀ ℕ) := {0}; let S1 : Finset (Fin n →₀ ℕ) := Finset.univ.image monom1
  let S2 : Finset (Fin n →₀ ℕ) :=
    (Finset.univ.sigma fun i : Fin n ↦ Finset.Ici i).image fun q ↦ monom2 q.1 q.2
  let S3 : Finset (Fin n →₀ ℕ) :=
    (Finset.univ.sigma fun i : Fin n ↦ (Finset.Ici i).sigma fun j ↦ Finset.Ici j).image
      fun t ↦ monom3 t.1 t.2.1 t.2.2
  let S4 : Finset (Fin n →₀ ℕ) := (Finset.univ.sigma fun i : Fin n ↦ (Finset.Ici i).sigma fun j ↦
      (Finset.Ici j).sigma fun k ↦ Finset.Ici k).image fun q ↦ monom4 q.1 q.2.1 q.2.2.1 q.2.2.2
  have hdeg0 : ∀ m ∈ S0, m.degree = 0 := by intro m hm; simp [S0] at hm; simp [hm]
  have hdeg1 : ∀ m ∈ S1, m.degree = 1 := by
    rintro m hm; rcases Finset.mem_image.mp hm with ⟨_, _, rfl⟩
    simp [monom1]
  have hdeg2 : ∀ m ∈ S2, m.degree = 2 := by
    rintro m hm; rcases Finset.mem_image.mp hm with ⟨_, _, rfl⟩
    simp [monom2]
  have hdeg3 : ∀ m ∈ S3, m.degree = 3 := by
    rintro m hm; rcases Finset.mem_image.mp hm with ⟨_, _, rfl⟩
    simp [monom3]
  have hdeg4 : ∀ m ∈ S4, m.degree = 4 := by
    rintro m hm; rcases Finset.mem_image.mp hm with ⟨_, _, rfl⟩
    simp [monom4]
  have hdisj {A B : Finset (Fin n →₀ ℕ)} {dA dB : ℕ}
      (hA : ∀ m ∈ A, m.degree = dA) (hB : ∀ m ∈ B, m.degree = dB) (hne : dA ≠ dB) :
      Disjoint A B :=
    Finset.disjoint_left.mpr fun m hmA hmB ↦ hne ((hA m hmA).symm.trans (hB m hmB))
  have hsum0 : ∑ m ∈ S0, term m = c0OfMvPoly p := by simp [S0, term, c0OfMvPoly]
  have hsum1 : ∑ m ∈ S1, term m = dotProduct (c1OfMvPoly p) x := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by
      have hi := DFunLike.congr_fun h a
      simp [monom1, Finsupp.single_apply] at hi; exact hi.symm)]
    simp only [term, monom1_eval]
    simp only [c1OfMvPoly, monom1, dotProduct]
  have hsum2 : ∑ m ∈ S2, term m = dotProduct x (c2OfMvPoly p *ᵥ x) := by
    rw [Finset.sum_image]
    · rw [Finset.sum_sigma]; simp only [term, monom2_eval]
      have hquad : dotProduct x (c2OfMvPoly p *ᵥ x) =
          ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then p.coeff (monom2 i j) * (x i * x j) else 0 := by
        simp only [dotProduct, mulVec, c2OfMvPoly, monom2, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hquad]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp
    · rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
      obtain ⟨rfl, rfl⟩ := monom2_inj (Finset.mem_Ici.mp (Finset.mem_sigma.mp h1).2)
        (Finset.mem_Ici.mp (Finset.mem_sigma.mp h2).2) heq; rfl
  have hsum3 : ∑ m ∈ S3, term m = ∑ i : Fin n, ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j,
      c3OfMvPoly p i j k * (x i * x j * x k) := by
    rw [Finset.sum_image]
    · rw [Finset.sum_sigma]; simp_rw [Finset.sum_sigma]
      simp only [term, monom3_eval]
      simp only [c3OfMvPoly, monom3]
    · rintro ⟨i₁, j₁, k₁⟩ h1 ⟨i₂, j₂, k₂⟩ h2 heq
      have h1' := Finset.mem_sigma.mp (Finset.mem_sigma.mp h1).2
      have h2' := Finset.mem_sigma.mp (Finset.mem_sigma.mp h2).2
      obtain ⟨rfl, rfl, rfl⟩ := monom3_inj ⟨Finset.mem_Ici.mp h1'.1, Finset.mem_Ici.mp h1'.2⟩
        ⟨Finset.mem_Ici.mp h2'.1, Finset.mem_Ici.mp h2'.2⟩ heq; rfl
  have hsum4 : ∑ m ∈ S4, term m = ∑ i : Fin n, ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j,
      ∑ l ∈ Finset.Ici k, c4OfMvPoly p i j k l * (x i * x j * x k * x l) := by
    rw [Finset.sum_image]
    · rw [Finset.sum_sigma]; simp_rw [Finset.sum_sigma]
      simp only [term, monom4_eval]
      simp only [c4OfMvPoly, monom4]
    · rintro ⟨i₁, j₁, k₁, l₁⟩ h1 ⟨i₂, j₂, k₂, l₂⟩ h2 heq
      have h1a := Finset.mem_sigma.mp (Finset.mem_sigma.mp h1).2
      have h1b := Finset.mem_sigma.mp h1a.2
      have h2a := Finset.mem_sigma.mp (Finset.mem_sigma.mp h2).2
      have h2b := Finset.mem_sigma.mp h2a.2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := monom4_inj
        ⟨Finset.mem_Ici.mp h1a.1, Finset.mem_Ici.mp h1b.1, Finset.mem_Ici.mp h1b.2⟩
        ⟨Finset.mem_Ici.mp h2a.1, Finset.mem_Ici.mp h2b.1, Finset.mem_Ici.mp h2b.2⟩ heq; rfl
  let S : Finset (Fin n →₀ ℕ) := S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪ S4)))
  have hsub : p.support ⊆ S := by
    intro m hm
    rcases exists_monom_decomp_of_degree_le_four m ((Finset.le_sup hm).trans hp) with
      rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, rfl⟩ |
      ⟨i, j, k, l, hij, hjk, hkl, rfl⟩
    · simp only [S, Finset.mem_union]; left; exact Finset.mem_singleton_self 0
    · simp only [S, Finset.mem_union]; right; left
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · simp only [S, Finset.mem_union]; right; right; left
      exact Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_univ i, Finset.mem_Ici.mpr hij⟩, rfl⟩
    · simp only [S, Finset.mem_union]; right; right; right; left
      exact Finset.mem_image.mpr ⟨⟨i, j, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
        Finset.mem_sigma.mpr ⟨Finset.mem_Ici.mpr hij, Finset.mem_Ici.mpr hjk⟩⟩, rfl⟩
    · simp only [S, Finset.mem_union]; right; right; right; right
      exact Finset.mem_image.mpr ⟨⟨i, j, k, l⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
        Finset.mem_sigma.mpr ⟨Finset.mem_Ici.mpr hij, Finset.mem_sigma.mpr
          ⟨Finset.mem_Ici.mpr hjk, Finset.mem_Ici.mpr hkl⟩⟩⟩, rfl⟩
  have heval : MvPolynomial.eval x p = ∑ m ∈ S, term m := by
    rw [MvPolynomial.eval_eq']
    exact Finset.sum_subset hsub fun m _ hmNot ↦
      by simp [Finsupp.notMem_support_iff.mp hmNot]
  have hd34 : Disjoint S3 S4 := hdisj hdeg3 hdeg4 (by decide)
  have hd2 : Disjoint S2 (S3 ∪ S4) :=
    Finset.disjoint_union_right.mpr ⟨hdisj hdeg2 hdeg3 (by decide), hdisj hdeg2 hdeg4 (by decide)⟩
  have hd1 : Disjoint S1 (S2 ∪ (S3 ∪ S4)) :=
    Finset.disjoint_union_right.mpr ⟨hdisj hdeg1 hdeg2 (by decide),
      Finset.disjoint_union_right.mpr
        ⟨hdisj hdeg1 hdeg3 (by decide), hdisj hdeg1 hdeg4 (by decide)⟩⟩
  have hd0 : Disjoint S0 (S1 ∪ (S2 ∪ (S3 ∪ S4))) :=
    Finset.disjoint_union_right.mpr ⟨hdisj hdeg0 hdeg1 (by decide),
      Finset.disjoint_union_right.mpr ⟨hdisj hdeg0 hdeg2 (by decide),
        Finset.disjoint_union_right.mpr
          ⟨hdisj hdeg0 hdeg3 (by decide), hdisj hdeg0 hdeg4 (by decide)⟩⟩⟩
  rw [heval]; dsimp [S]
  rw [Finset.sum_union hd0, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd34,
    hsum0, hsum1, hsum2, hsum3, hsum4, poly4Eval_def, quadEval_def]; ring

/-! ### Existence of degree-4 SLC decompositions (Theorem 4 and Remark 2) -/

private noncomputable def symmTensor4Slice {n : ℕ} (c4 : Fin n → Fin n → Fin n → Fin n → ℝ)
    (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l ↦
    if j ≤ k ∧ k = l then c4 i j k k else if j ≤ k ∧ k < l then c4 i j k l / 2
    else if j ≤ l ∧ l < k then c4 i j l k / 2 else 0

private lemma symmTensor4Slice_isSymm {n : ℕ} (c4 : Fin n → Fin n → Fin n → Fin n → ℝ)
    (i j : Fin n) : (symmTensor4Slice c4 i j).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, symmTensor4Slice, Matrix.of_apply]
  rcases lt_trichotomy k l with hlt | rfl | hgt
  · by_cases hjk : j ≤ k <;> simp [hjk, hlt, hlt.ne, hlt.ne', hlt.asymm]
  · rfl
  · by_cases hjl : j ≤ l <;> simp [hjl, hgt, hgt.ne, hgt.ne', hgt.asymm]

private lemma dotProduct_symmTensor4Slice_mulVec {n : ℕ}
    (c4 : Fin n → Fin n → Fin n → Fin n → ℝ) (i j : Fin n) (x : Fin n → ℝ) :
    dotProduct x (symmTensor4Slice c4 i j *ᵥ x) =
      ∑ k ∈ Finset.Ici j, ∑ l ∈ Finset.Ici k, c4 i j k l * (x k * x l) := by
  have hoff : (∑ k : Fin n, ∑ l : Fin n,
      if k ≠ l then x k * (symmTensor4Slice c4 i j k l * x l) else 0) =
      ∑ k ∈ Finset.Ici j, ∑ l ∈ Finset.Ioi k, c4 i j k l * (x k * x l) := by
    have hsplit : ∀ k l : Fin n,
        (if k ≠ l then x k * (symmTensor4Slice c4 i j k l * x l) else 0) =
        (if j ≤ k ∧ k < l then (c4 i j k l / 2) * (x k * x l) else 0) +
        (if j ≤ l ∧ l < k then (c4 i j l k / 2) * (x l * x k) else 0) := by
      intro k l; rcases lt_trichotomy k l with hlt | rfl | hgt
      · by_cases hjk : j ≤ k
        · simp [symmTensor4Slice, hjk, hlt, hlt.ne, hlt.asymm]; ring
        · simp [symmTensor4Slice, hjk, hlt, hlt.ne, hlt.asymm]
      · simp
      · by_cases hjl : j ≤ l
        · simp [symmTensor4Slice, hjl, hgt, hgt.ne', hgt.asymm]; ring
        · simp [symmTensor4Slice, hjl, hgt, hgt.ne', hgt.asymm]
    simp_rw [hsplit, Finset.sum_add_distrib]; have hswap : (∑ k : Fin n, ∑ l : Fin n,
        if j ≤ l ∧ l < k then (c4 i j l k / 2) * (x l * x k) else 0) =
        ∑ k : Fin n, ∑ l : Fin n,
          if j ≤ k ∧ k < l then (c4 i j k l / 2) * (x k * x l) else 0 := Finset.sum_comm
    rw [hswap, ← two_mul]; have hfilt : (∑ k : Fin n, ∑ l : Fin n,
        if j ≤ k ∧ k < l then (c4 i j k l / 2) * (x k * x l) else 0) =
        ∑ k ∈ Finset.Ici j, ∑ l ∈ Finset.Ioi k, (c4 i j k l / 2) * (x k * x l) := by
      have ho : ∀ k : Fin n, (∑ l : Fin n,
          if j ≤ k ∧ k < l then (c4 i j k l / 2) * (x k * x l) else 0) =
          if j ≤ k then ∑ l ∈ Finset.Ioi k, (c4 i j k l / 2) * (x k * x l) else 0 := fun k ↦ by
        by_cases hjk : j ≤ k
        · simp only [hjk, true_and, ↓reduceIte, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext l; simp
        · simp [hjk]
      simp_rw [ho, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k; simp
    rw [hfilt, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hdecomp : dotProduct x (symmTensor4Slice c4 i j *ᵥ x) =
      (∑ k : Fin n, x k * (symmTensor4Slice c4 i j k k * x k)) + (∑ k : Fin n, ∑ l : Fin n,
        if k ≠ l then x k * (symmTensor4Slice c4 i j k l * x l) else 0) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; congr 1
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext l; simp [ne_comm]
  have hdiag : (∑ k : Fin n, x k * (symmTensor4Slice c4 i j k k * x k)) =
      ∑ k ∈ Finset.Ici j, c4 i j k k * (x k * x k) := by
    have hs : ∀ k : Fin n, x k * (symmTensor4Slice c4 i j k k * x k) =
        if j ≤ k then c4 i j k k * (x k * x k) else 0 := fun k ↦ by
      by_cases hjk : j ≤ k
      · simp [symmTensor4Slice, hjk]; ring
      · simp [symmTensor4Slice, hjk]
    simp_rw [hs, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k; simp
  rw [hdecomp, hdiag, hoff, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hins : insert k (Finset.Ioi k) = Finset.Ici k := by ext l; simp [le_iff_eq_or_lt]
  rw [← hins, Finset.sum_insert (by simp)]

private noncomputable def symmTensor3Slice {n : ℕ} (c3 : Fin n → Fin n → Fin n → ℝ)
    (i : Fin n) : Matrix (Fin n) (Fin n) ℝ := symmTensor4Slice (fun _ a b c ↦ c3 a b c) i i

private noncomputable def symmMat2 {n : ℕ} (c2 : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (c2 + c2ᵀ)

private lemma dotProduct_symmMat2_mulVec {n : ℕ} (c2 : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dotProduct x (symmMat2 c2 *ᵥ x) = dotProduct x (c2 *ᵥ x) := by
  have htr : dotProduct x (c2ᵀ *ᵥ x) = dotProduct x (c2 *ᵥ x) := by
    simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [symmMat2, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, htr, smul_eq_mul]
  ring

private lemma two_mul_sum_ici {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * (∑ i : Fin n, ∑ j ∈ Finset.Ici i, f i j) =
    (∑ i : Fin n, f i i) + ∑ i : Fin n, ∑ j : Fin n, f i j := by
  have hsplit : ∀ i : Fin n, (∑ j : Fin n, f i j) =
      f i i + (∑ j : Fin n, if i < j then f i j else 0) +
      (∑ j : Fin n, if j < i then f i j else 0) := fun i ↦ by
    have h1 : ∀ j : Fin n, f i j = (if j = i then f i i else 0) +
        (if i < j then f i j else 0) + (if j < i then f i j else 0) := fun j ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlt.ne h.symm),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hlt.asymm h)]; ring
      · simp
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hgt.ne h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hgt.asymm h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hgt)]; ring
    have hs : (∑ j : Fin n, f i j) = ∑ j : Fin n, ((if j = i then f i i else 0) +
        (if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
      Finset.sum_congr rfl fun j _ ↦ h1 j
    rw [hs, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp
  have hsymm : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hf j i]
  have hici : ∀ i : Fin n, (∑ j ∈ Finset.Ici i, f i j) =
      f i i + ∑ j : Fin n, if i < j then f i j else 0 := fun i ↦ by
    have hins : insert i (Finset.Ioi i) = Finset.Ici i := by ext j; simp [le_iff_eq_or_lt]
    rw [← hins, Finset.sum_insert (by simp), ← Finset.sum_filter]
    refine congrArg (f i i + ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl); ext j; simp
  simp_rw [hsplit, Finset.sum_add_distrib, hsymm, hici]
  simp only [Finset.sum_add_distrib]; ring

private lemma partition_of_unity_degree4_sum {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.Ici i, x i * x j) +
    (∑ i : Fin n, ∑ j : Fin n, (if i = j then (2 : ℝ) else 1) * (x i * (1 - x j))) +
    (∑ i : Fin n, ∑ j ∈ Finset.Ici i, (1 - x i) * (1 - x j)) +
    (∑ i : Fin n, x i) + (∑ i : Fin n, (1 - x i)) + 1 =
      (1 + (n : ℝ) + (n : ℝ) * ((n : ℝ) + 1) / 2) := by
  have hlin : (∑ i : Fin n, x i) + (∑ i : Fin n, (1 - x i)) = (n : ℝ) := by
    rw [← Finset.sum_add_distrib]; simp
  have hmid : 2 * (∑ i : Fin n, ∑ j : Fin n, (if i = j then (2 : ℝ) else 1) * (x i * (1 - x j))) =
      (∑ i : Fin n, 2 * (x i * (1 - x i))) +
      ∑ i : Fin n, ∑ j : Fin n, (x i * (1 - x j) + x j * (1 - x i)) := by
    have hs : ∀ i j : Fin n, 2 * ((if i = j then (2 : ℝ) else 1) * (x i * (1 - x j))) =
        (if i = j then 2 * (x i * (1 - x i)) else 0) + 2 * (x i * (1 - x j)) := fun i j ↦ by
      by_cases h : i = j
      · simp [h]; ring
      · simp [h]
    simp_rw [Finset.mul_sum, hs, Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by simp
    · have hswap : (∑ i : Fin n, ∑ j : Fin n, x j * (1 - x i)) =
          ∑ i : Fin n, ∑ j : Fin n, x i * (1 - x j) := Finset.sum_comm
      rw [hswap, ← two_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hquad2 : 2 * ((∑ i : Fin n, ∑ j ∈ Finset.Ici i, x i * x j) +
      (∑ i : Fin n, ∑ j : Fin n, (if i = j then (2 : ℝ) else 1) * (x i * (1 - x j))) +
      (∑ i : Fin n, ∑ j ∈ Finset.Ici i, (1 - x i) * (1 - x j))) =
      (n : ℝ) + (n : ℝ) * (n : ℝ) := by
    rw [mul_add, mul_add, two_mul_sum_ici _ (fun _ _ ↦ mul_comm _ _), hmid,
      two_mul_sum_ici _ (fun _ _ ↦ mul_comm _ _)]
    have hd : (∑ i : Fin n, x i * x i) + (∑ i : Fin n, 2 * (x i * (1 - x i))) +
        (∑ i : Fin n, (1 - x i) * (1 - x i)) = (n : ℝ) := by
      simp only [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin n, x i * x i + 2 * (x i * (1 - x i)) + (1 - x i) * (1 - x i) = 1 :=
        fun _ ↦ by ring
      simp [h1]
    have hsq : (∑ i : Fin n, ∑ j : Fin n, x i * x j) +
        (∑ i : Fin n, ∑ j : Fin n, (x i * (1 - x j) + x j * (1 - x i))) +
        (∑ i : Fin n, ∑ j : Fin n, (1 - x i) * (1 - x j)) = (n : ℝ) * (n : ℝ) := by
      simp only [← Finset.sum_add_distrib]
      have h1 : ∀ i j : Fin n,
          x i * x j + (x i * (1 - x j) + x j * (1 - x i)) + (1 - x i) * (1 - x j) = 1 :=
        fun _ _ ↦ by ring
      simp [h1]
    linarith
  have hhalf : (n : ℝ) * ((n : ℝ) + 1) / 2 = ((n : ℝ) + (n : ℝ) * (n : ℝ)) / 2 := by ring
  linarith

private lemma le_fold_max {α : Type*} (s : Finset α) (f : α → ℝ)
    {a : α} (ha : a ∈ s) : f a ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty _ ha)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]; rcases Finset.mem_insert.mp ha with rfl | hms
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hms)

/-- **Theorem 4 (`\label{thm:exist_degree4}`)**: Every degree-4 polynomial
`poly4Eval c4 c3 c2 c1 c0` on $\mathbb{R}^n$ admits a sum-of-linear-times-convex (SLC)
decomposition using the quadratic multipliers $x_i x_j$, $x_i(1-x_j)$, $(1-x_i)(1-x_j)$, linear
multipliers $x_i, 1-x_i$, and constant multiplier $1$, with positive semidefinite Hessian matrices
and convex quadratic factors `quadEval`. -/
theorem exists_slc_decomp_degree4 {n : ℕ} (c4 : Fin n → Fin n → Fin n → Fin n → ℝ)
    (c3 : Fin n → Fin n → Fin n → ℝ) (c2 : Matrix (Fin n) (Fin n) ℝ) (c1 : Fin n → ℝ) (c0 : ℝ) :
    ∃ (Pij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (rij : Fin n → Fin n → Fin n → ℝ) (wij : Fin n → Fin n → ℝ)
      (Qij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (fij : Fin n → Fin n → Fin n → ℝ) (gij : Fin n → Fin n → ℝ)
      (Tij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (hij : Fin n → Fin n → Fin n → ℝ) (sij : Fin n → Fin n → ℝ)
      (Pi : Fin n → Matrix (Fin n) (Fin n) ℝ) (ri : Fin n → Fin n → ℝ) (wi : Fin n → ℝ)
      (Qi : Fin n → Matrix (Fin n) (Fin n) ℝ) (fi : Fin n → Fin n → ℝ) (gi : Fin n → ℝ)
      (P' : Matrix (Fin n) (Fin n) ℝ) (r' : Fin n → ℝ) (w' : ℝ), (∀ i j, i ≤ j →
        (Pij i j).PosSemidef ∧ ConvexOn ℝ Set.univ (quadEval (Pij i j) (rij i j) (wij i j))) ∧
      (∀ i j,
        (Qij i j).PosSemidef ∧ ConvexOn ℝ Set.univ (quadEval (Qij i j) (fij i j) (gij i j))) ∧
      (∀ i j, i ≤ j →
        (Tij i j).PosSemidef ∧ ConvexOn ℝ Set.univ (quadEval (Tij i j) (hij i j) (sij i j))) ∧
      (∀ i, (Pi i).PosSemidef ∧ ConvexOn ℝ Set.univ (quadEval (Pi i) (ri i) (wi i))) ∧
      (∀ i, (Qi i).PosSemidef ∧ ConvexOn ℝ Set.univ (quadEval (Qi i) (fi i) (gi i))) ∧
      (P'.PosSemidef ∧ ConvexOn ℝ Set.univ (quadEval P' r' w')) ∧ ∀ x : Fin n → ℝ,
        (∑ i : Fin n, ∑ j ∈ Finset.Ici i, x i * x j * quadEval (Pij i j) (rij i j) (wij i j) x) +
        (∑ i : Fin n, ∑ j : Fin n, x i * (1 - x j) * quadEval (Qij i j) (fij i j) (gij i j) x) +
        (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
          (1 - x i) * (1 - x j) * quadEval (Tij i j) (hij i j) (sij i j) x) +
        (∑ i : Fin n, x i * quadEval (Pi i) (ri i) (wi i) x) +
        (∑ i : Fin n, (1 - x i) * quadEval (Qi i) (fi i) (gi i) x) +
        quadEval P' r' w' x = poly4Eval c4 c3 c2 c1 c0 x := by
  let α4 : ℝ := (Finset.univ : Finset (Fin n × Fin n)).fold max 0
    fun p ↦ gershgorinShift (symmTensor4Slice c4 p.1 p.2)
  let α3 : ℝ := (Finset.univ : Finset (Fin n)).fold max 0
    fun i ↦ gershgorinShift (symmTensor3Slice c3 i)
  let α : ℝ := max (max α4 α3) (gershgorinShift (symmMat2 c2))
  have hα_nonneg : 0 ≤ α :=
    (zero_le_gershgorinShift (symmMat2 c2)).trans (le_max_right (max α4 α3) _)
  have hα4_le : ∀ i j : Fin n, gershgorinShift (symmTensor4Slice c4 i j) ≤ α := fun i j ↦
    (le_fold_max Finset.univ
      (fun p : Fin n × Fin n ↦ gershgorinShift (symmTensor4Slice c4 p.1 p.2))
      (Finset.mem_univ (i, j))).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hα3_le : ∀ i : Fin n, gershgorinShift (symmTensor3Slice c3 i) ≤ α := fun i ↦
    (le_fold_max Finset.univ (fun k : Fin n ↦ gershgorinShift (symmTensor3Slice c3 k))
      (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_left _ _))
  let coeff : ℝ := (1 + (n : ℝ) + (n : ℝ) * ((n : ℝ) + 1) / 2) * α
  let P4ij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ := fun i j ↦ symmTensor4Slice c4 i j + α • 1
  let Q4ij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ :=
    fun i j ↦ (if i = j then 2 * α else α) • 1
  let T4ij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ := fun _ _ ↦ α • 1
  let P3i : Fin n → Matrix (Fin n) (Fin n) ℝ := fun i ↦ symmTensor3Slice c3 i + α • 1
  let r3i : Fin n → Fin n → ℝ := fun i ↦ -(coeff • Pi.single i 1)
  let Q3i : Fin n → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ α • 1
  let P' : Matrix (Fin n) (Fin n) ℝ := symmMat2 c2 + α • 1
  refine ⟨P4ij, 0, 0, Q4ij, 0, 0, T4ij, 0, 0, P3i, r3i, 0, Q3i, 0, 0, P', c1, c0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j _
    have hpsd := posSemidef_add_smul_one_of_gershgorinShift_le
      (symmTensor4Slice_isSymm c4 i j) (hα4_le i j)
    exact ⟨hpsd, convexOn_quadEval_of_posSemidef hpsd 0 0⟩
  · intro i j
    have hpsd : (Q4ij i j).PosSemidef := by
      dsimp [Q4ij]; split_ifs <;> exact Matrix.PosSemidef.one.smul (by positivity)
    exact ⟨hpsd, convexOn_quadEval_of_posSemidef hpsd 0 0⟩
  · intro i j _; exact ⟨Matrix.PosSemidef.one.smul hα_nonneg,
      convexOn_quadEval_of_posSemidef (Matrix.PosSemidef.one.smul hα_nonneg) 0 0⟩
  · intro i
    have hpsd := posSemidef_add_smul_one_of_gershgorinShift_le
      (symmTensor4Slice_isSymm (n := n) (fun _ a b c ↦ c3 a b c) i i) (hα3_le i)
    exact ⟨hpsd, convexOn_quadEval_of_posSemidef hpsd (r3i i) 0⟩
  · intro i; exact ⟨Matrix.PosSemidef.one.smul hα_nonneg,
      convexOn_quadEval_of_posSemidef (Matrix.PosSemidef.one.smul hα_nonneg) 0 0⟩
  · have hsymm : (symmMat2 c2).IsSymm := Matrix.IsSymm.ext fun i j ↦ by simp [symmMat2]; ring
    have hpsd := posSemidef_add_smul_one_of_gershgorinShift_le hsymm
      (le_max_right (max α4 α3) (gershgorinShift (symmMat2 c2)))
    exact ⟨hpsd, convexOn_quadEval_of_posSemidef hpsd c1 c0⟩
  · intro x
    have hPij_eval : ∀ i j : Fin n, quadEval (P4ij i j) 0 0 x =
        dotProduct x (symmTensor4Slice c4 i j *ᵥ x) + α * quadNormSq x := fun i j ↦ by
      dsimp [P4ij]; rw [← add_zero (0 : Fin n → ℝ), ← add_zero (0 : ℝ), quadEval_add]
      rw [quadEval_def, quadEval_def, quadNormSq_def]
      simp [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hQij_eval : ∀ i j : Fin n, quadEval (Q4ij i j) 0 0 x =
        (if i = j then (2 : ℝ) else 1) * (α * quadNormSq x) := fun i j ↦ by
      dsimp [Q4ij]; rw [quadEval_def, quadNormSq_def]
      split_ifs
      · simp [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
      · simp [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hTij_eval : ∀ i j : Fin n, quadEval (T4ij i j) 0 0 x = α * quadNormSq x := fun i j ↦ by
      dsimp [T4ij]; rw [quadEval_def, quadNormSq_def]
      simp [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hPi_eval : ∀ i : Fin n, quadEval (P3i i) (r3i i) 0 x =
        dotProduct x (symmTensor3Slice c3 i *ᵥ x) + α * quadNormSq x - coeff * x i := fun i ↦ by
      have h1 : quadEval (symmTensor3Slice c3 i + α • 1) (-(coeff • Pi.single i 1)) 0 x =
          quadEval (symmTensor3Slice c3 i) 0 0 x +
          quadEval (α • 1) (-(coeff • Pi.single i 1)) 0 x := by
        simpa using quadEval_add (symmTensor3Slice c3 i) (α • 1) 0
          (-(coeff • Pi.single i 1)) 0 0 x
      dsimp [P3i, r3i]; rw [h1, quadEval_diag_shift_eq, quadEval_def]
      simp only [zero_dotProduct, add_zero]; ring
    have hQi_eval : ∀ i : Fin n, quadEval (Q3i i) 0 0 x = α * quadNormSq x := fun i ↦ by
      dsimp [Q3i]; rw [quadEval_def, quadNormSq_def]
      simp [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hP'_eval : quadEval P' c1 c0 x = quadEval c2 c1 c0 x + α * quadNormSq x := by
      have h1 : quadEval (symmMat2 c2 + α • 1) c1 c0 x =
          quadEval (symmMat2 c2) c1 c0 x + quadEval (α • 1) 0 0 x := by
        simpa using quadEval_add (symmMat2 c2) (α • 1) c1 0 c0 0 x
      have hdiag : quadEval (α • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 x = α * quadNormSq x := by
        rw [quadEval_def, quadNormSq_def]; simp [smul_mulVec, dotProduct_smul, smul_eq_mul]
      dsimp [P']; rw [h1, hdiag, quadEval_def (symmMat2 c2),
        dotProduct_symmMat2_mulVec, ← quadEval_def c2]
    have h3slice : ∀ i : Fin n, dotProduct x (symmTensor3Slice c3 i *ᵥ x) =
        ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j, c3 i j k * (x j * x k) := fun i ↦ by
      simpa [symmTensor3Slice] using
        dotProduct_symmTensor4Slice_mulVec (fun _ a b c ↦ c3 a b c) i i x
    have hcancel : (∑ i : Fin n, x i * (α * quadNormSq x - coeff * x i)) =
        (∑ i : Fin n, x i) * (α * quadNormSq x) - coeff * quadNormSq x := by
      have h2 : (∑ i : Fin n, x i * (coeff * x i)) = coeff * quadNormSq x := by
        rw [quadNormSq_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h2]
    simp only [Pi.zero_apply]
    simp_rw [hPij_eval, hQij_eval, hTij_eval, hPi_eval, hQi_eval, hP'_eval,
      dotProduct_symmTensor4Slice_mulVec, h3slice]
    have hs1 : (∑ i : Fin n, ∑ j ∈ Finset.Ici i, x i * x j *
          ((∑ k ∈ Finset.Ici j, ∑ l ∈ Finset.Ici k, c4 i j k l * (x k * x l)) +
            α * quadNormSq x)) =
        (∑ i : Fin n, ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j, ∑ l ∈ Finset.Ici k,
          c4 i j k l * (x i * x j * x k * x l)) +
        (∑ i : Fin n, ∑ j ∈ Finset.Ici i, x i * x j) * (α * quadNormSq x) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hs2 : (∑ i : Fin n, ∑ j : Fin n, x i * (1 - x j) *
          ((if i = j then (2 : ℝ) else 1) * (α * quadNormSq x))) =
        (∑ i : Fin n, ∑ j : Fin n, (if i = j then (2 : ℝ) else 1) * (x i * (1 - x j))) *
          (α * quadNormSq x) := by
      have hre : ∀ i j : Fin n,
          x i * (1 - x j) * ((if i = j then (2 : ℝ) else 1) * (α * quadNormSq x)) =
          ((if i = j then (2 : ℝ) else 1) * (x i * (1 - x j))) * (α * quadNormSq x) :=
        fun _ _ ↦ by ring
      simp_rw [hre, ← Finset.sum_mul]
    have hs3 : (∑ i : Fin n, ∑ j ∈ Finset.Ici i, (1 - x i) * (1 - x j) * (α * quadNormSq x)) =
        (∑ i : Fin n, ∑ j ∈ Finset.Ici i, (1 - x i) * (1 - x j)) * (α * quadNormSq x) := by
      simp only [← Finset.sum_mul]
    have hs4 : (∑ i : Fin n, x i *
          ((∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j, c3 i j k * (x j * x k)) +
            α * quadNormSq x - coeff * x i)) =
        (∑ i : Fin n, ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j, c3 i j k * (x i * x j * x k)) +
        (∑ i : Fin n, x i) * (α * quadNormSq x) - coeff * quadNormSq x := by
      have hre : ∀ i : Fin n, x i * ((∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j,
            c3 i j k * (x j * x k)) + α * quadNormSq x - coeff * x i) =
          x i * (∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j, c3 i j k * (x j * x k)) +
          x i * (α * quadNormSq x - coeff * x i) := fun _ ↦ by ring
      have h1 : (∑ i : Fin n, x i * ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j,
            c3 i j k * (x j * x k)) =
          ∑ i : Fin n, ∑ j ∈ Finset.Ici i, ∑ k ∈ Finset.Ici j, c3 i j k * (x i * x j * x k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hre, Finset.sum_add_distrib, h1, hcancel]; ring
    have hs5 : (∑ i : Fin n, (1 - x i) * (α * quadNormSq x)) =
        (∑ i : Fin n, (1 - x i)) * (α * quadNormSq x) := by simp only [← Finset.sum_mul]
    rw [hs1, hs2, hs3, hs4, hs5, poly4Eval_def]; have hpou := partition_of_unity_degree4_sum x
    have hcoeff_eq : ((∑ i : Fin n, ∑ j ∈ Finset.Ici i, x i * x j) +
         (∑ i : Fin n, ∑ j : Fin n, (if i = j then (2 : ℝ) else 1) * (x i * (1 - x j))) +
         (∑ i : Fin n, ∑ j ∈ Finset.Ici i, (1 - x i) * (1 - x j)) +
         (∑ i : Fin n, x i) + (∑ i : Fin n, (1 - x i)) + 1) * (α * quadNormSq x) -
        coeff * quadNormSq x = 0 := by rw [hpou]; dsimp [coeff]; ring
    linarith

/-- Corollary of Theorem 4 for `MvPolynomial (Fin n) ℝ` of total degree at most `4`. -/
theorem exists_slc_decomp_mvPolynomial_degree4 {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ 4) :
    ∃ (Pij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (rij : Fin n → Fin n → Fin n → ℝ) (wij : Fin n → Fin n → ℝ)
      (Qij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (fij : Fin n → Fin n → Fin n → ℝ) (gij : Fin n → Fin n → ℝ)
      (Tij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (hij : Fin n → Fin n → Fin n → ℝ) (sij : Fin n → Fin n → ℝ)
      (Pi : Fin n → Matrix (Fin n) (Fin n) ℝ) (ri : Fin n → Fin n → ℝ) (wi : Fin n → ℝ)
      (Qi : Fin n → Matrix (Fin n) (Fin n) ℝ) (fi : Fin n → Fin n → ℝ) (gi : Fin n → ℝ)
      (P' : Matrix (Fin n) (Fin n) ℝ) (r' : Fin n → ℝ) (w' : ℝ),
      (∀ i j, i ≤ j → ConvexOn ℝ Set.univ (quadEval (Pij i j) (rij i j) (wij i j))) ∧
      (∀ i j, ConvexOn ℝ Set.univ (quadEval (Qij i j) (fij i j) (gij i j))) ∧
      (∀ i j, i ≤ j → ConvexOn ℝ Set.univ (quadEval (Tij i j) (hij i j) (sij i j))) ∧
      (∀ i, ConvexOn ℝ Set.univ (quadEval (Pi i) (ri i) (wi i))) ∧
      (∀ i, ConvexOn ℝ Set.univ (quadEval (Qi i) (fi i) (gi i))) ∧
      ConvexOn ℝ Set.univ (quadEval P' r' w') ∧ ∀ x : Fin n → ℝ,
        (∑ i : Fin n, ∑ j ∈ Finset.Ici i, x i * x j * quadEval (Pij i j) (rij i j) (wij i j) x) +
        (∑ i : Fin n, ∑ j : Fin n, x i * (1 - x j) * quadEval (Qij i j) (fij i j) (gij i j) x) +
        (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
          (1 - x i) * (1 - x j) * quadEval (Tij i j) (hij i j) (sij i j) x) +
        (∑ i : Fin n, x i * quadEval (Pi i) (ri i) (wi i) x) +
        (∑ i : Fin n, (1 - x i) * quadEval (Qi i) (fi i) (gi i) x) +
        quadEval P' r' w' x = MvPolynomial.eval x p := by
  obtain ⟨Pij, rij, wij, Qij, fij, gij, Tij, hij, sij, Pi, ri, wi, Qi, fi, gi, P', r', w',
    hPij, hQij, hTij, hPi, hQi, hP', heq⟩ :=
    exists_slc_decomp_degree4 (c4OfMvPoly p) (c3OfMvPoly p) (c2OfMvPoly p)
      (c1OfMvPoly p) (c0OfMvPoly p)
  exact ⟨Pij, rij, wij, Qij, fij, gij, Tij, hij, sij, Pi, ri, wi, Qi, fi, gi, P', r', w',
    fun i j h ↦ (hPij i j h).2, fun i j ↦ (hQij i j).2, fun i j h ↦ (hTij i j h).2,
    fun i ↦ (hPi i).2, fun i ↦ (hQi i).2, hP'.2,
    fun x ↦ (heq x).trans (poly4Eval_of_mvPolynomial p hp x)⟩

private lemma posSemidef_ite {n : ℕ} (P : Prop) [Decidable P]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) : (if P then M else 0).PosSemidef := by
  split_ifs
  · exact hM
  · exact Matrix.PosSemidef.zero

private lemma quadEval_ite {n : ℕ} (P : Prop) [Decidable P]
    (M : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (w : ℝ) (x : Fin n → ℝ) :
    quadEval (if P then M else 0) (if P then r else 0) (if P then w else 0) x =
      if P then quadEval M r w x else 0 := by
  split_ifs
  · rfl
  · simp only [quadEval_zero]

private lemma sum_ici_diag_ite {n : ℕ} (i0 : Fin n) (a : ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.Ici i, if i = i0 ∧ j = i0 then a else 0) = a := by
  rw [Finset.sum_eq_single i0] <;> simp_all

private lemma sum_ici_col_plus_row_strict {n : ℕ} (i0 : Fin n) (g : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.Ici i, if j = i0 then g i else 0) +
    (∑ i : Fin n, ∑ j ∈ Finset.Ici i, if i = i0 ∧ i < j then g j else 0) = ∑ i : Fin n, g i := by
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.Ici i, if j = i0 then g i else 0) =
      ∑ i : Fin n, if i ≤ i0 then g i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hle : i ≤ i0
    · simp only [hle, ↓reduceIte]; rw [Finset.sum_eq_single i0]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi0; exact False.elim (hi0 (Finset.mem_Ici.mpr hle))
    · simp only [hle, ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by
        simp [show j ≠ i0 from fun h ↦ hle (h ▸ Finset.mem_Ici.mp hj)]
  have h2 : (∑ i : Fin n, ∑ j ∈ Finset.Ici i, if i = i0 ∧ i < j then g j else 0) =
      ∑ j : Fin n, if i0 < j then g j else 0 := by
    rw [Finset.sum_eq_single i0]
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici i0))]
      · refine Finset.sum_congr rfl fun j _ ↦ by simp
      · intro j _ hjNot
        simp [show ¬ i0 < j from fun hlt ↦ hjNot (Finset.mem_Ici.mpr hlt.le)]
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro hi; exact False.elim (hi (Finset.mem_univ i0))
  rw [h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hle : i ≤ i0 <;> simp [hle, not_lt.mpr, not_le.mp]

private lemma sum_ici_quad_absorb {n : ℕ} (i0 : Fin n) (u : Fin n → ℝ)
    (P0 : Matrix (Fin n) (Fin n) ℝ) (r0 : Fin n → ℝ) (w0 : ℝ)
    (P1 : Fin n → Matrix (Fin n) (Fin n) ℝ) (r1 : Fin n → Fin n → ℝ) (w1 : Fin n → ℝ)
    (x : Fin n → ℝ) : (∑ i : Fin n, ∑ j ∈ Finset.Ici i, u i * u j *
      quadEval ((if i = i0 ∧ j = i0 then P0 else 0) +
          (if j = i0 then P1 i else 0) + (if i = i0 ∧ i < j then P1 j else 0))
        ((if i = i0 ∧ j = i0 then r0 else 0) +
          (if j = i0 then r1 i else 0) + (if i = i0 ∧ i < j then r1 j else 0))
        ((if i = i0 ∧ j = i0 then w0 else 0) +
          (if j = i0 then w1 i else 0) + (if i = i0 ∧ i < j then w1 j else 0)) x) =
    u i0 * u i0 * quadEval P0 r0 w0 x +
      ∑ i : Fin n, u i * u i0 * quadEval (P1 i) (r1 i) (w1 i) x := by
  have hterm : ∀ i j : Fin n, u i * u j * quadEval ((if i = i0 ∧ j = i0 then P0 else 0) +
          (if j = i0 then P1 i else 0) + (if i = i0 ∧ i < j then P1 j else 0))
        ((if i = i0 ∧ j = i0 then r0 else 0) +
          (if j = i0 then r1 i else 0) + (if i = i0 ∧ i < j then r1 j else 0))
        ((if i = i0 ∧ j = i0 then w0 else 0) +
          (if j = i0 then w1 i else 0) + (if i = i0 ∧ i < j then w1 j else 0)) x =
      (if i = i0 ∧ j = i0 then u i0 * u i0 * quadEval P0 r0 w0 x else 0) +
      (if j = i0 then u i * u i0 * quadEval (P1 i) (r1 i) (w1 i) x else 0) +
      (if i = i0 ∧ i < j then u j * u i0 * quadEval (P1 j) (r1 j) (w1 j) x else 0) := by
    intro i j
    rw [quadEval_add, quadEval_add, quadEval_ite, quadEval_ite, quadEval_ite, mul_add, mul_add]
    congr 1
    · congr 1
      · split_ifs with h <;> simp [h]
      · split_ifs with h <;> simp [h]
    · split_ifs with h
      · rw [h.1]; ring
      · simp
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_ici_diag_ite, add_assoc, sum_ici_col_plus_row_strict]

/-- **Remark 2 (`RPT_paper1.tex`, lines 411–413)**: For `1 ≤ n`, every degree-4 polynomial admits
an SLC decomposition using only the quadratic multipliers $x_i x_j$, $x_i(1-x_j)$, and
$(1-x_i)(1-x_j)$. -/
theorem exists_slc_decomp_degree4_quadratic_only {n : ℕ} (hn : 1 ≤ n)
    (c4 : Fin n → Fin n → Fin n → Fin n → ℝ)
    (c3 : Fin n → Fin n → Fin n → ℝ) (c2 : Matrix (Fin n) (Fin n) ℝ) (c1 : Fin n → ℝ) (c0 : ℝ) :
    ∃ (Pij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (rij : Fin n → Fin n → Fin n → ℝ) (wij : Fin n → Fin n → ℝ)
      (Qij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (fij : Fin n → Fin n → Fin n → ℝ) (gij : Fin n → Fin n → ℝ)
      (Tij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (hij : Fin n → Fin n → Fin n → ℝ) (sij : Fin n → Fin n → ℝ),
      (∀ i j, i ≤ j → ConvexOn ℝ Set.univ (quadEval (Pij i j) (rij i j) (wij i j))) ∧
      (∀ i j, ConvexOn ℝ Set.univ (quadEval (Qij i j) (fij i j) (gij i j))) ∧
      (∀ i j, i ≤ j → ConvexOn ℝ Set.univ (quadEval (Tij i j) (hij i j) (sij i j))) ∧
      ∀ x : Fin n → ℝ,
        (∑ i : Fin n, ∑ j ∈ Finset.Ici i, x i * x j * quadEval (Pij i j) (rij i j) (wij i j) x) +
        (∑ i : Fin n, ∑ j : Fin n, x i * (1 - x j) * quadEval (Qij i j) (fij i j) (gij i j) x) +
        (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
          (1 - x i) * (1 - x j) * quadEval (Tij i j) (hij i j) (sij i j) x) =
          poly4Eval c4 c3 c2 c1 c0 x := by
  classical
  obtain ⟨Pij, rij, wij, Qij, fij, gij, Tij, hij, sij, P3i, ri, wi, Q3i, fi, gi, P', r', w',
    hPij, hQij, hTij, hPi, hQi, hP', heq⟩ := exists_slc_decomp_degree4 c4 c3 c2 c1 c0
  let i0 : Fin n := ⟨0, hn⟩; let addP (i j : Fin n) := (if i = i0 ∧ j = i0 then P' else 0) +
    (if j = i0 then P3i i else 0) + (if i = i0 ∧ i < j then P3i j else 0)
  let addr (i j : Fin n) := (if i = i0 ∧ j = i0 then r' else 0) +
    (if j = i0 then ri i else 0) + (if i = i0 ∧ i < j then ri j else 0)
  let addw (i j : Fin n) := (if i = i0 ∧ j = i0 then w' else 0) +
    (if j = i0 then wi i else 0) + (if i = i0 ∧ i < j then wi j else 0)
  let addQ (i j : Fin n) := (if i = i0 ∧ j = i0 then (2 : ℝ) • P' else 0) +
    (if j = i0 then P3i i else 0) + (if i = i0 then Q3i j else 0)
  let addf (i j : Fin n) := (if i = i0 ∧ j = i0 then (2 : ℝ) • r' else 0) +
    (if j = i0 then ri i else 0) + (if i = i0 then fi j else 0)
  let addg (i j : Fin n) := (if i = i0 ∧ j = i0 then 2 * w' else 0) +
    (if j = i0 then wi i else 0) + (if i = i0 then gi j else 0)
  let addT (i j : Fin n) := (if i = i0 ∧ j = i0 then P' else 0) +
    (if j = i0 then Q3i i else 0) + (if i = i0 ∧ i < j then Q3i j else 0)
  let addh (i j : Fin n) := (if i = i0 ∧ j = i0 then r' else 0) +
    (if j = i0 then fi i else 0) + (if i = i0 ∧ i < j then fi j else 0)
  let adds (i j : Fin n) := (if i = i0 ∧ j = i0 then w' else 0) +
    (if j = i0 then gi i else 0) + (if i = i0 ∧ i < j then gi j else 0)
  refine ⟨fun i j ↦ Pij i j + addP i j, fun i j ↦ rij i j + addr i j,
    fun i j ↦ wij i j + addw i j, fun i j ↦ Qij i j + addQ i j,
    fun i j ↦ fij i j + addf i j, fun i j ↦ gij i j + addg i j,
    fun i j ↦ Tij i j + addT i j, fun i j ↦ hij i j + addh i j,
    fun i j ↦ sij i j + adds i j,
    fun i j h ↦ convexOn_quadEval_of_posSemidef ((hPij i j h).1.add
      ((posSemidef_ite _ hP'.1).add (posSemidef_ite _ (hPi i).1) |>.add
        (posSemidef_ite _ (hPi j).1))) _ _,
    fun i j ↦ convexOn_quadEval_of_posSemidef ((hQij i j).1.add
      ((posSemidef_ite _ (hP'.1.smul (by norm_num))).add (posSemidef_ite _ (hPi i).1) |>.add
        (posSemidef_ite _ (hQi j).1))) _ _,
    fun i j h ↦ convexOn_quadEval_of_posSemidef ((hTij i j h).1.add
      ((posSemidef_ite _ hP'.1).add (posSemidef_ite _ (hQi i).1) |>.add
        (posSemidef_ite _ (hQi j).1))) _ _,
    fun x ↦ ?_⟩
  have hP_sum := sum_ici_quad_absorb i0 x P' r' w' P3i ri wi x
  have hT_sum := sum_ici_quad_absorb i0 (fun i ↦ 1 - x i) P' r' w' Q3i fi gi x
  have hQ_sum : (∑ i : Fin n, ∑ j : Fin n,
      x i * (1 - x j) * quadEval (addQ i j) (addf i j) (addg i j) x) =
      2 * (x i0 * (1 - x i0)) * quadEval P' r' w' x +
      (∑ i : Fin n, x i * (1 - x i0) * quadEval (P3i i) (ri i) (wi i) x) +
      (∑ j : Fin n, x i0 * (1 - x j) * quadEval (Q3i j) (fi j) (gi j) x) := by
    have hterm : ∀ i j : Fin n, x i * (1 - x j) * quadEval (addQ i j) (addf i j) (addg i j) x =
        (if i = i0 ∧ j = i0 then 2 * (x i0 * (1 - x i0)) * quadEval P' r' w' x else 0) +
        (if j = i0 then x i * (1 - x i0) * quadEval (P3i i) (ri i) (wi i) x else 0) +
        (if i = i0 then x i0 * (1 - x j) * quadEval (Q3i j) (fi j) (gi j) x else 0) := by
      intro i j; dsimp [addQ, addf, addg]
      rw [quadEval_add, quadEval_add, quadEval_ite, quadEval_ite, quadEval_ite, mul_add, mul_add]
      congr 1
      · congr 1
        · split_ifs with h
          · rw [h.1, h.2, quadEval_smul]; ring
          · simp
        · split_ifs with h <;> simp [h]
      · split_ifs with h <;> simp [h]
    simp_rw [hterm, Finset.sum_add_distrib]; have hsA : (∑ i : Fin n, ∑ j : Fin n,
        if i = i0 ∧ j = i0 then 2 * (x i0 * (1 - x i0)) * quadEval P' r' w' x else 0) =
        2 * (x i0 * (1 - x i0)) * quadEval P' r' w' x := by
      rw [Finset.sum_eq_single i0] <;> simp_all
    have hsB : (∑ i : Fin n, ∑ j : Fin n,
        if j = i0 then x i * (1 - x i0) * quadEval (P3i i) (ri i) (wi i) x else 0) =
        ∑ i : Fin n, x i * (1 - x i0) * quadEval (P3i i) (ri i) (wi i) x :=
      Finset.sum_congr rfl fun _ _ ↦ by simp
    have hsC : (∑ i : Fin n, ∑ j : Fin n,
        if i = i0 then x i0 * (1 - x j) * quadEval (Q3i j) (fi j) (gi j) x else 0) =
        ∑ j : Fin n, x i0 * (1 - x j) * quadEval (Q3i j) (fi j) (gi j) x := by
      rw [Finset.sum_eq_single i0] <;> simp_all
    linarith
  have hsplit_all : (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        x i * x j * quadEval (Pij i j + addP i j) (rij i j + addr i j) (wij i j + addw i j) x) +
      (∑ i : Fin n, ∑ j : Fin n, x i * (1 - x j) *
        quadEval (Qij i j + addQ i j) (fij i j + addf i j) (gij i j + addg i j) x) +
      (∑ i : Fin n, ∑ j ∈ Finset.Ici i, (1 - x i) * (1 - x j) *
        quadEval (Tij i j + addT i j) (hij i j + addh i j) (sij i j + adds i j) x) =
      ((∑ i : Fin n, ∑ j ∈ Finset.Ici i, x i * x j * quadEval (Pij i j) (rij i j) (wij i j) x) +
       (∑ i : Fin n, ∑ j : Fin n, x i * (1 - x j) * quadEval (Qij i j) (fij i j) (gij i j) x) +
       (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
         (1 - x i) * (1 - x j) * quadEval (Tij i j) (hij i j) (sij i j) x)) +
      ((∑ i : Fin n, ∑ j ∈ Finset.Ici i,
          x i * x j * quadEval (addP i j) (addr i j) (addw i j) x) +
       (∑ i : Fin n, ∑ j : Fin n, x i * (1 - x j) * quadEval (addQ i j) (addf i j) (addg i j) x) +
       (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
         (1 - x i) * (1 - x j) * quadEval (addT i j) (addh i j) (adds i j) x)) := by
    simp only [quadEval_add, mul_add, Finset.sum_add_distrib]; ring
  have hp_id : (∑ i : Fin n, x i * x i0 * quadEval (P3i i) (ri i) (wi i) x) +
      (∑ i : Fin n, x i * (1 - x i0) * quadEval (P3i i) (ri i) (wi i) x) =
      ∑ i : Fin n, x i * quadEval (P3i i) (ri i) (wi i) x := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hq_id : (∑ j : Fin n, x i0 * (1 - x j) * quadEval (Q3i j) (fi j) (gi j) x) +
      (∑ i : Fin n, (1 - x i) * (1 - x i0) * quadEval (Q3i i) (fi i) (gi i) x) =
      ∑ j : Fin n, (1 - x j) * quadEval (Q3i j) (fi j) (gi j) x := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb_id : x i0 * x i0 * quadEval P' r' w' x + 2 * (x i0 * (1 - x i0)) * quadEval P' r' w' x +
      (1 - x i0) * (1 - x i0) * quadEval P' r' w' x = quadEval P' r' w' x := by ring
  linarith [heq x]

end Papers.arxiv_2507_02120
