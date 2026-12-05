module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdenebayar Bayarmagnai, Fatemeh Mohammadi,
   Rémi Prébet, "Beyond Affine Loops: A Geometric Approach to Program Synthesis",
   arXiv:2505.00620 (v1), https://arxiv.org/abs/2505.00620v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Papers.arxiv_2505_00620.MotivatingExample

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimal Prime Decomposition, Rational Loop Families, and Infinitude of Solutions

This module formalizes the five-component minimal prime and zero-locus decomposition of the
synthesis ideal $\langle P_1, P_2, P_3, P_4 \rangle \subseteq \mathbb{Q}[y_1, \dots, y_5]$, the
emptiness of rational solutions on the two cyclotomic components, the exact parameterization of
rational solutions by three two-parameter linear families, the loop-invariance verification of the
repaired structured update maps alongside a counterexample to the verbatim printed third family,
and the infinitude of both rational and complex solutions from Bayarmagnai, Mohammadi, and Prébet
(`arXiv:2505.00620v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_00620.ex4CompIdeal1`..`Papers.arxiv_2505_00620.ex4CompIdeal5`,
  `Papers.arxiv_2505_00620.ex4CompIdeal`,
  `Papers.arxiv_2505_00620.ex4Comp1`..`Papers.arxiv_2505_00620.ex4Comp5`, and
  `Papers.arxiv_2505_00620.ex4Comp`: the five minimal prime ideals in
  $\mathbb{Q}[y_1, \dots, y_5]$ and their complex affine varieties.
- `Papers.arxiv_2505_00620.ex4_zeroLocus_field_eq_union`,
  `Papers.arxiv_2505_00620.ex4_zeroLocus_eq_union_components`,
  `Papers.arxiv_2505_00620.ex4Comp_not_subset_iUnion_other`,
  `Papers.arxiv_2505_00620.ex4CompIdeal_isPrime`, and
  `Papers.arxiv_2505_00620.ex4_minimalPrimes_eq`: zero-locus decomposition over any field
  containing $\mathbb{Q}$, non-redundancy of the five complex components, primality, and exact
  identification of `(Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4}).minimalPrimes`.
- `Papers.arxiv_2505_00620.ex4_rat_cyclotomic_components_empty`,
  `Papers.arxiv_2505_00620.ex4Param1`..`Papers.arxiv_2505_00620.ex4Param3`, and
  `Papers.arxiv_2505_00620.ex4_zeroLocus_rat_eq_union_params`: absence of rational points on the
  fourth and fifth components and exact parameterization of the rational zero locus.
- `Papers.arxiv_2505_00620.ex4RepairedF1`..`Papers.arxiv_2505_00620.ex4RepairedF3`,
  `Papers.arxiv_2505_00620.ex4Repaired_coords`,
  `Papers.arxiv_2505_00620.ex4_repaired_loops_invariant`,
  `Papers.arxiv_2505_00620.ex4PrintedF2`, `Papers.arxiv_2505_00620.ex4PrintedF3`,
  `Papers.arxiv_2505_00620.ex4_printed_third_coord_not_mem_span`, and
  `Papers.arxiv_2505_00620.ex4_printed_F3_not_invariant`: repaired rational loop families and
  printed-formula discrepancy witnesses.
- `Papers.arxiv_2505_00620.ex5_zeroLocus_rat_infinite` and
  `Papers.arxiv_2505_00620.ex5_zeroLocus_complex_infinite`: infinitude of the rational and
  complex solution sets of $\{P_1, P_2, P_3, P_4\}$.

## Source correspondence

- `arXiv.tex`, lines 504–529 (`arXiv:2505.00620v1`): five-component decomposition via minimal
  primes in $\mathbb{Q}[y_1, \dots, y_5]$, emptiness of rational points on the cyclotomic
  components, and two-parameter rational loop families.
- `arXiv.tex`, lines 547–550 (`\label{ex4}`, `arXiv:2505.00620v1`): infinitude of solutions to
  $\{P_1, P_2, P_3, P_4\}$.

## Formalization Notes

In `arXiv.tex`, lines 523–524 (`arXiv:2505.00620v1`), the rational update maps $F_2$ and $F_3$
associated with the second and third linear components $\mathbf{V}(y_5 + 1, y_3 + y_4 - 1,
y_1 + y_2 - 1)$ and $\mathbf{V}(y_5 + 1, y_3 + y_4 + 1, y_1 + y_2 - 1)$ have two printed
statement discrepancies relative to the template $(y_1 x_1^3 + y_2 x_2^2, y_3 x_1 + y_4 x_2^2,
y_5 x_1)$:
1. Both $F_2$ (`line 523`) and $F_3$ (`line 524`) print the constant $-1$ in the third coordinate
   instead of $-x_1$ (`ex4_printed_third_coord_not_mem_span`).
2. In $F_3$ (`line 524`), the sign change from $y_3 + y_4 + 1 = 0$ is printed in the first
   coordinate ($\mu_1 x_1^3 - (1 + \mu_1) x_2^2$) rather than the second coordinate
   ($\mu_2 x_1 - (1 + \mu_2) x_2^2$). Under the printed $F_3$, for every $\mu_1, \mu_2 \in
   \mathbb{Q}$, the first iterate from $(1, 1, -1)$ is $(-1, 1, -1)$, where both $g_1$ and $g_2$
   evaluate to $2 \neq 0$ (`ex4_printed_F3_not_invariant`). The repaired template maps
   `ex4RepairedF1`, `ex4RepairedF2`, and `ex4RepairedF3` satisfy both invariants for all
   $\mu_1, \mu_2 \in \mathbb{Q}$ (`ex4_repaired_loops_invariant`).
-/

public section

namespace Papers.arxiv_2505_00620

noncomputable section

open MvPolynomial

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a :=
  rfl

private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b :=
  rfl

private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c :=
  rfl

private lemma vec5_zero {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 0 = a :=
  rfl

private lemma vec5_one {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 1 = b :=
  rfl

private lemma vec5_two {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 2 = c :=
  rfl

private lemma vec5_three {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 3 = d :=
  rfl

private lemma vec5_four {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 4 = e :=
  rfl

/-! ### Five-component minimal prime and variety decomposition -/

/-- First minimal prime ideal $\langle y_5, y_3 + y_4, y_1 + y_2 \rangle$ in
$\mathbb{Q}[y_1, \dots, y_5]$ (`arXiv.tex`, line 509). -/
def ex4CompIdeal1 : Ideal (MvPolynomial (Fin 5) ℚ) :=
  Ideal.span {X 4, X 2 + X 3, X 0 + X 1}

theorem ex4CompIdeal1_def :
    ex4CompIdeal1 = Ideal.span {X 4, X 2 + X 3, X 0 + X 1} := by
  rfl

/-- Second minimal prime ideal $\langle y_5 + 1, y_3 + y_4 - 1, y_1 + y_2 - 1 \rangle$ in
$\mathbb{Q}[y_1, \dots, y_5]$ (`arXiv.tex`, line 510). -/
def ex4CompIdeal2 : Ideal (MvPolynomial (Fin 5) ℚ) :=
  Ideal.span {X 4 + 1, X 2 + X 3 - 1, X 0 + X 1 - 1}

theorem ex4CompIdeal2_def :
    ex4CompIdeal2 = Ideal.span {X 4 + 1, X 2 + X 3 - 1, X 0 + X 1 - 1} := by
  rfl

/-- Third minimal prime ideal $\langle y_5 + 1, y_3 + y_4 + 1, y_1 + y_2 - 1 \rangle$ in
$\mathbb{Q}[y_1, \dots, y_5]$ (`arXiv.tex`, line 511). -/
def ex4CompIdeal3 : Ideal (MvPolynomial (Fin 5) ℚ) :=
  Ideal.span {X 4 + 1, X 2 + X 3 + 1, X 0 + X 1 - 1}

theorem ex4CompIdeal3_def :
    ex4CompIdeal3 = Ideal.span {X 4 + 1, X 2 + X 3 + 1, X 0 + X 1 - 1} := by
  rfl

/-- Fourth minimal prime ideal $\langle y_3 + y_4 - 1, y_1 + y_2 - 1, y_5^2 - y_5 + 1 \rangle$ in
$\mathbb{Q}[y_1, \dots, y_5]$ (`arXiv.tex`, line 512). -/
def ex4CompIdeal4 : Ideal (MvPolynomial (Fin 5) ℚ) :=
  Ideal.span {X 2 + X 3 - 1, X 0 + X 1 - 1, X 4 ^ 2 - X 4 + 1}

theorem ex4CompIdeal4_def :
    ex4CompIdeal4 = Ideal.span {X 2 + X 3 - 1, X 0 + X 1 - 1, X 4 ^ 2 - X 4 + 1} := by
  rfl

/-- Fifth minimal prime ideal $\langle y_3 + y_4 + 1, y_1 + y_2 - 1, y_5^2 - y_5 + 1 \rangle$ in
$\mathbb{Q}[y_1, \dots, y_5]$ (`arXiv.tex`, line 513). -/
def ex4CompIdeal5 : Ideal (MvPolynomial (Fin 5) ℚ) :=
  Ideal.span {X 2 + X 3 + 1, X 0 + X 1 - 1, X 4 ^ 2 - X 4 + 1}

theorem ex4CompIdeal5_def :
    ex4CompIdeal5 = Ideal.span {X 2 + X 3 + 1, X 0 + X 1 - 1, X 4 ^ 2 - X 4 + 1} := by
  rfl

/-- Indexed family of the five minimal prime ideals in $\mathbb{Q}[y_1, \dots, y_5]$
(`arXiv.tex`, lines 509–514). -/
def ex4CompIdeal : Fin 5 → Ideal (MvPolynomial (Fin 5) ℚ) :=
  ![ex4CompIdeal1, ex4CompIdeal2, ex4CompIdeal3, ex4CompIdeal4, ex4CompIdeal5]

theorem ex4CompIdeal_def :
    ex4CompIdeal =
      ![ex4CompIdeal1, ex4CompIdeal2, ex4CompIdeal3, ex4CompIdeal4, ex4CompIdeal5] := by
  rfl

/-- First complex variety component $\mathbf{V}_{\mathbb{C}}(y_5, y_3 + y_4, y_1 + y_2)$
(`arXiv.tex`, line 509). -/
def ex4Comp1 : Set (Fin 5 → ℂ) :=
  MvPolynomial.zeroLocus ℂ ex4CompIdeal1

theorem ex4Comp1_def : ex4Comp1 = MvPolynomial.zeroLocus ℂ ex4CompIdeal1 := by
  rfl

/-- Second complex variety component $\mathbf{V}_{\mathbb{C}}(y_5 + 1, y_3 + y_4 - 1,
y_1 + y_2 - 1)$ (`arXiv.tex`, line 510). -/
def ex4Comp2 : Set (Fin 5 → ℂ) :=
  MvPolynomial.zeroLocus ℂ ex4CompIdeal2

theorem ex4Comp2_def : ex4Comp2 = MvPolynomial.zeroLocus ℂ ex4CompIdeal2 := by
  rfl

/-- Third complex variety component $\mathbf{V}_{\mathbb{C}}(y_5 + 1, y_3 + y_4 + 1,
y_1 + y_2 - 1)$ (`arXiv.tex`, line 511). -/
def ex4Comp3 : Set (Fin 5 → ℂ) :=
  MvPolynomial.zeroLocus ℂ ex4CompIdeal3

theorem ex4Comp3_def : ex4Comp3 = MvPolynomial.zeroLocus ℂ ex4CompIdeal3 := by
  rfl

/-- Fourth complex variety component $\mathbf{V}_{\mathbb{C}}(y_3 + y_4 - 1, y_1 + y_2 - 1,
y_5^2 - y_5 + 1)$ (`arXiv.tex`, line 512). -/
def ex4Comp4 : Set (Fin 5 → ℂ) :=
  MvPolynomial.zeroLocus ℂ ex4CompIdeal4

theorem ex4Comp4_def : ex4Comp4 = MvPolynomial.zeroLocus ℂ ex4CompIdeal4 := by
  rfl

/-- Fifth complex variety component $\mathbf{V}_{\mathbb{C}}(y_3 + y_4 + 1, y_1 + y_2 - 1,
y_5^2 - y_5 + 1)$ (`arXiv.tex`, line 513). -/
def ex4Comp5 : Set (Fin 5 → ℂ) :=
  MvPolynomial.zeroLocus ℂ ex4CompIdeal5

theorem ex4Comp5_def : ex4Comp5 = MvPolynomial.zeroLocus ℂ ex4CompIdeal5 := by
  rfl

/-- Indexed family of the five complex variety components (`arXiv.tex`, lines 509–514). -/
def ex4Comp : Fin 5 → Set (Fin 5 → ℂ) :=
  ![ex4Comp1, ex4Comp2, ex4Comp3, ex4Comp4, ex4Comp5]

theorem ex4Comp_def :
    ex4Comp = ![ex4Comp1, ex4Comp2, ex4Comp3, ex4Comp4, ex4Comp5] := by
  rfl

/-- Zero-locus decomposition of $\langle P_1, P_2, P_3, P_4 \rangle$ into the five components over
any field `K` containing $\mathbb{Q}$ (`arXiv.tex`, lines 505–517). -/
theorem ex4_zeroLocus_field_eq_union {K : Type*} [Field K] [Algebra ℚ K] :
    MvPolynomial.zeroLocus K (Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4}) =
      MvPolynomial.zeroLocus K ex4CompIdeal1 ∪
        MvPolynomial.zeroLocus K ex4CompIdeal2 ∪
        MvPolynomial.zeroLocus K ex4CompIdeal3 ∪
        MvPolynomial.zeroLocus K ex4CompIdeal4 ∪
        MvPolynomial.zeroLocus K ex4CompIdeal5 := by
  ext y
  simp only [ex4CompIdeal1, ex4CompIdeal2, ex4CompIdeal3, ex4CompIdeal4, ex4CompIdeal5,
    MvPolynomial.zeroLocus_span, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rw [ex3_aeval_system_iff]
  simp only [map_sub, map_add, map_pow, map_one, aeval_X]
  tauto

/-- Exact decomposition of the complex variety $\mathbf{V}_{\mathbb{C}}(P_1, P_2, P_3, P_4)$ into
the union of the five components $\mathbf{V}_1, \dots, \mathbf{V}_5$ (`arXiv.tex`,
lines 505–517). -/
theorem ex4_zeroLocus_eq_union_components :
    MvPolynomial.zeroLocus ℂ (Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4}) =
      ex4Comp1 ∪ ex4Comp2 ∪ ex4Comp3 ∪ ex4Comp4 ∪ ex4Comp5 :=
  ex4_zeroLocus_field_eq_union

/-- The loop $\mathcal{L}((1, 1, -1), 1, F_{\mathbf{f}, \mathbf{b}})$ over $\mathbb{C}$ satisfies
the invariants $\{g_1, g_2\}$ if and only if its flattened parameter vector lies in one of the
five complex components $\mathbf{V}_1, \dots, \mathbf{V}_5$ (`arXiv.tex`, line 517). -/
theorem ex4_mem_coeffVariety_iff_mem_union_components (b : ParamIdx ex3SupportSizes → ℂ) :
    b ∈ coeffVariety ex3Init 1 ex3Template ex3Invariants ↔
      (b ∘ ex3ParamEquiv.symm) ∈
        ex4Comp1 ∪ ex4Comp2 ∪ ex4Comp3 ∪ ex4Comp4 ∪ ex4Comp5 := by
  rw [ex3_coeffVariety_iff_zeroLocus, ex4_zeroLocus_eq_union_components]

private noncomputable def zeta6 : ℂ :=
  (1 + Complex.I * Real.sqrt 3) / 2

private lemma zeta6_sq_sub_add_one : zeta6 ^ 2 - zeta6 + 1 = 0 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc zeta6 ^ 2 - zeta6 + 1
      = (3 + Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4 := by rw [zeta6]; ring
    _ = 0 := by rw [Complex.I_sq, h3]; ring

private lemma zeta6_ne_zero : zeta6 ≠ 0 := by
  intro h0
  have h := zeta6_sq_sub_add_one
  rw [h0] at h
  norm_num at h

private lemma zeta6_add_one_ne_zero : zeta6 + 1 ≠ 0 := by
  intro h1
  have hz : zeta6 = -1 := eq_neg_of_add_eq_zero_left h1
  have h := zeta6_sq_sub_add_one
  rw [hz] at h
  norm_num at h

private lemma rat_linear_indep_zeta6 {a b : ℚ} (h : (a : ℂ) + (b : ℂ) * zeta6 = 0) :
    a = 0 ∧ b = 0 := by
  have him := congr_arg Complex.im h
  simp only [zeta6, Complex.add_im, Complex.ratCast_im, zero_add, Complex.mul_im,
    Complex.ratCast_re, zero_mul, add_zero, Complex.div_ofNat_im, Complex.one_im,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, one_mul,
    Complex.zero_im] at him
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hbR : (b : ℝ) = 0 := by
    rcases mul_eq_zero.mp him with hb | hdiv
    · exact hb
    · exfalso
      exact hsqrt (by linarith)
  have hb : b = 0 := by exact_mod_cast hbR
  subst hb
  simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
  exact ⟨h, rfl⟩

private lemma aeval_eq_zero_of_mem_span {S : Set (MvPolynomial (Fin 5) ℚ)} {x : Fin 5 → ℂ}
    (hx : x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span S)) {p : MvPolynomial (Fin 5) ℚ}
    (hp : p ∈ S) : aeval x p = 0 := by
  rw [MvPolynomial.zeroLocus_span] at hx
  exact hx p hp

/-- Non-redundancy of the five-component complex decomposition: none of the five components
$\mathbf{V}_1, \dots, \mathbf{V}_5$ is contained in the union of the other four (`arXiv.tex`,
lines 509–514). -/
theorem ex4Comp_not_subset_iUnion_other (i : Fin 5) :
    ¬ ex4Comp i ⊆ ⋃ (j : Fin 5) (_ : j ≠ i), ex4Comp j := by
  intro hsub
  fin_cases i
  · have hmem : (![0, 0, 0, 0, 0] : Fin 5 → ℂ) ∈ ex4Comp 0 := by
      simp [ex4Comp, ex4Comp1, ex4CompIdeal1, MvPolynomial.zeroLocus_span]
    obtain ⟨j, hj, hmemj⟩ := Set.mem_iUnion₂.mp (hsub hmem)
    fin_cases j
    · exact hj rfl
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4 + 1) (by simp)
      simp only [map_add, map_one, aeval_X, vec5_four] at h
      norm_num at h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4 + 1) (by simp)
      simp only [map_add, map_one, aeval_X, vec5_four] at h
      norm_num at h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 2 + X 3 - 1) (by simp)
      simp only [map_sub, map_add, map_one, aeval_X, vec5_two, vec5_three] at h
      norm_num at h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 0 + X 1 - 1) (by simp)
      simp only [map_sub, map_add, map_one, aeval_X, vec5_zero, vec5_one] at h
      norm_num at h
  · have hmem : (![1, 0, 1, 0, -1] : Fin 5 → ℂ) ∈ ex4Comp 1 := by
      simp [ex4Comp, ex4Comp2, ex4CompIdeal2, MvPolynomial.zeroLocus_span]
    obtain ⟨j, hj, hmemj⟩ := Set.mem_iUnion₂.mp (hsub hmem)
    fin_cases j
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4) (by simp)
      simp only [aeval_X, vec5_four] at h
      norm_num at h
    · exact hj rfl
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 2 + X 3 + 1) (by simp)
      simp only [map_add, map_one, aeval_X, vec5_two, vec5_three] at h
      norm_num at h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4 ^ 2 - X 4 + 1) (by simp)
      simp only [map_add, map_sub, map_pow, map_one, aeval_X, vec5_four] at h
      norm_num at h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4 ^ 2 - X 4 + 1) (by simp)
      simp only [map_add, map_sub, map_pow, map_one, aeval_X, vec5_four] at h
      norm_num at h
  · have hmem : (![1, 0, -1, 0, -1] : Fin 5 → ℂ) ∈ ex4Comp 2 := by
      simp [ex4Comp, ex4Comp3, ex4CompIdeal3, MvPolynomial.zeroLocus_span]
    obtain ⟨j, hj, hmemj⟩ := Set.mem_iUnion₂.mp (hsub hmem)
    fin_cases j
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4) (by simp)
      simp only [aeval_X, vec5_four] at h
      norm_num at h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 2 + X 3 - 1) (by simp)
      simp only [map_sub, map_add, map_one, aeval_X, vec5_two, vec5_three] at h
      norm_num at h
    · exact hj rfl
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4 ^ 2 - X 4 + 1) (by simp)
      simp only [map_add, map_sub, map_pow, map_one, aeval_X, vec5_four] at h
      norm_num at h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4 ^ 2 - X 4 + 1) (by simp)
      simp only [map_add, map_sub, map_pow, map_one, aeval_X, vec5_four] at h
      norm_num at h
  · have hmem : (![1, 0, 1, 0, zeta6] : Fin 5 → ℂ) ∈ ex4Comp 3 := by
      simp [ex4Comp, ex4Comp4, ex4CompIdeal4, MvPolynomial.zeroLocus_span, zeta6_sq_sub_add_one]
    obtain ⟨j, hj, hmemj⟩ := Set.mem_iUnion₂.mp (hsub hmem)
    fin_cases j
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4) (by simp)
      simp only [aeval_X, vec5_four] at h
      exact zeta6_ne_zero h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4 + 1) (by simp)
      simp only [map_add, map_one, aeval_X, vec5_four] at h
      exact zeta6_add_one_ne_zero h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4 + 1) (by simp)
      simp only [map_add, map_one, aeval_X, vec5_four] at h
      exact zeta6_add_one_ne_zero h
    · exact hj rfl
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 2 + X 3 + 1) (by simp)
      simp only [map_add, map_one, aeval_X, vec5_two, vec5_three] at h
      norm_num at h
  · have hmem : (![1, 0, -1, 0, zeta6] : Fin 5 → ℂ) ∈ ex4Comp 4 := by
      simp [ex4Comp, ex4Comp5, ex4CompIdeal5, MvPolynomial.zeroLocus_span, zeta6_sq_sub_add_one]
    obtain ⟨j, hj, hmemj⟩ := Set.mem_iUnion₂.mp (hsub hmem)
    fin_cases j
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4) (by simp)
      simp only [aeval_X, vec5_four] at h
      exact zeta6_ne_zero h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4 + 1) (by simp)
      simp only [map_add, map_one, aeval_X, vec5_four] at h
      exact zeta6_add_one_ne_zero h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 4 + 1) (by simp)
      simp only [map_add, map_one, aeval_X, vec5_four] at h
      exact zeta6_add_one_ne_zero h
    · have h := aeval_eq_zero_of_mem_span hmemj (p := X 2 + X 3 - 1) (by simp)
      simp only [map_sub, map_add, map_one, aeval_X, vec5_two, vec5_three] at h
      norm_num at h
    · exact hj rfl

/-! ### Primality and minimal prime characterization -/

private def linearCompIdeal (c₁ c₃ c₅ : ℚ) : Ideal (MvPolynomial (Fin 5) ℚ) :=
  Ideal.span {X 4 - C c₅, X 2 + X 3 - C c₃, X 0 + X 1 - C c₁}

private lemma linearCompIdeal_isPrime (c₁ c₃ c₅ : ℚ) : (linearCompIdeal c₁ c₃ c₅).IsPrime := by
  let φ : MvPolynomial (Fin 5) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    aeval ![X 0, C c₁ - X 0, X 1, C c₃ - X 1, C c₅]
  let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ :=
    aeval ![X 0, X 2]
  have hle : linearCompIdeal c₁ c₃ c₅ ≤ RingHom.ker φ.toRingHom := by
    rw [linearCompIdeal, Ideal.span_le]
    rintro p (rfl | rfl | rfl)
    · change φ (X 4 - C c₅) = 0
      simp [φ]
    · change φ (X 2 + X 3 - C c₃) = 0
      simp [φ]
    · change φ (X 0 + X 1 - C c₁) = 0
      simp [φ]
  have hq : (Ideal.Quotient.mkₐ ℚ (linearCompIdeal c₁ c₃ c₅)).comp (ψ.comp φ) =
      Ideal.Quotient.mkₐ ℚ (linearCompIdeal c₁ c₃ c₅) := by
    apply MvPolynomial.algHom_ext
    intro i
    change Ideal.Quotient.mk (linearCompIdeal c₁ c₃ c₅) (ψ (φ (X i))) =
      Ideal.Quotient.mk (linearCompIdeal c₁ c₃ c₅) (X i)
    rw [Ideal.Quotient.eq]
    fin_cases i
    · simp [φ, ψ]
    · simp only [φ, ψ, Fin.mk_one, aeval_X, vec5_one, Matrix.cons_val_zero, map_sub, aeval_C,
        MvPolynomial.algebraMap_eq]
      have hmem : X 0 + X 1 - C c₁ ∈ linearCompIdeal c₁ c₃ c₅ :=
        Ideal.subset_span (by simp)
      convert (linearCompIdeal c₁ c₃ c₅).neg_mem hmem using 1
      ring
    · simp [φ, ψ]
    · simp only [φ, ψ, Fin.reduceFinMk, aeval_X, vec5_three, Matrix.cons_val_one,
        Matrix.cons_val_zero, map_sub, aeval_C, MvPolynomial.algebraMap_eq]
      have hmem : X 2 + X 3 - C c₃ ∈ linearCompIdeal c₁ c₃ c₅ :=
        Ideal.subset_span (by simp)
      convert (linearCompIdeal c₁ c₃ c₅).neg_mem hmem using 1
      ring
    · simp only [φ, ψ, Fin.reduceFinMk, aeval_X, vec5_four, aeval_C, MvPolynomial.algebraMap_eq]
      have hmem : X 4 - C c₅ ∈ linearCompIdeal c₁ c₃ c₅ :=
        Ideal.subset_span (by simp)
      convert (linearCompIdeal c₁ c₃ c₅).neg_mem hmem using 1
      ring
  have hker : linearCompIdeal c₁ c₃ c₅ = RingHom.ker φ.toRingHom := by
    apply le_antisymm hle
    intro p hp
    have hp0 : φ p = 0 := hp
    have hqp := AlgHom.congr_fun hq p
    simp only [AlgHom.comp_apply, hp0, map_zero, Ideal.Quotient.mkₐ_eq_mk] at hqp
    exact Ideal.Quotient.eq_zero_iff_mem.mp hqp.symm
  rw [hker]
  exact RingHom.ker_isPrime φ.toRingHom

private def cyclotomicCompIdeal (s : ℚ) : Ideal (MvPolynomial (Fin 5) ℚ) :=
  Ideal.span {X 2 + X 3 - C s, X 0 + X 1 - 1, X 4 ^ 2 - X 4 + 1}

private lemma cyclotomicCompIdeal_isPrime (s : ℚ) : (cyclotomicCompIdeal s).IsPrime := by
  let φ : MvPolynomial (Fin 5) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℂ :=
    aeval ![X 0, 1 - X 0, X 1, algebraMap ℚ (MvPolynomial (Fin 2) ℂ) s - X 1, C zeta6]
  let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ :=
    aeval ![X 0, X 2]
  have hφψ : ∀ A : MvPolynomial (Fin 2) ℚ, φ (ψ A) = MvPolynomial.map (algebraMap ℚ ℂ) A := by
    intro A
    change (φ.comp ψ) A = (MvPolynomial.mapAlgHom (Algebra.ofId ℚ ℂ)) A
    refine AlgHom.congr_fun ?_ A
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [φ, ψ]
  have hle : cyclotomicCompIdeal s ≤ RingHom.ker φ.toRingHom := by
    rw [cyclotomicCompIdeal, Ideal.span_le]
    rintro p (rfl | rfl | rfl)
    · change φ (X 2 + X 3 - C s) = 0
      simp [φ]
    · change φ (X 0 + X 1 - 1) = 0
      simp [φ]
    · change φ (X 4 ^ 2 - X 4 + 1) = 0
      have hz : C (zeta6 ^ 2 - zeta6 + 1 : ℂ) = (0 : MvPolynomial (Fin 2) ℂ) := by
        rw [zeta6_sq_sub_add_one, map_zero]
      simpa only [φ, map_add, map_sub, map_pow, map_one, aeval_X, vec5_four] using hz
  have hred : ∀ p : MvPolynomial (Fin 5) ℚ,
      ∃ A B : MvPolynomial (Fin 2) ℚ, p - (ψ A + ψ B * X 4) ∈ cyclotomicCompIdeal s := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨C a, 0, ?_⟩
      simp [ψ]
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨A₁, B₁, h₁⟩ := ih₁
      obtain ⟨A₂, B₂, h₂⟩ := ih₂
      refine ⟨A₁ + A₂, B₁ + B₂, ?_⟩
      convert (cyclotomicCompIdeal s).add_mem h₁ h₂ using 1
      simp only [map_add]
      ring
    | mul_X p i ih =>
      obtain ⟨A, B, hp⟩ := ih
      have hstep : ∃ A' B' : MvPolynomial (Fin 2) ℚ,
          (ψ A + ψ B * X 4) * X i - (ψ A' + ψ B' * X 4) ∈ cyclotomicCompIdeal s := by
        fin_cases i
        · refine ⟨A * X 0, B * X 0, ?_⟩
          have hx0 : ψ (X 0) = X 0 := by simp [ψ]
          convert (cyclotomicCompIdeal s).zero_mem using 1
          simp only [Fin.zero_eta, map_mul, hx0]
          ring
        · refine ⟨A * (1 - X 0), B * (1 - X 0), ?_⟩
          have hx0 : ψ (X 0) = X 0 := by simp [ψ]
          have hg : X 0 + X 1 - 1 ∈ cyclotomicCompIdeal s := Ideal.subset_span (by simp)
          convert (cyclotomicCompIdeal s).mul_mem_left (ψ A + ψ B * X 4) hg using 1
          simp only [Fin.mk_one, map_mul, map_sub, map_one, hx0]
          ring
        · refine ⟨A * X 1, B * X 1, ?_⟩
          have hx1 : ψ (X 1) = X 2 := by simp [ψ]
          convert (cyclotomicCompIdeal s).zero_mem using 1
          simp only [Fin.reduceFinMk, map_mul, hx1]
          ring
        · refine ⟨A * (C s - X 1), B * (C s - X 1), ?_⟩
          have hx1 : ψ (X 1) = X 2 := by simp [ψ]
          have hg : X 2 + X 3 - C s ∈ cyclotomicCompIdeal s := Ideal.subset_span (by simp)
          convert (cyclotomicCompIdeal s).mul_mem_left (ψ A + ψ B * X 4) hg using 1
          simp only [Fin.reduceFinMk, map_mul, map_sub, algHom_C, MvPolynomial.algebraMap_eq, hx1]
          ring
        · refine ⟨-B, A + B, ?_⟩
          have hg : X 4 ^ 2 - X 4 + 1 ∈ cyclotomicCompIdeal s := Ideal.subset_span (by simp)
          convert (cyclotomicCompIdeal s).mul_mem_left (ψ B) hg using 1
          simp only [Fin.reduceFinMk, map_neg, map_add]
          ring
      obtain ⟨A', B', hstep⟩ := hstep
      refine ⟨A', B', ?_⟩
      convert (cyclotomicCompIdeal s).add_mem
        ((cyclotomicCompIdeal s).mul_mem_right (X i) hp) hstep using 1
      ring
  have hker : cyclotomicCompIdeal s = RingHom.ker φ.toRingHom := by
    apply le_antisymm hle
    intro p hp
    have hp0 : φ p = 0 := hp
    obtain ⟨A, B, hmem⟩ := hred p
    have hdiff0 : φ (p - (ψ A + ψ B * X 4)) = 0 := hle hmem
    have hab0 : MvPolynomial.map (algebraMap ℚ ℂ) A +
        MvPolynomial.map (algebraMap ℚ ℂ) B * C zeta6 = 0 := by
      have h1 : φ (ψ A + ψ B * X 4) = 0 := by
        rw [map_sub, hp0, zero_sub, neg_eq_zero] at hdiff0
        exact hdiff0
      rw [map_add, map_mul, hφψ A, hφψ B] at h1
      simpa [φ] using h1
    have hAB : A = 0 ∧ B = 0 := by
      have hcoeff : ∀ m, A.coeff m = 0 ∧ B.coeff m = 0 := by
        intro m
        have hm := congr_arg (fun r ↦ r.coeff m) hab0
        exact rat_linear_indep_zeta6
          (by simpa [mul_comm _ (C zeta6), mul_comm zeta6, coeff_map] using hm)
      exact ⟨MvPolynomial.ext A 0 fun m ↦ by simp [(hcoeff m).1],
        MvPolynomial.ext B 0 fun m ↦ by simp [(hcoeff m).2]⟩
    rcases hAB with ⟨rfl, rfl⟩
    simpa using hmem
  rw [hker]
  exact RingHom.ker_isPrime φ.toRingHom

/-- Every ideal `ex4CompIdeal i` ($1 \le i \le 5$) is a prime ideal in
$\mathbb{Q}[y_1, \dots, y_5]$ (`arXiv.tex`, lines 505–514). -/
theorem ex4CompIdeal_isPrime (i : Fin 5) : (ex4CompIdeal i).IsPrime := by
  fin_cases i
  · change ex4CompIdeal1.IsPrime
    have h : ex4CompIdeal1 = linearCompIdeal 0 0 0 := by
      simp [ex4CompIdeal1, linearCompIdeal]
    rw [h]
    exact linearCompIdeal_isPrime 0 0 0
  · change ex4CompIdeal2.IsPrime
    have h : ex4CompIdeal2 = linearCompIdeal 1 1 (-1) := by
      simp [ex4CompIdeal2, linearCompIdeal, sub_neg_eq_add]
    rw [h]
    exact linearCompIdeal_isPrime 1 1 (-1)
  · change ex4CompIdeal3.IsPrime
    have h : ex4CompIdeal3 = linearCompIdeal 1 (-1) (-1) := by
      simp [ex4CompIdeal3, linearCompIdeal, sub_neg_eq_add]
    rw [h]
    exact linearCompIdeal_isPrime 1 (-1) (-1)
  · change ex4CompIdeal4.IsPrime
    have h : ex4CompIdeal4 = cyclotomicCompIdeal 1 := by
      simp [ex4CompIdeal4, cyclotomicCompIdeal]
    rw [h]
    exact cyclotomicCompIdeal_isPrime 1
  · change ex4CompIdeal5.IsPrime
    have h : ex4CompIdeal5 = cyclotomicCompIdeal (-1) := by
      simp [ex4CompIdeal5, cyclotomicCompIdeal, sub_neg_eq_add]
    rw [h]
    exact cyclotomicCompIdeal_isPrime (-1)

private lemma span_ex3_le_ex4CompIdeal (i : Fin 5) :
    Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4} ≤ ex4CompIdeal i := by
  have : (ex4CompIdeal i).IsPrime := ex4CompIdeal_isPrime i
  let q := Ideal.Quotient.mkₐ ℚ (ex4CompIdeal i)
  let y : Fin 5 → MvPolynomial (Fin 5) ℚ ⧸ ex4CompIdeal i := fun k ↦ q (X k)
  have hqy : ∀ p : MvPolynomial (Fin 5) ℚ, aeval y p = q p := by
    intro p
    refine AlgHom.congr_fun ?_ p
    apply MvPolynomial.algHom_ext
    intro k
    simp [y]
  have hmem : ∀ p ∈ ex4CompIdeal i, q p = 0 := fun p hp ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hsys : aeval y ex3P1 = 0 ∧ aeval y ex3P2 = 0 ∧ aeval y ex3P3 = 0 ∧ aeval y ex3P4 = 0 := by
    rw [ex3_aeval_system_iff]
    fin_cases i
    · have h1 := hmem (X 4) (Ideal.subset_span (by simp))
      have h2 := hmem (X 2 + X 3) (Ideal.subset_span (by simp))
      have h3 := hmem (X 0 + X 1) (Ideal.subset_span (by simp))
      exact Or.inl ⟨by simpa [y] using h1, by simpa [y] using h2, by simpa [y] using h3⟩
    · have h1 := hmem (X 4 + 1) (Ideal.subset_span (by simp))
      have h2 := hmem (X 2 + X 3 - 1) (Ideal.subset_span (by simp))
      have h3 := hmem (X 0 + X 1 - 1) (Ideal.subset_span (by simp))
      exact Or.inr (Or.inl ⟨by simpa [y] using h1, by simpa [y] using h2, by simpa [y] using h3⟩)
    · have h1 := hmem (X 4 + 1) (Ideal.subset_span (by simp))
      have h2 := hmem (X 2 + X 3 + 1) (Ideal.subset_span (by simp))
      have h3 := hmem (X 0 + X 1 - 1) (Ideal.subset_span (by simp))
      exact Or.inr (Or.inr (Or.inl
        ⟨by simpa [y] using h1, by simpa [y] using h2, by simpa [y] using h3⟩))
    · have h1 := hmem (X 2 + X 3 - 1) (Ideal.subset_span (by simp))
      have h2 := hmem (X 0 + X 1 - 1) (Ideal.subset_span (by simp))
      have h3 := hmem (X 4 ^ 2 - X 4 + 1) (Ideal.subset_span (by simp))
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simpa [y] using h1, by simpa [y] using h2, by simpa [y] using h3⟩)))
    · have h1 := hmem (X 2 + X 3 + 1) (Ideal.subset_span (by simp))
      have h2 := hmem (X 0 + X 1 - 1) (Ideal.subset_span (by simp))
      have h3 := hmem (X 4 ^ 2 - X 4 + 1) (Ideal.subset_span (by simp))
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by simpa [y] using h1, by simpa [y] using h2, by simpa [y] using h3⟩)))
  have hmem0 : ∀ p, q p = 0 → p ∈ ex4CompIdeal i := fun p hp ↦
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  rw [Ideal.span_le]
  rintro p (rfl | rfl | rfl | rfl)
  · exact hmem0 _ (by rw [← hqy]; exact hsys.1)
  · exact hmem0 _ (by rw [← hqy]; exact hsys.2.1)
  · exact hmem0 _ (by rw [← hqy]; exact hsys.2.2.1)
  · exact hmem0 _ (by rw [← hqy]; exact hsys.2.2.2)

private lemma exists_ex4CompIdeal_le_of_isPrime {P : Ideal (MvPolynomial (Fin 5) ℚ)} [P.IsPrime]
    (hP : Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4} ≤ P) :
    ∃ j : Fin 5, ex4CompIdeal j ≤ P := by
  let q := Ideal.Quotient.mkₐ ℚ P
  let y : Fin 5 → MvPolynomial (Fin 5) ℚ ⧸ P := fun k ↦ q (X k)
  have hqy : ∀ p : MvPolynomial (Fin 5) ℚ, aeval y p = q p := by
    intro p
    refine AlgHom.congr_fun ?_ p
    apply MvPolynomial.algHom_ext
    intro k
    simp [y]
  have hmemP : ∀ p, q p = 0 → p ∈ P := fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hsys : aeval y ex3P1 = 0 ∧ aeval y ex3P2 = 0 ∧ aeval y ex3P3 = 0 ∧ aeval y ex3P4 = 0 := by
    simp only [hqy]
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.mpr (hP (Ideal.subset_span (by simp))),
      Ideal.Quotient.eq_zero_iff_mem.mpr (hP (Ideal.subset_span (by simp))),
      Ideal.Quotient.eq_zero_iff_mem.mpr (hP (Ideal.subset_span (by simp))),
      Ideal.Quotient.eq_zero_iff_mem.mpr (hP (Ideal.subset_span (by simp)))⟩
  rcases (ex3_aeval_system_iff y).mp hsys with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨0, ?_⟩
    simp only [ex4CompIdeal, vec5_zero, ex4CompIdeal1, Ideal.span_le]
    rintro p (rfl | rfl | rfl)
    · exact hmemP _ h1
    · exact hmemP _ (by simpa [y, map_add] using h2)
    · exact hmemP _ (by simpa [y, map_add] using h3)
  · refine ⟨1, ?_⟩
    simp only [ex4CompIdeal, vec5_one, ex4CompIdeal2, Ideal.span_le]
    rintro p (rfl | rfl | rfl)
    · exact hmemP _ (by simpa [y, map_add] using h1)
    · exact hmemP _ (by simpa [y, map_add, map_sub] using h2)
    · exact hmemP _ (by simpa [y, map_add, map_sub] using h3)
  · refine ⟨2, ?_⟩
    simp only [ex4CompIdeal, vec5_two, ex4CompIdeal3, Ideal.span_le]
    rintro p (rfl | rfl | rfl)
    · exact hmemP _ (by simpa [y, map_add] using h1)
    · exact hmemP _ (by simpa [y, map_add] using h2)
    · exact hmemP _ (by simpa [y, map_add, map_sub] using h3)
  · refine ⟨3, ?_⟩
    simp only [ex4CompIdeal, vec5_three, ex4CompIdeal4, Ideal.span_le]
    rintro p (rfl | rfl | rfl)
    · exact hmemP _ (by simpa [y, map_add, map_sub] using h1)
    · exact hmemP _ (by simpa [y, map_add, map_sub] using h2)
    · exact hmemP _ (by simpa [y, map_add, map_sub, map_pow] using h3)
  · refine ⟨4, ?_⟩
    simp only [ex4CompIdeal, vec5_four, ex4CompIdeal5, Ideal.span_le]
    rintro p (rfl | rfl | rfl)
    · exact hmemP _ (by simpa [y, map_add] using h1)
    · exact hmemP _ (by simpa [y, map_add, map_sub] using h2)
    · exact hmemP _ (by simpa [y, map_add, map_sub, map_pow] using h3)

private lemma not_ex4CompIdeal_le_of_ne {i j : Fin 5} (hij : j ≠ i) :
    ¬ ex4CompIdeal j ≤ ex4CompIdeal i := by
  intro hle
  have hsub : ex4Comp i ⊆ ex4Comp j := by
    have hcomp : ∀ k : Fin 5, ex4Comp k = MvPolynomial.zeroLocus ℂ (ex4CompIdeal k) := by
      intro k
      fin_cases k <;> rfl
    rw [hcomp i, hcomp j]
    exact MvPolynomial.zeroLocus_anti_mono hle
  refine ex4Comp_not_subset_iUnion_other i (fun x hx ↦ ?_)
  exact Set.mem_iUnion₂.mpr ⟨j, hij, hsub hx⟩

/-- The minimal primes of $\langle P_1, P_2, P_3, P_4 \rangle$ in $\mathbb{Q}[y_1, \dots, y_5]$
are precisely the five prime ideals `ex4CompIdeal1`..`ex4CompIdeal5` (`arXiv.tex`,
lines 505–514). -/
theorem ex4_minimalPrimes_eq :
    (Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4}).minimalPrimes =
      {ex4CompIdeal1, ex4CompIdeal2, ex4CompIdeal3, ex4CompIdeal4, ex4CompIdeal5} := by
  have hset : ({ex4CompIdeal1, ex4CompIdeal2, ex4CompIdeal3, ex4CompIdeal4, ex4CompIdeal5} :
      Set (Ideal (MvPolynomial (Fin 5) ℚ))) = Set.range ex4CompIdeal := by
    ext P
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [ex4CompIdeal]
  rw [hset]
  ext P
  simp only [Ideal.minimalPrimes, Ideal.IsMinimalPrime, Minimal, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨⟨hPprime, hPle⟩, hmin⟩
    have : P.IsPrime := hPprime
    obtain ⟨j, hjle⟩ := exists_ex4CompIdeal_le_of_isPrime hPle
    exact ⟨j, le_antisymm hjle (hmin ⟨ex4CompIdeal_isPrime j, span_ex3_le_ex4CompIdeal j⟩ hjle)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨ex4CompIdeal_isPrime i, span_ex3_le_ex4CompIdeal i⟩, fun Q ⟨hQprime, hQle⟩ hQi ↦ ?_⟩
    have : Q.IsPrime := hQprime
    obtain ⟨j, hjQ⟩ := exists_ex4CompIdeal_le_of_isPrime hQle
    by_cases hji : j = i
    · subst hji
      exact hjQ
    · exact absurd (hjQ.trans hQi) (not_ex4CompIdeal_le_of_ne hji)

/-! ### Rational solutions, repaired loop families, and printed-map counterexample -/

private lemma rat_sq_sub_self_add_one_ne_zero (q : ℚ) : q ^ 2 - q + 1 ≠ 0 := by
  intro h
  nlinarith [sq_nonneg (q - 1 / 2)]

/-- The polynomial $y_5^2 - y_5 + 1$ has no rational roots, so the fourth and fifth minimal prime
ideals have empty rational zero loci (`arXiv.tex`, lines 528–529). -/
theorem ex4_rat_cyclotomic_components_empty :
    (∀ q : ℚ, q ^ 2 - q + 1 ≠ 0) ∧
      MvPolynomial.zeroLocus ℚ ex4CompIdeal4 = ∅ ∧
      MvPolynomial.zeroLocus ℚ ex4CompIdeal5 = ∅ := by
  refine ⟨rat_sq_sub_self_add_one_ne_zero, ?_, ?_⟩
  · ext y
    simp only [ex4CompIdeal4, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro _ _ hy4
    simp only [map_add, map_sub, map_pow, map_one, aeval_X] at hy4
    exact rat_sq_sub_self_add_one_ne_zero (y 4) hy4
  · ext y
    simp only [ex4CompIdeal5, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro _ _ hy4
    simp only [map_add, map_sub, map_pow, map_one, aeval_X] at hy4
    exact rat_sq_sub_self_add_one_ne_zero (y 4) hy4

/-- First two-parameter rational solution family $(\mu_1, -\mu_1, \mu_2, -\mu_2, 0)$ parameterizing
$\mathbf{V}_{\mathbb{Q}}(y_5, y_3 + y_4, y_1 + y_2)$ (`arXiv.tex`, lines 509, 522). -/
def ex4Param1 (μ₁ μ₂ : ℚ) : Fin 5 → ℚ :=
  ![μ₁, -μ₁, μ₂, -μ₂, 0]

/-- Second two-parameter rational solution family $(\mu_1, 1 - \mu_1, \mu_2, 1 - \mu_2, -1)$
parameterizing $\mathbf{V}_{\mathbb{Q}}(y_5 + 1, y_3 + y_4 - 1, y_1 + y_2 - 1)$
(`arXiv.tex`, lines 510, 523). -/
def ex4Param2 (μ₁ μ₂ : ℚ) : Fin 5 → ℚ :=
  ![μ₁, 1 - μ₁, μ₂, 1 - μ₂, -1]

/-- Third two-parameter rational solution family $(\mu_1, 1 - \mu_1, \mu_2, -(1 + \mu_2), -1)$
parameterizing $\mathbf{V}_{\mathbb{Q}}(y_5 + 1, y_3 + y_4 + 1, y_1 + y_2 - 1)$
(`arXiv.tex`, lines 511, 524). -/
def ex4Param3 (μ₁ μ₂ : ℚ) : Fin 5 → ℚ :=
  ![μ₁, 1 - μ₁, μ₂, -(1 + μ₂), -1]

/-- Exact parameterization of the rational solution locus $\mathbf{V}_{\mathbb{Q}}(P_1, P_2, P_3,
P_4)$ by the three linear two-parameter families `ex4Param1`, `ex4Param2`, and `ex4Param3`
(`arXiv.tex`, lines 520–529). -/
theorem ex4_zeroLocus_rat_eq_union_params :
    MvPolynomial.zeroLocus ℚ (Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4}) =
      {y | ∃ μ₁ μ₂ : ℚ, y = ex4Param1 μ₁ μ₂} ∪
        {y | ∃ μ₁ μ₂ : ℚ, y = ex4Param2 μ₁ μ₂} ∪
        {y | ∃ μ₁ μ₂ : ℚ, y = ex4Param3 μ₁ μ₂} := by
  rw [ex4_zeroLocus_field_eq_union]
  obtain ⟨_, h4, h5⟩ := ex4_rat_cyclotomic_components_empty
  rw [h4, h5, Set.union_empty, Set.union_empty]
  ext y
  simp only [ex4CompIdeal1, ex4CompIdeal2, ex4CompIdeal3, MvPolynomial.zeroLocus_span,
    Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, map_add, map_sub, map_one, aeval_X]
  constructor
  · rintro ((⟨hy4, hT, hS⟩ | ⟨hy4, hT, hS⟩) | ⟨hy4, hT, hS⟩)
    · left; left
      refine ⟨y 0, y 2, ?_⟩
      ext i
      fin_cases i
      · simp [ex4Param1]
      · simp only [Fin.mk_one, ex4Param1, vec5_one]; linarith
      · simp [ex4Param1]
      · simp only [Fin.reduceFinMk, ex4Param1, vec5_three]; linarith
      · simp [ex4Param1, hy4]
    · left; right
      refine ⟨y 0, y 2, ?_⟩
      ext i
      fin_cases i
      · simp [ex4Param2]
      · simp only [Fin.mk_one, ex4Param2, vec5_one]; linarith
      · simp [ex4Param2]
      · simp only [Fin.reduceFinMk, ex4Param2, vec5_three]; linarith
      · simp only [Fin.reduceFinMk, ex4Param2, vec5_four]; linarith
    · right
      refine ⟨y 0, y 2, ?_⟩
      ext i
      fin_cases i
      · simp [ex4Param3]
      · simp only [Fin.mk_one, ex4Param3, vec5_one]; linarith
      · simp [ex4Param3]
      · simp only [Fin.reduceFinMk, ex4Param3, vec5_three]; linarith
      · simp only [Fin.reduceFinMk, ex4Param3, vec5_four]; linarith
  · rintro (⟨⟨μ₁, μ₂, rfl⟩ | ⟨μ₁, μ₂, rfl⟩⟩ | ⟨μ₁, μ₂, rfl⟩)
    · left; left
      simp [ex4Param1]
    · left; right
      simp [ex4Param2]
    · right
      refine ⟨by simp [ex4Param3], ?_, by simp [ex4Param3]⟩
      simp only [ex4Param3, vec5_two, vec5_three]
      ring

/-- First rational structured update family $F_1(x_1, x_2, x_3) =
(\mu_1(x_1^3 - x_2^2), \mu_2(x_1 - x_2^2), 0)$ (`arXiv.tex`, line 522). -/
def ex4RepairedF1 (μ₁ μ₂ : ℚ) : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  structuredUpdate ex3Template (ex4Param1 μ₁ μ₂ ∘ ex3ParamEquiv)

/-- Repaired second rational structured update family $F_2(x_1, x_2, x_3) =
(\mu_1 x_1^3 + (1 - \mu_1) x_2^2, \mu_2 x_1 + (1 - \mu_2) x_2^2, -x_1)$ (`arXiv.tex`, line 523,
with third coordinate $-x_1 \in \mathrm{span}\{x_1\}$). -/
def ex4RepairedF2 (μ₁ μ₂ : ℚ) : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  structuredUpdate ex3Template (ex4Param2 μ₁ μ₂ ∘ ex3ParamEquiv)

/-- Repaired third rational structured update family $F_3(x_1, x_2, x_3) =
(\mu_1 x_1^3 + (1 - \mu_1) x_2^2, \mu_2 x_1 - (1 + \mu_2) x_2^2, -x_1)$ (`arXiv.tex`, line 524,
repaired to match $\mathbf{V}_3$ and $\mathrm{span}\{x_1\}$). -/
def ex4RepairedF3 (μ₁ μ₂ : ℚ) : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  structuredUpdate ex3Template (ex4Param3 μ₁ μ₂ ∘ ex3ParamEquiv)

/-- Explicit polynomial coordinates of the three repaired rational update families (`arXiv.tex`,
lines 522–524). -/
theorem ex4Repaired_coords (μ₁ μ₂ : ℚ) :
    ex4RepairedF1 μ₁ μ₂ =
      ![C μ₁ * (X 0 ^ 3 - X 1 ^ 2), C μ₂ * (X 0 - X 1 ^ 2), 0] ∧
    ex4RepairedF2 μ₁ μ₂ =
      ![C μ₁ * X 0 ^ 3 + C (1 - μ₁) * X 1 ^ 2,
        C μ₂ * X 0 + C (1 - μ₂) * X 1 ^ 2, -X 0] ∧
    ex4RepairedF3 μ₁ μ₂ =
      ![C μ₁ * X 0 ^ 3 + C (1 - μ₁) * X 1 ^ 2,
        C μ₂ * X 0 - C (1 + μ₂) * X 1 ^ 2, -X 0] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ex4RepairedF1, structuredUpdate_ex3Template]
    ext i : 1
    fin_cases i
    · simp only [Fin.zero_eta, vec3_zero, Function.comp_apply, ex3ParamEquiv_00, ex3ParamEquiv_01,
        ex4Param1, vec5_zero, vec5_one, map_neg]
      ring
    · simp only [Fin.mk_one, vec3_one, Function.comp_apply, ex3ParamEquiv_10, ex3ParamEquiv_11,
        ex4Param1, vec5_two, vec5_three, map_neg]
      ring
    · simp [ex4Param1]
  · rw [ex4RepairedF2, structuredUpdate_ex3Template]
    ext i : 1
    fin_cases i <;> simp [ex4Param2]
  · rw [ex4RepairedF3, structuredUpdate_ex3Template]
    ext i : 1
    fin_cases i
    · simp [ex4Param3]
    · simp only [Fin.mk_one, vec3_one, Function.comp_apply, ex3ParamEquiv_10, ex3ParamEquiv_11,
        ex4Param3, vec5_two, vec5_three, map_neg, map_add, map_one]
      ring
    · simp [ex4Param3]

/-- Every loop in the three repaired two-parameter rational families `ex4RepairedF1`,
`ex4RepairedF2`, and `ex4RepairedF3` satisfies both target invariants $g_1$ and $g_2$
(`arXiv.tex`, lines 520–525). -/
theorem ex4_repaired_loops_invariant (μ₁ μ₂ : ℚ) :
    (IsLoopInvariant (PolynomialLoop.unguarded ex3Init (ex4RepairedF1 μ₁ μ₂)) ex3g1 ∧
      IsLoopInvariant (PolynomialLoop.unguarded ex3Init (ex4RepairedF1 μ₁ μ₂)) ex3g2) ∧
    (IsLoopInvariant (PolynomialLoop.unguarded ex3Init (ex4RepairedF2 μ₁ μ₂)) ex3g1 ∧
      IsLoopInvariant (PolynomialLoop.unguarded ex3Init (ex4RepairedF2 μ₁ μ₂)) ex3g2) ∧
    (IsLoopInvariant (PolynomialLoop.unguarded ex3Init (ex4RepairedF3 μ₁ μ₂)) ex3g1 ∧
      IsLoopInvariant (PolynomialLoop.unguarded ex3Init (ex4RepairedF3 μ₁ μ₂)) ex3g2) := by
  have hmem : ∀ p : Fin 5 → ℚ,
      p ∈ MvPolynomial.zeroLocus ℚ (Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4}) →
      IsLoopInvariant (PolynomialLoop.unguarded ex3Init
        (structuredUpdate ex3Template (p ∘ ex3ParamEquiv))) ex3g1 ∧
      IsLoopInvariant (PolynomialLoop.unguarded ex3Init
        (structuredUpdate ex3Template (p ∘ ex3ParamEquiv))) ex3g2 := by
    intro p hp
    have hb : (p ∘ ex3ParamEquiv) ∈ coeffVariety ex3Init 1 ex3Template ex3Invariants := by
      rw [ex3_mem_coeffVariety_iff_mem_zeroLocus]
      have hc : (p ∘ ex3ParamEquiv) ∘ ex3ParamEquiv.symm = p := by
        ext k
        simp
      rwa [hc]
    rw [mem_coeffVariety_iff] at hb
    have hloop : PolynomialLoop.unguarded ex3Init
        (structuredUpdate ex3Template (p ∘ ex3ParamEquiv)) =
        structuredLoop ex3Init 1 ex3Template (p ∘ ex3ParamEquiv) := by
      ext <;> simp
    rw [hloop]
    exact ⟨by simpa using mem_invariantIdeal_iff.mp (hb 0),
      by simpa using mem_invariantIdeal_iff.mp (hb 1)⟩
  refine ⟨hmem _ ?_, hmem _ ?_, hmem _ ?_⟩
  · rw [ex4_zeroLocus_rat_eq_union_params]
    exact Or.inl (Or.inl ⟨μ₁, μ₂, rfl⟩)
  · rw [ex4_zeroLocus_rat_eq_union_params]
    exact Or.inl (Or.inr ⟨μ₁, μ₂, rfl⟩)
  · rw [ex4_zeroLocus_rat_eq_union_params]
    exact Or.inr ⟨μ₁, μ₂, rfl⟩

/-- Verbatim printed second rational map $F_2(x_1, x_2, x_3) = (\mu_1 x_1^3 + (1 - \mu_1) x_2^2,
\mu_2 x_1 + (1 - \mu_2) x_2^2, -1)$ (`arXiv.tex`, line 523). -/
def ex4PrintedF2 (μ₁ μ₂ : ℚ) : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![C μ₁ * X 0 ^ 3 + C (1 - μ₁) * X 1 ^ 2, C μ₂ * X 0 + C (1 - μ₂) * X 1 ^ 2, -1]

/-- Verbatim printed third rational map $F_3(x_1, x_2, x_3) = (\mu_1 x_1^3 - (1 + \mu_1) x_2^2,
\mu_2 x_1 + (1 - \mu_2) x_2^2, -1)$ (`arXiv.tex`, line 524). -/
def ex4PrintedF3 (μ₁ μ₂ : ℚ) : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![C μ₁ * X 0 ^ 3 - C (1 + μ₁) * X 1 ^ 2, C μ₂ * X 0 + C (1 - μ₂) * X 1 ^ 2, -1]

/-- The printed constant third coordinate $-1$ in `ex4PrintedF2` and `ex4PrintedF3` does not lie
in the template span $\mathrm{span}_{\mathbb{Q}}\{x_1\}$ (`arXiv.tex`, lines 472, 523–524). -/
theorem ex4_printed_third_coord_not_mem_span (μ₁ μ₂ : ℚ) :
    ex4PrintedF2 μ₁ μ₂ 2 ∉ Submodule.span ℚ (Set.range (ex3Template 2)) ∧
      ex4PrintedF3 μ₁ μ₂ 2 ∉ Submodule.span ℚ (Set.range (ex3Template 2)) := by
  have hnot : (-1 : MvPolynomial (Fin 3) ℚ) ∉ Submodule.span ℚ (Set.range (ex3Template 2)) := by
    have hrange : Set.range (ex3Template (K := ℚ) 2) = {X 0} := by
      ext p
      simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨?_, fun hp ↦ ⟨0, ex3Template_20.trans hp.symm⟩⟩
      rintro ⟨j, rfl⟩
      fin_cases j
      exact ex3Template_20
    rw [hrange, Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hev := congr_arg (MvPolynomial.eval (0 : Fin 3 → ℚ)) hq
    simp at hev
  exact ⟨by simpa [ex4PrintedF2] using hnot, by simpa [ex4PrintedF3] using hnot⟩

/-- Counterexample to the printed map `ex4PrintedF3` (`arXiv.tex`, line 524): for every
$\mu_1, \mu_2 \in \mathbb{Q}$, both $g_1$ and $g_2$ evaluate to $2 \neq 0$ at the first iterate
from $(1, 1, -1)$, so neither $g_1$ nor $g_2$ is an invariant of the loop. -/
theorem ex4_printed_F3_not_invariant (μ₁ μ₂ : ℚ) :
    let L := PolynomialLoop.unguarded ex3Init (ex4PrintedF3 μ₁ μ₂)
    eval (L.orbit 1) ex3g1 = 2 ∧
      eval (L.orbit 1) ex3g2 = 2 ∧
      ¬ IsLoopInvariant L ex3g1 ∧
      ¬ IsLoopInvariant L ex3g2 := by
  intro L
  have horb1 : L.orbit 1 = ![-1, 1, -1] := by
    rw [PolynomialLoop.unguarded_orbit, Function.iterate_one]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, polyEvalMap_self_apply, ex4PrintedF3, vec3_zero, ex3Init_def,
        map_sub, map_mul, map_add, map_one, map_pow, eval_C, eval_X, vec3_one]
      ring
    · simp only [Fin.mk_one, polyEvalMap_self_apply, ex4PrintedF3, vec3_one, ex3Init_def,
        map_add, map_sub, map_mul, map_one, map_pow, eval_C, eval_X, vec3_zero]
      ring
    · simp [ex4PrintedF3]
  have hg1 : eval (L.orbit 1) ex3g1 = 2 := by
    rw [horb1, ex3g1_def]
    simp only [map_sub, map_pow, eval_X, vec3_zero, vec3_one]
    norm_num
  have hg2 : eval (L.orbit 1) ex3g2 = 2 := by
    rw [horb1, ex3g2_def]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X, vec3_zero, vec3_one,
      vec3_two]
    norm_num
  refine ⟨hg1, hg2, ?_, ?_⟩
  · rw [isLoopInvariant_unguarded_iff]
    intro hall
    have h1 := hall 1
    rw [← PolynomialLoop.unguarded_orbit] at h1
    change eval (L.orbit 1) ex3g1 = 0 at h1
    rw [hg1] at h1
    norm_num at h1
  · rw [isLoopInvariant_unguarded_iff]
    intro hall
    have h1 := hall 1
    rw [← PolynomialLoop.unguarded_orbit] at h1
    change eval (L.orbit 1) ex3g2 = 0 at h1
    rw [hg2] at h1
    norm_num at h1

/-! ### Infinitude of rational and complex solutions -/

/-- The rational solution set $\mathbf{V}_{\mathbb{Q}}(P_1, P_2, P_3, P_4)$ is infinite
(`arXiv.tex`, lines 547–550). -/
theorem ex5_zeroLocus_rat_infinite :
    (MvPolynomial.zeroLocus ℚ (Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4})).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun μ : ℚ ↦ ex4Param1 μ 0) ?_ ?_
  · intro μ₁ μ₂ h
    simpa [ex4Param1] using congr_fun h 0
  · intro μ
    rw [ex4_zeroLocus_rat_eq_union_params]
    exact Or.inl (Or.inl ⟨μ, 0, rfl⟩)

/-- The complex solution variety $\mathbf{V}_{\mathbb{C}}(P_1, P_2, P_3, P_4)$ is infinite
(`arXiv.tex`, lines 547–550). -/
theorem ex5_zeroLocus_complex_infinite :
    (MvPolynomial.zeroLocus ℂ (Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4})).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun z : ℂ ↦ (![z, -z, 0, 0, 0] : Fin 5 → ℂ)) ?_ ?_
  · intro z₁ z₂ h
    simpa using congr_fun h 0
  · intro z
    rw [ex4_zeroLocus_eq_union_components]
    left; left; left; left
    simp [ex4Comp1, ex4CompIdeal1, MvPolynomial.zeroLocus_span]

end

end Papers.arxiv_2505_00620
