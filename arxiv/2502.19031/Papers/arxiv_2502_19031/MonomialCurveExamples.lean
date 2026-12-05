module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Clarke, Alexander Milner, "Computing
   all minimal Markov bases in Macaulay2", arXiv:2502.19031, https://arxiv.org/abs/2502.19031v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19031.FiberPartition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monomial-Curve Configuration Examples: $[1,2,3]$ and $[7,8,9,10]$

This module formalizes the $[1,2,3]$ and $[7,8,9,10]$ one-row monomial-curve configuration
examples from Clarke and Milner (`arXiv:2502.19031v1`) under standard Lean axioms (see also
`Papers.arxiv_2502_19031.AperyCurveExamples` for $A' = [51,52,53,54,55,56]$):

1. **Running example $A = \begin{pmatrix} 1 & 2 & 3 \end{pmatrix} \in \mathbb{Z}^{1 \times 3}$**:
   - configuration-matrix property, exact generating fibers $\{2, 3\}$, and explicit fiber graphs
     $G_2$ (two isolated vertices) and $G_3$ (one isolated vertex and one edge);
   - exact count `countMarkov = 2`, explicit enumeration of both minimal Markov bases and their
     associated polynomial ideal presentations in $k[x_0, x_1, x_2]$, indispensable set $S(A)$,
     and universal Markov basis $U(A)$ of cardinality $3$.
2. **Monomial-curve example $A = \begin{pmatrix} 7 & 8 & 9 & 10 \end{pmatrix} \in
   \mathbb{Z}^{1 \times 4}$**:
   - symbolic residue-class normal-form proof connecting all fibers, exact generating fibers
     $\{16, 17, 18, 28, 29, 30\}$, and component size profiles;
   - exact count `countMarkov = 4`, verification and completeness of all four $6$-element minimal
     Markov bases, indispensable set of cardinality $4$, and universal Markov basis of
     cardinality $8$.

## Main declarations

* `Papers.arxiv_2502_19031.matrix123`, `Papers.arxiv_2502_19031.isConfigMatrix_matrix123`,
  `Papers.arxiv_2502_19031.generatingFiberFinset_matrix123`,
  `Papers.arxiv_2502_19031.countMarkov_matrix123`,
  `Papers.arxiv_2502_19031.minimalMarkovBases_matrix123`,
  `Papers.arxiv_2502_19031.indispensableSet_matrix123`,
  `Papers.arxiv_2502_19031.universalMarkovBasis_matrix123`,
  `Papers.arxiv_2502_19031.card_universalMarkovFinset_matrix123`,
  `Papers.arxiv_2502_19031.minimalMarkovBasisIdeals_matrix123`,
  `Papers.arxiv_2502_19031.binomialSpan_indispensableSet_matrix123`,
  `Papers.arxiv_2502_19031.binomialSpan_universalMarkovBasis_matrix123`.
* `Papers.arxiv_2502_19031.matrix78910`, `Papers.arxiv_2502_19031.isConfigMatrix_matrix78910`,
  `Papers.arxiv_2502_19031.generatingFiberFinset_matrix78910`,
  `Papers.arxiv_2502_19031.countMarkov_matrix78910`,
  `Papers.arxiv_2502_19031.minimalMarkovBases_matrix78910`,
  `Papers.arxiv_2502_19031.indispensableSet_matrix78910`,
  `Papers.arxiv_2502_19031.card_universalMarkovFinset_matrix78910`.

## Source correspondence

* `main.tex` (`arXiv:2502.19031v1`), Section 1.1 (lines 105–124):
  monomial-curve configuration $[7,8,9,10]$, its minimal Markov basis count, and all $4$ explicit
  minimal bases.
* `main.tex` (`arXiv:2502.19031v1`), Section 2, Section 2.1, and
  Section 2.3 (lines 212–270, 400–427): running configuration $[1,2,3]$, generating fibers and
  fiber graphs (Figure 1), minimal Markov bases, polynomial ideal presentations (`o11`, `o12`,
  `o13`), indispensable set, and universal Markov basis.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_19031

/-! ### 1. Running Example $A = \begin{pmatrix} 1 & 2 & 3 \end{pmatrix}$ -/

section Example123

/-- The $1 \times 3$ monomial-curve configuration matrix $A = \begin{pmatrix} 1 & 2 & 3
\end{pmatrix}$. -/
def matrix123 : Matrix (Fin 1) (Fin 3) ℤ :=
  Matrix.of fun _ ↦ ![1, 2, 3]

/-- Explicit unfolding of `matrix123`. -/
theorem matrix123_def : matrix123 = Matrix.of fun _ ↦ ![1, 2, 3] := by
  rfl

/-- Entry evaluation of `matrix123`. -/
@[simp, grind =]
theorem matrix123_apply (i : Fin 1) (j : Fin 3) : matrix123 i j = (![1, 2, 3] : Fin 3 → ℤ) j := by
  rfl

/-- `matrix123` is a configuration matrix ($\ker(A) \cap \mathbb{N}^3 = \{0\}$). -/
theorem isConfigMatrix_matrix123 : IsConfigMatrix matrix123 :=
  isConfigMatrix_of_pos_oneRow (fun j ↦ matrix123_apply 0 j) fun j ↦ by
    fin_cases j <;> decide

private lemma mem_fiberFinset_matrix123_iff {d : ℤ} {u : Fin 3 →₀ ℕ} :
    u ∈ fiberFinset isConfigMatrix_matrix123 (fun _ ↦ d) ↔
      (u 0 : ℤ) + 2 * (u 1 : ℤ) + 3 * (u 2 : ℤ) = d := by
  rw [mem_fiberFinset_oneRow_iff isConfigMatrix_matrix123 (fun j ↦ matrix123_apply 0 j),
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul]

private def baseMoves123 : Finset (Fin 3 → ℤ) :=
  {![2, -1, 0], ![3, 0, -1]}

private lemma baseMoves123_subset_intKer :
    (baseMoves123 : Set (Fin 3 → ℤ)) ⊆ intKer matrix123 := by
  intro z hz
  rw [Finset.mem_coe, baseMoves123, Finset.mem_insert, Finset.mem_singleton] at hz
  rw [SetLike.mem_coe, mem_intKer_oneRow_iff (fun j ↦ matrix123_apply 0 j), Fin.sum_univ_three]
  rcases hz with rfl | rfl <;> decide

private lemma normalForm_reach_matrix123 (u : Fin 3 →₀ ℕ) :
    ∃ v : Fin 3 →₀ ℕ, (v 1 = 0 ∧ v 2 = 0) ∧
      FiberReach matrix123 (baseMoves123 : Set (Fin 3 → ℤ)) u v := by
  suffices ∀ m : ℕ, ∀ w : Fin 3 →₀ ℕ, w 1 + w 2 = m →
      ∃ v : Fin 3 →₀ ℕ, (v 1 = 0 ∧ v 2 = 0) ∧
        FiberReach matrix123 (baseMoves123 : Set (Fin 3 → ℤ)) w v from
    this (u 1 + u 2) u rfl
  intro m
  induction m with
  | zero => exact fun w hw ↦ ⟨w, ⟨by omega, by omega⟩, .refl w⟩
  | succ m ih =>
    intro w hw
    by_cases hw1 : 0 < w 1
    · have hstep : FiberReach matrix123 (baseMoves123 : Set (Fin 3 → ℤ)) w
          (stepAdd w ![2, -1, 0]) := by
        refine fiberReach_stepAdd baseMoves123_subset_intKer (by simp [baseMoves123]) fun j ↦ ?_
        fin_cases j <;> dsimp <;> omega
      obtain ⟨v, hv0, hreach⟩ := ih (stepAdd w ![2, -1, 0])
        (by simp only [stepAdd_apply]; dsimp; omega)
      exact ⟨v, hv0, hstep.trans hreach⟩
    · have hw2 : 0 < w 2 := by omega
      have hstep : FiberReach matrix123 (baseMoves123 : Set (Fin 3 → ℤ)) w
          (stepAdd w ![3, 0, -1]) := by
        refine fiberReach_stepAdd baseMoves123_subset_intKer (by simp [baseMoves123]) fun j ↦ ?_
        fin_cases j <;> dsimp <;> omega
      obtain ⟨v, hv0, hreach⟩ := ih (stepAdd w ![3, 0, -1])
        (by simp only [stepAdd_apply]; dsimp; omega)
      exact ⟨v, hv0, hstep.trans hreach⟩

private lemma moveGraph_baseMoves123_connected :
    ∀ t ∈ affineSemigroup matrix123,
      (moveGraph matrix123 (baseMoves123 : Set (Fin 3 → ℤ)) t).Connected := by
  refine moveGraph_connected_of_normalForm normalForm_reach_matrix123 ?_
  intro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ hdeg
  have h0 : ∑ j : Fin 3, (![1, 2, 3] : Fin 3 → ℤ) j * (u j : ℤ) =
      ∑ j : Fin 3, (![1, 2, 3] : Fin 3 → ℤ) j * (v j : ℤ) := by
    have := congr_fun hdeg 0
    rwa [configMul_oneRow_eq (fun j ↦ matrix123_apply 0 j),
      configMul_oneRow_eq (fun j ↦ matrix123_apply 0 j)] at this
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul] at h0
  ext j
  fin_cases j <;> dsimp <;> omega

/-- The $2$-fiber of `matrix123` consists of $(2, 0, 0)$ and $(0, 1, 0)$. -/
theorem fiberFinset_matrix123_two :
    fiberFinset isConfigMatrix_matrix123 (fun _ ↦ 2) =
      {Finsupp.equivFunOnFinite.symm ![2, 0, 0], Finsupp.equivFunOnFinite.symm ![0, 1, 0]} := by
  ext u
  rw [mem_fiberFinset_matrix123_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hu
    have hcases : (u 0 = 2 ∧ u 1 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 0) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; ext j; fin_cases j <;> simp [h0, h1, h2]
    · right; ext j; fin_cases j <;> simp [h0, h1, h2]
  · rintro (rfl | rfl) <;> simp

/-- Both vertices $(2, 0, 0)$ and $(0, 1, 0)$ of the $2$-fiber graph of `matrix123` are
isolated. -/
theorem fiberGraph_matrix123_two_eq_bot :
    fiberGraph matrix123 (fun _ ↦ 2) = ⊥ := by
  ext u v
  rw [fiberGraph_adj, SimpleGraph.bot_adj, iff_false]
  rintro ⟨hne, j, huj, hvj⟩
  have hu : u.1 ∈ fiberFinset isConfigMatrix_matrix123 (fun _ ↦ 2) :=
    (mem_fiberFinset_iff isConfigMatrix_matrix123).mpr (mem_fiberSet_iff.mp u.2)
  have hv : v.1 ∈ fiberFinset isConfigMatrix_matrix123 (fun _ ↦ 2) :=
    (mem_fiberFinset_iff isConfigMatrix_matrix123).mpr (mem_fiberSet_iff.mp v.2)
  rw [fiberFinset_matrix123_two, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with hu_eq | hu_eq <;> rcases hv with hv_eq | hv_eq
  · exact hne (Subtype.ext (hu_eq.trans hv_eq.symm))
  · rw [hu_eq] at huj; rw [hv_eq] at hvj; fin_cases j <;> simp at huj hvj
  · rw [hu_eq] at huj; rw [hv_eq] at hvj; fin_cases j <;> simp at huj hvj
  · exact hne (Subtype.ext (hu_eq.trans hv_eq.symm))

/-- The $3$-fiber of `matrix123` consists of $(0, 0, 1)$, $(1, 1, 0)$, and $(3, 0, 0)$. -/
theorem fiberFinset_matrix123_three :
    fiberFinset isConfigMatrix_matrix123 (fun _ ↦ 3) =
      {Finsupp.equivFunOnFinite.symm ![0, 0, 1],
       Finsupp.equivFunOnFinite.symm ![1, 1, 0],
       Finsupp.equivFunOnFinite.symm ![3, 0, 0]} := by
  ext u
  rw [mem_fiberFinset_matrix123_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hu
    have hcases : (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 1) ∨ (u 0 = 1 ∧ u 1 = 1 ∧ u 2 = 0) ∨
        (u 0 = 3 ∧ u 1 = 0 ∧ u 2 = 0) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; ext j; fin_cases j <;> simp [h0, h1, h2]
    · right; left; ext j; fin_cases j <;> simp [h0, h1, h2]
    · right; right; ext j; fin_cases j <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl) <;> simp

/-- Complete edge characterization of the $3$-fiber graph of `matrix123`: $(0, 0, 1)$ is isolated
and $(1, 1, 0) \sim (3, 0, 0)$ is the unique edge. -/
theorem fiberGraph_matrix123_three_adj (u v : fiberSet matrix123 (fun _ ↦ 3)) :
    (fiberGraph matrix123 (fun _ ↦ 3)).Adj u v ↔
      s(u.1, v.1) =
        s(Finsupp.equivFunOnFinite.symm ![1, 1, 0], Finsupp.equivFunOnFinite.symm ![3, 0, 0]) := by
  have hu : u.1 ∈ fiberFinset isConfigMatrix_matrix123 (fun _ ↦ 3) :=
    (mem_fiberFinset_iff isConfigMatrix_matrix123).mpr (mem_fiberSet_iff.mp u.2)
  have hv : v.1 ∈ fiberFinset isConfigMatrix_matrix123 (fun _ ↦ 3) :=
    (mem_fiberFinset_iff isConfigMatrix_matrix123).mpr (mem_fiberSet_iff.mp v.2)
  rw [fiberFinset_matrix123_three] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rw [fiberGraph_adj, Sym2.eq_iff]
  constructor
  · rintro ⟨hne, j, huj, hvj⟩
    rcases hu with hu_eq | hu_eq | hu_eq <;> rcases hv with hv_eq | hv_eq | hv_eq
    · exact (hne (Subtype.ext (hu_eq.trans hv_eq.symm))).elim
    · exfalso; rw [hu_eq] at huj; rw [hv_eq] at hvj; fin_cases j <;> simp at huj hvj
    · exfalso; rw [hu_eq] at huj; rw [hv_eq] at hvj; fin_cases j <;> simp at huj hvj
    · exfalso; rw [hu_eq] at huj; rw [hv_eq] at hvj; fin_cases j <;> simp at huj hvj
    · exact (hne (Subtype.ext (hu_eq.trans hv_eq.symm))).elim
    · exact Or.inl ⟨hu_eq, hv_eq⟩
    · exfalso; rw [hu_eq] at huj; rw [hv_eq] at hvj; fin_cases j <;> simp at huj hvj
    · exact Or.inr ⟨hu_eq, hv_eq⟩
    · exact (hne (Subtype.ext (hu_eq.trans hv_eq.symm))).elim
  · rintro (⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩)
    · refine ⟨fun h ↦ ?_, 0, by rw [hu_eq]; simp, by rw [hv_eq]; simp⟩
      have h0 := congrArg (fun x : Fin 3 →₀ ℕ ↦ x 0)
        (hu_eq.symm.trans ((Subtype.ext_iff.mp h).trans hv_eq))
      simp at h0
    · refine ⟨fun h ↦ ?_, 0, by rw [hu_eq]; simp, by rw [hv_eq]; simp⟩
      have h0 := congrArg (fun x : Fin 3 →₀ ℕ ↦ x 0)
        (hu_eq.symm.trans ((Subtype.ext_iff.mp h).trans hv_eq))
      simp at h0

private noncomputable def part123_two :
    FiberPartition isConfigMatrix_matrix123 (fun _ ↦ 2) 2 :=
  fiberPartitionDiscrete isConfigMatrix_matrix123 (by decide) ![![2, 0, 0], ![0, 1, 0]]
    (fun u ↦ by
      rw [fiberFinset_matrix123_two, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩),
        fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [Or.inl hi, Or.inr hi]⟩)
    (by decide)

private noncomputable def part123_three :
    FiberPartition isConfigMatrix_matrix123 (fun _ ↦ 3) 2 :=
  fiberPartitionTwoParts isConfigMatrix_matrix123 (by decide)
    {![0, 0, 1]} {![1, 1, 0], ![3, 0, 0]}
    (by simp) (by simp) 2 0
    (by intro v hv; simp only [Finset.mem_singleton] at hv; subst hv; decide)
    (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> decide)
    (by intro v₀ hv₀ v₁ hv₁ k
        simp only [Finset.mem_singleton, Finset.mem_insert] at hv₀ hv₁
        subst hv₀; rcases hv₁ with rfl | rfl <;> fin_cases k <;> decide)
    (fun u ↦ by
      rw [fiberFinset_matrix123_three, ← mem_map_expEmb_iff, ← mem_map_expEmb_iff]
      simp [expEmb_eq_symm])

/-- The generating fibers of `matrix123` are exact $A$-degrees $2$ and $3$. -/
theorem generatingFiberFinset_matrix123 :
    generatingFiberFinset isConfigMatrix_matrix123 = {fun _ ↦ 2, fun _ ↦ 3} := by
  apply Finset.Subset.antisymm
  · intro t ht
    have hsub := generatingFiberFinset_subset_image_moveDeg isConfigMatrix_matrix123
      moveGraph_baseMoves123_connected ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hsub
    rw [baseMoves123, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hz with rfl | rfl
    · left
      rw [moveDeg_oneRow_eq (fun j ↦ matrix123_apply 0 j), fin1_fun_eq_iff, Fin.sum_univ_three]
      decide
    · right
      rw [moveDeg_oneRow_eq (fun j ↦ matrix123_apply 0 j), fin1_fun_eq_iff, Fin.sum_univ_three]
      decide
  · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨part123_two.mem_generatingFiberFinset le_rfl,
      part123_three.mem_generatingFiberFinset le_rfl⟩

/-- `matrix123` has exactly $2$ minimal Markov bases (`countMarkov = 2`). -/
theorem countMarkov_matrix123 : countMarkov isConfigMatrix_matrix123 = 2 := by
  have hne : (fun _ : Fin 1 ↦ (2 : ℤ)) ≠ (fun _ ↦ 3) := fun h ↦ by
    have := congr_fun h 0; omega
  rw [countMarkov_def, generatingFiberFinset_matrix123, Finset.prod_pair hne,
    part123_two.fiberMarkovFactor_eq, part123_three.fiberMarkovFactor_eq]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, part123_two, part123_three,
    fiberPartitionDiscrete_parts, fiberPartitionTwoParts_parts_zero,
    fiberPartitionTwoParts_parts_one, Finset.card_singleton, Finset.card_map]
  have hc : ({![1, 1, 0], ![3, 0, 0]} : Finset (Fin 3 → ℕ)).card = 2 := by decide
  rw [hc]
  norm_num

private lemma moveBinomial_2m10 (k : Type*) [CommRing k] :
    moveBinomial k (![2, -1, 0] : Fin 3 → ℤ) =
      MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 := by
  rw [moveBinomial_def]
  have hp : posPart (![2, -1, 0] : Fin 3 → ℤ) = Finsupp.single 0 2 := by
    ext j; fin_cases j <;> simp
  have hn : negPart (![2, -1, 0] : Fin 3 → ℤ) = Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  rw [hp, hn, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X]

private lemma moveBinomial_30m1 (k : Type*) [CommRing k] :
    moveBinomial k (![3, 0, -1] : Fin 3 → ℤ) =
      MvPolynomial.X 0 ^ 3 - MvPolynomial.X 2 := by
  rw [moveBinomial_def]
  have hp : posPart (![3, 0, -1] : Fin 3 → ℤ) = Finsupp.single 0 3 := by
    ext j; fin_cases j <;> simp
  have hn : negPart (![3, 0, -1] : Fin 3 → ℤ) = Finsupp.single 2 1 := by
    ext j; fin_cases j <;> simp
  rw [hp, hn, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X]

private lemma moveBinomial_11m1 (k : Type*) [CommRing k] :
    moveBinomial k (![1, 1, -1] : Fin 3 → ℤ) =
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 := by
  rw [moveBinomial_def]
  have hp : posPart (![1, 1, -1] : Fin 3 → ℤ) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  have hn : negPart (![1, 1, -1] : Fin 3 → ℤ) = Finsupp.single 2 1 := by
    ext j; fin_cases j <;> simp
  rw [hp, hn, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-- The binomials $x_0^2 - x_1$ and $x_0^3 - x_2$ generate `matrixToricIdeal k matrix123`. -/
theorem span_binomials_fst_eq_matrixToricIdeal_matrix123 (k : Type*) [CommRing k] :
    Ideal.span {MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1,
      MvPolynomial.X 0 ^ 3 - MvPolynomial.X 2} = matrixToricIdeal k matrix123 := by
  rcases subsingleton_or_nontrivial k with _ | _
  · exact Subsingleton.elim _ _
  · have himg : moveBinomial k '' (baseMoves123 : Set (Fin 3 → ℤ)) =
        {MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1,
         MvPolynomial.X 0 ^ 3 - MvPolynomial.X 2} := by
      simp [baseMoves123, moveBinomial_2m10, moveBinomial_30m1]
    rw [← himg]
    exact (diaconis_sturmfels_markov_iff baseMoves123_subset_intKer).mpr
      moveGraph_baseMoves123_connected

/-- The binomials $x_0^2 - x_1$ and $x_0 x_1 - x_2$ generate `matrixToricIdeal k matrix123`. -/
theorem span_binomials_snd_eq_matrixToricIdeal_matrix123 (k : Type*) [CommRing k] :
    Ideal.span {MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1,
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2} = matrixToricIdeal k matrix123 := by
  rw [← span_binomials_fst_eq_matrixToricIdeal_matrix123 k]
  apply le_antisymm <;> rw [Ideal.span_le]
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp'
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hp']
      have hrel : (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 - MvPolynomial.X 2 :
            MvPolynomial (Fin 3) k) =
          -MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) +
            (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 2) := by ring
      rw [hrel]
      exact Submodule.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp'
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hp']
      have hrel : (MvPolynomial.X (0 : Fin 3) ^ 3 - MvPolynomial.X 2 :
            MvPolynomial (Fin 3) k) =
          MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) +
            (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2) := by ring
      rw [hrel]
      exact Submodule.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma sum_degSlice_matrix123 :
    (∑ t ∈ generatingFiberFinset isConfigMatrix_matrix123,
      (Fintype.card (FiberComp isConfigMatrix_matrix123 t) - 1)) = 2 := by
  have hne : (fun _ : Fin 1 ↦ (2 : ℤ)) ≠ (fun _ ↦ 3) := fun h ↦ by
    have := congr_fun h 0; omega
  rw [generatingFiberFinset_matrix123, Finset.sum_pair hne, part123_two.card_fiberComp,
    part123_three.card_fiberComp]

/-- First minimal Markov basis $\{ (2, -1, 0), (3, 0, -1) \}$ of `matrix123`. -/
theorem isMinimalMarkovBasis_matrix123_fst (k : Type*) [CommRing k] [Nontrivial k] :
    IsMinimalMarkovBasis k matrix123 {moveToPair ![2, -1, 0], moveToPair ![3, 0, -1]} := by
  have himg : ({moveToPair (![2, -1, 0] : Fin 3 → ℤ), moveToPair ![3, 0, -1]} : Set _) =
      moveToPair '' (baseMoves123 : Set (Fin 3 → ℤ)) := by
    simp [baseMoves123]
  have hMB : IsMarkovBasis k matrix123 {moveToPair ![2, -1, 0], moveToPair ![3, 0, -1]} := by
    rw [himg]
    refine (isMarkovBasis_image_moveToPair_iff baseMoves123_subset_intKer ?_).mpr
      moveGraph_baseMoves123_connected
    simp only [Finset.mem_coe, baseMoves123, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> { have := congr_fun h 0; norm_num at this }
  refine isMinimalMarkovBasis_of_isMarkovBasis_and_ncard isConfigMatrix_matrix123 hMB
    ((Set.finite_singleton _).insert _) ?_
  rw [sum_degSlice_matrix123]
  exact Set.ncard_insert_le _ _ |>.trans (by simp)

/-- Second minimal Markov basis $\{ (2, -1, 0), (1, 1, -1) \}$ of `matrix123`. -/
theorem isMinimalMarkovBasis_matrix123_snd (k : Type*) [CommRing k] [Nontrivial k] :
    IsMinimalMarkovBasis k matrix123 {moveToPair ![2, -1, 0], moveToPair ![1, 1, -1]} := by
  let M₂ : Set (Fin 3 → ℤ) := {![2, -1, 0], ![1, 1, -1]}
  have himg : ({moveToPair (![2, -1, 0] : Fin 3 → ℤ), moveToPair ![1, 1, -1]} : Set _) =
      moveToPair '' M₂ := by
    simp [M₂]
  have hM₂_ker : M₂ ⊆ intKer matrix123 := by
    rintro z (rfl | rfl) <;>
      { rw [SetLike.mem_coe, mem_intKer_oneRow_iff (fun j ↦ matrix123_apply 0 j),
          Fin.sum_univ_three]
        decide }
  have hMB : IsMarkovBasis k matrix123 {moveToPair ![2, -1, 0], moveToPair ![1, 1, -1]} := by
    rw [himg, isMarkovBasis_def]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine (moveToPair_mem_toricPairs_iff (hM₂_ker hz)).mpr fun hz0 ↦ ?_
      rcases hz with rfl | rfl <;> { have := congr_fun hz0 0; norm_num at this }
    · rw [binomialSpan_image_moveToPair]
      have hspan_img : moveBinomial k '' M₂ =
          {MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1,
           MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2} := by
        simp [M₂, moveBinomial_2m10, moveBinomial_11m1]
      rw [hspan_img, span_binomials_snd_eq_matrixToricIdeal_matrix123]
  refine isMinimalMarkovBasis_of_isMarkovBasis_and_ncard isConfigMatrix_matrix123 hMB
    ((Set.finite_singleton _).insert _) ?_
  rw [sum_degSlice_matrix123]
  exact Set.ncard_insert_le _ _ |>.trans (by simp)

/-- Exact classification of all minimal Markov bases of `matrix123` over any nontrivial
commutative ring `k`. -/
theorem minimalMarkovBases_matrix123 (k : Type*) [CommRing k] [Nontrivial k] :
    {B | IsMinimalMarkovBasis k matrix123 B} =
      {{moveToPair ![2, -1, 0], moveToPair ![3, 0, -1]},
       {moveToPair ![2, -1, 0], moveToPair ![1, 1, -1]}} := by
  classical
  let B₁ : Set (Sym2 (Fin 3 →₀ ℕ)) := {moveToPair ![2, -1, 0], moveToPair ![3, 0, -1]}
  let B₂ : Set (Sym2 (Fin 3 →₀ ℕ)) := {moveToPair ![2, -1, 0], moveToPair ![1, 1, -1]}
  have hB_ne : B₁ ≠ B₂ := by
    intro heq
    have hm : moveToPair (![3, 0, -1] : Fin 3 → ℤ) ∈ B₂ := heq ▸ Set.mem_insert_of_mem _ rfl
    simp only [B₂, Set.mem_insert_iff, Set.mem_singleton_iff, moveToPair_eq_iff] at hm
    rcases hm with (h | h) | (h | h) <;> { have := congr_fun h 0; norm_num at this }
  have hfin_eq : minimalMarkovBasesFinset k isConfigMatrix_matrix123 = {B₁, B₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff,
        mem_minimalMarkovBasesFinset_iff, mem_minimalMarkovBasesFinset_iff]
      exact ⟨isMinimalMarkovBasis_matrix123_fst k, isMinimalMarkovBasis_matrix123_snd k⟩
    · rw [card_minimalMarkovBasesFinset, countMarkov_matrix123, Finset.card_pair hB_ne]
  ext B
  change B ∈ {B | IsMinimalMarkovBasis k matrix123 B} ↔ B ∈ ({B₁, B₂} : Set _)
  rw [Set.mem_ofPred_eq, ← mem_minimalMarkovBasesFinset_iff k isConfigMatrix_matrix123, hfin_eq]
  simp

/-- The indispensable set of `matrix123` is the singleton $\{(2, -1, 0)\}$ (corresponding to
$x_0^2 - x_1$). -/
theorem indispensableSet_matrix123 (k : Type*) [CommRing k] [Nontrivial k] :
    indispensableSet k matrix123 = {moveToPair ![2, -1, 0]} := by
  rw [indispensableSet_def, minimalMarkovBases_matrix123, Set.sInter_insert, Set.sInter_singleton]
  ext b
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, h₂⟩
    · rfl
    · rcases h₂ with h | h
      · exact h
      · rw [moveToPair_eq_iff] at h
        rcases h with h0 | h0 <;> { have := congr_fun h0 0; norm_num at this }
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- The universal Markov basis of `matrix123` consists of the three moves $(2, -1, 0)$,
$(3, 0, -1)$, and $(1, 1, -1)$. -/
theorem universalMarkovBasis_matrix123 (k : Type*) [CommRing k] [Nontrivial k] :
    universalMarkovBasis k matrix123 =
      {moveToPair ![2, -1, 0], moveToPair ![3, 0, -1], moveToPair ![1, 1, -1]} := by
  rw [universalMarkovBasis_def, minimalMarkovBases_matrix123, Set.sUnion_insert,
    Set.sUnion_singleton]
  ext b
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The universal Markov basis finset of `matrix123` has cardinality $3$. -/
theorem card_universalMarkovFinset_matrix123 :
    (universalMarkovFinset isConfigMatrix_matrix123).card = 3 := by
  have hne : (fun _ : Fin 1 ↦ (2 : ℤ)) ≠ (fun _ ↦ 3) := fun h ↦ by
    have := congr_fun h 0; omega
  rw [card_universalMarkovFinset, generatingFiberFinset_matrix123, Finset.sum_pair hne,
    part123_two.universalSlice_eq, part123_three.universalSlice_eq]
  simp only [Fin.sum_univ_two, part123_two, part123_three, fiberPartitionDiscrete_parts,
    fiberPartitionTwoParts_parts_zero, fiberPartitionTwoParts_parts_one, Finset.card_singleton,
    Finset.card_map]
  have hc : ({![1, 1, 0], ![3, 0, 0]} : Finset (Fin 3 → ℕ)).card = 2 := by decide
  rw [hc]
  norm_num

/-- Over any nontrivial commutative ring `k`, the universal Markov basis of `matrix123` has
cardinality $3$. -/
theorem ncard_universalMarkovBasis_matrix123 (k : Type*) [CommRing k] [Nontrivial k] :
    (universalMarkovBasis k matrix123).ncard = 3 := by
  rw [← coe_universalMarkovFinset_eq_universalMarkovBasis isConfigMatrix_matrix123,
    Set.ncard_coe_finset, card_universalMarkovFinset_matrix123]

/-- Polynomial output `markovBases(A, R)` (`o11`): every minimal Markov basis of `matrix123` spans
`Ideal.span {X 0 ^ 2 - X 1, X 0 ^ 3 - X 2} = Ideal.span {X 0 ^ 2 - X 1, X 0 * X 1 - X 2}`. -/
theorem minimalMarkovBasisIdeals_matrix123 (k : Type*) [CommRing k] [Nontrivial k] :
    (binomialSpan k '' {B | IsMinimalMarkovBasis k matrix123 B}) =
      {Ideal.span {MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1,
         MvPolynomial.X 0 ^ 3 - MvPolynomial.X 2},
       Ideal.span {MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1,
         MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2}} := by
  rw [minimalMarkovBases_matrix123, Set.image_pair]
  have h1 : binomialSpan k {moveToPair (![2, -1, 0] : Fin 3 → ℤ), moveToPair ![3, 0, -1]} =
      Ideal.span {MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1,
        MvPolynomial.X 0 ^ 3 - MvPolynomial.X 2} := by
    rw [((isMarkovBasis_def _ _ _).mp
        (isMinimalMarkovBasis_iff.mp (isMinimalMarkovBasis_matrix123_fst k)).1).2,
      span_binomials_fst_eq_matrixToricIdeal_matrix123]
  have h2 : binomialSpan k {moveToPair (![2, -1, 0] : Fin 3 → ℤ), moveToPair ![1, 1, -1]} =
      Ideal.span {MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1,
        MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2} := by
    rw [((isMarkovBasis_def _ _ _).mp
        (isMinimalMarkovBasis_iff.mp (isMinimalMarkovBasis_matrix123_snd k)).1).2,
      span_binomials_snd_eq_matrixToricIdeal_matrix123]
  rw [h1, h2]

/-- Polynomial output `toricIndispensableSet(A, R)` (`o12`): the indispensable set of `matrix123`
generates the principal ideal `Ideal.span {X 0 ^ 2 - X 1}`. -/
theorem binomialSpan_indispensableSet_matrix123 (k : Type*) [CommRing k] [Nontrivial k] :
    binomialSpan k (indispensableSet k matrix123) =
      Ideal.span {MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1} := by
  rw [indispensableSet_matrix123, ← Set.image_singleton, binomialSpan_image_moveToPair,
    Set.image_singleton, moveBinomial_2m10]

/-- Polynomial output `toricUniversalMarkov(A, R)` (`o13`): the universal Markov basis of
`matrix123` generates `Ideal.span {X 0 ^ 2 - X 1, X 0 ^ 3 - X 2, X 0 * X 1 - X 2}`. -/
theorem binomialSpan_universalMarkovBasis_matrix123 (k : Type*) [CommRing k] [Nontrivial k] :
    binomialSpan k (universalMarkovBasis k matrix123) =
      Ideal.span {MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1,
        MvPolynomial.X 0 ^ 3 - MvPolynomial.X 2,
        MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2} := by
  have himg : ({moveToPair (![2, -1, 0] : Fin 3 → ℤ), moveToPair ![3, 0, -1],
      moveToPair ![1, 1, -1]} : Set _) =
      moveToPair '' ({![2, -1, 0], ![3, 0, -1], ![1, 1, -1]} : Set (Fin 3 → ℤ)) := by simp
  rw [universalMarkovBasis_matrix123, himg, binomialSpan_image_moveToPair]
  simp [moveBinomial_2m10, moveBinomial_30m1, moveBinomial_11m1]

end Example123

/-! ### 2. Monomial-Curve Example $A = \begin{pmatrix} 7 & 8 & 9 & 10 \end{pmatrix}$ -/

section Example78910

/-- The $1 \times 4$ monomial-curve configuration matrix $A = \begin{pmatrix} 7 & 8 & 9 & 10
\end{pmatrix}$. -/
def matrix78910 : Matrix (Fin 1) (Fin 4) ℤ :=
  Matrix.of fun _ ↦ ![7, 8, 9, 10]

/-- Explicit unfolding of `matrix78910`. -/
theorem matrix78910_def : matrix78910 = Matrix.of fun _ ↦ ![7, 8, 9, 10] := by
  rfl

/-- Entry evaluation of `matrix78910`. -/
@[simp, grind =]
theorem matrix78910_apply (i : Fin 1) (j : Fin 4) :
    matrix78910 i j = (![7, 8, 9, 10] : Fin 4 → ℤ) j := by
  rfl

/-- `matrix78910` is a configuration matrix ($\ker(A) \cap \mathbb{N}^4 = \{0\}$). -/
theorem isConfigMatrix_matrix78910 : IsConfigMatrix matrix78910 :=
  isConfigMatrix_of_pos_oneRow (fun j ↦ matrix78910_apply 0 j) fun j ↦ by
    fin_cases j <;> decide

private lemma mem_fiberFinset_matrix78910_iff {d : ℤ} {u : Fin 4 →₀ ℕ} :
    u ∈ fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ d) ↔
      7 * (u 0 : ℤ) + 8 * (u 1 : ℤ) + 9 * (u 2 : ℤ) + 10 * (u 3 : ℤ) = d := by
  rw [mem_fiberFinset_oneRow_iff isConfigMatrix_matrix78910 (fun j ↦ matrix78910_apply 0 j),
    Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

/-- First minimal Markov move set of `matrix78910`. -/
def markovMoves78910_1 : Finset (Fin 4 → ℤ) :=
  {![-1, 2, -1, 0], ![-1, 1, 1, -1], ![0, -1, 2, -1],
   ![4, 0, -2, -1], ![3, 1, -1, -2], ![3, 0, 1, -3]}

/-- Explicit unfolding of `markovMoves78910_1`. -/
theorem markovMoves78910_1_def : markovMoves78910_1 =
    {![-1, 2, -1, 0], ![-1, 1, 1, -1], ![0, -1, 2, -1],
     ![4, 0, -2, -1], ![3, 1, -1, -2], ![3, 0, 1, -3]} := by
  rfl

/-- Second minimal Markov move set of `matrix78910`. -/
def markovMoves78910_2 : Finset (Fin 4 → ℤ) :=
  {![-1, 2, -1, 0], ![-1, 1, 1, -1], ![0, -1, 2, -1],
   ![4, 0, -2, -1], ![3, 1, -1, -2], ![2, 2, 0, -3]}

/-- Explicit unfolding of `markovMoves78910_2`. -/
theorem markovMoves78910_2_def : markovMoves78910_2 =
    {![-1, 2, -1, 0], ![-1, 1, 1, -1], ![0, -1, 2, -1],
     ![4, 0, -2, -1], ![3, 1, -1, -2], ![2, 2, 0, -3]} := by
  rfl

/-- Third minimal Markov move set of `matrix78910`. -/
def markovMoves78910_3 : Finset (Fin 4 → ℤ) :=
  {![-1, 2, -1, 0], ![-1, 1, 1, -1], ![0, -1, 2, -1],
   ![4, -1, 0, -2], ![3, 1, -1, -2], ![3, 0, 1, -3]}

/-- Explicit unfolding of `markovMoves78910_3`. -/
theorem markovMoves78910_3_def : markovMoves78910_3 =
    {![-1, 2, -1, 0], ![-1, 1, 1, -1], ![0, -1, 2, -1],
     ![4, -1, 0, -2], ![3, 1, -1, -2], ![3, 0, 1, -3]} := by
  rfl

/-- Fourth minimal Markov move set of `matrix78910`. -/
def markovMoves78910_4 : Finset (Fin 4 → ℤ) :=
  {![-1, 2, -1, 0], ![-1, 1, 1, -1], ![0, -1, 2, -1],
   ![4, -1, 0, -2], ![3, 1, -1, -2], ![2, 2, 0, -3]}

/-- Explicit unfolding of `markovMoves78910_4`. -/
theorem markovMoves78910_4_def : markovMoves78910_4 =
    {![-1, 2, -1, 0], ![-1, 1, 1, -1], ![0, -1, 2, -1],
     ![4, -1, 0, -2], ![3, 1, -1, -2], ![2, 2, 0, -3]} := by
  rfl

private lemma spec_78910_1 :
    (markovMoves78910_1 : Set (Fin 4 → ℤ)) ⊆ intKer matrix78910 ∧
      (0 : Fin 4 → ℤ) ∉ (markovMoves78910_1 : Set (Fin 4 → ℤ)) ∧ markovMoves78910_1.card = 6 :=
  oneRow_moves_spec (fun j ↦ matrix78910_apply 0 j) markovMoves78910_1 6 (by decide)

private lemma spec_78910_2 :
    (markovMoves78910_2 : Set (Fin 4 → ℤ)) ⊆ intKer matrix78910 ∧
      (0 : Fin 4 → ℤ) ∉ (markovMoves78910_2 : Set (Fin 4 → ℤ)) ∧ markovMoves78910_2.card = 6 :=
  oneRow_moves_spec (fun j ↦ matrix78910_apply 0 j) markovMoves78910_2 6 (by decide)

private lemma spec_78910_3 :
    (markovMoves78910_3 : Set (Fin 4 → ℤ)) ⊆ intKer matrix78910 ∧
      (0 : Fin 4 → ℤ) ∉ (markovMoves78910_3 : Set (Fin 4 → ℤ)) ∧ markovMoves78910_3.card = 6 :=
  oneRow_moves_spec (fun j ↦ matrix78910_apply 0 j) markovMoves78910_3 6 (by decide)

private lemma spec_78910_4 :
    (markovMoves78910_4 : Set (Fin 4 → ℤ)) ⊆ intKer matrix78910 ∧
      (0 : Fin 4 → ℤ) ∉ (markovMoves78910_4 : Set (Fin 4 → ℤ)) ∧ markovMoves78910_4.card = 6 :=
  oneRow_moves_spec (fun j ↦ matrix78910_apply 0 j) markovMoves78910_4 6 (by decide)

private def isNF78910 (u : Fin 4 →₀ ℕ) : Prop :=
  (u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0) ∨ (u 1 = 1 ∧ u 2 = 0 ∧ u 3 = 0) ∨
    (u 1 = 0 ∧ u 2 = 1 ∧ u 3 = 0) ∨ (u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 1) ∨
    (u 1 = 0 ∧ u 2 = 2 ∧ u 3 = 0) ∨ (u 1 = 0 ∧ u 2 = 1 ∧ u 3 = 1) ∨
    (u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 2)

private lemma normalForm_reach_matrix78910 (u : Fin 4 →₀ ℕ) :
    ∃ v : Fin 4 →₀ ℕ, isNF78910 v ∧
      FiberReach matrix78910 (markovMoves78910_1 : Set (Fin 4 → ℤ)) u v := by
  suffices ∀ m : ℕ, ∀ w : Fin 4 →₀ ℕ, w 1 + w 2 + w 3 = m →
      ∃ v : Fin 4 →₀ ℕ, isNF78910 v ∧
        FiberReach matrix78910 (markovMoves78910_1 : Set (Fin 4 → ℤ)) w v from
    this (u 1 + u 2 + u 3) u rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w hm
    have hker := spec_78910_1.1
    by_cases h1 : 2 ≤ w 1
    · let w' := stepAdd w (-![-1, 2, -1, 0])
      have hs : FiberReach matrix78910 (markovMoves78910_1 : Set _) w w' :=
        fiberReach_stepSub hker (by simp [markovMoves78910_1])
          fun j ↦ by fin_cases j <;> dsimp <;> omega
      obtain ⟨v, hv, hr⟩ := ih (w' 1 + w' 2 + w' 3)
        (by dsimp [w']; simp only [stepAdd_apply, Pi.neg_apply]; dsimp; omega) w' rfl
      exact ⟨v, hv, hs.trans hr⟩
    · by_cases h2 : 1 ≤ w 1 ∧ 1 ≤ w 2
      · let w' := stepAdd w (-![-1, 1, 1, -1])
        have hs : FiberReach matrix78910 (markovMoves78910_1 : Set _) w w' :=
          fiberReach_stepSub hker (by simp [markovMoves78910_1])
            fun j ↦ by fin_cases j <;> dsimp <;> omega
        obtain ⟨v, hv, hr⟩ := ih (w' 1 + w' 2 + w' 3)
          (by dsimp [w']; simp only [stepAdd_apply, Pi.neg_apply]; dsimp; omega) w' rfl
        exact ⟨v, hv, hs.trans hr⟩
      · by_cases h3 : 3 ≤ w 2
        · let w₁ := stepAdd w (-![0, -1, 2, -1])
          let w₂ := stepAdd w₁ (-![-1, 1, 1, -1])
          have hs₁ : FiberReach matrix78910 (markovMoves78910_1 : Set _) w w₁ :=
            fiberReach_stepSub hker (by simp [markovMoves78910_1])
              fun j ↦ by fin_cases j <;> dsimp <;> omega
          have hs₂ : FiberReach matrix78910 (markovMoves78910_1 : Set _) w₁ w₂ :=
            fiberReach_stepSub hker (by simp [markovMoves78910_1])
              fun j ↦ by
                fin_cases j <;> dsimp [w₁] <;>
                  simp only [stepAdd_apply, Pi.neg_apply] <;> dsimp <;> omega
          obtain ⟨v, hv, hr⟩ := ih (w₂ 1 + w₂ 2 + w₂ 3)
            (by dsimp [w₂, w₁]; simp only [stepAdd_apply, Pi.neg_apply]; dsimp; omega) w₂ rfl
          exact ⟨v, hv, hs₁.trans (hs₂.trans hr)⟩
        · by_cases h4 : 1 ≤ w 1 ∧ 2 ≤ w 3
          · let w₁ := stepAdd w ![0, -1, 2, -1]
            let w₂ := stepAdd w₁ ![4, 0, -2, -1]
            have hs₁ : FiberReach matrix78910 (markovMoves78910_1 : Set _) w w₁ :=
              fiberReach_stepAdd hker (by simp [markovMoves78910_1])
                fun j ↦ by fin_cases j <;> dsimp <;> omega
            have hs₂ : FiberReach matrix78910 (markovMoves78910_1 : Set _) w₁ w₂ :=
              fiberReach_stepAdd hker (by simp [markovMoves78910_1])
                fun j ↦ by
                  fin_cases j <;> dsimp [w₁] <;>
                    simp only [stepAdd_apply] <;> dsimp <;> omega
            obtain ⟨v, hv, hr⟩ := ih (w₂ 1 + w₂ 2 + w₂ 3)
              (by dsimp [w₂, w₁]; simp only [stepAdd_apply]; dsimp; omega) w₂ rfl
            exact ⟨v, hv, hs₁.trans (hs₂.trans hr)⟩
          · by_cases h5 : 2 ≤ w 2 ∧ 1 ≤ w 3
            · let w' := stepAdd w ![4, 0, -2, -1]
              have hs : FiberReach matrix78910 (markovMoves78910_1 : Set _) w w' :=
                fiberReach_stepAdd hker (by simp [markovMoves78910_1])
                  fun j ↦ by fin_cases j <;> dsimp <;> omega
              obtain ⟨v, hv, hr⟩ := ih (w' 1 + w' 2 + w' 3)
                (by dsimp [w']; simp only [stepAdd_apply]; dsimp; omega) w' rfl
              exact ⟨v, hv, hs.trans hr⟩
            · by_cases h6 : 1 ≤ w 2 ∧ 2 ≤ w 3
              · let w' := stepAdd w ![3, 1, -1, -2]
                have hs : FiberReach matrix78910 (markovMoves78910_1 : Set _) w w' :=
                  fiberReach_stepAdd hker (by simp [markovMoves78910_1])
                    fun j ↦ by fin_cases j <;> dsimp <;> omega
                obtain ⟨v, hv, hr⟩ := ih (w' 1 + w' 2 + w' 3)
                  (by dsimp [w']; simp only [stepAdd_apply]; dsimp; omega) w' rfl
                exact ⟨v, hv, hs.trans hr⟩
              · by_cases h7 : 3 ≤ w 3
                · let w' := stepAdd w ![3, 0, 1, -3]
                  have hs : FiberReach matrix78910 (markovMoves78910_1 : Set _) w w' :=
                    fiberReach_stepAdd hker (by simp [markovMoves78910_1])
                      fun j ↦ by fin_cases j <;> dsimp <;> omega
                  obtain ⟨v, hv, hr⟩ := ih (w' 1 + w' 2 + w' 3)
                    (by dsimp [w']; simp only [stepAdd_apply]; dsimp; omega) w' rfl
                  exact ⟨v, hv, hs.trans hr⟩
                · by_cases h8 : w 1 = 1 ∧ w 2 = 0 ∧ w 3 = 1
                  · let w' := stepAdd w ![0, -1, 2, -1]
                    have hs : FiberReach matrix78910 (markovMoves78910_1 : Set _) w w' :=
                      fiberReach_stepAdd hker (by simp [markovMoves78910_1])
                        fun j ↦ by fin_cases j <;> dsimp <;> omega
                    refine ⟨w', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))), hs⟩
                    dsimp [w']; simp only [stepAdd_apply]; dsimp; omega
                  · refine ⟨w, ?_, .refl w⟩
                    rw [isNF78910]
                    have h9 : w 1 = 0 ∨ w 1 = 1 := by omega
                    have h10 : w 2 = 0 ∨ w 2 = 1 ∨ w 2 = 2 := by omega
                    have h11 : w 3 = 0 ∨ w 3 = 1 ∨ w 3 = 2 := by omega
                    rcases h9 with a | a <;> rcases h10 with b | b | b <;>
                      rcases h11 with c | c | c <;> simp_all

private lemma conn_78910_1 :
    ∀ t ∈ affineSemigroup matrix78910,
      (moveGraph matrix78910 (markovMoves78910_1 : Set (Fin 4 → ℤ)) t).Connected := by
  refine moveGraph_connected_of_normalForm normalForm_reach_matrix78910 ?_
  intro u v hu hv hdeg
  have h0 : ∑ j : Fin 4, (![7, 8, 9, 10] : Fin 4 → ℤ) j * (u j : ℤ) =
      ∑ j : Fin 4, (![7, 8, 9, 10] : Fin 4 → ℤ) j * (v j : ℤ) := by
    have := congr_fun hdeg 0
    rwa [configMul_oneRow_eq (fun j ↦ matrix78910_apply 0 j),
      configMul_oneRow_eq (fun j ↦ matrix78910_apply 0 j)] at this
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at h0
  unfold isNF78910 at hu hv
  ext j; fin_cases j <;> dsimp <;> omega

private lemma reach_m4a {M : Set (Fin 4 → ℤ)} (hM : M ⊆ intKer matrix78910)
    (h4b : (![4, -1, 0, -2] : Fin 4 → ℤ) ∈ M) (h3 : (![0, -1, 2, -1] : Fin 4 → ℤ) ∈ M) :
    FiberReach matrix78910 M (posPart ![4, 0, -2, -1]) (negPart ![4, 0, -2, -1]) := by
  let u₀ := posPart (![4, 0, -2, -1] : Fin 4 → ℤ)
  let u₁ := stepAdd u₀ (-![4, -1, 0, -2])
  let u₂ := stepAdd u₁ ![0, -1, 2, -1]
  have hs₁ : FiberReach matrix78910 M u₀ u₁ :=
    fiberReach_stepSub hM h4b fun j ↦ by fin_cases j <;> simp [u₀]
  have hs₂ : FiberReach matrix78910 M u₁ u₂ :=
    fiberReach_stepAdd hM h3 fun j ↦ by fin_cases j <;> simp [u₁, u₀]
  have heq : u₂ = negPart (![4, 0, -2, -1] : Fin 4 → ℤ) := by
    ext j; fin_cases j <;> simp [u₂, u₁, u₀]
  exact heq ▸ hs₁.trans hs₂

private lemma reach_m6a {M : Set (Fin 4 → ℤ)} (hM : M ⊆ intKer matrix78910)
    (h6b : (![2, 2, 0, -3] : Fin 4 → ℤ) ∈ M) (h1 : (![-1, 2, -1, 0] : Fin 4 → ℤ) ∈ M) :
    FiberReach matrix78910 M (posPart ![3, 0, 1, -3]) (negPart ![3, 0, 1, -3]) := by
  let u₀ := posPart (![3, 0, 1, -3] : Fin 4 → ℤ)
  let u₁ := stepAdd u₀ ![-1, 2, -1, 0]
  let u₂ := stepAdd u₁ (-![2, 2, 0, -3])
  have hs₁ : FiberReach matrix78910 M u₀ u₁ :=
    fiberReach_stepAdd hM h1 fun j ↦ by fin_cases j <;> simp [u₀]
  have hs₂ : FiberReach matrix78910 M u₁ u₂ :=
    fiberReach_stepSub hM h6b fun j ↦ by fin_cases j <;> simp [u₁, u₀]
  have heq : u₂ = negPart (![3, 0, 1, -3] : Fin 4 → ℤ) := by
    ext j; fin_cases j <;> simp [u₂, u₁, u₀]
  exact heq ▸ hs₁.trans hs₂

private lemma conn_78910_2 :
    ∀ t ∈ affineSemigroup matrix78910,
      (moveGraph matrix78910 (markovMoves78910_2 : Set (Fin 4 → ℤ)) t).Connected := by
  refine moveGraph_connected_of_forall_posPart_negPart conn_78910_1 fun z hz ↦ ?_
  simp only [Finset.mem_coe, markovMoves78910_1, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fiberReach_posPart_negPart_of_mem spec_78910_2.1 (by simp [markovMoves78910_2])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_2.1 (by simp [markovMoves78910_2])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_2.1 (by simp [markovMoves78910_2])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_2.1 (by simp [markovMoves78910_2])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_2.1 (by simp [markovMoves78910_2])
  · exact reach_m6a spec_78910_2.1 (by simp [markovMoves78910_2]) (by simp [markovMoves78910_2])

private lemma conn_78910_3 :
    ∀ t ∈ affineSemigroup matrix78910,
      (moveGraph matrix78910 (markovMoves78910_3 : Set (Fin 4 → ℤ)) t).Connected := by
  refine moveGraph_connected_of_forall_posPart_negPart conn_78910_1 fun z hz ↦ ?_
  simp only [Finset.mem_coe, markovMoves78910_1, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fiberReach_posPart_negPart_of_mem spec_78910_3.1 (by simp [markovMoves78910_3])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_3.1 (by simp [markovMoves78910_3])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_3.1 (by simp [markovMoves78910_3])
  · exact reach_m4a spec_78910_3.1 (by simp [markovMoves78910_3]) (by simp [markovMoves78910_3])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_3.1 (by simp [markovMoves78910_3])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_3.1 (by simp [markovMoves78910_3])

private lemma conn_78910_4 :
    ∀ t ∈ affineSemigroup matrix78910,
      (moveGraph matrix78910 (markovMoves78910_4 : Set (Fin 4 → ℤ)) t).Connected := by
  refine moveGraph_connected_of_forall_posPart_negPart conn_78910_1 fun z hz ↦ ?_
  simp only [Finset.mem_coe, markovMoves78910_1, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fiberReach_posPart_negPart_of_mem spec_78910_4.1 (by simp [markovMoves78910_4])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_4.1 (by simp [markovMoves78910_4])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_4.1 (by simp [markovMoves78910_4])
  · exact reach_m4a spec_78910_4.1 (by simp [markovMoves78910_4]) (by simp [markovMoves78910_4])
  · exact fiberReach_posPart_negPart_of_mem spec_78910_4.1 (by simp [markovMoves78910_4])
  · exact reach_m6a spec_78910_4.1 (by simp [markovMoves78910_4]) (by simp [markovMoves78910_4])

private lemma nat_le_4_cases {x : ℕ} (hx : x ≤ 4) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega

private lemma cov78910_16 (u : Fin 4 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ 16) ↔
      (⇑u : Fin 4 → ℕ) = ![0, 2, 0, 0] ∨ (⇑u : Fin 4 → ℕ) = ![1, 0, 1, 0] := by
  rw [mem_fiberFinset_matrix78910_iff, vec4_eq_iff, vec4_eq_iff]
  constructor
  · intro h
    have h2 : u 2 = 0 ∨ u 2 = 1 := by omega
    have h3 : u 3 = 0 ∨ u 3 = 1 := by omega
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) <;> simp [h0, h1, h2, h3]

private lemma cov78910_17 (u : Fin 4 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ 17) ↔
      (⇑u : Fin 4 → ℕ) = ![0, 1, 1, 0] ∨ (⇑u : Fin 4 → ℕ) = ![1, 0, 0, 1] := by
  rw [mem_fiberFinset_matrix78910_iff, vec4_eq_iff, vec4_eq_iff]
  omega

private lemma cov78910_18 (u : Fin 4 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ 18) ↔
      (⇑u : Fin 4 → ℕ) = ![0, 0, 2, 0] ∨ (⇑u : Fin 4 → ℕ) = ![0, 1, 0, 1] := by
  rw [mem_fiberFinset_matrix78910_iff, vec4_eq_iff, vec4_eq_iff]
  constructor
  · intro h
    have h2 : u 2 = 0 ∨ u 2 = 1 ∨ u 2 = 2 := by omega
    have h3 : u 3 = 0 ∨ u 3 = 1 := by omega
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 <;> omega
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) <;> simp [h0, h1, h2, h3]

private lemma cov78910_29 (u : Fin 4 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ 29) ↔
      (⇑u : Fin 4 → ℕ) = ![3, 1, 0, 0] ∨ (⇑u : Fin 4 → ℕ) = ![0, 0, 1, 2] := by
  rw [mem_fiberFinset_matrix78910_iff, vec4_eq_iff, vec4_eq_iff]
  constructor
  · intro h
    rcases nat_le_4_cases (by omega : u 2 ≤ 4) with h2 | h2 | h2 | h2 | h2 <;>
      rcases nat_le_4_cases (by omega : u 3 ≤ 4) with h3 | h3 | h3 | h3 | h3 <;> omega
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) <;> simp [h0, h1, h2, h3]

private noncomputable def part78910_16 :
    FiberPartition isConfigMatrix_matrix78910 (fun _ ↦ 16) 2 :=
  mkDiscrete2 isConfigMatrix_matrix78910 (by decide) ![0, 2, 0, 0] ![1, 0, 1, 0] (by decide)
    cov78910_16

private noncomputable def part78910_17 :
    FiberPartition isConfigMatrix_matrix78910 (fun _ ↦ 17) 2 :=
  mkDiscrete2 isConfigMatrix_matrix78910 (by decide) ![0, 1, 1, 0] ![1, 0, 0, 1] (by decide)
    cov78910_17

private noncomputable def part78910_18 :
    FiberPartition isConfigMatrix_matrix78910 (fun _ ↦ 18) 2 :=
  mkDiscrete2 isConfigMatrix_matrix78910 (by decide) ![0, 0, 2, 0] ![0, 1, 0, 1] (by decide)
    cov78910_18

private noncomputable def part78910_29 :
    FiberPartition isConfigMatrix_matrix78910 (fun _ ↦ 29) 2 :=
  mkDiscrete2 isConfigMatrix_matrix78910 (by decide) ![3, 1, 0, 0] ![0, 0, 1, 2] (by decide)
    cov78910_29

private noncomputable def part78910_28 :
    FiberPartition isConfigMatrix_matrix78910 (fun _ ↦ 28) 2 :=
  fiberPartitionTwoParts isConfigMatrix_matrix78910 (by decide)
    {![4, 0, 0, 0]} {![0, 1, 0, 2], ![0, 0, 2, 1]} (by simp) (by simp) 0 3
    (by decide) (by decide) (by decide) fun u ↦ by
      rw [mem_fiberFinset_matrix78910_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, vec4_eq_iff]
      constructor
      · intro h
        rcases nat_le_4_cases (by omega : u 2 ≤ 4) with h2 | h2 | h2 | h2 | h2 <;>
          rcases nat_le_4_cases (by omega : u 3 ≤ 4) with h3 | h3 | h3 | h3 | h3 <;> omega
      · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) <;>
          simp [h0, h1, h2, h3]

private noncomputable def part78910_30 :
    FiberPartition isConfigMatrix_matrix78910 (fun _ ↦ 30) 2 :=
  fiberPartitionTwoParts isConfigMatrix_matrix78910 (by decide)
    {![3, 0, 1, 0], ![2, 2, 0, 0]} {![0, 0, 0, 3]} (by simp) (by simp) 0 3
    (by decide) (by decide) (by decide) fun u ↦ by
      rw [mem_fiberFinset_matrix78910_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, vec4_eq_iff]
      constructor
      · intro h
        rcases nat_le_4_cases (by omega : u 2 ≤ 4) with h2 | h2 | h2 | h2 | h2 <;>
          rcases nat_le_4_cases (by omega : u 3 ≤ 4) with h3 | h3 | h3 | h3 | h3 <;> omega
      · rintro ((⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) | ⟨h0, h1, h2, h3⟩) <;>
          simp [h0, h1, h2, h3]

private lemma genFibers78910_eq_map :
    ({fun _ ↦ 16, fun _ ↦ 17, fun _ ↦ 18, fun _ ↦ 28, fun _ ↦ 29, fun _ ↦ 30} :
        Finset (Fin 1 → ℤ)) =
      ([16, 17, 18, 28, 29, 30] : List ℤ).toFinset.map constFin1Emb := by
  ext t
  simp [fin1_fun_eq_iff]

/-- The generating fibers of `matrix78910` are exact $A$-degrees $\{16, 17, 18, 28, 29, 30\}$. -/
theorem generatingFiberFinset_matrix78910 :
    generatingFiberFinset isConfigMatrix_matrix78910 =
      {fun _ ↦ 16, fun _ ↦ 17, fun _ ↦ 18, fun _ ↦ 28, fun _ ↦ 29, fun _ ↦ 30} := by
  apply Finset.Subset.antisymm
  · refine (generatingFiberFinset_subset_image_moveDeg isConfigMatrix_matrix78910 conn_78910_1
      |>.trans ?_)
    rw [image_moveDeg_oneRow_eq (fun j ↦ matrix78910_apply 0 j), genFibers78910_eq_map]
    have himg : (markovMoves78910_1.image
        fun z ↦ ∑ j : Fin 4, (![7, 8, 9, 10] : Fin 4 → ℤ) j * ((z j).toNat : ℤ)) =
        ([16, 17, 18, 28, 29, 30] : List ℤ).toFinset := by decide
    rw [himg]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact part78910_16.mem_generatingFiberFinset le_rfl
    · exact part78910_17.mem_generatingFiberFinset le_rfl
    · exact part78910_18.mem_generatingFiberFinset le_rfl
    · exact part78910_28.mem_generatingFiberFinset le_rfl
    · exact part78910_29.mem_generatingFiberFinset le_rfl
    · exact part78910_30.mem_generatingFiberFinset le_rfl

private lemma eval_78910_28 :
    Fintype.card (FiberComp isConfigMatrix_matrix78910 (fun _ ↦ 28)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ 28)).card = 3 ∧
      fiberMarkovFactor isConfigMatrix_matrix78910 (fun _ ↦ 28) = 2 ∧
      ((fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ 28)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix78910 (fun _ ↦ 28),
            (componentVertFinset isConfigMatrix_matrix78910 (fun _ ↦ 28) c.1).card ^ 2) / 2 =
        2 := by
  refine part78910_28.eval_twoParts (c₀ := 1) (c₁ := 2) ⟨?_, ?_⟩
  · change (({![4, 0, 0, 0]} : Finset _).map expEmb).card = 1
    rw [Finset.card_map, Finset.card_singleton]
  · change (({![0, 1, 0, 2], ![0, 0, 2, 1]} : Finset _).map expEmb).card = 2
    rw [Finset.card_map]
    decide

private lemma eval_78910_30 :
    Fintype.card (FiberComp isConfigMatrix_matrix78910 (fun _ ↦ 30)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ 30)).card = 3 ∧
      fiberMarkovFactor isConfigMatrix_matrix78910 (fun _ ↦ 30) = 2 ∧
      ((fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ 30)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix78910 (fun _ ↦ 30),
            (componentVertFinset isConfigMatrix_matrix78910 (fun _ ↦ 30) c.1).card ^ 2) / 2 =
        2 := by
  refine part78910_30.eval_twoParts (c₀ := 2) (c₁ := 1) ⟨?_, ?_⟩
  · change (({![3, 0, 1, 0], ![2, 2, 0, 0]} : Finset _).map expEmb).card = 2
    rw [Finset.card_map]
    decide
  · change (({![0, 0, 0, 3]} : Finset _).map expEmb).card = 1
    rw [Finset.card_map, Finset.card_singleton]

/-- `matrix78910` has exactly $4$ minimal Markov bases (`countMarkov = 4`). -/
theorem countMarkov_matrix78910 : countMarkov isConfigMatrix_matrix78910 = 4 := by
  rw [countMarkov_def, generatingFiberFinset_matrix78910, genFibers78910_eq_map,
    prod_map_constFin1Emb (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    (part78910_16.eval_discrete2 ⟨rfl, rfl⟩).2.2.1,
    (part78910_17.eval_discrete2 ⟨rfl, rfl⟩).2.2.1,
    (part78910_18.eval_discrete2 ⟨rfl, rfl⟩).2.2.1,
    eval_78910_28.2.2.1,
    (part78910_29.eval_discrete2 ⟨rfl, rfl⟩).2.2.1,
    eval_78910_30.2.2.1]
  norm_num

private lemma sum_degSlice_matrix78910 :
    (∑ t ∈ generatingFiberFinset isConfigMatrix_matrix78910,
      (Fintype.card (FiberComp isConfigMatrix_matrix78910 t) - 1)) = 6 := by
  rw [generatingFiberFinset_matrix78910, genFibers78910_eq_map,
    sum_map_constFin1Emb (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    part78910_16.card_fiberComp, part78910_17.card_fiberComp, part78910_18.card_fiberComp,
    part78910_28.card_fiberComp, part78910_29.card_fiberComp, part78910_30.card_fiberComp]
  norm_num

private lemma isMin_of_conn_78910 (k : Type*) [CommRing k] [Nontrivial k]
    (M : Finset (Fin 4 → ℤ))
    (hspec : (M : Set (Fin 4 → ℤ)) ⊆ intKer matrix78910 ∧
      (0 : Fin 4 → ℤ) ∉ (M : Set (Fin 4 → ℤ)) ∧ M.card = 6)
    (hconn : ∀ t ∈ affineSemigroup matrix78910,
      (moveGraph matrix78910 (M : Set (Fin 4 → ℤ)) t).Connected) :
    IsMinimalMarkovBasis k matrix78910 (moveToPair '' (M : Set (Fin 4 → ℤ))) := by
  refine isMinimalMarkovBasis_of_isMarkovBasis_and_ncard isConfigMatrix_matrix78910
    ((isMarkovBasis_image_moveToPair_iff hspec.1 hspec.2.1).mpr hconn)
    (M.finite_toSet.image moveToPair) ?_
  rw [sum_degSlice_matrix78910, ← hspec.2.2]
  exact image_moveToPair_ncard_le M

/-- `markovMoves78910_1` yields a minimal Markov basis of `matrix78910`. -/
theorem isMinimalMarkovBasis_markovMoves78910_1 (k : Type*) [CommRing k] [Nontrivial k] :
    IsMinimalMarkovBasis k matrix78910 (moveToPair '' (markovMoves78910_1 : Set (Fin 4 → ℤ))) :=
  isMin_of_conn_78910 k markovMoves78910_1 spec_78910_1 conn_78910_1

/-- `markovMoves78910_2` yields a minimal Markov basis of `matrix78910`. -/
theorem isMinimalMarkovBasis_markovMoves78910_2 (k : Type*) [CommRing k] [Nontrivial k] :
    IsMinimalMarkovBasis k matrix78910 (moveToPair '' (markovMoves78910_2 : Set (Fin 4 → ℤ))) :=
  isMin_of_conn_78910 k markovMoves78910_2 spec_78910_2 conn_78910_2

/-- `markovMoves78910_3` yields a minimal Markov basis of `matrix78910`. -/
theorem isMinimalMarkovBasis_markovMoves78910_3 (k : Type*) [CommRing k] [Nontrivial k] :
    IsMinimalMarkovBasis k matrix78910 (moveToPair '' (markovMoves78910_3 : Set (Fin 4 → ℤ))) :=
  isMin_of_conn_78910 k markovMoves78910_3 spec_78910_3 conn_78910_3

/-- `markovMoves78910_4` yields a minimal Markov basis of `matrix78910`. -/
theorem isMinimalMarkovBasis_markovMoves78910_4 (k : Type*) [CommRing k] [Nontrivial k] :
    IsMinimalMarkovBasis k matrix78910 (moveToPair '' (markovMoves78910_4 : Set (Fin 4 → ℤ))) :=
  isMin_of_conn_78910 k markovMoves78910_4 spec_78910_4 conn_78910_4

/-- Pairwise distinctness of the four minimal Markov bases of `matrix78910`. -/
theorem pairwise_ne_markovMoves78910 :
    let B₁ := moveToPair '' (markovMoves78910_1 : Set (Fin 4 → ℤ))
    let B₂ := moveToPair '' (markovMoves78910_2 : Set (Fin 4 → ℤ))
    let B₃ := moveToPair '' (markovMoves78910_3 : Set (Fin 4 → ℤ))
    let B₄ := moveToPair '' (markovMoves78910_4 : Set (Fin 4 → ℤ))
    B₁ ≠ B₂ ∧ B₁ ≠ B₃ ∧ B₁ ≠ B₄ ∧ B₂ ≠ B₃ ∧ B₂ ≠ B₄ ∧ B₃ ≠ B₄ := by
  dsimp only
  have hm6a_1 : moveToPair (![3, 0, 1, -3] : Fin 4 → ℤ) ∈
      moveToPair '' (markovMoves78910_1 : Set _) := ⟨_, by simp [markovMoves78910_1], rfl⟩
  have hm6a_3 : moveToPair (![3, 0, 1, -3] : Fin 4 → ℤ) ∈
      moveToPair '' (markovMoves78910_3 : Set _) := ⟨_, by simp [markovMoves78910_3], rfl⟩
  have hm4a_1 : moveToPair (![4, 0, -2, -1] : Fin 4 → ℤ) ∈
      moveToPair '' (markovMoves78910_1 : Set _) := ⟨_, by simp [markovMoves78910_1], rfl⟩
  have hm4a_2 : moveToPair (![4, 0, -2, -1] : Fin 4 → ℤ) ∈
      moveToPair '' (markovMoves78910_2 : Set _) := ⟨_, by simp [markovMoves78910_2], rfl⟩
  have hn6a_2 := not_mem_image_moveToPair (z₀ := ![3, 0, 1, -3]) (M := markovMoves78910_2)
    (by decide)
  have hn6a_4 := not_mem_image_moveToPair (z₀ := ![3, 0, 1, -3]) (M := markovMoves78910_4)
    (by decide)
  have hn4a_3 := not_mem_image_moveToPair (z₀ := ![4, 0, -2, -1]) (M := markovMoves78910_3)
    (by decide)
  have hn4a_4 := not_mem_image_moveToPair (z₀ := ![4, 0, -2, -1]) (M := markovMoves78910_4)
    (by decide)
  exact ⟨fun h ↦ hn6a_2 (h ▸ hm6a_1), fun h ↦ hn4a_3 (h ▸ hm4a_1),
    fun h ↦ hn6a_4 (h ▸ hm6a_1), fun h ↦ hn4a_3 (h ▸ hm4a_2),
    fun h ↦ hn4a_4 (h ▸ hm4a_2), fun h ↦ hn6a_4 (h ▸ hm6a_3)⟩

/-- Complete classification of the $4$ minimal Markov bases of `matrix78910` over any nontrivial
commutative ring `k`. -/
theorem minimalMarkovBases_matrix78910 (k : Type*) [CommRing k] [Nontrivial k] :
    {B | IsMinimalMarkovBasis k matrix78910 B} =
      {moveToPair '' (markovMoves78910_1 : Set (Fin 4 → ℤ)),
       moveToPair '' (markovMoves78910_2 : Set (Fin 4 → ℤ)),
       moveToPair '' (markovMoves78910_3 : Set (Fin 4 → ℤ)),
       moveToPair '' (markovMoves78910_4 : Set (Fin 4 → ℤ))} := by
  classical
  let B₁ := moveToPair '' (markovMoves78910_1 : Set (Fin 4 → ℤ))
  let B₂ := moveToPair '' (markovMoves78910_2 : Set (Fin 4 → ℤ))
  let B₃ := moveToPair '' (markovMoves78910_3 : Set (Fin 4 → ℤ))
  let B₄ := moveToPair '' (markovMoves78910_4 : Set (Fin 4 → ℤ))
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := pairwise_ne_markovMoves78910
  have hn1 : B₁ ∉ ({B₂, B₃, B₄} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> contradiction
  have hn2 : B₂ ∉ ({B₃, B₄} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> contradiction
  have hcard4 : ({B₁, B₂, B₃, B₄} : Finset _).card = 4 := by
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_pair h34]
  have hfin_eq : minimalMarkovBasesFinset k isConfigMatrix_matrix78910 = {B₁, B₂, B₃, B₄} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro B hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rw [mem_minimalMarkovBasesFinset_iff]
      rcases hB with rfl | rfl | rfl | rfl
      · exact isMinimalMarkovBasis_markovMoves78910_1 k
      · exact isMinimalMarkovBasis_markovMoves78910_2 k
      · exact isMinimalMarkovBasis_markovMoves78910_3 k
      · exact isMinimalMarkovBasis_markovMoves78910_4 k
    · rw [card_minimalMarkovBasesFinset, countMarkov_matrix78910, hcard4]
  ext B
  change B ∈ {B | IsMinimalMarkovBasis k matrix78910 B} ↔ B ∈ ({B₁, B₂, B₃, B₄} : Set _)
  rw [Set.mem_ofPred_eq, ← mem_minimalMarkovBasesFinset_iff k isConfigMatrix_matrix78910, hfin_eq]
  simp

/-- Explicit characterization of the $4$-element indispensable set of `matrix78910`. -/
theorem indispensableSet_matrix78910 (k : Type*) [CommRing k] [Nontrivial k] :
    indispensableSet k matrix78910 =
      {moveToPair ![-1, 2, -1, 0], moveToPair ![-1, 1, 1, -1],
       moveToPair ![0, -1, 2, -1], moveToPair ![3, 1, -1, -2]} := by
  rw [indispensableSet_eq_toricIndispensableSet isConfigMatrix_matrix78910]
  ext b
  simp only [mem_toricIndispensableSet_iff, generatingFiberFinset_matrix78910, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h16 := mkDiscrete2_indisp_iff isConfigMatrix_matrix78910 (d := 16)
    (z := ![-1, 2, -1, 0]) (by decide)
    (fun u ↦ (cov78910_16 u).trans (by
      have e1 : ![0, 2, 0, 0] = (fun j : Fin 4 ↦ ((![-1, 2, -1, 0] : Fin 4 → ℤ) j).toNat) := by
        decide
      have e2 : ![1, 0, 1, 0] = (fun j : Fin 4 ↦ (-![-1, 2, -1, 0] j).toNat) := by decide
      rw [e1, e2])) b
  have h17 := mkDiscrete2_indisp_iff isConfigMatrix_matrix78910 (d := 17)
    (z := ![-1, 1, 1, -1]) (by decide)
    (fun u ↦ (cov78910_17 u).trans (by
      have e1 : ![0, 1, 1, 0] = (fun j : Fin 4 ↦ ((![-1, 1, 1, -1] : Fin 4 → ℤ) j).toNat) := by
        decide
      have e2 : ![1, 0, 0, 1] = (fun j : Fin 4 ↦ (-![-1, 1, 1, -1] j).toNat) := by decide
      rw [e1, e2])) b
  have h18 := mkDiscrete2_indisp_iff isConfigMatrix_matrix78910 (d := 18)
    (z := ![0, -1, 2, -1]) (by decide)
    (fun u ↦ (cov78910_18 u).trans (by
      have e1 : ![0, 0, 2, 0] = (fun j : Fin 4 ↦ ((![0, -1, 2, -1] : Fin 4 → ℤ) j).toNat) := by
        decide
      have e2 : ![0, 1, 0, 1] = (fun j : Fin 4 ↦ (-![0, -1, 2, -1] j).toNat) := by decide
      rw [e1, e2])) b
  have h29 := mkDiscrete2_indisp_iff isConfigMatrix_matrix78910 (d := 29)
    (z := ![3, 1, -1, -2]) (by decide)
    (fun u ↦ (cov78910_29 u).trans (by
      have e1 : ![3, 1, 0, 0] = (fun j : Fin 4 ↦ ((![3, 1, -1, -2] : Fin 4 → ℤ) j).toNat) := by
        decide
      have e2 : ![0, 0, 1, 2] = (fun j : Fin 4 ↦ (-![3, 1, -1, -2] j).toNat) := by decide
      rw [e1, e2])) b
  have hc28 : (fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ 28)).card = 3 := eval_78910_28.2.1
  have hc30 : (fiberFinset isConfigMatrix_matrix78910 (fun _ ↦ 30)).card = 3 := eval_78910_30.2.1
  constructor
  · rintro ⟨t, rfl | rfl | rfl | rfl | rfl | rfl, h⟩
    · exact Or.inl (h16.mp h)
    · exact Or.inr (Or.inl (h17.mp h))
    · exact Or.inr (Or.inr (Or.inl (h18.mp h)))
    · rw [hc28] at h; exact absurd h.1 (by decide)
    · exact Or.inr (Or.inr (Or.inr (h29.mp h)))
    · rw [hc30] at h; exact absurd h.1 (by decide)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, h16.mpr rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h17.mpr rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h18.mpr rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h29.mpr rfl⟩

/-- The indispensable set of `matrix78910` has cardinality $4$. -/
theorem ncard_indispensableSet_matrix78910 (k : Type*) [CommRing k] [Nontrivial k] :
    (indispensableSet k matrix78910).ncard = 4 := by
  rw [indispensableSet_matrix78910]
  exact ncard_four_moveToPair _ _ _ _ (by decide)

/-- The universal Markov basis finset of `matrix78910` has cardinality $8$. -/
theorem card_universalMarkovFinset_matrix78910 :
    (universalMarkovFinset isConfigMatrix_matrix78910).card = 8 := by
  rw [card_universalMarkovFinset, generatingFiberFinset_matrix78910, genFibers78910_eq_map,
    sum_map_constFin1Emb (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    (part78910_16.eval_discrete2 ⟨rfl, rfl⟩).2.2.2,
    (part78910_17.eval_discrete2 ⟨rfl, rfl⟩).2.2.2,
    (part78910_18.eval_discrete2 ⟨rfl, rfl⟩).2.2.2,
    eval_78910_28.2.2.2,
    (part78910_29.eval_discrete2 ⟨rfl, rfl⟩).2.2.2,
    eval_78910_30.2.2.2]
  norm_num

/-- Over any nontrivial commutative ring `k`, the universal Markov basis of `matrix78910` has
cardinality $8$. -/
theorem ncard_universalMarkovBasis_matrix78910 (k : Type*) [CommRing k] [Nontrivial k] :
    (universalMarkovBasis k matrix78910).ncard = 8 := by
  rw [← coe_universalMarkovFinset_eq_universalMarkovBasis isConfigMatrix_matrix78910,
    Set.ncard_coe_finset, card_universalMarkovFinset_matrix78910]

end Example78910

end Papers.arxiv_2502_19031

end
