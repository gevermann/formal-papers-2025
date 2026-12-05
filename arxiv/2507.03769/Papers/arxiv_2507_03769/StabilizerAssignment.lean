module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2507_03769.CoadjointOrbits
public import Papers.arxiv_2507_03769.FlockContainers
public import Papers.arxiv_2507_03769.ModelFoundations

import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Flock Divider Sets and Stabilizer Character Coefficient Assignment

This module formalizes the combinatorial divider and active-`\alpha` index sets of sparse containers
and the explicit `(A, B)` linear-character coefficient assignment of Sections 5.4 and 5.5.1–5.5.4 in
Fuchs and Kirillov's construction of a model for `TD_n(Fq) = G_n` in Lean with standard Lean axioms:

1. **Combinatorial divider and active-`\alpha` index sets of a sparse container**: attaches to each
   sparse subset `I ⊆ Fin n` (`1 ≤ n`) its half-dimension `containerHalfDim hn I`, its
   non-underlined `\beta`-indices `nonUnderlinedBetas hn I`, its underlined (dotted-divider)
   `\beta`-indices `underlinedBetas hn I`, and its active `\alpha`-indices `activeAlphas hn I`,
   proves their exact correspondence with `Fl.tail.boundaries` and
   `Fl.tail.boundaries \ Fl.head.boundaries` under `flockContainerEquiv hn`, constructs the explicit
   bijection `nonUnderlinedBetaEquivI : nonUnderlinedBetas hn I ≃ I` (`I ≠ {⟨0, hn⟩}`), and proves
   disjointness and exact cardinalities summing to `bInvariantCount I = |I⁺| - 1`.
2. **Explicit `(A, B)` stabilizer character assignment and commutator validity**: maps the class
   invariant pair `(u, v) : (I → Fqˣ) × (Fin (bInvariantCount I) → Fq)` of any `M`-class in `C(I)`
   to linear-character coefficients `(modelCoeffA hn hI u v, modelCoeffB hn hI u v)` via
   `bInvSplitEquiv` and proves `IsValidStabilizerCharCoeff I (modelCoeffA hn hI u v)
   (modelCoeffB hn hI u v)`, confirming that possible non-commutativity of `\mathrm{Stab}(I)` never
   obstructs the flock character assignment.

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- `containerHalfDim`, `nonUnderlinedBetas`, `underlinedBetas`, `activeAlphas`,
  `mem_nonUnderlinedBetas_flockContainerEquiv_iff`, `mem_underlinedBetas_flockContainerEquiv_iff`,
  `mem_union_betas_flockContainerEquiv_iff`, `disjoint_nonUnderlinedBetas_underlinedBetas`,
  `card_nonUnderlinedBetas`, `card_underlinedBetas`, `card_activeAlphas`,
  `card_underlinedBetas_add_card_activeAlphas`
- `nonUnderlinedBetaToI`, `nonUnderlinedBetaEquivI`, `bInvSplitEquiv`, `modelCoeffA`,
  `modelCoeffB`, `modelCoeffA_eq_zero_of_mem_sparseMinus`, `modelCoeffB_eq_zero_of_adj_sparsePlus`,
  `isValidStabilizerCharCoeff_modelCoeff`

## Source correspondence

- `twodiagonal5new.tex` (`arXiv:2507.03769v1`):
  - Section 5.4.1–5.4.2, lines 1752–1899, eq. (11): `containerHalfDim`, `nonUnderlinedBetas`,
    `underlinedBetas`, `card_nonUnderlinedBetas`, `card_underlinedBetas`.
  - Section 5.5.1–5.5.3, lines 1900–1935, eqs. (10)–(13): `activeAlphas`, `card_activeAlphas`,
    `card_underlinedBetas_add_card_activeAlphas`, `nonUnderlinedBetaEquivI`, `bInvSplitEquiv`,
    `modelCoeffA`, `modelCoeffB`.
  - Section 5.5.4, lines 1936–1937: `modelCoeffB_eq_zero_of_adj_sparsePlus`,
    `isValidStabilizerCharCoeff_modelCoeff`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

open CategoryTheory

namespace Papers.arxiv_2507_03769

/-! ### 1. Combinatorial Divider Sets and Active-`\alpha` Indices of a Sparse Container -/

/-- Half-dimension `k = |I \ {0}|` of the coadjoint orbits in the flock corresponding to a sparse
  subset `I ⊆ Fin n` (`1 ≤ n`), equal to `I.card` if `0 ∉ I` and `I.card - 1` if `0 ∈ I`. -/
def containerHalfDim {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n)) : ℕ :=
  (I.erase ⟨0, hn⟩).card

/-- Unfolding identity for `containerHalfDim`. -/
theorem containerHalfDim_def {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n)) :
    containerHalfDim hn I = (I.erase ⟨0, hn⟩).card := by rfl

/-- When `⟨0, hn⟩ ∉ I`, `containerHalfDim hn I = I.card`. -/
theorem containerHalfDim_of_zero_notMem {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)}
    (h0 : (⟨0, hn⟩ : Fin n) ∉ I) : containerHalfDim hn I = I.card := by
  rw [containerHalfDim_def, Finset.erase_eq_of_notMem h0]

/-- When `⟨0, hn⟩ ∈ I`, `containerHalfDim hn I = I.card - 1`. -/
theorem containerHalfDim_of_zero_mem {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)}
    (h0 : (⟨0, hn⟩ : Fin n) ∈ I) : containerHalfDim hn I = I.card - 1 := by
  rw [containerHalfDim_def, Finset.card_erase_of_mem h0]

@[simp]
theorem containerHalfDim_empty {n : ℕ} (hn : 1 ≤ n) :
    containerHalfDim hn (∅ : Finset (Fin n)) = 0 := by simp [containerHalfDim]

@[simp]
theorem containerHalfDim_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    containerHalfDim hn ({⟨0, hn⟩} : Finset (Fin n)) = 0 := by simp [containerHalfDim]

/-- For an even flock `F : EvenFlock n`, `containerHalfDim` of `evenFlockSparse hn F` equals
  `orbitHalfDim F.tail`. -/
@[simp]
theorem containerHalfDim_evenFlockSparse {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n) :
    containerHalfDim hn (evenFlockSparse hn F) = orbitHalfDim F.tail := by
  rw [containerHalfDim_of_zero_notMem hn (zero_notMem_evenFlockSparse hn F), card_evenFlockSparse]

/-- For an odd flock `F : OddFlock n`, `containerHalfDim` of `oddFlockSparse hn F` equals
  `orbitHalfDim F.head`. -/
@[simp]
theorem containerHalfDim_oddFlockSparse {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n) :
    containerHalfDim hn (oddFlockSparse hn F) = orbitHalfDim F.head := by
  rw [containerHalfDim_of_zero_mem hn (zero_mem_oddFlockSparse hn F), card_oddFlockSparse]; omega

/-- For any flock `Fl : Flock n`, `containerHalfDim` of `(flockContainerEquiv hn Fl).1` equals
  `orbitHalfDim Fl.tail` (and `orbitHalfDim Fl.head`). -/
@[simp]
theorem containerHalfDim_flockContainerEquiv {n : ℕ} (hn : 1 ≤ n) (Fl : Flock n) :
    containerHalfDim hn (flockContainerEquiv hn Fl).1 = orbitHalfDim Fl.tail := by
  rcases Fl with F | F
  · rw [flockContainerEquiv_inl_coe, Flock.tail_inl]
    exact containerHalfDim_evenFlockSparse hn F
  · rw [flockContainerEquiv_inr_coe, Flock.tail_inr, F.orbitHalfDim_tail]
    exact containerHalfDim_oddFlockSparse hn F

/-- Non-underlined `\beta`-indices in `Fin (n - 1)` attached to `I ⊆ Fin n`: indices whose
  corresponding internal divider `j + 1` is absent from the closing tail partition of the flock. -/
def nonUnderlinedBetas {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  if (⟨0, hn⟩ : Fin n) ∈ I then
    let J := I.erase ⟨0, hn⟩
    Finset.univ.filter fun j : Fin (n - 1) ↦
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ J ∨
        ∃ i ∈ J, (∀ i' ∈ J, i ≤ i') ∧ j.1 + 2 = i.1
  else
    Finset.univ.filter fun j : Fin (n - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin n) ∈ I

/-- Unfolding identity for `nonUnderlinedBetas`. -/
theorem nonUnderlinedBetas_def {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n)) :
    nonUnderlinedBetas hn I =
      if (⟨0, hn⟩ : Fin n) ∈ I then
        let J := I.erase ⟨0, hn⟩
        Finset.univ.filter fun j : Fin (n - 1) ↦
          (⟨j.1 + 1, by omega⟩ : Fin n) ∈ J ∨
            ∃ i ∈ J, (∀ i' ∈ J, i ≤ i') ∧ j.1 + 2 = i.1
      else
        Finset.univ.filter fun j : Fin (n - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin n) ∈ I := by rfl

/-- Underlined `\beta`-indices in `Fin (n - 1)` attached to `I ⊆ Fin n`: indices corresponding to
  dotted dividers `Fl.tail.boundaries \ Fl.head.boundaries`. -/
def underlinedBetas {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  let J := I.erase ⟨0, hn⟩
  Finset.univ.filter fun j : Fin (n - 1) ↦
    ∃ i ∈ J, (∃ i' ∈ J, i' < i) ∧ j.1 + 2 = i.1

/-- Unfolding identity for `underlinedBetas`. -/
theorem underlinedBetas_def {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n)) :
    underlinedBetas hn I =
      Finset.univ.filter fun j : Fin (n - 1) ↦
        ∃ i ∈ I.erase ⟨0, hn⟩, (∃ i' ∈ I.erase ⟨0, hn⟩, i' < i) ∧ j.1 + 2 = i.1 := by rfl

/-- Membership characterization for `underlinedBetas`. -/
@[simp, grind =]
theorem mem_underlinedBetas_iff {n : ℕ} {hn : 1 ≤ n} {I : Finset (Fin n)} {j : Fin (n - 1)} :
    j ∈ underlinedBetas hn I ↔
      ∃ i ∈ I.erase ⟨0, hn⟩, (∃ i' ∈ I.erase ⟨0, hn⟩, i' < i) ∧ j.1 + 2 = i.1 := by
  simp [underlinedBetas]

/-- Active `\alpha`-indices in `sparsePlus I` receiving the remaining `b`-invariants of `C(I)`. -/
def activeAlphas {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n)) : Finset (Fin n) :=
  if I = ∅ then sparsePlus I \ {⟨0, hn⟩}
  else if (⟨0, hn⟩ : Fin n) ∈ I ∧ 2 ≤ I.card then insert ⟨0, hn⟩ (sparsePlus I \ I)
  else sparsePlus I \ I

/-- Unfolding identity for `activeAlphas`. -/
theorem activeAlphas_def {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n)) :
    activeAlphas hn I =
      if I = ∅ then sparsePlus I \ {⟨0, hn⟩}
      else if (⟨0, hn⟩ : Fin n) ∈ I ∧ 2 ≤ I.card then insert ⟨0, hn⟩ (sparsePlus I \ I)
      else sparsePlus I \ I := by rfl

/-- When `⟨0, hn⟩ ∉ I`, `j ∈ nonUnderlinedBetas hn I` iff `⟨j.1 + 1, _⟩ ∈ I`. -/
theorem mem_nonUnderlinedBetas_of_zero_notMem {n : ℕ} {hn : 1 ≤ n} {I : Finset (Fin n)}
    (h0 : (⟨0, hn⟩ : Fin n) ∉ I) {j : Fin (n - 1)} :
    j ∈ nonUnderlinedBetas hn I ↔ (⟨j.1 + 1, by omega⟩ : Fin n) ∈ I := by
  simp [nonUnderlinedBetas, h0]

/-- When `⟨0, hn⟩ ∉ I`, `j ∈ underlinedBetas hn I` iff `j + 2 ∈ I` is strictly above `min I`. -/
theorem mem_underlinedBetas_of_zero_notMem {n : ℕ} {hn : 1 ≤ n} {I : Finset (Fin n)}
    (h0 : (⟨0, hn⟩ : Fin n) ∉ I) {j : Fin (n - 1)} :
    j ∈ underlinedBetas hn I ↔ ∃ i ∈ I, (∃ i' ∈ I, i' < i) ∧ j.1 + 2 = i.1 := by
  simp [underlinedBetas, Finset.erase_eq_of_notMem h0]

@[simp]
theorem nonUnderlinedBetas_empty {n : ℕ} (hn : 1 ≤ n) :
    nonUnderlinedBetas hn (∅ : Finset (Fin n)) = ∅ := by ext; simp [nonUnderlinedBetas]

@[simp]
theorem nonUnderlinedBetas_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    nonUnderlinedBetas hn ({⟨0, hn⟩} : Finset (Fin n)) = ∅ := by ext; simp [nonUnderlinedBetas]

@[simp]
theorem underlinedBetas_empty {n : ℕ} (hn : 1 ≤ n) :
    underlinedBetas hn (∅ : Finset (Fin n)) = ∅ := by ext; simp [underlinedBetas]

@[simp]
theorem underlinedBetas_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    underlinedBetas hn ({⟨0, hn⟩} : Finset (Fin n)) = ∅ := by ext; simp [underlinedBetas]

@[simp]
theorem activeAlphas_empty {n : ℕ} (hn : 1 ≤ n) :
    activeAlphas hn (∅ : Finset (Fin n)) = sparsePlus ∅ \ {⟨0, hn⟩} := by simp [activeAlphas]

@[simp]
theorem activeAlphas_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    activeAlphas hn ({⟨0, hn⟩} : Finset (Fin n)) = sparsePlus {⟨0, hn⟩} \ {⟨0, hn⟩} := by
  simp [activeAlphas]

/-- When `⟨0, hn⟩ ∉ I` and `I ≠ ∅`, `activeAlphas hn I = sparsePlus I \ I`. -/
theorem activeAlphas_of_zero_notMem_of_ne_empty {n : ℕ} {hn : 1 ≤ n} {I : Finset (Fin n)}
    (h0 : (⟨0, hn⟩ : Fin n) ∉ I) (hne : I ≠ ∅) :
    activeAlphas hn I = sparsePlus I \ I := by
  simp [activeAlphas, h0, hne]

/-- When `⟨0, hn⟩ ∈ I` and `2 ≤ I.card`, `activeAlphas hn I = insert ⟨0, hn⟩ (sparsePlus I \ I)`. -/
theorem activeAlphas_of_zero_mem_of_two_le_card {n : ℕ} {hn : 1 ≤ n} {I : Finset (Fin n)}
    (h0 : (⟨0, hn⟩ : Fin n) ∈ I) (hcard : 2 ≤ I.card) :
    activeAlphas hn I = insert ⟨0, hn⟩ (sparsePlus I \ I) := by
  have hne : I ≠ ∅ := Finset.Nonempty.ne_empty ⟨⟨0, hn⟩, h0⟩
  simp [activeAlphas, h0, hcard, hne]

/-- For sparse `I` with `⟨0, hn⟩ ∈ I` and `(I.erase ⟨0, hn⟩).Nonempty`, the minimum of
  `I.erase ⟨0, hn⟩` is at least `2`. -/
theorem two_le_min_erase_zero {n : ℕ} {hn : 1 ≤ n} {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) (h0 : (⟨0, hn⟩ : Fin n) ∈ I) (hJ : (I.erase ⟨0, hn⟩).Nonempty) :
    2 ≤ ((I.erase ⟨0, hn⟩).min' hJ).1 := by
  let i₁ := (I.erase ⟨0, hn⟩).min' hJ
  have hm : i₁ ∈ I.erase ⟨0, hn⟩ := (I.erase ⟨0, hn⟩).min'_mem hJ
  have hlt : (⟨0, hn⟩ : Fin n) < i₁ :=
    Nat.pos_of_ne_zero fun he ↦ (Finset.mem_erase.mp hm).1 (Fin.ext he)
  have hsp := (isSparseSubset_def n I).mp hI ⟨0, hn⟩ h0 i₁ (Finset.mem_of_mem_erase hm) hlt
  change 0 + 1 < i₁.1 at hsp; omega

/-- Explicit `insert` formula for `nonUnderlinedBetas` in the odd nontrivial case (`0 ∈ I`,
  `J = I.erase 0` nonempty). -/
theorem nonUnderlinedBetas_of_zero_mem_of_nonempty {n : ℕ} {hn : 1 ≤ n} {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) (h0 : (⟨0, hn⟩ : Fin n) ∈ I)
    (hJ : (I.erase ⟨0, hn⟩).Nonempty) :
    nonUnderlinedBetas hn I =
      insert ⟨((I.erase ⟨0, hn⟩).min' hJ).1 - 2, by
        have := two_le_min_erase_zero hI h0 hJ
        have := ((I.erase ⟨0, hn⟩).min' hJ).2
        omega⟩
      (Finset.univ.filter fun j : Fin (n - 1) ↦
        (⟨j.1 + 1, by omega⟩ : Fin n) ∈ I.erase ⟨0, hn⟩) := by
  let J := I.erase ⟨0, hn⟩
  let i₁ := J.min' hJ
  have hi₁_mem : i₁ ∈ J := J.min'_mem hJ
  have hi₁_ge2 : 2 ≤ i₁.1 := two_le_min_erase_zero hI h0 hJ
  ext j
  simp only [nonUnderlinedBetas, h0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  change ((⟨j.1 + 1, _⟩ : Fin n) ∈ J ∨ ∃ i ∈ J, (∀ i' ∈ J, i ≤ i') ∧ j.1 + 2 = i.1) ↔
    j = ⟨i₁.1 - 2, _⟩ ∨ (⟨j.1 + 1, _⟩ : Fin n) ∈ J
  rw [or_comm]
  refine or_congr_left ⟨fun ⟨i, hi, hmin, hji⟩ ↦ ?_, fun hj ↦ ?_⟩
  · have hii₁ : i = i₁ := le_antisymm (hmin i₁ hi₁_mem) (J.min'_le i hi)
    subst hii₁; exact Fin.ext (by dsimp; omega)
  · subst hj; exact ⟨i₁, hi₁_mem, fun i' hi' ↦ J.min'_le i' hi', by dsimp; omega⟩

/-- For any sparse subset `I`, `activeAlphas hn I ⊆ sparsePlus I`. -/
theorem activeAlphas_subset_sparsePlus {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) : activeAlphas hn I ⊆ sparsePlus I := by
  rw [activeAlphas_def]
  split_ifs with h1 h2
  · exact Finset.sdiff_subset
  · exact Finset.insert_subset (subset_sparsePlus hI h2.1) Finset.sdiff_subset
  · exact Finset.sdiff_subset

/-- Tail-boundary characterization of `nonUnderlinedBetas` for an even flock. -/
theorem mem_nonUnderlinedBetas_evenFlockSparse_iff {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n)
    (j : Fin (n - 1)) :
    j ∈ nonUnderlinedBetas hn (evenFlockSparse hn F) ↔
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∉ F.tail.boundaries := by
  rw [mem_nonUnderlinedBetas_of_zero_notMem (zero_notMem_evenFlockSparse hn F),
    mem_evenFlock_tail_boundaries_iff hn F ⟨j.1 + 1, by omega⟩]
  have hlt : j.1 + 1 < n := by omega
  simp [hlt]

/-- Tail-boundary characterization of `nonUnderlinedBetas` for an odd flock. -/
theorem mem_nonUnderlinedBetas_oddFlockSparse_iff {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n)
    (j : Fin (n - 1)) :
    j ∈ nonUnderlinedBetas hn (oddFlockSparse hn F) ↔
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∉ F.tail.boundaries := by
  rw [nonUnderlinedBetas_def, ite_eq_left (zero_mem_oddFlockSparse hn F),
    mem_oddFlock_tail_boundaries_iff hn F ⟨j.1 + 1, by omega⟩]
  have hlt : j.1 + 1 < n := by omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt, forall_true_left, not_and, not_not]
  exact or_iff_not_imp_left

/-- Unified tail-boundary characterization of `nonUnderlinedBetas` across all `Fl : Flock n`. -/
theorem mem_nonUnderlinedBetas_flockContainerEquiv_iff {n : ℕ} (hn : 1 ≤ n) (Fl : Flock n)
    (j : Fin (n - 1)) :
    j ∈ nonUnderlinedBetas hn (flockContainerEquiv hn Fl).1 ↔
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∉ Fl.tail.boundaries := by
  rcases Fl with F | F
  · rw [flockContainerEquiv_inl_coe, Flock.tail_inl]
    exact mem_nonUnderlinedBetas_evenFlockSparse_iff hn F j
  · rw [flockContainerEquiv_inr_coe, Flock.tail_inr]
    exact mem_nonUnderlinedBetas_oddFlockSparse_iff hn F j

/-- Dotted-boundary characterization of `underlinedBetas` for an even flock. -/
theorem mem_underlinedBetas_evenFlockSparse_iff {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n)
    (j : Fin (n - 1)) :
    j ∈ underlinedBetas hn (evenFlockSparse hn F) ↔
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ F.tail.boundaries \ F.head.boundaries := by
  rw [mem_underlinedBetas_of_zero_notMem (zero_notMem_evenFlockSparse hn F),
    mem_evenFlock_dotted_boundaries_iff hn F ⟨j.1 + 1, by omega⟩]

/-- Dotted-boundary characterization of `underlinedBetas` for an odd flock. -/
theorem mem_underlinedBetas_oddFlockSparse_iff {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n)
    (j : Fin (n - 1)) :
    j ∈ underlinedBetas hn (oddFlockSparse hn F) ↔
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ F.tail.boundaries \ F.head.boundaries := by
  rw [mem_underlinedBetas_iff, mem_oddFlock_dotted_boundaries_iff hn F ⟨j.1 + 1, by omega⟩]

/-- Unified dotted-boundary characterization of `underlinedBetas` across all `Fl : Flock n`. -/
theorem mem_underlinedBetas_flockContainerEquiv_iff {n : ℕ} (hn : 1 ≤ n) (Fl : Flock n)
    (j : Fin (n - 1)) :
    j ∈ underlinedBetas hn (flockContainerEquiv hn Fl).1 ↔
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ Fl.tail.boundaries \ Fl.head.boundaries := by
  rcases Fl with F | F
  · rw [flockContainerEquiv_inl_coe, Flock.tail_inl, Flock.head_inl]
    exact mem_underlinedBetas_evenFlockSparse_iff hn F j
  · rw [flockContainerEquiv_inr_coe, Flock.tail_inr, Flock.head_inr]
    exact mem_underlinedBetas_oddFlockSparse_iff hn F j

/-- An index `j : Fin (n - 1)` lies in `nonUnderlinedBetas ∪ underlinedBetas` iff the corresponding
  internal divider `j + 1` is not a solid divider in `Fl.head.boundaries`. -/
theorem mem_union_betas_flockContainerEquiv_iff {n : ℕ} (hn : 1 ≤ n) (Fl : Flock n)
    (j : Fin (n - 1)) :
    j ∈ nonUnderlinedBetas hn (flockContainerEquiv hn Fl).1 ∪
        underlinedBetas hn (flockContainerEquiv hn Fl).1 ↔
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∉ Fl.head.boundaries := by
  have hsub : Fl.head.boundaries ⊆ Fl.tail.boundaries := by
    rcases Fl with F | F
    · rw [Flock.head_inl, Flock.tail_inl]
      exact compositionRefines_iff_boundaries_subset.mp F.head_refines_tail
    · rw [Flock.head_inr, Flock.tail_inr]
      exact compositionRefines_iff_boundaries_subset.mp F.head_refines_tail
  rw [Finset.mem_union, mem_nonUnderlinedBetas_flockContainerEquiv_iff,
    mem_underlinedBetas_flockContainerEquiv_iff, Finset.mem_sdiff]
  let b : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
  change b ∉ Fl.tail.boundaries ∨ b ∈ Fl.tail.boundaries ∧ b ∉ Fl.head.boundaries ↔
    b ∉ Fl.head.boundaries
  exact ⟨fun | Or.inl h => fun hb ↦ h (hsub hb) | Or.inr ⟨_, h⟩ => h,
    fun hb ↦ if hT : b ∈ Fl.tail.boundaries then Or.inr ⟨hT, hb⟩ else Or.inl hT⟩

/-- For every sparse subset `I`, `nonUnderlinedBetas hn I` and `underlinedBetas hn I` are
  disjoint. -/
theorem disjoint_nonUnderlinedBetas_underlinedBetas {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) : Disjoint (nonUnderlinedBetas hn I) (underlinedBetas hn I) := by
  let Fl := (flockContainerEquiv hn).symm ⟨I, hI⟩
  have hFl : (flockContainerEquiv hn Fl).1 = I :=
    congrArg Subtype.val ((flockContainerEquiv hn).apply_symm_apply ⟨I, hI⟩)
  rw [← hFl, Finset.disjoint_left]
  intro j hnon hunder
  exact (mem_nonUnderlinedBetas_flockContainerEquiv_iff hn Fl j).mp hnon
    (Finset.sdiff_subset ((mem_underlinedBetas_flockContainerEquiv_iff hn Fl j).mp hunder))

/-- Canonical index map assigning each non-underlined `\beta`-position in `nonUnderlinedBetas hn I`
  to its corresponding element of `I`. -/
def nonUnderlinedBetaToI {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n))
    (j : nonUnderlinedBetas hn I) : I :=
  if h0 : (⟨0, hn⟩ : Fin n) ∈ I then
    if hjJ : (⟨j.1.1 + 1, by omega⟩ : Fin n) ∈ I.erase ⟨0, hn⟩ then
      ⟨⟨j.1.1 + 1, by omega⟩, Finset.mem_of_mem_erase hjJ⟩
    else
      ⟨⟨0, hn⟩, h0⟩
  else
    ⟨⟨j.1.1 + 1, by omega⟩, (mem_nonUnderlinedBetas_of_zero_notMem h0).mp j.2⟩

/-- Explicit bijection `nonUnderlinedBetas hn I ≃ I` for every sparse `I ≠ {⟨0, hn⟩}`. -/
def nonUnderlinedBetaEquivI {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) (hI_ne : I ≠ {⟨0, hn⟩}) :
    nonUnderlinedBetas hn I ≃ I where
  toFun := nonUnderlinedBetaToI hn I
  invFun i :=
    if h0 : (⟨0, hn⟩ : Fin n) ∈ I then
      have hJ : (I.erase ⟨0, hn⟩).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hemp
        exact hI_ne (hemp.resolve_left (Finset.Nonempty.ne_empty ⟨⟨0, hn⟩, h0⟩))
      if hi0 : i.1 = ⟨0, hn⟩ then
        ⟨⟨((I.erase ⟨0, hn⟩).min' hJ).1 - 2, by
          have := two_le_min_erase_zero hI h0 hJ
          have := ((I.erase ⟨0, hn⟩).min' hJ).2
          omega⟩, by
          rw [nonUnderlinedBetas_of_zero_mem_of_nonempty hI h0 hJ]
          exact Finset.mem_insert_self _ _⟩
      else
        have hiJ : i.1 ∈ I.erase ⟨0, hn⟩ := Finset.mem_erase.mpr ⟨hi0, i.2⟩
        have hi1 : 1 ≤ i.1.1 := Nat.pos_of_ne_zero fun he ↦ hi0 (Fin.ext he : i.1 = ⟨0, hn⟩)
        ⟨⟨i.1.1 - 1, by omega⟩, by
          rw [nonUnderlinedBetas_of_zero_mem_of_nonempty hI h0 hJ]
          refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hidx : (⟨i.1.1 - 1 + 1, by omega⟩ : Fin n) = i.1 := Fin.ext (by dsimp; omega)
          rwa [hidx]⟩
    else
      have hi1 : 1 ≤ i.1.1 := Nat.pos_of_ne_zero fun he ↦
        h0 ((Fin.ext he : i.1 = ⟨0, hn⟩) ▸ i.2)
      ⟨⟨i.1.1 - 1, by omega⟩, (mem_nonUnderlinedBetas_of_zero_notMem h0).mpr (by
        have hidx : (⟨i.1.1 - 1 + 1, by omega⟩ : Fin n) = i.1 := Fin.ext (by dsimp; omega)
        rw [hidx]; exact i.2)⟩
  left_inv j := by
    apply Subtype.ext
    dsimp only [nonUnderlinedBetaToI]
    by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ I
    · have hJ : (I.erase ⟨0, hn⟩).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hemp
        exact hI_ne (hemp.resolve_left (Finset.Nonempty.ne_empty ⟨⟨0, hn⟩, h0⟩))
      simp only [h0, ↓reduceDIte]
      by_cases hjJ : (⟨j.1.1 + 1, by omega⟩ : Fin n) ∈ I.erase ⟨0, hn⟩
      · have hne0 : (⟨j.1.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hjJ).1
        simp only [hjJ, ↓reduceDIte, hne0]
        exact Fin.ext rfl
      · simp only [hjJ, ↓reduceDIte]
        let k : Fin (n - 1) := j.1
        have hk_mem : k ∈ nonUnderlinedBetas hn I := j.2
        rw [nonUnderlinedBetas_of_zero_mem_of_nonempty hI h0 hJ, Finset.mem_insert,
          Finset.mem_filter] at hk_mem
        exact (hk_mem.resolve_right fun h ↦ hjJ h.2).symm
    · simp only [h0, ↓reduceDIte]
      exact Fin.ext rfl
  right_inv i := by
    apply Subtype.ext
    dsimp only [nonUnderlinedBetaToI]
    by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ I
    · have hJ : (I.erase ⟨0, hn⟩).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hemp
        exact hI_ne (hemp.resolve_left (Finset.Nonempty.ne_empty ⟨⟨0, hn⟩, h0⟩))
      simp only [h0, ↓reduceDIte]
      by_cases hi0 : i.1 = ⟨0, hn⟩
      · simp only [hi0, ↓reduceDIte]
        have hi₁_ge2 : 2 ≤ ((I.erase ⟨0, hn⟩).min' hJ).1 := two_le_min_erase_zero hI h0 hJ
        have hnotJ :
            (⟨((I.erase ⟨0, hn⟩).min' hJ).1 - 2 + 1, by
              have := ((I.erase ⟨0, hn⟩).min' hJ).2; omega⟩ : Fin n) ∉ I.erase ⟨0, hn⟩ :=
          fun hm ↦ by
            have hle : ((I.erase ⟨0, hn⟩).min' hJ).1 ≤ ((I.erase ⟨0, hn⟩).min' hJ).1 - 2 + 1 :=
              (I.erase ⟨0, hn⟩).min'_le _ hm
            omega
        rw [dite_eq_right hnotJ]
      · have hi1 : 1 ≤ i.1.1 := Nat.pos_of_ne_zero fun he ↦ hi0 (Fin.ext he : i.1 = ⟨0, hn⟩)
        have hiJ : (⟨i.1.1 - 1 + 1, by omega⟩ : Fin n) ∈ I.erase ⟨0, hn⟩ := by
          have hidx : (⟨i.1.1 - 1 + 1, by omega⟩ : Fin n) = i.1 := Fin.ext (by dsimp; omega)
          rw [hidx]; exact Finset.mem_erase.mpr ⟨hi0, i.2⟩
        simp only [hi0, ↓reduceDIte, hiJ]
        exact Fin.ext (by dsimp; omega)
    · have hi1 : 1 ≤ i.1.1 := Nat.pos_of_ne_zero fun he ↦
        h0 ((Fin.ext he : i.1 = ⟨0, hn⟩) ▸ i.2)
      simp only [h0, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)

/-- Applying `nonUnderlinedBetaEquivI` evaluates `nonUnderlinedBetaToI`. -/
@[simp]
theorem nonUnderlinedBetaEquivI_apply {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) (hI_ne : I ≠ {⟨0, hn⟩}) (j : nonUnderlinedBetas hn I) :
    nonUnderlinedBetaEquivI hn hI hI_ne j = nonUnderlinedBetaToI hn I j := by rfl

/-- Exact cardinality of `nonUnderlinedBetas hn I` for sparse `I`: `0` when `I = {⟨0, hn⟩}` and
  `I.card` otherwise (`k` in the even case, `k + 1` in the nontrivial odd case). -/
theorem card_nonUnderlinedBetas {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) :
    (nonUnderlinedBetas hn I).card = if I = {⟨0, hn⟩} then 0 else I.card := by
  by_cases h1 : I = {⟨0, hn⟩}
  · subst h1; simp
  · rw [ite_eq_right h1, ← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (nonUnderlinedBetaEquivI hn hI h1)

/-- For sparse `I ≠ {⟨0, hn⟩}`, `(nonUnderlinedBetas hn I).card = I.card`. -/
theorem card_nonUnderlinedBetas_of_ne_singleton_zero {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) (hI_ne : I ≠ {⟨0, hn⟩}) :
    (nonUnderlinedBetas hn I).card = I.card := by
  rw [card_nonUnderlinedBetas hn hI, ite_eq_right hI_ne]

/-- Exact cardinality of `underlinedBetas hn I` for sparse `I`: `containerHalfDim hn I - 1`
  (i.e. `I.card - 1` when `0 ∉ I` and `I.card - 2` when `0 ∈ I`). -/
theorem card_underlinedBetas {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) :
    (underlinedBetas hn I).card = containerHalfDim hn I - 1 := by
  let J := I.erase ⟨0, hn⟩
  change (underlinedBetas hn I).card = J.card - 1
  by_cases hJ : J.Nonempty
  · let i₁ := J.min' hJ
    have hbij : (underlinedBetas hn I).card = (J.erase i₁).card := by
      refine Finset.card_bij
        (fun j hj ↦ ⟨j.1 + 2, by
          rcases mem_underlinedBetas_iff.mp hj with ⟨i, _, _, hji⟩; have := i.2; omega⟩)
        (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
        (fun i hi ↦ ?_)
      · rcases mem_underlinedBetas_iff.mp hj with ⟨i, hiJ, ⟨i', hi'J, hlt⟩, hji⟩
        have hieq : (⟨j.1 + 2, by have := i.2; omega⟩ : Fin n) = i := Fin.ext hji
        rw [hieq]
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hiJ⟩
        subst heq; exact not_lt_of_ge (J.min'_le i' hi'J) hlt
      · have hi_ne : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have hiJ : i ∈ J := (Finset.mem_erase.mp hi).2
        have hlt : i₁ < i := lt_of_le_of_ne (J.min'_le i hiJ) hi_ne.symm
        have hsp := (isSparseSubset_def n I).mp hI i₁
          (Finset.mem_of_mem_erase (J.min'_mem hJ)) i (Finset.mem_of_mem_erase hiJ) hlt
        refine ⟨⟨i.1 - 2, by have := i.2; omega⟩, mem_underlinedBetas_iff.mpr
          ⟨i, hiJ, ⟨i₁, J.min'_mem hJ, hlt⟩, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hbij, Finset.card_erase_of_mem (J.min'_mem hJ)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    have hemp : underlinedBetas hn I = ∅ := by
      ext j; simp only [mem_underlinedBetas_iff, Finset.notMem_empty, iff_false]
      rintro ⟨i, hi, _⟩; exact Finset.notMem_empty i (hJ ▸ hi)
    rw [hemp, hJ]; rfl

/-- Exact cardinality of `activeAlphas hn I` for sparse `I`. -/
theorem card_activeAlphas {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)} (hI : IsSparseSubset n I) :
    (activeAlphas hn I).card =
      if I = ∅ then n - 1
      else if (⟨0, hn⟩ : Fin n) ∈ I ∧ 2 ≤ I.card then (sparsePlus I).card - I.card + 1
      else (sparsePlus I).card - I.card := by
  have hsub := subset_sparsePlus hI
  rw [activeAlphas_def]
  split_ifs with h1 h2
  · subst h1
    rw [sparsePlus_empty, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton]
  · have h0not : (⟨0, hn⟩ : Fin n) ∉ sparsePlus I \ I := fun hm ↦ (Finset.mem_sdiff.mp hm).2 h2.1
    rw [Finset.card_insert_of_notMem h0not, Finset.card_sdiff_of_subset hsub]
  · rw [Finset.card_sdiff_of_subset hsub]

/-- The cardinalities of `underlinedBetas hn I` and `activeAlphas hn I` sum to `|I⁺| - 1`. -/
theorem card_underlinedBetas_add_card_activeAlphas_eq_sub_one {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (Fin n)} (hI : IsSparseSubset n I) :
    (underlinedBetas hn I).card + (activeAlphas hn I).card = (sparsePlus I).card - 1 := by
  have hle := card_le_card_sparsePlus hI
  have hpos := sparsePlus_card_pos hn hI
  rw [card_underlinedBetas hn hI, card_activeAlphas hn hI]
  split_ifs with h1 h2
  · subst h1; simp
  · rw [containerHalfDim_of_zero_mem hn h2.1]; have := h2.2; omega
  · by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ I
    · have hcard1 : I.card = 1 := by
        have hge1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h0⟩
        by_contra hne1; exact h2 ⟨h0, by omega⟩
      rw [containerHalfDim_of_zero_mem hn h0, hcard1]; omega
    · have hge1 : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h1)
      rw [containerHalfDim_of_zero_notMem hn h0]; omega

/-- The cardinalities of `underlinedBetas hn I` and `activeAlphas hn I` sum to `bInvariantCount I`.
-/
theorem card_underlinedBetas_add_card_activeAlphas {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) :
    (underlinedBetas hn I).card + (activeAlphas hn I).card = bInvariantCount I := by
  rw [card_underlinedBetas_add_card_activeAlphas_eq_sub_one hn hI,
    bInvariantCount_eq_card_sparsePlus_sub_one hn hI]

/-! ### 2. Explicit `(A, B)` Stabilizer Character Assignment & Commutator Validity -/

/-- Canonical index bijection splitting `Fin (bInvariantCount I)` across `underlinedBetas hn I` and
  `activeAlphas hn I`. -/
noncomputable def bInvSplitEquiv {n : ℕ} {I : Finset (Fin n)} (hn : 1 ≤ n)
    (hI : IsSparseSubset n I) :
    (underlinedBetas hn I ⊕ activeAlphas hn I) ≃ Fin (bInvariantCount I) :=
  ((underlinedBetas hn I).equivFin.sumCongr (activeAlphas hn I).equivFin).trans
    (finSumFinEquiv.trans (finCongr (card_underlinedBetas_add_card_activeAlphas hn hI)))

/-- Explicit `\alpha`-coefficient assignment `A : Fin n → Fq` for the stabilizer linear character of
  an `M`-class in `C(I)` with invariant pair `(u, v)`. -/
noncomputable def modelCoeffA {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq)
    (i : Fin n) : Fq :=
  if hi : i ∈ activeAlphas hn I then
    v (bInvSplitEquiv hn hI (Sum.inr ⟨i, hi⟩))
  else if h1 : I = {⟨0, hn⟩} ∧ i = ⟨0, hn⟩ then
    (u ⟨⟨0, hn⟩, h1.1 ▸ Finset.mem_singleton_self _⟩ : Fq)
  else
    0

/-- Unfolding identity for `modelCoeffA`. -/
theorem modelCoeffA_def {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq)
    (i : Fin n) : modelCoeffA hn hI u v i =
      if hi : i ∈ activeAlphas hn I then
        v (bInvSplitEquiv hn hI (Sum.inr ⟨i, hi⟩))
      else if h1 : I = {⟨0, hn⟩} ∧ i = ⟨0, hn⟩ then
        (u ⟨⟨0, hn⟩, h1.1 ▸ Finset.mem_singleton_self _⟩ : Fq)
      else 0 := by rfl

/-- Explicit `\beta`-coefficient assignment `B : Fin (n - 1) → Fq` for the stabilizer linear
  character of an `M`-class in `C(I)` with invariant pair `(u, v)`. -/
noncomputable def modelCoeffB {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq)
    (j : Fin (n - 1)) : Fq :=
  if hj1 : j ∈ nonUnderlinedBetas hn I then
    (u (nonUnderlinedBetaToI hn I ⟨j, hj1⟩) : Fq)
  else if hj2 : j ∈ underlinedBetas hn I then
    v (bInvSplitEquiv hn hI (Sum.inl ⟨j, hj2⟩))
  else
    0

/-- Unfolding identity for `modelCoeffB`. -/
theorem modelCoeffB_def {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq)
    (j : Fin (n - 1)) : modelCoeffB hn hI u v j =
      if hj1 : j ∈ nonUnderlinedBetas hn I then
        (u (nonUnderlinedBetaToI hn I ⟨j, hj1⟩) : Fq)
      else if hj2 : j ∈ underlinedBetas hn I then
        v (bInvSplitEquiv hn hI (Sum.inl ⟨j, hj2⟩))
      else 0 := by rfl

/-- On `i ∈ activeAlphas hn I`, `modelCoeffA` evaluates to the corresponding `b`-invariant entry. -/
@[simp]
theorem modelCoeffA_of_mem_activeAlphas {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq)
    {i : Fin n} (hi : i ∈ activeAlphas hn I) :
    modelCoeffA hn hI u v i = v (bInvSplitEquiv hn hI (Sum.inr ⟨i, hi⟩)) :=
  dite_eq_left hi

/-- For `I = ∅`, `modelCoeffA` vanishes at `⟨0, hn⟩`. -/
@[simp]
theorem modelCoeffA_empty_zero {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (u : (∅ : Finset (Fin n)) → Fqˣ) (v : Fin (bInvariantCount (∅ : Finset (Fin n))) → Fq) :
    modelCoeffA hn (isSparseSubset_empty n) u v ⟨0, hn⟩ = 0 := by
  have hnot : (⟨0, hn⟩ : Fin n) ∉ activeAlphas hn (∅ : Finset (Fin n)) := by simp
  have hne : ¬ ((∅ : Finset (Fin n)) = {⟨0, hn⟩} ∧ (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩) := by simp
  rw [modelCoeffA_def, dite_eq_right hnot, dite_eq_right hne]

/-- For `I = {⟨0, hn⟩}`, `modelCoeffA` at `⟨0, hn⟩` equals `(u ⟨⟨0, hn⟩, _⟩ : Fq)`. -/
@[simp]
theorem modelCoeffA_singleton_zero_apply_zero {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (u : ({⟨0, hn⟩} : Finset (Fin n)) → Fqˣ)
    (v : Fin (bInvariantCount ({⟨0, hn⟩} : Finset (Fin n))) → Fq) :
    modelCoeffA hn (isSparseSubset_singleton ⟨0, hn⟩) u v ⟨0, hn⟩ =
      (u ⟨⟨0, hn⟩, Finset.mem_singleton_self _⟩ : Fq) := by
  have hnot : (⟨0, hn⟩ : Fin n) ∉ activeAlphas hn ({⟨0, hn⟩} : Finset (Fin n)) := by simp
  rw [modelCoeffA_def, dite_eq_right hnot, dite_eq_left ⟨rfl, rfl⟩]

/-- On `j ∈ nonUnderlinedBetas hn I`, `modelCoeffB` equals `(u (nonUnderlinedBetaEquivI _ j) : Fq)`.
-/
theorem modelCoeffB_of_mem_nonUnderlinedBetas {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq)
    {j : Fin (n - 1)} (hj : j ∈ nonUnderlinedBetas hn I) :
    modelCoeffB hn hI u v j =
      (u (nonUnderlinedBetaEquivI hn hI
        (fun h1 ↦ by subst h1; simp at hj) ⟨j, hj⟩) : Fq) :=
  dite_eq_left hj

/-- On `j ∈ nonUnderlinedBetas hn I`, `modelCoeffB hn hI u v j` is always nonzero. -/
theorem modelCoeffB_ne_zero_of_mem_nonUnderlinedBetas {n : ℕ} {Fq : Type*} [Field Fq]
    {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ)
    (v : Fin (bInvariantCount I) → Fq) {j : Fin (n - 1)} (hj : j ∈ nonUnderlinedBetas hn I) :
    modelCoeffB hn hI u v j ≠ 0 := by
  rw [modelCoeffB_def, dite_eq_left hj]; exact Units.ne_zero _

/-- On `j ∈ underlinedBetas hn I`, `modelCoeffB` evaluates to the corresponding `b`-invariant. -/
@[simp]
theorem modelCoeffB_of_mem_underlinedBetas {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq)
    {j : Fin (n - 1)} (hj : j ∈ underlinedBetas hn I) :
    modelCoeffB hn hI u v j = v (bInvSplitEquiv hn hI (Sum.inl ⟨j, hj⟩)) := by
  have hj1 : j ∉ nonUnderlinedBetas hn I :=
    Finset.disjoint_right.mp (disjoint_nonUnderlinedBetas_underlinedBetas hn hI) hj
  rw [modelCoeffB_def, dite_eq_right hj1, dite_eq_left hj]

/-- Outside `nonUnderlinedBetas hn I ∪ underlinedBetas hn I`, `modelCoeffB` vanishes. -/
theorem modelCoeffB_eq_zero_of_notMem {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq)
    {j : Fin (n - 1)} (hj : j ∉ nonUnderlinedBetas hn I ∪ underlinedBetas hn I) :
    modelCoeffB hn hI u v j = 0 := by
  rw [Finset.mem_union, not_or] at hj
  rw [modelCoeffB_def, dite_eq_right hj.1, dite_eq_right hj.2]

@[simp]
theorem modelCoeffB_empty {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (u : (∅ : Finset (Fin n)) → Fqˣ) (v : Fin (bInvariantCount (∅ : Finset (Fin n))) → Fq) :
    modelCoeffB hn (isSparseSubset_empty n) u v = 0 :=
  funext fun j ↦ modelCoeffB_eq_zero_of_notMem hn _ u v (by simp)

@[simp]
theorem modelCoeffB_singleton_zero {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (u : ({⟨0, hn⟩} : Finset (Fin n)) → Fqˣ)
    (v : Fin (bInvariantCount ({⟨0, hn⟩} : Finset (Fin n))) → Fq) :
    modelCoeffB hn (isSparseSubset_singleton ⟨0, hn⟩) u v = 0 :=
  funext fun j ↦ modelCoeffB_eq_zero_of_notMem hn _ u v (by simp)

/-- `modelCoeffA` vanishes identically on `sparseMinus I`. -/
theorem modelCoeffA_eq_zero_of_mem_sparseMinus {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq)
    {i : Fin n} (hi : i ∈ sparseMinus I) : modelCoeffA hn hI u v i = 0 := by
  have hnotA : i ∉ activeAlphas hn I := fun hm ↦
    mem_sparsePlus_iff.mp (activeAlphas_subset_sparsePlus hn hI hm) hi
  have hnot0 : ¬ (I = {⟨0, hn⟩} ∧ i = ⟨0, hn⟩) := by
    rintro ⟨rfl, rfl⟩
    exact mem_sparsePlus_iff.mp (subset_sparsePlus hI (Finset.mem_singleton_self _)) hi
  rw [modelCoeffA_def, dite_eq_right hnotA, dite_eq_right hnot0]

/-- Commutator vanishing property: whenever both `j` and `j + 1` belong to `sparsePlus I`,
  `modelCoeffB hn hI u v j = 0`. -/
theorem modelCoeffB_eq_zero_of_adj_sparsePlus {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq)
    (j : Fin (n - 1)) (hj0 : (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I)
    (hj1 : (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I) :
    modelCoeffB hn hI u v j = 0 := by
  refine modelCoeffB_eq_zero_of_notMem hn hI u v fun hmem ↦ ?_
  have hnotI1 : (⟨j.1 + 1, by omega⟩ : Fin n) ∉ I := fun hm ↦
    mem_sparsePlus_iff.mp hj0 (mem_sparseMinus_iff.mpr (Or.inr ⟨by dsimp; omega, hm⟩))
  have hnotI2 : ∀ i ∈ I.erase ⟨0, hn⟩, j.1 + 2 ≠ i.1 := fun i hi heq ↦ by
    have hi_eq : (⟨(j.1 + 1) + 1, by have := i.2; omega⟩ : Fin n) = i := Fin.ext heq
    exact mem_sparsePlus_iff.mp hj1 (mem_sparseMinus_iff.mpr
      (Or.inr ⟨by have := i.2; dsimp; omega, hi_eq ▸ Finset.mem_of_mem_erase hi⟩))
  rcases Finset.mem_union.mp hmem with hnon | hunder
  · rw [nonUnderlinedBetas_def] at hnon
    split_ifs at hnon with h0
    · rcases (Finset.mem_filter.mp hnon).2 with hjJ | ⟨i, hiJ, _, hji⟩
      · exact hnotI1 (Finset.mem_of_mem_erase hjJ)
      · exact hnotI2 i hiJ hji
    · exact hnotI1 (Finset.mem_filter.mp hnon).2
  · rcases mem_underlinedBetas_iff.mp hunder with ⟨i, hiJ, _, hji⟩
    exact hnotI2 i hiJ hji

/-- The explicit coefficient pair `(modelCoeffA hn hI u v, modelCoeffB hn hI u v)` always satisfies
  `IsValidStabilizerCharCoeff I`, so possible non-commutativity of `containerStabilizer Fq I` never
  affects the model character assignment. -/
theorem isValidStabilizerCharCoeff_modelCoeff {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ) (v : Fin (bInvariantCount I) → Fq) :
    IsValidStabilizerCharCoeff I (modelCoeffA hn hI u v) (modelCoeffB hn hI u v) :=
  ⟨fun _ hi ↦ modelCoeffA_eq_zero_of_mem_sparseMinus hn hI u v hi,
   modelCoeffB_eq_zero_of_adj_sparsePlus hn hI u v⟩

end Papers.arxiv_2507_03769
