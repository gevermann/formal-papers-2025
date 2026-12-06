module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjay Mishra, "Simplicial Homology Groups", arXiv:2511.03326, https://arxiv.org/abs/2511.03326.
Original paper copyright (c) 2025 Sanjay Mishra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Simplex
public import Papers.arxiv_2511_03326.Defs

/-!
# Oriented Simplices and Vertex Orderings (`arXiv:2511.03326`, Section 2)

Formalization of Section 2 (*Oriented Simplex*) of Sanjay Mishra, *Simplicial Homology Groups*
(`5HomologyGroups.tex`, `arXiv:2511.03326`). Covers vertex-ordering
equivalence classes, orientation counts (`2` for `1 ≤ p`, `1` for `p = 0`), the inversion-count
parity algorithm (citing `Equiv.Perm.even_card_inversions_iff_mem_alternatingGroup` and
`Equiv.Perm.odd_card_inversions_iff_sign_eq_neg_one`), and all worked examples on `0`-, `1`-, `2`-,
and `3`-simplices.

## Main declarations

- **Equivalence relation and orientation counts**:
  - `Papers.arxiv_2511_03326.ordering_isEquivalence`,
    `Papers.arxiv_2511_03326.ordering_equivalence_and_two_orientations`,
    `Papers.arxiv_2511_03326.ordering_zero_simplex_unique_orientation`,
    `Papers.arxiv_2511_03326.ordering_zero_simplex_not_two_orientations`.
- **Inversion-count parity algorithm and `[2, 0, 1]` example**:
  - `Papers.arxiv_2511_03326.even_perm_iff_even_inversions`,
    `Papers.arxiv_2511_03326.odd_perm_iff_odd_inversions`,
    `Papers.arxiv_2511_03326.twoZeroOnePerm`,
    `Papers.arxiv_2511_03326.inversions_twoZeroOnePerm`,
    `Papers.arxiv_2511_03326.card_inversions_twoZeroOnePerm`,
    `Papers.arxiv_2511_03326.even_card_inversions_twoZeroOnePerm`,
    `Papers.arxiv_2511_03326.sign_twoZeroOnePerm`,
    `Papers.arxiv_2511_03326.twoZeroOnePerm_mem_alternatingGroup`.
- **Worked permutation and `2`-simplex ordering examples**:
  - `Papers.arxiv_2511_03326.idPerm2`, `Papers.arxiv_2511_03326.cyclicPerm2`,
    `Papers.arxiv_2511_03326.swap01Perm2`, `Papers.arxiv_2511_03326.swap12Perm2`,
    `Papers.arxiv_2511_03326.swap02Perm2`,
    `Papers.arxiv_2511_03326.cyclicPerm2_eq_mul_swaps`,
    `Papers.arxiv_2511_03326.sign_cyclicPerm2`,
    `Papers.arxiv_2511_03326.cyclicPerm2_mem_alternatingGroup`,
    `Papers.arxiv_2511_03326.sign_swap01Perm2`,
    `Papers.arxiv_2511_03326.swap01Perm2_notMem_alternatingGroup`,
    `Papers.arxiv_2511_03326.refl_equiv_cyclicPerm2`,
    `Papers.arxiv_2511_03326.not_refl_equiv_swap01Perm2`.
- **Classification of `Equiv.Perm (Fin 3)` and `2`-simplex orientation classes**:
  - `Papers.arxiv_2511_03326.evenPermClassFin3`,
    `Papers.arxiv_2511_03326.oddPermClassFin3`,
    `Papers.arxiv_2511_03326.mem_alternatingGroup_fin_three_iff`,
    `Papers.arxiv_2511_03326.notMem_alternatingGroup_fin_three_iff`,
    `Papers.arxiv_2511_03326.mem_evenPermClassFin3_iff`,
    `Papers.arxiv_2511_03326.mem_oddPermClassFin3_iff`,
    `Papers.arxiv_2511_03326.sign_eq_one_of_mem_evenPermClassFin3`,
    `Papers.arxiv_2511_03326.sign_eq_neg_one_of_mem_oddPermClassFin3`,
    `Papers.arxiv_2511_03326.simplexOrientation_mk_eq_of_mem_evenPermClassFin3`,
    `Papers.arxiv_2511_03326.simplexOrientation_mk_eq_opposite_of_mem_oddPermClassFin3`,
    `Papers.arxiv_2511_03326.evenPermClassFin3_card`,
    `Papers.arxiv_2511_03326.oddPermClassFin3_card`,
    `Papers.arxiv_2511_03326.disjoint_evenPermClassFin3_oddPermClassFin3`,
    `Papers.arxiv_2511_03326.evenPermClassFin3_union_oddPermClassFin3`,
    `Papers.arxiv_2511_03326.perm_fin_three_eq_or`,
    `Papers.arxiv_2511_03326.twoSimplex_natCard_simplexOrientation`,
    `Papers.arxiv_2511_03326.swap12_not_even`.
- **Oriented `1`-, `2`-, and `3`-simplex examples**:
  - `Papers.arxiv_2511_03326.orientedEdge01`, `Papers.arxiv_2511_03326.orientedEdge10`,
    `Papers.arxiv_2511_03326.orientedEdge10_eq_opposite`,
    `Papers.arxiv_2511_03326.orientedEdge01_isOpposite_orientedEdge10`,
    `Papers.arxiv_2511_03326.natCard_oneSimplexComplex_orientedSimplex_one`.
  - `Papers.arxiv_2511_03326.orientedTriangle012`,
    `Papers.arxiv_2511_03326.orientedTriangle120`,
    `Papers.arxiv_2511_03326.orientedTriangle201`,
    `Papers.arxiv_2511_03326.orientedTriangle021`,
    `Papers.arxiv_2511_03326.orientedTriangle210`,
    `Papers.arxiv_2511_03326.orientedTriangle102`,
    `Papers.arxiv_2511_03326.orientedTriangle120_eq`,
    `Papers.arxiv_2511_03326.orientedTriangle201_eq`,
    `Papers.arxiv_2511_03326.orientedTriangle021_eq_opposite`,
    `Papers.arxiv_2511_03326.orientedTriangle210_eq_opposite`,
    `Papers.arxiv_2511_03326.orientedTriangle102_eq_opposite`,
    `Papers.arxiv_2511_03326.natCard_filledTriangleComplex_orientedSimplex_two`.
  - `Papers.arxiv_2511_03326.orientedTet0123`,
    `Papers.arxiv_2511_03326.orientedTet1203`,
    `Papers.arxiv_2511_03326.orientedTet1023`,
    `Papers.arxiv_2511_03326.orientedTet1203_eq`,
    `Papers.arxiv_2511_03326.orientedTet1023_eq_opposite`,
    `Papers.arxiv_2511_03326.natCard_tetrahedronComplex_orientedSimplex_three`.

## Source correspondence

- `5HomologyGroups.tex`
  (Section 2, *Oriented Simplex*, lines 138–429):
  - Definition 2.1 (*Permutation of the Vertices of a Simplex*) and Observation (lines 141–182):
    `SimplexOrdering`, `SimplexOrdering.permute`, `twoZeroOnePerm`.
  - Example 2.1 (lines 184–193), Definition 2.2 (*Even and Odd Permutations of the Vertex Set*,
    lines 195–211), Example 2.2 (lines 213–242), and Example 2.4 (lines 285–289): `cyclicPerm2`,
    `swap01Perm2`, `cyclicPerm2_eq_mul_swaps`, `sign_cyclicPerm2`, `sign_swap01Perm2`,
    `refl_equiv_cyclicPerm2`, `not_refl_equiv_swap01Perm2`.
  - Algorithm 1 (lines 244–264) and Example 2.3 (lines 266–278): `even_perm_iff_even_inversions`,
    `odd_perm_iff_odd_inversions`, `twoZeroOnePerm`, `card_inversions_twoZeroOnePerm`,
    `sign_twoZeroOnePerm`.
  - Definition 2.3 (*Equivalence of Ordering of Vertex*, lines 280–283), Theorem 2.4
    (*Ordering as an Equivalence Relation*, lines 291–298), and Definition 2.5
    (*Orientation of Simplex*, lines 300–304): `ordering_isEquivalence`,
    `ordering_equivalence_and_two_orientations`, `ordering_zero_simplex_unique_orientation`,
    `ordering_zero_simplex_not_two_orientations`.
  - Example 2.5 (*Orientation of a 2-Simplex*, lines 305–326): `evenPermClassFin3`,
    `oddPermClassFin3`, `mem_alternatingGroup_fin_three_iff`,
    `twoSimplex_natCard_simplexOrientation`, `swap12_not_even`.
  - Definition 2.6 (*Oriented Simplex*, lines 328–334) and Example 2.6 (*Oriented 1-Simplex*,
    lines 336–369): `orientedEdge01`, `orientedEdge10`, `orientedEdge10_eq_opposite`,
    `orientedEdge01_isOpposite_orientedEdge10`,
    `natCard_oneSimplexComplex_orientedSimplex_one`.
  - Example 2.7 (*Oriented 2-Simplex*, lines 371–425): `orientedTriangle012`,
    `orientedTriangle120_eq`, `orientedTriangle201_eq`, `orientedTriangle021_eq_opposite`,
    `orientedTriangle210_eq_opposite`, `orientedTriangle102_eq_opposite`,
    `natCard_filledTriangleComplex_orientedSimplex_two`.
  - Example 2.8 (*Oriented 3-simplex*, lines 427–429): `orientedTet0123`, `orientedTet1203_eq`,
    `orientedTet1023_eq_opposite`, `natCard_tetrahedronComplex_orientedSimplex_three`.

## Formalization Notes

- Line 309 of `5HomologyGroups.tex` misprints $(\mathbf{a}_0, \mathbf{a}_2, \mathbf{a}_1)$
  instead of $(\mathbf{a}_0, \mathbf{a}_1, \mathbf{a}_2)$ in the list of even permutations before
  stating $E$ accurately on line 323; `swap12_not_even` verifies that `Equiv.swap 1 2` has sign
  `-1`.
- Theorem 2.4 and Definition 2.5 state that the even-permutation equivalence classes define two
  orientations of a $p$-simplex without explicitly excluding $p = 0$; a $0$-simplex admits only
  one ordering and therefore has `1` orientation (`ordering_zero_simplex_unique_orientation`,
  `ordering_zero_simplex_not_two_orientations`).
- Example 2.8 (line 428) is left as a placeholder in the source manuscript;
  `orientedTet0123` and its accompanying orientation theorems record the `3`-simplex case.
-/

public section

namespace Papers.arxiv_2511_03326

open AbstractSimplicialComplex

universe u

/-! ### 1. Equivalence relation and orientation counts -/

section EquivalenceAndCount

/-- Even-permutation equivalence on vertex orderings of a `(p + 1)`-element set is an
equivalence relation. -/
theorem ordering_isEquivalence (V : Type u) (p : ℕ) :
    Equivalence (SimplexOrdering.Equiv (V := V) (p := p)) :=
  ⟨SimplexOrdering.equiv_refl, fun h ↦ SimplexOrdering.equiv_symm h,
    fun h₁ h₂ ↦ SimplexOrdering.equiv_trans h₁ h₂⟩

/-- For `1 ≤ p` and any nonempty `(p + 1)`-element vertex ordering type, even-permutation
equivalence is an equivalence relation with exactly `2` orientation equivalence classes. -/
theorem ordering_equivalence_and_two_orientations {V : Type u} {p : ℕ} (hp : 1 ≤ p)
    (hV : Nonempty (SimplexOrdering V p)) :
    Equivalence (SimplexOrdering.Equiv (V := V) (p := p)) ∧
      Nat.card (SimplexOrientation V p) = 2 := by
  cases p with
  | zero => omega
  | succ q => exact ⟨ordering_isEquivalence V (q + 1), natCard_simplexOrientation_succ q hV⟩

/-- A `0`-simplex with an admissible vertex ordering has a unique orientation (`1` class). -/
theorem ordering_zero_simplex_unique_orientation {V : Type u}
    (hV : Nonempty (SimplexOrdering V 0)) :
    Nat.card (SimplexOrientation V 0) = 1 :=
  natCard_simplexOrientation_zero hV

/-- A `0`-simplex on `Fin 1` has `1` orientation rather than `2`, witnessing that `1 ≤ p` is
sharp for having two distinct orientations. -/
theorem ordering_zero_simplex_not_two_orientations :
    Nat.card (SimplexOrientation (Fin 1) 0) ≠ 2 := by
  rw [natCard_simplexOrientation_fin_one]
  decide

end EquivalenceAndCount

/-! ### 2. Inversion-count parity algorithm and `[2, 0, 1]` example -/

section Inversions

/-- A permutation of `Fin n` is even (lies in `alternatingGroup (Fin n)`) if and only if its
number of inversions is even. -/
theorem even_perm_iff_even_inversions {n : ℕ} (f : Equiv.Perm (Fin n)) :
    f ∈ alternatingGroup (Fin n) ↔ Even (Finset.univ.inversions f).card :=
  (Equiv.Perm.even_card_inversions_iff_mem_alternatingGroup f).symm

/-- A permutation of `Fin n` has sign `-1` (is odd) if and only if its number of inversions is
odd. -/
theorem odd_perm_iff_odd_inversions {n : ℕ} (f : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign f = -1 ↔ Odd (Finset.univ.inversions f).card :=
  (Equiv.Perm.odd_card_inversions_iff_sign_eq_neg_one f).symm

/-- The permutation `[2, 0, 1]` on `Fin 3`, sending `0 ↦ 2`, `1 ↦ 0`, `2 ↦ 1`. -/
@[nolint defsWithUnderscore]
def twoZeroOnePerm : Equiv.Perm (Fin 3) := (finRotate 3) ^ 2

/-- Definitional equation for `twoZeroOnePerm`. -/
theorem twoZeroOnePerm_def : twoZeroOnePerm = (finRotate 3) ^ 2 := by rfl

/-- `twoZeroOnePerm` sends `0` to `2`. -/
@[simp]
theorem twoZeroOnePerm_zero : twoZeroOnePerm 0 = 2 := by decide

/-- `twoZeroOnePerm` sends `1` to `0`. -/
@[simp]
theorem twoZeroOnePerm_one : twoZeroOnePerm 1 = 0 := by decide

/-- `twoZeroOnePerm` sends `2` to `1`. -/
@[simp]
theorem twoZeroOnePerm_two : twoZeroOnePerm 2 = 1 := by decide

/-- The inversions of `twoZeroOnePerm = [2, 0, 1]` are precisely `(0, 1)` and `(0, 2)`. -/
theorem inversions_twoZeroOnePerm :
    Finset.univ.inversions twoZeroOnePerm = {(0, 1), (0, 2)} := by
  ext ⟨i, j⟩
  simp only [Finset.mem_inversions, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  revert i j
  decide

/-- The permutation `[2, 0, 1]` has `2` inversions. -/
theorem card_inversions_twoZeroOnePerm :
    (Finset.univ.inversions twoZeroOnePerm).card = 2 := by
  rw [inversions_twoZeroOnePerm]
  decide

/-- The inversion count of `[2, 0, 1]` is even. -/
theorem even_card_inversions_twoZeroOnePerm :
    Even (Finset.univ.inversions twoZeroOnePerm).card := by
  rw [card_inversions_twoZeroOnePerm]
  exact ⟨1, rfl⟩

/-- The permutation `[2, 0, 1]` belongs to `alternatingGroup (Fin 3)`. -/
theorem twoZeroOnePerm_mem_alternatingGroup : twoZeroOnePerm ∈ alternatingGroup (Fin 3) :=
  (even_perm_iff_even_inversions twoZeroOnePerm).mpr even_card_inversions_twoZeroOnePerm

/-- The permutation `[2, 0, 1]` has sign `1`. -/
theorem sign_twoZeroOnePerm : Equiv.Perm.sign twoZeroOnePerm = 1 :=
  Equiv.Perm.mem_alternatingGroup.mp twoZeroOnePerm_mem_alternatingGroup

end Inversions

/-! ### 3. Permutations and orientation classes of a `2`-simplex (`Fin 3`) -/

section TwoSimplexPermutations

/-- The identity permutation `(0, 1, 2)` on `Fin 3`. -/
@[nolint defsWithUnderscore]
def idPerm2 : Equiv.Perm (Fin 3) := 1

/-- Definitional equation for `idPerm2`. -/
theorem idPerm2_def : idPerm2 = (1 : Equiv.Perm (Fin 3)) := by rfl

/-- Applying `idPerm2` fixes every element of `Fin 3`. -/
@[simp]
theorem idPerm2_apply (i : Fin 3) : idPerm2 i = i := by rfl

/-- The `3`-cycle permutation `finRotate 3` on `Fin 3`, sending `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0`. -/
@[nolint defsWithUnderscore]
def cyclicPerm2 : Equiv.Perm (Fin 3) := finRotate 3

/-- Definitional equation for `cyclicPerm2`. -/
theorem cyclicPerm2_def : cyclicPerm2 = finRotate 3 := by rfl

/-- `cyclicPerm2` sends `0` to `1`. -/
@[simp]
theorem cyclicPerm2_zero : cyclicPerm2 0 = 1 := by decide

/-- `cyclicPerm2` sends `1` to `2`. -/
@[simp]
theorem cyclicPerm2_one : cyclicPerm2 1 = 2 := by decide

/-- `cyclicPerm2` sends `2` to `0`. -/
@[simp]
theorem cyclicPerm2_two : cyclicPerm2 2 = 0 := by decide

/-- The transposition `(0 1)` on `Fin 3`, giving `(1, 0, 2)`. -/
@[nolint defsWithUnderscore]
def swap01Perm2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Definitional equation for `swap01Perm2`. -/
theorem swap01Perm2_def : swap01Perm2 = Equiv.swap (0 : Fin 3) 1 := by rfl

/-- `swap01Perm2` sends `0` to `1`. -/
@[simp]
theorem swap01Perm2_zero : swap01Perm2 0 = 1 := by decide

/-- `swap01Perm2` sends `1` to `0`. -/
@[simp]
theorem swap01Perm2_one : swap01Perm2 1 = 0 := by decide

/-- `swap01Perm2` fixes `2`. -/
@[simp]
theorem swap01Perm2_two : swap01Perm2 2 = 2 := by decide

/-- The transposition `(1 2)` on `Fin 3`, giving `(0, 2, 1)`. -/
@[nolint defsWithUnderscore]
def swap12Perm2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Definitional equation for `swap12Perm2`. -/
theorem swap12Perm2_def : swap12Perm2 = Equiv.swap (1 : Fin 3) 2 := by rfl

/-- `swap12Perm2` fixes `0`. -/
@[simp]
theorem swap12Perm2_zero : swap12Perm2 0 = 0 := by decide

/-- `swap12Perm2` sends `1` to `2`. -/
@[simp]
theorem swap12Perm2_one : swap12Perm2 1 = 2 := by decide

/-- `swap12Perm2` sends `2` to `1`. -/
@[simp]
theorem swap12Perm2_two : swap12Perm2 2 = 1 := by decide

/-- The transposition `(0 2)` on `Fin 3`, giving `(2, 1, 0)`. -/
@[nolint defsWithUnderscore]
def swap02Perm2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- Definitional equation for `swap02Perm2`. -/
theorem swap02Perm2_def : swap02Perm2 = Equiv.swap (0 : Fin 3) 2 := by rfl

/-- `swap02Perm2` sends `0` to `2`. -/
@[simp]
theorem swap02Perm2_zero : swap02Perm2 0 = 2 := by decide

/-- `swap02Perm2` fixes `1`. -/
@[simp]
theorem swap02Perm2_one : swap02Perm2 1 = 1 := by decide

/-- `swap02Perm2` sends `2` to `0`. -/
@[simp]
theorem swap02Perm2_two : swap02Perm2 2 = 0 := by decide

/-- The cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` factors as the product of two transpositions
`Equiv.swap 0 2 * Equiv.swap 0 1`. -/
theorem cyclicPerm2_eq_mul_swaps : cyclicPerm2 = Equiv.swap 0 2 * Equiv.swap 0 1 := by
  ext i
  revert i
  decide

/-- The cyclic permutation `cyclicPerm2` has sign `1`. -/
theorem sign_cyclicPerm2 : Equiv.Perm.sign cyclicPerm2 = 1 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [cyclicPerm2_eq_mul_swaps, map_mul, Equiv.Perm.sign_swap h02, Equiv.Perm.sign_swap h01]
  decide

/-- The cyclic permutation `cyclicPerm2` lies in `alternatingGroup (Fin 3)`. -/
theorem cyclicPerm2_mem_alternatingGroup : cyclicPerm2 ∈ alternatingGroup (Fin 3) :=
  Equiv.Perm.mem_alternatingGroup.mpr sign_cyclicPerm2

/-- The transposition `swap01Perm2` has sign `-1`. -/
theorem sign_swap01Perm2 : Equiv.Perm.sign swap01Perm2 = -1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [swap01Perm2_def, Equiv.Perm.sign_swap h01]

/-- The transposition `swap01Perm2` does not lie in `alternatingGroup (Fin 3)`. -/
theorem swap01Perm2_notMem_alternatingGroup : swap01Perm2 ∉ alternatingGroup (Fin 3) := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_swap01Perm2]
  decide

/-- The ordering `(a₁, a₂, a₀)` obtained via `cyclicPerm2` is equivalent to the standard ordering
`(a₀, a₁, a₂)`. -/
theorem refl_equiv_cyclicPerm2 :
    SimplexOrdering.Equiv (V := Fin 3) (p := 2) (Equiv.refl (Fin 3)) cyclicPerm2 := by
  rw [SimplexOrdering.equiv_def]
  have hp : SimplexOrdering.permBetween (V := Fin 3) (p := 2) (Equiv.refl (Fin 3))
      cyclicPerm2 = cyclicPerm2 := by
    ext i
    simp
  rw [hp]
  exact cyclicPerm2_mem_alternatingGroup

/-- The ordering `(a₁, a₀, a₂)` obtained via `swap01Perm2` is not equivalent to the standard
ordering `(a₀, a₁, a₂)`. -/
theorem not_refl_equiv_swap01Perm2 :
    ¬ SimplexOrdering.Equiv (V := Fin 3) (p := 2) (Equiv.refl (Fin 3)) swap01Perm2 := by
  rw [SimplexOrdering.equiv_def]
  have hp : SimplexOrdering.permBetween (V := Fin 3) (p := 2) (Equiv.refl (Fin 3))
      swap01Perm2 = swap01Perm2 := by
    ext i
    simp
  rw [hp]
  exact swap01Perm2_notMem_alternatingGroup

/-- The three even permutations of `Fin 3`: `1`, `finRotate 3`, and `(finRotate 3) ^ 2`. -/
@[nolint defsWithUnderscore]
def evenPermClassFin3 : Finset (Equiv.Perm (Fin 3)) :=
  {1, finRotate 3, (finRotate 3) ^ 2}

/-- Definitional equation for `evenPermClassFin3`. -/
theorem evenPermClassFin3_def :
    evenPermClassFin3 = ({1, finRotate 3, (finRotate 3) ^ 2} : Finset (Equiv.Perm (Fin 3))) :=
  by rfl

/-- The three odd permutations of `Fin 3`: `Equiv.swap 1 2`, `Equiv.swap 0 2`, and
`Equiv.swap 0 1`. -/
@[nolint defsWithUnderscore]
def oddPermClassFin3 : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1}

/-- Definitional equation for `oddPermClassFin3`. -/
theorem oddPermClassFin3_def :
    oddPermClassFin3 =
      ({Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) :=
  by rfl

private lemma perm_fin_three_ext {f g : Equiv.Perm (Fin 3)}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  Equiv.ext fun i ↦ by fin_cases i <;> assumption

/-- Exhaustive classification of all `6` permutations of `Fin 3` into the even triples
`{1, finRotate 3, (finRotate 3) ^ 2}` and odd transpositions `{swap 1 2, swap 0 2, swap 0 1}`. -/
theorem perm_fin_three_eq_or (f : Equiv.Perm (Fin 3)) :
    (f = 1 ∨ f = finRotate 3 ∨ f = (finRotate 3) ^ 2) ∨
      (f = Equiv.swap 1 2 ∨ f = Equiv.swap 0 2 ∨ f = Equiv.swap 0 1) := by
  have h0 : f 0 = 0 ∨ f 0 = 1 ∨ f 0 = 2 := by omega
  have h1 : f 1 = 0 ∨ f 1 = 1 ∨ f 1 = 2 := by omega
  have h2 : f 2 = 0 ∨ f 2 = 1 ∨ f 2 = 2 := by omega
  have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals try (exfalso; omega)
  · left; left
    exact perm_fin_three_ext (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))
  · right; left
    exact perm_fin_three_ext (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))
  · right; right; right
    exact perm_fin_three_ext (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))
  · left; right; left
    exact perm_fin_three_ext (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))
  · left; right; right
    exact perm_fin_three_ext (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))
  · right; right; left
    exact perm_fin_three_ext (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))

/-- The transposition `(1 2)` on `Fin 3` (reordering `(0, 1, 2)` to `(0, 2, 1)`) has sign
`-1` and is therefore odd. -/
theorem swap12_not_even : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  exact Equiv.Perm.sign_swap h12

/-- The transposition `(0 2)` on `Fin 3` (reordering `(0, 1, 2)` to `(2, 1, 0)`) has sign
`-1` and is therefore odd. -/
theorem swap02_not_even : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  exact Equiv.Perm.sign_swap h02

/-- A permutation of `Fin 3` is even (lies in `alternatingGroup (Fin 3)`) if and only if it is
`1`, `finRotate 3`, or `(finRotate 3) ^ 2`. -/
theorem mem_alternatingGroup_fin_three_iff (f : Equiv.Perm (Fin 3)) :
    f ∈ alternatingGroup (Fin 3) ↔ f = 1 ∨ f = finRotate 3 ∨ f = (finRotate 3) ^ 2 := by
  constructor
  · intro hf
    rcases perm_fin_three_eq_or f with h | h
    · exact h
    · exfalso
      rcases h with rfl | rfl | rfl
      · rw [Equiv.Perm.mem_alternatingGroup, swap12_not_even] at hf
        exact (by decide : (-1 : ℤˣ) ≠ 1) hf
      · rw [Equiv.Perm.mem_alternatingGroup, swap02_not_even] at hf
        exact (by decide : (-1 : ℤˣ) ≠ 1) hf
      · exact swap01Perm2_notMem_alternatingGroup hf
  · rintro (rfl | rfl | rfl)
    · exact Subgroup.one_mem _
    · exact cyclicPerm2_mem_alternatingGroup
    · exact twoZeroOnePerm_mem_alternatingGroup

/-- A permutation of `Fin 3` is odd (does not lie in `alternatingGroup (Fin 3)`) if and only if
it is `Equiv.swap 1 2`, `Equiv.swap 0 2`, or `Equiv.swap 0 1`. -/
theorem notMem_alternatingGroup_fin_three_iff (f : Equiv.Perm (Fin 3)) :
    f ∉ alternatingGroup (Fin 3) ↔
      f = Equiv.swap 1 2 ∨ f = Equiv.swap 0 2 ∨ f = Equiv.swap 0 1 := by
  constructor
  · intro hf
    rcases perm_fin_three_eq_or f with h | h
    · exact (hf ((mem_alternatingGroup_fin_three_iff f).mpr h)).elim
    · exact h
  · rintro (rfl | rfl | rfl) h
    · rw [Equiv.Perm.mem_alternatingGroup, swap12_not_even] at h
      exact (by decide : (-1 : ℤˣ) ≠ 1) h
    · rw [Equiv.Perm.mem_alternatingGroup, swap02_not_even] at h
      exact (by decide : (-1 : ℤˣ) ≠ 1) h
    · exact swap01Perm2_notMem_alternatingGroup h

/-- Membership in `evenPermClassFin3` characterizes even permutations of `Fin 3`. -/
theorem mem_evenPermClassFin3_iff (f : Equiv.Perm (Fin 3)) :
    f ∈ evenPermClassFin3 ↔ f ∈ alternatingGroup (Fin 3) := by
  rw [evenPermClassFin3_def, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    mem_alternatingGroup_fin_three_iff]

/-- Membership in `oddPermClassFin3` characterizes odd permutations of `Fin 3`. -/
theorem mem_oddPermClassFin3_iff (f : Equiv.Perm (Fin 3)) :
    f ∈ oddPermClassFin3 ↔ f ∉ alternatingGroup (Fin 3) := by
  rw [oddPermClassFin3_def, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    notMem_alternatingGroup_fin_three_iff]

/-- Every permutation in `evenPermClassFin3` has sign `1`. -/
theorem sign_eq_one_of_mem_evenPermClassFin3 {f : Equiv.Perm (Fin 3)}
    (hf : f ∈ evenPermClassFin3) : Equiv.Perm.sign f = 1 :=
  Equiv.Perm.mem_alternatingGroup.mp ((mem_evenPermClassFin3_iff f).mp hf)

/-- Every permutation in `oddPermClassFin3` has sign `-1`. -/
theorem sign_eq_neg_one_of_mem_oddPermClassFin3 {f : Equiv.Perm (Fin 3)}
    (hf : f ∈ oddPermClassFin3) : Equiv.Perm.sign f = -1 := by
  have hnot : f ∉ alternatingGroup (Fin 3) := (mem_oddPermClassFin3_iff f).mp hf
  rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h
  · exact (hnot (Equiv.Perm.mem_alternatingGroup.mpr h)).elim
  · exact h

/-- Every permutation in `evenPermClassFin3` determines the standard orientation of `Fin 3`. -/
theorem simplexOrientation_mk_eq_of_mem_evenPermClassFin3 {f : Equiv.Perm (Fin 3)}
    (hf : f ∈ evenPermClassFin3) :
    SimplexOrientation.mk (V := Fin 3) (p := 2) f =
      SimplexOrientation.mk (V := Fin 3) (p := 2) (Equiv.refl (Fin 3)) := by
  have hperm : (f : SimplexOrdering (Fin 3) 2) =
      SimplexOrdering.permute (V := Fin 3) (p := 2) (Equiv.refl (Fin 3)) f := by
    ext i
    simp
  rw [hperm]
  exact SimplexOrientation.mk_permute_of_mem_alternatingGroup _
    ((mem_evenPermClassFin3_iff f).mp hf)

/-- Every permutation in `oddPermClassFin3` determines the opposite orientation to the standard
ordering on `Fin 3`. -/
theorem simplexOrientation_mk_eq_opposite_of_mem_oddPermClassFin3 {f : Equiv.Perm (Fin 3)}
    (hf : f ∈ oddPermClassFin3) :
    SimplexOrientation.mk (V := Fin 3) (p := 2) f =
      (SimplexOrientation.mk (V := Fin 3) (p := 2) (Equiv.refl (Fin 3))).opposite (by omega) := by
  rw [SimplexOrientation.opposite_mk, SimplexOrientation.mk_eq_mk_iff,
    SimplexOrdering.equiv_iff_sign_eq_one]
  have hf' : (f : SimplexOrdering (Fin 3) 2) =
      SimplexOrdering.permute (V := Fin 3) (p := 2) (Equiv.refl (Fin 3)) f := by
    ext i
    simp
  rw [hf', ← SimplexOrdering.permBetween_trans _ (Equiv.refl (Fin 3)) _,
    SimplexOrdering.permBetween_symm (Equiv.refl (Fin 3)),
    SimplexOrdering.permBetween_permute, SimplexOrdering.permBetween_permute,
    map_mul, Equiv.Perm.sign_inv,
    Equiv.Perm.sign_swap (by decide : (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩),
    sign_eq_neg_one_of_mem_oddPermClassFin3 hf, Int.units_mul_self]

/-- The even permutation class of `Fin 3` has cardinality `3`. -/
theorem evenPermClassFin3_card : evenPermClassFin3.card = 3 := by
  rw [evenPermClassFin3_def]
  have h12 : (1 : Equiv.Perm (Fin 3)) ∉ ({finRotate 3, (finRotate 3) ^ 2} :
      Finset (Equiv.Perm (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ (by decide : (1 : Equiv.Perm (Fin 3)) 0 ≠ finRotate 3 0) (congrArg (· 0) h),
      fun h ↦ (by decide : (1 : Equiv.Perm (Fin 3)) 0 ≠ ((finRotate 3) ^ 2) 0) (congrArg (· 0) h)⟩
  have h23 : (finRotate 3 : Equiv.Perm (Fin 3)) ∉ ({(finRotate 3) ^ 2} :
      Finset (Equiv.Perm (Fin 3))) := by
    simp only [Finset.mem_singleton]
    intro h
    exact (by decide : (finRotate 3 : Equiv.Perm (Fin 3)) 0 ≠ ((finRotate 3) ^ 2) 0)
      (congrArg (· 0) h)
  rw [Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23, Finset.card_singleton]

/-- The odd permutation class of `Fin 3` has cardinality `3`. -/
theorem oddPermClassFin3_card : oddPermClassFin3.card = 3 := by
  rw [oddPermClassFin3_def]
  have h12 : Equiv.swap (1 : Fin 3) 2 ∉ ({Equiv.swap 0 2, Equiv.swap 0 1} :
      Finset (Equiv.Perm (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ (by decide : Equiv.swap (1 : Fin 3) 2 0 ≠ Equiv.swap (0 : Fin 3) 2 0)
        (congrArg (· 0) h),
      fun h ↦ (by decide : Equiv.swap (1 : Fin 3) 2 0 ≠ Equiv.swap (0 : Fin 3) 1 0)
        (congrArg (· 0) h)⟩
  have h23 : Equiv.swap (0 : Fin 3) 2 ∉ ({Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by
    simp only [Finset.mem_singleton]
    intro h
    exact (by decide : Equiv.swap (0 : Fin 3) 2 0 ≠ Equiv.swap (0 : Fin 3) 1 0)
      (congrArg (· 0) h)
  rw [Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23, Finset.card_singleton]

/-- The even and odd permutation classes of `Fin 3` are disjoint. -/
theorem disjoint_evenPermClassFin3_oddPermClassFin3 :
    Disjoint evenPermClassFin3 oddPermClassFin3 :=
  Finset.disjoint_left.mpr fun f hfE hfO ↦
    (mem_oddPermClassFin3_iff f).mp hfO ((mem_evenPermClassFin3_iff f).mp hfE)

/-- Every permutation of `Fin 3` lies in `evenPermClassFin3` or `oddPermClassFin3`. -/
theorem evenPermClassFin3_union_oddPermClassFin3 :
    evenPermClassFin3 ∪ oddPermClassFin3 = Finset.univ := by
  ext f
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, evenPermClassFin3_def,
    oddPermClassFin3_def, Finset.mem_insert, Finset.mem_singleton]
  exact perm_fin_three_eq_or f

/-- A `2`-simplex on `Fin 3` has exactly `2` orientations. -/
theorem twoSimplex_natCard_simplexOrientation :
    Nat.card (SimplexOrientation (Fin 3) 2) = 2 :=
  natCard_simplexOrientation_fin_three

end TwoSimplexPermutations

/-! ### 4. Oriented `1`-, `2`-, and `3`-simplex examples -/

section ConcreteSimplices

private lemma natCard_orientedSimplex_eq_two_of_unique_face {ι : Type*}
    {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    (σ₀ : K.OrientedSimplex p) (huniq : ∀ c : K.RealizationCell p, c = σ₀.face) :
    Nat.card (K.OrientedSimplex p) = 2 := by
  classical
  have hor : ∀ σ : K.OrientedSimplex p, σ = σ₀ ∨ σ = σ₀.opposite hp := by
    intro σ
    have hc : σ.face = σ₀.face := huniq σ.face
    obtain ⟨c, ω⟩ := σ
    obtain ⟨c₀, ω₀⟩ := σ₀
    dsimp only at hc
    subst hc
    rcases SimplexOrientation.eq_or_eq_opposite hp ω ω₀ with h | h
    · exact Or.inl (congrArg (OrientedSimplex.mk c) h)
    · exact Or.inr (congrArg (OrientedSimplex.mk c) h)
  have hne : σ₀ ≠ σ₀.opposite hp := (OrientedSimplex.opposite_ne_self hp σ₀).symm
  let e : K.OrientedSimplex p ≃ Bool :=
    { toFun := fun σ ↦ if σ = σ₀ then true else false
      invFun := fun b ↦ if b then σ₀ else σ₀.opposite hp
      left_inv := fun σ ↦ by
        rcases hor σ with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma ofTuple_eq_ofTuple_of_perm {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p : ℕ} {g₁ g₂ : Fin (p + 1) → ι}
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hK₁ : Finset.univ.image g₁ ∈ K) (hK₂ : Finset.univ.image g₂ ∈ K)
    (f : Equiv.Perm (Fin (p + 1))) (hf : f ∈ alternatingGroup (Fin (p + 1)))
    (hcomp : g₁ ∘ f = g₂) :
    OrientedSimplex.ofTuple K g₁ hg₁ hK₁ = OrientedSimplex.ofTuple K g₂ hg₂ hK₂ :=
  (OrientedSimplex.ofTuple_eq_ofTuple_iff K hg₁ hg₂ hK₁ hK₂).mpr ⟨f, hf, hcomp⟩

private lemma ofTuple_eq_opposite_of_perm {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p : ℕ} (hp : 1 ≤ p) {g₁ g₂ : Fin (p + 1) → ι}
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hK₁ : Finset.univ.image g₁ ∈ K) (hK₂ : Finset.univ.image g₂ ∈ K)
    (f : Equiv.Perm (Fin (p + 1))) (hf : f ∉ alternatingGroup (Fin (p + 1)))
    (hcomp : g₁ ∘ f = g₂) :
    OrientedSimplex.ofTuple K g₂ hg₂ hK₂ = (OrientedSimplex.ofTuple K g₁ hg₁ hK₁).opposite hp := by
  have hg₂' : Finset.univ.image (g₁ ∘ f) ∈ K := by simpa [hcomp] using hK₂
  have heq : OrientedSimplex.ofTuple K g₂ hg₂ hK₂ =
      OrientedSimplex.ofTuple K (g₁ ∘ f) (hg₁.comp f.injective) hg₂' :=
    (OrientedSimplex.ofTuple_eq_ofTuple_iff K hg₂ (hg₁.comp f.injective) hK₂ hg₂').mpr
      ⟨1, Subgroup.one_mem _, hcomp.symm⟩
  exact heq.trans (OrientedSimplex.ofTuple_comp_eq_opposite K hp g₁ hg₁ hK₁ f hf)

/-! #### 4.1 Oriented `1`-simplex on `oneSimplexComplex` -/

/-- The positively oriented `1`-simplex `[0, 1]` on `oneSimplexComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedEdge01 : oneSimplexComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple oneSimplexComplex ![0, 1] (by decide)
    (by rw [mem_oneSimplexComplex_iff]; decide)

/-- Definitional equation for `orientedEdge01`. -/
theorem orientedEdge01_def :
    orientedEdge01 =
      OrientedSimplex.ofTuple oneSimplexComplex ![0, 1] (by decide)
        (by rw [mem_oneSimplexComplex_iff]; decide) := by rfl

/-- The underlying vertex set of `orientedEdge01` is `{0, 1}`. -/
@[simp]
theorem orientedEdge01_face : orientedEdge01.face.1.1 = {0, 1} := by
  rw [orientedEdge01_def, OrientedSimplex.ofTuple_face]
  decide

/-- The oppositely oriented `1`-simplex `[1, 0]` on `oneSimplexComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedEdge10 : oneSimplexComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple oneSimplexComplex ![1, 0] (by decide)
    (by rw [mem_oneSimplexComplex_iff]; decide)

/-- Definitional equation for `orientedEdge10`. -/
theorem orientedEdge10_def :
    orientedEdge10 =
      OrientedSimplex.ofTuple oneSimplexComplex ![1, 0] (by decide)
        (by rw [mem_oneSimplexComplex_iff]; decide) := by rfl

/-- The underlying vertex set of `orientedEdge10` is `{0, 1}`. -/
@[simp]
theorem orientedEdge10_face : orientedEdge10.face.1.1 = {0, 1} := by
  rw [orientedEdge10_def, OrientedSimplex.ofTuple_face]
  decide

/-- The orientation `[1, 0]` is opposite to `[0, 1]` on `oneSimplexComplex`. -/
theorem orientedEdge10_eq_opposite :
    orientedEdge10 = orientedEdge01.opposite (by omega) := by
  rw [orientedEdge10_def, orientedEdge01_def]
  refine ofTuple_eq_opposite_of_perm oneSimplexComplex (by omega) _ _ _ _
    (Equiv.swap (0 : Fin 2) 1) ?_ ?_
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)]
    decide
  · funext i
    revert i
    decide

/-- `orientedEdge01` and `orientedEdge10` are oppositely oriented `1`-simplices of
`oneSimplexComplex`. -/
theorem orientedEdge01_isOpposite_orientedEdge10 :
    orientedEdge01.IsOpposite orientedEdge10 :=
  (OrientedSimplex.isOpposite_iff_eq_opposite (by omega) orientedEdge01 orientedEdge10).mpr
    orientedEdge10_eq_opposite

/-- `oneSimplexComplex` has exactly `2` oriented `1`-simplices. -/
theorem natCard_oneSimplexComplex_orientedSimplex_one :
    Nat.card (oneSimplexComplex.OrientedSimplex 1) = 2 :=
  natCard_orientedSimplex_eq_two_of_unique_face (by omega) orientedEdge01 fun c ↦
    RealizationCell.ext ((mem_oneSimplexComplex_card_two_iff.mp ⟨c.1.2, c.2⟩).trans
      orientedEdge01_face.symm)

/-! #### 4.2 Oriented `2`-simplex on `filledTriangleComplex` -/

/-- The oriented `2`-simplex `[0, 1, 2]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedTriangle012 : filledTriangleComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple filledTriangleComplex ![0, 1, 2] (by decide)
    (by rw [mem_filledTriangleComplex_iff]; decide)

/-- Definitional equation for `orientedTriangle012`. -/
theorem orientedTriangle012_def :
    orientedTriangle012 =
      OrientedSimplex.ofTuple filledTriangleComplex ![0, 1, 2] (by decide)
        (by rw [mem_filledTriangleComplex_iff]; decide) := by rfl

/-- The underlying vertex set of `orientedTriangle012` is `{0, 1, 2}`. -/
@[simp]
theorem orientedTriangle012_face : orientedTriangle012.face.1.1 = {0, 1, 2} := by
  rw [orientedTriangle012_def, OrientedSimplex.ofTuple_face]
  decide

/-- The oriented `2`-simplex `[1, 2, 0]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedTriangle120 : filledTriangleComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple filledTriangleComplex ![1, 2, 0] (by decide)
    (by rw [mem_filledTriangleComplex_iff]; decide)

/-- Definitional equation for `orientedTriangle120`. -/
theorem orientedTriangle120_def :
    orientedTriangle120 =
      OrientedSimplex.ofTuple filledTriangleComplex ![1, 2, 0] (by decide)
        (by rw [mem_filledTriangleComplex_iff]; decide) := by rfl

/-- The oriented `2`-simplex `[2, 0, 1]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedTriangle201 : filledTriangleComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple filledTriangleComplex ![2, 0, 1] (by decide)
    (by rw [mem_filledTriangleComplex_iff]; decide)

/-- Definitional equation for `orientedTriangle201`. -/
theorem orientedTriangle201_def :
    orientedTriangle201 =
      OrientedSimplex.ofTuple filledTriangleComplex ![2, 0, 1] (by decide)
        (by rw [mem_filledTriangleComplex_iff]; decide) := by rfl

/-- The oriented `2`-simplex `[0, 2, 1]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedTriangle021 : filledTriangleComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple filledTriangleComplex ![0, 2, 1] (by decide)
    (by rw [mem_filledTriangleComplex_iff]; decide)

/-- Definitional equation for `orientedTriangle021`. -/
theorem orientedTriangle021_def :
    orientedTriangle021 =
      OrientedSimplex.ofTuple filledTriangleComplex ![0, 2, 1] (by decide)
        (by rw [mem_filledTriangleComplex_iff]; decide) := by rfl

/-- The oriented `2`-simplex `[2, 1, 0]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedTriangle210 : filledTriangleComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple filledTriangleComplex ![2, 1, 0] (by decide)
    (by rw [mem_filledTriangleComplex_iff]; decide)

/-- Definitional equation for `orientedTriangle210`. -/
theorem orientedTriangle210_def :
    orientedTriangle210 =
      OrientedSimplex.ofTuple filledTriangleComplex ![2, 1, 0] (by decide)
        (by rw [mem_filledTriangleComplex_iff]; decide) := by rfl

/-- The oriented `2`-simplex `[1, 0, 2]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedTriangle102 : filledTriangleComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple filledTriangleComplex ![1, 0, 2] (by decide)
    (by rw [mem_filledTriangleComplex_iff]; decide)

/-- Definitional equation for `orientedTriangle102`. -/
theorem orientedTriangle102_def :
    orientedTriangle102 =
      OrientedSimplex.ofTuple filledTriangleComplex ![1, 0, 2] (by decide)
        (by rw [mem_filledTriangleComplex_iff]; decide) := by rfl

/-- `[1, 2, 0]` defines the same oriented `2`-simplex as `[0, 1, 2]`. -/
theorem orientedTriangle120_eq : orientedTriangle120 = orientedTriangle012 := by
  rw [orientedTriangle120_def, orientedTriangle012_def]
  symm
  refine ofTuple_eq_ofTuple_of_perm filledTriangleComplex _ _ _ _
    cyclicPerm2 cyclicPerm2_mem_alternatingGroup ?_
  funext i
  revert i
  decide

/-- The underlying vertex set of `orientedTriangle120` is `{0, 1, 2}`. -/
@[simp]
theorem orientedTriangle120_face : orientedTriangle120.face.1.1 = {0, 1, 2} := by
  rw [orientedTriangle120_eq, orientedTriangle012_face]

/-- `[2, 0, 1]` defines the same oriented `2`-simplex as `[0, 1, 2]`. -/
theorem orientedTriangle201_eq : orientedTriangle201 = orientedTriangle012 := by
  rw [orientedTriangle201_def, orientedTriangle012_def]
  symm
  refine ofTuple_eq_ofTuple_of_perm filledTriangleComplex _ _ _ _
    twoZeroOnePerm twoZeroOnePerm_mem_alternatingGroup ?_
  funext i
  revert i
  decide

/-- The underlying vertex set of `orientedTriangle201` is `{0, 1, 2}`. -/
@[simp]
theorem orientedTriangle201_face : orientedTriangle201.face.1.1 = {0, 1, 2} := by
  rw [orientedTriangle201_eq, orientedTriangle012_face]

/-- `[0, 2, 1]` defines the opposite orientation to `[0, 1, 2]`. -/
theorem orientedTriangle021_eq_opposite :
    orientedTriangle021 = orientedTriangle012.opposite (by omega) := by
  rw [orientedTriangle021_def, orientedTriangle012_def]
  refine ofTuple_eq_opposite_of_perm filledTriangleComplex (by omega) _ _ _ _
    (Equiv.swap (1 : Fin 3) 2) ?_ ?_
  · rw [Equiv.Perm.mem_alternatingGroup, swap12_not_even]
    decide
  · funext i
    revert i
    decide

/-- The underlying vertex set of `orientedTriangle021` is `{0, 1, 2}`. -/
@[simp]
theorem orientedTriangle021_face : orientedTriangle021.face.1.1 = {0, 1, 2} := by
  rw [orientedTriangle021_eq_opposite, OrientedSimplex.opposite_face, orientedTriangle012_face]

/-- `[2, 1, 0]` defines the opposite orientation to `[0, 1, 2]`. -/
theorem orientedTriangle210_eq_opposite :
    orientedTriangle210 = orientedTriangle012.opposite (by omega) := by
  rw [orientedTriangle210_def, orientedTriangle012_def]
  refine ofTuple_eq_opposite_of_perm filledTriangleComplex (by omega) _ _ _ _
    (Equiv.swap (0 : Fin 3) 2) ?_ ?_
  · rw [Equiv.Perm.mem_alternatingGroup, swap02_not_even]
    decide
  · funext i
    revert i
    decide

/-- The underlying vertex set of `orientedTriangle210` is `{0, 1, 2}`. -/
@[simp]
theorem orientedTriangle210_face : orientedTriangle210.face.1.1 = {0, 1, 2} := by
  rw [orientedTriangle210_eq_opposite, OrientedSimplex.opposite_face, orientedTriangle012_face]

/-- `[1, 0, 2]` defines the opposite orientation to `[0, 1, 2]`. -/
theorem orientedTriangle102_eq_opposite :
    orientedTriangle102 = orientedTriangle012.opposite (by omega) := by
  rw [orientedTriangle102_def, orientedTriangle012_def]
  refine ofTuple_eq_opposite_of_perm filledTriangleComplex (by omega) _ _ _ _
    swap01Perm2 swap01Perm2_notMem_alternatingGroup ?_
  funext i
  revert i
  decide

/-- The underlying vertex set of `orientedTriangle102` is `{0, 1, 2}`. -/
@[simp]
theorem orientedTriangle102_face : orientedTriangle102.face.1.1 = {0, 1, 2} := by
  rw [orientedTriangle102_eq_opposite, OrientedSimplex.opposite_face, orientedTriangle012_face]

/-- `filledTriangleComplex` has exactly `2` oriented `2`-simplices. -/
theorem natCard_filledTriangleComplex_orientedSimplex_two :
    Nat.card (filledTriangleComplex.OrientedSimplex 2) = 2 :=
  natCard_orientedSimplex_eq_two_of_unique_face (by omega) orientedTriangle012 fun c ↦
    RealizationCell.ext ((mem_filledTriangleComplex_card_three_iff.mp ⟨c.1.2, c.2⟩).trans
      orientedTriangle012_face.symm)

/-! #### 4.3 Oriented `3`-simplex on `tetrahedronComplex` -/

/-- The oriented `3`-simplex `[0, 1, 2, 3]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedTet0123 : tetrahedronComplex.OrientedSimplex 3 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![0, 1, 2, 3] (by decide)
    (by rw [mem_tetrahedronComplex_iff]; decide)

/-- Definitional equation for `orientedTet0123`. -/
theorem orientedTet0123_def :
    orientedTet0123 =
      OrientedSimplex.ofTuple tetrahedronComplex ![0, 1, 2, 3] (by decide)
        (by rw [mem_tetrahedronComplex_iff]; decide) := by rfl

/-- The underlying vertex set of `orientedTet0123` is `{0, 1, 2, 3}`. -/
@[simp]
theorem orientedTet0123_face : orientedTet0123.face.1.1 = {0, 1, 2, 3} := by
  rw [orientedTet0123_def, OrientedSimplex.ofTuple_face]
  decide

/-- The oriented `3`-simplex `[1, 2, 0, 3]` on `tetrahedronComplex`, obtained by applying the
even `3`-cycle `0 ↦ 1 ↦ 2 ↦ 0` while fixing `3`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedTet1203 : tetrahedronComplex.OrientedSimplex 3 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![1, 2, 0, 3] (by decide)
    (by rw [mem_tetrahedronComplex_iff]; decide)

/-- Definitional equation for `orientedTet1203`. -/
theorem orientedTet1203_def :
    orientedTet1203 =
      OrientedSimplex.ofTuple tetrahedronComplex ![1, 2, 0, 3] (by decide)
        (by rw [mem_tetrahedronComplex_iff]; decide) := by rfl

/-- The oriented `3`-simplex `[1, 0, 2, 3]` on `tetrahedronComplex`, obtained by swapping `0` and
`1`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedTet1023 : tetrahedronComplex.OrientedSimplex 3 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![1, 0, 2, 3] (by decide)
    (by rw [mem_tetrahedronComplex_iff]; decide)

/-- Definitional equation for `orientedTet1023`. -/
theorem orientedTet1023_def :
    orientedTet1023 =
      OrientedSimplex.ofTuple tetrahedronComplex ![1, 0, 2, 3] (by decide)
        (by rw [mem_tetrahedronComplex_iff]; decide) := by rfl

/-- Applying the even `3`-cycle `(0 1 2)` preserves the orientation of `[0, 1, 2, 3]` on
`tetrahedronComplex`. -/
theorem orientedTet1203_eq : orientedTet1203 = orientedTet0123 := by
  rw [orientedTet1203_def, orientedTet0123_def]
  symm
  refine ofTuple_eq_ofTuple_of_perm tetrahedronComplex _ _ _ _
    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1) ?_ ?_
  · rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
    decide
  · funext i
    revert i
    decide

/-- The underlying vertex set of `orientedTet1203` is `{0, 1, 2, 3}`. -/
@[simp]
theorem orientedTet1203_face : orientedTet1203.face.1.1 = {0, 1, 2, 3} := by
  rw [orientedTet1203_eq, orientedTet0123_face]

/-- Swapping vertices `0` and `1` produces the opposite orientation on `tetrahedronComplex`. -/
theorem orientedTet1023_eq_opposite :
    orientedTet1023 = orientedTet0123.opposite (by omega) := by
  rw [orientedTet1023_def, orientedTet0123_def]
  refine ofTuple_eq_opposite_of_perm tetrahedronComplex (by omega) _ _ _ _
    (Equiv.swap (0 : Fin 4) 1) ?_ ?_
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)]
    decide
  · funext i
    revert i
    decide

/-- The underlying vertex set of `orientedTet1023` is `{0, 1, 2, 3}`. -/
@[simp]
theorem orientedTet1023_face : orientedTet1023.face.1.1 = {0, 1, 2, 3} := by
  rw [orientedTet1023_eq_opposite, OrientedSimplex.opposite_face, orientedTet0123_face]

/-- `tetrahedronComplex` has exactly `2` oriented `3`-simplices. -/
theorem natCard_tetrahedronComplex_orientedSimplex_three :
    Nat.card (tetrahedronComplex.OrientedSimplex 3) = 2 :=
  natCard_orientedSimplex_eq_two_of_unique_face (by omega) orientedTet0123 fun c ↦
    RealizationCell.ext ((mem_tetrahedronComplex_card_four_iff.mp ⟨c.1.2, c.2⟩).trans
      orientedTet0123_face.symm)

end ConcreteSimplices

end Papers.arxiv_2511_03326
