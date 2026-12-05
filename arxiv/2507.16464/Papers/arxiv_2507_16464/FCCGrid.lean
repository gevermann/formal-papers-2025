module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Vizvari, Gergely Kovacs, Benedek Nagy,
   Necet Deniz Turgay, "Hilbert basis in the face-centered cubic grid -- mathematical proofs",
   arXiv:2507.16464 (v1), https://arxiv.org/abs/2507.16464v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularLattice
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Face-Centered Cubic Grid, Step-Space Cone, and Octahedral Cube Symmetry

In Lean with standard axioms, formalizes Section 2 and the setup of Section 5 of Béla Vizvári,
Gergely Kovács, Benedek Nagy, and Neşet Deniz Turgay, *Hilbert basis in the face-centered cubic
grid* (`arXiv:2507.16464v1`): the face-centered cubic (FCC) grid in `ℤ³`, its partition into four
`(2ℤ)³`-coset cubic subgrids, the `3 × 18` step matrix `A` consisting of six unit cube steps and
twelve diagonal face-center steps, the FCC step-space cone and minimal Hilbert basis, and the
48-element octahedral symmetry group `CubeSymm` acting equivariantly on the grid and step space.

## Main declarations

* `Papers.arxiv_2507_16464.fccGrid`, `Papers.arxiv_2507_16464.fccSubgrid`,
  `Papers.arxiv_2507_16464.pairwise_disjoint_fccSubgrid`,
  `Papers.arxiv_2507_16464.iUnion_fccSubgrid_eq_fccGrid`
* `Papers.arxiv_2507_16464.fccUnitStep`, `Papers.arxiv_2507_16464.fccDiagStep`,
  `Papers.arxiv_2507_16464.fccStepVec`, `Papers.arxiv_2507_16464.fccMatrix`,
  `Papers.arxiv_2507_16464.add_fccUnitStep_mem_fccSubgrid_iff`,
  `Papers.arxiv_2507_16464.add_fccDiagStep_mem_other_fccSubgrid`
* `Papers.arxiv_2507_16464.fccCone`, `Papers.arxiv_2507_16464.fccStepSpace`,
  `Papers.arxiv_2507_16464.fccMinimalHilbertBasis`,
  `Papers.arxiv_2507_16464.mem_fccMinimalHilbertBasis_iff`,
  `Papers.arxiv_2507_16464.mem_fccMinimalHilbertBasis_iff_minimal`,
  `Papers.arxiv_2507_16464.unitStepSum`, `Papers.arxiv_2507_16464.diagStepSum`
* `Papers.arxiv_2507_16464.CubeSymm`, `Papers.arxiv_2507_16464.CubeSymm.actGrid`,
  `Papers.arxiv_2507_16464.CubeSymm.stepPerm`, `Papers.arxiv_2507_16464.CubeSymm.unitPerm`,
  `Papers.arxiv_2507_16464.CubeSymm.diagPerm`, `Papers.arxiv_2507_16464.CubeSymm.actStepSpace`,
  `Papers.arxiv_2507_16464.fccMatrix_mulVec_actStepSpace`,
  `Papers.arxiv_2507_16464.actStepSpace_mem_fccStepSpace_iff`,
  `Papers.arxiv_2507_16464.actStepSpace_mem_fccMinimalHilbertBasis_iff`,
  `Papers.arxiv_2507_16464.CubeSymm.exists_unitPerm_zero`,
  `Papers.arxiv_2507_16464.CubeSymm.exists_diagPerm_zero`,
  `Papers.arxiv_2507_16464.CubeSymm.exists_actGrid_coord_sign`

## Source correspondence

* Section 2 (lines 90–129, Equation `e001`, Figure ): `fccGrid`, `fccSubgrid`,
  `fccUnitStep`, `fccDiagStep`, `fccStepVec`, `fccMatrix`, subgrid invariance and transition
  properties.
* Section 5 intro (lines 340–347): `fccCone`, `fccStepSpace`, `fccMinimalHilbertBasis`,
  `unitStepSum`, `diagStepSum`, and octahedral symmetry `CubeSymm`.

## Formalization Notes

None in Section 2 or the Section 5 step-space setup.
-/

@[expose] public section

namespace Papers.arxiv_2507_16464

open scoped Matrix

/-! ### Section 2: Face-Centered Cubic Grid, Subgrids, and Step Matrix -/

/-- The face-centered cubic (FCC) grid in `ℤ³`, consisting of integer points with even coordinate
sum. -/
def fccGrid : Set (Fin 3 → ℤ) :=
  {x | Even (x 0 + x 1 + x 2)}

lemma fccGrid_def : fccGrid = {x : Fin 3 → ℤ | Even (x 0 + x 1 + x 2)} := rfl

/-- Membership in `fccGrid` unfolds to evenness of the sum of the three coordinates. -/
@[simp, grind =]
lemma mem_fccGrid_iff {x : Fin 3 → ℤ} : x ∈ fccGrid ↔ Even (x 0 + x 1 + x 2) := Iff.rfl

/-- The origin belongs to the FCC grid. -/
theorem zero_mem_fccGrid : (0 : Fin 3 → ℤ) ∈ fccGrid := by simp

/-- The FCC grid is closed under vector addition. -/
theorem add_mem_fccGrid {x y : Fin 3 → ℤ} (hx : x ∈ fccGrid) (hy : y ∈ fccGrid) :
    x + y ∈ fccGrid := by
  rcases hx with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩
  exact ⟨a + b, by simp only [Pi.add_apply]; omega⟩

/-- The FCC grid is closed under negation. -/
theorem neg_mem_fccGrid {x : Fin 3 → ℤ} (hx : x ∈ fccGrid) : -x ∈ fccGrid := by
  rcases hx with ⟨a, ha⟩
  exact ⟨-a, by simp only [Pi.neg_apply]; omega⟩

/-- The FCC grid is closed under subtraction. -/
theorem sub_mem_fccGrid {x y : Fin 3 → ℤ} (hx : x ∈ fccGrid) (hy : y ∈ fccGrid) :
    x - y ∈ fccGrid :=
  sub_eq_add_neg x y ▸ add_mem_fccGrid hx (neg_mem_fccGrid hy)

/-- A point `x ∈ ℤ³` belongs to `fccGrid` if and only if it has an even number of odd
coordinates. -/
theorem mem_fccGrid_iff_even_card_odd {x : Fin 3 → ℤ} :
    x ∈ fccGrid ↔ Even (Finset.univ.filter (fun c : Fin 3 ↦ Odd (x c))).card := by
  classical
  rw [mem_fccGrid_iff, Int.even_iff, Nat.even_iff, Finset.card_filter, Fin.sum_univ_three]
  simp only [Int.odd_iff]
  split_ifs with h0 h1 h2 <;> simp <;> omega

/-- The four `(2ℤ)³`-coset cubic subgrids partitioning the FCC grid: `k = 0` has all even
coordinates, while `k = 1, 2, 3` have one even coordinate (`0, 1, 2`, respectively) and two odd
coordinates. -/
def fccSubgrid : Fin 4 → Set (Fin 3 → ℤ)
  | ⟨0, _⟩ => {x | Even (x 0) ∧ Even (x 1) ∧ Even (x 2)}
  | ⟨1, _⟩ => {x | Even (x 0) ∧ Odd (x 1) ∧ Odd (x 2)}
  | ⟨2, _⟩ => {x | Odd (x 0) ∧ Even (x 1) ∧ Odd (x 2)}
  | ⟨3, _⟩ => {x | Odd (x 0) ∧ Odd (x 1) ∧ Even (x 2)}

@[simp]
lemma mem_fccSubgrid_zero_iff {x : Fin 3 → ℤ} :
    x ∈ fccSubgrid 0 ↔ Even (x 0) ∧ Even (x 1) ∧ Even (x 2) := Iff.rfl

@[simp]
lemma mem_fccSubgrid_one_iff {x : Fin 3 → ℤ} :
    x ∈ fccSubgrid 1 ↔ Even (x 0) ∧ Odd (x 1) ∧ Odd (x 2) := Iff.rfl

@[simp]
lemma mem_fccSubgrid_two_iff {x : Fin 3 → ℤ} :
    x ∈ fccSubgrid 2 ↔ Odd (x 0) ∧ Even (x 1) ∧ Odd (x 2) := Iff.rfl

@[simp]
lemma mem_fccSubgrid_three_iff {x : Fin 3 → ℤ} :
    x ∈ fccSubgrid 3 ↔ Odd (x 0) ∧ Odd (x 1) ∧ Even (x 2) := Iff.rfl

/-- The four cubic subgrids `fccSubgrid 0 .. fccSubgrid 3` are pairwise disjoint. -/
theorem pairwise_disjoint_fccSubgrid : Pairwise (Function.onFun Disjoint fccSubgrid) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hij rfl
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mem_fccSubgrid_zero_iff,
        mem_fccSubgrid_one_iff, mem_fccSubgrid_two_iff, mem_fccSubgrid_three_iff, Even, Odd]
        at hxi hxj
       rcases hxi with ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩⟩
       rcases hxj with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩⟩
       omega)

/-- The union of the four cubic subgrids equals the FCC grid. -/
theorem iUnion_fccSubgrid_eq_fccGrid : (⋃ k : Fin 4, fccSubgrid k) = fccGrid := by
  ext x
  simp only [Set.mem_iUnion, mem_fccGrid_iff]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · rcases hk with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩; exact ⟨a + b + c, by omega⟩
    · rcases hk with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩; exact ⟨a + b + c + 1, by omega⟩
    · rcases hk with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩; exact ⟨a + b + c + 1, by omega⟩
    · rcases hk with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩; exact ⟨a + b + c + 1, by omega⟩
  · rintro ⟨s, hs⟩
    rcases Int.even_or_odd (x 0) with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Int.even_or_odd (x 1) with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      rcases Int.even_or_odd (x 2) with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨0, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    · omega
    · omega
    · exact ⟨1, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    · omega
    · exact ⟨2, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    · exact ⟨3, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    · omega

/-- The six unit cube step vectors `a_1, ..., a_6` (0-indexed `0 .. 5`) along the edges of the
cubic subgrids. -/
def fccUnitStep : Fin 6 → (Fin 3 → ℤ)
  | ⟨0, _⟩ => ![2, 0, 0]
  | ⟨1, _⟩ => ![0, 2, 0]
  | ⟨2, _⟩ => ![0, 0, 2]
  | ⟨3, _⟩ => ![-2, 0, 0]
  | ⟨4, _⟩ => ![0, -2, 0]
  | ⟨5, _⟩ => ![0, 0, -2]

/-- The twelve diagonal step vectors `d_1, ..., d_{12}` (0-indexed `0 .. 11`) connecting cube
corners and face centers across distinct cubic subgrids. -/
def fccDiagStep : Fin 12 → (Fin 3 → ℤ)
  | ⟨0, _⟩ => ![1, 1, 0]
  | ⟨1, _⟩ => ![1, -1, 0]
  | ⟨2, _⟩ => ![-1, 1, 0]
  | ⟨3, _⟩ => ![-1, -1, 0]
  | ⟨4, _⟩ => ![1, 0, 1]
  | ⟨5, _⟩ => ![1, 0, -1]
  | ⟨6, _⟩ => ![-1, 0, 1]
  | ⟨7, _⟩ => ![-1, 0, -1]
  | ⟨8, _⟩ => ![0, 1, 1]
  | ⟨9, _⟩ => ![0, 1, -1]
  | ⟨10, _⟩ => ![0, -1, 1]
  | ⟨11, _⟩ => ![0, -1, -1]

/-- The combined family of 18 FCC step vectors: indices `0 .. 5` are the unit cube steps
`fccUnitStep` and indices `6 .. 17` are the diagonal steps `fccDiagStep`. -/
def fccStepVec (j : Fin 18) : Fin 3 → ℤ :=
  if h : j.1 < 6 then fccUnitStep ⟨j.1, h⟩ else fccDiagStep ⟨j.1 - 6, by omega⟩

lemma fccStepVec_def (j : Fin 18) :
    fccStepVec j =
      if h : j.1 < 6 then fccUnitStep ⟨j.1, h⟩ else fccDiagStep ⟨j.1 - 6, by omega⟩ := rfl

@[simp]
lemma fccStepVec_castAdd (i : Fin 6) : fccStepVec (Fin.castAdd 12 i) = fccUnitStep i := by
  simp [fccStepVec, i.isLt]

@[simp]
lemma fccStepVec_natAdd (j : Fin 12) : fccStepVec (Fin.natAdd 6 j) = fccDiagStep j := by
  simp [fccStepVec]

/-- Every FCC step vector belongs to the FCC grid. -/
theorem fccStepVec_mem_fccGrid (j : Fin 18) : fccStepVec j ∈ fccGrid := by
  rw [mem_fccGrid_iff]; fin_cases j <;> decide

/-- The `3 × 18` step matrix `A` of the FCC grid whose columns are `fccStepVec 0 .. fccStepVec 17`.
-/
def fccMatrix : Matrix (Fin 3) (Fin 18) ℤ :=
  Matrix.of fun c j ↦ fccStepVec j c

lemma fccMatrix_def : fccMatrix = Matrix.of fun c j ↦ fccStepVec j c := rfl

@[simp, grind =]
lemma fccMatrix_apply (c : Fin 3) (j : Fin 18) : fccMatrix c j = fccStepVec j c := rfl

/-- Multiplying `fccMatrix` by a step-multiplicity vector `w` gives the integer linear combination
of the 18 FCC step vectors. -/
theorem fccMatrix_mulVec_eq_sum_smul (w : Fin 18 → ℤ) :
    fccMatrix *ᵥ w = ∑ j : Fin 18, w j • fccStepVec j := by
  ext c
  simp only [Matrix.mulVec, dotProduct, fccMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- Explicit expansion of the first row (`x`-coordinate) of `fccMatrix *ᵥ w`. -/
lemma fccMatrix_mulVec_zero (w : Fin 18 → ℤ) :
    (fccMatrix *ᵥ w) 0 =
      2 * w 0 - 2 * w 3 + w 6 + w 7 - w 8 - w 9 + w 10 + w 11 - w 12 - w 13 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, fccMatrix_apply]
  dsimp [fccStepVec, fccUnitStep, fccDiagStep]; ring

/-- Explicit expansion of the second row (`y`-coordinate) of `fccMatrix *ᵥ w`. -/
lemma fccMatrix_mulVec_one (w : Fin 18 → ℤ) :
    (fccMatrix *ᵥ w) 1 =
      2 * w 1 - 2 * w 4 + w 6 - w 7 + w 8 - w 9 + w 14 + w 15 - w 16 - w 17 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, fccMatrix_apply]
  dsimp [fccStepVec, fccUnitStep, fccDiagStep]; ring

/-- Explicit expansion of the third row (`z`-coordinate) of `fccMatrix *ᵥ w`. -/
lemma fccMatrix_mulVec_two (w : Fin 18 → ℤ) :
    (fccMatrix *ᵥ w) 2 =
      2 * w 2 - 2 * w 5 + w 10 - w 11 + w 12 - w 13 + w 14 - w 15 + w 16 - w 17 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, fccMatrix_apply]
  dsimp [fccStepVec, fccUnitStep, fccDiagStep]; ring

/-- Adding a unit cube step `fccUnitStep i` preserves membership in each of the four cubic
subgrids. -/
theorem add_fccUnitStep_mem_fccSubgrid_iff (x : Fin 3 → ℤ) (i : Fin 6) (k : Fin 4) :
    x + fccUnitStep i ∈ fccSubgrid k ↔ x ∈ fccSubgrid k := by
  have hev : ∀ (n d : ℤ), Even d → (Even (n + d) ↔ Even n) := fun n d ⟨m, hm⟩ ↦
    ⟨fun ⟨r, hr⟩ ↦ ⟨r - m, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r + m, by omega⟩⟩
  have hod : ∀ (n d : ℤ), Even d → (Odd (n + d) ↔ Odd n) := fun n d ⟨m, hm⟩ ↦
    ⟨fun ⟨r, hr⟩ ↦ ⟨r - m, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r + m, by omega⟩⟩
  have hstep : ∀ c : Fin 3, Even (fccUnitStep i c) := by
    intro c; fin_cases i <;> fin_cases c <;> decide
  fin_cases k
  · simp only [Fin.zero_eta, mem_fccSubgrid_zero_iff, Pi.add_apply,
      hev _ _ (hstep 0), hev _ _ (hstep 1), hev _ _ (hstep 2)]
  · simp only [Fin.mk_one, mem_fccSubgrid_one_iff, Pi.add_apply,
      hev _ _ (hstep 0), hod _ _ (hstep 1), hod _ _ (hstep 2)]
  · simp only [Fin.reduceFinMk, mem_fccSubgrid_two_iff, Pi.add_apply,
      hod _ _ (hstep 0), hev _ _ (hstep 1), hod _ _ (hstep 2)]
  · simp only [Fin.reduceFinMk, mem_fccSubgrid_three_iff, Pi.add_apply,
      hod _ _ (hstep 0), hod _ _ (hstep 1), hev _ _ (hstep 2)]

/-- Adding a diagonal step `fccDiagStep j` moves any point of `fccSubgrid k` to a strictly
different cubic subgrid `fccSubgrid k'`. -/
theorem add_fccDiagStep_mem_other_fccSubgrid {x : Fin 3 → ℤ} {k : Fin 4}
    (hx : x ∈ fccSubgrid k) (j : Fin 12) :
    ∃ k' ≠ k, x + fccDiagStep j ∈ fccSubgrid k' := by
  have hdiag_mem : fccDiagStep j ∈ fccGrid := by rw [mem_fccGrid_iff]; fin_cases j <;> decide
  have hx_mem : x ∈ fccGrid := iUnion_fccSubgrid_eq_fccGrid ▸ Set.mem_iUnion.mpr ⟨k, hx⟩
  have hsum_mem : x + fccDiagStep j ∈ ⋃ k' : Fin 4, fccSubgrid k' :=
    iUnion_fccSubgrid_eq_fccGrid.symm ▸ add_mem_fccGrid hx_mem hdiag_mem
  rcases Set.mem_iUnion.mp hsum_mem with ⟨k', hk'⟩
  refine ⟨k', ?_, hk'⟩
  intro heq; rw [heq] at hk'
  have hodd : ∃ c : Fin 3, Odd (fccDiagStep j c) := by
    fin_cases j
    all_goals first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  rcases hodd with ⟨c, hoddc⟩
  fin_cases c <;> fin_cases k
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mem_fccSubgrid_zero_iff,
      mem_fccSubgrid_one_iff, mem_fccSubgrid_two_iff, mem_fccSubgrid_three_iff, Pi.add_apply,
      Even, Odd] at hx hk' hoddc
    rcases hoddc with ⟨r, hr⟩
    rcases hx with ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩⟩
    rcases hk' with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩⟩
    omega

/-! ### FCC Step-Space Cone, Minimal Hilbert Basis, and Octahedral Cube Symmetry -/

/-- The real polyhedral cone `{x ∈ ℝ¹⁸ | 0 ≤ x ∧ A x = 0}` of FCC grid cycles. -/
def fccCone : Set (Fin 18 → ℝ) :=
  {x | 0 ≤ x ∧ (fccMatrix.map Int.cast) *ᵥ x = 0}

lemma fccCone_def : fccCone = {x | 0 ≤ x ∧ (fccMatrix.map Int.cast) *ᵥ x = 0} := rfl

@[simp, grind =]
lemma mem_fccCone_iff {x : Fin 18 → ℝ} :
    x ∈ fccCone ↔ 0 ≤ x ∧ (fccMatrix.map Int.cast) *ᵥ x = 0 := Iff.rfl

/-- The FCC step-space `K = C ∩ ℤ¹⁸ = {w ∈ ℤ¹⁸ | 0 ≤ w ∧ A w = 0}` of nonnegative integer cycle
multiplicity vectors. -/
def fccStepSpace : Set (Fin 18 → ℤ) :=
  {w | 0 ≤ w ∧ fccMatrix *ᵥ w = 0}

lemma fccStepSpace_def : fccStepSpace = {w | 0 ≤ w ∧ fccMatrix *ᵥ w = 0} := rfl

@[simp, grind =]
lemma mem_fccStepSpace_iff {w : Fin 18 → ℤ} :
    w ∈ fccStepSpace ↔ 0 ≤ w ∧ fccMatrix *ᵥ w = 0 := Iff.rfl

/-- Coordinatewise integer casting embeds `fccStepSpace` faithfully as the integer points of
`fccCone`. -/
lemma intCast_mem_fccCone_iff {w : Fin 18 → ℤ} :
    (fun j ↦ (w j : ℝ)) ∈ fccCone ↔ w ∈ fccStepSpace := by
  rw [mem_fccCone_iff, mem_fccStepSpace_iff]
  refine and_congr ?_ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [Pi.le_def, Pi.zero_apply]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  · ext c; have hc := congrFun h c
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hc ⊢
    exact_mod_cast hc
  · ext c; have hc := congrFun h c
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hc ⊢
    exact_mod_cast hc

/-- The unique minimal Hilbert basis `H` of the pointed FCC step-space cone `fccCone`. -/
def fccMinimalHilbertBasis : Set (Fin 18 → ℤ) :=
  Matrix.hilbertBasis fccCone

lemma fccMinimalHilbertBasis_def : fccMinimalHilbertBasis = Matrix.hilbertBasis fccCone := rfl

/-- Characterization of `fccMinimalHilbertBasis` as the nonzero additively indecomposable vectors
in `fccStepSpace`. -/
theorem mem_fccMinimalHilbertBasis_iff {w : Fin 18 → ℤ} :
    w ∈ fccMinimalHilbertBasis ↔
      w ≠ 0 ∧ w ∈ fccStepSpace ∧
        ∀ u v : Fin 18 → ℤ, u ∈ fccStepSpace → v ∈ fccStepSpace →
          w = u + v → u = 0 ∨ v = 0 := by
  rw [fccMinimalHilbertBasis_def, Matrix.mem_hilbertBasis_iff, intCast_mem_fccCone_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun u v ↦ ?_
  rw [intCast_mem_fccCone_iff, intCast_mem_fccCone_iff]

/-- Coordinatewise minimality characterization of `fccMinimalHilbertBasis`: `w` belongs to the
minimal Hilbert basis if and only if `w` is a nonzero element of `fccStepSpace` with no strictly
smaller nonzero element `u ≤ w` in `fccStepSpace`. -/
theorem mem_fccMinimalHilbertBasis_iff_minimal {w : Fin 18 → ℤ} :
    w ∈ fccMinimalHilbertBasis ↔
      w ≠ 0 ∧ w ∈ fccStepSpace ∧
        ∀ u ∈ fccStepSpace, u ≠ 0 → u ≤ w → u = w := by
  rw [mem_fccMinimalHilbertBasis_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hw ↦
    ⟨fun hind u hu hu0 hle ↦ ?_, fun hmin u v hu hv hwuv ↦ ?_⟩
  · have hdiff : w - u ∈ fccStepSpace :=
      ⟨fun j ↦ sub_nonneg.mpr (hle j), by rw [Matrix.mulVec_sub, hw.2, hu.2, sub_zero]⟩
    rcases hind u (w - u) hu hdiff (add_sub_cancel u w).symm with rfl | h0
    · exact (hu0 rfl).elim
    · exact (sub_eq_zero.mp h0).symm
  · by_cases hu0 : u = 0
    · exact Or.inl hu0
    · right
      have hle : u ≤ w := fun j ↦ by
        have hv0 : 0 ≤ v j := hv.1 j
        have hj : w j = u j + v j := congrFun hwuv j
        change u j ≤ w j; omega
      have huw : u = w := hmin u hu hu0 hle
      calc v = (u + v) - u := (add_sub_cancel_left u v).symm
        _ = w - w := by rw [← hwuv, huw]
        _ = 0 := sub_self w

/-- Total multiplicity of unit cube steps `a_1, ..., a_6` in a step-space vector `w`. -/
def unitStepSum (w : Fin 18 → ℤ) : ℤ :=
  ∑ i : Fin 6, w (Fin.castAdd 12 i)

lemma unitStepSum_def (w : Fin 18 → ℤ) :
    unitStepSum w = ∑ i : Fin 6, w (Fin.castAdd 12 i) := rfl

@[simp]
lemma unitStepSum_zero : unitStepSum 0 = 0 := by simp [unitStepSum]

lemma unitStepSum_add (u v : Fin 18 → ℤ) :
    unitStepSum (u + v) = unitStepSum u + unitStepSum v := by
  simp [unitStepSum, Finset.sum_add_distrib]

/-- Total multiplicity of diagonal steps `d_1, ..., d_{12}` in a step-space vector `w`. -/
def diagStepSum (w : Fin 18 → ℤ) : ℤ :=
  ∑ j : Fin 12, w (Fin.natAdd 6 j)

lemma diagStepSum_def (w : Fin 18 → ℤ) :
    diagStepSum w = ∑ j : Fin 12, w (Fin.natAdd 6 j) := rfl

@[simp]
lemma diagStepSum_zero : diagStepSum 0 = 0 := by simp [diagStepSum]

lemma diagStepSum_add (u v : Fin 18 → ℤ) :
    diagStepSum (u + v) = diagStepSum u + diagStepSum v := by
  simp [diagStepSum, Finset.sum_add_distrib]

/-- The total step sum `∑ j, w j` splits into `unitStepSum w + diagStepSum w`. -/
theorem sum_eq_unitStepSum_add_diagStepSum (w : Fin 18 → ℤ) :
    (∑ j : Fin 18, w j) = unitStepSum w + diagStepSum w :=
  Fin.sum_univ_add (a := 6) (b := 12) w

/-- An element of the 48-element octahedral cube symmetry group `B₃ = (ℤ/2ℤ)³ ⋊ S₃`, consisting of
a coordinate permutation `perm : Equiv.Perm (Fin 3)` and coordinate sign flips
`sign : Fin 3 → Bool`. -/
@[ext]
structure CubeSymm where
  /-- Coordinate axis permutation in `S₃`. -/
  perm : Equiv.Perm (Fin 3)
  /-- Output coordinate sign flip (`true` negates the coordinate). -/
  sign : Fin 3 → Bool
  deriving DecidableEq

instance : Fintype CubeSymm :=
  let p3 : Fin 6 → Equiv.Perm (Fin 3)
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => Equiv.swap 0 1
    | ⟨2, _⟩ => Equiv.swap 0 2
    | ⟨3, _⟩ => Equiv.swap 1 2
    | ⟨4, _⟩ => Equiv.swap 0 1 * Equiv.swap 1 2
    | ⟨5, _⟩ => Equiv.swap 1 2 * Equiv.swap 0 1
  let fp3 (σ : Equiv.Perm (Fin 3)) : Fin 6 :=
    if σ 0 = 0 then (if σ 1 = 1 then 0 else 3)
    else if σ 0 = 1 then (if σ 1 = 0 then 1 else 4)
    else (if σ 1 = 1 then 2 else 5)
  let s3 (s : Fin 8) : Fin 3 → Bool :=
    ![decide (s.1 % 2 = 1), decide ((s.1 / 2) % 2 = 1), decide ((s.1 / 4) % 2 = 1)]
  let fs3 (f : Fin 3 → Bool) : Fin 8 :=
    ⟨(if f 0 then 1 else 0) + 2 * (if f 1 then 1 else 0) + 4 * (if f 2 then 1 else 0), by
      cases f 0 <;> cases f 1 <;> cases f 2 <;> decide⟩
  have hp_left : ∀ k : Fin 6, fp3 (p3 k) = k := by decide
  have hs_left : ∀ s : Fin 8, fs3 (s3 s) = s := by decide
  { elems := ((Finset.univ : Finset (Fin 6)).biUnion fun k ↦
      (Finset.univ : Finset (Fin 8)).map
        ⟨fun s ↦ (k, s), fun _ _ h ↦ (Prod.mk.inj h).2⟩).map
      ⟨fun p ↦ ⟨p3 p.1, s3 p.2⟩, fun ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ h ↦ by
        have hk : fp3 (p3 k₁) = fp3 (p3 k₂) := congrArg (fun g : CubeSymm ↦ fp3 g.perm) h
        have hs : fs3 (s3 s₁) = fs3 (s3 s₂) := congrArg (fun g : CubeSymm ↦ fs3 g.sign) h
        exact Prod.ext ((hp_left k₁).symm.trans (hk.trans (hp_left k₂)))
          ((hs_left s₁).symm.trans (hs.trans (hs_left s₂)))⟩
    complete := fun ⟨σ, f⟩ ↦ by
      rw [Finset.mem_map]
      refine ⟨(fp3 σ, fs3 f), ?_, ?_⟩
      · rw [Finset.mem_biUnion]
        exact ⟨fp3 σ, Finset.mem_univ _, Finset.mem_map.mpr ⟨fs3 f, Finset.mem_univ _, rfl⟩⟩
      · change CubeSymm.mk (p3 (fp3 σ)) (s3 (fs3 f)) = CubeSymm.mk σ f
        apply CubeSymm.ext
        · have h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by generalize σ 0 = a; fin_cases a <;> simp
          have h1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by generalize σ 1 = b; fin_cases b <;> simp
          have h2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by generalize σ 2 = c; fin_cases c <;> simp
          have hinj01 : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; omega
          have hinj02 : σ 0 ≠ σ 2 := fun h ↦ by have := σ.injective h; omega
          have hinj12 : σ 1 ≠ σ 2 := fun h ↦ by have := σ.injective h; omega
          rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
            rcases h2 with h2 | h2 | h2
          all_goals first
            | omega
            | (have hfp : fp3 σ = if σ 0 = 0 then (if σ 1 = 1 then 0 else 3)
                  else if σ 0 = 1 then (if σ 1 = 0 then 1 else 4)
                  else (if σ 1 = 1 then 2 else 5) := rfl
               dsimp only; rw [hfp, h0, h1]; ext c; fin_cases c
               · simp only [Fin.zero_eta]; rw [h0]; decide
               · simp only [Fin.mk_one]; rw [h1]; decide
               · simp only [Fin.reduceFinMk]; rw [h2]; decide)
        · ext c
          cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> fin_cases c <;>
            simp [fs3, s3, h0, h1, h2] }

/-- The octahedral symmetry group `CubeSymm` has cardinality `6 × 8 = 48`. -/
theorem card_cubeSymm : Fintype.card CubeSymm = 48 := by decide

instance : Group CubeSymm where
  one := ⟨1, fun _ ↦ false⟩
  mul g h := ⟨g.perm * h.perm, fun c ↦ Bool.xor (g.sign c) (h.sign (g.perm.symm c))⟩
  inv g := ⟨g.perm⁻¹, fun c ↦ g.sign (g.perm c)⟩
  one_mul g := CubeSymm.ext (one_mul g.perm) (funext fun c ↦ by
    change Bool.xor false (g.sign c) = g.sign c; simp)
  mul_one g := CubeSymm.ext (mul_one g.perm) (funext fun c ↦ by
    change Bool.xor (g.sign c) false = g.sign c; simp)
  mul_assoc f g h := CubeSymm.ext (mul_assoc f.perm g.perm h.perm) (funext fun c ↦ by
    change Bool.xor (Bool.xor (f.sign c) (g.sign (f.perm.symm c)))
        (h.sign (g.perm.symm (f.perm.symm c))) =
      Bool.xor (f.sign c)
        (Bool.xor (g.sign (f.perm.symm c)) (h.sign (g.perm.symm (f.perm.symm c))))
    cases f.sign c <;> cases g.sign (f.perm.symm c) <;>
      cases h.sign (g.perm.symm (f.perm.symm c)) <;> rfl)
  inv_mul_cancel g := CubeSymm.ext (inv_mul_cancel g.perm) (funext fun c ↦ by
    change Bool.xor (g.sign (g.perm c)) (g.sign (g.perm c)) = false
    cases g.sign (g.perm c) <;> rfl)

namespace CubeSymm

/-- Signed coordinate permutation action of `CubeSymm` on the ambient lattice `ℤ³`. -/
def actGrid (g : CubeSymm) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun c ↦ (if g.sign c then -1 else 1) * x (g.perm.symm c)

@[simp]
lemma one_actGrid (x : Fin 3 → ℤ) : (1 : CubeSymm).actGrid x = x := by
  ext c; change (if false then (-1 : ℤ) else 1) * x c = x c; simp

@[simp]
lemma mul_actGrid (g h : CubeSymm) (x : Fin 3 → ℤ) :
    (g * h).actGrid x = g.actGrid (h.actGrid x) := by
  ext c
  change (if Bool.xor (g.sign c) (h.sign (g.perm.symm c)) then (-1 : ℤ) else 1) *
      x (h.perm.symm (g.perm.symm c)) =
    (if g.sign c then (-1 : ℤ) else 1) *
      ((if h.sign (g.perm.symm c) then (-1 : ℤ) else 1) * x (h.perm.symm (g.perm.symm c)))
  cases g.sign c <;> cases h.sign (g.perm.symm c) <;> simp

@[simp]
lemma actGrid_zero (g : CubeSymm) : g.actGrid 0 = 0 := by ext c; simp [actGrid]

lemma actGrid_add (g : CubeSymm) (x y : Fin 3 → ℤ) :
    g.actGrid (x + y) = g.actGrid x + g.actGrid y := by ext c; simp [actGrid, mul_add]

lemma actGrid_neg (g : CubeSymm) (x : Fin 3 → ℤ) :
    g.actGrid (-x) = -g.actGrid x := by ext c; simp [actGrid]

lemma actGrid_smul (g : CubeSymm) (a : ℤ) (x : Fin 3 → ℤ) :
    g.actGrid (a • x) = a • g.actGrid x := by
  ext c; simp only [actGrid, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
lemma actGrid_eq_zero_iff (g : CubeSymm) (x : Fin 3 → ℤ) :
    g.actGrid x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by
    have := congrArg g⁻¹.actGrid h
    rwa [← mul_actGrid, inv_mul_cancel, one_actGrid, actGrid_zero] at this,
   fun h ↦ h ▸ g.actGrid_zero⟩

lemma dotProduct_actGrid (g : CubeSymm) (x y : Fin 3 → ℤ) :
    dotProduct (g.actGrid x) (g.actGrid y) = dotProduct x y := by
  have hterm : ∀ c : Fin 3,
      g.actGrid x c * g.actGrid y c = x (g.perm.symm c) * y (g.perm.symm c) := fun c ↦ by
    simp only [actGrid]; cases g.sign c <;> simp
  simp only [dotProduct]; simp_rw [hterm]
  exact Equiv.sum_comp g.perm.symm (fun c ↦ x c * y c)

private lemma actGrid_sq_sum (g : CubeSymm) (x : Fin 3 → ℤ) :
    g.actGrid x 0 ^ 2 + g.actGrid x 1 ^ 2 + g.actGrid x 2 ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simpa only [dotProduct, Fin.sum_univ_three, sq] using g.dotProduct_actGrid x x

end CubeSymm

private lemma fccStepVec_foldr_eq (j : Fin 18) :
    Fin.foldr 18
      (fun k acc ↦
        if fccStepVec j 0 = fccStepVec k 0 ∧ fccStepVec j 1 = fccStepVec k 1 ∧
            fccStepVec j 2 = fccStepVec k 2 then k else acc) 0 = j := by
  fin_cases j <;> decide

/-- All 18 FCC step vectors are pairwise distinct. -/
theorem fccStepVec_injective : Function.Injective fccStepVec := by
  intro j₁ j₂ h
  have h1 := fccStepVec_foldr_eq j₁
  rw [h] at h1
  exact h1.symm.trans (fccStepVec_foldr_eq j₂)

/-- All 6 unit cube step vectors are pairwise distinct. -/
theorem fccUnitStep_injective : Function.Injective fccUnitStep := fun i₁ i₂ h ↦ by
  have h' : fccStepVec (Fin.castAdd 12 i₁) = fccStepVec (Fin.castAdd 12 i₂) := by
    simpa only [fccStepVec_castAdd] using h
  have := fccStepVec_injective h'
  exact Fin.ext (by simpa only [Fin.val_castAdd] using congrArg Fin.val this)

/-- All 12 diagonal step vectors are pairwise distinct. -/
theorem fccDiagStep_injective : Function.Injective fccDiagStep := fun j₁ j₂ h ↦ by
  have h' : fccStepVec (Fin.natAdd 6 j₁) = fccStepVec (Fin.natAdd 6 j₂) := by
    simpa only [fccStepVec_natAdd] using h
  have := fccStepVec_injective h'
  exact Fin.ext (by
    have hval := congrArg Fin.val this
    simp only [Fin.val_natAdd] at hval
    omega)

private lemma fccUnitStep_coord (i : Fin 6) (c : Fin 3) :
    fccUnitStep i c = 0 ∨ fccUnitStep i c = 2 ∨ fccUnitStep i c = -2 := by
  fin_cases i <;> fin_cases c <;> decide

private lemma fccUnitStep_sq_sum (i : Fin 6) :
    fccUnitStep i 0 ^ 2 + fccUnitStep i 1 ^ 2 + fccUnitStep i 2 ^ 2 = 4 := by
  fin_cases i <;> decide

private lemma fccDiagStep_coord (k : Fin 12) (c : Fin 3) :
    fccDiagStep k c = 0 ∨ fccDiagStep k c = 1 ∨ fccDiagStep k c = -1 := by
  fin_cases k <;> fin_cases c <;> decide

private lemma fccDiagStep_sq_sum (k : Fin 12) :
    fccDiagStep k 0 ^ 2 + fccDiagStep k 1 ^ 2 + fccDiagStep k 2 ^ 2 = 2 := by
  fin_cases k <;> decide

private lemma fccStepVec_foldr_of_unit {v : Fin 3 → ℤ}
    (hc : ∀ c : Fin 3, v c = 0 ∨ v c = 2 ∨ v c = -2)
    (hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 4) :
    let idx := Fin.foldr 18
      (fun k acc ↦
        if v 0 = fccStepVec k 0 ∧ v 1 = fccStepVec k 1 ∧ v 2 = fccStepVec k 2 then k else acc) 0
    fccStepVec idx = v ∧ idx.1 < 6 := by
  have hv : v = ![v 0, v 1, v 2] := by ext c; fin_cases c <;> rfl
  rcases hc 0 with h0 | h0 | h0 <;>
    rcases hc 1 with h1 | h1 | h1 <;>
    rcases hc 2 with h2 | h2 | h2
  all_goals
    rw [h0, h1, h2] at hsq hv
    first | omega | (rw [hv]; decide)

private lemma fccStepVec_foldr_of_diag {v : Fin 3 → ℤ}
    (hc : ∀ c : Fin 3, v c = 0 ∨ v c = 1 ∨ v c = -1)
    (hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 2) :
    let idx := Fin.foldr 18
      (fun k acc ↦
        if v 0 = fccStepVec k 0 ∧ v 1 = fccStepVec k 1 ∧ v 2 = fccStepVec k 2 then k else acc) 0
    fccStepVec idx = v ∧ 6 ≤ idx.1 := by
  have hv : v = ![v 0, v 1, v 2] := by ext c; fin_cases c <;> rfl
  rcases hc 0 with h0 | h0 | h0 <;>
    rcases hc 1 with h1 | h1 | h1 <;>
    rcases hc 2 with h2 | h2 | h2
  all_goals
    rw [h0, h1, h2] at hsq hv
    first | omega | (rw [hv]; decide)

private lemma actGrid_fccStepVec_closed (g : CubeSymm) (j : Fin 18) :
    let idx := Fin.foldr 18
      (fun k acc ↦
        if g.actGrid (fccStepVec j) 0 = fccStepVec k 0 ∧
            g.actGrid (fccStepVec j) 1 = fccStepVec k 1 ∧
            g.actGrid (fccStepVec j) 2 = fccStepVec k 2 then k else acc) 0
    fccStepVec idx = g.actGrid (fccStepVec j) ∧ (idx.1 < 6 ↔ j.1 < 6) := by
  by_cases hj : j.1 < 6
  · have hjeq : fccStepVec j = fccUnitStep ⟨j.1, hj⟩ := by simp [fccStepVec, hj]
    have hcg : ∀ c : Fin 3, g.actGrid (fccUnitStep ⟨j.1, hj⟩) c = 0 ∨
        g.actGrid (fccUnitStep ⟨j.1, hj⟩) c = 2 ∨
        g.actGrid (fccUnitStep ⟨j.1, hj⟩) c = -2 := fun c ↦ by
      simp only [CubeSymm.actGrid]
      rcases fccUnitStep_coord ⟨j.1, hj⟩ (g.perm.symm c) with h | h | h <;>
        cases g.sign c <;> simp [h]
    have hsqg : g.actGrid (fccUnitStep ⟨j.1, hj⟩) 0 ^ 2 +
        g.actGrid (fccUnitStep ⟨j.1, hj⟩) 1 ^ 2 +
        g.actGrid (fccUnitStep ⟨j.1, hj⟩) 2 ^ 2 = 4 := by
      rw [g.actGrid_sq_sum, fccUnitStep_sq_sum]
    rw [hjeq]
    obtain ⟨heq, hlt⟩ := fccStepVec_foldr_of_unit hcg hsqg
    exact ⟨heq, iff_of_true hlt hj⟩
  · have hjeq : fccStepVec j = fccDiagStep ⟨j.1 - 6, by omega⟩ := by simp [fccStepVec, hj]
    have hcg : ∀ c : Fin 3, g.actGrid (fccDiagStep ⟨j.1 - 6, by omega⟩) c = 0 ∨
        g.actGrid (fccDiagStep ⟨j.1 - 6, by omega⟩) c = 1 ∨
        g.actGrid (fccDiagStep ⟨j.1 - 6, by omega⟩) c = -1 := fun c ↦ by
      simp only [CubeSymm.actGrid]
      rcases fccDiagStep_coord ⟨j.1 - 6, by omega⟩ (g.perm.symm c) with h | h | h <;>
        cases g.sign c <;> simp [h]
    have hsqg : g.actGrid (fccDiagStep ⟨j.1 - 6, by omega⟩) 0 ^ 2 +
        g.actGrid (fccDiagStep ⟨j.1 - 6, by omega⟩) 1 ^ 2 +
        g.actGrid (fccDiagStep ⟨j.1 - 6, by omega⟩) 2 ^ 2 = 2 := by
      rw [g.actGrid_sq_sum, fccDiagStep_sq_sum]
    rw [hjeq]
    obtain ⟨heq, hge⟩ := fccStepVec_foldr_of_diag hcg hsqg
    exact ⟨heq, iff_of_false (by omega) hj⟩

namespace CubeSymm

/-- The permutation of the 18 FCC step indices induced by an octahedral cube symmetry `g`. -/
def stepPerm (g : CubeSymm) : Equiv.Perm (Fin 18) where
  toFun j := Fin.foldr 18
    (fun k acc ↦
      if g.actGrid (fccStepVec j) 0 = fccStepVec k 0 ∧
          g.actGrid (fccStepVec j) 1 = fccStepVec k 1 ∧
          g.actGrid (fccStepVec j) 2 = fccStepVec k 2 then k else acc) 0
  invFun j := Fin.foldr 18
    (fun k acc ↦
      if g⁻¹.actGrid (fccStepVec j) 0 = fccStepVec k 0 ∧
          g⁻¹.actGrid (fccStepVec j) 1 = fccStepVec k 1 ∧
          g⁻¹.actGrid (fccStepVec j) 2 = fccStepVec k 2 then k else acc) 0
  left_inv j := by
    have h1 := (actGrid_fccStepVec_closed g j).1
    dsimp only at h1 ⊢
    rw [h1, ← mul_actGrid, inv_mul_cancel, one_actGrid]
    exact fccStepVec_foldr_eq j
  right_inv j := by
    have h1 := (actGrid_fccStepVec_closed g⁻¹ j).1
    dsimp only at h1 ⊢
    rw [h1, ← mul_actGrid, mul_inv_cancel, one_actGrid]
    exact fccStepVec_foldr_eq j

/-- `g.stepPerm` acts equivariantly on the 18 FCC step vectors. -/
@[simp]
theorem fccStepVec_stepPerm (g : CubeSymm) (j : Fin 18) :
    fccStepVec (g.stepPerm j) = g.actGrid (fccStepVec j) :=
  (actGrid_fccStepVec_closed g j).1

/-- `g.stepPerm` preserves the unit cube step indices `{0, ..., 5}` and diagonal step indices
`{6, ..., 17}`. -/
theorem stepPerm_lt_six_iff (g : CubeSymm) (j : Fin 18) :
    (g.stepPerm j).1 < 6 ↔ j.1 < 6 :=
  (actGrid_fccStepVec_closed g j).2

@[simp]
lemma one_stepPerm : (1 : CubeSymm).stepPerm = 1 := by
  ext j; exact congrArg Fin.val (fccStepVec_injective (by simp))

@[simp]
lemma mul_stepPerm (g h : CubeSymm) : (g * h).stepPerm = g.stepPerm * h.stepPerm := by
  ext j; exact congrArg Fin.val (fccStepVec_injective (by simp))

@[simp]
lemma inv_stepPerm (g : CubeSymm) : g⁻¹.stepPerm = (g.stepPerm)⁻¹ := by
  apply mul_right_cancel (b := g.stepPerm)
  rw [← mul_stepPerm, inv_mul_cancel, one_stepPerm, inv_mul_cancel]

/-- Restriction of `g.stepPerm` to the six unit cube step indices `Fin 6`. -/
def unitPerm (g : CubeSymm) : Equiv.Perm (Fin 6) where
  toFun i := ⟨(g.stepPerm (Fin.castAdd 12 i)).1,
    (g.stepPerm_lt_six_iff (Fin.castAdd 12 i)).mpr i.isLt⟩
  invFun i := ⟨(g⁻¹.stepPerm (Fin.castAdd 12 i)).1,
    (g⁻¹.stepPerm_lt_six_iff (Fin.castAdd 12 i)).mpr i.isLt⟩
  left_inv i := by
    ext
    have hcast : Fin.castAdd 12 ⟨(g.stepPerm (Fin.castAdd 12 i)).1,
        (g.stepPerm_lt_six_iff (Fin.castAdd 12 i)).mpr i.isLt⟩ =
        g.stepPerm (Fin.castAdd 12 i) := by ext; rfl
    have h : g⁻¹.stepPerm (g.stepPerm (Fin.castAdd 12 i)) = Fin.castAdd 12 i := by
      change (g⁻¹.stepPerm * g.stepPerm) (Fin.castAdd 12 i) = Fin.castAdd 12 i
      rw [← mul_stepPerm, inv_mul_cancel, one_stepPerm]; rfl
    dsimp only; rw [hcast, h, Fin.val_castAdd]
  right_inv i := by
    ext
    have hcast : Fin.castAdd 12 ⟨(g⁻¹.stepPerm (Fin.castAdd 12 i)).1,
        (g⁻¹.stepPerm_lt_six_iff (Fin.castAdd 12 i)).mpr i.isLt⟩ =
        g⁻¹.stepPerm (Fin.castAdd 12 i) := by ext; rfl
    have h : g.stepPerm (g⁻¹.stepPerm (Fin.castAdd 12 i)) = Fin.castAdd 12 i := by
      change (g.stepPerm * g⁻¹.stepPerm) (Fin.castAdd 12 i) = Fin.castAdd 12 i
      rw [← mul_stepPerm, mul_inv_cancel, one_stepPerm]; rfl
    dsimp only; rw [hcast, h, Fin.val_castAdd]

/-- Compatibility of `g.stepPerm` and `g.unitPerm` on unit cube indices. -/
@[simp]
lemma stepPerm_castAdd_eq (g : CubeSymm) (i : Fin 6) :
    g.stepPerm (Fin.castAdd 12 i) = Fin.castAdd 12 (g.unitPerm i) := by
  ext; rfl

/-- `g.unitPerm` acts equivariantly on `fccUnitStep`. -/
@[simp]
theorem fccUnitStep_unitPerm (g : CubeSymm) (i : Fin 6) :
    fccUnitStep (g.unitPerm i) = g.actGrid (fccUnitStep i) := by
  rw [← fccStepVec_castAdd, ← stepPerm_castAdd_eq, fccStepVec_stepPerm, fccStepVec_castAdd]

/-- Restriction of `g.stepPerm` to the twelve diagonal step indices `Fin 12`. -/
def diagPerm (g : CubeSymm) : Equiv.Perm (Fin 12) where
  toFun j := ⟨(g.stepPerm (Fin.natAdd 6 j)).1 - 6, by
    have hnot : ¬ (g.stepPerm (Fin.natAdd 6 j)).1 < 6 := by
      rw [g.stepPerm_lt_six_iff, Fin.val_natAdd]; omega
    have hlt := (g.stepPerm (Fin.natAdd 6 j)).2
    omega⟩
  invFun j := ⟨(g⁻¹.stepPerm (Fin.natAdd 6 j)).1 - 6, by
    have hnot : ¬ (g⁻¹.stepPerm (Fin.natAdd 6 j)).1 < 6 := by
      rw [g⁻¹.stepPerm_lt_six_iff, Fin.val_natAdd]; omega
    have hlt := (g⁻¹.stepPerm (Fin.natAdd 6 j)).2
    omega⟩
  left_inv j := by
    ext
    have hge : 6 ≤ (g.stepPerm (Fin.natAdd 6 j)).1 :=
      not_lt.mp ((g.stepPerm_lt_six_iff (Fin.natAdd 6 j)).not.mpr
        (by simp only [Fin.val_natAdd]; omega))
    have hcast : Fin.natAdd 6 (⟨(g.stepPerm (Fin.natAdd 6 j)).1 - 6, by
        have := (g.stepPerm (Fin.natAdd 6 j)).2; omega⟩ : Fin 12) =
        g.stepPerm (Fin.natAdd 6 j) := by
      ext; simp only [Fin.val_natAdd]; omega
    have h : g⁻¹.stepPerm (g.stepPerm (Fin.natAdd 6 j)) = Fin.natAdd 6 j := by
      change (g⁻¹.stepPerm * g.stepPerm) (Fin.natAdd 6 j) = Fin.natAdd 6 j
      rw [← mul_stepPerm, inv_mul_cancel, one_stepPerm]; rfl
    dsimp only; rw [hcast, h, Fin.val_natAdd]; omega
  right_inv j := by
    ext
    have hge : 6 ≤ (g⁻¹.stepPerm (Fin.natAdd 6 j)).1 :=
      not_lt.mp ((g⁻¹.stepPerm_lt_six_iff (Fin.natAdd 6 j)).not.mpr
        (by simp only [Fin.val_natAdd]; omega))
    have hcast : Fin.natAdd 6 (⟨(g⁻¹.stepPerm (Fin.natAdd 6 j)).1 - 6, by
        have := (g⁻¹.stepPerm (Fin.natAdd 6 j)).2; omega⟩ : Fin 12) =
        g⁻¹.stepPerm (Fin.natAdd 6 j) := by
      ext; simp only [Fin.val_natAdd]; omega
    have h : g.stepPerm (g⁻¹.stepPerm (Fin.natAdd 6 j)) = Fin.natAdd 6 j := by
      change (g.stepPerm * g⁻¹.stepPerm) (Fin.natAdd 6 j) = Fin.natAdd 6 j
      rw [← mul_stepPerm, mul_inv_cancel, one_stepPerm]; rfl
    dsimp only; rw [hcast, h, Fin.val_natAdd]; omega

/-- Compatibility of `g.stepPerm` and `g.diagPerm` on diagonal step indices. -/
@[simp]
lemma stepPerm_natAdd_eq (g : CubeSymm) (j : Fin 12) :
    g.stepPerm (Fin.natAdd 6 j) = Fin.natAdd 6 (g.diagPerm j) := by
  ext
  have hge : 6 ≤ (g.stepPerm (Fin.natAdd 6 j)).1 :=
    not_lt.mp ((g.stepPerm_lt_six_iff (Fin.natAdd 6 j)).not.mpr
      (by simp only [Fin.val_natAdd]; omega))
  simp only [diagPerm, Equiv.coe_fn_mk, Fin.val_natAdd]
  omega

/-- `g.diagPerm` acts equivariantly on `fccDiagStep`. -/
@[simp]
theorem fccDiagStep_diagPerm (g : CubeSymm) (j : Fin 12) :
    fccDiagStep (g.diagPerm j) = g.actGrid (fccDiagStep j) := by
  rw [← fccStepVec_natAdd, ← stepPerm_natAdd_eq, fccStepVec_stepPerm, fccStepVec_natAdd]

/-- Induced action of `CubeSymm` on the 18-dimensional FCC step space `ℤ¹⁸`. -/
def actStepSpace (g : CubeSymm) (w : Fin 18 → ℤ) : Fin 18 → ℤ :=
  fun j ↦ w (g.stepPerm.symm j)

@[simp]
lemma actStepSpace_apply (g : CubeSymm) (w : Fin 18 → ℤ) (j : Fin 18) :
    g.actStepSpace w j = w (g.stepPerm.symm j) := rfl

@[simp]
lemma one_actStepSpace (w : Fin 18 → ℤ) : (1 : CubeSymm).actStepSpace w = w := by
  ext j; simp [actStepSpace, Equiv.Perm.one_def]

@[simp]
lemma mul_actStepSpace (g h : CubeSymm) (w : Fin 18 → ℤ) :
    (g * h).actStepSpace w = g.actStepSpace (h.actStepSpace w) := by
  ext j; simp [actStepSpace, Equiv.Perm.mul_def]

@[simp]
lemma actStepSpace_zero (g : CubeSymm) : g.actStepSpace 0 = 0 := rfl

lemma actStepSpace_add (g : CubeSymm) (u v : Fin 18 → ℤ) :
    g.actStepSpace (u + v) = g.actStepSpace u + g.actStepSpace v := rfl

lemma actStepSpace_smul (g : CubeSymm) (a : ℤ) (w : Fin 18 → ℤ) :
    g.actStepSpace (a • w) = a • g.actStepSpace w := rfl

lemma actStepSpace_single (g : CubeSymm) (j : Fin 18) (c : ℤ) :
    g.actStepSpace (Pi.single j c) = Pi.single (g.stepPerm j) c := by
  ext k
  simp only [actStepSpace_apply, Pi.single_apply]
  by_cases h : g.stepPerm.symm k = j
  · have hk : k = g.stepPerm j := by rw [← h, Equiv.apply_symm_apply]
    simp [hk]
  · have hk : k ≠ g.stepPerm j := fun hk' ↦ h (by rw [hk', Equiv.symm_apply_apply])
    simp [h, hk]

@[simp]
lemma actStepSpace_nonneg_iff (g : CubeSymm) (w : Fin 18 → ℤ) :
    0 ≤ g.actStepSpace w ↔ 0 ≤ w := by
  simp only [Pi.le_def, Pi.zero_apply, actStepSpace_apply]
  exact ⟨fun h j ↦ by simpa using h (g.stepPerm j), fun h j ↦ h (g.stepPerm.symm j)⟩

@[simp]
lemma actStepSpace_eq_zero_iff (g : CubeSymm) (w : Fin 18 → ℤ) :
    g.actStepSpace w = 0 ↔ w = 0 :=
  ⟨fun h ↦ by
    have := congrArg g⁻¹.actStepSpace h
    rwa [← mul_actStepSpace, inv_mul_cancel, one_actStepSpace, actStepSpace_zero] at this,
   fun h ↦ h ▸ g.actStepSpace_zero⟩

lemma actStepSpace_injective (g : CubeSymm) : Function.Injective g.actStepSpace :=
  fun u v h ↦ by
    have h' := congrArg g⁻¹.actStepSpace h
    simpa [← mul_actStepSpace] using h'

lemma sum_actStepSpace (g : CubeSymm) (w : Fin 18 → ℤ) :
    (∑ j : Fin 18, g.actStepSpace w j) = ∑ j : Fin 18, w j :=
  Equiv.sum_comp g.stepPerm.symm w

/-- Transitivity of `CubeSymm` on the six unit cube steps: for any `i : Fin 6`, some symmetry maps
`a_1` (`0`) to `a_{i+1}`. -/
theorem exists_unitPerm_zero (i : Fin 6) : ∃ g : CubeSymm, g.unitPerm 0 = i := by
  have h : ∃ g : CubeSymm, g.actGrid (fccUnitStep 0) = fccUnitStep i := by
    fin_cases i
    · exact ⟨⟨1, ![false, false, false]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 0 1, ![false, false, false]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 0 2, ![false, false, false]⟩, by decide⟩
    · exact ⟨⟨1, ![true, false, false]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 0 1, ![false, true, false]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 0 2, ![false, false, true]⟩, by decide⟩
  rcases h with ⟨g, hg⟩
  exact ⟨g, fccUnitStep_injective (by simpa [fccUnitStep_unitPerm] using hg)⟩

/-- Transitivity of `CubeSymm` on the twelve diagonal steps: for any `j : Fin 12`, some symmetry
maps `d_1` (`0`) to `d_{j+1}`. -/
theorem exists_diagPerm_zero (j : Fin 12) : ∃ g : CubeSymm, g.diagPerm 0 = j := by
  have h : ∃ g : CubeSymm, g.actGrid (fccDiagStep 0) = fccDiagStep j := by
    fin_cases j
    · exact ⟨⟨1, ![false, false, false]⟩, by decide⟩
    · exact ⟨⟨1, ![false, true, false]⟩, by decide⟩
    · exact ⟨⟨1, ![true, false, false]⟩, by decide⟩
    · exact ⟨⟨1, ![true, true, false]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 1 2, ![false, false, false]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 1 2, ![false, false, true]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 1 2, ![true, false, false]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 1 2, ![true, false, true]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 0 2, ![false, false, false]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 0 2, ![false, false, true]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 0 2, ![false, true, false]⟩, by decide⟩
    · exact ⟨⟨Equiv.swap 0 2, ![false, true, true]⟩, by decide⟩
  rcases h with ⟨g, hg⟩
  exact ⟨g, fccDiagStep_injective (by simpa [fccDiagStep_diagPerm] using hg)⟩

/-- For any coordinate `c : Fin 3` and sign `s ∈ {1, -1}`, there is a `CubeSymm` element mapping
the positive `x`-coordinate to `s` times coordinate `c`. -/
theorem exists_actGrid_coord_sign (c : Fin 3) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ g : CubeSymm, ∀ v : Fin 3 → ℤ, g.actGrid v c = s * v 0 := by
  have hunit : ∃ i : Fin 6, fccUnitStep i = Pi.single c (2 * s) := by
    fin_cases c <;> rcases hs with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨5, by decide⟩
  rcases hunit with ⟨i, hi⟩
  obtain ⟨g, hg⟩ := exists_unitPerm_zero i
  refine ⟨g, fun v ↦ ?_⟩
  have hgrid : g.actGrid (fccUnitStep 0) = Pi.single c (2 * s) := by
    rw [← fccUnitStep_unitPerm, hg, hi]
  have hc0 : (if g.sign c then (-1 : ℤ) else 1) * fccUnitStep 0 (g.perm.symm c) = 2 * s := by
    simpa [actGrid] using congrFun hgrid c
  have hperm0 : g.perm.symm c = 0 := by
    by_contra hne
    have h0 : fccUnitStep 0 (g.perm.symm c) = 0 := by
      generalize g.perm.symm c = k at hne ⊢
      fin_cases k
      · exact absurd rfl hne
      · decide
      · decide
    rw [h0, mul_zero] at hc0
    rcases hs with rfl | rfl <;> omega
  rw [hperm0] at hc0
  have hu0 : fccUnitStep 0 0 = 2 := by decide
  rw [hu0] at hc0
  have hcoeff : (if g.sign c then (-1 : ℤ) else 1) = s := by
    rcases hs with rfl | rfl <;> cases h : g.sign c <;> simp [h] at hc0 ⊢
  simp only [actGrid, hperm0, hcoeff]

end CubeSymm

/-- Equivariance of `fccMatrix` with respect to the octahedral cube action on step space and grid
space. -/
theorem fccMatrix_mulVec_actStepSpace (g : CubeSymm) (w : Fin 18 → ℤ) :
    fccMatrix *ᵥ g.actStepSpace w = g.actGrid (fccMatrix *ᵥ w) := by
  rw [fccMatrix_mulVec_eq_sum_smul, fccMatrix_mulVec_eq_sum_smul]
  have hlin : ∀ s : Finset (Fin 18),
      g.actGrid (∑ j ∈ s, w j • fccStepVec j) = ∑ j ∈ s, w j • g.actGrid (fccStepVec j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, g.actGrid_add, g.actGrid_smul, ih, Finset.sum_insert ha]
  rw [hlin, ← Equiv.sum_comp g.stepPerm.symm (fun k ↦ w k • g.actGrid (fccStepVec k))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : g.actGrid (fccStepVec (g.stepPerm.symm j)) = fccStepVec j := by
    rw [← g.fccStepVec_stepPerm, Equiv.apply_symm_apply]
  rw [hj, CubeSymm.actStepSpace_apply]

/-- Octahedral invariance of `fccStepSpace`. -/
theorem actStepSpace_mem_fccStepSpace_iff (g : CubeSymm) (w : Fin 18 → ℤ) :
    g.actStepSpace w ∈ fccStepSpace ↔ w ∈ fccStepSpace := by
  rw [mem_fccStepSpace_iff, mem_fccStepSpace_iff, g.actStepSpace_nonneg_iff,
    fccMatrix_mulVec_actStepSpace, g.actGrid_eq_zero_iff]

/-- Octahedral invariance of the minimal Hilbert basis `fccMinimalHilbertBasis`. -/
@[simp]
theorem actStepSpace_mem_fccMinimalHilbertBasis_iff (g : CubeSymm) (w : Fin 18 → ℤ) :
    g.actStepSpace w ∈ fccMinimalHilbertBasis ↔ w ∈ fccMinimalHilbertBasis := by
  have himp : ∀ (h : CubeSymm) (v : Fin 18 → ℤ),
      v ∈ fccMinimalHilbertBasis → h.actStepSpace v ∈ fccMinimalHilbertBasis := by
    intro h v hv
    rw [mem_fccMinimalHilbertBasis_iff] at hv ⊢
    obtain ⟨hv0, hvK, hind⟩ := hv
    refine ⟨(h.actStepSpace_eq_zero_iff v).not.mpr hv0,
      (actStepSpace_mem_fccStepSpace_iff h v).mpr hvK, fun u₁ u₂ hu₁ hu₂ heq ↦ ?_⟩
    have heq' : v = h⁻¹.actStepSpace u₁ + h⁻¹.actStepSpace u₂ := by
      have := congrArg h⁻¹.actStepSpace heq
      rwa [← CubeSymm.mul_actStepSpace, inv_mul_cancel, CubeSymm.one_actStepSpace,
        CubeSymm.actStepSpace_add] at this
    rcases hind _ _ ((actStepSpace_mem_fccStepSpace_iff h⁻¹ u₁).mpr hu₁)
        ((actStepSpace_mem_fccStepSpace_iff h⁻¹ u₂).mpr hu₂) heq' with h0 | h0
    · exact Or.inl ((h⁻¹.actStepSpace_eq_zero_iff u₁).mp h0)
    · exact Or.inr ((h⁻¹.actStepSpace_eq_zero_iff u₂).mp h0)
  exact ⟨fun hw ↦ by
      simpa [← CubeSymm.mul_actStepSpace] using himp g⁻¹ (g.actStepSpace w) hw,
    himp g w⟩

/-- Octahedral invariance of `unitStepSum`. -/
@[simp]
theorem unitStepSum_actStepSpace (g : CubeSymm) (w : Fin 18 → ℤ) :
    unitStepSum (g.actStepSpace w) = unitStepSum w := by
  rw [unitStepSum_def, unitStepSum_def]
  have hterm : ∀ i : Fin 6,
      g.actStepSpace w (Fin.castAdd 12 i) = w (Fin.castAdd 12 (g.unitPerm.symm i)) := by
    intro i
    have hidx : g.stepPerm.symm (Fin.castAdd 12 i) = Fin.castAdd 12 (g.unitPerm.symm i) := by
      apply g.stepPerm.injective
      simp only [Equiv.apply_symm_apply, CubeSymm.stepPerm_castAdd_eq]
    simp only [CubeSymm.actStepSpace_apply, hidx]
  simp_rw [hterm]
  exact Equiv.sum_comp g.unitPerm.symm (fun i ↦ w (Fin.castAdd 12 i))

/-- Octahedral invariance of `diagStepSum`. -/
@[simp]
theorem diagStepSum_actStepSpace (g : CubeSymm) (w : Fin 18 → ℤ) :
    diagStepSum (g.actStepSpace w) = diagStepSum w := by
  have htot := g.sum_actStepSpace w
  have h1 := sum_eq_unitStepSum_add_diagStepSum (g.actStepSpace w)
  have h2 := sum_eq_unitStepSum_add_diagStepSum w
  have hu := unitStepSum_actStepSpace g w
  omega

end Papers.arxiv_2507_16464
