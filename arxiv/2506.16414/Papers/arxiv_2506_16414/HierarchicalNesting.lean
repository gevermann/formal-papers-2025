module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Agustín Martínez, "On the
   Existence and Uniqueness of Symmetric Structures Generating Complete Ordered Pairs",
   arXiv:2506.16414, https://arxiv.org/abs/2506.16414. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16414.PermutatorConstruction

import Mathlib.Tactic.FinCases

/-!
# Hierarchical Nesting via Secondary-Band Elimination

Formalization of secondary-band elimination `R_μ`, triangular decomposition into `M^{up}` and
`M^{down}`, exact unclamped reduction admissibility, shared secondary-diagonal coincidence, the
harmonic nesting theorem `R_μ(A_μ^(n)) ≅ A_μ^(n - 2)` for even `n ≥ 4`, iterated reduction along
the hierarchical chain, and the worked example `n = 8 → m = 6`, under standard Lean axioms.

## Main declarations

- `inSecondaryBand`, `inSecondaryBand_def`, `inSecondaryBand_iff`, `upperLeftRegion`,
  `lowerRightRegion`, `mem_upperLeftRegion_iff`, `mem_lowerRightRegion_iff`,
  `disjoint_regions_secondaryBand`, `not_inSecondaryBand_iff`: secondary diagonal band `B` and
  triangular regions `M^{up}` and `M^{down}` with pairwise disjointness and partition lemmas.
- `upperLeftEntry`, `lowerRightEntry`, `secondaryBandReduce`, `secondaryBandReduce_apply`,
  `secondaryBandReduceRaw`, `secondaryBandReduceRaw_apply`, `AdmitsSecondaryBandReduction`,
  `admitsSecondaryBandReduction_fundamentalHarmonic`,
  `secondaryBandReduce_val_eq_raw_of_admits`, `fundamentalHarmonic_upperLeft_val`,
  `upperLeftEntry_fundamentalHarmonic`, `fundamentalHarmonic_lowerRight_val`,
  `lowerRightEntry_fundamentalHarmonic`, `fundamentalHarmonic_secDiag_coincidence`: the reduction
  operator `R_μ`, unclamped reduction admissibility, entrywise agreement on `M^{up}` and
  `M^{down}` with `A_μ^(n - 2)`, and coincidence along the shared secondary diagonal.
- `secondaryBandReduce_fundamentalHarmonic`, `secondaryBandReduceRaw_fundamentalHarmonic`,
  `harmonic_nesting`, `isDihedralHarmonicMatrix_secondaryBandReduce_fundamentalHarmonic`,
  `secondaryBandReduce_row_bijective`, `fundamentalHarmonic_upperLeft_lowerRight_rev`,
  `not_upperLeft_lt_only_eight`: exact equality `R_μ(A_μ^(n)) = A_μ^(n - 2)`, matrix isomorphism,
  preservation of dihedral symmetry, reversal duality, and proof-sketch counterexample at `n = 8`.
- `iterSecondaryBandReduce`, `iterSecondaryBandReduce_fundamentalHarmonic`, `harmonicEight`,
  `harmonicEight_eq_fundamentalHarmonic`, `secondaryBandReduce_harmonicEight_eq_harmonicSix`:
  iterated reduction along the hierarchical chain and explicit verification for `n = 8 → m = 6`.

## Source correspondence

Formalizes Sections 3.2 and 3.3 (`arXiv:2506.16414v1`):
- Section 3.2, Eq. (1): `inSecondaryBand`, `upperLeftRegion`, `lowerRightRegion`,
  `disjoint_regions_secondaryBand`, `not_inSecondaryBand_iff`.
- Section 3.2, Eq. (2): `upperLeftEntry`, `lowerRightEntry`, `secondaryBandReduce`,
  `secondaryBandReduceRaw`, `AdmitsSecondaryBandReduction`,
  `admitsSecondaryBandReduction_fundamentalHarmonic`, `fundamentalHarmonic_secDiag_coincidence`.
- Section 3.3, Theorem (`thm:mu-nesting`): `secondaryBandReduce_fundamentalHarmonic`,
  `secondaryBandReduceRaw_fundamentalHarmonic`, `harmonic_nesting`,
  `isDihedralHarmonicMatrix_secondaryBandReduce_fundamentalHarmonic`,
  `secondaryBandReduce_row_bijective`, `fundamentalHarmonic_upperLeft_lowerRight_rev`,
  `not_upperLeft_lt_only_eight`.
- Section 3.3, Example `n = 8 → m = 6` and Hierarchical chain: `harmonicEight`,
  `secondaryBandReduce_harmonicEight_eq_harmonicSix`, `iterSecondaryBandReduce`,
  `iterSecondaryBandReduce_fundamentalHarmonic`.

## Formalization Notes

- Section 3.3, Proof sketch of Theorem (`thm:mu-nesting`), Step 2
  (`main.tex`, lines 450–452, `arXiv:2506.16414v1`) claims that in
  `M^{up}` each pair `(a, b)` with `a < b ≤ m` appears once and in `M^{down}` each `(a, b)` with
  `a > b ≤ m` appears once. For `n = 8` (`m = 6`), `(4, 1)` (`4 > 1`) occurs in `M^{up}` and
  `(3, 5)` (`3 < 5`) occurs in `M^{down}` (`not_upperLeft_lt_only_eight`); instead `M^{up}` and
  `M^{down}` carry mutually reversed pairs `(a, b) ↔ (b, a)` under `180°` symmetry
  (`fundamentalHarmonic_upperLeft_lowerRight_rev`).
-/

@[expose] public section

namespace Papers.arxiv_2506_16414

open Matrix

/-! ### Secondary band and triangular regions -/

section SecondaryBand

/-- Membership in the secondary diagonal band `B = {(i, j) | |i + j - (n + 1)| ≤ 1}`
(in `1`-based indexing) for `0`-based indices `i, j : Fin n`. -/
def inSecondaryBand (n : ℕ) (i j : Fin n) : Prop :=
  Int.natAbs ((i.val : ℤ) + (j.val : ℤ) + 1 - (n : ℤ)) ≤ 1

/-- Definitional unfolding of `inSecondaryBand`. -/
lemma inSecondaryBand_def (n : ℕ) (i j : Fin n) :
    inSecondaryBand n i j ↔ Int.natAbs ((i.val : ℤ) + (j.val : ℤ) + 1 - (n : ℤ)) ≤ 1 :=
  Iff.rfl

/-- Characterization of `inSecondaryBand`. -/
@[simp, grind =]
lemma inSecondaryBand_iff {n : ℕ} {i j : Fin n} :
    inSecondaryBand n i j ↔ Int.natAbs ((i.val : ℤ) + (j.val : ℤ) + 1 - (n : ℤ)) ≤ 1 :=
  Iff.rfl

/-- Upper-left triangular region `M^{up}` above the secondary band `B`, consisting of
`0`-based index pairs `(i, j)` with `i + j + 3 ≤ n` (i.e., `(i + 1) + (j + 1) ≤ n - 1`). -/
def upperLeftRegion (n : ℕ) : Set (Fin n × Fin n) :=
  { p | p.1.val + p.2.val + 3 ≤ n }

/-- Lower-right triangular region `M^{down}` below the secondary band `B`, consisting of
`0`-based index pairs `(i, j)` with `n + 1 ≤ i + j` (i.e., `n + 3 ≤ (i + 1) + (j + 1)`). -/
def lowerRightRegion (n : ℕ) : Set (Fin n × Fin n) :=
  { p | n + 1 ≤ p.1.val + p.2.val }

/-- Membership characterization for `upperLeftRegion n`. -/
@[simp, grind =]
lemma mem_upperLeftRegion_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ upperLeftRegion n ↔ p.1.val + p.2.val + 3 ≤ n :=
  Iff.rfl

/-- Membership characterization for `lowerRightRegion n`. -/
@[simp, grind =]
lemma mem_lowerRightRegion_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ lowerRightRegion n ↔ n + 1 ≤ p.1.val + p.2.val :=
  Iff.rfl

/-- The upper-left region, the lower-right region, and the secondary band are pairwise
disjoint. -/
theorem disjoint_regions_secondaryBand (n : ℕ) :
    Disjoint (upperLeftRegion n) (lowerRightRegion n) ∧
      Disjoint (upperLeftRegion n) { p : Fin n × Fin n | inSecondaryBand n p.1 p.2 } ∧
      Disjoint (lowerRightRegion n) { p : Fin n × Fin n | inSecondaryBand n p.1 p.2 } := by
  refine ⟨Set.disjoint_left.mpr fun p h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun p h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun p h1 h2 ↦ ?_⟩
  · rw [mem_upperLeftRegion_iff] at h1
    rw [mem_lowerRightRegion_iff] at h2
    omega
  · rw [mem_upperLeftRegion_iff] at h1
    rw [Set.mem_ofPred_eq, inSecondaryBand_iff] at h2
    omega
  · rw [mem_lowerRightRegion_iff] at h1
    rw [Set.mem_ofPred_eq, inSecondaryBand_iff] at h2
    omega

/-- An index pair `(i, j)` lies outside the secondary band `B` if and only if
it belongs to `upperLeftRegion n` or `lowerRightRegion n`. -/
theorem not_inSecondaryBand_iff {n : ℕ} (i j : Fin n) :
    ¬ inSecondaryBand n i j ↔
      (i, j) ∈ upperLeftRegion n ∨ (i, j) ∈ lowerRightRegion n := by
  rw [inSecondaryBand_iff, mem_upperLeftRegion_iff, mem_lowerRightRegion_iff]
  dsimp only
  omega

end SecondaryBand

/-! ### Reduction operator `R_μ` and shared secondary-diagonal coincidence -/

section ReductionOperator

/-- Entry `(i, j)` extracted from the upper-left triangular region `M^{up}` of an `n × n`
matrix `M`, taking `⟨0, _⟩` if the entry value is at least `n - 2`. -/
def upperLeftEntry {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (i j : Fin (n - 2)) : Fin (n - 2) :=
  let v := M ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩
  if h : v.val < n - 2 then ⟨v.val, h⟩ else ⟨0, by have := i.isLt; omega⟩

/-- Entry `(i, j)` extracted from the lower-right triangular region `M^{down}` (shifted by
`+2` in both row and column indices) of an `n × n` matrix `M`, taking `⟨0, _⟩` if the entry
value is at least `n - 2`. -/
def lowerRightEntry {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (i j : Fin (n - 2)) : Fin (n - 2) :=
  let v := M ⟨i.val + 2, by have := i.isLt; omega⟩ ⟨j.val + 2, by have := j.isLt; omega⟩
  if h : v.val < n - 2 then ⟨v.val, h⟩ else ⟨0, by have := i.isLt; omega⟩

/-- Secondary-band elimination operator `R_μ`, reducing an `n × n` matrix `M` to an
`(n - 2) × (n - 2)` matrix by merging `upperLeftEntry M` (`i + j + 3 ≤ n`) and
`lowerRightEntry M` (`n - 2 ≤ i + j`) along their shared secondary diagonal. -/
def secondaryBandReduce {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    Matrix (Fin (n - 2)) (Fin (n - 2)) (Fin (n - 2)) :=
  Matrix.of fun i j ↦
    if i.val + j.val + 3 ≤ n then upperLeftEntry M i j else lowerRightEntry M i j

/-- Entrywise evaluation of `secondaryBandReduce M`. -/
@[simp]
lemma secondaryBandReduce_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (i j : Fin (n - 2)) :
    secondaryBandReduce M i j =
      if i.val + j.val + 3 ≤ n then upperLeftEntry M i j else lowerRightEntry M i j :=
  rfl

private def signedCyclePos (x : ℕ) : ℤ :=
  if x = 0 then 0
  else if x % 2 = 1 then (((x + 1) / 2 : ℕ) : ℤ)
  else -((x / 2 : ℕ) : ℤ)

private def harmonicValFromSignedSum (s : ℤ) : ℕ :=
  if s = 0 then 0
  else if 0 < s then 2 * s.natAbs - 1
  else 2 * s.natAbs

private lemma cycleEquiv_val_int {N : ℕ} (hN : Even N) (z : Fin N) :
    ((cycleEquiv N hN z).val : ℤ) =
      if 0 ≤ signedCyclePos z.val then signedCyclePos z.val
      else (N : ℤ) + signedCyclePos z.val := by
  have hN2 : N % 2 = 0 := Nat.even_iff.mp hN
  have hz : z.val < N := z.isLt
  rw [cycleEquiv_val]
  dsimp [signedCyclePos]
  split_ifs <;> omega

private lemma signedCyclePos_add_bounds {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    {r c : ℕ} (hrc : r + c + 3 ≤ n) :
    -(((n / 2 - 2 : ℕ) : ℤ)) ≤ signedCyclePos r + signedCyclePos c ∧
      signedCyclePos r + signedCyclePos c ≤ ((n / 2 - 1 : ℕ) : ℤ) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  dsimp [signedCyclePos]
  split_ifs <;> omega

private lemma fundamentalHarmonic_val_eq_signedSum {N : ℕ} (hN : Even N) (hN2 : 2 ≤ N)
    (x y : Fin N)
    (hs_lo : -(((N / 2 - 1 : ℕ) : ℤ)) ≤ signedCyclePos x.val + signedCyclePos y.val)
    (hs_hi : signedCyclePos x.val + signedCyclePos y.val ≤ ((N / 2 : ℕ) : ℤ)) :
    (fundamentalHarmonic N hN x y).val =
      harmonicValFromSignedSum (signedCyclePos x.val + signedCyclePos y.val) := by
  have hNmod : N % 2 = 0 := Nat.even_iff.mp hN
  let u : ℕ := (cycleEquiv N hN x).val
  let v : ℕ := (cycleEquiv N hN y).val
  have hu : u < N := (cycleEquiv N hN x).isLt
  have hv : v < N := (cycleEquiv N hN y).isLt
  let s : ℤ := signedCyclePos x.val + signedCyclePos y.val
  have huv_cases :
      (u : ℤ) + (v : ℤ) = s ∨
        (u : ℤ) + (v : ℤ) = (N : ℤ) + s ∨
        (u : ℤ) + (v : ℤ) = 2 * (N : ℤ) + s := by
    dsimp [u, v, s]
    rw [cycleEquiv_val_int hN x, cycleEquiv_val_int hN y]
    split_ifs <;> omega
  change ((cycleEquiv N hN).symm ⟨(u + v) % N, Nat.mod_lt _ x.pos⟩).val =
    harmonicValFromSignedSum s
  rw [cycleEquiv_symm_val]
  by_cases hs0 : s = 0
  · have hmod : (u + v) % N = 0 := by
      rcases huv_cases with h | h | h
      · have huv0 : u + v = 0 := by omega
        rw [huv0, Nat.zero_mod]
      · have huv1 : u + v = N := by omega
        rw [huv1, Nat.mod_self]
      · have huv2 : u + v = N + N := by omega
        rw [huv2, Nat.add_mod_left, Nat.mod_self]
    simp [hmod, harmonicValFromSignedSum, hs0]
  · by_cases hspos : 0 < s
    · let k : ℕ := s.natAbs
      have hk1 : 1 ≤ k := by omega
      have hk_half : k ≤ N / 2 := by omega
      have hk_lt : k < N := by omega
      have hmod : (u + v) % N = k := by
        rcases huv_cases with h | h | h
        · have huv0 : u + v = k := by omega
          rw [huv0, Nat.mod_eq_of_lt hk_lt]
        · have huv1 : u + v = N + k := by omega
          rw [huv1, Nat.add_mod_left, Nat.mod_eq_of_lt hk_lt]
        · have huv2 : u + v = N + (N + k) := by omega
          rw [huv2, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt hk_lt]
      have hk_ne : k ≠ 0 := by omega
      simp [hmod, hk_ne, hk_half, harmonicValFromSignedSum, hs0, hspos, k]
    · let k : ℕ := s.natAbs
      have hk1 : 1 ≤ k := by omega
      have hk_half : k ≤ N / 2 - 1 := by omega
      have hk_lt : k < N := by omega
      have hsub_ne : N - k ≠ 0 := by omega
      have hsub_gt : ¬ (N - k ≤ N / 2) := by omega
      have hsub_lt : N - k < N := by omega
      have hmod : (u + v) % N = N - k := by
        rcases huv_cases with h | h | h
        · exfalso; omega
        · have huv1 : u + v = N - k := by omega
          rw [huv1, Nat.mod_eq_of_lt hsub_lt]
        · have huv2 : u + v = N + (N - k) := by omega
          rw [huv2, Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]
      simp only [hmod, ite_eq_right hsub_ne, ite_eq_right hsub_gt,
        harmonicValFromSignedSum, ite_eq_right hs0, ite_eq_right hspos]
      change 2 * (N - (N - k)) = 2 * k
      omega

lemma even_sub_two_of_even {n : ℕ} (hn : Even n) : Even (n - 2) := by
  obtain ⟨k, rfl⟩ := hn
  cases k with
  | zero => decide
  | succ k => exact ⟨k, by omega⟩

/-- On the upper-left triangular region `i + j + 3 ≤ n`, the entries of
`fundamentalHarmonic n hn` agree with those of `fundamentalHarmonic (n - 2)`. -/
theorem fundamentalHarmonic_upperLeft_val {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (i j : Fin (n - 2)) (hij : i.val + j.val + 3 ≤ n) :
    (fundamentalHarmonic n hn ⟨i.val, by have := i.isLt; omega⟩
      ⟨j.val, by have := j.isLt; omega⟩).val =
      (fundamentalHarmonic (n - 2) (even_sub_two_of_even hn) i j).val := by
  have hb := signedCyclePos_add_bounds hn hn4 hij
  have hb1 : -(((n / 2 - 1 : ℕ) : ℤ)) ≤ signedCyclePos i.val + signedCyclePos j.val := by
    omega
  have hb2 : signedCyclePos i.val + signedCyclePos j.val ≤ ((n / 2 : ℕ) : ℤ) := by
    omega
  have h1 := fundamentalHarmonic_val_eq_signedSum hn (by omega)
    ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ hb1 hb2
  have hb3 : -((((n - 2) / 2 - 1 : ℕ) : ℤ)) ≤ signedCyclePos i.val + signedCyclePos j.val := by
    omega
  have hb4 : signedCyclePos i.val + signedCyclePos j.val ≤ (((n - 2) / 2 : ℕ) : ℤ) := by
    omega
  have h2 := fundamentalHarmonic_val_eq_signedSum (even_sub_two_of_even hn) (by omega) i j hb3 hb4
  exact h1.trans h2.symm

/-- For even `n ≥ 4` and `i + j + 3 ≤ n`, `upperLeftEntry (fundamentalHarmonic n hn) i j`
equals `fundamentalHarmonic (n - 2) _ i j`. -/
lemma upperLeftEntry_fundamentalHarmonic {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (i j : Fin (n - 2)) (hij : i.val + j.val + 3 ≤ n) :
    upperLeftEntry (fundamentalHarmonic n hn) i j =
      fundamentalHarmonic (n - 2) (even_sub_two_of_even hn) i j := by
  have hval := fundamentalHarmonic_upperLeft_val hn hn4 i j hij
  have hlt : (fundamentalHarmonic n hn ⟨i.val, by have := i.isLt; omega⟩
      ⟨j.val, by have := j.isLt; omega⟩).val < n - 2 := by
    rw [hval]
    exact (fundamentalHarmonic (n - 2) (even_sub_two_of_even hn) i j).isLt
  ext
  dsimp [upperLeftEntry]
  rw [dite_eq_left hlt]
  exact hval

/-- On the lower-right region `n - 3 ≤ i + j` (covering `M^{down}` and the shared secondary
diagonal), the shifted entries of `fundamentalHarmonic n hn` agree with those of
`fundamentalHarmonic (n - 2)`. -/
theorem fundamentalHarmonic_lowerRight_val {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (i j : Fin (n - 2)) (hij : n - 3 ≤ i.val + j.val) :
    (fundamentalHarmonic n hn ⟨i.val + 2, by have := i.isLt; omega⟩
      ⟨j.val + 2, by have := j.isLt; omega⟩).val =
      (fundamentalHarmonic (n - 2) (even_sub_two_of_even hn) i j).val := by
  have hn_sub : Even (n - 2) := even_sub_two_of_even hn
  have hi : i.val < n - 2 := i.isLt
  have hj : j.val < n - 2 := j.isLt
  have hrev_sub :
      fundamentalHarmonic (n - 2) hn_sub i j =
        fundamentalHarmonic (n - 2) hn_sub (Fin.rev j) (Fin.rev i) :=
    (isDihedralHarmonicMatrix_fundamentalHarmonic hn_sub).apply_rev_diag i j
  have hrev_up : (Fin.rev j).val + (Fin.rev i).val + 3 ≤ n := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  have hup := fundamentalHarmonic_upperLeft_val hn hn4 (Fin.rev j) (Fin.rev i) hrev_up
  let i' : Fin n := ⟨(Fin.rev i).val, by have := (Fin.rev i).isLt; omega⟩
  let j' : Fin n := ⟨(Fin.rev j).val, by have := (Fin.rev j).isLt; omega⟩
  have hrev_n :
      fundamentalHarmonic n hn j' i' =
        fundamentalHarmonic n hn (Fin.rev i') (Fin.rev j') :=
    (isDihedralHarmonicMatrix_fundamentalHarmonic hn).apply_rev_diag j' i'
  have hi'val : i'.val = n - 2 - (i.val + 1) := Fin.val_rev i
  have hj'val : j'.val = n - 2 - (j.val + 1) := Fin.val_rev j
  have hi'_eq : Fin.rev i' = ⟨i.val + 2, by omega⟩ := by
    ext
    rw [Fin.val_rev]
    change n - (i'.val + 1) = i.val + 2
    rw [hi'val]
    omega
  have hj'_eq : Fin.rev j' = ⟨j.val + 2, by omega⟩ := by
    ext
    rw [Fin.val_rev]
    change n - (j'.val + 1) = j.val + 2
    rw [hj'val]
    omega
  have h3 :
      (fundamentalHarmonic n hn j' i').val =
        (fundamentalHarmonic n hn ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩).val := by
    rw [hrev_n, hi'_eq, hj'_eq]
  exact h3.symm.trans (hup.trans (congrArg Fin.val hrev_sub).symm)

/-- For even `n ≥ 4` and `n - 3 ≤ i + j`, `lowerRightEntry (fundamentalHarmonic n hn) i j`
equals `fundamentalHarmonic (n - 2) _ i j`. -/
lemma lowerRightEntry_fundamentalHarmonic {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (i j : Fin (n - 2)) (hij : n - 3 ≤ i.val + j.val) :
    lowerRightEntry (fundamentalHarmonic n hn) i j =
      fundamentalHarmonic (n - 2) (even_sub_two_of_even hn) i j := by
  have hval := fundamentalHarmonic_lowerRight_val hn hn4 i j hij
  have hlt : (fundamentalHarmonic n hn ⟨i.val + 2, by have := i.isLt; omega⟩
      ⟨j.val + 2, by have := j.isLt; omega⟩).val < n - 2 := by
    rw [hval]
    exact (fundamentalHarmonic (n - 2) (even_sub_two_of_even hn) i j).isLt
  ext
  dsimp [lowerRightEntry]
  rw [dite_eq_left hlt]
  exact hval

/-- Shared secondary-diagonal coincidence: along `i + j + 3 = n` (i.e., `i + j + 1 = n - 2`),
`upperLeftEntry` and `lowerRightEntry` of `fundamentalHarmonic n hn` agree. -/
theorem fundamentalHarmonic_secDiag_coincidence {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (i j : Fin (n - 2)) (hdiag : i.val + j.val + 3 = n) :
    upperLeftEntry (fundamentalHarmonic n hn) i j =
      lowerRightEntry (fundamentalHarmonic n hn) i j := by
  rw [upperLeftEntry_fundamentalHarmonic hn hn4 i j (by omega),
    lowerRightEntry_fundamentalHarmonic hn hn4 i j (by omega)]

/-- Unclamped secondary-band reduction `secondaryBandReduceRaw M`, merging the literal
`Fin n`-valued entries of `M` on `upperLeftRegion n` (`i + j + 3 ≤ n`) and `lowerRightRegion n`
(`n - 2 ≤ i + j`) without clamping entries `≥ n - 2`. -/
def secondaryBandReduceRaw {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    Matrix (Fin (n - 2)) (Fin (n - 2)) (Fin n) :=
  Matrix.of fun i j ↦
    if i.val + j.val + 3 ≤ n then
      M ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩
    else
      M ⟨i.val + 2, by have := i.isLt; omega⟩ ⟨j.val + 2, by have := j.isLt; omega⟩

/-- Entrywise evaluation of `secondaryBandReduceRaw M`. -/
@[simp]
lemma secondaryBandReduceRaw_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (i j : Fin (n - 2)) :
    secondaryBandReduceRaw M i j =
      if i.val + j.val + 3 ≤ n then
        M ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩
      else
        M ⟨i.val + 2, by have := i.isLt; omega⟩ ⟨j.val + 2, by have := j.isLt; omega⟩ :=
  rfl

/-- A matrix `M : Matrix (Fin n) (Fin n) (Fin n)` admits exact secondary-band reduction if
every entry outside `inSecondaryBand n` lies strictly below `n - 2` and the unmodified entries of
`M^{up}` and `M^{down}` coincide along the shared secondary diagonal `i + j + 3 = n`. -/
def AdmitsSecondaryBandReduction {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  (∀ i j : Fin n, ¬ inSecondaryBand n i j → (M i j).val < n - 2) ∧
    ∀ i j : Fin (n - 2), i.val + j.val + 3 = n →
      M ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ =
        M ⟨i.val + 2, by have := i.isLt; omega⟩ ⟨j.val + 2, by have := j.isLt; omega⟩

/-- Definitional unfolding of `AdmitsSecondaryBandReduction`. -/
lemma admitsSecondaryBandReduction_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    AdmitsSecondaryBandReduction M ↔
      (∀ i j : Fin n, ¬ inSecondaryBand n i j → (M i j).val < n - 2) ∧
        ∀ i j : Fin (n - 2), i.val + j.val + 3 = n →
          M ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ =
            M ⟨i.val + 2, by have := i.isLt; omega⟩ ⟨j.val + 2, by have := j.isLt; omega⟩ :=
  Iff.rfl

/-- Characterization of `AdmitsSecondaryBandReduction`. -/
@[simp, grind =]
lemma admitsSecondaryBandReduction_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin n)} :
    AdmitsSecondaryBandReduction M ↔
      (∀ i j : Fin n, ¬ inSecondaryBand n i j → (M i j).val < n - 2) ∧
        ∀ i j : Fin (n - 2), i.val + j.val + 3 = n →
          M ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ =
            M ⟨i.val + 2, by have := i.isLt; omega⟩ ⟨j.val + 2, by have := j.isLt; omega⟩ :=
  Iff.rfl

/-- For every even `n ≥ 4`, `fundamentalHarmonic n hn` admits exact unclamped secondary-band
reduction: every entry outside `inSecondaryBand n` is strictly less than `n - 2`, and the
unclamped `M^{up}` and `M^{down}` entries coincide along `i + j + 3 = n`. -/
theorem admitsSecondaryBandReduction_fundamentalHarmonic {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    AdmitsSecondaryBandReduction (fundamentalHarmonic n hn) := by
  refine ⟨fun i j hnot ↦ ?_, fun i j hdiag ↦ ?_⟩
  · have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    rcases (not_inSecondaryBand_iff i j).mp hnot with hup | hlo
    · rw [mem_upperLeftRegion_iff] at hup
      dsimp only at hup
      let i' : Fin (n - 2) := ⟨i.val, by omega⟩
      let j' : Fin (n - 2) := ⟨j.val, by omega⟩
      have hval := fundamentalHarmonic_upperLeft_val hn hn4 i' j' hup
      change (fundamentalHarmonic n hn ⟨i'.val, _⟩ ⟨j'.val, _⟩).val < n - 2
      rw [hval]
      exact (fundamentalHarmonic (n - 2) (even_sub_two_of_even hn) i' j').isLt
    · rw [mem_lowerRightRegion_iff] at hlo
      dsimp only at hlo
      let i' : Fin (n - 2) := ⟨i.val - 2, by omega⟩
      let j' : Fin (n - 2) := ⟨j.val - 2, by omega⟩
      have hij' : n - 3 ≤ i'.val + j'.val := by
        change n - 3 ≤ (i.val - 2) + (j.val - 2)
        omega
      have hval := fundamentalHarmonic_lowerRight_val hn hn4 i' j' hij'
      have hi_eq : (⟨i'.val + 2, by have := i'.isLt; omega⟩ : Fin n) = i := by
        ext; change (i.val - 2) + 2 = i.val; omega
      have hj_eq : (⟨j'.val + 2, by have := j'.isLt; omega⟩ : Fin n) = j := by
        ext; change (j.val - 2) + 2 = j.val; omega
      rw [hi_eq, hj_eq] at hval
      rw [hval]
      exact (fundamentalHarmonic (n - 2) (even_sub_two_of_even hn) i' j').isLt
  · apply Fin.ext
    rw [fundamentalHarmonic_upperLeft_val hn hn4 i j (by omega),
      fundamentalHarmonic_lowerRight_val hn hn4 i j (by omega)]

/-- Whenever `AdmitsSecondaryBandReduction M` holds, `secondaryBandReduce M` agrees entrywise
in value with the unclamped `secondaryBandReduceRaw M`, never invoking the fallback `0`. -/
theorem secondaryBandReduce_val_eq_raw_of_admits {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : AdmitsSecondaryBandReduction M)
    (i j : Fin (n - 2)) :
    (secondaryBandReduce M i j).val = (secondaryBandReduceRaw M i j).val := by
  have hi : i.val < n - 2 := i.isLt
  have hj : j.val < n - 2 := j.isLt
  rw [secondaryBandReduce_apply, secondaryBandReduceRaw_apply]
  split_ifs with h
  · have hnot : ¬ inSecondaryBand n ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ :=
      (not_inSecondaryBand_iff _ _).mpr (Or.inl h)
    have hlt : (M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).val < n - 2 := hM.1 _ _ hnot
    dsimp [upperLeftEntry]
    rw [dite_eq_left hlt]
  · have hlo :
        (⟨i.val + 2, by omega⟩, ⟨j.val + 2, by omega⟩) ∈ lowerRightRegion n := by
      rw [mem_lowerRightRegion_iff]
      change n + 1 ≤ (i.val + 2) + (j.val + 2)
      omega
    have hnot : ¬ inSecondaryBand n ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ :=
      (not_inSecondaryBand_iff _ _).mpr (Or.inr hlo)
    have hlt : (M ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩).val < n - 2 := hM.1 _ _ hnot
    dsimp [lowerRightEntry]
    rw [dite_eq_left hlt]

end ReductionOperator

/-! ### Harmonic nesting theorem, hierarchical chain, and `n = 8 → m = 6` example -/

section NestingTheorem

/-- Exact nesting identity: for every even `n ≥ 4`, applying `secondaryBandReduce` to
`fundamentalHarmonic n hn` produces `fundamentalHarmonic (n - 2)`. -/
theorem secondaryBandReduce_fundamentalHarmonic {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    secondaryBandReduce (fundamentalHarmonic n hn) =
      fundamentalHarmonic (n - 2) (even_sub_two_of_even hn) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [secondaryBandReduce_apply]
  split_ifs with h
  · exact upperLeftEntry_fundamentalHarmonic hn hn4 i j h
  · exact lowerRightEntry_fundamentalHarmonic hn hn4 i j (by omega)

/-- Unclamped nesting identity: for every even `n ≥ 4`, the raw entries of
`secondaryBandReduceRaw (fundamentalHarmonic n hn)` agree with `fundamentalHarmonic (n - 2)`. -/
theorem secondaryBandReduceRaw_fundamentalHarmonic {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (i j : Fin (n - 2)) :
    (secondaryBandReduceRaw (fundamentalHarmonic n hn) i j).val =
      (fundamentalHarmonic (n - 2) (even_sub_two_of_even hn) i j).val := by
  rw [← secondaryBandReduce_val_eq_raw_of_admits
    (admitsSecondaryBandReduction_fundamentalHarmonic hn hn4) i j,
    secondaryBandReduce_fundamentalHarmonic hn hn4]

/-- Harmonic nesting theorem: for every even `n ≥ 4`,
`secondaryBandReduce (fundamentalHarmonic n hn)` is isomorphic to `fundamentalHarmonic (n - 2)`. -/
theorem harmonic_nesting {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    MatrixIso (secondaryBandReduce (fundamentalHarmonic n hn))
      (fundamentalHarmonic (n - 2) (even_sub_two_of_even hn)) := by
  rw [secondaryBandReduce_fundamentalHarmonic hn hn4]
  exact MatrixIso.refl _

/-- For every even `n ≥ 4`, `secondaryBandReduce (fundamentalHarmonic n hn)` is a dihedral
harmonic matrix of order `n - 2`. -/
theorem isDihedralHarmonicMatrix_secondaryBandReduce_fundamentalHarmonic
    {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    IsDihedralHarmonicMatrix (secondaryBandReduce (fundamentalHarmonic n hn)) := by
  rw [secondaryBandReduce_fundamentalHarmonic hn hn4]
  exact isDihedralHarmonicMatrix_fundamentalHarmonic (even_sub_two_of_even hn)

/-- For every even `n ≥ 4`, `secondaryBandReduce (fundamentalHarmonic n hn)` is a harmonic
matrix of order `n - 2`. -/
theorem isHarmonicMatrix_secondaryBandReduce_fundamentalHarmonic
    {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    IsHarmonicMatrix (secondaryBandReduce (fundamentalHarmonic n hn)) :=
  (isDihedralHarmonicMatrix_secondaryBandReduce_fundamentalHarmonic hn hn4).isHarmonicMatrix

/-- Iterated secondary-band reduction `R_μ^k`, reducing a matrix of order `m + 2 * k` down to
order `m` in `k` steps. -/
def iterSecondaryBandReduce (m : ℕ) :
    (k : ℕ) → Matrix (Fin (m + 2 * k)) (Fin (m + 2 * k)) (Fin (m + 2 * k)) →
      Matrix (Fin m) (Fin m) (Fin m)
  | 0, M => M
  | k + 1, M =>
    have heq : m + 2 * (k + 1) - 2 = m + 2 * k := by omega
    iterSecondaryBandReduce m k (heq ▸ secondaryBandReduce M)

private lemma fundamentalHarmonic_cast {a b : ℕ} (h : a = b) (ha : Even a) :
    (h ▸ fundamentalHarmonic a ha) = fundamentalHarmonic b (h ▸ ha) := by
  subst h
  rfl

/-- Hierarchical chain: iterating `secondaryBandReduce` `k` times on
`fundamentalHarmonic (m + 2 * k)` yields `fundamentalHarmonic m` for every even `m ≥ 2`. -/
theorem iterSecondaryBandReduce_fundamentalHarmonic {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m)
    (k : ℕ) (hmk : Even (m + 2 * k)) :
    iterSecondaryBandReduce m k (fundamentalHarmonic (m + 2 * k) hmk) =
      fundamentalHarmonic m hm := by
  induction k with
  | zero =>
    change fundamentalHarmonic (m + 2 * 0) hmk = fundamentalHarmonic m hm
    exact fundamentalHarmonic_cast (by omega) hmk
  | succ k ih =>
    have hk_even : Even (m + 2 * k) := Even.add hm (even_two_mul k)
    have h4 : 4 ≤ m + 2 * (k + 1) := by omega
    have heq : m + 2 * (k + 1) - 2 = m + 2 * k := by omega
    change iterSecondaryBandReduce m k
      (heq ▸ secondaryBandReduce (fundamentalHarmonic (m + 2 * (k + 1)) hmk)) =
      fundamentalHarmonic m hm
    rw [secondaryBandReduce_fundamentalHarmonic hmk h4, fundamentalHarmonic_cast heq]
    exact ih hk_even

/-- Iterated reduction along the hierarchical chain down to the base order `m = 2`. -/
theorem iterSecondaryBandReduce_fundamentalHarmonic_two (k : ℕ) (hk : Even (2 + 2 * k)) :
    iterSecondaryBandReduce 2 k (fundamentalHarmonic (2 + 2 * k) hk) =
      fundamentalHarmonic 2 (by decide) :=
  iterSecondaryBandReduce_fundamentalHarmonic (by decide) (by omega) k hk

/-- Iterated secondary-band reduction preserves matrix isomorphism to `fundamentalHarmonic m`. -/
theorem matrixIso_iterSecondaryBandReduce_fundamentalHarmonic {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m)
    (k : ℕ) (hmk : Even (m + 2 * k)) :
    MatrixIso (iterSecondaryBandReduce m k (fundamentalHarmonic (m + 2 * k) hmk))
      (fundamentalHarmonic m hm) := by
  rw [iterSecondaryBandReduce_fundamentalHarmonic hm hm2 k hmk]
  exact MatrixIso.refl _

/-- The canonical dihedral harmonic matrix of order `8` (`0`-indexed). -/
def harmonicEight : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 3, 0, 5, 2, 7, 4, 6],
    ![2, 0, 4, 1, 6, 3, 7, 5],
    ![3, 5, 1, 7, 0, 6, 2, 4],
    ![4, 2, 6, 0, 7, 1, 5, 3],
    ![5, 7, 3, 6, 1, 4, 0, 2],
    ![6, 4, 7, 2, 5, 0, 3, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

/-- `harmonicEight` equals `fundamentalHarmonic 8`. -/
theorem harmonicEight_eq_fundamentalHarmonic :
    harmonicEight = fundamentalHarmonic 8 (by decide) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- `harmonicEight` is a dihedral harmonic matrix. -/
theorem isDihedralHarmonicMatrix_harmonicEight : IsDihedralHarmonicMatrix harmonicEight := by
  rw [harmonicEight_eq_fundamentalHarmonic]
  exact isDihedralHarmonicMatrix_fundamentalHarmonic (by decide)

/-- Worked example `n = 8 → m = 6`: applying `secondaryBandReduce` to `harmonicEight` yields
`harmonicSix`. -/
theorem secondaryBandReduce_harmonicEight_eq_harmonicSix :
    secondaryBandReduce harmonicEight = harmonicSix := by
  rw [harmonicEight_eq_fundamentalHarmonic, harmonicSix_eq_fundamentalHarmonic]
  exact secondaryBandReduce_fundamentalHarmonic (by decide) (by omega)

/-- Worked example `n = 8 → m = 6` up to matrix isomorphism. -/
theorem matrixIso_secondaryBandReduce_harmonicEight_harmonicSix :
    MatrixIso (secondaryBandReduce harmonicEight) harmonicSix := by
  rw [secondaryBandReduce_harmonicEight_eq_harmonicSix]
  exact MatrixIso.refl _

/-- Every row of `secondaryBandReduce (fundamentalHarmonic n hn)` is a bijection on
`Fin (n - 2)`. -/
theorem secondaryBandReduce_row_bijective {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (i : Fin (n - 2)) :
    Function.Bijective (secondaryBandReduce (fundamentalHarmonic n hn) i) :=
  (isHarmonicMatrix_secondaryBandReduce_fundamentalHarmonic hn hn4).1 i

/-- Reversal duality between `M^{up}` and `M^{down}`: every consecutive transition `(a, b)` in
`upperLeftEntry (fundamentalHarmonic n hn)` has its reverse `(b, a)` in
`lowerRightEntry (fundamentalHarmonic n hn)` by central `180°` symmetry. -/
theorem fundamentalHarmonic_upperLeft_lowerRight_rev {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (i : Fin (n - 2)) (j : Fin (n - 3))
    (hij : i.val + (transitionRight j).val + 3 ≤ n) :
    lowerRightEntry (fundamentalHarmonic n hn) (Fin.rev i)
      (Fin.rev ⟨(transitionRight j).val, by have := (transitionRight j).isLt; omega⟩) =
      upperLeftEntry (fundamentalHarmonic n hn) i
        ⟨(transitionRight j).val, by have := (transitionRight j).isLt; omega⟩ ∧
    lowerRightEntry (fundamentalHarmonic n hn) (Fin.rev i)
      (Fin.rev ⟨(transitionLeft j).val, by have := (transitionLeft j).isLt; omega⟩) =
      upperLeftEntry (fundamentalHarmonic n hn) i
        ⟨(transitionLeft j).val, by have := (transitionLeft j).isLt; omega⟩ := by
  let jR : Fin (n - 2) := ⟨(transitionRight j).val, by have := (transitionRight j).isLt; omega⟩
  let jL : Fin (n - 2) := ⟨(transitionLeft j).val, by have := (transitionLeft j).isLt; omega⟩
  have hi : i.val < n - 2 := i.isLt
  have hj : j.val < n - 3 := j.isLt
  have hjR : jR.val = j.val + 1 := transitionRight_val j
  have hjL : jL.val = j.val := transitionLeft_val j
  have hij_nat : i.val + (j.val + 1) + 3 ≤ n := by
    have htr : (transitionRight j).val = j.val + 1 := transitionRight_val j
    omega
  have h1 : n - 3 ≤ (Fin.rev i).val + (Fin.rev jR).val := by
    rw [Fin.val_rev, Fin.val_rev, hjR]
    omega
  have h2 : n - 3 ≤ (Fin.rev i).val + (Fin.rev jL).val := by
    rw [Fin.val_rev, Fin.val_rev, hjL]
    omega
  have hijR : i.val + jR.val + 3 ≤ n := hij
  have hijL : i.val + jL.val + 3 ≤ n := by
    rw [hjL]
    omega
  rw [lowerRightEntry_fundamentalHarmonic hn hn4 (Fin.rev i) (Fin.rev jR) h1,
    upperLeftEntry_fundamentalHarmonic hn hn4 i jR hijR,
    lowerRightEntry_fundamentalHarmonic hn hn4 (Fin.rev i) (Fin.rev jL) h2,
    upperLeftEntry_fundamentalHarmonic hn hn4 i jL hijL]
  exact ⟨(isDihedralHarmonicMatrix_fundamentalHarmonic (even_sub_two_of_even hn)).apply_rev_both
      i jR,
    (isDihedralHarmonicMatrix_fundamentalHarmonic (even_sub_two_of_even hn)).apply_rev_both
      i jL⟩

/-- In `harmonicEight` (`n = 8, m = 6`), the upper-left region `M^{up}` contains decreasing
consecutive transitions (`(3, 0)` at `(1, 1) → (1, 2)`, i.e., `4 → 1` in `1`-based indexing)
and the lower-right region `M^{down}` contains increasing consecutive transitions (`(2, 4)` at
`(3, 6) → (3, 7)`, i.e., `3 → 5` in `1`-based indexing). -/
theorem not_upperLeft_lt_only_eight :
    (upperLeftEntry harmonicEight ⟨1, by omega⟩ ⟨1, by omega⟩ = ⟨3, by omega⟩ ∧
      upperLeftEntry harmonicEight ⟨1, by omega⟩ ⟨2, by omega⟩ = ⟨0, by omega⟩) ∧
    (lowerRightEntry harmonicEight ⟨1, by omega⟩ ⟨4, by omega⟩ = ⟨2, by omega⟩ ∧
      lowerRightEntry harmonicEight ⟨1, by omega⟩ ⟨5, by omega⟩ = ⟨4, by omega⟩) := by
  decide

end NestingTheorem

end Papers.arxiv_2506_16414
