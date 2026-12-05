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

public import Papers.arxiv_2506_16414.HarmonicMatrix
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Permutator Construction of Fundamental Harmonic Matrices

Constructive realization of fundamental harmonic matrices of arbitrary even order `n` via the
oscillating permutator `β_π`, cycle conjugation to `finRotate n`, dihedral symmetry, iterative
permutator generation, and small-order verifications, formalized under standard Lean axioms.

## Main declarations

- `rhoDisp`, `rhoDisp_def`, `betaPerm`, `betaPerm_val`, `betaPermMatrix`,
  `betaPermMatrix_apply`, `betaPermMatrix_apply_eq_rhoDisp`, `secondaryIdentityMatrix`,
  `secondaryIdentityMatrix_apply`: the displacement function `ρ`, the permutator `β_π` with its
  permutation matrix, and the secondary identity `I^*`.
- `cycleEquiv`, `cycleEquiv_val`, `cycleEquiv_symm_val`, `cycleEquiv_betaPerm`,
  `betaPerm_eq_permCongr`, `orderOf_betaPerm`, `betaPerm_pow_half`, `betaPermMatrix_pow_half`:
  conjugation of `β_π` to `finRotate n`, order `n` for `n ≥ 2`, and `β_π^(n / 2) = I^*`.
- `fundamentalHarmonicRaw`, `invertedBandPerm`, `invertedBandMatrix`, `fundamentalHarmonicNat`,
  `cycleEquiv_fundamentalHarmonicNat`, `fundamentalHarmonic`, `fundamentalHarmonic_val`,
  `cycleEquiv_fundamentalHarmonic`: algebraic construction of `A_{μf}` and `A_μ = A_{μf} · M`
  and its closed-form `cycleEquiv` addition law.
- `isDihedralHarmonicMatrix_fundamentalHarmonic`, `isSymmetricHarmonicMatrix_fundamentalHarmonic`,
  `isHarmonicMatrix_fundamentalHarmonic`, `exists_isHarmonicMatrix_of_even`: full dihedral
  symmetry and existence of harmonic matrices for every even order `n` (repaired Theorem 1).
- `harmonicFour_eq_fundamentalHarmonic`, `harmonicSix_eq_fundamentalHarmonic`,
  `iterPermMatrix`, `iterPermMatrix_apply`, `iterPermMatrix_eq_vecMul`,
  `matrixIso_iterPermMatrix_betaPerm`, `appendixA_rhoDisp_four`, `appendixA_betaPermMatrix_four`,
  `appendixB_fundamentalHarmonicNat_four`, `appendixB_transpose_mul_ne`: equivalence with
  `harmonicFour`/`harmonicSix`, iterative row-vector generation, and Appendices A–B.2.

## Source correspondence

Formalizes Section 2, the repaired Theorem 1 of Section 1.5, the iterative permutator remark in
Section 4.2.1, and Appendices A–B (`arXiv:2506.16414v1`):
- Section 2.1, Definition 1 & Remark: `rhoDisp`, `betaPerm`, `betaPermMatrix`,
  `betaPermMatrix_apply_eq_rhoDisp`, `secondaryIdentityMatrix`, `orderOf_betaPerm`,
  `betaPerm_pow_half`, `betaPermMatrix_pow_half`.
- Section 2.2, Eqs. (1)–(2): `fundamentalHarmonicRaw`, `invertedBandPerm`, `invertedBandMatrix`,
  `fundamentalHarmonicNat`, `fundamentalHarmonic`.
- Section 1.5 (Theorem, repaired to even `n`) & Section 3.1:
  `isDihedralHarmonicMatrix_fundamentalHarmonic`, `exists_isHarmonicMatrix_of_even`.
- Section 4.2.1 (Remark): `iterPermMatrix`, `iterPermMatrix_eq_vecMul`,
  `matrixIso_iterPermMatrix_betaPerm`.
- Appendices A & B.2: `appendixA_rhoDisp_four`, `appendixA_betaPermMatrix_four`,
  `appendixB_fundamentalHarmonicNat_four`, `appendixB_transpose_mul_ne`.

## Formalization Notes

- Appendix B.2 (`main.tex`, line 1146, `arXiv:2506.16414v1`)
  writes `A_μ = A_{μf}^T · M` when evaluating `n = 4`, repeating the transpose already applied
  in Eq. (1) / Step 3 of Appendix B.1 (`A_{μf} = S^T`). Because `S` is not symmetric
  (`S_{0,1} = 3 ≠ 2 = S_{1,0}` in `0`-based indexing), `A_{μf}^T · M ≠ A_μ` whereas
  `A_{μf} · M = A_μ`, verified in `appendixB_fundamentalHarmonicNat_four` and
  `appendixB_transpose_mul_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16414

open Matrix

/-! ### Permutator `β_π` and secondary identity `I^*` -/

section Permutator

/-- Displacement function `ρ : Fin n → ℤ` defining the permutator `β_π`: `1` at index `0`, `-1`
at index `n - 1` when `n ≥ 2`, and `2 * (-1)^(i + 1)` at interior indices `0 < i < n - 1`. -/
def rhoDisp (n : ℕ) (i : Fin n) : ℤ :=
  if i.val = 0 then 1
  else if 0 < i.val ∧ i.val + 1 = n then -1
  else 2 * (-1 : ℤ) ^ (i.val + 1)

/-- Definitional unfolding of `rhoDisp`. -/
lemma rhoDisp_def (n : ℕ) (i : Fin n) :
    rhoDisp n i =
      if i.val = 0 then 1
      else if 0 < i.val ∧ i.val + 1 = n then -1
      else 2 * (-1 : ℤ) ^ (i.val + 1) :=
  rfl

/-- The permutator `β_π` on `Fin n` for even `n`, sending `i` to `i + ρ(i)`. -/
def betaPerm (n : ℕ) (hn : Even n) : Equiv.Perm (Fin n) where
  toFun i :=
    if h0 : i.val = 0 then
      ⟨1, by have := Nat.even_iff.mp hn; have := i.isLt; omega⟩
    else if hlast : i.val + 1 = n then
      ⟨n - 2, by have := Nat.even_iff.mp hn; have := i.isLt; omega⟩
    else if hodd : i.val % 2 = 1 then
      ⟨i.val + 2, by have := Nat.even_iff.mp hn; have := i.isLt; omega⟩
    else
      ⟨i.val - 2, by have := Nat.even_iff.mp hn; have := i.isLt; omega⟩
  invFun j :=
    if h1 : j.val = 1 then
      ⟨0, by have := Nat.even_iff.mp hn; have := j.isLt; omega⟩
    else if hlast : j.val + 2 = n then
      ⟨n - 1, by have := Nat.even_iff.mp hn; have := j.isLt; omega⟩
    else if hodd : j.val % 2 = 1 then
      ⟨j.val - 2, by have := Nat.even_iff.mp hn; have := j.isLt; omega⟩
    else
      ⟨j.val + 2, by have := Nat.even_iff.mp hn; have := j.isLt; omega⟩
  left_inv i := by
    have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
    have hi : i.val < n := i.isLt
    have hto : ∀ x : Fin n,
        (if h0 : x.val = 0 then
          (⟨1, by have := Nat.even_iff.mp hn; have := x.isLt; omega⟩ : Fin n)
        else if hlast : x.val + 1 = n then
          ⟨n - 2, by have := Nat.even_iff.mp hn; have := x.isLt; omega⟩
        else if hodd : x.val % 2 = 1 then
          ⟨x.val + 2, by have := Nat.even_iff.mp hn; have := x.isLt; omega⟩
        else
          ⟨x.val - 2, by have := Nat.even_iff.mp hn; have := x.isLt; omega⟩).val =
          if x.val = 0 then 1 else if x.val + 1 = n then n - 2
          else if x.val % 2 = 1 then x.val + 2 else x.val - 2 := by
      intro x; split_ifs <;> rfl
    have hinv : ∀ y : Fin n,
        (if h1 : y.val = 1 then
          (⟨0, by have := Nat.even_iff.mp hn; have := y.isLt; omega⟩ : Fin n)
        else if hlast : y.val + 2 = n then
          ⟨n - 1, by have := Nat.even_iff.mp hn; have := y.isLt; omega⟩
        else if hodd : y.val % 2 = 1 then
          ⟨y.val - 2, by have := Nat.even_iff.mp hn; have := y.isLt; omega⟩
        else
          ⟨y.val + 2, by have := Nat.even_iff.mp hn; have := y.isLt; omega⟩).val =
          if y.val = 1 then 0 else if y.val + 2 = n then n - 1
          else if y.val % 2 = 1 then y.val - 2 else y.val + 2 := by
      intro y; split_ifs <;> rfl
    ext
    dsimp only
    rw [hinv, hto]
    split_ifs <;> omega
  right_inv j := by
    have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
    have hj : j.val < n := j.isLt
    ext
    dsimp only
    by_cases h1 : j.val = 1
    · simp only [dite_eq_left h1]
      exact h1.symm
    · simp only [dite_eq_right h1]
      by_cases hlast : j.val + 2 = n
      · simp only [dite_eq_left hlast]
        have h0 : (⟨n - 1, by omega⟩ : Fin n).val ≠ 0 := by change n - 1 ≠ 0; omega
        have hlast' : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by
          change (n - 1) + 1 = n; omega
        simp only [dite_eq_right h0, dite_eq_left hlast']
        change n - 2 = j.val
        omega
      · simp only [dite_eq_right hlast]
        by_cases hodd : j.val % 2 = 1
        · simp only [dite_eq_left hodd]
          have h0 : (⟨j.val - 2, by omega⟩ : Fin n).val ≠ 0 := by
            change j.val - 2 ≠ 0; omega
          have hlast' : (⟨j.val - 2, by omega⟩ : Fin n).val + 1 ≠ n := by
            change (j.val - 2) + 1 ≠ n; omega
          have hodd' : (⟨j.val - 2, by omega⟩ : Fin n).val % 2 = 1 := by
            change (j.val - 2) % 2 = 1
            have hsub : j.val - 2 + 2 = j.val := by omega
            rw [← Nat.add_mod_right, hsub]
            exact hodd
          simp only [dite_eq_right h0, dite_eq_right hlast', dite_eq_left hodd']
          change (j.val - 2) + 2 = j.val
          omega
        · simp only [dite_eq_right hodd]
          have h0 : (⟨j.val + 2, by omega⟩ : Fin n).val ≠ 0 := by
            change j.val + 2 ≠ 0; omega
          have hlast' : (⟨j.val + 2, by omega⟩ : Fin n).val + 1 ≠ n := by
            change (j.val + 2) + 1 ≠ n; omega
          have hodd' : ¬ ((⟨j.val + 2, by omega⟩ : Fin n).val % 2 = 1) := by
            change ¬ ((j.val + 2) % 2 = 1)
            rw [Nat.add_mod_right]
            exact hodd
          simp only [dite_eq_right h0, dite_eq_right hlast', dite_eq_right hodd']
          change (j.val + 2) - 2 = j.val
          omega

/-- Entrywise natural-number value of `betaPerm n hn i`. -/
lemma betaPerm_val {n : ℕ} (hn : Even n) (i : Fin n) :
    (betaPerm n hn i).val =
      if i.val = 0 then 1
      else if i.val + 1 = n then n - 2
      else if i.val % 2 = 1 then i.val + 2
      else i.val - 2 := by
  dsimp [betaPerm]
  split_ifs <;> rfl

/-- The `n × n` permutation matrix over `ℕ` associated with `betaPerm n hn`. -/
def betaPermMatrix (n : ℕ) (hn : Even n) : Matrix (Fin n) (Fin n) ℕ :=
  (betaPerm n hn).toPEquiv.toMatrix

private lemma perm_toMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j = if σ i = j then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, eq_comm]

/-- Entrywise evaluation of `betaPermMatrix`. -/
@[simp, grind =]
lemma betaPermMatrix_apply {n : ℕ} (hn : Even n) (i j : Fin n) :
    betaPermMatrix n hn i j = if betaPerm n hn i = j then 1 else 0 :=
  perm_toMatrix_apply (betaPerm n hn) i j

private lemma betaPerm_val_eq_rhoDisp {n : ℕ} (hn : Even n) (i : Fin n) :
    ((betaPerm n hn i).val : ℤ) = (i.val : ℤ) + rhoDisp n i := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  have hi : i.val < n := i.isLt
  rw [betaPerm_val]
  split_ifs with h0 hlast hodd
  · simp [rhoDisp, h0]
  · have hpos : 0 < i.val ∧ i.val + 1 = n := ⟨Nat.pos_of_ne_zero h0, hlast⟩
    dsimp [rhoDisp]
    rw [ite_eq_right h0, ite_eq_left hpos]
    omega
  · have hnot : ¬ (0 < i.val ∧ i.val + 1 = n) := fun h ↦ hlast h.2
    dsimp [rhoDisp]
    rw [ite_eq_right h0, ite_eq_right hnot]
    obtain ⟨k, hk⟩ : ∃ k, i.val = 2 * k + 1 := ⟨i.val / 2, by omega⟩
    have hpow : (-1 : ℤ) ^ (i.val + 1) = 1 := by
      rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    rw [hpow]
    omega
  · have hnot : ¬ (0 < i.val ∧ i.val + 1 = n) := fun h ↦ hlast h.2
    dsimp [rhoDisp]
    rw [ite_eq_right h0, ite_eq_right hnot]
    obtain ⟨k, hk⟩ : ∃ k, i.val = 2 * k := ⟨i.val / 2, by omega⟩
    have hpow : (-1 : ℤ) ^ (i.val + 1) = -1 := by
      rw [hk, pow_succ, pow_mul]
      norm_num
    rw [hpow]
    omega

/-- Entrywise characterization of `betaPermMatrix` in terms of `rhoDisp`. -/
theorem betaPermMatrix_apply_eq_rhoDisp {n : ℕ} (hn : Even n) (i j : Fin n) :
    betaPermMatrix n hn i j =
      if (j.val : ℤ) = (i.val : ℤ) + rhoDisp n i then 1 else 0 := by
  rw [betaPermMatrix, perm_toMatrix_apply]
  refine if_congr ?_ rfl rfl
  rw [← betaPerm_val_eq_rhoDisp hn i, Fin.ext_iff, Int.natCast_inj, eq_comm]

/-- The `n × n` secondary identity matrix `I^*` over `ℕ` with `1`s on the anti-diagonal
`i + j + 1 = n` and `0`s elsewhere. -/
def secondaryIdentityMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if i.val + j.val + 1 = n then 1 else 0

/-- Entrywise evaluation of `secondaryIdentityMatrix`. -/
@[simp, grind =]
lemma secondaryIdentityMatrix_apply (n : ℕ) (i j : Fin n) :
    secondaryIdentityMatrix n i j = if i.val + j.val + 1 = n then 1 else 0 :=
  rfl

private lemma revPerm_toMatrix (n : ℕ) :
    ((Fin.revPerm : Equiv.Perm (Fin n)).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) =
      secondaryIdentityMatrix n := by
  ext i j
  rw [perm_toMatrix_apply]
  simp only [secondaryIdentityMatrix, Matrix.of_apply, Fin.revPerm_apply]
  refine if_congr ?_ rfl rfl
  rw [Fin.ext_iff, Fin.val_rev]
  omega

/-- Each row of `betaPermMatrix n hn` sums to `1`. -/
theorem betaPermMatrix_row_sum {n : ℕ} (hn : Even n) (i : Fin n) :
    ∑ j : Fin n, betaPermMatrix n hn i j = 1 := by
  simp only [betaPermMatrix, perm_toMatrix_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Each column of `betaPermMatrix n hn` sums to `1`. -/
theorem betaPermMatrix_col_sum {n : ℕ} (hn : Even n) (j : Fin n) :
    ∑ i : Fin n, betaPermMatrix n hn i j = 1 := by
  simp only [betaPermMatrix, perm_toMatrix_apply, ← Equiv.eq_symm_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Permutator

/-! ### Cycle conjugation and order properties of `β_π` -/

section CycleConjugation

/-- Equivalence on `Fin n` (for even `n`) ordering the orbit of `betaPerm n hn` into the
standard cycle `(0, 1, ..., n - 1)`. -/
def cycleEquiv (n : ℕ) (hn : Even n) : Fin n ≃ Fin n where
  toFun x :=
    if h0 : x.val = 0 then
      ⟨0, by have := Nat.even_iff.mp hn; have := x.isLt; omega⟩
    else if hodd : x.val % 2 = 1 then
      ⟨(x.val + 1) / 2, by have := Nat.even_iff.mp hn; have := x.isLt; omega⟩
    else
      ⟨n - x.val / 2, by have := Nat.even_iff.mp hn; have := x.isLt; omega⟩
  invFun t :=
    if h0 : t.val = 0 then
      ⟨0, by have := Nat.even_iff.mp hn; have := t.isLt; omega⟩
    else if hle : t.val ≤ n / 2 then
      ⟨2 * t.val - 1, by have := Nat.even_iff.mp hn; have := t.isLt; omega⟩
    else
      ⟨2 * (n - t.val), by have := Nat.even_iff.mp hn; have := t.isLt; omega⟩
  left_inv x := by
    have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
    have hx : x.val < n := x.isLt
    have hto : ∀ a : Fin n,
        (if h0 : a.val = 0 then
          (⟨0, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩ : Fin n)
        else if hodd : a.val % 2 = 1 then
          ⟨(a.val + 1) / 2, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩
        else
          ⟨n - a.val / 2, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩).val =
          if a.val = 0 then 0 else if a.val % 2 = 1 then (a.val + 1) / 2
          else n - a.val / 2 := by
      intro a; split_ifs <;> rfl
    have hinv : ∀ b : Fin n,
        (if h0 : b.val = 0 then
          (⟨0, by have := Nat.even_iff.mp hn; have := b.isLt; omega⟩ : Fin n)
        else if hle : b.val ≤ n / 2 then
          ⟨2 * b.val - 1, by have := Nat.even_iff.mp hn; have := b.isLt; omega⟩
        else
          ⟨2 * (n - b.val), by have := Nat.even_iff.mp hn; have := b.isLt; omega⟩).val =
          if b.val = 0 then 0 else if b.val ≤ n / 2 then 2 * b.val - 1
          else 2 * (n - b.val) := by
      intro b; split_ifs <;> rfl
    ext
    dsimp only
    rw [hinv, hto]
    split_ifs <;> omega
  right_inv t := by
    have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
    have ht : t.val < n := t.isLt
    have hto : ∀ a : Fin n,
        (if h0 : a.val = 0 then
          (⟨0, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩ : Fin n)
        else if hodd : a.val % 2 = 1 then
          ⟨(a.val + 1) / 2, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩
        else
          ⟨n - a.val / 2, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩).val =
          if a.val = 0 then 0 else if a.val % 2 = 1 then (a.val + 1) / 2
          else n - a.val / 2 := by
      intro a; split_ifs <;> rfl
    have hinv : ∀ b : Fin n,
        (if h0 : b.val = 0 then
          (⟨0, by have := Nat.even_iff.mp hn; have := b.isLt; omega⟩ : Fin n)
        else if hle : b.val ≤ n / 2 then
          ⟨2 * b.val - 1, by have := Nat.even_iff.mp hn; have := b.isLt; omega⟩
        else
          ⟨2 * (n - b.val), by have := Nat.even_iff.mp hn; have := b.isLt; omega⟩).val =
          if b.val = 0 then 0 else if b.val ≤ n / 2 then 2 * b.val - 1
          else 2 * (n - b.val) := by
      intro b; split_ifs <;> rfl
    ext
    dsimp only
    rw [hto, hinv]
    split_ifs <;> omega

/-- Entrywise natural-number value of `cycleEquiv n hn x`. -/
lemma cycleEquiv_val {n : ℕ} (hn : Even n) (x : Fin n) :
    (cycleEquiv n hn x).val =
      if x.val = 0 then 0
      else if x.val % 2 = 1 then (x.val + 1) / 2
      else n - x.val / 2 := by
  dsimp [cycleEquiv]
  split_ifs <;> rfl

/-- Entrywise natural-number value of `(cycleEquiv n hn).symm t`. -/
lemma cycleEquiv_symm_val {n : ℕ} (hn : Even n) (t : Fin n) :
    ((cycleEquiv n hn).symm t).val =
      if t.val = 0 then 0
      else if t.val ≤ n / 2 then 2 * t.val - 1
      else 2 * (n - t.val) := by
  dsimp [cycleEquiv]
  split_ifs <;> rfl

private lemma finRotate_val {n : ℕ} (y : Fin n) :
    (finRotate n y).val = (y.val + 1) % n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero y.pos.ne'
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    simp
  · have hlt : y.val < m := Fin.val_lt_last h
    exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma finRotate_pow_val {n : ℕ} (k : ℕ) (y : Fin n) :
    ((finRotate n ^ k) y).val = (y.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt y.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val, ih, Nat.mod_add_mod, add_assoc]

/-- `cycleEquiv n hn` conjugates `betaPerm n hn` to `finRotate n`. -/
theorem cycleEquiv_betaPerm {n : ℕ} (hn : Even n) (x : Fin n) :
    cycleEquiv n hn (betaPerm n hn x) = finRotate n (cycleEquiv n hn x) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  have hx : x.val < n := x.isLt
  ext
  rw [finRotate_val]
  have hmod :
      ((cycleEquiv n hn x).val + 1) % n =
        if (cycleEquiv n hn x).val + 1 = n then 0 else (cycleEquiv n hn x).val + 1 := by
    have hlt : (cycleEquiv n hn x).val < n := (cycleEquiv n hn x).isLt
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod, cycleEquiv_val, betaPerm_val, cycleEquiv_val]
  split_ifs <;> omega

/-- `betaPerm n hn` is conjugate to `finRotate n` via `(cycleEquiv n hn).symm`. -/
theorem betaPerm_eq_permCongr {n : ℕ} (hn : Even n) :
    betaPerm n hn = Equiv.permCongr (cycleEquiv n hn).symm (finRotate n) := by
  ext x
  simp [← cycleEquiv_betaPerm hn]

private lemma cycleEquiv_betaPerm_pow {n : ℕ} (hn : Even n) (k : ℕ) (x : Fin n) :
    cycleEquiv n hn ((betaPerm n hn ^ k) x) = (finRotate n ^ k) (cycleEquiv n hn x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      cycleEquiv_betaPerm, ih]

private lemma betaPerm_pow_self {n : ℕ} (hn : Even n) :
    (betaPerm n hn) ^ n = 1 := by
  refine Equiv.ext fun x ↦ ?_
  apply (cycleEquiv n hn).injective
  rw [cycleEquiv_betaPerm_pow, Equiv.Perm.one_apply]
  ext
  rw [finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt (cycleEquiv n hn x).isLt]

private lemma betaPerm_pow_ne_one {n : ℕ} (hn : Even n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (betaPerm n hn) ^ k ≠ 1 := by
  intro h
  let y₀ : Fin n := ⟨0, by omega⟩
  have hfix : (finRotate n ^ k) y₀ = y₀ := by
    have hx := DFunLike.congr_fun h ((cycleEquiv n hn).symm y₀)
    have hcx := congrArg (cycleEquiv n hn) hx
    rw [cycleEquiv_betaPerm_pow, Equiv.Perm.one_apply, Equiv.apply_symm_apply] at hcx
    exact hcx
  have hval := congrArg Fin.val hfix
  rw [finRotate_pow_val] at hval
  dsimp [y₀] at hval
  rw [zero_add, Nat.mod_eq_of_lt hkn] at hval
  omega

/-- For even `n ≥ 2`, the order of `betaPerm n hn` in `Equiv.Perm (Fin n)` is `n`. -/
theorem orderOf_betaPerm {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    orderOf (betaPerm n hn) = n := by
  have hdvd : orderOf (betaPerm n hn) ∣ n := orderOf_dvd_of_pow_eq_one (betaPerm_pow_self hn)
  have hpos : 0 < orderOf (betaPerm n hn) := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  have hle : orderOf (betaPerm n hn) ≤ n := Nat.le_of_dvd (by omega) hdvd
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact absurd (pow_orderOf_eq_one (betaPerm n hn)) (betaPerm_pow_ne_one hn hpos hlt)
  · exact heq

private lemma perm_toMatrix_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) * τ.toPEquiv.toMatrix =
      (τ * σ).toPEquiv.toMatrix := by
  rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
  rfl

private lemma perm_toMatrix_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) ^ k =
      (σ ^ k).toPEquiv.toMatrix := by
  induction k with
  | zero =>
    change (1 : Matrix (Fin n) (Fin n) ℕ) =
      ((Equiv.refl (Fin n)).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ)
    rw [Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  | succ k ih =>
    rw [pow_succ', ih, perm_toMatrix_mul, ← pow_succ]

private lemma perm_toMatrix_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) = τ.toPEquiv.toMatrix) :
    σ = τ := by
  have hp : σ.toPEquiv = τ.toPEquiv := PEquiv.toMatrix_injective h
  refine Equiv.ext fun x ↦ ?_
  have hx : σ.toPEquiv x = τ.toPEquiv x := DFunLike.congr_fun hp x
  simpa using hx

/-- The `n`-th power of `betaPermMatrix n hn` is the identity matrix. -/
theorem betaPermMatrix_pow_self {n : ℕ} (hn : Even n) :
    (betaPermMatrix n hn) ^ n = 1 := by
  rw [betaPermMatrix, perm_toMatrix_pow, betaPerm_pow_self hn]
  change ((Equiv.refl (Fin n)).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) = 1
  rw [Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

/-- No proper positive power `1 ≤ k < n` of `betaPermMatrix n hn` equals the identity matrix. -/
theorem betaPermMatrix_pow_ne_one {n : ℕ} (hn : Even n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (betaPermMatrix n hn) ^ k ≠ 1 := by
  intro h
  apply betaPerm_pow_ne_one hn hk1 hkn
  apply perm_toMatrix_inj
  rw [← perm_toMatrix_pow, ← betaPermMatrix, h]
  change (1 : Matrix (Fin n) (Fin n) ℕ) =
    ((Equiv.refl (Fin n)).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ)
  rw [Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

private lemma cycleEquiv_rev {n : ℕ} (hn : Even n) (x : Fin n) :
    (cycleEquiv n hn (Fin.rev x)).val =
      if (cycleEquiv n hn x).val < n / 2 then (cycleEquiv n hn x).val + n / 2
      else (cycleEquiv n hn x).val - n / 2 := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  have hx : x.val < n := x.isLt
  rw [cycleEquiv_val, cycleEquiv_val, Fin.val_rev]
  split_ifs <;> omega

/-- Raising `betaPerm n hn` to `n / 2` yields the order-reversing permutation `Fin.revPerm`. -/
theorem betaPerm_pow_half {n : ℕ} (hn : Even n) :
    (betaPerm n hn) ^ (n / 2) = Fin.revPerm := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  refine Equiv.ext fun x ↦ ?_
  apply (cycleEquiv n hn).injective
  rw [cycleEquiv_betaPerm_pow]
  ext
  change ((finRotate n ^ (n / 2)) (cycleEquiv n hn x)).val =
    (cycleEquiv n hn (Fin.rev x)).val
  rw [finRotate_pow_val, cycleEquiv_rev hn x]
  have ht : (cycleEquiv n hn x).val < n := (cycleEquiv n hn x).isLt
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · have heq : (cycleEquiv n hn x).val + n / 2 = n + ((cycleEquiv n hn x).val - n / 2) := by
      omega
    rw [heq, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)

/-- Raising `betaPermMatrix n hn` to `n / 2` yields `secondaryIdentityMatrix n`. -/
theorem betaPermMatrix_pow_half {n : ℕ} (hn : Even n) :
    (betaPermMatrix n hn) ^ (n / 2) = secondaryIdentityMatrix n := by
  rw [betaPermMatrix, perm_toMatrix_pow, betaPerm_pow_half hn, revPerm_toMatrix]

end CycleConjugation

/-! ### Fundamental harmonic structure `A_{μf}` and `A_μ` -/

section FundamentalHarmonic

/-- The `1`-indexed raw fundamental harmonic matrix `A_{μf}` over `ℕ`, defined as the transpose
of the weighted sum of powers of `betaPermMatrix n hn`. -/
def fundamentalHarmonicRaw (n : ℕ) (hn : Even n) : Matrix (Fin n) (Fin n) ℕ :=
  (∑ i ∈ Finset.range (n / 2),
    ((2 * i + 1 : ℕ) • (1 : Matrix (Fin n) (Fin n) ℕ) +
      (n - 2 * i : ℕ) • secondaryIdentityMatrix n) *
      (betaPermMatrix n hn) ^ (n / 2 - i))ᵀ

/-- Column-reordering involution `M` (`invertedBandPerm`) swapping `0 ↔ n - 1`, sending odd
`c < n - 1` to `n - 2 - c`, and sending even `c > 0` to `n - c`. -/
def invertedBandPerm (n : ℕ) (hn : Even n) : Equiv.Perm (Fin n) where
  toFun c :=
    if h0 : c.val = 0 then
      ⟨n - 1, by have := Nat.even_iff.mp hn; have := c.isLt; omega⟩
    else if hlast : c.val + 1 = n then
      ⟨0, by have := Nat.even_iff.mp hn; have := c.isLt; omega⟩
    else if hodd : c.val % 2 = 1 then
      ⟨n - 2 - c.val, by have := Nat.even_iff.mp hn; have := c.isLt; omega⟩
    else
      ⟨n - c.val, by have := Nat.even_iff.mp hn; have := c.isLt; omega⟩
  invFun c :=
    if h0 : c.val = 0 then
      ⟨n - 1, by have := Nat.even_iff.mp hn; have := c.isLt; omega⟩
    else if hlast : c.val + 1 = n then
      ⟨0, by have := Nat.even_iff.mp hn; have := c.isLt; omega⟩
    else if hodd : c.val % 2 = 1 then
      ⟨n - 2 - c.val, by have := Nat.even_iff.mp hn; have := c.isLt; omega⟩
    else
      ⟨n - c.val, by have := Nat.even_iff.mp hn; have := c.isLt; omega⟩
  left_inv c := by
    have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
    have hc : c.val < n := c.isLt
    have hto : ∀ a : Fin n,
        (if h0 : a.val = 0 then
          (⟨n - 1, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩ : Fin n)
        else if hlast : a.val + 1 = n then
          ⟨0, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩
        else if hodd : a.val % 2 = 1 then
          ⟨n - 2 - a.val, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩
        else
          ⟨n - a.val, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩).val =
          if a.val = 0 then n - 1 else if a.val + 1 = n then 0
          else if a.val % 2 = 1 then n - 2 - a.val else n - a.val := by
      intro a; split_ifs <;> rfl
    ext
    dsimp only
    rw [hto, hto]
    split_ifs <;> omega
  right_inv c := by
    have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
    have hc : c.val < n := c.isLt
    have hto : ∀ a : Fin n,
        (if h0 : a.val = 0 then
          (⟨n - 1, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩ : Fin n)
        else if hlast : a.val + 1 = n then
          ⟨0, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩
        else if hodd : a.val % 2 = 1 then
          ⟨n - 2 - a.val, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩
        else
          ⟨n - a.val, by have := Nat.even_iff.mp hn; have := a.isLt; omega⟩).val =
          if a.val = 0 then n - 1 else if a.val + 1 = n then 0
          else if a.val % 2 = 1 then n - 2 - a.val else n - a.val := by
      intro a; split_ifs <;> rfl
    ext
    dsimp only
    rw [hto, hto]
    split_ifs <;> omega

private lemma invertedBandPerm_apply_val {n : ℕ} (hn : Even n) (c : Fin n) :
    (invertedBandPerm n hn c).val =
      if c.val = 0 then n - 1
      else if c.val + 1 = n then 0
      else if c.val % 2 = 1 then n - 2 - c.val
      else n - c.val := by
  dsimp [invertedBandPerm]
  split_ifs <;> rfl

/-- The `n × n` permutation matrix `M` over `ℕ` associated with `invertedBandPerm n hn`. -/
def invertedBandMatrix (n : ℕ) (hn : Even n) : Matrix (Fin n) (Fin n) ℕ :=
  (invertedBandPerm n hn).toPEquiv.toMatrix

/-- The `1`-indexed fundamental harmonic matrix `A_μ = A_{μf} · M` over `ℕ`. -/
def fundamentalHarmonicNat (n : ℕ) (hn : Even n) : Matrix (Fin n) (Fin n) ℕ :=
  fundamentalHarmonicRaw n hn * invertedBandMatrix n hn

private lemma cycleEquiv_invertedBandPerm {n : ℕ} (hn : Even n) (j : Fin n) :
    (cycleEquiv n hn (invertedBandPerm n hn j)).val =
      if (cycleEquiv n hn j).val ≤ n / 2 then n / 2 - (cycleEquiv n hn j).val
      else n + n / 2 - (cycleEquiv n hn j).val := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  have hj : j.val < n := j.isLt
  rw [cycleEquiv_val, invertedBandPerm_apply_val, cycleEquiv_val]
  split_ifs <;> omega

private lemma sum_fundamentalHarmonicRaw_apply {n : ℕ} (hn : Even n) (c r : Fin n) :
    (∑ k ∈ Finset.range (n / 2),
      ((2 * k + 1 : ℕ) • (1 : Matrix (Fin n) (Fin n) ℕ) +
        (n - 2 * k : ℕ) • secondaryIdentityMatrix n) *
        (betaPermMatrix n hn) ^ (n / 2 - k)) c r =
      (∑ k ∈ Finset.range (n / 2),
        if (betaPerm n hn ^ (n / 2 - k)) c = r then 2 * k + 1 else 0) +
      (∑ k ∈ Finset.range (n / 2),
        if (betaPerm n hn ^ (n - k)) c = r then n - 2 * k else 0) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  rw [Matrix.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < n / 2 := Finset.mem_range.mp hk
  rw [← betaPermMatrix_pow_half hn, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, ← pow_add]
  have hpow : n / 2 + (n / 2 - k) = n - k := by omega
  rw [hpow, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, betaPermMatrix,
    perm_toMatrix_pow, perm_toMatrix_pow, perm_toMatrix_apply, perm_toMatrix_apply]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]

private lemma mod_eq_iff_unique_step {n u v m : ℕ} (hu : u < n) (hv : v < n)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (u + m) % n = v ↔ m = (if u < v then v - u else n + v - u) := by
  split_ifs with huv
  · constructor
    · intro h
      have hlt : u + m < n := by
        by_contra hge
        have hge' : n ≤ u + m := Nat.le_of_not_lt hge
        have hlt2 : u + m - n < n := by omega
        have heq : u + m = n + (u + m - n) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2] at h
        omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · rintro rfl
      have heq : u + (v - u) = v := by omega
      rw [heq]
      exact Nat.mod_eq_of_lt hv
  · constructor
    · intro h
      have hge : n ≤ u + m := by
        by_contra hlt
        rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt)] at h
        omega
      have hlt2 : u + m - n < n := by omega
      have heq : u + m = n + (u + m - n) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2] at h
      omega
    · rintro rfl
      have heq : u + (n + v - u) = n + v := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hv]

private lemma sum_ite_eq_single_nat (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ)
    (k₀ : ℕ) (hk₀ : k₀ < N) (huniq : ∀ k < N, P k ↔ k = k₀) :
    (∑ k ∈ Finset.range N, if P k then f k else 0) = f k₀ := by
  rw [Finset.sum_eq_single k₀]
  · rw [ite_eq_left ((huniq k₀ hk₀).mpr rfl)]
  · intro k hk hne
    rw [ite_eq_right (mt (huniq k (Finset.mem_range.mp hk)).mp hne)]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hk₀) hnot

private lemma sum_ite_eq_zero_nat (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ)
    (hnone : ∀ k < N, ¬ P k) :
    (∑ k ∈ Finset.range N, if P k then f k else 0) = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [ite_eq_right (hnone k (Finset.mem_range.mp hk))]

/-- Entrywise characterization of `fundamentalHarmonicNat` via `cycleEquiv`. -/
theorem cycleEquiv_fundamentalHarmonicNat {n : ℕ} (hn : Even n) (i j : Fin n) :
    fundamentalHarmonicNat n hn i j =
      ((cycleEquiv n hn).symm
        ⟨((cycleEquiv n hn i).val + (cycleEquiv n hn j).val) % n,
          Nat.mod_lt _ i.pos⟩).val + 1 := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  have hn0 : 0 < n := i.pos
  let c : Fin n := invertedBandPerm n hn j
  have hmul : fundamentalHarmonicNat n hn i j = fundamentalHarmonicRaw n hn i c := by
    rw [fundamentalHarmonicNat, invertedBandMatrix, PEquiv.mul_toMatrix_toPEquiv,
      Matrix.submatrix_apply, id]
    rfl
  rw [hmul, fundamentalHarmonicRaw, Matrix.transpose_apply, sum_fundamentalHarmonicRaw_apply hn c i]
  let u : ℕ := (cycleEquiv n hn c).val
  let v : ℕ := (cycleEquiv n hn i).val
  have hu : u < n := (cycleEquiv n hn c).isLt
  have hv : v < n := (cycleEquiv n hn i).isLt
  have hperm_iff : ∀ m : ℕ, (betaPerm n hn ^ m) c = i ↔ (u + m) % n = v := by
    intro m
    rw [← (cycleEquiv n hn).apply_eq_iff_eq, cycleEquiv_betaPerm_pow, Fin.ext_iff,
      finRotate_pow_val]
  simp_rw [hperm_iff]
  let m₀ : ℕ := if u < v then v - u else n + v - u
  have hm₀1 : 1 ≤ m₀ := by dsimp [m₀]; split_ifs <;> omega
  have hm₀n : m₀ ≤ n := by dsimp [m₀]; split_ifs <;> omega
  have hsum1 :
      (∑ k ∈ Finset.range (n / 2), if (u + (n / 2 - k)) % n = v then 2 * k + 1 else 0) =
        if m₀ ≤ n / 2 then 2 * (n / 2 - m₀) + 1 else 0 := by
    split_ifs with hm
    · refine sum_ite_eq_single_nat (n / 2) _ _ (n / 2 - m₀) (by omega) fun k hk ↦ ?_
      rw [mod_eq_iff_unique_step hu hv (by omega) (by omega)]
      change n / 2 - k = m₀ ↔ k = n / 2 - m₀
      omega
    · refine sum_ite_eq_zero_nat (n / 2) _ _ fun k hk ↦ ?_
      rw [mod_eq_iff_unique_step hu hv (by omega) (by omega)]
      change n / 2 - k ≠ m₀
      omega
  have hsum2 :
      (∑ k ∈ Finset.range (n / 2), if (u + (n - k)) % n = v then n - 2 * k else 0) =
        if n / 2 < m₀ then n - 2 * (n - m₀) else 0 := by
    split_ifs with hm
    · refine sum_ite_eq_single_nat (n / 2) _ _ (n - m₀) (by omega) fun k hk ↦ ?_
      rw [mod_eq_iff_unique_step hu hv (by omega) (by omega)]
      change n - k = m₀ ↔ k = n - m₀
      omega
    · refine sum_ite_eq_zero_nat (n / 2) _ _ fun k hk ↦ ?_
      rw [mod_eq_iff_unique_step hu hv (by omega) (by omega)]
      change n - k ≠ m₀
      omega
  rw [hsum1, hsum2]
  have hu_eq :
      u = if (cycleEquiv n hn j).val ≤ n / 2 then n / 2 - (cycleEquiv n hn j).val
        else n + n / 2 - (cycleEquiv n hn j).val :=
    cycleEquiv_invertedBandPerm hn j
  let x : ℕ := (cycleEquiv n hn i).val
  let y : ℕ := (cycleEquiv n hn j).val
  have hx : x < n := (cycleEquiv n hn i).isLt
  have hy : y < n := (cycleEquiv n hn j).isLt
  have hxy_mod : (x + y) % n = if x + y < n then x + y else x + y - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hlt : x + y - n < n := by omega
      have heq : x + y = n + (x + y - n) := by omega
      calc
        (x + y) % n = (n + (x + y - n)) % n := congrArg (· % n) heq
        _ = (x + y - n) % n := Nat.add_mod_left n (x + y - n)
        _ = x + y - n := Nat.mod_eq_of_lt hlt
  let s : ℕ := ((cycleEquiv n hn i).val + (cycleEquiv n hn j).val) % n
  have hs_lt : s < n := Nat.mod_lt _ i.pos
  have hrhs :
      ((cycleEquiv n hn).symm ⟨s, hs_lt⟩).val =
        if s = 0 then 0 else if s ≤ n / 2 then 2 * s - 1 else 2 * (n - s) := by
    dsimp [cycleEquiv]
    split_ifs <;> rfl
  change (if m₀ ≤ n / 2 then 2 * (n / 2 - m₀) + 1 else 0) +
      (if n / 2 < m₀ then n - 2 * (n - m₀) else 0) =
    ((cycleEquiv n hn).symm ⟨s, hs_lt⟩).val + 1
  rw [hrhs]
  have hs_eq : s = if x + y < n then x + y else x + y - n := hxy_mod
  rw [hs_eq]
  dsimp [m₀]
  simp only [hu_eq]
  split_ifs <;> omega

/-- The `0`-indexed fundamental harmonic matrix `A_μ` of order `n` over `Fin n`. -/
def fundamentalHarmonic (n : ℕ) (hn : Even n) : Matrix (Fin n) (Fin n) (Fin n) :=
  Matrix.of fun i j ↦
    (cycleEquiv n hn).symm
      ⟨((cycleEquiv n hn i).val + (cycleEquiv n hn j).val) % n, Nat.mod_lt _ i.pos⟩

/-- Relation between the `0`-indexed entries of `fundamentalHarmonic` and the `1`-indexed
entries of `fundamentalHarmonicNat`. -/
theorem fundamentalHarmonic_val {n : ℕ} (hn : Even n) (i j : Fin n) :
    (fundamentalHarmonic n hn i j).val + 1 = fundamentalHarmonicNat n hn i j :=
  (cycleEquiv_fundamentalHarmonicNat hn i j).symm

/-- Entrywise characterization of `fundamentalHarmonic` in `cycleEquiv` coordinates. -/
theorem cycleEquiv_fundamentalHarmonic {n : ℕ} (hn : Even n) (i j : Fin n) :
    (cycleEquiv n hn (fundamentalHarmonic n hn i j)).val =
      ((cycleEquiv n hn i).val + (cycleEquiv n hn j).val) % n := by
  change (cycleEquiv n hn ((cycleEquiv n hn).symm
    ⟨((cycleEquiv n hn i).val + (cycleEquiv n hn j).val) % n, Nat.mod_lt _ i.pos⟩)).val = _
  rw [Equiv.apply_symm_apply]

end FundamentalHarmonic

/-! ### Dihedral symmetry, harmonicity, and repaired Theorem 1 -/

section DihedralAndExistence

private lemma cycleEquiv_fundamentalHarmonic_fin {n : ℕ} (hn : Even n) (i j : Fin n) :
    cycleEquiv n hn (fundamentalHarmonic n hn i j) =
      cycleEquiv n hn i + cycleEquiv n hn j := by
  ext
  rw [cycleEquiv_fundamentalHarmonic, Fin.val_add]

private lemma cycleEquiv_rev_fin {n : ℕ} [NeZero n] (hn : Even n) (x : Fin n) :
    cycleEquiv n hn (Fin.rev x) =
      cycleEquiv n hn x + ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩ := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  have hx : (cycleEquiv n hn x).val < n := (cycleEquiv n hn x).isLt
  ext
  rw [cycleEquiv_rev hn x, Fin.val_add]
  dsimp only
  split_ifs with h
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · have heq : (cycleEquiv n hn x).val + n / 2 = n + ((cycleEquiv n hn x).val - n / 2) := by
      omega
    rw [heq, Nat.add_mod_left]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private def cycleStepDiff {n : ℕ} (hn : Even n) (q : Fin (n - 1)) : Fin n :=
  cycleEquiv n hn (transitionRight q) - cycleEquiv n hn (transitionLeft q)

private lemma cycleStepDiff_ne_zero {n : ℕ} [NeZero n] (hn : Even n) (q : Fin (n - 1)) :
    cycleStepDiff hn q ≠ 0 := by
  dsimp [cycleStepDiff]
  intro h
  exact (cycleEquiv n hn).injective.ne (transitionLeft_ne_transitionRight q).symm (sub_eq_zero.mp h)

private lemma cycleStepDiff_val {n : ℕ} (hn : Even n) (q : Fin (n - 1)) :
    (cycleStepDiff hn q).val =
      if q.val = 0 then 1
      else if q.val % 2 = 1 then n - q.val - 1
      else q.val + 1 := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  have hq : q.val < n - 1 := q.isLt
  dsimp [cycleStepDiff]
  rw [Fin.val_sub, cycleEquiv_val, cycleEquiv_val,
    transitionRight_val, transitionLeft_val]
  by_cases h0 : q.val = 0
  · have hq0 : q.val = 0 := h0
    have h1 : ¬ (q.val + 1 = 0) := by omega
    have h2 : (q.val + 1) % 2 = 1 := by omega
    rw [ite_eq_left hq0, ite_eq_right h1, ite_eq_left h2, ite_eq_left hq0]
    have hlt : n - 0 + (0 + 1 + 1) / 2 = n + 1 := by omega
    rw [hq0, hlt, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  · have h1 : ¬ (q.val + 1 = 0) := by omega
    rw [ite_eq_right h1, ite_eq_right h0, ite_eq_right h0]
    by_cases hodd : q.val % 2 = 1
    · have h2 : ¬ ((q.val + 1) % 2 = 1) := by omega
      rw [ite_eq_left hodd, ite_eq_right h2, ite_eq_left hodd]
      have hlt : n - (q.val + 1) / 2 + (n - (q.val + 1) / 2) = n + (n - q.val - 1) := by omega
      rw [hlt, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · have h2 : (q.val + 1) % 2 = 1 := by omega
      rw [ite_eq_right hodd, ite_eq_left h2, ite_eq_right hodd]
      have hlt : n - (n - q.val / 2) + (q.val + 1 + 1) / 2 = q.val + 1 := by omega
      rw [hlt]
      exact Nat.mod_eq_of_lt (by omega)

private lemma cycleStepDiff_injective {n : ℕ} (hn : Even n) :
    Function.Injective (cycleStepDiff hn) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  intro q₁ q₂ h
  have hq₁ : q₁.val < n - 1 := q₁.isLt
  have hq₂ : q₂.val < n - 1 := q₂.isLt
  have hval := congrArg Fin.val h
  rw [cycleStepDiff_val hn q₁, cycleStepDiff_val hn q₂] at hval
  ext
  split_ifs at hval <;> omega

private lemma existsUnique_cycleStepDiff {n : ℕ} (hn : Even n) [NeZero n]
    {d : Fin n} (hd : d ≠ 0) :
    ∃! q : Fin (n - 1), cycleStepDiff hn q = d := by
  let f : Fin (n - 1) → { x : Fin n // x ≠ 0 } :=
    fun q ↦ ⟨cycleStepDiff hn q, cycleStepDiff_ne_zero hn q⟩
  have hinj : Function.Injective f := fun q₁ q₂ h ↦
    cycleStepDiff_injective hn (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin (n - 1)) = Fintype.card { x : Fin n // x ≠ 0 } := by
    have hzero : Fintype.card { x : Fin n // x = 0 } = 1 := by
      refine (Fintype.card_congr ?_).trans Fintype.card_unit
      exact
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨0, rfl⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext hx.symm
          right_inv := fun _ ↦ rfl }
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, hzero]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  obtain ⟨q, hq, hquniq⟩ := hbij.existsUnique ⟨d, hd⟩
  exact ⟨q, congrArg Subtype.val hq, fun q' hq' ↦ hquniq q' (Subtype.ext hq')⟩

private lemma fundamentalHarmonic_isHarmonicMatrix {n : ℕ} (hn : Even n) :
    IsHarmonicMatrix (fundamentalHarmonic n hn) := by
  rw [isHarmonicMatrix_iff]
  refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
  · let _ : NeZero n := ⟨i.pos.ne'⟩
    have hrow :
        fundamentalHarmonic n hn i =
          (cycleEquiv n hn).symm ∘ (fun x ↦ cycleEquiv n hn i + x) ∘ cycleEquiv n hn := by
      ext j
      rw [Function.comp_apply, Function.comp_apply, ← cycleEquiv_fundamentalHarmonic_fin hn i j,
        Equiv.symm_apply_apply]
    rw [hrow]
    exact (cycleEquiv n hn).symm.bijective.comp
      ((Equiv.addLeft (cycleEquiv n hn i)).bijective.comp (cycleEquiv n hn).bijective)
  · let _ : NeZero n := ⟨a.pos.ne'⟩
    have hd : cycleEquiv n hn b - cycleEquiv n hn a ≠ 0 :=
      sub_ne_zero.mpr ((cycleEquiv n hn).injective.ne hab.symm)
    obtain ⟨q, hq, hquniq⟩ := existsUnique_cycleStepDiff hn hd
    let r : Fin n :=
      (cycleEquiv n hn).symm (cycleEquiv n hn a - cycleEquiv n hn (transitionLeft q))
    have hr1 : fundamentalHarmonic n hn r (transitionLeft q) = a := by
      apply (cycleEquiv n hn).injective
      rw [cycleEquiv_fundamentalHarmonic_fin, Equiv.apply_symm_apply, sub_add_cancel]
    have hr2 : fundamentalHarmonic n hn r (transitionRight q) = b := by
      apply (cycleEquiv n hn).injective
      rw [cycleEquiv_fundamentalHarmonic_fin, Equiv.apply_symm_apply]
      have hdiff : cycleEquiv n hn (transitionRight q) - cycleEquiv n hn (transitionLeft q) =
          cycleEquiv n hn b - cycleEquiv n hn a := hq
      rw [sub_add_eq_add_sub, add_sub_assoc, hdiff, add_sub_cancel]
    refine ⟨(r, q), ⟨hr1, hr2⟩, fun p hp ↦ ?_⟩
    have hp1 : cycleEquiv n hn p.1 + cycleEquiv n hn (transitionLeft p.2) = cycleEquiv n hn a := by
      rw [← cycleEquiv_fundamentalHarmonic_fin, hp.1]
    have hp2 :
        cycleEquiv n hn p.1 + cycleEquiv n hn (transitionRight p.2) = cycleEquiv n hn b := by
      rw [← cycleEquiv_fundamentalHarmonic_fin, hp.2]
    have hpdiff : cycleStepDiff hn p.2 = cycleEquiv n hn b - cycleEquiv n hn a := by
      dsimp [cycleStepDiff]
      rw [← hp1, ← hp2, add_sub_add_left_eq_sub]
    have hqp2 : p.2 = q := hquniq p.2 hpdiff
    subst hqp2
    have hpr : p.1 = r := by
      apply (cycleEquiv n hn).injective
      rw [Equiv.apply_symm_apply]
      exact eq_sub_of_add_eq hp1
    exact Prod.ext hpr rfl

/-- `fundamentalHarmonic n hn` is a dihedral harmonic matrix for every even `n`. -/
theorem isDihedralHarmonicMatrix_fundamentalHarmonic {n : ℕ} (hn : Even n) :
    IsDihedralHarmonicMatrix (fundamentalHarmonic n hn) := by
  rw [isDihedralHarmonicMatrix_iff]
  refine ⟨fundamentalHarmonic_isHarmonicMatrix hn, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    let _ : NeZero n := ⟨i.pos.ne'⟩
    rw [Matrix.transpose_apply]
    apply (cycleEquiv n hn).injective
    rw [cycleEquiv_fundamentalHarmonic_fin, cycleEquiv_fundamentalHarmonic_fin, add_comm]
  · intro i j
    let _ : NeZero n := ⟨i.pos.ne'⟩
    have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
    let half : Fin n := ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩
    have hhalf : half + half = 0 := by
      ext
      rw [Fin.val_add]
      dsimp [half]
      rw [show n / 2 + n / 2 = n by omega, Nat.mod_self]
    apply (cycleEquiv n hn).injective
    rw [cycleEquiv_fundamentalHarmonic_fin, cycleEquiv_fundamentalHarmonic_fin,
      cycleEquiv_rev_fin hn j, cycleEquiv_rev_fin hn i]
    calc
      cycleEquiv n hn i + cycleEquiv n hn j
        = cycleEquiv n hn j + cycleEquiv n hn i + (half + half) := by rw [hhalf, add_zero, add_comm]
      _ = (cycleEquiv n hn j + half) + (cycleEquiv n hn i + half) := by ac_rfl
  · intro i j
    let _ : NeZero n := ⟨i.pos.ne'⟩
    apply (cycleEquiv n hn).injective
    rw [cycleEquiv_fundamentalHarmonic_fin, cycleEquiv_rev_fin hn i,
      cycleEquiv_rev_fin hn (fundamentalHarmonic n hn i j),
      cycleEquiv_fundamentalHarmonic_fin]
    exact add_right_comm _ _ _

/-- `fundamentalHarmonic n hn` is a symmetric harmonic matrix for every even `n`. -/
theorem isSymmetricHarmonicMatrix_fundamentalHarmonic {n : ℕ} (hn : Even n) :
    IsSymmetricHarmonicMatrix (fundamentalHarmonic n hn) :=
  (isDihedralHarmonicMatrix_fundamentalHarmonic hn).isSymmetricHarmonicMatrix

/-- `fundamentalHarmonic n hn` is a harmonic matrix for every even `n`. -/
theorem isHarmonicMatrix_fundamentalHarmonic {n : ℕ} (hn : Even n) :
    IsHarmonicMatrix (fundamentalHarmonic n hn) :=
  (isDihedralHarmonicMatrix_fundamentalHarmonic hn).isHarmonicMatrix

/-- For every even `n`, there exists a harmonic matrix of order `n`. -/
theorem exists_isHarmonicMatrix_of_even {n : ℕ} (hn : Even n) :
    ∃ M : Matrix (Fin n) (Fin n) (Fin n), IsHarmonicMatrix M :=
  ⟨fundamentalHarmonic n hn, isHarmonicMatrix_fundamentalHarmonic hn⟩

/-- `harmonicFour` equals `fundamentalHarmonic 4`. -/
theorem harmonicFour_eq_fundamentalHarmonic :
    harmonicFour = fundamentalHarmonic 4 (by decide) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- `harmonicSix` equals `fundamentalHarmonic 6`. -/
theorem harmonicSix_eq_fundamentalHarmonic :
    harmonicSix = fundamentalHarmonic 6 (by decide) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

end DihedralAndExistence

/-! ### Iterative permutator generation and Appendix A–B verifications -/

section IterativeAndExamples

/-- The `n × n` matrix over `Fin n` generated iteratively from a permutation `P` by setting
row `i` to `(P⁻¹ ^ i) j`. -/
def iterPermMatrix {n : ℕ} (P : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) (Fin n) :=
  Matrix.of fun i j ↦ (P⁻¹ ^ i.val) j

/-- Entrywise evaluation of `iterPermMatrix P`. -/
@[simp, grind =]
lemma iterPermMatrix_apply {n : ℕ} (P : Equiv.Perm (Fin n)) (i j : Fin n) :
    iterPermMatrix P i j = (P⁻¹ ^ i.val) j :=
  rfl

/-- Row `i` of `iterPermMatrix P` (embedded into `ℕ`) equals the row-vector product of
`(0, 1, ..., n - 1)` with `(P.toPEquiv.toMatrix) ^ i.val`. -/
theorem iterPermMatrix_eq_vecMul {n : ℕ} (P : Equiv.Perm (Fin n)) (i : Fin n) :
    (fun k : Fin n ↦ k.val) ᵥ* ((P.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) ^ i.val) =
      fun j : Fin n ↦ (iterPermMatrix P i j).val := by
  rw [perm_toMatrix_pow, PEquiv.vecMul_toMatrix_toPEquiv]
  ext j
  simp [iterPermMatrix, inv_pow]

/-- `1`-indexed row-vector generation identity for `iterPermMatrix P`. -/
theorem iterPermMatrix_oneBased_eq_vecMul {n : ℕ} (P : Equiv.Perm (Fin n)) (i : Fin n) :
    (fun k : Fin n ↦ k.val + 1) ᵥ*
        ((P.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) ^ i.val) =
      fun j : Fin n ↦ (iterPermMatrix P i j).val + 1 := by
  rw [perm_toMatrix_pow, PEquiv.vecMul_toMatrix_toPEquiv]
  ext j
  simp [iterPermMatrix, inv_pow]

private lemma cycleEquiv_betaPerm_inv {n : ℕ} (hn : Even n) (y : Fin n) :
    cycleEquiv n hn ((betaPerm n hn)⁻¹ y) = (finRotate n)⁻¹ (cycleEquiv n hn y) := by
  apply (finRotate n).injective
  rw [← cycleEquiv_betaPerm hn]
  change cycleEquiv n hn ((betaPerm n hn) ((betaPerm n hn)⁻¹ y)) =
    (finRotate n) ((finRotate n)⁻¹ (cycleEquiv n hn y))
  rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma cycleEquiv_betaPerm_inv_pow {n : ℕ} (hn : Even n) (k : ℕ) (y : Fin n) :
    cycleEquiv n hn (((betaPerm n hn)⁻¹ ^ k) y) = ((finRotate n)⁻¹ ^ k) (cycleEquiv n hn y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      cycleEquiv_betaPerm_inv hn, ih]

private lemma finRotate_inv_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (hk : k < n) (z : Fin n) :
    ((finRotate n)⁻¹ ^ k) z = z - ⟨k, hk⟩ := by
  induction k with
  | zero =>
    have hz0 : (⟨0, hk⟩ : Fin n) = 0 := rfl
    rw [pow_zero, Equiv.Perm.one_apply, hz0, sub_zero]
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have h1 : 1 < n := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih hk', Equiv.Perm.inv_def, finRotate_symm_apply, sub_sub]
    congr 1
    ext
    change (k + (1 % n)) % n = k + 1
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk]

/-- The iterative matrix `iterPermMatrix (betaPerm n hn)` is isomorphic to
`fundamentalHarmonic n hn` via a row permutation and the identity symbol relabeling. -/
theorem matrixIso_iterPermMatrix_betaPerm {n : ℕ} (hn : Even n) :
    MatrixIso (iterPermMatrix (betaPerm n hn)) (fundamentalHarmonic n hn) := by
  rw [matrixIso_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨Equiv.refl (Fin 0), Equiv.refl (Fin 0), fun i ↦ i.elim0⟩
  · let _ : NeZero n := ⟨Nat.ne_of_gt hn0⟩
    let φ := cycleEquiv n hn
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ φ.symm (-i)
        invFun := fun i ↦ -(φ i)
        left_inv := fun i ↦ by simp
        right_inv := fun i ↦ by simp }
    refine ⟨Equiv.refl (Fin n), τ, fun i j ↦ ?_⟩
    apply φ.injective
    rw [Equiv.refl_apply, cycleEquiv_fundamentalHarmonic_fin]
    have hτ : φ (τ i) = -i := φ.apply_symm_apply (-i)
    rw [hτ]
    change -i + φ j = φ (((betaPerm n hn)⁻¹ ^ i.val) j)
    rw [cycleEquiv_betaPerm_inv_pow hn, finRotate_inv_pow_apply i.val i.isLt, Fin.eta,
      sub_eq_neg_add]

/-- For order `4`, the displacement tuple `(rhoDisp 4 0, rhoDisp 4 1, rhoDisp 4 2, rhoDisp 4 3)`
evaluates to `(1, 2, -2, -1)`. -/
theorem appendixA_rhoDisp_four :
    (rhoDisp 4 0, rhoDisp 4 1, rhoDisp 4 2, rhoDisp 4 3) = (1, 2, -2, -1) := by
  decide

/-- `betaPermMatrix 4` equals the explicit `4 × 4` permutation matrix for `(0 1 3 2)`. -/
theorem appendixA_betaPermMatrix_four :
    betaPermMatrix 4 (by decide) =
      ![![0, 1, 0, 0],
        ![0, 0, 0, 1],
        ![1, 0, 0, 0],
        ![0, 0, 1, 0]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- At order `4`, `fundamentalHarmonicRaw 4 * invertedBandMatrix 4` evaluates to the explicit
`1`-based `4 × 4` harmonic matrix. -/
theorem appendixB_fundamentalHarmonicNat_four :
    fundamentalHarmonicRaw 4 (by decide) * invertedBandMatrix 4 (by decide) =
      ![![1, 2, 3, 4],
        ![2, 4, 1, 3],
        ![3, 1, 4, 2],
        ![4, 3, 2, 1]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Applying an extra transpose to `fundamentalHarmonicRaw 4` before multiplying by
`invertedBandMatrix 4` does not equal `fundamentalHarmonicNat 4`. -/
theorem appendixB_transpose_mul_ne :
    (fundamentalHarmonicRaw 4 (by decide))ᵀ * invertedBandMatrix 4 (by decide) ≠
      fundamentalHarmonicNat 4 (by decide) := by
  intro h
  have h01 : ((fundamentalHarmonicRaw 4 (by decide))ᵀ *
      invertedBandMatrix 4 (by decide)) 0 1 =
      fundamentalHarmonicNat 4 (by decide) 0 1 :=
    congrFun (congrFun h 0) 1
  have h3 : ((fundamentalHarmonicRaw 4 (by decide))ᵀ *
      invertedBandMatrix 4 (by decide)) 0 1 = 3 := rfl
  have h2 : fundamentalHarmonicNat 4 (by decide) 0 1 = 2 := rfl
  omega

end IterativeAndExamples

end Papers.arxiv_2506_16414
