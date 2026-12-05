module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Christopher Jefferson,
   Struan McCartney, "Digraph-defined external difference families and new circular external
   difference families", arXiv:2504.20959, https://arxiv.org/abs/2504.20959v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2504_20959.Defs

/-!
# CEDFs in Non-Cyclic Abelian Groups and Non-Abelian Groups

This module formalizes Section 5.1.1 of Huczynska, Jefferson, and McCartney (`arXiv:2504.20959`),
constructing an infinite family of `(3l^2 + 1, 3, l, 1)`-circular external difference families in
non-cyclic, non-elementary-abelian groups `ZMod ((3l^2 + 1) / 2) × ZMod 2` for all `l ≡ 3 (mod 4)`,
its concrete instantiations at `l = 3` and `l = 7`, and the first non-abelian `(28, 3, 3, 1)`-CEDF
in the dihedral group `DihedralGroup 14` (`D_{28}`), under standard Lean axioms.

## Main declarations

- Infinite non-cyclic abelian family: `nonCyclicParamZ`, `nonCyclicModulus`, `nonCyclicBlock0`,
  `nonCyclicBlock1`, `nonCyclicBlock2`, `nonCyclicBlocks`, `card_nonCyclicGroup`,
  `natCard_nonCyclicGroup`, `not_isAddCyclic_nonCyclicGroup`,
  `exists_prime_nsmul_ne_zero_nonCyclicGroup`, `isCEDF_nonCyclicBlocks`,
  `isCEDF_nonCyclicBlocks_four_mul_add_three`, `card_nonCyclicBlocks`,
  `pairwise_disjoint_nonCyclicBlocks`, `isDigraphEDF_nonCyclicBlocks_orientedCycle`,
  `isEDF_nonCyclicBlocks`.
- Concrete non-cyclic abelian examples (`l = 3` and `l = 7`): `nonCyclicBlocks_three`,
  `addDiffMultiset_nonCyclicBlock1_nonCyclicBlock0_three`,
  `addDiffMultiset_nonCyclicBlock2_nonCyclicBlock1_three`,
  `addDiffMultiset_nonCyclicBlock0_nonCyclicBlock2_three`, `isCEDF_nonCyclicBlocks_three`,
  `nonCyclicBlocks_seven`, `isCEDF_nonCyclicBlocks_seven`.
- Non-abelian dihedral CEDF in `DihedralGroup 14`: `dihedral28Blocks`, `card_dihedralGroup_14`,
  `not_mulComm_dihedralGroup_14`, `not_isMulCommutative_dihedralGroup_14`,
  `orderOf_dihedralGroup_14_r_one`, `orderOf_dihedralGroup_14_sr_zero`,
  `dihedralGroup_14_sr_zero_conj_r_one`, `mulDiffMultiset_dihedral28Blocks_one_zero`,
  `mulDiffMultiset_dihedral28Blocks_two_one`, `mulDiffMultiset_dihedral28Blocks_zero_two`,
  `isMulCEDF_dihedral28Blocks`, `isMulDigraphEDF_dihedral28Blocks_orientedCycle`,
  `isMulEDF_dihedral28Blocks`.

## Source correspondence

- `HucJefMcCPaper_revArxiv.tex`:
  - Section 5.1.1 (`CEDFs in abelian non-cyclic groups and non-abelian groups`):
    - `\label{thm:noncyclic}`: `nonCyclicBlocks`, `not_isAddCyclic_nonCyclicGroup`,
      `exists_prime_nsmul_ne_zero_nonCyclicGroup`, `isCEDF_nonCyclicBlocks`,
      `isCEDF_nonCyclicBlocks_four_mul_add_three`.
    - Example (`l = 3` and `l = 7`): `nonCyclicBlocks_three`,
      `isCEDF_nonCyclicBlocks_three`, `nonCyclicBlocks_seven`, `isCEDF_nonCyclicBlocks_seven`.
    - Non-abelian `D_{28}` example: `dihedral28Blocks`, `isMulCEDF_dihedral28Blocks`.

## Formalization Notes

None in Section 5.1.1.
-/

@[expose] public section

namespace Papers.arxiv_2504_20959

open Finset

/-! ### 1. Arithmetic Parameters and Group Structure of `ZMod (nonCyclicModulus l) × ZMod 2` -/

section NonCyclicGroup

/-- Auxiliary step parameter `z = 3 * (l - 1)^2 / 4` for the non-cyclic abelian CEDF family. -/
def nonCyclicParamZ (l : ℕ) : ℕ := 3 * (l - 1) ^ 2 / 4

lemma nonCyclicParamZ_def (l : ℕ) : nonCyclicParamZ l = 3 * (l - 1) ^ 2 / 4 := rfl

/-- Cyclic factor modulus `(3 * l^2 + 1) / 2` for the ambient group `ZMod M × ZMod 2`. -/
def nonCyclicModulus (l : ℕ) : ℕ := (3 * l ^ 2 + 1) / 2

lemma nonCyclicModulus_def (l : ℕ) : nonCyclicModulus l = (3 * l ^ 2 + 1) / 2 := rfl

/-- Polynomial formula for `nonCyclicParamZ l` in terms of `q = l / 4` when `l % 4 = 3`. -/
lemma nonCyclicParamZ_eq_of_mod_four {l : ℕ} (hl : l % 4 = 3) :
    nonCyclicParamZ l = 12 * (l / 4) ^ 2 + 12 * (l / 4) + 3 := by
  let q := l / 4
  have hlq : l - 1 = 4 * q + 2 := by omega
  have hmul : 3 * (l - 1) ^ 2 = 4 * (12 * q ^ 2 + 12 * q + 3) := by rw [hlq]; ring
  rw [nonCyclicParamZ_def, hmul, Nat.mul_div_right _ (by omega)]

/-- Polynomial formula for `nonCyclicModulus l` in terms of `q = l / 4` when `l % 4 = 3`. -/
lemma nonCyclicModulus_eq_of_mod_four {l : ℕ} (hl : l % 4 = 3) :
    nonCyclicModulus l = 24 * (l / 4) ^ 2 + 36 * (l / 4) + 14 := by
  let q := l / 4
  have hlq : l = 4 * q + 3 := by omega
  have hmul : 3 * l ^ 2 + 1 = 2 * (24 * q ^ 2 + 36 * q + 14) := by rw [hlq]; ring
  rw [nonCyclicModulus_def, hmul, Nat.mul_div_right _ (by omega)]

/-- Exact doubling identity `2 * nonCyclicModulus l = 3 * l^2 + 1` when `l % 4 = 3`. -/
lemma two_mul_nonCyclicModulus {l : ℕ} (hl : l % 4 = 3) :
    2 * nonCyclicModulus l = 3 * l ^ 2 + 1 := by
  let q := l / 4
  have hlq : l = 4 * q + 3 := by omega
  rw [nonCyclicModulus_eq_of_mod_four hl]
  change 2 * (24 * q ^ 2 + 36 * q + 14) = 3 * l ^ 2 + 1
  rw [hlq]; ring

/-- When `l % 4 = 3`, `nonCyclicModulus l` is even. -/
lemma even_nonCyclicModulus {l : ℕ} (hl : l % 4 = 3) : Even (nonCyclicModulus l) := by
  rw [nonCyclicModulus_eq_of_mod_four hl]
  exact ⟨12 * (l / 4) ^ 2 + 18 * (l / 4) + 7, by ring⟩

/-- When `l % 4 = 3`, `nonCyclicModulus l ≥ 14 > 0`. -/
lemma nonCyclicModulus_pos {l : ℕ} (hl : l % 4 = 3) : 0 < nonCyclicModulus l := by
  rw [nonCyclicModulus_eq_of_mod_four hl]; positivity

/-- `NeZero` witness for `nonCyclicModulus l` from `l % 4 = 3`. -/
theorem neZero_nonCyclicModulus {l : ℕ} (hl : l % 4 = 3) : NeZero (nonCyclicModulus l) :=
  ⟨(nonCyclicModulus_pos hl).ne'⟩

/-- `nonCyclicModulus l` is nonzero for every nonzero `l : ℕ`. -/
instance instNeZeroNonCyclicModulus (l : ℕ) [NeZero l] : NeZero (nonCyclicModulus l) := by
  refine ⟨?_⟩
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hsq : 1 ≤ l ^ 2 := by nlinarith
  rw [nonCyclicModulus_def]
  omega

/-- Cardinality of `ZMod (nonCyclicModulus l) × ZMod 2` when `l % 4 = 3`. -/
theorem card_nonCyclicGroup {l : ℕ} [NeZero (nonCyclicModulus l)] (hl : l % 4 = 3) :
    Fintype.card (ZMod (nonCyclicModulus l) × ZMod 2) = 3 * l ^ 2 + 1 := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card, mul_comm, two_mul_nonCyclicModulus hl]

/-- `Nat.card` of `ZMod (nonCyclicModulus l) × ZMod 2` when `l % 4 = 3`. -/
theorem natCard_nonCyclicGroup {l : ℕ} (hl : l % 4 = 3) :
    Nat.card (ZMod (nonCyclicModulus l) × ZMod 2) = 3 * l ^ 2 + 1 := by
  let _ : NeZero (nonCyclicModulus l) := neZero_nonCyclicModulus hl
  rw [Nat.card_eq_fintype_card, card_nonCyclicGroup hl]

/-- Every element of `ZMod (nonCyclicModulus l) × ZMod 2` has scalar multiple `0` by
`nonCyclicModulus l` when `l % 4 = 3`. -/
theorem nonCyclicModulus_nsmul_eq_zero {l : ℕ} (hl : l % 4 = 3)
    (g : ZMod (nonCyclicModulus l) × ZMod 2) : nonCyclicModulus l • g = 0 := by
  rcases g with ⟨x, y⟩
  have hx : nonCyclicModulus l • x = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hy : nonCyclicModulus l • y = 0 := by
    obtain ⟨m, hm⟩ := even_nonCyclicModulus hl
    have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [nsmul_eq_mul, hm, ← two_mul, Nat.cast_mul, h20, zero_mul, zero_mul]
  rw [Prod.smul_mk, hx, hy]
  rfl

/-- For `l % 4 = 3`, the abelian group `ZMod (nonCyclicModulus l) × ZMod 2` is not cyclic. -/
theorem not_isAddCyclic_nonCyclicGroup {l : ℕ} (hl : l % 4 = 3) :
    ¬ IsAddCyclic (ZMod (nonCyclicModulus l) × ZMod 2) := by
  intro hcyc
  let M := nonCyclicModulus l
  have hM_pos : 0 < M := nonCyclicModulus_pos hl
  let _ : NeZero M := ⟨hM_pos.ne'⟩
  obtain ⟨x, hx⟩ := hcyc.exists_generator
  have hMx : (M : ℤ) • x = 0 := by
    rw [natCast_zsmul]
    exact nonCyclicModulus_nsmul_eq_zero hl x
  have hsub : (Finset.univ : Finset (ZMod M × ZMod 2)) ⊆
      (Finset.range M).image (fun k : ℕ ↦ k • x) := by
    intro y _
    obtain ⟨n, rfl⟩ := hx y
    let k : ℕ := (n : ZMod M).val
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (ZMod.val_lt (n : ZMod M)), ?_⟩
    have hzero : (((k : ℤ) - n : ℤ) : ZMod M) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, sub_self]
    obtain ⟨c, hc⟩ := (CharP.intCast_eq_zero_iff (ZMod M) M ((k : ℤ) - n)).mp hzero
    have hn_eq : n = (k : ℤ) - (M : ℤ) * c := by omega
    calc
      k • x = (k : ℤ) • x := (natCast_zsmul x k).symm
      _ = ((k : ℤ) - (M : ℤ) * c) • x := by
          rw [sub_zsmul, mul_comm, mul_zsmul, hMx, zsmul_zero]; simp
      _ = n • x := by rw [← hn_eq]
  have hcard_univ : #(Finset.univ : Finset (ZMod M × ZMod 2)) = 2 * M := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]
  have hle : 2 * M ≤ M := calc
    2 * M = #(Finset.univ : Finset (ZMod M × ZMod 2)) := hcard_univ.symm
    _ ≤ #((Finset.range M).image (fun k : ℕ ↦ k • x)) := Finset.card_le_card hsub
    _ ≤ #(Finset.range M) := Finset.card_image_le
    _ = M := Finset.card_range M
  omega

/-- For `l % 4 = 3`, `ZMod (nonCyclicModulus l) × ZMod 2` is not elementary abelian of any prime
exponent `p`. -/
theorem exists_prime_nsmul_ne_zero_nonCyclicGroup {l : ℕ} (hl : l % 4 = 3)
    (p : ℕ) (hp : p.Prime) :
    ∃ g : ZMod (nonCyclicModulus l) × ZMod 2, p • g ≠ 0 := by
  let M := nonCyclicModulus l
  have hM_ge : 14 ≤ M := by
    have heq := nonCyclicModulus_eq_of_mod_four hl
    change M = 24 * (l / 4) ^ 2 + 36 * (l / 4) + 14 at heq
    omega
  let _ : NeZero M := ⟨by omega⟩
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨((1 : ZMod M), (0 : ZMod 2)), fun h ↦ ?_⟩
    have h1 : (2 : ZMod M) = 0 := by simpa using congrArg Prod.fst h
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    omega
  · refine ⟨((0 : ZMod M), (1 : ZMod 2)), fun h ↦ ?_⟩
    have h2 : (p : ZMod 2) = 0 := by simpa using congrArg Prod.snd h
    have hdvd : 2 ∣ p := (ZMod.natCast_eq_zero_iff p 2).mp h2
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | hself
    · omega
    · exact hp2 hself.symm

end NonCyclicGroup

/-! ### 2. Block Family and Difference-Run Covering Lemmas -/

section BlocksAndRuns

/-- First block `A_0 = {(i, 0) | 0 ≤ i < l}` in `ZMod (nonCyclicModulus l) × ZMod 2`. -/
def nonCyclicBlock0 (l : ℕ) : Finset (ZMod (nonCyclicModulus l) × ZMod 2) :=
  (Finset.range l).image fun i : ℕ ↦ ((i : ZMod (nonCyclicModulus l)), (0 : ZMod 2))

lemma nonCyclicBlock0_def (l : ℕ) :
    nonCyclicBlock0 l =
      (Finset.range l).image fun i : ℕ ↦ ((i : ZMod (nonCyclicModulus l)), (0 : ZMod 2)) := rfl

@[simp, grind =]
lemma mem_nonCyclicBlock0_iff {l : ℕ} {x : ZMod (nonCyclicModulus l) × ZMod 2} :
    x ∈ nonCyclicBlock0 l ↔
      ∃ i < l, ((i : ZMod (nonCyclicModulus l)), (0 : ZMod 2)) = x := by
  simp [nonCyclicBlock0_def]

/-- Second block `A_1 = {(z(i - 1) - l - i, i + 1) | 0 ≤ i < l}` in
`ZMod (nonCyclicModulus l) × ZMod 2`. -/
def nonCyclicBlock1 (l : ℕ) : Finset (ZMod (nonCyclicModulus l) × ZMod 2) :=
  (Finset.range l).image fun i : ℕ ↦
    (((nonCyclicParamZ l : ZMod (nonCyclicModulus l)) * ((i : ZMod (nonCyclicModulus l)) - 1) -
      (l : ZMod (nonCyclicModulus l)) - (i : ZMod (nonCyclicModulus l))), ((i : ZMod 2) + 1))

lemma nonCyclicBlock1_def (l : ℕ) :
    nonCyclicBlock1 l =
      (Finset.range l).image fun i : ℕ ↦
        (((nonCyclicParamZ l : ZMod (nonCyclicModulus l)) *
          ((i : ZMod (nonCyclicModulus l)) - 1) - (l : ZMod (nonCyclicModulus l)) -
            (i : ZMod (nonCyclicModulus l))), ((i : ZMod 2) + 1)) := rfl

@[simp, grind =]
lemma mem_nonCyclicBlock1_iff {l : ℕ} {x : ZMod (nonCyclicModulus l) × ZMod 2} :
    x ∈ nonCyclicBlock1 l ↔
      ∃ i < l,
        (((nonCyclicParamZ l : ZMod (nonCyclicModulus l)) *
          ((i : ZMod (nonCyclicModulus l)) - 1) - (l : ZMod (nonCyclicModulus l)) -
            (i : ZMod (nonCyclicModulus l))), ((i : ZMod 2) + 1)) = x := by
  simp [nonCyclicBlock1_def]

/-- Third block `A_2 = {(z * i - l, i) | 0 ≤ i < l}` in `ZMod (nonCyclicModulus l) × ZMod 2`. -/
def nonCyclicBlock2 (l : ℕ) : Finset (ZMod (nonCyclicModulus l) × ZMod 2) :=
  (Finset.range l).image fun i : ℕ ↦
    (((nonCyclicParamZ l : ZMod (nonCyclicModulus l)) * (i : ZMod (nonCyclicModulus l)) -
      (l : ZMod (nonCyclicModulus l))), (i : ZMod 2))

lemma nonCyclicBlock2_def (l : ℕ) :
    nonCyclicBlock2 l =
      (Finset.range l).image fun i : ℕ ↦
        (((nonCyclicParamZ l : ZMod (nonCyclicModulus l)) * (i : ZMod (nonCyclicModulus l)) -
          (l : ZMod (nonCyclicModulus l))), (i : ZMod 2)) := rfl

@[simp, grind =]
lemma mem_nonCyclicBlock2_iff {l : ℕ} {x : ZMod (nonCyclicModulus l) × ZMod 2} :
    x ∈ nonCyclicBlock2 l ↔
      ∃ i < l,
        (((nonCyclicParamZ l : ZMod (nonCyclicModulus l)) * (i : ZMod (nonCyclicModulus l)) -
          (l : ZMod (nonCyclicModulus l))), (i : ZMod 2)) = x := by
  simp [nonCyclicBlock2_def]

/-- The `3`-block family `(A_0, A_1, A_2)` in `ZMod (nonCyclicModulus l) × ZMod 2`. -/
def nonCyclicBlocks (l : ℕ) : Fin 3 → Finset (ZMod (nonCyclicModulus l) × ZMod 2) :=
  ![nonCyclicBlock0 l, nonCyclicBlock1 l, nonCyclicBlock2 l]

lemma nonCyclicBlocks_def (l : ℕ) :
    nonCyclicBlocks l = ![nonCyclicBlock0 l, nonCyclicBlock1 l, nonCyclicBlock2 l] := rfl

@[simp] lemma nonCyclicBlocks_zero (l : ℕ) : nonCyclicBlocks l 0 = nonCyclicBlock0 l := rfl
@[simp] lemma nonCyclicBlocks_one (l : ℕ) : nonCyclicBlocks l 1 = nonCyclicBlock1 l := rfl
@[simp] lemma nonCyclicBlocks_two (l : ℕ) : nonCyclicBlocks l 2 = nonCyclicBlock2 l := rfl

private def nonCyclicDiffSum (l : ℕ) : Multiset (ZMod (nonCyclicModulus l) × ZMod 2) :=
  ∑ idx : Fin 3, addDiffMultiset (nonCyclicBlocks l (finShift 1 idx)) (nonCyclicBlocks l idx)

private lemma nonCyclicDiffSum_eq (l : ℕ) :
    nonCyclicDiffSum l =
      addDiffMultiset (nonCyclicBlock1 l) (nonCyclicBlock0 l) +
        addDiffMultiset (nonCyclicBlock2 l) (nonCyclicBlock1 l) +
        addDiffMultiset (nonCyclicBlock0 l) (nonCyclicBlock2 l) := by
  have hs0 : finShift 1 (0 : Fin 3) = 1 := by decide
  have hs1 : finShift 1 (1 : Fin 3) = 2 := by decide
  have hs2 : finShift 1 (2 : Fin 3) = 0 := by decide
  rw [nonCyclicDiffSum, Fin.sum_univ_three, hs0, hs1, hs2, nonCyclicBlocks_zero,
    nonCyclicBlocks_one, nonCyclicBlocks_two, add_assoc]

private lemma zmod_intCast_eq_of_add_mul {M : ℕ} {a u c : ℤ} (h : a = u + c * (M : ℤ)) :
    (a : ZMod M) = (u : ZMod M) := by
  rw [h]; push_cast; simp

private lemma zmod2_sub_add_one (a b : ZMod 2) : a - (b + 1) = a - b + 1 := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma zmod2_zero_sub (b : ZMod 2) : (0 : ZMod 2) - b = b := by
  fin_cases b <;> rfl

private lemma intCast_two_mul_zmod2 (m : ℤ) : ((2 * m : ℤ) : ZMod 2) = 0 := by
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [Int.cast_mul, h2, zero_mul]

private lemma intCast_two_mul_add_one_zmod2 (m : ℤ) : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by
  rw [Int.cast_add, intCast_two_mul_zmod2, zero_add, Int.cast_one]

private lemma natCast_two_mul_zmod2 (m : ℕ) : ((2 * m : ℕ) : ZMod 2) = 0 := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [Nat.cast_mul, h2, zero_mul]

private lemma natCast_two_mul_add_one_zmod2 (m : ℕ) : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
  rw [Nat.cast_add, natCast_two_mul_zmod2, zero_add, Nat.cast_one]

/-- Horizontal difference run in `addDiffMultiset (nonCyclicBlock1 l) (nonCyclicBlock0 l)`. -/
private lemma mem_nonCyclicDiff_run10 {l : ℕ} {i : ℕ} (hi : i < l) {u c L R : ℤ}
    (hL : (nonCyclicParamZ l : ℤ) * ((i : ℤ) - 1) - 2 * (l : ℤ) + 1 - (i : ℤ) =
      L + c * (nonCyclicModulus l : ℤ))
    (hR : L + ((l : ℤ) - 1) = R) (huL : L ≤ u) (huR : u ≤ R) :
    ((u : ZMod (nonCyclicModulus l)), ((i : ZMod 2) + 1)) ∈ nonCyclicDiffSum l := by
  rw [nonCyclicDiffSum_eq]
  apply Multiset.mem_add.mpr; left; apply Multiset.mem_add.mpr; left
  rw [mem_addDiffMultiset_iff]
  let j : ℕ := (R - u).toNat
  have hj_eq : (j : ℤ) = R - u := Int.toNat_of_nonneg (by omega)
  have hj_lt : j < l := by omega
  refine ⟨_, mem_nonCyclicBlock1_iff.mpr ⟨i, hi, rfl⟩,
    _, mem_nonCyclicBlock0_iff.mpr ⟨j, hj_lt, rfl⟩, ?_⟩
  rw [← sub_eq_add_neg, Prod.mk_sub_mk]
  refine Prod.ext ?_ (sub_zero _)
  have hcast : (((nonCyclicParamZ l : ℤ) * ((i : ℤ) - 1) - (l : ℤ) - (i : ℤ) - (j : ℤ) : ℤ) :
      ZMod (nonCyclicModulus l)) = (u : ZMod (nonCyclicModulus l)) := by
    refine zmod_intCast_eq_of_add_mul (c := c) ?_
    rw [hj_eq, ← hR]; linarith
  simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hcast

/-- Diagonal difference run in `addDiffMultiset (nonCyclicBlock2 l) (nonCyclicBlock1 l)` for
`k ≤ 0`. -/
private lemma mem_nonCyclicDiff_run21_nonpos {l : ℕ} {k : ℤ} (hk_hi : k ≤ 0) {u c L R : ℤ}
    (hL : (nonCyclicParamZ l : ℤ) * k + 1 - k = L + c * (nonCyclicModulus l : ℤ))
    (hR : L + ((l : ℤ) + k - 2) = R) (huL : L ≤ u) (huR : u ≤ R) :
    ((u : ZMod (nonCyclicModulus l)), (k : ZMod 2)) ∈ nonCyclicDiffSum l := by
  rw [nonCyclicDiffSum_eq]; apply Multiset.mem_add.mpr; left; apply Multiset.mem_add.mpr; right
  rw [mem_addDiffMultiset_iff]
  let j : ℕ := (u - L + (1 - k)).toNat
  have hj_eq : (j : ℤ) = u - L + (1 - k) := Int.toNat_of_nonneg (by omega)
  let i : ℕ := (u - L).toNat
  have hi_eq : (i : ℤ) = u - L := Int.toNat_of_nonneg (by omega)
  refine ⟨_, mem_nonCyclicBlock2_iff.mpr ⟨i, by omega, rfl⟩,
    _, mem_nonCyclicBlock1_iff.mpr ⟨j, by omega, rfl⟩, ?_⟩
  rw [← sub_eq_add_neg, Prod.mk_sub_mk]
  have hij : (i : ℤ) - (j : ℤ) + 1 = k := by omega
  refine Prod.ext ?_ (by rw [zmod2_sub_add_one, ← hij]; push_cast; rfl)
  have hcast : (((nonCyclicParamZ l : ℤ) * (i : ℤ) - (l : ℤ) -
      ((nonCyclicParamZ l : ℤ) * ((j : ℤ) - 1) - (l : ℤ) - (j : ℤ)) : ℤ) :
      ZMod (nonCyclicModulus l)) = (u : ZMod (nonCyclicModulus l)) := by
    refine zmod_intCast_eq_of_add_mul (c := c) ?_
    have hlin : (nonCyclicParamZ l : ℤ) * (i : ℤ) - (l : ℤ) -
        ((nonCyclicParamZ l : ℤ) * ((j : ℤ) - 1) - (l : ℤ) - (j : ℤ)) =
        (nonCyclicParamZ l : ℤ) * ((i : ℤ) - (j : ℤ) + 1) + (j : ℤ) := by ring
    rw [hlin, hij, hj_eq]; linarith
  simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hcast

/-- Diagonal difference run in `addDiffMultiset (nonCyclicBlock2 l) (nonCyclicBlock1 l)` for
`1 ≤ k`. -/
private lemma mem_nonCyclicDiff_run21_pos {l : ℕ} {k : ℤ} (hk_lo : 1 ≤ k) {u c L R : ℤ}
    (hL : (nonCyclicParamZ l : ℤ) * k = L + c * (nonCyclicModulus l : ℤ))
    (hR : L + ((l : ℤ) - k) = R) (huL : L ≤ u) (huR : u ≤ R) :
    ((u : ZMod (nonCyclicModulus l)), (k : ZMod 2)) ∈ nonCyclicDiffSum l := by
  rw [nonCyclicDiffSum_eq]; apply Multiset.mem_add.mpr; left; apply Multiset.mem_add.mpr; right
  rw [mem_addDiffMultiset_iff]
  let j : ℕ := (u - L).toNat
  have hj_eq : (j : ℤ) = u - L := Int.toNat_of_nonneg (by omega)
  let i : ℕ := (u - L + k - 1).toNat
  have hi_eq : (i : ℤ) = u - L + k - 1 := Int.toNat_of_nonneg (by omega)
  refine ⟨_, mem_nonCyclicBlock2_iff.mpr ⟨i, by omega, rfl⟩,
    _, mem_nonCyclicBlock1_iff.mpr ⟨j, by omega, rfl⟩, ?_⟩
  rw [← sub_eq_add_neg, Prod.mk_sub_mk]
  have hij : (i : ℤ) - (j : ℤ) + 1 = k := by omega
  refine Prod.ext ?_ (by rw [zmod2_sub_add_one, ← hij]; push_cast; rfl)
  have hcast : (((nonCyclicParamZ l : ℤ) * (i : ℤ) - (l : ℤ) -
      ((nonCyclicParamZ l : ℤ) * ((j : ℤ) - 1) - (l : ℤ) - (j : ℤ)) : ℤ) :
      ZMod (nonCyclicModulus l)) = (u : ZMod (nonCyclicModulus l)) := by
    refine zmod_intCast_eq_of_add_mul (c := c) ?_
    have hlin : (nonCyclicParamZ l : ℤ) * (i : ℤ) - (l : ℤ) -
        ((nonCyclicParamZ l : ℤ) * ((j : ℤ) - 1) - (l : ℤ) - (j : ℤ)) =
        (nonCyclicParamZ l : ℤ) * ((i : ℤ) - (j : ℤ) + 1) + (j : ℤ) := by ring
    rw [hlin, hij, hj_eq]; linarith
  simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hcast

/-- Vertical difference run in `addDiffMultiset (nonCyclicBlock0 l) (nonCyclicBlock2 l)`. -/
private lemma mem_nonCyclicDiff_run02 {l : ℕ} {j : ℕ} (hj : j < l) {u c L R : ℤ}
    (hL : -(nonCyclicParamZ l : ℤ) * (j : ℤ) + (l : ℤ) = L + c * (nonCyclicModulus l : ℤ))
    (hR : L + ((l : ℤ) - 1) = R) (huL : L ≤ u) (huR : u ≤ R) :
    ((u : ZMod (nonCyclicModulus l)), (j : ZMod 2)) ∈ nonCyclicDiffSum l := by
  rw [nonCyclicDiffSum_eq]; apply Multiset.mem_add.mpr; right; rw [mem_addDiffMultiset_iff]
  let i : ℕ := (u - L).toNat
  have hi_eq : (i : ℤ) = u - L := Int.toNat_of_nonneg (by omega)
  refine ⟨_, mem_nonCyclicBlock0_iff.mpr ⟨i, by omega, rfl⟩,
    _, mem_nonCyclicBlock2_iff.mpr ⟨j, hj, rfl⟩, ?_⟩
  rw [← sub_eq_add_neg, Prod.mk_sub_mk]
  refine Prod.ext ?_ (zmod2_zero_sub _)
  have hcast : (((i : ℤ) - ((nonCyclicParamZ l : ℤ) * (j : ℤ) - (l : ℤ)) : ℤ) :
      ZMod (nonCyclicModulus l)) = (u : ZMod (nonCyclicModulus l)) := by
    refine zmod_intCast_eq_of_add_mul (c := c) (by rw [hi_eq]; linarith)
  simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hcast

/-- Every `((u : ZMod M), 0)` with `1 ≤ u < M` occurs in `nonCyclicDiffSum l` when `l % 4 = 3`. -/
private lemma mem_nonCyclicDiff_snd_zero {l : ℕ} (hl : l % 4 = 3) {u : ℕ} (hu1 : 1 ≤ u)
    (huM : u < nonCyclicModulus l) :
    ((u : ZMod (nonCyclicModulus l)), (0 : ZMod 2)) ∈ nonCyclicDiffSum l := by
  obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, q = l / 4 := ⟨_, rfl⟩
  have hlq : l = 4 * q + 3 := by omega
  have hz : nonCyclicParamZ l = 12 * q ^ 2 + 12 * q + 3 := hq_eq ▸ nonCyclicParamZ_eq_of_mod_four hl
  have hM : nonCyclicModulus l = 24 * q ^ 2 + 36 * q + 14 :=
    hq_eq ▸ nonCyclicModulus_eq_of_mod_four hl
  rw [(Int.cast_natCast u).symm]
  by_cases hu_main : u ≤ nonCyclicModulus l - l - 1
  · have hbound : u - 1 < (2 * q + 1) * (3 * l + 1) := by
      have hprod : (2 * q + 1) * (3 * l + 1) = nonCyclicModulus l - l - 1 := by
        rw [hM, hlq, show 24 * q ^ 2 + 36 * q + 14 - (4 * q + 3) - 1 =
          24 * q ^ 2 + 32 * q + 10 by omega]; ring
      omega
    obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = (u - 1) / (3 * l + 1) := ⟨_, rfl⟩
    have hs_le : s ≤ 2 * q := by
      have : s < 2 * q + 1 := hs_def ▸ (Nat.div_lt_iff_lt_mul (by omega)).mpr hbound; omega
    have hs_lo : (3 * l + 1) * s + 1 ≤ u := by
      have h1 := Nat.div_add_mod (u - 1) (3 * l + 1); rw [← hs_def] at h1; omega
    have hs_hi : u ≤ (3 * l + 1) * (s + 1) := by
      have h1 := Nat.div_add_mod (u - 1) (3 * l + 1)
      have h2 : (u - 1) % (3 * l + 1) < 3 * l + 1 := Nat.mod_lt _ (by omega)
      have h3 : (3 * l + 1) * (s + 1) = (3 * l + 1) * s + (3 * l + 1) := by ring
      rw [← hs_def] at h1; omega
    obtain ⟨A, hA_eq⟩ : ∃ A : ℤ, A = ((3 * l + 1 : ℕ) : ℤ) * (s : ℤ) := ⟨_, rfl⟩
    have huA_lo : A + 1 ≤ (u : ℤ) := by
      have h1 : (((3 * l + 1) * s + 1 : ℕ) : ℤ) ≤ (u : ℤ) := Int.ofNat_le.mpr hs_lo
      push_cast at h1 hA_eq; linarith
    have huA_hi : (u : ℤ) ≤ A + 12 * (q : ℤ) + 10 := by
      have hstep : (3 * l + 1) * (s + 1) = (3 * l + 1) * s + 12 * q + 10 := by rw [hlq]; ring
      have h1 : (u : ℤ) ≤ (((3 * l + 1) * (s + 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hs_hi
      rw [hstep] at h1; push_cast at h1 hA_eq; linarith
    have hA_def : A = (12 * (q : ℤ) + 10) * (s : ℤ) := by rw [hA_eq, hlq]; push_cast; ring
    by_cases h1 : (u : ℤ) ≤ A - 2 * (s : ℤ) + 4 * (q : ℤ) + 2
    · rw [show (0 : ZMod 2) = ((-2 * (s : ℤ) : ℤ) : ZMod 2) by
        rw [show (-2 * (s : ℤ) : ℤ) = 2 * (-(s : ℤ)) by ring, intCast_two_mul_zmod2]]
      refine mem_nonCyclicDiff_run21_nonpos (k := -2 * (s : ℤ)) (by omega) (c := -(s : ℤ))
        (L := A + 1) (R := A - 2 * (s : ℤ) + 4 * (q : ℤ) + 2) ?_ (by omega) huA_lo h1
      rw [hz, hM, hA_def]; push_cast; ring
    · by_cases h2 : (u : ℤ) ≤ A - 2 * (s : ℤ) + 8 * (q : ℤ) + 5
      · rw [← natCast_two_mul_zmod2 s]
        refine mem_nonCyclicDiff_run02 (j := 2 * s) (by omega) (c := -(s : ℤ))
          (L := A - 2 * (s : ℤ) + 4 * (q : ℤ) + 3) (R := A - 2 * (s : ℤ) + 8 * (q : ℤ) + 5)
          ?_ (by omega) (by omega) h2
        rw [hz, hM, hlq, hA_def]; push_cast; ring
      · by_cases h3 : (u : ℤ) ≤ A + 8 * (q : ℤ) + 7
        · let k : ℤ := 4 * (q : ℤ) + 2 - 2 * (s : ℤ)
          rw [show (0 : ZMod 2) = (k : ZMod 2) by
            rw [show k = 2 * (2 * (q : ℤ) + 1 - (s : ℤ)) by dsimp [k]; ring, intCast_two_mul_zmod2]]
          refine mem_nonCyclicDiff_run21_pos (k := k) (by omega) (c := 2 * (q : ℤ) - (s : ℤ))
            (L := A - 2 * (s : ℤ) + 8 * (q : ℤ) + 6) (R := A + 8 * (q : ℤ) + 7) ?_
            (by omega) (by omega) h3
          dsimp [k]; rw [hz, hM, hA_def]; push_cast; ring
        · let i : ℕ := 4 * q + 1 - 2 * s
          have hi_eq : (i : ℤ) = 4 * (q : ℤ) + 1 - 2 * (s : ℤ) := by omega
          have hi2 : ((i : ZMod 2) + 1) = 0 := by
            have hcast : ((i + 1 : ℕ) : ZMod 2) = 0 := by
              rw [show i + 1 = 2 * (2 * q + 1 - s) by omega]; exact natCast_two_mul_zmod2 _
            simpa [Nat.cast_add] using hcast
          rw [← hi2]
          refine mem_nonCyclicDiff_run10 (i := i) (by omega) (c := 2 * (q : ℤ) - (s : ℤ) - 1)
            (L := A + 8 * (q : ℤ) + 8) (R := A + 12 * (q : ℤ) + 10) ?_ (by omega) (by omega) huA_hi
          rw [hz, hM, hlq, hi_eq, hA_def]; push_cast; ring
  · let j : ℕ := 4 * q + 2
    rw [show (0 : ZMod 2) = (j : ZMod 2) by
      rw [show j = 2 * (2 * q + 1) by dsimp [j]; ring, natCast_two_mul_zmod2]]
    refine mem_nonCyclicDiff_run02 (j := j) (by omega) (c := -(2 * (q : ℤ) + 1))
      (L := (nonCyclicModulus l : ℤ) - (l : ℤ)) (R := (nonCyclicModulus l : ℤ) - 1) ?_
      (by omega) (by omega) (by omega)
    dsimp [j]; rw [hz, hM, hlq]; push_cast; ring

/-- Every `((u : ZMod M), 1)` with `u < M` occurs in `nonCyclicDiffSum l` when `l % 4 = 3`. -/
private lemma mem_nonCyclicDiff_snd_one {l : ℕ} (hl : l % 4 = 3) {u : ℕ}
    (huM : u < nonCyclicModulus l) :
    ((u : ZMod (nonCyclicModulus l)), (1 : ZMod 2)) ∈ nonCyclicDiffSum l := by
  obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, q = l / 4 := ⟨_, rfl⟩
  have hlq : l = 4 * q + 3 := by omega
  have hz : nonCyclicParamZ l = 12 * q ^ 2 + 12 * q + 3 := hq_eq ▸ nonCyclicParamZ_eq_of_mod_four hl
  have hM : nonCyclicModulus l = 24 * q ^ 2 + 36 * q + 14 :=
    hq_eq ▸ nonCyclicModulus_eq_of_mod_four hl
  rw [(Int.cast_natCast u).symm]
  by_cases hb1 : u < (3 * l - 1) * q
  · obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = u / (3 * l - 1) := ⟨_, rfl⟩
    have hs_lt : s < q :=
      hs_def ▸ (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hb1)
    have hs_lo : (3 * l - 1) * s ≤ u := by
      have h1 := Nat.div_add_mod u (3 * l - 1); rw [← hs_def] at h1; omega
    have hs_hi : u < (3 * l - 1) * (s + 1) := by
      have h1 := Nat.div_add_mod u (3 * l - 1)
      have h2 : u % (3 * l - 1) < 3 * l - 1 := Nat.mod_lt _ (by omega)
      have h3 : (3 * l - 1) * (s + 1) = (3 * l - 1) * s + (3 * l - 1) := by ring
      rw [← hs_def] at h1; omega
    obtain ⟨B, hB_eq⟩ : ∃ B : ℤ, B = ((3 * l - 1 : ℕ) : ℤ) * (s : ℤ) := ⟨_, rfl⟩
    have hB_def : B = (12 * (q : ℤ) + 8) * (s : ℤ) := by
      rw [hB_eq, show 3 * l - 1 = 12 * q + 8 by omega]; push_cast; ring
    have huB_lo : B ≤ (u : ℤ) := by
      have h1 : (((3 * l - 1) * s : ℕ) : ℤ) ≤ (u : ℤ) := Int.ofNat_le.mpr hs_lo
      push_cast at h1; rw [hB_eq]; exact h1
    have huB_hi : (u : ℤ) ≤ B + 12 * (q : ℤ) + 7 := by
      have hstep : (3 * l - 1) * (s + 1) = (3 * l - 1) * s + 12 * q + 8 := by
        rw [show 3 * l - 1 = 12 * q + 8 by omega]; ring
      have h1 : (u : ℤ) < (((3 * l - 1) * (s + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hs_hi
      rw [hstep] at h1; push_cast at h1; rw [← hB_eq] at h1; omega
    by_cases h1 : (u : ℤ) ≤ B + 4 * (q : ℤ) + 2
    · let j : ℕ := 2 * q + 1 + 2 * s
      rw [show (1 : ZMod 2) = (j : ZMod 2) by
        rw [show j = 2 * (q + s) + 1 by dsimp [j]; ring, natCast_two_mul_add_one_zmod2]]
      refine mem_nonCyclicDiff_run02 (j := j) (by omega) (c := -((q : ℤ) + (s : ℤ)))
        (L := B) (R := B + 4 * (q : ℤ) + 2) ?_ (by omega) huB_lo h1
      dsimp [j]; rw [hz, hM, hlq, hB_def]; push_cast; ring
    · by_cases h2 : (u : ℤ) ≤ B + 2 * (s : ℤ) + 6 * (q : ℤ) + 5
      · let k : ℤ := 2 * (q : ℤ) + 1 - 2 * (s : ℤ)
        rw [show (1 : ZMod 2) = (k : ZMod 2) by
          rw [show k = 2 * ((q : ℤ) - (s : ℤ)) + 1 by dsimp [k]; ring,
            intCast_two_mul_add_one_zmod2]]
        refine mem_nonCyclicDiff_run21_pos (k := k) (by omega) (c := (q : ℤ) - (s : ℤ))
          (L := B + 4 * (q : ℤ) + 3) (R := B + 2 * (s : ℤ) + 6 * (q : ℤ) + 5) ?_
          (by omega) (by omega) h2
        dsimp [k]; rw [hz, hM, hB_def]; push_cast; ring
      · by_cases h3 : (u : ℤ) ≤ B + 2 * (s : ℤ) + 10 * (q : ℤ) + 8
        · let i : ℕ := 2 * q - 2 * s
          have hi_eq : (i : ℤ) = 2 * (q : ℤ) - 2 * (s : ℤ) := by omega
          rw [show (1 : ZMod 2) = (i : ZMod 2) + 1 by
            rw [show i = 2 * (q - s) by omega, natCast_two_mul_zmod2, zero_add]]
          refine mem_nonCyclicDiff_run10 (i := i) (by omega) (c := (q : ℤ) - (s : ℤ) - 1)
            (L := B + 2 * (s : ℤ) + 6 * (q : ℤ) + 6)
            (R := B + 2 * (s : ℤ) + 10 * (q : ℤ) + 8) ?_ (by omega) (by omega) h3
          rw [hz, hM, hlq, hi_eq, hB_def]; push_cast; ring
        · let k : ℤ := -(2 * (q : ℤ) + 3) - 2 * (s : ℤ)
          rw [show (1 : ZMod 2) = (k : ZMod 2) by
            rw [show k = 2 * (-(q : ℤ) - (s : ℤ) - 2) + 1 by dsimp [k]; ring,
              intCast_two_mul_add_one_zmod2]]
          refine mem_nonCyclicDiff_run21_nonpos (k := k) (by omega) (c := -((q : ℤ) + (s : ℤ) + 1))
            (L := B + 2 * (s : ℤ) + 10 * (q : ℤ) + 9) (R := B + 12 * (q : ℤ) + 7) ?_
            (by omega) (by omega) huB_hi
          dsimp [k]; rw [hz, hM, hB_def]; push_cast; ring
  · obtain ⟨Q2, hQ2_eq⟩ : ∃ Q2 : ℤ, Q2 = 12 * (q : ℤ) ^ 2 := ⟨_, rfl⟩
    have hQ2_lo : Q2 + 8 * (q : ℤ) ≤ (u : ℤ) := by
      have h1 : (12 * q + 8) * q ≤ u := by rw [show 12 * q + 8 = 3 * l - 1 by omega]; omega
      have h2 : (((12 * q + 8) * q : ℕ) : ℤ) ≤ (u : ℤ) := Int.ofNat_le.mpr h1
      push_cast at h2; linarith [hQ2_eq]
    by_cases hb2 : (u : ℤ) ≤ Q2 + 20 * (q : ℤ) + 8
    · by_cases h1 : (u : ℤ) ≤ Q2 + 12 * (q : ℤ) + 2
      · let j : ℕ := 4 * q + 1
        rw [show (1 : ZMod 2) = (j : ZMod 2) by
          rw [show j = 2 * (2 * q) + 1 by dsimp [j]; ring, natCast_two_mul_add_one_zmod2]]
        refine mem_nonCyclicDiff_run02 (j := j) (by omega) (c := -2 * (q : ℤ))
          (L := Q2 + 8 * (q : ℤ)) (R := Q2 + 12 * (q : ℤ) + 2) ?_ (by omega) hQ2_lo h1
        dsimp [j]; rw [hz, hM, hlq, hQ2_eq]; push_cast; ring
      · by_cases h2 : (u : ℤ) ≤ Q2 + 16 * (q : ℤ) + 5
        · rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl]
          refine mem_nonCyclicDiff_run21_pos (k := 1) (by omega) (c := 0)
            (L := Q2 + 12 * (q : ℤ) + 3) (R := Q2 + 16 * (q : ℤ) + 5) ?_ (by omega) (by omega) h2
          rw [hz, hQ2_eq]; push_cast; ring
        · rw [show (1 : ZMod 2) = ((0 : ℕ) : ZMod 2) + 1 by simp]
          refine mem_nonCyclicDiff_run10 (i := 0) (by omega) (c := -1)
            (L := Q2 + 16 * (q : ℤ) + 6) (R := Q2 + 20 * (q : ℤ) + 8) ?_ (by omega) (by omega) hb2
          rw [hz, hM, hlq, hQ2_eq]; push_cast; ring
    · obtain ⟨baseNat, hbaseNat_eq⟩ : ∃ baseNat : ℕ, baseNat = 12 * q ^ 2 + 20 * q + 9 := ⟨_, rfl⟩
      have hbase_cast : (baseNat : ℤ) = Q2 + 20 * (q : ℤ) + 9 := by
        rw [hbaseNat_eq, hQ2_eq]; push_cast; ring
      have hu_ge_base : baseNat ≤ u := Int.ofNat_le.mp (by omega)
      by_cases hb3 : u < baseNat + (3 * l - 1) * q
      · obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = (u - baseNat) / (3 * l - 1) := ⟨_, rfl⟩
        have hs_lt : s < q := hs_def ▸ (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by rw [mul_comm]; omega)
        have hs_lo : baseNat + (3 * l - 1) * s ≤ u := by
          have h1 := Nat.div_add_mod (u - baseNat) (3 * l - 1); rw [← hs_def] at h1; omega
        have hs_hi : u < baseNat + (3 * l - 1) * (s + 1) := by
          have h1 := Nat.div_add_mod (u - baseNat) (3 * l - 1)
          have h2 : (u - baseNat) % (3 * l - 1) < 3 * l - 1 := Nat.mod_lt _ (by omega)
          have h3 : (3 * l - 1) * (s + 1) = (3 * l - 1) * s + (3 * l - 1) := by ring
          rw [← hs_def] at h1; omega
        obtain ⟨B, hB_eq⟩ : ∃ B : ℤ, B = ((3 * l - 1 : ℕ) : ℤ) * (s : ℤ) := ⟨_, rfl⟩
        have hbase_def : (baseNat : ℤ) = 12 * (q : ℤ) ^ 2 + 20 * (q : ℤ) + 9 := by
          rw [hbaseNat_eq]; push_cast; ring
        have hB_def : B = (12 * (q : ℤ) + 8) * (s : ℤ) := by
          rw [hB_eq, show 3 * l - 1 = 12 * q + 8 by omega]; push_cast; ring
        have huB_lo : (baseNat : ℤ) + B ≤ (u : ℤ) := by
          have h1 : ((baseNat + (3 * l - 1) * s : ℕ) : ℤ) ≤ (u : ℤ) := Int.ofNat_le.mpr hs_lo
          push_cast at h1; rw [hB_eq]; exact h1
        have huB_hi : (u : ℤ) ≤ (baseNat : ℤ) + B + 12 * (q : ℤ) + 7 := by
          have hstep : baseNat + (3 * l - 1) * (s + 1) =
              baseNat + (3 * l - 1) * s + 12 * q + 8 := by
            rw [show 3 * l - 1 = 12 * q + 8 by omega]; ring
          have h1 : (u : ℤ) < ((baseNat + (3 * l - 1) * (s + 1) : ℕ) : ℤ) :=
            Int.ofNat_lt.mpr hs_hi
          rw [hstep] at h1; push_cast at h1; rw [← hB_eq] at h1; omega
        by_cases h1 : (u : ℤ) ≤ (baseNat : ℤ) + B + 2 * (s : ℤ)
        · let k : ℤ := 4 * (q : ℤ) + 3 - 2 * (s : ℤ)
          rw [show (1 : ZMod 2) = (k : ZMod 2) by
            rw [show k = 2 * (2 * (q : ℤ) + 1 - (s : ℤ)) + 1 by dsimp [k]; ring,
              intCast_two_mul_add_one_zmod2]]
          refine mem_nonCyclicDiff_run21_pos (k := k) (by omega) (c := 2 * (q : ℤ) - (s : ℤ))
            (L := (baseNat : ℤ) + B) (R := (baseNat : ℤ) + B + 2 * (s : ℤ)) ?_ (by omega) huB_lo h1
          dsimp [k]; rw [hz, hM, hbase_def, hB_def]; push_cast; ring
        · by_cases h2 : (u : ℤ) ≤ (baseNat : ℤ) + B + 2 * (s : ℤ) + 4 * (q : ℤ) + 3
          · let i : ℕ := 4 * q + 2 - 2 * s
            have hi_eq : (i : ℤ) = 4 * (q : ℤ) + 2 - 2 * (s : ℤ) := by omega
            rw [show (1 : ZMod 2) = (i : ZMod 2) + 1 by
              rw [show i = 2 * (2 * q + 1 - s) by omega, natCast_two_mul_zmod2, zero_add]]
            refine mem_nonCyclicDiff_run10 (i := i) (by omega) (c := 2 * (q : ℤ) - (s : ℤ) - 1)
              (L := (baseNat : ℤ) + B + 2 * (s : ℤ) + 1)
              (R := (baseNat : ℤ) + B + 2 * (s : ℤ) + 4 * (q : ℤ) + 3) ?_ (by omega) (by omega) h2
            rw [hz, hM, hlq, hi_eq, hbase_def, hB_def]; push_cast; ring
          · by_cases h3 : (u : ℤ) ≤ (baseNat : ℤ) + B + 8 * (q : ℤ) + 4
            · let k : ℤ := -1 - 2 * (s : ℤ)
              rw [show (1 : ZMod 2) = (k : ZMod 2) by
                rw [show k = 2 * (-(s : ℤ) - 1) + 1 by dsimp [k]; ring,
                  intCast_two_mul_add_one_zmod2]]
              refine mem_nonCyclicDiff_run21_nonpos (k := k) (by omega) (c := -((s : ℤ) + 1))
                (L := (baseNat : ℤ) + B + 2 * (s : ℤ) + 4 * (q : ℤ) + 4)
                (R := (baseNat : ℤ) + B + 8 * (q : ℤ) + 4) ?_ (by omega) (by omega) h3
              dsimp [k]; rw [hz, hM, hbase_def, hB_def]; push_cast; ring
            · let j : ℕ := 1 + 2 * s
              rw [show (1 : ZMod 2) = (j : ZMod 2) by
                rw [show j = 2 * s + 1 by ring, natCast_two_mul_add_one_zmod2]]
              refine mem_nonCyclicDiff_run02 (j := j) (by omega) (c := -((s : ℤ) + 1))
                (L := (baseNat : ℤ) + B + 8 * (q : ℤ) + 5)
                (R := (baseNat : ℤ) + B + 12 * (q : ℤ) + 7) ?_ (by omega) (by omega) huB_hi
              dsimp [j]; rw [hz, hM, hlq, hbase_def, hB_def]; push_cast; ring
      · have hQ4_lo : 2 * Q2 + 28 * (q : ℤ) + 9 ≤ (u : ℤ) := by
          have h1 : baseNat + (3 * l - 1) * q = 24 * q ^ 2 + 28 * q + 9 := by
            rw [hbaseNat_eq, show 3 * l - 1 = 12 * q + 8 by omega]; ring
          have h2 : ((24 * q ^ 2 + 28 * q + 9 : ℕ) : ℤ) ≤ (u : ℤ) := Int.ofNat_le.mpr (by omega)
          push_cast at h2; linarith [hQ2_eq]
        have hQ4_hi : (u : ℤ) ≤ 2 * Q2 + 36 * (q : ℤ) + 13 := by
          have h2 : (u : ℤ) ≤ ((24 * q ^ 2 + 36 * q + 13 : ℕ) : ℤ) := Int.ofNat_le.mpr (by omega)
          push_cast at h2; linarith [hQ2_eq]
        by_cases h1 : (u : ℤ) ≤ 2 * Q2 + 30 * (q : ℤ) + 9
        · let k : ℤ := 2 * (q : ℤ) + 3
          rw [show (1 : ZMod 2) = (k : ZMod 2) by
            rw [show k = 2 * ((q : ℤ) + 1) + 1 by dsimp [k]; ring, intCast_two_mul_add_one_zmod2]]
          refine mem_nonCyclicDiff_run21_pos (k := k) (by omega) (c := (q : ℤ))
            (L := 2 * Q2 + 28 * (q : ℤ) + 9) (R := 2 * Q2 + 30 * (q : ℤ) + 9) ?_
            (by omega) hQ4_lo h1
          dsimp [k]; rw [hz, hM, hQ2_eq]; push_cast; ring
        · by_cases h2 : (u : ℤ) ≤ 2 * Q2 + 34 * (q : ℤ) + 12
          · let i : ℕ := 2 * q + 2
            rw [show (1 : ZMod 2) = (i : ZMod 2) + 1 by
              rw [show i = 2 * (q + 1) by dsimp [i]; ring, natCast_two_mul_zmod2, zero_add]]
            refine mem_nonCyclicDiff_run10 (i := i) (by omega) (c := (q : ℤ) - 1)
              (L := 2 * Q2 + 30 * (q : ℤ) + 10) (R := 2 * Q2 + 34 * (q : ℤ) + 12) ?_
              (by omega) (by omega) h2
            dsimp [i]; rw [hz, hM, hlq, hQ2_eq]; push_cast; ring
          · let k : ℤ := -(2 * (q : ℤ) + 1)
            rw [show (1 : ZMod 2) = (k : ZMod 2) by
              rw [show k = 2 * (-(q : ℤ) - 1) + 1 by dsimp [k]; ring,
                intCast_two_mul_add_one_zmod2]]
            refine mem_nonCyclicDiff_run21_nonpos (k := k) (by omega) (c := -((q : ℤ) + 1))
              (L := 2 * Q2 + 34 * (q : ℤ) + 13) (R := 2 * Q2 + 36 * (q : ℤ) + 13) ?_
              (by omega) (by omega) hQ4_hi
            dsimp [k]; rw [hz, hM, hQ2_eq]; push_cast; ring

/-- Every nonzero element of `ZMod (nonCyclicModulus l) × ZMod 2` appears in `nonCyclicDiffSum l`
when `l % 4 = 3`. -/
private lemma mem_nonCyclicDiffSum_of_ne_zero {l : ℕ} [NeZero (nonCyclicModulus l)]
    (hl : l % 4 = 3) {g : ZMod (nonCyclicModulus l) × ZMod 2} (hg : g ≠ 0) :
    g ∈ nonCyclicDiffSum l := by
  rcases g with ⟨x, y⟩
  have hx_eq : ((x.val : ℕ) : ZMod (nonCyclicModulus l)) = x := ZMod.natCast_zmod_val x
  have hx_lt : x.val < nonCyclicModulus l := ZMod.val_lt x
  fin_cases y
  · have hx_ne : x ≠ 0 := fun h0 ↦ hg (Prod.ext h0 rfl)
    have hx_pos : 1 ≤ x.val := Nat.one_le_iff_ne_zero.mpr (ZMod.val_ne_zero x |>.mpr hx_ne)
    rw [← hx_eq]; exact mem_nonCyclicDiff_snd_zero hl hx_pos hx_lt
  · rw [← hx_eq]; exact mem_nonCyclicDiff_snd_one hl hx_lt

end BlocksAndRuns

/-! ### 3. Main Non-Cyclic Abelian CEDF Theorem and Corollaries -/

section MainTheorem

private lemma sum_univ_multiset_count {α : Type*} [Fintype α] [DecidableEq α] (M : Multiset α) :
    (∑ a : α, M.count a) = Multiset.card M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hcons : ∀ a : α, (x ::ₘ s).count a = (if a = x then 1 else 0) + s.count a := fun a ↦ by
      rw [Multiset.count_cons]; split_ifs <;> omega
    simp only [hcons, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ih,
      Multiset.card_cons, add_comm]

/-- **Infinite family of non-cyclic abelian CEDFs**: for every `l ≡ 3 (mod 4)`, `nonCyclicBlocks l`
forms a `(3l^2 + 1, 3, l, 1)`-`1`-CEDF in `ZMod ((3l^2 + 1) / 2) × ZMod 2`. -/
theorem isCEDF_nonCyclicBlocks {l : ℕ} [NeZero (nonCyclicModulus l)] (hl : l % 4 = 3) :
    IsCEDF (3 * l ^ 2 + 1) 3 l 1 1 (nonCyclicBlocks l) := by
  let G := ZMod (nonCyclicModulus l) × ZMod 2
  have hl_ge : 3 ≤ l := by omega
  have hcardG : Fintype.card G = 3 * l ^ 2 + 1 := card_nonCyclicGroup hl
  have hc0 : #(nonCyclicBlock0 l) ≤ l := Finset.card_image_le.trans (by rw [Finset.card_range])
  have hc1 : #(nonCyclicBlock1 l) ≤ l := Finset.card_image_le.trans (by rw [Finset.card_range])
  have hc2 : #(nonCyclicBlock2 l) ≤ l := Finset.card_image_le.trans (by rw [Finset.card_range])
  have hcard_sum_eq : Multiset.card (nonCyclicDiffSum l) =
      #(nonCyclicBlock1 l) * #(nonCyclicBlock0 l) +
        #(nonCyclicBlock2 l) * #(nonCyclicBlock1 l) +
        #(nonCyclicBlock0 l) * #(nonCyclicBlock2 l) := by
    rw [nonCyclicDiffSum_eq, Multiset.card_add, Multiset.card_add, card_addDiffMultiset,
      card_addDiffMultiset, card_addDiffMultiset]
  have hp10 : #(nonCyclicBlock1 l) * #(nonCyclicBlock0 l) ≤ l * l := Nat.mul_le_mul hc1 hc0
  have hp21 : #(nonCyclicBlock2 l) * #(nonCyclicBlock1 l) ≤ l * l := Nat.mul_le_mul hc2 hc1
  have hp02 : #(nonCyclicBlock0 l) * #(nonCyclicBlock2 l) ≤ l * l := Nat.mul_le_mul hc0 hc2
  have h3ll : l * l + l * l + l * l = 3 * l ^ 2 := by ring
  have hcard_le : Multiset.card (nonCyclicDiffSum l) ≤ 3 * l ^ 2 := by omega
  have hge_one : ∀ g ∈ (Finset.univ : Finset G).erase 0, 1 ≤ (nonCyclicDiffSum l).count g :=
    fun g hg ↦ Multiset.count_pos.mpr
      (mem_nonCyclicDiffSum_of_ne_zero hl (Finset.mem_erase.mp hg).1)
  have herase_card : #((Finset.univ : Finset G).erase 0) = 3 * l ^ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardG]; omega
  have hsum_erase_ge : 3 * l ^ 2 ≤
      ∑ g ∈ (Finset.univ : Finset G).erase 0, (nonCyclicDiffSum l).count g := by
    calc
      3 * l ^ 2 = ∑ _g ∈ (Finset.univ : Finset G).erase 0, 1 := by
          rw [Finset.sum_const, herase_card, smul_eq_mul, mul_one]
      _ ≤ ∑ g ∈ (Finset.univ : Finset G).erase 0, (nonCyclicDiffSum l).count g :=
          Finset.sum_le_sum hge_one
  have hsplit : (nonCyclicDiffSum l).count 0 +
      (∑ g ∈ (Finset.univ : Finset G).erase 0, (nonCyclicDiffSum l).count g) =
      Multiset.card (nonCyclicDiffSum l) := by
    rw [Finset.add_sum_erase (Finset.univ : Finset G)
      (fun g ↦ (nonCyclicDiffSum l).count g) (Finset.mem_univ (0 : G)), sum_univ_multiset_count]
  have hcnt0 : (nonCyclicDiffSum l).count 0 = 0 := by omega
  have hsum_erase_eq : (∑ g ∈ (Finset.univ : Finset G).erase 0, (nonCyclicDiffSum l).count g) =
      ∑ _g ∈ (Finset.univ : Finset G).erase 0, 1 := by
    rw [Finset.sum_const, herase_card, smul_eq_mul, mul_one]; omega
  have hcnt_ne : ∀ g : G, g ≠ 0 → (nonCyclicDiffSum l).count g = 1 := fun g hg ↦
    ((Finset.sum_eq_sum_iff_of_le hge_one).mp hsum_erase_eq.symm g
      (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)).symm
  have hcedf_sum : nonCyclicDiffSum l = (1 : ℕ) • nonZeroMultiset G :=
    eq_nsmul_nonZeroMultiset_iff.mpr ⟨hcnt0, hcnt_ne⟩
  have hp10_eq : #(nonCyclicBlock1 l) * #(nonCyclicBlock0 l) = l * l := by omega
  have hp21_eq : #(nonCyclicBlock2 l) * #(nonCyclicBlock1 l) = l * l := by omega
  have hp02_eq : #(nonCyclicBlock0 l) * #(nonCyclicBlock2 l) = l * l := by omega
  have hcard0 : #(nonCyclicBlock0 l) = l := by nlinarith
  have hcard1 : #(nonCyclicBlock1 l) = l := by nlinarith
  have hcard2 : #(nonCyclicBlock2 l) = l := by nlinarith
  have hcnt0_parts :
      (addDiffMultiset (nonCyclicBlock1 l) (nonCyclicBlock0 l)).count 0 +
        (addDiffMultiset (nonCyclicBlock2 l) (nonCyclicBlock1 l)).count 0 +
        (addDiffMultiset (nonCyclicBlock0 l) (nonCyclicBlock2 l)).count 0 = 0 := by
    simpa [nonCyclicDiffSum_eq, Multiset.count_add] using hcnt0
  have hd10 : Disjoint (nonCyclicBlock1 l) (nonCyclicBlock0 l) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero,
      ← Finset.addDiffCount_zero_eq_card_inter, ← count_addDiffMultiset]; omega
  have hd21 : Disjoint (nonCyclicBlock2 l) (nonCyclicBlock1 l) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero,
      ← Finset.addDiffCount_zero_eq_card_inter, ← count_addDiffMultiset]; omega
  have hd02 : Disjoint (nonCyclicBlock0 l) (nonCyclicBlock2 l) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero,
      ← Finset.addDiffCount_zero_eq_card_inter, ← count_addDiffMultiset]; omega
  rw [isCEDF_iff]
  refine ⟨by decide, le_rfl, by decide, hcardG, ?_, ?_, hcedf_sum⟩
  · intro idx; fin_cases idx <;> simp [hcard0, hcard1, hcard2]
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    · exact hd10.symm
    · exact hd02
    · exact hd10
    · exact hd21.symm
    · exact hd02.symm
    · exact hd21

/-- Explicit `l = 4 * k + 3` parametrization of the infinite non-cyclic abelian CEDF family,
producing a `(3 * (4 * k + 3)^2 + 1, 3, 4 * k + 3, 1)`-`1`-CEDF for every `k : ℕ`. -/
theorem isCEDF_nonCyclicBlocks_four_mul_add_three (k : ℕ) :
    IsCEDF (3 * (4 * k + 3) ^ 2 + 1) 3 (4 * k + 3) 1 1 (nonCyclicBlocks (4 * k + 3)) :=
  isCEDF_nonCyclicBlocks (by omega)

/-- Each block of `nonCyclicBlocks l` has cardinality `l` when `l % 4 = 3`. -/
theorem card_nonCyclicBlocks {l : ℕ} (hl : l % 4 = 3) (i : Fin 3) :
    #(nonCyclicBlocks l i) = l := by
  let _ : NeZero (nonCyclicModulus l) := neZero_nonCyclicModulus hl
  exact (isCEDF_iff.mp (isCEDF_nonCyclicBlocks hl)).2.2.2.2.1 i

/-- The three blocks of `nonCyclicBlocks l` are pairwise disjoint when `l % 4 = 3`. -/
theorem pairwise_disjoint_nonCyclicBlocks {l : ℕ} (hl : l % 4 = 3) :
    Pairwise (fun i j ↦ Disjoint (nonCyclicBlocks l i) (nonCyclicBlocks l j)) := by
  let _ : NeZero (nonCyclicModulus l) := neZero_nonCyclicModulus hl
  exact (isCEDF_iff.mp (isCEDF_nonCyclicBlocks hl)).2.2.2.2.2.1

/-- Equivalently, `nonCyclicBlocks l` is a `(3l^2 + 1, 3, l, 1; C_3^*)`-digraph-defined EDF when
`l % 4 = 3`. -/
theorem isDigraphEDF_nonCyclicBlocks_orientedCycle {l : ℕ} [NeZero (nonCyclicModulus l)]
    (hl : l % 4 = 3) :
    IsDigraphEDF (3 * l ^ 2 + 1) 3 l 1 (orientedCycleFin 3) (nonCyclicBlocks l) :=
  (isCEDF_one_iff_isDigraphEDF_orientedCycle (by decide)).mp (isCEDF_nonCyclicBlocks hl)

/-- Every `(3l^2 + 1, 3, l, 1)`-`1`-CEDF `nonCyclicBlocks l` (`l % 4 = 3`) is also a classical
`(3l^2 + 1, 3, l, 2)`-EDF. -/
theorem isEDF_nonCyclicBlocks {l : ℕ} [NeZero (nonCyclicModulus l)] (hl : l % 4 = 3) :
    IsEDF (3 * l ^ 2 + 1) 3 l 2 (nonCyclicBlocks l) := by
  simpa using (isCEDF_nonCyclicBlocks hl).isEDF_three

end MainTheorem

/-! ### 4. Concrete Instantiations at `l = 3` (`ZMod 14 × ZMod 2`) and `l = 7` (`ZMod 74 × ZMod 2`)
-/

section ConcreteExamples

@[simp] lemma nonCyclicParamZ_three : nonCyclicParamZ 3 = 3 := rfl
@[simp] lemma nonCyclicModulus_three : nonCyclicModulus 3 = 14 := rfl

private lemma range_three_eq : Finset.range 3 = {0, 1, 2} := by decide
private lemma range_seven_eq : Finset.range 7 = {0, 1, 2, 3, 4, 5, 6} := by decide

/-- Explicit evaluation of `nonCyclicBlock0 3` in `ZMod 14 × ZMod 2`. -/
theorem nonCyclicBlock0_three :
    nonCyclicBlock0 3 = ({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 14 × ZMod 2)) := by
  rw [nonCyclicBlock0_def, range_three_eq]
  simp only [Finset.image_insert, Finset.image_singleton]; rfl

/-- Explicit evaluation of `nonCyclicBlock1 3` in `ZMod 14 × ZMod 2`. -/
theorem nonCyclicBlock1_three :
    nonCyclicBlock1 3 = ({(8, 1), (10, 0), (12, 1)} : Finset (ZMod 14 × ZMod 2)) := by
  rw [nonCyclicBlock1_def, range_three_eq]
  simp only [Finset.image_insert, Finset.image_singleton]; rfl

/-- Explicit evaluation of `nonCyclicBlock2 3` in `ZMod 14 × ZMod 2`. -/
theorem nonCyclicBlock2_three :
    nonCyclicBlock2 3 = ({(11, 0), (0, 1), (3, 0)} : Finset (ZMod 14 × ZMod 2)) := by
  rw [nonCyclicBlock2_def, range_three_eq]
  simp only [Finset.image_insert, Finset.image_singleton]; rfl

/-- Explicit block tuple `nonCyclicBlocks 3` in `ZMod 14 × ZMod 2`. -/
theorem nonCyclicBlocks_three :
    nonCyclicBlocks 3 =
      (![{(0, 0), (1, 0), (2, 0)},
         {(8, 1), (10, 0), (12, 1)},
         {(11, 0), (0, 1), (3, 0)}] : Fin 3 → Finset (ZMod 14 × ZMod 2)) := by
  funext i; fin_cases i
  · exact nonCyclicBlock0_three
  · exact nonCyclicBlock1_three
  · exact nonCyclicBlock2_three

/-- Explicit difference multiset `addDiffMultiset A_1 A_0` for `l = 3` in `ZMod 14 × ZMod 2`. -/
theorem addDiffMultiset_nonCyclicBlock1_nonCyclicBlock0_three :
    addDiffMultiset (nonCyclicBlock1 3) (nonCyclicBlock0 3) =
      ({(8, 1), (7, 1), (6, 1), (10, 0), (9, 0), (8, 0), (12, 1), (11, 1), (10, 1)} :
        Multiset (ZMod 14 × ZMod 2)) := by
  rw [nonCyclicBlock1_three, nonCyclicBlock0_three]; ext g; revert g; decide

/-- Explicit difference multiset `addDiffMultiset A_2 A_1` for `l = 3` in `ZMod 14 × ZMod 2`. -/
theorem addDiffMultiset_nonCyclicBlock2_nonCyclicBlock1_three :
    addDiffMultiset (nonCyclicBlock2 3) (nonCyclicBlock1 3) =
      ({(3, 1), (1, 0), (13, 1), (6, 0), (4, 1), (2, 0), (9, 1), (7, 0), (5, 1)} :
        Multiset (ZMod 14 × ZMod 2)) := by
  rw [nonCyclicBlock2_three, nonCyclicBlock1_three]; ext g; revert g; decide

/-- Explicit difference multiset `addDiffMultiset A_0 A_2` for `l = 3` in `ZMod 14 × ZMod 2`. -/
theorem addDiffMultiset_nonCyclicBlock0_nonCyclicBlock2_three :
    addDiffMultiset (nonCyclicBlock0 3) (nonCyclicBlock2 3) =
      ({(3, 0), (0, 1), (11, 0), (4, 0), (1, 1), (12, 0), (5, 0), (2, 1), (13, 0)} :
        Multiset (ZMod 14 × ZMod 2)) := by
  rw [nonCyclicBlock0_three, nonCyclicBlock2_three]; ext g; revert g; decide

/-- Specializing `nonCyclicBlocks` at `l = 3` yields a `(28, 3, 3, 1)`-`1`-CEDF in
`ZMod 14 × ZMod 2`. -/
theorem isCEDF_nonCyclicBlocks_three : IsCEDF 28 3 3 1 1 (nonCyclicBlocks 3) := by
  simpa using isCEDF_nonCyclicBlocks (l := 3) (by decide)

@[simp] lemma nonCyclicParamZ_seven : nonCyclicParamZ 7 = 27 := rfl
@[simp] lemma nonCyclicModulus_seven : nonCyclicModulus 7 = 74 := rfl

/-- Explicit evaluation of `nonCyclicBlock0 7` in `ZMod 74 × ZMod 2`. -/
theorem nonCyclicBlock0_seven :
    nonCyclicBlock0 7 =
      ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)} :
        Finset (ZMod 74 × ZMod 2)) := by
  rw [nonCyclicBlock0_def, range_seven_eq]
  simp only [Finset.image_insert, Finset.image_singleton]; rfl

/-- Explicit evaluation of `nonCyclicBlock1 7` in `ZMod 74 × ZMod 2`. -/
theorem nonCyclicBlock1_seven :
    nonCyclicBlock1 7 =
      ({(40, 1), (66, 0), (18, 1), (44, 0), (70, 1), (22, 0), (48, 1)} :
        Finset (ZMod 74 × ZMod 2)) := by
  rw [nonCyclicBlock1_def, range_seven_eq]
  simp only [Finset.image_insert, Finset.image_singleton]; rfl

/-- Explicit evaluation of `nonCyclicBlock2 7` in `ZMod 74 × ZMod 2`. -/
theorem nonCyclicBlock2_seven :
    nonCyclicBlock2 7 =
      ({(67, 0), (20, 1), (47, 0), (0, 1), (27, 0), (54, 1), (7, 0)} :
        Finset (ZMod 74 × ZMod 2)) := by
  rw [nonCyclicBlock2_def, range_seven_eq]
  simp only [Finset.image_insert, Finset.image_singleton]; rfl

/-- Explicit block tuple `nonCyclicBlocks 7` in `ZMod 74 × ZMod 2`. -/
theorem nonCyclicBlocks_seven :
    nonCyclicBlocks 7 =
      (![{(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)},
         {(40, 1), (66, 0), (18, 1), (44, 0), (70, 1), (22, 0), (48, 1)},
         {(67, 0), (20, 1), (47, 0), (0, 1), (27, 0), (54, 1), (7, 0)}] :
        Fin 3 → Finset (ZMod 74 × ZMod 2)) := by
  funext i; fin_cases i
  · exact nonCyclicBlock0_seven
  · exact nonCyclicBlock1_seven
  · exact nonCyclicBlock2_seven

/-- Specializing `nonCyclicBlocks` at `l = 7` yields a `(148, 3, 7, 1)`-`1`-CEDF in
`ZMod 74 × ZMod 2`. -/
theorem isCEDF_nonCyclicBlocks_seven : IsCEDF 148 3 7 1 1 (nonCyclicBlocks 7) := by
  simpa using isCEDF_nonCyclicBlocks (l := 7) (by decide)

end ConcreteExamples

/-! ### 5. First Non-Abelian CEDF in `DihedralGroup 14` (`D_{28}`) -/

section DihedralCEDF

/-- `DihedralGroup 14` (`D_{28}`) has cardinality `28`. -/
theorem card_dihedralGroup_14 : Fintype.card (DihedralGroup 14) = 28 := DihedralGroup.card

/-- `DihedralGroup 14` is non-abelian. -/
theorem not_mulComm_dihedralGroup_14 : ¬ ∀ x y : DihedralGroup 14, x * y = y * x := by
  intro hcomm; have h := hcomm (.r 1) (.sr 0); revert h; decide

/-- `DihedralGroup 14` does not satisfy `IsMulCommutative`. -/
theorem not_isMulCommutative_dihedralGroup_14 : ¬ IsMulCommutative (DihedralGroup 14) :=
  DihedralGroup.not_commutative (by decide) (by decide)

/-- The canonical rotation generator `r = DihedralGroup.r 1` in `DihedralGroup 14` has order `14`.
-/
theorem orderOf_dihedralGroup_14_r_one : orderOf (DihedralGroup.r (1 : ZMod 14)) = 14 :=
  DihedralGroup.orderOf_r_one

/-- The canonical reflection generator `s = DihedralGroup.sr 0` in `DihedralGroup 14` has order `2`.
-/
theorem orderOf_dihedralGroup_14_sr_zero : orderOf (DihedralGroup.sr (0 : ZMod 14)) = 2 :=
  DihedralGroup.orderOf_sr 0

/-- Dihedral conjugation relation `s * r * s = r⁻¹` in `DihedralGroup 14`. -/
theorem dihedralGroup_14_sr_zero_conj_r_one :
    (.sr 0 : DihedralGroup 14) * .r 1 * .sr 0 = (.r 1)⁻¹ := by decide

/-- The three `3`-element blocks `({1, r^11, r^8}, {r^4, sr^2, sr^6}, {r^3, r^5, sr^4})` in
`DihedralGroup 14`. -/
def dihedral28Blocks : Fin 3 → Finset (DihedralGroup 14) :=
  ![{1, .r 11, .r 8}, {.r 4, .sr 2, .sr 6}, {.r 3, .r 5, .sr 4}]

lemma dihedral28Blocks_def :
    dihedral28Blocks =
      (![{1, .r 11, .r 8}, {.r 4, .sr 2, .sr 6}, {.r 3, .r 5, .sr 4}] :
        Fin 3 → Finset (DihedralGroup 14)) := rfl

@[simp] lemma dihedral28Blocks_zero :
    dihedral28Blocks 0 = ({1, .r 11, .r 8} : Finset (DihedralGroup 14)) := rfl

@[simp] lemma dihedral28Blocks_one :
    dihedral28Blocks 1 = ({.r 4, .sr 2, .sr 6} : Finset (DihedralGroup 14)) := rfl

@[simp] lemma dihedral28Blocks_two :
    dihedral28Blocks 2 = ({.r 3, .r 5, .sr 4} : Finset (DihedralGroup 14)) := rfl

/-- Explicit external difference multiset `mulDiffMultiset A_1 A_0` in `DihedralGroup 14`. -/
theorem mulDiffMultiset_dihedral28Blocks_one_zero :
    mulDiffMultiset (dihedral28Blocks 1) (dihedral28Blocks 0) =
      ({.r 4, .r 10, .r 7, .sr 2, .sr 8, .sr 5, .sr 6, .sr 12, .sr 9} :
        Multiset (DihedralGroup 14)) := by
  ext g; revert g; decide

/-- Explicit external difference multiset `mulDiffMultiset A_2 A_1` in `DihedralGroup 14`. -/
theorem mulDiffMultiset_dihedral28Blocks_two_one :
    mulDiffMultiset (dihedral28Blocks 2) (dihedral28Blocks 1) =
      ({.r 13, .sr 13, .sr 3, .r 1, .sr 11, .sr 1, .sr 0, .r 12, .r 2} :
        Multiset (DihedralGroup 14)) := by
  ext g; revert g; decide

/-- Explicit external difference multiset `mulDiffMultiset A_0 A_2` in `DihedralGroup 14`. -/
theorem mulDiffMultiset_dihedral28Blocks_zero_two :
    mulDiffMultiset (dihedral28Blocks 0) (dihedral28Blocks 2) =
      ({.r 11, .r 9, .sr 4, .r 8, .r 6, .sr 7, .r 5, .r 3, .sr 10} :
        Multiset (DihedralGroup 14)) := by
  ext g; revert g; decide

/-- `dihedral28Blocks` forms a `(28, 3, 3, 1)`-`1`-CEDF in the non-abelian group
`DihedralGroup 14`. -/
theorem isMulCEDF_dihedral28Blocks : IsMulCEDF 28 3 3 1 1 dihedral28Blocks := by
  rw [isMulCEDF_iff, card_dihedralGroup_14]
  exact ⟨by decide, by decide, by decide, rfl,
    fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by revert i j hij; decide,
    eq_nsmul_nonIdentityMultiset_iff.mpr
      ⟨by decide, fun g hg ↦ by revert g hg; decide⟩⟩

/-- Equivalently, `dihedral28Blocks` is a `(28, 3, 3, 1; C_3^*)`-digraph-defined EDF in
`DihedralGroup 14`. -/
theorem isMulDigraphEDF_dihedral28Blocks_orientedCycle :
    IsMulDigraphEDF 28 3 3 1 (orientedCycleFin 3) dihedral28Blocks :=
  (isMulCEDF_one_iff_isMulDigraphEDF_orientedCycle (by decide)).mp isMulCEDF_dihedral28Blocks

/-- Consequently, `dihedral28Blocks` is a `(28, 3, 3, 2)`-EDF in `DihedralGroup 14`. -/
theorem isMulEDF_dihedral28Blocks : IsMulEDF 28 3 3 2 dihedral28Blocks := by
  simpa using isMulCEDF_dihedral28Blocks.isMulEDF_three

end DihedralCEDF

end Papers.arxiv_2504_20959
