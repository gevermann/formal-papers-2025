module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Schmutz, Michael Tait, "Cardinalities
   of $g$-difference sets", arXiv:2501.11736 (v1), https://arxiv.org/abs/2501.11736v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2501_11736.Basic
public import Papers.arxiv_2501_11736.VectorSpaceBases

import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Coding-Theory Applications: Sidon Sets, Minimum Distance 5, and Covering Radius 2

Formalization of Section 5.2 of Eric Schmutz and Michael Tait, *Cardinalities of $g$-difference
sets* (`arXiv:2501.11736v1`, lines 754–764), proved under standard Lean axioms: binary linear
codes of minimum distance $\ge 5$ vs. characteristic-$2$ Sidon sets, syndrome/column
characterization of covering radius, binary covering codes of radius $2$ vs. additive bases and
`nuGroup (Fin n → ZMod 2) 2 - 1 = sInf ...`, prime-field radius-$2$ covering-code implications,
and concrete nonzero `[5, 1, 5]_2`, `[4, 1]_2`, and `[5, 3]_3` code witnesses.

## Main declarations

* `colsMatrix`, `nonzeroColsMatrix`: matrices formed from a finset of column vectors.
* `forall_mem_checkedBy_five_le_hammingNorm_iff`, `five_le_hammingMinDist_checkedBy_iff`,
  `nonzeroColsMatrix_five_le_hammingNorm`, `isCharTwoSidon_of_five_le_hammingMinDist`: minimum
  distance $\ge 5$ vs. characteristic-$2$ Sidon sets.
* `surjective_mulVecLin_of_finrank_checkedBy`, `coveringRadius_le_iff_exists_hammingNorm_le_mulVec`,
  `coveringRadius_le_iff_exists_sum_col`: parity-check covering radius characterizations.
* `isSumBasis_one_iff_isSumBasis_two_fin_zmod2`, `nuGroup_fin_zmod2_two_eq_one`,
  `nuGroup_fin_zmod2_two_eq_etaGroup`, `isSumBasis_insert_zero_image_col_of_coveringRadius_le_two`,
  `coveringRadius_checkedBy_nonzeroColsMatrix_le_two`, `nuGroup_fin_zmod2_two_sub_one_eq_sInf`:
  binary radius-$2$ covering codes and additive bases.
* `coveringRadius_checkedBy_colsMatrix_le_two`,
  `isSumBasis_and_isDiffBasis_of_coveringRadius_le_two`,
  `zero_mem_and_card_smul_col_image_le`: prime-field radius-$2$ covering codes.
* `witness_binary_minDist_five_code`, `witness_repetitionCode_fin_five_zmod2_sidon`,
  `witness_binary_coveringRadius_two_code`, `witness_ternary_coveringRadius_le_two_code`:
  concrete nonzero code witnesses.

## Source correspondence

* Section 5.2 (`arXiv:2501.11736v1`, lines 755–763): `forall_mem_checkedBy_five_le_hammingNorm_iff`,
  `nonzeroColsMatrix_five_le_hammingNorm`, `isCharTwoSidon_of_five_le_hammingMinDist`,
  `coveringRadius_le_iff_exists_hammingNorm_le_mulVec`, `coveringRadius_le_iff_exists_sum_col`,
  `isSumBasis_insert_zero_image_col_of_coveringRadius_le_two`,
  `coveringRadius_checkedBy_nonzeroColsMatrix_le_two`, `nuGroup_fin_zmod2_two_sub_one_eq_sInf`,
  `coveringRadius_checkedBy_colsMatrix_le_two`,
  `isSumBasis_and_isDiffBasis_of_coveringRadius_le_two`.

## Formalization Notes

* Line 761 of `arXiv:2501.11736v1` writes "$A + A$ is an additive basis for $\mathbb{F}_2^n$"
  where "$A$ is an additive basis for $\mathbb{F}_2^n$" ($A + A = \mathbb{F}_2^n$) is intended.
* Line 763 of `arXiv:2501.11736v1` writes $\mathbb{F}_2^n$ at the end of the odd-$p$ converse
  where $\mathbb{F}_p^n$ is intended.
-/

@[expose] public section

namespace Papers.arxiv_2501_11736

open Finset
open scoped Matrix

section ColumnMatrices

/-- Subset monotonicity of characteristic-`2` Sidon sets. -/
theorem IsCharTwoSidon.mono {G : Type*} [AddCommGroup G] {S T : Set G}
    (hST : S ⊆ T) (hT : IsCharTwoSidon T) : IsCharTwoSidon S :=
  fun _ hu₁ _ hu₂ _ hv₁ _ hv₂ hne₁ hne₂ heq ↦
    hT (hST hu₁) (hST hu₂) (hST hv₁) (hST hv₂) hne₁ hne₂ heq

/-- Matrix whose columns enumerate the elements of a finite set `S : Finset (Fin n → F)`. -/
noncomputable def colsMatrix {F : Type*} {n : ℕ} (S : Finset (Fin n → F)) :
    Matrix (Fin n) (Fin S.card) F := Matrix.of fun r j ↦ (S.equivFin.symm j).1 r

/-- Definitional expansion of the `j`-th column of `colsMatrix S`. -/
@[simp] theorem colsMatrix_col {F : Type*} {n : ℕ} (S : Finset (Fin n → F))
    (j : Fin S.card) : (colsMatrix S).col j = (S.equivFin.symm j).1 := by ext r; rfl

/-- The columns of `colsMatrix S` are pairwise distinct. -/
theorem colsMatrix_col_injective {F : Type*} {n : ℕ} (S : Finset (Fin n → F)) :
    Function.Injective (colsMatrix S).col := fun j₁ j₂ h ↦
  S.equivFin.symm.injective (Subtype.ext (by simpa using h))

/-- The range of the columns of `colsMatrix S` equals `(S : Set (Fin n → F))`. -/
@[simp] theorem range_colsMatrix_col {F : Type*} {n : ℕ} (S : Finset (Fin n → F)) :
    Set.range (colsMatrix S).col = (S : Set (Fin n → F)) := by
  ext v; exact ⟨by rintro ⟨j, rfl⟩; exact (S.equivFin.symm j).2,
    fun hv ↦ ⟨S.equivFin ⟨v, hv⟩, by simp⟩⟩

/-- Every column of `colsMatrix S` belongs to `S`. -/
theorem colsMatrix_col_mem {F : Type*} {n : ℕ} (S : Finset (Fin n → F)) (j : Fin S.card) :
    (colsMatrix S).col j ∈ S := by simp [(S.equivFin.symm j).2]

/-- Every element of `S` appears as a column of `colsMatrix S`. -/
theorem exists_col_eq_of_mem_colsMatrix {F : Type*} {n : ℕ} {S : Finset (Fin n → F)}
    {v : Fin n → F} (hv : v ∈ S) : ∃ j : Fin S.card, (colsMatrix S).col j = v :=
  ⟨S.equivFin ⟨v, hv⟩, by simp⟩

/-- Matrix whose columns are the nonzero vectors of `A : Finset (Fin n → F)`. -/
noncomputable def nonzeroColsMatrix {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (A : Finset (Fin n → F)) : Matrix (Fin n) (Fin (A.erase 0).card) F := colsMatrix (A.erase 0)

/-- Definitional equality unfolding `nonzeroColsMatrix`. -/
theorem nonzeroColsMatrix_def {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (A : Finset (Fin n → F)) : nonzeroColsMatrix A = colsMatrix (A.erase 0) := rfl

/-- The `j`-th column of `nonzeroColsMatrix A`. -/
@[simp] theorem nonzeroColsMatrix_col {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (A : Finset (Fin n → F)) (j : Fin (A.erase 0).card) :
    (nonzeroColsMatrix A).col j = ((A.erase 0).equivFin.symm j).1 := by simp [nonzeroColsMatrix_def]

/-- The columns of `nonzeroColsMatrix A` are pairwise distinct. -/
theorem nonzeroColsMatrix_col_injective {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (A : Finset (Fin n → F)) : Function.Injective (nonzeroColsMatrix A).col :=
  colsMatrix_col_injective (A.erase 0)

/-- Every column of `nonzeroColsMatrix A` is nonzero. -/
theorem nonzeroColsMatrix_col_ne_zero {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (A : Finset (Fin n → F)) (j : Fin (A.erase 0).card) : (nonzeroColsMatrix A).col j ≠ 0 :=
  (Finset.mem_erase.mp (colsMatrix_col_mem (A.erase 0) j)).1

/-- The range of the columns of `nonzeroColsMatrix A` is `(A.erase 0 : Set (Fin n → F))`. -/
@[simp] theorem range_nonzeroColsMatrix_col {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (A : Finset (Fin n → F)) :
    Set.range (nonzeroColsMatrix A).col = ((A.erase 0 : Finset (Fin n → F)) : Set (Fin n → F)) :=
  range_colsMatrix_col (A.erase 0)

/-- Inserting `0` into the column range of `nonzeroColsMatrix A` recovers `A` when `0 ∈ A`. -/
theorem insert_zero_range_nonzeroColsMatrix_col {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    {A : Finset (Fin n → F)} (h0 : 0 ∈ A) :
    insert 0 (Set.range (nonzeroColsMatrix A).col) = (A : Set (Fin n → F)) := by
  rw [range_nonzeroColsMatrix_col]; ext v
  simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase]
  exact ⟨by rintro (rfl | ⟨_, hv⟩) <;> assumption,
    fun hv ↦ if hv0 : v = 0 then Or.inl hv0 else Or.inr ⟨hv0, hv⟩⟩

/-- The span of the columns of `nonzeroColsMatrix A` equals the span of `A`. -/
theorem span_range_col_nonzeroColsMatrix (F : Type*) [Field F] [DecidableEq F] {n : ℕ}
    (A : Finset (Fin n → F)) : Submodule.span F (Set.range (nonzeroColsMatrix A).col) =
      Submodule.span F (A : Set (Fin n → F)) := by
  by_cases h0 : (0 : Fin n → F) ∈ A
  · rw [← Submodule.span_insert_zero, insert_zero_range_nonzeroColsMatrix_col h0]
  · rw [range_nonzeroColsMatrix_col, Finset.erase_eq_of_notMem h0]

end ColumnMatrices

section BinaryMinDistFive

private lemma mulVec_eq_sum_col_local {F ι ρ : Type*} [CommSemiring F] [Fintype ι]
    (H : Matrix ρ ι F) (x : ι → F) : H *ᵥ x = ∑ i : ι, x i • H.col i := by
  ext r; simp [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm]

private lemma zmod2_vec_add_self {ρ : Type*} (v : ρ → ZMod 2) : v + v = 0 := by
  ext r; exact CharTwo.add_self_eq_zero _

private lemma zmod2_vec_add_eq_zero_iff {ρ : Type*} (u v : ρ → ZMod 2) : u + v = 0 ↔ u = v :=
  ⟨fun h ↦ by rw [← add_zero u, ← zmod2_vec_add_self v, ← add_assoc, h, zero_add],
    fun h ↦ h ▸ zmod2_vec_add_self v⟩

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma zmod2_sum_filter_ne_zero {ι ρ : Type*} (s : Finset ι)
    (c : ι → ZMod 2) (f : ι → ρ → ZMod 2) :
    ∑ i ∈ s, c i • f i = ∑ i ∈ s.filter (fun i ↦ c i ≠ 0), f i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := s) (p := fun i ↦ c i ≠ 0)]
  have h1 : ∑ i ∈ s.filter (fun i ↦ c i ≠ 0), c i • f i =
      ∑ i ∈ s.filter (fun i ↦ c i ≠ 0), f i := Finset.sum_congr rfl fun i hi ↦ by
    rcases zmod2_eq_zero_or_one (c i) with h0 | h1
    · exact False.elim ((Finset.mem_filter.mp hi).2 h0)
    · simp [h1]
  have h2 : ∑ i ∈ s.filter (fun i ↦ ¬ c i ≠ 0), c i • f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [by simpa using (Finset.mem_filter.mp hi).2]
  rw [h1, h2, add_zero]

private lemma checkedBy_five_le_hammingNorm_iff_sum_col_ne_zero {ρ ι : Type*} [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) : (∀ x ∈ H.checkedBy, x ≠ 0 → 5 ≤ hammingNorm x) ↔
      ∀ s : Finset ι, s.Nonempty → s.card ≤ 4 → ∑ i ∈ s, H.col i ≠ 0 := by
  classical
  constructor
  · intro h s hs hcard hsum; let x : ι → ZMod 2 := fun i ↦ if i ∈ s then 1 else 0
    have hx_mem : x ∈ H.checkedBy := by
      rw [Matrix.mem_checkedBy_iff, mulVec_eq_sum_col_local]
      simpa [x, ite_smul, Finset.sum_ite_mem] using hsum
    have hx_ne : x ≠ 0 := by
      obtain ⟨i, hi⟩ := hs
      exact fun hx0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa [x, hi] using congrFun hx0 i)
    have hx_wt : hammingNorm x ≤ 4 := by
      rw [hammingNorm, show (Finset.univ.filter fun i : ι ↦ x i ≠ 0) = s by ext i; simp [x]]
      exact hcard
    have := h x hx_mem hx_ne; omega
  · intro h x hx hx0; by_contra hlt; push Not at hlt
    let s := Finset.univ.filter fun i : ι ↦ x i ≠ 0
    have hs_ne : s.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hsum : ∑ i ∈ s, H.col i = 0 := by
      have hxker := Matrix.mem_checkedBy_iff.mp hx
      rw [mulVec_eq_sum_col_local, zmod2_sum_filter_ne_zero] at hxker; exact hxker
    exact h s hs_ne (by change hammingNorm x ≤ 4; omega) hsum

private lemma isCharTwoSidon_insert_zero_of_sum_ne_zero {ρ ι : Type*} {H : Matrix ρ ι (ZMod 2)}
    (hsum : ∀ s : Finset ι, s.Nonempty → s.card ≤ 4 → ∑ i ∈ s, H.col i ≠ 0) :
    IsCharTwoSidon (insert 0 (Set.range H.col)) := by
  classical
  have hnz : ∀ i : ι, H.col i ≠ 0 := fun i ↦ by
    simpa using hsum {i} (Finset.singleton_nonempty i) (by simp)
  have hinj : Function.Injective H.col := fun i j hij ↦ by
    by_contra hne; apply hsum {i, j} ⟨i, Finset.mem_insert_self i _⟩
      (Finset.card_le_two.trans (by decide)); rw [Finset.sum_pair hne, hij, zmod2_vec_add_self]
  have hzero_case : ∀ i₂ j₁ j₂ : ι, j₁ ≠ j₂ → H.col i₂ ≠ H.col j₁ + H.col j₂ := by
    intro i₂ j₁ j₂ hj12 heq
    have hij1 : i₂ ≠ j₁ := by
      rintro rfl; apply hnz j₂
      rw [← zero_add (H.col j₂), ← zmod2_vec_add_self (H.col i₂), add_assoc, ← heq,
        zmod2_vec_add_self]
    have hij2 : i₂ ≠ j₂ := by
      rintro rfl; apply hnz j₁
      rw [← add_zero (H.col j₁), ← zmod2_vec_add_self (H.col i₂), ← add_assoc, ← heq,
        zmod2_vec_add_self]
    apply hsum {i₂, j₁, j₂} ⟨i₂, Finset.mem_insert_self _ _⟩
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two.trans (by decide))))
    rw [Finset.sum_insert (by simp [hij1, hij2]), Finset.sum_pair hj12, ← heq, zmod2_vec_add_self]
  have h0_left : ∀ {x y z : ρ → ZMod 2}, x ∈ Set.range H.col →
      y ∈ insert 0 (Set.range H.col) → z ∈ insert 0 (Set.range H.col) →
      y ≠ z → x = y + z → y = 0 ∧ x = z ∨ z = 0 ∧ x = y := by
    intro x y z hx hy hz hyz hxy; rcases hx with ⟨i, rfl⟩
    rcases hy with rfl | ⟨j₁, rfl⟩ <;> rcases hz with rfl | ⟨j₂, rfl⟩
    · exact False.elim (hyz rfl)
    · exact Or.inl ⟨rfl, by simpa using hxy⟩
    · exact Or.inr ⟨rfl, by simpa using hxy⟩
    · exact False.elim (hzero_case i j₁ j₂ (fun h ↦ hyz (congrArg H.col h)) hxy)
  rw [isCharTwoSidon_iff]; intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hu hv huv
  rcases hu₁ with rfl | ⟨i₁, rfl⟩
  · have hu2 := (Set.mem_insert_iff.mp hu₂).resolve_left hu.symm
    rcases h0_left hu2 hv₁ hv₂ hv (by simpa using huv) with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]
  · rcases hu₂ with rfl | ⟨i₂, rfl⟩
    · rcases h0_left ⟨i₁, rfl⟩ hv₁ hv₂ hv (by simpa using huv) with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl ⟨h, rfl⟩
    · rcases hv₁ with rfl | ⟨j₁, rfl⟩
      · have hv2 := (Set.mem_insert_iff.mp hv₂).resolve_left hv.symm
        rcases h0_left hv2 (Or.inr ⟨i₁, rfl⟩) (Or.inr ⟨i₂, rfl⟩) hu (by simpa using huv.symm)
          with ⟨h, _⟩ | ⟨h, _⟩ <;> exact False.elim (hnz _ h)
      · rcases hv₂ with rfl | ⟨j₂, rfl⟩
        · rcases h0_left ⟨j₁, rfl⟩ (Or.inr ⟨i₁, rfl⟩) (Or.inr ⟨i₂, rfl⟩) hu
            (by simpa using huv.symm) with ⟨h, _⟩ | ⟨h, _⟩ <;> exact False.elim (hnz _ h)
        · by_cases hij1 : i₁ = j₁
          · subst hij1; exact Or.inl ⟨rfl, add_left_cancel huv⟩
          · by_cases hij2 : i₁ = j₂
            · subst hij2; exact Or.inr ⟨rfl, add_left_cancel (huv.trans (add_comm _ _))⟩
            · by_cases hi2j1 : i₂ = j₁
              · subst hi2j1
                exact False.elim (hij2 (hinj (add_right_cancel (huv.trans (add_comm _ _)))))
              · by_cases hi2j2 : i₂ = j₂
                · subst hi2j2; exact False.elim (hij1 (hinj (add_right_cancel huv)))
                · exfalso; have hi12 : i₁ ≠ i₂ := fun h ↦ hu (congrArg H.col h)
                  have hj12 : j₁ ≠ j₂ := fun h ↦ hv (congrArg H.col h)
                  apply hsum {i₁, i₂, j₁, j₂} ⟨i₁, Finset.mem_insert_self _ _⟩
                    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))))
                  rw [Finset.sum_insert (by simp [hi12, hij1, hij2]),
                    Finset.sum_insert (by simp [hi2j1, hi2j2]), Finset.sum_pair hj12,
                    ← add_assoc, huv, zmod2_vec_add_self]

/-- **Parity-check criterion for weight $\ge 5$ over `ZMod 2`**: all nonzero codewords checked by
`H` have Hamming weight at least `5` if and only if `H` has nonzero, pairwise distinct columns
whose union with `0` is a characteristic-`2` Sidon set. -/
theorem forall_mem_checkedBy_five_le_hammingNorm_iff {ρ ι : Type*} [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) : (∀ x ∈ H.checkedBy, x ≠ 0 → 5 ≤ hammingNorm x) ↔
      (∀ i : ι, H.col i ≠ 0) ∧ Function.Injective H.col ∧
        IsCharTwoSidon (insert 0 (Set.range H.col)) := by
  classical
  rw [checkedBy_five_le_hammingNorm_iff_sum_col_ne_zero]; constructor
  · intro hsum
    refine ⟨fun i ↦ by simpa using hsum {i} ⟨i, Finset.mem_singleton_self i⟩ (by simp),
      fun i j hij ↦ by
        by_contra hne; apply hsum {i, j} ⟨i, Finset.mem_insert_self i _⟩
          (Finset.card_le_two.trans (by decide)); rw [Finset.sum_pair hne, hij, zmod2_vec_add_self],
      isCharTwoSidon_insert_zero_of_sum_ne_zero hsum⟩
  · rintro ⟨hnz, hinj, hsidon⟩ s hs hcard hsum
    rcases (by have := Finset.card_pos.mpr hs; omega :
        s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4) with h1 | h2 | h3 | h4
    · obtain ⟨i, hs_eq⟩ := Finset.card_eq_one.mp h1
      rw [hs_eq] at hsum; exact hnz i (by simpa using hsum)
    · obtain ⟨i, j, hij, hs_eq⟩ := Finset.card_eq_two.mp h2
      rw [hs_eq, Finset.sum_pair hij, zmod2_vec_add_eq_zero_iff] at hsum; exact hij (hinj hsum)
    · obtain ⟨i, j, k, hij, hik, hjk, hs_eq⟩ := Finset.card_eq_three.mp h3
      rw [hs_eq, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at hsum
      have heq : H.col i + H.col j = 0 + H.col k :=
        (zmod2_vec_add_eq_zero_iff _ _).mp (by rw [zero_add, add_assoc, hsum])
      rcases hsidon (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) (Or.inl rfl) (Or.inr ⟨k, rfl⟩)
        (hinj.ne hij) (Ne.symm (hnz k)) heq with ⟨hi0, _⟩ | ⟨_, hj0⟩
      · exact hnz i hi0
      · exact hnz j hj0
    · obtain ⟨i, s₁, hi, hs_eq, hs₁⟩ := Finset.card_eq_succ.mp h4
      obtain ⟨j, k, l, hjk, hjl, hkl, hs₁_eq⟩ := Finset.card_eq_three.mp hs₁; rw [hs₁_eq] at hi
      have hij : i ≠ j := by rintro rfl; simp at hi
      have hik : i ≠ k := by rintro rfl; simp at hi
      have hil : i ≠ l := by rintro rfl; simp at hi
      rw [← hs_eq, hs₁_eq, Finset.sum_insert hi, Finset.sum_insert (by simp [hjk, hjl]),
        Finset.sum_pair hkl] at hsum
      have heq : H.col i + H.col j = H.col k + H.col l :=
        (zmod2_vec_add_eq_zero_iff _ _).mp (by rw [add_assoc, hsum])
      rcases hsidon (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) (Or.inr ⟨k, rfl⟩) (Or.inr ⟨l, rfl⟩)
        (hinj.ne hij) (hinj.ne hkl) heq with ⟨hik', _⟩ | ⟨hil', _⟩
      · exact hik (hinj hik')
      · exact hil (hinj hil')

/-- Minimum-distance form of `forall_mem_checkedBy_five_le_hammingNorm_iff` when
`H.checkedBy ≠ ⊥`. -/
theorem five_le_hammingMinDist_checkedBy_iff {ρ ι : Type*} [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) (hC : H.checkedBy ≠ ⊥) :
    5 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist ↔
      (∀ i : ι, H.col i ≠ 0) ∧ Function.Injective H.col ∧
        IsCharTwoSidon (insert 0 (Set.range H.col)) := by
  have hC' : H.checkedBy.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
    (Set.le_hammingMinDist_iff_hammingNorm (E := H.checkedBy.toAddSubgroup) hC' (d := 5)).trans
      (forall_mem_checkedBy_five_le_hammingNorm_iff H)

private lemma finrank_checkedBy_nonzeroColsMatrix {t : ℕ} (A : Finset (Fin t → ZMod 2))
    (h0 : 0 ∈ A) : Module.finrank (ZMod 2) (nonzeroColsMatrix A).checkedBy =
      #A - 1 - (nonzeroColsMatrix A).rank := by
  rw [Matrix.finrank_checkedBy, Fintype.card_fin]
  exact congrArg (· - (nonzeroColsMatrix A).rank) (Finset.card_erase_of_mem h0)

/-- Forward construction from a characteristic-`2` Sidon set `A ⊆ Fin t → ZMod 2` containing `0`:
`nonzeroColsMatrix A` checks a binary linear code of length `#A - 1`, weight $\ge 5$ on all
nonzero codewords, and dimension `#A - 1 - H.rank ≥ #A - 1 - t`. -/
theorem nonzeroColsMatrix_five_le_hammingNorm {t : ℕ} {A : Finset (Fin t → ZMod 2)}
    (h0 : 0 ∈ A) (hS : IsCharTwoSidon (A : Set (Fin t → ZMod 2))) : let H := nonzeroColsMatrix A
    (A.erase 0).card = #A - 1 ∧ (∀ x ∈ H.checkedBy, x ≠ 0 → 5 ≤ hammingNorm x) ∧
      Module.finrank (ZMod 2) H.checkedBy = #A - 1 - H.rank ∧
      #A - 1 - t ≤ Module.finrank (ZMod 2) H.checkedBy := by
  intro H; have hwt : ∀ x ∈ H.checkedBy, x ≠ 0 → 5 ≤ hammingNorm x := by
    rw [forall_mem_checkedBy_five_le_hammingNorm_iff]
    refine ⟨nonzeroColsMatrix_col_ne_zero A, nonzeroColsMatrix_col_injective A, ?_⟩
    rw [insert_zero_range_nonzeroColsMatrix_col h0]; exact hS
  have hdim := finrank_checkedBy_nonzeroColsMatrix A h0
  exact ⟨Finset.card_erase_of_mem h0, hwt, hdim,
    hdim ▸ Nat.sub_le_sub_left (Matrix.rank_le_height H) (#A - 1)⟩

/-- Unconditional dimension equality `#A - 1 - t` when `A` spans `Fin t → ZMod 2`. -/
theorem finrank_checkedBy_nonzeroColsMatrix_eq_of_span_eq_top {t : ℕ}
    {A : Finset (Fin t → ZMod 2)} (h0 : 0 ∈ A)
    (hspan : Submodule.span (ZMod 2) (A : Set (Fin t → ZMod 2)) = ⊤) :
    Module.finrank (ZMod 2) (nonzeroColsMatrix A).checkedBy = #A - 1 - t := by
  have hrank : (nonzeroColsMatrix A).rank = t := by
    rw [Matrix.rank_eq_finrank_span_cols, span_range_col_nonzeroColsMatrix, hspan,
      finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [finrank_checkedBy_nonzeroColsMatrix A h0, hrank]

/-- Exact characterization of when `Module.finrank (ZMod 2) (nonzeroColsMatrix A).checkedBy` equals
`#A - 1 - t`, guarded by `t + 1 ≤ #A` against truncated `ℕ` subtraction. -/
theorem finrank_checkedBy_nonzeroColsMatrix_eq_iff {t : ℕ} {A : Finset (Fin t → ZMod 2)}
    (h0 : 0 ∈ A) (ht : t + 1 ≤ #A) :
    Module.finrank (ZMod 2) (nonzeroColsMatrix A).checkedBy = #A - 1 - t ↔
      Submodule.span (ZMod 2) (A : Set (Fin t → ZMod 2)) = ⊤ := by
  have hdim := finrank_checkedBy_nonzeroColsMatrix A h0
  have hrk : (nonzeroColsMatrix A).rank ≤ t := Matrix.rank_le_height _
  have hrk_iff : (nonzeroColsMatrix A).rank = t ↔
      Submodule.span (ZMod 2) (A : Set (Fin t → ZMod 2)) = ⊤ := by
    rw [Matrix.rank_eq_finrank_span_cols, span_range_col_nonzeroColsMatrix]
    exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq
        (by rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]),
      fun h ↦ by rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]⟩
  rw [hdim, ← hrk_iff]; omega

/-- Minimum-distance conclusion for `nonzeroColsMatrix A` whenever `t + 1 < #A` (so the checked
code is nonzero). -/
theorem five_le_hammingMinDist_nonzeroColsMatrix {t : ℕ} {A : Finset (Fin t → ZMod 2)}
    (h0 : 0 ∈ A) (hS : IsCharTwoSidon (A : Set (Fin t → ZMod 2))) (hlt : t + 1 < #A) :
    5 ≤ ((nonzeroColsMatrix A).checkedBy : Set (Fin (A.erase 0).card → ZMod 2)).hammingMinDist := by
  have hfwd := nonzeroColsMatrix_five_le_hammingNorm h0 hS
  have hpos : 0 < Module.finrank (ZMod 2) (nonzeroColsMatrix A).checkedBy := by
    have := hfwd.2.2.2; omega
  have hne : (nonzeroColsMatrix A).checkedBy ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos; omega
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := (nonzeroColsMatrix A).checkedBy.toAddSubgroup)
    (fun h ↦ hne (Submodule.toAddSubgroup_injective h)) (d := 5)).mpr hfwd.2.1

/-- Backward theorem: from a parity-check matrix `H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)` of a
nonzero `[n, k, d]_2` linear code with `5 ≤ d`, the columns of `H` are pairwise distinct, nonzero,
form an `n`-element characteristic-`2` Sidon set, and remain Sidon upon inserting `0`. -/
theorem isCharTwoSidon_of_five_le_hammingMinDist {n k : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C ≠ ⊥) (hk : Module.finrank (ZMod 2) C = k)
    (hd : 5 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H) :
    Function.Injective H.col ∧ (Finset.univ.image H.col).card = n ∧ 0 ∉ Set.range H.col ∧
      IsCharTwoSidon (insert 0 (Set.range H.col)) ∧ IsCharTwoSidon (Set.range H.col) ∧
      H.rank = n - k := by
  have hC_chk : H.checkedBy = C := (TauCeti.LinearCode.isParityCheckMatrix_def C H).mp hH
  obtain ⟨hnz, hinj, hsidon⟩ :=
    (five_le_hammingMinDist_checkedBy_iff H (hC_chk.symm ▸ hC)).mp (hC_chk.symm ▸ hd)
  have hk_le : k ≤ n := by
    have hle := Submodule.finrank_le C
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega
  have hrank : H.rank = n - k := by
    have hdim := Matrix.finrank_checkedBy H; rw [hC_chk, hk, Fintype.card_fin] at hdim
    have := Matrix.rank_le_width H; omega
  exact ⟨hinj, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin],
    fun ⟨i, hi⟩ ↦ hnz i hi, hsidon, hsidon.mono (Set.subset_insert 0 _), hrank⟩

end BinaryMinDistFive

section CoveringRadiusCharacterization

/-- If `C : LinearCode F ι` has parity-check matrix `H : Matrix ρ ι F`, `|ρ| ≤ |ι|`, and
`finrank F C = |ι| - |ρ|`, then `H.mulVecLin` is surjective. -/
theorem surjective_mulVecLin_of_finrank_checkedBy_card {F ι ρ : Type*} [Field F]
    [Fintype ι] [Fintype ρ] {C : TauCeti.LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (hcard : Fintype.card ρ ≤ Fintype.card ι)
    (hdim : Module.finrank F C = Fintype.card ι - Fintype.card ρ) :
    Function.Surjective H.mulVecLin := by
  have hchk : H.checkedBy = C := (TauCeti.LinearCode.isParityCheckMatrix_def C H).mp hH
  have hfin := Matrix.finrank_checkedBy H; rw [hchk, hdim] at hfin
  have hrk : H.rank = Fintype.card ρ := by have := Matrix.rank_le_card_height H; omega
  rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
  rw [Matrix.rank] at hrk; rw [hrk, Module.finrank_fintype_fun_eq_card]

/-- Specialization of `surjective_mulVecLin_of_finrank_checkedBy_card` to `Fin r × Fin n` matrices
with `r ≤ n` and `Module.finrank F C = n - r`. -/
theorem surjective_mulVecLin_of_finrank_checkedBy {F : Type*} [Field F] {n r : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {H : Matrix (Fin r) (Fin n) F}
    (hH : C.IsParityCheckMatrix H) (hr : r ≤ n) (hdim : Module.finrank F C = n - r) :
    Function.Surjective H.mulVecLin :=
  surjective_mulVecLin_of_finrank_checkedBy_card hH (by simpa using hr) (by simpa using hdim)

/-- Syndrome characterization of covering radius `≤ R`: when `H.mulVecLin` is surjective,
`coveringRadius C ≤ R` holds if and only if every syndrome `b : ρ → F` is `H *ᵥ u` for some
vector `u` of Hamming weight `≤ R`. -/
theorem coveringRadius_le_iff_exists_hammingNorm_le_mulVec {F ι ρ : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) (R : ℕ) :
    TauCeti.coveringRadius (C : Set (ι → F)) ≤ R ↔
      ∀ b : ρ → F, ∃ u : ι → F, hammingNorm u ≤ R ∧ H *ᵥ u = b := by
  rw [TauCeti.coveringRadius_le_iff ⟨0, C.zero_mem⟩]
  have hmem := TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH
  refine ⟨fun hcov b ↦ ?_, fun hsyn y ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hsurj b; obtain ⟨c, hc, hball⟩ := hcov y
    refine ⟨y - c, ?_, by rw [Matrix.mulVec_sub, (hmem c).mp hc, sub_zero]; exact hy⟩
    rw [← neg_add_eq_sub c y, ← hammingDist_eq_hammingNorm]; exact TauCeti.mem_hammingBall.mp hball
  · obtain ⟨u, hwt, hu⟩ := hsyn (H *ᵥ y)
    refine ⟨y - u, (hmem _).mpr (by rw [Matrix.mulVec_sub, hu, sub_self]),
      TauCeti.mem_hammingBall.mpr ?_⟩
    rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, sub_sub_cancel]; exact hwt

/-- Column-combination characterization of covering radius `≤ R`: when `H.mulVecLin` is
surjective, `coveringRadius C ≤ R` holds if and only if every `b : ρ → F` is a linear combination
of at most `R` columns of `H`. -/
theorem coveringRadius_le_iff_exists_sum_col {F ι ρ : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) (R : ℕ) :
    TauCeti.coveringRadius (C : Set (ι → F)) ≤ R ↔
      ∀ b : ρ → F, ∃ (s : Finset ι) (c : ι → F), s.card ≤ R ∧ ∑ i ∈ s, c i • H.col i = b := by
  classical
  rw [coveringRadius_le_iff_exists_hammingNorm_le_mulVec hH hsurj R]
  refine forall_congr' fun b ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hwt, rfl⟩; refine ⟨Finset.univ.filter fun i ↦ u i ≠ 0, u, hwt, ?_⟩
    rw [mulVec_eq_sum_col_local,
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i ↦ u i ≠ 0)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ u i ≠ 0), u i • H.col i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [by simpa using (Finset.mem_filter.mp hi).2]
    rw [h0, add_zero]
  · rintro ⟨s, c, hcard, hsum⟩; let u : ι → F := fun i ↦ if i ∈ s then c i else 0
    have hsub : (Finset.univ.filter fun i : ι ↦ u i ≠ 0) ⊆ s := fun i hi ↦ by
      by_contra his; simp [u, his] at hi
    refine ⟨u, (Finset.card_le_card hsub).trans hcard, ?_⟩
    rw [mulVec_eq_sum_col_local]; simpa [u, ite_smul, Finset.sum_ite_mem] using hsum

/-- Specialization of `coveringRadius_le_iff_exists_hammingNorm_le_mulVec` to `[n, n - r]_q`
linear codes with `r ≤ n`. -/
theorem coveringRadius_le_iff_exists_hammingNorm_le_mulVec_of_finrank {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {H : Matrix (Fin r) (Fin n) F}
    (hH : C.IsParityCheckMatrix H) (hr : r ≤ n) (hdim : Module.finrank F C = n - r) (R : ℕ) :
    TauCeti.coveringRadius (C : Set (Fin n → F)) ≤ R ↔
      ∀ b : Fin r → F, ∃ u : Fin n → F, hammingNorm u ≤ R ∧ H *ᵥ u = b :=
  coveringRadius_le_iff_exists_hammingNorm_le_mulVec hH
    (surjective_mulVecLin_of_finrank_checkedBy hH hr hdim) R

/-- Specialization of `coveringRadius_le_iff_exists_sum_col` to `[n, n - r]_q` linear codes with
`r ≤ n`. -/
theorem coveringRadius_le_iff_exists_sum_col_of_finrank {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {H : Matrix (Fin r) (Fin n) F}
    (hH : C.IsParityCheckMatrix H) (hr : r ≤ n) (hdim : Module.finrank F C = n - r) (R : ℕ) :
    TauCeti.coveringRadius (C : Set (Fin n → F)) ≤ R ↔
      ∀ b : Fin r → F, ∃ (s : Finset (Fin n)) (c : Fin n → F),
        s.card ≤ R ∧ ∑ i ∈ s, c i • H.col i = b :=
  coveringRadius_le_iff_exists_sum_col hH
    (surjective_mulVecLin_of_finrank_checkedBy hH hr hdim) R

end CoveringRadiusCharacterization

section BinaryCoveringRadiusTwo

private lemma two_le_card_of_isSumBasis_one_fin_zmod2 {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod 2)} (hA : IsSumBasis 1 A) : 2 ≤ #A := by
  let e₀ : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦
    (by decide : (1 : ZMod 2) ≠ 0) (by simpa [e₀] using congrFun h0 ⟨0, hn⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := (sumRep_pos_iff A e₀).mp (hA e₀ (Set.mem_univ _))
  have hne : a ≠ b := fun h ↦ he₀ (by rw [← hab, h, zmod2_vec_add_self])
  have hsub : ({a, b} : Finset (Fin n → ZMod 2)) ⊆ A := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- In `Fin n → ZMod 2` for `1 ≤ n`, `1`-sum bases and `2`-sum bases coincide. -/
theorem isSumBasis_one_iff_isSumBasis_two_fin_zmod2 {n : ℕ} (hn : 1 ≤ n)
    (A : Finset (Fin n → ZMod 2)) : IsSumBasis 1 A ↔ IsSumBasis 2 A := by
  refine ⟨fun hA x _ ↦ ?_, fun hA ↦ hA.anti_left (by omega)⟩; by_cases hx : x = 0
  · subst hx
    rw [sumRep_eq_diffRep_of_add_self_eq_zero (fun v ↦ zmod2_vec_add_self v), diffRep_zero]
    exact two_le_card_of_isSumBasis_one_fin_zmod2 hn hA
  · obtain ⟨a, ha, b, hb, hab⟩ := (sumRep_pos_iff A x).mp (hA x (Set.mem_univ _))
    have hne : a ≠ b := fun h ↦ hx (by rw [← hab, h, zmod2_vec_add_self])
    have hsub : ({(a, b), (b, a)} : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) ⊆
        (A ×ˢ A).filter fun p ↦ p.1 + p.2 = x := fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product ha hb, hab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product hb ha, (add_comm b a).trans hab⟩
    have hpair : #({(a, b), (b, a)} : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = 2 :=
      Finset.card_pair fun h ↦ hne (Prod.mk.inj h).1
    rw [sumRep_eq_card_filter]; exact hpair.symm.trans_le (Finset.card_le_card hsub)

/-- For `1 ≤ n`, `nuGroup (Fin n → ZMod 2) 2 = nuGroup (Fin n → ZMod 2) 1`. -/
theorem nuGroup_fin_zmod2_two_eq_one {n : ℕ} (hn : 1 ≤ n) :
    nuGroup (Fin n → ZMod 2) 2 = nuGroup (Fin n → ZMod 2) 1 := by
  simp only [nuGroup_def, nu_def]; congr 1; ext k
  simp_rw [← isSumBasis_def, isSumBasis_one_iff_isSumBasis_two_fin_zmod2 hn]

/-- In `Fin n → ZMod 2`, `nuGroup (Fin n → ZMod 2) 2 = etaGroup (Fin n → ZMod 2) 2`. -/
theorem nuGroup_fin_zmod2_two_eq_etaGroup (n : ℕ) :
    nuGroup (Fin n → ZMod 2) 2 = etaGroup (Fin n → ZMod 2) 2 :=
  nuGroup_eq_etaGroup_of_add_self_eq_zero (fun v ↦ zmod2_vec_add_self v) 2

/-- Forward theorem for binary covering codes of radius `2`: given an `[N, N - n]_2` parity-check
matrix `H : Matrix (Fin n) (Fin N) (ZMod 2)` with `n ≤ N` and `coveringRadius C ≤ 2`, the columns
of `H` together with `0` form a `1`-sum basis (and for `1 ≤ n`, a `2`-sum and `2`-difference
basis) of size `≤ N + 1`. -/
theorem isSumBasis_insert_zero_image_col_of_coveringRadius_le_two
    {n N : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin N)}
    {H : Matrix (Fin n) (Fin N) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    (hnN : n ≤ N) (hdim : Module.finrank (ZMod 2) C = N - n)
    (hcov : TauCeti.coveringRadius (C : Set (Fin N → ZMod 2)) ≤ 2) :
    let A : Finset (Fin n → ZMod 2) := insert 0 (Finset.univ.image H.col)
    0 ∈ A ∧ #A ≤ N + 1 ∧ IsSumBasis 1 A ∧ (1 ≤ n → IsSumBasis 2 A ∧ IsDiffBasis 2 A) := by
  intro A; have hsyn := (coveringRadius_le_iff_exists_sum_col_of_finrank hH hnN hdim 2).mp hcov
  have hsum1 : IsSumBasis 1 A := by
    rw [isSumBasis_iff]; intro b; refine Nat.succ_le_of_lt ((sumRep_pos_iff A b).mpr ?_)
    obtain ⟨s, c, hcard, hsum⟩ := hsyn b; let s' := s.filter fun i ↦ c i ≠ 0
    have hs'_card : s'.card ≤ 2 := (Finset.card_filter_le s _).trans hcard
    have hs'_sum : ∑ i ∈ s', H.col i = b := (zmod2_sum_filter_ne_zero s c H.col).symm.trans hsum
    rcases (by omega : s'.card = 0 ∨ s'.card = 1 ∨ s'.card = 2) with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hs'_sum
      exact ⟨0, Finset.mem_insert_self 0 _, 0, Finset.mem_insert_self 0 _, by simp [hs'_sum.symm]⟩
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; rw [hi, Finset.sum_singleton] at hs'_sum
      exact ⟨H.col i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        0, Finset.mem_insert_self 0 _, by simp [hs'_sum]⟩
    · obtain ⟨i, j, hij, hi⟩ := Finset.card_eq_two.mp h2; rw [hi, Finset.sum_pair hij] at hs'_sum
      exact ⟨H.col i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        H.col j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hs'_sum⟩
  have hcard : #A ≤ N + 1 := (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans_eq (Finset.card_fin N)))
  refine ⟨Finset.mem_insert_self 0 _, hcard, hsum1, fun hn ↦ ?_⟩
  have hsum2 := (isSumBasis_one_iff_isSumBasis_two_fin_zmod2 hn A).mp hsum1
  exact ⟨hsum2, (isSumBasis_iff_isDiffBasis_of_add_self_eq_zero
    (fun v ↦ zmod2_vec_add_self v)).mp hsum2⟩

private lemma surjective_mulVecLin_of_forall_sum_col {F ι ρ : Type*} [Field F] [Fintype ι]
    (H : Matrix ρ ι F)
    (hsyn : ∀ b : ρ → F, ∃ (s : Finset ι) (c : ι → F), ∑ i ∈ s, c i • H.col i = b) :
    Function.Surjective H.mulVecLin := by
  classical
  intro b; obtain ⟨s, c, hsum⟩ := hsyn b
  refine ⟨fun i ↦ if i ∈ s then c i else 0, ?_⟩
  rw [Matrix.mulVecLin_apply, mulVec_eq_sum_col_local]
  simpa [ite_smul, Finset.sum_ite_mem] using hsum

private lemma finrank_checkedBy_of_surj {F : Type*} [Field F] {n m : ℕ}
    {H : Matrix (Fin n) (Fin m) F} (hsurj : Function.Surjective H.mulVecLin) :
    Module.finrank F H.checkedBy = m - n := by
  have hrank : H.rank = n := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [Matrix.finrank_checkedBy, Fintype.card_fin, hrank]

private lemma exists_isSumBasis_one_fin_zmod2 (n : ℕ) :
    ∃ A : Finset (Fin n → ZMod 2), IsSumBasisFor 1 Set.univ A :=
  ⟨Finset.univ, fun x _ ↦ Nat.succ_le_of_lt ((sumRep_pos_iff _ x).mpr
    ⟨0, Finset.mem_univ _, x, Finset.mem_univ _, zero_add x⟩)⟩

private lemma two_le_nuGroup_fin_zmod2 {n : ℕ} (hn : 1 ≤ n) : 2 ≤ nuGroup (Fin n → ZMod 2) 2 := by
  rw [nuGroup_fin_zmod2_two_eq_one hn]
  obtain ⟨A, hA, hcard⟩ := exists_isSumBasisFor_card_eq_nu (exists_isSumBasis_one_fin_zmod2 n)
  rw [nuGroup_def, ← hcard]; exact two_le_card_of_isSumBasis_one_fin_zmod2 hn hA

/-- Backward theorem for binary covering codes of radius `2`: given a `1`-sum basis
`A : Finset (Fin n → ZMod 2)` containing `0`, `H := nonzeroColsMatrix A` checks a
`[#A - 1, #A - 1 - n]_2` code with surjective syndrome map and covering radius `≤ 2` (and exact
`= 2` when `#A < 2 ^ n`). -/
theorem coveringRadius_checkedBy_nonzeroColsMatrix_le_two
    {n : ℕ} {A : Finset (Fin n → ZMod 2)} (h0 : 0 ∈ A) (hA : IsSumBasis 1 A) :
    let H := nonzeroColsMatrix A
    Function.Surjective H.mulVecLin ∧ Module.finrank (ZMod 2) H.checkedBy = #A - 1 - n ∧
      TauCeti.coveringRadius (H.checkedBy : Set (Fin (A.erase 0).card → ZMod 2)) ≤ 2 ∧
      (#A < 2 ^ n →
        TauCeti.coveringRadius (H.checkedBy : Set (Fin (A.erase 0).card → ZMod 2)) = 2) := by
  intro H; have hsum_col : ∀ b : Fin n → ZMod 2, ∃ (s : Finset (Fin (A.erase 0).card))
      (c : Fin (A.erase 0).card → ZMod 2), s.card ≤ 2 ∧ ∑ i ∈ s, c i • H.col i = b := by
    intro b; obtain ⟨a₁, ha₁, a₂, ha₂, hab⟩ := (sumRep_pos_iff A b).mp (hA b (Set.mem_univ b))
    by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
    · subst h1 h2; exact ⟨∅, 0, by simp, by simpa using hab⟩
    · subst h1; obtain ⟨j₂, hj₂⟩ := exists_col_eq_of_mem_colsMatrix (Finset.mem_erase.mpr ⟨h2, ha₂⟩)
      exact ⟨{j₂}, fun _ ↦ 1, by simp, by
        rw [Finset.sum_singleton, one_smul]; exact hj₂.trans (by simpa using hab)⟩
    · subst h2; obtain ⟨j₁, hj₁⟩ := exists_col_eq_of_mem_colsMatrix (Finset.mem_erase.mpr ⟨h1, ha₁⟩)
      exact ⟨{j₁}, fun _ ↦ 1, by simp, by
        rw [Finset.sum_singleton, one_smul]; exact hj₁.trans (by simpa using hab)⟩
    · obtain ⟨j₁, hj₁⟩ := exists_col_eq_of_mem_colsMatrix (Finset.mem_erase.mpr ⟨h1, ha₁⟩)
      obtain ⟨j₂, hj₂⟩ := exists_col_eq_of_mem_colsMatrix (Finset.mem_erase.mpr ⟨h2, ha₂⟩)
      by_cases hj : j₁ = j₂
      · subst hj; have := hj₁.symm.trans hj₂; subst this
        exact ⟨∅, 0, by simp, by rw [Finset.sum_empty, ← zmod2_vec_add_self a₁, hab]⟩
      · exact ⟨{j₁, j₂}, fun _ ↦ 1, Finset.card_le_two, by
          rw [Finset.sum_pair hj, one_smul, one_smul]; exact (congrArg₂ (· + ·) hj₁ hj₂).trans hab⟩
  have hsurj := surjective_mulVecLin_of_forall_sum_col H fun b ↦
    let ⟨s, c, _, h⟩ := hsum_col b; ⟨s, c, h⟩
  have hdim : Module.finrank (ZMod 2) H.checkedBy = #A - 1 - n := by
    rw [finrank_checkedBy_of_surj hsurj, Finset.card_erase_of_mem h0]
  have hcov : TauCeti.coveringRadius (H.checkedBy : Set (Fin (A.erase 0).card → ZMod 2)) ≤ 2 :=
    (coveringRadius_le_iff_exists_sum_col H.isParityCheckMatrix_checkedBy hsurj 2).mpr hsum_col
  refine ⟨hsurj, hdim, hcov, fun hlt ↦ le_antisymm hcov ?_⟩; by_contra hlt2; push Not at hlt2
  have hsyn1 := (coveringRadius_le_iff_exists_sum_col H.isParityCheckMatrix_checkedBy hsurj 1).mp
    (by omega)
  have huniv : A = Finset.univ := by
    ext b; simp only [Finset.mem_univ, iff_true]; obtain ⟨s, c, hscard, hsum⟩ := hsyn1 b
    rcases (by omega : s.card = 0 ∨ s.card = 1) with hs0 | hs1
    · rw [Finset.card_eq_zero.mp hs0, Finset.sum_empty] at hsum; simpa [hsum] using h0
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hs1; rw [hj, Finset.sum_singleton] at hsum
      rcases zmod2_eq_zero_or_one (c j) with hc0 | hc1
      · simp [hc0] at hsum; simpa [hsum] using h0
      · rw [hc1, one_smul] at hsum; rw [← hsum]
        exact (Finset.mem_erase.mp (colsMatrix_col_mem (A.erase 0) j)).2
  have hcardA : #A = 2 ^ n := by
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card 2]
  omega

/-- Exact equivalence for `1 ≤ n`: `nuGroup (Fin n → ZMod 2) 2 - 1` equals the minimum length
`N ≥ n` of a binary linear `[N, N - n]_2` code of covering radius at most `2`. -/
theorem nuGroup_fin_zmod2_two_sub_one_eq_sInf {n : ℕ} (hn : 1 ≤ n) :
    nuGroup (Fin n → ZMod 2) 2 - 1 =
      sInf {N : ℕ | n ≤ N ∧ ∃ C : TauCeti.LinearCode (ZMod 2) (Fin N),
        Module.finrank (ZMod 2) C = N - n ∧
        TauCeti.coveringRadius (C : Set (Fin N → ZMod 2)) ≤ 2} := by
  let S : Set ℕ := {N : ℕ | n ≤ N ∧ ∃ C : TauCeti.LinearCode (ZMod 2) (Fin N),
    Module.finrank (ZMod 2) C = N - n ∧
    TauCeti.coveringRadius (C : Set (Fin N → ZMod 2)) ≤ 2}
  have hnu_ge : 2 ≤ nuGroup (Fin n → ZMod 2) 2 := two_le_nuGroup_fin_zmod2 hn
  have hmem : nuGroup (Fin n → ZMod 2) 2 - 1 ∈ S := by
    obtain ⟨A, hA, hcard⟩ := exists_isSumBasisFor_card_eq_nu (exists_isSumBasis_one_fin_zmod2 n)
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
      (Nat.lt_of_lt_of_le (by decide) (two_le_card_of_isSumBasis_one_fin_zmod2 hn hA))
    let A' := A.image (· + a₀)
    have h0' : (0 : Fin n → ZMod 2) ∈ A' := Finset.mem_image.mpr ⟨a₀, ha₀, zmod2_vec_add_self a₀⟩
    have hA'basis : IsSumBasis 1 A' := fun x _ ↦ Nat.succ_le_of_lt (by
      obtain ⟨a, ha, b, hb, hab⟩ := (sumRep_pos_iff A x).mp (hA x (Set.mem_univ x))
      exact (sumRep_pos_iff A' x).mpr ⟨a + a₀, Finset.mem_image_of_mem _ ha, b + a₀,
        Finset.mem_image_of_mem _ hb, by rw [add_add_add_comm, zmod2_vec_add_self, add_zero, hab]⟩)
    have hback := coveringRadius_checkedBy_nonzeroColsMatrix_le_two h0' hA'basis
    let N₀ := (A'.erase 0).card; have hN₀ : N₀ = nuGroup (Fin n → ZMod 2) 2 - 1 := by
      dsimp [N₀]; rw [Finset.card_erase_of_mem h0', Finset.card_image_of_injective A
        (fun _ _ ↦ add_right_cancel), hcard]
      change nuGroup (Fin n → ZMod 2) 1 - 1 = nuGroup (Fin n → ZMod 2) 2 - 1
      rw [nuGroup_fin_zmod2_two_eq_one hn]
    have hnN₀ : n ≤ N₀ := by
      have hdim_le := LinearMap.finrank_range_le (nonzeroColsMatrix A').mulVecLin
      rw [LinearMap.range_eq_top.mpr hback.1, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_le
      exact hdim_le
    refine ⟨hN₀ ▸ hnN₀, ?_⟩; rw [← hN₀]
    exact ⟨(nonzeroColsMatrix A').checkedBy, by rw [hback.2.1, ← Finset.card_erase_of_mem h0'],
      hback.2.2.1⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  obtain ⟨hnN, C, hdim, hcov⟩ := Nat.sInf_mem (s := S) ⟨_, hmem⟩
  obtain ⟨H, hH, _⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C
  have hrows : Fintype.card (Fin (sInf S)) - Module.finrank (ZMod 2) C = n := by
    rw [Fintype.card_fin, hdim]; omega
  let H' : Matrix (Fin n) (Fin (sInf S)) (ZMod 2) := H.submatrix (finCongr hrows.symm) id
  have hH' : C.IsParityCheckMatrix H' := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem]; intro x
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH x]
    exact ⟨fun hx ↦ funext fun r ↦ by
        simpa [H', Matrix.mulVec_apply, dotProduct] using congrFun hx (finCongr hrows.symm r),
      fun hx ↦ funext fun r ↦ by
        simpa [H', Matrix.mulVec_apply, dotProduct] using congrFun hx (finCongr hrows r)⟩
  have hfwd := isSumBasis_insert_zero_image_col_of_coveringRadius_le_two hH' hnN hdim hcov
  have hnu_le := (nuGroup_le_card_of_isSumBasis (hfwd.2.2.2 hn).1).trans hfwd.2.1
  change nuGroup (Fin n → ZMod 2) 2 - 1 ≤ sInf S; omega

/-- Exact additive form of `nuGroup_fin_zmod2_two_sub_one_eq_sInf` for `1 ≤ n`. -/
theorem nuGroup_fin_zmod2_two_eq_sInf_add_one {n : ℕ} (hn : 1 ≤ n) :
    nuGroup (Fin n → ZMod 2) 2 =
      sInf {N : ℕ | n ≤ N ∧ ∃ C : TauCeti.LinearCode (ZMod 2) (Fin N),
        Module.finrank (ZMod 2) C = N - n ∧
        TauCeti.coveringRadius (C : Set (Fin N → ZMod 2)) ≤ 2} + 1 := by
  have hsub := nuGroup_fin_zmod2_two_sub_one_eq_sInf hn
  have hnu_ge := two_le_nuGroup_fin_zmod2 hn; omega

end BinaryCoveringRadiusTwo

section PrimeCoveringRadiusTwo

private lemma zero_mem_smul_col_image {p n N : ℕ} [NeZero p] (hn : 1 ≤ n) (hnN : n ≤ N)
    (H : Matrix (Fin n) (Fin N) (ZMod p)) :
    (0 : Fin n → ZMod p) ∈
      (Finset.univ ×ˢ Finset.univ).image fun x : ZMod p × Fin N ↦ x.1 • H.col x.2 :=
  Finset.mem_image.mpr ⟨(0, ⟨0, lt_of_lt_of_le hn hnN⟩),
    Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_univ _), zero_smul _ _⟩

/-- Forward prime-field covering code construction: from any `1`-sum basis or `1`-difference
basis `A : Finset (Fin n → ZMod p)`, `H := colsMatrix A` has surjective syndrome map, checks a
linear code of dimension `#A - n`, and has covering radius at most `2`. -/
theorem coveringRadius_checkedBy_colsMatrix_le_two {p n : ℕ} [Fact p.Prime]
    {A : Finset (Fin n → ZMod p)} (hA : IsSumBasis 1 A ∨ IsDiffBasis 1 A) :
    let H := colsMatrix A
    Function.Surjective H.mulVecLin ∧ Module.finrank (ZMod p) H.checkedBy = #A - n ∧
      TauCeti.coveringRadius (H.checkedBy : Set (Fin #A → ZMod p)) ≤ 2 := by
  intro H; have hsum_col : ∀ b : Fin n → ZMod p, ∃ (s : Finset (Fin #A)) (c : Fin #A → ZMod p),
      s.card ≤ 2 ∧ ∑ i ∈ s, c i • H.col i = b := by
    intro b; rcases hA with hSum | hDiff
    · obtain ⟨a₁, ha₁, a₂, ha₂, hab⟩ := (sumRep_pos_iff A b).mp (hSum b (Set.mem_univ b))
      obtain ⟨j₁, hj₁⟩ := exists_col_eq_of_mem_colsMatrix ha₁
      obtain ⟨j₂, hj₂⟩ := exists_col_eq_of_mem_colsMatrix ha₂
      by_cases hj : j₁ = j₂
      · subst hj; have := hj₁.symm.trans hj₂; subst this
        exact ⟨{j₁}, fun _ ↦ 2, by simp, by
          rw [Finset.sum_singleton, two_smul]; exact (congrArg₂ (· + ·) hj₁ hj₁).trans hab⟩
      · exact ⟨{j₁, j₂}, fun _ ↦ 1, Finset.card_le_two, by
          rw [Finset.sum_pair hj, one_smul, one_smul]; exact (congrArg₂ (· + ·) hj₁ hj₂).trans hab⟩
    · obtain ⟨a₁, ha₁, a₂, ha₂, hab⟩ := (diffRep_pos_iff A b).mp (hDiff b (Set.mem_univ b))
      obtain ⟨j₁, hj₁⟩ := exists_col_eq_of_mem_colsMatrix ha₁
      obtain ⟨j₂, hj₂⟩ := exists_col_eq_of_mem_colsMatrix ha₂
      by_cases hj : j₁ = j₂
      · subst hj; have := hj₁.symm.trans hj₂; subst this
        exact ⟨∅, 0, by simp, by rw [Finset.sum_empty, ← hab, sub_self]⟩
      · refine ⟨{j₁, j₂}, fun i ↦ if i = j₁ then 1 else -1, Finset.card_le_two, ?_⟩
        rw [Finset.sum_pair hj]; simp only [ite_true, one_smul, Ne.symm hj, ite_false, neg_one_smul]
        rw [← sub_eq_add_neg]; exact (congrArg₂ (· - ·) hj₁ hj₂).trans hab
  have hsurj := surjective_mulVecLin_of_forall_sum_col H fun b ↦
    let ⟨s, c, _, h⟩ := hsum_col b; ⟨s, c, h⟩
  exact ⟨hsurj, finrank_checkedBy_of_surj hsurj,
    (coveringRadius_le_iff_exists_sum_col H.isParityCheckMatrix_checkedBy hsurj 2).mpr hsum_col⟩

/-- Converse prime-field covering code implication: for `1 ≤ n` and any `[N, N - n]_p` parity-check
matrix `H` of a linear code of covering radius `≤ 2`, the set `A` of all scalar multiples of
columns of `H` is both a `1`-sum basis and a `1`-difference basis of `Fin n → ZMod p`. -/
theorem isSumBasis_and_isDiffBasis_of_coveringRadius_le_two {p n N : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) {C : TauCeti.LinearCode (ZMod p) (Fin N)}
    {H : Matrix (Fin n) (Fin N) (ZMod p)} (hH : C.IsParityCheckMatrix H)
    (hnN : n ≤ N) (hdim : Module.finrank (ZMod p) C = N - n)
    (hcov : TauCeti.coveringRadius (C : Set (Fin N → ZMod p)) ≤ 2) :
    let A : Finset (Fin n → ZMod p) :=
      (Finset.univ ×ˢ Finset.univ).image fun x : ZMod p × Fin N ↦ x.1 • H.col x.2
    IsSumBasis 1 A ∧ IsDiffBasis 1 A := by
  intro A; have h0 : (0 : Fin n → ZMod p) ∈ A := zero_mem_smul_col_image hn hnN H
  have hneg : ∀ y ∈ A, -y ∈ A := fun y hy ↦ by
    obtain ⟨⟨r, j⟩, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(-r, j),
      Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_univ _), neg_smul r (H.col j)⟩
  have hsyn := (coveringRadius_le_iff_exists_sum_col_of_finrank hH hnN hdim 2).mp hcov
  have hSum : IsSumBasis 1 A := by
    rw [isSumBasis_iff]; intro b; refine Nat.succ_le_of_lt ((sumRep_pos_iff A b).mpr ?_)
    obtain ⟨s, c, hcard, hsum⟩ := hsyn b
    have hmem (r : ZMod p) (j : Fin N) : r • H.col j ∈ A := Finset.mem_image.mpr
      ⟨(r, j), Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_univ _), rfl⟩
    rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2) with hs0 | hs1 | hs2
    · rw [Finset.card_eq_zero.mp hs0, Finset.sum_empty] at hsum
      exact ⟨0, h0, 0, h0, by simp [hsum.symm]⟩
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs1; rw [hi, Finset.sum_singleton] at hsum
      exact ⟨c i • H.col i, hmem (c i) i, 0, h0, by simpa using hsum⟩
    · obtain ⟨i, j, hij, hi⟩ := Finset.card_eq_two.mp hs2; rw [hi, Finset.sum_pair hij] at hsum
      exact ⟨c i • H.col i, hmem (c i) i, c j • H.col j, hmem (c j) j, hsum⟩
  refine ⟨hSum, fun b _ ↦ Nat.succ_le_of_lt ?_⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, hab⟩ := (sumRep_pos_iff A b).mp (hSum b (Set.mem_univ b))
  exact (diffRep_pos_iff A b).mpr ⟨a₁, ha₁, -a₂, hneg a₂ ha₂, by simpa [sub_neg_eq_add] using hab⟩

/-- Cardinality and zero-membership bounds for the scalar-multiple set in
`isSumBasis_and_isDiffBasis_of_coveringRadius_le_two`. -/
theorem zero_mem_and_card_smul_col_image_le {p n N : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hnN : n ≤ N)
    (H : Matrix (Fin n) (Fin N) (ZMod p)) :
    let A : Finset (Fin n → ZMod p) :=
      (Finset.univ ×ˢ Finset.univ).image fun x : ZMod p × Fin N ↦ x.1 • H.col x.2
    0 ∈ A ∧ #A ≤ (p - 1) * N + 1 := by
  intro A; let A₀ := ((Finset.univ.erase (0 : ZMod p)) ×ˢ Finset.univ).image
    fun x : ZMod p × Fin N ↦ x.1 • H.col x.2
  have hsub : A ⊆ insert 0 A₀ := fun y hy ↦ by
    obtain ⟨⟨r, j⟩, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases hr : r = 0
    · subst hr; simp [zero_smul]
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(r, j),
        Finset.mk_mem_product (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩)
          (Finset.mem_univ _), rfl⟩)
  have hcardA₀ : #A₀ ≤ (p - 1) * N := (Finset.card_image_le).trans_eq (by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card p, Finset.card_univ, Fintype.card_fin])
  exact ⟨zero_mem_smul_col_image hn hnN H,
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))⟩

end PrimeCoveringRadiusTwo

section NonVacuityWitnesses

/-- Six-element characteristic-`2` Sidon set `{0, e₀, e₁, e₂, e₃, e₀ + e₁ + e₂ + e₃}` in
`Fin 4 → ZMod 2`. -/
def sidonWitnessFin4 : Finset (Fin 4 → ZMod 2) :=
  {0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1, Function.const (Fin 4) 1}

/-- Five-element `1`-sum basis `{0, e₀, e₁, e₂, e₀ + e₁ + e₂}` in `Fin 3 → ZMod 2`. -/
def sumBasisWitnessFin3 : Finset (Fin 3 → ZMod 2) :=
  {0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Function.const (Fin 3) 1}

/-- Five-element `1`-sum and `1`-difference basis `{0, e₀, 2 • e₀, e₁, 2 • e₁}` in
`Fin 2 → ZMod 3`. -/
def basisWitnessFin2ZMod3 : Finset (Fin 2 → ZMod 3) :=
  {0, Pi.single 0 1, (2 : ZMod 3) • Pi.single 0 1, Pi.single 1 1, (2 : ZMod 3) • Pi.single 1 1}

private lemma card_sidonWitnessFin4 : #sidonWitnessFin4 = 6 := by decide
private lemma zero_mem_sidonWitnessFin4 : (0 : Fin 4 → ZMod 2) ∈ sidonWitnessFin4 := by
  simp [sidonWitnessFin4]
private lemma isCharTwoSidon_sidonWitnessFin4 :
    IsCharTwoSidon (sidonWitnessFin4 : Set (Fin 4 → ZMod 2)) := by
  rw [isCharTwoSidon_iff]; simp only [Finset.mem_coe]; decide
private lemma span_sidonWitnessFin4_eq_top :
    Submodule.span (ZMod 2) (sidonWitnessFin4 : Set (Fin 4 → ZMod 2)) = ⊤ := by
  rw [eq_top_iff]; intro v _
  rw [show v = ∑ i : Fin 4, v i • Pi.single i (1 : ZMod 2) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  fin_cases i <;> simp [sidonWitnessFin4]

/-- **Witness 1 (Sidon-to-code)**: `nonzeroColsMatrix sidonWitnessFin4` checks a nonzero
`[5, 1, 5]_2` binary linear code of length `5`, dimension `1`, and minimum distance `5`. -/
theorem witness_binary_minDist_five_code :
    let H := nonzeroColsMatrix sidonWitnessFin4
    (sidonWitnessFin4.erase 0).card = 5 ∧ H.checkedBy ≠ ⊥ ∧
      Module.finrank (ZMod 2) H.checkedBy = 1 ∧
      5 ≤ (H.checkedBy : Set (Fin (sidonWitnessFin4.erase 0).card → ZMod 2)).hammingMinDist ∧
      (H.checkedBy : Set (Fin (sidonWitnessFin4.erase 0).card → ZMod 2)).hammingMinDist = 5 := by
  intro H; have hcard5 : (sidonWitnessFin4.erase 0).card = 5 := by
    rw [Finset.card_erase_of_mem zero_mem_sidonWitnessFin4, card_sidonWitnessFin4]
  have hdim1 : Module.finrank (ZMod 2) H.checkedBy = 1 := by
    rw [finrank_checkedBy_nonzeroColsMatrix_eq_of_span_eq_top zero_mem_sidonWitnessFin4
      span_sidonWitnessFin4_eq_top, card_sidonWitnessFin4]
  have h5 := five_le_hammingMinDist_nonzeroColsMatrix zero_mem_sidonWitnessFin4
    isCharTwoSidon_sidonWitnessFin4 (by rw [card_sidonWitnessFin4]; omega)
  have hle : (H.checkedBy : Set (Fin (sidonWitnessFin4.erase 0).card → ZMod 2)).hammingMinDist ≤
      5 := by simpa [hcard5] using (Set.hammingMinDist_le_card
    (C := (H.checkedBy : Set (Fin (sidonWitnessFin4.erase 0).card → ZMod 2))))
  exact ⟨hcard5, fun hbot ↦ by rw [hbot, finrank_bot] at hdim1; omega,
    hdim1, h5, le_antisymm hle h5⟩

/-- **Witness 1b (code-to-Sidon on `repetitionCode (ZMod 2) (Fin 5)`)**: explicit `[5, 1, 5]_2`
repetition code in `Fin 5 → ZMod 2` checked by `{e₀, e₁, e₂, e₃, e₀ + e₁ + e₂ + e₃}`, yielding
a `5`-element nonzero characteristic-`2` Sidon set and a `6`-element Sidon set containing `0`. -/
theorem witness_repetitionCode_fin_five_zmod2_sidon :
    let C : TauCeti.LinearCode (ZMod 2) (Fin 5) := TauCeti.repetitionCode (ZMod 2) (Fin 5)
    let H : Matrix (Fin 4) (Fin 5) (ZMod 2) := Matrix.of fun r j ↦
      if (j : ℕ) < 4 then (if r.1 = j.1 then 1 else 0) else 1
    C ≠ ⊥ ∧ Module.finrank (ZMod 2) C = 1 ∧
      5 ≤ (C : Set (Fin 5 → ZMod 2)).hammingMinDist ∧ C.IsParityCheckMatrix H ∧
      Function.Injective H.col ∧ (Finset.univ.image H.col).card = 5 ∧ 0 ∉ Set.range H.col ∧
      IsCharTwoSidon (insert 0 (Set.range H.col)) ∧ IsCharTwoSidon (Set.range H.col) := by
  intro C H; have hC_ne : C ≠ ⊥ := fun hbot ↦ by
    have h1 := (TauCeti.mem_repetitionCode (ZMod 2) (Fin 5)).mpr ⟨1, rfl⟩
    rw [← show C = TauCeti.repetitionCode (ZMod 2) (Fin 5) from rfl, hbot, Submodule.mem_bot] at h1
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrFun h1 0)
  have hH : C.IsParityCheckMatrix H := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem]; intro x; rw [TauCeti.mem_repetitionCode]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hx ↦ ⟨x 4, funext fun j ↦ ?_⟩⟩
    · subst ha; ext r; fin_cases r <;> simp [H, Matrix.mulVec_apply, dotProduct,
        Fin.sum_univ_five, CharTwo.add_self_eq_zero]
    · fin_cases j
      · exact Eq.symm (by simpa [H, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_five,
          zmod2_add_eq_zero_iff] using congrFun hx 0)
      · exact Eq.symm (by simpa [H, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_five,
          zmod2_add_eq_zero_iff] using congrFun hx 1)
      · exact Eq.symm (by simpa [H, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_five,
          zmod2_add_eq_zero_iff] using congrFun hx 2)
      · exact Eq.symm (by simpa [H, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_five,
          zmod2_add_eq_zero_iff] using congrFun hx 3)
      · rfl
  have hdim : Module.finrank (ZMod 2) C = 1 := by
    classical
    let _ := Fintype.ofFinite C
    have hfin := Module.card_eq_pow_finrank (K := ZMod 2) (V := C)
    rw [← Nat.card_eq_fintype_card, show Nat.card C = 2 by
      change Nat.card (TauCeti.repetitionCode (ZMod 2) (Fin 5)) = 2
      rw [TauCeti.natCard_repetitionCode, Nat.card_eq_fintype_card, ZMod.card 2],
      ZMod.card 2] at hfin
    exact Nat.pow_right_injective (by decide : 1 < 2) (hfin.symm.trans (pow_one 2).symm)
  have hd : 5 ≤ (C : Set (Fin 5 → ZMod 2)).hammingMinDist := by
    simp [C, TauCeti.hammingMinDist_repetitionCode]
  have hback := isCharTwoSidon_of_five_le_hammingMinDist hC_ne hdim hd hH
  exact ⟨hC_ne, hdim, hd, hH, hback.1, hback.2.1, hback.2.2.1, hback.2.2.2.1, hback.2.2.2.2.1⟩

private lemma card_sumBasisWitnessFin3 : #sumBasisWitnessFin3 = 5 := by decide
private lemma zero_mem_sumBasisWitnessFin3 : (0 : Fin 3 → ZMod 2) ∈ sumBasisWitnessFin3 := by
  simp [sumBasisWitnessFin3]

private lemma isSumBasis_one_sumBasisWitnessFin3 : IsSumBasis 1 sumBasisWitnessFin3 := by
  rw [isSumBasis_iff]; intro x
  refine Nat.succ_le_of_lt ((sumRep_pos_iff sumBasisWitnessFin3 x).mpr ?_)
  have hm0 := zero_mem_sumBasisWitnessFin3
  have hms (i : Fin 3) : Pi.single i (1 : ZMod 2) ∈ sumBasisWitnessFin3 := by
    fin_cases i <;> simp [sumBasisWitnessFin3]
  have hmc : Function.const (Fin 3) (1 : ZMod 2) ∈ sumBasisWitnessFin3 := by
    simp [sumBasisWitnessFin3]
  rcases zmod2_eq_zero_or_one (x 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (x 2) with h2 | h2
  · exact ⟨_, hm0, _, hm0, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨_, hms 2, _, hm0, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨_, hms 1, _, hm0, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨_, hms 1, _, hms 2, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨_, hms 0, _, hm0, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨_, hms 0, _, hms 2, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨_, hms 0, _, hms 1, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨_, hmc, _, hm0, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩

/-- **Witness 2**: `[4, 1]_2` binary linear code of covering radius `2` constructed from the
`5`-element `1`-sum basis `sumBasisWitnessFin3` in `Fin 3 → ZMod 2`. -/
theorem witness_binary_coveringRadius_two_code :
    let H := nonzeroColsMatrix sumBasisWitnessFin3
    (sumBasisWitnessFin3.erase 0).card = 4 ∧ H.checkedBy ≠ ⊥ ∧
      Module.finrank (ZMod 2) H.checkedBy = 1 ∧
      TauCeti.coveringRadius
        (H.checkedBy : Set (Fin (sumBasisWitnessFin3.erase 0).card → ZMod 2)) = 2 := by
  intro H; have hcard4 : (sumBasisWitnessFin3.erase 0).card = 4 := by
    rw [Finset.card_erase_of_mem zero_mem_sumBasisWitnessFin3, card_sumBasisWitnessFin3]
  have hback := coveringRadius_checkedBy_nonzeroColsMatrix_le_two
    zero_mem_sumBasisWitnessFin3 isSumBasis_one_sumBasisWitnessFin3
  have hdim1 : Module.finrank (ZMod 2) H.checkedBy = 1 := by
    simpa [card_sumBasisWitnessFin3] using hback.2.1
  exact ⟨hcard4, fun hbot ↦ by rw [hbot, finrank_bot] at hdim1; omega,
    hdim1, hback.2.2.2 (by rw [card_sumBasisWitnessFin3]; decide)⟩

private lemma card_basisWitnessFin2ZMod3 : #basisWitnessFin2ZMod3 = 5 := by decide
private lemma zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private lemma isSumBasis_one_basisWitnessFin2ZMod3 : IsSumBasis 1 basisWitnessFin2ZMod3 := by
  rw [isSumBasis_iff]; intro v
  refine Nat.succ_le_of_lt ((sumRep_pos_iff basisWitnessFin2ZMod3 v).mpr ?_)
  have hv : v = v 0 • Pi.single 0 (1 : ZMod 3) + v 1 • Pi.single 1 (1 : ZMod 3) := by
    ext i; fin_cases i <;> simp
  exact ⟨_, by rcases zmod3_cases (v 0) with h0 | h0 | h0 <;> simp [h0, basisWitnessFin2ZMod3],
    _, by rcases zmod3_cases (v 1) with h1 | h1 | h1 <;> simp [h1, basisWitnessFin2ZMod3], hv.symm⟩

/-- **Witness 3**: `[5, 3]_3` ternary linear code of covering radius `≤ 2` constructed from the
`5`-element `1`-sum basis `basisWitnessFin2ZMod3` in `Fin 2 → ZMod 3`. -/
theorem witness_ternary_coveringRadius_le_two_code :
    let H := colsMatrix basisWitnessFin2ZMod3
    #basisWitnessFin2ZMod3 = 5 ∧ H.checkedBy ≠ ⊥ ∧ Module.finrank (ZMod 3) H.checkedBy = 3 ∧
      TauCeti.coveringRadius (H.checkedBy : Set (Fin #basisWitnessFin2ZMod3 → ZMod 3)) ≤ 2 := by
  intro H; have hfwd := coveringRadius_checkedBy_colsMatrix_le_two
    (Or.inl isSumBasis_one_basisWitnessFin2ZMod3)
  have hdim3 : Module.finrank (ZMod 3) H.checkedBy = 3 := by
    simpa [card_basisWitnessFin2ZMod3] using hfwd.2.1
  exact ⟨card_basisWitnessFin2ZMod3, fun hbot ↦ by rw [hbot, finrank_bot] at hdim3; omega,
    hdim3, hfwd.2.2⟩

end NonVacuityWitnesses

end Papers.arxiv_2501_11736
