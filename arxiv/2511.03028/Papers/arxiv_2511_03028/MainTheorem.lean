module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Alejandro Leyva, "Chromatic
   numbers of rank-two Abelian Cayley graphs", arXiv:2511.03028v1,
   https://arxiv.org/abs/2511.03028v1, DOI: https://doi.org/10.1007/s00373-026-03080-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03028.DimFour
public import Papers.arxiv_2511_03028.MainInduction

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Main Theorem for Rank-Two Standardized Abelian Cayley Graphs (`arXiv:2511.03028`)

Formalizes the `5 × 2` base case and the main theorem for all `m × 2` integer Heuberger matrices
with `m ≥ 5`, together with the direct `SimpleGraph.chromaticNumber` formulation, the rank-two
instance of the main conjecture, and concrete full-rank non-vacuity witnesses, all proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.03028».five_by_two_sacg_chromaticNumber`
- `Papers.«arxiv-2511.03028».main_theorem`
- `Papers.«arxiv-2511.03028».main_theorem_simpleGraph`
- `Papers.«arxiv-2511.03028».mainConjecture_rank_two`
- `Papers.«arxiv-2511.03028».nonvacuity_five_by_two`
- `Papers.«arxiv-2511.03028».nonvacuity_six_by_two`

## Source correspondence

- `arXiv:2511.03028`, `main.tex`: Theorem 1.1 (`thm:main`), Remark for `r = 2`, and Theorem 3.2
  (`thm:base-case-for-main-thm`).
-/

namespace Papers.arxiv_2511_03028

public section

/-! ### Private Algebraic, Matrix, and Reduction Helpers -/

private def signedPermOf {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => if j = σ i then ε i else 0

private lemma isSignedPermMatrix_signedPermOf {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : IsSignedPermMatrix (signedPermOf σ ε) :=
  (isSignedPermMatrix_iff _).mpr ⟨σ, ε, hε, fun _ _ => rfl⟩

private lemma signedPermOf_mul_apply {m r : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ)
    (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) (j : Fin r) :
    (signedPermOf σ ε * M) i j = ε i * M (σ i) j := by
  simp [signedPermOf, Matrix.mul_apply]

private lemma not_one_of_dvd_three_comb {a b x y : ℤ} (ha : (3 : ℤ) ∣ a) (hb : (3 : ℤ) ∣ b)
    (h : x * a + y * b = 1) : False := by
  have h3 : (3 : ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb y)
  omega

private lemma exists_pm_dvd_three_add {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (3 : ℤ) ∣ a + ε * b := by
  by_cases h : a % 3 = b % 3
  · exact ⟨-1, Or.inr rfl, by omega⟩
  · exact ⟨1, Or.inl rfl, by omega⟩

private lemma exists_pm_dvd_three_sub {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (3 : ℤ) ∣ ε * a - 1 := by
  by_cases h : a % 3 = 1
  · exact ⟨1, Or.inl rfl, by omega⟩
  · exact ⟨-1, Or.inr rfl, by omega⟩

private lemma exists_pm_dvd_three_add_one {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (3 : ℤ) ∣ a + ε := by
  by_cases h : a % 3 = 1
  · exact ⟨-1, Or.inr rfl, by omega⟩
  · exact ⟨1, Or.inl rfl, by omega⟩

private lemma exists_perm_move_pair_to_01_fin5 {i j : Fin 5} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0 = i ∧ σ 1 = j := by
  let τ := Equiv.swap (0 : Fin 5) i
  have hj' : τ.symm j ≠ 0 := fun h =>
    hij ((by simpa [τ] using congrArg τ h : j = i).symm)
  refine ⟨(Equiv.swap (1 : Fin 5) (τ.symm j)).trans τ, ?_, by simp⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) hj'.symm]
  exact Equiv.swap_apply_left 0 i

private lemma col1_zero_le_three {m : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin 2) ℤ)
    (hnl : ¬ SACGLoop M) (hcol1 : ∀ i, M i 1 = 0) :
    SACGChromaticNumber M ≤ 3 := by
  let M₁ : Matrix (Fin m) (Fin 1) ℤ := M.submatrix id (1 : Fin 2).succAbove
  have hred : (fun i => M i 1) ∈ colSpan M₁ := by
    have hz : (fun i => M i 1) = 0 := funext hcol1
    rw [hz]
    exact AddSubgroup.zero_mem _
  have hiso : SACGIso M M₁ := sacgIso_deleteRedundantCol M 1 hred
  rw [sacgChromaticNumber_eq_of_iso hiso]
  have hnl₁ : ¬ SACGLoop M₁ := (sacgLoop_iff_of_iso hiso).not.mp hnl
  have htom := tomato_cage_theorem hm M₁
  rcases Int.even_or_odd (∑ i : Fin m, M₁ i 0) with hev | hodd
  · rw [htom.2.2.1 hnl₁ hev]; norm_num
  · rw [htom.2.2.2 hnl₁ hodd]

private lemma not_sacgLoop_of_deleteZeroRow {m r : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin r) ℤ) (M' : Matrix (Fin (m + 1)) (Fin r) ℤ)
    (i₀ : Fin (m + 2)) (hzero : ∀ j, M i₀ j = 0)
    (hrest : ∀ (i : Fin (m + 1)) j, M (i₀.succAbove i) j = M' i j)
    (hnl : ¬ SACGLoop M) : ¬ SACGLoop M' := by
  intro hl'
  rcases (sacgLoop_iff_exists_coeff M').mp hl' with ⟨k, c, hc⟩
  apply hnl
  refine (sacgLoop_iff_exists_coeff M).mpr ⟨i₀.succAbove k, c, fun i => ?_⟩
  by_cases hi : i = i₀
  · subst hi
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    exact (ite_eq_right_iff.mpr fun h => absurd h.symm (Fin.succAbove_ne i k)).symm
  · rcases Fin.exists_succAbove_eq hi with ⟨i', rfl⟩
    have heq : (∑ j : Fin r, c j * M (i₀.succAbove i') j) = ∑ j : Fin r, c j * M' i' j :=
      Finset.sum_congr rfl fun j _ => by rw [hrest i' j]
    rw [heq, hc i']
    by_cases h : i' = k
    · subst h; simp
    · have hne : i₀.succAbove i' ≠ i₀.succAbove k := fun h' => h (Fin.succAbove_right_injective h')
      simp [h, hne]

private lemma two_zero_top_row_3x2_le_three (Z : Matrix (Fin 3) (Fin 2) ℤ)
    (h00 : Z 0 0 = 2) (h01 : Z 0 1 = 0) (hdiv3 : (3 : ℤ) ∣ Z 1 1 - Z 2 1)
    (hnl : ¬ SACGLoop Z) :
    SACGChromaticNumber Z ≤ 3 := by
  by_cases hz : HasZeroRow Z
  · rcases (hasZeroRow_iff Z).mp hz with ⟨i₀, hi₀⟩
    fin_cases i₀
    · have h0 : Z 0 0 = 0 := hi₀ 0; omega
    · let K : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; Z 2 0, Z 2 1]
      have hrest : ∀ (i : Fin 2) (j : Fin 2), Z ((1 : Fin 3).succAbove i) j = K i j := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [K, h00, h01]
      rw [sacgChromaticNumber_deleteZeroRow Z K 1 hi₀ hrest]
      have hnlK : ¬ SACGLoop K := not_sacgLoop_of_deleteZeroRow Z K 1 hi₀ hrest hnl
      have h11 : Z 1 1 = 0 := hi₀ 1
      have h3_21 : (3 : ℤ) ∣ Z 2 1 := by
        rw [h11, zero_sub] at hdiv3; exact dvd_neg.mp hdiv3
      have hdet : (3 : ℤ) ∣ K.det := by
        simp only [K, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_mul, sub_zero]
        exact dvd_mul_of_dvd_right h3_21 2
      exact sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det K hnlK hdet
    · let K : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; Z 1 0, Z 1 1]
      have hrest : ∀ (i : Fin 2) (j : Fin 2), Z ((2 : Fin 3).succAbove i) j = K i j := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [K, h00, h01, Fin.succAbove]
      rw [sacgChromaticNumber_deleteZeroRow Z K 2 hi₀ hrest]
      have hnlK : ¬ SACGLoop K := not_sacgLoop_of_deleteZeroRow Z K 2 hi₀ hrest hnl
      have h21 : Z 2 1 = 0 := hi₀ 1
      have h3_11 : (3 : ℤ) ∣ Z 1 1 := by rwa [h21, sub_zero] at hdiv3
      have hdet : (3 : ℤ) ∣ K.det := by
        simp only [K, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_mul, sub_zero]
        exact dvd_mul_of_dvd_right h3_11 2
      exact sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det K hnlK hdet
  · by_cases hcol1 : Z 1 1 ≠ 0 ∨ Z 2 1 ≠ 0
    · rcases exists_mhnf_iso_of_top_row_ready Z hz (by omega) h01
          (by rw [h00]; exact dvd_mul_of_dvd_right hdiv3 2) hcol1 with
        ⟨Z', hMHNF, hiso, hZ'00, _⟩
      rw [sacgChromaticNumber_eq_of_iso hiso]
      have hnl' : ¬ SACGLoop Z' := (sacgLoop_iff_of_iso hiso).not.mp hnl
      have hne' : ¬ IsExceptional3x2 Z' := by
        intro hex
        have h1 : Z' 0 0 = 1 := by
          rcases (isExceptional3x2_iff Z').mp hex with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
            ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> exact h
        omega
      have hcls := three_by_two_chromaticNumber hMHNF
      by_cases hb : Even (Z' 0 0 + Z' 1 0 + Z' 2 0) ∧ Even (Z' 1 1 + Z' 2 1)
      · rw [hcls.2.1 hb]; norm_num
      · rw [hcls.2.2.2 hnl' hb hne']
    · push Not at hcol1
      refine col1_zero_le_three (by decide) Z hnl fun i => ?_
      fin_cases i <;> [exact h01; exact hcol1.1; exact hcol1.2]

/-! ### Step 1: Existence of Two Linearly Dependent Rows -/

private lemma det_eq_zero_of_ortho {a₀ a₁ b₀ b₁ c₀ c₁ : ℤ}
    (hc : c₀ ≠ 0 ∨ c₁ ≠ 0)
    (ha : c₀ * a₀ + c₁ * a₁ = 0) (hb : c₀ * b₀ + c₁ * b₁ = 0) :
    a₀ * b₁ = a₁ * b₀ := by
  rcases hc with hc0 | hc1
  · have hmul : c₀ * (a₀ * b₁ - a₁ * b₀) = 0 := by linear_combination b₁ * ha - a₁ * hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0)
  · have hmul : c₁ * (a₀ * b₁ - a₁ * b₀) = 0 := by linear_combination a₀ * hb - b₀ * ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc1)

private lemma exists_dep_rows_of_top_merge_div3 (N : Matrix (Fin 5) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow N) (hgt3 : ¬ SACGChromaticNumber N ≤ 3)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h3Y : RowDivBy
      !![N 0 0 + ε * N 1 0, N 0 1 + ε * N 1 1; N 2 0, N 2 1; N 3 0, N 3 1; N 4 0, N 4 1] 3) :
    ∃ a b : Fin 5, a ≠ b ∧ N a 0 * N b 1 = N a 1 * N b 0 := by
  let M_Y : Matrix (Fin 4) (Fin 2) ℤ :=
    !![N 0 0 + ε * N 1 0, N 0 1 + ε * N 1 1; N 2 0, N 2 1; N 3 0, N 3 1; N 4 0, N 4 1]
  have hhom : SACGHom N M_Y :=
    sacgHom_of_signedRowMerge N M_Y ![0, 0, 1, 2, 3] ![1, ε, 1, 1, 1]
      (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact hε)
      (fun k j => by fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_five, M_Y])
  have hgt3Y : ¬ SACGChromaticNumber M_Y ≤ 3 :=
    fun hle => hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhom) hle)
  by_cases hzY : HasZeroRow M_Y
  · rcases (hasZeroRow_iff M_Y).mp hzY with ⟨r, hr⟩
    fin_cases r
    · have h0 : N 0 0 + ε * N 1 0 = 0 := by simpa [M_Y] using hr 0
      have h1 : N 0 1 + ε * N 1 1 = 0 := by simpa [M_Y] using hr 1
      refine ⟨0, 1, by decide, ?_⟩
      linear_combination N 1 1 * h0 - N 1 0 * h1
    · exfalso; exact hnz ((hasZeroRow_iff N).mpr ⟨2, Fin.forall_fin_two.mpr
        ⟨by simpa [M_Y] using hr 0, by simpa [M_Y] using hr 1⟩⟩)
    · exfalso; exact hnz ((hasZeroRow_iff N).mpr ⟨3, Fin.forall_fin_two.mpr
        ⟨by simpa [M_Y] using hr 0, by simpa [M_Y] using hr 1⟩⟩)
    · exfalso; exact hnz ((hasZeroRow_iff N).mpr ⟨4, Fin.forall_fin_two.mpr
        ⟨by simpa [M_Y] using hr 0, by simpa [M_Y] using hr 1⟩⟩)
  · have hlY : SACGLoop M_Y := not_not.mp fun hnlY =>
      hgt3Y (four_by_two_three_div_row M_Y hzY hnlY h3Y)
    rcases (sacgLoop_iff_exists_coeff M_Y).mp hlY with ⟨k, c, hc⟩
    have hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h
      push Not at h
      have hk := hc k
      simp [Fin.sum_univ_two, h.1, h.2] at hk
    fin_cases k
    · exact ⟨2, 3, by decide, det_eq_zero_of_ortho hc_ne
        (by simpa [Fin.sum_univ_two, M_Y] using hc 1)
        (by simpa [Fin.sum_univ_two, M_Y] using hc 2)⟩
    · exact ⟨3, 4, by decide, det_eq_zero_of_ortho hc_ne
        (by simpa [Fin.sum_univ_two, M_Y] using hc 2)
        (by simpa [Fin.sum_univ_two, M_Y] using hc 3)⟩
    · exact ⟨2, 4, by decide, det_eq_zero_of_ortho hc_ne
        (by simpa [Fin.sum_univ_two, M_Y] using hc 1)
        (by simpa [Fin.sum_univ_two, M_Y] using hc 3)⟩
    · exact ⟨2, 3, by decide, det_eq_zero_of_ortho hc_ne
        (by simpa [Fin.sum_univ_two, M_Y] using hc 1)
        (by simpa [Fin.sum_univ_two, M_Y] using hc 2)⟩

private lemma exists_dependent_rows (M : Matrix (Fin 5) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hgt3 : ¬ SACGChromaticNumber M ≤ 3) :
    ∃ a b : Fin 5, a ≠ b ∧ M a 0 * M b 1 = M a 1 * M b 0 := by
  rcases exists_row_div_three_or_sum_sub_div_three M with h3 | ⟨i, j, ε, hij, hε, hdiv⟩
  · rcases (rowDivBy_iff M 3).mp h3 with ⟨i₀, hi₀⟩
    let σ : Equiv.Perm (Fin 5) := Equiv.swap i₀ 4
    let N : Matrix (Fin 5) (Fin 2) ℤ := M.submatrix σ id
    have hiso : SACGIso M N := sacgIso_permRows M σ
    have hnzN : ¬ HasZeroRow N := fun h =>
      let ⟨r, hr⟩ := (hasZeroRow_iff N).mp h; hnz ((hasZeroRow_iff M).mpr ⟨σ r, hr⟩)
    have hgt3N : ¬ SACGChromaticNumber N ≤ 3 := by
      rwa [← sacgChromaticNumber_eq_of_iso hiso]
    have h3Y : RowDivBy
        !![N 0 0 + 1 * N 1 0, N 0 1 + 1 * N 1 1; N 2 0, N 2 1; N 3 0, N 3 1; N 4 0, N 4 1] 3 :=
      (rowDivBy_iff _ 3).mpr ⟨3, fun k => by
        fin_cases k <;> simpa [N, σ] using hi₀ _⟩
    rcases exists_dep_rows_of_top_merge_div3 N hnzN hgt3N 1 (Or.inl rfl) h3Y with
      ⟨a, b, hab, hdet⟩
    exact ⟨σ a, σ b, σ.injective.ne hab, hdet⟩
  · rcases exists_perm_move_pair_to_01_fin5 hij with ⟨σ, hσ0, hσ1⟩
    let N : Matrix (Fin 5) (Fin 2) ℤ := M.submatrix σ id
    have hiso : SACGIso M N := sacgIso_permRows M σ
    have hnzN : ¬ HasZeroRow N := fun h =>
      let ⟨r, hr⟩ := (hasZeroRow_iff N).mp h; hnz ((hasZeroRow_iff M).mpr ⟨σ r, hr⟩)
    have hgt3N : ¬ SACGChromaticNumber N ≤ 3 := by
      rwa [← sacgChromaticNumber_eq_of_iso hiso]
    have h3Y : RowDivBy
        !![N 0 0 + ε * N 1 0, N 0 1 + ε * N 1 1; N 2 0, N 2 1; N 3 0, N 3 1; N 4 0, N 4 1] 3 :=
      (rowDivBy_iff _ 3).mpr ⟨0, fun k => by
        fin_cases k <;> simpa [N, hσ0, hσ1] using hdiv _⟩
    rcases exists_dep_rows_of_top_merge_div3 N hnzN hgt3N ε hε h3Y with
      ⟨a, b, hab, hdet⟩
    exact ⟨σ a, σ b, σ.injective.ne hab, hdet⟩

/-! ### Step 2: Unimodular Reduction to Two Zeroes in Column 1 -/

private lemma exists_two_zero_col1_iso (M : Matrix (Fin 5) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (hgt3 : ¬ SACGChromaticNumber M ≤ 3) :
    ∃ M₁ : Matrix (Fin 5) (Fin 2) ℤ,
      SACGIso M M₁ ∧ ¬ HasZeroRow M₁ ∧ ¬ SACGLoop M₁ ∧ ¬ SACGChromaticNumber M₁ ≤ 3 ∧
      0 < M₁ 0 0 ∧ 0 < M₁ 1 0 ∧ M₁ 0 1 = 0 ∧ M₁ 1 1 = 0 := by
  rcases exists_dependent_rows M hnz hgt3 with ⟨a, b, hab, hdet⟩
  rcases exists_perm_move_pair_to_01_fin5 hab with ⟨σ, hσ0, hσ1⟩
  let N : Matrix (Fin 5) (Fin 2) ℤ := M.submatrix σ id
  have hisoN : SACGIso M N := sacgIso_permRows M σ
  have hnzN : ¬ HasZeroRow N := fun h =>
    let ⟨r, hr⟩ := (hasZeroRow_iff N).mp h; hnz ((hasZeroRow_iff M).mpr ⟨σ r, hr⟩)
  have hdetN : N 0 0 * N 1 1 = N 0 1 * N 1 0 := by simpa [N, hσ0, hσ1] using hdet
  set x := N 0 0; set y := N 0 1
  have hxy_ne : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ =>
    hnzN ((hasZeroRow_iff N).mpr ⟨0, Fin.forall_fin_two.mpr ⟨hx, hy⟩⟩)
  set g : ℤ := (Int.gcd x y : ℤ)
  have hg_pos : 0 < g := by
    have hne : Int.gcd x y ≠ 0 := fun h0 => hxy_ne (Int.gcd_eq_zero_iff.mp h0)
    omega
  rcases Int.gcd_dvd_left (a := x) (b := y) with ⟨x', hx'⟩
  rcases Int.gcd_dvd_right (a := x) (b := y) with ⟨y', hy'⟩
  have hbez : g = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
  have hdetU : x' * Int.gcdA x y + y' * Int.gcdB x y = 1 := by
    apply mul_left_cancel₀ (ne_of_gt hg_pos)
    calc g * (x' * Int.gcdA x y + y' * Int.gcdB x y)
        = (g * x') * Int.gcdA x y + (g * y') * Int.gcdB x y := by ring
      _ = x * Int.gcdA x y + y * Int.gcdB x y := by rw [← hx', ← hy']
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![Int.gcdA x y, -y'; Int.gcdB x y, x']
  have hU : IsUnimodular U := (isUnimodular_iff U).mpr (Or.inl <| by
    simp only [U, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]
    linarith)
  let N₁ : Matrix (Fin 5) (Fin 2) ℤ := N * U
  have hnzN₁ : ¬ HasZeroRow N₁ := (hasZeroRow_mul_unimodular_iff N hU).not.mpr hnzN
  have hN₁_00 : N₁ 0 0 = g := by
    simp only [N₁, U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    exact hbez.symm
  have hN₁_01 : N₁ 0 1 = 0 := by
    simp only [N₁, U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    change x * -y' + y * x' = 0
    have hx1 : x = g * x' := hx'
    have hy1 : y = g * y' := hy'
    linear_combination -y' * hx1 + x' * hy1
  have hN₁_11 : N₁ 1 1 = 0 := by
    simp only [N₁, U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    apply mul_left_cancel₀ (ne_of_gt hg_pos)
    calc g * (N 1 0 * -y' + N 1 1 * x')
        = N 1 1 * (g * x') - N 1 0 * (g * y') := by ring
      _ = N 1 1 * x - N 1 0 * y := by rw [← hx', ← hy']
      _ = 0 := by linarith [hdetN]
      _ = g * 0 := (mul_zero g).symm
  have hN₁_10_ne : N₁ 1 0 ≠ 0 := fun h0 =>
    hnzN₁ ((hasZeroRow_iff N₁).mpr ⟨1, Fin.forall_fin_two.mpr ⟨h0, hN₁_11⟩⟩)
  let s : ℤ := if 0 ≤ N₁ 1 0 then 1 else -1
  let P : Matrix (Fin 5) (Fin 5) ℤ := signedPermOf (Equiv.refl _) ![1, s, 1, 1, 1]
  have hP : IsSignedPermMatrix P := isSignedPermMatrix_signedPermOf _ _ fun i => by
    fin_cases i <;> first | exact Or.inl rfl | (dsimp [s]; split_ifs <;> simp)
  let M₁ : Matrix (Fin 5) (Fin 2) ℤ := P * N₁
  have hiso : SACGIso M M₁ :=
    sacgIso_trans hisoN (sacgIso_trans (sacgIso_mul_unimodular N hU) (sacgIso_signedPerm_mul hP N₁))
  refine ⟨M₁, hiso, (hasZeroRow_signedPerm_mul_iff hP N₁).not.mpr hnzN₁,
    (sacgLoop_iff_of_iso hiso).not.mp hnl,
    by rwa [← sacgChromaticNumber_eq_of_iso hiso], ?_, ?_, ?_, ?_⟩
  · simpa [M₁, P, signedPermOf_mul_apply, hN₁_00] using hg_pos
  · simp only [M₁, P, signedPermOf_mul_apply, Equiv.refl_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, s]
    split_ifs <;> omega
  · simp [M₁, P, signedPermOf_mul_apply, hN₁_01]
  · simp [M₁, P, signedPermOf_mul_apply, hN₁_11]

/-! ### Step 3: Forcing `w₄₂ = w₅₂ = 1` via L-Shaped `3 × 2` Classification -/

private lemma lShaped_reduce_iso {w42 w52 a b : ℤ} (hb : 2 ≤ |b|) :
    ∃ (w b' : ℤ), SACGIso !![w42, 0; w52, 0; a, b] !![w42, 0; w52, 0; w, b'] ∧
      2 ≤ b' ∧ -b' ≤ 2 * w ∧ w ≤ 0 := by
  let sb : ℤ := if 0 ≤ b then 1 else -1
  let U₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, sb]
  have hU₁ : IsUnimodular U₁ := (isUnimodular_iff U₁).mpr <| by
    simp only [U₁, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, one_mul, mul_zero, sub_zero, sb]
    split_ifs <;> simp
  set b' : ℤ := |b|
  have hb'_eq : b * sb = b' := by
    dsimp only [sb, b']; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
  have hmul1 : !![w42, 0; w52, 0; a, b] * U₁ = !![w42, 0; w52, 0; a, b'] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₁, Matrix.mul_apply, Fin.sum_univ_two, hb'_eq]
  have hiso₁ : SACGIso !![w42, 0; w52, 0; a, b] !![w42, 0; w52, 0; a, b'] := by
    rw [← hmul1]; exact sacgIso_mul_unimodular _ hU₁
  have hb'_pos : 0 < b' := by omega
  set q : ℤ := a / b'
  set r : ℤ := a % b'
  have hr0 : 0 ≤ r := Int.emod_nonneg a (ne_of_gt hb'_pos)
  have hrb : r < b' := Int.emod_lt_of_pos a hb'_pos
  have hdiv : b' * q + r = a := Int.mul_ediv_add_emod a b'
  by_cases h2r : 2 * r ≤ b'
  · let U₂ : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; q, 1]
    have hU₂ : IsUnimodular U₂ := (isUnimodular_iff U₂).mpr (Or.inr <| by
      simp [U₂, Matrix.det_fin_two])
    let P : Matrix (Fin 3) (Fin 3) ℤ := signedPermOf (Equiv.refl _) ![-1, -1, 1]
    have hP : IsSignedPermMatrix P := isSignedPermMatrix_signedPermOf _ _ fun i => by
      fin_cases i <;> simp
    have heq : P * !![w42, 0; w52, 0; a, b'] * U₂ = !![w42, 0; w52, 0; -r, b'] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [P, signedPermOf_mul_apply, Equiv.refl_apply]
      fin_cases i <;> fin_cases j <;> simp [U₂]
      linarith
    refine ⟨-r, b', sacgIso_trans hiso₁ ?_, hb, by omega, by omega⟩
    rw [← heq]
    exact sacgIso_signedPerm_mul_unimodular hP hU₂ _
  · let U₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -(q + 1), 1]
    have hU₂ : IsUnimodular U₂ := (isUnimodular_iff U₂).mpr (Or.inl <| by
      simp [U₂, Matrix.det_fin_two])
    have heq : !![w42, 0; w52, 0; a, b'] * U₂ = !![w42, 0; w52, 0; r - b', b'] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U₂, Matrix.mul_apply, Fin.sum_univ_two]
      linarith
    refine ⟨r - b', b', sacgIso_trans hiso₁ ?_, hb, by omega, by omega⟩
    rw [← heq]
    exact sacgIso_mul_unimodular _ hU₂

private lemma top_two_entries_eq_one (M₁ : Matrix (Fin 5) (Fin 2) ℤ)
    (hnl : ¬ SACGLoop M₁) (hgt3 : ¬ SACGChromaticNumber M₁ ≤ 3)
    (hw42 : 0 < M₁ 0 0) (hw52 : 0 < M₁ 1 0) (h01 : M₁ 0 1 = 0) (h11 : M₁ 1 1 = 0) :
    M₁ 0 0 = 1 ∧ M₁ 1 0 = 1 := by
  set w42 := M₁ 0 0; set w52 := M₁ 1 0
  set w12 := M₁ 2 0; set w11 := M₁ 2 1
  set w22 := M₁ 3 0; set w21 := M₁ 3 1
  set w32 := M₁ 4 0; set w31 := M₁ 4 1
  have hhomQ : ∀ (ε₅ ε₆ : ℤ), (ε₅ = 1 ∨ ε₅ = -1) → (ε₆ = 1 ∨ ε₆ = -1) →
      SACGHom M₁ !![w42, 0; w52, 0; w12 + ε₅ * w22 + ε₆ * w32, w11 + ε₅ * w21 + ε₆ * w31] := by
    intro ε₅ ε₆ hε₅ hε₆
    refine sacgHom_of_signedRowMerge M₁ _ ![0, 1, 2, 2, 2] ![1, 1, 1, ε₅, ε₆]
      (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact hε₅ | exact hε₆)
      (fun k j => by fin_cases k <;> fin_cases j <;>
        simp [Fin.sum_univ_five, w42, w52, w12, w11, w22, w21, w32, w31, h01, h11])
  have hb_ne0 : ∀ (ε₅ ε₆ : ℤ), (ε₅ = 1 ∨ ε₅ = -1) → (ε₆ = 1 ∨ ε₆ = -1) →
      w11 + ε₅ * w21 + ε₆ * w31 ≠ 0 := by
    intro ε₅ ε₆ hε₅ hε₆ hbz
    let Q : Matrix (Fin 3) (Fin 2) ℤ :=
      !![w42, 0; w52, 0; w12 + ε₅ * w22 + ε₆ * w32, w11 + ε₅ * w21 + ε₆ * w31]
    have hnlQ : ¬ SACGLoop Q := by
      intro hlQ
      rcases (sacgLoop_iff_exists_coeff Q).mp hlQ with ⟨k, c, hc⟩
      fin_cases k
      · have h0 : c 0 * w42 = 1 := by simpa [Fin.sum_univ_two, Q] using hc 0
        have h1 : c 0 * w52 = 0 := by simpa [Fin.sum_univ_two, Q] using hc 1
        have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hw52)
        rw [hc0, zero_mul] at h0; omega
      · have h0 : c 0 * w42 = 0 := by simpa [Fin.sum_univ_two, Q] using hc 0
        have h1 : c 0 * w52 = 1 := by simpa [Fin.sum_univ_two, Q] using hc 1
        have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hw42)
        rw [hc0, zero_mul] at h1; omega
      · have h0 : c 0 * w42 = 0 := by simpa [Fin.sum_univ_two, Q] using hc 0
        have h2 : c 0 * (w12 + ε₅ * w22 + ε₆ * w32) = 1 := by
          simpa [Fin.sum_univ_two, Q, hbz] using hc 2
        have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hw42)
        rw [hc0, zero_mul] at h2; omega
    have hcol1 : ∀ i : Fin 3, Q i 1 = 0 := fun i => by fin_cases i <;> simp [Q, hbz]
    exact hgt3 (le_trans (sacgChromaticNumber_le_of_hom (hhomQ ε₅ ε₆ hε₅ hε₆))
      (col1_zero_le_three (by decide) Q hnlQ hcol1))
  have hex_ge2 : ∃ (ε₅ ε₆ : ℤ), (ε₅ = 1 ∨ ε₅ = -1) ∧ (ε₆ = 1 ∨ ε₆ = -1) ∧
      2 ≤ |w11 + ε₅ * w21 + ε₆ * w31| := by
    by_contra hall
    push Not at hall
    have h1 := hall 1 1 (Or.inl rfl) (Or.inl rfl)
    have h2 := hall 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have h3 := hall (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have h4 := hall (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    have hne1 := hb_ne0 1 1 (Or.inl rfl) (Or.inl rfl)
    have hne2 := hb_ne0 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have hne3 := hb_ne0 (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have hne4 := hb_ne0 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    have hpm : ∀ x : ℤ, x ≠ 0 → |x| < 2 → x = 1 ∨ x = -1 := fun x hx hlt => by
      rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hcases : (|w11| = 1 ∧ w21 = 0 ∧ w31 = 0) ∨ (w11 = 0 ∧ |w21| = 1 ∧ w31 = 0) ∨
        (w11 = 0 ∧ w21 = 0 ∧ |w31| = 1) := by
      rcases hpm _ hne1 h1 with s1 | s1 <;> rcases hpm _ hne2 h2 with s2 | s2 <;>
        rcases hpm _ hne3 h3 with s3 | s3 <;> rcases hpm _ hne4 h4 with s4 | s4 <;>
        first
        | exact Or.inl ⟨by rcases abs_cases w11 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, by omega, by omega⟩
        | exact Or.inr (Or.inl ⟨by omega,
            by rcases abs_cases w21 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, by omega⟩)
        | exact Or.inr (Or.inr ⟨by omega, by omega,
            by rcases abs_cases w31 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩)
    apply hnl
    rw [sacgLoop_iff_exists_coeff]
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp ha with h | h
      · exact ⟨2, ![0, 1], fun k => by fin_cases k <;> simp [Fin.sum_univ_two, h01, h11, w11, w21,
          w31, h, hb, hc]⟩
      · exact ⟨2, ![0, -1], fun k => by fin_cases k <;> simp [Fin.sum_univ_two, h01, h11, w11, w21,
          w31, h, hb, hc]⟩
    · rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hb with h | h
      · exact ⟨3, ![0, 1], fun k => by fin_cases k <;> simp [Fin.sum_univ_two, h01, h11, w11, w21,
          w31, ha, h, hc]⟩
      · exact ⟨3, ![0, -1], fun k => by fin_cases k <;> simp [Fin.sum_univ_two, h01, h11, w11, w21,
          w31, ha, h, hc]⟩
    · rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hc with h | h
      · exact ⟨4, ![0, 1], fun k => by fin_cases k <;> simp [Fin.sum_univ_two, h01, h11, w11, w21,
          w31, ha, hb, h]⟩
      · exact ⟨4, ![0, -1], fun k => by fin_cases k <;> simp [Fin.sum_univ_two, h01, h11, w11, w21,
          w31, ha, hb, h]⟩
  rcases hex_ge2 with ⟨ε₅, ε₆, hε₅, hε₆, hge2⟩
  rcases lShaped_reduce_iso hge2 with ⟨w, b', hisoQ, hb'2, hlo, hhi⟩
  let Q' : Matrix (Fin 3) (Fin 2) ℤ := !![w42, 0; w52, 0; w, b']
  have hgt3Q' : ¬ SACGChromaticNumber Q' ≤ 3 := fun hle =>
    hgt3 (le_trans (sacgChromaticNumber_le_of_hom (hhomQ ε₅ ε₆ hε₅ hε₆))
      (by rwa [sacgChromaticNumber_eq_of_iso hisoQ]))
  have hcls := lShaped_chromaticNumber (M := Q') rfl rfl hw42 hw52
    (show 0 < Q' 2 1 by simpa [Q'] using (by omega : 0 < b')) hlo hhi
  have hnbQ' : ¬ (Even (Q' 0 0 + Q' 1 0 + Q' 2 0) ∧ Even (Q' 2 1)) := fun hev =>
    hgt3Q' (by rw [hcls.2.1.mpr hev]; norm_num)
  have h4 : Q' 0 0 = 1 ∧ Q' 1 0 = 1 ∧ Q' 2 0 = -1 ∧ ¬ (3 : ℤ) ∣ Q' 2 1 := by
    by_contra hn4
    exact hgt3Q' (by rw [hcls.2.2.2 (show Q' 2 1 ≠ 1 by simpa [Q'] using (by omega : b' ≠ 1))
      hnbQ' hn4])
  exact ⟨h4.1, h4.2.1⟩

/-! ### Step 4: Case Analysis on Mod-3 Divisibility of Column 1 -/

private lemma five_by_two_case_q3_or_q1 (M₁ : Matrix (Fin 5) (Fin 2) ℤ)
    (hgt3 : ¬ SACGChromaticNumber M₁ ≤ 3)
    (h00 : M₁ 0 0 = 1) (h01 : M₁ 0 1 = 0) (h10 : M₁ 1 0 = 1) (h11 : M₁ 1 1 = 0)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h3a : (3 : ℤ) ∣ M₁ 2 1 + ε * M₁ 3 1) (h3b : (3 : ℤ) ∣ M₁ 4 1) : False := by
  let Z : Matrix (Fin 3) (Fin 2) ℤ :=
    !![2, 0; M₁ 2 0 + ε * M₁ 3 0, M₁ 2 1 + ε * M₁ 3 1; M₁ 4 0, M₁ 4 1]
  have hhom : SACGHom M₁ Z :=
    sacgHom_of_signedRowMerge M₁ Z ![0, 0, 1, 1, 2] ![1, 1, 1, ε, 1]
      (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact hε)
      (fun k j => by fin_cases k <;> fin_cases j <;>
        simp [Fin.sum_univ_five, Z, h00, h01, h10, h11])
  have hnlZ : ¬ SACGLoop Z := by
    intro hlZ
    rcases (sacgLoop_iff_exists_coeff Z).mp hlZ with ⟨k, c, hc⟩
    fin_cases k
    · have h0 : c 0 * 2 = 1 := by simpa [Fin.sum_univ_two, Z] using hc 0
      omega
    · have h0 : c 0 * 2 = 0 := by simpa [Fin.sum_univ_two, Z] using hc 0
      have h1 : c 0 * (M₁ 2 0 + ε * M₁ 3 0) + c 1 * (M₁ 2 1 + ε * M₁ 3 1) = 1 := by
        simpa [Fin.sum_univ_two, Z] using hc 1
      have hc0 : c 0 = 0 := by omega
      rw [hc0, zero_mul, zero_add] at h1
      have h3 : (3 : ℤ) ∣ 1 := by rw [← h1]; exact dvd_mul_of_dvd_right h3a (c 1)
      omega
    · have h0 : c 0 * 2 = 0 := by simpa [Fin.sum_univ_two, Z] using hc 0
      have h2 : c 0 * M₁ 4 0 + c 1 * M₁ 4 1 = 1 := by
        simpa [Fin.sum_univ_two, Z] using hc 2
      have hc0 : c 0 = 0 := by omega
      rw [hc0, zero_mul, zero_add] at h2
      have h3 : (3 : ℤ) ∣ 1 := by rw [← h2]; exact dvd_mul_of_dvd_right h3b (c 1)
      omega
  exact hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhom)
    (two_zero_top_row_3x2_le_three Z rfl rfl (dvd_sub h3a h3b) hnlZ))

private lemma five_by_two_case_q0 (M₁ : Matrix (Fin 5) (Fin 2) ℤ)
    (hgt3 : ¬ SACGChromaticNumber M₁ ≤ 3)
    (h00 : M₁ 0 0 = 1) (h01 : M₁ 0 1 = 0) (h10 : M₁ 1 0 = 1) (h11 : M₁ 1 1 = 0)
    (hnd1 : ¬ (3 : ℤ) ∣ M₁ 2 1) (hnd2 : ¬ (3 : ℤ) ∣ M₁ 3 1) (hnd3 : ¬ (3 : ℤ) ∣ M₁ 4 1) :
    False := by
  rcases exists_pm_dvd_three_sub hnd1 with ⟨ε₁, hε₁, h3_1⟩
  rcases exists_pm_dvd_three_sub hnd2 with ⟨ε₂, hε₂, h3_2⟩
  rcases exists_pm_dvd_three_sub hnd3 with ⟨ε₃, hε₃, h3_3⟩
  set c₁ : ℤ := -ε₁ * M₁ 2 1 + -ε₂ * M₁ 3 1
  set c₂ : ℤ := ε₃ * M₁ 4 1
  let Z : Matrix (Fin 3) (Fin 2) ℤ :=
    !![2, 0; -ε₁ * M₁ 2 0 + -ε₂ * M₁ 3 0, c₁; ε₃ * M₁ 4 0, c₂]
  have hhom : SACGHom M₁ Z :=
    sacgHom_of_signedRowMerge M₁ Z ![0, 0, 1, 1, 2] ![1, 1, -ε₁, -ε₂, ε₃]
      (fun i => by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inl rfl
        · rcases hε₁ with rfl | rfl <;> simp
        · rcases hε₂ with rfl | rfl <;> simp
        · exact hε₃)
      (fun k j => by fin_cases k <;> fin_cases j <;>
        simp [Fin.sum_univ_five, Z, c₁, c₂, h00, h01, h10, h11])
  have hc1_mod : (3 : ℤ) ∣ c₁ - 1 := by
    have hsum : (3 : ℤ) ∣ (ε₁ * M₁ 2 1 - 1) + (ε₂ * M₁ 3 1 - 1) := dvd_add h3_1 h3_2
    rcases hsum with ⟨t, ht⟩
    exact ⟨-t - 1, by dsimp [c₁]; linarith⟩
  have hc2_mod : (3 : ℤ) ∣ c₂ - 1 := h3_3
  have hdiv3 : (3 : ℤ) ∣ c₁ - c₂ := by
    have heq : c₁ - c₂ = (c₁ - 1) - (c₂ - 1) := by ring
    rw [heq]; exact dvd_sub hc1_mod hc2_mod
  have hc1_ne0 : c₁ ≠ 0 := fun h => by rw [h] at hc1_mod; omega
  have hc2_ne0 : c₂ ≠ 0 := fun h => by rw [h] at hc2_mod; omega
  have hnlZ : ¬ SACGLoop Z := by
    intro hlZ
    rcases (sacgLoop_iff_exists_coeff Z).mp hlZ with ⟨k, c, hc⟩
    fin_cases k
    · have h0 : c 0 * 2 = 1 := by simpa [Fin.sum_univ_two, Z] using hc 0
      omega
    · have h0 : c 0 * 2 = 0 := by simpa [Fin.sum_univ_two, Z] using hc 0
      have hc0 : c 0 = 0 := by omega
      have h1 : c 1 * c₁ = 1 := by simpa [Fin.sum_univ_two, Z, hc0] using hc 1
      have h2 : c 1 * c₂ = 0 := by simpa [Fin.sum_univ_two, Z, hc0] using hc 2
      have hc1 : c 1 = 0 := (mul_eq_zero.mp h2).resolve_right hc2_ne0
      rw [hc1, zero_mul] at h1; omega
    · have h0 : c 0 * 2 = 0 := by simpa [Fin.sum_univ_two, Z] using hc 0
      have hc0 : c 0 = 0 := by omega
      have h1 : c 1 * c₁ = 0 := by simpa [Fin.sum_univ_two, Z, hc0] using hc 1
      have h2 : c 1 * c₂ = 1 := by simpa [Fin.sum_univ_two, Z, hc0] using hc 2
      have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hc1_ne0
      rw [hc1, zero_mul] at h2; omega
  exact hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhom)
    (two_zero_top_row_3x2_le_three Z rfl rfl hdiv3 hnlZ))

private lemma five_by_two_case_q2 (M₁ : Matrix (Fin 5) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M₁) (hnl : ¬ SACGLoop M₁) (hgt3 : ¬ SACGChromaticNumber M₁ ≤ 3)
    (h00 : M₁ 0 0 = 1) (h01 : M₁ 0 1 = 0) (h10 : M₁ 1 0 = 1) (h11 : M₁ 1 1 = 0)
    (h3_1 : (3 : ℤ) ∣ M₁ 2 1) (h3_2 : (3 : ℤ) ∣ M₁ 3 1) (hnd3 : ¬ (3 : ℤ) ∣ M₁ 4 1) :
    False := by
  set w12 := M₁ 2 0; set w11 := M₁ 2 1
  set w22 := M₁ 3 0; set w21 := M₁ 3 1
  set w32 := M₁ 4 0; set w31 := M₁ 4 1
  have hw31_ne0 : w31 ≠ 0 := fun h => hnd3 (by rw [h]; exact dvd_zero 3)
  let M_W : Matrix (Fin 4) (Fin 2) ℤ := !![2, 0; w12, w11; w22, w21; w32, w31]
  have hhomW : SACGHom M₁ M_W :=
    sacgHom_of_signedRowMerge M₁ M_W ![0, 0, 1, 2, 3] (fun _ => 1) (fun _ => Or.inl rfl)
      (fun k j => by fin_cases k <;> fin_cases j <;>
        simp [Fin.sum_univ_five, M_W, h00, h01, h10, h11, w12, w11, w22, w21, w32, w31])
  have hnzW : ¬ HasZeroRow M_W := by
    intro h
    rcases (hasZeroRow_iff M_W).mp h with ⟨i, hi⟩
    fin_cases i
    · have h0 := hi 0; simp [M_W] at h0
    · exact hnz ((hasZeroRow_iff M₁).mpr ⟨2, Fin.forall_fin_two.mpr
        ⟨by simpa [M_W] using hi 0, by simpa [M_W] using hi 1⟩⟩)
    · exact hnz ((hasZeroRow_iff M₁).mpr ⟨3, Fin.forall_fin_two.mpr
        ⟨by simpa [M_W] using hi 0, by simpa [M_W] using hi 1⟩⟩)
    · exact hnz ((hasZeroRow_iff M₁).mpr ⟨4, Fin.forall_fin_two.mpr
        ⟨by simpa [M_W] using hi 0, by simpa [M_W] using hi 1⟩⟩)
  have hnot_col1_loop : ¬ (w11 = 0 ∧ w21 = 0 ∧ (w31 = 1 ∨ w31 = -1)) := by
    rintro ⟨hw11, hw21, hw31 | hw31⟩
    · exact hnl ((sacgLoop_iff_exists_coeff M₁).mpr ⟨4, ![0, 1], fun k => by
        fin_cases k <;> simp [Fin.sum_univ_two, h01, h11, w11, w21, w31, hw11, hw21, hw31]⟩)
    · exact hnl ((sacgLoop_iff_exists_coeff M₁).mpr ⟨4, ![0, -1], fun k => by
        fin_cases k <;> simp [Fin.sum_univ_two, h01, h11, w11, w21, w31, hw11, hw21, hw31]⟩)
  by_cases h3W : RowDivBy M_W 3
  · have hlW : SACGLoop M_W := not_not.mp fun hnlW =>
      hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhomW)
        (four_by_two_three_div_row M_W hnzW hnlW h3W))
    rcases (sacgLoop_iff_exists_coeff M_W).mp hlW with ⟨k, c, hc⟩
    fin_cases k
    · have h0 : c 0 * 2 = 1 := by simpa [Fin.sum_univ_two, M_W] using hc 0
      omega
    · have h0 : c 0 * 2 = 0 := by simpa [Fin.sum_univ_two, M_W] using hc 0
      have hc0 : c 0 = 0 := by omega
      have h1 : c 1 * w11 = 1 := by simpa [Fin.sum_univ_two, M_W, hc0] using hc 1
      have h3 : (3 : ℤ) ∣ 1 := by rw [← h1]; exact dvd_mul_of_dvd_right h3_1 (c 1)
      omega
    · have h0 : c 0 * 2 = 0 := by simpa [Fin.sum_univ_two, M_W] using hc 0
      have hc0 : c 0 = 0 := by omega
      have h2 : c 1 * w21 = 1 := by simpa [Fin.sum_univ_two, M_W, hc0] using hc 2
      have h3 : (3 : ℤ) ∣ 1 := by rw [← h2]; exact dvd_mul_of_dvd_right h3_2 (c 1)
      omega
    · have h0 : c 0 * 2 = 0 := by simpa [Fin.sum_univ_two, M_W] using hc 0
      have hc0 : c 0 = 0 := by omega
      have h1 : c 1 * w11 = 0 := by simpa [Fin.sum_univ_two, M_W, hc0] using hc 1
      have h2 : c 1 * w21 = 0 := by simpa [Fin.sum_univ_two, M_W, hc0] using hc 2
      have h3 : c 1 * w31 = 1 := by simpa [Fin.sum_univ_two, M_W, hc0] using hc 3
      have hc1_ne : c 1 ≠ 0 := fun hz => by rw [hz, zero_mul] at h3; omega
      have hw31_pm : w31 = 1 ∨ w31 = -1 :=
        (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h3).imp And.right And.right
      exact hnot_col1_loop ⟨(mul_eq_zero.mp h1).resolve_left hc1_ne,
        (mul_eq_zero.mp h2).resolve_left hc1_ne, hw31_pm⟩
  · have hnd_w12 : ¬ (3 : ℤ) ∣ w12 := fun h => h3W ((rowDivBy_iff M_W 3).mpr ⟨1, fun j => by
      fin_cases j <;> [exact h; exact h3_1]⟩)
    have hnd_w22 : ¬ (3 : ℤ) ∣ w22 := fun h => h3W ((rowDivBy_iff M_W 3).mpr ⟨2, fun j => by
      fin_cases j <;> [exact h; exact h3_2]⟩)
    have hw12_ne0 : w12 ≠ 0 := fun h => hnd_w12 (by rw [h]; exact dvd_zero 3)
    rcases exists_pm_dvd_three_add hnd_w12 hnd_w22 with ⟨ε₂, hε₂, h3_sum0⟩
    have h3_sum1 : (3 : ℤ) ∣ w11 + ε₂ * w21 := dvd_add h3_1 (dvd_mul_of_dvd_right h3_2 ε₂)
    by_cases hzero_merge : w12 + ε₂ * w22 = 0 ∧ w11 + ε₂ * w21 = 0
    · by_cases hw21_0 : w21 = 0
      · have hw11_0 : w11 = 0 := by
          rw [hw21_0, mul_zero, add_zero] at hzero_merge; exact hzero_merge.2
        have hw31_n1 : w31 ≠ 1 ∧ w31 ≠ -1 := ⟨fun h => hnot_col1_loop ⟨hw11_0, hw21_0, Or.inl h⟩,
          fun h => hnot_col1_loop ⟨hw11_0, hw21_0, Or.inr h⟩⟩
        rcases exists_pm_dvd_three_add_one hnd_w22 with ⟨δ, hδ, h3_w22⟩
        by_cases hwd0 : w22 + δ = 0
        · let B : Matrix (Fin 3) (Fin 2) ℤ := !![3, 0; w12, 0; w32, w31]
          have hhomB : SACGHom M₁ B :=
            sacgHom_of_signedRowMerge M₁ B ![0, 0, 1, 0, 2] ![1, 1, 1, -δ, 1]
              (fun i => by
                fin_cases i <;> first | exact Or.inl rfl | (rcases hδ with rfl | rfl <;> simp))
              (fun k j => by
                have h3eq : (3 : ℤ) = 1 + 1 + -(δ * w22) := by rcases hδ with rfl | rfl <;> omega
                fin_cases k <;> fin_cases j <;>
                  simp [Fin.sum_univ_five, B, h00, h01, h10, h11, w12, w11, w22, w21, w32, w31,
                    hw11_0, hw21_0, h3eq])
          have hnzB : ¬ HasZeroRow B := by
            intro h; rcases (hasZeroRow_iff B).mp h with ⟨i, hi⟩
            fin_cases i
            · have h0 := hi 0; simp [B] at h0
            · exact hw12_ne0 (by simpa [B] using hi 0)
            · exact hw31_ne0 (by simpa [B] using hi 1)
          have hnlB : ¬ SACGLoop B := by
            intro hlB; rcases (sacgLoop_iff_exists_coeff B).mp hlB with ⟨k, c, hc⟩
            fin_cases k
            · have h0 : c 0 * 3 = 1 := by simpa [Fin.sum_univ_two, B] using hc 0
              omega
            · have h0 : c 0 * 3 = 0 := by simpa [Fin.sum_univ_two, B] using hc 0
              have hc0 : c 0 = 0 := by omega
              have h1 : c 0 * w12 = 1 := by simpa [Fin.sum_univ_two, B] using hc 1
              rw [hc0, zero_mul] at h1; omega
            · have h0 : c 0 * 3 = 0 := by simpa [Fin.sum_univ_two, B] using hc 0
              have hc0 : c 0 = 0 := by omega
              have h2 : c 1 * w31 = 1 := by simpa [Fin.sum_univ_two, B, hc0] using hc 2
              rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h2 with ⟨_, h⟩ | ⟨_, h⟩
              · exact hw31_n1.1 h
              · exact hw31_n1.2 h
          exact hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhomB)
            (three_by_two_three_div_row B hnzB hnlB
              ((rowDivBy_iff B 3).mpr ⟨0, fun j => by fin_cases j <;> simp [B]⟩)))
        · let A : Matrix (Fin 4) (Fin 2) ℤ := !![w22 + δ, 0; 1, 0; w12, 0; w32, w31]
          have hhomA : SACGHom M₁ A :=
            sacgHom_of_signedRowMerge M₁ A ![0, 1, 2, 0, 3] ![δ, 1, 1, 1, 1]
              (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact hδ)
              (fun k j => by
                fin_cases k <;> fin_cases j <;>
                  simp [Fin.sum_univ_five, A, h00, h01, h10, h11, w12, w11, w22, w21, w32, w31,
                    hw11_0, hw21_0]; ring)
          have hnzA : ¬ HasZeroRow A := by
            intro h; rcases (hasZeroRow_iff A).mp h with ⟨i, hi⟩
            fin_cases i
            · exact hwd0 (by simpa [A] using hi 0)
            · have h0 := hi 0; simp [A] at h0
            · exact hw12_ne0 (by simpa [A] using hi 0)
            · exact hw31_ne0 (by simpa [A] using hi 1)
          have hnlA : ¬ SACGLoop A := by
            intro hlA; rcases (sacgLoop_iff_exists_coeff A).mp hlA with ⟨k, c, hc⟩
            fin_cases k
            · have h0 : c 0 * (w22 + δ) = 1 := by simpa [Fin.sum_univ_two, A] using hc 0
              have h3 : (3 : ℤ) ∣ 1 := by rw [← h0]; exact dvd_mul_of_dvd_right h3_w22 (c 0)
              omega
            · have h1 : c 0 = 1 := by simpa [Fin.sum_univ_two, A] using hc 1
              have h2 : c 0 * w12 = 0 := by simpa [Fin.sum_univ_two, A] using hc 2
              rw [h1, one_mul] at h2; exact hw12_ne0 h2
            · have h1 : c 0 = 0 := by simpa [Fin.sum_univ_two, A] using hc 1
              have h2 : c 0 * w12 = 1 := by simpa [Fin.sum_univ_two, A] using hc 2
              rw [h1, zero_mul] at h2; omega
            · have h1 : c 0 = 0 := by simpa [Fin.sum_univ_two, A] using hc 1
              have h3 : c 1 * w31 = 1 := by simpa [Fin.sum_univ_two, A, h1] using hc 3
              rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h3 with ⟨_, h⟩ | ⟨_, h⟩
              · exact hw31_n1.1 h
              · exact hw31_n1.2 h
          exact hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhomA)
            (four_by_two_three_div_row A hnzA hnlA
              ((rowDivBy_iff A 3).mpr ⟨0, fun j => by fin_cases j <;> simp [A, h3_w22]⟩)))
      · rcases exists_pm_dvd_three_add_one hnd_w22 with ⟨ε₅, hε₅, h3_w22⟩
        let M' : Matrix (Fin 4) (Fin 2) ℤ := !![w22 + ε₅, w21; 1, 0; w12, w11; w32, w31]
        have hhomM' : SACGHom M₁ M' :=
          sacgHom_of_signedRowMerge M₁ M' ![0, 1, 2, 0, 3] ![ε₅, 1, 1, 1, 1]
            (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact hε₅)
            (fun k j => by
              fin_cases k <;> fin_cases j <;>
                simp [Fin.sum_univ_five, M', h00, h01, h10, h11, w12, w11, w22, w21, w32, w31]
              ring)
        have hnzM' : ¬ HasZeroRow M' := by
          intro h; rcases (hasZeroRow_iff M').mp h with ⟨i, hi⟩
          fin_cases i
          · exact hw21_0 (by simpa [M'] using hi 1)
          · have h0 := hi 0; simp [M'] at h0
          · exact hw12_ne0 (by simpa [M'] using hi 0)
          · exact hw31_ne0 (by simpa [M'] using hi 1)
        have hnlM' : ¬ SACGLoop M' := by
          intro hlM'; rcases (sacgLoop_iff_exists_coeff M').mp hlM' with ⟨k, c, hc⟩
          fin_cases k
          · exact not_one_of_dvd_three_comb h3_w22 h3_2 (by simpa [Fin.sum_univ_two, M'] using hc 0)
          · have h1 : c 0 = 1 := by simpa [Fin.sum_univ_two, M'] using hc 1
            have h0 : w22 + ε₅ + c 1 * w21 = 0 := by simpa [Fin.sum_univ_two, M', h1] using hc 0
            have h2 : w12 + c 1 * w11 = 0 := by simpa [Fin.sum_univ_two, M', h1] using hc 2
            have hcomb : ε₂ * (w22 + c 1 * w21) = 0 := by
              linear_combination hzero_merge.1 + c 1 * hzero_merge.2 - h2
            have hε₂_ne : ε₂ ≠ 0 := by rcases hε₂ with rfl | rfl <;> decide
            have hw0 : w22 + c 1 * w21 = 0 := (mul_eq_zero.mp hcomb).resolve_left hε₂_ne
            rcases hε₅ with rfl | rfl <;> omega
          · have h1 : c 0 = 0 := by simpa [Fin.sum_univ_two, M'] using hc 1
            have h2 : c 1 * w11 = 1 := by simpa [Fin.sum_univ_two, M', h1] using hc 2
            have h3 : (3 : ℤ) ∣ 1 := by rw [← h2]; exact dvd_mul_of_dvd_right h3_1 (c 1)
            omega
          · have h1 : c 0 = 0 := by simpa [Fin.sum_univ_two, M'] using hc 1
            have h0 : c 1 * w21 = 0 := by simpa [Fin.sum_univ_two, M', h1] using hc 0
            have h3 : c 1 * w31 = 1 := by simpa [Fin.sum_univ_two, M', h1] using hc 3
            have hc1 : c 1 = 0 := (mul_eq_zero.mp h0).resolve_right hw21_0
            rw [hc1, zero_mul] at h3; omega
        exact hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhomM')
          (four_by_two_three_div_row M' hnzM' hnlM'
            ((rowDivBy_iff M' 3).mpr ⟨0, fun j => by fin_cases j <;> simp [M', h3_w22, h3_2]⟩)))
    · let Z : Matrix (Fin 3) (Fin 2) ℤ :=
        !![2, 0; w12 + ε₂ * w22, w11 + ε₂ * w21; w32, w31]
      have hhomZ : SACGHom M₁ Z :=
        sacgHom_of_signedRowMerge M₁ Z ![0, 0, 1, 1, 2] ![1, 1, 1, ε₂, 1]
          (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact hε₂)
          (fun k j => by fin_cases k <;> fin_cases j <;>
            simp [Fin.sum_univ_five, Z, h00, h01, h10, h11, w12, w11, w22, w21, w32, w31])
      have hnzZ : ¬ HasZeroRow Z := by
        intro h; rcases (hasZeroRow_iff Z).mp h with ⟨i, hi⟩
        fin_cases i
        · have h0 := hi 0; simp [Z] at h0
        · exact hzero_merge ⟨by simpa [Z] using hi 0, by simpa [Z] using hi 1⟩
        · exact hw31_ne0 (by simpa [Z] using hi 1)
      have hlZ : SACGLoop Z := not_not.mp fun hnlZ =>
        hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhomZ)
          (three_by_two_three_div_row Z hnzZ hnlZ
            ((rowDivBy_iff Z 3).mpr ⟨1, fun j => by fin_cases j <;> simp [Z, h3_sum0, h3_sum1]⟩)))
      have hloop_info : w11 + ε₂ * w21 = 0 ∧ (w31 = 1 ∨ w31 = -1) := by
        rcases (sacgLoop_iff_exists_coeff Z).mp hlZ with ⟨k, c, hc⟩
        fin_cases k
        · have h0 : c 0 * 2 = 1 := by simpa [Fin.sum_univ_two, Z] using hc 0
          omega
        · exact (not_one_of_dvd_three_comb h3_sum0 h3_sum1
            (by simpa [Fin.sum_univ_two, Z] using hc 1)).elim
        · have h0 : c 0 * 2 = 0 := by simpa [Fin.sum_univ_two, Z] using hc 0
          have hc0 : c 0 = 0 := by omega
          have h1 : c 1 * (w11 + ε₂ * w21) = 0 := by simpa [Fin.sum_univ_two, Z, hc0] using hc 1
          have h2 : c 1 * w31 = 1 := by simpa [Fin.sum_univ_two, Z, hc0] using hc 2
          have hc1_ne : c 1 ≠ 0 := fun hz => by rw [hz, zero_mul] at h2; omega
          exact ⟨(mul_eq_zero.mp h1).resolve_left hc1_ne,
            (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h2).imp And.right And.right⟩
      set ε₃ : ℤ := -ε₂
      set ε₄ : ℤ := w31
      have hε₃ : ε₃ = 1 ∨ ε₃ = -1 := by rcases hε₂ with rfl | rfl <;> simp [ε₃]
      have hε₄ : ε₄ = 1 ∨ ε₄ = -1 := hloop_info.2
      have hw11_eq : w11 = ε₃ * w21 := by dsimp [ε₃]; linarith [hloop_info.1]
      have hw21_ne0 : w21 ≠ 0 := fun h0 =>
        hnot_col1_loop ⟨by rw [hw11_eq, h0, mul_zero], h0, hε₄⟩
      have hε₄sq : ε₄ * ε₄ = 1 := by rcases hε₄ with h | h <;> rw [h] <;> decide
      let U : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -ε₄ * w32, ε₄]
      have hU : IsUnimodular U := (isUnimodular_iff U).mpr <| by
        simpa [U, Matrix.det_fin_two] using hε₄
      let M₂ : Matrix (Fin 5) (Fin 2) ℤ := M₁ * U
      have hgt3₂ : ¬ SACGChromaticNumber M₂ ≤ 3 := by
        rwa [← sacgChromaticNumber_eq_of_iso (sacgIso_mul_unimodular M₁ hU)]
      rcases exists_pm_dvd_three_add_one hnd_w12 with ⟨ε₅, hε₅, h3_w12⟩
      let M₃ : Matrix (Fin 4) (Fin 2) ℤ :=
        !![ε₅ + w12 - ε₃ * ε₄ * w21 * w32, ε₄ * ε₃ * w21;
           1, 0;
           w22 - ε₄ * w21 * w32, ε₄ * w21;
           0, 1]
      have hhom3 : SACGHom M₂ M₃ :=
        sacgHom_of_signedRowMerge M₂ M₃ ![0, 1, 0, 2, 3] ![ε₅, 1, 1, 1, 1]
          (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact hε₅)
          (fun k j => by
            fin_cases k <;> fin_cases j
            · trans ε₅ + (w12 + -(ε₃ * w21 * (ε₄ * w32)))
              · change ε₅ + w12 - ε₃ * ε₄ * w21 * w32 = _; ring
              · simp [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.mul_apply, M₂, U,
                  h00, h01, w12, w11, hw11_eq, ε₄]
            · trans ε₃ * w21 * ε₄
              · change ε₄ * ε₃ * w21 = _; ring
              · simp [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.mul_apply, M₂, U,
                  h01, w11, hw11_eq, ε₄]
            · simp [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.mul_apply, M₂, M₃, U, h10, h11]
            · simp [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.mul_apply, M₂, M₃, U, h11]
            · trans w22 + -(w21 * (ε₄ * w32))
              · change w22 - ε₄ * w21 * w32 = _; ring
              · simp [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.mul_apply, M₂, U,
                  w22, w21, ε₄]
            · trans w21 * ε₄
              · change ε₄ * w21 = _; ring
              · simp [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.mul_apply, M₂, U, w21, ε₄]
            · trans w32 + -(ε₄ * (ε₄ * w32))
              · change (0 : ℤ) = _; linear_combination w32 * hε₄sq
              · simp [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.mul_apply, M₂, U,
                  w32, w31, ε₄]
            · trans ε₄ * ε₄
              · change (1 : ℤ) = _; exact hε₄sq.symm
              · simp [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.mul_apply, M₂, U,
                  w31, ε₄])
      have hnz3 : ¬ HasZeroRow M₃ := by
        intro h; rcases (hasZeroRow_iff M₃).mp h with ⟨i, hi⟩
        fin_cases i
        · have h1 : ε₄ * ε₃ * w21 = 0 := by simpa [M₃] using hi 1
          rcases hε₄ with h4 | h4 <;> rcases hε₃ with h3 | h3 <;>
            simp [h4, h3, hw21_ne0] at h1
        · have h0 := hi 0; simp [M₃] at h0
        · have h1 : ε₄ * w21 = 0 := by simpa [M₃] using hi 1
          rcases hε₄ with h4 | h4 <;> simp [h4, hw21_ne0] at h1
        · have h1 := hi 1; simp [M₃] at h1
      have h3_row0_0 : (3 : ℤ) ∣ ε₅ + w12 - ε₃ * ε₄ * w21 * w32 := by
        have h3a : (3 : ℤ) ∣ ε₅ + w12 := by rwa [add_comm]
        have h3b : (3 : ℤ) ∣ ε₃ * ε₄ * w21 * w32 := by
          have heq : ε₃ * ε₄ * w21 * w32 = w21 * (ε₃ * ε₄ * w32) := by ring
          rw [heq]; exact dvd_mul_of_dvd_left h3_2 _
        exact dvd_sub h3a h3b
      have h3_row0_1 : (3 : ℤ) ∣ ε₄ * ε₃ * w21 := dvd_mul_of_dvd_right h3_2 (ε₄ * ε₃)
      have hnl3 : ¬ SACGLoop M₃ := by
        intro hl3; rcases (sacgLoop_iff_exists_coeff M₃).mp hl3 with ⟨k, c, hc⟩
        fin_cases k
        · exact not_one_of_dvd_three_comb h3_row0_0 h3_row0_1
            (by simpa [Fin.sum_univ_two, M₃] using hc 0)
        · have h1 : c 0 = 1 := by simpa [Fin.sum_univ_two, M₃] using hc 1
          have h3 : c 1 = 0 := by simpa [Fin.sum_univ_two, M₃] using hc 3
          have h2 : w22 - ε₄ * w21 * w32 = 0 := by simpa [Fin.sum_univ_two, M₃, h1, h3] using hc 2
          apply hnd_w22
          have heq : w22 = w21 * (ε₄ * w32) := by linarith
          rw [heq]; exact dvd_mul_of_dvd_left h3_2 _
        · have h1 : c 0 = 0 := by simpa [Fin.sum_univ_two, M₃] using hc 1
          have h3 : c 1 = 0 := by simpa [Fin.sum_univ_two, M₃] using hc 3
          have h2 := hc 2
          simp [Fin.sum_univ_two, M₃, h1, h3] at h2
        · have h1 : c 0 = 0 := by simpa [Fin.sum_univ_two, M₃] using hc 1
          have h3 : c 1 = 1 := by simpa [Fin.sum_univ_two, M₃] using hc 3
          have h2 : ε₄ * w21 = 0 := by simpa [Fin.sum_univ_two, M₃, h1, h3] using hc 2
          rcases hε₄ with h4 | h4 <;> simp [h4, hw21_ne0] at h2
      exact hgt3₂ (le_trans (sacgChromaticNumber_le_of_hom hhom3)
        (four_by_two_three_div_row M₃ hnz3 hnl3
          ((rowDivBy_iff M₃ 3).mpr ⟨0, fun j => by
            fin_cases j <;> [exact h3_row0_0; exact h3_row0_1]⟩)))

private lemma perm_bottom_three_preserves (M₁ : Matrix (Fin 5) (Fin 2) ℤ)
    (σ : Equiv.Perm (Fin 5)) (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
    (hnz : ¬ HasZeroRow M₁) (hnl : ¬ SACGLoop M₁) (hgt3 : ¬ SACGChromaticNumber M₁ ≤ 3)
    (h00 : M₁ 0 0 = 1) (h01 : M₁ 0 1 = 0) (h10 : M₁ 1 0 = 1) (h11 : M₁ 1 1 = 0) :
    let M' := M₁.submatrix σ id
    ¬ HasZeroRow M' ∧ ¬ SACGLoop M' ∧ ¬ SACGChromaticNumber M' ≤ 3 ∧
      M' 0 0 = 1 ∧ M' 0 1 = 0 ∧ M' 1 0 = 1 ∧ M' 1 1 = 0 := by
  let M' := M₁.submatrix σ id
  have hiso : SACGIso M₁ M' := sacgIso_permRows M₁ σ
  refine ⟨fun h => let ⟨i, hi⟩ := (hasZeroRow_iff M').mp h; hnz ((hasZeroRow_iff M₁).mpr ⟨σ i, hi⟩),
    (sacgLoop_iff_of_iso hiso).not.mp hnl,
    by rwa [← sacgChromaticNumber_eq_of_iso hiso],
    by simp [hσ0, h00], by simp [hσ0, h01],
    by simp [hσ1, h10], by simp [hσ1, h11]⟩

/-! ### Main Theorems and Concrete Non-Vacuity Witnesses -/

/-- Every non-bipartite, loopless `5 × 2` integer Heuberger matrix with no zero rows has
standardized Abelian Cayley graph chromatic number `3`. -/
theorem five_by_two_sacg_chromaticNumber (M : Matrix (Fin 5) (Fin 2) ℤ)
    (hnb : ¬ SACGBipartite M) (hnl : ¬ SACGLoop M) (hnz : ¬ HasZeroRow M) :
    SACGChromaticNumber M = 3 := by
  apply sacgChromaticNumber_eq_three_of_le_three (by decide) hnb
  by_contra hgt3
  rcases exists_two_zero_col1_iso M hnz hnl hgt3 with
    ⟨M₁, _, hnz₁, hnl₁, hgt3₁, hw42, hw52, h01, h11⟩
  rcases top_two_entries_eq_one M₁ hnl₁ hgt3₁ hw42 hw52 h01 h11 with ⟨h00, h10⟩
  by_cases d1 : (3 : ℤ) ∣ M₁ 2 1 <;> by_cases d2 : (3 : ℤ) ∣ M₁ 3 1 <;>
    by_cases d3 : (3 : ℤ) ∣ M₁ 4 1
  · exact five_by_two_case_q3_or_q1 M₁ hgt3₁ h00 h01 h10 h11 1 (Or.inl rfl)
      (dvd_add d1 (by simpa using d2)) d3
  · exact five_by_two_case_q2 M₁ hnz₁ hnl₁ hgt3₁ h00 h01 h10 h11 d1 d2 d3
  · let σ : Equiv.Perm (Fin 5) := Equiv.swap 3 4
    have hσ2 : σ 2 = 2 := by decide
    have hp := perm_bottom_three_preserves M₁ σ (by decide) (by decide)
      hnz₁ hnl₁ hgt3₁ h00 h01 h10 h11
    exact five_by_two_case_q2 (M₁.submatrix σ id) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 (by simpa [hσ2] using d1) (by simpa [σ] using d3)
      (by simpa [σ] using d2)
  · let σ : Equiv.Perm (Fin 5) := Equiv.swap 2 4
    have hσ3 : σ 3 = 3 := by decide
    have hp := perm_bottom_three_preserves M₁ σ (by decide) (by decide)
      hnz₁ hnl₁ hgt3₁ h00 h01 h10 h11
    rcases exists_pm_dvd_three_add (by simpa [σ] using d3 : ¬ (3 : ℤ) ∣ (M₁.submatrix σ id) 2 1)
        (by simpa [hσ3] using d2 : ¬ (3 : ℤ) ∣ (M₁.submatrix σ id) 3 1) with ⟨ε, hε, h3e⟩
    exact five_by_two_case_q3_or_q1 (M₁.submatrix σ id) hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 ε hε h3e (by simpa [σ] using d1)
  · let σ : Equiv.Perm (Fin 5) := Equiv.swap 2 4
    have hσ3 : σ 3 = 3 := by decide
    have hp := perm_bottom_three_preserves M₁ σ (by decide) (by decide)
      hnz₁ hnl₁ hgt3₁ h00 h01 h10 h11
    exact five_by_two_case_q2 (M₁.submatrix σ id) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 (by simpa [σ] using d3) (by simpa [hσ3] using d2)
      (by simpa [σ] using d1)
  · let σ : Equiv.Perm (Fin 5) := Equiv.swap 3 4
    have hσ2 : σ 2 = 2 := by decide
    have hp := perm_bottom_three_preserves M₁ σ (by decide) (by decide)
      hnz₁ hnl₁ hgt3₁ h00 h01 h10 h11
    rcases exists_pm_dvd_three_add (by simpa [hσ2] using d1 : ¬ (3 : ℤ) ∣ (M₁.submatrix σ id) 2 1)
        (by simpa [σ] using d3 : ¬ (3 : ℤ) ∣ (M₁.submatrix σ id) 3 1) with ⟨ε, hε, h3e⟩
    exact five_by_two_case_q3_or_q1 (M₁.submatrix σ id) hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 ε hε h3e (by simpa [σ] using d2)
  · rcases exists_pm_dvd_three_add d1 d2 with ⟨ε, hε, h3e⟩
    exact five_by_two_case_q3_or_q1 M₁ hgt3₁ h00 h01 h10 h11 ε hε h3e d3
  · exact five_by_two_case_q0 M₁ hgt3₁ h00 h01 h10 h11 d1 d2 d3

/-- Every non-bipartite, loopless `m × 2` integer Heuberger matrix with `m ≥ 5` and no zero rows
has standardized Abelian Cayley graph chromatic number `3`. -/
theorem main_theorem {m : ℕ} (hm : 5 ≤ m) (M : Matrix (Fin m) (Fin 2) ℤ)
    (hnb : ¬ SACGBipartite M) (hnl : ¬ SACGLoop M) (hnz : ¬ HasZeroRow M) :
    SACGChromaticNumber M = 3 :=
  sacgChromaticNumber_eq_three_of_ge_five_of_base
    (fun N hnzN hnbN hnlN => five_by_two_sacg_chromaticNumber N hnbN hnlN hnzN)
    hm M hnz hnb hnl

/-- Direct `SimpleGraph.chromaticNumber` formulation of the main theorem for `m × 2` integer
Heuberger matrices with `m ≥ 5`. -/
theorem main_theorem_simpleGraph {m : ℕ} (hm : 5 ≤ m) (M : Matrix (Fin m) (Fin 2) ℤ)
    (hnb : ¬ (sacgSimpleGraph M).IsBipartite) (hnl : ¬ SACGLoop M) (hnz : ¬ HasZeroRow M) :
    (sacgSimpleGraph M).chromaticNumber = 3 := by
  rw [← sacgChromaticNumber_eq_simpleGraph hnl]
  exact main_theorem hm M (fun hb => hnb ((sacgBipartite_iff_simpleGraph hnl).mp hb)) hnl hnz

/-- The rank-two case of `MainConjecture` holds with threshold `m₀ = 5`. -/
theorem mainConjecture_rank_two :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ M : Matrix (Fin m) (Fin 2) ℤ,
      ¬ HasZeroRow M → ¬ SACGBipartite M → ¬ SACGLoop M → SACGChromaticNumber M = 3 :=
  ⟨5, fun _ hm M hnz hnb hnl => main_theorem hm M hnb hnl hnz⟩

/-- Concrete full-rank `5 × 2` witness jointly satisfying all standing hypotheses of
`five_by_two_sacg_chromaticNumber` with chromatic number `3`. -/
theorem nonvacuity_five_by_two :
    ∃ M : Matrix (Fin 5) (Fin 2) ℤ,
      ¬ SACGBipartite M ∧ ¬ SACGLoop M ∧ ¬ HasZeroRow M ∧ SACGChromaticNumber M = 3 := by
  let M : Matrix (Fin 5) (Fin 2) ℤ := !![1, 0; 1, 0; 1, 0; 0, 2; 0, 3]
  have hnb : ¬ SACGBipartite M := by
    intro hb
    have h0 := (sacgBipartite_iff_even_colSum M).mp hb 0
    have hsum : (∑ i : Fin 5, M i 0) = 3 := by decide
    rw [hsum] at h0
    rcases h0 with ⟨k, hk⟩; omega
  have hnl : ¬ SACGLoop M := by
    intro hl
    rcases (sacgLoop_iff_exists_coeff M).mp hl with ⟨k, c, hc⟩
    fin_cases k
    · have h0 : c 0 = 1 := by simpa [Fin.sum_univ_two, M] using hc 0
      have h1 : c 0 = 0 := by simpa [Fin.sum_univ_two, M] using hc 1
      omega
    · have h0 : c 0 = 0 := by simpa [Fin.sum_univ_two, M] using hc 0
      have h1 : c 0 = 1 := by simpa [Fin.sum_univ_two, M] using hc 1
      omega
    · have h0 : c 0 = 0 := by simpa [Fin.sum_univ_two, M] using hc 0
      have h2 : c 0 = 1 := by simpa [Fin.sum_univ_two, M] using hc 2
      omega
    · have h3 : c 1 * 2 = 1 := by simpa [Fin.sum_univ_two, M] using hc 3
      omega
    · have h3 : c 1 * 2 = 0 := by simpa [Fin.sum_univ_two, M] using hc 3
      have h4 : c 1 * 3 = 1 := by simpa [Fin.sum_univ_two, M] using hc 4
      omega
  have hnz : ¬ HasZeroRow M := by
    intro hz
    rcases (hasZeroRow_iff M).mp hz with ⟨i, hi⟩
    fin_cases i
    · have h := hi 0; simp [M] at h
    · have h := hi 0; simp [M] at h
    · have h := hi 0; simp [M] at h
    · have h := hi 1; simp [M] at h
    · have h := hi 1; simp [M] at h
  exact ⟨M, hnb, hnl, hnz, five_by_two_sacg_chromaticNumber M hnb hnl hnz⟩

/-- Concrete full-rank `6 × 2` witness jointly satisfying all standing hypotheses of `main_theorem`
with chromatic number `3`. -/
theorem nonvacuity_six_by_two :
    ∃ M : Matrix (Fin 6) (Fin 2) ℤ,
      ¬ SACGBipartite M ∧ ¬ SACGLoop M ∧ ¬ HasZeroRow M ∧ SACGChromaticNumber M = 3 := by
  let M : Matrix (Fin 6) (Fin 2) ℤ := !![1, 0; 1, 0; 1, 0; 0, 2; 0, 3; 0, 2]
  have hnb : ¬ SACGBipartite M := by
    intro hb
    have h0 := (sacgBipartite_iff_even_colSum M).mp hb 0
    have hsum : (∑ i : Fin 6, M i 0) = 3 := by decide
    rw [hsum] at h0
    rcases h0 with ⟨k, hk⟩; omega
  have hnl : ¬ SACGLoop M := by
    intro hl
    rcases (sacgLoop_iff_exists_coeff M).mp hl with ⟨k, c, hc⟩
    fin_cases k
    · have h0 : c 0 = 1 := by simpa [Fin.sum_univ_two, M] using hc 0
      have h1 : c 0 = 0 := by simpa [Fin.sum_univ_two, M] using hc 1
      omega
    · have h0 : c 0 = 0 := by simpa [Fin.sum_univ_two, M] using hc 0
      have h1 : c 0 = 1 := by simpa [Fin.sum_univ_two, M] using hc 1
      omega
    · have h0 : c 0 = 0 := by simpa [Fin.sum_univ_two, M] using hc 0
      have h2 : c 0 = 1 := by simpa [Fin.sum_univ_two, M] using hc 2
      omega
    · have h3 : c 1 * 2 = 1 := by simpa [Fin.sum_univ_two, M] using hc 3
      omega
    · have h3 : c 1 * 2 = 0 := by simpa [Fin.sum_univ_two, M] using hc 3
      have h4 : c 1 * 3 = 1 := by simpa [Fin.sum_univ_two, M] using hc 4
      omega
    · have h5 : c 1 * 2 = 1 := by simpa [Fin.sum_univ_two, M] using hc 5
      omega
  have hnz : ¬ HasZeroRow M := by
    intro hz
    rcases (hasZeroRow_iff M).mp hz with ⟨i, hi⟩
    fin_cases i
    · have h := hi 0; simp [M] at h
    · have h := hi 0; simp [M] at h
    · have h := hi 0; simp [M] at h
    · have h := hi 1; simp [M] at h
    · have h := hi 1; simp [M] at h
    · have h := hi 1; simp [M] at h
  exact ⟨M, hnb, hnl, hnz, main_theorem (by decide) M hnb hnl hnz⟩

end

end Papers.arxiv_2511_03028
