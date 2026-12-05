module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Eng, Timothy Harris, Mike Krebs,
   Mason Meeks, Claudia Maria Schmidt, "Four plane unit vectors generate a $3$-colorable graph",
   arXiv:2511.10813, https://arxiv.org/abs/2511.10813. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10813.ModifiedHNFColoring
public import Papers.arxiv_2511_10813.PreModifiedHNF

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exceptional Case (v) of the Main $4 \times 2$ Classification

Formalization of Cases 3(v) (`thm_main_case3_v`) and 2(v) (`thm_main_case2_v`) of Theorem 1.2
for `arXiv:2511.10813` (*Four plane unit vectors generate a $3$-colorable graph*) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `thm_main_case3_v`: any $4 \times 2$ matrix with no zero rows, no $3$-divisible row, and no
  $3$-divisible pair sum or difference that collapses via `collapseMatrix34` to exceptional case
  (v) has a $3$-colorable SACG or lies in `IsTriTriangleFour`.
* `thm_main_case2_v`: the corresponding result when the matrix collapses via `collapseMatrix23`
  to exceptional case (v).

## Source correspondence

* Section 6 (`arXiv:2511.10813`, lines 629–797): `thm_main_case3_v` and the symmetric Case 2(v)
  argument `thm_main_case2_v`.

## Formalization Notes

None (the corrected Theorem 4.6(3)(iii)-(iv) formulas in `IsExceptionalMHNF` eliminate the
sign-artifact solutions noted in `Errata.lean` directly).
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-! ### Elementary Helpers, Signed Permutations, and Homomorphism Lifting -/

private theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

private theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem swap01_3 : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧
    Equiv.swap (0 : Fin 3) 1 1 = 0 ∧ Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide

private theorem swap02_3 : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧
    Equiv.swap (0 : Fin 3) 2 1 = 1 ∧ Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide

private theorem swap12_3 : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧
    Equiv.swap (1 : Fin 3) 2 1 = 2 ∧ Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide

private theorem swap12_4 : Equiv.swap (1 : Fin 4) 2 0 = 0 ∧
    Equiv.swap (1 : Fin 4) 2 1 = 2 ∧ Equiv.swap (1 : Fin 4) 2 2 = 1 ∧
    Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide

private theorem swap23_4 : Equiv.swap (2 : Fin 4) 3 0 = 0 ∧
    Equiv.swap (2 : Fin 4) 3 1 = 1 ∧ Equiv.swap (2 : Fin 4) 3 2 = 3 ∧
    Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide

private theorem dvd3_iff_zmod3 (a : ℤ) : (3 : ℤ) ∣ a ↔ (a : ZMod 3) = 0 := by
  change ((3 : ℕ) : ℤ) ∣ a ↔ (a : ZMod 3) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).symm

private theorem modeq3_iff_zmod3 (a b : ℤ) :
    a ≡ b [ZMOD 3] ↔ (a : ZMod 3) = (b : ZMod 3) := by
  change a ≡ b [ZMOD (3 : ℕ)] ↔ (a : ZMod 3) = (b : ZMod 3)
  exact (ZMod.intCast_eq_intCast_iff a b 3).symm

private theorem int_ne_one_of_zmod3_eq_one {y : ℤ} (hz : (y : ZMod 3) = 1) (hne : y ≠ 1) :
    y ≤ -2 ∨ 4 ≤ y := by
  have hdvd : (3 : ℤ) ∣ y - 1 :=
    (dvd3_iff_zmod3 (y - 1)).mpr (by push_cast; rw [hz]; decide)
  rcases hdvd with ⟨q, hq⟩; omega

private theorem int_bd_of_zmod3_eq_one {y : ℤ} (hz : (y : ZMod 3) = 1)
    (h1 : y ≠ 1) (hm2 : y ≠ -2) : y ≤ -5 ∨ 4 ≤ y := by
  have hdvd : (3 : ℤ) ∣ y - 1 :=
    (dvd3_iff_zmod3 (y - 1)).mpr (by push_cast; rw [hz]; decide)
  rcases hdvd with ⟨q, hq⟩; omega

private theorem abs_ge_two_of_zmod3_eq_one {y : ℤ} (hz : (y : ZMod 3) = 1) (hne : y ≠ 1) :
    2 ≤ |y| := by
  rcases int_ne_one_of_zmod3_eq_one hz hne with h | h
  · rw [abs_of_neg (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

private theorem not_abs_eq_pair {a b : ℤ}
    (h12 : ¬ ((a = 1 ∨ a = -1) ∧ (b = 2 ∨ b = -2))) :
    ¬ (|a| = 1 ∧ |b| = 2) := fun ⟨ha, hb⟩ ↦
  h12 ⟨abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ha,
    abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp hb⟩

private theorem not_abs_eq_pair21 {a b : ℤ}
    (h21 : ¬ ((a = 2 ∨ a = -2) ∧ (b = 1 ∨ b = -1))) :
    ¬ (|a| = 2 ∧ |b| = 1) := fun ⟨ha, hb⟩ ↦
  h21 ⟨abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp ha,
    abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hb⟩

private theorem zmod3_row_ne_zero {M : Matrix (Fin 4) (Fin 2) ℤ}
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1)) (i : Fin 4) :
    ¬ ((M i 0 : ZMod 3) = 0 ∧ (M i 1 : ZMod 3) = 0) := fun ⟨ha, hb⟩ ↦
  hnodiv i ⟨(dvd3_iff_zmod3 _).mpr ha, (dvd3_iff_zmod3 _).mpr hb⟩

private theorem zmod3_pair_ne_zero {M : Matrix (Fin 4) (Fin 2) ℤ}
    (hnopair : ¬ ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)
    (i j : Fin 4) (ε : ℤ) (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1) :
    ¬ ((M i 0 : ZMod 3) + (ε : ZMod 3) * (M j 0 : ZMod 3) = 0 ∧
      (M i 1 : ZMod 3) + (ε : ZMod 3) * (M j 1 : ZMod 3) = 0) := fun ⟨ha, hb⟩ ↦
  hnopair ⟨i, j, ε, hij, hε,
    (dvd3_iff_zmod3 _).mpr (by push_cast; exact ha),
    (dvd3_iff_zmod3 _).mpr (by push_cast; exact hb)⟩

private def signedPermMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦ if j = σ i then ε i else 0

private theorem isSignedPermMatrix_signedPermMatrix {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ε : Fin m → ℤ) (hε : ∀ i : Fin m, ε i = 1 ∨ ε i = -1) :
    IsSignedPermMatrix (signedPermMatrix σ ε) :=
  (isSignedPermMatrix_iff _).mpr ⟨σ, ε, hε, rfl⟩

private theorem signedPermMatrix_mul_apply {m r : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ)
    (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) (j : Fin r) :
    (signedPermMatrix σ ε * M) i j = ε i * M (σ i) j := by
  simp [signedPermMatrix, Matrix.mul_apply]

private theorem lift_color3_or_tri_left {M : Matrix (Fin 4) (Fin 2) ℤ}
    {P : Matrix (Fin 4) (Fin 4) ℤ} (hP : IsSignedPermMatrix P) :
    (sacgGraph (P * M)).Colorable 3 ∨ IsTriTriangleFour (P * M) →
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M :=
  fun h ↦ h.imp (fun hc ↦ (colorable_signedPerm_mul_iff M hP 3).mp hc) fun htri ↦ by
    obtain ⟨P', U', a, b, c, hP', hU', hd, hm⟩ := (isTriTriangleFour_iff _).mp htri
    rw [isTriTriangleFour_iff]
    exact ⟨P' * P, U', a, b, c, hP'.mul hP, hU', hd, by simpa [Matrix.mul_assoc] using hm⟩

private theorem lift_color3_or_tri_right {M : Matrix (Fin 4) (Fin 2) ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U) :
    (sacgGraph (M * U)).Colorable 3 ∨ IsTriTriangleFour (M * U) →
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M :=
  fun h ↦ h.imp (fun hc ↦ (colorable_mul_unimodular_iff M hU 3).mp hc) fun htri ↦ by
    obtain ⟨P', U', a, b, c, hP', hU', hd, hm⟩ := (isTriTriangleFour_iff _).mp htri
    rw [isTriTriangleFour_iff]
    exact ⟨P', U * U', a, b, c, hP', hU.mul hU', hd, by simpa [Matrix.mul_assoc] using hm⟩

private theorem not_colorable_three_signedPerm_mul {m : ℕ} {M : Matrix (Fin m) (Fin 2) ℤ}
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P)
    (hnot : ¬ (sacgGraph M).Colorable 3) : ¬ (sacgGraph (P * M)).Colorable 3 :=
  fun h ↦ hnot ((colorable_signedPerm_mul_iff M hP 3).mp h)

private theorem not_colorable_three_mul_unimodular {m : ℕ} {M : Matrix (Fin m) (Fin 2) ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U)
    (hnot : ¬ (sacgGraph M).Colorable 3) : ¬ (sacgGraph (M * U)).Colorable 3 :=
  fun h ↦ hnot ((colorable_mul_unimodular_iff M hU 3).mp h)

private theorem color3_of_prepared3 (Z : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows Z) (hcols : HasNoZeroCols Z) (hnoloop : ¬ HasLoops Z)
    (h2 : 2 ≤ Z 0 0) (h01 : Z 0 1 = 0) (hmod : Z 1 1 ≡ Z 2 1 [ZMOD 3]) :
    (sacgGraph Z).Colorable 3 := by
  obtain ⟨P, U, hP, hU, _, _, _, hMHNF, h00, _⟩ :=
    exists_modifiedHNF_of_prepared Z hrows hcols (by omega) h01 (Or.inr hmod)
  have hnoloop' : ¬ HasLoops (P * Z * U) := by
    rwa [hasLoops_mul_unimodular (P * Z) hU, hasLoops_signedPerm_mul Z hP]
  have hne : ¬ IsExceptionalMHNF (P * Z * U) := by
    intro hex
    rw [isExceptionalMHNF_iff] at hex
    rcases hex with ⟨k, _, _, _, heq⟩ | ⟨k, _, _, _, heq⟩ | ⟨k, _, heq⟩ |
        ⟨k, _, heq⟩ | ⟨k, _, _, _, heq⟩ | ⟨k, _, _, _, _, heq⟩ <;>
      · have h := congrFun (congrFun heq 0) 0
        rw [h00] at h
        norm_num at h
        omega
  exact (colorable_signedPerm_mul_iff Z hP 3).mp
    ((colorable_mul_unimodular_iff (P * Z) hU 3).mp
      (colorable_three_of_isModifiedHNF_nonexceptional (P * Z * U) hMHNF hnoloop' hne))

private theorem noloop3_of_even_row0 {Z : Matrix (Fin 3) (Fin 2) ℤ} {k₁ k₂ : Fin 3}
    (hk1 : k₁ ≠ 0) (hk2 : k₂ ≠ 0) (hk12 : k₁ ≠ k₂) {a δ : ℤ} (ha : 2 ≤ |a|)
    (hk10 : Z k₁ 0 = a) (hk11 : Z k₁ 1 = δ * a)
    (heven : |Z 0 0 * (-δ) + Z 0 1| = 2) : ¬ HasLoops Z := by
  rw [hasLoops_iff]; rintro ⟨i, u, hu⟩
  have hlin : u 0 + δ * u 1 = 0 := by
    have hr := congrFun hu k₁
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hk10, hk11] at hr
    have hfac : a * (u 0 + δ * u 1) = (Pi.single i (1 : ℤ) : Fin 3 → ℤ) k₁ := by linarith
    have ha_ne : a ≠ 0 := fun h ↦ by rw [h, abs_zero] at ha; omega
    by_cases hki : k₁ = i
    · subst hki; rw [Pi.single_eq_same] at hfac
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        [rw [h1] at ha; rw [h1] at ha] <;> norm_num at ha
    · rw [Pi.single_eq_of_ne hki] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left ha_ne
  have hu0 : u 0 = -δ * u 1 := by linarith
  have hr0 := congrFun hu 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu0] at hr0
  have h2 : (Z 0 0 * (-δ) + Z 0 1) * u 1 = (Pi.single i (1 : ℤ) : Fin 3 → ℤ) 0 := by linarith
  have hcoeff : Z 0 0 * (-δ) + Z 0 1 = 2 ∨ Z 0 0 * (-δ) + Z 0 1 = -2 :=
    abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp heven
  by_cases hi0 : i = 0
  · subst hi0; rw [Pi.single_eq_same] at h2
    rcases hcoeff with hc | hc <;> rw [hc] at h2 <;> omega
  · rw [Pi.single_eq_of_ne (Ne.symm hi0)] at h2
    have hu1 : u 1 = 0 := by rcases hcoeff with hc | hc <;> rw [hc] at h2 <;> omega
    have hu0' : u 0 = 0 := by rw [hu0, hu1, mul_zero]
    have hik1 : i ≠ k₁ := fun h ↦ by
      have hr := congrFun hu k₁
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu0', hu1, mul_zero, add_zero,
        h, Pi.single_eq_same] at hr
      norm_num at hr
    have hik2 : i = k₂ := by
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases k₁ with rfl | rfl | rfl <;>
        rcases fin3_cases k₂ with rfl | rfl | rfl <;>
        first | exact absurd rfl hi0 | exact absurd rfl hk1 | exact absurd rfl hk2 |
          exact absurd rfl hk12 | exact absurd rfl hik1 | rfl
    have hr := congrFun hu k₂
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu0', hu1, mul_zero, add_zero,
      hik2, Pi.single_eq_same] at hr
    norm_num at hr

private theorem loops_top_one_zero {N : Matrix (Fin 3) (Fin 2) ℤ}
    (h00 : N 0 0 = 1) (h01 : N 0 1 = 0) (hb : N 1 1 ≠ 0) (hd : N 2 1 ≠ 0)
    (hloop : HasLoops N) : N 1 0 * N 2 1 - N 1 1 * N 2 0 = 0 := by
  rcases (hasLoops_iff N).mp hloop with ⟨i, u, hu⟩
  have hr0 := congrFun hu 0; have hr1 := congrFun hu 1; have hr2 := congrFun hu 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, one_mul, zero_mul,
    add_zero] at hr0 hr1 hr2
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte] at hr0 hr1 hr2
  · rw [hr0, mul_one] at hr1 hr2
    linear_combination N 2 1 * hr1 - N 1 1 * hr2
  · have hu1 : u 1 = 0 :=
      (mul_eq_zero.mp (by rw [hr0, mul_zero, zero_add] at hr2; exact hr2)).resolve_left hd
    rw [hr0, mul_zero, hu1, mul_zero, add_zero] at hr1; norm_num at hr1
  · have hu1 : u 1 = 0 :=
      (mul_eq_zero.mp (by rw [hr0, mul_zero, zero_add] at hr1; exact hr1)).resolve_left hb
    rw [hr0, mul_zero, hu1, mul_zero, add_zero] at hr2; norm_num at hr2

/-! ### Shared $3 \times 2$ Exceptional-mHNF Reduction and Determinant Lemma -/

private theorem exceptional_mHNF_of_row0_one_zero (N : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows N) (hcols : HasNoZeroCols N)
    (h00 : N 0 0 = 1) (h01 : N 0 1 = 0) (hmod : N 1 1 ≡ N 2 1 [ZMOD 3])
    (hnoloop : ¬ HasLoops N) (hnot3 : ¬ (sacgGraph N).Colorable 3) :
    ∃ (M' : Matrix (Fin 3) (Fin 2) ℤ) (s₁ s₂ : ℤ) (σ : Equiv.Perm (Fin 3)),
      IsModifiedHNF M' ∧ IsExceptionalMHNF M' ∧
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      ((σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 1 = 2 ∧ σ 2 = 1)) ∧
      M' 1 1 = s₁ * N (σ 1) 1 ∧ M' 2 1 = s₂ * N (σ 2) 1 ∧
      |M' 1 0 * M' 2 1 - M' 1 1 * M' 2 0| = |N 1 0 * N 2 1 - N 1 1 * N 2 0| := by
  obtain ⟨P, U, hP, hU, hP0, _, _, hMHNF, hM00⟩ :=
    exists_modifiedHNF_of_row0_one_zero N hrows hcols h00 h01 hmod
  let M' := P * N * U
  change M' 0 0 = 1 at hM00
  have hM01 : M' 0 1 = 0 := hMHNF.topRight_zero
  have hnoloop' : ¬ HasLoops M' := by
    simpa [M', hasLoops_mul_unimodular (P * N) hU, hasLoops_signedPerm_mul N hP] using hnoloop
  have hnot3' : ¬ (sacgGraph M').Colorable 3 :=
    not_colorable_three_mul_unimodular hU (not_colorable_three_signedPerm_mul hP hnot3)
  have hExc : IsExceptionalMHNF M' := by
    by_contra hne
    exact hnot3' (colorable_three_of_isModifiedHNF_nonexceptional M' hMHNF hnoloop' hne)
  rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, ε, hε, rfl⟩
  have hσ0 : σ 0 = 0 := by
    by_contra hne0
    have hz : (Matrix.of fun i j ↦ if j = σ i then ε i else 0) 0 0 = 0 := by
      simp [Ne.symm hne0]
    rcases hP0 with h1 | h1 <;> rw [hz] at h1 <;> norm_num at h1
  have hPM_row (i : Fin 3) (j : Fin 2) :
      ((Matrix.of fun r c ↦ if c = σ r then ε r else 0) * N) i j = ε i * N (σ i) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hM'_apply (i : Fin 3) (j : Fin 2) :
      M' i j = ε i * N (σ i) 0 * U 0 j + ε i * N (σ i) 1 * U 1 j := by
    dsimp [M']
    rw [Matrix.mul_apply, Fin.sum_univ_two, hPM_row, hPM_row]
  have hU00 : U 0 0 = ε 0 := by
    have h := hM'_apply 0 0
    rw [hM00, hσ0, h00, h01] at h
    rcases hε 0 with he | he <;> rw [he] at h ⊢ <;> linarith
  have hU01 : U 0 1 = 0 := by
    have h := hM'_apply 0 1
    rw [hM01, hσ0, h00, h01] at h
    rcases hε 0 with he | he <;> rw [he] at h <;> linarith
  have hU11 : U 1 1 = 1 ∨ U 1 1 = -1 := by
    have hd := (isUnimodular_fin2_iff U).mp hU
    rw [hU00, hU01, zero_mul, sub_zero] at hd
    rcases hε 0 with he | he <;> rw [he] at hd <;> rcases hd with hd | hd <;> omega
  have hσ_12 : (σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 1 = 2 ∧ σ 2 = 1) := by
    have hne1 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans hσ0.symm)) (by decide)
    have hne2 : σ 2 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans hσ0.symm)) (by decide)
    have hne12 : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
      rcases fin3_cases (σ 2) with h2 | h2 | h2 <;>
      first | exact absurd h1 hne1 | exact absurd h2 hne2 |
        exact absurd (h1.trans h2.symm) hne12 |
        exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
  let s₁ : ℤ := ε 1 * U 1 1
  let s₂ : ℤ := ε 2 * U 1 1
  have hs₁ : s₁ = 1 ∨ s₁ = -1 := by
    rcases hε 1 with h1 | h1 <;> rcases hU11 with h2 | h2 <;> simp [s₁, h1, h2]
  have hs₂ : s₂ = 1 ∨ s₂ = -1 := by
    rcases hε 2 with h1 | h1 <;> rcases hU11 with h2 | h2 <;> simp [s₂, h1, h2]
  have hM'11 : M' 1 1 = s₁ * N (σ 1) 1 := by
    rw [hM'_apply 1 1, hU01, mul_zero, zero_add]; dsimp [s₁]; ring
  have hM'21 : M' 2 1 = s₂ * N (σ 2) 1 := by
    rw [hM'_apply 2 1, hU01, mul_zero, zero_add]; dsimp [s₂]; ring
  have hdet_eq :
      M' 1 0 * M' 2 1 - M' 1 1 * M' 2 0 =
        (ε 1 * ε 2 * U 0 0 * U 1 1) *
          (N (σ 1) 0 * N (σ 2) 1 - N (σ 1) 1 * N (σ 2) 0) := by
    rw [hM'_apply 1 0, hM'_apply 1 1, hM'_apply 2 0, hM'_apply 2 1, hU01]
    ring
  have habs_pm (x : ℤ) (hx : x = 1 ∨ x = -1) : |x| = 1 := by
    rcases hx with rfl | rfl <;> norm_num
  have hU00_pm : U 0 0 = 1 ∨ U 0 0 = -1 := by rw [hU00]; exact hε 0
  have hdet : |M' 1 0 * M' 2 1 - M' 1 1 * M' 2 0| = |N 1 0 * N 2 1 - N 1 1 * N 2 0| := by
    rw [hdet_eq, abs_mul, abs_mul, abs_mul, abs_mul, habs_pm _ (hε 1), habs_pm _ (hε 2),
      habs_pm _ hU00_pm, habs_pm _ hU11, one_mul, one_mul, one_mul, one_mul]
    rcases hσ_12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [← abs_neg]; congr 1; ring
  exact ⟨M', s₁, s₂, σ, hMHNF, hExc, hs₁, hs₂, hσ_12, hM'11, hM'21, hdet⟩

private theorem det_eq_three_of_diff_three (N : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows N) (hcols : HasNoZeroCols N)
    (h00 : N 0 0 = 1) (h01 : N 0 1 = 0)
    (hndvd : ¬ (3 : ℤ) ∣ N 1 1) (hdiff : |N 2 1 - N 1 1| = 3)
    (hne12 : ¬ (|N 1 1| = 1 ∧ |N 2 1| = 2)) (hne21 : ¬ (|N 1 1| = 2 ∧ |N 2 1| = 1))
    (hnoloop : ¬ HasLoops N) (hnot3 : ¬ (sacgGraph N).Colorable 3) :
    |N 1 0 * N 2 1 - N 1 1 * N 2 0| = 3 := by
  have hmod : N 1 1 ≡ N 2 1 [ZMOD 3] := by
    rw [Int.modEq_iff_dvd]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 3) |>.mp hdiff with h | h
    · exact ⟨1, by linarith⟩
    · exact ⟨-1, by linarith⟩
  obtain ⟨M', s₁, s₂, σ, _, hExc, hs₁, hs₂, hσ, h11, h21, hdet⟩ :=
    exceptional_mHNF_of_row0_one_zero N hrows hcols h00 h01 hmod hnoloop hnot3
  have habs_pm (x : ℤ) (hx : x = 1 ∨ x = -1) : |x| = 1 := by
    rcases hx with rfl | rfl <;> norm_num
  have hM11_abs : |M' 1 1| = |N (σ 1) 1| := by
    rw [h11, abs_mul, habs_pm s₁ hs₁, one_mul]
  have hM21_abs : |M' 2 1| = |N (σ 2) 1| := by
    rw [h21, abs_mul, habs_pm s₂ hs₂, one_mul]
  have hpair : (|M' 1 1| = |N 1 1| ∧ |M' 2 1| = |N 2 1|) ∨
      (|M' 1 1| = |N 2 1| ∧ |M' 2 1| = |N 1 1|) := by
    rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [hM11_abs, h1], by rw [hM21_abs, h2]⟩
    · exact Or.inr ⟨by rw [hM11_abs, h1], by rw [hM21_abs, h2]⟩
  have hdiff_abs : |M' 2 1| - |M' 1 1| ≤ 3 := by
    have hsub : |N 1 1 - N 2 1| = 3 := by rw [← abs_neg, neg_sub]; exact hdiff
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    · linarith [le_abs_self (|N 2 1| - |N 1 1|), abs_abs_sub_abs_le_abs_sub (N 2 1) (N 1 1)]
    · linarith [le_abs_self (|N 1 1| - |N 2 1|), abs_abs_sub_abs_le_abs_sub (N 1 1) (N 2 1)]
  have hnot12 : ¬ (|M' 1 1| = 1 ∧ |M' 2 1| = 2) := fun ⟨ha, hb⟩ ↦ by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [apply hne12; apply hne21] <;> omega
  have hnot21 : ¬ (|M' 1 1| = 2 ∧ |M' 2 1| = 1) := fun ⟨ha, hb⟩ ↦ by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [apply hne21; apply hne12] <;> omega
  have hnot24 : ¬ (|M' 1 1| = 2 ∧ |M' 2 1| = 4) := fun ⟨ha, hb⟩ ↦ by
    have hparity : ¬ (|N 1 1| = 2 ∧ |N 2 1| = 4) ∧ ¬ (|N 1 1| = 4 ∧ |N 2 1| = 2) := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 3) |>.mp hdiff with hd | hd <;>
        constructor <;> rintro ⟨h1, h2⟩ <;>
        [have ha1 := abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h1;
         have ha1 := abs_eq (by norm_num : (0 : ℤ) ≤ 4) |>.mp h1;
         have ha1 := abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h1;
         have ha1 := abs_eq (by norm_num : (0 : ℤ) ≤ 4) |>.mp h1] <;>
        [have hb1 := abs_eq (by norm_num : (0 : ℤ) ≤ 4) |>.mp h2;
         have hb1 := abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h2;
         have hb1 := abs_eq (by norm_num : (0 : ℤ) ≤ 4) |>.mp h2;
         have hb1 := abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h2] <;>
        rcases ha1 with h1' | h1' <;> rcases hb1 with h2' | h2' <;> omega
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [apply hparity.1; apply hparity.2] <;> omega
  rw [← hdet]
  rcases (isExceptionalMHNF_iff M').mp hExc with
      ⟨k', s', hk', hs', rfl⟩ | ⟨k', s', hk', hs', rfl⟩ | ⟨k', hk', rfl⟩ |
      ⟨k', hk', rfl⟩ | ⟨k', s', hk', hs', rfl⟩ | ⟨k', a', hk', _, _, rfl⟩
  · have hk_ge : (1 : ℤ) ≤ k' := by exact_mod_cast hk'
    have hdiff_s : (1 + 3 * (k' : ℤ)) - 1 ≤ 3 := by
      simpa [abs_of_nonneg (by omega : 0 ≤ 1 + 3 * (k' : ℤ))] using hdiff_abs
    have hk1 : k' = 1 := by omega
    subst hk1
    simp only [Nat.cast_one, mul_one, Fin.isValue, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, cons_val]
    rcases hs' with rfl | rfl <;> norm_num
  · have hk_ge : (1 : ℤ) ≤ k' := by exact_mod_cast hk'
    have hdiff_s : (-1 + 3 * (k' : ℤ)) - 1 ≤ 3 := by
      simpa [abs_of_nonneg (by omega : 0 ≤ -1 + 3 * (k' : ℤ))] using hdiff_abs
    have hk1 : k' = 1 := by omega
    subst hk1; exfalso; apply hnot12; norm_num
  · have hk_ge : (1 : ℤ) ≤ k' := by exact_mod_cast hk'
    have hdiff_s : (2 + 3 * (k' : ℤ)) - 2 ≤ 3 := by
      simpa [abs_of_nonneg (by omega : 0 ≤ 2 + 3 * (k' : ℤ))] using hdiff_abs
    have hk1 : k' = 1 := by omega
    subst hk1; norm_num
  · have hk_ge : (1 : ℤ) ≤ k' := by exact_mod_cast hk'
    have hdiff_s : (-2 + 3 * (k' : ℤ)) - 2 ≤ 3 := by
      simpa [abs_of_nonneg (by omega : 0 ≤ -2 + 3 * (k' : ℤ))] using hdiff_abs
    have hk12 : k' = 1 ∨ k' = 2 := by omega
    rcases hk12 with rfl | rfl
    · exfalso; apply hnot21; norm_num
    · exfalso; apply hnot24; norm_num
  · exfalso; apply hnot12; norm_num
  · have h11' : a' = s₁ * N (σ 1) 1 := h11
    have h21' : a' + 3 * ((k' : ℤ) - 1) = s₂ * N (σ 2) 1 := h21
    have hN11_nz : (N 1 1 : ZMod 3) ≠ 0 := mt (dvd3_iff_zmod3 _).mpr hndvd
    have hN_mod : (N 1 1 : ZMod 3) = (N 2 1 : ZMod 3) := (modeq3_iff_zmod3 _ _).mp hmod
    have hNσ : (N (σ 1) 1 : ZMod 3) = (N (σ 2) 1 : ZMod 3) ∧ (N (σ 1) 1 : ZMod 3) ≠ 0 := by
      rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨hN_mod, hN11_nz⟩
      · exact ⟨hN_mod.symm, hN_mod ▸ hN11_nz⟩
    have hs_eq : s₁ = s₂ := by
      have h_eq : s₂ * N (σ 2) 1 = s₁ * N (σ 1) 1 + 3 * ((k' : ℤ) - 1) := by linarith
      have hz := congrArg (Int.cast (R := ZMod 3)) h_eq
      push_cast at hz
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero, ← hNσ.1] at hz
      rcases zmod3_cases (N (σ 1) 1 : ZMod 3) with hn | hn | hn
      · exact absurd hn hNσ.2
      all_goals
        rw [hn] at hz
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
          first | rfl | exact absurd hz (by decide)
    have hdiff_M' : |(a' + 3 * ((k' : ℤ) - 1)) - a'| = 3 := by
      rw [h21', h11', ← hs_eq, ← mul_sub, abs_mul, habs_pm s₁ hs₁, one_mul]
      rcases hσ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
      · exact hdiff
      · rw [← abs_neg, neg_sub]; exact hdiff
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val]
    rw [show (-1 : ℤ) * (a' + 3 * ((k' : ℤ) - 1)) - a' * (-1) =
        -((a' + 3 * ((k' : ℤ) - 1)) - a') by ring, abs_neg]
    exact hdiff_M'

private theorem det_mem_zero_pm3 (N : Matrix (Fin 3) (Fin 2) ℤ)
    (hrow0 : ∃ j : Fin 2, N 0 j ≠ 0) (h00 : N 0 0 = 1) (h01 : N 0 1 = 0)
    (hb : N 1 1 ≠ 0) (hd : N 2 1 ≠ 0)
    (hndvd : ¬ (3 : ℤ) ∣ N 1 1) (hdiff : |N 2 1 - N 1 1| = 3)
    (hne12 : ¬ (|N 1 1| = 1 ∧ |N 2 1| = 2)) (hne21 : ¬ (|N 1 1| = 2 ∧ |N 2 1| = 1))
    (hnot3 : ¬ HasLoops N → ¬ (sacgGraph N).Colorable 3) :
    let d := N 1 0 * N 2 1 - N 1 1 * N 2 0
    d = 0 ∨ d = 3 ∨ d = -3 := by
  by_cases hloop : HasLoops N
  · exact Or.inl (loops_top_one_zero h00 h01 hb hd hloop)
  · have hrows : HasNoZeroRows N := (hasNoZeroRows_iff N).mpr fun i ↦ by
      rcases fin3_cases i with rfl | rfl | rfl
      · exact hrow0
      · exact ⟨1, hb⟩
      · exact ⟨1, hd⟩
    have hcols : HasNoZeroCols N := (hasNoZeroCols_iff N).mpr fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · exact ⟨0, by rw [h00]; norm_num⟩
      · exact ⟨1, hb⟩
    have hdet3 := det_eq_three_of_diff_three N hrows hcols h00 h01 hndvd hdiff hne12 hne21
      hloop (hnot3 hloop)
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 3) |>.mp hdet3 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-! ### Part 1: Case 3(v) (`thm_main_case3_v`) -/

private theorem case3v_subcase_y32_one (M : Matrix (Fin 4) (Fin 2) ℤ)
    (y31 y41 : ℤ) (hM : M = Matrix.of ![![1, 0], ![0, -1], ![y31, 1], ![y41, 1]]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hσ : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 0 := by decide
  let ε : Fin 4 → ℤ := ![-1, 1, 1, 1]
  let P := signedPermMatrix σ ε
  have hP := isSignedPermMatrix_signedPermMatrix σ ε (fun i ↦ by fin_cases i <;> simp [ε])
  let U := permColMatrix (Equiv.swap (0 : Fin 2) 1)
  have hU := isUnimodular_permColMatrix (Equiv.swap (0 : Fin 2) 1)
  refine triTriangle_colorable_three_or_four M hP hU
    (a := 0) (b := y31) (c := y41) (w := 1) one_ne_zero ?_
  ext i j
  rw [mul_permColMatrix_apply, signedPermMatrix_mul_apply, hM]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [ε, hσ, triTriangleMatrix_apply]

private theorem case3v_subcase_eq (M : Matrix (Fin 4) (Fin 2) ℤ)
    (y31 : ℤ) (hM : M = Matrix.of ![![1, 0], ![0, -1], ![y31, y31], ![3 - y31, 2 - y31]])
    (hy31 : 2 ≤ |y31|) :
    (sacgGraph M).Colorable 3 := by
  let Z := collapseMatrix12 * M
  have hZ : Z = Matrix.of ![![1, -1], ![y31, y31], ![3 - y31, 2 - y31]] := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [Z, hM]
  have hnoloopZ : ¬ HasLoops Z :=
    noloop3_of_even_row0 (k₁ := 1) (k₂ := 2) (δ := 1) (by decide) (by decide) (by decide) hy31
      (by rw [hZ]; rfl) (by rw [hZ]; simp) (by rw [hZ]; norm_num)
  let P₁ : Matrix (Fin 3) (Fin 3) ℤ :=
    (if 0 < y31 then negRowMatrix 1 else negRowMatrix 1 * negRowMatrix 0) * swapRowMatrix 0 1
  have hP₁ : IsSignedPermMatrix P₁ := by
    dsimp [P₁]; split_ifs
    · exact (isSignedPermMatrix_negRowMatrix 1).mul (isSignedPermMatrix_swapRowMatrix 0 1)
    · exact ((isSignedPermMatrix_negRowMatrix 1).mul (isSignedPermMatrix_negRowMatrix 0)).mul
        (isSignedPermMatrix_swapRowMatrix 0 1)
  let U₁ := addColMatrix (0 : Fin 2) 1 (-1)
  have hU₁ : IsUnimodular U₁ := isUnimodular_addColMatrix (by decide : (0 : Fin 2) ≠ 1) (-1)
  let Z' := P₁ * Z * U₁
  have hZ' : Z' = Matrix.of ![![|y31|, 0], ![-1, 2], ![3 - y31, -1]] := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    ext i j
    dsimp [Z', P₁, U₁]
    split_ifs with hpos
    · rw [mul_addColMatrix_apply _ hne, Matrix.mul_assoc, negRowMatrix_mul_apply,
        negRowMatrix_mul_apply, swapRowMatrix_mul_apply, swapRowMatrix_mul_apply, hZ]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [swap01_3, abs_of_pos hpos]
    · rw [mul_addColMatrix_apply _ hne, Matrix.mul_assoc, Matrix.mul_assoc,
        negRowMatrix_mul_apply, negRowMatrix_mul_apply, negRowMatrix_mul_apply,
        negRowMatrix_mul_apply, swapRowMatrix_mul_apply, swapRowMatrix_mul_apply, hZ]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [swap01_3, abs_of_nonpos (le_of_not_gt hpos)]
  have hcol' : (sacgGraph Z').Colorable 3 := by
    refine color3_of_prepared3 Z' ?_ ?_ ?_ (by rw [hZ']; exact hy31) (by rw [hZ']; rfl) ?_
    · rw [hasNoZeroRows_iff]; intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · exact ⟨0, fun h0 ↦ by rw [hZ'] at h0; change |y31| = 0 at h0; linarith⟩
      · exact ⟨0, by rw [hZ']; simp⟩
      · exact ⟨1, by rw [hZ']; simp⟩
    · rw [hasNoZeroCols_iff]; intro j
      rcases fin2_cases j with rfl | rfl <;> exact ⟨1, by rw [hZ']; simp⟩
    · simpa [Z', hasLoops_mul_unimodular _ hU₁, hasLoops_signedPerm_mul Z hP₁] using hnoloopZ
    · have h11 : Z' 1 1 = 2 := by rw [hZ']; rfl
      have h21 : Z' 2 1 = -1 := by rw [hZ']; rfl
      rw [h11, h21]; decide
  have hcolZ : (sacgGraph Z).Colorable 3 :=
    (colorable_signedPerm_mul_iff Z hP₁ 3).mp
      ((colorable_mul_unimodular_iff (P₁ * Z) hU₁ 3).mp hcol')
  exact hcolZ.of_hom (sacgGraph_collapse12_hom M hnoloopZ)

private theorem case3v_subcase_neg (M : Matrix (Fin 4) (Fin 2) ℤ)
    (y31 : ℤ) (hM : M = Matrix.of ![![1, 0], ![0, -1], ![y31, -1 - y31], ![-3 - y31, 3 + y31]])
    (hy31 : 2 ≤ |3 + y31|) :
    (sacgGraph M).Colorable 3 := by
  let P₀ := negRowMatrix (1 : Fin 4)
  have hP₀ := isSignedPermMatrix_negRowMatrix (1 : Fin 4)
  let Z := collapseMatrix12 * (P₀ * M)
  have hZ : Z = Matrix.of ![![1, 1], ![y31, -1 - y31], ![-3 - y31, 3 + y31]] := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [Z, P₀, hM]
  have hy_abs : 2 ≤ |-3 - y31| := by
    rw [show (-3 - y31 : ℤ) = -(3 + y31) by ring, abs_neg]; exact hy31
  have hnoloopZ : ¬ HasLoops Z :=
    noloop3_of_even_row0 (k₁ := 2) (k₂ := 1) (δ := -1) (by decide) (by decide) (by decide) hy_abs
      (by rw [hZ]; rfl) (by rw [hZ]; simp; ring) (by rw [hZ]; norm_num)
  let P₁ : Matrix (Fin 3) (Fin 3) ℤ :=
    (if 0 < -3 - y31 then 1 else negRowMatrix 0) * swapRowMatrix 0 2
  have hP₁ : IsSignedPermMatrix P₁ := by
    dsimp [P₁]; split_ifs
    · exact (isSignedPermMatrix_one 3).mul (isSignedPermMatrix_swapRowMatrix 0 2)
    · exact (isSignedPermMatrix_negRowMatrix 0).mul (isSignedPermMatrix_swapRowMatrix 0 2)
  let U₁ := addColMatrix (0 : Fin 2) 1 1
  have hU₁ : IsUnimodular U₁ := isUnimodular_addColMatrix (by decide : (0 : Fin 2) ≠ 1) 1
  let Z' := P₁ * Z * U₁
  have hZ' : Z' = Matrix.of ![![|3 + y31|, 0], ![y31, -1], ![1, 2]] := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    ext i j
    dsimp [Z', P₁, U₁]
    split_ifs with hpos
    · rw [mul_addColMatrix_apply _ hne, Matrix.one_mul, swapRowMatrix_mul_apply,
        swapRowMatrix_mul_apply, hZ]
      (rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [swap02_3, abs_of_neg (by omega : 3 + y31 < 0)])
      ring
    · rw [mul_addColMatrix_apply _ hne, Matrix.mul_assoc, negRowMatrix_mul_apply,
        negRowMatrix_mul_apply, swapRowMatrix_mul_apply, swapRowMatrix_mul_apply, hZ]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [swap02_3, abs_of_nonneg (by omega : 0 ≤ 3 + y31)] <;> ring
  have hcol' : (sacgGraph Z').Colorable 3 := by
    refine color3_of_prepared3 Z' ?_ ?_ ?_ (by rw [hZ']; exact hy31) (by rw [hZ']; rfl) ?_
    · rw [hasNoZeroRows_iff]; intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · exact ⟨0, fun h0 ↦ by rw [hZ'] at h0; change |3 + y31| = 0 at h0; linarith⟩
      · exact ⟨1, by rw [hZ']; simp⟩
      · exact ⟨0, by rw [hZ']; simp⟩
    · rw [hasNoZeroCols_iff]; intro j
      rcases fin2_cases j with rfl | rfl <;>
        [exact ⟨2, by rw [hZ']; simp⟩; exact ⟨1, by rw [hZ']; simp⟩]
    · simpa [Z', hasLoops_mul_unimodular _ hU₁, hasLoops_signedPerm_mul Z hP₁] using hnoloopZ
    · have h11 : Z' 1 1 = -1 := by rw [hZ']; rfl
      have h21 : Z' 2 1 = 2 := by rw [hZ']; rfl
      rw [h11, h21]; decide
  have hcolZ : (sacgGraph Z).Colorable 3 :=
    (colorable_signedPerm_mul_iff Z hP₁ 3).mp
      ((colorable_mul_unimodular_iff (P₁ * Z) hU₁ 3).mp hcol')
  exact (colorable_signedPerm_mul_iff M hP₀ 3).mp
    (hcolZ.of_hom (sacgGraph_collapse12_hom (P₀ * M) hnoloopZ))

private theorem case3v_mv_relations (y31 y41 y32 : ℤ)
    (hy31 : (y31 : ZMod 3) = 1) (hy41 : (y41 : ZMod 3) = 2) (hy32_ne : y32 ≠ 1)
    (hnot3 :
      ¬ (sacgGraph (Matrix.of ![![1, 0], ![0, -1], ![2 * y32 - 2, y31 - y41]])).Colorable 3) :
    y41 = y31 - 2 * y32 + 3 ∨ y41 = y31 + 2 * y32 - 1 ∨ y41 = y31 - 2 := by
  let MV := Matrix.of ![![1, 0], ![0, -1], ![2 * y32 - 2, y31 - y41]]
  have hdiffZ : (y31 : ZMod 3) - (y41 : ZMod 3) = 2 := by rw [hy31, hy41]; decide
  have hdiff_ne : y31 - y41 ≠ 0 := fun h ↦ by
    have hz := congrArg (Int.cast (R := ZMod 3)) h; push_cast at hz
    rw [hdiffZ] at hz; exact absurd hz (by decide)
  have hrows : HasNoZeroRows MV := (hasNoZeroRows_iff MV).mpr fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      [exact ⟨0, by simp [MV]⟩; exact ⟨1, by simp [MV]⟩; exact ⟨1, hdiff_ne⟩]
  have hcols : HasNoZeroCols MV := (hasNoZeroCols_iff MV).mpr fun j ↦ by
    rcases fin2_cases j with rfl | rfl <;>
      [exact ⟨0, by simp [MV]⟩; exact ⟨1, by simp [MV]⟩]
  have hmod : MV 1 1 ≡ MV 2 1 [ZMOD 3] := by
    change (-1 : ℤ) ≡ y31 - y41 [ZMOD 3]
    rw [modeq3_iff_zmod3]; push_cast; rw [hdiffZ]; decide
  have hnoloop : ¬ HasLoops MV := fun hloop ↦ by
    have h0 := loops_top_one_zero (by rfl : MV 0 0 = 1) (by rfl : MV 0 1 = 0)
      (by simp [MV]) hdiff_ne hloop
    simp only [MV, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val] at h0
    omega
  obtain ⟨M', s₁, s₂, σ, hMHNF, hExc, hs₁, hs₂, hσ, h11, h21, hdet⟩ :=
    exceptional_mHNF_of_row0_one_zero MV hrows hcols rfl rfl hmod hnoloop hnot3
  have hdet' : |M' 1 0 * M' 2 1 - M' 1 1 * M' 2 0| = |2 * y32 - 2| := by simpa [MV] using hdet
  have habs_pm (x : ℤ) (hx : x = 1 ∨ x = -1) : |x| = 1 := by
    rcases hx with rfl | rfl <;> norm_num
  have hM11_abs : |M' 1 1| = |MV (σ 1) 1| := by rw [h11, abs_mul, habs_pm s₁ hs₁, one_mul]
  have hM21_abs : |M' 2 1| = |MV (σ 2) 1| := by rw [h21, abs_mul, habs_pm s₂ hs₂, one_mul]
  have hone : |M' 1 1| = 1 ∨ |M' 2 1| = 1 := by
    rcases hσ with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl (by rw [hM11_abs, h1]; norm_num [MV])
    · exact Or.inr (by rw [hM21_abs, h2]; norm_num [MV])
  have hσ_12 (hm1 : |M' 2 1| ≠ 1) : σ 1 = 1 ∧ σ 2 = 2 := by
    rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exfalso; apply hm1; rw [hM21_abs, h2]; norm_num [MV]
  rcases (isExceptionalMHNF_iff M').mp hExc with
      ⟨k', s', hk', hs', rfl⟩ | ⟨k', s', hk', hs', rfl⟩ | ⟨k', hk', rfl⟩ |
      ⟨k', hk', rfl⟩ | ⟨k', s', hk', hs', rfl⟩ | ⟨k', a', hk', ha', _, rfl⟩
  · have hk1 : 1 ≤ (k' : ℤ) := by exact_mod_cast hk'
    have hσ1 := hσ_12 (by
      change |1 + 3 * (k' : ℤ)| ≠ 1
      rw [abs_of_nonneg (by omega)]; omega)
    have hM21_eq : 1 + 3 * (k' : ℤ) = s₂ * (y31 - y41) := by simpa [hσ1.2, MV] using h21
    have hs2_neg : s₂ = -1 := by
      rcases hs₂ with rfl | rfl
      · exfalso
        have hz := congrArg (Int.cast (R := ZMod 3)) hM21_eq
        push_cast at hz
        rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero, hdiffZ] at hz
        exact absurd hz (by decide)
      · rfl
    have h3k : 3 * (k' : ℤ) = |2 * y32 - 2| := by
      rcases hs' with rfl | rfl <;> simpa [abs_mul] using hdet'
    rcases le_or_gt 0 (2 * y32 - 2) with hnn | hng
    · rw [abs_of_nonneg hnn] at h3k; rw [hs2_neg] at hM21_eq
      exact Or.inr (Or.inl (by linarith))
    · rw [abs_of_neg hng] at h3k; rw [hs2_neg] at hM21_eq; exact Or.inl (by linarith)
  · have hk1 : 1 ≤ (k' : ℤ) := by exact_mod_cast hk'
    have hσ1 := hσ_12 (by
      change |-1 + 3 * (k' : ℤ)| ≠ 1
      rw [abs_of_nonneg (by omega)]; omega)
    have hM21_eq : -1 + 3 * (k' : ℤ) = s₂ * (y31 - y41) := by simpa [hσ1.2, MV] using h21
    have hs2_pos : s₂ = 1 := by
      rcases hs₂ with rfl | rfl
      · rfl
      · exfalso
        have hz := congrArg (Int.cast (R := ZMod 3)) hM21_eq
        push_cast at hz
        rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero, hdiffZ] at hz
        exact absurd hz (by decide)
    have h3k : 3 * (k' : ℤ) = |2 * y32 - 2| := by
      rcases hs' with rfl | rfl <;> simpa [abs_mul] using hdet'
    rcases le_or_gt 0 (2 * y32 - 2) with hnn | hng
    · rw [abs_of_nonneg hnn] at h3k; rw [hs2_pos] at hM21_eq; exact Or.inl (by linarith)
    · rw [abs_of_neg hng] at h3k; rw [hs2_pos] at hM21_eq
      exact Or.inr (Or.inl (by linarith))
  · exfalso
    have hk1 : 1 ≤ (k' : ℤ) := by exact_mod_cast hk'
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val] at hone
    rcases hone with h | h
    · norm_num at h
    · rw [abs_of_nonneg (by omega : 0 ≤ 2 + 3 * (k' : ℤ))] at h; omega
  · exfalso
    have hk1 : 1 ≤ (k' : ℤ) := by exact_mod_cast hk'
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val] at hone hdet'
    have h21_1 : |-2 + 3 * (k' : ℤ)| = 1 := hone.resolve_left (by norm_num)
    rw [abs_of_nonneg (by omega : 0 ≤ -2 + 3 * (k' : ℤ))] at h21_1
    have hk_eq : k' = 1 := by omega
    subst hk_eq; norm_num at hdet'
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 3) |>.mp hdet'.symm with h | h <;> omega
  · have hσ2 := hσ_12 (by simp)
    have habs2 : |y31 - y41| = 2 := by simp [hσ2.2, MV] at hM21_abs; exact hM21_abs.symm
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp habs2 with h | h
    · exact Or.inr (Or.inr (by linarith))
    · exfalso
      have hz := congrArg (Int.cast (R := ZMod 3)) h
      push_cast at hz; rw [hdiffZ] at hz; exact absurd hz (by decide)
  · exfalso
    have hlb := hMHNF.left_bound
    have habs := hMHNF.botRight_abs_le
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val] at hlb habs hone
    have ha0 : a' ≠ 0 := fun h ↦ ha' (h ▸ dvd_zero 3)
    split_ifs at hlb
    rcases hone with h | h <;> omega

private theorem mul_eq_pm_three_abs_lt {a b : ℤ} (hb : 5 ≤ |b|)
    (h : a * b = 3 ∨ a * b = -3) : False := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases h with h | h <;> norm_num at h
  · have ha1 : 1 ≤ |a| := Int.one_le_abs ha
    have hab : |a| * |b| = 3 := by
      rw [← abs_mul]; rcases h with h | h <;> rw [h] <;> norm_num
    nlinarith

private theorem mul_eq_pm_six_of_zmod3 {a y : ℤ} (hy : (y : ZMod 3) = 1) (hy1 : y ≠ 1)
    (h : a * (2 * y - 1) = 6 ∨ a * (2 * y - 1) = -6) : False := by
  by_cases hm2 : y = -2
  · subst hm2; rcases h with h | h <;> omega
  · have hbd : y ≤ -5 ∨ 4 ≤ y := int_bd_of_zmod3_eq_one hy hy1 hm2
    have hb7 : 7 ≤ |2 * y - 1| := by
      rcases hbd with hle | hge
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    rcases eq_or_ne a 0 with rfl | ha
    · rcases h with h | h <;> norm_num at h
    · have ha1 : 1 ≤ |a| := Int.one_le_abs ha
      have hab : |a| * |2 * y - 1| = 6 := by
        rw [← abs_mul]; rcases h with h | h <;> rw [h] <;> norm_num
      nlinarith

private theorem case3v_reduced (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M)
    (y31 y41 y32 : ℤ)
    (hM : M = Matrix.of ![![1, 0], ![0, -1], ![y31, y32], ![y41, 2 - y32]])
    (hy31 : (y31 : ZMod 3) = 1) (hy41 : (y41 : ZMod 3) = 2) (hy32 : (y32 : ZMod 3) = 1)
    (hne0 : y31 + y41 ≠ 0) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  by_cases hy32_1 : y32 = 1
  · exact case3v_subcase_y32_one M y31 y41
      (by rw [hM, hy32_1]; norm_num)
  · have hy32_bd : y32 ≤ -2 ∨ 4 ≤ y32 := int_ne_one_of_zmod3_eq_one hy32 hy32_1
    have hy32_abs : 2 ≤ |y32| := abs_ge_two_of_zmod3_eq_one hy32 hy32_1
    by_cases hfeq : y31 = y32 ∧ y41 = 3 - y31
    · rcases hfeq with ⟨hy_eq, hy41_eq⟩
      exact Or.inl (case3v_subcase_eq M y31
        (by rw [hM, ← hy_eq, hy41_eq]) (by rw [hy_eq]; exact hy32_abs))
    · by_cases hfneg : y32 = -1 - y31 ∧ y41 = -3 - y31
      · rcases hfneg with ⟨hy_eq, hy41_eq⟩
        have hy_abs : 2 ≤ |3 + y31| := by
          have : 3 + y31 = 2 - y32 := by omega
          rw [this]; rcases hy32_bd with h | h
          · rw [abs_of_nonneg (by omega)]; omega
          · rw [abs_of_neg (by omega)]; omega
        exact Or.inl (case3v_subcase_neg M y31
          (by rw [hM, hy_eq, hy41_eq, show 2 - (-1 - y31) = 3 + y31 by ring]) hy_abs)
      · refine Or.inl ?_
        by_contra hnot3
        let D : ℤ := 3 * y41 - (y31 + y41) * (2 - y32)
        have hD_cases : D = 0 ∨ D = 3 ∨ D = -3 := by
          let P₁ := negRowMatrix (1 : Fin 4)
          have hP₁ := isSignedPermMatrix_negRowMatrix (1 : Fin 4)
          let Z := collapseMatrix23 * (P₁ * M)
          let P₂ := negRowMatrix (1 : Fin 3)
          have hP₂ := isSignedPermMatrix_negRowMatrix (1 : Fin 3)
          let MU := P₂ * Z
          have hMU : MU = Matrix.of ![![1, 0], ![-y31, -1 - y32], ![y41, 2 - y32]] := by
            ext i j
            (rcases fin3_cases i with rfl | rfl | rfl <;>
              rcases fin2_cases j with rfl | rfl <;> simp [MU, P₂, Z, P₁, hM])
            ring
          have hMU0 : ∀ j : Fin 2, MU 0 j = M 0 j := fun j ↦ by
            simp [MU, P₂, Z, P₁]
          have hrow0 : ∃ j : Fin 2, MU 0 j ≠ 0 := by
            obtain ⟨j, hj⟩ := (hasNoZeroRows_iff M).mp hrows 0
            exact ⟨j, by simpa [hMU0 j] using hj⟩
          have hdet_D : MU 1 0 * MU 2 1 - MU 1 1 * MU 2 0 = D := by
            rw [hMU]; dsimp [D]; simp; ring
          rw [← hdet_D]
          refine det_mem_zero_pm3 MU hrow0 (by rw [hMU]; rfl) (by rw [hMU]; rfl)
            (by rw [hMU]; simp; omega) (by rw [hMU]; simp; omega) ?_ ?_ ?_ ?_ fun hloop hc ↦ ?_
          · rw [hMU]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
              Matrix.cons_val_fin_one]
            rw [dvd3_iff_zmod3]; push_cast; rw [hy32]; decide
          · rw [hMU]; norm_num
          · rw [hMU]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
              Matrix.cons_val_fin_one, Matrix.cons_val]
            exact not_abs_eq_pair (by rintro ⟨h1 | h1, h2 | h2⟩ <;> omega)
          · rw [hMU]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
              Matrix.cons_val_fin_one, Matrix.cons_val]
            exact not_abs_eq_pair21 (by rintro ⟨h1 | h1, h2 | h2⟩ <;> omega)
          · have hloopZ : ¬ HasLoops Z := by rwa [← hasLoops_signedPerm_mul Z hP₂]
            exact hnot3 ((colorable_signedPerm_mul_iff M hP₁ 3).mp
              (((colorable_signedPerm_mul_iff Z hP₂ 3).mp hc).of_hom
                (sacgGraph_collapse23_hom (P₁ * M) hloopZ)))
        have hMV_not3 : ¬ (sacgGraph
            (Matrix.of ![![1, 0], ![0, -1], ![2 * y32 - 2, y31 - y41]])).Colorable 3 := by
          let P₁ := negRowMatrix (3 : Fin 4)
          have hP₁ := isSignedPermMatrix_negRowMatrix (3 : Fin 4)
          let Z := collapseMatrix34 * (P₁ * M)
          let P₂ := signedPermMatrix (Equiv.swap (0 : Fin 3) 1) ![-1, -1, 1]
          have hP₂ := isSignedPermMatrix_signedPermMatrix (Equiv.swap (0 : Fin 3) 1)
            ![-1, -1, 1] (fun i ↦ by fin_cases i <;> simp)
          let U₂ := permColMatrix (Equiv.swap (0 : Fin 2) 1)
          have hU₂ := isUnimodular_permColMatrix (Equiv.swap (0 : Fin 2) 1)
          have hMV_eq : P₂ * Z * U₂ =
              Matrix.of ![![1, 0], ![0, -1], ![2 * y32 - 2, y31 - y41]] := by
            ext i j
            rw [mul_permColMatrix_apply, signedPermMatrix_mul_apply]
            rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
              simp [Z, P₁, hM, swap01_3] <;> ring
          have hdiff_ne : y31 - y41 ≠ 0 := fun h ↦ by
            have hz := congrArg (Int.cast (R := ZMod 3)) h
            push_cast at hz; rw [hy31, hy41] at hz; exact absurd hz (by decide)
          have hloopZ : ¬ HasLoops Z := fun hloop ↦ by
            have hMV_loop : HasLoops (P₂ * Z * U₂) := by
              rwa [hasLoops_mul_unimodular _ hU₂, hasLoops_signedPerm_mul Z hP₂]
            rw [hMV_eq] at hMV_loop
            have h0 := loops_top_one_zero rfl rfl (by norm_num) hdiff_ne hMV_loop
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.cons_val] at h0
            omega
          intro hcol
          rw [← hMV_eq] at hcol
          have hcolZ : (sacgGraph Z).Colorable 3 :=
            (colorable_signedPerm_mul_iff Z hP₂ 3).mp
              ((colorable_mul_unimodular_iff (P₂ * Z) hU₂ 3).mp hcol)
          exact hnot3 ((colorable_signedPerm_mul_iff M hP₁ 3).mp
            (hcolZ.of_hom (sacgGraph_collapse34_hom (P₁ * M) hloopZ)))
        have hMV := case3v_mv_relations y31 y41 y32 hy31 hy41 hy32_1 hMV_not3
        have hlin_bd : 5 ≤ |2 * y32 - 1| := by
          rcases hy32_bd with h | h
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_nonneg (by omega)]; omega
        rcases hMV with hE1 | hE2 | hVv
        · have hfac : D = (y31 - y32) * (2 * y32 - 1) + 3 := by dsimp [D]; rw [hE1]; ring
          rcases hD_cases with h0 | h3 | hm3
          · have hprod : (y31 - y32) * (2 * y32 - 1) = -3 := by linarith
            exact mul_eq_pm_three_abs_lt hlin_bd (Or.inr hprod)
          · have hprod : (y31 - y32) * (2 * y32 - 1) = 0 := by linarith
            have hy_eq : y31 = y32 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
              (fun h ↦ by rw [h, abs_zero] at hlin_bd; omega))
            exact hfeq ⟨hy_eq, by linarith⟩
          · have hprod : (y31 - y32) * (2 * y32 - 1) = -6 := by linarith
            exact mul_eq_pm_six_of_zmod3 hy32 hy32_1 (Or.inr hprod)
        · have hfac : D = (y31 + y32 + 1) * (2 * y32 - 1) := by dsimp [D]; rw [hE2]; ring
          rcases hD_cases with h0 | h3 | hm3
          · rw [h0] at hfac
            have hy_eq : y31 + y32 + 1 = 0 := (mul_eq_zero.mp hfac.symm).resolve_right
              (fun h ↦ by rw [h, abs_zero] at hlin_bd; omega)
            exact hfneg ⟨by linarith, by linarith⟩
          · have hprod : (y31 + y32 + 1) * (2 * y32 - 1) = 3 := by linarith
            exact mul_eq_pm_three_abs_lt hlin_bd (Or.inl hprod)
          · have hprod : (y31 + y32 + 1) * (2 * y32 - 1) = -3 := by linarith
            exact mul_eq_pm_three_abs_lt hlin_bd (Or.inr hprod)
        · have hfac : D = (y31 - 1) * (2 * y32 - 1) - 3 := by dsimp [D]; rw [hVv]; ring
          rcases hD_cases with h0 | h3 | hm3
          · have hprod : (y31 - 1) * (2 * y32 - 1) = 3 := by linarith
            exact mul_eq_pm_three_abs_lt hlin_bd (Or.inl hprod)
          · have hprod : (y31 - 1) * (2 * y32 - 1) = 6 := by linarith
            exact mul_eq_pm_six_of_zmod3 hy32 hy32_1 (Or.inl hprod)
          · have hprod : (y31 - 1) * (2 * y32 - 1) = 0 := by linarith
            have hy_eq : y31 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
              (fun h ↦ by rw [h, abs_zero] at hlin_bd; omega))
            exact hne0 (by linarith)

/-- Case 3(v) of Theorem 1.2: if a $4 \times 2$ matrix with no zero rows, no
$3$-divisible row, and no $3$-divisible pair sum or difference collapses via `collapseMatrix34` to
exceptional case (v), then its SACG is $3$-colorable or the matrix lies in `IsTriTriangleFour`. -/
theorem thm_main_case3_v (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (hnopair : ¬ ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)
    {k : ℕ} {s : ℤ} (hk : 1 ≤ k) (hs : s = 1 ∨ s = -1)
    (hZ : collapseMatrix34 * M = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  have h00 : M 0 0 = 1 := by simpa using congrFun (congrFun hZ 0) 0
  have h01 : M 0 1 = 0 := by simpa using congrFun (congrFun hZ 0) 1
  have h10 : M 1 0 = 0 := by simpa using congrFun (congrFun hZ 1) 0
  have h11 : M 1 1 = -1 := by simpa using congrFun (congrFun hZ 1) 1
  have h230 : M 2 0 + M 3 0 = s * (3 * (k : ℤ)) := by
    simpa using congrFun (congrFun hZ 2) 0
  have h231 : M 2 1 + M 3 1 = 2 := by simpa using congrFun (congrFun hZ 2) 1
  have hne0 : M 2 0 + M 3 0 ≠ 0 := by rw [h230]; rcases hs with rfl | rfl <;> omega
  have h30Z : (M 3 0 : ZMod 3) = -(M 2 0 : ZMod 3) := by
    have hz : ((M 2 0 + M 3 0 : ℤ) : ZMod 3) = 0 := by
      rw [h230]; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
    push_cast at hz; exact eq_neg_of_add_eq_zero_right hz
  have hzmod : (M 2 1 : ZMod 3) = 1 ∧ ((M 2 0 : ZMod 3) = 1 ∨ (M 2 0 : ZMod 3) = 2) := by
    have hpairZ := @zmod3_pair_ne_zero M hnopair
    have hdivZ := zmod3_row_ne_zero hnodiv
    have h0Z : (M 0 0 : ZMod 3) = 1 ∧ (M 0 1 : ZMod 3) = 0 := by rw [h00, h01]; decide
    have h1Z : (M 1 0 : ZMod 3) = 0 ∧ (M 1 1 : ZMod 3) = 2 := by rw [h10, h11]; decide
    have h31Z : (M 3 1 : ZMod 3) = 2 - (M 2 1 : ZMod 3) := by
      have hz : ((M 2 1 + M 3 1 : ℤ) : ZMod 3) = 2 := by rw [h231]; decide
      push_cast at hz; exact eq_sub_of_add_eq' hz
    rcases zmod3_cases (M 2 0 : ZMod 3) with h20 | h20 | h20 <;>
      rcases zmod3_cases (M 2 1 : ZMod 3) with h21 | h21 | h21
    · exfalso; exact hdivZ 2 ⟨h20, h21⟩
    · exfalso; exact hpairZ 2 1 1 (by decide) (Or.inl rfl)
        ⟨by rw [h20, h1Z.1]; decide, by rw [h21, h1Z.2]; decide⟩
    · exfalso; exact hdivZ 3 ⟨by rw [h30Z, h20]; decide, by rw [h31Z, h21]; decide⟩
    · exfalso; exact hpairZ 2 0 (-1) (by decide) (Or.inr rfl)
        ⟨by rw [h20, h0Z.1]; decide, by rw [h21, h0Z.2]; decide⟩
    · exact ⟨h21, Or.inl h20⟩
    · exfalso; exact hpairZ 3 0 1 (by decide) (Or.inl rfl)
        ⟨by rw [h30Z, h20, h0Z.1]; decide, by rw [h31Z, h21, h0Z.2]; decide⟩
    · exfalso; exact hpairZ 2 0 1 (by decide) (Or.inl rfl)
        ⟨by rw [h20, h0Z.1]; decide, by rw [h21, h0Z.2]; decide⟩
    · exact ⟨h21, Or.inr h20⟩
    · exfalso; exact hpairZ 3 0 (-1) (by decide) (Or.inr rfl)
        ⟨by rw [h30Z, h20, h0Z.1]; decide, by rw [h31Z, h21, h0Z.2]; decide⟩
  have hM_eq :
      M = Matrix.of ![![1, 0], ![0, -1], ![M 2 0, M 2 1], ![M 3 0, 2 - M 2 1]] := by
    ext i j
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [h00, h01, h10, h11, show M 3 1 = 2 - M 2 1 by linarith]
  rcases hzmod.2 with h20_1 | h20_2
  · exact case3v_reduced M hrows (M 2 0) (M 3 0) (M 2 1) hM_eq h20_1
      (by rw [h30Z, h20_1]; decide) hzmod.1 hne0
  · let P := swapRowMatrix (2 : Fin 4) 3
    have hP := isSignedPermMatrix_swapRowMatrix (2 : Fin 4) 3
    refine lift_color3_or_tri_left hP ?_
    have hPM : P * M =
        Matrix.of ![![1, 0], ![0, -1], ![M 3 0, 2 - M 2 1], ![M 2 0, 2 - (2 - M 2 1)]] := by
      ext i j
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [P, swap23_4, h00, h01, h10, h11, show M 3 1 = 2 - M 2 1 by linarith]
    exact case3v_reduced (P * M) ((hasNoZeroRows_signedPerm_mul M hP).mpr hrows)
      (M 3 0) (M 2 0) (2 - M 2 1) hPM
      (by rw [h30Z, h20_2]; decide) h20_2 (by push_cast; rw [hzmod.1]; decide) (by omega)

/-! ### Part 2: Case 2(v) (`thm_main_case2_v`) -/

private theorem case2v_symm (M : Matrix (Fin 4) (Fin 2) ℤ)
    (y21 y22 y41 : ℤ)
    (hM : M = Matrix.of ![![1, 0], ![y21, y22], ![-y21, -1 - y22], ![y41, 2]]) :
    ∃ M' : Matrix (Fin 4) (Fin 2) ℤ,
      M' = Matrix.of ![![1, 0], ![y21, -1 - y22], ![-y21, y22], ![-y41, 2]] ∧
      (HasNoZeroRows M → HasNoZeroRows M') ∧
      (¬ HasLoops M → ¬ HasLoops M') ∧
      ((sacgGraph M').Colorable 3 ∨ IsTriTriangleFour M' →
        (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M) := by
  let P := negRowMatrix (0 : Fin 4) * swapRowMatrix 1 2
  have hP := (isSignedPermMatrix_negRowMatrix (0 : Fin 4)).mul
    (isSignedPermMatrix_swapRowMatrix (1 : Fin 4) 2)
  let U := negColMatrix (0 : Fin 2)
  have hU := isUnimodular_negColMatrix (0 : Fin 2)
  refine ⟨P * M * U, ?_, ?_, ?_, ?_⟩
  · ext i j
    dsimp [P, U]
    rw [mul_negColMatrix_apply, Matrix.mul_assoc, negRowMatrix_mul_apply,
      swapRowMatrix_mul_apply, hM]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [swap12_4]
  · intro hr
    have hPM := (hasNoZeroRows_signedPerm_mul M hP).mpr hr
    rw [hasNoZeroRows_iff] at hPM ⊢
    intro i; obtain ⟨j, hj⟩ := hPM i; refine ⟨j, ?_⟩
    rcases fin2_cases j with rfl | rfl <;> simpa [U] using hj
  · intro hnl
    rwa [hasLoops_mul_unimodular _ hU, hasLoops_signedPerm_mul M hP]
  · intro h
    exact lift_color3_or_tri_left hP (lift_color3_or_tri_right hU h)

private theorem case2v_y22_eq_one (M : Matrix (Fin 4) (Fin 2) ℤ)
    (y21 y41 : ℤ)
    (hM : M = Matrix.of ![![1, 0], ![y21, 1], ![-y21, -2], ![y41, 2]])
    (hy21 : (y21 : ZMod 3) = 1) (hy41_dvd : (3 : ℤ) ∣ y41) (hy41_ne : y41 ≠ 0) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  by_cases h13 : y21 = 1 ∧ y41 = 3
  · rcases h13 with ⟨rfl, rfl⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
    have hσ : σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 1 := by decide
    let ε : Fin 4 → ℤ := ![-1, -1, -1, 1]
    let P := signedPermMatrix σ ε
    have hP := isSignedPermMatrix_signedPermMatrix σ ε (fun i ↦ by fin_cases i <;> simp [ε])
    let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 0], ![1, 1]]
    have hU : IsUnimodular U := (isUnimodular_fin2_iff U).mpr (Or.inr (by simp [U]))
    refine triTriangle_colorable_three_or_four M hP hU
      (a := 0) (b := 2) (c := -2) (w := 1) one_ne_zero ?_
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, signedPermMatrix_mul_apply,
      signedPermMatrix_mul_apply, hM]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [U, ε, hσ, triTriangleMatrix_apply]
  · by_cases hy_m2 : y21 = -2
    · subst hy_m2
      refine Or.inl ?_
      rcases hy41_dvd with ⟨q, hq⟩
      refine colorable_three_of_rational_interval M ![2 / 3, 1 / 3, 1 / 2, 1 / 3]
        (fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num) fun j ↦ ?_
      rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;> simp only [hM,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val]
      · refine ⟨1 + q, ?_⟩
        have hqQ : (y41 : ℚ) = 3 * (q : ℚ) := by exact_mod_cast hq
        push_cast; rw [hqQ]; ring
      · exact ⟨0, by norm_num⟩
    · by_cases h16 : y21 = 1 ∧ y41 = 6
      · rcases h16 with ⟨rfl, rfl⟩
        refine Or.inl ?_
        refine colorable_three_of_rational_interval M ![1 / 3, 1 / 3, 2 / 3, 1 / 2]
          (fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num) fun j ↦ ?_
        rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;>
          [exact ⟨3, by simp [hM]; norm_num⟩; exact ⟨0, by simp [hM]; norm_num⟩]
      · by_cases hnear : y41 = 3 * y21 - 3 ∨ y41 = 3 * y21 ∨ y41 = 3 * y21 + 3
        · refine Or.inl ?_
          have hy21_ge4 : 4 ≤ |y21| := by
            by_contra! hlt
            rcases int_ne_one_of_zmod3_eq_one hy21 (fun h ↦ by
                subst h; rcases hnear with h | h | h
                · exact hy41_ne (by linarith)
                · exact h13 ⟨rfl, by linarith⟩
                · exact h16 ⟨rfl, by linarith⟩) with hle | hge
            · by_cases hm2 : y21 = -2
              · exact hy_m2 hm2
              · have hbd := int_bd_of_zmod3_eq_one hy21 (by omega) hm2
                rcases hbd with hle' | hge'
                · rw [abs_of_neg (by omega)] at hlt; omega
                · rw [abs_of_nonneg (by omega)] at hlt; omega
            · rw [abs_of_nonneg (by omega)] at hlt; omega
          let δ : ℤ := y41 - 3 * y21
          have hδ : y41 = 3 * y21 + δ := by dsimp [δ]; ring
          let off : ℚ := 1 / 2 + (y21 : ℚ) / 4 + (2 * (y21 : ℚ) + (δ : ℚ)) / 3
          let H : ℚ := 1 / 6 + |(y21 : ℚ)| / 12
          have hH_ge : (1 : ℚ) / 2 ≤ H := by
            have hyQ : (4 : ℚ) ≤ |(y21 : ℚ)| := by exact_mod_cast hy21_ge4
            dsimp [H]; linarith
          have hH_pos : 0 < H := by linarith
          have hH_ne : H ≠ 0 := ne_of_gt hH_pos
          let z : ℤ := -Int.floor (-(off - H))
          have hz_lo : off - H ≤ z := by
            have := Int.floor_le (-(off - H)); push_cast [z]; linarith
          have hz_hi : (z : ℚ) ≤ off + H := by
            have := Int.lt_floor_add_one (-(off - H)); push_cast [z]; linarith
          let t : ℚ := (z : ℚ) - off
          have ht_bd : |t| ≤ H := abs_le.mpr ⟨by linarith, by linarith⟩
          let sy : ℚ := if 0 ≤ y21 then 1 else -1
          have hsy_abs : |sy| = 1 := by dsimp [sy]; split_ifs <;> norm_num
          have hsy_mul : sy * (y21 : ℚ) = |(y21 : ℚ)| := by
            dsimp [sy]; split_ifs with h
            · rw [one_mul, abs_of_nonneg (by exact_mod_cast h)]
            · rw [neg_one_mul, abs_of_neg (by exact_mod_cast lt_of_not_ge h)]
          let ξ : ℚ := t / (6 * H)
          let η : ℚ := t * sy / (12 * H)
          have htH : |t / H| ≤ 1 := by
            rw [abs_div, abs_of_pos hH_pos]; exact (div_le_one hH_pos).mpr ht_bd
          have hξ_bd : |ξ| ≤ 1 / 6 := by
            rw [show ξ = (t / H) / 6 by dsimp [ξ]; field_simp, abs_div,
              abs_of_pos (by norm_num : (0 : ℚ) < 6)]
            linarith
          have hη_bd : |η| ≤ 1 / 12 := by
            rw [show η = (t / H) * sy / 12 by dsimp [η]; field_simp, abs_div, abs_mul,
              hsy_abs, mul_one, abs_of_pos (by norm_num : (0 : ℚ) < 12)]
            linarith
          have hξ_lr := abs_le.mp hξ_bd
          have hη_lr := abs_le.mp hη_bd
          have hcomb : ξ + (y21 : ℚ) * η = t := by
            have h1 : t / (6 * H) + (y21 : ℚ) * (t * sy / (12 * H)) =
                t * (1 / 6 + sy * (y21 : ℚ) / 12) / H := by field_simp
            dsimp [ξ, η]
            rw [h1, hsy_mul]; change t * H / H = t; exact mul_div_cancel_right₀ t hH_ne
          refine colorable_three_of_rational_interval M
            ![1 / 2 + ξ, 1 / 2 + 2 * η, 7 / 12 + η, 1 / 3]
            (fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp <;>
              [exact ⟨by linarith, by linarith⟩; exact ⟨by linarith, by linarith⟩;
               exact ⟨by linarith, by linarith⟩; norm_num]) fun j ↦ ?_
          rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;>
            simp only [hM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.cons_val]
          · refine ⟨z, ?_⟩
            have hy41Q : (y41 : ℚ) = 3 * (y21 : ℚ) + (δ : ℚ) := by exact_mod_cast hδ
            dsimp [t, off] at hcomb
            push_cast; rw [hy41Q]; linear_combination hcomb
          · exact ⟨0, by push_cast; ring⟩
        · refine Or.inl ?_
          let P₁ := negRowMatrix (3 : Fin 4)
          have hP₁ := isSignedPermMatrix_negRowMatrix (3 : Fin 4)
          let Z := collapseMatrix34 * (P₁ * M)
          let P₂ := negRowMatrix (1 : Fin 3)
          have hP₂ := isSignedPermMatrix_negRowMatrix (1 : Fin 3)
          let U₁ := negColMatrix (1 : Fin 2)
          have hU₁ := isUnimodular_negColMatrix (1 : Fin 2)
          let U₂ := addColMatrix (1 : Fin 2) 0 y21
          have hU₂ := isUnimodular_addColMatrix (by decide : (1 : Fin 2) ≠ 0) y21
          let Z' := P₂ * Z * U₁ * U₂
          have hZ' : Z' = Matrix.of ![![1, 0], ![0, 1], ![3 * y21 - y41, 4]] := by
            have hne : (1 : Fin 2) ≠ 0 := by decide
            ext i j
            dsimp [Z', P₂, U₁, U₂]
            rw [mul_addColMatrix_apply _ hne, mul_negColMatrix_apply, mul_negColMatrix_apply,
              negRowMatrix_mul_apply, negRowMatrix_mul_apply]
            (rcases fin3_cases i with rfl | rfl | rfl <;>
              rcases fin2_cases j with rfl | rfl <;> simp [Z, P₁, hM])
            ring
          have hnoloopZ' : ¬ HasLoops Z' := fun hloop ↦ by
            rw [hZ'] at hloop
            have h0 := loops_top_one_zero rfl rfl (by norm_num) (by norm_num) hloop
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.cons_val] at h0
            exact hnear (Or.inr (Or.inl (by linarith)))
          have hnoloopZ : ¬ HasLoops Z := by
            rwa [hasLoops_mul_unimodular _ hU₂, hasLoops_mul_unimodular _ hU₁,
              hasLoops_signedPerm_mul Z hP₂] at hnoloopZ'
          have hMHNF : IsModifiedHNF Z' := by
            refine ⟨(hasNoZeroRows_iff Z').mpr fun i ↦ ?_,
              (hasNoZeroCols_iff Z').mpr fun j ↦ ?_, by rw [hZ']; norm_num,
              by rw [hZ']; rfl, Or.inr ?_, by rw [hZ']; norm_num,
              by rw [hZ']; norm_num, by rw [hZ']; norm_num⟩
            · rcases fin3_cases i with rfl | rfl | rfl <;>
                [exact ⟨0, by rw [hZ']; norm_num⟩; exact ⟨1, by rw [hZ']; norm_num⟩;
                 exact ⟨1, by rw [hZ']; norm_num⟩]
            · rcases fin2_cases j with rfl | rfl <;>
                [exact ⟨0, by rw [hZ']; norm_num⟩; exact ⟨1, by rw [hZ']; norm_num⟩]
            · have h11 : Z' 1 1 = 1 := by rw [hZ']; rfl
              have h21 : Z' 2 1 = 4 := by rw [hZ']; rfl
              rw [h11, h21]; decide
          have hnotExc : ¬ IsExceptionalMHNF Z' := by
            rw [isExceptionalMHNF_iff]
            rintro (⟨k', s', hk', hs', heq⟩ | ⟨k', s', hk', hs', heq⟩ | ⟨k', hk', heq⟩ |
                ⟨k', hk', heq⟩ | ⟨k', s', hk', hs', heq⟩ | ⟨k', a', hk', _, _, heq⟩)
            · have h21 : 4 = 1 + 3 * (k' : ℤ) := by
                simpa [hZ'] using congrFun (congrFun heq 2) 1
              have hk1 : k' = 1 := by omega
              have h20 : 3 * y21 - y41 = s' * (3 * (k' : ℤ)) := by
                simpa [hZ'] using congrFun (congrFun heq 2) 0
              rw [hk1] at h20; norm_num at h20
              rcases hs' with rfl | rfl
              · exact hnear (Or.inl (by linarith))
              · exact hnear (Or.inr (Or.inr (by linarith)))
            · have h11 : (1 : ℤ) = -1 := by simpa [hZ'] using congrFun (congrFun heq 1) 1
              norm_num at h11
            · have h10 : (0 : ℤ) = -1 := by simpa [hZ'] using congrFun (congrFun heq 1) 0
              norm_num at h10
            · have h10 : (0 : ℤ) = -1 := by simpa [hZ'] using congrFun (congrFun heq 1) 0
              norm_num at h10
            · have h11 : (1 : ℤ) = -1 := by simpa [hZ'] using congrFun (congrFun heq 1) 1
              norm_num at h11
            · have h10 : (0 : ℤ) = -1 := by simpa [hZ'] using congrFun (congrFun heq 1) 0
              norm_num at h10
          have hcolZ' :=
            colorable_three_of_isModifiedHNF_nonexceptional Z' hMHNF hnoloopZ' hnotExc
          have hcolZ : (sacgGraph Z).Colorable 3 :=
            (colorable_signedPerm_mul_iff Z hP₂ 3).mp
              ((colorable_mul_unimodular_iff (P₂ * Z) hU₁ 3).mp
                ((colorable_mul_unimodular_iff (P₂ * Z * U₁) hU₂ 3).mp hcolZ'))
          exact (colorable_signedPerm_mul_iff M hP₁ 3).mp
            (hcolZ.of_hom (sacgGraph_collapse34_hom (P₁ * M) hnoloopZ))

private theorem case2v_subcase_eq (M : Matrix (Fin 4) (Fin 2) ℤ)
    (y21 : ℤ) (hM : M = Matrix.of ![![1, 0], ![y21, y21], ![-y21, -1 - y21], ![3, 2]])
    (hy21 : 2 ≤ |y21|) :
    (sacgGraph M).Colorable 3 := by
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3
  have hσ₀ : σ₀ 0 = 0 ∧ σ₀ 1 = 3 ∧ σ₀ 2 = 1 ∧ σ₀ 3 = 2 := by decide
  let ε₀ : Fin 4 → ℤ := ![1, 1, 1, 1]
  let P₀ := signedPermMatrix σ₀ ε₀
  have hP₀ := isSignedPermMatrix_signedPermMatrix σ₀ ε₀ (fun i ↦ by fin_cases i <;> simp [ε₀])
  let Z := collapseMatrix12 * (P₀ * M)
  have hZ : Z = Matrix.of ![![4, 2], ![y21, y21], ![-y21, -1 - y21]] := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [Z, P₀, signedPermMatrix_mul_apply, hσ₀, ε₀, hM]
  have hnoloopZ : ¬ HasLoops Z :=
    noloop3_of_even_row0 (k₁ := 1) (k₂ := 2) (δ := 1) (by decide) (by decide) (by decide) hy21
      (by rw [hZ]; rfl) (by rw [hZ]; simp) (by rw [hZ]; norm_num)
  let P₁ : Matrix (Fin 3) (Fin 3) ℤ :=
    (if 0 < y21 then negRowMatrix 1 else negRowMatrix 1 * negRowMatrix 0) * swapRowMatrix 0 1
  have hP₁ : IsSignedPermMatrix P₁ := by
    dsimp [P₁]; split_ifs
    · exact (isSignedPermMatrix_negRowMatrix 1).mul (isSignedPermMatrix_swapRowMatrix 0 1)
    · exact ((isSignedPermMatrix_negRowMatrix 1).mul (isSignedPermMatrix_negRowMatrix 0)).mul
        (isSignedPermMatrix_swapRowMatrix 0 1)
  let U₁ := addColMatrix (0 : Fin 2) 1 (-1)
  have hU₁ : IsUnimodular U₁ := isUnimodular_addColMatrix (by decide : (0 : Fin 2) ≠ 1) (-1)
  let Z' := P₁ * Z * U₁
  have hZ' : Z' = Matrix.of ![![|y21|, 0], ![-4, 2], ![-y21, -1]] := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    ext i j
    dsimp [Z', P₁, U₁]
    split_ifs with hpos
    · rw [mul_addColMatrix_apply _ hne, Matrix.mul_assoc, negRowMatrix_mul_apply,
        negRowMatrix_mul_apply, swapRowMatrix_mul_apply, swapRowMatrix_mul_apply, hZ]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [swap01_3, abs_of_pos hpos]
    · rw [mul_addColMatrix_apply _ hne, Matrix.mul_assoc, Matrix.mul_assoc,
        negRowMatrix_mul_apply, negRowMatrix_mul_apply, negRowMatrix_mul_apply,
        negRowMatrix_mul_apply, swapRowMatrix_mul_apply, swapRowMatrix_mul_apply, hZ]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [swap01_3, abs_of_nonpos (le_of_not_gt hpos)]
  have hcol' : (sacgGraph Z').Colorable 3 := by
    refine color3_of_prepared3 Z' ?_ ?_ ?_ (by rw [hZ']; exact hy21) (by rw [hZ']; rfl) ?_
    · rw [hasNoZeroRows_iff]; intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · exact ⟨0, fun h0 ↦ by rw [hZ'] at h0; change |y21| = 0 at h0; linarith⟩
      · exact ⟨0, by rw [hZ']; simp⟩
      · exact ⟨1, by rw [hZ']; simp⟩
    · rw [hasNoZeroCols_iff]; intro j
      rcases fin2_cases j with rfl | rfl <;> exact ⟨1, by rw [hZ']; simp⟩
    · simpa [Z', hasLoops_mul_unimodular _ hU₁, hasLoops_signedPerm_mul Z hP₁] using hnoloopZ
    · have h11 : Z' 1 1 = 2 := by rw [hZ']; rfl
      have h21 : Z' 2 1 = -1 := by rw [hZ']; rfl
      rw [h11, h21]; decide
  have hcolZ : (sacgGraph Z).Colorable 3 :=
    (colorable_signedPerm_mul_iff Z hP₁ 3).mp
      ((colorable_mul_unimodular_iff (P₁ * Z) hU₁ 3).mp hcol')
  exact (colorable_signedPerm_mul_iff M hP₀ 3).mp
    (hcolZ.of_hom (sacgGraph_collapse12_hom (P₀ * M) hnoloopZ))

private theorem case2v_reduced (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M)
    (y21 y22 y41 : ℤ)
    (hM : M = Matrix.of ![![1, 0], ![y21, y22], ![-y21, -1 - y22], ![y41, 2]])
    (hy21 : (y21 : ZMod 3) = 1) (hy22 : (y22 : ZMod 3) = 1)
    (hy41_dvd : (3 : ℤ) ∣ y41) (hy41_ne : y41 ≠ 0) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  by_cases hy22_1 : y22 = 1
  · exact case2v_y22_eq_one M y21 y41 (by rw [hM, hy22_1]; norm_num)
      hy21 hy41_dvd hy41_ne
  · by_cases hy22_m2 : y22 = -2
    · obtain ⟨M', hM', _, _, hlift⟩ := case2v_symm M y21 y22 y41 hM
      refine hlift (case2v_y22_eq_one M' y21 (-y41) ?_ hy21
        (dvd_neg.mpr hy41_dvd) (neg_ne_zero.mpr hy41_ne))
      rw [hM', hy22_m2]; norm_num
    · have hy22_bd : y22 ≤ -5 ∨ 4 ≤ y22 := int_bd_of_zmod3_eq_one hy22 hy22_1 hy22_m2
      have hy22_abs : 2 ≤ |y22| := abs_ge_two_of_zmod3_eq_one hy22 hy22_1
      by_cases hfeq : y22 = y21 ∧ y41 = 3
      · rcases hfeq with ⟨hy_eq, hy41_eq⟩
        exact Or.inl (case2v_subcase_eq M y21
          (by rw [hM, hy_eq, hy41_eq]) (by rw [← hy_eq]; exact hy22_abs))
      · by_cases hfneg : y22 = -1 - y21 ∧ y41 = -3
        · rcases hfneg with ⟨hy_eq, hy41_eq⟩
          obtain ⟨M', hM', _, _, hlift⟩ := case2v_symm M y21 y22 y41 hM
          have hy_abs : 2 ≤ |y21| := by
            have h1 : y21 = -1 - y22 := by omega
            rw [h1]; rcases hy22_bd with h | h
            · rw [abs_of_nonneg (by omega)]; omega
            · rw [abs_of_neg (by omega)]; omega
          refine hlift (Or.inl (case2v_subcase_eq M' y21 ?_ hy_abs))
          rw [hM', hy41_eq, hy_eq, show -1 - (-1 - y21) = y21 by ring]; norm_num
        · refine Or.inl ?_
          by_contra hnot3
          let DA : ℤ := -3 * y21 + y41 * (y22 + 1)
          let DB : ℤ := 3 * y21 - y41 * y22
          have hDA : DA = 0 ∨ DA = 3 ∨ DA = -3 := by
            let σA : Equiv.Perm (Fin 4) := Equiv.swap 1 2
            have hσA : σA 0 = 0 ∧ σA 1 = 2 ∧ σA 2 = 1 ∧ σA 3 = 3 := swap12_4
            let εA : Fin 4 → ℤ := ![1, -1, 1, -1]
            let P₁ := signedPermMatrix σA εA
            have hP₁ := isSignedPermMatrix_signedPermMatrix σA εA
              (fun i ↦ by fin_cases i <;> simp [εA])
            let Z := collapseMatrix34 * (P₁ * M)
            let P₂ := swapRowMatrix (1 : Fin 3) 2
            have hP₂ := isSignedPermMatrix_swapRowMatrix (1 : Fin 3) 2
            let CA := P₂ * Z
            have hCA : CA = Matrix.of ![![1, 0], ![y21 - y41, y22 - 2], ![y21, y22 + 1]] := by
              ext i j
              rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
                simp [CA, P₂, Z, P₁, swap12_3, signedPermMatrix_mul_apply, hσA, εA, hM] <;> ring
            have hCA0 : ∀ j : Fin 2, CA 0 j = M 0 j := fun j ↦ by
              dsimp [CA, P₂, Z, P₁]
              rw [swapRowMatrix_mul_apply, swap12_3.1, collapseMatrix34_mul_row0,
                signedPermMatrix_mul_apply, hσA.1]
              simp [εA]
            have hrow0 : ∃ j : Fin 2, CA 0 j ≠ 0 := by
              obtain ⟨j, hj⟩ := (hasNoZeroRows_iff M).mp hrows 0
              exact ⟨j, by simpa [hCA0 j] using hj⟩
            have hdet_DA : -(CA 1 0 * CA 2 1 - CA 1 1 * CA 2 0) = DA := by
              rw [hCA]; dsimp [DA]; simp; ring
            have hneg_cases := det_mem_zero_pm3 CA hrow0 (by rw [hCA]; rfl) (by rw [hCA]; rfl)
              (by rw [hCA]; simp; omega) (by rw [hCA]; simp; omega) ?_ ?_ ?_ ?_ fun hloop hc ↦ ?_
            · rw [← hdet_DA]
              rcases hneg_cases with h | h | h
              · exact Or.inl (by linarith)
              · exact Or.inr (Or.inr (by linarith))
              · exact Or.inr (Or.inl (by linarith))
            · rw [hCA]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
                Matrix.cons_val_fin_one]
              rw [dvd3_iff_zmod3]; push_cast; rw [hy22]; decide
            · rw [hCA]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
                Matrix.cons_val_fin_one, Matrix.cons_val]
              rw [show (y22 + 1) - (y22 - 2) = 3 by ring]; norm_num
            · rw [hCA]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
                Matrix.cons_val_fin_one, Matrix.cons_val]
              exact not_abs_eq_pair (by rintro ⟨h1 | h1, h2 | h2⟩ <;> omega)
            · rw [hCA]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
                Matrix.cons_val_fin_one, Matrix.cons_val]
              exact not_abs_eq_pair21 (by rintro ⟨h1 | h1, h2 | h2⟩ <;> omega)
            · have hloopZ : ¬ HasLoops Z := by rwa [← hasLoops_signedPerm_mul Z hP₂]
              exact hnot3 ((colorable_signedPerm_mul_iff M hP₁ 3).mp
                (((colorable_signedPerm_mul_iff Z hP₂ 3).mp hc).of_hom
                  (sacgGraph_collapse34_hom (P₁ * M) hloopZ)))
          have hDB : DB = 0 ∨ DB = 3 ∨ DB = -3 := by
            let P₁ := negRowMatrix (1 : Fin 4) * negRowMatrix 3
            have hP₁ := (isSignedPermMatrix_negRowMatrix (1 : Fin 4)).mul
              (isSignedPermMatrix_negRowMatrix (3 : Fin 4))
            let CB := collapseMatrix34 * (P₁ * M)
            have hCB : CB = Matrix.of ![![1, 0], ![-y21, -y22], ![-y21 - y41, -y22 - 3]] := by
              ext i j
              rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
                simp [CB, P₁, Matrix.mul_assoc, hM] <;> ring
            have hdet_DB : CB 1 0 * CB 2 1 - CB 1 1 * CB 2 0 = DB := by
              rw [hCB]; dsimp [DB]; simp; ring
            rw [← hdet_DB]
            refine det_mem_zero_pm3 CB ⟨0, by rw [hCB]; norm_num⟩
              (by rw [hCB]; rfl) (by rw [hCB]; rfl)
              (by rw [hCB]; simp; omega) (by rw [hCB]; simp; omega) ?_ ?_ ?_ ?_ fun hloop hc ↦ ?_
            · rw [hCB]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
                Matrix.cons_val_fin_one]
              rw [dvd3_iff_zmod3]; push_cast; rw [hy22]; decide
            · rw [hCB]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
                Matrix.cons_val_fin_one, Matrix.cons_val]
              rw [show (-y22 - 3) - (-y22) = -3 by ring]; norm_num
            · rw [hCB]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
                Matrix.cons_val_fin_one, Matrix.cons_val]
              exact not_abs_eq_pair (by rintro ⟨h1 | h1, h2 | h2⟩ <;> omega)
            · rw [hCB]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
                Matrix.cons_val_fin_one, Matrix.cons_val]
              exact not_abs_eq_pair21 (by rintro ⟨h1 | h1, h2 | h2⟩ <;> omega)
            · exact hnot3 ((colorable_signedPerm_mul_iff M hP₁ 3).mp
                (hc.of_hom (sacgGraph_collapse34_hom (P₁ * M) hloop)))
          have hsum_AB : DA + DB = y41 := by dsimp [DA, DB]; ring
          have h3y21 : 3 * y21 = DB + y41 * y22 := by dsimp [DB]; ring
          rcases hDA with hA | hA | hA <;> rcases hDB with hB | hB | hB
          · exact hy41_ne (by linarith)
          · have hy41_eq : y41 = 3 := by linarith
            rw [hy41_eq, hB] at h3y21
            have hy_eq : y21 = y22 + 1 := by linarith
            have hz := congrArg (Int.cast (R := ZMod 3)) hy_eq
            push_cast at hz; rw [hy21, hy22] at hz; exact absurd hz (by decide)
          · have hy41_eq : y41 = -3 := by linarith
            rw [hy41_eq, hB] at h3y21
            exact hfneg ⟨by linarith, hy41_eq⟩
          · have hy41_eq : y41 = 3 := by linarith
            rw [hy41_eq, hB] at h3y21
            exact hfeq ⟨by linarith, hy41_eq⟩
          · have hy41_eq : y41 = 6 := by linarith
            rw [hy41_eq, hB] at h3y21
            have hy_eq : y21 = 2 * y22 + 1 := by linarith
            have hz := congrArg (Int.cast (R := ZMod 3)) hy_eq
            push_cast at hz; rw [hy21, hy22] at hz; exact absurd hz (by decide)
          · exact hy41_ne (by linarith)
          · have hy41_eq : y41 = -3 := by linarith
            rw [hy41_eq, hB] at h3y21
            have hy_eq : y21 = -y22 := by linarith
            have hz := congrArg (Int.cast (R := ZMod 3)) hy_eq
            push_cast at hz; rw [hy21, hy22] at hz; exact absurd hz (by decide)
          · exact hy41_ne (by linarith)
          · have hy41_eq : y41 = -6 := by linarith
            rw [hy41_eq, hB] at h3y21
            have hy_eq : y21 = -2 * y22 - 1 := by linarith
            have hz := congrArg (Int.cast (R := ZMod 3)) hy_eq
            push_cast at hz; rw [hy21, hy22] at hz; exact absurd hz (by decide)

/-- Case 2(v) of Theorem 1.2: if a $4 \times 2$ matrix with no zero rows, no $3$-divisible row,
and no $3$-divisible pair sum or difference collapses via `collapseMatrix23` to exceptional case
(v), then its SACG is $3$-colorable or the matrix lies in `IsTriTriangleFour`. -/
theorem thm_main_case2_v (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (hnopair : ¬ ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)
    {k : ℕ} {s : ℤ} (hk : 1 ≤ k) (hs : s = 1 ∨ s = -1)
    (hZ : collapseMatrix23 * M = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  have h00 : M 0 0 = 1 := by simpa using congrFun (congrFun hZ 0) 0
  have h01 : M 0 1 = 0 := by simpa using congrFun (congrFun hZ 0) 1
  have h120 : M 1 0 + M 2 0 = 0 := by simpa using congrFun (congrFun hZ 1) 0
  have h121 : M 1 1 + M 2 1 = -1 := by simpa using congrFun (congrFun hZ 1) 1
  have h30 : M 3 0 = s * (3 * (k : ℤ)) := by simpa using congrFun (congrFun hZ 2) 0
  have h31 : M 3 1 = 2 := by simpa using congrFun (congrFun hZ 2) 1
  have hy41_dvd : (3 : ℤ) ∣ M 3 0 := by
    rw [h30]; exact dvd_mul_of_dvd_right (dvd_mul_right 3 _) s
  have hy41_ne : M 3 0 ≠ 0 := by rw [h30]; rcases hs with rfl | rfl <;> omega
  have h20Z : (M 2 0 : ZMod 3) = -(M 1 0 : ZMod 3) := by
    have hz : ((M 1 0 + M 2 0 : ℤ) : ZMod 3) = 0 := by rw [h120]; rfl
    push_cast at hz; exact eq_neg_of_add_eq_zero_right hz
  have hzmod : (M 1 1 : ZMod 3) = 1 ∧ ((M 1 0 : ZMod 3) = 1 ∨ (M 1 0 : ZMod 3) = 2) := by
    have hpairZ := zmod3_pair_ne_zero hnopair
    have hdivZ := zmod3_row_ne_zero hnodiv
    have h0Z : (M 0 0 : ZMod 3) = 1 ∧ (M 0 1 : ZMod 3) = 0 := by rw [h00, h01]; decide
    have h3Z : (M 3 0 : ZMod 3) = 0 ∧ (M 3 1 : ZMod 3) = 2 :=
      ⟨(dvd3_iff_zmod3 _).mp hy41_dvd, by rw [h31]; decide⟩
    have h21Z : (M 2 1 : ZMod 3) = 2 - (M 1 1 : ZMod 3) := by
      have hz : ((M 1 1 + M 2 1 : ℤ) : ZMod 3) = 2 := by rw [h121]; decide
      push_cast at hz; exact eq_sub_of_add_eq' hz
    rcases zmod3_cases (M 1 0 : ZMod 3) with h10 | h10 | h10 <;>
      rcases zmod3_cases (M 1 1 : ZMod 3) with h11 | h11 | h11
    · exfalso; exact hdivZ 1 ⟨h10, h11⟩
    · exfalso; exact hpairZ 1 3 1 (by decide) (Or.inl rfl)
        ⟨by rw [h10, h3Z.1]; decide, by rw [h11, h3Z.2]; decide⟩
    · exfalso; exact hpairZ 1 3 (-1) (by decide) (Or.inr rfl)
        ⟨by rw [h10, h3Z.1]; decide, by rw [h11, h3Z.2]; decide⟩
    · exfalso; exact hpairZ 1 0 (-1) (by decide) (Or.inr rfl)
        ⟨by rw [h10, h0Z.1]; decide, by rw [h11, h0Z.2]; decide⟩
    · exact ⟨h11, Or.inl h10⟩
    · exfalso; exact hpairZ 2 0 1 (by decide) (Or.inl rfl)
        ⟨by rw [h20Z, h10, h0Z.1]; decide, by rw [h21Z, h11, h0Z.2]; decide⟩
    · exfalso; exact hpairZ 1 0 1 (by decide) (Or.inl rfl)
        ⟨by rw [h10, h0Z.1]; decide, by rw [h11, h0Z.2]; decide⟩
    · exact ⟨h11, Or.inr h10⟩
    · exfalso; exact hpairZ 2 0 (-1) (by decide) (Or.inr rfl)
        ⟨by rw [h20Z, h10, h0Z.1]; decide, by rw [h21Z, h11, h0Z.2]; decide⟩
  have hM_eq :
      M = Matrix.of ![![1, 0], ![M 1 0, M 1 1], ![-M 1 0, -1 - M 1 1], ![M 3 0, 2]] := by
    ext i j
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [h00, h01, h31, show M 2 0 = -M 1 0 by linarith,
        show M 2 1 = -1 - M 1 1 by linarith]
  rcases hzmod.2 with h10_1 | h10_2
  · exact case2v_reduced M hrows (M 1 0) (M 1 1) (M 3 0) hM_eq h10_1 hzmod.1
      hy41_dvd hy41_ne
  · let P := swapRowMatrix (1 : Fin 4) 2
    have hP := isSignedPermMatrix_swapRowMatrix (1 : Fin 4) 2
    refine lift_color3_or_tri_left hP ?_
    have hPM : P * M = Matrix.of
        ![![1, 0], ![-M 1 0, -1 - M 1 1], ![-(-M 1 0), -1 - (-1 - M 1 1)], ![M 3 0, 2]] := by
      ext i j
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [P, swap12_4, h00, h01, h31, show M 2 0 = -M 1 0 by linarith,
          show M 2 1 = -1 - M 1 1 by linarith]
    exact case2v_reduced (P * M) ((hasNoZeroRows_signedPerm_mul M hP).mpr hrows)
      (-M 1 0) (-1 - M 1 1) (M 3 0) hPM
      (by push_cast; rw [h10_2]; decide) (by push_cast; rw [hzmod.1]; decide) hy41_dvd hy41_ne

end Papers.arxiv_2511_10813
