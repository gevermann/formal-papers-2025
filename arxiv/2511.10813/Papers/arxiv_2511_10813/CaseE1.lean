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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case $e_1$ of Theorem 1.2

Formalization of the Case $e_1$ reduction for `arXiv:2511.10813` (*Four plane unit vectors
generate a $3$-colorable graph*) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `thm_main_case_e1`: if a $4 \times 2$ integer matrix with no $3$-divisible row and no
  $3$-divisible pair sum or difference collapses (via rows $3$ and $4$) to a $3 \times 2$ matrix
  with first column $e_1$ satisfying the modified HNF congruence condition, then its SACG is
  $3$-colorable or the matrix lies in `IsTriTriangleFour`.
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-! ### Elementary Helpers and Transformation Lifts -/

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

private theorem mat42_eq_canonical (M : Matrix (Fin 4) (Fin 2) ℤ)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0)
    (hsum0 : M 2 0 + M 3 0 = 0) :
    M = Matrix.of ![![1, 0], ![0, M 1 1], ![M 2 0, M 2 1], ![-M 2 0, M 3 1]] := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [h00, h01, h10, show M 3 0 = -M 2 0 by linarith]

private theorem swap_cd_canonical (b y31 c d : ℤ) :
    (negRowMatrix 0 * swapRowMatrix 2 3) *
        Matrix.of ![![1, 0], ![0, b], ![y31, c], ![-y31, d]] * negColMatrix 0 =
      Matrix.of ![![1, 0], ![0, b], ![y31, d], ![-y31, c]] := by
  have hsw : Equiv.swap (2 : Fin 4) 3 0 = 0 ∧ Equiv.swap (2 : Fin 4) 3 1 = 1 ∧
      Equiv.swap (2 : Fin 4) 3 2 = 3 ∧ Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  ext i j
  rw [mul_negColMatrix_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [Matrix.mul_assoc, negRowMatrix_mul_apply, swapRowMatrix_mul_apply, hsw]

private theorem hasNoZeroRows_of_three_two (M : Matrix (Fin 3) (Fin 2) ℤ)
    (h0 : ∃ j : Fin 2, M 0 j ≠ 0) (h1 : ∃ j : Fin 2, M 1 j ≠ 0)
    (h2 : ∃ j : Fin 2, M 2 j ≠ 0) : HasNoZeroRows M := by
  rw [hasNoZeroRows_iff]
  intro i
  rcases fin3_cases i with rfl | rfl | rfl <;> assumption

private theorem hasNoZeroCols_of_three_two (M : Matrix (Fin 3) (Fin 2) ℤ)
    (h0 : ∃ i : Fin 3, M i 0 ≠ 0) (h1 : ∃ i : Fin 3, M i 1 ≠ 0) : HasNoZeroCols M := by
  rw [hasNoZeroCols_iff]
  intro j
  rcases fin2_cases j with rfl | rfl <;> assumption

/-! ### Case $|b| \ge 2$ via Collapse and Modified HNF -/

private theorem case_e1_abs_b_ge2 (b y31 c d : ℤ) (hb2 : 2 ≤ |b|)
    (hy_pos : 1 ≤ y31) (hy_nz : (y31 : ZMod 3) ≠ 0) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, b], ![y31, c], ![-y31, d]])).Colorable 3 := by
  let M : Matrix (Fin 4) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, b], ![y31, c], ![-y31, d]]
  let N₃ : Matrix (Fin 4) (Fin 2) ℤ := negRowMatrix 3 * M
  let Z_E : Matrix (Fin 3) (Fin 2) ℤ := collapseMatrix34 * N₃
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hb2
  have hZE : Z_E = Matrix.of ![![1, 0], ![0, b], ![2 * y31, c - d]] := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [Z_E, N₃, M] <;> ring
  have hnoloopZE : ¬ HasLoops Z_E := by
    rw [hZE, hasLoops_iff]
    rintro ⟨i, u, hu⟩
    have hr0 : u 0 = if 0 = i then 1 else 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using congrFun hu 0
    have hr1 : b * u 1 = if 1 = i then 1 else 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using congrFun hu 1
    have hr2 : 2 * y31 * u 0 + (c - d) * u 1 = if 2 = i then 1 else 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using congrFun hu 2
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] at hr0 hr1 hr2
    · have hu1 : u 1 = 0 := (mul_eq_zero.mp hr1).resolve_left hb_ne
      rw [hr0, hu1] at hr2
      omega
    · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hr1 with ⟨hb1, _⟩ | ⟨hb1, _⟩ <;>
        [rw [hb1] at hb2; rw [hb1] at hb2] <;> norm_num at hb2
    · have hu1 : u 1 = 0 := (mul_eq_zero.mp hr1).resolve_left hb_ne
      rw [hr0, hu1] at hr2
      norm_num at hr2
  let s : ℤ := if 0 ≤ b then 1 else -1
  have hsb : s * b = |b| := by
    dsimp [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  let ε : ℤ := if (y31 : ZMod 3) = 2 then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
  let P₀₁ : Matrix (Fin 3) (Fin 3) ℤ := if ε = 1 then 1 else negRowMatrix 2
  have hP₀₁ : IsSignedPermMatrix P₀₁ := by
    dsimp [P₀₁]; split_ifs
    · exact isSignedPermMatrix_one 3
    · exact isSignedPermMatrix_negRowMatrix 2
  let P₀ : Matrix (Fin 3) (Fin 3) ℤ := P₀₁ * swapRowMatrix 0 1
  let U₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    permColMatrix (Equiv.swap 0 1) * (if 0 ≤ b then 1 else negColMatrix 0)
  have hP₀ : IsSignedPermMatrix P₀ := hP₀₁.mul (isSignedPermMatrix_swapRowMatrix 0 1)
  have hU₀ : IsUnimodular U₀ :=
    (isUnimodular_permColMatrix _).mul (by
      split_ifs <;> [exact isUnimodular_one 2; exact isUnimodular_negColMatrix 0])
  let W : Matrix (Fin 3) (Fin 2) ℤ := P₀ * Z_E * U₀
  have hW : W = Matrix.of ![![|b|, 0], ![0, 1], ![ε * (s * (c - d)), ε * (2 * y31)]] := by
    have hsw01 : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧
        Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    have hsw2 : Equiv.swap (0 : Fin 2) 1 0 = 1 ∧ Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
    have hZU : Z_E * U₀ = Matrix.of ![![0, 1], ![|b|, 0], ![s * (c - d), 2 * y31]] := by
      ext r k
      dsimp [U₀]
      rw [← Matrix.mul_assoc, hZE]
      by_cases hnn : 0 ≤ b <;> simp only [hnn, ↓reduceIte, Matrix.mul_one,
        mul_negColMatrix_apply, mul_permColMatrix_apply]
      · rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;>
          simp [s, hnn, hsw2, abs_of_nonneg hnn]
      · have hlt := lt_of_not_ge hnn
        rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;>
          simp [s, hnn, hsw2, abs_of_neg hlt]
    ext i j
    dsimp [W]
    rw [Matrix.mul_assoc P₀ Z_E U₀, hZU]
    dsimp [P₀, P₀₁]
    rcases hε with h1 | h1
    · simp only [h1, ↓reduceIte, Matrix.one_mul]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [swapRowMatrix_mul_apply, hsw01]
    · simp only [h1, Matrix.mul_assoc]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [swapRowMatrix_mul_apply, hsw01]
  have hWrows : HasNoZeroRows W := by
    rw [hW]
    exact hasNoZeroRows_of_three_two _
      ⟨0, by change |b| ≠ 0; omega⟩ ⟨1, by change (1 : ℤ) ≠ 0; omega⟩
      ⟨1, by change ε * (2 * y31) ≠ 0; rcases hε with h1 | h1 <;> rw [h1] <;> omega⟩
  have hWcols : HasNoZeroCols W := by
    rw [hW]
    exact hasNoZeroCols_of_three_two _
      ⟨0, by change |b| ≠ 0; omega⟩ ⟨1, by change (1 : ℤ) ≠ 0; omega⟩
  have hW00 : 0 < W 0 0 := by rw [hW]; change 0 < |b|; omega
  have hW01 : W 0 1 = 0 := by rw [hW]; rfl
  have hWmod : W 1 1 ≡ W 2 1 [ZMOD 3] := by
    rw [hW]
    change ((1 : ℤ) ≡ ε * (2 * y31) [ZMOD ((3 : ℕ) : ℤ)])
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rcases zmod3_cases (y31 : ZMod 3) with hy | hy | hy
    · exact absurd hy hy_nz
    · have hne2 : (y31 : ZMod 3) ≠ 2 := by rw [hy]; decide
      have hε' : ε = -1 := by dsimp [ε]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2]
      rw [hε']
      push_cast
      rw [hy]
      decide
    · have hε' : ε = 1 := by dsimp [ε]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      rw [hε']
      push_cast
      rw [hy]
      decide
  obtain ⟨P₁, U₁, hP₁, hU₁, _, _, _, hMHNF, hM'00, _⟩ :=
    exists_modifiedHNF_of_prepared W hWrows hWcols hW00 hW01 (Or.inr hWmod)
  let M' : Matrix (Fin 3) (Fin 2) ℤ := P₁ * W * U₁
  have hnoloop' : ¬ HasLoops M' := by
    simpa [M', W, hasLoops_mul_unimodular _ hU₁, hasLoops_signedPerm_mul _ hP₁,
      hasLoops_mul_unimodular _ hU₀, hasLoops_signedPerm_mul _ hP₀] using hnoloopZE
  have hM'ge2 : 2 ≤ M' 0 0 := by
    change 2 ≤ (P₁ * W * U₁) 0 0
    rw [hM'00, hW]
    simpa using hb2
  have hne' : ¬ IsExceptionalMHNF M' := by
    rw [isExceptionalMHNF_iff]
    rintro (⟨k, s', _, _, heq⟩ | ⟨k, s', _, _, heq⟩ | ⟨k, _, heq⟩ |
        ⟨k, _, heq⟩ | ⟨k, s', _, _, heq⟩ | ⟨k, a', _, _, _, heq⟩) <;>
      · have h0 : M' 0 0 = 1 := by simpa using congrFun (congrFun heq 0) 0
        omega
  have hcolM' : (sacgGraph M').Colorable 3 :=
    colorable_three_of_isModifiedHNF_nonexceptional M' hMHNF hnoloop' hne'
  have hcolZE : (sacgGraph Z_E).Colorable 3 := by
    rw [← colorable_signedPerm_mul_iff Z_E hP₀ 3, ← colorable_mul_unimodular_iff (P₀ * Z_E) hU₀ 3]
    change (sacgGraph W).Colorable 3
    rw [← colorable_signedPerm_mul_iff W hP₁ 3, ← colorable_mul_unimodular_iff (P₁ * W) hU₁ 3]
    exact hcolM'
  have hcolN₃ : (sacgGraph N₃).Colorable 3 :=
    hcolZE.of_hom (sacgGraph_collapse34_hom N₃ hnoloopZE)
  exact (colorable_signedPerm_mul_iff M (isSignedPermMatrix_negRowMatrix 3) 3).mp hcolN₃

/-! ### Case $b = 1$: Elementary Subcases ($y_{31} = 1$, $(-1, -1)$, $(2, 2)$, $c + d = 1$) -/

private theorem case_e1_b1_y1 (c d : ℤ) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, 1], ![1, c], ![-1, d]])).Colorable 3 ∨
      IsTriTriangleFour (Matrix.of ![![1, 0], ![0, 1], ![1, c], ![-1, d]]) := by
  let M := Matrix.of ![![1, 0], ![0, 1], ![1, c], ![-1, d]]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  have hσ : σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 1 := by decide
  let ε : Fin 4 → ℤ := ![1, 1, -1, 1]
  have hε : ∀ i : Fin 4, ε i = 1 ∨ ε i = -1 := fun i ↦ by fin_cases i <;> simp [ε]
  let P : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if j = σ i then ε i else 0
  have hP : IsSignedPermMatrix P := (isSignedPermMatrix_iff P).mpr ⟨σ, ε, hε, rfl⟩
  have hPMU : P * M * (1 : Matrix (Fin 2) (Fin 2) ℤ) = triTriangleMatrix 0 c (-d) 1 := by
    rw [Matrix.mul_one]
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [M, hσ, ε, triTriangleMatrix_apply]
  exact triTriangle_colorable_three_or_four M hP (isUnimodular_one 2) one_ne_zero hPMU

private theorem case_e1_b1_neg1 (y31 : ℤ) :
    IsTriTriangleFour (Matrix.of ![![1, 0], ![0, 1], ![y31, -1], ![-y31, -1]]) := by
  let M := Matrix.of ![![1, 0], ![0, 1], ![y31, -1], ![-y31, -1]]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hσ : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 0 := by decide
  let ε : Fin 4 → ℤ := ![1, -1, -1, 1]
  have hε : ∀ i : Fin 4, ε i = 1 ∨ ε i = -1 := fun i ↦ by fin_cases i <;> simp [ε]
  let P : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if j = σ i then ε i else 0
  have hP : IsSignedPermMatrix P := (isSignedPermMatrix_iff P).mpr ⟨σ, ε, hε, rfl⟩
  let U : Matrix (Fin 2) (Fin 2) ℤ := permColMatrix (Equiv.swap 0 1)
  have hU : IsUnimodular U := isUnimodular_permColMatrix _
  have hsw : Equiv.swap (0 : Fin 2) 1 0 = 1 ∧ Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  have hPMU : P * M * U = triTriangleMatrix 0 (-y31) y31 1 := by
    ext i j
    rw [mul_permColMatrix_apply]
    simp only [P, Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [M, hσ, hsw, ε, triTriangleMatrix_apply]
  rw [isTriTriangleFour_iff]
  exact ⟨P, U, 0, -y31, y31, hP, hU, ⟨0, by ring⟩, hPMU⟩

private theorem case_e1_b1_two (y31 : ℤ) (hy : 2 ≤ y31) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, 1], ![y31, 2], ![-y31, 2]])).Colorable 3 := by
  let M := Matrix.of ![![1, 0], ![0, 1], ![y31, 2], ![-y31, 2]]
  have hyQ : (2 : ℚ) ≤ y31 := by exact_mod_cast hy
  have hy_pos : (0 : ℚ) < 3 * (y31 : ℚ) := by linarith
  have hinv1 : 1 / (3 * (y31 : ℚ)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ hy_pos (by norm_num)]; linarith
  have hinv2 : 2 / (3 * (y31 : ℚ)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hy_pos (by norm_num)]; linarith
  have hinv_pos : (0 : ℚ) ≤ 1 / (3 * (y31 : ℚ)) := by positivity
  have hinv2_pos : (0 : ℚ) ≤ 2 / (3 * (y31 : ℚ)) := by positivity
  refine colorable_three_of_rational_interval M
    ![1 / 3, 2 / 3 - 2 / (3 * (y31 : ℚ)), 1 / 3, 1 / 3 + 1 / (3 * (y31 : ℚ))]
    (fun i ↦ by
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp
      · norm_num
      · constructor <;> linarith
      · norm_num
      · constructor <;> linarith)
    (fun j ↦ ?_)
  rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;> dsimp [M]
  · refine ⟨0, ?_⟩
    push_cast
    field_simp
    ring
  · refine ⟨2, ?_⟩
    push_cast
    field_simp
    ring

private theorem convex_third_two_thirds {α u v : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hu : 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hv : 1 / 3 ≤ v ∧ v ≤ 2 / 3) :
    1 / 3 ≤ (1 - α) * u + α * v ∧ (1 - α) * u + α * v ≤ 2 / 3 := by
  have h1 : 0 ≤ 1 - α := by linarith
  constructor <;> nlinarith

private theorem case_e1_b1_sum1_ge2 (y31 c d : ℤ) (hy : 2 ≤ y31) (hc2 : 2 ≤ c)
    (hsum : c + d = 1) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, 1], ![y31, c], ![-y31, d]])).Colorable 3 := by
  let M := Matrix.of ![![1, 0], ![0, 1], ![y31, c], ![-y31, d]]
  have hyQ : (2 : ℚ) ≤ y31 := by exact_mod_cast hy
  have hy_pos : (0 : ℚ) < 3 * (y31 : ℚ) := by linarith
  have hcQ : (2 : ℚ) ≤ c := by exact_mod_cast hc2
  have hdQ : (d : ℚ) = 1 - c := by exact_mod_cast (by linarith : d = 1 - c)
  by_cases hcy : c ≤ y31
  · have hcyQ : (c : ℚ) ≤ y31 := by exact_mod_cast hcy
    have hc_inv_pos : (0 : ℚ) ≤ (c : ℚ) / (3 * (y31 : ℚ)) := by positivity
    have hc_inv_le : (c : ℚ) / (3 * (y31 : ℚ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hy_pos (by norm_num)]; linarith
    have h1_inv_pos : (0 : ℚ) ≤ 1 / (3 * (y31 : ℚ)) := by positivity
    have h1_inv_le : 1 / (3 * (y31 : ℚ)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ hy_pos (by norm_num)]; linarith
    refine colorable_three_of_rational_interval M
      ![2 / 3, 2 / 3 - (c : ℚ) / (3 * (y31 : ℚ)), 1 / 3 + 1 / (3 * (y31 : ℚ)), 1 / 3]
      (fun i ↦ by
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp
        · norm_num
        · constructor <;> linarith
        · constructor <;> linarith
        · norm_num)
      (fun j ↦ ?_)
    rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four]
    · refine ⟨1, ?_⟩; change (1 : ℚ) * (2 / 3) + 0 * _ + (y31 : ℚ) * _ + (-y31 : ℚ) * _ = 1
      push_cast; field_simp; ring
    · refine ⟨1, ?_⟩; change (0 : ℚ) * (2 / 3) + 1 * _ + (c : ℚ) * _ + (d : ℚ) * _ = 1
      rw [hdQ]; push_cast; field_simp; ring
  · have hy1_c : y31 + 1 ≤ c := by omega
    let L : ℚ → ℚ := fun t ↦ 2 / 3 + (c : ℚ) * (1 + t) / (3 * (y31 : ℚ))
    let R : ℚ → ℚ := fun t ↦ 4 / 3 + ((c : ℚ) - 1) * (1 + t) / (3 * (y31 : ℚ))
    have hz_ex : ∃ z : ℤ, L 0 ≤ (z : ℚ) ∧ (z : ℚ) ≤ R 1 := by
      by_cases heq : c = y31 + 1
      · refine ⟨2, ?_, ?_⟩
        · have hc_eq : (c : ℚ) = (y31 : ℚ) + 1 := by exact_mod_cast heq
          have hle : ((y31 : ℚ) + 1) / (3 * (y31 : ℚ)) ≤ 4 / 3 := by
            rw [div_le_div_iff₀ hy_pos (by norm_num)]; linarith
          dsimp [L]; rw [hc_eq, add_zero, mul_one]; linarith
        · have hc_eq : (c : ℚ) = (y31 : ℚ) + 1 := by exact_mod_cast heq
          have hR1 : R 1 = 2 := by dsimp [R]; rw [hc_eq]; field_simp; ring
          exact le_of_eq hR1.symm
      · have hy2_c : (y31 : ℚ) + 2 ≤ c := by exact_mod_cast (by omega : y31 + 2 ≤ c)
        have hgap : L 0 + 1 ≤ R 1 := by
          have hdiff : R 1 - L 0 = 2 / 3 + ((c : ℚ) - 2) / (3 * (y31 : ℚ)) := by
            dsimp [L, R]; field_simp; ring
          have hge : 1 / 3 ≤ ((c : ℚ) - 2) / (3 * (y31 : ℚ)) := by
            rw [le_div_iff₀ hy_pos]; linarith
          linarith
        refine ⟨-Int.floor (-L 0), ?_, ?_⟩
        · have := Int.floor_le (-L 0); push_cast; linarith
        · have := Int.lt_floor_add_one (-L 0); push_cast; linarith
    obtain ⟨z, hzL, hzR⟩ := hz_ex
    have hRL_gap : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → 1 / 3 ≤ R t - L t := by
      intro t _ ht1
      have hdiff : R t - L t = 2 / 3 - (1 + t) / (3 * (y31 : ℚ)) := by
        dsimp [L, R]; field_simp; ring
      have hle : (1 + t) / (3 * (y31 : ℚ)) ≤ 1 / 3 := by
        rw [div_le_iff₀ hy_pos]; linarith
      linarith
    have hL10 : 0 < L 1 - L 0 := by
      have : L 1 - L 0 = (c : ℚ) / (3 * (y31 : ℚ)) := by dsimp [L]; field_simp; ring
      rw [this]
      exact div_pos (by linarith) hy_pos
    let t : ℚ := if (z : ℚ) ≤ R 0 then 0 else if L 1 ≤ (z : ℚ) then 1
      else ((z : ℚ) - L 0) / (L 1 - L 0)
    have ht0 : 0 ≤ t := by
      dsimp [t]
      split_ifs with h1 h2
      · norm_num
      · norm_num
      · exact div_nonneg (by linarith) hL10.le
    have ht1 : t ≤ 1 := by
      dsimp [t]
      split_ifs with h1 h2
      · norm_num
      · norm_num
      · rw [div_le_one hL10]; linarith
    have hz_in : L t ≤ (z : ℚ) ∧ (z : ℚ) ≤ R t := by
      dsimp [t]
      split_ifs with h1 h2
      · exact ⟨hzL, h1⟩
      · exact ⟨h2, hzR⟩
      · let t₀ : ℚ := ((z : ℚ) - L 0) / (L 1 - L 0)
        have hL_aff : L t₀ = L 0 + t₀ * (L 1 - L 0) := by
          dsimp [L]; field_simp; ring
        have hLt : L t₀ = (z : ℚ) := by
          rw [hL_aff]; dsimp [t₀]; rw [div_mul_cancel₀ _ (ne_of_gt hL10)]; ring
        have hgap := hRL_gap t₀ (div_nonneg (by linarith) hL10.le)
          ((div_le_one hL10).mpr (by linarith))
        change L t₀ ≤ (z : ℚ) ∧ (z : ℚ) ≤ R t₀
        rw [hLt]
        exact ⟨le_rfl, by rw [← hLt]; linarith⟩
    have hRL_pos : 0 < R t - L t := by have := hRL_gap t ht0 ht1; linarith
    let α : ℚ := ((z : ℚ) - L t) / (R t - L t)
    have hα0 : 0 ≤ α := div_nonneg (by linarith [hz_in.1]) hRL_pos.le
    have hα1 : α ≤ 1 := (div_le_one hRL_pos).mpr (by linarith [hz_in.2])
    let w : ℚ := (1 + t) / (3 * (y31 : ℚ))
    have hw_pos : 0 ≤ w := div_nonneg (by linarith) hy_pos.le
    have hw_le : w ≤ 1 / 3 := by dsimp [w]; rw [div_le_iff₀ hy_pos]; linarith
    let a₀ : ℚ := 1 - (1 + t) / 3
    let a₁ : ℚ := (1 - α) * (1 / 3) + α * (2 / 3)
    let a₃ : ℚ := (1 - α) * (1 / 3) + α * (2 / 3 - w)
    let a₂ : ℚ := a₃ + w
    have ha₂_eq : a₂ = (1 - α) * (1 / 3 + w) + α * (2 / 3) := by dsimp [a₂, a₃]; ring
    refine colorable_three_of_rational_interval M ![a₀, a₁, a₂, a₃]
      (fun i ↦ by
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp
        · dsimp [a₀]; constructor <;> linarith
        · exact convex_third_two_thirds hα0 hα1 (by norm_num) (by norm_num)
        · rw [ha₂_eq]
          exact convex_third_two_thirds hα0 hα1 ⟨by linarith, by linarith⟩ (by norm_num)
        · exact convex_third_two_thirds hα0 hα1 (by norm_num) ⟨by linarith, by linarith⟩)
      (fun j ↦ ?_)
    rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;> dsimp [M]
    · refine ⟨1, ?_⟩
      dsimp [a₀, a₂, w]
      have hy_ne : (y31 : ℚ) ≠ 0 := by linarith
      field_simp
      ring
    · refine ⟨z, ?_⟩
      have hcomb : (1 - α) * L t + α * R t = (z : ℚ) := by
        dsimp [α]; field_simp [ne_of_gt hRL_pos]; ring
      have hcol1 : (a₁ : ℚ) + (c : ℚ) * a₂ + (d : ℚ) * a₃ = (1 - α) * L t + α * R t := by
        dsimp [a₁, a₂, a₃, w, L, R]
        rw [hdQ]
        field_simp
        ring
      simpa using hcol1.trans hcomb

private theorem case_e1_b1_sum1 (y31 c d : ℤ) (hy : 2 ≤ y31)
    (hc_mod : (c : ZMod 3) = 2) (hsum : c + d = 1) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, 1], ![y31, c], ![-y31, d]])).Colorable 3 := by
  by_cases hc2 : 2 ≤ c
  · exact case_e1_b1_sum1_ge2 y31 c d hy hc2 hsum
  · have hc_le1 : c ≤ 1 := by omega
    have hc_ne1 : c ≠ 1 := fun h ↦ by rw [h] at hc_mod; exact absurd hc_mod (by decide)
    have hc_ne0 : c ≠ 0 := fun h ↦ by rw [h] at hc_mod; exact absurd hc_mod (by decide)
    have hd2 : 2 ≤ d := by omega
    let M : Matrix (Fin 4) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 1], ![y31, c], ![-y31, d]]
    let P : Matrix (Fin 4) (Fin 4) ℤ := negRowMatrix 0 * swapRowMatrix 2 3
    let U : Matrix (Fin 2) (Fin 2) ℤ := negColMatrix 0
    have hP : IsSignedPermMatrix P :=
      (isSignedPermMatrix_negRowMatrix 0).mul (isSignedPermMatrix_swapRowMatrix 2 3)
    have hU : IsUnimodular U := isUnimodular_negColMatrix 0
    rw [← colorable_signedPerm_mul_iff M hP 3, ← colorable_mul_unimodular_iff (P * M) hU 3]
    rw [swap_cd_canonical 1 y31 c d]
    exact case_e1_b1_sum1_ge2 y31 d c hy hd2 (by omega)

/-! ### Case $b = 1$: Remaining Subcases via Almost-mHNF and Explicit mHNF Reduction -/

private theorem chi4_of_row0_one_zero_not_col3 (Z : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows Z) (hcols : HasNoZeroCols Z) (hnoloop : ¬ HasLoops Z)
    (h00 : Z 0 0 = 1) (h01 : Z 0 1 = 0) (hmod : Z 1 1 ≡ Z 2 1 [ZMOD 3])
    (hnot3 : ¬ (sacgGraph Z).Colorable 3) :
    (sacgGraph Z).chromaticNumber = 4 := by
  obtain ⟨P, U, hP, hU, _, _, _, hMHNF, _⟩ :=
    exists_modifiedHNF_of_row0_one_zero Z hrows hcols h00 h01 hmod
  let Z' : Matrix (Fin 3) (Fin 2) ℤ := P * Z * U
  have hnoloop' : ¬ HasLoops Z' := by
    simpa [Z', hasLoops_mul_unimodular _ hU, hasLoops_signedPerm_mul Z hP] using hnoloop
  have hnot3' : ¬ (sacgGraph Z').Colorable 3 := by
    intro hc
    apply hnot3
    exact (colorable_signedPerm_mul_iff Z hP 3).mp
      ((colorable_mul_unimodular_iff (P * Z) hU 3).mp hc)
  obtain ⟨h2, h4, h3⟩ := chromaticNumber_of_isModifiedHNF Z' hMHNF hnoloop'
  have hnot_even : ¬ ∀ j : Fin 2, Even (∑ i : Fin 3, Z' i j) := by
    intro heven
    apply hnot3'
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h2 heven]
    norm_num
  have hex : IsExceptionalMHNF Z' := by
    by_contra hne
    apply hnot3'
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h3 hnot_even hne]
    norm_num
  have hchi' : (sacgGraph Z').chromaticNumber = 4 := h4 hnot_even hex
  rwa [chromaticNumber_mul_unimodular (P * Z) hU, chromaticNumber_signedPerm_mul Z hP] at hchi'

private theorem almost_mHNF_noloops (y a b : ℤ) (hy : y ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) :
    ¬ HasLoops (Matrix.of ![![1, 0], ![y, a], ![y, b]]) := by
  rw [hasLoops_iff]
  rintro ⟨i, u, hu⟩
  have hr0 : u 0 = if 0 = i then 1 else 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using congrFun hu 0
  have hr1 : y * u 0 + a * u 1 = if 1 = i then 1 else 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using congrFun hu 1
  have hr2 : y * u 0 + b * u 1 = if 2 = i then 1 else 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using congrFun hu 2
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, ↓reduceIte] at hr0 hr1 hr2
  · have hu1 : u 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination hr1 - hr2 : (a - b) * u 1 = 0)).resolve_left
        (sub_ne_zero.mpr hab)
    rw [hr0, hu1] at hr1
    simp [hy] at hr1
  · rw [hr0, mul_zero, zero_add] at hr1 hr2
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hr2).resolve_left hb
    rw [hu1] at hr1
    norm_num at hr1
  · rw [hr0, mul_zero, zero_add] at hr1 hr2
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hr1).resolve_left ha
    rw [hu1] at hr2
    norm_num at hr2

private theorem colorable_three_of_mh_one_eps_x_B (ε x B : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hB : 4 ≤ B) (hmod : ε ≡ B [ZMOD 3]) (hx : B + 2 ≤ |x|) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, ε], ![x, B]])).Colorable 3 := by
  let M' : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, ε], ![x, B]]
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx; omega
  have hrows : HasNoZeroRows M' :=
    hasNoZeroRows_of_three_two M' ⟨0, by change (1 : ℤ) ≠ 0; omega⟩
      ⟨1, by change ε ≠ 0; exact hε0⟩ ⟨1, by change B ≠ 0; omega⟩
  have hcols : HasNoZeroCols M' :=
    hasNoZeroCols_of_three_two M' ⟨0, by change (1 : ℤ) ≠ 0; omega⟩
      ⟨1, by change ε ≠ 0; exact hε0⟩
  have hMHNF : IsModifiedHNF M' :=
    { noZeroRows := hrows
      noZeroCols := hcols
      topLeft_pos := by simp [M']
      topRight_zero := by simp [M']
      modThree_cond := Or.inr (by simpa [M'] using hmod)
      botRight_ge := by rcases hε with rfl | rfl <;> simp [M'] <;> omega
      botRight_abs_le := by
        rcases hε with rfl | rfl <;> simp [M', abs_of_pos (by omega : 0 < B)] <;> omega
      left_bound := by
        simp [M', hε0] }
  have hnoloop : ¬ HasLoops M' := by
    rw [hasLoops_iff_of_isModifiedHNF M' hMHNF]
    rintro (h0 | h1)
    · have h : x = 0 := by simpa [M'] using congrFun h0 2
      exact hx0 h
    · have h : B = 1 := by simpa [M'] using congrFun h1 2
      omega
  have hne : ¬ IsExceptionalMHNF M' := by
    rw [isExceptionalMHNF_iff]
    rintro (⟨k, s, hk, hs, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, hk, heq⟩ |
        ⟨k, hk, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, a', hk, _, _, heq⟩)
    · have h20 : x = s * (3 * k) := by simpa [M'] using congrFun (congrFun heq 2) 0
      have h21 : B = 1 + 3 * k := by simpa [M'] using congrFun (congrFun heq 2) 1
      have h3k : (3 : ℤ) * k = B - 1 := by linarith
      have hx_eq : |x| = B - 1 := by
        rw [h20, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 * k), h3k]
      omega
    · have h20 : x = s * (3 * k) := by simpa [M'] using congrFun (congrFun heq 2) 0
      have h21 : B = -1 + 3 * k := by simpa [M'] using congrFun (congrFun heq 2) 1
      have h3k : (3 : ℤ) * k = B + 1 := by linarith
      have hx_eq : |x| = B + 1 := by
        rw [h20, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 * k), h3k]
      omega
    · have h11 : ε = 2 := by simpa [M'] using congrFun (congrFun heq 1) 1
      rcases hε with rfl | rfl <;> norm_num at h11
    · have h11 : ε = -2 := by simpa [M'] using congrFun (congrFun heq 1) 1
      rcases hε with rfl | rfl <;> norm_num at h11
    · have h21 : B = 2 := by simpa [M'] using congrFun (congrFun heq 2) 1
      omega
    · have h10 : (0 : ℤ) = -1 := by simpa [M'] using congrFun (congrFun heq 1) 0
      norm_num at h10
  exact colorable_three_of_isModifiedHNF_nonexceptional M' hMHNF hnoloop hne

private theorem case_e1_b1_rem_c_in (y31 c d : ℤ) (hy : 2 ≤ y31)
    (hd_mod : (d : ZMod 3) = 2) (hc_in : c = -1 ∨ c = 2)
    (hd_out : d ≠ -1 ∧ d ≠ 2) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, 1], ![y31, c], ![-y31, d]])).Colorable 3 := by
  let M := Matrix.of ![![1, 0], ![0, 1], ![y31, c], ![-y31, d]]
  have hd_cases : d ≤ -4 ∨ 5 ≤ d := by
    have hZ : (d : ZMod 3) = ((2 : ℤ) : ZMod 3) := hd_mod
    rw [ZMod.intCast_eq_intCast_iff] at hZ
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hZ.symm
    rcases (by omega : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ 1 ≤ k) with hk2 | hk1 | hk0 | hk1p
    · left; omega
    · exact absurd (by omega : d = -1) hd_out.1
    · exact absurd (by omega : d = 2) hd_out.2
    · right; omega
  rcases hc_in with rfl | rfl
  · let M₁ := swapRowMatrix 2 3 * M
    let M₂ := negRowMatrix 2 * M₁
    let Z_B := collapseMatrix23 * M₂
    have hZB : Z_B = Matrix.of ![![1, 0], ![y31, 1 - d], ![y31, -1]] := by
      have hsw : Equiv.swap (2 : Fin 4) 3 0 = 0 ∧ Equiv.swap (2 : Fin 4) 3 1 = 1 ∧
          Equiv.swap (2 : Fin 4) 3 2 = 3 ∧ Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
      ext i j
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [Z_B, M₂, M₁, M, hsw]; ring
    have hZB_noloop : ¬ HasLoops Z_B := by
      rw [hZB]
      exact almost_mHNF_noloops y31 (1 - d) (-1) (by omega) (by omega) (by omega) (by omega)
    suffices h : (sacgGraph Z_B).Colorable 3 by
      have hM₂ := h.of_hom (sacgGraph_collapse23_hom M₂ hZB_noloop)
      have hM₁ := (colorable_signedPerm_mul_iff M₁ (isSignedPermMatrix_negRowMatrix 2) 3).mp hM₂
      exact (colorable_signedPerm_mul_iff M (isSignedPermMatrix_swapRowMatrix 2 3) 3).mp hM₁
    have hne10 : (1 : Fin 2) ≠ 0 := by decide
    have hsw12 : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
        Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    rcases hd_cases with hd_neg | hd_pos
    · let P₁ := swapRowMatrix (1 : Fin 3) 2
      let U₁ := addColMatrix (1 : Fin 2) 0 y31
      have hM' : P₁ * Z_B * U₁ = Matrix.of ![![1, 0], ![0, -1], ![y31 * (2 - d), 1 - d]] := by
        ext i j
        rw [mul_addColMatrix_apply _ hne10]
        rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [P₁, swapRowMatrix_mul_apply, hsw12, hZB]
        ring
      have hmod : (-1 : ℤ) ≡ 1 - d [ZMOD 3] := by
        change ((-1 : ℤ) ≡ 1 - d [ZMOD ((3 : ℕ) : ℤ)])
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast; rw [hd_mod]; decide
      have hx : 1 - d + 2 ≤ |y31 * (2 - d)| := by
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      have hcol := colorable_three_of_mh_one_eps_x_B (-1) (y31 * (2 - d)) (1 - d)
        (Or.inr rfl) (by omega) hmod hx
      rw [← hM'] at hcol
      exact (colorable_signedPerm_mul_iff Z_B (isSignedPermMatrix_swapRowMatrix 1 2) 3).mp
        ((colorable_mul_unimodular_iff (P₁ * Z_B)
          (isUnimodular_addColMatrix hne10 y31) 3).mp hcol)
    · let P₁ := swapRowMatrix (1 : Fin 3) 2
      let U₁ := negColMatrix (1 : Fin 2) * addColMatrix (1 : Fin 2) 0 (-y31)
      have hU₁ : IsUnimodular U₁ :=
        (isUnimodular_negColMatrix 1).mul (isUnimodular_addColMatrix hne10 (-y31))
      have hM' : P₁ * Z_B * U₁ = Matrix.of ![![1, 0], ![0, 1], ![y31 * (2 - d), d - 1]] := by
        ext i j
        dsimp [U₁]
        rw [← Matrix.mul_assoc, mul_addColMatrix_apply _ hne10, mul_negColMatrix_apply,
          mul_negColMatrix_apply]
        rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [P₁, swapRowMatrix_mul_apply, hsw12, hZB]
        ring
      have hmod : (1 : ℤ) ≡ d - 1 [ZMOD 3] := by
        change ((1 : ℤ) ≡ d - 1 [ZMOD ((3 : ℕ) : ℤ)])
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast; rw [hd_mod]; decide
      have hx : d - 1 + 2 ≤ |y31 * (2 - d)| := by
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      have hcol := colorable_three_of_mh_one_eps_x_B 1 (y31 * (2 - d)) (d - 1)
        (Or.inl rfl) (by omega) hmod hx
      rw [← hM'] at hcol
      exact (colorable_signedPerm_mul_iff Z_B (isSignedPermMatrix_swapRowMatrix 1 2) 3).mp
        ((colorable_mul_unimodular_iff (P₁ * Z_B) hU₁ 3).mp hcol)
  · let M₁ := negRowMatrix 2 * M
    let Z_A := collapseMatrix23 * M₁
    have hZA : Z_A = Matrix.of ![![1, 0], ![-y31, -1], ![-y31, d]] := by
      ext i j
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [Z_A, M₁, M]
    have hZA_noloop : ¬ HasLoops Z_A := by
      rw [hZA]
      exact almost_mHNF_noloops (-y31) (-1) d (by omega) (by omega) (by omega) (by omega)
    suffices h : (sacgGraph Z_A).Colorable 3 by
      have hM₁ := h.of_hom (sacgGraph_collapse23_hom M₁ hZA_noloop)
      exact (colorable_signedPerm_mul_iff M (isSignedPermMatrix_negRowMatrix 2) 3).mp hM₁
    have hne10 : (1 : Fin 2) ≠ 0 := by decide
    rcases hd_cases with hd_neg | hd_pos
    · let U₁ := negColMatrix (1 : Fin 2) * addColMatrix (1 : Fin 2) 0 y31
      have hU₁ : IsUnimodular U₁ :=
        (isUnimodular_negColMatrix 1).mul (isUnimodular_addColMatrix hne10 y31)
      have hM' : Z_A * U₁ = Matrix.of ![![1, 0], ![0, 1], ![-y31 * (1 + d), -d]] := by
        ext i j
        dsimp [U₁]
        rw [← Matrix.mul_assoc, mul_addColMatrix_apply _ hne10, mul_negColMatrix_apply,
          mul_negColMatrix_apply, hZA]
        rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp
        ring
      have hmod : (1 : ℤ) ≡ -d [ZMOD 3] := by
        change ((1 : ℤ) ≡ -d [ZMOD ((3 : ℕ) : ℤ)])
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast; rw [hd_mod]; decide
      have hx : -d + 2 ≤ |-y31 * (1 + d)| := by
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      have hcol := colorable_three_of_mh_one_eps_x_B 1 (-y31 * (1 + d)) (-d)
        (Or.inl rfl) (by omega) hmod hx
      rw [← hM'] at hcol
      exact (colorable_mul_unimodular_iff Z_A hU₁ 3).mp hcol
    · let U₁ := addColMatrix (1 : Fin 2) 0 (-y31)
      have hM' : Z_A * U₁ = Matrix.of ![![1, 0], ![0, -1], ![-y31 * (d + 1), d]] := by
        ext i j
        rw [mul_addColMatrix_apply _ hne10, hZA]
        rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp
        ring
      have hmod : (-1 : ℤ) ≡ d [ZMOD 3] := by
        change ((-1 : ℤ) ≡ d [ZMOD ((3 : ℕ) : ℤ)])
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast; rw [hd_mod]; decide
      have hx : d + 2 ≤ |-y31 * (d + 1)| := by
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      have hcol := colorable_three_of_mh_one_eps_x_B (-1) (-y31 * (d + 1)) d
        (Or.inr rfl) (by omega) hmod hx
      rw [← hM'] at hcol
      exact (colorable_mul_unimodular_iff Z_A (isUnimodular_addColMatrix hne10 (-y31)) 3).mp hcol

private theorem case_e1_b1_rem (y31 c d : ℤ) (hy : 2 ≤ y31)
    (hc_mod : (c : ZMod 3) = 2) (hd_mod : (d : ZMod 3) = 2)
    (hsum_ne : c + d ≠ 1) (hnot_neg1 : ¬ (c = -1 ∧ d = -1)) (hnot_2 : ¬ (c = 2 ∧ d = 2)) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, 1], ![y31, c], ![-y31, d]])).Colorable 3 := by
  let M : Matrix (Fin 4) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 1], ![y31, c], ![-y31, d]]
  by_cases hc_in : c = -1 ∨ c = 2
  · have hd_out : d ≠ -1 ∧ d ≠ 2 := by
      rcases hc_in with rfl | rfl <;> constructor <;> intro hd <;> subst hd <;>
        first | exact hnot_neg1 ⟨rfl, rfl⟩ | exact hnot_2 ⟨rfl, rfl⟩ | exact hsum_ne (by ring)
    exact case_e1_b1_rem_c_in y31 c d hy hd_mod hc_in hd_out
  · by_cases hd_in : d = -1 ∨ d = 2
    · have hc_out : c ≠ -1 ∧ c ≠ 2 := ⟨fun h ↦ hc_in (Or.inl h), fun h ↦ hc_in (Or.inr h)⟩
      let P : Matrix (Fin 4) (Fin 4) ℤ := negRowMatrix 0 * swapRowMatrix 2 3
      let U : Matrix (Fin 2) (Fin 2) ℤ := negColMatrix 0
      have hP : IsSignedPermMatrix P :=
        (isSignedPermMatrix_negRowMatrix 0).mul (isSignedPermMatrix_swapRowMatrix 2 3)
      have hU : IsUnimodular U := isUnimodular_negColMatrix 0
      rw [← colorable_signedPerm_mul_iff M hP 3, ← colorable_mul_unimodular_iff (P * M) hU 3]
      rw [swap_cd_canonical 1 y31 c d]
      exact case_e1_b1_rem_c_in y31 d c hy hc_mod hd_in hc_out
    · by_contra hnot3
      let M₁ := negRowMatrix 2 * M
      let Z_A := collapseMatrix23 * M₁
      have hZA : Z_A = Matrix.of ![![1, 0], ![-y31, 1 - c], ![-y31, d]] := by
        ext i j
        rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [Z_A, M₁, M]; ring
      have hc1_ne : 1 - c ≠ 0 := fun h ↦ by
        have hc1 : c = 1 := by linarith
        rw [hc1] at hc_mod
        exact absurd hc_mod (by decide)
      have hd_ne : d ≠ 0 := fun h ↦ by rw [h] at hd_mod; exact absurd hd_mod (by decide)
      have hZA_noloop : ¬ HasLoops Z_A := by
        rw [hZA]
        exact almost_mHNF_noloops (-y31) (1 - c) d (by omega) hc1_ne hd_ne (by omega)
      have hZA_not3 : ¬ (sacgGraph Z_A).Colorable 3 := by
        intro hc
        apply hnot3
        exact (colorable_signedPerm_mul_iff M (isSignedPermMatrix_negRowMatrix 2) 3).mp
          (hc.of_hom (sacgGraph_collapse23_hom M₁ hZA_noloop))
      have hZA_rows : HasNoZeroRows Z_A := by
        rw [hZA]
        exact hasNoZeroRows_of_three_two _ ⟨0, by change (1 : ℤ) ≠ 0; omega⟩
          ⟨0, by change -y31 ≠ 0; omega⟩ ⟨0, by change -y31 ≠ 0; omega⟩
      have hZA_cols : HasNoZeroCols Z_A := by
        rw [hZA]
        exact hasNoZeroCols_of_three_two _ ⟨0, by change (1 : ℤ) ≠ 0; omega⟩
          ⟨2, by change d ≠ 0; exact hd_ne⟩
      have hZA_mod : Z_A 1 1 ≡ Z_A 2 1 [ZMOD 3] := by
        rw [hZA]
        change (1 - c ≡ d [ZMOD ((3 : ℕ) : ℤ)])
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast; rw [hc_mod, hd_mod]; decide
      have hchi := chi4_of_row0_one_zero_not_col3 Z_A hZA_rows hZA_cols hZA_noloop
        (by rw [hZA]; rfl) (by rw [hZA]; rfl) hZA_mod hZA_not3
      rw [hZA] at hZA_rows hZA_cols hZA_mod hchi
      have halm := almost_mHNF_lemma (-y31) (1 - c) d hZA_rows hZA_cols hZA_mod
        (by omega) hchi
      rcases halm with h | h | h | h | h
      · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h with h1 | h1
        · have hc0 : c = 0 := by linarith
          rw [hc0] at hc_mod; exact absurd hc_mod (by decide)
        · exact hc_in (Or.inr (by linarith))
      · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h with h2 | h2
        · exact hc_in (Or.inl (by linarith))
        · have hc3 : ((c : ℤ) : ZMod 3) = 0 := by
            rw [show c = 3 by linarith]; decide
          rw [hc_mod] at hc3; exact absurd hc3 (by decide)
      · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h with h1 | h1
        · rw [h1] at hd_mod; exact absurd hd_mod (by decide)
        · exact hd_in (Or.inl h1)
      · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h with h2 | h2
        · exact hd_in (Or.inr h2)
        · rw [h2] at hd_mod; exact absurd hd_mod (by decide)
      · rw [abs_neg, abs_of_pos (by omega : 0 < y31)] at h
        omega

/-! ### Normalized Case $e_1$ and Main Exported Theorem -/

private theorem case_e1_canonical (b y31 c d : ℤ)
    (hb_mod : (b : ZMod 3) = 1) (hy_pos : 1 ≤ y31) (hy_nz : (y31 : ZMod 3) ≠ 0)
    (hc_mod : (c : ZMod 3) = 2) (hd_mod : (d : ZMod 3) = 2) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, b], ![y31, c], ![-y31, d]])).Colorable 3 ∨
      IsTriTriangleFour (Matrix.of ![![1, 0], ![0, b], ![y31, c], ![-y31, d]]) := by
  by_cases hb1 : b = 1
  · subst hb1
    by_cases hy1 : y31 = 1
    · subst hy1
      exact case_e1_b1_y1 c d
    · have hy2 : 2 ≤ y31 := by omega
      by_cases hneg1 : c = -1 ∧ d = -1
      · rcases hneg1 with ⟨rfl, rfl⟩
        exact Or.inr (case_e1_b1_neg1 y31)
      · by_cases htwo : c = 2 ∧ d = 2
        · rcases htwo with ⟨rfl, rfl⟩
          exact Or.inl (case_e1_b1_two y31 hy2)
        · by_cases hsum1 : c + d = 1
          · exact Or.inl (case_e1_b1_sum1 y31 c d hy2 hc_mod hsum1)
          · exact Or.inl (case_e1_b1_rem y31 c d hy2 hc_mod hd_mod hsum1 hneg1 htwo)
  · have hb_ne_neg1 : b ≠ -1 := fun h ↦ by rw [h] at hb_mod; exact absurd hb_mod (by decide)
    have hb_ne0 : b ≠ 0 := fun h ↦ by rw [h] at hb_mod; exact absurd hb_mod (by decide)
    have hb2 : 2 ≤ |b| := by
      rcases lt_or_gt_of_ne hb_ne0 with hlt | hgt <;>
        [rw [abs_of_neg hlt]; rw [abs_of_pos hgt]] <;> omega
    exact Or.inl (case_e1_abs_b_ge2 b y31 c d hb2 hy_pos hy_nz)

private theorem case_e1_b_norm (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (hnopair : ¬ ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0)
    (hsum0 : M 2 0 + M 3 0 = 0) (hmod : M 1 1 ≡ M 2 1 + M 3 1 [ZMOD 3])
    (hb_mod : (M 1 1 : ZMod 3) = 1) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  have hy_nz : (M 2 0 : ZMod 3) ≠ 0 := by
    intro hy0
    have h20 : (3 : ℤ) ∣ M 2 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hy0
    rcases zmod3_cases (M 2 1 : ZMod 3) with hc | hc | hc
    · exact hnodiv 2 ⟨h20, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc⟩
    · apply hnopair
      refine ⟨2, 1, -1, by decide, Or.inr rfl, ?_, ?_⟩
      · rw [h10, mul_zero, add_zero]; exact h20
      · change ((3 : ℕ) : ℤ) ∣ _
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hc, hb_mod]; decide
    · apply hnopair
      refine ⟨2, 1, 1, by decide, Or.inl rfl, ?_, ?_⟩
      · rw [h10, one_mul, add_zero]; exact h20
      · change ((3 : ℕ) : ℤ) ∣ _
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hc, hb_mod]; decide
  have hc_nz : (M 2 1 : ZMod 3) ≠ 0 := by
    intro hc0
    have h21 : (3 : ℤ) ∣ M 2 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc0
    rcases zmod3_cases (M 2 0 : ZMod 3) with hy | hy | hy
    · exact hy_nz hy
    · apply hnopair
      refine ⟨2, 0, -1, by decide, Or.inr rfl, ?_, ?_⟩
      · change ((3 : ℕ) : ℤ) ∣ _
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hy, h00]; decide
      · rw [h01, mul_zero, add_zero]; exact h21
    · apply hnopair
      refine ⟨2, 0, 1, by decide, Or.inl rfl, ?_, ?_⟩
      · change ((3 : ℕ) : ℤ) ∣ _
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hy, h00]; decide
      · rw [h01, one_mul, add_zero]; exact h21
  have hy3_nz : (M 3 0 : ZMod 3) ≠ 0 := by
    have h30 : M 3 0 = -M 2 0 := by linarith
    rw [h30]; push_cast; exact neg_ne_zero.mpr hy_nz
  have hd_nz : (M 3 1 : ZMod 3) ≠ 0 := by
    intro hd0
    have h31 : (3 : ℤ) ∣ M 3 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hd0
    rcases zmod3_cases (M 3 0 : ZMod 3) with hy | hy | hy
    · exact hy3_nz hy
    · apply hnopair
      refine ⟨3, 0, -1, by decide, Or.inr rfl, ?_, ?_⟩
      · change ((3 : ℕ) : ℤ) ∣ _
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hy, h00]; decide
      · rw [h01, mul_zero, add_zero]; exact h31
    · apply hnopair
      refine ⟨3, 0, 1, by decide, Or.inl rfl, ?_, ?_⟩
      · change ((3 : ℕ) : ℤ) ∣ _
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hy, h00]; decide
      · rw [h01, one_mul, add_zero]; exact h31
  have hsum_z : (M 2 1 : ZMod 3) + (M 3 1 : ZMod 3) = 1 := by
    have hm : (M 1 1 : ZMod 3) = ((M 2 1 + M 3 1 : ℤ) : ZMod 3) :=
      (ZMod.intCast_eq_intCast_iff _ _ 3).mpr hmod
    push_cast at hm
    rw [← hm, hb_mod]
  have hcd_mod : (M 2 1 : ZMod 3) = 2 ∧ (M 3 1 : ZMod 3) = 2 := by
    rcases zmod3_cases (M 2 1 : ZMod 3) with hc | hc | hc <;>
      rcases zmod3_cases (M 3 1 : ZMod 3) with hd | hd | hd
    · exact absurd hc hc_nz
    · exact absurd hc hc_nz
    · exact absurd hc hc_nz
    · exact absurd hd hd_nz
    · rw [hc, hd] at hsum_z; exact absurd hsum_z (by decide)
    · rw [hc, hd] at hsum_z; exact absurd hsum_z (by decide)
    · exact absurd hd hd_nz
    · rw [hc, hd] at hsum_z; exact absurd hsum_z (by decide)
    · exact ⟨hc, hd⟩
  have hy_ne0 : M 2 0 ≠ 0 := fun h ↦ hy_nz (by simp [h])
  have hM_eq := mat42_eq_canonical M h00 h01 h10 hsum0
  by_cases hy_pos : 1 ≤ M 2 0
  · rw [hM_eq]
    exact case_e1_canonical (M 1 1) (M 2 0) (M 2 1) (M 3 1) hb_mod
      hy_pos hy_nz hcd_mod.1 hcd_mod.2
  · have hy_neg_pos : 1 ≤ -M 2 0 := by omega
    have hsw : Equiv.swap (2 : Fin 4) 3 0 = 0 ∧ Equiv.swap (2 : Fin 4) 3 1 = 1 ∧
        Equiv.swap (2 : Fin 4) 3 2 = 3 ∧ Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
    let P := swapRowMatrix (2 : Fin 4) 3
    have hP := isSignedPermMatrix_swapRowMatrix (2 : Fin 4) 3
    have hPM : P * M =
        Matrix.of ![![1, 0], ![0, M 1 1], ![-M 2 0, M 3 1], ![-(-M 2 0), M 2 1]] := by
      ext i j
      rw [swapRowMatrix_mul_apply]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [hsw, h00, h01, h10, show M 3 0 = -M 2 0 by linarith]
    refine lift_color3_or_tri_left hP ?_
    rw [hPM]
    exact case_e1_canonical (M 1 1) (-M 2 0) (M 3 1) (M 2 1) hb_mod
      hy_neg_pos (by push_cast; exact neg_ne_zero.mpr hy_nz) hcd_mod.2 hcd_mod.1

/-- Case $e_1$ of Theorem 1.2: if a $4 \times 2$ matrix with no $3$-divisible row and no
$3$-divisible pair sum or difference collapses to a $3 \times 2$ matrix with first column $e_1$
satisfying the modified HNF congruence condition, then its SACG is $3$-colorable or the matrix
lies in `IsTriTriangleFour`. -/
theorem thm_main_case_e1 (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (hnopair : ¬ ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0)
    (hsum0 : M 2 0 + M 3 0 = 0)
    (hmod : M 1 1 ≡ M 2 1 + M 3 1 [ZMOD 3]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  have hb_nz : (M 1 1 : ZMod 3) ≠ 0 := fun h ↦
    hnodiv 1 ⟨h10 ▸ dvd_zero 3, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h⟩
  rcases zmod3_cases (M 1 1 : ZMod 3) with hb0 | hb1 | hb2
  · exact absurd hb0 hb_nz
  · exact case_e1_b_norm M hnodiv hnopair h00 h01 h10 hsum0 hmod hb1
  · let U := negColMatrix (1 : Fin 2)
    have hU : IsUnimodular U := isUnimodular_negColMatrix 1
    refine lift_color3_or_tri_right hU ?_
    have hnodiv' : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ (M * U) i 0 ∧ (3 : ℤ) ∣ (M * U) i 1) := by
      intro i ⟨h0, h1⟩
      apply hnodiv i
      simp only [U, mul_negColMatrix_apply, Fin.reduceEq, ↓reduceIte] at h0 h1
      exact ⟨h0, dvd_neg.mp h1⟩
    have hnopair' : ¬ ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
        (3 : ℤ) ∣ (M * U) i 0 + ε * (M * U) j 0 ∧
        (3 : ℤ) ∣ (M * U) i 1 + ε * (M * U) j 1 := by
      rintro ⟨i, j, ε, hij, hε, h30, h31⟩
      apply hnopair
      simp only [U, mul_negColMatrix_apply, Fin.reduceEq, ↓reduceIte] at h30 h31
      refine ⟨i, j, ε, hij, hε, h30, ?_⟩
      rw [show -M i 1 + ε * -M j 1 = -(M i 1 + ε * M j 1) by ring] at h31
      exact dvd_neg.mp h31
    have hmod' : (M * U) 1 1 ≡ (M * U) 2 1 + (M * U) 3 1 [ZMOD 3] := by
      simp only [U, mul_negColMatrix_apply, ↓reduceIte]
      rw [show -M 2 1 + -M 3 1 = -(M 2 1 + M 3 1) by ring]
      exact hmod.neg
    have hb1' : ((M * U) 1 1 : ZMod 3) = 1 := by
      simp only [U, mul_negColMatrix_apply, ↓reduceIte, Int.cast_neg]
      rw [hb2]; decide
    exact case_e1_b_norm (M * U) hnodiv' hnopair'
      (by simp [U, h00]) (by simp [U, h01]) (by simp [U, h10]) (by simp [U, hsum0]) hmod' hb1'

end Papers.arxiv_2511_10813
