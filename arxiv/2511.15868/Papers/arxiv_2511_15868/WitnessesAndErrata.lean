module

/- Source paper attribution (adapted work):
   Adapted from: Julio Guillen-Garcia, Manuel F. Fernández, Roberto Gallardo-Cava,
   "Generalizing the Eigenvalue Interlacing Theorem to Pseudo-Similarity Transformations",
   arXiv:2511.15868, https://arxiv.org/abs/2511.15868.
   Copyright © 2025 Julio Guillen-Garcia, Manuel F. Fernández, Roberto Gallardo-Cava.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2511_15868.PseudoSimilarity

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Benchmark Witnesses and Errata Disproofs for Pseudo-Similarity Interlacing

This module provides explicit `[RCLike 𝕜]`-polymorphic matrix witnesses verifying both the paper's
intended non-Hermitian, dimensionally-inflated regime and the exact scope boundaries of the
compiled preprint statements.

## Main declarations

- `Papers.arxiv_2511_15868.exists_pseudoSimilar_inflated_nonHermitian_interlaces`: concrete
  positive-definite `3 × 3` benchmark compressed via a rank-`2`, `3 × 4` matrix `H`
  (`K = 4 > N = 3`), yielding a non-Hermitian `4 × 4` pseudo-similar matrix whose nonzero
  eigenvalues `(1, 107 / 25)` match the Hermitian core `Qᴴ * P * Q` and interlace `(1, 3, 5)`.
- `Papers.arxiv_2511_15868.exists_errata_fullRank_indefinite_pseudoSimilar_zero`: rank-`1`,
  `2 × 2` matrix `H` and full-rank indefinite `P = diag(1, -1)` with `pseudoSimilar H P = 0` and
  vanishing core eigenvalue.
- `Papers.arxiv_2511_15868.exists_errata_fullColRank_indefinite_core_singular`: full-column-rank
  `3 × 2` matrix `H` (`L = K = 2`) and full-rank indefinite `P = diag(-2, 1, 4)` where
  `pseudoSimilar H P` is non-Hermitian with characteristic polynomial `X * (X - C 2)` and singular
  core `(Qᴴ * P * Q).det = 0`.
- `Papers.arxiv_2511_15868.exists_errata_rankDeficient_posDef_kernelZero_fails_bare_interlacing`:
  full-rank positive-definite `P = diag(2, 3)` and rank-`1`, `2 × 2` matrix `H` yielding Hermitian
  `T = pseudoSimilar H P = diag(0, 3)` that fails to interlace `P` across all `K = 2` eigenvalues
  because of its structural zero eigenvalue (`0 < 2`).
- `Papers.arxiv_2511_15868.exists_errata_strictlyDeflated_posDef_fails_bare_interlacing`:
  full-rank positive-definite `P = diag(2, 3, 4)` and rank-`1`, `3 × 2` matrix `H` (`K = 2 < N = 3`)
  yielding Hermitian `T = pseudoSimilar H P = diag(0, 3)` that fails to interlace `P` across all
  `K = 2` eigenvalues because of its structural zero eigenvalue (`0 < 2`).

## Source correspondence

- Inflated non-Hermitian regime (`main.tex`, Abstract and
  Conclusions): `Papers.arxiv_2511_15868.exists_pseudoSimilar_inflated_nonHermitian_interlaces`.
- Statement refinements for `\label{thm:main}`, Footnote 2, and Conclusions:
  `Papers.arxiv_2511_15868.exists_errata_fullRank_indefinite_pseudoSimilar_zero`,
  `Papers.arxiv_2511_15868.exists_errata_fullColRank_indefinite_core_singular`,
  `Papers.arxiv_2511_15868.exists_errata_rankDeficient_posDef_kernelZero_fails_bare_interlacing`,
  `Papers.arxiv_2511_15868.exists_errata_strictlyDeflated_posDef_fails_bare_interlacing`.

## Formalization Notes

- All four errata witnesses use concrete matrices over any `[RCLike 𝕜]` satisfying the paper's
  standing Hermitian and full-rank hypotheses on `P` (`IsUnit P.det`, `H ≠ 0`), showing why
  the `K - L` zero eigenvalues from `ker H` must be separated from the interlacing core and why an
  indefinite `P` can force core eigenvalues to vanish even when `H` has full column rank `L = K`.
-/

public section

open scoped ComplexOrder Matrix Polynomial

namespace Papers.arxiv_2511_15868

open Matrix

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isHermitian_diagonal_of_real {n : ℕ} (d : Fin n → ℝ) :
    (diagonal fun i : Fin n ↦ (d i : 𝕜)).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ by simp)

private lemma rank_eq_one_of_factor {m n : ℕ} (H : Matrix (Fin m) (Fin n) 𝕜)
    (u : Matrix (Fin m) (Fin 1) 𝕜) (v : Matrix (Fin 1) (Fin n) 𝕜) (huv : H = u * v)
    (l : Matrix (Fin 1) (Fin m) 𝕜) (r : Matrix (Fin n) (Fin 1) 𝕜) (hlr : l * H * r = 1) :
    H.rank = 1 := by
  refine le_antisymm ?_ ?_
  · calc H.rank = (u * v).rank := congrArg Matrix.rank huv
      _ ≤ u.rank := Matrix.rank_mul_le_left u v
      _ ≤ Fintype.card (Fin 1) := u.rank_le_card_width
      _ = 1 := Fintype.card_fin 1
  · calc 1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
      _ = (1 : Matrix (Fin 1) (Fin 1) 𝕜).rank := Matrix.rank_one.symm
      _ = (l * H * r).rank := congrArg Matrix.rank hlr.symm
      _ ≤ (l * H).rank := Matrix.rank_mul_le_left (l * H) r
      _ ≤ H.rank := Matrix.rank_mul_le_right l H

private lemma diag2_mono {a b : ℝ} (hab : a ≤ b) : Monotone (![a, b] : Fin 2 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma diag3_mono {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Monotone (![a, b, c] : Fin 3 → ℝ) :=
  fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [le_trans hab hbc]

private lemma eigenvaluesInc_eq_of_eq_diagonal {m : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) {d : Fin m → ℝ} (hd : Monotone d)
    (hreal : A = diagonal fun i : Fin m ↦ (d i : 𝕜))
    (i : Fin (Fintype.card (Fin m))) :
    hA.eigenvaluesInc i = d (Fin.cast (Fintype.card_fin m) i) := by
  have hD := hA.eigenvaluesInc_congr hreal (isHermitian_diagonal_of_real d)
  have hv := congrFun hD i
  rwa [IsHermitian.eigenvaluesInc_diagonal hd] at hv

/-- **Positive-definite, dimensionally-inflated, non-Hermitian benchmark witness**: for
`P = diag(1, 3, 5)` (`3 × 3`) and a rank-`2`, `3 × 4` matrix `H` (`3 < 4`), `pseudoSimilar H P`
is non-Hermitian (`4 × 4`) with characteristic polynomial `X ^ 2 * (X - C 1) * (X - C (107 / 25))`,
matching its `2 × 2` core `Qᴴ * P * Q` whose ascending eigenvalues `(1, 107 / 25)` interlace
`(1, 3, 5)`. -/
theorem exists_pseudoSimilar_inflated_nonHermitian_interlaces :
    ∃ (P : Matrix (Fin 3) (Fin 3) 𝕜) (H : Matrix (Fin 3) (Fin 4) 𝕜)
      (Q : Matrix (Fin 3) (Fin 2) 𝕜) (hP : P.PosDef) (hS : (Qᴴ * P * Q).IsHermitian),
      H.rank = 2 ∧ Fintype.card (Fin 3) < Fintype.card (Fin 4) ∧
      ¬ (pseudoSimilar H P).IsHermitian ∧
      Q.IsUnitaryCols ∧
      (pseudoSimilar H P).charpoly =
        Polynomial.X ^ 2 *
          ((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (107 / 25))) ∧
      (Qᴴ * P * Q).charpoly =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (107 / 25)) ∧
      hS.eigenvaluesInc ⟨0, by simp⟩ = 1 ∧
      hS.eigenvaluesInc ⟨1, by simp⟩ = 107 / 25 ∧
      hP.isHermitian.eigenvaluesInc ⟨0, by simp⟩ = 1 ∧
      hP.isHermitian.eigenvaluesInc ⟨1, by simp⟩ = 3 ∧
      hP.isHermitian.eigenvaluesInc ⟨2, by simp⟩ = 5 ∧
      Interlaces hS hP.isHermitian := by
  let P : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal ![(1 : 𝕜), 3, 5]
  let Q : Matrix (Fin 3) (Fin 2) 𝕜 :=
    Matrix.of ![![(1 : 𝕜), 0], ![0, 3 / 5], ![0, 4 / 5]]
  let R₀ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 : 𝕜), 1], ![0, 1]]
  let V : Matrix (Fin 4) (Fin 2) 𝕜 :=
    Matrix.of ![![(3 / 5 : 𝕜), 0], ![4 / 5, 0], ![0, 3 / 5], ![0, 4 / 5]]
  let H : Matrix (Fin 3) (Fin 4) 𝕜 := Q * R₀ * Vᴴ
  have hPpos : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQunit : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
    norm_num
  have hVunit : V.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] <;> norm_num
  have hRdet : IsUnit R₀.det := by
    rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
    simp [R₀]
  have hRinv : R₀⁻¹ = Matrix.of ![![(1 : 𝕜), -1], ![0, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hHrank : H.rank = 2 := by
    refine le_antisymm ?_ ?_
    · calc H.rank = ((Q * R₀) * Vᴴ).rank := rfl
        _ ≤ (Q * R₀).rank := Matrix.rank_mul_le_left (Q * R₀) Vᴴ
        _ ≤ Fintype.card (Fin 2) := (Q * R₀).rank_le_card_width
        _ = 2 := Fintype.card_fin 2
    · have hQHV : Qᴴ * H * V = R₀ := by
        calc Qᴴ * H * V = Qᴴ * (Q * R₀ * Vᴴ) * V := rfl
          _ = (Qᴴ * Q) * R₀ * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = R₀ := by
            rw [isUnitaryCols_iff.mp hQunit, isUnitaryCols_iff.mp hVunit,
              Matrix.one_mul, Matrix.mul_one]
      calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
        _ = R₀.rank := (Matrix.rank_of_det_ne_zero hRdet.ne_zero).symm
        _ = (Qᴴ * H * V).rank := congrArg Matrix.rank hQHV.symm
        _ ≤ (Qᴴ * H).rank := Matrix.rank_mul_le_left (Qᴴ * H) V
        _ ≤ H.rank := Matrix.rank_mul_le_right Qᴴ H
  have hQPQ : Qᴴ * P * Q = diagonal ![(1 : 𝕜), 107 / 25] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, P, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
    norm_num
  have hS : (Qᴴ * P * Q).IsHermitian := isHermitian_conjTranspose_mul_mul Q hPpos.isHermitian
  have hps : pseudoSimilar H P = V * (R₀⁻¹ * (Qᴴ * P * Q) * R₀) * Vᴴ :=
    pseudoSimilar_eq_of_unitaryCols_mul_mul_conjTranspose P rfl hQunit hRdet hVunit
  have hTcore : R₀⁻¹ * (Qᴴ * P * Q) * R₀ =
      Matrix.of ![![(1 : 𝕜), -82 / 25], ![0, 107 / 25]] := by
    rw [hRinv, hQPQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R₀, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
    norm_num
  have hNotHerm : ¬ (pseudoSimilar H P).IsHermitian := by
    intro hh
    have h02 := hh.apply 0 2
    have he02 : pseudoSimilar H P 0 2 = (-738 / 625 : 𝕜) := by
      rw [hps, hTcore]
      simp [V, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
    have he20 : pseudoSimilar H P 2 0 = 0 := by
      rw [hps, hTcore]
      simp [V, Matrix.mul_apply, Fin.sum_univ_two]
    rw [he02, he20, star_zero] at h02
    norm_num at h02
  have hcoreChar : (Qᴴ * P * Q).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (107 / 25)) := by
    rw [hQPQ, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  have hchar : (pseudoSimilar H P).charpoly =
      Polynomial.X ^ 2 *
        ((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (107 / 25))) := by
    rw [charpoly_pseudoSimilar_eq_pow_mul P rfl hQunit hRdet hVunit, Fintype.card_fin, hcoreChar]
  have hQPQreal : Qᴴ * P * Q = diagonal fun i : Fin 2 ↦ ((![(1 : ℝ), 107 / 25] i : ℝ) : 𝕜) := by
    rw [hQPQ]
    ext i j
    have h107 : (((107 / 25 : ℝ) : 𝕜)) = 107 / 25 := by push_cast; rfl
    fin_cases i <;> fin_cases j <;> simp [h107]
  have hPreal : P = diagonal fun i : Fin 3 ↦ ((![(1 : ℝ), 3, 5] i : ℝ) : 𝕜) := by
    ext i j
    have h3 : ((3 : ℝ) : 𝕜) = 3 := by push_cast; rfl
    have h5 : ((5 : ℝ) : 𝕜) = 5 := by push_cast; rfl
    fin_cases i <;> fin_cases j <;> simp [P, h3, h5]
  have hS0 : hS.eigenvaluesInc ⟨0, by simp⟩ = 1 := by
    simpa using eigenvaluesInc_eq_of_eq_diagonal hS (diag2_mono (by norm_num)) hQPQreal ⟨0, by simp⟩
  have hS1 : hS.eigenvaluesInc ⟨1, by simp⟩ = 107 / 25 := by
    simpa using eigenvaluesInc_eq_of_eq_diagonal hS (diag2_mono (by norm_num)) hQPQreal ⟨1, by simp⟩
  have hP0 : hPpos.isHermitian.eigenvaluesInc ⟨0, by simp⟩ = 1 := by
    simpa using eigenvaluesInc_eq_of_eq_diagonal hPpos.isHermitian
      (diag3_mono (by norm_num) (by norm_num)) hPreal ⟨0, by simp⟩
  have hP1 : hPpos.isHermitian.eigenvaluesInc ⟨1, by simp⟩ = 3 := by
    simpa using eigenvaluesInc_eq_of_eq_diagonal hPpos.isHermitian
      (diag3_mono (by norm_num) (by norm_num)) hPreal ⟨1, by simp⟩
  have hP2 : hPpos.isHermitian.eigenvaluesInc ⟨2, by simp⟩ = 5 := by
    simpa using eigenvaluesInc_eq_of_eq_diagonal hPpos.isHermitian
      (diag3_mono (by norm_num) (by norm_num)) hPreal ⟨2, by simp⟩
  exact ⟨P, H, Q, hPpos, hS, hHrank, by simp, hNotHerm, hQunit, hchar, hcoreChar,
    hS0, hS1, hP0, hP1, hP2, interlaces_of_isUnitaryCols hPpos.isHermitian hQunit⟩

/-- **Errata Witness A (indefinite full-rank `P` with vanishing pseudo-similar image and core)**:
over any `[RCLike 𝕜]`, for `P = diag(1, -1)` (Hermitian and full rank) and rank-`1`, `2 × 2`
matrix `H`, `pseudoSimilar H P = 0` (`charpoly = X ^ 2`), and the `1 × 1` core eigenvalue from
`pseudoSimilar_eigenvalues_interlace` vanishes. -/
theorem exists_errata_fullRank_indefinite_pseudoSimilar_zero :
    ∃ P H : Matrix (Fin 2) (Fin 2) 𝕜,
      P.IsHermitian ∧ IsUnit P.det ∧ H.rank = 1 ∧ H ≠ 0 ∧
      pseudoSimilar H P = 0 ∧ (pseudoSimilar H P).charpoly = Polynomial.X ^ 2 ∧
      ∀ (Q : Matrix (Fin 2) (Fin H.rank) 𝕜) (hS : (Qᴴ * P * Q).IsHermitian),
        (pseudoSimilar H P).charpoly =
          Polynomial.X ^ (Fintype.card (Fin 2) - H.rank) *
            ∏ j : Fin H.rank,
              (Polynomial.X -
                Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm j) : 𝕜)) →
        ∀ j : Fin (Fintype.card (Fin H.rank)), hS.eigenvaluesInc j = 0 := by
  let P : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(1 : 𝕜), -1]
  let H : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 : 𝕜), 0], ![1, 0]]
  have hP : P.IsHermitian := by
    have hPreal : P = diagonal fun i : Fin 2 ↦ ((![(1 : ℝ), -1] i : ℝ) : 𝕜) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P]
    rw [hPreal]
    exact isHermitian_diagonal_of_real _
  have hPdet : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  have hHrank : H.rank = 1 := by
    refine rank_eq_one_of_factor H (Matrix.of ![![(1 : 𝕜)], ![1]]) (Matrix.of ![![(1 : 𝕜), 0]])
      ?_ (Matrix.of ![![(1 : 𝕜), 0]]) (Matrix.of ![![(1 : 𝕜)], ![0]]) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply]
    · ext i j
      fin_cases i; fin_cases j
      simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have hHne : H ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [H] at h00
  let G : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 / 2 : 𝕜), 1 / 2], ![0, 0]]
  have hHpinv : H.pinv = G := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · have hHG : H * G = Matrix.of ![![(1 / 2 : 𝕜), 1 / 2], ![1 / 2, 1 / 2]] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [H, G, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hHG]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have hGH : G * H = Matrix.of ![![(1 : 𝕜), 0], ![0, 0]] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [H, G, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      rw [hGH]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  have hTzero : pseudoSimilar H P = 0 := by
    rw [pseudoSimilar_def, hHpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, G, P, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  have hcharZero : (pseudoSimilar H P).charpoly = Polynomial.X ^ 2 := by
    rw [hTzero, Matrix.charpoly_zero, Fintype.card_fin]
  refine ⟨P, H, hP, hPdet, hHrank, hHne, hTzero, hcharZero, ?_⟩
  intro Q hS hchar j
  rw [hcharZero, Fintype.card_fin, show 2 - H.rank = 1 by omega, pow_one] at hchar
  let j0 : Fin H.rank := ⟨0, by omega⟩
  have hprod : (∏ i : Fin H.rank, (Polynomial.X -
      Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm i) : 𝕜))) =
      Polynomial.X -
        Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm j0) : 𝕜) := by
    refine Finset.prod_eq_single j0 (fun b _ hb ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j0) h)
    exact absurd (Fin.ext (by have := b.2; omega) : b = j0) hb
  rw [hprod, pow_two] at hchar
  have hlin := mul_left_cancel₀ Polynomial.X_ne_zero hchar
  have hsub : Polynomial.C
      (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm j0) : 𝕜) = 0 := by
    have h0 := congrArg (fun p : Polynomial 𝕜 ↦ Polynomial.eval 0 p) hlin
    simpa using h0.symm
  rw [Polynomial.C_eq_zero, RCLike.ofReal_eq_zero] at hsub
  have hj : j = Fin.cast (Fintype.card_fin H.rank).symm j0 := by
    ext
    have hlt := j.2
    simp only [Fintype.card_fin, hHrank] at hlt
    simp only [Fin.val_cast]
    omega
  rw [hj]
  exact hsub

/-- **Errata Witness B (full-rank indefinite `P`, full-column-rank `H`, singular core)**:
over any `[RCLike 𝕜]`, `P = diag(-2, 1, 4)` (`IsUnit P.det`) and the `3 × 2` full-column-rank
matrix `H` (`H.rank = 2 = |Fin 2|`) produce non-Hermitian `pseudoSimilar H P` with
`(pseudoSimilar H P).charpoly = X * (X - C 2)` (only one nonzero eigenvalue despite `K = L = 2`)
and a singular `2 × 2` core `(Qᴴ * P * Q).det = 0`. -/
theorem exists_errata_fullColRank_indefinite_core_singular :
    ∃ (P : Matrix (Fin 3) (Fin 3) 𝕜) (H : Matrix (Fin 3) (Fin 2) 𝕜),
      P.IsHermitian ∧ IsUnit P.det ∧ H.rank = Fintype.card (Fin 2) ∧
      ¬ (pseudoSimilar H P).IsHermitian ∧
      (pseudoSimilar H P).charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) ∧
      ∀ (Q : Matrix (Fin 3) (Fin H.rank) 𝕜) (hS : (Qᴴ * P * Q).IsHermitian),
        (pseudoSimilar H P).charpoly =
          Polynomial.X ^ (Fintype.card (Fin 2) - H.rank) *
            ∏ j : Fin H.rank,
              (Polynomial.X -
                Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm j) : 𝕜)) →
        (Qᴴ * P * Q).det = 0 := by
  let P : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal ![(-2 : 𝕜), 1, 4]
  let H : Matrix (Fin 3) (Fin 2) 𝕜 := Matrix.of ![![(1 : 𝕜), 1], ![0, -4], ![-1, 1]]
  have hP : P.IsHermitian := by
    have hPreal : P = diagonal fun i : Fin 3 ↦ ((![(-2 : ℝ), 1, 4] i : ℝ) : 𝕜) := by
      ext i j
      have h2 : ((2 : ℝ) : 𝕜) = 2 := by push_cast; rfl
      have h4 : ((4 : ℝ) : 𝕜) = 4 := by push_cast; rfl
      fin_cases i <;> fin_cases j <;> simp [P, h2, h4]
    rw [hPreal]
    exact isHermitian_diagonal_of_real _
  have hPdet : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hHH : Hᴴ * H = diagonal ![(2 : 𝕜), 18] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;> norm_num
  have hHHdet : IsUnit (Hᴴ * H).det := by
    rw [hHH, isUnit_iff_ne_zero, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hHrank : H.rank = Fintype.card (Fin 2) := by
    refine le_antisymm H.rank_le_card_width ?_
    calc Fintype.card (Fin 2) = (Hᴴ * H).rank :=
          (Matrix.rank_of_det_ne_zero hHHdet.ne_zero).symm
      _ ≤ H.rank := Matrix.rank_mul_le_right Hᴴ H
  have hHHinv : (Hᴴ * H)⁻¹ = diagonal ![(1 / 2 : 𝕜), 1 / 18] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hHH]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hHpinv : H.pinv =
      Matrix.of ![![(1 / 2 : 𝕜), 0, -1 / 2], ![1 / 18, -2 / 9, 1 / 18]] := by
    have hinj := (isUnit_conjTranspose_mul_self_iff_mulVec_injective H).mp
      ((Matrix.isUnit_iff_isUnit_det _).mpr hHHdet)
    rw [pinv_eq_of_mulVec_injective hinj, hHHinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, map_ofNat] <;> norm_num
  have hT : pseudoSimilar H P = Matrix.of ![![(1 : 𝕜), -3], ![-1 / 3, 1]] := by
    rw [pseudoSimilar_def, hHpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, P, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three] <;> norm_num
  have hNotHerm : ¬ (pseudoSimilar H P).IsHermitian := by
    intro hh
    have h01 := hh.apply 0 1
    rw [hT] at h01
    simp only [of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_div₀, star_neg, star_one, star_ofNat] at h01
    norm_num at h01
  have hcharT : (pseudoSimilar H P).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
    rw [hT, Matrix.charpoly_fin_two]
    have htr : (Matrix.of ![![(1 : 𝕜), -3], ![-1 / 3, 1]]).trace = 2 := by
      simp [Matrix.trace, Fin.sum_univ_two]
      norm_num
    have hdet : (Matrix.of ![![(1 : 𝕜), -3], ![-1 / 3, 1]]).det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [htr, hdet, map_zero, add_zero, map_ofNat]
    ring
  refine ⟨P, H, hP, hPdet, hHrank, hNotHerm, hcharT, ?_⟩
  intro Q hS hchar
  have hHrank2 : H.rank = 2 := by simpa only [Fintype.card_fin] using hHrank
  rw [hcharT, Fintype.card_fin] at hchar
  rw [show 2 - H.rank = 0 by omega, pow_zero, one_mul] at hchar
  have hev := congrArg (fun p : Polynomial 𝕜 ↦ Polynomial.eval 0 p) hchar
  simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_C, zero_sub] at hev
  rw [eq_comm, Finset.prod_eq_zero_iff] at hev
  obtain ⟨j, _, hj⟩ := hev
  rw [neg_eq_zero, RCLike.ofReal_eq_zero] at hj
  by_contra hdet
  exact (pseudoSimilar_core_eigenvaluesInc_ne_zero_iff hS).mpr hdet _ hj

/-- **Errata Witness C (positive-definite `P`, Hermitian `T = pseudoSimilar H P` failing bare
`K`-eigenvalue interlacing)**: over any `[RCLike 𝕜]`, for `P = diag(2, 3)` and rank-`1` projection
`H = diag(0, 1)`, `T = pseudoSimilar H P = diag(0, 3)` is Hermitian, yet its smallest eigenvalue
`0` is strictly below `λ₀(P) = 2`, so `¬ Interlaces hT hP.isHermitian`. -/
theorem exists_errata_rankDeficient_posDef_kernelZero_fails_bare_interlacing :
    ∃ (P H : Matrix (Fin 2) (Fin 2) 𝕜) (hP : P.PosDef)
      (hT : (pseudoSimilar H P).IsHermitian),
      IsUnit P.det ∧ H.rank = 1 ∧ H ≠ 0 ∧
      pseudoSimilar H P = diagonal ![0, 3] ∧
      (pseudoSimilar H P).charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 3) ∧
      hT.eigenvaluesInc ⟨0, by simp⟩ = 0 ∧
      hP.isHermitian.eigenvaluesInc ⟨0, by simp⟩ = 2 ∧
      hT.eigenvaluesInc ⟨0, by simp⟩ < hP.isHermitian.eigenvaluesInc ⟨0, by simp⟩ ∧
      ¬ Interlaces hT hP.isHermitian := by
  let P : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(2 : 𝕜), 3]
  let H : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(0 : 𝕜), 0], ![0, 1]]
  have hPpos : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPdet : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  have hHrank : H.rank = 1 := by
    refine rank_eq_one_of_factor H (Matrix.of ![![(0 : 𝕜)], ![1]]) (Matrix.of ![![(0 : 𝕜), 1]])
      ?_ (Matrix.of ![![(0 : 𝕜), 1]]) (Matrix.of ![![(0 : 𝕜)], ![1]]) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply]
    · ext i j
      fin_cases i; fin_cases j
      simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have hHne : H ≠ 0 := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [H] at h11
  have hHH : H * H = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have hHherm : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hHpinv : H.pinv = H := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hHH, hHH]
    · rw [hHH, hHH]
    · rw [hHH]
      exact hHherm
    · rw [hHH]
      exact hHherm
  have hTeq : pseudoSimilar H P = diagonal ![(0 : 𝕜), 3] := by
    rw [pseudoSimilar_def, hHpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, P, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  have hTreal : pseudoSimilar H P = diagonal fun i : Fin 2 ↦ ((![(0 : ℝ), 3] i : ℝ) : 𝕜) := by
    rw [hTeq]
    ext i j
    have h3 : ((3 : ℝ) : 𝕜) = 3 := by push_cast; rfl
    fin_cases i <;> fin_cases j <;> simp [h3]
  have hT : (pseudoSimilar H P).IsHermitian := by
    rw [hTreal]
    exact isHermitian_diagonal_of_real _
  have hTchar : (pseudoSimilar H P).charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 3) := by
    rw [hTeq, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  have hPreal : P = diagonal fun i : Fin 2 ↦ ((![(2 : ℝ), 3] i : ℝ) : 𝕜) := by
    ext i j
    have h2 : ((2 : ℝ) : 𝕜) = 2 := by push_cast; rfl
    have h3 : ((3 : ℝ) : 𝕜) = 3 := by push_cast; rfl
    fin_cases i <;> fin_cases j <;> simp [P, h2, h3]
  have hT0 : hT.eigenvaluesInc ⟨0, by simp⟩ = 0 := by
    simpa using eigenvaluesInc_eq_of_eq_diagonal hT (diag2_mono (by norm_num)) hTreal ⟨0, by simp⟩
  have hP0 : hPpos.isHermitian.eigenvaluesInc ⟨0, by simp⟩ = 2 := by
    simpa using eigenvaluesInc_eq_of_eq_diagonal hPpos.isHermitian (diag2_mono (by norm_num))
      hPreal ⟨0, by simp⟩
  have hNotInter : ¬ Interlaces hT hPpos.isHermitian := by
    intro hinter
    have hlow := hinter.le_eigenvaluesInc ⟨0, by simp⟩
    rw [show Fin.castLE hinter.card_le ⟨0, by simp⟩ = ⟨0, by simp⟩ from rfl, hT0, hP0] at hlow
    norm_num at hlow
  exact ⟨P, H, hPpos, hT, hPdet, hHrank, hHne, hTeq, hTchar, hT0, hP0, by rw [hT0, hP0]; norm_num,
    hNotInter⟩

/-- **Errata Witness D (strictly deflated `K < N` with positive-definite `P` and Hermitian
`T = pseudoSimilar H P` failing bare `K`-eigenvalue interlacing)**: over any `[RCLike 𝕜]`, for
`P = diag(2, 3, 4)` (`3 × 3`) and the rank-`1`, `3 × 2` matrix `H` with `H 1 1 = 1` and `0`
elsewhere (`K = 2 < N = 3`), `T = pseudoSimilar H P = diag(0, 3)` is Hermitian, yet its smallest
eigenvalue `0` is strictly below `λ₀(P) = 2`, so `¬ Interlaces hT hP.isHermitian`. -/
theorem exists_errata_strictlyDeflated_posDef_fails_bare_interlacing :
    ∃ (P : Matrix (Fin 3) (Fin 3) 𝕜) (H : Matrix (Fin 3) (Fin 2) 𝕜)
      (hP : P.PosDef) (hT : (pseudoSimilar H P).IsHermitian),
      IsUnit P.det ∧ H.rank = 1 ∧ H ≠ 0 ∧ Fintype.card (Fin 2) < Fintype.card (Fin 3) ∧
      pseudoSimilar H P = diagonal ![0, 3] ∧
      (pseudoSimilar H P).charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 3) ∧
      hT.eigenvaluesInc ⟨0, by simp⟩ = 0 ∧
      hP.isHermitian.eigenvaluesInc ⟨0, by simp⟩ = 2 ∧
      hT.eigenvaluesInc ⟨0, by simp⟩ < hP.isHermitian.eigenvaluesInc ⟨0, by simp⟩ ∧
      ¬ Interlaces hT hP.isHermitian := by
  let P : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal ![(2 : 𝕜), 3, 4]
  let H : Matrix (Fin 3) (Fin 2) 𝕜 := Matrix.of ![![(0 : 𝕜), 0], ![0, 1], ![0, 0]]
  have hPpos : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPdet : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hHrank : H.rank = 1 := by
    refine rank_eq_one_of_factor H (Matrix.of ![![(0 : 𝕜)], ![1], ![0]])
      (Matrix.of ![![(0 : 𝕜), 1]]) ?_ (Matrix.of ![![(0 : 𝕜), 1, 0]])
      (Matrix.of ![![(0 : 𝕜)], ![1]]) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply]
    · ext i j
      fin_cases i; fin_cases j
      simp [H, Matrix.mul_apply]
  have hHne : H ≠ 0 := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [H] at h11
  let G : Matrix (Fin 2) (Fin 3) 𝕜 := Matrix.of ![![(0 : 𝕜), 0, 0], ![0, 1, 0]]
  have hHadj : Hᴴ = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, G]
  have hHpinv : H.pinv = Hᴴ := by
    rw [hHadj]
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, G, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, G, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [← hHadj]
      exact isHermitian_mul_conjTranspose_self H
    · rw [← hHadj]
      exact isHermitian_conjTranspose_mul_self H
  have hTeq : pseudoSimilar H P = diagonal ![(0 : 𝕜), 3] := by
    rw [pseudoSimilar_def, hHpinv, hHadj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, G, P, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three]
  have hTreal : pseudoSimilar H P = diagonal fun i : Fin 2 ↦ ((![(0 : ℝ), 3] i : ℝ) : 𝕜) := by
    rw [hTeq]
    ext i j
    have h3 : ((3 : ℝ) : 𝕜) = 3 := by push_cast; rfl
    fin_cases i <;> fin_cases j <;> simp [h3]
  have hT : (pseudoSimilar H P).IsHermitian := by
    rw [hTreal]
    exact isHermitian_diagonal_of_real _
  have hTchar : (pseudoSimilar H P).charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 3) := by
    rw [hTeq, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  have hPreal : P = diagonal fun i : Fin 3 ↦ ((![(2 : ℝ), 3, 4] i : ℝ) : 𝕜) := by
    ext i j
    have h2 : ((2 : ℝ) : 𝕜) = 2 := by push_cast; rfl
    have h3 : ((3 : ℝ) : 𝕜) = 3 := by push_cast; rfl
    have h4 : ((4 : ℝ) : 𝕜) = 4 := by push_cast; rfl
    fin_cases i <;> fin_cases j <;> simp [P, h2, h3, h4]
  have hT0 : hT.eigenvaluesInc ⟨0, by simp⟩ = 0 := by
    simpa using eigenvaluesInc_eq_of_eq_diagonal hT (diag2_mono (by norm_num)) hTreal ⟨0, by simp⟩
  have hP0 : hPpos.isHermitian.eigenvaluesInc ⟨0, by simp⟩ = 2 := by
    simpa using eigenvaluesInc_eq_of_eq_diagonal hPpos.isHermitian
      (diag3_mono (by norm_num) (by norm_num)) hPreal ⟨0, by simp⟩
  have hNotInter : ¬ Interlaces hT hPpos.isHermitian := by
    intro hinter
    have hlow := hinter.le_eigenvaluesInc ⟨0, by simp⟩
    rw [show Fin.castLE hinter.card_le ⟨0, by simp⟩ = ⟨0, by simp⟩ from rfl, hT0, hP0] at hlow
    norm_num at hlow
  exact ⟨P, H, hPpos, hT, hPdet, hHrank, hHne, by simp, hTeq, hTchar, hT0, hP0,
    by rw [hT0, hP0]; norm_num, hNotInter⟩

end Witnesses

end Papers.arxiv_2511_15868
