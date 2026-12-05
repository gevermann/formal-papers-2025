module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis, "Uniqueness for Some Mixed
   Problems of Nonlinear Elastostatics", arXiv:2504.09600, https://arxiv.org/abs/2504.09600.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.PrincipalStretches

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Signed von Neumann Inequality and Points of Convexity of Isotropic Energies

This module proves the signed von Neumann trace inequality over the proper rotation group
$\mathrm{Orth}_+$ and Šilhavý's characterization of points of convexity of $C^2$ isotropic
stored-energy functions on $\mathrm{Lin}_+$ in terms of convexity and pairwise nondecreasing
partial derivatives of their symmetric principal-stretch representations.

## Main declarations

- `Papers.«arxiv-2504.09600».frobInner_piolaStress_le_sum_mul_principalStretches`: signed von
Neumann trace
  bound $\langle S(F_0), F \rangle_{\mathrm{F}} \le \sum_i \sigma_i^0 \lambda_i(F)$ on
  $\mathrm{Lin}_+$.
- `Papers.«arxiv-2504.09600».stretchPartial_ge_of_isStretchConvexAt`,
  `Papers.«arxiv-2504.09600».isConvexAt_iff_stretchConvexAt_and_pairwiseNondecreasingAt`,
  `Papers.«arxiv-2504.09600».stretchPartial_ge_of_isConvexAt`: partial-derivative ordering and
  Šilhavý's
  necessary and sufficient conditions for $F_0 \in \mathrm{Lin}_+$ to be a point of convexity of
  an isotropic stored energy $W$.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 4 (`\label{s4}`), `\label{l6}`, `\eqref{ss2}`, `\eqref{ord}`, `\eqref{wf}`:
  `Papers.«arxiv-2504.09600».frobInner_piolaStress_le_sum_mul_principalStretches`,
  `Papers.«arxiv-2504.09600».stretchPartial_ge_of_isStretchConvexAt`,
  `Papers.«arxiv-2504.09600».isConvexAt_iff_stretchConvexAt_and_pairwiseNondecreasingAt`,
  `Papers.«arxiv-2504.09600».stretchPartial_ge_of_isConvexAt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff Topology

private lemma sum_two_ite {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b : ℝ) :
    (∑ k : Fin N, if k = i then a else if k = j then b else 0) = a + b := by
  have hsplit : ∀ k : Fin N,
      (if k = i then a else if k = j then b else 0) =
        (if k = i then a else 0) + (if k = j then b else 0) := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simp [hij]
    · simp [hki]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

private lemma isCompact_orthPos (N : ℕ) : IsCompact (orthPos N) := by
  have hclosed : IsClosed (orthPos N) := by
    have heq : orthPos N =
        {R : Matrix (Fin N) (Fin N) ℝ | Rᵀ * R = 1} ∩ {R | R.det = 1} := by
      ext R; simp
    rw [heq]
    exact (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id)
      continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hclosed (isBounded_iff_forall_norm_le.mpr ?_)
  refine ⟨√(N : ℝ), fun R hR ↦ ?_⟩
  have hsq : ‖R‖ ^ 2 = (N : ℝ) := by
    rw [← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_def,
      mul_transpose_of_mem_orthPos hR, Matrix.trace_one, Fintype.card_fin]
  have hle : ‖R‖ ^ 2 ≤ (√(N : ℝ)) ^ 2 := by
    rw [hsq, Real.sq_sqrt (Nat.cast_nonneg N)]
  exact (sq_le_sq₀ (norm_nonneg R) (Real.sqrt_nonneg _)).mp hle

private noncomputable def givensRot {N : ℕ} (i j : Fin N) (θ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r s ↦
    if r = i ∧ s = i then Real.cos θ
    else if r = i ∧ s = j then -Real.sin θ
    else if r = j ∧ s = i then Real.sin θ
    else if r = j ∧ s = j then Real.cos θ
    else if r = s then 1
    else 0

private lemma givensRot_apply_self_fst {N : ℕ} (i j : Fin N) (θ : ℝ) :
    givensRot (N := N) i j θ i i = Real.cos θ := by
  simp [givensRot]

private lemma givensRot_apply_fst_snd {N : ℕ} {i j : Fin N} (hij : i ≠ j) (θ : ℝ) :
    givensRot (N := N) i j θ i j = -Real.sin θ := by
  simp [givensRot, hij.symm]

private lemma givensRot_apply_snd_fst {N : ℕ} {i j : Fin N} (hij : i ≠ j) (θ : ℝ) :
    givensRot (N := N) i j θ j i = Real.sin θ := by
  simp [givensRot, hij.symm]

private lemma givensRot_apply_self_snd {N : ℕ} {i j : Fin N} (hij : i ≠ j) (θ : ℝ) :
    givensRot (N := N) i j θ j j = Real.cos θ := by
  simp [givensRot, hij.symm]

private lemma givensRot_apply_row_ne {N : ℕ} {i j r s : Fin N} (hri : r ≠ i) (hrj : r ≠ j)
    (θ : ℝ) :
    givensRot (N := N) i j θ r s = if r = s then 1 else 0 := by
  simp [givensRot, hri, hrj]

private lemma givensRot_apply_col_ne {N : ℕ} {i j r s : Fin N} (hci : s ≠ i) (hcj : s ≠ j)
    (θ : ℝ) :
    givensRot (N := N) i j θ r s = if r = s then 1 else 0 := by
  simp [givensRot, hci, hcj]

private lemma givensRot_mem_orthPos {N : ℕ} {i j : Fin N} (hij : i ≠ j) (θ : ℝ) :
    givensRot i j θ ∈ orthPos N := by
  let e : Fin 2 ⊕ {k : Fin N // k ≠ i ∧ k ≠ j} ≃ Fin N :=
    { toFun := Sum.elim (Fin.cons i (Fin.cons j finZeroElim)) Subtype.val
      invFun := fun k ↦
        if hki : k = i then Sum.inl 0
        else if hkj : k = j then Sum.inl 1
        else Sum.inr ⟨k, hki, hkj⟩
      left_inv := by
        rintro (a | ⟨k, hki, hkj⟩)
        · fin_cases a <;> simp [hij.symm]
        · simp [hki, hkj]
      right_inv := fun k ↦ by
        rcases eq_or_ne k i with rfl | hki
        · simp
        · rcases eq_or_ne k j with rfl | hkj
          · simp [hij.symm]
          · simp [hki, hkj] }
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
  have hB_orth : Bᵀ * B = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  have hB_det : B.det = 1 := by
    simp [B, Matrix.det_fin_two]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h_reind : givensRot i j θ = Matrix.reindex e e (Matrix.fromBlocks B 0 0 1) := by
    ext r s
    obtain ⟨u, rfl⟩ := e.surjective r
    obtain ⟨v, rfl⟩ := e.surjective s
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases u with ar | ⟨kr, hkri, hkrj⟩ <;> rcases v with as | ⟨ks, hksi, hksj⟩
    · fin_cases ar <;> fin_cases as <;>
        simp [e, B, givensRot, hij, hij.symm]
    · fin_cases ar
      · change givensRot i j θ i ks = 0
        rw [givensRot_apply_col_ne hksi hksj]; simp [hksi.symm]
      · change givensRot i j θ j ks = 0
        rw [givensRot_apply_col_ne hksi hksj]; simp [hksj.symm]
    · fin_cases as
      · simp [e, givensRot, hkri, hkrj]
      · simp [e, givensRot, hkri, hkrj]
    · simp [e, givensRot, hkri, hkrj, Subtype.ext_iff, Matrix.one_apply]
  rw [mem_orthPos_iff]
  refine ⟨?_, ?_⟩
  · rw [h_reind]
    calc (Matrix.reindex e e (Matrix.fromBlocks B 0 0 1))ᵀ *
            Matrix.reindex e e (Matrix.fromBlocks B 0 0 1)
        = Matrix.reindex e e
            ((Matrix.fromBlocks B 0 0 (1 : Matrix {k : Fin N // k ≠ i ∧ k ≠ j} _ ℝ))ᵀ *
              Matrix.fromBlocks B 0 0 1) := by
            simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      _ = Matrix.reindex e e 1 := by
            rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
            simp [hB_orth, Matrix.fromBlocks_one]
      _ = 1 := by simp
  · rw [h_reind, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hB_det, Matrix.det_one,
      mul_one]

private lemma hasDerivAt_givensRot {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    HasDerivAt (givensRot (N := N) i j) (Matrix.single j i 1 - Matrix.single i j 1) 0 := by
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.single j i 1 - Matrix.single i j 1
  have h_row : ∀ row : Fin N, HasDerivAt (fun θ ↦ givensRot (N := N) i j θ row) (D row) 0 := by
    intro row
    refine hasDerivAt_pi.mpr fun col ↦ ?_
    change HasDerivAt (fun θ ↦ givensRot (N := N) i j θ row col)
      (Matrix.single j i (1 : ℝ) row col - Matrix.single i j (1 : ℝ) row col) 0
    by_cases hri : row = i
    · by_cases hci : col = i
      · have hL : (fun θ ↦ givensRot (N := N) i j θ row col) = Real.cos := by
          ext θ; rw [hri, hci, givensRot_apply_self_fst]
        have hR : Matrix.single j i (1 : ℝ) row col - Matrix.single i j (1 : ℝ) row col =
            -Real.sin 0 := by
          rw [hri, hci]; simp [hij.symm]
        rw [hL, hR]; exact Real.hasDerivAt_cos 0
      · by_cases hcj : col = j
        · have hL : (fun θ ↦ givensRot (N := N) i j θ row col) = fun θ ↦ -Real.sin θ := by
            ext θ; rw [hri, hcj, givensRot_apply_fst_snd hij]
          have hR : Matrix.single j i (1 : ℝ) row col - Matrix.single i j (1 : ℝ) row col =
              -Real.cos 0 := by
            rw [hri, hcj]; simp [hij.symm]
          rw [hL, hR]; exact (Real.hasDerivAt_sin 0).neg
        · have hL : (fun θ ↦ givensRot (N := N) i j θ row col) = fun _ ↦ (0 : ℝ) := by
            ext θ; rw [givensRot_apply_col_ne hci hcj, hri]; simp [Ne.symm hci]
          have hR : Matrix.single j i (1 : ℝ) row col - Matrix.single i j (1 : ℝ) row col = 0 := by
            simp [Ne.symm hci, Ne.symm hcj]
          rw [hL, hR]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · by_cases hrj : row = j
      · by_cases hci : col = i
        · have hL : (fun θ ↦ givensRot (N := N) i j θ row col) = Real.sin := by
            ext θ; rw [hrj, hci, givensRot_apply_snd_fst hij]
          have hR : Matrix.single j i (1 : ℝ) row col - Matrix.single i j (1 : ℝ) row col =
              Real.cos 0 := by
            rw [hrj, hci]; simp [hij]
          rw [hL, hR]; exact Real.hasDerivAt_sin 0
        · by_cases hcj : col = j
          · have hL : (fun θ ↦ givensRot (N := N) i j θ row col) = Real.cos := by
              ext θ; rw [hrj, hcj, givensRot_apply_self_snd hij]
            have hR : Matrix.single j i (1 : ℝ) row col - Matrix.single i j (1 : ℝ) row col =
                -Real.sin 0 := by
              rw [hrj, hcj]; simp [Matrix.single_apply]
            rw [hL, hR]; exact Real.hasDerivAt_cos 0
          · have hL : (fun θ ↦ givensRot (N := N) i j θ row col) = fun _ ↦ (0 : ℝ) := by
              ext θ; rw [givensRot_apply_col_ne hci hcj, hrj]; simp [Ne.symm hcj]
            have hR :
                Matrix.single j i (1 : ℝ) row col - Matrix.single i j (1 : ℝ) row col = 0 := by
              simp [Ne.symm hci, Ne.symm hcj]
            rw [hL, hR]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · have hL : (fun θ ↦ givensRot (N := N) i j θ row col) =
            fun _ ↦ if row = col then (1 : ℝ) else 0 := by
          ext θ; exact givensRot_apply_row_ne hri hrj θ
        have hR : Matrix.single j i (1 : ℝ) row col - Matrix.single i j (1 : ℝ) row col = 0 := by
          simp [Ne.symm hri, Ne.symm hrj]
        rw [hL, hR]; exact hasDerivAt_const (0 : ℝ) _
  exact hasDerivAt_pi.mpr h_row

private lemma givensRot_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    givensRot (N := N) i j 0 = 1 := by
  ext row col
  by_cases hri : row = i
  · by_cases hci : col = i
    · rw [hri, hci, givensRot_apply_self_fst]; simp
    · by_cases hcj : col = j
      · rw [hri, hcj, givensRot_apply_fst_snd hij, Matrix.one_apply_ne hij]; simp
      · rw [givensRot_apply_col_ne hci hcj, Matrix.one_apply]
  · by_cases hrj : row = j
    · by_cases hci : col = i
      · rw [hrj, hci, givensRot_apply_snd_fst hij, Matrix.one_apply_ne hij.symm]; simp
      · by_cases hcj : col = j
        · rw [hrj, hcj, givensRot_apply_self_snd hij]; simp
        · rw [givensRot_apply_col_ne hci hcj, Matrix.one_apply]
    · rw [givensRot_apply_row_ne hri hrj, Matrix.one_apply]

private lemma givensRot_pi {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    givensRot (N := N) i j Real.pi =
      Matrix.diagonal (Function.update (Function.update (1 : Fin N → ℝ) i (-1)) j (-1)) := by
  ext row col
  by_cases hri : row = i
  · by_cases hci : col = i
    · rw [hri, hci, givensRot_apply_self_fst, Matrix.diagonal_apply_eq]; simp [hij]
    · by_cases hcj : col = j
      · rw [hri, hcj, givensRot_apply_fst_snd hij, Matrix.diagonal_apply_ne _ hij]; simp
      · rw [givensRot_apply_col_ne hci hcj, hri, Matrix.diagonal_apply_ne _ (Ne.symm hci)]
        simp [Ne.symm hci]
  · by_cases hrj : row = j
    · by_cases hci : col = i
      · rw [hrj, hci, givensRot_apply_snd_fst hij, Matrix.diagonal_apply_ne _ hij.symm]; simp
      · by_cases hcj : col = j
        · rw [hrj, hcj, givensRot_apply_self_snd hij, Matrix.diagonal_apply_eq]; simp
        · rw [givensRot_apply_col_ne hci hcj, hrj, Matrix.diagonal_apply_ne _ (Ne.symm hcj)]
          simp [Ne.symm hcj]
    · rw [givensRot_apply_row_ne hri hrj]
      by_cases hrc : row = col
      · rw [hrc, Matrix.diagonal_apply_eq]
        simp [hrc ▸ hrj, hrc ▸ hri]
      · rw [Matrix.diagonal_apply_ne _ hrc]
        simp [hrc]

private lemma givensRot_pi_div_two_apply {N : ℕ} {i j : Fin N} (hij : i ≠ j) (row col : Fin N) :
    givensRot i j (Real.pi / 2) row col =
      if row = i ∧ col = j then -1
      else if row = j ∧ col = i then 1
      else if row ≠ i ∧ row ≠ j ∧ row = col then 1
      else 0 := by
  by_cases hri : row = i
  · by_cases hci : col = i
    · rw [hri, hci, givensRot_apply_self_fst]; simp [hij]
    · by_cases hcj : col = j
      · rw [hri, hcj, givensRot_apply_fst_snd hij]; simp
      · rw [givensRot_apply_col_ne hci hcj, hri]; simp [Ne.symm hci, hcj, hij]
  · by_cases hrj : row = j
    · by_cases hci : col = i
      · rw [hrj, hci, givensRot_apply_snd_fst hij]; simp [hij.symm]
      · by_cases hcj : col = j
        · rw [hrj, hcj, givensRot_apply_self_snd hij]; simp [hij.symm]
        · rw [givensRot_apply_col_ne hci hcj, hrj]; simp [Ne.symm hcj, hci, hij.symm]
    · rw [givensRot_apply_row_ne hri hrj]
      simp [hri, hrj]

private lemma givensRot_pi_div_two_conj_diagonal {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (d : Fin N → ℝ) :
    givensRot i j (Real.pi / 2) * Matrix.diagonal d * (givensRot i j (Real.pi / 2))ᵀ =
      Matrix.diagonal (d ∘ Equiv.swap i j) := by
  ext row col
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, givensRot_pi_div_two_apply hij]
  by_cases hri : row = i
  · rw [Finset.sum_eq_single j]
    · by_cases hcr : col = row
      · rw [hcr, hri]; simp
      · rw [Matrix.diagonal_apply_ne _ (Ne.symm hcr)]
        have hci : col ≠ i := fun h ↦ hcr (h.trans hri.symm)
        by_cases hcj : col = j <;> simp [hri, hci, hcj, hij.symm]
    · intro k _ hkj; simp [hri, hkj, hij]
    · simp
  · by_cases hrj : row = j
    · rw [Finset.sum_eq_single i]
      · by_cases hcr : col = row
        · rw [hcr, hrj]; simp [hij.symm]
        · rw [Matrix.diagonal_apply_ne _ (Ne.symm hcr)]
          have hcj : col ≠ j := fun h ↦ hcr (h.trans hrj.symm)
          by_cases hci : col = i <;> simp [hrj, hci, hcj, hij]
      · intro k _ hki; simp [hrj, hki, hij.symm]
      · simp
    · rw [Finset.sum_eq_single row]
      · by_cases hrc : row = col
        · rw [← hrc]; simp [hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]
        · rw [Matrix.diagonal_apply_ne _ hrc]
          by_cases hci : col = i
          · simp [hri, hrj, hci]
          · by_cases hcj : col = j
            · simp [hri, hrj, hcj]
            · simp [hri, hrj, hci, hcj, Ne.symm hrc]
      · intro k _ hkr; simp [hri, hrj, hkr.symm]
      · simp

private lemma givensRot_pi_div_two_mul_diagonal_mul_self {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (d : Fin N → ℝ) :
    givensRot i j (Real.pi / 2) * Matrix.diagonal d * givensRot i j (Real.pi / 2) =
      Matrix.diagonal (fun k ↦
        if k = i then -d j else if k = j then -d i else d k) := by
  ext row col
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, givensRot_pi_div_two_apply hij]
  by_cases hri : row = i
  · rw [Finset.sum_eq_single j]
    · by_cases hcr : col = row
      · rw [hcr, hri]; simp [hij]
      · rw [Matrix.diagonal_apply_ne _ (Ne.symm hcr)]
        have hci : col ≠ i := fun h ↦ hcr (h.trans hri.symm)
        by_cases hcj : col = j <;> simp [hri, hci, hcj, hij.symm]
    · intro k _ hkj; simp [hri, hkj, hij]
    · simp
  · by_cases hrj : row = j
    · rw [Finset.sum_eq_single i]
      · by_cases hcr : col = row
        · rw [hcr, hrj]; simp [hij.symm]
        · rw [Matrix.diagonal_apply_ne _ (Ne.symm hcr)]
          have hcj : col ≠ j := fun h ↦ hcr (h.trans hrj.symm)
          by_cases hci : col = i <;> simp [hrj, hci, hcj, hij]
      · intro k _ hki; simp [hrj, hki, hij.symm]
      · simp
    · rw [Finset.sum_eq_single row]
      · by_cases hrc : row = col
        · rw [← hrc]; simp [hri, hrj]
        · rw [Matrix.diagonal_apply_ne _ hrc]
          by_cases hci : col = i
          · simp [hri, hrj, hci]
          · by_cases hcj : col = j
            · simp [hri, hrj, hcj]
            · simp [hri, hrj, hci, hcj, hrc]
      · intro k _ hkr; simp [hri, hrj, hkr.symm]
      · simp

private lemma trace_diagonal_mul_orthPos_orbit_le_strict {N : ℕ}
    {σ μ : Fin N → ℝ}
    (hσ_strict : StrictAnti σ)
    (hσ_pair : ∀ i j : Fin N, i ≠ j → 0 < σ i + σ j)
    (hμ_pos : ∀ i, 0 < μ i)
    (hμ_anti : Antitone μ)
    {U₀ V₀ : Matrix (Fin N) (Fin N) ℝ}
    (hU₀ : U₀ ∈ orthPos N) (hV₀ : V₀ ∈ orthPos N) :
    (Matrix.diagonal σ * (U₀ * Matrix.diagonal μ * V₀)).trace ≤ ∑ i : Fin N, σ i * μ i := by
  let S : Set (Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) :=
    orthPos N ×ˢ orthPos N
  have hS_comp : IsCompact S := (isCompact_orthPos N).prod (isCompact_orthPos N)
  have hS_ne : S.Nonempty := ⟨(1, 1), one_mem_orthPos N, one_mem_orthPos N⟩
  let f : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ → ℝ :=
    fun p ↦ (Matrix.diagonal σ * (p.1 * Matrix.diagonal μ * p.2)).trace
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact (continuous_const.matrix_mul
      ((continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd)).matrix_trace
  obtain ⟨⟨U, V⟩, ⟨hU, hV⟩, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont.continuousOn
  let M : Matrix (Fin N) (Fin N) ℝ := U * Matrix.diagonal μ * V
  have h0_le : f (U₀, V₀) ≤ f (U, V) := hmax ⟨hU₀, hV₀⟩
  have hM_offdiag : ∀ i j : Fin N, i ≠ j → M i j = 0 := by
    intro i j hij
    let J : Matrix (Fin N) (Fin N) ℝ := Matrix.single j i 1 - Matrix.single i j 1
    let φL : ℝ → ℝ := fun θ ↦ (Matrix.diagonal σ * (givensRot i j θ * M)).trace
    have hφL_max : IsLocalMax φL 0 := by
      refine Filter.Eventually.of_forall fun θ ↦ ?_
      have hmem : (givensRot i j θ * U, V) ∈ S :=
        ⟨mul_mem_orthPos (givensRot_mem_orthPos hij θ) hU, hV⟩
      have hval : f (givensRot i j θ * U, V) ≤ f (U, V) := hmax hmem
      simpa only [f, M, φL, givensRot_zero hij, Matrix.one_mul, Matrix.mul_assoc] using hval
    let hL_lin : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun G ↦ (Matrix.diagonal σ * (G * M)).trace
          map_add' := fun G₁ G₂ ↦ by rw [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c G ↦ by
            simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul] }
    have hφL_deriv : HasDerivAt φL (hL_lin J) 0 := by
      have h_eq : φL = hL_lin ∘ givensRot i j := rfl
      rw [h_eq]
      exact hL_lin.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_givensRot hij)
    have hL_zero : (Matrix.diagonal σ * (J * M)).trace = 0 := by
      have h_eq : (Matrix.diagonal σ * (J * M)).trace = hL_lin J := rfl
      rw [h_eq, ← hφL_deriv.deriv]
      exact hφL_max.deriv_eq_zero
    let φR : ℝ → ℝ := fun θ ↦ (Matrix.diagonal σ * (M * givensRot i j θ)).trace
    have hφR_max : IsLocalMax φR 0 := by
      refine Filter.Eventually.of_forall fun θ ↦ ?_
      have hmem : (U, V * givensRot i j θ) ∈ S :=
        ⟨hU, mul_mem_orthPos hV (givensRot_mem_orthPos hij θ)⟩
      have hval : f (U, V * givensRot i j θ) ≤ f (U, V) := hmax hmem
      simpa only [f, M, φR, givensRot_zero hij, Matrix.mul_one, Matrix.mul_assoc] using hval
    let hR_lin : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun G ↦ (Matrix.diagonal σ * (M * G)).trace
          map_add' := fun G₁ G₂ ↦ by rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c G ↦ by
            simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul] }
    have hφR_deriv : HasDerivAt φR (hR_lin J) 0 := by
      have h_eq : φR = hR_lin ∘ givensRot i j := rfl
      rw [h_eq]
      exact hR_lin.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_givensRot hij)
    have hR_zero : (Matrix.diagonal σ * (M * J)).trace = 0 := by
      have h_eq : (Matrix.diagonal σ * (M * J)).trace = hR_lin J := rfl
      rw [h_eq, ← hφR_deriv.deriv]
      exact hφR_max.deriv_eq_zero
    have h_tr_single_L (a b : Fin N) :
        (Matrix.diagonal σ * (Matrix.single a b (1 : ℝ) * M)).trace = σ a * M b a := by
      calc (Matrix.diagonal σ * (Matrix.single a b (1 : ℝ) * M)).trace
          = ∑ k : Fin N, σ k * (Matrix.single a b (1 : ℝ) * M) k k := by
              simp [Matrix.trace, Matrix.diagonal_mul]
        _ = σ a * (Matrix.single a b (1 : ℝ) * M) a a := by
              rw [Finset.sum_eq_single a]
              · intro k _ hka
                rw [Matrix.mul_apply]
                have h0 : ∑ x : Fin N, Matrix.single a b (1 : ℝ) k x * M x k = 0 :=
                  Finset.sum_eq_zero fun x _ ↦ by
                    simp only [Matrix.single_apply, hka.symm, false_and, ↓reduceIte, zero_mul]
                rw [h0, mul_zero]
              · simp
        _ = σ a * M b a := by
              rw [Matrix.mul_apply, Finset.sum_eq_single b]
              · simp
              · intro x _ hxb
                simp only [Matrix.single_apply, hxb.symm, and_false, ↓reduceIte, zero_mul]
              · simp
    have h_tr_single_R (a b : Fin N) :
        (Matrix.diagonal σ * (M * Matrix.single a b (1 : ℝ))).trace = σ b * M b a := by
      calc (Matrix.diagonal σ * (M * Matrix.single a b (1 : ℝ))).trace
          = ∑ k : Fin N, σ k * (M * Matrix.single a b (1 : ℝ)) k k := by
              simp [Matrix.trace, Matrix.diagonal_mul]
        _ = σ b * (M * Matrix.single a b (1 : ℝ)) b b := by
              rw [Finset.sum_eq_single b]
              · intro k _ hkb
                rw [Matrix.mul_apply]
                have h0 : ∑ x : Fin N, M k x * Matrix.single a b (1 : ℝ) x k = 0 :=
                  Finset.sum_eq_zero fun x _ ↦ by
                    simp only [Matrix.single_apply, hkb.symm, and_false, ↓reduceIte, mul_zero]
                rw [h0, mul_zero]
              · simp
        _ = σ b * M b a := by
              rw [Matrix.mul_apply, Finset.sum_eq_single a]
              · simp
              · intro x _ hxa
                simp only [Matrix.single_apply, hxa.symm, false_and, ↓reduceIte, mul_zero]
              · simp
    have h_eq1 : σ j * M i j - σ i * M j i = 0 := by
      simpa only [J, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, h_tr_single_L] using hL_zero
    have h_eq2 : σ i * M i j - σ j * M j i = 0 := by
      simpa only [J, Matrix.mul_sub, Matrix.trace_sub, h_tr_single_R] using hR_zero
    have h_diff_sq : (σ i ^ 2 - σ j ^ 2) * M i j = 0 := by
      linear_combination -σ j * h_eq1 + σ i * h_eq2
    have h_abs_ne : σ i ^ 2 - σ j ^ 2 ≠ 0 := by
      have h_ord : σ i ≠ σ j := by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (hσ_strict hlt).ne'
        · exact absurd rfl hij
        · exact (hσ_strict hgt).ne
      have h_sum_ne : σ i + σ j ≠ 0 := (hσ_pair i j hij).ne'
      intro hsq0
      have hfac : (σ i - σ j) * (σ i + σ j) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hsub | hsum
      · exact h_ord (sub_eq_zero.mp hsub)
      · exact h_sum_ne hsum
    exact (mul_eq_zero.mp h_diff_sq).resolve_left h_abs_ne
  let d : Fin N → ℝ := fun k ↦ M k k
  have hM_diag : M = Matrix.diagonal d := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [d]
    · rw [hM_offdiag i j hij, Matrix.diagonal_apply_ne _ hij]
  have h_tr_eq (x : Fin N → ℝ) :
      (Matrix.diagonal σ * Matrix.diagonal x).trace = ∑ k : Fin N, σ k * x k := by
    simp [Matrix.trace, Matrix.diagonal_mul_diagonal]
  have h_rhs : f (U, V) = ∑ k : Fin N, σ k * d k := by
    dsimp only [f]
    change (Matrix.diagonal σ * M).trace = _
    rw [hM_diag, h_tr_eq]
  have hd_prod_pos : 0 < ∏ k : Fin N, d k := by
    have hdetM : M.det = ∏ k : Fin N, μ k := by
      simp only [M, Matrix.det_mul, (mem_orthPos_iff.mp hU).2, (mem_orthPos_iff.mp hV).2,
        Matrix.det_diagonal, one_mul, mul_one]
    rw [hM_diag, Matrix.det_diagonal] at hdetM
    rw [hdetM]
    exact Finset.prod_pos fun k _ ↦ hμ_pos k
  have hd_ne_zero : ∀ k : Fin N, d k ≠ 0 :=
    fun k hk ↦ hd_prod_pos.ne' (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have h_no_two_neg : ∀ i j : Fin N, i ≠ j → ¬ (d i < 0 ∧ d j < 0) := by
    rintro i j hij ⟨hdi, hdj⟩
    have hmem1 : (givensRot i j Real.pi * U, V) ∈ S :=
      ⟨mul_mem_orthPos (givensRot_mem_orthPos hij Real.pi) hU, hV⟩
    have hle1 : f (givensRot i j Real.pi * U, V) ≤ f (U, V) := hmax hmem1
    let d₁ : Fin N → ℝ := fun k ↦
      (Function.update (Function.update (1 : Fin N → ℝ) i (-1)) j (-1)) k * d k
    have h_lhs1 : f (givensRot i j Real.pi * U, V) = ∑ k : Fin N, σ k * d₁ k := by
      dsimp only [f]
      have hmul : givensRot i j Real.pi * U * Matrix.diagonal μ * V = Matrix.diagonal d₁ := by
        calc givensRot i j Real.pi * U * Matrix.diagonal μ * V
            = givensRot i j Real.pi * M := by simp only [M, Matrix.mul_assoc]
          _ = Matrix.diagonal d₁ := by
              rw [hM_diag, givensRot_pi hij, Matrix.diagonal_mul_diagonal]
      rw [hmul, h_tr_eq]
    rw [h_lhs1, h_rhs] at hle1
    have h_diff1 : (∑ k : Fin N, σ k * d₁ k) - (∑ k : Fin N, σ k * d k) =
        -2 * (σ i * d i + σ j * d j) := by
      rw [← Finset.sum_sub_distrib]
      have hterm (k : Fin N) :
          σ k * d₁ k - σ k * d k =
            if k = i then -2 * (σ i * d i)
            else if k = j then -2 * (σ j * d j)
            else 0 := by
        rcases eq_or_ne k j with rfl | hkj
        · simp [d₁, hij.symm]; ring
        · rcases eq_or_ne k i with rfl | hki
          · simp [d₁, hkj]; ring
          · simp [d₁, hkj, hki]
      simp_rw [hterm]
      rw [sum_two_ite hij]
      ring
    have hmem2 : (givensRot i j (Real.pi / 2) * U, V * givensRot i j (Real.pi / 2)) ∈ S :=
      ⟨mul_mem_orthPos (givensRot_mem_orthPos hij (Real.pi / 2)) hU,
        mul_mem_orthPos hV (givensRot_mem_orthPos hij (Real.pi / 2))⟩
    have hle2 : f (givensRot i j (Real.pi / 2) * U, V * givensRot i j (Real.pi / 2)) ≤ f (U, V) :=
      hmax hmem2
    let d₂ : Fin N → ℝ := fun k ↦ if k = i then -d j else if k = j then -d i else d k
    have h_lhs2 : f (givensRot i j (Real.pi / 2) * U, V * givensRot i j (Real.pi / 2)) =
        ∑ k : Fin N, σ k * d₂ k := by
      dsimp only [f]
      have hmul : givensRot i j (Real.pi / 2) * U * Matrix.diagonal μ *
          (V * givensRot i j (Real.pi / 2)) = Matrix.diagonal d₂ := by
        calc givensRot i j (Real.pi / 2) * U * Matrix.diagonal μ *
              (V * givensRot i j (Real.pi / 2))
            = givensRot i j (Real.pi / 2) * M * givensRot i j (Real.pi / 2) := by
                simp only [M, Matrix.mul_assoc]
          _ = Matrix.diagonal d₂ := by
                rw [hM_diag]
                exact givensRot_pi_div_two_mul_diagonal_mul_self hij d
      rw [hmul, h_tr_eq]
    rw [h_lhs2, h_rhs] at hle2
    have h_diff2 : (∑ k : Fin N, σ k * d₂ k) - (∑ k : Fin N, σ k * d k) =
        -(σ i * (d i + d j) + σ j * (d i + d j)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm (k : Fin N) :
          σ k * d₂ k - σ k * d k =
            if k = i then -(σ i * (d i + d j))
            else if k = j then -(σ j * (d i + d j))
            else 0 := by
        rcases eq_or_ne k i with rfl | hki
        · simp [d₂]; ring
        · rcases eq_or_ne k j with rfl | hkj
          · simp [d₂, hki]; ring
          · simp [d₂, hki, hkj]
      simp_rw [hterm]
      rw [sum_two_ite hij]
      ring
    have hpair := hσ_pair i j hij
    have hneg_sum : 0 < -d i - d j := by linarith
    have hpos_prod : 0 < (σ i + σ j) * (-d i - d j) := mul_pos hpair hneg_sum
    linarith
  have hd_pos : ∀ k : Fin N, 0 < d k := by
    intro k
    rcases lt_or_gt_of_ne (hd_ne_zero k) with hneg | hpos
    · exfalso
      have huniq : ∀ m : Fin N, m ≠ k → 0 < d m := by
        intro m hmk
        rcases lt_or_gt_of_ne (hd_ne_zero m) with hm_neg | hm_pos
        · exact False.elim (h_no_two_neg k m hmk.symm ⟨hneg, hm_neg⟩)
        · exact hm_pos
      have hrest_pos : 0 < ∏ m ∈ Finset.univ.erase k, d m :=
        Finset.prod_pos fun m hm ↦ huniq m (Finset.ne_of_mem_erase hm)
      have hprod_eq : ∏ m : Fin N, d m = d k * ∏ m ∈ Finset.univ.erase k, d m :=
        (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ k)).symm
      nlinarith
    · exact hpos
  have hd_anti : Antitone d := by
    intro i j hij_le
    rcases hij_le.eq_or_lt with rfl | hij_lt
    · exact le_rfl
    have hij : i ≠ j := hij_lt.ne
    have hmem : (givensRot i j (Real.pi / 2) * U, V * (givensRot i j (Real.pi / 2))ᵀ) ∈ S :=
      ⟨mul_mem_orthPos (givensRot_mem_orthPos hij (Real.pi / 2)) hU,
        mul_mem_orthPos hV (transpose_mem_orthPos (givensRot_mem_orthPos hij (Real.pi / 2)))⟩
    have hle : f (givensRot i j (Real.pi / 2) * U, V * (givensRot i j (Real.pi / 2))ᵀ) ≤
        f (U, V) := hmax hmem
    have h_lhs : f (givensRot i j (Real.pi / 2) * U, V * (givensRot i j (Real.pi / 2))ᵀ) =
        ∑ k : Fin N, σ k * (d (Equiv.swap i j k)) := by
      dsimp only [f]
      have hmul : givensRot i j (Real.pi / 2) * U * Matrix.diagonal μ *
          (V * (givensRot i j (Real.pi / 2))ᵀ) = Matrix.diagonal (d ∘ Equiv.swap i j) := by
        calc givensRot i j (Real.pi / 2) * U * Matrix.diagonal μ *
              (V * (givensRot i j (Real.pi / 2))ᵀ)
            = givensRot i j (Real.pi / 2) * M * (givensRot i j (Real.pi / 2))ᵀ := by
                simp only [M, Matrix.mul_assoc]
          _ = Matrix.diagonal (d ∘ Equiv.swap i j) := by
                rw [hM_diag]
                exact givensRot_pi_div_two_conj_diagonal hij d
      rw [hmul, h_tr_eq]; rfl
    rw [h_lhs, h_rhs] at hle
    have h_diff : (∑ k : Fin N, σ k * d (Equiv.swap i j k)) - (∑ k : Fin N, σ k * d k) =
        (σ i - σ j) * (d j - d i) := by
      rw [← Finset.sum_sub_distrib]
      have hterm (k : Fin N) :
          σ k * d (Equiv.swap i j k) - σ k * d k =
            if k = i then σ i * (d j - d i)
            else if k = j then σ j * (d i - d j)
            else 0 := by
        rcases eq_or_ne k i with rfl | hki
        · simp [Equiv.swap_apply_left]; ring
        · rcases eq_or_ne k j with rfl | hkj
          · simp [Equiv.swap_apply_right, hki]; ring
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
      simp_rw [hterm]
      rw [sum_two_ite hij]
      ring
    have hσ_gt : 0 < σ i - σ j := sub_pos.mpr (hσ_strict hij_lt)
    nlinarith
  have hd_eq_μ : d = μ := by
    have h1 : principalStretches M = μ := by
      rw [principalStretches_mul_orthPos (Matrix.diagonal μ) hU hV]
      exact principalStretches_diagonal_of_nonneg_of_antitone (fun i ↦ (hμ_pos i).le) hμ_anti
    have h2 : principalStretches M = d := by
      rw [hM_diag]
      exact principalStretches_diagonal_of_nonneg_of_antitone (fun i ↦ (hd_pos i).le) hd_anti
    exact h2.symm.trans h1
  calc (Matrix.diagonal σ * (U₀ * Matrix.diagonal μ * V₀)).trace
      = f (U₀, V₀) := rfl
    _ ≤ f (U, V) := h0_le
    _ = ∑ i : Fin N, σ i * μ i := by rw [h_rhs, hd_eq_μ]

/-- Signed von Neumann trace inequality over $\mathrm{Orth}_+$: for a $C^2$ isotropic stored-energy
function $W$ and $F_0 \in \mathrm{Lin}_+$ whose principal stress derivatives
$\sigma_i^0 = \partial_i \Phi(\lambda(F_0))$ are ordered like $\lambda_i(F_0)$ and satisfy
$\sigma_i^0 + \sigma_j^0 \ge 0$ for $i \ne j$, every $F \in \mathrm{Lin}_+$ satisfies
$\langle S(F_0), F \rangle_{\mathrm{F}} \le \sum_{i=0}^{N-1} \sigma_i^0 \lambda_i(F)$. -/
theorem frobInner_piolaStress_le_sum_mul_principalStretches {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {F₀ F : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W) (hF₀ : F₀ ∈ linPos N)
    (hord : ∀ i j : Fin N, principalStretches F₀ i ≥ principalStretches F₀ j →
      stretchPartial (stretchRep W) (principalStretches F₀) i ≥
        stretchPartial (stretchRep W) (principalStretches F₀) j)
    (hpair : IsPairwiseNondecreasingAt (stretchRep W) (principalStretches F₀))
    (hF : F ∈ linPos N) :
    Matrix.frobInner (piolaStress W F₀) F ≤
      ∑ i : Fin N,
        stretchPartial (stretchRep W) (principalStretches F₀) i * principalStretches F i := by
  let σ : Fin N → ℝ := stretchPartial (stretchRep W) (principalStretches F₀)
  let μ : Fin N → ℝ := principalStretches F
  have hσ_anti : Antitone σ :=
    fun i j hij ↦ hord i j (antitone_principalStretches F₀ hij)
  have hμ_pos : ∀ i, 0 < μ i := mem_posOrthant_iff.mp (principalStretches_mem_posOrthant hF)
  have hμ_anti : Antitone μ := antitone_principalStretches F
  obtain ⟨Q₀, hQ₀, R₀, hR₀, -, hS₀⟩ := exists_orthPos_svd_and_piolaStress hW hiso hF₀
  obtain ⟨Q, hQ, R, hR, hF_svd⟩ := exists_orthPos_svd hF
  let U₁ : Matrix (Fin N) (Fin N) ℝ := Q₀ᵀ * Q
  let V₁ : Matrix (Fin N) (Fin N) ℝ := R * R₀ᵀ
  have hU₁ : U₁ ∈ orthPos N := mul_mem_orthPos (transpose_mem_orthPos hQ₀) hQ
  have hV₁ : V₁ ∈ orthPos N := mul_mem_orthPos hR (transpose_mem_orthPos hR₀)
  have hfrob_eq : Matrix.frobInner (piolaStress W F₀) F =
      (Matrix.diagonal σ * (U₁ * Matrix.diagonal μ * V₁)).trace := by
    rw [Matrix.frobInner_comm, Matrix.frobInner_def, hS₀, hF_svd]
    change ((Q * Matrix.diagonal μ * R) * (Q₀ * Matrix.diagonal σ * R₀)ᵀ).trace = _
    calc ((Q * Matrix.diagonal μ * R) * (Q₀ * Matrix.diagonal σ * R₀)ᵀ).trace
        = ((Q * Matrix.diagonal μ * R * R₀ᵀ) * (Matrix.diagonal σ * Q₀ᵀ)).trace := by
            simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = ((Matrix.diagonal σ * Q₀ᵀ) * (Q * Matrix.diagonal μ * R * R₀ᵀ)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal σ * (U₁ * Matrix.diagonal μ * V₁)).trace := by
            simp only [U₁, V₁, Matrix.mul_assoc]
  rw [hfrob_eq]
  have h_eps : ∀ ε : ℝ, 0 < ε →
      (Matrix.diagonal σ * (U₁ * Matrix.diagonal μ * V₁)).trace ≤
        (∑ i : Fin N, σ i * μ i) +
          ε * ∑ i : Fin N, ((N : ℝ) - (i : ℝ)) * (μ i - (U₁ * Matrix.diagonal μ * V₁) i i) := by
    intro ε hε
    let σ_ε : Fin N → ℝ := fun k ↦ σ k + ε * ((N : ℝ) - (k : ℝ))
    have hσ_ε_strict : StrictAnti σ_ε := by
      intro i j hij
      have h1 : σ j ≤ σ i := hσ_anti hij.le
      have h2 : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      dsimp only [σ_ε]
      nlinarith
    have hσ_ε_pair : ∀ i j : Fin N, i ≠ j → 0 < σ_ε i + σ_ε j := by
      intro i j hij
      have h1 : 0 ≤ σ i + σ j := isPairwiseNondecreasingAt_iff.mp hpair i j hij
      have hi_lt : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr i.isLt
      have hj_lt : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr j.isLt
      dsimp only [σ_ε]
      nlinarith
    have hbound := trace_diagonal_mul_orthPos_orbit_le_strict hσ_ε_strict hσ_ε_pair
      hμ_pos hμ_anti hU₁ hV₁
    have hlhs : (Matrix.diagonal σ_ε * (U₁ * Matrix.diagonal μ * V₁)).trace =
        (Matrix.diagonal σ * (U₁ * Matrix.diagonal μ * V₁)).trace +
          ε * ∑ i : Fin N, ((N : ℝ) - (i : ℝ)) * (U₁ * Matrix.diagonal μ * V₁) i i := by
      simp only [σ_ε, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hrhs : ∑ i : Fin N, σ_ε i * μ i =
        (∑ i : Fin N, σ i * μ i) + ε * ∑ i : Fin N, ((N : ℝ) - (i : ℝ)) * μ i := by
      simp only [σ_ε, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hsub : ε * ∑ i : Fin N, ((N : ℝ) - (i : ℝ)) * (μ i - (U₁ * Matrix.diagonal μ * V₁) i i) =
        ε * (∑ i : Fin N, ((N : ℝ) - (i : ℝ)) * μ i) -
          ε * ∑ i : Fin N, ((N : ℝ) - (i : ℝ)) * (U₁ * Matrix.diagonal μ * V₁) i i := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  let C : ℝ := ∑ i : Fin N, ((N : ℝ) - (i : ℝ)) * (μ i - (U₁ * Matrix.diagonal μ * V₁) i i)
  have htend : Tendsto (fun ε : ℝ ↦ (∑ i : Fin N, σ i * μ i) + ε * C)
      (𝓝[>] 0) (𝓝 (∑ i : Fin N, σ i * μ i)) := by
    have hc : Continuous (fun ε : ℝ ↦ (∑ i : Fin N, σ i * μ i) + ε * C) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall h_eps))

/-- At any point of convexity $\mu_0 \in \mathbb{R}_+^N$ of the symmetric stretch representation
$\Phi = \text{`stretchRep W`}$ of a $C^2$ isotropic stored-energy function $W$, the partial
derivatives inherit the ordering of the stretches: $\mu_{0,i} \ge \mu_{0,j}$ implies
$\partial_i \Phi(\mu_0) \ge \partial_j \Phi(\mu_0)$. -/
theorem stretchPartial_ge_of_isStretchConvexAt {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {μ₀ : Fin N → ℝ} (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W)
    (hconv : IsStretchConvexAt (stretchRep W) μ₀) {i j : Fin N} (hij : μ₀ i ≥ μ₀ j) :
    stretchPartial (stretchRep W) μ₀ i ≥ stretchPartial (stretchRep W) μ₀ j := by
  obtain ⟨hμ₀, hsub⟩ := isStretchConvexAt_iff.mp hconv
  have hsymm : IsSymmetricStretchFn (stretchRep W) := isSymmetricStretchFn_stretchRep hiso
  rcases eq_or_ne i j with rfl | hne_idx
  · exact le_rfl
  rcases hij.eq_or_lt with heq_val | hgt_val
  · let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun μ ↦ μ ∘ Equiv.swap i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hL_μ₀ : L μ₀ = μ₀ := by
      ext k
      change μ₀ (Equiv.swap i j k) = μ₀ k
      rcases eq_or_ne k i with rfl | hki
      · simp [Equiv.swap_apply_left, heq_val]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [Equiv.swap_apply_right, heq_val]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have h_ev : ∀ᶠ μ in 𝓝 μ₀, stretchRep W (L μ) = stretchRep W μ := by
      filter_upwards [(isOpen_posOrthant N).mem_nhds hμ₀] with μ hμ
      exact isSymmetricStretchFn_iff.mp hsymm μ hμ (Equiv.swap i j)
    have hfd_base : HasFDerivAt (stretchRep W) (fderiv ℝ (stretchRep W) μ₀) μ₀ :=
      (((contDiffOn_stretchRep hW).contDiffAt ((isOpen_posOrthant N).mem_nhds hμ₀)).differentiableAt
        (by decide)).hasFDerivAt
    have hf1 : HasFDerivAt (stretchRep W ∘ L) ((fderiv ℝ (stretchRep W) μ₀).comp L) μ₀ := by
      have hfd' : HasFDerivAt (stretchRep W) (fderiv ℝ (stretchRep W) (L μ₀)) (L μ₀) := by
        rw [hL_μ₀]; exact hfd_base
      simpa only [hL_μ₀] using hfd'.comp μ₀ L.hasFDerivAt
    have hf2 : HasFDerivAt (stretchRep W ∘ L) (fderiv ℝ (stretchRep W) μ₀) μ₀ :=
      hfd_base.congr_of_eventuallyEq h_ev
    have h_app := ContinuousLinearMap.ext_iff.mp (hf1.unique hf2) (Pi.single j 1)
    have hL_single : L (Pi.single j (1 : ℝ)) = Pi.single i (1 : ℝ) := by
      ext k
      dsimp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply]
      rcases eq_or_ne k i with rfl | hki
      · simp [Equiv.swap_apply_left]
      have hne' : Equiv.swap i j k ≠ j := by
        intro h
        apply hki
        have := congrArg (Equiv.swap i j) h
        simpa using this
      simp [hne', hki]
    have h_comp : ((fderiv ℝ (stretchRep W) μ₀).comp L) (Pi.single j 1) =
        fderiv ℝ (stretchRep W) μ₀ (Pi.single i 1) := by
      change fderiv ℝ (stretchRep W) μ₀ (L (Pi.single j 1)) = _
      rw [hL_single]
    rw [h_comp] at h_app
    rw [stretchPartial_apply, stretchPartial_apply, h_app]
  · let μ' : Fin N → ℝ := μ₀ ∘ Equiv.swap i j
    have hμ'_mem : μ' ∈ posOrthant N := comp_perm_mem_posOrthant hμ₀ (Equiv.swap i j)
    have h_ineq := hsub μ' hμ'_mem
    rw [isSymmetricStretchFn_iff.mp hsymm μ₀ hμ₀ (Equiv.swap i j), sub_self,
      fderiv_eq_sum_stretchPartial] at h_ineq
    have h_sum : ∑ k : Fin N, stretchPartial (stretchRep W) μ₀ k * (μ' - μ₀) k =
        (stretchPartial (stretchRep W) μ₀ j - stretchPartial (stretchRep W) μ₀ i) *
          (μ₀ i - μ₀ j) := by
      have hterm (k : Fin N) :
          stretchPartial (stretchRep W) μ₀ k * (μ' - μ₀) k =
            if k = i then stretchPartial (stretchRep W) μ₀ i * (μ₀ j - μ₀ i)
            else if k = j then stretchPartial (stretchRep W) μ₀ j * (μ₀ i - μ₀ j)
            else 0 := by
        rcases eq_or_ne k i with rfl | hki
        · simp [μ', Equiv.swap_apply_left]
        · rcases eq_or_ne k j with rfl | hkj
          · simp [μ', Equiv.swap_apply_right, hki]
          · simp [μ', Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
      simp_rw [hterm]
      rw [sum_two_ite hne_idx]
      ring
    rw [h_sum] at h_ineq
    have hpos : 0 < μ₀ i - μ₀ j := sub_pos.mpr hgt_val
    nlinarith

/-- Šilhavý's characterization of points of convexity for $C^2$ isotropic stored-energy functions:
$F_0 \in \mathrm{Lin}_+$ is a point of convexity of $W$ on $\mathrm{Lin}_+$ if and only if
$\lambda(F_0)$ is a point of convexity of $\Phi = \text{`stretchRep W`}$ on $\mathbb{R}_+^N$ and
$\Phi$ satisfies the pairwise nondecreasing condition
$\partial_i \Phi(\lambda(F_0)) + \partial_j \Phi(\lambda(F_0)) \ge 0$ for all $i \ne j$. -/
theorem isConvexAt_iff_stretchConvexAt_and_pairwiseNondecreasingAt {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W) (hF₀ : F₀ ∈ linPos N) :
    IsConvexAt W F₀ ↔
      IsStretchConvexAt (stretchRep W) (principalStretches F₀) ∧
        IsPairwiseNondecreasingAt (stretchRep W) (principalStretches F₀) := by
  let μ₀ : Fin N → ℝ := principalStretches F₀
  have hμ₀ : μ₀ ∈ posOrthant N := principalStretches_mem_posOrthant hF₀
  obtain ⟨Q₀, hQ₀, R₀, hR₀, hF₀_svd, hS₀_svd⟩ := exists_orthPos_svd_and_piolaStress hW hiso hF₀
  have h_frob_diag (d : Fin N → ℝ) :
      Matrix.frobInner (piolaStress W F₀) (Q₀ * Matrix.diagonal d * R₀) =
        ∑ k : Fin N, stretchPartial (stretchRep W) μ₀ k * d k := by
    rw [Matrix.frobInner_def, hS₀_svd]
    calc ((Q₀ * Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * R₀) *
            (Q₀ * Matrix.diagonal d * R₀)ᵀ).trace
        = ((Q₀ * Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * (R₀ * R₀ᵀ) *
            Matrix.diagonal d) * Q₀ᵀ).trace := by
            simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = (Q₀ᵀ * (Q₀ * Matrix.diagonal (stretchPartial (stretchRep W) μ₀) *
            Matrix.diagonal d)).trace := by
            rw [mul_transpose_of_mem_orthPos hR₀, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = ((Q₀ᵀ * Q₀) * Matrix.diagonal (stretchPartial (stretchRep W) μ₀) *
            Matrix.diagonal d).trace := by
            simp only [Matrix.mul_assoc]
      _ = ∑ k : Fin N, stretchPartial (stretchRep W) μ₀ k * d k := by
            rw [(mem_orthPos_iff.mp hQ₀).1, Matrix.one_mul]
            simp [Matrix.trace, Matrix.diagonal_mul_diagonal]
  have h_frob_self : Matrix.frobInner (piolaStress W F₀) F₀ =
      ∑ k : Fin N, stretchPartial (stretchRep W) μ₀ k * μ₀ k := by
    conv_lhs => rhs; rw [hF₀_svd]
    exact h_frob_diag μ₀
  constructor
  · intro hconv
    have hW_ineq := (isConvexAt_iff.mp hconv).2
    refine ⟨isStretchConvexAt_iff.mpr ⟨hμ₀, fun μ hμ ↦ ?_⟩,
      isPairwiseNondecreasingAt_iff.mpr fun i j hij ↦ ?_⟩
    · let A : Matrix (Fin N) (Fin N) ℝ := Q₀ * Matrix.diagonal μ * R₀
      have hA : A ∈ linPos N :=
        mul_mem_linPos_of_orthPos (diagonal_mem_linPos_of_mem_posOrthant hμ) hQ₀ hR₀
      have hineq := hW_ineq A hA
      have hWA : W A = stretchRep W μ := by
        dsimp only [A]
        rw [isIsotropicEnergy_iff.mp hiso (Matrix.diagonal μ)
          (diagonal_mem_linPos_of_mem_posOrthant hμ) Q₀ hQ₀ R₀ hR₀, stretchRep_apply]
      have hWF₀ : W F₀ = stretchRep W μ₀ := eq_stretchRep_principalStretches hiso hF₀
      change stretchRep W μ - stretchRep W μ₀ ≥ fderiv ℝ (stretchRep W) μ₀ (μ - μ₀)
      rw [hWA, hWF₀, Matrix.frobInner_sub_right, h_frob_diag μ, h_frob_self,
        ← Finset.sum_sub_distrib] at hineq
      rw [fderiv_eq_sum_stretchPartial]
      have hsum_eq : ∑ k : Fin N,
          (stretchPartial (stretchRep W) μ₀ k * μ k -
            stretchPartial (stretchRep W) μ₀ k * μ₀ k) =
          ∑ k : Fin N, stretchPartial (stretchRep W) μ₀ k * (μ - μ₀) k :=
        Finset.sum_congr rfl fun k _ ↦ by simp [mul_sub]
      linarith
    · let P₁ : Matrix (Fin N) (Fin N) ℝ := givensRot i j Real.pi
      have hP₁ : P₁ ∈ orthPos N := givensRot_mem_orthPos hij Real.pi
      let d₁ : Fin N → ℝ :=
        fun k ↦ (Function.update (Function.update (1 : Fin N → ℝ) i (-1)) j (-1)) k * μ₀ k
      have hP₁_diag : P₁ * Matrix.diagonal μ₀ = Matrix.diagonal d₁ := by
        dsimp only [P₁]
        rw [givensRot_pi hij, Matrix.diagonal_mul_diagonal]
      let A₁ : Matrix (Fin N) (Fin N) ℝ := (Q₀ * P₁) * Matrix.diagonal μ₀ * R₀
      have hA₁ : A₁ ∈ linPos N :=
        mul_mem_linPos_of_orthPos (diagonal_mem_linPos_of_mem_posOrthant hμ₀)
          (mul_mem_orthPos hQ₀ hP₁) hR₀
      have hWA₁ : W A₁ = W F₀ := by
        dsimp only [A₁]
        rw [isIsotropicEnergy_iff.mp hiso (Matrix.diagonal μ₀)
          (diagonal_mem_linPos_of_mem_posOrthant hμ₀) (Q₀ * P₁) (mul_mem_orthPos hQ₀ hP₁) R₀ hR₀,
          eq_stretchRep_principalStretches hiso hF₀, stretchRep_apply]
      have hA₁_eq : A₁ = Q₀ * Matrix.diagonal d₁ * R₀ := by
        dsimp only [A₁]
        rw [Matrix.mul_assoc Q₀ P₁, hP₁_diag]
      have hineq1 := hW_ineq A₁ hA₁
      rw [hWA₁, sub_self, Matrix.frobInner_sub_right, hA₁_eq, h_frob_diag d₁, h_frob_self,
        ← Finset.sum_sub_distrib] at hineq1
      have hsum1 : ∑ k : Fin N,
          (stretchPartial (stretchRep W) μ₀ k * d₁ k -
            stretchPartial (stretchRep W) μ₀ k * μ₀ k) =
          -2 * (stretchPartial (stretchRep W) μ₀ i * μ₀ i +
            stretchPartial (stretchRep W) μ₀ j * μ₀ j) := by
        have hterm (k : Fin N) :
            stretchPartial (stretchRep W) μ₀ k * d₁ k -
              stretchPartial (stretchRep W) μ₀ k * μ₀ k =
              if k = i then -2 * (stretchPartial (stretchRep W) μ₀ i * μ₀ i)
              else if k = j then -2 * (stretchPartial (stretchRep W) μ₀ j * μ₀ j)
              else 0 := by
          rcases eq_or_ne k j with rfl | hkj
          · simp [d₁, hij.symm]; ring
          · rcases eq_or_ne k i with rfl | hki
            · simp [d₁, hkj]; ring
            · simp [d₁, hkj, hki]
        simp_rw [hterm]
        rw [sum_two_ite hij]; ring
      rw [hsum1] at hineq1
      let P₂ : Matrix (Fin N) (Fin N) ℝ := givensRot i j (Real.pi / 2)
      have hP₂ : P₂ ∈ orthPos N := givensRot_mem_orthPos hij (Real.pi / 2)
      let d₂ : Fin N → ℝ := fun k ↦ if k = i then -μ₀ j else if k = j then -μ₀ i else μ₀ k
      let A₂ : Matrix (Fin N) (Fin N) ℝ := (Q₀ * P₂) * Matrix.diagonal μ₀ * (P₂ * R₀)
      have hA₂ : A₂ ∈ linPos N :=
        mul_mem_linPos_of_orthPos (diagonal_mem_linPos_of_mem_posOrthant hμ₀)
          (mul_mem_orthPos hQ₀ hP₂) (mul_mem_orthPos hP₂ hR₀)
      have hWA₂ : W A₂ = W F₀ := by
        rw [isIsotropicEnergy_iff.mp hiso (Matrix.diagonal μ₀)
          (diagonal_mem_linPos_of_mem_posOrthant hμ₀)
          (Q₀ * P₂) (mul_mem_orthPos hQ₀ hP₂) (P₂ * R₀) (mul_mem_orthPos hP₂ hR₀),
          eq_stretchRep_principalStretches hiso hF₀, stretchRep_apply]
      have hA₂_eq : A₂ = Q₀ * Matrix.diagonal d₂ * R₀ := by
        calc (Q₀ * P₂) * Matrix.diagonal μ₀ * (P₂ * R₀)
            = Q₀ * (P₂ * Matrix.diagonal μ₀ * P₂) * R₀ := by simp only [Matrix.mul_assoc]
          _ = Q₀ * Matrix.diagonal d₂ * R₀ := by
                rw [givensRot_pi_div_two_mul_diagonal_mul_self hij μ₀]
      have hineq2 := hW_ineq A₂ hA₂
      rw [hWA₂, sub_self, Matrix.frobInner_sub_right, hA₂_eq, h_frob_diag d₂, h_frob_self,
        ← Finset.sum_sub_distrib] at hineq2
      have hsum2 : ∑ k : Fin N,
          (stretchPartial (stretchRep W) μ₀ k * d₂ k -
            stretchPartial (stretchRep W) μ₀ k * μ₀ k) =
          -(stretchPartial (stretchRep W) μ₀ i * (μ₀ i + μ₀ j) +
            stretchPartial (stretchRep W) μ₀ j * (μ₀ i + μ₀ j)) := by
        have hterm (k : Fin N) :
            stretchPartial (stretchRep W) μ₀ k * d₂ k -
              stretchPartial (stretchRep W) μ₀ k * μ₀ k =
              if k = i then -(stretchPartial (stretchRep W) μ₀ i * (μ₀ i + μ₀ j))
              else if k = j then -(stretchPartial (stretchRep W) μ₀ j * (μ₀ i + μ₀ j))
              else 0 := by
          rcases eq_or_ne k i with rfl | hki
          · simp [d₂]; ring
          · rcases eq_or_ne k j with rfl | hkj
            · simp [d₂, hki]; ring
            · simp [d₂, hki, hkj]
        simp_rw [hterm]
        rw [sum_two_ite hij]; ring
      rw [hsum2] at hineq2
      have hpos_sum : 0 < μ₀ i + μ₀ j :=
        add_pos (mem_posOrthant_iff.mp hμ₀ i) (mem_posOrthant_iff.mp hμ₀ j)
      nlinarith
  · rintro ⟨hstretch, hpair⟩
    refine isConvexAt_iff.mpr ⟨hF₀, fun A hA ↦ ?_⟩
    have hord : ∀ i j : Fin N, principalStretches F₀ i ≥ principalStretches F₀ j →
        stretchPartial (stretchRep W) (principalStretches F₀) i ≥
          stretchPartial (stretchRep W) (principalStretches F₀) j :=
      fun _ _ hge ↦ stretchPartial_ge_of_isStretchConvexAt hW hiso hstretch hge
    have hvN := frobInner_piolaStress_le_sum_mul_principalStretches hW hiso hF₀ hord hpair hA
    have h_sub := (isStretchConvexAt_iff.mp hstretch).2 (principalStretches A)
      (principalStretches_mem_posOrthant hA)
    rw [eq_stretchRep_principalStretches hiso hA, eq_stretchRep_principalStretches hiso hF₀,
      Matrix.frobInner_sub_right, h_frob_self]
    rw [fderiv_eq_sum_stretchPartial] at h_sub
    have h_lin : ∑ k : Fin N, stretchPartial (stretchRep W) μ₀ k * (principalStretches A - μ₀) k =
        (∑ k : Fin N, stretchPartial (stretchRep W) μ₀ k * principalStretches A k) -
          ∑ k : Fin N, stretchPartial (stretchRep W) μ₀ k * μ₀ k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_sub]
    linarith

/-- At any point of convexity $F_0 \in \mathrm{Lin}_+$ of a $C^2$ isotropic stored-energy function
$W$, $\lambda_i(F_0) \ge \lambda_j(F_0)$ implies
$\partial_i \Phi(\lambda(F_0)) \ge \partial_j \Phi(\lambda(F_0))$ for
$\Phi = \text{`stretchRep W`}$. -/
theorem stretchPartial_ge_of_isConvexAt {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {F₀ : Matrix (Fin N) (Fin N) ℝ} (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W)
    (hconv : IsConvexAt W F₀) {i j : Fin N}
    (hij : principalStretches F₀ i ≥ principalStretches F₀ j) :
    stretchPartial (stretchRep W) (principalStretches F₀) i ≥
      stretchPartial (stretchRep W) (principalStretches F₀) j := by
  have hF₀ : F₀ ∈ linPos N := (isConvexAt_iff.mp hconv).1
  have hstretch :=
    ((isConvexAt_iff_stretchConvexAt_and_pairwiseNondecreasingAt hW hiso hF₀).mp hconv).1
  exact stretchPartial_ge_of_isStretchConvexAt hW hiso hstretch hij


end Papers.arxiv_2504_09600
