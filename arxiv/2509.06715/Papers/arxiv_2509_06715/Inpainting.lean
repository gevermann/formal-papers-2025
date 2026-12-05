module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Banerjee, Kunal Narayan Chaudhury,
   "On the Schur Stability of Some Image Reconstruction Operators", arXiv:2509.06715v1,
   https://arxiv.org/abs/2509.06715v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2509_06715.Defs

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Schur Stability for Inpainting Operators (`arXiv:2509.06715`)

This module formalizes Section 3.3, Remark 1.6, and Proposition 1.1 of Banerjee and Chaudhury
(`arXiv:2509.06715`) under standard Lean axioms:

* Lemma 3.4 (`superstochastic_eq`, `superstochastic_eq_and_pos`): subinvariant vectors
  `p ≤ W *ᵥ p` for an irreducible matrix `W` with `W.realSpectralRadius = 1` satisfy
  `p = W *ᵥ p`, and when `p ≥ 0` and `p ≠ 0`, `p > 0`.
* Lemma 3.5 (`norm_diagonal_eq_one_of_mulVec_eq`, `entrywiseAbsMat_eq_one_of_mulVec_eq`): for an
  irreducible matrix `W` with `W.realSpectralRadius = 1` and a complex diagonal matrix `D`
  satisfying `D.IsDiag` and `∀ i, ‖D i i‖ ≤ 1`, existence of `v ≠ 0` with `W D v = v` or
  `D W v = v` forces `‖D i i‖ = 1` for all `i`, i.e., `entrywiseAbsMat D = 1`.
* Remark 1.6 (`remark_inpainting_spectralRadius_bounds`): under the hypotheses of Proposition 1.1
  and `0 < t < 2 / B.realSpectralRadius`, we have `W.realSpectralRadius = 1`,
  `(1 - t • B).realSpectralRadius ≤ 1`,
  `(opP W B t).realSpectralRadius ≤ W.realSpectralRadius * (1 - t • B).realSpectralRadius ≤ 1`,
  and `(opR W B t).realSpectralRadius ≤ 1`.
* Proposition 1.1 (`inpainting_schurStable`): if `W` is irreducible and row-stochastic and
  `B ≥ 0` is nonzero and diagonal (`B.IsDiag`), then `0 < B.realSpectralRadius` and both
  `opP W B t` and `opR W B t` are Schur stable (`Matrix.IsSchurStable`) for all
  `0 < t < 2 / B.realSpectralRadius`.
-/

namespace Papers.arxiv_2509_06715

open Matrix Complex

public section

section DiagonalAndPerronHelpers

private lemma nonempty_of_realSpectralRadius_eq_one {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hRad : W.realSpectralRadius = 1) : Nonempty ι := by
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  rw [Matrix.realSpectralRadius_isEmpty] at hRad
  norm_num at hRad

private lemma nonempty_of_matrix_ne_zero {ι : Type*} {B : Matrix ι ι ℝ} (hB : B ≠ 0) :
    Nonempty ι := by
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  exact hB (Subsingleton.elim B 0)

private lemma map_ofRealHom_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofRealHom = A.map Complex.ofRealHom * B.map Complex.ofRealHom := by
  ext i j
  simp [Matrix.mul_apply]

private lemma isDiag_mulVec_apply {ι α : Type*} [Fintype ι] [NonUnitalNonAssocSemiring α]
    {D : Matrix ι ι α} (hD : D.IsDiag) (v : ι → α) (i : ι) :
    (D *ᵥ v) i = D i i * v i := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hD hji.symm, zero_mul]

private lemma isDiag_map_ofRealHom {ι : Type*} {B : Matrix ι ι ℝ} (hB : B.IsDiag) :
    (B.map Complex.ofRealHom).IsDiag :=
  hB.map Complex.ofRealHom.map_zero

private lemma norm_map_ofRealHom_mulVec_le {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hW0 : ∀ i j, 0 ≤ W i j) (v : ι → ℂ) (i : ι) :
    ‖(W.map Complex.ofRealHom *ᵥ v) i‖ ≤ (W *ᵥ (fun j ↦ ‖v j‖)) i := by
  calc
    ‖(W.map Complex.ofRealHom *ᵥ v) i‖ = ‖∑ j, (W i j : ℂ) * v j‖ := by
      simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, ‖(W i j : ℂ) * v j‖ := norm_sum_le _ _
    _ = (W *ᵥ (fun j ↦ ‖v j‖)) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 i j)]

private lemma dotProduct_norm_pos_of_ne_zero {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {v : ι → ℂ} (hv : v ≠ 0) :
    0 < w ⬝ᵥ (fun i ↦ ‖v i‖) := by
  have hex : ∃ i₀ : ι, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm : 0 < w i₀ * ‖v i₀‖ := mul_pos (hw i₀) (norm_pos_iff.mpr hi₀)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw i).le (norm_nonneg (v i)))
      (Finset.mem_univ i₀))

private lemma mem_spectrum_ofRealHom_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsDiag) (μ : ℂ) :
    μ ∈ spectrum ℂ (M.map Complex.ofRealHom) ↔ ∃ i, μ = (M i i : ℂ) := by
  let Mℂ : Matrix ι ι ℂ := M.map Complex.ofRealHom
  have hMℂ_diag : Mℂ.IsDiag := isDiag_map_ofRealHom hM
  have hMℂ_eq : Matrix.diagonal (Matrix.diag Mℂ) = Mℂ := hMℂ_diag.diagonal_diag
  have hsub :
      algebraMap ℂ (Matrix ι ι ℂ) μ - Mℂ = Matrix.diagonal (fun i ↦ μ - (M i i : ℂ)) := by
    conv_lhs => rw [← hMℂ_eq, Matrix.algebraMap_eq_diagonal]
    ext i j
    simp only [Mℂ, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diag_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe]
    split_ifs <;> simp
  rw [spectrum.mem_iff, hsub, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  simp [isUnit_iff_ne_zero, sub_eq_zero]

private lemma abs_diag_le_realSpectralRadius_of_isDiag {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsDiag) (i : ι) :
    |M i i| ≤ M.realSpectralRadius := by
  classical
  have hmem : (M i i : ℂ) ∈ spectrum ℂ (M.map Complex.ofRealHom) :=
    (mem_spectrum_ofRealHom_of_isDiag hM (M i i : ℂ)).mpr ⟨i, rfl⟩
  have hle := norm_le_realSpectralRadius hmem
  rwa [Complex.norm_real, Real.norm_eq_abs] at hle

private lemma realSpectralRadius_le_of_isDiag {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsDiag) {r : ℝ} (hr : 0 ≤ r) (hle : ∀ i, |M i i| ≤ r) :
    M.realSpectralRadius ≤ r := by
  classical
  refine realSpectralRadius_le_of_forall_mem_spectrum hr fun μ hμ ↦ ?_
  obtain ⟨i, rfl⟩ := (mem_spectrum_ofRealHom_of_isDiag hM μ).mp hμ
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hle i

private lemma exists_pos_diag_of_isDiag_matNonneg_ne_zero {ι : Type*}
    {B : Matrix ι ι ℝ} (hB_diag : B.IsDiag) (hB_nn : MatNonneg B) (hB_ne : B ≠ 0) :
    ∃ i₀ : ι, 0 < B i₀ i₀ := by
  classical
  by_contra hall
  push Not at hall
  apply hB_ne
  rw [← hB_diag.diagonal_diag]
  have hdiag0 : Matrix.diag B = 0 := by
    ext i
    exact le_antisymm (hall i) (matNonneg_iff.mp hB_nn i i)
  simp [hdiag0]

end DiagonalAndPerronHelpers

section Superstochastic

variable {ι : Type*} [Fintype ι]

/-- Lemma 3.4(a) (`lemma:superstochastic`, `arXiv:2509.06715`): if `W` is irreducible with
`W.realSpectralRadius = 1` and `p` satisfies `p ≤ W *ᵥ p`, then `p = W *ᵥ p`. -/
theorem superstochastic_eq {W : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hRad : W.realSpectralRadius = 1)
    {p : ι → ℝ} (hpW : ∀ i, p i ≤ (W *ᵥ p) i) :
    p = W *ᵥ p := by
  have : Nonempty ι := nonempty_of_realSpectralRadius_eq_one hRad
  obtain ⟨r, _, hr_eq, v, _, hv, _, hAv, _, _⟩ := hIrr.exists_normalized_perron_eigenvectors
  have hr1 : r = 1 := by
    rw [hr_eq, perronRoot_eq_realSpectralRadius, hRad]
  rw [hr1] at hAv
  have hle : (1 : ℝ) • p ≤ W *ᵥ p := fun i ↦ by simpa using hpW i
  have hEq := hIrr.mulVec_eq_smul_of_smul_le_mulVec hv hAv hle
  simpa using hEq.symm

/-- Lemma 3.4 (`lemma:superstochastic`, `arXiv:2509.06715`): if `W` is irreducible with
`W.realSpectralRadius = 1` and `p ≥ 0`, `p ≠ 0` satisfies `p ≤ W *ᵥ p`, then `p = W *ᵥ p` and
`p > 0`. -/
theorem superstochastic_eq_and_pos {W : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hRad : W.realSpectralRadius = 1)
    {p : ι → ℝ} (hp0 : VecNonneg p) (hpne : p ≠ 0) (hpW : ∀ i, p i ≤ (W *ᵥ p) i) :
    p = W *ᵥ p ∧ VecPos p := by
  have hEq := superstochastic_eq hIrr hRad hpW
  refine ⟨hEq, vecPos_iff.mpr fun i ↦ ?_⟩
  exact hIrr.pos_of_mulVec_eq_smul (μ := (1 : ℝ)) (vecNonneg_iff.mp hp0) hpne
    (by simpa using hEq.symm) i

end Superstochastic

section InpaintingLemma

private lemma mulVec_entrywiseAbs_le_of_mulVec_isDiag_eq {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hW0 : ∀ i j, 0 ≤ W i j)
    {D : Matrix ι ι ℂ} (hD_diag : D.IsDiag) (hD_le : ∀ i, ‖D i i‖ ≤ 1)
    {v : ι → ℂ} (hWD : (W.map Complex.ofRealHom * D) *ᵥ v = v) (i : ι) :
    ‖v i‖ ≤ (W *ᵥ (fun j ↦ ‖D j j‖ * ‖v j‖)) i ∧
      (W *ᵥ (fun j ↦ ‖D j j‖ * ‖v j‖)) i ≤ (W *ᵥ (fun j ↦ ‖v j‖)) i := by
  have hrow : v i = ∑ j, (W i j : ℂ) * (D j j * v j) := by
    have hi := congrFun hWD i
    rw [← Matrix.mulVec_mulVec] at hi
    calc
      v i = (W.map Complex.ofRealHom *ᵥ (D *ᵥ v)) i := hi.symm
      _ = ∑ j, (W i j : ℂ) * (D *ᵥ v) j := by simp [Matrix.mulVec, dotProduct]
      _ = ∑ j, (W i j : ℂ) * (D j j * v j) := by simp_rw [isDiag_mulVec_apply hD_diag]
  have hle1 : ‖v i‖ ≤ (W *ᵥ (fun j ↦ ‖D j j‖ * ‖v j‖)) i := by
    calc
      ‖v i‖ = ‖∑ j, (W i j : ℂ) * (D j j * v j)‖ := by rw [hrow]
      _ ≤ ∑ j, ‖(W i j : ℂ) * (D j j * v j)‖ := norm_sum_le _ _
      _ = ∑ j, W i j * (‖D j j‖ * ‖v j‖) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 i j)]
      _ = (W *ᵥ (fun j ↦ ‖D j j‖ * ‖v j‖)) i := by simp [Matrix.mulVec, dotProduct]
  have hle2 :
      (W *ᵥ (fun j ↦ ‖D j j‖ * ‖v j‖)) i ≤ (W *ᵥ (fun j ↦ ‖v j‖)) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hW0 i j)
    calc
      ‖D j j‖ * ‖v j‖ ≤ 1 * ‖v j‖ := mul_le_mul_of_nonneg_right (hD_le j) (norm_nonneg _)
      _ = ‖v j‖ := one_mul _
  exact ⟨hle1, hle2⟩

private lemma mulVec_entrywiseAbs_le_of_isDiag_mulVec_eq {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hW0 : ∀ i j, 0 ≤ W i j)
    {D : Matrix ι ι ℂ} (hD_diag : D.IsDiag) (hD_le : ∀ i, ‖D i i‖ ≤ 1)
    {v : ι → ℂ} (hDW : (D * W.map Complex.ofRealHom) *ᵥ v = v) (i : ι) :
    ‖v i‖ ≤ ‖D i i‖ * (W *ᵥ (fun j ↦ ‖v j‖)) i ∧
      ‖D i i‖ * (W *ᵥ (fun j ↦ ‖v j‖)) i ≤ (W *ᵥ (fun j ↦ ‖v j‖)) i := by
  have hrow : v i = D i i * (W.map Complex.ofRealHom *ᵥ v) i := by
    have hi := congrFun hDW i
    rw [← Matrix.mulVec_mulVec, isDiag_mulVec_apply hD_diag] at hi
    exact hi.symm
  have hle1 : ‖v i‖ ≤ ‖D i i‖ * (W *ᵥ (fun j ↦ ‖v j‖)) i := by
    calc
      ‖v i‖ = ‖D i i‖ * ‖(W.map Complex.ofRealHom *ᵥ v) i‖ := by rw [hrow, norm_mul]
      _ ≤ ‖D i i‖ * (W *ᵥ (fun j ↦ ‖v j‖)) i :=
        mul_le_mul_of_nonneg_left (norm_map_ofRealHom_mulVec_le hW0 v i) (norm_nonneg _)
  have hle2 : ‖D i i‖ * (W *ᵥ (fun j ↦ ‖v j‖)) i ≤ (W *ᵥ (fun j ↦ ‖v j‖)) i := by
    have hnonneg : 0 ≤ (W *ᵥ (fun j ↦ ‖v j‖)) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW0 i j) (norm_nonneg _)
    calc
      ‖D i i‖ * (W *ᵥ (fun j ↦ ‖v j‖)) i ≤ 1 * (W *ᵥ (fun j ↦ ‖v j‖)) i :=
        mul_le_mul_of_nonneg_right (hD_le i) hnonneg
      _ = (W *ᵥ (fun j ↦ ‖v j‖)) i := one_mul _
  exact ⟨hle1, hle2⟩

/-- Lemma 3.5 (`lemma:inpainting`, `arXiv:2509.06715`): if `W` is irreducible with
`W.realSpectralRadius = 1`, `D` is complex diagonal (`D.IsDiag`) with `∀ i, ‖D i i‖ ≤ 1`, and
`W D v = v` or `D W v = v` for some `v ≠ 0`, then `‖D i i‖ = 1` for all `i`. -/
theorem norm_diagonal_eq_one_of_mulVec_eq {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hIrr : W.IsIrreducible) (hRad : W.realSpectralRadius = 1)
    {D : Matrix ι ι ℂ} (hD_diag : D.IsDiag) (hD_le : ∀ i, ‖D i i‖ ≤ 1)
    (hv : ∃ v : ι → ℂ, v ≠ 0 ∧
      ((W.map Complex.ofRealHom * D) *ᵥ v = v ∨
        (D * W.map Complex.ofRealHom) *ᵥ v = v)) :
    ∀ i, ‖D i i‖ = 1 := by
  have : Nonempty ι := nonempty_of_realSpectralRadius_eq_one hRad
  obtain ⟨v, hv0, hcase⟩ := hv
  have hW0 : ∀ i j, 0 ≤ W i j := hIrr.nonneg
  set p : ι → ℝ := fun i ↦ ‖v i‖
  have hp0 : VecNonneg p := vecNonneg_iff.mpr fun i ↦ norm_nonneg (v i)
  have hpne : p ≠ 0 := fun hp ↦ hv0 (funext fun i ↦ norm_eq_zero.mp (congrFun hp i))
  rcases hcase with hWD | hDW
  · have hpW : ∀ i, p i ≤ (W *ᵥ p) i := fun i ↦
      (mulVec_entrywiseAbs_le_of_mulVec_isDiag_eq hW0 hD_diag hD_le hWD i).1.trans
        (mulVec_entrywiseAbs_le_of_mulVec_isDiag_eq hW0 hD_diag hD_le hWD i).2
    obtain ⟨hEq, hpPos⟩ := superstochastic_eq_and_pos hIrr hRad hp0 hpne hpW
    set q : ι → ℝ := fun j ↦ (1 - ‖D j j‖) * p j
    have hWq0 : W *ᵥ q = 0 := by
      ext i
      obtain ⟨hmid, htop⟩ := mulVec_entrywiseAbs_le_of_mulVec_isDiag_eq hW0 hD_diag hD_le hWD i
      have hsame : ∑ j, W i j * (‖D j j‖ * p j) = ∑ j, W i j * p j := by
        have hpi : (W *ᵥ p) i = p i := (congrFun hEq i).symm
        change (W *ᵥ (fun j ↦ ‖D j j‖ * p j)) i = (W *ᵥ p) i
        linarith
      simp only [q, Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hsub :
          ∑ j, W i j * ((1 - ‖D j j‖) * p j) =
            ∑ j, W i j * p j - ∑ j, W i j * (‖D j j‖ * p j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    obtain ⟨r, _, hr_eq, _, w, _, hw_pos, _, hWT_w, _⟩ :=
      hIrr.exists_normalized_perron_eigenvectors
    have hr1 : r = 1 := by rw [hr_eq, perronRoot_eq_realSpectralRadius, hRad]
    rw [hr1, one_smul] at hWT_w
    have hsum0 : ∑ j, w j * q j = 0 := by
      calc
        ∑ j, w j * q j = w ⬝ᵥ q := rfl
        _ = (Wᵀ *ᵥ w) ⬝ᵥ q := by rw [hWT_w]
        _ = w ⬝ᵥ (W *ᵥ q) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by simp [hWq0]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw_pos j).le
        (mul_nonneg (sub_nonneg.mpr (hD_le j)) (vecPos_iff.mp hpPos j).le)).mp hsum0
    intro i
    have hi := hterm0 i (Finset.mem_univ i)
    have hsub0 : 1 - ‖D i i‖ = 0 := by
      rcases mul_eq_zero.mp hi with h1 | h2
      · exact absurd h1 (hw_pos i).ne'
      · exact (mul_eq_zero.mp h2).resolve_right (vecPos_iff.mp hpPos i).ne'
    linarith
  · have hpW : ∀ i, p i ≤ (W *ᵥ p) i := fun i ↦
      (mulVec_entrywiseAbs_le_of_isDiag_mulVec_eq hW0 hD_diag hD_le hDW i).1.trans
        (mulVec_entrywiseAbs_le_of_isDiag_mulVec_eq hW0 hD_diag hD_le hDW i).2
    obtain ⟨hEq, hpPos⟩ := superstochastic_eq_and_pos hIrr hRad hp0 hpne hpW
    intro i
    have hle1 := (mulVec_entrywiseAbs_le_of_isDiag_mulVec_eq hW0 hD_diag hD_le hDW i).1
    rw [← congrFun hEq i] at hle1
    have h1le : 1 ≤ ‖D i i‖ := by nlinarith [vecPos_iff.mp hpPos i]
    exact le_antisymm (hD_le i) h1le

/-- Matrix form of Lemma 3.5 (`lemma:inpainting`, `arXiv:2509.06715`): `entrywiseAbsMat D = 1`. -/
theorem entrywiseAbsMat_eq_one_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hIrr : W.IsIrreducible) (hRad : W.realSpectralRadius = 1)
    {D : Matrix ι ι ℂ} (hD_diag : D.IsDiag) (hD_le : ∀ i, ‖D i i‖ ≤ 1)
    (hv : ∃ v : ι → ℂ, v ≠ 0 ∧
      ((W.map Complex.ofRealHom * D) *ᵥ v = v ∨
        (D * W.map Complex.ofRealHom) *ᵥ v = v)) :
    entrywiseAbsMat D = 1 := by
  have hnorm := norm_diagonal_eq_one_of_mulVec_eq hIrr hRad hD_diag hD_le hv
  ext i j
  rw [entrywiseAbsMat_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact hnorm i
  · rw [hD_diag hij, norm_zero]

end InpaintingLemma

section RemarkAndProposition

private lemma inpainting_step_bounds {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB_diag : B.IsDiag) (hB_nn : MatNonneg B) (hB_ne : B ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2 / B.realSpectralRadius) :
    0 < B.realSpectralRadius ∧
      (∃ i₀ : ι, 0 < B i₀ i₀) ∧
      (∀ i, 0 ≤ t * B i i ∧ t * B i i < 2) ∧
      (∀ i, |1 - t * B i i| ≤ 1) := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_diag_of_isDiag_matNonneg_ne_zero hB_diag hB_nn hB_ne
  have hB_nn_diag : ∀ i, 0 ≤ B i i := fun i ↦ matNonneg_iff.mp hB_nn i i
  have hB_le_rad : ∀ i, B i i ≤ B.realSpectralRadius := fun i ↦ by
    simpa [abs_of_nonneg (hB_nn_diag i)] using abs_diag_le_realSpectralRadius_of_isDiag hB_diag i
  have hρB : 0 < B.realSpectralRadius := lt_of_lt_of_le hi₀ (hB_le_rad i₀)
  have htb : ∀ i, 0 ≤ t * B i i ∧ t * B i i < 2 := by
    intro i
    refine ⟨mul_nonneg ht0.le (hB_nn_diag i), ?_⟩
    calc
      t * B i i ≤ t * B.realSpectralRadius :=
        mul_le_mul_of_nonneg_left (hB_le_rad i) ht0.le
      _ < (2 / B.realSpectralRadius) * B.realSpectralRadius := mul_lt_mul_of_pos_right ht2 hρB
      _ = 2 := div_mul_cancel₀ _ hρB.ne'
  have h1sub : ∀ i, |1 - t * B i i| ≤ 1 := fun i ↦
    abs_le.mpr ⟨by linarith [(htb i).2], by linarith [(htb i).1]⟩
  exact ⟨hρB, ⟨i₀, hi₀⟩, htb, h1sub⟩

private lemma realSpectralRadius_mul_le_of_isIrreducible_of_isDiag {ι : Type*} [Fintype ι]
    {W D : Matrix ι ι ℝ} (hIrr : W.IsIrreducible) (hD : D.IsDiag) :
    (W * D).realSpectralRadius ≤ W.realSpectralRadius * D.realSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · simp [Matrix.realSpectralRadius_isEmpty]
  · obtain ⟨r, _, hr_eq, _, w, _, hw_pos, _, hWT_w, _⟩ :=
      hIrr.exists_normalized_perron_eigenvectors
    have hr_rad : r = W.realSpectralRadius := by
      rw [hr_eq, perronRoot_eq_realSpectralRadius]
    rw [hr_rad] at hWT_w
    refine realSpectralRadius_le_of_forall_mem_spectrum
      (mul_nonneg W.realSpectralRadius_nonneg D.realSpectralRadius_nonneg) fun μ hμ ↦ ?_
    obtain ⟨v, hv0, hWDv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
    set p : ι → ℝ := fun i ↦ ‖v i‖
    have hdot_pos : 0 < w ⬝ᵥ p := dotProduct_norm_pos_of_ne_zero hw_pos hv0
    have hrow_le : ∀ i, ‖μ‖ * p i ≤ D.realSpectralRadius * (W *ᵥ p) i := by
      intro i
      have hvi : μ * v i = ∑ j, (W i j : ℂ) * ((D j j : ℂ) * v j) := by
        have hi := congrFun hWDv i
        rw [map_ofRealHom_mul, ← Matrix.mulVec_mulVec] at hi
        have hDv : ∀ j, (D.map Complex.ofRealHom *ᵥ v) j = (D j j : ℂ) * v j := fun j ↦ by
          simpa using isDiag_mulVec_apply (isDiag_map_ofRealHom hD) v j
        calc
          μ * v i = (W.map Complex.ofRealHom *ᵥ (D.map Complex.ofRealHom *ᵥ v)) i := hi.symm
          _ = ∑ j, (W i j : ℂ) * (D.map Complex.ofRealHom *ᵥ v) j := by
            simp [Matrix.mulVec, dotProduct]
          _ = ∑ j, (W i j : ℂ) * ((D j j : ℂ) * v j) := by simp_rw [hDv]
      calc
        ‖μ‖ * p i = ‖μ * v i‖ := (norm_mul μ (v i)).symm
        _ = ‖∑ j, (W i j : ℂ) * ((D j j : ℂ) * v j)‖ := by rw [hvi]
        _ ≤ ∑ j, ‖(W i j : ℂ) * ((D j j : ℂ) * v j)‖ := norm_sum_le _ _
        _ = ∑ j, W i j * (|D j j| * p j) := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (hIrr.nonneg i j), Real.norm_eq_abs]
        _ ≤ ∑ j, W i j * (D.realSpectralRadius * p j) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (abs_diag_le_realSpectralRadius_of_isDiag hD j)
              (norm_nonneg (v j)))
            (hIrr.nonneg i j)
        _ = D.realSpectralRadius * (W *ᵥ p) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hdot_le :
        ‖μ‖ * (w ⬝ᵥ p) ≤ W.realSpectralRadius * D.realSpectralRadius * (w ⬝ᵥ p) := by
      calc
        ‖μ‖ * (w ⬝ᵥ p) = ∑ i, w i * (‖μ‖ * p i) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i, w i * (D.realSpectralRadius * (W *ᵥ p) i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_le i) (hw_pos i).le
        _ = D.realSpectralRadius * (w ⬝ᵥ (W *ᵥ p)) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = D.realSpectralRadius * ((Wᵀ *ᵥ w) ⬝ᵥ p) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = W.realSpectralRadius * D.realSpectralRadius * (w ⬝ᵥ p) := by
          rw [hWT_w, smul_dotProduct, smul_eq_mul]; ring
    exact le_of_mul_le_mul_right hdot_le hdot_pos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_one_add_smul_of_isDiag {B : Matrix ι ι ℝ} (hB_diag : B.IsDiag)
    {t : ℝ} (hpos : ∀ i, 0 < 1 + t * B i i) :
    IsUnit (1 + t • B) := by
  have hdiag : 1 + t • B = Matrix.diagonal (fun i ↦ 1 + t * B i i) := by
    rw [← (Matrix.isDiag_one.add (hB_diag.smul t)).diagonal_diag]
    congr 1; ext i; simp
  rw [hdiag, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  exact fun i ↦ isUnit_iff_ne_zero.mpr (hpos i).ne'

private lemma opR_eigenvec_entry_eq {W B : Matrix ι ι ℝ}
    (hB_diag : B.IsDiag) {t : ℝ} (ht_pos : ∀ i, 0 < 1 + t * B i i)
    {μ : ℂ} {v : ι → ℂ} (hRv : (opR W B t).map Complex.ofRealHom *ᵥ v = μ • v) (i : ι) :
    (μ * ((1 + t * B i i : ℝ) : ℂ) - ((t * B i i : ℝ) : ℂ)) * v i =
      ((1 - t * B i i : ℝ) : ℂ) * (W.map Complex.ofRealHom *ᵥ v) i := by
  have h1B_ℂ :
      (1 : Matrix ι ι ℂ) + (t : ℂ) • B.map Complex.ofRealHom =
        Matrix.diagonal (fun j ↦ ((1 + t * B j j : ℝ) : ℂ)) := by
    have h1B_diag : ((1 : Matrix ι ι ℂ) + (t : ℂ) • B.map Complex.ofRealHom).IsDiag :=
      Matrix.isDiag_one.add ((isDiag_map_ofRealHom hB_diag).smul (t : ℂ))
    rw [← h1B_diag.diagonal_diag]
    congr 1; ext j; simp
  have h1B_unit : IsUnit ((1 : Matrix ι ι ℂ) + (t : ℂ) • B.map Complex.ofRealHom) := by
    rw [h1B_ℂ, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun j ↦ isUnit_iff_ne_zero.mpr (by exact_mod_cast (ht_pos j).ne')
  have h1B_det : IsUnit ((1 : Matrix ι ι ℂ) + (t : ℂ) • B.map Complex.ofRealHom).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h1B_unit
  have hRv' : opRC W B t *ᵥ v = μ • v := by rwa [opRC_ofReal]
  have h1B_op :
      ((1 : Matrix ι ι ℂ) + (t : ℂ) • B.map Complex.ofRealHom) *ᵥ (opRC W B t *ᵥ v) =
        ((1 : Matrix ι ι ℂ) + (t : ℂ) • B.map Complex.ofRealHom) *ᵥ
            ((1 - W.map Complex.ofRealHom) *ᵥ v) +
          (2 • W.map Complex.ofRealHom - 1) *ᵥ v := by
    have hassoc :
        ((1 : Matrix ι ι ℂ) + (t : ℂ) • B.map Complex.ofRealHom) *ᵥ
            (((1 + (t : ℂ) • B.map Complex.ofRealHom)⁻¹ *
              (2 • W.map Complex.ofRealHom - 1)) *ᵥ v) =
          (2 • W.map Complex.ofRealHom - 1) *ᵥ v := by
      rw [Matrix.mulVec_mulVec, ← mul_assoc, Matrix.mul_nonsing_inv _ h1B_det, one_mul]
    rw [opRC_def, Matrix.add_mulVec (1 - W.map Complex.ofRealHom),
      Matrix.mulVec_add ((1 : Matrix ι ι ℂ) + (t : ℂ) • B.map Complex.ofRealHom), hassoc]
  have hmul :
      ((1 : Matrix ι ι ℂ) + (t : ℂ) • B.map Complex.ofRealHom) *ᵥ
          ((1 - W.map Complex.ofRealHom) *ᵥ v) +
        (2 • W.map Complex.ofRealHom - 1) *ᵥ v =
      ((1 : Matrix ι ι ℂ) + (t : ℂ) • B.map Complex.ofRealHom) *ᵥ (μ • v) := by
    rw [← h1B_op, hRv']
  have hi := congrFun hmul i
  have h2w :
      ((2 • W.map Complex.ofRealHom) *ᵥ v) i = 2 * (W.map Complex.ofRealHom *ᵥ v) i := by
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, two_mul, add_mul, Finset.sum_add_distrib]
  rw [h1B_ℂ] at hi
  simp only [Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, h2w, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_mul] at hi ⊢
  linear_combination -hi

private lemma norm_le_norm_mul_one_add_sub {μ : ℂ} (hμ : 1 ≤ ‖μ‖) {x : ℝ} (hx : 0 ≤ x) :
    ‖μ‖ ≤ ‖μ * ((1 + x : ℝ) : ℂ) - (x : ℂ)‖ := by
  have h1x : 0 < 1 + x := by linarith
  have hrev :
      ‖μ * ((1 + x : ℝ) : ℂ)‖ - ‖(x : ℂ)‖ ≤ ‖μ * ((1 + x : ℝ) : ℂ) - (x : ℂ)‖ :=
    norm_sub_norm_le _ _
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1x.le,
    Real.norm_of_nonneg hx] at hrev
  nlinarith

private lemma realSpectralRadius_opR_le_one {W B : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hRad : W.realSpectralRadius = 1)
    (hB_diag : B.IsDiag) {t : ℝ} (htb : ∀ i, 0 ≤ t * B i i)
    (h1sub : ∀ i, |1 - t * B i i| ≤ 1) :
    (opR W B t).realSpectralRadius ≤ 1 := by
  have : Nonempty ι := nonempty_of_realSpectralRadius_eq_one hRad
  obtain ⟨r, _, hr_eq, _, w, _, hw_pos, _, hWT_w, _⟩ :=
    hIrr.exists_normalized_perron_eigenvectors
  have hr1 : r = 1 := by rw [hr_eq, perronRoot_eq_realSpectralRadius, hRad]
  rw [hr1, one_smul] at hWT_w
  refine realSpectralRadius_le_of_forall_mem_spectrum zero_le_one fun μ hμ ↦ ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv0, hRv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
  set p : ι → ℝ := fun i ↦ ‖v i‖
  have hdot_pos : 0 < w ⬝ᵥ p := dotProduct_norm_pos_of_ne_zero hw_pos hv0
  have hrow_le : ∀ i, ‖μ‖ * p i ≤ (W *ᵥ p) i := by
    intro i
    have hrel := opR_eigenvec_entry_eq hB_diag (fun j ↦ by linarith [htb j]) hRv i
    have hdenom := norm_le_norm_mul_one_add_sub hlt.le (htb i)
    calc
      ‖μ‖ * p i ≤ ‖μ * ((1 + t * B i i : ℝ) : ℂ) - ((t * B i i : ℝ) : ℂ)‖ * ‖v i‖ :=
        mul_le_mul_of_nonneg_right hdenom (norm_nonneg (v i))
      _ = |1 - t * B i i| * ‖(W.map Complex.ofRealHom *ᵥ v) i‖ := by
        rw [← norm_mul, hrel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * (W *ᵥ p) i :=
        mul_le_mul (h1sub i) (norm_map_ofRealHom_mulVec_le hIrr.nonneg v i)
          (norm_nonneg _) zero_le_one
      _ = (W *ᵥ p) i := one_mul _
  have hdot_le : ‖μ‖ * (w ⬝ᵥ p) ≤ w ⬝ᵥ p := by
    calc
      ‖μ‖ * (w ⬝ᵥ p) = ∑ i, w i * (‖μ‖ * p i) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, w i * (W *ᵥ p) i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_le i) (hw_pos i).le
      _ = w ⬝ᵥ (W *ᵥ p) := rfl
      _ = (Wᵀ *ᵥ w) ⬝ᵥ p := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = w ⬝ᵥ p := by rw [hWT_w]
  have hle1 : ‖μ‖ ≤ 1 := by
    have h1 : ‖μ‖ * (w ⬝ᵥ p) ≤ 1 * (w ⬝ᵥ p) := by simpa using hdot_le
    exact le_of_mul_le_mul_right h1 hdot_pos
  linarith

/-- Remark 1.6 (`arXiv:2509.06715`): under the hypotheses of Proposition 1.1 and
`0 < t < 2 / B.realSpectralRadius`, we have `W.realSpectralRadius = 1`,
`(1 - t • B).realSpectralRadius ≤ 1`,
`(opP W B t).realSpectralRadius ≤ W.realSpectralRadius * (1 - t • B).realSpectralRadius ≤ 1`,
and `(opR W B t).realSpectralRadius ≤ 1`. -/
theorem remark_inpainting_spectralRadius_bounds {W B : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    (hB_diag : B.IsDiag) (hB_nn : MatNonneg B) (hB_ne : B ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2 / B.realSpectralRadius) :
    W.realSpectralRadius = 1 ∧
      (1 - t • B).realSpectralRadius ≤ 1 ∧
      ((opP W B t).realSpectralRadius ≤
          W.realSpectralRadius * (1 - t • B).realSpectralRadius ∧
        W.realSpectralRadius * (1 - t • B).realSpectralRadius ≤ 1) ∧
      (opR W B t).realSpectralRadius ≤ 1 := by
  have : Nonempty ι := nonempty_of_matrix_ne_zero hB_ne
  have hRadW : W.realSpectralRadius = 1 := realSpectralRadius_rowStochastic hStoch
  obtain ⟨_, _, htb, h1sub⟩ := inpainting_step_bounds hB_diag hB_nn hB_ne ht0 ht2
  have h1tB_diag : (1 - t • B).IsDiag := Matrix.isDiag_one.sub (hB_diag.smul t)
  have h1tB_rad : (1 - t • B).realSpectralRadius ≤ 1 := by
    refine realSpectralRadius_le_of_isDiag h1tB_diag zero_le_one fun i ↦ ?_
    simpa using h1sub i
  have hP_submul :
      (opP W B t).realSpectralRadius ≤ W.realSpectralRadius * (1 - t • B).realSpectralRadius := by
    rw [opP_def]
    exact realSpectralRadius_mul_le_of_isIrreducible_of_isDiag hIrr h1tB_diag
  have hprod_le : W.realSpectralRadius * (1 - t • B).realSpectralRadius ≤ 1 := by
    rw [hRadW, one_mul]
    exact h1tB_rad
  have hR_le : (opR W B t).realSpectralRadius ≤ 1 :=
    realSpectralRadius_opR_le_one hIrr hRadW hB_diag (fun i ↦ (htb i).1) h1sub
  exact ⟨hRadW, h1tB_rad, ⟨hP_submul, hprod_le⟩, hR_le⟩

/-- Proposition 1.1 (`prop:inpainting`, `arXiv:2509.06715`): if `W` is irreducible and
row-stochastic and `B ≥ 0` is nonzero and diagonal (`B.IsDiag`), then `0 < B.realSpectralRadius`
and `P(t)` and `R(t)` are Schur stable for all `0 < t < 2 / B.realSpectralRadius`. -/
theorem inpainting_schurStable {W B : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    (hB_diag : B.IsDiag) (hB_nn : MatNonneg B) (hB_ne : B ≠ 0) :
    0 < B.realSpectralRadius ∧
      ∀ t : ℝ, 0 < t → t < 2 / B.realSpectralRadius →
        IsUnit (1 + t • B) ∧ (opP W B t).IsSchurStable ∧ (opR W B t).IsSchurStable := by
  have : Nonempty ι := nonempty_of_matrix_ne_zero hB_ne
  have hRadW : W.realSpectralRadius = 1 := realSpectralRadius_rowStochastic hStoch
  obtain ⟨i₀, hi₀⟩ := exists_pos_diag_of_isDiag_matNonneg_ne_zero hB_diag hB_nn hB_ne
  have hB_nn_diag : ∀ i, 0 ≤ B i i := fun i ↦ matNonneg_iff.mp hB_nn i i
  have hB_le_rad : ∀ i, B i i ≤ B.realSpectralRadius := fun i ↦ by
    simpa [abs_of_nonneg (hB_nn_diag i)] using abs_diag_le_realSpectralRadius_of_isDiag hB_diag i
  have hρB : 0 < B.realSpectralRadius := lt_of_lt_of_le hi₀ (hB_le_rad i₀)
  refine ⟨hρB, fun t ht0 ht2 ↦ ?_⟩
  obtain ⟨_, _, htb, h1sub⟩ := inpainting_step_bounds hB_diag hB_nn hB_ne ht0 ht2
  have h1sub_i₀ : |1 - t * B i₀ i₀| < 1 := by
    have hpos0 : 0 < t * B i₀ i₀ := mul_pos ht0 hi₀
    have hlt2 := (htb i₀).2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hUnit : IsUnit (1 + t • B) :=
    isUnit_one_add_smul_of_isDiag hB_diag fun i ↦ by linarith [(htb i).1]
  refine ⟨hUnit, ?_, ?_⟩
  · rw [isSchurStable_iff_forall_mem_spectrum]
    intro μ hμ
    by_contra hge
    push Not at hge
    have hμ0 : μ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hge
      linarith
    obtain ⟨v, hv0, hPv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
    set D : Matrix ι ι ℂ := μ⁻¹ • (1 - (t : ℂ) • B.map Complex.ofRealHom)
    have hD_diag : D.IsDiag :=
      (Matrix.isDiag_one.sub ((isDiag_map_ofRealHom hB_diag).smul (t : ℂ))).smul μ⁻¹
    have hD_apply : ∀ i, D i i = ((1 - t * B i i : ℝ) : ℂ) / μ := by
      intro i
      simp [D, div_eq_inv_mul]
    have hD_le : ∀ i, ‖D i i‖ ≤ 1 := by
      intro i
      rw [hD_apply, norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact (div_le_one (lt_of_lt_of_le zero_lt_one hge)).mpr (le_trans (h1sub i) hge)
    have hWDv : (W.map Complex.ofRealHom * D) *ᵥ v = v := by
      have hDv : D *ᵥ v = μ⁻¹ • ((1 - (t : ℂ) • B.map Complex.ofRealHom) *ᵥ v) := by
        rw [Matrix.smul_mulVec]
      rw [← Matrix.mulVec_mulVec, hDv, Matrix.mulVec_smul]
      have hP' :
          W.map Complex.ofRealHom *ᵥ ((1 - (t : ℂ) • B.map Complex.ofRealHom) *ᵥ v) = μ • v := by
        rw [Matrix.mulVec_mulVec, ← opPC_def, opPC_ofReal]
        exact hPv
      rw [hP', smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    have hdeq :=
      norm_diagonal_eq_one_of_mulVec_eq hIrr hRadW hD_diag hD_le ⟨v, hv0, Or.inl hWDv⟩ i₀
    rw [hD_apply, norm_div, Complex.norm_real, Real.norm_eq_abs] at hdeq
    have hEqNorm : |1 - t * B i₀ i₀| = ‖μ‖ :=
      (div_eq_one_iff_eq (ne_of_gt (lt_of_lt_of_le zero_lt_one hge))).mp hdeq
    linarith
  · rw [isSchurStable_iff_forall_mem_spectrum]
    intro μ hμ
    by_contra hge
    push Not at hge
    obtain ⟨v, hv0, hRv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
    set denom : ι → ℂ := fun i ↦ μ * ((1 + t * B i i : ℝ) : ℂ) - ((t * B i i : ℝ) : ℂ)
    have hdenom_ge : ∀ i, 1 ≤ ‖denom i‖ := fun i ↦
      le_trans hge (norm_le_norm_mul_one_add_sub hge (htb i).1)
    have hdenom_ne : ∀ i, denom i ≠ 0 := by
      intro i h0
      have h1 := hdenom_ge i
      rw [h0, norm_zero] at h1
      linarith
    have hrel :
        ∀ i, denom i * v i = ((1 - t * B i i : ℝ) : ℂ) * (W.map Complex.ofRealHom *ᵥ v) i :=
      fun i ↦ opR_eigenvec_entry_eq hB_diag (fun j ↦ by linarith [(htb j).1]) hRv i
    set D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ ((1 - t * B i i : ℝ) : ℂ) / denom i)
    have hD_diag : D.IsDiag := Matrix.isDiag_diagonal _
    have hD_apply : ∀ i, D i i = ((1 - t * B i i : ℝ) : ℂ) / denom i := fun i ↦
      Matrix.diagonal_apply_eq _ i
    have hD_le : ∀ i, ‖D i i‖ ≤ 1 := by
      intro i
      rw [hD_apply, norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact (div_le_one (lt_of_lt_of_le zero_lt_one (hdenom_ge i))).mpr
        (le_trans (h1sub i) (hdenom_ge i))
    have hDWv : (D * W.map Complex.ofRealHom) *ᵥ v = v := by
      ext i
      rw [← Matrix.mulVec_mulVec]
      simp only [D, Matrix.mulVec_diagonal]
      rw [div_mul_eq_mul_div, ← hrel i, mul_div_cancel_left₀ _ (hdenom_ne i)]
    have hdeq :=
      norm_diagonal_eq_one_of_mulVec_eq hIrr hRadW hD_diag hD_le ⟨v, hv0, Or.inr hDWv⟩ i₀
    rw [hD_apply, norm_div, Complex.norm_real, Real.norm_eq_abs] at hdeq
    have hEqNorm : |1 - t * B i₀ i₀| = ‖denom i₀‖ :=
      (div_eq_one_iff_eq (ne_of_gt (lt_of_lt_of_le zero_lt_one (hdenom_ge i₀)))).mp hdeq
    linarith [hdenom_ge i₀]

end RemarkAndProposition

end

end Papers.arxiv_2509_06715
