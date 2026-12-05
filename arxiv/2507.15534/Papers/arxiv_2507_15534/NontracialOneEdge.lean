module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Kiefer, Björn Schäfer, "Complete
   Classification of Directed Quantum Graphs on M2", arXiv:2507.15534 (v2),
   https://arxiv.org/abs/2507.15534v2, DOI: https://doi.org/10.1007/s11005-026-02052-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2507_15534.Isomorphism

import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Nontracial Quantum Graphs with One Quantum Edge on $M_2$

Classification of directed quantum graphs with one quantum edge on $(M_2(\mathbb{C}), \psi_q)$
($q \in (0, 1)$), explicit spanning generators, $4 \times 4$ Kronecker quantum adjacency matrices,
spectra, GNS- and KMS-undirectedness, reflexivity, and loopfreeness of $\mathcal{G}^{(q,1A)}$,
$\mathcal{G}^{(q,1B)}_\alpha$, and $\mathcal{G}^{(q,1C)}_{\alpha,\beta,\gamma}$ under standard
Lean axioms (`arXiv:2507.15534v2`, Section 7).

## Main declarations
* `edgeSpaceQ1A`, `edgeSpaceQ1B`, `edgeSpaceQ1C`, `classification_nontracial_one_edge`: canonical
  nontracial one-edge families on $(M_2(\mathbb{C}), \psi_q)$ and their isomorphism classification.
* `genMatQ1B`, `normConstQ1B`, `adjMatQ1BExplicit`, `edgeSpaceQ1B_eq_span`,
  `adjKroneckerMatrix_edgeSpaceQ1B`, `spectrum_edgeSpaceQ1B`,
  `spectrum_edgeSpaceQ1B_ne_paper_c_smul`, `isKMSUndirected_edgeSpaceQ1B_iff`,
  `isGNSUndirected_edgeSpaceQ1B_iff`, `not_isReflexive_edgeSpaceQ1B`, `isLoopfree_edgeSpaceQ1B_iff`,
  `adjKroneckerMatrix_edgeSpaceQ1B_zero`.
* `genMatQ1C`, `normConstQ1C`, `adjMatQ1CExplicit`, `adjKroneckerMatrix_span_genMatQ1C`, `discQ1C`,
  `sPlusQ1C`, `sMinusQ1C`, `spectrum_edgeSpaceQ1C`, `not_isGNSUndirected_edgeSpaceQ1C`,
  `isKMSUndirected_edgeSpaceQ1C_iff`, `not_isReflexive_edgeSpaceQ1C`, `isLoopfree_edgeSpaceQ1C_iff`.

## Source correspondence
* `\label{ntg::thm:classification_nontracial_qgraphs_with_one_edge}`
  (`Chapter/7_nontracial_1edge.tex`, lines 116–136): `edgeSpaceQ1A`, `edgeSpaceQ1B`,
  `edgeSpaceQ1C`, `classification_nontracial_one_edge`.
* `\label{ntg::prop:qgraph_G_alpha_on_(M2,psi_q)_with_one_edge}` (`lines 146–238`): `genMatQ1B`,
  `normConstQ1B`, `adjMatQ1BExplicit`, `edgeSpaceQ1B_eq_span`, `adjKroneckerMatrix_edgeSpaceQ1B`,
  `spectrum_edgeSpaceQ1B`, `isKMSUndirected_edgeSpaceQ1B_iff`, `isGNSUndirected_edgeSpaceQ1B_iff`,
  `not_isReflexive_edgeSpaceQ1B`, `isLoopfree_edgeSpaceQ1B_iff`.
* `\label{ntg::prop:qgraph_G_alpha,beta,gamma_with_one_edge}` (`lines 243–390`): `genMatQ1C`,
  `normConstQ1C`, `adjMatQ1CExplicit`, `adjKroneckerMatrix_span_genMatQ1C`, `discQ1C`, `sPlusQ1C`,
  `sMinusQ1C`, `spectrum_edgeSpaceQ1C`, `not_isGNSUndirected_edgeSpaceQ1C`,
  `isKMSUndirected_edgeSpaceQ1C_iff`, `not_isReflexive_edgeSpaceQ1C`, `isLoopfree_edgeSpaceQ1C_iff`.

## Formalization Notes
* In `arXiv:2507.15534v2`, `\label{ntg::prop:qgraph_G_alpha_on_(M2,psi_q)_with_one_edge}`
  (`Chapter/7_nontracial_1edge.tex`, line 171), the spectrum of $A_\alpha^{(q,1B)}$ is printed with
  prefactor $c$ instead of $c^{-1}$, whereas $A_\alpha^{(q,1B)}$ on line 158 carries prefactor
  $c^{-1}$. At $q = 1/2$ and $\alpha = 0$ ($c = 4$), the actual spectrum is $\{4, -1, 1/4\}$ rather
  than $\{64, -16, 4\}$ (`spectrum_edgeSpaceQ1B_ne_paper_c_smul`); the sharp $c^{-1}$-scaled
  spectrum is proved in `spectrum_edgeSpaceQ1B`.
-/

public section
noncomputable section

open Matrix Complex
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2507_15534

local notation:max "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Euc4" => EuclideanSpace ℂ (Fin 4)

/-! ### 1. Algebraic, Kronecker, and Spectral Helpers -/

section Helpers

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
private lemma star_eq_self_iff_im_eq_zero (z : ℂ) : star z = z ↔ z.im = 0 := by
  rw [Complex.ext_iff]; simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, true_and]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; rw [Complex.zero_cpow (by norm_num)]; norm_num
  · rw [← Complex.cpow_nat_mul z 2 (1 / 2 : ℂ), show (2 : ℕ) * (1 / 2 : ℂ) = 1 by norm_num,
      Complex.cpow_one]
private lemma mem_spectrum_matrix_fin_four_iff (M : Mat 4) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ (algebraMap ℂ (Mat 4) μ - M).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
private lemma spectrum_smul_diagonal_fin_four {c : ℂ} (d : Fin 4 → ℂ) :
    spectrum ℂ (c • Matrix.diagonal d) = {c * d 0, c * d 1, c * d 2, c * d 3} := by
  ext μ; rw [mem_spectrum_matrix_fin_four_iff]
  have hdiag : algebraMap ℂ (Mat 4) μ - c • Matrix.diagonal d =
      Matrix.diagonal (fun i : Fin 4 ↦ μ - c * d i) := by
    ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private def kronFin2 (A B : Mat 2) : Mat 4 :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B)
private lemma kronFin2_mul (A₁ B₁ A₂ B₂ : Mat 2) :
    kronFin2 A₁ B₁ * kronFin2 A₂ B₂ = kronFin2 (A₁ * A₂) (B₁ * B₂) := by
  ext idx₁ idx₂
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective idx₁
  obtain ⟨⟨k, l⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective idx₂
  rw [Matrix.mul_apply, ← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type]
  simp only [kronFin2, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.mul_apply]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
private lemma kronFin2_one : kronFin2 1 1 = 1 := by
  ext idx₁ idx₂
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective idx₁
  obtain ⟨⟨k, l⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective idx₂
  simp only [kronFin2, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
private lemma finProdFinEquiv_symm_four :
    (finProdFinEquiv (m := 2) (n := 2)).symm 0 = (0, 0) ∧
    (finProdFinEquiv (m := 2) (n := 2)).symm 1 = (0, 1) ∧
    (finProdFinEquiv (m := 2) (n := 2)).symm 2 = (1, 0) ∧
    (finProdFinEquiv (m := 2) (n := 2)).symm 3 = (1, 1) := by decide
private lemma kronFin2_diagonal (d₁ d₂ : Fin 2 → ℂ) :
    kronFin2 (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      Matrix.diagonal ![d₁ 0 * d₂ 0, d₁ 0 * d₂ 1, d₁ 1 * d₂ 0, d₁ 1 * d₂ 1] := by
  obtain ⟨h00, h01, h10, h11⟩ := finProdFinEquiv_symm_four
  ext a b; fin_cases a <;> fin_cases b <;> simp [kronFin2, h00, h01, h10, h11]
private lemma kronFin2_of_two (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℂ) :
    kronFin2 (Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]]) (Matrix.of ![![b₀₀, b₀₁], ![b₁₀, b₁₁]]) =
      Matrix.of ![![a₀₀ * b₀₀, a₀₀ * b₀₁, a₀₁ * b₀₀, a₀₁ * b₀₁],
        ![a₀₀ * b₁₀, a₀₀ * b₁₁, a₀₁ * b₁₀, a₀₁ * b₁₁],
        ![a₁₀ * b₀₀, a₁₀ * b₀₁, a₁₁ * b₀₀, a₁₁ * b₀₁],
        ![a₁₀ * b₁₀, a₁₀ * b₁₁, a₁₁ * b₁₀, a₁₁ * b₁₁]] := by
  obtain ⟨h00, h01, h10, h11⟩ := finProdFinEquiv_symm_four
  ext a b; fin_cases a <;> fin_cases b <;> simp [kronFin2, h00, h01, h10, h11]

private lemma exists_upperTri_conj_fin_two (A : Mat 2) {s₁ s₂ : ℂ}
    (hs_add : s₁ + s₂ = A 0 0 + A 1 1) (hs_mul : s₁ * s₂ = A 0 0 * A 1 1 - A 0 1 * A 1 0) :
    ∃ (P Pinv : Mat 2) (a₁ a₂ u : ℂ), Pinv * P = 1 ∧
      Pinv * A * P = Matrix.of ![![a₁, u], ![0, a₂]] ∧
      ((a₁ = s₁ ∧ a₂ = s₂) ∨ (a₁ = s₂ ∧ a₂ = s₁)) := by
  by_cases h10 : A 1 0 = 0
  · refine ⟨1, 1, A 0 0, A 1 1, A 0 1, mul_one 1, ?_, ?_⟩
    · rw [one_mul, mul_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [h10]
    · have hfac : (A 0 0 - s₁) * (A 0 0 - s₂) = 0 := by
        rw [h10, mul_zero, sub_zero] at hs_mul; linear_combination -A 0 0 * hs_add + hs_mul
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have ha1 := sub_eq_zero.mp h1; exact Or.inl ⟨ha1, by linear_combination -hs_add - ha1⟩
      · have ha2 := sub_eq_zero.mp h2; exact Or.inr ⟨ha2, by linear_combination -hs_add - ha2⟩
  · let P : Mat 2 := Matrix.of ![![s₁ - A 1 1, 1], ![A 1 0, 0]]
    let Pinv : Mat 2 := Matrix.of ![![0, (A 1 0)⁻¹], ![1, -(s₁ - A 1 1) * (A 1 0)⁻¹]]
    let U : Mat 2 := Matrix.of ![![s₁, 1], ![0, s₂]]
    have hPinvP : Pinv * P = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j
      · simp [P, Pinv, inv_mul_cancel₀ h10]
      · simp [P, Pinv]
      · simp [P, Pinv]; field_simp [h10]; ring
      · simp [P, Pinv]
    have hAP : A * P = P * U := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, P, U, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      · linear_combination -s₁ * hs_add + hs_mul
      · linear_combination -hs_add
      · ring
      · ring
    exact ⟨P, Pinv, s₁, s₂, 1, hPinvP, by rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hPinvP,
      one_mul], Or.inl ⟨rfl, rfl⟩⟩

private lemma spectrum_smul_kronFin2 {c : ℂ} (A B : Mat 2) {s₁ s₂ t₁ t₂ : ℂ}
    (hs_add : s₁ + s₂ = A 0 0 + A 1 1) (hs_mul : s₁ * s₂ = A 0 0 * A 1 1 - A 0 1 * A 1 0)
    (ht_add : t₁ + t₂ = B 0 0 + B 1 1) (ht_mul : t₁ * t₂ = B 0 0 * B 1 1 - B 0 1 * B 1 0) :
    spectrum ℂ (c • kronFin2 A B) =
      {c * (s₁ * t₁), c * (s₁ * t₂), c * (s₂ * t₁), c * (s₂ * t₂)} := by
  obtain ⟨P, Pinv, a₁, a₂, u, hPinvP, hU, ha⟩ := exists_upperTri_conj_fin_two A hs_add hs_mul
  obtain ⟨Q, Qinv, b₁, b₂, v, hQinvQ, hV, hb⟩ := exists_upperTri_conj_fin_two B ht_add ht_mul
  let U : Mat 2 := Matrix.of ![![a₁, u], ![0, a₂]]; let V : Mat 2 := Matrix.of ![![b₁, v], ![0, b₂]]
  let R := kronFin2 P Q; let Rinv := kronFin2 Pinv Qinv
  have hRinvR : Rinv * R = 1 := by
    dsimp only [R, Rinv]; rw [kronFin2_mul, hPinvP, hQinvQ, kronFin2_one]
  have hdetR : Rinv.det * R.det = 1 := by rw [← Matrix.det_mul, hRinvR, Matrix.det_one]
  have hconj : Rinv * kronFin2 A B * R = kronFin2 U V := by
    dsimp only [R, Rinv, U, V]; rw [kronFin2_mul, kronFin2_mul, hU, hV]
  ext μ; rw [mem_spectrum_matrix_fin_four_iff]
  have hsim : Rinv * (algebraMap ℂ (Mat 4) μ - c • kronFin2 A B) * R =
      algebraMap ℂ (Mat 4) μ - c • kronFin2 U V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, hRinvR, Matrix.mul_smul, Matrix.smul_mul, hconj]
  have hdet_eq : (algebraMap ℂ (Mat 4) μ - c • kronFin2 A B).det =
      (algebraMap ℂ (Mat 4) μ - c • kronFin2 U V).det := by
    calc (algebraMap ℂ (Mat 4) μ - c • kronFin2 A B).det
        = Rinv.det * (algebraMap ℂ (Mat 4) μ - c • kronFin2 A B).det * R.det := by
          linear_combination -(algebraMap ℂ (Mat 4) μ - c • kronFin2 A B).det * hdetR
      _ = (Rinv * (algebraMap ℂ (Mat 4) μ - c • kronFin2 A B) * R).det := by
          rw [← Matrix.det_mul, ← Matrix.det_mul]
      _ = (algebraMap ℂ (Mat 4) μ - c • kronFin2 U V).det := by rw [hsim]
  have hdet_tri : (algebraMap ℂ (Mat 4) μ - c • kronFin2 U V).det =
      (μ - c * (a₁ * b₁)) * (μ - c * (a₁ * b₂)) * (μ - c * (a₂ * b₁)) * (μ - c * (a₂ * b₂)) := by
    dsimp only [U, V]; rw [kronFin2_of_two, Matrix.det_fin_four]
    simp only [Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
      (by decide : ¬((0 : Fin 4) = 1)), (by decide : ¬((0 : Fin 4) = 2)),
      (by decide : ¬((0 : Fin 4) = 3)), (by decide : ¬((1 : Fin 4) = 0)),
      (by decide : ¬((1 : Fin 4) = 2)), (by decide : ¬((1 : Fin 4) = 3)),
      (by decide : ¬((2 : Fin 4) = 0)), (by decide : ¬((2 : Fin 4) = 1)),
      (by decide : ¬((2 : Fin 4) = 3)), (by decide : ¬((3 : Fin 4) = 0)),
      (by decide : ¬((3 : Fin 4) = 1)), (by decide : ¬((3 : Fin 4) = 2)),
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hdet_eq, hdet_tri]
  simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

private lemma adjKroneckerMatrix_psiQ_span_singleton {q c : ℝ} (hq0 : 0 < q) (hc : 0 < c)
    {T : Mat 2}
    (hnorm : kmsInvInner (psiQ q) (psiQ_isFaithfulPosFunctional hq0) T T = (c : ℂ)) :
    let W : Mat 2 := Matrix.diagonal ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), 1] * T *
      Matrix.diagonal ![((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), 1]
    adjKroneckerMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (Submodule.span ℂ {T}) =
      ((c⁻¹ : ℝ) : ℂ) • kronFin2 W (W.map star) := by
  intro W; let s : ℝ := (Real.sqrt c)⁻¹
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hc).ne')
  have hs_sq : s * s = c⁻¹ := by dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt hc.le]
  let X : Fin 1 → Mat 2 := fun _ ↦ (s : ℂ) • T
  have hONB : IsKMSInvONB (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
      (Submodule.span ℂ {T}) X := by
    rw [isKMSInvONB_def]
    refine ⟨fun _ ↦ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self T),
      fun i j ↦ ?_, ?_⟩
    · rw [Subsingleton.elim i j, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; dsimp only [X]
      rw [kmsInvInner_smul_left, kmsInvInner_smul_right, hnorm, Complex.star_def,
        Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hs_sq, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hc.ne', Complex.ofReal_one]
    · refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨_, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self T)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hsm := Submodule.smul_mem (Submodule.span ℂ (Set.range X)) (s : ℂ)⁻¹
          (Submodule.subset_span ⟨0, rfl⟩)
        dsimp only [X] at hsm; rwa [inv_smul_smul₀ hs_ne] at hsm
  rw [adjKroneckerMatrix_eq_sum_map_star_of_isKMSInvONB hONB, Fin.sum_univ_one]
  have hconj : densityMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) ^ (-(1 / 4 : ℝ)) * X 0 *
      densityMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) ^ (1 / 4 : ℝ) = (s : ℂ) • W := by
    dsimp only [X, W]; rw [densityMatrix_psiQ hq0, Matrix.mul_smul, Matrix.smul_mul,
      densityQ_rpow_neg_quarter_mul_mul_quarter hq0]
  rw [hconj]; ext idx₁ idx₂
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective idx₁
  obtain ⟨⟨k, l⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective idx₂
  simp only [kronFin2, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  rw [← hs_sq, Complex.ofReal_mul]; ring

private lemma pauliMat_one_two_diag_zero :
    (pauliMat 1 0 0 = 0 ∧ pauliMat 1 1 1 = 0) ∧ (pauliMat 2 0 0 = 0 ∧ pauliMat 2 1 1 = 0) := by
  have hqHalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hdiag : ∀ (v : Euc4) (M : Mat 2),
      (∀ (q : ℝ) (hq : 0 < q), qPauliLinearEquiv hq v = M) →
      v 0 = 0 → M 0 0 = 0 ∧ M 1 1 = 0 := fun v M hM hv0 ↦ by
    have h1 := kmsInvInner_psiQ_one_left_qPauliLinearEquiv one_pos v
    have h2 := kmsInvInner_psiQ_one_left_qPauliLinearEquiv hqHalf v
    rw [hM 1 one_pos, inner_qPauliVec1A_right, hv0, kmsInvInner_one_left,
      densityMatrix_psiQ one_pos, densityQ_inv one_pos, Matrix.trace_fin_two,
      Matrix.mul_diagonal] at h1
    rw [hM (1 / 2) hqHalf, inner_qPauliVec1A_right, hv0, kmsInvInner_one_left,
      densityMatrix_psiQ hqHalf, densityQ_inv hqHalf, Matrix.trace_fin_two,
      Matrix.mul_diagonal] at h2
    simp only [Fin.isValue, Matrix.cons_val_zero] at h1 h2; norm_num at h1 h2
    exact ⟨by linear_combination (8 / 3 : ℂ) * h1 - (5 / 3 : ℂ) * h2,
      by linear_combination -(2 / 3 : ℂ) * h1 + (5 / 3 : ℂ) * h2⟩
  exact ⟨hdiag (WithLp.toLp 2 ![0, 1, 0, 0]) (pauliMat 1)
      (fun q hq ↦ by simp [qPauliLinearEquiv_apply]) rfl,
    hdiag (WithLp.toLp 2 ![0, 0, 1, 0]) (pauliMat 2)
      (fun q hq ↦ by simp [qPauliLinearEquiv_apply]) rfl⟩

private lemma pauliMat_one_two_offdiag :
    ∃ (u : ℂ) (ε : ℝ), u * star u = 1 ∧ ε ^ 2 = 1 ∧
      pauliMat 1 = Matrix.of ![![0, u], ![star u, 0]] ∧
      pauliMat 2 = Matrix.of
        ![![0, -(ε : ℂ) * Complex.I * u], ![(ε : ℂ) * Complex.I * star u, 0]] := by
  obtain ⟨⟨h100, h111⟩, ⟨h200, h211⟩⟩ := pauliMat_one_two_diag_zero
  let u : ℂ := pauliMat 1 0 1; let v : ℂ := pauliMat 2 0 1
  have h110 : pauliMat 1 1 0 = star u := by
    simpa [u, star_eq_conjTranspose] using (congrFun (congrFun (star_pauliMat 1) 1) 0).symm
  have h210 : pauliMat 2 1 0 = star v := by
    simpa [v, star_eq_conjTranspose] using (congrFun (congrFun (star_pauliMat 2) 1) 0).symm
  have hM1 : pauliMat 1 = Matrix.of ![![0, u], ![star u, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u, h100, h111, h110]
  have hM2 : pauliMat 2 = Matrix.of ![![0, v], ![star v, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [v, h200, h211, h210]
  have hu_norm : u * star u = 1 := by
    have htr := trace_pauliMat_mul_pauliMat 1 1; rw [hM1, Matrix.trace_fin_two] at htr
    simp only [↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero] at htr
    linear_combination htr / 2
  have hv_norm : v * star v = 1 := by
    have htr := trace_pauliMat_mul_pauliMat 2 2; rw [hM2, Matrix.trace_fin_two] at htr
    simp only [↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero] at htr
    linear_combination htr / 2
  have huv_orth : u * star v + star u * v = 0 := by
    have htr := trace_pauliMat_mul_pauliMat 1 2; rw [hM1, hM2, Matrix.trace_fin_two] at htr
    simpa [(by decide : ¬((1 : Fin 4) = 2)), Matrix.mul_apply, Fin.sum_univ_two] using htr
  let z : ℂ := v * star u
  have hz_add : z + star z = 0 := by
    dsimp only [z]; rw [star_mul', star_star]; linear_combination huv_orth
  have hz_norm : z * star z = 1 := by
    dsimp only [z]; rw [star_mul', star_star]; linear_combination (v * star v) * hu_norm + hv_norm
  have hz_re : z.re = 0 := by
    have hre := congrArg Complex.re hz_add
    simp only [add_re, Complex.star_def, conj_re, zero_re] at hre; linarith
  have hz_im_sq : z.im ^ 2 = 1 := by
    have hre := congrArg Complex.re hz_norm
    simp only [mul_re, Complex.star_def, conj_re, conj_im, hz_re, mul_zero, zero_sub,
      one_re] at hre; linarith
  let ε : ℝ := -z.im
  have hε_sq : ε ^ 2 = 1 := by dsimp only [ε]; linear_combination hz_im_sq
  have hz_eq : z = -(ε : ℂ) * Complex.I := Complex.ext (by simp [hz_re]) (by simp [ε])
  have hv_eq : v = -(ε : ℂ) * Complex.I * u := by
    rw [show v = z * u by dsimp only [z]; linear_combination -v * hu_norm, hz_eq]
  have hsv_eq : star v = (ε : ℂ) * Complex.I * star u := by
    rw [hv_eq]; simp only [Complex.star_def, map_mul, map_neg, conj_ofReal, conj_I]; ring
  exact ⟨u, ε, hu_norm, hε_sq, hM1, by rw [hM2, hsv_eq, hv_eq]⟩

end Helpers

/-! ### 2. Canonical Nontracial One-Edge Families and Classification -/

section ClassificationOneEdge

/-- Quantum edge space $S^{(q,1A)} \subseteq M_2(\mathbb{C})$ with $q$-adjusted Pauli space
$V^{(q,1A)} = \mathrm{span}\{e_1\}$. -/
def edgeSpaceQ1A {q : ℝ} (hq0 : 0 < q) : Submodule ℂ (Mat 2) :=
  edgeSpaceOfQPauliSpace hq0 qPauliSpace1A
/-- Definitional formula for `edgeSpaceQ1A`. -/
theorem edgeSpaceQ1A_def {q : ℝ} (hq0 : 0 < q) :
    edgeSpaceQ1A hq0 = edgeSpaceOfQPauliSpace hq0 qPauliSpace1A := by rfl
/-- The $q$-adjusted Pauli space of `edgeSpaceQ1A hq0` is `qPauliSpace1A`. -/
@[simp, grind =] theorem qPauliSpace_edgeSpaceQ1A {q : ℝ} (hq0 : 0 < q) :
    qPauliSpace hq0 (edgeSpaceQ1A hq0) = qPauliSpace1A := by
  rw [edgeSpaceQ1A_def, qPauliSpace_edgeSpaceOfQPauliSpace]
/-- `edgeSpaceQ1A hq0` coincides with the trivial quantum edge space $\mathrm{span}\{I_2\}$. -/
theorem edgeSpaceQ1A_eq_trivialEdgeSpace {q : ℝ} (hq0 : 0 < q) :
    edgeSpaceQ1A hq0 = trivialEdgeSpace 2 := by
  rw [edgeSpaceQ1A_def, edgeSpaceOfQPauliSpace_def, qPauliSpace1A_def, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_coe, qPauliLinearEquiv_qPauliVec1A, trivialEdgeSpace_def]
/-- Membership characterization for `edgeSpaceQ1A`. -/
@[simp, grind =] theorem mem_edgeSpaceQ1A_iff {q : ℝ} {hq0 : 0 < q} {X : Mat 2} :
    X ∈ edgeSpaceQ1A hq0 ↔ X ∈ trivialEdgeSpace 2 := by rw [edgeSpaceQ1A_eq_trivialEdgeSpace]
/-- `edgeSpaceQ1A hq0` has $1$ quantum edge. -/
@[simp, grind =] theorem numQuantumEdges_edgeSpaceQ1A {q : ℝ} (hq0 : 0 < q) :
    numQuantumEdges (edgeSpaceQ1A hq0) = 1 := by
  rw [edgeSpaceQ1A_def, numQuantumEdges_edgeSpaceOfQPauliSpace, finrank_qPauliSpace1A]

/-- Quantum edge space $S^{(q,1B)}_\alpha \subseteq M_2(\mathbb{C})$ with $q$-adjusted Pauli space
$V^{(q,1B)}_\alpha = \mathrm{span}\{(\alpha, 0, 0, 1)^t\}$. -/
def edgeSpaceQ1B {q : ℝ} (hq0 : 0 < q) (α : ℂ) : Submodule ℂ (Mat 2) :=
  edgeSpaceOfQPauliSpace hq0 (qPauliSpace1B α)
/-- Definitional formula for `edgeSpaceQ1B`. -/
theorem edgeSpaceQ1B_def {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    edgeSpaceQ1B hq0 α = edgeSpaceOfQPauliSpace hq0 (qPauliSpace1B α) := by rfl
/-- Membership characterization for `edgeSpaceQ1B`. -/
@[simp, grind =] theorem mem_edgeSpaceQ1B_iff {q : ℝ} {hq0 : 0 < q} {α : ℂ} {X : Mat 2} :
    X ∈ edgeSpaceQ1B hq0 α ↔ (qPauliLinearEquiv hq0).symm X ∈ qPauliSpace1B α := by
  rw [edgeSpaceQ1B_def, mem_edgeSpaceOfQPauliSpace_iff]
/-- The $q$-adjusted Pauli space of `edgeSpaceQ1B hq0 α` is `qPauliSpace1B α`. -/
@[simp, grind =] theorem qPauliSpace_edgeSpaceQ1B {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    qPauliSpace hq0 (edgeSpaceQ1B hq0 α) = qPauliSpace1B α := by
  rw [edgeSpaceQ1B_def, qPauliSpace_edgeSpaceOfQPauliSpace]
/-- `edgeSpaceQ1B hq0 α` has $1$ quantum edge. -/
@[simp, grind =] theorem numQuantumEdges_edgeSpaceQ1B {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    numQuantumEdges (edgeSpaceQ1B hq0 α) = 1 := by
  rw [edgeSpaceQ1B_def, numQuantumEdges_edgeSpaceOfQPauliSpace, finrank_qPauliSpace1B]

/-- Quantum edge space $S^{(q,1C)}_{\alpha,\beta,\gamma} \subseteq M_2(\mathbb{C})$ with
$q$-adjusted Pauli space $V^{(q,1C)}_{\alpha,\beta,\gamma} =
\mathrm{span}\{(\alpha, 1, i\beta, \gamma)^t\}$. -/
def edgeSpaceQ1C {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) : Submodule ℂ (Mat 2) :=
  edgeSpaceOfQPauliSpace hq0 (qPauliSpace1C α β γ)
/-- Definitional formula for `edgeSpaceQ1C`. -/
theorem edgeSpaceQ1C_def {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    edgeSpaceQ1C hq0 α β γ = edgeSpaceOfQPauliSpace hq0 (qPauliSpace1C α β γ) := by rfl
/-- Membership characterization for `edgeSpaceQ1C`. -/
@[simp, grind =] theorem mem_edgeSpaceQ1C_iff {q : ℝ} {hq0 : 0 < q} {α : ℂ} {β : ℝ} {γ : ℂ}
    {X : Mat 2} :
    X ∈ edgeSpaceQ1C hq0 α β γ ↔ (qPauliLinearEquiv hq0).symm X ∈ qPauliSpace1C α β γ := by
  rw [edgeSpaceQ1C_def, mem_edgeSpaceOfQPauliSpace_iff]
/-- The $q$-adjusted Pauli space of `edgeSpaceQ1C hq0 α β γ` is `qPauliSpace1C α β γ`. -/
@[simp, grind =] theorem qPauliSpace_edgeSpaceQ1C {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    qPauliSpace hq0 (edgeSpaceQ1C hq0 α β γ) = qPauliSpace1C α β γ := by
  rw [edgeSpaceQ1C_def, qPauliSpace_edgeSpaceOfQPauliSpace]
/-- `edgeSpaceQ1C hq0 α β γ` has $1$ quantum edge. -/
@[simp, grind =] theorem numQuantumEdges_edgeSpaceQ1C {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ)
    (γ : ℂ) : numQuantumEdges (edgeSpaceQ1C hq0 α β γ) = 1 := by
  rw [edgeSpaceQ1C_def, numQuantumEdges_edgeSpaceOfQPauliSpace, finrank_qPauliSpace1C]

private lemma map_blockDiag1SO21_eq_inv_iff (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (U W : Submodule ℂ Euc4) :
    U.map (blockDiag1SO21 R).toLinearMap = W ↔ W.map (blockDiag1SO21 R⁻¹).toLinearMap = U := by
  have hcomp : ∀ R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ V : Submodule ℂ Euc4,
      (V.map (blockDiag1SO21 R₂).toLinearMap).map (blockDiag1SO21 R₁).toLinearMap =
        V.map (blockDiag1SO21 (R₁ * R₂)).toLinearMap := fun R₁ R₂ V ↦ by
    rw [← Submodule.map_comp]; congr 1; ext u; simp [blockDiag1SO21_mul]
  exact ⟨fun h ↦ by rw [← h, hcomp, inv_mul_cancel, blockDiag1SO21_one]; exact Submodule.map_id U,
    fun h ↦ by rw [← h, hcomp, mul_inv_cancel, blockDiag1SO21_one]; exact Submodule.map_id W⟩

/-- A quantum edge space on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$) is isomorphic to
`edgeSpaceQ1A hq0` if and only if it equals `edgeSpaceQ1A hq0`. -/
theorem isIsomorphicEdgeSpace_edgeSpaceQ1A_right_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : Submodule ℂ (Mat 2)) :
    IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1A hq0) ↔ S = edgeSpaceQ1A hq0 := by
  rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ1A]
  refine ⟨fun ⟨R, hR⟩ ↦ qPauliSpace_injective hq0 ?_, fun h ↦ ⟨1, by rw [h]; simp⟩⟩
  have hinv := (map_blockDiag1SO21_eq_inv_iff R (qPauliSpace hq0 S) qPauliSpace1A).mp hR
  rw [map_blockDiag1SO21_qPauliSpace1A] at hinv; rw [qPauliSpace_edgeSpaceQ1A, hinv]
/-- A quantum edge space on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$) is isomorphic to
`edgeSpaceQ1B hq0 α` if and only if it equals `edgeSpaceQ1B hq0 α`. -/
theorem isIsomorphicEdgeSpace_edgeSpaceQ1B_right_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : Submodule ℂ (Mat 2)) (α : ℂ) :
    IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1B hq0 α) ↔ S = edgeSpaceQ1B hq0 α := by
  rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ1B]
  refine ⟨fun ⟨R, hR⟩ ↦ qPauliSpace_injective hq0 ?_, fun h ↦ ⟨1, by rw [h]; simp⟩⟩
  have hinv := (map_blockDiag1SO21_eq_inv_iff R (qPauliSpace hq0 S) (qPauliSpace1B α)).mp hR
  rw [map_blockDiag1SO21_qPauliSpace1B] at hinv; rw [qPauliSpace_edgeSpaceQ1B, hinv]
/-- Parameter uniqueness within family (1B): `edgeSpaceQ1B hq0 α` and `edgeSpaceQ1B hq0 α'` are
isomorphic on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$) if and only if $\alpha = \alpha'$. -/
@[grind =] theorem isIsomorphicEdgeSpace_edgeSpaceQ1B_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α α' : ℂ) :
    IsIsomorphicEdgeSpace (psiQ q) (edgeSpaceQ1B hq0 α) (edgeSpaceQ1B hq0 α') ↔ α = α' := by
  rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ1B,
    qPauliSpace_edgeSpaceQ1B]
  exact ⟨fun ⟨R, hR⟩ ↦ (qPauliSpace1B_orbit_eq_iff α α' R).mp hR, fun h ↦ ⟨1, by subst h; simp⟩⟩
/-- Parameter uniqueness within family (1C): for $(\alpha, \beta, \gamma),
(\alpha', \beta', \gamma') \in J^{(q,1C)}$, `edgeSpaceQ1C hq0 α β γ` and
`edgeSpaceQ1C hq0 α' β' γ'` are isomorphic on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$) if and
only if $(\alpha, \beta, \gamma) = (\alpha', \beta', \gamma')$. -/
theorem isIsomorphicEdgeSpace_edgeSpaceQ1C_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α α' : ℂ} {β β' : ℝ} {γ γ' : ℂ} (h : InIndexSetQ1C α β γ) (h' : InIndexSetQ1C α' β' γ') :
    IsIsomorphicEdgeSpace (psiQ q) (edgeSpaceQ1C hq0 α β γ) (edgeSpaceQ1C hq0 α' β' γ') ↔
      α = α' ∧ β = β' ∧ γ = γ' := by
  rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ1C,
    qPauliSpace_edgeSpaceQ1C, qPauliSpace1C_orbit_eq_iff h h']
/-- Family (1A) and family (1B) are disjoint up to quantum graph isomorphism on
$(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$). -/
theorem not_isIsomorphicEdgeSpace_edgeSpaceQ1A_edgeSpaceQ1B {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α : ℂ) : ¬ IsIsomorphicEdgeSpace (psiQ q) (edgeSpaceQ1A hq0) (edgeSpaceQ1B hq0 α) := by
  rw [isIsomorphicEdgeSpace_edgeSpaceQ1B_right_iff hq0 hq1]
  exact fun h ↦ qPauliSpace1A_ne_qPauliSpace1B α (by simpa using congrArg (qPauliSpace hq0) h)
/-- Family (1A) and family (1C) are disjoint up to quantum graph isomorphism on
$(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$). -/
theorem not_isIsomorphicEdgeSpace_edgeSpaceQ1A_edgeSpaceQ1C {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α : ℂ) (β : ℝ) (γ : ℂ) :
    ¬ IsIsomorphicEdgeSpace (psiQ q) (edgeSpaceQ1A hq0) (edgeSpaceQ1C hq0 α β γ) := fun h ↦ by
  obtain ⟨R, hR⟩ := (isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1 _ _).mp h.symm
  rw [qPauliSpace_edgeSpaceQ1C, qPauliSpace_edgeSpaceQ1A] at hR
  exact map_qPauliSpace1C_ne_qPauliSpace1A α β γ R hR
/-- Family (1B) and family (1C) are disjoint up to quantum graph isomorphism on
$(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$). -/
theorem not_isIsomorphicEdgeSpace_edgeSpaceQ1B_edgeSpaceQ1C {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α α' : ℂ) (β : ℝ) (γ : ℂ) :
    ¬ IsIsomorphicEdgeSpace (psiQ q) (edgeSpaceQ1B hq0 α) (edgeSpaceQ1C hq0 α' β γ) := fun h ↦ by
  obtain ⟨R, hR⟩ := (isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1 _ _).mp h.symm
  rw [qPauliSpace_edgeSpaceQ1C, qPauliSpace_edgeSpaceQ1B] at hR
  exact map_qPauliSpace1C_ne_qPauliSpace1B α α' β γ R hR

/-- **Classification of nontracial quantum graphs with one quantum edge on
$(M_2(\mathbb{C}), \psi_q)$** ($q \in (0, 1)$): every quantum edge space $S \subseteq
M_2(\mathbb{C})$ with `numQuantumEdges S = 1` satisfies exclusively one of:
1. $S = \mathrm{trivialEdgeSpace}\;2$ (`edgeSpaceQ1A hq0`);
2. $S$ is isomorphic (and equal) to `edgeSpaceQ1B hq0 α` for a unique $\alpha \in \mathbb{C}$; or
3. $S$ is isomorphic to `edgeSpaceQ1C hq0 α β γ` for a unique $(\alpha, \beta, \gamma) \in
   J^{(q,1C)}$. -/
theorem classification_nontracial_one_edge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {S : Submodule ℂ (Mat 2)} (hS : numQuantumEdges S = 1) :
    (S = trivialEdgeSpace 2 ∧
      (¬ ∃ α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1B hq0 α)) ∧
      (¬ ∃ p : ℂ × ℝ × ℂ, IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2))) ∨
    ((∃! α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1B hq0 α)) ∧
      S ≠ trivialEdgeSpace 2 ∧
      (¬ ∃ p : ℂ × ℝ × ℂ, IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2))) ∨
    ((∃! p : ℂ × ℝ × ℂ, InIndexSetQ1C p.1 p.2.1 p.2.2 ∧
        IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2)) ∧
      S ≠ trivialEdgeSpace 2 ∧
      (¬ ∃ α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1B hq0 α))) := by
  have hdim : Module.finrank ℂ (qPauliSpace hq0 S) = 1 := by rw [finrank_qPauliSpace, hS]
  have hisoB : ∀ α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1B hq0 α) ↔
      qPauliSpace hq0 S = qPauliSpace1B α := fun α ↦ by
    rw [isIsomorphicEdgeSpace_edgeSpaceQ1B_right_iff hq0 hq1]
    exact ⟨fun h ↦ by rw [h, qPauliSpace_edgeSpaceQ1B],
      fun h ↦ qPauliSpace_injective hq0 (h.trans (qPauliSpace_edgeSpaceQ1B hq0 α).symm)⟩
  have hisoC : ∀ p : ℂ × ℝ × ℂ,
      IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2) ↔
        ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
          (qPauliSpace hq0 S).map (blockDiag1SO21 R).toLinearMap =
            qPauliSpace1C p.1 p.2.1 p.2.2 := fun p ↦ by
    rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ1C]
  have htriv : S = trivialEdgeSpace 2 ↔ qPauliSpace hq0 S = qPauliSpace1A := by
    rw [← edgeSpaceQ1A_eq_trivialEdgeSpace hq0]
    exact ⟨fun h ↦ by rw [h, qPauliSpace_edgeSpaceQ1A],
      fun h ↦ qPauliSpace_injective hq0 (h.trans (qPauliSpace_edgeSpaceQ1A hq0).symm)⟩
  simp_rw [not_congr htriv, htriv, hisoB, hisoC]
  exact classification_of_lines_C4_so2 hdim

end ClassificationOneEdge

/-! ### 3. Explicit Structure and Spectrum of $\mathcal{G}^{(q,1B)}_\alpha$ -/

section Family1B

/-- Canonical diagonal spanning matrix $\mathrm{diag}(\alpha + q^{-2}, \alpha - 1)$ of
$S^{(q,1B)}_\alpha$. -/
def genMatQ1B (q : ℝ) (α : ℂ) : Mat 2 := Matrix.diagonal ![α + ((q⁻¹ ^ 2 : ℝ) : ℂ), α - 1]
/-- Definitional formula for `genMatQ1B`. -/
theorem genMatQ1B_def (q : ℝ) (α : ℂ) :
    genMatQ1B q α = Matrix.diagonal ![α + ((q⁻¹ ^ 2 : ℝ) : ℂ), α - 1] := by rfl
/-- Entry `(0, 0)` of `genMatQ1B q α`. -/
@[simp, grind =] theorem genMatQ1B_apply_zero_zero (q : ℝ) (α : ℂ) :
    genMatQ1B q α 0 0 = α + ((q⁻¹ ^ 2 : ℝ) : ℂ) := by simp [genMatQ1B]
/-- Entry `(1, 1)` of `genMatQ1B q α`. -/
@[simp, grind =] theorem genMatQ1B_apply_one_one (q : ℝ) (α : ℂ) :
    genMatQ1B q α 1 1 = α - 1 := by simp [genMatQ1B]
/-- Entry `(0, 1)` of `genMatQ1B q α`. -/
@[simp, grind =] theorem genMatQ1B_apply_zero_one (q : ℝ) (α : ℂ) :
    genMatQ1B q α 0 1 = 0 := by simp [genMatQ1B]
/-- Entry `(1, 0)` of `genMatQ1B q α`. -/
@[simp, grind =] theorem genMatQ1B_apply_one_zero (q : ℝ) (α : ℂ) :
    genMatQ1B q α 1 0 = 0 := by simp [genMatQ1B]
/-- `qPauliLinearEquiv hq0` maps `qPauliVec1B α` to `genMatQ1B q α`. -/
@[simp, grind =] theorem qPauliLinearEquiv_qPauliVec1B {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    qPauliLinearEquiv hq0 (qPauliVec1B α) = genMatQ1B q α := by
  rw [qPauliLinearEquiv_apply, pauliMat_zero_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]
/-- Explicit spanning generator description $S^{(q,1B)}_\alpha =
\mathrm{span}\{\mathrm{diag}(\alpha + q^{-2}, \alpha - 1)\}$. -/
theorem edgeSpaceQ1B_eq_span {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    edgeSpaceQ1B hq0 α = Submodule.span ℂ {genMatQ1B q α} := by
  rw [edgeSpaceQ1B_def, edgeSpaceOfQPauliSpace_def, qPauliSpace1B_def, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_coe, qPauliLinearEquiv_qPauliVec1B]

/-- Squared $\psi_q^{-1}$-KMS norm constant
$c = (1 + q^2)^{-1} (q^2 |\alpha + q^{-2}|^2 + |\alpha - 1|^2)$ of `genMatQ1B q α`. -/
def normConstQ1B (q : ℝ) (α : ℂ) : ℝ :=
  (1 + q ^ 2)⁻¹ * (q ^ 2 * ‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ)‖ ^ 2 + ‖α - 1‖ ^ 2)
/-- Definitional formula for `normConstQ1B`. -/
theorem normConstQ1B_def : normConstQ1B = fun q α ↦
    (1 + q ^ 2)⁻¹ * (q ^ 2 * ‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ)‖ ^ 2 + ‖α - 1‖ ^ 2) := by rfl
/-- Evaluation formula for `normConstQ1B`. -/
@[simp, grind =] theorem normConstQ1B_apply (q : ℝ) (α : ℂ) : normConstQ1B q α =
    (1 + q ^ 2)⁻¹ * (q ^ 2 * ‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ)‖ ^ 2 + ‖α - 1‖ ^ 2) := by rfl

/-- Positivity of `normConstQ1B q α` for $q > 0$ and every $\alpha \in \mathbb{C}$. -/
theorem normConstQ1B_pos {q : ℝ} (hq0 : 0 < q) (α : ℂ) : 0 < normConstQ1B q α := by
  rw [normConstQ1B_apply]; refine mul_pos (inv_pos.mpr (by positivity)) ?_
  by_cases hα : α = 1
  · subst hα
    have hne : (1 : ℂ) + ((q⁻¹ ^ 2 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp only [add_re, one_re, ofReal_re, zero_re] at hre
      linarith [show 0 < q⁻¹ ^ 2 by positivity]
    have hn : 0 < ‖(1 : ℂ) + ((q⁻¹ ^ 2 : ℝ) : ℂ)‖ := norm_pos_iff.mpr hne
    positivity
  · linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hα)),
      show 0 ≤ q ^ 2 * ‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ)‖ ^ 2 by positivity]

private lemma kmsInvInner_genMatQ1B_self {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    kmsInvInner (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (genMatQ1B q α) (genMatQ1B q α) =
      ((normConstQ1B q α : ℝ) : ℂ) := by
  rw [kmsInvInner_psiQ_apply hq0]
  simp only [genMatQ1B_apply_zero_zero, genMatQ1B_apply_zero_one, genMatQ1B_apply_one_zero,
    genMatQ1B_apply_one_one, star_zero, add_zero, mul_zero, star_mul_self_eq_norm_sq,
    normConstQ1B_apply]
  push_cast; ring

/-- Explicit diagonal $4 \times 4$ Kronecker quantum adjacency matrix of
$\mathcal{G}^{(q,1B)}_\alpha$. -/
def adjMatQ1BExplicit (q : ℝ) (α : ℂ) : Mat 4 :=
  (((normConstQ1B q α)⁻¹ : ℝ) : ℂ) • Matrix.diagonal
    ![((‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ), (α + ((q⁻¹ ^ 2 : ℝ) : ℂ)) * star (α - 1),
      star (α + ((q⁻¹ ^ 2 : ℝ) : ℂ)) * (α - 1), ((‖α - 1‖ ^ 2 : ℝ) : ℂ)]
/-- Definitional formula for `adjMatQ1BExplicit`. -/
theorem adjMatQ1BExplicit_def (q : ℝ) (α : ℂ) :
    adjMatQ1BExplicit q α = (((normConstQ1B q α)⁻¹ : ℝ) : ℂ) • Matrix.diagonal
      ![((‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ), (α + ((q⁻¹ ^ 2 : ℝ) : ℂ)) * star (α - 1),
        star (α + ((q⁻¹ ^ 2 : ℝ) : ℂ)) * (α - 1), ((‖α - 1‖ ^ 2 : ℝ) : ℂ)] := by rfl
/-- Entrywise formula for `adjMatQ1BExplicit`. -/
@[simp, grind =] theorem adjMatQ1BExplicit_apply (q : ℝ) (α : ℂ) (i j : Fin 4) :
    adjMatQ1BExplicit q α i j = (((normConstQ1B q α)⁻¹ : ℝ) : ℂ) * Matrix.diagonal
      ![((‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ), (α + ((q⁻¹ ^ 2 : ℝ) : ℂ)) * star (α - 1),
        star (α + ((q⁻¹ ^ 2 : ℝ) : ℂ)) * (α - 1), ((‖α - 1‖ ^ 2 : ℝ) : ℂ)] i j := by
  rw [adjMatQ1BExplicit_def, Matrix.smul_apply, smul_eq_mul]

/-- The $4 \times 4$ Kronecker quantum adjacency matrix of `edgeSpaceQ1B hq0 α` equals
`adjMatQ1BExplicit q α`. -/
theorem adjKroneckerMatrix_edgeSpaceQ1B {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    adjKroneckerMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ1B hq0 α) =
      adjMatQ1BExplicit q α := by
  rw [edgeSpaceQ1B_eq_span hq0 α,
    adjKroneckerMatrix_psiQ_span_singleton hq0 (normConstQ1B_pos hq0 α)
      (kmsInvInner_genMatQ1B_self hq0 α), adjMatQ1BExplicit_def]
  congr 1
  have hqhalf : ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  have hW : Matrix.diagonal ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), 1] * genMatQ1B q α *
      Matrix.diagonal ![((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), 1] = genMatQ1B q α := by
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue, Fin.zero_eta,
        Matrix.cons_val_zero, genMatQ1B_apply_zero_zero]
      linear_combination (α + ((q⁻¹ ^ 2 : ℝ) : ℂ)) * hqhalf
    all_goals simp
  have hmap : (genMatQ1B q α).map star =
      Matrix.diagonal ![star (α + ((q⁻¹ ^ 2 : ℝ) : ℂ)), star (α - 1)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [genMatQ1B_def]
  rw [hW, hmap, genMatQ1B_def, kronFin2_diagonal]; congr 1; ext k; fin_cases k
  · exact mul_star_self_eq_norm_sq _
  · rfl
  · exact mul_comm _ _
  · exact mul_star_self_eq_norm_sq _

/-- Repaired spectrum of the quantum adjacency matrix of `edgeSpaceQ1B hq0 α`, carrying prefactor
$c^{-1} = (\text{`normConstQ1B q α`})^{-1}$. -/
theorem spectrum_edgeSpaceQ1B {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    spectrum ℂ
      (edgeSpaceToAdjMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ1B hq0 α)) =
      {(((normConstQ1B q α)⁻¹ : ℝ) : ℂ) * ((‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ),
       (((normConstQ1B q α)⁻¹ : ℝ) : ℂ) * ((α + ((q⁻¹ ^ 2 : ℝ) : ℂ)) * star (α - 1)),
       (((normConstQ1B q α)⁻¹ : ℝ) : ℂ) * (star (α + ((q⁻¹ ^ 2 : ℝ) : ℂ)) * (α - 1)),
       (((normConstQ1B q α)⁻¹ : ℝ) : ℂ) * ((‖α - 1‖ ^ 2 : ℝ) : ℂ)} := by
  rw [spectrum_edgeSpaceToAdjMatrix_eq, adjKroneckerMatrix_edgeSpaceQ1B, adjMatQ1BExplicit_def,
    spectrum_smul_diagonal_fin_four]; rfl

/-- Concrete counterexample at $q = 1 / 2 \in (0, 1)$ and $\alpha = 0$ witnessing that the spectrum
of $A^{(q,1B)}_\alpha$ does not carry prefactor $c = \text{`normConstQ1B q α`}$: here $c = 4$, so
$64$ lies in the $c$-scaled set while the actual spectrum is $\{4, -1, 1/4\}$. -/
theorem spectrum_edgeSpaceQ1B_ne_paper_c_smul :
    let hq0 : (0 : ℝ) < 1 / 2 := by norm_num
    spectrum ℂ
      (edgeSpaceToAdjMatrix (psiQ (1 / 2)) (psiQ_isFaithfulPosFunctional hq0)
        (edgeSpaceQ1B hq0 0)) ≠
      {((normConstQ1B (1 / 2) 0 : ℝ) : ℂ) *
          ((‖(0 : ℂ) + (((1 / 2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ),
       ((normConstQ1B (1 / 2) 0 : ℝ) : ℂ) *
          (((0 : ℂ) + (((1 / 2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) * star ((0 : ℂ) - 1)),
       ((normConstQ1B (1 / 2) 0 : ℝ) : ℂ) *
          (star ((0 : ℂ) + (((1 / 2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) * ((0 : ℂ) - 1)),
       ((normConstQ1B (1 / 2) 0 : ℝ) : ℂ) * ((‖(0 : ℂ) - 1‖ ^ 2 : ℝ) : ℂ)} := by
  intro hq0 heq; rw [spectrum_edgeSpaceQ1B hq0 0] at heq
  have hnorm0 : ‖(0 : ℂ) + (((1 / 2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)‖ = 4 := by
    rw [zero_add, show (((1 / 2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) = ((4 : ℝ) : ℂ) by norm_num]
    exact Complex.norm_of_nonneg (by norm_num)
  have hnorm1 : ‖(0 : ℂ) - 1‖ = 1 := by simp
  have hc : normConstQ1B (1 / 2) 0 = 4 := by rw [normConstQ1B_apply, hnorm0, hnorm1]; norm_num
  rw [hc, hnorm0, hnorm1] at heq
  have hmem : (64 : ℂ) ∈ ({((4⁻¹ : ℝ) : ℂ) * ((4 ^ 2 : ℝ) : ℂ),
      ((4⁻¹ : ℝ) : ℂ) * (((0 : ℂ) + (((1 / 2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) * star ((0 : ℂ) - 1)),
      ((4⁻¹ : ℝ) : ℂ) * (star ((0 : ℂ) + (((1 / 2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) * ((0 : ℂ) - 1)),
      ((4⁻¹ : ℝ) : ℂ) * ((1 ^ 2 : ℝ) : ℂ)} : Set ℂ) := by
    rw [heq]; exact Set.mem_insert_iff.mpr (Or.inl (by norm_num))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h <;> norm_num at h

/-- `edgeSpaceQ1B hq0 α` is KMS-undirected if and only if $\alpha \in \mathbb{R}$
($\alpha.\mathrm{im} = 0$). -/
@[grind =] theorem isKMSUndirected_edgeSpaceQ1B_iff {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    IsKMSUndirectedEdgeSpace (edgeSpaceQ1B hq0 α) ↔ α.im = 0 := by
  rw [isKMSUndirectedEdgeSpace_iff_qPauliSpace_conj hq0, qPauliSpace_edgeSpaceQ1B]
  refine ⟨fun h ↦ ?_, fun him v hv ↦ ?_⟩
  · have hmem := h (qPauliVec1B α) (by rw [qPauliSpace1B_def]; exact Submodule.subset_span rfl)
    rw [mem_qPauliSpace1B_iff] at hmem
    exact (star_eq_self_iff_im_eq_zero α).mp (by simpa using hmem.1)
  · rw [mem_qPauliSpace1B_iff] at hv ⊢
    refine ⟨?_, by simp [hv.2.1], by simp [hv.2.2]⟩
    change star (v 0) = α * star (v 3)
    rw [hv.1, star_mul', (star_eq_self_iff_im_eq_zero α).mpr him, mul_comm]

/-- `edgeSpaceQ1B hq0 α` is GNS-undirected on $(M_2(\mathbb{C}), \psi_q)$ if and only if
$\alpha \in \mathbb{R}$ ($\alpha.\mathrm{im} = 0$). -/
@[grind =] theorem isGNSUndirected_edgeSpaceQ1B_iff {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ1B hq0 α) ↔
      α.im = 0 := by
  rw [isGNSUndirectedEdgeSpace_iff, isKMSUndirected_edgeSpaceQ1B_iff]
  refine and_iff_left fun X hX ↦ ?_
  rw [edgeSpaceQ1B_eq_span hq0 α, Submodule.mem_span_singleton] at hX ⊢
  obtain ⟨c, rfl⟩ := hX; refine ⟨c, ?_⟩
  rw [densityMatrix_psiQ hq0, densityQ_inv hq0, densityQ_def]
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 :=
    by exact_mod_cast (by positivity : (0 : ℝ) < 1 + q ^ 2).ne'
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue,
      Fin.zero_eta, Matrix.cons_val_zero, genMatQ1B_apply_zero_zero, smul_eq_mul]
    push_cast; field_simp [hq', h1q]
  · simp
  · simp
  · simp only [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue,
      Fin.mk_one, Matrix.cons_val_one, genMatQ1B_apply_one_one, smul_eq_mul]
    push_cast; field_simp [h1q]
/-- For `edgeSpaceQ1B hq0 α`, GNS-undirectedness and KMS-undirectedness are equivalent. -/
theorem isGNSUndirected_iff_isKMSUndirected_edgeSpaceQ1B {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ1B hq0 α) ↔
      IsKMSUndirectedEdgeSpace (edgeSpaceQ1B hq0 α) := by
  rw [isGNSUndirected_edgeSpaceQ1B_iff, isKMSUndirected_edgeSpaceQ1B_iff]
/-- `edgeSpaceQ1B hq0 α` is never reflexive ($q > 0$). -/
theorem not_isReflexive_edgeSpaceQ1B {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    ¬ IsReflexiveEdgeSpace (edgeSpaceQ1B hq0 α) := by
  rw [isReflexiveEdgeSpace_iff_qPauliVec1A_mem hq0, qPauliSpace_edgeSpaceQ1B, mem_qPauliSpace1B_iff]
  simp
/-- `edgeSpaceQ1B hq0 α` is loopfree on $(M_2(\mathbb{C}), \psi_q)$ ($q > 0$) if and only if
$\alpha = 0$. -/
@[grind =] theorem isLoopfree_edgeSpaceQ1B_iff {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ1B hq0 α) ↔
      α = 0 := by
  rw [isLoopfreeEdgeSpace_psiQ_iff_qPauliSpace hq0, qPauliSpace_edgeSpaceQ1B]
  refine ⟨fun h ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa using h (qPauliVec1B α) (by rw [qPauliSpace1B_def]; exact Submodule.subset_span rfl)
  · subst h; rw [mem_qPauliSpace1B_iff] at hv; rw [inner_qPauliVec1A_right, hv.1, zero_mul]

/-- Explicit $4 \times 4$ Kronecker quantum adjacency matrix $\mathrm{diag}(q^{-2}, -1, -1, q^2)$
of the loopfree GNS-undirected one-edge quantum graph `edgeSpaceQ1B hq0 0`. -/
theorem adjKroneckerMatrix_edgeSpaceQ1B_zero {q : ℝ} (hq0 : 0 < q) :
    adjKroneckerMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ1B hq0 0) =
      Matrix.diagonal ![((q⁻¹ ^ 2 : ℝ) : ℂ), -1, -1, ((q ^ 2 : ℝ) : ℂ)] := by
  rw [adjKroneckerMatrix_edgeSpaceQ1B hq0 0, adjMatQ1BExplicit_def]
  have hnorm0 : ‖(0 : ℂ) + ((q⁻¹ ^ 2 : ℝ) : ℂ)‖ = q⁻¹ ^ 2 := by
    rw [zero_add]; exact Complex.norm_of_nonneg (by positivity)
  have hnorm1 : ‖(0 : ℂ) - 1‖ = 1 := by simp
  have hc : normConstQ1B q 0 = q⁻¹ ^ 2 := by
    rw [normConstQ1B_apply, hnorm0, hnorm1]; field_simp [hq0.ne', show 1 + q ^ 2 ≠ 0 by positivity]
  have hcinv : (normConstQ1B q 0)⁻¹ = q ^ 2 := by rw [hc]; field_simp [hq0.ne']
  rw [hcinv, hnorm0, hnorm1]
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Fin.zero_eta, Matrix.cons_val_zero,
        smul_eq_mul]; push_cast; field_simp [hqC]
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul, zero_add, zero_sub, star_neg, star_one]
      push_cast; field_simp [hqC]
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Fin.reduceFinMk,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, zero_add, zero_sub,
        Complex.star_def, Complex.conj_ofReal]; push_cast; field_simp [hqC]
    · simp
  · simp [hij]

end Family1B

/-! ### 4. Explicit Structure and Spectrum of $\mathcal{G}^{(q,1C)}_{\alpha,\beta,\gamma}$ -/

section Family1C

/-- Canonical spanning matrix
$\begin{pmatrix} \alpha + q^{-2}\gamma & 1 + \beta \\ 1 - \beta & \alpha - \gamma \end{pmatrix}$ of
$S^{(q,1C)}_{\alpha,\beta,\gamma}$. -/
def genMatQ1C (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) : Mat 2 :=
  Matrix.of ![![α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ, ((1 + β : ℝ) : ℂ)], ![((1 - β : ℝ) : ℂ), α - γ]]
/-- Definitional formula for `genMatQ1C`. -/
theorem genMatQ1C_def (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) : genMatQ1C q α β γ =
    Matrix.of ![![α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ, ((1 + β : ℝ) : ℂ)],
      ![((1 - β : ℝ) : ℂ), α - γ]] := by rfl
/-- Entry `(0, 0)` of `genMatQ1C q α β γ`. -/
@[simp, grind =] theorem genMatQ1C_apply_zero_zero (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) :
    genMatQ1C q α β γ 0 0 = α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ := by rfl
/-- Entry `(0, 1)` of `genMatQ1C q α β γ`. -/
@[simp, grind =] theorem genMatQ1C_apply_zero_one (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) :
    genMatQ1C q α β γ 0 1 = ((1 + β : ℝ) : ℂ) := by rfl
/-- Entry `(1, 0)` of `genMatQ1C q α β γ`. -/
@[simp, grind =] theorem genMatQ1C_apply_one_zero (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) :
    genMatQ1C q α β γ 1 0 = ((1 - β : ℝ) : ℂ) := by rfl
/-- Entry `(1, 1)` of `genMatQ1C q α β γ`. -/
@[simp, grind =] theorem genMatQ1C_apply_one_one (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) :
    genMatQ1C q α β γ 1 1 = α - γ := by rfl

/-- `qPauliLinearEquiv hq0` maps `qPauliVec1C α β γ` to `genMatQ1C q α β γ`. -/
@[simp, grind =] theorem qPauliLinearEquiv_qPauliVec1C {q : ℝ} (hq0 : 0 < q)
    (α : ℂ) (β : ℝ) (γ : ℂ) :
    qPauliLinearEquiv hq0 (qPauliVec1C α β γ) = genMatQ1C q α β γ := by
  rw [qPauliLinearEquiv_apply, genMatQ1C_def]
  simp only [qPauliVec1C_zero, qPauliVec1C_one, qPauliVec1C_two, qPauliVec1C_three,
    one_smul, pauliMat_zero_def, pauliMat_one_def, pauliMat_two_def, sigma3Q_def]
  ext i j; fin_cases i <;> fin_cases j
  · simp; ring
  · simp; linear_combination -(β : ℂ) * Complex.I_sq
  · simp; linear_combination (β : ℂ) * Complex.I_sq
  · simp; ring

/-- Explicit spanning generator form of `edgeSpaceQ1C hq0 α β γ`. -/
theorem edgeSpaceQ1C_eq_span {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    edgeSpaceQ1C hq0 α β γ = Submodule.span ℂ {genMatQ1C q α β γ} := by
  rw [edgeSpaceQ1C_def, edgeSpaceOfQPauliSpace_def, qPauliSpace1C_def, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_coe, qPauliLinearEquiv_qPauliVec1C]

/-- Squared $\psi_q^{-1}$-KMS norm constant
$c = (1 + q^2)^{-1} (q^2 |\alpha + q^{-2}\gamma|^2 + 2q(1 + \beta^2) + |\alpha - \gamma|^2)$ of
`genMatQ1C q α β γ`. -/
def normConstQ1C (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) : ℝ :=
  (1 + q ^ 2)⁻¹ * (q ^ 2 * ‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ‖ ^ 2 + 2 * q * (1 + β ^ 2) + ‖α - γ‖ ^ 2)
/-- Definitional formula for `normConstQ1C`. -/
theorem normConstQ1C_def : normConstQ1C = fun q α β γ ↦ (1 + q ^ 2)⁻¹ *
    (q ^ 2 * ‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ‖ ^ 2 + 2 * q * (1 + β ^ 2) + ‖α - γ‖ ^ 2) := by rfl
/-- Evaluation formula for `normConstQ1C`. -/
@[simp, grind =] theorem normConstQ1C_apply (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) :
    normConstQ1C q α β γ = (1 + q ^ 2)⁻¹ *
      (q ^ 2 * ‖α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ‖ ^ 2 + 2 * q * (1 + β ^ 2) + ‖α - γ‖ ^ 2) := by rfl
/-- Positivity of `normConstQ1C q α β γ` for $q > 0$. -/
theorem normConstQ1C_pos {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    0 < normConstQ1C q α β γ := by rw [normConstQ1C_apply]; positivity

private lemma kmsInvInner_genMatQ1C_self {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    kmsInvInner (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
      (genMatQ1C q α β γ) (genMatQ1C q α β γ) = ((normConstQ1C q α β γ : ℝ) : ℂ) := by
  rw [kmsInvInner_psiQ_apply hq0, genMatQ1C_apply_zero_zero, genMatQ1C_apply_zero_one,
    genMatQ1C_apply_one_zero, genMatQ1C_apply_one_one,
    star_mul_self_eq_norm_sq (α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ),
    star_mul_self_eq_norm_sq (α - γ), normConstQ1C_apply]
  simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring

/-- Explicit $4 \times 4$ Kronecker quantum adjacency matrix of
$\mathcal{G}^{(q,1C)}_{\alpha,\beta,\gamma}$. -/
def adjMatQ1CExplicit (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) : Mat 4 :=
  let αp : ℂ := α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ; let αm : ℂ := α - γ
  let βp : ℂ := ((1 + β : ℝ) : ℂ); let βm : ℂ := ((1 - β : ℝ) : ℂ)
  let qh : ℂ := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ); let qhi : ℂ := ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) • Matrix.of
    ![![((‖αp‖ ^ 2 : ℝ) : ℂ), qh * βp * αp, qh * βp * star αp, (q : ℂ) * βp ^ 2],
      ![qhi * βm * αp, αp * star αm, βp * βm, qh * βp * star αm],
      ![qhi * βm * star αp, βp * βm, αm * star αp, qh * βp * αm],
      ![((q⁻¹ : ℝ) : ℂ) * βm ^ 2, qhi * βm * star αm, qhi * βm * αm, ((‖αm‖ ^ 2 : ℝ) : ℂ)]]
/-- Definitional formula for `adjMatQ1CExplicit`. -/
theorem adjMatQ1CExplicit_def (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) :
    adjMatQ1CExplicit q α β γ =
      let αp : ℂ := α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ; let αm : ℂ := α - γ
      let βp : ℂ := ((1 + β : ℝ) : ℂ); let βm : ℂ := ((1 - β : ℝ) : ℂ)
      let qh : ℂ := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ); let qhi : ℂ := ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) • Matrix.of
        ![![((‖αp‖ ^ 2 : ℝ) : ℂ), qh * βp * αp, qh * βp * star αp, (q : ℂ) * βp ^ 2],
          ![qhi * βm * αp, αp * star αm, βp * βm, qh * βp * star αm],
          ![qhi * βm * star αp, βp * βm, αm * star αp, qh * βp * αm],
          ![((q⁻¹ : ℝ) : ℂ) * βm ^ 2, qhi * βm * star αm, qhi * βm * αm,
            ((‖αm‖ ^ 2 : ℝ) : ℂ)]] := by rfl
/-- Entrywise formula for `adjMatQ1CExplicit`. -/
@[simp, grind =] theorem adjMatQ1CExplicit_apply (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) (i j : Fin 4) :
    adjMatQ1CExplicit q α β γ i j =
      let αp : ℂ := α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ; let αm : ℂ := α - γ
      let βp : ℂ := ((1 + β : ℝ) : ℂ); let βm : ℂ := ((1 - β : ℝ) : ℂ)
      let qh : ℂ := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ); let qhi : ℂ := ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * Matrix.of
        ![![((‖αp‖ ^ 2 : ℝ) : ℂ), qh * βp * αp, qh * βp * star αp, (q : ℂ) * βp ^ 2],
          ![qhi * βm * αp, αp * star αm, βp * βm, qh * βp * star αm],
          ![qhi * βm * star αp, βp * βm, αm * star αp, qh * βp * αm],
          ![((q⁻¹ : ℝ) : ℂ) * βm ^ 2, qhi * βm * star αm, qhi * βm * αm,
            ((‖αm‖ ^ 2 : ℝ) : ℂ)]] i j := by
  rw [adjMatQ1CExplicit_def, Matrix.smul_apply, smul_eq_mul]

private def weightedMatQ1C (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) : Mat 2 :=
  Matrix.of
    ![![α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ, ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((1 + β : ℝ) : ℂ)],
      ![((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((1 - β : ℝ) : ℂ), α - γ]]

private lemma adjMatQ1CExplicit_eq_kronFin2 {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    adjMatQ1CExplicit q α β γ = (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) •
      kronFin2 (weightedMatQ1C q α β γ) ((weightedMatQ1C q α β γ).map star) := by
  rw [adjMatQ1CExplicit_def]; dsimp only; congr 1
  let αp : ℂ := α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ; let αm : ℂ := α - γ
  let βp : ℂ := ((1 + β : ℝ) : ℂ); let βm : ℂ := ((1 - β : ℝ) : ℂ)
  let qh : ℂ := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ); let qhi : ℂ := ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hqhalf : qh * qhi = 1 := by
    dsimp only [qh, qhi]; rw [← Complex.ofReal_mul, ← Real.rpow_add hq0, add_neg_cancel,
      Real.rpow_zero, Complex.ofReal_one]
  have hqsq : (q : ℂ) = qh * qh := by
    dsimp only [qh]; rw [← Complex.ofReal_mul, ← Real.rpow_add hq0,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hqisq : ((q⁻¹ : ℝ) : ℂ) = qhi * qhi := by
    dsimp only [qhi]; rw [← Complex.ofReal_mul, ← Real.rpow_add hq0,
      show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hW : weightedMatQ1C q α β γ = Matrix.of ![![αp, qh * βp], ![qhi * βm, αm]] := rfl
  have hWs : (weightedMatQ1C q α β γ).map star =
      Matrix.of ![![star αp, qh * βp], ![qhi * βm, star αm]] := by
    rw [hW]; ext i j; fin_cases i <;> fin_cases j <;> first | rfl | simp [qh, qhi, βp, βm]
  have hβpm : βp * βm = qh * qhi * (βp * βm) := by rw [hqhalf, one_mul]
  change Matrix.of
      ![![((‖αp‖ ^ 2 : ℝ) : ℂ), qh * βp * αp, qh * βp * star αp, (q : ℂ) * βp ^ 2],
        ![qhi * βm * αp, αp * star αm, βp * βm, qh * βp * star αm],
        ![qhi * βm * star αp, βp * βm, αm * star αp, qh * βp * αm],
        ![((q⁻¹ : ℝ) : ℂ) * βm ^ 2, qhi * βm * star αm, qhi * βm * αm, ((‖αm‖ ^ 2 : ℝ) : ℂ)]] = _
  rw [(mul_star_self_eq_norm_sq αp).symm, (mul_star_self_eq_norm_sq αm).symm, hqsq, hqisq, hβpm,
    hWs, hW, kronFin2_of_two]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- The $4 \times 4$ Kronecker quantum adjacency matrix of `Submodule.span ℂ {genMatQ1C q α β γ}`
equals `adjMatQ1CExplicit q α β γ`. -/
theorem adjKroneckerMatrix_span_genMatQ1C {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    adjKroneckerMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
      (Submodule.span ℂ {genMatQ1C q α β γ}) = adjMatQ1CExplicit q α β γ := by
  rw [adjKroneckerMatrix_psiQ_span_singleton hq0 (normConstQ1C_pos hq0 α β γ)
      (kmsInvInner_genMatQ1C_self hq0 α β γ), adjMatQ1CExplicit_eq_kronFin2 hq0 α β γ]
  have hqhalf : ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  have hW : Matrix.diagonal ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), 1] * genMatQ1C q α β γ *
      Matrix.diagonal ![((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), 1] = weightedMatQ1C q α β γ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, genMatQ1C_apply_zero_zero,
        genMatQ1C_apply_zero_one, genMatQ1C_apply_one_zero, genMatQ1C_apply_one_one,
        weightedMatQ1C, Matrix.of_apply, mul_one, one_mul]
    · linear_combination (α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ) * hqhalf
    · ring
  rw [hW]

/-- The $4 \times 4$ Kronecker quantum adjacency matrix of `edgeSpaceQ1C hq0 α β γ` equals
`adjMatQ1CExplicit q α β γ`. -/
theorem adjKroneckerMatrix_edgeSpaceQ1C {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    adjKroneckerMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ1C hq0 α β γ) =
      adjMatQ1CExplicit q α β γ := by
  rw [edgeSpaceQ1C_eq_span, adjKroneckerMatrix_span_genMatQ1C hq0]

/-- Spectral discriminant $\left(\frac{q^{-2} + 1}{2}\right)^2 \gamma^2 + (1 - \beta^2)$ of the
weighted $2 \times 2$ factor of $A^{(q,1C)}_{\alpha,\beta,\gamma}$. -/
def discQ1C (q : ℝ) (β : ℝ) (γ : ℂ) : ℂ :=
  ((((q⁻¹ ^ 2 + 1) / 2 : ℝ) : ℂ)) ^ 2 * γ ^ 2 + ((1 - β ^ 2 : ℝ) : ℂ)
/-- Definitional formula for `discQ1C`. -/
theorem discQ1C_def : discQ1C = fun q β γ ↦
    ((((q⁻¹ ^ 2 + 1) / 2 : ℝ) : ℂ)) ^ 2 * γ ^ 2 + ((1 - β ^ 2 : ℝ) : ℂ) := by rfl
/-- Evaluation formula for `discQ1C`. -/
@[simp, grind =] theorem discQ1C_apply (q : ℝ) (β : ℝ) (γ : ℂ) : discQ1C q β γ =
    ((((q⁻¹ ^ 2 + 1) / 2 : ℝ) : ℂ)) ^ 2 * γ ^ 2 + ((1 - β ^ 2 : ℝ) : ℂ) := by rfl
/-- Eigenvalue parameter $s_+ = \alpha + \frac{q^{-2} - 1}{2}\gamma + \sqrt{\Delta}$ of the
weighted $2 \times 2$ factor of $A^{(q,1C)}_{\alpha,\beta,\gamma}$. -/
def sPlusQ1C (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) : ℂ :=
  α + ((((q⁻¹ ^ 2 - 1) / 2 : ℝ) : ℂ)) * γ + discQ1C q β γ ^ (1 / 2 : ℂ)
/-- Definitional formula for `sPlusQ1C`. -/
theorem sPlusQ1C_def : sPlusQ1C = fun q α β γ ↦
    α + ((((q⁻¹ ^ 2 - 1) / 2 : ℝ) : ℂ)) * γ + discQ1C q β γ ^ (1 / 2 : ℂ) := by rfl
/-- Evaluation formula for `sPlusQ1C`. -/
@[simp, grind =] theorem sPlusQ1C_apply (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) : sPlusQ1C q α β γ =
    α + ((((q⁻¹ ^ 2 - 1) / 2 : ℝ) : ℂ)) * γ + discQ1C q β γ ^ (1 / 2 : ℂ) := by rfl
/-- Eigenvalue parameter $s_- = \alpha + \frac{q^{-2} - 1}{2}\gamma - \sqrt{\Delta}$ of the
weighted $2 \times 2$ factor of $A^{(q,1C)}_{\alpha,\beta,\gamma}$. -/
def sMinusQ1C (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) : ℂ :=
  α + ((((q⁻¹ ^ 2 - 1) / 2 : ℝ) : ℂ)) * γ - discQ1C q β γ ^ (1 / 2 : ℂ)
/-- Definitional formula for `sMinusQ1C`. -/
theorem sMinusQ1C_def : sMinusQ1C = fun q α β γ ↦
    α + ((((q⁻¹ ^ 2 - 1) / 2 : ℝ) : ℂ)) * γ - discQ1C q β γ ^ (1 / 2 : ℂ) := by rfl
/-- Evaluation formula for `sMinusQ1C`. -/
@[simp, grind =] theorem sMinusQ1C_apply (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) : sMinusQ1C q α β γ =
    α + ((((q⁻¹ ^ 2 - 1) / 2 : ℝ) : ℂ)) * γ - discQ1C q β γ ^ (1 / 2 : ℂ) := by rfl

private lemma spectrum_smul_kronFin2_q1C (q : ℝ) (α : ℂ) (β : ℝ) (γ : ℂ) {W : Mat 2}
    (h00 : W 0 0 = α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ) (h11 : W 1 1 = α - γ)
    (h0110 : W 0 1 * W 1 0 = ((1 - β ^ 2 : ℝ) : ℂ)) :
    spectrum ℂ ((((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) • kronFin2 W (W.map star)) =
      {(((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * ((‖sPlusQ1C q α β γ‖ ^ 2 : ℝ) : ℂ),
       (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * (sPlusQ1C q α β γ * star (sMinusQ1C q α β γ)),
       (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * (star (sPlusQ1C q α β γ) * sMinusQ1C q α β γ),
       (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * ((‖sMinusQ1C q α β γ‖ ^ 2 : ℝ) : ℂ)} := by
  let sp := sPlusQ1C q α β γ; let sm := sMinusQ1C q α β γ; let w := discQ1C q β γ ^ (1 / 2 : ℂ)
  have hw2 : w ^ 2 = ((((q⁻¹ ^ 2 + 1) / 2 : ℝ) : ℂ)) ^ 2 * γ ^ 2 + ((1 - β ^ 2 : ℝ) : ℂ) :=
    (cpow_half_sq (discQ1C q β γ)).trans (discQ1C_apply q β γ)
  have hs_add : sp + sm = W 0 0 + W 1 1 := by
    dsimp only [sp, sm]; rw [sPlusQ1C_apply, sMinusQ1C_apply, h00, h11]; push_cast; ring
  have hs_mul : sp * sm = W 0 0 * W 1 1 - W 0 1 * W 1 0 := by
    change (α + ((((q⁻¹ ^ 2 - 1) / 2 : ℝ) : ℂ)) * γ + w) *
      (α + ((((q⁻¹ ^ 2 - 1) / 2 : ℝ) : ℂ)) * γ - w) = W 0 0 * W 1 1 - W 0 1 * W 1 0
    rw [h00, h11, h0110]; push_cast at hw2 ⊢; linear_combination -hw2
  have hts_add : star sp + star sm = (W.map star) 0 0 + (W.map star) 1 1 := by
    simpa [Matrix.map_apply, star_add] using congrArg star hs_add
  have hts_mul : star sp * star sm =
      (W.map star) 0 0 * (W.map star) 1 1 - (W.map star) 0 1 * (W.map star) 1 0 := by
    simpa [Matrix.map_apply, star_sub, star_mul', mul_comm] using congrArg star hs_mul
  rw [spectrum_smul_kronFin2 W (W.map star) hs_add hs_mul hts_add hts_mul]
  change {_ * (sp * star sp), _ * (sp * star sm), _ * (sm * star sp), _ * (sm * star sm)} = _
  rw [mul_star_self_eq_norm_sq sp, mul_star_self_eq_norm_sq sm, mul_comm sm (star sp)]

/-- Spectrum of the explicit $4 \times 4$ matrix `adjMatQ1CExplicit q α β γ` ($q > 0$). -/
theorem spectrum_adjMatQ1CExplicit {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    spectrum ℂ (adjMatQ1CExplicit q α β γ) =
      {(((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * ((‖sPlusQ1C q α β γ‖ ^ 2 : ℝ) : ℂ),
       (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * (sPlusQ1C q α β γ * star (sMinusQ1C q α β γ)),
       (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * (star (sPlusQ1C q α β γ) * sMinusQ1C q α β γ),
       (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * ((‖sMinusQ1C q α β γ‖ ^ 2 : ℝ) : ℂ)} := by
  have hqhalf : ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  rw [adjMatQ1CExplicit_eq_kronFin2 hq0 α β γ]; refine spectrum_smul_kronFin2_q1C q α β γ rfl rfl ?_
  dsimp only [weightedMatQ1C]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; linear_combination (1 - (β : ℂ) ^ 2) * hqhalf

private lemma qPauliLinearEquiv_qPauliVec1C_entries {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ)
    (γ : ℂ) {T : Mat 2} (hT_eq : T = qPauliLinearEquiv hq0 (qPauliVec1C α β γ)) :
    T 0 0 = α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ ∧ T 1 1 = α - γ ∧
      T 0 1 * T 1 0 = ((1 - β ^ 2 : ℝ) : ℂ) ∧
      star (T 0 1) * T 0 1 + star (T 1 0) * T 1 0 = ((2 * (1 + β ^ 2) : ℝ) : ℂ) ∧
      (β = 0 → T 0 1 ≠ 0 ∧ T 1 0 ≠ 0) := by
  obtain ⟨u, ε, hu, hε_sq, hM1, hM2⟩ := pauliMat_one_two_offdiag
  have hu' : star u * u = 1 := by rw [mul_comm, hu]
  have hT : T = α • (1 : Mat 2) + (1 : ℂ) • pauliMat 1 +
      (Complex.I * (β : ℂ)) • pauliMat 2 + γ • sigma3Q q := by
    rw [hT_eq, qPauliLinearEquiv_apply, pauliMat_zero_def, qPauliVec1C_zero, qPauliVec1C_one,
      qPauliVec1C_two, qPauliVec1C_three]
  let s : ℝ := ε * β
  have hsC : (s : ℂ) ^ 2 = (β : ℂ) ^ 2 := by
    exact_mod_cast (show s ^ 2 = β ^ 2 by dsimp only [s]; linear_combination (β ^ 2) * hε_sq)
  have h00 : T 0 0 = α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ := by
    rw [hT, hM1, hM2]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, sigma3Q_apply_zero_zero, smul_eq_mul]
    ring
  have h11 : T 1 1 = α - γ := by
    rw [hT, hM1, hM2]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      sigma3Q_apply_one_one, smul_eq_mul]; ring
  have h01 : T 0 1 = ((1 + s : ℝ) : ℂ) * u := by
    rw [hT, hM1, hM2]; simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne zero_ne_one, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sigma3Q_apply_zero_one, smul_eq_mul, mul_zero, zero_add, add_zero,
      one_mul, s]; push_cast; linear_combination -(ε : ℂ) * (β : ℂ) * u * Complex.I_sq
  have h10 : T 1 0 = ((1 - s : ℝ) : ℂ) * star u := by
    rw [hT, hM1, hM2]; simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne one_ne_zero, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sigma3Q_apply_one_zero, smul_eq_mul, mul_zero, zero_add, add_zero,
      one_mul, s]; push_cast; linear_combination (ε : ℂ) * (β : ℂ) * star u * Complex.I_sq
  refine ⟨h00, h11, ?_, ?_, ?_⟩
  · rw [h01, h10]; push_cast; linear_combination (1 - (s : ℂ) ^ 2) * hu - hsC
  · rw [h01, h10, star_mul', star_mul', star_star,
      (star_eq_self_iff_im_eq_zero _).mpr (Complex.ofReal_im (1 + s)),
      (star_eq_self_iff_im_eq_zero _).mpr (Complex.ofReal_im (1 - s))]
    push_cast; linear_combination (1 + (s : ℂ)) ^ 2 * hu' + (1 - (s : ℂ)) ^ 2 * hu + 2 * hsC
  · rintro rfl; rw [h01, h10]
    exact ⟨by simpa [s] using left_ne_zero_of_mul_eq_one hu,
      by simpa [s] using right_ne_zero_of_mul_eq_one hu⟩

private lemma edgeSpaceQ1C_eq_span_qPauliLinearEquiv {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ)
    (γ : ℂ) :
    edgeSpaceQ1C hq0 α β γ = Submodule.span ℂ {qPauliLinearEquiv hq0 (qPauliVec1C α β γ)} := by
  rw [edgeSpaceQ1C_def, edgeSpaceOfQPauliSpace_def, qPauliSpace1C_def, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_coe]

/-- Spectrum of the quantum adjacency matrix of `edgeSpaceQ1C hq0 α β γ` ($q > 0$). -/
theorem spectrum_edgeSpaceQ1C {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    spectrum ℂ (edgeSpaceToAdjMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
        (edgeSpaceQ1C hq0 α β γ)) =
      {(((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * ((‖sPlusQ1C q α β γ‖ ^ 2 : ℝ) : ℂ),
       (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * (sPlusQ1C q α β γ * star (sMinusQ1C q α β γ)),
       (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * (star (sPlusQ1C q α β γ) * sMinusQ1C q α β γ),
       (((normConstQ1C q α β γ)⁻¹ : ℝ) : ℂ) * ((‖sMinusQ1C q α β γ‖ ^ 2 : ℝ) : ℂ)} := by
  let T := qPauliLinearEquiv hq0 (qPauliVec1C α β γ)
  obtain ⟨h00, h11, hmul, hsum, -⟩ := qPauliLinearEquiv_qPauliVec1C_entries hq0 α β γ (T := T) rfl
  have hnorm : kmsInvInner (psiQ q) (psiQ_isFaithfulPosFunctional hq0) T T =
      ((normConstQ1C q α β γ : ℝ) : ℂ) := by
    rw [kmsInvInner_psiQ_apply hq0, h00, h11, hsum,
      star_mul_self_eq_norm_sq (α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ),
      star_mul_self_eq_norm_sq (α - γ), normConstQ1C_apply]; push_cast; ring
  have hqhalf : ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  rw [spectrum_edgeSpaceToAdjMatrix_eq, edgeSpaceQ1C_eq_span_qPauliLinearEquiv hq0 α β γ]
  change spectrum ℂ (adjKroneckerMatrix (psiQ q) _ (Submodule.span ℂ {T})) = _
  rw [adjKroneckerMatrix_psiQ_span_singleton hq0 (normConstQ1C_pos hq0 α β γ) hnorm]
  refine spectrum_smul_kronFin2_q1C q α β γ ?_ ?_ ?_
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue, Matrix.cons_val_zero, h00]
    linear_combination (α + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ) * hqhalf
  · simp [h11]
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, one_mul]
    linear_combination T 0 1 * T 1 0 * hqhalf + hmul

/-- `edgeSpaceQ1C hq0 α β γ` is KMS-undirected if and only if $\beta = 0$ and $\alpha, \gamma \in
\mathbb{R}$. -/
@[grind =] theorem isKMSUndirected_edgeSpaceQ1C_iff {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ)
    (γ : ℂ) :
    IsKMSUndirectedEdgeSpace (edgeSpaceQ1C hq0 α β γ) ↔ β = 0 ∧ α.im = 0 ∧ γ.im = 0 := by
  rw [isKMSUndirectedEdgeSpace_iff_qPauliSpace_conj hq0, qPauliSpace_edgeSpaceQ1C]
  refine ⟨fun h ↦ ?_, fun ⟨hβ, hα, hγ⟩ v hv ↦ ?_⟩
  · have hmem := h (qPauliVec1C α β γ) (by rw [qPauliSpace1C_def]; exact Submodule.subset_span rfl)
    rw [mem_qPauliSpace1C_iff] at hmem
    have h2 : -(Complex.I * (β : ℂ)) = Complex.I * (β : ℂ) := by
      simpa [star_mul', Complex.star_def, Complex.conj_ofReal] using hmem.2.1
    have him := congrArg Complex.im h2
    simp only [neg_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, zero_add] at him
    exact ⟨by linarith, (star_eq_self_iff_im_eq_zero α).mp (by simpa using hmem.1),
      (star_eq_self_iff_im_eq_zero γ).mp (by simpa using hmem.2.2)⟩
  · subst hβ; rw [mem_qPauliSpace1C_iff] at hv ⊢
    have h0 := (star_eq_self_iff_im_eq_zero α).mpr hα
    have h3 := (star_eq_self_iff_im_eq_zero γ).mpr hγ
    refine ⟨by change star (v 0) = α * star (v 1); rw [hv.1, star_mul', h0, mul_comm], ?_,
      by change star (v 3) = γ * star (v 1); rw [hv.2.2, star_mul', h3, mul_comm]⟩
    change star (v 2) = Complex.I * ((0 : ℝ) : ℂ) * star (v 1)
    simp [show v 2 = 0 by simpa using hv.2.1]
/-- `edgeSpaceQ1C hq0 α β γ` is never GNS-undirected on $(M_2(\mathbb{C}), \psi_q)$ for $q \in
(0, 1)$. -/
theorem not_isGNSUndirected_edgeSpaceQ1C {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α : ℂ) (β : ℝ) (γ : ℂ) :
    ¬ IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
        (edgeSpaceQ1C hq0 α β γ) := by
  intro hgns; obtain ⟨hKMS, hconj⟩ := (isGNSUndirectedEdgeSpace_iff (psiQ q) _).mp hgns
  obtain ⟨rfl, -, -⟩ := (isKMSUndirected_edgeSpaceQ1C_iff hq0 α β γ).mp hKMS
  let T := qPauliLinearEquiv hq0 (qPauliVec1C α 0 γ)
  obtain ⟨-, -, -, -, hne0⟩ := qPauliLinearEquiv_qPauliVec1C_entries hq0 α 0 γ (T := T) rfl
  obtain ⟨h01_ne, h10_ne⟩ := hne0 rfl
  have hspan := edgeSpaceQ1C_eq_span_qPauliLinearEquiv hq0 α 0 γ
  have hmem := hconj T (by rw [hspan]; exact Submodule.mem_span_singleton_self T)
  rw [hspan, Submodule.mem_span_singleton, densityMatrix_psiQ hq0, densityQ_inv hq0,
    densityQ_def] at hmem
  obtain ⟨μ, hμ⟩ := hmem
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 :=
    by exact_mod_cast (by positivity : (0 : ℝ) < 1 + q ^ 2).ne'
  have h01 := congrFun (congrFun hμ 0) 1; have h10 := congrFun (congrFun hμ 1) 0
  simp only [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h01 h10
  have hμ1 : μ = ((q⁻¹ ^ 2 : ℝ) : ℂ) :=
    mul_right_cancel₀ h01_ne (by rw [h01]; push_cast; field_simp [hq', h1q])
  have hμ2 : μ = ((q ^ 2 : ℝ) : ℂ) :=
    mul_right_cancel₀ h10_ne (by rw [h10]; push_cast; field_simp [hq', h1q])
  have hqeq : q⁻¹ ^ 2 = q ^ 2 := Complex.ofReal_injective (hμ1.symm.trans hμ2)
  have hq4 : q ^ 4 = 1 := by field_simp [hq0.ne'] at hqeq; linarith
  linarith [pow_lt_one₀ hq0.le hq1 (by decide : 4 ≠ 0)]
/-- `edgeSpaceQ1C hq0 α β γ` is never reflexive ($q > 0$). -/
theorem not_isReflexive_edgeSpaceQ1C {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ : ℂ) :
    ¬ IsReflexiveEdgeSpace (edgeSpaceQ1C hq0 α β γ) := by
  rw [isReflexiveEdgeSpace_iff_qPauliVec1A_mem hq0, qPauliSpace_edgeSpaceQ1C, mem_qPauliSpace1C_iff]
  simp
/-- `edgeSpaceQ1C hq0 α β γ` is loopfree on $(M_2(\mathbb{C}), \psi_q)$ ($q > 0$) if and only if
$\alpha = 0$. -/
@[grind =] theorem isLoopfree_edgeSpaceQ1C_iff {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ)
    (γ : ℂ) :
    IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ1C hq0 α β γ) ↔
      α = 0 := by
  rw [isLoopfreeEdgeSpace_psiQ_iff_qPauliSpace hq0, qPauliSpace_edgeSpaceQ1C]
  refine ⟨fun h ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa using h (qPauliVec1C α β γ) (by rw [qPauliSpace1C_def]; exact Submodule.subset_span rfl)
  · subst h; rw [mem_qPauliSpace1C_iff] at hv; rw [inner_qPauliVec1A_right, hv.1, zero_mul]
end Family1C

end Papers.arxiv_2507_15534

