module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07965.PencilSpectrum

import PaperLib.Analysis.Matrix.VonNeumannTrace
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Generalized Indefinite Pencil Trace Minimization

This module formalizes the Generalized Trace Minimization Theorem of Liang, Bai, and Li as stated
and applied in Section 2.6 of Updike, Bohlsen, Qin, and Fisch (`arXiv:2503.07965v1`,
*On Minimizing Phase Space Energies*) for definite and positive-semidefinite Hermitian matrix
pencils `A - λ B`, proven under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_07965.trace_indefinite_pencil_ge_of_congruence` and
  `Papers.arxiv_2503_07965.trace_indefinite_pencil_ge_of_posDef`: lower bounds on
  `Re tr(indefiniteBlockDiag DPos DNeg * Xᴴ * A * X)` for feasible `Xᴴ * B * X = indefiniteJ`.
* `Papers.arxiv_2503_07965.exists_eq_trace_indefinite_pencil_of_posDef` and
  `Papers.arxiv_2503_07965.iInf_trace_indefinite_pencil_of_posDef`: attainment and generalized
  trace minimization infimum for positive-definite pencils `(A - lam₀ • B).PosDef`.
* `Papers.arxiv_2503_07965.le_pencilEigenvaluesPos_of_posSemidef`,
  `Papers.arxiv_2503_07965.pencilEigenvaluesNeg_le_of_posSemidef`, and
  `Papers.arxiv_2503_07965.pencilEigenvaluesNeg_le_pencilEigenvaluesPos_of_posSemidef`:
  eigenvalue separation bounds for positive-semidefinite pencils `(A - lam₀ • B).PosSemidef`.
* `Papers.arxiv_2503_07965.iInf_trace_indefinite_pencil_of_posSemidef` and
  `Papers.arxiv_2503_07965.trace_indefinite_pencil_ge_of_posSemidef`: generalized trace
  minimization and lower bound extended to positive-semidefinite pencils via `ε → 0⁺`
  regularization.

## Source correspondence

* Section 2.6 (`2nd_draft.tex`, lines 259–268, Theorem `\ref{GTM}`, citing Liang, Bai, and Li):
  `iInf_trace_indefinite_pencil_of_posDef` and `iInf_trace_indefinite_pencil_of_posSemidef`.

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2503_07965

/-! ### 4. `indefiniteJ`-Unitary Lower Bound and Positive-Definite Pencil Minimization -/

private lemma norm_sq_eq_re_inner_complex {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K]; simp [sq]

private lemma exists_unitary_diagonal_eigenvalues₀ {k : ℕ} {D : Matrix (Fin k) (Fin k) ℂ}
    (hD : D.IsHermitian) :
    ∃ V : Matrix (Fin k) (Fin k) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Vᴴ * D * V =
        diagonal (fun i ↦ (hD.eigenvalues₀ (i.cast (Fintype.card_fin k).symm) : ℂ)) := by
  let e : Fin k ≃ Fin k :=
    (Fin.castOrderIso (Fintype.card_fin k).symm).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))))
  let V : Matrix (Fin k) (Fin k) ℂ := (hD.eigenvectorUnitary : Matrix _ _ ℂ).submatrix id e
  have hV_unit : Vᴴ * V = 1 := conjTranspose_submatrix_mul_self _ e
    (Unitary.coe_star_mul_self hD.eigenvectorUnitary)
  have hspec : (hD.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ * D *
      (hD.eigenvectorUnitary : Matrix _ _ ℂ) = diagonal (RCLike.ofReal ∘ hD.eigenvalues) := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      star_eq_conjTranspose, conjTranspose_conjTranspose]
      using hD.conjStarAlgAut_star_eigenvectorUnitary
  have hVD : Vᴴ * D * V =
      diagonal (fun i ↦ (hD.eigenvalues₀ (i.cast (Fintype.card_fin k).symm) : ℂ)) := by
    rw [conjTranspose_submatrix_mul_mul, hspec]; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [submatrix_apply, diagonal_apply_eq, Function.comp_apply, e, Equiv.trans_apply,
        OrderIso.coe_toEquiv, Fin.castOrderIso_apply, hD.eigenvalues_apply_equivOfCardEq]; rfl
    · simp [hij, e.injective.eq_iff]
  exact ⟨V, hV_unit, mul_eq_one_comm.mp hV_unit, hVD⟩

private lemma re_trace_mul_posSemidef_nonneg {m : Type*} [Fintype m]
    {D M : Matrix m m ℂ} (hD : D.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ RCLike.re (D * M).trace := by
  classical
  let R : Matrix m m ℂ := CFC.sqrt D
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
  have htr : (D * M).trace = (Rᴴ * M * R).trace := by
    rw [trace_mul_comm, ← hD.trace_sqrt_mul_mul_sqrt M]; simp only [R, hR_herm.eq]
  rw [htr, Matrix.trace, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hnn := (posSemidef_iff_dotProduct_mulVec.mp (hM.conjTranspose_mul_mul_same R)).2
    (Pi.single i 1)
  simpa using (RCLike.nonneg_iff.mp hnn).1

private lemma sum_mul_eigenvalues_le_re_trace_of_posSemidef {k : ℕ}
    {D₀ M : Matrix (Fin k) (Fin k) ℂ} (hD₀ : D₀.PosSemidef) (hM : M.PosSemidef) :
    ∑ i : Fin k, hD₀.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin k).symm) *
        hM.isHermitian.eigenvalues₀ (i.rev.cast (Fintype.card_fin k).symm) ≤
      RCLike.re (D₀ * M).trace := by
  obtain ⟨UD, -, hUD_right, hUD_D₀⟩ := exists_unitary_diagonal_eigenvalues₀ hD₀.isHermitian
  obtain ⟨UM, hUM_unit, -, hUM_M⟩ := exists_unitary_diagonal_eigenvalues₀ hM.isHermitian
  let VM : Matrix (Fin k) (Fin k) ℂ := UM.submatrix id Fin.revPerm
  let ω : Fin k → ℝ := fun i ↦ hD₀.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin k).symm)
  let μ_inc : Fin k → ℝ := fun j ↦
    hM.isHermitian.eigenvalues₀ (j.rev.cast (Fintype.card_fin k).symm)
  have hVM_unit : VMᴴ * VM = 1 := conjTranspose_submatrix_mul_self UM Fin.revPerm hUM_unit
  have hVM_right : VM * VMᴴ = 1 := mul_eq_one_comm.mp hVM_unit
  have hD₀_diag : D₀ = UD * diagonal (fun i ↦ (ω i : ℂ)) * UDᴴ := by
    calc D₀ = (UD * UDᴴ) * D₀ * (UD * UDᴴ) := by rw [hUD_right]; simp
      _ = UD * diagonal (fun i ↦ (ω i : ℂ)) * UDᴴ := by rw [← hUD_D₀]; simp only [Matrix.mul_assoc]
  have hM_diag : M = VM * diagonal (fun j ↦ (μ_inc j : ℂ)) * VMᴴ := by
    have hVM_M : VMᴴ * M * VM = diagonal (fun j ↦ (μ_inc j : ℂ)) := by
      rw [conjTranspose_submatrix_mul_mul, hUM_M]; ext i j
      by_cases hij : i = j <;> simp [μ_inc, hij]
    calc M = (VM * VMᴴ) * M * (VM * VMᴴ) := by rw [hVM_right]; simp
      _ = VM * diagonal (fun j ↦ (μ_inc j : ℂ)) * VMᴴ := by
            rw [← hVM_M]; simp only [Matrix.mul_assoc]
  let Q : Matrix (Fin k) (Fin k) ℂ := UDᴴ * VM
  have hQ_left : Qᴴ * Q = 1 := by
    simp only [Q, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc UD, hUD_right, Matrix.one_mul, hVM_unit]
  have hQ_right : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ_left
  let W : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ Complex.normSq (Q i j)
  have hW_row : ∀ i, ∑ j : Fin k, W i j = 1 := fun i ↦ by
    have hii := congr_arg (fun X : Matrix (Fin k) (Fin k) ℂ ↦ RCLike.re (X i i)) hQ_right
    simpa [W, Matrix.mul_apply, map_sum, Complex.mul_conj] using hii
  have hW_col : ∀ j, ∑ i : Fin k, W i j = 1 := fun j ↦ by
    have hjj := congr_arg (fun X : Matrix (Fin k) (Fin k) ℂ ↦ RCLike.re (X j j)) hQ_left
    simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Matrix.one_apply_eq,
      map_sum, RCLike.re_to_complex, Complex.one_re] at hjj
    rw [← hjj]; exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [W]; rw [of_apply, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hW_ds : W.IsDoublySubstochastic :=
    ⟨fun _ _ ↦ Complex.normSq_nonneg _, fun i ↦ (hW_row i).le, fun j ↦ (hW_col j).le⟩
  have htr_eq : RCLike.re (D₀ * M).trace = ∑ i : Fin k, ∑ j : Fin k, ω i * μ_inc j * W i j := by
    have htr1 : (D₀ * M).trace =
        ((diagonal (fun i ↦ (ω i : ℂ)) * Q * diagonal (fun j ↦ (μ_inc j : ℂ))) * Qᴴ).trace := by
      conv_lhs => rw [hD₀_diag, hM_diag]
      rw [show (UD * diagonal (fun i ↦ (ω i : ℂ)) * UDᴴ) *
            (VM * diagonal (fun j ↦ (μ_inc j : ℂ)) * VMᴴ) =
            UD * ((diagonal (fun i ↦ (ω i : ℂ)) * Q * diagonal (fun j ↦ (μ_inc j : ℂ))) *
              VMᴴ) by simp only [Q, Matrix.mul_assoc], trace_mul_comm]
      simp only [Q, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have htr2 : ((diagonal (fun i ↦ (ω i : ℂ)) * Q * diagonal (fun j ↦ (μ_inc j : ℂ))) *
        Qᴴ).trace = ∑ i : Fin k, ∑ j : Fin k, ((ω i * μ_inc j * W i j : ℝ) : ℂ) := by
      change ∑ i : Fin k,
        ((diagonal (fun i ↦ (ω i : ℂ)) * Q * diagonal (fun j ↦ (μ_inc j : ℂ))) * Qᴴ) i i = _
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [W]
      rw [mul_diagonal, diagonal_mul, conjTranspose_apply, RCLike.star_def, of_apply,
        Complex.ofReal_mul, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]; ring
    rw [htr1, htr2, RCLike.re_to_complex, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.re_sum]
  have hω_nn : ∀ i, 0 ≤ ω i := fun _ ↦ hD₀.eigenvalues₀_nonneg _
  have hω_anti : Antitone ω := fun _ _ hi ↦
    hD₀.isHermitian.eigenvalues₀_antitone (by simpa using hi)
  have hμ_nn : ∀ j, 0 ≤ μ_inc j := fun _ ↦ hM.eigenvalues₀_nonneg _
  have hμ_mono : Monotone μ_inc := fun _ _ hj ↦
    hM.isHermitian.eigenvalues₀_antitone (by simpa using Fin.rev_anti hj)
  let C : ℝ := ∑ j : Fin k, μ_inc j
  let γ : Fin k → ℝ := fun j ↦ C - μ_inc j
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦
    sub_nonneg.mpr (Finset.single_le_sum (fun l _ ↦ hμ_nn l) (Finset.mem_univ j))
  have hγ_anti : Antitone γ := fun _ _ hj ↦ sub_le_sub_left (hμ_mono hj) C
  have habel := Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq hω_nn hω_anti hγ_nn hγ_anti hW_ds
  have hlhs : (∑ i : Fin k, ∑ j : Fin k, ω i * γ j * W i j) =
      C * (∑ i : Fin k, ω i) - RCLike.re (D₀ * M).trace := by
    rw [htr_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : C * ω i = ∑ j : Fin k, ω i * C * W i j := by
      rw [← Finset.mul_sum, hW_row i, mul_one, mul_comm]
    rw [hrow, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [γ]; ring
  have hrhs : (∑ i : Fin k, ω i * γ i) =
      C * (∑ i : Fin k, ω i) - ∑ i : Fin k, ω i * μ_inc i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [γ]; ring
  linarith

private lemma diag_le_eigenvalues₀_conj_of_norm_le {k : ℕ}
    {δ : Fin k → ℝ} (hδ_nn : ∀ i, 0 ≤ δ i) (hδ_mono : Monotone δ) {Z : Matrix (Fin k) (Fin k) ℂ}
    (hZ : ∀ x : EuclideanSpace ℂ (Fin k), ‖x‖ ^ 2 ≤ ‖Z.toEuclideanLin x‖ ^ 2) (p : Fin k) :
    δ p.rev ≤ (Matrix.PosSemidef.conjTranspose_mul_mul_same
      (posSemidef_diagonal_iff.mpr fun i ↦ by simp [hδ_nn i] :
        (diagonal fun i ↦ (δ i : ℂ)).PosSemidef) Z).isHermitian.eigenvalues₀
      (p.cast (Fintype.card_fin k).symm) := by
  let Δ : Matrix (Fin k) (Fin k) ℂ := diagonal fun i ↦ (δ i : ℂ)
  have hΔ_psd : Δ.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by simp [hδ_nn i]
  let M : Matrix (Fin k) (Fin k) ℂ := Zᴴ * Δ * Z
  have hM_psd : M.PosSemidef := hΔ_psd.conjTranspose_mul_mul_same Z
  let E := EuclideanSpace ℂ (Fin k)
  have hn : Module.finrank ℂ E = k := finrank_euclideanSpace_fin
  have hTΔ : (toEuclideanLin Δ).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hΔ_psd.isHermitian
  have hTM : (toEuclideanLin M).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM_psd.isHermitian
  have hUrev : ((1 : Matrix (Fin k) (Fin k) ℂ).submatrix id Fin.revPerm)ᴴ *
      (1 : Matrix (Fin k) (Fin k) ℂ).submatrix id Fin.revPerm = 1 :=
    conjTranspose_submatrix_mul_self 1 Fin.revPerm (by simp)
  have hΔ_eig₀ : hΔ_psd.isHermitian.eigenvalues₀ (p.cast (Fintype.card_fin k).symm) = δ p.rev := by
    refine eigenvalues₀_cast_eq_of_unitary_diagonal hΔ_psd.isHermitian hUrev
      (fun _ _ hi ↦ hδ_mono (Fin.rev_anti hi)) ?_ p
    rw [conjTranspose_submatrix_mul_mul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j; by_cases hij : i = j <;> simp [Δ, hij]
  have hΔ_eig : hTΔ.eigenvalues hn p = δ p.rev :=
    (hTΔ.eigenvalues_cast hn finrank_euclideanSpace (Fintype.card_fin k).symm p).trans hΔ_eig₀
  have hM_eig : hTM.eigenvalues hn p =
      hM_psd.isHermitian.eigenvalues₀ (p.cast (Fintype.card_fin k).symm) :=
    hTM.eigenvalues_cast hn finrank_euclideanSpace (Fintype.card_fin k).symm p
  rw [← hM_eig, ← hΔ_eig]
  obtain ⟨V, hV_dim, hV_le⟩ := hTΔ.exists_submodule_forall_unit_eigenvalue_le_re_inner hn p
  have hZ_inj : Function.Injective (toEuclideanLin Z) := fun x₁ x₂ h ↦ by
    have hle := hZ (x₁ - x₂)
    rw [map_sub, h, sub_self, norm_zero, sq] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
  let eZ : E ≃ₗ[ℂ] E := LinearEquiv.ofBijective (toEuclideanLin Z)
    ⟨hZ_inj, LinearMap.injective_iff_surjective.mp hZ_inj⟩
  obtain ⟨x, ⟨y, hy_mem, rfl⟩, hx_norm, hx_le⟩ :=
    hTM.exists_unit_vector_re_inner_le_eigenvalue hn p (V.map eZ.symm.toLinearMap)
      ((LinearEquiv.finrank_map_eq eZ.symm V).trans hV_dim)
  have hy_eq : toEuclideanLin Z (eZ.symm y) = y := eZ.apply_symm_apply y
  have hy_norm_sq : 1 ≤ ‖y‖ ^ 2 := by
    have h := hZ (eZ.symm y); rw [hy_eq] at h
    have hx1 : ‖eZ.symm y‖ = 1 := hx_norm
    rwa [hx1, one_pow] at h
  have hy_pos : 0 < ‖y‖ := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (norm_nonneg _)] at hy_norm_sq; norm_num at hy_norm_sq
  let c : ℂ := ((‖y‖⁻¹ : ℝ) : ℂ)
  have hu_norm : ‖c • y‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos),
      inv_mul_cancel₀ hy_pos.ne']
  have hu_ray := hV_le (c • y) (V.smul_mem c hy_mem) hu_norm
  have hscale : RCLike.re ⟪toEuclideanLin Δ (c • y), c • y⟫_ℂ =
      (‖y‖ ^ 2)⁻¹ * RCLike.re ⟪toEuclideanLin Δ y, y⟫_ℂ := by
    have h1 : ⟪toEuclideanLin Δ (c • y), c • y⟫_ℂ =
        (((‖y‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪toEuclideanLin Δ y, y⟫_ℂ := by
      simp only [c, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast; ring
    simpa only [RCLike.re_to_complex, Complex.re_ofReal_mul] using congrArg RCLike.re h1
  have hray_y : hTΔ.eigenvalues hn p * ‖y‖ ^ 2 ≤ RCLike.re ⟪toEuclideanLin Δ y, y⟫_ℂ := by
    have hmul := mul_le_mul_of_nonneg_left hu_ray (sq_nonneg ‖y‖)
    rwa [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hy_pos.ne'), one_mul,
      mul_comm (‖y‖ ^ 2)] at hmul
  have hinner_eq : RCLike.re ⟪toEuclideanLin Δ y, y⟫_ℂ =
      RCLike.re ⟪toEuclideanLin M (eZ.symm y), eZ.symm y⟫_ℂ := by
    congr 1
    calc ⟪toEuclideanLin Δ y, y⟫_ℂ
        = ⟪toEuclideanLin Z (eZ.symm y), toEuclideanLin Δ (toEuclideanLin Z (eZ.symm y))⟫_ℂ := by
            rw [hTΔ y y, hy_eq]
      _ = ⟪toEuclideanLin M (eZ.symm y), eZ.symm y⟫_ℂ :=
            (Matrix.inner_toEuclideanLin_toEuclideanLin Z Δ (eZ.symm y)).trans
              (hTM (eZ.symm y) (eZ.symm y)).symm
  calc hTΔ.eigenvalues hn p = hTΔ.eigenvalues hn p * 1 := (mul_one _).symm
    _ ≤ hTΔ.eigenvalues hn p * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hy_norm_sq (by rw [hΔ_eig]; exact hδ_nn p.rev)
    _ ≤ RCLike.re ⟪toEuclideanLin Δ y, y⟫_ℂ := hray_y
    _ = RCLike.re ⟪toEuclideanLin M (eZ.symm y), eZ.symm y⟫_ℂ := hinner_eq
    _ ≤ hTM.eigenvalues hn p := hx_le

private lemma sum_mul_eigenvalues₀_le_re_trace_conj {k m : ℕ}
    {D₀ : Matrix (Fin k) (Fin k) ℂ} (hD₀ : D₀.PosSemidef)
    {δ : Fin k → ℝ} (hδ_nn : ∀ i, 0 ≤ δ i) (hδ_mono : Monotone δ)
    {Z : Matrix (Fin k) (Fin k) ℂ} {W : Matrix (Fin m) (Fin k) ℂ} (hZW : Zᴴ * Z = 1 + Wᴴ * W) :
    ∑ i : Fin k, δ i * hD₀.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin k).symm) ≤
      RCLike.re (D₀ * (Zᴴ * diagonal (fun i ↦ (δ i : ℂ)) * Z)).trace := by
  have hnorm : ∀ x : EuclideanSpace ℂ (Fin k), ‖x‖ ^ 2 ≤ ‖Z.toEuclideanLin x‖ ^ 2 := fun x ↦ by
    have h1k : ∀ y : EuclideanSpace ℂ (Fin k),
        (1 : Matrix (Fin k) (Fin k) ℂ).toEuclideanLin y = y :=
      fun y ↦ by ext i; simp [toEuclideanLin]
    have h1m : ∀ y : EuclideanSpace ℂ (Fin m),
        (1 : Matrix (Fin m) (Fin m) ℂ).toEuclideanLin y = y :=
      fun y ↦ by ext i; simp [toEuclideanLin]
    have hinner : ⟪Z.toEuclideanLin x, Z.toEuclideanLin x⟫_ℂ =
        ⟪x, x⟫_ℂ + ⟪W.toEuclideanLin x, W.toEuclideanLin x⟫_ℂ := by
      calc ⟪Z.toEuclideanLin x, Z.toEuclideanLin x⟫_ℂ
          = ⟪Z.toEuclideanLin x, (1 : Matrix (Fin k) (Fin k) ℂ).toEuclideanLin
              (Z.toEuclideanLin x)⟫_ℂ := by rw [h1k]
        _ = ⟪x, (1 + Wᴴ * W).toEuclideanLin x⟫_ℂ := by
              rw [Matrix.inner_toEuclideanLin_toEuclideanLin Z 1 x, Matrix.mul_one, hZW]
        _ = ⟪x, x⟫_ℂ + ⟪W.toEuclideanLin x, W.toEuclideanLin x⟫_ℂ := by
              rw [map_add, LinearMap.add_apply, inner_add_right, h1k,
                ← Matrix.mul_one (Wᴴ : Matrix (Fin k) (Fin m) ℂ),
                ← Matrix.inner_toEuclideanLin_toEuclideanLin W 1 x, h1m]
    have hre := congrArg RCLike.re hinner
    rw [map_add, ← norm_sq_eq_re_inner_complex, ← norm_sq_eq_re_inner_complex,
      ← norm_sq_eq_re_inner_complex] at hre
    linarith [sq_nonneg ‖W.toEuclideanLin x‖]
  have hΔ_psd : (diagonal fun i ↦ (δ i : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ by simp [hδ_nn i]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (sum_mul_eigenvalues_le_re_trace_of_posSemidef hD₀ (hΔ_psd.conjTranspose_mul_mul_same Z))
  have hdom := diag_le_eigenvalues₀_conj_of_norm_le hδ_nn hδ_mono hnorm i.rev
  rw [Fin.rev_rev] at hdom; rw [mul_comm (δ i)]
  exact mul_le_mul_of_nonneg_left hdom (hD₀.eigenvalues₀_nonneg _)

private lemma trace_hermitian_eq_sum_eigenvalues₀ {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : M.IsHermitian) :
    RCLike.re M.trace = ∑ i : Fin k, hM.eigenvalues₀ (i.cast (Fintype.card_fin k).symm) := by
  let e : Fin k ≃ Fin k := (Fin.castOrderIso (Fintype.card_fin k).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))))
  rw [hM.trace_eq_sum_eigenvalues, RCLike.re_to_complex, Complex.re_sum, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [e, hM.eigenvalues_apply_equivOfCardEq]

/-- Sharp lower bound on `Re tr(indefiniteBlockDiag DPos DNeg * Xᴴ * A * X)` given an explicit
simultaneous `indefiniteJ`-congruence diagonalization of `(A, B)`. -/
theorem trace_indefinite_pencil_ge_of_congruence {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg) {lam₀ : ℝ}
    {U₀ : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ} {lamPos : Fin kPos → ℝ} {lamNeg : Fin kNeg → ℝ}
    (hmonoPos : Monotone lamPos) (hlePos : ∀ i, lam₀ ≤ lamPos i)
    (hantiNeg : Antitone lamNeg) (hleNeg : ∀ j, lamNeg j ≤ lam₀)
    (hUB : U₀ᴴ * B * U₀ = indefiniteJ kPos kNeg)
    (hUA : U₀ᴴ * A * U₀ = Matrix.fromBlocks (diagonal fun i ↦ (lamPos i : ℂ)) 0 0
      (diagonal fun j ↦ -(lamNeg j : ℂ)))
    {DPos : Matrix (Fin kPos) (Fin kPos) ℂ} {DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ}
    (hDPos : DPos.PosSemidef) (hDNeg : DNeg.PosSemidef)
    {X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ} (hX : Xᴴ * B * X = indefiniteJ kPos kNeg) :
    ∑ i : Fin kPos,
        lamPos i * hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm) -
      ∑ j : Fin kNeg,
        lamNeg j * hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm) ≤
      RCLike.re (indefiniteBlockDiag DPos DNeg * Xᴴ * A * X).trace := by
  classical
  obtain ⟨-, hU_invR⟩ := inv_of_conjTranspose_mul_eq_indefiniteJ hcard hUB
  let U_inv : Matrix (Fin kPos ⊕ Fin kNeg) ι ℂ := indefiniteJ kPos kNeg * U₀ᴴ * B
  let Y : Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ := U_inv * X
  have hX_eq : X = U₀ * Y := by
    calc X = (U₀ * U_inv) * X := by rw [hU_invR, Matrix.one_mul]
      _ = U₀ * Y := by simp only [Y, Matrix.mul_assoc]
  have hYJ : Yᴴ * indefiniteJ kPos kNeg * Y = indefiniteJ kPos kNeg := by
    calc Yᴴ * indefiniteJ kPos kNeg * Y
        = (U₀ * Y)ᴴ * B * (U₀ * Y) := by rw [← hUB]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = indefiniteJ kPos kNeg := by rw [← hX_eq, hX]
  let δPos : Fin kPos → ℝ := fun i ↦ lamPos i - lam₀
  let δNeg : Fin kNeg → ℝ := fun j ↦ lam₀ - lamNeg j
  have hδPos_nn : ∀ i, 0 ≤ δPos i := fun i ↦ sub_nonneg.mpr (hlePos i)
  have hδNeg_nn : ∀ j, 0 ≤ δNeg j := fun j ↦ sub_nonneg.mpr (hleNeg j)
  let ΔPos : Matrix (Fin kPos) (Fin kPos) ℂ := diagonal fun i ↦ (δPos i : ℂ)
  let ΔNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ := diagonal fun j ↦ (δNeg j : ℂ)
  let Δ : Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ := Matrix.fromBlocks ΔPos 0 0 ΔNeg
  have hUS : U₀ᴴ * (A - (lam₀ : ℂ) • B) * U₀ = Δ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hUA, hUB, indefiniteJ_def]
    ext (i | j) (i' | j')
    · by_cases h : i = i' <;> simp [h, Δ, ΔPos, δPos]
    · simp [Δ]
    · simp [Δ]
    · by_cases h : j = j'
      · subst h; simp [Δ, ΔNeg, δNeg]; ring
      · simp [Δ, ΔNeg, h]
  have hshift : (indefiniteBlockDiag DPos DNeg * Xᴴ * A * X).trace =
      (indefiniteBlockDiag DPos DNeg * (Yᴴ * Δ * Y)).trace +
        (lam₀ : ℂ) * (DPos.trace - DNeg.trace) := by
    have hA_eq : Xᴴ * A * X = Yᴴ * Δ * Y + (lam₀ : ℂ) • indefiniteJ kPos kNeg := by
      calc Xᴴ * A * X
          = Xᴴ * (A - (lam₀ : ℂ) • B) * X + (lam₀ : ℂ) • (Xᴴ * B * X) := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, sub_add_cancel]
        _ = Yᴴ * Δ * Y + (lam₀ : ℂ) • indefiniteJ kPos kNeg := by
              rw [hX, hX_eq, ← hUS]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [show indefiniteBlockDiag DPos DNeg * Xᴴ * A * X =
          indefiniteBlockDiag DPos DNeg * (Xᴴ * A * X) by simp only [Matrix.mul_assoc],
      hA_eq, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
      trace_indefiniteBlockDiag_mul_indefiniteJ, smul_eq_mul]
  let Y₁₁ := Y.toBlocks₁₁; let Y₁₂ := Y.toBlocks₁₂
  let Y₂₁ := Y.toBlocks₂₁; let Y₂₂ := Y.toBlocks₂₂
  have hY_blocks : Y = Matrix.fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ := (fromBlocks_toBlocks Y).symm
  have hYJ_blocks : (Matrix.fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂)ᴴ * indefiniteJ kPos kNeg *
      Matrix.fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ = indefiniteJ kPos kNeg := by rwa [← hY_blocks]
  rw [indefiniteJ_def, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    at hYJ_blocks
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add]
    at hYJ_blocks
  have hY₁₁ : Y₁₁ᴴ * Y₁₁ = 1 + Y₂₁ᴴ * Y₂₁ := by
    have h := (fromBlocks_inj.mp hYJ_blocks).1
    calc Y₁₁ᴴ * Y₁₁ = (Y₁₁ᴴ * Y₁₁ + -(Y₂₁ᴴ * Y₂₁)) + Y₂₁ᴴ * Y₂₁ := by abel
      _ = 1 + Y₂₁ᴴ * Y₂₁ := by rw [h]
  have hY₂₂ : Y₂₂ᴴ * Y₂₂ = 1 + Y₁₂ᴴ * Y₁₂ := by
    have h := (fromBlocks_inj.mp hYJ_blocks).2.2.2
    calc Y₂₂ᴴ * Y₂₂ = -(Y₁₂ᴴ * Y₁₂ + -(Y₂₂ᴴ * Y₂₂)) + Y₁₂ᴴ * Y₁₂ := by abel
      _ = 1 + Y₁₂ᴴ * Y₁₂ := by rw [h, neg_neg]
  have hYΔY : (indefiniteBlockDiag DPos DNeg * (Yᴴ * Δ * Y)).trace =
      (DPos * (Y₁₁ᴴ * ΔPos * Y₁₁)).trace + (DPos * (Y₂₁ᴴ * ΔNeg * Y₂₁)).trace +
        ((DNeg * (Y₁₂ᴴ * ΔPos * Y₁₂)).trace + (DNeg * (Y₂₂ᴴ * ΔNeg * Y₂₂)).trace) := by
    conv_lhs => rw [hY_blocks]
    simp only [Δ, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_zero,
      add_zero, zero_add, trace_indefiniteBlockDiag_mul_fromBlocks, Matrix.mul_add, trace_add,
      Matrix.mul_assoc]
  have hΔPos_psd : ΔPos.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by simp [hδPos_nn i]
  have hΔNeg_psd : ΔNeg.PosSemidef := posSemidef_diagonal_iff.mpr fun j ↦ by simp [hδNeg_nn j]
  have hcross₁ := re_trace_mul_posSemidef_nonneg hDPos (hΔNeg_psd.conjTranspose_mul_mul_same Y₂₁)
  have hcross₂ := re_trace_mul_posSemidef_nonneg hDNeg (hΔPos_psd.conjTranspose_mul_mul_same Y₁₂)
  have hblk₁ := sum_mul_eigenvalues₀_le_re_trace_conj hDPos hδPos_nn
    (fun _ _ hi ↦ sub_le_sub_right (hmonoPos hi) lam₀) hY₁₁
  have hblk₂ := sum_mul_eigenvalues₀_le_re_trace_conj hDNeg hδNeg_nn
    (fun _ _ hj ↦ sub_le_sub_left (hantiNeg hj) lam₀) hY₂₂
  have hre_shift := congrArg RCLike.re hshift
  simp only [map_add, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.sub_re, hYΔY]
    at hre_shift
  rw [show DPos.trace.re = RCLike.re DPos.trace from rfl,
    show DNeg.trace.re = RCLike.re DNeg.trace from rfl,
    trace_hermitian_eq_sum_eigenvalues₀ hDPos.isHermitian,
    trace_hermitian_eq_sum_eigenvalues₀ hDNeg.isHermitian] at hre_shift
  simp only [RCLike.re_to_complex] at hblk₁ hblk₂ hcross₁ hcross₂ ⊢
  have h1 : (∑ i : Fin kPos,
        δPos i * hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm)) +
      lam₀ * ∑ i : Fin kPos,
        hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm) =
      ∑ i : Fin kPos,
        lamPos i * hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [δPos]; ring
  have h2 : (∑ j : Fin kNeg,
        δNeg j * hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm)) -
      lam₀ * ∑ j : Fin kNeg,
        hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm) =
      -∑ j : Fin kNeg,
        lamNeg j * hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [δNeg]; ring
  linarith

/-- Sharp lower bound on `Re tr(indefiniteBlockDiag DPos DNeg * Xᴴ * A * X)` for any `X` with
`Xᴴ * B * X = indefiniteJ kPos kNeg` when `(A - lam₀ • B).PosDef`. -/
theorem trace_indefinite_pencil_ge_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ} (hP : (A - (lam₀ : ℂ) • B).PosDef)
    {DPos : Matrix (Fin kPos) (Fin kPos) ℂ} {DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ}
    (hDPos : DPos.PosSemidef) (hDNeg : DNeg.PosSemidef)
    {X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ} (hX : Xᴴ * B * X = indefiniteJ kPos kNeg) :
    ∑ i : Fin kPos,
        pencilEigenvaluesPos A hB hcard lam₀ i *
          hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm) -
      ∑ j : Fin kNeg,
        pencilEigenvaluesNeg A hB hcard lam₀ j *
          hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm) ≤
      RCLike.re (indefiniteBlockDiag DPos DNeg * Xᴴ * A * X).trace := by
  obtain ⟨U₀, -, lamPos, lamNeg, -, -, hmonoPos, hltPos, hantiNeg, hltNeg, hUB, hUA, -⟩ :=
    exists_pencil_congruence_of_posDef hB hB_det hcard hsig hP
  rw [pencilEigenvaluesPos_eq_of_congruence hB hcard hmonoPos hltPos hantiNeg hltNeg hUB hUA,
    pencilEigenvaluesNeg_eq_of_congruence hB hcard hmonoPos hltPos hantiNeg hltNeg hUB hUA]
  exact trace_indefinite_pencil_ge_of_congruence hcard hmonoPos (fun i ↦ (hltPos i).le) hantiNeg
    (fun j ↦ (hltNeg j).le) hUB hUA hDPos hDNeg hX

/-- Attainment of the generalized trace minimum for a positive-definite Hermitian matrix pencil
`(A - lam₀ • B).PosDef`. -/
theorem exists_eq_trace_indefinite_pencil_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ} (hP : (A - (lam₀ : ℂ) • B).PosDef)
    {DPos : Matrix (Fin kPos) (Fin kPos) ℂ} {DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ}
    (hDPos : DPos.PosSemidef) (hDNeg : DNeg.PosSemidef) :
    ∃ X : { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg },
      RCLike.re (indefiniteBlockDiag DPos DNeg * X.1ᴴ * A * X.1).trace =
        ∑ i : Fin kPos,
            pencilEigenvaluesPos A hB hcard lam₀ i *
              hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm) -
          ∑ j : Fin kNeg,
            pencilEigenvaluesNeg A hB hcard lam₀ j *
              hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm) := by
  obtain ⟨U₀, -, lamPos, lamNeg, -, -, hmonoPos, hltPos, hantiNeg, hltNeg, hUB, hUA, -⟩ :=
    exists_pencil_congruence_of_posDef hB hB_det hcard hsig hP
  rw [pencilEigenvaluesPos_eq_of_congruence hB hcard hmonoPos hltPos hantiNeg hltNeg hUB hUA,
    pencilEigenvaluesNeg_eq_of_congruence hB hcard hmonoPos hltPos hantiNeg hltNeg hUB hUA]
  obtain ⟨VPos, -, hVPos_right, hVPos_diag⟩ :=
    exists_unitary_diagonal_eigenvalues₀ hDPos.isHermitian
  obtain ⟨VNeg, -, hVNeg_right, hVNeg_diag⟩ :=
    exists_unitary_diagonal_eigenvalues₀ hDNeg.isHermitian
  let Yopt : Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ :=
    Matrix.fromBlocks VPosᴴ 0 0 VNegᴴ
  let Xopt : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ := U₀ * Yopt
  have hXopt_B : Xoptᴴ * B * Xopt = indefiniteJ kPos kNeg := by
    calc Xoptᴴ * B * Xopt
        = Yoptᴴ * (U₀ᴴ * B * U₀) * Yopt := by simp only [Xopt, conjTranspose_mul, Matrix.mul_assoc]
      _ = indefiniteJ kPos kNeg := by
            rw [hUB]; simp [Yopt, indefiniteJ_def, fromBlocks_conjTranspose, fromBlocks_multiply,
              hVPos_right, hVNeg_right]
  refine ⟨⟨Xopt, hXopt_B⟩, ?_⟩
  have hXA : Xoptᴴ * A * Xopt =
      Matrix.fromBlocks (VPos * diagonal (fun i ↦ (lamPos i : ℂ)) * VPosᴴ) 0 0
        (VNeg * diagonal (fun j ↦ -(lamNeg j : ℂ)) * VNegᴴ) := by
    calc Xoptᴴ * A * Xopt
        = Yoptᴴ * (U₀ᴴ * A * U₀) * Yopt := by simp only [Xopt, conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
            rw [hUA]; simp only [Yopt, fromBlocks_conjTranspose, fromBlocks_multiply,
              conjTranspose_zero, conjTranspose_conjTranspose, Matrix.mul_zero, Matrix.zero_mul,
              add_zero, zero_add, Matrix.mul_assoc]
  have htr : (indefiniteBlockDiag DPos DNeg * Xoptᴴ * A * Xopt).trace =
      (VPosᴴ * DPos * VPos * diagonal (fun i ↦ (lamPos i : ℂ))).trace +
        (VNegᴴ * DNeg * VNeg * diagonal (fun j ↦ -(lamNeg j : ℂ))).trace := by
    rw [show indefiniteBlockDiag DPos DNeg * Xoptᴴ * A * Xopt =
          indefiniteBlockDiag DPos DNeg * (Xoptᴴ * A * Xopt) by simp only [Matrix.mul_assoc],
      hXA, trace_indefiniteBlockDiag_mul_fromBlocks]
    congr 1 <;> { rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc] }
  rw [htr, hVPos_diag, hVNeg_diag, diagonal_mul_diagonal, diagonal_mul_diagonal,
    trace_diagonal, trace_diagonal]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.re_sum, mul_neg, Complex.neg_re,
    ← Complex.ofReal_mul, Complex.ofReal_re, Finset.sum_neg_distrib, sub_eq_add_neg]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    (congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))

/-- **Generalized Trace Minimization Theorem (Positive-Definite Case).** For Hermitian `B` with
`IsUnit B.det`, `Fintype.card ι = kPos + kNeg`, `hB.signature = kPos - kNeg`, a matrix `A` with
`(A - lam₀ • B).PosDef`, and positive-semidefinite `DPos, DNeg`, the infimum of
`Re tr(diag(DPos, DNeg) * Xᴴ * A * X)` over `Xᴴ * B * X = indefiniteJ kPos kNeg` equals
`∑ i, λᵢ⁺ ωᵢ⁺ - ∑ j, λⱼ⁻ ωⱼ⁻`. -/
theorem iInf_trace_indefinite_pencil_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ} (hP : (A - (lam₀ : ℂ) • B).PosDef)
    {DPos : Matrix (Fin kPos) (Fin kPos) ℂ} {DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ}
    (hDPos : DPos.PosSemidef) (hDNeg : DNeg.PosSemidef) :
    (⨅ X : { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg },
      RCLike.re (indefiniteBlockDiag DPos DNeg * X.1ᴴ * A * X.1).trace) =
      ∑ i : Fin kPos,
          pencilEigenvaluesPos A hB hcard lam₀ i *
            hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm) -
        ∑ j : Fin kNeg,
          pencilEigenvaluesNeg A hB hcard lam₀ j *
            hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm) := by
  obtain ⟨Xopt, hXopt⟩ :=
    exists_eq_trace_indefinite_pencil_of_posDef hB hB_det hcard hsig hP hDPos hDNeg
  have hne : Nonempty
      { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg } := ⟨Xopt⟩
  have hbdd : BddBelow (Set.range fun X :
      { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg } ↦
      RCLike.re (indefiniteBlockDiag DPos DNeg * X.1ᴴ * A * X.1).trace) := by
    refine ⟨RCLike.re (indefiniteBlockDiag DPos DNeg * Xopt.1ᴴ * A * Xopt.1).trace, ?_⟩
    rintro _ ⟨X, rfl⟩; rw [hXopt]
    exact trace_indefinite_pencil_ge_of_posDef hB hB_det hcard hsig hP hDPos hDNeg X.2
  exact le_antisymm ((ciInf_le hbdd Xopt).trans_eq hXopt)
    (le_ciInf fun X ↦ trace_indefinite_pencil_ge_of_posDef hB hB_det hcard hsig hP hDPos hDNeg X.2)

/-! ### 5. Extension to Positive-Semidefinite Pencils via `ε → 0⁺` Regularization -/

private lemma posDef_add_smul_one_sub {ι : Type*} [DecidableEq ι]
    {A B : Matrix ι ι ℂ} {lam₀ ε : ℝ} (hPSD : (A - (lam₀ : ℂ) • B).PosSemidef) (hε : 0 < ε) :
    (A + (ε : ℂ) • 1 - (lam₀ : ℂ) • B).PosDef := by
  rw [show A + (ε : ℂ) • 1 - (lam₀ : ℂ) • B = (A - (lam₀ : ℂ) • B) + (ε : ℂ) • 1 by abel]
  exact Matrix.PosDef.posSemidef_add hPSD
    (by simpa [Complex.real_smul] using (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef).smul hε)

private lemma cfc_sqrt_add_smul_one_eq_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} (hS : S.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    CFC.sqrt (S + (ε : ℂ) • (1 : Matrix ι ι ℂ)) =
      (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun a ↦ (Real.sqrt (hS.isHermitian.eigenvalues a + ε) : ℂ)) *
        (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := hS.isHermitian.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := Unitary.coe_mul_star_self hS.isHermitian.eigenvectorUnitary
  have hU_left : Uᴴ * U = 1 := Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
  have hS_spec : S = U * diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
      using hS.isHermitian.spectral_theorem
  let M : Matrix ι ι ℂ :=
    U * diagonal (fun a ↦ (Real.sqrt (hS.isHermitian.eigenvalues a + ε) : ℂ)) * Uᴴ
  have hM_psd : M.PosSemidef := by
    have hD : (diagonal fun a ↦ (Real.sqrt (hS.isHermitian.eigenvalues a + ε) : ℂ)).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun _ ↦ by simp [Real.sqrt_nonneg]
    simpa only [M, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      (Matrix.PosSemidef.conjTranspose_mul_mul_same hD Uᴴ)
  have hM_sq : M * M = S + (ε : ℂ) • (1 : Matrix ι ι ℂ) := by
    have h1 : (ε : ℂ) • (1 : Matrix ι ι ℂ) = U * diagonal (fun _ ↦ (ε : ℂ)) * Uᴴ := by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_right]
    have hsum : S + (ε : ℂ) • (1 : Matrix ι ι ℂ) =
        U * diagonal (fun a ↦ (hS.isHermitian.eigenvalues a : ℂ) + ε) * Uᴴ := by
      conv_lhs => rw [hS_spec, h1]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hsum]
    calc M * M
        = U * (diagonal (fun a ↦ (Real.sqrt (hS.isHermitian.eigenvalues a + ε) : ℂ)) * (Uᴴ * U) *
            diagonal (fun a ↦ (Real.sqrt (hS.isHermitian.eigenvalues a + ε) : ℂ))) * Uᴴ := by
            simp only [M, Matrix.mul_assoc]
      _ = U * diagonal (fun a ↦ ((hS.isHermitian.eigenvalues a : ℂ) + ε)) * Uᴴ := by
            rw [hU_left, Matrix.mul_one, diagonal_mul_diagonal]
            congr 2; apply congr_arg diagonal; ext a
            obtain ⟨i, rfl⟩ :=
              (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective a
            exact_mod_cast Real.mul_self_sqrt
              (by linarith [hS.isHermitian.eigenvalues_apply_equivOfCardEq i,
                hS.eigenvalues₀_nonneg i])
  rw [← hM_sq, CFC.sqrt_mul_self M hM_psd.nonneg]

private lemma continuous_finset_sum_priv {α M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset α) {f : α → ℝ → M} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_finset_sum_priv {α M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset α) {f : α → ℝ → M} {l : Filter ℝ} {g : α → M}
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_eigenvalues₀_pencilReducedMatrix_add_smul_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    {lam₀ : ℝ} (hPSD : (A - (lam₀ : ℂ) • B).PosSemidef) (k : Fin (Fintype.card ι)) :
    Tendsto (fun ε : ℝ ↦
        (isHermitian_pencilReducedMatrix (A + (ε : ℂ) • 1) hB lam₀).eigenvalues₀ k)
      (𝓝[>] 0) (𝓝 ((isHermitian_pencilReducedMatrix A hB lam₀).eigenvalues₀ k)) := by
  let U : Matrix ι ι ℂ := hPSD.isHermitian.eigenvectorUnitary
  let Rfun : ℝ → Matrix ι ι ℂ := fun ε ↦
    U * diagonal (fun a ↦ (Real.sqrt (hPSD.isHermitian.eigenvalues a + ε) : ℂ)) * Uᴴ
  let Hfun : ℝ → Matrix ι ι ℂ := fun ε ↦ Rfun ε * B⁻¹ * Rfun ε
  have hR_cont : ∀ i j : ι, Continuous (fun ε : ℝ ↦ Rfun ε i j) := fun i j ↦ by
    have heq : (fun ε : ℝ ↦ Rfun ε i j) = fun ε ↦
        ∑ a : ι, U i a * (Real.sqrt (hPSD.isHermitian.eigenvalues a + ε) : ℂ) * Uᴴ a j := by
      ext ε; dsimp only [Rfun]; rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_diagonal]
    rw [heq]; refine continuous_finset_sum_priv Finset.univ fun _ _ ↦ ?_
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.add continuous_id).sqrt))).mul continuous_const
  have hH_cont : ∀ i j : ι, Continuous (fun ε : ℝ ↦ Hfun ε i j) := fun i j ↦ by
    simp only [Hfun, Matrix.mul_apply]
    exact continuous_finset_sum_priv Finset.univ fun b _ ↦
      (continuous_finset_sum_priv Finset.univ fun a _ ↦
        (hR_cont i a).mul continuous_const).mul (hR_cont b j)
  have hH0 : Hfun 0 = pencilReducedMatrix A B lam₀ := by
    have h0 := cfc_sqrt_add_smul_one_eq_unitary hPSD (le_refl (0 : ℝ))
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h0
    dsimp [Hfun, Rfun]; simp only [add_zero]; rw [pencilReducedMatrix_def, h0]
  have hHε : ∀ {ε : ℝ}, 0 < ε → Hfun ε = pencilReducedMatrix (A + (ε : ℂ) • 1) B lam₀ :=
    fun {ε} hε ↦ by
      have hsub : A + (ε : ℂ) • 1 - (lam₀ : ℂ) • B = (A - (lam₀ : ℂ) • B) + (ε : ℂ) • 1 := by abel
      rw [pencilReducedMatrix_def, hsub, cfc_sqrt_add_smul_one_eq_unitary hPSD hε.le]
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  let δ' : ℝ := δ / ((Fintype.card ι : ℝ) + 1)
  have hδ' : 0 < δ' := div_pos hδ (by positivity)
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ p : ι × ι, ‖Hfun ε p.1 p.2 - Hfun 0 p.1 p.2‖ < δ' :=
    Filter.eventually_all.mpr fun ⟨i, j⟩ ↦ by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (hH_cont i j).continuousAt δ' hδ'
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨η, hη, fun ε hε_pos hε_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hε_pos
  have hentry : ∀ i j : ι,
      ‖pencilReducedMatrix (A + (ε : ℂ) • 1) B lam₀ i j -
        pencilReducedMatrix A B lam₀ i j‖ ≤ δ' := fun i j ↦ by
    rw [← hHε hε_pos, ← hH0]; exact (hball hε_dist (i, j)).le
  have hweyl :=
    (isHermitian_pencilReducedMatrix (A + (ε : ℂ) • 1) hB lam₀).abs_eigenvalues₀_sub_le_of_entry_le
      (isHermitian_pencilReducedMatrix A hB lam₀) hentry k
  rw [Real.dist_eq]
  calc |(isHermitian_pencilReducedMatrix (A + (ε : ℂ) • 1) hB lam₀).eigenvalues₀ k -
          (isHermitian_pencilReducedMatrix A hB lam₀).eigenvalues₀ k|
      ≤ (Fintype.card ι : ℝ) * δ' := hweyl
    _ < ((Fintype.card ι : ℝ) + 1) * δ' := mul_lt_mul_of_pos_right (by linarith) hδ'
    _ = δ := mul_div_cancel₀ _ (by positivity)

private lemma bddBelow_re_trace_of_posSemidef {ι : Type*} [Fintype ι]
    {M B : Matrix ι ι ℂ} {kPos kNeg : ℕ} {lam₀ : ℝ} (hPSD : (M - (lam₀ : ℂ) • B).PosSemidef)
    {DPos : Matrix (Fin kPos) (Fin kPos) ℂ} {DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ}
    (hDPos : DPos.PosSemidef) (hDNeg : DNeg.PosSemidef) :
    BddBelow (Set.range fun X :
      { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg } ↦
      RCLike.re (indefiniteBlockDiag DPos DNeg * X.1ᴴ * M * X.1).trace) := by
  refine ⟨lam₀ * RCLike.re (DPos.trace - DNeg.trace), ?_⟩
  rintro _ ⟨X, rfl⟩
  have hX_eq : X.1ᴴ * M * X.1 =
      X.1ᴴ * (M - (lam₀ : ℂ) • B) * X.1 + (lam₀ : ℂ) • indefiniteJ kPos kNeg := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, X.2, sub_add_cancel]
  have htr_split : (indefiniteBlockDiag DPos DNeg * X.1ᴴ * M * X.1).trace =
      (indefiniteBlockDiag DPos DNeg * (X.1ᴴ * (M - (lam₀ : ℂ) • B) * X.1)).trace +
        (lam₀ : ℂ) * (DPos.trace - DNeg.trace) := by
    rw [show indefiniteBlockDiag DPos DNeg * X.1ᴴ * M * X.1 =
          indefiniteBlockDiag DPos DNeg * (X.1ᴴ * M * X.1) by simp only [Matrix.mul_assoc],
      hX_eq, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
      trace_indefiniteBlockDiag_mul_indefiniteJ, smul_eq_mul]
  have hnn := re_trace_mul_posSemidef_nonneg (posSemidef_indefiniteBlockDiag hDPos hDNeg)
    (hPSD.conjTranspose_mul_mul_same X.1)
  have hre := congrArg RCLike.re htr_split
  simp only [map_add, RCLike.re_to_complex, Complex.re_ofReal_mul] at hre hnn ⊢; linarith

/-- For `(A - lam₀ • B).PosSemidef`, every positive-type pencil eigenvalue satisfies
`lam₀ ≤ pencilEigenvaluesPos A hB hcard lam₀ i`. -/
theorem le_pencilEigenvaluesPos_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ}
    (hPSD : (A - (lam₀ : ℂ) • B).PosSemidef) (i : Fin kPos) :
    lam₀ ≤ pencilEigenvaluesPos A hB hcard lam₀ i := by
  rw [pencilEigenvaluesPos_def]
  exact ge_of_tendsto
    (tendsto_const_nhds.add (tendsto_eigenvalues₀_pencilReducedMatrix_add_smul_one hB hPSD _))
    (eventually_nhdsWithin_of_forall fun _ hε ↦ by
      simpa only [pencilEigenvaluesPos_def] using
        (lt_pencilEigenvaluesPos_of_posDef hB hB_det hcard hsig
          (posDef_add_smul_one_sub hPSD hε) i).le)

/-- For `(A - lam₀ • B).PosSemidef`, every negative-type pencil eigenvalue satisfies
`pencilEigenvaluesNeg A hB hcard lam₀ j ≤ lam₀`. -/
theorem pencilEigenvaluesNeg_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ}
    (hPSD : (A - (lam₀ : ℂ) • B).PosSemidef) (j : Fin kNeg) :
    pencilEigenvaluesNeg A hB hcard lam₀ j ≤ lam₀ := by
  rw [pencilEigenvaluesNeg_def]
  exact le_of_tendsto
    (tendsto_const_nhds.add (tendsto_eigenvalues₀_pencilReducedMatrix_add_smul_one hB hPSD _))
    (eventually_nhdsWithin_of_forall fun _ hε ↦ by
      simpa only [pencilEigenvaluesNeg_def] using
        (pencilEigenvaluesNeg_lt_of_posDef hB hB_det hcard hsig
          (posDef_add_smul_one_sub hPSD hε) j).le)

/-- For `(A - lam₀ • B).PosSemidef`, every negative-type pencil eigenvalue is bounded above by
every positive-type pencil eigenvalue (`λⱼ⁻ ≤ λᵢ⁺`). -/
theorem pencilEigenvaluesNeg_le_pencilEigenvaluesPos_of_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ}
    (hPSD : (A - (lam₀ : ℂ) • B).PosSemidef) (j : Fin kNeg) (i : Fin kPos) :
    pencilEigenvaluesNeg A hB hcard lam₀ j ≤ pencilEigenvaluesPos A hB hcard lam₀ i :=
  (pencilEigenvaluesNeg_le_of_posSemidef hB hB_det hcard hsig hPSD j).trans
    (le_pencilEigenvaluesPos_of_posSemidef hB hB_det hcard hsig hPSD i)

/-- **Generalized Trace Minimization Theorem (Positive-Semidefinite Case).** For Hermitian `B` with
`IsUnit B.det`, `Fintype.card ι = kPos + kNeg`, `hB.signature = kPos - kNeg`, a matrix `A` with
`(A - lam₀ • B).PosSemidef`, and positive-semidefinite `DPos, DNeg`, the infimum of
`Re tr(diag(DPos, DNeg) * Xᴴ * A * X)` over `Xᴴ * B * X = indefiniteJ kPos kNeg` equals
`∑ i, λᵢ⁺ ωᵢ⁺ - ∑ j, λⱼ⁻ ωⱼ⁻`. -/
theorem iInf_trace_indefinite_pencil_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ} (hPSD : (A - (lam₀ : ℂ) • B).PosSemidef)
    {DPos : Matrix (Fin kPos) (Fin kPos) ℂ} {DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ}
    (hDPos : DPos.PosSemidef) (hDNeg : DNeg.PosSemidef) :
    (⨅ X : { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg },
      RCLike.re (indefiniteBlockDiag DPos DNeg * X.1ᴴ * A * X.1).trace) =
      ∑ i : Fin kPos,
          pencilEigenvaluesPos A hB hcard lam₀ i *
            hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm) -
        ∑ j : Fin kNeg,
          pencilEigenvaluesNeg A hB hcard lam₀ j *
            hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm) := by
  let D := indefiniteBlockDiag DPos DNeg
  have hD_psd : D.PosSemidef := posSemidef_indefiniteBlockDiag hDPos hDNeg
  have hne : Nonempty
      { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg } :=
    nonempty_conjTranspose_mul_eq_indefiniteJ hB hB_det hcard hsig
  let E : ℝ → ℝ := fun ε ↦
    ⨅ X : { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg },
      RCLike.re (D * X.1ᴴ * (A + (ε : ℂ) • 1) * X.1).trace
  have hbdd : ∀ {ε : ℝ}, 0 ≤ ε → BddBelow (Set.range fun X :
      { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg } ↦
      RCLike.re (D * X.1ᴴ * (A + (ε : ℂ) • 1) * X.1).trace) := fun {ε} hε ↦ by
    have hSε : (A + (ε : ℂ) • 1 - (lam₀ : ℂ) • B).PosSemidef := by
      rw [show A + (ε : ℂ) • 1 - (lam₀ : ℂ) • B = (A - (lam₀ : ℂ) • B) + (ε : ℂ) • 1 by abel]
      exact hPSD.add (by simpa [Complex.real_smul] using
        (Matrix.PosSemidef.one : (1 : Matrix ι ι ℂ).PosSemidef).smul hε)
    exact bddBelow_re_trace_of_posSemidef hSε hDPos hDNeg
  have hlin : ∀ (X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ) (ε : ℝ),
      RCLike.re (D * Xᴴ * (A + (ε : ℂ) • 1) * X).trace =
        RCLike.re (D * Xᴴ * A * X).trace + ε * RCLike.re (D * (Xᴴ * X)).trace := fun X ε ↦ by
    have h : D * Xᴴ * (A + (ε : ℂ) • 1) * X = D * Xᴴ * A * X + (ε : ℂ) • (D * (Xᴴ * X)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    rw [h, trace_add, trace_smul, smul_eq_mul, map_add]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  have hE_lim : Tendsto E (𝓝[>] 0) (𝓝 (E 0)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
    obtain ⟨X₀, hX₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (E 0) (half_pos hδ))
    let T₀ : ℝ := RCLike.re (D * (X₀.1ᴴ * X₀.1)).trace
    have hT₀_nn : 0 ≤ T₀ :=
      re_trace_mul_posSemidef_nonneg hD_psd (posSemidef_conjTranspose_mul_self X₀.1)
    refine ⟨δ / (2 * (T₀ + 1)), div_pos hδ (mul_pos two_pos (by linarith)),
      fun ε hε_pos hε_dist ↦ ?_⟩
    rw [Set.mem_Ioi] at hε_pos; rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
    have hE0_le : E 0 ≤ E ε := le_ciInf fun X ↦ (ciInf_le (hbdd (le_refl 0)) X).trans <| by
      rw [hlin X.1 0, zero_mul, add_zero, hlin X.1 ε]
      linarith [mul_nonneg hε_pos.le
        (re_trace_mul_posSemidef_nonneg hD_psd (posSemidef_conjTranspose_mul_self X.1))]
    have hEε_le : E ε ≤ RCLike.re (D * X₀.1ᴴ * A * X₀.1).trace + ε * T₀ :=
      (ciInf_le (hbdd hε_pos.le) X₀).trans_eq (hlin X₀.1 ε)
    have hX₀' : RCLike.re (D * X₀.1ᴴ * A * X₀.1).trace < E 0 + δ / 2 := by
      simpa [zero_smul, add_zero] using hX₀
    have hεT₀ : ε * T₀ < δ / 2 := by
      calc ε * T₀ ≤ ε * (T₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        _ < δ / (2 * (T₀ + 1)) * (T₀ + 1) := mul_lt_mul_of_pos_right hε_dist (by linarith)
        _ = δ / 2 := by field_simp
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hE0_le)]; linarith
  let R_rhs : ℝ → ℝ := fun ε ↦
    ∑ i : Fin kPos,
        pencilEigenvaluesPos (A + (ε : ℂ) • 1) hB hcard lam₀ i *
          hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm) -
      ∑ j : Fin kNeg,
        pencilEigenvaluesNeg (A + (ε : ℂ) • 1) hB hcard lam₀ j *
          hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm)
  have hR_lim : Tendsto R_rhs (𝓝[>] 0)
      (𝓝 (∑ i : Fin kPos,
            pencilEigenvaluesPos A hB hcard lam₀ i *
              hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm) -
          ∑ j : Fin kNeg,
            pencilEigenvaluesNeg A hB hcard lam₀ j *
              hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm))) := by
    simp only [R_rhs, pencilEigenvaluesPos_def, pencilEigenvaluesNeg_def]
    exact (tendsto_finset_sum_priv Finset.univ fun _ _ ↦
        (tendsto_const_nhds.add
          (tendsto_eigenvalues₀_pencilReducedMatrix_add_smul_one hB hPSD _)).mul
          tendsto_const_nhds).sub
      (tendsto_finset_sum_priv Finset.univ fun _ _ ↦
        (tendsto_const_nhds.add
          (tendsto_eigenvalues₀_pencilReducedMatrix_add_smul_one hB hPSD _)).mul
          tendsto_const_nhds)
  have hER_eq : E =ᶠ[𝓝[>] 0] R_rhs := eventually_nhdsWithin_of_forall fun ε hε ↦
    iInf_trace_indefinite_pencil_of_posDef hB hB_det hcard hsig
      (posDef_add_smul_one_sub hPSD hε) hDPos hDNeg
  have hE0_eq : E 0 =
      ⨅ X : { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg },
        RCLike.re (D * X.1ᴴ * A * X.1).trace := by dsimp [E]; simp only [zero_smul, add_zero]
  rw [← hE0_eq]
  exact tendsto_nhds_unique hE_lim (hR_lim.congr' hER_eq.symm)

/-- Pointwise lower bound on `Re tr(indefiniteBlockDiag DPos DNeg * Xᴴ * A * X)` for any
positive-semidefinite Hermitian pencil `(A - lam₀ • B).PosSemidef`. -/
theorem trace_indefinite_pencil_ge_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ} (hPSD : (A - (lam₀ : ℂ) • B).PosSemidef)
    {DPos : Matrix (Fin kPos) (Fin kPos) ℂ} {DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ}
    (hDPos : DPos.PosSemidef) (hDNeg : DNeg.PosSemidef)
    {X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ} (hX : Xᴴ * B * X = indefiniteJ kPos kNeg) :
    ∑ i : Fin kPos,
        pencilEigenvaluesPos A hB hcard lam₀ i *
          hDPos.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin kPos).symm) -
      ∑ j : Fin kNeg,
        pencilEigenvaluesNeg A hB hcard lam₀ j *
          hDNeg.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin kNeg).symm) ≤
      RCLike.re (indefiniteBlockDiag DPos DNeg * Xᴴ * A * X).trace := by
  rw [← iInf_trace_indefinite_pencil_of_posSemidef hB hB_det hcard hsig hPSD hDPos hDNeg]
  exact ciInf_le (bddBelow_re_trace_of_posSemidef hPSD hDPos hDNeg) ⟨X, hX⟩

end Papers.arxiv_2503_07965
