module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Setty, "A Quantum Linear Systems
   Pathway for Solving Differential Equations", arXiv:2510.06837,
   https://arxiv.org/abs/2510.06837, DOI: https://doi.org/10.1088/1751-8121/ae5cef. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2510_06837.InversePoly
public import Papers.arxiv_2510_06837.QSP
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Quantum Singular Value Transformation and Matrix Inversion (`arXiv:2510.06837`, §3 & App. C)

This module formalizes Appendix C (`sec:qsvt`, Theorem 2 `theorem_qsvt`), Section 3
(`sec:matrix_inversion_by_qsvt`, `eq:U_A_Block_Encode`--`eq:LSE`), block-diagonal isolation
(`main.tex:198`--`201`), and Section 5 phase reusability (`main.tex:353`) of Abhishek Setty,
*A Quantum Linear Systems Pathway for Solving Differential Equations* (`arXiv:2510.06837`),
under standard Lean axioms:

- Block encodings `IsBlockEncoding U S T α A` ($\widetilde{\Pi} U \Pi = \alpha^{-1} A$),
  singular-value containment $\sigma_k \in [0, 1]$, and adjoint block encoding (`U.symm`).
- Projector-controlled phase shifts `projPhaseShift S φ` ($e^{i\phi}\Pi + e^{-i\phi}(I - \Pi)$)
  and the alternating QSVT unitary sequence `qsvtUnitary U S T φ`, bridged to the explicit
  odd-degree (`eq:U_phi_QSVT`) and repaired even-degree product formulas.
- Complete 2D invariant-subspace intertwining proof of **Theorem 2 (`theorem_qsvt_odd`,
  `theorem_qsvt_even`)** for all singular values $\sigma \in [0, 1]$ (including $\sigma = 0, 1$).
- Compiling disproofs of the two literal discrepancies in the even-$d$ case of Theorem 2:
  index/degree overflow in `main.tex:531` (`qsvt_even_literal_index_overflow`) and row-projector
  mismatch $\widetilde{\Pi}$ vs. $\Pi$ in `main.tex:535`
  (`qsvt_even_literal_row_projector_counterexample`).
- End-to-end **Section 3 matrix inversion error bound (`qsvt_matrix_inversion_error`, `eq:LSE`)**
  composing `QSP`, `InversePoly`, `QSVT`, and `LinearMap.moorePenroseInverse`, together with
  phase reusability (`qsvt_phase_reusability`) and block-diagonal isolation
  (`blockDiag_moorePenroseInverse`, `qsvt_blockDiag_restrict`).
-/

public section

namespace Papers.arxiv_2510_06837

open scoped InnerProductSpace
open Polynomial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-! ### Projector-Controlled Phase Shifts & Block Encodings (`sec:qsvt`) -/

/-- Projector-controlled phase shift $\Pi_\phi = e^{i\phi}\Pi + e^{-i\phi}(I - \Pi)$
(`theorem_qsvt`, `fig:2_QSVT`), acting as $e^{i\phi}$ on $S$ and $e^{-i\phi}$ on $S^\perp$. -/
noncomputable def projPhaseShift (S : Submodule ℂ H) (φ : ℝ) : H →ₗ[ℂ] H :=
  Complex.exp (Complex.I * (φ : ℂ)) • (S.starProjection : H →ₗ[ℂ] H) +
    Complex.exp (-(Complex.I * (φ : ℂ))) • (Sᗮ.starProjection : H →ₗ[ℂ] H)

/-- On $v \in S$, `projPhaseShift S φ` multiplies by $e^{i\phi}$. -/
theorem projPhaseShift_apply_mem (S : Submodule ℂ H) (φ : ℝ) {v : H} (hv : v ∈ S) :
    projPhaseShift S φ v = Complex.exp (Complex.I * (φ : ℂ)) • v := by
  simp [projPhaseShift, Submodule.starProjection_eq_self_iff.mpr hv,
    Submodule.starProjection_orthogonal_apply_eq_zero hv]

private theorem starProjection_eq_zero_of_mem_orthogonal (S : Submodule ℂ H) {v : H} (hv : v ∈ Sᗮ) :
    S.starProjection v = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff (K := S)).mpr hv

private theorem mem_orthogonal_of_starProjection_eq_zero (S : Submodule ℂ H) {v : H}
    (hv : S.starProjection v = 0) : v ∈ Sᗮ :=
  (Submodule.starProjection_apply_eq_zero_iff (K := S)).mp hv

/-- On $v \in S^\perp$, `projPhaseShift S φ` multiplies by $e^{-i\phi}$. -/
theorem projPhaseShift_apply_mem_orthogonal (S : Submodule ℂ H) (φ : ℝ) {v : H} (hv : v ∈ Sᗮ) :
    projPhaseShift S φ v = Complex.exp (-(Complex.I * (φ : ℂ))) • v := by
  have hS : S.starProjection v = 0 := starProjection_eq_zero_of_mem_orthogonal S hv
  have hSo : Sᗮ.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
  simp [projPhaseShift, hS, hSo]

/-- `projPhaseShift S φ` is an isometry (unitary operator on $H$). -/
theorem norm_projPhaseShift (S : Submodule ℂ H) (φ : ℝ) (x : H) :
    ‖projPhaseShift S φ x‖ = ‖x‖ := by
  have h1 : Complex.exp (Complex.I * (φ : ℂ)) • S.starProjection x ∈ S :=
    S.smul_mem _ (Submodule.starProjection_apply_mem S x)
  have h2 : Complex.exp (-(Complex.I * (φ : ℂ))) • Sᗮ.starProjection x ∈ Sᗮ :=
    Sᗮ.smul_mem _ (Submodule.starProjection_apply_mem Sᗮ x)
  have hortho : ⟪Complex.exp (Complex.I * (φ : ℂ)) • S.starProjection x,
      Complex.exp (-(Complex.I * (φ : ℂ))) • Sᗮ.starProjection x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal S _).mp h2 _ h1
  have hnorm_sq : ‖projPhaseShift S φ x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖Complex.exp (Complex.I * (φ : ℂ)) • S.starProjection x +
      Complex.exp (-(Complex.I * (φ : ℂ))) • Sᗮ.starProjection x‖ ^ 2 = ‖x‖ ^ 2
    have hpyth :
        ‖Complex.exp (Complex.I * (φ : ℂ)) • S.starProjection x +
            Complex.exp (-(Complex.I * (φ : ℂ))) • Sᗮ.starProjection x‖ ^ 2 =
          ‖Complex.exp (Complex.I * (φ : ℂ)) • S.starProjection x‖ ^ 2 +
            ‖Complex.exp (-(Complex.I * (φ : ℂ))) • Sᗮ.starProjection x‖ ^ 2 := by
      simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hortho
    rw [hpyth]
    have he1 : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
    have he2 : ‖Complex.exp (-(Complex.I * (φ : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-φ)
    rw [norm_smul, norm_smul, he1, he2, one_mul, one_mul]
    exact (Submodule.norm_sq_eq_add_norm_sq_starProjection x S).symm
  nlinarith [norm_nonneg (projPhaseShift S φ x), norm_nonneg x]

/-- Block encoding predicate (`eq:U_A_Block_Encode`, `eq:U_A_Projectors`):
$U$ is an $(\alpha, S, T)$-block encoding of $A$ iff $\alpha > 0$ and
$\widetilde{\Pi} U \Pi = \alpha^{-1} A$, where $\Pi = P_S$ and $\widetilde{\Pi} = P_T$. -/
def IsBlockEncoding (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) (α : ℝ) (A : H →ₗ[ℂ] H) : Prop :=
  0 < α ∧
    (T.starProjection : H →ₗ[ℂ] H) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ (S.starProjection : H →ₗ[ℂ] H) =
      ((α : ℂ)⁻¹) • A

/-- Characterization of `IsBlockEncoding`. -/
theorem isBlockEncoding_iff (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) (α : ℝ) (A : H →ₗ[ℂ] H) :
    IsBlockEncoding U S T α A ↔
      0 < α ∧
        (T.starProjection : H →ₗ[ℂ] H) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ (S.starProjection : H →ₗ[ℂ] H) =
          ((α : ℂ)⁻¹) • A := Iff.rfl

/-- Helper: adjoint of a `LinearIsometryEquiv` equals its inverse `U.symm`. -/
private theorem adjoint_linearIsometryEquiv (U : H ≃ₗᵢ[ℂ] H) :
    LinearMap.adjoint (U : H →ₗ[ℂ] H) = (U.symm : H →ₗ[ℂ] H) :=
  U.adjoint_toLinearMap_eq_symm

/-- Helper: adjoint of `S.starProjection` as a `LinearMap` is itself. -/
private theorem adjoint_starProjection (S : Submodule ℂ H) :
    LinearMap.adjoint (S.starProjection : H →ₗ[ℂ] H) = (S.starProjection : H →ₗ[ℂ] H) := by
  exact LinearMap.IsSymmetric.adjoint_eq (Submodule.starProjection_isSymmetric (K := S))

/-- Adjoint block encoding (`main.tex:184`): if $U$ block-encodes $A$ with projectors $(S, T)$ and
subnormalization $\alpha$, then $U^\dagger$ block-encodes $A^\dagger$ with projectors $(T, S)$ and
the same subnormalization $\alpha$. -/
theorem IsBlockEncoding.adjoint {U : H ≃ₗᵢ[ℂ] H} {S T : Submodule ℂ H} {α : ℝ} {A : H →ₗ[ℂ] H}
    (h : IsBlockEncoding U S T α A) :
    IsBlockEncoding U.symm T S α (LinearMap.adjoint A) := by
  refine ⟨h.1, ?_⟩
  have hadj := congrArg LinearMap.adjoint h.2
  rw [map_smulₛₗ] at hadj
  simp only [LinearMap.adjoint_comp, adjoint_starProjection, adjoint_linearIsometryEquiv,
    map_inv₀, Complex.conj_ofReal] at hadj
  simpa [LinearMap.comp_assoc] using hadj

/-- Spectral norm bound (`main.tex:174`): if $U$ is an $\alpha$-block encoding of $A$, then
$\|A x\| \le \alpha \|x\|$ for all $x \in H$. -/
theorem IsBlockEncoding.norm_apply_le {U : H ≃ₗᵢ[ℂ] H} {S T : Submodule ℂ H} {α : ℝ}
    {A : H →ₗ[ℂ] H} (h : IsBlockEncoding U S T α A) (x : H) :
    ‖A x‖ ≤ α * ‖x‖ := by
  have heq : T.starProjection (U (S.starProjection x)) = ((α : ℂ)⁻¹) • A x := by
    have := LinearMap.congr_fun h.2 x
    simpa [LinearMap.comp_apply] using this
  have h1 : ‖T.starProjection (U (S.starProjection x))‖ ≤ ‖x‖ := by
    have hT : ‖T.starProjection (U (S.starProjection x))‖ ≤ ‖U (S.starProjection x)‖ := by
      have hsq := Submodule.norm_sq_eq_add_norm_sq_starProjection (U (S.starProjection x)) T
      nlinarith [norm_nonneg (T.starProjection (U (S.starProjection x))),
        norm_nonneg (U (S.starProjection x)),
        sq_nonneg ‖Tᗮ.starProjection (U (S.starProjection x))‖]
    have hU : ‖U (S.starProjection x)‖ = ‖S.starProjection x‖ := U.norm_map _
    have hS : ‖S.starProjection x‖ ≤ ‖x‖ := by
      have hsq := Submodule.norm_sq_eq_add_norm_sq_starProjection x S
      nlinarith [norm_nonneg (S.starProjection x), norm_nonneg x,
        sq_nonneg ‖Sᗮ.starProjection x‖]
    linarith
  rw [heq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.1] at h1
  rwa [inv_mul_le_iff₀ h.1] at h1

/-- Every singular value of the block-encoded operator $B = \widetilde{\Pi} U \Pi = \alpha^{-1} A$
lies in $[0, 1]$ (`main.tex:488`). -/
theorem singularValues_block_mem_Icc (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) (i : ℕ) :
    let B : H →ₗ[ℂ] H :=
      (T.starProjection : H →ₗ[ℂ] H) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ (S.starProjection : H →ₗ[ℂ] H)
    B.singularValues i ∈ Set.Icc (0 : ℝ) 1 := by
  intro B
  refine ⟨LinearMap.singularValues_nonneg B i, ?_⟩
  by_cases hi : i < Module.finrank ℂ H
  · have hnorm : ‖B (B.rightSingularBasis ⟨i, hi⟩)‖ = B.singularValues i :=
      B.norm_apply_rightSingularBasis ⟨i, hi⟩
    have hbe : IsBlockEncoding U S T 1 B := ⟨zero_lt_one, by simp [B]⟩
    have hle := hbe.norm_apply_le (B.rightSingularBasis ⟨i, hi⟩)
    have hunit : ‖B.rightSingularBasis ⟨i, hi⟩‖ = 1 :=
      B.rightSingularBasis.orthonormal.1 ⟨i, hi⟩
    rw [hnorm, hunit, one_mul] at hle
    exact hle
  · have hz : B.singularValues i = 0 :=
      LinearMap.singularValues_of_finrank_le_right B (le_of_not_gt hi)
    rw [hz]; norm_num

/-! ### Alternating QSVT Unitary Sequence (`theorem_qsvt`, `eq:U_phi_QSVT`) -/

/-- Unified alternating QSVT unitary sequence $U_{\vec{\phi}}$ of degree $d \in \mathbb{N}$ for
block-encoding unitary $U$ and projectors $(S, T)$:
- for $d = 0$: $\Pi_{\phi_0}$;
- for even $d + 1$: $\Pi_{\phi_0} U^\dagger U_{(\phi_1, \dots, \phi_{d+1})}$;
- for odd $d + 1$: $\widetilde{\Pi}_{\phi_0} U U_{(\phi_1, \dots, \phi_{d+1})}$.
Matches `eq:U_phi_QSVT` for odd $d$ and the repaired even-$d$ product of Theorem 2. -/
noncomputable def qsvtUnitary (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) :
    {d : ℕ} → (Fin (d + 1) → ℝ) → (H →ₗ[ℂ] H)
  | 0, φ => projPhaseShift S (φ 0)
  | d + 1, φ =>
    if Even (d + 1) then
      projPhaseShift S (φ 0) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ qsvtUnitary U S T (fun i ↦ φ i.succ)
    else
      projPhaseShift T (φ 0) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ qsvtUnitary U S T (fun i ↦ φ i.succ)

/-- Explicit odd-degree product formula matching `eq:U_phi_QSVT` (`main.tex:513`) for $d = 2m + 1$:
$\widetilde{\Pi}_{\phi_0} U \left[\prod_{k=1}^{m} \Pi_{\phi_{2k-1}} U^\dagger
\widetilde{\Pi}_{\phi_{2k}} U\right] \Pi_{\phi_{2m+1}}$. -/
noncomputable def qsvtOddProduct (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) :
    (m : ℕ) → (Fin (2 * m + 2) → ℝ) → (H →ₗ[ℂ] H)
  | 0, φ => projPhaseShift T (φ 0) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ projPhaseShift S (φ 1)
  | m + 1, φ =>
    projPhaseShift T (φ 0) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ
      projPhaseShift S (φ 1) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ
      qsvtOddProduct U S T m (fun i ↦ φ i.succ.succ)

/-- Explicit repaired even-degree product formula matching Theorem 2 (`main.tex:531` with
$k = 0, \dots, m - 1$) for $d = 2m$:
$\left[\prod_{k=0}^{m-1} \Pi_{\phi_{2k}} U^\dagger \widetilde{\Pi}_{\phi_{2k+1}} U\right]
\Pi_{\phi_{2m}}$. -/
noncomputable def qsvtEvenProduct (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) :
    (m : ℕ) → (Fin (2 * m + 1) → ℝ) → (H →ₗ[ℂ] H)
  | 0, φ => projPhaseShift S (φ 0)
  | m + 1, φ =>
    projPhaseShift S (φ 0) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ
      projPhaseShift T (φ 1) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ
      qsvtEvenProduct U S T m (fun i ↦ φ i.succ.succ)

/-- `qsvtOddProduct` coincides identically with `qsvtUnitary` for every odd degree $d = 2m + 1$. -/
theorem qsvtOddProduct_eq_qsvtUnitary (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) (m : ℕ)
    (φ : Fin (2 * m + 2) → ℝ) :
    qsvtOddProduct U S T m φ = qsvtUnitary U S T φ := by
  induction m with
  | zero =>
    simp [qsvtOddProduct, qsvtUnitary]
  | succ m ih =>
    have hodd : ¬ Even (2 * m + 3) := by intro ⟨k, hk⟩; omega
    have heven : Even (2 * m + 2) := ⟨m + 1, by omega⟩
    change projPhaseShift T (φ 0) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ
        projPhaseShift S (φ 1) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ
        qsvtOddProduct U S T m (fun i ↦ φ i.succ.succ) =
      (if Even (2 * m + 3) then
        projPhaseShift S (φ 0) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ qsvtUnitary U S T (fun i ↦ φ i.succ)
      else
        projPhaseShift T (φ 0) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ qsvtUnitary U S T (fun i ↦ φ i.succ))
    simp only [hodd, ↓reduceIte]
    have hinner : qsvtUnitary U S T (fun i ↦ φ i.succ) =
        projPhaseShift S (φ 1) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ
          qsvtUnitary U S T (fun i ↦ φ i.succ.succ) := by
      change (if Even (2 * m + 2) then
          projPhaseShift S (φ 1) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ
            qsvtUnitary U S T (fun i ↦ φ i.succ.succ)
        else
          projPhaseShift T (φ 1) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ
            qsvtUnitary U S T (fun i ↦ φ i.succ.succ)) = _
      simp only [heven, ↓reduceIte]
    rw [hinner, ih (fun i ↦ φ i.succ.succ)]
    rfl

/-- `qsvtEvenProduct` coincides identically with `qsvtUnitary` for every even degree $d = 2m$. -/
theorem qsvtEvenProduct_eq_qsvtUnitary (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) (m : ℕ)
    (φ : Fin (2 * m + 1) → ℝ) :
    qsvtEvenProduct U S T m φ = qsvtUnitary U S T φ := by
  induction m with
  | zero =>
    simp [qsvtEvenProduct, qsvtUnitary]
  | succ m ih =>
    have heven : Even (2 * m + 2) := ⟨m + 1, by omega⟩
    have hodd : ¬ Even (2 * m + 1) := by intro ⟨k, hk⟩; omega
    change projPhaseShift S (φ 0) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ
        projPhaseShift T (φ 1) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ
        qsvtEvenProduct U S T m (fun i ↦ φ i.succ.succ) =
      (if Even (2 * m + 2) then
        projPhaseShift S (φ 0) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ qsvtUnitary U S T (fun i ↦ φ i.succ)
      else
        projPhaseShift T (φ 0) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ qsvtUnitary U S T (fun i ↦ φ i.succ))
    simp only [heven, ↓reduceIte]
    have hinner : qsvtUnitary U S T (fun i ↦ φ i.succ) =
        projPhaseShift T (φ 1) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ
          qsvtUnitary U S T (fun i ↦ φ i.succ.succ) := by
      change (if Even (2 * m + 1) then
          projPhaseShift S (φ 1) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ
            qsvtUnitary U S T (fun i ↦ φ i.succ.succ)
        else
          projPhaseShift T (φ 1) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ
            qsvtUnitary U S T (fun i ↦ φ i.succ.succ)) = _
      simp only [hodd, ↓reduceIte]
    rw [hinner, ih (fun i ↦ φ i.succ.succ)]
    rfl

/-- Every QSVT operator `qsvtUnitary U S T φ` is an isometry (unitary on $H$). -/
theorem norm_qsvtUnitary (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) :
    ∀ {d : ℕ} (φ : Fin (d + 1) → ℝ) (x : H), ‖qsvtUnitary U S T φ x‖ = ‖x‖
  | 0, φ, x => norm_projPhaseShift S (φ 0) x
  | d + 1, φ, x => by
    simp only [qsvtUnitary]
    split_ifs
    · simp only [LinearMap.comp_apply, norm_projPhaseShift]
      change ‖U.symm (qsvtUnitary U S T (fun i ↦ φ i.succ) x)‖ = ‖x‖
      rw [U.symm.norm_map, norm_qsvtUnitary U S T]
    · simp only [LinearMap.comp_apply, norm_projPhaseShift]
      change ‖U (qsvtUnitary U S T (fun i ↦ φ i.succ) x)‖ = ‖x‖
      rw [U.norm_map, norm_qsvtUnitary U S T]

/-! ### 2D Invariant-Subspace Intertwining & Proof of Theorem 2 (`theorem_qsvt`) -/

/-- Action of `qsvtUnitary` on a singular pair $(v, w)$ with $0 < \sigma < 1$. -/
private theorem qsvtUnitary_singular_pair_interior
    (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {v w : H} (hvS : v ∈ S) (hwT : w ∈ T)
    (hUv : T.starProjection (U v) = (σ : ℂ) • w)
    (hUw : S.starProjection (U.symm w) = (σ : ℂ) • v) :
    let s : ℝ := Real.sqrt (1 - σ ^ 2)
    let wPerp : H := ((s : ℂ)⁻¹) • Tᗮ.starProjection (U v)
    let vPerp : H := ((s : ℂ)⁻¹) • Sᗮ.starProjection (U.symm w)
    ∀ {d : ℕ} (φ : Fin (d + 1) → ℝ),
      qsvtUnitary U S T φ v =
        if Even d then
          (qspReflection φ σ 0 0) • v + (qspReflection φ σ 1 0) • vPerp
        else
          (qspReflection φ σ 0 0) • w + (qspReflection φ σ 1 0) • wPerp := by
  intro s wPerp vPerp
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_sq : (s : ℂ) * (s : ℂ) = (1 - (σ : ℂ) ^ 2) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith)]
    push_cast; ring
  have hwPerp_mem : wPerp ∈ Tᗮ := Tᗮ.smul_mem _ (Submodule.starProjection_apply_mem Tᗮ _)
  have hvPerp_mem : vPerp ∈ Sᗮ := Sᗮ.smul_mem _ (Submodule.starProjection_apply_mem Sᗮ _)
  have hUv_eq : U v = (σ : ℂ) • w + (s : ℂ) • wPerp := by
    have hsplit := (Submodule.starProjection_add_starProjection_orthogonal (K := T) (U v)).symm
    rw [hsplit, hUv]
    congr 1
    simp [wPerp, smul_smul, mul_inv_cancel₀ hs_ne]
  have hUw_eq : U.symm w = (σ : ℂ) • v + (s : ℂ) • vPerp := by
    have hsplit :=
      (Submodule.starProjection_add_starProjection_orthogonal (K := S) (U.symm w)).symm
    rw [hsplit, hUw]
    congr 1
    simp [vPerp, smul_smul, mul_inv_cancel₀ hs_ne]
  have hUvPerp_eq : U vPerp = (s : ℂ) • w - (σ : ℂ) • wPerp := by
    have happly := congrArg U hUw_eq
    simp only [LinearIsometryEquiv.apply_symm_apply, map_add, map_smul] at happly
    rw [hUv_eq, smul_add, smul_smul, smul_smul] at happly
    have h1 : (s : ℂ) • U vPerp = (1 - (σ : ℂ) ^ 2) • w - ((σ : ℂ) * (s : ℂ)) • wPerp := by
      have hrearr : (s : ℂ) • U vPerp =
          w - (((σ : ℂ) * (σ : ℂ)) • w + ((σ : ℂ) * (s : ℂ)) • wPerp) :=
        eq_sub_of_add_eq' happly.symm
      rw [hrearr]
      module
    have h2 : (s : ℂ) • U vPerp = (s : ℂ) • ((s : ℂ) • w - (σ : ℂ) • wPerp) := by
      calc (s : ℂ) • U vPerp
          = (1 - (σ : ℂ) ^ 2) • w - ((σ : ℂ) * (s : ℂ)) • wPerp := h1
        _ = ((s : ℂ) * (s : ℂ)) • w - ((s : ℂ) * (σ : ℂ)) • wPerp := by
            rw [← hs_sq, mul_comm (σ : ℂ) (s : ℂ)]
        _ = (s : ℂ) • ((s : ℂ) • w - (σ : ℂ) • wPerp) := by
            rw [smul_sub, mul_smul (s : ℂ) (s : ℂ) w, mul_smul (s : ℂ) (σ : ℂ) wPerp]
    exact smul_right_injective H hs_ne h2
  have hUwPerp_eq : U.symm wPerp = (s : ℂ) • v - (σ : ℂ) • vPerp := by
    have happly := congrArg U.symm hUv_eq
    simp only [LinearIsometryEquiv.symm_apply_apply, map_add, map_smul] at happly
    rw [hUw_eq, smul_add, smul_smul, smul_smul] at happly
    have h1 : (s : ℂ) • U.symm wPerp = (1 - (σ : ℂ) ^ 2) • v - ((σ : ℂ) * (s : ℂ)) • vPerp := by
      have hrearr : (s : ℂ) • U.symm wPerp =
          v - (((σ : ℂ) * (σ : ℂ)) • v + ((σ : ℂ) * (s : ℂ)) • vPerp) :=
        eq_sub_of_add_eq' happly.symm
      rw [hrearr]
      module
    have h2 : (s : ℂ) • U.symm wPerp = (s : ℂ) • ((s : ℂ) • v - (σ : ℂ) • vPerp) := by
      calc (s : ℂ) • U.symm wPerp
          = (1 - (σ : ℂ) ^ 2) • v - ((σ : ℂ) * (s : ℂ)) • vPerp := h1
        _ = ((s : ℂ) * (s : ℂ)) • v - ((s : ℂ) * (σ : ℂ)) • vPerp := by
            rw [← hs_sq, mul_comm (σ : ℂ) (s : ℂ)]
        _ = (s : ℂ) • ((s : ℂ) • v - (σ : ℂ) • vPerp) := by
            rw [smul_sub, mul_smul (s : ℂ) (s : ℂ) v, mul_smul (s : ℂ) (σ : ℂ) vPerp]
    exact smul_right_injective H hs_ne h2
  intro d
  induction d with
  | zero =>
    intro φ
    obtain ⟨h00, h10⟩ := qspReflection_zero_entries φ σ
    simp [qsvtUnitary, h00, h10, projPhaseShift_apply_mem S _ hvS]
  | succ d ih =>
    intro φ
    rw [qspReflection_succ_left φ σ]
    set M := qspReflection (fun i ↦ φ i.succ) σ
    have hstep_entries :
        (rzPhase (φ 0) * signalReflection σ * M) 0 0 =
          Complex.exp (Complex.I * (φ 0 : ℂ)) * ((σ : ℂ) * M 0 0 + (s : ℂ) * M 1 0) ∧
        (rzPhase (φ 0) * signalReflection σ * M) 1 0 =
          Complex.exp (-(Complex.I * (φ 0 : ℂ))) * ((s : ℂ) * M 0 0 - (σ : ℂ) * M 1 0) :=
      rzPhase_mul_signalReflection_mul_col0 (φ 0) σ M
    by_cases hd : Even (d + 1)
    · have hnot : ¬ Even d := by
        obtain ⟨k, hk⟩ := hd
        intro ⟨m, hm⟩; omega
      simp only [qsvtUnitary, hd, ↓reduceIte, LinearMap.comp_apply]
      rw [ih (fun i ↦ φ i.succ)]
      simp only [hnot, ↓reduceIte]
      change projPhaseShift S (φ 0) (U.symm (M 0 0 • w + M 1 0 • wPerp)) = _
      simp only [map_add, map_sub, map_smul, hUw_eq, hUwPerp_eq]
      rw [projPhaseShift_apply_mem S _ hvS, projPhaseShift_apply_mem_orthogonal S _ hvPerp_mem]
      rw [hstep_entries.1, hstep_entries.2]
      module
    · have hev : Even d := by
        rcases Nat.even_or_odd d with h | ⟨k, hk⟩
        · exact h
        · exfalso; exact hd ⟨k + 1, by omega⟩
      simp only [qsvtUnitary, hd, ↓reduceIte, LinearMap.comp_apply]
      rw [ih (fun i ↦ φ i.succ)]
      simp only [hev, ↓reduceIte]
      change projPhaseShift T (φ 0) (U (M 0 0 • v + M 1 0 • vPerp)) = _
      simp only [map_add, map_sub, map_smul, hUv_eq, hUvPerp_eq]
      rw [projPhaseShift_apply_mem T _ hwT, projPhaseShift_apply_mem_orthogonal T _ hwPerp_mem]
      rw [hstep_entries.1, hstep_entries.2]
      module

/-- Action of `qsvtUnitary` on a singular pair $(v, w)$ with $\sigma = 1$. -/
private theorem qsvtUnitary_singular_pair_one
    (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H)
    {v w : H} (hvS : v ∈ S) (hwT : w ∈ T)
    (hUv : U v = w) (hUw : U.symm w = v) :
    ∀ {d : ℕ} (φ : Fin (d + 1) → ℝ),
      qsvtUnitary U S T φ v =
        (qspReflection φ 1 0 0) • (if Even d then v else w) ∧
        qspReflection φ 1 1 0 = 0 := by
  intro d
  induction d with
  | zero =>
    intro φ
    obtain ⟨h00, h10⟩ := qspReflection_zero_entries φ 1
    simp [qsvtUnitary, h00, h10, projPhaseShift_apply_mem S _ hvS]
  | succ d ih =>
    intro φ
    obtain ⟨hih, h10⟩ := ih (fun i ↦ φ i.succ)
    rw [qspReflection_succ_left φ 1]
    set M := qspReflection (fun i ↦ φ i.succ) 1
    obtain ⟨h00', h10''⟩ := rzPhase_mul_signalReflection_mul_col0 (φ 0) 1 M
    have h00 : (rzPhase (φ 0) * signalReflection 1 * M) 0 0 =
        Complex.exp (Complex.I * (φ 0 : ℂ)) * M 0 0 := by
      simpa [h10] using h00'
    have h10' : (rzPhase (φ 0) * signalReflection 1 * M) 1 0 = 0 := by
      simpa [h10] using h10''
    refine ⟨?_, h10'⟩
    rw [h00]
    by_cases hd : Even (d + 1)
    · have hnot : ¬ Even d := by obtain ⟨k, hk⟩ := hd; intro ⟨m, hm⟩; omega
      simp only [qsvtUnitary, hd, ↓reduceIte, LinearMap.comp_apply]
      rw [hih]
      simp only [hnot, ↓reduceIte]
      change projPhaseShift S (φ 0) (U.symm (M 0 0 • w)) = _
      rw [map_smul, hUw, map_smul, projPhaseShift_apply_mem S _ hvS, smul_smul, mul_comm]
    · have hev : Even d := by
        rcases Nat.even_or_odd d with h | ⟨k, hk⟩
        · exact h
        · exfalso; exact hd ⟨k + 1, by omega⟩
      simp only [qsvtUnitary, hd, ↓reduceIte, LinearMap.comp_apply]
      rw [hih]
      simp only [hev, ↓reduceIte]
      change projPhaseShift T (φ 0) (U (M 0 0 • v)) = _
      rw [map_smul, hUv, map_smul, projPhaseShift_apply_mem T _ hwT, smul_smul, mul_comm]

/-- Action of `qsvtUnitary` on a vector $v \in S$ in the kernel of $\widetilde{\Pi} U \Pi$
($\sigma = 0$). -/
private theorem qsvtUnitary_kernel
    (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H)
    {v : H} (hvS : v ∈ S) (hker : T.starProjection (U v) = 0) :
    ∀ {d : ℕ} (φ : Fin (d + 1) → ℝ),
      if Even d then
        qsvtUnitary U S T φ v = (qspReflection φ 0 0 0) • v ∧ qspReflection φ 0 1 0 = 0
      else
        qsvtUnitary U S T φ v = (qspReflection φ 0 1 0) • U v ∧ qspReflection φ 0 0 0 = 0 := by
  have hUv_mem : U v ∈ Tᗮ := mem_orthogonal_of_starProjection_eq_zero T hker
  intro d
  induction d with
  | zero =>
    intro φ
    obtain ⟨h00, h10⟩ := qspReflection_zero_entries φ 0
    simp [qsvtUnitary, h00, h10, projPhaseShift_apply_mem S _ hvS]
  | succ d ih =>
    intro φ
    have hih := ih (fun i ↦ φ i.succ)
    rw [qspReflection_succ_left φ 0]
    set M := qspReflection (fun i ↦ φ i.succ) 0
    obtain ⟨h00', h10'⟩ := rzPhase_mul_signalReflection_mul_col0 (φ 0) 0 M
    have h00 : (rzPhase (φ 0) * signalReflection 0 * M) 0 0 =
        Complex.exp (Complex.I * (φ 0 : ℂ)) * M 1 0 := by
      simpa using h00'
    have h10 : (rzPhase (φ 0) * signalReflection 0 * M) 1 0 =
        Complex.exp (-(Complex.I * (φ 0 : ℂ))) * M 0 0 := by
      simpa using h10'
    by_cases hd : Even (d + 1)
    · have hnot : ¬ Even d := by obtain ⟨k, hk⟩ := hd; intro ⟨m, hm⟩; omega
      simp only [hnot, ↓reduceIte] at hih
      simp only [hd, ↓reduceIte, qsvtUnitary, LinearMap.comp_apply]
      rw [hih.1]
      change projPhaseShift S (φ 0) (U.symm (M 1 0 • U v)) = _ ∧ _
      rw [map_smul, U.symm_apply_apply, map_smul, projPhaseShift_apply_mem S _ hvS,
        smul_smul, h00, h10, hih.2, mul_zero]
      exact ⟨by rw [mul_comm], rfl⟩
    · have hev : Even d := by
        rcases Nat.even_or_odd d with h | ⟨k, hk⟩
        · exact h
        · exfalso; exact hd ⟨k + 1, by omega⟩
      simp only [hev, ↓reduceIte] at hih
      simp only [hd, ↓reduceIte, qsvtUnitary, LinearMap.comp_apply]
      rw [hih.1]
      change projPhaseShift T (φ 0) (U (M 0 0 • v)) = _ ∧ _
      rw [map_smul, map_smul, projPhaseShift_apply_mem_orthogonal T _ hUv_mem,
        smul_smul, h00, h10, hih.2, mul_zero]
      exact ⟨by rw [mul_comm], rfl⟩

/-- Canonical left singular vector associated to index `i` of `B.rightSingularBasis`:
$w_i = \sigma_i^{-1} B v_i$ when $\sigma_i > 0$, and $0$ when $\sigma_i = 0$. -/
noncomputable def leftSingularVec (B : H →ₗ[ℂ] H) (i : Fin (Module.finrank ℂ H)) : H :=
  if B.singularValues i = 0 then 0
  else ((B.singularValues i : ℝ) : ℂ)⁻¹ • B (B.rightSingularBasis i)

/-- The nonzero left singular vectors `leftSingularVec B i` are orthonormal. -/
theorem inner_leftSingularVec (B : H →ₗ[ℂ] H) (i j : Fin (Module.finrank ℂ H)) :
    ⟪leftSingularVec B i, leftSingularVec B j⟫_ℂ =
      if B.singularValues i = 0 then 0 else if i = j then 1 else 0 := by
  by_cases hi : B.singularValues i = 0
  · simp [leftSingularVec, hi]
  · by_cases hj : B.singularValues j = 0
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [leftSingularVec, hi, hj, hij]
    · simp only [leftSingularVec, hi, hj, ↓reduceIte]
      rw [inner_smul_left, inner_smul_right, B.inner_apply_rightSingularBasis i]
      simp only [map_inv₀, Complex.conj_ofReal]
      have hortho : ⟪B.rightSingularBasis i, B.rightSingularBasis j⟫_ℂ = if i = j then 1 else 0 :=
        by
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, B.rightSingularBasis.orthonormal.1 i]
            norm_num
          · simp only [hij, ↓reduceIte, B.rightSingularBasis.orthonormal.2 hij]
      rw [hortho]
      have hsi : ((B.singularValues i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one]
        field_simp [hsi]
        push_cast
        rfl
      · simp [hij]

/-- Singular value decomposition identity (`eq:A_svd`) using `rightSingularBasis` and
`leftSingularVec`: $B x = \sum_i \sigma_i \langle v_i, x \rangle w_i$. -/
theorem svd_apply (B : H →ₗ[ℂ] H) (x : H) :
    B x = ∑ i : Fin (Module.finrank ℂ H),
      (B.singularValues i : ℂ) • ⟪B.rightSingularBasis i, x⟫_ℂ • leftSingularVec B i := by
  have hx : x = ∑ i : Fin (Module.finrank ℂ H),
      ⟪B.rightSingularBasis i, x⟫_ℂ • B.rightSingularBasis i :=
    (B.rightSingularBasis.sum_repr' x).symm
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  by_cases hi : B.singularValues i = 0
  · have hzero : B (B.rightSingularBasis i) = 0 :=
      B.apply_rightSingularBasis_eq_zero_iff.mpr hi
    simp [hi, hzero]
  · simp only [leftSingularVec, hi, ↓reduceIte]
    have hsi : ((B.singularValues i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
    rw [smul_smul, smul_smul, mul_comm (B.singularValues i : ℂ), mul_assoc,
      mul_inv_cancel₀ hsi, mul_one]

/-- Key structural lemma: for $B = \widetilde{\Pi} U \Pi$ and any index $i$ with $\sigma_i > 0$,
$v_i \in S$, $w_i \in T$, $\widetilde{\Pi} U v_i = \sigma_i w_i$, and
$\Pi U^\dagger w_i = \sigma_i v_i$. -/
private theorem block_singular_pair_props (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H)
    {B : H →ₗ[ℂ] H}
    (hB : B = (T.starProjection : H →ₗ[ℂ] H) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ (S.starProjection : H →ₗ[ℂ] H))
    (i : Fin (Module.finrank ℂ H)) (hpos : 0 < B.singularValues i) :
    B.rightSingularBasis i ∈ S ∧ leftSingularVec B i ∈ T ∧
      T.starProjection (U (B.rightSingularBasis i)) =
        (B.singularValues i : ℂ) • leftSingularVec B i ∧
      S.starProjection (U.symm (leftSingularVec B i)) =
        (B.singularValues i : ℂ) • B.rightSingularBasis i := by
  have hσne : B.singularValues i ≠ 0 := hpos.ne'
  have hσc : (B.singularValues i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσne
  have hσ2ne : ((B.singularValues i ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hσne)
  have hBadj : LinearMap.adjoint B =
      (S.starProjection : H →ₗ[ℂ] H) ∘ₗ (U.symm : H →ₗ[ℂ] H) ∘ₗ
        (T.starProjection : H →ₗ[ℂ] H) := by
    rw [hB]
    simp only [LinearMap.adjoint_comp, adjoint_starProjection, adjoint_linearIsometryEquiv,
      LinearMap.comp_assoc]
  have heig : (LinearMap.adjoint B) (B (B.rightSingularBasis i)) =
      ((B.singularValues i ^ 2 : ℝ) : ℂ) • B.rightSingularBasis i :=
    B.adjoint_comp_self_rightSingularBasis i
  have hvS : B.rightSingularBasis i ∈ S := by
    have hv_eq : B.rightSingularBasis i =
        ((B.singularValues i ^ 2 : ℝ) : ℂ)⁻¹ • (LinearMap.adjoint B) (B (B.rightSingularBasis i)) :=
      by rw [heig, smul_smul, inv_mul_cancel₀ hσ2ne, one_smul]
    rw [hv_eq, hBadj]
    exact S.smul_mem _ (Submodule.starProjection_apply_mem S _)
  have hw_eq : leftSingularVec B i =
      ((B.singularValues i : ℝ) : ℂ)⁻¹ • B (B.rightSingularBasis i) := by
    simp [leftSingularVec, hσne]
  have hwT : leftSingularVec B i ∈ T := by
    rw [hw_eq, hB]
    exact T.smul_mem _ (Submodule.starProjection_apply_mem T _)
  have hBv : T.starProjection (U (B.rightSingularBasis i)) = B (B.rightSingularBasis i) := by
    have h1 := LinearMap.congr_fun hB (B.rightSingularBasis i)
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff.mpr hvS] at h1
    exact h1.symm
  have hUv : T.starProjection (U (B.rightSingularBasis i)) =
      (B.singularValues i : ℂ) • leftSingularVec B i := by
    rw [hBv, hw_eq, smul_smul, mul_inv_cancel₀ hσc, one_smul]
  have hUw : S.starProjection (U.symm (leftSingularVec B i)) =
      (B.singularValues i : ℂ) • B.rightSingularBasis i := by
    have hBadjw : S.starProjection (U.symm (leftSingularVec B i)) =
        LinearMap.adjoint B (leftSingularVec B i) := by
      rw [hBadj]
      simp [Submodule.starProjection_eq_self_iff.mpr hwT]
    rw [hBadjw, hw_eq, map_smul, heig, smul_smul]
    congr 1
    push_cast; field_simp [hσc]
  exact ⟨hvS, hwT, hUv, hUw⟩

/-- **Theorem 2 (`theorem_qsvt`, odd $d$, `eq:U_phi_QSVT`)**:
For any block-encoding unitary $U$ with projectors $(S, T)$, embedded operator
$B = \widetilde{\Pi} U \Pi$, odd degree $d$, and reflection-convention phase sequence
$\vec{\phi} \in \mathbb{R}^{d+1}$, there is an odd polynomial $P \in \mathbb{C}[X]$ of degree
$\le d$ (the $(0, 0)$ entry of `qspReflection φ`) such that
$\widetilde{\Pi} U_{\vec{\phi}} \Pi x = \sum_i P(\sigma_i) \langle v_i, x \rangle w_i$
for every $x \in H$. -/
theorem theorem_qsvt_odd (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) {d : ℕ} (hd : Odd d)
    (φ : Fin (d + 1) → ℝ) :
    let B : H →ₗ[ℂ] H :=
      (T.starProjection : H →ₗ[ℂ] H) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ (S.starProjection : H →ₗ[ℂ] H)
    ∃ P : ℂ[X], P.natDegree ≤ d ∧ HasParity d P ∧
      (∀ a ∈ Set.Icc (-1 : ℝ) 1, qspReflection φ a 0 0 = P.eval (a : ℂ)) ∧
      ∀ x : H,
        T.starProjection (qsvtUnitary U S T φ (S.starProjection x)) =
          ∑ i : Fin (Module.finrank ℂ H),
            P.eval (B.singularValues i : ℂ) •
              ⟪B.rightSingularBasis i, x⟫_ℂ • leftSingularVec B i := by
  intro B
  obtain ⟨P, hPdeg, hPpar, hPval⟩ := qspReflection_exists_topLeft_poly φ
  refine ⟨P, hPdeg, hPpar, hPval, fun x ↦ ?_⟩
  have hnotEven : ¬ Even d := Nat.not_even_iff_odd.mpr hd
  have hP0 : P.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    apply hPpar.coeff_eq_zero
    obtain ⟨m, rfl⟩ := hd; omega
  have hx : S.starProjection x = ∑ i : Fin (Module.finrank ℂ H),
      ⟪B.rightSingularBasis i, x⟫_ℂ • S.starProjection (B.rightSingularBasis i) := by
    have hrepr := (B.rightSingularBasis.sum_repr' x).symm
    conv_lhs => rw [hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  set σ := B.singularValues i
  set v := B.rightSingularBasis i
  set w := leftSingularVec B i
  have hσ_mem : σ ∈ Set.Icc (0 : ℝ) 1 := singularValues_block_mem_Icc U S T i
  have hσ_Icc : σ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hσ_mem.1], hσ_mem.2⟩
  rcases eq_or_lt_of_le hσ_mem.1 with hσ0 | hσ_pos
  · have hBvi : B v = 0 := B.apply_rightSingularBasis_eq_zero_iff.mpr hσ0.symm
    have hker : T.starProjection (U (S.starProjection v)) = 0 := by
      simpa [B] using hBvi
    have hact := qsvtUnitary_kernel U S T (Submodule.starProjection_apply_mem S v) hker φ
    simp only [hnotEven, ↓reduceIte] at hact
    rw [hact.1, map_smul, hker, smul_zero, smul_zero]
    simp [← hσ0, hP0]
  · obtain ⟨hvS, hwT, hUv, hUw⟩ := block_singular_pair_props U S T rfl i hσ_pos
    change v ∈ S at hvS
    change w ∈ T at hwT
    change T.starProjection (U v) = (σ : ℂ) • w at hUv
    change S.starProjection (U.symm w) = (σ : ℂ) • v at hUw
    rw [Submodule.starProjection_eq_self_iff.mpr hvS]
    rcases eq_or_lt_of_le hσ_mem.2 with hσ1 | hσ_lt1
    · have hUv1 : U v = w := by
        have hnorm_v : ‖v‖ = 1 := B.rightSingularBasis.orthonormal.1 i
        have hnorm_w : ‖w‖ = 1 := by
          have h1 : ⟪w, w⟫_ℂ = 1 := by
            have := inner_leftSingularVec B i i
            change ⟪w, w⟫_ℂ = if σ = 0 then 0 else if i = i then 1 else 0 at this
            simpa [hσ_pos.ne'] using this
          have hsq : ‖w‖ ^ 2 = 1 := by
            have := congrArg (RCLike.re (K := ℂ)) h1
            rw [inner_self_eq_norm_sq] at this
            simpa using this
          nlinarith [norm_nonneg w]
        have hperp : ‖Tᗮ.starProjection (U v)‖ = 0 := by
          have hsq := Submodule.norm_sq_eq_add_norm_sq_starProjection (U v) T
          rw [U.norm_map, hnorm_v, hUv, hσ1, Complex.ofReal_one, one_smul, hnorm_w] at hsq
          nlinarith [norm_nonneg (Tᗮ.starProjection (U v))]
        have hsplit :=
          (Submodule.starProjection_add_starProjection_orthogonal (K := T) (U v)).symm
        rw [hsplit, hUv, hσ1, Complex.ofReal_one, one_smul, norm_eq_zero.mp hperp, add_zero]
      have hUw1 : U.symm w = v := by rw [← hUv1, U.symm_apply_apply]
      have hact := (qsvtUnitary_singular_pair_one U S T hvS hwT hUv1 hUw1 φ).1
      simp only [hnotEven, ↓reduceIte] at hact
      rw [hact, map_smul, Submodule.starProjection_eq_self_iff.mpr hwT, hPval 1 (by norm_num),
        ← hσ1, smul_smul, mul_comm, ← smul_smul]
    · have hact := qsvtUnitary_singular_pair_interior U S T hσ_pos hσ_lt1 hvS hwT hUv hUw φ
      simp only [hnotEven, ↓reduceIte] at hact
      rw [hact, map_add, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr hwT]
      have hperp0 : T.starProjection (Tᗮ.starProjection (U v)) = 0 :=
        starProjection_eq_zero_of_mem_orthogonal T (Submodule.starProjection_apply_mem Tᗮ _)
      simp only [map_smul, hperp0, smul_zero, add_zero, hPval σ hσ_Icc]
      rw [smul_smul, mul_comm, ← smul_smul]

/-- **Theorem 2 (`theorem_qsvt`, repaired even $d$, `main.tex:531` & `535`)**:
For any block-encoding unitary $U$ with projectors $(S, T)$, embedded operator
$B = \widetilde{\Pi} U \Pi$, even degree $d$, and reflection-convention phase sequence
$\vec{\phi} \in \mathbb{R}^{d+1}$, there is an even polynomial $P \in \mathbb{C}[X]$ of degree
$\le d$ such that the **right-singular-space** block $\Pi U_{\vec{\phi}} \Pi$ (not
$\widetilde{\Pi} U_{\vec{\phi}} \Pi$) satisfies
$\Pi U_{\vec{\phi}} \Pi x = \sum_i P(\sigma_i) \langle v_i, x \rangle \Pi v_i$ for all $x \in H$
(with $\Pi v_i = v_i$ whenever $\sigma_i > 0$). -/
theorem theorem_qsvt_even (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) {d : ℕ} (hd : Even d)
    (φ : Fin (d + 1) → ℝ) :
    let B : H →ₗ[ℂ] H :=
      (T.starProjection : H →ₗ[ℂ] H) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ (S.starProjection : H →ₗ[ℂ] H)
    ∃ P : ℂ[X], P.natDegree ≤ d ∧ HasParity d P ∧
      (∀ a ∈ Set.Icc (-1 : ℝ) 1, qspReflection φ a 0 0 = P.eval (a : ℂ)) ∧
      ∀ x : H,
        S.starProjection (qsvtUnitary U S T φ (S.starProjection x)) =
          ∑ i : Fin (Module.finrank ℂ H),
            P.eval (B.singularValues i : ℂ) •
              ⟪B.rightSingularBasis i, x⟫_ℂ • S.starProjection (B.rightSingularBasis i) := by
  intro B
  obtain ⟨P, hPdeg, hPpar, hPval⟩ := qspReflection_exists_topLeft_poly φ
  refine ⟨P, hPdeg, hPpar, hPval, fun x ↦ ?_⟩
  have hx : S.starProjection x = ∑ i : Fin (Module.finrank ℂ H),
      ⟪B.rightSingularBasis i, x⟫_ℂ • S.starProjection (B.rightSingularBasis i) := by
    have hrepr := (B.rightSingularBasis.sum_repr' x).symm
    conv_lhs => rw [hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  set σ := B.singularValues i
  set v := B.rightSingularBasis i
  set w := leftSingularVec B i
  have hσ_mem : σ ∈ Set.Icc (0 : ℝ) 1 := singularValues_block_mem_Icc U S T i
  have hσ_Icc : σ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hσ_mem.1], hσ_mem.2⟩
  rcases eq_or_lt_of_le hσ_mem.1 with hσ0 | hσ_pos
  · have hBvi : B v = 0 := B.apply_rightSingularBasis_eq_zero_iff.mpr hσ0.symm
    have hker : T.starProjection (U (S.starProjection v)) = 0 := by
      simpa [B] using hBvi
    have hact := qsvtUnitary_kernel U S T (Submodule.starProjection_apply_mem S v) hker φ
    simp only [hd, ↓reduceIte] at hact
    rw [hact.1, map_smul,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S v),
      hPval 0 (by norm_num), ← hσ0, smul_smul, mul_comm, ← smul_smul]
  · obtain ⟨hvS, hwT, hUv, hUw⟩ := block_singular_pair_props U S T rfl i hσ_pos
    change v ∈ S at hvS
    change w ∈ T at hwT
    change T.starProjection (U v) = (σ : ℂ) • w at hUv
    change S.starProjection (U.symm w) = (σ : ℂ) • v at hUw
    rw [Submodule.starProjection_eq_self_iff.mpr hvS]
    rcases eq_or_lt_of_le hσ_mem.2 with hσ1 | hσ_lt1
    · have hUv1 : U v = w := by
        have hnorm_v : ‖v‖ = 1 := B.rightSingularBasis.orthonormal.1 i
        have hnorm_w : ‖w‖ = 1 := by
          have h1 : ⟪w, w⟫_ℂ = 1 := by
            have := inner_leftSingularVec B i i
            change ⟪w, w⟫_ℂ = if σ = 0 then 0 else if i = i then 1 else 0 at this
            simpa [hσ_pos.ne'] using this
          have hsq : ‖w‖ ^ 2 = 1 := by
            have := congrArg (RCLike.re (K := ℂ)) h1
            rw [inner_self_eq_norm_sq] at this
            simpa using this
          nlinarith [norm_nonneg w]
        have hperp : ‖Tᗮ.starProjection (U v)‖ = 0 := by
          have hsq := Submodule.norm_sq_eq_add_norm_sq_starProjection (U v) T
          rw [U.norm_map, hnorm_v, hUv, hσ1, Complex.ofReal_one, one_smul, hnorm_w] at hsq
          nlinarith [norm_nonneg (Tᗮ.starProjection (U v))]
        have hsplit :=
          (Submodule.starProjection_add_starProjection_orthogonal (K := T) (U v)).symm
        rw [hsplit, hUv, hσ1, Complex.ofReal_one, one_smul, norm_eq_zero.mp hperp, add_zero]
      have hUw1 : U.symm w = v := by rw [← hUv1, U.symm_apply_apply]
      have hact := (qsvtUnitary_singular_pair_one U S T hvS hwT hUv1 hUw1 φ).1
      simp only [hd, ↓reduceIte] at hact
      rw [hact, map_smul, Submodule.starProjection_eq_self_iff.mpr hvS, hPval 1 (by norm_num),
        ← hσ1, smul_smul, mul_comm, ← smul_smul]
    · have hact := qsvtUnitary_singular_pair_interior U S T hσ_pos hσ_lt1 hvS hwT hUv hUw φ
      simp only [hd, ↓reduceIte] at hact
      rw [hact, map_add, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr hvS]
      have hperp0 : S.starProjection (Sᗮ.starProjection (U.symm w)) = 0 :=
        starProjection_eq_zero_of_mem_orthogonal S (Submodule.starProjection_apply_mem Sᗮ _)
      simp only [map_smul, hperp0, smul_zero, add_zero, hPval σ hσ_Icc]
      rw [smul_smul, mul_comm, ← smul_smul]

/-! ### Source Note #2 Disproofs: Even-$d$ Theorem 2 (`main.tex:531` & `535`) -/

/-- Disproof of the literal product limits in `main.tex:531`: for every even $d = 2m$, the
inclusive product $\prod_{k = 0}^{d/2} \Pi_{\phi_{2k}} U^\dagger \widetilde{\Pi}_{\phi_{2k+1}} U$
contains $d/2 + 1$ factors (applying $d + 2$ unitaries rather than $d$) and accesses phase index
$2(d/2) + 1 = d + 1$, which is out of bounds for $\vec{\phi} \in \mathbb{R}^{d+1}$. -/
theorem qsvt_even_literal_index_overflow (m : ℕ) :
    let d := 2 * m
    (Finset.Icc 0 (d / 2)).card = m + 1 ∧
    2 * (Finset.Icc 0 (d / 2)).card = d + 2 ∧
    ¬ (2 * (d / 2) + 1 < d + 1) := by
  intro d
  have hdiv : d / 2 = m := by omega
  rw [hdiv, Nat.card_Icc]
  omega

/-- Disproof of the literal row-projector label $\widetilde{\Pi}$ in `main.tex:535` for even $d$:
with $H = \mathbb{C}^2$, $U = X$ (coordinate swap), $S = \mathrm{span}\{e_0\}$,
$T = \mathrm{span}\{e_1\}$, $d = 0$, and $\phi_0 = 0$ (so $\mathrm{Poly}(x) = 1$, $U_{\vec{\phi}}
= I$), we have $\widetilde{\Pi} U \Pi = |e_1\rangle\langle e_0|$ (singular value $\sigma = 1$),
and $\mathrm{Poly}_{(\mathrm{SV})}(B)(e_0) = e_0 \ne 0$, yet
$\widetilde{\Pi} U_{\vec{\phi}} \Pi e_0 = 0 \ne e_0$, whereas the repaired projection satisfies
$\Pi U_{\vec{\phi}} \Pi e_0 = e_0$. -/
theorem qsvt_even_literal_row_projector_counterexample :
    ∃ (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
      (S T : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (φ : Fin 1 → ℝ) (v : EuclideanSpace ℂ (Fin 2)),
      v ∈ S ∧ ‖v‖ = 1 ∧
      T.starProjection (U (S.starProjection v)) ≠ 0 ∧
      T.starProjection (qsvtUnitary U S T φ (S.starProjection v)) ≠ v ∧
      S.starProjection (qsvtUnitary U S T φ (S.starProjection v)) = v := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e 0}
  let T : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e 1}
  let φ : Fin 1 → ℝ := fun _ ↦ 0
  have hvS : e 0 ∈ S := Submodule.subset_span (Set.mem_singleton _)
  have hvTperp : e 0 ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [inner_smul_left]
    have h01 : ⟪e 1, e 0⟫_ℂ = 0 := e.orthonormal.2 (by decide)
    simp [h01]
  have hUe0 : U (e 0) = e 1 := by
    ext i
    fin_cases i <;> simp [U, e, EuclideanSpace.basisFun_apply]
  have he1T : e 1 ∈ T := Submodule.subset_span (Set.mem_singleton _)
  have he1_ne : e 1 ≠ 0 := by
    intro h
    have hnorm := e.orthonormal.1 1
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have he0_ne : e 0 ≠ 0 := by
    intro h
    have hnorm := e.orthonormal.1 0
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨U, S, T, φ, e 0, hvS, e.orthonormal.1 0, ?_, ?_, ?_⟩
  · rw [Submodule.starProjection_eq_self_iff.mpr hvS, hUe0,
      Submodule.starProjection_eq_self_iff.mpr he1T]
    exact he1_ne
  · rw [Submodule.starProjection_eq_self_iff.mpr hvS]
    simp only [qsvtUnitary, φ, projPhaseShift_apply_mem S _ hvS, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_smul]
    rw [starProjection_eq_zero_of_mem_orthogonal _ hvTperp]
    exact he0_ne.symm
  · rw [Submodule.starProjection_eq_self_iff.mpr hvS]
    simp only [qsvtUnitary, φ, projPhaseShift_apply_mem S _ hvS, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_smul]
    exact Submodule.starProjection_eq_self_iff.mpr hvS

/-! ### Real-Part LCU QSVT & Matrix Inversion Error Bound (`sec:matrix_inversion_by_qsvt`) -/

/-- Real-part LCU QSVT operator $\frac{1}{2}(U_{\vec{\phi}} + U_{-\vec{\phi}})$ matching the
$|\mathrm{QSP}\rangle$ ancilla post-selection circuit in `fig:2_QSVT`. -/
noncomputable def qsvtRealPart (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H)
    {d : ℕ} (φ : Fin (d + 1) → ℝ) : H →ₗ[ℂ] H :=
  (1 / 2 : ℂ) • (qsvtUnitary U S T φ + qsvtUnitary U S T (-φ))

/-- Real odd polynomial realization by `qsvtRealPart`: for any real odd polynomial `Poly` of
degree $\le d$ with $|\mathrm{Poly}(a)| \le 1$ on $[-1, 1]$, there is a phase sequence
$\vec{\phi} \in \mathbb{R}^{d+1}$ whose LCU QSVT block implements
$\sum_i \mathrm{Poly}(\sigma_i) \langle v_i, x \rangle w_i$. -/
theorem exists_qsvtRealPart_odd (d : ℕ) (hd : Odd d) (Poly : ℝ[X])
    (hdeg : Poly.natDegree ≤ d) (hpar : HasParity d Poly)
    (hbdd : ∀ a ∈ Set.Icc (-1 : ℝ) 1, |Poly.eval a| ≤ 1) :
    ∃ φ : Fin (d + 1) → ℝ,
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) (x : H),
        let B : H →ₗ[ℂ] H :=
          (T.starProjection : H →ₗ[ℂ] H) ∘ₗ (U : H →ₗ[ℂ] H) ∘ₗ (S.starProjection : H →ₗ[ℂ] H)
        T.starProjection (qsvtRealPart U S T φ (S.starProjection x)) =
          ∑ i : Fin (Module.finrank ℂ H),
            ((Poly.eval (B.singularValues i) : ℝ) : ℂ) •
              ⟪B.rightSingularBasis i, x⟫_ℂ • leftSingularVec B i := by
  obtain ⟨φ, hφ⟩ := exists_qspReflection_realPart_eq d Poly hdeg hpar hbdd
  refine ⟨φ, fun U S T x ↦ ?_⟩
  intro B
  obtain ⟨P1, _, _, hP1val, hP1⟩ := theorem_qsvt_odd U S T hd φ
  obtain ⟨P2, _, _, hP2val, hP2⟩ := theorem_qsvt_odd U S T hd (-φ)
  have hlin : T.starProjection (qsvtRealPart U S T φ (S.starProjection x)) =
      (1 / 2 : ℂ) • (T.starProjection (qsvtUnitary U S T φ (S.starProjection x)) +
        T.starProjection (qsvtUnitary U S T (-φ) (S.starProjection x))) := by
    simp [qsvtRealPart]
  rw [hlin, hP1 x, hP2 x, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hσ_mem : B.singularValues i ∈ Set.Icc (0 : ℝ) 1 := singularValues_block_mem_Icc U S T i
  have hσ_Icc : B.singularValues i ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hσ_mem.1], hσ_mem.2⟩
  have hcomb : (1 / 2 : ℂ) * (P1.eval (B.singularValues i : ℂ) +
      P2.eval (B.singularValues i : ℂ)) = ((Poly.eval (B.singularValues i) : ℝ) : ℂ) := by
    rw [← hP1val _ hσ_Icc, ← hP2val _ hσ_Icc, ← hφ _ hσ_Icc]
  rw [← add_smul, smul_smul, hcomb]

/-- Pseudoinverse formula for a block-encoded operator $B = \alpha^{-1} A$ in terms of the SVD of
$B^\dagger$: $A^+ y = \alpha^{-1} \sum_{\sigma_i > 0} \sigma_i^{-1} \langle v_i(B^\dagger), y
\rangle w_i(B^\dagger)$ (matching `main.tex:182`--`186`). -/
private theorem moorePenroseInverse_eq_sum_adjoint_svd {α : ℝ} (hα : 0 < α) (A : H →ₗ[ℂ] H)
    (y : H) :
    let B : H →ₗ[ℂ] H := ((α : ℂ)⁻¹) • A
    let Bd : H →ₗ[ℂ] H := LinearMap.adjoint B
    A.moorePenroseInverse y =
      ((α : ℂ)⁻¹) • ∑ i : Fin (Module.finrank ℂ H),
        (if Bd.singularValues i = 0 then (0 : ℂ) else ((Bd.singularValues i : ℝ) : ℂ)⁻¹) •
          ⟪Bd.rightSingularBasis i, y⟫_ℂ • leftSingularVec Bd i := by
  intro B Bd
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hMP_scale : A.moorePenroseInverse = ((α : ℂ)⁻¹) • B.moorePenroseInverse := by
    have hMP_B := LinearMap.isMoorePenroseInverse_moorePenroseInverse (A := B)
    have hMP_A : LinearMap.IsMoorePenroseInverse A (((α : ℂ)⁻¹) • B.moorePenroseInverse) := by
      have hA_eq : A = (α : ℂ) • B := by simp [B, smul_smul, mul_inv_cancel₀ hαc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · conv_lhs => rw [hA_eq]
        simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
        rw [show (α : ℂ) * (α : ℂ)⁻¹ * (α : ℂ) = (α : ℂ) by field_simp [hαc],
          hMP_B.comp_comp_self, hA_eq]
      · conv_lhs => rw [hA_eq]
        simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
        rw [show (α : ℂ)⁻¹ * (α : ℂ) * (α : ℂ)⁻¹ = (α : ℂ)⁻¹ by field_simp [hαc],
          hMP_B.comp_comp_self']
      · rw [hA_eq]
        simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
        rw [inv_mul_cancel₀ hαc, one_smul]
        exact hMP_B.isSymmetric_comp
      · rw [hA_eq]
        simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
        rw [mul_inv_cancel₀ hαc, one_smul]
        exact hMP_B.isSymmetric_comp'
    exact LinearMap.IsMoorePenroseInverse.unique
      (LinearMap.isMoorePenroseInverse_moorePenroseInverse (A := A)) hMP_A
  -- Express `B.moorePenroseInverse` using `Bd = B.adjoint` via `moorePenroseInverse_adjoint`.
  have hBd_adj : LinearMap.adjoint Bd = B := LinearMap.adjoint_adjoint B
  have hB_mp : B.moorePenroseInverse = LinearMap.adjoint Bd.moorePenroseInverse := by
    rw [← LinearMap.moorePenroseInverse_adjoint, hBd_adj]
  -- Define the explicit SVD operator `M` and check `M = B.moorePenroseInverse` via inner products.
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let M : H →ₗ[ℂ] H :=
    ∑ i : Fin (Module.finrank ℂ H),
      (if Bd.singularValues i = 0 then (0 : ℂ) else ((Bd.singularValues i : ℝ) : ℂ)⁻¹) •
        (LinearMap.toSpanSingleton ℂ H (leftSingularVec Bd i)).comp
          (InnerProductSpace.toDual ℂ H (Bd.rightSingularBasis i)).toLinearMap
  have hM_apply : ∀ z : H,
      M z = ∑ i : Fin (Module.finrank ℂ H),
        (if Bd.singularValues i = 0 then (0 : ℂ) else ((Bd.singularValues i : ℝ) : ℂ)⁻¹) •
          ⟪Bd.rightSingularBasis i, z⟫_ℂ • leftSingularVec Bd i := by
    intro z
    simp only [M, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : Bd.singularValues i = 0
    · simp [hi]
    · simp [hi]
  suffices hM_eq : B.moorePenroseInverse = M by
    rw [hMP_scale, hM_eq, LinearMap.smul_apply, hM_apply]
  rw [hB_mp]
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  rw [hM_apply, LinearMap.moorePenroseInverse_apply, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : Bd.singularValues i = 0
  · simp [hi, Bd.apply_rightSingularBasis_eq_zero_iff.mpr hi]
  · simp only [hi, ↓reduceIte, leftSingularVec]
    have hsi : ((Bd.singularValues i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
    rw [inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [map_inv₀, Complex.conj_ofReal, inner_conj_symm]
    push_cast
    field_simp [hsi]
    exact (mul_comm _ _).trans (mul_assoc _ _ _).symm

/-- General QSVT matrix-inversion spectral error bound for ANY real odd polynomial `Poly`
approximating $\beta / x$ on $[1/\kappa, 1]$ up to error $2\beta\epsilon$
(`sec:matrix_inversion_by_qsvt`, `eq:LSE`). -/
theorem qsvt_inversion_error_of_poly {κ ε β : ℝ} {d : ℕ} (hd : Odd d) (hε : 0 ≤ ε)
    (Poly : ℝ[X]) (hdeg : Poly.natDegree ≤ d) (hpar : HasParity d Poly)
    (hbdd : ∀ a ∈ Set.Icc (-1 : ℝ) 1, |Poly.eval a| ≤ 1)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / κ ≤ |x| → |β⁻¹ * Poly.eval x - 1 / x| ≤ 2 * ε) :
    ∃ φ : Fin (d + 1) → ℝ,
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        {α : ℝ} (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) (A : H →ₗ[ℂ] H),
        IsBlockEncoding U S T α A →
        (∀ i : ℕ, 0 < (((α : ℂ)⁻¹) • A).singularValues i →
          1 / κ ≤ (((α : ℂ)⁻¹) • A).singularValues i) →
        ∀ b : H,
          ‖((α * β : ℝ) : ℂ)⁻¹ •
              S.starProjection (qsvtRealPart U.symm T S φ (T.starProjection b)) -
            A.moorePenroseInverse b‖ ≤ (2 * ε / α) * ‖b‖ := by
  obtain ⟨φ, hφ⟩ := exists_qsvtRealPart_odd d hd Poly hdeg hpar hbdd
  refine ⟨φ, fun {H'} _ _ _ {α} U S T A hBE hcond b ↦ ?_⟩
  have hα : 0 < α := hBE.1
  let B : H' →ₗ[ℂ] H' := ((α : ℂ)⁻¹) • A
  let Bd : H' →ₗ[ℂ] H' := LinearMap.adjoint B
  have hBE_adj : IsBlockEncoding U.symm T S α (LinearMap.adjoint A) := hBE.adjoint
  have hBd_eq : (S.starProjection : H' →ₗ[ℂ] H') ∘ₗ (U.symm : H' →ₗ[ℂ] H') ∘ₗ
      (T.starProjection : H' →ₗ[ℂ] H') = Bd := by
    rw [hBE_adj.2]
    simp only [Bd, B, map_smulₛₗ, map_inv₀, Complex.conj_ofReal]
  have hqsvt := hφ U.symm T S b
  rw [hBd_eq] at hqsvt
  have hMP := moorePenroseInverse_eq_sum_adjoint_svd hα A b
  change A.moorePenroseInverse b =
    ((α : ℂ)⁻¹) • ∑ i : Fin (Module.finrank ℂ H'),
      (if Bd.singularValues i = 0 then (0 : ℂ) else ((Bd.singularValues i : ℝ) : ℂ)⁻¹) •
        ⟪Bd.rightSingularBasis i, b⟫_ℂ • leftSingularVec Bd i at hMP
  have hP0 : Poly.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    apply hpar.coeff_eq_zero
    obtain ⟨m, rfl⟩ := hd; omega
  have hdiff :
      ((α * β : ℝ) : ℂ)⁻¹ •
          S.starProjection (qsvtRealPart U.symm T S φ (T.starProjection b)) -
        A.moorePenroseInverse b =
      ((α : ℂ)⁻¹) • ∑ i : Fin (Module.finrank ℂ H'),
        (((if Bd.singularValues i = 0 then (0 : ℝ)
            else β⁻¹ * Poly.eval (Bd.singularValues i) - 1 / Bd.singularValues i : ℝ) : ℂ) *
          ⟪Bd.rightSingularBasis i, b⟫_ℂ) • leftSingularVec Bd i := by
    rw [hqsvt, hMP]
    have hsplit_inv : ((α * β : ℝ) : ℂ)⁻¹ = ((α : ℂ)⁻¹) * ((β : ℂ)⁻¹) := by
      push_cast; rw [mul_inv]
    rw [hsplit_inv, ← smul_smul, ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : Bd.singularValues i = 0
    · simp [hi, hP0]
    · simp only [hi, ↓reduceIte]
      rw [smul_smul, smul_smul, smul_smul, ← sub_smul]
      congr 1
      push_cast; ring
  rw [hdiff, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
  -- Compute the squared norm of the orthogonal sum via `inner_leftSingularVec`.
  set c : Fin (Module.finrank ℂ H') → ℂ := fun i ↦
    ((if Bd.singularValues i = 0 then (0 : ℝ)
      else β⁻¹ * Poly.eval (Bd.singularValues i) - 1 / Bd.singularValues i : ℝ) : ℂ) *
      ⟪Bd.rightSingularBasis i, b⟫_ℂ
  have hsum_norm_sq :
      ‖∑ i : Fin (Module.finrank ℂ H'), c i • leftSingularVec Bd i‖ ^ 2 ≤
        (2 * ε) ^ 2 * ‖b‖ ^ 2 := by
    have hre : ‖∑ i : Fin (Module.finrank ℂ H'), c i • leftSingularVec Bd i‖ ^ 2 =
        ∑ i : Fin (Module.finrank ℂ H'),
          if Bd.singularValues i = 0 then 0 else ‖c i‖ ^ 2 := by
      have hinner : ⟪∑ i : Fin (Module.finrank ℂ H'), c i • leftSingularVec Bd i,
          ∑ j : Fin (Module.finrank ℂ H'), c j • leftSingularVec Bd j⟫_ℂ =
          ∑ i : Fin (Module.finrank ℂ H'),
            if Bd.singularValues i = 0 then (0 : ℂ) else (‖c i‖ ^ 2 : ℂ) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        have hterm : ∀ j : Fin (Module.finrank ℂ H'),
            ⟪c i • leftSingularVec Bd i, c j • leftSingularVec Bd j⟫_ℂ =
              if Bd.singularValues i = 0 then 0
              else if i = j then (‖c i‖ ^ 2 : ℂ) else 0 := by
          intro j
          rw [inner_smul_left, inner_smul_right, inner_leftSingularVec]
          by_cases hi : Bd.singularValues i = 0
          · simp [hi]
          · by_cases hij : i = j
            · subst hij
              simp only [hi, ↓reduceIte, mul_one]
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              push_cast; rfl
            · simp [hi, hij]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
        by_cases hi : Bd.singularValues i = 0
        · simp [hi]
        · simp [hi]
      have h1 := congrArg (RCLike.re (K := ℂ)) hinner
      rw [inner_self_eq_norm_sq] at h1
      simpa only [RCLike.re_eq_complex_re, Complex.re_sum, apply_ite Complex.re, Complex.zero_re,
        ← Complex.ofReal_pow, Complex.ofReal_re] using h1
    have hparseval : ∑ i : Fin (Module.finrank ℂ H'), ‖⟪Bd.rightSingularBasis i, b⟫_ℂ‖ ^ 2 =
        ‖b‖ ^ 2 := Bd.rightSingularBasis.sum_sq_norm_inner_right b
    rw [hre, ← hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : Bd.singularValues i = 0
    · simp only [hi, ↓reduceIte]; positivity
    · simp only [hi, ↓reduceIte, c, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hσ_mem : Bd.singularValues i ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hBd_eq]
        exact singularValues_block_mem_Icc U.symm T S i
      have hσ_pos : 0 < Bd.singularValues i := lt_of_le_of_ne hσ_mem.1 (Ne.symm hi)
      have hσ_ge : 1 / κ ≤ |Bd.singularValues i| := by
        rw [abs_of_pos hσ_pos]
        have heq_sv : Bd.singularValues i = B.singularValues i :=
          congrArg (fun f : ℕ →₀ ℝ ↦ f i) (LinearMap.singularValues_adjoint B)
        rw [heq_sv]
        exact hcond i (heq_sv ▸ hσ_pos)
      have hσ_Icc : Bd.singularValues i ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hσ_mem.1], hσ_mem.2⟩
      have herr := happrox (Bd.singularValues i) hσ_Icc hσ_ge
      have hsq : |β⁻¹ * Poly.eval (Bd.singularValues i) - 1 / Bd.singularValues i| ^ 2 ≤
          2 ^ 2 * ε ^ 2 := by
        rw [← mul_pow]
        nlinarith [abs_nonneg (β⁻¹ * Poly.eval (Bd.singularValues i) - 1 / Bd.singularValues i)]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsum_norm : ‖∑ i : Fin (Module.finrank ℂ H'), c i • leftSingularVec Bd i‖ ≤ 2 * ε * ‖b‖ := by
    have hnonneg : 0 ≤ 2 * ε * ‖b‖ := mul_nonneg (mul_nonneg (by norm_num) hε) (norm_nonneg b)
    nlinarith [norm_nonneg (∑ i : Fin (Module.finrank ℂ H'), c i • leftSingularVec Bd i), hnonneg]
  calc α⁻¹ * ‖∑ i : Fin (Module.finrank ℂ H'), c i • leftSingularVec Bd i‖
      ≤ α⁻¹ * (2 * ε * ‖b‖) := mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hα.le)
    _ = (2 * ε / α) * ‖b‖ := by ring

/-- **End-to-end Section 3 QSVT Matrix Inversion Error Bound (`sec:matrix_inversion_by_qsvt`,
`eq:LSE`)**:
Given $\kappa \ge 1$ and $\epsilon > 0$, setting $b = \mathrm{invParamB}\;\kappa\;\epsilon$,
$d = \mathrm{invParamD}\;\kappa\;\epsilon$, and $\beta = \mathrm{invPolyScale}\;b\;d > 0$,
there exists a single reflection-convention QSP phase sequence $\vec{\phi} \in \mathbb{R}^{2d+2}$
such that for **every** finite-dimensional Hilbert space $H$, **every** $(\alpha, S, T)$-block
encoding $U$ of $A : H \to_\mathbb{C} H$ whose nonzero singular values of $A/\alpha$ satisfy
$\sigma_i \ge 1/\kappa$, and **every** right-hand side $\vec{b} \in H$:
$$\left\| \frac{1}{\alpha \beta} \Pi \, \mathrm{QSVT}_{\mathrm{Re}}(U^\dagger) \, \widetilde{\Pi}
\vec{b} - A^+ \vec{b} \right\| \le \frac{2\epsilon}{\alpha} \|\vec{b}\|.$$
For $\vec{b} \ne 0$, setting $|b\rangle = \|\vec{b}\|^{-1} \vec{b}$, the left-hand approximation
equals $\left(\frac{\|\vec{b}\|}{\alpha\beta}\right) \Pi \, \mathrm{QSVT}_{\mathrm{Re}}(U^\dagger)
\, \widetilde{\Pi} |b\rangle$, matching `eq:LSE` (`main.tex:192`). -/
theorem qsvt_matrix_inversion_error {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) :
    let b := invParamB κ ε
    let d := invParamD κ ε
    let β := invPolyScale b d
    0 < β ∧
    ∃ φ : Fin (2 * d + 2) → ℝ,
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        {α : ℝ} (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) (A : H →ₗ[ℂ] H),
        IsBlockEncoding U S T α A →
        (∀ i : ℕ, 0 < (((α : ℂ)⁻¹) • A).singularValues i →
          1 / κ ≤ (((α : ℂ)⁻¹) • A).singularValues i) →
        ∀ rhs : H,
          ‖((α * β : ℝ) : ℂ)⁻¹ •
              S.starProjection (qsvtRealPart U.symm T S φ (T.starProjection rhs)) -
            A.moorePenroseInverse rhs‖ ≤ (2 * ε / α) * ‖rhs‖ := by
  intro b d β
  have hb1 : 1 ≤ b := one_le_invParamB κ ε
  have hb : κ ^ 2 * Real.log (κ / ε) ≤ (b : ℝ) := le_invParamB κ ε
  have hd : Real.sqrt ((b : ℝ) * Real.log (4 * (b : ℝ) / ε)) ≤ (d : ℝ) := le_invParamD κ ε
  have hβ : 0 < β := invPolyScale_pos b d
  let Poly : ℝ[X] := C β * invChebyshevPoly b d
  have hdeg : Poly.natDegree ≤ 2 * d + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_invChebyshevPoly_le b d)
  have hpar : HasParity (2 * d + 1) Poly :=
    hasParity_C_mul _ (hasParity_invChebyshevPoly b d)
  have hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Poly.eval x| ≤ 1 :=
    fun x hx ↦ abs_eval_rescaled_invChebyshevPoly_le_one b d hx
  have happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / κ ≤ |x| → |β⁻¹ * Poly.eval x - 1 / x| ≤ 2 * ε := by
    intro x hx hxκ
    have hev : Poly.eval x = β * (invChebyshevPoly b d).eval x := by simp [Poly]
    rw [hev, inv_mul_cancel_left₀ hβ.ne']
    exact invChebyshevPoly_approx_inv hκ hε hb1 hb hd hx hxκ
  refine ⟨hβ, ?_⟩
  obtain ⟨φ, hφ⟩ := qsvt_inversion_error_of_poly ⟨d, rfl⟩ hε.le Poly hdeg hpar hbdd happrox
  exact ⟨φ, fun U S T A hBE hcond rhs ↦ hφ U S T A hBE hcond rhs⟩

/-- **Normalized state form of `eq:LSE` (`main.tex:192`)**: for $\vec{b} \ne 0$ and
$|b\rangle = \|\vec{b}\|^{-1} \vec{b}$,
$\left(\frac{\|\vec{b}\|}{\alpha \beta}\right) \Pi \mathrm{QSVT}_{\mathrm{Re}}(U^\dagger)
\widetilde{\Pi} |b\rangle = (\alpha \beta)^{-1} \Pi \mathrm{QSVT}_{\mathrm{Re}}(U^\dagger)
\widetilde{\Pi} \vec{b}$. -/
theorem qsvt_normalized_state_rescaling (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H)
    {d : ℕ} (φ : Fin (d + 1) → ℝ) (α β : ℝ) {rhs : H} (hrhs : rhs ≠ 0) :
    let bState : H := ((‖rhs‖ : ℝ) : ℂ)⁻¹ • rhs
    ((‖rhs‖ / (α * β) : ℝ) : ℂ) •
      S.starProjection (qsvtRealPart U.symm T S φ (T.starProjection bState)) =
    ((α * β : ℝ) : ℂ)⁻¹ •
      S.starProjection (qsvtRealPart U.symm T S φ (T.starProjection rhs)) := by
  intro bState
  have hnorm_ne : ((‖rhs‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hrhs)
  simp only [bState, map_smul, smul_smul]
  congr 1
  push_cast
  field_simp [hnorm_ne]

/-- **Section 5 Phase Reusability (`main.tex:353`)**:
If a QSVT phase sequence $\vec{\phi}$ achieves inversion accuracy $2\epsilon / \alpha$ for all
block-encoded operators with nonzero singular values $\ge 1/\kappa_1$, then the **exact same**
phase sequence $\vec{\phi}$ achieves the same accuracy for every operator whose nonzero singular
values are $\ge 1/\kappa_2$ whenever $1 \le \kappa_2 \le \kappa_1$. -/
theorem qsvt_phase_reusability {κ₁ κ₂ ε α β : ℝ} {d : ℕ} (hκ₂ : 1 ≤ κ₂) (hκ : κ₂ ≤ κ₁)
    (φ : Fin (d + 1) → ℝ)
    (hvalid : ∀ (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) (A : H →ₗ[ℂ] H),
      IsBlockEncoding U S T α A →
      (∀ i : ℕ, 0 < (((α : ℂ)⁻¹) • A).singularValues i →
        1 / κ₁ ≤ (((α : ℂ)⁻¹) • A).singularValues i) →
      ∀ rhs : H,
        ‖((α * β : ℝ) : ℂ)⁻¹ •
            S.starProjection (qsvtRealPart U.symm T S φ (T.starProjection rhs)) -
          A.moorePenroseInverse rhs‖ ≤ (2 * ε / α) * ‖rhs‖)
    (U : H ≃ₗᵢ[ℂ] H) (S T : Submodule ℂ H) (A : H →ₗ[ℂ] H) (hBE : IsBlockEncoding U S T α A)
    (hcond₂ : ∀ i : ℕ, 0 < (((α : ℂ)⁻¹) • A).singularValues i →
      1 / κ₂ ≤ (((α : ℂ)⁻¹) • A).singularValues i)
    (rhs : H) :
    ‖((α * β : ℝ) : ℂ)⁻¹ •
        S.starProjection (qsvtRealPart U.symm T S φ (T.starProjection rhs)) -
      A.moorePenroseInverse rhs‖ ≤ (2 * ε / α) * ‖rhs‖ := by
  refine hvalid U S T A hBE (fun i hi ↦ ?_) rhs
  have h1 : 1 / κ₁ ≤ 1 / κ₂ := one_div_le_one_div_of_le (by linarith) hκ
  exact h1.trans (hcond₂ i hi)

/-! ### Block-Diagonal Isolation (`main.tex:198`--`201`) -/

/-- Block-diagonal isolation for pseudoinverses (`main.tex:198`--`201`):
if $A : H \to_\mathbb{C} H$ leaves an orthogonal decomposition $H = K \oplus K^\perp$ invariant
(corresponding to $B_2 = 0, B_3 = 0$), then $A^+$ leaves $K$ invariant and its restriction to $K$
equals the Moore–Penrose pseudoinverse of $A|_K$. -/
theorem blockDiag_moorePenroseInverse_eq {K : Submodule ℂ H} {A : H →ₗ[ℂ] H}
    (hK : ∀ x ∈ K, A x ∈ K) (hKo : ∀ x ∈ Kᗮ, A x ∈ Kᗮ) (x : K) :
    A.moorePenroseInverse (x : H) = (((A.restrict hK).moorePenroseInverse x : K) : H) := by
  let A₁ : K →ₗ[ℂ] K := A.restrict hK
  let A₄ : Kᗮ →ₗ[ℂ] Kᗮ := A.restrict hKo
  let B₁ : K →ₗ[ℂ] K := A₁.moorePenroseInverse
  let B₄ : Kᗮ →ₗ[ℂ] Kᗮ := A₄.moorePenroseInverse
  let hMP₁ := LinearMap.isMoorePenroseInverse_moorePenroseInverse (A := A₁)
  let hMP₄ := LinearMap.isMoorePenroseInverse_moorePenroseInverse (A := A₄)
  let p₁ : H →ₗ[ℂ] K := (K.orthogonalProjectionOnto : H →ₗ[ℂ] K)
  let p₄ : H →ₗ[ℂ] Kᗮ := (Kᗮ.orthogonalProjectionOnto : H →ₗ[ℂ] Kᗮ)
  let B' : H →ₗ[ℂ] H := K.subtype ∘ₗ B₁ ∘ₗ p₁ + Kᗮ.subtype ∘ₗ B₄ ∘ₗ p₄
  have hp₁_coe : ∀ u : H, ((p₁ u : K) : H) = K.starProjection u := fun u ↦
    Submodule.coe_orthogonalProjectionOnto_apply K u
  have hp₄_coe : ∀ u : H, ((p₄ u : Kᗮ) : H) = Kᗮ.starProjection u := fun u ↦
    Submodule.coe_orthogonalProjectionOnto_apply Kᗮ u
  have hp₁_mem : ∀ u : K, p₁ (u : H) = u := fun u ↦ by
    apply Subtype.ext; rw [hp₁_coe]; exact Submodule.starProjection_eq_self_iff.mpr u.2
  have hp₄_mem : ∀ u : Kᗮ, p₄ (u : H) = u := fun u ↦ by
    apply Subtype.ext; rw [hp₄_coe]; exact Submodule.starProjection_eq_self_iff.mpr u.2
  have hp₁_perp : ∀ u : Kᗮ, p₁ (u : H) = 0 := fun u ↦ by
    apply Subtype.ext; rw [hp₁_coe]; exact starProjection_eq_zero_of_mem_orthogonal _ u.2
  have hp₄_perp : ∀ u : K, p₄ (u : H) = 0 := fun u ↦ by
    apply Subtype.ext; rw [hp₄_coe]; exact Submodule.starProjection_orthogonal_apply_eq_zero u.2
  have hA_split : ∀ u : H, A u = ((A₁ (p₁ u) : K) : H) + ((A₄ (p₄ u) : Kᗮ) : H) := fun u ↦ by
    have h := (Submodule.starProjection_add_starProjection_orthogonal (K := K) u).symm
    conv_lhs => rw [h]
    rw [map_add, ← hp₁_coe, ← hp₄_coe]; rfl
  have hB'_apply : ∀ u : H, B' u = ((B₁ (p₁ u) : K) : H) + ((B₄ (p₄ u) : Kᗮ) : H) :=
    fun _ ↦ rfl
  have hAB'_apply : ∀ u : H, A (B' u) = ((A₁ (B₁ (p₁ u)) : K) : H) + ((A₄ (B₄ (p₄ u)) : Kᗮ) : H) :=
    fun u ↦ by rw [hB'_apply, map_add]; rfl
  have hB'A_apply : ∀ u : H, B' (A u) = ((B₁ (A₁ (p₁ u)) : K) : H) + ((B₄ (A₄ (p₄ u)) : Kᗮ) : H) :=
    fun u ↦ by
      rw [hA_split, hB'_apply]
      simp only [map_add, hp₁_mem, hp₁_perp, hp₄_perp, hp₄_mem, add_zero, zero_add]
  have hinner_split : ∀ (u₁ v₁ : K) (u₄ v₄ : Kᗮ),
      ⟪(u₁ : H) + (u₄ : H), (v₁ : H) + (v₄ : H)⟫_ℂ = ⟪u₁, v₁⟫_ℂ + ⟪u₄, v₄⟫_ℂ := by
    intro u₁ v₁ u₄ v₄
    have h14 : ⟪(u₁ : H), (v₄ : H)⟫_ℂ = 0 := (Submodule.mem_orthogonal K _).mp v₄.2 _ u₁.2
    have h41 : ⟪(u₄ : H), (v₁ : H)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal K _).mp u₄.2 _ v₁.2, map_zero]
    rw [inner_add_left, inner_add_right, inner_add_right, h14, h41, add_zero, zero_add]
    rfl
  have hMP' : LinearMap.IsMoorePenroseInverse A B' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext u
      simp only [LinearMap.comp_apply, hB'A_apply, map_add]
      change ((A₁ (B₁ (A₁ (p₁ u))) : K) : H) + ((A₄ (B₄ (A₄ (p₄ u))) : Kᗮ) : H) = A u
      rw [hMP₁.apply_apply_apply, hMP₄.apply_apply_apply, ← hA_split]
    · ext u
      change B' (A (B' u)) = B' u
      rw [hAB'_apply, hB'_apply]
      simp only [map_add, hp₁_mem, hp₁_perp, hp₄_perp, hp₄_mem, add_zero, zero_add]
      rw [hMP₁.apply_apply_apply', hMP₄.apply_apply_apply']
      exact (hB'_apply u).symm
    · intro u v
      simp only [LinearMap.comp_apply, hAB'_apply]
      have hv := (Submodule.starProjection_add_starProjection_orthogonal (K := K) v).symm
      have hu := (Submodule.starProjection_add_starProjection_orthogonal (K := K) u).symm
      conv_lhs => rw [hv, ← hp₁_coe, ← hp₄_coe]
      conv_rhs => rw [hu, ← hp₁_coe, ← hp₄_coe]
      rw [hinner_split, hinner_split]
      exact congrArg₂ (· + ·) (hMP₁.isSymmetric_comp (p₁ u) (p₁ v))
        (hMP₄.isSymmetric_comp (p₄ u) (p₄ v))
    · intro u v
      simp only [LinearMap.comp_apply, hB'A_apply]
      have hv := (Submodule.starProjection_add_starProjection_orthogonal (K := K) v).symm
      have hu := (Submodule.starProjection_add_starProjection_orthogonal (K := K) u).symm
      conv_lhs => rw [hv, ← hp₁_coe, ← hp₄_coe]
      conv_rhs => rw [hu, ← hp₁_coe, ← hp₄_coe]
      rw [hinner_split, hinner_split]
      exact congrArg₂ (· + ·) (hMP₁.isSymmetric_comp' (p₁ u) (p₁ v))
        (hMP₄.isSymmetric_comp' (p₄ u) (p₄ v))
  have heq : B' = A.moorePenroseInverse :=
    LinearMap.IsMoorePenroseInverse.unique hMP'
      (LinearMap.isMoorePenroseInverse_moorePenroseInverse (A := A))
  rw [← heq, hB'_apply, hp₁_mem, hp₄_perp, map_zero, Submodule.coe_zero, add_zero]

/-- Corollary of `blockDiag_moorePenroseInverse_eq`: $A^+$ maps $K$ into $K$. -/
theorem blockDiag_moorePenroseInverse_invariant {K : Submodule ℂ H} {A : H →ₗ[ℂ] H}
    (hK : ∀ x ∈ K, A x ∈ K) (hKo : ∀ x ∈ Kᗮ, A x ∈ Kᗮ) {x : H} (hx : x ∈ K) :
    A.moorePenroseInverse x ∈ K := by
  have h := blockDiag_moorePenroseInverse_eq hK hKo ⟨x, hx⟩
  rw [h]
  exact Submodule.coe_mem _

/-- Joint non-vacuity witness for `IsBlockEncoding`, `theorem_qsvt_odd`, and
`qsvt_matrix_inversion_error`: embeds the diagonal matrix $\mathrm{diag}(1, 1/2)$ on the top
2-dimensional subspace of $\mathbb{C}^4$ into an explicit $4 \times 4$ unitary dilation $U$,
verifying `IsBlockEncoding U S S 1 A`, condition number bound $\sigma_i \ge 1/4$, and the full
QSVT matrix-inversion error bound at $\kappa = 4, \epsilon = 1/10$. -/
theorem qsvt_nonvacuity_witness :
    let b := invParamB 4 (1 / 10)
    let d := invParamD 4 (1 / 10)
    let β := invPolyScale b d
    ∃ (U : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4))
      (S : Submodule ℂ (EuclideanSpace ℂ (Fin 4)))
      (A : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4))
      (φ : Fin (2 * d + 2) → ℝ),
      IsBlockEncoding U S S 1 A ∧
      A (EuclideanSpace.basisFun (Fin 4) ℂ 1) =
        ((1 / 2 : ℝ) : ℂ) • EuclideanSpace.basisFun (Fin 4) ℂ 1 ∧
      ∀ rhs : EuclideanSpace ℂ (Fin 4),
        ‖((1 * β : ℝ) : ℂ)⁻¹ •
            S.starProjection (qsvtRealPart U.symm S S φ (S.starProjection rhs)) -
          A.moorePenroseInverse rhs‖ ≤ (2 * (1 / 10 : ℝ) / 1) * ‖rhs‖ := by
  intro b d β
  let e := EuclideanSpace.basisFun (Fin 4) ℂ
  let s : ℝ := Real.sqrt (3 / 4)
  have hs_sq : s ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)
  -- Explicit unitary dilation `U`: fixes `e 0`, negates `e 2`, acts as `R(1/2)` on `(e 1, e 3)`.
  let Ulin : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, (1 / 2 : ℂ) * v 1 + (s : ℂ) * v 3,
          -v 2, (s : ℂ) * v 1 - (1 / 2 : ℂ) * v 3]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp [PiLp.smul_apply] <;> ring }
  have hU_inv : Ulin ∘ₗ Ulin = LinearMap.id := by
    ext v i
    have hsc : (s : ℂ) * (s : ℂ) = (3 / 4 : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hs_sq]; push_cast; ring
    fin_cases i <;> simp [Ulin]
    · linear_combination (v 1) * hsc
    · linear_combination (v 3) * hsc
  have hU_norm : ∀ v : EuclideanSpace ℂ (Fin 4), ‖Ulin v‖ = ‖v‖ := by
    intro v
    have hsq : ‖Ulin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_four, Ulin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_neg]
      have h13 : ‖(1 / 2 : ℂ) * v 1 + (s : ℂ) * v 3‖ ^ 2 +
          ‖(s : ℂ) * v 1 - (1 / 2 : ℂ) * v 3‖ ^ 2 = ‖v 1‖ ^ 2 + ‖v 3‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
        have him : ((1 / 2 : ℂ)).im = 0 := by norm_num
        rw [hre, him]
        nlinarith [hs_sq]
      linarith
    nlinarith [norm_nonneg (Ulin v), norm_nonneg v]
  let Uequiv : EuclideanSpace ℂ (Fin 4) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
    LinearEquiv.ofLinearMap Ulin Ulin hU_inv hU_inv
  let U : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4) :=
    { toLinearEquiv := Uequiv
      norm_map' := hU_norm }
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := Submodule.span ℂ {e 0, e 1}
  let A : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
    (S.starProjection : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) ∘ₗ
      (U : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) ∘ₗ
      (S.starProjection : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4))
  have hBE : IsBlockEncoding U S S 1 A := ⟨zero_lt_one, by simp [A]⟩
  have he0S : e 0 ∈ S := Submodule.subset_span (by simp)
  have he1S : e 1 ∈ S := Submodule.subset_span (by simp)
  have he2S : e 2 ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨c₀, c₁, rfl⟩ := hu
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      e.orthonormal.2 (by decide : (0 : Fin 4) ≠ 2),
      e.orthonormal.2 (by decide : (1 : Fin 4) ≠ 2)]
    simp
  have he3S : e 3 ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨c₀, c₁, rfl⟩ := hu
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      e.orthonormal.2 (by decide : (0 : Fin 4) ≠ 3),
      e.orthonormal.2 (by decide : (1 : Fin 4) ≠ 3)]
    simp
  have hAe0 : A (e 0) = e 0 := by
    have hUe0 : U (e 0) = e 0 := by
      ext i; fin_cases i <;> simp [U, Uequiv, Ulin, e, EuclideanSpace.basisFun_apply]
    simp [A, Submodule.starProjection_eq_self_iff.mpr he0S, hUe0]
  have hAe1 : A (e 1) = ((1 / 2 : ℝ) : ℂ) • e 1 := by
    have hUe1 : U (e 1) = (1 / 2 : ℂ) • e 1 + (s : ℂ) • e 3 := by
      ext i; fin_cases i <;> simp [U, Uequiv, Ulin, e, EuclideanSpace.basisFun_apply]
    change S.starProjection (U (S.starProjection (e 1))) = ((1 / 2 : ℝ) : ℂ) • e 1
    rw [Submodule.starProjection_eq_self_iff.mpr he1S, hUe1, map_add, map_smul, map_smul,
      Submodule.starProjection_eq_self_iff.mpr he1S,
      starProjection_eq_zero_of_mem_orthogonal S he3S, smul_zero, add_zero]
    push_cast; rfl
  have hAe2 : A (e 2) = 0 := by
    simp [A, starProjection_eq_zero_of_mem_orthogonal _ he2S]
  have hAe3 : A (e 3) = 0 := by
    simp [A, starProjection_eq_zero_of_mem_orthogonal _ he3S]
  have hAdA : ∀ k : Fin 4, (LinearMap.adjoint A ∘ₗ A) (e k) =
      ((![(1 : ℝ), 1 / 4, 0, 0] k : ℝ) : ℂ) • e k := by
    have hA_symm : LinearMap.adjoint A = A := by
      have hU_symm : U.symm = U := by ext v; rfl
      simp only [A, LinearMap.adjoint_comp, adjoint_starProjection, adjoint_linearIsometryEquiv,
        hU_symm, LinearMap.comp_assoc]
    intro k
    fin_cases k
    · simp [hA_symm, hAe0]
    · rw [LinearMap.comp_apply, hA_symm]
      change A (A (e 1)) = ((1 / 4 : ℝ) : ℂ) • e 1
      rw [hAe1, map_smul, hAe1, smul_smul]
      push_cast; norm_num
    · simp [hA_symm, hAe2]
    · simp [hA_symm, hAe3]
  have hμ_anti : Antitone (![(1 : ℝ), 1 / 4, 0, 0] : Fin 4 → ℝ) := by
    intro i j hij
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      rcases i with ⟨v, hv⟩; interval_cases v <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
      rcases j with ⟨v, hv⟩; interval_cases v <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first | (exfalso; revert hij; decide) | norm_num
  have hcond : ∀ i : ℕ, 0 < (((1 : ℝ) : ℂ)⁻¹ • A).singularValues i →
      1 / 4 ≤ (((1 : ℝ) : ℂ)⁻¹ • A).singularValues i := by
    intro i hi
    have hA1 : (((1 : ℝ) : ℂ)⁻¹ • A) = A := by simp
    rw [hA1] at hi ⊢
    by_cases hlt : i < 4
    · have hnonneg : 0 ≤ A.singularValues i := LinearMap.singularValues_nonneg A i
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi' with rfl | rfl | rfl | rfl
      · have hsq := A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti hAdA 0
        change A.singularValues 0 ^ 2 = (1 : ℝ) at hsq
        nlinarith
      · have hsq := A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti hAdA 1
        change A.singularValues 1 ^ 2 = (1 / 4 : ℝ) at hsq
        nlinarith
      · have hsq := A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti hAdA 2
        change A.singularValues 2 ^ 2 = (0 : ℝ) at hsq
        nlinarith
      · have hsq := A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti hAdA 3
        change A.singularValues 3 ^ 2 = (0 : ℝ) at hsq
        nlinarith
    · have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 4 := by simp
      have hz := LinearMap.singularValues_of_finrank_le_right A (by omega : _ ≤ i)
      linarith
  obtain ⟨_, φ, hφ⟩ := qsvt_matrix_inversion_error (by norm_num : (1 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨U, S, A, φ, hBE, hAe1, fun rhs ↦ hφ U S S A hBE hcond rhs⟩

end Papers.arxiv_2510_06837
