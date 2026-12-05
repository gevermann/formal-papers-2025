module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin K. Edmondson, "Quantum Resource
   Complementarity in Finite-Dimensional Systems", arXiv:2506.11741 (v1),
   https://arxiv.org/abs/2506.11741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11741.Tradeoff

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Information Resource Space Geometry, Tightness, and Boundary Saturation

This module formalizes the geometric structure, extremal-corner tightness, compactness, convexity
properties, singlet-fraction monogamy bounds, and exact boundary-saturation characterization of the
quantum information resource space from Justin K. Edmondson's *Quantum Resource Complementarity in
Finite-Dimensional Systems* (`arXiv:2506.11741v1`) under standard Lean axioms.

## Main declarations

- `resourceProfile` and `resourceNorm`: the operational information resource profile
  `ρ ↦ (q₁(ρ_AB), q₂(ρ_AC), q₃(ρ_A, H))` (Eq. `\eqref{InfoExtraction}`) and squared Euclidean
  resource norm `ℐ(H, ρ) = q₁² + q₂² + q₃²` (Eq. `\eqref{InfoResourceFCN}`), with unit-cube bounds
  `resourceProfile_mem_unitCube`, continuity `continuousOn_resourceProfile`, general upper bound
  `resourceNorm_le_three`, vanishing on the maximally mixed state `resourceNorm_inv_card_smul_one`,
  three-qubit QIRC bound `resourceNorm_le_one`, and local-unitary conservation
  `resourceNorm_conj_localUnitA_of_commute`.
- `achievableResourceSet`, `qircBoundingRegion`, `isCompact_setOf_isDensityMatrix`,
  `isCompact_achievableResourceSet`, `convexOn_resourceNorm`, `convex_qircBoundingRegion`,
  `resourceProfile_mem_qircBoundingRegion`, and `achievableResourceSet_subset_qircBoundingRegion`:
  compactness of the achievable resource set `Q`, convexity of `resourceNorm H` on tripartite
  density matrices, convexity of the bounding positive-octant unit ball `B³ ∩ [0, 1]³` (Theorem
  `\ref{T1}`, Figure `\ref{FIGInfoRegion}`, and Corollary `\ref{C2}`), and inclusion of the
  three-qubit achievable set inside `qircBoundingRegion`.
- `qirc_tight_tele`, `qirc_tight_clone`, `qirc_tight_werner_clone`, `qirc_tight_coherence`, and
  `exists_ketVec_qirc_tight_coherence`: exact corner saturation at `(1, 0, 0)`, `(0, 1, 0)`, and
  `(0, 0, 1)` together with continuous Werner-state convergence to `(0, 1, 0)` (Corollary
  `\ref{C1}`).
- `maxSingletFraction_add_le_three_halves`, `two_mul_maxSingletFraction_add_le`,
  `q1TeleAdvantage_add_q2CloneAdvantage_le_one`, and `resourceNorm_eq_one_iff_axis_corner`:
  sharp three-qubit singlet-fraction monogamy bounds `f_max(ρ_AB) + f_max(ρ_AC) ≤ 3 / 2` and
  `2 f_max(ρ_AB) + f_max(ρ_AC) ≤ 12 / 5`, linear advantage bound `q₁(ρ_AB) + q₂(ρ_AC) ≤ 1`, and
  complete characterization of boundary saturation `ℐ(H, ρ) = 1 ↔ (q₁, q₂, q₃) ∈ {(1,0,0),
  (0,1,0), (0,0,1)}` (Principle `\ref{P1}`, item 1, and resolving the boundary question discussed
  in Section 4).

## Source correspondence

Corresponds to `QRC_Finite_Dimensional_Case.tex`:
- Section 2 (`\label{S2}`, Eq. `\eqref{InfoExtraction}`): `resourceProfile`,
  `resourceProfile_mem_unitCube`, and `continuousOn_resourceProfile`.
- Section 3 (`\label{S3}`, Theorem `\ref{T1}`, Figure `\ref{FIGInfoRegion}`): `qircBoundingRegion`,
  `resourceProfile_mem_qircBoundingRegion`, and `achievableResourceSet_subset_qircBoundingRegion`.
- Section 4 (`\label{S4}`, Corollaries `\ref{C1}`, `\ref{C2}`): `qirc_tight_tele`,
  `qirc_tight_clone`, `qirc_tight_werner_clone`, `qirc_tight_coherence`,
  `exists_ketVec_qirc_tight_coherence`, `achievableResourceSet`, `isCompact_achievableResourceSet`,
  `convexOn_resourceNorm`, `convex_qircBoundingRegion`, and `resourceNorm_eq_one_iff_axis_corner`.
- Section 5 (`\label{S5}`, Eq. `\eqref{InfoResourceFCN}`, Principle `\ref{P1}`, item 1):
  `resourceNorm`, `resourceNorm_le_one`, `resourceNorm_conj_localUnitA_of_commute`, and
  `resourceNorm_eq_one_iff_axis_corner`.

## Formalization Notes

See `README.md#formalization-notes` for the non-convexity of the literal image set
`achievableResourceSet H` in Corollary `\ref{C2}` (proved in `Errata.lean` via
`two_mul_maxSingletFraction_add_le`).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix
open Matrix

namespace Papers.arxiv_2506_11741

/-! ### Section 1: Operational Resource Profile and Squared Resource Norm -/

section ResourceProfileAndNorm

/-- The operational information resource profile `(q₁(ρ_AB), q₂(ρ_AC), q₃(ρ_A, H))` associated with
a tripartite matrix `ρ` and coherence generator `H`. -/
def resourceProfile {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) : ℝ × ℝ × ℝ :=
  (q1TeleAdvantage (marginalAB ρ), q2CloneAdvantage (marginalAC ρ), q3Coherence (marginalA ρ) H)

/-- Definitional expansion of `resourceProfile`. -/
theorem resourceProfile_def {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) :
    resourceProfile H ρ =
      (q1TeleAdvantage (marginalAB ρ), q2CloneAdvantage (marginalAC ρ),
        q3Coherence (marginalA ρ) H) := by rfl

@[simp]
theorem resourceProfile_fst {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) :
    (resourceProfile H ρ).1 = q1TeleAdvantage (marginalAB ρ) := by rfl

@[simp]
theorem resourceProfile_snd_fst {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) :
    (resourceProfile H ρ).2.1 = q2CloneAdvantage (marginalAC ρ) := by rfl

@[simp]
theorem resourceProfile_snd_snd {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) :
    (resourceProfile H ρ).2.2 = q3Coherence (marginalA ρ) H := by rfl

/-- Componentwise unit-cube bounds `0 ≤ qₐ ≤ 1` (`a = 1, 2, 3`) for `resourceProfile H ρ` when
`2 ≤ Fintype.card d` and `ρ` is a tripartite density matrix. -/
theorem resourceProfile_mem_unitCube {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ} (hρ : ρ.IsDensityMatrix) :
    (resourceProfile H ρ).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (resourceProfile H ρ).2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (resourceProfile H ρ).2.2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨⟨q1TeleAdvantage_nonneg _, q1TeleAdvantage_le_one hd (IsDensityMatrix.marginalAB hρ)⟩,
    ⟨q2CloneAdvantage_nonneg _, q2CloneAdvantage_le_one hd (IsDensityMatrix.marginalAC hρ)⟩,
    ⟨q3Coherence_nonneg (IsDensityMatrix.marginalA hρ).posSemidef hH,
      q3Coherence_le_one (IsDensityMatrix.marginalA hρ) hH⟩⟩

/-- Continuity of `resourceProfile H` on the set of tripartite density matrices. -/
theorem continuousOn_resourceProfile {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) :
    ContinuousOn (resourceProfile H)
      {ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ | ρ.IsDensityMatrix} := by
  have hq1 : ContinuousOn (fun ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ ↦
      q1TeleAdvantage (marginalAB ρ)) {ρ | ρ.IsDensityMatrix} :=
    continuousOn_q1TeleAdvantage.comp continuous_marginalAB.continuousOn fun _ hρ ↦
      IsDensityMatrix.marginalAB hρ
  have hq2 : ContinuousOn (fun ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ ↦
      q2CloneAdvantage (marginalAC ρ)) {ρ | ρ.IsDensityMatrix} :=
    continuousOn_q2CloneAdvantage.comp continuous_marginalAC.continuousOn fun _ hρ ↦
      IsDensityMatrix.marginalAC hρ
  have hq3 : ContinuousOn (fun ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ ↦
      q3Coherence (marginalA ρ) H) {ρ | ρ.IsDensityMatrix} :=
    (continuousOn_q3Coherence H).comp continuous_marginalA.continuousOn fun _ hρ ↦
      (IsDensityMatrix.marginalA hρ).posSemidef
  exact hq1.prodMk (hq2.prodMk hq3)

/-- The total squared Euclidean resource norm
`ℐ(H, ρ) = q₁(ρ_AB)² + q₂(ρ_AC)² + q₃(ρ_A, H)²`. -/
def resourceNorm {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) : ℝ :=
  q1TeleAdvantage (marginalAB ρ) ^ 2 +
    q2CloneAdvantage (marginalAC ρ) ^ 2 +
    q3Coherence (marginalA ρ) H ^ 2

/-- Definitional expansion of `resourceNorm`. -/
theorem resourceNorm_def {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) :
    resourceNorm H ρ =
      q1TeleAdvantage (marginalAB ρ) ^ 2 +
        q2CloneAdvantage (marginalAC ρ) ^ 2 +
        q3Coherence (marginalA ρ) H ^ 2 := by rfl

/-- Nonnegativity of `resourceNorm H ρ`. -/
theorem resourceNorm_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) :
    0 ≤ resourceNorm H ρ := by
  rw [resourceNorm_def]; positivity

/-- Universal general-dimension bound `resourceNorm H ρ ≤ 3` for any tripartite density matrix `ρ`
and Hermitian observable `H`. -/
theorem resourceNorm_le_three {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ} (hρ : ρ.IsDensityMatrix) :
    resourceNorm H ρ ≤ 3 := by
  have hq1_nn : 0 ≤ q1TeleAdvantage (marginalAB ρ) := q1TeleAdvantage_nonneg _
  have hq2_nn : 0 ≤ q2CloneAdvantage (marginalAC ρ) := q2CloneAdvantage_nonneg _
  have hq3_nn : 0 ≤ q3Coherence (marginalA ρ) H :=
    q3Coherence_nonneg (IsDensityMatrix.marginalA hρ).posSemidef hH
  have hq1_le : q1TeleAdvantage (marginalAB ρ) ≤ 1 := by
    rcases lt_or_ge (Fintype.card d) 2 with hd | hd
    · have : Nonempty d := ⟨(hρ.nonempty.some).1.1⟩
      have hd1 : Fintype.card d = 1 := by
        have hpos : 0 < Fintype.card d := Fintype.card_pos
        omega
      simp [q1TeleAdvantage_def, hd1]
    · exact q1TeleAdvantage_le_one hd (IsDensityMatrix.marginalAB hρ)
  have hq2_le : q2CloneAdvantage (marginalAC ρ) ≤ 1 := by
    rcases lt_or_ge (Fintype.card d) 2 with hd | hd
    · have : Nonempty d := ⟨(hρ.nonempty.some).1.1⟩
      have hd1 : Fintype.card d = 1 := by
        have hpos : 0 < Fintype.card d := Fintype.card_pos
        omega
      simp [q2CloneAdvantage_def, q1TeleAdvantage_def, hd1]
    · exact q2CloneAdvantage_le_one hd (IsDensityMatrix.marginalAC hρ)
  have hq3_le : q3Coherence (marginalA ρ) H ≤ 1 :=
    q3Coherence_le_one (IsDensityMatrix.marginalA hρ) hH
  rw [resourceNorm_def]
  nlinarith

/-- On a nonempty finite Hilbert space, the maximally mixed tripartite state has `resourceNorm = 0`.
-/
theorem resourceNorm_inv_card_smul_one {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) :
    resourceNorm H
      ((Fintype.card ((d × d) × d) : ℝ)⁻¹ •
        (1 : Matrix ((d × d) × d) ((d × d) × d) ℂ)) = 0 := by
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd0C : (Fintype.card d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0
  have hAB :
      marginalAB ((Fintype.card ((d × d) × d) : ℝ)⁻¹ •
        (1 : Matrix ((d × d) × d) ((d × d) × d) ℂ)) =
        (Fintype.card (d × d) : ℝ)⁻¹ • (1 : Matrix (d × d) (d × d) ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [marginalAB_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
      Prod.mk.injEq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Nat.cast_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have hAC :
      marginalAC ((Fintype.card ((d × d) × d) : ℝ)⁻¹ •
        (1 : Matrix ((d × d) × d) ((d × d) × d) ℂ)) =
        (Fintype.card (d × d) : ℝ)⁻¹ • (1 : Matrix (d × d) (d × d) ℂ) := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [marginalAC_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
      Prod.mk.injEq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Nat.cast_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
    by_cases ha : a₁ = a₂ <;> by_cases hc : c₁ = c₂ <;> simp [ha, hc]
  have hA :
      marginalA ((Fintype.card ((d × d) × d) : ℝ)⁻¹ •
        (1 : Matrix ((d × d) × d) ((d × d) × d) ℂ)) =
        (Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ) := by
    ext a₁ a₂
    simp only [marginalA_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
      Fintype.card_prod, Nat.cast_mul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    by_cases ha : a₁ = a₂ <;> simp [ha]
  have hq1 :
      q1TeleAdvantage ((Fintype.card (d × d) : ℝ)⁻¹ • (1 : Matrix (d × d) (d × d) ℂ)) = 0 := by
    rw [q1TeleAdvantage_def, maxSingletFraction_inv_card_smul_one]
    refine max_eq_left ?_
    have h1 : (1 : ℝ) ≤ Fintype.card d := by exact_mod_cast Fintype.card_pos (α := d)
    have hnum : (Fintype.card d : ℝ) * (Fintype.card d ^ 2 : ℝ)⁻¹ - 1 ≤ 0 := by
      rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul, sub_nonpos]
      exact inv_le_one_of_one_le₀ h1
    rcases le_or_gt (Fintype.card d) 1 with hle | hgt
    · have hd1 : Fintype.card d = 1 := le_antisymm hle Fintype.card_pos
      simp [hd1]
    · exact div_nonpos_of_nonpos_of_nonneg hnum
        (sub_nonneg.mpr (by exact_mod_cast hgt.le : (1 : ℝ) ≤ Fintype.card d))
  have hq2 :
      q2CloneAdvantage ((Fintype.card (d × d) : ℝ)⁻¹ • (1 : Matrix (d × d) (d × d) ℂ)) = 0 := by
    rw [q2CloneAdvantage_def]; exact hq1
  rw [resourceNorm_def, hAB, hAC, hA, hq1, hq2, q3Coherence_inv_card_smul_one]
  norm_num

/-- For every three-qubit density matrix `ρ` and Hermitian observable `H`, `resourceNorm H ρ ≤ 1`.
-/
theorem resourceNorm_le_one
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    resourceNorm H ρ ≤ 1 := by
  rw [resourceNorm_def]; exact qirc_inequality hρ hH

/-- Conservation of `resourceNorm` under local unitaries `U` on subsystem `A` commuting with `H`.
-/
theorem resourceNorm_conj_localUnitA_of_commute {dA : Type*} [Fintype dA] [DecidableEq dA]
    (U : Matrix.unitaryGroup dA ℂ)
    {ρ : Matrix ((dA × dA) × dA) ((dA × dA) × dA) ℂ}
    (hρ : ρ.IsDensityMatrix) {H : Matrix dA dA ℂ}
    (hcomm : Commute (U : Matrix dA dA ℂ) H) :
    resourceNorm H (localUnitA (U : Matrix dA dA ℂ) * ρ *
        (localUnitA (U : Matrix dA dA ℂ))ᴴ) =
      resourceNorm H ρ := by
  have h1U : ((1 : Matrix.unitaryGroup dA ℂ) : Matrix dA dA ℂ) = 1 := rfl
  rw [resourceNorm_def, resourceNorm_def, marginalAB_conj_localUnitA, marginalAC_conj_localUnitA,
    marginalA_conj_localUnitA, ← h1U, q1TeleAdvantage_conj_unitary U 1 (marginalAB ρ),
    q2CloneAdvantage_conj_unitary U 1 (marginalAC ρ),
    q3Coherence_conj_unitary_of_commute U (IsDensityMatrix.marginalA hρ).posSemidef hcomm]

end ResourceProfileAndNorm

/-! ### Section 2: Compactness, Convexity of the Norm and Bounding Ball, and Corner Tightness -/

section CompactnessConvexityAndTightness

/-- Set of achievable tripartite resource profiles `(q₁, q₂, q₃)` for observable `H`. -/
def achievableResourceSet {d : Type*} [Fintype d] [DecidableEq d] (H : Matrix d d ℂ) :
    Set (ℝ × ℝ × ℝ) :=
  resourceProfile H '' {ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ | ρ.IsDensityMatrix}

/-- Set-comprehension characterization of `achievableResourceSet H`. -/
theorem achievableResourceSet_def {d : Type*} [Fintype d] [DecidableEq d] (H : Matrix d d ℂ) :
    achievableResourceSet H =
      { q : ℝ × ℝ × ℝ |
        ∃ ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ,
          ρ.IsDensityMatrix ∧ q = resourceProfile H ρ } := by
  ext q; simp [achievableResourceSet, eq_comm]

/-- Compactness of the set of density matrices `{ρ : Matrix m m ℂ | ρ.IsDensityMatrix}`. -/
theorem isCompact_setOf_isDensityMatrix (m : Type*) [Fintype m] :
    IsCompact {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} := by
  have hclosed : IsClosed {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} := by
    have heq : {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} =
        {ρ | ρᴴ = ρ} ∩ (⋂ v : m → ℂ, {ρ | 0 ≤ (star v ⬝ᵥ ρ *ᵥ v).re} ∩
          {ρ | (star v ⬝ᵥ ρ *ᵥ v).im = 0}) ∩ {ρ | ρ.trace = 1} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Matrix.isDensityMatrix_iff,
        Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Complex.nonneg_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, fun v ↦ ⟨(h2 v).1, (h2 v).2.symm⟩⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, fun v ↦ ⟨(h2 v).1, (h2 v).2.symm⟩⟩, h3⟩⟩
    rw [heq]
    refine ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter ?_).inter
      (isClosed_eq continuous_id.matrix_trace continuous_const)
    refine isClosed_iInter fun v ↦ ?_
    have hq : Continuous (fun ρ : Matrix m m ℂ ↦ star v ⬝ᵥ ρ *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact (isClosed_Ici.preimage (Complex.continuous_re.comp hq)).inter
      (isClosed_eq (Complex.continuous_im.comp hq) continuous_const)
  have hbox : IsCompact (Set.pi Set.univ fun _ : m ↦ Set.pi Set.univ fun _ : m ↦
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  refine IsCompact.of_isClosed_subset hbox hclosed fun ρ hρ i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdiag_le : ∀ k : m, (ρ k k).re ≤ 1 := fun k ↦ by
    have htr : ∑ a : m, (ρ a a).re = 1 := by
      have h := congrArg Complex.re hρ.trace
      rwa [Matrix.trace, Complex.re_sum, Complex.one_re] at h
    rw [← htr]
    exact Finset.single_le_sum
      (fun a _ ↦ (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := a))).1)
      (Finset.mem_univ k)
  have hsq : ‖ρ i j‖ ^ 2 ≤ 1 ^ 2 := by
    have hns := hρ.posSemidef.normSq_le i j
    simp only [RCLike.normSq_eq_def', RCLike.re_to_complex] at hns
    have hi : 0 ≤ (ρ i i).re := (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := i))).1
    have hj : 0 ≤ (ρ j j).re := (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := j))).1
    exact hns.trans (by nlinarith [hdiag_le i, hdiag_le j])
  exact le_of_sq_le_sq hsq zero_le_one

/-- Compactness of `achievableResourceSet H` for any finite-dimensional matrix `H`. -/
theorem isCompact_achievableResourceSet {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) :
    IsCompact (achievableResourceSet H) :=
  (isCompact_setOf_isDensityMatrix ((d × d) × d)).image_of_continuousOn
    (continuousOn_resourceProfile H)

/-- Convexity of the squared Euclidean resource norm `resourceNorm H` on the set of tripartite
density matrices for any Hermitian observable `H`. -/
theorem convexOn_resourceNorm {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ConvexOn ℝ {ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ | ρ.IsDensityMatrix}
      (resourceNorm H) := by
  refine ⟨Matrix.convex_setOf_isDensityMatrix, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  have hsq_conv : ∀ x y : ℝ, (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := fun x y ↦ by
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]
  have hmAB : marginalAB (a • ρ₁ + b • ρ₂) = a • marginalAB ρ₁ + b • marginalAB ρ₂ := by
    rw [marginalAB_add, marginalAB_smul, marginalAB_smul]
  have hmAC : marginalAC (a • ρ₁ + b • ρ₂) = a • marginalAC ρ₁ + b • marginalAC ρ₂ := by
    rw [marginalAC_add, marginalAC_smul, marginalAC_smul]
  have hmA : marginalA (a • ρ₁ + b • ρ₂) = a • marginalA ρ₁ + b • marginalA ρ₂ := by
    rw [marginalA_add, marginalA_smul, marginalA_smul]
  have h1 : q1TeleAdvantage (marginalAB (a • ρ₁ + b • ρ₂)) ^ 2 ≤
      a * q1TeleAdvantage (marginalAB ρ₁) ^ 2 + b * q1TeleAdvantage (marginalAB ρ₂) ^ 2 := by
    have hc := convexOn_q1TeleAdvantage.2 (IsDensityMatrix.marginalAB hρ₁)
      (IsDensityMatrix.marginalAB hρ₂) ha hb hab
    simp only [smul_eq_mul] at hc
    exact (pow_le_pow_left₀ (q1TeleAdvantage_nonneg _) (hmAB ▸ hc) 2).trans (hsq_conv _ _)
  have h2 : q2CloneAdvantage (marginalAC (a • ρ₁ + b • ρ₂)) ^ 2 ≤
      a * q2CloneAdvantage (marginalAC ρ₁) ^ 2 + b * q2CloneAdvantage (marginalAC ρ₂) ^ 2 := by
    have hc := convexOn_q2CloneAdvantage.2 (IsDensityMatrix.marginalAC hρ₁)
      (IsDensityMatrix.marginalAC hρ₂) ha hb hab
    simp only [smul_eq_mul] at hc
    exact (pow_le_pow_left₀ (q2CloneAdvantage_nonneg _) (hmAC ▸ hc) 2).trans (hsq_conv _ _)
  have h3 : q3Coherence (marginalA (a • ρ₁ + b • ρ₂)) H ^ 2 ≤
      a * q3Coherence (marginalA ρ₁) H ^ 2 + b * q3Coherence (marginalA ρ₂) H ^ 2 := by
    have hρm : (a • marginalA ρ₁ + b • marginalA ρ₂).PosSemidef :=
      hmA ▸ (IsDensityMatrix.marginalA
        (Matrix.convex_setOf_isDensityMatrix hρ₁ hρ₂ ha hb hab)).posSemidef
    have hc := (convexOn_q3Coherence hH).2 (IsDensityMatrix.marginalA hρ₁).posSemidef
      (IsDensityMatrix.marginalA hρ₂).posSemidef ha hb hab
    simp only [smul_eq_mul] at hc
    exact (pow_le_pow_left₀ (q3Coherence_nonneg (hmA ▸ hρm) hH) (hmA ▸ hc) 2).trans
      (hsq_conv _ _)
  simp only [resourceNorm_def, smul_eq_mul]
  linarith

/-- The positive-octant unit-ball bounding region
`Q_bound = B³ ∩ [0, 1]³ = {q ∈ ℝ³ | q₁, q₂, q₃ ∈ [0, 1] ∧ q₁² + q₂² + q₃² ≤ 1}`. -/
def qircBoundingRegion : Set (ℝ × ℝ × ℝ) :=
  { q : ℝ × ℝ × ℝ |
    q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      q.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      q.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 }

/-- Definitional expansion of `qircBoundingRegion`. -/
theorem qircBoundingRegion_def :
    qircBoundingRegion =
      { q : ℝ × ℝ × ℝ |
        q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
          q.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
          q.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 } := by
  rfl

@[simp, grind =]
theorem mem_qircBoundingRegion_iff (q : ℝ × ℝ × ℝ) :
    q ∈ qircBoundingRegion ↔
      q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        q.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        q.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 := by
  rfl

/-- Convexity of the positive-octant unit-ball bounding region `qircBoundingRegion`. -/
theorem convex_qircBoundingRegion : Convex ℝ qircBoundingRegion := by
  rintro x ⟨⟨hx10, hx11⟩, ⟨hx20, hx21⟩, ⟨hx30, hx31⟩, hxs⟩
    y ⟨⟨hy10, hy11⟩, ⟨hy20, hy21⟩, ⟨hy30, hy31⟩, hys⟩ a b ha hb hab
  have hsq : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := fun u v ↦ by
    have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
          = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (u - v) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
  simp only [mem_qircBoundingRegion_iff, Set.mem_Icc, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul]
  refine ⟨⟨by positivity, by nlinarith⟩, ⟨by positivity, by nlinarith⟩,
    ⟨by positivity, by nlinarith⟩, ?_⟩
  have h1 := hsq x.1 y.1
  have h2 := hsq x.2.1 y.2.1
  have h3 := hsq x.2.2 y.2.2
  nlinarith

/-- Every three-qubit density matrix `ρ` has its `resourceProfile H ρ` inside `qircBoundingRegion`
for any Hermitian qubit observable `H`. -/
theorem resourceProfile_mem_qircBoundingRegion
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian)
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    resourceProfile H ρ ∈ qircBoundingRegion := by
  have hcube := resourceProfile_mem_unitCube (by decide : 2 ≤ Fintype.card (Fin 2)) hH hρ
  refine ⟨hcube.1, hcube.2.1, hcube.2.2, ?_⟩
  simpa only [resourceProfile_fst, resourceProfile_snd_fst, resourceProfile_snd_snd,
    ← resourceNorm_def] using resourceNorm_le_one hρ hH

/-- On three qubits (`Fin 2`), the achievable resource set `achievableResourceSet H` is contained
in the convex bounding region `qircBoundingRegion` for every Hermitian observable `H`. -/
theorem achievableResourceSet_subset_qircBoundingRegion
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    achievableResourceSet H ⊆ qircBoundingRegion := by
  rintro q ⟨ρ, hρ, rfl⟩
  exact resourceProfile_mem_qircBoundingRegion hH hρ

private lemma inv_sqrt_two_mul_self_geom :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]

private lemma bellState_eq_maxEntangledState_geom :
    bellState = maxEntangledState (Fin 2) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [bellState_apply, bellKet_apply, maxEntangledState_apply, inv_sqrt_two_mul_self_geom]

private lemma isDensityMatrix_zeroKet_geom : (ketVec ![1, 0]).IsDensityMatrix :=
  isDensityMatrix_ketVec (by simp [Fin.sum_univ_two])

private lemma isDensityMatrix_kronecker_of_isDensityMatrix {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) :
    (A ⊗ₖ B).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  exact ⟨hA.posSemidef.kronecker hB.posSemidef,
    by rw [Matrix.trace_kronecker, hA.trace, hB.trace, mul_one]⟩

private lemma marginalAB_kronecker_of_trace_one {dA dB dC : Type*} [Fintype dC]
    (A : Matrix (dA × dB) (dA × dB) ℂ) {C : Matrix dC dC ℂ} (hC : C.trace = 1) :
    marginalAB (A ⊗ₖ C) = A := by
  ext i j
  rw [marginalAB_apply]
  simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  change A i j * C.trace = A i j
  rw [hC, mul_one]

private lemma marginalAC_kronecker_right {dA dB dC : Type*} [Fintype dB]
    (AB : Matrix (dA × dB) (dA × dB) ℂ) (C : Matrix dC dC ℂ) :
    marginalAC (AB ⊗ₖ C) = AB.partialTraceRight ⊗ₖ C := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  rw [marginalAC_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.partialTraceRight_apply, Finset.sum_mul]

/-- Tightness at the teleportation-optimal corner `(1, 0, 0)`: for any qubit density matrix `σC` on
subsystem `C`, `|Φ⁺⟩⟨Φ⁺|_AB ⊗ σ_C` saturates the QIRC bound with `(q₁, q₂, q₃) = (1, 0, 0)` and
`resourceNorm H ρ = 1`. -/
theorem qirc_tight_tele (H : Matrix (Fin 2) (Fin 2) ℂ)
    {σC : Matrix (Fin 2) (Fin 2) ℂ} (hσC : σC.IsDensityMatrix) :
    let ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := bellState ⊗ₖ σC
    ρ.IsDensityMatrix ∧
      q1TeleAdvantage (marginalAB ρ) = 1 ∧
      q2CloneAdvantage (marginalAC ρ) = 0 ∧
      q3Coherence (marginalA ρ) H = 0 ∧
      resourceProfile H ρ = (1, 0, 0) ∧
      resourceNorm H ρ = 1 := by
  intro ρ
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_kronecker_of_isDensityMatrix isDensityMatrix_bellState hσC
  have hmAB : marginalAB ρ = bellState := marginalAB_kronecker_of_trace_one bellState hσC.trace
  have hmA : marginalA ρ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [marginalA_def, hmAB, partialTraceRight_bellState]
  have hmAC : marginalAC ρ = ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ σC := by
    dsimp only [ρ]; rw [marginalAC_kronecker_right, partialTraceRight_bellState]
  have hmix : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
    simpa using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hq1 : q1TeleAdvantage (marginalAB ρ) = 1 := by
    rw [hmAB, bellState_eq_maxEntangledState_geom]
    exact q1TeleAdvantage_maxEntangledState (by decide)
  have hq2 : q2CloneAdvantage (marginalAC ρ) = 0 := by
    rw [hmAC]; exact q2CloneAdvantage_product_zero hmix hσC
  have hq3 : q3Coherence (marginalA ρ) H = 0 := by
    rw [hmA]; simpa using q3Coherence_inv_card_smul_one H
  refine ⟨hρ, hq1, hq2, hq3, ?_, ?_⟩
  · rw [resourceProfile_def, hq1, hq2, hq3]
  · rw [resourceNorm_def, hq1, hq2, hq3]; norm_num

/-- Tightness at the cloning-transfer corner `(0, 1, 0)`: for any qubit density matrix `σB` on
subsystem `B`, swapping `B` and `C` in `|Φ⁺⟩⟨Φ⁺| ⊗ σB` saturates the QIRC bound with
`(q₁, q₂, q₃) = (0, 1, 0)` and `resourceNorm H ρ = 1`. -/
theorem qirc_tight_clone (H : Matrix (Fin 2) (Fin 2) ℂ)
    {σB : Matrix (Fin 2) (Fin 2) ℂ} (hσB : σB.IsDensityMatrix) :
    let ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
      (bellState ⊗ₖ σB).submatrix
        (swapBCequiv (Fin 2) (Fin 2) (Fin 2)) (swapBCequiv (Fin 2) (Fin 2) (Fin 2))
    ρ.IsDensityMatrix ∧
      q1TeleAdvantage (marginalAB ρ) = 0 ∧
      q2CloneAdvantage (marginalAC ρ) = 1 ∧
      q3Coherence (marginalA ρ) H = 0 ∧
      resourceProfile H ρ = (0, 1, 0) ∧
      resourceNorm H ρ = 1 := by
  intro ρ
  have hbase : (bellState ⊗ₖ σB).IsDensityMatrix :=
    isDensityMatrix_kronecker_of_isDensityMatrix isDensityMatrix_bellState hσB
  have hρ : ρ.IsDensityMatrix :=
    (isDensityMatrix_submatrix_equiv (swapBCequiv (Fin 2) (Fin 2) (Fin 2))).mpr hbase
  have hmAC : marginalAC ρ = bellState := by
    rw [marginalAC_def]
    have hsub :
        ρ.submatrix (swapBCequiv (Fin 2) (Fin 2) (Fin 2)).symm
          (swapBCequiv (Fin 2) (Fin 2) (Fin 2)).symm = bellState ⊗ₖ σB := by
      ext i j; rfl
    rw [hsub]
    exact marginalAB_kronecker_of_trace_one bellState hσB.trace
  have hmA : marginalA ρ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← partialTraceRight_marginalAC ρ, hmAC, partialTraceRight_bellState]
  have hmAB : marginalAB ρ = ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ σB := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [ρ, marginalAB_apply, Matrix.submatrix_apply, swapBCequiv_apply,
      Matrix.kroneckerMap_apply]
    have hsum : (∑ c : Fin 2, bellState (a₁, c) (a₂, c) * σB b₁ b₂) =
        bellState.partialTraceRight a₁ a₂ * σB b₁ b₂ := by
      rw [Matrix.partialTraceRight_apply, Finset.sum_mul]
    rw [hsum, partialTraceRight_bellState]
  have hmix : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
    simpa using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hq1 : q1TeleAdvantage (marginalAB ρ) = 0 := by
    rw [hmAB]; exact q1TeleAdvantage_product_zero hmix hσB
  have hq2 : q2CloneAdvantage (marginalAC ρ) = 1 := by
    rw [hmAC, bellState_eq_maxEntangledState_geom]
    exact q2CloneAdvantage_maxEntangledState (by decide)
  have hq3 : q3Coherence (marginalA ρ) H = 0 := by
    rw [hmA]; simpa using q3Coherence_inv_card_smul_one H
  refine ⟨hρ, hq1, hq2, hq3, ?_, ?_⟩
  · rw [resourceProfile_def, hq1, hq2, hq3]
  · rw [resourceNorm_def, hq1, hq2, hq3]; norm_num

/-- Asymptotic tightness along the Werner cloning family: for `p ∈ [0, 1]`, swapping subsystems `B`
and `C` in `wernerState p ⊗ₖ |0⟩⟨0|` yields a three-qubit density matrix with resource profile
`(0, max 0 ((3 * p - 1) / 2), 0)` converging to `(0, 1, 0)` as `p → 1`. -/
theorem qirc_tight_werner_clone (H : Matrix (Fin 2) (Fin 2) ℂ) :
    let ρW : ℝ → Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := fun p ↦
      (wernerState p ⊗ₖ ketVec ![1, 0]).submatrix
        (swapBCequiv (Fin 2) (Fin 2) (Fin 2)) (swapBCequiv (Fin 2) (Fin 2) (Fin 2))
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      (ρW p).IsDensityMatrix ∧
        resourceProfile H (ρW p) = (0, max 0 ((3 * p - 1) / 2), 0)) ∧
      Filter.Tendsto (fun p : ℝ ↦ resourceProfile H (ρW p)) (nhds 1) (nhds (0, 1, 0)) := by
  intro ρW
  have hprof : ∀ p : ℝ, 0 ≤ p →
      resourceProfile H (ρW p) = (0, max 0 ((3 * p - 1) / 2), 0) := by
    intro p hp0
    have hmAC : marginalAC (ρW p) = wernerState p := by
      rw [marginalAC_def]
      have hsub :
          (ρW p).submatrix (swapBCequiv (Fin 2) (Fin 2) (Fin 2)).symm
            (swapBCequiv (Fin 2) (Fin 2) (Fin 2)).symm = wernerState p ⊗ₖ ketVec ![1, 0] := by
        ext i j; rfl
      rw [hsub]
      exact marginalAB_kronecker_of_trace_one (wernerState p) isDensityMatrix_zeroKet_geom.trace
    have hmA : marginalA (ρW p) = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← partialTraceRight_marginalAC (ρW p), hmAC, partialTraceRight_wernerState]
    have hmAB : marginalAB (ρW p) =
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ ketVec ![1, 0] := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [ρW, marginalAB_apply, Matrix.submatrix_apply, swapBCequiv_apply,
        Matrix.kroneckerMap_apply]
      have hsum : (∑ c : Fin 2, wernerState p (a₁, c) (a₂, c) * ketVec ![1, 0] b₁ b₂) =
          (wernerState p).partialTraceRight a₁ a₂ * ketVec ![1, 0] b₁ b₂ := by
        rw [Matrix.partialTraceRight_apply, Finset.sum_mul]
      rw [hsum, partialTraceRight_wernerState]
    have hmix : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
      simpa using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
    have hq1 : q1TeleAdvantage (marginalAB (ρW p)) = 0 := by
      rw [hmAB]; exact q1TeleAdvantage_product_zero hmix isDensityMatrix_zeroKet_geom
    have hq3 : q3Coherence (marginalA (ρW p)) H = 0 := by
      rw [hmA]; simpa using q3Coherence_inv_card_smul_one H
    have hover (U : Matrix.unitaryGroup (Fin 2) ℂ) :
        singletOverlap (U : Matrix (Fin 2) (Fin 2) ℂ) (wernerState p) =
          p * singletOverlap (U : Matrix (Fin 2) (Fin 2) ℂ) (maxEntangledState (Fin 2)) +
            (1 - p) * (1 / 4) := by
      have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff.mp U.2
      have hU4 : ((U : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
          ((U : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
          (4 : ℝ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hUU, Matrix.one_mul,
          Matrix.one_kronecker_one]
      rw [wernerState_def, bellState_eq_maxEntangledState_geom, singletOverlap_def, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, map_add, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
        RCLike.re_ofReal_mul, ← singletOverlap_def, Matrix.mul_smul, Matrix.smul_mul, hU4,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul,
        trace_maxEntangledState, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
        RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, RCLike.one_re]
      ring
    have hfmax : maxSingletFraction (wernerState p) = (3 * p + 1) / 4 := by
      rw [maxSingletFraction_def]
      set S : Set ℝ :=
        { r : ℝ | ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
          r = singletOverlap (U : Matrix (Fin 2) (Fin 2) ℂ) (wernerState p) }
      have hub : ∀ r ∈ S, r ≤ (3 * p + 1) / 4 := by
        rintro r ⟨U, rfl⟩
        rw [hover U]
        have hle := singletOverlap_le_one U isDensityMatrix_maxEntangledState
        nlinarith
      have hmem : (3 * p + 1) / 4 ∈ S := by
        refine ⟨1, ?_⟩
        have h1 : singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) (maxEntangledState (Fin 2)) = 1 :=
          by
            simp [singletOverlap_def, Matrix.trace, Matrix.mul_apply,
              maxEntangledState_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
            norm_num
        change (3 * p + 1) / 4 = singletOverlap ((1 : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) (wernerState p)
        rw [hover 1]
        change _ = p * singletOverlap 1 (maxEntangledState (Fin 2)) + _
        rw [h1]; ring
      exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)
    have hq2 : q2CloneAdvantage (marginalAC (ρW p)) = max 0 ((3 * p - 1) / 2) := by
      rw [hmAC, q2CloneAdvantage_def, q1TeleAdvantage_def, hfmax, Fintype.card_fin]
      congr 1; ring
    rw [resourceProfile_def, hq1, hq2, hq3]
  refine ⟨fun p hp ↦ ⟨(isDensityMatrix_submatrix_equiv _).mpr
    (isDensityMatrix_kronecker_of_isDensityMatrix (isDensityMatrix_wernerState hp.1 hp.2)
      isDensityMatrix_zeroKet_geom), hprof p hp.1⟩, ?_⟩
  have hev : (fun p : ℝ ↦ resourceProfile H (ρW p)) =ᶠ[nhds 1]
      fun p : ℝ ↦ (0, max 0 ((3 * p - 1) / 2), 0) := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with p hp
    exact hprof p hp.le
  rw [Filter.tendsto_congr' hev]
  have hcont : Continuous (fun p : ℝ ↦ ((0 : ℝ), max (0 : ℝ) ((3 * p - 1) / 2), (0 : ℝ))) := by
    fun_prop
  convert hcont.tendsto 1 using 2
  norm_num

/-- Tightness at the coherence-optimal corner `(0, 0, 1)`: `|0⟩⟨0| ⊗ |0⟩⟨0| ⊗ |0⟩⟨0|` with
Pauli-X generator `σ_x` saturates the QIRC bound with `(q₁, q₂, q₃) = (0, 0, 1)`. -/
theorem qirc_tight_coherence :
    let H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
    let ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
      (ketVec ![1, 0] ⊗ₖ ketVec ![1, 0]) ⊗ₖ ketVec ![1, 0]
    ρ.IsDensityMatrix ∧ H.IsHermitian ∧
      q1TeleAdvantage (marginalAB ρ) = 0 ∧
      q2CloneAdvantage (marginalAC ρ) = 0 ∧
      q3Coherence (marginalA ρ) H = 1 ∧
      resourceProfile H ρ = (0, 0, 1) ∧
      resourceNorm H ρ = 1 := by
  intro H ρ
  have h0 : (ketVec ![1, 0]).trace = 1 := isDensityMatrix_zeroKet_geom.trace
  have hH : H.IsHermitian := TauCeti.isHermitian_pauli ![1, 0, 0]
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_kronecker_of_isDensityMatrix
      (isDensityMatrix_kronecker_of_isDensityMatrix isDensityMatrix_zeroKet_geom
        isDensityMatrix_zeroKet_geom)
      isDensityMatrix_zeroKet_geom
  have hpt : (ketVec ![1, 0] ⊗ₖ ketVec ![1, 0]).partialTraceRight = ketVec ![1, 0] := by
    ext a₁ a₂; simp [Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply]
  have hmAB : marginalAB ρ = ketVec ![1, 0] ⊗ₖ ketVec ![1, 0] :=
    marginalAB_kronecker_of_trace_one _ h0
  have hmAC : marginalAC ρ = ketVec ![1, 0] ⊗ₖ ketVec ![1, 0] := by
    dsimp only [ρ]; rw [marginalAC_kronecker_right, hpt]
  have hmA : marginalA ρ = ketVec ![1, 0] := by rw [marginalA_def, hmAB, hpt]
  have hq1 : q1TeleAdvantage (marginalAB ρ) = 0 := by
    rw [hmAB]
    exact q1TeleAdvantage_product_zero isDensityMatrix_zeroKet_geom isDensityMatrix_zeroKet_geom
  have hq2 : q2CloneAdvantage (marginalAC ρ) = 0 := by
    rw [hmAC]
    exact q2CloneAdvantage_product_zero isDensityMatrix_zeroKet_geom isDensityMatrix_zeroKet_geom
  have hHH : H * H = 1 := by
    rw [TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
  have hvar_eq : ∀ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 →
      pureStateVariance H ψ = 1 - (RCLike.re ⟪ψ, (Matrix.toLpLin 2 2 H) ψ⟫_ℂ) ^ 2 := by
    intro ψ hψ
    rw [pureStateVariance_def, hHH, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ]
    simp
  let ψ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  have hψ₀ : ‖ψ₀‖ = 1 := by simp [ψ₀]
  have hvar₀ : pureStateVariance H ψ₀ = 1 := by
    rw [hvar_eq ψ₀ hψ₀]
    have h0' : ⟪ψ₀, (Matrix.toLpLin 2 2 H) ψ₀⟫_ℂ = 0 := by
      simp [ψ₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
        H, TauCeti.pauli_apply, Fin.sum_univ_two]
    rw [h0', RCLike.zero_re]; norm_num
  have hFmax : maxQuantumFisherInfo H = 4 := by
    rw [maxQuantumFisherInfo_def]
    set S : Set ℝ :=
      { v : ℝ | ∃ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 ∧ v = pureStateVariance H ψ }
    have hvar_le : ∀ v ∈ S, v ≤ 1 := by
      rintro v ⟨ψ, hψ, rfl⟩
      rw [hvar_eq ψ hψ]
      linarith [sq_nonneg (RCLike.re ⟪ψ, (Matrix.toLpLin 2 2 H) ψ⟫_ℂ)]
    have hmem : (1 : ℝ) ∈ S := ⟨ψ₀, hψ₀, hvar₀.symm⟩
    have hbdd : BddAbove S := ⟨1, hvar_le⟩
    rw [le_antisymm (csSup_le ⟨1, hmem⟩ hvar_le) (le_csSup hbdd hmem), mul_one]
  have hQFI : quantumFisherInfo (marginalA ρ) H = 4 := by
    have hmat : (Matrix.of fun i j : Fin 2 ↦ ψ₀.ofLp i * star (ψ₀.ofLp j)) = marginalA ρ := by
      rw [hmA]; ext i j; fin_cases i <;> fin_cases j <;> simp [ψ₀, ketVec_apply]
    rw [← hmat, quantumFisherInfo_pure hH hψ₀, hvar₀, mul_one]
  have hq3 : q3Coherence (marginalA ρ) H = 1 := by
    rw [q3Coherence_def, hFmax, hQFI]; norm_num
  refine ⟨hρ, hH, hq1, hq2, hq3, ?_, ?_⟩
  · rw [resourceProfile_def, hq1, hq2, hq3]
  · rw [resourceNorm_def, hq1, hq2, hq3]; norm_num

/-- General pure-state coherence tightness: for any finite dimension `2 ≤ Fintype.card d`, any
Hermitian generator `H` with `maxQuantumFisherInfo H ≠ 0`, and any bipartite state `σBC` on `BC`,
there exists a unit pure state `ψ` on `A` such that the uncorrelated state `|ψ⟩⟨ψ|_A ⊗ σ_BC`
achieves `(q₁, q₂, q₃) = (0, 0, 1)` and `resourceNorm H ρ = 1`. -/
theorem exists_ketVec_qirc_tight_coherence {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hmax : maxQuantumFisherInfo H ≠ 0)
    {σBC : Matrix (d × d) (d × d) ℂ} (hσBC : σBC.IsDensityMatrix) :
    ∃ ψ : d → ℂ, (∑ i : d, ‖ψ i‖ ^ 2 = 1) ∧
      let ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ :=
        (ketVec ψ ⊗ₖ σBC).submatrix (Equiv.prodAssoc d d d) (Equiv.prodAssoc d d d)
      ρ.IsDensityMatrix ∧ marginalBC ρ = σBC ∧
        resourceProfile H ρ = (0, 0, 1) ∧ resourceNorm H ρ = 1 := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  have hcont : Continuous (pureStateVariance H) := by
    have hlin : ∀ M : Matrix d d ℂ, Continuous (fun φ : EuclideanSpace ℂ d ↦
        RCLike.re ⟪φ, M.toEuclideanLin φ⟫_ℂ) := fun M ↦
      RCLike.continuous_re.comp (continuous_id.inner (LinearMap.continuous_of_finiteDimensional _))
    exact (hlin (H * H)).sub ((hlin H).pow 2)
  let K : Set (EuclideanSpace ℂ d) := Metric.sphere 0 1
  have hKne : K.Nonempty := ⟨EuclideanSpace.single (Classical.arbitrary d) 1, by simp [K]⟩
  obtain ⟨φ, hφK, hφmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ d) 1).exists_isMaxOn hKne
    hcont.continuousOn
  have hφ : ‖φ‖ = 1 := by simpa [K] using hφK
  let ψ : d → ℂ := fun i ↦ φ.ofLp i
  have hψ : ∑ i : d, ‖ψ i‖ ^ 2 = 1 := by
    have h2 : ‖φ‖ ^ 2 = 1 := by rw [hφ, one_pow]
    simpa [EuclideanSpace.norm_sq_eq, ψ] using h2
  have hFmax : maxQuantumFisherInfo H = 4 * pureStateVariance H φ := by
    rw [maxQuantumFisherInfo_def]
    set S : Set ℝ := { v : ℝ | ∃ χ : EuclideanSpace ℂ d, ‖χ‖ = 1 ∧ v = pureStateVariance H χ }
    have hub : ∀ v ∈ S, v ≤ pureStateVariance H φ := by
      rintro v ⟨χ, hχ, rfl⟩
      exact hφmax (by simpa [K] using hχ)
    have hmem : pureStateVariance H φ ∈ S := ⟨φ, hφ, rfl⟩
    rw [le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)]
  refine ⟨ψ, hψ, ?_⟩
  intro ρ
  have hψ_dm : (ketVec ψ).IsDensityMatrix := isDensityMatrix_ketVec hψ
  have hρ : ρ.IsDensityMatrix :=
    (isDensityMatrix_submatrix_equiv (Equiv.prodAssoc d d d)).mpr
      (isDensityMatrix_kronecker_of_isDensityMatrix hψ_dm hσBC)
  have hmBC : marginalBC ρ = σBC := by
    rw [marginalBC_def]
    have hsub : ρ.submatrix (Equiv.prodAssoc d d d).symm (Equiv.prodAssoc d d d).symm =
        ketVec ψ ⊗ₖ σBC := by ext i j; rfl
    rw [hsub]
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [Matrix.partialTraceLeft_apply, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
    change (ketVec ψ).trace * σBC (b₁, c₁) (b₂, c₂) = _
    rw [hψ_dm.trace, one_mul]
  have hmAB : marginalAB ρ = ketVec ψ ⊗ₖ σBC.partialTraceRight := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [ρ, marginalAB_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
      Matrix.kroneckerMap_apply, Matrix.partialTraceRight_apply, ← Finset.mul_sum]
  have hmAC : marginalAC ρ = ketVec ψ ⊗ₖ σBC.partialTraceLeft := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [ρ, marginalAC_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
      Matrix.kroneckerMap_apply, Matrix.partialTraceLeft_apply, ← Finset.mul_sum]
  have hmA : marginalA ρ = ketVec ψ := by
    rw [marginalA_def, hmAB]
    ext a₁ a₂
    simp only [Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    have htrBC : (∑ i : d, ∑ k : d, σBC (i, k) (i, k)) = σBC.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    rw [htrBC, hσBC.trace, mul_one]
  have hq1 : q1TeleAdvantage (marginalAB ρ) = 0 := by
    rw [hmAB]; exact q1TeleAdvantage_product_zero hψ_dm (IsDensityMatrix.partialTraceRight hσBC)
  have hq2 : q2CloneAdvantage (marginalAC ρ) = 0 := by
    rw [hmAC]; exact q2CloneAdvantage_product_zero hψ_dm (IsDensityMatrix.partialTraceLeft hσBC)
  have hQFI : quantumFisherInfo (marginalA ρ) H = maxQuantumFisherInfo H := by
    rw [hmA]
    have hmat : (Matrix.of fun i j : d ↦ φ.ofLp i * star (φ.ofLp j)) = ketVec ψ := rfl
    rw [← hmat, quantumFisherInfo_pure hH hφ, hFmax]
  have hq3 : q3Coherence (marginalA ρ) H = 1 := by
    rw [q3Coherence_def, ite_eq_right_iff.mpr fun h0 ↦ (hmax h0).elim, hQFI, div_self hmax]
  refine ⟨hρ, hmBC, ?_, ?_⟩
  · rw [resourceProfile_def, hq1, hq2, hq3]
  · rw [resourceNorm_def, hq1, hq2, hq3]; norm_num

end CompactnessConvexityAndTightness

/-! ### Section 3: Singlet-Fraction Monogamy and Exact Boundary Saturation -/

section BoundarySaturation

private lemma norm_sq_triple_three (x y z : ℂ) :
    ‖x + y‖ ^ 2 + ‖x + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (x.re - y.re - z.re), sq_nonneg (y.re - z.re),
    sq_nonneg (x.im - y.im - z.im), sq_nonneg (y.im - z.im)]

private lemma norm_sq_triple_twentyFour_fifths (x y z : ℂ) :
    2 * ‖x + y‖ ^ 2 + ‖x + z‖ ^ 2 ≤ (24 / 5 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (y.re - (5 / 7 : ℝ) * x.re), sq_nonneg (z.re - (5 / 19 : ℝ) * x.re),
    sq_nonneg x.re, sq_nonneg (y.im - (5 / 7 : ℝ) * x.im),
    sq_nonneg (z.im - (5 / 19 : ℝ) * x.im), sq_nonneg x.im]

private lemma two_mul_singletOverlap_one_ketVec
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    2 * singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) σ =
      RCLike.re (σ (0, 0) (0, 0) + σ (0, 0) (1, 1) + σ (1, 1) (0, 0) + σ (1, 1) (1, 1)) := by
  simp only [singletOverlap_def, Matrix.one_kronecker_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    maxEntangledState_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, and_true, (by decide : ¬((0 : Fin 2) = 1)),
    (by decide : ¬((1 : Fin 2) = 0)), and_false, ↓reduceIte, zero_mul, add_zero,
    zero_add, Fintype.card_fin, Nat.cast_ofNat, Complex.ofReal_ofNat]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.inv_re, Complex.inv_im]
  norm_num
  ring

private lemma re_four_terms_eq_norm_add_sq (a b : ℂ) :
    RCLike.re (a * star a + a * star b + b * star a + b * star b) = ‖a + b‖ ^ 2 := by
  have h : a * star a + a * star b + b * star a + b * star b = (a + b) * star (a + b) := by
    rw [star_add]; ring
  rw [h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
    Complex.ofReal_re]

private lemma two_mul_singletOverlap_one_marginalAB_ketVec
    (ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ) :
    2 * singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) (marginalAB (ketVec ψ)) =
      ‖ψ ((0, 0), 0) + ψ ((1, 1), 0)‖ ^ 2 + ‖ψ ((0, 0), 1) + ψ ((1, 1), 1)‖ ^ 2 := by
  rw [two_mul_singletOverlap_one_ketVec]
  simp only [marginalAB_apply, ketVec_apply, Fin.sum_univ_two]
  rw [← re_four_terms_eq_norm_add_sq, ← re_four_terms_eq_norm_add_sq, ← map_add]
  congr 1; ring

private lemma two_mul_singletOverlap_one_marginalAC_ketVec
    (ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ) :
    2 * singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) (marginalAC (ketVec ψ)) =
      ‖ψ ((0, 0), 0) + ψ ((1, 0), 1)‖ ^ 2 + ‖ψ ((1, 1), 1) + ψ ((0, 1), 0)‖ ^ 2 := by
  rw [two_mul_singletOverlap_one_ketVec]
  simp only [marginalAC_apply, ketVec_apply, Fin.sum_univ_two]
  rw [← re_four_terms_eq_norm_add_sq, ← re_four_terms_eq_norm_add_sq, ← map_add]
  congr 1; ring

private lemma six_coords_norm_sq_le_one (ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ)
    (hψ : ∑ p : (Fin 2 × Fin 2) × Fin 2, ‖ψ p‖ ^ 2 = 1) :
    (‖ψ ((0, 0), 0)‖ ^ 2 + ‖ψ ((1, 1), 0)‖ ^ 2 + ‖ψ ((1, 0), 1)‖ ^ 2) +
      (‖ψ ((1, 1), 1)‖ ^ 2 + ‖ψ ((0, 0), 1)‖ ^ 2 + ‖ψ ((0, 1), 0)‖ ^ 2) ≤ 1 := by
  have hexp : ∑ p : (Fin 2 × Fin 2) × Fin 2, ‖ψ p‖ ^ 2 =
      ‖ψ ((0, 0), 0)‖ ^ 2 + ‖ψ ((0, 0), 1)‖ ^ 2 + ‖ψ ((0, 1), 0)‖ ^ 2 +
        ‖ψ ((0, 1), 1)‖ ^ 2 + ‖ψ ((1, 0), 0)‖ ^ 2 + ‖ψ ((1, 0), 1)‖ ^ 2 +
        ‖ψ ((1, 1), 0)‖ ^ 2 + ‖ψ ((1, 1), 1)‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  linarith [hψ, hexp, sq_nonneg ‖ψ ((0, 1), 1)‖, sq_nonneg ‖ψ ((1, 0), 0)‖]

private lemma singletOverlap_one_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (σ : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) (∑ i ∈ s, c i • σ i) =
      ∑ i ∈ s, c i * singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [singletOverlap_def]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [singletOverlap_def, Matrix.one_kronecker_one, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, map_add, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]

private lemma marginalAB_sum_smul_geom {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (σ : ι → Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) :
    marginalAB (∑ i ∈ s, c i • σ i) = ∑ i ∈ s, c i • marginalAB (σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, marginalAB_add,
      marginalAB_smul, ih]

private lemma marginalAC_sum_smul_geom {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (σ : ι → Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) :
    marginalAC (∑ i ∈ s, c i • σ i) = ∑ i ∈ s, c i • marginalAC (σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, marginalAC_add,
      marginalAC_smul, ih]

private lemma singletOverlap_one_linComb_le_of_ketVec {a b bound : ℝ}
    (hpure : ∀ ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ, (∑ p, ‖ψ p‖ ^ 2 = 1) →
      a * singletOverlap 1 (marginalAB (ketVec ψ)) +
        b * singletOverlap 1 (marginalAC (ketVec ψ)) ≤ bound)
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    a * singletOverlap 1 (marginalAB ρ) + b * singletOverlap 1 (marginalAC ρ) ≤ bound := by
  let m := (Fin 2 × Fin 2) × Fin 2
  have hρH : ρ.IsHermitian := hρ.isHermitian
  set u := hρH.eigenvectorBasis
  set lam := hρH.eigenvalues
  have hpure_norm : ∀ i : m, ∑ p : m, ‖(u i).ofLp p‖ ^ 2 = 1 := fun i ↦ by
    rw [← EuclideanSpace.norm_sq_eq (u i), u.orthonormal.norm_eq_one i, one_pow]
  have hdecomp : ρ = ∑ i : m, lam i • ketVec (fun p ↦ (u i).ofLp p) := by
    ext r c
    conv_lhs => rw [hρH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [Matrix.sum_apply, Matrix.smul_apply, ketVec_apply,
      RCLike.real_smul_eq_coe_mul, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hur : (hρH.eigenvectorUnitary : Matrix m m ℂ) r i = (u i).ofLp r := rfl
    have huc : (star (hρH.eigenvectorUnitary : Matrix m m ℂ)) i c = star ((u i).ofLp c) := rfl
    rw [hur, huc]; ring
  have hsum_lam : ∑ i : m, lam i = 1 := by
    have htr : ρ.trace = ∑ i : m, (lam i : ℂ) := by
      conv_lhs => rw [hρH.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
        Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    have hre := congrArg RCLike.re (hρ.trace.symm.trans htr)
    simpa only [RCLike.one_re, map_sum, RCLike.re_to_complex, Complex.ofReal_re] using hre.symm
  have hAB : marginalAB ρ = ∑ i : m, lam i • marginalAB (ketVec (fun p ↦ (u i).ofLp p)) := by
    rw [hdecomp, marginalAB_sum_smul_geom]
  have hAC : marginalAC ρ = ∑ i : m, lam i • marginalAC (ketVec (fun p ↦ (u i).ofLp p)) := by
    rw [hdecomp, marginalAC_sum_smul_geom]
  rw [hAB, hAC, singletOverlap_one_sum_smul, singletOverlap_one_sum_smul, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  calc ∑ i : m, (a * (lam i * singletOverlap 1 (marginalAB (ketVec fun p ↦ (u i).ofLp p))) +
        b * (lam i * singletOverlap 1 (marginalAC (ketVec fun p ↦ (u i).ofLp p))))
      = ∑ i : m, lam i * (a * singletOverlap 1 (marginalAB (ketVec fun p ↦ (u i).ofLp p)) +
          b * singletOverlap 1 (marginalAC (ketVec fun p ↦ (u i).ofLp p))) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : m, lam i * bound :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hpure _ (hpure_norm i)) (hρ.posSemidef.eigenvalues_nonneg i)
    _ = bound := by rw [← Finset.sum_mul, hsum_lam, one_mul]

private lemma conjTranspose_mul_maxEntangled_eq_transpose (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ((U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * maxEntangledState (Fin 2) *
      (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Uᵀ)ᴴ * maxEntangledState (Fin 2) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Uᵀ)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Matrix.one_apply, maxEntangledState_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.isValue, and_true, (by decide : ¬((0 : Fin 2) = 1)),
    (by decide : ¬((1 : Fin 2) = 0)), and_false, ↓reduceIte, zero_mul, mul_zero, add_zero,
    zero_add, star_mul]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp

private lemma trace_maxEntangled_mul_conj (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (maxEntangledState (Fin 2) * (A * B * Aᴴ)).trace =
      ((Aᴴ * maxEntangledState (Fin 2) * A) * B).trace := by
  calc (maxEntangledState (Fin 2) * (A * B * Aᴴ)).trace
      = ((maxEntangledState (Fin 2) * (A * B)) * Aᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Aᴴ * (maxEntangledState (Fin 2) * (A * B))).trace :=
        Matrix.trace_mul_comm (maxEntangledState (Fin 2) * (A * B)) Aᴴ
    _ = ((Aᴴ * maxEntangledState (Fin 2) * A) * B).trace := by
        simp only [Matrix.mul_assoc]

private lemma singletOverlap_eq_one_conj_transpose (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    singletOverlap (U : Matrix (Fin 2) (Fin 2) ℂ) σ =
      singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) * σ *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ)ᴴ) := by
  simp only [singletOverlap_def, Matrix.one_kronecker_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  congr 1
  rw [trace_maxEntangled_mul_conj ((U : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) σ,
    trace_maxEntangled_mul_conj (1 ⊗ₖ (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) σ,
    conjTranspose_mul_maxEntangled_eq_transpose]

private lemma marginalAB_conj_one_kronecker_pair
    {VB VC : Matrix (Fin 2) (Fin 2) ℂ} (hVC : VCᴴ * VC = 1)
    (ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) :
    marginalAB ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ VB) ⊗ₖ VC) * ρ *
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ VB) ⊗ₖ VC)ᴴ) =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ VB) * marginalAB ρ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ VB)ᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [marginalAB_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  conv_rhs => simp only [Finset.mul_sum, Finset.sum_mul]
  have hterm (c : Fin 2) :
      (∑ a'' : Fin 2, ∑ b'' : Fin 2, ∑ c'' : Fin 2,
        (∑ a' : Fin 2, ∑ b' : Fin 2, ∑ c' : Fin 2,
          (1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a' * VB b₁ b' * VC c c' *
            ρ ((a', b'), c') ((a'', b''), c'')) *
          star ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ a'' * VB b₂ b'' * VC c c'')) =
        ∑ a'' : Fin 2, ∑ b'' : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2, ∑ c' : Fin 2, ∑ c'' : Fin 2,
          VC c c' * star (VC c c'') *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a' * VB b₁ b' *
              ρ ((a', b'), c') ((a'', b''), c'') *
              star ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ a'' * VB b₂ b'')) := by
    refine Finset.sum_congr rfl fun a'' _ ↦ Finset.sum_congr rfl fun b'' _ ↦ ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun c'' _ ↦ ?_
    simp only [star_mul]; ring
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a'' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b'' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [Finset.sum_comm]
  have hstep : ∀ c'' : Fin 2,
      (∑ c : Fin 2, VC c c' * star (VC c c'') *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a' * VB b₁ b' *
            ρ ((a', b'), c') ((a'', b''), c'') *
            star ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ a'' * VB b₂ b''))) =
        (VCᴴ * VC) c'' c' *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a' * VB b₁ b' *
            ρ ((a', b'), c') ((a'', b''), c'') *
            star ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ a'' * VB b₂ b'')) := fun c'' ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by simp only [Matrix.conjTranspose_apply]; ring
  rw [Finset.sum_congr rfl fun c'' _ ↦ hstep c'', hVC]
  exact (Finset.sum_eq_single_of_mem c' (Finset.mem_univ _) fun c'' _ hc'' ↦ by
    simp [hc'']).trans (by simp)

private lemma marginalAC_conj_one_kronecker_pair
    {VB VC : Matrix (Fin 2) (Fin 2) ℂ} (hVB : VBᴴ * VB = 1)
    (ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) :
    marginalAC ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ VB) ⊗ₖ VC) * ρ *
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ VB) ⊗ₖ VC)ᴴ) =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ VC) * marginalAC ρ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ VC)ᴴ := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  simp only [marginalAC_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  conv_rhs => simp only [Finset.mul_sum, Finset.sum_mul]
  have hterm (b : Fin 2) :
      (∑ a'' : Fin 2, ∑ b'' : Fin 2, ∑ c'' : Fin 2,
        (∑ a' : Fin 2, ∑ b' : Fin 2, ∑ c' : Fin 2,
          (1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a' * VB b b' * VC c₁ c' *
            ρ ((a', b'), c') ((a'', b''), c'')) *
          star ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ a'' * VB b b'' * VC c₂ c'')) =
        ∑ a'' : Fin 2, ∑ c'' : Fin 2, ∑ a' : Fin 2, ∑ c' : Fin 2, ∑ b' : Fin 2, ∑ b'' : Fin 2,
          VB b b' * star (VB b b'') *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a' * VC c₁ c' *
              ρ ((a', b'), c') ((a'', b''), c'') *
              star ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ a'' * VC c₂ c'')) := by
    refine Finset.sum_congr rfl fun a'' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c'' _ ↦ ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    conv_lhs => arg 2; ext b''; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun b'' _ ↦ ?_
    simp only [star_mul]; ring
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a'' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c'' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [Finset.sum_comm]
  have hstep : ∀ b'' : Fin 2,
      (∑ b : Fin 2, VB b b' * star (VB b b'') *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a' * VC c₁ c' *
            ρ ((a', b'), c') ((a'', b''), c'') *
            star ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ a'' * VC c₂ c''))) =
        (VBᴴ * VB) b'' b' *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a' * VC c₁ c' *
            ρ ((a', b'), c') ((a'', b''), c'') *
            star ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ a'' * VC c₂ c'')) := fun b'' ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [Matrix.conjTranspose_apply]; ring
  rw [Finset.sum_congr rfl fun b'' _ ↦ hstep b'', hVB]
  exact (Finset.sum_eq_single_of_mem b' (Finset.mem_univ _) fun b'' _ hb'' ↦ by
    simp [hb'']).trans (by simp)

private lemma singletOverlap_linComb_le_via_transpose {a b bound : ℝ}
    (hpure : ∀ ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ, (∑ p, ‖ψ p‖ ^ 2 = 1) →
      a * singletOverlap 1 (marginalAB (ketVec ψ)) +
        b * singletOverlap 1 (marginalAC (ketVec ψ)) ≤ bound)
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix)
    (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
    a * singletOverlap (U₁ : Matrix (Fin 2) (Fin 2) ℂ) (marginalAB ρ) +
      b * singletOverlap (U₂ : Matrix (Fin 2) (Fin 2) ℂ) (marginalAC ρ) ≤ bound := by
  have htr_unit : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      ((U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = 1 := fun U ↦ by
    have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U.2
    ext i j
    have hij := congr_fun₂ hUU j i
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply, mul_comm, eq_comm] using hij
  let VB : Matrix (Fin 2) (Fin 2) ℂ := (U₁ : Matrix (Fin 2) (Fin 2) ℂ)ᵀ
  let VC : Matrix (Fin 2) (Fin 2) ℂ := (U₂ : Matrix (Fin 2) (Fin 2) ℂ)ᵀ
  have hVB : VBᴴ * VB = 1 := htr_unit U₁
  have hVC : VCᴴ * VC = 1 := htr_unit U₂
  let W : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ VB) ⊗ₖ VC
  have hWW : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hVB, hVC, Matrix.one_kronecker_one]
  let ρ' := W * ρ * Wᴴ
  have hρ' : ρ'.IsDensityMatrix := hρ.conj_of_conjTranspose_mul_self hWW
  rw [singletOverlap_eq_one_conj_transpose U₁, singletOverlap_eq_one_conj_transpose U₂,
    ← marginalAB_conj_one_kronecker_pair hVC ρ, ← marginalAC_conj_one_kronecker_pair hVB ρ]
  exact singletOverlap_one_linComb_le_of_ketVec hpure hρ'

/-- Sharp three-qubit singlet-fraction monogamy inequality: for every three-qubit density matrix
`ρ`, `maxSingletFraction (marginalAB ρ) + maxSingletFraction (marginalAC ρ) ≤ 3 / 2`. -/
theorem maxSingletFraction_add_le_three_halves
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    maxSingletFraction (marginalAB ρ) + maxSingletFraction (marginalAC ρ) ≤ 3 / 2 := by
  obtain ⟨U₁, hU₁⟩ := exists_unitaryGroup_singletOverlap_eq_maxSingletFraction (marginalAB ρ)
  obtain ⟨U₂, hU₂⟩ := exists_unitaryGroup_singletOverlap_eq_maxSingletFraction (marginalAC ρ)
  rw [← hU₁, ← hU₂]
  have hpure : ∀ ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ, (∑ p, ‖ψ p‖ ^ 2 = 1) →
      1 * singletOverlap 1 (marginalAB (ketVec ψ)) +
        1 * singletOverlap 1 (marginalAC (ketVec ψ)) ≤ 3 / 2 := by
    intro ψ hψ
    have hAB := two_mul_singletOverlap_one_marginalAB_ketVec ψ
    have hAC := two_mul_singletOverlap_one_marginalAC_ketVec ψ
    have h0 := norm_sq_triple_three (ψ ((0, 0), 0)) (ψ ((1, 1), 0)) (ψ ((1, 0), 1))
    have h1 := norm_sq_triple_three (ψ ((1, 1), 1)) (ψ ((0, 0), 1)) (ψ ((0, 1), 0))
    have hadd : ‖ψ ((0, 0), 1) + ψ ((1, 1), 1)‖ = ‖ψ ((1, 1), 1) + ψ ((0, 0), 1)‖ := by
      rw [add_comm]
    rw [hadd] at hAB
    have h6 := six_coords_norm_sq_le_one ψ hψ
    linarith
  simpa only [one_mul] using singletOverlap_linComb_le_via_transpose hpure hρ U₁ U₂

/-- Asymmetric three-qubit singlet-fraction monogamy inequality: for every three-qubit density
matrix `ρ`, `2 * maxSingletFraction (marginalAB ρ) + maxSingletFraction (marginalAC ρ) ≤ 12 / 5`.
-/
theorem two_mul_maxSingletFraction_add_le
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    2 * maxSingletFraction (marginalAB ρ) + maxSingletFraction (marginalAC ρ) ≤ 12 / 5 := by
  obtain ⟨U₁, hU₁⟩ := exists_unitaryGroup_singletOverlap_eq_maxSingletFraction (marginalAB ρ)
  obtain ⟨U₂, hU₂⟩ := exists_unitaryGroup_singletOverlap_eq_maxSingletFraction (marginalAC ρ)
  rw [← hU₁, ← hU₂]
  have hpure : ∀ ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ, (∑ p, ‖ψ p‖ ^ 2 = 1) →
      2 * singletOverlap 1 (marginalAB (ketVec ψ)) +
        1 * singletOverlap 1 (marginalAC (ketVec ψ)) ≤ 12 / 5 := by
    intro ψ hψ
    have hAB := two_mul_singletOverlap_one_marginalAB_ketVec ψ
    have hAC := two_mul_singletOverlap_one_marginalAC_ketVec ψ
    have h0 := norm_sq_triple_twentyFour_fifths (ψ ((0, 0), 0)) (ψ ((1, 1), 0)) (ψ ((1, 0), 1))
    have h1 := norm_sq_triple_twentyFour_fifths (ψ ((1, 1), 1)) (ψ ((0, 0), 1)) (ψ ((0, 1), 0))
    have hadd : ‖ψ ((0, 0), 1) + ψ ((1, 1), 1)‖ = ‖ψ ((1, 1), 1) + ψ ((0, 0), 1)‖ := by
      rw [add_comm]
    rw [hadd] at hAB
    have h6 := six_coords_norm_sq_le_one ψ hψ
    linarith
  simpa only [one_mul] using singletOverlap_linComb_le_via_transpose hpure hρ U₁ U₂

/-- Linear monogamy bound `q₁(ρ_AB) + q₂(ρ_AC) ≤ 1` for every three-qubit density matrix `ρ`. -/
theorem q1TeleAdvantage_add_q2CloneAdvantage_le_one
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    q1TeleAdvantage (marginalAB ρ) + q2CloneAdvantage (marginalAC ρ) ≤ 1 := by
  have hd : 2 ≤ Fintype.card (Fin 2) := by decide
  have h1_le : q1TeleAdvantage (marginalAB ρ) ≤ 1 :=
    q1TeleAdvantage_le_one hd (IsDensityMatrix.marginalAB hρ)
  have h2_le : q2CloneAdvantage (marginalAC ρ) ≤ 1 :=
    q2CloneAdvantage_le_one hd (IsDensityMatrix.marginalAC hρ)
  rcases eq_or_lt_of_le (q1TeleAdvantage_nonneg (marginalAB ρ)) with hq1_zero | hq1_pos
  · linarith
  rcases eq_or_lt_of_le (q2CloneAdvantage_nonneg (marginalAC ρ)) with hq2_zero | hq2_pos
  · linarith
  have hq1_eq : q1TeleAdvantage (marginalAB ρ) = 2 * maxSingletFraction (marginalAB ρ) - 1 := by
    rw [q1TeleAdvantage_def, Fintype.card_fin] at hq1_pos ⊢
    rw [Nat.cast_ofNat, (by norm_num : (2 : ℝ) - 1 = 1), div_one] at hq1_pos ⊢
    exact max_eq_right (le_of_lt ((lt_max_iff.mp hq1_pos).resolve_left (lt_irrefl 0)))
  have hq2_eq : q2CloneAdvantage (marginalAC ρ) = 2 * maxSingletFraction (marginalAC ρ) - 1 := by
    rw [q2CloneAdvantage_def, q1TeleAdvantage_def, Fintype.card_fin] at hq2_pos ⊢
    rw [Nat.cast_ofNat, (by norm_num : (2 : ℝ) - 1 = 1), div_one] at hq2_pos ⊢
    exact max_eq_right (le_of_lt ((lt_max_iff.mp hq2_pos).resolve_left (lt_irrefl 0)))
  linarith [maxSingletFraction_add_le_three_halves hρ]

/-- Complete characterization of QIRC boundary saturation on three qubits: for any three-qubit
density matrix `ρ` and Hermitian observable `H`, `resourceNorm H ρ = 1` holds if and only if
`resourceProfile H ρ` is one of the three axis-aligned corners `(1, 0, 0)`, `(0, 1, 0)`, or
`(0, 0, 1)`. -/
theorem resourceNorm_eq_one_iff_axis_corner
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    resourceNorm H ρ = 1 ↔
      resourceProfile H ρ = (1, 0, 0) ∨
        resourceProfile H ρ = (0, 1, 0) ∨
        resourceProfile H ρ = (0, 0, 1) := by
  constructor
  · intro hsat
    rw [resourceNorm_def] at hsat
    have hq1_nn : 0 ≤ q1TeleAdvantage (marginalAB ρ) := q1TeleAdvantage_nonneg _
    have hq2_nn : 0 ≤ q2CloneAdvantage (marginalAC ρ) := q2CloneAdvantage_nonneg _
    rcases q1_sq_add_q2_sq_add_q3_eq_one_imp_q3_zero_or_one hρ hH hsat with hq3_0 | hq3_1
    · have hsq12 : q1TeleAdvantage (marginalAB ρ) ^ 2 + q2CloneAdvantage (marginalAC ρ) ^ 2 = 1 :=
        by rw [hq3_0] at hsat; linarith
      have hlin12 := q1TeleAdvantage_add_q2CloneAdvantage_le_one hρ
      have hprod_le : 2 * (q1TeleAdvantage (marginalAB ρ) * q2CloneAdvantage (marginalAC ρ)) ≤ 0 :=
        by
          have hsq_le :
              (q1TeleAdvantage (marginalAB ρ) + q2CloneAdvantage (marginalAC ρ)) ^ 2 ≤ 1 := by
            nlinarith
          nlinarith
      have hprod_zero : q1TeleAdvantage (marginalAB ρ) * q2CloneAdvantage (marginalAC ρ) = 0 :=
        le_antisymm (by linarith) (mul_nonneg hq1_nn hq2_nn)
      rcases mul_eq_zero.mp hprod_zero with hq1_0 | hq2_0
      · have hq2_1 : q2CloneAdvantage (marginalAC ρ) = 1 := by nlinarith
        exact Or.inr (Or.inl (by rw [resourceProfile_def, hq1_0, hq2_1, hq3_0]))
      · have hq1_1 : q1TeleAdvantage (marginalAB ρ) = 1 := by nlinarith
        exact Or.inl (by rw [resourceProfile_def, hq1_1, hq2_0, hq3_0])
    · have hq1_0 : q1TeleAdvantage (marginalAB ρ) = 0 := by nlinarith
      have hq2_0 : q2CloneAdvantage (marginalAC ρ) = 0 := by nlinarith
      exact Or.inr (Or.inr (by rw [resourceProfile_def, hq1_0, hq2_0, hq3_1]))
  · intro hcorner
    rw [resourceNorm_def]
    rcases hcorner with h1 | h2 | h3
    · rw [resourceProfile_def] at h1
      rcases Prod.mk.inj h1 with ⟨hq1, h23⟩
      rcases Prod.mk.inj h23 with ⟨hq2, hq3⟩
      rw [hq1, hq2, hq3]; norm_num
    · rw [resourceProfile_def] at h2
      rcases Prod.mk.inj h2 with ⟨hq1, h23⟩
      rcases Prod.mk.inj h23 with ⟨hq2, hq3⟩
      rw [hq1, hq2, hq3]; norm_num
    · rw [resourceProfile_def] at h3
      rcases Prod.mk.inj h3 with ⟨hq1, h23⟩
      rcases Prod.mk.inj h23 with ⟨hq2, hq3⟩
      rw [hq1, hq2, hq3]; norm_num

end BoundarySaturation

end Papers.arxiv_2506_11741
