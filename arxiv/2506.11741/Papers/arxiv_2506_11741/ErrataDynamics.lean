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

public import Papers.arxiv_2506_11741.Dynamics
public import Papers.arxiv_2506_11741.Errata

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Dynamical and Symmetry Counterexamples in Edmondson (arXiv:2506.11741v1)

This module constructs explicit finite-dimensional completely positive trace-preserving (CPTP)
channels, global entangling unitaries in `coherenceSymmetryGroup`, smooth symmetry-group
trajectories, and norm-preserving operations illustrating the dynamical statement discrepancies in
Justin K. Edmondson's *Quantum Resource Complementarity in Finite-Dimensional Systems*
(`arXiv:2506.11741v1`) under standard Lean axioms.

All constructions are stated directly on the shared `Matrix.IsCPTP`, `IsGeneratorCovariant`,
`localSuperopA`, `coherenceSymmetryGroup`, and `resourceNorm` carriers from `Dynamics` and
`Channels`.

## Main declarations

- **Local CPTP coherence creation and hidden-entanglement activation**:
  `resetPlusSuperop`, `erratum_cor3_reset_creates_coherence`, `ampDampSuperop`, `hiddenEntKet`,
  `hiddenEntAB`, `hiddenEntState`, `q1TeleAdvantage_hiddenEntAB`, and
  `erratum_cor3_amplitudeDamping_activates_q1`.
- **Entangling global unitaries in `coherenceSymmetryGroup` and partial trace of unitaries**:
  `cnotBCMatrix`, `cnotBCUnitary`, `erratum_thm2_cnotBC_breaks_qiri`, `cnotBCTrajectory`,
  `erratum_thm2_smooth_trajectory_deriv_ne_zero`, and
  `erratum_thm2_partialTrace_unitary_not_unitary`.
- **Norm-preserving non-unitary and symmetry-breaking unitary channels**:
  `dephaseZSuperop`, `erratum_p1_dephasing_preserves_norm_not_unitary`, `fin3SubspaceResetSuperop`,
  `erratum_p1_nonunitary_preserves_positive_norm_fin3`, `pauliXUnitary`, `pauliXConjSuperop`, and
  `erratum_p1_pauliX_preserves_all_norms_not_in_symmetryGroup`.

## Source correspondence

Corresponds to `QRC_Finite_Dimensional_Case.tex`:
- Section 4 (`\label{S4}`, Corollary `\ref{C3}`): `resetPlusSuperop`,
  `erratum_cor3_reset_creates_coherence`, `ampDampSuperop`, `hiddenEntState`, and
  `erratum_cor3_amplitudeDamping_activates_q1`.
- Section 5 (`\label{S5}`, Theorem `\ref{T2}`, Eq. `\eqref{InfoConserved}`, Eq.
  `\eqref{InfoSymGroup}`): `cnotBCUnitary`, `erratum_thm2_cnotBC_breaks_qiri`, `cnotBCTrajectory`,
  `erratum_thm2_smooth_trajectory_deriv_ne_zero`, and
  `erratum_thm2_partialTrace_unitary_not_unitary`.
- Section 5 (`\label{S5}`, Principle `\ref{P1}`, item 3): `dephaseZSuperop`,
  `erratum_p1_dephasing_preserves_norm_not_unitary`, `fin3SubspaceResetSuperop`,
  `erratum_p1_nonunitary_preserves_positive_norm_fin3`, `pauliXConjSuperop`, and
  `erratum_p1_pauliX_preserves_all_norms_not_in_symmetryGroup`.

## Formalization Notes

Documents statement discrepancies 4, 5, and 6 catalogued in `README.md#formalization-notes` for
`arXiv:2506.11741v1`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2506_11741

/-! ### Section 1: Shared Matrix, Marginal, and Singlet-Overlap Helpers -/

section Helpers

private lemma inv_sqrt_two_mul_self_ed :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]

private lemma inv_sqrt_two_sq_ed : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 2⁻¹ := by
  rw [sq, inv_sqrt_two_mul_self_ed]

private lemma mul_ketVec_mul_conjTranspose {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (ψ : m → ℂ) : A * ketVec ψ * Aᴴ = ketVec (A *ᵥ ψ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ketVec_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma singletOverlap_add_ed {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (ρ₁ ρ₂ : Matrix (d × d) (d × d) ℂ) :
    singletOverlap U (ρ₁ + ρ₂) = singletOverlap U ρ₁ + singletOverlap U ρ₂ := by
  rw [singletOverlap_def, singletOverlap_def, singletOverlap_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, map_add]

private lemma singletOverlap_smul_ed {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (c : ℝ) (ρ : Matrix (d × d) (d × d) ℂ) :
    singletOverlap U (c • ρ) = c * singletOverlap U ρ := by
  rw [singletOverlap_def, singletOverlap_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]

private lemma singletOverlap_ketVec_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 × Fin 2 → ℂ) :
    singletOverlap M (ketVec ψ) = (1 / 2 : ℝ) *
      ‖M 0 0 * ψ (0, 0) + M 0 1 * ψ (1, 0) + M 1 0 * ψ (0, 1) + M 1 1 * ψ (1, 1)‖ ^ 2 := by
  set W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  set φ : Fin 2 × Fin 2 → ℂ := W *ᵥ ψ
  set s : ℂ := M 0 0 * ψ (0, 0) + M 0 1 * ψ (1, 0) + M 1 0 * ψ (0, 1) + M 1 1 * ψ (1, 1)
  have hφ00 : φ (0, 0) = M 0 0 * ψ (0, 0) + M 0 1 * ψ (1, 0) := by
    simp [φ, W, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have hφ11 : φ (1, 1) = M 1 0 * ψ (0, 1) + M 1 1 * ψ (1, 1) := by
    simp [φ, W, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have hs_eq : φ (0, 0) + φ (1, 1) = s := by rw [hφ00, hφ11]; dsimp only [s]; ring
  have htr : (maxEntangledState (Fin 2) * ketVec φ).trace = (2⁻¹ : ℂ) * (s * star s) := by
    rw [← hs_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, maxEntangledState_apply,
      ketVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat,
      Complex.ofReal_ofNat, Fin.isValue, and_self, ↓reduceIte,
      (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)), and_false, false_and,
      zero_mul, add_zero, zero_add, star_add]
    ring
  have hss : s * star s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [singletOverlap_def, mul_ketVec_mul_conjTranspose W ψ, htr, hss]
  have hc : (2⁻¹ : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ) = (((1 / 2 : ℝ) * ‖s‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc, RCLike.re_to_complex, Complex.ofReal_re]

private lemma marginalAB_kronecker_right_ed {dA dB dC : Type*} [Fintype dC]
    (AB : Matrix (dA × dB) (dA × dB) ℂ) {C : Matrix dC dC ℂ} (hC : C.trace = 1) :
    marginalAB (AB ⊗ₖ C) = AB := by
  ext i j; rw [marginalAB_apply]
  simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  change AB i j * C.trace = AB i j; rw [hC, mul_one]

private lemma marginalAC_kronecker_right_ed {dA dB dC : Type*} [Fintype dB]
    (AB : Matrix (dA × dB) (dA × dB) ℂ) (C : Matrix dC dC ℂ) :
    marginalAC (AB ⊗ₖ C) = AB.partialTraceRight ⊗ₖ C := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩; rw [marginalAC_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.partialTraceRight_apply, Finset.sum_mul]

private lemma marginalAC_kronecker_triple_ed {dA dB dC : Type*} [Fintype dB]
    (A : Matrix dA dA ℂ) {B : Matrix dB dB ℂ} (hB : B.trace = 1) (C : Matrix dC dC ℂ) :
    marginalAC ((A ⊗ₖ B) ⊗ₖ C) = A ⊗ₖ C := by
  rw [marginalAC_kronecker_right_ed]
  congr 1; ext a₁ a₂
  simp only [Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  change A a₁ a₂ * B.trace = A a₁ a₂; rw [hB, mul_one]

private lemma marginalA_kronecker_triple_ed {dA dB dC : Type*} [Fintype dB] [Fintype dC]
    (A : Matrix dA dA ℂ) {B : Matrix dB dB ℂ} (hB : B.trace = 1)
    {C : Matrix dC dC ℂ} (hC : C.trace = 1) : marginalA ((A ⊗ₖ B) ⊗ₖ C) = A := by
  ext a₁ a₂; rw [marginalA_apply]
  have htrC : ∑ c : dC, C c c = 1 := hC
  have htrB : ∑ b : dB, B b b = 1 := hB
  simp only [Matrix.kroneckerMap_apply, mul_assoc, ← Finset.mul_sum, htrC, mul_one, htrB]

private lemma localSuperopA_kronecker_triple_ed {dA dB dC : Type*}
    (Φ : Module.End ℂ (Matrix dA dA ℂ))
    (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) (C : Matrix dC dC ℂ) :
    localSuperopA dB dC Φ ((A ⊗ₖ B) ⊗ₖ C) = ((Φ A ⊗ₖ B) ⊗ₖ C) := by
  ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩; rw [localSuperopA_apply]
  have hsl : (Matrix.of fun x y : dA ↦ ((A ⊗ₖ B) ⊗ₖ C) ((x, b₁), c₁) ((y, b₂), c₂)) =
      (B b₁ b₂ * C c₁ c₂) • A := by
    ext x y; simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsl, map_smul]; simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring

private lemma resourceNorm_basis000State_pauliZ :
    resourceNorm (TauCeti.pauli ![0, 0, 1]) basis000State = 0 := by
  have htr : basis00Matrix.trace = 1 := isDensityMatrix_basis00Matrix.trace
  have hmAB : marginalAB basis000State = basis00Matrix ⊗ₖ basis00Matrix := by
    rw [basis000State_def]; exact marginalAB_kronecker_right_ed _ htr
  have hmAC : marginalAC basis000State = basis00Matrix ⊗ₖ basis00Matrix := by
    rw [basis000State_def]; exact marginalAC_kronecker_triple_ed basis00Matrix htr basis00Matrix
  have hmA : marginalA basis000State = basis00Matrix := by
    rw [basis000State_def]; exact marginalA_kronecker_triple_ed basis00Matrix htr htr
  have hdiag : basis00Matrix = Matrix.diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [basis00Matrix_apply]
  rw [resourceNorm_def, hmAB, hmAC, hmA,
    q1TeleAdvantage_product_zero isDensityMatrix_basis00Matrix isDensityMatrix_basis00Matrix,
    q2CloneAdvantage_product_zero isDensityMatrix_basis00Matrix isDensityMatrix_basis00Matrix,
    hdiag, q3Coherence_diagonal_pauliZ 1 0]
  norm_num

private lemma unitary_fin2_col_row_norm_sq (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ ^ 2 + ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 1 ∧
      ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 + ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 1 ∧
      ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 + ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 = 1 := by
  have hcol : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hrow : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hstar_self : ∀ z : ℂ, RCLike.re (star z * z) = ‖z‖ ^ 2 := fun z ↦ by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      RCLike.re_to_complex, Complex.ofReal_re]
  have hself_star : ∀ z : ℂ, RCLike.re (z * star z) = ‖z‖ ^ 2 := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      RCLike.re_to_complex, Complex.ofReal_re]
  have hc1 := congrArg RCLike.re (congr_fun₂ hcol 1 1)
  have hr1 := congrArg RCLike.re (congr_fun₂ hrow 1 1)
  have hc0 := congrArg RCLike.re (congr_fun₂ hcol 0 0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    map_add, hstar_self, hself_star, RCLike.one_re] at hc1 hr1 hc0
  exact ⟨hc1, hr1, hc0⟩

end Helpers

/-! ### Section 2: Discrepancy 4 — Local CPTP Coherence Creation and Entanglement Activation -/

section Discrepancy4

/-- Single-qubit state-preparation CPTP superoperator resetting every input operator `σ` to
`Tr(σ) |+⟩⟨+|` via Kraus operators `|+⟩⟨0|` and `|+⟩⟨1|`. -/
def resetPlusSuperop : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  krausSuperop
    ![Matrix.of (fun i j : Fin 2 ↦ ketPlus i * star (ket0 j)),
      Matrix.of (fun i j : Fin 2 ↦ ketPlus i * star (ket1 j))]

theorem resetPlusSuperop_def :
    resetPlusSuperop =
      krausSuperop
        ![Matrix.of (fun i j : Fin 2 ↦ ketPlus i * star (ket0 j)),
          Matrix.of (fun i j : Fin 2 ↦ ketPlus i * star (ket1 j))] := by rfl

/-- Applying the local state-preparation CPTP map `resetPlusSuperop` to subsystem `A` of the
computational product state `basis000State` strictly increases `resourceNorm` relative to Pauli-Z
from `0` to `1`. -/
theorem erratum_cor3_reset_creates_coherence :
    Matrix.IsCPTP resetPlusSuperop ∧
      basis000State.IsDensityMatrix ∧
      resourceNorm (TauCeti.pauli ![0, 0, 1]) basis000State = 0 ∧
      resourceNorm (TauCeti.pauli ![0, 0, 1])
        (localSuperopA (Fin 2) (Fin 2) resetPlusSuperop basis000State) = 1 := by
  have hcptp : Matrix.IsCPTP resetPlusSuperop := by
    rw [resetPlusSuperop_def, isCPTP_krausSuperop_iff, Fin.sum_univ_two]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, ketPlus_apply, ket0_apply, ket1_apply, inv_sqrt_two_mul_self_ed]
  have hreset0 : resetPlusSuperop basis00Matrix = ketPlusState := by
    rw [resetPlusSuperop_def, krausSuperop_apply, Fin.sum_univ_two]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, basis00Matrix_apply, ketPlusState_apply, ketPlus_apply, ket0_apply,
        ket1_apply]
  have hloc : localSuperopA (Fin 2) (Fin 2) resetPlusSuperop basis000State = plus00State := by
    rw [basis000State_def, localSuperopA_kronecker_triple_ed, hreset0, ← plus00State_def]
  have htr : basis00Matrix.trace = 1 := isDensityMatrix_basis00Matrix.trace
  have hmAB : marginalAB plus00State = ketPlusState ⊗ₖ basis00Matrix := by
    rw [plus00State_def]; exact marginalAB_kronecker_right_ed _ htr
  have hmAC : marginalAC plus00State = ketPlusState ⊗ₖ basis00Matrix := by
    rw [plus00State_def]; exact marginalAC_kronecker_triple_ed ketPlusState htr basis00Matrix
  have hmA : marginalA plus00State = ketPlusState := by
    rw [plus00State_def]; exact marginalA_kronecker_triple_ed ketPlusState htr htr
  refine ⟨hcptp, isDensityMatrix_basis000State, resourceNorm_basis000State_pauliZ, ?_⟩
  rw [hloc, resourceNorm_def, hmAB, hmAC, hmA,
    q1TeleAdvantage_product_zero isDensityMatrix_ketPlusState isDensityMatrix_basis00Matrix,
    q2CloneAdvantage_product_zero isDensityMatrix_ketPlusState isDensityMatrix_basis00Matrix,
    q3Coherence_ketPlusState_pauliZ]
  norm_num

/-- Single-qubit amplitude-damping CPTP superoperator with damping parameter `γ = 9 / 25` and
Kraus operators `diag(1, 4 / 5)` and `(3 / 5) |0⟩⟨1|`. -/
def ampDampSuperop : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  krausSuperop
    ![Matrix.diagonal ![(1 : ℂ), (4 / 5 : ℂ)],
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (3 / 5 : ℂ) else 0)]

theorem ampDampSuperop_def :
    ampDampSuperop =
      krausSuperop
        ![Matrix.diagonal ![(1 : ℂ), (4 / 5 : ℂ)],
          Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (3 / 5 : ℂ) else 0)] := by rfl

/-- Asymmetrically entangled two-qubit state vector `(4 / 5) |01⟩ + (3 / 5) |10⟩`. -/
def hiddenEntKet : Fin 2 × Fin 2 → ℂ :=
  fun p ↦ if p = (0, 1) then (4 / 5 : ℂ) else if p = (1, 0) then (3 / 5 : ℂ) else 0

theorem hiddenEntKet_def :
    hiddenEntKet =
      fun p : Fin 2 × Fin 2 ↦
        if p = (0, 1) then (4 / 5 : ℂ) else if p = (1, 0) then (3 / 5 : ℂ) else 0 := by rfl

@[simp, grind =]
theorem hiddenEntKet_apply (p : Fin 2 × Fin 2) :
    hiddenEntKet p =
      if p = (0, 1) then (4 / 5 : ℂ) else if p = (1, 0) then (3 / 5 : ℂ) else 0 := by rfl

/-- Rank-two two-qubit density matrix `(25 / 49) |ψ⟩⟨ψ| + (24 / 49) |11⟩⟨11|` whose maximal
singlet fraction is bounded by the classical benchmark `1 / 2` prior to local damping. -/
def hiddenEntAB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (25 / 49 : ℝ) • ketVec hiddenEntKet +
    (24 / 49 : ℝ) • ketVec (fun p ↦ if p = (1, 1) then 1 else 0)

theorem hiddenEntAB_def :
    hiddenEntAB =
      (25 / 49 : ℝ) • ketVec hiddenEntKet +
        (24 / 49 : ℝ) • ketVec (fun p ↦ if p = (1, 1) then 1 else 0) := by rfl

/-- Three-qubit density matrix `hiddenEntAB ⊗ₖ |0⟩⟨0|` exhibiting hidden teleportation advantage
under local amplitude damping on subsystem `A`. -/
def hiddenEntState : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  hiddenEntAB ⊗ₖ basis00Matrix

theorem hiddenEntState_def : hiddenEntState = hiddenEntAB ⊗ₖ basis00Matrix := by rfl

private lemma isDensityMatrix_hiddenEntAB : hiddenEntAB.IsDensityMatrix := by
  rw [hiddenEntAB_def]
  have h1 : (ketVec hiddenEntKet).IsDensityMatrix :=
    isDensityMatrix_ketVec (by simp [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num)
  have h2 : (ketVec (fun p : Fin 2 × Fin 2 ↦ if p = (1, 1) then (1 : ℂ) else 0)).IsDensityMatrix :=
    isDensityMatrix_ketVec (by simp [Fintype.sum_prod_type, Fin.sum_univ_two])
  exact Matrix.convex_setOf_isDensityMatrix h1 h2 (by norm_num) (by norm_num) (by norm_num)

/-- Every local unitary singlet overlap of `hiddenEntAB` is at most `1 / 2`, so its normalized
teleportation fidelity advantage `q1TeleAdvantage hiddenEntAB` vanishes. -/
theorem q1TeleAdvantage_hiddenEntAB : q1TeleAdvantage hiddenEntAB = 0 := by
  have hover_le : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      singletOverlap (U : Matrix (Fin 2) (Fin 2) ℂ) hiddenEntAB ≤ 1 / 2 := by
    intro U
    obtain ⟨hc1, hr1, _⟩ := unitary_fin2_col_row_norm_sq U
    set u₀₁ : ℝ := ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖
    set u₁₀ : ℝ := ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖
    set c : ℝ := ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2
    have hs1 : singletOverlap (U : Matrix (Fin 2) (Fin 2) ℂ) (ketVec hiddenEntKet) ≤
        (1 / 2 : ℝ) * ((49 / 25 : ℝ) * (1 - c)) := by
      rw [singletOverlap_ketVec_fin2]
      simp only [hiddenEntKet_apply, Fin.isValue, Prod.mk.injEq,
        (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
        and_false, false_and, and_self, ↓reduceIte, mul_zero, zero_add, add_zero]
      have htri : ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (3 / 5 : ℂ) +
          (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (4 / 5 : ℂ)‖ ≤
          (3 / 5 : ℝ) * u₀₁ + (4 / 5 : ℝ) * u₁₀ := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul]
        have h35 : ‖(3 / 5 : ℂ)‖ = (3 / 5 : ℝ) := by norm_num
        have h45 : ‖(4 / 5 : ℂ)‖ = (4 / 5 : ℝ) := by norm_num
        rw [h35, h45]; linarith
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : ((3 / 5 : ℝ) * u₀₁ + (4 / 5 : ℝ) * u₁₀) ^ 2 ≤ (49 / 25 : ℝ) * (1 - c) := by
        nlinarith [sq_nonneg (u₀₁ - u₁₀), hc1, hr1]
      linarith
    have hs2 : singletOverlap (U : Matrix (Fin 2) (Fin 2) ℂ)
        (ketVec (fun p : Fin 2 × Fin 2 ↦ if p = (1, 1) then 1 else 0)) = (1 / 2 : ℝ) * c := by
      rw [singletOverlap_ketVec_fin2]; simp [c]
    rw [hiddenEntAB_def, singletOverlap_add_ed, singletOverlap_smul_ed, singletOverlap_smul_ed, hs2]
    linarith [hs1, sq_nonneg ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖]
  have hfmax : maxSingletFraction hiddenEntAB ≤ 1 / 2 := by
    rw [maxSingletFraction_def]
    refine csSup_le ⟨singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) hiddenEntAB, 1, rfl⟩ ?_
    rintro r ⟨U, rfl⟩; exact hover_le U
  rw [q1TeleAdvantage_def, Fintype.card_fin, Nat.cast_ofNat]
  exact max_eq_left (by linarith)

/-- Although `ampDampSuperop` is CPTP and generator-covariant with respect to Pauli-Z, applying it
locally on subsystem `A` of `hiddenEntState` activates teleportation advantage from `q₁ = 0` and
`resourceNorm = 0` to `q₁ ≥ 3 / 245` and `resourceNorm ≥ 9 / 60025 > 0`. -/
theorem erratum_cor3_amplitudeDamping_activates_q1 :
    let H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
    let ρ' := localSuperopA (Fin 2) (Fin 2) ampDampSuperop hiddenEntState
    Matrix.IsCPTP ampDampSuperop ∧
      IsGeneratorCovariant ampDampSuperop H ∧
      hiddenEntState.IsDensityMatrix ∧
      resourceNorm H hiddenEntState = 0 ∧
      singletOverlap (TauCeti.pauli ![1, 0, 0]) (marginalAB ρ') = 124 / 245 ∧
      3 / 245 ≤ q1TeleAdvantage (marginalAB ρ') ∧
      9 / 60025 ≤ resourceNorm H ρ' ∧
      0 < resourceNorm H ρ' := by
  intro H ρ'
  have hcptp : Matrix.IsCPTP ampDampSuperop := by
    rw [ampDampSuperop_def, isCPTP_krausSuperop_iff, Fin.sum_univ_two]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, map_ofNat]; norm_num
  have hcov : IsGeneratorCovariant ampDampSuperop H := by
    rw [isGeneratorCovariant_def]; intro X
    rw [ampDampSuperop_def, krausSuperop_apply, krausSuperop_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two, H, TauCeti.pauli_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hdm : hiddenEntState.IsDensityMatrix := by
    rw [hiddenEntState_def]
    exact isDensityMatrix_kronecker isDensityMatrix_hiddenEntAB isDensityMatrix_basis00Matrix
  have hmAB0 : marginalAB hiddenEntState = hiddenEntAB := by
    rw [hiddenEntState_def]
    exact marginalAB_kronecker_right_ed hiddenEntAB isDensityMatrix_basis00Matrix.trace
  have hmAC0 : marginalAC hiddenEntState = hiddenEntAB.partialTraceRight ⊗ₖ basis00Matrix := by
    rw [hiddenEntState_def]; exact marginalAC_kronecker_right_ed hiddenEntAB basis00Matrix
  have hmA0 : marginalA hiddenEntState =
      Matrix.diagonal ![((16 / 49 : ℝ) : ℂ), ((33 / 49 : ℝ) : ℂ)] := by
    rw [marginalA_def, hmAB0, hiddenEntAB_def]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.partialTraceRight_apply, Fin.sum_univ_two, ketVec_apply, hiddenEntKet_apply,
        Complex.real_smul, map_ofNat] <;> norm_num
  have hnorm0 : resourceNorm H hiddenEntState = 0 := by
    rw [resourceNorm_def, hmAB0, hmAC0, hmA0, q1TeleAdvantage_hiddenEntAB,
      q2CloneAdvantage_product_zero (IsDensityMatrix.partialTraceRight isDensityMatrix_hiddenEntAB)
        isDensityMatrix_basis00Matrix, q3Coherence_diagonal_pauliZ (16 / 49) (33 / 49)]
    norm_num
  set K₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (4 / 5 : ℂ)]
  set K₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (3 / 5 : ℂ) else 0
  set ket11 : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (1, 1) then 1 else 0
  set X : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
  have hover : singletOverlap X (marginalAB ρ') = 124 / 245 := by
    have hmAB' : marginalAB ρ' =
        (25 / 49 : ℝ) • ketVec ((K₀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ hiddenEntKet) +
          (24 / 49 : ℝ) • ketVec ((K₀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ket11) +
          ((25 / 49 : ℝ) • ketVec ((K₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ hiddenEntKet) +
            (24 / 49 : ℝ) • ketVec ((K₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ket11)) := by
      dsimp only [ρ']
      rw [ampDampSuperop_def, marginalAB_localSuperopA_krausSuperop, Fin.sum_univ_two, hmAB0]
      change (K₀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * hiddenEntAB *
          (K₀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ +
        (K₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * hiddenEntAB *
          (K₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = _
      rw [hiddenEntAB_def]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_ketVec_mul_conjTranspose]
      rfl
    rw [hmAB']
    simp only [singletOverlap_add_ed, singletOverlap_smul_ed, singletOverlap_ketVec_fin2, X, K₀,
      K₁, ket11, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, hiddenEntKet_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hX_unit : X ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      (TauCeti.isHermitian_pauli ![1, 0, 0]).eq, TauCeti.pauli_mul_self]
    simp [dotProduct, Fin.sum_univ_three]
  have hf_lb : 124 / 245 ≤ maxSingletFraction (marginalAB ρ') := by
    simpa only [hover] using singletOverlap_le_maxSingletFraction ⟨X, hX_unit⟩ (marginalAB ρ')
  have hq1_lb : 3 / 245 ≤ q1TeleAdvantage (marginalAB ρ') := by
    rw [q1TeleAdvantage_def, Fintype.card_fin, Nat.cast_ofNat]
    exact le_trans (by linarith) (le_max_right 0 _)
  have hq1_sq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 245) hq1_lb 2
  have hnorm_lb : 9 / 60025 ≤ resourceNorm H ρ' := by
    rw [resourceNorm_def]
    linarith [sq_nonneg (q2CloneAdvantage (marginalAC ρ')),
      sq_nonneg (q3Coherence (marginalA ρ') H)]
  exact ⟨hcptp, hcov, hdm, hnorm0, hover, hq1_lb, hnorm_lb, by linarith⟩

end Discrepancy4

/-! ### Section 3: Discrepancy 5 — Entangling Unitaries in `coherenceSymmetryGroup` -/

section Discrepancy5

/-- Three-qubit controlled-NOT matrix acting as identity on subsystem `A`, with control `B` and
target `C` (`((a, b), c) ↦ ((a, b), b + c)` in `Fin 2`). -/
def cnotBCMatrix : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = ((j.1.1, j.1.2), j.1.2 + j.2) then 1 else 0

theorem cnotBCMatrix_def :
    cnotBCMatrix =
      Matrix.of fun i j : (Fin 2 × Fin 2) × Fin 2 ↦
        if i = ((j.1.1, j.1.2), j.1.2 + j.2) then 1 else 0 := by rfl

@[simp, grind =]
theorem cnotBCMatrix_apply (i j : (Fin 2 × Fin 2) × Fin 2) :
    cnotBCMatrix i j = if i = ((j.1.1, j.1.2), j.1.2 + j.2) then 1 else 0 := by rfl

@[simp]
theorem cnotBCMatrix_conjTranspose : cnotBCMatrixᴴ = cnotBCMatrix := by
  ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
  simp only [Matrix.conjTranspose_apply, cnotBCMatrix_apply, Prod.mk.injEq, apply_ite star,
    star_one, star_zero]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
  · subst ha hb; simp only [true_and]; fin_cases b₁ <;> fin_cases c₁ <;> fin_cases c₂ <;> simp
  · simp [ha, hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]
  · simp [ha, Ne.symm ha]

@[simp]
theorem cnotBCMatrix_mul_self : cnotBCMatrix * cnotBCMatrix = 1 := by
  have hadd : ∀ b c : Fin 2, b + (b + c) = c := fun b c ↦ by fin_cases b <;> fin_cases c <;> decide
  ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
  simp only [Matrix.mul_apply, cnotBCMatrix_apply, Matrix.one_apply]
  refine (Finset.sum_eq_single_of_mem ((a₂, b₂), b₂ + c₂) (Finset.mem_univ _)
    fun k _ hk ↦ ?_).trans ?_
  · simp [hk]
  · simp [hadd]

/-- Global three-qubit unitary `I_A ⊗ CNOT_{BC}` belonging to `coherenceSymmetryGroup` for every
qubit generator `H`. -/
def cnotBCUnitary : Matrix.unitaryGroup ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  ⟨cnotBCMatrix, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cnotBCMatrix_conjTranspose,
      cnotBCMatrix_mul_self]⟩

@[simp]
theorem coe_cnotBCUnitary :
    ((cnotBCUnitary : Matrix.unitaryGroup ((Fin 2 × Fin 2) × Fin 2) ℂ) :
      Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) = cnotBCMatrix := by rfl

private lemma cnotBCMatrix_commute_localUnitA (H : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute cnotBCMatrix (localUnitA (dB := Fin 2) (dC := Fin 2) H) := by
  have hadd : ∀ b c₁ c₂ : Fin 2, (c₁ = b + c₂) ↔ (b + c₁ = c₂) := fun b c₁ c₂ ↦ by
    fin_cases b <;> fin_cases c₁ <;> fin_cases c₂ <;> decide
  ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
  simp only [Matrix.mul_apply, cnotBCMatrix_apply, localUnitA_apply]
  have hL : (∑ k : (Fin 2 × Fin 2) × Fin 2,
      (if ((a₁, b₁), c₁) = ((k.1.1, k.1.2), k.1.2 + k.2) then (1 : ℂ) else 0) *
        if k.1.2 = b₂ ∧ k.2 = c₂ then H k.1.1 a₂ else 0) =
      if b₁ = b₂ ∧ c₁ = b₂ + c₂ then H a₁ a₂ else 0 := by
    refine (Finset.sum_eq_single_of_mem ((a₁, b₁), b₁ + c₁) (Finset.mem_univ _)
      fun k _ hk ↦ ?_).trans ?_
    · rcases k with ⟨⟨a', b'⟩, c'⟩
      have hne : ((a₁, b₁), c₁) ≠ ((a', b'), b' + c') := fun h ↦ by
        simp only [Prod.mk.injEq] at h
        exact hk (by simp [h.1.1, h.1.2, ((hadd b' c₁ c').mp h.2).symm])
      simp [hne]
    · by_cases hb : b₁ = b₂
      · subst hb; simp [hadd]
      · simp [hb]
  have hR : (∑ k : (Fin 2 × Fin 2) × Fin 2,
      (if b₁ = k.1.2 ∧ c₁ = k.2 then H a₁ k.1.1 else 0) *
        if k = ((a₂, b₂), b₂ + c₂) then (1 : ℂ) else 0) =
      if b₁ = b₂ ∧ c₁ = b₂ + c₂ then H a₁ a₂ else 0 := by
    refine (Finset.sum_eq_single_of_mem ((a₂, b₂), b₂ + c₂) (Finset.mem_univ _)
      fun k _ hk ↦ ?_).trans ?_
    · simp [hk]
    · simp
  rw [hL, hR]

private lemma bellState_kronecker_basis00Matrix_eq_ketVec :
    bellState ⊗ₖ basis00Matrix =
      ketVec (fun x : (Fin 2 × Fin 2) × Fin 2 ↦ bellKet x.1 * ket0 x.2) := by
  ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
  simp only [Matrix.kroneckerMap_apply, bellState_apply, basis00Matrix_apply, ketVec_apply,
    star_mul]
  ring

private lemma cnotBCMatrix_mulVec_bellKet0 :
    cnotBCMatrix *ᵥ (fun x : (Fin 2 × Fin 2) × Fin 2 ↦ bellKet x.1 * ket0 x.2) = ghzKet := by
  ext ⟨⟨a, b⟩, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Matrix.mulVec, dotProduct, cnotBCMatrix_apply, bellKet_apply, ket0_apply, ghzKet_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma resourceNorm_ghzState_eq_zero (H : Matrix (Fin 2) (Fin 2) ℂ) :
    resourceNorm H ghzState = 0 := by
  let σ₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := basis00Matrix ⊗ₖ basis00Matrix
  let σ₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := basis11Matrix ⊗ₖ basis11Matrix
  have hsep : (Matrix.diagonal fun i : Fin 2 × Fin 2 ↦ if i.1 = i.2 then (2⁻¹ : ℂ) else 0) =
      (1 / 2 : ℝ) • σ₀ + (1 / 2 : ℝ) • σ₁ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [σ₀, σ₁, Matrix.kroneckerMap_apply, basis00Matrix_apply, basis11Matrix_apply,
        ket0_apply, ket1_apply, Complex.real_smul]
  have hq1_sep : q1TeleAdvantage ((1 / 2 : ℝ) • σ₀ + (1 / 2 : ℝ) • σ₁) = 0 := by
    refine le_antisymm ?_ (q1TeleAdvantage_nonneg _)
    have hconv := convexOn_q1TeleAdvantage.2
      (isDensityMatrix_kronecker isDensityMatrix_basis00Matrix isDensityMatrix_basis00Matrix)
      (isDensityMatrix_kronecker isDensityMatrix_basis11Matrix isDensityMatrix_basis11Matrix)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [q1TeleAdvantage_product_zero isDensityMatrix_basis00Matrix isDensityMatrix_basis00Matrix,
      q1TeleAdvantage_product_zero isDensityMatrix_basis11Matrix isDensityMatrix_basis11Matrix]
      at hconv
    simpa using hconv
  rw [resourceNorm_def, marginalAB_ghzState, marginalAC_ghzState, marginalA_ghzState,
    q2CloneAdvantage_def, hsep, hq1_sep]
  have hq3 : q3Coherence ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) H = 0 := by
    simpa [Fintype.card_fin] using q3Coherence_inv_card_smul_one H
  rw [hq3]; norm_num

/-- `cnotBCUnitary` belongs to `coherenceSymmetryGroup (Fin 2) (Fin 2) (Fin 2) H` for every `H`,
maps `bellState ⊗ₖ basis00Matrix` to `ghzState`, and drops `resourceNorm H` from `1` to `0`. -/
theorem erratum_thm2_cnotBC_breaks_qiri :
    (∀ H : Matrix (Fin 2) (Fin 2) ℂ,
      cnotBCUnitary ∈ coherenceSymmetryGroup (Fin 2) (Fin 2) (Fin 2) H) ∧
      (bellState ⊗ₖ basis00Matrix).IsDensityMatrix ∧
      (cnotBCUnitary : Matrix _ _ ℂ) * (bellState ⊗ₖ basis00Matrix) *
          (cnotBCUnitary : Matrix _ _ ℂ)ᴴ = ghzState ∧
      (∀ H : Matrix (Fin 2) (Fin 2) ℂ,
        resourceNorm H (bellState ⊗ₖ basis00Matrix) = 1 ∧ resourceNorm H ghzState = 0) := by
  refine ⟨fun H ↦ ?_,
    isDensityMatrix_kronecker isDensityMatrix_bellState isDensityMatrix_basis00Matrix, ?_,
    fun H ↦ ⟨(qirc_tight_tele H isDensityMatrix_basis00Matrix).2.2.2.2.2,
      resourceNorm_ghzState_eq_zero H⟩⟩
  · rw [mem_coherenceSymmetryGroup_iff, coe_cnotBCUnitary]; exact cnotBCMatrix_commute_localUnitA H
  · rw [coe_cnotBCUnitary, bellState_kronecker_basis00Matrix_eq_ketVec,
      mul_ketVec_mul_conjTranspose, cnotBCMatrix_mulVec_bellKet0, ← ghzState_def]

private lemma exp_I_mul_star_self (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) * star (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
  have hstar : star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-(Complex.I * (r : ℂ))) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
  rw [hstar, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- Smooth one-parameter family of global unitaries
`U(t) = ((1 + exp(i t)) / 2) I + ((1 - exp(i t)) / 2) (I_A ⊗ CNOT_{BC})` interpolating between `1`
at `t = 0` and `cnotBCUnitary` at `t = π` inside `coherenceSymmetryGroup`. -/
def cnotBCTrajectory (t : ℝ) : Matrix.unitaryGroup ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  ⟨((1 + Complex.exp (Complex.I * (t : ℂ))) / 2) •
      (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) +
    ((1 - Complex.exp (Complex.I * (t : ℂ))) / 2) • cnotBCMatrix, by
    set z : ℂ := Complex.exp (Complex.I * (t : ℂ))
    set a : ℂ := (1 + z) / 2
    set b : ℂ := (1 - z) / 2
    have hzz : z * star z = 1 := by
      have hs : star z = Complex.exp (-(Complex.I * (t : ℂ))) := by
        dsimp only [z]; rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
      rw [hs, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have haa : star a * a + star b * b = 1 := by
      dsimp only [a, b]; simp only [star_div₀, star_add, star_sub, star_one, star_ofNat]
      linear_combination (1 / 2 : ℂ) * hzz
    have hab : star a * b + star b * a = 0 := by
      dsimp only [a, b]; simp only [star_div₀, star_add, star_sub, star_one, star_ofNat]
      linear_combination -(1 / 2 : ℂ) * hzz
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      cnotBCMatrix_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, cnotBCMatrix_mul_self, smul_add, smul_smul]
    calc
      (star a * a) • (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) +
          (star a * b) • cnotBCMatrix + ((star b * a) • cnotBCMatrix +
          (star b * b) • (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ))
        = (star a * a + star b * b) •
            (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) +
            (star a * b + star b * a) • cnotBCMatrix := by module
      _ = 1 := by rw [haa, hab, one_smul, zero_smul, add_zero]⟩

@[simp]
theorem coe_cnotBCTrajectory (t : ℝ) :
    ((cnotBCTrajectory t : Matrix.unitaryGroup ((Fin 2 × Fin 2) × Fin 2) ℂ) :
      Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) =
      ((1 + Complex.exp (Complex.I * (t : ℂ))) / 2) •
        (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) +
        ((1 - Complex.exp (Complex.I * (t : ℂ))) / 2) • cnotBCMatrix := by rfl

private lemma one_add_exp_I_div_two (t : ℝ) :
    (1 + Complex.exp (Complex.I * (t : ℂ))) / 2 =
      Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * (Real.cos (t / 2) : ℂ) := by
  have hexp : ∀ r : ℝ, Complex.exp (Complex.I * (r : ℂ)) =
      (Real.cos r : ℂ) + (Real.sin r : ℂ) * Complex.I := fun r ↦ by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp t, hexp (t / 2)]
  have ht : t = 2 * (t / 2) := by ring
  have hcos : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    conv_lhs => rw [ht]; exact Real.cos_two_mul (t / 2)
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    conv_lhs => rw [ht]; exact Real.sin_two_mul (t / 2)
  rw [hcos, hsin]; push_cast; ring

private lemma norm_sq_traj_coeffs (t : ℝ) :
    ‖(1 + Complex.exp (Complex.I * (t : ℂ))) / 2‖ ^ 2 +
      ‖(1 - Complex.exp (Complex.I * (t : ℂ))) / 2‖ ^ 2 = 1 := by
  set z : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hz : ‖z‖ ^ 2 = 1 := by
    have h := congrArg RCLike.re (exp_I_mul_star_self t)
    rwa [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
      Complex.ofReal_re, RCLike.one_re] at h
  have hpara : ‖1 + z‖ ^ 2 + ‖1 - z‖ ^ 2 = 2 * (1 + ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_div, norm_div, h2, div_pow, div_pow]; linarith

private lemma resourceNorm_cnotBCTrajectory_eq (H : Matrix (Fin 2) (Fin 2) ℂ)
    {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    resourceNorm H ((cnotBCTrajectory t : Matrix _ _ ℂ) * (bellState ⊗ₖ basis00Matrix) *
      (cnotBCTrajectory t : Matrix _ _ ℂ)ᴴ) = (1 + Real.cos t) / 2 := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℂ, a = (1 + Complex.exp (Complex.I * (t : ℂ))) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℂ, b = (1 - Complex.exp (Complex.I * (t : ℂ))) / 2 := ⟨_, rfl⟩
  have hab_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by rw [ha_def, hb_def]; exact norm_sq_traj_coeffs t
  have hab_sum : a + b = 1 := by rw [ha_def, hb_def]; ring
  have hcos_pos : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ha_polar : a = Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * (Real.cos (t / 2) : ℂ) :=
    ha_def.trans (one_add_exp_I_div_two t)
  have ha_norm : ‖a‖ = Real.cos (t / 2) := by
    rw [ha_polar, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hcos_pos.le]
  let φ₀ : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun x ↦ bellKet x.1 * ket0 x.2
  let ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ := a • φ₀ + b • ghzKet
  have hstate : (cnotBCTrajectory t : Matrix _ _ ℂ) * (bellState ⊗ₖ basis00Matrix) *
      (cnotBCTrajectory t : Matrix _ _ ℂ)ᴴ = ketVec ψ := by
    rw [coe_cnotBCTrajectory, ← ha_def, ← hb_def, bellState_kronecker_basis00Matrix_eq_ketVec,
      mul_ketVec_mul_conjTranspose]
    congr 1
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      cnotBCMatrix_mulVec_bellKet0]
  have hψ_val : ∀ x : (Fin 2 × Fin 2) × Fin 2, ψ x =
      if x = ((0, 0), 0) then ((Real.sqrt 2)⁻¹ : ℂ)
      else if x = ((1, 1), 0) then a * ((Real.sqrt 2)⁻¹ : ℂ)
      else if x = ((1, 1), 1) then b * ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
    rintro ⟨⟨x₁, x₂⟩, x₃⟩
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;>
      simp [ψ, φ₀, bellKet_apply, ket0_apply, ghzKet_apply]
    linear_combination ((Real.sqrt 2)⁻¹ : ℂ) * hab_sum
  have hab_c : a * star a + b * star b = 1 := by
    have h1 : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [h1 a, h1 b, ← Complex.ofReal_add, hab_sq, Complex.ofReal_one]
  have hmA : marginalA (ketVec ψ) = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hab_c' : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 := by simpa using hab_c
    ext a₁ a₂
    fin_cases a₁ <;> fin_cases a₂ <;>
      simp [marginalA_apply, ketVec_apply, hψ_val, Fin.sum_univ_two, Complex.real_smul,
        inv_sqrt_two_mul_self_ed]
    linear_combination (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) * hab_c' +
      (1 : ℂ) * inv_sqrt_two_mul_self_ed
  let χ : Fin 2 → ℂ := fun c ↦ if c = 0 then a else b
  have hχ_dm : (ketVec χ).IsDensityMatrix :=
    isDensityMatrix_ketVec (by simpa [χ, Fin.sum_univ_two] using hab_sq)
  have hmAC : marginalAC (ketVec ψ) =
      (1 / 2 : ℝ) • (basis00Matrix ⊗ₖ basis00Matrix) +
        (1 / 2 : ℝ) • (basis11Matrix ⊗ₖ ketVec χ) := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    fin_cases a₁ <;> fin_cases c₁ <;> fin_cases a₂ <;> fin_cases c₂ <;>
      simp [marginalAC_apply, ketVec_apply, hψ_val, χ, basis00Matrix_apply, basis11Matrix_apply,
        ket0_apply, ket1_apply, Matrix.kroneckerMap_apply, Complex.real_smul] <;>
      ring_nf <;> rw [inv_sqrt_two_sq_ed] <;> ring
  have hq2 : q2CloneAdvantage (marginalAC (ketVec ψ)) = 0 := by
    rw [hmAC]
    refine le_antisymm ?_ (q2CloneAdvantage_nonneg _)
    have hconv := convexOn_q2CloneAdvantage.2
      (isDensityMatrix_kronecker isDensityMatrix_basis00Matrix isDensityMatrix_basis00Matrix)
      (isDensityMatrix_kronecker isDensityMatrix_basis11Matrix hχ_dm)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul,
      q2CloneAdvantage_product_zero isDensityMatrix_basis00Matrix isDensityMatrix_basis00Matrix,
      q2CloneAdvantage_product_zero isDensityMatrix_basis11Matrix hχ_dm,
      mul_zero, add_zero] at hconv
    exact hconv
  have hmAB_split : marginalAB (ketVec ψ) =
      ketVec (fun p ↦ ψ (p, 0)) + ketVec (fun p ↦ ψ (p, 1)) := by
    ext p q; simp [marginalAB_apply, ketVec_apply, Fin.sum_univ_two]
  have hover_eq : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      singletOverlap (U : Matrix (Fin 2) (Fin 2) ℂ) (marginalAB (ketVec ψ)) =
        (1 / 4 : ℝ) * (‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 +
          ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 +
          2 * RCLike.re (star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
            (a * (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1))) := by
    intro U
    set u : ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    set v : ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [hmAB_split, singletOverlap_add_ed, singletOverlap_ketVec_fin2, singletOverlap_ketVec_fin2]
    simp only [hψ_val, Fin.isValue, Prod.mk.injEq, and_self, ↓reduceIte,
      (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)), and_false, false_and,
      mul_zero, add_zero, zero_add]
    have h1 : ‖u * ((Real.sqrt 2)⁻¹ : ℂ) + v * (a * ((Real.sqrt 2)⁻¹ : ℂ))‖ ^ 2 =
        (1 / 2 : ℝ) * ‖u + a * v‖ ^ 2 := by
      have hf : u * ((Real.sqrt 2)⁻¹ : ℂ) + v * (a * ((Real.sqrt 2)⁻¹ : ℂ)) =
          ((Real.sqrt 2)⁻¹ : ℂ) * (u + a * v) := by ring
      rw [hf, norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have h2 : ‖v * (b * ((Real.sqrt 2)⁻¹ : ℂ))‖ ^ 2 = (1 / 2 : ℝ) * (‖b‖ ^ 2 * ‖v‖ ^ 2) := by
      simp only [norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hexp_uav : ‖u + a * v‖ ^ 2 =
        ‖u‖ ^ 2 + ‖a‖ ^ 2 * ‖v‖ ^ 2 + 2 * RCLike.re (star u * (a * v)) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, RCLike.star_def, Complex.conj_re, Complex.conj_im,
        RCLike.re_to_complex]
      ring
    rw [h1, h2, hexp_uav]
    linear_combination (1 / 4 : ℝ) * ‖v‖ ^ 2 * hab_sq
  have hover_ub : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      singletOverlap (U : Matrix (Fin 2) (Fin 2) ℂ) (marginalAB (ketVec ψ)) ≤
        (1 + Real.cos (t / 2)) / 2 := by
    intro U
    obtain ⟨hc1, _, hc0⟩ := unitary_fin2_col_row_norm_sq U
    set u : ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    set v : ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    have hu_le1 : ‖u‖ ≤ 1 := by
      nlinarith [norm_nonneg u, sq_nonneg ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖, hc0]
    have hv_le1 : ‖v‖ ≤ 1 := by
      nlinarith [norm_nonneg v, sq_nonneg ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖, hc1]
    have hre_le : RCLike.re (star u * (a * v)) ≤ Real.cos (t / 2) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_star, ha_norm]
      calc ‖u‖ * (Real.cos (t / 2) * ‖v‖)
          ≤ 1 * (Real.cos (t / 2) * 1) := by gcongr
        _ = Real.cos (t / 2) := by ring
    rw [hover_eq U]
    nlinarith [sq_nonneg ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖,
      sq_nonneg ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖, hc0, hc1, hre_le]
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : ℂ, z₂ = Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hz₂_unit : z₂ * star z₂ = 1 := by rw [hz₂]; exact exp_I_mul_star_self (t / 2)
  have hz₂_unit' : z₂ * (starRingEnd ℂ) z₂ = 1 := by simpa only [RCLike.star_def] using hz₂_unit
  let Ut_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), star z₂]
  have hUt_unit : Ut_mat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Ut_mat, Matrix.mul_apply, mul_comm, hz₂_unit']
  have hover_att :
      singletOverlap Ut_mat (marginalAB (ketVec ψ)) = (1 + Real.cos (t / 2)) / 2 := by
    change singletOverlap ((⟨Ut_mat, hUt_unit⟩ : Matrix.unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) (marginalAB (ketVec ψ)) = _
    rw [hover_eq ⟨Ut_mat, hUt_unit⟩]
    have hu00 : Ut_mat 0 0 = 1 := rfl
    have hv11 : Ut_mat 1 1 = star z₂ := rfl
    have hv_norm : ‖Ut_mat 1 1‖ ^ 2 = 1 := by
      rw [hv11, hz₂, norm_star, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hprod : star (Ut_mat 0 0) * (a * Ut_mat 1 1) = (Real.cos (t / 2) : ℂ) := by
      rw [hu00, hv11, ha_polar, ← hz₂, star_one, one_mul]
      calc z₂ * (Real.cos (t / 2) : ℂ) * star z₂
          = (z₂ * star z₂) * (Real.cos (t / 2) : ℂ) := by ring
        _ = (Real.cos (t / 2) : ℂ) := by rw [hz₂_unit, one_mul]
    change (1 / 4 : ℝ) * (‖Ut_mat 0 0‖ ^ 2 + ‖Ut_mat 1 1‖ ^ 2 +
      2 * RCLike.re (star (Ut_mat 0 0) * (a * Ut_mat 1 1))) = _
    rw [hv_norm, hprod, hu00, norm_one, one_pow, RCLike.re_to_complex, Complex.ofReal_re]; ring
  have hfmax : maxSingletFraction (marginalAB (ketVec ψ)) = (1 + Real.cos (t / 2)) / 2 := by
    rw [maxSingletFraction_def]
    refine le_antisymm
      (csSup_le ⟨_, ⟨Ut_mat, hUt_unit⟩, hover_att.symm⟩ fun r ⟨U, hr⟩ ↦ hr ▸ hover_ub U)
      (le_csSup ⟨(1 + Real.cos (t / 2)) / 2, fun r ⟨U, hr⟩ ↦ hr ▸ hover_ub U⟩
        ⟨⟨Ut_mat, hUt_unit⟩, hover_att.symm⟩)
  have hq1 : q1TeleAdvantage (marginalAB (ketVec ψ)) = Real.cos (t / 2) := by
    rw [q1TeleAdvantage_def, hfmax, Fintype.card_fin, Nat.cast_ofNat]
    have hsimp : (2 * ((1 + Real.cos (t / 2)) / 2) - 1) / (2 - 1) = Real.cos (t / 2) := by ring
    rw [hsimp, max_eq_right hcos_pos.le]
  have hq3 : q3Coherence (marginalA (ketVec ψ)) H = 0 := by
    rw [hmA]; simpa [Fintype.card_fin] using q3Coherence_inv_card_smul_one H
  rw [hstate, resourceNorm_def, hq1, hq2, hq3]
  have hcos2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    conv_lhs => rw [show t = 2 * (t / 2) by ring]
    exact Real.cos_two_mul (t / 2)
  linarith

/-- Along the smooth symmetry-group trajectory `cnotBCTrajectory t` inside `coherenceSymmetryGroup`
from `1` (`t = 0`) to `cnotBCUnitary` (`t = π`), the evolved state of `bellState ⊗ₖ basis00Matrix`
has `resourceNorm = (1 + cos t) / 2` on `(-π, π)` and strictly nonzero time derivative `-(1 / 2)`
at `t = π / 2`. -/
theorem erratum_thm2_smooth_trajectory_deriv_ne_zero :
    let ρ₀ := bellState ⊗ₖ basis00Matrix
    let H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
    ρ₀.IsDensityMatrix ∧
      H.IsHermitian ∧
      (∀ (K : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
        cnotBCTrajectory t ∈ coherenceSymmetryGroup (Fin 2) (Fin 2) (Fin 2) K) ∧
      cnotBCTrajectory 0 = 1 ∧
      cnotBCTrajectory Real.pi = cnotBCUnitary ∧
      (∀ t ∈ Set.Ioo (-Real.pi) Real.pi,
        resourceNorm H
          ((cnotBCTrajectory t : Matrix _ _ ℂ) * ρ₀ * (cnotBCTrajectory t : Matrix _ _ ℂ)ᴴ) =
          (1 + Real.cos t) / 2) ∧
      deriv (fun t ↦ resourceNorm H
        ((cnotBCTrajectory t : Matrix _ _ ℂ) * ρ₀ * (cnotBCTrajectory t : Matrix _ _ ℂ)ᴴ))
        (Real.pi / 2) = -(1 / 2) ∧
      deriv (fun t ↦ resourceNorm H
        ((cnotBCTrajectory t : Matrix _ _ ℂ) * ρ₀ * (cnotBCTrajectory t : Matrix _ _ ℂ)ᴴ))
        (Real.pi / 2) ≠ 0 := by
  intro ρ₀ H
  have hmem : ∀ (K : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      cnotBCTrajectory t ∈ coherenceSymmetryGroup (Fin 2) (Fin 2) (Fin 2) K := fun K t ↦ by
    rw [mem_coherenceSymmetryGroup_iff, coe_cnotBCTrajectory]
    exact ((Commute.one_left _).smul_left _).add_left
      ((cnotBCMatrix_commute_localUnitA K).smul_left _)
  have ht0 : cnotBCTrajectory 0 = 1 := by apply Subtype.ext; rw [coe_cnotBCTrajectory]; simp
  have htpi : cnotBCTrajectory Real.pi = cnotBCUnitary := by
    apply Subtype.ext; rw [coe_cnotBCTrajectory, coe_cnotBCUnitary]
    have hexppi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi, Real.sin_pi]; simp
    rw [hexppi]; norm_num
  have hderiv : deriv (fun t ↦ resourceNorm H
      ((cnotBCTrajectory t : Matrix _ _ ℂ) * ρ₀ * (cnotBCTrajectory t : Matrix _ _ ℂ)ᴴ))
      (Real.pi / 2) = -(1 / 2) := by
    have hev : (fun t ↦ resourceNorm H
        ((cnotBCTrajectory t : Matrix _ _ ℂ) * ρ₀ * (cnotBCTrajectory t : Matrix _ _ ℂ)ᴴ)) =ᶠ[
          nhds (Real.pi / 2)] fun t ↦ (1 + Real.cos t) / 2 := by
      filter_upwards [Ioo_mem_nhds (by linarith [Real.pi_pos] : -Real.pi < Real.pi / 2)
        (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)] with t ht
      exact resourceNorm_cnotBCTrajectory_eq H ht
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ (1 + Real.cos t) / 2) (-(1 / 2)) (Real.pi / 2) := by
      convert (((hasDerivAt_const (Real.pi / 2) (1 : ℝ)).add
        (Real.hasDerivAt_cos (Real.pi / 2))).div_const 2) using 1
      rw [Real.sin_pi_div_two]; ring
    exact hd.deriv
  exact ⟨isDensityMatrix_kronecker isDensityMatrix_bellState isDensityMatrix_basis00Matrix,
    TauCeti.isHermitian_pauli ![0, 0, 1], hmem, ht0, htpi,
    fun _ ht ↦ resourceNorm_cnotBCTrajectory_eq H ht, hderiv, by rw [hderiv]; norm_num⟩

/-- Taking the partial trace `marginalA = Tr_{BC}` of the global three-qubit identity unitary yields
`4 I_A`, which does not belong to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem erratum_thm2_partialTrace_unitary_not_unitary :
    let I₃ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := 1
    I₃ ∈ Matrix.unitaryGroup ((Fin 2 × Fin 2) × Fin 2) ℂ ∧
      marginalA I₃ = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      marginalA I₃ ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro I₃
  have hm : marginalA I₃ = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a₁ a₂; fin_cases a₁ <;> fin_cases a₂ <;> simp [I₃, marginalA_apply] <;> norm_num
  refine ⟨Submonoid.one_mem _, hm, ?_⟩
  rw [hm]; intro hmem
  have h1 := congr_fun₂ (Matrix.mem_unitaryGroup_iff.mp hmem) 0 0
  simp [Matrix.mul_apply] at h1; norm_num at h1

end Discrepancy5

/-! ### Section 4: Discrepancy 6 — Norm-Preserving Non-Unitary and Symmetry-Breaking Channels -/

section Discrepancy6

/-- Single-qubit computational-basis projective dephasing superoperator with Kraus operators
`|0⟩⟨0|` and `|1⟩⟨1|`. -/
def dephaseZSuperop : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  krausSuperop ![basis00Matrix, Matrix.of (fun i j : Fin 2 ↦ ket1 i * star (ket1 j))]

theorem dephaseZSuperop_def :
    dephaseZSuperop =
      krausSuperop ![basis00Matrix, Matrix.of (fun i j : Fin 2 ↦ ket1 i * star (ket1 j))] := by rfl

/-- Computational-basis dephasing `dephaseZSuperop` is CPTP, Pauli-Z covariant, distinct from every
single-qubit unitary channel on density matrices, and preserves `resourceNorm` on `basis000State`.
-/
theorem erratum_p1_dephasing_preserves_norm_not_unitary :
    let H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
    Matrix.IsCPTP dephaseZSuperop ∧
      IsGeneratorCovariant dephaseZSuperop H ∧
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
        ∃ σ : Matrix (Fin 2) (Fin 2) ℂ, σ.IsDensityMatrix ∧
          dephaseZSuperop σ ≠
            (U : Matrix (Fin 2) (Fin 2) ℂ) * σ * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ∧
      basis000State.IsDensityMatrix ∧
      resourceNorm H (localSuperopA (Fin 2) (Fin 2) dephaseZSuperop basis000State) =
        resourceNorm H basis000State ∧
      resourceNorm H basis000State = 0 := by
  intro H
  have hcptp : Matrix.IsCPTP dephaseZSuperop := by
    rw [dephaseZSuperop_def, isCPTP_krausSuperop_iff, Fin.sum_univ_two]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, basis00Matrix_apply, ket0_apply, ket1_apply]
  have hcov : IsGeneratorCovariant dephaseZSuperop H := by
    rw [dephaseZSuperop_def]
    refine isGeneratorCovariant_krausSuperop_of_commute (TauCeti.isHermitian_pauli ![0, 0, 1])
      fun k ↦ ?_
    fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, basis00Matrix_apply, ket0_apply, ket1_apply, H, TauCeti.pauli_apply])
  have hnonunit : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      ∃ σ : Matrix (Fin 2) (Fin 2) ℂ, σ.IsDensityMatrix ∧
        dephaseZSuperop σ ≠
          (U : Matrix (Fin 2) (Fin 2) ℂ) * σ * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := fun U ↦ by
    refine ⟨ketPlusState, isDensityMatrix_ketPlusState, fun heq ↦ ?_⟩
    have hdeph : dephaseZSuperop ketPlusState = (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [dephaseZSuperop_def, krausSuperop_apply, Fin.sum_univ_two]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, basis00Matrix_apply, ketPlusState_apply, ketPlus_apply, ket0_apply,
          ket1_apply, inv_sqrt_two_mul_self_ed]
    have htr_lhs : (dephaseZSuperop ketPlusState * dephaseZSuperop ketPlusState).trace = 2⁻¹ := by
      rw [hdeph]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      norm_num
    have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hpp : ketPlusState * ketPlusState = ketPlusState := by
      rw [ketPlusState_def, ketVec_mul_self]
      have hn : (∑ k : Fin 2, ‖ketPlus k‖ ^ 2) = 1 := by
        simp only [Fin.sum_univ_two, ketPlus_apply]; norm_num
      rw [hn, Complex.ofReal_one, one_smul]
    set M : Matrix (Fin 2) (Fin 2) ℂ :=
      (U : Matrix (Fin 2) (Fin 2) ℂ) * ketPlusState * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
    have hMM : M * M = M := by
      dsimp only [M]
      calc (U : Matrix (Fin 2) (Fin 2) ℂ) * ketPlusState * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            ((U : Matrix (Fin 2) (Fin 2) ℂ) * ketPlusState * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
          = (U : Matrix (Fin 2) (Fin 2) ℂ) * ketPlusState *
              ((U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ)) *
              ketPlusState * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix (Fin 2) (Fin 2) ℂ) * (ketPlusState * ketPlusState) *
              (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = M := by rw [hpp]
    have htr_rhs : (M * M).trace = 1 := by
      rw [hMM]; exact (isDensityMatrix_conj_unitary U isDensityMatrix_ketPlusState).trace
    rw [heq] at htr_lhs; norm_num [htr_rhs] at htr_lhs
  have hfix0 : dephaseZSuperop basis00Matrix = basis00Matrix := by
    rw [dephaseZSuperop_def, krausSuperop_apply, Fin.sum_univ_two]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, basis00Matrix_apply, ket0_apply, ket1_apply]
  have hloc : localSuperopA (Fin 2) (Fin 2) dephaseZSuperop basis000State = basis000State := by
    rw [basis000State_def, localSuperopA_kronecker_triple_ed, hfix0]
  exact ⟨hcptp, hcov, hnonunit, isDensityMatrix_basis000State, by rw [hloc],
    resourceNorm_basis000State_pauliZ⟩

/-- Single-qutrit non-unital CPTP superoperator projecting onto `span{|0⟩, |2|}` while resetting
`|1⟩` to `|0⟩`, defined by Kraus operators `diag(1, 0, 1)` and `|0⟩⟨1|`. -/
def fin3SubspaceResetSuperop : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
  krausSuperop
    ![Matrix.diagonal ![(1 : ℂ), 0, 1],
      Matrix.of (fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0)]

theorem fin3SubspaceResetSuperop_def :
    fin3SubspaceResetSuperop =
      krausSuperop
        ![Matrix.diagonal ![(1 : ℂ), 0, 1],
          Matrix.of (fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0)] := by rfl

/-- On three qutrits (`Fin 3`), the non-unitary `H₃`-covariant CPTP channel
`fin3SubspaceResetSuperop` leaves the coherence-optimal state `((|0⟩ + |2⟩) / √2) ⊗ |00⟩` fixed and
therefore preserves a strictly positive boundary-saturating resource norm `resourceNorm H₃ ρ₃ = 1`.
-/
theorem erratum_p1_nonunitary_preserves_positive_norm_fin3 :
    let H₃ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 : ℂ), 0, -1]
    let ψ₃ : Fin 3 → ℂ := fun i ↦ if i = 0 ∨ i = 2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0
    let e₀ : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 else 0
    let ρ₃ : Matrix ((Fin 3 × Fin 3) × Fin 3) ((Fin 3 × Fin 3) × Fin 3) ℂ :=
      (ketVec ψ₃ ⊗ₖ ketVec e₀) ⊗ₖ ketVec e₀
    Matrix.IsCPTP fin3SubspaceResetSuperop ∧
      H₃.IsHermitian ∧
      IsGeneratorCovariant fin3SubspaceResetSuperop H₃ ∧
      fin3SubspaceResetSuperop 1 ≠ 1 ∧
      (∀ U : Matrix.unitaryGroup (Fin 3) ℂ,
        ∃ σ : Matrix (Fin 3) (Fin 3) ℂ, σ.IsDensityMatrix ∧
          fin3SubspaceResetSuperop σ ≠
            (U : Matrix (Fin 3) (Fin 3) ℂ) * σ * (U : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) ∧
      ρ₃.IsDensityMatrix ∧
      resourceNorm H₃ (localSuperopA (Fin 3) (Fin 3) fin3SubspaceResetSuperop ρ₃) =
        resourceNorm H₃ ρ₃ ∧
      resourceNorm H₃ ρ₃ = 1 := by
  intro H₃ ψ₃ e₀ ρ₃
  have hcptp : Matrix.IsCPTP fin3SubspaceResetSuperop := by
    rw [fin3SubspaceResetSuperop_def, isCPTP_krausSuperop_iff, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hH₃ : H₃.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H₃]
  have hcov : IsGeneratorCovariant fin3SubspaceResetSuperop H₃ := by
    rw [isGeneratorCovariant_def]; intro X
    rw [fin3SubspaceResetSuperop_def, krausSuperop_apply, krausSuperop_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, H₃]
  have hnot1 : fin3SubspaceResetSuperop 1 ≠ 1 := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    rw [fin3SubspaceResetSuperop_def, krausSuperop_apply, Fin.sum_univ_two] at h00
    simp [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply] at h00
  have hnonunit : ∀ U : Matrix.unitaryGroup (Fin 3) ℂ,
      ∃ σ : Matrix (Fin 3) (Fin 3) ℂ, σ.IsDensityMatrix ∧
        fin3SubspaceResetSuperop σ ≠
          (U : Matrix (Fin 3) (Fin 3) ℂ) * σ * (U : Matrix (Fin 3) (Fin 3) ℂ)ᴴ := fun U ↦ by
    set σm : Matrix (Fin 3) (Fin 3) ℂ :=
      (Fintype.card (Fin 3) : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    refine ⟨σm, Matrix.isDensityMatrix_inv_card_smul_one, fun heq ↦ hnot1 ?_⟩
    have hUU : (U : Matrix (Fin 3) (Fin 3) ℂ) * (U : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    have hrhs : (U : Matrix (Fin 3) (Fin 3) ℂ) * σm * (U : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = σm := by
      dsimp only [σm]; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hlhs : fin3SubspaceResetSuperop σm = (3⁻¹ : ℂ) • fin3SubspaceResetSuperop 1 := by
      have hsm : σm = (3⁻¹ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j; simp [σm, Complex.real_smul]
      rw [hsm, map_smul]
    rw [hrhs, hlhs] at heq; ext i j
    have hij := congr_fun₂ heq i j
    simp only [σm, Fintype.card_fin, Nat.cast_ofNat, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul] at hij
    exact mul_left_cancel₀ (by norm_num : (3⁻¹ : ℂ) ≠ 0) hij
  have hψ₃_norm : (∑ i : Fin 3, ‖ψ₃ i‖ ^ 2) = 1 := by
    simp only [ψ₃, Fin.sum_univ_three]; norm_num
  have he₀_norm : (∑ i : Fin 3, ‖e₀ i‖ ^ 2) = 1 := by simp [e₀, Fin.sum_univ_three]
  have hdm_ψ₃ : (ketVec ψ₃).IsDensityMatrix := isDensityMatrix_ketVec hψ₃_norm
  have hdm_e₀ : (ketVec e₀).IsDensityMatrix := isDensityMatrix_ketVec he₀_norm
  have hdm_ρ₃ : ρ₃.IsDensityMatrix :=
    isDensityMatrix_kronecker (isDensityMatrix_kronecker hdm_ψ₃ hdm_e₀) hdm_e₀
  have hfix : fin3SubspaceResetSuperop (ketVec ψ₃) = ketVec ψ₃ := by
    set K₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 : ℂ), 0, 1]
    set K₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0
    rw [fin3SubspaceResetSuperop_def, krausSuperop_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_ketVec_mul_conjTranspose]
    have hK0 : K₀ *ᵥ ψ₃ = ψ₃ := by
      ext i; fin_cases i <;> simp [K₀, ψ₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hK1 : K₁ *ᵥ ψ₃ = 0 := by
      ext i; fin_cases i <;> simp [K₁, ψ₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hk0 : ketVec (0 : Fin 3 → ℂ) = 0 := by ext i j; simp [ketVec_apply]
    rw [hK0, hK1, hk0, add_zero]
  have hloc : localSuperopA (Fin 3) (Fin 3) fin3SubspaceResetSuperop ρ₃ = ρ₃ := by
    dsimp only [ρ₃]; rw [localSuperopA_kronecker_triple_ed, hfix]
  have htr_e₀ : (ketVec e₀).trace = 1 := hdm_e₀.trace
  have hmAB : marginalAB ρ₃ = ketVec ψ₃ ⊗ₖ ketVec e₀ := marginalAB_kronecker_right_ed _ htr_e₀
  have hmAC : marginalAC ρ₃ = ketVec ψ₃ ⊗ₖ ketVec e₀ :=
    marginalAC_kronecker_triple_ed (ketVec ψ₃) htr_e₀ (ketVec e₀)
  have hmA : marginalA ρ₃ = ketVec ψ₃ := marginalA_kronecker_triple_ed (ketVec ψ₃) htr_e₀ htr_e₀
  let v : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ψ₃
  have hv_norm : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq, hψ₃_norm, Real.sqrt_one]
  have hvar_v : pureStateVariance H₃ v = 1 := by
    rw [pureStateVariance_def]
    have h1 : ⟪v, H₃.toEuclideanLin v⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [v, ψ₃, H₃, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : ⟪v, (H₃ * H₃).toEuclideanLin v⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [v, ψ₃, H₃, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        inv_sqrt_two_mul_self_ed]
      norm_num
    rw [h1, h2]; norm_num
  have hmax_H₃ : maxQuantumFisherInfo H₃ = 4 := by
    rw [maxQuantumFisherInfo_def]
    set S : Set ℝ :=
      { r : ℝ | ∃ w : EuclideanSpace ℂ (Fin 3), ‖w‖ = 1 ∧ r = pureStateVariance H₃ w }
    have hub : ∀ r ∈ S, r ≤ 1 := by
      rintro r ⟨w, hw, rfl⟩; rw [pureStateVariance_def]
      have hw_sq : ‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2 + ‖w.ofLp 2‖ ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hw
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_three, one_pow] at h
        linarith
      have hH2 : RCLike.re ⟪w, (H₃ * H₃).toEuclideanLin w⟫_ℂ =
          ‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 2‖ ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [H₃, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [hH2]; nlinarith [sq_nonneg ‖w.ofLp 1‖, sq_nonneg (RCLike.re ⟪w, H₃.toEuclideanLin w⟫_ℂ)]
    have hmem : (1 : ℝ) ∈ S := ⟨v, hv_norm, hvar_v.symm⟩
    rw [le_antisymm (csSup_le ⟨1, hmem⟩ hub) (le_csSup ⟨1, hub⟩ hmem), mul_one]
  have hq3 : q3Coherence (ketVec ψ₃) H₃ = 1 := by
    have hfq : quantumFisherInfo (ketVec ψ₃) H₃ = 4 := by
      simpa only [ketVec_def, v, hvar_v, mul_one] using quantumFisherInfo_pure hH₃ hv_norm
    rw [q3Coherence_def, hmax_H₃, hfq]; norm_num
  have hnorm_ρ₃ : resourceNorm H₃ ρ₃ = 1 := by
    rw [resourceNorm_def, hmAB, hmAC, hmA,
      q1TeleAdvantage_product_zero hdm_ψ₃ hdm_e₀,
      q2CloneAdvantage_product_zero hdm_ψ₃ hdm_e₀, hq3]
    norm_num
  exact ⟨hcptp, hH₃, hcov, hnot1, hnonunit, hdm_ρ₃, by rw [hloc], hnorm_ρ₃⟩

/-- Single-qubit Pauli-X operator packaged as an element of `Matrix.unitaryGroup (Fin 2) ℂ`. -/
def pauliXUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨TauCeti.pauli ![1, 0, 0], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      (TauCeti.isHermitian_pauli ![1, 0, 0]).eq, TauCeti.pauli_mul_self]
    simp [dotProduct, Fin.sum_univ_three]⟩

@[simp]
theorem coe_pauliXUnitary :
    ((pauliXUnitary : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      TauCeti.pauli ![1, 0, 0] := by rfl

/-- Single-qubit unitary CPTP superoperator conjugating every input matrix `σ` by Pauli-X
(`σ ↦ σ_x σ σ_x†`). -/
def pauliXConjSuperop : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun σ := TauCeti.pauli ![1, 0, 0] * σ * (TauCeti.pauli ![1, 0, 0])ᴴ
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem pauliXConjSuperop_def :
    ⇑pauliXConjSuperop =
      fun σ : Matrix (Fin 2) (Fin 2) ℂ ↦
        TauCeti.pauli ![1, 0, 0] * σ * (TauCeti.pauli ![1, 0, 0])ᴴ := by rfl

@[simp, grind =]
theorem pauliXConjSuperop_apply (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliXConjSuperop σ = TauCeti.pauli ![1, 0, 0] * σ * (TauCeti.pauli ![1, 0, 0])ᴴ := by rfl

private lemma quantumFisherInfo_neg_right {d : Type*} [Fintype d] [DecidableEq d]
    (ρ H : Matrix d d ℂ) : quantumFisherInfo ρ (-H) = quantumFisherInfo ρ H := by
  by_cases hρ : ρ.IsHermitian
  · rw [quantumFisherInfo_of_isHermitian hρ, quantumFisherInfo_of_isHermitian hρ]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    have hlin : (-H).toEuclideanLin (hρ.eigenvectorBasis j) =
        -(H.toEuclideanLin (hρ.eigenvectorBasis j)) := by simp [Matrix.toEuclideanLin]
    rw [hlin, inner_neg_right, norm_neg]
  · rw [quantumFisherInfo_of_not_isHermitian hρ, quantumFisherInfo_of_not_isHermitian hρ]

/-- Local Pauli-X conjugation `pauliXConjSuperop` is CPTP, its tripartite lift lies outside
`coherenceSymmetryGroup (Fin 2) (Fin 2) (Fin 2) (TauCeti.pauli ![0, 0, 1])` because `σ_x`
anti-commutes with `σ_z`, and yet it preserves `resourceNorm (TauCeti.pauli ![0, 0, 1])` identically
for every positive semidefinite tripartite matrix `ρ`. -/
theorem erratum_p1_pauliX_preserves_all_norms_not_in_symmetryGroup :
    let H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
    let UX : Matrix.unitaryGroup ((Fin 2 × Fin 2) × Fin 2) ℂ :=
      ⟨localUnitA (dB := Fin 2) (dC := Fin 2) (TauCeti.pauli ![1, 0, 0]), by
        rw [← coe_pauliXUnitary]
        exact localUnitA_mem_unitaryGroup pauliXUnitary⟩
    Matrix.IsCPTP pauliXConjSuperop ∧
      UX ∉ coherenceSymmetryGroup (Fin 2) (Fin 2) (Fin 2) H ∧
      (∀ ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ, ρ.PosSemidef →
        resourceNorm H (localSuperopA (Fin 2) (Fin 2) pauliXConjSuperop ρ) =
          resourceNorm H ρ) := by
  intro H UX
  have hk : pauliXConjSuperop = krausSuperop (![TauCeti.pauli ![1, 0, 0]] : Fin 1 → _) := by
    ext σ i j; simp [pauliXConjSuperop_apply, krausSuperop_apply]
  have hcptp : Matrix.IsCPTP pauliXConjSuperop := by
    rw [hk, isCPTP_krausSuperop_iff]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [(TauCeti.isHermitian_pauli ![1, 0, 0]).eq, TauCeti.pauli_mul_self]
    simp [dotProduct, Fin.sum_univ_three]
  have hnotmem : UX ∉ coherenceSymmetryGroup (Fin 2) (Fin 2) (Fin 2) H := by
    rw [mem_coherenceSymmetryGroup_iff]; intro hcomm
    have heq := congr_fun₂ hcomm.eq ((0, 0), 0) ((1, 0), 0)
    change (localUnitA (dB := Fin 2) (dC := Fin 2) (TauCeti.pauli ![1, 0, 0]) *
        localUnitA (dB := Fin 2) (dC := Fin 2) H) ((0, 0), 0) ((1, 0), 0) =
      (localUnitA (dB := Fin 2) (dC := Fin 2) H *
        localUnitA (dB := Fin 2) (dC := Fin 2) (TauCeti.pauli ![1, 0, 0]))
        ((0, 0), 0) ((1, 0), 0) at heq
    rw [← localUnitA_mul, ← localUnitA_mul] at heq
    simp [localUnitA_apply, H, TauCeti.pauli_apply] at heq
    norm_num at heq
  refine ⟨hcptp, hnotmem, fun ρ hρ ↦ ?_⟩
  have hloc_eq : localSuperopA (Fin 2) (Fin 2) pauliXConjSuperop ρ =
      localUnitA (TauCeti.pauli ![1, 0, 0]) * ρ * (localUnitA (TauCeti.pauli ![1, 0, 0]))ᴴ := by
    rw [hk, localSuperopA_krausSuperop, krausSuperop_apply, Fin.sum_univ_one, Matrix.cons_val_zero]
  rw [hloc_eq, resourceNorm_def, resourceNorm_def,
    marginalAB_conj_localUnitA, marginalAC_conj_localUnitA, marginalA_conj_localUnitA]
  have hq1 : q1TeleAdvantage
      ((TauCeti.pauli ![1, 0, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * marginalAB ρ *
        (TauCeti.pauli ![1, 0, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ) =
      q1TeleAdvantage (marginalAB ρ) := by
    rw [← coe_pauliXUnitary]
    exact q1TeleAdvantage_conj_unitary pauliXUnitary 1 (marginalAB ρ)
  have hq2 : q2CloneAdvantage
      ((TauCeti.pauli ![1, 0, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * marginalAC ρ *
        (TauCeti.pauli ![1, 0, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ) =
      q2CloneAdvantage (marginalAC ρ) := by
    rw [← coe_pauliXUnitary]
    exact q2CloneAdvantage_conj_unitary pauliXUnitary 1 (marginalAC ρ)
  have hA_psd : (marginalA ρ).PosSemidef := by
    rw [marginalA_def]; exact hρ.partialTraceRight.partialTraceRight
  have hanticomm : (pauliXUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * H *
      (pauliXUnitary : Matrix (Fin 2) (Fin 2) ℂ) = -H := by
    rw [coe_pauliXUnitary]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.pauli_apply]
  have hq3 : q3Coherence
      (TauCeti.pauli ![1, 0, 0] * marginalA ρ * (TauCeti.pauli ![1, 0, 0])ᴴ) H =
      q3Coherence (marginalA ρ) H := by
    rw [q3Coherence_def, q3Coherence_def, ← coe_pauliXUnitary,
      quantumFisherInfo_conj_unitary pauliXUnitary hA_psd, hanticomm,
      quantumFisherInfo_neg_right]
  rw [hq1, hq2, hq3]

end Discrepancy6

end Papers.arxiv_2506_11741
