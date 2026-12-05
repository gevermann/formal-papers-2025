module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Ngan Le, Donald W. Schwendeman, "EigenWave: An Optimal O(N) Method for Computing
   Eigenvalues and Eigenvectors by Time-Filtering the Wave Equation", arXiv:2507.18282,
   https://arxiv.org/abs/2507.18282. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Papers.arxiv_2507_18282.DiscreteTimeStepping

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Krylov-Arnoldi Solvers, Active-Point Constraint Elimination, and IRAM for EigenWave

This module formalizes the two-stage Krylov-Arnoldi eigenvalue computation framework for the
EigenWave algorithm under standard Lean axioms:

1. **Stage-2 discrete Rayleigh quotients**: weighted discrete inner-product Rayleigh quotients,
   unweighted active-subset Rayleigh quotients, exact eigenvalue recovery on eigenvectors, and
   exact quadratic $O(\varepsilon^2)$ eigenvalue error for $O(\varepsilon)$ eigenvector
   perturbations of symmetric operators.
2. **Active-point constraint elimination and generalized eigenvalue problems**: block splitting
   into active interior points and inactive boundary/interpolation constraints, Schur-complement
   reduction, equivalence with the reciprocal generalized eigenvalue problem, and reduction of
   the matrix-free constrained WaveHoltz matrix-vector product to the active-point EigenWave
   operator.
3. **Arnoldi projection, Ritz residuals, and two-stage EigenWave**: Galerkin projection onto the
   Krylov subspace, exact Ritz residual identity and norm formula, exact eigenpair recovery at
   happy breakdown, and spectral identification recovering discrete eigenvalues of $L_{ph}$ via
   Stage-2 Rayleigh quotients.
4. **Implicitly Restarted Arnoldi Method (IRAM)**: Sorensen's single-shift and multi-shift QR
   implicit restart compression theorems, lower-bandwidth propagation, exact $k$-step restarted
   Arnoldi decomposition, and polynomial shift filtering.
5. **Concrete intended-domain witnesses**: instantiation on the one-dimensional finite-difference
   Dirichlet Laplacian with active/inactive boundary elimination, non-trivial ghost coupling,
   3-step Arnoldi decomposition, and shifted-QR IRAM restart.

## Source correspondence

Corresponds to Section 5 (`tex/usingExistingEigenvalueRoutines.tex`), Appendix B
(`tex/arnoldi.tex`), Appendix C.1 (`tex/accuracyOfEigenpairs.tex`), and the Rayleigh-quotient
accuracy observation in Appendix C.2 (`tex/implicitTolerance.tex`) of `arXiv:2507.18282`.
-/

@[expose] public section

namespace Papers.arxiv_2507_18282

open Matrix Polynomial Real
open scoped Matrix

/-! ### 1. Stage-2 Discrete Rayleigh Quotients -/

section RayleighQuotients

/-- Weighted discrete Rayleigh quotient `(φ, L φ)_W / (φ, φ)_W` with weight matrix `W`. -/
noncomputable def weightedRayleighQuotient {I : Type*} [Fintype I]
    (L W : Matrix I I ℝ) (φ : I → ℝ) : ℝ :=
  dotProduct φ (W *ᵥ (L *ᵥ φ)) / dotProduct φ (W *ᵥ φ)

/-- Definitional unfolding of `weightedRayleighQuotient`. -/
theorem weightedRayleighQuotient_def {I : Type*} [Fintype I]
    (L W : Matrix I I ℝ) (φ : I → ℝ) :
    weightedRayleighQuotient L W φ = dotProduct φ (W *ᵥ (L *ᵥ φ)) / dotProduct φ (W *ᵥ φ) := rfl

/-- With the identity weight matrix, `weightedRayleighQuotient` reduces to
`Matrix.rayleighQuotient`. -/
theorem weightedRayleighQuotient_one {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (φ : I → ℝ) :
    weightedRayleighQuotient L 1 φ = Matrix.rayleighQuotient L φ := by
  rw [weightedRayleighQuotient_def, Matrix.rayleighQuotient_def, one_mulVec, one_mulVec]

/-- Unweighted Rayleigh quotient summed over a subset `S` of active grid points. -/
noncomputable def subsetRayleighQuotient {I : Type*} [Fintype I]
    (L : Matrix I I ℝ) (S : Finset I) (φ : I → ℝ) : ℝ :=
  (∑ i ∈ S, φ i * (L *ᵥ φ) i) / (∑ i ∈ S, (φ i) ^ 2)

/-- Definitional unfolding of `subsetRayleighQuotient`. -/
theorem subsetRayleighQuotient_def {I : Type*} [Fintype I]
    (L : Matrix I I ℝ) (S : Finset I) (φ : I → ℝ) :
    subsetRayleighQuotient L S φ = (∑ i ∈ S, φ i * (L *ᵥ φ) i) / (∑ i ∈ S, (φ i) ^ 2) := rfl

/-- Summing `subsetRayleighQuotient` over all points recovers `Matrix.rayleighQuotient`. -/
theorem subsetRayleighQuotient_univ {I : Type*} [Fintype I] (L : Matrix I I ℝ) (φ : I → ℝ) :
    subsetRayleighQuotient L Finset.univ φ = Matrix.rayleighQuotient L φ := by
  rw [subsetRayleighQuotient_def, Matrix.rayleighQuotient_def]; simp only [dotProduct, sq]

/-- Exact eigenvalue recovery by the weighted discrete Rayleigh quotient on any nonzero
eigenvector of `L` with positive-definite discrete inner-product weight matrix `W`. -/
theorem weightedRayleighQuotient_of_eigenvector {I : Type*} [Fintype I]
    {L W : Matrix I I ℝ} {lam : ℝ} {φ : I → ℝ}
    (hW : W.PosDef) (hφ0 : φ ≠ 0) (heig : L *ᵥ φ = -(lam ^ 2) • φ) :
    weightedRayleighQuotient L W φ = -(lam ^ 2) := by
  have hden : 0 < dotProduct φ (W *ᵥ φ) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hW).2 hφ0
  rw [weightedRayleighQuotient_def, heig, mulVec_smul, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ hden.ne']

/-- Exact eigenvalue recovery by the unweighted active-subset Rayleigh quotient over any subset
`S` on which the eigenvector `φ` is not identically zero. -/
theorem subsetRayleighQuotient_of_eigenvector {I : Type*} [Fintype I]
    {L : Matrix I I ℝ} {S : Finset I} {lam : ℝ} {φ : I → ℝ}
    (heig : L *ᵥ φ = -(lam ^ 2) • φ) (hS : ∃ i ∈ S, φ i ≠ 0) :
    subsetRayleighQuotient L S φ = -(lam ^ 2) := by
  obtain ⟨i₀, hi₀S, hi₀⟩ := hS
  have hden : 0 < ∑ i ∈ S, (φ i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (φ i)) ⟨i₀, hi₀S, sq_pos_of_ne_zero hi₀⟩
  have hnum : ∑ i ∈ S, φ i * (L *ᵥ φ) i = -(lam ^ 2) * ∑ i ∈ S, (φ i) ^ 2 := by
    rw [heig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [subsetRayleighQuotient_def, hnum, mul_div_cancel_right₀ _ hden.ne']

/-- Exact quadratic Rayleigh-quotient error identity for a symmetric matrix `L`: an
$O(\varepsilon)$ orthogonal perturbation of a unit eigenvector yields an $O(\varepsilon^2)$
eigenvalue error. -/
theorem rayleighQuotient_quadratic_error {I : Type*} [Fintype I]
    {L : Matrix I I ℝ} (hL : L.IsSymm) {φ e : I → ℝ} {μ : ℝ}
    (heig : L *ᵥ φ = μ • φ) (hunit : dotProduct φ φ = 1) (horth : dotProduct φ e = 0)
    (ε : ℝ) :
    Matrix.rayleighQuotient L (φ + ε • e) - μ =
      ε ^ 2 * (dotProduct e (L *ᵥ e) - μ * dotProduct e e) /
        (1 + ε ^ 2 * dotProduct e e) := by
  have hee : 0 ≤ dotProduct e e := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (e i)
  have hden_pos : 0 < 1 + ε ^ 2 * dotProduct e e := by nlinarith [sq_nonneg ε]
  have heφ : dotProduct e φ = 0 := by rw [dotProduct_comm, horth]
  have hφLe : dotProduct φ (L *ᵥ e) = 0 := by
    calc dotProduct φ (L *ᵥ e) = dotProduct (Lᵀ *ᵥ φ) e := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = μ * dotProduct φ e := by rw [hL, heig, smul_dotProduct, smul_eq_mul]
      _ = 0 := by rw [horth, mul_zero]
  have hden : dotProduct (φ + ε • e) (φ + ε • e) = 1 + ε ^ 2 * dotProduct e e := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hunit, horth, heφ]; ring
  have hnum : dotProduct (φ + ε • e) (L *ᵥ (φ + ε • e)) =
      μ + ε ^ 2 * dotProduct e (L *ᵥ e) := by
    rw [mulVec_add, mulVec_smul]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      heig, hunit, heφ, hφLe]; ring
  rw [Matrix.rayleighQuotient_def, hnum, hden]
  have hne := hden_pos.ne'
  field_simp; ring

/-- Quantitative $O(\varepsilon^2)$ bound for the Rayleigh-quotient error of a perturbed unit
eigenvector of a symmetric matrix. -/
theorem abs_rayleighQuotient_quadratic_error_le {I : Type*} [Fintype I]
    {L : Matrix I I ℝ} (hL : L.IsSymm) {φ e : I → ℝ} {μ : ℝ}
    (heig : L *ᵥ φ = μ • φ) (hunit : dotProduct φ φ = 1) (horth : dotProduct φ e = 0)
    (ε : ℝ) :
    |Matrix.rayleighQuotient L (φ + ε • e) - μ| ≤
      ε ^ 2 * |dotProduct e (L *ᵥ e) - μ * dotProduct e e| := by
  have hee : 0 ≤ dotProduct e e := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (e i)
  have hden_ge : 1 ≤ 1 + ε ^ 2 * dotProduct e e := by nlinarith [sq_nonneg ε]
  rw [rayleighQuotient_quadratic_error hL heig hunit horth ε, abs_div, abs_mul,
    abs_of_nonneg (sq_nonneg ε), abs_of_pos (lt_of_lt_of_le zero_lt_one hden_ge)]
  exact div_le_self (mul_nonneg (sq_nonneg ε) (abs_nonneg _)) hden_ge

end RayleighQuotients

/-! ### 2. Active-Point Constraint Elimination and Generalized Eigenvalue Problems -/

section ConstraintElimination

/-- Extension of an active-point vector `y` to the full grid `I_a ⊕ I_c` by solving the inactive
constraint equation `B_ca y + B_cc z = 0`. -/
noncomputable def applyBoundaryConditions {I_a I_c : Type*} [Fintype I_a] [Fintype I_c]
    [DecidableEq I_c] (B_cc : Matrix I_c I_c ℝ) (B_ca : Matrix I_c I_a ℝ)
    (y : I_a → ℝ) : I_a ⊕ I_c → ℝ :=
  Sum.elim y (-(B_cc⁻¹ *ᵥ (B_ca *ᵥ y)))

/-- Definitional unfolding of `applyBoundaryConditions`. -/
theorem applyBoundaryConditions_def {I_a I_c : Type*} [Fintype I_a] [Fintype I_c]
    [DecidableEq I_c] (B_cc : Matrix I_c I_c ℝ) (B_ca : Matrix I_c I_a ℝ) (y : I_a → ℝ) :
    applyBoundaryConditions B_cc B_ca y = Sum.elim y (-(B_cc⁻¹ *ᵥ (B_ca *ᵥ y))) := rfl

/-- Evaluation of `applyBoundaryConditions` on an active point. -/
@[simp]
theorem applyBoundaryConditions_inl {I_a I_c : Type*} [Fintype I_a] [Fintype I_c]
    [DecidableEq I_c] (B_cc : Matrix I_c I_c ℝ) (B_ca : Matrix I_c I_a ℝ)
    (y : I_a → ℝ) (i : I_a) :
    applyBoundaryConditions B_cc B_ca y (Sum.inl i) = y i := rfl

/-- Evaluation of `applyBoundaryConditions` on an inactive constraint point. -/
@[simp]
theorem applyBoundaryConditions_inr {I_a I_c : Type*} [Fintype I_a] [Fintype I_c]
    [DecidableEq I_c] (B_cc : Matrix I_c I_c ℝ) (B_ca : Matrix I_c I_a ℝ)
    (y : I_a → ℝ) (j : I_c) :
    applyBoundaryConditions B_cc B_ca y (Sum.inr j) = -(B_cc⁻¹ *ᵥ (B_ca *ᵥ y)) j := rfl

/-- Additivity of `applyBoundaryConditions`. -/
theorem applyBoundaryConditions_add {I_a I_c : Type*} [Fintype I_a] [Fintype I_c]
    [DecidableEq I_c] (B_cc : Matrix I_c I_c ℝ) (B_ca : Matrix I_c I_a ℝ) (y₁ y₂ : I_a → ℝ) :
    applyBoundaryConditions B_cc B_ca (y₁ + y₂) =
      applyBoundaryConditions B_cc B_ca y₁ + applyBoundaryConditions B_cc B_ca y₂ := by
  ext x; cases x with
  | inl i => rfl
  | inr j => simp only [applyBoundaryConditions_inr, Pi.add_apply, mulVec_add]; ring

/-- Homogeneity of `applyBoundaryConditions`. -/
theorem applyBoundaryConditions_smul {I_a I_c : Type*} [Fintype I_a] [Fintype I_c]
    [DecidableEq I_c] (B_cc : Matrix I_c I_c ℝ) (B_ca : Matrix I_c I_a ℝ)
    (c : ℝ) (y : I_a → ℝ) :
    applyBoundaryConditions B_cc B_ca (c • y) = c • applyBoundaryConditions B_cc B_ca y := by
  ext x; cases x with
  | inl i => rfl
  | inr j =>
    simp only [applyBoundaryConditions_inr, Pi.smul_apply, mulVec_smul, smul_eq_mul]; ring

/-- Restriction of a full grid function on `I_a ⊕ I_c` to its active-point values on `I_a`. -/
def restrictActive {I_a I_c : Type*} (v : I_a ⊕ I_c → ℝ) : I_a → ℝ :=
  v ∘ Sum.inl

/-- Definitional unfolding of `restrictActive`. -/
theorem restrictActive_def {I_a I_c : Type*} (v : I_a ⊕ I_c → ℝ) :
    restrictActive v = v ∘ Sum.inl := rfl

/-- Pointwise evaluation of `restrictActive`. -/
@[simp]
theorem restrictActive_apply {I_a I_c : Type*} (v : I_a ⊕ I_c → ℝ) (i : I_a) :
    restrictActive v i = v (Sum.inl i) := rfl

/-- Schur-complement reduced operator `L_aa - L_ac B_cc⁻¹ B_ca` on the active points. -/
noncomputable def reducedActiveOperator {I_a I_c : Type*} [Fintype I_c] [DecidableEq I_c]
    (L_aa : Matrix I_a I_a ℝ) (L_ac : Matrix I_a I_c ℝ)
    (B_ca : Matrix I_c I_a ℝ) (B_cc : Matrix I_c I_c ℝ) : Matrix I_a I_a ℝ :=
  L_aa - L_ac * B_cc⁻¹ * B_ca

/-- Definitional unfolding of `reducedActiveOperator`. -/
theorem reducedActiveOperator_def {I_a I_c : Type*} [Fintype I_c] [DecidableEq I_c]
    (L_aa : Matrix I_a I_a ℝ) (L_ac : Matrix I_a I_c ℝ)
    (B_ca : Matrix I_c I_a ℝ) (B_cc : Matrix I_c I_c ℝ) :
    reducedActiveOperator L_aa L_ac B_ca B_cc = L_aa - L_ac * B_cc⁻¹ * B_ca := rfl

/-- Restricting the boundary-condition extension back to active points recovers the input. -/
@[simp]
theorem restrictActive_applyBoundaryConditions {I_a I_c : Type*} [Fintype I_a] [Fintype I_c]
    [DecidableEq I_c] (B_cc : Matrix I_c I_c ℝ) (B_ca : Matrix I_c I_a ℝ) (y : I_a → ℝ) :
    restrictActive (applyBoundaryConditions B_cc B_ca y) = y := rfl

/-- Applying the block operator to `applyBoundaryConditions B_cc B_ca y` vanishes identically on
the inactive constraint rows whenever `B_cc` is invertible. -/
theorem constraint_zero_applyBoundaryConditions {I_a I_c : Type*} [Fintype I_a] [Fintype I_c]
    [DecidableEq I_c] (L_aa : Matrix I_a I_a ℝ) (L_ac : Matrix I_a I_c ℝ)
    (B_ca : Matrix I_c I_a ℝ) {B_cc : Matrix I_c I_c ℝ} (hB : IsUnit B_cc) (y : I_a → ℝ) :
    (Matrix.fromBlocks L_aa L_ac B_ca B_cc *ᵥ applyBoundaryConditions B_cc B_ca y) ∘ Sum.inr =
      0 := by
  have hmul : B_cc * B_cc⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B_cc ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  ext j
  simp only [Function.comp_apply, applyBoundaryConditions_def, Matrix.fromBlocks_mulVec,
    Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg, mulVec_mulVec,
    ← Matrix.mul_assoc, hmul, Matrix.one_mul, Pi.zero_apply, add_neg_cancel]

/-- The active rows of `A *ᵥ applyBoundaryConditions B_cc B_ca y` match the Schur-complement
reduced active operator. -/
theorem active_mulVec_applyBoundaryConditions {I_a I_c : Type*} [Fintype I_a] [Fintype I_c]
    [DecidableEq I_c] (L_aa : Matrix I_a I_a ℝ) (L_ac : Matrix I_a I_c ℝ)
    (B_ca : Matrix I_c I_a ℝ) (B_cc : Matrix I_c I_c ℝ) (y : I_a → ℝ) :
    restrictActive
        (Matrix.fromBlocks L_aa L_ac B_ca B_cc *ᵥ applyBoundaryConditions B_cc B_ca y) =
      reducedActiveOperator L_aa L_ac B_ca B_cc *ᵥ y := by
  ext i
  simp only [restrictActive_apply, applyBoundaryConditions_def, reducedActiveOperator_def,
    Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sub_mulVec, mulVec_neg, Matrix.mul_assoc, mulVec_mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply]
  ring

/-- Equivalence between the singular-mass generalized eigenvalue problem `A x = μ B x` on
active and inactive grid points and the regular reduced eigenvalue problem on active points. -/
theorem gep_iff_reduced_evp {I_a I_c : Type*} [Fintype I_a] [Fintype I_c]
    [DecidableEq I_a] [DecidableEq I_c]
    {L_aa : Matrix I_a I_a ℝ} {L_ac : Matrix I_a I_c ℝ}
    {B_ca : Matrix I_c I_a ℝ} {B_cc : Matrix I_c I_c ℝ}
    (hB : IsUnit B_cc) (μ : ℝ) (x : I_a ⊕ I_c → ℝ) :
    Matrix.fromBlocks L_aa L_ac B_ca B_cc *ᵥ x =
        μ • (Matrix.fromBlocks (1 : Matrix I_a I_a ℝ) 0 0 0 *ᵥ x) ↔
      x = applyBoundaryConditions B_cc B_ca (restrictActive x) ∧
        reducedActiveOperator L_aa L_ac B_ca B_cc *ᵥ restrictActive x =
          μ • restrictActive x := by
  have hlinv : B_cc⁻¹ * B_cc = 1 :=
    Matrix.nonsing_inv_mul B_cc ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have hx : x = Sum.elim (restrictActive x) (x ∘ Sum.inr) := by ext u; cases u <;> rfl
  constructor
  · intro h
    rw [hx, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have hin : B_ca *ᵥ restrictActive x + B_cc *ᵥ (x ∘ Sum.inr) = 0 := by
      ext j; simpa using congrFun h (Sum.inr j)
    have hact : L_aa *ᵥ restrictActive x + L_ac *ᵥ (x ∘ Sum.inr) = μ • restrictActive x := by
      ext i; simpa using congrFun h (Sum.inl i)
    have hxc : x ∘ Sum.inr = -(B_cc⁻¹ *ᵥ (B_ca *ᵥ restrictActive x)) := by
      have h1 := congrArg (B_cc⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_right hin)
      rwa [mulVec_mulVec, hlinv, one_mulVec, mulVec_neg] at h1
    refine ⟨by rw [applyBoundaryConditions_def, ← hxc]; exact hx, ?_⟩
    rw [reducedActiveOperator_def, sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [hxc, mulVec_neg] at hact; simpa [sub_eq_add_neg] using hact
  · rintro ⟨hxbc, heig⟩
    rw [hxbc]
    ext u; cases u with
    | inl i =>
      have hi := congrFun (active_mulVec_applyBoundaryConditions L_aa L_ac B_ca B_cc
        (restrictActive x)) i
      simp only [restrictActive_apply] at hi
      rw [hi, heig]; simp [applyBoundaryConditions_def, Matrix.fromBlocks_mulVec]
    | inr j =>
      have hj := congrFun (constraint_zero_applyBoundaryConditions L_aa L_ac B_ca hB
        (restrictActive x)) j
      simp only [Function.comp_apply, Pi.zero_apply] at hj
      rw [hj]; simp [applyBoundaryConditions_def, Matrix.fromBlocks_mulVec]

/-- Equivalence between `A x = μ B x` and the reciprocal generalized eigenvalue problem
`B x = μ⁻¹ A x` for nonzero eigenvalues `μ ≠ 0`. -/
theorem gep_iff_reciprocal_gep {I : Type*} [Fintype I]
    (A B : Matrix I I ℝ) {μ : ℝ} (hμ : μ ≠ 0) (x : I → ℝ) :
    A *ᵥ x = μ • (B *ᵥ x) ↔ B *ᵥ x = μ⁻¹ • (A *ᵥ x) := by
  constructor <;> intro h <;> rw [h, smul_smul]
  · rw [inv_mul_cancel₀ hμ, one_smul]
  · rw [mul_inv_cancel₀ hμ, one_smul]

/-- Block implicit time-stepping matrix on `I_a ⊕ I_c` coupling the active implicit wave
equation with the inactive boundary/interpolation constraint block. -/
noncomputable def constrainedImplicitStepMatrix {I_a I_c : Type*} [DecidableEq I_a]
    (L_aa : Matrix I_a I_a ℝ) (L_ac : Matrix I_a I_c ℝ)
    (B_ca : Matrix I_c I_a ℝ) (B_cc : Matrix I_c I_c ℝ) (dt : ℝ) :
    Matrix (I_a ⊕ I_c) (I_a ⊕ I_c) ℝ :=
  Matrix.fromBlocks (1 - (dt ^ 2 / 2) • L_aa) (-(dt ^ 2 / 2) • L_ac) B_ca B_cc

/-- Definitional unfolding of `constrainedImplicitStepMatrix`. -/
theorem constrainedImplicitStepMatrix_def {I_a I_c : Type*} [DecidableEq I_a]
    (L_aa : Matrix I_a I_a ℝ) (L_ac : Matrix I_a I_c ℝ)
    (B_ca : Matrix I_c I_a ℝ) (B_cc : Matrix I_c I_c ℝ) (dt : ℝ) :
    constrainedImplicitStepMatrix L_aa L_ac B_ca B_cc dt =
      Matrix.fromBlocks (1 - (dt ^ 2 / 2) • L_aa) (-(dt ^ 2 / 2) • L_ac) B_ca B_cc := rfl

private lemma isUnit_constrainedImplicitStepMatrix {I_a I_c : Type*}
    [Fintype I_a] [Fintype I_c] [DecidableEq I_a] [DecidableEq I_c]
    {L_aa : Matrix I_a I_a ℝ} {L_ac : Matrix I_a I_c ℝ}
    {B_ca : Matrix I_c I_a ℝ} {B_cc : Matrix I_c I_c ℝ} {dt : ℝ}
    (hB : IsUnit B_cc)
    (hS : IsUnit (implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc) dt)) :
    IsUnit (constrainedImplicitStepMatrix L_aa L_ac B_ca B_cc dt) := by
  set M_ac := -(dt ^ 2 / 2) • L_ac
  set S := implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc) dt
  have hBdet : IsUnit B_cc.det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hBinv : B_cc⁻¹ * B_cc = 1 := Matrix.nonsing_inv_mul B_cc hBdet
  have hfac : constrainedImplicitStepMatrix L_aa L_ac B_ca B_cc dt =
      Matrix.fromBlocks (1 : Matrix I_a I_a ℝ) (M_ac * B_cc⁻¹) 0 1 *
        Matrix.fromBlocks S 0 B_ca B_cc := by
    rw [constrainedImplicitStepMatrix_def, Matrix.fromBlocks_multiply]
    congr 1
    · ext i j
      simp only [S, M_ac, implicitStepMatrix_def, reducedActiveOperator_def, Matrix.one_mul,
        neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · rw [Matrix.mul_zero, zero_add, Matrix.mul_assoc, hBinv, Matrix.mul_one]
    · simp
    · simp
  rw [Matrix.isUnit_iff_isUnit_det, hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul, one_mul]
  exact hSdet.mul hBdet

private lemma constrainedImplicitStepMatrix_inv_mulVec_mass {I_a I_c : Type*}
    [Fintype I_a] [Fintype I_c] [DecidableEq I_a] [DecidableEq I_c]
    {L_aa : Matrix I_a I_a ℝ} {L_ac : Matrix I_a I_c ℝ}
    {B_ca : Matrix I_c I_a ℝ} {B_cc : Matrix I_c I_c ℝ} {dt : ℝ}
    (hB : IsUnit B_cc)
    (hS : IsUnit (implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc) dt))
    (v : I_a ⊕ I_c → ℝ) :
    (constrainedImplicitStepMatrix L_aa L_ac B_ca B_cc dt)⁻¹ *ᵥ
        (Matrix.fromBlocks (1 : Matrix I_a I_a ℝ) 0 0 0 *ᵥ v) =
      applyBoundaryConditions B_cc B_ca
        ((implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc) dt)⁻¹ *ᵥ
          restrictActive v) := by
  set M := constrainedImplicitStepMatrix L_aa L_ac B_ca B_cc dt
  set S := implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc) dt
  set w := S⁻¹ *ᵥ restrictActive v
  have hMinv : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_constrainedImplicitStepMatrix hB hS))
  have hBmul : B_cc * B_cc⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B_cc ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have hSmul : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  have hact : M *ᵥ applyBoundaryConditions B_cc B_ca w =
      Matrix.fromBlocks (1 : Matrix I_a I_a ℝ) 0 0 0 *ᵥ v := by
    have hv : v = Sum.elim (restrictActive v) (v ∘ Sum.inr) := by ext u; cases u <;> rfl
    conv_rhs => rw [hv, Matrix.fromBlocks_mulVec]
    rw [show M = Matrix.fromBlocks (1 - (dt ^ 2 / 2) • L_aa) (-(dt ^ 2 / 2) • L_ac) B_ca B_cc
        from rfl, applyBoundaryConditions_def, Matrix.fromBlocks_mulVec]
    ext u; cases u with
    | inl i =>
      simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec,
        add_zero]
      have hmat :
          (1 - (dt ^ 2 / 2) • L_aa) + (-(dt ^ 2 / 2) • L_ac) * (-(B_cc⁻¹ * B_ca)) = S := by
        ext r c
        simp only [S, implicitStepMatrix_def, reducedActiveOperator_def, Matrix.mul_neg,
          neg_smul, Matrix.smul_mul, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hSw : S *ᵥ w = restrictActive v := by simp only [w, mulVec_mulVec, hSmul, one_mulVec]
      have hrow := congrFun (congrArg (· *ᵥ w) hmat) i
      rw [hSw] at hrow
      simpa only [add_mulVec, Matrix.mul_neg, neg_mulVec, mulVec_neg, mulVec_mulVec] using hrow
    | inr j =>
      simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg, mulVec_mulVec,
        ← Matrix.mul_assoc, hBmul, Matrix.one_mul, add_neg_cancel, zero_mulVec, add_zero,
        Pi.zero_apply]
  rw [← hact, mulVec_mulVec, hMinv, one_mulVec]

/-- Constrained implicit three-level wave time stepping on `I_a ⊕ I_c`. -/
noncomputable def constrainedImplicitWaveStep {I_a I_c : Type*}
    [Fintype I_a] [Fintype I_c] [DecidableEq I_a] [DecidableEq I_c]
    (L_aa : Matrix I_a I_a ℝ) (L_ac : Matrix I_a I_c ℝ)
    (B_ca : Matrix I_c I_a ℝ) (B_cc : Matrix I_c I_c ℝ)
    (dt : ℝ) (V : I_a ⊕ I_c → ℝ) : ℕ → (I_a ⊕ I_c → ℝ)
  | 0 => V
  | 1 => (constrainedImplicitStepMatrix L_aa L_ac B_ca B_cc dt)⁻¹ *ᵥ
      (Matrix.fromBlocks (1 : Matrix I_a I_a ℝ) 0 0 0 *ᵥ V)
  | n + 2 => (2 : ℝ) • ((constrainedImplicitStepMatrix L_aa L_ac B_ca B_cc dt)⁻¹ *ᵥ
        (Matrix.fromBlocks (1 : Matrix I_a I_a ℝ) 0 0 0 *ᵥ
          constrainedImplicitWaveStep L_aa L_ac B_ca B_cc dt V (n + 1))) -
      constrainedImplicitWaveStep L_aa L_ac B_ca B_cc dt V n

/-- One constrained discrete WaveHoltz filter application on a full grid function. -/
noncomputable def takeOneWaveHoltzStep {I_a I_c : Type*}
    [Fintype I_a] [Fintype I_c] [DecidableEq I_a] [DecidableEq I_c]
    (L_aa : Matrix I_a I_a ℝ) (L_ac : Matrix I_a I_c ℝ)
    (B_ca : Matrix I_c I_a ℝ) (B_cc : Matrix I_c I_c ℝ)
    (ω : ℝ) (N_p N_t : ℕ) (V : I_a ⊕ I_c → ℝ) : I_a ⊕ I_c → ℝ :=
  let T_f : ℝ := (N_p : ℝ) * (2 * Real.pi / ω)
  let dt : ℝ := T_f / (N_t : ℝ)
  let α : ℝ := Real.optimalDiscreteFilterAlpha (ω * dt)
  (2 / T_f) • ∑ n ∈ Finset.range (N_t + 1),
    (dt * Real.uniformTrapWeight N_t n * (Real.cos (ω * ((n : ℝ) * dt)) - α / 2)) •
      constrainedImplicitWaveStep L_aa L_ac B_ca B_cc dt V n

/-- Matrix-free EigenWave matrix-vector product on active points: extend by boundary conditions,
take one constrained WaveHoltz step, and restrict back to active points. -/
noncomputable def eigenWaveMatVec {I_a I_c : Type*}
    [Fintype I_a] [Fintype I_c] [DecidableEq I_a] [DecidableEq I_c]
    (L_aa : Matrix I_a I_a ℝ) (L_ac : Matrix I_a I_c ℝ)
    (B_ca : Matrix I_c I_a ℝ) (B_cc : Matrix I_c I_c ℝ)
    (ω : ℝ) (N_p N_t : ℕ) (y : I_a → ℝ) : I_a → ℝ :=
  restrictActive (takeOneWaveHoltzStep L_aa L_ac B_ca B_cc ω N_p N_t
    (applyBoundaryConditions B_cc B_ca y))

/-- Definitional unfolding of `eigenWaveMatVec`. -/
theorem eigenWaveMatVec_def {I_a I_c : Type*}
    [Fintype I_a] [Fintype I_c] [DecidableEq I_a] [DecidableEq I_c]
    (L_aa : Matrix I_a I_a ℝ) (L_ac : Matrix I_a I_c ℝ)
    (B_ca : Matrix I_c I_a ℝ) (B_cc : Matrix I_c I_c ℝ)
    (ω : ℝ) (N_p N_t : ℕ) (y : I_a → ℝ) :
    eigenWaveMatVec L_aa L_ac B_ca B_cc ω N_p N_t y =
      restrictActive (takeOneWaveHoltzStep L_aa L_ac B_ca B_cc ω N_p N_t
        (applyBoundaryConditions B_cc B_ca y)) := rfl

private lemma constrainedImplicitWaveStep_applyBoundaryConditions {I_a I_c : Type*}
    [Fintype I_a] [Fintype I_c] [DecidableEq I_a] [DecidableEq I_c]
    {L_aa : Matrix I_a I_a ℝ} {L_ac : Matrix I_a I_c ℝ}
    {B_ca : Matrix I_c I_a ℝ} {B_cc : Matrix I_c I_c ℝ} {dt : ℝ}
    (hB : IsUnit B_cc)
    (hS : IsUnit (implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc) dt))
    (y : I_a → ℝ) :
    ∀ n : ℕ, constrainedImplicitWaveStep L_aa L_ac B_ca B_cc dt
        (applyBoundaryConditions B_cc B_ca y) n =
      applyBoundaryConditions B_cc B_ca
        (implicitWaveStep (reducedActiveOperator L_aa L_ac B_ca B_cc) dt y n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      change (constrainedImplicitStepMatrix L_aa L_ac B_ca B_cc dt)⁻¹ *ᵥ
          (Matrix.fromBlocks (1 : Matrix I_a I_a ℝ) 0 0 0 *ᵥ
            applyBoundaryConditions B_cc B_ca y) =
        applyBoundaryConditions B_cc B_ca
          ((implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc) dt)⁻¹ *ᵥ y)
      rw [constrainedImplicitStepMatrix_inv_mulVec_mass hB hS,
        restrictActive_applyBoundaryConditions]
    | m + 2 =>
      change (2 : ℝ) • ((constrainedImplicitStepMatrix L_aa L_ac B_ca B_cc dt)⁻¹ *ᵥ
            (Matrix.fromBlocks (1 : Matrix I_a I_a ℝ) 0 0 0 *ᵥ
              constrainedImplicitWaveStep L_aa L_ac B_ca B_cc dt
                (applyBoundaryConditions B_cc B_ca y) (m + 1))) -
          constrainedImplicitWaveStep L_aa L_ac B_ca B_cc dt
            (applyBoundaryConditions B_cc B_ca y) m =
        applyBoundaryConditions B_cc B_ca
          ((2 : ℝ) • ((implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc) dt)⁻¹ *ᵥ
              implicitWaveStep (reducedActiveOperator L_aa L_ac B_ca B_cc) dt y (m + 1)) -
            implicitWaveStep (reducedActiveOperator L_aa L_ac B_ca B_cc) dt y m)
      rw [ih (m + 1) (by omega), ih m (by omega),
        constrainedImplicitStepMatrix_inv_mulVec_mass hB hS,
        restrictActive_applyBoundaryConditions, ← applyBoundaryConditions_smul]
      ext u; cases u with
      | inl i => rfl
      | inr j =>
        simp only [applyBoundaryConditions_inr, Pi.sub_apply, Pi.smul_apply, mulVec_sub,
          mulVec_smul, smul_eq_mul]; ring

/-- Exact active-point reduction: the matrix-free constrained WaveHoltz matrix-vector product
equals the implicit EigenWave matrix of the Schur-complement reduced active operator. -/
theorem eigenWaveMatVec_eq_reduced {I_a I_c : Type*}
    [Fintype I_a] [Fintype I_c] [DecidableEq I_a] [DecidableEq I_c]
    {L_aa : Matrix I_a I_a ℝ} {L_ac : Matrix I_a I_c ℝ}
    {B_ca : Matrix I_c I_a ℝ} {B_cc : Matrix I_c I_c ℝ}
    {ω : ℝ} {N_p N_t : ℕ} (hB : IsUnit B_cc)
    (hS : IsUnit (implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc)
      (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ))))
    (y : I_a → ℝ) :
    eigenWaveMatVec L_aa L_ac B_ca B_cc ω N_p N_t y =
      implicitEigenWaveMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc) ω N_p N_t *ᵥ y := by
  rw [eigenWaveMatVec_def, takeOneWaveHoltzStep, implicitEigenWaveMatrix_mulVec]
  ext i
  simp only [restrictActive_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [constrainedImplicitWaveStep_applyBoundaryConditions hB hS y n, applyBoundaryConditions_inl]

/-- The matrix-free constrained WaveHoltz matrix-vector product preserves every reduced discrete
eigenvector with eigenvalue `correctedDiscreteWaveHoltzBeta`. -/
theorem eigenWaveMatVec_eigenvector {I_a I_c : Type*}
    [Fintype I_a] [Fintype I_c] [DecidableEq I_a] [DecidableEq I_c]
    {L_aa : Matrix I_a I_a ℝ} {L_ac : Matrix I_a I_c ℝ}
    {B_ca : Matrix I_c I_a ℝ} {B_cc : Matrix I_c I_c ℝ}
    {ω lam : ℝ} {N_p N_t : ℕ} {y : I_a → ℝ} (hB : IsUnit B_cc)
    (hS : IsUnit (implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc)
      (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ))))
    (hy : reducedActiveOperator L_aa L_ac B_ca B_cc *ᵥ y = -(lam ^ 2) • y) :
    eigenWaveMatVec L_aa L_ac B_ca B_cc ω N_p N_t y =
      correctedDiscreteWaveHoltzBeta ω N_p N_t lam • y := by
  rw [eigenWaveMatVec_eq_reduced hB hS y, implicitEigenWaveMatrix_mulVec_eigenvector hS hy]

end ConstraintElimination

/-! ### 3. Basic Arnoldi Factorization, Ritz Residual, and Two-Stage EigenWave -/

section ArnoldiAndRitz

/-- Arnoldi projection and Krylov-subspace spanning identity: $H_m = V_m^* A V_m$ and the columns
of $V_m$ span $\mathcal{K}_m(A, v)$. -/
theorem arnoldi_projection_eq {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v m) = m) :
    (Matrix.arnoldiQ A v m)ᴴ * A * Matrix.arnoldiQ A v m = Matrix.arnoldiH A v m ∧
      Submodule.span 𝕜 (Set.range fun r : Fin m ↦ Matrix.arnoldiVec A v r) =
        Module.End.krylovSubspace A.toEuclideanLin v m ∧
      Submodule.span 𝕜 (Set.range fun r : Fin m ↦ fun i : I ↦ Matrix.arnoldiQ A v m i r) =
        Module.End.krylovSubspace A.mulVecLin v.ofLp m :=
  ⟨Matrix.conjTranspose_arnoldiQ_mul_mul hm hdim,
    Matrix.span_arnoldiVec_eq_krylovSubspace hdim,
    Matrix.span_col_arnoldiQ_eq_krylovSubspace hdim⟩

/-- Exact Arnoldi Ritz residual identity and Euclidean residual norm formula: for any
$(k + 1)$-step Arnoldi decomposition and Ritz eigenpair $H y = \theta y$, the residual is
$A (Q y) - \theta (Q y) = (h_{\mathrm{sub}} y_k) q_{\mathrm{next}}$. -/
theorem arnoldi_ritz_residual_eq {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} {k : ℕ} {Q : Matrix I (Fin (k + 1)) 𝕜}
    {H : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜} {h_sub : 𝕜} {q_next : EuclideanSpace 𝕜 I}
    (h : A.IsArnoldiDecomp Q H h_sub q_next) {y : Fin (k + 1) → 𝕜} {θ : 𝕜}
    (hy : H *ᵥ y = θ • y) :
    A *ᵥ (Q *ᵥ y) - θ • (Q *ᵥ y) = (h_sub * y (Fin.last k)) • q_next.ofLp ∧
      ‖WithLp.toLp 2 (A *ᵥ (Q *ᵥ y) - θ • (Q *ᵥ y))‖ =
        ‖h_sub‖ * ‖y (Fin.last k)‖ * ‖q_next‖ := by
  obtain ⟨_, _, _, _, hAQ_mat⟩ := Matrix.isArnoldiDecomp_iff.mp h
  have hvec : A *ᵥ (Q *ᵥ y) - θ • (Q *ᵥ y) = (h_sub * y (Fin.last k)) • q_next.ofLp := by
    have hAQ := congrArg (· *ᵥ y) hAQ_mat
    rw [← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, hy, mulVec_smul] at hAQ
    rw [hAQ, add_sub_cancel_left]
    ext i
    simp only [mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp only [Fin.val_last, ↓reduceIte]; ring
    · intro j _ hne
      have hj : (j : ℕ) ≠ k := fun heq ↦ hne (Fin.ext heq)
      simp [hj]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  refine ⟨hvec, ?_⟩
  rw [hvec]
  change ‖(h_sub * y (Fin.last k)) • q_next‖ = _
  rw [norm_smul, norm_mul]

/-- Exact eigenpair recovery at Arnoldi happy breakdown: if $h_{\mathrm{sub}} = 0$, every Ritz
pair $(\theta, Q y)$ with $y \ne 0$ is an exact eigenpair of $A$. -/
theorem arnoldi_happy_breakdown_exact_eigenpair {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] {A : Matrix I I 𝕜} {k : ℕ} {Q : Matrix I (Fin k) 𝕜}
    {H : Matrix (Fin k) (Fin k) 𝕜} {h_sub : 𝕜} {q_next : EuclideanSpace 𝕜 I}
    (h : A.IsArnoldiDecomp Q H h_sub q_next) (hh : h_sub = 0)
    {y : Fin k → 𝕜} {θ : 𝕜} (hy0 : y ≠ 0) (hy : H *ᵥ y = θ • y) :
    Q *ᵥ y ≠ 0 ∧ A *ᵥ (Q *ᵥ y) = θ • (Q *ᵥ y) := by
  obtain ⟨hQ, _, _, _, _⟩ := Matrix.isArnoldiDecomp_iff.mp h
  refine ⟨fun hQy ↦ hy0 ?_, ?_⟩
  · have h1 := congrArg (Qᴴ *ᵥ ·) hQy
    rwa [mulVec_mulVec, hQ, one_mulVec, mulVec_zero] at h1
  · rw [mulVec_mulVec, h.mul_eq_of_eq_zero hh, ← mulVec_mulVec, hy, mulVec_smul]

/-- Spectral identification for symmetric negative-semidefinite operators: if `φ` is an
eigenvector of `implicitEigenWaveMatrix L ω N_p N_t` with eigenvalue `θ` and no distinct
eigenvalue of `L` maps to `θ` under `correctedDiscreteWaveHoltzBeta`, then `φ` is an exact
eigenvector of `L` with eigenvalue `-(lam ^ 2)`. -/
theorem eigenvector_of_implicitEigenWaveMatrix_eigenvector {I : Type*} [Fintype I]
    [DecidableEq I] {L : Matrix I I ℝ} (hL : (-L).PosSemidef) {ω lam θ : ℝ} {N_p N_t : ℕ}
    {φ : I → ℝ}
    (hsep : ∀ i : I,
      correctedDiscreteWaveHoltzBeta ω N_p N_t (Real.sqrt (hL.isHermitian.eigenvalues i)) = θ →
        hL.isHermitian.eigenvalues i = lam ^ 2)
    (heig : implicitEigenWaveMatrix L ω N_p N_t *ᵥ φ = θ • φ) :
    L *ᵥ φ = -(lam ^ 2) • φ := by
  have hM : IsUnit (implicitStepMatrix L (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ))) :=
    (posDef_implicitStepMatrix hL _).isUnit
  set b := hL.isHermitian.eigenvectorBasis
  let x : EuclideanSpace ℝ I := WithLp.toLp 2 φ
  have hrepr : φ = ∑ i : I, (b.repr x i) • (b i).ofLp := by
    have hx := b.sum_repr x
    ext j; simpa [x] using (congrArg (fun u : EuclideanSpace ℝ I ↦ u.ofLp j) hx).symm
  have hbeig : ∀ i : I, L *ᵥ (b i).ofLp =
      -(Real.sqrt (hL.isHermitian.eigenvalues i) ^ 2) • (b i).ofLp := fun i ↦ by
    have hneg := hL.isHermitian.mulVec_eigenvectorBasis i
    rw [Real.sq_sqrt (hL.eigenvalues_nonneg i)]
    rwa [neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hneg
  have hSφ : implicitEigenWaveMatrix L ω N_p N_t *ᵥ φ =
      ∑ i : I, (correctedDiscreteWaveHoltzBeta ω N_p N_t
          (Real.sqrt (hL.isHermitian.eigenvalues i)) * b.repr x i) • (b i).ofLp := by
    conv_lhs => rw [hrepr]
    exact implicitEigenWaveMatrix_mulVec_sum_eigenvectors Finset.univ hM _ _ _ fun i _ ↦ hbeig i
  have hθφ : θ • φ = ∑ i : I, (θ * b.repr x i) • (b i).ofLp := by
    conv_lhs => rw [hrepr]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
  have hcoeff : ∀ i : I, b.repr x i ≠ 0 → hL.isHermitian.eigenvalues i = lam ^ 2 := by
    intro i hi
    have hdiff : ∑ j : I,
        ((correctedDiscreteWaveHoltzBeta ω N_p N_t
          (Real.sqrt (hL.isHermitian.eigenvalues j)) - θ) * b.repr x j) • b j = 0 := by
      apply WithLp.ofLp_injective 2
      have h0 : implicitEigenWaveMatrix L ω N_p N_t *ᵥ φ - θ • φ = 0 := sub_eq_zero.mpr heig
      rw [hSφ, hθφ, ← Finset.sum_sub_distrib] at h0
      rw [WithLp.ofLp_zero, ← h0]
      ext r
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
        WithLp.ofLp_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hlin := Fintype.linearIndependent_iff.mp b.toBasis.linearIndependent _ hdiff i
    exact hsep i (sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right hi))
  conv_lhs => rw [hrepr]
  conv_rhs => rw [hrepr]
  rw [mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : b.repr x i = 0
  · simp [hi]
  · rw [mulVec_smul, hbeig i, Real.sq_sqrt (hL.eigenvalues_nonneg i), hcoeff i hi, smul_smul,
      smul_smul, mul_comm]

/-- Two-stage EigenWave Arnoldi theorem: applying Arnoldi to
`S = implicitEigenWaveMatrix L ω N_p N_t`, happy breakdown yields exact eigenvectors
`φ = Q *ᵥ y` of `S`, and when `φ` lies in the `-(lam ^ 2)`-eigenspace of `L`, Stage-2 unweighted
Rayleigh quotient recovers `-(lam ^ 2)`. -/
theorem eigenWave_arnoldi_stage_one {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (ω : ℝ) (N_p N_t : ℕ) (v : EuclideanSpace ℝ I)
    {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank ℝ
      (Module.End.krylovSubspace (implicitEigenWaveMatrix L ω N_p N_t).toEuclideanLin v m) = m)
    (hbreak : Matrix.arnoldiSubdiag (implicitEigenWaveMatrix L ω N_p N_t) v (m - 1) = 0)
    {y : Fin m → ℝ} {θ : ℝ} (hy0 : y ≠ 0)
    (hy : Matrix.arnoldiH (implicitEigenWaveMatrix L ω N_p N_t) v m *ᵥ y = θ • y) :
    let S := implicitEigenWaveMatrix L ω N_p N_t
    let φ := Matrix.arnoldiQ S v m *ᵥ y
    φ ≠ 0 ∧ S *ᵥ φ = θ • φ ∧
      ∀ lam : ℝ, L *ᵥ φ = -(lam ^ 2) • φ →
        subsetRayleighQuotient L Finset.univ φ = -(lam ^ 2) := by
  intro S φ
  obtain ⟨hφ0, hSeig⟩ := arnoldi_happy_breakdown_exact_eigenpair
    (Matrix.isArnoldiDecomp_arnoldi hm hdim) hbreak hy0 hy
  refine ⟨hφ0, hSeig, fun lam hLeig ↦ ?_⟩
  have hex : ∃ i ∈ (Finset.univ : Finset I), φ i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hφ0 (funext fun i ↦ hall i (Finset.mem_univ i))
  exact subsetRayleighQuotient_of_eigenvector hLeig hex

/-- Complete two-stage EigenWave Arnoldi recovery for symmetric negative-semidefinite `L`: under
happy breakdown and filter separation at `θ`, the Stage-2 Rayleigh quotient recovers `-(lam ^ 2)`
directly from the Stage-1 Ritz vector. -/
theorem eigenWave_arnoldi_two_stage_recovery {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℝ} (hL : (-L).PosSemidef) (ω : ℝ) (N_p N_t : ℕ) (v : EuclideanSpace ℝ I)
    {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank ℝ
      (Module.End.krylovSubspace (implicitEigenWaveMatrix L ω N_p N_t).toEuclideanLin v m) = m)
    (hbreak : Matrix.arnoldiSubdiag (implicitEigenWaveMatrix L ω N_p N_t) v (m - 1) = 0)
    {y : Fin m → ℝ} {θ lam : ℝ} (hy0 : y ≠ 0)
    (hy : Matrix.arnoldiH (implicitEigenWaveMatrix L ω N_p N_t) v m *ᵥ y = θ • y)
    (hsep : ∀ i : I,
      correctedDiscreteWaveHoltzBeta ω N_p N_t (Real.sqrt (hL.isHermitian.eigenvalues i)) = θ →
        hL.isHermitian.eigenvalues i = lam ^ 2) :
    let φ := Matrix.arnoldiQ (implicitEigenWaveMatrix L ω N_p N_t) v m *ᵥ y
    φ ≠ 0 ∧ L *ᵥ φ = -(lam ^ 2) • φ ∧ subsetRayleighQuotient L Finset.univ φ = -(lam ^ 2) := by
  intro φ
  obtain ⟨hφ0, hSeig, hrec⟩ :=
    eigenWave_arnoldi_stage_one L ω N_p N_t v hm hdim hbreak hy0 hy
  have hLeig := eigenvector_of_implicitEigenWaveMatrix_eigenvector hL hsep hSeig
  exact ⟨hφ0, hLeig, hrec lam hLeig⟩

end ArnoldiAndRitz

/-! ### 4. Implicitly Restarted Arnoldi Method (IRAM) -/

section IRAM

private lemma mul_apply_eq_zero_of_lowerBandwidth {m p q : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i l : Fin m, (l : ℕ) + p < (i : ℕ) → A i l = 0)
    (hB : ∀ l j : Fin m, (j : ℕ) + q < (l : ℕ) → B l j = 0)
    {i j : Fin m} (hij : (j : ℕ) + (p + q) < (i : ℕ)) :
    (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hAl : (l : ℕ) + p < (i : ℕ)
  · rw [hA i l hAl, zero_mul]
  · rw [hB l j (by omega), mul_zero]

private lemma isUpperHessenberg_add_smul_one {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsUpperHessenberg) (μ : ℝ) :
    (H + μ • (1 : Matrix (Fin m) (Fin m) ℝ)).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff] at hH ⊢
  intro i j hij
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [hH i j hij, Matrix.one_apply_ne hne]

private lemma transpose_mul_of_mem_unitaryGroup {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := by
  have h1 : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  have h2 : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  exact ⟨h2, h1⟩

private lemma vecMulVec_mul {I m n : Type*} [Fintype m]
    (f : I → ℝ) (r : m → ℝ) (Q : Matrix m n ℝ) :
    Matrix.vecMulVec f r * Q = Matrix.vecMulVec f (r ᵥ* Q) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma arnoldi_mul_right_orthogonal {I : Type*} [Fintype I] {m : ℕ}
    {A : Matrix I I ℝ} {V : Matrix I (Fin m) ℝ} {H Q : Matrix (Fin m) (Fin m) ℝ}
    {f : I → ℝ} {r : Fin m → ℝ}
    (hAV : A * V = V * H + Matrix.vecMulVec f r)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    A * (V * Q) = (V * Q) * (Qᵀ * H * Q) + Matrix.vecMulVec f (r ᵥ* Q) := by
  obtain ⟨_, hQQt⟩ := transpose_mul_of_mem_unitaryGroup hQ
  calc A * (V * Q) = (A * V) * Q := by rw [Matrix.mul_assoc]
    _ = V * H * Q + Matrix.vecMulVec f (r ᵥ* Q) := by
          rw [hAV, Matrix.add_mul, vecMulVec_mul, Matrix.mul_assoc]
    _ = V * (Q * Qᵀ) * H * Q + Matrix.vecMulVec f (r ᵥ* Q) := by rw [hQQt, Matrix.mul_one]
    _ = (V * Q) * (Qᵀ * H * Q) + Matrix.vecMulVec f (r ᵥ* Q) := by simp only [Matrix.mul_assoc]

private lemma isUpperTriangular_apply_zero {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.IsUpperTriangular) {i j : Fin m} (hij : (j : ℕ) < (i : ℕ)) : R i j = 0 :=
  hR (show (j : Fin m) < i from Fin.lt_def.mpr hij)

/-- Single shifted QR step preserves upper Hessenberg structure: if `H` is upper Hessenberg and
`H - μ • 1 = Q * R` with orthogonal `Q`, upper triangular `R`, and invertible `R`, then `Q` is
upper Hessenberg and `Qᵀ * H * Q = R * Q + μ • 1` is upper Hessenberg. -/
theorem shifted_qr_isUpperHessenberg {m : ℕ} {H Q R : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsUpperHessenberg) (μ : ℝ)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) (hR_tri : R.IsUpperTriangular)
    (hR_unit : IsUnit R) (hQR : H - μ • 1 = Q * R) :
    Q.IsUpperHessenberg ∧
      Qᵀ * H * Q = R * Q + μ • 1 ∧
      (Qᵀ * H * Q).IsUpperHessenberg := by
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR_unit
  have hRinv_tri : R⁻¹.IsUpperTriangular := by
    let _ : Invertible R := Matrix.invertibleOfIsUnitDet R hRdet
    exact Matrix.blockTriangular_inv_of_blockTriangular hR_tri
  have hQ_eq : Q = (H - μ • 1) * R⁻¹ := by
    rw [hQR, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one]
  have hHsub : (H - μ • 1).IsUpperHessenberg := by
    rw [sub_eq_add_neg, ← neg_smul]; exact isUpperHessenberg_add_smul_one hH (-μ)
  have hQ_hess : Q.IsUpperHessenberg := by
    rw [hQ_eq, Matrix.isUpperHessenberg_fin_iff]
    intro i j hij
    exact mul_apply_eq_zero_of_lowerBandwidth (p := 1) (q := 0)
      (fun a b hab ↦ (Matrix.isUpperHessenberg_fin_iff.mp hHsub) a b hab)
      (fun a b hab ↦ isUpperTriangular_apply_zero hRinv_tri (by omega))
      (by omega)
  obtain ⟨hQtQ, _⟩ := transpose_mul_of_mem_unitaryGroup hQ
  have hHplus : Qᵀ * H * Q = R * Q + μ • 1 := by
    calc Qᵀ * H * Q = Qᵀ * (Q * R + μ • 1) * Q := by rw [eq_add_of_sub_eq hQR]
      _ = (Qᵀ * Q) * R * Q + μ • (Qᵀ * Q) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc]
      _ = R * Q + μ • 1 := by rw [hQtQ, Matrix.one_mul]
  have hHplus_hess : (Qᵀ * H * Q).IsUpperHessenberg := by
    rw [hHplus]
    refine isUpperHessenberg_add_smul_one ?_ μ
    rw [Matrix.isUpperHessenberg_fin_iff]
    intro i j hij
    exact mul_apply_eq_zero_of_lowerBandwidth (p := 0) (q := 1)
      (fun a b hab ↦ isUpperTriangular_apply_zero hR_tri (by omega))
      (fun a b hab ↦ (Matrix.isUpperHessenberg_fin_iff.mp hQ_hess) a b hab)
      (by omega)
  exact ⟨hQ_hess, hHplus, hHplus_hess⟩

/-- Shifted-QR update of an Arnoldi factorization: given an `m`-step Arnoldi relation
`A * V = V * H + f ⊗ e_{m-1}ᵀ` and an orthogonal upper-Hessenberg factor `Q`, the updated basis
`Vplus = V * Q` satisfies `A * Vplus = Vplus * Hplus + f ⊗ (e_{m-1}ᵀ Q)` where
`(e_{m-1}ᵀ Q)_j = 0` for all `j + 1 < m - 1` (shifting the residual row support right by one). -/
theorem iram_single_step_arnoldi_update {I : Type*} [Fintype I] {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix I I ℝ} {V : Matrix I (Fin m) ℝ} {H Q : Matrix (Fin m) (Fin m) ℝ} {f : I → ℝ}
    (hV : Vᵀ * V = 1) (hf : Vᵀ *ᵥ f = 0)
    (hAV : A * V = V * H + Matrix.vecMulVec f (Pi.single ⟨m - 1, Nat.sub_lt hm one_pos⟩ 1))
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) (hQ_hess : Q.IsUpperHessenberg) :
    let Vplus := V * Q
    let Hplus := Qᵀ * H * Q
    let rplus : Fin m → ℝ := Pi.single ⟨m - 1, Nat.sub_lt hm one_pos⟩ (1 : ℝ) ᵥ* Q
    Vplusᵀ * Vplus = 1 ∧ Vplusᵀ *ᵥ f = 0 ∧
      A * Vplus = Vplus * Hplus + Matrix.vecMulVec f rplus ∧
      ∀ j : Fin m, (j : ℕ) + 1 < m - 1 → rplus j = 0 := by
  intro Vplus Hplus rplus
  obtain ⟨hQtQ, _⟩ := transpose_mul_of_mem_unitaryGroup hQ
  refine ⟨?_, ?_, arnoldi_mul_right_orthogonal hAV hQ, ?_⟩
  · calc Vplusᵀ * Vplus = Qᵀ * (Vᵀ * V) * Q := by
          simp [Vplus, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hQtQ]
  · calc Vplusᵀ *ᵥ f = Qᵀ *ᵥ (Vᵀ *ᵥ f) := by simp [Vplus, Matrix.transpose_mul, mulVec_mulVec]
      _ = 0 := by rw [hf, mulVec_zero]
  · intro j hj
    have hr : rplus j = Q ⟨m - 1, Nat.sub_lt hm one_pos⟩ j := by simp [rplus]
    rw [hr]
    exact (Matrix.isUpperHessenberg_fin_iff.mp hQ_hess) ⟨m - 1, Nat.sub_lt hm one_pos⟩ j hj

/-- Accumulated orthogonal matrix `Q_0 * ... * Q_{r-1}` after `r` shifted QR steps of IRAM. -/
def iramAccumQ {m p : ℕ} (Qs : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    Fin (p + 1) → Matrix (Fin m) (Fin m) ℝ :=
  Fin.induction 1 fun j prev ↦ prev * Qs j

/-- Sequence of orthogonally similar Hessenberg matrices `H^{(r)}` during `p` shifted QR steps. -/
def iramHessSeq {m p : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (Qs : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    Fin (p + 1) → Matrix (Fin m) (Fin m) ℝ :=
  Fin.induction H fun j prev ↦ (Qs j)ᵀ * prev * Qs j

/-- Base case `r = 0` of `iramAccumQ`. -/
@[simp]
theorem iramAccumQ_zero {m p : ℕ} (Qs : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    iramAccumQ Qs 0 = 1 := by simp [iramAccumQ]

/-- Inductive step of `iramAccumQ`. -/
@[simp]
theorem iramAccumQ_succ {m p : ℕ} (Qs : Fin p → Matrix (Fin m) (Fin m) ℝ) (j : Fin p) :
    iramAccumQ Qs j.succ = iramAccumQ Qs j.castSucc * Qs j := by simp [iramAccumQ]

/-- Base case `r = 0` of `iramHessSeq`. -/
@[simp]
theorem iramHessSeq_zero {m p : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (Qs : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    iramHessSeq H Qs 0 = H := by simp [iramHessSeq]

/-- Inductive step of `iramHessSeq`. -/
@[simp]
theorem iramHessSeq_succ {m p : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (Qs : Fin p → Matrix (Fin m) (Fin m) ℝ) (j : Fin p) :
    iramHessSeq H Qs j.succ = (Qs j)ᵀ * iramHessSeq H Qs j.castSucc * Qs j := by
  simp [iramHessSeq]

/-- Invariants of the `p`-step shifted QR loop in IRAM: for every step `r ≤ p`, `iramAccumQ` is
orthogonal with lower bandwidth `≤ r`, and `iramHessSeq H Qs r = Q_rᵀ * H * Q_r` is upper
Hessenberg. -/
theorem iram_shifted_qr_invariants {m p : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsUpperHessenberg) (μ : Fin p → ℝ)
    {Qs Rs : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hQ_orth : ∀ j : Fin p, Qs j ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (hQ_hess : ∀ j : Fin p, (Qs j).IsUpperHessenberg)
    (hR_tri : ∀ j : Fin p, (Rs j).IsUpperTriangular)
    (hQR : ∀ j : Fin p, iramHessSeq H Qs j.castSucc - μ j • 1 = Qs j * Rs j) :
    ∀ r : Fin (p + 1),
      iramAccumQ Qs r ∈ Matrix.unitaryGroup (Fin m) ℝ ∧
      iramHessSeq H Qs r = (iramAccumQ Qs r)ᵀ * H * iramAccumQ Qs r ∧
      (iramHessSeq H Qs r).IsUpperHessenberg ∧
      (∀ i l : Fin m, (l : ℕ) + (r : ℕ) < (i : ℕ) → iramAccumQ Qs r i l = 0) := by
  intro r
  induction r using Fin.induction with
  | zero =>
    refine ⟨one_mem _, by simp, hH, fun i l hil ↦ ?_⟩
    exact Matrix.one_apply_ne (fun h ↦ by subst h; simp at hil)
  | succ j ih =>
    obtain ⟨hacc_orth, hsim, _, hbw⟩ := ih
    obtain ⟨hQtQ, _⟩ := transpose_mul_of_mem_unitaryGroup (hQ_orth j)
    refine ⟨mul_mem hacc_orth (hQ_orth j), ?_, ?_, ?_⟩
    · rw [iramHessSeq_succ, hsim, iramAccumQ_succ, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    · have hplus : iramHessSeq H Qs j.succ = Rs j * Qs j + μ j • 1 := by
        rw [iramHessSeq_succ, eq_add_of_sub_eq (hQR j)]
        calc (Qs j)ᵀ * (Qs j * Rs j + μ j • 1) * Qs j
            = ((Qs j)ᵀ * Qs j) * Rs j * Qs j + μ j • ((Qs j)ᵀ * Qs j) := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_one, Matrix.mul_assoc]
          _ = Rs j * Qs j + μ j • 1 := by rw [hQtQ, Matrix.one_mul]
      rw [hplus]
      refine isUpperHessenberg_add_smul_one ?_ (μ j)
      rw [Matrix.isUpperHessenberg_fin_iff]
      intro i l hil
      exact mul_apply_eq_zero_of_lowerBandwidth (p := 0) (q := 1)
        (fun a b hab ↦ isUpperTriangular_apply_zero (hR_tri j) (by omega))
        (fun a b hab ↦ (Matrix.isUpperHessenberg_fin_iff.mp (hQ_hess j)) a b hab)
        (by omega)
    · intro i l hil
      rw [iramAccumQ_succ]
      exact mul_apply_eq_zero_of_lowerBandwidth (p := (j : ℕ)) (q := 1)
        (fun a b hab ↦ hbw a b hab)
        (fun a b hab ↦ (Matrix.isUpperHessenberg_fin_iff.mp (hQ_hess j)) a b hab)
        (by simpa using hil)

/-- Sorensen's multi-shift IRAM compression theorem: given a `(k + p)`-step Arnoldi factorization
`A * V = V * H + f ⊗ e_{k+p-1}ᵀ` (`1 ≤ k`, `1 ≤ p`) and an orthogonal matrix `Q` of lower
bandwidth `≤ p` such that `Hplus = Qᵀ * H * Q` is upper Hessenberg, truncating `Vplus = V * Q` and
`Hplus` to their leading `k` columns with updated residual
`f_k = Hplus(k, k - 1) • col(Vplus, k) + Q(k + p - 1, k - 1) • f` produces an exact `k`-step
Arnoldi factorization. -/
theorem iram_compression {I : Type*} [Fintype I] [DecidableEq I] {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p)
    {A : Matrix I I ℝ} {V : Matrix I (Fin (k + p)) ℝ}
    {H Q : Matrix (Fin (k + p)) (Fin (k + p)) ℝ} {f : I → ℝ}
    (hV : Vᵀ * V = 1) (hf : Vᵀ *ᵥ f = 0)
    (hAV : A * V = V * H + Matrix.vecMulVec f (Pi.single ⟨k + p - 1, by omega⟩ 1))
    (hQ : Q ∈ Matrix.unitaryGroup (Fin (k + p)) ℝ)
    (hQ_bw : ∀ i j : Fin (k + p), (j : ℕ) + p < (i : ℕ) → Q i j = 0)
    (hHplus : (Qᵀ * H * Q).IsUpperHessenberg) :
    let Vplus := V * Q
    let Hplus := Qᵀ * H * Q
    let V_k : Matrix I (Fin k) ℝ := Vplus.submatrix id (Fin.castAdd p)
    let H_k : Matrix (Fin k) (Fin k) ℝ := Hplus.submatrix (Fin.castAdd p) (Fin.castAdd p)
    let β_k : ℝ := Hplus ⟨k, by omega⟩ ⟨k - 1, by omega⟩
    let σ_k : ℝ := Q ⟨k + p - 1, by omega⟩ ⟨k - 1, by omega⟩
    let f_k : I → ℝ := β_k • (fun i ↦ Vplus i ⟨k, by omega⟩) + σ_k • f
    Vplusᵀ * Vplus = 1 ∧
      V_kᵀ * V_k = 1 ∧
      V_kᵀ *ᵥ f_k = 0 ∧
      H_k.IsUpperHessenberg ∧
      A * V_k = V_k * H_k + Matrix.vecMulVec f_k (Pi.single ⟨k - 1, by omega⟩ 1) ∧
      A.IsArnoldiDecomp V_k H_k ‖WithLp.toLp 2 f_k‖
        ((‖WithLp.toLp 2 f_k‖)⁻¹ • WithLp.toLp 2 f_k) := by
  intro Vplus Hplus V_k H_k β_k σ_k f_k
  obtain ⟨hQtQ, _⟩ := transpose_mul_of_mem_unitaryGroup hQ
  have hVplus_orth : Vplusᵀ * Vplus = 1 := by
    calc Vplusᵀ * Vplus = Qᵀ * (Vᵀ * V) * Q := by
          simp [Vplus, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hQtQ]
  have hVplus_f : Vplusᵀ *ᵥ f = 0 := by
    calc Vplusᵀ *ᵥ f = Qᵀ *ᵥ (Vᵀ *ᵥ f) := by simp [Vplus, Matrix.transpose_mul, mulVec_mulVec]
      _ = 0 := by rw [hf, mulVec_zero]
  have hVk_orth : V_kᵀ * V_k = 1 := by
    ext r s
    have h1 := congrFun (congrFun hVplus_orth (Fin.castAdd p r)) (Fin.castAdd p s)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, V_k,
      Matrix.submatrix_apply, id_eq] at h1 ⊢
    rw [h1]; simp [Fin.ext_iff]
  have hVk_fk : V_kᵀ *ᵥ f_k = 0 := by
    ext r
    simp only [mulVec, dotProduct, Matrix.transpose_apply, V_k, Matrix.submatrix_apply, id_eq,
      f_k, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_add,
      Finset.sum_add_distrib]
    have hcol : ∑ i : I, Vplus i (Fin.castAdd p r) * (β_k * Vplus i ⟨k, by omega⟩) = 0 := by
      have h1 := congrFun (congrFun hVplus_orth (Fin.castAdd p r)) ⟨k, by omega⟩
      have hne : Fin.castAdd p r ≠ ⟨k, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne,
        ↓reduceIte] at h1
      calc ∑ i : I, Vplus i (Fin.castAdd p r) * (β_k * Vplus i ⟨k, by omega⟩)
          = β_k * ∑ i : I, Vplus i (Fin.castAdd p r) * Vplus i ⟨k, by omega⟩ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [h1, mul_zero]
    have hfr : ∑ i : I, Vplus i (Fin.castAdd p r) * (σ_k * f i) = 0 := by
      have h1 := congrFun hVplus_f (Fin.castAdd p r)
      simp only [mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h1
      calc ∑ i : I, Vplus i (Fin.castAdd p r) * (σ_k * f i)
          = σ_k * ∑ i : I, Vplus i (Fin.castAdd p r) * f i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [h1, mul_zero]
    rw [hcol, hfr, add_zero]
  have hHk_hess : H_k.IsUpperHessenberg := by
    rw [Matrix.isUpperHessenberg_fin_iff] at hHplus ⊢
    intro i j hij; exact hHplus (Fin.castAdd p i) (Fin.castAdd p j) (by simpa using hij)
  have hAVplus := arnoldi_mul_right_orthogonal hAV hQ
  have hAVk : A * V_k = V_k * H_k + Matrix.vecMulVec f_k (Pi.single ⟨k - 1, by omega⟩ 1) := by
    ext i j
    have hij := congrFun (congrFun hAVplus i) (Fin.castAdd p j)
    have hL : (A * V_k) i j = (A * Vplus) i (Fin.castAdd p j) := by simp [Matrix.mul_apply, V_k]
    rw [hL, hij]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, vecMul, dotProduct, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsplit : (Vplus * Hplus) i (Fin.castAdd p j) =
        (V_k * H_k) i j +
          if j = ⟨k - 1, by omega⟩ then β_k * Vplus i ⟨k, by omega⟩ else 0 := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
      change (∑ r : Fin k, V_k i r * H_k r j) + _ = _
      congr 1
      have htail :
          ∑ r : Fin p, Vplus i (Fin.natAdd k r) * Hplus (Fin.natAdd k r) (Fin.castAdd p j) =
            Vplus i (Fin.natAdd k ⟨0, hp⟩) * Hplus (Fin.natAdd k ⟨0, hp⟩) (Fin.castAdd p j) := by
        refine Finset.sum_eq_single (⟨0, hp⟩ : Fin p) (fun r _ hr0 ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ _) h)
        have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
        have hz : Hplus (Fin.natAdd k r) (Fin.castAdd p j) = 0 :=
          (Matrix.isUpperHessenberg_fin_iff.mp hHplus) (Fin.natAdd k r) (Fin.castAdd p j)
            (by simp; omega)
        rw [hz, mul_zero]
      rw [htail, show Fin.natAdd k ⟨0, hp⟩ = ⟨k, by omega⟩ from Fin.ext (by simp)]
      by_cases hj : j = ⟨k - 1, by omega⟩
      · subst hj
        simp only [↓reduceIte, β_k,
          show Fin.castAdd p (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from
            Fin.ext (by simp)]
        ring
      · have hjlt : (j : ℕ) + 1 < k := by
          have : (j : ℕ) ≠ k - 1 := fun h ↦ hj (Fin.ext h); omega
        have hz : Hplus ⟨k, by omega⟩ (Fin.castAdd p j) = 0 :=
          (Matrix.isUpperHessenberg_fin_iff.mp hHplus) ⟨k, by omega⟩ (Fin.castAdd p j)
            (by simpa using hjlt)
        simp only [hj, ↓reduceIte, hz, mul_zero]
    rw [hsplit]
    by_cases hj : j = ⟨k - 1, by omega⟩
    · subst hj
      have hcast : Fin.castAdd p (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by simp)
      simp only [↓reduceIte, hcast, f_k, σ_k, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      ring
    · have hjlt : (j : ℕ) + p < k + p - 1 := by
        have : (j : ℕ) ≠ k - 1 := fun h ↦ hj (Fin.ext h); omega
      simp [hj, hQ_bw ⟨k + p - 1, by omega⟩ (Fin.castAdd p j) (by simpa using hjlt)]
  refine ⟨hVplus_orth, hVk_orth, hVk_fk, hHk_hess, hAVk, ?_⟩
  rw [Matrix.isArnoldiDecomp_iff]
  set f_euc : EuclideanSpace ℝ I := WithLp.toLp 2 f_k
  set h_sub : ℝ := ‖f_euc‖
  set q_next : EuclideanSpace ℝ I := h_sub⁻¹ • f_euc
  refine ⟨by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hVk_orth, ?_, ?_,
    hHk_hess, ?_⟩
  · apply WithLp.ofLp_injective 2
    change V_kᴴ *ᵥ q_next.ofLp = 0
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    change V_kᵀ *ᵥ (h_sub⁻¹ • f_k) = 0
    rw [mulVec_smul, hVk_fk, smul_zero]
  · by_cases hf0 : f_euc = 0
    · left; simp [q_next, hf0]
    · right
      have hpos : 0 < h_sub := norm_pos_iff.mpr hf0
      simp only [q_next, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
      exact inv_mul_cancel₀ hpos.ne'
  · rw [hAVk]; congr 1; ext i j
    simp only [Matrix.vecMulVec_apply, Pi.single_apply, Matrix.of_apply]
    by_cases hj : (j : ℕ) + 1 = k
    · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj_eq h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hj h), mul_one]
      by_cases hf0 : f_euc = 0
      · have hfk0 : f_k = 0 := congrArg WithLp.ofLp hf0
        simp [h_sub, q_next, hf0, hfk0]
      · have hne : h_sub ≠ 0 := norm_ne_zero_iff.mpr hf0
        change f_k i = h_sub * (h_sub⁻¹ * f_k i)
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · have hj_ne : j ≠ ⟨k - 1, by omega⟩ := fun h ↦ hj (by simp [h]; omega)
      simp [hj, hj_ne]

private lemma iram_single_shift_filter_col0 {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hm : 1 < m) {A : Matrix I I ℝ} {V : Matrix I (Fin m) ℝ}
    {H Q R : Matrix (Fin m) (Fin m) ℝ} {f : I → ℝ} {r : Fin m → ℝ} {μ : ℝ}
    (hAV : A * V = V * H + Matrix.vecMulVec f r) (hr0 : r ⟨0, by omega⟩ = 0)
    (hR_tri : R.IsUpperTriangular) (hQR : H - μ • 1 = Q * R) :
    (A - μ • 1) *ᵥ (V *ᵥ Pi.single ⟨0, by omega⟩ 1) =
      R ⟨0, by omega⟩ ⟨0, by omega⟩ • ((V * Q) *ᵥ Pi.single ⟨0, by omega⟩ 1) := by
  have h1 : (A - μ • 1) * V = (V * Q) * R + Matrix.vecMulVec f r := by
    calc (A - μ • 1) * V = A * V - μ • V := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = V * (H - μ • 1) + Matrix.vecMulVec f r := by
            rw [hAV, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]; abel
      _ = (V * Q) * R + Matrix.vecMulVec f r := by rw [hQR, Matrix.mul_assoc]
  have hRe0 : R *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ) =
      R ⟨0, by omega⟩ ⟨0, by omega⟩ • Pi.single ⟨0, by omega⟩ 1 := by
    ext i
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · have hlt : (⟨0, by omega⟩ : Fin m) < i :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h))
      simp [hi, hR_tri (i := i) (j := ⟨0, by omega⟩) hlt]
  have hres0 : Matrix.vecMulVec f r *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ) = 0 := by
    ext i; simp [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, hr0]
  rw [mulVec_mulVec, h1, add_mulVec, hres0, add_zero, ← mulVec_mulVec, hRe0, mulVec_smul]

/-- Single-shift polynomial filtering property of IRAM (`m > 1`):
`(A - μ • 1) *ᵥ col(V, 0) = R 0 0 • col(V * Q, 0)`. -/
theorem iram_single_shift_filter {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hm : 1 < m) {A : Matrix I I ℝ} {V : Matrix I (Fin m) ℝ}
    {H Q R : Matrix (Fin m) (Fin m) ℝ} {f : I → ℝ} {μ : ℝ}
    (hAV : A * V = V * H + Matrix.vecMulVec f (Pi.single ⟨m - 1, by omega⟩ 1))
    (hR_tri : R.IsUpperTriangular) (hQR : H - μ • 1 = Q * R) :
    (A - μ • 1) *ᵥ (V *ᵥ Pi.single ⟨0, by omega⟩ 1) =
      R ⟨0, by omega⟩ ⟨0, by omega⟩ • ((V * Q) *ᵥ Pi.single ⟨0, by omega⟩ 1) := by
  refine iram_single_shift_filter_col0 hm hAV ?_ hR_tri hQR
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  simp [Pi.single_eq_of_ne hne]

/-- Multi-shift polynomial filtering property of IRAM: after `p < m` shifted QR steps with shifts
`μ : Fin p → ℝ`, applying the shift filter polynomial `∏ j, (A - μ j • 1)` to the original
starting vector `col(V, 0)` yields a scalar multiple of the restarted starting vector
`col(V * Q, 0)`. -/
theorem iram_multi_shift_filter {I : Type*} [Fintype I] [DecidableEq I] {m p : ℕ}
    (hpm : p < m) {A : Matrix I I ℝ} {V : Matrix I (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin m) ℝ} {f : I → ℝ}
    (hH : H.IsUpperHessenberg)
    (hAV : A * V = V * H + Matrix.vecMulVec f (Pi.single ⟨m - 1, by omega⟩ 1))
    (μ : Fin p → ℝ) {Qs Rs : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hQ_orth : ∀ j : Fin p, Qs j ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (hQ_hess : ∀ j : Fin p, (Qs j).IsUpperHessenberg)
    (hR_tri : ∀ j : Fin p, (Rs j).IsUpperTriangular)
    (hQR : ∀ j : Fin p, iramHessSeq H Qs j.castSucc - μ j • 1 = Qs j * Rs j) :
    Polynomial.aeval A (∏ j : Fin p, (Polynomial.X - Polynomial.C (μ j))) *ᵥ
        (V *ᵥ Pi.single ⟨0, by omega⟩ 1) =
      (∏ j : Fin p, Rs j ⟨0, by omega⟩ ⟨0, by omega⟩) •
        ((V * iramAccumQ Qs (Fin.last p)) *ᵥ Pi.single ⟨0, by omega⟩ 1) := by
  have hinv := iram_shifted_qr_invariants hH μ hQ_orth hQ_hess hR_tri hQR
  have hstep : ∀ r : Fin (p + 1),
      Polynomial.aeval A
          (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (r : ℕ)),
            (Polynomial.X - Polynomial.C (μ j))) *ᵥ (V *ᵥ Pi.single ⟨0, by omega⟩ 1) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (r : ℕ)),
          Rs j ⟨0, by omega⟩ ⟨0, by omega⟩) •
          ((V * iramAccumQ Qs r) *ᵥ Pi.single ⟨0, by omega⟩ 1) := by
    intro r
    induction r using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hfilt : Finset.univ.filter (fun l : Fin p ↦ (l : ℕ) < (j.succ : ℕ)) =
          insert j (Finset.univ.filter (fun l : Fin p ↦ (l : ℕ) < (j.castSucc : ℕ))) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
      have hnotmem : j ∉ Finset.univ.filter (fun l : Fin p ↦ (l : ℕ) < (j.castSucc : ℕ)) := by
        simp
      rw [hfilt, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem, map_mul,
        ← mulVec_mulVec, ih, mulVec_smul]
      rw [show Polynomial.aeval A (Polynomial.X - Polynomial.C (μ j)) = A - μ j • 1 by
        simp [Algebra.algebraMap_eq_smul_one]]
      obtain ⟨hacc_orth, hsim, _, hbw⟩ := hinv j.castSucc
      have hAVr : A * (V * iramAccumQ Qs j.castSucc) =
          (V * iramAccumQ Qs j.castSucc) * iramHessSeq H Qs j.castSucc +
            Matrix.vecMulVec f
              (Pi.single ⟨m - 1, by omega⟩ (1 : ℝ) ᵥ* iramAccumQ Qs j.castSucc) := by
        rw [hsim]; exact arnoldi_mul_right_orthogonal hAV hacc_orth
      have hr0 : (Pi.single ⟨m - 1, by omega⟩ (1 : ℝ) ᵥ* iramAccumQ Qs j.castSucc)
          ⟨0, by omega⟩ = 0 := by
        simp only [vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hbw ⟨m - 1, by omega⟩ ⟨0, by omega⟩ (by have := j.isLt; simp; omega)
      have hm1 : 1 < m := by have := j.isLt; omega
      rw [iram_single_shift_filter_col0 hm1 hAVr hr0 (hR_tri j) (hQR j), smul_smul, mul_comm,
        iramAccumQ_succ, Matrix.mul_assoc]
  have hfull : Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (Fin.last p : ℕ)) = Finset.univ := by
    ext j; simp
  simpa [hfull] using hstep (Fin.last p)

end IRAM

/-! ### 5. Concrete Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Active/inactive block Dirichlet Laplacian on 3 active interior points and 2 inactive boundary
points: Schur elimination recovers `-Matrix.dirichletLaplacian1D 3 1`, the extended discrete sine
modes solve the full generalized eigenvalue problem, and Stage-2 Rayleigh quotient recovers the
exact discrete eigenvalue. -/
theorem dirichlet3_active_constraint_witness (ω : ℝ) (N_p N_t : ℕ) (k : Fin 3) :
    let L_aa : Matrix (Fin 3) (Fin 3) ℝ := -Matrix.dirichletLaplacian1D 3 1
    let L_ac : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![0, 0], ![0, 1]]
    let B_ca : Matrix (Fin 2) (Fin 3) ℝ := 0
    let B_cc : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : ℝ := 2 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / 8)
    let φ : Fin 3 → ℝ := Matrix.discreteSineMode 3 k
    reducedActiveOperator L_aa L_ac B_ca B_cc = L_aa ∧
      Matrix.fromBlocks L_aa L_ac B_ca B_cc *ᵥ applyBoundaryConditions B_cc B_ca φ =
        (-(lam ^ 2)) •
          (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 0 *ᵥ
            applyBoundaryConditions B_cc B_ca φ) ∧
      eigenWaveMatVec L_aa L_ac B_ca B_cc ω N_p N_t φ =
        correctedDiscreteWaveHoltzBeta ω N_p N_t lam • φ ∧
      subsetRayleighQuotient L_aa Finset.univ φ = -(lam ^ 2) := by
  intro L_aa L_ac B_ca B_cc lam φ
  have hred : reducedActiveOperator L_aa L_ac B_ca B_cc = L_aa := by
    simp [reducedActiveOperator_def, B_ca]
  have hφ : L_aa *ᵥ φ = -(lam ^ 2) • φ := by
    have h0 := neg_dirichletLaplacian1D_mulVec_discreteSineMode 3 1 k
    push_cast at h0
    have harg : (2 / (1 : ℝ)) * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((3 : ℝ) + 1))) =
        lam := by simp only [lam]; ring_nf
    rw [harg] at h0; exact h0
  have hS : IsUnit (implicitStepMatrix (reducedActiveOperator L_aa L_ac B_ca B_cc)
      (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ))) := by
    rw [hred]
    exact (posDef_implicitStepMatrix_neg_dirichletLaplacian1D 3 one_ne_zero _).isUnit
  refine ⟨hred, ?_, ?_, ?_⟩
  · rw [gep_iff_reduced_evp (isUnit_one (M := Matrix (Fin 2) (Fin 2) ℝ))]
    exact ⟨by simp [B_cc], by rw [restrictActive_applyBoundaryConditions, hred, hφ]⟩
  · exact eigenWaveMatVec_eigenvector (isUnit_one (M := Matrix (Fin 2) (Fin 2) ℝ)) hS
      (by rwa [hred])
  · have hφ0 : φ ≠ 0 := Matrix.discreteSineMode_ne_zero 3 k
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin 3)), φ i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hφ0 (funext fun i ↦ hall i (Finset.mem_univ i))
    exact subsetRayleighQuotient_of_eigenvector hφ hex

/-- Non-trivial constraint elimination witness (`B_ca ≠ 0`): coupling a 3-point active Dirichlet
grid to a single ghost/interpolation constraint modifies the Schur complement strictly. -/
theorem ghost_constraint_schur_witness :
    let L_aa : Matrix (Fin 3) (Fin 3) ℝ := -Matrix.dirichletLaplacian1D 3 1
    let L_ac : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![0], ![0]]
    let B_ca : Matrix (Fin 1) (Fin 3) ℝ := ![![-1, 0, 0]]
    let B_cc : Matrix (Fin 1) (Fin 1) ℝ := ![![2]]
    IsUnit B_cc ∧
      reducedActiveOperator L_aa L_ac B_ca B_cc 0 0 = -3 / 2 ∧
      reducedActiveOperator L_aa L_ac B_ca B_cc ≠ L_aa := by
  intro L_aa L_ac B_ca B_cc
  have hBdet : B_cc.det = 2 := by rw [Matrix.det_fin_one]; rfl
  have hBunit : IsUnit B_cc :=
    (Matrix.isUnit_iff_isUnit_det B_cc).mpr
      (by rw [hBdet]; exact isUnit_iff_ne_zero.mpr two_ne_zero)
  let Binv : Matrix (Fin 1) (Fin 1) ℝ := ![![(1 / 2 : ℝ)]]
  have hBinv : B_cc⁻¹ = Binv := by
    have hmul : B_cc * Binv = 1 := by
      ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply]; simp [B_cc, Binv]
    have hlinv : B_cc⁻¹ * B_cc = 1 :=
      Matrix.nonsing_inv_mul B_cc ((Matrix.isUnit_iff_isUnit_det _).mp hBunit)
    calc B_cc⁻¹ = B_cc⁻¹ * (B_cc * Binv) := by rw [hmul, Matrix.mul_one]
      _ = Binv := by rw [← Matrix.mul_assoc, hlinv, Matrix.one_mul]
  have hL00 : L_aa 0 0 = -2 := by
    simp [L_aa, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have hred00 : reducedActiveOperator L_aa L_ac B_ca B_cc 0 0 = -3 / 2 := by
    rw [reducedActiveOperator_def, Matrix.sub_apply, hL00, hBinv]
    simp only [Matrix.mul_apply, Fin.sum_univ_one]
    simp [L_ac, B_ca, Binv]; norm_num
  refine ⟨hBunit, hred00, fun h ↦ ?_⟩
  have := congrFun (congrFun h 0) 0; linarith

/-- Concrete 3-step Arnoldi factorization and single-shift IRAM compression witness on the `3 × 3`
negative finite-difference Dirichlet Laplacian `A = -Matrix.dirichletLaplacian1D 3 1`. -/
theorem dirichlet3_arnoldi_and_iram_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := -Matrix.dirichletLaplacian1D 3 1
    let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 3) = 3 ∧
      A.IsArnoldiDecomp (Matrix.arnoldiQ A v 3) (Matrix.arnoldiH A v 3)
        (Matrix.arnoldiSubdiag A v 2) (Matrix.arnoldiVec A v 3) ∧
      Matrix.arnoldiSubdiag A v 2 = 0 ∧
      ∃ (Q R : Matrix (Fin 3) (Fin 3) ℝ),
        Q ∈ Matrix.unitaryGroup (Fin 3) ℝ ∧
        Q.IsUpperHessenberg ∧
        R.IsUpperTriangular ∧
        IsUnit R ∧
        A = Q * R ∧
        (Qᵀ * A * Q).IsUpperHessenberg ∧
        let V₂ : Matrix (Fin 3) (Fin 2) ℝ := Q.submatrix id (Fin.castAdd 1)
        let H₂ : Matrix (Fin 2) (Fin 2) ℝ :=
          (Qᵀ * A * Q).submatrix (Fin.castAdd 1) (Fin.castAdd 1)
        let f₂ : Fin 3 → ℝ := (Qᵀ * A * Q) 2 1 • (fun i ↦ Q i 2)
        V₂ᵀ * V₂ = 1 ∧ V₂ᵀ *ᵥ f₂ = 0 ∧
          A * V₂ = V₂ * H₂ + Matrix.vecMulVec f₂ (Pi.single 1 1) := by
  intro A v
  have hA_entries : A = ![![-2, 1, 0], ![1, -2, 1], ![0, 1, -2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have hA_hess : A.IsUpperHessenberg := by
    rw [Matrix.isUpperHessenberg_fin_iff, hA_entries]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hA_unit : IsUnit A := by
    have hdet : IsUnit (Matrix.dirichletLaplacian1D 3 1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.posDef_dirichletLaplacian1D 3 one_ne_zero).isUnit
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [A, Matrix.det_neg] using hdet.neg
  have hv0 : v.ofLp = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [v, EuclideanSpace.single]
  have hAv : (A.toEuclideanLin v).ofLp = ![-2, 1, 0] := by
    have hlin : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := rfl
    rw [hlin, hA_entries, hv0]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hA2v : ((A.toEuclideanLin ^ 2) v).ofLp = ![5, -4, 1] := by
    have hlin : ((A.toEuclideanLin ^ 2) v).ofLp = A *ᵥ (A.toEuclideanLin v).ofLp := by
      rw [sq]; rfl
    rw [hlin, hAv, hA_entries]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hli : LinearIndependent ℝ (fun r : Fin 3 ↦ (A.toEuclideanLin ^ (r : ℕ)) v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0) hg
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 1) hg
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 2) hg
    simp [Fin.sum_univ_three, one_apply_eq_self, hv0, hAv, hA2v] at h0 h1 h2
    intro i; fin_cases i <;> dsimp <;> linarith
  have hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 3) = 3 :=
    (Matrix.finrank_krylovSubspace_eq_iff_linearIndependent A v 3).mpr hli
  have hdec := Matrix.isArnoldiDecomp_arnoldi (by decide : 1 ≤ 3) hdim
  have hbreak : Matrix.arnoldiSubdiag A v 2 = 0 := by
    rw [show (2 : ℕ) = 3 - 1 by rfl,
      ← Matrix.krylovSubspace_succ_eq_self_iff_arnoldiSubdiag_eq_zero (by decide : 1 ≤ 3) hdim]
    have htop : Module.End.krylovSubspace A.toEuclideanLin v 3 = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hdim, finrank_euclideanSpace_fin])
    exact le_antisymm (by rw [htop]; exact le_top)
      (Module.End.krylovSubspace_mono _ _ (by decide : 3 ≤ 4))
  obtain ⟨Q, hQ_mem, R, hR_trap, _, hQR⟩ := Matrix.exists_qr_factorization A
  have hR_tri : R.IsUpperTriangular := Matrix.isUpperTrapezoidal_iff_isUpperTriangular.mp hR_trap
  have hR_unit : IsUnit R := by
    have hdet : (Q * R).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hQR ▸ hA_unit))
    rw [Matrix.det_mul, mul_ne_zero_iff] at hdet
    exact (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hdet.2)
  obtain ⟨hQ_hess, _, hHplus_hess⟩ :=
    shifted_qr_isUpperHessenberg hA_hess 0 hQ_mem hR_tri hR_unit (by simpa using hQR)
  have hAV1 : A * (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      1 * A + Matrix.vecMulVec (0 : Fin 3 → ℝ) (Pi.single ⟨2 + 1 - 1, by omega⟩ 1) := by
    ext i j; simp [Matrix.vecMulVec]
  have hcomp := iram_compression (k := 2) (p := 1) (by decide) (by decide)
    (V := (1 : Matrix (Fin 3) (Fin 3) ℝ)) (H := A) (Q := Q) (f := 0)
    (by simp) (by simp) hAV1 hQ_mem
    (fun i j hij ↦ (Matrix.isUpperHessenberg_fin_iff.mp hQ_hess) i j hij) hHplus_hess
  refine ⟨hdim, hdec, hbreak, Q, R, hQ_mem, hQ_hess, hR_tri, hR_unit, hQR, hHplus_hess,
    ?_, ?_, ?_⟩
  · simpa [Matrix.one_mul] using hcomp.2.1
  · simpa [Matrix.one_mul, smul_zero, add_zero] using hcomp.2.2.1
  · simpa [Matrix.one_mul, smul_zero, add_zero] using hcomp.2.2.2.2.1

end ConcreteWitnesses

end Papers.arxiv_2507_18282
