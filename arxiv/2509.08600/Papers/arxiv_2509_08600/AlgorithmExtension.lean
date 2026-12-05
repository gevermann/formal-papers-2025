module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tsirulev, "Computation of
   operator exponentials using the Dunford-Cauchy integral", arXiv:2509.08600 (v1),
   https://arxiv.org/abs/2509.08600v1, DOI: https://doi.org/10.1134/S1063779625700078. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08600.Algorithm

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Complex-Operator Extension, Holomorphic Calculus, and Determinant–Adjugate Coprimality

This module extends the Pauli-basis resolvent algorithm of
`Papers/arxiv_2509_08600/Algorithm.lean` in two directions over canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers under standard Lean axioms:

1. **General complex operators and holomorphic/analytic functional calculus:**
   `pauliComplexCombo`, `pauliComplexAlgoCoeff`, `pauliComplexAlgoMatrix`,
   `mem_spectrum_pauliComplexCombo_iff_det_eq_zero`, `spectrum_pauliComplexCombo_eq`,
   `resolvent_pauliComplexCombo_eq_sum`, `holoCalc_pauliComplexCombo_eq_sum_residue`,
   `analyticCalc_pauliComplexCombo_eq_sum_residue`, `holoCalc_pauliHamiltonian_eq_sum_residue`,
   and `pauliComplexCombo_univ_erase_eq`.
2. **Determinant–adjugate coprimality mechanism and degeneracy counterexample:**
   `pauliAlgoDetPoly`, `pauliAlgoAdjugate00Poly`,
   `pauliAlgoDetPoly_rootMultiplicity_sub_one_le_adjugate00Poly`,
   `dvd_pauliAlgoAdjugate00Poly_of_pow_dvd_detPoly`,
   `dvd_pauliAlgoAdjugate00Poly_of_sq_dvd_detPoly`, and the concrete 2-qubit counterexample
   `pauliAlgo_degenerate_coprime_counterexample` showing that eigenvalue degeneracy of $\hat{H}$
   alone does not force $\det(zI - A)$ and $\mathrm{Ad}^{(00)}_{zI - A}$ to share a root.
-/

@[expose] public section

namespace Papers.arxiv_2509_08600

open Filter Topology QuantumInformation
open scoped Matrix ComplexOrder Polynomial

/-! ### 1. Complex-Operator Extension and Holomorphic Functional Calculus -/

section ComplexExtension

/-- General complex Pauli linear combination $\hat{M} = \sum_{K \in \mathcal{T} \cup \{0\}}
c_K \hat{\sigma}_K$. -/
noncomputable def pauliComplexCombo {n : ℕ} (T : Finset (PauliKey n))
    (c : PauliKey n → ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ K ∈ insert (0 : PauliKey n) T, c K • pauliOp K

/-- Unfolding lemma for `pauliComplexCombo`. -/
theorem pauliComplexCombo_def {n : ℕ} (T : Finset (PauliKey n)) (c : PauliKey n → ℂ) :
    pauliComplexCombo T c = ∑ K ∈ insert (0 : PauliKey n) T, c K • pauliOp K := rfl

/-- Any complex Pauli combination supported on `insert 0 T` lies in `pauliSpanSubspace T`. -/
theorem pauliComplexCombo_mem_pauliSpanSubspace {n : ℕ} (T : Finset (PauliKey n))
    (c : PauliKey n → ℂ) : pauliComplexCombo T c ∈ pauliSpanSubspace T := by
  rw [pauliComplexCombo_def]
  exact Submodule.sum_mem _ fun K hK ↦ Submodule.smul_mem _ _ (pauliOp_mem_pauliSpanSubspace hK)

/-- Every matrix $M \in M_{2^n}(\mathbb{C})$ coincides with `pauliComplexCombo` on
`Finset.univ.erase 0` with Hilbert–Schmidt coordinates `pauliCoeff M`. -/
theorem pauliComplexCombo_univ_erase_eq {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    M = pauliComplexCombo (Finset.univ.erase (0 : PauliKey n)) (pauliCoeff M) := by
  rw [pauliComplexCombo_def, Finset.insert_erase (Finset.mem_univ (0 : PauliKey n))]
  exact eq_sum_pauliCoeff M

/-- Removing `0` from `Finset.univ` preserves closure under Pauli composition. -/
theorem isPauliComposeClosed_univ_erase_zero (n : ℕ) :
    IsPauliComposeClosed (Finset.univ.erase (0 : PauliKey n)) := by
  intro K _ L _
  rw [Finset.insert_erase (Finset.mem_univ (0 : PauliKey n))]
  exact Finset.mem_univ _

/-- Structure matrix coefficients for general complex Pauli combinations on
$\mathcal{T} \cup \{0\}$. -/
noncomputable def pauliComplexAlgoCoeff {n : ℕ} (T : Finset (PauliKey n))
    (c : PauliKey n → ℂ) (M K : PauliKey n) : ℂ :=
  ∑ L ∈ insert (0 : PauliKey n) T with pauliCompose K L = M, c L * pauliPhaseCoeff K L

/-- Unfolding lemma for `pauliComplexAlgoCoeff`. -/
theorem pauliComplexAlgoCoeff_def {n : ℕ} (T : Finset (PauliKey n))
    (c : PauliKey n → ℂ) (M K : PauliKey n) :
    pauliComplexAlgoCoeff T c M K =
      ∑ L ∈ insert (0 : PauliKey n) T with pauliCompose K L = M, c L * pauliPhaseCoeff K L :=
  rfl

/-- Diagonal entries of `pauliComplexAlgoCoeff` equal `c 0`. -/
@[simp]
theorem pauliComplexAlgoCoeff_self {n : ℕ} (T : Finset (PauliKey n))
    (c : PauliKey n → ℂ) (M : PauliKey n) : pauliComplexAlgoCoeff T c M M = c 0 := by
  rw [pauliComplexAlgoCoeff_def,
    Finset.sum_eq_single_of_mem 0
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 T, pauliCompose_zero_right M⟩)
      (fun L hL hne ↦ absurd (by
        have hcomp := (Finset.mem_filter.mp hL).2
        rw [pauliCompose_eq_iff, pauliCompose_self] at hcomp; exact hcomp.symm) hne),
    pauliPhaseCoeff_zero_right, mul_one]

/-- Single-term formula for `pauliComplexAlgoCoeff` when `T` is closed under Pauli composition.
-/
theorem pauliComplexAlgoCoeff_eq_single {n : ℕ} {T : Finset (PauliKey n)}
    (hcl : IsPauliComposeClosed T) (c : PauliKey n → ℂ)
    {K M : PauliKey n} (hK : K ∈ insert (0 : PauliKey n) T)
    (hM : M ∈ insert (0 : PauliKey n) T) :
    pauliComplexAlgoCoeff T c M K =
      c (pauliCompose K M) * pauliPhaseCoeff K (pauliCompose K M) := by
  have hcomp_mem : pauliCompose K M ∈ insert (0 : PauliKey n) T :=
    (isPauliComposeClosed_iff_insert_zero T).mp hcl K hK M hM
  refine Finset.sum_eq_single_of_mem (pauliCompose K M)
    (Finset.mem_filter.mpr ⟨hcomp_mem, pauliCompose_cancel_left K M⟩) fun L hL hne ↦ ?_
  exact absurd ((pauliCompose_eq_iff K L M).mp (Finset.mem_filter.mp hL).2).symm hne

/-- The `(1 + τ) × (1 + τ)` system matrix for a general complex operator on
$\mathcal{T} \cup \{0\}$. -/
noncomputable def pauliComplexAlgoMatrix {n τ : ℕ} {T : Finset (PauliKey n)}
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ :=
  Matrix.of fun i j ↦ pauliComplexAlgoCoeff T c (pauliAlgoKey κ i) (pauliAlgoKey κ j)

/-- Unfolding lemma for `pauliComplexAlgoMatrix`. -/
theorem pauliComplexAlgoMatrix_def {n τ : ℕ} {T : Finset (PauliKey n)}
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    pauliComplexAlgoMatrix c κ =
      Matrix.of fun i j ↦ pauliComplexAlgoCoeff T c (pauliAlgoKey κ i) (pauliAlgoKey κ j) :=
  rfl

/-- Entry formula for `pauliComplexAlgoMatrix`. -/
@[simp]
theorem pauliComplexAlgoMatrix_apply {n τ : ℕ} {T : Finset (PauliKey n)}
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i j : Fin (τ + 1)) :
    pauliComplexAlgoMatrix c κ i j =
      pauliComplexAlgoCoeff T c (pauliAlgoKey κ i) (pauliAlgoKey κ j) := rfl

/-- Right multiplication of `pauliOp (pauliAlgoKey κ j)` by `pauliComplexCombo T c`. -/
theorem pauliOp_mul_pauliComplexCombo {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (j : Fin (τ + 1)) :
    pauliOp (pauliAlgoKey κ j) * pauliComplexCombo T c =
      ∑ i : Fin (τ + 1), pauliComplexAlgoMatrix c κ i j • pauliOp (pauliAlgoKey κ i) := by
  rw [pauliComplexCombo_def]; exact pauliOp_mul_sum_subset h0 hcl κ Finset.Subset.rfl c j

/-- Right multiplication of a Pauli linear combination by `z • 1 - pauliComplexCombo T c`. -/
theorem pauliLinearCombo_mul_sub_pauliComplexCombo {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (z : ℂ) (r : Fin (τ + 1) → ℂ) :
    (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) *
        (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - pauliComplexCombo T c) =
      ∑ i : Fin (τ + 1),
        ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) -
          pauliComplexAlgoMatrix c κ) *ᵥ r) i • pauliOp (pauliAlgoKey κ i) :=
  pauliLinearCombo_mul_sub_of_basis_mul κ (pauliOp_mul_pauliComplexCombo h0 hcl c κ) z r

/-- Spectrum coincidence for arbitrary complex operators on a closed Pauli set. -/
theorem mem_spectrum_pauliComplexCombo_iff_det_eq_zero {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (z : ℂ) :
    z ∈ spectrum ℂ (pauliComplexCombo T c) ↔
      (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) -
        pauliComplexAlgoMatrix c κ).det = 0 :=
  spectrum_iff_det_eq_zero_of_right_action h0 κ _ _
    (pauliLinearCombo_mul_sub_pauliComplexCombo h0 hcl c κ) z

/-- Spectra of `pauliComplexCombo T c` and `pauliComplexAlgoMatrix c κ` coincide. -/
theorem spectrum_pauliComplexCombo_eq {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    spectrum ℂ (pauliComplexCombo T c) = spectrum ℂ (pauliComplexAlgoMatrix c κ) := by
  ext z
  rw [mem_spectrum_pauliComplexCombo_iff_det_eq_zero h0 hcl c κ z, mem_spectrum_iff_det_eq_zero]

/-- Spectral finsets of `pauliComplexCombo T c` and `pauliComplexAlgoMatrix c κ` coincide. -/
theorem spectrumFinset_pauliComplexCombo_eq {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    spectrumFinset (pauliComplexCombo T c) = spectrumFinset (pauliComplexAlgoMatrix c κ) := by
  ext z
  rw [mem_spectrumFinset_iff, mem_spectrumFinset_iff, spectrum_pauliComplexCombo_eq h0 hcl c κ]

/-- Resolvent sets of `pauliComplexCombo T c` and `pauliComplexAlgoMatrix c κ` coincide. -/
theorem resolventSet_pauliComplexCombo_eq {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    _root_.resolventSet ℂ (pauliComplexCombo T c) =
      _root_.resolventSet ℂ (pauliComplexAlgoMatrix c κ) := by
  ext z
  rw [_root_.spectrum.mem_resolventSet_iff, _root_.spectrum.mem_resolventSet_iff,
    ← _root_.spectrum.notMem_iff, ← _root_.spectrum.notMem_iff,
    spectrum_pauliComplexCombo_eq h0 hcl c κ]

/-- Resolvent expansion for general complex operators on a closed Pauli set. -/
theorem resolvent_pauliComplexCombo_eq_sum {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ (pauliComplexCombo T c)) :
    _root_.resolvent (pauliComplexCombo T c) z =
      ∑ i : Fin (τ + 1),
        _root_.resolvent (pauliComplexAlgoMatrix c κ) z i 0 • pauliOp (pauliAlgoKey κ i) :=
  resolvent_eq_sum_of_right_action h0 κ _ _
    (pauliLinearCombo_mul_sub_pauliComplexCombo h0 hcl c κ) hz

/-- Holomorphic functional calculus formula for general complex operators on a closed Pauli set.
-/
theorem holoCalc_pauliComplexCombo_eq_sum_residue {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U) (hMU : spectrum ℂ (pauliComplexCombo T c) ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) :
    PaperLib.Matrix.holoCalc U φ (pauliComplexCombo T c) =
      ∑ i : Fin (τ + 1),
        (∑ s ∈ spectrumFinset (pauliComplexCombo T c), TauCeti.Contour.residue
          (fun z ↦ φ z * _root_.resolvent (pauliComplexAlgoMatrix c κ) z i 0) s) •
          pauliOp (pauliAlgoKey κ i) :=
  holoCalc_eq_sum_residue_basis hU hφ ((coe_spectrumFinset _).subset.trans hMU)
    (coe_spectrumFinset _).symm.subset
    (fun i _ s _ ↦ meromorphicOn_resolvent_apply (pauliComplexAlgoMatrix c κ) i 0 s
      (Set.mem_univ s))
    (fun _ hz ↦ resolvent_pauliComplexCombo_eq_sum h0 hcl c κ hz)

/-- Analytic functional calculus formula for general complex operators on a closed Pauli set. -/
theorem analyticCalc_pauliComplexCombo_eq_sum_residue {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (c : PauliKey n → ℂ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {φ : ℂ → ℂ} (hφ : ∀ z ∈ spectrum ℂ (pauliComplexCombo T c), AnalyticAt ℂ φ z) :
    PaperLib.Matrix.analyticCalc φ (pauliComplexCombo T c) =
      ∑ i : Fin (τ + 1),
        (∑ s ∈ spectrumFinset (pauliComplexCombo T c), TauCeti.Contour.residue
          (fun z ↦ φ z * _root_.resolvent (pauliComplexAlgoMatrix c κ) z i 0) s) •
          pauliOp (pauliAlgoKey κ i) :=
  analyticCalc_eq_sum_residue_basis
    (fun s hs ↦ hφ s ((mem_spectrumFinset_iff _ s).mp hs)) (coe_spectrumFinset _).symm.subset
    (fun i _ s _ ↦ meromorphicOn_resolvent_apply (pauliComplexAlgoMatrix c κ) i 0 s
      (Set.mem_univ s))
    (fun _ hz ↦ resolvent_pauliComplexCombo_eq_sum h0 hcl c κ hz)

/-- Holomorphic functional calculus formula specialized to `pauliHamiltonian T hCoeff`. -/
theorem holoCalc_pauliHamiltonian_eq_sum_residue {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U) (hHU : spectrum ℂ (pauliHamiltonian T hCoeff) ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) :
    PaperLib.Matrix.holoCalc U φ (pauliHamiltonian T hCoeff) =
      ∑ i : Fin (τ + 1),
        (∑ s ∈ spectrumFinset (pauliHamiltonian T hCoeff), TauCeti.Contour.residue
          (fun z ↦ φ z * _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0) s) •
          pauliOp (pauliAlgoKey κ i) :=
  holoCalc_eq_sum_residue_basis hU hφ ((coe_spectrumFinset _).subset.trans hHU)
    (coe_spectrumFinset _).symm.subset
    (fun i _ s _ ↦ meromorphicOn_resolvent_apply (pauliAlgoMatrix hCoeff κ) i 0 s
      (Set.mem_univ s))
    (fun _ hz ↦ resolvent_pauliHamiltonian_eq_sum h0 hcl hCoeff κ hz)

end ComplexExtension

/-! ### 2. Determinant–Adjugate Coprimality and Degeneracy Counterexample -/

section DeterminantAdjugateCoprimality

/-- Characteristic polynomial $\det(zI - A)$ of the algorithmic system matrix
`pauliAlgoMatrix hCoeff κ`. -/
noncomputable def pauliAlgoDetPoly {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) : Polynomial ℂ :=
  (pauliAlgoMatrix hCoeff κ).charpoly

/-- Unfolding lemma for `pauliAlgoDetPoly`. -/
theorem pauliAlgoDetPoly_def {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    pauliAlgoDetPoly hCoeff κ = (pauliAlgoMatrix hCoeff κ).charpoly := rfl

/-- Evaluation of `pauliAlgoDetPoly` at `z : ℂ` equals `(z • 1 - pauliAlgoMatrix hCoeff κ).det`.
-/
@[simp]
theorem pauliAlgoDetPoly_eval {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (z : ℂ) :
    (pauliAlgoDetPoly hCoeff κ).eval z =
      (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - pauliAlgoMatrix hCoeff κ).det := by
  rw [pauliAlgoDetPoly_def, Matrix.eval_charpoly]
  congr 1; ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- `pauliAlgoDetPoly` is always nonzero (since it is a monic characteristic polynomial). -/
theorem pauliAlgoDetPoly_ne_zero {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    pauliAlgoDetPoly hCoeff κ ≠ 0 :=
  (pauliAlgoMatrix hCoeff κ).charpoly_monic.ne_zero

/-- The `(0, 0)`-adjugate polynomial $\mathrm{Ad}^{(00)}_{zI - A}$ of `pauliAlgoMatrix hCoeff κ`.
-/
noncomputable def pauliAlgoAdjugate00Poly {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) : Polynomial ℂ :=
  (Matrix.charmatrix (pauliAlgoMatrix hCoeff κ)).adjugate 0 0

/-- Unfolding lemma for `pauliAlgoAdjugate00Poly`. -/
theorem pauliAlgoAdjugate00Poly_def {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    pauliAlgoAdjugate00Poly hCoeff κ =
      (Matrix.charmatrix (pauliAlgoMatrix hCoeff κ)).adjugate 0 0 := rfl

/-- Evaluation of `pauliAlgoAdjugate00Poly` at `z : ℂ` equals the `(0, 0)`-adjugate entry of
`z • 1 - pauliAlgoMatrix hCoeff κ`. -/
@[simp]
theorem pauliAlgoAdjugate00Poly_eval {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (z : ℂ) :
    (pauliAlgoAdjugate00Poly hCoeff κ).eval z =
      (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) -
        pauliAlgoMatrix hCoeff κ).adjugate 0 0 := by
  have hmap := (Polynomial.evalRingHom z).map_adjugate
    (Matrix.charmatrix (pauliAlgoMatrix hCoeff κ))
  have h00 := congrFun (congrFun hmap 0) 0
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at h00
  rw [pauliAlgoAdjugate00Poly_def, h00]
  congr 2; ext i j
  obtain rfl | hij := eq_or_ne i j
  · simp
  · simp [hij]

/-- `pauliAlgoAdjugate00Poly` equals the characteristic polynomial of the `τ × τ` principal
submatrix deleting index `0`. -/
theorem pauliAlgoAdjugate00Poly_eq_charpoly_submatrix {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    pauliAlgoAdjugate00Poly hCoeff κ =
      ((pauliAlgoMatrix hCoeff κ).submatrix Fin.succ Fin.succ).charpoly := by
  have h0 : ((0 : Fin (τ + 1)) + (0 : Fin (τ + 1)) : ℕ) = 0 := rfl
  rw [pauliAlgoAdjugate00Poly_def, Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.charpoly,
    Fin.succAbove_zero, h0, pow_zero, one_mul]
  congr 1; ext i j
  by_cases hij : i = j <;> simp [hij]

/-- `pauliAlgoAdjugate00Poly` is always nonzero. -/
theorem pauliAlgoAdjugate00Poly_ne_zero {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    pauliAlgoAdjugate00Poly hCoeff κ ≠ 0 := by
  rw [pauliAlgoAdjugate00Poly_eq_charpoly_submatrix]
  exact ((pauliAlgoMatrix hCoeff κ).submatrix Fin.succ Fin.succ).charpoly_monic.ne_zero

private lemma meromorphicOrderAt_polynomial_eval {p : Polynomial ℂ} (hp : p ≠ 0) (s₀ : ℂ) :
    meromorphicOrderAt (fun z : ℂ ↦ p.eval z) s₀ = ((p.rootMultiplicity s₀ : ℤ) : WithTop ℤ) := by
  obtain ⟨q, hpq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp s₀
  have hq0 : q.eval s₀ ≠ 0 := by
    simpa only [Polynomial.IsRoot, Polynomial.dvd_iff_isRoot] using hndvd
  have hmero : MeromorphicAt (fun z : ℂ ↦ p.eval z) s₀ :=
    (Polynomial.differentiable p).analyticAt s₀ |>.meromorphicAt
  refine (meromorphicOrderAt_eq_int_iff hmero).mpr
    ⟨fun z ↦ q.eval z, (Polynomial.differentiable q).analyticAt s₀, hq0,
      Filter.Eventually.of_forall fun z ↦ ?_⟩
  conv_lhs => rw [hpq]
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zpow_natCast, smul_eq_mul]

/-- Sharp root-multiplicity inequality: because every entry of `_root_.resolvent A z` has at worst
a simple pole at `s₀`, the multiplicity of `s₀` in `pauliAlgoAdjugate00Poly` is at least
`(pauliAlgoDetPoly hCoeff κ).rootMultiplicity s₀ - 1`. -/
theorem pauliAlgoDetPoly_rootMultiplicity_sub_one_le_adjugate00Poly {n τ : ℕ}
    {T : Finset (PauliKey n)} (hCoeff : PauliKey n → ℝ)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (s₀ : ℂ) :
    (pauliAlgoDetPoly hCoeff κ).rootMultiplicity s₀ - 1 ≤
      (pauliAlgoAdjugate00Poly hCoeff κ).rootMultiplicity s₀ := by
  have hAdj : pauliAlgoAdjugate00Poly hCoeff κ ≠ 0 := pauliAlgoAdjugate00Poly_ne_zero hCoeff κ
  have hres : (fun z : ℂ ↦ _root_.resolvent (pauliAlgoMatrix hCoeff κ) z 0 0) =
      (fun z : ℂ ↦ (pauliAlgoAdjugate00Poly hCoeff κ).eval z) /
        (fun z : ℂ ↦ (pauliAlgoDetPoly hCoeff κ).eval z) := by
    ext z
    rw [Pi.div_apply, pauliAlgoAdjugate00Poly_eval, pauliAlgoDetPoly_eval,
      resolvent_pauliAlgoMatrix_apply_zero]
  have hord_pole :=
    neg_one_le_meromorphicOrderAt_resolvent_pauliAlgoMatrix_apply hCoeff κ 0 0 s₀
  have hMeroAdj : MeromorphicAt (fun z : ℂ ↦ (pauliAlgoAdjugate00Poly hCoeff κ).eval z) s₀ :=
    (Polynomial.differentiable (pauliAlgoAdjugate00Poly hCoeff κ)).analyticAt s₀ |>.meromorphicAt
  have hMeroDet : MeromorphicAt (fun z : ℂ ↦ (pauliAlgoDetPoly hCoeff κ).eval z) s₀ :=
    (Polynomial.differentiable (pauliAlgoDetPoly hCoeff κ)).analyticAt s₀ |>.meromorphicAt
  rw [hres, meromorphicOrderAt_div hMeroAdj hMeroDet,
    meromorphicOrderAt_polynomial_eval hAdj s₀,
    meromorphicOrderAt_polynomial_eval (pauliAlgoDetPoly_ne_zero hCoeff κ) s₀] at hord_pole
  have hle : ((-1 : ℤ) : WithTop ℤ) ≤
      ((((pauliAlgoAdjugate00Poly hCoeff κ).rootMultiplicity s₀ : ℤ) -
        ((pauliAlgoDetPoly hCoeff κ).rootMultiplicity s₀ : ℤ) : ℤ) : WithTop ℤ) := by
    simpa using hord_pole
  rw [WithTop.coe_le_coe] at hle
  omega

/-- Divisibility transfer from `pauliAlgoDetPoly` to `pauliAlgoAdjugate00Poly`:
if `(X - C s₀) ^ k ∣ pauliAlgoDetPoly hCoeff κ`, then
`(X - C s₀) ^ (k - 1) ∣ pauliAlgoAdjugate00Poly hCoeff κ`. -/
theorem dvd_pauliAlgoAdjugate00Poly_of_pow_dvd_detPoly {n τ : ℕ}
    {T : Finset (PauliKey n)} (hCoeff : PauliKey n → ℝ)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (s₀ : ℂ) (k : ℕ)
    (hdiv : (Polynomial.X - Polynomial.C s₀) ^ k ∣ pauliAlgoDetPoly hCoeff κ) :
    (Polynomial.X - Polynomial.C s₀) ^ (k - 1) ∣ pauliAlgoAdjugate00Poly hCoeff κ := by
  have hk : k ≤ (pauliAlgoDetPoly hCoeff κ).rootMultiplicity s₀ :=
    (Polynomial.le_rootMultiplicity_iff (pauliAlgoDetPoly_ne_zero hCoeff κ)).mpr hdiv
  have hle := pauliAlgoDetPoly_rootMultiplicity_sub_one_le_adjugate00Poly hCoeff κ s₀
  exact (Polynomial.le_rootMultiplicity_iff (pauliAlgoAdjugate00Poly_ne_zero hCoeff κ)).mp
    (le_trans (Nat.sub_le_sub_right hk 1) hle)

/-- Sufficient root-multiplicity criterion for non-coprimality: whenever `s₀` is a root of
`pauliAlgoDetPoly hCoeff κ` of multiplicity at least `2`, `X - C s₀` divides
`pauliAlgoAdjugate00Poly hCoeff κ` and the two polynomials are not coprime. -/
theorem dvd_pauliAlgoAdjugate00Poly_of_sq_dvd_detPoly {n τ : ℕ}
    {T : Finset (PauliKey n)} (hCoeff : PauliKey n → ℝ)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (s₀ : ℂ)
    (hdiv : (Polynomial.X - Polynomial.C s₀) ^ 2 ∣ pauliAlgoDetPoly hCoeff κ) :
    (Polynomial.X - Polynomial.C s₀) ∣ pauliAlgoAdjugate00Poly hCoeff κ ∧
      ¬ IsCoprime (pauliAlgoDetPoly hCoeff κ) (pauliAlgoAdjugate00Poly hCoeff κ) := by
  have hdvdAdj : (Polynomial.X - Polynomial.C s₀) ∣ pauliAlgoAdjugate00Poly hCoeff κ := by
    simpa using dvd_pauliAlgoAdjugate00Poly_of_pow_dvd_detPoly hCoeff κ s₀ 2 hdiv
  have hdvdDet : (Polynomial.X - Polynomial.C s₀) ∣ pauliAlgoDetPoly hCoeff κ :=
    (dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hdiv
  refine ⟨hdvdAdj, fun hcop ↦ ?_⟩
  have hunit : IsUnit (Polynomial.X - Polynomial.C s₀) :=
    hcop.isUnit_of_dvd' hdvdDet hdvdAdj
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
  rw [Polynomial.natDegree_X_sub_C] at hdeg
  norm_num at hdeg

/-! #### Concrete Counterexample (`n = 2`, `T = {![1, 0]}`, `H = pauliOp ![1, 0]`) -/

/-- Minimal 1-element support `{![1, 0]}` on two qubits (`τ = 1`). -/
def twoQubitSinglePauliSupport : Finset (PauliKey 2) := {![1, 0]}

/-- Unfolding lemma for `twoQubitSinglePauliSupport`. -/
theorem twoQubitSinglePauliSupport_def :
    twoQubitSinglePauliSupport = ({![1, 0]} : Finset (PauliKey 2)) := rfl

/-- The identity key `0` does not belong to `twoQubitSinglePauliSupport`. -/
theorem zero_notMem_twoQubitSinglePauliSupport :
    (0 : PauliKey 2) ∉ twoQubitSinglePauliSupport := by
  decide

/-- `twoQubitSinglePauliSupport` is closed under Pauli string composition. -/
theorem isPauliComposeClosed_twoQubitSinglePauliSupport :
    IsPauliComposeClosed twoQubitSinglePauliSupport := by
  intro K hK L hL
  rw [twoQubitSinglePauliSupport_def, Finset.mem_singleton] at hK hL
  subst hK; subst hL
  rw [pauliCompose_self]
  exact Finset.mem_insert_self 0 _

/-- Canonical ordering `Fin 1 ≃ { K : PauliKey 2 // K ∈ twoQubitSinglePauliSupport }`. -/
def twoQubitSinglePauliEquiv :
    Fin 1 ≃ { K : PauliKey 2 // K ∈ twoQubitSinglePauliSupport } where
  toFun _ := ⟨![1, 0], Finset.mem_singleton_self _⟩
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv K := Subtype.ext (Finset.mem_singleton.mp K.2).symm

/-- Value of `twoQubitSinglePauliEquiv i` as a `PauliKey 2`. -/
@[simp]
theorem twoQubitSinglePauliEquiv_apply (i : Fin 1) :
    (twoQubitSinglePauliEquiv i : PauliKey 2) = ![1, 0] := rfl

/-- Real coupling coefficients for the single-Pauli Hamiltonian $\hat{H} = \hat{\sigma}_{10}$. -/
def twoQubitSinglePauliCoeff (K : PauliKey 2) : ℝ :=
  if K = ![1, 0] then 1 else 0

/-- Unfolding lemma for `twoQubitSinglePauliCoeff`. -/
theorem twoQubitSinglePauliCoeff_def (K : PauliKey 2) :
    twoQubitSinglePauliCoeff K = if K = ![1, 0] then 1 else 0 := rfl

/-- On `![1, 0]`, `twoQubitSinglePauliCoeff` equals `1`. -/
@[simp]
theorem twoQubitSinglePauliCoeff_self : twoQubitSinglePauliCoeff ![1, 0] = 1 := by
  simp [twoQubitSinglePauliCoeff_def]

/-- Two-qubit Hamiltonian $\hat{H} = \hat{\sigma}_{10} = \hat{\sigma}_1 \otimes \hat{\sigma}_0$.
-/
noncomputable def twoQubitSinglePauliHamiltonian :
    Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  pauliHamiltonian twoQubitSinglePauliSupport twoQubitSinglePauliCoeff

/-- Unfolding lemma for `twoQubitSinglePauliHamiltonian`. -/
theorem twoQubitSinglePauliHamiltonian_def :
    twoQubitSinglePauliHamiltonian =
      pauliHamiltonian twoQubitSinglePauliSupport twoQubitSinglePauliCoeff := rfl

/-- `twoQubitSinglePauliHamiltonian` equals `pauliOp ![1, 0]`. -/
theorem twoQubitSinglePauliHamiltonian_eq :
    twoQubitSinglePauliHamiltonian = pauliOp ![1, 0] := by
  rw [twoQubitSinglePauliHamiltonian_def, pauliHamiltonian_def,
    twoQubitSinglePauliSupport_def, Finset.sum_singleton, twoQubitSinglePauliCoeff_self,
    Complex.ofReal_one, one_smul]

/-- `twoQubitSinglePauliHamiltonian` is Hermitian. -/
theorem twoQubitSinglePauliHamiltonian_isHermitian :
    twoQubitSinglePauliHamiltonian.IsHermitian :=
  pauliHamiltonian_isHermitian twoQubitSinglePauliSupport twoQubitSinglePauliCoeff

private lemma pauliSingleMat_one_bool (u v : Bool) :
    pauliSingleMat 1 (finTwoEquiv.symm u) (finTwoEquiv.symm v) =
      if v = !u then (1 : ℂ) else 0 := by
  cases u <;> cases v <;> simp [finTwoEquiv]

private lemma pauliSingleMat_zero_bool (u v : Bool) :
    pauliSingleMat 0 (finTwoEquiv.symm u) (finTwoEquiv.symm v) =
      if v = u then (1 : ℂ) else 0 := by
  cases u <;> cases v <;> simp [finTwoEquiv]

private lemma twoQubitSinglePauliHamiltonian_mulVec (v : (Fin 2 → Bool) → ℂ)
    (a : Fin 2 → Bool) :
    (twoQubitSinglePauliHamiltonian *ᵥ v) a = v ![!(a 0), a 1] := by
  rw [twoQubitSinglePauliHamiltonian_eq, Matrix.mulVec, dotProduct]
  have hentry : ∀ b : Fin 2 → Bool,
      pauliOp ![1, 0] a b = if b = ![!(a 0), a 1] then (1 : ℂ) else 0 := fun b ↦ by
    rw [pauliOp_entry, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      pauliSingleMat_one_bool, pauliSingleMat_zero_bool]
    by_cases hb : b = ![!(a 0), a 1]
    · subst hb; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
      have hnot : ¬ (b 0 = !(a 0) ∧ b 1 = a 1) := fun ⟨h0, h1⟩ ↦ hb <| funext fun i ↦ by
        fin_cases i <;> simp [h0, h1]
      by_cases h0 : b 0 = !(a 0) <;> by_cases h1 : b 1 = a 1 <;> simp_all
  simp only [hentry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Geometric multiplicity of eigenvalue `+1` of `twoQubitSinglePauliHamiltonian` is `2`. -/
theorem finrank_eigenspace_twoQubitSinglePauliHamiltonian_one :
    Module.finrank ℂ
      (Module.End.eigenspace (Matrix.toLin' twoQubitSinglePauliHamiltonian) (1 : ℂ)) = 2 := by
  let e : (Bool → ℂ) ≃ₗ[ℂ]
      Module.End.eigenspace (Matrix.toLin' twoQubitSinglePauliHamiltonian) (1 : ℂ) :=
    { toFun := fun w ↦ ⟨fun a ↦ w (a 1), by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul]
        ext a; exact twoQubitSinglePauliHamiltonian_mulVec _ a⟩
      invFun := fun v b ↦ v.1 ![false, b]
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ Subtype.ext <| funext fun a ↦ by
        dsimp only
        have hv : ∀ x : Fin 2 → Bool, v.1 ![!(x 0), x 1] = v.1 x := fun x ↦ by
          have h := congrFun
            ((Module.End.mem_eigenspace_iff.mp v.2).trans (one_smul _ _)) x
          simpa [Matrix.toLin'_apply, twoQubitSinglePauliHamiltonian_mulVec] using h
        cases ha0 : a 0
        · refine congrArg v.1 (funext fun i ↦ ?_); fin_cases i <;> simp [ha0]
        · rw [← hv ![false, a 1]]
          refine congrArg v.1 (funext fun i ↦ ?_); fin_cases i <;> simp [ha0]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_bool]

/-- Geometric multiplicity of eigenvalue `-1` of `twoQubitSinglePauliHamiltonian` is `2`. -/
theorem finrank_eigenspace_twoQubitSinglePauliHamiltonian_neg_one :
    Module.finrank ℂ
      (Module.End.eigenspace (Matrix.toLin' twoQubitSinglePauliHamiltonian) (-1 : ℂ)) = 2 := by
  let e : (Bool → ℂ) ≃ₗ[ℂ]
      Module.End.eigenspace (Matrix.toLin' twoQubitSinglePauliHamiltonian) (-1 : ℂ) :=
    { toFun := fun w ↦ ⟨fun a ↦ (if a 0 then (-1 : ℂ) else 1) * w (a 1), by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, neg_one_smul]
        ext a
        rw [twoQubitSinglePauliHamiltonian_mulVec]
        simp only [Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        cases a 0 <;> simp⟩
      invFun := fun v b ↦ v.1 ![false, b]
      left_inv := fun w ↦ funext fun b ↦ by simp
      right_inv := fun v ↦ Subtype.ext <| funext fun a ↦ by
        dsimp only
        have hv : ∀ x : Fin 2 → Bool, v.1 ![!(x 0), x 1] = -v.1 x := fun x ↦ by
          have h := congrFun
            ((Module.End.mem_eigenspace_iff.mp v.2).trans (neg_one_smul _ _)) x
          simpa [Matrix.toLin'_apply, twoQubitSinglePauliHamiltonian_mulVec] using h
        cases ha0 : a 0
        · simp only [↓reduceIte, Bool.false_eq_true, one_mul]
          refine congrArg v.1 (funext fun i ↦ ?_); fin_cases i <;> simp [ha0]
        · simp only [↓reduceIte, neg_one_mul]
          have h1 := hv ![false, a 1]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.not_false] at h1
          rw [← h1]
          refine congrArg v.1 (funext fun i ↦ ?_); fin_cases i <;> simp [ha0]
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_bool]

/-- Characteristic polynomial of `twoQubitSinglePauliHamiltonian`:
$\det(zI - \hat{H}) = (z - 1)^2 (z + 1)^2$. -/
theorem twoQubitSinglePauliHamiltonian_charpoly :
    twoQubitSinglePauliHamiltonian.charpoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 := by
  have hX1 : (Polynomial.X + (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C (-1) := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have hle1 : 2 ≤ twoQubitSinglePauliHamiltonian.charpoly.rootMultiplicity 1 := by
    rw [← Matrix.charpoly_toLin' twoQubitSinglePauliHamiltonian]
    calc (2 : ℕ) = Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' twoQubitSinglePauliHamiltonian) 1) :=
        finrank_eigenspace_twoQubitSinglePauliHamiltonian_one.symm
      _ ≤ (Matrix.toLin' twoQubitSinglePauliHamiltonian).charpoly.rootMultiplicity 1 :=
        LinearMap.finrank_eigenspace_le _ _
  have hle2 : 2 ≤ twoQubitSinglePauliHamiltonian.charpoly.rootMultiplicity (-1) := by
    rw [← Matrix.charpoly_toLin' twoQubitSinglePauliHamiltonian]
    calc (2 : ℕ) = Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' twoQubitSinglePauliHamiltonian) (-1)) :=
        finrank_eigenspace_twoQubitSinglePauliHamiltonian_neg_one.symm
      _ ≤ (Matrix.toLin' twoQubitSinglePauliHamiltonian).charpoly.rootMultiplicity (-1) :=
        LinearMap.finrank_eigenspace_le _ _
  have hdvd1 : (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2 ∣
      twoQubitSinglePauliHamiltonian.charpoly :=
    (Polynomial.le_rootMultiplicity_iff
      twoQubitSinglePauliHamiltonian.charpoly_monic.ne_zero).mp hle1
  have hdvd2 : (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ 2 ∣
      twoQubitSinglePauliHamiltonian.charpoly :=
    (Polynomial.le_rootMultiplicity_iff
      twoQubitSinglePauliHamiltonian.charpoly_monic.ne_zero).mp hle2
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2)
      ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^ 2) :=
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (by norm_num : (1 : ℂ) - (-1) ≠ 0))).pow
  have hdvd : (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 ∣
      twoQubitSinglePauliHamiltonian.charpoly := by
    rw [show (Polynomial.X - (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C 1 by simp, hX1]
    exact hcop.mul_dvd hdvd1 hdvd2
  have hmon : ((Polynomial.X - 1 : Polynomial ℂ) ^ 2 * (Polynomial.X + 1) ^ 2).Monic :=
    ((Polynomial.monic_X_sub_C (1 : ℂ)).pow 2).mul
      (by rw [hX1]; exact (Polynomial.monic_X_sub_C (-1 : ℂ)).pow 2)
  have hdeg : twoQubitSinglePauliHamiltonian.charpoly.natDegree ≤
      ((Polynomial.X - 1 : Polynomial ℂ) ^ 2 * (Polynomial.X + 1) ^ 2).natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h1 : (Polynomial.X - (1 : Polynomial ℂ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1)
    have h2 : (Polynomial.X + (1 : Polynomial ℂ)) ^ 2 ≠ 0 := by
      rw [hX1]; exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (-1))
    rw [Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      hX1, show (Polynomial.X - (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    norm_num
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon
    twoQubitSinglePauliHamiltonian.charpoly_monic hdvd hdeg

/-- The spectrum of `twoQubitSinglePauliHamiltonian` is `{1, -1}`. -/
theorem spectrum_twoQubitSinglePauliHamiltonian :
    spectrum ℂ twoQubitSinglePauliHamiltonian = {(1 : ℂ), -1} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, twoQubitSinglePauliHamiltonian_charpoly,
    Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    mul_eq_zero, pow_eq_zero_iff (by norm_num), pow_eq_zero_iff (by norm_num),
    sub_eq_zero, add_eq_zero_iff_eq_neg, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Algebraic multiplicity of `+1` in `twoQubitSinglePauliHamiltonian.charpoly` is `2`. -/
theorem twoQubitSinglePauliHamiltonian_charpoly_rootMultiplicity_one :
    twoQubitSinglePauliHamiltonian.charpoly.rootMultiplicity 1 = 2 := by
  have hX1 : (Polynomial.X + (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C (-1) := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have h1 : (Polynomial.X - (1 : Polynomial ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1)
  have h2 : (Polynomial.X + (1 : Polynomial ℂ)) ^ 2 ≠ 0 := by
    rw [hX1]; exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (-1))
  have hrm1 : ((Polynomial.X - (1 : Polynomial ℂ)) ^ 2).rootMultiplicity 1 = 2 := by
    rw [show (Polynomial.X - (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.rootMultiplicity_X_sub_C_pow]
  have hrm2 : ((Polynomial.X + (1 : Polynomial ℂ)) ^ 2).rootMultiplicity 1 = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero ?_
    simp [Polynomial.IsRoot]
  rw [twoQubitSinglePauliHamiltonian_charpoly,
    Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2), hrm1, hrm2]

/-- Algebraic multiplicity of `-1` in `twoQubitSinglePauliHamiltonian.charpoly` is `2`. -/
theorem twoQubitSinglePauliHamiltonian_charpoly_rootMultiplicity_neg_one :
    twoQubitSinglePauliHamiltonian.charpoly.rootMultiplicity (-1) = 2 := by
  have hX1 : (Polynomial.X + (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C (-1) := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have h1 : (Polynomial.X - (1 : Polynomial ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1)
  have h2 : (Polynomial.X + (1 : Polynomial ℂ)) ^ 2 ≠ 0 := by
    rw [hX1]; exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (-1))
  have hrm1 : ((Polynomial.X - (1 : Polynomial ℂ)) ^ 2).rootMultiplicity (-1) = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero ?_
    simp [Polynomial.IsRoot]; norm_num
  have hrm2 : ((Polynomial.X + (1 : Polynomial ℂ)) ^ 2).rootMultiplicity (-1) = 2 := by
    rw [hX1, Polynomial.rootMultiplicity_X_sub_C_pow]
  rw [twoQubitSinglePauliHamiltonian_charpoly,
    Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2), hrm1, hrm2, zero_add]

private lemma card_filter_eigenvalues_eq_rootMultiplicity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    (Finset.univ.filter fun i : ι ↦ hH.eigenvalues i = r).card =
      H.charpoly.rootMultiplicity (r : ℂ) := by
  rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues, Multiset.count_map,
    ← Finset.card_val, Finset.filter_val]
  refine congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ ?_)
  change hH.eigenvalues i = r ↔ (r : ℂ) = (hH.eigenvalues i : ℂ)
  rw [Complex.ofReal_inj, eq_comm]

/-- Exactly `2` eigenvalues in `hH.eigenvalues` equal `+1`. -/
theorem card_filter_eigenvalues_twoQubitSinglePauliHamiltonian_one :
    (Finset.univ.filter fun i ↦
      twoQubitSinglePauliHamiltonian_isHermitian.eigenvalues i = 1).card = 2 := by
  rw [card_filter_eigenvalues_eq_rootMultiplicity twoQubitSinglePauliHamiltonian_isHermitian 1,
    Complex.ofReal_one, twoQubitSinglePauliHamiltonian_charpoly_rootMultiplicity_one]

/-- Exactly `2` eigenvalues in `hH.eigenvalues` equal `-1`. -/
theorem card_filter_eigenvalues_twoQubitSinglePauliHamiltonian_neg_one :
    (Finset.univ.filter fun i ↦
      twoQubitSinglePauliHamiltonian_isHermitian.eigenvalues i = -1).card = 2 := by
  rw [card_filter_eigenvalues_eq_rootMultiplicity twoQubitSinglePauliHamiltonian_isHermitian (-1),
    Complex.ofReal_neg, Complex.ofReal_one,
    twoQubitSinglePauliHamiltonian_charpoly_rootMultiplicity_neg_one]

private lemma pauliAlgoMatrix_twoQubitSinglePauli_eq :
    pauliAlgoMatrix twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change pauliAlgoMatrix twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv 0 0 = 0
    exact pauliAlgoMatrix_zero_zero zero_notMem_twoQubitSinglePauliSupport _ _
  · change pauliAlgoMatrix twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv
      0 (0 : Fin 1).succ = _
    rw [pauliAlgoMatrix_zero_succ]; simp
  · change pauliAlgoMatrix twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv
      (0 : Fin 1).succ 0 = _
    rw [pauliAlgoMatrix_succ_zero]; simp
  · change pauliAlgoMatrix twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv
      (0 : Fin 1).succ (0 : Fin 1).succ = 0
    exact pauliAlgoMatrix_succ_succ_diag zero_notMem_twoQubitSinglePauliSupport _ _ 0

/-- For the 2-qubit single-Pauli Hamiltonian, `pauliAlgoDetPoly = X^2 - 1`. -/
theorem pauliAlgoDetPoly_twoQubitSinglePauli :
    pauliAlgoDetPoly twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv =
      Polynomial.X ^ 2 - 1 := by
  rw [pauliAlgoDetPoly_def, pauliAlgoMatrix_twoQubitSinglePauli_eq, Matrix.charpoly,
    Matrix.det_fin_two]
  simp
  ring

/-- For the 2-qubit single-Pauli Hamiltonian, `pauliAlgoAdjugate00Poly = X`. -/
theorem pauliAlgoAdjugate00Poly_twoQubitSinglePauli :
    pauliAlgoAdjugate00Poly twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv =
      Polynomial.X := by
  rw [pauliAlgoAdjugate00Poly_def, pauliAlgoMatrix_twoQubitSinglePauli_eq,
    Matrix.adjugate_fin_two]
  simp

/-- For the 2-qubit single-Pauli Hamiltonian, `pauliAlgoDetPoly` (`X^2 - 1`) and
`pauliAlgoAdjugate00Poly` (`X`) are relatively prime, witnessed by `(-1)*(X^2 - 1) + X*X = 1`. -/
theorem isCoprime_pauliAlgoDetPoly_adjugate00Poly_twoQubitSinglePauli :
    IsCoprime
      (pauliAlgoDetPoly twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv)
      (pauliAlgoAdjugate00Poly twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv) :=
  ⟨-1, Polynomial.X, by
    rw [pauliAlgoDetPoly_twoQubitSinglePauli, pauliAlgoAdjugate00Poly_twoQubitSinglePauli]
    ring⟩

/-- Concrete counterexample refuting the universal claim that eigenvalue degeneracy of $\hat{H}$
forces $\det(zI - A)$ and $\mathrm{Ad}^{(00)}_{zI - A}$ to be non-coprime: for `n = 2`,
`T = {![1, 0]}`, and $\hat{H} = \hat{\sigma}_{10}$, every eigenvalue in `spectrum ℂ H = {1, -1}`
has multiplicity `2` (in `charpoly.rootMultiplicity`, `hH.eigenvalues` counts, and `eigenspace`
dimension), yet `pauliAlgoDetPoly = X^2 - 1` and `pauliAlgoAdjugate00Poly = X` are coprime. -/
theorem pauliAlgo_degenerate_coprime_counterexample :
    (0 : PauliKey 2) ∉ twoQubitSinglePauliSupport ∧
      IsPauliComposeClosed twoQubitSinglePauliSupport ∧
      twoQubitSinglePauliHamiltonian.IsHermitian ∧
      spectrum ℂ twoQubitSinglePauliHamiltonian = {(1 : ℂ), -1} ∧
      twoQubitSinglePauliHamiltonian.charpoly.rootMultiplicity 1 = 2 ∧
      twoQubitSinglePauliHamiltonian.charpoly.rootMultiplicity (-1) = 2 ∧
      (Finset.univ.filter fun i ↦
        twoQubitSinglePauliHamiltonian_isHermitian.eigenvalues i = 1).card = 2 ∧
      (Finset.univ.filter fun i ↦
        twoQubitSinglePauliHamiltonian_isHermitian.eigenvalues i = -1).card = 2 ∧
      Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' twoQubitSinglePauliHamiltonian) 1) = 2 ∧
      Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' twoQubitSinglePauliHamiltonian) (-1)) = 2 ∧
      pauliAlgoDetPoly twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv =
        Polynomial.X ^ 2 - 1 ∧
      pauliAlgoAdjugate00Poly twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv = Polynomial.X ∧
      IsCoprime
        (pauliAlgoDetPoly twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv)
        (pauliAlgoAdjugate00Poly twoQubitSinglePauliCoeff twoQubitSinglePauliEquiv) :=
  ⟨zero_notMem_twoQubitSinglePauliSupport,
   isPauliComposeClosed_twoQubitSinglePauliSupport,
   twoQubitSinglePauliHamiltonian_isHermitian,
   spectrum_twoQubitSinglePauliHamiltonian,
   twoQubitSinglePauliHamiltonian_charpoly_rootMultiplicity_one,
   twoQubitSinglePauliHamiltonian_charpoly_rootMultiplicity_neg_one,
   card_filter_eigenvalues_twoQubitSinglePauliHamiltonian_one,
   card_filter_eigenvalues_twoQubitSinglePauliHamiltonian_neg_one,
   finrank_eigenspace_twoQubitSinglePauliHamiltonian_one,
   finrank_eigenspace_twoQubitSinglePauliHamiltonian_neg_one,
   pauliAlgoDetPoly_twoQubitSinglePauli,
   pauliAlgoAdjugate00Poly_twoQubitSinglePauli,
   isCoprime_pauliAlgoDetPoly_adjugate00Poly_twoQubitSinglePauli⟩

end DeterminantAdjugateCoprimality

end Papers.arxiv_2509_08600
