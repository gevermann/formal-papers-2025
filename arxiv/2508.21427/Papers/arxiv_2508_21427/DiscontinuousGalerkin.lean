module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.FluxDifferencing
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.EntropyConservativeFlux
public import Papers.arxiv_2508_21427.FluxAndEntropy
public import Papers.arxiv_2508_21427.RusanovEntropyFlux

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Single-Element and 1D Coupled Entropy-Stable Discontinuous Galerkin Methods

Formalization of Section 4.1 (`\label{sec:dg}`, `lines 711–760`) of Ferdinand Thein and
Hendrik Ranocha, *Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler
Equations with Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`). Companion module
`Papers.arxiv_2508_21427.MultiElementDGSEM` formalizes multi-dimensional multi-element
curvilinear periodic DGSEM (`lines 750–770`).

## Main declarations

* **GLL collocation, FSBP structure, and strong-form DGSEM equivalence (`lines 715–759`)**:
  `gll_sbp_identity_three`, `isFSBPOperator_gll_three`, `sum_gllRefWeights_three`,
  `cartesianMetric`, `satisfiesMetricIdentities_cartesianMetric`, `strongDGSEMVolume`,
  `fluxDiffVolume_arithmeticMean_consFlux`,
  `curvilinearFluxDiff_cartesian_arithmeticMean_eq_strongDGSEMVolume`.
* **Normal fluxes, curvilinear element telescoping, and 1D coupled semi-discrete DGSEM**:
  `normalConsFlux`, `normalMathEntropyFlux`, `normalECFlux`, `normalRusanovECFlux`,
  `isEntropyConservativeFlux_normalECFlux`, `isEntropyStableFlux_normalRusanovECFlux`,
  `curvilinearFluxDiff_ecFlux_const_eq_zero`,
  `tensorInner_one_curvilinearFluxDiff_ecFlux`,
  `tensorInner_curvilinearFluxDiff_ecFlux_math`,
  `tensorInner_curvilinearFluxDiff_ecFlux_phys`,
  `hasDerivAt_totalDiscreteMass_coupled_ec`,
  `hasDerivAt_totalDiscreteEntropy_coupled_ec_math`,
  `hasDerivAt_totalDiscreteEntropy_coupled_ec_wrapPeriodic_math`,
  `deriv_totalDiscreteEntropy_coupled_rusanov_le`,
  `deriv_totalDiscreteEntropy_coupled_rusanov_wrapPeriodic_nonpos`,
  `nonneg_deriv_totalDiscreteEntropy_coupled_rusanov_wrapPeriodic_phys`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 4.1
  (`\label{sec:dg}`, lines 711–760):
  - `lines 715–759`: `gll_sbp_identity_three`, `isFSBPOperator_gll_three`, `cartesianMetric`,
    `strongDGSEMVolume`, `fluxDiffVolume_arithmeticMean_consFlux`,
    `curvilinearFluxDiff_cartesian_arithmeticMean_eq_strongDGSEMVolume`.
  - `lines 735–760`: `normalConsFlux`, `normalECFlux`, `normalRusanovECFlux`,
    `curvilinearFluxDiff_ecFlux_const_eq_zero`, `tensorInner_one_curvilinearFluxDiff_ecFlux`,
    `tensorInner_curvilinearFluxDiff_ecFlux_math`, `tensorInner_curvilinearFluxDiff_ecFlux_phys`,
    `hasDerivAt_totalDiscreteMass_coupled_ec`,
    `hasDerivAt_totalDiscreteEntropy_coupled_ec_math`,
    `deriv_totalDiscreteEntropy_coupled_rusanov_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology
open NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. GLL Collocation, Degree-3 FSBP Structure, and Strong-Form DGSEM Equivalence -/

section GLLAndStrongDGSEM

/-- Summation-by-parts identity for the degree-3 (`P = 3`, 4-node) reference GLL operator. -/
theorem gll_sbp_identity_three :
    stiffnessMatrix (gllRefWeights 3) (gllDiffMatrix 3) +
        (stiffnessMatrix (gllRefWeights 3) (gllDiffMatrix 3))ᵀ = sbpBoundaryOp 4 :=
  gll_sbp_identity (by decide : 1 ≤ 3)

/-- FSBP property for the degree-3 (`P = 3`, 4-node) GLL operator on `polySubmodule 3`. -/
theorem isFSBPOperator_gll_three :
    IsFSBPOperator (polySubmodule 3) (gllRefNodes 3) (gllRefWeights 3) (gllDiffMatrix 3) :=
  isFSBPOperator_gll (by decide : 1 ≤ 3)

/-- Reference weights of the 4-node (`P = 3`) GLL quadrature rule on `[-1, 1]` sum to `2`. -/
theorem sum_gllRefWeights_three : ∑ i : Fin 4, gllRefWeights 3 i = 2 :=
  sum_gllRefWeights (by decide : 1 ≤ 3)

/-- Reference Cartesian contravariant metric `J a^α_l = δ_{αl}` on a `d`-dimensional GLL grid. -/
def cartesianMetric (d P : ℕ) (α l : Fin d) (_ : Fin d → Fin (P + 1)) : ℝ :=
  if α = l then 1 else 0

theorem cartesianMetric_def (d P : ℕ) :
    cartesianMetric d P = fun α l _ ↦ if α = l then 1 else 0 := rfl

@[simp, grind =]
theorem cartesianMetric_apply (d P : ℕ) (α l : Fin d) (idx : Fin d → Fin (P + 1)) :
    cartesianMetric d P α l idx = if α = l then 1 else 0 := rfl

/-- The Cartesian reference metric satisfies the discrete contravariant metric identities. -/
theorem satisfiesMetricIdentities_cartesianMetric (d P : ℕ) :
    SatisfiesMetricIdentities (gllDiffMatrix P) (cartesianMetric d P) :=
  satisfiesMetricIdentities_const (sum_gllDiffMatrix_row P) (fun α l ↦ if α = l then 1 else 0)

/-- Classical strong-form DGSEM volume term `\sum_{k=1}^d \sum_j (D_k)_{i,j} F_k(w_j)`. -/
noncomputable def strongDGSEMVolume {d P : ℕ}
    (w : (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ) (idx : Fin d → Fin (P + 1)) :
    Fin (d + 1) → ℝ :=
  ∑ k : Fin d, ∑ j : Fin (P + 1),
    gllDiffMatrix P (idx k) j • consFlux k (w (Function.update idx k j))

theorem strongDGSEMVolume_def {d P : ℕ} (w : (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ) :
    strongDGSEMVolume w = fun idx ↦ ∑ k : Fin d, ∑ j : Fin (P + 1),
      gllDiffMatrix P (idx k) j • consFlux k (w (Function.update idx k j)) := rfl

@[simp, grind =]
theorem strongDGSEMVolume_apply {d P : ℕ}
    (w : (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ) (idx : Fin d → Fin (P + 1))
    (c : Fin (d + 1)) :
    strongDGSEMVolume w idx c = ∑ k : Fin d, ∑ j : Fin (P + 1),
      gllDiffMatrix P (idx k) j * consFlux k (w (Function.update idx k j)) c := by
  simp [strongDGSEMVolume_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Consistency of the arithmetic-mean two-point flux of `consFlux k` on `consAdmissibleSet d`. -/
theorem isConsistentFlux_arithmeticMean_consFlux {d : ℕ} (k : Fin d) :
    IsConsistentFlux (consAdmissibleSet d) (consFlux k) (arithmeticMeanFlux (consFlux k)) :=
  isConsistentFlux_arithmeticMeanFlux (consAdmissibleSet d) (consFlux k)

/-- One-dimensional equivalence between arithmetic-mean flux differencing and `(D *ᵥ F_k(w))_i`.
-/
theorem fluxDiffVolume_arithmeticMean_consFlux {d P : ℕ} (hP : 1 ≤ P) (k : Fin d)
    (u : Fin (P + 1) → Fin (d + 1) → ℝ) (i : Fin (P + 1)) (c : Fin (d + 1)) :
    fluxDiffVolume (gllDiffMatrix P) (arithmeticMeanFlux (consFlux k)) u i c =
      ((gllDiffMatrix P) *ᵥ (fun j ↦ consFlux k (u j) c)) i :=
  fluxDiffVolume_arithmeticMean_apply (isFSBPOperator_gll hP)
    (const_mem_polySubmodule P 1) (consFlux k) u i c

/-- Multi-dimensional equivalence between `curvilinearFluxDiff` on `cartesianMetric` with
arithmetic-mean fluxes and the classical strong-form DGSEM volume term `strongDGSEMVolume`. -/
theorem curvilinearFluxDiff_cartesian_arithmeticMean_eq_strongDGSEMVolume {d P : ℕ}
    (w : (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ) (idx : Fin d → Fin (P + 1)) :
    curvilinearFluxDiff (gllDiffMatrix P) (cartesianMetric d P)
        (fun l ↦ arithmeticMeanFlux (consFlux l)) w idx = strongDGSEMVolume w idx := by
  ext c; rw [curvilinearFluxDiff_apply, strongDGSEMVolume_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [curvilinearFluxDiffDir_eq_sum]
  have hrow :
      ∑ r : Fin (P + 1), gllDiffMatrix P (idx k) r *
          ∑ l : Fin d, (cartesianMetric d P k l idx +
            cartesianMetric d P k l (Function.update idx k r)) *
            arithmeticMeanFlux (consFlux l) (w idx) (w (Function.update idx k r)) c =
        ∑ r : Fin (P + 1), gllDiffMatrix P (idx k) r *
          (consFlux k (w idx) c + consFlux k (w (Function.update idx k r)) c) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
    rw [Finset.sum_eq_single k]
    · simp only [cartesianMetric_apply, ↓reduceIte, arithmeticMeanFlux_apply, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul]; ring
    · intro l _ hlk; simp [cartesianMetric_apply, hlk.symm]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  rw [hrow]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_gllDiffMatrix_row P (idx k), zero_mul, zero_add]

end GLLAndStrongDGSEM

/-! ### 2. Flux-Differencing Multi-D DGSEM with `ecFlux` and Rusanov Surface Flux -/

section MultiDDGSEM

/-- Normal physical conservative flux `∑ l, n_l • consFlux l w`. -/
noncomputable def normalConsFlux {d : ℕ} (n : Fin d → ℝ) (w : Fin (d + 1) → ℝ) :
    Fin (d + 1) → ℝ := ∑ l : Fin d, n l • consFlux l w

theorem normalConsFlux_def {d : ℕ} (n : Fin d → ℝ) :
    normalConsFlux n = fun w ↦ ∑ l : Fin d, n l • consFlux l w := rfl

@[simp, grind =]
theorem normalConsFlux_apply {d : ℕ} (n : Fin d → ℝ) (w : Fin (d + 1) → ℝ) (c : Fin (d + 1)) :
    normalConsFlux n w c = ∑ l : Fin d, n l * consFlux l w c := by
  simp [normalConsFlux_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Normal mathematical entropy flux `∑ l, n_l * mathEntropyFlux l w`. -/
noncomputable def normalMathEntropyFlux {d : ℕ} (n : Fin d → ℝ) (w : Fin (d + 1) → ℝ) : ℝ :=
  ∑ l : Fin d, n l * mathEntropyFlux l w

theorem normalMathEntropyFlux_def {d : ℕ} (n : Fin d → ℝ) :
    normalMathEntropyFlux n = fun w ↦ ∑ l : Fin d, n l * mathEntropyFlux l w := rfl

@[simp, grind =]
theorem normalMathEntropyFlux_apply {d : ℕ} (n : Fin d → ℝ) (w : Fin (d + 1) → ℝ) :
    normalMathEntropyFlux n w = ∑ l : Fin d, n l * mathEntropyFlux l w := rfl

/-- Normal entropy-conservative two-point flux `∑ l, n_l • ecFlux l wL wR`. -/
noncomputable def normalECFlux {d : ℕ} (n : Fin d → ℝ) (wL wR : Fin (d + 1) → ℝ) :
    Fin (d + 1) → ℝ := ∑ l : Fin d, n l • ecFlux l wL wR

theorem normalECFlux_def {d : ℕ} (n : Fin d → ℝ) :
    normalECFlux n = fun wL wR ↦ ∑ l : Fin d, n l • ecFlux l wL wR := rfl

@[simp, grind =]
theorem normalECFlux_apply {d : ℕ} (n : Fin d → ℝ) (wL wR : Fin (d + 1) → ℝ) (c : Fin (d + 1)) :
    normalECFlux n wL wR c = ∑ l : Fin d, n l * ecFlux l wL wR c := by
  simp [normalECFlux_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Normal Rusanov entropy-stable flux along contravariant normal `n : Fin d → ℝ`. -/
noncomputable def normalRusanovECFlux {d : ℕ} (n : Fin d → ℝ)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ)
    (wL wR : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  entropyStableFlux mathEntropyVars (normalECFlux n)
    (fun a b ↦ lamMax a b • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) wL wR

theorem normalRusanovECFlux_def {d : ℕ} (n : Fin d → ℝ)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ) :
    normalRusanovECFlux n lamMax = entropyStableFlux mathEntropyVars (normalECFlux n)
      (fun a b ↦ lamMax a b • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) := rfl

@[simp, grind =]
theorem normalRusanovECFlux_apply {d : ℕ} (n : Fin d → ℝ)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ) (wL wR : Fin (d + 1) → ℝ) :
    normalRusanovECFlux n lamMax wL wR =
      normalECFlux n wL wR - (2⁻¹ * lamMax wL wR) • (mathEntropyVars wR - mathEntropyVars wL) := by
  rw [normalRusanovECFlux_def, entropyStableFlux_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul]

/-- Linearity of the Tadmor mathematical flux potential along contravariant normal `n`. -/
theorem fluxPotential_normalConsFlux_math {d : ℕ} (n : Fin d → ℝ) (w : Fin (d + 1) → ℝ) :
    fluxPotential (normalConsFlux n) (normalMathEntropyFlux n) mathEntropyVars w =
      ∑ l : Fin d, n l * fluxPotential (consFlux l) (mathEntropyFlux l) mathEntropyVars w := by
  simp only [fluxPotential_apply, normalConsFlux_def, normalMathEntropyFlux_def,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- The normal flux `normalECFlux n` is entropy-conservative on `consAdmissibleSet d`. -/
theorem isEntropyConservativeFlux_normalECFlux {d : ℕ} (n : Fin d → ℝ) :
    IsEntropyConservativeFlux (consAdmissibleSet d) (normalConsFlux n)
      (normalMathEntropyFlux n) mathEntropyVars (normalECFlux n) := by
  refine ⟨fun w hw ↦ ?_, fun wL hwL wR hwR ↦ ?_, fun wL hwL wR hwR ↦ ?_⟩
  · ext c; simp only [normalECFlux_apply, normalConsFlux_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [(isConsistentFlux_ecFlux l).apply hw]
  · ext c; simp only [normalECFlux_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [(isSymmetricFlux_ecFlux l).apply hwL hwR]
  · simp only [normalECFlux_def, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      fluxPotential_normalConsFlux_math, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [(isEntropyConservativeFlux_ecFlux_math l).tadmor_eq hwL hwR, mul_sub]

/-- Consistency of `normalRusanovECFlux n lamMax` with `normalConsFlux n`. -/
theorem isConsistentFlux_normalRusanovECFlux {d : ℕ} (n : Fin d → ℝ)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ) :
    IsConsistentFlux (consAdmissibleSet d) (normalConsFlux n) (normalRusanovECFlux n lamMax) := by
  rw [normalRusanovECFlux_def]
  exact isConsistentFlux_entropyStableFlux _ (isEntropyConservativeFlux_normalECFlux n).isConsistent

/-- Entropy stability of `normalRusanovECFlux n lamMax` whenever `0 ≤ lamMax wL wR`. -/
theorem isEntropyStableFlux_normalRusanovECFlux {d : ℕ} (n : Fin d → ℝ)
    {lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    (hlam : ∀ wL ∈ consAdmissibleSet d, ∀ wR ∈ consAdmissibleSet d, 0 ≤ lamMax wL wR) :
    IsEntropyStableFlux (consAdmissibleSet d) (normalConsFlux n) (normalMathEntropyFlux n)
      mathEntropyVars (normalRusanovECFlux n lamMax) := by
  rw [normalRusanovECFlux_def]
  refine isEntropyStableFlux_entropyStableFlux_of_quad_nonneg
    (isEntropyConservativeFlux_normalECFlux n) fun wL hwL wR hwR v ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (hlam wL hwL wR hwR) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Multi-D **free-stream preservation** of curvilinear GLL flux differencing with `ecFlux`. -/
theorem curvilinearFluxDiff_ecFlux_const_eq_zero {d P : ℕ}
    {Ja : Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ} {w₀ : Fin (d + 1) → ℝ}
    (hw₀ : w₀ ∈ consAdmissibleSet d) (hmetric : SatisfiesMetricIdentities (gllDiffMatrix P) Ja) :
    curvilinearFluxDiff (gllDiffMatrix P) Ja ecFlux (fun _ ↦ w₀) = 0 :=
  curvilinearFluxDiff_const_eq_zero (fun l ↦ isConsistentFlux_ecFlux l) hw₀
    (sum_gllDiffMatrix_row P) hmetric

private lemma sbpBoundaryOp_diag_eq {P : ℕ} (hP : 1 ≤ P) :
    stiffnessMatrix (gllRefWeights P) (gllDiffMatrix P) +
        (stiffnessMatrix (gllRefWeights P) (gllDiffMatrix P))ᵀ =
      Matrix.diagonal (fun i : Fin (P + 1) ↦ sbpBoundaryOp (P + 1) i i) := by
  rw [gll_sbp_identity hP, sbpBoundaryOp_eq_diagonal (by omega : 2 ≤ P + 1)]
  ext i j; simp [Matrix.diagonal_apply]

/-- Multi-D **discrete conservation** of curvilinear GLL flux differencing with `ecFlux` (`1 ≤ P`).
-/
theorem tensorInner_one_curvilinearFluxDiff_ecFlux {d P : ℕ} (hP : 1 ≤ P)
    (Ja : Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ)
    {w : (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ}
    (hw : ∀ idx, w idx ∈ consAdmissibleSet d) (c : Fin (d + 1)) :
    ∑ idx : Fin d → Fin (P + 1), tensorWeight (gllRefWeights P) idx *
        curvilinearFluxDiff (gllDiffMatrix P) Ja ecFlux w idx c =
      ∑ α : Fin d, ∑ idx : Fin d → Fin (P + 1),
        (∏ β ∈ Finset.univ.erase α, gllRefWeights P (idx β)) *
          sbpBoundaryOp (P + 1) (idx α) (idx α) *
          (∑ l : Fin d, Ja α l idx * consFlux l (w idx) c) :=
  tensorInner_one_curvilinearFluxDiff (sbpBoundaryOp_diag_eq hP)
    (fun l ↦ isConsistentFlux_ecFlux l) (fun l ↦ isSymmetricFlux_ecFlux l) hw c

/-- Multi-D curvilinear **volume mathematical entropy telescoping** with `ecFlux` (`1 ≤ P`). -/
theorem tensorInner_curvilinearFluxDiff_ecFlux_math {d P : ℕ} (hP : 1 ≤ P)
    {Ja : Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ}
    {w : (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ}
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix P) Ja)
    (hw : ∀ idx, w idx ∈ consAdmissibleSet d) :
    tensorInner (gllRefWeights P) (fun idx ↦ mathEntropyVars (w idx))
        (curvilinearFluxDiff (gllDiffMatrix P) Ja ecFlux w) =
      ∑ α : Fin d, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
        (∏ β ∈ Finset.univ.erase α, gllRefWeights P (idx β)) *
          ((∑ l : Fin d, Ja α l (Function.update idx α (Fin.last P)) *
              mathEntropyFlux l (w (Function.update idx α (Fin.last P)))) -
            (∑ l : Fin d, Ja α l (Function.update idx α 0) *
              mathEntropyFlux l (w (Function.update idx α 0)))) :=
  tensorInner_curvilinearFluxDiff_eq_faces hP (gll_sbp_identity hP) (sum_gllDiffMatrix_row P)
    hmetric (fun l ↦ isEntropyConservativeFlux_ecFlux_math l) hw

/-- Multi-D curvilinear **volume physical entropy telescoping** with `ecFlux` (`1 ≤ P`). -/
theorem tensorInner_curvilinearFluxDiff_ecFlux_phys {d P : ℕ} (hP : 1 ≤ P)
    {Ja : Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ}
    {w : (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ}
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix P) Ja)
    (hw : ∀ idx, w idx ∈ consAdmissibleSet d) :
    tensorInner (gllRefWeights P) (fun idx ↦ physEntropyVars (w idx))
        (curvilinearFluxDiff (gllDiffMatrix P) Ja ecFlux w) =
      ∑ α : Fin d, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
        (∏ β ∈ Finset.univ.erase α, gllRefWeights P (idx β)) *
          ((∑ l : Fin d, Ja α l (Function.update idx α (Fin.last P)) *
              physEntropyFlux l (w (Function.update idx α (Fin.last P)))) -
            (∑ l : Fin d, Ja α l (Function.update idx α 0) *
              physEntropyFlux l (w (Function.update idx α 0)))) :=
  tensorInner_curvilinearFluxDiff_eq_faces hP (gll_sbp_identity hP) (sum_gllDiffMatrix_row P)
    hmetric (fun l ↦ isEntropyConservativeFlux_ecFlux_phys l) hw

private lemma differentiableAt_mathEntropy {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) : DifferentiableAt ℝ (mathEntropy (d := d)) w := by
  have hfn : (mathEntropy (d := d)) = fun z ↦ -physEntropy z := mathEntropy_def
  rw [hfn]; exact (hasFDerivAt_physEntropy hw).neg.differentiableAt

private lemma deriv_neg_eq {f : ℝ → ℝ} (t : ℝ) : deriv (fun τ ↦ -f τ) t = -deriv f t := by
  change deriv (Neg.neg ∘ f) t = -deriv f t; exact deriv.neg

private lemma nonneg_deriv_of_neg_nonpos {f g : ℝ → ℝ} {t : ℝ} (hfg : f = fun τ ↦ -g τ)
    (hle : deriv g t ≤ 0) : 0 ≤ deriv f t := by
  rw [hfg, deriv_neg_eq]; linarith

private lemma hasDerivAt_zero_of_neg_zero {f g : ℝ → ℝ} {t : ℝ} (hfg : f = fun τ ↦ -g τ)
    (hg : HasDerivAt g 0 t) : HasDerivAt f 0 t := by
  rw [hfg, ← neg_zero]; exact hg.neg

section Coupled1DDirectional

variable {d K P : ℕ} (k : Fin d)

/-- Multi-element 1D directional **discrete mass conservation** for GLL DGSEM with `ecFlux k`. -/
theorem hasDerivAt_totalDiscreteMass_coupled_ec
    {fSurf : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    {fBdyL fBdyR : Fin (d + 1) → ℝ}
    {w : ℝ → Fin K → Fin (P + 1) → Fin (d + 1) → ℝ} {t : ℝ}
    (hK : 0 < K) (hP : 1 ≤ P) (hw : ∀ elem i, w t elem i ∈ consAdmissibleSet d)
    (hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i)
      (coupledFluxDiffRHS (fun _ ↦ gllRefWeights P) (fun _ ↦ gllDiffMatrix P)
        (consFlux k) (ecFlux k) fSurf fBdyL fBdyR (w t) elem i) t) :
    HasDerivAt (fun τ ↦ totalDiscreteMass (fun _ ↦ gllRefWeights P) (w τ)) (fBdyL - fBdyR) t :=
  hasDerivAt_totalDiscreteMass_coupled hK (fun _ ↦ by omega) (fun _ ↦ isFSBPOperator_gll hP)
    (isConsistentFlux_ecFlux k) (isSymmetricFlux_ecFlux k) hw hode

/-- Multi-element 1D directional **semi-discrete mathematical entropy conservation** with
`ecFlux k`. -/
theorem hasDerivAt_totalDiscreteEntropy_coupled_ec_math
    {fBdyL fBdyR : Fin (d + 1) → ℝ}
    {w : ℝ → Fin K → Fin (P + 1) → Fin (d + 1) → ℝ} {t : ℝ}
    (hK : 0 < K) (hP : 1 ≤ P) (hw : ∀ elem i, w t elem i ∈ consAdmissibleSet d)
    (hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i)
      (coupledFluxDiffRHS (fun _ ↦ gllRefWeights P) (fun _ ↦ gllDiffMatrix P)
        (consFlux k) (ecFlux k) (ecFlux k) fBdyL fBdyR (w t) elem i) t) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy (w τ))
      ((fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars
          (rightBoundaryState (w t ⟨K - 1, by omega⟩)) -
        mathEntropyVars (rightBoundaryState (w t ⟨K - 1, by omega⟩)) ⬝ᵥ fBdyR) -
       (fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars
          (leftBoundaryState (w t ⟨0, hK⟩)) -
        mathEntropyVars (leftBoundaryState (w t ⟨0, hK⟩)) ⬝ᵥ fBdyL)) t :=
  hasDerivAt_totalDiscreteEntropy_coupled_ec hK (fun _ ↦ by omega)
    (fun _ ↦ isFSBPOperator_gll hP) (fun _ ↦ const_mem_polySubmodule P 1)
    (isEntropyConservativeFlux_ecFlux_math k) (isEntropyConservativeFlux_ecFlux_math k)
    hw hode (fun elem i ↦ differentiableAt_mathEntropy (hw elem i))
    (fun elem i v ↦ fderiv_mathEntropy (hw elem i) v)

/-- Weak periodic-boundary **semi-discrete entropy conservation** for `ecFlux k`. -/
theorem hasDerivAt_totalDiscreteEntropy_coupled_ec_wrapPeriodic_math
    {w : ℝ → Fin K → Fin (P + 1) → Fin (d + 1) → ℝ} {t : ℝ}
    (hK : 0 < K) (hP : 1 ≤ P) (hw : ∀ elem i, w t elem i ∈ consAdmissibleSet d)
    (hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i)
      (coupledFluxDiffRHS (fun _ ↦ gllRefWeights P) (fun _ ↦ gllDiffMatrix P)
        (consFlux k) (ecFlux k) (ecFlux k)
        (ecFlux k (rightBoundaryState (w t ⟨K - 1, by omega⟩)) (leftBoundaryState (w t ⟨0, hK⟩)))
        (ecFlux k (rightBoundaryState (w t ⟨K - 1, by omega⟩)) (leftBoundaryState (w t ⟨0, hK⟩)))
        (w t) elem i) t) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy (w τ)) 0 t ∧
      HasDerivAt (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) physEntropy (w τ))
        0 t := by
  have hmath := hasDerivAt_totalDiscreteEntropy_coupled_ec_wrapPeriodic hK (fun _ ↦ by omega)
    (fun _ ↦ isFSBPOperator_gll hP) (fun _ ↦ const_mem_polySubmodule P 1)
    (isEntropyConservativeFlux_ecFlux_math k) (isEntropyConservativeFlux_ecFlux_math k)
    hw hode (fun elem i ↦ differentiableAt_mathEntropy (hw elem i))
    (fun elem i v ↦ fderiv_mathEntropy (hw elem i) v)
  refine ⟨hmath, hasDerivAt_zero_of_neg_zero (funext fun τ ↦ ?_) hmath⟩
  simp [totalDiscreteEntropy_def, discreteEntropy_def, mathEntropy_apply, Finset.sum_neg_distrib]

/-- Multi-element 1D directional **semi-discrete entropy stability** with `ecFlux k` in the
volume and `rusanovECFlux k lamMax` (`lamMax ≥ 0`) on interfaces. -/
theorem deriv_totalDiscreteEntropy_coupled_rusanov_le
    {lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    (hlam : ∀ wL ∈ consAdmissibleSet d, ∀ wR ∈ consAdmissibleSet d, 0 ≤ lamMax wL wR)
    {fBdyL fBdyR : Fin (d + 1) → ℝ}
    {w : ℝ → Fin K → Fin (P + 1) → Fin (d + 1) → ℝ} {t : ℝ}
    (hK : 0 < K) (hP : 1 ≤ P) (hw : ∀ elem i, w t elem i ∈ consAdmissibleSet d)
    (hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i)
      (coupledFluxDiffRHS (fun _ ↦ gllRefWeights P) (fun _ ↦ gllDiffMatrix P)
        (consFlux k) (ecFlux k) (rusanovECFlux k lamMax) fBdyL fBdyR (w t) elem i) t) :
    deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy (w τ)) t ≤
      (fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars
          (rightBoundaryState (w t ⟨K - 1, by omega⟩)) -
        mathEntropyVars (rightBoundaryState (w t ⟨K - 1, by omega⟩)) ⬝ᵥ fBdyR) -
       (fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars
          (leftBoundaryState (w t ⟨0, hK⟩)) -
        mathEntropyVars (leftBoundaryState (w t ⟨0, hK⟩)) ⬝ᵥ fBdyL) :=
  deriv_totalDiscreteEntropy_coupled_es_le hK (fun _ ↦ by omega)
    (fun _ ↦ isFSBPOperator_gll hP) (fun _ ↦ const_mem_polySubmodule P 1)
    (isEntropyConservativeFlux_ecFlux_math k) (isEntropyStableFlux_rusanovECFlux k hlam)
    hw hode (fun elem i ↦ differentiableAt_mathEntropy (hw elem i))
    (fun elem i v ↦ fderiv_mathEntropy (hw elem i) v)

/-- Weak periodic-boundary **semi-discrete mathematical entropy non-increase** (`deriv ≤ 0`) for
1D directional GLL DGSEM with `ecFlux k` volume flux and `rusanovECFlux k lamMax` interface flux.
-/
theorem deriv_totalDiscreteEntropy_coupled_rusanov_wrapPeriodic_nonpos
    {lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    (hlam : ∀ wL ∈ consAdmissibleSet d, ∀ wR ∈ consAdmissibleSet d, 0 ≤ lamMax wL wR)
    {w : ℝ → Fin K → Fin (P + 1) → Fin (d + 1) → ℝ} {t : ℝ}
    (hK : 0 < K) (hP : 1 ≤ P) (hw : ∀ elem i, w t elem i ∈ consAdmissibleSet d)
    (hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i)
      (coupledFluxDiffRHS (fun _ ↦ gllRefWeights P) (fun _ ↦ gllDiffMatrix P)
        (consFlux k) (ecFlux k) (rusanovECFlux k lamMax)
        (rusanovECFlux k lamMax (rightBoundaryState (w t ⟨K - 1, by omega⟩))
          (leftBoundaryState (w t ⟨0, hK⟩)))
        (rusanovECFlux k lamMax (rightBoundaryState (w t ⟨K - 1, by omega⟩))
          (leftBoundaryState (w t ⟨0, hK⟩)))
        (w t) elem i) t) :
    deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy (w τ)) t ≤ 0 :=
  deriv_totalDiscreteEntropy_coupled_es_wrapPeriodic_nonpos hK (fun _ ↦ by omega)
    (fun _ ↦ isFSBPOperator_gll hP) (fun _ ↦ const_mem_polySubmodule P 1)
    (isEntropyConservativeFlux_ecFlux_math k) (isEntropyStableFlux_rusanovECFlux k hlam)
    hw hode (fun elem i ↦ differentiableAt_mathEntropy (hw elem i))
    (fun elem i v ↦ fderiv_mathEntropy (hw elem i) v)

/-- Weak periodic-boundary **semi-discrete physical entropy increase** (`0 ≤ deriv`) under
`rusanovECFlux k lamMax` (`lamMax ≥ 0`). -/
theorem nonneg_deriv_totalDiscreteEntropy_coupled_rusanov_wrapPeriodic_phys
    {lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    (hlam : ∀ wL ∈ consAdmissibleSet d, ∀ wR ∈ consAdmissibleSet d, 0 ≤ lamMax wL wR)
    {w : ℝ → Fin K → Fin (P + 1) → Fin (d + 1) → ℝ} {t : ℝ}
    (hK : 0 < K) (hP : 1 ≤ P) (hw : ∀ elem i, w t elem i ∈ consAdmissibleSet d)
    (hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i)
      (coupledFluxDiffRHS (fun _ ↦ gllRefWeights P) (fun _ ↦ gllDiffMatrix P)
        (consFlux k) (ecFlux k) (rusanovECFlux k lamMax)
        (rusanovECFlux k lamMax (rightBoundaryState (w t ⟨K - 1, by omega⟩))
          (leftBoundaryState (w t ⟨0, hK⟩)))
        (rusanovECFlux k lamMax (rightBoundaryState (w t ⟨K - 1, by omega⟩))
          (leftBoundaryState (w t ⟨0, hK⟩)))
        (w t) elem i) t) :
    0 ≤ deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) physEntropy (w τ)) t :=
  nonneg_deriv_of_neg_nonpos (funext fun τ ↦ by
      simp [totalDiscreteEntropy_def, discreteEntropy_def, mathEntropy_apply,
        Finset.sum_neg_distrib])
    (deriv_totalDiscreteEntropy_coupled_rusanov_wrapPeriodic_nonpos k hlam hK hP hw hode)

end Coupled1DDirectional

end MultiDDGSEM

end Papers.arxiv_2508_21427
