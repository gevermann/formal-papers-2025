module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Analysis.Matrix.Cayley
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Quantum Function Secret Sharing (`arXiv:2501.18928`)

This module defines the foundational mathematical carriers and cryptographic definitions for
Alex B. Grilo and Ramis Movassagh, *"Quantum function secret sharing"* (`arXiv:2501.18928`):

* The Haar probability measure `haarUnitary` on the unitary group `Matrix.unitaryGroup ι ℂ`
  (Section 2.2 & Section 4.1).
* The inverse Cayley transform `invCayley`, real-scaling Hermitian closure `isHermitian_smul_real`,
  and the Cayley path `cayleyPullback` / `cayleyGatePath` on unitary gates (Section 2.2, Eq. (2)).
* Fixed-architecture quantum circuits `GateSlot`, `CircuitArchitecture`, `ArchCircuit` built on
  `Cslib.Quantum.Circuit`, together with their Haar product measure `ArchCircuit.haarMeasure`,
  Cayley path `ArchCircuit.cayleyPath`, single-share distribution `ArchCircuit.cayleyLaw`,
  joint multi-share distribution `ArchCircuit.jointCayleyLaw`, and Cayley denominator
  `ArchCircuit.cayleyDenom`.
* Projective measurement probabilities `outputProb` (Eq. (3)) and density-matrix measurement
  probabilities `densityOutputProb` (Remark 1).
* Normalized total variation distance `statDist` matching `TVD(μ, ν) = (1/2) ∫ |dμ - dν|`
  (Eq. (6)), reusing Mathlib's `MeasureTheory.tvDist`.
* Decisional Quantum Function Secret Sharing (`QFSSScheme`, Definition 1, `def:qfss`) and the
  indistinguishability game `IndQFSS` (`algo:ind-qfss`).
* The Cayley-path QFSS algorithms `cayleyGen`, `cayleyEvalPMF`, `cayleyRecRaw`, and `cayleyRec`
  (Algorithms 1–3, `algo:gen`, `algo:eval`, `algo:rec`).
-/

public section

open scoped NNReal ENNReal BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2501_18928

/-! ### Normalized Total Variation Distance -/

/-- The normalized total variation (statistical) distance `TVD(μ, ν) = tvDist μ ν / 2`, taking
values in `[0, 1]` for probability measures and matching Eq. (6) of `arXiv:2501.18928`. -/
noncomputable def statDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  MeasureTheory.tvDist μ ν / 2

theorem statDist_eq_tvDist_div_two {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    statDist μ ν = MeasureTheory.tvDist μ ν / 2 := by
  rfl

theorem statDist_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ statDist μ ν :=
  div_nonneg MeasureTheory.tvDist_nonneg (by norm_num)

theorem statDist_self {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    statDist μ μ = 0 := by
  simp [statDist]

theorem statDist_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    statDist μ ν = statDist ν μ := by
  rw [statDist, statDist, MeasureTheory.tvDist_comm]

theorem statDist_triangle {α : Type*} [MeasurableSpace α] (μ ν ξ : Measure α)
    [IsFiniteMeasure ν] :
    statDist μ ξ ≤ statDist μ ν + statDist ν ξ := by
  unfold statDist
  linarith [MeasureTheory.tvDist_triangle μ ν ξ]

theorem statDist_of_mutuallySingular {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ⟂ₘ ν) :
    statDist μ ν = 1 := by
  rw [statDist, MeasureTheory.tvDist_of_mutuallySingular h]
  simp

/-! ### Haar Probability Measure on the Unitary Group -/

/-- The unique Haar probability measure on `Matrix.unitaryGroup ι ℂ`. -/
noncomputable def haarUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure (Matrix.unitaryGroup ι ℂ) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance isHaarMeasure_haarUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure.IsHaarMeasure (haarUnitary ι) :=
  Measure.isHaarMeasure_haarMeasure _

instance isProbabilityMeasure_haarUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (haarUnitary ι) where
  measure_univ := Measure.haarMeasure_self

instance isMulLeftInvariant_haarUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure.IsMulLeftInvariant (haarUnitary ι) :=
  Measure.isMulLeftInvariant_haarMeasure _

/-! ### Inverse Cayley Transform and Cayley Path on Unitary Gates -/

section CayleyGate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Real scalar multiples of Hermitian complex matrices remain Hermitian. -/
theorem isHermitian_smul_real {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (r : ℝ) :
    ((r : ℂ) • h).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hh.eq]

/-- The inverse Cayley transform `f⁻¹(U) = i (1 - U) (1 + U)⁻¹` (Section 4.1.1). Well-defined
on the full-Haar-measure open subset `{U : det (1 + U) ≠ 0}` of `U(N)`. -/
noncomputable def invCayley (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Complex.I • ((1 - U) * (1 + U)⁻¹)

theorem invCayley_eq (U : Matrix ι ι ℂ) :
    invCayley U = Complex.I • ((1 - U) * (1 + U)⁻¹) := by
  rfl

/-- The Cayley transform of a Hermitian matrix packaged as an element of `Matrix.unitaryGroup`. -/
noncomputable def cayleyUnitary {h : Matrix ι ι ℂ} (hh : h.IsHermitian) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.cayley h, hh.cayley_mem_unitaryGroup⟩

@[simp]
theorem coe_cayleyUnitary {h : Matrix ι ι ℂ} (hh : h.IsHermitian) :
    ((cayleyUnitary hh : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = Matrix.cayley h := by
  rfl

/-- `1 - U` and `1 + U` commute for any square matrix `U`. -/
theorem commute_one_sub_one_add (U : Matrix ι ι ℂ) : Commute (1 - U) (1 + U) := by
  simp only [Commute, SemiconjBy, mul_add, add_mul, sub_mul, mul_sub, one_mul, mul_one]
  abel

/-- For a unitary matrix `U` with `det (1 + U) ≠ 0`, `invCayley U` is Hermitian. -/
theorem isHermitian_invCayley (U : Matrix.unitaryGroup ι ℂ)
    (hdet : IsUnit (1 + (U : Matrix ι ι ℂ)).det) :
    (invCayley (U : Matrix ι ι ℂ)).IsHermitian := by
  have hstarU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self U
  have hUstar : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff.mp U.2)
  have h1 : 1 + star (U : Matrix ι ι ℂ) = star (U : Matrix ι ι ℂ) * (1 + (U : Matrix ι ι ℂ)) := by
    rw [mul_add, mul_one, hstarU, add_comm]
  have h2 : 1 - star (U : Matrix ι ι ℂ) =
      -(star (U : Matrix ι ι ℂ) * (1 - (U : Matrix ι ι ℂ))) := by
    rw [mul_sub, mul_one, hstarU, neg_sub]
  have hstar_inv : (1 + star (U : Matrix ι ι ℂ))⁻¹ =
      (1 + (U : Matrix ι ι ℂ))⁻¹ * (U : Matrix ι ι ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + (U : Matrix ι ι ℂ)),
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, hstarU]
  have hcomm_inv : (1 + (U : Matrix ι ι ℂ))⁻¹ * (1 - (U : Matrix ι ι ℂ)) =
      (1 - (U : Matrix ι ι ℂ)) * (1 + (U : Matrix ι ι ℂ))⁻¹ := by
    calc (1 + (U : Matrix ι ι ℂ))⁻¹ * (1 - (U : Matrix ι ι ℂ))
        = (1 + (U : Matrix ι ι ℂ))⁻¹ * ((1 - (U : Matrix ι ι ℂ)) * (1 + (U : Matrix ι ι ℂ))) *
            (1 + (U : Matrix ι ι ℂ))⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (1 + (U : Matrix ι ι ℂ))⁻¹ * ((1 + (U : Matrix ι ι ℂ)) * (1 - (U : Matrix ι ι ℂ))) *
            (1 + (U : Matrix ι ι ℂ))⁻¹ := by
            rw [(commute_one_sub_one_add (U : Matrix ι ι ℂ)).eq]
      _ = (1 - (U : Matrix ι ι ℂ)) * (1 + (U : Matrix ι ι ℂ))⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, invCayley, star_smul, star_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv, ← Matrix.star_eq_conjTranspose,
    star_add, star_sub, star_one, hstar_inv, h2, Matrix.mul_neg, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U : Matrix ι ι ℂ), hUstar, Matrix.one_mul, hcomm_inv]
  simp [smul_neg]

/-- `cayley (invCayley U) = U` whenever `det (1 + U)` is a unit. -/
theorem cayley_invCayley {U : Matrix ι ι ℂ} (hdet : IsUnit (1 + U).det) :
    Matrix.cayley (invCayley U) = U := by
  have h1 : 1 + Complex.I • invCayley U = (2 : ℂ) • (U * (1 + U)⁻¹) := by
    calc 1 + Complex.I • invCayley U
        = 1 - (1 - U) * (1 + U)⁻¹ := by
          rw [invCayley, smul_smul, Complex.I_mul_I, neg_one_smul, ← sub_eq_add_neg]
      _ = (1 + U) * (1 + U)⁻¹ - (1 - U) * (1 + U)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hdet]
      _ = ((1 + U) - (1 - U)) * (1 + U)⁻¹ := by rw [← sub_mul]
      _ = (2 : ℂ) • (U * (1 + U)⁻¹) := by
          have hsub : (1 + U) - (1 - U) = (2 : ℂ) • U := by
            rw [add_sub_sub_cancel, two_smul]
          rw [hsub, Matrix.smul_mul]
  have h2 : 1 - Complex.I • invCayley U = (2 : ℂ) • (1 + U)⁻¹ := by
    calc 1 - Complex.I • invCayley U
        = 1 + (1 - U) * (1 + U)⁻¹ := by
          rw [invCayley, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
      _ = (1 + U) * (1 + U)⁻¹ + (1 - U) * (1 + U)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hdet]
      _ = ((1 + U) + (1 - U)) * (1 + U)⁻¹ := by rw [← add_mul]
      _ = (2 : ℂ) • (1 + U)⁻¹ := by
          have hadd : (1 + U) + (1 - U) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
            rw [add_add_sub_cancel, two_smul]
          rw [hadd, Matrix.smul_mul, Matrix.one_mul]
  have h2inv : ((2 : ℂ) • (1 + U)⁻¹)⁻¹ = (2 : ℂ)⁻¹ • (1 + U) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, Matrix.nonsing_inv_mul _ hdet]
  rw [Matrix.cayley_def, h1, h2, h2inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- For a Hermitian matrix `h`, `1 + cayley h = 2 • (1 - i h)⁻¹`, hence `det (1 + cayley h)` is
a unit. -/
theorem one_add_cayley {h : Matrix ι ι ℂ} (hh : h.IsHermitian) :
    1 + Matrix.cayley h = (2 : ℂ) • (1 - Complex.I • h)⁻¹ := by
  have hdet := hh.isUnit_det_one_sub_I_smul
  calc 1 + Matrix.cayley h
      = (1 - Complex.I • h) * (1 - Complex.I • h)⁻¹ +
          (1 + Complex.I • h) * (1 - Complex.I • h)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.cayley_def]
    _ = ((1 - Complex.I • h) + (1 + Complex.I • h)) * (1 - Complex.I • h)⁻¹ := by
        rw [← add_mul]
    _ = (2 : ℂ) • (1 - Complex.I • h)⁻¹ := by
        rw [sub_add_add_cancel, two_smul, add_mul, Matrix.one_mul]

/-- For a Hermitian matrix `h`, `det (1 + cayley h)` is a unit. -/
theorem isUnit_det_one_add_cayley {h : Matrix ι ι ℂ} (hh : h.IsHermitian) :
    IsUnit (1 + Matrix.cayley h).det := by
  rw [one_add_cayley hh, Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have h2 : IsUnit ((2 : ℂ) ^ Fintype.card ι) :=
    isUnit_iff_ne_zero.mpr (pow_ne_zero _ (two_ne_zero : (2 : ℂ) ≠ 0))
  have hinv : IsUnit (1 - Complex.I • h).det⁻¹ :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero (isUnit_iff_ne_zero.mp hh.isUnit_det_one_sub_I_smul))
  exact h2.mul hinv

/-- `invCayley (cayley h) = h` for every Hermitian matrix `h`. -/
theorem invCayley_cayley {h : Matrix ι ι ℂ} (hh : h.IsHermitian) :
    invCayley (Matrix.cayley h) = h := by
  have hdet := hh.isUnit_det_one_sub_I_smul
  have hsub : 1 - Matrix.cayley h = ((-2 : ℂ) * Complex.I) • (h * (1 - Complex.I • h)⁻¹) := by
    calc 1 - Matrix.cayley h
        = (1 - Complex.I • h) * (1 - Complex.I • h)⁻¹ -
            (1 + Complex.I • h) * (1 - Complex.I • h)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.cayley_def]
      _ = ((1 - Complex.I • h) - (1 + Complex.I • h)) * (1 - Complex.I • h)⁻¹ := by
          rw [← sub_mul]
      _ = ((-2 : ℂ) * Complex.I) • (h * (1 - Complex.I • h)⁻¹) := by
          have : (1 - Complex.I • h) - (1 + Complex.I • h) = ((-2 : ℂ) * Complex.I) • h := by
            ext a b; simp; ring
          rw [this, Matrix.smul_mul]
  have hadd_inv : (1 + Matrix.cayley h)⁻¹ = (2 : ℂ)⁻¹ • (1 - Complex.I • h) := by
    rw [one_add_cayley hh]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, Matrix.nonsing_inv_mul _ hdet]
  rw [invCayley, hsub, hadd_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hc : Complex.I * ((-2 : ℂ) * Complex.I) * (2 : ℂ)⁻¹ = 1 := by
    calc Complex.I * ((-2 : ℂ) * Complex.I) * (2 : ℂ)⁻¹
        = (-2 : ℂ) * (Complex.I * Complex.I) * (2 : ℂ)⁻¹ := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  rw [hc, one_smul]

/-- The Cayley pullback map `Φ_θ(H) = f(θ f⁻¹(H))` on `U(ι)` (extended by `H` on the Haar-null
set `{det (1 + H) = 0}`). -/
noncomputable def cayleyPullback (θ : ℝ) (H : Matrix.unitaryGroup ι ℂ) :
    Matrix.unitaryGroup ι ℂ := by
  classical
  exact if hdet : IsUnit (1 + (H : Matrix ι ι ℂ)).det then
    cayleyUnitary (isHermitian_smul_real (isHermitian_invCayley H hdet) θ)
  else H

/-- For `H` with `det (1 + H) ≠ 0`, `cayleyPullback θ H = f(θ f⁻¹(H))`. -/
theorem cayleyPullback_of_isUnit (θ : ℝ) (H : Matrix.unitaryGroup ι ℂ)
    (hdet : IsUnit (1 + (H : Matrix ι ι ℂ)).det) :
    (cayleyPullback θ H : Matrix ι ι ℂ) =
      Matrix.cayley ((θ : ℂ) • invCayley (H : Matrix ι ι ℂ)) := by
  unfold cayleyPullback
  split_ifs
  rfl

/-- For `H` with `¬ IsUnit (1 + H).det`, `cayleyPullback θ H = H`. -/
theorem cayleyPullback_of_not_isUnit (θ : ℝ) (H : Matrix.unitaryGroup ι ℂ)
    (hdet : ¬ IsUnit (1 + (H : Matrix ι ι ℂ)).det) :
    cayleyPullback θ H = H := by
  unfold cayleyPullback
  split_ifs
  rfl

/-- At `θ = 0`, `cayleyPullback 0 H = 1` whenever `det (1 + H)` is a unit. -/
theorem cayleyPullback_zero (H : Matrix.unitaryGroup ι ℂ)
    (hdet : IsUnit (1 + (H : Matrix ι ι ℂ)).det) :
    cayleyPullback 0 H = 1 := by
  apply Subtype.ext
  rw [cayleyPullback_of_isUnit 0 H hdet]
  simp [Matrix.cayley_zero]

/-- At `θ = 1`, `cayleyPullback 1 H = H` for all `H ∈ U(ι)`. -/
theorem cayleyPullback_one (H : Matrix.unitaryGroup ι ℂ) :
    cayleyPullback 1 H = H := by
  classical
  by_cases hdet : IsUnit (1 + (H : Matrix ι ι ℂ)).det
  · apply Subtype.ext
    rw [cayleyPullback_of_isUnit 1 H hdet]
    simpa using cayley_invCayley hdet
  · exact cayleyPullback_of_not_isUnit 1 H hdet

/-- The Cayley gate path `C_k(θ) = C_k * f(θ h_k)` where `h_k = f⁻¹(H_k)` (Eq. (2)). -/
noncomputable def cayleyGatePath (C₀ H : Matrix.unitaryGroup ι ℂ) (θ : ℝ) :
    Matrix.unitaryGroup ι ℂ :=
  C₀ * cayleyPullback θ H

theorem cayleyGatePath_eq (C₀ H : Matrix.unitaryGroup ι ℂ) (θ : ℝ) :
    cayleyGatePath C₀ H θ = C₀ * cayleyPullback θ H := by
  rfl

theorem cayleyGatePath_zero (C₀ H : Matrix.unitaryGroup ι ℂ)
    (hdet : IsUnit (1 + (H : Matrix ι ι ℂ)).det) :
    cayleyGatePath C₀ H 0 = C₀ := by
  simp [cayleyGatePath, cayleyPullback_zero H hdet]

theorem cayleyGatePath_one (C₀ H : Matrix.unitaryGroup ι ℂ) :
    cayleyGatePath C₀ H 1 = C₀ * H := by
  simp [cayleyGatePath, cayleyPullback_one]

omit [Fintype ι] [DecidableEq ι] in
/-- Helper: entrywise measurability of matrices in `Matrix ι ι ℂ`. -/
private theorem measurable_matrix_iff {α : Type*} [MeasurableSpace α] {f : α → Matrix ι ι ℂ} :
    Measurable f ↔ ∀ i j, Measurable fun x ↦ f x i j := by
  constructor
  · intro hf i j
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)
  · intro h
    exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ h i j

omit [DecidableEq ι] in
/-- Matrix multiplication on `Matrix ι ι ℂ` is Borel measurable. -/
private theorem measurable_matrix_mul {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix ι ι ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x * g x := by
  rw [measurable_matrix_iff]
  intro i j
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact ((measurable_matrix_iff.mp hf i k).mul (measurable_matrix_iff.mp hg k j))

omit [Fintype ι] [DecidableEq ι] in
/-- Scalar multiplication on `Matrix ι ι ℂ` is Borel measurable. -/
private theorem measurable_matrix_smul {α : Type*} [MeasurableSpace α]
    {c : α → ℂ} {f : α → Matrix ι ι ℂ} (hc : Measurable c) (hf : Measurable f) :
    Measurable fun x ↦ c x • f x := by
  rw [measurable_matrix_iff]
  intro i j
  exact hc.mul (measurable_matrix_iff.mp hf i j)

omit [Fintype ι] [DecidableEq ι] in
/-- Matrix addition on `Matrix ι ι ℂ` is Borel measurable. -/
private theorem measurable_matrix_add {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix ι ι ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x + g x := by
  rw [measurable_matrix_iff]
  intro i j
  exact (measurable_matrix_iff.mp hf i j).add (measurable_matrix_iff.mp hg i j)

omit [Fintype ι] [DecidableEq ι] in
/-- Matrix subtraction on `Matrix ι ι ℂ` is Borel measurable. -/
private theorem measurable_matrix_sub {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix ι ι ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x - g x := by
  rw [measurable_matrix_iff]
  intro i j
  exact (measurable_matrix_iff.mp hf i j).sub (measurable_matrix_iff.mp hg i j)

/-- Matrix inversion on `Matrix ι ι ℂ` is Borel measurable (via Cramer's rule
`A⁻¹ = (det A)⁻¹ • adjugate A`). -/
theorem measurable_matrix_inv : Measurable (Inv.inv : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  have hdef : (Inv.inv : Matrix ι ι ℂ → Matrix ι ι ℂ) =
      fun A ↦ A.det⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hdef]
  have hdet : Measurable (fun A : Matrix ι ι ℂ ↦ A.det⁻¹) :=
    (Continuous.matrix_det continuous_id).measurable.inv
  have hadj : Continuous (Matrix.adjugate : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.adjugate_apply]
    refine Continuous.matrix_det ?_
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    by_cases h : a = j
    · subst h
      by_cases hb : b = i <;> simp [Matrix.updateRow_apply, hb, continuous_const]
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte]
      exact (continuous_apply b).comp (continuous_apply a)
  exact measurable_matrix_smul hdet hadj.measurable

/-- The Cayley transform `Matrix.cayley` is Borel measurable on `Matrix ι ι ℂ`. -/
theorem measurable_cayley : Measurable (Matrix.cayley : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  have hdef : (Matrix.cayley : Matrix ι ι ℂ → Matrix ι ι ℂ) =
      fun A ↦ (1 + Complex.I • A) * (1 - Complex.I • A)⁻¹ := by
    funext A; exact Matrix.cayley_def A
  rw [hdef]
  have hIA : Measurable (fun A : Matrix ι ι ℂ ↦ Complex.I • A) :=
    measurable_matrix_smul measurable_const measurable_id
  have h1 : Measurable (fun A : Matrix ι ι ℂ ↦ (1 : Matrix ι ι ℂ) + Complex.I • A) :=
    measurable_matrix_add measurable_const hIA
  have h2 : Measurable (fun A : Matrix ι ι ℂ ↦ (1 : Matrix ι ι ℂ) - Complex.I • A) :=
    measurable_matrix_sub measurable_const hIA
  exact measurable_matrix_mul h1 (measurable_matrix_inv.comp h2)

/-- The inverse Cayley transform `invCayley` is Borel measurable on `Matrix ι ι ℂ`. -/
theorem measurable_invCayley : Measurable (invCayley : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  unfold invCayley
  have h1 : Measurable (fun U : Matrix ι ι ℂ ↦ (1 : Matrix ι ι ℂ) - U) :=
    measurable_matrix_sub measurable_const measurable_id
  have h2 : Measurable (fun U : Matrix ι ι ℂ ↦ (1 : Matrix ι ι ℂ) + U) :=
    measurable_matrix_add measurable_const measurable_id
  exact measurable_matrix_smul measurable_const
    (measurable_matrix_mul h1 (measurable_matrix_inv.comp h2))

/-- The Cayley pullback `cayleyPullback θ` is measurable on `Matrix.unitaryGroup ι ℂ`. -/
theorem measurable_cayleyPullback (θ : ℝ) :
    Measurable (cayleyPullback (ι := ι) θ) := by
  classical
  let S : Set (Matrix.unitaryGroup ι ℂ) :=
    {H : Matrix.unitaryGroup ι ℂ | IsUnit (1 + (H : Matrix ι ι ℂ)).det}
  have hset : MeasurableSet S := by
    have hcont : Continuous (fun H : Matrix.unitaryGroup ι ℂ ↦ (1 + (H : Matrix ι ι ℂ)).det) :=
      Continuous.matrix_det (continuous_const.add continuous_subtype_val)
    have hEq : S =
        (fun H : Matrix.unitaryGroup ι ℂ ↦ (1 + (H : Matrix ι ι ℂ)).det) ⁻¹' {(0 : ℂ)}ᶜ := by
      ext H; simp [S, isUnit_iff_ne_zero]
    rw [hEq]
    exact (isClosed_singleton.isOpen_compl.preimage hcont).measurableSet
  have hfn : (Subtype.val ∘ cayleyPullback (ι := ι) θ) =
      Set.piecewise S
        (fun H : Matrix.unitaryGroup ι ℂ ↦
          Matrix.cayley ((θ : ℂ) • invCayley (H : Matrix ι ι ℂ)))
        (fun H : Matrix.unitaryGroup ι ℂ ↦ (H : Matrix ι ι ℂ)) := by
    funext H
    simp only [Function.comp_apply, Set.piecewise]
    split_ifs with h
    · exact cayleyPullback_of_isUnit θ H h
    · exact congrArg Subtype.val (cayleyPullback_of_not_isUnit θ H h)
  have hcoe : Measurable (Subtype.val ∘ cayleyPullback (ι := ι) θ) := by
    rw [hfn]
    exact Measurable.piecewise hset
      (measurable_cayley.comp (measurable_matrix_smul measurable_const
        (measurable_invCayley.comp measurable_subtype_coe)))
      measurable_subtype_coe
  exact Measurable.of_comap_le (by
    change MeasurableSpace.comap (cayleyPullback θ) (MeasurableSpace.comap Subtype.val _) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact hcoe.comap_le)

/-- The gate-level Cayley path `H ↦ cayleyGatePath C₀ H θ` is measurable. -/
theorem measurable_cayleyGatePath (C₀ : Matrix.unitaryGroup ι ℂ) (θ : ℝ) :
    Measurable (fun H ↦ cayleyGatePath C₀ H θ) :=
  (continuous_const.mul continuous_id : Continuous fun H ↦ C₀ * H).measurable.comp
    (measurable_cayleyPullback θ)

/-- The probability distribution `p_{C_0(θ)}` of a single Cayley-deformed gate `C_0 f(θ f⁻¹(H))`
for Haar-random `H ∈ U(ι)`. -/
noncomputable def cayleyGateLaw (C₀ : Matrix.unitaryGroup ι ℂ) (θ : ℝ) :
    Measure (Matrix.unitaryGroup ι ℂ) :=
  (haarUnitary ι).map (fun H ↦ cayleyGatePath C₀ H θ)

theorem cayleyGateLaw_eq_map (C₀ : Matrix.unitaryGroup ι ℂ) (θ : ℝ) :
    cayleyGateLaw C₀ θ = (haarUnitary ι).map (fun H ↦ cayleyGatePath C₀ H θ) := by
  rfl

instance isProbabilityMeasure_cayleyGateLaw (C₀ : Matrix.unitaryGroup ι ℂ) (θ : ℝ) :
    IsProbabilityMeasure (cayleyGateLaw C₀ θ) where
  measure_univ := by
    rw [cayleyGateLaw, Measure.map_apply (measurable_cayleyGatePath C₀ θ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- At `θ = 1`, `cayleyGateLaw C₀ 1 = haarUnitary ι` by left-invariance of Haar measure. -/
theorem cayleyGateLaw_one (C₀ : Matrix.unitaryGroup ι ℂ) :
    cayleyGateLaw C₀ 1 = haarUnitary ι := by
  unfold cayleyGateLaw
  have hfun : (fun H ↦ cayleyGatePath C₀ H 1) = (fun H ↦ C₀ * H) :=
    funext fun H ↦ cayleyGatePath_one C₀ H
  rw [hfun]
  have hmul : Measurable (fun H : Matrix.unitaryGroup ι ℂ ↦ C₀ * H) :=
    (continuous_const.mul continuous_id).measurable
  ext s hs
  rw [Measure.map_apply hmul hs]
  exact measure_preimage_mul (haarUnitary ι) C₀ s

/-- The gate-level Cayley denominator `det (1 + θ² h²)` for `h = invCayley H`. -/
noncomputable def gateCayleyDenom (H : Matrix.unitaryGroup ι ℂ) (θ : ℝ) : ℝ :=
  ((1 + ((θ ^ 2 : ℝ) : ℂ) • (invCayley (H : Matrix ι ι ℂ)) ^ 2).det).re

theorem gateCayleyDenom_eq_re_det (H : Matrix.unitaryGroup ι ℂ) (θ : ℝ) :
    gateCayleyDenom H θ =
      ((1 + ((θ ^ 2 : ℝ) : ℂ) • (invCayley (H : Matrix ι ι ℂ)) ^ 2).det).re := by
  rfl

theorem gateCayleyDenom_zero (H : Matrix.unitaryGroup ι ℂ) :
    gateCayleyDenom H 0 = 1 := by
  simp [gateCayleyDenom]

end CayleyGate

/-! ### Fixed-Architecture Quantum Circuits and Projective Measurement Probabilities -/

/-- A fixed gate slot in an `n`-qubit circuit architecture: an arity `k` and an injection of `k`
distinct wires into `Fin n` (cf. `Cslib.Quantum.PlacedGate`). -/
@[ext]
structure GateSlot (n : ℕ) where
  /-- Number of qubits acted upon by the gate. -/
  arity : ℕ
  /-- Distinct qubit indices on which the gate acts. -/
  wires : Fin arity ↪ Fin n

/-- A fixed `n`-qubit, `m`-gate circuit architecture (Section 2.2 & Theorem 1). -/
abbrev CircuitArchitecture (n m : ℕ) := Fin m → GateSlot n

/-- A quantum circuit instantiating a fixed architecture `A` by choosing a unitary gate for each
slot `k : Fin m`. -/
abbrev ArchCircuit {n m : ℕ} (A : CircuitArchitecture n m) :=
  ∀ k : Fin m, Cslib.Quantum.Gate (A k).arity

namespace ArchCircuit

variable {n m : ℕ} {A : CircuitArchitecture n m}

/-- Convert a fixed-architecture circuit into a `Cslib.Quantum.Circuit n`. -/
noncomputable def toCircuit (C : ArchCircuit A) : Cslib.Quantum.Circuit n :=
  List.ofFn fun k : Fin m ↦ ⟨(A k).arity, C k, (A k).wires⟩

theorem toCircuit_eq_ofFn (C : ArchCircuit A) :
    C.toCircuit = List.ofFn fun k : Fin m ↦ ⟨(A k).arity, C k, (A k).wires⟩ := by
  rfl

/-- The full `n`-qubit unitary matrix implemented by `C`. -/
noncomputable def unitary (C : ArchCircuit A) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (toCircuit C).matrix

theorem unitary_eq_matrix (C : ArchCircuit A) :
    C.unitary = C.toCircuit.matrix := by
  rfl

/-- The product Haar probability measure `ℋ_A` over circuits with architecture `A`
(Section 2.2 & Section 5). -/
noncomputable def haarMeasure (A : CircuitArchitecture n m) : Measure (ArchCircuit A) :=
  Measure.pi fun k : Fin m ↦ haarUnitary (Fin (A k).arity → Bool)

theorem haarMeasure_eq_pi (A : CircuitArchitecture n m) :
    haarMeasure A = Measure.pi fun k : Fin m ↦ haarUnitary (Fin (A k).arity → Bool) := by
  rfl

instance isProbabilityMeasure_haarMeasure (A : CircuitArchitecture n m) :
    IsProbabilityMeasure (haarMeasure A) := by
  unfold haarMeasure
  infer_instance

/-- The gatewise Cayley path `C(θ)` interpolating between `C` (at `θ = 0`) and `C * H`
(at `θ = 1`) (Eq. (2) & Eq. (11)). -/
noncomputable def cayleyPath (C H : ArchCircuit A) (θ : ℝ) : ArchCircuit A :=
  fun k ↦ cayleyGatePath (C k) (H k) θ

theorem cayleyPath_apply (C H : ArchCircuit A) (θ : ℝ) (k : Fin m) :
    cayleyPath C H θ k = cayleyGatePath (C k) (H k) θ := by
  rfl

theorem cayleyPath_zero (C H : ArchCircuit A) (hdet : ∀ k, IsUnit (1 + (H k).val).det) :
    cayleyPath C H 0 = C := by
  funext k
  exact cayleyGatePath_zero (C k) (H k) (hdet k)

theorem cayleyPath_one (C H : ArchCircuit A) :
    cayleyPath C H 1 = fun k ↦ C k * H k := by
  funext k
  exact cayleyGatePath_one (C k) (H k)

/-- The circuit-level Cayley path `H ↦ C.cayleyPath H θ` is measurable. -/
theorem measurable_cayleyPath (C : ArchCircuit A) (θ : ℝ) :
    Measurable (fun H : ArchCircuit A ↦ cayleyPath C H θ) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  exact (measurable_cayleyGatePath (C k) θ).comp (measurable_pi_apply k)

/-- The distribution `p_{C(θ)}` of a single Cayley-deformed circuit share (Section 2.2). -/
noncomputable def cayleyLaw (C : ArchCircuit A) (θ : ℝ) : Measure (ArchCircuit A) :=
  (haarMeasure A).map (fun H ↦ cayleyPath C H θ)

theorem cayleyLaw_eq_map (C : ArchCircuit A) (θ : ℝ) :
    cayleyLaw C θ = (haarMeasure A).map (fun H ↦ cayleyPath C H θ) := by
  rfl

instance isProbabilityMeasure_cayleyLaw (C : ArchCircuit A) (θ : ℝ) :
    IsProbabilityMeasure (cayleyLaw C θ) where
  measure_univ := by
    rw [cayleyLaw, Measure.map_apply (measurable_cayleyPath C θ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- The joint distribution `J_{C, θ_1, …, θ_k}` of `(C(θ_1), …, C(θ_k))` (Section 5,
Lemma `lem:tvd`). -/
noncomputable def jointCayleyLaw (C : ArchCircuit A) {k : ℕ} (θs : Fin k → ℝ) :
    Measure (Fin k → ArchCircuit A) :=
  (haarMeasure A).map (fun H j ↦ cayleyPath C H (θs j))

theorem jointCayleyLaw_eq_map (C : ArchCircuit A) {k : ℕ} (θs : Fin k → ℝ) :
    jointCayleyLaw C θs = (haarMeasure A).map (fun H j ↦ cayleyPath C H (θs j)) := by
  rfl

instance isProbabilityMeasure_jointCayleyLaw (C : ArchCircuit A) {k : ℕ} (θs : Fin k → ℝ) :
    IsProbabilityMeasure (jointCayleyLaw C θs) where
  measure_univ := by
    have hm : Measurable (fun (H : ArchCircuit A) (j : Fin k) ↦ cayleyPath C H (θs j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_cayleyPath C (θs j)
    rw [jointCayleyLaw, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- The total Cayley denominator `Q_H(θ) = ∏_k det (1 + θ² h_k²)` associated to the random
Hermitian generators `h_k = f⁻¹(H_k)` (Section 2.2). -/
noncomputable def cayleyDenom (H : ArchCircuit A) (θ : ℝ) : ℝ :=
  ∏ k : Fin m, gateCayleyDenom (H k) θ

theorem cayleyDenom_eq_prod (H : ArchCircuit A) (θ : ℝ) :
    cayleyDenom H θ = ∏ k : Fin m, gateCayleyDenom (H k) θ := by
  rfl

theorem cayleyDenom_zero (H : ArchCircuit A) : cayleyDenom H 0 = 1 := by
  simp [cayleyDenom, gateCayleyDenom_zero]

/-- The degree bound `d(A) = 2 ∑_k 2^{arity_k}` of the numerator polynomial `Q_H(θ) ‖Π C(θ)|ψ⟩‖²`
associated with architecture `A`. -/
def polyDegree (A : CircuitArchitecture n m) : ℕ :=
  2 * ∑ k : Fin m, 2 ^ (A k).arity

theorem polyDegree_eq_two_mul_sum (A : CircuitArchitecture n m) :
    polyDegree A = 2 * ∑ k : Fin m, 2 ^ (A k).arity := by
  rfl

end ArchCircuit

/-- The projective measurement acceptance probability `f_C(|ψ⟩, P) = ‖P C |ψ⟩‖²` (Eq. (3)),
using Mathlib's orthogonal projection `Submodule.starProjection` on `Cslib.Quantum.Qubits n`. -/
noncomputable def outputProb {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (ψ : Cslib.Quantum.Qubits n) (P : Submodule ℂ (Cslib.Quantum.Qubits n)) : ℝ :=
  ‖P.starProjection (C.eval ψ)‖ ^ 2

theorem outputProb_eq_norm_sq {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (ψ : Cslib.Quantum.Qubits n) (P : Submodule ℂ (Cslib.Quantum.Qubits n)) :
    outputProb C ψ P = ‖P.starProjection (C.eval ψ)‖ ^ 2 := by
  rfl

theorem outputProb_nonneg {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (ψ : Cslib.Quantum.Qubits n) (P : Submodule ℂ (Cslib.Quantum.Qubits n)) :
    0 ≤ outputProb C ψ P :=
  sq_nonneg _

theorem outputProb_le_one {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (ψ : Cslib.Quantum.Qubits n) (hψ : ‖ψ‖ = 1)
    (P : Submodule ℂ (Cslib.Quantum.Qubits n)) :
    outputProb C ψ P ≤ 1 := by
  unfold outputProb
  have h1 : ‖P.starProjection (C.eval ψ)‖ ≤ ‖C.eval ψ‖ :=
    P.norm_starProjection_apply_le (C.eval ψ)
  rw [Cslib.Quantum.Circuit.norm_eval, hψ] at h1
  nlinarith [norm_nonneg (P.starProjection (C.eval ψ))]

/-- The density-matrix measurement probability `Tr(C Ψ C† P)` (Remark 1, `main.tex:235-237`). -/
noncomputable def densityOutputProb {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (Ψ P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℂ :=
  ((C.matrix : Matrix _ _ ℂ) * Ψ * star (C.matrix : Matrix _ _ ℂ) * P).trace

theorem densityOutputProb_eq_trace {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (Ψ P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    densityOutputProb C Ψ P =
      ((C.matrix : Matrix _ _ ℂ) * Ψ * star (C.matrix : Matrix _ _ ℂ) * P).trace := by
  rfl

/-! ### Definition 1: Decisional Quantum Function Secret Sharing (`def:qfss`) -/

/-- A `p`-party decisional quantum function secret sharing (QFSS) scheme parameterized by
security parameter `λ : ℕ` (Definition 1, `def:qfss`, `main.tex:374-414`). The dealer holds
private generation state `State λ` (which may be `Unit` when `reconstruct` needs no state) and
distributes shares in `Share λ i` to party `i : Fin (p λ)`. -/
structure QFSSScheme where
  /-- Number of qubits as a function of security parameter `λ`. -/
  qubits : ℕ → ℕ
  /-- Number of parties `p(λ)`. -/
  parties : ℕ → ℕ
  /-- Number of copies `ℓ(λ)` of the input state used by each party in `Eval`. -/
  copies : ℕ → ℕ
  /-- Family of circuits `𝒞_λ` to be secret-shared. -/
  Circ : ℕ → Type
  /-- Mapping a circuit in `𝒞_λ` to its `Cslib.Quantum.Circuit`. -/
  toCircuit : ∀ lam, Circ lam → Cslib.Quantum.Circuit (qubits lam)
  /-- Dealer's private reconstruction state (e.g. `Unit` or Cayley denominator parameters). -/
  State : ℕ → Type
  /-- Share space `S_i` for party `i`. -/
  Share : ∀ lam, Fin (parties lam) → Type
  /-- Measurable space on the dealer state. -/
  [instMeasState : ∀ lam, MeasurableSpace (State lam)]
  /-- Measurable space on each party's share space. -/
  [instMeasShare : ∀ lam i, MeasurableSpace (Share lam i)]
  /-- Randomized generation algorithm `Gen(1^λ, C)` outputting `(state, (C_1, …, C_p))`. -/
  gen : ∀ lam, Circ lam → Measure (State lam × (∀ i : Fin (parties lam), Share lam i))
  /-- Generation outputs a probability distribution. -/
  [instProbGen : ∀ lam C, IsProbabilityMeasure (gen lam C)]
  /-- Evaluation algorithm `Eval(i, C_i, |ψ⟩^{⊗ ℓ}, P)` outputting a distribution over `[0, 1]`. -/
  eval : ∀ lam (i : Fin (parties lam)), Share lam i →
    Cslib.Quantum.Qubits (qubits lam) →
    Submodule ℂ (Cslib.Quantum.Qubits (qubits lam)) → PMF ℝ
  /-- Classical reconstruction algorithm `Rec(state, (y_1, …, y_p))`. -/
  reconstruct : ∀ lam, State lam → (Fin (parties lam) → ℝ) → ℝ

instance QFSSScheme.instMeasurableSpaceState (S : QFSSScheme) (lam : ℕ) :
    MeasurableSpace (S.State lam) :=
  S.instMeasState lam

instance QFSSScheme.instMeasurableSpaceShare (S : QFSSScheme) (lam : ℕ)
    (i : Fin (S.parties lam)) : MeasurableSpace (S.Share lam i) :=
  S.instMeasShare lam i

instance QFSSScheme.instIsProbabilityMeasureGen (S : QFSSScheme) (lam : ℕ) (C : S.Circ lam) :
    IsProbabilityMeasure (S.gen lam C) :=
  S.instProbGen lam C

namespace QFSSScheme

/-- The marginal distribution of the shares `(C_i)_{i ∈ T}` seen by a corrupted subset `T` of
parties in the `IndQFSS_T` game (`algo:ind-qfss`). -/
noncomputable def shareView (S : QFSSScheme) (lam : ℕ) (T : Finset (Fin (S.parties lam)))
    (C : S.Circ lam) : Measure (∀ i : T, S.Share lam i.1) :=
  (S.gen lam C).map fun p i ↦ p.2 i.1

theorem shareView_eq_map (S : QFSSScheme) (lam : ℕ) (T : Finset (Fin (S.parties lam)))
    (C : S.Circ lam) :
    S.shareView lam T C = (S.gen lam C).map fun p (i : T) ↦ p.2 i.1 := by
  rfl

/-- An unbounded (possibly randomized or quantum) adversary in the `IndQFSS_T` game
(`algo:ind-qfss`, `main.tex:395-413`): chooses circuits `(C⁰, C¹)` and a measurable decision
kernel `acceptProb : view → [0, 1]` representing `Pr[b' = 0 | view]`. -/
structure Adversary (S : QFSSScheme) (lam : ℕ) (T : Finset (Fin (S.parties lam))) where
  /-- First challenge circuit `C⁰`. -/
  c0 : S.Circ lam
  /-- Second challenge circuit `C¹`. -/
  c1 : S.Circ lam
  /-- Conditional probability `Pr[b' = 0 | view]` that the adversary guesses `0`. -/
  acceptProb : (∀ i : T, S.Share lam i.1) → ℝ
  /-- Measurability of the adversary's acceptance probability function. -/
  measurable_acceptProb : Measurable acceptProb
  /-- Acceptance probabilities lie in `[0, 1]`. -/
  acceptProb_mem_Icc : ∀ v, acceptProb v ∈ Set.Icc (0 : ℝ) 1

/-- The winning probability `Pr[IndQFSS_T(𝒜) = 0]` (`b ⊕ b' = 0`, i.e., `b' = b`) in Algorithm
`algo:ind-qfss`. -/
noncomputable def indQFSSWinProb (S : QFSSScheme) (lam : ℕ)
    (T : Finset (Fin (S.parties lam))) (adv : S.Adversary lam T) : ℝ :=
  (1 / 2 : ℝ) * (∫ v, adv.acceptProb v ∂(S.shareView lam T adv.c0)) +
    (1 / 2 : ℝ) * (1 - ∫ v, adv.acceptProb v ∂(S.shareView lam T adv.c1))

theorem indQFSSWinProb_eq (S : QFSSScheme) (lam : ℕ)
    (T : Finset (Fin (S.parties lam))) (adv : S.Adversary lam T) :
    S.indQFSSWinProb lam T adv =
      (1 / 2 : ℝ) * (∫ v, adv.acceptProb v ∂(S.shareView lam T adv.c0)) +
        (1 / 2 : ℝ) * (1 - ∫ v, adv.acceptProb v ∂(S.shareView lam T adv.c1)) := by
  rfl

/-- The distinguishing advantage `|Pr[IndQFSS_T(𝒜) = 0] - 1/2|` (Eq. (4), `eq:security`). -/
noncomputable def indQFSSAdvantage (S : QFSSScheme) (lam : ℕ)
    (T : Finset (Fin (S.parties lam))) (adv : S.Adversary lam T) : ℝ≥0 :=
  ⟨|S.indQFSSWinProb lam T adv - 1 / 2|, abs_nonneg _⟩

theorem coe_indQFSSAdvantage (S : QFSSScheme) (lam : ℕ)
    (T : Finset (Fin (S.parties lam))) (adv : S.Adversary lam T) :
    (S.indQFSSAdvantage lam T adv : ℝ) = |S.indQFSSWinProb lam T adv - 1 / 2| := by
  rfl

/-- `t`-party statistical security (Definition 1, Eq. (4)): for every family of corrupted subsets
`T(λ)` of size at most `t` and every unbounded adversary family `𝒜(λ)`, the advantage is
negligible in `λ`. (Clarifying the `|T| < t` vs `|T| ≤ t` typo in `main.tex:408`, matching
Theorem 1, Lemma 2, and Corollary 3.) -/
def StatisticallySecure (S : QFSSScheme) (t : ℕ) : Prop :=
  ∀ (T : ∀ lam, Finset (Fin (S.parties lam))),
    (∀ lam, (T lam).card ≤ t) →
    ∀ (adv : ∀ lam, S.Adversary lam (T lam)),
      Cslib.Crypto.Negligible fun lam ↦ S.indQFSSAdvantage lam (T lam) (adv lam)

theorem statisticallySecure_iff (S : QFSSScheme) (t : ℕ) :
    S.StatisticallySecure t ↔
      ∀ (T : ∀ lam, Finset (Fin (S.parties lam))),
        (∀ lam, (T lam).card ≤ t) →
        ∀ (adv : ∀ lam, S.Adversary lam (T lam)),
          Cslib.Crypto.Negligible fun lam ↦ S.indQFSSAdvantage lam (T lam) (adv lam) := by
  rfl

/-- The conditional probability (given dealer state `st` and shares `sh`) that the parties'
independent evaluations `(y_1, …, y_p)` reconstruct `‖P C |ψ⟩‖²` within error `η`. -/
noncomputable def condSuccessProb (S : QFSSScheme) (lam : ℕ) (C : S.Circ lam)
    (ψ : Cslib.Quantum.Qubits (S.qubits lam))
    (P : Submodule ℂ (Cslib.Quantum.Qubits (S.qubits lam))) (η : ℝ)
    (p : S.State lam × (∀ i : Fin (S.parties lam), S.Share lam i)) : ℝ≥0∞ :=
  (Measure.pi fun i : Fin (S.parties lam) ↦ (S.eval lam i (p.2 i) ψ P).toMeasure)
    {y | |S.reconstruct lam p.1 y - outputProb (S.toCircuit lam C) ψ P| ≤ η}

theorem condSuccessProb_eq (S : QFSSScheme) (lam : ℕ) (C : S.Circ lam)
    (ψ : Cslib.Quantum.Qubits (S.qubits lam))
    (P : Submodule ℂ (Cslib.Quantum.Qubits (S.qubits lam))) (η : ℝ)
    (p : S.State lam × (∀ i : Fin (S.parties lam), S.Share lam i)) :
    S.condSuccessProb lam C ψ P η p =
      (Measure.pi fun i : Fin (S.parties lam) ↦ (S.eval lam i (p.2 i) ψ P).toMeasure)
        {y | |S.reconstruct lam p.1 y - outputProb (S.toCircuit lam C) ψ P| ≤ η} := by
  rfl

/-- The overall correctness failure probability `Pr[|Rec(y_1, …, y_p) - ‖P C |ψ⟩‖²| > η]`
integrated over `Gen(1^λ, C)` and independent `Eval` runs (Definition 1). -/
noncomputable def failProb (S : QFSSScheme) (lam : ℕ) (C : S.Circ lam)
    (ψ : Cslib.Quantum.Qubits (S.qubits lam))
    (P : Submodule ℂ (Cslib.Quantum.Qubits (S.qubits lam))) (η : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, (1 - S.condSuccessProb lam C ψ P η p) ∂(S.gen lam C)

theorem failProb_eq_lintegral (S : QFSSScheme) (lam : ℕ) (C : S.Circ lam)
    (ψ : Cslib.Quantum.Qubits (S.qubits lam))
    (P : Submodule ℂ (Cslib.Quantum.Qubits (S.qubits lam))) (η : ℝ) :
    S.failProb lam C ψ P η =
      ∫⁻ p, (1 - S.condSuccessProb lam C ψ P η p) ∂(S.gen lam C) := by
  rfl

/-- `η`-correctness of a QFSS scheme (Definition 1, `main.tex:387-391`): for every sequence of
circuits, unit states, and projectors, the reconstruction failure probability is negligible in
`λ`. -/
def Correct (S : QFSSScheme) (η : ℝ) : Prop :=
  ∀ (C : ∀ lam, S.Circ lam)
    (ψ : ∀ lam, Cslib.Quantum.Qubits (S.qubits lam))
    (_ : ∀ lam, ‖ψ lam‖ = 1)
    (P : ∀ lam, Submodule ℂ (Cslib.Quantum.Qubits (S.qubits lam))),
    Cslib.Crypto.Negligible fun lam ↦ (S.failProb lam (C lam) (ψ lam) (P lam) η).toNNReal

theorem correct_iff (S : QFSSScheme) (η : ℝ) :
    S.Correct η ↔
      ∀ (C : ∀ lam, S.Circ lam)
        (ψ : ∀ lam, Cslib.Quantum.Qubits (S.qubits lam))
        (_ : ∀ lam, ‖ψ lam‖ = 1)
        (P : ∀ lam, Submodule ℂ (Cslib.Quantum.Qubits (S.qubits lam))),
        Cslib.Crypto.Negligible fun lam ↦ (S.failProb lam (C lam) (ψ lam) (P lam) η).toNNReal := by
  rfl

/-- A `(p, t, ℓ, η)` statistically secure decisional QFSS scheme (Definition 1, `def:qfss`). -/
def IsStatQFSS (S : QFSSScheme) (t : ℕ) (η : ℝ) : Prop :=
  S.Correct η ∧ S.StatisticallySecure t

theorem isStatQFSS_iff (S : QFSSScheme) (t : ℕ) (η : ℝ) :
    S.IsStatQFSS t η ↔ S.Correct η ∧ S.StatisticallySecure t := by
  rfl

end QFSSScheme

/-! ### Algorithms 1, 2, 3: The Cayley-Path QFSS Construction -/

/-- The interpolation node `θ_i = 1 - (i + 1) Δ` for party `i : Fin p` (Algorithms 1 & 3). -/
def cayleyNode (Δ : ℝ) (i : ℕ) : ℝ :=
  1 - ((i + 1 : ℕ) : ℝ) * Δ

theorem cayleyNode_eq (Δ : ℝ) (i : ℕ) :
    cayleyNode Δ i = 1 - ((i + 1 : ℕ) : ℝ) * Δ := by
  rfl

/-- Algorithm 1 (`algo:gen`): given security parameter `λ` (via step `Δ`), circuit `C`, and
party count `p`, sample `H ~ ℋ_A` and output `(H, fun i ↦ C(1 - (i + 1) Δ))`. -/
noncomputable def cayleyGen {n m : ℕ} (A : CircuitArchitecture n m) (p : ℕ) (Δ : ℝ)
    (C : ArchCircuit A) : Measure (ArchCircuit A × (Fin p → ArchCircuit A)) :=
  (ArchCircuit.haarMeasure A).map fun H ↦ (H, fun i : Fin p ↦ C.cayleyPath H (cayleyNode Δ i.1))

theorem cayleyGen_eq_map {n m : ℕ} (A : CircuitArchitecture n m) (p : ℕ) (Δ : ℝ)
    (C : ArchCircuit A) :
    cayleyGen A p Δ C = (ArchCircuit.haarMeasure A).map
      fun H ↦ (H, fun i : Fin p ↦ C.cayleyPath H (cayleyNode Δ i.1)) := by
  rfl

/-- A Bernoulli probability mass function on `Bool` with parameter `q ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  ⟨fun b ↦ cond b (ENNReal.ofReal q) (ENNReal.ofReal (1 - q)), by
    have hsum : ∑ b : Bool, cond b (ENNReal.ofReal q) (ENNReal.ofReal (1 - q)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false, ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1),
        add_sub_cancel, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

theorem bernoulliPMF_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliPMF q hq0 hq1 true = ENNReal.ofReal q := by
  rfl

theorem bernoulliPMF_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliPMF q hq0 hq1 false = ENNReal.ofReal (1 - q) := by
  rfl

/-- Algorithm 2 (`algo:eval`, with the loop typo `∑_{j=1}^i` corrected to `∑_{j=1}^ℓ`):
run `ℓ` independent projective measurements with acceptance probability `q ∈ [0, 1]` and output
the empirical frequency `(1 / ℓ) ∑_{j=1}^ℓ b_j`. -/
noncomputable def bernoulliAvgPMF (ℓ : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF ℝ :=
  (Cslib.Probability.PMF.pi fun _ : Fin ℓ ↦ bernoulliPMF q hq0 hq1).map fun ω ↦
    (∑ j : Fin ℓ, if ω j then (1 : ℝ) else 0) / (ℓ : ℝ)

theorem bernoulliAvgPMF_eq_map (ℓ : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliAvgPMF ℓ q hq0 hq1 =
      (Cslib.Probability.PMF.pi fun _ : Fin ℓ ↦ bernoulliPMF q hq0 hq1).map fun ω ↦
        (∑ j : Fin ℓ, if ω j then (1 : ℝ) else 0) / (ℓ : ℝ) := by
  rfl

/-- Algorithm 2 (`algo:eval`) instantiated on a share circuit `C_i`, state `ψ`, and projector `P`.
If `‖ψ‖ ≠ 1` so `outputProb` leaves `[0, 1]`, clamps the Bernoulli parameter to `[0, 1]`. -/
noncomputable def cayleyEvalPMF {n m : ℕ} {A : CircuitArchitecture n m} (ℓ : ℕ)
    (C_i : ArchCircuit A) (ψ : Cslib.Quantum.Qubits n)
    (P : Submodule ℂ (Cslib.Quantum.Qubits n)) : PMF ℝ :=
  let q := max 0 (min 1 (outputProb C_i.toCircuit ψ P))
  bernoulliAvgPMF ℓ q (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))

theorem cayleyEvalPMF_eq_of_norm_eq_one {n m : ℕ} {A : CircuitArchitecture n m} (ℓ : ℕ)
    (C_i : ArchCircuit A) (ψ : Cslib.Quantum.Qubits n) (hψ : ‖ψ‖ = 1)
    (P : Submodule ℂ (Cslib.Quantum.Qubits n)) :
    cayleyEvalPMF ℓ C_i ψ P =
      bernoulliAvgPMF ℓ (outputProb C_i.toCircuit ψ P)
        (outputProb_nonneg C_i.toCircuit ψ P) (outputProb_le_one C_i.toCircuit ψ hψ P) := by
  have h1 : min 1 (outputProb C_i.toCircuit ψ P) = outputProb C_i.toCircuit ψ P :=
    min_eq_right (outputProb_le_one C_i.toCircuit ψ hψ P)
  have h2 : max 0 (min 1 (outputProb C_i.toCircuit ψ P)) = outputProb C_i.toCircuit ψ P := by
    rw [h1, max_eq_right (outputProb_nonneg C_i.toCircuit ψ P)]
  unfold cayleyEvalPMF
  simp only [h2]

/-- Raw Algorithm 3 (`algo:rec`): Lagrange interpolation of `(1 - (i + 1) Δ, y_i)` over all `p`
parties evaluated at `θ = 0`, without denominator rescaling. -/
noncomputable def cayleyRecRaw (p : ℕ) (Δ : ℝ) (y : Fin p → ℝ) : ℝ :=
  (Lagrange.interpolate Finset.univ (fun i : Fin p ↦ cayleyNode Δ i.1) y).eval 0

theorem cayleyRecRaw_eq_eval (p : ℕ) (Δ : ℝ) (y : Fin p → ℝ) :
    cayleyRecRaw p Δ y =
      (Lagrange.interpolate Finset.univ (fun i : Fin p ↦ cayleyNode Δ i.1) y).eval 0 := by
  rfl

/-- Denominator-rescaled Algorithm 3 (`algo:rec`, implementing Section 2.2 `main.tex:349`):
uses the first `k` parties (with `k ≤ p`), rescales each estimate `y_i` by the dealer's known
Cayley denominator `Q_H(θ_i)`, interpolates the resulting polynomial of degree `< k`, and
evaluates at `θ = 0` (where `Q_H(0) = 1`). -/
noncomputable def cayleyRec {n m : ℕ} {A : CircuitArchitecture n m} (p k : ℕ) (hk : k ≤ p)
    (Δ : ℝ) (H : ArchCircuit A) (y : Fin p → ℝ) : ℝ :=
  let nodes : Fin k → ℝ := fun i ↦ cayleyNode Δ i.1
  let vals : Fin k → ℝ := fun i ↦
    H.cayleyDenom (nodes i) * y ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  (Lagrange.interpolate Finset.univ nodes vals).eval 0

theorem cayleyRec_eq_eval {n m : ℕ} {A : CircuitArchitecture n m} (p k : ℕ) (hk : k ≤ p)
    (Δ : ℝ) (H : ArchCircuit A) (y : Fin p → ℝ) :
    cayleyRec p k hk Δ H y =
      (Lagrange.interpolate Finset.univ (fun i : Fin k ↦ cayleyNode Δ i.1)
        (fun i : Fin k ↦ H.cayleyDenom (cayleyNode Δ i.1) *
          y ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)).eval 0 := by
  rfl

/-- At `y = 0`, raw reconstruction returns `0` (`main.tex:703`). -/
theorem cayleyRecRaw_zero (p : ℕ) (Δ : ℝ) :
    cayleyRecRaw p Δ 0 = 0 := by
  simp [cayleyRecRaw]

/-- At `y = 0`, denominator-rescaled reconstruction also returns `0` (`main.tex:703`). -/
theorem cayleyRec_zero {n m : ℕ} {A : CircuitArchitecture n m} (p k : ℕ) (hk : k ≤ p)
    (Δ : ℝ) (H : ArchCircuit A) :
    cayleyRec p k hk Δ H 0 = 0 := by
  simp [cayleyRec]

/-- Assemble the Cayley-path QFSS scheme (Algorithms 1–3) as a `QFSSScheme` for an architecture
family `A lam`, party count `p lam`, degree cutoff `k lam ≤ p lam`, step size `Δ lam`, and
measurement count `ℓ lam`. -/
@[expose]
noncomputable def cayleyQFSSScheme
    (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam))
    (Δ : ℕ → ℝ) (ℓ : ℕ → ℕ) : QFSSScheme where
  qubits := n
  parties := p
  copies := ℓ
  Circ := fun lam ↦ ArchCircuit (A lam)
  toCircuit := fun _ C ↦ C.toCircuit
  State := fun lam ↦ ArchCircuit (A lam)
  Share := fun lam _ ↦ ArchCircuit (A lam)
  gen := fun lam C ↦ cayleyGen (A lam) (p lam) (Δ lam) C
  instProbGen := fun lam C ↦ by
    unfold cayleyGen
    have hm : Measurable (fun H : ArchCircuit (A lam) ↦
        (H, fun i : Fin (p lam) ↦ C.cayleyPath H (cayleyNode (Δ lam) i.1))) :=
      measurable_id.prodMk (measurable_pi_iff.mpr fun i ↦
        ArchCircuit.measurable_cayleyPath C (cayleyNode (Δ lam) i.1))
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  eval := fun lam _ C_i ψ P ↦ cayleyEvalPMF (ℓ lam) C_i ψ P
  reconstruct := fun lam H y ↦ cayleyRec (p lam) (k lam) (hk lam) (Δ lam) H y

@[simp]
theorem cayleyQFSSScheme_qubits (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam)) (Δ : ℕ → ℝ) (ℓ : ℕ → ℕ) :
    (cayleyQFSSScheme n m p k hk A Δ ℓ).qubits = n := by
  rfl

@[simp]
theorem cayleyQFSSScheme_parties (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam)) (Δ : ℕ → ℝ) (ℓ : ℕ → ℕ) :
    (cayleyQFSSScheme n m p k hk A Δ ℓ).parties = p := by
  rfl

@[simp]
theorem cayleyQFSSScheme_copies (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam)) (Δ : ℕ → ℝ) (ℓ : ℕ → ℕ) :
    (cayleyQFSSScheme n m p k hk A Δ ℓ).copies = ℓ := by
  rfl

theorem cayleyQFSSScheme_gen (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam)) (Δ : ℕ → ℝ) (ℓ : ℕ → ℕ)
    (lam : ℕ) (C : ArchCircuit (A lam)) :
    (cayleyQFSSScheme n m p k hk A Δ ℓ).gen lam C = cayleyGen (A lam) (p lam) (Δ lam) C := by
  rfl

theorem cayleyQFSSScheme_eval (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam)) (Δ : ℕ → ℝ) (ℓ : ℕ → ℕ)
    (lam : ℕ) (i : Fin (p lam)) (C_i : ArchCircuit (A lam))
    (ψ : Cslib.Quantum.Qubits (n lam)) (P : Submodule ℂ (Cslib.Quantum.Qubits (n lam))) :
    (cayleyQFSSScheme n m p k hk A Δ ℓ).eval lam i C_i ψ P = cayleyEvalPMF (ℓ lam) C_i ψ P := by
  rfl

theorem cayleyQFSSScheme_reconstruct (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam)) (Δ : ℕ → ℝ) (ℓ : ℕ → ℕ)
    (lam : ℕ) (H : ArchCircuit (A lam)) (y : Fin (p lam) → ℝ) :
    (cayleyQFSSScheme n m p k hk A Δ ℓ).reconstruct lam H y =
      cayleyRec (p lam) (k lam) (hk lam) (Δ lam) H y := by
  rfl

end Papers.arxiv_2501_18928
