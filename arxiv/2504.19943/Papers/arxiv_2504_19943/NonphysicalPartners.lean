module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, "SUSY hierarchies of Jaynes-Cummings Hamiltonians with different detuning parameters",
   arXiv:2504.19943v2, https://arxiv.org/abs/2504.19943v2, DOI:
   https://doi.org/10.1088/1402-4896/adf5fd. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19943.AntiJaynesCummings

/-!
# Detuned Jaynes-Cummings Partner Hamiltonians via Nonphysical Seed States: Operators & Darboux

Formalizes the operators, seed matrices, matrix Darboux intertwining relations, and unitary
equivalences of Section 5.1 ("JC Hamiltonian partners by two nonphysical states") of
`arXiv:2504.19943v2`: triangular intertwiners `L₁`, `L₂` from nonphysical seed pairs
`(Φ₀⁺, Φ_{-1}⁻)` and `(Φ₀⁺, Φ_{-1}⁺)` of `H_JC(δ, λ)`, detuned partner Hamiltonians
`\widetilde H_JC^{(1)} = H_JC(√(δ² - λ²)) - I` and
`\widetilde H_aJC^{(1)} = H_JC(-√(δ² - λ²)) - I` via `darboux_intertwine`, and the unitary
equivalence `T \widetilde H_aJC^{(1)} T⁻¹ = H_aJC(√(δ² - λ²)) - I`.

## Main declarations

* Parametric upper-triangular intertwiners: `upperTriIntertwinerSchwartz`,
  `upperTriIntertwinerSmooth`, `upperTriAdjointSchwartz`, `upperTriAdjointSmooth`.
* Option 1 (Eqs (5.1)–(5.4)): `nonphysK1`, `nonphysPartner1SchwartzOp`,
  `nonphysPartner1SmoothOp`, `nonphysIntertwiner1Schwartz`, `nonphysIntertwiner1Smooth`,
  `nonphysAdjointIntertwiner1Schwartz`, `nonphysAdjointIntertwiner1Smooth`, `nonphysSeedMat1`,
  `nonphys1_darboux_intertwine`.
* Option 2 (Eqs (5.10)–(5.14)): `nonphysK2`, `nonphysPartner2SchwartzOp`,
  `nonphysPartner2SmoothOp`, `nonphysIntertwiner2Schwartz`, `nonphysIntertwiner2Smooth`,
  `nonphysAdjointIntertwiner2Schwartz`, `nonphysAdjointIntertwiner2Smooth`, `nonphysSeedMat2`,
  `nonphys2_darboux_intertwine`, `nonphysEquivMat`, `nonphysEquiv_conj_nonphysPartner2SchwartzOp`.

## Source correspondence

* Section 5.1 (`25_JC_13august_arxiv_V2.tex`, lines 693–731 and 913–963):
  * Eqs (5.1)–(5.4): `nonphysK1`, `nonphysIntertwiner1Schwartz`,
    `nonphysPartner1SchwartzOp`, `nonphysSeedMat1`, `nonphys1_darboux_intertwine`.
  * Eqs (5.10)–(5.14): `nonphysK2`,
    `nonphysIntertwiner2Schwartz`, `nonphysPartner2SchwartzOp`, `nonphysSeedMat2`,
    `nonphys2_darboux_intertwine`, `nonphysEquivMat`,
    `nonphysEquiv_conj_nonphysPartner2SchwartzOp`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Matrix SchwartzMap SmoothMap TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2504_19943

/-! ### 1. Option 1 & Option 2 Intertwiners and Partner Hamiltonians (Eqs. (5.2)–(5.4), (5.11)) -/

section Operators

/-- Parametric upper-triangular intertwiner `(a⁺, c; 0, a⁺)` on `SpinorSchwartz`. -/
def upperTriIntertwinerSchwartz (c : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 creatSchwartzCLM ((c : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) 0 creatSchwartzCLM)
/-- Parametric upper-triangular intertwiner `(a⁺, c; 0, a⁺)` on `SpinorSmooth Ω`. -/
def upperTriIntertwinerSmooth (Ω : Opens ℝ) (c : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (mat2 (creatSmoothCLM Ω)
    ((c : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) 0 (creatSmoothCLM Ω))
/-- Parametric lower-triangular adjoint intertwiner `(a⁻, 0; c, a⁻)` on `SpinorSchwartz`. -/
def upperTriAdjointSchwartz (c : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 annihSchwartzCLM 0 ((c : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) annihSchwartzCLM)
/-- Parametric lower-triangular adjoint intertwiner `(a⁻, 0; c, a⁻)` on `SpinorSmooth Ω`. -/
def upperTriAdjointSmooth (Ω : Opens ℝ) (c : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (mat2 (annihSmoothCLM Ω) 0
    ((c : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) (annihSmoothCLM Ω))

@[simp] theorem upperTriIntertwinerSchwartz_zero (c : ℝ) (u : SpinorSchwartz) :
    upperTriIntertwinerSchwartz c u 0 = creatSchwartzCLM (u 0) + (c : ℂ) • u 1 := by
  simp [upperTriIntertwinerSchwartz, matOpCLM_apply, Fin.sum_univ_two]
@[simp] theorem upperTriIntertwinerSchwartz_one (c : ℝ) (u : SpinorSchwartz) :
    upperTriIntertwinerSchwartz c u 1 = creatSchwartzCLM (u 1) := by
  simp [upperTriIntertwinerSchwartz, matOpCLM_apply, Fin.sum_univ_two]
@[simp] theorem upperTriIntertwinerSmooth_zero (Ω : Opens ℝ) (c : ℝ) (u : SpinorSmooth Ω) :
    upperTriIntertwinerSmooth Ω c u 0 = creatSmoothCLM Ω (u 0) + (c : ℂ) • u 1 := by
  simp [upperTriIntertwinerSmooth, matOpCLM_apply, Fin.sum_univ_two]
@[simp] theorem upperTriIntertwinerSmooth_one (Ω : Opens ℝ) (c : ℝ) (u : SpinorSmooth Ω) :
    upperTriIntertwinerSmooth Ω c u 1 = creatSmoothCLM Ω (u 1) := by
  simp [upperTriIntertwinerSmooth, matOpCLM_apply, Fin.sum_univ_two]
@[simp] theorem upperTriAdjointSchwartz_zero (c : ℝ) (u : SpinorSchwartz) :
    upperTriAdjointSchwartz c u 0 = annihSchwartzCLM (u 0) := by
  simp [upperTriAdjointSchwartz, matOpCLM_apply, Fin.sum_univ_two]
@[simp] theorem upperTriAdjointSchwartz_one (c : ℝ) (u : SpinorSchwartz) :
    upperTriAdjointSchwartz c u 1 = (c : ℂ) • u 0 + annihSchwartzCLM (u 1) := by
  simp [upperTriAdjointSchwartz, matOpCLM_apply, Fin.sum_univ_two]
@[simp] theorem upperTriAdjointSmooth_zero (Ω : Opens ℝ) (c : ℝ) (u : SpinorSmooth Ω) :
    upperTriAdjointSmooth Ω c u 0 = annihSmoothCLM Ω (u 0) := by
  simp [upperTriAdjointSmooth, matOpCLM_apply, Fin.sum_univ_two]
@[simp] theorem upperTriAdjointSmooth_one (Ω : Opens ℝ) (c : ℝ) (u : SpinorSmooth Ω) :
    upperTriAdjointSmooth Ω c u 1 = (c : ℂ) • u 0 + annihSmoothCLM Ω (u 1) := by
  simp [upperTriAdjointSmooth, matOpCLM_apply, Fin.sum_univ_two]
private lemma toSpinorSmoothTopCLM_upperTriIntertwinerSchwartz (c : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (upperTriIntertwinerSchwartz c u) =
      upperTriIntertwinerSmooth ⊤ c (toSpinorSmoothTopCLM u) := funext fun i ↦ by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [toSpinorSmoothTopCLM_apply, map_add]
private lemma toSpinorSmoothTopCLM_upperTriAdjointSchwartz (c : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (upperTriAdjointSchwartz c u) =
      upperTriAdjointSmooth ⊤ c (toSpinorSmoothTopCLM u) := funext fun i ↦ by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [toSpinorSmoothTopCLM_apply, map_add]
private lemma jcSchwartzOp_sub_id_eq_matOpCLM (R lam : ℝ) :
    jcSchwartzOp (R : ℂ) (lam : ℂ) - ContinuousLinearMap.id ℂ SpinorSchwartz =
      matOpCLM (mat2
        (antiNumberSchwartzCLM + ((R - 1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
        ((lam : ℂ) • annihSchwartzCLM) ((lam : ℂ) • creatSchwartzCLM)
        (numberSchwartzCLM - ((1 + R : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by
  ext1 u; refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [sub_apply, Pi.sub_apply, ContinuousLinearMap.id_apply, jcSchwartzOp_apply_zero,
        jcSchwartzOp_apply_one, matOpCLM_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10,
        mat2_11, add_apply, smul_apply]
      ext x; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; push_cast; ring
/-- First nonphysical-seed triangular coupling constant `K₁ = (-δ + √(δ² - λ²)) / λ`. -/
def nonphysK1 (δ lam : ℝ) : ℝ := (-δ + Real.sqrt (δ ^ 2 - lam ^ 2)) / lam
theorem nonphysK1_def (δ lam : ℝ) :
    nonphysK1 δ lam = (-δ + Real.sqrt (δ ^ 2 - lam ^ 2)) / lam := rfl
/-- Defining identity `λ K₁ = -δ + √(δ² - λ²)` for `λ ≠ 0`. -/
theorem mul_nonphysK1 (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    lam * nonphysK1 δ lam = -δ + Real.sqrt (δ ^ 2 - lam ^ 2) := by
  rw [nonphysK1_def, mul_div_cancel₀ _ hlam]
/-- Positive-detuning partner Hamiltonian `\widetilde H_JC^{(1)} = H_JC(√(δ² - λ²)) - I`
on `SpinorSchwartz`. -/
def nonphysPartner1SchwartzOp (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  jcSchwartzOp (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ) -
    ContinuousLinearMap.id ℂ SpinorSchwartz
theorem nonphysPartner1SchwartzOp_def (δ lam : ℝ) : nonphysPartner1SchwartzOp δ lam =
    jcSchwartzOp (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ) -
      ContinuousLinearMap.id ℂ SpinorSchwartz := rfl
@[simp, grind =] theorem nonphysPartner1SchwartzOp_apply_zero (δ lam : ℝ) (u : SpinorSchwartz) :
    nonphysPartner1SchwartzOp δ lam u 0 = antiNumberSchwartzCLM (u 0) +
      (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) • u 0 + (lam : ℂ) • annihSchwartzCLM (u 1) - u 0 := by
  simp [nonphysPartner1SchwartzOp_def]
@[simp, grind =] theorem nonphysPartner1SchwartzOp_apply_one (δ lam : ℝ) (u : SpinorSchwartz) :
    nonphysPartner1SchwartzOp δ lam u 1 = (lam : ℂ) • creatSchwartzCLM (u 0) +
      (numberSchwartzCLM (u 1) - (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) • u 1) - u 1 := by
  simp [nonphysPartner1SchwartzOp_def]
/-- Explicit `2 × 2` operator-matrix form of `\widetilde H_JC^{(1)}` on `SpinorSchwartz`. -/
theorem nonphysPartner1SchwartzOp_eq_matOpCLM (δ lam : ℝ) : nonphysPartner1SchwartzOp δ lam =
    matOpCLM (mat2 (antiNumberSchwartzCLM +
        ((Real.sqrt (δ ^ 2 - lam ^ 2) - 1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      ((lam : ℂ) • annihSchwartzCLM) ((lam : ℂ) • creatSchwartzCLM) (numberSchwartzCLM -
        ((1 + Real.sqrt (δ ^ 2 - lam ^ 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) :=
  jcSchwartzOp_sub_id_eq_matOpCLM (Real.sqrt (δ ^ 2 - lam ^ 2)) lam
/-- Positive-detuning partner Hamiltonian `\widetilde H_JC^{(1)} = H_JC(√(δ² - λ²)) - I`
on `SpinorSmooth Ω`. -/
def nonphysPartner1SmoothOp (Ω : Opens ℝ) (δ lam : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  jcSmoothOp Ω (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ) -
    ContinuousLinearMap.id ℂ (SpinorSmooth Ω)
theorem nonphysPartner1SmoothOp_def (Ω : Opens ℝ) (δ lam : ℝ) : nonphysPartner1SmoothOp Ω δ lam =
    jcSmoothOp Ω (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ) -
      ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := rfl
@[simp, grind =] theorem nonphysPartner1SmoothOp_apply_zero (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysPartner1SmoothOp Ω δ lam u 0 = antiNumberSmoothCLM Ω (u 0) +
      (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) • u 0 + (lam : ℂ) • annihSmoothCLM Ω (u 1) - u 0 := by
  simp [nonphysPartner1SmoothOp_def]
@[simp, grind =] theorem nonphysPartner1SmoothOp_apply_one (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysPartner1SmoothOp Ω δ lam u 1 =
      (lam : ℂ) • creatSmoothCLM Ω (u 0) +
        (numberSmoothCLM Ω (u 1) - (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) • u 1) - u 1 := by
  simp [nonphysPartner1SmoothOp_def]
@[simp] theorem toSpinorSmoothTopCLM_nonphysPartner1SchwartzOp (δ lam : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (nonphysPartner1SchwartzOp δ lam u) =
      nonphysPartner1SmoothOp ⊤ δ lam (toSpinorSmoothTopCLM u) := by
  simp [nonphysPartner1SchwartzOp_def, nonphysPartner1SmoothOp_def]
/-- Upper-triangular intertwining operator `L₁ = (a⁺, K₁; 0, a⁺)` on `SpinorSchwartz`. -/
def nonphysIntertwiner1Schwartz (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  upperTriIntertwinerSchwartz (nonphysK1 δ lam)
theorem nonphysIntertwiner1Schwartz_def (δ lam : ℝ) : nonphysIntertwiner1Schwartz δ lam =
    matOpCLM (mat2 creatSchwartzCLM ((nonphysK1 δ lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) 0
      creatSchwartzCLM) := rfl
@[simp, grind =] theorem nonphysIntertwiner1Schwartz_apply_zero (δ lam : ℝ) (u : SpinorSchwartz) :
    nonphysIntertwiner1Schwartz δ lam u 0 = creatSchwartzCLM (u 0) + (nonphysK1 δ lam : ℂ) • u 1 :=
  upperTriIntertwinerSchwartz_zero _ u
@[simp, grind =] theorem nonphysIntertwiner1Schwartz_apply_one (δ lam : ℝ) (u : SpinorSchwartz) :
    nonphysIntertwiner1Schwartz δ lam u 1 = creatSchwartzCLM (u 1) :=
  upperTriIntertwinerSchwartz_one _ u
/-- Upper-triangular intertwining operator `L₁ = (a⁺, K₁; 0, a⁺)` on `SpinorSmooth Ω`. -/
def nonphysIntertwiner1Smooth (Ω : Opens ℝ) (δ lam : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  upperTriIntertwinerSmooth Ω (nonphysK1 δ lam)
theorem nonphysIntertwiner1Smooth_def (Ω : Opens ℝ) (δ lam : ℝ) :
    nonphysIntertwiner1Smooth Ω δ lam = matOpCLM (mat2 (creatSmoothCLM Ω)
      ((nonphysK1 δ lam : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) 0 (creatSmoothCLM Ω)) :=
  rfl
@[simp, grind =] theorem nonphysIntertwiner1Smooth_apply_zero (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysIntertwiner1Smooth Ω δ lam u 0 =
      creatSmoothCLM Ω (u 0) + (nonphysK1 δ lam : ℂ) • u 1 := upperTriIntertwinerSmooth_zero Ω _ u
@[simp, grind =] theorem nonphysIntertwiner1Smooth_apply_one (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysIntertwiner1Smooth Ω δ lam u 1 = creatSmoothCLM Ω (u 1) :=
  upperTriIntertwinerSmooth_one Ω _ u
@[simp] theorem toSpinorSmoothTopCLM_nonphysIntertwiner1Schwartz (δ lam : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (nonphysIntertwiner1Schwartz δ lam u) =
      nonphysIntertwiner1Smooth ⊤ δ lam (toSpinorSmoothTopCLM u) :=
  toSpinorSmoothTopCLM_upperTriIntertwinerSchwartz _ u
/-- Formal adjoint `L₁⁺ = (a⁻, 0; K₁, a⁻)` of `L₁` on `SpinorSchwartz`. -/
def nonphysAdjointIntertwiner1Schwartz (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  upperTriAdjointSchwartz (nonphysK1 δ lam)
theorem nonphysAdjointIntertwiner1Schwartz_def (δ lam : ℝ) :
    nonphysAdjointIntertwiner1Schwartz δ lam = matOpCLM (mat2 annihSchwartzCLM 0
      ((nonphysK1 δ lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) annihSchwartzCLM) := rfl
@[simp, grind =] theorem nonphysAdjointIntertwiner1Schwartz_apply_zero (δ lam : ℝ)
    (u : SpinorSchwartz) : nonphysAdjointIntertwiner1Schwartz δ lam u 0 = annihSchwartzCLM (u 0) :=
  upperTriAdjointSchwartz_zero _ u
@[simp, grind =] theorem nonphysAdjointIntertwiner1Schwartz_apply_one (δ lam : ℝ)
    (u : SpinorSchwartz) : nonphysAdjointIntertwiner1Schwartz δ lam u 1 =
      (nonphysK1 δ lam : ℂ) • u 0 + annihSchwartzCLM (u 1) := upperTriAdjointSchwartz_one _ u
/-- Formal adjoint `L₁⁺ = (a⁻, 0; K₁, a⁻)` of `L₁` on `SpinorSmooth Ω`. -/
def nonphysAdjointIntertwiner1Smooth (Ω : Opens ℝ) (δ lam : ℝ) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω := upperTriAdjointSmooth Ω (nonphysK1 δ lam)
theorem nonphysAdjointIntertwiner1Smooth_def (Ω : Opens ℝ) (δ lam : ℝ) :
    nonphysAdjointIntertwiner1Smooth Ω δ lam = matOpCLM (mat2 (annihSmoothCLM Ω) 0
      ((nonphysK1 δ lam : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) (annihSmoothCLM Ω)) :=
  rfl
@[simp, grind =] theorem nonphysAdjointIntertwiner1Smooth_apply_zero (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysAdjointIntertwiner1Smooth Ω δ lam u 0 = annihSmoothCLM Ω (u 0) :=
  upperTriAdjointSmooth_zero Ω _ u
@[simp, grind =] theorem nonphysAdjointIntertwiner1Smooth_apply_one (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysAdjointIntertwiner1Smooth Ω δ lam u 1 =
      (nonphysK1 δ lam : ℂ) • u 0 + annihSmoothCLM Ω (u 1) := upperTriAdjointSmooth_one Ω _ u
@[simp] theorem toSpinorSmoothTopCLM_nonphysAdjointIntertwiner1Schwartz (δ lam : ℝ)
    (u : SpinorSchwartz) : toSpinorSmoothTopCLM (nonphysAdjointIntertwiner1Schwartz δ lam u) =
      nonphysAdjointIntertwiner1Smooth ⊤ δ lam (toSpinorSmoothTopCLM u) :=
  toSpinorSmoothTopCLM_upperTriAdjointSchwartz _ u
/-- Second nonphysical-seed triangular coupling constant `K₂⁺ = (δ + √(δ² - λ²)) / λ`. -/
def nonphysK2 (δ lam : ℝ) : ℝ := (δ + Real.sqrt (δ ^ 2 - lam ^ 2)) / lam
theorem nonphysK2_def (δ lam : ℝ) : nonphysK2 δ lam = (δ + Real.sqrt (δ ^ 2 - lam ^ 2)) / lam := rfl
/-- Defining identity `λ K₂⁺ = δ + √(δ² - λ²)` for `λ ≠ 0`. -/
theorem mul_nonphysK2 (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    lam * nonphysK2 δ lam = δ + Real.sqrt (δ ^ 2 - lam ^ 2) := by
  rw [nonphysK2_def, mul_div_cancel₀ _ hlam]
/-- Negative-detuning partner Hamiltonian `\widetilde H_aJC^{(1)} = H_JC(-√(δ² - λ²)) - I`
on `SpinorSchwartz`. -/
def nonphysPartner2SchwartzOp (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  jcSchwartzOp (-Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ) -
    ContinuousLinearMap.id ℂ SpinorSchwartz
theorem nonphysPartner2SchwartzOp_def (δ lam : ℝ) : nonphysPartner2SchwartzOp δ lam =
    jcSchwartzOp (-Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ) -
      ContinuousLinearMap.id ℂ SpinorSchwartz := rfl
@[simp, grind =] theorem nonphysPartner2SchwartzOp_apply_zero (δ lam : ℝ) (u : SpinorSchwartz) :
    nonphysPartner2SchwartzOp δ lam u 0 = antiNumberSchwartzCLM (u 0) +
      (-(Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ)) • u 0 + (lam : ℂ) • annihSchwartzCLM (u 1) - u 0 := by
  simp [nonphysPartner2SchwartzOp_def]
@[simp, grind =] theorem nonphysPartner2SchwartzOp_apply_one (δ lam : ℝ) (u : SpinorSchwartz) :
    nonphysPartner2SchwartzOp δ lam u 1 = (lam : ℂ) • creatSchwartzCLM (u 0) +
      (numberSchwartzCLM (u 1) - (-(Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ)) • u 1) - u 1 := by
  simp [nonphysPartner2SchwartzOp_def]
/-- Explicit `2 × 2` operator-matrix form of `\widetilde H_aJC^{(1)}` on `SpinorSchwartz`. -/
theorem nonphysPartner2SchwartzOp_eq_matOpCLM (δ lam : ℝ) : nonphysPartner2SchwartzOp δ lam =
    matOpCLM (mat2 (antiNumberSchwartzCLM -
        ((1 + Real.sqrt (δ ^ 2 - lam ^ 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      ((lam : ℂ) • annihSchwartzCLM) ((lam : ℂ) • creatSchwartzCLM) (numberSchwartzCLM +
        ((Real.sqrt (δ ^ 2 - lam ^ 2) - 1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by
  have h := jcSchwartzOp_sub_id_eq_matOpCLM (-Real.sqrt (δ ^ 2 - lam ^ 2)) lam
  rw [nonphysPartner2SchwartzOp_def, ← Complex.ofReal_neg, h]; congr 1
  apply mat2_ext <;> dsimp only [mat2_00, mat2_01, mat2_10, mat2_11] <;> (ext1 f; ext x; simp; ring)
/-- Negative-detuning partner Hamiltonian `\widetilde H_aJC^{(1)} = H_JC(-√(δ² - λ²)) - I`
on `SpinorSmooth Ω`. -/
def nonphysPartner2SmoothOp (Ω : Opens ℝ) (δ lam : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  jcSmoothOp Ω (-Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ) -
    ContinuousLinearMap.id ℂ (SpinorSmooth Ω)
theorem nonphysPartner2SmoothOp_def (Ω : Opens ℝ) (δ lam : ℝ) : nonphysPartner2SmoothOp Ω δ lam =
    jcSmoothOp Ω (-Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ) -
      ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := rfl
@[simp, grind =] theorem nonphysPartner2SmoothOp_apply_zero (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysPartner2SmoothOp Ω δ lam u 0 = antiNumberSmoothCLM Ω (u 0) +
      (-(Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ)) • u 0 + (lam : ℂ) • annihSmoothCLM Ω (u 1) - u 0 := by
  simp [nonphysPartner2SmoothOp_def]
@[simp, grind =] theorem nonphysPartner2SmoothOp_apply_one (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysPartner2SmoothOp Ω δ lam u 1 =
      (lam : ℂ) • creatSmoothCLM Ω (u 0) +
        (numberSmoothCLM Ω (u 1) - (-(Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ)) • u 1) - u 1 := by
  simp [nonphysPartner2SmoothOp_def]
@[simp] theorem toSpinorSmoothTopCLM_nonphysPartner2SchwartzOp (δ lam : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (nonphysPartner2SchwartzOp δ lam u) =
      nonphysPartner2SmoothOp ⊤ δ lam (toSpinorSmoothTopCLM u) := by
  simp [nonphysPartner2SchwartzOp_def, nonphysPartner2SmoothOp_def]

/-- Upper-triangular intertwining operator `L₂ = (a⁺, -K₂⁺; 0, a⁺)` on `SpinorSchwartz`. -/
def nonphysIntertwiner2Schwartz (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  upperTriIntertwinerSchwartz (-nonphysK2 δ lam)
theorem nonphysIntertwiner2Schwartz_def (δ lam : ℝ) : nonphysIntertwiner2Schwartz δ lam =
    matOpCLM (mat2 creatSchwartzCLM ((-nonphysK2 δ lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      0 creatSchwartzCLM) := by
  rw [nonphysIntertwiner2Schwartz, upperTriIntertwinerSchwartz, Complex.ofReal_neg]
@[simp, grind =] theorem nonphysIntertwiner2Schwartz_apply_zero (δ lam : ℝ) (u : SpinorSchwartz) :
    nonphysIntertwiner2Schwartz δ lam u 0 =
      creatSchwartzCLM (u 0) + (-nonphysK2 δ lam : ℂ) • u 1 := by
  simp [nonphysIntertwiner2Schwartz, upperTriIntertwinerSchwartz]
@[simp, grind =] theorem nonphysIntertwiner2Schwartz_apply_one (δ lam : ℝ) (u : SpinorSchwartz) :
    nonphysIntertwiner2Schwartz δ lam u 1 = creatSchwartzCLM (u 1) := by
  simp [nonphysIntertwiner2Schwartz, upperTriIntertwinerSchwartz]
/-- Upper-triangular intertwining operator `L₂ = (a⁺, -K₂⁺; 0, a⁺)` on `SpinorSmooth Ω`. -/
def nonphysIntertwiner2Smooth (Ω : Opens ℝ) (δ lam : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  upperTriIntertwinerSmooth Ω (-nonphysK2 δ lam)
theorem nonphysIntertwiner2Smooth_def (Ω : Opens ℝ) (δ lam : ℝ) :
    nonphysIntertwiner2Smooth Ω δ lam = matOpCLM (mat2 (creatSmoothCLM Ω)
      ((-nonphysK2 δ lam : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
      0 (creatSmoothCLM Ω)) := by
  rw [nonphysIntertwiner2Smooth, upperTriIntertwinerSmooth, Complex.ofReal_neg]
@[simp, grind =] theorem nonphysIntertwiner2Smooth_apply_zero (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysIntertwiner2Smooth Ω δ lam u 0 =
      creatSmoothCLM Ω (u 0) + (-nonphysK2 δ lam : ℂ) • u 1 := by
  simp [nonphysIntertwiner2Smooth, upperTriIntertwinerSmooth]
@[simp, grind =] theorem nonphysIntertwiner2Smooth_apply_one (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysIntertwiner2Smooth Ω δ lam u 1 = creatSmoothCLM Ω (u 1) := by
  simp [nonphysIntertwiner2Smooth, upperTriIntertwinerSmooth]
@[simp] theorem toSpinorSmoothTopCLM_nonphysIntertwiner2Schwartz (δ lam : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (nonphysIntertwiner2Schwartz δ lam u) =
      nonphysIntertwiner2Smooth ⊤ δ lam (toSpinorSmoothTopCLM u) :=
  toSpinorSmoothTopCLM_upperTriIntertwinerSchwartz _ u
/-- Formal adjoint `L₂⁺ = (a⁻, 0; -K₂⁺, a⁻)` of `L₂` on `SpinorSchwartz`. -/
def nonphysAdjointIntertwiner2Schwartz (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  upperTriAdjointSchwartz (-nonphysK2 δ lam)
theorem nonphysAdjointIntertwiner2Schwartz_def (δ lam : ℝ) :
    nonphysAdjointIntertwiner2Schwartz δ lam = matOpCLM (mat2 annihSchwartzCLM 0
      ((-nonphysK2 δ lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) annihSchwartzCLM) := by
  rw [nonphysAdjointIntertwiner2Schwartz, upperTriAdjointSchwartz, Complex.ofReal_neg]
@[simp, grind =] theorem nonphysAdjointIntertwiner2Schwartz_apply_zero (δ lam : ℝ)
    (u : SpinorSchwartz) : nonphysAdjointIntertwiner2Schwartz δ lam u 0 = annihSchwartzCLM (u 0) :=
  by simp [nonphysAdjointIntertwiner2Schwartz, upperTriAdjointSchwartz]
@[simp, grind =] theorem nonphysAdjointIntertwiner2Schwartz_apply_one (δ lam : ℝ)
    (u : SpinorSchwartz) : nonphysAdjointIntertwiner2Schwartz δ lam u 1 =
      (-nonphysK2 δ lam : ℂ) • u 0 + annihSchwartzCLM (u 1) := by
  simp [nonphysAdjointIntertwiner2Schwartz, upperTriAdjointSchwartz]
/-- Formal adjoint `L₂⁺ = (a⁻, 0; -K₂⁺, a⁻)` of `L₂` on `SpinorSmooth Ω`. -/
def nonphysAdjointIntertwiner2Smooth (Ω : Opens ℝ) (δ lam : ℝ) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω := upperTriAdjointSmooth Ω (-nonphysK2 δ lam)
theorem nonphysAdjointIntertwiner2Smooth_def (Ω : Opens ℝ) (δ lam : ℝ) :
    nonphysAdjointIntertwiner2Smooth Ω δ lam = matOpCLM (mat2 (annihSmoothCLM Ω) 0
      ((-nonphysK2 δ lam : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
      (annihSmoothCLM Ω)) := by
  rw [nonphysAdjointIntertwiner2Smooth, upperTriAdjointSmooth, Complex.ofReal_neg]
@[simp, grind =] theorem nonphysAdjointIntertwiner2Smooth_apply_zero (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysAdjointIntertwiner2Smooth Ω δ lam u 0 = annihSmoothCLM Ω (u 0) :=
  by simp [nonphysAdjointIntertwiner2Smooth, upperTriAdjointSmooth]
@[simp, grind =] theorem nonphysAdjointIntertwiner2Smooth_apply_one (Ω : Opens ℝ) (δ lam : ℝ)
    (u : SpinorSmooth Ω) : nonphysAdjointIntertwiner2Smooth Ω δ lam u 1 =
      (-nonphysK2 δ lam : ℂ) • u 0 + annihSmoothCLM Ω (u 1) := by
  simp [nonphysAdjointIntertwiner2Smooth, upperTriAdjointSmooth]
@[simp] theorem toSpinorSmoothTopCLM_nonphysAdjointIntertwiner2Schwartz (δ lam : ℝ)
    (u : SpinorSchwartz) : toSpinorSmoothTopCLM (nonphysAdjointIntertwiner2Schwartz δ lam u) =
      nonphysAdjointIntertwiner2Smooth ⊤ δ lam (toSpinorSmoothTopCLM u) :=
  toSpinorSmoothTopCLM_upperTriAdjointSchwartz _ u

/-- `nonphysIntertwiner1Schwartz` equals `upperTriIntertwinerSchwartz (nonphysK1 δ lam)`. -/
theorem nonphysIntertwiner1Schwartz_eq_upperTri (δ lam : ℝ) :
    nonphysIntertwiner1Schwartz δ lam = upperTriIntertwinerSchwartz (nonphysK1 δ lam) := rfl
/-- `nonphysAdjointIntertwiner1Schwartz` equals `upperTriAdjointSchwartz (nonphysK1 δ lam)`. -/
theorem nonphysAdjointIntertwiner1Schwartz_eq_upperTri (δ lam : ℝ) :
    nonphysAdjointIntertwiner1Schwartz δ lam = upperTriAdjointSchwartz (nonphysK1 δ lam) := rfl
/-- `nonphysIntertwiner2Schwartz` equals `upperTriIntertwinerSchwartz (-nonphysK2 δ lam)`. -/
theorem nonphysIntertwiner2Schwartz_eq_upperTri (δ lam : ℝ) :
    nonphysIntertwiner2Schwartz δ lam = upperTriIntertwinerSchwartz (-nonphysK2 δ lam) := rfl
/-- `nonphysAdjointIntertwiner2Schwartz` equals `upperTriAdjointSchwartz (-nonphysK2 δ lam)`. -/
theorem nonphysAdjointIntertwiner2Schwartz_eq_upperTri (δ lam : ℝ) :
    nonphysAdjointIntertwiner2Schwartz δ lam = upperTriAdjointSchwartz (-nonphysK2 δ lam) := rfl

end Operators

/-! ### 2. Seed Matrices, Darboux Intertwining & Equivalence (Eqs. (5.1)–(5.4), (5.10)–(5.14)) -/

section DarbouxDerivation
private def upperTriSuperpotential (c : ℝ) : SmoothMat2 (⊤ : Opens ℝ) :=
  mat2 (coordSmooth ⊤) (SmoothMap.const ((Real.sqrt 2 : ℂ) * (c : ℂ))) 0 (coordSmooth ⊤)
private lemma upperTriSeedMat_det_ne_zero (a : SmoothMap (⊤ : Opens ℝ) ℂ) {lam : ℝ}
    (hlam : lam ≠ 0) (x : (⊤ : Opens ℝ)) : ((mat2 (nonphysHermiteSmooth 0) a 0
      ((Complex.I * (Real.sqrt ((0 + 1 : ℕ) : ℝ) : ℂ) * (lam : ℂ)) •
        nonphysHermiteSmooth 0)).det) x ≠ 0 := by
  rw [det_mat2]; simp only [_root_.mul_apply, _root_.smul_apply, smul_eq_mul, mul_zero, sub_zero]
  have hphi : nonphysHermiteSmooth 0 x ≠ 0 :=
    nonphysHermiteSmooth_zero_apply x ▸ Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show (Real.sqrt ((0 + 1 : ℕ) : ℝ) : ℂ) = 1 by norm_num, mul_one]
  exact mul_ne_zero hphi
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam)) hphi)
private lemma derivSmoothCLM_nonphysHermiteSmooth_one :
    derivSmoothCLM ⊤ (nonphysHermiteSmooth 1) = coordSmooth ⊤ * nonphysHermiteSmooth 1 -
      (Complex.I * (Real.sqrt 2 : ℂ)) • nonphysHermiteSmooth 0 := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hc := creatSmoothCLM_nonphysHermiteSmooth_succ 0
  simp only [Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, mul_one] at hc
  ext x; have hx := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ (Real.sqrt 2 : ℂ) * u x) hc
  simp only [creatSmoothCLM_apply, smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs2,
    one_mul] at hx
  rw [derivSmoothCLM_apply_eq_deriv, sub_apply, _root_.mul_apply, coordSmooth_apply, smul_apply,
    smul_eq_mul]; linear_combination -hx
private lemma darbouxSuperpotential_upperTriSeedMat {δ lam R c : ℝ}
    (M : SmoothMat2 (⊤ : Opens ℝ))
    (hM : M = mat2 (nonphysHermiteSmooth 0) (((δ : ℂ) - (R : ℂ)) • nonphysHermiteSmooth 1) 0
      ((Complex.I * (lam : ℂ)) • nonphysHermiteSmooth 0))
    (hdet : ∀ x : (⊤ : Opens ℝ), (M.det) x ≠ 0) (hc : lam * c = -δ + R) :
    darbouxSuperpotential ⊤ M hdet = upperTriSuperpotential c := by
  have hm : matDeriv ⊤ M = upperTriSuperpotential c * M := by
    rw [hM, upperTriSuperpotential, mat2_mul]; apply mat2_ext
    · simp [derivSmoothCLM_nonphysHermiteSmooth_zero]
    · ext x; simp only [matDeriv_apply, mat2_01, map_smul, derivSmoothCLM_nonphysHermiteSmooth_one,
        _root_.add_apply, _root_.smul_apply, _root_.sub_apply, _root_.mul_apply,
        SmoothMap.const_apply, smul_eq_mul]
      have hcC : (lam : ℂ) * (c : ℂ) = -(δ : ℂ) + (R : ℂ) := by exact_mod_cast hc
      linear_combination (-(Complex.I * (Real.sqrt 2 : ℂ) * nonphysHermiteSmooth 0 x)) * hcC
    · rw [matDeriv_apply, mat2_10, map_zero]; simp
    · ext x; simp [derivSmoothCLM_nonphysHermiteSmooth_zero, smul_eq_mul, mul_comm, mul_left_comm]
  rw [darbouxSuperpotential_def, hm, Matrix.mul_assoc, mul_smoothMatInv M hdet, Matrix.mul_one]
private lemma darbouxIntertwiner_upperTriSuperpotential (c : ℝ) :
    darbouxIntertwiner ⊤ (upperTriSuperpotential c) = -upperTriIntertwinerSmooth ⊤ c := by
  have hs2nz : (Real.sqrt 2 : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext1 u; refine funext fun i ↦ ?_; ext x
  rw [darbouxIntertwiner_def, upperTriIntertwinerSmooth, upperTriSuperpotential]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [smul_apply, sub_apply, neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
        diagDerivOp_apply, mulSmoothMatOp_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10,
        mat2_11, _root_.add_apply, zero_apply, zero_add, SmoothMap.mulLeftCLM_apply,
        SmoothMap.const_apply, coordSmooth_apply, matOpCLM_apply, creatSmoothCLM_apply,
        derivSmoothCLM_apply_eq_deriv, ContinuousLinearMap.id_apply, smul_eq_mul, inv_eq_one_div]
      field_simp [hs2nz]; ring
private lemma jcPotential_add_darbouxPotentialShift_upperTri {δ lam R c : ℝ}
    (hc : lam * c = -δ + R) : jcPotential ⊤ (δ : ℂ) (lam : ℂ) +
      darbouxPotentialShift ⊤ ((lam : ℂ) / (Real.sqrt 2 : ℂ)) (upperTriSuperpotential c) =
      jcPotential ⊤ (R : ℂ) (lam : ℂ) - 1 := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hcC : (lam : ℂ) * (c : ℂ) = -(δ : ℂ) + (R : ℂ) := by exact_mod_cast hc
  have hconst : ∀ a : ℂ, derivSmoothCLM ⊤ (SmoothMap.const a) = 0 := fun a ↦ by
    ext x; rw [derivSmoothCLM_apply_eq_deriv, zero_apply,
      show (SmoothMap.const a : SmoothMap (⊤ : Opens ℝ) ℂ).extend = fun _ ↦ a from
        funext fun t ↦ (SmoothMap.const a).extend_coe ⟨t, Set.mem_univ t⟩, deriv_const]
  rw [darbouxPotentialShift_def, upperTriSuperpotential]; apply mat2_ext <;> ext x <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, matDeriv_apply, constSmoothMat_apply, gammaMat_def,
      mat2_00, mat2_01, mat2_10, mat2_11, _root_.add_apply, _root_.sub_apply, _root_.neg_apply,
      _root_.smul_apply, _root_.mul_apply, Matrix.one_apply, ite_true, ite_false,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, derivSmoothCLM_coordSmooth,
      SmoothMap.const_apply, coordSmooth_apply, _root_.zero_apply, map_zero, hconst,
      smul_eq_mul, jcPotential_00, jcPotential_01, jcPotential_10, jcPotential_11,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_neg, neg_mul, mul_one]
  · rw [show (lam : ℂ) / (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (c : ℂ)) = (lam : ℂ) * (c : ℂ)
      from by field_simp [hs2]]; linear_combination hcC
  · ring
  · ring
  · field_simp [hs2]; linear_combination -2 * (Real.sqrt 2 : ℂ) * hcC
private lemma upperTri_darboux_intertwine {δ lam R c : ℝ} (M : SmoothMat2 (⊤ : Opens ℝ))
    (hM : M = mat2 (nonphysHermiteSmooth 0) (((δ : ℂ) - (R : ℂ)) • nonphysHermiteSmooth 1) 0
      ((Complex.I * (lam : ℂ)) • nonphysHermiteSmooth 0))
    (hdet : ∀ x : (⊤ : Opens ℝ), (M.det) x ≠ 0)
    (hseed : opActMat (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) M =
      M * constSmoothMat ⊤ (mat2 (nonphysGroundEnergy (δ : ℂ)) 0 0 (-1 - (R : ℂ))))
    (hc : lam * c = -δ + R) : opActMat (upperTriIntertwinerSmooth ⊤ c) M = 0 ∧
      (upperTriIntertwinerSmooth ⊤ c).comp (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) =
        (jcSmoothOp ⊤ (R : ℂ) (lam : ℂ) - ContinuousLinearMap.id ℂ (SpinorSmooth ⊤)).comp
          (upperTriIntertwinerSmooth ⊤ c) := by
  rw [jcSmoothOp_eq_darbouxBaseHamiltonian] at hseed
  have hdt := darboux_intertwine ((lam : ℂ) / (Real.sqrt 2 : ℂ)) (jcPotential ⊤ (δ : ℂ) (lam : ℂ))
    M (mat2 (nonphysGroundEnergy (δ : ℂ)) 0 0 (-1 - (R : ℂ))) hdet hseed
  dsimp only at hdt
  have hsub : ∀ β V, darbouxBaseHamiltonian ⊤ β (V - 1) =
      darbouxBaseHamiltonian ⊤ β V - ContinuousLinearMap.id ℂ (SpinorSmooth ⊤) := fun β V ↦ by
    rw [darbouxBaseHamiltonian_def, darbouxBaseHamiltonian_def, mulSmoothMatOp_sub,
      mulSmoothMatOp_one]; abel
  rw [darbouxSuperpotential_upperTriSeedMat M hM hdet hc, darbouxIntertwiner_upperTriSuperpotential,
    jcPotential_add_darbouxPotentialShift_upperTri hc, hsub, ← jcSmoothOp_eq_darbouxBaseHamiltonian,
    ← jcSmoothOp_eq_darbouxBaseHamiltonian] at hdt
  exact ⟨by ext i k x; simpa [opActMat_apply, neg_apply, Pi.neg_apply] using
      neg_eq_zero.mp (congrArg (fun A : SmoothMat2 (⊤ : Opens ℝ) ↦ A i k x) hdt.1),
    by simpa [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg] using
      congrArg Neg.neg hdt.2⟩
private lemma upperTri_hc' {δ lam R c : ℝ} (hc : lam * c = -δ + R)
    (hR : R ^ 2 = δ ^ 2 - lam ^ 2) (hlam : lam ≠ 0) :
    (c : ℂ) * (R : ℂ) + (lam : ℂ) = -((c : ℂ) * (δ : ℂ)) := by
  have h1 : lam * (c * (R + δ) + lam) = (R ^ 2 - δ ^ 2) + lam ^ 2 := by
    linear_combination (R + δ) * hc
  rw [hR] at h1
  exact_mod_cast (by linarith [(mul_eq_zero.mp
    (by linear_combination h1 : lam * (c * (R + δ) + lam) = 0)).resolve_left hlam] :
      c * R + lam = -(c * δ))
private lemma upperTri_hca (Ω : Opens ℝ) (f : SmoothMap Ω ℂ) :
    creatSmoothCLM Ω (annihSmoothCLM Ω f) = annihSmoothCLM Ω (creatSmoothCLM Ω f) - f := by
  have := congrArg (fun T : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ ↦ T f)
    (annihSmoothCLM_comp_creatSmoothCLM_sub Ω)
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at this
  exact eq_sub_of_add_eq' (by linear_combination -this)
private lemma upperTriIntertwinerSmooth_comp_jcSmoothOp (Ω : Opens ℝ) {δ lam R c : ℝ}
    (hc : lam * c = -δ + R) (hR : R ^ 2 = δ ^ 2 - lam ^ 2) (hlam : lam ≠ 0) :
    (upperTriIntertwinerSmooth Ω c).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
      (jcSmoothOp Ω (R : ℂ) (lam : ℂ) - ContinuousLinearMap.id ℂ (SpinorSmooth Ω)).comp
        (upperTriIntertwinerSmooth Ω c) := by
  have hc' := upperTri_hc' hc hR hlam
  have hcC : (lam : ℂ) * (c : ℂ) = -(δ : ℂ) + (R : ℂ) := by exact_mod_cast hc
  ext1 u; refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [ContinuousLinearMap.comp_apply, upperTriIntertwinerSmooth_zero,
      upperTriIntertwinerSmooth_one, ContinuousLinearMap.id_apply, sub_apply, Pi.sub_apply,
      jcSmoothOp_apply_zero, jcSmoothOp_apply_one, map_add, map_sub, map_smul]
  · have h0 : creatSmoothCLM Ω (antiNumberSmoothCLM Ω (u 0)) =
        numberSmoothCLM Ω (creatSmoothCLM Ω (u 0)) := rfl
    rw [h0, upperTri_hca Ω (u 1)]; ext x
    simp only [numberSmoothCLM_def, antiNumberSmoothCLM_eq_numberSmoothCLM_add_one,
      ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    linear_combination -((u 1) x) * hc' + (creatSmoothCLM Ω (u 0) x) * hcC
  · have h1 : creatSmoothCLM Ω (numberSmoothCLM Ω (u 1)) =
        numberSmoothCLM Ω (creatSmoothCLM Ω (u 1)) - creatSmoothCLM Ω (u 1) := by
      rw [numberSmoothCLM_def, ContinuousLinearMap.comp_apply, upperTri_hca, map_sub]; rfl
    rw [h1]; ext x; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    linear_combination -(creatSmoothCLM Ω (u 1) x) * hcC
private lemma jcSmoothOp_comp_upperTriAdjointSmooth (Ω : Opens ℝ) {δ lam R c : ℝ}
    (hc : lam * c = -δ + R) (hR : R ^ 2 = δ ^ 2 - lam ^ 2) (hlam : lam ≠ 0) :
    (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)).comp (upperTriAdjointSmooth Ω c) =
      (upperTriAdjointSmooth Ω c).comp
        (jcSmoothOp Ω (R : ℂ) (lam : ℂ) - ContinuousLinearMap.id ℂ (SpinorSmooth Ω)) := by
  have hc' := upperTri_hc' hc hR hlam
  have hcC : (lam : ℂ) * (c : ℂ) = -(δ : ℂ) + (R : ℂ) := by exact_mod_cast hc
  ext1 u; refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [ContinuousLinearMap.comp_apply, upperTriAdjointSmooth_zero,
      upperTriAdjointSmooth_one, ContinuousLinearMap.id_apply, sub_apply, Pi.sub_apply,
      jcSmoothOp_apply_zero, jcSmoothOp_apply_one, map_add, map_sub, map_smul]
  · have ha : annihSmoothCLM Ω (numberSmoothCLM Ω (u 0)) =
        antiNumberSmoothCLM Ω (annihSmoothCLM Ω (u 0)) := rfl
    rw [← ha]; ext x
    simp only [antiNumberSmoothCLM_eq_numberSmoothCLM_add_one, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; rw [map_add]; simp only [add_apply]
    linear_combination (annihSmoothCLM Ω (u 0) x) * hcC
  · rw [show numberSmoothCLM Ω (annihSmoothCLM Ω (u 1)) =
        annihSmoothCLM Ω (numberSmoothCLM Ω (u 1) - u 1) by
          rw [numberSmoothCLM_def, ContinuousLinearMap.comp_apply, upperTri_hca, map_sub]; rfl,
      upperTri_hca Ω (u 0)]
    ext x; simp only [antiNumberSmoothCLM_eq_numberSmoothCLM_add_one, numberSmoothCLM_def,
      ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]; rw [map_sub]; simp only [sub_apply]
    linear_combination -((u 0) x) * hc' - (annihSmoothCLM Ω (u 1) x) * hcC

/-- Nonphysical seed matrix `M₁ = (Φ₀⁺, Φ_{-1}⁻)` in `SmoothMat2 ⊤`. -/
def nonphysSeedMat1 (δ lam : ℝ) : SmoothMat2 (⊤ : Opens ℝ) :=
  mat2 (nonphysHermiteSmooth 0) (nonphysStateSmooth δ lam 0 false 0)
    0 (nonphysStateSmooth δ lam 0 false 1)
theorem nonphysSeedMat1_def (δ lam : ℝ) : nonphysSeedMat1 δ lam =
    mat2 (nonphysHermiteSmooth 0) (nonphysStateSmooth δ lam 0 false 0)
      0 (nonphysStateSmooth δ lam 0 false 1) := rfl
/-- Nowhere-vanishing determinant of the seed matrix `M₁ = (Φ₀⁺, Φ_{-1}⁻)` for `λ ≠ 0`. -/
theorem nonphysSeedMat1_det_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (x : (⊤ : Opens ℝ)) :
    ((nonphysSeedMat1 δ lam).det) x ≠ 0 :=
  upperTriSeedMat_det_ne_zero (nonphysStateSmooth δ lam 0 false 0) hlam x
private lemma opActMat_jcSmoothOp_upperTriSeedMat (δ lam : ℝ) (s : Bool) :
    let M : SmoothMat2 (⊤ : Opens ℝ) := mat2 (nonphysHermiteSmooth 0)
      (nonphysStateSmooth δ lam 0 s 0) 0 (nonphysStateSmooth δ lam 0 s 1)
    opActMat (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) M =
      M * constSmoothMat ⊤ (mat2 (nonphysGroundEnergy (δ : ℂ)) 0 0 (nonphysEnergy δ lam 0 s)) := by
  intro M; ext i k x; rw [opActMat_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [show (fun j ↦ M j 0) = nonphysGroundSmooth from funext fun j ↦ by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [M], jcSmoothOp_nonphysGroundSmooth]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [M, smul_eq_mul, mul_comm]
  · rw [show (fun j ↦ M j 1) = nonphysStateSmooth δ lam 0 s from funext fun j ↦ by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [M], jcSmoothOp_nonphysStateSmooth]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> (simp [M, smul_eq_mul]; ring)
/-- Columnwise eigenvalue equation `H_JC M₁ = M₁ diag(δ, -1 - √(δ² - λ²))`. -/
theorem opActMat_jcSmoothOp_nonphysSeedMat1 (δ lam : ℝ) :
    opActMat (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) (nonphysSeedMat1 δ lam) =
      nonphysSeedMat1 δ lam *
        constSmoothMat ⊤ (mat2 (nonphysGroundEnergy (δ : ℂ)) 0 0 (nonphysEnergy δ lam 0 false)) :=
  opActMat_jcSmoothOp_upperTriSeedMat δ lam false
/-- Upper-triangular Darboux superpotential `W₁ = (x, √2 K₁; 0, x)` for `(Φ₀⁺, Φ_{-1}⁻)`. -/
def nonphysSuperpotential1 (δ lam : ℝ) : SmoothMat2 (⊤ : Opens ℝ) :=
  mat2 (coordSmooth ⊤) (SmoothMap.const ((Real.sqrt 2 : ℂ) * (nonphysK1 δ lam : ℂ)))
    0 (coordSmooth ⊤)
theorem nonphysSuperpotential1_def (δ lam : ℝ) : nonphysSuperpotential1 δ lam =
    mat2 (coordSmooth ⊤) (SmoothMap.const ((Real.sqrt 2 : ℂ) * (nonphysK1 δ lam : ℂ)))
      0 (coordSmooth ⊤) := rfl
private lemma nonphysSeedMat1_eq (δ : ℝ) {lam : ℝ} (hle : lam ^ 2 ≤ δ ^ 2) :
    nonphysSeedMat1 δ lam = mat2 (nonphysHermiteSmooth 0)
      (((δ : ℂ) - (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ)) • nonphysHermiteSmooth 1)
      0 ((Complex.I * (lam : ℂ)) • nonphysHermiteSmooth 0) := by
  rw [nonphysSeedMat1_def]; apply mat2_ext <;>
    simp [nonphysRad_of_le (δ := δ) (lam := lam) (n := 1) (by simpa using hle), sub_eq_add_neg]
/-- `darbouxSuperpotential` of `M₁` matches `nonphysSuperpotential1` for `λ ≠ 0`, `λ² ≤ δ²`. -/
theorem darbouxSuperpotential_nonphysSeedMat1 (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    darbouxSuperpotential ⊤ (nonphysSeedMat1 δ lam) (nonphysSeedMat1_det_ne_zero δ hlam) =
      nonphysSuperpotential1 δ lam :=
  darbouxSuperpotential_upperTriSeedMat (nonphysSeedMat1 δ lam) (nonphysSeedMat1_eq δ hle)
    (nonphysSeedMat1_det_ne_zero δ hlam) (mul_nonphysK1 δ hlam)
/-- Matrix Darboux intertwining `L₁ H_JC = \widetilde H_JC^{(1)} L₁` from `(Φ₀⁺, Φ_{-1}⁻)`. -/
theorem nonphys1_darboux_intertwine (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    opActMat (nonphysIntertwiner1Smooth ⊤ δ lam) (nonphysSeedMat1 δ lam) = 0 ∧
      (nonphysIntertwiner1Smooth ⊤ δ lam).comp (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) =
        (nonphysPartner1SmoothOp ⊤ δ lam).comp (nonphysIntertwiner1Smooth ⊤ δ lam) := by
  have hrad : nonphysEnergy δ lam 0 false = -1 - (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) := by
    have hr := nonphysRad_of_le (δ := δ) (lam := lam) (n := 1) (by simpa using hle)
    rw [nonphysEnergy_def, zero_add, hr]; norm_num; ring
  have hseed := opActMat_jcSmoothOp_nonphysSeedMat1 δ lam; rw [hrad] at hseed
  exact upperTri_darboux_intertwine (nonphysSeedMat1 δ lam) (nonphysSeedMat1_eq δ hle)
    (nonphysSeedMat1_det_ne_zero δ hlam) hseed (mul_nonphysK1 δ hlam)
/-- `L₁ H_JC = \widetilde H_JC^{(1)} L₁` on `SpinorSmooth Ω` for every open `Ω ⊆ ℝ`. -/
theorem nonphysIntertwiner1Smooth_comp_jcSmoothOp (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner1Smooth Ω δ lam).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
      (nonphysPartner1SmoothOp Ω δ lam).comp (nonphysIntertwiner1Smooth Ω δ lam) :=
  upperTriIntertwinerSmooth_comp_jcSmoothOp Ω (mul_nonphysK1 δ hlam)
    (Real.sq_sqrt (sub_nonneg.mpr hle)) hlam
private lemma schwartz_intertwine_of_smooth {A₁ A₂ : SpinorSchwartz →L[ℂ] SpinorSchwartz}
    {B₁ B₂ : SpinorSmooth ⊤ →L[ℂ] SpinorSmooth ⊤}
    (hB : B₁ = B₂) (h1 : ∀ u, toSpinorSmoothTopCLM (A₁ u) = B₁ (toSpinorSmoothTopCLM u))
    (h2 : ∀ u, toSpinorSmoothTopCLM (A₂ u) = B₂ (toSpinorSmoothTopCLM u)) : A₁ = A₂ := by
  ext1 u; refine toSpinorSmoothTopCLM_injective ?_; rw [h1, h2, hB]
/-- `L₁ H_JC = \widetilde H_JC^{(1)} L₁` on `SpinorSchwartz`. -/
theorem nonphysIntertwiner1Schwartz_comp_jcSchwartzOp (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner1Schwartz δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
      (nonphysPartner1SchwartzOp δ lam).comp (nonphysIntertwiner1Schwartz δ lam) :=
  schwartz_intertwine_of_smooth (nonphys1_darboux_intertwine δ hlam hle).2 (by simp) (by simp)
/-- Conjugate intertwining `H_JC L₁⁺ = L₁⁺ \widetilde H_JC^{(1)}` on `SpinorSmooth Ω`. -/
theorem jcSmoothOp_comp_nonphysAdjointIntertwiner1Smooth (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)).comp (nonphysAdjointIntertwiner1Smooth Ω δ lam) =
      (nonphysAdjointIntertwiner1Smooth Ω δ lam).comp (nonphysPartner1SmoothOp Ω δ lam) :=
  jcSmoothOp_comp_upperTriAdjointSmooth Ω (mul_nonphysK1 δ hlam)
    (Real.sq_sqrt (sub_nonneg.mpr hle)) hlam
/-- Conjugate intertwining `H_JC L₁⁺ = L₁⁺ \widetilde H_JC^{(1)}` on `SpinorSchwartz`. -/
theorem jcSchwartzOp_comp_nonphysAdjointIntertwiner1Schwartz (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (jcSchwartzOp (δ : ℂ) (lam : ℂ)).comp (nonphysAdjointIntertwiner1Schwartz δ lam) =
      (nonphysAdjointIntertwiner1Schwartz δ lam).comp (nonphysPartner1SchwartzOp δ lam) :=
  schwartz_intertwine_of_smooth (jcSmoothOp_comp_nonphysAdjointIntertwiner1Smooth ⊤ δ hlam hle)
    (by simp) (by simp)

/-- Nonphysical seed matrix `M₂ = (Φ₀⁺, Φ_{-1}⁺)` in `SmoothMat2 ⊤`. -/
def nonphysSeedMat2 (δ lam : ℝ) : SmoothMat2 (⊤ : Opens ℝ) :=
  mat2 (nonphysHermiteSmooth 0) (nonphysStateSmooth δ lam 0 true 0)
    0 (nonphysStateSmooth δ lam 0 true 1)
theorem nonphysSeedMat2_def (δ lam : ℝ) : nonphysSeedMat2 δ lam =
    mat2 (nonphysHermiteSmooth 0) (nonphysStateSmooth δ lam 0 true 0)
      0 (nonphysStateSmooth δ lam 0 true 1) := rfl
/-- Nowhere-vanishing determinant of the seed matrix `M₂ = (Φ₀⁺, Φ_{-1}⁺)` for `λ ≠ 0`. -/
theorem nonphysSeedMat2_det_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (x : (⊤ : Opens ℝ)) :
    ((nonphysSeedMat2 δ lam).det) x ≠ 0 :=
  upperTriSeedMat_det_ne_zero (nonphysStateSmooth δ lam 0 true 0) hlam x
/-- Columnwise eigenvalue equation `H_JC M₂ = M₂ diag(δ, -1 + √(δ² - λ²))`. -/
theorem opActMat_jcSmoothOp_nonphysSeedMat2 (δ lam : ℝ) :
    opActMat (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) (nonphysSeedMat2 δ lam) =
      nonphysSeedMat2 δ lam *
        constSmoothMat ⊤ (mat2 (nonphysGroundEnergy (δ : ℂ)) 0 0 (nonphysEnergy δ lam 0 true)) :=
  opActMat_jcSmoothOp_upperTriSeedMat δ lam true
/-- Upper-triangular Darboux superpotential `W₂ = (x, -√2 K₂⁺; 0, x)` for `(Φ₀⁺, Φ_{-1}⁺)`. -/
def nonphysSuperpotential2 (δ lam : ℝ) : SmoothMat2 (⊤ : Opens ℝ) :=
  mat2 (coordSmooth ⊤) (SmoothMap.const (-((Real.sqrt 2 : ℂ) * (nonphysK2 δ lam : ℂ))))
    0 (coordSmooth ⊤)
theorem nonphysSuperpotential2_def (δ lam : ℝ) : nonphysSuperpotential2 δ lam =
    mat2 (coordSmooth ⊤) (SmoothMap.const (-((Real.sqrt 2 : ℂ) * (nonphysK2 δ lam : ℂ))))
      0 (coordSmooth ⊤) := rfl
private lemma nonphysSeedMat2_eq (δ : ℝ) {lam : ℝ} (hle : lam ^ 2 ≤ δ ^ 2) :
    nonphysSeedMat2 δ lam = mat2 (nonphysHermiteSmooth 0)
      (((δ : ℂ) - ((-Real.sqrt (δ ^ 2 - lam ^ 2) : ℝ) : ℂ)) • nonphysHermiteSmooth 1)
      0 ((Complex.I * (lam : ℂ)) • nonphysHermiteSmooth 0) := by
  rw [nonphysSeedMat2_def]; apply mat2_ext <;>
    simp [nonphysRad_of_le (δ := δ) (lam := lam) (n := 1) (by simpa using hle), sub_neg_eq_add]
/-- Defining identity `λ (-K₂⁺) = -δ - √(δ² - λ²)` for `λ ≠ 0`. -/
theorem mul_neg_nonphysK2 (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    lam * (-nonphysK2 δ lam) = -δ + (-Real.sqrt (δ ^ 2 - lam ^ 2)) := by
  linear_combination -(mul_nonphysK2 δ hlam)
/-- `darbouxSuperpotential` of `M₂` matches `nonphysSuperpotential2` for `λ ≠ 0`, `λ² ≤ δ²`. -/
theorem darbouxSuperpotential_nonphysSeedMat2 (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    darbouxSuperpotential ⊤ (nonphysSeedMat2 δ lam) (nonphysSeedMat2_det_ne_zero δ hlam) =
      nonphysSuperpotential2 δ lam := by
  have h := darbouxSuperpotential_upperTriSeedMat (nonphysSeedMat2 δ lam) (nonphysSeedMat2_eq δ hle)
    (nonphysSeedMat2_det_ne_zero δ hlam) (mul_neg_nonphysK2 δ hlam)
  rw [h, upperTriSuperpotential, nonphysSuperpotential2_def]; apply mat2_ext <;> simp
/-- Matrix Darboux intertwining `L₂ H_JC = \widetilde H_aJC^{(1)} L₂` from `(Φ₀⁺, Φ_{-1}⁺)`. -/
theorem nonphys2_darboux_intertwine (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    opActMat (nonphysIntertwiner2Smooth ⊤ δ lam) (nonphysSeedMat2 δ lam) = 0 ∧
      (nonphysIntertwiner2Smooth ⊤ δ lam).comp (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) =
        (nonphysPartner2SmoothOp ⊤ δ lam).comp (nonphysIntertwiner2Smooth ⊤ δ lam) := by
  have hrad : nonphysEnergy δ lam 0 true = -1 - ((-Real.sqrt (δ ^ 2 - lam ^ 2) : ℝ) : ℂ) := by
    have hr := nonphysRad_of_le (δ := δ) (lam := lam) (n := 1) (by simpa using hle)
    rw [nonphysEnergy_def, zero_add, hr]; norm_num
  have hseed := opActMat_jcSmoothOp_nonphysSeedMat2 δ lam; rw [hrad] at hseed
  simpa [nonphysIntertwiner2Smooth_def, nonphysPartner2SmoothOp_def, upperTriIntertwinerSmooth]
    using upperTri_darboux_intertwine (nonphysSeedMat2 δ lam) (nonphysSeedMat2_eq δ hle)
      (nonphysSeedMat2_det_ne_zero δ hlam) hseed (mul_neg_nonphysK2 δ hlam)
/-- `L₂ H_JC = \widetilde H_aJC^{(1)} L₂` on `SpinorSmooth Ω` for every open `Ω ⊆ ℝ`. -/
theorem nonphysIntertwiner2Smooth_comp_jcSmoothOp (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner2Smooth Ω δ lam).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
      (nonphysPartner2SmoothOp Ω δ lam).comp (nonphysIntertwiner2Smooth Ω δ lam) := by
  simpa [nonphysIntertwiner2Smooth_def, nonphysPartner2SmoothOp_def, upperTriIntertwinerSmooth]
    using upperTriIntertwinerSmooth_comp_jcSmoothOp Ω (mul_neg_nonphysK2 δ hlam)
      (by rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hle)]) hlam
/-- `L₂ H_JC = \widetilde H_aJC^{(1)} L₂` on `SpinorSchwartz`. -/
theorem nonphysIntertwiner2Schwartz_comp_jcSchwartzOp (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner2Schwartz δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
      (nonphysPartner2SchwartzOp δ lam).comp (nonphysIntertwiner2Schwartz δ lam) :=
  schwartz_intertwine_of_smooth (nonphys2_darboux_intertwine δ hlam hle).2 (by simp) (by simp)
/-- Conjugate intertwining `H_JC L₂⁺ = L₂⁺ \widetilde H_aJC^{(1)}` on `SpinorSmooth Ω`. -/
theorem jcSmoothOp_comp_nonphysAdjointIntertwiner2Smooth (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)).comp (nonphysAdjointIntertwiner2Smooth Ω δ lam) =
      (nonphysAdjointIntertwiner2Smooth Ω δ lam).comp (nonphysPartner2SmoothOp Ω δ lam) := by
  simpa [nonphysAdjointIntertwiner2Smooth_def, nonphysPartner2SmoothOp_def, upperTriAdjointSmooth]
    using jcSmoothOp_comp_upperTriAdjointSmooth Ω (mul_neg_nonphysK2 δ hlam)
      (by rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hle)]) hlam
/-- Conjugate intertwining `H_JC L₂⁺ = L₂⁺ \widetilde H_aJC^{(1)}` on `SpinorSchwartz`. -/
theorem jcSchwartzOp_comp_nonphysAdjointIntertwiner2Schwartz (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (jcSchwartzOp (δ : ℂ) (lam : ℂ)).comp (nonphysAdjointIntertwiner2Schwartz δ lam) =
      (nonphysAdjointIntertwiner2Schwartz δ lam).comp (nonphysPartner2SchwartzOp δ lam) :=
  schwartz_intertwine_of_smooth (jcSmoothOp_comp_nonphysAdjointIntertwiner2Smooth ⊤ δ hlam hle)
    (by simp) (by simp)

/-- Unitary equivalence matrix `T = (0, 1; -1, 0)` relating `\widetilde H_aJC^{(1)}` and `H_aJC`. -/
def nonphysEquivMat : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 (-1) 0
theorem nonphysEquivMat_def : nonphysEquivMat = mat2 0 1 (-1) 0 := rfl
/-- The equivalence matrix `nonphysEquivMat` coincides with `gammaMat`. -/
theorem nonphysEquivMat_eq_gammaMat : nonphysEquivMat = gammaMat := rfl
/-- `T = (0, 1; -1, 0)` belongs to `U(2)`. -/
theorem nonphysEquivMat_mem_unitaryGroup : nonphysEquivMat ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  gammaMat_mem_unitaryGroup
/-- Inverse of `T`: `T⁻¹ = -T`. -/
theorem nonphysEquivMat_inv : nonphysEquivMat⁻¹ = -nonphysEquivMat :=
  Matrix.inv_eq_right_inv
    (by rw [Matrix.mul_neg, nonphysEquivMat_eq_gammaMat, gammaMat_sq, neg_neg])
/-- Unitarity of `T` on the Hilbert space `SpinorLp`. -/
theorem inner_liftConstMatLpCLM_nonphysEquivMat (u v : SpinorLp) :
    inner ℂ (liftConstMatLpCLM nonphysEquivMat u) (liftConstMatLpCLM nonphysEquivMat v) =
      inner ℂ u v :=
  inner_liftConstMatLpCLM_of_mem_unitaryGroup nonphysEquivMat_mem_unitaryGroup u v
/-- Unitarity of `T` on `SpinorSchwartz` embedded in `SpinorLp`. -/
theorem inner_toSpinorLp_nonphysEquivMat (u v : SpinorSchwartz) :
    let T := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) nonphysEquivMat)
    inner ℂ (toSpinorLpCLM (T u)) (toSpinorLpCLM (T v)) =
      inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM v) := by
  intro T; rw [toSpinorLpCLM_liftConstMatOp, toSpinorLpCLM_liftConstMatOp]
  exact inner_liftConstMatLpCLM_nonphysEquivMat _ _
/-- Unitary conjugation by `T = (0, 1; -1, 0)` maps `\widetilde H_aJC^{(1)}` to
`H_aJC(√(δ² - λ²), λ) - I` on `SpinorSmooth Ω`. -/
theorem nonphysEquiv_conj_nonphysPartner2SmoothOp (Ω : Opens ℝ) (δ lam : ℝ) :
    let T := matOpCLM (liftConstMatOp (V := SmoothMap Ω ℂ) nonphysEquivMat)
    let Tinv := matOpCLM (liftConstMatOp (V := SmoothMap Ω ℂ) nonphysEquivMat⁻¹)
    (T.comp (nonphysPartner2SmoothOp Ω δ lam)).comp Tinv =
      ajcSmoothOp Ω (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ) -
        ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := by
  intro T Tinv; dsimp only [T, Tinv]; rw [nonphysEquivMat_inv]
  ext1 u; refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [ContinuousLinearMap.comp_apply, matOpCLM_apply, Fin.sum_univ_two,
        liftConstMatOp_apply, nonphysEquivMat_def, Matrix.neg_apply, mat2_00, mat2_01, mat2_10,
        mat2_11, neg_apply, ContinuousLinearMap.id_apply, smul_apply, zero_smul, one_smul, neg_smul,
        zero_add, add_zero, neg_zero, neg_neg, nonphysPartner2SmoothOp_apply_one,
        nonphysPartner2SmoothOp_apply_zero, ajcSmoothOp_apply_zero, ajcSmoothOp_apply_one,
        sub_apply, Pi.sub_apply, map_neg]
      ext x; simp only [_root_.sub_apply, _root_.add_apply, _root_.neg_apply, _root_.smul_apply,
        smul_eq_mul]; ring
/-- Unitary conjugation by `T = (0, 1; -1, 0)` maps `\widetilde H_aJC^{(1)}` to
`H_aJC(√(δ² - λ²), λ) - I` on `SpinorSchwartz`. -/
theorem nonphysEquiv_conj_nonphysPartner2SchwartzOp (δ lam : ℝ) :
    let T := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) nonphysEquivMat)
    let Tinv := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) nonphysEquivMat⁻¹)
    (T.comp (nonphysPartner2SchwartzOp δ lam)).comp Tinv =
      ajcSchwartzOp (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ) -
        ContinuousLinearMap.id ℂ SpinorSchwartz := by
  intro T Tinv
  have hl : ∀ C u, toSpinorSmoothTopCLM (matOpCLM (liftConstMatOp C) u) =
      matOpCLM (liftConstMatOp C) (toSpinorSmoothTopCLM u) := fun C u ↦
    matOpCLM_toSpinorSmoothTopCLM _ _ (fun _ _ _ ↦ by simp) u
  exact schwartz_intertwine_of_smooth (nonphysEquiv_conj_nonphysPartner2SmoothOp ⊤ δ lam)
    (fun u ↦ by simp [T, Tinv, ContinuousLinearMap.comp_apply, hl]) (fun u ↦ by simp [map_sub])

end DarbouxDerivation

end Papers.arxiv_2504_19943
