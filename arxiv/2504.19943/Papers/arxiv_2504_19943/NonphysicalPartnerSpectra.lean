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

public import Papers.arxiv_2504_19943.NonphysicalPartners

/-!
# Detuned Nonphysical-Seed Partner Spectra, Kernels, and Symmetries

Formalizes the partner spectra, eigenstates, Hilbert-space completeness, state correspondences,
exact finite-dimensional kernels, `L²` formal adjointness, conserved symmetries `S₁ = L₁⁺ L₁` and
`S₂ = L₂⁺ L₂`, and Figure 3 benchmarks for Section 5.1 of `arXiv:2504.19943v2`.

## Main declarations

* Option 1 (Eqs (5.5)–(5.9)): `nonphysPartner1GroundSchwartz`, `nonphysPartner1StateSchwartz`,
  `nonphysIntertwiner1Schwartz_physState`, `ker_nonphysIntertwiner1Smooth_eq_span`,
  `finrank_ker_nonphysAdjointIntertwiner1Schwartz`, `nonphysSymmetry1Schwartz`,
  `nonphysSymmetry1Schwartz_eq_linearComb`.
* Option 2 (Eqs (5.15)–(5.18)): `nonphysPartner2GroundSchwartz`, `nonphysPartner2StateSchwartz`,
  `nonphysIntertwiner2Schwartz_physState`, `ker_nonphysIntertwiner2Smooth_eq_span`,
  `finrank_ker_nonphysAdjointIntertwiner2Schwartz`, `nonphysSymmetry2Schwartz`,
  `nonphysSymmetry2Schwartz_eq_linearComb`.
* Fig. 3 (`25_JC_13august_arxiv_V2.tex`, lines 693–1019): `fig3_nonphys1_benchmark`,
  `fig3_nonphys2_benchmark`.

## Source correspondence

* Section 5.1 (`25_JC_13august_arxiv_V2.tex`, lines 731–787 and 964–1019):
  * Eqs (5.5)–(5.9): `nonphysPartner1GroundSchwartz`,
    `nonphysPartner1StateSchwartz`, `nonphysIntertwiner1Schwartz_physState`,
    `ker_nonphysIntertwiner1Smooth_eq_span`, `nonphysSymmetry1Schwartz`,
    `nonphysSymmetry1Schwartz_eq_linearComb`.
  * Eqs (5.15)–(5.18): `nonphysPartner2GroundSchwartz`, `nonphysPartner2StateSchwartz`,
    `nonphysIntertwiner2Schwartz_physState`, `ker_nonphysIntertwiner2Smooth_eq_span`,
    `nonphysSymmetry2Schwartz`, `nonphysSymmetry2Schwartz_eq_linearComb`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Matrix SchwartzMap SmoothMap TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2504_19943

/-! ### 3. Detuned Partner Spectra and Eigenstates (Eqs. (5.5), (5.15)) -/

section PartnerSpectra
private lemma sub_id_eigen (H : SpinorSchwartz →L[ℂ] SpinorSchwartz) (ψ : SpinorSchwartz)
    {a b : ℂ} (hH : H ψ = a • ψ) (hab : b = a - 1) :
    (H - ContinuousLinearMap.id ℂ SpinorSchwartz) ψ = b • ψ := by
  rw [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, hH, hab]
  nth_rw 2 [← one_smul ℂ ψ]; rw [← sub_smul]
private lemma nonphys_rad_eq_sub_sq (δ : ℝ) {lam : ℝ} (hle : lam ^ 2 ≤ δ ^ 2) (k : ℕ) :
    Real.sqrt (δ ^ 2 - lam ^ 2) ^ 2 + ((k : ℝ) + 1) * lam ^ 2 = δ ^ 2 + (k : ℝ) * lam ^ 2 := by
  rw [Real.sq_sqrt (sub_nonneg.mpr hle)]; ring
/-- Ground-state energy `\widetilde\varepsilon₀ = -1 - √(δ² - λ²)` of `\widetilde H_JC^{(1)}`. -/
def nonphysPartner1GroundEnergy (δ lam : ℝ) : ℝ := -1 - Real.sqrt (δ ^ 2 - lam ^ 2)
theorem nonphysPartner1GroundEnergy_def (δ lam : ℝ) :
    nonphysPartner1GroundEnergy δ lam = -1 - Real.sqrt (δ ^ 2 - lam ^ 2) := rfl
/-- Ground-state spinor `\widetilde\Psi₀ = (0, ψ₀)^T` of `\widetilde H_JC^{(1)}`. -/
def nonphysPartner1GroundSchwartz : SpinorSchwartz := physGroundSchwartz
theorem nonphysPartner1GroundSchwartz_def :
    nonphysPartner1GroundSchwartz = physGroundSchwartz := rfl
/-- The ground-state spinor `nonphysPartner1GroundSchwartz` is nonzero. -/
theorem nonphysPartner1GroundSchwartz_ne_zero : nonphysPartner1GroundSchwartz ≠ 0 :=
  physGroundSchwartz_ne_zero
/-- Smooth ground-state spinor `\widetilde\Psi₀ = (0, ψ₀)^T` of `\widetilde H_JC^{(1)}`. -/
def nonphysPartner1GroundSmooth : SpinorSmooth ⊤ := physGroundSmooth
@[simp, grind =] theorem nonphysPartner1SchwartzOp_nonphysPartner1GroundSchwartz (δ lam : ℝ) :
    nonphysPartner1SchwartzOp δ lam nonphysPartner1GroundSchwartz =
      (nonphysPartner1GroundEnergy δ lam : ℂ) • nonphysPartner1GroundSchwartz := by
  rw [nonphysPartner1SchwartzOp_def, nonphysPartner1GroundSchwartz_def]
  exact sub_id_eigen _ _ (jcSchwartzOp_physGroundSchwartz (Real.sqrt (δ ^ 2 - lam ^ 2)) lam)
    (by simp [physGroundEnergy_def, nonphysPartner1GroundEnergy_def]; ring)
@[simp, grind =] theorem nonphysPartner1SmoothOp_nonphysPartner1GroundSmooth (δ lam : ℝ) :
    nonphysPartner1SmoothOp ⊤ δ lam nonphysPartner1GroundSmooth =
      (nonphysPartner1GroundEnergy δ lam : ℂ) • nonphysPartner1GroundSmooth := by
  simpa [nonphysPartner1GroundSmooth, physGroundSmooth_def, nonphysPartner1GroundSchwartz_def,
    ← toSpinorSmoothTopCLM_nonphysPartner1SchwartzOp, map_smul] using
    congrArg toSpinorSmoothTopCLM (nonphysPartner1SchwartzOp_nonphysPartner1GroundSchwartz δ lam)
/-- Partner excited energies `\widetilde\varepsilon_{k+1}^\pm = k ± √(δ² + k λ²)`. -/
def nonphysPartner1Energy (δ lam : ℝ) (k : ℕ) (plus : Bool) : ℝ :=
  (k : ℝ) + (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2)
theorem nonphysPartner1Energy_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysPartner1Energy δ lam k plus =
      (k : ℝ) + (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) := rfl
/-- Shifted excited-energy identity `\widetilde\varepsilon_{k+2}^\pm = \varepsilon_{k+1}^\pm`. -/
theorem nonphysPartner1Energy_succ_eq_physEnergy (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysPartner1Energy δ lam (k + 1) plus = physEnergy δ lam k plus := by
  simp [nonphysPartner1Energy_def, physEnergy_def]
/-- Partner energy equals detuned `H_JC(√(δ² - λ²))` energy minus `1`. -/
theorem nonphysPartner1Energy_eq_physEnergy_sub_one (δ : ℝ) {lam : ℝ} (hle : lam ^ 2 ≤ δ ^ 2)
    (k : ℕ) (plus : Bool) : nonphysPartner1Energy δ lam k plus =
      physEnergy (Real.sqrt (δ ^ 2 - lam ^ 2)) lam k plus - 1 := by
  rw [nonphysPartner1Energy_def, physEnergy_def, Real.sq_sqrt (sub_nonneg.mpr hle)]
  rw [show δ ^ 2 - lam ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2 = δ ^ 2 + (k : ℝ) * lam ^ 2 by
    push_cast; ring]; push_cast; ring
/-- Excited eigenstate `\widetilde\Psi_{k+1}^\pm` of `\widetilde H_JC^{(1)}` in `SpinorSchwartz`. -/
def nonphysPartner1StateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSchwartz :=
  spinorVec ((Real.sqrt (δ ^ 2 - lam ^ 2) + (if plus then 1 else -1) *
      Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC k)
    ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1))
theorem nonphysPartner1StateSchwartz_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysPartner1StateSchwartz δ lam k plus = spinorVec ((Real.sqrt (δ ^ 2 - lam ^ 2) +
      (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC k)
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1)) := rfl
@[simp, grind =] theorem nonphysPartner1StateSchwartz_zero (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysPartner1StateSchwartz δ lam k plus 0 = ((Real.sqrt (δ ^ 2 - lam ^ 2) +
      (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) : ℝ) : ℂ) •
        hermiteSchwartzC k := rfl
@[simp, grind =] theorem nonphysPartner1StateSchwartz_one (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysPartner1StateSchwartz δ lam k plus 1 =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • hermiteSchwartzC (k + 1) := rfl
/-- Smooth excited eigenstate `\widetilde\Psi_{k+1}^\pm` of `\widetilde H_JC^{(1)}`. -/
def nonphysPartner1StateSmooth (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSmooth ⊤ :=
  toSpinorSmoothTopCLM (nonphysPartner1StateSchwartz δ lam k plus)
/-- Every excited state `nonphysPartner1StateSchwartz` is nonzero for `λ ≠ 0`. -/
theorem nonphysPartner1StateSchwartz_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (k : ℕ) (plus : Bool) : nonphysPartner1StateSchwartz δ lam k plus ≠ 0 := by
  intro h; have h1 := congrFun h 1
  simp only [nonphysPartner1StateSchwartz_one, Pi.zero_apply, smul_eq_zero] at h1
  exact h1.elim (fun hc ↦ mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hlam
    (Complex.ofReal_eq_zero.mp hc)) (hermiteSchwartzC_ne_zero (k + 1))
/-- Identification of `nonphysPartner1StateSchwartz` with `physStateSchwartz` at `√(δ² - λ²)`. -/
theorem nonphysPartner1StateSchwartz_eq_physStateSchwartz (δ : ℝ) {lam : ℝ}
    (hle : lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) : nonphysPartner1StateSchwartz δ lam k plus =
      physStateSchwartz (Real.sqrt (δ ^ 2 - lam ^ 2)) lam k plus := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [nonphys_rad_eq_sub_sq δ hle k]
@[simp, grind =] theorem nonphysPartner1SchwartzOp_nonphysPartner1StateSchwartz (δ : ℝ) {lam : ℝ}
    (hle : lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) :
    nonphysPartner1SchwartzOp δ lam (nonphysPartner1StateSchwartz δ lam k plus) =
      (nonphysPartner1Energy δ lam k plus : ℂ) • nonphysPartner1StateSchwartz δ lam k plus := by
  rw [nonphysPartner1SchwartzOp_def, nonphysPartner1StateSchwartz_eq_physStateSchwartz δ hle]
  exact sub_id_eigen _ _ (jcSchwartzOp_physStateSchwartz (Real.sqrt (δ ^ 2 - lam ^ 2)) lam k plus)
    (by rw [nonphysPartner1Energy_eq_physEnergy_sub_one δ hle]; push_cast; ring)
@[simp, grind =] theorem nonphysPartner1SmoothOp_nonphysPartner1StateSmooth (δ : ℝ) {lam : ℝ}
    (hle : lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) :
    nonphysPartner1SmoothOp ⊤ δ lam (nonphysPartner1StateSmooth δ lam k plus) =
      (nonphysPartner1Energy δ lam k plus : ℂ) • nonphysPartner1StateSmooth δ lam k plus := by
  simpa [nonphysPartner1StateSmooth, ← toSpinorSmoothTopCLM_nonphysPartner1SchwartzOp,
    map_smul] using congrArg toSpinorSmoothTopCLM
    (nonphysPartner1SchwartzOp_nonphysPartner1StateSchwartz δ hle k plus)
/-- Eigenstates of `\widetilde H_JC^{(1)}` have dense span in `SpinorLp` for `λ ≠ 0, λ² ≤ δ²`. -/
theorem topologicalClosure_span_nonphysPartner1_eq_top (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) : Submodule.topologicalClosure (Submodule.span ℂ
      ({toSpinorLpCLM nonphysPartner1GroundSchwartz} ∪ Set.range fun p : ℕ × Bool ↦
        toSpinorLpCLM (nonphysPartner1StateSchwartz δ lam p.1 p.2))) = ⊤ := by
  simp only [nonphysPartner1GroundSchwartz_def,
    nonphysPartner1StateSchwartz_eq_physStateSchwartz δ hle]
  exact topologicalClosure_span_phys_eq_top (Real.sqrt (δ ^ 2 - lam ^ 2)) hlam
/-- Ground-state energy `\widetilde\varepsilon₀^+ = -1 + √(δ² - λ²)` of `\widetilde H_aJC^{(1)}`. -/
def nonphysPartner2GroundEnergy (δ lam : ℝ) : ℝ := -1 + Real.sqrt (δ ^ 2 - lam ^ 2)
theorem nonphysPartner2GroundEnergy_def (δ lam : ℝ) :
    nonphysPartner2GroundEnergy δ lam = -1 + Real.sqrt (δ ^ 2 - lam ^ 2) := rfl
/-- Ground-state spinor `\widetilde\Psi₀ = (0, ψ₀)^T` of `\widetilde H_aJC^{(1)}`. -/
def nonphysPartner2GroundSchwartz : SpinorSchwartz := physGroundSchwartz
/-- Smooth ground-state spinor `\widetilde\Psi₀ = (0, ψ₀)^T` of `\widetilde H_aJC^{(1)}`. -/
def nonphysPartner2GroundSmooth : SpinorSmooth ⊤ := physGroundSmooth
/-- The ground-state spinor `nonphysPartner2GroundSchwartz` is nonzero. -/
theorem nonphysPartner2GroundSchwartz_ne_zero : nonphysPartner2GroundSchwartz ≠ 0 :=
  physGroundSchwartz_ne_zero
@[simp, grind =] theorem nonphysPartner2SchwartzOp_nonphysPartner2GroundSchwartz (δ lam : ℝ) :
    nonphysPartner2SchwartzOp δ lam nonphysPartner2GroundSchwartz =
      (nonphysPartner2GroundEnergy δ lam : ℂ) • nonphysPartner2GroundSchwartz := by
  rw [nonphysPartner2SchwartzOp_def, nonphysPartner2GroundSchwartz, ← Complex.ofReal_neg]
  exact sub_id_eigen _ _ (jcSchwartzOp_physGroundSchwartz (-Real.sqrt (δ ^ 2 - lam ^ 2)) lam)
    (by simp [physGroundEnergy_def, nonphysPartner2GroundEnergy_def]; ring)
@[simp, grind =] theorem nonphysPartner2SmoothOp_nonphysPartner2GroundSmooth (δ lam : ℝ) :
    nonphysPartner2SmoothOp ⊤ δ lam nonphysPartner2GroundSmooth =
      (nonphysPartner2GroundEnergy δ lam : ℂ) • nonphysPartner2GroundSmooth := by
  simpa [nonphysPartner2GroundSmooth, physGroundSmooth_def, nonphysPartner2GroundSchwartz,
    ← toSpinorSmoothTopCLM_nonphysPartner2SchwartzOp, map_smul] using
    congrArg toSpinorSmoothTopCLM (nonphysPartner2SchwartzOp_nonphysPartner2GroundSchwartz δ lam)
/-- Excited energies `\widetilde\varepsilon_{k+1}^\pm` of `\widetilde H_aJC^{(1)}`. -/
def nonphysPartner2Energy (δ lam : ℝ) (k : ℕ) (plus : Bool) : ℝ :=
  nonphysPartner1Energy δ lam k plus
theorem nonphysPartner2Energy_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysPartner2Energy δ lam k plus = nonphysPartner1Energy δ lam k plus := rfl
/-- Excited eigenstate `\widetilde\Psi_{k+1}^\pm` of `\widetilde H_aJC^{(1)}`. -/
def nonphysPartner2StateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSchwartz :=
  spinorVec ((-Real.sqrt (δ ^ 2 - lam ^ 2) + (if plus then 1 else -1) *
      Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC k)
    ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1))
theorem nonphysPartner2StateSchwartz_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysPartner2StateSchwartz δ lam k plus = spinorVec ((-Real.sqrt (δ ^ 2 - lam ^ 2) +
      (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC k)
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1)) := rfl
@[simp, grind =] theorem nonphysPartner2StateSchwartz_zero (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysPartner2StateSchwartz δ lam k plus 0 = ((-Real.sqrt (δ ^ 2 - lam ^ 2) +
      (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) : ℝ) : ℂ) •
        hermiteSchwartzC k := rfl
@[simp, grind =] theorem nonphysPartner2StateSchwartz_one (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysPartner2StateSchwartz δ lam k plus 1 =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • hermiteSchwartzC (k + 1) := rfl
/-- Smooth excited eigenstate `\widetilde\Psi_{k+1}^\pm` of `\widetilde H_aJC^{(1)}`. -/
def nonphysPartner2StateSmooth (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSmooth ⊤ :=
  toSpinorSmoothTopCLM (nonphysPartner2StateSchwartz δ lam k plus)
/-- Identification of `nonphysPartner2StateSchwartz` with `physStateSchwartz` at `-√(δ² - λ²)`. -/
theorem nonphysPartner2StateSchwartz_eq_physStateSchwartz (δ : ℝ) {lam : ℝ}
    (hle : lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) : nonphysPartner2StateSchwartz δ lam k plus =
      physStateSchwartz (-Real.sqrt (δ ^ 2 - lam ^ 2)) lam k plus := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [nonphys_rad_eq_sub_sq δ hle k]
/-- Every excited state `nonphysPartner2StateSchwartz` is nonzero for `λ ≠ 0`. -/
theorem nonphysPartner2StateSchwartz_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) :
    nonphysPartner2StateSchwartz δ lam k plus ≠ 0 := by
  rw [nonphysPartner2StateSchwartz_eq_physStateSchwartz δ hle]
  exact physStateSchwartz_ne_zero _ hlam k plus
@[simp, grind =] theorem nonphysPartner2SchwartzOp_nonphysPartner2StateSchwartz (δ : ℝ) {lam : ℝ}
    (hle : lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) :
    nonphysPartner2SchwartzOp δ lam (nonphysPartner2StateSchwartz δ lam k plus) =
      (nonphysPartner2Energy δ lam k plus : ℂ) • nonphysPartner2StateSchwartz δ lam k plus := by
  rw [nonphysPartner2SchwartzOp_def, nonphysPartner2StateSchwartz_eq_physStateSchwartz δ hle,
    ← Complex.ofReal_neg]
  exact sub_id_eigen _ _ (jcSchwartzOp_physStateSchwartz (-Real.sqrt (δ ^ 2 - lam ^ 2)) lam k plus)
    (by rw [nonphysPartner2Energy_def, nonphysPartner1Energy_eq_physEnergy_sub_one δ hle,
      physEnergy_def, physEnergy_def, neg_sq]; push_cast; ring)
@[simp, grind =] theorem nonphysPartner2SmoothOp_nonphysPartner2StateSmooth (δ : ℝ) {lam : ℝ}
    (hle : lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) :
    nonphysPartner2SmoothOp ⊤ δ lam (nonphysPartner2StateSmooth δ lam k plus) =
      (nonphysPartner2Energy δ lam k plus : ℂ) • nonphysPartner2StateSmooth δ lam k plus := by
  simpa [nonphysPartner2StateSmooth, ← toSpinorSmoothTopCLM_nonphysPartner2SchwartzOp,
    map_smul] using congrArg toSpinorSmoothTopCLM
    (nonphysPartner2SchwartzOp_nonphysPartner2StateSchwartz δ hle k plus)
/-- Eigenstates of `\widetilde H_aJC^{(1)}` have dense span in `SpinorLp` for `λ ≠ 0, λ² ≤ δ²`. -/
theorem topologicalClosure_span_nonphysPartner2_eq_top (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) : Submodule.topologicalClosure (Submodule.span ℂ
      ({toSpinorLpCLM nonphysPartner2GroundSchwartz} ∪ Set.range fun p : ℕ × Bool ↦
        toSpinorLpCLM (nonphysPartner2StateSchwartz δ lam p.1 p.2))) = ⊤ := by
  simp only [nonphysPartner2GroundSchwartz, nonphysPartner2StateSchwartz_eq_physStateSchwartz δ hle]
  exact topologicalClosure_span_phys_eq_top (-Real.sqrt (δ ^ 2 - lam ^ 2)) hlam

end PartnerSpectra

/-! ### 4. State Correspondence, Exact Kernels & Adjointness (Eqs. (5.6)–(5.7), (5.16)–(5.17)) -/

section CorrespondenceAndKernels
private lemma upperTriIntertwinerSchwartz_physState (δ lam R c : ℝ) (hc : lam * c = -δ + R)
    (k : ℕ) (plus : Bool) : upperTriIntertwinerSchwartz c (physStateSchwartz δ lam k plus) =
      (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • spinorVec ((R + (if plus then 1 else -1) *
        Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC (k + 1))
        ((Real.sqrt (((k + 1) + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 2)) := by
  have hcC : (lam : ℂ) * (c : ℂ) = -(δ : ℂ) + (R : ℂ) := by exact_mod_cast hc
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [upperTriIntertwinerSchwartz_zero, physStateSchwartz_zero, physStateSchwartz_one,
      Pi.smul_apply, spinorVec_zero, map_smul, creatSchwartzCLM_hermiteSchwartzC,
      ← Complex.coe_smul, smul_smul, ← add_smul]
    refine congrArg (· • hermiteSchwartzC (k + 1)) ?_
    push_cast; linear_combination (Real.sqrt ((k : ℝ) + 1) : ℂ) * hcC
  · simp only [upperTriIntertwinerSchwartz_one, physStateSchwartz_one, Pi.smul_apply,
      spinorVec_one, map_smul, creatSchwartzCLM_hermiteSchwartzC, ← Complex.coe_smul, smul_smul]
    refine congrArg (· • hermiteSchwartzC (k + 2)) ?_; push_cast; ring
/-- Forward action of `L₁` mapping `Ψ_{k+1}^±` onto `√(k + 1) • \widetilde\Psi_{k+2}^±`. -/
theorem nonphysIntertwiner1Schwartz_physState (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (k : ℕ) (plus : Bool) : nonphysIntertwiner1Schwartz δ lam (physStateSchwartz δ lam k plus) =
      (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • nonphysPartner1StateSchwartz δ lam (k + 1) plus := by
  rw [nonphysIntertwiner1Schwartz_eq_upperTri]
  simpa [nonphysPartner1StateSchwartz_def] using upperTriIntertwinerSchwartz_physState δ lam
    (Real.sqrt (δ ^ 2 - lam ^ 2)) (nonphysK1 δ lam) (mul_nonphysK1 δ hlam) k plus
/-- Forward action of `L₂` mapping `Ψ_{k+1}^±` onto `√(k + 1) • \widetilde\Psi_{k+2}^±`. -/
theorem nonphysIntertwiner2Schwartz_physState (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (k : ℕ) (plus : Bool) : nonphysIntertwiner2Schwartz δ lam (physStateSchwartz δ lam k plus) =
      (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • nonphysPartner2StateSchwartz δ lam (k + 1) plus := by
  rw [nonphysIntertwiner2Schwartz_eq_upperTri]
  simpa [nonphysPartner2StateSchwartz_def] using upperTriIntertwinerSchwartz_physState δ lam
    (-Real.sqrt (δ ^ 2 - lam ^ 2)) (-nonphysK2 δ lam) (mul_neg_nonphysK2 δ hlam) k plus
private lemma upperTriAdjointSchwartz_partnerState {δ lam R c : ℝ} (hlam : lam ≠ 0)
    (hc : lam * c = -δ + R) (hR : R ^ 2 = δ ^ 2 - lam ^ 2) (k : ℕ) (plus : Bool) :
    let r : ℝ := (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)
    upperTriAdjointSchwartz c (spinorVec ((R + r : ℝ) • hermiteSchwartzC (k + 1))
        ((Real.sqrt (((k + 1) + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 2))) =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * (R + r) / (δ + r) : ℝ) : ℂ) •
        physStateSchwartz δ lam k plus := by
  intro r
  have hr2 : r ^ 2 = δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2 := by
    dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; cases plus <;> simp
  have hhdr : (δ : ℂ) + (r : ℂ) ≠ 0 := mod_cast (by
    intro h0; have : r = -δ := by linarith
    rw [this, neg_sq] at hr2
    linarith [mul_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ)) (sq_pos_of_ne_zero hlam)] :
    δ + r ≠ 0)
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  have hr2C : (r : ℂ) ^ 2 = (δ : ℂ) ^ 2 + ((k : ℂ) + 1) * (lam : ℂ) ^ 2 := by
    exact_mod_cast (by push_cast at hr2; exact hr2 : r ^ 2 = δ ^ 2 + ((k : ℝ) + 1) * lam ^ 2)
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [upperTriAdjointSchwartz_zero, spinorVec_zero, ← Complex.coe_smul, map_smul,
      annihSchwartzCLM_hermiteSchwartzC, Nat.add_sub_cancel, Pi.smul_apply, physStateSchwartz_zero,
      smul_smul]
    refine congrArg (· • hermiteSchwartzC k) ?_
    dsimp [r] at hhdr ⊢; push_cast at hhdr ⊢; field_simp [hhdr]
  · simp only [upperTriAdjointSchwartz_one, spinorVec_zero, spinorVec_one, ← Complex.coe_smul,
      map_smul, show k + 2 = (k + 1) + 1 by omega, annihSchwartzCLM_hermiteSchwartzC,
      Nat.add_sub_cancel, Pi.smul_apply, physStateSchwartz_one, smul_smul, ← add_smul]
    refine congrArg (· • hermiteSchwartzC (k + 1)) ?_; push_cast; field_simp [hhdr]
    apply mul_left_cancel₀ hlamC
    rw [show (Real.sqrt ((k : ℝ) + 1) : ℂ) ^ 2 = (k : ℂ) + 1 from
        by exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1),
      show (Real.sqrt ((k : ℝ) + 1 + 1) : ℂ) ^ 2 = (k : ℂ) + 2 from
        by exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1 + 1)]
    linear_combination (R + r : ℂ) * (δ + r : ℂ) * (mod_cast hc : (lam : ℂ) * c = -δ + R) +
      (δ + r : ℂ) * ((mod_cast hR : (R : ℂ) ^ 2 = δ ^ 2 - lam ^ 2) - hr2C) + (R + r : ℂ) * hr2C
/-- Adjoint action of `L₁⁺` mapping `\widetilde\Psi_{k+2}^±` onto a multiple of `Ψ_{k+1}^±`. -/
theorem nonphysAdjointIntertwiner1Schwartz_nonphysPartner1State (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) :
    nonphysAdjointIntertwiner1Schwartz δ lam (nonphysPartner1StateSchwartz δ lam (k + 1) plus) =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * (Real.sqrt (δ ^ 2 - lam ^ 2) + (if plus then 1 else -1) *
          Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)) /
        (δ + (if plus then 1 else -1) *
          Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)) : ℝ) : ℂ) •
        physStateSchwartz δ lam k plus := by
  rw [nonphysAdjointIntertwiner1Schwartz_eq_upperTri]
  simpa [nonphysPartner1StateSchwartz_def] using upperTriAdjointSchwartz_partnerState hlam
    (mul_nonphysK1 δ hlam) (Real.sq_sqrt (sub_nonneg.mpr hle)) k plus
/-- Adjoint action of `L₂⁺` mapping `\widetilde\Psi_{k+2}^±` onto a multiple of `Ψ_{k+1}^±`. -/
theorem nonphysAdjointIntertwiner2Schwartz_nonphysPartner2State (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) :
    nonphysAdjointIntertwiner2Schwartz δ lam (nonphysPartner2StateSchwartz δ lam (k + 1) plus) =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * (-Real.sqrt (δ ^ 2 - lam ^ 2) + (if plus then 1 else -1) *
          Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)) /
        (δ + (if plus then 1 else -1) *
          Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)) : ℝ) : ℂ) •
        physStateSchwartz δ lam k plus := by
  rw [nonphysAdjointIntertwiner2Schwartz_eq_upperTri]
  simpa [nonphysPartner2StateSchwartz_def] using upperTriAdjointSchwartz_partnerState hlam
    (mul_neg_nonphysK2 δ hlam) (by rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hle)]) k plus
private lemma upperTriIntertwinerSchwartz_physGround {δ lam R c : ℝ} (hδ : 0 ≤ δ)
    (hc : lam * c = -δ + R) : (lam : ℂ) • upperTriIntertwinerSchwartz c physGroundSchwartz =
      spinorVec ((R + (-1 : ℝ) * Real.sqrt (δ ^ 2 + (0 : ℕ) * lam ^ 2) : ℝ) • hermiteSchwartzC 0)
        ((Real.sqrt ((0 + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC 1) := by
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [Pi.smul_apply, upperTriIntertwinerSchwartz_zero, physGroundSchwartz_zero,
      physGroundSchwartz_one, map_zero, zero_add, spinorVec_zero, ← Complex.coe_smul, smul_smul,
      Nat.cast_zero, zero_mul, add_zero, Real.sqrt_sq hδ]
    exact congrArg (· • hermiteSchwartzC 0) (by exact_mod_cast (by linarith : lam * c = R + -1 * δ))
  · simp [Complex.coe_smul]
/-- Action of `L₁` on the initial ground state for `δ ≥ 0`: `λ L₁ Ψ₀⁻ = \widetilde\Psi₁⁻`. -/
theorem nonphysIntertwiner1Schwartz_physGround {δ : ℝ} (hδ : 0 ≤ δ) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam : ℂ) • nonphysIntertwiner1Schwartz δ lam physGroundSchwartz =
      nonphysPartner1StateSchwartz δ lam 0 false := by
  rw [nonphysIntertwiner1Schwartz_eq_upperTri]
  simpa [nonphysPartner1StateSchwartz_def] using
    upperTriIntertwinerSchwartz_physGround hδ (mul_nonphysK1 δ hlam)
/-- Action of `L₂` on the initial ground state for `δ ≥ 0`: `λ L₂ Ψ₀⁻ = \widetilde\Psi₁⁻`. -/
theorem nonphysIntertwiner2Schwartz_physGround {δ : ℝ} (hδ : 0 ≤ δ) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam : ℂ) • nonphysIntertwiner2Schwartz δ lam physGroundSchwartz =
      nonphysPartner2StateSchwartz δ lam 0 false := by
  rw [nonphysIntertwiner2Schwartz_eq_upperTri]
  simpa [nonphysPartner2StateSchwartz_def] using
    upperTriIntertwinerSchwartz_physGround hδ (mul_neg_nonphysK2 δ hlam)
private lemma finrank_span_pair {V : Type*} [AddCommGroup V] [Module ℂ V] {v₀ v₁ : V}
    (hli : LinearIndependent ℂ ![v₀, v₁]) : Module.finrank ℂ (Submodule.span ℂ {v₀, v₁}) = 2 := by
  have hr : Set.range ![v₀, v₁] = ({v₀, v₁} : Set V) := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]
private lemma ker_upperTriIntertwinerSmooth_eq_span (c : ℝ) :
    let v₀ := nonphysGroundSmooth
    let v₁ := spinorVec ((-c : ℂ) • nonphysHermiteSmooth 1) (Complex.I • nonphysHermiteSmooth 0)
    LinearMap.ker (upperTriIntertwinerSmooth ⊤ c).toLinearMap = Submodule.span ℂ {v₀, v₁} ∧
      Module.finrank ℂ (LinearMap.ker (upperTriIntertwinerSmooth ⊤ c).toLinearMap) = 2 := by
  intro v₀ v₁
  have hv₀ : upperTriIntertwinerSmooth ⊤ c v₀ = 0 := funext fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [v₀]
  have hv₁ : upperTriIntertwinerSmooth ⊤ c v₁ = 0 := funext fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [upperTriIntertwinerSmooth_zero, v₁, spinorVec_zero, spinorVec_one, map_smul,
        creatSmoothCLM_nonphysHermiteSmooth_succ, Nat.cast_zero, zero_add, Real.sqrt_one,
        Complex.ofReal_one]; ext x; simp
    · simp [v₁]
  have hker : LinearMap.ker (upperTriIntertwinerSmooth ⊤ c).toLinearMap =
      Submodule.span ℂ {v₀, v₁} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr
      (Set.insert_subset_iff.mpr ⟨hv₀, Set.singleton_subset_iff.mpr hv₁⟩))
    intro u hu
    have hu0 : creatSmoothCLM ⊤ (u 0) + (c : ℂ) • u 1 = 0 := by simpa using congrFun hu 0
    obtain ⟨b₁, hb₁⟩ := eq_smul_nonphysHermiteSmooth_zero_of_creatSmooth_eq_zero
      (by simpa using congrFun hu 1)
    let d₁ : ℂ := -Complex.I * b₁
    have hd₁ : d₁ • (Complex.I • nonphysHermiteSmooth 0) = u 1 := by
      rw [hb₁, smul_smul]; congr 1; dsimp [d₁]; linear_combination -b₁ * Complex.I_mul_I
    have hdiff0 : creatSmoothCLM ⊤ (u 0 - d₁ • ((-c : ℂ) • nonphysHermiteSmooth 1)) = 0 := by
      rw [map_sub, map_smul, map_smul, creatSmoothCLM_nonphysHermiteSmooth_succ 0]
      simp only [Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, mul_one]
      rw [← hd₁] at hu0; ext x
      have hx := congrArg (fun f : SmoothMap (⊤ : Opens ℝ) ℂ ↦ f x) hu0
      simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, _root_.zero_apply,
        smul_eq_mul] at hx ⊢; linear_combination hx
    obtain ⟨d₀, hd₀⟩ := eq_smul_nonphysHermiteSmooth_zero_of_creatSmooth_eq_zero hdiff0
    rw [show u = d₀ • v₀ + d₁ • v₁ from funext fun i ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [v₀, v₁, eq_add_of_sub_eq hd₀, hd₁]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hli : LinearIndependent ℂ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 := congrFun ha 0; have ha1 := congrFun ha 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, v₀, v₁, nonphysGroundSmooth_zero, nonphysGroundSmooth_one,
      spinorVec_zero, spinorVec_one, smul_zero] at ha0 ha1
    have hc1 : a 1 = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp
      (by simpa [smul_smul] using ha1)).resolve_right
        (nonphysHermiteSmooth_ne_zero 0))).resolve_right Complex.I_ne_zero
    have hc0 : a 0 = 0 :=
      (smul_eq_zero.mp (by simpa [hc1] using ha0)).resolve_right (nonphysHermiteSmooth_ne_zero 0)
    intro i; fin_cases i <;> assumption
  exact ⟨hker, by rw [hker]; exact finrank_span_pair hli⟩
private lemma opActMat_col1_zero {L : SpinorSmooth ⊤ →L[ℂ] SpinorSmooth ⊤}
    {u₀ u₁ : SmoothMap (⊤ : Opens ℝ) ℂ}
    (h : opActMat L (mat2 (nonphysHermiteSmooth 0) u₀ 0 u₁) = 0) : L (spinorVec u₀ u₁) = 0 := by
  refine funext fun i ↦ ?_; have hi := congrFun (congrFun h i) 1
  dsimp only [opActMat_apply, Pi.zero_apply] at hi
  rwa [show (fun j : Fin 2 ↦ mat2 (nonphysHermiteSmooth 0) u₀ 0 u₁ j 1) = spinorVec u₀ u₁ from
    funext fun j ↦ by fin_cases j <;> rfl] at hi
private lemma ker_nonphysIntertwiner_eq_span_aux {δ c lam R : ℝ} (hlam : lam ≠ 0)
    (hc : lam * (-c) = δ + R) (w : SpinorSmooth ⊤)
    (hw0 : w 0 = ((δ : ℂ) + (R : ℂ)) • nonphysHermiteSmooth 1)
    (hw1 : w 1 = (Complex.I * (lam : ℂ)) • nonphysHermiteSmooth 0) :
    LinearMap.ker (upperTriIntertwinerSmooth ⊤ c).toLinearMap =
      Submodule.span ℂ {nonphysGroundSmooth, w} := by
  set v₁ : SpinorSmooth ⊤ :=
    spinorVec ((-c : ℂ) • nonphysHermiteSmooth 1) (Complex.I • nonphysHermiteSmooth 0)
  have heq : (lam : ℂ) • v₁ = w := funext fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Pi.smul_apply, v₁, spinorVec_zero, smul_smul, hw0]
      exact congrArg (· • nonphysHermiteSmooth 1) (by exact_mod_cast hc)
    · simp [v₁, hw1, smul_smul, mul_comm]
  rw [(ker_upperTriIntertwinerSmooth_eq_span c).1, ← heq]
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_) <;>
    intro x hx <;> rcases hx with rfl | rfl
  · exact Submodule.subset_span (Or.inl rfl)
  · have hm := Submodule.smul_mem _ (lam : ℂ)⁻¹ (Submodule.subset_span (Or.inr rfl) :
      (lam : ℂ) • v₁ ∈ Submodule.span ℂ {nonphysGroundSmooth, (lam : ℂ) • v₁})
    rwa [smul_smul, inv_mul_cancel₀ hlamC, one_smul] at hm
  · exact Submodule.subset_span (Or.inl rfl)
  · exact Submodule.smul_mem _ (lam : ℂ) (Submodule.subset_span (Or.inr rfl))
/-- The intertwiner `L₁` annihilates the nonphysical seed state `Φ₀⁺` on `SpinorSmooth ⊤`. -/
theorem nonphysIntertwiner1Smooth_nonphysGround (δ lam : ℝ) :
    nonphysIntertwiner1Smooth ⊤ δ lam nonphysGroundSmooth = 0 :=
  LinearMap.mem_ker.mp ((ker_upperTriIntertwinerSmooth_eq_span (nonphysK1 δ lam)).1 ▸
    Submodule.subset_span (by simp))
/-- The intertwiner `L₁` annihilates the nonphysical seed state `Φ_{-1}⁻` for `λ ≠ 0, λ² ≤ δ²`. -/
theorem nonphysIntertwiner1Smooth_nonphysState_zero_false (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    nonphysIntertwiner1Smooth ⊤ δ lam (nonphysStateSmooth δ lam 0 false) = 0 :=
  opActMat_col1_zero (nonphys1_darboux_intertwine δ hlam hle).1
/-- Two-dimensional smooth kernel characterization `ker(L₁) = span {Φ₀⁺, Φ_{-1}⁻}`. -/
theorem ker_nonphysIntertwiner1Smooth_eq_span (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) : LinearMap.ker (nonphysIntertwiner1Smooth ⊤ δ lam).toLinearMap =
      Submodule.span ℂ {nonphysGroundSmooth, nonphysStateSmooth δ lam 0 false} := by
  have hrad : nonphysRad δ lam 1 = (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) := by
    simpa using nonphysRad_of_le (δ := δ) (lam := lam) (n := 1) (by simpa using hle)
  exact ker_nonphysIntertwiner_eq_span_aux hlam
    (by have := mul_nonphysK1 δ hlam; linarith :
      lam * (-nonphysK1 δ lam) = δ + (-Real.sqrt (δ ^ 2 - lam ^ 2)))
    (nonphysStateSmooth δ lam 0 false) (by simp [hrad, sub_eq_add_neg]) (by simp)
/-- `dim ker(L₁) = 2` on `SpinorSmooth ⊤`. -/
theorem finrank_ker_nonphysIntertwiner1Smooth (δ lam : ℝ) :
    Module.finrank ℂ (LinearMap.ker (nonphysIntertwiner1Smooth ⊤ δ lam).toLinearMap) = 2 :=
  (ker_upperTriIntertwinerSmooth_eq_span (nonphysK1 δ lam)).2
/-- The intertwiner `L₂` annihilates the nonphysical seed state `Φ₀⁺` on `SpinorSmooth ⊤`. -/
theorem nonphysIntertwiner2Smooth_nonphysGround (δ lam : ℝ) :
    nonphysIntertwiner2Smooth ⊤ δ lam nonphysGroundSmooth = 0 :=
  LinearMap.mem_ker.mp ((ker_upperTriIntertwinerSmooth_eq_span (-nonphysK2 δ lam)).1 ▸
    Submodule.subset_span (by simp))
/-- The intertwiner `L₂` annihilates the nonphysical seed state `Φ_{-1}⁺` for `λ ≠ 0, λ² ≤ δ²`. -/
theorem nonphysIntertwiner2Smooth_nonphysState_zero_true (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    nonphysIntertwiner2Smooth ⊤ δ lam (nonphysStateSmooth δ lam 0 true) = 0 :=
  opActMat_col1_zero (nonphys2_darboux_intertwine δ hlam hle).1
/-- Two-dimensional smooth kernel characterization `ker(L₂) = span {Φ₀⁺, Φ_{-1}⁺}`. -/
theorem ker_nonphysIntertwiner2Smooth_eq_span (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) : LinearMap.ker (nonphysIntertwiner2Smooth ⊤ δ lam).toLinearMap =
      Submodule.span ℂ {nonphysGroundSmooth, nonphysStateSmooth δ lam 0 true} := by
  have hrad : nonphysRad δ lam 1 = (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) := by
    simpa using nonphysRad_of_le (δ := δ) (lam := lam) (n := 1) (by simpa using hle)
  exact ker_nonphysIntertwiner_eq_span_aux hlam
    (by have := mul_nonphysK2 δ hlam; linarith :
      lam * (-(-nonphysK2 δ lam)) = δ + Real.sqrt (δ ^ 2 - lam ^ 2))
    (nonphysStateSmooth δ lam 0 true) (by simp [hrad]) (by simp)
/-- `dim ker(L₂) = 2` on `SpinorSmooth ⊤`. -/
theorem finrank_ker_nonphysIntertwiner2Smooth (δ lam : ℝ) :
    Module.finrank ℂ (LinearMap.ker (nonphysIntertwiner2Smooth ⊤ δ lam).toLinearMap) = 2 :=
  (ker_upperTriIntertwinerSmooth_eq_span (-nonphysK2 δ lam)).2
private lemma ker_upperTriIntertwinerSchwartz_eq_bot (c : ℝ) :
    LinearMap.ker (upperTriIntertwinerSchwartz c).toLinearMap = ⊥ := by
  rw [eq_bot_iff]; intro u hu
  have hu1 : u 1 = 0 := creatSchwartzCLM_injective (by simpa using congrFun hu 1)
  have hu0 : u 0 = 0 := creatSchwartzCLM_injective (by simpa [hu1] using congrFun hu 0)
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption
/-- `L₁` is injective on `SpinorSchwartz`: `ker(L₁) = ⊥`. -/
theorem ker_nonphysIntertwiner1Schwartz_eq_bot (δ lam : ℝ) :
    LinearMap.ker (nonphysIntertwiner1Schwartz δ lam).toLinearMap = ⊥ :=
  ker_upperTriIntertwinerSchwartz_eq_bot _
/-- `L₂` is injective on `SpinorSchwartz`: `ker(L₂) = ⊥`. -/
theorem ker_nonphysIntertwiner2Schwartz_eq_bot (δ lam : ℝ) :
    LinearMap.ker (nonphysIntertwiner2Schwartz δ lam).toLinearMap = ⊥ :=
  ker_upperTriIntertwinerSchwartz_eq_bot _
private lemma ker_upperTriAdjointSchwartz_eq_span (c : ℝ) :
    let w₀ := physGroundSchwartz
    let w₁ := spinorVec (hermiteSchwartzC 0) ((-c : ℂ) • hermiteSchwartzC 1)
    LinearMap.ker (upperTriAdjointSchwartz c).toLinearMap = Submodule.span ℂ {w₀, w₁} ∧
      Module.finrank ℂ (LinearMap.ker (upperTriAdjointSchwartz c).toLinearMap) = 2 := by
  intro w₀ w₁
  have hw₀ : upperTriAdjointSchwartz c w₀ = 0 := funext fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [w₀]
  have hw₁ : upperTriAdjointSchwartz c w₁ = 0 := funext fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [w₁]
  have hker : LinearMap.ker (upperTriAdjointSchwartz c).toLinearMap =
      Submodule.span ℂ {w₀, w₁} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr
      (Set.insert_subset_iff.mpr ⟨hw₀, Set.singleton_subset_iff.mpr hw₁⟩))
    intro u hu
    have hu1 : (c : ℂ) • u 0 + annihSchwartzCLM (u 1) = 0 := by simpa using congrFun hu 1
    obtain ⟨d₁, hd₁⟩ := eq_smul_hermiteSchwartzC_zero_of_annihSchwartz_eq_zero
      (by simpa using congrFun hu 0)
    have hdiff1 : annihSchwartzCLM (u 1 - d₁ • ((-c : ℂ) • hermiteSchwartzC 1)) = 0 := by
      rw [map_sub, map_smul, map_smul, annihSchwartzCLM_hermiteSchwartzC]
      simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_smul, Nat.sub_self]
      rw [hd₁] at hu1; ext x
      have hx := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f x) hu1
      simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul] at hx ⊢
      linear_combination hx
    obtain ⟨d₀, hd₀⟩ := eq_smul_hermiteSchwartzC_zero_of_annihSchwartz_eq_zero hdiff1
    rw [show u = d₀ • w₀ + d₁ • w₁ from funext fun i ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [w₀, w₁, hd₁, eq_add_of_sub_eq hd₀]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hli : LinearIndependent ℂ ![w₀, w₁] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 := congrFun ha 0; have ha1 := congrFun ha 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, w₀, w₁, physGroundSchwartz_zero, physGroundSchwartz_one,
      spinorVec_zero, spinorVec_one, smul_zero, zero_add] at ha0 ha1
    have hc1 : a 1 = 0 := (smul_eq_zero.mp ha0).resolve_right (hermiteSchwartzC_ne_zero 0)
    have hc0 : a 0 = 0 :=
      (smul_eq_zero.mp (by simpa [hc1] using ha1)).resolve_right (hermiteSchwartzC_ne_zero 0)
    intro i; fin_cases i <;> assumption
  exact ⟨hker, by rw [hker]; exact finrank_span_pair hli⟩
private lemma upperTriAdjointSchwartz_partnerState_zero {δ lam R c : ℝ} (hδ : 0 ≤ δ)
    (hlam : lam ≠ 0) (hc : lam * c = -δ + R) (hR : R ^ 2 = δ ^ 2 - lam ^ 2) :
    upperTriAdjointSchwartz c (spinorVec
        ((R + Real.sqrt (δ ^ 2 + (0 : ℕ) * lam ^ 2) : ℝ) • hermiteSchwartzC 0)
        ((Real.sqrt ((0 + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC 1)) = 0 := by
  have hker : upperTriAdjointSchwartz c
      (spinorVec (hermiteSchwartzC 0) ((-c : ℂ) • hermiteSchwartzC 1)) = 0 :=
    LinearMap.mem_ker.mp
      ((ker_upperTriAdjointSchwartz_eq_span c).1 ▸ Submodule.subset_span (by simp))
  rw [show spinorVec ((R + Real.sqrt (δ ^ 2 + (0 : ℕ) * lam ^ 2) : ℝ) • hermiteSchwartzC 0)
        ((Real.sqrt ((0 + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC 1) =
      ((R + δ : ℝ) : ℂ) • spinorVec (hermiteSchwartzC 0) ((-c : ℂ) • hermiteSchwartzC 1) from
    funext fun i ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp [← Complex.coe_smul, Real.sqrt_sq hδ]
      · simp only [spinorVec_one, Pi.smul_apply, ← Complex.coe_smul, smul_smul, zero_add,
          Nat.cast_one, Real.sqrt_one, one_mul]
        refine congrArg (· • hermiteSchwartzC 1) ?_; rw [Complex.ofReal_add, mul_neg]
        apply mul_left_cancel₀ (mod_cast hlam : (lam : ℂ) ≠ 0)
        linear_combination ((R : ℂ) + (δ : ℂ)) * (mod_cast hc : (lam : ℂ) * c = -δ + R) +
          (mod_cast hR : (R : ℂ) ^ 2 = δ ^ 2 - lam ^ 2),
    map_smul, hker, smul_zero]
/-- The adjoint intertwiner `L₁⁺` annihilates the partner ground state `\widetilde\Psi₀`. -/
theorem nonphysAdjointIntertwiner1Schwartz_nonphysPartner1Ground (δ lam : ℝ) :
    nonphysAdjointIntertwiner1Schwartz δ lam nonphysPartner1GroundSchwartz = 0 :=
  LinearMap.mem_ker.mp ((ker_upperTriAdjointSchwartz_eq_span (nonphysK1 δ lam)).1 ▸
    Submodule.subset_span (by simp [nonphysPartner1GroundSchwartz_def]))
/-- The adjoint intertwiner `L₁⁺` annihilates the gained state `\widetilde\Psi₁⁺` (`δ ≥ 0`). -/
theorem nonphysAdjointIntertwiner1Schwartz_nonphysPartner1State_zero {δ : ℝ} (hδ : 0 ≤ δ)
    {lam : ℝ} (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    nonphysAdjointIntertwiner1Schwartz δ lam (nonphysPartner1StateSchwartz δ lam 0 true) = 0 := by
  rw [nonphysAdjointIntertwiner1Schwartz_eq_upperTri]
  simpa [nonphysPartner1StateSchwartz_def] using upperTriAdjointSchwartz_partnerState_zero hδ hlam
    (mul_nonphysK1 δ hlam) (Real.sq_sqrt (sub_nonneg.mpr hle))
/-- `dim ker(L₁⁺) = 2` on `SpinorSchwartz`. -/
theorem finrank_ker_nonphysAdjointIntertwiner1Schwartz (δ lam : ℝ) : Module.finrank ℂ
    (LinearMap.ker (nonphysAdjointIntertwiner1Schwartz δ lam).toLinearMap) = 2 :=
  (ker_upperTriAdjointSchwartz_eq_span (nonphysK1 δ lam)).2
/-- The adjoint intertwiner `L₂⁺` annihilates the partner ground state `\widetilde\Psi₀`. -/
theorem nonphysAdjointIntertwiner2Schwartz_nonphysPartner2Ground (δ lam : ℝ) :
    nonphysAdjointIntertwiner2Schwartz δ lam nonphysPartner2GroundSchwartz = 0 :=
  LinearMap.mem_ker.mp ((ker_upperTriAdjointSchwartz_eq_span (-nonphysK2 δ lam)).1 ▸
    Submodule.subset_span (by simp [nonphysPartner2GroundSchwartz]))
/-- The adjoint intertwiner `L₂⁺` annihilates the gained state `\widetilde\Psi₁⁺` (`δ ≥ 0`). -/
theorem nonphysAdjointIntertwiner2Schwartz_nonphysPartner2State_zero {δ : ℝ} (hδ : 0 ≤ δ)
    {lam : ℝ} (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    nonphysAdjointIntertwiner2Schwartz δ lam (nonphysPartner2StateSchwartz δ lam 0 true) = 0 := by
  rw [nonphysAdjointIntertwiner2Schwartz_eq_upperTri]
  simpa [nonphysPartner2StateSchwartz_def] using upperTriAdjointSchwartz_partnerState_zero hδ hlam
    (mul_neg_nonphysK2 δ hlam) (by rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hle)])
/-- `dim ker(L₂⁺) = 2` on `SpinorSchwartz`. -/
theorem finrank_ker_nonphysAdjointIntertwiner2Schwartz (δ lam : ℝ) : Module.finrank ℂ
    (LinearMap.ker (nonphysAdjointIntertwiner2Schwartz δ lam).toLinearMap) = 2 :=
  (ker_upperTriAdjointSchwartz_eq_span (-nonphysK2 δ lam)).2
private lemma inner_toSpinorLp_upperTriIntertwinerSchwartz (c : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM (upperTriIntertwinerSchwartz c u)) (toSpinorLpCLM v) =
      inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (upperTriAdjointSchwartz c v)) := by
  symm; refine inner_toSpinorLp_matOpCLM _ _ ?_ u v
  intro i j f g; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    dsimp only [mat2_00, mat2_01, mat2_10, mat2_11]
  · exact inner_toLp_annihSchwartzCLM f g
  · simp
  · simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
  · exact inner_toLp_annihSchwartzCLM f g
/-- `L²(ℝ; ℂ)²` formal adjointness between `L₁` and `L₁⁺` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_nonphysIntertwiner1 (δ lam : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM (nonphysIntertwiner1Schwartz δ lam u)) (toSpinorLpCLM v) =
      inner ℂ (toSpinorLpCLM u)
        (toSpinorLpCLM (nonphysAdjointIntertwiner1Schwartz δ lam v)) :=
  inner_toSpinorLp_upperTriIntertwinerSchwartz (nonphysK1 δ lam) u v
/-- `L²(ℝ; ℂ)²` formal adjointness between `L₂` and `L₂⁺` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_nonphysIntertwiner2 (δ lam : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM (nonphysIntertwiner2Schwartz δ lam u)) (toSpinorLpCLM v) =
      inner ℂ (toSpinorLpCLM u)
        (toSpinorLpCLM (nonphysAdjointIntertwiner2Schwartz δ lam v)) :=
  inner_toSpinorLp_upperTriIntertwinerSchwartz (-nonphysK2 δ lam) u v
end CorrespondenceAndKernels

/-! ### 5. Symmetries `S₁`, `S₂` & `δ = 3, λ = 5/4` Benchmark (Eqs. (5.8)–(5.9), (5.18), Fig. 3) -/

section SymmetriesAndBenchmark
/-- Factored conserved symmetry operator `S₁ = L₁⁺ L₁` on `SpinorSchwartz`. -/
def nonphysSymmetry1Schwartz (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  (nonphysAdjointIntertwiner1Schwartz δ lam).comp (nonphysIntertwiner1Schwartz δ lam)
theorem nonphysSymmetry1Schwartz_def (δ lam : ℝ) : nonphysSymmetry1Schwartz δ lam =
    (nonphysAdjointIntertwiner1Schwartz δ lam).comp (nonphysIntertwiner1Schwartz δ lam) := rfl
/-- Factored conserved symmetry operator `S₂ = L₂⁺ L₂` on `SpinorSchwartz`. -/
def nonphysSymmetry2Schwartz (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  (nonphysAdjointIntertwiner2Schwartz δ lam).comp (nonphysIntertwiner2Schwartz δ lam)
theorem nonphysSymmetry2Schwartz_def (δ lam : ℝ) : nonphysSymmetry2Schwartz δ lam =
    (nonphysAdjointIntertwiner2Schwartz δ lam).comp (nonphysIntertwiner2Schwartz δ lam) := rfl
private lemma upperTri_symmetry_eq_matOpCLM (c : ℝ) :
    (upperTriAdjointSchwartz c).comp (upperTriIntertwinerSchwartz c) =
      matOpCLM (mat2 antiNumberSchwartzCLM ((c : ℂ) • annihSchwartzCLM)
        ((c : ℂ) • creatSchwartzCLM)
        (antiNumberSchwartzCLM + ((c ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by
  ext1 u; refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [antiNumberSchwartzCLM_def, map_add]
  · simp only [ContinuousLinearMap.comp_apply, upperTriAdjointSchwartz_one,
      upperTriIntertwinerSchwartz_zero, upperTriIntertwinerSchwartz_one, matOpCLM_apply,
      Fin.sum_univ_two, mat2_10, mat2_11, smul_apply, ContinuousLinearMap.id_apply, add_apply,
      antiNumberSchwartzCLM_def]
    ext x; simp only [add_apply, smul_apply, smul_eq_mul]; push_cast; ring
/-- Explicit operator-matrix form `S₁ = (a⁻ a⁺, K₁ a⁻; K₁ a⁺, a⁻ a⁺ + K₁²)` on `SpinorSchwartz`. -/
theorem nonphysSymmetry1Schwartz_eq_matOpCLM (δ lam : ℝ) : nonphysSymmetry1Schwartz δ lam =
    matOpCLM (mat2 antiNumberSchwartzCLM ((nonphysK1 δ lam : ℂ) • annihSchwartzCLM)
      ((nonphysK1 δ lam : ℂ) • creatSchwartzCLM) (antiNumberSchwartzCLM +
        ((nonphysK1 δ lam ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) :=
  upperTri_symmetry_eq_matOpCLM (nonphysK1 δ lam)
/-- Explicit matrix form `S₂ = (a⁻ a⁺, -K₂⁺ a⁻; -K₂⁺ a⁺, a⁻ a⁺ + (K₂⁺)²)` on `SpinorSchwartz`. -/
theorem nonphysSymmetry2Schwartz_eq_matOpCLM (δ lam : ℝ) : nonphysSymmetry2Schwartz δ lam =
    matOpCLM (mat2 antiNumberSchwartzCLM ((-nonphysK2 δ lam : ℂ) • annihSchwartzCLM)
      ((-nonphysK2 δ lam : ℂ) • creatSchwartzCLM) (antiNumberSchwartzCLM +
        ((nonphysK2 δ lam ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by
  simpa [nonphysSymmetry2Schwartz_def, nonphysAdjointIntertwiner2Schwartz_eq_upperTri,
    nonphysIntertwiner2Schwartz_eq_upperTri, neg_sq] using
    upperTri_symmetry_eq_matOpCLM (-nonphysK2 δ lam)
private lemma upperTri_symmetry_eq_linearComb {δ lam R c : ℝ} (hlam : lam ≠ 0)
    (hc : lam * c = -δ + R) (hR : R ^ 2 = δ ^ 2 - lam ^ 2) :
    (upperTriAdjointSchwartz c).comp (upperTriIntertwinerSchwartz c) =
      excitationNumberSchwartzOp + ((c / lam : ℝ) : ℂ) •
        (jcSchwartzOp (δ : ℂ) (lam : ℂ) - excitationNumberSchwartzOp -
          (δ : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz) := by
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  have hc2 : (c : ℂ) ^ 2 * (lam : ℂ) + 2 * (δ : ℂ) * (c : ℂ) + (lam : ℂ) = 0 := by
    apply mul_left_cancel₀ hlamC
    have hcC : (lam : ℂ) * (c : ℂ) = -(δ : ℂ) + (R : ℂ) := by exact_mod_cast hc
    have hRC : (R : ℂ) ^ 2 = (δ : ℂ) ^ 2 - (lam : ℂ) ^ 2 := by exact_mod_cast hR
    linear_combination ((lam : ℂ) * (c : ℂ) + (δ : ℂ) + (R : ℂ)) * hcC + hRC
  rw [upperTri_symmetry_eq_matOpCLM]; ext1 u; refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [matOpCLM_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11,
      FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.id_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, excitationNumberSchwartzOp_apply_zero,
      excitationNumberSchwartzOp_apply_one, jcSchwartzOp_apply_zero, jcSchwartzOp_apply_one] <;>
    ext x
  · simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; push_cast; field_simp [hlamC]; ring
  · have hanti := congrArg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ T (u 1) x)
      antiNumberSchwartzCLM_eq_numberSchwartzCLM_add_one
    simp only [ContinuousLinearMap.id_apply, add_apply] at hanti
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hanti]; push_cast
    field_simp [hlamC]; linear_combination ((u 1) x) * hc2
/-- Linear decomposition `S₁ = N_e + (K₁ / λ)(H_JC - N_e - δ I)` on `SpinorSchwartz`. -/
theorem nonphysSymmetry1Schwartz_eq_linearComb (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) : nonphysSymmetry1Schwartz δ lam =
      excitationNumberSchwartzOp + ((nonphysK1 δ lam / lam : ℝ) : ℂ) •
        (jcSchwartzOp (δ : ℂ) (lam : ℂ) - excitationNumberSchwartzOp -
          (δ : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz) :=
  upperTri_symmetry_eq_linearComb hlam (mul_nonphysK1 δ hlam) (Real.sq_sqrt (sub_nonneg.mpr hle))
/-- Linear decomposition `S₂ = N_e - (K₂⁺ / λ)(H_JC - N_e - δ I)` on `SpinorSchwartz`. -/
theorem nonphysSymmetry2Schwartz_eq_linearComb (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) : nonphysSymmetry2Schwartz δ lam =
      excitationNumberSchwartzOp - ((nonphysK2 δ lam / lam : ℝ) : ℂ) •
        (jcSchwartzOp (δ : ℂ) (lam : ℂ) - excitationNumberSchwartzOp -
          (δ : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz) := by
  have hns := neg_smul ((nonphysK2 δ lam / lam : ℝ) : ℂ)
    (jcSchwartzOp (δ : ℂ) (lam : ℂ) - excitationNumberSchwartzOp -
      (δ : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz)
  rw [nonphysSymmetry2Schwartz_def, nonphysAdjointIntertwiner2Schwartz_eq_upperTri,
    nonphysIntertwiner2Schwartz_eq_upperTri,
    upperTri_symmetry_eq_linearComb hlam (mul_neg_nonphysK2 δ hlam)
      (by rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hle)]), neg_div, Complex.ofReal_neg, hns,
    ← sub_eq_add_neg]
private lemma comm_of_intertwine {H H' L L' : SpinorSchwartz →L[ℂ] SpinorSchwartz}
    (hL : L.comp H = H'.comp L) (hL' : H.comp L' = L'.comp H') :
    H.comp (L'.comp L) = (L'.comp L).comp H := by
  rw [← ContinuousLinearMap.comp_assoc, hL', ContinuousLinearMap.comp_assoc, ← hL,
    ← ContinuousLinearMap.comp_assoc]
/-- `[H_JC, S₁] = 0` on `SpinorSchwartz`. -/
theorem jcSchwartzOp_comm_nonphysSymmetry1Schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) :
    (jcSchwartzOp (δ : ℂ) (lam : ℂ)).comp (nonphysSymmetry1Schwartz δ lam) =
      (nonphysSymmetry1Schwartz δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) :=
  comm_of_intertwine (nonphysIntertwiner1Schwartz_comp_jcSchwartzOp δ hlam hle)
    (jcSchwartzOp_comp_nonphysAdjointIntertwiner1Schwartz δ hlam hle)
/-- `[H_JC, S₂] = 0` on `SpinorSchwartz`. -/
theorem jcSchwartzOp_comm_nonphysSymmetry2Schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hle : lam ^ 2 ≤ δ ^ 2) :
    (jcSchwartzOp (δ : ℂ) (lam : ℂ)).comp (nonphysSymmetry2Schwartz δ lam) =
      (nonphysSymmetry2Schwartz δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) :=
  comm_of_intertwine (nonphysIntertwiner2Schwartz_comp_jcSchwartzOp δ hlam hle)
    (jcSchwartzOp_comp_nonphysAdjointIntertwiner2Schwartz δ hlam hle)
/-- `L²(ℝ; ℂ)²` formal self-adjointness of `S₁` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_nonphysSymmetry1 (δ lam : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (nonphysSymmetry1Schwartz δ lam v)) =
      inner ℂ (toSpinorLpCLM (nonphysSymmetry1Schwartz δ lam u)) (toSpinorLpCLM v) := by
  rw [nonphysSymmetry1Schwartz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← inner_toSpinorLp_nonphysIntertwiner1]
  conv_rhs => rw [← inner_conj_symm, ← inner_toSpinorLp_nonphysIntertwiner1, inner_conj_symm]
/-- `L²(ℝ; ℂ)²` formal self-adjointness of `S₂` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_nonphysSymmetry2 (δ lam : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (nonphysSymmetry2Schwartz δ lam v)) =
      inner ℂ (toSpinorLpCLM (nonphysSymmetry2Schwartz δ lam u)) (toSpinorLpCLM v) := by
  rw [nonphysSymmetry2Schwartz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← inner_toSpinorLp_nonphysIntertwiner2]
  conv_rhs => rw [← inner_conj_symm, ← inner_toSpinorLp_nonphysIntertwiner2, inner_conj_symm]
/-- Concrete spectral benchmark at `(δ = 3, λ = 5/4)` for `\widetilde H_JC^{(1)}` verifying the two
gained levels `\widetilde\varepsilon₀` and `\widetilde\varepsilon₁⁺` and strict energy ordering. -/
theorem fig3_nonphys1_benchmark :
    (nonphysSeedMat1 3 (5 / 4)).det ⟨0, Set.mem_univ 0⟩ ≠ 0 ∧
      nonphysPartner1StateSchwartz 3 (5 / 4) 0 true ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker (nonphysIntertwiner1Smooth ⊤ 3 (5 / 4)).toLinearMap) = 2 ∧
      nonphysPartner1GroundEnergy 3 (5 / 4) < physGroundEnergy 3 ∧
      nonphysPartner1Energy 3 (5 / 4) 0 false = physGroundEnergy 3 ∧
      physGroundEnergy 3 < nonphysPartner1Energy 3 (5 / 4) 0 true ∧
      ∀ k : ℕ, ∀ plus : Bool,
        nonphysPartner1Energy 3 (5 / 4) k plus < physEnergy 3 (5 / 4) k plus := by
  have hsq : (4 : ℝ) < Real.sqrt (3 ^ 2 - (5 / 4 : ℝ) ^ 2) * 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 ^ 2 - (5 / 4 : ℝ) ^ 2),
      Real.sqrt_nonneg (3 ^ 2 - (5 / 4 : ℝ) ^ 2)]
  refine ⟨nonphysSeedMat1_det_ne_zero 3 (by norm_num) _,
    nonphysPartner1StateSchwartz_ne_zero 3 (by norm_num) 0 true,
    finrank_ker_nonphysIntertwiner1Smooth 3 (5 / 4),
    by simp only [nonphysPartner1GroundEnergy_def, physGroundEnergy_def]; linarith,
    by simp [nonphysPartner1Energy_def, physGroundEnergy_def],
    by simp [nonphysPartner1Energy_def, physGroundEnergy_def], fun k plus ↦ ?_⟩
  simp only [nonphysPartner1Energy_def, physEnergy_def]
  set a : ℝ := Real.sqrt (3 ^ 2 + (k : ℝ) * (5 / 4 : ℝ) ^ 2)
  set b : ℝ := Real.sqrt (3 ^ 2 + ((k + 1 : ℕ) : ℝ) * (5 / 4 : ℝ) ^ 2)
  have ha3 : 3 ≤ a := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3) ▸
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; nlinarith)
  have hdiff : b ^ 2 - a ^ 2 = 25 / 16 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
  have hb_sub_a : b - a < 1 := by nlinarith
  cases plus <;> simp <;> linarith
/-- Concrete spectral benchmark at `(δ = 3, λ = 5/4)` for `\widetilde H_aJC^{(1)}` verifying
`\widetilde\varepsilon₁⁻ = ε₀ < \widetilde\varepsilon₀⁺ < \widetilde\varepsilon₁⁺`. -/
theorem fig3_nonphys2_benchmark :
    (nonphysSeedMat2 3 (5 / 4)).det ⟨0, Set.mem_univ 0⟩ ≠ 0 ∧
      nonphysPartner2StateSchwartz 3 (5 / 4) 0 true ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker (nonphysIntertwiner2Smooth ⊤ 3 (5 / 4)).toLinearMap) = 2 ∧
      nonphysPartner2Energy 3 (5 / 4) 0 false = physGroundEnergy 3 ∧
      physGroundEnergy 3 < nonphysPartner2GroundEnergy 3 (5 / 4) ∧
      nonphysPartner2GroundEnergy 3 (5 / 4) < nonphysPartner2Energy 3 (5 / 4) 0 true := by
  have h1 : (0 : ℝ) < Real.sqrt (3 ^ 2 - (5 / 4 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt (3 ^ 2 - (5 / 4 : ℝ) ^ 2) < 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨nonphysSeedMat2_det_ne_zero 3 (by norm_num) _,
    nonphysPartner2StateSchwartz_ne_zero 3 (by norm_num) (by norm_num) 0 true,
    finrank_ker_nonphysIntertwiner2Smooth 3 (5 / 4),
    by simp [nonphysPartner2Energy_def, nonphysPartner1Energy_def, physGroundEnergy_def],
    by simp only [nonphysPartner2GroundEnergy_def, physGroundEnergy_def]; linarith,
    by simp [nonphysPartner2GroundEnergy_def, nonphysPartner2Energy_def,
      nonphysPartner1Energy_def]; linarith⟩
end SymmetriesAndBenchmark

end Papers.arxiv_2504_19943
