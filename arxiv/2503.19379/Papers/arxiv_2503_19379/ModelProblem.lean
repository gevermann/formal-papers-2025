module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Jin, Yinhua Xia, Yan Xu, "Kernel
   compensation method for Maxwell eigenproblem with mimetic finite difference discretization",
   arXiv:2503.19379, https://arxiv.org/abs/2503.19379v1, DOI: https://doi.org/10.1002/num.23171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Model Problem and Bloch Demodulation for Photonic Crystals

This module formalizes Sections 2.1 and 2.2 of Chenhao Jin, Yinhua Xia, and
Yan Xu (`arXiv:2503.19379v1`):

* Equivalence between the full time-harmonic Maxwell system `\eqref{time_harmonic_maxwell}`,
  the magnetic curl-curl eigenproblem `\eqref{magnetic_maxwell}`, and the electric curl-curl
  eigenproblem `\eqref{magnetic_maxwell-E}`.
* Bravais lattices, primitive cells, quasi-periodic fields, Bloch demodulation
  `\eqref{Bloch_thm}`, shifted differential operators `\eqref{shifted_nabla}`, intertwining
  identities, shifted de Rham identities, and equivalence of `\eqref{magnetic_maxwell}` with
  the periodic shifted system `\eqref{curlcurl}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_19379

open MeasureTheory
open scoped InnerProductSpace

section CalculusHelpers

private lemma partialDerivComplex_const_mul (c : ℂ) {f : Euclid3 → ℂ} {x : Euclid3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    partialDerivComplex j (fun y ↦ c * f y) x = c * partialDerivComplex j f x := by
  change (fderiv ℝ (c • f) x) (EuclideanSpace.single j 1) =
    c * (fderiv ℝ f x) (EuclideanSpace.single j 1)
  rw [(hf.hasFDerivAt.const_smul c).fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma partialDerivComplex_mul {f g : Euclid3 → ℂ} {x : Euclid3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDerivComplex j (fun y ↦ f y * g y) x =
      partialDerivComplex j f x * g x + f x * partialDerivComplex j g x := by
  simp only [partialDerivComplex_apply]
  change fderiv ℝ (f * g) x (EuclideanSpace.single j 1) = _
  rw [fderiv_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma partialDerivComplex_cexp {f : Euclid3 → ℂ} {x : Euclid3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    partialDerivComplex j (fun y ↦ Complex.exp (f y)) x =
      Complex.exp (f x) * partialDerivComplex j f x := by
  change (fderiv ℝ (fun y ↦ Complex.exp (f y)) x) (EuclideanSpace.single j 1) =
    Complex.exp (f x) * (fderiv ℝ f x) (EuclideanSpace.single j 1)
  rw [(hf.hasFDerivAt.cexp).fderiv, smul_apply, smul_eq_mul]

private lemma partialDerivComplex_inner_real (α : Euclid3) (j : Fin 3) (x : Euclid3) :
    partialDerivComplex j (fun y ↦ (inner ℝ α y : ℂ)) x = (α j : ℂ) := by
  let L : Euclid3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ α)
  rw [partialDerivComplex_apply, show (fun y ↦ (inner ℝ α y : ℂ)) = L from rfl, L.fderiv]
  simp [L, innerSL_apply_apply, EuclideanSpace.inner_single_right]

private lemma differentiableAt_proj_of_vec {u : Euclid3 → Vec3C} {x : Euclid3}
    (hu : DifferentiableAt ℝ u x) (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ u y j) x :=
  ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp x hu

private lemma contDiff_proj_of_vec {n : ℕ} {u : Euclid3 → Vec3C} (hu : ContDiff ℝ n u)
    (j : Fin 3) : ContDiff ℝ n (fun y ↦ u y j) :=
  ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hu

private lemma contDiff_partialDerivComplex_of_le {m n : ℕ} (j : Fin 3) {f : Euclid3 → ℂ}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialDerivComplex j f) := by
  rw [show partialDerivComplex j f =
      fun x ↦ ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1) (fderiv ℝ f x) from
    funext (partialDerivComplex_apply j f)]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).contDiff.comp
    (hf.fderiv_right (by exact_mod_cast hmn : (m + 1 : WithTop ℕ∞) ≤ n))

private lemma contDiff_classicalCurlVec3C_of_le {m n : ℕ} {u : Euclid3 → Vec3C}
    (hu : ContDiff ℝ n u) (hmn : m + 1 ≤ n) : ContDiff ℝ m (classicalCurlVec3C u) := by
  have hpd (i j : Fin 3) : ContDiff ℝ m (partialDerivComplex i (fun y ↦ u y j)) :=
    contDiff_partialDerivComplex_of_le i (contDiff_proj_of_vec hu j) hmn
  refine contDiff_piLp' 2 fun j ↦ ?_
  fin_cases j
  · simpa only [Fin.zero_eta, classicalCurlVec3C_apply_zero] using (hpd 1 2).sub (hpd 2 1)
  · simpa only [Fin.mk_one, classicalCurlVec3C_apply_one] using (hpd 2 0).sub (hpd 0 2)
  · simpa only [Fin.reduceFinMk, classicalCurlVec3C_apply_two] using (hpd 0 1).sub (hpd 1 0)

private lemma contDiff_ofReal_complex {n : ℕ} {ε : Euclid3 → ℝ} (hε : ContDiff ℝ n ε) :
    ContDiff ℝ n (fun y ↦ (ε y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hε

private lemma contDiff_inv_ofReal_complex {n : ℕ} {ε : Euclid3 → ℝ}
    (hε : ContDiff ℝ n ε) (hε_pos : ∀ x, 0 < ε x) :
    ContDiff ℝ n (fun y ↦ (ε y : ℂ)⁻¹) :=
  (contDiff_ofReal_complex hε).inv fun x ↦ Complex.ofReal_ne_zero.mpr (hε_pos x).ne'

private lemma classicalCurlVec3C_const_smul (c : ℂ) {u : Euclid3 → Vec3C} {x : Euclid3}
    (hu : DifferentiableAt ℝ u x) :
    classicalCurlVec3C (fun y ↦ c • u y) x = c • classicalCurlVec3C u x := by
  have hp := differentiableAt_proj_of_vec hu
  ext j; fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, PiLp.smul_apply,
      smul_eq_mul] <;>
    rw [partialDerivComplex_const_mul c _ (hp _), partialDerivComplex_const_mul c _ (hp _)] <;>
    ring

private lemma classicalDivVec3C_const_smul (c : ℂ) {u : Euclid3 → Vec3C} {x : Euclid3}
    (hu : DifferentiableAt ℝ u x) :
    classicalDivVec3C (fun y ↦ c • u y) x = c * classicalDivVec3C u x := by
  have hp := differentiableAt_proj_of_vec hu
  simp only [classicalDivVec3C_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ partialDerivComplex_const_mul c j (hp j)

private lemma classicalCurlVec3C_smul {ψ : Euclid3 → ℂ} {u : Euclid3 → Vec3C} {x : Euclid3}
    (hψ : DifferentiableAt ℝ ψ x) (hu : DifferentiableAt ℝ u x) :
    classicalCurlVec3C (fun y ↦ ψ y • u y) x =
      ψ x • classicalCurlVec3C u x + crossVec3C (classicalGradScalar3C ψ x) (u x) := by
  have hp := differentiableAt_proj_of_vec hu
  ext j; fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
      classicalGradScalar3C_apply] <;>
    rw [partialDerivComplex_mul _ hψ (hp _), partialDerivComplex_mul _ hψ (hp _)] <;>
    ring

private lemma classicalDivVec3C_smul {ψ : Euclid3 → ℂ} {u : Euclid3 → Vec3C} {x : Euclid3}
    (hψ : DifferentiableAt ℝ ψ x) (hu : DifferentiableAt ℝ u x) :
    classicalDivVec3C (fun y ↦ ψ y • u y) x =
      ψ x * classicalDivVec3C u x + ∑ j : Fin 3, classicalGradScalar3C ψ x j * u x j := by
  have hp := differentiableAt_proj_of_vec hu
  simp only [classicalDivVec3C_apply, PiLp.smul_apply, smul_eq_mul, classicalGradScalar3C_apply]
  have hterm (j : Fin 3) :
      partialDerivComplex j (fun y ↦ ψ y * u y j) x =
        ψ x * partialDerivComplex j (fun y ↦ u y j) x + partialDerivComplex j ψ x * u x j := by
    rw [partialDerivComplex_mul j hψ (hp j)]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma contDiff_exp_inner (c : ℂ) (α : Euclid3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Euclid3 ↦ Complex.exp (c * (inner ℝ α y : ℂ))) :=
  (contDiff_const.mul (Complex.ofRealCLM.comp (innerSL ℝ α)).contDiff).cexp

end CalculusHelpers

section TimeHarmonicMaxwell

/-- Pointwise full time-harmonic Maxwell system with permittivity `ε` and permeability `μ`. -/
def maxwellTimeHarmonic (ω : ℂ) (ε μ : Euclid3 → ℝ) (H E : Euclid3 → Vec3C) (x : Euclid3) :
    Prop :=
  classicalCurlVec3C H x = (Complex.I * ω * (ε x : ℂ)) • E x ∧
    classicalCurlVec3C E x = (-Complex.I * ω * (μ x : ℂ)) • H x ∧
    classicalDivVec3C (fun y ↦ (ε y : ℂ) • E y) x = 0 ∧
    classicalDivVec3C (fun y ↦ (μ y : ℂ) • H y) x = 0

/-- Definitional equality for `maxwellTimeHarmonic`. -/
lemma maxwellTimeHarmonic_def (ω : ℂ) (ε μ : Euclid3 → ℝ) (H E : Euclid3 → Vec3C) (x : Euclid3) :
    maxwellTimeHarmonic ω ε μ H E x =
      (classicalCurlVec3C H x = (Complex.I * ω * (ε x : ℂ)) • E x ∧
        classicalCurlVec3C E x = (-Complex.I * ω * (μ x : ℂ)) • H x ∧
        classicalDivVec3C (fun y ↦ (ε y : ℂ) • E y) x = 0 ∧
        classicalDivVec3C (fun y ↦ (μ y : ℂ) • H y) x = 0) := by unfold maxwellTimeHarmonic; rfl

/-- Pointwise equivalence for `maxwellTimeHarmonic`. -/
@[simp, grind =] lemma maxwellTimeHarmonic_iff (ω : ℂ) (ε μ : Euclid3 → ℝ)
    (H E : Euclid3 → Vec3C) (x : Euclid3) :
    maxwellTimeHarmonic ω ε μ H E x ↔
      classicalCurlVec3C H x = (Complex.I * ω * (ε x : ℂ)) • E x ∧
        classicalCurlVec3C E x = (-Complex.I * ω * (μ x : ℂ)) • H x ∧
        classicalDivVec3C (fun y ↦ (ε y : ℂ) • E y) x = 0 ∧
        classicalDivVec3C (fun y ↦ (μ y : ℂ) • H y) x = 0 := by unfold maxwellTimeHarmonic; rfl

/-- Pointwise magnetic curl-curl eigenproblem for unit permeability and permittivity `ε`. -/
def maxwellMagnetic (ω : ℂ) (ε : Euclid3 → ℝ) (H : Euclid3 → Vec3C) (x : Euclid3) : Prop :=
  classicalCurlVec3C (fun y ↦ (ε y : ℂ)⁻¹ • classicalCurlVec3C H y) x = (ω ^ 2) • H x ∧
    classicalDivVec3C H x = 0

/-- Definitional equality for `maxwellMagnetic`. -/
lemma maxwellMagnetic_def (ω : ℂ) (ε : Euclid3 → ℝ) (H : Euclid3 → Vec3C) (x : Euclid3) :
    maxwellMagnetic ω ε H x =
      (classicalCurlVec3C (fun y ↦ (ε y : ℂ)⁻¹ • classicalCurlVec3C H y) x = (ω ^ 2) • H x ∧
        classicalDivVec3C H x = 0) := by unfold maxwellMagnetic; rfl

/-- Pointwise equivalence for `maxwellMagnetic`. -/
@[simp, grind =] lemma maxwellMagnetic_iff (ω : ℂ) (ε : Euclid3 → ℝ) (H : Euclid3 → Vec3C)
    (x : Euclid3) :
    maxwellMagnetic ω ε H x ↔
      classicalCurlVec3C (fun y ↦ (ε y : ℂ)⁻¹ • classicalCurlVec3C H y) x = (ω ^ 2) • H x ∧
        classicalDivVec3C H x = 0 := by unfold maxwellMagnetic; rfl

/-- Pointwise electric curl-curl eigenproblem for unit permeability and permittivity `ε`. -/
def maxwellElectric (ω : ℂ) (ε : Euclid3 → ℝ) (E : Euclid3 → Vec3C) (x : Euclid3) : Prop :=
  classicalCurlVec3C (classicalCurlVec3C E) x = (ω ^ 2 * (ε x : ℂ)) • E x ∧
    classicalDivVec3C (fun y ↦ (ε y : ℂ) • E y) x = 0

/-- Definitional equality for `maxwellElectric`. -/
lemma maxwellElectric_def (ω : ℂ) (ε : Euclid3 → ℝ) (E : Euclid3 → Vec3C) (x : Euclid3) :
    maxwellElectric ω ε E x =
      (classicalCurlVec3C (classicalCurlVec3C E) x = (ω ^ 2 * (ε x : ℂ)) • E x ∧
        classicalDivVec3C (fun y ↦ (ε y : ℂ) • E y) x = 0) := by unfold maxwellElectric; rfl

/-- Pointwise equivalence for `maxwellElectric`. -/
@[simp, grind =] lemma maxwellElectric_iff (ω : ℂ) (ε : Euclid3 → ℝ) (E : Euclid3 → Vec3C)
    (x : Euclid3) :
    maxwellElectric ω ε E x ↔
      classicalCurlVec3C (classicalCurlVec3C E) x = (ω ^ 2 * (ε x : ℂ)) • E x ∧
        classicalDivVec3C (fun y ↦ (ε y : ℂ) • E y) x = 0 := by unfold maxwellElectric; rfl

/-- Forward reduction from time-harmonic Maxwell (unit permeability) to magnetic curl-curl. -/
theorem maxwellMagnetic_of_maxwellTimeHarmonic {ω : ℂ} {ε : Euclid3 → ℝ}
    {H E : Euclid3 → Vec3C} (hε_pos : ∀ x, 0 < ε x) (hE : ContDiff ℝ 1 E)
    (hM : ∀ x, maxwellTimeHarmonic ω ε (fun _ ↦ 1) H E x) :
    ∀ x, maxwellMagnetic ω ε H x := by
  intro x
  have hfun : (fun y ↦ (ε y : ℂ)⁻¹ • classicalCurlVec3C H y) =
      fun y ↦ (Complex.I * ω) • E y := by
    ext1 y
    have hεy : (ε y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hε_pos y).ne'
    rw [(hM y).1, smul_smul]; congr 1; field_simp
  refine ⟨?_, by simpa using (hM x).2.2.2⟩
  rw [hfun, classicalCurlVec3C_const_smul (Complex.I * ω) (hE.differentiable (by norm_num) x)]
  rcases hM x with ⟨_, hcurlE, _, _⟩
  rw [hcurlE, smul_smul]; congr 1
  simp only [Complex.ofReal_one, mul_one]; ring_nf; simp [Complex.I_sq]

/-- Backward reconstruction of time-harmonic Maxwell from the magnetic curl-curl eigenproblem. -/
theorem maxwellTimeHarmonic_of_maxwellMagnetic {ω : ℂ} {ε : Euclid3 → ℝ} {H : Euclid3 → Vec3C}
    (hω : ω ≠ 0) (hε_pos : ∀ x, 0 < ε x) (hε : ContDiff ℝ 2 ε) (hH : ContDiff ℝ 2 H)
    (hmag : ∀ x, maxwellMagnetic ω ε H x) :
    let E : Euclid3 → Vec3C := fun x ↦ (Complex.I * ω * (ε x : ℂ))⁻¹ • classicalCurlVec3C H x
    ContDiff ℝ 1 E ∧ ∀ x, maxwellTimeHarmonic ω ε (fun _ ↦ 1) H E x := by
  intro E
  have hcurlH_cd : ContDiff ℝ 1 (classicalCurlVec3C H) :=
    contDiff_classicalCurlVec3C_of_le hH (by norm_num)
  have hε_inv_cd : ContDiff ℝ 1 (fun y ↦ (ε y : ℂ)⁻¹) :=
    contDiff_inv_ofReal_complex (hε.of_le (by norm_num)) hε_pos
  have hE_eq : E = fun x ↦ (Complex.I * ω)⁻¹ • ((ε x : ℂ)⁻¹ • classicalCurlVec3C H x) := by
    ext1 x; rw [smul_smul, ← mul_inv]
  have hE_cd : ContDiff ℝ 1 E := by
    rw [hE_eq]; exact (contDiff_const (c := (Complex.I * ω)⁻¹)).smul (hε_inv_cd.smul hcurlH_cd)
  refine ⟨hE_cd, fun x ↦ ?_⟩
  have hIω : Complex.I * ω ≠ 0 := mul_ne_zero Complex.I_ne_zero hω
  have hεx : (ε x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hε_pos x).ne'
  have hεinv_diff : DifferentiableAt ℝ (fun y ↦ (ε y : ℂ)⁻¹ • classicalCurlVec3C H y) x :=
    (hε_inv_cd.smul hcurlH_cd).differentiable (by norm_num) x
  have hcurlH_diff : DifferentiableAt ℝ (classicalCurlVec3C H) x :=
    hcurlH_cd.differentiable (by norm_num) x
  refine ⟨?_, ?_, ?_, by simpa using (hmag x).2⟩
  · dsimp only [E]; rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero hIω hεx), one_smul]
  · rw [hE_eq, classicalCurlVec3C_const_smul (Complex.I * ω)⁻¹ hεinv_diff, (hmag x).1, smul_smul]
    congr 1; simp only [Complex.ofReal_one, mul_one]; rw [mul_inv, Complex.inv_I]; field_simp
  · have hεE : (fun y ↦ (ε y : ℂ) • E y) =
        fun y ↦ (Complex.I * ω)⁻¹ • classicalCurlVec3C H y := by
      ext1 y
      have hεy : (ε y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hε_pos y).ne'
      dsimp only [E]; rw [smul_smul]; congr 1; field_simp
    rw [hεE, classicalDivVec3C_const_smul (Complex.I * ω)⁻¹ hcurlH_diff,
      classicalDivVec3C_classicalCurlVec3C hH x, mul_zero]

/-- Equivalence between the full time-harmonic Maxwell system and the magnetic problem. -/
theorem maxwellTimeHarmonic_iff_maxwellMagnetic {ω : ℂ} {ε : Euclid3 → ℝ} {H : Euclid3 → Vec3C}
    (hω : ω ≠ 0) (hε_pos : ∀ x, 0 < ε x) (hε : ContDiff ℝ 2 ε) (hH : ContDiff ℝ 2 H) :
    (∃ E : Euclid3 → Vec3C,
        ContDiff ℝ 1 E ∧ ∀ x, maxwellTimeHarmonic ω ε (fun _ ↦ 1) H E x) ↔
      ∀ x, maxwellMagnetic ω ε H x :=
  ⟨fun ⟨_, hE, hM⟩ ↦ maxwellMagnetic_of_maxwellTimeHarmonic hε_pos hE hM,
    fun hmag ↦ ⟨_, maxwellTimeHarmonic_of_maxwellMagnetic hω hε_pos hε hH hmag⟩⟩

/-- Forward reduction from time-harmonic Maxwell (unit permeability) to electric curl-curl. -/
theorem maxwellElectric_of_maxwellTimeHarmonic {ω : ℂ} {ε : Euclid3 → ℝ}
    {H E : Euclid3 → Vec3C} (hE : ContDiff ℝ 2 E)
    (hM : ∀ x, maxwellTimeHarmonic ω ε (fun _ ↦ 1) H E x) :
    ∀ x, maxwellElectric ω ε E x := by
  intro x
  have hcurlE_diff : DifferentiableAt ℝ (classicalCurlVec3C E) x :=
    (contDiff_classicalCurlVec3C_of_le (m := 1) hE (by norm_num)).differentiable (by norm_num) x
  have hH_eq : (fun y ↦ (-Complex.I * ω) • H y) = classicalCurlVec3C E := by
    ext1 y; have hy := (hM y).2.1.symm; rw [Complex.ofReal_one, mul_one] at hy; exact hy
  refine ⟨?_, (hM x).2.2.1⟩
  by_cases hω : ω = 0
  · have hzero : (fun y ↦ (-Complex.I * ω) • H y) = 0 := by ext1 y; simp [hω]
    rw [← hH_eq, hzero, hω]; ext j; fin_cases j <;> simp [partialDerivComplex_apply]
  · have hIω : -Complex.I * ω ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hω
    have hH_form : H = fun y ↦ (-Complex.I * ω)⁻¹ • classicalCurlVec3C E y := by
      ext1 y; have hy := congr_fun hH_eq y
      rw [← hy, smul_smul, inv_mul_cancel₀ hIω, one_smul]
    have hH_diff : DifferentiableAt ℝ H x := by
      rw [hH_form]; exact hcurlE_diff.const_smul ((-Complex.I * ω)⁻¹)
    rw [← hH_eq, classicalCurlVec3C_const_smul (-Complex.I * ω) hH_diff, (hM x).1, smul_smul]
    congr 1; ring_nf; simp [Complex.I_sq]

/-- Backward reconstruction of time-harmonic Maxwell from the electric curl-curl eigenproblem. -/
theorem maxwellTimeHarmonic_of_maxwellElectric {ω : ℂ} {ε : Euclid3 → ℝ} {E : Euclid3 → Vec3C}
    (hω : ω ≠ 0) (hE : ContDiff ℝ 2 E)
    (hel : ∀ x, maxwellElectric ω ε E x) :
    let H : Euclid3 → Vec3C := fun x ↦ (-Complex.I * ω)⁻¹ • classicalCurlVec3C E x
    ContDiff ℝ 1 H ∧ ∀ x, maxwellTimeHarmonic ω ε (fun _ ↦ 1) H E x := by
  intro H
  have hcurlE_cd : ContDiff ℝ 1 (classicalCurlVec3C E) :=
    contDiff_classicalCurlVec3C_of_le hE (by norm_num)
  refine ⟨(contDiff_const (c := (-Complex.I * ω)⁻¹)).smul hcurlE_cd, fun x ↦ ?_⟩
  have hIω : -Complex.I * ω ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hω
  have hcurlE_diff : DifferentiableAt ℝ (classicalCurlVec3C E) x :=
    hcurlE_cd.differentiable (by norm_num) x
  refine ⟨?_, ?_, (hel x).2, ?_⟩
  · dsimp only [H]
    rw [classicalCurlVec3C_const_smul (-Complex.I * ω)⁻¹ hcurlE_diff, (hel x).1, smul_smul]
    congr 1; rw [mul_inv, inv_neg, Complex.inv_I, neg_neg]; field_simp
  · dsimp only [H]; rw [smul_smul]
    simp only [Complex.ofReal_one, mul_one, mul_inv_cancel₀ hIω, one_smul]
  · simp only [Complex.ofReal_one, one_smul]; dsimp only [H]
    rw [classicalDivVec3C_const_smul (-Complex.I * ω)⁻¹ hcurlE_diff,
      classicalDivVec3C_classicalCurlVec3C hE x, mul_zero]

/-- Equivalence between the full time-harmonic Maxwell system and the electric problem. -/
theorem maxwellTimeHarmonic_iff_maxwellElectric {ω : ℂ} {ε : Euclid3 → ℝ} {E : Euclid3 → Vec3C}
    (hω : ω ≠ 0) (hE : ContDiff ℝ 2 E) :
    (∃ H : Euclid3 → Vec3C,
        ContDiff ℝ 1 H ∧ ∀ x, maxwellTimeHarmonic ω ε (fun _ ↦ 1) H E x) ↔
      ∀ x, maxwellElectric ω ε E x :=
  ⟨fun ⟨_, _, hM⟩ ↦ maxwellElectric_of_maxwellTimeHarmonic hE hM,
    fun hel ↦ ⟨_, maxwellTimeHarmonic_of_maxwellElectric hω hE hel⟩⟩

/-- Direct equivalence between the magnetic and electric curl-curl eigenproblems (unit
permeability): `H` satisfies `maxwellMagnetic ω ε H` on `ℝ³` iff the reconstructed electric
field `E x := (Complex.I * ω * (ε x : ℂ))⁻¹ • classicalCurlVec3C H x` satisfies
`maxwellElectric ω ε E` and `(H, E)` solves `maxwellTimeHarmonic ω ε (fun _ ↦ 1)`. -/
theorem maxwellMagnetic_iff_maxwellElectric {ω : ℂ} {ε : Euclid3 → ℝ} {H : Euclid3 → Vec3C}
    (hω : ω ≠ 0) (hε_pos : ∀ x, 0 < ε x) (hε : ContDiff ℝ 2 ε) (hH : ContDiff ℝ 2 H) :
    let E : Euclid3 → Vec3C := fun x ↦ (Complex.I * ω * (ε x : ℂ))⁻¹ • classicalCurlVec3C H x
    (∀ x, maxwellMagnetic ω ε H x) ↔
      (∀ x, maxwellElectric ω ε E x) ∧ ∀ x, maxwellTimeHarmonic ω ε (fun _ ↦ 1) H E x := by
  intro E
  have hcurlH_cd : ContDiff ℝ 1 (classicalCurlVec3C H) :=
    contDiff_classicalCurlVec3C_of_le hH (by norm_num)
  have hε_inv_cd : ContDiff ℝ 1 (fun y ↦ (ε y : ℂ)⁻¹) :=
    contDiff_inv_ofReal_complex (hε.of_le (by norm_num)) hε_pos
  have hE_eq : E = fun x ↦ (Complex.I * ω)⁻¹ • ((ε x : ℂ)⁻¹ • classicalCurlVec3C H x) := by
    ext1 x; rw [smul_smul, ← mul_inv]
  have hE_cd : ContDiff ℝ 1 E := by
    rw [hE_eq]; exact (contDiff_const (c := (Complex.I * ω)⁻¹)).smul (hε_inv_cd.smul hcurlH_cd)
  refine ⟨fun hmag ↦ ?_, fun ⟨_, hM⟩ ↦ ?_⟩
  · have hM : ∀ x, maxwellTimeHarmonic ω ε (fun _ ↦ 1) H E x :=
      (maxwellTimeHarmonic_of_maxwellMagnetic hω hε_pos hε hH hmag).2
    refine ⟨fun x ↦ ?_, hM⟩
    have hcurlE : classicalCurlVec3C E = fun y ↦ (-Complex.I * ω) • H y := by
      ext1 y; have hy := (hM y).2.1; rw [Complex.ofReal_one, mul_one] at hy; exact hy
    refine ⟨?_, (hM x).2.2.1⟩
    rw [hcurlE,
      classicalCurlVec3C_const_smul (-Complex.I * ω) (hH.differentiable (by norm_num) x),
      (hM x).1, smul_smul]
    congr 1; ring_nf; simp [Complex.I_sq]
  · exact (maxwellTimeHarmonic_iff_maxwellMagnetic hω hε_pos hε hH).mp ⟨E, hE_cd, hM⟩

end TimeHarmonicMaxwell

section BlochDemodulation

/-- Bravais lattice generated by three lattice translation vectors. -/
def bravaisLattice (a : Fin 3 → Euclid3) : Set Euclid3 :=
  {v : Euclid3 | ∃ k : Fin 3 → ℤ, v = ∑ n : Fin 3, (k n : ℝ) • a n}

/-- Definitional equality for `bravaisLattice`. -/
lemma bravaisLattice_def (a : Fin 3 → Euclid3) :
    bravaisLattice a = {v : Euclid3 | ∃ k : Fin 3 → ℤ, v = ∑ n : Fin 3, (k n : ℝ) • a n} := by
  unfold bravaisLattice; rfl

/-- Membership characterization for `bravaisLattice`. -/
@[simp, grind =] lemma mem_bravaisLattice {a : Fin 3 → Euclid3} {v : Euclid3} :
    v ∈ bravaisLattice a ↔ ∃ k : Fin 3 → ℤ, v = ∑ n : Fin 3, (k n : ℝ) • a n := by
  unfold bravaisLattice; rfl

/-- Every generating vector belongs to its Bravais lattice. -/
lemma mem_bravaisLattice_basis (a : Fin 3 → Euclid3) (n : Fin 3) : a n ∈ bravaisLattice a := by
  classical
  exact ⟨Pi.single n 1, by simp [Pi.single_apply]⟩

/-- Primitive unit cell spanned by three lattice translation vectors. -/
def primitiveCell (a : Fin 3 → Euclid3) : Set Euclid3 :=
  {x : Euclid3 | ∃ c : Fin 3 → ℝ,
    (∀ n : Fin 3, c n ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ n : Fin 3, c n • a n}

/-- Definitional equality for `primitiveCell`. -/
lemma primitiveCell_def (a : Fin 3 → Euclid3) :
    primitiveCell a = {x : Euclid3 | ∃ c : Fin 3 → ℝ,
      (∀ n : Fin 3, c n ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ n : Fin 3, c n • a n} := by
  unfold primitiveCell; rfl

/-- Membership characterization for `primitiveCell`. -/
@[simp, grind =] lemma mem_primitiveCell {a : Fin 3 → Euclid3} {x : Euclid3} :
    x ∈ primitiveCell a ↔ ∃ c : Fin 3 → ℝ,
      (∀ n : Fin 3, c n ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ n : Fin 3, c n • a n := by
  unfold primitiveCell; rfl

/-- Bloch quasi-periodicity of a complex vector field with respect to wavevector `α`. -/
def isQuasiPeriodic (a : Fin 3 → Euclid3) (α : Euclid3) (H : Euclid3 → Vec3C) : Prop :=
  ∀ (x : Euclid3) (v : Euclid3), v ∈ bravaisLattice a →
    H (x + v) = Complex.exp (Complex.I * (inner ℝ α v : ℂ)) • H x

/-- Definitional equality for `isQuasiPeriodic`. -/
lemma isQuasiPeriodic_def (a : Fin 3 → Euclid3) (α : Euclid3) (H : Euclid3 → Vec3C) :
    isQuasiPeriodic a α H = (∀ (x : Euclid3) (v : Euclid3), v ∈ bravaisLattice a →
      H (x + v) = Complex.exp (Complex.I * (inner ℝ α v : ℂ)) • H x) := by
  unfold isQuasiPeriodic; rfl

/-- Equivalence characterization for `isQuasiPeriodic`. -/
@[simp, grind =] lemma isQuasiPeriodic_iff {a : Fin 3 → Euclid3} {α : Euclid3}
    {H : Euclid3 → Vec3C} :
    isQuasiPeriodic a α H ↔ ∀ (x : Euclid3) (v : Euclid3), v ∈ bravaisLattice a →
      H (x + v) = Complex.exp (Complex.I * (inner ℝ α v : ℂ)) • H x := by
  unfold isQuasiPeriodic; rfl

/-- Periodicity of a complex vector field with respect to a Bravais lattice. -/
def isLatticePeriodic (a : Fin 3 → Euclid3) (u : Euclid3 → Vec3C) : Prop :=
  ∀ (x : Euclid3) (v : Euclid3), v ∈ bravaisLattice a → u (x + v) = u x

/-- Definitional equality for `isLatticePeriodic`. -/
lemma isLatticePeriodic_def (a : Fin 3 → Euclid3) (u : Euclid3 → Vec3C) :
    isLatticePeriodic a u = (∀ (x : Euclid3) (v : Euclid3), v ∈ bravaisLattice a →
      u (x + v) = u x) := by unfold isLatticePeriodic; rfl

/-- Equivalence characterization for `isLatticePeriodic`. -/
@[simp, grind =] lemma isLatticePeriodic_iff {a : Fin 3 → Euclid3} {u : Euclid3 → Vec3C} :
    isLatticePeriodic a u ↔ ∀ (x : Euclid3) (v : Euclid3), v ∈ bravaisLattice a →
      u (x + v) = u x := by unfold isLatticePeriodic; rfl

private lemma periodic_int_smul {u : Euclid3 → Vec3C} {w : Euclid3}
    (hw : ∀ x : Euclid3, u (x + w) = u x) (m : ℤ) (x : Euclid3) :
    u (x + (m : ℝ) • w) = u x := by
  have hnat (k : ℕ) (z : Euclid3) : u (z + (k : ℝ) • w) = u z := by
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← add_assoc, add_right_comm,
        ih (z + w), hw z]
  cases m with
  | ofNat k => simpa using hnat k x
  | negSucc k =>
    have hsum : x + (-(k + 1 : ℕ) : ℝ) • w + ((k + 1 : ℕ) : ℝ) • w = x := by
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    have h := (hnat (k + 1) (x + (-(k + 1 : ℕ) : ℝ) • w)).symm
    rw [hsum] at h; simpa [Int.cast_negSucc] using h

/-- Lattice periodicity is equivalent to invariance under shifts by the three basis vectors. -/
theorem isLatticePeriodic_iff_basis {a : Fin 3 → Euclid3} {u : Euclid3 → Vec3C} :
    isLatticePeriodic a u ↔ ∀ (x : Euclid3) (n : Fin 3), u (x + a n) = u x := by
  refine ⟨fun hu x n ↦ hu x (a n) (mem_bravaisLattice_basis a n), fun hb x v hv ↦ ?_⟩
  rcases hv with ⟨k, rfl⟩
  rw [Fin.sum_univ_three, ← add_assoc, ← add_assoc,
    periodic_int_smul (fun z ↦ hb z 2) (k 2),
    periodic_int_smul (fun z ↦ hb z 1) (k 1)]
  exact periodic_int_smul (fun z ↦ hb z 0) (k 0) x

/-- Bloch demodulation multiplying a field by $e^{-i \alpha \cdot x}$. -/
noncomputable def blochDemod (α : Euclid3) (H : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  Complex.exp (-Complex.I * (inner ℝ α x : ℂ)) • H x

/-- Function-level definitional equality for `blochDemod`. -/
lemma blochDemod_def (α : Euclid3) (H : Euclid3 → Vec3C) :
    blochDemod α H = fun x ↦ Complex.exp (-Complex.I * (inner ℝ α x : ℂ)) • H x := by
  ext1 x; unfold blochDemod; rfl
/-- Pointwise evaluation for `blochDemod`. -/
@[simp, grind =] lemma blochDemod_apply (α : Euclid3) (H : Euclid3 → Vec3C) (x : Euclid3) :
    blochDemod α H x = Complex.exp (-Complex.I * (inner ℝ α x : ℂ)) • H x := by
  unfold blochDemod; rfl

/-- Inverse Bloch modulation multiplying a periodic field by $e^{i \alpha \cdot x}$. -/
noncomputable def blochMod (α : Euclid3) (u : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  Complex.exp (Complex.I * (inner ℝ α x : ℂ)) • u x

/-- Function-level definitional equality for `blochMod`. -/
lemma blochMod_def (α : Euclid3) (u : Euclid3 → Vec3C) :
    blochMod α u = fun x ↦ Complex.exp (Complex.I * (inner ℝ α x : ℂ)) • u x := by
  ext1 x; unfold blochMod; rfl
/-- Pointwise evaluation for `blochMod`. -/
@[simp, grind =] lemma blochMod_apply (α : Euclid3) (u : Euclid3 → Vec3C) (x : Euclid3) :
    blochMod α u x = Complex.exp (Complex.I * (inner ℝ α x : ℂ)) • u x := by unfold blochMod; rfl

/-- Bloch modulation is left-inverse to Bloch demodulation. -/
@[simp] lemma blochMod_blochDemod (α : Euclid3) (H : Euclid3 → Vec3C) :
    blochMod α (blochDemod α H) = H := by ext1 x; simp [smul_smul, ← Complex.exp_add]

/-- Bloch demodulation is left-inverse to Bloch modulation. -/
@[simp] lemma blochDemod_blochMod (α : Euclid3) (u : Euclid3 → Vec3C) :
    blochDemod α (blochMod α u) = u := by ext1 x; simp [smul_smul, ← Complex.exp_add]

/-- Smoothness preservation under Bloch demodulation. -/
lemma contDiff_blochDemod {n : ℕ} (α : Euclid3) {H : Euclid3 → Vec3C} (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (blochDemod α H) := by
  rw [blochDemod_def]; exact ((contDiff_exp_inner (-Complex.I) α).of_le (by simp)).smul hH

/-- Smoothness preservation under Bloch modulation. -/
lemma contDiff_blochMod {n : ℕ} (α : Euclid3) {u : Euclid3 → Vec3C} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (blochMod α u) := by
  rw [blochMod_def]; exact ((contDiff_exp_inner Complex.I α).of_le (by simp)).smul hu

/-- A field is quasi-periodic with wavevector `α` iff its Bloch demodulation is periodic. -/
theorem blochDemod_isLatticePeriodic_iff {a : Fin 3 → Euclid3} {α : Euclid3}
    {H : Euclid3 → Vec3C} :
    isQuasiPeriodic a α H ↔ isLatticePeriodic a (blochDemod α H) := by
  refine ⟨fun hH x v hv ↦ ?_, fun hu x v hv ↦ ?_⟩
  · simp only [blochDemod_apply]
    rw [hH x v hv, inner_add_right, Complex.ofReal_add, smul_smul, ← Complex.exp_add]
    congr 2; ring
  · have hstep := hu x v hv
    simp only [blochDemod_apply] at hstep
    have hmul := congr_arg
      (Complex.exp (Complex.I * (inner ℝ α (x + v) : ℂ)) • ·) hstep
    rw [smul_smul, ← Complex.exp_add, show Complex.I * (inner ℝ α (x + v) : ℂ) +
        -Complex.I * (inner ℝ α (x + v) : ℂ) = 0 by ring, Complex.exp_zero, one_smul] at hmul
    rw [hmul, smul_smul, ← Complex.exp_add, inner_add_right, Complex.ofReal_add]
    congr 2; ring

/-- Bloch-shifted gradient operator $\nabla_\alpha \varphi = \nabla \varphi + i \varphi \alpha$.
-/
noncomputable def shiftedGrad (α : Euclid3) (φ : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  classicalGradScalar3C φ x + (Complex.I * φ x) • realToVec3C α

/-- Function-level definitional equality for `shiftedGrad`. -/
lemma shiftedGrad_def (α : Euclid3) (φ : Euclid3 → ℂ) :
    shiftedGrad α φ = fun x ↦ classicalGradScalar3C φ x + (Complex.I * φ x) • realToVec3C α := by
  ext1 x; unfold shiftedGrad; rfl

/-- Pointwise evaluation for `shiftedGrad`. -/
@[simp, grind =] lemma shiftedGrad_apply (α : Euclid3) (φ : Euclid3 → ℂ) (x : Euclid3) :
    shiftedGrad α φ x = classicalGradScalar3C φ x + (Complex.I * φ x) • realToVec3C α := by
  unfold shiftedGrad; rfl

/-- Bloch-shifted curl operator $\nabla_\alpha \times u = \nabla \times u + i (\alpha \times u)$.
-/
noncomputable def shiftedCurl (α : Euclid3) (u : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  classicalCurlVec3C u x + Complex.I • crossVec3C (realToVec3C α) (u x)

/-- Function-level definitional equality for `shiftedCurl`. -/
lemma shiftedCurl_def (α : Euclid3) (u : Euclid3 → Vec3C) :
    shiftedCurl α u =
      fun x ↦ classicalCurlVec3C u x + Complex.I • crossVec3C (realToVec3C α) (u x) := by
  ext1 x; unfold shiftedCurl; rfl

/-- Pointwise evaluation for `shiftedCurl`. -/
@[simp, grind =] lemma shiftedCurl_apply (α : Euclid3) (u : Euclid3 → Vec3C) (x : Euclid3) :
    shiftedCurl α u x =
      classicalCurlVec3C u x + Complex.I • crossVec3C (realToVec3C α) (u x) := by
  unfold shiftedCurl; rfl

/-- Bloch-shifted divergence operator
$\nabla_\alpha \cdot u = \nabla \cdot u + i (\alpha \cdot u)$. -/
noncomputable def shiftedDiv (α : Euclid3) (u : Euclid3 → Vec3C) (x : Euclid3) : ℂ :=
  classicalDivVec3C u x + Complex.I * ∑ j : Fin 3, (α j : ℂ) * u x j

/-- Function-level definitional equality for `shiftedDiv`. -/
lemma shiftedDiv_def (α : Euclid3) (u : Euclid3 → Vec3C) :
    shiftedDiv α u =
      fun x ↦ classicalDivVec3C u x + Complex.I * ∑ j : Fin 3, (α j : ℂ) * u x j := by
  ext1 x; unfold shiftedDiv; rfl

/-- Pointwise evaluation for `shiftedDiv`. -/
@[simp, grind =] lemma shiftedDiv_apply (α : Euclid3) (u : Euclid3 → Vec3C) (x : Euclid3) :
    shiftedDiv α u x =
      classicalDivVec3C u x + Complex.I * ∑ j : Fin 3, (α j : ℂ) * u x j := by
  unfold shiftedDiv; rfl

private lemma contDiff_shiftedGrad_of_le {m n : ℕ} (α : Euclid3) {φ : Euclid3 → ℂ}
    (hφ : ContDiff ℝ n φ) (hmn : m + 1 ≤ n) : ContDiff ℝ m (shiftedGrad α φ) := by
  rw [shiftedGrad_def]
  have hgrad : ContDiff ℝ m (classicalGradScalar3C φ) := by
    refine contDiff_piLp' 2 fun j ↦ ?_
    simpa only [classicalGradScalar3C_apply] using contDiff_partialDerivComplex_of_le j hφ hmn
  have hφ' : ContDiff ℝ m φ := hφ.of_le (by exact_mod_cast le_trans le_self_add hmn)
  exact hgrad.add ((contDiff_const.mul hφ').smul contDiff_const)

/-- Smoothness preservation under the shifted curl operator. -/
lemma contDiff_shiftedCurl_of_le {m n : ℕ} (α : Euclid3) {u : Euclid3 → Vec3C}
    (hu : ContDiff ℝ n u) (hmn : m + 1 ≤ n) : ContDiff ℝ m (shiftedCurl α u) := by
  rw [shiftedCurl_def]
  have hcurl := contDiff_classicalCurlVec3C_of_le hu hmn
  have hu' : ContDiff ℝ m u := hu.of_le (by exact_mod_cast le_trans le_self_add hmn)
  have hcross : ContDiff ℝ m (fun x ↦ crossVec3C (realToVec3C α) (u x)) := by
    refine contDiff_piLp' 2 fun j ↦ ?_
    have hj (k : Fin 3) : ContDiff ℝ m (fun x ↦ u x k) := contDiff_proj_of_vec hu' k
    fin_cases j
    · simpa only [Fin.zero_eta, crossVec3C_apply_zero] using
        (contDiff_const.mul (hj 2)).sub (contDiff_const.mul (hj 1))
    · simpa only [Fin.mk_one, crossVec3C_apply_one] using
        (contDiff_const.mul (hj 0)).sub (contDiff_const.mul (hj 2))
    · simpa only [Fin.reduceFinMk, crossVec3C_apply_two] using
        (contDiff_const.mul (hj 1)).sub (contDiff_const.mul (hj 0))
  exact hcurl.add ((contDiff_const (c := Complex.I)).smul hcross)

private lemma classicalGradScalar3C_exp_inner (α : Euclid3) (x : Euclid3) :
    classicalGradScalar3C (fun y ↦ Complex.exp (Complex.I * (inner ℝ α y : ℂ))) x =
      (Complex.exp (Complex.I * (inner ℝ α x : ℂ)) * Complex.I) • realToVec3C α := by
  have hre_cd : ContDiff ℝ 1 (fun y ↦ (inner ℝ α y : ℂ)) :=
    (Complex.ofRealCLM.comp (innerSL ℝ α)).contDiff.of_le le_top
  have hlin : DifferentiableAt ℝ (fun y ↦ Complex.I * (inner ℝ α y : ℂ)) x :=
    (contDiff_const.mul hre_cd).differentiable (by norm_num) x
  have hre : DifferentiableAt ℝ (fun y ↦ (inner ℝ α y : ℂ)) x :=
    hre_cd.differentiable (by norm_num) x
  ext j; simp only [classicalGradScalar3C_apply, PiLp.smul_apply, smul_eq_mul, realToVec3C_apply]
  rw [partialDerivComplex_cexp j hlin, partialDerivComplex_const_mul Complex.I j hre,
    partialDerivComplex_inner_real α j x]; ring

/-- Intertwining identity for the classical gradient and Bloch modulation. -/
theorem classicalGradScalar3C_blochMod (α : Euclid3) {φ : Euclid3 → ℂ} {x : Euclid3}
    (hφ : DifferentiableAt ℝ φ x) :
    classicalGradScalar3C (fun y ↦ Complex.exp (Complex.I * (inner ℝ α y : ℂ)) * φ y) x =
      Complex.exp (Complex.I * (inner ℝ α x : ℂ)) • shiftedGrad α φ x := by
  have hexp : DifferentiableAt ℝ (fun y ↦ Complex.exp (Complex.I * (inner ℝ α y : ℂ))) x :=
    (contDiff_exp_inner Complex.I α).differentiable (by simp) x
  ext j; simp only [classicalGradScalar3C_apply, PiLp.smul_apply, smul_eq_mul, shiftedGrad_apply,
    PiLp.add_apply, realToVec3C_apply]
  rw [partialDerivComplex_mul j hexp hφ]
  have hgrad := congr_fun (congr_arg WithLp.ofLp (classicalGradScalar3C_exp_inner α x)) j
  simp only [classicalGradScalar3C_apply, PiLp.smul_apply, smul_eq_mul,
    realToVec3C_apply] at hgrad
  rw [hgrad]; ring

/-- Intertwining identity for the classical curl and Bloch modulation. -/
theorem classicalCurlVec3C_blochMod (α : Euclid3) {u : Euclid3 → Vec3C} {x : Euclid3}
    (hu : DifferentiableAt ℝ u x) :
    classicalCurlVec3C (blochMod α u) x =
      Complex.exp (Complex.I * (inner ℝ α x : ℂ)) • shiftedCurl α u x := by
  have hexp : DifferentiableAt ℝ (fun y ↦ Complex.exp (Complex.I * (inner ℝ α y : ℂ))) x :=
    (contDiff_exp_inner Complex.I α).differentiable (by simp) x
  rw [blochMod_def, classicalCurlVec3C_smul hexp hu, classicalGradScalar3C_exp_inner α x]
  ext j; fin_cases j <;>
    simp only [shiftedCurl_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, crossVec3C_apply_zero, crossVec3C_apply_one,
      crossVec3C_apply_two, realToVec3C_apply] <;> ring

/-- Intertwining identity for the classical divergence and Bloch modulation. -/
theorem classicalDivVec3C_blochMod (α : Euclid3) {u : Euclid3 → Vec3C} {x : Euclid3}
    (hu : DifferentiableAt ℝ u x) :
    classicalDivVec3C (blochMod α u) x =
      Complex.exp (Complex.I * (inner ℝ α x : ℂ)) * shiftedDiv α u x := by
  have hexp : DifferentiableAt ℝ (fun y ↦ Complex.exp (Complex.I * (inner ℝ α y : ℂ))) x :=
    (contDiff_exp_inner Complex.I α).differentiable (by simp) x
  rw [blochMod_def, classicalDivVec3C_smul hexp hu, classicalGradScalar3C_exp_inner α x,
    shiftedDiv_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, realToVec3C_apply]
  rw [mul_add, Finset.mul_sum]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Shifted de Rham annihilation $\nabla_\alpha \times (\nabla_\alpha \varphi) = 0$. -/
theorem shiftedCurl_shiftedGrad_eq_zero (α : Euclid3) {φ : Euclid3 → ℂ} (hφ : ContDiff ℝ 2 φ)
    (x : Euclid3) : shiftedCurl α (shiftedGrad α φ) x = 0 := by
  let ψ : Euclid3 → ℂ := fun y ↦ Complex.exp (Complex.I * (inner ℝ α y : ℂ)) * φ y
  have hψ_cd : ContDiff ℝ 2 ψ := ((contDiff_exp_inner Complex.I α).of_le (by simp)).mul hφ
  have hmod : classicalGradScalar3C ψ = blochMod α (shiftedGrad α φ) := by
    ext1 y; exact classicalGradScalar3C_blochMod α (hφ.differentiable (by norm_num) y)
  have hsg_diff : DifferentiableAt ℝ (shiftedGrad α φ) x :=
    (contDiff_shiftedGrad_of_le (m := 1) α hφ (by norm_num)).differentiable (by norm_num) x
  have hzero : Complex.exp (Complex.I * (inner ℝ α x : ℂ)) •
      shiftedCurl α (shiftedGrad α φ) x = 0 := by
    rw [← classicalCurlVec3C_blochMod α hsg_diff, ← hmod,
      classicalCurlVec3C_classicalGradScalar3C hψ_cd x]
  exact (smul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _)

/-- Shifted de Rham annihilation $\nabla_\alpha \cdot (\nabla_\alpha \times u) = 0$. -/
theorem shiftedDiv_shiftedCurl_eq_zero (α : Euclid3) {u : Euclid3 → Vec3C} (hu : ContDiff ℝ 2 u)
    (x : Euclid3) : shiftedDiv α (shiftedCurl α u) x = 0 := by
  have hmod : classicalCurlVec3C (blochMod α u) = blochMod α (shiftedCurl α u) := by
    ext1 y; exact classicalCurlVec3C_blochMod α (hu.differentiable (by norm_num) y)
  have hsc_diff : DifferentiableAt ℝ (shiftedCurl α u) x :=
    (contDiff_shiftedCurl_of_le (m := 1) α hu (by norm_num)).differentiable (by norm_num) x
  have hzero : Complex.exp (Complex.I * (inner ℝ α x : ℂ)) *
      shiftedDiv α (shiftedCurl α u) x = 0 := by
    rw [← classicalDivVec3C_blochMod α hsc_diff, ← hmod,
      classicalDivVec3C_classicalCurlVec3C (contDiff_blochMod α hu) x]
  exact (mul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _)

/-- Pointwise shifted magnetic curl-curl eigenproblem in the Bloch-demodulated unknown. -/
def maxwellMagneticShifted (ω : ℂ) (ε : Euclid3 → ℝ) (α : Euclid3) (u : Euclid3 → Vec3C)
    (x : Euclid3) : Prop :=
  shiftedCurl α (fun y ↦ (ε y : ℂ)⁻¹ • shiftedCurl α u y) x = (ω ^ 2) • u x ∧
    shiftedDiv α u x = 0

/-- Definitional equality for `maxwellMagneticShifted`. -/
lemma maxwellMagneticShifted_def (ω : ℂ) (ε : Euclid3 → ℝ) (α : Euclid3) (u : Euclid3 → Vec3C)
    (x : Euclid3) :
    maxwellMagneticShifted ω ε α u x =
      (shiftedCurl α (fun y ↦ (ε y : ℂ)⁻¹ • shiftedCurl α u y) x = (ω ^ 2) • u x ∧
        shiftedDiv α u x = 0) := by unfold maxwellMagneticShifted; rfl

/-- Pointwise equivalence for `maxwellMagneticShifted`. -/
@[simp, grind =] lemma maxwellMagneticShifted_iff {ω : ℂ} {ε : Euclid3 → ℝ} {α : Euclid3}
    {u : Euclid3 → Vec3C} {x : Euclid3} :
    maxwellMagneticShifted ω ε α u x ↔
      shiftedCurl α (fun y ↦ (ε y : ℂ)⁻¹ • shiftedCurl α u y) x = (ω ^ 2) • u x ∧
        shiftedDiv α u x = 0 := by unfold maxwellMagneticShifted; rfl

/-- Pointwise equivalence between the magnetic curl-curl problem and its Bloch-shifted form. -/
theorem maxwellMagnetic_iff_shifted {ω : ℂ} {ε : Euclid3 → ℝ} (α : Euclid3)
    {H : Euclid3 → Vec3C} (hε_pos : ∀ x, 0 < ε x) (hε : ContDiff ℝ 1 ε) (hH : ContDiff ℝ 2 H)
    (x : Euclid3) :
    maxwellMagnetic ω ε H x ↔ maxwellMagneticShifted ω ε α (blochDemod α H) x := by
  let u := blochDemod α H
  have hu_cd : ContDiff ℝ 2 u := contDiff_blochDemod α hH
  have hH_eq : H = blochMod α u := (blochMod_blochDemod α H).symm
  have hcurlH : (fun y ↦ (ε y : ℂ)⁻¹ • classicalCurlVec3C H y) =
      blochMod α (fun y ↦ (ε y : ℂ)⁻¹ • shiftedCurl α u y) := by
    ext1 y
    have hy := classicalCurlVec3C_blochMod α (hu_cd.differentiable (by norm_num) y)
    rw [← hH_eq] at hy; rw [hy, blochMod_apply, smul_comm]
  have hw_cd : ContDiff ℝ 1 (fun y ↦ (ε y : ℂ)⁻¹ • shiftedCurl α u y) :=
    (contDiff_inv_ofReal_complex hε hε_pos).smul
      (contDiff_shiftedCurl_of_le α hu_cd (by norm_num))
  have hcurl2 : classicalCurlVec3C (fun y ↦ (ε y : ℂ)⁻¹ • classicalCurlVec3C H y) x =
      Complex.exp (Complex.I * (inner ℝ α x : ℂ)) •
        shiftedCurl α (fun y ↦ (ε y : ℂ)⁻¹ • shiftedCurl α u y) x := by
    rw [hcurlH]; exact classicalCurlVec3C_blochMod α (hw_cd.differentiable (by norm_num) x)
  have hdiv : classicalDivVec3C H x =
      Complex.exp (Complex.I * (inner ℝ α x : ℂ)) * shiftedDiv α u x := by
    rw [hH_eq]; exact classicalDivVec3C_blochMod α (hu_cd.differentiable (by norm_num) x)
  have hexp_ne : Complex.exp (Complex.I * (inner ℝ α x : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hRHS_eq : (ω ^ 2) • H x =
      Complex.exp (Complex.I * (inner ℝ α x : ℂ)) • ((ω ^ 2) • u x) := by
    rw [hH_eq, blochMod_apply, smul_comm]
  simp only [maxwellMagnetic_iff, maxwellMagneticShifted_iff, hcurl2, hRHS_eq, hdiv]
  refine and_congr ?_ (mul_eq_zero_iff_left hexp_ne)
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congr_arg (Complex.exp (-(Complex.I * (inner ℝ α x : ℂ))) • ·) h
  rw [smul_smul, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_smul, one_smul] at h'
  exact h'

/-- Global Bloch theorem combining quasi-periodicity and the magnetic curl-curl eigenproblem. -/
theorem maxwellMagnetic_bloch_iff {a : Fin 3 → Euclid3} {ω : ℂ} {ε : Euclid3 → ℝ} (α : Euclid3)
    {H : Euclid3 → Vec3C} (hε_pos : ∀ x, 0 < ε x) (hε : ContDiff ℝ 1 ε) (hH : ContDiff ℝ 2 H) :
    (isQuasiPeriodic a α H ∧ ∀ x, maxwellMagnetic ω ε H x) ↔
      (isLatticePeriodic a (blochDemod α H) ∧
        ∀ x, maxwellMagneticShifted ω ε α (blochDemod α H) x) :=
  and_congr blochDemod_isLatticePeriodic_iff
    (forall_congr' fun x ↦ maxwellMagnetic_iff_shifted α hε_pos hε hH x)

end BlochDemodulation

end Papers.arxiv_2503_19379
