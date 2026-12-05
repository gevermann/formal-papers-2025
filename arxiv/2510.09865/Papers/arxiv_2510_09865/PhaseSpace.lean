module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero, and
Santos Richard Wieller Sanguino Bejarano, "Analyticity for Double Wall Carbon Nanotubes Modeled as
Timoshenko Beams with Kelvin-Voigt and Intermediate Damping", arXiv:2510.09865 (v1),
https://arxiv.org/abs/2510.09865v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_09865.Defs

/-!
# Energy Inner Product, Completeness, and Coercivity on the DWCNT Phase Space

Endows `EnergyPhaseSpace p` ($\mathcal{H} = [D(A^{1/2}) \times L^2(0, l) \times D(A_*^{1/2}) \times
L^2_*(0, l)]^2$) with the coupled Timoshenko energy inner product and norm under standard Lean
axioms, proves Hilbert-space completeness of `EnergyPhaseSpace p`, defines the total mechanical
energy functional $\mathfrak{E}$, and establishes two-sided equivalence bounds between the energy
norm and the component Sobolev/$L^2$ norms.

## Main declarations

* `Papers.arxiv_2510_09865.instNormedAddCommGroupEnergyPhaseSpace`,
  `Papers.arxiv_2510_09865.instInnerProductSpaceEnergyPhaseSpace`,
  `Papers.arxiv_2510_09865.instCompleteSpaceEnergyPhaseSpace`.
* `Papers.arxiv_2510_09865.inner_eq`, `Papers.arxiv_2510_09865.norm_sq_eq`,
  `Papers.arxiv_2510_09865.totalEnergy`, `Papers.arxiv_2510_09865.totalEnergy_eq`.
* Coercivity and equivalence bounds: `norm_uDot_le`, `norm_vDot_le`, `norm_yDot_le`, `norm_zDot_le`,
  `norm_uxMinusV_le`, `norm_yxMinusZ_le`, `norm_yMinusU_le`, `norm_neumannHalf_v_le`,
  `norm_neumannHalf_z_le`, `norm_dirichletHalf_u_le`, `norm_dirichletHalf_y_le`,
  `norm_u_le`, `norm_v_le`, `norm_y_le`, `norm_z_le`, `norm_sq_le_components`.

## Source correspondence

* `NanoarXiv10102025.tex` (`arXiv:2510.09865v1`), Section 3:
  `\label{Energia01}`, `\label{NORM}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_09865

open IntervalLaplacian
open scoped InnerProductSpace LinearPMap Real

section InnerProductInstances

variable {p : NanotubeCoefficients}

private lemma re_inner_self_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

omit p in
/-- Coupled Timoshenko energy inner-product core on `EnergyPhaseSpace p` (conjugate-linear in the
first argument and complex-linear in the second). -/
@[instance_reducible]
def energyCore (p : NanotubeCoefficients) : InnerProductSpace.Core ℂ (EnergyPhaseSpace p) where
  inner U₁ U₂ :=
    (p.ρ₁ : ℂ) * ⟪U₁.uDot, U₂.uDot⟫_ℂ +
    (p.ρ₂ : ℂ) * ⟪U₁.vDot, U₂.vDot⟫_ℂ +
    (p.ρ₃ : ℂ) * ⟪U₁.yDot, U₂.yDot⟫_ℂ +
    (p.ρ₄ : ℂ) * ⟪U₁.zDot, U₂.zDot⟫_ℂ +
    (p.κ₁ : ℂ) * ⟪uxMinusV p U₁, uxMinusV p U₂⟫_ℂ +
    (p.κ₂ : ℂ) * ⟪yxMinusZ p U₁, yxMinusZ p U₂⟫_ℂ +
    (p.m : ℂ) * ⟪yMinusU p U₁, yMinusU p U₂⟫_ℂ +
    (p.b₁ : ℂ) * ⟪neumannRpow p (1 / 2) U₁.v, neumannRpow p (1 / 2) U₂.v⟫_ℂ +
    (p.b₂ : ℂ) * ⟪neumannRpow p (1 / 2) U₁.z, neumannRpow p (1 / 2) U₂.z⟫_ℂ
  conj_inner_symm U₁ U₂ := by
    simp only [map_add, map_mul, Complex.conj_ofReal]
    rw [inner_conj_symm U₁.uDot U₂.uDot,
      inner_conj_symm U₁.vDot U₂.vDot,
      inner_conj_symm U₁.yDot U₂.yDot,
      inner_conj_symm U₁.zDot U₂.zDot,
      inner_conj_symm (uxMinusV p U₁) (uxMinusV p U₂),
      inner_conj_symm (yxMinusZ p U₁) (yxMinusZ p U₂),
      inner_conj_symm (yMinusU p U₁) (yMinusU p U₂),
      inner_conj_symm (neumannRpow p (1 / 2) U₁.v) (neumannRpow p (1 / 2) U₂.v),
      inner_conj_symm (neumannRpow p (1 / 2) U₁.z) (neumannRpow p (1 / 2) U₂.z)]
  add_left U₁ U₂ U₃ := by
    simp only [add_uDot, add_vDot, add_yDot, add_zDot, add_v, add_z,
      (uxMinusV p).map_add, (yxMinusZ p).map_add, (yMinusU p).map_add,
      (neumannRpow p (1 / 2)).map_add, inner_add_left]
    ring
  smul_left U₁ U₂ c := by
    simp only [smul_uDot, smul_vDot, smul_yDot, smul_zDot, smul_v, smul_z,
      (uxMinusV p).map_smul, (yxMinusZ p).map_smul, (yMinusU p).map_smul,
      (neumannRpow p (1 / 2)).map_smul]
    rw [inner_smul_left (𝕜 := ℂ) U₁.uDot U₂.uDot c,
      inner_smul_left (𝕜 := ℂ) U₁.vDot U₂.vDot c,
      inner_smul_left (𝕜 := ℂ) U₁.yDot U₂.yDot c,
      inner_smul_left (𝕜 := ℂ) U₁.zDot U₂.zDot c,
      inner_smul_left (𝕜 := ℂ) (uxMinusV p U₁) (uxMinusV p U₂) c,
      inner_smul_left (𝕜 := ℂ) (yxMinusZ p U₁) (yxMinusZ p U₂) c,
      inner_smul_left (𝕜 := ℂ) (yMinusU p U₁) (yMinusU p U₂) c,
      inner_smul_left (𝕜 := ℂ) (neumannRpow p (1 / 2) U₁.v) (neumannRpow p (1 / 2) U₂.v) c,
      inner_smul_left (𝕜 := ℂ) (neumannRpow p (1 / 2) U₁.z) (neumannRpow p (1 / 2) U₂.z) c]
    ring
  re_inner_nonneg U := by
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_complex]
    have h₁ := p.hρ₁.le; have h₂ := p.hρ₂.le; have h₃ := p.hρ₃.le
    have h₄ := p.hρ₄.le; have h₅ := p.hκ₁.le; have h₆ := p.hκ₂.le
    have h₇ := p.hm.le; have h₈ := p.hb₁.le; have h₉ := p.hb₂.le
    positivity
  definite U hU := by
    have hre : RCLike.re (
        (p.ρ₁ : ℂ) * ⟪U.uDot, U.uDot⟫_ℂ +
        (p.ρ₂ : ℂ) * ⟪U.vDot, U.vDot⟫_ℂ +
        (p.ρ₃ : ℂ) * ⟪U.yDot, U.yDot⟫_ℂ +
        (p.ρ₄ : ℂ) * ⟪U.zDot, U.zDot⟫_ℂ +
        (p.κ₁ : ℂ) * ⟪uxMinusV p U, uxMinusV p U⟫_ℂ +
        (p.κ₂ : ℂ) * ⟪yxMinusZ p U, yxMinusZ p U⟫_ℂ +
        (p.m : ℂ) * ⟪yMinusU p U, yMinusU p U⟫_ℂ +
        (p.b₁ : ℂ) * ⟪neumannRpow p (1 / 2) U.v, neumannRpow p (1 / 2) U.v⟫_ℂ +
        (p.b₂ : ℂ) * ⟪neumannRpow p (1 / 2) U.z, neumannRpow p (1 / 2) U.z⟫_ℂ) = 0 := by
      rw [hU]; rfl
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_complex] at hre
    have h0 : p.ρ₁ * ‖U.uDot‖ ^ 2 = 0 ∧ p.ρ₂ * ‖U.vDot‖ ^ 2 = 0 ∧
        p.ρ₃ * ‖U.yDot‖ ^ 2 = 0 ∧ p.ρ₄ * ‖U.zDot‖ ^ 2 = 0 ∧
        p.κ₁ * ‖uxMinusV p U‖ ^ 2 = 0 ∧ p.κ₂ * ‖yxMinusZ p U‖ ^ 2 = 0 ∧
        p.m * ‖yMinusU p U‖ ^ 2 = 0 ∧ p.b₁ * ‖neumannRpow p (1 / 2) U.v‖ ^ 2 = 0 ∧
        p.b₂ * ‖neumannRpow p (1 / 2) U.z‖ ^ 2 = 0 := by
      have hnn₁ : 0 ≤ p.ρ₁ * ‖U.uDot‖ ^ 2 := by have := p.hρ₁.le; positivity
      have hnn₂ : 0 ≤ p.ρ₂ * ‖U.vDot‖ ^ 2 := by have := p.hρ₂.le; positivity
      have hnn₃ : 0 ≤ p.ρ₃ * ‖U.yDot‖ ^ 2 := by have := p.hρ₃.le; positivity
      have hnn₄ : 0 ≤ p.ρ₄ * ‖U.zDot‖ ^ 2 := by have := p.hρ₄.le; positivity
      have hnn₅ : 0 ≤ p.κ₁ * ‖uxMinusV p U‖ ^ 2 := by have := p.hκ₁.le; positivity
      have hnn₆ : 0 ≤ p.κ₂ * ‖yxMinusZ p U‖ ^ 2 := by have := p.hκ₂.le; positivity
      have hnn₇ : 0 ≤ p.m * ‖yMinusU p U‖ ^ 2 := by have := p.hm.le; positivity
      have hnn₈ : 0 ≤ p.b₁ * ‖neumannRpow p (1 / 2) U.v‖ ^ 2 := by have := p.hb₁.le; positivity
      have hnn₉ : 0 ≤ p.b₂ * ‖neumannRpow p (1 / 2) U.z‖ ^ 2 := by have := p.hb₂.le; positivity
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩
    have huDot : U.uDot = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 h0.1).resolve_left p.hρ₁.ne'
    have hvDot : U.vDot = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 h0.2.1).resolve_left p.hρ₂.ne'
    have hyDot : U.yDot = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 h0.2.2.1).resolve_left p.hρ₃.ne'
    have hzDot : U.zDot = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 h0.2.2.2.1).resolve_left p.hρ₄.ne'
    have huxv : uxMinusV p U = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 h0.2.2.2.2.1).resolve_left p.hκ₁.ne'
    have hyxz : yxMinusZ p U = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 h0.2.2.2.2.2.1).resolve_left p.hκ₂.ne'
    have hAv : neumannRpow p (1 / 2) U.v = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 h0.2.2.2.2.2.2.2.1).resolve_left p.hb₁.ne'
    have hAz : neumannRpow p (1 / 2) U.z = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 h0.2.2.2.2.2.2.2.2).resolve_left p.hb₂.ne'
    have hnv : neumannDeriv p U.v = 0 := by
      have hn : ‖neumannDeriv p U.v‖ = 0 := by
        rw [norm_neumannZeroMeanDeriv1D, hAv, norm_zero]
      exact norm_eq_zero.1 hn
    have hnz : neumannDeriv p U.z = 0 := by
      have hn : ‖neumannDeriv p U.z‖ = 0 := by
        rw [norm_neumannZeroMeanDeriv1D, hAz, norm_zero]
      exact norm_eq_zero.1 hn
    have hv : U.v = 0 :=
      (neumannZeroMeanDeriv1D_bijective 0 p.l p.hl).1 (hnv.trans (map_zero _).symm)
    have hz : U.z = 0 :=
      (neumannZeroMeanDeriv1D_bijective 0 p.l p.hl).1 (hnz.trans (map_zero _).symm)
    have hdu : dirichletDeriv p U.u = 0 := by
      have heq := huxv
      rw [uxMinusV_apply, hv, Submodule.coe_zero, sub_zero] at heq
      exact heq
    have hdy : dirichletDeriv p U.y = 0 := by
      have heq := hyxz
      rw [yxMinusZ_apply, hz, Submodule.coe_zero, sub_zero] at heq
      exact heq
    have hu : U.u = 0 :=
      (dirichletDeriv1D_bijective 0 p.l p.hl).1 (hdu.trans (map_zero _).symm)
    have hy : U.y = 0 :=
      (dirichletDeriv1D_bijective 0 p.l p.hl).1 (hdy.trans (map_zero _).symm)
    ext <;> simp [hu, huDot, hv, hvDot, hy, hyDot, hz, hzDot]

/-- Normed additive commutative group structure on `EnergyPhaseSpace p` induced by the coupled
Timoshenko energy inner product. -/
instance instNormedAddCommGroupEnergyPhaseSpace : NormedAddCommGroup (EnergyPhaseSpace p) :=
  (energyCore p).toNormedAddCommGroup

/-- Complex inner-product space structure on `EnergyPhaseSpace p`. -/
instance instInnerProductSpaceEnergyPhaseSpace : InnerProductSpace ℂ (EnergyPhaseSpace p) :=
  InnerProductSpace.ofCore (energyCore p).toCore

/-- Explicit formula for the energy inner product on `EnergyPhaseSpace p`. -/
theorem inner_eq (U₁ U₂ : EnergyPhaseSpace p) :
    ⟪U₁, U₂⟫_ℂ =
      (p.ρ₁ : ℂ) * ⟪U₁.uDot, U₂.uDot⟫_ℂ +
      (p.ρ₂ : ℂ) * ⟪U₁.vDot, U₂.vDot⟫_ℂ +
      (p.ρ₃ : ℂ) * ⟪U₁.yDot, U₂.yDot⟫_ℂ +
      (p.ρ₄ : ℂ) * ⟪U₁.zDot, U₂.zDot⟫_ℂ +
      (p.κ₁ : ℂ) * ⟪uxMinusV p U₁, uxMinusV p U₂⟫_ℂ +
      (p.κ₂ : ℂ) * ⟪yxMinusZ p U₁, yxMinusZ p U₂⟫_ℂ +
      (p.m : ℂ) * ⟪yMinusU p U₁, yMinusU p U₂⟫_ℂ +
      (p.b₁ : ℂ) * ⟪neumannRpow p (1 / 2) U₁.v, neumannRpow p (1 / 2) U₂.v⟫_ℂ +
      (p.b₂ : ℂ) * ⟪neumannRpow p (1 / 2) U₁.z, neumannRpow p (1 / 2) U₂.z⟫_ℂ := by rfl

/-- Explicit squared energy norm identity on `EnergyPhaseSpace p`. -/
theorem norm_sq_eq (U : EnergyPhaseSpace p) :
    ‖U‖ ^ 2 =
      p.ρ₁ * ‖U.uDot‖ ^ 2 + p.ρ₂ * ‖U.vDot‖ ^ 2 + p.ρ₃ * ‖U.yDot‖ ^ 2 + p.ρ₄ * ‖U.zDot‖ ^ 2 +
      p.κ₁ * ‖uxMinusV p U‖ ^ 2 + p.κ₂ * ‖yxMinusZ p U‖ ^ 2 + p.m * ‖yMinusU p U‖ ^ 2 +
      p.b₁ * ‖neumannRpow p (1 / 2) U.v‖ ^ 2 + p.b₂ * ‖neumannRpow p (1 / 2) U.z‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_complex]

omit p in
/-- Total mechanical energy functional $\mathfrak{E}(U) = \frac{1}{2} \|U\|_{\mathcal{H}}^2$ of the
DWCNT system. -/
def totalEnergy (p : NanotubeCoefficients) (U : EnergyPhaseSpace p) : ℝ :=
  (1 / 2 : ℝ) * ‖U‖ ^ 2

omit p in
@[simp, grind =]
theorem totalEnergy_apply (p : NanotubeCoefficients) (U : EnergyPhaseSpace p) :
    totalEnergy p U = (1 / 2 : ℝ) * ‖U‖ ^ 2 := by rfl

omit p in
theorem totalEnergy_def (p : NanotubeCoefficients) :
    totalEnergy p = fun U : EnergyPhaseSpace p ↦ (1 / 2 : ℝ) * ‖U‖ ^ 2 := by rfl

omit p in
/-- Expanded nine-term total mechanical energy formula in terms of kinetic, shear, Van der Waals,
and bending energies. -/
theorem totalEnergy_eq (p : NanotubeCoefficients) (U : EnergyPhaseSpace p) :
    totalEnergy p U = (1 / 2 : ℝ) * (
      p.ρ₁ * ‖U.uDot‖ ^ 2 + p.ρ₂ * ‖U.vDot‖ ^ 2 + p.ρ₃ * ‖U.yDot‖ ^ 2 + p.ρ₄ * ‖U.zDot‖ ^ 2 +
      p.κ₁ * ‖uxMinusV p U‖ ^ 2 + p.κ₂ * ‖yxMinusZ p U‖ ^ 2 + p.m * ‖yMinusU p U‖ ^ 2 +
      p.b₁ * ‖neumannRpow p (1 / 2) U.v‖ ^ 2 + p.b₂ * ‖neumannRpow p (1 / 2) U.z‖ ^ 2) := by
  rw [totalEnergy_apply, norm_sq_eq]

end InnerProductInstances

section ComponentBounds

variable {p : NanotubeCoefficients}

private lemma norm_le_of_mul_sq_le {c x y : ℝ} (hc : 0 < c) (hy : 0 ≤ y)
    (h : c * x ^ 2 ≤ y ^ 2) : x ≤ Real.sqrt c⁻¹ * y := by
  have hsq : x ^ 2 ≤ (Real.sqrt c⁻¹ * y) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)]
    calc x ^ 2 = c⁻¹ * (c * x ^ 2) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * y ^ 2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hy) hsq

/-- Coercivity bound for the first transverse velocity $\tilde{u}$ in terms of $\|U\|$. -/
theorem norm_uDot_le (U : EnergyPhaseSpace p) : ‖U.uDot‖ ≤ Real.sqrt p.ρ₁⁻¹ * ‖U‖ := by
  refine norm_le_of_mul_sq_le p.hρ₁ (norm_nonneg _) ?_
  rw [norm_sq_eq]
  have h₂ := p.hρ₂.le; have h₃ := p.hρ₃.le; have h₄ := p.hρ₄.le
  have h₅ := p.hκ₁.le; have h₆ := p.hκ₂.le; have h₇ := p.hm.le
  have h₈ := p.hb₁.le; have h₉ := p.hb₂.le
  linarith [mul_nonneg h₂ (sq_nonneg ‖U.vDot‖), mul_nonneg h₃ (sq_nonneg ‖U.yDot‖),
    mul_nonneg h₄ (sq_nonneg ‖U.zDot‖), mul_nonneg h₅ (sq_nonneg ‖uxMinusV p U‖),
    mul_nonneg h₆ (sq_nonneg ‖yxMinusZ p U‖), mul_nonneg h₇ (sq_nonneg ‖yMinusU p U‖),
    mul_nonneg h₈ (sq_nonneg ‖neumannRpow p (1 / 2) U.v‖),
    mul_nonneg h₉ (sq_nonneg ‖neumannRpow p (1 / 2) U.z‖)]

/-- Coercivity bound for the first angular velocity $\tilde{v}$ in terms of $\|U\|$. -/
theorem norm_vDot_le (U : EnergyPhaseSpace p) : ‖U.vDot‖ ≤ Real.sqrt p.ρ₂⁻¹ * ‖U‖ := by
  refine norm_le_of_mul_sq_le p.hρ₂ (norm_nonneg _) ?_
  rw [norm_sq_eq]
  have h₁ := p.hρ₁.le; have h₃ := p.hρ₃.le; have h₄ := p.hρ₄.le
  have h₅ := p.hκ₁.le; have h₆ := p.hκ₂.le; have h₇ := p.hm.le
  have h₈ := p.hb₁.le; have h₉ := p.hb₂.le
  linarith [mul_nonneg h₁ (sq_nonneg ‖U.uDot‖), mul_nonneg h₃ (sq_nonneg ‖U.yDot‖),
    mul_nonneg h₄ (sq_nonneg ‖U.zDot‖), mul_nonneg h₅ (sq_nonneg ‖uxMinusV p U‖),
    mul_nonneg h₆ (sq_nonneg ‖yxMinusZ p U‖), mul_nonneg h₇ (sq_nonneg ‖yMinusU p U‖),
    mul_nonneg h₈ (sq_nonneg ‖neumannRpow p (1 / 2) U.v‖),
    mul_nonneg h₉ (sq_nonneg ‖neumannRpow p (1 / 2) U.z‖)]

/-- Coercivity bound for the second transverse velocity $\tilde{y}$ in terms of $\|U\|$. -/
theorem norm_yDot_le (U : EnergyPhaseSpace p) : ‖U.yDot‖ ≤ Real.sqrt p.ρ₃⁻¹ * ‖U‖ := by
  refine norm_le_of_mul_sq_le p.hρ₃ (norm_nonneg _) ?_
  rw [norm_sq_eq]
  have h₁ := p.hρ₁.le; have h₂ := p.hρ₂.le; have h₄ := p.hρ₄.le
  have h₅ := p.hκ₁.le; have h₆ := p.hκ₂.le; have h₇ := p.hm.le
  have h₈ := p.hb₁.le; have h₉ := p.hb₂.le
  linarith [mul_nonneg h₁ (sq_nonneg ‖U.uDot‖), mul_nonneg h₂ (sq_nonneg ‖U.vDot‖),
    mul_nonneg h₄ (sq_nonneg ‖U.zDot‖), mul_nonneg h₅ (sq_nonneg ‖uxMinusV p U‖),
    mul_nonneg h₆ (sq_nonneg ‖yxMinusZ p U‖), mul_nonneg h₇ (sq_nonneg ‖yMinusU p U‖),
    mul_nonneg h₈ (sq_nonneg ‖neumannRpow p (1 / 2) U.v‖),
    mul_nonneg h₉ (sq_nonneg ‖neumannRpow p (1 / 2) U.z‖)]

/-- Coercivity bound for the second angular velocity $\tilde{z}$ in terms of $\|U\|$. -/
theorem norm_zDot_le (U : EnergyPhaseSpace p) : ‖U.zDot‖ ≤ Real.sqrt p.ρ₄⁻¹ * ‖U‖ := by
  refine norm_le_of_mul_sq_le p.hρ₄ (norm_nonneg _) ?_
  rw [norm_sq_eq]
  have h₁ := p.hρ₁.le; have h₂ := p.hρ₂.le; have h₃ := p.hρ₃.le
  have h₅ := p.hκ₁.le; have h₆ := p.hκ₂.le; have h₇ := p.hm.le
  have h₈ := p.hb₁.le; have h₉ := p.hb₂.le
  linarith [mul_nonneg h₁ (sq_nonneg ‖U.uDot‖), mul_nonneg h₂ (sq_nonneg ‖U.vDot‖),
    mul_nonneg h₃ (sq_nonneg ‖U.yDot‖), mul_nonneg h₅ (sq_nonneg ‖uxMinusV p U‖),
    mul_nonneg h₆ (sq_nonneg ‖yxMinusZ p U‖), mul_nonneg h₇ (sq_nonneg ‖yMinusU p U‖),
    mul_nonneg h₈ (sq_nonneg ‖neumannRpow p (1 / 2) U.v‖),
    mul_nonneg h₉ (sq_nonneg ‖neumannRpow p (1 / 2) U.z‖)]

/-- Coercivity bound for the first shear strain $u_x - v$ in terms of $\|U\|$. -/
theorem norm_uxMinusV_le (U : EnergyPhaseSpace p) : ‖uxMinusV p U‖ ≤ Real.sqrt p.κ₁⁻¹ * ‖U‖ := by
  refine norm_le_of_mul_sq_le p.hκ₁ (norm_nonneg _) ?_
  rw [norm_sq_eq]
  have h₁ := p.hρ₁.le; have h₂ := p.hρ₂.le; have h₃ := p.hρ₃.le; have h₄ := p.hρ₄.le
  have h₆ := p.hκ₂.le; have h₇ := p.hm.le; have h₈ := p.hb₁.le; have h₉ := p.hb₂.le
  linarith [mul_nonneg h₁ (sq_nonneg ‖U.uDot‖), mul_nonneg h₂ (sq_nonneg ‖U.vDot‖),
    mul_nonneg h₃ (sq_nonneg ‖U.yDot‖), mul_nonneg h₄ (sq_nonneg ‖U.zDot‖),
    mul_nonneg h₆ (sq_nonneg ‖yxMinusZ p U‖), mul_nonneg h₇ (sq_nonneg ‖yMinusU p U‖),
    mul_nonneg h₈ (sq_nonneg ‖neumannRpow p (1 / 2) U.v‖),
    mul_nonneg h₉ (sq_nonneg ‖neumannRpow p (1 / 2) U.z‖)]

/-- Coercivity bound for the second shear strain $y_x - z$ in terms of $\|U\|$. -/
theorem norm_yxMinusZ_le (U : EnergyPhaseSpace p) : ‖yxMinusZ p U‖ ≤ Real.sqrt p.κ₂⁻¹ * ‖U‖ := by
  refine norm_le_of_mul_sq_le p.hκ₂ (norm_nonneg _) ?_
  rw [norm_sq_eq]
  have h₁ := p.hρ₁.le; have h₂ := p.hρ₂.le; have h₃ := p.hρ₃.le; have h₄ := p.hρ₄.le
  have h₅ := p.hκ₁.le; have h₇ := p.hm.le; have h₈ := p.hb₁.le; have h₉ := p.hb₂.le
  linarith [mul_nonneg h₁ (sq_nonneg ‖U.uDot‖), mul_nonneg h₂ (sq_nonneg ‖U.vDot‖),
    mul_nonneg h₃ (sq_nonneg ‖U.yDot‖), mul_nonneg h₄ (sq_nonneg ‖U.zDot‖),
    mul_nonneg h₅ (sq_nonneg ‖uxMinusV p U‖), mul_nonneg h₇ (sq_nonneg ‖yMinusU p U‖),
    mul_nonneg h₈ (sq_nonneg ‖neumannRpow p (1 / 2) U.v‖),
    mul_nonneg h₉ (sq_nonneg ‖neumannRpow p (1 / 2) U.z‖)]

/-- Coercivity bound for the interlayer displacement $y - u$ in terms of $\|U\|$. -/
theorem norm_yMinusU_le (U : EnergyPhaseSpace p) : ‖yMinusU p U‖ ≤ Real.sqrt p.m⁻¹ * ‖U‖ := by
  refine norm_le_of_mul_sq_le p.hm (norm_nonneg _) ?_
  rw [norm_sq_eq]
  have h₁ := p.hρ₁.le; have h₂ := p.hρ₂.le; have h₃ := p.hρ₃.le; have h₄ := p.hρ₄.le
  have h₅ := p.hκ₁.le; have h₆ := p.hκ₂.le; have h₈ := p.hb₁.le; have h₉ := p.hb₂.le
  linarith [mul_nonneg h₁ (sq_nonneg ‖U.uDot‖), mul_nonneg h₂ (sq_nonneg ‖U.vDot‖),
    mul_nonneg h₃ (sq_nonneg ‖U.yDot‖), mul_nonneg h₄ (sq_nonneg ‖U.zDot‖),
    mul_nonneg h₅ (sq_nonneg ‖uxMinusV p U‖), mul_nonneg h₆ (sq_nonneg ‖yxMinusZ p U‖),
    mul_nonneg h₈ (sq_nonneg ‖neumannRpow p (1 / 2) U.v‖),
    mul_nonneg h₉ (sq_nonneg ‖neumannRpow p (1 / 2) U.z‖)]

/-- Coercivity bound for $\|A_*^{1/2} v\|$ in terms of $\|U\|$. -/
theorem norm_neumannHalf_v_le (U : EnergyPhaseSpace p) :
    ‖neumannRpow p (1 / 2) U.v‖ ≤ Real.sqrt p.b₁⁻¹ * ‖U‖ := by
  refine norm_le_of_mul_sq_le p.hb₁ (norm_nonneg _) ?_
  rw [norm_sq_eq]
  have h₁ := p.hρ₁.le; have h₂ := p.hρ₂.le; have h₃ := p.hρ₃.le; have h₄ := p.hρ₄.le
  have h₅ := p.hκ₁.le; have h₆ := p.hκ₂.le; have h₇ := p.hm.le; have h₉ := p.hb₂.le
  linarith [mul_nonneg h₁ (sq_nonneg ‖U.uDot‖), mul_nonneg h₂ (sq_nonneg ‖U.vDot‖),
    mul_nonneg h₃ (sq_nonneg ‖U.yDot‖), mul_nonneg h₄ (sq_nonneg ‖U.zDot‖),
    mul_nonneg h₅ (sq_nonneg ‖uxMinusV p U‖), mul_nonneg h₆ (sq_nonneg ‖yxMinusZ p U‖),
    mul_nonneg h₇ (sq_nonneg ‖yMinusU p U‖),
    mul_nonneg h₉ (sq_nonneg ‖neumannRpow p (1 / 2) U.z‖)]

/-- Coercivity bound for $\|A_*^{1/2} z\|$ in terms of $\|U\|$. -/
theorem norm_neumannHalf_z_le (U : EnergyPhaseSpace p) :
    ‖neumannRpow p (1 / 2) U.z‖ ≤ Real.sqrt p.b₂⁻¹ * ‖U‖ := by
  refine norm_le_of_mul_sq_le p.hb₂ (norm_nonneg _) ?_
  rw [norm_sq_eq]
  have h₁ := p.hρ₁.le; have h₂ := p.hρ₂.le; have h₃ := p.hρ₃.le; have h₄ := p.hρ₄.le
  have h₅ := p.hκ₁.le; have h₆ := p.hκ₂.le; have h₇ := p.hm.le; have h₈ := p.hb₁.le
  linarith [mul_nonneg h₁ (sq_nonneg ‖U.uDot‖), mul_nonneg h₂ (sq_nonneg ‖U.vDot‖),
    mul_nonneg h₃ (sq_nonneg ‖U.yDot‖), mul_nonneg h₄ (sq_nonneg ‖U.zDot‖),
    mul_nonneg h₅ (sq_nonneg ‖uxMinusV p U‖), mul_nonneg h₆ (sq_nonneg ‖yxMinusZ p U‖),
    mul_nonneg h₇ (sq_nonneg ‖yMinusU p U‖),
    mul_nonneg h₈ (sq_nonneg ‖neumannRpow p (1 / 2) U.v‖)]

/-- Poincaré $L^2_*$ coercivity bound for $v$ in terms of $\|U\|$. -/
theorem norm_v_le (U : EnergyPhaseSpace p) :
    ‖(U.v : intervalZeroMeanL2 0 p.l p.hl)‖ ≤ ((p.l / Real.pi) * Real.sqrt p.b₁⁻¹) * ‖U‖ := by
  have hp := norm_le_mul_norm_neumannZeroMeanDeriv1D 0 p.l p.hl U.v
  rw [sub_zero, norm_neumannZeroMeanDeriv1D] at hp
  calc ‖(U.v : intervalZeroMeanL2 0 p.l p.hl)‖
      ≤ (p.l / Real.pi) * ‖neumannRpow p (1 / 2) U.v‖ := hp
    _ ≤ (p.l / Real.pi) * (Real.sqrt p.b₁⁻¹ * ‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_neumannHalf_v_le U) (div_nonneg p.hl.le Real.pi_pos.le)
    _ = ((p.l / Real.pi) * Real.sqrt p.b₁⁻¹) * ‖U‖ := by ring

/-- Poincaré $L^2_*$ coercivity bound for $z$ in terms of $\|U\|$. -/
theorem norm_z_le (U : EnergyPhaseSpace p) :
    ‖(U.z : intervalZeroMeanL2 0 p.l p.hl)‖ ≤ ((p.l / Real.pi) * Real.sqrt p.b₂⁻¹) * ‖U‖ := by
  have hp := norm_le_mul_norm_neumannZeroMeanDeriv1D 0 p.l p.hl U.z
  rw [sub_zero, norm_neumannZeroMeanDeriv1D] at hp
  calc ‖(U.z : intervalZeroMeanL2 0 p.l p.hl)‖
      ≤ (p.l / Real.pi) * ‖neumannRpow p (1 / 2) U.z‖ := hp
    _ ≤ (p.l / Real.pi) * (Real.sqrt p.b₂⁻¹ * ‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_neumannHalf_z_le U) (div_nonneg p.hl.le Real.pi_pos.le)
    _ = ((p.l / Real.pi) * Real.sqrt p.b₂⁻¹) * ‖U‖ := by ring

/-- Coercivity bound for $\|A^{1/2} u\|$ in terms of $\|U\|$. -/
theorem norm_dirichletHalf_u_le (U : EnergyPhaseSpace p) :
    ‖dirichletRpow p (1 / 2) U.u‖ ≤
      (Real.sqrt p.κ₁⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₁⁻¹) * ‖U‖ := by
  rw [← norm_dirichletDeriv1D 0 p.l p.hl U.u]
  have hsplit : dirichletDeriv p U.u = uxMinusV p U + (U.v : intervalZeroMeanL2 0 p.l p.hl) := by
    rw [uxMinusV_apply]; abel
  calc ‖dirichletDeriv p U.u‖
      = ‖uxMinusV p U + (U.v : intervalZeroMeanL2 0 p.l p.hl)‖ := by rw [hsplit]
    _ ≤ ‖uxMinusV p U‖ + ‖(U.v : intervalZeroMeanL2 0 p.l p.hl)‖ := norm_add_le _ _
    _ ≤ Real.sqrt p.κ₁⁻¹ * ‖U‖ + ((p.l / Real.pi) * Real.sqrt p.b₁⁻¹) * ‖U‖ :=
        add_le_add (norm_uxMinusV_le U) (norm_v_le U)
    _ = (Real.sqrt p.κ₁⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₁⁻¹) * ‖U‖ := by ring

/-- Coercivity bound for $\|A^{1/2} y\|$ in terms of $\|U\|$. -/
theorem norm_dirichletHalf_y_le (U : EnergyPhaseSpace p) :
    ‖dirichletRpow p (1 / 2) U.y‖ ≤
      (Real.sqrt p.κ₂⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₂⁻¹) * ‖U‖ := by
  rw [← norm_dirichletDeriv1D 0 p.l p.hl U.y]
  have hsplit : dirichletDeriv p U.y = yxMinusZ p U + (U.z : intervalZeroMeanL2 0 p.l p.hl) := by
    rw [yxMinusZ_apply]; abel
  calc ‖dirichletDeriv p U.y‖
      = ‖yxMinusZ p U + (U.z : intervalZeroMeanL2 0 p.l p.hl)‖ := by rw [hsplit]
    _ ≤ ‖yxMinusZ p U‖ + ‖(U.z : intervalZeroMeanL2 0 p.l p.hl)‖ := norm_add_le _ _
    _ ≤ Real.sqrt p.κ₂⁻¹ * ‖U‖ + ((p.l / Real.pi) * Real.sqrt p.b₂⁻¹) * ‖U‖ :=
        add_le_add (norm_yxMinusZ_le U) (norm_z_le U)
    _ = (Real.sqrt p.κ₂⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₂⁻¹) * ‖U‖ := by ring

/-- Poincaré $L^2$ coercivity bound for $u$ in terms of $\|U\|$. -/
theorem norm_u_le (U : EnergyPhaseSpace p) :
    ‖(U.u : intervalL2 0 p.l)‖ ≤
      ((p.l / Real.pi) * (Real.sqrt p.κ₁⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₁⁻¹)) * ‖U‖ := by
  have hp := norm_le_mul_norm_dirichletDeriv1D 0 p.l p.hl U.u
  rw [sub_zero, norm_dirichletDeriv1D] at hp
  calc ‖(U.u : intervalL2 0 p.l)‖
      ≤ (p.l / Real.pi) * ‖dirichletRpow p (1 / 2) U.u‖ := hp
    _ ≤ (p.l / Real.pi) *
          ((Real.sqrt p.κ₁⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₁⁻¹) * ‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_dirichletHalf_u_le U)
          (div_nonneg p.hl.le Real.pi_pos.le)
    _ = ((p.l / Real.pi) * (Real.sqrt p.κ₁⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₁⁻¹)) * ‖U‖ := by
        ring

/-- Poincaré $L^2$ coercivity bound for $y$ in terms of $\|U\|$. -/
theorem norm_y_le (U : EnergyPhaseSpace p) :
    ‖(U.y : intervalL2 0 p.l)‖ ≤
      ((p.l / Real.pi) * (Real.sqrt p.κ₂⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₂⁻¹)) * ‖U‖ := by
  have hp := norm_le_mul_norm_dirichletDeriv1D 0 p.l p.hl U.y
  rw [sub_zero, norm_dirichletDeriv1D] at hp
  calc ‖(U.y : intervalL2 0 p.l)‖
      ≤ (p.l / Real.pi) * ‖dirichletRpow p (1 / 2) U.y‖ := hp
    _ ≤ (p.l / Real.pi) *
          ((Real.sqrt p.κ₂⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₂⁻¹) * ‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_dirichletHalf_y_le U)
          (div_nonneg p.hl.le Real.pi_pos.le)
    _ = ((p.l / Real.pi) * (Real.sqrt p.κ₂⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₂⁻¹)) * ‖U‖ := by
        ring

/-- Upper bound of the squared energy norm on `EnergyPhaseSpace p` in terms of the eight component
$L^2$ and first-derivative norms. -/
theorem norm_sq_le_components (U : EnergyPhaseSpace p) :
    ‖U‖ ^ 2 ≤
      p.ρ₁ * ‖U.uDot‖ ^ 2 + p.ρ₂ * ‖U.vDot‖ ^ 2 + p.ρ₃ * ‖U.yDot‖ ^ 2 + p.ρ₄ * ‖U.zDot‖ ^ 2 +
      (2 * p.κ₁ + 4 * p.m * (p.l / Real.pi) ^ 2) * ‖dirichletDeriv p U.u‖ ^ 2 +
      (2 * p.κ₂ + 4 * p.m * (p.l / Real.pi) ^ 2) * ‖dirichletDeriv p U.y‖ ^ 2 +
      (p.b₁ + 2 * p.κ₁ * (p.l / Real.pi) ^ 2) * ‖neumannDeriv p U.v‖ ^ 2 +
      (p.b₂ + 2 * p.κ₂ * (p.l / Real.pi) ^ 2) * ‖neumannDeriv p U.z‖ ^ 2 := by
  have huxv : ‖uxMinusV p U‖ ^ 2 ≤
      2 * ‖dirichletDeriv p U.u‖ ^ 2 + 2 * (p.l / Real.pi) ^ 2 * ‖neumannDeriv p U.v‖ ^ 2 := by
    have htri : ‖uxMinusV p U‖ ≤ ‖dirichletDeriv p U.u‖ + ‖(U.v : intervalZeroMeanL2 0 p.l p.hl)‖ :=
      by rw [uxMinusV_apply]; exact norm_sub_le _ _
    have hpoinc := norm_le_mul_norm_neumannZeroMeanDeriv1D 0 p.l p.hl U.v
    rw [sub_zero] at hpoinc
    have hsum : ‖uxMinusV p U‖ ≤ ‖dirichletDeriv p U.u‖ + (p.l / Real.pi) * ‖neumannDeriv p U.v‖ :=
      htri.trans (add_le_add le_rfl hpoinc)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    nlinarith [sq_nonneg (‖dirichletDeriv p U.u‖ - (p.l / Real.pi) * ‖neumannDeriv p U.v‖)]
  have hyxz : ‖yxMinusZ p U‖ ^ 2 ≤
      2 * ‖dirichletDeriv p U.y‖ ^ 2 + 2 * (p.l / Real.pi) ^ 2 * ‖neumannDeriv p U.z‖ ^ 2 := by
    have htri : ‖yxMinusZ p U‖ ≤ ‖dirichletDeriv p U.y‖ + ‖(U.z : intervalZeroMeanL2 0 p.l p.hl)‖ :=
      by rw [yxMinusZ_apply]; exact norm_sub_le _ _
    have hpoinc := norm_le_mul_norm_neumannZeroMeanDeriv1D 0 p.l p.hl U.z
    rw [sub_zero] at hpoinc
    have hsum : ‖yxMinusZ p U‖ ≤ ‖dirichletDeriv p U.y‖ + (p.l / Real.pi) * ‖neumannDeriv p U.z‖ :=
      htri.trans (add_le_add le_rfl hpoinc)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    nlinarith [sq_nonneg (‖dirichletDeriv p U.y‖ - (p.l / Real.pi) * ‖neumannDeriv p U.z‖)]
  have hyu : ‖yMinusU p U‖ ^ 2 ≤
      4 * (p.l / Real.pi) ^ 2 * ‖dirichletDeriv p U.y‖ ^ 2 +
        4 * (p.l / Real.pi) ^ 2 * ‖dirichletDeriv p U.u‖ ^ 2 := by
    have htri : ‖yMinusU p U‖ ≤ ‖(U.y : intervalL2 0 p.l)‖ + ‖(U.u : intervalL2 0 p.l)‖ := by
      rw [yMinusU_apply]; exact norm_sub_le _ _
    have hpy := norm_le_mul_norm_dirichletDeriv1D 0 p.l p.hl U.y
    have hpu := norm_le_mul_norm_dirichletDeriv1D 0 p.l p.hl U.u
    rw [sub_zero] at hpy hpu
    have hsum : ‖yMinusU p U‖ ≤
        (p.l / Real.pi) * ‖dirichletDeriv p U.y‖ + (p.l / Real.pi) * ‖dirichletDeriv p U.u‖ :=
      htri.trans (add_le_add hpy hpu)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    have h1 : ((p.l / Real.pi) * ‖dirichletDeriv p U.y‖ +
          (p.l / Real.pi) * ‖dirichletDeriv p U.u‖) ^ 2 ≤
        2 * ((p.l / Real.pi) * ‖dirichletDeriv p U.y‖) ^ 2 +
          2 * ((p.l / Real.pi) * ‖dirichletDeriv p U.u‖) ^ 2 := by
      nlinarith [sq_nonneg ((p.l / Real.pi) * ‖dirichletDeriv p U.y‖ -
        (p.l / Real.pi) * ‖dirichletDeriv p U.u‖)]
    nlinarith
  rw [norm_sq_eq, ← norm_neumannZeroMeanDeriv1D 0 p.l p.hl U.v,
    ← norm_neumannZeroMeanDeriv1D 0 p.l p.hl U.z]
  have hκ₁ := p.hκ₁.le; have hκ₂ := p.hκ₂.le; have hm := p.hm.le
  nlinarith [mul_le_mul_of_nonneg_left huxv hκ₁, mul_le_mul_of_nonneg_left hyxz hκ₂,
    mul_le_mul_of_nonneg_left hyu hm]

end ComponentBounds

section Completeness

variable {p : NanotubeCoefficients}

private lemma cauchySeq_map_of_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : ℕ → α} (g : α → β) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n m, dist (g (f n)) (g (f m)) ≤ C * dist (f n) (f m))
    (hf : CauchySeq f) : CauchySeq (fun n ↦ g (f n)) := by
  rw [Metric.cauchySeq_iff] at hf ⊢
  intro ε hε
  by_cases hC0 : C = 0
  · refine ⟨0, fun n _ m _ ↦ ?_⟩
    have hd := hg n m
    rw [hC0, zero_mul] at hd
    exact hd.trans_lt hε
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    obtain ⟨N, hN⟩ := hf (ε / C) (div_pos hε hCpos)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    calc dist (g (f n)) (g (f m)) ≤ C * dist (f n) (f m) := hg n m
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN n hn m hm) hCpos
      _ = ε := mul_div_cancel₀ ε hC0

/-- Hilbert-space completeness of `EnergyPhaseSpace p` under the coupled Timoshenko energy norm. -/
instance instCompleteSpaceEnergyPhaseSpace : CompleteSpace (EnergyPhaseSpace p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hc_uDot : CauchySeq (fun n ↦ (f n).uDot) :=
    cauchySeq_map_of_le (fun U : EnergyPhaseSpace p ↦ U.uDot) (Real.sqrt_nonneg _)
      (fun n m ↦ by simpa only [dist_eq_norm, ← sub_uDot] using norm_uDot_le (f n - f m)) hf
  have hc_vDot : CauchySeq (fun n ↦ (f n).vDot) :=
    cauchySeq_map_of_le (fun U : EnergyPhaseSpace p ↦ U.vDot) (Real.sqrt_nonneg _)
      (fun n m ↦ by simpa only [dist_eq_norm, ← sub_vDot] using norm_vDot_le (f n - f m)) hf
  have hc_yDot : CauchySeq (fun n ↦ (f n).yDot) :=
    cauchySeq_map_of_le (fun U : EnergyPhaseSpace p ↦ U.yDot) (Real.sqrt_nonneg _)
      (fun n m ↦ by simpa only [dist_eq_norm, ← sub_yDot] using norm_yDot_le (f n - f m)) hf
  have hc_zDot : CauchySeq (fun n ↦ (f n).zDot) :=
    cauchySeq_map_of_le (fun U : EnergyPhaseSpace p ↦ U.zDot) (Real.sqrt_nonneg _)
      (fun n m ↦ by simpa only [dist_eq_norm, ← sub_zDot] using norm_zDot_le (f n - f m)) hf
  have hc_du : CauchySeq (fun n ↦ dirichletDeriv p (f n).u) :=
    cauchySeq_map_of_le (fun U : EnergyPhaseSpace p ↦ dirichletDeriv p U.u)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg p.hl.le Real.pi_pos.le)
        (Real.sqrt_nonneg _)))
      (fun n m ↦ by
        simpa only [dist_eq_norm, ← map_sub, ← sub_u, norm_dirichletDeriv1D] using
          norm_dirichletHalf_u_le (f n - f m)) hf
  have hc_dy : CauchySeq (fun n ↦ dirichletDeriv p (f n).y) :=
    cauchySeq_map_of_le (fun U : EnergyPhaseSpace p ↦ dirichletDeriv p U.y)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg p.hl.le Real.pi_pos.le)
        (Real.sqrt_nonneg _)))
      (fun n m ↦ by
        simpa only [dist_eq_norm, ← map_sub, ← sub_y, norm_dirichletDeriv1D] using
          norm_dirichletHalf_y_le (f n - f m)) hf
  have hc_nv : CauchySeq (fun n ↦ neumannDeriv p (f n).v) :=
    cauchySeq_map_of_le (fun U : EnergyPhaseSpace p ↦ neumannDeriv p U.v) (Real.sqrt_nonneg _)
      (fun n m ↦ by
        simpa only [dist_eq_norm, ← map_sub, ← sub_v, norm_neumannZeroMeanDeriv1D] using
          norm_neumannHalf_v_le (f n - f m)) hf
  have hc_nz : CauchySeq (fun n ↦ neumannDeriv p (f n).z) :=
    cauchySeq_map_of_le (fun U : EnergyPhaseSpace p ↦ neumannDeriv p U.z) (Real.sqrt_nonneg _)
      (fun n m ↦ by
        simpa only [dist_eq_norm, ← map_sub, ← sub_z, norm_neumannZeroMeanDeriv1D] using
          norm_neumannHalf_z_le (f n - f m)) hf
  obtain ⟨uDotL, huDotL⟩ := cauchySeq_tendsto_of_complete hc_uDot
  obtain ⟨vDotL, hvDotL⟩ := cauchySeq_tendsto_of_complete hc_vDot
  obtain ⟨yDotL, hyDotL⟩ := cauchySeq_tendsto_of_complete hc_yDot
  obtain ⟨zDotL, hzDotL⟩ := cauchySeq_tendsto_of_complete hc_zDot
  obtain ⟨duL, hduL⟩ := cauchySeq_tendsto_of_complete hc_du
  obtain ⟨dyL, hdyL⟩ := cauchySeq_tendsto_of_complete hc_dy
  obtain ⟨nvL, hnvL⟩ := cauchySeq_tendsto_of_complete hc_nv
  obtain ⟨nzL, hnzL⟩ := cauchySeq_tendsto_of_complete hc_nz
  obtain ⟨uL, huL⟩ := (dirichletDeriv1D_bijective 0 p.l p.hl).2 duL
  obtain ⟨yL, hyL⟩ := (dirichletDeriv1D_bijective 0 p.l p.hl).2 dyL
  obtain ⟨vL, hvL⟩ := (neumannZeroMeanDeriv1D_bijective 0 p.l p.hl).2 nvL
  obtain ⟨zL, hzL⟩ := (neumannZeroMeanDeriv1D_bijective 0 p.l p.hl).2 nzL
  let U : EnergyPhaseSpace p := ⟨uL, uDotL, vL, vDotL, yL, yDotL, zL, zDotL⟩
  refine ⟨U, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Filter.Tendsto (fun n ↦ ‖f n - U‖ ^ 2) Filter.atTop (nhds 0) := by
    have hbound : Filter.Tendsto (fun n ↦
        p.ρ₁ * ‖(f n).uDot - uDotL‖ ^ 2 + p.ρ₂ * ‖(f n).vDot - vDotL‖ ^ 2 +
        p.ρ₃ * ‖(f n).yDot - yDotL‖ ^ 2 + p.ρ₄ * ‖(f n).zDot - zDotL‖ ^ 2 +
        (2 * p.κ₁ + 4 * p.m * (p.l / Real.pi) ^ 2) * ‖dirichletDeriv p (f n).u - duL‖ ^ 2 +
        (2 * p.κ₂ + 4 * p.m * (p.l / Real.pi) ^ 2) * ‖dirichletDeriv p (f n).y - dyL‖ ^ 2 +
        (p.b₁ + 2 * p.κ₁ * (p.l / Real.pi) ^ 2) * ‖neumannDeriv p (f n).v - nvL‖ ^ 2 +
        (p.b₂ + 2 * p.κ₂ * (p.l / Real.pi) ^ 2) * ‖neumannDeriv p (f n).z - nzL‖ ^ 2)
        Filter.atTop (nhds 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp huDotL).pow 2
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hvDotL).pow 2
      have h3 := (tendsto_iff_norm_sub_tendsto_zero.mp hyDotL).pow 2
      have h4 := (tendsto_iff_norm_sub_tendsto_zero.mp hzDotL).pow 2
      have h5 := (tendsto_iff_norm_sub_tendsto_zero.mp hduL).pow 2
      have h6 := (tendsto_iff_norm_sub_tendsto_zero.mp hdyL).pow 2
      have h7 := (tendsto_iff_norm_sub_tendsto_zero.mp hnvL).pow 2
      have h8 := (tendsto_iff_norm_sub_tendsto_zero.mp hnzL).pow 2
      simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] using
        ((((((((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add
          (h4.const_mul _)).add (h5.const_mul _)).add (h6.const_mul _)).add
          (h7.const_mul _)).add (h8.const_mul _))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    have hcomp := norm_sq_le_components (f n - U)
    rw [sub_uDot, sub_vDot, sub_yDot, sub_zDot, sub_u, sub_v, sub_y, sub_z,
      map_sub (dirichletDeriv p), map_sub (dirichletDeriv p),
      (neumannDeriv p).map_sub ((f n).v) U.v, (neumannDeriv p).map_sub ((f n).z) U.z] at hcomp
    simpa only [U, huL, hyL, hvL, hzL] using hcomp
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_tend.sqrt

end Completeness

end Papers.arxiv_2510_09865
