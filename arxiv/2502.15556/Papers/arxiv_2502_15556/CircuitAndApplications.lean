module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Jin, Yuhan Huang, Shaojun Wu, Guanyu
   Zhou, Chang-Ling Zou, Luyan Sun, Xiaoting Wang, "Fixed-point quantum continuous search
   algorithm with optimal query complexity", arXiv:2502.15556, https://arxiv.org/abs/2502.15556,
   DOI: https://doi.org/10.1007/s11433-024-2629-1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15556.Defs
public import Papers.arxiv_2502_15556.FixedPoint
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# CV Circuit Implementation, Optimization, Noise, and Spectral Applications

This module formalizes Sections 2.2, 4, and 5 (`sec-impl`, `sec-opt`, `sec-eigen`,
`main.tex:218-264, 329-418`) of `arXiv:2502.15556`:

1. **Continuous-variable (CV) circuit building blocks (`sec-impl`, Eqs. (5)–(7))**:
   - Unitary phase-multiplication operators `positionPhaseShift` ($Z(\alpha) = e^{-i\alpha\hat y}$),
     momentum translations `momentumTranslation` ($X(\beta) = e^{-i\beta\hat p}$), Weyl commutation
     $Z(-\beta) X(1) Z(\beta) = e^{i\beta} X(1)$, the CV oracle `cvOracle`
     ($O\Psi(x,y) = \Psi(x, y - \mathbf{1}_Q(x))$), and $\tilde R_t(\beta) = Z(-\beta) O Z(\beta)$.
   - Rigorous $L^2$-wavepacket limit proving that $\tilde R_t(\beta)(\psi \otimes \chi_L)$
     converges to $(O_Q(\beta)\psi) \otimes \chi_L$ with exact squared error
     $\frac{1}{L}\|P_Q \psi\|^2 \to 0$ as $L \to \infty$ (Eq. (5)).
   - Feature-based internal oracle $O = U_H^\dagger U_C U_H$ (Eqs. (6)–(7)) on three registers.
2. **Constrained optimization, Rosenbrock benchmark, and depolarizing noise (`sec-opt`,
   Eqs. (8)–(11))**:
   - Gradient oracle `gradOracle` instantiating $O = U_H^\dagger U_C U_H$ with $g = \nabla h$.
   - The Rosenbrock benchmark $h(x_1, x_2) = (1 - x_1)^2 + 100(x_2 - x_1^2)^2$ on the disk
     $A = \{x_1^2 + x_2^2 \le 2\}$: exact area $\mu(A) = 2\pi$, unique minimizer $(1, 1) \in A$,
     exact Fréchet gradient, and strictly positive target measure $\mu(Q) > 0$.
   - Depolarizing channel $\epsilon(\rho) = (1-\eta)\rho + \frac{\eta}{2}I$ built on
     `Cslib.Quantum.IsDensityMatrix` (`CslibFrontier.Foundations.Quantum.DensityMatrix`), proving
     density-matrix preservation, unitary covariance, exact $q$-step noisy state and success
     probability, and convergence to $1/2$ as $q \to \infty$ for $\eta \in (0, 1]$.
3. **Spectral problems and cubic-phase circuit (`sec-eigen`, Eqs. (12)–(16))**:
   - Spectral oracle $O_{[a,b]} = (e^{i\hat B \otimes \hat p}\otimes I)(I\otimes U_{[a,b]})
     (e^{-i\hat B \otimes \hat p}\otimes I)$ for both continuous and discrete (`Measure.count`)
     spectra, preparing the normalized eigenstate superposition $|t\rangle$ (Eq. (16)).
   - Cubic-phase conjugation $e^{-i\theta_2 x^3}(-i\frac{d}{dx})(e^{i\theta_2 x^3}\psi) =
     -i\psi' + 3\theta_2 x^2 \psi$ and the 1-parameter unitary group
     $U(t) = e^{-i\theta_2 \hat x^3} e^{-i t\theta_1 \hat p_1 \otimes \hat p_2}
     e^{i\theta_2 \hat x^3}$ with exact group law and infinitesimal generator
     $-i\theta_1(\hat p_1 + 3\theta_2 \hat x^2) \otimes \hat p_2$ (Eq. (12)).
-/

public section

namespace Papers.arxiv_2502_15556

open MeasureTheory Complex Filter Cslib.Quantum
open scoped InnerProductSpace ENNReal Topology Matrix ComplexOrder

section UnitaryBuildingBlocks

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem phaseMul_memLp (ν : Measure Ω) {θ : Ω → ℝ} (hθ : Measurable θ)
    (Ψ : Lp ℂ 2 ν) :
    MemLp (fun ω ↦ Complex.exp (Complex.I * (θ ω : ℂ)) * Ψ ω) 2 ν := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ Complex.exp (Complex.I * (θ ω : ℂ)) * Ψ ω) ν :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.comp
      hθ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable Ψ)
  refine MemLp.mono (Lp.memLp Ψ) hmeas (Filter.Eventually.of_forall fun ω ↦ le_of_eq ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Pointwise multiplication by a unit-modulus phase $e^{i\theta(\omega)}$ as a unitary operator
(`LinearIsometryEquiv`) on $L^2(\Omega, \nu; \mathbb{C})$. -/
noncomputable def phaseMulEquiv (ν : Measure Ω) {θ : Ω → ℝ} (hθ : Measurable θ) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  let applyPhase : ∀ (ϕ : Ω → ℝ), Measurable ϕ → Lp ℂ 2 ν → Lp ℂ 2 ν :=
    fun ϕ hϕ Ψ ↦ (phaseMul_memLp ν hϕ Ψ).toLp (fun ω ↦ Complex.exp (Complex.I * (ϕ ω : ℂ)) * Ψ ω)
  have hcoe : ∀ (ϕ : Ω → ℝ) (hϕ : Measurable ϕ) (Ψ : Lp ℂ 2 ν),
      applyPhase ϕ hϕ Ψ =ᵐ[ν] fun ω ↦ Complex.exp (Complex.I * (ϕ ω : ℂ)) * Ψ ω :=
    fun ϕ hϕ Ψ ↦ (phaseMul_memLp ν hϕ Ψ).coeFn_toLp
  refine
    { toFun := applyPhase θ hθ
      invFun := applyPhase (fun ω ↦ -θ ω) hθ.neg
      map_add' := fun Ψ₁ Ψ₂ ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [hcoe θ hθ (Ψ₁ + Ψ₂), Lp.coeFn_add (applyPhase θ hθ Ψ₁) (applyPhase θ hθ Ψ₂),
          hcoe θ hθ Ψ₁, hcoe θ hθ Ψ₂, Lp.coeFn_add Ψ₁ Ψ₂] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c Ψ ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [hcoe θ hθ (c • Ψ), Lp.coeFn_smul c (applyPhase θ hθ Ψ),
          hcoe θ hθ Ψ, Lp.coeFn_smul c Ψ] with ω h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      left_inv := fun Ψ ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [hcoe (fun ω ↦ -θ ω) hθ.neg (applyPhase θ hθ Ψ), hcoe θ hθ Ψ] with ω h1 h2
        rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
        simp
      right_inv := fun Ψ ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [hcoe θ hθ (applyPhase (fun ω ↦ -θ ω) hθ.neg Ψ),
          hcoe (fun ω ↦ -θ ω) hθ.neg Ψ] with ω h1 h2
        rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
        simp
      norm_map' := fun Ψ ↦ by
        have hnorm_ae : ∀ᵐ ω ∂ν, ‖applyPhase θ hθ Ψ ω‖ = ‖Ψ ω‖ := by
          filter_upwards [hcoe θ hθ Ψ] with ω hω
          rw [hω, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
          hnorm_ae }

/-- Almost-everywhere action of `phaseMulEquiv`. -/
theorem coeFn_phaseMulEquiv (ν : Measure Ω) {θ : Ω → ℝ} (hθ : Measurable θ) (Ψ : Lp ℂ 2 ν) :
    phaseMulEquiv ν hθ Ψ =ᵐ[ν] fun ω ↦ Complex.exp (Complex.I * (θ ω : ℂ)) * Ψ ω :=
  (phaseMul_memLp ν hθ Ψ).coeFn_toLp

/-- Inverse of `phaseMulEquiv` negates the phase function. -/
theorem coeFn_phaseMulEquiv_symm (ν : Measure Ω) {θ : Ω → ℝ} (hθ : Measurable θ) (Ψ : Lp ℂ 2 ν) :
    (phaseMulEquiv ν hθ).symm Ψ =ᵐ[ν] fun ω ↦ Complex.exp (-(Complex.I * (θ ω : ℂ))) * Ψ ω := by
  have h := (phaseMul_memLp ν hθ.neg Ψ).coeFn_toLp
  filter_upwards [h] with ω hω
  change ((phaseMul_memLp ν hθ.neg Ψ).toLp _) ω = _
  simpa [Complex.ofReal_neg, mul_neg] using hω

/-- Fiberwise translation shear $(x, y) \mapsto (x, y - s(x))$ on $X \times G$ is
measure-preserving for any `SFinite` measure $\mu$ on $X$ and any additive right-invariant
$\sigma$-finite measure $\nu$ on $G$. -/
private theorem measurePreserving_shearSub {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure X) [SFinite μ] (ν : Measure G) [SFinite ν] [ν.IsAddRightInvariant]
    {s : X → G} (hs : Measurable s) :
    MeasurePreserving (fun p : X × G ↦ (p.1, p.2 - s p.1)) (μ.prod ν) (μ.prod ν) := by
  refine (MeasurePreserving.id μ).skew_product (g := fun x y ↦ y - s x) ?_ ?_
  · exact measurable_snd.sub (hs.comp measurable_fst)
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hmp : MeasurePreserving (fun y : G ↦ y + (-s x)) ν ν :=
      measurePreserving_add_right ν (-s x)
    simpa [sub_eq_add_neg] using hmp.map_eq

/-- Inverse fiberwise translation shear $(x, y) \mapsto (x, y + s(x))$ is measure-preserving. -/
private theorem measurePreserving_shearAdd {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure X) [SFinite μ] (ν : Measure G) [SFinite ν] [ν.IsAddRightInvariant]
    {s : X → G} (hs : Measurable s) :
    MeasurePreserving (fun p : X × G ↦ (p.1, p.2 + s p.1)) (μ.prod ν) (μ.prod ν) := by
  have hneg := measurePreserving_shearSub μ ν hs.neg
  simpa [sub_neg_eq_add] using hneg

/-- Unitary fiberwise shift operator $(\mathcal{S}_s \Psi)(x, y) = \Psi(x, y - s(x))$ on
$L^2(X \times G, \mu \times \nu; \mathbb{C})$. -/
noncomputable def shearShiftEquiv {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure X) [SFinite μ] (ν : Measure G) [SFinite ν] [ν.IsAddRightInvariant]
    {s : X → G} (hs : Measurable s) :
    Lp ℂ 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_shearSub μ ν hs)
    (measurePreserving_shearAdd μ ν hs)
    (Filter.Eventually.of_forall fun p ↦ by simp)

/-- Almost-everywhere action of `shearShiftEquiv`. -/
theorem coeFn_shearShiftEquiv {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure X) [SFinite μ] (ν : Measure G) [SFinite ν] [ν.IsAddRightInvariant]
    {s : X → G} (hs : Measurable s) (Ψ : Lp ℂ 2 (μ.prod ν)) :
    shearShiftEquiv μ ν hs Ψ =ᵐ[μ.prod ν] fun p ↦ Ψ (p.1, p.2 - s p.1) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ) (measurePreserving_shearSub μ ν hs)
    (measurePreserving_shearAdd μ ν hs) (Filter.Eventually.of_forall fun p ↦ by simp) Ψ

/-- Almost-everywhere action of `(shearShiftEquiv μ ν hs).symm`. -/
theorem coeFn_shearShiftEquiv_symm {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure X) [SFinite μ] (ν : Measure G) [SFinite ν] [ν.IsAddRightInvariant]
    {s : X → G} (hs : Measurable s) (Ψ : Lp ℂ 2 (μ.prod ν)) :
    (shearShiftEquiv μ ν hs).symm Ψ =ᵐ[μ.prod ν] fun p ↦ Ψ (p.1, p.2 + s p.1) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm (𝕜 := ℂ) (measurePreserving_shearSub μ ν hs)
    (measurePreserving_shearAdd μ ν hs) (Filter.Eventually.of_forall fun p ↦ by simp) Ψ

private theorem tensorProdLp_memLp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (ψ : Lp ℂ 2 μ) (χ : Lp ℂ 2 ν) :
    MemLp (fun p : X × Y ↦ ψ p.1 * χ p.2) 2 (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun p : X × Y ↦ ψ p.1 * χ p.2) (μ.prod ν) :=
    ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((Lp.aestronglyMeasurable χ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hprod_int : ∫⁻ p : X × Y, ‖ψ p.1 * χ p.2‖ₑ ^ (2 : ℝ) ∂(μ.prod ν) =
      (∫⁻ x, ‖ψ x‖ₑ ^ (2 : ℝ) ∂μ) * (∫⁻ y, ‖χ y‖ₑ ^ (2 : ℝ) ∂ν) := by
    have hfn : (fun p : X × Y ↦ ‖ψ p.1 * χ p.2‖ₑ ^ (2 : ℝ)) =
        fun p ↦ ‖ψ p.1‖ₑ ^ (2 : ℝ) * ‖χ p.2‖ₑ ^ (2 : ℝ) := by
      funext p
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [hfn, lintegral_prod]
    · simp_rw [lintegral_const_mul'' _ ((Lp.aestronglyMeasurable χ).eNorm.pow_const (2 : ℝ))]
      rw [lintegral_mul_const'' _ ((Lp.aestronglyMeasurable ψ).eNorm.pow_const (2 : ℝ))]
    · exact ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).eNorm.pow_const (2 : ℝ) |>.mul
        (((Lp.aestronglyMeasurable χ).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).eNorm.pow_const (2 : ℝ))
  rw [hprod_int]
  have hψ_lt : ∫⁻ x, ‖ψ x‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
    have h := Lp.eLpNorm_lt_top ψ
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable ψ)] at h
    simp only [ENNReal.toReal_ofNat, one_div] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).mp h
  have hχ_lt : ∫⁻ y, ‖χ y‖ₑ ^ (2 : ℝ) ∂ν < ∞ := by
    have h := Lp.eLpNorm_lt_top χ
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable χ)] at h
    simp only [ENNReal.toReal_ofNat, one_div] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).mp h
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top hψ_lt hχ_lt).ne

/-- Product wavefunction $\psi \otimes \chi \in L^2(X \times Y, \mu \times \nu; \mathbb{C})$. -/
noncomputable def tensorProdLp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (ψ : Lp ℂ 2 μ) (χ : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (tensorProdLp_memLp ψ χ).toLp (fun p ↦ ψ p.1 * χ p.2)

/-- Almost-everywhere action of `tensorProdLp`. -/
theorem coeFn_tensorProdLp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (ψ : Lp ℂ 2 μ) (χ : Lp ℂ 2 ν) :
    tensorProdLp ψ χ =ᵐ[μ.prod ν] fun p ↦ ψ p.1 * χ p.2 :=
  (tensorProdLp_memLp ψ χ).coeFn_toLp

/-- Helper linking the squared $L^2$-norm of an element `f : Lp ℂ 2 ν` to the `lintegral` of its
squared `enorm`. -/
private theorem lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (f : Lp ℂ 2 ν) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hnorm := Lp.norm_def f
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)] at hnorm
  simp only [ENNReal.toReal_ofNat, one_div] at hnorm
  have hlt : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν ≠ ∞ := by
    have h := Lp.eLpNorm_lt_top f
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)] at h
    simp only [ENNReal.toReal_ofNat, one_div] at h
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).mp h).ne
  rw [hnorm, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℝ)⁻¹ * (2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  exact (ENNReal.ofReal_toReal hlt).symm

end UnitaryBuildingBlocks

section CircuitImplementation

variable {X : Type*} [MeasurableSpace X]

/-- CV position phase shift $Z(\alpha) = e^{-i\alpha\hat y}$ acting on the auxiliary mode of
$L^2(X \times \mathbb{R}, \mu \times \mathrm{vol}; \mathbb{C})$ (`main.tex:230`). -/
noncomputable def positionPhaseShift (μ : Measure X) (α : ℝ) :
    Lp ℂ 2 (μ.prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod (volume : Measure ℝ)) :=
  phaseMulEquiv (μ.prod volume) (θ := fun p : X × ℝ ↦ -(α * p.2))
    (measurable_const.mul measurable_snd).neg

/-- Almost-everywhere action of `positionPhaseShift`. -/
theorem coeFn_positionPhaseShift (μ : Measure X) (α : ℝ)
    (Ψ : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) :
    positionPhaseShift μ α Ψ =ᵐ[μ.prod volume]
      fun p ↦ Complex.exp (Complex.I * ((-(α * p.2) : ℝ) : ℂ)) * Ψ p :=
  coeFn_phaseMulEquiv (μ.prod volume) (measurable_const.mul measurable_snd).neg Ψ

/-- CV momentum displacement $X(\beta) = e^{-i\beta\hat p}$ shifting the auxiliary coordinate
$(x, y) \mapsto (x, y - \beta)$ (`main.tex:230`). -/
noncomputable def momentumTranslation (μ : Measure X) [SFinite μ] (β : ℝ) :
    Lp ℂ 2 (μ.prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod (volume : Measure ℝ)) :=
  shearShiftEquiv μ volume (s := fun _ : X ↦ β) measurable_const

/-- Almost-everywhere action of `momentumTranslation`. -/
theorem coeFn_momentumTranslation (μ : Measure X) [SFinite μ] (β : ℝ)
    (Ψ : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) :
    momentumTranslation μ β Ψ =ᵐ[μ.prod volume] fun p ↦ Ψ (p.1, p.2 - β) :=
  coeFn_shearShiftEquiv μ volume (s := fun _ : X ↦ β) measurable_const Ψ

/-- Exact Weyl commutation relation $Z(-\beta) X(1) Z(\beta) = e^{i\beta} X(1)$ underlying Eq. (5)
(`main.tex:220-230`). -/
theorem weyl_commutation (μ : Measure X) [SFinite μ] (β : ℝ)
    (Ψ : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) :
    positionPhaseShift μ (-β) (momentumTranslation μ 1 (positionPhaseShift μ β Ψ)) =
      Complex.exp (Complex.I * (β : ℂ)) • momentumTranslation μ 1 Ψ := by
  apply Lp.ext_iff.mpr
  have h1 := coeFn_positionPhaseShift μ (-β) (momentumTranslation μ 1 (positionPhaseShift μ β Ψ))
  have h2 := coeFn_momentumTranslation μ 1 (positionPhaseShift μ β Ψ)
  have h3 := coeFn_positionPhaseShift μ β Ψ
  have hmp := measurePreserving_shearSub μ (volume : Measure ℝ)
    (s := fun _ : X ↦ (1 : ℝ)) measurable_const
  have h3_shift := hmp.quasiMeasurePreserving.ae_eq_comp h3
  have h4 := coeFn_momentumTranslation μ 1 Ψ
  have h5 := Lp.coeFn_smul (Complex.exp (Complex.I * (β : ℂ))) (momentumTranslation μ 1 Ψ)
  filter_upwards [h1, h2, h3_shift, h4, h5] with p hp1 hp2 hp3 hp4 hp5
  simp only [Function.comp_apply] at hp3
  rw [hp1, hp2, hp3, hp5, Pi.smul_apply, hp4, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

/-- CV quantum oracle $O\Psi(x, y) = \Psi(x, y - \mathbf{1}_Q(x))$ (`main.tex:223, 257`). -/
noncomputable def cvOracle (μ : Measure X) [SFinite μ] (Q : Set X) (hQ : MeasurableSet Q) :
    Lp ℂ 2 (μ.prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod (volume : Measure ℝ)) :=
  shearShiftEquiv μ volume (s := Q.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hQ)

/-- Almost-everywhere action of `cvOracle`. -/
theorem coeFn_cvOracle (μ : Measure X) [SFinite μ] (Q : Set X) (hQ : MeasurableSet Q)
    (Ψ : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) :
    cvOracle μ Q hQ Ψ =ᵐ[μ.prod volume]
      fun p ↦ Ψ (p.1, p.2 - Q.indicator (fun _ ↦ (1 : ℝ)) p.1) :=
  coeFn_shearShiftEquiv μ volume (s := Q.indicator (fun _ ↦ (1 : ℝ)))
    (measurable_const.indicator hQ) Ψ

/-- Circuit realization $\tilde R_t(\beta) = Z(-\beta) O Z(\beta)$ of the target phase-inversion
operator using a single oracle query (`main.tex:220-230`, Eq. (5)). -/
noncomputable def tildeRt (μ : Measure X) [SFinite μ] (Q : Set X) (hQ : MeasurableSet Q)
    (β : ℝ) : Lp ℂ 2 (μ.prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod (volume : Measure ℝ)) :=
  (positionPhaseShift μ β).trans ((cvOracle μ Q hQ).trans (positionPhaseShift μ (-β)))

/-- Exact pointwise action of $\tilde R_t(\beta) = Z(-\beta) O Z(\beta)$ on
$L^2(X \times \mathbb{R})$:
$(\tilde R_t(\beta)\Psi)(x, y) = e^{i\beta \mathbf{1}_Q(x)} \Psi(x, y - \mathbf{1}_Q(x))$
(`main.tex:223-228`). -/
theorem coeFn_tildeRt (μ : Measure X) [SFinite μ] (Q : Set X) (hQ : MeasurableSet Q) (β : ℝ)
    (Ψ : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) :
    tildeRt μ Q hQ β Ψ =ᵐ[μ.prod volume]
      fun p ↦ Complex.exp (Complex.I * ((β * Q.indicator (fun _ ↦ (1 : ℝ)) p.1 : ℝ) : ℂ)) *
        Ψ (p.1, p.2 - Q.indicator (fun _ ↦ (1 : ℝ)) p.1) := by
  have h1 := coeFn_positionPhaseShift μ (-β) (cvOracle μ Q hQ (positionPhaseShift μ β Ψ))
  have h2 := coeFn_cvOracle μ Q hQ (positionPhaseShift μ β Ψ)
  have h3 := coeFn_positionPhaseShift μ β Ψ
  have hmp := measurePreserving_shearSub μ (volume : Measure ℝ)
    (s := Q.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hQ)
  have h3_shift := hmp.quasiMeasurePreserving.ae_eq_comp h3
  filter_upwards [h1, h2, h3_shift] with p hp1 hp2 hp3
  simp only [Function.comp_apply] at hp3
  change (positionPhaseShift μ (-β) (cvOracle μ Q hQ (positionPhaseShift μ β Ψ))) p = _
  rw [hp1, hp2, hp3, ← mul_assoc, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

/-- Normalized flat momentum-$0$ approximating wavepacket
$\chi_L = \frac{1}{\sqrt{2L}} \mathbf{1}_{[-L, L]} \in L^2(\mathbb{R}; \mathbb{C})$ for $L > 0$. -/
noncomputable def flatWavepacket (L : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Icc (-L) L) measurableSet_Icc (by simp [Real.volume_Icc])
    (((Real.sqrt (2 * L))⁻¹ : ℝ) : ℂ)

/-- Normalization $\|\chi_L\|_{L^2(\mathbb{R})} = 1$ for $L > 0$. -/
theorem norm_flatWavepacket {L : ℝ} (hL : 0 < L) :
    ‖flatWavepacket L‖ = 1 := by
  have h2L : 0 < 2 * L := by linarith
  unfold flatWavepacket
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  have hvol : (volume : Measure ℝ).real (Set.Icc (-L) L) = 2 * L := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hvol]
  simp only [ENNReal.toReal_ofNat, Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_eq_rpow]
  rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr h2L))]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr h2L).ne'

/-- Exact unit-shift $L^2$-error of the flat momentum-$0$ wavepacket:
for $L \ge 1/2$, $\int_{\mathbb{R}} |\chi_L(y - 1) - \chi_L(y)|^2 \, dy = \frac{1}{L}$. -/
private theorem lintegral_flatWavepacket_shift_sub {L : ℝ} (hL : 1 / 2 ≤ L) :
    ∫⁻ y : ℝ, ‖flatWavepacket L (y - 1) - flatWavepacket L y‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (1 / L) := by
  have hLpos : 0 < L := by linarith
  have hshift : MeasurePreserving (fun y : ℝ ↦ y - 1) volume volume := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-1 : ℝ)
  have hshift_inv : MeasurePreserving (fun y : ℝ ↦ y + 1) volume volume :=
    measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
  let T : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hshift hshift_inv
      (Filter.Eventually.of_forall fun y ↦ by simp)
  have hT_ae : T (flatWavepacket L) =ᵐ[volume] fun y ↦ flatWavepacket L (y - 1) :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ) hshift hshift_inv
      (Filter.Eventually.of_forall fun y ↦ by simp) (flatWavepacket L)
  have hdiff_ae : (T (flatWavepacket L) - flatWavepacket L : Lp ℂ 2 volume) =ᵐ[volume]
      fun y ↦ flatWavepacket L (y - 1) - flatWavepacket L y := by
    filter_upwards [Lp.coeFn_sub (T (flatWavepacket L)) (flatWavepacket L), hT_ae] with y hy1 hy2
    rw [hy1, Pi.sub_apply, hy2]
  have hnorm_sq : ‖T (flatWavepacket L) - flatWavepacket L‖ ^ 2 = 1 / L := by
    have hnormT : ‖T (flatWavepacket L)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_flatWavepacket hLpos]
    have hnorm0 : ‖flatWavepacket L‖ = 1 := norm_flatWavepacket hLpos
    have hinner : RCLike.re ⟪T (flatWavepacket L), flatWavepacket L⟫_ℂ = 1 - 1 / (2 * L) := by
      rw [L2.inner_def]
      have hint := L2.integrable_inner (𝕜 := ℂ) (T (flatWavepacket L)) (flatWavepacket L)
      have hre : RCLike.re (∫ y, ⟪T (flatWavepacket L) y, flatWavepacket L y⟫_ℂ ∂volume) =
          ∫ y, RCLike.re ⟪T (flatWavepacket L) y, flatWavepacket L y⟫_ℂ ∂volume :=
        (integral_re hint).symm
      rw [hre]
      have hcoe := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
        (s := Set.Icc (-L) L) (hs := measurableSet_Icc) (hμs := by simp [Real.volume_Icc])
        (c := (((Real.sqrt (2 * L))⁻¹ : ℝ) : ℂ))
      have hcoe_shift := hshift.quasiMeasurePreserving.ae_eq_comp hcoe
      have hae_int : (fun y ↦ RCLike.re ⟪T (flatWavepacket L) y, flatWavepacket L y⟫_ℂ) =ᵐ[volume]
          (Set.Icc (1 - L) L).indicator (fun _ ↦ (2 * L)⁻¹) := by
        filter_upwards [hT_ae, hcoe, hcoe_shift] with y hyT hy0 hy1
        simp only [Function.comp_apply] at hy1
        rw [hyT, RCLike.inner_apply]
        change Complex.re (flatWavepacket L y * star (flatWavepacket L (y - 1))) = _
        change flatWavepacket L y = _ at hy0
        change flatWavepacket L (y - 1) = _ at hy1
        rw [hy0, hy1]
        by_cases hmem : y ∈ Set.Icc (1 - L) L
        · have hyA : y ∈ Set.Icc (-L) L := ⟨by linarith [hmem.1], hmem.2⟩
          have hyB : y - 1 ∈ Set.Icc (-L) L := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hyA, Set.indicator_of_mem hyB,
            Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
            ← mul_inv, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 2 * L)]
        · rw [Set.indicator_of_notMem hmem]
          by_cases hyA : y ∈ Set.Icc (-L) L
          · have hyB : y - 1 ∉ Set.Icc (-L) L := by
              intro hB
              exact hmem ⟨by linarith [hB.1], hyA.2⟩
            simp [Set.indicator_of_notMem hyB]
          · simp [Set.indicator_of_notMem hyA]
      rw [integral_congr_ae hae_int, integral_indicator measurableSet_Icc,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      have h2L : (2 * L : ℝ) ≠ 0 := by positivity
      field_simp [h2L]
      ring
    rw [norm_sub_sq (𝕜 := ℂ), hnormT, hnorm0, hinner]
    ring
  rw [← hnorm_sq, ← lintegral_enorm_sq_eq_ofReal_norm_sq (T (flatWavepacket L) - flatWavepacket L)]
  refine lintegral_congr_ae ?_
  filter_upwards [hdiff_ae] with y hy
  rw [hy]

/-- Rigorous $L^2$ wavepacket realization of Eq. (5) (`main.tex:220-230`):
for any state $\psi \in L^2(X, \mu; \mathbb{C})$ and flat wavepacket $\chi_L$ ($L \ge 1/2$),
$\|\tilde R_t(\beta)(\psi \otimes \chi_L) - (O_Q(\beta)\psi) \otimes \chi_L\|_{L^2}^2 =
\frac{1}{L} \|P_Q \psi\|_{L^2}^2$. -/
theorem tildeRt_wavepacket_error (μ : Measure X) [SFinite μ] (Q : Set X) (hQ : MeasurableSet Q)
    (β : ℝ) (ψ : Lp ℂ 2 μ) {L : ℝ} (hL : 1 / 2 ≤ L) :
    ‖tildeRt μ Q hQ β (tensorProdLp ψ (flatWavepacket L)) -
      tensorProdLp (phaseOracle μ Q hQ β ψ) (flatWavepacket L)‖ ^ 2 =
      (1 / L) * ‖indicatorProj μ Q hQ ψ‖ ^ 2 := by
  have hLpos : 0 < L := by linarith
  set lhs := tildeRt μ Q hQ β (tensorProdLp ψ (flatWavepacket L)) -
    tensorProdLp (phaseOracle μ Q hQ β ψ) (flatWavepacket L)
  have h1 := coeFn_tildeRt μ Q hQ β (tensorProdLp ψ (flatWavepacket L))
  have h2 := coeFn_tensorProdLp ψ (flatWavepacket L)
  have hmp := measurePreserving_shearSub μ (volume : Measure ℝ)
    (s := Q.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hQ)
  have h2_shift := hmp.quasiMeasurePreserving.ae_eq_comp h2
  have h3 := coeFn_tensorProdLp (phaseOracle μ Q hQ β ψ) (flatWavepacket L)
  have h4 := phaseOracle_coeFn μ Q hQ β ψ
  have h4_prod := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))
    |>.ae_eq_comp h4
  have h5 := Lp.coeFn_sub (tildeRt μ Q hQ β (tensorProdLp ψ (flatWavepacket L)))
    (tensorProdLp (phaseOracle μ Q hQ β ψ) (flatWavepacket L))
  have hae : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)),
      ‖lhs p‖ₑ ^ (2 : ℝ) =
        ‖indicatorProj μ Q hQ ψ p.1‖ₑ ^ (2 : ℝ) *
          ‖flatWavepacket L (p.2 - 1) - flatWavepacket L p.2‖ₑ ^ (2 : ℝ) := by
    have hind := indicatorProj_coeFn μ Q hQ ψ
    have hind_prod := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))
      |>.ae_eq_comp hind
    filter_upwards [h5, h1, h2_shift, h3, h4_prod, hind_prod] with p hp5 hp1 hp2 hp3 hp4 hpind
    simp only [Function.comp_apply] at hp2 hp4 hpind
    rw [hp5, Pi.sub_apply, hp1, hp2, hp3, hp4, hpind]
    by_cases hx : p.1 ∈ Q
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
        add_zero, mul_one, mul_assoc, ← mul_sub]
      rw [eNorm_mul, eNorm_mul, mul_comm Complex.I, show ‖Complex.exp ((β : ℂ) * Complex.I)‖ₑ = 1
        by rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one],
        one_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]
  have hmeas_y : AEMeasurable
      (fun y : ℝ ↦ ‖flatWavepacket L (y - 1) - flatWavepacket L y‖ₑ ^ (2 : ℝ)) volume := by
    have hshift : MeasurePreserving (fun y : ℝ ↦ y - 1) volume volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-1 : ℝ)
    exact ((Lp.aestronglyMeasurable (flatWavepacket L)).comp_quasiMeasurePreserving
      hshift.quasiMeasurePreserving |>.sub
      (Lp.aestronglyMeasurable (flatWavepacket L))).eNorm.pow_const (2 : ℝ)
  have hprod : ENNReal.ofReal (‖lhs‖ ^ 2) =
      ENNReal.ofReal ((1 / L) * ‖indicatorProj μ Q hQ ψ‖ ^ 2) := by
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq lhs, lintegral_congr_ae hae, lintegral_prod]
    · simp_rw [lintegral_const_mul'' _ hmeas_y]
      rw [lintegral_mul_const'' _
          ((Lp.aestronglyMeasurable (indicatorProj μ Q hQ ψ)).eNorm.pow_const (2 : ℝ)),
        lintegral_enorm_sq_eq_ofReal_norm_sq (indicatorProj μ Q hQ ψ),
        lintegral_flatWavepacket_shift_sub hL, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    · exact ((Lp.aestronglyMeasurable (indicatorProj μ Q hQ ψ)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).eNorm.pow_const (2 : ℝ) |>.mul
        (hmeas_y.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).mp hprod

/-- Convergence of the wavepacket circuit realization $\tilde R_t(\beta)(\psi \otimes \chi_L)$
to $(O_Q(\beta)\psi) \otimes \chi_L$ as $L \to \infty$ (`main.tex:220-230`, Eq. (5)). -/
theorem tildeRt_wavepacket_tendsto (μ : Measure X) [SFinite μ] (Q : Set X) (hQ : MeasurableSet Q)
    (β : ℝ) (ψ : Lp ℂ 2 μ) :
    Tendsto (fun L : ℝ ↦
      ‖tildeRt μ Q hQ β (tensorProdLp ψ (flatWavepacket L)) -
        tensorProdLp (phaseOracle μ Q hQ β ψ) (flatWavepacket L)‖ ^ 2)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun L : ℝ ↦ (1 / L) * ‖indicatorProj μ Q hQ ψ‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ ↦ 1 / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using h1.mul_const (‖indicatorProj μ Q hQ ψ‖ ^ 2)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 / 2 : ℝ)] with L hL
  exact (tildeRt_wavepacket_error μ Q hQ β ψ hL).symm

/-- Feature-extraction unitary $U_H \otimes I = e^{-i \sum_{j=1}^k g_j(\hat x) \otimes \hat p_j}
\otimes I$ acting on $L^2((X \times \mathbb{R}^k) \times \mathbb{R})$ (`main.tex:250`). -/
noncomputable def featureShift3 {k : ℕ} (μ : Measure X) [SFinite μ]
    (g : X → EuclideanSpace ℝ (Fin k)) (hg : Measurable g) :
    Lp ℂ 2 ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin k)))).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin k)))).prod (volume : Measure ℝ)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    ((measurePreserving_shearSub μ (volume : Measure (EuclideanSpace ℝ (Fin k))) hg).prod
      (MeasurePreserving.id volume))
    ((measurePreserving_shearAdd μ (volume : Measure (EuclideanSpace ℝ (Fin k))) hg).prod
      (MeasurePreserving.id volume))
    (Filter.Eventually.of_forall fun p ↦ by rcases p with ⟨⟨x, z⟩, y⟩; simp)

/-- Decision-criterion unitary $I \otimes U_C$ (`main.tex:251`) shifting the third register by $1$
whenever the feature register $z \in \mathbb{R}^k$ lies in $C$. -/
noncomputable def criterionShift3 {k : ℕ} (μ : Measure X) [SFinite μ]
    (C : Set (EuclideanSpace ℝ (Fin k))) (hC : MeasurableSet C) :
    Lp ℂ 2 ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin k)))).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin k)))).prod (volume : Measure ℝ)) :=
  shearShiftEquiv (μ.prod (volume : Measure (EuclideanSpace ℝ (Fin k)))) volume
    (s := fun p : X × EuclideanSpace ℝ (Fin k) ↦ C.indicator (fun _ ↦ (1 : ℝ)) p.2)
    ((measurable_const.indicator hC).comp measurable_snd)

/-- General internal oracle $O = U_H^\dagger U_C U_H$ (`main.tex:246-258`, Eqs. (6)–(7))
for any measurable $k$-dimensional feature map $g : X \to \mathbb{R}^k$ and measurable criterion
$C \subseteq \mathbb{R}^k$. -/
noncomputable def internalOracle {k : ℕ} (μ : Measure X) [SFinite μ]
    (g : X → EuclideanSpace ℝ (Fin k)) (hg : Measurable g)
    (C : Set (EuclideanSpace ℝ (Fin k))) (hC : MeasurableSet C) :
    Lp ℂ 2 ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin k)))).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin k)))).prod (volume : Measure ℝ)) :=
  (featureShift3 μ g hg).trans ((criterionShift3 μ C hC).trans (featureShift3 μ g hg).symm)

/-- Exact action of the internal oracle $O = U_H^\dagger U_C U_H$ (`main.tex:257`, Eq. (7)):
$(O\Psi)((x, z), y) = \Psi((x, z), y - \mathbf{1}_C(z + g(x)))$. On states localized at $z = 0$ in
the second register, $z + g(x) = g(x) \in C \iff x \in g^{-1}(C)$, yielding
$O|x\rangle|0\rangle|y\rangle = |x\rangle|0\rangle|y + f(x)\rangle$. -/
theorem coeFn_internalOracle {k : ℕ} (μ : Measure X) [SFinite μ]
    (g : X → EuclideanSpace ℝ (Fin k)) (hg : Measurable g)
    (C : Set (EuclideanSpace ℝ (Fin k))) (hC : MeasurableSet C)
    (Ψ : Lp ℂ 2
      ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin k)))).prod (volume : Measure ℝ))) :
    internalOracle μ g hg C hC Ψ =ᵐ[(μ.prod volume).prod volume]
      fun p ↦ Ψ (p.1, p.2 - C.indicator (fun _ ↦ (1 : ℝ)) (p.1.2 + g p.1.1)) := by
  have hmp_fwd := (measurePreserving_shearSub μ (volume : Measure (EuclideanSpace ℝ (Fin k)))
    hg).prod (MeasurePreserving.id (volume : Measure ℝ))
  have hmp_inv := (measurePreserving_shearAdd μ (volume : Measure (EuclideanSpace ℝ (Fin k)))
    hg).prod (MeasurePreserving.id (volume : Measure ℝ))
  have hmp_C := measurePreserving_shearSub
    (μ.prod (volume : Measure (EuclideanSpace ℝ (Fin k)))) (volume : Measure ℝ)
    (s := fun q : X × EuclideanSpace ℝ (Fin k) ↦ C.indicator (fun _ ↦ (1 : ℝ)) q.2)
    ((measurable_const.indicator hC).comp measurable_snd)
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm (𝕜 := ℂ) hmp_fwd hmp_inv
    (Filter.Eventually.of_forall fun p ↦ by rcases p with ⟨⟨x, z⟩, y⟩; simp)
    (criterionShift3 μ C hC (featureShift3 μ g hg Ψ))
  have h2 := coeFn_shearShiftEquiv (μ.prod volume) volume
    (s := fun q : X × EuclideanSpace ℝ (Fin k) ↦ C.indicator (fun _ ↦ (1 : ℝ)) q.2)
    ((measurable_const.indicator hC).comp measurable_snd) (featureShift3 μ g hg Ψ)
  have h3 := Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ) hmp_fwd hmp_inv
    (Filter.Eventually.of_forall fun p ↦ by rcases p with ⟨⟨x, z⟩, y⟩; simp) Ψ
  have h2_comp := hmp_inv.quasiMeasurePreserving.ae_eq_comp h2
  have h3_comp := (hmp_C.comp hmp_inv).quasiMeasurePreserving.ae_eq_comp h3
  filter_upwards [h1, h2_comp, h3_comp] with p hp1 hp2 hp3
  change (featureShift3 μ g hg).symm (criterionShift3 μ C hC (featureShift3 μ g hg Ψ)) p = _
  dsimp only [featureShift3, criterionShift3] at hp1 hp2 hp3 ⊢
  simp only [Function.comp_apply, Prod.map_apply, id_eq] at hp1 hp2 hp3 ⊢
  rw [hp1, hp2, hp3]
  simp

end CircuitImplementation

section OptimizationAndRosenbrock

/-- Gradient-based optimization target region $Q_\varepsilon = \{x \in A \mid \|\nabla h(x)\|_\infty
\le \varepsilon\}$ (`main.tex:330-337`). -/
def gradTarget {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ A | ∀ i : Fin d, |fderiv ℝ h x (EuclideanSpace.single i 1)| ≤ ε}

/-- Gradient-oracle construction (`main.tex:339-350`, Eq. (8)) instantiating `internalOracle`
with the coordinate gradient feature map $g(x)_j = \partial_j h(x)$ and the $\ell_\infty$ criterion
box $C_\varepsilon = \{z \mid \forall j, |z_j| \le \varepsilon\}$. -/
noncomputable def gradOracle {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (hgrad_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun i : Fin d ↦ fderiv ℝ h x (EuclideanSpace.single i 1))))
    (ε : ℝ) :
    Lp ℂ 2 ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod (volume : Measure ℝ)) :=
  internalOracle μ
    (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ fderiv ℝ h x (EuclideanSpace.single i 1)))
    hgrad_meas
    {z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |z.ofLp i| ≤ ε}
    (by
      have hset : {z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |z.ofLp i| ≤ ε} =
          ⋂ i : Fin d, {z : EuclideanSpace ℝ (Fin d) | |z.ofLp i| ≤ ε} := by
        ext z; simp
      rw [hset]
      refine MeasurableSet.iInter fun i ↦ ?_
      exact isClosed_le ((EuclideanSpace.proj i).continuous.abs) continuous_const |>.measurableSet)

/-- Rosenbrock objective function $h(x_1, x_2) = (1 - x_1)^2 + 100(x_2 - x_1^2)^2$
(`main.tex:355`, Table 1). -/
def rosenbrock (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - x.ofLp 0) ^ 2 + 100 * (x.ofLp 1 - x.ofLp 0 ^ 2) ^ 2

/-- Closed-disk constrained search domain $A = \{(x_1, x_2) \mid x_1^2 + x_2^2 \le 2\}$
(`main.tex:356, 359`). -/
noncomputable def rosenbrockDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 (Real.sqrt 2)

/-- Membership in `rosenbrockDomain` is equivalent to $x_1^2 + x_2^2 \le 2$. -/
theorem mem_rosenbrockDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rosenbrockDomain ↔ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ 2 := by
  rw [rosenbrockDomain, Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  constructor
  · intro h
    have hsq := mul_self_le_mul_self (norm_nonneg x) h
    rw [← sq, hnorm_sq, Real.mul_self_sqrt (by norm_num)] at hsq
    exact hsq
  · intro h
    rw [← Real.sqrt_sq (norm_nonneg x), hnorm_sq]
    exact Real.sqrt_le_sqrt h

/-- Exact area $\mathrm{vol}(A) = 2\pi$ of the Rosenbrock search disk, confirming the
$\frac{1}{\sqrt{2\pi}}$ normalization of $|\varphi\rangle$ (`main.tex:359`). -/
theorem volume_rosenbrockDomain :
    volume rosenbrockDomain = ENNReal.ofReal (2 * Real.pi) := by
  rw [rosenbrockDomain, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]

/-- Nonnegativity of the Rosenbrock function: $h(x) \ge 0$ everywhere. -/
theorem rosenbrock_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rosenbrock x := by
  unfold rosenbrock
  positivity

/-- Unique global minimizer of the Rosenbrock function at $(1, 1)$. -/
theorem rosenbrock_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock x = 0 ↔ x.ofLp 0 = 1 ∧ x.ofLp 1 = 1 := by
  unfold rosenbrock
  constructor
  · intro h
    have h1 : (1 - x.ofLp 0) ^ 2 = 0 := by nlinarith [sq_nonneg (x.ofLp 1 - x.ofLp 0 ^ 2)]
    have h2 : (x.ofLp 1 - x.ofLp 0 ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - x.ofLp 0)]
    have hx0 : x.ofLp 0 = 1 := by nlinarith
    have hx1 : x.ofLp 1 = 1 := by nlinarith
    exact ⟨hx0, hx1⟩
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    norm_num

/-- Explicit gradient components of the Rosenbrock function (`main.tex:355, 359`). -/
def rosenbrockGrad (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ
  | 0 => -2 * (1 - x.ofLp 0) - 400 * x.ofLp 0 * (x.ofLp 1 - x.ofLp 0 ^ 2)
  | 1 => 200 * (x.ofLp 1 - x.ofLp 0 ^ 2)

/-- Exact Fréchet derivative of `rosenbrock` at any point $x \in \mathbb{R}^2$. -/
theorem hasFDerivAt_rosenbrock (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt rosenbrock
      (rosenbrockGrad x 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        rosenbrockGrad x 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) p1 x := p1.hasFDerivAt
  have h1 := ((hasFDerivAt_const (1 : ℝ) x).sub hp0).pow 2
  have hsq0 := hp0.pow 2
  have hdiff := hp1.sub hsq0
  have h2 := (hdiff.pow 2).const_mul 100
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp [rosenbrockGrad, p0, p1]
  ring

/-- Partial derivatives of `rosenbrock` along standard basis vectors equal `rosenbrockGrad`. -/
theorem fderiv_rosenbrock_single (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fderiv ℝ rosenbrock x (EuclideanSpace.single i 1) = rosenbrockGrad x i := by
  rw [(hasFDerivAt_rosenbrock x).fderiv]
  fin_cases i <;> simp [EuclideanSpace.proj]

/-- Target stationary region $Q = \{x \in A \mid |\partial_j h(x)| \le 0.1\}$ for the Rosenbrock
benchmark (`main.tex:359`). -/
noncomputable def rosenbrockTarget : Set (EuclideanSpace ℝ (Fin 2)) :=
  gradTarget rosenbrockDomain rosenbrock (1 / 10)

/-- The Rosenbrock target region $Q$ is measurable. -/
theorem measurableSet_rosenbrockTarget : MeasurableSet rosenbrockTarget := by
  have hEq : rosenbrockTarget =
      rosenbrockDomain ∩
        {x | |rosenbrockGrad x 0| ≤ 1 / 10} ∩
        {x | |rosenbrockGrad x 1| ≤ 1 / 10} := by
    ext x
    simp only [rosenbrockTarget, gradTarget, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Fin.forall_fin_two, fderiv_rosenbrock_single]
    tauto
  rw [hEq]
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |rosenbrockGrad x 0| := by
    unfold rosenbrockGrad
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (((continuous_const.mul (continuous_const.sub h0)).sub
      ((continuous_const.mul h0).mul (h1.sub (h0.pow 2))))).abs
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |rosenbrockGrad x 1| := by
    unfold rosenbrockGrad
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (continuous_const.mul (h1.sub (h0.pow 2))).abs
  exact (Metric.isClosed_closedBall.measurableSet.inter
    (isClosed_le hc0 continuous_const).measurableSet).inter
    (isClosed_le hc1 continuous_const).measurableSet

/-- Strictly positive Lebesgue measure of the Rosenbrock target region $Q \subseteq A$, ensuring
$0 < \lambda = \mathrm{vol}(Q) / (2\pi)$ so fixed-point search applies (`main.tex:359`). -/
theorem volume_rosenbrockTarget_pos : 0 < volume rosenbrockTarget := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball 0 (Real.sqrt 2) ∩
      {x | |rosenbrockGrad x 0| < 1 / 10} ∩
      {x | |rosenbrockGrad x 1| < 1 / 10}
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |rosenbrockGrad x 0| := by
    unfold rosenbrockGrad
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (((continuous_const.mul (continuous_const.sub h0)).sub
      ((continuous_const.mul h0).mul (h1.sub (h0.pow 2))))).abs
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |rosenbrockGrad x 1| := by
    unfold rosenbrockGrad
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (continuous_const.mul (h1.sub (h0.pow 2))).abs
  have hU_open : IsOpen U :=
    (Metric.isOpen_ball.inter (isOpen_lt hc0 continuous_const)).inter
      (isOpen_lt hc1 continuous_const)
  have hU_sub : U ⊆ rosenbrockTarget := by
    intro x hx
    refine ⟨Metric.ball_subset_closedBall hx.1.1, ?_⟩
    intro i
    rw [fderiv_rosenbrock_single]
    fin_cases i
    · exact hx.1.2.le
    · exact hx.2.le
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![999 / 1000, 998 / 1000]
  have hc_mem : c ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, ← Real.sqrt_sq (norm_nonneg c)]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [c, Real.norm_eq_abs]
    · norm_num [rosenbrockGrad, c]
    · norm_num [rosenbrockGrad, c]
  exact lt_of_lt_of_le (hU_open.measure_pos volume ⟨c, hc_mem⟩) (measure_mono hU_sub)

end OptimizationAndRosenbrock

section DepolarizingChannel

/-- Single-qubit depolarizing channel $\epsilon(\rho) = (1 - \eta)\rho + \frac{\eta}{2} I$ on the
2D search subspace $\mathcal{T}$ (`main.tex:367`, Eq. (11) `eqn:depolar`). -/
noncomputable def depolarizingChannel (η : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - η : ℝ) : ℂ) • ρ + ((η / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The depolarizing channel preserves `Cslib.Quantum.IsDensityMatrix` for all $\eta \in [0, 1]$
(`main.tex:367-369`). -/
theorem isDensityMatrix_depolarizingChannel {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolarizingChannel η ρ) := by
  refine ⟨?_, ?_⟩
  · unfold depolarizingChannel
    have h1 : (((1 - η : ℝ) : ℂ) • ρ).PosSemidef :=
      hρ.posSemidef.smul (Complex.zero_le_real.mpr (by linarith))
    have h2 : (((η / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
      (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)).smul (Complex.zero_le_real.mpr (by linarith))
    exact h1.add h2
  · simp [depolarizingChannel, hρ.trace_eq_one, Matrix.trace_one]

/-- Unitary covariance of the depolarizing channel:
$\epsilon(U \rho U^\dagger) = U \epsilon(\rho) U^\dagger$ for any $U \in U(2)$. -/
theorem depolarizingChannel_conj_unitary (η : ℝ) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel η (U * ρ * Uᴴ) = U * depolarizingChannel η ρ * Uᴴ := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  simp only [depolarizingChannel, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hUU]

/-- State of the 2D search subspace after $q$ noisy iterations, applying unitary $U_k$ followed
by the depolarizing channel $\epsilon_\eta$ at each step (`main.tex:364-370`). -/
noncomputable def noisySearchState (η : ℝ) (Us : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ρ₀
  | k + 1 => depolarizingChannel η (Us k * noisySearchState η Us ρ₀ k * (Us k)ᴴ)

/-- Exact closed form of the density matrix after $q$ noisy unitary iterations (`main.tex:367`):
$\rho_q = (1 - \eta)^q U^{(q)} \rho_0 (U^{(q)})^\dagger + \frac{1 - (1 - \eta)^q}{2} I$. -/
theorem noisySearchState_eq (η : ℝ) (Us : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hUs : ∀ k, Us k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (q : ℕ) :
    let Uprod : Matrix (Fin 2) (Fin 2) ℂ := matProdRight Us q
    noisySearchState η Us ρ₀ q =
      (((1 - η) ^ q : ℝ) : ℂ) • (Uprod * ρ₀ * Uprodᴴ) +
        (((1 - (1 - η) ^ q) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction q with
  | zero =>
    simp [noisySearchState, matProdRight_zero]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [noisySearchState, ih, matProdRight_succ, Matrix.conjTranspose_mul]
    have hUk : Us k * (Us k)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hUs k)
    simp only [depolarizingChannel, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hUk, smul_add, smul_smul, Matrix.mul_assoc]
    rw [add_assoc, ← add_smul]
    congr 1
    · congr 1
      push_cast
      rw [pow_succ']
    · congr 1
      push_cast
      rw [pow_succ']
      ring

/-- Exact noisy target success probability after $q$ iterations (`main.tex:367-370`):
$\mathrm{Re}\langle t | \rho_q | t \rangle = (1 - \eta)^q p_{\mathrm{ideal}}(q) +
\frac{1 - (1 - \eta)^q}{2}$. -/
theorem noisySearch_successProb (η : ℝ) (Us : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hUs : ∀ k, Us k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (q : ℕ) :
    let Uprod : Matrix (Fin 2) (Fin 2) ℂ := matProdRight Us q
    (noisySearchState η Us ρ₀ q 1 1).re =
      (1 - η) ^ q * ((Uprod * ρ₀ * Uprodᴴ) 1 1).re + (1 - (1 - η) ^ q) / 2 := by
  intro Uprod
  have h := congrFun (congrFun (noisySearchState_eq η Us hUs ρ₀ q) 1) 1
  rw [h]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- For any positive depolarizing rate $\eta \in (0, 1]$, the noisy state approaches the maximally
mixed state $\frac{1}{2} I$ and the target probability converges to $1/2$ as $q \to \infty$
(`main.tex:369-370`). -/
theorem noisySearch_successProb_tendsto_half {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (Us : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (hUs : ∀ k, Us k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {ψ₀ : EuclideanSpace ℂ (Fin 2)} (hψ₀ : ‖ψ₀‖ = 1) :
    Tendsto (fun q ↦ (noisySearchState η Us (pureState ψ₀) q 1 1).re) atTop (𝓝 (1 / 2)) := by
  have hpow : Tendsto (fun q : ℕ ↦ (1 - η) ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hUprod_all : ∀ m : ℕ, matProdRight Us m ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    intro m
    induction m with
    | zero =>
      rw [matProdRight_zero]
      exact OneMemClass.one_mem (Matrix.unitaryGroup (Fin 2) ℂ)
    | succ k ihk =>
      rw [matProdRight_succ]
      exact Submonoid.mul_mem _ (hUs k) ihk
  have hbound : ∀ q : ℕ,
      |(noisySearchState η Us (pureState ψ₀) q 1 1).re - 1 / 2| ≤ (1 - η) ^ q := by
    intro q
    rw [noisySearch_successProb η Us hUs (pureState ψ₀) q]
    set Uprod : Matrix (Fin 2) (Fin 2) ℂ := matProdRight Us q
    have hUprod : Uprod ∈ Matrix.unitaryGroup (Fin 2) ℂ := hUprod_all q
    have hdm : IsDensityMatrix (Uprod * pureState ψ₀ * Uprodᴴ) :=
      (isDensityMatrix_pureState hψ₀).conj_unitary hUprod
    have hp0 : 0 ≤ ((Uprod * pureState ψ₀ * Uprodᴴ) 1 1).re := by
      have hpsd := hdm.posSemidef.diag_nonneg (i := 1)
      exact (RCLike.nonneg_iff.mp hpsd).1
    have hp1 : ((Uprod * pureState ψ₀ * Uprodᴴ) 1 1).re ≤ 1 := by
      have h0 : 0 ≤ ((Uprod * pureState ψ₀ * Uprodᴴ) 0 0).re :=
        (RCLike.nonneg_iff.mp (hdm.posSemidef.diag_nonneg (i := 0))).1
      have htr : ((Uprod * pureState ψ₀ * Uprodᴴ) 0 0).re +
          ((Uprod * pureState ψ₀ * Uprodᴴ) 1 1).re = 1 := by
        have ht := congrArg Complex.re hdm.trace_eq_one
        simpa [Matrix.trace, Fin.sum_univ_two] using ht
      linarith
    have hdiff : (1 - η) ^ q * ((Uprod * pureState ψ₀ * Uprodᴴ) 1 1).re +
        (1 - (1 - η) ^ q) / 2 - 1 / 2 =
        (1 - η) ^ q * (((Uprod * pureState ψ₀ * Uprodᴴ) 1 1).re - 1 / 2) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) q)]
    have habs : |((Uprod * pureState ψ₀ * Uprodᴴ) 1 1).re - 1 / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - η) q]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  refine ⟨N, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := hbound q
  have h2 := hN q hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) q)] at h2
  linarith

end DepolarizingChannel

section SpectralProblemsAndCubicPhase

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Spectral target subset $\{\alpha \in \Omega \mid E(\alpha) \in [a, b]\}$ in the spectral
representation of a self-adjoint operator $\hat B$ (`main.tex:382, 407-415`). -/
def spectralTarget (E : Ω → ℝ) (a b : ℝ) : Set Ω :=
  E ⁻¹' Set.Icc a b

omit [MeasurableSpace Ω] in
/-- Membership characterization for `spectralTarget`. -/
theorem mem_spectralTarget_iff {E : Ω → ℝ} {a b : ℝ} {ω : Ω} :
    ω ∈ spectralTarget E a b ↔ E ω ∈ Set.Icc a b := by
  rfl

/-- Measurability of `spectralTarget` for any measurable eigenvalue function $E$. -/
theorem measurableSet_spectralTarget {E : Ω → ℝ} (hE : Measurable E) (a b : ℝ) :
    MeasurableSet (spectralTarget E a b) :=
  hE measurableSet_Icc

/-- Spectral quantum oracle
$O_{[a, b]} = (e^{i\hat B \otimes \hat p} \otimes I)(I \otimes U_{[a, b]})
(e^{-i\hat B \otimes \hat p} \otimes I)$ on
$L^2((\Omega \times \mathbb{R}) \times \mathbb{R})$ (`main.tex:402`, Eq. (14)). -/
noncomputable def spectralOracle (μ : Measure Ω) [SFinite μ]
    (E : Ω → ℝ) (hE : Measurable E) (a b : ℝ) :
    Lp ℂ 2 ((μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) :=
  let U_B : Lp ℂ 2 ((μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ
      ((measurePreserving_shearSub μ volume hE).prod (MeasurePreserving.id volume))
      ((measurePreserving_shearAdd μ volume hE).prod (MeasurePreserving.id volume))
      (Filter.Eventually.of_forall fun p ↦ by rcases p with ⟨⟨x, z⟩, y⟩; simp)
  let U_ab : Lp ℂ 2 ((μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) :=
    shearShiftEquiv (μ.prod volume) volume
      (s := fun q : Ω × ℝ ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) q.2)
      ((measurable_const.indicator measurableSet_Icc).comp measurable_snd)
  U_B.trans (U_ab.trans U_B.symm)

/-- Exact action of the spectral oracle $O_{[a,b]}$ (`main.tex:406-409`, Eq. (15)):
$(O_{[a,b]}\Psi)((\alpha, z), y) = \Psi((\alpha, z), y - \mathbf{1}_{[a,b]}(z + E(\alpha)))$. -/
theorem coeFn_spectralOracle (μ : Measure Ω) [SFinite μ]
    (E : Ω → ℝ) (hE : Measurable E) (a b : ℝ)
    (Ψ : Lp ℂ 2 ((μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ))) :
    spectralOracle μ E hE a b Ψ =ᵐ[(μ.prod volume).prod volume]
      fun p ↦ Ψ (p.1, p.2 - (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (p.1.2 + E p.1.1)) := by
  have hmp_fwd := (measurePreserving_shearSub μ (volume : Measure ℝ) hE).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  have hmp_inv := (measurePreserving_shearAdd μ (volume : Measure ℝ) hE).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  have hmp_C := measurePreserving_shearSub (μ.prod (volume : Measure ℝ)) (volume : Measure ℝ)
    (s := fun q : Ω × ℝ ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) q.2)
    ((measurable_const.indicator measurableSet_Icc).comp measurable_snd)
  let U_B : Lp ℂ 2 ((μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hmp_fwd hmp_inv
      (Filter.Eventually.of_forall fun p ↦ by rcases p with ⟨⟨x, z⟩, y⟩; simp)
  let U_ab := shearShiftEquiv (μ.prod (volume : Measure ℝ)) (volume : Measure ℝ)
    (s := fun q : Ω × ℝ ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) q.2)
    ((measurable_const.indicator measurableSet_Icc).comp measurable_snd)
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm (𝕜 := ℂ) hmp_fwd hmp_inv
    (Filter.Eventually.of_forall fun p ↦ by rcases p with ⟨⟨x, z⟩, y⟩; simp) (U_ab (U_B Ψ))
  have h2 := coeFn_shearShiftEquiv (μ.prod (volume : Measure ℝ)) (volume : Measure ℝ)
    (s := fun q : Ω × ℝ ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) q.2)
    ((measurable_const.indicator measurableSet_Icc).comp measurable_snd) (U_B Ψ)
  have h3 := Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ) hmp_fwd hmp_inv
    (Filter.Eventually.of_forall fun p ↦ by rcases p with ⟨⟨x, z⟩, y⟩; simp) Ψ
  have h2_comp := hmp_inv.quasiMeasurePreserving.ae_eq_comp h2
  have h3_comp := (hmp_C.comp hmp_inv).quasiMeasurePreserving.ae_eq_comp h3
  filter_upwards [h1, h2_comp, h3_comp] with p hp1 hp2 hp3
  change (U_B.symm (U_ab (U_B Ψ))) p = _
  simp only [Function.comp_apply, Prod.map_apply, id_eq] at hp1 hp2 hp3 ⊢
  rw [hp1, hp2, hp3]
  simp

/-- Continuous-spectrum fixed-point search guarantee (`main.tex:411-416`, Eq. (16)):
for any measurable spectral function $E : \Omega \to \mathbb{R}$ and normalized input state
$|\varphi\rangle \in L^2(\Omega, \mu; \mathbb{C})$ with overlap
$\lambda = \int_{E^{-1}([a,b])} |\varphi(\alpha)|^2 \, d\mu \in (0, 1)$, $q$ iterations of the
fixed-point search algorithm prepare the normalized target eigenstate superposition
$|t\rangle = \frac{1}{\sqrt{\lambda}} \mathbf{1}_{E^{-1}([a,b])} \varphi$ with fidelity
$\ge 1 - \delta$ whenever $q \ge \frac{1}{2}(\frac{\ln(2/\sqrt{\delta})}{\sqrt{\lambda}} - 1)$. -/
theorem spectralSearch_query_complexity {μ : Measure Ω} {E : Ω → ℝ} (hE : Measurable E)
    (a b : ℝ) {φ : Lp ℂ 2 μ} (hφ : ‖φ‖ = 1)
    (hlam0 : 0 < targetOverlap (spectralTarget E a b) (measurableSet_spectralTarget hE a b) φ)
    (hlam1 : targetOverlap (spectralTarget E a b) (measurableSet_spectralTarget hE a b) φ < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {q : ℕ}
    (hq : (Real.log (2 / Real.sqrt δ) /
      Real.sqrt (targetOverlap (spectralTarget E a b) (measurableSet_spectralTarget hE a b) φ)
        - 1) / 2 ≤ (q : ℝ)) :
    let hQ := measurableSet_spectralTarget hE a b
    let α : ℕ → ℝ := fun j ↦ ylcAlpha q δ (j + 1)
    let β : ℕ → ℝ := fun j ↦ ylcBeta q δ (j + 1)
    1 - δ ≤ ‖⟪targetState (spectralTarget E a b) hQ φ,
      groverSeq hφ (norm_targetState hQ hlam0) α β q φ⟫_ℂ‖ ^ 2 :=
  fixedPointSearch_csp_query_complexity (measurableSet_spectralTarget hE a b) hφ hlam0 hlam1
    hδ0 hδ1 hq

/-- Discrete-spectrum specialization (`main.tex:417`): on a discrete eigenbasis `(ι, Measure.count)`
with eigenvalues $E : \iota \to \mathbb{R}$, fixed-point search amplifies the eigenstate
superposition supported on $\{i \mid E(i) \in [a, b]\}$ with optimal query complexity. -/
theorem spectralSearch_discrete {ι : Type*} [MeasurableSpace ι]
    (E : ι → ℝ) (hE : Measurable E) (a b : ℝ) {φ : Lp ℂ 2 (Measure.count : Measure ι)}
    (hφ : ‖φ‖ = 1)
    (hlam0 : 0 < targetOverlap (spectralTarget E a b) (measurableSet_spectralTarget hE a b) φ)
    (hlam1 : targetOverlap (spectralTarget E a b) (measurableSet_spectralTarget hE a b) φ < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {q : ℕ}
    (hq : (Real.log (2 / Real.sqrt δ) /
      Real.sqrt (targetOverlap (spectralTarget E a b) (measurableSet_spectralTarget hE a b) φ)
        - 1) / 2 ≤ (q : ℝ)) :
    let hQ := measurableSet_spectralTarget hE a b
    let α : ℕ → ℝ := fun j ↦ ylcAlpha q δ (j + 1)
    let β : ℕ → ℝ := fun j ↦ ylcBeta q δ (j + 1)
    1 - δ ≤ ‖⟪targetState (spectralTarget E a b) hQ φ,
      groverSeq hφ (norm_targetState hQ hlam0) α β q φ⟫_ℂ‖ ^ 2 :=
  spectralSearch_query_complexity hE a b hφ hlam0 hlam1 hδ0 hδ1 hq

/-- Differential-operator conjugation identity underlying Eq. (12) (`main.tex:390-394`):
for any differentiable wavefunction $\psi : \mathbb{R} \to \mathbb{C}$,
$e^{-i\theta_2 x^3}\big(-i \frac{d}{dx}\big)\big(e^{i\theta_2 x^3}\psi(x)\big) =
-i\psi'(x) + 3\theta_2 x^2 \psi(x)$, realizing
$e^{-i\theta_2 \hat x^3} \hat p e^{i\theta_2 \hat x^3} = \hat p + 3\theta_2 \hat x^2$. -/
theorem cubicPhase_conjugation_deriv (θ₂ : ℝ) {ψ : ℝ → ℂ} {ψ' : ℂ} {x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) :
    Complex.exp (-(Complex.I * ((θ₂ * x ^ 3 : ℝ) : ℂ))) *
      (-Complex.I * deriv (fun s : ℝ ↦ Complex.exp (Complex.I * ((θ₂ * s ^ 3 : ℝ) : ℂ)) * ψ s) x) =
      -Complex.I * ψ' + ((3 * θ₂ * x ^ 2 : ℝ) : ℂ) * ψ x := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ Complex.I * ((θ₂ * s ^ 3 : ℝ) : ℂ))
      (Complex.I * ((3 * θ₂ * x ^ 2 : ℝ) : ℂ)) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ θ₂ * s ^ 3) (θ₂ * (3 * x ^ 2)) x := by
      have hp := hasDerivAt_pow 3 x
      simpa using hp.const_mul θ₂
    have h2 : HasDerivAt (fun s : ℝ ↦ ((θ₂ * s ^ 3 : ℝ) : ℂ))
        (((θ₂ * (3 * x ^ 2) : ℝ) : ℂ)) x := h1.ofReal_comp
    have h3 := h2.const_mul Complex.I
    refine h3.congr_deriv ?_
    push_cast
    ring
  have hprod : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (Complex.I * ((θ₂ * s ^ 3 : ℝ) : ℂ)) * ψ s)
      (Complex.exp (Complex.I * ((θ₂ * x ^ 3 : ℝ) : ℂ)) *
          (Complex.I * ((3 * θ₂ * x ^ 2 : ℝ) : ℂ)) * ψ x +
        Complex.exp (Complex.I * ((θ₂ * x ^ 3 : ℝ) : ℂ)) * ψ') x :=
    hpoly.cexp.mul hψ
  rw [hprod.deriv]
  have hexp : Complex.exp (-(Complex.I * ((θ₂ * x ^ 3 : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((θ₂ * x ^ 3 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    Complex.exp (-(Complex.I * ((θ₂ * x ^ 3 : ℝ) : ℂ))) *
        (-Complex.I *
          (Complex.exp (Complex.I * ((θ₂ * x ^ 3 : ℝ) : ℂ)) *
            (Complex.I * ((3 * θ₂ * x ^ 2 : ℝ) : ℂ)) * ψ x +
          Complex.exp (Complex.I * ((θ₂ * x ^ 3 : ℝ) : ℂ)) * ψ'))
        = (Complex.exp (-(Complex.I * ((θ₂ * x ^ 3 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((θ₂ * x ^ 3 : ℝ) : ℂ))) *
          ((-Complex.I * Complex.I) * ((3 * θ₂ * x ^ 2 : ℝ) : ℂ) * ψ x + (-Complex.I) * ψ') := by
      ring
    _ = -Complex.I * ψ' + ((3 * θ₂ * x ^ 2 : ℝ) : ℂ) * ψ x := by
      rw [hexp, one_mul, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      ring

/-- Cubic phase unitary $e^{-i\theta_2 \hat x^3}$ on $L^2(\mathbb{R}^2)$ in the
$(x_1, p_2)$-representation (`main.tex:392`). -/
noncomputable def cubicPhaseUnitary (θ₂ : ℝ) :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  phaseMulEquiv ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (θ := fun p : ℝ × ℝ ↦ -(θ₂ * p.1 ^ 3))
    (measurable_const.mul (measurable_fst.pow_const 3)).neg

private theorem measurePreserving_ppShear (s : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - s * p.2, p.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h1 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have h2 := measurePreserving_shearSub (volume : Measure ℝ) (volume : Measure ℝ)
    (s := fun y : ℝ ↦ s * y) (measurable_const.mul measurable_id)
  simpa [Function.comp_def] using (h1.comp h2).comp h1

private theorem measurePreserving_ppShearAdd (s : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + s * p.2, p.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  simpa [neg_mul, sub_neg_eq_add] using measurePreserving_ppShear (-s)

/-- Two-mode coupling unitary $e^{-i t \hat p_1 \otimes \hat p_2}$ in the
$(x_1, p_2)$-representation: $(x_1, p_2) \mapsto (x_1 - t p_2, p_2)$ (`main.tex:392`). -/
noncomputable def ppCouplingUnitary (t : ℝ) :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_ppShear t)
    (measurePreserving_ppShearAdd t) (Filter.Eventually.of_forall fun p ↦ by simp)

/-- Conjugated 1-parameter unitary group
$U(t) = e^{-i\theta_2 \hat x^3} e^{-i t \theta_1 \hat p_1 \otimes \hat p_2} e^{i\theta_2 \hat x^3}$
implementing $e^{-i t \theta_1 (\hat p_1 + 3\theta_2 \hat x^2) \otimes \hat p_2}$
(`main.tex:390-394`, Eq. (12)). -/
noncomputable def cubicBGroup (θ₁ θ₂ t : ℝ) :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (cubicPhaseUnitary θ₂).symm.trans ((ppCouplingUnitary (θ₁ * t)).trans (cubicPhaseUnitary θ₂))

/-- Almost-everywhere action of `cubicBGroup θ₁ θ₂ t` on $L^2(\mathbb{R}^2)$:
$(U(t)\Psi)(x, p_2) = e^{i\theta_2((x - \theta_1 t p_2)^3 - x^3)} \Psi(x - \theta_1 t p_2, p_2)$. -/
theorem coeFn_cubicBGroup (θ₁ θ₂ t : ℝ)
    (Ψ : Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    cubicBGroup θ₁ θ₂ t Ψ =ᵐ[volume.prod volume]
      fun p ↦ Complex.exp (Complex.I * ((θ₂ * ((p.1 - θ₁ * t * p.2) ^ 3 - p.1 ^ 3) : ℝ) : ℂ)) *
        Ψ (p.1 - θ₁ * t * p.2, p.2) := by
  have h1 := coeFn_phaseMulEquiv ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (θ := fun p : ℝ × ℝ ↦ -(θ₂ * p.1 ^ 3))
    (measurable_const.mul (measurable_fst.pow_const 3)).neg
    (ppCouplingUnitary (θ₁ * t) ((cubicPhaseUnitary θ₂).symm Ψ))
  have h2 := Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ) (measurePreserving_ppShear (θ₁ * t))
    (measurePreserving_ppShearAdd (θ₁ * t)) (Filter.Eventually.of_forall fun p ↦ by simp)
    ((cubicPhaseUnitary θ₂).symm Ψ)
  have h3 := coeFn_phaseMulEquiv_symm ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (θ := fun p : ℝ × ℝ ↦ -(θ₂ * p.1 ^ 3))
    (measurable_const.mul (measurable_fst.pow_const 3)).neg Ψ
  have h3_shift := (measurePreserving_ppShear (θ₁ * t)).quasiMeasurePreserving.ae_eq_comp h3
  filter_upwards [h1, h2, h3_shift] with p hp1 hp2 hp3
  simp only [Function.comp_apply] at hp2 hp3
  change (cubicPhaseUnitary θ₂ (ppCouplingUnitary (θ₁ * t) ((cubicPhaseUnitary θ₂).symm Ψ))) p = _
  dsimp only [cubicPhaseUnitary, ppCouplingUnitary] at hp1 hp2 ⊢
  rw [hp1, hp2, hp3, ← mul_assoc, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

/-- Group identity $U(0) = I$ for `cubicBGroup`. -/
theorem cubicBGroup_zero (θ₁ θ₂ : ℝ)
    (Ψ : Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    cubicBGroup θ₁ θ₂ 0 Ψ = Ψ := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_cubicBGroup θ₁ θ₂ 0 Ψ] with p hp
  simpa using hp

/-- Group composition law $U(s) U(t) = U(s + t)$ for `cubicBGroup`. -/
theorem cubicBGroup_add (θ₁ θ₂ s t : ℝ)
    (Ψ : Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    cubicBGroup θ₁ θ₂ s (cubicBGroup θ₁ θ₂ t Ψ) = cubicBGroup θ₁ θ₂ (s + t) Ψ := by
  apply Lp.ext_iff.mpr
  have h1 := coeFn_cubicBGroup θ₁ θ₂ s (cubicBGroup θ₁ θ₂ t Ψ)
  have h2 := (measurePreserving_ppShear (θ₁ * s)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_cubicBGroup θ₁ θ₂ t Ψ)
  have h3 := coeFn_cubicBGroup θ₁ θ₂ (s + t) Ψ
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  simp only [Function.comp_apply] at hp2
  rw [hp1, hp2, hp3, ← mul_assoc, ← Complex.exp_add]
  have hcoord : p.1 - θ₁ * s * p.2 - θ₁ * t * p.2 = p.1 - θ₁ * (s + t) * p.2 := by ring
  rw [hcoord]
  congr 1
  congr 1
  push_cast
  ring

/-- Infinitesimal generator of `cubicBGroup` at $t = 0$ (`main.tex:390-394`, Eq. (12)):
on any smooth wavefunction $\psi(x, p_2)$,
$\frac{d}{dt}\big|_{t=0} (U(t)\psi)(x, p_2) =
-i\theta_1(-i\partial_x \psi + 3\theta_2 x^2 \psi) p_2$,
confirming $U(t) = e^{-i t \theta_1 (\hat p_1 + 3\theta_2 \hat x^2) \otimes \hat p_2}$. -/
theorem cubicBGroup_infinitesimal_generator (θ₁ θ₂ x p₂ : ℝ)
    {ψ : ℝ → ℂ} {ψ' : ℂ} (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt
      (fun t : ℝ ↦
        Complex.exp (Complex.I * ((θ₂ * ((x - θ₁ * t * p₂) ^ 3 - x ^ 3) : ℝ) : ℂ)) *
          ψ (x - θ₁ * t * p₂))
      (-Complex.I * (θ₁ : ℂ) * (-Complex.I * ψ' + ((3 * θ₂ * x ^ 2 : ℝ) : ℂ) * ψ x) *
        (p₂ : ℂ)) 0 := by
  have hlin0 : x - θ₁ * 0 * p₂ = x := by ring
  have hlin : HasDerivAt (fun t : ℝ ↦ x - θ₁ * t * p₂) (-(θ₁ * p₂)) 0 := by
    have ht : HasDerivAt (fun t : ℝ ↦ θ₁ * t * p₂) (θ₁ * 1 * p₂) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul θ₁).mul_const p₂
    have hsub := (hasDerivAt_const (0 : ℝ) x).sub ht
    refine hsub.congr_deriv ?_
    ring
  have hpow : HasDerivAt (fun t : ℝ ↦ (x - θ₁ * t * p₂) ^ 3)
      (3 * x ^ 2 * -(θ₁ * p₂)) 0 := by
    have h1 := hlin.pow 3
    refine h1.congr_deriv ?_
    rw [hlin0]
    ring
  have hcube : HasDerivAt (fun t : ℝ ↦ θ₂ * ((x - θ₁ * t * p₂) ^ 3 - x ^ 3))
      (θ₂ * (3 * x ^ 2 * -(θ₁ * p₂))) 0 :=
    (hpow.sub_const (x ^ 3)).const_mul θ₂
  have hexp_arg : HasDerivAt
      (fun t : ℝ ↦ Complex.I * ((θ₂ * ((x - θ₁ * t * p₂) ^ 3 - x ^ 3) : ℝ) : ℂ))
      (Complex.I * ((θ₂ * (3 * x ^ 2 * -(θ₁ * p₂)) : ℝ) : ℂ)) 0 :=
    hcube.ofReal_comp.const_mul Complex.I
  have hψ_comp : HasDerivAt (fun t : ℝ ↦ ψ (x - θ₁ * t * p₂))
      ((-(θ₁ * p₂) : ℝ) • ψ') 0 := by
    have hψ0 : HasDerivAt ψ ψ' (x - θ₁ * 0 * p₂) := by simpa [hlin0] using hψ
    exact hψ0.scomp 0 hlin
  have hprod := hexp_arg.cexp.mul hψ_comp
  refine hprod.congr_deriv ?_
  have harg0 : Complex.I * ((θ₂ * ((x - θ₁ * 0 * p₂) ^ 3 - x ^ 3) : ℝ) : ℂ) = 0 := by
    simp
  rw [harg0, Complex.exp_zero, hlin0, Complex.real_smul]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end SpectralProblemsAndCubicPhase

end Papers.arxiv_2502_15556

end
