module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Huang, Irene M. Gamba, Chi-Wang Shu, "A
   structure-preserving multiscale solver for particle-wave interaction in non-uniform
   magnetized plasmas", arXiv:2505.20210 (v1), https://arxiv.org/abs/2505.20210. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Cylindrical Electron-Plasmon Phase-Space Geometry, Operators, and Conservation

This module formalizes the continuous phase-space formulation (Section 2) and the
averaged weak kinetic system with unconditional conservation laws (Section 3.2) for
particle-wave interaction in non-uniform magnetized cylindrical plasmas in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2505_20210.cylinderDomain`, `ez`, `er`, `ephi`, `axialMagField`: cylindrical
  spatial domain, local orthonormal frame, and axial magnetic field.
* `Papers.arxiv_2505_20210.pParallel`, `pPerp`, `plasmonCanonicalEquiv`: parallel and
  perpendicular momentum projections and canonical azimuthal plasmon coordinate equivalence.
* `Papers.arxiv_2505_20210.relEnergy`, `relEnergyAxisymm`, `lorentzGamma`, `dirOpL`:
  relativistic single-particle kinetic energy, Lorentz factor, and quasilinear directional
  differential operator, together with the axial momentum-energy cancellation identity.
* `Papers.arxiv_2505_20210.radialPoissonBracket`, `regularizedEmissionKernel`: radial-wavenumber
  WKB Poisson bracket (including integration-by-parts skew-symmetry) and regularized cyclotron
  harmonic emission/absorption kernel.
* `Papers.arxiv_2505_20210.SolvesAveragedWeakSystem`, `unconditional_conservation`: averaged
  weak kinetic system and unconditional conservation of total mass, axial momentum, and energy.

## Source correspondence

* `arXiv:2505.20210v1`, Section 2 (lines 97–146): cylindrical domain, basis, momentum projections,
  canonical coordinate `q_φ = k_φ r`, relativistic energy `E`, operator `L`, Poisson bracket
  `{ω, N}`, and emission/absorption kernel `B`.
* `arXiv:2505.20210v1`, Section 3.2 (lines 237–302): averaged weak kinetic equation and Theorem 1
  (`unconditional_conservation`).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient ENNReal

namespace Papers.arxiv_2505_20210

/-! ### Cylindrical coordinates, basis vectors, magnetic field, and canonical plasmon map -/

/-- The infinitely long cylindrical spatial domain `(0, R) × (0, 2π) × ℝ` in `(r, φ, z)`
coordinates. -/
noncomputable def cylinderDomain (R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Ioo 0 R ×ˢ Set.Ioo 0 (2 * Real.pi) ×ˢ Set.univ

theorem cylinderDomain_def (R : ℝ) :
    cylinderDomain R = Set.Ioo 0 R ×ˢ Set.Ioo 0 (2 * Real.pi) ×ˢ Set.univ := by
  rfl

@[simp, grind =]
theorem mem_cylinderDomain {R : ℝ} {x : ℝ × ℝ × ℝ} :
    x ∈ cylinderDomain R ↔ 0 < x.1 ∧ x.1 < R ∧ 0 < x.2.1 ∧ x.2.1 < 2 * Real.pi := by
  simp [cylinderDomain, and_assoc]

theorem cylinderDomain_nonempty {R : ℝ} (hR : 0 < R) : (cylinderDomain R).Nonempty := by
  refine ⟨(R / 2, Real.pi, 0), ?_⟩
  simp only [mem_cylinderDomain]
  exact ⟨half_pos hR, half_lt_self hR, Real.pi_pos, by linarith [Real.pi_pos]⟩

theorem isOpen_cylinderDomain (R : ℝ) : IsOpen (cylinderDomain R) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)

/-- Unit basis vector along the cylinder `z`-axis (coordinate index `0`) in `ℝ³`. -/
noncomputable def ez : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- Unit radial basis vector `e_r` (coordinate index `1`) in `ℝ³`. -/
noncomputable def er : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

/-- Unit azimuthal basis vector `e_φ` (coordinate index `2`) in `ℝ³`. -/
noncomputable def ephi : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

theorem ez_def : ez = EuclideanSpace.single 0 1 := by rfl
theorem er_def : er = EuclideanSpace.single 1 1 := by rfl
theorem ephi_def : ephi = EuclideanSpace.single 2 1 := by rfl

@[simp, grind =]
theorem ez_apply (i : Fin 3) : ez i = if i = 0 then 1 else 0 := by
  simp [ez, PiLp.single_apply]

@[simp, grind =]
theorem er_apply (i : Fin 3) : er i = if i = 1 then 1 else 0 := by
  simp [er, PiLp.single_apply]

@[simp, grind =]
theorem ephi_apply (i : Fin 3) : ephi i = if i = 2 then 1 else 0 := by
  simp [ephi, PiLp.single_apply]

@[simp]
theorem norm_ez : ‖ez‖ = 1 := by simp [ez]

@[simp]
theorem norm_er : ‖er‖ = 1 := by simp [er]

@[simp]
theorem norm_ephi : ‖ephi‖ = 1 := by simp [ephi]

theorem inner_ez_self : inner ℝ ez ez = 1 := by simp [ez]

theorem inner_er_self : inner ℝ er er = 1 := by simp [er]

theorem inner_ephi_self : inner ℝ ephi ephi = 1 := by simp [ephi]

@[simp]
theorem inner_ez_er : inner ℝ ez er = 0 := by
  simp [ez, er, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_er_ez : inner ℝ er ez = 0 := by
  simp [ez, er, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_ez_ephi : inner ℝ ez ephi = 0 := by
  simp [ez, ephi, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_ephi_ez : inner ℝ ephi ez = 0 := by
  simp [ez, ephi, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_er_ephi : inner ℝ er ephi = 0 := by
  simp [er, ephi, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_ephi_er : inner ℝ ephi er = 0 := by
  simp [er, ephi, EuclideanSpace.inner_single_left]

/-- The local cylindrical frame `(ez, er, ephi)` is orthonormal in `ℝ³`. -/
theorem orthonormal_cylBasis : Orthonormal ℝ ![ez, er, ephi] := by
  convert EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3) using 1
  ext i j
  fin_cases i <;> rfl

/-- Decomposition of any momentum vector in `ℝ³` along `(ez, er, ephi)`. -/
theorem euclidean_eq_cylBasis (p : EuclideanSpace ℝ (Fin 3)) :
    p = p 0 • ez + p 1 • er + p 2 • ephi := by
  ext i
  fin_cases i <;> simp

/-- Squared Euclidean norm in cylindrical momentum coordinates. -/
theorem norm_sq_eq_cylBasis (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, add_assoc]

/-- Radially varying magnetic field aligned with the cylinder `z`-axis, `B(r) e_z`. -/
noncomputable def axialMagField (B : ℝ → ℝ) (r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  B r • ez

theorem axialMagField_def (B : ℝ → ℝ) (r : ℝ) : axialMagField B r = B r • ez := by rfl

@[simp, grind =]
theorem axialMagField_apply (B : ℝ → ℝ) (r : ℝ) (i : Fin 3) :
    axialMagField B r i = if i = 0 then B r else 0 := by
  simp [axialMagField]

@[simp]
theorem norm_axialMagField (B : ℝ → ℝ) (r : ℝ) : ‖axialMagField B r‖ = |B r| := by
  simp [axialMagField, norm_smul]

private theorem ez_ne_zero : ez ≠ 0 := by
  intro h
  have h1 : (‖ez‖ : ℝ) = 0 := by simp [h]
  linarith [norm_ez]

@[simp]
theorem axialMagField_ne_zero_iff {B : ℝ → ℝ} {r : ℝ} :
    axialMagField B r ≠ 0 ↔ B r ≠ 0 := by
  simp [axialMagField, ez_ne_zero]

/-- Momentum component parallel to the magnetic field `(B / ‖B‖) · p`. -/
noncomputable def pParallel (Bvec p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ (‖Bvec‖⁻¹ • Bvec) p

/-- Nonnegative perpendicular momentum magnitude `‖p - p_∥ (B / ‖B‖)‖`. -/
noncomputable def pPerp (Bvec p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖p - pParallel Bvec p • (‖Bvec‖⁻¹ • Bvec)‖

theorem pParallel_def (Bvec p : EuclideanSpace ℝ (Fin 3)) :
    pParallel Bvec p = inner ℝ (‖Bvec‖⁻¹ • Bvec) p := by rfl

theorem pPerp_def (Bvec p : EuclideanSpace ℝ (Fin 3)) :
    pPerp Bvec p = ‖p - pParallel Bvec p • (‖Bvec‖⁻¹ • Bvec)‖ := by rfl

theorem pPerp_nonneg (Bvec p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ pPerp Bvec p :=
  norm_nonneg _

/-- Orthogonal decomposition identity `p_∥² + p_⊥² = ‖p‖²` for a nonzero magnetic field. -/
theorem pParallel_sq_add_pPerp_sq {Bvec : EuclideanSpace ℝ (Fin 3)} (hB : Bvec ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    pParallel Bvec p ^ 2 + pPerp Bvec p ^ 2 = ‖p‖ ^ 2 := by
  let b : EuclideanSpace ℝ (Fin 3) := ‖Bvec‖⁻¹ • Bvec
  have hb_norm : ‖b‖ = 1 := by
    simp [b, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hB)]
  have hb_inner : inner ℝ b b = 1 := by
    rw [real_inner_self_eq_norm_sq, hb_norm, one_pow]
  have hpar : inner ℝ b p = pParallel Bvec p := rfl
  have hortho : inner ℝ (pParallel Bvec p • b) (p - pParallel Bvec p • b) = 0 := by
    rw [inner_sub_right]
    have h1 : inner ℝ (pParallel Bvec p • b) p = pParallel Bvec p ^ 2 := by
      rw [real_inner_smul_left, hpar, sq]
    have h2 : inner ℝ (pParallel Bvec p • b) (pParallel Bvec p • b) = pParallel Bvec p ^ 2 := by
      rw [real_inner_smul_left, real_inner_smul_right, hb_inner]
      ring
    rw [h1, h2, sub_self]
  have hdecomp : p = pParallel Bvec p • b + (p - pParallel Bvec p • b) := by abel
  calc
    pParallel Bvec p ^ 2 + pPerp Bvec p ^ 2
        = ‖pParallel Bvec p • b‖ ^ 2 + ‖p - pParallel Bvec p • b‖ ^ 2 := by
          rw [norm_smul, hb_norm, mul_one, Real.norm_eq_abs, sq_abs, pPerp]
    _ = ‖pParallel Bvec p • b + (p - pParallel Bvec p • b)‖ ^ 2 := by
          simpa [sq] using (norm_add_sq_eq_norm_sq_add_norm_sq_real hortho).symm
    _ = ‖p‖ ^ 2 := by rw [← hdecomp]

/-- Parallel momentum along an axial magnetic field `B(r) e_z`. -/
theorem pParallel_axialMagField (B : ℝ → ℝ) (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    pParallel (axialMagField B r) p = (B r / |B r|) * p 0 := by
  have hp0 : inner ℝ ez p = p 0 := by
    simp [ez, EuclideanSpace.inner_single_left]
  rw [pParallel, norm_axialMagField, axialMagField, smul_smul, real_inner_smul_left, hp0]
  ring

/-- Parallel momentum equals `p_z` when the axial field component `B(r)` is positive. -/
theorem pParallel_axialMagField_of_pos (B : ℝ → ℝ) (r : ℝ) (hB : 0 < B r)
    (p : EuclideanSpace ℝ (Fin 3)) :
    pParallel (axialMagField B r) p = p 0 := by
  rw [pParallel_axialMagField B r p, abs_of_pos hB, div_self hB.ne', one_mul]

/-- Perpendicular momentum magnitude for a nonzero axial magnetic field `B(r) e_z`. -/
theorem pPerp_axialMagField (B : ℝ → ℝ) (r : ℝ) (hB : B r ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    pPerp (axialMagField B r) p = Real.sqrt (p 1 ^ 2 + p 2 ^ 2) := by
  have hsq := pParallel_sq_add_pPerp_sq (axialMagField_ne_zero_iff.mpr hB) p
  rw [pParallel_axialMagField B r p, norm_sq_eq_cylBasis] at hsq
  have hunit : (B r / |B r|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hB)]
  have hperp_sq : pPerp (axialMagField B r) p ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
    calc
      pPerp (axialMagField B r) p ^ 2
          = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - ((B r / |B r|) * p 0) ^ 2 := by linarith
      _ = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (B r / |B r|) ^ 2 * p 0 ^ 2 := by ring
      _ = p 1 ^ 2 + p 2 ^ 2 := by rw [hunit]; ring
  rw [← hperp_sq, Real.sqrt_sq (pPerp_nonneg _ _)]

/-- Canonical plasmon momentum coordinate map `(k_r, k_φ, k_z) ↦ (k_r, k_φ r, k_z)` with
`q_φ = k_φ r`. -/
def plasmonCanonicalCoord (r : ℝ) (k : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (k.1, k.2.1 * r, k.2.2)

theorem plasmonCanonicalCoord_def (r : ℝ) (k : ℝ × ℝ × ℝ) :
    plasmonCanonicalCoord r k = (k.1, k.2.1 * r, k.2.2) := by rfl

@[simp, grind =]
theorem plasmonCanonicalCoord_apply (r kr kphi kz : ℝ) :
    plasmonCanonicalCoord r (kr, kphi, kz) = (kr, kphi * r, kz) := by rfl

/-- Continuous linear equivalence `(k_r, k_φ, k_z) ≃L[ℝ] (k_r, q_φ, k_z)` at `r ≠ 0`. -/
noncomputable def plasmonCanonicalEquiv (r : ℝ) (hr : r ≠ 0) :
    (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) where
  toFun := plasmonCanonicalCoord r
  map_add' x y := by ext <;> simp [plasmonCanonicalCoord]; ring
  map_smul' a x := by ext <;> simp [plasmonCanonicalCoord]; ring
  invFun q := (q.1, q.2.1 / r, q.2.2)
  left_inv x := by ext <;> simp [plasmonCanonicalCoord, hr]
  right_inv q := by ext <;> simp [plasmonCanonicalCoord, div_mul_cancel₀ _ hr]
  continuous_toFun := by unfold plasmonCanonicalCoord; fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =]
theorem plasmonCanonicalEquiv_apply (r : ℝ) (hr : r ≠ 0) (k : ℝ × ℝ × ℝ) :
    plasmonCanonicalEquiv r hr k = plasmonCanonicalCoord r k := by rfl

@[simp, grind =]
theorem plasmonCanonicalEquiv_symm_apply (r : ℝ) (hr : r ≠ 0) (q : ℝ × ℝ × ℝ) :
    (plasmonCanonicalEquiv r hr).symm q = (q.1, q.2.1 / r, q.2.2) := by rfl

/-- Measurable equivalence `(k_r, k_φ, k_z) ≃ᵐ (k_r, q_φ, k_z)` induced by `q_φ = k_φ r`. -/
noncomputable def plasmonCanonicalMeasurableEquiv (r : ℝ) (hr : r ≠ 0) :
    (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
  (plasmonCanonicalEquiv r hr).toHomeomorph.toMeasurableEquiv

@[simp, grind =]
theorem plasmonCanonicalMeasurableEquiv_apply (r : ℝ) (hr : r ≠ 0) (k : ℝ × ℝ × ℝ) :
    plasmonCanonicalMeasurableEquiv r hr k = plasmonCanonicalCoord r k := by rfl

/-- Algebraic cancellation of the cylindrical spatial Jacobian factor `r` against the canonical
wave-momentum Jacobian factor `r⁻¹` from `k_φ = q_φ / r`. -/
theorem cylindrical_plasmon_jacobian_cancel {r : ℝ} (hr : r ≠ 0) : r * r⁻¹ = 1 :=
  mul_inv_cancel₀ hr

/-- Change-of-variables identity showing that the cylindrical spatial weight `r` converts wave
integration in `(k_r, k_φ, k_z)` into unit-weight canonical integration in `(k_r, q_φ, k_z)`. -/
theorem integral_plasmonCanonicalCoord {r : ℝ} (hr : 0 < r) (g : ℝ × ℝ × ℝ → ℝ) :
    ∫ k : ℝ × ℝ × ℝ, r * g (plasmonCanonicalCoord r k) = ∫ q : ℝ × ℝ × ℝ, g q := by
  have hvol : Measure.map (plasmonCanonicalCoord r) volume =
      ENNReal.ofReal r⁻¹ • (volume : Measure (ℝ × ℝ × ℝ)) := by
    have hmap_eq : plasmonCanonicalCoord r = Prod.map id (Prod.map (· * r) id) := by
      ext ⟨kr, kphi, kz⟩ <;> rfl
    have hvol_prod : (volume : Measure (ℝ × ℝ × ℝ)) =
        (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)) := rfl
    rw [hmap_eq, hvol_prod,
      ← Measure.map_prod_map _ _ measurable_id ((measurable_mul_const r).prodMap measurable_id),
      ← Measure.map_prod_map _ _ (measurable_mul_const r) measurable_id,
      Measure.map_id, Real.map_volume_mul_right hr.ne',
      abs_of_pos (inv_pos.mpr hr), Measure.prod_smul_left, Measure.prod_smul_right]
  calc
    ∫ k : ℝ × ℝ × ℝ, r * g (plasmonCanonicalCoord r k)
        = r * ∫ k : ℝ × ℝ × ℝ, g (plasmonCanonicalMeasurableEquiv r hr.ne' k) := by
          simp [plasmonCanonicalMeasurableEquiv_apply, integral_const_mul]
    _ = r * ∫ q : ℝ × ℝ × ℝ, g q ∂Measure.map (plasmonCanonicalMeasurableEquiv r hr.ne') volume :=
          by rw [← MeasureTheory.integral_map_equiv]
    _ = r * (r⁻¹ * ∫ q : ℝ × ℝ × ℝ, g q) := by
          have hcoe : (plasmonCanonicalMeasurableEquiv r hr.ne' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =
              plasmonCanonicalCoord r := rfl
          rw [hcoe, hvol, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le),
            smul_eq_mul]
    _ = ∫ q : ℝ × ℝ × ℝ, g q := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-! ### Relativistic kinetic energy, operator `L`, Poisson bracket, and emission kernel -/

/-- Relativistic single-particle kinetic energy `√(m² c⁴ + ‖p‖² c²)` on `ℝ³`. -/
noncomputable def relEnergy (m c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (m ^ 2 * c ^ 4 + ‖p‖ ^ 2 * c ^ 2)

/-- Axisymmetric relativistic kinetic energy `√(m² c⁴ + (p_∥² + p_⊥²) c²)`. -/
noncomputable def relEnergyAxisymm (m c pPar pPerp : ℝ) : ℝ :=
  Real.sqrt (m ^ 2 * c ^ 4 + (pPar ^ 2 + pPerp ^ 2) * c ^ 2)

/-- Relativistic Lorentz factor `γ(p) = E(p) / (m c²)`. -/
noncomputable def lorentzGamma (m c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  relEnergy m c p / (m * c ^ 2)

/-- Parallel particle velocity `v_∥ = p_∥ c² / E(p)`. -/
noncomputable def vParallel (m c : ℝ) (Bvec p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  pParallel Bvec p * c ^ 2 / relEnergy m c p

theorem relEnergy_def (m c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    relEnergy m c p = Real.sqrt (m ^ 2 * c ^ 4 + ‖p‖ ^ 2 * c ^ 2) := by rfl

theorem relEnergyAxisymm_def (m c pPar pPerp : ℝ) :
    relEnergyAxisymm m c pPar pPerp = Real.sqrt (m ^ 2 * c ^ 4 + (pPar ^ 2 + pPerp ^ 2) * c ^ 2) :=
  by rfl

theorem lorentzGamma_def (m c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorentzGamma m c p = relEnergy m c p / (m * c ^ 2) := by rfl

theorem vParallel_def (m c : ℝ) (Bvec p : EuclideanSpace ℝ (Fin 3)) :
    vParallel m c Bvec p = pParallel Bvec p * c ^ 2 / relEnergy m c p := by rfl

theorem relEnergy_eq_lorentzGamma_mul {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    relEnergy m c p = lorentzGamma m c p * (m * c ^ 2) := by
  have hmc : m * c ^ 2 ≠ 0 := mul_ne_zero hm (pow_ne_zero 2 hc)
  rw [lorentzGamma, div_mul_cancel₀ _ hmc]

theorem relEnergyAxisymm_pos {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (pPar pPerp : ℝ) :
    0 < relEnergyAxisymm m c pPar pPerp := by
  apply Real.sqrt_pos.mpr
  have h1 : 0 < m ^ 2 * c ^ 4 := by positivity
  have h2 : 0 ≤ (pPar ^ 2 + pPerp ^ 2) * c ^ 2 := by positivity
  linarith

theorem relEnergy_pos {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < relEnergy m c p := by
  apply Real.sqrt_pos.mpr
  have h1 : 0 < m ^ 2 * c ^ 4 := by positivity
  have h2 : 0 ≤ ‖p‖ ^ 2 * c ^ 2 := by positivity
  linarith

theorem relEnergyAxisymm_sq (m c pPar pPerp : ℝ) :
    relEnergyAxisymm m c pPar pPerp ^ 2 = m ^ 2 * c ^ 4 + (pPar ^ 2 + pPerp ^ 2) * c ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_lorentzGamma {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (p : EuclideanSpace ℝ (Fin 3)) :
    1 ≤ lorentzGamma m c p := by
  rw [lorentzGamma, one_le_div (by positivity)]
  have hle : m ^ 2 * c ^ 4 ≤ m ^ 2 * c ^ 4 + ‖p‖ ^ 2 * c ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  calc
    m * c ^ 2 = Real.sqrt ((m * c ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ = Real.sqrt (m ^ 2 * c ^ 4) := by ring_nf
    _ ≤ relEnergy m c p := Real.sqrt_le_sqrt hle

/-- Compatibility of `relEnergyAxisymm` and `relEnergy` under parallel/perpendicular projection. -/
theorem relEnergyAxisymm_comp_proj {Bvec : EuclideanSpace ℝ (Fin 3)} (hB : Bvec ≠ 0) (m c : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    relEnergyAxisymm m c (pParallel Bvec p) (pPerp Bvec p) = relEnergy m c p := by
  rw [relEnergyAxisymm, relEnergy, pParallel_sq_add_pPerp_sq hB p]

/-- Exact parallel-momentum derivative of `relEnergyAxisymm`. -/
theorem hasDerivAt_relEnergyAxisymm_pPar {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (pPar pPerp : ℝ) :
    HasDerivAt (fun q ↦ relEnergyAxisymm m c q pPerp)
      (pPar * c ^ 2 / relEnergyAxisymm m c pPar pPerp) pPar := by
  have hpos : m ^ 2 * c ^ 4 + (pPar ^ 2 + pPerp ^ 2) * c ^ 2 ≠ 0 := by
    have h1 : 0 < m ^ 2 * c ^ 4 := by positivity
    have h2 : 0 ≤ (pPar ^ 2 + pPerp ^ 2) * c ^ 2 := by positivity
    linarith
  have hq : HasDerivAt (fun q : ℝ ↦ q ^ 2) (2 * pPar) pPar := by
    simpa using (hasDerivAt_pow 2 pPar)
  have hinner : HasDerivAt (fun q ↦ m ^ 2 * c ^ 4 + (q ^ 2 + pPerp ^ 2) * c ^ 2)
      (2 * pPar * c ^ 2) pPar :=
    ((hq.add_const (pPerp ^ 2)).mul_const (c ^ 2)).const_add (m ^ 2 * c ^ 4)
  have hs := hinner.sqrt hpos
  have hval : 2 * pPar * c ^ 2 / (2 * √(m ^ 2 * c ^ 4 + (pPar ^ 2 + pPerp ^ 2) * c ^ 2)) =
      pPar * c ^ 2 / relEnergyAxisymm m c pPar pPerp := by
    rw [relEnergyAxisymm]
    ring
  rwa [← hval]

theorem deriv_relEnergyAxisymm_pPar {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (pPar pPerp : ℝ) :
    deriv (fun q ↦ relEnergyAxisymm m c q pPerp) pPar =
      pPar * c ^ 2 / relEnergyAxisymm m c pPar pPerp :=
  (hasDerivAt_relEnergyAxisymm_pPar hm hc pPar pPerp).deriv

/-- Exact perpendicular-momentum derivative of `relEnergyAxisymm`. -/
theorem hasDerivAt_relEnergyAxisymm_pPerp {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (pPar pPerp : ℝ) :
    HasDerivAt (relEnergyAxisymm m c pPar)
      (pPerp * c ^ 2 / relEnergyAxisymm m c pPar pPerp) pPerp := by
  have hpos : m ^ 2 * c ^ 4 + (pPar ^ 2 + pPerp ^ 2) * c ^ 2 ≠ 0 := by
    have h1 : 0 < m ^ 2 * c ^ 4 := by positivity
    have h2 : 0 ≤ (pPar ^ 2 + pPerp ^ 2) * c ^ 2 := by positivity
    linarith
  have hq : HasDerivAt (fun q : ℝ ↦ q ^ 2) (2 * pPerp) pPerp := by
    simpa using (hasDerivAt_pow 2 pPerp)
  have hinner : HasDerivAt (fun q ↦ m ^ 2 * c ^ 4 + (pPar ^ 2 + q ^ 2) * c ^ 2)
      (2 * pPerp * c ^ 2) pPerp :=
    ((hq.const_add (pPar ^ 2)).mul_const (c ^ 2)).const_add (m ^ 2 * c ^ 4)
  have hs := hinner.sqrt hpos
  have hval : 2 * pPerp * c ^ 2 / (2 * √(m ^ 2 * c ^ 4 + (pPar ^ 2 + pPerp ^ 2) * c ^ 2)) =
      pPerp * c ^ 2 / relEnergyAxisymm m c pPar pPerp := by
    rw [relEnergyAxisymm]
    ring
  rwa [← hval]

theorem deriv_relEnergyAxisymm_pPerp {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (pPar pPerp : ℝ) :
    deriv (relEnergyAxisymm m c pPar) pPerp =
      pPerp * c ^ 2 / relEnergyAxisymm m c pPar pPerp :=
  (hasDerivAt_relEnergyAxisymm_pPerp hm hc pPar pPerp).deriv

/-- Quasilinear directional differential operator `L` in axisymmetric momentum coordinates
`(p_∥, p_⊥)`. -/
noncomputable def dirOpL (m c kPar omega pPar pPerp : ℝ) (g : ℝ → ℝ → ℝ) : ℝ :=
  kPar * deriv (relEnergyAxisymm m c pPar) pPerp *
      (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp) * deriv (fun q ↦ g q pPerp) pPar +
    (omega - kPar * deriv (fun q ↦ relEnergyAxisymm m c q pPerp) pPar) *
      (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp) * deriv (g pPar) pPerp

theorem dirOpL_def (m c kPar omega pPar pPerp : ℝ) (g : ℝ → ℝ → ℝ) :
    dirOpL m c kPar omega pPar pPerp g =
      kPar * deriv (relEnergyAxisymm m c pPar) pPerp *
          (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp) * deriv (fun q ↦ g q pPerp) pPar +
        (omega - kPar * deriv (fun q ↦ relEnergyAxisymm m c q pPerp) pPar) *
          (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp) * deriv (g pPar) pPerp := by rfl

@[simp]
theorem dirOpL_const (m c kPar omega pPar pPerp a : ℝ) :
    dirOpL m c kPar omega pPar pPerp (fun _ _ ↦ a) = 0 := by
  simp [dirOpL]

theorem dirOpL_smul (m c kPar omega pPar pPerp a : ℝ) (g : ℝ → ℝ → ℝ) :
    dirOpL m c kPar omega pPar pPerp (fun q₁ q₂ ↦ a * g q₁ q₂) =
      a * dirOpL m c kPar omega pPar pPerp g := by
  simp only [dirOpL, deriv_const_mul_field']
  ring

theorem dirOpL_add (m c kPar omega pPar pPerp : ℝ) {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁par : DifferentiableAt ℝ (fun q ↦ g₁ q pPerp) pPar)
    (h₂par : DifferentiableAt ℝ (fun q ↦ g₂ q pPerp) pPar)
    (h₁perp : DifferentiableAt ℝ (g₁ pPar) pPerp)
    (h₂perp : DifferentiableAt ℝ (g₂ pPar) pPerp) :
    dirOpL m c kPar omega pPar pPerp (fun q₁ q₂ ↦ g₁ q₁ q₂ + g₂ q₁ q₂) =
      dirOpL m c kPar omega pPar pPerp g₁ + dirOpL m c kPar omega pPar pPerp g₂ := by
  have hpar : deriv (fun q ↦ g₁ q pPerp + g₂ q pPerp) pPar =
      deriv (fun q ↦ g₁ q pPerp) pPar + deriv (fun q ↦ g₂ q pPerp) pPar :=
    deriv_add h₁par h₂par
  have hperp : deriv (fun q ↦ g₁ pPar q + g₂ pPar q) pPerp =
      deriv (g₁ pPar) pPerp + deriv (g₂ pPar) pPerp :=
    deriv_add h₁perp h₂perp
  simp only [dirOpL, hpar, hperp]
  ring

theorem dirOpL_sub (m c kPar omega pPar pPerp : ℝ) {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁par : DifferentiableAt ℝ (fun q ↦ g₁ q pPerp) pPar)
    (h₂par : DifferentiableAt ℝ (fun q ↦ g₂ q pPerp) pPar)
    (h₁perp : DifferentiableAt ℝ (g₁ pPar) pPerp)
    (h₂perp : DifferentiableAt ℝ (g₂ pPar) pPerp) :
    dirOpL m c kPar omega pPar pPerp (fun q₁ q₂ ↦ g₁ q₁ q₂ - g₂ q₁ q₂) =
      dirOpL m c kPar omega pPar pPerp g₁ - dirOpL m c kPar omega pPar pPerp g₂ := by
  have hpar : deriv (fun q ↦ g₁ q pPerp - g₂ q pPerp) pPar =
      deriv (fun q ↦ g₁ q pPerp) pPar - deriv (fun q ↦ g₂ q pPerp) pPar :=
    deriv_sub h₁par h₂par
  have hperp : deriv (fun q ↦ g₁ pPar q - g₂ pPar q) pPerp =
      deriv (g₁ pPar) pPerp - deriv (g₂ pPar) pPerp :=
    deriv_sub h₁perp h₂perp
  simp only [dirOpL, hpar, hperp]
  ring

/-- Action of `dirOpL` on the relativistic energy `relEnergyAxisymm`. -/
theorem dirOpL_relEnergyAxisymm (m c kPar omega pPar pPerp : ℝ) :
    dirOpL m c kPar omega pPar pPerp (relEnergyAxisymm m c) =
      omega * (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp) *
        deriv (relEnergyAxisymm m c pPar) pPerp := by
  unfold dirOpL
  ring

/-- Closed-form action of `dirOpL` on `relEnergyAxisymm` for `0 < m`, `0 < c`, and `pPerp ≠ 0`. -/
theorem dirOpL_relEnergyAxisymm_explicit {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
    (kPar omega pPar : ℝ) {pPerp : ℝ} (hp : pPerp ≠ 0) :
    dirOpL m c kPar omega pPar pPerp (relEnergyAxisymm m c) =
      omega * Real.sqrt (pPar ^ 2 + pPerp ^ 2) * c ^ 2 / relEnergyAxisymm m c pPar pPerp := by
  rw [dirOpL_relEnergyAxisymm, deriv_relEnergyAxisymm_pPerp hm hc]
  field_simp [hp, (relEnergyAxisymm_pos hm hc pPar pPerp).ne']

/-- Axial momentum-energy cancellation identity `k_z L(E) - ω L(p_z) = 0` for a nonzero axial
magnetic field `B(r) e_z` (where `k_∥ = (B(r)/|B(r)|) k_z` and `p_z = (B(r)/|B(r)|) p_∥`). -/
theorem kz_mul_dirOpL_relEnergyAxisymm_sub_omega_mul_dirOpL_pz
    (m c kz omega pPar pPerp : ℝ) {B : ℝ → ℝ} {r : ℝ} (hB : B r ≠ 0) :
    let sgn := B r / |B r|
    kz * dirOpL m c (sgn * kz) omega pPar pPerp (relEnergyAxisymm m c) -
        omega * dirOpL m c (sgn * kz) omega pPar pPerp (fun q _ ↦ sgn * q) = 0 := by
  intro sgn
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp [sgn]
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hB)]
  have hd_par : deriv (fun q : ℝ ↦ sgn * q) pPar = sgn := by simp
  have hd_perp : deriv (fun _ : ℝ ↦ sgn * pPar) pPerp = 0 := deriv_const pPerp _
  rw [dirOpL_relEnergyAxisymm, dirOpL_def, hd_par, hd_perp]
  calc
    kz * (omega * (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp) *
          deriv (relEnergyAxisymm m c pPar) pPerp) -
        omega * (sgn * kz * deriv (relEnergyAxisymm m c pPar) pPerp *
          (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp) * sgn +
          (omega - sgn * kz * deriv (fun q ↦ relEnergyAxisymm m c q pPerp) pPar) *
          (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp) * 0)
      = (1 - sgn ^ 2) * kz * omega * (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp) *
          deriv (relEnergyAxisymm m c pPar) pPerp := by ring
    _ = 0 := by rw [hsgn_sq]; ring

/-- Specialized axial momentum-energy cancellation `k_z L(E) - ω L(p_∥) = 0` when `B(r) > 0`
(so `k_∥ = k_z` and `p_z = p_∥`). -/
theorem kz_mul_dirOpL_relEnergyAxisymm_sub_omega_mul_dirOpL_pPar
    (m c kz omega pPar pPerp : ℝ) :
    kz * dirOpL m c kz omega pPar pPerp (relEnergyAxisymm m c) -
        omega * dirOpL m c kz omega pPar pPerp (fun q _ ↦ q) = 0 := by
  have hd_par : deriv (fun q : ℝ ↦ q) pPar = 1 := deriv_id pPar
  have hd_perp : deriv (fun _ : ℝ ↦ pPar) pPerp = 0 := deriv_const pPerp pPar
  rw [dirOpL_relEnergyAxisymm, dirOpL_def, hd_par, hd_perp]
  ring

/-- Radial-wavenumber WKB Poisson bracket `{ω, N} = ∂_r N ∂_{k_r} ω - ∂_r ω ∂_{k_r} N` in
`(k_r, q_φ, k_z, r)` coordinates. -/
noncomputable def radialPoissonBracket (disp N : ℝ → ℝ → ℝ → ℝ → ℝ) (kr qphi kz r : ℝ) : ℝ :=
  deriv (fun r' ↦ N kr qphi kz r') r * deriv (fun kr' ↦ disp kr' qphi kz r) kr -
    deriv (fun r' ↦ disp kr qphi kz r') r * deriv (fun kr' ↦ N kr' qphi kz r) kr

theorem radialPoissonBracket_def (disp N : ℝ → ℝ → ℝ → ℝ → ℝ) (kr qphi kz r : ℝ) :
    radialPoissonBracket disp N kr qphi kz r =
      deriv (fun r' ↦ N kr qphi kz r') r * deriv (fun kr' ↦ disp kr' qphi kz r) kr -
        deriv (fun r' ↦ disp kr qphi kz r') r * deriv (fun kr' ↦ N kr' qphi kz r) kr := by rfl

@[simp]
theorem radialPoissonBracket_self (disp : ℝ → ℝ → ℝ → ℝ → ℝ) (kr qphi kz r : ℝ) :
    radialPoissonBracket disp disp kr qphi kz r = 0 := by
  unfold radialPoissonBracket
  ring

@[simp]
theorem radialPoissonBracket_const (disp : ℝ → ℝ → ℝ → ℝ → ℝ) (a kr qphi kz r : ℝ) :
    radialPoissonBracket disp (fun _ _ _ _ ↦ a) kr qphi kz r = 0 := by
  simp [radialPoissonBracket]

@[simp]
theorem radialPoissonBracket_kz (disp : ℝ → ℝ → ℝ → ℝ → ℝ) (kr qphi kz r : ℝ) :
    radialPoissonBracket disp (fun _ _ kz' _ ↦ kz') kr qphi kz r = 0 := by
  simp [radialPoissonBracket]

@[simp]
theorem radialPoissonBracket_qphi (disp : ℝ → ℝ → ℝ → ℝ → ℝ) (kr qphi kz r : ℝ) :
    radialPoissonBracket disp (fun _ qphi' _ _ ↦ qphi') kr qphi kz r = 0 := by
  simp [radialPoissonBracket]

theorem radialPoissonBracket_skew (disp N : ℝ → ℝ → ℝ → ℝ → ℝ) (kr qphi kz r : ℝ) :
    radialPoissonBracket disp N kr qphi kz r = -radialPoissonBracket N disp kr qphi kz r := by
  unfold radialPoissonBracket
  ring

private theorem hasDerivAt_fst_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × ℝ → F} {kr r : ℝ} (hG : DifferentiableAt ℝ G (kr, r)) :
    HasDerivAt (fun kr' ↦ G (kr', r)) (fderiv ℝ G (kr, r) (1, 0)) kr :=
  hG.hasFDerivAt.comp_hasDerivAt kr (HasDerivAt.prodMk (hasDerivAt_id kr) (hasDerivAt_const kr r))

private theorem hasDerivAt_snd_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × ℝ → F} {kr r : ℝ} (hG : DifferentiableAt ℝ G (kr, r)) :
    HasDerivAt (fun r' ↦ G (kr, r')) (fderiv ℝ G (kr, r) (0, 1)) r :=
  hG.hasFDerivAt.comp_hasDerivAt r (HasDerivAt.prodMk (hasDerivAt_const r kr) (hasDerivAt_id r))

private theorem hasDerivAt_clm_fst_slice {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {T : ℝ × ℝ → E' →L[ℝ] F'} {kr r : ℝ} (hT : DifferentiableAt ℝ T (kr, r)) (v : E') :
    HasDerivAt (fun kr' ↦ T (kr', r) v) (fderiv ℝ T (kr, r) (1, 0) v) kr := by
  simpa using (hasDerivAt_fst_slice hT).clm_apply (hasDerivAt_const kr v)

private theorem hasDerivAt_clm_snd_slice {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {T : ℝ × ℝ → E' →L[ℝ] F'} {kr r : ℝ} (hT : DifferentiableAt ℝ T (kr, r)) (v : E') :
    HasDerivAt (fun r' ↦ T (kr, r') v) (fderiv ℝ T (kr, r) (0, 1) v) r := by
  simpa using (hasDerivAt_snd_slice hT).clm_apply (hasDerivAt_const r v)

/-- Integration-by-parts skew-symmetry of `radialPoissonBracket` on a rectangle `[a, b] × [c, d]`
in `(r, k_r)` for `C²` dispersion `disp` and `C¹` functions `N, η` whose product vanishes on the
rectangle boundary. -/
theorem radialPoissonBracket_integral_skew {disp N η : ℝ → ℝ → ℝ → ℝ → ℝ} {qphi kz a b c d : ℝ}
    (hdisp : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ disp p.1 qphi kz p.2))
    (hN : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ N p.1 qphi kz p.2))
    (hη : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ η p.1 qphi kz p.2))
    (hbdry_r : ∀ kr ∈ Set.uIcc c d,
      η kr qphi kz a * N kr qphi kz a = 0 ∧ η kr qphi kz b * N kr qphi kz b = 0)
    (hbdry_k : ∀ r ∈ Set.uIcc a b,
      η c qphi kz r * N c qphi kz r = 0 ∧ η d qphi kz r * N d qphi kz r = 0) :
    (∫ r in a..b, ∫ kr in c..d, η kr qphi kz r * radialPoissonBracket disp N kr qphi kz r) =
      -(∫ r in a..b, ∫ kr in c..d, N kr qphi kz r * radialPoissonBracket disp η kr qphi kz r) := by
  let W : ℝ × ℝ → ℝ := fun p ↦ disp p.1 qphi kz p.2
  let FN : ℝ × ℝ → ℝ := fun p ↦ N p.1 qphi kz p.2
  let Fη : ℝ × ℝ → ℝ := fun p ↦ η p.1 qphi kz p.2
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  have h11_le_2 : (1 + 1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have h01_le_1 : (0 + 1 : WithTop ℕ∞) ≤ 1 := by norm_num
  have hmin2 : minSmoothness ℝ 2 ≤ 2 := by simp
  have hW_diff : Differentiable ℝ W := hdisp.differentiable two_ne_zero
  have hFN_diff : Differentiable ℝ FN := hN.differentiable one_ne_zero
  have hFη_diff : Differentiable ℝ Fη := hη.differentiable one_ne_zero
  have hWf_cd : ContDiff ℝ 1 (fderiv ℝ W) := hdisp.fderiv_right h11_le_2
  have hWk_cd : ContDiff ℝ 1 (fun p ↦ fderiv ℝ W p e1) := hWf_cd.clm_apply contDiff_const
  have hWr_cd : ContDiff ℝ 1 (fun p ↦ fderiv ℝ W p e2) := hWf_cd.clm_apply contDiff_const
  let P : ℝ × ℝ → ℝ := fun p ↦ Fη p * FN p * fderiv ℝ W p e1
  let Q : ℝ × ℝ → ℝ := fun p ↦ Fη p * FN p * fderiv ℝ W p e2
  have hP_cd : ContDiff ℝ 1 P := (hη.mul hN).mul hWk_cd
  have hQ_cd : ContDiff ℝ 1 Q := (hη.mul hN).mul hWr_cd
  have hP_diff : Differentiable ℝ P := hP_cd.differentiable one_ne_zero
  have hQ_diff : Differentiable ℝ Q := hQ_cd.differentiable one_ne_zero
  have hpt : ∀ kr r,
      η kr qphi kz r * radialPoissonBracket disp N kr qphi kz r +
        N kr qphi kz r * radialPoissonBracket disp η kr qphi kz r =
        deriv (fun r' ↦ P (kr, r')) r - deriv (fun kr' ↦ Q (kr', r)) kr := by
    intro kr r
    have hsymm : fderiv ℝ (fderiv ℝ W) (kr, r) e2 e1 = fderiv ℝ (fderiv ℝ W) (kr, r) e1 e2 :=
      (hdisp.contDiffAt.isSymmSndFDerivAt hmin2).eq e2 e1
    have hf2 : DifferentiableAt ℝ (fderiv ℝ W) (kr, r) := hWf_cd.differentiable one_ne_zero (kr, r)
    have hdWk_r := hasDerivAt_clm_snd_slice hf2 e1
    have hdWr_k := hasDerivAt_clm_fst_slice hf2 e2
    have hdFη_r := hasDerivAt_snd_slice (hFη_diff (kr, r))
    have hdFN_r := hasDerivAt_snd_slice (hFN_diff (kr, r))
    have hdFη_k := hasDerivAt_fst_slice (hFη_diff (kr, r))
    have hdFN_k := hasDerivAt_fst_slice (hFN_diff (kr, r))
    have hdP : deriv (fun r' ↦ P (kr, r')) r =
        (fderiv ℝ Fη (kr, r) e2 * FN (kr, r) + Fη (kr, r) * fderiv ℝ FN (kr, r) e2) *
          fderiv ℝ W (kr, r) e1 +
        Fη (kr, r) * FN (kr, r) * fderiv ℝ (fderiv ℝ W) (kr, r) e2 e1 :=
      ((hdFη_r.mul hdFN_r).mul hdWk_r).deriv
    have hdQ : deriv (fun kr' ↦ Q (kr', r)) kr =
        (fderiv ℝ Fη (kr, r) e1 * FN (kr, r) + Fη (kr, r) * fderiv ℝ FN (kr, r) e1) *
          fderiv ℝ W (kr, r) e2 +
        Fη (kr, r) * FN (kr, r) * fderiv ℝ (fderiv ℝ W) (kr, r) e1 e2 :=
      ((hdFη_k.mul hdFN_k).mul hdWr_k).deriv
    rw [radialPoissonBracket_def, radialPoissonBracket_def,
      (hasDerivAt_fst_slice (hW_diff (kr, r))).deriv,
      (hasDerivAt_snd_slice (hW_diff (kr, r))).deriv,
      hdFN_k.deriv, hdFN_r.deriv, hdFη_k.deriv, hdFη_r.deriv, hdP, hdQ, hsymm]
    change Fη (kr, r) * (fderiv ℝ FN (kr, r) e2 * fderiv ℝ W (kr, r) e1 -
        fderiv ℝ W (kr, r) e2 * fderiv ℝ FN (kr, r) e1) +
      FN (kr, r) * (fderiv ℝ Fη (kr, r) e2 * fderiv ℝ W (kr, r) e1 -
        fderiv ℝ W (kr, r) e2 * fderiv ℝ Fη (kr, r) e1) = _
    ring
  have hPr_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun r' ↦ P (p.1, r')) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun r' ↦ P (p.1, r')) p.2) = fun p ↦ fderiv ℝ P p e2 :=
      funext fun ⟨kr, r⟩ ↦ (hasDerivAt_snd_slice (hP_diff (kr, r))).deriv
    rw [heq]
    exact ((hP_cd.fderiv_right h01_le_1).continuous).clm_apply continuous_const
  have hQk_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun kr' ↦ Q (kr', p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun kr' ↦ Q (kr', p.2)) p.1) = fun p ↦ fderiv ℝ Q p e1 :=
      funext fun ⟨kr, r⟩ ↦ (hasDerivAt_fst_slice (hQ_diff (kr, r))).deriv
    rw [heq]
    exact ((hQ_cd.fderiv_right h01_le_1).continuous).clm_apply continuous_const
  have hA_cont : Continuous (fun p : ℝ × ℝ ↦
      η p.1 qphi kz p.2 * radialPoissonBracket disp N p.1 qphi kz p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ η p.1 qphi kz p.2 * radialPoissonBracket disp N p.1 qphi kz p.2) =
        fun p ↦ Fη p * (fderiv ℝ FN p e2 * fderiv ℝ W p e1 -
          fderiv ℝ W p e2 * fderiv ℝ FN p e1) := by
      ext ⟨kr, r⟩
      rw [radialPoissonBracket_def, (hasDerivAt_fst_slice (hW_diff (kr, r))).deriv,
        (hasDerivAt_snd_slice (hW_diff (kr, r))).deriv,
        (hasDerivAt_fst_slice (hFN_diff (kr, r))).deriv,
        (hasDerivAt_snd_slice (hFN_diff (kr, r))).deriv]
    rw [heq]
    have c1 := ((hN.fderiv_right h01_le_1).continuous).clm_apply
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ e2)
    have c4 := ((hN.fderiv_right h01_le_1).continuous).clm_apply
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ e1)
    exact hη.continuous.mul ((c1.mul hWk_cd.continuous).sub (hWr_cd.continuous.mul c4))
  have hB_cont : Continuous (fun p : ℝ × ℝ ↦
      N p.1 qphi kz p.2 * radialPoissonBracket disp η p.1 qphi kz p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ N p.1 qphi kz p.2 * radialPoissonBracket disp η p.1 qphi kz p.2) =
        fun p ↦ FN p * (fderiv ℝ Fη p e2 * fderiv ℝ W p e1 -
          fderiv ℝ W p e2 * fderiv ℝ Fη p e1) := by
      ext ⟨kr, r⟩
      rw [radialPoissonBracket_def, (hasDerivAt_fst_slice (hW_diff (kr, r))).deriv,
        (hasDerivAt_snd_slice (hW_diff (kr, r))).deriv,
        (hasDerivAt_fst_slice (hFη_diff (kr, r))).deriv,
        (hasDerivAt_snd_slice (hFη_diff (kr, r))).deriv]
    rw [heq]
    have c1 := ((hη.fderiv_right h01_le_1).continuous).clm_apply
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ e2)
    have c4 := ((hη.fderiv_right h01_le_1).continuous).clm_apply
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ e1)
    exact hN.continuous.mul ((c1.mul hWk_cd.continuous).sub (hWr_cd.continuous.mul c4))
  have hint_Q : ∀ r ∈ Set.uIcc a b, ∫ kr in c..d, deriv (fun kr' ↦ Q (kr', r)) kr = 0 := by
    intro r hr
    have hhd : ∀ kr ∈ Set.uIcc c d,
        HasDerivAt (fun kr' ↦ Q (kr', r)) (deriv (fun kr' ↦ Q (kr', r)) kr) kr :=
      fun kr _ ↦ (hasDerivAt_fst_slice (hQ_diff (kr, r))).differentiableAt.hasDerivAt
    have hint : IntervalIntegrable (fun kr ↦ deriv (fun kr' ↦ Q (kr', r)) kr) volume c d :=
      (hQk_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable c d
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hint]
    obtain ⟨hc0, hd0⟩ := hbdry_k r hr
    change (η d qphi kz r * N d qphi kz r) * fderiv ℝ W (d, r) e2 -
      (η c qphi kz r * N c qphi kz r) * fderiv ℝ W (c, r) e2 = 0
    rw [hd0, hc0, zero_mul, zero_mul, sub_self]
  have hint_P : ∀ kr ∈ Set.uIcc c d, ∫ r in a..b, deriv (fun r' ↦ P (kr, r')) r = 0 := by
    intro kr hkr
    have hhd : ∀ r ∈ Set.uIcc a b,
        HasDerivAt (fun r' ↦ P (kr, r')) (deriv (fun r' ↦ P (kr, r')) r) r :=
      fun r _ ↦ (hasDerivAt_snd_slice (hP_diff (kr, r))).differentiableAt.hasDerivAt
    have hint : IntervalIntegrable (fun r ↦ deriv (fun r' ↦ P (kr, r')) r) volume a b :=
      (hPr_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hint]
    obtain ⟨ha0, hb0⟩ := hbdry_r kr hkr
    change (η kr qphi kz b * N kr qphi kz b) * fderiv ℝ W (kr, b) e1 -
      (η kr qphi kz a * N kr qphi kz a) * fderiv ℝ W (kr, a) e1 = 0
    rw [hb0, ha0, zero_mul, zero_mul, sub_self]
  have hsum_zero :
      (∫ r in a..b, ∫ kr in c..d, η kr qphi kz r * radialPoissonBracket disp N kr qphi kz r) +
        (∫ r in a..b, ∫ kr in c..d, N kr qphi kz r * radialPoissonBracket disp η kr qphi kz r) =
        0 := by
    let G_A : ℝ → ℝ → ℝ := fun r kr ↦ η kr qphi kz r * radialPoissonBracket disp N kr qphi kz r
    let G_B : ℝ → ℝ → ℝ := fun r kr ↦ N kr qphi kz r * radialPoissonBracket disp η kr qphi kz r
    have hA_int : ∀ r, IntervalIntegrable (G_A r) volume c d := fun r ↦
      (hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable c d
    have hB_int : ∀ r, IntervalIntegrable (G_B r) volume c d := fun r ↦
      (hB_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable c d
    have hGA_cont : Continuous (Function.uncurry G_A) :=
      hA_cont.comp (continuous_snd.prodMk continuous_fst)
    have hGB_cont : Continuous (Function.uncurry G_B) :=
      hB_cont.comp (continuous_snd.prodMk continuous_fst)
    have hIA_cont : Continuous (fun r ↦ ∫ kr in c..d, G_A r kr) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGA_cont c d
    have hIB_cont : Continuous (fun r ↦ ∫ kr in c..d, G_B r kr) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGB_cont c d
    rw [← intervalIntegral.integral_add (hIA_cont.intervalIntegrable a b)
      (hIB_cont.intervalIntegrable a b)]
    have hcongr_r : ∀ r ∈ Set.uIcc a b,
        (∫ kr in c..d, G_A r kr) + (∫ kr in c..d, G_B r kr) =
          ∫ kr in c..d, deriv (fun r' ↦ P (kr, r')) r := by
      intro r hr
      rw [← intervalIntegral.integral_add (hA_int r) (hB_int r)]
      have h1 : (fun kr ↦ G_A r kr + G_B r kr) =
          fun kr ↦ deriv (fun r' ↦ P (kr, r')) r - deriv (fun kr' ↦ Q (kr', r)) kr :=
        funext fun kr ↦ hpt kr r
      rw [h1]
      have hintP : IntervalIntegrable (fun kr ↦ deriv (fun r' ↦ P (kr, r')) r) volume c d :=
        (hPr_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable c d
      have hintQ : IntervalIntegrable (fun kr ↦ deriv (fun kr' ↦ Q (kr', r)) kr) volume c d :=
        (hQk_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable c d
      rw [intervalIntegral.integral_sub hintP hintQ, hint_Q r hr, sub_zero]
    rw [intervalIntegral.integral_congr hcongr_r]
    have hswap : (∫ r in a..b, ∫ kr in c..d, deriv (fun r' ↦ P (kr, r')) r) =
        ∫ kr in c..d, ∫ r in a..b, deriv (fun r' ↦ P (kr, r')) r := by
      apply intervalIntegral_intervalIntegral_swap
      have hcomp_box : IsCompact (Set.uIcc a b ×ˢ Set.uIcc c d) :=
        isCompact_uIcc.prod isCompact_uIcc
      have hint_P_box : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun r' ↦ P (p.2, r')) p.1)
          (Set.uIcc a b ×ˢ Set.uIcc c d) :=
        (hPr_cont.comp (continuous_snd.prodMk continuous_fst)).continuousOn.integrableOn_compact
          hcomp_box
      exact hint_P_box.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    rw [hswap, intervalIntegral.integral_congr hint_P, intervalIntegral.integral_zero]
  linarith

/-- Regularized cyclotron harmonic emission/absorption kernel `B_ε`, obtained by replacing the
Dirac delta in `∑_l (1/ω²) U_l δ(ω - k_∥ v_∥ - l ω_c / γ)` with a continuous/smooth mollifier
`δ_ε`. -/
noncomputable def regularizedEmissionKernel (harmonics : Finset ℤ) (omega kPar vPar ωc γ : ℝ)
    (U : ℤ → ℝ) (deltaEps : ℝ → ℝ) : ℝ :=
  ∑ l ∈ harmonics, (1 / omega ^ 2) * U l * deltaEps (omega - kPar * vPar - (l : ℝ) * ωc / γ)

theorem regularizedEmissionKernel_def (harmonics : Finset ℤ) (omega kPar vPar ωc γ : ℝ)
    (U : ℤ → ℝ) (deltaEps : ℝ → ℝ) :
    regularizedEmissionKernel harmonics omega kPar vPar ωc γ U deltaEps =
      ∑ l ∈ harmonics, (1 / omega ^ 2) * U l *
        deltaEps (omega - kPar * vPar - (l : ℝ) * ωc / γ) := by rfl

/-- Nonnegativity of the regularized emission/absorption kernel for nonnegative harmonic weights
`U_l ≥ 0` and nonnegative mollifier `δ_ε ≥ 0`. -/
theorem regularizedEmissionKernel_nonneg {harmonics : Finset ℤ} {omega kPar vPar ωc γ : ℝ}
    {U : ℤ → ℝ} {deltaEps : ℝ → ℝ}
    (hU : ∀ l ∈ harmonics, 0 ≤ U l) (hdelta : ∀ s, 0 ≤ deltaEps s) :
    0 ≤ regularizedEmissionKernel harmonics omega kPar vPar ωc γ U deltaEps := by
  apply Finset.sum_nonneg
  intro l hl
  have h1 : 0 ≤ 1 / omega ^ 2 := by positivity
  exact mul_nonneg (mul_nonneg h1 (hU l hl)) (hdelta _)

/-! ### Averaged weak kinetic system and unconditional conservation (Theorem 1) -/

/-- Axisymmetric particle phase-space coordinate `(p_∥, p_⊥, r) ∈ ℝ × ℝ × ℝ`. -/
abbrev ParticleAxisymmCoord := ℝ × ℝ × ℝ

/-- Axisymmetric canonical plasmon phase-space coordinate `(k_r, q_φ, k_z, r) ∈ ℝ × ℝ × ℝ × ℝ`. -/
abbrev PlasmonAxisymmCoord := ℝ × ℝ × ℝ × ℝ

/-- Solution predicate for the trajectorially averaged weak electron-plasmon kinetic system
(`Eq. (3.11)` in `arXiv:2505.20210v1`) on radial slices: for a particle measure `μ_p` on
`(p_∥, p_⊥)`, plasmon measure `μ_k` on `(k_r, q_φ, k_z)`, and radial measure `μ_r` on `r`,
testing against `φ(p_∥, p_⊥, r)` and `η(k_r, q_φ, k_z, r)` with `{ω, η} = 0` yields the weak
balance equation with shared spatial radius `r`. -/
def SolvesAveragedWeakSystem (μ_p : Measure (ℝ × ℝ)) (μ_k : Measure (ℝ × ℝ × ℝ))
    (μ_r : Measure ℝ) (m c : ℝ) (B : ℝ → ℝ) (disp : ℝ → ℝ → ℝ → ℝ → ℝ)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (f dt_f : ParticleAxisymmCoord → ℝ)
    (N dt_N : PlasmonAxisymmCoord → ℝ) : Prop :=
  ∀ (φ : ParticleAxisymmCoord → ℝ) (η : PlasmonAxisymmCoord → ℝ),
    Integrable (fun p : (ℝ × ℝ) × ℝ ↦ φ (p.1.1, p.1.2, p.2) * dt_f (p.1.1, p.1.2, p.2))
      (μ_p.prod μ_r) →
    Integrable (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        η (q.1.1, q.1.2.1, q.1.2.2, q.2) * dt_N (q.1.1, q.1.2.1, q.1.2.2, q.2))
      (μ_k.prod μ_r) →
    (∀ kr qphi kz r, radialPoissonBracket disp (fun kr' qphi' kz' r' ↦ η (kr', qphi', kz', r'))
      kr qphi kz r = 0) →
    (∫ p : (ℝ × ℝ) × ℝ, φ (p.1.1, p.1.2, p.2) * dt_f (p.1.1, p.1.2, p.2) ∂(μ_p.prod μ_r)) +
      (∫ q : (ℝ × ℝ × ℝ) × ℝ,
        η (q.1.1, q.1.2.1, q.1.2.2, q.2) * dt_N (q.1.1, q.1.2.1, q.1.2.2, q.2) ∂(μ_k.prod μ_r)) =
      ∫ z : ((ℝ × ℝ) × ℝ × ℝ × ℝ) × ℝ,
        (let pPar := z.1.1.1
         let pPerp := z.1.1.2
         let kr := z.1.2.1
         let qphi := z.1.2.2.1
         let kz := z.1.2.2.2
         let r := z.2
         let omega := disp kr qphi kz r
         let kPar := (B r / |B r|) * kz
         (η (kr, qphi, kz, r) * dirOpL m c kPar omega pPar pPerp (relEnergyAxisymm m c) -
            omega * dirOpL m c kPar omega pPar pPerp (fun q₁ q₂ ↦ φ (q₁, q₂, r))) *
          dirOpL m c kPar omega pPar pPerp (fun q₁ q₂ ↦ f (q₁, q₂, r)) *
          N (kr, qphi, kz, r) * B_eps pPar pPerp kr qphi kz r) ∂((μ_p.prod μ_k).prod μ_r)

theorem solvesAveragedWeakSystem_def (μ_p : Measure (ℝ × ℝ)) (μ_k : Measure (ℝ × ℝ × ℝ))
    (μ_r : Measure ℝ) (m c : ℝ) (B : ℝ → ℝ) (disp : ℝ → ℝ → ℝ → ℝ → ℝ)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (f dt_f : ParticleAxisymmCoord → ℝ)
    (N dt_N : PlasmonAxisymmCoord → ℝ) :
    SolvesAveragedWeakSystem μ_p μ_k μ_r m c B disp B_eps f dt_f N dt_N ↔
      ∀ (φ : ParticleAxisymmCoord → ℝ) (η : PlasmonAxisymmCoord → ℝ),
        Integrable (fun p : (ℝ × ℝ) × ℝ ↦ φ (p.1.1, p.1.2, p.2) * dt_f (p.1.1, p.1.2, p.2))
          (μ_p.prod μ_r) →
        Integrable (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
            η (q.1.1, q.1.2.1, q.1.2.2, q.2) * dt_N (q.1.1, q.1.2.1, q.1.2.2, q.2))
          (μ_k.prod μ_r) →
        (∀ kr qphi kz r, radialPoissonBracket disp
            (fun kr' qphi' kz' r' ↦ η (kr', qphi', kz', r')) kr qphi kz r = 0) →
        (∫ p : (ℝ × ℝ) × ℝ, φ (p.1.1, p.1.2, p.2) * dt_f (p.1.1, p.1.2, p.2) ∂(μ_p.prod μ_r)) +
          (∫ q : (ℝ × ℝ × ℝ) × ℝ,
            η (q.1.1, q.1.2.1, q.1.2.2, q.2) * dt_N (q.1.1, q.1.2.1, q.1.2.2, q.2)
              ∂(μ_k.prod μ_r)) =
          ∫ z : ((ℝ × ℝ) × ℝ × ℝ × ℝ) × ℝ,
            (let pPar := z.1.1.1
             let pPerp := z.1.1.2
             let kr := z.1.2.1
             let qphi := z.1.2.2.1
             let kz := z.1.2.2.2
             let r := z.2
             let omega := disp kr qphi kz r
             let kPar := (B r / |B r|) * kz
             (η (kr, qphi, kz, r) * dirOpL m c kPar omega pPar pPerp (relEnergyAxisymm m c) -
                omega * dirOpL m c kPar omega pPar pPerp (fun q₁ q₂ ↦ φ (q₁, q₂, r))) *
              dirOpL m c kPar omega pPar pPerp (fun q₁ q₂ ↦ f (q₁, q₂, r)) *
              N (kr, qphi, kz, r) * B_eps pPar pPerp kr qphi kz r) ∂((μ_p.prod μ_k).prod μ_r) :=
  Iff.rfl

/-- Axial particle momentum observable `p_z = (B(r)/|B(r)|) p_∥` in axisymmetric coordinates. -/
noncomputable def pzAxisymm (B : ℝ → ℝ) (x : ParticleAxisymmCoord) : ℝ :=
  (B x.2.2 / |B x.2.2|) * x.1

/-- Axial plasmon wave-momentum observable `k_z` in axisymmetric canonical coordinates. -/
def kzAxisymm (y : PlasmonAxisymmCoord) : ℝ := y.2.2.1

/-- Particle kinetic energy observable `E(p_∥, p_⊥)` on axisymmetric particle phase space. -/
noncomputable def energyParticleObs (m c : ℝ) (x : ParticleAxisymmCoord) : ℝ :=
  relEnergyAxisymm m c x.1 x.2.1

/-- Plasmon wave-energy observable `ω(k_r, q_φ, k_z, r)` on canonical plasmon phase space. -/
def energyPlasmonObs (disp : ℝ → ℝ → ℝ → ℝ → ℝ) (y : PlasmonAxisymmCoord) : ℝ :=
  disp y.1 y.2.1 y.2.2.1 y.2.2.2

/-- **Theorem 1 (`unconditional_conservation`, `arXiv:2505.20210v1`)**: For any solution `(f, N)`
of the trajectorially averaged weak kinetic system with nonzero axial magnetic field `B(r) e_z` on
`μ_r`-almost every radius and **any** regularized emission/absorption kernel `B_eps`, total mass,
total axial momentum, and total energy are conserved:
1. Mass conservation: `∂_t ((f, 1)_{px} + (N, 0)_{kx}) = 0`
2. Axial momentum conservation: `∂_t ((f, p_z)_{px} + (N, k_z)_{kx}) = 0`
3. Energy conservation: `∂_t ((f, E)_{px} + (N, ω)_{kx}) = 0`. -/
theorem unconditional_conservation {μ_p : Measure (ℝ × ℝ)} {μ_k : Measure (ℝ × ℝ × ℝ)}
    {μ_r : Measure ℝ} {m c : ℝ} {B : ℝ → ℝ} {disp : ℝ → ℝ → ℝ → ℝ → ℝ}
    {B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {f dt_f : ParticleAxisymmCoord → ℝ} {N dt_N : PlasmonAxisymmCoord → ℝ}
    (hB : ∀ᵐ r ∂μ_r, B r ≠ 0)
    (hsol : SolvesAveragedWeakSystem μ_p μ_k μ_r m c B disp B_eps f dt_f N dt_N)
    (hint_mass_f : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ dt_f (p.1.1, p.1.2, p.2)) (μ_p.prod μ_r))
    (hint_pz_f : Integrable
      (fun p : (ℝ × ℝ) × ℝ ↦ pzAxisymm B (p.1.1, p.1.2, p.2) * dt_f (p.1.1, p.1.2, p.2))
      (μ_p.prod μ_r))
    (hint_kz_N : Integrable
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        kzAxisymm (q.1.1, q.1.2.1, q.1.2.2, q.2) * dt_N (q.1.1, q.1.2.1, q.1.2.2, q.2))
      (μ_k.prod μ_r))
    (hint_E_f : Integrable
      (fun p : (ℝ × ℝ) × ℝ ↦
        energyParticleObs m c (p.1.1, p.1.2, p.2) * dt_f (p.1.1, p.1.2, p.2))
      (μ_p.prod μ_r))
    (hint_ω_N : Integrable
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        energyPlasmonObs disp (q.1.1, q.1.2.1, q.1.2.2, q.2) *
          dt_N (q.1.1, q.1.2.1, q.1.2.2, q.2))
      (μ_k.prod μ_r)) :
    ((∫ p : (ℝ × ℝ) × ℝ, 1 * dt_f (p.1.1, p.1.2, p.2) ∂(μ_p.prod μ_r)) +
        (∫ q : (ℝ × ℝ × ℝ) × ℝ, 0 * dt_N (q.1.1, q.1.2.1, q.1.2.2, q.2) ∂(μ_k.prod μ_r)) = 0) ∧
      ((∫ p : (ℝ × ℝ) × ℝ,
          pzAxisymm B (p.1.1, p.1.2, p.2) * dt_f (p.1.1, p.1.2, p.2) ∂(μ_p.prod μ_r)) +
        (∫ q : (ℝ × ℝ × ℝ) × ℝ,
          kzAxisymm (q.1.1, q.1.2.1, q.1.2.2, q.2) * dt_N (q.1.1, q.1.2.1, q.1.2.2, q.2)
            ∂(μ_k.prod μ_r)) = 0) ∧
      ((∫ p : (ℝ × ℝ) × ℝ,
          energyParticleObs m c (p.1.1, p.1.2, p.2) * dt_f (p.1.1, p.1.2, p.2) ∂(μ_p.prod μ_r)) +
        (∫ q : (ℝ × ℝ × ℝ) × ℝ,
          energyPlasmonObs disp (q.1.1, q.1.2.1, q.1.2.2, q.2) *
            dt_N (q.1.1, q.1.2.1, q.1.2.2, q.2) ∂(μ_k.prod μ_r)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hm_f : Integrable (fun p : (ℝ × ℝ) × ℝ ↦
        (1 : ℝ) * dt_f (p.1.1, p.1.2, p.2)) (μ_p.prod μ_r) := by simpa using hint_mass_f
    have hm_N : Integrable (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        (0 : ℝ) * dt_N (q.1.1, q.1.2.1, q.1.2.2, q.2)) (μ_k.prod μ_r) := by simp
    rw [solvesAveragedWeakSystem_def] at hsol
    rw [hsol (fun _ ↦ 1) (fun _ ↦ 0) hm_f hm_N fun _ _ _ _ ↦ radialPoissonBracket_const _ _ _ _ _ _]
    simp
  · rw [solvesAveragedWeakSystem_def] at hsol
    rw [hsol (pzAxisymm B) kzAxisymm hint_pz_f hint_kz_N
      fun kr qphi kz r ↦ radialPoissonBracket_kz disp kr qphi kz r]
    have hae : ∀ᵐ z : ((ℝ × ℝ) × ℝ × ℝ × ℝ) × ℝ ∂((μ_p.prod μ_k).prod μ_r),
        (let pPar := z.1.1.1
         let pPerp := z.1.1.2
         let kr := z.1.2.1
         let qphi := z.1.2.2.1
         let kz := z.1.2.2.2
         let r := z.2
         let omega := disp kr qphi kz r
         let kPar := (B r / |B r|) * kz
         (kzAxisymm (kr, qphi, kz, r) * dirOpL m c kPar omega pPar pPerp (relEnergyAxisymm m c) -
            omega * dirOpL m c kPar omega pPar pPerp (fun q₁ q₂ ↦ pzAxisymm B (q₁, q₂, r))) *
          dirOpL m c kPar omega pPar pPerp (fun q₁ q₂ ↦ f (q₁, q₂, r)) *
          N (kr, qphi, kz, r) * B_eps pPar pPerp kr qphi kz r) = 0 := by
      have hae_r : ∀ᵐ z : ((ℝ × ℝ) × ℝ × ℝ × ℝ) × ℝ ∂((μ_p.prod μ_k).prod μ_r), B z.2 ≠ 0 :=
        Measure.quasiMeasurePreserving_snd.ae hB
      filter_upwards [hae_r] with z hz
      have hcancel := kz_mul_dirOpL_relEnergyAxisymm_sub_omega_mul_dirOpL_pz
        m c z.1.2.2.2 (disp z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) z.1.1.1 z.1.1.2 hz
      change (z.1.2.2.2 * dirOpL m c (B z.2 / |B z.2| * z.1.2.2.2)
          (disp z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) z.1.1.1 z.1.1.2 (relEnergyAxisymm m c) -
          disp z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2 *
            dirOpL m c (B z.2 / |B z.2| * z.1.2.2.2)
              (disp z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) z.1.1.1 z.1.1.2
              (fun q₁ _ ↦ B z.2 / |B z.2| * q₁)) * _ * _ * _ = 0
      rw [hcancel, zero_mul, zero_mul, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  · rw [solvesAveragedWeakSystem_def] at hsol
    rw [hsol (energyParticleObs m c) (energyPlasmonObs disp) hint_E_f hint_ω_N
      fun kr qphi kz r ↦ radialPoissonBracket_self disp kr qphi kz r]
    simp [energyParticleObs, energyPlasmonObs]

end Papers.arxiv_2505_20210
