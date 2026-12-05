module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.Shocks
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2510_04197.ChapmanEnskogCalculus
public import Papers.arxiv_2510_04197.ChapmanEnskogEuler
public import Papers.arxiv_2510_04197.ChapmanEnskogNSF
public import Papers.arxiv_2510_04197.ChapmanEnskogTransport
public import Papers.arxiv_2510_04197.DiscreteQuasiEq
public import Papers.arxiv_2510_04197.GradHermite
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Alternative 2D Hermite Basis, Acoustic/Shock-Vortex Diagnostics, and Thermal Couette Flow

Formalization of the Section 2.3.4 2D second-order trace/traceless Hermite basis and Section 3
validation benchmarks of Strässle, Hosseini, and Karlin (`arXiv:2510.04197v2`):

- **Section 2.3.4 (`_main.tex:929`)**: invertible basis change `hermite2DBasisChange` from
  `{H_xx, H_xy, H_yy}` to `{H_xy, H_xx - H_yy, H_xx + H_yy}`, orthogonality under the
  2D standard Gaussian measure, order-2 Grad expansion (`hermite2D_grad2_expansion`), and
  isolation of trace vs. traceless second moments (`hermite2D_moment_trace_traceless`).
- **Sections 3.1.3 & 3.4.2 (`_main.tex:1139, 1291-1298`)**: CFL time-step bound `cflTimeStep`,
  acoustic perturbation energy `acousticPerturbEnergy`, zero-mean domain-integral nonnegativity,
  initial-condition energy `(1/2) * Lx * cs² * A²`, and exponential decay profile.
- **Section 3.6 (`_main.tex:1429, 1436-1470`)**: shock-vortex non-dimensional time, sound
  pressure and amplitude, vortex Reynolds number, and admissibility for Cases C and G.
- **Section 3.5 (`_main.tex:1332-1406`, `Fig/BoundaryCouette.png`)**: thermal Couette
  dimensionless numbers (`Ma`, `Ec`, `Re`), initial conditions, ghost-node non-equilibrium
  extrapolation boundary conditions (`ghostVelocity_midpoint`, `ghostTemperature_midpoint`,
  `ghostPop_conserved_moments`), the analytical temperature profile `couetteAnalyticTemp` with
  second-order ODE existence and uniqueness, full steady compressible Navier--Stokes--Fourier
  recovery (`couette_solves_steady_nsf`), and witnesses across all 6 paper regimes
  (`Ma ∈ {0.5, 1.2}`, `Ec ∈ {4, 40}`, `Pr ∈ {0.5, 1, 2}`, `γ = 1.4`, `Re = 100`).

## Source notes

- At `_main.tex:929`, the source prints `"contacted moment"` for `"contracted moment"`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2510_04197

/-! ### 1. Alternative 2D second-order Hermite basis (Section 2.3.4, `_main.tex:929`) -/

/-- Alternative 2D second-order Hermite basis `{H_xy, H_xx - H_yy, H_xx + H_yy}` isolating
off-diagonal shear (`k = 0`), diagonal deviatoric (`k = 1`), and trace (`k = 2`) modes
(`_main.tex:929`). -/
def hermite2DBasis (θref : ℝ) (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match k with
  | 0 => hermiteTensor 2 ![0, 1] θref v
  | 1 => hermiteTensor 2 ![0, 0] θref v - hermiteTensor 2 ![1, 1] θref v
  | 2 => hermiteTensor 2 ![0, 0] θref v + hermiteTensor 2 ![1, 1] θref v

theorem hermite2DBasis_def (θref : ℝ) (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    hermite2DBasis θref k v =
      ![hermiteTensor 2 ![0, 1] θref v,
        hermiteTensor 2 ![0, 0] θref v - hermiteTensor 2 ![1, 1] θref v,
        hermiteTensor 2 ![0, 0] θref v + hermiteTensor 2 ![1, 1] θref v] k := by
  fin_cases k
  · exact hermite2DBasis.eq_1 θref v
  · exact hermite2DBasis.eq_2 θref v
  · exact hermite2DBasis.eq_3 θref v

@[simp, grind =]
theorem hermite2DBasis_zero (θref : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    hermite2DBasis θref 0 v = v 0 * v 1 := by
  rw [hermite2DBasis.eq_1, hermiteTensor_two]; simp

@[simp, grind =]
theorem hermite2DBasis_one (θref : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    hermite2DBasis θref 1 v = v 0 ^ 2 - v 1 ^ 2 := by
  rw [hermite2DBasis.eq_2, hermiteTensor_two, hermiteTensor_two]; simp; ring

@[simp, grind =]
theorem hermite2DBasis_two (θref : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    hermite2DBasis θref 2 v = v 0 ^ 2 + v 1 ^ 2 - 2 * θref := by
  rw [hermite2DBasis.eq_3, hermiteTensor_two, hermiteTensor_two]; simp; ring

/-- Change-of-basis matrix mapping `(H_xx, H_xy, H_yy)` to `(H_xy, H_xx - H_yy, H_xx + H_yy)`. -/
def hermite2DBasisMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, -1; 1, 0, 1]

theorem hermite2DBasisMatrix_def :
    hermite2DBasisMatrix = !![0, 1, 0; 1, 0, -1; 1, 0, 1] :=
  hermite2DBasisMatrix.eq_1

/-- Inverse change-of-basis matrix mapping `(H_xy, H_xx - H_yy, H_xx + H_yy)` back to
`(H_xx, H_xy, H_yy)`. -/
def hermite2DBasisInvMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1 / 2, 1 / 2; 1, 0, 0; 0, -1 / 2, 1 / 2]

theorem hermite2DBasisInvMatrix_def :
    hermite2DBasisInvMatrix = !![0, 1 / 2, 1 / 2; 1, 0, 0; 0, -1 / 2, 1 / 2] :=
  hermite2DBasisInvMatrix.eq_1

/-- Invertibility and determinant `-2` of `hermite2DBasisMatrix`. -/
theorem hermite2DBasisMatrix_mul_inv :
    hermite2DBasisMatrix * hermite2DBasisInvMatrix = 1 ∧
    hermite2DBasisInvMatrix * hermite2DBasisMatrix = 1 ∧
    hermite2DBasisMatrix.det = -2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermite2DBasisMatrix_def, hermite2DBasisInvMatrix_def,
        Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermite2DBasisMatrix_def, hermite2DBasisInvMatrix_def,
        Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [hermite2DBasisMatrix_def, Matrix.det_fin_three]; norm_num

/-- Linear isomorphism on `Fin 3 → ℝ` implementing the 2D second-order Hermite basis change. -/
def hermite2DBasisChange : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := hermite2DBasisMatrix.mulVec
  invFun := hermite2DBasisInvMatrix.mulVec
  map_add' := Matrix.mulVec_add hermite2DBasisMatrix
  map_smul' c x := Matrix.mulVec_smul hermite2DBasisMatrix c x
  left_inv x := by
    rw [Matrix.mulVec_mulVec, hermite2DBasisMatrix_mul_inv.2.1, Matrix.one_mulVec]
  right_inv x := by
    rw [Matrix.mulVec_mulVec, hermite2DBasisMatrix_mul_inv.1, Matrix.one_mulVec]

theorem hermite2DBasisChange_def (x : Fin 3 → ℝ) :
    hermite2DBasisChange x = hermite2DBasisMatrix.mulVec x := by
  rw [hermite2DBasisChange.eq_1]; rfl

@[simp, grind =]
theorem hermite2DBasisChange_apply (x : Fin 3 → ℝ) :
    hermite2DBasisChange x = hermite2DBasisMatrix.mulVec x := by
  rw [hermite2DBasisChange.eq_1]; rfl

@[simp, grind =]
theorem hermite2DBasisChange_symm_apply (x : Fin 3 → ℝ) :
    hermite2DBasisChange.symm x = hermite2DBasisInvMatrix.mulVec x := by
  rw [hermite2DBasisChange.eq_1]; rfl

/-- `hermite2DBasis` is the image of `(H_xx, H_xy, H_yy)` under `hermite2DBasisChange`. -/
theorem hermite2DBasis_eq_mulVec (θref : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (fun k ↦ hermite2DBasis θref k v) =
      hermite2DBasisChange ![hermiteTensor 2 ![0, 0] θref v,
        hermiteTensor 2 ![0, 1] θref v, hermiteTensor 2 ![1, 1] θref v] := by
  ext k
  fin_cases k
  · simp [hermite2DBasis_def, hermite2DBasisMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · simp [hermite2DBasis_def, hermite2DBasisMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · simp [hermite2DBasis_def, hermite2DBasisMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private lemma integrable_pow_mul_pow_pi (a b : ℕ) :
    Integrable (fun y : Fin 2 → ℝ ↦ y 0 ^ a * y 1 ^ b)
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x ^ a else x ^ b
  have hf : ∀ i : Fin 2, Integrable (f i) (gaussianReal 0 1) := fun i ↦ by
    fin_cases i
    · simpa [f] using TauCeti.integrable_pow_gaussianReal 0 1 a
    · simpa [f] using TauCeti.integrable_pow_gaussianReal 0 1 b
  exact (Integrable.fintype_prod hf).congr (Eventually.of_forall fun y ↦ by
    simp [Fin.prod_univ_two, f])

private lemma hermite2_tensor_prod_integrable (idx₁ idx₂ : Fin 2 → Fin 2) :
    Integrable (fun y : Fin 2 → ℝ ↦
      MvPolynomial.eval y (hermitePolyTensor 2 idx₁ 1) *
        MvPolynomial.eval y (hermitePolyTensor 2 idx₂ 1))
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  have hev : ∀ (idx : Fin 2 → Fin 2) (y : Fin 2 → ℝ),
      MvPolynomial.eval y (hermitePolyTensor 2 idx 1) =
        y (idx 0) * y (idx 1) - (if idx 0 = idx 1 then (1 : ℝ) else 0) := fun idx y ↦ by
    have hidx : ![idx 0, idx 1] = idx := by ext i; fin_cases i <;> rfl
    rw [← hidx, hermitePolyTensor_two]
    simp
  simp_rw [hev]
  have hpow : ∀ (α : Fin 2) (y : Fin 2 → ℝ),
      y α = y 0 ^ (if α = 0 then 1 else 0) * y 1 ^ (if α = 1 then 1 else 0) := fun α y ↦ by
    fin_cases α <;> simp
  have hterm : ∀ α β γ δ : Fin 2,
      Integrable (fun y : Fin 2 → ℝ ↦ y α * y β * (y γ * y δ))
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := fun α β γ δ ↦ by
    let a : ℕ := (if α = 0 then 1 else 0) + (if β = 0 then 1 else 0) +
      (if γ = 0 then 1 else 0) + (if δ = 0 then 1 else 0)
    let b : ℕ := (if α = 1 then 1 else 0) + (if β = 1 then 1 else 0) +
      (if γ = 1 then 1 else 0) + (if δ = 1 then 1 else 0)
    refine (integrable_pow_mul_pow_pi a b).congr (Eventually.of_forall fun y ↦ ?_)
    conv_rhs => dsimp only; rw [hpow α y, hpow β y, hpow γ y, hpow δ y]
    dsimp [a, b]; simp only [pow_add]; ring
  have h2 : ∀ α β : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ y α * y β)
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := fun α β ↦ by
    let a : ℕ := (if α = 0 then 1 else 0) + (if β = 0 then 1 else 0)
    let b : ℕ := (if α = 1 then 1 else 0) + (if β = 1 then 1 else 0)
    refine (integrable_pow_mul_pow_pi a b).congr (Eventually.of_forall fun y ↦ ?_)
    conv_rhs => dsimp only; rw [hpow α y, hpow β y]
    dsimp [a, b]; simp only [pow_add]; ring
  have hc : Integrable (fun _ : Fin 2 → ℝ ↦ (1 : ℝ))
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := integrable_const 1
  have hcomb : Integrable (fun y : Fin 2 → ℝ ↦
      y (idx₁ 0) * y (idx₁ 1) * (y (idx₂ 0) * y (idx₂ 1)) -
        (if idx₂ 0 = idx₂ 1 then (1 : ℝ) else 0) * (y (idx₁ 0) * y (idx₁ 1)) -
        (if idx₁ 0 = idx₁ 1 then (1 : ℝ) else 0) * (y (idx₂ 0) * y (idx₂ 1)) +
        (if idx₁ 0 = idx₁ 1 then (1 : ℝ) else 0) *
          (if idx₂ 0 = idx₂ 1 then (1 : ℝ) else 0) * (1 : ℝ))
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) :=
    (((hterm _ _ _ _).sub ((h2 _ _).const_mul _)).sub ((h2 _ _).const_mul _)).add
      (hc.const_mul _)
  exact hcomb.congr (Eventually.of_forall fun y ↦ by ring)

private lemma perm_fin2_sum (f : Equiv.Perm (Fin 2) → ℝ) :
    ∑ σ : Equiv.Perm (Fin 2), f σ = f 1 + f (Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0
    · left; ext i
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp [h0]
      · rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1
        · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
        · simp [h1]
    · right; ext i
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp [h0]
      · rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1
        · simp [h1]
        · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h; have := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h; simp at this
  rw [huniv, Finset.sum_pair hne]

private lemma integral_lincomb_H2 (a b c a' b' c' : ℝ) :
    let H00 : (Fin 2 → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y (hermitePolyTensor 2 ![0, 0] 1)
    let H01 : (Fin 2 → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y (hermitePolyTensor 2 ![0, 1] 1)
    let H11 : (Fin 2 → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y (hermitePolyTensor 2 ![1, 1] 1)
    ∫ y : Fin 2 → ℝ,
        (a * H00 y + b * H01 y + c * H11 y) * (a' * H00 y + b' * H01 y + c' * H11 y)
      ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      2 * a * a' + b * b' + 2 * c * c' := by
  intro H00 H01 H11
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hI : ∀ idx₁ idx₂ : Fin 2 → Fin 2,
      ∫ y : Fin 2 → ℝ,
          MvPolynomial.eval y (hermitePolyTensor 2 idx₁ 1) *
            MvPolynomial.eval y (hermitePolyTensor 2 idx₂ 1) ∂μ =
        (if idx₁ 0 = idx₂ 0 then (1 : ℝ) else 0) * (if idx₁ 1 = idx₂ 1 then (1 : ℝ) else 0) +
          (if idx₁ 0 = idx₂ 1 then (1 : ℝ) else 0) * (if idx₁ 1 = idx₂ 0 then (1 : ℝ) else 0) :=
    fun idx₁ idx₂ ↦ by
      rw [hermitePolyTensor_integral_pi idx₁ idx₂, perm_fin2_sum, Fin.prod_univ_two,
        Fin.prod_univ_two]
      by_cases h0 : idx₁ 0 = idx₂ 0 <;> by_cases h1 : idx₁ 1 = idx₂ 1 <;> simp [h0, h1]
  have h00_00 : ∫ y, H00 y * H00 y ∂μ = 2 := by rw [hI ![0, 0] ![0, 0]]; norm_num
  have h01_01 : ∫ y, H01 y * H01 y ∂μ = 1 := by rw [hI ![0, 1] ![0, 1]]; norm_num
  have h11_11 : ∫ y, H11 y * H11 y ∂μ = 2 := by rw [hI ![1, 1] ![1, 1]]; norm_num
  have h00_11 : ∫ y, H00 y * H11 y ∂μ = 0 := by rw [hI ![0, 0] ![1, 1]]; norm_num
  have h01_00 : ∫ y, H01 y * H00 y ∂μ = 0 := by rw [hI ![0, 1] ![0, 0]]; norm_num
  have h01_11 : ∫ y, H01 y * H11 y ∂μ = 0 := by rw [hI ![0, 1] ![1, 1]]; norm_num
  have h11_00 : ∫ y, H11 y * H00 y ∂μ = 0 := by simpa [mul_comm] using h00_11
  have h00_01 : ∫ y, H00 y * H01 y ∂μ = 0 := by simpa [mul_comm] using h01_00
  have h11_01 : ∫ y, H11 y * H01 y ∂μ = 0 := by simpa [mul_comm] using h01_11
  have t : ∀ (r : ℝ) (idx₁ idx₂ : Fin 2 → Fin 2),
      Integrable (fun y : Fin 2 → ℝ ↦ r * (MvPolynomial.eval y (hermitePolyTensor 2 idx₁ 1) *
        MvPolynomial.eval y (hermitePolyTensor 2 idx₂ 1))) μ :=
    fun r idx₁ idx₂ ↦ (hermite2_tensor_prod_integrable idx₁ idx₂).const_mul r
  have hrew : (fun y : Fin 2 → ℝ ↦
      (a * H00 y + b * H01 y + c * H11 y) * (a' * H00 y + b' * H01 y + c' * H11 y)) =
      fun y ↦
        (((a * a') * (H00 y * H00 y) + (a * b') * (H00 y * H01 y) +
          (a * c') * (H00 y * H11 y)) +
        ((b * a') * (H01 y * H00 y) + (b * b') * (H01 y * H01 y) +
          (b * c') * (H01 y * H11 y))) +
        ((c * a') * (H11 y * H00 y) + (c * b') * (H11 y * H01 y) +
          (c * c') * (H11 y * H11 y)) := by
    ext y; ring
  have int3 : ∀ {f g h : (Fin 2 → ℝ) → ℝ},
      Integrable f μ → Integrable g μ → Integrable h μ →
      ∫ y, f y + g y + h y ∂μ = (∫ y, f y ∂μ) + (∫ y, g y ∂μ) + (∫ y, h y ∂μ) :=
    fun {f g h} hf hg hh ↦ by
      have hfg : Integrable (fun y ↦ f y + g y) μ := hf.add hg
      rw [integral_add hfg hh, integral_add hf hg]
  have i1 : Integrable (fun y ↦ (a * a') * (H00 y * H00 y) + (a * b') * (H00 y * H01 y) +
      (a * c') * (H00 y * H11 y)) μ :=
    ((t (a * a') ![0, 0] ![0, 0]).add (t (a * b') ![0, 0] ![0, 1])).add
      (t (a * c') ![0, 0] ![1, 1])
  have i2 : Integrable (fun y ↦ (b * a') * (H01 y * H00 y) + (b * b') * (H01 y * H01 y) +
      (b * c') * (H01 y * H11 y)) μ :=
    ((t (b * a') ![0, 1] ![0, 0]).add (t (b * b') ![0, 1] ![0, 1])).add
      (t (b * c') ![0, 1] ![1, 1])
  have i3 : Integrable (fun y ↦ (c * a') * (H11 y * H00 y) + (c * b') * (H11 y * H01 y) +
      (c * c') * (H11 y * H11 y)) μ :=
    ((t (c * a') ![1, 1] ![0, 0]).add (t (c * b') ![1, 1] ![0, 1])).add
      (t (c * c') ![1, 1] ![1, 1])
  rw [hrew, int3 i1 i2 i3,
    int3 (t (a * a') ![0, 0] ![0, 0]) (t (a * b') ![0, 0] ![0, 1]) (t (a * c') ![0, 0] ![1, 1]),
    int3 (t (b * a') ![0, 1] ![0, 0]) (t (b * b') ![0, 1] ![0, 1]) (t (b * c') ![0, 1] ![1, 1]),
    int3 (t (c * a') ![1, 1] ![0, 0]) (t (c * b') ![1, 1] ![0, 1]) (t (c * c') ![1, 1] ![1, 1])]
  simp only [integral_const_mul]
  change (a * a' * ∫ y, H00 y * H00 y ∂μ) + (a * b' * ∫ y, H00 y * H01 y ∂μ) +
      (a * c' * ∫ y, H00 y * H11 y ∂μ) +
      ((b * a' * ∫ y, H01 y * H00 y ∂μ) + (b * b' * ∫ y, H01 y * H01 y ∂μ) +
        (b * c' * ∫ y, H01 y * H11 y ∂μ)) +
      ((c * a' * ∫ y, H11 y * H00 y ∂μ) + (c * b' * ∫ y, H11 y * H01 y ∂μ) +
        (c * c' * ∫ y, H11 y * H11 y ∂μ)) = _
  rw [h00_00, h00_01, h00_11, h01_00, h01_01, h01_11, h11_00, h11_01, h11_11]
  ring

/-- Weighted Gaussian orthogonality of `hermite2DBasis` at `θref = 1` with squared norms
`![1, 4, 4]` (`_main.tex:929, 2435`). -/
theorem hermite2DBasis_orthogonality_pi (j k : Fin 3) :
    ∫ y : Fin 2 → ℝ,
        hermite2DBasis 1 j (WithLp.toLp 2 y) * hermite2DBasis 1 k (WithLp.toLp 2 y)
      ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      if j = k then ![1, 4, 4] j else 0 := by
  let coeff : Fin 3 → ℝ × ℝ × ℝ := ![⟨0, 1, 0⟩, ⟨1, 0, -1⟩, ⟨1, 0, 1⟩]
  let H00 : (Fin 2 → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y (hermitePolyTensor 2 ![0, 0] 1)
  let H01 : (Fin 2 → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y (hermitePolyTensor 2 ![0, 1] 1)
  let H11 : (Fin 2 → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y (hermitePolyTensor 2 ![1, 1] 1)
  have hB : ∀ m : Fin 3, ∀ y : Fin 2 → ℝ,
      hermite2DBasis 1 m (WithLp.toLp 2 y) =
        (coeff m).1 * H00 y + (coeff m).2.1 * H01 y + (coeff m).2.2 * H11 y
    | 0, y => by
      simp only [hermite2DBasis_zero, H00, H01, H11, hermitePolyTensor_two]; simp [coeff]
    | 1, y => by
      simp only [hermite2DBasis_one, H00, H01, H11, hermitePolyTensor_two]; simp [coeff]; ring
    | 2, y => by
      simp only [hermite2DBasis_two, H00, H01, H11, hermitePolyTensor_two]; simp [coeff]; ring
  have hrew : (fun y : Fin 2 → ℝ ↦
      hermite2DBasis 1 j (WithLp.toLp 2 y) * hermite2DBasis 1 k (WithLp.toLp 2 y)) = fun y ↦
        ((coeff j).1 * H00 y + (coeff j).2.1 * H01 y + (coeff j).2.2 * H11 y) *
        ((coeff k).1 * H00 y + (coeff k).2.1 * H01 y + (coeff k).2.2 * H11 y) := by
    ext y; rw [hB j y, hB k y]
  rw [hrew, integral_lincomb_H2]
  fin_cases j <;> fin_cases k <;> norm_num [coeff]

/-- Rewriting the 2D second-order Grad contraction `∑ α β, a_{αβ} H_{αβ}` in
`hermite2DBasis` (`_main.tex:929`). -/
theorem hermite2D_grad2_expansion (a : Fin 2 → Fin 2 → ℝ) (hsym : a 0 1 = a 1 0)
    (θref : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : Fin 2, ∑ β : Fin 2, a α β * hermiteTensor 2 ![α, β] θref v =
      (2 * a 0 1) * hermite2DBasis θref 0 v +
      ((a 0 0 - a 1 1) / 2) * hermite2DBasis θref 1 v +
      ((a 0 0 + a 1 1) / 2) * hermite2DBasis θref 2 v := by
  simp only [Fin.sum_univ_two, hermiteTensor_two, hermite2DBasis_zero, hermite2DBasis_one,
    hermite2DBasis_two, hsym]
  norm_num; ring

/-- Moment separation in `hermite2DBasis` (`_main.tex:929`): the shear and deviatoric
coefficients depend solely on the traceless second moment (`M₂_{01}` and `M₂_{00} - tr M₂ / 2`),
whereas the trace coefficient isolates `tr M₂ - 2 θref M₀` (the Split-II `Pr > 1` trace-fix
target). -/
theorem hermite2D_moment_trace_traceless {M : (k : ℕ) → (Fin k → Fin 2) → ℝ}
    (hM : IsSymmetricMoments M 2) (θref : ℝ) :
    let a : Fin 2 → Fin 2 → ℝ := fun α β ↦ hermiteCoeffFromMoments M 2 ![α, β] θref
    let trM2 : ℝ := M 2 ![0, 0] + M 2 ![1, 1]
    a 0 1 = a 1 0 ∧
    2 * a 0 1 = 2 * M 2 ![0, 1] ∧
    (a 0 0 - a 1 1) / 2 = M 2 ![0, 0] - trM2 / 2 ∧
    (a 0 0 + a 1 1) / 2 = (trM2 - 2 * θref * M 0 ![]) / 2 := by
  intro a trM2
  have ha01 : a 0 1 = M 2 ![0, 1] := by
    dsimp [a]; rw [hermiteCoeffFromMoments_two hM 0 1 θref]; simp
  have ha10 : a 1 0 = M 2 ![1, 0] := by
    dsimp [a]; rw [hermiteCoeffFromMoments_two hM 1 0 θref]; simp
  have ha00 : a 0 0 = M 2 ![0, 0] - θref * M 0 ![] := by
    dsimp [a]; rw [hermiteCoeffFromMoments_two hM 0 0 θref, hermiteCoeffFromMoments_zero]; simp
  have ha11 : a 1 1 = M 2 ![1, 1] - θref * M 0 ![] := by
    dsimp [a]; rw [hermiteCoeffFromMoments_two hM 1 1 θref, hermiteCoeffFromMoments_zero]; simp
  have hperm : M 2 ![0, 1] = M 2 ![1, 0] := by
    have h01 : (![1, 0] : Fin 2 → Fin 2) ∘ Equiv.swap (0 : Fin 2) 1 = ![0, 1] := by
      ext i; fin_cases i <;> rfl
    rw [← h01]
    exact (IsSymmetricMoments_def M 2).mp hM 2 le_rfl (Equiv.swap 0 1) ![1, 0]
  refine ⟨by rw [ha01, ha10, hperm], by rw [ha01], ?_, ?_⟩
  · rw [ha00, ha11]; dsimp [trM2]; ring
  · rw [ha00, ha11]; dsimp [trM2]; ring

/-! ### 2. CFL time step and acoustic perturbation energy (Secs. 3.1.3 & 3.4.2) -/

/-- CFL time step `δt = min(δx, δy) / (‖u‖ + c_s) * CFL` (`_main.tex:1139`, Sec. 3.1.3). -/
def cflTimeStep {d : ℕ} (dx dy : ℝ) (u : EuclideanSpace ℝ (Fin d)) (cs cfl : ℝ) : ℝ :=
  (min dx dy / (‖u‖ + cs)) * cfl

theorem cflTimeStep_def {d : ℕ} (dx dy : ℝ) (u : EuclideanSpace ℝ (Fin d)) (cs cfl : ℝ) :
    cflTimeStep dx dy u cs cfl = (min dx dy / (‖u‖ + cs)) * cfl :=
  cflTimeStep.eq_1 dx dy u cs cfl

@[simp, grind =]
theorem cflTimeStep_apply {d : ℕ} (dx dy : ℝ) (u : EuclideanSpace ℝ (Fin d)) (cs cfl : ℝ) :
    cflTimeStep dx dy u cs cfl = (min dx dy / (‖u‖ + cs)) * cfl :=
  cflTimeStep.eq_1 dx dy u cs cfl

theorem cflTimeStep_pos {d : ℕ} {dx dy cs cfl : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hcs : 0 < cs) (hcfl : 0 < cfl) (u : EuclideanSpace ℝ (Fin d)) :
    0 < cflTimeStep dx dy u cs cfl := by
  rw [cflTimeStep_apply]
  have hmin : 0 < min dx dy := lt_min hdx hdy
  have hden : 0 < ‖u‖ + cs := add_pos_of_nonneg_of_pos (norm_nonneg u) hcs
  positivity

theorem cflTimeStep_le_stationary {d : ℕ} {dx dy cs cfl : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hcs : 0 < cs) (hcfl : 0 ≤ cfl) (u : EuclideanSpace ℝ (Fin d)) :
    cflTimeStep dx dy u cs cfl ≤ (min dx dy / cs) * cfl := by
  rw [cflTimeStep_apply]
  have hmin : 0 ≤ min dx dy := (lt_min hdx hdy).le
  have hden : cs ≤ ‖u‖ + cs := le_add_of_nonneg_left (norm_nonneg u)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hmin hcs hden) hcfl

/-- Acoustic perturbation energy `E'(x) = u_x² + u_y² - u₀² + c_s² (ρ - ρ₀)²`
(`_main.tex:1294`). -/
def acousticPerturbEnergy (u : EuclideanSpace ℝ (Fin 2)) (u₀ cs ρ ρ₀ : ℝ) : ℝ :=
  u 0 ^ 2 + u 1 ^ 2 - u₀ ^ 2 + cs ^ 2 * (ρ - ρ₀) ^ 2

theorem acousticPerturbEnergy_def (u : EuclideanSpace ℝ (Fin 2)) (u₀ cs ρ ρ₀ : ℝ) :
    acousticPerturbEnergy u u₀ cs ρ ρ₀ =
      u 0 ^ 2 + u 1 ^ 2 - u₀ ^ 2 + cs ^ 2 * (ρ - ρ₀) ^ 2 :=
  acousticPerturbEnergy.eq_1 u u₀ cs ρ ρ₀

@[simp, grind =]
theorem acousticPerturbEnergy_apply (u : EuclideanSpace ℝ (Fin 2)) (u₀ cs ρ ρ₀ : ℝ) :
    acousticPerturbEnergy u u₀ cs ρ ρ₀ =
      u 0 ^ 2 + u 1 ^ 2 - u₀ ^ 2 + cs ^ 2 * (ρ - ρ₀) ^ 2 :=
  acousticPerturbEnergy.eq_1 u u₀ cs ρ ρ₀

theorem acousticPerturbEnergy_eq_norm_sq (u : EuclideanSpace ℝ (Fin 2)) (u₀ cs ρ ρ₀ : ℝ) :
    acousticPerturbEnergy u u₀ cs ρ ρ₀ = ‖u‖ ^ 2 - u₀ ^ 2 + cs ^ 2 * (ρ - ρ₀) ^ 2 := by
  rw [acousticPerturbEnergy_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- For any zero-mean velocity fluctuation `∫₀^{Lx} (u_x - u₀) dx = 0`, the domain integral of
`acousticPerturbEnergy` equals the positive semidefinite quadratic fluctuation integral. -/
theorem acousticPerturbEnergy_integral_nonneg {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ → ℝ} {u₀ cs ρ₀ Lx : ℝ} (hLx : 0 ≤ Lx)
    (hu0 : IntervalIntegrable (fun x ↦ u x 0) volume 0 Lx)
    (hu0_sq : IntervalIntegrable (fun x ↦ u x 0 ^ 2) volume 0 Lx)
    (hu1_sq : IntervalIntegrable (fun x ↦ u x 1 ^ 2) volume 0 Lx)
    (hρ_sq : IntervalIntegrable (fun x ↦ (ρ x - ρ₀) ^ 2) volume 0 Lx)
    (hmean : ∫ x in (0 : ℝ)..Lx, (u x 0 - u₀) = 0) :
    (∫ x in (0 : ℝ)..Lx, acousticPerturbEnergy (u x) u₀ cs (ρ x) ρ₀) =
      ∫ x in (0 : ℝ)..Lx, ((u x 0 - u₀) ^ 2 + u x 1 ^ 2 + cs ^ 2 * (ρ x - ρ₀) ^ 2) ∧
    0 ≤ ∫ x in (0 : ℝ)..Lx, acousticPerturbEnergy (u x) u₀ cs (ρ x) ρ₀ := by
  have hc : IntervalIntegrable (fun _ : ℝ ↦ u₀ ^ 2) volume 0 Lx := intervalIntegrable_const
  have hu0_diff : IntervalIntegrable (fun x ↦ u x 0 - u₀) volume 0 Lx :=
    hu0.sub intervalIntegrable_const
  have hquad_int : IntervalIntegrable
      (fun x ↦ (u x 0 - u₀) ^ 2 + u x 1 ^ 2 + cs ^ 2 * (ρ x - ρ₀) ^ 2) volume 0 Lx := by
    have h1 : IntervalIntegrable (fun x ↦ u x 0 ^ 2 - 2 * u₀ * u x 0 + u₀ ^ 2) volume 0 Lx :=
      (hu0_sq.sub (hu0.const_mul (2 * u₀))).add hc
    have h1' : IntervalIntegrable (fun x ↦ (u x 0 - u₀) ^ 2) volume 0 Lx :=
      h1.congr fun x _ ↦ by ring
    exact (h1'.add hu1_sq).add (hρ_sq.const_mul (cs ^ 2))
  have hlin_int : IntervalIntegrable (fun x ↦ 2 * u₀ * (u x 0 - u₀)) volume 0 Lx :=
    hu0_diff.const_mul (2 * u₀)
  have heq : (∫ x in (0 : ℝ)..Lx, acousticPerturbEnergy (u x) u₀ cs (ρ x) ρ₀) =
      ∫ x in (0 : ℝ)..Lx, ((u x 0 - u₀) ^ 2 + u x 1 ^ 2 + cs ^ 2 * (ρ x - ρ₀) ^ 2) := by
    have hsplit : (fun x ↦ acousticPerturbEnergy (u x) u₀ cs (ρ x) ρ₀) = fun x ↦
        ((u x 0 - u₀) ^ 2 + u x 1 ^ 2 + cs ^ 2 * (ρ x - ρ₀) ^ 2) +
          2 * u₀ * (u x 0 - u₀) := by
      ext x; rw [acousticPerturbEnergy_apply]; ring
    rw [hsplit, intervalIntegral.integral_add hquad_int hlin_int,
      intervalIntegral.integral_const_mul, hmean, mul_zero, add_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact intervalIntegral.integral_nonneg hLx fun x _ ↦ by positivity

/-- Domain integral of `acousticPerturbEnergy` for the acoustic initial condition
`u = (u₀, 0)`, `ρ(x) = ρ₀ + A sin(2π x / Lx)` (`_main.tex:1291, 1294`). -/
theorem acousticPerturbEnergy_ic_integral (u₀ cs ρ₀ A : ℝ) {Lx : ℝ} (hLx : 0 < Lx) :
    ∫ x in (0 : ℝ)..Lx,
        acousticPerturbEnergy (WithLp.toLp 2 ![u₀, 0]) u₀ cs
          (ρ₀ + A * Real.sin (2 * Real.pi * x / Lx)) ρ₀ =
      (1 / 2 : ℝ) * Lx * cs ^ 2 * A ^ 2 := by
  have hrew : (fun x : ℝ ↦ acousticPerturbEnergy (WithLp.toLp 2 ![u₀, 0]) u₀ cs
      (ρ₀ + A * Real.sin (2 * Real.pi * x / Lx)) ρ₀) = fun x ↦
      (cs ^ 2 * A ^ 2) * Real.sin ((2 * Real.pi / Lx) * x) ^ 2 := by
    ext x
    rw [acousticPerturbEnergy_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show 2 * Real.pi * x / Lx = (2 * Real.pi / Lx) * x by ring]
    ring
  have hc_ne : 2 * Real.pi / Lx ≠ 0 := by positivity
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y ↦ Real.sin y ^ 2) hc_ne, smul_eq_mul,
    mul_zero, show (2 * Real.pi / Lx) * Lx = 2 * Real.pi by field_simp [hLx.ne'],
    integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_two_pi, zero_mul, sub_zero]
  field_simp [hLx.ne', Real.pi_ne_zero]
  ring

/-- Exponential damping profile `E'(t) = E₀ exp(-4π² ν_e t / Lx²)` (`_main.tex:1296`). -/
def acousticDecayProfile (E₀ νₑ Lx t : ℝ) : ℝ :=
  E₀ * Real.exp (-(4 * Real.pi ^ 2 * νₑ / Lx ^ 2) * t)

theorem acousticDecayProfile_def (E₀ νₑ Lx t : ℝ) :
    acousticDecayProfile E₀ νₑ Lx t =
      E₀ * Real.exp (-(4 * Real.pi ^ 2 * νₑ / Lx ^ 2) * t) :=
  acousticDecayProfile.eq_1 E₀ νₑ Lx t

@[simp, grind =]
theorem acousticDecayProfile_apply (E₀ νₑ Lx t : ℝ) :
    acousticDecayProfile E₀ νₑ Lx t =
      E₀ * Real.exp (-(4 * Real.pi ^ 2 * νₑ / Lx ^ 2) * t) :=
  acousticDecayProfile.eq_1 E₀ νₑ Lx t

theorem acousticDecayProfile_zero (E₀ νₑ Lx : ℝ) :
    acousticDecayProfile E₀ νₑ Lx 0 = E₀ := by
  rw [acousticDecayProfile_apply, mul_zero, Real.exp_zero, mul_one]

theorem hasDerivAt_acousticDecayProfile (E₀ νₑ Lx t : ℝ) :
    HasDerivAt (acousticDecayProfile E₀ νₑ Lx)
      (-(4 * Real.pi ^ 2 * νₑ / Lx ^ 2) * acousticDecayProfile E₀ νₑ Lx t) t := by
  let k : ℝ := -(4 * Real.pi ^ 2 * νₑ / Lx ^ 2)
  have hd := (((hasDerivAt_id t).const_mul k).congr_deriv (mul_one k)).exp.const_mul E₀
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    rw [acousticDecayProfile_apply]; rfl)).congr_deriv ?_
  rw [acousticDecayProfile_apply]; dsimp [k]; ring

theorem deriv_acousticDecayProfile (E₀ νₑ Lx t : ℝ) :
    deriv (acousticDecayProfile E₀ νₑ Lx) t =
      -(4 * Real.pi ^ 2 * νₑ / Lx ^ 2) * acousticDecayProfile E₀ νₑ Lx t :=
  (hasDerivAt_acousticDecayProfile E₀ νₑ Lx t).deriv

/-! ### 3. Shock-vortex sound pressure and Cases C/G admissibility (Section 3.6) -/

/-- Non-dimensional acoustic interaction time `t* = t c_{s,l} / r_v` (`_main.tex:1442`). -/
def svNonDimTime (t csl rv : ℝ) : ℝ := t * csl / rv
theorem svNonDimTime_def (t csl rv : ℝ) : svNonDimTime t csl rv = t * csl / rv :=
  svNonDimTime.eq_1 t csl rv
@[simp, grind =]
theorem svNonDimTime_apply (t csl rv : ℝ) : svNonDimTime t csl rv = t * csl / rv :=
  svNonDimTime.eq_1 t csl rv

/-- Sound pressure `p_Sound = p / p_r - 1` (`_main.tex:1442`). -/
def soundPressure (p pr : ℝ) : ℝ := p / pr - 1
theorem soundPressure_def (p pr : ℝ) : soundPressure p pr = p / pr - 1 :=
  soundPressure.eq_1 p pr
@[simp, grind =]
theorem soundPressure_apply (p pr : ℝ) : soundPressure p pr = p / pr - 1 :=
  soundPressure.eq_1 p pr

/-- Sound pressure amplitude `p_{Sound,Amp} = (p₂ - p₁) / p_r` (`_main.tex:1470`). -/
def soundPressureAmp (p₁ p₂ pr : ℝ) : ℝ := (p₂ - p₁) / pr
theorem soundPressureAmp_def (p₁ p₂ pr : ℝ) : soundPressureAmp p₁ p₂ pr = (p₂ - p₁) / pr :=
  soundPressureAmp.eq_1 p₁ p₂ pr
@[simp, grind =]
theorem soundPressureAmp_apply (p₁ p₂ pr : ℝ) :
    soundPressureAmp p₁ p₂ pr = (p₂ - p₁) / pr :=
  soundPressureAmp.eq_1 p₁ p₂ pr

/-- Vortex Reynolds number `Re_v = ρ_l c_{s,l} r_v / μ` (`_main.tex:1429`). -/
def vortexReynolds (ρl csl rv μ : ℝ) : ℝ := ρl * csl * rv / μ
theorem vortexReynolds_def (ρl csl rv μ : ℝ) :
    vortexReynolds ρl csl rv μ = ρl * csl * rv / μ :=
  vortexReynolds.eq_1 ρl csl rv μ

@[simp, grind =]
theorem vortexReynolds_apply (ρl csl rv μ : ℝ) :
    vortexReynolds ρl csl rv μ = ρl * csl * rv / μ :=
  vortexReynolds.eq_1 ρl csl rv μ

theorem soundPressure_bg {pr : ℝ} (hpr : pr ≠ 0) : soundPressure pr pr = 0 := by
  rw [soundPressure_apply, div_self hpr, sub_self]

theorem pressure_eq_of_soundPressure (p : ℝ) {pr : ℝ} (hpr : pr ≠ 0) :
    p = pr * (1 + soundPressure p pr) := by
  rw [soundPressure_apply]; field_simp [hpr]; ring

theorem soundPressureAmp_eq_sub (p₁ p₂ pr : ℝ) :
    soundPressureAmp p₁ p₂ pr = soundPressure p₂ pr - soundPressure p₁ pr := by
  rw [soundPressureAmp_apply, soundPressure_apply, soundPressure_apply]; ring

/-- Shock admissibility (`0 < p_r`, `IsRankineHugoniotJump`, `IsLaxOneShock`) and uniform vortex
positivity across `ℝ²` for Inoue--Hattori Cases C (`Ma_s = 1.2, Ma_v = 0.25`) and G
(`Ma_s = 1.29, Ma_v = 0.39`) at `γ = 7/5, ρ_l = 1, p_l = 1` (`_main.tex:1414-1439`). -/
theorem shockVortex_cases_C_G_admissible (xv yv rv : ℝ) :
    let γ : ℝ := 7 / 5
    let ρl : ℝ := 1
    let pl : ℝ := 1
    let uxlC : ℝ := (6 / 5 : ℝ) * Real.sqrt (γ * pl / ρl)
    let uxlG : ℝ := (129 / 100 : ℝ) * Real.sqrt (γ * pl / ρl)
    (0 < rhPressure pl γ (6 / 5) ∧
     CompressibleEuler.IsRankineHugoniotJump γ 0 (1 / (6 / 5)) ρl
       (rhVelocity uxlC γ (6 / 5) / uxlC - 1)
       (Real.sqrt (γ * rhPressure pl γ (6 / 5) / rhDensity ρl γ (6 / 5)) / uxlC)
       (rhDensity ρl γ (6 / 5)) ∧
     CompressibleEuler.IsLaxOneShock 0 (1 / (6 / 5))
       (rhVelocity uxlC γ (6 / 5) / uxlC - 1)
       (Real.sqrt (γ * rhPressure pl γ (6 / 5) / rhDensity ρl γ (6 / 5)) / uxlC) ∧
     ∀ z : EuclideanSpace ℝ (Fin 2),
       0 < vortexBase γ (1 / 4) xv yv rv z ∧
       0 < vortexDensity ρl γ (1 / 4) xv yv rv z ∧
       0 < vortexPressure pl γ (1 / 4) xv yv rv z) ∧
    (0 < rhPressure pl γ (129 / 100) ∧
     CompressibleEuler.IsRankineHugoniotJump γ 0 (1 / (129 / 100)) ρl
       (rhVelocity uxlG γ (129 / 100) / uxlG - 1)
       (Real.sqrt (γ * rhPressure pl γ (129 / 100) / rhDensity ρl γ (129 / 100)) / uxlG)
       (rhDensity ρl γ (129 / 100)) ∧
     CompressibleEuler.IsLaxOneShock 0 (1 / (129 / 100))
       (rhVelocity uxlG γ (129 / 100) / uxlG - 1)
       (Real.sqrt (γ * rhPressure pl γ (129 / 100) / rhDensity ρl γ (129 / 100)) / uxlG) ∧
     ∀ z : EuclideanSpace ℝ (Fin 2),
       0 < vortexBase γ (39 / 100) xv yv rv z ∧
       0 < vortexDensity ρl γ (39 / 100) xv yv rv z ∧
       0 < vortexPressure pl γ (39 / 100) xv yv rv z) := by
  intro γ ρl pl uxlC uxlG
  have hγ : 1 < γ := by norm_num [γ]
  have hρ : 0 < ρl := by norm_num [ρl]
  have hp : 0 < pl := by norm_num [pl]
  have huxC_pos : 0 < uxlC := by dsimp [uxlC, γ, ρl, pl]; positivity
  have huxC_sq : uxlC ^ 2 = (6 / 5 : ℝ) ^ 2 * (γ * pl / ρl) := by
    dsimp [uxlC]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have huxG_pos : 0 < uxlG := by dsimp [uxlG, γ, ρl, pl]; positivity
  have huxG_sq : uxlG ^ 2 = (129 / 100 : ℝ) ^ 2 * (γ * pl / ρl) := by
    dsimp [uxlG]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hvC : ∀ z, 0 < vortexBase γ (1 / 4) xv yv rv z := fun z ↦
    vortexBase_pos hγ.le (by dsimp [γ]; nlinarith [Real.exp_one_lt_d9]) xv yv rv z
  have hvG : ∀ z, 0 < vortexBase γ (39 / 100) xv yv rv z := fun z ↦
    vortexBase_pos hγ.le (by dsimp [γ]; nlinarith [Real.exp_one_lt_d9]) xv yv rv z
  refine ⟨⟨?_, ?_, ?_, fun z ↦ ?_⟩, ⟨?_, ?_, ?_, fun z ↦ ?_⟩⟩
  · rw [rhPressure_def]; norm_num [pl, γ]
  · exact rh_isRankineHugoniotJump hρ hp hγ (by norm_num) huxC_sq huxC_pos.ne'
  · exact rh_isLaxOneShock hρ hp hγ (by norm_num) huxC_sq huxC_pos
  · exact ⟨hvC z,
      by rw [vortexDensity_def]; exact mul_pos hρ (Real.rpow_pos_of_pos (hvC z) _),
      by rw [vortexPressure_def]; exact mul_pos hp (Real.rpow_pos_of_pos (hvC z) _)⟩
  · rw [rhPressure_def]; norm_num [pl, γ]
  · exact rh_isRankineHugoniotJump hρ hp hγ (by norm_num) huxG_sq huxG_pos.ne'
  · exact rh_isLaxOneShock hρ hp hγ (by norm_num) huxG_sq huxG_pos
  · exact ⟨hvG z,
      by rw [vortexDensity_def]; exact mul_pos hρ (Real.rpow_pos_of_pos (hvG z) _),
      by rw [vortexPressure_def]; exact mul_pos hp (Real.rpow_pos_of_pos (hvG z) _)⟩

/-! ### 4. Thermal Couette flow (Section 3.5, `_main.tex:1332-1406`, `Fig/BoundaryCouette.png`) -/

/-- Cold-wall Couette Mach number `Ma = u₀ / √(γ R T_C)` (`_main.tex:1369`). -/
def couetteMachNumber (u₀ R Cᵥ TC : ℝ) : ℝ := u₀ / ceSoundSpeed R Cᵥ TC

theorem couetteMachNumber_def (u₀ R Cᵥ TC : ℝ) :
    couetteMachNumber u₀ R Cᵥ TC = u₀ / ceSoundSpeed R Cᵥ TC :=
  couetteMachNumber.eq_1 u₀ R Cᵥ TC

@[simp, grind =]
theorem couetteMachNumber_apply (u₀ R Cᵥ TC : ℝ) :
    couetteMachNumber u₀ R Cᵥ TC = u₀ / ceSoundSpeed R Cᵥ TC :=
  couetteMachNumber.eq_1 u₀ R Cᵥ TC

/-- Eckert number `Ec = u₀² / (C_p (T_H - T_C))` (`_main.tex:1370`). -/
def eckertNumber (u₀ R Cᵥ TC TH : ℝ) : ℝ := u₀ ^ 2 / (heatCapacityP R Cᵥ * (TH - TC))

theorem eckertNumber_def (u₀ R Cᵥ TC TH : ℝ) :
    eckertNumber u₀ R Cᵥ TC TH = u₀ ^ 2 / (heatCapacityP R Cᵥ * (TH - TC)) :=
  eckertNumber.eq_1 u₀ R Cᵥ TC TH

@[simp, grind =]
theorem eckertNumber_apply (u₀ R Cᵥ TC TH : ℝ) :
    eckertNumber u₀ R Cᵥ TC TH = u₀ ^ 2 / (heatCapacityP R Cᵥ * (TH - TC)) :=
  eckertNumber.eq_1 u₀ R Cᵥ TC TH

/-- Couette Reynolds number `Re = ρ u₀ L_y / μ` (`_main.tex:1371`). -/
def reynoldsNumber (ρ u₀ Ly μ : ℝ) : ℝ := ρ * u₀ * Ly / μ

theorem reynoldsNumber_def (ρ u₀ Ly μ : ℝ) :
    reynoldsNumber ρ u₀ Ly μ = ρ * u₀ * Ly / μ :=
  reynoldsNumber.eq_1 ρ u₀ Ly μ

@[simp, grind =]
theorem reynoldsNumber_apply (ρ u₀ Ly μ : ℝ) :
    reynoldsNumber ρ u₀ Ly μ = ρ * u₀ * Ly / μ :=
  reynoldsNumber.eq_1 ρ u₀ Ly μ

/-- Linear Couette velocity profile `u(x, y) = (u₀ y / L_y, 0)` (`_main.tex:1376`). -/
def couetteInitVelocity (u₀ Ly : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u₀ * (z 1 / Ly), 0]

theorem couetteInitVelocity_def (u₀ Ly : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    couetteInitVelocity u₀ Ly z = WithLp.toLp 2 ![u₀ * (z 1 / Ly), 0] :=
  couetteInitVelocity.eq_1 u₀ Ly z

@[simp, grind =]
theorem couetteInitVelocity_zero (u₀ Ly : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    couetteInitVelocity u₀ Ly z 0 = u₀ * (z 1 / Ly) := by
  rw [couetteInitVelocity_def]; rfl

@[simp, grind =]
theorem couetteInitVelocity_one (u₀ Ly : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    couetteInitVelocity u₀ Ly z 1 = 0 := by
  rw [couetteInitVelocity_def]; rfl

theorem couetteInitVelocity_bottom (u₀ Ly : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 = 0) :
    couetteInitVelocity u₀ Ly z = 0 := by
  ext α; fin_cases α <;> simp [hz]

theorem couetteInitVelocity_top (u₀ : ℝ) {Ly : ℝ} (hLy : Ly ≠ 0) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z 1 = Ly) :
    couetteInitVelocity u₀ Ly z = WithLp.toLp 2 ![u₀, 0] := by
  ext α; fin_cases α <;> simp [hz, div_self hLy]

/-- Linear initial Couette temperature profile `T(y) = T_C + (T_H - T_C) (y / L_y)`
(`_main.tex:1376`). -/
def couetteInitTemp (TC TH Ly y : ℝ) : ℝ := TC + (TH - TC) * (y / Ly)

theorem couetteInitTemp_def (TC TH Ly y : ℝ) :
    couetteInitTemp TC TH Ly y = TC + (TH - TC) * (y / Ly) :=
  couetteInitTemp.eq_1 TC TH Ly y

@[simp, grind =]
theorem couetteInitTemp_apply (TC TH Ly y : ℝ) :
    couetteInitTemp TC TH Ly y = TC + (TH - TC) * (y / Ly) :=
  couetteInitTemp.eq_1 TC TH Ly y

theorem couetteInitTemp_zero (TC TH Ly : ℝ) : couetteInitTemp TC TH Ly 0 = TC := by simp

theorem couetteInitTemp_top (TC TH : ℝ) {Ly : ℝ} (hLy : Ly ≠ 0) :
    couetteInitTemp TC TH Ly Ly = TH := by
  rw [couetteInitTemp_apply, div_self hLy]; ring

/-- Uniform initial Couette density `ρ₀ = 1 / (R T_C)` (`_main.tex:1376`). -/
def couetteInitDensity (R TC : ℝ) : ℝ := 1 / (R * TC)

theorem couetteInitDensity_def (R TC : ℝ) : couetteInitDensity R TC = 1 / (R * TC) :=
  couetteInitDensity.eq_1 R TC

@[simp, grind =]
theorem couetteInitDensity_apply (R TC : ℝ) : couetteInitDensity R TC = 1 / (R * TC) :=
  couetteInitDensity.eq_1 R TC

theorem pressure_couetteInitDensity {R TC : ℝ} (hR : R ≠ 0) (hTC : TC ≠ 0) :
    pressure (couetteInitDensity R TC) R TC = 1 := by
  rw [pressure_def, couetteInitDensity_apply]; field_simp [hR, hTC]

/-- Ghost-cell density reflection `ρ_G = ρ_B` (`_main.tex:1385`, `Fig/BoundaryCouette.png`). -/
def ghostDensity (ρB : ℝ) : ℝ := ρB

theorem ghostDensity_def (ρB : ℝ) : ghostDensity ρB = ρB := ghostDensity.eq_1 ρB

@[simp, grind =]
theorem ghostDensity_apply (ρB : ℝ) : ghostDensity ρB = ρB := ghostDensity.eq_1 ρB

/-- Ghost-cell velocity extrapolation `u_G = 2 u_W - u_B` (`_main.tex:1387`,
`Fig/BoundaryCouette.png`). -/
def ghostVelocity {d : ℕ} (uW uB : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ) • uW - uB

theorem ghostVelocity_def {d : ℕ} (uW uB : EuclideanSpace ℝ (Fin d)) :
    ghostVelocity uW uB = (2 : ℝ) • uW - uB := ghostVelocity.eq_1 uW uB

@[simp, grind =]
theorem ghostVelocity_apply {d : ℕ} (uW uB : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    ghostVelocity uW uB α = 2 * uW α - uB α := by
  rw [ghostVelocity_def]; simp

/-- Ghost-cell temperature extrapolation `T_G = 2 T_W - T_B` (`_main.tex:1389`,
`Fig/BoundaryCouette.png`). -/
def ghostTemperature (TW TB : ℝ) : ℝ := 2 * TW - TB

theorem ghostTemperature_def (TW TB : ℝ) : ghostTemperature TW TB = 2 * TW - TB :=
  ghostTemperature.eq_1 TW TB

@[simp, grind =]
theorem ghostTemperature_apply (TW TB : ℝ) : ghostTemperature TW TB = 2 * TW - TB :=
  ghostTemperature.eq_1 TW TB

/-- Non-equilibrium extrapolation ghost population `f_i^G = f_i^{eq}(G) + (f_i^B - f_i^{eq}(B))`
(`_main.tex:1393-1395`, `Fig/BoundaryCouette.png`). -/
def ghostPop {Q : ℕ} (fEqG fB fEqB : Fin Q → ℝ) (i : Fin Q) : ℝ :=
  fEqG i + (fB i - fEqB i)

theorem ghostPop_def {Q : ℕ} (fEqG fB fEqB : Fin Q → ℝ) :
    ghostPop fEqG fB fEqB = fun i ↦ fEqG i + (fB i - fEqB i) :=
  funext fun i ↦ ghostPop.eq_1 fEqG fB fEqB i

@[simp, grind =]
theorem ghostPop_apply {Q : ℕ} (fEqG fB fEqB : Fin Q → ℝ) (i : Fin Q) :
    ghostPop fEqG fB fEqB i = fEqG i + (fB i - fEqB i) :=
  ghostPop.eq_1 fEqG fB fEqB i

theorem ghostVelocity_midpoint {d : ℕ} (uW uB : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) • (ghostVelocity uW uB + uB) = uW := by
  ext α; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ghostVelocity_apply]; ring

theorem ghostTemperature_midpoint (TW TB : ℝ) :
    (ghostTemperature TW TB + TB) / 2 = TW := by
  rw [ghostTemperature_apply]; ring

/-- Non-equilibrium extrapolation preserves discrete mass, momentum, and total energy moments
for both energy splits `I` and `II` whenever the boundary node `(fB, gB)` shares conserved moments
with `(fEqB, gEqB)` (`_main.tex:1393-1395`). -/
theorem ghostPop_conserved_moments {d Q : ℕ} (split : EnergySplit)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (fEqG gEqG fB gB fEqB gEqB : Fin Q → ℝ)
    (h0 : discM0 fB = discM0 fEqB) (h1 : discM1 v fB = discM1 v fEqB)
    (hE : discEnergy split v fB gB = discEnergy split v fEqB gEqB) :
    discM0 (ghostPop fEqG fB fEqB) = discM0 fEqG ∧
    discM1 v (ghostPop fEqG fB fEqB) = discM1 v fEqG ∧
    discEnergy split v (ghostPop fEqG fB fEqB) (ghostPop gEqG gB gEqB) =
      discEnergy split v fEqG gEqG := by
  have hm0 : ∀ a b c : Fin Q → ℝ, discM0 (ghostPop a b c) = discM0 a + (discM0 b - discM0 c) :=
    fun a b c ↦ by
      simp only [discM0_def, ghostPop_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  refine ⟨?_, ?_, ?_⟩
  · rw [hm0, h0, sub_self, add_zero]
  · ext α
    have h1α : discM1 v fB α = discM1 v fEqB α := congrArg (fun x ↦ x α) h1
    simp only [discM1_apply, ghostPop_apply]
    have hrew : (∑ i : Fin Q, v i α * (fEqG i + (fB i - fEqB i))) =
        ∑ i : Fin Q, (v i α * fEqG i + (v i α * fB i - v i α * fEqB i)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← discM1_apply, ← discM1_apply,
      ← discM1_apply, h1α, sub_self, add_zero]
  · cases split
    · rw [discEnergy_totalEnergy, discEnergy_totalEnergy, hm0]
      rw [discEnergy_totalEnergy, discEnergy_totalEnergy] at hE
      rw [hE, sub_self, add_zero]
    · simp only [discEnergy_internalNonTranslational_eq_sum, ghostPop_apply] at hE ⊢
      have hrew : (∑ i : Fin Q, (gEqG i + (gB i - gEqB i) +
            (1 / 2 : ℝ) * ‖v i‖ ^ 2 * (fEqG i + (fB i - fEqB i)))) =
          ∑ i : Fin Q, ((gEqG i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * fEqG i) +
            ((gB i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * fB i) -
              (gEqB i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * fEqB i))) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, hE, sub_self, add_zero]

/-- Analytical steady thermal Couette temperature profile
`T(y) = T_C + (T_H - T_C)(y/L_y) + (Pr u₀² / (2 C_p))(y/L_y)(1 - y/L_y)` (`_main.tex:1403`). -/
def couetteAnalyticTemp (TC TH u₀ R Cᵥ Pr Ly y : ℝ) : ℝ :=
  TC + (TH - TC) * (y / Ly) +
    (Pr * u₀ ^ 2 / (2 * heatCapacityP R Cᵥ)) * (y / Ly) * (1 - y / Ly)

theorem couetteAnalyticTemp_def (TC TH u₀ R Cᵥ Pr Ly y : ℝ) :
    couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly y =
      TC + (TH - TC) * (y / Ly) +
        (Pr * u₀ ^ 2 / (2 * heatCapacityP R Cᵥ)) * (y / Ly) * (1 - y / Ly) :=
  couetteAnalyticTemp.eq_1 TC TH u₀ R Cᵥ Pr Ly y

@[simp, grind =]
theorem couetteAnalyticTemp_apply (TC TH u₀ R Cᵥ Pr Ly y : ℝ) :
    couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly y =
      TC + (TH - TC) * (y / Ly) +
        (Pr * u₀ ^ 2 / (2 * heatCapacityP R Cᵥ)) * (y / Ly) * (1 - y / Ly) :=
  couetteAnalyticTemp.eq_1 TC TH u₀ R Cᵥ Pr Ly y

/-- Non-dimensional Eckert-number form of the analytical thermal Couette temperature profile
(`_main.tex:1403`). -/
def couetteAnalyticTempOfEc (TC TH Pr Ec Ly y : ℝ) : ℝ :=
  TC + (TH - TC) * (y / Ly + (Pr * Ec / 2) * (y / Ly) * (1 - y / Ly))

theorem couetteAnalyticTempOfEc_def (TC TH Pr Ec Ly y : ℝ) :
    couetteAnalyticTempOfEc TC TH Pr Ec Ly y =
      TC + (TH - TC) * (y / Ly + (Pr * Ec / 2) * (y / Ly) * (1 - y / Ly)) :=
  couetteAnalyticTempOfEc.eq_1 TC TH Pr Ec Ly y

@[simp, grind =]
theorem couetteAnalyticTempOfEc_apply (TC TH Pr Ec Ly y : ℝ) :
    couetteAnalyticTempOfEc TC TH Pr Ec Ly y =
      TC + (TH - TC) * (y / Ly + (Pr * Ec / 2) * (y / Ly) * (1 - y / Ly)) :=
  couetteAnalyticTempOfEc.eq_1 TC TH Pr Ec Ly y

theorem couetteAnalyticTemp_nondim (TC TH u₀ R Cᵥ Pr Ly y : ℝ)
    (hT : TH ≠ TC) (hCp : heatCapacityP R Cᵥ ≠ 0) :
    (couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly y - TC) / (TH - TC) =
      y / Ly + (Pr * eckertNumber u₀ R Cᵥ TC TH / 2) * (y / Ly) * (1 - y / Ly) ∧
    couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly y =
      couetteAnalyticTempOfEc TC TH Pr (eckertNumber u₀ R Cᵥ TC TH) Ly y := by
  have hsub : TH - TC ≠ 0 := sub_ne_zero.mpr hT
  rw [couetteAnalyticTemp_apply, couetteAnalyticTempOfEc_apply, eckertNumber_apply]
  constructor <;> field_simp [hsub, hCp] <;> ring

theorem couetteAnalyticTemp_boundaries (TC TH u₀ R Cᵥ Pr Ly : ℝ) :
    couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly 0 = TC ∧
    (Ly ≠ 0 → couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly Ly = TH) := by
  refine ⟨by simp, fun hLy ↦ ?_⟩
  rw [couetteAnalyticTemp_apply, div_self hLy]
  ring

theorem couetteAnalyticTemp_pos {TC TH u₀ R Cᵥ Pr Ly y : ℝ} (hTC : 0 < TC) (hTH : TC ≤ TH)
    (hPr : 0 ≤ Pr) (hR : 0 < R) (hCᵥ : 0 < Cᵥ) (hLy : 0 < Ly) (hy0 : 0 ≤ y) (hy1 : y ≤ Ly) :
    0 < couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly y := by
  rw [couetteAnalyticTemp_apply, heatCapacityP_def]
  have hratio0 : 0 ≤ y / Ly := div_nonneg hy0 hLy.le
  have hratio1 : 0 ≤ 1 - y / Ly := sub_nonneg.mpr ((div_le_one hLy).mpr hy1)
  have ht1 : 0 ≤ (TH - TC) * (y / Ly) := mul_nonneg (sub_nonneg.mpr hTH) hratio0
  have ht2 : 0 ≤ Pr * u₀ ^ 2 / (2 * (Cᵥ + R)) * (y / Ly) * (1 - y / Ly) := by positivity
  linarith

theorem couetteAnalyticTemp_hasDerivAt (TC TH u₀ R Cᵥ Pr : ℝ) {Ly : ℝ} (hLy : Ly ≠ 0) (y : ℝ) :
    let dT : ℝ → ℝ := fun z ↦
      (TH - TC) / Ly + (Pr * u₀ ^ 2 / (2 * heatCapacityP R Cᵥ * Ly)) * (1 - 2 * z / Ly)
    HasDerivAt (couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly) (dT y) y ∧
    HasDerivAt dT (-(Pr * u₀ ^ 2 / (heatCapacityP R Cᵥ * Ly ^ 2))) y := by
  intro dT
  let A : ℝ := (TH - TC) / Ly + Pr * u₀ ^ 2 / (2 * heatCapacityP R Cᵥ * Ly)
  let B : ℝ := Pr * u₀ ^ 2 / (2 * heatCapacityP R Cᵥ * Ly ^ 2)
  have hfun : couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly = fun z ↦ TC + A * z - B * z ^ 2 := by
    ext z; rw [couetteAnalyticTemp_apply]; dsimp [A, B]; field_simp [hLy]; ring
  have hdT : dT = fun z ↦ A - 2 * B * z := by
    ext z; dsimp [dT, A, B]; field_simp [hLy]; ring
  have h1 : HasDerivAt (fun z ↦ TC + A * z - B * z ^ 2) (0 + A - 2 * B * y) y :=
    ((hasDerivAt_const y TC).fun_add (((hasDerivAt_id y).const_mul A).congr_deriv
      (mul_one A))).fun_sub (((hasDerivAt_pow 2 y).const_mul B).congr_deriv
        (by norm_num; ring : B * ((2 : ℕ) * y ^ (2 - 1)) = 2 * B * y))
  have h1' : HasDerivAt (couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly) (A - 2 * B * y) y := by
    rw [hfun]; exact h1.congr_deriv (by ring)
  have h2 := ((hasDerivAt_const y A).fun_sub (((hasDerivAt_id y).const_mul (2 * B)).congr_deriv
    (mul_one (2 * B)))).congr_deriv (by ring : 0 - 2 * B = -(2 * B))
  refine ⟨h1'.congr_deriv (by rw [hdT]), ?_⟩
  rw [hdT]
  exact h2.congr_deriv (by dsimp [B]; field_simp [hLy])

theorem couetteAnalyticTemp_ode (TC TH u₀ R Cᵥ Pr : ℝ) {Ly : ℝ} (hLy : Ly ≠ 0) (y : ℝ) :
    Differentiable ℝ (couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly) ∧
    Differentiable ℝ (deriv (couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly)) ∧
    deriv (deriv (couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly)) y =
      -(Pr * u₀ ^ 2 / (heatCapacityP R Cᵥ * Ly ^ 2)) := by
  have hd1 : deriv (couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly) = fun z ↦
      (TH - TC) / Ly + (Pr * u₀ ^ 2 / (2 * heatCapacityP R Cᵥ * Ly)) * (1 - 2 * z / Ly) :=
    funext fun z ↦ (couetteAnalyticTemp_hasDerivAt TC TH u₀ R Cᵥ Pr hLy z).1.deriv
  refine ⟨fun z ↦ (couetteAnalyticTemp_hasDerivAt TC TH u₀ R Cᵥ Pr hLy z).1.differentiableAt,
    ?_, ?_⟩
  · rw [hd1]
    exact fun z ↦ (couetteAnalyticTemp_hasDerivAt TC TH u₀ R Cᵥ Pr hLy z).2.differentiableAt
  · rw [hd1]; exact (couetteAnalyticTemp_hasDerivAt TC TH u₀ R Cᵥ Pr hLy y).2.deriv

/-- Uniqueness on `[0, L_y]` for the thermal Couette boundary-value ODE
`T''(y) = -(Pr u₀² / (C_p L_y²))`, `T(0) = T_C`, `T(L_y) = T_H`. -/
theorem couetteAnalyticTemp_ode_unique {TC TH u₀ R Cᵥ Pr Ly : ℝ} (hLy : 0 < Ly)
    {T : ℝ → ℝ} (hcont : ContinuousOn T (Icc 0 Ly))
    (hd1 : DifferentiableOn ℝ T (Ioo 0 Ly))
    (hd2 : DifferentiableOn ℝ (deriv T) (Ioo 0 Ly))
    (hode : ∀ y ∈ Ioo 0 Ly,
      deriv (deriv T) y = -(Pr * u₀ ^ 2 / (heatCapacityP R Cᵥ * Ly ^ 2)))
    (h0 : T 0 = TC) (hL : T Ly = TH) :
    ∀ y ∈ Icc 0 Ly, T y = couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly y := by
  let Ta := couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly
  let h : ℝ → ℝ := fun y ↦ T y - Ta y
  have hTa_diff : Differentiable ℝ Ta := (couetteAnalyticTemp_ode TC TH u₀ R Cᵥ Pr hLy.ne' 0).1
  have hTa_diff' : Differentiable ℝ (deriv Ta) :=
    (couetteAnalyticTemp_ode TC TH u₀ R Cᵥ Pr hLy.ne' 0).2.1
  have hTa_ode : ∀ y, deriv (deriv Ta) y = -(Pr * u₀ ^ 2 / (heatCapacityP R Cᵥ * Ly ^ 2)) :=
    fun y ↦ (couetteAnalyticTemp_ode TC TH u₀ R Cᵥ Pr hLy.ne' y).2.2
  have hh_cont : ContinuousOn h (Icc 0 Ly) := hcont.sub hTa_diff.continuous.continuousOn
  have hh_diff : ∀ y ∈ Ioo 0 Ly, DifferentiableAt ℝ h y := fun y hy ↦
    (hd1.differentiableAt (isOpen_Ioo.mem_nhds hy)).sub (hTa_diff y)
  have hh_deriv_eq : EqOn (deriv h) (fun y ↦ deriv T y - deriv Ta y) (Ioo 0 Ly) := fun y hy ↦
    deriv_sub (hd1.differentiableAt (isOpen_Ioo.mem_nhds hy)) (hTa_diff y)
  have hh'_diff : DifferentiableOn ℝ (deriv h) (Ioo 0 Ly) :=
    (hd2.sub hTa_diff'.differentiableOn).congr fun _ hy ↦ hh_deriv_eq hy
  have hh'_zero : (Ioo 0 Ly).EqOn (deriv (deriv h)) 0 := fun y hy ↦ by
    have hnhds : Ioo 0 Ly ∈ 𝓝 y := isOpen_Ioo.mem_nhds hy
    have hev : deriv h =ᶠ[𝓝 y] fun z ↦ deriv T z - deriv Ta z :=
      Eventually.mono hnhds fun z hz ↦ hh_deriv_eq hz
    rw [hev.deriv_eq, deriv_fun_sub (hd2.differentiableAt hnhds) (hTa_diff' y), hode y hy,
      hTa_ode y, sub_self]
    simp
  obtain ⟨c, hc⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hh'_diff hh'_zero
  let k : ℝ → ℝ := fun y ↦ h y - c * y
  have hk_cont : ContinuousOn k (Icc 0 Ly) :=
    hh_cont.sub (continuous_const.mul continuous_id).continuousOn
  have hk_deriv : ∀ y ∈ Ioo 0 Ly, HasDerivAt k 0 y := fun y hy ↦ by
    have hh_at : HasDerivAt h c y := by
      have := (hh_diff y hy).hasDerivAt
      rwa [hc y hy] at this
    have hc_at : HasDerivAt (fun z ↦ c * z) c y :=
      ((hasDerivAt_id y).const_mul c).congr_deriv (mul_one c)
    simpa [k] using hh_at.fun_sub hc_at
  have hk_zero : ∀ y ∈ Icc 0 Ly, k y = 0 := fun y hy ↦ by
    have hk0 : k 0 = 0 := by simp [k, h, h0, Ta]
    rcases hy.1.eq_or_lt with rfl | hy_pos
    · exact hk0
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope k (fun _ ↦ 0) hy_pos
        (hk_cont.mono fun z hz ↦ ⟨hz.1, hz.2.trans hy.2⟩)
        fun z hz ↦ hk_deriv z ⟨hz.1, hz.2.trans_le hy.2⟩
      have hky : k y = k 0 := by
        have hy0 : y - 0 ≠ 0 := sub_ne_zero.mpr hy_pos.ne'
        have := (div_eq_iff hy0).mp hξ.symm
        linarith
      rw [hky, hk0]
  have hc_zero : c = 0 := by
    have hkL := hk_zero Ly ⟨hLy.le, le_rfl⟩
    have hhL : h Ly = 0 := by
      dsimp [h, Ta]
      rw [hL, (couetteAnalyticTemp_boundaries TC TH u₀ R Cᵥ Pr Ly).2 hLy.ne', sub_self]
    simp only [k, hhL, zero_sub, neg_eq_zero, mul_eq_zero] at hkL
    exact hkL.resolve_right hLy.ne'
  intro y hy
  have hk_y := hk_zero y hy
  simp only [k, hc_zero, zero_mul, sub_zero, h, sub_eq_zero] at hk_y
  exact hk_y

private noncomputable def coord1ProjTC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1

private lemma coord1ProjTC_single (α : Fin 2) :
    coord1ProjTC (EuclideanSpace.single α (1 : ℝ)) = if α = 1 then 1 else 0 := by
  fin_cases α <;> simp [coord1ProjTC, PiLp.proj_apply]

private lemma dxCoord_comp_coord1TC {F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {G : ℝ → ℝ} {g' : ℝ}
    (hF : ∀ y, F (t₁, t₂, y) = G (y 1)) (hG : HasDerivAt G g' (x 1)) (α : Fin 2) :
    dxCoord α F t₁ t₂ x = if α = 1 then g' else 0 := by
  rw [dxCoord_apply, show (fun y ↦ F (t₁, t₂, y)) = G ∘ coord1ProjTC from funext hF,
    (hG.comp_hasFDerivAt x coord1ProjTC.hasFDerivAt).fderiv]
  simp [coord1ProjTC_single]

private lemma dxCoord0_of_dep_coord1 {F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {G : ℝ → ℝ}
    (hF : ∀ y, F (t₁, t₂, y) = G (y 1)) (hG : DifferentiableAt ℝ G (x 1)) :
    dxCoord 0 F t₁ t₂ x = 0 := by
  simpa using dxCoord_comp_coord1TC hF hG.hasDerivAt 0

/-- **Steady compressible NSF recovery for thermal Couette flow** (`_main.tex:1332-1406`):
the linear Couette velocity `couetteInitVelocity`, analytical temperature
`couetteAnalyticTemp`, isobaric density `ρ = p₀ / (R T)`, and constant pressure `p = p₀` satisfy
`IsCESpacetimeC2`, `SatisfiesEulerOrder1`, `SatisfiesNSFOrder2`, and the full truncated NSF
system `ce_truncated_nsf_system` for all `ε : ℝ` and all `y ∈ [0, L_y]`, with exact shear
stress `-μ u₀ / L_y` and viscous heating `(0, -μ u₀² y / L_y²)`. -/
theorem couette_solves_steady_nsf (Pr τ₁ τ₂ R Cᵥ p₀ u₀ TC TH Ly t ε : ℝ)
    (hR : 0 < R) (hCᵥ : 0 < Cᵥ) (hp₀ : 0 < p₀) (hTC : 0 < TC) (hTH : TC ≤ TH)
    (hPr0 : 0 ≤ Pr) (hLy : 0 < Ly) (hτ_th : tauTh Pr τ₁ τ₂ ≠ 0)
    (hPr_eq : prandtlFromTimes Pr τ₁ τ₂ = Pr)
    (x : EuclideanSpace ℝ (Fin 2)) (hx0 : 0 ≤ x 1) (hx1 : x 1 ≤ Ly) :
    let u : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ couetteInitVelocity u₀ Ly z.2.2
    let T : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly (z.2.2 1)
    let ρ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ p₀ / (R * T z)
    let p : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ pressure (ρ z) R (T z)
    IsCESpacetimeC2 ρ T u t (ε * t) x ∧
    SatisfiesEulerOrder1 R Cᵥ ρ T u t (ε * t) x ∧
    SatisfiesNSFOrder2 Pr τ₁ τ₂ R Cᵥ ρ T u t (ε * t) x ∧
    (deriv (fun s ↦ ρ (s, ε * s, x)) t +
      divVec (fun z α ↦ ρ z * u z α) t (ε * t) x = 0) ∧
    (∀ β : Fin 2, deriv (fun s ↦ ρ (s, ε * s, x) * u (s, ε * s, x) β) t +
      divTensor (fun z α γ ↦ ρ z * u z α * u z γ +
        p z * (if α = γ then 1 else 0) +
        ε * nsStressTensor Pr τ₁ τ₂ R Cᵥ p u z.1 z.2.1 z.2.2 α γ)
        t (ε * t) x β = 0) ∧
    (deriv (fun s ↦ totalEnergy (ρ (s, ε * s, x)) Cᵥ (T (s, ε * s, x))
        (u (s, ε * s, x))) t +
      divVec (fun z α ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + p z) * u z α +
        ε * fourierHeatFlux Pr τ₁ τ₂ R Cᵥ p T z.1 z.2.1 z.2.2 α +
        ε * viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u z.1 z.2.1 z.2.2 α)
        t (ε * t) x = 0) ∧
    (p (t, ε * t, x) = p₀) ∧
    (nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t (ε * t) x 0 1 =
      -shearViscosity Pr τ₁ τ₂ p₀ * (u₀ / Ly)) ∧
    (viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t (ε * t) x 1 =
      -shearViscosity Pr τ₁ τ₂ p₀ * (u₀ ^ 2 * x 1 / Ly ^ 2)) := by
  intro u T ρ p
  let Ta : ℝ → ℝ := couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly
  let dTa : ℝ → ℝ := fun s ↦
    (TH - TC) / Ly + (Pr * u₀ ^ 2 / (2 * heatCapacityP R Cᵥ * Ly)) * (1 - 2 * s / Ly)
  have hCp_pos : 0 < heatCapacityP R Cᵥ := by rw [heatCapacityP_def]; linarith
  have hTa_pos_x : 0 < Ta (x 1) := couetteAnalyticTemp_pos hTC hTH hPr0 hR hCᵥ hLy hx0 hx1
  have hT_pos_x : 0 < T (t, ε * t, x) := hTa_pos_x
  have hρ_pos_x : 0 < ρ (t, ε * t, x) := by dsimp [ρ]; positivity
  have hTa_hd : ∀ s, HasDerivAt Ta (dTa s) s := fun s ↦
    (couetteAnalyticTemp_hasDerivAt TC TH u₀ R Cᵥ Pr hLy.ne' s).1
  have hdTa_hd : ∀ s, HasDerivAt dTa (-(Pr * u₀ ^ 2 / (heatCapacityP R Cᵥ * Ly ^ 2))) s :=
    fun s ↦ (couetteAnalyticTemp_hasDerivAt TC TH u₀ R Cᵥ Pr hLy.ne' s).2
  have hTa_cont : Continuous Ta := continuous_iff_continuousAt.mpr fun s ↦ (hTa_hd s).continuousAt
  have hTa_nhds : ∀ᶠ y in 𝓝 x, 0 < Ta (y 1) :=
    (hTa_cont.comp coord1ProjTC.continuous).continuousAt.eventually (Ioi_mem_nhds hTa_pos_x)
  have hp_of_pos : ∀ t₁ t₂ y, 0 < Ta (y 1) → p (t₁, t₂, y) = p₀ := fun t₁ t₂ y hy ↦ by
    have hne : couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly (y 1) ≠ 0 := hy.ne'
    dsimp [p, ρ, T]
    rw [pressure_def]
    field_simp [hR.ne', hne]
  have hp_nhds : ∀ t₁ t₂, (fun y ↦ p (t₁, t₂, y)) =ᶠ[𝓝 x] fun _ ↦ p₀ := fun t₁ t₂ ↦
    hTa_nhds.mono fun y hy ↦ hp_of_pos t₁ t₂ y hy
  have hp_eq_x : p (t, ε * t, x) = p₀ := hp_of_pos t (ε * t) x hTa_pos_x
  have hT_x_diff : DifferentiableAt ℝ (fun y ↦ T (t, ε * t, y)) x := by
    have hcomp : (fun y ↦ T (t, ε * t, y)) = Ta ∘ coord1ProjTC := by
      ext y; simp [T, Ta, coord1ProjTC]
    rw [hcomp]
    exact ((hTa_hd (x 1)).comp_hasFDerivAt x coord1ProjTC.hasFDerivAt).differentiableAt
  have hρs_diff : DifferentiableAt ℝ (fun s : ℝ ↦ p₀ / (R * Ta s)) (x 1) :=
    (differentiableAt_const p₀).fun_div ((hTa_hd (x 1)).differentiableAt.const_mul R)
      (mul_pos hR hTa_pos_x).ne'
  have hρ_x_diff : DifferentiableAt ℝ (fun y ↦ ρ (t, ε * t, y)) x := by
    have hcomp : (fun y ↦ ρ (t, ε * t, y)) = (fun s : ℝ ↦ p₀ / (R * Ta s)) ∘ coord1ProjTC := by
      ext y; simp [ρ, T, Ta, coord1ProjTC]
    rw [hcomp]
    exact (hρs_diff.hasDerivAt.comp_hasFDerivAt x coord1ProjTC.hasFDerivAt).differentiableAt
  have hu_x_diff : DifferentiableAt ℝ (fun y ↦ u (t, ε * t, y)) x := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((u₀ / Ly) • coord1ProjTC).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hL : (fun y ↦ u (t, ε * t, y)) = L := by
      ext y α; fin_cases α
      · change u₀ * (y 1 / Ly) = (u₀ / Ly) * y 1 * 1; ring
      · simp [L, u]
    rw [hL]; exact L.differentiableAt
  have hc1 : IsCESpacetimeC1 ρ T u t (ε * t) x := by
    rw [isCESpacetimeC1_iff]
    exact ⟨hρ_pos_x, hT_pos_x, by dsimp [ρ, T]; exact differentiableAt_const _, hρ_x_diff,
      by dsimp [T]; exact differentiableAt_const _, hT_x_diff,
      by dsimp [u]; exact differentiableAt_const _, hu_x_diff⟩
  have hc2 : IsCESpacetimeC2 ρ T u t (ε * t) x := by
    rw [isCESpacetimeC2_iff]
    exact ⟨hc1, by dsimp [ρ, T]; exact differentiableAt_const _,
      by dsimp [T]; exact differentiableAt_const _, by dsimp [u]; exact differentiableAt_const _⟩
  have hdx_u : ∀ t₁ t₂ y (α β : Fin 2),
      dxCoord α (fun z ↦ u z β) t₁ t₂ y = if α = 1 ∧ β = 0 then u₀ / Ly else 0 :=
    fun t₁ t₂ y α β ↦ by
      fin_cases β
      · have hG : HasDerivAt (fun s : ℝ ↦ u₀ * (s / Ly)) (u₀ / Ly) (y 1) :=
          (((hasDerivAt_id (y 1)).div_const Ly).const_mul u₀).congr_deriv (by ring)
        have h := dxCoord_comp_coord1TC (F := fun z ↦ u z 0) (t₁ := t₁) (t₂ := t₂) (x := y)
          (fun _ ↦ rfl) hG α
        fin_cases α <;> simpa using h
      · rw [dxCoord_congr α (G := fun _ ↦ (0 : ℝ)) fun _ ↦ rfl, dxCoord_const]
        fin_cases α <;> simp
  have hdiv_u : ∀ t₁ t₂ y, divVec (fun z γ ↦ u z γ) t₁ t₂ y = 0 := fun t₁ t₂ y ↦ by
    rw [divVec_apply, Fin.sum_univ_two, hdx_u, hdx_u]; simp
  have hstress_of_pos : ∀ t₁ t₂ y, 0 < Ta (y 1) → ∀ α β : Fin 2,
      nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ y α β =
        if α = β then 0 else -shearViscosity Pr τ₁ τ₂ p₀ * (u₀ / Ly) :=
    fun t₁ t₂ y hy α β ↦ by
      rw [nsStressTensor_apply, hp_of_pos t₁ t₂ y hy, hdiv_u, hdx_u, hdx_u]
      fin_cases α <;> fin_cases β <;> simp
  have hstress_x_01 :
      nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t (ε * t) x 0 1 = -shearViscosity Pr τ₁ τ₂ p₀ * (u₀ / Ly) :=
    by rw [hstress_of_pos t (ε * t) x hTa_pos_x 0 1]; simp [show (0 : Fin 2) ≠ 1 by decide]
  have hqH_of_pos : ∀ t₁ t₂ y, 0 < Ta (y 1) → ∀ β : Fin 2,
      viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ y β =
        if β = 1 then -shearViscosity Pr τ₁ τ₂ p₀ * (u₀ ^ 2 * y 1 / Ly ^ 2) else 0 :=
    fun t₁ t₂ y hy β ↦ by
      rw [viscousHeatingVec_apply, Fin.sum_univ_two,
        hstress_of_pos t₁ t₂ y hy 0 β, hstress_of_pos t₁ t₂ y hy 1 β]
      fin_cases β
      · simp [u]
      · simp [u]; ring
  have hqH_x_1 : viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t (ε * t) x 1 =
      -shearViscosity Pr τ₁ τ₂ p₀ * (u₀ ^ 2 * x 1 / Ly ^ 2) := by
    rw [hqH_of_pos t (ε * t) x hTa_pos_x 1]; simp
  have hdx_T : ∀ t₁ t₂ y (α : Fin 2),
      dxCoord α T t₁ t₂ y = if α = 1 then dTa (y 1) else 0 := fun t₁ t₂ y α ↦
    dxCoord_comp_coord1TC (F := T) (t₁ := t₁) (t₂ := t₂) (x := y)
      (fun _ ↦ rfl) (hTa_hd (y 1)) α
  have hqF_of_pos : ∀ t₁ t₂ y, 0 < Ta (y 1) → ∀ β : Fin 2,
      fourierHeatFlux Pr τ₁ τ₂ R Cᵥ p T t₁ t₂ y β =
        if β = 1 then -(tauTh Pr τ₁ τ₂ * p₀ * heatCapacityP R Cᵥ) * dTa (y 1) else 0 :=
    fun t₁ t₂ y hy β ↦ by
      rw [fourierHeatFlux_apply, thermalConductivity_apply, hp_of_pos t₁ t₂ y hy, hdx_T]
      fin_cases β <;> simp
  have hus_diff : DifferentiableAt ℝ (fun s : ℝ ↦ u₀ * (s / Ly)) (x 1) :=
    (differentiableAt_id.div_const Ly).const_mul u₀
  have heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t (ε * t) x := by
    rw [satisfiesEulerOrder1_iff]
    refine ⟨?_, fun β ↦ ?_, ?_⟩
    · rw [dt1_congr (G := fun _ ↦ ρ (t, ε * t, x)) fun _ ↦ rfl, dt1_const, divVec_apply,
        Fin.sum_univ_two,
        dxCoord0_of_dep_coord1 (G := fun s ↦ (p₀ / (R * Ta s)) * (u₀ * (s / Ly)))
          (fun _ ↦ rfl) (hρs_diff.mul hus_diff),
        dxCoord_congr 1 (G := fun _ ↦ (0 : ℝ)) fun _ ↦ by simp [u],
        dxCoord_const]; ring
    · rw [dt1_congr (G := fun _ ↦ ρ (t, ε * t, x) * u (t, ε * t, x) β) fun _ ↦ rfl, dt1_const,
        divTensor_apply, Fin.sum_univ_two]
      have h0 : dxCoord 0 (fun z ↦ ρ z * u z 0 * u z β + p z * (if (0 : Fin 2) = β then 1 else 0))
          t (ε * t) x = 0 := by
        have hu_dep : ∀ y, ρ (t, ε * t, y) * u (t, ε * t, y) 0 * u (t, ε * t, y) β =
            (p₀ / (R * Ta (y 1))) * (u₀ * (y 1 / Ly)) *
              (if β = 0 then u₀ * (y 1 / Ly) else 0) := fun y ↦ by
          fin_cases β <;> simp [ρ, T, Ta, u]
        have hu_diff : DifferentiableAt ℝ (fun s : ℝ ↦
            (p₀ / (R * Ta s)) * (u₀ * (s / Ly)) *
              (if β = 0 then u₀ * (s / Ly) else 0)) (x 1) := by
          by_cases hβ : β = 0
          · simp only [hβ, Fin.isValue, ↓reduceIte]
            exact (hρs_diff.mul hus_diff).mul hus_diff
          · simp [hβ]
        have hA_diff : DifferentiableAt ℝ
            (fun y ↦ ρ (t, ε * t, y) * u (t, ε * t, y) 0 * u (t, ε * t, y) β) x :=
          (hc1.diff_x_rho.mul (hc1.diff_x_uCoord 0)).mul (hc1.diff_x_uCoord β)
        have hB_diff : DifferentiableAt ℝ
            (fun y ↦ p (t, ε * t, y) * (if (0 : Fin 2) = β then 1 else 0)) x :=
          (hc1.diff_x_pressure R).mul_const _
        rw [dxCoord_add 0 hA_diff hB_diff, dxCoord0_of_dep_coord1 hu_dep hu_diff,
          dxCoord_congr_nhds 0 (G := fun _ ↦ p₀ * (if (0 : Fin 2) = β then 1 else 0))
            ((hp_nhds t (ε * t)).mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]),
          dxCoord_const, add_zero]
      have h1 : dxCoord 1 (fun z ↦ ρ z * u z 1 * u z β + p z * (if (1 : Fin 2) = β then 1 else 0))
          t (ε * t) x = 0 := by
        rw [dxCoord_congr_nhds 1 (G := fun _ ↦ p₀ * (if (1 : Fin 2) = β then 1 else 0))
          ((hp_nhds t (ε * t)).mono fun y hy ↦ by
            dsimp only at hy ⊢
            rw [hy, show u (t, ε * t, y) 1 = 0 from rfl]; ring),
          dxCoord_const]
      rw [h0, h1, add_zero, zero_add]
    · rw [dt1_congr (G := fun _ ↦ totalEnergy (ρ (t, ε * t, x)) Cᵥ (T (t, ε * t, x))
          (u (t, ε * t, x))) fun _ ↦ rfl, dt1_const, divVec_apply, Fin.sum_univ_two]
      let G : ℝ → ℝ := fun s ↦
        ((p₀ / (R * Ta s)) * (Cᵥ * Ta s + (1 / 2 : ℝ) * (u₀ * (s / Ly)) ^ 2) +
          (p₀ / (R * Ta s)) * R * Ta s) * (u₀ * (s / Ly))
      have hG_eq : ∀ y, (totalEnergy (ρ (t, ε * t, y)) Cᵥ (T (t, ε * t, y))
          (u (t, ε * t, y)) + p (t, ε * t, y)) * u (t, ε * t, y) 0 = G (y 1) := fun y ↦ by
        dsimp [G, p, ρ, T, Ta]
        rw [totalEnergy_def, pressure_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [u]
      have hG_diff : DifferentiableAt ℝ G (x 1) :=
        ((hρs_diff.mul (((hTa_hd (x 1)).differentiableAt.const_mul Cᵥ).add
            ((hus_diff.pow 2).const_mul _))).add
          ((hρs_diff.mul_const R).mul (hTa_hd (x 1)).differentiableAt)).mul hus_diff
      have h1 : dxCoord 1 (fun z ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + p z) * u z 1)
          t (ε * t) x = 0 := by
        rw [dxCoord_congr 1 (G := fun _ ↦ (0 : ℝ)) fun _ ↦ by simp [u], dxCoord_const]
      rw [dxCoord0_of_dep_coord1 hG_eq hG_diff, h1, add_zero, zero_add]
  have hnsf : SatisfiesNSFOrder2 Pr τ₁ τ₂ R Cᵥ ρ T u t (ε * t) x := by
    rw [satisfiesNSFOrder2_iff]
    refine ⟨(dt2_congr (G := fun _ ↦ ρ (t, ε * t, x)) fun _ ↦ rfl).trans (dt2_const _ _ _ _),
      fun β ↦ ?_, ?_⟩
    · rw [dt2_congr (G := fun _ ↦ ρ (t, ε * t, x) * u (t, ε * t, x) β) fun _ ↦ rfl, dt2_const,
        divTensor_apply, Fin.sum_univ_two]
      have h0 : dxCoord 0 (fun z ↦ nsStressTensor Pr τ₁ τ₂ R Cᵥ p u z.1 z.2.1 z.2.2 0 β)
          t (ε * t) x = 0 := by
        rw [dxCoord_congr_nhds 0 (G := fun _ ↦
            if (0 : Fin 2) = β then 0 else -shearViscosity Pr τ₁ τ₂ p₀ * (u₀ / Ly))
          (hTa_nhds.mono fun y hy ↦ hstress_of_pos t (ε * t) y hy 0 β), dxCoord_const]
      have h1 : dxCoord 1 (fun z ↦ nsStressTensor Pr τ₁ τ₂ R Cᵥ p u z.1 z.2.1 z.2.2 1 β)
          t (ε * t) x = 0 := by
        rw [dxCoord_congr_nhds 1 (G := fun _ ↦
            if (1 : Fin 2) = β then 0 else -shearViscosity Pr τ₁ τ₂ p₀ * (u₀ / Ly))
          (hTa_nhds.mono fun y hy ↦ hstress_of_pos t (ε * t) y hy 1 β), dxCoord_const]
      rw [h0, h1, add_zero, zero_add]
    · rw [dt2_congr (G := fun _ ↦ totalEnergy (ρ (t, ε * t, x)) Cᵥ (T (t, ε * t, x))
          (u (t, ε * t, x))) fun _ ↦ rfl, dt2_const, divVec_apply, Fin.sum_univ_two]
      have h0 : dxCoord 0 (fun z ↦ nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ p T u z.1 z.2.1 z.2.2 0)
          t (ε * t) x = 0 := by
        rw [dxCoord_congr_nhds 0 (G := fun _ ↦ (0 : ℝ)) (hTa_nhds.mono fun y hy ↦ by
          dsimp only; rw [nsfEnergyFlux_apply, hqF_of_pos t (ε * t) y hy 0,
            hqH_of_pos t (ε * t) y hy 0]; simp), dxCoord_const]
      have hPr_rel : tauTh Pr τ₁ τ₂ * Pr = tauMom Pr τ₁ τ₂ := by
        rw [prandtlFromTimes_def] at hPr_eq; linarith [(div_eq_iff hτ_th).mp hPr_eq]
      have hflux_1_hd : HasDerivAt (fun s : ℝ ↦
          -(tauTh Pr τ₁ τ₂ * p₀ * heatCapacityP R Cᵥ) * dTa s -
            shearViscosity Pr τ₁ τ₂ p₀ * (u₀ ^ 2 * s / Ly ^ 2)) 0 (x 1) := by
        have hA := (hdTa_hd (x 1)).const_mul (-(tauTh Pr τ₁ τ₂ * p₀ * heatCapacityP R Cᵥ))
        have hB : HasDerivAt (fun s : ℝ ↦ shearViscosity Pr τ₁ τ₂ p₀ * (u₀ ^ 2 * s / Ly ^ 2))
            (shearViscosity Pr τ₁ τ₂ p₀ * (u₀ ^ 2 / Ly ^ 2)) (x 1) :=
          ((((hasDerivAt_id (x 1)).const_mul (u₀ ^ 2)).div_const (Ly ^ 2)).const_mul
            (shearViscosity Pr τ₁ τ₂ p₀)).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ by dsimp only [id]) |>.congr_deriv (by ring)
        refine (hA.fun_sub hB).congr_deriv ?_
        rw [shearViscosity_apply, ← hPr_rel]
        have hCp0 : heatCapacityP R Cᵥ ≠ 0 := hCp_pos.ne'
        field_simp [hCp0, hLy.ne']; ring
      have h1 : dxCoord 1 (fun z ↦ nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ p T u z.1 z.2.1 z.2.2 1)
          t (ε * t) x = 0 := by
        have hev : (fun y ↦ nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ p T u t (ε * t) y 1) =ᶠ[𝓝 x]
            (fun s : ℝ ↦ -(tauTh Pr τ₁ τ₂ * p₀ * heatCapacityP R Cᵥ) * dTa s -
              shearViscosity Pr τ₁ τ₂ p₀ * (u₀ ^ 2 * s / Ly ^ 2)) ∘ coord1ProjTC :=
          hTa_nhds.mono fun y hy ↦ by
            dsimp only [Function.comp_def, coord1ProjTC]
            rw [nsfEnergyFlux_apply, hqF_of_pos t (ε * t) y hy 1, hqH_of_pos t (ε * t) y hy 1]
            simp; ring
        rw [dxCoord_apply, hev.fderiv_eq,
          (hflux_1_hd.comp_hasFDerivAt x coord1ProjTC.hasFDerivAt).fderiv]
        simp
      rw [h0, h1, add_zero, zero_add]
  have hDρ : HasFDerivAt (fun q : ℝ × ℝ ↦ ρ (q.1, q.2, x)) (0 : ℝ × ℝ →L[ℝ] ℝ) (t, ε * t) := by
    dsimp [ρ, T]; exact hasFDerivAt_const _ _
  have hDu : ∀ β : Fin 2, HasFDerivAt (fun q : ℝ × ℝ ↦ ρ (q.1, q.2, x) * u (q.1, q.2, x) β)
      (0 : ℝ × ℝ →L[ℝ] ℝ) (t, ε * t) := fun _ ↦ by dsimp [ρ, T, u]; exact hasFDerivAt_const _ _
  have hDE : HasFDerivAt (fun q : ℝ × ℝ ↦
      totalEnergy (ρ (q.1, q.2, x)) Cᵥ (T (q.1, q.2, x)) (u (q.1, q.2, x)))
      (0 : ℝ × ℝ →L[ℝ] ℝ) (t, ε * t) := by dsimp [ρ, T, u]; exact hasFDerivAt_const _ _
  have hdiff_stress : ∀ α γ : Fin 2, DifferentiableAt ℝ (fun y ↦
      nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t (ε * t) y α γ) x := fun α γ ↦
    (differentiableAt_const
      (if α = γ then 0 else -shearViscosity Pr τ₁ τ₂ p₀ * (u₀ / Ly))).congr_of_eventuallyEq
      (hTa_nhds.mono fun y hy ↦ hstress_of_pos t (ε * t) y hy α γ)
  have hdiff_qF : ∀ α : Fin 2, DifferentiableAt ℝ (fun y ↦
      fourierHeatFlux Pr τ₁ τ₂ R Cᵥ p T t (ε * t) y α) x := fun α ↦ by
    have hev : (fun y ↦ fourierHeatFlux Pr τ₁ τ₂ R Cᵥ p T t (ε * t) y α) =ᶠ[𝓝 x] fun y ↦
        if α = 1 then -(tauTh Pr τ₁ τ₂ * p₀ * heatCapacityP R Cᵥ) * dTa (y 1) else 0 :=
      hTa_nhds.mono fun y hy ↦ hqF_of_pos t (ε * t) y hy α
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    fin_cases α
    · exact differentiableAt_const 0
    · exact (((hdTa_hd (x 1)).comp_hasFDerivAt x
        coord1ProjTC.hasFDerivAt).differentiableAt).const_mul _
  have hdiff_qH : ∀ α : Fin 2, DifferentiableAt ℝ (fun y ↦
      viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t (ε * t) y α) x := fun α ↦ by
    by_cases hα : α = 1
    · have hev : (fun y ↦ viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t (ε * t) y α) =ᶠ[𝓝 x]
          (fun s : ℝ ↦ -shearViscosity Pr τ₁ τ₂ p₀ * (u₀ ^ 2 * s / Ly ^ 2)) ∘ coord1ProjTC :=
        hTa_nhds.mono fun y hy ↦ by
          dsimp only [Function.comp_def, coord1ProjTC]
          rw [hqH_of_pos t (ε * t) y hy α]; simp [hα]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact (((((differentiableAt_id (x := x 1)).const_mul (u₀ ^ 2)).div_const
        (Ly ^ 2)).const_mul (-shearViscosity Pr τ₁ τ₂ p₀)).hasDerivAt.comp_hasFDerivAt x
        coord1ProjTC.hasFDerivAt).differentiableAt
    · have hev : (fun y ↦ viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t (ε * t) y α) =ᶠ[𝓝 x]
          fun _ ↦ 0 :=
        hTa_nhds.mono fun y hy ↦ by dsimp only; rw [hqH_of_pos t (ε * t) y hy α]; simp [hα]
      exact (differentiableAt_const 0).congr_of_eventuallyEq hev
  have htrunc := ce_truncated_nsf_system Pr τ₁ τ₂ R Cᵥ t ε ρ T u x hc2
    (0 : ℝ × ℝ →L[ℝ] ℝ) (fun _ ↦ 0) (0 : ℝ × ℝ →L[ℝ] ℝ) hDρ hDu hDE
    hdiff_stress hdiff_qF hdiff_qH heul hnsf
  exact ⟨hc2, heul, hnsf, htrunc.1, htrunc.2.1, htrunc.2.2, hp_eq_x, hstress_x_01, hqH_x_1⟩

private lemma couette_regime_helper (Ma Ec Pr TH t ε : ℝ) (hMa : 0 < Ma)
    (hPr : Pr = 1 / 2 ∨ Pr = 1 ∨ Pr = 2) (hTH : 1 < TH)
    (hEc_id : (Ma * Real.sqrt (7 / 5)) ^ 2 / ((7 / 2 : ℝ) * (TH - 1)) = Ec) :
    let R : ℝ := 1
    let Cᵥ : ℝ := 5 / 2
    let p₀ : ℝ := 1
    let TC : ℝ := 1
    let Ly : ℝ := 1
    let u₀ : ℝ := Ma * ceSoundSpeed R Cᵥ TC
    let μ₀ : ℝ := u₀ / 100
    let τ₁ : ℝ := if Pr ≤ 1 then μ₀ else μ₀ / 2
    let τ₂ : ℝ := if Pr < 1 then 2 * μ₀ else μ₀
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    let u : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ couetteInitVelocity u₀ Ly z.2.2
    let T : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ couetteAnalyticTemp TC TH u₀ R Cᵥ Pr Ly (z.2.2 1)
    let ρ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ p₀ / (R * T z)
    let p : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ pressure (ρ z) R (T z)
    adiabaticExp R Cᵥ = 7 / 5 ∧
    couetteMachNumber u₀ R Cᵥ TC = Ma ∧
    eckertNumber u₀ R Cᵥ TC TH = Ec ∧
    reynoldsNumber (couetteInitDensity R TC) u₀ Ly (shearViscosity Pr τ₁ τ₂ p₀) = 100 ∧
    SatisfiesEulerOrder1 R Cᵥ ρ T u t (ε * t) x ∧
    SatisfiesNSFOrder2 Pr τ₁ τ₂ R Cᵥ ρ T u t (ε * t) x ∧
    nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t (ε * t) x 0 1 ≠ 0 ∧
    viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t (ε * t) x 1 ≠ 0 := by
  intro R Cᵥ p₀ TC Ly u₀ μ₀ τ₁ τ₂ x u T ρ p
  have had : adiabaticExp R Cᵥ = 7 / 5 := by rw [adiabaticExp_def]; norm_num [R, Cᵥ]
  have hcs : ceSoundSpeed R Cᵥ TC = Real.sqrt (7 / 5) := by
    rw [ceSoundSpeed_apply, had]; norm_num [R, TC]
  have hcs_pos : 0 < ceSoundSpeed R Cᵥ TC := by rw [hcs]; positivity
  have hu₀_pos : 0 < u₀ := mul_pos hMa hcs_pos
  have hμ₀_pos : 0 < μ₀ := by dsimp [μ₀]; positivity
  have hτ_mom_eq : tauMom Pr τ₁ τ₂ = μ₀ := by
    rcases hPr with rfl | rfl | rfl
    · rw [tauMom_of_le_one (by norm_num)]; dsimp [τ₁]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / 2 : ℝ) ≤ 1) h
    · rw [tauMom_of_le_one le_rfl]; dsimp [τ₁]; exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    · rw [tauMom_of_one_lt (by norm_num)]; dsimp [τ₂]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
  have hτ_th_pos : 0 < tauTh Pr τ₁ τ₂ := by
    rcases hPr with rfl | rfl | rfl
    · rw [tauTh_of_le_one (by norm_num)]; dsimp [τ₂]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / 2 : ℝ) < 1) h]; positivity
    · rw [tauTh_of_le_one le_rfl]; dsimp [τ₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]; exact hμ₀_pos
    · rw [tauTh_of_one_lt (by norm_num)]; dsimp [τ₁]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; positivity
  have hPr_eq : prandtlFromTimes Pr τ₁ τ₂ = Pr := by
    rcases hPr with rfl | rfl | rfl
    · rw [prandtlFromTimes_of_le_one (by norm_num)]; dsimp [τ₁, τ₂]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / 2 : ℝ) ≤ 1) h,
        ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / 2 : ℝ) < 1) h]
      field_simp [hμ₀_pos.ne']
    · rw [prandtlFromTimes_of_le_one le_rfl]; dsimp [τ₁, τ₂]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _), div_self hμ₀_pos.ne']
    · rw [prandtlFromTimes_of_one_lt (by norm_num)]; dsimp [τ₁, τ₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
      field_simp [hμ₀_pos.ne']
  have hPr_nonneg : 0 ≤ Pr := by rcases hPr with rfl | rfl | rfl <;> norm_num
  have hsteady := couette_solves_steady_nsf Pr τ₁ τ₂ R Cᵥ p₀ u₀ TC TH Ly t ε
    (by norm_num [R]) (by norm_num [Cᵥ]) (by norm_num [p₀]) (by norm_num [TC]) hTH.le
    hPr_nonneg (by norm_num [Ly]) hτ_th_pos.ne' hPr_eq
    x (by simp [x]) (by simp [x, Ly]; norm_num)
  have hMa_eq : couetteMachNumber u₀ R Cᵥ TC = Ma := by
    rw [couetteMachNumber_apply]; dsimp [u₀]; field_simp [hcs_pos.ne']
  have hEc_eq : eckertNumber u₀ R Cᵥ TC TH = Ec := by
    rw [eckertNumber_apply, heatCapacityP_def]
    dsimp [u₀, R, Cᵥ, TC]; rw [hcs]
    simpa [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] using hEc_id
  have hRe_eq : reynoldsNumber (couetteInitDensity R TC) u₀ Ly (shearViscosity Pr τ₁ τ₂ p₀) =
      100 := by
    rw [reynoldsNumber_apply, couetteInitDensity_apply, shearViscosity_apply, hτ_mom_eq]
    dsimp [R, TC, p₀, Ly, μ₀]; field_simp [hu₀_pos.ne']
  have hstress_ne : nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t (ε * t) x 0 1 ≠ 0 := by
    rw [hsteady.2.2.2.2.2.2.2.1, shearViscosity_apply, hτ_mom_eq]; dsimp [p₀, Ly]
    linarith [show 0 < μ₀ * 1 * (u₀ / 1) by positivity]
  have hqH_ne : viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t (ε * t) x 1 ≠ 0 := by
    rw [hsteady.2.2.2.2.2.2.2.2, shearViscosity_apply, hτ_mom_eq]; dsimp [p₀, Ly, x]
    linarith [show 0 < μ₀ * 1 * (u₀ ^ 2 * (1 / 2 : ℝ) / 1 ^ 2) by positivity]
  exact ⟨had, hMa_eq, hEc_eq, hRe_eq, hsteady.2.1, hsteady.2.2.1, hstress_ne, hqH_ne⟩

/-- Non-vacuity witness across all 6 thermal Couette regimes from Section 3.5 / Fig. 7
(`_main.tex:1369-1373`): `(Ma, Ec) ∈ {(0.5, 4), (1.2, 40)}` and `Pr ∈ {0.5, 1, 2}` at `γ = 7/5`,
`Re = 100`, with non-vanishing shear stress and viscous heating at mid-channel `x = (0, 1/2)`. -/
theorem couette_paper_regime_witness (Pr t ε : ℝ) (hPr : Pr = 1 / 2 ∨ Pr = 1 ∨ Pr = 2) :
    let R : ℝ := 1
    let Cᵥ : ℝ := 5 / 2
    let p₀ : ℝ := 1
    let TC : ℝ := 1
    let Ly : ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    let u₁ : ℝ := (1 / 2 : ℝ) * ceSoundSpeed R Cᵥ TC
    let TH₁ : ℝ := 41 / 40
    let μ₁ : ℝ := u₁ / 100
    let τ₁₁ : ℝ := if Pr ≤ 1 then μ₁ else μ₁ / 2
    let τ₂₁ : ℝ := if Pr < 1 then 2 * μ₁ else μ₁
    let u₂ : ℝ := (6 / 5 : ℝ) * ceSoundSpeed R Cᵥ TC
    let TH₂ : ℝ := 634 / 625
    let μ₂ : ℝ := u₂ / 100
    let τ₁₂ : ℝ := if Pr ≤ 1 then μ₂ else μ₂ / 2
    let τ₂₂ : ℝ := if Pr < 1 then 2 * μ₂ else μ₂
    (adiabaticExp R Cᵥ = 7 / 5 ∧
     couetteMachNumber u₁ R Cᵥ TC = 1 / 2 ∧
     eckertNumber u₁ R Cᵥ TC TH₁ = 4 ∧
     reynoldsNumber (couetteInitDensity R TC) u₁ Ly (shearViscosity Pr τ₁₁ τ₂₁ p₀) = 100 ∧
     SatisfiesNSFOrder2 Pr τ₁₁ τ₂₁ R Cᵥ
       (fun z ↦ p₀ / (R * couetteAnalyticTemp TC TH₁ u₁ R Cᵥ Pr Ly (z.2.2 1)))
       (fun z ↦ couetteAnalyticTemp TC TH₁ u₁ R Cᵥ Pr Ly (z.2.2 1))
       (fun z ↦ couetteInitVelocity u₁ Ly z.2.2) t (ε * t) x ∧
     nsStressTensor Pr τ₁₁ τ₂₁ R Cᵥ
       (fun z ↦ pressure (p₀ / (R * couetteAnalyticTemp TC TH₁ u₁ R Cᵥ Pr Ly (z.2.2 1))) R
         (couetteAnalyticTemp TC TH₁ u₁ R Cᵥ Pr Ly (z.2.2 1)))
       (fun z ↦ couetteInitVelocity u₁ Ly z.2.2) t (ε * t) x 0 1 ≠ 0 ∧
     viscousHeatingVec Pr τ₁₁ τ₂₁ R Cᵥ
       (fun z ↦ pressure (p₀ / (R * couetteAnalyticTemp TC TH₁ u₁ R Cᵥ Pr Ly (z.2.2 1))) R
         (couetteAnalyticTemp TC TH₁ u₁ R Cᵥ Pr Ly (z.2.2 1)))
       (fun z ↦ couetteInitVelocity u₁ Ly z.2.2) t (ε * t) x 1 ≠ 0) ∧
    (adiabaticExp R Cᵥ = 7 / 5 ∧
     couetteMachNumber u₂ R Cᵥ TC = 6 / 5 ∧
     eckertNumber u₂ R Cᵥ TC TH₂ = 40 ∧
     reynoldsNumber (couetteInitDensity R TC) u₂ Ly (shearViscosity Pr τ₁₂ τ₂₂ p₀) = 100 ∧
     SatisfiesNSFOrder2 Pr τ₁₂ τ₂₂ R Cᵥ
       (fun z ↦ p₀ / (R * couetteAnalyticTemp TC TH₂ u₂ R Cᵥ Pr Ly (z.2.2 1)))
       (fun z ↦ couetteAnalyticTemp TC TH₂ u₂ R Cᵥ Pr Ly (z.2.2 1))
       (fun z ↦ couetteInitVelocity u₂ Ly z.2.2) t (ε * t) x ∧
     nsStressTensor Pr τ₁₂ τ₂₂ R Cᵥ
       (fun z ↦ pressure (p₀ / (R * couetteAnalyticTemp TC TH₂ u₂ R Cᵥ Pr Ly (z.2.2 1))) R
         (couetteAnalyticTemp TC TH₂ u₂ R Cᵥ Pr Ly (z.2.2 1)))
       (fun z ↦ couetteInitVelocity u₂ Ly z.2.2) t (ε * t) x 0 1 ≠ 0 ∧
     viscousHeatingVec Pr τ₁₂ τ₂₂ R Cᵥ
       (fun z ↦ pressure (p₀ / (R * couetteAnalyticTemp TC TH₂ u₂ R Cᵥ Pr Ly (z.2.2 1))) R
         (couetteAnalyticTemp TC TH₂ u₂ R Cᵥ Pr Ly (z.2.2 1)))
       (fun z ↦ couetteInitVelocity u₂ Ly z.2.2) t (ε * t) x 1 ≠ 0) := by
  rcases couette_regime_helper (1 / 2) 4 Pr (41 / 40) t ε (by norm_num) hPr (by norm_num)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) with ⟨a1, b1, c1, d1, _, f1, g1, h1⟩
  rcases couette_regime_helper (6 / 5) 40 Pr (634 / 625) t ε (by norm_num) hPr (by norm_num)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) with ⟨a2, b2, c2, d2, _, f2, g2, h2⟩
  exact ⟨⟨a1, b1, c1, d1, f1, g1, h1⟩, ⟨a2, b2, c2, d2, f2, g2, h2⟩⟩

end Papers.arxiv_2510_04197
