module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Pierre Marchand, Axel
   Modave, Timothée Raynaud, "Preconditioning of GMRES for Helmholtz problems with quasimodes",
   arXiv:2511.04512 (v1), https://arxiv.org/abs/2511.04512v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import Papers.arxiv_2511_04512.Quasimodes

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Incident Plane Waves, Perfectly Matched Layers, and Closed Rectangular Cavity Modes

Formalizes the PDE/PML scattering formulation (`eq:helmholtzPB`) and closed rectangular cavity
resonance spectrum (`eq:quasimodes`) in Section 4 (`sec:num`) of Dolean–Marchand–Modave–Raynaud
(`arXiv:2511.04512v1`) under standard Lean axioms:

* `incidentPlaneWave`: the time-harmonic incident plane wave `u_inc(x, y) = exp(i k (cos θ x +
  sin θ y))`, with `C^∞` regularity, unit modulus, exact pointwise Helmholtz identity
  `-Δ u_inc - k² u_inc = 0`, and `Elasticity.IsWeakHelmholtzOn (k ^ 2) Ω u_inc`.
* `pmlDamping`, `pmlStretch`, `pmlOperator`: the PML absorption profile `σ`, complex coordinate
  stretching `γ(t) = 1 + i σ(t) / k` (nonvanishing everywhere for `k > 0`), and anisotropic PML
  differential operator `∂_x ((γ_y/γ_x) ∂_x u) + ∂_y ((γ_x/γ_y) ∂_y u) + γ_x γ_y k² u`
  (`eq:helmholtzPB`), proving exact reduction to `-Δ u - k² u` on the physical domain
  `(-L_x, L_x) × (-L_y, L_y)` where `σ_x = σ_y = 0` and `γ_x = γ_y = 1`.
* `HasPMLScatteringProblem`: the coupled PML boundary-value problem (`eq:helmholtzPB`) with
  Neumann scattering condition `∂_n u = -∂_n u_inc` on `Γ_obs` and `u = 0` on `Γ_ext`, proving
  that any classical `C²` solution satisfies `-Δ u - k² u = 0` on `Ω_dom`.
* `cavityResonanceWaveNumber`, `closedCavityMode`, `normalizedClosedCavityMode`: the closed
  rectangular cavity `(0, L_O) × (0, l_O)` resonance frequencies
  `k_{m,n} = π √((m + 1/2)² / L_O² + n² / l_O²)` (`m, n ∈ ℕ`, including `m = 0` for `k_{0,3}` and
  `k_{0,13}`) and normalized eigenfunctions `φ_{m,n}`, with `C^∞` regularity, exact Laplacian
  eigenvalue `-k_{m,n}²`, unit `L²` norm, exact Dirichlet boundary condition on the left edge
  `x = 0`, and exact homogeneous Neumann boundary condition on the remaining three edges.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_04512

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Real

/-! ### 1. Incident plane wave `u_inc` (`main.tex`, line 218) -/

section IncidentPlaneWave

/-- Incident time-harmonic plane wave `u_inc(x, y) = exp(i k (cos θ · x + sin θ · y))` with wave
number `k` and incident angle `θ` (`main.tex`, line 218). -/
@[expose] def incidentPlaneWave (k θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * ((k * (Real.cos θ * x 0 + Real.sin θ * x 1) : ℝ) : ℂ))

theorem incidentPlaneWave_def (k θ : ℝ) :
    incidentPlaneWave k θ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * ((k * (Real.cos θ * x 0 + Real.sin θ * x 1) : ℝ) : ℂ)) := rfl

@[simp]
theorem incidentPlaneWave_apply (k θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    incidentPlaneWave k θ x =
      Complex.exp (Complex.I * ((k * (Real.cos θ * x 0 + Real.sin θ * x 1) : ℝ) : ℂ)) := rfl

/-- The incident plane wave has unit modulus everywhere: `‖u_inc(x)‖ = 1`. -/
theorem norm_incidentPlaneWave (k θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖incidentPlaneWave k θ x‖ = 1 := by
  rw [incidentPlaneWave_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The incident plane wave is globally `C^∞`. -/
theorem contDiff_incidentPlaneWave (k θ : ℝ) :
    ContDiff ℝ ⊤ (incidentPlaneWave k θ) := by
  have hlin : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).contDiff
  have hx0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp hlin : ContDiff ℝ ⊤ _)
  have hx1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp hlin : ContDiff ℝ ⊤ _)
  have hphase : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.I * ((k * (Real.cos θ * x 0 + Real.sin θ * x 1) : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_const.mul hx0).add (contDiff_const.mul hx1))))
  exact Complex.contDiff_exp.comp hphase

private lemma hasDerivAt_incidentPlaneWave_coord₀ (k θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ incidentPlaneWave k θ (x + t • EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (Complex.I * (k : ℂ) * (Real.cos θ : ℂ) * incidentPlaneWave k θ x) 0 := by
  let b₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have h0 : ∀ t : ℝ, (x + t • b₀) 0 = x 0 + t := fun t ↦ by
    simp [b₀, EuclideanSpace.basisFun_apply]
  have h1 : ∀ t : ℝ, (x + t • b₀) 1 = x 1 := fun t ↦ by
    simp [b₀, EuclideanSpace.basisFun_apply]
  let g : ℝ → ℂ := fun t ↦
    Complex.I * ((k * (Real.cos θ * (x 0 + t) + Real.sin θ * x 1) : ℝ) : ℂ)
  have hg : HasDerivAt g (Complex.I * (k : ℂ) * (Real.cos θ : ℂ)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ k * (Real.cos θ * (x 0 + t) + Real.sin θ * x 1))
        (k * Real.cos θ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul (Real.cos θ) |>.add_const
        (Real.sin θ * x 1)).const_mul k
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
    simpa [g, Complex.ofRealCLM_apply, mul_assoc] using hc.const_mul Complex.I
  have hexp := hg.cexp
  have heq : (fun t : ℝ ↦ incidentPlaneWave k θ (x + t • b₀)) = fun t ↦ Complex.exp (g t) := by
    ext t; simp [incidentPlaneWave_apply, g, h0 t, h1 t]
  rw [heq]
  convert hexp using 1
  simp [g, incidentPlaneWave_apply, mul_comm, mul_left_comm]

private lemma hasDerivAt_incidentPlaneWave_coord₁ (k θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ incidentPlaneWave k θ (x + t • EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (Complex.I * (k : ℂ) * (Real.sin θ : ℂ) * incidentPlaneWave k θ x) 0 := by
  let b₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have h0 : ∀ t : ℝ, (x + t • b₁) 0 = x 0 := fun t ↦ by
    simp [b₁, EuclideanSpace.basisFun_apply]
  have h1 : ∀ t : ℝ, (x + t • b₁) 1 = x 1 + t := fun t ↦ by
    simp [b₁, EuclideanSpace.basisFun_apply]
  let g : ℝ → ℂ := fun t ↦
    Complex.I * ((k * (Real.cos θ * x 0 + Real.sin θ * (x 1 + t)) : ℝ) : ℂ)
  have hg : HasDerivAt g (Complex.I * (k : ℂ) * (Real.sin θ : ℂ)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ k * (Real.cos θ * x 0 + Real.sin θ * (x 1 + t)))
        (k * Real.sin θ) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (x 1)).const_mul (Real.sin θ)).const_add
        (Real.cos θ * x 0)).const_mul k
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
    simpa [g, Complex.ofRealCLM_apply, mul_assoc] using hc.const_mul Complex.I
  have hexp := hg.cexp
  have heq : (fun t : ℝ ↦ incidentPlaneWave k θ (x + t • b₁)) = fun t ↦ Complex.exp (g t) := by
    ext t; simp [incidentPlaneWave_apply, g, h0 t, h1 t]
  rw [heq]
  convert hexp using 1
  simp [g, incidentPlaneWave_apply, mul_comm, mul_left_comm]

/-- First directional Fréchet derivatives of `incidentPlaneWave`. -/
theorem fderiv_incidentPlaneWave_basis (k θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (incidentPlaneWave k θ) x (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      Complex.I * (k : ℂ) * (Real.cos θ : ℂ) * incidentPlaneWave k θ x ∧
    fderiv ℝ (incidentPlaneWave k θ) x (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      Complex.I * (k : ℂ) * (Real.sin θ : ℂ) * incidentPlaneWave k θ x := by
  have hd : DifferentiableAt ℝ (incidentPlaneWave k θ) x :=
    ((contDiff_incidentPlaneWave k θ).differentiable (by simp)) x
  refine ⟨?_, ?_⟩
  · rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
    exact (hasDerivAt_incidentPlaneWave_coord₀ k θ x).deriv
  · rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
    exact (hasDerivAt_incidentPlaneWave_coord₁ k θ x).deriv

/-- Pointwise Laplacian of the incident plane wave: `Δ u_inc(x) = -k² u_inc(x)`. -/
theorem laplacian_incidentPlaneWave (k θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (incidentPlaneWave k θ) x = -((k ^ 2 : ℝ) : ℂ) * incidentPlaneWave k θ x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsm := contDiff_incidentPlaneWave k θ
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ (incidentPlaneWave k θ)) x :=
    ((hsm.of_le le_top : ContDiff ℝ 2 _).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf2, Fin.sum_univ_two]
  have hd1 : Differentiable ℝ (incidentPlaneWave k θ) := hsm.differentiable (by simp)
  have h0_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (incidentPlaneWave k θ) y (b 0)) =
      fun y ↦ (Complex.I * (k : ℂ) * (Real.cos θ : ℂ)) * incidentPlaneWave k θ y :=
    funext fun y ↦ (fderiv_incidentPlaneWave_basis k θ y).1
  have h1_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (incidentPlaneWave k θ) y (b 1)) =
      fun y ↦ (Complex.I * (k : ℂ) * (Real.sin θ : ℂ)) * incidentPlaneWave k θ y :=
    funext fun y ↦ (fderiv_incidentPlaneWave_basis k θ y).2
  have hdd0 : fderiv ℝ (fun y ↦ fderiv ℝ (incidentPlaneWave k θ) y (b 0)) x (b 0) =
      (Complex.I * (k : ℂ) * (Real.cos θ : ℂ)) *
        (Complex.I * (k : ℂ) * (Real.cos θ : ℂ) * incidentPlaneWave k θ x) := by
    rw [h0_eq, fderiv_const_mul (hd1 x), smul_apply, smul_eq_mul,
      (fderiv_incidentPlaneWave_basis k θ x).1]
  have hdd1 : fderiv ℝ (fun y ↦ fderiv ℝ (incidentPlaneWave k θ) y (b 1)) x (b 1) =
      (Complex.I * (k : ℂ) * (Real.sin θ : ℂ)) *
        (Complex.I * (k : ℂ) * (Real.sin θ : ℂ) * incidentPlaneWave k θ x) := by
    rw [h1_eq, fderiv_const_mul (hd1 x), smul_apply, smul_eq_mul,
      (fderiv_incidentPlaneWave_basis k θ x).2]
  rw [hdd0, hdd1]
  have htrig : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  calc (Complex.I * (k : ℂ) * (Real.cos θ : ℂ)) *
          (Complex.I * (k : ℂ) * (Real.cos θ : ℂ) * incidentPlaneWave k θ x) +
        (Complex.I * (k : ℂ) * (Real.sin θ : ℂ)) *
          (Complex.I * (k : ℂ) * (Real.sin θ : ℂ) * incidentPlaneWave k θ x)
      = Complex.I ^ 2 * (k : ℂ) ^ 2 *
          ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * incidentPlaneWave k θ x := by ring
    _ = -((k ^ 2 : ℝ) : ℂ) * incidentPlaneWave k θ x := by
        rw [Complex.I_sq, htrig]; push_cast; ring

/-- The incident plane wave satisfies the homogeneous Helmholtz equation `-Δ u_inc - k² u_inc = 0`
pointwise on `ℝ²` and weakly on every open set `Ω ⊆ ℝ²`. -/
theorem incidentPlaneWave_helmholtz (k θ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      -Δ (incidentPlaneWave k θ) x - ((k ^ 2 : ℝ) : ℂ) * incidentPlaneWave k θ x = 0) ∧
    Elasticity.IsWeakHelmholtzOn (k ^ 2) Ω (incidentPlaneWave k θ) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [laplacian_incidentPlaneWave]; ring
  · refine Elasticity.IsWeakHelmholtzOn.of_contDiffOn
      ((contDiff_incidentPlaneWave k θ).of_le le_top).contDiffOn fun x _ ↦ ?_
    rw [laplacian_incidentPlaneWave, Complex.real_smul]; push_cast; ring

end IncidentPlaneWave

/-! ### 2. Perfectly Matched Layers (PML) and reduction to Helmholtz (`eq:helmholtzPB`) -/

section PMLFormulation

/-- One-dimensional PML absorption profile (`main.tex`, lines 228–230):
`σ(t) = 1 / (L_pml - |t| + L)` for `|t| ≥ L` (`t ∉ (-L, L)`) and `0` on `(-L, L)`. -/
@[expose] def pmlDamping (L L_pml t : ℝ) : ℝ :=
  if |t| < L then 0 else 1 / (L_pml - |t| + L)

theorem pmlDamping_def (L L_pml t : ℝ) :
    pmlDamping L L_pml t = if |t| < L then 0 else 1 / (L_pml - |t| + L) := rfl

@[simp]
theorem pmlDamping_of_abs_lt {L L_pml t : ℝ} (ht : |t| < L) :
    pmlDamping L L_pml t = 0 := by
  simp [pmlDamping_def, ht]

theorem pmlDamping_of_le_abs {L L_pml t : ℝ} (ht : L ≤ |t|) :
    pmlDamping L L_pml t = 1 / (L_pml - |t| + L) := by
  simp [pmlDamping_def, not_lt.mpr ht]

/-- Nonnegativity of `pmlDamping` throughout the physical domain `(-L, L)` and the PML strip
`L ≤ |t| < L + L_pml`. -/
theorem pmlDamping_nonneg {L L_pml t : ℝ} (ht : |t| < L + L_pml) :
    0 ≤ pmlDamping L L_pml t := by
  by_cases hlt : |t| < L
  · simp [hlt]
  · rw [pmlDamping_of_le_abs (not_lt.mp hlt)]
    exact one_div_nonneg.mpr (by linarith)

/-- Strictly positive damping in the PML layer `L ≤ |t| < L + L_pml`. -/
theorem pmlDamping_pos {L L_pml t : ℝ} (hlo : L ≤ |t|) (hhi : |t| < L + L_pml) :
    0 < pmlDamping L L_pml t := by
  rw [pmlDamping_of_le_abs hlo]
  exact one_div_pos.mpr (by linarith)

/-- Complex PML coordinate stretching function `γ(t) = 1 + i σ(t) / k` (`main.tex`, line 224). -/
@[expose] def pmlStretch (k L L_pml t : ℝ) : ℂ :=
  1 + Complex.I * ((pmlDamping L L_pml t / k : ℝ) : ℂ)

theorem pmlStretch_def (k L L_pml t : ℝ) :
    pmlStretch k L L_pml t = 1 + Complex.I * ((pmlDamping L L_pml t / k : ℝ) : ℂ) := rfl

/-- In the interior physical region `|t| < L`, the PML stretching function equals `1`. -/
@[simp]
theorem pmlStretch_of_abs_lt {k L L_pml t : ℝ} (ht : |t| < L) :
    pmlStretch k L L_pml t = 1 := by
  simp [pmlStretch_def, ht]

/-- Because `Re(γ(t)) = 1`, `pmlStretch` never vanishes anywhere on `ℝ`. -/
theorem pmlStretch_ne_zero (k L L_pml t : ℝ) :
    pmlStretch k L L_pml t ≠ 0 := by
  intro h0
  have hre := congr_arg Complex.re h0
  simp [pmlStretch_def] at hre

/-- On the physical strip `|t| < L`, `pmlStretch` is locally constant with zero derivative. -/
theorem deriv_pmlStretch_of_abs_lt {k L L_pml t : ℝ} (ht : |t| < L) :
    deriv (pmlStretch k L L_pml) t = 0 := by
  have hev : pmlStretch k L L_pml =ᶠ[𝓝 t] fun _ ↦ (1 : ℂ) := by
    have hop : IsOpen {s : ℝ | |s| < L} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hop.mem_nhds ht] with s hs
    exact pmlStretch_of_abs_lt hs
  rw [hev.deriv_eq]
  simp

/-- Pointwise PML differential operator (`main.tex`, lines 235–237):
`∂_x ((γ_y(y)/γ_x(x)) ∂_x u) + ∂_y ((γ_x(x)/γ_y(y)) ∂_y u) + γ_x(x) γ_y(y) k² u`. -/
def pmlOperator (k L_x L_y L_pml : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let γx : ℝ → ℂ := pmlStretch k L_x L_pml
  let γy : ℝ → ℂ := pmlStretch k L_y L_pml
  deriv (fun s ↦ (γy (x 1) / γx s) *
      fderiv ℝ u (WithLp.toLp 2 ![s, x 1]) (b 0)) (x 0) +
    deriv (fun t ↦ (γx (x 0) / γy t) *
      fderiv ℝ u (WithLp.toLp 2 ![x 0, t]) (b 1)) (x 1) +
    γx (x 0) * γy (x 1) * ((k ^ 2 : ℝ) : ℂ) * u x

/-- On the truncated physical rectangle `(-L_x, L_x) × (-L_y, L_y)`, `γ_x = γ_y = 1` with zero
derivatives, so `pmlOperator` reduces identically to `Δ u x + k² u x = -(-Δ u x - k² u x)`
(`eq:helmholtzPB` reduces to the classical Helmholtz equation). -/
theorem pmlOperator_eq_laplacian_add_of_mem_box {k L_x L_y L_pml : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 2 u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : |x 0| < L_x) (hx1 : |x 1| < L_y) :
    pmlOperator k L_x L_y L_pml u x = Δ u x + ((k ^ 2 : ℝ) : ℂ) * u x ∧
      (pmlOperator k L_x L_y L_pml u x = 0 ↔
        -Δ u x - ((k ^ 2 : ℝ) : ℂ) * u x = 0) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hop0 : IsOpen {s : ℝ | |s| < L_x} := isOpen_lt continuous_abs continuous_const
  have hop1 : IsOpen {t : ℝ | |t| < L_y} := isOpen_lt continuous_abs continuous_const
  have hev0 : (fun s : ℝ ↦ (pmlStretch k L_y L_pml (x 1) / pmlStretch k L_x L_pml s) *
      fderiv ℝ u (WithLp.toLp 2 ![s, x 1]) (b 0)) =ᶠ[𝓝 (x 0)]
      fun s ↦ fderiv ℝ u (x + (s - x 0) • b 0) (b 0) := by
    filter_upwards [hop0.mem_nhds hx0] with s hs
    have hpt : (WithLp.toLp 2 ![s, x 1] : EuclideanSpace ℝ (Fin 2)) = x + (s - x 0) • b 0 := by
      ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
    rw [pmlStretch_of_abs_lt hx1, pmlStretch_of_abs_lt hs, div_one, one_mul, hpt]
  have hev1 : (fun t : ℝ ↦ (pmlStretch k L_x L_pml (x 0) / pmlStretch k L_y L_pml t) *
      fderiv ℝ u (WithLp.toLp 2 ![x 0, t]) (b 1)) =ᶠ[𝓝 (x 1)]
      fun t ↦ fderiv ℝ u (x + (t - x 1) • b 1) (b 1) := by
    filter_upwards [hop1.mem_nhds hx1] with t ht
    have hpt : (WithLp.toLp 2 ![x 0, t] : EuclideanSpace ℝ (Fin 2)) = x + (t - x 1) • b 1 := by
      ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
    rw [pmlStretch_of_abs_lt hx0, pmlStretch_of_abs_lt ht, div_one, one_mul, hpt]
  have hdf_u : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hd0 : deriv (fun s ↦ fderiv ℝ u (x + (s - x 0) • b 0) (b 0)) (x 0) =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (b 0)) x (b 0) := by
    let g0 : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ fderiv ℝ u y (b 0)
    have hg0 : DifferentiableAt ℝ g0 (x + (x 0 - x 0) • b 0) := by
      simpa using (hdf_u x).clm_apply (differentiableAt_const _)
    have hpath : HasDerivAt (fun s : ℝ ↦ x + (s - x 0) • b 0) (b 0) (x 0) := by
      simpa using (((hasDerivAt_id (x 0)).sub_const (x 0)).smul_const (b 0)).const_add x
    have hcomp := hg0.hasFDerivAt.comp_hasDerivAt (x 0) hpath
    have hpt0 : x + (x 0 - x 0) • b 0 = x := by simp
    rw [hpt0] at hcomp
    change deriv (g0 ∘ fun s : ℝ ↦ x + (s - x 0) • b 0) (x 0) = _
    rw [hcomp.deriv]
  have hd1 : deriv (fun t ↦ fderiv ℝ u (x + (t - x 1) • b 1) (b 1)) (x 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (b 1)) x (b 1) := by
    let g1 : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ fderiv ℝ u y (b 1)
    have hg1 : DifferentiableAt ℝ g1 (x + (x 1 - x 1) • b 1) := by
      simpa using (hdf_u x).clm_apply (differentiableAt_const _)
    have hpath : HasDerivAt (fun t : ℝ ↦ x + (t - x 1) • b 1) (b 1) (x 1) := by
      simpa using (((hasDerivAt_id (x 1)).sub_const (x 1)).smul_const (b 1)).const_add x
    have hcomp := hg1.hasFDerivAt.comp_hasDerivAt (x 1) hpath
    have hpt1 : x + (x 1 - x 1) • b 1 = x := by simp
    rw [hpt1] at hcomp
    change deriv (g1 ∘ fun t : ℝ ↦ x + (t - x 1) • b 1) (x 1) = _
    rw [hcomp.deriv]
  have hΔ : Δ u x =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (b 0)) x (b 0) +
      fderiv ℝ (fun y ↦ fderiv ℝ u y (b 1)) x (b 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hdf_u x), Fin.sum_univ_two]
  have hpml : pmlOperator k L_x L_y L_pml u x = Δ u x + ((k ^ 2 : ℝ) : ℂ) * u x := by
    dsimp only [pmlOperator]
    rw [hev0.deriv_eq, hev1.deriv_eq, hd0, hd1, pmlStretch_of_abs_lt hx0, pmlStretch_of_abs_lt hx1,
      one_mul, one_mul, ← hΔ]
  refine ⟨hpml, ?_⟩
  rw [hpml]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- Coupled PML scattering boundary-value problem (`eq:helmholtzPB`, lines 232–242):
1. `pmlOperator k L_x L_y L_pml u x = 0` throughout the physical-plus-PML computational domain
   `Ω_comp = Ω_dom ∪ Ω_pml`;
2. `u` satisfies the classical Helmholtz equation `-Δ u - k² u = 0` on `Ω_dom`;
3. `u + u_inc` satisfies the homogeneous weak Neumann boundary condition `∂_n (u + u_inc) = 0`
   on the obstacle boundary `Γ_obs` (equivalently `∂_n u = -∂_n u_inc` on `Γ_obs`);
4. `u` vanishes on the exterior PML boundary `Γ_ext`. -/
def HasPMLScatteringProblem (k θ L_x L_y L_pml : ℝ)
    (Ω_dom Ω_comp : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ_obs Γ_ext : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ 2 u ∧
    Ω_dom ≤ Ω_comp ∧
    (∀ x ∈ (Ω_dom : Set (EuclideanSpace ℝ (Fin 2))), |x 0| < L_x ∧ |x 1| < L_y) ∧
    (∀ x ∈ (Ω_comp : Set (EuclideanSpace ℝ (Fin 2))), pmlOperator k L_x L_y L_pml u x = 0) ∧
    HasWeakNeumannBC Ω_dom Γ_obs k (fun x ↦ u x + incidentPlaneWave k θ x) 0 ∧
    (∀ x ∈ Γ_ext, u x = 0)

/-- Any classical `C²` solution of `HasPMLScatteringProblem` satisfies `-Δ u - k² u = 0`
pointwise on `Ω_dom` and `Elasticity.IsWeakHelmholtzOn (k ^ 2) Ω_dom u`. -/
theorem HasPMLScatteringProblem.helmholtz_on_dom {k θ L_x L_y L_pml : ℝ}
    {Ω_dom Ω_comp : Opens (EuclideanSpace ℝ (Fin 2))}
    {Γ_obs Γ_ext : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h : HasPMLScatteringProblem k θ L_x L_y L_pml Ω_dom Ω_comp Γ_obs Γ_ext u) :
    (∀ x ∈ (Ω_dom : Set (EuclideanSpace ℝ (Fin 2))),
      -Δ u x - ((k ^ 2 : ℝ) : ℂ) * u x = 0) ∧
    Elasticity.IsWeakHelmholtzOn (k ^ 2) Ω_dom u := by
  rcases h with ⟨hu, hle, hbox, hpml, -, -⟩
  have hpt : ∀ x ∈ (Ω_dom : Set (EuclideanSpace ℝ (Fin 2))),
      -Δ u x - ((k ^ 2 : ℝ) : ℂ) * u x = 0 := fun x hx ↦
    ((pmlOperator_eq_laplacian_add_of_mem_box hu (hbox x hx).1 (hbox x hx).2).2).mp
      (hpml x (hle hx))
  refine ⟨hpt, Elasticity.IsWeakHelmholtzOn.of_contDiffOn hu.contDiffOn fun x hx ↦ ?_⟩
  have h0 := hpt x hx
  rw [Complex.real_smul]; push_cast at h0 ⊢
  calc Δ u x + (k : ℂ) ^ 2 * u x = -(-Δ u x - (k : ℂ) ^ 2 * u x) := by ring
    _ = 0 := by rw [h0, neg_zero]

end PMLFormulation

/-! ### 3. Closed rectangular cavity modes and resonance frequencies (`eq:quasimodes`) -/

section ClosedCavityModes

/-- Closed rectangular cavity resonance wave numbers (`eq:quasimodes`, line 249, corrected to
include `m = 0` so `k_{0,3}` and `k_{0,13}` on lines 273 and 297 are covered):
`k_{m,n} = π * √((m + 1/2)² / L_O² + n² / l_O²)`. -/
@[expose] def cavityResonanceWaveNumber (L_O l_O : ℝ) (m n : ℕ) : ℝ :=
  π * Real.sqrt (((m : ℝ) + 1 / 2) ^ 2 / L_O ^ 2 + (n : ℝ) ^ 2 / l_O ^ 2)

theorem cavityResonanceWaveNumber_def (L_O l_O : ℝ) (m n : ℕ) :
    cavityResonanceWaveNumber L_O l_O m n =
      π * Real.sqrt (((m : ℝ) + 1 / 2) ^ 2 / L_O ^ 2 + (n : ℝ) ^ 2 / l_O ^ 2) := rfl

/-- Strictly positive resonance wave number whenever `0 < L_O` and `0 < l_O` (even for `m = 0`,
`n = 0`). -/
theorem cavityResonanceWaveNumber_pos {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O) (m n : ℕ) :
    0 < cavityResonanceWaveNumber L_O l_O m n := by
  rw [cavityResonanceWaveNumber_def]
  have hterm1 : 0 < ((m : ℝ) + 1 / 2) ^ 2 / L_O ^ 2 := by positivity
  have hterm2 : 0 ≤ (n : ℝ) ^ 2 / l_O ^ 2 := by positivity
  exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by linarith))

/-- Square of the closed cavity resonance wave number:
`k_{m,n}² = ((m + 1/2) π / L_O)² + (n π / l_O)²`. -/
theorem cavityResonanceWaveNumber_sq {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O) (m n : ℕ) :
    cavityResonanceWaveNumber L_O l_O m n ^ 2 =
      (((m : ℝ) + 1 / 2) * π / L_O) ^ 2 + ((n : ℝ) * π / l_O) ^ 2 := by
  rw [cavityResonanceWaveNumber_def, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hL.ne', hl.ne']

/-- Unnormalized closed rectangular cavity eigenfunction on `(0, L_O) × (0, l_O)` satisfying
Dirichlet BC at `x₀ = 0` and Neumann BC at `x₀ = L_O`, `x₁ = 0`, and `x₁ = l_O`:
`φ_{m,n}(x) = sin((m + 1/2) π x₀ / L_O) * cos(n π x₁ / l_O)`. -/
@[expose] def closedCavityMode (L_O l_O : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (((m : ℝ) + 1 / 2) * π * x 0 / L_O) * Real.cos ((n : ℝ) * π * x 1 / l_O)

theorem closedCavityMode_def (L_O l_O : ℝ) (m n : ℕ) :
    closedCavityMode L_O l_O m n = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (((m : ℝ) + 1 / 2) * π * x 0 / L_O) * Real.cos ((n : ℝ) * π * x 1 / l_O) := rfl

@[simp]
theorem closedCavityMode_apply (L_O l_O : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    closedCavityMode L_O l_O m n x =
      Real.sin (((m : ℝ) + 1 / 2) * π * x 0 / L_O) * Real.cos ((n : ℝ) * π * x 1 / l_O) := rfl

/-- `L²`-normalized closed rectangular cavity eigenfunction on `(0, L_O) × (0, l_O)`. -/
@[expose] def normalizedClosedCavityMode (L_O l_O : ℝ) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (2 / L_O) * Real.sqrt (if n = 0 then 1 / l_O else 2 / l_O) *
    closedCavityMode L_O l_O m n x

theorem normalizedClosedCavityMode_def (L_O l_O : ℝ) (m n : ℕ) :
    normalizedClosedCavityMode L_O l_O m n = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt (2 / L_O) * Real.sqrt (if n = 0 then 1 / l_O else 2 / l_O) *
        closedCavityMode L_O l_O m n x := rfl

@[simp]
theorem normalizedClosedCavityMode_apply (L_O l_O : ℝ) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    normalizedClosedCavityMode L_O l_O m n x =
      Real.sqrt (2 / L_O) * Real.sqrt (if n = 0 then 1 / l_O else 2 / l_O) *
        closedCavityMode L_O l_O m n x := rfl

/-- Every closed rectangular cavity mode is globally `C^∞`. -/
theorem contDiff_closedCavityMode (L_O l_O : ℝ) (m n : ℕ) :
    ContDiff ℝ ⊤ (closedCavityMode L_O l_O m n) := by
  have hlin : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).contDiff
  have hx0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp hlin : ContDiff ℝ ⊤ _)
  have hx1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp hlin : ContDiff ℝ ⊤ _)
  have hs : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (((m : ℝ) + 1 / 2) * π * x 0 / L_O)) := by
    fun_prop
  have hc : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos ((n : ℝ) * π * x 1 / l_O)) := by
    fun_prop
  exact hs.mul hc

/-- Every normalized closed cavity mode is globally `C^∞`. -/
theorem contDiff_normalizedClosedCavityMode (L_O l_O : ℝ) (m n : ℕ) :
    ContDiff ℝ ⊤ (normalizedClosedCavityMode L_O l_O m n) :=
  contDiff_const.mul (contDiff_closedCavityMode L_O l_O m n)

private lemma second_dir_deriv_sin_linear (a c t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ a * Real.sin (c * r)) s) t =
      -(c ^ 2) * (a * Real.sin (c * t)) := by
  have hd1 : ∀ s : ℝ, deriv (fun r ↦ a * Real.sin (c * r)) s =
      a * c * Real.cos (c * s) := fun s ↦ by
    have h : HasDerivAt (fun r : ℝ ↦ a * Real.sin (c * r))
        (a * (Real.cos (c * s) * (c * 1))) s :=
      ((hasDerivAt_id s).const_mul c).sin.const_mul a
    rw [h.deriv]; ring
  have hfn : (fun s ↦ deriv (fun r ↦ a * Real.sin (c * r)) s) =
      fun s ↦ a * c * Real.cos (c * s) := funext hd1
  rw [hfn]
  have h2 : HasDerivAt (fun s : ℝ ↦ a * c * Real.cos (c * s))
      (a * c * (-Real.sin (c * t) * (c * 1))) t :=
    ((hasDerivAt_id t).const_mul c).cos.const_mul (a * c)
  rw [h2.deriv]; ring

private lemma second_dir_deriv_cos_linear (a c t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ a * Real.cos (c * r)) s) t =
      -(c ^ 2) * (a * Real.cos (c * t)) := by
  have hd1 : ∀ s : ℝ, deriv (fun r ↦ a * Real.cos (c * r)) s =
      -(a * c * Real.sin (c * s)) := fun s ↦ by
    have h : HasDerivAt (fun r : ℝ ↦ a * Real.cos (c * r))
        (a * (-Real.sin (c * s) * (c * 1))) s :=
      ((hasDerivAt_id s).const_mul c).cos.const_mul a
    rw [h.deriv]; ring
  have hfn : (fun s ↦ deriv (fun r ↦ a * Real.cos (c * r)) s) =
      fun s ↦ -(a * c * Real.sin (c * s)) := funext hd1
  rw [hfn]
  have h2 : HasDerivAt (fun s : ℝ ↦ -(a * c * Real.sin (c * s)))
      (-(a * c * (Real.cos (c * t) * (c * 1)))) t :=
    (((hasDerivAt_id t).const_mul c).sin.const_mul (a * c)).neg
  rw [h2.deriv]; ring

/-- Pointwise Laplacian eigenvalue equation for `closedCavityMode`:
`Δ φ_{m,n}(x) = -k_{m,n}² φ_{m,n}(x)` for `0 < L_O` and `0 < l_O`. -/
theorem laplacian_closedCavityMode {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (closedCavityMode L_O l_O m n) x =
      -(cavityResonanceWaveNumber L_O l_O m n ^ 2) * closedCavityMode L_O l_O m n x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsm := contDiff_closedCavityMode L_O l_O m n
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ (closedCavityMode L_O l_O m n)) x :=
    ((hsm.of_le le_top : ContDiff ℝ 2 _).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf2, Fin.sum_univ_two]
  have hd1 : Differentiable ℝ (closedCavityMode L_O l_O m n) := hsm.differentiable (by simp)
  have hdf_u : Differentiable ℝ (fderiv ℝ (closedCavityMode L_O l_O m n)) :=
    (hsm.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  let cx : ℝ := ((m : ℝ) + 1 / 2) * π / L_O
  let cy : ℝ := (n : ℝ) * π / l_O
  have hdir0 : fderiv ℝ (fun y ↦ fderiv ℝ (closedCavityMode L_O l_O m n) y (b 0)) x (b 0) =
      -(cx ^ 2) * closedCavityMode L_O l_O m n x := by
    let g0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ fderiv ℝ (closedCavityMode L_O l_O m n) y (b 0)
    have hg0_diff : DifferentiableAt ℝ g0 x := (hdf_u x).clm_apply (differentiableAt_const _)
    rw [← hg0_diff.lineDeriv_eq_fderiv, lineDeriv]
    have h_inner : ∀ s : ℝ, g0 (x + s • b 0) =
        deriv (fun r : ℝ ↦ Real.cos (cy * x 1) * Real.sin (cx * r)) (x 0 + s) := fun s ↦ by
      have hd_pt := hd1 (x + s • b 0)
      dsimp only [g0]
      rw [← hd_pt.lineDeriv_eq_fderiv, lineDeriv]
      have hpath : (fun t : ℝ ↦ closedCavityMode L_O l_O m n ((x + s • b 0) + t • b 0)) =
          fun t ↦ Real.cos (cy * x 1) * Real.sin (cx * (x 0 + s + t)) := by
        ext t
        have h0 : ((x + s • b 0) + t • b 0) 0 = x 0 + s + t := by
          simp [b, EuclideanSpace.basisFun_apply]
        have h1 : ((x + s • b 0) + t • b 0) 1 = x 1 := by
          simp [b, EuclideanSpace.basisFun_apply]
        simp only [closedCavityMode_apply, h0, h1, cx, cy]
        ring_nf
      rw [hpath]
      have hcomp := deriv_comp_const_add
        (fun r : ℝ ↦ Real.cos (cy * x 1) * Real.sin (cx * r)) (x 0 + s) 0
      simpa only [add_zero] using hcomp
    have h_outer : (fun s : ℝ ↦ g0 (x + s • b 0)) =
        fun s ↦ deriv (fun r : ℝ ↦ Real.cos (cy * x 1) * Real.sin (cx * r)) (x 0 + s) :=
      funext h_inner
    rw [h_outer]
    have hcomp2 := deriv_comp_const_add
      (fun u : ℝ ↦ deriv (fun r : ℝ ↦ Real.cos (cy * x 1) * Real.sin (cx * r)) u) (x 0) 0
    simp only [add_zero] at hcomp2
    rw [hcomp2, second_dir_deriv_sin_linear]
    simp only [closedCavityMode_apply, cx, cy]
    ring_nf
  have hdir1 : fderiv ℝ (fun y ↦ fderiv ℝ (closedCavityMode L_O l_O m n) y (b 1)) x (b 1) =
      -(cy ^ 2) * closedCavityMode L_O l_O m n x := by
    let g1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ fderiv ℝ (closedCavityMode L_O l_O m n) y (b 1)
    have hg1_diff : DifferentiableAt ℝ g1 x := (hdf_u x).clm_apply (differentiableAt_const _)
    rw [← hg1_diff.lineDeriv_eq_fderiv, lineDeriv]
    have h_inner : ∀ s : ℝ, g1 (x + s • b 1) =
        deriv (fun r : ℝ ↦ Real.sin (cx * x 0) * Real.cos (cy * r)) (x 1 + s) := fun s ↦ by
      have hd_pt := hd1 (x + s • b 1)
      dsimp only [g1]
      rw [← hd_pt.lineDeriv_eq_fderiv, lineDeriv]
      have hpath : (fun t : ℝ ↦ closedCavityMode L_O l_O m n ((x + s • b 1) + t • b 1)) =
          fun t ↦ Real.sin (cx * x 0) * Real.cos (cy * (x 1 + s + t)) := by
        ext t
        have h0 : ((x + s • b 1) + t • b 1) 0 = x 0 := by
          simp [b, EuclideanSpace.basisFun_apply]
        have h1 : ((x + s • b 1) + t • b 1) 1 = x 1 + s + t := by
          simp [b, EuclideanSpace.basisFun_apply]
        simp only [closedCavityMode_apply, h0, h1, cx, cy]
        ring_nf
      rw [hpath]
      have hcomp := deriv_comp_const_add
        (fun r : ℝ ↦ Real.sin (cx * x 0) * Real.cos (cy * r)) (x 1 + s) 0
      simpa only [add_zero] using hcomp
    have h_outer : (fun s : ℝ ↦ g1 (x + s • b 1)) =
        fun s ↦ deriv (fun r : ℝ ↦ Real.sin (cx * x 0) * Real.cos (cy * r)) (x 1 + s) :=
      funext h_inner
    rw [h_outer]
    have hcomp2 := deriv_comp_const_add
      (fun u : ℝ ↦ deriv (fun r : ℝ ↦ Real.sin (cx * x 0) * Real.cos (cy * r)) u) (x 1) 0
    simp only [add_zero] at hcomp2
    rw [hcomp2, second_dir_deriv_cos_linear]
    simp only [closedCavityMode_apply, cx, cy]
    ring_nf
  rw [hdir0, hdir1, cavityResonanceWaveNumber_sq hL hl m n]
  dsimp only [cx, cy]
  ring

/-- Boundary conditions of the closed rectangular cavity mode on `(0, L_O) × (0, l_O)`
(`main.tex`, line 247):
1. Dirichlet condition `φ_{m,n}(0, x₁) = 0` on the left edge `x₀ = 0`;
2. Neumann condition `∂_{x₀} φ_{m,n}(L_O, x₁) = 0` on the right edge `x₀ = L_O`;
3. Neumann conditions `∂_{x₁} φ_{m,n}(x₀, 0) = 0` and `∂_{x₁} φ_{m,n}(x₀, l_O) = 0` on the bottom
   and top edges `x₁ = 0` and `x₁ = l_O`. -/
theorem closedCavityMode_boundary_conditions {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O)
    (m n : ℕ) :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    (∀ y : ℝ, closedCavityMode L_O l_O m n (WithLp.toLp 2 ![0, y]) = 0) ∧
    (∀ y : ℝ, fderiv ℝ (closedCavityMode L_O l_O m n) (WithLp.toLp 2 ![L_O, y]) (b 0) = 0) ∧
    (∀ x : ℝ, fderiv ℝ (closedCavityMode L_O l_O m n) (WithLp.toLp 2 ![x, 0]) (b 1) = 0) ∧
    (∀ x : ℝ, fderiv ℝ (closedCavityMode L_O l_O m n) (WithLp.toLp 2 ![x, l_O]) (b 1) = 0) := by
  intro b
  have hd : Differentiable ℝ (closedCavityMode L_O l_O m n) :=
    (contDiff_closedCavityMode L_O l_O m n).differentiable (by simp)
  refine ⟨fun y ↦ by simp [closedCavityMode_apply], fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · let pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![L_O, y]
    rw [← (hd pt).lineDeriv_eq_fderiv, lineDeriv]
    have hpath : (fun t : ℝ ↦ closedCavityMode L_O l_O m n (pt + t • b 0)) =
        fun t ↦ Real.cos ((n : ℝ) * π * y / l_O) *
          Real.sin (((m : ℝ) + 1 / 2) * π * (L_O + t) / L_O) := by
      ext t
      have h0 : (pt + t • b 0) 0 = L_O + t := by simp [pt, b, EuclideanSpace.basisFun_apply]
      have h1 : (pt + t • b 0) 1 = y := by simp [pt, b, EuclideanSpace.basisFun_apply]
      simp only [closedCavityMode_apply, h0, h1]; ring
    rw [hpath]
    have hlin : HasDerivAt (fun t : ℝ ↦ ((m : ℝ) + 1 / 2) * π * (L_O + t) / L_O)
        (((m : ℝ) + 1 / 2) * π / L_O) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add L_O).const_mul
        (((m : ℝ) + 1 / 2) * π)).div_const L_O
    have hder := (hlin.sin.const_mul (Real.cos ((n : ℝ) * π * y / l_O))).deriv
    rw [hder]
    have harg : ((m : ℝ) + 1 / 2) * π * (L_O + 0) / L_O = (m : ℝ) * π + π / 2 := by
      field_simp [hL.ne']; ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
    simp
  · let pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
    rw [← (hd pt).lineDeriv_eq_fderiv, lineDeriv]
    have hpath : (fun t : ℝ ↦ closedCavityMode L_O l_O m n (pt + t • b 1)) =
        fun t ↦ Real.sin (((m : ℝ) + 1 / 2) * π * x / L_O) *
          Real.cos ((n : ℝ) * π * t / l_O) := by
      ext t
      have h0 : (pt + t • b 1) 0 = x := by simp [pt, b, EuclideanSpace.basisFun_apply]
      have h1 : (pt + t • b 1) 1 = t := by simp [pt, b, EuclideanSpace.basisFun_apply]
      simp only [closedCavityMode_apply, h0, h1]
    rw [hpath]
    have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * π * t / l_O) ((n : ℝ) * π / l_O) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) * π)).div_const l_O
    have hder := (hlin.cos.const_mul (Real.sin (((m : ℝ) + 1 / 2) * π * x / L_O))).deriv
    rw [hder]
    simp
  · let pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, l_O]
    rw [← (hd pt).lineDeriv_eq_fderiv, lineDeriv]
    have hpath : (fun t : ℝ ↦ closedCavityMode L_O l_O m n (pt + t • b 1)) =
        fun t ↦ Real.sin (((m : ℝ) + 1 / 2) * π * x / L_O) *
          Real.cos ((n : ℝ) * π * (l_O + t) / l_O) := by
      ext t
      have h0 : (pt + t • b 1) 0 = x := by simp [pt, b, EuclideanSpace.basisFun_apply]
      have h1 : (pt + t • b 1) 1 = l_O + t := by simp [pt, b, EuclideanSpace.basisFun_apply]
      simp only [closedCavityMode_apply, h0, h1]
    rw [hpath]
    have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * π * (l_O + t) / l_O) ((n : ℝ) * π / l_O) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add l_O).const_mul ((n : ℝ) * π)).div_const l_O
    have hder := (hlin.cos.const_mul (Real.sin (((m : ℝ) + 1 / 2) * π * x / L_O))).deriv
    rw [hder]
    have harg : (n : ℝ) * π * (l_O + 0) / l_O = (n : ℝ) * π := by
      field_simp [hl.ne']; ring
    rw [harg, Real.sin_nat_mul_pi]
    simp

private lemma mp_toLp_symm_openBox2 (a b : Fin 2 → ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
      (volume.restrict (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin 2))))
      (Measure.pi fun i : Fin 2 ↦ volume.restrict (Ioo (a i) (b i))) := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i)) =
      (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin 2))) := by ext x; simp
  rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).restrict_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

private lemma setIntegral_openBox2_prod (a b : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ) :
    ∫ x in (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
      f 0 (x 0) * f 1 (x 1) =
      (∫ t in Ioo (a 0) (b 0), f 0 t) * (∫ t in Ioo (a 1) (b 1), f 1 t) := by
  have hprod : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f 0 (x 0) * f 1 (x 1)) =
      fun x ↦ ∏ i : Fin 2, f i (x i) := by ext x; simp [Fin.prod_univ_two]
  rw [hprod, ← Fin.prod_univ_two (f := fun i : Fin 2 ↦ ∫ t in Ioo (a i) (b i), f i t),
    ← integral_fintype_prod_eq_prod (μ := fun i ↦ volume.restrict (Ioo (a i) (b i))) f,
    ← (mp_toLp_symm_openBox2 a b).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]
  rfl

private lemma intervalIntegral_sin_half_sq {L : ℝ} (hL : 0 < L) (m : ℕ) :
    ∫ x in (0 : ℝ)..L, Real.sin (((m : ℝ) + 1 / 2) * π * x / L) ^ 2 = L / 2 := by
  have h1 : ∀ x : ℝ, Real.sin (((m : ℝ) + 1 / 2) * π * x / L) ^ 2 =
      (1 - Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * x / L))) / 2 := fun x ↦ by
    have harg : ((2 * m + 1 : ℕ) : ℝ) * (π * x / L) =
        2 * (((m : ℝ) + 1 / 2) * π * x / L) := by push_cast; ring
    rw [harg, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (((m : ℝ) + 1 / 2) * π * x / L)
    linarith
  simp_rw [h1]
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 L := intervalIntegrable_const
  have hint_cos : IntervalIntegrable (fun x : ℝ ↦ Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * x / L)))
      volume 0 L :=
    (Real.continuous_cos.comp
      (continuous_const.mul ((continuous_const.mul continuous_id).div_const L))).intervalIntegrable
      0 L
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint_const hint_cos,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hsub : ∫ x in (0 : ℝ)..L, Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * x / L)) =
      (L / π) * ∫ θ in (0 : ℝ)..π, Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (f := fun x : ℝ ↦ π * x / L) (f' := fun _ : ℝ ↦ π / L)
      (g := fun θ : ℝ ↦ Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ))
      (a := 0) (b := L)
      (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul π).div_const L)
      (continuous_const.continuousOn)
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have h0 : π * 0 / L = 0 := by simp
    have hL' : π * L / L = π := by field_simp [hL.ne']
    rw [h0, hL', intervalIntegral.integral_mul_const] at hcomp
    calc ∫ x in (0 : ℝ)..L, Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * x / L))
        = (L / π) * ((∫ x in (0 : ℝ)..L,
            Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * x / L))) * (π / L)) := by
          field_simp [hL.ne', Real.pi_ne_zero]
      _ = (L / π) * ∫ θ in (0 : ℝ)..π, Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) := by
          rw [← hcomp]; rfl
  rw [hsub]
  have hint_zero : ∫ θ in (0 : ℝ)..π, Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) = 0 := by
    have h := TauCeti.integral_cos_int_mul ((2 * m + 1 : ℕ) : ℤ)
    rcases eq_or_ne ((2 * m + 1 : ℕ) : ℤ) 0 with h0 | hne
    · omega
    · simp only [hne, ↓reduceIte] at h
      exact_mod_cast h
  rw [hint_zero]
  simp

private lemma intervalIntegral_cos_sq {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ∫ y in (0 : ℝ)..l, Real.cos ((n : ℝ) * π * y / l) ^ 2 = if n = 0 then l else l / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]
    have h1 : ∀ y : ℝ, Real.cos ((n : ℝ) * π * y / l) ^ 2 =
        (1 + Real.cos (((2 * n : ℕ) : ℝ) * (π * y / l))) / 2 := fun y ↦ by
      have harg : ((2 * n : ℕ) : ℝ) * (π * y / l) =
          2 * ((n : ℝ) * π * y / l) := by push_cast; ring
      rw [harg, Real.cos_two_mul]
      ring
    simp_rw [h1]
    have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 l :=
      intervalIntegrable_const
    have hint_cos : IntervalIntegrable (fun y : ℝ ↦ Real.cos (((2 * n : ℕ) : ℝ) * (π * y / l)))
        volume 0 l :=
      (Real.continuous_cos.comp
        (continuous_const.mul
          ((continuous_const.mul continuous_id).div_const l))).intervalIntegrable 0 l
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint_const hint_cos,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hsub : ∫ y in (0 : ℝ)..l, Real.cos (((2 * n : ℕ) : ℝ) * (π * y / l)) =
        (l / π) * ∫ θ in (0 : ℝ)..π, Real.cos (((2 * n : ℕ) : ℝ) * θ) := by
      have hcomp := intervalIntegral.integral_comp_mul_deriv
        (f := fun y : ℝ ↦ π * y / l) (f' := fun _ : ℝ ↦ π / l)
        (g := fun θ : ℝ ↦ Real.cos (((2 * n : ℕ) : ℝ) * θ))
        (a := 0) (b := l)
        (fun y _ ↦ by simpa using ((hasDerivAt_id y).const_mul π).div_const l)
        (continuous_const.continuousOn)
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      have h0 : π * 0 / l = 0 := by simp
      have hl' : π * l / l = π := by field_simp [hl.ne']
      rw [h0, hl', intervalIntegral.integral_mul_const] at hcomp
      calc ∫ y in (0 : ℝ)..l, Real.cos (((2 * n : ℕ) : ℝ) * (π * y / l))
          = (l / π) * ((∫ y in (0 : ℝ)..l,
              Real.cos (((2 * n : ℕ) : ℝ) * (π * y / l))) * (π / l)) := by
            field_simp [hl.ne', Real.pi_ne_zero]
        _ = (l / π) * ∫ θ in (0 : ℝ)..π, Real.cos (((2 * n : ℕ) : ℝ) * θ) := by
            rw [← hcomp]; rfl
    rw [hsub]
    have hint_zero : ∫ θ in (0 : ℝ)..π, Real.cos (((2 * n : ℕ) : ℝ) * θ) = 0 := by
      have h := TauCeti.integral_cos_int_mul ((2 * n : ℕ) : ℤ)
      rcases eq_or_ne ((2 * n : ℕ) : ℤ) 0 with h0 | hne
      · omega
      · simp only [hne, ↓reduceIte] at h
        exact_mod_cast h
    rw [hint_zero]
    simp

/-- `L²` norm normalization on the closed cavity `(0, L_O) × (0, l_O)`:
`∫_{Q_O} |φ_{m,n}^{norm}(x)|² dx = 1` for all `m, n ∈ ℕ`. -/
theorem setIntegral_norm_sq_normalizedClosedCavityMode {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O)
    (m n : ℕ) :
    let Q_O := TauCeti.PDE.openBox ![0, 0] ![L_O, l_O]
    ∫ x in (Q_O : Set (EuclideanSpace ℝ (Fin 2))),
      ‖(normalizedClosedCavityMode L_O l_O m n x : ℂ)‖ ^ 2 = 1 := by
  intro Q_O
  have h_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖(normalizedClosedCavityMode L_O l_O m n x : ℂ)‖ ^ 2 =
        ((2 / L_O) * (if n = 0 then 1 / l_O else 2 / l_O)) *
          (Real.sin (((m : ℝ) + 1 / 2) * π * x 0 / L_O) ^ 2 *
            Real.cos ((n : ℝ) * π * x 1 / l_O) ^ 2) := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, normalizedClosedCavityMode_apply,
      closedCavityMode_apply, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by split_ifs <;> positivity)]
  simp_rw [h_eq]
  rw [integral_const_mul]
  have hbox := setIntegral_openBox2_prod ![0, 0] ![L_O, l_O]
    (fun i : Fin 2 ↦ if i = 0 then
      fun t ↦ Real.sin (((m : ℝ) + 1 / 2) * π * t / L_O) ^ 2 else
      fun t ↦ Real.cos ((n : ℝ) * π * t / l_O) ^ 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero] at hbox
  rw [hbox, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL.le, ← intervalIntegral.integral_of_le hl.le,
    intervalIntegral_sin_half_sq hL m, intervalIntegral_cos_sq hl n]
  split_ifs with hn
  · field_simp [hL.ne', hl.ne']
  · field_simp [hL.ne', hl.ne']

end ClosedCavityModes

end Papers.arxiv_2511_04512

end
