module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Jafarimoghaddam, Manuel Soler, María
   Cerezo-Magaña, "A Surrogate Framework for General Cruise-Phase Optimization of Commercial
   Aircraft", arXiv:2509.00972, https://arxiv.org/abs/2509.00972. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Pullback
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Composite Inviscid Wind Model and Elliptical Flight-Sensitive Areas

Formalization of the composite planar wind-field model (uniform flow, regularized vortices,
dipoles, and sources/sinks, closed-form divergence, and dipole-gradient/divergence
counterexamples) and elliptical flight-sensitive area penalties (`SO(2)` rotation matrices,
positive-definite metric `R D Rᵀ`, elliptical norm, soft/hard penalties, and soft-penalty
gradient) from Jafarimoghaddam, Soler, and Cerezo-Magaña (`arXiv:2509.00972`), proved under
standard Lean axioms.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2509_00972

open PaperLib.Curvilinear

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Planar Calculus Helpers -/

/-- Planar divergence of a vector field `W : ℝ² → ℝ²`, expressed via `Curvilinear.divergence`. -/
noncomputable def planarDivergence (W : ℝ² → ℝ²) (p : ℝ²) : ℝ :=
  divergence (fun i x ↦ W x i) p
theorem planarDivergence_def (W : ℝ² → ℝ²) :
    planarDivergence W = fun p ↦ divergence (fun i x ↦ W x i) p := by rfl
theorem planarDivergence_apply (W : ℝ² → ℝ²) (p : ℝ²) :
    planarDivergence W p =
      partialDeriv 0 (fun x ↦ W x 0) p + partialDeriv 1 (fun x ↦ W x 1) p := by
  change divergence (fun i x ↦ W x i) p = _; rw [divergence_def, Fin.sum_univ_two]

private theorem norm_sq_sub_eq (p c : ℝ²) : ‖p - c‖ ^ 2 = (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
private theorem inner_eq_coords (u v : ℝ²) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
private theorem denom_ne_zero_of_coreRadius_ne_zero (p c : ℝ²) {R : ℝ} (hR : R ≠ 0) :
    ‖p - c‖ ^ 2 + R ^ 2 ≠ 0 :=
  ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hR))
private theorem denom_ne_zero_of_ne (p c : ℝ²) (R : ℝ) (hp : p ≠ c) : ‖p - c‖ ^ 2 + R ^ 2 ≠ 0 :=
  ne_of_gt (add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp))) (sq_nonneg R))

private theorem hg_partial {f : ℝ² → ℝ} {g p : ℝ²} (h : HasGradientAt f g p) (i : Fin 2) :
    partialDeriv i f p = g i := by
  rw [partialDeriv_eq_fderiv, h.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
    inner_eq_coords]; fin_cases i <;> simp
private theorem planarDivergence_of_hg {W : ℝ² → ℝ²} {g0 g1 p : ℝ²}
    (h0 : HasGradientAt (fun y ↦ W y 0) g0 p) (h1 : HasGradientAt (fun y ↦ W y 1) g1 p) :
    planarDivergence W p = g0 0 + g1 1 := by
  rw [planarDivergence_apply, hg_partial h0 0, hg_partial h1 1]
private theorem hg_add {f g : ℝ² → ℝ} {gf gg p : ℝ²} (hf : HasGradientAt f gf p)
    (hg : HasGradientAt g gg p) : HasGradientAt (fun y ↦ f y + g y) (gf + gg) p := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.fun_add hg.hasFDerivAt
private theorem hg_sub {f g : ℝ² → ℝ} {gf gg p : ℝ²} (hf : HasGradientAt f gf p)
    (hg : HasGradientAt g gg p) : HasGradientAt (fun y ↦ f y - g y) (gf - gg) p := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.fun_sub hg.hasFDerivAt
private theorem hg_neg {f : ℝ² → ℝ} {gf p : ℝ²} (hf : HasGradientAt f gf p) :
    HasGradientAt (fun y ↦ -f y) (-gf) p := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]; exact hf.hasFDerivAt.fun_neg
private theorem hg_const_mul {f : ℝ² → ℝ} {gf p : ℝ²} (c : ℝ) (hf : HasGradientAt f gf p) :
    HasGradientAt (fun y ↦ c * f y) (c • gf) p := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_mul c
private theorem hg_mul {f g : ℝ² → ℝ} {gf gg p : ℝ²} (hf : HasGradientAt f gf p)
    (hg : HasGradientAt g gg p) : HasGradientAt (fun y ↦ f y * g y) (f p • gg + g p • gf) p := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  exact hf.hasFDerivAt.fun_mul hg.hasFDerivAt
private theorem hg_comp {h : ℝ → ℝ} {f : ℝ² → ℝ} {c : ℝ} {gf p : ℝ²}
    (hd : HasDerivAt h c (f p)) (hf : HasGradientAt f gf p) :
    HasGradientAt (fun y ↦ h (f y)) (c • gf) p := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hd.comp_hasFDerivAt p hf.hasFDerivAt
private theorem hg_pow {f : ℝ² → ℝ} {gf p : ℝ²} (hf : HasGradientAt f gf p) (n : ℕ) :
    HasGradientAt (fun y ↦ f y ^ n) ((n * f p ^ (n - 1)) • gf) p :=
  hg_comp (hasDerivAt_pow n (f p)) hf
private theorem hg_div {f g : ℝ² → ℝ} {gf gg p : ℝ²} (hf : HasGradientAt f gf p)
    (hg : HasGradientAt g gg p) (h : g p ≠ 0) :
    HasGradientAt (fun y ↦ f y / g y) ((g p)⁻¹ • gf - (f p / g p ^ 2) • gg) p := by
  convert hg_mul hf (hg_comp (hasDerivAt_inv h) hg) using 1
  · funext y; exact div_eq_mul_inv (f y) (g y)
  · ext i; simp [sub_eq_add_neg]; ring

private theorem hg_coord (i : Fin 2) (c p : ℝ²) :
    HasGradientAt (fun y : ℝ² ↦ y i - c i) (EuclideanSpace.single i 1) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : InnerProductSpace.toDual ℝ ℝ² (EuclideanSpace.single i 1) =
      EuclideanSpace.proj (𝕜 := ℝ) i := by
    ext v; rw [InnerProductSpace.toDual_apply_apply, inner_eq_coords]; fin_cases i <;> simp
  rw [heq]
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fun_sub (hasFDerivAt_const (c i) p)

private theorem hg_inner (u c p : ℝ²) : HasGradientAt (fun y : ℝ² ↦ ⟪u, y - c⟫_ℝ) u p := by
  convert hg_add (hg_const_mul (u 0) (hg_coord 0 c p))
    (hg_const_mul (u 1) (hg_coord 1 c p)) using 1
  · funext y; rw [inner_eq_coords]; simp
  · ext i; fin_cases i <;> simp

private theorem hg_denom (c p : ℝ²) (R : ℝ) :
    HasGradientAt (fun y : ℝ² ↦ ‖y - c‖ ^ 2 + R ^ 2) ((2 : ℝ) • (p - c)) p := by
  convert hg_add (hg_add (hg_pow (hg_coord 0 c p) 2) (hg_pow (hg_coord 1 c p) 2))
    (hasGradientAt_const p (R ^ 2)) using 1
  · funext y; rw [norm_sq_sub_eq]
  · ext i; fin_cases i <;> simp

private theorem hg_log_potential (k : ℝ) (c p : ℝ²) (R : ℝ) (h : ‖p - c‖ ^ 2 + R ^ 2 ≠ 0) :
    HasGradientAt (fun y : ℝ² ↦ (k / (4 * Real.pi)) * Real.log (‖y - c‖ ^ 2 + R ^ 2))
      ((k / (2 * Real.pi * (‖p - c‖ ^ 2 + R ^ 2))) • (p - c)) p := by
  convert hg_const_mul (k / (4 * Real.pi))
    (hg_comp (Real.hasDerivAt_log h) (hg_denom c p R)) using 1
  ext i; simp only [PiLp.smul_apply, smul_eq_mul]; have hpi := Real.pi_ne_zero
  field_simp [h, hpi]; ring

private theorem planarDivergence_add {U V : ℝ² → ℝ²} {p : ℝ²}
    (hU : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ U y i) p)
    (hV : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ V y i) p) :
    planarDivergence (fun y ↦ U y + V y) p = planarDivergence U p + planarDivergence V p := by
  simp only [planarDivergence_apply, PiLp.add_apply]
  rw [partialDeriv_add (hU 0) (hV 0) 0, partialDeriv_add (hU 1) (hV 1) 1]; ring

private theorem planarDivergence_list_sum {α : Type*} (l : List α) (F : α → ℝ² → ℝ²) (p : ℝ²)
    (hF : ∀ a ∈ l, ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ F a y i) p) :
    (∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ (l.map (fun a ↦ F a y)).sum i) p) ∧
      planarDivergence (fun y ↦ (l.map (fun a ↦ F a y)).sum) p =
        (l.map (fun a ↦ planarDivergence (F a) p)).sum := by
  induction l with
  | nil => exact ⟨fun _ ↦ by simp, by simp [planarDivergence_apply]⟩
  | cons a tl ih =>
    have ⟨htd, hdiv⟩ := ih fun b hb j ↦ hF b (List.mem_cons_of_mem a hb) j
    have hh := hF a List.mem_cons_self
    refine ⟨fun i ↦ by simpa [PiLp.add_apply] using (hh i).fun_add (htd i), ?_⟩
    simpa [List.map_cons, List.sum_cons, hdiv] using planarDivergence_add hh htd

/-! ### Part 1: Composite Wind-Field Primitives -/

/-- A regularized planar point vortex specified by its circulation, center, and core radius. -/
@[ext] structure PointVortex where
  /-- Circulation strength `Γ`. -/
  circulation : ℝ
  /-- Vortex core center in `ℝ²`. -/
  center : ℝ²
  /-- Regularization core radius `R₀`. -/
  coreRadius : ℝ

/-- A regularized planar dipole specified by its moment vector, center, and core radius. -/
@[ext] structure PlanarDipole where
  /-- Planar dipole moment vector `μ`. -/
  moment : ℝ²
  /-- Dipole center in `ℝ²`. -/
  center : ℝ²
  /-- Regularization radius `R₀`. -/
  coreRadius : ℝ

/-- A regularized planar point source or sink specified by strength, center, and core radius. -/
@[ext] structure PointSource where
  /-- Source strength `Q` (positive for a source, negative for a sink). -/
  strength : ℝ
  /-- Source center in `ℝ²`. -/
  center : ℝ²
  /-- Regularization core radius `R₀`. -/
  coreRadius : ℝ

/-- A composite planar wind field superposing uniform, vortex, dipole, and source flows. -/
@[ext] structure CompositeWindField where
  /-- Uniform background wind velocity vector `(U_∞, V_∞)`. -/
  uniform : ℝ²
  /-- List of regularized point vortices. -/
  vortices : List PointVortex
  /-- List of regularized planar dipoles. -/
  dipoles : List PlanarDipole
  /-- List of regularized point sources and sinks. -/
  sources : List PointSource

/-! #### 1. Uniform Flow -/

/-- Scalar velocity potential `Φ(p) = U₀ p₀ + U₁ p₁` of a uniform planar flow. -/
def uniformPotential (U p : ℝ²) : ℝ := U 0 * p 0 + U 1 * p 1
theorem uniformPotential_def (U : ℝ²) : uniformPotential U = fun p ↦ U 0 * p 0 + U 1 * p 1 := by rfl
@[simp] theorem uniformPotential_apply (U p : ℝ²) : uniformPotential U p = U 0 * p 0 + U 1 * p 1 :=
  by rfl

/-- Constant velocity field of a uniform planar flow. -/
def uniformVelocity (U _p : ℝ²) : ℝ² := U
theorem uniformVelocity_def (U : ℝ²) : uniformVelocity U = fun _ ↦ U := by rfl
@[simp] theorem uniformVelocity_apply (U p : ℝ²) : uniformVelocity U p = U := by rfl

/-- The uniform velocity field is the gradient of the uniform velocity potential. -/
theorem hasGradientAt_uniformPotential (U p : ℝ²) :
    HasGradientAt (uniformPotential U) (uniformVelocity U p) p := by
  rw [uniformVelocity_apply]; convert hg_inner U 0 p using 1
  funext y; simp [uniformPotential_apply, inner_eq_coords]

/-- A uniform planar flow is identically divergence-free. -/
theorem planarDivergence_uniformVelocity (U p : ℝ²) : planarDivergence (uniformVelocity U) p = 0 :=
  by simp [planarDivergence_apply]

/-! #### 2. Regularized Point Vortex -/

/-- Stream function of a regularized point vortex. -/
noncomputable def vortexStream (v : PointVortex) (p : ℝ²) : ℝ :=
  (v.circulation / (4 * Real.pi)) * Real.log (‖p - v.center‖ ^ 2 + v.coreRadius ^ 2)
theorem vortexStream_def (v : PointVortex) : vortexStream v = fun p ↦
    (v.circulation / (4 * Real.pi)) * Real.log (‖p - v.center‖ ^ 2 + v.coreRadius ^ 2) := by rfl
@[simp] theorem vortexStream_apply (v : PointVortex) (p : ℝ²) : vortexStream v p =
    (v.circulation / (4 * Real.pi)) * Real.log (‖p - v.center‖ ^ 2 + v.coreRadius ^ 2) := by rfl

/-- Velocity field induced by a regularized point vortex. -/
noncomputable def vortexVelocity (v : PointVortex) (p : ℝ²) : ℝ² :=
  WithLp.toLp 2
    ![(v.circulation / (2 * Real.pi)) * (-(p 1 - v.center 1)) /
        (‖p - v.center‖ ^ 2 + v.coreRadius ^ 2),
      (v.circulation / (2 * Real.pi)) * (p 0 - v.center 0) /
        (‖p - v.center‖ ^ 2 + v.coreRadius ^ 2)]
theorem vortexVelocity_def (v : PointVortex) : vortexVelocity v = fun p ↦ WithLp.toLp 2
    ![(v.circulation / (2 * Real.pi)) * (-(p 1 - v.center 1)) /
        (‖p - v.center‖ ^ 2 + v.coreRadius ^ 2),
      (v.circulation / (2 * Real.pi)) * (p 0 - v.center 0) /
        (‖p - v.center‖ ^ 2 + v.coreRadius ^ 2)] := by rfl
theorem vortexVelocity_apply_zero (v : PointVortex) (p : ℝ²) : vortexVelocity v p 0 =
    (v.circulation / (2 * Real.pi)) * (-(p 1 - v.center 1)) /
      (‖p - v.center‖ ^ 2 + v.coreRadius ^ 2) := by rfl
@[simp] theorem vortexVelocity_apply_one (v : PointVortex) (p : ℝ²) : vortexVelocity v p 1 =
    (v.circulation / (2 * Real.pi)) * (p 0 - v.center 0) /
      (‖p - v.center‖ ^ 2 + v.coreRadius ^ 2) := by rfl

/-- The vortex velocity equals the skew-gradient `(-∂₁ Ψ, ∂₀ Ψ)` of the vortex stream function. -/
theorem vortexVelocity_eq_skewGrad (v : PointVortex) (p : ℝ²)
    (h : ‖p - v.center‖ ^ 2 + v.coreRadius ^ 2 ≠ 0) :
    vortexVelocity v p 0 = -partialDeriv 1 (vortexStream v) p ∧
      vortexVelocity v p 1 = partialDeriv 0 (vortexStream v) p := by
  have hg := hg_log_potential v.circulation v.center p v.coreRadius h
  have hpi := Real.pi_ne_zero
  rw [vortexStream_def, hg_partial hg 1, hg_partial hg 0, vortexVelocity_apply_zero,
    vortexVelocity_apply_one]; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  exact ⟨by field_simp [h, hpi], by field_simp [h, hpi]⟩

private theorem vortex_grad (v : PointVortex) (p : ℝ²)
    (h : ‖p - v.center‖ ^ 2 + v.coreRadius ^ 2 ≠ 0) :
    (∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ vortexVelocity v y i) p) ∧
      planarDivergence (vortexVelocity v) p = 0 := by
  have h0 := hg_div (hg_const_mul (v.circulation / (2 * Real.pi)) (hg_neg (hg_coord 1 v.center p)))
    (hg_denom v.center p v.coreRadius) h
  have h1 := hg_div (hg_const_mul (v.circulation / (2 * Real.pi)) (hg_coord 0 v.center p))
    (hg_denom v.center p v.coreRadius) h
  refine ⟨fun i ↦ by fin_cases i <;> [exact h0.differentiableAt; exact h1.differentiableAt], ?_⟩
  rw [planarDivergence_of_hg h0 h1]; simp; ring

/-- Every regularized point vortex velocity is divergence-free when its denominator is nonzero. -/
theorem planarDivergence_vortexVelocity (v : PointVortex) (p : ℝ²)
    (h : ‖p - v.center‖ ^ 2 + v.coreRadius ^ 2 ≠ 0) :
    planarDivergence (vortexVelocity v) p = 0 := (vortex_grad v p h).2

/-! #### 3. Regularized Planar Dipole -/

/-- Velocity potential of a regularized planar dipole. -/
noncomputable def dipolePotential (d : PlanarDipole) (p : ℝ²) : ℝ :=
  ⟪d.moment, p - d.center⟫_ℝ / (2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2))
theorem dipolePotential_def (d : PlanarDipole) : dipolePotential d = fun p ↦
    ⟪d.moment, p - d.center⟫_ℝ / (2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2)) := by rfl
@[simp] theorem dipolePotential_apply (d : PlanarDipole) (p : ℝ²) : dipolePotential d p =
    ⟪d.moment, p - d.center⟫_ℝ / (2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2)) := by rfl

/-- Displayed regularized dipole velocity formula from the composite wind-field construction. -/
noncomputable def dipoleDisplayedVelocity (d : PlanarDipole) (p : ℝ²) : ℝ² :=
  let Δx := p 0 - d.center 0; let Δy := p 1 - d.center 1
  let D := 2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2
  WithLp.toLp 2 ![(d.moment 0 * (Δx ^ 2 - Δy ^ 2) + 2 * d.moment 1 * Δx * Δy) / D,
    (d.moment 1 * (Δy ^ 2 - Δx ^ 2) + 2 * d.moment 0 * Δx * Δy) / D]
theorem dipoleDisplayedVelocity_def (d : PlanarDipole) : dipoleDisplayedVelocity d = fun p ↦
    let Δx := p 0 - d.center 0; let Δy := p 1 - d.center 1
    let D := 2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2
    WithLp.toLp 2 ![(d.moment 0 * (Δx ^ 2 - Δy ^ 2) + 2 * d.moment 1 * Δx * Δy) / D,
      (d.moment 1 * (Δy ^ 2 - Δx ^ 2) + 2 * d.moment 0 * Δx * Δy) / D] := by rfl
@[simp] theorem dipoleDisplayedVelocity_apply_zero (d : PlanarDipole) (p : ℝ²) :
    dipoleDisplayedVelocity d p 0 =
      (d.moment 0 * ((p 0 - d.center 0) ^ 2 - (p 1 - d.center 1) ^ 2) +
        2 * d.moment 1 * (p 0 - d.center 0) * (p 1 - d.center 1)) /
        (2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2) := by rfl
@[simp] theorem dipoleDisplayedVelocity_apply_one (d : PlanarDipole) (p : ℝ²) :
    dipoleDisplayedVelocity d p 1 =
      (d.moment 1 * ((p 1 - d.center 1) ^ 2 - (p 0 - d.center 0) ^ 2) +
        2 * d.moment 0 * (p 0 - d.center 0) * (p 1 - d.center 1)) /
        (2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2) := by rfl

/-- Exact gradient velocity field of the regularized dipole potential. -/
noncomputable def dipoleGradVelocity (d : PlanarDipole) (p : ℝ²) : ℝ² :=
  let Δx := p 0 - d.center 0; let Δy := p 1 - d.center 1
  let D := 2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2
  WithLp.toLp 2
    ![(d.moment 0 * (d.coreRadius ^ 2 + Δy ^ 2 - Δx ^ 2) - 2 * d.moment 1 * Δx * Δy) / D,
      (d.moment 1 * (d.coreRadius ^ 2 + Δx ^ 2 - Δy ^ 2) - 2 * d.moment 0 * Δx * Δy) / D]
theorem dipoleGradVelocity_def (d : PlanarDipole) : dipoleGradVelocity d = fun p ↦
    let Δx := p 0 - d.center 0; let Δy := p 1 - d.center 1
    let D := 2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2
    WithLp.toLp 2
      ![(d.moment 0 * (d.coreRadius ^ 2 + Δy ^ 2 - Δx ^ 2) - 2 * d.moment 1 * Δx * Δy) / D,
        (d.moment 1 * (d.coreRadius ^ 2 + Δx ^ 2 - Δy ^ 2) - 2 * d.moment 0 * Δx * Δy) / D] :=
  by rfl
@[simp] theorem dipoleGradVelocity_apply_zero (d : PlanarDipole) (p : ℝ²) :
    dipoleGradVelocity d p 0 =
      (d.moment 0 * (d.coreRadius ^ 2 + (p 1 - d.center 1) ^ 2 - (p 0 - d.center 0) ^ 2) -
        2 * d.moment 1 * (p 0 - d.center 0) * (p 1 - d.center 1)) /
        (2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2) := by rfl
@[simp] theorem dipoleGradVelocity_apply_one (d : PlanarDipole) (p : ℝ²) :
    dipoleGradVelocity d p 1 =
      (d.moment 1 * (d.coreRadius ^ 2 + (p 0 - d.center 0) ^ 2 - (p 1 - d.center 1) ^ 2) -
        2 * d.moment 0 * (p 0 - d.center 0) * (p 1 - d.center 1)) /
        (2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2) := by rfl

/-- Exact gradient of the regularized dipole potential. -/
theorem hasGradientAt_dipolePotential (d : PlanarDipole) (p : ℝ²)
    (h : ‖p - d.center‖ ^ 2 + d.coreRadius ^ 2 ≠ 0) :
    HasGradientAt (dipolePotential d) (dipoleGradVelocity d p) p := by
  have hne := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h
  rw [dipolePotential_def]
  convert hg_div (hg_inner d.moment d.center p)
    (hg_const_mul (2 * Real.pi) (hg_denom d.center p d.coreRadius)) hne using 1
  have h' : (p 0 - d.center 0) ^ 2 + (p 1 - d.center 1) ^ 2 + d.coreRadius ^ 2 ≠ 0 := by
    simpa [norm_sq_sub_eq] using h
  have hpi := Real.pi_ne_zero
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coords, norm_sq_sub_eq]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, dipoleGradVelocity_apply_zero, norm_sq_sub_eq]
    field_simp [h', hpi]; ring
  · simp only [Fin.mk_one, Fin.isValue, dipoleGradVelocity_apply_one, norm_sq_sub_eq]
    field_simp [h', hpi]; ring

/-- Exact algebraic sum relating the dipole potential gradient and displayed dipole velocity. -/
theorem dipoleGradVelocity_add_displayed (d : PlanarDipole) (p : ℝ²) :
    dipoleGradVelocity d p + dipoleDisplayedVelocity d p =
      (d.coreRadius ^ 2 / (2 * Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2)) •
        d.moment := by
  ext i; fin_cases i <;> simp <;> ring

/-- Counterexample showing that the displayed regularized dipole velocity disagrees with the
gradient of the regularized dipole potential at both `p = 0` and `p = e₀`. -/
theorem dipoleDisplayedVelocity_ne_grad_counterexample :
    let d : PlanarDipole := ⟨EuclideanSpace.single 0 1, 0, 1⟩
    dipoleDisplayedVelocity d 0 ≠ gradient (dipolePotential d) 0 ∧
      dipoleDisplayedVelocity d (EuclideanSpace.single 0 1) ≠
        gradient (dipolePotential d) (EuclideanSpace.single 0 1) := by
  intro d
  rw [(hasGradientAt_dipolePotential d 0
      (denom_ne_zero_of_coreRadius_ne_zero 0 d.center (R := d.coreRadius) one_ne_zero)).gradient,
    (hasGradientAt_dipolePotential d (EuclideanSpace.single 0 1)
      (denom_ne_zero_of_coreRadius_ne_zero _ d.center (R := d.coreRadius) one_ne_zero)).gradient]
  exact ⟨fun heq ↦ by simpa [d, Real.pi_ne_zero] using congrArg (fun v : _ ↦ v 0) heq,
    fun heq ↦ by simpa [d, Real.pi_ne_zero] using congrArg (fun v : _ ↦ v 0) heq⟩

private theorem dipoleDisplayed_grad (d : PlanarDipole) (p : ℝ²)
    (h : ‖p - d.center‖ ^ 2 + d.coreRadius ^ 2 ≠ 0) :
    (∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ dipoleDisplayedVelocity d y i) p) ∧
      planarDivergence (dipoleDisplayedVelocity d) p =
        2 * d.coreRadius ^ 2 * ⟪d.moment, p - d.center⟫_ℝ /
          (Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 3) := by
  have hx := hg_coord 0 d.center p; have hy := hg_coord 1 d.center p
  have hden := hg_const_mul (2 * Real.pi) (hg_pow (hg_denom d.center p d.coreRadius) 2)
  have hne := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (pow_ne_zero 2 h)
  have h0 := hg_div (hg_add (hg_const_mul (d.moment 0) (hg_sub (hg_pow hx 2) (hg_pow hy 2)))
    (hg_mul (hg_const_mul (2 * d.moment 1) hx) hy)) hden hne
  have h1 := hg_div (hg_add (hg_const_mul (d.moment 1) (hg_sub (hg_pow hy 2) (hg_pow hx 2)))
    (hg_mul (hg_const_mul (2 * d.moment 0) hx) hy)) hden hne
  refine ⟨fun i ↦ by fin_cases i <;> [exact h0.differentiableAt; exact h1.differentiableAt], ?_⟩
  rw [planarDivergence_of_hg h0 h1, inner_eq_coords, norm_sq_sub_eq]
  have h' : (p 0 - d.center 0) ^ 2 + (p 1 - d.center 1) ^ 2 + d.coreRadius ^ 2 ≠ 0 := by
    simpa [norm_sq_sub_eq] using h
  have hpi := Real.pi_ne_zero; simp; field_simp [h', hpi]; ring

/-- Exact closed-form planar divergence of the displayed regularized dipole velocity. -/
theorem planarDivergence_dipoleDisplayedVelocity (d : PlanarDipole) (p : ℝ²)
    (h : ‖p - d.center‖ ^ 2 + d.coreRadius ^ 2 ≠ 0) :
    planarDivergence (dipoleDisplayedVelocity d) p =
      2 * d.coreRadius ^ 2 * ⟪d.moment, p - d.center⟫_ℝ /
        (Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 3) :=
  (dipoleDisplayed_grad d p h).2

/-- Exact closed-form planar divergence of the exact regularized dipole gradient velocity. -/
theorem planarDivergence_dipoleGradVelocity (d : PlanarDipole) (p : ℝ²)
    (h : ‖p - d.center‖ ^ 2 + d.coreRadius ^ 2 ≠ 0) :
    planarDivergence (dipoleGradVelocity d) p =
      -4 * d.coreRadius ^ 2 * ⟪d.moment, p - d.center⟫_ℝ /
        (Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 3) := by
  have hden := hg_const_mul (2 * Real.pi) (hg_pow (hg_denom d.center p d.coreRadius) 2)
  have hne := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (pow_ne_zero 2 h)
  have hrem0 := hg_div (hasGradientAt_const p (d.coreRadius ^ 2 * d.moment 0)) hden hne
  have hrem1 := hg_div (hasGradientAt_const p (d.coreRadius ^ 2 * d.moment 1)) hden hne
  have ⟨hdd, hdisp⟩ := dipoleDisplayed_grad d p h
  have hcoord : ∀ i : Fin 2, (fun y ↦ dipoleGradVelocity d y i) =
      fun y ↦ d.coreRadius ^ 2 * d.moment i /
        (2 * Real.pi * (‖y - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2) -
        dipoleDisplayedVelocity d y i := fun i ↦ by
    funext y; have hs := congrArg (fun v : _ ↦ v i) (dipoleGradVelocity_add_displayed d y)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs; linarith [div_mul_eq_mul_div
      (d.coreRadius ^ 2) (2 * Real.pi * (‖y - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 2) (d.moment i)]
  rw [planarDivergence_apply] at hdisp ⊢
  rw [hcoord 0, hcoord 1, partialDeriv_sub hrem0.differentiableAt (hdd 0) 0,
    partialDeriv_sub hrem1.differentiableAt (hdd 1) 1, hg_partial hrem0 0, hg_partial hrem1 1,
    show ∀ a b c e : ℝ, (a - b) + (c - e) = (a + c) - (b + e) from fun _ _ _ _ ↦ by ring,
    hdisp, inner_eq_coords]
  have hpi := Real.pi_ne_zero; simp; field_simp [h, hpi]; ring

/-- For `R₀ = 0`, the displayed dipole velocity is divergence-free away from its center. -/
theorem planarDivergence_dipoleDisplayedVelocity_eq_zero_of_coreRadius_zero (d : PlanarDipole)
    (p : ℝ²) (hR : d.coreRadius = 0) (hp : p ≠ d.center) :
    planarDivergence (dipoleDisplayedVelocity d) p = 0 := by
  rw [planarDivergence_dipoleDisplayedVelocity d p
    (denom_ne_zero_of_ne p d.center d.coreRadius hp), hR]; simp

/-- For `R₀ = 0`, the exact dipole gradient velocity is divergence-free away from its center. -/
theorem planarDivergence_dipoleGradVelocity_eq_zero_of_coreRadius_zero (d : PlanarDipole)
    (p : ℝ²) (hR : d.coreRadius = 0) (hp : p ≠ d.center) :
    planarDivergence (dipoleGradVelocity d) p = 0 := by
  rw [planarDivergence_dipoleGradVelocity d p
    (denom_ne_zero_of_ne p d.center d.coreRadius hp), hR]; simp

/-- Counterexample showing nonzero divergence of the displayed regularized dipole velocity. -/
theorem planarDivergence_dipoleDisplayedVelocity_ne_zero_counterexample :
    let d : PlanarDipole := ⟨EuclideanSpace.single 0 1, 0, 1⟩
    let p : ℝ² := EuclideanSpace.single 0 1
    planarDivergence (dipoleDisplayedVelocity d) p = 1 / (4 * Real.pi) ∧
      planarDivergence (dipoleDisplayedVelocity d) p ≠ 0 := by
  intro d p
  have hval : planarDivergence (dipoleDisplayedVelocity d) p = 1 / (4 * Real.pi) := by
    rw [planarDivergence_dipoleDisplayedVelocity d p
      (denom_ne_zero_of_coreRadius_ne_zero p d.center (R := d.coreRadius) one_ne_zero),
      inner_eq_coords, norm_sq_sub_eq]; simp [d, p]; ring
  exact ⟨hval, by rw [hval]; positivity⟩

/-- Counterexample showing nonzero divergence of the exact regularized dipole gradient. -/
theorem planarDivergence_dipoleGradVelocity_ne_zero_counterexample :
    let d : PlanarDipole := ⟨EuclideanSpace.single 0 1, 0, 1⟩
    let p : ℝ² := EuclideanSpace.single 0 1
    planarDivergence (dipoleGradVelocity d) p = -1 / (2 * Real.pi) ∧
      planarDivergence (dipoleGradVelocity d) p ≠ 0 := by
  intro d p
  have hval : planarDivergence (dipoleGradVelocity d) p = -1 / (2 * Real.pi) := by
    rw [planarDivergence_dipoleGradVelocity d p
      (denom_ne_zero_of_coreRadius_ne_zero p d.center (R := d.coreRadius) one_ne_zero),
      inner_eq_coords, norm_sq_sub_eq]; simp [d, p]; ring
  exact ⟨hval, by
    rw [hval]; exact div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero Real.pi_ne_zero)⟩

/-! #### 4. Regularized Point Source / Sink -/

/-- Velocity potential of a regularized planar point source or sink. -/
noncomputable def sourcePotential (s : PointSource) (p : ℝ²) : ℝ :=
  (s.strength / (4 * Real.pi)) * Real.log (‖p - s.center‖ ^ 2 + s.coreRadius ^ 2)
theorem sourcePotential_def (s : PointSource) : sourcePotential s = fun p ↦
    (s.strength / (4 * Real.pi)) * Real.log (‖p - s.center‖ ^ 2 + s.coreRadius ^ 2) := by rfl
@[simp] theorem sourcePotential_apply (s : PointSource) (p : ℝ²) : sourcePotential s p =
    (s.strength / (4 * Real.pi)) * Real.log (‖p - s.center‖ ^ 2 + s.coreRadius ^ 2) := by rfl

/-- Velocity field of a regularized planar point source or sink. -/
noncomputable def sourceVelocity (s : PointSource) (p : ℝ²) : ℝ² :=
  (s.strength / (2 * Real.pi * (‖p - s.center‖ ^ 2 + s.coreRadius ^ 2))) • (p - s.center)
theorem sourceVelocity_def (s : PointSource) : sourceVelocity s = fun p ↦
    (s.strength / (2 * Real.pi * (‖p - s.center‖ ^ 2 + s.coreRadius ^ 2))) • (p - s.center) :=
  by rfl
@[simp] theorem sourceVelocity_apply (s : PointSource) (p : ℝ²) : sourceVelocity s p =
    (s.strength / (2 * Real.pi * (‖p - s.center‖ ^ 2 + s.coreRadius ^ 2))) • (p - s.center) :=
  by rfl

/-- The regularized source velocity is the gradient of the regularized source potential. -/
theorem hasGradientAt_sourcePotential (s : PointSource) (p : ℝ²)
    (h : ‖p - s.center‖ ^ 2 + s.coreRadius ^ 2 ≠ 0) :
    HasGradientAt (sourcePotential s) (sourceVelocity s p) p :=
  hg_log_potential s.strength s.center p s.coreRadius h

private theorem source_grad (s : PointSource) (p : ℝ²)
    (h : ‖p - s.center‖ ^ 2 + s.coreRadius ^ 2 ≠ 0) :
    (∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ sourceVelocity s y i) p) ∧
      planarDivergence (sourceVelocity s) p =
        s.strength * s.coreRadius ^ 2 /
          (Real.pi * (‖p - s.center‖ ^ 2 + s.coreRadius ^ 2) ^ 2) := by
  have hne := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h
  have hq := hg_div (hasGradientAt_const p s.strength)
    (hg_const_mul (2 * Real.pi) (hg_denom s.center p s.coreRadius)) hne
  have h0 := hg_mul hq (hg_coord 0 s.center p); have h1 := hg_mul hq (hg_coord 1 s.center p)
  refine ⟨fun i ↦ by fin_cases i <;> [exact h0.differentiableAt; exact h1.differentiableAt], ?_⟩
  rw [planarDivergence_of_hg h0 h1, norm_sq_sub_eq]
  have h' : (p 0 - s.center 0) ^ 2 + (p 1 - s.center 1) ^ 2 + s.coreRadius ^ 2 ≠ 0 := by
    simpa [norm_sq_sub_eq] using h
  have hpi := Real.pi_ne_zero; simp; field_simp [h', hpi]; ring

/-- Exact closed-form planar divergence of a regularized point source or sink. -/
theorem planarDivergence_sourceVelocity (s : PointSource) (p : ℝ²)
    (h : ‖p - s.center‖ ^ 2 + s.coreRadius ^ 2 ≠ 0) :
    planarDivergence (sourceVelocity s) p =
      s.strength * s.coreRadius ^ 2 /
        (Real.pi * (‖p - s.center‖ ^ 2 + s.coreRadius ^ 2) ^ 2) :=
  (source_grad s p h).2

/-- For `R₀ = 0`, a point source is divergence-free away from its center. -/
theorem planarDivergence_sourceVelocity_eq_zero_of_coreRadius_zero (s : PointSource) (p : ℝ²)
    (hR : s.coreRadius = 0) (hp : p ≠ s.center) : planarDivergence (sourceVelocity s) p = 0 := by
  rw [planarDivergence_sourceVelocity s p (denom_ne_zero_of_ne p s.center s.coreRadius hp), hR]
  simp

/-- Counterexample showing strictly positive divergence of a regularized point source. -/
theorem planarDivergence_sourceVelocity_ne_zero_counterexample :
    planarDivergence (sourceVelocity ⟨1, 0, 1⟩) 0 = 1 / Real.pi ∧
      planarDivergence (sourceVelocity ⟨1, 0, 1⟩) 0 ≠ 0 := by
  have hval : planarDivergence (sourceVelocity ⟨1, 0, 1⟩) 0 = 1 / Real.pi := by
    rw [planarDivergence_sourceVelocity ⟨1, 0, 1⟩ 0
      (denom_ne_zero_of_coreRadius_ne_zero 0 0 (R := 1) one_ne_zero)]; simp
  exact ⟨hval, by rw [hval]; positivity⟩

/-! #### 5. Composite Wind Field -/

/-- Total composite wind velocity superposing uniform, vortex, dipole, and source flows. -/
noncomputable def CompositeWindField.velocity (W : CompositeWindField) (p : ℝ²) : ℝ² :=
  uniformVelocity W.uniform p + (W.vortices.map (fun v ↦ vortexVelocity v p)).sum +
    (W.dipoles.map (fun d ↦ dipoleDisplayedVelocity d p)).sum +
    (W.sources.map (fun s ↦ sourceVelocity s p)).sum
theorem CompositeWindField.velocity_def (W : CompositeWindField) :
    W.velocity = fun p ↦ uniformVelocity W.uniform p +
      (W.vortices.map (fun v ↦ vortexVelocity v p)).sum +
      (W.dipoles.map (fun d ↦ dipoleDisplayedVelocity d p)).sum +
      (W.sources.map (fun s ↦ sourceVelocity s p)).sum := by rfl
theorem CompositeWindField.velocity_apply (W : CompositeWindField) (p : ℝ²) :
    W.velocity p = uniformVelocity W.uniform p +
      (W.vortices.map (fun v ↦ vortexVelocity v p)).sum +
      (W.dipoles.map (fun d ↦ dipoleDisplayedVelocity d p)).sum +
      (W.sources.map (fun s ↦ sourceVelocity s p)).sum := by rfl

/-- Total number of real scalar parameters characterizing a composite wind field. -/
def CompositeWindField.parameterCount (W : CompositeWindField) : ℕ :=
  2 + 4 * W.vortices.length + 5 * W.dipoles.length + 4 * W.sources.length
@[simp] theorem CompositeWindField.parameterCount_def (W : CompositeWindField) :
    W.parameterCount = 2 + 4 * W.vortices.length + 5 * W.dipoles.length + 4 * W.sources.length :=
  by rfl

/-- Exact planar divergence of a composite wind field. -/
theorem planarDivergence_compositeWindField (W : CompositeWindField) (p : ℝ²)
    (hv : ∀ v ∈ W.vortices, ‖p - v.center‖ ^ 2 + v.coreRadius ^ 2 ≠ 0)
    (hd : ∀ d ∈ W.dipoles, ‖p - d.center‖ ^ 2 + d.coreRadius ^ 2 ≠ 0)
    (hs : ∀ s ∈ W.sources, ‖p - s.center‖ ^ 2 + s.coreRadius ^ 2 ≠ 0) :
    planarDivergence W.velocity p =
      (W.dipoles.map (fun d ↦ 2 * d.coreRadius ^ 2 * ⟪d.moment, p - d.center⟫_ℝ /
        (Real.pi * (‖p - d.center‖ ^ 2 + d.coreRadius ^ 2) ^ 3))).sum +
      (W.sources.map (fun s ↦ s.strength * s.coreRadius ^ 2 /
        (Real.pi * (‖p - s.center‖ ^ 2 + s.coreRadius ^ 2) ^ 2))).sum := by
  have hdu : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ uniformVelocity W.uniform y i) p :=
    fun _ ↦ by simp only [uniformVelocity_apply]; exact differentiableAt_const _
  have ⟨hdv, hvv⟩ := planarDivergence_list_sum W.vortices vortexVelocity p
    (fun v hv' ↦ (vortex_grad v p (hv v hv')).1)
  have ⟨hdd, hvd⟩ := planarDivergence_list_sum W.dipoles dipoleDisplayedVelocity p
    (fun d hd' ↦ (dipoleDisplayed_grad d p (hd d hd')).1)
  have ⟨hds, hvs⟩ := planarDivergence_list_sum W.sources sourceVelocity p
    (fun s hs' ↦ (source_grad s p (hs s hs')).1)
  rw [CompositeWindField.velocity_def,
    planarDivergence_add (fun i ↦ ((hdu i).fun_add (hdv i)).fun_add (hdd i)) hds,
    planarDivergence_add (fun i ↦ (hdu i).fun_add (hdv i)) hdd, planarDivergence_add hdu hdv,
    planarDivergence_uniformVelocity, hvv, hvd, hvs,
    List.map_congr_left (fun v hv' ↦ planarDivergence_vortexVelocity v p (hv v hv')),
    List.map_congr_left (fun d hd' ↦ planarDivergence_dipoleDisplayedVelocity d p (hd d hd')),
    List.map_congr_left (fun s hs' ↦ planarDivergence_sourceVelocity s p (hs s hs'))]; simp

/-- A vortex-only composite wind field with nonzero core radii is divergence-free on `ℝ²`. -/
theorem planarDivergence_compositeWindField_eq_zero_of_vortexOnly (W : CompositeWindField) (p : ℝ²)
    (hd : W.dipoles = []) (hs : W.sources = []) (hv : ∀ v ∈ W.vortices, v.coreRadius ≠ 0) :
    planarDivergence W.velocity p = 0 := by
  rw [planarDivergence_compositeWindField W p
    (fun v hv' ↦ denom_ne_zero_of_coreRadius_ne_zero p v.center (hv v hv'))
    (by simp [hd]) (by simp [hs]), hd, hs]; simp

/-- A composite wind field with unregularized dipoles and sources (`R₀ = 0`) is divergence-free
away from singular centers. -/
theorem planarDivergence_compositeWindField_eq_zero_of_unregularized (W : CompositeWindField)
    (p : ℝ²) (hv : ∀ v ∈ W.vortices, ‖p - v.center‖ ^ 2 + v.coreRadius ^ 2 ≠ 0)
    (hd : ∀ d ∈ W.dipoles, d.coreRadius = 0 ∧ p ≠ d.center)
    (hs : ∀ s ∈ W.sources, s.coreRadius = 0 ∧ p ≠ s.center) :
    planarDivergence W.velocity p = 0 := by
  rw [planarDivergence_compositeWindField W p hv
    (fun d hd' ↦ denom_ne_zero_of_ne p d.center d.coreRadius (hd d hd').2)
    (fun s hs' ↦ denom_ne_zero_of_ne p s.center s.coreRadius (hs s hs').2),
    List.map_congr_left (l := W.dipoles) (g := fun _ ↦ (0 : ℝ))
      (fun d hd' ↦ by simp [(hd d hd').1]),
    List.map_congr_left (l := W.sources) (g := fun _ ↦ (0 : ℝ))
      (fun s hs' ↦ by simp [(hs s hs').1])]; simp

/-! ### Part 2: Flight-Sensitive Areas and Elliptical Penalties -/

/-- Planar counter-clockwise rotation matrix by angle `α`. -/
noncomputable def rotationMatrix2 (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos α | 0, 1 => -Real.sin α | 1, 0 => Real.sin α | 1, 1 => Real.cos α
theorem rotationMatrix2_def (α : ℝ) : rotationMatrix2 α = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos α | 0, 1 => -Real.sin α | 1, 0 => Real.sin α | 1, 1 => Real.cos α := by rfl
@[simp] theorem rotationMatrix2_zero_zero (α : ℝ) : rotationMatrix2 α 0 0 = Real.cos α := by rfl
@[simp] theorem rotationMatrix2_zero_one (α : ℝ) : rotationMatrix2 α 0 1 = -Real.sin α := by rfl
@[simp] theorem rotationMatrix2_one_zero (α : ℝ) : rotationMatrix2 α 1 0 = Real.sin α := by rfl
@[simp] theorem rotationMatrix2_one_one (α : ℝ) : rotationMatrix2 α 1 1 = Real.cos α := by rfl

/-- The planar rotation matrix belongs to the special orthogonal group `SO(2)`. -/
theorem rotationMatrix2_mem_specialOrthogonalGroup (α : ℝ) :
    rotationMatrix2 α ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]; refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] <;>
      linarith [Real.sin_sq_add_cos_sq α]
  · rw [Matrix.det_fin_two]; simp; linarith [Real.sin_sq_add_cos_sq α]

/-- The ratio of the first-column entries of `rotationMatrix2 α` recovers `tan α`. -/
theorem orientation_tan_eq (α : ℝ) (hcos : Real.cos α ≠ 0) :
    rotationMatrix2 α 1 0 / rotationMatrix2 α 0 0 = Real.tan α := by
  simp only [rotationMatrix2_one_zero, rotationMatrix2_zero_zero]
  exact (div_eq_iff hcos).mpr (by rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos])

/-- An elliptical flight-sensitive region given by weight, semi-axes, center, and angle. -/
@[ext] structure EllipticalRegion where
  /-- Scalar penalty weight `c_s`. -/
  weight : ℝ
  /-- Semi-major axis length `a`. -/
  semiMajor : ℝ
  /-- Semi-minor axis length `b`. -/
  semiMinor : ℝ
  /-- Geometric center `X_sc` in `ℝ²`. -/
  center : ℝ²
  /-- Orientation angle `α` in radians. -/
  angle : ℝ

/-- Elliptical metric matrix `A = R D Rᵀ` associated with an `EllipticalRegion`. -/
noncomputable def EllipticalRegion.metricMatrix (E : EllipticalRegion) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  rotationMatrix2 E.angle * Matrix.diagonal ![1 / E.semiMajor ^ 2, 1 / E.semiMinor ^ 2] *
    (rotationMatrix2 E.angle)ᵀ
theorem EllipticalRegion.metricMatrix_def (E : EllipticalRegion) : E.metricMatrix =
    rotationMatrix2 E.angle * Matrix.diagonal ![1 / E.semiMajor ^ 2, 1 / E.semiMinor ^ 2] *
      (rotationMatrix2 E.angle)ᵀ := by rfl

/-- The elliptical metric matrix is symmetric. -/
theorem EllipticalRegion.metricMatrix_isSymm (E : EllipticalRegion) : E.metricMatrix.IsSymm := by
  rw [Matrix.IsSymm, EllipticalRegion.metricMatrix_def]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The elliptical metric matrix is positive definite whenever both semi-axes are nonzero. -/
theorem EllipticalRegion.metricMatrix_posDef (E : EllipticalRegion)
    (ha : E.semiMajor ≠ 0) (hb : E.semiMinor ≠ 0) : E.metricMatrix.PosDef := by
  have hD : (Matrix.diagonal ![1 / E.semiMajor ^ 2, 1 / E.semiMinor ^ 2]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i
    · exact one_div_pos.mpr (sq_pos_of_ne_zero ha)
    · exact one_div_pos.mpr (sq_pos_of_ne_zero hb)
  have hR_mul : rotationMatrix2 E.angle * (rotationMatrix2 E.angle)ᵀ = 1 := by
    have hSO := Matrix.mem_specialOrthogonalGroup_iff.mp
      (rotationMatrix2_mem_specialOrthogonalGroup E.angle)
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hSO.1
  have hinj : Function.Injective (fun v : Fin 2 → ℝ ↦ v ᵥ* rotationMatrix2 E.angle) :=
    fun u v huv ↦ by
      simpa [Matrix.vecMul_vecMul, hR_mul] using congrArg (· ᵥ* (rotationMatrix2 E.angle)ᵀ) huv
  rw [EllipticalRegion.metricMatrix_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same hinj

/-- Elliptical norm `‖v‖_A = √(vᵀ A v)` induced by the metric matrix of an `EllipticalRegion`. -/
noncomputable def EllipticalRegion.ellipticNorm (E : EllipticalRegion) (v : ℝ²) : ℝ :=
  Real.sqrt (dotProduct v (E.metricMatrix.mulVec v))
theorem EllipticalRegion.ellipticNorm_def (E : EllipticalRegion) :
    E.ellipticNorm = fun v : ℝ² ↦ Real.sqrt (dotProduct v (E.metricMatrix.mulVec v)) := by rfl

private theorem EllipticalRegion.quadForm_pos (E : EllipticalRegion) (ha : E.semiMajor ≠ 0)
    (hb : E.semiMinor ≠ 0) {v : ℝ²} (hv : v ≠ 0) : 0 < dotProduct v (E.metricMatrix.mulVec v) := by
  have hv' : (⇑v : Fin 2 → ℝ) ≠ 0 := fun h ↦ hv (by ext i; exact congrFun h i)
  simpa using (E.metricMatrix_posDef ha hb).dotProduct_mulVec_pos hv'

/-- The elliptical norm of the zero vector is zero. -/
@[simp] theorem EllipticalRegion.ellipticNorm_zero (E : EllipticalRegion) :
    E.ellipticNorm 0 = 0 := by rw [EllipticalRegion.ellipticNorm_def]; simp

/-- The elliptical norm is strictly positive on nonzero vectors when semi-axes are nonzero. -/
theorem EllipticalRegion.ellipticNorm_pos_of_ne_zero (E : EllipticalRegion)
    (ha : E.semiMajor ≠ 0) (hb : E.semiMinor ≠ 0) {v : ℝ²} (hv : v ≠ 0) :
    0 < E.ellipticNorm v := Real.sqrt_pos.mpr (E.quadForm_pos ha hb hv)

/-- When both semi-axes are nonzero, the elliptical norm vanishes iff the vector is zero. -/
theorem EllipticalRegion.ellipticNorm_eq_zero_iff (E : EllipticalRegion)
    (ha : E.semiMajor ≠ 0) (hb : E.semiMinor ≠ 0) (v : ℝ²) : E.ellipticNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ by_contra fun hv ↦ ne_of_gt (E.ellipticNorm_pos_of_ne_zero ha hb hv) h, ?_⟩
  rintro rfl; exact E.ellipticNorm_zero

/-- Soft inverse-elliptical-norm penalty associated with an `EllipticalRegion`. -/
noncomputable def EllipticalRegion.softPenalty (E : EllipticalRegion) (p : ℝ²) : ℝ :=
  1 / E.ellipticNorm (p - E.center)
theorem EllipticalRegion.softPenalty_def (E : EllipticalRegion) :
    E.softPenalty = fun p ↦ 1 / E.ellipticNorm (p - E.center) := by rfl
theorem EllipticalRegion.softPenalty_apply (E : EllipticalRegion) (p : ℝ²) :
    E.softPenalty p = 1 / E.ellipticNorm (p - E.center) := by rfl

/-- Weighted aggregate soft penalty over a finite list of elliptical flight-sensitive regions. -/
noncomputable def totalSoftPenalty (regions : List EllipticalRegion) (p : ℝ²) : ℝ :=
  (regions.map (fun E ↦ E.weight * E.softPenalty p)).sum
theorem totalSoftPenalty_def (regions : List EllipticalRegion) :
    totalSoftPenalty regions = fun p ↦ (regions.map (fun E ↦ E.weight * E.softPenalty p)).sum :=
  by rfl
@[simp] theorem totalSoftPenalty_apply (regions : List EllipticalRegion) (p : ℝ²) :
    totalSoftPenalty regions p = (regions.map (fun E ↦ E.weight * E.softPenalty p)).sum := by rfl

/-- Exponential hard penalty interpolating between `exp c` at center and `exp d` on perimeter. -/
noncomputable def EllipticalRegion.hardPenalty (E : EllipticalRegion) (c d : ℝ) (p : ℝ²) : ℝ :=
  Real.exp ((-d + c) * (1 - E.ellipticNorm (p - E.center)) + d)
theorem EllipticalRegion.hardPenalty_def (E : EllipticalRegion) (c d : ℝ) :
    E.hardPenalty c d = fun p ↦ Real.exp ((-d + c) * (1 - E.ellipticNorm (p - E.center)) + d) :=
  by rfl
@[simp] theorem EllipticalRegion.hardPenalty_apply (E : EllipticalRegion) (c d : ℝ) (p : ℝ²) :
    E.hardPenalty c d p = Real.exp ((-d + c) * (1 - E.ellipticNorm (p - E.center)) + d) := by rfl

/-- At the center of the elliptical region, the hard penalty evaluates to `exp c`. -/
theorem EllipticalRegion.hardPenalty_at_center (E : EllipticalRegion) (c d : ℝ) :
    E.hardPenalty c d E.center = Real.exp c := by simp

/-- On the ellipse perimeter `‖p - center‖_A = 1`, the hard penalty evaluates to `exp d`. -/
theorem EllipticalRegion.hardPenalty_on_perimeter (E : EllipticalRegion) (c d : ℝ) (p : ℝ²)
    (hp : E.ellipticNorm (p - E.center) = 1) : E.hardPenalty c d p = Real.exp d := by simp [hp]

/-- Exact gradient of the soft elliptical penalty away from the ellipse center. -/
theorem hasGradientAt_softPenalty (E : EllipticalRegion) (p : ℝ²)
    (ha : E.semiMajor ≠ 0) (hb : E.semiMinor ≠ 0) (hp : p ≠ E.center) :
    HasGradientAt E.softPenalty
      (-(1 / E.ellipticNorm (p - E.center) ^ 3) •
        WithLp.toLp 2 (E.metricMatrix.mulVec (p - E.center))) p := by
  let A := E.metricMatrix
  have hsymm : A 1 0 = A 0 1 := by
    simpa [Matrix.IsSymm, A] using congrFun (congrFun E.metricMatrix_isSymm 0) 1
  let q : ℝ² → ℝ := fun y ↦ dotProduct (y - E.center) (A.mulVec (y - E.center))
  have hx := hg_coord 0 E.center p; have hy := hg_coord 1 E.center p
  have hq : HasGradientAt q ((2 : ℝ) • WithLp.toLp 2 (A.mulVec (p - E.center))) p := by
    convert hg_add (hg_add (hg_const_mul (A 0 0) (hg_pow hx 2))
      (hg_mul (hg_const_mul (A 0 1 + A 1 0) hx) hy))
      (hg_const_mul (A 1 1) (hg_pow hy 2)) using 1
    · funext y; simp only [q, dotProduct, Matrix.mulVec, Fin.sum_univ_two, WithLp.ofLp_sub,
        Pi.sub_apply]; ring
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, hsymm] <;> ring
  have hq_pos : 0 < q p := E.quadForm_pos ha hb (sub_ne_zero.mpr hp)
  have hsqrt_ne : Real.sqrt (q p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  convert hg_comp ((Real.hasDerivAt_sqrt (ne_of_gt hq_pos)).fun_inv hsqrt_ne) hq using 1
  · funext y; simp only [EllipticalRegion.softPenalty_apply, EllipticalRegion.ellipticNorm_def,
      one_div, WithLp.ofLp_sub, q, A]
  · ext i; have hnorm : E.ellipticNorm (p - E.center) = Real.sqrt (q p) := by rfl
    simp only [PiLp.smul_apply, smul_eq_mul, hnorm, A]; field_simp [hsqrt_ne]

end Papers.arxiv_2509_00972
