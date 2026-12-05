module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric J. Ching, Ryan F. Johnson, Andrew D.
   Kercher, "Conservative, pressure-equilibrium-preserving discontinuous Galerkin method for
   compressible, multicomponent flows", arXiv:2501.12532, https://arxiv.org/abs/2501.12532.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_12532/README.md.
-/

public import Papers.arxiv_2501_12532.Thermodynamics
public import Papers.arxiv_2501_12532.DGDiscretization
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Conservative Discontinuous Galerkin Semi-Discretization and VEP

Element-local conservative DG semi-discretization, local Lax--Friedrichs flux, velocity-equilibrium
preservation (VEP), and Forward Euler / Shu--Osher SSPRK velocity-equilibrium remarks from
Section 2.1 of `arXiv:2501.12532`.

## Source correspondence

* Section 2.1 (`\label{sec:DG-discretization}`, L318--508) of `PEP_journal_paper.tex`:
  `\label{eq:lax-friedrichs}` (L355), `\label{eq:dg-integral-form-conservative}` (L372),
  `\label{eq:dg-mass-matrix-form-conservative}` (L378),
  `\label{eq:dg-state-evolution-conservative}` (L385),
  `\label{eq:velocity-evolution-equation}` (L404),
  `\label{lem:velocity-equilibrium-preservation-standard-dg}` (L409--445),
  `\label{eq:velocity-equilibrium-condition-general-numerical-flux}` (L416), and VEP remarks
  (L446--508).
-/

public section

namespace Papers.arxiv_2501_12532

open Bornology MeasureTheory Matrix Module Set TauCeti
open scoped ENNReal

/-! ### Shared integrability and 1D unit-interval facet helpers -/

namespace PolyhedralDGElement

variable {d nf nb nq : ℕ} (elem : PolyhedralDGElement d nf nb nq)

/-- Every boundary facet of a polyhedral DG element lies in the closure of the open cell. -/
theorem facet_subset_closure (f : Fin nf) : elem.facet f ⊆ closure elem.cell := by
  rw [facet_def, cell_def, polyhedronFacet_eq_closure_inter]; exact Set.inter_subset_left

/-- Any function continuous on `closure elem.cell` is integrable on `elem.cell` with respect to
Lebesgue volume. -/
theorem integrableOn_cell_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : ContinuousOn g (closure elem.cell)) :
    IntegrableOn g elem.cell volume :=
  hg.integrableOn_of_subset_isCompact (by rw [cell_def]; exact elem.boundedCell.isCompact_closure)
    elem.measurableSet_cell subset_closure (by
      simpa [Measure.restrict_apply_univ] using elem.isFiniteMeasure_cell.measure_univ_lt_top.ne)

/-- Any function continuous on `elem.facet f` is integrable on that facet with respect to
`(d - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem integrableOn_facet_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    (f : Fin nf) {g : EuclideanSpace ℝ (Fin d) → E} (hg : ContinuousOn g (elem.facet f)) :
    IntegrableOn g (elem.facet f) μHE[d - 1] := by
  have hcomp : IsCompact (elem.facet f) :=
    (by rw [cell_def]; exact elem.boundedCell.isCompact_closure :
      IsCompact (closure elem.cell)).of_isClosed_subset
      (by rw [facet_def]; exact isClosed_polyhedronFacet elem.normals elem.thresholds f)
      (elem.facet_subset_closure f)
  have hlt := euclideanHausdorffMeasure_polyhedronFacet_lt_top elem.unitNormals
    elem.thresholds elem.boundedCell f
  rw [finrank_euclideanSpace_fin, ← facet_def] at hlt
  exact hg.integrableOn_of_subset_isCompact hcomp (elem.measurableSet_facet f) Subset.rfl hlt.ne

/-- Any function continuous on `closure elem.cell` is integrable on each boundary facet. -/
theorem integrableOn_facet_of_continuousOn_closure {E : Type*} [NormedAddCommGroup E]
    (f : Fin nf) {g : EuclideanSpace ℝ (Fin d) → E} (hg : ContinuousOn g (closure elem.cell)) :
    IntegrableOn g (elem.facet f) μHE[d - 1] :=
  elem.integrableOn_facet_of_continuousOn f (hg.mono (elem.facet_subset_closure f))

end PolyhedralDGElement

section UnitIntervalP1Facets

private lemma unitIntervalP1Element_closedPolyhedron :
    closedPolyhedron unitIntervalP1Element.normals unitIntervalP1Element.thresholds =
      {x : EuclideanSpace ℝ (Fin 1) | ∀ k, 0 ≤ x k ∧ x k ≤ 1} := by
  ext x; simp only [mem_closedPolyhedron_iff, Set.mem_ofPred_eq]
  refine ⟨fun h k ↦ ?_, fun h f ↦ ?_⟩
  · fin_cases k
    have h0 := h 0; have h1 := h 1
    simp only [unitIntervalP1Element_normals_zero, unitIntervalP1Element_thresholds_zero,
      unitIntervalP1Element_normals_one, unitIntervalP1Element_thresholds_one,
      inner_neg_right, EuclideanSpace.inner_single_right, conj_trivial] at h0 h1
    change 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1
    exact ⟨by linarith, by linarith⟩
  · fin_cases f
    · change inner ℝ x (unitIntervalP1Element.normals 0) ≤ unitIntervalP1Element.thresholds 0
      simp only [unitIntervalP1Element_normals_zero, unitIntervalP1Element_thresholds_zero,
        EuclideanSpace.inner_single_right, conj_trivial]
      linarith [(h 0).2]
    · change inner ℝ x (unitIntervalP1Element.normals 1) ≤ unitIntervalP1Element.thresholds 1
      simp only [unitIntervalP1Element_normals_one, unitIntervalP1Element_thresholds_one,
        inner_neg_right, EuclideanSpace.inner_single_right, conj_trivial]
      linarith [(h 0).1]

private lemma unitIntervalP1Element_facet_eq (f : Fin 2) (c : ℝ) (hc0 : 0 ≤ c ∧ c ≤ 1)
    (hf : ∀ x : EuclideanSpace ℝ (Fin 1),
      x ∈ polyhedronHyperplane unitIntervalP1Element.normals
        unitIntervalP1Element.thresholds f ↔ x 0 = c) :
    unitIntervalP1Element.facet f = {WithLp.toLp 2 fun _ ↦ c} := by
  rw [PolyhedralDGElement.facet_def, polyhedronFacet_eq_closedPolyhedron_inter
    unitIntervalP1Element.nonemptyCell, unitIntervalP1Element_closedPolyhedron]
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hf, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ by ext i; fin_cases i; exact hx, by rintro rfl; exact ⟨fun _ ↦ hc0, rfl⟩⟩

/-- The `0`-th facet of `unitIntervalP1Element` is the singleton `{1}`. -/
theorem unitIntervalP1Element_facet_zero :
    unitIntervalP1Element.facet 0 = {WithLp.toLp 2 fun _ ↦ (1 : ℝ)} :=
  unitIntervalP1Element_facet_eq 0 1 ⟨zero_le_one, le_rfl⟩ fun x ↦ by
    simp [mem_polyhedronHyperplane_iff, unitIntervalP1Element_normals_zero,
      unitIntervalP1Element_thresholds_zero, EuclideanSpace.inner_single_right]

/-- The `1`-st facet of `unitIntervalP1Element` is the singleton `{0}`. -/
theorem unitIntervalP1Element_facet_one :
    unitIntervalP1Element.facet 1 = {WithLp.toLp 2 fun _ ↦ (0 : ℝ)} :=
  unitIntervalP1Element_facet_eq 1 0 ⟨le_rfl, zero_le_one⟩ fun x ↦ by
    simp [mem_polyhedronHyperplane_iff, unitIntervalP1Element_normals_one,
      unitIntervalP1Element_thresholds_one, EuclideanSpace.inner_single_right]

private lemma unitIntervalP1Element_facetIntegral_singleton (f : Fin 2)
    (pt : EuclideanSpace ℝ (Fin 1)) (hfac : unitIntervalP1Element.facet f = {pt})
    (g : EuclideanSpace ℝ (Fin 1) → ℝ) : unitIntervalP1Element.facetIntegral f g = g pt := by
  have h1 := unitIntervalP1Element_facetMeasure f
  rw [PolyhedralDGElement.facetIntegral_def, hfac, setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [PolyhedralDGElement.facetIntegral_def, hfac,
    setIntegral_congr_fun (MeasurableSet.singleton pt) (g := fun _ ↦ g pt) fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx], setIntegral_const, smul_eq_mul, h1, one_mul]

/-- Facet integral on the right endpoint (`f = 0`) of `unitIntervalP1Element` evaluates `g` at
`1`. -/
@[simp] theorem unitIntervalP1Element_facetIntegral_zero (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    unitIntervalP1Element.facetIntegral 0 g = g (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) :=
  unitIntervalP1Element_facetIntegral_singleton 0 _ unitIntervalP1Element_facet_zero g

/-- Facet integral on the left endpoint (`f = 1`) of `unitIntervalP1Element` evaluates `g` at
`0`. -/
@[simp] theorem unitIntervalP1Element_facetIntegral_one (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    unitIntervalP1Element.facetIntegral 1 g = g (WithLp.toLp 2 fun _ ↦ (0 : ℝ)) :=
  unitIntervalP1Element_facetIntegral_singleton 1 _ unitIntervalP1Element_facet_one g

/-- Combined evaluation of both boundary facet integrals of `unitIntervalP1Element`. -/
theorem unitIntervalP1Element_facetIntegral (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    unitIntervalP1Element.facetIntegral 0 g = g (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) ∧
      unitIntervalP1Element.facetIntegral 1 g = g (WithLp.toLp 2 fun _ ↦ (0 : ℝ)) :=
  ⟨unitIntervalP1Element_facetIntegral_zero g, unitIntervalP1Element_facetIntegral_one g⟩

end UnitIntervalP1Facets

/-! ### Conservative DG semi-discretization and Lax--Friedrichs flux -/

section ConservativeDGFormulation

variable {d nf nb nq m : ℕ}

section
variable (elem : PolyhedralDGElement d nf nb nq)
  (flux : EuclideanSpace ℝ (Fin d) → Fin d → Fin m → ℝ)
  (numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin m → ℝ)

/-- Element volume integral term `∫_κ ∇φ_i · F_a(x) dx` for basis function `i` and state
component `a`. -/
noncomputable def consDGVolumeTerm (i : Fin nb) (a : Fin m) : ℝ :=
  ∫ x in elem.cell,
    ∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) * flux x r a

theorem consDGVolumeTerm_def (i : Fin nb) (a : Fin m) : consDGVolumeTerm elem flux i a =
    ∫ x in elem.cell,
      ∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) * flux x r a := by rfl

@[simp, grind =] theorem consDGVolumeTerm_apply (i : Fin nb) (a : Fin m) :
    consDGVolumeTerm elem flux i a = ∫ x in elem.cell,
      ∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) * flux x r a := by rfl

/-- Element surface integral term `∑_f ∫_{Γ_f} φ_i F†_{f,a} ds` for basis function `i` and state
component `a`. -/
noncomputable def consDGSurfaceTerm (i : Fin nb) (a : Fin m) : ℝ :=
  ∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x a

theorem consDGSurfaceTerm_def (i : Fin nb) (a : Fin m) : consDGSurfaceTerm elem numFlux i a =
    ∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x a := by rfl

@[simp, grind =] theorem consDGSurfaceTerm_apply (i : Fin nb) (a : Fin m) :
    consDGSurfaceTerm elem numFlux i a =
      ∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x a := by rfl

/-- Element conservative DG residual `∫_κ ∇φ_i · F_a dx - ∑_f ∫_{Γ_f} φ_i F†_{f,a} ds`
satisfying `M (d_t yHat)_a = consDGResidual`. -/
noncomputable def consDGResidual (i : Fin nb) (a : Fin m) : ℝ :=
  consDGVolumeTerm elem flux i a - consDGSurfaceTerm elem numFlux i a

theorem consDGResidual_def (i : Fin nb) (a : Fin m) : consDGResidual elem flux numFlux i a =
    consDGVolumeTerm elem flux i a - consDGSurfaceTerm elem numFlux i a := by rfl

@[simp, grind =] theorem consDGResidual_apply (i : Fin nb) (a : Fin m) :
    consDGResidual elem flux numFlux i a =
      consDGVolumeTerm elem flux i a - consDGSurfaceTerm elem numFlux i a := by rfl

/-- Modal/nodal coefficient time derivative `d_t yHat = M⁻¹ (vol - surf)` of the conservative DG
semi-discretization. -/
noncomputable def consDGTimeDerivHat (i : Fin nb) (a : Fin m) : ℝ :=
  (elem.massMatrix⁻¹ *ᵥ fun k ↦ consDGResidual elem flux numFlux k a) i

theorem consDGTimeDerivHat_def (i : Fin nb) (a : Fin m) :
    consDGTimeDerivHat elem flux numFlux i a =
      (elem.massMatrix⁻¹ *ᵥ fun k ↦ consDGResidual elem flux numFlux k a) i := by rfl

@[simp, grind =] theorem consDGTimeDerivHat_apply (i : Fin nb) (a : Fin m) :
    consDGTimeDerivHat elem flux numFlux i a =
      (elem.massMatrix⁻¹ *ᵥ fun k ↦ consDGResidual elem flux numFlux k a) i := by rfl

/-- Spatial evaluation `∂_t y(x) = ∑_k φ_k(x) (d_t yHat)_k` of the conservative DG state time
derivative at `x`. -/
noncomputable def consDGTimeDerivAt (x : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  elem.evalField (consDGTimeDerivHat elem flux numFlux) x

theorem consDGTimeDerivAt_def (x : EuclideanSpace ℝ (Fin d)) :
    consDGTimeDerivAt elem flux numFlux x =
      elem.evalField (consDGTimeDerivHat elem flux numFlux) x := by rfl

@[simp, grind =] theorem consDGTimeDerivAt_apply (x : EuclideanSpace ℝ (Fin d)) (a : Fin m) :
    consDGTimeDerivAt elem flux numFlux x a =
      ∑ k : Fin nb, elem.basis k x * consDGTimeDerivHat elem flux numFlux k a := by
  rw [consDGTimeDerivAt_def, PolyhedralDGElement.evalField_apply]

/-- Mass-matrix identity `M *ᵥ (d_t yHat)_a = consDGResidual_a`. -/
theorem massMatrix_mulVec_consDGTimeDerivHat (a : Fin m) :
    elem.massMatrix *ᵥ (fun i ↦ consDGTimeDerivHat elem flux numFlux i a) =
      fun i ↦ consDGResidual elem flux numFlux i a := by
  simpa only [consDGTimeDerivHat_def] using
    elem.massMatrix_mulVec_inv (fun k ↦ consDGResidual elem flux numFlux k a)

/-- Element weak-form identity `∫_κ φ_i (d_t y)_a dx = consDGResidual_a` relating the
semi-discrete evolution to the element integral equation. -/
theorem integral_basis_mul_consDGTimeDerivAt (i : Fin nb) (a : Fin m) :
    (∫ x in elem.cell, elem.basis i x * consDGTimeDerivAt elem flux numFlux x a) =
      consDGResidual elem flux numFlux i a := by
  simp_rw [consDGTimeDerivAt_apply, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun j _ ↦ (elem.basis_integrable_mul i j).mul_const _]
  simp_rw [integral_mul_const, ← PolyhedralDGElement.massMatrix_apply]
  simpa [Matrix.mulVec, dotProduct] using
    congrFun (massMatrix_mulVec_consDGTimeDerivHat elem flux numFlux a) i

end

private lemma consDGTimeDerivHat_congr (elem : PolyhedralDGElement d nf nb nq)
    {flux₁ flux₂ : EuclideanSpace ℝ (Fin d) → Fin d → Fin m → ℝ}
    {numFlux₁ numFlux₂ : Fin nf → EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hf : ∀ x ∈ elem.cell, flux₁ x = flux₂ x)
    (hn : ∀ f : Fin nf, ∀ x ∈ elem.facet f, numFlux₁ f x = numFlux₂ f x) :
    consDGTimeDerivHat elem flux₁ numFlux₁ = consDGTimeDerivHat elem flux₂ numFlux₂ := by
  ext i a; simp only [consDGTimeDerivHat_apply]; congr 1; ext k
  simp only [consDGResidual_apply, consDGVolumeTerm_apply, consDGSurfaceTerm_apply]; congr 1
  · exact setIntegral_congr_fun elem.measurableSet_cell fun x hx ↦ by simp [hf x hx]
  · simp_rw [PolyhedralDGElement.facetIntegral_def]
    exact Finset.sum_congr rfl fun f _ ↦
      setIntegral_congr_fun (elem.measurableSet_facet f) fun x hx ↦ by simp [hn f x hx]

/-- Local Lax--Friedrichs numerical flux
`F†(y⁺, y⁻, n) = (1/2) (F(y⁺) + F(y⁻)) · n + (1/2) λ (y⁺ - y⁻)`. -/
noncomputable def laxFriedrichsFlux (flux : (Fin m → ℝ) → Fin d → Fin m → ℝ)
    (waveSpeed : ℝ) (yPlus yMinus : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  fun a ↦ (1 / 2 : ℝ) * (∑ r : Fin d, n r * (flux yPlus r a + flux yMinus r a)) +
    (1 / 2 : ℝ) * waveSpeed * (yPlus a - yMinus a)

theorem laxFriedrichsFlux_def (flux : (Fin m → ℝ) → Fin d → Fin m → ℝ)
    (waveSpeed : ℝ) (yPlus yMinus : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsFlux flux waveSpeed yPlus yMinus n = fun a ↦ (1 / 2 : ℝ) *
      (∑ r : Fin d, n r * (flux yPlus r a + flux yMinus r a)) +
      (1 / 2 : ℝ) * waveSpeed * (yPlus a - yMinus a) := by rfl

@[simp, grind =] theorem laxFriedrichsFlux_apply (flux : (Fin m → ℝ) → Fin d → Fin m → ℝ)
    (waveSpeed : ℝ) (yPlus yMinus : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d)) (a : Fin m) :
    laxFriedrichsFlux flux waveSpeed yPlus yMinus n a = (1 / 2 : ℝ) *
      (∑ r : Fin d, n r * (flux yPlus r a + flux yMinus r a)) +
      (1 / 2 : ℝ) * waveSpeed * (yPlus a - yMinus a) := by rfl

/-- Consistency of the local Lax--Friedrichs flux: when `y⁺ = y⁻ = y`, it reduces to the physical
normal flux `∑_r n_r F_r(y)`. -/
theorem laxFriedrichsFlux_consistent (flux : (Fin m → ℝ) → Fin d → Fin m → ℝ)
    (waveSpeed : ℝ) (y : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d)) (a : Fin m) :
    laxFriedrichsFlux flux waveSpeed y y n a = ∑ r : Fin d, n r * flux y r a := by
  simp only [laxFriedrichsFlux_apply, sub_self, mul_zero, add_zero]
  rw [show (∑ r : Fin d, n r * (flux y r a + flux y r a)) = 2 * ∑ r : Fin d, n r * flux y r a
    from by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Conservativity (skew-symmetry) of the local Lax--Friedrichs flux under swapping `(y⁺, y⁻)`
and negating the unit normal `n`. -/
theorem laxFriedrichsFlux_conservative (flux : (Fin m → ℝ) → Fin d → Fin m → ℝ)
    (waveSpeed : ℝ) (yPlus yMinus : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsFlux flux waveSpeed yMinus yPlus (-n) =
      -laxFriedrichsFlux flux waveSpeed yPlus yMinus n := by
  ext a; simp only [laxFriedrichsFlux_apply, Pi.neg_apply, PiLp.neg_apply]
  rw [show (∑ r : Fin d, (-n r) * (flux yMinus r a + flux yPlus r a)) =
    -∑ r : Fin d, n r * (flux yPlus r a + flux yMinus r a) from by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Induced velocity time derivative `(1 / ρ) (d_t(ρ v_j) - v_j ∑_i W_i d_t C_i)` from a
conservative state time derivative `dyCons` at state `y`. -/
noncomputable def consDGTimeDerivVel {ns : ℕ} (mix : ThermallyPerfectMixture ns)
    (y dyCons : Fin (d + 1 + ns) → ℝ) (j : Fin d) : ℝ :=
  (1 / densityOfState mix y) * (dyCons (momIdx j) -
    velocityOfState mix y j * ∑ i : Fin ns, mix.molarMass i * dyCons (specIdx i))

theorem consDGTimeDerivVel_def {ns : ℕ} (mix : ThermallyPerfectMixture ns)
    (y dyCons : Fin (d + 1 + ns) → ℝ) (j : Fin d) :
    consDGTimeDerivVel mix y dyCons j = (1 / densityOfState mix y) * (dyCons (momIdx j) -
      velocityOfState mix y j * ∑ i : Fin ns, mix.molarMass i * dyCons (specIdx i)) := by rfl

@[simp, grind =] theorem consDGTimeDerivVel_apply {ns : ℕ} (mix : ThermallyPerfectMixture ns)
    (y dyCons : Fin (d + 1 + ns) → ℝ) (j : Fin d) :
    consDGTimeDerivVel mix y dyCons j = (1 / densityOfState mix y) * (dyCons (momIdx j) -
      velocityOfState mix y j * ∑ i : Fin ns, mix.molarMass i * dyCons (specIdx i)) := by rfl

/-- Exact velocity-evolution chain rule: along any differentiable state curve `t ↦ y t` with
`ρ(y t) ≠ 0`, the time derivative of `velocityOfState mix (y t) j` equals
`consDGTimeDerivVel mix (y t) dy j`. -/
theorem hasDerivAt_velocity_of_consDeriv {ns : ℕ} {mix : ThermallyPerfectMixture ns}
    {y : ℝ → Fin (d + 1 + ns) → ℝ} {dy : Fin (d + 1 + ns) → ℝ} {t : ℝ}
    (hy : HasDerivAt y dy t) (hρ : densityOfState mix (y t) ≠ 0) (j : Fin d) :
    HasDerivAt (fun s ↦ velocityOfState mix (y s) j) (consDGTimeDerivVel mix (y t) dy j) t := by
  have hyc : ∀ a, HasDerivAt (fun s ↦ y s a) (dy a) t := fun a ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a).hasFDerivAt.comp_hasDerivAt t hy
  have hdρ : HasDerivAt (fun s ↦ densityOfState mix (y s))
      (∑ i : Fin ns, mix.molarMass i * dy (specIdx i)) t :=
    (HasDerivAt.fun_sum fun i _ ↦ by
      simpa only [smul_eq_mul] using (hyc (specIdx i)).const_mul (mix.molarMass i))
      |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [densityOfState_apply])
  refine (((hyc (momIdx j)).fun_div hdρ hρ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [velocityOfState_apply])).congr_deriv ?_
  rw [consDGTimeDerivVel_apply, velocityOfState_apply]; field_simp [hρ]

end ConservativeDGFormulation

/-! ### Shared continuity, linear-independence, and flux-algebra helpers -/

section SharedHelpers

variable {d nf nb nq ns : ℕ}

theorem sum_mul_sum_comm {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℝ) (b : β → ℝ) (f : α → β → ℝ) :
    (∑ x : α, a x * ∑ y : β, b y * f x y) = ∑ y : β, b y * ∑ x : α, a x * f x y := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_sum_mul_comm {α : Type*} [Fintype α] (c : ℝ) (b f : α → ℝ) :
    c * (∑ i : α, b i * f i) = ∑ i : α, b i * (c * f i) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem continuous_fderiv_basis (elem : PolyhedralDGElement d nf nb nq)
    (i : Fin nb) (r : Fin d) :
    Continuous (fun x ↦ fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1)) :=
  ((elem.contDiffBasis i).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuousOn_state_of_components {E : Type*} [TopologicalSpace E]
    {S : Set E} {g : E → Fin (d + 1 + ns) → ℝ}
    (hm : ∀ k : Fin d, ContinuousOn (fun x ↦ g x (momIdx k)) S)
    (ht : ContinuousOn (fun x ↦ g x thermoIdx) S)
    (hs : ∀ i : Fin ns, ContinuousOn (fun x ↦ g x (specIdx i)) S) : ContinuousOn g S := by
  have hg : g = fun x ↦ mkState d ns (momentumVec (g x)) (thermoComp (g x))
      (speciesConc (g x)) := funext fun x ↦ state_eq_mkState (g x)
  rw [hg, continuousOn_pi]; intro a
  simp only [mkState_def, momentumVec_apply, thermoComp_apply, speciesConc_apply]
  split_ifs with h1 h2
  · exact hm ⟨a.1, h1⟩
  · exact ht
  · exact hs ⟨a.1 - (d + 1), by omega⟩

theorem continuousOn_densityOfState {E : Type*} [TopologicalSpace E]
    (mix : ThermallyPerfectMixture ns) {S : Set E} {y : E → Fin (d + 1 + ns) → ℝ}
    (hy : ContinuousOn y S) : ContinuousOn (fun x ↦ densityOfState mix (y x)) S :=
  (continuousOn_finsetSum Finset.univ fun i _ ↦ (continuousOn_const (c := mix.molarMass i)).mul
    ((continuous_apply (specIdx i)).comp_continuousOn hy)).congr fun _ _ ↦ by
      simp [densityOfState_apply]

theorem continuousOn_consConvectiveFluxOfP {E : Type*} [TopologicalSpace E]
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) {S : Set E} {y : E → Fin (d + 1 + ns) → ℝ}
    (hy : ContinuousOn y S) (hρ : ∀ x ∈ S, 0 < densityOfState mix (y x)) (r : Fin d) :
    ContinuousOn (fun x ↦ consConvectiveFluxOfP mix P₀ (y x) r) S := by
  have hyc := fun c ↦ (continuous_apply c).comp_continuousOn hy
  have hv : ∀ j, ContinuousOn (fun x ↦ velocityOfState mix (y x) j) S := fun j ↦
    ((hyc (momIdx j)).div (continuousOn_densityOfState mix hy) fun x hx ↦
      (hρ x hx).ne').congr fun _ _ ↦ by simp [velocityOfState_apply]
  exact continuousOn_state_of_components
    (fun j ↦ (((hyc (momIdx r)).mul (hv j)).add (continuousOn_const (c := if r = j then P₀ else
      0))).congr fun _ _ ↦ by simp [consConvectiveFluxOfP_momIdx])
    (((hv r).mul ((hyc thermoIdx).add (continuousOn_const (c := P₀)))).congr fun _ _ ↦ by
      simp [consConvectiveFluxOfP_thermoIdx])
    (fun s ↦ ((hv r).mul (hyc (specIdx s))).congr fun _ _ ↦ by
      simp [consConvectiveFluxOfP_specIdx])

theorem continuousOn_laxFriedrichsFlux (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ)
    {waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ}
    {yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hw : ∀ f, ContinuousOn (waveSpeed f) (elem.facet f))
    (hyP : ∀ f, ContinuousOn (yPlus f) (elem.facet f))
    (hyM : ∀ f, ContinuousOn (yMinus f) (elem.facet f))
    (hρP : ∀ f, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yPlus f x))
    (hρM : ∀ f, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x))
    (f : Fin nf) (a : Fin (d + 1 + ns)) :
    ContinuousOn (fun x ↦ laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) (waveSpeed f x)
      (yPlus f x) (yMinus f x) (elem.normals f) a) (elem.facet f) := by
  let fcP := continuousOn_consConvectiveFluxOfP mix P₀ (hyP f) (hρP f)
  let fcM := continuousOn_consConvectiveFluxOfP mix P₀ (hyM f) (hρM f)
  refine (((continuousOn_const (c := (1 / 2 : ℝ))).mul (continuousOn_finsetSum Finset.univ
    fun r _ ↦ (continuousOn_const (c := elem.normals f r)).mul (((continuous_apply a
      ).comp_continuousOn (fcP r)).add ((continuous_apply a).comp_continuousOn (fcM r))))).add
    (((continuousOn_const (c := (1 / 2 : ℝ))).mul (hw f)).mul (((continuous_apply a
      ).comp_continuousOn (hyP f)).sub ((continuous_apply a).comp_continuousOn (hyM f))))).congr
    fun _ _ ↦ by simp [laxFriedrichsFlux_apply]

theorem continuous_evalField {m : ℕ} (elem : PolyhedralDGElement d nf nb nq)
    (uHat : Fin nb → Fin m → ℝ) : Continuous (elem.evalField uHat) :=
  continuous_pi_iff.mpr fun a ↦ (continuous_finsetSum Finset.univ fun k _ ↦
    (elem.contDiffBasis k).continuous.mul continuous_const).congr
    fun x ↦ (elem.evalField_apply uHat x a).symm

theorem basis_sum_eq_zero_imp (elem : PolyhedralDGElement d nf nb nq) {v : Fin nb → ℝ}
    (hv : ∀ x ∈ elem.cell, ∑ i : Fin nb, elem.basis i x * (elem.massMatrix⁻¹ *ᵥ v) i = 0) :
    v = 0 := by
  have hinv0 : elem.massMatrix⁻¹ *ᵥ v = 0 := funext ((Fintype.linearIndependent_iff.1
    elem.linearIndepOn) _ <| by ext ⟨x, hx⟩; simpa [Finset.sum_apply, Set.domRestrict_apply,
      smul_eq_mul, mul_comm] using hv x (by rwa [PolyhedralDGElement.cell_def]))
  rw [← elem.massMatrix_mulVec_inv v, hinv0, Matrix.mulVec_zero]

theorem consDGVolumeTerm_integrableOn (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hy : ContinuousOn y (closure elem.cell))
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (i : Fin nb) (a : Fin (d + 1 + ns)) :
    IntegrableOn (fun x ↦ ∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) *
      consConvectiveFluxOfP mix P₀ (y x) r a) elem.cell volume :=
  elem.integrableOn_cell_of_continuousOn (continuousOn_finsetSum Finset.univ fun r _ ↦
    (continuous_fderiv_basis elem i r).continuousOn.mul ((continuous_apply a).comp_continuousOn
      (continuousOn_consConvectiveFluxOfP mix P₀ hy hρ r)))

theorem mul_sum_facetIntegral (elem : PolyhedralDGElement d nf nb nq) (c : ℝ)
    (g : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ) :
    c * (∑ f : Fin nf, elem.facetIntegral f (g f)) =
      ∑ f : Fin nf, elem.facetIntegral f fun x ↦ c * g f x := by
  simp_rw [Finset.mul_sum, PolyhedralDGElement.facetIntegral_def, ← integral_const_mul]

theorem sum_const_mul_facetIntegral (elem : PolyhedralDGElement d nf nb nq) {p : ℕ}
    (c : Fin p → ℝ) {g : Fin p → Fin nf → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ k f, ContinuousOn (g k f) (elem.facet f)) :
    (∑ k : Fin p, c k * ∑ f : Fin nf, elem.facetIntegral f (g k f)) =
      ∑ f : Fin nf, elem.facetIntegral f fun x ↦ ∑ k : Fin p, c k * g k f x := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp_rw [PolyhedralDGElement.facetIntegral_def, ← integral_const_mul]
  exact (integral_finsetSum _ fun k _ ↦
    (elem.integrableOn_facet_of_continuousOn f (hg k f)).const_mul (c k)).symm

theorem sum_facetIntegral_eq_zero_of_sub_add_sub (elem : PolyhedralDGElement d nf nb nq)
    {a b c e : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : ∀ f, ContinuousOn (a f) (elem.facet f)) (hb : ∀ f, ContinuousOn (b f) (elem.facet f))
    (hc : ∀ f, ContinuousOn (c f) (elem.facet f)) (he : ∀ f, ContinuousOn (e f) (elem.facet f))
    (hpt : ∀ f, ∀ x ∈ elem.facet f, a f x - b f x + c f x - e f x = 0) :
    (∑ f, elem.facetIntegral f (a f)) - (∑ f, elem.facetIntegral f (b f)) +
      (∑ f, elem.facetIntegral f (c f)) - (∑ f, elem.facetIntegral f (e f)) = 0 := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have ia := elem.integrableOn_facet_of_continuousOn f (ha f)
  have ib := elem.integrableOn_facet_of_continuousOn f (hb f)
  have ic := elem.integrableOn_facet_of_continuousOn f (hc f)
  have ie := elem.integrableOn_facet_of_continuousOn f (he f)
  simp_rw [PolyhedralDGElement.facetIntegral_def]
  rw [← integral_sub ia ib, ← integral_add (ia.sub' ib) ic,
    ← integral_sub ((ia.sub' ib).fun_add ic) ie]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hpt f x hx

theorem sum_molarMass_consDGSurfaceTerm (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hnum : ∀ f a, ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f)) (i : Fin nb) :
    (∑ s : Fin ns, mix.molarMass s * consDGSurfaceTerm elem numFlux i (specIdx s)) =
      ∑ f : Fin nf, elem.facetIntegral f fun x ↦
        elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s) := by
  have h := sum_const_mul_facetIntegral elem mix.molarMass
    (g := fun s f x ↦ elem.basis i x * numFlux f x (specIdx s))
    fun s f ↦ (elem.contDiffBasis i).continuous.continuousOn.mul (hnum f (specIdx s))
  simp only [consDGSurfaceTerm_apply] at h ⊢; rw [h]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp_rw [PolyhedralDGElement.facetIntegral_def]
  exact setIntegral_congr_fun (elem.measurableSet_facet f) fun x _ ↦
    (mul_sum_mul_comm (elem.basis i x) mix.molarMass fun s ↦ numFlux f x (specIdx s)).symm

theorem laxFriedrichsFlux_constVel_mom (mix : ThermallyPerfectMixture ns) (P₀ : ℝ)
    (v₀ : Fin d → ℝ) (waveSpeed : ℝ) {yPlus yMinus : Fin (d + 1 + ns) → ℝ}
    (hρP : densityOfState mix yPlus ≠ 0) (hvP : velocityOfState mix yPlus = v₀)
    (hρM : densityOfState mix yMinus ≠ 0) (hvM : velocityOfState mix yMinus = v₀)
    (n : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) waveSpeed yPlus yMinus n (momIdx j) =
      (1 / 2 : ℝ) * (densityOfState mix yPlus + densityOfState mix yMinus) * v₀ j *
        (∑ r : Fin d, n r * v₀ r) + P₀ * n j +
        (1 / 2 : ℝ) * waveSpeed * (densityOfState mix yPlus - densityOfState mix yMinus) *
          v₀ j := by
  simp only [laxFriedrichsFlux_apply, consConvectiveFluxOfP_momIdx, congrFun hvP j,
    congrFun hvM j, (velocityOfState_const_eq hρP).mp hvP, (velocityOfState_const_eq hρM).mp hvM]
  have ht : ∀ r : Fin d, n r * (densityOfState mix yPlus * v₀ r * v₀ j +
      (if r = j then P₀ else 0) + (densityOfState mix yMinus * v₀ r * v₀ j +
      (if r = j then P₀ else 0))) = ((densityOfState mix yPlus + densityOfState mix yMinus) *
      v₀ j) * (n r * v₀ r) + if r = j then 2 * (P₀ * n r) else 0 := fun r ↦ by split_ifs <;> ring
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; ring

theorem laxFriedrichsFlux_constVel_specSum (mix : ThermallyPerfectMixture ns) (P₀ : ℝ)
    (v₀ : Fin d → ℝ) (waveSpeed : ℝ) {yPlus yMinus : Fin (d + 1 + ns) → ℝ}
    (hvP : velocityOfState mix yPlus = v₀) (hvM : velocityOfState mix yMinus = v₀)
    (n : EuclideanSpace ℝ (Fin d)) :
    (∑ s : Fin ns, mix.molarMass s *
      laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) waveSpeed yPlus yMinus n (specIdx s)) =
      (1 / 2 : ℝ) * (densityOfState mix yPlus + densityOfState mix yMinus) *
        (∑ r : Fin d, n r * v₀ r) +
        (1 / 2 : ℝ) * waveSpeed * (densityOfState mix yPlus - densityOfState mix yMinus) := by
  simp only [laxFriedrichsFlux_apply, consConvectiveFluxOfP_specIdx, congrFun hvP, congrFun hvM]
  have hsum : ∀ s : Fin ns, (∑ r : Fin d, n r * (v₀ r * yPlus (specIdx s) +
      v₀ r * yMinus (specIdx s))) = (yPlus (specIdx s) + yMinus (specIdx s)) *
      ∑ r : Fin d, n r * v₀ r := fun s ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht : ∀ s : Fin ns, mix.molarMass s * ((1 / 2 : ℝ) * ((yPlus (specIdx s) +
      yMinus (specIdx s)) * ∑ r, n r * v₀ r) + (1 / 2 : ℝ) * waveSpeed *
      (yPlus (specIdx s) - yMinus (specIdx s))) = ((1 / 2 : ℝ) * ∑ r, n r * v₀ r) *
      (mix.molarMass s * yPlus (specIdx s) + mix.molarMass s * yMinus (specIdx s)) +
      ((1 / 2 : ℝ) * waveSpeed) * (mix.molarMass s * yPlus (specIdx s) -
      mix.molarMass s * yMinus (specIdx s)) := fun _ ↦ by ring
  simp_rw [hsum, ht, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← densityOfState_apply]; ring

theorem consDGTimeDerivAt_constMom_of_vep (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ)
    {flux : EuclideanSpace ℝ (Fin d) → Fin d → Fin (d + 1 + ns) → ℝ}
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hρ : ∀ x ∈ elem.cell, densityOfState mix (y x) ≠ 0)
    (hv : ∀ x ∈ elem.cell, velocityOfState mix (y x) = v₀)
    (hve : ∀ x ∈ elem.cell, ∀ j : Fin d,
      consDGTimeDerivVel mix (y x) (consDGTimeDerivAt elem flux numFlux x) j = 0) :
    ∀ x ∈ elem.cell, ∀ j : Fin d,
      elem.evalField (consDGTimeDerivHat elem flux numFlux) x (momIdx j) =
        densityOfState mix (elem.evalField (consDGTimeDerivHat elem flux numFlux) x) *
          v₀ j := fun x hx j ↦ by
  have h1 := hve x hx j; rw [consDGTimeDerivVel_apply, hv x hx, mul_eq_zero] at h1
  have h0 := h1.resolve_left (one_div_ne_zero (hρ x hx))
  change consDGTimeDerivAt elem flux numFlux x (momIdx j) =
    densityOfState mix (consDGTimeDerivAt elem flux numFlux x) * v₀ j
  rw [densityOfState_apply]; linarith [h0]

end SharedHelpers

/-! ### Velocity-equilibrium preservation (VEP) for conservative DG -/

section VelocityEquilibriumPreservation

variable {d nf nb nq ns : ℕ}

private lemma consDGResidual_constVel_mom_sub_species (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) {v₀ : Fin d → ℝ}
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hy : ContinuousOn y (closure elem.cell))
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (y x) = v₀)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hnum : ∀ f a, ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f)) (i : Fin nb) (j : Fin d) :
    let flux := fun x ↦ consConvectiveFluxOfP mix P₀ (y x)
    consDGResidual elem flux numFlux i (momIdx j) -
        v₀ j * ∑ s : Fin ns, mix.molarMass s * consDGResidual elem flux numFlux i (specIdx s) =
      P₀ * (∑ f : Fin nf, elem.normals f j * elem.facetIntegral f (elem.basis i)) -
        (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x (momIdx j)) +
        v₀ j * (∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s)) := by
  dsimp only; let flux := fun x ↦ consConvectiveFluxOfP mix P₀ (y x)
  have hvol := consDGVolumeTerm_integrableOn elem mix P₀ hy hρ i
  have hsum : IntegrableOn (fun x ↦ v₀ j * ∑ s : Fin ns, mix.molarMass s * ∑ r : Fin d,
      fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) * flux x r (specIdx s)) elem.cell
      volume :=
    (integrable_finsetSum Finset.univ fun s _ ↦
      (hvol (specIdx s)).const_mul (mix.molarMass s)).const_mul (v₀ j)
  have hvol_mom : consDGVolumeTerm elem flux i (momIdx j) =
      v₀ j * (∑ s : Fin ns, mix.molarMass s * consDGVolumeTerm elem flux i (specIdx s)) +
        P₀ * ∫ x in elem.cell, fderiv ℝ (elem.basis i) x (EuclideanSpace.single j 1) := by
    simp_rw [consDGVolumeTerm_apply, ← integral_const_mul]
    rw [← integral_finsetSum _ fun s _ ↦ (hvol (specIdx s)).const_mul (mix.molarMass s),
      ← integral_const_mul, ← integral_add hsum ((elem.integrableOn_cell_of_continuousOn
        (continuous_fderiv_basis elem i j).continuousOn).const_mul P₀)]
    refine setIntegral_congr_fun elem.measurableSet_cell fun x hx ↦ ?_
    have hxcl := subset_closure hx; have hvx := congrFun (hv x hxcl)
    have hmomx := (velocityOfState_const_eq (hρ x hxcl).ne').mp (hv x hxcl)
    let D : Fin d → ℝ := fun r ↦ fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1)
    have hlhs : (∑ r : Fin d, D r * flux x r (momIdx j)) =
        v₀ j * (∑ r : Fin d, D r * densityOfState mix (y x) * v₀ r) + P₀ * D j := by
      have ht : ∀ r : Fin d, D r * flux x r (momIdx j) = v₀ j * (D r * densityOfState mix (y x)
          * v₀ r) + if r = j then P₀ * D r else 0 := fun r ↦ by
        simp only [flux, consConvectiveFluxOfP_momIdx, hvx j, hmomx r]; split_ifs <;> ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; simp [Finset.sum_ite_eq']
    have hrhs : (∑ s : Fin ns, mix.molarMass s * ∑ r : Fin d, D r * flux x r (specIdx s)) =
        ∑ r : Fin d, D r * densityOfState mix (y x) * v₀ r := by
      rw [sum_mul_sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [flux, consConvectiveFluxOfP_specIdx, hvx r]
      rw [← mul_sum_mul_comm (v₀ r), ← densityOfState_apply]; ring
    change (∑ r : Fin d, D r * flux x r (momIdx j)) =
      v₀ j * (∑ s : Fin ns, mix.molarMass s * ∑ r : Fin d, D r * flux x r (specIdx s)) + P₀ * D j
    rw [hlhs, hrhs]
  simp_rw [consDGResidual_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hvol_mom, elem.elem_divergence_const (elem.contDiffBasis i) j,
    sum_molarMass_consDGSurfaceTerm elem mix hnum i, consDGSurfaceTerm_apply]; ring

/-- Velocity-equilibrium preservation for conservative DG: at constant pressure `P₀` and
constant velocity `v₀` across `closure elem.cell` (with `ρ > 0`), the conservative DG
semi-discretization preserves velocity equilibrium (`∂_t v = 0` everywhere in `elem.cell`)
if and only if the numerical flux satisfies the boundary-integral cancellation condition. -/
theorem lemma1_velocityEquilibrium_conservativeDG (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hy : ContinuousOn y (closure elem.cell))
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (y x) = v₀)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hnum : ∀ f : Fin nf, ∀ a : Fin (d + 1 + ns),
      ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f)) :
    (∀ x ∈ elem.cell, ∀ j : Fin d, consDGTimeDerivVel mix (y x)
        (consDGTimeDerivAt elem (fun z ↦ consConvectiveFluxOfP mix P₀ (y z)) numFlux x) j = 0) ↔
      ∀ i : Fin nb, ∀ j : Fin d,
        P₀ * (∑ f : Fin nf, elem.normals f j * elem.facetIntegral f (elem.basis i)) -
          (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x (momIdx j)) +
          v₀ j * (∑ f : Fin nf, elem.facetIntegral f fun x ↦
            elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s)) = 0 := by
  let flux := fun z ↦ consConvectiveFluxOfP mix P₀ (y z)
  let R : Fin d → Fin nb → ℝ := fun j i ↦ consDGResidual elem flux numFlux i (momIdx j) -
    v₀ j * ∑ s : Fin ns, mix.molarMass s * consDGResidual elem flux numFlux i (specIdx s)
  have hR_eq := consDGResidual_constVel_mom_sub_species elem mix P₀ hy hρ hv hnum
  have hhat : ∀ j i, consDGTimeDerivHat elem flux numFlux i (momIdx j) - v₀ j *
      ∑ s : Fin ns, mix.molarMass s * consDGTimeDerivHat elem flux numFlux i (specIdx s) =
      (elem.massMatrix⁻¹ *ᵥ R j) i := fun j i ↦ by
    have hRv : R j = (fun k ↦ consDGResidual elem flux numFlux k (momIdx j)) - v₀ j •
        ∑ s : Fin ns, mix.molarMass s • fun k ↦ consDGResidual elem flux numFlux k (specIdx s) := by
      ext k; simp [R, Finset.sum_apply, smul_eq_mul]
    rw [hRv, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp only [consDGTimeDerivHat_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Matrix.mulVec_smul]
  have hvel : ∀ x ∈ elem.cell, ∀ j : Fin d,
      consDGTimeDerivVel mix (y x) (consDGTimeDerivAt elem flux numFlux x) j =
        (1 / densityOfState mix (y x)) *
          ∑ i : Fin nb, elem.basis i x * (elem.massMatrix⁻¹ *ᵥ R j) i := fun x hx j ↦ by
    rw [consDGTimeDerivVel_apply, congrFun (hv x (subset_closure hx)) j]; congr 1
    simp only [consDGTimeDerivAt_apply]
    rw [sum_mul_sum_comm mix.molarMass, mul_sum_mul_comm (v₀ j), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_sub, hhat j i]
  refine ⟨fun hz i j ↦ (hR_eq i j).symm.trans (congrFun (basis_sum_eq_zero_imp elem fun x hx ↦
    ((mul_eq_zero.mp (hvel x hx j ▸ hz x hx j)).resolve_left
      (one_div_ne_zero (hρ x (subset_closure hx)).ne'))) i), fun hc x hx j ↦ ?_⟩
  have hR0 : R j = 0 := funext fun i ↦ (hR_eq i j).trans (hc i j)
  rw [hvel x hx j, hR0, Matrix.mulVec_zero]; simp

/-- One-dimensional specialization of velocity-equilibrium preservation for conservative DG. -/
theorem lemma1_velocityEquilibrium_conservativeDG_1d (elem : PolyhedralDGElement 1 nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin 1 → ℝ)
    {y : EuclideanSpace ℝ (Fin 1) → Fin (1 + 1 + ns) → ℝ}
    (hy : ContinuousOn y (closure elem.cell))
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (y x) = v₀)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin 1) → Fin (1 + 1 + ns) → ℝ}
    (hnum : ∀ f : Fin nf, ∀ a : Fin (1 + 1 + ns),
      ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f)) :
    (∀ x ∈ elem.cell, consDGTimeDerivVel mix (y x)
        (consDGTimeDerivAt elem (fun z ↦ consConvectiveFluxOfP mix P₀ (y z)) numFlux x) 0 = 0) ↔
      ∀ i : Fin nb,
        P₀ * (∑ f : Fin nf, elem.normals f 0 * elem.facetIntegral f (elem.basis i)) -
          (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x (momIdx 0)) +
          v₀ 0 * (∑ f : Fin nf, elem.facetIntegral f fun x ↦
            elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s)) = 0 := by
  have h1d := lemma1_velocityEquilibrium_conservativeDG elem mix P₀ v₀ hy hρ hv hnum
  exact ⟨fun h i ↦ h1d.mp (fun x hx j ↦ by fin_cases j; exact h x hx) i 0,
    fun h x hx ↦ h1d.mpr (fun i j ↦ by fin_cases j; exact h i) x hx 0⟩

/-- Pointwise cancellation identity for the local Lax--Friedrichs flux under constant pressure
`P₀` and constant velocity `v₀`, allowing arbitrary discontinuous densities `ρ⁺, ρ⁻`. -/
theorem laxFriedrichsFlux_velocityEquilibrium_pointwise
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ) (waveSpeed : ℝ)
    {yPlus yMinus : Fin (d + 1 + ns) → ℝ}
    (hρPlus : densityOfState mix yPlus ≠ 0) (hvPlus : velocityOfState mix yPlus = v₀)
    (hρMinus : densityOfState mix yMinus ≠ 0) (hvMinus : velocityOfState mix yMinus = v₀)
    (n : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    let F := laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) waveSpeed yPlus yMinus n
    P₀ * n j - F (momIdx j) + v₀ j * ∑ s : Fin ns, mix.molarMass s * F (specIdx s) = 0 := by
  dsimp only
  rw [laxFriedrichsFlux_constVel_mom mix P₀ v₀ waveSpeed hρPlus hvPlus hρMinus hvMinus n j,
    laxFriedrichsFlux_constVel_specSum mix P₀ v₀ waveSpeed hvPlus hvMinus n]; ring

/-- The local Lax--Friedrichs numerical flux identically satisfies the conservative DG
velocity-equilibrium condition for any dimension `d`, any constant `(P₀, v₀)`, any wave speed,
and any smooth or discontinuous facet densities `ρ⁺, ρ⁻`. -/
theorem laxFriedrichsFlux_velocityEquilibriumCondition (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    {waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ}
    {yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hw : ∀ f : Fin nf, ContinuousOn (waveSpeed f) (elem.facet f))
    (hyPlus : ∀ f : Fin nf, ContinuousOn (yPlus f) (elem.facet f))
    (hyMinus : ∀ f : Fin nf, ContinuousOn (yMinus f) (elem.facet f))
    (hρPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yPlus f x))
    (hvPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yPlus f x) = v₀)
    (hρMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x))
    (hvMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yMinus f x) = v₀)
    (i : Fin nb) (j : Fin d) :
    let numFlux := fun f x ↦ laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) (waveSpeed f x)
      (yPlus f x) (yMinus f x) (elem.normals f)
    P₀ * (∑ f : Fin nf, elem.normals f j * elem.facetIntegral f (elem.basis i)) -
      (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x (momIdx j)) +
      v₀ j * (∑ f : Fin nf, elem.facetIntegral f fun x ↦
        elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s)) = 0 := by
  dsimp only
  let numFlux := fun f x ↦ laxFriedrichsFlux (consConvectiveFluxOfP mix P₀)
    (waveSpeed f x) (yPlus f x) (yMinus f x) (elem.normals f)
  have hbc : Continuous (elem.basis i) := (elem.contDiffBasis i).continuous
  have hnc := continuousOn_laxFriedrichsFlux elem mix P₀ hw hyPlus hyMinus hρPlus hρMinus
  have hzero := sum_facetIntegral_eq_zero_of_sub_add_sub elem
    (a := fun f x ↦ P₀ * (elem.normals f j * elem.basis i x))
    (b := fun f x ↦ elem.basis i x * numFlux f x (momIdx j))
    (c := fun f x ↦ v₀ j * (elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x
      (specIdx s))) (e := fun _ _ ↦ 0)
    (fun _ ↦ continuousOn_const.mul (continuousOn_const.mul hbc.continuousOn))
    (fun f ↦ hbc.continuousOn.mul (hnc f (momIdx j)))
    (fun f ↦ continuousOn_const.mul (hbc.continuousOn.mul (continuousOn_finsetSum Finset.univ
      fun s _ ↦ continuousOn_const.mul (hnc f (specIdx s))))) (fun _ ↦ continuousOn_const)
    fun f x hx ↦ by
      linear_combination elem.basis i x * laxFriedrichsFlux_velocityEquilibrium_pointwise
        mix P₀ v₀ (waveSpeed f x) (hρPlus f x hx).ne' (hvPlus f x hx)
        (hρMinus f x hx).ne' (hvMinus f x hx) (elem.normals f) j
  rw [show P₀ * (∑ f : Fin nf, elem.normals f j * elem.facetIntegral f (elem.basis i)) =
      ∑ f : Fin nf, elem.facetIntegral f fun x ↦ P₀ * (elem.normals f j * elem.basis i x) by
    rw [Finset.mul_sum]; simp_rw [PolyhedralDGElement.facetIntegral_def, ← integral_const_mul],
    mul_sum_facetIntegral]
  simpa only [PolyhedralDGElement.facetIntegral_def, integral_zero, Finset.sum_const_zero,
    sub_zero] using hzero

/-- Conservative DG with the local Lax--Friedrichs flux preserves velocity equilibrium identically
for any dimension `d`, any constant `(P₀, v₀)`, and any smooth or discontinuous facet
densities. -/
theorem conservativeDG_laxFriedrichs_preserves_velocityEquilibrium
    (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
    (P₀ : ℝ) (v₀ : Fin d → ℝ) {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hy : ContinuousOn y (closure elem.cell))
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (y x) = v₀)
    {waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ}
    {yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hw : ∀ f : Fin nf, ContinuousOn (waveSpeed f) (elem.facet f))
    (hyPlus : ∀ f : Fin nf, ContinuousOn (yPlus f) (elem.facet f))
    (hyMinus : ∀ f : Fin nf, ContinuousOn (yMinus f) (elem.facet f))
    (hρPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yPlus f x))
    (hvPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yPlus f x) = v₀)
    (hρMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x))
    (hvMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yMinus f x) = v₀) :
    let numFlux := fun f x ↦ laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) (waveSpeed f x)
      (yPlus f x) (yMinus f x) (elem.normals f)
    ∀ x ∈ elem.cell, ∀ j : Fin d, consDGTimeDerivVel mix (y x)
        (consDGTimeDerivAt elem (fun z ↦ consConvectiveFluxOfP mix P₀ (y z)) numFlux x) j = 0 :=
  (lemma1_velocityEquilibrium_conservativeDG elem mix P₀ v₀ hy hρ hv
    (continuousOn_laxFriedrichsFlux elem mix P₀ hw hyPlus hyMinus hρPlus hρMinus)).mpr
    (laxFriedrichsFlux_velocityEquilibriumCondition elem mix P₀ v₀ hw hyPlus hyMinus
      hρPlus hvPlus hρMinus hvMinus)

/-! ### Forward Euler and SSPRK fully discrete velocity-equilibrium preservation -/

private lemma evalField_constMom_add_smul (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ)
    {uHat dHat : Fin nb → Fin (d + 1 + ns) → ℝ} (τ : ℝ)
    (hu : ∀ x ∈ elem.cell, ∀ j : Fin d,
      elem.evalField uHat x (momIdx j) = densityOfState mix (elem.evalField uHat x) * v₀ j)
    (hd : ∀ x ∈ elem.cell, ∀ j : Fin d,
      elem.evalField dHat x (momIdx j) = densityOfState mix (elem.evalField dHat x) * v₀ j) :
    ∀ x ∈ elem.cell, ∀ j : Fin d, elem.evalField (uHat + τ • dHat) x (momIdx j) =
      densityOfState mix (elem.evalField (uHat + τ • dHat) x) * v₀ j := fun x hx j ↦ by
  have he : elem.evalField (uHat + τ • dHat) x =
      elem.evalField uHat x + τ • elem.evalField dHat x :=
    funext fun a ↦ by simp only [PolyhedralDGElement.evalField_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, mul_left_comm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, densityOfState_add, densityOfState_smul,
    hu x hx j, hd x hx j]; ring

private lemma evalField_constMom_sum (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ) {ι : Type*}
    (s : Finset ι) (uHat : ι → Fin nb → Fin (d + 1 + ns) → ℝ)
    (hu : ∀ k ∈ s, ∀ x ∈ elem.cell, ∀ j : Fin d, elem.evalField (uHat k) x (momIdx j) =
      densityOfState mix (elem.evalField (uHat k) x) * v₀ j) :
    ∀ x ∈ elem.cell, ∀ j : Fin d, elem.evalField (∑ k ∈ s, uHat k) x (momIdx j) =
      densityOfState mix (elem.evalField (∑ k ∈ s, uHat k) x) * v₀ j := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x _ j; simp [PolyhedralDGElement.evalField_apply, densityOfState_apply]
  | @insert k s hk ih =>
    intro x hx j; rw [Finset.sum_insert hk]
    simpa only [one_smul] using evalField_constMom_add_smul elem mix v₀ 1
      (hu k (Finset.mem_insert_self k s))
      (ih fun m hm ↦ hu m (Finset.mem_insert_of_mem hm)) x hx j

/-- One Forward Euler step from a constant-pressure, constant-velocity DG state using any
numerical flux satisfying the velocity-equilibrium condition preserves the momentum-density
invariant `(ρ v_j)^{n+1} = ρ^{n+1} v₀_j`. -/
theorem forwardEuler_preserves_constMom (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    (L : (Fin nb → Fin (d + 1 + ns) → ℝ) → (Fin nb → Fin (d + 1 + ns) → ℝ))
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) (τ : ℝ)
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (elem.evalField yHat x))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (elem.evalField yHat x) = v₀)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hnum : ∀ f : Fin nf, ∀ a : Fin (d + 1 + ns),
      ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f))
    (hcond : ∀ i : Fin nb, ∀ j : Fin d,
      P₀ * (∑ f : Fin nf, elem.normals f j * elem.facetIntegral f (elem.basis i)) -
        (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x (momIdx j)) +
        v₀ j * (∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s)) = 0)
    (hL : L yHat = consDGTimeDerivHat elem
      (fun z ↦ consConvectiveFluxOfP mix P₀ (elem.evalField yHat z)) numFlux) :
    ∀ x ∈ elem.cell, ∀ j : Fin d, elem.evalField (forwardEulerStep L τ yHat) x (momIdx j) =
      densityOfState mix (elem.evalField (forwardEulerStep L τ yHat) x) * v₀ j := by
  have hve := (lemma1_velocityEquilibrium_conservativeDG elem mix P₀ v₀
    (continuous_evalField elem yHat).continuousOn hρ hv hnum).mpr hcond
  simpa only [forwardEulerStep_apply] using evalField_constMom_add_smul elem mix v₀ τ
    (fun x hx j ↦ (velocityOfState_const_eq (hρ x (subset_closure hx)).ne').mp
      (hv x (subset_closure hx)) j)
    (hL ▸ consDGTimeDerivAt_constMom_of_vep elem mix v₀
      (fun x hx ↦ (hρ x (subset_closure hx)).ne') (fun x hx ↦ hv x (subset_closure hx)) hve)

/-- One Forward Euler step from a constant-pressure, constant-velocity DG state preserves
velocity equilibrium `v^{n+1} = v₀` whenever the updated density remains strictly positive. -/
theorem forwardEuler_preserves_velocityEquilibrium (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    (L : (Fin nb → Fin (d + 1 + ns) → ℝ) → (Fin nb → Fin (d + 1 + ns) → ℝ))
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) (τ : ℝ)
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (elem.evalField yHat x))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (elem.evalField yHat x) = v₀)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hnum : ∀ f : Fin nf, ∀ a : Fin (d + 1 + ns),
      ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f))
    (hcond : ∀ i : Fin nb, ∀ j : Fin d,
      P₀ * (∑ f : Fin nf, elem.normals f j * elem.facetIntegral f (elem.basis i)) -
        (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x (momIdx j)) +
        v₀ j * (∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s)) = 0)
    (hL : L yHat = consDGTimeDerivHat elem
      (fun z ↦ consConvectiveFluxOfP mix P₀ (elem.evalField yHat z)) numFlux)
    (hρ_next : ∀ x ∈ elem.cell,
      0 < densityOfState mix (elem.evalField (forwardEulerStep L τ yHat) x)) :
    ∀ x ∈ elem.cell, velocityOfState mix (elem.evalField (forwardEulerStep L τ yHat) x) = v₀ :=
  fun x hx ↦ (velocityOfState_const_eq (hρ_next x hx).ne').mpr
    (forwardEuler_preserves_constMom elem mix P₀ v₀ L yHat τ hρ hv hnum hcond hL x hx)

/-- Multi-stage Shu--Osher Runge--Kutta schemes preserve the linear momentum-density invariant
`(ρ v_j)^{(i)} = ρ^{(i)} v₀_j` across all stages `i ≤ s` whenever the initial state and each
stage derivative satisfy the invariant. -/
theorem shuOsherStages_preserves_constMom (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ) (α β : ℕ → ℕ → ℝ)
    (L : (Fin nb → Fin (d + 1 + ns) → ℝ) → (Fin nb → Fin (d + 1 + ns) → ℝ))
    (Δt : ℝ) (u₀ : Fin nb → Fin (d + 1 + ns) → ℝ) (s : ℕ)
    (hu₀ : ∀ x ∈ elem.cell, ∀ j : Fin d,
      elem.evalField u₀ x (momIdx j) = densityOfState mix (elem.evalField u₀ x) * v₀ j)
    (hstages : ∀ k < s, (∀ x ∈ elem.cell, ∀ j : Fin d,
        elem.evalField (shuOsherStages α β L Δt u₀ k) x (momIdx j) =
          densityOfState mix (elem.evalField (shuOsherStages α β L Δt u₀ k) x) * v₀ j) →
      ∀ x ∈ elem.cell, ∀ j : Fin d,
        elem.evalField (L (shuOsherStages α β L Δt u₀ k)) x (momIdx j) =
          densityOfState mix (elem.evalField (L (shuOsherStages α β L Δt u₀ k)) x) * v₀ j) :
    ∀ i ≤ s, ∀ x ∈ elem.cell, ∀ j : Fin d,
      elem.evalField (shuOsherStages α β L Δt u₀ i) x (momIdx j) =
        densityOfState mix (elem.evalField (shuOsherStages α β L Δt u₀ i) x) * v₀ j := by
  intro i hi; induction i using Nat.strong_induction_on with
  | ind i ih => cases i with
    | zero => simpa only [shuOsherStages_zero] using hu₀
    | succ m =>
      intro x hx j; rw [shuOsherStages_succ]
      refine evalField_constMom_sum elem mix v₀ Finset.univ _ (fun k _ ↦ ?_) x hx j
      have hk := ih k.1 k.isLt (Nat.le_of_lt (lt_of_lt_of_le k.isLt hi))
      exact evalField_constMom_add_smul elem mix v₀ (Δt * β (m + 1) k) (fun z hz r ↦ by
        simpa only [zero_add] using evalField_constMom_add_smul elem mix v₀ (α (m + 1) k)
          (uHat := 0) (fun _ _ _ ↦ by
            simp [PolyhedralDGElement.evalField_apply, densityOfState_apply]) hk z hz r)
        (hstages k.1 (lt_of_lt_of_le k.isLt hi) hk)

/-- The optimal 3-stage, 3rd-order Shu--Osher SSPRK scheme combined with conservative DG and the
local Lax--Friedrichs flux preserves velocity equilibrium across all stages `i ≤ 3` whenever
densities stay positive and intermediate stages remain at spatially constant pressures `P_k`. -/
theorem shuOsherRK3_preserves_velocityEquilibrium (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ)
    (pressFn : (Fin nb → Fin (d + 1 + ns) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (waveSpeed : (Fin nb → Fin (d + 1 + ns) → ℝ) → Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    (yMinus : (Fin nb → Fin (d + 1 + ns) → ℝ) → Fin nf → EuclideanSpace ℝ (Fin d) →
      Fin (d + 1 + ns) → ℝ) (Δt : ℝ) (u₀ : Fin nb → Fin (d + 1 + ns) → ℝ)
    (L : (Fin nb → Fin (d + 1 + ns) → ℝ) → (Fin nb → Fin (d + 1 + ns) → ℝ))
    (hL_def : ∀ uHat : Fin nb → Fin (d + 1 + ns) → ℝ, L uHat = consDGTimeDerivHat elem
      (fun x ↦ consConvectiveFluxOfP mix (pressFn uHat x) (elem.evalField uHat x))
      (fun f x ↦ laxFriedrichsFlux (consConvectiveFluxOfP mix (pressFn uHat x))
        (waveSpeed uHat f x) (elem.evalField uHat x) (yMinus uHat f x) (elem.normals f)))
    (hu₀ : ∀ x ∈ closure elem.cell, velocityOfState mix (elem.evalField u₀ x) = v₀)
    (hρ_pos : ∀ i ≤ 3, ∀ x ∈ closure elem.cell, 0 < densityOfState mix
      (elem.evalField (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) x))
    (hstage_press : ∀ k < 3, ∃ P_k : ℝ, ∀ x ∈ closure elem.cell,
      pressFn (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k) x = P_k)
    (hstage_ext : ∀ k < 3, ∀ f : Fin nf,
      ContinuousOn (waveSpeed (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k) f)
        (elem.facet f) ∧
      ContinuousOn (yMinus (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k) f)
        (elem.facet f) ∧
      (∀ x ∈ elem.facet f, 0 < densityOfState mix
        (yMinus (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k) f x)) ∧
      (∀ x ∈ elem.facet f, velocityOfState mix
        (yMinus (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k) f x) = v₀)) :
    ∀ i ≤ 3, ∀ x ∈ elem.cell, velocityOfState mix
      (elem.evalField (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) x) = v₀ := by
  let u := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀
  have hmom_u0 : ∀ x ∈ elem.cell, ∀ j : Fin d,
      elem.evalField u₀ x (momIdx j) = densityOfState mix (elem.evalField u₀ x) * v₀ j :=
    fun x hx j ↦ (velocityOfState_const_eq (by simpa [shuOsherStages_zero] using
      (hρ_pos 0 (by omega) x (subset_closure hx)).ne')).mp (hu₀ x (subset_closure hx)) j
  have hstages : ∀ k < 3, (∀ x ∈ elem.cell, ∀ j : Fin d, elem.evalField (u k) x (momIdx j) =
        densityOfState mix (elem.evalField (u k) x) * v₀ j) →
      ∀ x ∈ elem.cell, ∀ j : Fin d, elem.evalField (L (u k)) x (momIdx j) =
        densityOfState mix (elem.evalField (L (u k)) x) * v₀ j := by
    intro k hk hkmom; obtain ⟨P_k, hPk⟩ := hstage_press k hk
    have hvel_cl : ∀ x ∈ closure elem.cell,
        velocityOfState mix (elem.evalField (u k) x) = v₀ := fun x hx ↦ by
      ext j; have hc := continuous_evalField elem (u k)
      have hmem : closure elem.cell ⊆ (fun z ↦ elem.evalField (u k) z (momIdx j) -
          densityOfState mix (elem.evalField (u k) z) * v₀ j) ⁻¹' {0} :=
        closure_minimal (fun z hz ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]; linarith [hkmom z hz j])
          (isClosed_singleton.preimage (((continuous_apply (momIdx j)).comp hc).sub
            ((continuousOn_univ.mp (continuousOn_densityOfState mix hc.continuousOn)).mul
              continuous_const)))
      rw [velocityOfState_apply, sub_eq_zero.mp (Set.mem_preimage.mp (hmem hx)),
        mul_div_cancel_left₀ _ (hρ_pos k hk.le x hx).ne']
    let numFlux := fun f x ↦ laxFriedrichsFlux (consConvectiveFluxOfP mix P_k)
      (waveSpeed (u k) f x) (elem.evalField (u k) x) (yMinus (u k) f x) (elem.normals f)
    have hve := conservativeDG_laxFriedrichs_preserves_velocityEquilibrium elem mix P_k v₀
      (continuous_evalField elem (u k)).continuousOn (hρ_pos k hk.le) hvel_cl
      (fun f ↦ (hstage_ext k hk f).1)
      (fun f ↦ (continuous_evalField elem (u k)).continuousOn.mono (elem.facet_subset_closure f))
      (fun f ↦ (hstage_ext k hk f).2.1)
      (fun f x hx ↦ hρ_pos k hk.le x (elem.facet_subset_closure f hx))
      (fun f x hx ↦ hvel_cl x (elem.facet_subset_closure f hx))
      (fun f ↦ (hstage_ext k hk f).2.2.1) (fun f ↦ (hstage_ext k hk f).2.2.2)
    rw [hL_def (u k), consDGTimeDerivHat_congr elem
      (flux₂ := fun x ↦ consConvectiveFluxOfP mix P_k (elem.evalField (u k) x))
      (numFlux₂ := numFlux) (fun x hx ↦ by rw [hPk x (subset_closure hx)])
      (fun f x hx ↦ by dsimp only [numFlux]; rw [hPk x (elem.facet_subset_closure f hx)])]
    exact consDGTimeDerivAt_constMom_of_vep elem mix v₀
      (fun x hx ↦ (hρ_pos k hk.le x (subset_closure hx)).ne')
      (fun x hx ↦ hvel_cl x (subset_closure hx)) hve
  have hall := shuOsherStages_preserves_constMom elem mix v₀
    shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 hmom_u0 hstages
  exact fun i hi x hx ↦ (velocityOfState_const_eq
    (hρ_pos i hi x (subset_closure hx)).ne').mpr (hall i hi x hx)

end VelocityEquilibriumPreservation

end Papers.arxiv_2501_12532
