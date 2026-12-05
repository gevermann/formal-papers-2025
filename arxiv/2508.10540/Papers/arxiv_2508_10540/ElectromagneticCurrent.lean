module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.TensorFieldCurrents
public import Papers.arxiv_2508_10540.VariationalJet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2508_10540.VariationalCalculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Section 5 (Part II): Maxwell Electromagnetic Energy-Momentum Tensor

Formalization of the Maxwell electromagnetic energy-momentum tensor derivation in General
Relativity (`m = 1`, `n = 1`) from Section 5 (`main.tex:320-333`, `\eqref{322}`–`\eqref{331}`)
of Nuno Barros e Sá, *"Improper currents in theories with local invariance"* (`arXiv:2508.10540v1`),
verified under standard Lean axioms.

* `minkowskiEta`, `minkowskiMatrix`, `minkowskiBilinear`, `minkowskiMetricField`,
  `christoffelFirstKind_minkowski`, `christoffelSecondKind_minkowski`: flat Minkowski geometry.
* `emFieldStrength`, `emFieldStrengthUp`, `emFieldStrengthSq`, `maxwellLagrangianJet`,
  `lagrangianJetPartial_maxwellLagrangianJet`, `eulerLagrangeExpr_maxwellLagrangianJet`:
  electromagnetic field strength and Euler–Lagrange equations on `JetFiber D D 1`.
* `curvedMaxwellDensity`, `hasDerivAt_curvedMaxwellDensity`, `maxwellMetricCurrent`,
  `maxwellMetricCurrent_eq`: curved-metric variation via `Matrix.hasDerivAt_det_one_add_smul` and
  matrix-inverse differentiation yielding `\mathcal{J}_ν^μ = (1/4) F^2 δ_ν^μ - F^{μχ} F_{νχ}`.
* `maxwellCanonicalCurrent`, `maxwellCanonicalCurrent_eq`, `maxwellSuperpotential`,
  `spacetimeDiv_maxwellSuperpotential_eq_zero`, `maxwell_canonical_eq_metric_decomposition`,
  `maxwell_onShellCurrent_eq_tensorOnShellCurrent_covector`, and on-shell conservation laws, plus
  explicit smooth `D = 4` dipole and on-shell plane-wave witnesses.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open Topology Filter
open scoped ContDiff

/-! ### 1. Minkowski Metric, Matrix Inverse, and Christoffel Vanishing -/

/-- Minkowski metric components `η_{μν} = diag(+1, -1, …, -1)` on `D`-dimensional spacetime. -/
def minkowskiEta {D : ℕ} (μ ν : Fin D) : ℝ :=
  if μ = ν then (if μ.1 = 0 then 1 else -1) else 0

/-- Pointwise evaluation equation for `minkowskiEta`. -/
theorem minkowskiEta_apply {D : ℕ} (μ ν : Fin D) :
    minkowskiEta μ ν = if μ = ν then (if μ.1 = 0 then 1 else -1) else 0 := rfl

/-- Symmetry of the Minkowski metric components `η_{μν} = η_{νμ}`. -/
theorem minkowskiEta_symm {D : ℕ} (μ ν : Fin D) : minkowskiEta μ ν = minkowskiEta ν μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · simp [minkowskiEta, h, Ne.symm h]

/-- Squaring contraction of the Minkowski metric yields the Kronecker delta `δ_μ^ν`. -/
theorem minkowskiEta_mul_self_sum {D : ℕ} (μ ν : Fin D) :
    ∑ κ : Fin D, minkowskiEta μ κ * minkowskiEta κ ν = if μ = ν then 1 else 0 := by
  rw [Finset.sum_eq_single μ]
  · by_cases h : μ = ν
    · subst h; by_cases h0 : μ.1 = 0 <;> simp [minkowskiEta, h0]
    · simp [minkowskiEta, h]
  · intro κ _ hκ; simp [minkowskiEta, hκ.symm]
  · intro h; exact absurd (Finset.mem_univ μ) h

/-- Minkowski metric as a `D × D` real matrix. -/
def minkowskiMatrix (D : ℕ) : Matrix (Fin D) (Fin D) ℝ := Matrix.of (minkowskiEta (D := D))

/-- Entrywise evaluation of `minkowskiMatrix`. -/
@[simp]
theorem minkowskiMatrix_apply (D : ℕ) (μ ν : Fin D) :
    minkowskiMatrix D μ ν = minkowskiEta μ ν := rfl

/-- `minkowskiMatrix D` is an involution (`η * η = 1`). -/
theorem minkowskiMatrix_mul_self (D : ℕ) : minkowskiMatrix D * minkowskiMatrix D = 1 := by
  ext μ ν; simpa [Matrix.mul_apply, Matrix.one_apply] using minkowskiEta_mul_self_sum μ ν

/-- `minkowskiMatrix D` is a unit in `Matrix (Fin D) (Fin D) ℝ`. -/
theorem isUnit_minkowskiMatrix (D : ℕ) : IsUnit (minkowskiMatrix D) :=
  ⟨⟨minkowskiMatrix D, minkowskiMatrix D, minkowskiMatrix_mul_self D,
    minkowskiMatrix_mul_self D⟩, rfl⟩

/-- `minkowskiMatrix D` equals its own matrix inverse (`η⁻¹ = η`). -/
@[simp]
theorem minkowskiMatrix_inv (D : ℕ) : (minkowskiMatrix D)⁻¹ = minkowskiMatrix D :=
  Matrix.inv_eq_right_inv (minkowskiMatrix_mul_self D)

/-- The Minkowski metric matrix has unit absolute determinant (`|det η| = 1`). -/
theorem abs_det_minkowskiMatrix (D : ℕ) : |Matrix.det (minkowskiMatrix D)| = 1 := by
  have hsq : |Matrix.det (minkowskiMatrix D)| * |Matrix.det (minkowskiMatrix D)| = 1 := by
    rw [← abs_mul, ← Matrix.det_mul, minkowskiMatrix_mul_self, Matrix.det_one, abs_one]
  nlinarith [abs_nonneg (Matrix.det (minkowskiMatrix D))]

/-- Minkowski bilinear form on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def minkowskiBilinear (D : ℕ) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ ∑ μ : Fin D, (if μ.1 = 0 then (1 : ℝ) else -1) * u μ * v μ
          map_add' := fun v w ↦ by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun μ _ ↦ by ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.add_apply, add_apply, add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.smul_apply, smul_eq_mul, smul_apply, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ ↦ by ring }

/-- Evaluation of `minkowskiBilinear` in standard coordinates. -/
theorem minkowskiBilinear_apply (D : ℕ) (u v : EuclideanSpace ℝ (Fin D)) :
    minkowskiBilinear D u v = ∑ μ : Fin D, (if μ.1 = 0 then (1 : ℝ) else -1) * u μ * v μ := rfl

/-- Constant Minkowski metric field on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def minkowskiMetricField (D : ℕ) :
    EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ :=
  fun _ ↦ minkowskiBilinear D

/-- Coordinate components of `minkowskiMetricField` recover `minkowskiEta`. -/
theorem minkowskiMetricField_comp (D : ℕ) (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    minkowskiMetricField D x (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) =
      minkowskiEta μ ν := by
  change minkowskiBilinear D (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) = _
  rw [minkowskiBilinear_apply, Finset.sum_eq_single μ]
  · simp [minkowskiEta, PiLp.single_apply]
  · intro κ _ hκ; simp [PiLp.single_apply, hκ.symm]
  · intro h; exact absurd (Finset.mem_univ μ) h

/-- `minkowskiBilinear D` is symmetric. -/
theorem isSymm_minkowskiBilinear (D : ℕ) : (minkowskiBilinear D).toBilinForm.IsSymm := by
  rw [ContinuousLinearMap.isSymm_toBilinForm_iff]
  intro u v; simp only [minkowskiBilinear_apply]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- `minkowskiBilinear D` is nondegenerate. -/
theorem nondegenerate_minkowskiBilinear (D : ℕ) :
    (minkowskiBilinear D).toBilinForm.Nondegenerate := by
  rw [ContinuousLinearMap.nondegenerate_toBilinForm_iff_injective]
  intro u₁ u₂ h
  have hu : minkowskiBilinear D (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
  ext μ
  have hμ := congrArg (fun f : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ ↦
    f (EuclideanSpace.single μ 1)) hu
  rw [zero_apply, minkowskiBilinear_apply, Finset.sum_eq_single μ] at hμ
  · simp only [PiLp.single_apply, ↓reduceIte, mul_one, PiLp.sub_apply] at hμ
    by_cases h0 : μ.1 = 0 <;> simp [h0] at hμ <;> linarith
  · intro κ _ hκ; simp [hκ.symm]
  · intro hmem; exact absurd (Finset.mem_univ μ) hmem

/-- Christoffel symbols of the first kind vanish identically for the flat Minkowski metric. -/
theorem christoffelFirstKind_minkowski (D : ℕ) (x u v : EuclideanSpace ℝ (Fin D)) :
    TauCeti.Manifold.christoffelFirstKind (minkowskiMetricField D) x u v = 0 := by
  ext w
  have hconst : minkowskiMetricField D = fun _ ↦ minkowskiBilinear D := rfl
  simp [TauCeti.Manifold.christoffelFirstKind_apply, hconst]

/-- Christoffel symbols of the second kind vanish identically for the flat Minkowski metric. -/
theorem christoffelSecondKind_minkowski (D : ℕ) (x u v : EuclideanSpace ℝ (Fin D)) :
    TauCeti.Manifold.christoffelSecondKind (minkowskiMetricField D) x u v = 0 := by
  rw [TauCeti.Manifold.christoffelSecondKind_apply, christoffelFirstKind_minkowski, map_zero]

/-! ### 2. Field Strength Tensor, Maxwell Lagrangian on `JetFiber`, and Euler–Lagrange Equations -/

/-- Electromagnetic field strength tensor `F_{μν} = ∂_μ A_ν - ∂_ν A_μ`. -/
noncomputable def emFieldStrength {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  partialDeriv μ (A ν) x - partialDeriv ν (A μ) x

/-- Function-level unfolding equation for `emFieldStrength`. -/
theorem emFieldStrength_def {D : ℕ} (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ ν : Fin D) :
    emFieldStrength A μ ν = fun x ↦ partialDeriv μ (A ν) x - partialDeriv ν (A μ) x := rfl

/-- Pointwise evaluation equation for `emFieldStrength`. -/
theorem emFieldStrength_apply {D : ℕ} (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    emFieldStrength A μ ν x = partialDeriv μ (A ν) x - partialDeriv ν (A μ) x := rfl

/-- Antisymmetry `F_{μν} = -F_{νμ}` of the electromagnetic field strength tensor. -/
theorem emFieldStrength_antisymm {D : ℕ} (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    emFieldStrength A μ ν x = -emFieldStrength A ν μ x := by
  simp only [emFieldStrength_apply]; ring

/-- Diagonal components `F_{μμ}` vanish identically. -/
@[simp]
theorem emFieldStrength_diag {D : ℕ} (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : emFieldStrength A μ μ x = 0 := by
  simp [emFieldStrength_apply]

/-- Smoothness of `emFieldStrength` for smooth 4-potentials `A`. -/
theorem contDiff_top_emFieldStrength {D : ℕ} {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hA : ∀ α, ContDiff ℝ ∞ (A α)) (μ ν : Fin D) : ContDiff ℝ ∞ (emFieldStrength A μ ν) :=
  (contDiff_top_partialDeriv μ (hA ν)).sub (contDiff_top_partialDeriv ν (hA μ))

/-- Raised-index electromagnetic field strength `F^{μν} = ∑_{α,β} η^{μα} η^{νβ} F_{αβ}`. -/
noncomputable def emFieldStrengthUp {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ α : Fin D, ∑ β : Fin D, minkowskiEta μ α * minkowskiEta ν β * emFieldStrength A α β x

/-- Pointwise evaluation equation for `emFieldStrengthUp`. -/
theorem emFieldStrengthUp_apply {D : ℕ} (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    emFieldStrengthUp A μ ν x =
      ∑ α : Fin D, ∑ β : Fin D, minkowskiEta μ α * minkowskiEta ν β * emFieldStrength A α β x :=
  rfl

/-- Diagonal simplification `F^{μν} = η_{μμ} η_{νν} F_{μν}`. -/
theorem emFieldStrengthUp_eq {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    emFieldStrengthUp A μ ν x =
      minkowskiEta μ μ * minkowskiEta ν ν * emFieldStrength A μ ν x := by
  rw [emFieldStrengthUp_apply,
    Finset.sum_eq_single μ
      (fun α _ hα ↦ Finset.sum_eq_zero fun β _ ↦ by simp [minkowskiEta, hα.symm])
      (fun h ↦ absurd (Finset.mem_univ μ) h),
    Finset.sum_eq_single ν (fun β _ hβ ↦ by simp [minkowskiEta, hβ.symm])
      (fun h ↦ absurd (Finset.mem_univ ν) h)]

/-- Antisymmetry `F^{μν} = -F^{νμ}` of the raised-index field strength tensor. -/
theorem emFieldStrengthUp_antisymm {D : ℕ} (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    emFieldStrengthUp A μ ν x = -emFieldStrengthUp A ν μ x := by
  rw [emFieldStrengthUp_eq, emFieldStrengthUp_eq, emFieldStrength_antisymm A μ ν x]; ring

/-- Smoothness of `emFieldStrengthUp` for smooth 4-potentials `A`. -/
theorem contDiff_top_emFieldStrengthUp {D : ℕ} {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hA : ∀ α, ContDiff ℝ ∞ (A α)) (μ ν : Fin D) : ContDiff ℝ ∞ (emFieldStrengthUp A μ ν) :=
  ContDiff.sum fun α _ ↦ ContDiff.sum fun β _ ↦
    contDiff_const.mul (contDiff_top_emFieldStrength hA α β)

/-- Maxwell invariant `F^2 = ∑_{α,β,γ,δ} η^{αγ} η^{βδ} F_{αβ} F_{γδ}`. -/
noncomputable def emFieldStrengthSq {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
    minkowskiEta α γ * minkowskiEta β δ * emFieldStrength A α β x * emFieldStrength A γ δ x

/-- Pointwise evaluation equation for `emFieldStrengthSq`. -/
theorem emFieldStrengthSq_apply {D : ℕ} (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    emFieldStrengthSq A x =
      ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
        minkowskiEta α γ * minkowskiEta β δ * emFieldStrength A α β x *
          emFieldStrength A γ δ x := rfl

/-- Contraction identity `F^2 = ∑_{α,β} F_{αβ} F^{αβ}`. -/
theorem emFieldStrengthSq_eq_sum_mul_up {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    emFieldStrengthSq A x =
      ∑ α : Fin D, ∑ β : Fin D, emFieldStrength A α β x * emFieldStrengthUp A α β x := by
  simp only [emFieldStrengthSq_apply, emFieldStrengthUp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
  ring

/-- Diagonal contraction form `F^2 = ∑_{α,β} η_{αα} η_{ββ} F_{αβ}^2`. -/
theorem emFieldStrengthSq_eq_sum_diag {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    emFieldStrengthSq A x =
      ∑ α : Fin D, ∑ β : Fin D,
        minkowskiEta α α * minkowskiEta β β *
          (emFieldStrength A α β x * emFieldStrength A α β x) := by
  rw [emFieldStrengthSq_eq_sum_mul_up]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [emFieldStrengthUp_eq]; ring

/-- Smoothness of `emFieldStrengthSq` for smooth 4-potentials `A`. -/
theorem contDiff_top_emFieldStrengthSq {D : ℕ} {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hA : ∀ α, ContDiff ℝ ∞ (A α)) : ContDiff ℝ ∞ (emFieldStrengthSq A) :=
  ContDiff.sum fun α _ ↦ ContDiff.sum fun β _ ↦ ContDiff.sum fun γ _ ↦
    ContDiff.sum fun δ _ ↦
      (contDiff_const.mul (contDiff_top_emFieldStrength hA α β)).mul
        (contDiff_top_emFieldStrength hA γ δ)

/-- Field strength tensor `j_{β, α} - j_{α, β}` on the order-1 jet fiber `JetFiber D D 1`. -/
def jetFieldStrength {D : ℕ} (j : JetFiber D D 1) (α β : Fin D) : ℝ :=
  j β 1 (fun _ ↦ α) - j α 1 (fun _ ↦ β)

/-- `jetFieldStrength` is antisymmetric on all elements of `JetFiber D D 1`. -/
theorem jetFieldStrength_antisymm {D : ℕ} (j : JetFiber D D 1) (α β : Fin D) :
    jetFieldStrength j α β = -jetFieldStrength j β α := by
  simp only [jetFieldStrength]; ring

/-- Continuous linear functional evaluating `jetFieldStrength · α β` on `JetFiber D D 1`. -/
noncomputable def jetFieldStrengthCLM (D : ℕ) (α β : Fin D) : JetFiber D D 1 →L[ℝ] ℝ :=
  let coord : Fin D → Fin D → JetFiber D D 1 →L[ℝ] ℝ := fun I μ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 → Fin D ↦ ℝ) (fun _ ↦ μ)).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun k : Fin 2 ↦ (Fin k → Fin D) → ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin D ↦ (k : Fin 2) → (Fin k → Fin D) → ℝ) I))
  coord β α - coord α β

/-- `jetFieldStrengthCLM` agrees pointwise with `jetFieldStrength`. -/
@[simp]
theorem jetFieldStrengthCLM_apply (D : ℕ) (α β : Fin D) (j : JetFiber D D 1) :
    jetFieldStrengthCLM D α β j = jetFieldStrength j α β := rfl

/-- Minkowski Maxwell Lagrangian `L_m = -(1/4) F_{αβ} F^{αβ}` on `JetFiber D D 1`. -/
noncomputable def maxwellLagrangianJet {D : ℕ} (j : JetFiber D D 1) : ℝ :=
  -(1 / 4 : ℝ) * ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
    minkowskiEta α γ * minkowskiEta β δ * jetFieldStrength j α β * jetFieldStrength j γ δ

/-- Pointwise evaluation equation for `maxwellLagrangianJet`. -/
theorem maxwellLagrangianJet_apply {D : ℕ} (j : JetFiber D D 1) :
    maxwellLagrangianJet j =
      -(1 / 4 : ℝ) * ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
        minkowskiEta α γ * minkowskiEta β δ * jetFieldStrength j α β * jetFieldStrength j γ δ :=
  rfl

/-- `maxwellLagrangianJet` is `C^∞` on `JetFiber D D 1`. -/
theorem contDiff_top_maxwellLagrangianJet (D : ℕ) :
    ContDiff ℝ ∞ (maxwellLagrangianJet (D := D)) := by
  have heq : (maxwellLagrangianJet (D := D)) = fun j ↦
      -(1 / 4 : ℝ) * ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
        minkowskiEta α γ * minkowskiEta β δ *
          jetFieldStrengthCLM D α β j * jetFieldStrengthCLM D γ δ j := by
    ext j; rfl
  rw [heq]
  exact contDiff_const.mul <| ContDiff.sum fun α _ ↦ ContDiff.sum fun β _ ↦
    ContDiff.sum fun γ _ ↦ ContDiff.sum fun δ _ ↦
      (contDiff_const.mul (jetFieldStrengthCLM D α β).contDiff).mul
        (jetFieldStrengthCLM D γ δ).contDiff

/-- Along the 1-jet prolongation of `A`, `maxwellLagrangianJet` evaluates to `-(1/4) F^2`. -/
theorem maxwellLagrangianJet_comp_jetProlongation {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    maxwellLagrangianJet (jetProlongation A x) = -(1 / 4 : ℝ) * emFieldStrengthSq A x := by
  simp only [maxwellLagrangianJet_apply, emFieldStrengthSq_apply]
  congr 1

private noncomputable def etaForm {D : ℕ} (F G : Fin D → Fin D → ℝ) : ℝ :=
  ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ d : Fin D,
    minkowskiEta a c * minkowskiEta b d * F a b * G c d

private theorem etaForm_symm {D : ℕ} (F G : Fin D → Fin D → ℝ) :
    etaForm F G = etaForm G F := by
  let e : ((Fin D × Fin D) × (Fin D × Fin D)) ≃ ((Fin D × Fin D) × (Fin D × Fin D)) :=
    Equiv.prodComm _ _
  have heq :
      (∑ x : (Fin D × Fin D) × (Fin D × Fin D),
        minkowskiEta x.1.1 x.2.1 * minkowskiEta x.1.2 x.2.2 * F x.1.1 x.1.2 * G x.2.1 x.2.2) =
      ∑ x : (Fin D × Fin D) × (Fin D × Fin D),
        minkowskiEta x.1.1 x.2.1 * minkowskiEta x.1.2 x.2.2 * G x.1.1 x.1.2 * F x.2.1 x.2.2 := by
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    dsimp [e]; rw [minkowskiEta_symm x.1.1 x.2.1, minkowskiEta_symm x.1.2 x.2.2]; ring
  simpa only [etaForm, Fintype.sum_prod_type] using heq

private theorem etaForm_sub_left {D : ℕ} (F₁ F₂ G : Fin D → Fin D → ℝ) :
    etaForm (fun a b ↦ F₁ a b - F₂ a b) G = etaForm F₁ G - etaForm F₂ G := by
  simp only [etaForm, mul_sub, sub_mul, Finset.sum_sub_distrib]

private theorem etaForm_single_left {D : ℕ} (p q : Fin D) (G : Fin D → Fin D → ℝ) :
    etaForm (fun a b ↦ if b = q then if a = p then 1 else 0 else 0) G =
      ∑ c : Fin D, ∑ d : Fin D, minkowskiEta p c * minkowskiEta q d * G c d := by
  simp only [etaForm]
  rw [Finset.sum_eq_single p
    (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
    (fun h ↦ absurd (Finset.mem_univ p) h)]
  rw [Finset.sum_eq_single q (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ q) h)]
  simp

private theorem etaForm_add_smul {D : ℕ} (F G : Fin D → Fin D → ℝ) (t : ℝ) :
    etaForm (fun a b ↦ F a b + t * G a b) (fun a b ↦ F a b + t * G a b) =
      etaForm F F + 2 * t * etaForm G F + t ^ 2 * etaForm G G := by
  have hterm : ∀ a b c d : Fin D,
      minkowskiEta a c * minkowskiEta b d * (F a b + t * G a b) * (F c d + t * G c d) =
      minkowskiEta a c * minkowskiEta b d * F a b * F c d +
        t * (minkowskiEta a c * minkowskiEta b d * F a b * G c d) +
        t * (minkowskiEta a c * minkowskiEta b d * G a b * F c d) +
        t ^ 2 * (minkowskiEta a c * minkowskiEta b d * G a b * G c d) := fun _ _ _ _ ↦ by ring
  have hsym : (∑ x : Fin D, ∑ x_1 : Fin D, ∑ x_2 : Fin D, ∑ x_3 : Fin D,
      minkowskiEta x x_2 * minkowskiEta x_1 x_3 * F x x_1 * G x_2 x_3) =
      ∑ x : Fin D, ∑ x_1 : Fin D, ∑ x_2 : Fin D, ∑ x_3 : Fin D,
        minkowskiEta x x_2 * minkowskiEta x_1 x_3 * G x x_1 * F x_2 x_3 := etaForm_symm F G
  simp only [etaForm, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsym]; ring

private theorem fderiv_maxwellLagrangianJet_apply {D : ℕ} (j v : JetFiber D D 1) :
    fderiv ℝ (maxwellLagrangianJet (D := D)) j v =
      -(1 / 2 : ℝ) * etaForm (jetFieldStrength v) (jetFieldStrength j) := by
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ maxwellLagrangianJet (j + t • v))
      (fderiv ℝ (maxwellLagrangianJet (D := D)) j v) 0 := by
    have hs := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add j
    rw [one_smul] at hs
    have hfd := ((contDiff_top_maxwellLagrangianJet D).differentiable (by simp) j).hasFDerivAt
    exact (by simpa using hfd : HasFDerivAt (maxwellLagrangianJet (D := D))
      (fderiv ℝ (maxwellLagrangianJet (D := D)) j) (j + (0 : ℝ) • v)).comp_hasDerivAt 0 hs
  have hline : (fun t : ℝ ↦ maxwellLagrangianJet (j + t • v)) = fun t ↦
      -(1 / 4 : ℝ) * (etaForm (jetFieldStrength j) (jetFieldStrength j) +
        2 * t * etaForm (jetFieldStrength v) (jetFieldStrength j) +
        t ^ 2 * etaForm (jetFieldStrength v) (jetFieldStrength v)) := by
    ext t; rw [maxwellLagrangianJet_apply, ← etaForm_add_smul]; congr 1
    simp only [etaForm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hjv : ∀ p q, jetFieldStrength (j + t • v) p q =
        jetFieldStrength j p q + t * jetFieldStrength v p q := fun p q ↦ by
      simp only [jetFieldStrength, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hjv a b, hjv c d]
  have hlin : HasDerivAt (fun t : ℝ ↦ etaForm (jetFieldStrength j) (jetFieldStrength j) +
      2 * t * etaForm (jetFieldStrength v) (jetFieldStrength j))
      (2 * etaForm (jetFieldStrength v) (jetFieldStrength j)) 0 := by
    simpa [mul_comm, mul_assoc] using (((hasDerivAt_id (0 : ℝ)).mul_const
      (2 * etaForm (jetFieldStrength v) (jetFieldStrength j))).const_add
      (etaForm (jetFieldStrength j) (jetFieldStrength j)))
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 * etaForm (jetFieldStrength v) (jetFieldStrength v))
      0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (etaForm (jetFieldStrength v) (jetFieldStrength v))
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ maxwellLagrangianJet (j + t • v))
      (-(1 / 2 : ℝ) * etaForm (jetFieldStrength v) (jetFieldStrength j)) 0 := by
    rw [hline]; exact ((hlin.add hsq).const_mul (-(1 / 4 : ℝ))).congr_deriv (by ring)
  exact hderiv1.unique hderiv2

private theorem jetUnit_apply_one_neq {D : ℕ} (χ : Fin D) (α : Fin ((0 : Fin 2) : ℕ) → Fin D)
    (a b : Fin D) : jetUnit χ 0 α a 1 (fun _ ↦ b) = 0 := by
  have h : jetUnit χ 0 α a 1 (fun _ ↦ b) = if a = χ then (0 : ℝ) else 0 := rfl
  rw [h]; simp

private theorem jetUnit_one_apply {D : ℕ} (χ μ a b : Fin D) :
    jetUnit (D := D) (N := D) (n := 1) χ 1 (fun _ ↦ μ) a 1 (fun _ ↦ b) =
      if a = χ then if b = μ then 1 else 0 else 0 := by
  have h : jetUnit (D := D) (N := D) (n := 1) χ 1 (fun _ ↦ μ) a 1 (fun _ ↦ b) =
      if a = χ then if (fun _ : Fin ((1 : Fin 2) : ℕ) ↦ b) = fun _ ↦ μ then 1 else 0
      else 0 := rfl
  rw [h]
  by_cases ha : a = χ
  · by_cases hb : b = μ
    · subst hb; simp [ha]
    · simp only [ha, hb, ↓reduceIte]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (congrFun h ⟨0, by decide⟩) hb
  · simp [ha]

private theorem fderiv_maxwellLagrangianJet_jetUnit_zero {D : ℕ} (j : JetFiber D D 1)
    (χ : Fin D) (α : Fin ((0 : Fin 2) : ℕ) → Fin D) :
    fderiv ℝ (maxwellLagrangianJet (D := D)) j (jetUnit χ 0 α) = 0 := by
  rw [fderiv_maxwellLagrangianJet_apply]
  have hv0 : jetFieldStrength (jetUnit χ 0 α) = 0 := by
    ext a b; simp only [jetFieldStrength, jetUnit_apply_one_neq, sub_zero]; rfl
  simp [hv0, etaForm]

private theorem fderiv_maxwellLagrangianJet_jetUnit_one {D : ℕ} (j : JetFiber D D 1)
    (χ : Fin D) (α : Fin ((1 : Fin 2) : ℕ) → Fin D) :
    fderiv ℝ (maxwellLagrangianJet (D := D)) j (jetUnit χ 1 α) =
      -(∑ γ : Fin D, ∑ δ : Fin D,
        minkowskiEta (α ⟨0, by decide⟩) γ * minkowskiEta χ δ * jetFieldStrength j γ δ) := by
  rw [fderiv_maxwellLagrangianJet_apply]
  let μ : Fin D := α ⟨0, by decide⟩
  have hα : α = fun _ ↦ μ := funext fun i ↦ by
    rcases i with ⟨k, hk⟩
    have hk0 : k = 0 := by have : ((1 : Fin 2) : ℕ) = 1 := rfl; omega
    subst hk0; rfl
  have hv : jetFieldStrength (jetUnit χ 1 α) =
      fun a b ↦ (if b = χ then if a = μ then 1 else 0 else 0) -
        (if b = μ then if a = χ then 1 else 0 else 0) := by
    ext a b; rw [hα]; simp only [jetFieldStrength, jetUnit_one_apply]
    congr 1; by_cases ha : a = χ <;> by_cases hb : b = μ <;> simp [ha, hb]
  rw [hv, etaForm_sub_left, etaForm_single_left μ χ, etaForm_single_left χ μ]
  have hneg :
      (∑ c : Fin D, ∑ d : Fin D, minkowskiEta χ c * minkowskiEta μ d * jetFieldStrength j c d) =
      -(∑ c : Fin D, ∑ d : Fin D,
        minkowskiEta μ c * minkowskiEta χ d * jetFieldStrength j c d) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [jetFieldStrength_antisymm j d c]; ring
  rw [hneg]; ring

/-- The order-`0` jet partial derivative of the Maxwell Lagrangian vanishes identically. -/
theorem lagrangianJetPartial_maxwellLagrangianJet_zero {D : ℕ}
    (χ : Fin D) (μ : Fin ((0 : Fin 2) : ℕ) → Fin D) (j : JetFiber D D 1) :
    lagrangianJetPartial maxwellLagrangianJet χ 0 μ j = 0 := by
  rw [lagrangianJetPartial_apply]
  have hzero : (fun α : Fin ((0 : Fin 2) : ℕ) → Fin D ↦
      fderiv ℝ (maxwellLagrangianJet (D := D)) j (jetUnit χ 0 α)) = 0 := by
    ext α; exact fderiv_maxwellLagrangianJet_jetUnit_zero j χ α
  rw [hzero, symmetrizeTensor_zero]

/-- **Maxwell Jet Partial Derivative**: `∂L_m / ∂(∂_μ A_χ) = -F^{μχ}`. -/
theorem lagrangianJetPartial_maxwellLagrangianJet {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (χ μ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    lagrangianJetPartial maxwellLagrangianJet χ 1 (fun _ ↦ μ) (jetProlongation A x) =
      -emFieldStrengthUp A μ χ x := by
  rw [lagrangianJetPartial_apply]
  have hconst : (fun α : Fin ((1 : Fin 2) : ℕ) → Fin D ↦
      fderiv ℝ (maxwellLagrangianJet (D := D)) (jetProlongation A x) (jetUnit χ 1 α)) =
      fun α ↦ -emFieldStrengthUp A (α ⟨0, by decide⟩) χ x := by
    ext α; rw [fderiv_maxwellLagrangianJet_jetUnit_one, emFieldStrengthUp_apply]; congr 1
  have hsym : IsTotallySymmetric (fun α : Fin ((1 : Fin 2) : ℕ) → Fin D ↦
      -emFieldStrengthUp A (α ⟨0, by decide⟩) χ x) := by
    intro σ α
    congr 3
    ext
    have h := (σ ⟨0, by decide⟩).2
    change _ < ((1 : Fin 2) : ℕ) at h
    have : ((1 : Fin 2) : ℕ) = 1 := rfl
    omega
  rw [hconst, symmetrizeTensor_eq_self hsym]

/-- **Maxwell Euler–Lagrange Expression (Standard Sign)**: `δL_m / δA_μ = ∑_χ ∂_χ F^{χμ}`. -/
theorem eulerLagrangeExpr_maxwellLagrangianJet {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    eulerLagrangeExpr maxwellLagrangianJet A μ x =
      ∑ χ : Fin D, partialDeriv χ (emFieldStrengthUp A χ μ) x := by
  rw [eulerLagrangeExpr_apply, Fin.sum_univ_two]
  have h0 : ∑ α : Fin ((0 : Fin 2) : ℕ) → Fin D,
      iteratedPartial α (fun y ↦ lagrangianJetPartial maxwellLagrangianJet μ 0 α
        (jetProlongation A y)) x = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hz : (fun y ↦ lagrangianJetPartial maxwellLagrangianJet μ 0 α
        (jetProlongation A y)) = 0 := by
      ext y; exact lagrangianJetPartial_maxwellLagrangianJet_zero μ α (jetProlongation A y)
    rw [hz, iteratedPartial_zero]
  let e : Fin D ≃ (Fin ((1 : Fin 2) : ℕ) → Fin D) :=
    { toFun := fun χ _ ↦ χ
      invFun := fun α ↦ α ⟨0, by decide⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun α ↦ funext fun i ↦ by
        rcases i with ⟨k, hk⟩
        have hk0 : k = 0 := by have : ((1 : Fin 2) : ℕ) = 1 := rfl; omega
        subst hk0; rfl }
  have h1 : (∑ α : Fin ((1 : Fin 2) : ℕ) → Fin D,
      iteratedPartial α (fun y ↦ lagrangianJetPartial maxwellLagrangianJet μ 1 α
        (jetProlongation A y)) x) =
      -(∑ χ : Fin D, partialDeriv χ (emFieldStrengthUp A χ μ) x) := by
    rw [← Fintype.sum_equiv e (fun χ ↦ iteratedPartial (e χ)
      (fun y ↦ lagrangianJetPartial maxwellLagrangianJet μ 1 (e χ) (jetProlongation A y)) x)
      (fun α ↦ iteratedPartial α
        (fun y ↦ lagrangianJetPartial maxwellLagrangianJet μ 1 α (jetProlongation A y)) x)
      (fun _ ↦ rfl), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hfun : (fun y ↦ lagrangianJetPartial maxwellLagrangianJet μ 1 (e χ)
        (jetProlongation A y)) = fun y ↦ -emFieldStrengthUp A χ μ y := by
      ext y; exact lagrangianJetPartial_maxwellLagrangianJet A μ χ y
    change partialDeriv χ (fun y ↦ lagrangianJetPartial maxwellLagrangianJet μ 1 (e χ)
      (jetProlongation A y)) x = -partialDeriv χ (emFieldStrengthUp A χ μ) x
    rw [hfun, partialDeriv_fun_neg]
  rw [h0, h1]; simp

/-- **Maxwell Euler–Lagrange Expression (Antisymmetric Sign)**:
`δL_m / δA_μ = -∑_χ ∂_χ F^{μχ}`. -/
theorem eulerLagrangeExpr_maxwellLagrangianJet_neg {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    eulerLagrangeExpr maxwellLagrangianJet A μ x =
      -∑ χ : Fin D, partialDeriv χ (emFieldStrengthUp A μ χ) x := by
  rw [eulerLagrangeExpr_maxwellLagrangianJet, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have hfun : emFieldStrengthUp A χ μ = fun y ↦ -emFieldStrengthUp A μ χ y := by
    ext y; exact emFieldStrengthUp_antisymm A χ μ y
  rw [hfun, partialDeriv_fun_neg]

/-! ### 3. Curved-Metric Variation and Metric Energy-Momentum Tensor -/

/-- Curved-spacetime Maxwell Lagrangian density
`-(1/4) √|det G| ∑_{α,β,γ,δ} G^{-1}_{αγ} G^{-1}_{βδ} F_{αβ} F_{γδ}` for a metric matrix `G`. -/
noncomputable def curvedMaxwellDensity {D : ℕ}
    (G : Matrix (Fin D) (Fin D) ℝ) (F : Fin D → Fin D → ℝ) : ℝ :=
  -(1 / 4 : ℝ) * Real.sqrt |Matrix.det G| *
    ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
      G⁻¹ α γ * G⁻¹ β δ * F α β * F γ δ

/-- Pointwise evaluation equation for `curvedMaxwellDensity`. -/
theorem curvedMaxwellDensity_apply {D : ℕ}
    (G : Matrix (Fin D) (Fin D) ℝ) (F : Fin D → Fin D → ℝ) :
    curvedMaxwellDensity G F =
      -(1 / 4 : ℝ) * Real.sqrt |Matrix.det G| *
        ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
          G⁻¹ α γ * G⁻¹ β δ * F α β * F γ δ := rfl

/-- At `G = minkowskiMatrix D`, `curvedMaxwellDensity` recovers `maxwellLagrangianJet`. -/
theorem curvedMaxwellDensity_minkowski {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    curvedMaxwellDensity (minkowskiMatrix D) (fun α β ↦ emFieldStrength A α β x) =
      maxwellLagrangianJet (jetProlongation A x) := by
  rw [curvedMaxwellDensity_apply, abs_det_minkowskiMatrix, Real.sqrt_one, mul_one,
    minkowskiMatrix_inv, maxwellLagrangianJet_comp_jetProlongation, emFieldStrengthSq_apply]; rfl

/-- Metric variation of the volume element `√|det(G + t H)|` at any invertible matrix `G`, proved
from `Matrix.hasDerivAt_det_one_add_smul`. -/
theorem hasDerivAt_sqrt_abs_det_add_smul {D : ℕ}
    {G : Matrix (Fin D) (Fin D) ℝ} (hG : IsUnit G) (H : Matrix (Fin D) (Fin D) ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt |Matrix.det (G + t • H)|)
      ((1 / 2 : ℝ) * Real.sqrt |Matrix.det G| * Matrix.trace (G⁻¹ * H)) 0 := by
  obtain ⟨u, hu⟩ := hG
  have hGG : G * G⁻¹ = 1 := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]; exact u.mul_inv
  let B : Matrix (Fin D) (Fin D) ℝ := G⁻¹ * H
  let g : ℝ → ℝ := fun t ↦ Matrix.det (1 + t • B)
  have hg : HasDerivAt g (Matrix.trace B) 0 := Matrix.hasDerivAt_det_one_add_smul B
  have hg0 : g 0 = 1 := by simp [g]
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t :=
    hg.continuousAt.eventually (Ioi_mem_nhds (by linarith [hg0]))
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (g t)) (Matrix.trace B / (2 * Real.sqrt 1)) 0 := by
    simpa [hg0] using hg.sqrt (by linarith [hg0])
  have hev : (fun t : ℝ ↦ Real.sqrt |Matrix.det (G + t • H)|) =ᶠ[𝓝 0]
      fun t : ℝ ↦ Real.sqrt |Matrix.det G| * Real.sqrt (g t) := by
    filter_upwards [hpos] with t ht
    have hfac : G + t • H = G * (1 + t • B) := by
      calc
        G + t • H = G * 1 + t • ((G * G⁻¹) * H) := by rw [mul_one, hGG, one_mul]
        _ = G * 1 + G * (t • (G⁻¹ * H)) := by rw [Matrix.mul_assoc, Matrix.mul_smul]
        _ = G * (1 + t • B) := by rw [← Matrix.mul_add]
    rw [hfac, Matrix.det_mul, abs_mul, abs_of_pos ht, Real.sqrt_mul (abs_nonneg _)]
  refine (hsqrt.const_mul (Real.sqrt |Matrix.det G|)).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [Real.sqrt_one]; ring

section MatrixInvDeriv

open scoped Matrix.Norms.Operator

/-- Entrywise derivative of `(G + t H)⁻¹` at `t = 0` for any invertible matrix `G`. -/
theorem hasDerivAt_matrix_inv_apply {D : ℕ}
    {G : Matrix (Fin D) (Fin D) ℝ} (hG : IsUnit G)
    (H : Matrix (Fin D) (Fin D) ℝ) (α γ : Fin D) :
    HasDerivAt (fun t : ℝ ↦ (G + t • H)⁻¹ α γ) (-(G⁻¹ * H * G⁻¹) α γ) 0 := by
  obtain ⟨u, hu⟩ := hG
  have hu_inv : (u⁻¹ : (Matrix (Fin D) (Fin D) ℝ)ˣ) = G⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hinv_ring :
      HasFDerivAt (Ring.inverse : Matrix (Fin D) (Fin D) ℝ → Matrix (Fin D) (Fin D) ℝ)
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin D) (Fin D) ℝ) G⁻¹ G⁻¹)
        (G + (0 : ℝ) • H) := by
    simpa [hu, hu_inv] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hcurve : HasDerivAt (fun t : ℝ ↦ G + t • H) H 0 := by
    have hs := (hasDerivAt_id (0 : ℝ)).smul_const H
    rw [one_smul] at hs; exact hs.const_add G
  have hcomp := hinv_ring.comp_hasDerivAt 0 hcurve
  have heq : (fun t : ℝ ↦ (G + t • H)⁻¹) = fun t : ℝ ↦ Ring.inverse (G + t • H) :=
    funext fun t ↦ Matrix.nonsing_inv_eq_ringInverse (G + t • H)
  have hmat : HasDerivAt (fun t : ℝ ↦ (G + t • H)⁻¹) (-(G⁻¹ * H * G⁻¹)) 0 := by
    rw [heq]; refine hcomp.congr_deriv ?_
    simp [ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_assoc]
  let entryCLM : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M α γ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact entryCLM.hasFDerivAt.comp_hasDerivAt 0 hmat

end MatrixInvDeriv

/-- Metric stress-energy functional derivative `δL_m / δg_{μν}` evaluated at Minkowski space `η`. -/
noncomputable def maxwellMetricStressDeriv {D : ℕ} (F : Fin D → Fin D → ℝ) (μ ν : Fin D) : ℝ :=
  -(1 / 8 : ℝ) * (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
    minkowskiEta α γ * minkowskiEta β δ * F α β * F γ δ) * minkowskiEta μ ν +
  (1 / 2 : ℝ) * ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
    minkowskiEta α μ * minkowskiEta ν γ * minkowskiEta β δ * F α β * F γ δ

/-- `maxwellMetricStressDeriv F μ ν` is symmetric in `(μ, ν)`. -/
theorem maxwellMetricStressDeriv_symm {D : ℕ} (F : Fin D → Fin D → ℝ) (μ ν : Fin D) :
    maxwellMetricStressDeriv F μ ν = maxwellMetricStressDeriv F ν μ := by
  simp only [maxwellMetricStressDeriv, minkowskiEta_symm μ ν]
  congr 2
  let e : ((Fin D × Fin D) × (Fin D × Fin D)) ≃ ((Fin D × Fin D) × (Fin D × Fin D)) :=
    Equiv.prodComm _ _
  have heq :
      (∑ x : (Fin D × Fin D) × (Fin D × Fin D),
        minkowskiEta x.1.1 μ * minkowskiEta ν x.2.1 * minkowskiEta x.1.2 x.2.2 *
          F x.1.1 x.1.2 * F x.2.1 x.2.2) =
      ∑ x : (Fin D × Fin D) × (Fin D × Fin D),
        minkowskiEta x.1.1 ν * minkowskiEta μ x.2.1 * minkowskiEta x.1.2 x.2.2 *
          F x.1.1 x.1.2 * F x.2.1 x.2.2 := by
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    dsimp [e]
    rw [minkowskiEta_symm x.1.1 μ, minkowskiEta_symm ν x.2.1, minkowskiEta_symm x.1.2 x.2.2]
    ring
  simpa only [Fintype.sum_prod_type] using heq

private theorem curvedQuad_deriv_symm {D : ℕ}
    {F : Fin D → Fin D → ℝ} (hF : ∀ α β : Fin D, F α β = -F β α)
    (H : Matrix (Fin D) (Fin D) ℝ) :
    (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
      minkowskiEta α γ *
        (∑ μ : Fin D, ∑ ν : Fin D, minkowskiEta β μ * H μ ν * minkowskiEta ν δ) *
        F α β * F γ δ) =
    ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
      (∑ μ : Fin D, ∑ ν : Fin D, minkowskiEta α μ * H μ ν * minkowskiEta ν γ) *
        minkowskiEta β δ * F α β * F γ δ := by
  let e : ((Fin D × Fin D) × (Fin D × Fin D)) ≃ ((Fin D × Fin D) × (Fin D × Fin D)) :=
    Equiv.prodCongr (Equiv.prodComm (Fin D) (Fin D)) (Equiv.prodComm (Fin D) (Fin D))
  have heq :
      (∑ x : (Fin D × Fin D) × (Fin D × Fin D),
        minkowskiEta x.1.1 x.2.1 *
          (∑ μ : Fin D, ∑ ν : Fin D, minkowskiEta x.1.2 μ * H μ ν * minkowskiEta ν x.2.2) *
          F x.1.1 x.1.2 * F x.2.1 x.2.2) =
      ∑ x : (Fin D × Fin D) × (Fin D × Fin D),
        (∑ μ : Fin D, ∑ ν : Fin D, minkowskiEta x.1.1 μ * H μ ν * minkowskiEta ν x.2.1) *
          minkowskiEta x.1.2 x.2.2 * F x.1.1 x.1.2 * F x.2.1 x.2.2 := by
    refine Fintype.sum_equiv e _ _ fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ?_
    have he : e ((a, b), (c, d)) = ((b, a), (d, c)) := rfl
    rw [he, hF b a, hF d c]; ring
  simpa only [Fintype.sum_prod_type] using heq

private theorem curvedQuad_deriv_factor {D : ℕ}
    (F : Fin D → Fin D → ℝ) (H : Matrix (Fin D) (Fin D) ℝ) :
    (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
      (∑ μ : Fin D, ∑ ν : Fin D, minkowskiEta α μ * H μ ν * minkowskiEta ν γ) *
        minkowskiEta β δ * F α β * F γ δ) =
    ∑ μ : Fin D, ∑ ν : Fin D,
      (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
        minkowskiEta α μ * minkowskiEta ν γ * minkowskiEta β δ * F α β * F γ δ) * H μ ν := by
  let e : ((Fin D × Fin D) × (Fin D × Fin D)) × (Fin D × Fin D) ≃
      (Fin D × Fin D) × ((Fin D × Fin D) × (Fin D × Fin D)) := Equiv.prodComm _ _
  have heq :
      (∑ x : ((Fin D × Fin D) × (Fin D × Fin D)) × (Fin D × Fin D),
        minkowskiEta x.1.1.1 x.2.1 * H x.2.1 x.2.2 * minkowskiEta x.2.2 x.1.2.1 *
          minkowskiEta x.1.1.2 x.1.2.2 * F x.1.1.1 x.1.1.2 * F x.1.2.1 x.1.2.2) =
      ∑ y : (Fin D × Fin D) × ((Fin D × Fin D) × (Fin D × Fin D)),
        minkowskiEta y.2.1.1 y.1.1 * minkowskiEta y.1.2 y.2.2.1 *
          minkowskiEta y.2.1.2 y.2.2.2 * F y.2.1.1 y.2.1.2 * F y.2.2.1 y.2.2.2 * H y.1.1 y.1.2 := by
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_; dsimp [e]; ring
  simp only [Fintype.sum_prod_type, ← Finset.sum_mul] at heq
  simpa only [Finset.sum_mul, mul_assoc] using heq

/-- **Genuine Curved-Metric Variation at `g = η`**: differentiating `curvedMaxwellDensity` along
`η + t H` at `t = 0` for any antisymmetric 2-form `F` yields `∑_{μ,ν} (δL_m / δg_{μν}) H_{μν}`. -/
theorem hasDerivAt_curvedMaxwellDensity {D : ℕ}
    {F : Fin D → Fin D → ℝ} (hF : ∀ α β : Fin D, F α β = -F β α)
    (H : Matrix (Fin D) (Fin D) ℝ) :
    HasDerivAt (fun t : ℝ ↦ curvedMaxwellDensity (minkowskiMatrix D + t • H) F)
      (∑ μ : Fin D, ∑ ν : Fin D, maxwellMetricStressDeriv F μ ν * H μ ν) 0 := by
  let η := minkowskiMatrix D
  have hη : IsUnit η := isUnit_minkowskiMatrix D
  have hvol := hasDerivAt_sqrt_abs_det_add_smul hη H
  rw [abs_det_minkowskiMatrix, Real.sqrt_one, mul_one, minkowskiMatrix_inv] at hvol
  have hinv_entry : ∀ α γ : Fin D,
      HasDerivAt (fun t : ℝ ↦ (η + t • H)⁻¹ α γ)
        (-(∑ μ : Fin D, ∑ ν : Fin D, minkowskiEta α μ * H μ ν * minkowskiEta ν γ)) 0 := by
    intro α γ; refine (hasDerivAt_matrix_inv_apply hη H α γ).congr_deriv ?_
    simp only [Matrix.mul_apply, η, minkowskiMatrix_inv, minkowskiMatrix_apply]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_mul]
  let Q : ℝ → ℝ := fun t ↦ ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
    (η + t • H)⁻¹ α γ * (η + t • H)⁻¹ β δ * F α β * F γ δ
  let Q' : ℝ := -2 * ∑ μ : Fin D, ∑ ν : Fin D,
    (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
      minkowskiEta α μ * minkowskiEta ν γ * minkowskiEta β δ * F α β * F γ δ) * H μ ν
  have hQ0 : Q 0 = etaForm F F := by simp [Q, η, etaForm]
  have hQ : HasDerivAt Q Q' 0 := by
    let Dterm : Fin D → Fin D → Fin D → Fin D → ℝ := fun α β γ δ ↦
      ((-(∑ μ : Fin D, ∑ ν : Fin D, minkowskiEta α μ * H μ ν * minkowskiEta ν γ) *
        minkowskiEta β δ +
       minkowskiEta α γ *
        -(∑ μ : Fin D, ∑ ν : Fin D, minkowskiEta β μ * H μ ν * minkowskiEta ν δ)) *
        F α β * F γ δ)
    have hterm : ∀ α β γ δ : Fin D,
        HasDerivAt (fun t : ℝ ↦ (η + t • H)⁻¹ α γ * (η + t • H)⁻¹ β δ * F α β * F γ δ)
          (Dterm α β γ δ) 0 := by
      intro α β γ δ
      have hp := ((hinv_entry α γ).mul (hinv_entry β δ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have h0_ac : (η + (0 : ℝ) • H)⁻¹ α γ = minkowskiEta α γ := by simp [η]
      have h0_bd : (η + (0 : ℝ) • H)⁻¹ β δ = minkowskiEta β δ := by simp [η]
      rw [h0_ac, h0_bd] at hp
      exact ((hp.mul_const (F α β)).mul_const (F γ δ)).congr_deriv (by simp [Dterm])
    have hδ : ∀ α β γ : Fin D, HasDerivAt
        (∑ δ : Fin D, fun t : ℝ ↦ (η + t • H)⁻¹ α γ * (η + t • H)⁻¹ β δ * F α β * F γ δ)
        (∑ δ : Fin D, Dterm α β γ δ) 0 := fun α β γ ↦ HasDerivAt.sum fun δ _ ↦ hterm α β γ δ
    have hγ : ∀ α β : Fin D, HasDerivAt (∑ γ : Fin D, ∑ δ : Fin D,
        fun t : ℝ ↦ (η + t • H)⁻¹ α γ * (η + t • H)⁻¹ β δ * F α β * F γ δ)
        (∑ γ : Fin D, ∑ δ : Fin D, Dterm α β γ δ) 0 := fun α β ↦ HasDerivAt.sum fun γ _ ↦ hδ α β γ
    have hβ : ∀ α : Fin D, HasDerivAt (∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
        fun t : ℝ ↦ (η + t • H)⁻¹ α γ * (η + t • H)⁻¹ β δ * F α β * F γ δ)
        (∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D, Dterm α β γ δ) 0 :=
      fun α ↦ HasDerivAt.sum fun β _ ↦ hγ α β
    have hsum_raw : HasDerivAt (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
        fun t : ℝ ↦ (η + t • H)⁻¹ α γ * (η + t • H)⁻¹ β δ * F α β * F γ δ)
        (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D, Dterm α β γ δ) 0 :=
      HasDerivAt.sum fun α _ ↦ hβ α
    have hsum : HasDerivAt Q
        (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D, Dterm α β γ δ) 0 :=
      hsum_raw.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp only [Q, Finset.sum_apply])
    refine hsum.congr_deriv ?_
    simp only [Dterm, add_mul, neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [curvedQuad_deriv_symm hF H, curvedQuad_deriv_factor F H]; simp only [Q']; ring
  have htr : Matrix.trace (η * H) = ∑ μ : Fin D, ∑ ν : Fin D, minkowskiEta μ ν * H μ ν := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, η, minkowskiMatrix_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hdiag : ∀ b : Fin D → ℝ, (∑ ν : Fin D, minkowskiEta μ ν * b ν) = minkowskiEta μ μ * b μ :=
      fun b ↦ Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [minkowskiEta, hν.symm])
        (fun h ↦ absurd (Finset.mem_univ μ) h)
    rw [hdiag (fun ν ↦ H ν μ), hdiag (H μ)]
  have hRHS :
      (∑ μ : Fin D, ∑ ν : Fin D, maxwellMetricStressDeriv F μ ν * H μ ν) =
      -(1 / 8 : ℝ) * etaForm F F * (∑ μ : Fin D, ∑ ν : Fin D, minkowskiEta μ ν * H μ ν) +
        (1 / 2 : ℝ) * ∑ μ : Fin D, ∑ ν : Fin D,
          (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
            minkowskiEta α μ * minkowskiEta ν γ * minkowskiEta β δ * F α β * F γ δ) *
            H μ ν := by
    simp only [maxwellMetricStressDeriv, add_mul, Finset.sum_add_distrib]
    congr 1
    · change (∑ μ : Fin D, ∑ ν : Fin D, -(1 / 8 : ℝ) * etaForm F F * minkowskiEta μ ν * H μ ν) = _
      simp_rw [mul_assoc, ← Finset.mul_sum]
    · simp_rw [mul_assoc, ← Finset.mul_sum]
  have hderiv_eq :
      -(1 / 4 : ℝ) * ((1 / 2 * (minkowskiMatrix D * H).trace) * Q 0 +
        √|(η + (0 : ℝ) • H).det| * Q') =
      ∑ μ : Fin D, ∑ ν : Fin D, maxwellMetricStressDeriv F μ ν * H μ ν := by
    have hη0 : √|(η + (0 : ℝ) • H).det| = 1 := by simp [η, abs_det_minkowskiMatrix]
    rw [hRHS, hη0, show (minkowskiMatrix D * H).trace = _ from htr, hQ0]; simp only [Q']; ring
  have hprod := ((hvol.mul hQ).const_mul (-(1 / 4 : ℝ))).congr_deriv hderiv_eq
  simpa [curvedMaxwellDensity, η, Q, mul_assoc] using hprod

/-- Curved-metric variation specialized to the electromagnetic field strength `emFieldStrength`. -/
theorem hasDerivAt_curvedMaxwellDensity_emFieldStrength {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D))
    (H : Matrix (Fin D) (Fin D) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ curvedMaxwellDensity (minkowskiMatrix D + t • H)
        (fun α β ↦ emFieldStrength A α β x))
      (∑ μ : Fin D, ∑ ν : Fin D,
        maxwellMetricStressDeriv (fun α β ↦ emFieldStrength A α β x) μ ν * H μ ν) 0 :=
  hasDerivAt_curvedMaxwellDensity (fun α β ↦ emFieldStrength_antisymm A α β x) H

/-- Metric energy-momentum tensor `\mathcal{J}_ν^μ = -2 ∑_χ (δL_m / δg_{μχ}) η_{χν}` obtained by
contracting `maxwellMetricStressDeriv` with the Minkowski metric field `minkowskiMetricField`. -/
noncomputable def maxwellMetricCurrent {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -2 * ∑ χ : Fin D,
    maxwellMetricStressDeriv (fun a b ↦ emFieldStrength A a b x) μ χ *
      minkowskiMetricField D x (EuclideanSpace.single χ 1) (EuclideanSpace.single ν 1)

/-- **Metric Energy-Momentum Tensor Formula**:
`\mathcal{J}_ν^μ = (1/4) F^2 δ_ν^μ - F^{μχ} F_{νχ}`. -/
theorem maxwellMetricCurrent_eq {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    maxwellMetricCurrent A μ ν x =
      (1 / 4 : ℝ) * emFieldStrengthSq A x * (if μ = ν then 1 else 0) -
        ∑ χ : Fin D, emFieldStrengthUp A μ χ x * emFieldStrength A ν χ x := by
  simp only [maxwellMetricCurrent, minkowskiMetricField_comp, maxwellMetricStressDeriv, add_mul,
    Finset.sum_add_distrib]
  have h1 :
      (-2 : ℝ) * ∑ χ : Fin D,
        -(1 / 8 : ℝ) * (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
          minkowskiEta α γ * minkowskiEta β δ *
            emFieldStrength A α β x * emFieldStrength A γ δ x) *
          minkowskiEta μ χ * minkowskiEta χ ν =
      (1 / 4 : ℝ) * emFieldStrengthSq A x * (if μ = ν then 1 else 0) := by
    rw [← emFieldStrengthSq_apply, ← minkowskiEta_mul_self_sum μ ν, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ by ring
  have h2 :
      (-2 : ℝ) * ∑ χ : Fin D,
        ((1 / 2 : ℝ) * ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
          minkowskiEta α μ * minkowskiEta χ γ * minkowskiEta β δ *
            emFieldStrength A α β x * emFieldStrength A γ δ x) * minkowskiEta χ ν =
      -(∑ δ : Fin D, emFieldStrengthUp A μ δ x * emFieldStrength A ν δ x) := by
    rw [Finset.sum_eq_single ν (fun χ _ hχ ↦ by simp [minkowskiEta, hχ])
      (fun h ↦ absurd (Finset.mem_univ ν) h)]
    have hα_sum :
        (∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D, ∑ δ : Fin D,
          minkowskiEta α μ * minkowskiEta ν γ * minkowskiEta β δ *
            emFieldStrength A α β x * emFieldStrength A γ δ x) =
        ∑ δ : Fin D, minkowskiEta μ μ * minkowskiEta ν ν * minkowskiEta δ δ *
          emFieldStrength A μ δ x * emFieldStrength A ν δ x := by
      rw [Finset.sum_eq_single μ
        (fun α _ hα ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦
          Finset.sum_eq_zero fun δ _ ↦ by simp [minkowskiEta, hα])
        (fun h ↦ absurd (Finset.mem_univ μ) h)]
      have hβ : ∀ β : Fin D,
          (∑ γ : Fin D, ∑ δ : Fin D,
            minkowskiEta μ μ * minkowskiEta ν γ * minkowskiEta β δ *
              emFieldStrength A μ β x * emFieldStrength A γ δ x) =
          ∑ δ : Fin D, minkowskiEta μ μ * minkowskiEta ν ν * minkowskiEta β δ *
            emFieldStrength A μ β x * emFieldStrength A ν δ x := fun β ↦
        Finset.sum_eq_single ν
          (fun γ _ hγ ↦ Finset.sum_eq_zero fun δ _ ↦ by simp [minkowskiEta, hγ.symm])
          (fun h ↦ absurd (Finset.mem_univ ν) h)
      simp_rw [hβ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [Finset.sum_eq_single δ (fun β _ hβ' ↦ by simp [minkowskiEta, hβ'])
        (fun h ↦ absurd (Finset.mem_univ δ) h)]
    rw [hα_sum, ← Finset.sum_neg_distrib]
    have hpull :
        (-2 : ℝ) * ((1 / 2 : ℝ) * ∑ δ : Fin D,
          minkowskiEta μ μ * minkowskiEta ν ν * minkowskiEta δ δ *
            emFieldStrength A μ δ x * emFieldStrength A ν δ x) * minkowskiEta ν ν =
        ∑ δ : Fin D, -(minkowskiEta μ μ * minkowskiEta δ δ * (minkowskiEta ν ν * minkowskiEta ν ν) *
          emFieldStrength A μ δ x * emFieldStrength A ν δ x) := by
      rw [show (-2 : ℝ) * ((1 / 2 : ℝ) * ∑ δ : Fin D,
          minkowskiEta μ μ * minkowskiEta ν ν * minkowskiEta δ δ *
            emFieldStrength A μ δ x * emFieldStrength A ν δ x) * minkowskiEta ν ν =
          (-minkowskiEta ν ν) * ∑ δ : Fin D,
            minkowskiEta μ μ * minkowskiEta ν ν * minkowskiEta δ δ *
              emFieldStrength A μ δ x * emFieldStrength A ν δ x by ring, Finset.mul_sum]
      exact Finset.sum_congr rfl fun δ _ ↦ by ring
    rw [← mul_assoc, hpull]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    have hηsq : minkowskiEta ν ν * minkowskiEta ν ν = 1 := by
      by_cases h0 : ν.1 = 0 <;> simp [minkowskiEta, h0]
    rw [hηsq, emFieldStrengthUp_eq]; ring
  rw [mul_add, h1, h2, sub_eq_add_neg]

/-- Smoothness of `maxwellMetricCurrent` for smooth 4-potentials `A`. -/
theorem contDiff_top_maxwellMetricCurrent {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (μ ν : Fin D) : ContDiff ℝ ∞ (maxwellMetricCurrent A μ ν) := by
  have heq : maxwellMetricCurrent A μ ν = fun x ↦
      (1 / 4 : ℝ) * emFieldStrengthSq A x * (if μ = ν then 1 else 0) -
        ∑ χ : Fin D, emFieldStrengthUp A μ χ x * emFieldStrength A ν χ x :=
    funext fun x ↦ maxwellMetricCurrent_eq A μ ν x
  rw [heq]
  exact ((contDiff_const.mul (contDiff_top_emFieldStrengthSq hA)).mul contDiff_const).sub
    (ContDiff.sum fun χ _ ↦
      (contDiff_top_emFieldStrengthUp hA μ χ).mul (contDiff_top_emFieldStrength hA ν χ))

/-! ### 4. Canonical Current, Superpotential, Belinfante Decomposition, and Conservation -/

/-- Canonical electromagnetic energy-momentum tensor `j_ν^μ` derived directly from
`lagrangianJetPartial maxwellLagrangianJet` and the 1-form diffeomorphism coefficient
`tensorDiffeoCoeff0` (`-∂_ν A_χ`) in flat Minkowski spacetime. -/
noncomputable def maxwellCanonicalCurrent {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -(∑ χ : Fin D,
      lagrangianJetPartial maxwellLagrangianJet χ 1 (fun _ ↦ μ) (jetProlongation A x) *
        tensorDiffeoCoeff0 (s := 0) (r := 1) (fun _ α y ↦ A (α 0) y)
          Fin.elim0 (fun _ ↦ χ) ν x) -
    maxwellLagrangianJet (jetProlongation A x) * (if μ = ν then 1 else 0)

/-- **Canonical Energy-Momentum Tensor Formula**:
`j_ν^μ = (1/4) F^2 δ_ν^μ - F^{μχ} ∂_ν A_χ`. -/
theorem maxwellCanonicalCurrent_eq {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    maxwellCanonicalCurrent A μ ν x =
      (1 / 4 : ℝ) * emFieldStrengthSq A x * (if μ = ν then 1 else 0) -
        ∑ χ : Fin D, emFieldStrengthUp A μ χ x * partialDeriv ν (A χ) x := by
  simp only [maxwellCanonicalCurrent, lagrangianJetPartial_maxwellLagrangianJet,
    tensorDiffeoCoeff0_apply, maxwellLagrangianJet_comp_jetProlongation, neg_mul_neg]; ring

/-- Smoothness of `maxwellCanonicalCurrent` for smooth 4-potentials `A`. -/
theorem contDiff_top_maxwellCanonicalCurrent {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (μ ν : Fin D) : ContDiff ℝ ∞ (maxwellCanonicalCurrent A μ ν) := by
  have heq : maxwellCanonicalCurrent A μ ν = fun x ↦
      (1 / 4 : ℝ) * emFieldStrengthSq A x * (if μ = ν then 1 else 0) -
        ∑ χ : Fin D, emFieldStrengthUp A μ χ x * partialDeriv ν (A χ) x :=
    funext fun x ↦ maxwellCanonicalCurrent_eq A μ ν x
  rw [heq]
  exact ((contDiff_const.mul (contDiff_top_emFieldStrengthSq hA)).mul contDiff_const).sub
    (ContDiff.sum fun χ _ ↦
      (contDiff_top_emFieldStrengthUp hA μ χ).mul (contDiff_top_partialDeriv ν (hA χ)))

/-- Maxwell superpotential `\mathcal{S}_ν^{μχ} = F^{μχ} A_ν`. -/
noncomputable def maxwellSuperpotential {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ χ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  emFieldStrengthUp A μ χ x * A ν x

/-- Pointwise evaluation equation for `maxwellSuperpotential`. -/
theorem maxwellSuperpotential_apply {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ χ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    maxwellSuperpotential A μ χ ν x = emFieldStrengthUp A μ χ x * A ν x := rfl

/-- Antisymmetry `\mathcal{S}_ν^{μχ} + \mathcal{S}_ν^{χμ} = 0` of the Maxwell superpotential. -/
theorem maxwellSuperpotential_antisymm {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ χ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    maxwellSuperpotential A μ χ ν x + maxwellSuperpotential A χ μ ν x = 0 := by
  simp only [maxwellSuperpotential_apply, emFieldStrengthUp_antisymm A μ χ x]; ring

/-- Smoothness of `maxwellSuperpotential` for smooth 4-potentials `A`. -/
theorem contDiff_top_maxwellSuperpotential {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (μ χ ν : Fin D) : ContDiff ℝ ∞ (maxwellSuperpotential A μ χ ν) :=
  (contDiff_top_emFieldStrengthUp hA μ χ).mul (hA ν)

private theorem partialDeriv_partialDeriv_maxwellSuperpotential_antisymm {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (μ χ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv μ (partialDeriv χ (maxwellSuperpotential A μ χ ν)) x =
      -partialDeriv χ (partialDeriv μ (maxwellSuperpotential A χ μ ν)) x := by
  have hS := contDiff_top_maxwellSuperpotential hA μ χ ν
  have hswap : maxwellSuperpotential A μ χ ν = fun y ↦ -maxwellSuperpotential A χ μ ν y := by
    ext y; linarith [maxwellSuperpotential_antisymm A μ χ ν y]
  rw [partialDeriv_comm μ χ (hS.contDiffAt.of_le (by simp)), hswap]
  have hdiff : partialDeriv μ (fun y ↦ -maxwellSuperpotential A χ μ ν y) =
      fun y ↦ -partialDeriv μ (maxwellSuperpotential A χ μ ν) y :=
    funext fun y ↦ partialDeriv_fun_neg μ _ y
  rw [hdiff, partialDeriv_fun_neg]

/-- Off-shell vanishing of the double divergence `∂_μ ∂_χ \mathcal{S}_ν^{μχ} = 0`. -/
theorem spacetimeDiv_maxwellSuperpotential_eq_zero {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (fun μ y ↦ spacetimeDiv (fun χ z ↦ maxwellSuperpotential A μ χ ν z) y) x = 0 := by
  have hdouble :
      spacetimeDiv (fun μ y ↦ spacetimeDiv (fun χ z ↦ maxwellSuperpotential A μ χ ν z) y) x =
        ∑ μ : Fin D, ∑ χ : Fin D,
          partialDeriv μ (partialDeriv χ (maxwellSuperpotential A μ χ ν)) x := by
    rw [spacetimeDiv_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hdiv : (fun y ↦ spacetimeDiv (fun χ z ↦ maxwellSuperpotential A μ χ ν z) y) =
        fun y ↦ ∑ χ : Fin D, partialDeriv χ (maxwellSuperpotential A μ χ ν) y :=
      funext fun y ↦ spacetimeDiv_apply _ y
    rw [hdiv]
    exact partialDeriv_sum μ Finset.univ fun χ _ ↦
      (contDiff_top_partialDeriv χ (contDiff_top_maxwellSuperpotential hA μ χ ν)).differentiable
        (by simp) x
  have hneg :
      (∑ μ : Fin D, ∑ χ : Fin D,
          partialDeriv μ (partialDeriv χ (maxwellSuperpotential A μ χ ν)) x) =
        -(∑ μ : Fin D, ∑ χ : Fin D,
          partialDeriv μ (partialDeriv χ (maxwellSuperpotential A μ χ ν)) x) := by
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext χ; arg 2; ext μ
      rw [partialDeriv_partialDeriv_maxwellSuperpotential_antisymm hA μ χ ν x]
    simp only [Finset.sum_neg_distrib]
  rw [hdouble]; linarith

/-- **Belinfante–Maxwell Decomposition**:
`j_ν^μ = \mathcal{J}_ν^μ - A_ν (δL_m / δA_μ) - ∂_χ (F^{μχ} A_ν)`. -/
theorem maxwell_canonical_eq_metric_decomposition {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    maxwellCanonicalCurrent A μ ν x =
      maxwellMetricCurrent A μ ν x -
        A ν x * eulerLagrangeExpr maxwellLagrangianJet A μ x -
        spacetimeDiv (fun χ y ↦ maxwellSuperpotential A μ χ ν y) x := by
  rw [maxwellCanonicalCurrent_eq, maxwellMetricCurrent_eq,
    eulerLagrangeExpr_maxwellLagrangianJet_neg, spacetimeDiv_apply]
  have hdiv :
      (∑ χ : Fin D, partialDeriv χ (fun y ↦ maxwellSuperpotential A μ χ ν y) x) =
        ∑ χ : Fin D,
          (partialDeriv χ (emFieldStrengthUp A μ χ) x * A ν x +
            emFieldStrengthUp A μ χ x * partialDeriv χ (A ν) x) :=
    Finset.sum_congr rfl fun χ _ ↦ partialDeriv_mul χ
      ((contDiff_top_emFieldStrengthUp hA μ χ).differentiable (by simp) x)
      ((hA ν).differentiable (by simp) x)
  have hF :
      (∑ χ : Fin D, emFieldStrengthUp A μ χ x * emFieldStrength A ν χ x) =
        ∑ χ : Fin D, emFieldStrengthUp A μ χ x * partialDeriv ν (A χ) x -
          ∑ χ : Fin D, emFieldStrengthUp A μ χ x * partialDeriv χ (A ν) x := by
    simp_rw [emFieldStrength_apply, mul_sub, Finset.sum_sub_distrib]
  have hA_mul :
      A ν x * ∑ χ : Fin D, partialDeriv χ (emFieldStrengthUp A μ χ) x =
        ∑ χ : Fin D, partialDeriv χ (emFieldStrengthUp A μ χ) x * A ν x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ ↦ mul_comm _ _
  rw [hdiv, hF, Finset.sum_add_distrib, mul_neg, sub_neg_eq_add, hA_mul]; ring

/-- Exact identification of the Maxwell equation-of-motion current `-A_ν (δL_m / δA_μ)` with the
`(0, 1)`-covector specialization `tensorOnShellCurrent_covector`. -/
theorem maxwell_onShellCurrent_eq_tensorOnShellCurrent_covector {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    -(A ν x * eulerLagrangeExpr maxwellLagrangianJet A μ x) =
      tensorOnShellCurrentFromCoeffs (N_m := 1) (s := fun _ ↦ 0) (r := fun _ ↦ 1)
        (fun _ _ α y ↦ A (α 0) y)
        (fun _ _ α y ↦ eulerLagrangeExpr maxwellLagrangianJet A (α 0) y) μ ν x :=
  (tensorOnShellCurrent_covector A (eulerLagrangeExpr maxwellLagrangianJet A) μ ν x).symm

/-- Combined form of the Belinfante–Maxwell decomposition expressing `j_ν^μ` directly via
`TensorFieldCurrents.tensorOnShellCurrentFromCoeffs`. -/
theorem maxwell_canonical_eq_metric_add_tensorOnShell_sub_div_superpotential {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    maxwellCanonicalCurrent A μ ν x =
      maxwellMetricCurrent A μ ν x +
        tensorOnShellCurrentFromCoeffs (N_m := 1) (s := fun _ ↦ 0) (r := fun _ ↦ 1)
          (fun _ _ α y ↦ A (α 0) y)
          (fun _ _ α y ↦ eulerLagrangeExpr maxwellLagrangianJet A (α 0) y) μ ν x -
        spacetimeDiv (fun χ y ↦ maxwellSuperpotential A μ χ ν y) x := by
  rw [← maxwell_onShellCurrent_eq_tensorOnShellCurrent_covector,
    ← sub_eq_add_neg, maxwell_canonical_eq_metric_decomposition hA μ ν x]

/-- **Bianchi Identity**: `∂_ν F_{μχ} + ∂_μ F_{χν} + ∂_χ F_{νμ} = 0` for `C^∞` `A`. -/
theorem emFieldStrength_bianchi {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (ν μ χ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (emFieldStrength A μ χ) x +
      partialDeriv μ (emFieldStrength A χ ν) x +
      partialDeriv χ (emFieldStrength A ν μ) x = 0 := by
  have hdiff : ∀ a b : Fin D, DifferentiableAt ℝ (partialDeriv a (A b)) x := fun a b ↦
    (contDiff_top_partialDeriv a (hA b)).differentiable (by simp) x
  rw [emFieldStrength_def, partialDeriv_sub ν (hdiff μ χ) (hdiff χ μ),
    emFieldStrength_def, partialDeriv_sub μ (hdiff χ ν) (hdiff ν χ),
    emFieldStrength_def, partialDeriv_sub χ (hdiff ν μ) (hdiff μ ν),
    partialDeriv_comm ν μ ((hA χ).contDiffAt.of_le (by simp)),
    partialDeriv_comm ν χ ((hA μ).contDiffAt.of_le (by simp)),
    partialDeriv_comm μ χ ((hA ν).contDiffAt.of_le (by simp))]
  ring

private theorem partialDeriv_emFieldStrengthSq {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (emFieldStrengthSq A) x =
      2 * ∑ α : Fin D, ∑ β : Fin D,
        emFieldStrengthUp A α β x * partialDeriv ν (emFieldStrength A α β) x := by
  have hsq_eq : emFieldStrengthSq A = fun y ↦ ∑ α : Fin D, ∑ β : Fin D,
      (minkowskiEta α α * minkowskiEta β β) *
        (emFieldStrength A α β y * emFieldStrength A α β y) := by
    ext y; rw [emFieldStrengthSq_eq_sum_diag]
  have hcd : ∀ α β : Fin D, ContDiff ℝ ∞ (fun y ↦ (minkowskiEta α α * minkowskiEta β β) *
      (emFieldStrength A α β y * emFieldStrength A α β y)) := fun α β ↦
    contDiff_const.mul ((contDiff_top_emFieldStrength hA α β).mul
      (contDiff_top_emFieldStrength hA α β))
  rw [hsq_eq, partialDeriv_sum ν Finset.univ fun α _ ↦
    (ContDiff.sum fun β _ ↦ hcd α β).differentiable (by simp) x]
  have h1 : ∀ α : Fin D,
      partialDeriv ν (fun y ↦ ∑ β : Fin D, (minkowskiEta α α * minkowskiEta β β) *
        (emFieldStrength A α β y * emFieldStrength A α β y)) x =
      2 * ∑ β : Fin D, emFieldStrengthUp A α β x * partialDeriv ν (emFieldStrength A α β) x := by
    intro α
    rw [partialDeriv_sum ν Finset.univ fun β _ ↦ (hcd α β).differentiable (by simp) x,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [partialDeriv_const_mul, partialDeriv_mul ν
      ((contDiff_top_emFieldStrength hA α β).differentiable (by simp) x)
      ((contDiff_top_emFieldStrength hA α β).differentiable (by simp) x),
      emFieldStrengthUp_eq]
    ring
  simp_rw [h1, ← Finset.mul_sum]

/-- Off-shell divergence of the Maxwell metric energy-momentum tensor:
`∂_μ \mathcal{J}_ν^μ = -∑_χ (δL_m / δA_χ) F_{νχ}`. -/
theorem spacetimeDiv_maxwellMetricCurrent_eq {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (fun μ y ↦ maxwellMetricCurrent A μ ν y) x =
      -∑ χ : Fin D, eulerLagrangeExpr maxwellLagrangianJet A χ x * emFieldStrength A ν χ x := by
  rw [spacetimeDiv_apply]
  have hμ : ∀ μ : Fin D,
      partialDeriv μ (fun y ↦ maxwellMetricCurrent A μ ν y) x =
        (if μ = ν then (1 / 4 : ℝ) * partialDeriv ν (emFieldStrengthSq A) x else 0) -
          ∑ χ : Fin D,
            (partialDeriv μ (emFieldStrengthUp A μ χ) x * emFieldStrength A ν χ x +
              emFieldStrengthUp A μ χ x * partialDeriv μ (emFieldStrength A ν χ) x) := by
    intro μ
    have hrew : (fun y ↦ maxwellMetricCurrent A μ ν y) = fun y ↦
        (1 / 4 : ℝ) * emFieldStrengthSq A y * (if μ = ν then 1 else 0) -
          ∑ χ : Fin D, emFieldStrengthUp A μ χ y * emFieldStrength A ν χ y :=
      funext fun y ↦ maxwellMetricCurrent_eq A μ ν y
    rw [hrew, partialDeriv_sub μ
      (((contDiff_const.mul (contDiff_top_emFieldStrengthSq hA)).mul
        contDiff_const).differentiable (by simp) x)
      ((ContDiff.sum fun χ _ ↦ (contDiff_top_emFieldStrengthUp hA μ χ).mul
        (contDiff_top_emFieldStrength hA ν χ)).differentiable (by simp) x)]
    congr 1
    · by_cases hμν : μ = ν
      · subst hμν; simp only [↓reduceIte, mul_one]
        exact partialDeriv_const_mul μ (1 / 4 : ℝ) (emFieldStrengthSq A) x
      · simp [hμν]
    · rw [partialDeriv_sum μ Finset.univ fun χ _ ↦
        ((contDiff_top_emFieldStrengthUp hA μ χ).mul
          (contDiff_top_emFieldStrength hA ν χ)).differentiable (by simp) x]
      refine Finset.sum_congr rfl fun χ _ ↦ partialDeriv_mul μ
        ((contDiff_top_emFieldStrengthUp hA μ χ).differentiable (by simp) x)
        ((contDiff_top_emFieldStrength hA ν χ).differentiable (by simp) x)
  have hbianchi :
      (∑ μ : Fin D, ∑ χ : Fin D,
          emFieldStrengthUp A μ χ x * partialDeriv ν (emFieldStrength A μ χ) x) =
        2 * ∑ μ : Fin D, ∑ χ : Fin D,
          emFieldStrengthUp A μ χ x * partialDeriv μ (emFieldStrength A ν χ) x := by
    have hpt : ∀ μ χ : Fin D,
        emFieldStrengthUp A μ χ x * partialDeriv ν (emFieldStrength A μ χ) x =
          -(emFieldStrengthUp A μ χ x * partialDeriv μ (emFieldStrength A χ ν) x) -
            emFieldStrengthUp A μ χ x * partialDeriv χ (emFieldStrength A ν μ) x := by
      intro μ χ
      have hb := emFieldStrength_bianchi hA ν μ χ x
      have hval : partialDeriv ν (emFieldStrength A μ χ) x =
          -partialDeriv μ (emFieldStrength A χ ν) x -
            partialDeriv χ (emFieldStrength A ν μ) x := by linarith
      rw [hval]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have ht1 :
        (∑ μ : Fin D, ∑ χ : Fin D,
            emFieldStrengthUp A μ χ x * partialDeriv μ (emFieldStrength A χ ν) x) =
          -(∑ μ : Fin D, ∑ χ : Fin D,
            emFieldStrengthUp A μ χ x * partialDeriv μ (emFieldStrength A ν χ) x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      have hfun : emFieldStrength A χ ν = fun y ↦ -emFieldStrength A ν χ y :=
        funext fun y ↦ emFieldStrength_antisymm A χ ν y
      rw [hfun, partialDeriv_fun_neg]; ring
    have ht2 :
        (∑ μ : Fin D, ∑ χ : Fin D,
            emFieldStrengthUp A μ χ x * partialDeriv χ (emFieldStrength A ν μ) x) =
          -(∑ μ : Fin D, ∑ χ : Fin D,
            emFieldStrengthUp A μ χ x * partialDeriv μ (emFieldStrength A ν χ) x) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [emFieldStrengthUp_antisymm A μ χ x]; ring
    rw [ht1, ht2]; ring
  have hel :
      (∑ μ : Fin D, ∑ χ : Fin D,
          partialDeriv μ (emFieldStrengthUp A μ χ) x * emFieldStrength A ν χ x) =
        ∑ χ : Fin D, eulerLagrangeExpr maxwellLagrangianJet A χ x * emFieldStrength A ν χ x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [← Finset.sum_mul, eulerLagrangeExpr_maxwellLagrangianJet]
  simp_rw [hμ, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]
  rw [partialDeriv_emFieldStrengthSq hA ν x, hbianchi, hel]; ring

/-- **On-Shell Conservation of `\mathcal{J}_ν^μ`**: whenever `A` satisfies Maxwell's equations
(`IsOnShell maxwellLagrangianJet A`), the metric stress-energy tensor is divergence-free. -/
theorem spacetimeDiv_maxwellMetricCurrent_eq_zero_of_isOnShell {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (hon : IsOnShell maxwellLagrangianJet A) (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (fun μ y ↦ maxwellMetricCurrent A μ ν y) x = 0 := by
  rw [spacetimeDiv_maxwellMetricCurrent_eq hA ν x]; simp [hon _ x]

/-- **On-Shell Conservation of `j_ν^μ`**: whenever `A` satisfies Maxwell's equations
(`IsOnShell maxwellLagrangianJet A`), the canonical stress-energy tensor is divergence-free
because it differs from `\mathcal{J}_ν^μ` by an off-shell divergence-free superpotential term. -/
theorem spacetimeDiv_maxwellCanonicalCurrent_eq_zero_of_isOnShell {D : ℕ}
    {A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hA : ∀ α, ContDiff ℝ ∞ (A α))
    (hon : IsOnShell maxwellLagrangianJet A) (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (fun μ y ↦ maxwellCanonicalCurrent A μ ν y) x = 0 := by
  have hfun : (fun μ y ↦ maxwellCanonicalCurrent A μ ν y) = fun μ y ↦
      maxwellMetricCurrent A μ ν y -
        spacetimeDiv (fun χ z ↦ maxwellSuperpotential A μ χ ν z) y := by
    ext μ y
    rw [maxwell_canonical_eq_metric_decomposition hA μ ν y, hon μ y, mul_zero, sub_zero]
  rw [hfun, spacetimeDiv_sub
    (fun μ ↦ (contDiff_top_maxwellMetricCurrent hA μ ν).differentiable (by simp) x)
    (fun μ ↦ (contDiff_top_spacetimeDiv fun χ ↦
      contDiff_top_maxwellSuperpotential hA μ χ ν).differentiable (by simp) x),
    spacetimeDiv_maxwellMetricCurrent_eq_zero_of_isOnShell hA hon ν x,
    spacetimeDiv_maxwellSuperpotential_eq_zero hA ν x, sub_zero]

/-! ### 5. Non-Vacuous `D = 4` Minkowski Electromagnetic Configurations -/

section MaxwellWitness

private noncomputable def coordProj4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private theorem fin4_cases (μ : Fin 4) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by
  rcases μ with ⟨k, hk⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    [left; (right; left); (right; right; left); (right; right; right)] <;> rfl

/-- Smooth `D = 4` electrostatic-dipole potential `A_0 = x_1^2 / 2 + 1`, `A_1 = A_2 = A_3 = 0`. -/
private noncomputable def dipolePotential (α : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  if α = 0 then (x 1) ^ 2 / 2 + 1 else 0

private theorem contDiff_top_dipolePotential (α : Fin 4) :
    ContDiff ℝ ∞ (dipolePotential α) := by
  by_cases hα : α = 0
  · subst hα
    have hfun : dipolePotential 0 = fun y ↦ (coordProj4 1 y) ^ 2 / 2 + 1 := by
      ext y; simp only [dipolePotential, ↓reduceIte]; rfl
    rw [hfun]; exact (((coordProj4 1).contDiff.pow 2).div_const 2).add contDiff_const
  · rw [show dipolePotential α = fun _ ↦ 0 from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    exact contDiff_const

private theorem partialDeriv_dipolePotential (μ α : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    partialDeriv μ (dipolePotential α) x = if α = 0 ∧ μ = 1 then x 1 else 0 := by
  by_cases hα : α = 0
  · subst hα
    have hfun : dipolePotential 0 = fun y ↦
        (1 / 2 : ℝ) * (coordProj4 1 y * coordProj4 1 y) + 1 := by
      ext y; simp only [dipolePotential, ↓reduceIte]; change _ = (1 / 2 : ℝ) * (y 1 * y 1) + 1
      ring
    have hsq : DifferentiableAt ℝ (fun y ↦ coordProj4 1 y * coordProj4 1 y) x :=
      (coordProj4 1).differentiableAt.mul (coordProj4 1).differentiableAt
    rw [hfun, partialDeriv_add μ (hsq.const_mul (1 / 2 : ℝ)) (differentiableAt_const 1),
      partialDeriv_const, add_zero, partialDeriv_const_mul,
      partialDeriv_mul μ (coordProj4 1).differentiableAt (coordProj4 1).differentiableAt]
    change (1 / 2 : ℝ) * (partialDeriv μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) x * x 1 +
      x 1 * partialDeriv μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) x) = _
    rw [partialDeriv_coord]; by_cases hμ : μ = 1
    · simp [hμ]; ring
    · simp [hμ]
  · rw [show dipolePotential α = 0 from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hα, partialDeriv_zero]
    simp [hα]

/-- **Non-Vacuous Off-Shell Witness (`D = 4`)**: on the smooth `4D` Minkowski electrostatic
configuration `dipolePotential`, `F_{10} ≠ 0`, `\mathcal{J}_0^0 ≠ 0`, `j_0^0 ≠ 0`,
`δL_m / δA_0 ≠ 0`, `\mathcal{S}_0^{01} ≠ 0`, and the Belinfante decomposition holds. -/
theorem maxwell_dipole_nonvacuous :
    ∃ (A : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ) (x : EuclideanSpace ℝ (Fin 4)),
      (∀ α, ContDiff ℝ ∞ (A α)) ∧
      emFieldStrength A 1 0 x ≠ 0 ∧
      maxwellMetricCurrent A 0 0 x ≠ 0 ∧
      maxwellCanonicalCurrent A 0 0 x ≠ 0 ∧
      maxwellSuperpotential A 0 1 0 x ≠ 0 ∧
      eulerLagrangeExpr maxwellLagrangianJet A 0 x ≠ 0 ∧
      maxwellCanonicalCurrent A 0 0 x =
        maxwellMetricCurrent A 0 0 x -
          A 0 x * eulerLagrangeExpr maxwellLagrangianJet A 0 x -
          spacetimeDiv (fun χ y ↦ maxwellSuperpotential A 0 χ 0 y) x := by
  let x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  have hx1 : x 1 = 1 := by simp [x]
  have hF : ∀ μ ν y, emFieldStrength dipolePotential μ ν y =
      if μ = 1 ∧ ν = 0 then y 1 else if μ = 0 ∧ ν = 1 then -y 1 else 0 := by
    intro μ ν y
    rw [emFieldStrength_apply, partialDeriv_dipolePotential, partialDeriv_dipolePotential]
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp
  have hFup : ∀ μ ν y, emFieldStrengthUp dipolePotential μ ν y =
      if μ = 1 ∧ ν = 0 then -y 1 else if μ = 0 ∧ ν = 1 then y 1 else 0 := by
    intro μ ν y; rw [emFieldStrengthUp_eq, hF]
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp [minkowskiEta]
  have hFsq : emFieldStrengthSq dipolePotential x = -2 := by
    rw [emFieldStrengthSq_eq_sum_mul_up]; simp_rw [hF, hFup]
    simp [Fin.sum_univ_four, hx1]; norm_num
  refine ⟨dipolePotential, x, contDiff_top_dipolePotential, ?_, ?_, ?_, ?_, ?_,
    maxwell_canonical_eq_metric_decomposition contDiff_top_dipolePotential 0 0 x⟩
  · rw [hF 1 0 x, hx1]; norm_num
  · rw [maxwellMetricCurrent_eq, hFsq]; simp_rw [hF, hFup]; simp [hx1]; norm_num
  · rw [maxwellCanonicalCurrent_eq, hFsq]; simp_rw [hFup, partialDeriv_dipolePotential]
    simp [hx1]
  · rw [maxwellSuperpotential_apply, hFup]; simp [dipolePotential, hx1]; norm_num
  · rw [eulerLagrangeExpr_maxwellLagrangianJet, Fin.sum_univ_four]
    have h01 : partialDeriv 1 (emFieldStrengthUp dipolePotential 1 0) x = -1 := by
      have heq : emFieldStrengthUp dipolePotential 1 0 =
          fun y : EuclideanSpace ℝ (Fin 4) ↦ -y 1 := by ext y; simp [hFup]
      rw [heq, partialDeriv_fun_neg, partialDeriv_coord]; simp
    have h0z : ∀ μ : Fin 4, μ ≠ 1 → emFieldStrengthUp dipolePotential μ 0 = 0 := fun μ hμ ↦ by
      ext y; simp [hFup, hμ]
    simp only [Fin.isValue, h01, h0z 0 (by decide), h0z 2 (by decide), h0z 3 (by decide),
      partialDeriv_zero]; norm_num

/-- Smooth `D = 4` Minkowski transverse electromagnetic plane wave
`A_1(x) = sin(x_0 - x_3)`, `A_0 = A_2 = A_3 = 0`. -/
private noncomputable def planeWavePotential (α : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  if α = 1 then Real.sin (x 0 - x 3) else 0

private theorem contDiff_top_planeWavePotential (α : Fin 4) :
    ContDiff ℝ ∞ (planeWavePotential α) := by
  by_cases hα : α = 1
  · subst hα
    have hfun : planeWavePotential 1 = fun y ↦ Real.sin (coordProj4 0 y - coordProj4 3 y) := by
      ext y; simp only [planeWavePotential, ↓reduceIte]; rfl
    rw [hfun]; exact Real.contDiff_sin.comp ((coordProj4 0).contDiff.sub (coordProj4 3).contDiff)
  · rw [show planeWavePotential α = fun _ ↦ 0 from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    exact contDiff_const

private theorem partialDeriv_planeWavePotential (μ α : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    partialDeriv μ (planeWavePotential α) x =
      if α = 1 then
        (if μ = 0 then Real.cos (x 0 - x 3)
         else if μ = 3 then -Real.cos (x 0 - x 3) else 0)
      else 0 := by
  by_cases hα : α = 1
  · subst hα
    have hlin := (coordProj4 0 - coordProj4 3).hasFDerivAt (x := x)
    have hderiv := (Real.hasDerivAt_sin (x 0 - x 3)).comp_hasFDerivAt x hlin
    have heq : planeWavePotential 1 = Real.sin ∘ ⇑(coordProj4 0 - coordProj4 3) := by
      ext y; simp only [planeWavePotential, ↓reduceIte]; rfl
    rw [heq, partialDeriv_apply, hderiv.fderiv]
    change Real.cos (x 0 - x 3) *
        (EuclideanSpace.single μ (1 : ℝ) 0 - EuclideanSpace.single μ (1 : ℝ) 3) = _
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
  · rw [show planeWavePotential α = 0 from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hα, partialDeriv_zero]
    simp [hα]

/-- **Non-Vacuous On-Shell Plane-Wave Witness (`D = 4`)**: `planeWavePotential` solves the free
Maxwell equations `IsOnShell maxwellLagrangianJet` everywhere, while carrying non-zero field
strength `F_{01}`, energy density `\mathcal{J}_0^0 = j_0^0`, and superpotential
`\mathcal{S}_1^{01}`. -/
theorem maxwell_planeWave_nonvacuous :
    ∃ (A : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ) (x : EuclideanSpace ℝ (Fin 4)),
      (∀ α, ContDiff ℝ ∞ (A α)) ∧
      IsOnShell maxwellLagrangianJet A ∧
      emFieldStrength A 0 1 x ≠ 0 ∧
      maxwellMetricCurrent A 0 0 x ≠ 0 ∧
      maxwellCanonicalCurrent A 0 0 x ≠ 0 ∧
      maxwellSuperpotential A 0 1 1 x ≠ 0 ∧
      spacetimeDiv (fun μ y ↦ maxwellMetricCurrent A μ 0 y) x = 0 ∧
      spacetimeDiv (fun μ y ↦ maxwellCanonicalCurrent A μ 0 y) x = 0 := by
  let x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (Real.pi / 4)
  have hx0 : x 0 = Real.pi / 4 := by simp [x]
  have hx3 : x 3 = 0 := by simp [x]
  have hF : ∀ μ ν y, emFieldStrength planeWavePotential μ ν y =
      if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 3) then Real.cos (y 0 - y 3)
      else if (μ = 1 ∧ ν = 0) ∨ (μ = 3 ∧ ν = 1) then -Real.cos (y 0 - y 3)
      else 0 := by
    intro μ ν y
    rw [emFieldStrength_apply, partialDeriv_planeWavePotential, partialDeriv_planeWavePotential]
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp
  have hFup : ∀ μ ν y, emFieldStrengthUp planeWavePotential μ ν y =
      if (μ = 1 ∧ ν = 0) ∨ (μ = 1 ∧ ν = 3) then Real.cos (y 0 - y 3)
      else if (μ = 0 ∧ ν = 1) ∨ (μ = 3 ∧ ν = 1) then -Real.cos (y 0 - y 3)
      else 0 := by
    intro μ ν y; rw [emFieldStrengthUp_eq, hF]
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp [minkowskiEta]
  have hFsq : ∀ y, emFieldStrengthSq planeWavePotential y = 0 := by
    intro y; rw [emFieldStrengthSq_eq_sum_mul_up]; simp_rw [hF, hFup]; simp [Fin.sum_univ_four]
  have hcos_deriv : ∀ (μ : Fin 4) (y : EuclideanSpace ℝ (Fin 4)),
      partialDeriv μ (fun z : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (z 0 - z 3)) y =
        if μ = 0 then -Real.sin (y 0 - y 3)
        else if μ = 3 then Real.sin (y 0 - y 3) else 0 := by
    intro μ y
    have hlin := (coordProj4 0 - coordProj4 3).hasFDerivAt (x := y)
    have hderiv := (Real.hasDerivAt_cos (y 0 - y 3)).comp_hasFDerivAt y hlin
    have heq : (fun z : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (z 0 - z 3)) =
        Real.cos ∘ ⇑(coordProj4 0 - coordProj4 3) := by
      ext z; rfl
    rw [heq, partialDeriv_apply, hderiv.fderiv]
    change -Real.sin (y 0 - y 3) *
        (EuclideanSpace.single μ (1 : ℝ) 0 - EuclideanSpace.single μ (1 : ℝ) 3) = _
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
  have hFup_fn : ∀ a b : Fin 4, emFieldStrengthUp planeWavePotential a b =
      if (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 3) then fun z ↦ Real.cos (z 0 - z 3)
      else if (a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 1) then fun z ↦ -Real.cos (z 0 - z 3)
      else (0 : EuclideanSpace ℝ (Fin 4) → ℝ) := fun a b ↦ by
    ext z; simp only [hFup]; split_ifs <;> rfl
  have hon : IsOnShell maxwellLagrangianJet planeWavePotential := by
    intro μ y; rw [eulerLagrangeExpr_maxwellLagrangianJet, Fin.sum_univ_four]
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [hFup_fn, hcos_deriv]
  have hcos_ne : Real.cos (x 0 - x 3) ≠ 0 := by
    rw [hx0, hx3, sub_zero, Real.cos_pi_div_four]; positivity
  have hsin_ne : Real.sin (x 0 - x 3) ≠ 0 := by
    rw [hx0, hx3, sub_zero, Real.sin_pi_div_four]; positivity
  refine ⟨planeWavePotential, x, contDiff_top_planeWavePotential, hon, ?_, ?_, ?_, ?_,
    spacetimeDiv_maxwellMetricCurrent_eq_zero_of_isOnShell contDiff_top_planeWavePotential hon 0 x,
    spacetimeDiv_maxwellCanonicalCurrent_eq_zero_of_isOnShell
      contDiff_top_planeWavePotential hon 0 x⟩
  · rw [hF 0 1 x]; simpa using hcos_ne
  · rw [maxwellMetricCurrent_eq, hFsq x]; simp_rw [hF, hFup]; simpa using hcos_ne
  · rw [maxwellCanonicalCurrent_eq, hFsq x]; simp_rw [hFup, partialDeriv_planeWavePotential]
    simpa using hcos_ne
  · rw [maxwellSuperpotential_apply, hFup]; simpa [planeWavePotential] using ⟨hcos_ne, hsin_ne⟩

end MaxwellWitness

end Papers.arxiv_2508_10540
