module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiConcave
public import PaperLib.Analysis.PDE.PeriodicHamiltonJacobi.HopfLaxTorus
public import PaperLib.Analysis.PDE.PeriodicHamiltonJacobi.TorusSemiconcave

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Standing Assumptions, Periodic Semiconcavity Equivalences, and Viscosity Solutions

Standing hypotheses, Section 1.1 periodic semiconcavity equivalences, $L^1$ Hessian and
finite-difference gradient bounds, $L^1$–$L^\infty$ interpolation on `fundamentalCube d` and
`UnitAddTorus (Fin d)`, and periodic Hamilton–Jacobi viscosity solution properties for
Alessio Basti and Fabio Camilli, *"$L^p$ error estimates for numerical approximation of convex
Hamilton–Jacobi equations"* (`arXiv:2512.24051v2`, `Basti_Camilli_accepted.tex`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Standing assumptions**: `IsPaperHamiltonian`, `IsConvexC1Hamiltonian`, `IsPaperInitialDatum`,
  `IsPaperPotential`, `IsSemiconcavePotential`, closed-ball Lipschitz/gradient bounds, and
  positive-dimensional joint non-vacuity witness `standingAssumptions_jointly_inhabited_fin1`.
- **Periodic semiconcavity and BV Hessian bounds**: `IsPeriodicSemiconcave`, `IsTorusSemiconcave`,
  `equivdefsemicon`, `bound_hessian`, and `finite_difference_l1_grad_bound`.
- **Interpolation and convexity preservation**: `eLpNorm_fundamentalCube_le_of_l1_linf`,
  `eLpNorm_unitAddTorus_le_of_l1_linf`, `isPeriodicSemiConcaveDiff_min`,
  `isPeriodicSemiConcaveInterp_min`, and `isPeriodicSemiConcaveDiff_convex_comb`.
- **Periodic viscosity solutions and pointwise PDE at differentiability points**:
  `IsForwardHJViscositySolution`, `isForwardHJViscositySolution_hopfLaxConvex`,
  `IsForwardHJViscositySolution.eq_hopfLaxConvex`, and
  `deriv_add_eq_zero_of_isEvolutiveHJSolutionOn_of_differentiableAt`.

## Source correspondence

- `Basti_Camilli_accepted.tex` (`arXiv:2512.24051v2`):
  - Section 1.1 Definition 1.1: `IsPeriodicSemiconcave`, `IsTorusSemiconcave`.
  - Section 1.1 Lemma 1.2: `equivdefsemicon` (aligning the constant to `2 * C` for Definition 1.1's
    normalization; see `README.md#formalization-notes`).
  - Section 1.1 Lemma 1.3: `bound_hessian`.
  - Standing assumptions `(H1)`, `(H2)`, `(G1)`, `(V1)`:
    `IsPaperHamiltonian`, `IsPaperInitialDatum`, `IsSemiconcavePotential`, `IsPaperPotential`.
  - Section 2 Lemma 2.5: `finite_difference_l1_grad_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Asymptotics ContinuousLinearMap Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal Pointwise
  RealInnerProductSpace

/-! ### Standing Assumption Predicates and Closed-Ball Regularity Bounds -/

section StandingAssumptions

variable {d : ℕ}

/-- Convexity, `C²` smoothness, and coercivity at infinity for a Hamiltonian
`H : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def IsPaperHamiltonian (H : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 H ∧ ConvexOn ℝ Set.univ H ∧
    Tendsto H (cocompact (EuclideanSpace ℝ (Fin d))) atTop

lemma isPaperHamiltonian_def (H : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPaperHamiltonian H = (ContDiff ℝ 2 H ∧ ConvexOn ℝ Set.univ H ∧
      Tendsto H (cocompact (EuclideanSpace ℝ (Fin d))) atTop) := by
  rw [IsPaperHamiltonian]

@[simp, grind =] lemma isPaperHamiltonian_iff {H : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPaperHamiltonian H ↔ ContDiff ℝ 2 H ∧ ConvexOn ℝ Set.univ H ∧
      Tendsto H (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  rw [isPaperHamiltonian_def]

lemma IsPaperHamiltonian.contDiff {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) : ContDiff ℝ 2 H := hH.1

lemma IsPaperHamiltonian.continuous {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) : Continuous H := hH.1.continuous

lemma IsPaperHamiltonian.convexOn {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) : ConvexOn ℝ Set.univ H := hH.2.1

lemma IsPaperHamiltonian.coercive {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) :
    Tendsto H (cocompact (EuclideanSpace ℝ (Fin d))) atTop := hH.2.2

/-- A convex `C¹` Hamiltonian on `EuclideanSpace ℝ (Fin d)`. -/
def IsConvexC1Hamiltonian (H : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 H ∧ ConvexOn ℝ Set.univ H

lemma isConvexC1Hamiltonian_def (H : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConvexC1Hamiltonian H = (ContDiff ℝ 1 H ∧ ConvexOn ℝ Set.univ H) := by
  rw [IsConvexC1Hamiltonian]

@[simp, grind =] lemma isConvexC1Hamiltonian_iff {H : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsConvexC1Hamiltonian H ↔ ContDiff ℝ 1 H ∧ ConvexOn ℝ Set.univ H := by
  rw [isConvexC1Hamiltonian_def]

lemma IsPaperHamiltonian.toIsConvexC1Hamiltonian {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) : IsConvexC1Hamiltonian H :=
  ⟨hH.1.of_le (by norm_num), hH.2.1⟩

/-- The gradient of any `C¹` function on `EuclideanSpace ℝ (Fin d)` is uniformly bounded on every
closed ball. -/
theorem exists_bound_gradient_closedBall {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ 1 H) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ closedBall x₀ R, ‖gradient H p‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hH.continuous_gradient one_ne_zero).continuousOn
  exact ⟨max M 0, le_max_right M 0, fun p hp ↦ (hM p hp).trans (le_max_left M 0)⟩

/-- Any `C¹` function on `EuclideanSpace ℝ (Fin d)` is Lipschitz on every closed ball. -/
theorem exists_lipschitzOnWith_closedBall {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ 1 H) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K H (closedBall x₀ R) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_gradient_closedBall hH x₀ R
  refine ⟨M.toNNReal, (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun p _ ↦ (hH.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt) fun p hp ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM0,
    ← TauCeti.norm_gradient_eq_norm_fderiv]
  exact hM p hp

/-- The gradient of any `C²` function on `EuclideanSpace ℝ (Fin d)` is Lipschitz on every closed
ball. -/
theorem exists_lipschitzOnWith_gradient_closedBall {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ 2 H) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (gradient H) (closedBall x₀ R) := by
  have hcd1 : ContDiff ℝ 1 (gradient H) := hH.gradient_right (m := 1) (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hcd1.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨(max M 0).toNNReal,
    (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun p _ ↦ (hcd1.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt)
      fun p hp ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
  exact (hM p hp).trans (le_max_left M 0)

lemma IsPaperHamiltonian.exists_bound_gradient_closedBall {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ closedBall x₀ R, ‖gradient H p‖ ≤ M :=
  Papers.arxiv_2512_24051.exists_bound_gradient_closedBall
    (hH.contDiff.of_le (by norm_num)) x₀ R

lemma IsPaperHamiltonian.exists_lipschitzOnWith_closedBall {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K H (closedBall x₀ R) :=
  Papers.arxiv_2512_24051.exists_lipschitzOnWith_closedBall
    (hH.contDiff.of_le (by norm_num)) x₀ R

lemma IsPaperHamiltonian.exists_lipschitzOnWith_gradient_closedBall
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : IsPaperHamiltonian H)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (gradient H) (closedBall x₀ R) :=
  Papers.arxiv_2512_24051.exists_lipschitzOnWith_gradient_closedBall hH.contDiff x₀ R

lemma IsPaperHamiltonian.exists_isMinOn_univ {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) :
    ∃ p₀ : EuclideanSpace ℝ (Fin d), IsMinOn H Set.univ p₀ :=
  Dynamics.exists_isMinOn_univ_of_convexOn_cocompact hH.convexOn hH.coercive

/-- Initial-datum regularity: `g : EuclideanSpace ℝ (Fin d) → ℝ` is `ℤ^d`-periodic,
`Kg`-Lipschitz, and `Cg`-semiconcave in the interpolation sense. -/
def IsPaperInitialDatum (Kg Cg : ℝ≥0) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Dynamics.IsLatticePeriodic g ∧ LipschitzWith Kg g ∧
    Dynamics.IsPeriodicSemiConcaveInterp (Cg : ℝ) g

lemma isPaperInitialDatum_def (Kg Cg : ℝ≥0) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPaperInitialDatum Kg Cg g = (Dynamics.IsLatticePeriodic g ∧ LipschitzWith Kg g ∧
      Dynamics.IsPeriodicSemiConcaveInterp (Cg : ℝ) g) := by
  rw [IsPaperInitialDatum]

@[simp, grind =] lemma isPaperInitialDatum_iff {Kg Cg : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPaperInitialDatum Kg Cg g ↔ Dynamics.IsLatticePeriodic g ∧ LipschitzWith Kg g ∧
      Dynamics.IsPeriodicSemiConcaveInterp (Cg : ℝ) g := by
  rw [isPaperInitialDatum_def]

lemma IsPaperInitialDatum.isLatticePeriodic {Kg Cg : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPaperInitialDatum Kg Cg g) : Dynamics.IsLatticePeriodic g := hg.1

lemma IsPaperInitialDatum.lipschitzWith {Kg Cg : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPaperInitialDatum Kg Cg g) : LipschitzWith Kg g := hg.2.1

lemma IsPaperInitialDatum.continuous {Kg Cg : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPaperInitialDatum Kg Cg g) : Continuous g := hg.2.1.continuous

lemma IsPaperInitialDatum.isPeriodicSemiConcaveInterp {Kg Cg : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsPaperInitialDatum Kg Cg g) :
    Dynamics.IsPeriodicSemiConcaveInterp (Cg : ℝ) g := hg.2.2

lemma IsPaperInitialDatum.isPeriodicSemiConcaveDiff {Kg Cg : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsPaperInitialDatum Kg Cg g) :
    Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ)) g :=
  (Dynamics.isPeriodicSemiConcaveInterp_iff_diff hg.continuous).mp hg.2.2

/-- Periodic Lipschitz potential `V : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def IsPaperPotential (Kv : ℝ≥0) (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Dynamics.IsLatticePeriodic V ∧ LipschitzWith Kv V

lemma isPaperPotential_def (Kv : ℝ≥0) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPaperPotential Kv V = (Dynamics.IsLatticePeriodic V ∧ LipschitzWith Kv V) := by
  rw [IsPaperPotential]

@[simp, grind =] lemma isPaperPotential_iff {Kv : ℝ≥0} {V : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPaperPotential Kv V ↔ Dynamics.IsLatticePeriodic V ∧ LipschitzWith Kv V := by
  rw [isPaperPotential_def]

lemma IsPaperPotential.isLatticePeriodic {Kv : ℝ≥0} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsPaperPotential Kv V) : Dynamics.IsLatticePeriodic V := hV.1

lemma IsPaperPotential.lipschitzWith {Kv : ℝ≥0} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsPaperPotential Kv V) : LipschitzWith Kv V := hV.2

lemma IsPaperPotential.continuous {Kv : ℝ≥0} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsPaperPotential Kv V) : Continuous V := hV.2.continuous

/-- Periodic Lipschitz and `Cv`-semiconcave potential `V : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def IsSemiconcavePotential (Kv : ℝ≥0) (Cv : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Dynamics.IsLatticePeriodic V ∧ LipschitzWith Kv V ∧
    Dynamics.IsPeriodicSemiConcaveDiff Cv V

lemma isSemiconcavePotential_def (Kv : ℝ≥0) (Cv : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSemiconcavePotential Kv Cv V = (Dynamics.IsLatticePeriodic V ∧ LipschitzWith Kv V ∧
      Dynamics.IsPeriodicSemiConcaveDiff Cv V) := by
  rw [IsSemiconcavePotential]

@[simp, grind =] lemma isSemiconcavePotential_iff {Kv : ℝ≥0} {Cv : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSemiconcavePotential Kv Cv V ↔ Dynamics.IsLatticePeriodic V ∧ LipschitzWith Kv V ∧
      Dynamics.IsPeriodicSemiConcaveDiff Cv V := by
  rw [isSemiconcavePotential_def]

lemma IsSemiconcavePotential.toIsPaperPotential {Kv : ℝ≥0} {Cv : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : IsSemiconcavePotential Kv Cv V) :
    IsPaperPotential Kv V := ⟨hV.1, hV.2.1⟩

lemma IsSemiconcavePotential.isPeriodicSemiConcaveDiff {Kv : ℝ≥0} {Cv : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : IsSemiconcavePotential Kv Cv V) :
    Dynamics.IsPeriodicSemiConcaveDiff Cv V := hV.2.2

/-- Construct `IsSemiconcavePotential` from continuity and `IsPeriodicSemiConcaveDiff`. -/
theorem IsSemiconcavePotential.of_isPeriodicSemiConcaveDiff {Cv : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_cont : Continuous V)
    (hV : Dynamics.IsPeriodicSemiConcaveDiff Cv V) :
    IsSemiconcavePotential (Real.toNNReal (Real.sqrt d * (max Cv 0 / 2))) Cv V :=
  ⟨hV.1, Dynamics.lipschitzWith_of_isPeriodicSemiConcaveDiff hV_cont hV, hV⟩

/-- The quadratic kinetic Hamiltonian `p ↦ (1 / 2) * ‖p‖ ^ 2` satisfies `IsPaperHamiltonian`. -/
theorem isPaperHamiltonian_half_norm_sq :
    IsPaperHamiltonian (fun p : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) := by
  refine ⟨contDiff_const.mul (contDiff_norm_sq ℝ), ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩,
    ?_⟩
  · have h1 := norm_add_sq_real (a • p) (b • q)
    have h2 := norm_sub_sq_real p q
    simp only [norm_smul, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      mul_pow] at h1
    have hsub : b = 1 - a := eq_sub_of_add_eq' hab
    subst hsub
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg ha hb, sq_nonneg ‖p - q‖]
  · refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) ?_
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop

/-- `Dynamics.periodicCosWitness` satisfies `IsPaperInitialDatum` with constants `1 / 2`. -/
theorem isPaperInitialDatum_periodicCosWitness :
    IsPaperInitialDatum (Real.toNNReal (1 / 2)) (Real.toNNReal (1 / 2))
      Dynamics.periodicCosWitness := by
  have hsc : Dynamics.IsPeriodicSemiConcaveInterp ((Real.toNNReal (1 / 2) : ℝ≥0) : ℝ)
      Dynamics.periodicCosWitness := by
    simpa [Real.coe_toNNReal] using Dynamics.isPeriodicSemiConcaveInterp_periodicCosWitness
  exact ⟨Dynamics.isLatticePeriodic_periodicCosWitness,
    by simpa using Dynamics.lipschitzWith_of_isPeriodicSemiConcaveInterp hsc, hsc⟩

/-- `Dynamics.periodicCosWitness` satisfies `IsSemiconcavePotential` with constants `1 / 2, 1`. -/
theorem isSemiconcavePotential_periodicCosWitness :
    IsSemiconcavePotential (Real.toNNReal (1 / 2)) 1 Dynamics.periodicCosWitness := by
  simpa using IsSemiconcavePotential.of_isPeriodicSemiConcaveDiff
    Dynamics.contDiff_periodicCosWitness.continuous
    Dynamics.isPeriodicSemiConcaveDiff_periodicCosWitness

/-- Joint intended-domain non-vacuity of the standing assumptions in positive dimension `d = 1`. -/
theorem standingAssumptions_jointly_inhabited_fin1 :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → ℝ) (g V : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsPaperHamiltonian H ∧
        IsPaperInitialDatum (Real.toNNReal (1 / 2)) (Real.toNNReal (1 / 2)) g ∧
        IsSemiconcavePotential (Real.toNNReal (1 / 2)) 1 V ∧
        H ≠ 0 ∧ g ≠ 0 ∧ V ≠ 0 := by
  refine ⟨fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2, Dynamics.periodicCosWitness,
    Dynamics.periodicCosWitness, isPaperHamiltonian_half_norm_sq,
    isPaperInitialDatum_periodicCosWitness, isSemiconcavePotential_periodicCosWitness,
    ?_, ?_, ?_⟩ <;> intro h0
  · have h1 := congrFun h0 (EuclideanSpace.single 0 1)
    simp [PiLp.norm_single] at h1
  · have h1 := congrFun h0 0; simp [Dynamics.periodicCosWitness_apply] at h1
  · have h1 := congrFun h0 0; simp [Dynamics.periodicCosWitness_apply] at h1

end StandingAssumptions

/-! ### Periodic Semiconcavity Equivalences, BV Hessian Bound, and Finite Differences -/

section SemiconcavityEquivalence

variable {d : ℕ}

/-- Periodic interpolation semiconcavity of `u : EuclideanSpace ℝ (Fin d) → ℝ` with constant `C`,
matching `Dynamics.IsPeriodicSemiConcaveInterp C u`. -/
def IsPeriodicSemiconcave (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Dynamics.IsPeriodicSemiConcaveInterp C u

lemma isPeriodicSemiconcave_def (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPeriodicSemiconcave C u = Dynamics.IsPeriodicSemiConcaveInterp C u := by
  rw [IsPeriodicSemiconcave]

@[simp, grind =] lemma isPeriodicSemiconcave_iff {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPeriodicSemiconcave C u ↔ Dynamics.IsPeriodicSemiConcaveInterp C u := by
  rw [isPeriodicSemiconcave_def]

/-- Semiconcavity on the flat torus `UnitAddTorus (Fin d)` via periodic pullback along
`Dynamics.toUnitAddTorus`. -/
def IsTorusSemiconcave (C : ℝ) (u : UnitAddTorus (Fin d) → ℝ) : Prop :=
  IsPeriodicSemiconcave C (u ∘ Dynamics.toUnitAddTorus)

lemma isTorusSemiconcave_def (C : ℝ) (u : UnitAddTorus (Fin d) → ℝ) :
    IsTorusSemiconcave C u = IsPeriodicSemiconcave C (u ∘ Dynamics.toUnitAddTorus) := by
  rw [IsTorusSemiconcave]

@[simp, grind =] lemma isTorusSemiconcave_iff {C : ℝ} {u : UnitAddTorus (Fin d) → ℝ} :
    IsTorusSemiconcave C u ↔ IsPeriodicSemiconcave C (u ∘ Dynamics.toUnitAddTorus) := by
  rw [isTorusSemiconcave_def]

theorem isPeriodicSemiconcave_iff_diff {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) :
    IsPeriodicSemiconcave C u ↔ Dynamics.IsPeriodicSemiConcaveDiff (2 * C) u :=
  Dynamics.isPeriodicSemiConcaveInterp_iff_diff hu_cont

theorem isPeriodicSemiconcave_iff_isSemiConcaveOn {C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPeriodicSemiconcave C u ↔
      Dynamics.IsLatticePeriodic u ∧ TauCeti.IsSemiConcaveOn (2 * C) Set.univ u :=
  Dynamics.isPeriodicSemiConcaveInterp_iff_isSemiConcaveOn

private lemma continuous_inner_hessian_integral {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s : ℝ ↦
      ∫ r in (-s)..s, fderiv ℝ (fun y ↦ fderiv ℝ φ y v) (x + r • v) v) := by
  have hcd1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y v) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcont2 : Continuous (fun r : ℝ ↦
      fderiv ℝ (fun y ↦ fderiv ℝ φ y v) (x + r • v) v) :=
    ((hcd1.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have heq : (fun s : ℝ ↦
        ∫ r in (-s)..s, fderiv ℝ (fun y ↦ fderiv ℝ φ y v) (x + r • v) v) =
      fun s ↦ fderiv ℝ φ (x + s • v) v - fderiv ℝ φ (x - s • v) v := funext fun s ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ fderiv ℝ φ (x + r • v) v)
      (fun r _ ↦ by
        simpa only [Function.comp_def] using
          (hcd1.differentiable one_ne_zero (x + r • v)).hasFDerivAt.comp_hasDerivAt r
            (by simpa only [one_smul] using ((hasDerivAt_id' r).smul_const v).const_add x))
      (hcont2.intervalIntegrable (-s) s)
    simpa [neg_smul, sub_eq_add_neg] using h
  rw [heq]
  have hc1 : Continuous (fun s : ℝ ↦ fderiv ℝ φ (x + s • v) v) :=
    ((hφ.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  exact hc1.sub (((hφ.continuous_fderiv (by norm_num)).comp
    (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const)

private lemma symm_second_diff_eq_double_intervalIntegral {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    φ (x + t • v) + φ (x - t • v) - 2 * φ x =
      ∫ s in (0 : ℝ)..t, ∫ r in (-s)..s,
        fderiv ℝ (fun y ↦ fderiv ℝ φ y v) (x + r • v) v := by
  let ψ : ℝ → ℝ := fun r ↦ φ (x + r • v)
  let ψ' : ℝ → ℝ := fun r ↦ fderiv ℝ φ (x + r • v) v
  let ψ'' : ℝ → ℝ := fun r ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y v) (x + r • v) v
  have hcd1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y v) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd1 (r : ℝ) : HasDerivAt ψ (ψ' r) r := by
    simpa only [Function.comp_def] using
      (hφ.differentiable (by norm_num) (x + r • v)).hasFDerivAt.comp_hasDerivAt r
        (by simpa only [one_smul] using ((hasDerivAt_id' r).smul_const v).const_add x)
  have hd1_neg (r : ℝ) : HasDerivAt (fun s : ℝ ↦ φ (x - s • v)) (-ψ' (-r)) r := by
    have h := (hφ.differentiable (by norm_num) (x - r • v)).hasFDerivAt.comp_hasDerivAt r
      (by simpa only [one_smul, zero_sub] using
        (hasDerivAt_const r x).fun_sub ((hasDerivAt_id' r).smul_const v))
    simpa only [ψ', Function.comp_def, map_neg, ← sub_eq_add_neg, neg_smul] using h
  have hd2 (r : ℝ) : HasDerivAt ψ' (ψ'' r) r := by
    simpa only [Function.comp_def] using
      (hcd1.differentiable one_ne_zero (x + r • v)).hasFDerivAt.comp_hasDerivAt r
        (by simpa only [one_smul] using ((hasDerivAt_id' r).smul_const v).const_add x)
  have hcont1 : Continuous ψ' :=
    ((hφ.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hcont2 : Continuous ψ'' :=
    ((hcd1.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hstep1 : ψ t + φ (x - t • v) - 2 * φ x = ∫ s in (0 : ℝ)..t, (ψ' s - ψ' (-s)) := by
    have h0 : ψ 0 + φ (x - (0 : ℝ) • v) = 2 * φ x := by
      simp only [ψ, zero_smul, add_zero, sub_zero]; ring
    rw [← h0]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by simpa only [Function.comp_def, Pi.sub_apply] using
        ((hd1 s).add (hd1_neg s)).congr_deriv (by ring))
      ((hcont1.sub (hcont1.comp continuous_neg)).intervalIntegrable 0 t)).symm
  have hstep2 (s : ℝ) : ψ' s - ψ' (-s) = ∫ r in (-s)..s, ψ'' r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd2 r)
      (hcont2.intervalIntegrable (-s) s)).symm
  simpa only [ψ, ψ', ψ'', ← hstep2] using hstep1

private lemma tendsto_symm_second_diff_div_sq {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ (φ (x + t • v) + φ (x - t • v) - 2 * φ x) / t ^ 2) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x v)) := by
  let ψ'' : ℝ → ℝ := fun r ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y v) (x + r • v) v
  have hcd1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y v) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcont2 : Continuous ψ'' :=
    ((hcd1.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hψ0 : ψ'' 0 = fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x v := by simp [ψ'']
  rw [← hψ0, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hcont2.continuousAt (x := 0)) (ε / 2)
    (div_pos hε zero_lt_two)
  refine ⟨δ, hδ, fun {t} ht htd ↦ ?_⟩
  have ht_pos : 0 < t := ht
  have htd' : |t| < δ := by simpa [Real.dist_eq, sub_zero] using htd
  have hdiff := symm_second_diff_eq_double_intervalIntegral hφ x v t
  have hconst : ψ'' 0 * t ^ 2 = ∫ s in (0 : ℝ)..t, ∫ _r in (-s)..s, ψ'' 0 := by
    have hin (s : ℝ) : ∫ _r in (-s)..s, ψ'' 0 = ψ'' 0 * (2 * s) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    simp_rw [hin, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2)
      (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]; ring
  have hsub : φ (x + t • v) + φ (x - t • v) - 2 * φ x - ψ'' 0 * t ^ 2 =
      ∫ s in (0 : ℝ)..t, ∫ r in (-s)..s, (ψ'' r - ψ'' 0) := by
    rw [hdiff, hconst, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun s _ ↦ (intervalIntegral.integral_sub
        (hcont2.intervalIntegrable (-s) s) intervalIntegrable_const).symm
    · exact (continuous_inner_hessian_integral hφ x v).intervalIntegrable 0 t
    · have : (fun s : ℝ ↦ ∫ _r in (-s)..s, ψ'' 0) = fun s ↦ ψ'' 0 * (2 * s) := funext fun s ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [this]; exact Continuous.intervalIntegrable (by fun_prop) 0 t
  have hin_abs : ∀ s ∈ Set.Icc 0 t,
      ‖∫ r in (-s)..s, (ψ'' r - ψ'' 0)‖ ≤ (ε / 2) * (2 * s) := fun s hs ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
        fun r hr ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le (by linarith [hs.1])] at hr
      have hr_abs : |r| ≤ t := abs_le.mpr ⟨by linarith [hs.2, hr.1], by linarith [hs.2, hr.2]⟩
      have hr_dist : dist r 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        exact hr_abs.trans_lt (by rwa [abs_of_pos ht_pos] at htd')
      simpa [Real.dist_eq] using (hδ_ball hr_dist).le
    · rw [sub_neg_eq_add, two_mul, abs_of_nonneg (add_nonneg hs.1 hs.1)]
  have hcont_sub : Continuous (fun s : ℝ ↦ ∫ r in (-s)..s, (ψ'' r - ψ'' 0)) := by
    have h2 : (fun s : ℝ ↦ ∫ r in (-s)..s, (ψ'' r - ψ'' 0)) =
        fun s ↦ (∫ r in (-s)..s, ψ'' r) - ψ'' 0 * (2 * s) := funext fun s ↦ by
      rw [intervalIntegral.integral_sub (hcont2.intervalIntegrable (-s) s)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; ring_nf
    rw [h2]; exact (continuous_inner_hessian_integral hφ x v).sub (by fun_prop)
  have hbd : |∫ s in (0 : ℝ)..t, ∫ r in (-s)..s, (ψ'' r - ψ'' 0)| ≤ (ε / 2) * t ^ 2 := by
    have h0 : ∫ s in (0 : ℝ)..t, (ε / 2) * (2 * s) = (ε / 2) * t ^ 2 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2)
          (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
          (Continuous.intervalIntegrable (by fun_prop) 0 t)]; ring
    rw [← Real.norm_eq_abs, ← h0]
    refine (intervalIntegral.norm_integral_le_integral_norm ht_pos.le).trans ?_
    exact intervalIntegral.integral_mono_on ht_pos.le (hcont_sub.norm.intervalIntegrable 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ hin_abs s hs
  rw [Real.dist_eq, show (φ (x + t • v) + φ (x - t • v) - 2 * φ x) / t ^ 2 - ψ'' 0 =
      (φ (x + t • v) + φ (x - t • v) - 2 * φ x - ψ'' 0 * t ^ 2) / t ^ 2 by
      field_simp [ht_pos.ne'], abs_div, abs_of_pos (sq_pos_of_pos ht_pos), hsub]
  exact ((div_le_div_of_nonneg_right hbd (sq_nonneg t)).trans_eq
    (mul_div_cancel_right₀ _ (sq_pos_of_pos ht_pos).ne')).trans_lt (half_lt_self hε)

/-- Directional second-derivative upper bound `D² u(x)(v, v) ≤ C * ‖v‖ ^ 2` for any `C²` function
satisfying `Dynamics.IsPeriodicSemiConcaveDiff C u`. -/
theorem hessian_bilin_le_of_isPeriodicSemiConcaveDiff {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hu : Dynamics.IsPeriodicSemiConcaveDiff C u)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v ≤ C * ‖v‖ ^ 2 := by
  refine le_of_tendsto (tendsto_symm_second_diff_div_sq hu_cd x v) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h1 := hu.2 x (t • v)
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at h1
  exact (div_le_iff₀ (sq_pos_of_pos ht)).mpr (by linarith)

/-- Directional second-derivative upper bound `D² u(x)(v, v) ≤ (2 * C) * ‖v‖ ^ 2` for any `C²`
function satisfying `IsPeriodicSemiconcave C u`. -/
theorem hessian_bilin_le_of_isPeriodicSemiconcave {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hu : IsPeriodicSemiconcave C u) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v ≤ (2 * C) * ‖v‖ ^ 2 :=
  hessian_bilin_le_of_isPeriodicSemiConcaveDiff hu_cd
    ((isPeriodicSemiconcave_iff_diff hu_cd.continuous).mp hu) x v

/-- Equivalence between `Dynamics.IsPeriodicSemiConcaveDiff C u` and the distributional Hessian
upper bound `D² u ≤ C I_d` against nonnegative compactly supported `C²` test functions for
continuous `ℤ^d`-periodic functions `u`. -/
theorem isPeriodicSemiConcaveDiff_iff_distributionalHessian {C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_per : Dynamics.IsLatticePeriodic u)
    (hu_cont : Continuous u) :
    Dynamics.IsPeriodicSemiConcaveDiff C u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∀ x, 0 ≤ φ x) → ∀ v : EuclideanSpace ℝ (Fin d),
          ∫ x, u x * fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x v ≤ C * ‖v‖ ^ 2 * ∫ x, φ x := by
  constructor
  · intro hu_diff φ hφ_cd hφ_cpt hφ_nonneg v
    let B0 : Set (EuclideanSpace ℝ (Fin d)) := closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖v‖
    let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport φ + B0
    have hK_cpt : IsCompact K := hφ_cpt.isCompact.add (isCompact_closedBall 0 ‖v‖)
    let K' : Set (EuclideanSpace ℝ (Fin d)) := K + B0
    have hK'_cpt : IsCompact K' := hK_cpt.add (isCompact_closedBall 0 ‖v‖)
    have hcd1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y v) :=
      (hφ_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hcont2 : Continuous (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z v) y v) :=
      (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨Mu, hMu⟩ := hK_cpt.exists_bound_of_continuousOn hu_cont.continuousOn
    obtain ⟨Md2, hMd2⟩ := hK'_cpt.exists_bound_of_continuousOn hcont2.continuousOn
    let M : ℝ := max Mu 0 * max Md2 0
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := Set.indicator K (fun _ ↦ M)
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (C := M) (hs := hK_cpt.measure_lt_top.ne)).integrable_indicator
        hK_cpt.measurableSet
    let tseq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have htseq_pos (n : ℕ) : 0 < tseq n := by positivity
    have htseq_le (n : ℕ) : tseq n ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have htseq_lim : Tendsto tseq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), Eventually.of_forall htseq_pos⟩
    let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
      u x * ((φ (x + tseq n • v) + φ (x - tseq n • v) - 2 * φ x) / (tseq n) ^ 2)
    have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) volume :=
      (hu_cont.mul ((((hφ_cd.continuous.comp (continuous_id.add continuous_const)).add
        (hφ_cd.continuous.comp (continuous_id.sub continuous_const))).sub
        (continuous_const.mul hφ_cd.continuous)).div_const _)).aestronglyMeasurable
    have hF_bd (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hxK : x ∈ K
      · simp only [bound, Set.indicator_of_mem hxK]
        have hsub : ∀ s ∈ Set.Icc (0 : ℝ) (tseq n),
            |∫ r in (-s)..s, fderiv ℝ (fun y ↦ fderiv ℝ φ y v) (x + r • v) v| ≤
              max Md2 0 * (2 * s) := fun s hs ↦ by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max Md2 0)
              fun r hr ↦ ?_).trans_eq ?_
          · rw [Set.uIoc_of_le (by linarith [hs.1])] at hr
            have hmem : x + r • v ∈ K' := Set.add_mem_add hxK (mem_closedBall_zero_iff.mpr <| by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
                ⟨by linarith [hr.1, hs.2, htseq_le n], by linarith [hr.2, hs.2, htseq_le n]⟩))
            simpa only [Real.norm_eq_abs] using (hMd2 (x + r • v) hmem).trans (le_max_left Md2 0)
          · rw [sub_neg_eq_add, two_mul, abs_of_nonneg (add_nonneg hs.1 hs.1)]
        have htot : |φ (x + tseq n • v) + φ (x - tseq n • v) - 2 * φ x| ≤
            max Md2 0 * (tseq n) ^ 2 := by
          rw [symm_second_diff_eq_double_intervalIntegral hφ_cd x v (tseq n), ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_integral_norm (htseq_pos n).le).trans ?_
          refine (intervalIntegral.integral_mono_on (htseq_pos n).le
            ((continuous_inner_hessian_integral hφ_cd x v).norm.intervalIntegrable 0 (tseq n))
            (Continuous.intervalIntegrable (by fun_prop) 0 (tseq n)) hsub).trans_eq ?_
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2)
              (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
              (Continuous.intervalIntegrable (by fun_prop) 0 (tseq n))]; ring
        have hu_le : |u x| ≤ max Mu 0 := (hMu x hxK).trans (le_max_left Mu 0)
        rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos (htseq_pos n))]
        exact (mul_le_mul hu_le (div_le_div_of_nonneg_right htot (sq_nonneg _)) (by positivity)
          (le_max_right Mu 0)).trans_eq (by
            rw [mul_div_cancel_right₀ _ (sq_pos_of_pos (htseq_pos n)).ne'])
      · simp only [bound, Set.indicator_of_notMem hxK]
        have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ hxK <| by
          simpa [B0] using Set.add_mem_add hx
            (mem_closedBall_self (x := (0 : EuclideanSpace ℝ (Fin d))) (norm_nonneg v))
        have h1 : φ (x + tseq n • v) = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ hxK <| by
          refine ⟨x + tseq n • v, hx, -(tseq n • v), ?_, by simp⟩
          rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg (htseq_pos n).le]
          exact mul_le_of_le_one_left (norm_nonneg v) (htseq_le n)
        have h2 : φ (x - tseq n • v) = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ hxK <| by
          refine ⟨x - tseq n • v, hx, tseq n • v, ?_, by simp⟩
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (htseq_pos n).le]
          exact mul_le_of_le_one_left (norm_nonneg v) (htseq_le n)
        simp [F, h0, h1, h2]
    have hF_ae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F n x) atTop
        (𝓝 (u x * fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x v)) :=
      Eventually.of_forall fun x ↦ tendsto_const_nhds.mul
        ((tendsto_symm_second_diff_div_sq hφ_cd x v).comp htseq_lim)
    have hF_step (n : ℕ) : ∫ x, F n x ≤ C * ‖v‖ ^ 2 * ∫ x, φ x := by
      have hi0 : Integrable (fun x ↦ u x * φ x) volume :=
        (hu_cont.mul hφ_cd.continuous).integrable_of_hasCompactSupport hφ_cpt.mul_left
      have hi_p : Integrable (fun x ↦ u x * φ (x + tseq n • v)) volume :=
        (hu_cont.mul (hφ_cd.continuous.comp
          (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
            ((hφ_cpt.comp_homeomorph (Homeomorph.addRight (tseq n • v))).mul_left)
      have hi_m : Integrable (fun x ↦ u x * φ (x - tseq n • v)) volume :=
        (hu_cont.mul (hφ_cd.continuous.comp
          (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
            ((hφ_cpt.comp_homeomorph (Homeomorph.subRight (tseq n • v))).mul_left)
      have heq_p : ∫ x, u x * φ (x + tseq n • v) = ∫ x, u (x - tseq n • v) * φ x := by
        simpa [sub_add_cancel] using (integral_sub_right_eq_self
          (fun y ↦ u y * φ (y + tseq n • v)) (tseq n • v)).symm
      have heq_m : ∫ x, u x * φ (x - tseq n • v) = ∫ x, u (x + tseq n • v) * φ x := by
        simpa [add_sub_cancel_right] using (integral_add_right_eq_self
          (fun y ↦ u y * φ (y - tseq n • v)) (tseq n • v)).symm
      have hi_u_p : Integrable (fun x ↦ u (x + tseq n • v) * φ x) volume :=
        ((hu_cont.comp (continuous_id.add continuous_const)).mul
          hφ_cd.continuous).integrable_of_hasCompactSupport hφ_cpt.mul_left
      have hi_u_m : Integrable (fun x ↦ u (x - tseq n • v) * φ x) volume :=
        ((hu_cont.comp (continuous_id.sub continuous_const)).mul
          hφ_cd.continuous).integrable_of_hasCompactSupport hφ_cpt.mul_left
      have hrew : ∫ x, F n x =
          ∫ x, ((u (x + tseq n • v) + u (x - tseq n • v) - 2 * u x) / (tseq n) ^ 2) * φ x := by
        have hF_eq : F n = fun x ↦ (tseq n ^ 2)⁻¹ • (u x * φ (x + tseq n • v) +
            u x * φ (x - tseq n • v) - 2 * (u x * φ x)) := funext fun x ↦ by
          simp only [F, smul_eq_mul]; ring
        have hG_eq : (fun x ↦ ((u (x + tseq n • v) + u (x - tseq n • v) - 2 * u x) /
            (tseq n) ^ 2) * φ x) = fun x ↦ (tseq n ^ 2)⁻¹ • (u (x + tseq n • v) * φ x +
            u (x - tseq n • v) * φ x - 2 * (u x * φ x)) := funext fun x ↦ by
          simp only [smul_eq_mul]; ring
        rw [hF_eq, hG_eq, integral_smul, integral_smul,
          integral_sub (f := fun x ↦ u x * φ (x + tseq n • v) + u x * φ (x - tseq n • v))
            (g := fun x ↦ 2 * (u x * φ x)) (hi_p.add hi_m) (hi0.const_mul 2),
          integral_add (f := fun x ↦ u x * φ (x + tseq n • v))
            (g := fun x ↦ u x * φ (x - tseq n • v)) hi_p hi_m,
          integral_sub (f := fun x ↦ u (x + tseq n • v) * φ x + u (x - tseq n • v) * φ x)
            (g := fun x ↦ 2 * (u x * φ x)) (hi_u_p.add hi_u_m) (hi0.const_mul 2),
          integral_add (f := fun x ↦ u (x + tseq n • v) * φ x)
            (g := fun x ↦ u (x - tseq n • v) * φ x) hi_u_p hi_u_m,
          heq_p, heq_m, add_comm (∫ x, u (x - tseq n • v) * φ x)]
      rw [hrew, ← integral_const_mul]
      refine integral_mono (((hi_u_p.add hi_u_m).sub (hi0.const_mul 2)).div_const (tseq n ^ 2)
        |>.congr (Eventually.of_forall fun x ↦ by
          simp only [Pi.sub_apply, Pi.add_apply]; ring))
        ((hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cpt).const_mul _) fun x ↦ ?_
      have hdiff_x := hu_diff.2 x (tseq n • v)
      rw [norm_smul, Real.norm_of_nonneg (htseq_pos n).le, mul_pow] at hdiff_x
      exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (sq_pos_of_pos (htseq_pos n))).mpr (by linarith)) (hφ_nonneg x)
    exact le_of_tendsto (tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd
      hF_ae) (Eventually.of_forall hF_step)
  · intro hdist
    refine ⟨hu_per, fun x y ↦ ?_⟩
    have h_moll : ∀ n : ℕ, ∀ z v : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fun w ↦ fderiv ℝ (Dynamics.periodicMollify u n) w v) z v ≤ C * ‖v‖ ^ 2 := by
      intro n z v
      let ρ := (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).normed
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
      have hρ_cd2 : ContDiff ℝ 2 ρ :=
        (ContDiffBump.contDiff_normed _).of_le (WithTop.coe_le_coe.mpr le_top)
      have hρ_cpt : HasCompactSupport ρ := ContDiffBump.hasCompactSupport_normed _
      have hm_eq : Dynamics.periodicMollify u n = u ⋆[(lsmul ℝ ℝ).flip, volume] ρ := by
        rw [Dynamics.periodicMollify_def, convolution_flip]
      rw [hm_eq, hρ_cpt.fderiv_fderiv_convolution_right_apply _ hu_cont.locallyIntegrable hρ_cd2]
      let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ρ (z - w)
      have hφ_cd : ContDiff ℝ 2 φ := hρ_cd2.comp (contDiff_const.sub contDiff_id)
      have hφ_cpt : HasCompactSupport φ :=
        hρ_cpt.comp_homeomorph ((Homeomorph.neg _).trans (Homeomorph.addLeft z))
      have hφ_nn : ∀ w, 0 ≤ φ w := fun w ↦ ContDiffBump.nonneg_normed _ _
      have hφ_int : ∫ w, φ w = 1 := by
        rw [integral_sub_left_eq_self ρ volume z, ContDiffBump.integral_normed]
      have hφ_d2 (w : EuclideanSpace ℝ (Fin d)) :
          fderiv ℝ (fun w' ↦ fderiv ℝ φ w' v) w v =
            fderiv ℝ (fun w' ↦ fderiv ℝ ρ w' v) (z - w) v := by
        have h1 : (fun w' ↦ fderiv ℝ φ w' v) = fun w' ↦ -fderiv ℝ ρ (z - w') v := funext fun w' ↦ by
          have hsub : HasFDerivAt (fun x ↦ z - x)
              (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) w' :=
            ((hasFDerivAt_const (𝕜 := ℝ) z w').fun_sub (hasFDerivAt_id (𝕜 := ℝ) w')).congr_fderiv
              (ContinuousLinearMap.ext fun u ↦ by simp)
          have hcomp : HasFDerivAt (fun x ↦ ρ (z - x))
              ((fderiv ℝ ρ (z - w')).comp
                (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) w' := by
            simpa only [Function.comp_def] using
              ((hρ_cd2.differentiable (by norm_num) (z - w')).hasFDerivAt).comp w' hsub
          change fderiv ℝ (fun x ↦ ρ (z - x)) w' v = _
          rw [hcomp.fderiv]; simp
        rw [h1]
        have hcd_rho1 : ContDiff ℝ 1 (fun w' ↦ fderiv ℝ ρ w' v) :=
          (hρ_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
        have hsub : HasFDerivAt (fun x ↦ z - x)
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) w :=
          ((hasFDerivAt_const (𝕜 := ℝ) z w).fun_sub (hasFDerivAt_id (𝕜 := ℝ) w)).congr_fderiv
            (ContinuousLinearMap.ext fun u ↦ by simp)
        have hcomp : HasFDerivAt (fun w' ↦ fderiv ℝ ρ (z - w') v)
            ((fderiv ℝ (fun w' ↦ fderiv ℝ ρ w' v) (z - w)).comp
              (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) w := by
          simpa only [Function.comp_def] using
            ((hcd_rho1.differentiable one_ne_zero (z - w)).hasFDerivAt).comp w hsub
        rw [show (fun w' ↦ -fderiv ℝ ρ (z - w') v) = -(fun w' ↦ fderiv ℝ ρ (z - w') v) from rfl,
          fderiv_neg, hcomp.fderiv]
        simp
      have heq_conv : (u ⋆[(lsmul ℝ ℝ).flip, volume] fun w ↦ fderiv ℝ (fun w' ↦ fderiv ℝ ρ w' v)
          w v) z = ∫ w, u w * fderiv ℝ (fun w' ↦ fderiv ℝ φ w' v) w v := by
        simp only [convolution_def, flip_apply, lsmul_apply, smul_eq_mul]
        refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [← hφ_d2 w, mul_comm]
      rw [heq_conv]
      exact (hdist φ hφ_cd hφ_cpt hφ_nn v).trans_eq (by rw [hφ_int, mul_one])
    have h_moll_diff (n : ℕ) :
        Dynamics.periodicMollify u n (x + y) + Dynamics.periodicMollify u n (x - y) -
          2 * Dynamics.periodicMollify u n x ≤ C * ‖y‖ ^ 2 := by
      have hm_cd2 : ContDiff ℝ 2 (Dynamics.periodicMollify u n) :=
        (Dynamics.contDiff_periodicMollify hu_cont n).of_le (WithTop.coe_le_coe.mpr le_top)
      have hbase : Dynamics.periodicMollify u n (x + y) + Dynamics.periodicMollify u n (x - y) -
          2 * Dynamics.periodicMollify u n x ≤
          ∫ s in (0 : ℝ)..1, ∫ r in (-s)..s,
            fderiv ℝ (fun w ↦ fderiv ℝ (Dynamics.periodicMollify u n) w y) (x + r • y) y := by
        simpa only [one_smul] using
          (symm_second_diff_eq_double_intervalIntegral hm_cd2 x y 1).le
      refine hbase.trans ?_
      have hcd1 : ContDiff ℝ 1 (fun w ↦ fderiv ℝ (Dynamics.periodicMollify u n) w y) :=
        (hm_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      have hcont2 : Continuous (fun r : ℝ ↦
          fderiv ℝ (fun w ↦ fderiv ℝ (Dynamics.periodicMollify u n) w y) (x + r • y) y) :=
        ((hcd1.continuous_fderiv one_ne_zero).comp
          (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
      have hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (∫ r in (-s)..s, fderiv ℝ (fun w ↦ fderiv ℝ (Dynamics.periodicMollify u n) w y)
            (x + r • y) y) ≤ (C * ‖y‖ ^ 2) * (2 * s) := fun s hs ↦ by
        refine (intervalIntegral.integral_mono_on (by linarith [hs.1])
          (hcont2.intervalIntegrable (-s) s) intervalIntegrable_const
          fun r _ ↦ h_moll n (x + r • y) y).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      refine (intervalIntegral.integral_mono_on zero_le_one
        ((continuous_inner_hessian_integral hm_cd2 x y).intervalIntegrable 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) hsub).trans_eq ?_
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2)
          (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]; ring
    have htend := Dynamics.tendstoUniformly_periodicMollify hu_per hu_cont
    exact le_of_tendsto (((htend.tendsto_at (x + y)).add (htend.tendsto_at (x - y))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (htend.tendsto_at x)))
      (Eventually.of_forall h_moll_diff)

/-- Equivalence between `IsPeriodicSemiconcave C u`, symmetric second-difference semiconcavity
`Dynamics.IsPeriodicSemiConcaveDiff (2 * C) u`, and the distributional and Alexandrov a.e.
second-order upper bounds `D² u ≤ (2 * C) I_d` for continuous `ℤ^d`-periodic functions `u`. -/
theorem equivdefsemicon {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_per : Dynamics.IsLatticePeriodic u) (hu_cont : Continuous u) :
    (IsPeriodicSemiconcave C u ↔ Dynamics.IsPeriodicSemiConcaveDiff (2 * C) u) ∧
      (Dynamics.IsPeriodicSemiConcaveDiff (2 * C) u ↔
        (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
          (∀ x, 0 ≤ φ x) → ∀ v : EuclideanSpace ℝ (Fin d),
            ∫ x, u x * fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x v ≤ (2 * C) * ‖v‖ ^ 2 * ∫ x, φ x) ∧
        (∀ᵐ x ∂volume, DifferentiableAt ℝ u x ∧
          ∃ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
            A.IsSymmetric ∧
            (fun x' ↦ u x' - u x - ⟪gradient u x, x' - x⟫ -
              ⟪A (x' - x), x' - x⟫ / 2) =o[𝓝 x] (fun x' ↦ ‖x' - x‖ ^ 2) ∧
            ∀ v, ⟪A v, v⟫ ≤ (2 * C) * ‖v‖ ^ 2)) := by
  refine ⟨isPeriodicSemiconcave_iff_diff hu_cont, ?_⟩
  constructor
  · intro hu_diff
    refine ⟨(isPeriodicSemiConcaveDiff_iff_distributionalHessian hu_per hu_cont).mp hu_diff, ?_⟩
    have hsc := ((Dynamics.isPeriodicSemiConcaveDiff_iff_isSemiConcaveOn hu_cont).mp hu_diff).2
    filter_upwards [hsc.ae_existsUnique_isSymmetric_isLittleO (μ := volume) isOpen_univ] with x hx
    obtain ⟨hdx, A, ⟨hAsym, hApos, hAT⟩, -⟩ := hx (Set.mem_univ x)
    refine ⟨hdx, A, hAsym, hAT, fun v ↦ ?_⟩
    have hv := hApos.inner_nonneg_right v
    simp only [_root_.sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, sub_nonneg] at hv
    rwa [real_inner_comm] at hv
  · rintro ⟨hdist, -⟩
    exact (isPeriodicSemiConcaveDiff_iff_distributionalHessian hu_per hu_cont).mpr hdist

/-- Every `IsPeriodicSemiconcave C u` function is globally Lipschitz, has each coordinate partial
derivative in `BV(interior (fundamentalCube d))` with explicit total variation bound
`2 * d * max (2 * C) 0`, and satisfies the uniform $L^1$ Hessian bound on smooth periodic
mollifications. -/
theorem bound_hessian {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPeriodicSemiconcave C u) :
    LipschitzWith (Real.toNNReal (Real.sqrt d * max C 0)) u ∧
      (∀ i : Fin d, TauCeti.MemBV volume ⟨interior (Dynamics.fundamentalCube d), isOpen_interior⟩
        (EuclideanSpace.partialDeriv i u)) ∧
      (∀ i : Fin d, TauCeti.totalVariationOn volume
        ⟨interior (Dynamics.fundamentalCube d), isOpen_interior⟩
        (EuclideanSpace.partialDeriv i u) ≤ ENNReal.ofReal (2 * (d : ℝ) * max (2 * C) 0)) ∧
      (∀ n : ℕ, ∀ i j : Fin d,
        ∫ x in Dynamics.fundamentalCube d,
          |fderiv ℝ (fun y ↦ fderiv ℝ (Dynamics.periodicMollify u n) y
            (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)| ≤ 2 * max (2 * C) 0) := by
  have hu_cont := Dynamics.continuous_of_isPeriodicSemiConcaveInterp hu
  have hu_diff := (isPeriodicSemiconcave_iff_diff hu_cont).mp hu
  refine ⟨Dynamics.lipschitzWith_of_isPeriodicSemiConcaveInterp hu,
    fun i ↦ Dynamics.memBV_partialDeriv_of_isPeriodicSemiConcaveInterp hu i,
    fun i ↦ Dynamics.totalVariationOn_partialDeriv_le_of_isPeriodicSemiConcaveDiff
      hu_cont hu_diff i,
    fun n i j ↦ Dynamics.integral_abs_hessian_periodicMollify_le
      ((Dynamics.contDiff_periodicMollify hu_cont n).of_le (WithTop.coe_le_coe.mpr le_top))
      (hu_diff.periodicMollify hu_cont n) i j⟩

/-- Quantitative $L^1$ forward and backward finite-difference gradient bounds of order `h` for any
periodic semiconcave function `IsPeriodicSemiconcave C v` and step `0 < h`. -/
theorem finite_difference_l1_grad_bound {C : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsPeriodicSemiconcave C v) {h : ℝ} (hh : 0 < h) (i : Fin d) :
    (∫ x in Dynamics.fundamentalCube d,
        |Dynamics.coordFwdDiff i h v x - EuclideanSpace.partialDeriv i v x| ≤
      (2 * max (2 * C) 0) * h) ∧
    (∫ x in Dynamics.fundamentalCube d,
        |Dynamics.coordBwdDiff i h v x - EuclideanSpace.partialDeriv i v x| ≤
      (2 * max (2 * C) 0) * h) := by
  have hv_cont := Dynamics.continuous_of_isPeriodicSemiConcaveInterp hv
  have hv_diff := (isPeriodicSemiconcave_iff_diff hv_cont).mp hv
  exact ⟨by simpa [mul_assoc] using
      Dynamics.integral_abs_fwdDiff_sub_partialDeriv_le hv_cont hv_diff hh i,
    by simpa [mul_assoc] using
      Dynamics.integral_abs_bwdDiff_sub_partialDeriv_le hv_cont hv_diff hh i⟩

end SemiconcavityEquivalence

/-! ### Quantitative $L^p$ Interpolation and Semiconcavity Closure -/

section QuantitativeHelpers

variable {d : ℕ}

/-- $L^1$–$L^\infty$ interpolation on `fundamentalCube d`, valid uniformly for all exponents
`1 ≤ p ≤ ∞` (with `⊤.toReal⁻¹ = 0`). -/
theorem eLpNorm_fundamentalCube_le_of_l1_linf {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hf : AEStronglyMeasurable f (volume.restrict (Dynamics.fundamentalCube d)))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl1 : ∫ x in Dynamics.fundamentalCube d, |f x| ≤ A) (hlinf : ∀ x, |f x| ≤ B) :
    eLpNorm f p (volume.restrict (Dynamics.fundamentalCube d)) ≤
      ENNReal.ofReal (A ^ p.toReal⁻¹ * B ^ (1 - p.toReal⁻¹)) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    simp only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, sub_zero, Real.rpow_one, one_mul]
    exact (eLpNorm_le_of_ae_bound hf (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hlinf x)).trans_eq (by simp)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set q : ℝ := p.toReal
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top hf, eLpNorm'_eq_lintegral_eNorm]
  have hint_abs : IntegrableOn (fun x ↦ |f x|) (Dynamics.fundamentalCube d) volume :=
    (integrableOn_const (C := B) (hs := by
      rw [Dynamics.volume_fundamentalCube]; exact ENNReal.one_ne_top)).mono'
      (continuous_abs.comp_aestronglyMeasurable hf) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact hlinf x)
  have hpow_le : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖f x‖ₑ ^ q ≤ ENNReal.ofReal (B ^ (q - 1)) * ENNReal.ofReal |f x| := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hq_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hB _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit : |f x| ^ q = |f x| ^ (q - 1) * |f x| := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring,
        Real.rpow_add' (abs_nonneg (f x)) (by linarith : q - 1 + 1 ≠ 0), Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hlinf x) (sub_nonneg.mpr hq1)) (abs_nonneg _)
  calc
    (∫⁻ x in Dynamics.fundamentalCube d, ‖f x‖ₑ ^ q) ^ (1 / q)
      ≤ (∫⁻ x in Dynamics.fundamentalCube d,
          ENNReal.ofReal (B ^ (q - 1)) * ENNReal.ofReal |f x|) ^ (1 / q) := by
        gcongr with x; exact hpow_le x
    _ = (ENNReal.ofReal (B ^ (q - 1)) *
          ∫⁻ x in Dynamics.fundamentalCube d, ENNReal.ofReal |f x|) ^ (1 / q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = (ENNReal.ofReal (B ^ (q - 1)) *
          ENNReal.ofReal (∫ x in Dynamics.fundamentalCube d, |f x|)) ^ (1 / q) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    _ ≤ (ENNReal.ofReal (B ^ (q - 1)) * ENNReal.ofReal A) ^ (1 / q) := by
        gcongr
    _ = ENNReal.ofReal ((A * B ^ (q - 1)) ^ q⁻¹) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hB _), mul_comm (B ^ (q - 1)) A, one_div,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hB _))
            (inv_nonneg.mpr hq_pos.le)]
    _ = ENNReal.ofReal (A ^ q⁻¹ * B ^ (1 - q⁻¹)) := by
        congr 1
        rw [Real.mul_rpow hA (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
          show (q - 1) * q⁻¹ = 1 - q⁻¹ by field_simp [hq_pos.ne']]

/-- $L^1$–$L^\infty$ interpolation on `UnitAddTorus (Fin d)`, deduced from
`eLpNorm_fundamentalCube_le_of_l1_linf` via the torus-to-cube measure-preserving bridge. -/
theorem eLpNorm_unitAddTorus_le_of_l1_linf {g : UnitAddTorus (Fin d) → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hg : AEStronglyMeasurable g (volume : Measure (UnitAddTorus (Fin d))))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl1 : ∫ z : UnitAddTorus (Fin d), |g z| ≤ A) (hlinf : ∀ z, |g z| ≤ B) :
    eLpNorm g p (volume : Measure (UnitAddTorus (Fin d))) ≤
      ENNReal.ofReal (A ^ p.toReal⁻¹ * B ^ (1 - p.toReal⁻¹)) := by
  rw [Dynamics.eLpNorm_unitAddTorus_eq_eLpNorm_fundamentalCube]
  have hcomp_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      g (Dynamics.toUnitAddTorus x)) (volume.restrict (Dynamics.fundamentalCube d)) :=
    hg.comp_measurePreserving Dynamics.measurePreserving_toUnitAddTorus
  have hl1' : ∫ x in Dynamics.fundamentalCube d, |g (Dynamics.toUnitAddTorus x)| ≤ A := by
    simpa only [← Dynamics.integral_unitAddTorus_eq_integral_fundamentalCube (fun z ↦ |g z|)]
      using hl1
  exact eLpNorm_fundamentalCube_le_of_l1_linf hp hcomp_meas hA hB hl1' fun x ↦ hlinf _

/-- Pointwise minimum of two `IsPeriodicSemiConcaveDiff` functions is `IsPeriodicSemiConcaveDiff`
with constant `max C₁ C₂`. -/
theorem isPeriodicSemiConcaveDiff_min {C₁ C₂ : ℝ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Dynamics.IsPeriodicSemiConcaveDiff C₁ u)
    (hv : Dynamics.IsPeriodicSemiConcaveDiff C₂ v) :
    Dynamics.IsPeriodicSemiConcaveDiff (max C₁ C₂) (fun x ↦ min (u x) (v x)) := by
  refine ⟨fun x k ↦ ?_, fun x y ↦ ?_⟩
  · dsimp only; rw [hu.1 x k, hv.1 x k]
  · dsimp only
    rcases le_total (u x) (v x) with h | h
    · rw [min_eq_left h]
      calc min (u (x + y)) (v (x + y)) + min (u (x - y)) (v (x - y)) - 2 * u x
          ≤ u (x + y) + u (x - y) - 2 * u x :=
            by linarith [min_le_left (u (x + y)) (v (x + y)), min_le_left (u (x - y)) (v (x - y))]
        _ ≤ C₁ * ‖y‖ ^ 2 := hu.2 x y
        _ ≤ max C₁ C₂ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · rw [min_eq_right h]
      calc min (u (x + y)) (v (x + y)) + min (u (x - y)) (v (x - y)) - 2 * v x
          ≤ v (x + y) + v (x - y) - 2 * v x :=
            by linarith [min_le_right (u (x + y)) (v (x + y)), min_le_right (u (x - y)) (v (x - y))]
        _ ≤ C₂ * ‖y‖ ^ 2 := hv.2 x y
        _ ≤ max C₁ C₂ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Pointwise minimum of two `IsPeriodicSemiConcaveInterp` functions is
`IsPeriodicSemiConcaveInterp` with constant `max C₁ C₂`. -/
theorem isPeriodicSemiConcaveInterp_min {C₁ C₂ : ℝ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Dynamics.IsPeriodicSemiConcaveInterp C₁ u)
    (hv : Dynamics.IsPeriodicSemiConcaveInterp C₂ v) :
    Dynamics.IsPeriodicSemiConcaveInterp (max C₁ C₂) (fun x ↦ min (u x) (v x)) := by
  have huc := Dynamics.continuous_of_isPeriodicSemiConcaveInterp hu
  have hvc := Dynamics.continuous_of_isPeriodicSemiConcaveInterp hv
  rw [Dynamics.isPeriodicSemiConcaveInterp_iff_diff (huc.min hvc)]
  simpa only [mul_max_of_nonneg C₁ C₂ (by norm_num : (0 : ℝ) ≤ 2)] using
    isPeriodicSemiConcaveDiff_min ((Dynamics.isPeriodicSemiConcaveInterp_iff_diff huc).mp hu)
      ((Dynamics.isPeriodicSemiConcaveInterp_iff_diff hvc).mp hv)

/-- Convex combinations `(1 - θ) * u x + θ * v x` (`θ ∈ Icc 0 1`) preserve
`Dynamics.IsPeriodicSemiConcaveDiff C`. -/
theorem isPeriodicSemiConcaveDiff_convex_comb {C θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Dynamics.IsPeriodicSemiConcaveDiff C u)
    (hv : Dynamics.IsPeriodicSemiConcaveDiff C v) :
    Dynamics.IsPeriodicSemiConcaveDiff C (fun x ↦ (1 - θ) * u x + θ * v x) := by
  refine ⟨fun x k ↦ by dsimp only; rw [hu.1 x k, hv.1 x k], fun x y ↦ ?_⟩
  dsimp only
  have h1 := mul_le_mul_of_nonneg_left (hu.2 x y) (sub_nonneg.mpr hθ.2)
  have h2 := mul_le_mul_of_nonneg_left (hv.2 x y) hθ.1
  linarith

end QuantitativeHelpers

/-! ### Periodic Forward Hamilton–Jacobi Viscosity Solutions and Pointwise PDE -/

section ViscosityPDE

variable {d : ℕ}

/-- Periodic viscosity solution of the forward Cauchy problem
`∂_t u + H(Du) = 0` on `(0, T) × ℝ^d` with `ℤ^d`-periodicity and initial datum `u(0, ·) = g`. -/
def IsForwardHJViscositySolution (H g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (u t)) ∧
    (∀ x, u 0 x = g x) ∧
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ u

lemma isForwardHJViscositySolution_def (H g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsForwardHJViscositySolution H g T u =
      (ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (u t)) ∧
        (∀ x, u 0 x = g x) ∧
        TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ u) := by
  rw [IsForwardHJViscositySolution]

@[simp, grind =]
lemma isForwardHJViscositySolution_iff {H g : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsForwardHJViscositySolution H g T u ↔
      ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (u t)) ∧
        (∀ x, u 0 x = g x) ∧
        TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ u := by
  rw [isForwardHJViscositySolution_def]

/-- `Dynamics.hopfLaxConvex H g` is a periodic forward Hamilton–Jacobi viscosity solution on
`[0, T]` whenever `H` is convex and `g` is `ℤ^d`-periodic and Lipschitz. -/
theorem isForwardHJViscositySolution_hopfLaxConvex {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : ℝ≥0} (hH_conv : ConvexOn ℝ Set.univ H) (hg_per : Dynamics.IsLatticePeriodic g)
    (hg_lip : LipschitzWith K g) (T : ℝ) :
    IsForwardHJViscositySolution H g T (Dynamics.hopfLaxConvex H g) :=
  ⟨(Dynamics.continuousOn_hopfLaxConvex hH_conv hg_lip).mono
      (Set.prod_mono (fun _ ht ↦ ht.1) subset_rfl),
    fun t _ ↦ hg_per.hopfLaxConvex H t,
    Dynamics.hopfLaxConvex_zero H g,
    Dynamics.isEvolutiveHJSolutionOn_hopfLaxConvex hH_conv hg_lip T⟩

/-- Uniqueness and Hopf–Lax representation for periodic forward Hamilton–Jacobi viscosity
solutions on `[0, T]` (`0 < T`). -/
theorem IsForwardHJViscositySolution.eq_hopfLaxConvex {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : ℝ≥0} (hH_conv : ConvexOn ℝ Set.univ H) (hg_per : Dynamics.IsLatticePeriodic g)
    (hg_lip : LipschitzWith K g) {T : ℝ} (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsForwardHJViscositySolution H g T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (x : EuclideanSpace ℝ (Fin d)) :
    u t x = Dynamics.hopfLaxConvex H g t x :=
  Dynamics.eq_hopfLaxConvex_of_isEvolutiveHJSolutionOn hH_conv hg_per hg_lip hT
    hu.1 hu.2.1 hu.2.2.2 hu.2.2.1 t ht x

private lemma subsolution_at_differentiableAt {H : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ} (hH : Continuous (Function.uncurry H))
    {I : Set ℝ} (hI : IsOpen I) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (I ×ˢ Set.univ))
    (hu_sub : TauCeti.PDE.IsEvolutiveHJSubsolutionOn H I Set.univ u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (x₀ : EuclideanSpace ℝ (Fin d))
    (hdiff : DifferentiableAt ℝ (Function.uncurry u) (t₀, x₀)) :
    deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀) ≤ 0 := by
  let U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := Function.uncurry u
  let z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (t₀, x₀)
  let L : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fderiv ℝ U z₀
  let a₀ : ℝ := deriv (fun t ↦ u t x₀) t₀
  let p₀ : EuclideanSpace ℝ (Fin d) := gradient (u t₀) x₀
  have hdU : HasFDerivAt U L z₀ := hdiff.hasFDerivAt
  have hline_t : HasDerivAt (fun t : ℝ ↦ (t, x₀)) (1, (0 : EuclideanSpace ℝ (Fin d))) t₀ :=
    (hasDerivAt_id' t₀).prodMk (hasDerivAt_const t₀ x₀)
  have ha₀_eq : a₀ = L (1, 0) := by
    have hcomp : HasDerivAt (U ∘ fun t : ℝ ↦ (t, x₀)) (L (1, 0)) t₀ :=
      hdU.comp_hasDerivAt t₀ hline_t
    exact hcomp.deriv
  have hline_x : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (t₀, x))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x₀ :=
    ((hasFDerivAt_const (𝕜 := ℝ) t₀ x₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) x₀)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hp₀_inner (v : EuclideanSpace ℝ (Fin d)) : ⟪p₀, v⟫ = L (0, v) := by
    have hcomp : HasFDerivAt (U ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ (t₀, x))
        (L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀ :=
      hdU.comp x₀ hline_x
    have hfd : fderiv ℝ (u t₀) x₀ =
        L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := hcomp.fderiv
    rw [show p₀ = gradient (u t₀) x₀ from rfl, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      toDual_gradient, hfd]
    simp
  have hL_decomp (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      L (t - t₀, x - x₀) = (t - t₀) * a₀ + ⟪p₀, x - x₀⟫ := by
    have hsplit : ((t - t₀, x - x₀) : ℝ × EuclideanSpace ℝ (Fin d)) =
        (t - t₀) • (1, (0 : EuclideanSpace ℝ (Fin d))) + (0, x - x₀) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, ha₀_eq, hp₀_inner]
  by_contra hpos_goal
  push Not at hpos_goal
  set η : ℝ := (a₀ + H x₀ p₀) / 2
  have hη : 0 < η := half_pos hpos_goal
  obtain ⟨rH, hrH_pos, hrH_ball⟩ := Metric.continuousAt_iff.mp
    (hH.continuousAt (x := (x₀, p₀))) η hη
  let ε : ℝ := min (η / 2) (rH / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hη) (half_pos hrH_pos)
  have hε_le_η : ε ≤ η / 2 := min_le_left _ _
  have hε_lt_rH : ε < rH := (min_le_right _ _).trans_lt (half_lt_self hrH_pos)
  have ho := hdU.isLittleO.bound (div_pos hε_pos (by norm_num : (0 : ℝ) < 4))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht₀)
  obtain ⟨r₂, hr₂_pos, hr₂_ho⟩ := Metric.mem_nhds_iff.mp ho
  let δ : ℝ := min (min (r₁ / 2) (r₂ / 2)) (rH / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)) (half_pos hrH_pos)
  have hδ_lt_r₁ : δ < r₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt
    (half_lt_self hr₁_pos)
  have hδ_lt_r₂ : δ < r₂ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self hr₂_pos)
  have hδ_lt_rH : δ < rH := (min_le_right _ _).trans_lt (half_lt_self hrH_pos)
  have hIcc_sub : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ I := fun t ht ↦ hr₁_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Icc (t₀ - δ) (t₀ + δ) ×ˢ closedBall x₀ δ
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ δ)
  have hz₀_mem : z₀ ∈ K := ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hδ_pos.le⟩
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    u t₀ x₀ + ((t - t₀) * a₀ + ⟪p₀, x - x₀⟫) +
      (ε / (2 * δ)) * ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 2)
  have hψ_cd : ContDiff ℝ ∞ (Function.uncurry ψ) := by
    change ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      u t₀ x₀ + ((q.1 - t₀) * a₀ + ⟪p₀, q.2 - x₀⟫) +
        (ε / (2 * δ)) * ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2))
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ q.1 - t₀) :=
      contDiff_fst.sub contDiff_const
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ q.2 - x₀) :=
      contDiff_snd.sub contDiff_const
    exact (contDiff_const.add ((h1.mul contDiff_const).add
      ((innerSL ℝ p₀).contDiff.comp h2))).add
      (contDiff_const.mul ((h1.pow 2).add (h2.norm_sq ℝ)))
  have hdiff_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      U q - Function.uncurry ψ q) K :=
    (hu_cont.mono (Set.prod_mono hIcc_sub (subset_univ _))).sub hψ_cd.continuous.continuousOn
  obtain ⟨⟨t₁, x₁⟩, hmem₁, hmax₁⟩ := hK_cpt.exists_isMaxOn ⟨z₀, hz₀_mem⟩ hdiff_cont
  have hψ_z₀ : Function.uncurry ψ z₀ = U z₀ := by simp [ψ, U, z₀]
  have hge_zero : 0 ≤ U (t₁, x₁) - Function.uncurry ψ (t₁, x₁) := by
    have h : U z₀ - Function.uncurry ψ z₀ ≤ U (t₁, x₁) - Function.uncurry ψ (t₁, x₁) :=
      hmax₁ hz₀_mem
    rw [hψ_z₀, sub_self] at h
    exact h
  let R : ℝ := Real.sqrt ((t₁ - t₀) ^ 2 + ‖x₁ - x₀‖ ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (t₁ - t₀) ^ 2 + ‖x₁ - x₀‖ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have ht₁_abs : |t₁ - t₀| ≤ δ := abs_le.mpr ⟨by linarith [hmem₁.1.1], by linarith [hmem₁.1.2]⟩
  have hx₁_norm : ‖x₁ - x₀‖ ≤ δ := by simpa only [mem_closedBall, dist_eq_norm] using hmem₁.2
  have hdist_r₂ : dist (t₁, x₁) z₀ < r₂ := by
    rw [Prod.dist_eq]
    exact max_lt (by rw [Real.dist_eq]; exact ht₁_abs.trans_lt hδ_lt_r₂)
      (by rw [dist_eq_norm]; exact hx₁_norm.trans_lt hδ_lt_r₂)
  have ho₁ : ‖U (t₁, x₁) - U z₀ - L ((t₁, x₁) - z₀)‖ ≤ (ε / 4) * ‖(t₁, x₁) - z₀‖ :=
    hr₂_ho hdist_r₂
  have hnorm_prod_le : ‖(t₁, x₁) - z₀‖ ≤ R := by
    change ‖(t₁ - t₀, x₁ - x₀)‖ ≤ R
    rw [Prod.norm_def, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · rw [← Real.sqrt_sq (norm_nonneg (x₁ - x₀))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hU_bound : U (t₁, x₁) - u t₀ x₀ - ((t₁ - t₀) * a₀ + ⟪p₀, x₁ - x₀⟫) ≤ (ε / 4) * R := by
    have h1 : |U (t₁, x₁) - U z₀ - L ((t₁, x₁) - z₀)| ≤ (ε / 4) * ‖(t₁, x₁) - z₀‖ := by
      rwa [Real.norm_eq_abs] at ho₁
    have h2 : U (t₁, x₁) - U z₀ - L ((t₁, x₁) - z₀) ≤ (ε / 4) * R :=
      (le_abs_self _).trans (h1.trans
        (mul_le_mul_of_nonneg_left hnorm_prod_le (by positivity)))
    change U (t₁, x₁) - U z₀ - ((t₁ - t₀) * a₀ + ⟪p₀, x₁ - x₀⟫) ≤ (ε / 4) * R
    rwa [Prod.mk_sub_mk, hL_decomp t₁ x₁] at h2
  have hquad_ineq : (ε / (2 * δ)) * R ^ 2 ≤ (ε / 4) * R := by
    have hψ_val : Function.uncurry ψ (t₁, x₁) =
        u t₀ x₀ + ((t₁ - t₀) * a₀ + ⟪p₀, x₁ - x₀⟫) + (ε / (2 * δ)) * R ^ 2 := by
      simp only [Function.uncurry_apply_pair, ψ, hR_sq]
    linarith
  have hR_le_half : R ≤ δ / 2 := by
    rcases hR_nonneg.eq_or_lt with hR0 | hR_pos
    · linarith
    · have hdiv : (ε / (2 * δ)) * R ≤ ε / 4 := by
        nlinarith [sq R]
      have hmul := mul_le_mul_of_nonneg_left hdiv (div_nonneg (mul_nonneg zero_le_two hδ_pos.le)
        hε_pos.le)
      have hsimp1 : (2 * δ / ε) * ((ε / (2 * δ)) * R) = R := by
        field_simp [hε_pos.ne', hδ_pos.ne']
      have hsimp2 : (2 * δ / ε) * (ε / 4) = δ / 2 := by
        field_simp [hε_pos.ne']
        ring
      linarith
  have ht₁_half : |t₁ - t₀| ≤ δ / 2 := by
    calc |t₁ - t₀| = Real.sqrt ((t₁ - t₀) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ R := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      _ ≤ δ / 2 := hR_le_half
  have hx₁_half : ‖x₁ - x₀‖ ≤ δ / 2 := by
    calc ‖x₁ - x₀‖ = Real.sqrt (‖x₁ - x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ R := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      _ ≤ δ / 2 := hR_le_half
  have ht₁_Ioo : t₁ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := by
    rw [abs_le] at ht₁_half
    exact ⟨by linarith, by linarith⟩
  have hx₁_ball : x₁ ∈ ball x₀ δ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  let c : ℝ := U (t₁, x₁) - ψ t₁ x₁
  let φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ ψ t x + c
  have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (t₁, x₁) := by
    change ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ Function.uncurry ψ q + c)
      (t₁, x₁)
    exact ((hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).add contDiff_const).contDiffAt
  have hφ_touch : TauCeti.PDE.TouchesEvoFromAboveOn I Set.univ u φ t₁ x₁ := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨hIcc_sub (Set.Ioo_subset_Icc_self ht₁_Ioo), Set.mem_univ x₁, ?_, ?_⟩
    · simp [φ, c, U]
    · have hopen_mem : Set.Ioo (t₀ - δ) (t₀ + δ) ×ˢ ball x₀ δ ∈ 𝓝[I ×ˢ Set.univ] (t₁, x₁) :=
        nhdsWithin_le_nhds ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht₁_Ioo, hx₁_ball⟩)
      filter_upwards [hopen_mem] with q hq
      have hqK : q ∈ K := ⟨Set.Ioo_subset_Icc_self hq.1, ball_subset_closedBall hq.2⟩
      have hle : u q.1 q.2 - ψ q.1 q.2 ≤ u t₁ x₁ - ψ t₁ x₁ := hmax₁ hqK
      change u q.1 q.2 ≤ ψ q.1 q.2 + (u t₁ x₁ - ψ t₁ x₁)
      linarith
  have hd_φ : deriv (fun t ↦ φ t x₁) t₁ = a₀ + (ε / δ) * (t₁ - t₀) := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t - t₀) * a₀ + ⟪p₀, x₁ - x₀⟫) a₀ t₁ := by
      simpa using (((hasDerivAt_id' t₁).sub_const t₀).mul_const a₀).add_const ⟪p₀, x₁ - x₀⟫
    have hd2 : HasDerivAt (fun t : ℝ ↦ (ε / (2 * δ)) * ((t - t₀) ^ 2 + ‖x₁ - x₀‖ ^ 2))
        ((ε / δ) * (t₁ - t₀)) t₁ := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2) (2 * (t₁ - t₀)) t₁ := by
        have hbase := ((hasDerivAt_id' t₁).sub_const t₀).pow 2
        exact hbase.congr_deriv (by ring)
      exact ((hsq.add_const (‖x₁ - x₀‖ ^ 2)).const_mul (ε / (2 * δ))).congr_deriv
        (by field_simp [hδ_pos.ne'])
    exact (((hd1.const_add (u t₀ x₀)).add hd2).add_const c).deriv
  have hg_φ : gradient (φ t₁) x₁ = p₀ + (ε / δ) • (x₁ - x₀) := by
    have hgrad : HasGradientAt (φ t₁) (p₀ + (ε / δ) • (x₁ - x₀)) x₁ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x - x₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x₁ :=
        (hasFDerivAt_id (𝕜 := ℝ) x₁).sub_const x₀
      have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪p₀, x - x₀⟫)
          (innerSL ℝ p₀) x₁ :=
        ((innerSL ℝ p₀).hasFDerivAt.comp x₁ hsub).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp)
      have hquad : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦
          (ε / (2 * δ)) * ((t₁ - t₀) ^ 2 + ‖x - x₀‖ ^ 2))
          ((ε / δ) • innerSL ℝ (x₁ - x₀)) x₁ :=
        ((hsub.norm_sq.const_add ((t₁ - t₀) ^ 2)).const_mul (ε / (2 * δ))).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by
            simp only [smul_apply, ContinuousLinearMap.comp_id,
              innerSL_apply_apply, smul_eq_mul]
            field_simp [hδ_pos.ne']
            ring)
      exact ((((hlin.const_add ((t₁ - t₀) * a₀)).const_add (u t₀ x₀)).add hquad).add_const
        c).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    exact hgrad.gradient
  have hv_ineq := (TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff.mp hu_sub) t₁ x₁ φ hφ_cd hφ_touch
  rw [hd_φ, hg_φ] at hv_ineq
  have hdt_err : |(ε / δ) * (t₁ - t₀)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (div_pos hε_pos hδ_pos)]
    calc (ε / δ) * |t₁ - t₀| ≤ (ε / δ) * (δ / 2) :=
          mul_le_mul_of_nonneg_left ht₁_half (div_nonneg hε_pos.le hδ_pos.le)
      _ = ε / 2 := by field_simp [hδ_pos.ne']
  have hdp_err : ‖(ε / δ) • (x₁ - x₀)‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hε_pos.le hδ_pos.le)]
    calc (ε / δ) * ‖x₁ - x₀‖ ≤ (ε / δ) * (δ / 2) :=
          mul_le_mul_of_nonneg_left hx₁_half (div_nonneg hε_pos.le hδ_pos.le)
      _ = ε / 2 := by field_simp [hδ_pos.ne']
  have hH_dist : dist (x₁, p₀ + (ε / δ) • (x₁ - x₀)) (x₀, p₀) < rH := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_eq_norm]; linarith
    · rw [dist_eq_norm, add_sub_cancel_left]; linarith
  have hH_close : |H x₁ (p₀ + (ε / δ) • (x₁ - x₀)) - H x₀ p₀| < η := by
    simpa only [Function.uncurry_apply_pair, Real.dist_eq] using hrH_ball hH_dist
  have hH_ge : H x₀ p₀ - η < H x₁ (p₀ + (ε / δ) • (x₁ - x₀)) := by
    linarith [(abs_lt.mp hH_close).1]
  have hdt_ge : -(η / 4) ≤ (ε / δ) * (t₁ - t₀) := by
    linarith [(abs_le.mp hdt_err).1, hε_le_η]
  linarith [show a₀ + H x₀ p₀ = 2 * η by ring]

/-- At any interior differentiability point `(t₀, x₀) ∈ I ×ˢ univ` (`IsOpen I`), an evolutionary
Hamilton–Jacobi viscosity solution satisfies `∂_t u(t₀, x₀) + H(x₀, ∇ u(t₀, x₀)) = 0`
classically. -/
theorem deriv_add_eq_zero_of_isEvolutiveHJSolutionOn_of_differentiableAt
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : Continuous (Function.uncurry H)) {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (I ×ˢ Set.univ))
    (hu_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn H I Set.univ u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (x₀ : EuclideanSpace ℝ (Fin d))
    (hdiff : DifferentiableAt ℝ (Function.uncurry u) (t₀, x₀)) :
    deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀) = 0 := by
  rcases TauCeti.PDE.isEvolutiveHJSolutionOn_iff.mp hu_sol with ⟨hu_sub, hu_sup⟩
  have hle := subsolution_at_differentiableAt hH hI hu_cont hu_sub ht₀ x₀ hdiff
  have hH_neg : Continuous (Function.uncurry fun (x p : EuclideanSpace ℝ (Fin d)) ↦ -H x (-p)) := by
    change Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      -Function.uncurry H (q.1, -q.2))
    exact (hH.comp (continuous_fst.prodMk continuous_snd.neg)).neg
  have hu_neg_cont : ContinuousOn (Function.uncurry fun t x ↦ -u t x) (I ×ˢ Set.univ) := by
    change ContinuousOn (fun q ↦ -Function.uncurry u q) (I ×ˢ Set.univ)
    exact hu_cont.neg
  have hdiff_neg : DifferentiableAt ℝ (Function.uncurry fun t x ↦ -u t x) (t₀, x₀) := by
    change DifferentiableAt ℝ (fun q ↦ -Function.uncurry u q) (t₀, x₀)
    exact hdiff.neg
  have hge := subsolution_at_differentiableAt hH_neg hI hu_neg_cont
    (TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff_neg.mp hu_sup) ht₀ x₀ hdiff_neg
  have hd_neg : deriv (fun t ↦ -u t x₀) t₀ = -deriv (fun t ↦ u t x₀) t₀ := deriv.neg
  have hg_neg : gradient (fun x ↦ -u t₀ x) x₀ = -gradient (u t₀) x₀ := by
    simp only [gradient, show (fun x ↦ -u t₀ x) = -(u t₀) from rfl, fderiv_neg, map_neg]
  rw [hd_neg, hg_neg, neg_neg] at hge
  linarith

end ViscosityPDE

end Papers.arxiv_2512_24051
