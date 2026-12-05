module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23516.SpaceDiscrete

/-!
# Fully Discrete Scheme, Energy Stability, and Mass Conservation

Formalizes the Crank--Nicolson / secant fully discrete finite-element scheme (Section 3.2), the
Picard-type iterative linearization (Section 3.3), and the repaired discrete energy-dissipation
and mass-conservation laws (`\label{lem:stabilityandconservation}`) for the
Gompper--Schick--Zschocke model. Uniform `L²` bounds (`\label{eq:uni-bd}`) and non-vacuity
witnesses live in the companion module `Papers.«arxiv-2503.23516».UniformBounds`.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Midpoint average helper `halfAvg`**: `halfAvg`, `halfAvg_def`, `halfAvg_self`,
  `halfAvg_comm`, `halfAvg_sub_halfAvg`, `value_halfAvg_ae`, `gradient_halfAvg`,
  `gradient_halfAvg_ae`, `l2Inner_halfAvg_left`, `l2Inner_halfAvg_right`,
  `l2GradInner_halfAvg_left`, `l2GradInner_halfAvg_right`.
- **Fully discrete scheme & iterative algorithm**: `SolvesFullyDiscreteStep`,
  `solvesFullyDiscreteStep_def`, `SolvesFullyDiscreteSeq`, `solvesFullyDiscreteSeq_def`,
  `SolvesIterativeStep`, `solvesIterativeStep_def`,
  `solvesIterativeStep_self_iff_solvesFullyDiscreteStep`,
  `integrable_gCoeffDeriv_mul_avg_norm_gradient_sq_mul`,
  `integrable_avg_gCoeff_mul_inner_gradient`.
- **Repaired Lemma 3.2 (discrete energy law & mass conservation)**:
  `fullyDiscrete_energy_law_defect`, `fullyDiscrete_energy_law`, `fullyDiscrete_energy_law_succ`,
  `fullyDiscrete_mass_conservation`, `fullyDiscrete_mass_conservation_seq`,
  `fullyDiscrete_energy_telescope`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 3.2 (`\label{eq:scheme}`, lines 368--445; `\label{lem:stabilityandconservation}`,
  lines 478--550)**: `halfAvg`, `SolvesFullyDiscreteStep`, `SolvesFullyDiscreteSeq`,
  `fullyDiscrete_energy_law_defect`, `fullyDiscrete_energy_law`, `fullyDiscrete_energy_law_succ`,
  `fullyDiscrete_mass_conservation`, `fullyDiscrete_mass_conservation_seq`,
  `fullyDiscrete_energy_telescope`.
- **Section 3.3 (`\label{eq:iterativealgorithm}`, lines 886--917)**: `SolvesIterativeStep`,
  `solvesIterativeStep_self_iff_solvesFullyDiscreteStep`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2503_23516

/-! ### Midpoint average helper `halfAvg` -/

section HalfAvg

/-- Midpoint average `halfAvg u v = (1 / 2 : ℝ) • (u + v)` representing Crank--Nicolson half-step
levels `(u + v) / 2`. -/
def halfAvg {V : Type*} [AddCommMonoid V] [SMul ℝ V] (u v : V) : V :=
  (1 / 2 : ℝ) • (u + v)

/-- Definitional unfolding of `halfAvg`. -/
theorem halfAvg_def {V : Type*} [AddCommMonoid V] [SMul ℝ V] (u v : V) :
    halfAvg u v = (1 / 2 : ℝ) • (u + v) :=
  rfl

/-- Idempotence of `halfAvg` on equal arguments. -/
@[simp]
theorem halfAvg_self {V : Type*} [AddCommMonoid V] [Module ℝ V] (u : V) :
    halfAvg u u = u := by
  rw [halfAvg_def, ← two_smul ℝ u, smul_smul]
  norm_num

/-- Commutativity of `halfAvg`. -/
theorem halfAvg_comm {V : Type*} [AddCommMonoid V] [SMul ℝ V] (u v : V) :
    halfAvg u v = halfAvg v u := by
  rw [halfAvg_def, add_comm, ← halfAvg_def]

/-- Difference compatibility `halfAvg u₁ v₁ - halfAvg u₂ v₂ = halfAvg (u₁ - u₂) (v₁ - v₂)`. -/
theorem halfAvg_sub_halfAvg {V : Type*} [AddCommGroup V] [Module ℝ V] (u₁ v₁ u₂ v₂ : V) :
    halfAvg u₁ v₁ - halfAvg u₂ v₂ = halfAvg (u₁ - u₂) (v₁ - v₂) := by
  rw [halfAvg_def, halfAvg_def, halfAvg_def, ← smul_sub]
  congr 1
  abel

private lemma halfAvg_mem {V : Type*} [AddCommMonoid V] [Module ℝ V] {S : Submodule ℝ V}
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) : halfAvg u v ∈ S :=
  S.smul_mem _ (S.add_mem hu hv)

private lemma coe_halfAvg {V : Type*} [AddCommMonoid V] [Module ℝ V] {S : Submodule ℝ V}
    (u v : S) : ((halfAvg u v : S) : V) = halfAvg (u : V) (v : V) := by
  rw [halfAvg_def, halfAvg_def, Submodule.coe_smul, Submodule.coe_add]

section SobolevHalfAvg

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}

/-- Almost-everywhere pointwise formula for `W1p.value (halfAvg u v)`. -/
theorem value_halfAvg_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (u v : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict (Omega : Set F),
      W1p.value (halfAvg u v) x = (W1p.value u x + W1p.value v x) / 2 := by
  rw [halfAvg_def]
  filter_upwards [W1p.value_smul_ae (1 / 2 : ℝ) (u + v), W1p.value_add_ae u v] with x hs ha
  rw [hs, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply]
  ring

/-- Weak gradient of `halfAvg u v` equals `halfAvg (W1p.gradient u) (W1p.gradient v)`. -/
theorem gradient_halfAvg {p : ℝ≥0∞} [Fact (1 ≤ p)] (u v : W1p mu Omega p) :
    W1p.gradient (halfAvg u v) = halfAvg (W1p.gradient u) (W1p.gradient v) := by
  rw [halfAvg_def, halfAvg_def, ← W1p.gradientL_apply, map_smul, map_add,
    W1p.gradientL_apply, W1p.gradientL_apply]

/-- Almost-everywhere pointwise formula for `W1p.gradient (halfAvg u v)`. -/
theorem gradient_halfAvg_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (u v : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict (Omega : Set F),
      W1p.gradient (halfAvg u v) x =
        (1 / 2 : ℝ) • (W1p.gradient u x + W1p.gradient v x) := by
  rw [gradient_halfAvg, halfAvg_def]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient u + W1p.gradient v),
    Lp.coeFn_add (W1p.gradient u) (W1p.gradient v)] with x hs ha
  rw [hs, Pi.smul_apply, ha, Pi.add_apply]

/-- Left midpoint expansion of `l2Inner`. -/
theorem l2Inner_halfAvg_left (u₁ u₂ v : W1p mu Omega 2) :
    l2Inner (halfAvg u₁ u₂) v = (l2Inner u₁ v + l2Inner u₂ v) / 2 := by
  rw [halfAvg_def, l2Inner_smul_left, l2Inner_add_left]; ring

/-- Right midpoint expansion of `l2Inner`. -/
theorem l2Inner_halfAvg_right (u v₁ v₂ : W1p mu Omega 2) :
    l2Inner u (halfAvg v₁ v₂) = (l2Inner u v₁ + l2Inner u v₂) / 2 := by
  rw [halfAvg_def, l2Inner_smul_right, l2Inner_add_right]; ring

/-- Left midpoint expansion of `l2GradInner`. -/
theorem l2GradInner_halfAvg_left (u₁ u₂ v : W1p mu Omega 2) :
    l2GradInner (halfAvg u₁ u₂) v = (l2GradInner u₁ v + l2GradInner u₂ v) / 2 := by
  rw [halfAvg_def, l2GradInner_smul_left, l2GradInner_add_left]; ring

/-- Right midpoint expansion of `l2GradInner`. -/
theorem l2GradInner_halfAvg_right (u v₁ v₂ : W1p mu Omega 2) :
    l2GradInner u (halfAvg v₁ v₂) = (l2GradInner u v₁ + l2GradInner u v₂) / 2 := by
  rw [halfAvg_def, l2GradInner_smul_right, l2GradInner_add_right]; ring

end SobolevHalfAvg

end HalfAvg

/-! ### Fully discrete scheme and iterative algorithm -/

section FullyDiscreteScheme

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}

/-- One time step `(φ_n, μ_n, σ_n) ↦ (φ_next, μ_next, σ_next)` of the Crank--Nicolson / secant
fully discrete finite-element scheme (`\label{eq:scheme}`). -/
def SolvesFullyDiscreteStep (h0 β g2 g0 lam M dt : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h)
    (φ_next : Phi_h) (μ_next : M_h) (σ_next : Sigma_h) : Prop :=
  let φHalf : W1p mu Omega 2 := halfAvg (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)
  let μHalf : W1p mu Omega 2 := halfAvg (μ_next : W1p mu Omega 2) (μ_n : W1p mu Omega 2)
  let σHalf : W1p mu Omega 2 := halfAvg (σ_next : W1p mu Omega 2) (σ_n : W1p mu Omega 2)
  (∀ μbar : M_h,
    (1 / dt) * l2Inner ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) μbar +
      M * l2GradInner μHalf μbar = 0) ∧
  (∀ φbar : Phi_h,
    β * ∫ x in (Omega : Set F),
        f0Secant h0 (W1p.value (φ_next : W1p mu Omega 2) x)
          (W1p.value (φ_n : W1p mu Omega 2) x) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu +
      (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
        gCoeffDeriv g2 (W1p.value φHalf x) *
          ((‖W1p.gradient (φ_next : W1p mu Omega 2) x‖ ^ 2 +
            ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) / 2) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu +
      ∫ x in (Omega : Set F),
        ((gCoeff g2 g0 (W1p.value (φ_next : W1p mu Omega 2) x) +
          gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) / 2) *
          ⟪W1p.gradient φHalf x, W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu +
      lam * l2GradInner σHalf φbar =
    l2Inner μHalf φbar) ∧
  (∀ σbar : Sigma_h,
    l2Inner (σ_next : W1p mu Omega 2) σbar = l2GradInner (φ_next : W1p mu Omega 2) σbar)

/-- Definitional unfolding of `SolvesFullyDiscreteStep`. -/
theorem solvesFullyDiscreteStep_def (h0 β g2 g0 lam M dt : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h)
    (φ_next : Phi_h) (μ_next : M_h) (σ_next : Sigma_h) :
    SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_next μ_next σ_next ↔
      let φHalf : W1p mu Omega 2 := halfAvg (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)
      let μHalf : W1p mu Omega 2 := halfAvg (μ_next : W1p mu Omega 2) (μ_n : W1p mu Omega 2)
      let σHalf : W1p mu Omega 2 := halfAvg (σ_next : W1p mu Omega 2) (σ_n : W1p mu Omega 2)
      (∀ μbar : M_h,
        (1 / dt) * l2Inner ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) μbar +
          M * l2GradInner μHalf μbar = 0) ∧
      (∀ φbar : Phi_h,
        β * ∫ x in (Omega : Set F),
            f0Secant h0 (W1p.value (φ_next : W1p mu Omega 2) x)
              (W1p.value (φ_n : W1p mu Omega 2) x) *
              W1p.value (φbar : W1p mu Omega 2) x ∂mu +
          (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
            gCoeffDeriv g2 (W1p.value φHalf x) *
              ((‖W1p.gradient (φ_next : W1p mu Omega 2) x‖ ^ 2 +
                ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) / 2) *
              W1p.value (φbar : W1p mu Omega 2) x ∂mu +
          ∫ x in (Omega : Set F),
            ((gCoeff g2 g0 (W1p.value (φ_next : W1p mu Omega 2) x) +
              gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) / 2) *
              ⟪W1p.gradient φHalf x, W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu +
          lam * l2GradInner σHalf φbar =
        l2Inner μHalf φbar) ∧
      (∀ σbar : Sigma_h,
        l2Inner (σ_next : W1p mu Omega 2) σbar =
          l2GradInner (φ_next : W1p mu Omega 2) σbar) :=
  Iff.rfl

/-- Discrete-time sequence `(φ, μ, σ) : ℕ → Phi_h × M_h × Sigma_h` solving
`SolvesFullyDiscreteStep` at every transition `n ↦ n + 1` (`\label{eq:scheme}`). -/
def SolvesFullyDiscreteSeq (h0 β g2 g0 lam M dt : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (φ : ℕ → Phi_h) (μ : ℕ → M_h) (σ : ℕ → Sigma_h) : Prop :=
  ∀ n : ℕ, SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
    (φ n) (μ n) (σ n) (φ (n + 1)) (μ (n + 1)) (σ (n + 1))

/-- Definitional unfolding of `SolvesFullyDiscreteSeq`. -/
theorem solvesFullyDiscreteSeq_def (h0 β g2 g0 lam M dt : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (φ : ℕ → Phi_h) (μ : ℕ → M_h) (σ : ℕ → Sigma_h) :
    SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ μ σ ↔
      ∀ n : ℕ, SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        (φ n) (μ n) (σ n) (φ (n + 1)) (μ (n + 1)) (σ (n + 1)) :=
  Iff.rfl

/-- One iteration `φ_l ↦ (φ_next, μ_next, σ_next)` of the Picard-type linear solver
approximating a step from `(φ_n, μ_n, σ_n)` (`\label{eq:iterativealgorithm}`). -/
def SolvesIterativeStep (h0 β g2 g0 lam M dt : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h)
    (φ_l : Phi_h) (φ_next : Phi_h) (μ_next : M_h) (σ_next : Sigma_h) : Prop :=
  let φHalf : W1p mu Omega 2 := halfAvg (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)
  let μHalf : W1p mu Omega 2 := halfAvg (μ_next : W1p mu Omega 2) (μ_n : W1p mu Omega 2)
  let σHalf : W1p mu Omega 2 := halfAvg (σ_next : W1p mu Omega 2) (σ_n : W1p mu Omega 2)
  (∀ μbar : M_h,
    (1 / dt) * l2Inner ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) μbar +
      M * l2GradInner μHalf μbar = 0) ∧
  (∀ φbar : Phi_h,
    β * ∫ x in (Omega : Set F),
        f0Secant h0 (W1p.value (φ_l : W1p mu Omega 2) x)
          (W1p.value (φ_n : W1p mu Omega 2) x) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu +
      (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
        gCoeffDeriv g2 (W1p.value φHalf x) *
          ((‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
            ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) / 2) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu +
      ∫ x in (Omega : Set F),
        ((gCoeff g2 g0 (W1p.value (φ_l : W1p mu Omega 2) x) +
          gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) / 2) *
          ⟪W1p.gradient φHalf x, W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu +
      lam * l2GradInner σHalf φbar =
    l2Inner μHalf φbar) ∧
  (∀ σbar : Sigma_h,
    l2Inner (σ_next : W1p mu Omega 2) σbar = l2GradInner (φ_next : W1p mu Omega 2) σbar)

/-- Definitional unfolding of `SolvesIterativeStep`. -/
theorem solvesIterativeStep_def (h0 β g2 g0 lam M dt : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h)
    (φ_l : Phi_h) (φ_next : Phi_h) (μ_next : M_h) (σ_next : Sigma_h) :
    SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_l φ_next μ_next σ_next ↔
      let φHalf : W1p mu Omega 2 := halfAvg (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)
      let μHalf : W1p mu Omega 2 := halfAvg (μ_next : W1p mu Omega 2) (μ_n : W1p mu Omega 2)
      let σHalf : W1p mu Omega 2 := halfAvg (σ_next : W1p mu Omega 2) (σ_n : W1p mu Omega 2)
      (∀ μbar : M_h,
        (1 / dt) * l2Inner ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) μbar +
          M * l2GradInner μHalf μbar = 0) ∧
      (∀ φbar : Phi_h,
        β * ∫ x in (Omega : Set F),
            f0Secant h0 (W1p.value (φ_l : W1p mu Omega 2) x)
              (W1p.value (φ_n : W1p mu Omega 2) x) *
              W1p.value (φbar : W1p mu Omega 2) x ∂mu +
          (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
            gCoeffDeriv g2 (W1p.value φHalf x) *
              ((‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
                ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) / 2) *
              W1p.value (φbar : W1p mu Omega 2) x ∂mu +
          ∫ x in (Omega : Set F),
            ((gCoeff g2 g0 (W1p.value (φ_l : W1p mu Omega 2) x) +
              gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) / 2) *
              ⟪W1p.gradient φHalf x, W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu +
          lam * l2GradInner σHalf φbar =
        l2Inner μHalf φbar) ∧
      (∀ σbar : Sigma_h,
        l2Inner (σ_next : W1p mu Omega 2) σbar =
          l2GradInner (φ_next : W1p mu Omega 2) σbar) :=
  Iff.rfl

/-- A fixed point `φ_l = φ_next` of `SolvesIterativeStep` solves
`SolvesFullyDiscreteStep`, and conversely. -/
theorem solvesIterativeStep_self_iff_solvesFullyDiscreteStep (h0 β g2 g0 lam M dt : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h)
    (φ_next : Phi_h) (μ_next : M_h) (σ_next : Sigma_h) :
    SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_next φ_next μ_next σ_next ↔
      SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_next μ_next σ_next :=
  Iff.rfl

end FullyDiscreteScheme

/-! ### Integrability helpers for midpoint discrete terms -/

section DiscreteIntegrability

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}

/-- Integrability of the discrete midpoint gradient-derivative integrand when
`W1p.value u, W1p.value w ∈ L^∞(Ω)`. -/
theorem integrable_gCoeffDeriv_mul_avg_norm_gradient_sq_mul (g2 : ℝ) {u w : W1p mu Omega 2}
    (hu : MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) (v₁ v₂ : W1p mu Omega 2)
    (hw : MemLp (W1p.value w) ∞ (mu.restrict (Omega : Set F))) :
    Integrable
      (fun x ↦ gCoeffDeriv g2 (W1p.value u x) *
        ((‖W1p.gradient v₁ x‖ ^ 2 + ‖W1p.gradient v₂ x‖ ^ 2) / 2) * W1p.value w x)
      (mu.restrict (Omega : Set F)) := by
  have h1 := integrable_gCoeffDeriv_mul_norm_gradient_sq_mul g2 hu v₁ hw
  have h2 := integrable_gCoeffDeriv_mul_norm_gradient_sq_mul g2 hu v₂ hw
  refine ((h1.add h2).const_mul (1 / 2 : ℝ)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

/-- Integrability of the discrete midpoint gradient-coupling integrand when
`W1p.value u₁, W1p.value u₂ ∈ L^∞(Ω)`. -/
theorem integrable_avg_gCoeff_mul_inner_gradient (g2 g0 : ℝ) {u₁ u₂ : W1p mu Omega 2}
    (hu₁ : MemLp (W1p.value u₁) ∞ (mu.restrict (Omega : Set F)))
    (hu₂ : MemLp (W1p.value u₂) ∞ (mu.restrict (Omega : Set F)))
    (v w : W1p mu Omega 2) :
    Integrable
      (fun x ↦ ((gCoeff g2 g0 (W1p.value u₁ x) + gCoeff g2 g0 (W1p.value u₂ x)) / 2) *
        ⟪W1p.gradient v x, W1p.gradient w x⟫_ℝ)
      (mu.restrict (Omega : Set F)) := by
  have h1 := integrable_gCoeff_mul_inner_gradient g2 g0 hu₁ v w
  have h2 := integrable_gCoeff_mul_inner_gradient g2 g0 hu₂ v w
  refine ((h1.add h2).const_mul (1 / 2 : ℝ)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

end DiscreteIntegrability

/-! ### Repaired Lemma 3.2: Discrete energy dissipation and mass conservation -/

section StabilityAndConservation

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
  [IsFiniteMeasure (mu.restrict (Omega : Set F))]

private lemma fullyDiscrete_energy_increment
    {h0 β g2 g0 lam : ℝ} {φ₁ φ₀ σ₁ σ₀ : W1p mu Omega 2}
    (hφ₁ : MemLp (W1p.value φ₁) ∞ (mu.restrict (Omega : Set F)))
    (hφ₀ : MemLp (W1p.value φ₀) ∞ (mu.restrict (Omega : Set F))) :
    freeEnergyW1p h0 β g2 g0 lam mu Omega φ₁ σ₁ -
        freeEnergyW1p h0 β g2 g0 lam mu Omega φ₀ σ₀ =
      (β * ∫ x in (Omega : Set F),
          f0Secant h0 (W1p.value φ₁ x) (W1p.value φ₀ x) * W1p.value (φ₁ - φ₀) x ∂mu +
        (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
          gCoeffDeriv g2 (W1p.value (halfAvg φ₁ φ₀) x) *
            ((‖W1p.gradient φ₁ x‖ ^ 2 + ‖W1p.gradient φ₀ x‖ ^ 2) / 2) *
            W1p.value (φ₁ - φ₀) x ∂mu +
        ∫ x in (Omega : Set F),
          ((gCoeff g2 g0 (W1p.value φ₁ x) + gCoeff g2 g0 (W1p.value φ₀ x)) / 2) *
            ⟪W1p.gradient (halfAvg φ₁ φ₀) x, W1p.gradient (φ₁ - φ₀) x⟫_ℝ ∂mu) +
        lam * l2Inner (halfAvg σ₁ σ₀) (σ₁ - σ₀) := by
  have hφHalf : MemLp (W1p.value (halfAvg φ₁ φ₀)) ∞ (mu.restrict (Omega : Set F)) := by
    refine ((hφ₁.add hφ₀).const_mul (1 / 2 : ℝ)).ae_eq ?_
    filter_upwards [value_halfAvg_ae φ₁ φ₀] with x hx
    dsimp only [Pi.add_apply]; rw [hx]; ring
  have hφDiff : MemLp (W1p.value (φ₁ - φ₀)) ∞ (mu.restrict (Omega : Set F)) :=
    (hφ₁.sub hφ₀).ae_eq (W1p.value_sub_ae φ₁ φ₀).symm
  have hInt1 : Integrable (fun x ↦ β * (f0Secant h0 (W1p.value φ₁ x) (W1p.value φ₀ x) *
      W1p.value (φ₁ - φ₀) x)) (mu.restrict (Omega : Set F)) :=
    (integrable_f0Secant_value_mul h0 hφ₁ hφ₀ _).const_mul β
  have hInt2 : Integrable (fun x ↦ (1 / 2 : ℝ) *
      (gCoeffDeriv g2 (W1p.value (halfAvg φ₁ φ₀) x) *
        ((‖W1p.gradient φ₁ x‖ ^ 2 + ‖W1p.gradient φ₀ x‖ ^ 2) / 2) *
        W1p.value (φ₁ - φ₀) x)) (mu.restrict (Omega : Set F)) :=
    (integrable_gCoeffDeriv_mul_avg_norm_gradient_sq_mul g2 hφHalf φ₁ φ₀ hφDiff).const_mul
      (1 / 2 : ℝ)
  have hInt3 : Integrable (fun x ↦ ((gCoeff g2 g0 (W1p.value φ₁ x) +
      gCoeff g2 g0 (W1p.value φ₀ x)) / 2) *
      ⟪W1p.gradient (halfAvg φ₁ φ₀) x, W1p.gradient (φ₁ - φ₀) x⟫_ℝ)
      (mu.restrict (Omega : Set F)) :=
    integrable_avg_gCoeff_mul_inner_gradient g2 g0 hφ₁ hφ₀ (halfAvg φ₁ φ₀) (φ₁ - φ₀)
  have hInt4 : Integrable (fun x ↦ lam * (W1p.value (halfAvg σ₁ σ₀) x * W1p.value (σ₁ - σ₀) x))
      (mu.restrict (Omega : Set F)) :=
    ((Lp.memLp (W1p.value (halfAvg σ₁ σ₀))).integrable_mul
      (Lp.memLp (W1p.value (σ₁ - σ₀)))).const_mul lam
  have hGradDiff_ae : W1p.gradient (φ₁ - φ₀) =ᵐ[mu.restrict (Omega : Set F)]
      fun x ↦ W1p.gradient φ₁ x - W1p.gradient φ₀ x := by
    rw [W1p.gradient_sub]; exact Lp.coeFn_sub _ _
  have hae : (fun x ↦
      energyDensity h0 β g2 g0 lam (W1p.value φ₁ x) (W1p.gradient φ₁ x) (W1p.value σ₁ x) -
      energyDensity h0 β g2 g0 lam (W1p.value φ₀ x) (W1p.gradient φ₀ x) (W1p.value σ₀ x))
      =ᵐ[mu.restrict (Omega : Set F)]
      fun x ↦
        (β * (f0Secant h0 (W1p.value φ₁ x) (W1p.value φ₀ x) * W1p.value (φ₁ - φ₀) x) +
          (1 / 2 : ℝ) * (gCoeffDeriv g2 (W1p.value (halfAvg φ₁ φ₀) x) *
            ((‖W1p.gradient φ₁ x‖ ^ 2 + ‖W1p.gradient φ₀ x‖ ^ 2) / 2) *
            W1p.value (φ₁ - φ₀) x) +
          ((gCoeff g2 g0 (W1p.value φ₁ x) + gCoeff g2 g0 (W1p.value φ₀ x)) / 2) *
            ⟪W1p.gradient (halfAvg φ₁ φ₀) x, W1p.gradient (φ₁ - φ₀) x⟫_ℝ) +
        lam * (W1p.value (halfAvg σ₁ σ₀) x * W1p.value (σ₁ - σ₀) x) := by
    filter_upwards [W1p.value_sub_ae φ₁ φ₀, value_halfAvg_ae φ₁ φ₀, gradient_halfAvg_ae φ₁ φ₀,
      hGradDiff_ae, value_halfAvg_ae σ₁ σ₀, W1p.value_sub_ae σ₁ σ₀]
      with x hφd hφh hgφh hgφd hσh hσd
    have hφd' : W1p.value φ₁ x - W1p.value φ₀ x = W1p.value (φ₁ - φ₀) x := hφd.symm
    have hσd' : W1p.value σ₁ x - W1p.value σ₀ x = W1p.value (σ₁ - σ₀) x := hσd.symm
    rw [energyDensity_sub_energyDensity_eq, hφd', ← hφh, ← hgφh, ← hgφd, ← hσh, hσd',
      real_inner_smul_left]
    ring
  calc
    freeEnergyW1p h0 β g2 g0 lam mu Omega φ₁ σ₁ -
        freeEnergyW1p h0 β g2 g0 lam mu Omega φ₀ σ₀
      = ∫ x in (Omega : Set F),
          (energyDensity h0 β g2 g0 lam
              (W1p.value φ₁ x) (W1p.gradient φ₁ x) (W1p.value σ₁ x) -
            energyDensity h0 β g2 g0 lam
              (W1p.value φ₀ x) (W1p.gradient φ₀ x) (W1p.value σ₀ x)) ∂mu := by
        rw [freeEnergyW1p_def, freeEnergyW1p_def, ← integral_sub
          (integrable_energyDensity_w1p h0 β g2 g0 lam hφ₁ σ₁)
          (integrable_energyDensity_w1p h0 β g2 g0 lam hφ₀ σ₀)]
    _ = _ := by
        rw [integral_congr_ae hae, integral_add ((hInt1.fun_add hInt2).fun_add hInt3) hInt4,
          integral_add (hInt1.fun_add hInt2) hInt3, integral_add hInt1 hInt2,
          integral_const_mul, integral_const_mul, integral_const_mul, l2Inner_def]

/-- Exact discrete energy-law defect identity for one step of `SolvesFullyDiscreteStep` when
`Phi_h ⊆ L^∞(Ω)` and `dt ≠ 0`:
`(1 / dt) * (E_h(φ_next, σ_next) - E_h(φ_n, σ_n)) + M * ‖∇μ^{n+1/2}‖²` equals
`(lam / dt) * (l2GradInner φ_n σ^{n+1/2} - l2Inner σ_n σ^{n+1/2})`. -/
theorem fullyDiscrete_energy_law_defect {h0 β g2 g0 lam M dt : ℝ}
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (hdt : dt ≠ 0) {φ_n : Phi_h} {μ_n : M_h} {σ_n : Sigma_h}
    {φ_next : Phi_h} {μ_next : M_h} {σ_next : Sigma_h}
    (hstep : SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n μ_n σ_n φ_next μ_next σ_next) :
    (1 / dt) * (freeEnergyW1p h0 β g2 g0 lam mu Omega φ_next σ_next -
        freeEnergyW1p h0 β g2 g0 lam mu Omega φ_n σ_n) +
      M * ‖W1p.gradient (halfAvg (μ_next : W1p mu Omega 2) μ_n)‖ ^ 2 =
    (lam / dt) * (l2GradInner (φ_n : W1p mu Omega 2) (halfAvg (σ_next : W1p mu Omega 2) σ_n) -
      l2Inner (σ_n : W1p mu Omega 2) (halfAvg (σ_next : W1p mu Omega 2) σ_n)) := by
  obtain ⟨hEq1, hEq2, hEq3⟩ := (solvesFullyDiscreteStep_def h0 β g2 g0 lam M dt
    Phi_h M_h Sigma_h φ_n μ_n σ_n φ_next μ_next σ_next).mp hstep
  have hEdiff := fullyDiscrete_energy_increment (h0 := h0) (β := β) (g2 := g2) (g0 := g0)
    (lam := lam) (hPhi _ φ_next.2) (hPhi _ φ_n.2)
    (σ₁ := (σ_next : W1p mu Omega 2)) (σ₀ := (σ_n : W1p mu Omega 2))
  have hTest1 := hEq1 (halfAvg μ_next μ_n)
  have hTest2 := hEq2 (φ_next - φ_n)
  have hTest3 := hEq3 (halfAvg σ_next σ_n)
  have hμHalf_eq : ((halfAvg μ_next μ_n : M_h) : W1p mu Omega 2) =
      halfAvg (μ_next : W1p mu Omega 2) μ_n := coe_halfAvg μ_next μ_n
  have hσHalf_eq : ((halfAvg σ_next σ_n : Sigma_h) : W1p mu Omega 2) =
      halfAvg (σ_next : W1p mu Omega 2) σ_n := coe_halfAvg σ_next σ_n
  rw [hμHalf_eq, l2GradInner_self_eq_norm_sq, l2Inner_comm] at hTest1
  rw [hσHalf_eq] at hTest3
  have hφcoe : ((φ_next - φ_n : Phi_h) : W1p mu Omega 2) =
      (φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2) := rfl
  rw [hφcoe] at hTest2
  have h1 : l2Inner (halfAvg (σ_next : W1p mu Omega 2) σ_n)
        ((σ_next : W1p mu Omega 2) - (σ_n : W1p mu Omega 2)) =
      l2Inner (σ_next : W1p mu Omega 2) (halfAvg (σ_next : W1p mu Omega 2) σ_n) -
        l2Inner (σ_n : W1p mu Omega 2) (halfAvg (σ_next : W1p mu Omega 2) σ_n) := by
    rw [l2Inner_sub_right, l2Inner_comm _ (σ_next : W1p mu Omega 2),
      l2Inner_comm _ (σ_n : W1p mu Omega 2)]
  have h2 : l2GradInner (halfAvg (σ_next : W1p mu Omega 2) σ_n)
        ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) =
      l2GradInner (φ_next : W1p mu Omega 2) (halfAvg (σ_next : W1p mu Omega 2) σ_n) -
        l2GradInner (φ_n : W1p mu Omega 2) (halfAvg (σ_next : W1p mu Omega 2) σ_n) := by
    rw [l2GradInner_sub_right, l2GradInner_comm _ (φ_next : W1p mu Omega 2),
      l2GradInner_comm _ (φ_n : W1p mu Omega 2)]
  have hEdiff_red : freeEnergyW1p h0 β g2 g0 lam mu Omega φ_next σ_next -
      freeEnergyW1p h0 β g2 g0 lam mu Omega φ_n σ_n =
      l2Inner (halfAvg (μ_next : W1p mu Omega 2) μ_n)
          ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) +
        lam * (l2GradInner (φ_n : W1p mu Omega 2) (halfAvg (σ_next : W1p mu Omega 2) σ_n) -
          l2Inner (σ_n : W1p mu Omega 2) (halfAvg (σ_next : W1p mu Omega 2) σ_n)) := by
    calc
      freeEnergyW1p h0 β g2 g0 lam mu Omega φ_next σ_next -
          freeEnergyW1p h0 β g2 g0 lam mu Omega φ_n σ_n
        = l2Inner (halfAvg (μ_next : W1p mu Omega 2) μ_n)
              ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) -
            lam * l2GradInner (halfAvg (σ_next : W1p mu Omega 2) σ_n)
              ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) +
          lam * l2Inner (halfAvg (σ_next : W1p mu Omega 2) σ_n)
              ((σ_next : W1p mu Omega 2) - (σ_n : W1p mu Omega 2)) := by
          rw [hEdiff]
          linarith [hTest2]
      _ = l2Inner (halfAvg (μ_next : W1p mu Omega 2) μ_n)
              ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) +
            lam * (l2Inner (halfAvg (σ_next : W1p mu Omega 2) σ_n)
                ((σ_next : W1p mu Omega 2) - (σ_n : W1p mu Omega 2)) -
              l2GradInner (halfAvg (σ_next : W1p mu Omega 2) σ_n)
                ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2))) := by ring
      _ = _ := by rw [h1, h2, hTest3]; ring
  have hCancel : l2Inner (halfAvg (μ_next : W1p mu Omega 2) μ_n)
        ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) =
      -(M * dt * ‖W1p.gradient (halfAvg (μ_next : W1p mu Omega 2) μ_n)‖ ^ 2) := by
    have hmul := congrArg (dt * ·) hTest1
    rw [mul_zero] at hmul
    have hmul' : l2Inner (halfAvg (μ_next : W1p mu Omega 2) μ_n)
          ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) +
        M * dt * ‖W1p.gradient (halfAvg (μ_next : W1p mu Omega 2) μ_n)‖ ^ 2 = 0 := by
      calc
        l2Inner (halfAvg (μ_next : W1p mu Omega 2) μ_n)
              ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) +
            M * dt * ‖W1p.gradient (halfAvg (μ_next : W1p mu Omega 2) μ_n)‖ ^ 2
          = dt * ((1 / dt) * l2Inner (halfAvg (μ_next : W1p mu Omega 2) μ_n)
                ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) +
              M * ‖W1p.gradient (halfAvg (μ_next : W1p mu Omega 2) μ_n)‖ ^ 2) := by
            field_simp [hdt]
        _ = 0 := hmul
    linarith
  rw [hEdiff_red, hCancel]
  field_simp [hdt]
  ring

/-- **Repaired discrete energy law** (`\label{eq:discreteEL}`): assuming `Phi_h ⊆ L^∞(Ω)`,
`dt ≠ 0`, and step-`n` curvature compatibility `(σ_n, σbar) = (∇φ_n, ∇σbar)` for all
`σbar ∈ Sigma_h`, any solution of `SolvesFullyDiscreteStep` satisfies
`(1 / dt) * (E_h(φ_next, σ_next) - E_h(φ_n, σ_n)) + M * ‖∇μ^{n+1/2}‖² = 0`. -/
theorem fullyDiscrete_energy_law {h0 β g2 g0 lam M dt : ℝ}
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (hdt : dt ≠ 0) {φ_n : Phi_h} {μ_n : M_h} {σ_n : Sigma_h}
    {φ_next : Phi_h} {μ_next : M_h} {σ_next : Sigma_h}
    (hcompat : ∀ σbar : Sigma_h,
      l2Inner (σ_n : W1p mu Omega 2) σbar = l2GradInner (φ_n : W1p mu Omega 2) σbar)
    (hstep : SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n μ_n σ_n φ_next μ_next σ_next) :
    (1 / dt) * (freeEnergyW1p h0 β g2 g0 lam mu Omega φ_next σ_next -
        freeEnergyW1p h0 β g2 g0 lam mu Omega φ_n σ_n) +
      M * ‖W1p.gradient (halfAvg (μ_next : W1p mu Omega 2) μ_n)‖ ^ 2 = 0 := by
  rw [fullyDiscrete_energy_law_defect hPhi hdt hstep]
  have hc := hcompat (halfAvg σ_next σ_n)
  rw [coe_halfAvg] at hc
  rw [hc, sub_self, mul_zero]

/-- For any trajectory solving `SolvesFullyDiscreteSeq`, every step `n + 1 ↦ n + 2` satisfies the
discrete energy law (`\label{eq:discreteEL}`) automatically without extra compatibility
assumptions. -/
theorem fullyDiscrete_energy_law_succ {h0 β g2 g0 lam M dt : ℝ}
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (hdt : dt ≠ 0) {φ : ℕ → Phi_h} {μ : ℕ → M_h} {σ : ℕ → Sigma_h}
    (hseq : SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ μ σ) (n : ℕ) :
    (1 / dt) * (freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (n + 2)) (σ (n + 2)) -
        freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (n + 1)) (σ (n + 1))) +
      M * ‖W1p.gradient (halfAvg (μ (n + 2) : W1p mu Omega 2) (μ (n + 1)))‖ ^ 2 = 0 :=
  fullyDiscrete_energy_law hPhi hdt (hseq n).2.2 (hseq (n + 1))

/-- Telescoping discrete energy identity from step `0` to `n + 1` under `Phi_h ⊆ L^∞(Ω)`,
`dt ≠ 0`, and step-0 compatibility `(σ 0, σbar) = (∇φ 0, ∇σbar)` for all `σbar ∈ Sigma_h`. -/
theorem fullyDiscrete_energy_telescope {h0 β g2 g0 lam M dt : ℝ}
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (hdt : dt ≠ 0)
    {φ : ℕ → Phi_h} {μ : ℕ → M_h} {σ : ℕ → Sigma_h}
    (hcompat0 : ∀ σbar : Sigma_h,
      l2Inner (σ 0 : W1p mu Omega 2) σbar = l2GradInner (φ 0 : W1p mu Omega 2) σbar)
    (hseq : SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ μ σ) (n : ℕ) :
    freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (n + 1)) (σ (n + 1)) +
        M * dt * ∑ l ∈ Finset.range (n + 1),
          ‖W1p.gradient (halfAvg (μ (l + 1) : W1p mu Omega 2) (μ l))‖ ^ 2 =
      freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 0) (σ 0) := by
  have hstep_eq (l : ℕ) :
      freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (l + 1)) (σ (l + 1)) -
          freeEnergyW1p h0 β g2 g0 lam mu Omega (φ l) (σ l) +
        M * dt * ‖W1p.gradient (halfAvg (μ (l + 1) : W1p mu Omega 2) (μ l))‖ ^ 2 = 0 := by
    have hlaw :
        (1 / dt) * (freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (l + 1)) (σ (l + 1)) -
            freeEnergyW1p h0 β g2 g0 lam mu Omega (φ l) (σ l)) +
          M * ‖W1p.gradient (halfAvg (μ (l + 1) : W1p mu Omega 2) (μ l))‖ ^ 2 = 0 := by
      cases l with
      | zero => exact fullyDiscrete_energy_law hPhi hdt hcompat0 (hseq 0)
      | succ k => exact fullyDiscrete_energy_law_succ hPhi hdt hseq k
    have hmul := congrArg (dt * ·) hlaw
    rw [mul_zero] at hmul
    calc
      freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (l + 1)) (σ (l + 1)) -
          freeEnergyW1p h0 β g2 g0 lam mu Omega (φ l) (σ l) +
        M * dt * ‖W1p.gradient (halfAvg (μ (l + 1) : W1p mu Omega 2) (μ l))‖ ^ 2
        = dt * ((1 / dt) * (freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (l + 1)) (σ (l + 1)) -
              freeEnergyW1p h0 β g2 g0 lam mu Omega (φ l) (σ l)) +
            M * ‖W1p.gradient (halfAvg (μ (l + 1) : W1p mu Omega 2) (μ l))‖ ^ 2) := by
          field_simp [hdt]
      _ = 0 := hmul
  induction n with
  | zero =>
    have h0 := hstep_eq 0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton] at h0 ⊢
    linarith
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hk := hstep_eq (k + 1)
    linarith

end StabilityAndConservation

section MassConservation

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]

/-- **Discrete mass conservation** (`\label{eq:discreteconservation}`): when
`W1p.const 1 ∈ M_h` and `dt ≠ 0`, every step of `SolvesFullyDiscreteStep` preserves the total
integral `∫_Ω φ dμ`. -/
theorem fullyDiscrete_mass_conservation
    {h0 β g2 g0 lam M dt : ℝ} {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hconst : (W1p.const 1 : W1p mu Omega 2) ∈ M_h) (hdt : dt ≠ 0)
    {φ_n : Phi_h} {μ_n : M_h} {σ_n : Sigma_h}
    {φ_next : Phi_h} {μ_next : M_h} {σ_next : Sigma_h}
    (hstep : SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n μ_n σ_n φ_next μ_next σ_next) :
    ∫ x in (Omega : Set F), W1p.value (φ_next : W1p mu Omega 2) x ∂mu =
      ∫ x in (Omega : Set F), W1p.value (φ_n : W1p mu Omega 2) x ∂mu := by
  have hEq1 := ((solvesFullyDiscreteStep_def h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
    φ_n μ_n σ_n φ_next μ_next σ_next).mp hstep).1 ⟨W1p.const 1, hconst⟩
  change (1 / dt) * l2Inner ((φ_next : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) (W1p.const 1) +
    M * l2GradInner (halfAvg (μ_next : W1p mu Omega 2) μ_n) (W1p.const 1) = 0 at hEq1
  rw [l2GradInner_const_right, mul_zero, add_zero, mul_eq_zero, one_div, inv_eq_zero,
    or_iff_right hdt, l2Inner_sub_left, l2Inner_const_right, l2Inner_const_right,
    one_mul, one_mul, sub_eq_zero] at hEq1
  exact hEq1

/-- Inductively conserved total integral `∫_Ω φ(n) dμ = ∫_Ω φ(0) dμ` along any sequence solving
`SolvesFullyDiscreteSeq` when `W1p.const 1 ∈ M_h` and `dt ≠ 0`. -/
theorem fullyDiscrete_mass_conservation_seq
    {h0 β g2 g0 lam M dt : ℝ} {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hconst : (W1p.const 1 : W1p mu Omega 2) ∈ M_h) (hdt : dt ≠ 0)
    {φ : ℕ → Phi_h} {μ : ℕ → M_h} {σ : ℕ → Sigma_h}
    (hseq : SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ μ σ) :
    ∀ n : ℕ,
      ∫ x in (Omega : Set F), W1p.value (φ n : W1p mu Omega 2) x ∂mu =
        ∫ x in (Omega : Set F), W1p.value (φ 0 : W1p mu Omega 2) x ∂mu := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => exact (fullyDiscrete_mass_conservation hconst hdt (hseq k)).trans ih

end MassConservation

end Papers.arxiv_2503_23516

end
