module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred M. Grundland, Javier de Lucas,
   Bartosz M. Zawora, "Stability analysis of the $(1+1)$-dimensional Nambu-Goto action gas
   models", arXiv:2503.19842 (v1), https://arxiv.org/abs/2503.19842. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Nonlinear Stability and the Energy-Casimir Method

Formalization of Section 3 (`\label{Sec::Stab}` and the energy-Casimir method) of Grundland,
de Lucas, and Zawora, *"Stability analysis of the $(1+1)$-dimensional Nambu-Goto action gas
models"* (`arXiv:2503.19842v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `IsAutonomousSolOn`, `IsEquilibriumPoint`, `IsTopLyapunovStable`, `IsNormLyapunovStableOn`,
  `IsNormLyapunovStable`, `isTopLyapunovStable_iff_isNormLyapunovStable`: evolution curves,
  equilibria, topological and normed Lyapunov stability, and their equivalence.
- `energyCasimirInnerCore`, `WithQuadraticNorm`, `toQuadraticNorm`, `ofQuadraticNorm`,
  `energyCasimirNorm`, `norm_toQuadraticNorm_eq`, `norm_toQuadraticNorm_sq`: inner product and
  norm induced by a positive-definite sum `Q₁ + Q₂` of real quadratic forms.
- `eq_of_hasDerivWithinAt_Ici_zero`, `energyCasimir_stability_on_set`, `energyCasimir_stability_on`,
  `energyCasimir_stability`, `energyCasimir_stability_of_hasDerivWithinAt`: energy-Casimir
  Lyapunov stability theorems, including invariant-manifold and derivative-based forms.
- `continuousWithinAt_energyCasimir_of_quadratic_bounds_on`,
  `continuousAt_energyCasimir_of_quadratic_bounds`, `energyCasimir_stability_of_two_sided_bounds`,
  `energyCasimir_stability_on_set_of_two_sided_bounds`: repaired continuity lemma from two-sided
  quadratic bounds and combined stability corollaries.
- `exists_counterexample_literal_lemma_cont`,
  `exists_counterexample_literal_lemma_cont_two_sided_not_global`: infinite-dimensional real
  Hilbert space (`ℓ²(ℕ)`) counterexamples to the literal upper-bound-only and global-continuity
  statements.

## Source correspondence

- Subsection 3.1 (`\label{Sec::Stab}`, lines 294–307): `IsAutonomousSolOn`,
  `IsEquilibriumPoint`, `IsTopLyapunovStable`, `IsNormLyapunovStableOn`,
  `IsNormLyapunovStable`, `isTopLyapunovStable_iff_isNormLyapunovStable`.
- Subsection 3.2, Theorem `\label{Th::energy-Casimir}` (lines 349–363):
  `energyCasimirInnerCore`, `WithQuadraticNorm`, `energyCasimirNorm`,
  `energyCasimir_stability`, `energyCasimir_stability_on`, `energyCasimir_stability_on_set`,
  `energyCasimir_stability_of_hasDerivWithinAt`.
- Subsection 3.2, Lemma `\label{Lemm::energy-Casmir_cont}` (lines 368–378):
  `continuousAt_energyCasimir_of_quadratic_bounds`, `energyCasimir_stability_of_two_sided_bounds`,
  `exists_counterexample_literal_lemma_cont`,
  `exists_counterexample_literal_lemma_cont_two_sided_not_global`.

## Formalization Notes

- Literal Lemma `\label{Lemm::energy-Casmir_cont}` (`main.tex` lines 368–378) omits the quadratic
  lower bounds and critical-point vanishing, and asserts global continuity rather than continuity
  at `u_e`; both fail on `ℓ²(ℕ)` (`exists_counterexample_literal_lemma_cont` and
  `exists_counterexample_literal_lemma_cont_two_sided_not_global`). Equation `(3.11)` also
  has typographical errors (`-\d \langle C(u_e), \Delta u\rangle` and `\|\cdot\| := Q_1 + Q_2`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2503_19842

/-! ### Equilibrium points and Lyapunov stability -/

/-- A curve `u : ℝ → V` solves the autonomous ODE `du/dt = X(u)` on `[t₀, ∞)`. -/
def IsAutonomousSolOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : V → V) (t₀ : ℝ) (u : ℝ → V) : Prop :=
  ∀ t ≥ t₀, HasDerivWithinAt u (X (u t)) (Set.Ici t₀) t
/-- Definition lemma for `IsAutonomousSolOn`. -/
theorem isAutonomousSolOn_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : V → V) (t₀ : ℝ) (u : ℝ → V) :
    IsAutonomousSolOn X t₀ u = ∀ t ≥ t₀, HasDerivWithinAt u (X (u t)) (Set.Ici t₀) t := rfl
/-- Characterization of `IsAutonomousSolOn`. -/
@[simp, grind =]
theorem isAutonomousSolOn_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : V → V) (t₀ : ℝ) (u : ℝ → V) :
    IsAutonomousSolOn X t₀ u ↔ ∀ t, t₀ ≤ t → HasDerivWithinAt u (X (u t)) (Set.Ici t₀) t := Iff.rfl

/-- A point `u_e` is an equilibrium point of a vector field `X` when `X u_e = 0`. -/
def IsEquilibriumPoint {V : Type*} [Zero V] (X : V → V) (u_e : V) : Prop := X u_e = 0
/-- Definition lemma for `IsEquilibriumPoint`. -/
theorem isEquilibriumPoint_def {V : Type*} [Zero V] (X : V → V) (u_e : V) :
    IsEquilibriumPoint X u_e = (X u_e = 0) := rfl
/-- Characterization of `IsEquilibriumPoint`. -/
@[simp, grind =]
theorem isEquilibriumPoint_iff {V : Type*} [Zero V] (X : V → V) (u_e : V) :
    IsEquilibriumPoint X u_e ↔ X u_e = 0 := Iff.rfl

/-- A constant curve at an equilibrium point solves `du/dt = X(u)` on `[t₀, ∞)`. -/
theorem IsEquilibriumPoint.const_isAutonomousSolOn {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {X : V → V} {u_e : V}
    (hu : IsEquilibriumPoint X u_e) (t₀ : ℝ) : IsAutonomousSolOn X t₀ (fun _ ↦ u_e) := fun t _ ↦ by
  rw [isEquilibriumPoint_iff] at hu; simpa [hu] using hasDerivWithinAt_const t (Set.Ici t₀) u_e

/-- Topological Lyapunov stability of `u_e` with respect to solution predicate `IsSol`. -/
def IsTopLyapunovStable {V : Type*} [TopologicalSpace V]
    (IsSol : ℝ → (ℝ → V) → Prop) (u_e : V) : Prop :=
  ∀ U : Set V, IsOpen U → u_e ∈ U → ∃ W : Set V, IsOpen W ∧ u_e ∈ W ∧
    ∀ t₀ : ℝ, ∀ u : ℝ → V, IsSol t₀ u → u t₀ ∈ W → ∀ t ≥ t₀, u t ∈ U
/-- Definition lemma for `IsTopLyapunovStable`. -/
theorem isTopLyapunovStable_def {V : Type*} [TopologicalSpace V] (IsSol : ℝ → (ℝ → V) → Prop)
    (u_e : V) : IsTopLyapunovStable IsSol u_e = ∀ U : Set V, IsOpen U → u_e ∈ U →
      ∃ W : Set V, IsOpen W ∧ u_e ∈ W ∧ ∀ t₀ u, IsSol t₀ u → u t₀ ∈ W → ∀ t ≥ t₀, u t ∈ U := rfl
/-- Characterization of `IsTopLyapunovStable`. -/
@[simp, grind =] theorem isTopLyapunovStable_iff {V : Type*} [TopologicalSpace V]
    (IsSol : ℝ → (ℝ → V) → Prop) (u_e : V) : IsTopLyapunovStable IsSol u_e ↔
      ∀ U : Set V, IsOpen U → u_e ∈ U → ∃ W : Set V, IsOpen W ∧ u_e ∈ W ∧
        ∀ t₀ u, IsSol t₀ u → u t₀ ∈ W → ∀ t, t₀ ≤ t → u t ∈ U := Iff.rfl

/-- Normed Lyapunov stability of `u_e` restricted to forward-invariant trajectories in `S`. -/
def IsNormLyapunovStableOn {V : Type*} [SeminormedAddCommGroup V]
    (IsSol : ℝ → (ℝ → V) → Prop) (S : Set V) (u_e : V) : Prop :=
  ∀ ε > (0 : ℝ), ∃ σ > (0 : ℝ), ∀ t₀ : ℝ, ∀ u : ℝ → V, IsSol t₀ u → u t₀ ∈ S →
    (∀ t ≥ t₀, u t ∈ S) → ‖u t₀ - u_e‖ < σ → ∀ t ≥ t₀, ‖u t - u_e‖ < ε
/-- Definition lemma for `IsNormLyapunovStableOn`. -/
theorem isNormLyapunovStableOn_def {V : Type*} [SeminormedAddCommGroup V]
    (IsSol : ℝ → (ℝ → V) → Prop) (S : Set V) (u_e : V) :
    IsNormLyapunovStableOn IsSol S u_e = ∀ ε > (0 : ℝ), ∃ σ > (0 : ℝ), ∀ t₀ u, IsSol t₀ u →
      u t₀ ∈ S → (∀ t ≥ t₀, u t ∈ S) → ‖u t₀ - u_e‖ < σ → ∀ t ≥ t₀, ‖u t - u_e‖ < ε := rfl
/-- Characterization of `IsNormLyapunovStableOn`. -/
@[simp, grind =] theorem isNormLyapunovStableOn_iff {V : Type*} [SeminormedAddCommGroup V]
    (IsSol : ℝ → (ℝ → V) → Prop) (S : Set V) (u_e : V) :
    IsNormLyapunovStableOn IsSol S u_e ↔ ∀ ε, 0 < ε → ∃ σ, 0 < σ ∧ ∀ t₀ u, IsSol t₀ u →
      u t₀ ∈ S → (∀ t, t₀ ≤ t → u t ∈ S) → ‖u t₀ - u_e‖ < σ → ∀ t, t₀ ≤ t → ‖u t - u_e‖ < ε :=
  Iff.rfl

/-- Normed Lyapunov stability of `u_e` on the whole space. -/
def IsNormLyapunovStable {V : Type*} [SeminormedAddCommGroup V]
    (IsSol : ℝ → (ℝ → V) → Prop) (u_e : V) : Prop := IsNormLyapunovStableOn IsSol Set.univ u_e
/-- Definition lemma for `IsNormLyapunovStable`. -/
theorem isNormLyapunovStable_def {V : Type*} [SeminormedAddCommGroup V]
    (IsSol : ℝ → (ℝ → V) → Prop) (u_e : V) :
    IsNormLyapunovStable IsSol u_e = IsNormLyapunovStableOn IsSol Set.univ u_e := rfl
/-- Characterization of `IsNormLyapunovStable`. -/
@[simp, grind =] theorem isNormLyapunovStable_iff {V : Type*} [SeminormedAddCommGroup V]
    (IsSol : ℝ → (ℝ → V) → Prop) (u_e : V) : IsNormLyapunovStable IsSol u_e ↔ ∀ ε, 0 < ε →
      ∃ σ, 0 < σ ∧ ∀ t₀ u, IsSol t₀ u → ‖u t₀ - u_e‖ < σ → ∀ t, t₀ ≤ t → ‖u t - u_e‖ < ε := by
  simp [IsNormLyapunovStable]

/-- On any seminormed group, topological and normed Lyapunov stability coincide. -/
theorem isTopLyapunovStable_iff_isNormLyapunovStable {V : Type*} [SeminormedAddCommGroup V]
    (IsSol : ℝ → (ℝ → V) → Prop) (u_e : V) :
    IsTopLyapunovStable IsSol u_e ↔ IsNormLyapunovStable IsSol u_e := by
  rw [isNormLyapunovStable_iff]; constructor
  · intro htop ε hε
    obtain ⟨W, hW_open, huW, hstab⟩ :=
      htop (Metric.ball u_e ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    obtain ⟨σ, hσ, hball⟩ := Metric.isOpen_iff.mp hW_open u_e huW
    refine ⟨σ, hσ, fun t₀ u hsol hu₀ t ht ↦ ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using
      hstab t₀ u hsol (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hu₀)) t ht
  · intro hnorm U hU huU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU u_e huU
    obtain ⟨σ, hσ, hstab⟩ := hnorm ε hε
    refine ⟨Metric.ball u_e σ, Metric.isOpen_ball, Metric.mem_ball_self hσ, ?_⟩
    intro t₀ u hsol hu₀ t ht; rw [Metric.mem_ball, dist_eq_norm] at hu₀
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hstab t₀ u hsol hu₀ t ht)

/-! ### Inner product and norm induced by positive-definite quadratic forms -/

section QuadraticNorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The sum `Q₁ v + Q₂ v` is nonnegative when `Q₁ + Q₂` is positive definite. -/
theorem energyCasimir_add_nonneg {Q₁ Q₂ : QuadraticForm ℝ V}
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (v : V) : 0 ≤ Q₁ v + Q₂ v := by
  by_cases hv : v = 0; · subst hv; simp
  · exact (hpos v hv).le

/-- Real inner product space core induced by `Q₁ + Q₂` via polarization. -/
@[instance_reducible] def energyCasimirInnerCore (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) : InnerProductSpace.Core ℝ V where
  inner u v := (1 / 2 : ℝ) * QuadraticMap.polarBilin (Q₁ + Q₂) u v
  conj_inner_symm u v := by simp [QuadraticMap.polar_comm]
  re_inner_nonneg u := by
    change 0 ≤ (1 / 2 : ℝ) * QuadraticMap.polarBilin (Q₁ + Q₂) u u
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, add_apply]
    linarith [energyCasimir_add_nonneg hpos u]
  add_left u v w := by simp [map_add, mul_add]
  smul_left u v r := by simp [smul_eq_mul]; ring
  definite u hu := by
    by_contra hne
    have hself : (1 / 2 : ℝ) * QuadraticMap.polarBilin (Q₁ + Q₂) u u = Q₁ u + Q₂ u := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, add_apply]
      ring
    linarith [hpos u hne]
/-- Definition lemma for the inner product of `energyCasimirInnerCore`. -/
theorem energyCasimirInnerCore_def (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) : (energyCasimirInnerCore Q₁ Q₂ hpos).inner =
      fun u v ↦ (1 / 2 : ℝ) * QuadraticMap.polarBilin (Q₁ + Q₂) u v := rfl
/-- Evaluation of the inner product of `energyCasimirInnerCore`. -/
theorem energyCasimirInnerCore_apply (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (u v : V) :
    (energyCasimirInnerCore Q₁ Q₂ hpos).inner u v =
      (1 / 2 : ℝ) * QuadraticMap.polarBilin (Q₁ + Q₂) u v := rfl
/-- Diagonal evaluation of the inner product of `energyCasimirInnerCore`. -/
theorem energyCasimirInnerCore_self (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (v : V) :
    (energyCasimirInnerCore Q₁ Q₂ hpos).inner v v = Q₁ v + Q₂ v := by
  simp only [energyCasimirInnerCore_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_self, nsmul_eq_mul, add_apply]; ring

/-- Type synonym equipping `V` with the norm and inner product induced by `Q₁ + Q₂`. -/
@[nolint unusedArguments] def WithQuadraticNorm (Q₁ Q₂ : QuadraticForm ℝ V)
    (_hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) : Type _ := V
/-- Definition lemma for `WithQuadraticNorm`. -/
theorem withQuadraticNorm_def (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) : WithQuadraticNorm Q₁ Q₂ hpos = V := rfl

/-- Canonical embedding of `V` into `WithQuadraticNorm Q₁ Q₂ hpos`. -/
def toQuadraticNorm (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (v : V) : WithQuadraticNorm Q₁ Q₂ hpos := v
/-- Canonical projection from `WithQuadraticNorm Q₁ Q₂ hpos` back to `V`. -/
def ofQuadraticNorm {Q₁ Q₂ : QuadraticForm ℝ V} {hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v}
    (w : WithQuadraticNorm Q₁ Q₂ hpos) : V := w
/-- Definition lemma for `toQuadraticNorm`. -/
theorem toQuadraticNorm_def (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (v : V) :
    toQuadraticNorm Q₁ Q₂ hpos v = v := rfl
/-- Definition lemma for `ofQuadraticNorm`. -/
theorem ofQuadraticNorm_def {Q₁ Q₂ : QuadraticForm ℝ V} {hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v}
    (w : WithQuadraticNorm Q₁ Q₂ hpos) : ofQuadraticNorm w = w := rfl
/-- Canceling `ofQuadraticNorm` with `toQuadraticNorm`. -/
@[simp, grind =] theorem ofQuadraticNorm_toQuadraticNorm (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (v : V) :
    ofQuadraticNorm (toQuadraticNorm Q₁ Q₂ hpos v) = v := rfl
/-- Canceling `toQuadraticNorm` with `ofQuadraticNorm`. -/
@[simp, grind =] theorem toQuadraticNorm_ofQuadraticNorm {Q₁ Q₂ : QuadraticForm ℝ V}
    {hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v} (w : WithQuadraticNorm Q₁ Q₂ hpos) :
    toQuadraticNorm Q₁ Q₂ hpos (ofQuadraticNorm w) = w := rfl

section WithQuadraticNormInstances

variable {Q₁ Q₂ : QuadraticForm ℝ V} {hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v}

instance instAddCommGroupWithQuadraticNorm : AddCommGroup (WithQuadraticNorm Q₁ Q₂ hpos) :=
  inferInstanceAs (AddCommGroup V)
instance instModuleWithQuadraticNorm : Module ℝ (WithQuadraticNorm Q₁ Q₂ hpos) :=
  inferInstanceAs (Module ℝ V)
instance instNormedAddCommGroupWithQuadraticNorm :
    NormedAddCommGroup (WithQuadraticNorm Q₁ Q₂ hpos) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WithQuadraticNorm Q₁ Q₂ hpos) _
    instAddCommGroupWithQuadraticNorm instModuleWithQuadraticNorm
    (energyCasimirInnerCore (V := V) Q₁ Q₂ hpos)
instance instInnerProductSpaceWithQuadraticNorm :
    InnerProductSpace ℝ (WithQuadraticNorm Q₁ Q₂ hpos) :=
  let core : InnerProductSpace.Core ℝ (WithQuadraticNorm Q₁ Q₂ hpos) :=
    energyCasimirInnerCore (V := V) Q₁ Q₂ hpos
  { core.toCore with
    norm_smul_le := fun r x ↦ by
      have hself : core.inner (r • x) (r • x) = (r * r) * core.inner x x := by
        rw [core.smul_left, ← core.conj_inner_symm, core.smul_left]; simp [mul_assoc]
      have hsq : Real.sqrt (core.inner (r • x) (r • x)) = |r| * Real.sqrt (core.inner x x) := by
        rw [hself, ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
      exact hsq.le
    norm_sq_eq_re_inner := fun x ↦ Real.sq_sqrt (core.re_inner_nonneg x) }

/-- `toQuadraticNorm` preserves zero. -/
@[simp] theorem toQuadraticNorm_zero : toQuadraticNorm Q₁ Q₂ hpos (0 : V) = 0 := rfl
/-- `toQuadraticNorm` preserves addition. -/
@[simp] theorem toQuadraticNorm_add (u v : V) : toQuadraticNorm Q₁ Q₂ hpos (u + v) =
    toQuadraticNorm Q₁ Q₂ hpos u + toQuadraticNorm Q₁ Q₂ hpos v := rfl
/-- `toQuadraticNorm` preserves subtraction. -/
@[simp] theorem toQuadraticNorm_sub (u v : V) : toQuadraticNorm Q₁ Q₂ hpos (u - v) =
    toQuadraticNorm Q₁ Q₂ hpos u - toQuadraticNorm Q₁ Q₂ hpos v := rfl
/-- `toQuadraticNorm` preserves negation. -/
@[simp] theorem toQuadraticNorm_neg (v : V) :
    toQuadraticNorm Q₁ Q₂ hpos (-v) = -toQuadraticNorm Q₁ Q₂ hpos v := rfl
/-- `toQuadraticNorm` preserves scalar multiplication. -/
@[simp] theorem toQuadraticNorm_smul (r : ℝ) (v : V) :
    toQuadraticNorm Q₁ Q₂ hpos (r • v) = r • toQuadraticNorm Q₁ Q₂ hpos v := rfl
/-- `ofQuadraticNorm` preserves zero. -/
@[simp] theorem ofQuadraticNorm_zero : ofQuadraticNorm (0 : WithQuadraticNorm Q₁ Q₂ hpos) = 0 := rfl
/-- `ofQuadraticNorm` preserves addition. -/
@[simp] theorem ofQuadraticNorm_add (u v : WithQuadraticNorm Q₁ Q₂ hpos) :
    ofQuadraticNorm (u + v) = ofQuadraticNorm u + ofQuadraticNorm v := rfl
/-- `ofQuadraticNorm` preserves subtraction. -/
@[simp] theorem ofQuadraticNorm_sub (u v : WithQuadraticNorm Q₁ Q₂ hpos) :
    ofQuadraticNorm (u - v) = ofQuadraticNorm u - ofQuadraticNorm v := rfl
/-- `ofQuadraticNorm` preserves negation. -/
@[simp] theorem ofQuadraticNorm_neg (w : WithQuadraticNorm Q₁ Q₂ hpos) :
    ofQuadraticNorm (-w) = -ofQuadraticNorm w := rfl
/-- `ofQuadraticNorm` preserves scalar multiplication. -/
@[simp] theorem ofQuadraticNorm_smul (r : ℝ) (w : WithQuadraticNorm Q₁ Q₂ hpos) :
    ofQuadraticNorm (r • w) = r • ofQuadraticNorm w := rfl

end WithQuadraticNormInstances

/-- Evaluation of the inner product on `WithQuadraticNorm` via `toQuadraticNorm`. -/
@[simp, grind =] theorem inner_toQuadraticNorm (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (u v : V) :
    inner ℝ (toQuadraticNorm Q₁ Q₂ hpos u) (toQuadraticNorm Q₁ Q₂ hpos v) =
      (1 / 2 : ℝ) * QuadraticMap.polarBilin (Q₁ + Q₂) u v := rfl

/-- Norm function `√(Q₁ v + Q₂ v)` associated with quadratic forms `Q₁` and `Q₂`. -/
def energyCasimirNorm (Q₁ Q₂ : QuadraticForm ℝ V) (v : V) : ℝ := Real.sqrt (Q₁ v + Q₂ v)
/-- Definition lemma for `energyCasimirNorm`. -/
theorem energyCasimirNorm_def (Q₁ Q₂ : QuadraticForm ℝ V) (v : V) :
    energyCasimirNorm Q₁ Q₂ v = Real.sqrt (Q₁ v + Q₂ v) := rfl
/-- Simplification lemma for `energyCasimirNorm`. -/
@[simp, grind =] theorem energyCasimirNorm_apply (Q₁ Q₂ : QuadraticForm ℝ V) (v : V) :
    energyCasimirNorm Q₁ Q₂ v = Real.sqrt (Q₁ v + Q₂ v) := rfl

/-- The squared norm on `WithQuadraticNorm Q₁ Q₂ hpos` equals `Q₁ v + Q₂ v`. -/
theorem norm_toQuadraticNorm_sq (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (v : V) :
    ‖toQuadraticNorm Q₁ Q₂ hpos v‖ ^ 2 = Q₁ v + Q₂ v := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, inner_toQuadraticNorm,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, add_apply]; ring
/-- The norm on `WithQuadraticNorm Q₁ Q₂ hpos` equals `energyCasimirNorm Q₁ Q₂`. -/
theorem norm_toQuadraticNorm_eq (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (v : V) :
    ‖toQuadraticNorm Q₁ Q₂ hpos v‖ = energyCasimirNorm Q₁ Q₂ v := by
  have heq := congrArg Real.sqrt (norm_toQuadraticNorm_sq Q₁ Q₂ hpos v)
  rwa [Real.sqrt_sq (norm_nonneg _)] at heq
/-- The squared norm of any element of `WithQuadraticNorm Q₁ Q₂ hpos`. -/
@[simp] theorem norm_withQuadraticNorm_sq {Q₁ Q₂ : QuadraticForm ℝ V}
    {hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v} (w : WithQuadraticNorm Q₁ Q₂ hpos) :
    ‖w‖ ^ 2 = Q₁ (ofQuadraticNorm w) + Q₂ (ofQuadraticNorm w) := by
  simpa using norm_toQuadraticNorm_sq Q₁ Q₂ hpos (ofQuadraticNorm w)

end QuadraticNorm

/-! ### Energy-Casimir stability theorem -/

/-- If `f : ℝ → ℝ` has zero right-sided derivative within `[t₀, ∞)`, it is constant on
`[t₀, ∞)`. -/
theorem eq_of_hasDerivWithinAt_Ici_zero {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ≥ t₀, HasDerivWithinAt f 0 (Set.Ici t₀) t) {t : ℝ} (ht : t ≥ t₀) :
    f t = f t₀ :=
  constant_of_has_deriv_right_zero
    (fun s hs ↦ (hf s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hf s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1))
    t (Set.right_mem_Icc.mpr ht)

section StabilityTheorems

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem add_sub_quad_of_bounds {Q₁ Q₂ : QuadraticForm ℝ V} {H C : V → ℝ}
    {dH dC : V →ₗ[ℝ] ℝ} {u_e : V} (hcrit : ∀ Δu : V, dH Δu + dC Δu = 0)
    (h₁ : ∀ Δu : V, Q₁ Δu ≤ H (u_e + Δu) - H u_e - dH Δu)
    (h₂ : ∀ Δu : V, Q₂ Δu ≤ C (u_e + Δu) - C u_e - dC Δu) (u : V) :
    Q₁ (u - u_e) + Q₂ (u - u_e) ≤ (H u + C u) - (H u_e + C u_e) := by
  have h1 := h₁ (u - u_e); have h2 := h₂ (u - u_e); have hc := hcrit (u - u_e)
  rw [add_sub_cancel] at h1 h2; linarith

/-- Nonlinear-constraint-manifold version of the energy-Casimir stability theorem. -/
theorem energyCasimir_stability_on_set (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (H C : V → ℝ) (u_e : V) (S : Set V)
    (IsSol : ℝ → (ℝ → V) → Prop) (hcont : ContinuousWithinAt (fun w : WithQuadraticNorm Q₁ Q₂ hpos
      ↦ H (ofQuadraticNorm w) + C (ofQuadraticNorm w)) (ofQuadraticNorm ⁻¹' S)
      (toQuadraticNorm Q₁ Q₂ hpos u_e))
    (hbound : ∀ u ∈ S, Q₁ (u - u_e) + Q₂ (u - u_e) ≤ (H u + C u) - (H u_e + C u_e))
    (hcons : ∀ t₀ : ℝ, ∀ u : ℝ → V, IsSol t₀ u → u t₀ ∈ S → (∀ t ≥ t₀, u t ∈ S) →
      ∀ t ≥ t₀, H (u t) = H (u t₀) ∧ C (u t) = C (u t₀)) :
    IsNormLyapunovStableOn (V := WithQuadraticNorm Q₁ Q₂ hpos)
      (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t)))
      (ofQuadraticNorm ⁻¹' S) (toQuadraticNorm Q₁ Q₂ hpos u_e) := by
  intro ε hε
  obtain ⟨σ, hσ, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨σ, hσ, fun t₀ w hsol hw₀ hwS hdist₀ t ht ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hcons_t := hcons t₀ (fun s ↦ ofQuadraticNorm (w s)) hsol hw₀ hwS t ht
  calc ‖w t - toQuadraticNorm Q₁ Q₂ hpos u_e‖ ^ 2
      = Q₁ (ofQuadraticNorm (w t) - u_e) + Q₂ (ofQuadraticNorm (w t) - u_e) := by simp
    _ ≤ (H (ofQuadraticNorm (w t)) + C (ofQuadraticNorm (w t))) - (H u_e + C u_e) :=
          hbound (ofQuadraticNorm (w t)) (hwS t ht)
    _ = (H (ofQuadraticNorm (w t₀)) + C (ofQuadraticNorm (w t₀))) - (H u_e + C u_e) := by
          rw [hcons_t.1, hcons_t.2]
    _ ≤ |(H (ofQuadraticNorm (w t₀)) + C (ofQuadraticNorm (w t₀))) - (H u_e + C u_e)| :=
          le_abs_self _
    _ = dist (H (ofQuadraticNorm (w t₀)) + C (ofQuadraticNorm (w t₀))) (H u_e + C u_e) :=
          (Real.dist_eq _ _).symm
    _ < ε ^ 2 := hδ hw₀ (by simpa [dist_eq_norm] using hdist₀)

/-- Invariant-subset version of the energy-Casimir stability theorem with explicit first-variation
cancellation and quadratic lower bounds. -/
theorem energyCasimir_stability_on (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (H C : V → ℝ) (dH dC : V →ₗ[ℝ] ℝ)
    (u_e : V) (S : Set V) (IsSol : ℝ → (ℝ → V) → Prop) (hcrit : ∀ Δu : V, dH Δu + dC Δu = 0)
    (hcont : ContinuousAt (fun w : WithQuadraticNorm Q₁ Q₂ hpos ↦
      H (ofQuadraticNorm w) + C (ofQuadraticNorm w)) (toQuadraticNorm Q₁ Q₂ hpos u_e))
    (hQ₁ : ∀ Δu : V, Q₁ Δu ≤ H (u_e + Δu) - H u_e - dH Δu)
    (hQ₂ : ∀ Δu : V, Q₂ Δu ≤ C (u_e + Δu) - C u_e - dC Δu)
    (hcons : ∀ t₀ : ℝ, ∀ u : ℝ → V, IsSol t₀ u → u t₀ ∈ S → (∀ t ≥ t₀, u t ∈ S) →
      ∀ t ≥ t₀, H (u t) = H (u t₀) ∧ C (u t) = C (u t₀)) :
    IsNormLyapunovStableOn (V := WithQuadraticNorm Q₁ Q₂ hpos)
      (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t)))
      (ofQuadraticNorm ⁻¹' S) (toQuadraticNorm Q₁ Q₂ hpos u_e) :=
  energyCasimir_stability_on_set Q₁ Q₂ hpos H C u_e S IsSol hcont.continuousWithinAt
    (fun u _ ↦ add_sub_quad_of_bounds hcrit hQ₁ hQ₂ u) hcons

/-- Energy-Casimir Lyapunov stability theorem on the whole space, yielding both normed and
topological Lyapunov stability. -/
theorem energyCasimir_stability (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (H C : V → ℝ) (dH dC : V →ₗ[ℝ] ℝ)
    (u_e : V) (IsSol : ℝ → (ℝ → V) → Prop) (hcrit : ∀ Δu : V, dH Δu + dC Δu = 0)
    (hcont : ContinuousAt (fun w : WithQuadraticNorm Q₁ Q₂ hpos ↦
      H (ofQuadraticNorm w) + C (ofQuadraticNorm w)) (toQuadraticNorm Q₁ Q₂ hpos u_e))
    (hQ₁ : ∀ Δu : V, Q₁ Δu ≤ H (u_e + Δu) - H u_e - dH Δu)
    (hQ₂ : ∀ Δu : V, Q₂ Δu ≤ C (u_e + Δu) - C u_e - dC Δu)
    (hcons : ∀ t₀ : ℝ, ∀ u : ℝ → V, IsSol t₀ u → ∀ t ≥ t₀,
      H (u t) = H (u t₀) ∧ C (u t) = C (u t₀)) :
    IsNormLyapunovStable (V := WithQuadraticNorm Q₁ Q₂ hpos)
        (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t))) (toQuadraticNorm Q₁ Q₂ hpos u_e) ∧
      IsTopLyapunovStable (V := WithQuadraticNorm Q₁ Q₂ hpos)
        (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t))) (toQuadraticNorm Q₁ Q₂ hpos u_e) := by
  have hnorm : IsNormLyapunovStable (V := WithQuadraticNorm Q₁ Q₂ hpos)
      (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t))) (toQuadraticNorm Q₁ Q₂ hpos u_e) := by
    simpa [IsNormLyapunovStable] using energyCasimir_stability_on Q₁ Q₂ hpos H C dH dC u_e Set.univ
      IsSol hcrit hcont hQ₁ hQ₂ (fun t₀ u hsol _ _ t ht ↦ hcons t₀ u hsol t ht)
  exact ⟨hnorm, (isTopLyapunovStable_iff_isNormLyapunovStable _ _).mpr hnorm⟩

/-- Derivative-based energy-Casimir stability theorem deriving conservation from vanishing
time derivatives of `H` and `C` along trajectories. -/
theorem energyCasimir_stability_of_hasDerivWithinAt (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (H C : V → ℝ) (dH dC : V →ₗ[ℝ] ℝ)
    (u_e : V) (IsSol : ℝ → (ℝ → V) → Prop) (hcrit : ∀ Δu : V, dH Δu + dC Δu = 0)
    (hcont : ContinuousAt (fun w : WithQuadraticNorm Q₁ Q₂ hpos ↦
      H (ofQuadraticNorm w) + C (ofQuadraticNorm w)) (toQuadraticNorm Q₁ Q₂ hpos u_e))
    (hQ₁ : ∀ Δu : V, Q₁ Δu ≤ H (u_e + Δu) - H u_e - dH Δu)
    (hQ₂ : ∀ Δu : V, Q₂ Δu ≤ C (u_e + Δu) - C u_e - dC Δu)
    (hH_deriv : ∀ t₀ : ℝ, ∀ u : ℝ → V, IsSol t₀ u →
      ∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ H (u s)) 0 (Set.Ici t₀) t)
    (hC_deriv : ∀ t₀ : ℝ, ∀ u : ℝ → V, IsSol t₀ u →
      ∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ C (u s)) 0 (Set.Ici t₀) t) :
    IsNormLyapunovStable (V := WithQuadraticNorm Q₁ Q₂ hpos)
        (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t))) (toQuadraticNorm Q₁ Q₂ hpos u_e) ∧
      IsTopLyapunovStable (V := WithQuadraticNorm Q₁ Q₂ hpos)
        (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t))) (toQuadraticNorm Q₁ Q₂ hpos u_e) :=
  energyCasimir_stability Q₁ Q₂ hpos H C dH dC u_e IsSol hcrit hcont hQ₁ hQ₂
    fun t₀ u hsol _t ht ↦ ⟨eq_of_hasDerivWithinAt_Ici_zero (hH_deriv t₀ u hsol) ht,
      eq_of_hasDerivWithinAt_Ici_zero (hC_deriv t₀ u hsol) ht⟩

/-! ### Repaired continuity lemma and combined stability corollary -/

/-- Set-restricted continuity at `u_e` of `H + C` in the quadratic norm from two-sided
quadratic bounds on `S`. -/
theorem continuousWithinAt_energyCasimir_of_quadratic_bounds_on (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (H C : V → ℝ) (u_e : V) (S : Set V) (a : ℝ)
    (hlb : ∀ u ∈ S, Q₁ (u - u_e) + Q₂ (u - u_e) ≤ (H u + C u) - (H u_e + C u_e))
    (hub : ∀ u ∈ S, (H u + C u) - (H u_e + C u_e) ≤ a * (Q₁ (u - u_e) + Q₂ (u - u_e))) :
    ContinuousWithinAt (fun w : WithQuadraticNorm Q₁ Q₂ hpos ↦
      H (ofQuadraticNorm w) + C (ofQuadraticNorm w))
      (ofQuadraticNorm ⁻¹' S) (toQuadraticNorm Q₁ Q₂ hpos u_e) := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hK : 0 < |a| + 1 := by positivity
  refine ⟨Real.sqrt (ε / (|a| + 1)), Real.sqrt_pos.mpr (div_pos hε hK), fun w hwS hdist ↦ ?_⟩
  have hnonneg := energyCasimir_add_nonneg hpos (ofQuadraticNorm w - u_e)
  have hlo : 0 ≤ (H (ofQuadraticNorm w) + C (ofQuadraticNorm w)) - (H u_e + C u_e) :=
    hnonneg.trans (hlb (ofQuadraticNorm w) hwS)
  have hhi : (H (ofQuadraticNorm w) + C (ofQuadraticNorm w)) - (H u_e + C u_e) ≤
      (|a| + 1) * ‖w - toQuadraticNorm Q₁ Q₂ hpos u_e‖ ^ 2 :=
    (hub (ofQuadraticNorm w) hwS).trans <| (mul_le_mul_of_nonneg_right
      ((le_abs_self a).trans (le_add_of_nonneg_right zero_le_one)) hnonneg).trans (by simp)
  have hsq_lt : ‖w - toQuadraticNorm Q₁ Q₂ hpos u_e‖ ^ 2 < ε / (|a| + 1) :=
    (pow_lt_pow_left₀ (by simpa [dist_eq_norm] using hdist) (norm_nonneg _) (by decide)).trans_eq
      (Real.sq_sqrt (div_pos hε hK).le)
  simp only [ofQuadraticNorm_toQuadraticNorm, Real.dist_eq, abs_of_nonneg hlo]
  exact hhi.trans_lt ((mul_lt_mul_of_pos_left hsq_lt hK).trans_eq (mul_div_cancel₀ ε hK.ne'))

/-- Repaired continuity lemma: under two-sided quadratic bounds and vanishing first variation
of `H + C` at `u_e`, `H + C` is continuous at `u_e` in the quadratic norm. -/
theorem continuousAt_energyCasimir_of_quadratic_bounds (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (H C : V → ℝ) (dH dC : V →ₗ[ℝ] ℝ)
    (u_e : V) (a₁ a₂ : ℝ) (hcrit : ∀ Δu : V, dH Δu + dC Δu = 0)
    (hQ₁_lb : ∀ Δu : V, Q₁ Δu ≤ H (u_e + Δu) - H u_e - dH Δu)
    (hQ₂_lb : ∀ Δu : V, Q₂ Δu ≤ C (u_e + Δu) - C u_e - dC Δu)
    (hQ₁_ub : ∀ Δu : V, H (u_e + Δu) - H u_e - dH Δu ≤ a₁ * (Q₁ Δu + Q₂ Δu))
    (hQ₂_ub : ∀ Δu : V, C (u_e + Δu) - C u_e - dC Δu ≤ a₂ * (Q₁ Δu + Q₂ Δu)) :
    ContinuousAt (fun w : WithQuadraticNorm Q₁ Q₂ hpos ↦
      H (ofQuadraticNorm w) + C (ofQuadraticNorm w)) (toQuadraticNorm Q₁ Q₂ hpos u_e) := by
  rw [← continuousWithinAt_univ]
  refine continuousWithinAt_energyCasimir_of_quadratic_bounds_on Q₁ Q₂ hpos H C u_e Set.univ
    (a₁ + a₂) (fun u _ ↦ add_sub_quad_of_bounds hcrit hQ₁_lb hQ₂_lb u) fun u _ ↦ ?_
  have h1 := hQ₁_ub (u - u_e); have h2 := hQ₂_ub (u - u_e); have hc := hcrit (u - u_e)
  rw [add_sub_cancel] at h1 h2; linarith

/-- Combined Lyapunov stability corollary from two-sided quadratic bounds and conservation. -/
theorem energyCasimir_stability_of_two_sided_bounds (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (H C : V → ℝ) (dH dC : V →ₗ[ℝ] ℝ)
    (u_e : V) (a₁ a₂ : ℝ) (IsSol : ℝ → (ℝ → V) → Prop) (hcrit : ∀ Δu : V, dH Δu + dC Δu = 0)
    (hQ₁_lb : ∀ Δu : V, Q₁ Δu ≤ H (u_e + Δu) - H u_e - dH Δu)
    (hQ₂_lb : ∀ Δu : V, Q₂ Δu ≤ C (u_e + Δu) - C u_e - dC Δu)
    (hQ₁_ub : ∀ Δu : V, H (u_e + Δu) - H u_e - dH Δu ≤ a₁ * (Q₁ Δu + Q₂ Δu))
    (hQ₂_ub : ∀ Δu : V, C (u_e + Δu) - C u_e - dC Δu ≤ a₂ * (Q₁ Δu + Q₂ Δu))
    (hcons : ∀ t₀ : ℝ, ∀ u : ℝ → V, IsSol t₀ u → ∀ t ≥ t₀,
      H (u t) = H (u t₀) ∧ C (u t) = C (u t₀)) :
    IsNormLyapunovStable (V := WithQuadraticNorm Q₁ Q₂ hpos)
        (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t))) (toQuadraticNorm Q₁ Q₂ hpos u_e) ∧
      IsTopLyapunovStable (V := WithQuadraticNorm Q₁ Q₂ hpos)
        (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t))) (toQuadraticNorm Q₁ Q₂ hpos u_e) :=
  energyCasimir_stability Q₁ Q₂ hpos H C dH dC u_e IsSol hcrit
    (continuousAt_energyCasimir_of_quadratic_bounds Q₁ Q₂ hpos H C dH dC u_e a₁ a₂
      hcrit hQ₁_lb hQ₂_lb hQ₁_ub hQ₂_ub) hQ₁_lb hQ₂_lb hcons

/-- Invariant-set stability corollary from two-sided quadratic bounds on `S`. -/
theorem energyCasimir_stability_on_set_of_two_sided_bounds (Q₁ Q₂ : QuadraticForm ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (H C : V → ℝ) (u_e : V) (S : Set V)
    (a : ℝ) (IsSol : ℝ → (ℝ → V) → Prop)
    (hlb : ∀ u ∈ S, Q₁ (u - u_e) + Q₂ (u - u_e) ≤ (H u + C u) - (H u_e + C u_e))
    (hub : ∀ u ∈ S, (H u + C u) - (H u_e + C u_e) ≤ a * (Q₁ (u - u_e) + Q₂ (u - u_e)))
    (hcons : ∀ t₀ : ℝ, ∀ u : ℝ → V, IsSol t₀ u → u t₀ ∈ S → (∀ t ≥ t₀, u t ∈ S) →
      ∀ t ≥ t₀, H (u t) = H (u t₀) ∧ C (u t) = C (u t₀)) :
    IsNormLyapunovStableOn (V := WithQuadraticNorm Q₁ Q₂ hpos)
      (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t)))
      (ofQuadraticNorm ⁻¹' S) (toQuadraticNorm Q₁ Q₂ hpos u_e) :=
  energyCasimir_stability_on_set Q₁ Q₂ hpos H C u_e S IsSol
    (continuousWithinAt_energyCasimir_of_quadratic_bounds_on Q₁ Q₂ hpos H C u_e S a hlb hub)
    hlb hcons

end StabilityTheorems

/-! ### Infinite-dimensional `ℓ²(ℕ)` counterexamples to the literal continuity lemma -/

private abbrev L2 := lp (fun _ : ℕ ↦ ℝ) 2
private def l2Single (k : ℕ) : L2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)
private theorem norm_l2Single (k : ℕ) : ‖l2Single k‖ = 1 := by simp [l2Single]
private theorem l2_sq_summable (v : L2) : Summable fun n : ℕ ↦ (v n) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
private theorem norm_sq_eq_tsum_l2 (v : L2) : ‖v‖ ^ 2 = ∑' n : ℕ, (v n) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
private theorem weight_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 :=
  div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
private theorem weighted_sq_summable (v : L2) :
    Summable fun n : ℕ ↦ (1 / ((n : ℝ) + 1) ^ 2) * (v n) ^ 2 :=
  (l2_sq_summable v).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    by simpa using mul_le_mul_of_nonneg_right (weight_le_one n) (sq_nonneg (v n))
private theorem weighted_bilin_summable (u v : L2) :
    Summable fun n : ℕ ↦ (1 / ((n : ℝ) + 1) ^ 2) * (u n * v n) := by
  refine ((l2_sq_summable u).add (l2_sq_summable v)).of_norm_bounded fun n ↦ ?_
  have h1 : ‖(1 / ((n : ℝ) + 1) ^ 2) * (u n * v n)‖ = (1 / ((n : ℝ) + 1) ^ 2) * |u n * v n| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have h2 : (1 / ((n : ℝ) + 1) ^ 2) * |u n * v n| ≤ 1 * (|u n| * |v n|) := by
    rw [← abs_mul]; exact mul_le_mul_of_nonneg_right (weight_le_one n) (abs_nonneg _)
  exact h1.trans_le <| h2.trans
    (by nlinarith [sq_nonneg (|u n| - |v n|), sq_abs (u n), sq_abs (v n)])

private def weightedL2Bilin : LinearMap.BilinForm ℝ L2 :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑' n : ℕ, (1 / ((n : ℝ) + 1) ^ 2) * (u n * v n))
    (fun u₁ u₂ v ↦ by
      rw [← (weighted_bilin_summable u₁ v).tsum_add (weighted_bilin_summable u₂ v)]
      exact tsum_congr fun n ↦ by simp only [lp.coeFn_add, Pi.add_apply]; ring)
    (fun a u v ↦ by
      rw [smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by
      rw [← (weighted_bilin_summable u v₁).tsum_add (weighted_bilin_summable u v₂)]
      exact tsum_congr fun n ↦ by simp only [lp.coeFn_add, Pi.add_apply]; ring)
    (fun a u v ↦ by
      rw [smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring)
private theorem weightedL2Bilin_isBounded :
    IsBoundedBilinearMap ℝ (fun p : L2 × L2 ↦ weightedL2Bilin p.1 p.2) where
  add_left := fun _ _ _ ↦ by simp
  smul_left := fun _ _ _ ↦ by simp
  add_right := fun _ _ _ ↦ by simp
  smul_right := fun _ _ _ ↦ by simp
  bound := by
    refine ⟨1, zero_lt_one, fun u v ↦ ?_⟩; rw [one_mul]
    have hconj : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
      rw [Real.holderConjugate_iff]; norm_num
    refine (norm_tsum_le_tsum_norm (weighted_bilin_summable u v).norm).trans <|
      le_trans (Summable.tsum_le_tsum (fun n ↦ ?_) (weighted_bilin_summable u v).norm
        (lp.summable_mul hconj u v)) (lp.tsum_mul_le_mul_norm' hconj u v)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (weight_le_one n)
      (mul_nonneg (abs_nonneg (u n)) (abs_nonneg (v n)))
private def weightedL2Q : QuadraticForm ℝ L2 := weightedL2Bilin.toQuadraticMap
private theorem weightedL2Q_apply (v : L2) :
    weightedL2Q v = ∑' n : ℕ, (1 / ((n : ℝ) + 1) ^ 2) * (v n) ^ 2 :=
  tsum_congr fun _ ↦ by simp only [sq]
private theorem weightedL2Q_nonneg (v : L2) : 0 ≤ weightedL2Q v := by
  rw [weightedL2Q_apply]; exact tsum_nonneg fun _ ↦ by positivity
private theorem weightedL2Q_le_norm_sq (v : L2) : weightedL2Q v ≤ ‖v‖ ^ 2 := by
  rw [weightedL2Q_apply, norm_sq_eq_tsum_l2]
  exact (weighted_sq_summable v).tsum_le_tsum
    (fun n ↦ by simpa using mul_le_mul_of_nonneg_right (weight_le_one n) (sq_nonneg (v n)))
    (l2_sq_summable v)
private theorem weightedL2Q_pos (v : L2) (hv : v ≠ 0) :
    0 < weightedL2Q v + (0 : QuadraticForm ℝ L2) v := by
  have hvfun : ∃ k : ℕ, v k ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hv (lp.ext (funext hzero))
  obtain ⟨k, hk⟩ := hvfun; rw [zero_apply, add_zero, weightedL2Q_apply]
  exact (by positivity : 0 < (1 / ((k : ℝ) + 1) ^ 2) * (v k) ^ 2).trans_le
    ((weighted_sq_summable v).le_tsum k fun _ _ ↦ by positivity)
private theorem weightedL2Q_single (k : ℕ) : weightedL2Q (l2Single k) = 1 / ((k : ℝ) + 1) ^ 2 := by
  rw [weightedL2Q_apply, tsum_eq_single k]; · simp [l2Single]
  · intro n hn; simp [l2Single, lp.single_apply, hn]
private theorem norm_toQuadraticNorm_l2Single (k : ℕ) :
    ‖toQuadraticNorm weightedL2Q 0 weightedL2Q_pos (l2Single k)‖ = 1 / ((k : ℝ) + 1) := by
  have hsq : ‖toQuadraticNorm weightedL2Q 0 weightedL2Q_pos (l2Single k)‖ ^ 2 =
      (1 / ((k : ℝ) + 1)) ^ 2 := by
    simpa [one_div, inv_pow] using
      (norm_toQuadraticNorm_sq weightedL2Q 0 weightedL2Q_pos (l2Single k)).trans
        (by simpa using weightedL2Q_single k)
  have heq := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at heq
private theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ L2 := by
  intro hfin; let N := Module.finrank ℝ L2
  have hli : LinearIndependent ℝ (fun i : Fin (N + 1) ↦ l2Single (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have heval := congrArg (fun x : L2 ↦ x (i : ℕ)) hc
    have hsum : (∑ j : Fin (N + 1), c j • l2Single (j : ℕ)) (i : ℕ) = c i := by
      simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        l2Single, lp.single_apply]
      rw [Finset.sum_eq_single i]; · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne (fun h ↦ hji (Fin.ext h.symm))]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rwa [hsum] at heval
  have hcard := hli.fintype_card_le_finrank; simp [N] at hcard
private theorem dist_l2Single_lt (k m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hk : 1 / δ < (k : ℝ)) :
    dist (toQuadraticNorm weightedL2Q 0 weightedL2Q_pos (l2Single (k + m)))
      (toQuadraticNorm weightedL2Q 0 weightedL2Q_pos 0) < δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + m + 1 := by positivity
  have hk' : 1 < (k : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hk
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [dist_eq_norm, toQuadraticNorm_zero, sub_zero, norm_toQuadraticNorm_l2Single, one_div]
  push_cast
  simpa only [one_div] using (div_lt_iff₀ hk_pos).mpr (by nlinarith : 1 < δ * ((k : ℝ) + m + 1))

/-- Counterexample on the infinite-dimensional real Hilbert space `ℓ²(ℕ)`: the upper bounds of
the literal continuity lemma together with `C^∞` smoothness and critical-point vanishing at
`u_e = 0` do not imply continuity of `H + C` at `u_e` in the quadratic norm. -/
theorem exists_counterexample_literal_lemma_cont :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (H C : V → ℝ) (u_e : V) (dH dC : V →L[ℝ] ℝ)
      (Q₁ Q₂ : QuadraticForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (a₁ a₂ : ℝ),
      ¬ FiniteDimensional ℝ V ∧ ContDiff ℝ ⊤ H ∧ ContDiff ℝ ⊤ C ∧ HasFDerivAt H dH u_e ∧
      HasFDerivAt C dC u_e ∧ (∀ Δu : V, dH Δu + dC Δu = 0) ∧
      (∀ Δu : V, H (u_e + Δu) - H u_e - dH Δu ≤ a₁ * (Q₁ Δu + Q₂ Δu)) ∧
      (∀ Δu : V, C (u_e + Δu) - C u_e - dC Δu ≤ a₂ * (Q₁ Δu + Q₂ Δu)) ∧
      ¬ ContinuousAt (fun w : WithQuadraticNorm Q₁ Q₂ hpos ↦
        H (ofQuadraticNorm w) + C (ofQuadraticNorm w)) (toQuadraticNorm Q₁ Q₂ hpos u_e) := by
  let H : L2 → ℝ := fun x ↦ -‖x‖ ^ 2; let C : L2 → ℝ := fun _ ↦ 0
  refine ⟨L2, inferInstance, inferInstance, inferInstance, H, C, 0, 0, 0, weightedL2Q, 0,
    weightedL2Q_pos, 0, 0, not_finiteDimensional_l2, (contDiff_norm_sq ℝ).neg, contDiff_const, ?_,
    hasFDerivAt_const 0 0, fun _ ↦ by simp, fun _ ↦ by simp [H], fun _ ↦ by simp [C],
    fun hc ↦ ?_⟩
  · have hzero : -(2 • innerSL ℝ (0 : L2)) = 0 := by simp
    exact hzero ▸ (hasStrictFDerivAt_norm_sq (0 : L2)).hasFDerivAt.neg
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hlt := hball (dist_l2Single_lt k 0 hδ hk)
    simp only [ofQuadraticNorm_toQuadraticNorm] at hlt
    have hdist : dist (H (l2Single (k + 0)) + C (l2Single (k + 0))) (H 0 + C 0) = 1 := by
      simp [H, C, norm_l2Single]
    linarith [hlt, hdist]

/-- Even with both two-sided quadratic bounds and critical-point vanishing at `u_e = 0`, a
`C^∞` functional on `ℓ²(ℕ)` can fail to be globally continuous in the quadratic norm. -/
theorem exists_counterexample_literal_lemma_cont_two_sided_not_global :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (H C : V → ℝ) (u_e : V) (dH dC : V →L[ℝ] ℝ)
      (Q₁ Q₂ : QuadraticForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < Q₁ v + Q₂ v) (a₁ a₂ : ℝ),
      ¬ FiniteDimensional ℝ V ∧ ContDiff ℝ ⊤ H ∧ ContDiff ℝ ⊤ C ∧ HasFDerivAt H dH u_e ∧
      HasFDerivAt C dC u_e ∧ (∀ Δu : V, dH Δu + dC Δu = 0) ∧
      (∀ Δu : V, Q₁ Δu ≤ H (u_e + Δu) - H u_e - dH Δu) ∧
      (∀ Δu : V, Q₂ Δu ≤ C (u_e + Δu) - C u_e - dC Δu) ∧
      (∀ Δu : V, H (u_e + Δu) - H u_e - dH Δu ≤ a₁ * (Q₁ Δu + Q₂ Δu)) ∧
      (∀ Δu : V, C (u_e + Δu) - C u_e - dC Δu ≤ a₂ * (Q₁ Δu + Q₂ Δu)) ∧
      ¬ Continuous (fun w : WithQuadraticNorm Q₁ Q₂ hpos ↦
        H (ofQuadraticNorm w) + C (ofQuadraticNorm w)) := by
  let f : ℝ → ℝ := fun t ↦ 3 / 2 - (1 / 2) * Real.cos (Real.pi * (t - 1))
  let H : L2 → ℝ := fun x ↦ f (‖x‖ ^ 2) * weightedL2Q x; let C : L2 → ℝ := fun _ ↦ 0
  have hf_bounds : ∀ t : ℝ, 1 ≤ f t ∧ f t ≤ 2 := fun t ↦ by
    have h1 := Real.neg_one_le_cos (Real.pi * (t - 1))
    have h2 := Real.cos_le_one (Real.pi * (t - 1)); constructor <;> dsimp [f] <;> linarith
  refine ⟨L2, inferInstance, inferInstance, inferInstance, H, C, 0, 0, 0, weightedL2Q, 0,
    weightedL2Q_pos, 2, 0, not_finiteDimensional_l2, ?_, contDiff_const, ?_,
    hasFDerivAt_const 0 0, fun _ ↦ by simp,
    fun Δu ↦ by simpa [H] using le_mul_of_one_le_left (weightedL2Q_nonneg Δu) (hf_bounds _).1,
    fun _ ↦ by simp [C],
    fun Δu ↦ by simpa [H] using mul_le_mul_of_nonneg_right (hf_bounds _).2 (weightedL2Q_nonneg Δu),
    fun _ ↦ by simp [C], fun hc ↦ ?_⟩
  · exact (contDiff_const.sub <| contDiff_const.mul <| Real.contDiff_cos.comp <|
      contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)).mul
      (weightedL2Bilin_isBounded.contDiff.comp (contDiff_id.prodMk contDiff_id))
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; refine Metric.eventually_nhds_iff.mpr ⟨c / 2, half_pos hc, fun x hx ↦ ?_⟩
    have hH_le : ‖H (0 + x) - H 0 - (0 : L2 →L[ℝ] ℝ) x‖ ≤ 2 * ‖x‖ ^ 2 := by
      have h0 : H 0 = 0 := by simp [H]
      rw [zero_add, h0, sub_zero, zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (hf_bounds _).1) (weightedL2Q_nonneg x))]
      exact (mul_le_mul_of_nonneg_right (hf_bounds _).2 (weightedL2Q_nonneg x)).trans
        (mul_le_mul_of_nonneg_left (weightedL2Q_le_norm_sq x) (by norm_num))
    have hx' : ‖x‖ < c / 2 := by simpa [dist_zero_right] using hx
    exact hH_le.trans (by nlinarith [norm_nonneg x])
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt (1 / 2) (by norm_num)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ); let u₀ := l2Single 0; let u₁ := u₀ + l2Single (k + 1)
    have hdist_w : dist (toQuadraticNorm weightedL2Q 0 weightedL2Q_pos u₁)
        (toQuadraticNorm weightedL2Q 0 weightedL2Q_pos u₀) < δ := by
      have hsub : dist (toQuadraticNorm weightedL2Q 0 weightedL2Q_pos u₁)
          (toQuadraticNorm weightedL2Q 0 weightedL2Q_pos u₀) =
          dist (toQuadraticNorm weightedL2Q 0 weightedL2Q_pos (l2Single (k + 1)))
            (toQuadraticNorm weightedL2Q 0 weightedL2Q_pos 0) := by simp [u₁, u₀, dist_eq_norm]
      rw [hsub]; exact dist_l2Single_lt k 1 hδ hk
    have hdisj : ∀ n : ℕ, (u₀ n + l2Single (k + 1) n) ^ 2 =
        (u₀ n) ^ 2 + (l2Single (k + 1) n) ^ 2 := fun n ↦ by
      by_cases hn0 : n = 0 <;> simp [u₀, l2Single, lp.single_apply, hn0]
    have hnorm_sum_sq : ‖u₁‖ ^ 2 = 2 := by
      have hfn : (fun n : ℕ ↦ (u₁ n) ^ 2) = fun n ↦ (u₀ n) ^ 2 + (l2Single (k + 1) n) ^ 2 :=
        funext fun n ↦ by simp only [u₁, lp.coeFn_add, Pi.add_apply, hdisj n]
      rw [norm_sq_eq_tsum_l2, hfn, (l2_sq_summable _).tsum_add (l2_sq_summable _),
        ← norm_sq_eq_tsum_l2, ← norm_sq_eq_tsum_l2, norm_l2Single, norm_l2Single]; norm_num
    have hQ_sum : 1 ≤ weightedL2Q u₁ := by
      have hsum : weightedL2Q u₁ = weightedL2Q u₀ + weightedL2Q (l2Single (k + 1)) := by
        rw [weightedL2Q_apply, weightedL2Q_apply, weightedL2Q_apply,
          ← (weighted_sq_summable u₀).tsum_add (weighted_sq_summable (l2Single (k + 1)))]
        refine tsum_congr fun n ↦ ?_; simp only [u₁, lp.coeFn_add, Pi.add_apply, hdisj n]; ring
      rw [hsum, weightedL2Q_single 0]; linarith [weightedL2Q_nonneg (l2Single (k + 1))]
    have hH0 : H u₀ = 1 := by simp [H, f, u₀, norm_l2Single, weightedL2Q_single 0]; norm_num
    have hH1 : 2 ≤ H u₁ := by
      have hf2 : f (‖u₁‖ ^ 2) = 2 := by rw [hnorm_sum_sq]; dsimp [f]; norm_num
      change 2 ≤ f (‖u₁‖ ^ 2) * weightedL2Q u₁; rw [hf2]; linarith
    have hlt := hball hdist_w; simp only [ofQuadraticNorm_toQuadraticNorm] at hlt
    have hdist_ge : (1 : ℝ) ≤ dist (H u₁ + C u₁) (H u₀ + C u₀) := by
      simp only [C, add_zero, hH0, Real.dist_eq]; rw [abs_of_nonneg (by linarith)]; linarith
    linarith [hlt, hdist_ge]

end Papers.arxiv_2503_19842
