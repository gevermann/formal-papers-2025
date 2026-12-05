module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyu Li, Xiangru Zhong, Bin Hu, Huan Zhang,
"Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems",
arXiv:2504.17102 (v1), https://arxiv.org/abs/2504.17102. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2504_17102.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Lyapunov Invariant Sets, Verification Conditions, and Neural Gram Metrics

Formalizes the verification and synthesis methodology for discrete-time nonlinear contraction
metrics from Haoyu Li, Xiangru Zhong, Bin Hu, and Huan Zhang, *Neural Contraction Metrics with
Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems* (`arXiv:2504.17102v1`,
`sections/method.tex`, lines 1–60):

1. **Invariant-set certification and exponential region of attraction**: box-restricted discrete
   Lyapunov condition, certified sublevel sets, forward invariance under minimal nonnegativity
   assumptions, equilibrium Lyapunov stability and exponential attraction under positive-definite
   quadratic bounds, and counterexamples illustrating the necessity of those candidate-Lyapunov
   hypotheses.
2. **Derivative-free contraction verification and violation loss**: pointwise quadratic contraction
   margin, box-and-perturbation verification disjunction, extraction of local matrix-norm
   contraction on the certified sublevel set, and exact equivalence with nonpositivity of the
   scalar `min`-based violation loss.
3. **Neural Gram metric parametrization**: symmetric positive-definite Gram parametrization
   `M(x) = μ I + R(x)ᵀ R(x)`, uniform Loewner lower bound `μ I ⪯ M(x)`, continuity and uniform
   continuity on bounded domains, and instantiation with feedforward artificial neural networks
   `NeuralNetwork.ANN` under `NeuralNetwork.relu`.

## Main declarations

- **Lyapunov invariant sets and stability**: `Papers.arxiv_2504_17102.lyapunovDiff`,
  `Papers.arxiv_2504_17102.lyapunovDiff_def`, `Papers.arxiv_2504_17102.lyapunovDiff_apply`,
  `Papers.arxiv_2504_17102.lyapunovBoxCondition`,
  `Papers.arxiv_2504_17102.lyapunovBoxCondition_def`,
  `Papers.arxiv_2504_17102.lyapunovBoxCondition_iff`,
  `Papers.arxiv_2504_17102.certifiedSublevel`, `Papers.arxiv_2504_17102.certifiedSublevel_def`,
  `Papers.arxiv_2504_17102.mem_certifiedSublevel_iff`,
  `Papers.arxiv_2504_17102.certifiedSublevel_subset`,
  `Papers.arxiv_2504_17102.isOpen_certifiedSublevel`,
  `Papers.arxiv_2504_17102.isBounded_certifiedSublevel`,
  `Papers.arxiv_2504_17102.mapsTo_certifiedSublevel_of_lyapunovBoxCondition`,
  `Papers.arxiv_2504_17102.IsLyapunovStableAt`,
  `Papers.arxiv_2504_17102.isLyapunovStableAt_def`,
  `Papers.arxiv_2504_17102.isLyapunovStableAt_iff`,
  `Papers.arxiv_2504_17102.lyapunovStable_and_expAttraction_of_lyapunovBoxCondition`,
  `Papers.arxiv_2504_17102.exists_not_mapsTo_certifiedSublevel_of_signed_lyapunov`,
  `Papers.arxiv_2504_17102.exists_not_attracting_of_semidefinite_lyapunov`.
- **Contraction verification and violation loss**: `Papers.arxiv_2504_17102.contractionMargin`,
  `Papers.arxiv_2504_17102.contractionMargin_def`,
  `Papers.arxiv_2504_17102.contractionMargin_apply`,
  `Papers.arxiv_2504_17102.contractionBoxCondition`,
  `Papers.arxiv_2504_17102.contractionBoxCondition_def`,
  `Papers.arxiv_2504_17102.contractionBoxCondition_iff`,
  `Papers.arxiv_2504_17102.localMetricContraction_of_contractionBoxCondition`,
  `Papers.arxiv_2504_17102.violationLoss`, `Papers.arxiv_2504_17102.violationLoss_def`,
  `Papers.arxiv_2504_17102.violationLoss_apply`,
  `Papers.arxiv_2504_17102.violationLoss_nonpos_iff`,
  `Papers.arxiv_2504_17102.contractionBoxCondition_iff_violationLoss_on_sublevel`,
  `Papers.arxiv_2504_17102.contractionBoxCondition_iff_violationLoss_on_box`.
- **Neural Gram metric parametrization**: `Papers.arxiv_2504_17102.gramMetric`,
  `Papers.arxiv_2504_17102.gramMetric_def`, `Papers.arxiv_2504_17102.gramMetric_apply`,
  `Papers.arxiv_2504_17102.isSymm_gramMetric`,
  `Papers.arxiv_2504_17102.posSemidef_gramMetric_sub_smul`,
  `Papers.arxiv_2504_17102.posDef_gramMetric`, `Papers.arxiv_2504_17102.quadForm_gramMetric`,
  `Papers.arxiv_2504_17102.continuous_gramMetric`,
  `Papers.arxiv_2504_17102.uniformContinuousOn_gramMetric_of_isBounded`,
  `Papers.arxiv_2504_17102.annMatrix`, `Papers.arxiv_2504_17102.annMatrix_def`,
  `Papers.arxiv_2504_17102.annMatrix_apply`, `Papers.arxiv_2504_17102.continuous_annMatrix`,
  `Papers.arxiv_2504_17102.continuous_annMatrix_relu`,
  `Papers.arxiv_2504_17102.uniformContinuousOn_gramMetric_annMatrix_relu`.

## Source correspondence

In `sections/method.tex` (`arXiv:2504.17102v1`, lines 1–60):
- Section 4.1, Theorem 3 (lines 7–13): `Papers.arxiv_2504_17102.lyapunovDiff`,
  `Papers.arxiv_2504_17102.lyapunovBoxCondition`, `Papers.arxiv_2504_17102.certifiedSublevel`,
  `Papers.arxiv_2504_17102.mapsTo_certifiedSublevel_of_lyapunovBoxCondition`,
  `Papers.arxiv_2504_17102.IsLyapunovStableAt`,
  `Papers.arxiv_2504_17102.lyapunovStable_and_expAttraction_of_lyapunovBoxCondition`,
  `Papers.arxiv_2504_17102.exists_not_mapsTo_certifiedSublevel_of_signed_lyapunov`,
  `Papers.arxiv_2504_17102.exists_not_attracting_of_semidefinite_lyapunov`.
- Section 4.2, Theorem 4 (lines 22–32): `Papers.arxiv_2504_17102.contractionMargin`,
  `Papers.arxiv_2504_17102.contractionBoxCondition`,
  `Papers.arxiv_2504_17102.localMetricContraction_of_contractionBoxCondition`.
- Section 4.3, Gram metric parametrization (lines 46–49): `Papers.arxiv_2504_17102.gramMetric`,
  `Papers.arxiv_2504_17102.isSymm_gramMetric`,
  `Papers.arxiv_2504_17102.posSemidef_gramMetric_sub_smul`,
  `Papers.arxiv_2504_17102.posDef_gramMetric`, `Papers.arxiv_2504_17102.quadForm_gramMetric`,
  `Papers.arxiv_2504_17102.continuous_gramMetric`,
  `Papers.arxiv_2504_17102.uniformContinuousOn_gramMetric_of_isBounded`,
  `Papers.arxiv_2504_17102.annMatrix`, `Papers.arxiv_2504_17102.continuous_annMatrix`,
  `Papers.arxiv_2504_17102.continuous_annMatrix_relu`,
  `Papers.arxiv_2504_17102.uniformContinuousOn_gramMetric_annMatrix_relu`.
- Section 4.3, Theorem 5 (lines 50–55): `Papers.arxiv_2504_17102.violationLoss`,
  `Papers.arxiv_2504_17102.violationLoss_nonpos_iff`,
  `Papers.arxiv_2504_17102.contractionBoxCondition_iff_violationLoss_on_sublevel`,
  `Papers.arxiv_2504_17102.contractionBoxCondition_iff_violationLoss_on_box`.

## Formalization notes

In summarizing the discrete-time Lyapunov region-of-attraction criterion of Yang et al. (2024),
Section 4.1, Theorem 3 (`sections/method.tex`, lines 7–13, `arXiv:2504.17102v1`) omits the
standing candidate-Lyapunov assumptions on `(V, ℬ, ρ)` — namely positivity of the sublevel
threshold `ρ > 0`, interior containment of the equilibrium `xStar ∈ interior ℬ`, and
positive-definite quadratic sandwich bounds `c₁ ‖x - xStar‖² ≤ V(x) ≤ c₂ ‖x - xStar‖²`
(`c₁, c₂ > 0`) on `ℬ`:
- Without nonnegativity of `V` on `ℬ`, forward invariance of `certifiedSublevel V ρV ℬ` can fail
  for smooth `V` and `f` when `κ > 1`, as witnessed by
  `Papers.arxiv_2504_17102.exists_not_mapsTo_certifiedSublevel_of_signed_lyapunov`.
- With `V ≥ 0` on `ℬ` and `κ, ρV > 0`, forward invariance holds
  (`Papers.arxiv_2504_17102.mapsTo_certifiedSublevel_of_lyapunovBoxCondition`), but without strict
  positive definiteness of `V` trajectories in `certifiedSublevel V ρV ℬ` need not converge to the
  equilibrium, as witnessed by
  `Papers.arxiv_2504_17102.exists_not_attracting_of_semidefinite_lyapunov`.
Restoring these candidate-Lyapunov hypotheses yields equilibrium invariance, forward invariance,
Lyapunov stability, and exponential attraction in
`Papers.arxiv_2504_17102.lyapunovStable_and_expAttraction_of_lyapunovBoxCondition`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_17102

/-! ### Lyapunov invariant-set condition, stability, and exponential attraction -/

section LyapunovCondition

/-- Discrete-time Lyapunov difference `F(x) = V(f(x)) - (1 - κ) V(x)` for a candidate Lyapunov
function `V : X → ℝ`, decay parameter `κ : ℝ`, and transition map `f : X → X`. -/
def lyapunovDiff {X : Type*} (V : X → ℝ) (κ : ℝ) (f : X → X) (x : X) : ℝ :=
  V (f x) - (1 - κ) * V x

/-- Curried definitional characterization of `Dynamics.lyapunovDiff`. -/
theorem lyapunovDiff_def {X : Type*} (V : X → ℝ) (κ : ℝ) (f : X → X) :
    lyapunovDiff V κ f = fun x ↦ V (f x) - (1 - κ) * V x := rfl

@[simp, grind =]
lemma lyapunovDiff_apply {X : Type*} (V : X → ℝ) (κ : ℝ) (f : X → X) (x : X) :
    lyapunovDiff V κ f x = V (f x) - (1 - κ) * V x := rfl

/-- Box-restricted Lyapunov verification condition asserting that every `x ∈ ℬ` either satisfies
`-lyapunovDiff V κ f x ≥ 0` together with `f x ∈ ℬ`, or satisfies `V x ≥ ρV`. -/
def lyapunovBoxCondition {X : Type*} (V : X → ℝ) (κ ρV : ℝ) (f : X → X) (ℬ : Set X) : Prop :=
  ∀ x ∈ ℬ, (-lyapunovDiff V κ f x ≥ 0 ∧ f x ∈ ℬ) ∨ V x ≥ ρV

/-- Definitional equality for `Dynamics.lyapunovBoxCondition`. -/
theorem lyapunovBoxCondition_def {X : Type*} (V : X → ℝ) (κ ρV : ℝ) (f : X → X) (ℬ : Set X) :
    lyapunovBoxCondition V κ ρV f ℬ =
      (∀ x ∈ ℬ, (-lyapunovDiff V κ f x ≥ 0 ∧ f x ∈ ℬ) ∨ V x ≥ ρV) := rfl

@[simp, grind =]
lemma lyapunovBoxCondition_iff {X : Type*} {V : X → ℝ} {κ ρV : ℝ} {f : X → X} {ℬ : Set X} :
    lyapunovBoxCondition V κ ρV f ℬ ↔
      ∀ x ∈ ℬ, (-lyapunovDiff V κ f x ≥ 0 ∧ f x ∈ ℬ) ∨ V x ≥ ρV := Iff.rfl

/-- Certified sublevel region `𝒳 = {x | V x < ρV} ∩ ℬ` inside a domain `ℬ`. -/
def certifiedSublevel {X : Type*} (V : X → ℝ) (ρV : ℝ) (ℬ : Set X) : Set X :=
  {x | V x < ρV} ∩ ℬ

/-- Definitional characterization of `Dynamics.certifiedSublevel`. -/
theorem certifiedSublevel_def {X : Type*} (V : X → ℝ) (ρV : ℝ) (ℬ : Set X) :
    certifiedSublevel V ρV ℬ = {x | V x < ρV} ∩ ℬ := rfl

@[simp, grind =]
lemma mem_certifiedSublevel_iff {X : Type*} {V : X → ℝ} {ρV : ℝ} {ℬ : Set X} {x : X} :
    x ∈ certifiedSublevel V ρV ℬ ↔ V x < ρV ∧ x ∈ ℬ := Iff.rfl

/-- `Dynamics.certifiedSublevel V ρV ℬ` is contained in the ambient set `ℬ`. -/
theorem certifiedSublevel_subset {X : Type*} (V : X → ℝ) (ρV : ℝ) (ℬ : Set X) :
    certifiedSublevel V ρV ℬ ⊆ ℬ :=
  Set.inter_subset_right

/-- If `ℬ` is open and `V` is continuous on `ℬ`, then `certifiedSublevel V ρV ℬ` is open. -/
theorem isOpen_certifiedSublevel {X : Type*} [TopologicalSpace X]
    {V : X → ℝ} {ρV : ℝ} {ℬ : Set X} (hV : ContinuousOn V ℬ) (hℬ : IsOpen ℬ) :
    IsOpen (certifiedSublevel V ρV ℬ) := by
  rw [certifiedSublevel_def, Set.inter_comm]
  exact hV.isOpen_inter_preimage hℬ isOpen_Iio

/-- If `ℬ` is bounded, then `certifiedSublevel V ρV ℬ` is bounded. -/
theorem isBounded_certifiedSublevel {X : Type*} [Bornology X]
    (V : X → ℝ) (ρV : ℝ) {ℬ : Set X} (hℬ : Bornology.IsBounded ℬ) :
    Bornology.IsBounded (certifiedSublevel V ρV ℬ) :=
  hℬ.subset Set.inter_subset_right

/-- Forward invariance of `certifiedSublevel V ρV ℬ` under `f` whenever `0 < κ`, `0 < ρV`, `V` is
nonnegative on `ℬ`, and `lyapunovBoxCondition V κ ρV f ℬ` holds. -/
theorem mapsTo_certifiedSublevel_of_lyapunovBoxCondition {X : Type*}
    {V : X → ℝ} {κ ρV : ℝ} {f : X → X} {ℬ : Set X}
    (hκ : 0 < κ) (hρV : 0 < ρV) (hV_nonneg : ∀ x ∈ ℬ, 0 ≤ V x)
    (hcond : lyapunovBoxCondition V κ ρV f ℬ) :
    Set.MapsTo f (certifiedSublevel V ρV ℬ) (certifiedSublevel V ρV ℬ) := by
  intro x hx
  rcases mem_certifiedSublevel_iff.mp hx with ⟨hxV, hxB⟩
  rcases hcond x hxB with ⟨hdiff, hfB⟩ | hxV_ge
  · rw [lyapunovDiff_apply] at hdiff
    have hVx : 0 ≤ V x := hV_nonneg x hxB
    refine mem_certifiedSublevel_iff.mpr ⟨?_, hfB⟩
    rcases le_or_gt κ 1 with hκ1 | hκ1
    · have hle : (1 - κ) * V x ≤ V x := by nlinarith
      linarith
    · have hnonpos : (1 - κ) * V x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hVx
      linarith
  · exact absurd hxV (not_lt.mpr hxV_ge)

/-- Lyapunov stability of discrete-time dynamics `f` at `xStar`: for every `ε > 0`, there exists
`δ > 0` such that `‖x₀ - xStar‖ < δ` implies `‖trajectory f k x₀ - xStar‖ < ε` for all `k : ℕ`. -/
def IsLyapunovStableAt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n),
    ‖x₀ - xStar‖ < δ → ∀ k : ℕ, ‖trajectory f k x₀ - xStar‖ < ε

/-- Definitional equality for `Dynamics.IsLyapunovStableAt`. -/
theorem isLyapunovStableAt_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsLyapunovStableAt f xStar =
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n),
        ‖x₀ - xStar‖ < δ → ∀ k : ℕ, ‖trajectory f k x₀ - xStar‖ < ε) := rfl

@[simp, grind =]
lemma isLyapunovStableAt_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsLyapunovStableAt f xStar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n),
        ‖x₀ - xStar‖ < δ → ∀ k : ℕ, ‖trajectory f k x₀ - xStar‖ < ε := Iff.rfl

/-- Under positivity `0 < κ` and `0 < ρV`, interior containment `xStar ∈ interior ℬ`, and
positive-definite quadratic sandwich bounds `c₁ ‖x - xStar‖² ≤ V x ≤ c₂ ‖x - xStar‖²` on `ℬ`
(`0 < c₁`, `0 < c₂`), `lyapunovBoxCondition V κ ρV f ℬ` certifies that `xStar` is a fixed point of
`f`, `certifiedSublevel V ρV ℬ` is forward invariant under `f`, `f` is Lyapunov stable at `xStar`,
and every trajectory starting in `certifiedSublevel V ρV ℬ` converges exponentially to `xStar`. -/
theorem lyapunovStable_and_expAttraction_of_lyapunovBoxCondition {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {κ ρV c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℬ : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hκ : 0 < κ) (hρV : 0 < ρV) (hxStar : xStar ∈ interior ℬ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hV : ∀ x ∈ ℬ, c₁ * ‖x - xStar‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x - xStar‖ ^ 2)
    (hcond : lyapunovBoxCondition V κ ρV f ℬ) :
    f xStar = xStar ∧
    Set.MapsTo f (certifiedSublevel V ρV ℬ) (certifiedSublevel V ρV ℬ) ∧
    IsLyapunovStableAt f xStar ∧
    ∃ C > 0, ∃ γ ∈ Set.Ico (0 : ℝ) 1,
      ∀ x₀ ∈ certifiedSublevel V ρV ℬ, ∀ k : ℕ,
        trajectory f k x₀ ∈ certifiedSublevel V ρV ℬ ∧
        ‖trajectory f k x₀ - xStar‖ ≤ C * γ ^ k * ‖x₀ - xStar‖ := by
  have hxStarB : xStar ∈ ℬ := interior_subset hxStar
  have hV_nonneg : ∀ x ∈ ℬ, 0 ≤ V x := fun x hx ↦
    (mul_nonneg hc₁.le (sq_nonneg _)).trans (hV x hx).1
  have hVxStar : V xStar = 0 := by
    have h := hV xStar hxStarB
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at h
    exact le_antisymm h.2 h.1
  have hmaps : Set.MapsTo f (certifiedSublevel V ρV ℬ) (certifiedSublevel V ρV ℬ) :=
    mapsTo_certifiedSublevel_of_lyapunovBoxCondition hκ hρV hV_nonneg hcond
  have hfix : f xStar = xStar := by
    rcases hcond xStar hxStarB with ⟨hdiff, hfB⟩ | hge
    · rw [lyapunovDiff_apply, hVxStar, mul_zero, sub_zero] at hdiff
      have hle : c₁ * ‖f xStar - xStar‖ ^ 2 ≤ 0 :=
        (hV (f xStar) hfB).1.trans (neg_nonneg.mp hdiff)
      have hsq : ‖f xStar - xStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc₁
      have hnorm : ‖f xStar - xStar‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    · linarith
  set α : ℝ := max (1 - κ) 0
  have hα₀ : 0 ≤ α := le_max_right _ _
  have hα₁ : α < 1 := max_lt (by linarith) zero_lt_one
  have hV_traj : ∀ x₀ ∈ certifiedSublevel V ρV ℬ, ∀ k : ℕ,
      V (trajectory f k x₀) ≤ α ^ k * V x₀ := by
    intro x₀ hx₀ k
    induction k with
    | zero => simp [trajectory_zero]
    | succ k ih =>
      have hxk : trajectory f k x₀ ∈ certifiedSublevel V ρV ℬ := trajectory_mem hmaps hx₀ k
      rcases mem_certifiedSublevel_iff.mp hxk with ⟨hxkV, hxkB⟩
      rcases hcond (trajectory f k x₀) hxkB with ⟨hdiff, _⟩ | hge
      · rw [lyapunovDiff_apply] at hdiff
        have hstep : V (f (trajectory f k x₀)) ≤ α * V (trajectory f k x₀) := by
          calc
            V (f (trajectory f k x₀)) ≤ (1 - κ) * V (trajectory f k x₀) := by linarith
            _ ≤ α * V (trajectory f k x₀) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (hV_nonneg _ hxkB)
        calc
          V (trajectory f (k + 1) x₀) = V (f (trajectory f k x₀)) := by rw [trajectory_succ]
          _ ≤ α * V (trajectory f k x₀) := hstep
          _ ≤ α * (α ^ k * V x₀) := mul_le_mul_of_nonneg_left ih hα₀
          _ = α ^ (k + 1) * V x₀ := by rw [pow_succ', mul_assoc]
      · exact absurd hxkV (not_lt.mpr hge)
  set C : ℝ := √(c₂ / c₁)
  set γ : ℝ := √α
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  have hγ₀ : 0 ≤ γ := Real.sqrt_nonneg α
  have hγ₁ : γ < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hα₀ hα₁
  have hexp : ∀ x₀ ∈ certifiedSublevel V ρV ℬ, ∀ k : ℕ,
      trajectory f k x₀ ∈ certifiedSublevel V ρV ℬ ∧
      ‖trajectory f k x₀ - xStar‖ ≤ C * γ ^ k * ‖x₀ - xStar‖ := by
    intro x₀ hx₀ k
    have hxk : trajectory f k x₀ ∈ certifiedSublevel V ρV ℬ := trajectory_mem hmaps hx₀ k
    refine ⟨hxk, ?_⟩
    have hlow : c₁ * ‖trajectory f k x₀ - xStar‖ ^ 2 ≤ V (trajectory f k x₀) :=
      (hV _ hxk.2).1
    have hhigh : V x₀ ≤ c₂ * ‖x₀ - xStar‖ ^ 2 := (hV _ hx₀.2).2
    have hchain : c₁ * ‖trajectory f k x₀ - xStar‖ ^ 2 ≤
        α ^ k * (c₂ * ‖x₀ - xStar‖ ^ 2) :=
      hlow.trans ((hV_traj x₀ hx₀ k).trans (mul_le_mul_of_nonneg_left hhigh (pow_nonneg hα₀ k)))
    have hdiv : ‖trajectory f k x₀ - xStar‖ ^ 2 ≤
        (c₂ / c₁) * α ^ k * ‖x₀ - xStar‖ ^ 2 := by
      rw [div_eq_mul_inv]
      have hmul := mul_le_mul_of_nonneg_left hchain (inv_nonneg.mpr hc₁.le)
      calc
        ‖trajectory f k x₀ - xStar‖ ^ 2 = c₁⁻¹ * (c₁ * ‖trajectory f k x₀ - xStar‖ ^ 2) := by
          field_simp [hc₁.ne']
        _ ≤ c₁⁻¹ * (α ^ k * (c₂ * ‖x₀ - xStar‖ ^ 2)) := hmul
        _ = c₂ * c₁⁻¹ * α ^ k * ‖x₀ - xStar‖ ^ 2 := by ring
    have hrhs_sq : (C * γ ^ k * ‖x₀ - xStar‖) ^ 2 =
        (c₂ / c₁) * α ^ k * ‖x₀ - xStar‖ ^ 2 := by
      calc
        (C * γ ^ k * ‖x₀ - xStar‖) ^ 2 = C ^ 2 * (γ ^ 2) ^ k * ‖x₀ - xStar‖ ^ 2 := by ring
        _ = (c₂ / c₁) * α ^ k * ‖x₀ - xStar‖ ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg hc₂.le hc₁.le), Real.sq_sqrt hα₀]
    have hrhs_nonneg : 0 ≤ C * γ ^ k * ‖x₀ - xStar‖ :=
      mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg hγ₀ k)) (norm_nonneg _)
    rw [← hrhs_sq] at hdiv
    exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp hdiv
  have hstab : IsLyapunovStableAt f xStar := by
    rw [isLyapunovStableAt_iff]
    intro ε hε
    obtain ⟨r, hr_pos, hrB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxStar)
    set δ : ℝ := min r (min √(ρV / c₂) (ε / C))
    have hsqrt_pos : 0 < √(ρV / c₂) := Real.sqrt_pos.mpr (div_pos hρV hc₂)
    have hδ_pos : 0 < δ := lt_min hr_pos (lt_min hsqrt_pos (div_pos hε hC_pos))
    refine ⟨δ, hδ_pos, fun x₀ hx₀ k ↦ ?_⟩
    have hx₀_r : ‖x₀ - xStar‖ < r := hx₀.trans_le (min_le_left _ _)
    have hx₀_sqrt : ‖x₀ - xStar‖ < √(ρV / c₂) :=
      hx₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx₀_ε : ‖x₀ - xStar‖ < ε / C :=
      hx₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hx₀B : x₀ ∈ ℬ := hrB (by simpa only [Metric.mem_ball, dist_eq_norm] using hx₀_r)
    have hx₀V : V x₀ < ρV := by
      have hsq : ‖x₀ - xStar‖ ^ 2 < ρV / c₂ := by
        calc
          ‖x₀ - xStar‖ ^ 2 < √(ρV / c₂) ^ 2 := by
            rw [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos hsqrt_pos]
            exact hx₀_sqrt
          _ = ρV / c₂ := Real.sq_sqrt (div_nonneg hρV.le hc₂.le)
      calc
        V x₀ ≤ c₂ * ‖x₀ - xStar‖ ^ 2 := (hV x₀ hx₀B).2
        _ < c₂ * (ρV / c₂) := mul_lt_mul_of_pos_left hsq hc₂
        _ = ρV := mul_div_cancel₀ ρV hc₂.ne'
    have hbound := (hexp x₀ ⟨hx₀V, hx₀B⟩ k).2
    have hγk : γ ^ k ≤ 1 := pow_le_one₀ hγ₀ hγ₁.le
    calc
      ‖trajectory f k x₀ - xStar‖ ≤ C * γ ^ k * ‖x₀ - xStar‖ := hbound
      _ ≤ C * 1 * ‖x₀ - xStar‖ := by gcongr
      _ = C * ‖x₀ - xStar‖ := by ring
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hx₀_ε hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  exact ⟨hfix, hmaps, hstab, C, hC_pos, γ, ⟨hγ₀, hγ₁⟩, hexp⟩

/-- Counterexample showing that without nonnegativity of `V` on `ℬ`, smooth `V` and `f` on
`EuclideanSpace ℝ (Fin 1)` with `0 < κ`, `0 < ρV`, `0 ∈ interior ℬ`, `V 0 = 0`, and `f 0 = 0` can
satisfy `lyapunovBoxCondition V κ ρV f ℬ` while `certifiedSublevel V ρV ℬ` fails to be forward
invariant under `f`. -/
theorem exists_not_mapsTo_certifiedSublevel_of_signed_lyapunov :
    ∃ (V : EuclideanSpace ℝ (Fin 1) → ℝ) (κ ρV : ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ℬ : Set (EuclideanSpace ℝ (Fin 1))),
      0 < κ ∧ 0 < ρV ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior ℬ ∧
      V 0 = 0 ∧ f 0 = 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) V ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      lyapunovBoxCondition V κ ρV f ℬ ∧
      ¬ Set.MapsTo f (certifiedSublevel V ρV ℬ) (certifiedSublevel V ρV ℬ) := by
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
  let ℬ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-2 : ℝ) 2}
  refine ⟨V, 2, 1, f, ℬ, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy0 : |y 0| < 1 := (PiLp.norm_apply_le y 0).trans_lt hy
    rw [abs_lt] at hy0
    exact ⟨by linarith, by linarith⟩
  · simp [V]
  · simp [f]
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff
  · exact contDiff_id.neg
  · rw [lyapunovBoxCondition_iff]
    intro x hx
    left
    refine ⟨?_, ?_⟩
    · simp only [lyapunovDiff_apply, V, f, PiLp.neg_apply]
      linarith
    · rcases hx with ⟨hx₁, hx₂⟩
      exact ⟨by simp [f]; linarith, by simp [f]; linarith⟩
  · intro hmaps
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-3 / 2 : ℝ))
    have hx₀ : x₀ ∈ certifiedSublevel V 1 ℬ := by
      rw [mem_certifiedSublevel_iff]
      refine ⟨by simp [V, x₀]; norm_num, ?_⟩
      change x₀.ofLp 0 ∈ Set.Icc (-2 : ℝ) 2
      simp only [Set.mem_Icc, x₀]
      norm_num
    have hfx₀ := mem_certifiedSublevel_iff.mp (hmaps hx₀)
    have hval : V (f x₀) = 3 / 2 := by
      simp only [V, f, PiLp.neg_apply, x₀]
      norm_num
    linarith [hfx₀.1]

/-- Counterexample showing that for a nonnegative positive-semidefinite function `V` on
`EuclideanSpace ℝ (Fin 2)` with `0 ∈ interior ℬ`, `V 0 = 0`, `0 < κ < 1`, and `0 < ρV`,
`lyapunovBoxCondition V κ ρV f ℬ` and forward invariance of `certifiedSublevel V ρV ℬ` can hold
while trajectories in `certifiedSublevel V ρV ℬ` fail to converge to `0`. -/
theorem exists_not_attracting_of_semidefinite_lyapunov :
    ∃ (V : EuclideanSpace ℝ (Fin 2) → ℝ) (κ ρV : ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ℬ : Set (EuclideanSpace ℝ (Fin 2))),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior ℬ ∧
      (∀ x, 0 ≤ V x) ∧ V 0 = 0 ∧ 0 < κ ∧ κ < 1 ∧ 0 < ρV ∧
      lyapunovBoxCondition V κ ρV f ℬ ∧
      Set.MapsTo f (certifiedSublevel V ρV ℬ) (certifiedSublevel V ρV ℬ) ∧
      ∃ x₀ ∈ certifiedSublevel V ρV ℬ,
        ¬ Filter.Tendsto (fun k ↦ trajectory f k x₀) Filter.atTop (nhds 0) := by
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0 / 2, x 1]
  let ℬ : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Set.Icc (-2 : ℝ) 2}
  have hκ₀ : (0 : ℝ) < 3 / 4 := by norm_num
  have hκ₁ : (3 / 4 : ℝ) < 1 := by norm_num
  have hρV : (0 : ℝ) < 1 := zero_lt_one
  have hV_nonneg : ∀ x, 0 ≤ V x := fun x ↦ sq_nonneg (x 0)
  have hcond : lyapunovBoxCondition V (3 / 4) 1 f ℬ := by
    rw [lyapunovBoxCondition_iff]
    intro x hx
    left
    refine ⟨?_, ?_⟩
    · simp only [lyapunovDiff_apply, V, f, Matrix.cons_val_zero]
      linarith
    · intro i
      fin_cases i
      · rcases hx 0 with ⟨hx₁, hx₂⟩
        change (f x).ofLp 0 ∈ Set.Icc (-2 : ℝ) 2
        simp only [f, Matrix.cons_val_zero, Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
      · change (f x).ofLp 1 ∈ Set.Icc (-2 : ℝ) 2
        simpa only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hx 1
  have hmaps : Set.MapsTo f (certifiedSublevel V 1 ℬ) (certifiedSublevel V 1 ℬ) :=
    mapsTo_certifiedSublevel_of_lyapunovBoxCondition hκ₀ hρV (fun x _ ↦ hV_nonneg x) hcond
  refine ⟨V, 3 / 4, 1, f, ℬ, ?_, hV_nonneg, ?_, hκ₀, hκ₁, hρV, hcond, hmaps, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) fun y hy i ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hyi : |y i| < 1 := (PiLp.norm_apply_le y i).trans_lt hy
    rw [abs_lt] at hyi
    exact ⟨by linarith, by linarith⟩
  · simp [V]
  · let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hx₀ : x₀ ∈ certifiedSublevel V 1 ℬ := by
      rw [mem_certifiedSublevel_iff]
      refine ⟨by simp [V, x₀], fun i ↦ ?_⟩
      fin_cases i
      · change x₀.ofLp 0 ∈ Set.Icc (-2 : ℝ) 2
        simp only [Set.mem_Icc, x₀, Matrix.cons_val_zero]
        norm_num
      · change x₀.ofLp 1 ∈ Set.Icc (-2 : ℝ) 2
        simp only [Set.mem_Icc, x₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
    have htraj : ∀ k : ℕ, trajectory f k x₀ = x₀ := by
      intro k
      induction k with
      | zero => exact trajectory_zero f x₀
      | succ k ih =>
        rw [trajectory_succ, ih]
        ext i
        fin_cases i <;> simp [f, x₀]
    refine ⟨x₀, hx₀, fun htend ↦ ?_⟩
    simp_rw [htraj] at htend
    have heq : x₀ = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := x₀)) htend
    have h1 : x₀ 1 = 0 := by rw [heq]; simp
    simp [x₀] at h1

end LyapunovCondition

/-! ### Derivative-free contraction verification and scalar violation loss -/

section ContractionVerification

/-- Pointwise quadratic contraction margin
`G(x, δ) = (f(x) - f(x + δ))ᵀ M(f(x)) (f(x) - f(x + δ)) - ρ² δᵀ M(x) δ`. -/
def contractionMargin {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (ρ : ℝ) (x δ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quadForm (M (f x)) (f x - f (x + δ)) - ρ ^ 2 * quadForm (M x) δ

/-- Curried definitional characterization of `Dynamics.contractionMargin`. -/
theorem contractionMargin_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    contractionMargin f M ρ =
      fun x δ ↦ quadForm (M (f x)) (f x - f (x + δ)) - ρ ^ 2 * quadForm (M x) δ := rfl

@[simp, grind =]
lemma contractionMargin_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (ρ : ℝ) (x δ : EuclideanSpace ℝ (Fin n)) :
    contractionMargin f M ρ x δ =
      quadForm (M (f x)) (f x - f (x + δ)) - ρ ^ 2 * quadForm (M x) δ := rfl

/-- Box-and-perturbation contraction verification condition over `(x, δ) ∈ ℬ × B(0; ε)`:
either `-contractionMargin f M ρ x δ ≥ 0`, `x + δ ∉ ℬ`, `V x ≥ ρV`, or `V (x + δ) ≥ ρV`. -/
def contractionBoxCondition {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρV ρ ε : ℝ) (ℬ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ ℬ, ∀ δ ∈ infBall 0 ε,
    (-contractionMargin f M ρ x δ ≥ 0) ∨ (x + δ ∉ ℬ) ∨ (V x ≥ ρV) ∨ (V (x + δ) ≥ ρV)

/-- Definitional equality for `Dynamics.contractionBoxCondition`. -/
theorem contractionBoxCondition_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρV ρ ε : ℝ) (ℬ : Set (EuclideanSpace ℝ (Fin n))) :
    contractionBoxCondition f M V ρV ρ ε ℬ =
      (∀ x ∈ ℬ, ∀ δ ∈ infBall 0 ε,
        (-contractionMargin f M ρ x δ ≥ 0) ∨ (x + δ ∉ ℬ) ∨ (V x ≥ ρV) ∨ (V (x + δ) ≥ ρV)) := rfl

@[simp, grind =]
lemma contractionBoxCondition_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρV ρ ε : ℝ} {ℬ : Set (EuclideanSpace ℝ (Fin n))} :
    contractionBoxCondition f M V ρV ρ ε ℬ ↔
      ∀ x ∈ ℬ, ∀ δ ∈ infBall 0 ε,
        (-contractionMargin f M ρ x δ ≥ 0) ∨ (x + δ ∉ ℬ) ∨ (V x ≥ ρV) ∨ (V (x + δ) ≥ ρV) :=
  Iff.rfl

/-- On a forward-invariant certified sublevel set where `M` is positive semidefinite,
`contractionBoxCondition f M V ρV ρ ε ℬ` with `0 ≤ ρ` implies the local matrix-norm contraction
inequality `matrixNorm (M (f x)) (f x - f y) ≤ ρ * matrixNorm (M x) (x - y)` for all
`x ∈ certifiedSublevel V ρV ℬ` and `y ∈ infBall x ε ∩ certifiedSublevel V ρV ℬ`. -/
theorem localMetricContraction_of_contractionBoxCondition {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ρV ρ ε : ℝ}
    {ℬ : Set (EuclideanSpace ℝ (Fin n))}
    (hM : ∀ z ∈ certifiedSublevel V ρV ℬ, (M z).PosSemidef)
    (hinv : Set.MapsTo f (certifiedSublevel V ρV ℬ) (certifiedSublevel V ρV ℬ))
    (hρ : 0 ≤ ρ)
    (hcond : contractionBoxCondition f M V ρV ρ ε ℬ) :
    ∀ x ∈ certifiedSublevel V ρV ℬ, ∀ y ∈ infBall x ε ∩ certifiedSublevel V ρV ℬ,
      matrixNorm (M (f x)) (f x - f y) ≤ ρ * matrixNorm (M x) (x - y) := by
  intro x hx y ⟨hy_ball, hy_sub⟩
  rcases mem_certifiedSublevel_iff.mp hx with ⟨hxV, hxB⟩
  rcases mem_certifiedSublevel_iff.mp hy_sub with ⟨hyV, hyB⟩
  have hδ : y - x ∈ infBall 0 ε := sub_mem_infBall_zero_iff.mpr hy_ball
  have hadd : x + (y - x) = y := add_sub_cancel x y
  rcases hcond x hxB (y - x) hδ with hG | hnotB | hxV_ge | hyV_ge
  · rw [contractionMargin_apply, hadd] at hG
    have hq_sym : quadForm (M x) (y - x) = quadForm (M x) (x - y) := by
      rw [← neg_sub x y, quadForm_neg]
    have hq_le : quadForm (M (f x)) (f x - f y) ≤ ρ ^ 2 * quadForm (M x) (x - y) := by
      rw [hq_sym] at hG
      linarith
    have hsq : matrixNorm (M (f x)) (f x - f y) ^ 2 ≤ (ρ * matrixNorm (M x) (x - y)) ^ 2 := by
      rw [mul_pow, matrixNorm_sq_of_posSemidef (hM (f x) (hinv hx)),
        matrixNorm_sq_of_posSemidef (hM x hx)]
      exact hq_le
    exact (sq_le_sq₀ (matrixNorm_nonneg _ _) (mul_nonneg hρ (matrixNorm_nonneg _ _))).mp hsq
  · rw [hadd] at hnotB
    exact absurd hyB hnotB
  · exact absurd hxV (not_lt.mpr hxV_ge)
  · rw [hadd] at hyV_ge
    exact absurd hyV (not_lt.mpr hyV_ge)

/-- Scalar violation loss
`L_violate(x, δ; V, ρV) = min(G(x, δ), min(ρV - V(x), ρV - V(x + δ)))`
encoding the sublevel-restricted contraction verification disjunction. -/
def violationLoss {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ρV : ℝ)
    (x δ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min (G x δ) (min (ρV - V x) (ρV - V (x + δ)))

/-- Curried definitional characterization of `Dynamics.violationLoss`. -/
theorem violationLoss_def {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ρV : ℝ) :
    violationLoss G V ρV =
      fun x δ ↦ min (G x δ) (min (ρV - V x) (ρV - V (x + δ))) := rfl

@[simp, grind =]
lemma violationLoss_apply {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ρV : ℝ)
    (x δ : EuclideanSpace ℝ (Fin n)) :
    violationLoss G V ρV x δ = min (G x δ) (min (ρV - V x) (ρV - V (x + δ))) := rfl

/-- Nonpositivity of `violationLoss G V ρV x δ` is equivalent to the disjunction
`(-G x δ ≥ 0) ∨ (V x ≥ ρV) ∨ (V (x + δ) ≥ ρV)`. -/
theorem violationLoss_nonpos_iff {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ρV : ℝ}
    {x δ : EuclideanSpace ℝ (Fin n)} :
    violationLoss G V ρV x δ ≤ 0 ↔
      (-G x δ ≥ 0) ∨ (V x ≥ ρV) ∨ (V (x + δ) ≥ ρV) := by
  rw [violationLoss_apply, min_le_iff, min_le_iff]
  constructor
  · rintro (hG | hVx | hVxd)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (hG | hVx | hVxd)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

/-- Equivalence between `contractionBoxCondition f M V ρV ρ ε ℬ` and nonpositivity of
`violationLoss (contractionMargin f M ρ) V ρV x δ` for all `x ∈ certifiedSublevel V ρV ℬ` and
`δ ∈ infBall 0 ε` satisfying `x + δ ∈ ℬ`. -/
theorem contractionBoxCondition_iff_violationLoss_on_sublevel {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ρV ρ ε : ℝ}
    {ℬ : Set (EuclideanSpace ℝ (Fin n))} :
    contractionBoxCondition f M V ρV ρ ε ℬ ↔
      ∀ x ∈ certifiedSublevel V ρV ℬ, ∀ δ ∈ infBall 0 ε, x + δ ∈ ℬ →
        violationLoss (contractionMargin f M ρ) V ρV x δ ≤ 0 := by
  rw [contractionBoxCondition_iff]
  constructor
  · intro hcond x hx δ hδ hxd
    rw [violationLoss_nonpos_iff]
    rcases hcond x hx.2 δ hδ with hG | hnotB | hVx | hVxd
    · exact Or.inl hG
    · exact absurd hxd hnotB
    · exact Or.inr (Or.inl hVx)
    · exact Or.inr (Or.inr hVxd)
  · intro hloss x hxB δ hδ
    rcases le_or_gt ρV (V x) with hVx | hVx
    · exact Or.inr (Or.inr (Or.inl hVx))
    · by_cases hxd : x + δ ∈ ℬ
      · rcases violationLoss_nonpos_iff.mp (hloss x ⟨hVx, hxB⟩ δ hδ hxd) with hG | hVx' | hVxd
        · exact Or.inl hG
        · exact Or.inr (Or.inr (Or.inl hVx'))
        · exact Or.inr (Or.inr (Or.inr hVxd))
      · exact Or.inr (Or.inl hxd)

/-- Equivalence between `contractionBoxCondition f M V ρV ρ ε ℬ` and nonpositivity of
`violationLoss (contractionMargin f M ρ) V ρV x δ` for all `x ∈ ℬ` and `δ ∈ infBall 0 ε`
satisfying `x + δ ∈ ℬ`. -/
theorem contractionBoxCondition_iff_violationLoss_on_box {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ρV ρ ε : ℝ}
    {ℬ : Set (EuclideanSpace ℝ (Fin n))} :
    contractionBoxCondition f M V ρV ρ ε ℬ ↔
      ∀ x ∈ ℬ, ∀ δ ∈ infBall 0 ε, x + δ ∈ ℬ →
        violationLoss (contractionMargin f M ρ) V ρV x δ ≤ 0 := by
  rw [contractionBoxCondition_iff]
  constructor
  · intro hcond x hxB δ hδ hxd
    rw [violationLoss_nonpos_iff]
    rcases hcond x hxB δ hδ with hG | hnotB | hVx | hVxd
    · exact Or.inl hG
    · exact absurd hxd hnotB
    · exact Or.inr (Or.inl hVx)
    · exact Or.inr (Or.inr hVxd)
  · intro hloss x hxB δ hδ
    by_cases hxd : x + δ ∈ ℬ
    · rcases violationLoss_nonpos_iff.mp (hloss x hxB δ hδ hxd) with hG | hVx | hVxd
      · exact Or.inl hG
      · exact Or.inr (Or.inr (Or.inl hVx))
      · exact Or.inr (Or.inr (Or.inr hVxd))
    · exact Or.inr (Or.inl hxd)

end ContractionVerification

/-! ### Neural Gram metric parametrization -/

section GramMetric

/-- Gram contraction-metric parametrization `M(x) = μ I + R(x)ᵀ R(x)` mapping each state `x`
to a symmetric `n × n` real matrix shifted by `μ • 1`. -/
def gramMetric {m n : ℕ} (μ : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  μ • 1 + (R x)ᵀ * R x

/-- Curried definitional characterization of `Dynamics.gramMetric`. -/
theorem gramMetric_def {m n : ℕ} (μ : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) :
    gramMetric μ R = fun x ↦ μ • 1 + (R x)ᵀ * R x := rfl

@[simp, grind =]
lemma gramMetric_apply {m n : ℕ} (μ : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gramMetric μ R x = μ • 1 + (R x)ᵀ * R x := rfl

/-- Symmetry `(gramMetric μ R x).IsSymm` of the Gram metric matrix at every state `x`. -/
theorem isSymm_gramMetric {m n : ℕ} (μ : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (gramMetric μ R x).IsSymm := by
  rw [Matrix.IsSymm, gramMetric_apply, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Uniform Loewner lower bound `(gramMetric μ R x - μ • 1).PosSemidef`, i.e. `μ I ⪯ M(x)`. -/
theorem posSemidef_gramMetric_sub_smul {m n : ℕ} (μ : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (gramMetric μ R x - μ • 1).PosSemidef := by
  rw [gramMetric_apply, add_sub_cancel_left]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (by simp [Matrix.IsSymm, Matrix.transpose_mul])) fun v ↦ ?_
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((R x *ᵥ v) i)

/-- For `0 < μ`, `gramMetric μ R x` is positive definite at every state `x`. -/
theorem posDef_gramMetric {m n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (R : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (gramMetric μ R x).PosDef :=
  posDef_of_pos_of_posSemidef_sub hμ (posSemidef_gramMetric_sub_smul μ R x)

/-- Quadratic form evaluation for `Dynamics.gramMetric`:
`vᵀ (μ I + R(x)ᵀ R(x)) v = μ ‖v‖² + ‖R(x) v‖²`. -/
theorem quadForm_gramMetric {m n : ℕ} (μ : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    quadForm (gramMetric μ R x) v =
      μ * ‖v‖ ^ 2 + ‖(WithLp.toLp 2 (R x *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  rw [gramMetric_apply, quadForm_add_matrix, quadForm_smul_matrix, quadForm_one,
    quadForm_transpose_mul_self]

/-- Continuity of `gramMetric μ R` whenever the matrix factor `R` is continuous. -/
theorem continuous_gramMetric {m n : ℕ} (μ : ℝ)
    {R : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (hR : Continuous R) :
    Continuous (gramMetric μ R) := by
  refine continuous_matrix fun i j ↦ ?_
  have hentry : ∀ (k : Fin m) (l : Fin n), Continuous (fun x ↦ R x k l) := fun k l ↦
    ((continuous_apply l).comp
      (continuous_apply k : Continuous fun A : Matrix (Fin m) (Fin n) ℝ ↦ A k)).comp hR
  simp_rw [gramMetric_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact continuous_const.add
    (continuous_finsetSum Finset.univ fun k _ ↦ (hentry k i).mul (hentry k j))

/-- On any bounded subset `𝒳` of `EuclideanSpace ℝ (Fin n)`, continuity of `R` implies uniform
continuity of `gramMetric μ R` on `𝒳`. -/
theorem uniformContinuousOn_gramMetric_of_isBounded {m n : ℕ} (μ : ℝ)
    {R : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (h𝒳 : Bornology.IsBounded 𝒳) (hR : Continuous R) :
    UniformContinuousOn (gramMetric μ R) 𝒳 :=
  (h𝒳.isCompact_closure.uniformContinuousOn_of_continuous
    (continuous_gramMetric μ hR).continuousOn).mono subset_closure

/-- Matrix-valued realization `EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ` of an
artificial neural network `Φ : NeuralNetwork.ANN` with `Φ.inDim = n` and `Φ.outDim = m * n`,
reshaping the output vector via `finProdFinEquiv`. -/
def annMatrix {m n : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = n) (hout : Φ.outDim = m * n)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Φ.realizeAt a hin hout x.ofLp (finProdFinEquiv (i, j))

/-- Curried definitional characterization of `Dynamics.annMatrix`. -/
theorem annMatrix_def {m n : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = n) (hout : Φ.outDim = m * n) :
    annMatrix Φ a hin hout =
      fun x ↦ Matrix.of fun i j ↦ Φ.realizeAt a hin hout x.ofLp (finProdFinEquiv (i, j)) := rfl

@[simp, grind =]
lemma annMatrix_apply {m n : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = n) (hout : Φ.outDim = m * n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    annMatrix Φ a hin hout x i j =
      Φ.realizeAt a hin hout x.ofLp (finProdFinEquiv (i, j)) := rfl

/-- For every continuous scalar activation `a : ℝ → ℝ`, `annMatrix Φ a hin hout` is continuous. -/
theorem continuous_annMatrix {m n : ℕ} (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Continuous a) (hin : Φ.inDim = n) (hout : Φ.outDim = m * n) :
    Continuous (annMatrix Φ a hin hout) := by
  refine continuous_matrix fun i j ↦ ?_
  exact (continuous_apply (finProdFinEquiv (i, j))).comp
    ((Φ.continuous_realizeAt ha hin hout).comp (PiLp.continuous_ofLp 2 _))

/-- Continuity of the ReLU neural matrix map `annMatrix Φ NeuralNetwork.relu hin hout`. -/
theorem continuous_annMatrix_relu {m n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n) (hout : Φ.outDim = m * n) :
    Continuous (annMatrix Φ NeuralNetwork.relu hin hout) :=
  continuous_annMatrix Φ NeuralNetwork.continuous_relu hin hout

/-- On any bounded subset `𝒳` of `EuclideanSpace ℝ (Fin n)`, the ReLU-network Gram metric
`gramMetric μ (annMatrix Φ NeuralNetwork.relu hin hout)` is uniformly continuous on `𝒳`. -/
theorem uniformContinuousOn_gramMetric_annMatrix_relu {m n : ℕ} (μ : ℝ)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = m * n)
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (h𝒳 : Bornology.IsBounded 𝒳) :
    UniformContinuousOn (gramMetric μ (annMatrix Φ NeuralNetwork.relu hin hout)) 𝒳 :=
  uniformContinuousOn_gramMetric_of_isBounded μ h𝒳 (continuous_annMatrix_relu Φ hin hout)

end GramMetric

end Papers.arxiv_2504_17102
