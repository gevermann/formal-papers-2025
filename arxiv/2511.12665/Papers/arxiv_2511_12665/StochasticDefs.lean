/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Bases
public import Papers.arxiv_2511_12665.Defs

/-!
# Stochastic Oracle Assumptions, History Filtration, and Algorithm 1.5

This module formalizes the stochastic gradient mappings, Assumption 2, natural history filtration,
and Algorithm 1.5 (inexact stochastic FISTA) from Section 1 of
`arXiv:2511.12665v4`:

* `stochGradMap`, `inexactStochGradMap`: stochastic proximal-gradient mappings `Ĝ_γ` and `Ĝ^δ_γ`.
* `IsStochOracleBase`, `IsStochOracleAssump`: Assumption 2 (`\label{ass:2}`, items (i)–(vi)).
* `naturalHistFiltration`, `indep_zeta_naturalHistFiltration`: natural filtration
  `ℱ_k = σ(ζ_0, …, ζ_{k-1})` and one-step noise independence.
* `stochFistaState`, `stochFistaX`, `stochFistaY`, `IsInexactStochFISTA`,
  `isInexactStochFISTA_stochFista`, and `IsInexactStochFISTA.measurable_xy_naturalHistFiltration`:
  Algorithm 1.5 and adaptedness of its iterates.

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Assumption 2 (`\label{ass:2}`, lines 407–444): `stochGradMap`, `inexactStochGradMap`,
  `IsStochOracleBase`, `IsStochOracleAssump`.
* Algorithm 1.5 (`\label{fistastoch}`, lines 529–550):
  `naturalHistFiltration`, `indep_zeta_naturalHistFiltration`, `stochFistaState`, `stochFistaX`,
  `stochFistaY`, `IsInexactStochFISTA`, `isInexactStochFISTA_stochFista`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2511_12665

/-! ### Stochastic proximal-gradient mappings -/

section StochGradMaps

variable {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Stochastic proximal-gradient mapping `Ĝ_γ(y, z) = γ⁻¹ • (y - prox_{γ g}(y - γ û(y, z)))`. -/
def stochGradMap (g : H → EReal) (uHat : H → Z → H) (γ : ℝ) (y : H) (z : Z) : H :=
  TauCeti.gradMapping (fun w ↦ uHat w z) g (Real.toNNReal γ) y

/-- Defining formula for `stochGradMap`. -/
theorem stochGradMap_def (g : H → EReal) (uHat : H → Z → H) (γ : ℝ) (y : H) (z : Z) :
    stochGradMap g uHat γ y z =
      TauCeti.gradMapping (fun w ↦ uHat w z) g (Real.toNNReal γ) y := by rfl

/-- Formula `stochGradMap g uHat γ y z = γ⁻¹ • (y - prox_{γ g}(y - γ û(y, z)))` for `γ > 0`. -/
theorem stochGradMap_of_pos (g : H → EReal) (uHat : H → Z → H) {γ : ℝ} (hγ : 0 < γ)
    (y : H) (z : Z) :
    stochGradMap g uHat γ y z =
      γ⁻¹ • (y - TauCeti.proximalMap g (⟨γ, hγ.le⟩ : ℝ≥0) (y - γ • uHat y z)) := by
  have hnn : 0 < Real.toNNReal γ := Real.toNNReal_pos.2 hγ
  have hcoe : Real.toNNReal γ = (⟨γ, hγ.le⟩ : ℝ≥0) := Real.toNNReal_of_nonneg hγ.le
  rw [stochGradMap_def, TauCeti.gradMapping_of_pos _ _ hnn, TauCeti.proxGradStep_def,
    Real.coe_toNNReal _ hγ.le, hcoe]

/-- For `g = 0` and `γ > 0`, `stochGradMap 0 uHat γ y z = uHat y z`. -/
theorem stochGradMap_zero (uHat : H → Z → H) {γ : ℝ} (hγ : 0 < γ) (y : H) (z : Z) :
    stochGradMap 0 uHat γ y z = uHat y z := by
  rw [stochGradMap_def, TauCeti.gradMapping_zero_regularizer _ (Real.toNNReal_pos.2 hγ)]

end StochGradMaps

section InexactStochGradMaps

variable {H Z : Type*} [AddCommGroup H] [Module ℝ H]

/-- Inexact stochastic proximal-gradient mapping
`Ĝ^δ_γ(y, z) = γ⁻¹ • (y - prox^δ_{γ g}(y - γ û(y, z)))`. -/
def inexactStochGradMap (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (δ γ : ℝ) (y : H) (z : Z) : H :=
  γ⁻¹ • (y - proxOp δ γ (y - γ • uHat y z))

/-- Defining formula for `inexactStochGradMap`. -/
theorem inexactStochGradMap_def (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (δ γ : ℝ) (y : H) (z : Z) :
    inexactStochGradMap uHat proxOp δ γ y z = γ⁻¹ • (y - proxOp δ γ (y - γ • uHat y z)) := by rfl

end InexactStochGradMaps

/-! ### Assumption 2: Stochastic oracle assumptions -/

section OracleAssumptions

variable {H Ω Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] [MeasurableSpace H]

/-- Base stochastic gradient oracle and measurable `δ`-inexact proximal family on `(Δ, Γ)`:
measurability of `ζ` and `uHat`, square-integrability and unbiasedness of `uHat · (ζ ·)`,
nonemptiness of `Δ ⊆ [0, ∞)` and `Γ ⊆ (0, ∞)`, and existence of measurable `δ`-inexact proximal
selections on `Δ × Γ`. -/
def IsStochOracleBase (P : Measure Ω) (f : H → ℝ) (g : H → EReal) (ζ : Ω → Z)
    (uHat : H → Z → H) (Δ Γ : Set ℝ) : Prop :=
  Measurable ζ ∧ Measurable (Function.uncurry uHat) ∧
    (∀ x : H, Integrable (fun ω ↦ ‖uHat x (ζ ω)‖ ^ 2) P ∧ ∫ ω, uHat x (ζ ω) ∂P = gradient f x) ∧
    Δ.Nonempty ∧ (∀ δ ∈ Δ, 0 ≤ δ) ∧ Γ.Nonempty ∧ (∀ γ ∈ Γ, 0 < γ) ∧
    ∀ δ ∈ Δ, ∀ γ ∈ Γ, ∃ p : H → H, Measurable p ∧
      ∀ y : H, IsInexactProx (fun w ↦ (γ : EReal) * g w) y (p y) δ

/-- Defining formula for `IsStochOracleBase`. -/
theorem isStochOracleBase_def (P : Measure Ω) (f : H → ℝ) (g : H → EReal) (ζ : Ω → Z)
    (uHat : H → Z → H) (Δ Γ : Set ℝ) :
    IsStochOracleBase P f g ζ uHat Δ Γ =
      (Measurable ζ ∧ Measurable (Function.uncurry uHat) ∧
        (∀ x : H, Integrable (fun ω ↦ ‖uHat x (ζ ω)‖ ^ 2) P ∧
          ∫ ω, uHat x (ζ ω) ∂P = gradient f x) ∧
        Δ.Nonempty ∧ (∀ δ ∈ Δ, 0 ≤ δ) ∧ Γ.Nonempty ∧ (∀ γ ∈ Γ, 0 < γ) ∧
        ∀ δ ∈ Δ, ∀ γ ∈ Γ, ∃ p : H → H, Measurable p ∧
          ∀ y : H, IsInexactProx (fun w ↦ (γ : EReal) * g w) y (p y) δ) := by rfl

/-- Unfolding characterization for `IsStochOracleBase`. -/
@[simp, grind =]
theorem isStochOracleBase_iff {P : Measure Ω} {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z}
    {uHat : H → Z → H} {Δ Γ : Set ℝ} :
    IsStochOracleBase P f g ζ uHat Δ Γ ↔
      Measurable ζ ∧ Measurable (Function.uncurry uHat) ∧
        (∀ x : H, Integrable (fun ω ↦ ‖uHat x (ζ ω)‖ ^ 2) P ∧
          ∫ ω, uHat x (ζ ω) ∂P = gradient f x) ∧
        Δ.Nonempty ∧ (∀ δ ∈ Δ, 0 ≤ δ) ∧ Γ.Nonempty ∧ (∀ γ ∈ Γ, 0 < γ) ∧
        ∀ δ ∈ Δ, ∀ γ ∈ Γ, ∃ p : H → H, Measurable p ∧
          ∀ y : H, IsInexactProx (fun w ↦ (γ : EReal) * g w) y (p y) δ := by rfl

namespace IsStochOracleBase

variable {P : Measure Ω} {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z} {uHat : H → Z → H}
  {Δ Γ : Set ℝ}

/-- Measurability of `ζ`. -/
theorem measurable_zeta (h : IsStochOracleBase P f g ζ uHat Δ Γ) : Measurable ζ := h.1

/-- Product measurability of `(y, z) ↦ uHat y z`. -/
theorem measurable_uHat (h : IsStochOracleBase P f g ζ uHat Δ Γ) :
    Measurable (Function.uncurry uHat) := h.2.1

/-- Square integrability of `‖uHat x (ζ ·)‖`. -/
theorem integrable_sq_uHat (h : IsStochOracleBase P f g ζ uHat Δ Γ) (x : H) :
    Integrable (fun ω ↦ ‖uHat x (ζ ω)‖ ^ 2) P := (h.2.2.1 x).1

/-- Unbiasedness `∫ ω, uHat x (ζ ω) ∂P = gradient f x`. -/
theorem integral_uHat (h : IsStochOracleBase P f g ζ uHat Δ Γ) (x : H) :
    ∫ ω, uHat x (ζ ω) ∂P = gradient f x := (h.2.2.1 x).2

/-- Nonemptiness of `Δ`. -/
theorem nonempty_delta (h : IsStochOracleBase P f g ζ uHat Δ Γ) : Δ.Nonempty := h.2.2.2.1

/-- Nonnegativity of tolerances in `Δ`. -/
theorem nonneg_of_mem_delta (h : IsStochOracleBase P f g ζ uHat Δ Γ) {δ : ℝ} (hδ : δ ∈ Δ) :
    0 ≤ δ := h.2.2.2.2.1 δ hδ

/-- Nonemptiness of `Γ`. -/
theorem nonempty_gamma (h : IsStochOracleBase P f g ζ uHat Δ Γ) : Γ.Nonempty := h.2.2.2.2.2.1

/-- Strict positivity of stepsizes in `Γ`. -/
theorem pos_of_mem_gamma (h : IsStochOracleBase P f g ζ uHat Δ Γ) {γ : ℝ} (hγ : γ ∈ Γ) :
    0 < γ := h.2.2.2.2.2.2.1 γ hγ

/-- Existence of a measurable `δ`-inexact proximal selection on `Δ × Γ`. -/
theorem exists_inexactProx (h : IsStochOracleBase P f g ζ uHat Δ Γ) {δ γ : ℝ} (hδ : δ ∈ Δ)
    (hγ : γ ∈ Γ) :
    ∃ p : H → H, Measurable p ∧
      ∀ y : H, IsInexactProx (fun w ↦ (γ : EReal) * g w) y (p y) δ :=
  h.2.2.2.2.2.2.2 δ hδ γ hγ

/-- Measurability of `ω ↦ uHat x (ζ ω)` for fixed `x : H`. -/
theorem measurable_uHat_comp (h : IsStochOracleBase P f g ζ uHat Δ Γ) (x : H) :
    Measurable (fun ω ↦ uHat x (ζ ω)) :=
  h.measurable_uHat.comp (measurable_const.prodMk h.measurable_zeta)

/-- Integrability of `ω ↦ uHat x (ζ ω)` under a finite measure when `uHat` is square
integrable. -/
theorem integrable_uHat [BorelSpace H] [TopologicalSpace.SeparableSpace H] [IsFiniteMeasure P]
    (h : IsStochOracleBase P f g ζ uHat Δ Γ) (x : H) :
    Integrable (fun ω ↦ uHat x (ζ ω)) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ uHat x (ζ ω)) P :=
    (h.measurable_uHat_comp x).stronglyMeasurable.aestronglyMeasurable
  refine ((h.integrable_sq_uHat x).add (integrable_const (1 : ℝ))).mono' hm ?_
  filter_upwards with ω
  simp only [Pi.add_apply]
  nlinarith [norm_nonneg (uHat x (ζ ω))]

end IsStochOracleBase

/-- Full stochastic gradient oracle and inexact proximal hypothesis: `IsStochOracleBase` together
with proximal strong-growth and first-moment variance-tolerance bounds parameterized by
`1 ≤ ρ` and `0 ≤ σ, τ, χ`. -/
def IsStochOracleAssump (P : Measure Ω) (f : H → ℝ) (g : H → EReal) (ζ : Ω → Z)
    (uHat : H → Z → H) (Δ Γ : Set ℝ) (ρ σ τ χ : ℝ) : Prop :=
  IsStochOracleBase P f g ζ uHat Δ Γ ∧
    1 ≤ ρ ∧ 0 ≤ σ ∧ 0 ≤ τ ∧ 0 ≤ χ ∧
    (∀ γ ∈ Γ, ∀ y : H,
      ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), uHat y (ζ ω) - gradient f y⟫ ∂P ≤
        (1 - ρ⁻¹) * (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + σ ^ 2) ∧
    (∀ γ ∈ Γ, ∀ δ ∈ Δ, ∀ y : H,
      δ * (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P) ≤
        δ * (τ * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + χ))

/-- Defining formula for `IsStochOracleAssump`. -/
theorem isStochOracleAssump_def (P : Measure Ω) (f : H → ℝ) (g : H → EReal) (ζ : Ω → Z)
    (uHat : H → Z → H) (Δ Γ : Set ℝ) (ρ σ τ χ : ℝ) :
    IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ =
      (IsStochOracleBase P f g ζ uHat Δ Γ ∧
        1 ≤ ρ ∧ 0 ≤ σ ∧ 0 ≤ τ ∧ 0 ≤ χ ∧
        (∀ γ ∈ Γ, ∀ y : H,
          ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), uHat y (ζ ω) - gradient f y⟫ ∂P ≤
            (1 - ρ⁻¹) * (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + σ ^ 2) ∧
        (∀ γ ∈ Γ, ∀ δ ∈ Δ, ∀ y : H,
          δ * (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P) ≤
            δ * (τ * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + χ))) := by rfl

/-- Unfolding characterization for `IsStochOracleAssump`. -/
@[simp, grind =]
theorem isStochOracleAssump_iff {P : Measure Ω} {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z}
    {uHat : H → Z → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ} :
    IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ ↔
      IsStochOracleBase P f g ζ uHat Δ Γ ∧
        1 ≤ ρ ∧ 0 ≤ σ ∧ 0 ≤ τ ∧ 0 ≤ χ ∧
        (∀ γ ∈ Γ, ∀ y : H,
          ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), uHat y (ζ ω) - gradient f y⟫ ∂P ≤
            (1 - ρ⁻¹) * (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + σ ^ 2) ∧
        (∀ γ ∈ Γ, ∀ δ ∈ Δ, ∀ y : H,
          δ * (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P) ≤
            δ * (τ * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + χ)) := by rfl

namespace IsStochOracleAssump

variable {P : Measure Ω} {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z} {uHat : H → Z → H}
  {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}

/-- Extraction of the base oracle conditions `IsStochOracleBase`. -/
theorem base (h : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ) :
    IsStochOracleBase P f g ζ uHat Δ Γ := h.1

/-- Lower bound `1 ≤ ρ`. -/
theorem one_le_rho (h : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ) : 1 ≤ ρ := h.2.1

/-- Nonnegativity `0 ≤ σ`. -/
theorem nonneg_sigma (h : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ) : 0 ≤ σ := h.2.2.1

/-- Nonnegativity `0 ≤ τ`. -/
theorem nonneg_tau (h : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ) : 0 ≤ τ := h.2.2.2.1

/-- Nonnegativity `0 ≤ χ`. -/
theorem nonneg_chi (h : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ) : 0 ≤ χ := h.2.2.2.2.1

/-- Proximal strong-growth inner-product bound on `stochGradMap`. -/
theorem growth_bound (h : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ) {γ : ℝ} (hγ : γ ∈ Γ)
    (y : H) :
    ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), uHat y (ζ ω) - gradient f y⟫ ∂P ≤
      (1 - ρ⁻¹) * (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + σ ^ 2 :=
  h.2.2.2.2.2.1 γ hγ y

/-- Tolerance-weighted first-moment bound on `‖uHat y (ζ ·) - gradient f y‖`. -/
theorem delta_norm_bound (h : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ) {γ δ : ℝ}
    (hγ : γ ∈ Γ) (hδ : δ ∈ Δ) (y : H) :
    δ * (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P) ≤
      δ * (τ * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + χ) :=
  h.2.2.2.2.2.2 γ hγ δ hδ y

end IsStochOracleAssump

end OracleAssumptions

/-! ### Natural history filtration and Algorithm 1.5 -/

section FiltrationSetup

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]

/-- Natural filtration `ℱ_k = σ(ζ_0, …, ζ_{k-1})` (with `ℱ_0 = ⊥`) generated by `ζSeq`. -/
def naturalHistFiltration (ζSeq : ℕ → Ω → Z) (hζ : ∀ k, Measurable (ζSeq k)) :
    Filtration ℕ mΩ where
  seq k := ⨆ i ∈ {j : ℕ | j < k}, mZ.comap (ζSeq i)
  mono' _ _ hmn := iSup₂_mono' fun i hi ↦ ⟨i, lt_of_lt_of_le hi hmn, le_rfl⟩
  le' _ := iSup₂_le fun i _ ↦ (hζ i).comap_le

/-- At `k = 0`, `naturalHistFiltration ζSeq hζ 0 = ⊥`. -/
@[simp]
theorem naturalHistFiltration_zero (ζSeq : ℕ → Ω → Z) (hζ : ∀ k, Measurable (ζSeq k)) :
    naturalHistFiltration ζSeq hζ 0 = ⊥ := by
  change (⨆ i ∈ {j : ℕ | j < 0}, mZ.comap (ζSeq i)) = ⊥
  simp

/-- At `k + 1`, `ζSeq k` is `naturalHistFiltration ζSeq hζ (k + 1)`-measurable. -/
theorem measurable_zeta_naturalHistFiltration (ζSeq : ℕ → Ω → Z) (hζ : ∀ k, Measurable (ζSeq k))
    (k : ℕ) :
    Measurable[naturalHistFiltration ζSeq hζ (k + 1)] (ζSeq k) := by
  have hle : mZ.comap (ζSeq k) ≤ naturalHistFiltration ζSeq hζ (k + 1) :=
    le_iSup₂ (f := fun i _ ↦ mZ.comap (ζSeq i)) k (Nat.lt_succ_self k)
  exact measurable_iff_comap_le.mpr hle

/-- Independence of the `k`-th noise `ζSeq k` from `naturalHistFiltration ζSeq hζ k` when
`ζSeq` is an independent family. -/
theorem indep_zeta_naturalHistFiltration {P : Measure Ω} (ζSeq : ℕ → Ω → Z)
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P) (k : ℕ) :
    Indep (mZ.comap (ζSeq k)) (naturalHistFiltration ζSeq hζ k) P := by
  have hle : ∀ i : ℕ, mZ.comap (ζSeq i) ≤ mΩ := fun i ↦ (hζ i).comap_le
  have hdisj : Disjoint ({k} : Set ℕ) {j : ℕ | j < k} := by
    rw [Set.disjoint_singleton_left]
    exact lt_irrefl k
  have hsup := indep_iSup_of_disjoint hle hind hdisj
  have hleft : (⨆ i ∈ ({k} : Set ℕ), mZ.comap (ζSeq i)) = mZ.comap (ζSeq k) := by simp
  rwa [hleft] at hsup

end FiltrationSetup

section StochasticState

variable {H Ω Z : Type*} [AddCommGroup H] [Module ℝ H]

/-- Canonical state recursion `(x_k, y_k)` for inexact stochastic FISTA starting at `(x₀, x₀)`. -/
def stochFistaState (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (γ t : ℕ → ℝ) (ρ : ℝ) (δ : ℕ → ℝ) (ζSeq : ℕ → Ω → Z) (x₀ : H) : ℕ → Ω → H × H
  | 0 => fun _ ↦ (x₀, x₀)
  | k + 1 => fun ω ↦
    let p := stochFistaState uHat proxOp γ t ρ δ ζSeq x₀ k ω
    let xNext := proxOp (δ k) (γ k) (p.2 - γ k • uHat p.2 (ζSeq k ω))
    let yNext := xNext + ((t k - 1) / t (k + 1)) • (xNext - p.1) +
      ((t k / t (k + 1)) * (ρ⁻¹ - 1)) • (xNext - p.2)
    (xNext, yNext)

/-- Primal iterate `x_k` of `stochFistaState`. -/
def stochFistaX (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (γ t : ℕ → ℝ) (ρ : ℝ) (δ : ℕ → ℝ) (ζSeq : ℕ → Ω → Z) (x₀ : H) (k : ℕ) (ω : Ω) : H :=
  (stochFistaState uHat proxOp γ t ρ δ ζSeq x₀ k ω).1

/-- Extrapolated iterate `y_k` of `stochFistaState`. -/
def stochFistaY (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (γ t : ℕ → ℝ) (ρ : ℝ) (δ : ℕ → ℝ) (ζSeq : ℕ → Ω → Z) (x₀ : H) (k : ℕ) (ω : Ω) : H :=
  (stochFistaState uHat proxOp γ t ρ δ ζSeq x₀ k ω).2

/-- Initial value `stochFistaX ... 0 ω = x₀`. -/
@[simp, grind =]
theorem stochFistaX_zero (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (γ t : ℕ → ℝ) (ρ : ℝ) (δ : ℕ → ℝ) (ζSeq : ℕ → Ω → Z) (x₀ : H) (ω : Ω) :
    stochFistaX uHat proxOp γ t ρ δ ζSeq x₀ 0 ω = x₀ := by rfl

/-- Initial value `stochFistaY ... 0 ω = x₀`. -/
@[simp, grind =]
theorem stochFistaY_zero (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (γ t : ℕ → ℝ) (ρ : ℝ) (δ : ℕ → ℝ) (ζSeq : ℕ → Ω → Z) (x₀ : H) (ω : Ω) :
    stochFistaY uHat proxOp γ t ρ δ ζSeq x₀ 0 ω = x₀ := by rfl

/-- Successor formula for `stochFistaX`. -/
@[simp, grind =]
theorem stochFistaX_succ (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (γ t : ℕ → ℝ) (ρ : ℝ) (δ : ℕ → ℝ) (ζSeq : ℕ → Ω → Z) (x₀ : H) (k : ℕ) (ω : Ω) :
    stochFistaX uHat proxOp γ t ρ δ ζSeq x₀ (k + 1) ω =
      proxOp (δ k) (γ k)
        (stochFistaY uHat proxOp γ t ρ δ ζSeq x₀ k ω -
          γ k • uHat (stochFistaY uHat proxOp γ t ρ δ ζSeq x₀ k ω) (ζSeq k ω)) := by rfl

/-- Successor formula for `stochFistaY`. -/
@[simp, grind =]
theorem stochFistaY_succ (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (γ t : ℕ → ℝ) (ρ : ℝ) (δ : ℕ → ℝ) (ζSeq : ℕ → Ω → Z) (x₀ : H) (k : ℕ) (ω : Ω) :
    stochFistaY uHat proxOp γ t ρ δ ζSeq x₀ (k + 1) ω =
      stochFistaX uHat proxOp γ t ρ δ ζSeq x₀ (k + 1) ω +
        ((t k - 1) / t (k + 1)) •
          (stochFistaX uHat proxOp γ t ρ δ ζSeq x₀ (k + 1) ω -
            stochFistaX uHat proxOp γ t ρ δ ζSeq x₀ k ω) +
        ((t k / t (k + 1)) * (ρ⁻¹ - 1)) •
          (stochFistaX uHat proxOp γ t ρ δ ζSeq x₀ (k + 1) ω -
            stochFistaY uHat proxOp γ t ρ δ ζSeq x₀ k ω) := by rfl

end StochasticState

section StochasticAlgo

variable {H Ω Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]

/-- Predicate asserting that `(x, y)` satisfies the inexact stochastic FISTA recursion with
measurable inexact proximal family `proxOp` on `Δ × Γ`, nonincreasing positive stepsizes `γ k ∈ Γ`,
admissible Nesterov weights `t`, tolerances `δ k ∈ Δ`, growth factor `ρ ≥ 1`, and deterministic
initialization `x₀ = y₀ ∈ H`. -/
def IsInexactStochFISTA (g : H → EReal) (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (Δ Γ : Set ℝ) (γ t δ : ℕ → ℝ) (ρ : ℝ) (ζSeq : ℕ → Ω → Z) (x y : ℕ → Ω → H) : Prop :=
  (∀ k, 0 < γ k ∧ γ (k + 1) ≤ γ k ∧ γ k ∈ Γ) ∧
    1 ≤ ρ ∧
    TauCeti.IsNesterovWeightSeq t ∧
    (∀ k, δ k ∈ Δ) ∧
    (∀ δ' ∈ Δ, ∀ γ' ∈ Γ, Measurable (proxOp δ' γ') ∧
      ∀ z : H, IsInexactProx (fun w ↦ (γ' : EReal) * g w) z (proxOp δ' γ' z) δ') ∧
    (∃ x₀ : H, ∀ ω, x 0 ω = x₀ ∧ y 0 ω = x₀) ∧
    (∀ k ω,
      x (k + 1) ω = proxOp (δ k) (γ k) (y k ω - γ k • uHat (y k ω) (ζSeq k ω)) ∧
      y (k + 1) ω = x (k + 1) ω + ((t k - 1) / t (k + 1)) • (x (k + 1) ω - x k ω) +
        ((t k / t (k + 1)) * (ρ⁻¹ - 1)) • (x (k + 1) ω - y k ω))

/-- Defining formula for `IsInexactStochFISTA`. -/
theorem isInexactStochFISTA_def (g : H → EReal) (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (Δ Γ : Set ℝ) (γ t δ : ℕ → ℝ) (ρ : ℝ) (ζSeq : ℕ → Ω → Z) (x y : ℕ → Ω → H) :
    IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y =
      ((∀ k, 0 < γ k ∧ γ (k + 1) ≤ γ k ∧ γ k ∈ Γ) ∧
        1 ≤ ρ ∧
        TauCeti.IsNesterovWeightSeq t ∧
        (∀ k, δ k ∈ Δ) ∧
        (∀ δ' ∈ Δ, ∀ γ' ∈ Γ, Measurable (proxOp δ' γ') ∧
          ∀ z : H, IsInexactProx (fun w ↦ (γ' : EReal) * g w) z (proxOp δ' γ' z) δ') ∧
        (∃ x₀ : H, ∀ ω, x 0 ω = x₀ ∧ y 0 ω = x₀) ∧
        (∀ k ω,
          x (k + 1) ω = proxOp (δ k) (γ k) (y k ω - γ k • uHat (y k ω) (ζSeq k ω)) ∧
          y (k + 1) ω = x (k + 1) ω + ((t k - 1) / t (k + 1)) • (x (k + 1) ω - x k ω) +
            ((t k / t (k + 1)) * (ρ⁻¹ - 1)) • (x (k + 1) ω - y k ω))) := by rfl

/-- Characterization of `IsInexactStochFISTA`. -/
@[simp, grind =]
theorem isInexactStochFISTA_iff {g : H → EReal} {uHat : H → Z → H} {proxOp : ℝ → ℝ → H → H}
    {Δ Γ : Set ℝ} {γ t δ : ℕ → ℝ} {ρ : ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H} :
    IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y ↔
      (∀ k, 0 < γ k ∧ γ (k + 1) ≤ γ k ∧ γ k ∈ Γ) ∧
        1 ≤ ρ ∧
        TauCeti.IsNesterovWeightSeq t ∧
        (∀ k, δ k ∈ Δ) ∧
        (∀ δ' ∈ Δ, ∀ γ' ∈ Γ, Measurable (proxOp δ' γ') ∧
          ∀ z : H, IsInexactProx (fun w ↦ (γ' : EReal) * g w) z (proxOp δ' γ' z) δ') ∧
        (∃ x₀ : H, ∀ ω, x 0 ω = x₀ ∧ y 0 ω = x₀) ∧
        (∀ k ω,
          x (k + 1) ω = proxOp (δ k) (γ k) (y k ω - γ k • uHat (y k ω) (ζSeq k ω)) ∧
          y (k + 1) ω = x (k + 1) ω + ((t k - 1) / t (k + 1)) • (x (k + 1) ω - x k ω) +
            ((t k / t (k + 1)) * (ρ⁻¹ - 1)) • (x (k + 1) ω - y k ω)) := by rfl

/-- Canonical `stochFistaX` and `stochFistaY` satisfy `IsInexactStochFISTA`. -/
theorem isInexactStochFISTA_stochFista {g : H → EReal} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {γ t δ : ℕ → ℝ} {ρ : ℝ} (ζSeq : ℕ → Ω → Z) (x₀ : H)
    (hγ : ∀ k, 0 < γ k ∧ γ (k + 1) ≤ γ k ∧ γ k ∈ Γ) (hρ : 1 ≤ ρ)
    (ht : TauCeti.IsNesterovWeightSeq t) (hδ : ∀ k, δ k ∈ Δ)
    (hprox : ∀ δ' ∈ Δ, ∀ γ' ∈ Γ, Measurable (proxOp δ' γ') ∧
      ∀ z : H, IsInexactProx (fun w ↦ (γ' : EReal) * g w) z (proxOp δ' γ' z) δ') :
    IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq
      (stochFistaX uHat proxOp γ t ρ δ ζSeq x₀)
      (stochFistaY uHat proxOp γ t ρ δ ζSeq x₀) :=
  ⟨hγ, hρ, ht, hδ, hprox, ⟨x₀, fun _ ↦ ⟨rfl, rfl⟩⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

namespace IsInexactStochFISTA

variable {g : H → EReal} {uHat : H → Z → H} {proxOp : ℝ → ℝ → H → H}
  {Δ Γ : Set ℝ} {γ t δ : ℕ → ℝ} {ρ : ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}

/-- Strict positivity `0 < γ k` of stepsizes. -/
theorem pos_gamma (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) :
    0 < γ k := (h.1 k).1

/-- Antitonicity `γ (k + 1) ≤ γ k` of stepsizes. -/
theorem succ_le_gamma (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) :
    γ (k + 1) ≤ γ k := (h.1 k).2.1

/-- Stepsize membership `γ k ∈ Γ`. -/
theorem gamma_mem (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) :
    γ k ∈ Γ := (h.1 k).2.2

/-- Lower bound `1 ≤ ρ`. -/
theorem one_le_rho (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) : 1 ≤ ρ := h.2.1

/-- Admissibility of weights `t`. -/
theorem weights (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) :
    TauCeti.IsNesterovWeightSeq t := h.2.2.1

/-- Tolerance membership `δ k ∈ Δ`. -/
theorem delta_mem (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) :
    δ k ∈ Δ := h.2.2.2.1 k

/-- Measurability of the `k`-th proximal operator `proxOp (δ k) (γ k)`. -/
theorem measurable_prox (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) :
    Measurable (proxOp (δ k) (γ k)) := (h.2.2.2.2.1 (δ k) (h.delta_mem k) (γ k) (h.gamma_mem k)).1

/-- Inexact proximal optimality of `proxOp (δ k) (γ k)`. -/
theorem isInexactProx (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ)
    (z : H) :
    IsInexactProx (fun w ↦ (γ k : EReal) * g w) z (proxOp (δ k) (γ k) z) (δ k) :=
  (h.2.2.2.2.1 (δ k) (h.delta_mem k) (γ k) (h.gamma_mem k)).2 z

/-- Deterministic initial iterate equality `y 0 ω = x 0 ω` and constant `x 0`. -/
theorem init_eq (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) :
    ∃ x₀ : H, ∀ ω, x 0 ω = x₀ ∧ y 0 ω = x₀ := h.2.2.2.2.2.1

/-- Primal update equation `x (k + 1) ω = proxOp (δ k) (γ k) (...)`. -/
theorem x_succ (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) (ω : Ω) :
    x (k + 1) ω = proxOp (δ k) (γ k) (y k ω - γ k • uHat (y k ω) (ζSeq k ω)) :=
  (h.2.2.2.2.2.2 k ω).1

/-- Extrapolation update equation `y (k + 1) ω = ...`. -/
theorem y_succ (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) (ω : Ω) :
    y (k + 1) ω = x (k + 1) ω + ((t k - 1) / t (k + 1)) • (x (k + 1) ω - x k ω) +
      ((t k / t (k + 1)) * (ρ⁻¹ - 1)) • (x (k + 1) ω - y k ω) :=
  (h.2.2.2.2.2.2 k ω).2

/-- Every iterate `x (k + 1) ω` lies in `dom(g)`. -/
theorem g_x_succ_ne_top (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (hg_p : TauCeti.IsProper g) (k : ℕ) (ω : Ω) : g (x (k + 1) ω) ≠ ⊤ := by
  rw [h.x_succ k ω]
  exact ne_top_of_isInexactProx_scaled hg_p (h.pos_gamma k) (h.isInexactProx k _)

/-- Adaptedness of `(x_k)` and `(y_k)` to the natural filtration `naturalHistFiltration ζSeq hζ`. -/
theorem measurable_xy_naturalHistFiltration [BorelSpace H] [SecondCountableTopology H]
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (hu : Measurable (Function.uncurry uHat)) (hζ : ∀ k, Measurable (ζSeq k)) :
    ∀ k, Measurable[naturalHistFiltration ζSeq hζ k] (x k) ∧
      Measurable[naturalHistFiltration ζSeq hζ k] (y k) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := h.init_eq
    have hx_eq : x 0 = fun _ ↦ x₀ := funext fun ω ↦ (hx₀ ω).1
    have hy_eq : y 0 = fun _ ↦ x₀ := funext fun ω ↦ (hx₀ ω).2
    exact ⟨hx_eq ▸ measurable_const, hy_eq ▸ measurable_const⟩
  | succ k ih =>
    let ℱ := naturalHistFiltration ζSeq hζ
    have hx_prev : Measurable[ℱ (k + 1)] (x k) := ih.1.mono (ℱ.mono k.le_succ) le_rfl
    have hy_prev : Measurable[ℱ (k + 1)] (y k) := ih.2.mono (ℱ.mono k.le_succ) le_rfl
    have hζ_k : Measurable[ℱ (k + 1)] (ζSeq k) := measurable_zeta_naturalHistFiltration ζSeq hζ k
    have hu_k : Measurable[ℱ (k + 1)] (fun ω ↦ uHat (y k ω) (ζSeq k ω)) :=
      hu.comp (hy_prev.prodMk hζ_k)
    have harg : Measurable[ℱ (k + 1)] (fun ω ↦ y k ω - γ k • uHat (y k ω) (ζSeq k ω)) :=
      hy_prev.sub (hu_k.const_smul (γ k))
    have hx_next : Measurable[ℱ (k + 1)] (x (k + 1)) := by
      have heq : x (k + 1) = fun ω ↦ proxOp (δ k) (γ k) (y k ω - γ k • uHat (y k ω) (ζSeq k ω)) :=
        funext fun ω ↦ h.x_succ k ω
      exact heq ▸ (h.measurable_prox k).comp harg
    have hy_next : Measurable[ℱ (k + 1)] (y (k + 1)) := by
      have heq : y (k + 1) = fun ω ↦
          x (k + 1) ω + ((t k - 1) / t (k + 1)) • (x (k + 1) ω - x k ω) +
            ((t k / t (k + 1)) * (ρ⁻¹ - 1)) • (x (k + 1) ω - y k ω) :=
        funext fun ω ↦ h.y_succ k ω
      exact heq ▸ (hx_next.add ((hx_next.sub hx_prev).const_smul _)).add
        ((hx_next.sub hy_prev).const_smul _)
    exact ⟨hx_next, hy_next⟩

/-- `y k` is measurable with respect to `naturalHistFiltration ζSeq hζ k`. -/
theorem measurable_y_naturalHistFiltration [BorelSpace H] [SecondCountableTopology H]
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (hu : Measurable (Function.uncurry uHat)) (hζ : ∀ k, Measurable (ζSeq k)) (k : ℕ) :
    Measurable[naturalHistFiltration ζSeq hζ k] (y k) :=
  (h.measurable_xy_naturalHistFiltration hu hζ k).2

/-- `x k` is measurable with respect to `naturalHistFiltration ζSeq hζ k`. -/
theorem measurable_x_naturalHistFiltration [BorelSpace H] [SecondCountableTopology H]
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    (h : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (hu : Measurable (Function.uncurry uHat)) (hζ : ∀ k, Measurable (ζSeq k)) (k : ℕ) :
    Measurable[naturalHistFiltration ζSeq hζ k] (x k) :=
  (h.measurable_xy_naturalHistFiltration hu hζ k).1

end IsInexactStochFISTA

end StochasticAlgo

end Papers.arxiv_2511_12665

end
