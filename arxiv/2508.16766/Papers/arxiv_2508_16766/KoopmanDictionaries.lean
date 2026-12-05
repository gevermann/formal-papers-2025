module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Koopman Operator Framework for Nonlinear Epidemic Dynamics: Application
   to an SIRSD Model", arXiv:2508.16766 (v1), https://arxiv.org/abs/2508.16766, DOI:
   https://doi.org/10.1016/j.nls.2025.100095. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2508_16766.Normalization

import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Normalized SIRSD Semiflow, Koopman Semigroup, and Observable Dictionaries

Formalization of the continuous-time semiflow on the epidemic simplex
$\mathcal{S} = \{(s, i, r, d) \in \mathbb{R}_+^4 \mid s + i + r + d = 1,\ d < 1\}$, the
associated Koopman composition operators, and the minimal and enriched observable dictionaries
$\mathcal{D}_1$ and $\mathcal{D}_2$:

1. **Semiflow and Koopman operators**: `flowMap` and `flowOnSimplex`, simplex invariance,
   differentiability, time continuity, spatial continuity via Grönwall stability
   (`continuous_flowOnSimplex`), `IsSemiflow`, `IsContinuousSemigroup`, measurability, `koopmanOp`,
   `koopmanLinearMap`, `koopmanAlgHom`, and `HasContinuousKoopmanOrbit`.
2. **Observable dictionaries $\mathcal{D}_1$ and $\mathcal{D}_2$**: scalar observables
   `psi1`–`psi12`, lifted dictionaries `dict1` and `dict2`, $C^\infty$ smoothness on
   `normalizedDomain`, $[0, 1]$ coordinate and Euclidean norm bounds on $\mathcal{S}$, the
   coordinate projection `dict2ToDict1Matrix`, linear independence of $\mathcal{D}_1$ on
   $\mathcal{S}$ and $\mathcal{D}_2$ on `normalizedDomain`, strict enrichment of
   $\mathcal{D}_2 \setminus \mathcal{D}_1$ outside $\mathrm{span}(\mathcal{D}_1)$ on
   $\mathcal{S}$, and the exact quadratic conservation annihilator `dict2SimplexAnnihilator`.

## Main declarations

- `flowMap`, `flowOnSimplex`, `flowMap_mem_epidemicSimplex`, `isSemiflow_flowMap`,
  `isSemiflow_flowOnSimplex`, `continuous_flowOnSimplex`, `isContinuousSemigroup_flowOnSimplex`,
  `measurable_flowOnSimplex`, `koopmanOp_flowMap_add`,
  `hasContinuousKoopmanOrbit_flowOnSimplex_of_continuousOn`.
- `psi1`–`psi12`, `dict1`, `dict2`, `dict2ToDict1Matrix`,
  `dict1_linearIndependent_on_epidemicSimplex`, `dict1_span_eval_eq`,
  `dict2_enrichment_not_mem_span_dict1`, `dict2SimplexAnnihilator`, `dict2_simplex_relation`,
  `dict2_linearIndependent_on_normalizedDomain`.

## Source correspondence

- Source file: `paper.tex` (`arXiv:2508.16766v1`).
- Section 3 (`\label{S3}`, `\eqref{E3.1}`, lines 365–382): `flowMap`, `flowOnSimplex`,
  `isSemiflow_flowMap`, `isContinuousSemigroup_flowOnSimplex`, `koopmanOp_flowMap_add`.
- Sections 3.1 & 4.1 (`\label{S3.1}`, lines 384–412, 522–543):
  `psi1`–`psi12`, `dict1`, `dict2`, `dict2ToDict1Matrix`,
  `dict1_linearIndependent_on_epidemicSimplex`, `dict2_enrichment_not_mem_span_dict1`,
  `dict2_simplex_relation`, `dict2_linearIndependent_on_normalizedDomain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16766

open Dynamics.Semigroup PaperLib.Dynamics.Semigroup Filter Matrix Metric Real Set
open scoped Topology NNReal

/-! ## Section 1: Normalized SIRSD Semiflow and Koopman Composition Operators -/

section SemiflowAndKoopman

/-- Global forward semiflow map `F^t(x₀)` of the normalized SIRSD ODE on `epidemicSimplex`
for `β, γ, μ > 0`, `ω ≥ 0`, `t ≥ 0`, totalized to `x₀` outside the admissible domain. -/
noncomputable def flowMap (β γ μ ω t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  let _ := Classical.propDecidable
  if h : 0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ ω ∧ 0 ≤ t ∧ x₀ ∈ epidemicSimplex then
    (existsUnique_global_normalized_sol h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2).choose t
  else x₀

/-- Defining equality for `flowMap`. -/
lemma flowMap_def (β γ μ ω t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) :
    flowMap β γ μ ω t x₀ = let _ := Classical.propDecidable
      if h : 0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ ω ∧ 0 ≤ t ∧ x₀ ∈ epidemicSimplex then
        (existsUnique_global_normalized_sol h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2).choose t
      else x₀ := rfl

private lemma flowMap_eq_choose {β γ μ ω t : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (ht : 0 ≤ t)
    (hx₀ : x₀ ∈ epidemicSimplex) :
    flowMap β γ μ ω t x₀ = (existsUnique_global_normalized_sol hβ hγ hμ hω hx₀).choose t := by
  classical
  have h : 0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ ω ∧ 0 ≤ t ∧ x₀ ∈ epidemicSimplex :=
    ⟨hβ, hγ, hμ, hω, ht, hx₀⟩
  rw [flowMap_def, dite_eq_left_of_eq_true (eq_true h)]

/-- Outside the admissible parameter, time, and simplex domain, `flowMap` equals `x₀`. -/
lemma flowMap_of_not {β γ μ ω t : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    (h : ¬ (0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ ω ∧ 0 ≤ t ∧ x₀ ∈ epidemicSimplex)) :
    flowMap β γ μ ω t x₀ = x₀ := by
  classical
  rw [flowMap_def, dite_eq_right_of_eq_false (eq_false h)]

@[simp, grind =] lemma flowMap_zero (β γ μ ω : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) :
    flowMap β γ μ ω 0 x₀ = x₀ := by
  classical
  by_cases h : 0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ ω ∧ 0 ≤ (0 : ℝ) ∧ x₀ ∈ epidemicSimplex
  · rw [flowMap_eq_choose h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2]
    exact (existsUnique_global_normalized_sol h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2).choose_spec.1
  · exact flowMap_of_not h

/-- `epidemicSimplex` is invariant under `flowMap` for every `t : ℝ`. -/
theorem flowMap_mem_epidemicSimplex (β γ μ ω t : ℝ) {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hx₀ : x₀ ∈ epidemicSimplex) : flowMap β γ μ ω t x₀ ∈ epidemicSimplex := by
  classical
  by_cases h : 0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ ω ∧ 0 ≤ t ∧ x₀ ∈ epidemicSimplex
  · rw [flowMap_eq_choose h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2]
    exact ((existsUnique_global_normalized_sol h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.2).choose_spec.2.1 t h.2.2.2.2.1).1
  · rwa [flowMap_of_not h]

private lemma flowMap_mem_normalizedDomain (β γ μ ω t : ℝ) {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hx₀ : x₀ ∈ epidemicSimplex) : flowMap β γ μ ω t x₀ ∈ normalizedDomain :=
  epidemicSimplex_subset_normalizedDomain (flowMap_mem_epidemicSimplex β γ μ ω t hx₀)

/-- Exponential lower bound `(1 - x₀ 3) * exp (-μ * t) ≤ 1 - flowMap β γ μ ω t x₀ 3` for `t ≥ 0`. -/
theorem one_sub_deceased_ge_exp_flowMap {β γ μ ω t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (ht : 0 ≤ t)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) :
    (1 - x₀ 3) * Real.exp (-μ * t) ≤ 1 - flowMap β γ μ ω t x₀ 3 := by
  rw [flowMap_eq_choose hβ hγ hμ hω ht hx₀]
  exact ((existsUnique_global_normalized_sol hβ hγ hμ hω hx₀).choose_spec.2.1 t ht).2.2.1

/-- Strict positivity of coordinates along `flowMap` when `0 < x₀ 0` and `0 < x₀ 1`. -/
theorem flowMap_pos_of_pos {β γ μ ω t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (ht : 0 ≤ t)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) (hpos : 0 < x₀ 0 ∧ 0 < x₀ 1) :
    0 < flowMap β γ μ ω t x₀ 0 ∧ 0 < flowMap β γ μ ω t x₀ 1 ∧
      (0 < t → 0 < flowMap β γ μ ω t x₀ 2 ∧ 0 < flowMap β γ μ ω t x₀ 3) := by
  rw [flowMap_eq_choose hβ hγ hμ hω ht hx₀]
  exact ((existsUnique_global_normalized_sol hβ hγ hμ hω hx₀).choose_spec.2.1 t ht).2.2.2.2 hpos

/-- Forward time derivative of `s ↦ flowMap β γ μ ω s x₀` on `[0, ∞)` at any `t ≥ 0`. -/
theorem hasDerivWithinAt_flowMap {β γ μ ω t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (ht : 0 ≤ t)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) :
    HasDerivWithinAt (fun s : ℝ ↦ flowMap β γ μ ω s x₀)
      (normalizedField β γ μ ω (flowMap β γ μ ω t x₀)) (Ici (0 : ℝ)) t := by
  have hx := (existsUnique_global_normalized_sol hβ hγ hμ hω hx₀).choose_spec.2.1
  rw [flowMap_eq_choose hβ hγ hμ hω ht hx₀]
  exact (hx t ht).2.1.hasDerivWithinAt.congr
    (fun s hs ↦ flowMap_eq_choose hβ hγ hμ hω hs hx₀) (flowMap_eq_choose hβ hγ hμ hω ht hx₀)

/-- Two-sided time derivative of `s ↦ flowMap β γ μ ω s x₀` at any strictly positive time
`t > 0`. -/
theorem hasDerivAt_flowMap {β γ μ ω t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (ht : 0 < t)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) :
    HasDerivAt (fun s : ℝ ↦ flowMap β γ μ ω s x₀)
      (normalizedField β γ μ ω (flowMap β γ μ ω t x₀)) t :=
  (hasDerivWithinAt_flowMap hβ hγ hμ hω ht.le hx₀).hasDerivAt (Ici_mem_nhds ht)

/-- Time continuity of `t ↦ flowMap β γ μ ω t x₀` on `[0, ∞)` for every initial point `x₀`. -/
theorem continuousOn_flowMap_time (β γ μ ω : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) :
    ContinuousOn (fun t : ℝ ↦ flowMap β γ μ ω t x₀) (Ici (0 : ℝ)) := by
  classical
  by_cases h : 0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ ω ∧ x₀ ∈ epidemicSimplex
  · exact fun t ht ↦ (hasDerivWithinAt_flowMap h.1 h.2.1 h.2.2.1 h.2.2.2.1 ht
      h.2.2.2.2).continuousWithinAt
  · exact (continuousOn_const (c := x₀)).congr fun t _ ↦
      flowMap_of_not fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2⟩

/-- Any global forward solution on `[0, ∞)` starting at `x₀ ∈ epidemicSimplex` coincides
with `t ↦ flowMap β γ μ ω t x₀` on `[0, ∞)`. -/
theorem eqOn_flowMap_of_sol {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex)
    {y : ℝ → EuclideanSpace ℝ (Fin 4)} (hy0 : y 0 = x₀)
    (hy : ∀ t ∈ Ici (0 : ℝ),
      y t ∈ normalizedDomain ∧ HasDerivWithinAt y (normalizedField β γ μ ω (y t)) (Ici 0) t) :
    EqOn y (fun t ↦ flowMap β γ μ ω t x₀) (Ici (0 : ℝ)) := by
  have huniq := (existsUnique_global_normalized_sol hβ hγ hμ hω hx₀).choose_spec.2.2 y hy0 hy
  intro t ht; dsimp only; rw [flowMap_eq_choose hβ hγ hμ hω ht hx₀]; exact huniq ht

/-- Semigroup cocycle law `flowMap β γ μ ω (s + t) x₀ = flowMap β γ μ ω s (flowMap β γ μ ω t x₀)`
for nonnegative times `s, t ≥ 0`. -/
theorem flowMap_add {β γ μ ω s t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin 4)) :
    flowMap β γ μ ω (s + t) x₀ = flowMap β γ μ ω s (flowMap β γ μ ω t x₀) := by
  by_cases hx₀ : x₀ ∈ epidemicSimplex
  · refine eqOn_flowMap_of_sol hβ hγ hμ hω (flowMap_mem_epidemicSimplex β γ μ ω t hx₀)
      (by simp) (fun u hu ↦ ⟨flowMap_mem_normalizedDomain β γ μ ω (u + t) hx₀, ?_⟩) hs
    have hcomp := HasDerivWithinAt.scomp (h := fun r : ℝ ↦ r + t) u
      (hasDerivWithinAt_flowMap hβ hγ hμ hω (add_nonneg hu ht) hx₀)
      ((hasDerivWithinAt_id u (Ici 0)).add_const t) (fun _ hr ↦ add_nonneg hr ht)
    rw [one_smul] at hcomp; exact hcomp.congr (fun _ _ ↦ rfl) rfl
  · have hn (u : ℝ) : ¬ (0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ ω ∧ 0 ≤ u ∧ x₀ ∈ epidemicSimplex) :=
      fun h ↦ hx₀ h.2.2.2.2.2
    rw [flowMap_of_not (hn (s + t)), flowMap_of_not (hn t), flowMap_of_not (hn s)]

/-- `flowMap β γ μ ω` is a one-parameter semiflow whenever `β, γ, μ > 0` and `ω ≥ 0`. -/
theorem isSemiflow_flowMap {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) : IsSemiflow (flowMap β γ μ ω) :=
  isSemiflow_iff.mpr ⟨flowMap_zero β γ μ ω, fun _ _ hs ht x₀ ↦ flowMap_add hβ hγ hμ hω hs ht x₀⟩

/-- Restriction of `flowMap` as a self-map on `epidemicSimplex`. -/
noncomputable def flowOnSimplex (β γ μ ω t : ℝ) (x₀ : epidemicSimplex) : epidemicSimplex :=
  ⟨flowMap β γ μ ω t x₀.1, flowMap_mem_epidemicSimplex β γ μ ω t x₀.2⟩

/-- Defining equality for `flowOnSimplex`. -/
lemma flowOnSimplex_def (β γ μ ω t : ℝ) (x₀ : epidemicSimplex) :
    flowOnSimplex β γ μ ω t x₀ =
      ⟨flowMap β γ μ ω t x₀.1, flowMap_mem_epidemicSimplex β γ μ ω t x₀.2⟩ := rfl

@[simp, grind =] lemma coe_flowOnSimplex (β γ μ ω t : ℝ) (x₀ : epidemicSimplex) :
    (flowOnSimplex β γ μ ω t x₀ : EuclideanSpace ℝ (Fin 4)) = flowMap β γ μ ω t x₀.1 := rfl

@[simp, grind =] lemma flowOnSimplex_zero (β γ μ ω : ℝ) (x₀ : epidemicSimplex) :
    flowOnSimplex β γ μ ω 0 x₀ = x₀ := Subtype.ext (flowMap_zero β γ μ ω x₀.1)

/-- Semigroup cocycle law for `flowOnSimplex` at nonnegative times `s, t ≥ 0`. -/
theorem flowOnSimplex_add {β γ μ ω s t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x₀ : epidemicSimplex) :
    flowOnSimplex β γ μ ω (s + t) x₀ =
      flowOnSimplex β γ μ ω s (flowOnSimplex β γ μ ω t x₀) :=
  Subtype.ext (flowMap_add hβ hγ hμ hω hs ht x₀.1)

/-- `flowOnSimplex β γ μ ω` is a one-parameter semiflow whenever `β, γ, μ > 0` and `ω ≥ 0`. -/
theorem isSemiflow_flowOnSimplex {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) : IsSemiflow (flowOnSimplex β γ μ ω) :=
  isSemiflow_iff.mpr
    ⟨flowOnSimplex_zero β γ μ ω, fun _ _ hs ht x₀ ↦ flowOnSimplex_add hβ hγ hμ hω hs ht x₀⟩

/-- Time continuity of `t ↦ flowOnSimplex β γ μ ω t x₀` on `[0, ∞)`. -/
theorem continuousOn_flowOnSimplex_time (β γ μ ω : ℝ) (x₀ : epidemicSimplex) :
    ContinuousOn (fun t : ℝ ↦ flowOnSimplex β γ μ ω t x₀) (Ici (0 : ℝ)) :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_flowMap_time β γ μ ω x₀.1)).subtype_mk _)

private lemma norm_sub_normalizedField_le_of_mem {β γ μ ω η : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hη : 0 < η)
    {z w : EuclideanSpace ℝ (Fin 4)}
    (hz : (∀ j : Fin 4, 0 ≤ z j ∧ z j ≤ 1) ∧ η ≤ 1 - z 3)
    (hw : (∀ j : Fin 4, 0 ≤ w j ∧ w j ≤ 1) ∧ η ≤ 1 - w 3) :
    dist (normalizedField β γ μ ω z) (normalizedField β γ μ ω w) ≤
      2 * (β * (2 / η + 1 / η ^ 2) + (γ + μ) + ω) * dist z w := by
  have hd (j : Fin 4) : |z j - w j| ≤ dist z w := by
    rw [← Real.norm_eq_abs, dist_eq_norm]
    exact PiLp.norm_apply_le (z - w) j
  have h1z_pos : 0 < 1 - z 3 := lt_of_lt_of_le hη hz.2
  have h1w_pos : 0 < 1 - w 3 := lt_of_lt_of_le hη hw.2
  have hpsi8 : |z 0 * z 1 / (1 - z 3) - w 0 * w 1 / (1 - w 3)| ≤
      (2 / η + 1 / η ^ 2) * dist z w := by
    have hid : z 0 * z 1 / (1 - z 3) - w 0 * w 1 / (1 - w 3) =
        (z 0 - w 0) * z 1 / (1 - z 3) + w 0 * (z 1 - w 1) / (1 - z 3) +
          w 0 * w 1 * (z 3 - w 3) / ((1 - z 3) * (1 - w 3)) := by
      field_simp [h1z_pos.ne', h1w_pos.ne']; ring
    rw [hid]
    have ht1 : |(z 0 - w 0) * z 1 / (1 - z 3)| ≤ (1 / η) * dist z w := by
      rw [abs_div, abs_mul, abs_of_pos h1z_pos, abs_of_nonneg (hz.1 1).1, div_eq_mul_inv]
      have hnum : |z 0 - w 0| * z 1 ≤ dist z w * 1 :=
        mul_le_mul (hd 0) (hz.1 1).2 (hz.1 1).1 dist_nonneg
      have hinv : (1 - z 3)⁻¹ ≤ η⁻¹ := inv_anti₀ hη hz.2
      calc (|z 0 - w 0| * z 1) * (1 - z 3)⁻¹
          ≤ (dist z w * 1) * η⁻¹ :=
            mul_le_mul hnum hinv (inv_nonneg.mpr h1z_pos.le) (by positivity)
        _ = (1 / η) * dist z w := by ring
    have ht2 : |w 0 * (z 1 - w 1) / (1 - z 3)| ≤ (1 / η) * dist z w := by
      rw [abs_div, abs_mul, abs_of_pos h1z_pos, abs_of_nonneg (hw.1 0).1, div_eq_mul_inv]
      have hnum : w 0 * |z 1 - w 1| ≤ 1 * dist z w :=
        mul_le_mul (hw.1 0).2 (hd 1) (abs_nonneg _) zero_le_one
      have hinv : (1 - z 3)⁻¹ ≤ η⁻¹ := inv_anti₀ hη hz.2
      calc (w 0 * |z 1 - w 1|) * (1 - z 3)⁻¹
          ≤ (1 * dist z w) * η⁻¹ :=
            mul_le_mul hnum hinv (inv_nonneg.mpr h1z_pos.le) (by positivity)
        _ = (1 / η) * dist z w := by ring
    have ht3 : |w 0 * w 1 * (z 3 - w 3) / ((1 - z 3) * (1 - w 3))| ≤ (1 / η ^ 2) * dist z w := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos h1z_pos h1w_pos),
        abs_of_nonneg (hw.1 0).1, abs_of_nonneg (hw.1 1).1, div_eq_mul_inv]
      have hden_ge : η ^ 2 ≤ (1 - z 3) * (1 - w 3) := by
        rw [sq]; exact mul_le_mul hz.2 hw.2 hη.le h1z_pos.le
      have hnum01 : w 0 * w 1 ≤ 1 * 1 :=
        mul_le_mul (hw.1 0).2 (hw.1 1).2 (hw.1 1).1 zero_le_one
      have hnum : w 0 * w 1 * |z 3 - w 3| ≤ 1 * 1 * dist z w :=
        mul_le_mul hnum01 (hd 3) (abs_nonneg _) (by positivity)
      have hinv : ((1 - z 3) * (1 - w 3))⁻¹ ≤ (η ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hη) hden_ge
      calc (w 0 * w 1 * |z 3 - w 3|) * ((1 - z 3) * (1 - w 3))⁻¹
          ≤ (1 * 1 * dist z w) * (η ^ 2)⁻¹ :=
            mul_le_mul hnum hinv (inv_nonneg.mpr (mul_pos h1z_pos h1w_pos).le) (by positivity)
        _ = (1 / η ^ 2) * dist z w := by ring
    calc |((z 0 - w 0) * z 1 / (1 - z 3) + w 0 * (z 1 - w 1) / (1 - z 3)) +
          w 0 * w 1 * (z 3 - w 3) / ((1 - z 3) * (1 - w 3))|
        ≤ |(z 0 - w 0) * z 1 / (1 - z 3) + w 0 * (z 1 - w 1) / (1 - z 3)| +
          |w 0 * w 1 * (z 3 - w 3) / ((1 - z 3) * (1 - w 3))| := abs_add_le _ _
      _ ≤ (|(z 0 - w 0) * z 1 / (1 - z 3)| + |w 0 * (z 1 - w 1) / (1 - z 3)|) +
          |w 0 * w 1 * (z 3 - w 3) / ((1 - z 3) * (1 - w 3))| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (1 / η * dist z w + 1 / η * dist z w) + 1 / η ^ 2 * dist z w := by linarith
      _ = (2 / η + 1 / η ^ 2) * dist z w := by ring
  let L0 := β * (2 / η + 1 / η ^ 2) + (γ + μ) + ω
  have hL0 : ∀ k : Fin 4,
      ‖(normalizedField β γ μ ω z - normalizedField β γ μ ω w) k‖ ≤ L0 * dist z w := by
    intro k
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    have hdist0 : 0 ≤ dist z w := dist_nonneg
    have h2η : 0 ≤ 2 / η + 1 / η ^ 2 := by positivity
    fin_cases k
    · change |normalizedField β γ μ ω z 0 - normalizedField β γ μ ω w 0| ≤ L0 * dist z w
      simp only [normalizedField_apply_zero]
      rw [show -β * (z 0 * z 1 / (1 - z 3)) + ω * z 2 -
          (-β * (w 0 * w 1 / (1 - w 3)) + ω * w 2) =
          -β * (z 0 * z 1 / (1 - z 3) - w 0 * w 1 / (1 - w 3)) + ω * (z 2 - w 2) by ring]
      calc |-β * (z 0 * z 1 / (1 - z 3) - w 0 * w 1 / (1 - w 3)) + ω * (z 2 - w 2)|
          ≤ β * |z 0 * z 1 / (1 - z 3) - w 0 * w 1 / (1 - w 3)| + ω * |z 2 - w 2| := by
            have := abs_add_le (-β * (z 0 * z 1 / (1 - z 3) - w 0 * w 1 / (1 - w 3)))
              (ω * (z 2 - w 2))
            rw [abs_mul, abs_neg, abs_of_nonneg hβ, abs_mul, abs_of_nonneg hω] at this; exact this
        _ ≤ β * ((2 / η + 1 / η ^ 2) * dist z w) + ω * dist z w := by gcongr; exact hd 2
        _ ≤ L0 * dist z w := by dsimp [L0]; nlinarith [add_nonneg hγ hμ]
    · change |normalizedField β γ μ ω z 1 - normalizedField β γ μ ω w 1| ≤ L0 * dist z w
      simp only [normalizedField_apply_one]
      rw [show β * (z 0 * z 1 / (1 - z 3)) - (γ + μ) * z 1 -
          (β * (w 0 * w 1 / (1 - w 3)) - (γ + μ) * w 1) =
          β * (z 0 * z 1 / (1 - z 3) - w 0 * w 1 / (1 - w 3)) - (γ + μ) * (z 1 - w 1) by ring]
      calc |β * (z 0 * z 1 / (1 - z 3) - w 0 * w 1 / (1 - w 3)) - (γ + μ) * (z 1 - w 1)|
          ≤ β * |z 0 * z 1 / (1 - z 3) - w 0 * w 1 / (1 - w 3)| + (γ + μ) * |z 1 - w 1| := by
            have := abs_sub (β * (z 0 * z 1 / (1 - z 3) - w 0 * w 1 / (1 - w 3)))
              ((γ + μ) * (z 1 - w 1))
            rw [abs_mul, abs_of_nonneg hβ, abs_mul, abs_of_nonneg (add_nonneg hγ hμ)] at this
            exact this
        _ ≤ β * ((2 / η + 1 / η ^ 2) * dist z w) + (γ + μ) * dist z w := by gcongr; exact hd 1
        _ ≤ L0 * dist z w := by dsimp [L0]; nlinarith
    · change |normalizedField β γ μ ω z 2 - normalizedField β γ μ ω w 2| ≤ L0 * dist z w
      simp only [normalizedField_apply_two]
      rw [show γ * z 1 - ω * z 2 - (γ * w 1 - ω * w 2) = γ * (z 1 - w 1) - ω * (z 2 - w 2) by ring]
      calc |γ * (z 1 - w 1) - ω * (z 2 - w 2)|
          ≤ γ * |z 1 - w 1| + ω * |z 2 - w 2| := by
            have := abs_sub (γ * (z 1 - w 1)) (ω * (z 2 - w 2))
            rw [abs_mul, abs_of_nonneg hγ, abs_mul, abs_of_nonneg hω] at this; exact this
        _ ≤ γ * dist z w + ω * dist z w :=
          add_le_add (mul_le_mul_of_nonneg_left (hd 1) hγ) (mul_le_mul_of_nonneg_left (hd 2) hω)
        _ ≤ L0 * dist z w := by dsimp [L0]; nlinarith [mul_nonneg hβ h2η]
    · change |normalizedField β γ μ ω z 3 - normalizedField β γ μ ω w 3| ≤ L0 * dist z w
      simp only [normalizedField_apply_three]
      rw [show μ * z 1 - μ * w 1 = μ * (z 1 - w 1) by ring, abs_mul, abs_of_nonneg hμ]
      calc μ * |z 1 - w 1| ≤ μ * dist z w := by gcongr; exact hd 1
        _ ≤ L0 * dist z w := by dsimp [L0]; nlinarith [mul_nonneg hβ h2η]
  rw [dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ k : Fin 4, ‖(normalizedField β γ μ ω z - normalizedField β γ μ ω w) k‖ ^ 2
      ≤ ∑ _k : Fin 4, (L0 * dist z w) ^ 2 := Finset.sum_le_sum fun k _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hL0 k) 2
    _ = (2 * L0 * dist z w) ^ 2 := by simp; ring

/-- Spatial continuity of `flowOnSimplex β γ μ ω t` on `epidemicSimplex` for all
parameters and times `t : ℝ`, established by local Grönwall Lipschitz stability. -/
theorem continuous_flowOnSimplex (β γ μ ω t : ℝ) : Continuous (flowOnSimplex β γ μ ω t) := by
  classical
  by_cases hpar : 0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ ω ∧ 0 ≤ t
  · obtain ⟨hβ, hγ, hμ, hω, ht⟩ := hpar
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hid0 : flowOnSimplex β γ μ ω 0 = id := funext (flowOnSimplex_zero β γ μ ω)
      rw [hid0]; exact continuous_id
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    have h1x : 0 < 1 - x₀.1 3 := sub_pos.mpr x₀.2.2.2
    let δ₀ : ℝ := (1 - x₀.1 3) / 2
    have hδ₀ : 0 < δ₀ := half_pos h1x
    let η : ℝ := δ₀ * Real.exp (-μ * t)
    have hη : 0 < η := mul_pos hδ₀ (Real.exp_pos _)
    let Lval : ℝ := 2 * (β * (2 / η + 1 / η ^ 2) + (γ + μ) + ω)
    have hLval : 0 ≤ Lval := by positivity
    let K : ℝ≥0 := ⟨Lval, hLval⟩
    let S : Set (EuclideanSpace ℝ (Fin 4)) :=
      {z | (∀ j : Fin 4, 0 ≤ z j ∧ z j ≤ 1) ∧ η ≤ 1 - z 3}
    have hv : ∀ s ∈ Ico (0 : ℝ) t, LipschitzOnWith K (normalizedField β γ μ ω) S :=
      fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦
        norm_sub_normalizedField_le_of_mem hβ.le hγ.le hμ.le hω hη hz hw
    have hball_lip : ∀ y : epidemicSimplex, dist y x₀ < δ₀ →
        dist (flowOnSimplex β γ μ ω t y) (flowOnSimplex β γ μ ω t x₀) ≤
          Real.exp (Lval * t) * dist y x₀ := by
      intro y hy
      have hy3_dist : |y.1 3 - x₀.1 3| < δ₀ := by
        have hle : |y.1 3 - x₀.1 3| ≤ dist y.1 x₀.1 := by
          rw [← Real.norm_eq_abs, dist_eq_norm]; exact PiLp.norm_apply_le (y.1 - x₀.1) 3
        exact hle.trans_lt (by simpa [Subtype.dist_eq] using hy)
      have hy3_lb : δ₀ ≤ 1 - y.1 3 := by
        have h1 := (abs_lt.mp hy3_dist).2
        dsimp [δ₀] at h1 ⊢; linarith
      have hx3_lb : δ₀ ≤ 1 - x₀.1 3 := by dsimp [δ₀]; linarith
      have htraj_S : ∀ {z₀ : EuclideanSpace ℝ (Fin 4)}, z₀ ∈ epidemicSimplex →
          δ₀ ≤ 1 - z₀ 3 → ∀ s ∈ Ico (0 : ℝ) t, flowMap β γ μ ω s z₀ ∈ S := by
        intro z₀ hz₀ hz3 s hs
        have hmem := flowMap_mem_epidemicSimplex β γ μ ω s hz₀
        have hbd : ∀ j : Fin 4, 0 ≤ flowMap β γ μ ω s z₀ j ∧ flowMap β γ μ ω s z₀ j ≤ 1 :=
          fun j ↦ ⟨hmem.1 j,
            ODE.coord_le_of_mem_massSimplex (epidemicSimplex_subset_massSimplex hmem) j⟩
        have hexp1 : Real.exp (-μ * t) ≤ Real.exp (-μ * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.2.le (neg_nonpos.mpr hμ.le))
        have hexp2 := one_sub_deceased_ge_exp_flowMap hβ hγ hμ hω hs.1 hz₀
        have hmul : δ₀ * Real.exp (-μ * t) ≤ (1 - z₀ 3) * Real.exp (-μ * s) :=
          mul_le_mul hz3 hexp1 (Real.exp_pos _).le (sub_nonneg.mpr hz₀.2.2.le)
        exact ⟨hbd, hmul.trans hexp2⟩
      have hgr := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ normalizedField β γ μ ω)
        (s := fun _ ↦ S) (δ := dist y x₀) hv
        ((continuousOn_flowMap_time β γ μ ω y.1).mono Icc_subset_Ici_self)
        (fun s hs ↦ (hasDerivWithinAt_flowMap hβ hγ hμ hω hs.1 y.2).mono
          (Ici_subset_Ici.mpr hs.1))
        (htraj_S y.2 hy3_lb)
        ((continuousOn_flowMap_time β γ μ ω x₀.1).mono Icc_subset_Ici_self)
        (fun s hs ↦ (hasDerivWithinAt_flowMap hβ hγ hμ hω hs.1 x₀.2).mono
          (Ici_subset_Ici.mpr hs.1))
        (htraj_S x₀.2 hx3_lb)
        (by simp only [flowMap_zero, Subtype.dist_eq, le_refl]) t ⟨ht_pos.le, le_rfl⟩
      rw [show (K : ℝ) = Lval from rfl, sub_zero, mul_comm (dist y x₀)] at hgr
      simpa only [Subtype.dist_eq, coe_flowOnSimplex] using hgr
    rw [Metric.continuousAt_iff]
    intro ε hε
    let C := Real.exp (Lval * t)
    have hC : 0 < C := Real.exp_pos _
    refine ⟨min δ₀ (ε / C), lt_min hδ₀ (div_pos hε hC), fun {y} hy ↦ ?_⟩
    calc dist (flowOnSimplex β γ μ ω t y) (flowOnSimplex β γ μ ω t x₀)
        ≤ C * dist y x₀ := hball_lip y (hy.trans_le (min_le_left _ _))
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  · have hid : flowOnSimplex β γ μ ω t = id := funext fun x₀ ↦ Subtype.ext <|
      flowMap_of_not fun h ↦ hpar ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    rw [hid]; exact continuous_id

/-- `flowOnSimplex β γ μ ω` is a continuous dynamical semigroup (`IsContinuousSemigroup`)
on `epidemicSimplex` whenever `β, γ, μ > 0` and `ω ≥ 0`. -/
theorem isContinuousSemigroup_flowOnSimplex {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    IsContinuousSemigroup (flowOnSimplex β γ μ ω) :=
  isContinuousSemigroup_iff_isSemiflow_and_continuous.mpr
    ⟨isSemiflow_flowOnSimplex hβ hγ hμ hω, fun t _ ↦ continuous_flowOnSimplex β γ μ ω t⟩

/-- Borel measurability of `flowOnSimplex β γ μ ω t` on `epidemicSimplex`. -/
theorem measurable_flowOnSimplex (β γ μ ω t : ℝ) : Measurable (flowOnSimplex β γ μ ω t) :=
  (continuous_flowOnSimplex β γ μ ω t).measurable

/-- Continuous-time Koopman semigroup composition law along `flowMap` for `s, t ≥ 0`. -/
theorem koopmanOp_flowMap_add {F : Type*} {β γ μ ω s t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (g : EuclideanSpace ℝ (Fin 4) → F) :
    koopmanOp (flowMap β γ μ ω) (s + t) g =
      koopmanOp (flowMap β γ μ ω) t (koopmanOp (flowMap β γ μ ω) s g) :=
  (isSemiflow_flowMap hβ hγ hμ hω).koopmanOp_add hs ht g

/-- Discrete iteration relation `K^{n Δt} = (U_{F^{Δt}})^n` along `flowMap` for `Δt ≥ 0`. -/
theorem koopmanOp_flowMap_nsmul {F : Type*} {β γ μ ω Δt : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (n : ℕ) (hΔt : 0 ≤ Δt)
    (g : EuclideanSpace ℝ (Fin 4) → F) :
    koopmanOp (flowMap β γ μ ω) ((n : ℝ) * Δt) g =
      (discreteKoopmanOp (flowMap β γ μ ω Δt))^[n] g :=
  (isSemiflow_flowMap hβ hγ hμ hω).koopmanOp_nsmul n hΔt g

/-- Semigroup composition law for the bundled `𝕜`-linear Koopman operator along `flowMap`. -/
theorem koopmanLinearMap_flowMap_add (𝕜 : Type*) {F : Type*} [Semiring 𝕜] [AddCommMonoid F]
    [Module 𝕜 F] {β γ μ ω s t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    koopmanLinearMap 𝕜 (F := F) (flowMap β γ μ ω) (s + t) =
      (koopmanLinearMap 𝕜 (flowMap β γ μ ω) t).comp (koopmanLinearMap 𝕜 (flowMap β γ μ ω) s) :=
  (isSemiflow_flowMap hβ hγ hμ hω).koopmanLinearMap_add 𝕜 hs ht

/-- Multiplicativity of the Koopman algebra endomorphism along `flowMap`. -/
theorem koopmanAlgHom_flowMap_mul (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    (β γ μ ω t : ℝ) (f g : EuclideanSpace ℝ (Fin 4) → A) :
    koopmanAlgHom R A (flowMap β γ μ ω) t (f * g) =
      koopmanAlgHom R A (flowMap β γ μ ω) t f * koopmanAlgHom R A (flowMap β γ μ ω) t g :=
  map_mul (koopmanAlgHom R A (flowMap β γ μ ω) t) f g

/-- Continuous-time Koopman semigroup composition law along `flowOnSimplex` for `s, t ≥ 0`. -/
theorem koopmanOp_flowOnSimplex_add {F : Type*} {β γ μ ω s t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (g : epidemicSimplex → F) :
    koopmanOp (flowOnSimplex β γ μ ω) (s + t) g =
      koopmanOp (flowOnSimplex β γ μ ω) t (koopmanOp (flowOnSimplex β γ μ ω) s g) :=
  (isSemiflow_flowOnSimplex hβ hγ hμ hω).koopmanOp_add hs ht g

/-- Discrete iteration relation along `flowOnSimplex` for `Δt ≥ 0`. -/
theorem koopmanOp_flowOnSimplex_nsmul {F : Type*} {β γ μ ω Δt : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (n : ℕ) (hΔt : 0 ≤ Δt)
    (g : epidemicSimplex → F) :
    koopmanOp (flowOnSimplex β γ μ ω) ((n : ℝ) * Δt) g =
      (discreteKoopmanOp (flowOnSimplex β γ μ ω Δt))^[n] g :=
  (isSemiflow_flowOnSimplex hβ hγ hμ hω).koopmanOp_nsmul n hΔt g

/-- Every observable `g` continuous on `normalizedDomain` has continuous forward Koopman
orbits along `flowMap`. -/
theorem hasContinuousKoopmanOrbit_flowMap_of_continuousOn {F : Type*} [TopologicalSpace F]
    (β γ μ ω : ℝ) {g : EuclideanSpace ℝ (Fin 4) → F} (hg : ContinuousOn g normalizedDomain) :
    HasContinuousKoopmanOrbit (flowMap β γ μ ω) g := by
  rw [hasContinuousKoopmanOrbit_iff]; intro x₀
  by_cases hx₀ : x₀ ∈ epidemicSimplex
  · exact hg.comp (continuousOn_flowMap_time β γ μ ω x₀) fun t _ ↦
      flowMap_mem_normalizedDomain β γ μ ω t hx₀
  · exact (continuousOn_const (c := g x₀)).congr fun t _ ↦ by
      rw [flowMap_of_not fun h ↦ hx₀ h.2.2.2.2.2]

/-- Every observable `g` continuous on `normalizedDomain` restricts to an observable with
continuous forward Koopman orbits along `flowOnSimplex`. -/
theorem hasContinuousKoopmanOrbit_flowOnSimplex_of_continuousOn {F : Type*} [TopologicalSpace F]
    (β γ μ ω : ℝ) {g : EuclideanSpace ℝ (Fin 4) → F} (hg : ContinuousOn g normalizedDomain) :
    HasContinuousKoopmanOrbit (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ g x.1) :=
  hasContinuousKoopmanOrbit_iff.mpr fun x₀ ↦
    hasContinuousKoopmanOrbit_flowMap_of_continuousOn β γ μ ω hg x₀.1

end SemiflowAndKoopman

/-! ## Section 2: Observable Dictionaries `D1` and `D2` -/

section ObservableDictionaries

/-- Observable `ψ₁(x) = s` (`x 0`, susceptible proportion). -/
def psi1 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0
lemma psi1_def (x : EuclideanSpace ℝ (Fin 4)) : psi1 x = x 0 := rfl
@[simp, grind =] lemma psi1_apply (x : EuclideanSpace ℝ (Fin 4)) : psi1 x = x 0 := rfl

/-- Observable `ψ₂(x) = i` (`x 1`, infected proportion). -/
def psi2 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 1
lemma psi2_def (x : EuclideanSpace ℝ (Fin 4)) : psi2 x = x 1 := rfl
@[simp, grind =] lemma psi2_apply (x : EuclideanSpace ℝ (Fin 4)) : psi2 x = x 1 := rfl

/-- Observable `ψ₃(x) = r` (`x 2`, recovered proportion). -/
def psi3 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 2
lemma psi3_def (x : EuclideanSpace ℝ (Fin 4)) : psi3 x = x 2 := rfl
@[simp, grind =] lemma psi3_apply (x : EuclideanSpace ℝ (Fin 4)) : psi3 x = x 2 := rfl

/-- Observable `ψ₄(x) = d` (`x 3`, deceased proportion). -/
def psi4 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 3
lemma psi4_def (x : EuclideanSpace ℝ (Fin 4)) : psi4 x = x 3 := rfl
@[simp, grind =] lemma psi4_apply (x : EuclideanSpace ℝ (Fin 4)) : psi4 x = x 3 := rfl

/-- Observable `ψ₅(x) = s * i` (`x 0 * x 1`). -/
def psi5 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0 * x 1
lemma psi5_def (x : EuclideanSpace ℝ (Fin 4)) : psi5 x = x 0 * x 1 := rfl
@[simp, grind =] lemma psi5_apply (x : EuclideanSpace ℝ (Fin 4)) : psi5 x = x 0 * x 1 := rfl

/-- Observable `ψ₆(x) = s * r` (`x 0 * x 2`). -/
def psi6 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0 * x 2
lemma psi6_def (x : EuclideanSpace ℝ (Fin 4)) : psi6 x = x 0 * x 2 := rfl
@[simp, grind =] lemma psi6_apply (x : EuclideanSpace ℝ (Fin 4)) : psi6 x = x 0 * x 2 := rfl

/-- Observable `ψ₇(x) = i * r` (`x 1 * x 2`). -/
def psi7 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 1 * x 2
lemma psi7_def (x : EuclideanSpace ℝ (Fin 4)) : psi7 x = x 1 * x 2 := rfl
@[simp, grind =] lemma psi7_apply (x : EuclideanSpace ℝ (Fin 4)) : psi7 x = x 1 * x 2 := rfl

/-- Observable `ψ₈(x) = s * i / (1 - d)` (`x 0 * x 1 / (1 - x 3)`). -/
noncomputable def psi8 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0 * x 1 / (1 - x 3)
lemma psi8_def (x : EuclideanSpace ℝ (Fin 4)) : psi8 x = x 0 * x 1 / (1 - x 3) := rfl
@[simp, grind =]
lemma psi8_apply (x : EuclideanSpace ℝ (Fin 4)) : psi8 x = x 0 * x 1 / (1 - x 3) := rfl

/-- Observable `ψ₉(x) = s ^ 2` (`x 0 ^ 2`). -/
def psi9 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0 ^ 2
lemma psi9_def (x : EuclideanSpace ℝ (Fin 4)) : psi9 x = x 0 ^ 2 := rfl
@[simp, grind =] lemma psi9_apply (x : EuclideanSpace ℝ (Fin 4)) : psi9 x = x 0 ^ 2 := rfl

/-- Observable `ψ₁₀(x) = i ^ 2` (`x 1 ^ 2`). -/
def psi10 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 1 ^ 2
lemma psi10_def (x : EuclideanSpace ℝ (Fin 4)) : psi10 x = x 1 ^ 2 := rfl
@[simp, grind =] lemma psi10_apply (x : EuclideanSpace ℝ (Fin 4)) : psi10 x = x 1 ^ 2 := rfl

/-- Observable `ψ₁₁(x) = r ^ 2` (`x 2 ^ 2`). -/
def psi11 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 2 ^ 2
lemma psi11_def (x : EuclideanSpace ℝ (Fin 4)) : psi11 x = x 2 ^ 2 := rfl
@[simp, grind =] lemma psi11_apply (x : EuclideanSpace ℝ (Fin 4)) : psi11 x = x 2 ^ 2 := rfl

/-- Observable `ψ₁₂(x) = d ^ 2` (`x 3 ^ 2`). -/
def psi12 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 3 ^ 2
lemma psi12_def (x : EuclideanSpace ℝ (Fin 4)) : psi12 x = x 3 ^ 2 := rfl
@[simp, grind =] lemma psi12_apply (x : EuclideanSpace ℝ (Fin 4)) : psi12 x = x 3 ^ 2 := rfl

/-- Minimal observable dictionary lift `D₁(x) = (s, i, r, d, s * i / (1 - d))`. -/
noncomputable def dict1 (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun j : Fin 5 ↦
    match j with | 0 => psi1 x | 1 => psi2 x | 2 => psi3 x | 3 => psi4 x | 4 => psi8 x

lemma dict1_def (x : EuclideanSpace ℝ (Fin 4)) :
    dict1 x = WithLp.toLp 2 fun j : Fin 5 ↦
      match j with | 0 => psi1 x | 1 => psi2 x | 2 => psi3 x | 3 => psi4 x | 4 => psi8 x := rfl

@[simp, grind =] lemma dict1_apply_zero (x : EuclideanSpace ℝ (Fin 4)) : dict1 x 0 = psi1 x := rfl
@[simp, grind =] lemma dict1_apply_one (x : EuclideanSpace ℝ (Fin 4)) : dict1 x 1 = psi2 x := rfl
@[simp, grind =] lemma dict1_apply_two (x : EuclideanSpace ℝ (Fin 4)) : dict1 x 2 = psi3 x := rfl
@[simp, grind =] lemma dict1_apply_three (x : EuclideanSpace ℝ (Fin 4)) : dict1 x 3 = psi4 x := rfl
@[simp, grind =] lemma dict1_apply_four (x : EuclideanSpace ℝ (Fin 4)) : dict1 x 4 = psi8 x := rfl

/-- Enriched observable dictionary lift `D₂(x) = (ψ₁(x), …, ψ₁₂(x))`. -/
noncomputable def dict2 (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 fun j : Fin 12 ↦ match j with
    | 0 => psi1 x | 1 => psi2 x | 2 => psi3 x | 3 => psi4 x | 4 => psi5 x | 5 => psi6 x
    | 6 => psi7 x | 7 => psi8 x | 8 => psi9 x | 9 => psi10 x | 10 => psi11 x | 11 => psi12 x

lemma dict2_def (x : EuclideanSpace ℝ (Fin 4)) :
    dict2 x = WithLp.toLp 2 fun j : Fin 12 ↦ match j with
      | 0 => psi1 x | 1 => psi2 x | 2 => psi3 x | 3 => psi4 x | 4 => psi5 x | 5 => psi6 x
      | 6 => psi7 x | 7 => psi8 x | 8 => psi9 x | 9 => psi10 x | 10 => psi11 x
      | 11 => psi12 x := rfl

@[simp, grind =] lemma dict2_apply_zero (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 0 = psi1 x := rfl
@[simp, grind =] lemma dict2_apply_one (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 1 = psi2 x := rfl
@[simp, grind =] lemma dict2_apply_two (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 2 = psi3 x := rfl
@[simp, grind =] lemma dict2_apply_three (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 3 = psi4 x := rfl
@[simp, grind =] lemma dict2_apply_four (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 4 = psi5 x := rfl
@[simp, grind =] lemma dict2_apply_five (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 5 = psi6 x := rfl
@[simp, grind =] lemma dict2_apply_six (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 6 = psi7 x := rfl
@[simp, grind =] lemma dict2_apply_seven (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 7 = psi8 x := rfl
@[simp, grind =] lemma dict2_apply_eight (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 8 = psi9 x := rfl
@[simp, grind =] lemma dict2_apply_nine (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 9 = psi10 x := rfl
@[simp, grind =] lemma dict2_apply_ten (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 10 = psi11 x := rfl
@[simp, grind =]
lemma dict2_apply_eleven (x : EuclideanSpace ℝ (Fin 4)) : dict2 x 11 = psi12 x := rfl

private lemma contDiffOn_coord_norm (j : Fin 4) :
    ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j) normalizedDomain :=
  ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff).contDiffOn

private lemma contDiffOn_withLp_fin {N : ℕ} {f : EuclideanSpace ℝ (Fin 4) → Fin N → ℝ}
    (hf : ∀ j : Fin N, ContDiffOn ℝ ⊤ (fun x ↦ f x j) normalizedDomain) :
    ContDiffOn ℝ ⊤ (fun x ↦ WithLp.toLp 2 (f x)) normalizedDomain := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap
  exact e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hf)

/-- Smoothness (`C^∞`) of `psi1` on `normalizedDomain`. -/
theorem contDiffOn_psi1 : ContDiffOn ℝ ⊤ psi1 normalizedDomain := contDiffOn_coord_norm 0
/-- Smoothness (`C^∞`) of `psi2` on `normalizedDomain`. -/
theorem contDiffOn_psi2 : ContDiffOn ℝ ⊤ psi2 normalizedDomain := contDiffOn_coord_norm 1
/-- Smoothness (`C^∞`) of `psi3` on `normalizedDomain`. -/
theorem contDiffOn_psi3 : ContDiffOn ℝ ⊤ psi3 normalizedDomain := contDiffOn_coord_norm 2
/-- Smoothness (`C^∞`) of `psi4` on `normalizedDomain`. -/
theorem contDiffOn_psi4 : ContDiffOn ℝ ⊤ psi4 normalizedDomain := contDiffOn_coord_norm 3
/-- Smoothness (`C^∞`) of `psi5` on `normalizedDomain`. -/
theorem contDiffOn_psi5 : ContDiffOn ℝ ⊤ psi5 normalizedDomain :=
  (contDiffOn_coord_norm 0).mul (contDiffOn_coord_norm 1)
/-- Smoothness (`C^∞`) of `psi6` on `normalizedDomain`. -/
theorem contDiffOn_psi6 : ContDiffOn ℝ ⊤ psi6 normalizedDomain :=
  (contDiffOn_coord_norm 0).mul (contDiffOn_coord_norm 2)
/-- Smoothness (`C^∞`) of `psi7` on `normalizedDomain`. -/
theorem contDiffOn_psi7 : ContDiffOn ℝ ⊤ psi7 normalizedDomain :=
  (contDiffOn_coord_norm 1).mul (contDiffOn_coord_norm 2)
/-- Smoothness (`C^∞`) of `psi8` on `normalizedDomain`. -/
theorem contDiffOn_psi8 : ContDiffOn ℝ ⊤ psi8 normalizedDomain :=
  ((contDiffOn_coord_norm 0).mul (contDiffOn_coord_norm 1)).div
    (contDiffOn_const.sub (contDiffOn_coord_norm 3))
    fun _ hx ↦ sub_ne_zero.mpr (mem_normalizedDomain_iff.mp hx).ne'
/-- Smoothness (`C^∞`) of `psi9` on `normalizedDomain`. -/
theorem contDiffOn_psi9 : ContDiffOn ℝ ⊤ psi9 normalizedDomain := (contDiffOn_coord_norm 0).pow 2
/-- Smoothness (`C^∞`) of `psi10` on `normalizedDomain`. -/
theorem contDiffOn_psi10 : ContDiffOn ℝ ⊤ psi10 normalizedDomain := (contDiffOn_coord_norm 1).pow 2
/-- Smoothness (`C^∞`) of `psi11` on `normalizedDomain`. -/
theorem contDiffOn_psi11 : ContDiffOn ℝ ⊤ psi11 normalizedDomain := (contDiffOn_coord_norm 2).pow 2
/-- Smoothness (`C^∞`) of `psi12` on `normalizedDomain`. -/
theorem contDiffOn_psi12 : ContDiffOn ℝ ⊤ psi12 normalizedDomain := (contDiffOn_coord_norm 3).pow 2

/-- Smoothness (`C^∞`) of the minimal observable map `dict1` on `normalizedDomain`. -/
theorem contDiffOn_dict1 : ContDiffOn ℝ ⊤ dict1 normalizedDomain :=
  contDiffOn_withLp_fin fun j ↦ by
    fin_cases j <;> first | exact contDiffOn_psi1 | exact contDiffOn_psi2 |
      exact contDiffOn_psi3 | exact contDiffOn_psi4 | exact contDiffOn_psi8

/-- Smoothness (`C^∞`) of the enriched observable map `dict2` on `normalizedDomain`. -/
theorem contDiffOn_dict2 : ContDiffOn ℝ ⊤ dict2 normalizedDomain :=
  contDiffOn_withLp_fin fun j ↦ by
    fin_cases j <;> first | exact contDiffOn_psi1 | exact contDiffOn_psi2 |
      exact contDiffOn_psi3 | exact contDiffOn_psi4 | exact contDiffOn_psi5 |
      exact contDiffOn_psi6 | exact contDiffOn_psi7 | exact contDiffOn_psi8 |
      exact contDiffOn_psi9 | exact contDiffOn_psi10 | exact contDiffOn_psi11 |
      exact contDiffOn_psi12

/-- On `epidemicSimplex`, the incidence observable satisfies `0 ≤ psi8 x ≤ 1 / 4`. -/
theorem psi8_bounds_of_mem_epidemicSimplex {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ epidemicSimplex) : 0 ≤ psi8 x ∧ psi8 x ≤ 1 / 4 := by
  have hmem := (mem_epidemicSimplex_iff).mp hx
  have htot := hmem.2.1; rw [totalPop_eq] at htot
  have hden : 0 < 1 - x 3 := sub_pos.mpr hmem.2.2
  have hsq : (x 0 + x 1) ^ 2 ≤ (1 - x 3) ^ 2 :=
    sq_le_sq' (by linarith [hmem.1 0, hmem.1 1, hmem.1 2]) (by linarith [hmem.1 2])
  refine ⟨div_nonneg (mul_nonneg (hmem.1 0) (hmem.1 1)) hden.le, ?_⟩
  rw [psi8_apply, div_le_div_iff₀ hden (by norm_num)]
  nlinarith [sq_nonneg (x 0 - x 1), hmem.1 3, hden.le]

/-- Every coordinate of `dict1 x` lies in `[0, 1]` for `x ∈ epidemicSimplex`. -/
theorem dict1_coord_mem_Icc {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ epidemicSimplex)
    (j : Fin 5) : 0 ≤ dict1 x j ∧ dict1 x j ≤ 1 := by
  have hc (k : Fin 4) : 0 ≤ x k ∧ x k ≤ 1 := ⟨((mem_epidemicSimplex_iff).mp hx).1 k,
    ODE.coord_le_of_mem_massSimplex (epidemicSimplex_subset_massSimplex hx) k⟩
  have h8 := psi8_bounds_of_mem_epidemicSimplex hx
  fin_cases j <;> first | exact hc 0 | exact hc 1 | exact hc 2 | exact hc 3 |
    exact ⟨h8.1, h8.2.trans (by norm_num)⟩

/-- Every coordinate of `dict2 x` lies in `[0, 1]` for `x ∈ epidemicSimplex`. -/
theorem dict2_coord_mem_Icc {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ epidemicSimplex)
    (j : Fin 12) : 0 ≤ dict2 x j ∧ dict2 x j ≤ 1 := by
  have hc (k : Fin 4) : 0 ≤ x k ∧ x k ≤ 1 := ⟨((mem_epidemicSimplex_iff).mp hx).1 k,
    ODE.coord_le_of_mem_massSimplex (epidemicSimplex_subset_massSimplex hx) k⟩
  have hm (a b : Fin 4) : 0 ≤ x a * x b ∧ x a * x b ≤ 1 :=
    ⟨mul_nonneg (hc a).1 (hc b).1, by nlinarith [(hc a).1, (hc a).2, (hc b).1, (hc b).2]⟩
  have h8 := psi8_bounds_of_mem_epidemicSimplex hx
  fin_cases j <;> dsimp [dict2, psi9, psi10, psi11, psi12] <;>
    first | exact hc 0 | exact hc 1 | exact hc 2 | exact hc 3 |
      exact hm 0 1 | exact hm 0 2 | exact hm 1 2 | exact ⟨h8.1, h8.2.trans (by norm_num)⟩ |
      simpa only [sq] using hm 0 0 | simpa only [sq] using hm 1 1 |
      simpa only [sq] using hm 2 2 | simpa only [sq] using hm 3 3

private lemma norm_le_sqrt_card_of_Icc {N : ℕ} (v : EuclideanSpace ℝ (Fin N))
    (hv : ∀ j : Fin N, 0 ≤ v j ∧ v j ≤ 1) : ‖v‖ ≤ Real.sqrt N := by
  refine (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg N)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg N)]
  calc ∑ j : Fin N, ‖v j‖ ^ 2
      ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_of_nonneg (hv j).1]; nlinarith [(hv j).1, (hv j).2]
    _ = N := by simp

/-- Euclidean norm bound `‖dict1 x‖ ≤ √5` on `epidemicSimplex`. -/
theorem norm_dict1_le {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ epidemicSimplex) :
    ‖dict1 x‖ ≤ Real.sqrt 5 := norm_le_sqrt_card_of_Icc (dict1 x) (dict1_coord_mem_Icc hx)

/-- Euclidean norm bound `‖dict2 x‖ ≤ √12` on `epidemicSimplex`. -/
theorem norm_dict2_le {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ epidemicSimplex) :
    ‖dict2 x‖ ≤ Real.sqrt 12 := norm_le_sqrt_card_of_Icc (dict2 x) (dict2_coord_mem_Icc hx)

/-- Explicit `5 × 12` coordinate projection matrix mapping `dict2 x` to `dict1 x`. -/
def dict2ToDict1Matrix : Matrix (Fin 5) (Fin 12) ℝ :=
  Matrix.of fun (i : Fin 5) (j : Fin 12) ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨
        (i = 3 ∧ j = 3) ∨ (i = 4 ∧ j = 7) then 1 else 0

lemma dict2ToDict1Matrix_def :
    dict2ToDict1Matrix = Matrix.of fun (i : Fin 5) (j : Fin 12) ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨
          (i = 3 ∧ j = 3) ∨ (i = 4 ∧ j = 7) then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma dict2ToDict1Matrix_apply (i : Fin 5) (j : Fin 12) :
    dict2ToDict1Matrix i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨
          (i = 3 ∧ j = 3) ∨ (i = 4 ∧ j = 7) then (1 : ℝ) else 0 := rfl

/-- Applying `dict2ToDict1Matrix.toEuclideanLin` to `dict2 x` recovers `dict1 x`. -/
theorem dict2ToDict1Matrix_toEuclideanLin_dict2 (x : EuclideanSpace ℝ (Fin 4)) :
    dict2ToDict1Matrix.toEuclideanLin (dict2 x) = dict1 x := by
  apply WithLp.ofLp_injective 2; ext i; rw [toLpLin_apply]
  fin_cases i <;> simp [dict2ToDict1Matrix, mulVec, dotProduct]

/-- `dict2ToDict1Matrix` has orthonormal rows (`P * Pᵀ = 1`). -/
theorem dict2ToDict1Matrix_mul_transpose :
    dict2ToDict1Matrix * dict2ToDict1Matrixᵀ = (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dict2ToDict1Matrix, Matrix.mul_apply]

/-- Four-compartment state `(a, b, c, d)` in `EuclideanSpace ℝ (Fin 4)`. -/
def simplexPoint (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦ match j with | 0 => a | 1 => b | 2 => c | 3 => d

lemma simplexPoint_def (a b c d : ℝ) :
    simplexPoint a b c d = WithLp.toLp 2 fun j : Fin 4 ↦
      match j with | 0 => a | 1 => b | 2 => c | 3 => d := rfl

@[simp, grind =] lemma simplexPoint_apply_zero (a b c d : ℝ) : simplexPoint a b c d 0 = a := rfl
@[simp, grind =] lemma simplexPoint_apply_one (a b c d : ℝ) : simplexPoint a b c d 1 = b := rfl
@[simp, grind =] lemma simplexPoint_apply_two (a b c d : ℝ) : simplexPoint a b c d 2 = c := rfl
@[simp, grind =] lemma simplexPoint_apply_three (a b c d : ℝ) : simplexPoint a b c d 3 = d := rfl

/-- Sufficient criteria for `simplexPoint a b c d` to lie in `epidemicSimplex`. -/
lemma simplexPoint_mem_epidemicSimplex {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hd1 : d < 1) (hsum : a + b + c + d = 1) :
    simplexPoint a b c d ∈ epidemicSimplex := by
  rw [mem_epidemicSimplex_iff, totalPop_eq]; refine ⟨fun j ↦ ?_, hsum, hd1⟩
  fin_cases j <;> assumption

/-- Criterion `d < 1` for `simplexPoint a b c d` to belong to `normalizedDomain`. -/
lemma simplexPoint_mem_normalizedDomain {a b c d : ℝ} (hd1 : d < 1) :
    simplexPoint a b c d ∈ normalizedDomain := (mem_normalizedDomain_iff).mpr hd1

private noncomputable def sp0 : epidemicSimplex := ⟨simplexPoint 1 0 0 0,
  simplexPoint_mem_epidemicSimplex (by norm_num) le_rfl le_rfl le_rfl (by norm_num) (by norm_num)⟩
private noncomputable def sp1 : epidemicSimplex := ⟨simplexPoint 0 1 0 0,
  simplexPoint_mem_epidemicSimplex le_rfl (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)⟩
private noncomputable def sp2 : epidemicSimplex := ⟨simplexPoint 0 0 1 0,
  simplexPoint_mem_epidemicSimplex le_rfl le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)⟩
private noncomputable def sp3 : epidemicSimplex := ⟨simplexPoint 0 0 (1 / 2) (1 / 2),
  simplexPoint_mem_epidemicSimplex le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)⟩
private noncomputable def sp4 : epidemicSimplex := ⟨simplexPoint (1 / 2) (1 / 2) 0 0,
  simplexPoint_mem_epidemicSimplex (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
    (by norm_num)⟩

private lemma dict1_sum_sp {c : Fin 5 → ℝ} {v0 v1 v2 v3 v4 : ℝ}
    (h0 : v0 = ∑ j : Fin 5, c j * dict1 sp0.1 j) (h1 : v1 = ∑ j : Fin 5, c j * dict1 sp1.1 j)
    (h2 : v2 = ∑ j : Fin 5, c j * dict1 sp2.1 j) (h3 : v3 = ∑ j : Fin 5, c j * dict1 sp3.1 j)
    (h4 : v4 = ∑ j : Fin 5, c j * dict1 sp4.1 j) :
    c 0 = v0 ∧ c 1 = v1 ∧ c 2 = v2 ∧ c 3 = 2 * v3 - v2 ∧ c 4 = 4 * v4 - 2 * v0 - 2 * v1 := by
  simp only [Fin.sum_univ_five, dict1_apply_zero, dict1_apply_one, dict1_apply_two,
    dict1_apply_three, dict1_apply_four, psi1_apply, psi2_apply, psi3_apply, psi4_apply,
    psi8_apply, sp0, sp1, sp2, sp3, sp4, simplexPoint] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4; exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

/-- The five observables of `dict1` are linearly independent on `epidemicSimplex`. -/
theorem dict1_linearIndependent_on_epidemicSimplex :
    LinearIndependent ℝ (fun j : Fin 5 ↦ fun x : epidemicSimplex ↦ dict1 x.1 j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∀ x : epidemicSimplex, (0 : ℝ) = ∑ j : Fin 5, c j * dict1 x.1 j :=
    fun x ↦ (congrFun hc x).symm
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ :=
    dict1_sum_sp (hsum sp0) (hsum sp1) (hsum sp2) (hsum sp3) (hsum sp4)
  intro j; fin_cases j <;> (dsimp; linarith)

/-- Interpolation identity: any `f : epidemicSimplex → ℝ` in `span dict1` is uniquely expressed at
`q` from its values at `(1,0,0,0)`, `(0,1,0,0)`, `(0,0,1,0)`, `(0,0,1/2,1/2)`, and
`(1/2,1/2,0,0)`. -/
lemma dict1_span_eval_eq {f : epidemicSimplex → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range fun j : Fin 5 ↦ fun x : epidemicSimplex ↦ dict1 x.1 j))
    {x0 x1 x2 x3 x4 : epidemicSimplex} (hx0 : x0.1 = simplexPoint 1 0 0 0)
    (hx1 : x1.1 = simplexPoint 0 1 0 0) (hx2 : x2.1 = simplexPoint 0 0 1 0)
    (hx3 : x3.1 = simplexPoint 0 0 (1 / 2) (1 / 2))
    (hx4 : x4.1 = simplexPoint (1 / 2) (1 / 2) 0 0) (q : epidemicSimplex) :
    f q = f x0 * dict1 q.1 0 + f x1 * dict1 q.1 1 + f x2 * dict1 q.1 2 +
      (2 * f x3 - f x2) * dict1 q.1 3 +
      (4 * f x4 - 2 * f x0 - 2 * f x1) * dict1 q.1 4 := by
  classical
  have ex0 : x0 = sp0 := Subtype.ext hx0
  have ex1 : x1 = sp1 := Subtype.ext hx1
  have ex2 : x2 = sp2 := Subtype.ext hx2
  have ex3 : x3 = sp3 := Subtype.ext hx3
  have ex4 : x4 = sp4 := Subtype.ext hx4
  subst ex0 ex1 ex2 ex3 ex4
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hf; obtain ⟨φ, hφ⟩ := hf
  have hval : ∀ x : epidemicSimplex, f x = ∑ j : Fin 5, φ j * dict1 x.1 j := fun x ↦ by
    simpa [Finsupp.sum_fintype, smul_eq_mul] using (congrFun hφ x).symm
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ :=
    dict1_sum_sp (hval sp0) (hval sp1) (hval sp2) (hval sp3) (hval sp4)
  have hq := hval q; rw [Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4] at hq; exact hq

/-- Every enrichment observable `ψ₅, ψ₆, ψ₇, ψ₉, ψ₁₀, ψ₁₁, ψ₁₂` in `dict2` lies outside
the linear span of `dict1` even when restricted to `epidemicSimplex`. -/
theorem dict2_enrichment_not_mem_span_dict1 (k : Fin 12)
    (hk : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11) :
    (fun x : epidemicSimplex ↦ dict2 x.1 k) ∉
      Submodule.span ℝ (Set.range fun j : Fin 5 ↦ fun x : epidemicSimplex ↦ dict1 x.1 j) := by
  intro hmem
  have check (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hd1 : d < 1)
      (hsum : a + b + c + d = 1) := dict1_span_eval_eq hmem rfl rfl rfl rfl rfl
    (x0 := sp0) (x1 := sp1) (x2 := sp2) (x3 := sp3) (x4 := sp4)
    ⟨simplexPoint a b c d, simplexPoint_mem_epidemicSimplex ha hb hc hd hd1 hsum⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hq := check (1 / 4) (1 / 4) 0 (1 / 2) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)
    simp [sp0, sp1, sp2, sp3, sp4, simplexPoint] at hq; norm_num at hq
  · have hq := check (1 / 2) 0 (1 / 2) 0 (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
      (by norm_num)
    simp [sp0, sp1, sp2, sp3, sp4, simplexPoint] at hq
  · have hq := check 0 (1 / 2) (1 / 2) 0 le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num)
    simp [sp0, sp1, sp2, sp3, sp4, simplexPoint] at hq
  · have hq := check (1 / 2) 0 (1 / 2) 0 (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
      (by norm_num)
    simp [sp0, sp1, sp2, sp3, sp4, simplexPoint] at hq; norm_num at hq
  · have hq := check 0 (1 / 2) (1 / 2) 0 le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num)
    simp [sp0, sp1, sp2, sp3, sp4, simplexPoint] at hq; norm_num at hq
  · have hq := check 0 (1 / 2) (1 / 2) 0 le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num)
    simp [sp0, sp1, sp2, sp3, sp4, simplexPoint] at hq; norm_num at hq
  · have hq := check 0 0 (3 / 4) (1 / 4) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    simp [sp0, sp1, sp2, sp3, sp4, simplexPoint] at hq; norm_num at hq

/-- Quadratic conservation annihilator vector on `epidemicSimplex`:
`[-1, -1, -1, 1, 2, 2, 2, 0, 1, 1, 1, -1]`. -/
def dict2SimplexAnnihilator : Fin 12 → ℝ := ![-1, -1, -1, 1, 2, 2, 2, 0, 1, 1, 1, -1]

lemma dict2SimplexAnnihilator_def :
    dict2SimplexAnnihilator = ![-1, -1, -1, 1, 2, 2, 2, 0, 1, 1, 1, -1] := rfl

/-- The quadratic conservation annihilator `dict2SimplexAnnihilator` is nonzero. -/
lemma dict2SimplexAnnihilator_ne_zero : dict2SimplexAnnihilator ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0; simp [dict2SimplexAnnihilator] at h0

/-- **Exact quadratic conservation identity for `dict2` on `epidemicSimplex`**:
`-(s + i + r) + d + 2(si + sr + ir) + s² + i² + r² - d² = 0`. -/
theorem dict2_simplex_relation {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ epidemicSimplex) :
    ∑ j : Fin 12, dict2SimplexAnnihilator j * dict2 x j = 0 := by
  have htot := ((mem_epidemicSimplex_iff).mp hx).2.1; rw [totalPop_eq] at htot
  have hsum_expand : ∑ j : Fin 12, dict2SimplexAnnihilator j * dict2 x j =
      -(x 0 + x 1 + x 2) + x 3 + 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - x 3 ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp [dict2SimplexAnnihilator, dict2, psi1, psi2, psi3, psi4, psi5, psi6, psi7, psi8,
      psi9, psi10, psi11, psi12]; ring
  rw [hsum_expand]
  have hsum : x 0 + x 1 + x 2 = 1 - x 3 := by linarith
  have hsq : (x 0 + x 1 + x 2) ^ 2 = (1 - x 3) ^ 2 := congrArg (· ^ 2) hsum
  linarith

/-- On `normalizedDomain`, all twelve observables of `dict2` are linearly independent over `ℝ`. -/
theorem dict2_linearIndependent_on_normalizedDomain :
    LinearIndependent ℝ (fun j : Fin 12 ↦ fun x : normalizedDomain ↦ dict2 x.1 j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have eval_pt (a b r d : ℝ) (hd : d < 1) :
      c 0 * a + c 1 * b + c 2 * r + c 3 * d + c 4 * (a * b) + c 5 * (a * r) + c 6 * (b * r) +
        c 7 * (a * b / (1 - d)) + c 8 * a ^ 2 + c 9 * b ^ 2 + c 10 * r ^ 2 + c 11 * d ^ 2 = 0 := by
    have h := congrFun hc ⟨simplexPoint a b r d, simplexPoint_mem_normalizedDomain hd⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at h
    simp only [dict2, psi1, psi2, psi3, psi4, psi5, psi6, psi7, psi8, psi9, psi10, psi11, psi12,
      simplexPoint, WithLp.ofLp_toLp] at h
    dsimp at h; linarith
  have e_s_pos := eval_pt 1 0 0 0 (by norm_num); have e_s_neg := eval_pt (-1) 0 0 0 (by norm_num)
  have e_i_pos := eval_pt 0 1 0 0 (by norm_num); have e_i_neg := eval_pt 0 (-1) 0 0 (by norm_num)
  have e_r_pos := eval_pt 0 0 1 0 (by norm_num); have e_r_neg := eval_pt 0 0 (-1) 0 (by norm_num)
  have e_sr := eval_pt 1 0 1 0 (by norm_num); have e_ir := eval_pt 0 1 1 0 (by norm_num)
  have e_si := eval_pt 1 1 0 0 (by norm_num); have e_d_neg := eval_pt 0 0 0 (-1) (by norm_num)
  have e_d_half := eval_pt 0 0 0 (1 / 2) (by norm_num)
  have e_sid := eval_pt 1 1 0 (1 / 2) (by norm_num)
  norm_num at e_s_pos e_s_neg e_i_pos e_i_neg e_r_pos e_r_neg e_sr e_ir e_si
  norm_num at e_d_neg e_d_half e_sid
  intro j; fin_cases j <;> (dsimp; linarith)

end ObservableDictionaries

end Papers.arxiv_2508_16766
