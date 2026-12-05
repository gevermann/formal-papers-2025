module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuliang Bai, Rui Li, Shuang Liu, Xin Lai,
   "Ricci Flow on Weighted Digraphs with Balancing Factor", arXiv:2509.19989v1,
   https://arxiv.org/abs/2509.19989v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2509_19989.Curvature

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# Continuous Ricci Flow on Directed Graphs

This module formalizes Section 4 and the continuous $\sigma$-volume correspondence of Section 5.2
of Bai, Li, Liu, and Lai (*Ricci Flow on Weighted Digraphs with Balancing Factor*,
`arXiv:2509.19989v1`) on top of the unified directed-edge curvature and volume API in
`Papers.arxiv_2509_19989.Curvature`, developing:

1. **Continuous Ricci flow ODEs, volume conservation, and scaling correspondence**:
   the unit-normalized flow (`ricciFlowField`, `IsNormRicciFlowSolution`,
   `IsNormRicciFlowSolutionOn`), unnormalized flow (`unnormRicciFlowField`,
   `IsUnnormRicciFlowSolution`), $\sigma$-normalized flow (`sigmaRicciFlowField`,
   `IsSigmaRicciFlowSolution`), conservation of total edge volume along solutions, and the exact
   scaling correspondence between unnormalized and normalized flows.
2. **Global existence, uniqueness, and exponential weight bounds on $[0, +\infty)$**:
   a priori uniform exponential edge-weight bounds (`normRicciFlow_exp_bounds`,
   `sigmaRicciFlow_exp_bounds`) and existence and uniqueness of global positive solutions for both
   unit-normalized and $\sigma$-normalized continuous directed Ricci flows via clamped
   Picard–Lindelöf approximations, exponential exit-time bounds, and Grönwall uniqueness.

## Main declarations

- `Papers.arxiv_2509_19989.ricciFlowField`,
  `Papers.arxiv_2509_19989.unnormRicciFlowField`,
  `Papers.arxiv_2509_19989.sigmaRicciFlowField`,
  `Papers.arxiv_2509_19989.IsNormRicciFlowSolution`,
  `Papers.arxiv_2509_19989.IsNormRicciFlowSolutionOn`,
  `Papers.arxiv_2509_19989.IsUnnormRicciFlowSolution`,
  `Papers.arxiv_2509_19989.IsSigmaRicciFlowSolution`
- `Papers.arxiv_2509_19989.sum_ricciFlowField_eq_zero`,
  `Papers.arxiv_2509_19989.sum_sigmaRicciFlowField_eq_zero`,
  `Papers.arxiv_2509_19989.hasDerivWithinAt_graphVolume_zero`,
  `Papers.arxiv_2509_19989.hasDerivWithinAt_graphVolume_zero_on`,
  `Papers.arxiv_2509_19989.graphVolume_eq_one_of_isNormRicciFlowSolution`,
  `Papers.arxiv_2509_19989.graphVolume_eq_one_of_isNormRicciFlowSolutionOn`,
  `Papers.arxiv_2509_19989.graphVolume_eq_sigma_of_isSigmaRicciFlowSolution`
- `Papers.arxiv_2509_19989.normRicciFlow_of_unnormRicciFlow`,
  `Papers.arxiv_2509_19989.sigmaRicciFlow_of_unnormRicciFlow`
- `Papers.arxiv_2509_19989.normRicciFlow_exp_bounds`,
  `Papers.arxiv_2509_19989.sigmaRicciFlow_exp_bounds`,
  `Papers.arxiv_2509_19989.existsUnique_normRicciFlowSolution`,
  `Papers.arxiv_2509_19989.existsUnique_sigmaRicciFlowSolution`

## Source correspondence

- `main.tex` (`\label{sec:directed_flow}` and Section 5.2, `arXiv:2509.19989v1`).

## Formalization Notes

In the proof of global existence, the displayed a priori exponential
bounds omit the time variable $t$ in the exponent; the formalization establishes the exact
time-dependent bounds $w_e(0) \exp(\pm 2Kt)$ for all $t \ge 0$ (`normRicciFlow_exp_bounds`,
`sigmaRicciFlow_exp_bounds`).
-/

public section

open Digraph Filter Finset Function Metric Relation Set TauCeti
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2509_19989

/-! ### 1. Continuous Ricci Flow ODEs, Volume Conservation, and Scaling Correspondence -/

section RicciFlowODEs

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
  (β : V → ℝ) (d : V → V → ℝ)

/-- Vector field of the unit-normalized continuous directed Ricci flow:
`F(w)_e = -κ_e(w) w_e + w_e ∑_{h ∈ E} κ_h(w) w_h`. -/
noncomputable def ricciFlowField (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : ℝ :=
  -edgeCurvature D β d w e * w e + w e * avgCurvature D β d w

/-- Definitional unfolding of `ricciFlowField`. -/
theorem ricciFlowField_def (w : DigraphEdge D → ℝ) (e : DigraphEdge D) :
    ricciFlowField D β d w e =
      -edgeCurvature D β d w e * w e + w e * avgCurvature D β d w := by rfl

/-- Vector field of the unnormalized continuous directed Ricci flow:
`F̃(w)_e = -κ_e(w) w_e`. -/
noncomputable def unnormRicciFlowField (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : ℝ :=
  -edgeCurvature D β d w e * w e

/-- Definitional unfolding of `unnormRicciFlowField`. -/
theorem unnormRicciFlowField_def (w : DigraphEdge D → ℝ) (e : DigraphEdge D) :
    unnormRicciFlowField D β d w e = -edgeCurvature D β d w e * w e := by rfl

/-- Vector field of the `σ`-volume normalized continuous directed Ricci flow:
`F_σ(w)_e = -κ_e(w) w_e + (w_e / σ) ∑_{h ∈ E} κ_h(w) w_h`. -/
noncomputable def sigmaRicciFlowField (σ : ℝ) (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : ℝ :=
  -edgeCurvature D β d w e * w e + (w e / σ) * avgCurvature D β d w

/-- Definitional unfolding of `sigmaRicciFlowField`. -/
theorem sigmaRicciFlowField_def (σ : ℝ) (w : DigraphEdge D → ℝ) (e : DigraphEdge D) :
    sigmaRicciFlowField D β d σ w e =
      -edgeCurvature D β d w e * w e + (w e / σ) * avgCurvature D β d w := by rfl

/-- Expression of `sigmaRicciFlowField` in terms of `sigmaAvgCurvature`. -/
theorem sigmaRicciFlowField_eq_mul_sigmaAvgCurvature (σ : ℝ) (w : DigraphEdge D → ℝ)
    (e : DigraphEdge D) :
    sigmaRicciFlowField D β d σ w e =
      w e * (-edgeCurvature D β d w e + sigmaAvgCurvature D β d σ w) := by
  rw [sigmaRicciFlowField_def, sigmaAvgCurvature_def]; ring

/-- At `σ = 1`, `sigmaRicciFlowField` equals `ricciFlowField`. -/
@[simp]
theorem sigmaRicciFlowField_one (w : DigraphEdge D → ℝ) :
    sigmaRicciFlowField D β d 1 w = ricciFlowField D β d w := by
  ext e; rw [sigmaRicciFlowField_def, ricciFlowField_def, div_one]

/-- A global solution `w : ℝ → DigraphEdge D → ℝ` on `[0, +∞)` to the unit-normalized continuous
directed Ricci flow with initial condition `w₀`. -/
structure IsNormRicciFlowSolution (w₀ : DigraphEdge D → ℝ) (w : ℝ → DigraphEdge D → ℝ) : Prop where
  /-- Edge weights remain strictly positive for all `t ≥ 0`. -/
  pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ e : DigraphEdge D, 0 < w t e
  /-- Initial condition `w(0) = w₀`. -/
  init : w 0 = w₀
  /-- Differential equation `dw/dt = ricciFlowField(w(t))` on `[0, +∞)`. -/
  deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w (ricciFlowField D β d (w t)) (Set.Ici 0) t

/-- Characterization of `IsNormRicciFlowSolution`. -/
theorem isNormRicciFlowSolution_iff (w₀ : DigraphEdge D → ℝ) (w : ℝ → DigraphEdge D → ℝ) :
    IsNormRicciFlowSolution D β d w₀ w ↔
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ e : DigraphEdge D, 0 < w t e) ∧ w 0 = w₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w (ricciFlowField D β d (w t)) (Set.Ici 0) t) :=
  ⟨fun h ↦ ⟨h.pos, h.init, h.deriv⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A finite-time solution `w : ℝ → DigraphEdge D → ℝ` on `[0, T]` to the unit-normalized
continuous directed Ricci flow with initial condition `w₀`. -/
structure IsNormRicciFlowSolutionOn (T : ℝ) (w₀ : DigraphEdge D → ℝ)
    (w : ℝ → DigraphEdge D → ℝ) : Prop where
  /-- Edge weights remain strictly positive on `[0, T]`. -/
  pos : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ e : DigraphEdge D, 0 < w t e
  /-- Initial condition `w(0) = w₀`. -/
  init : w 0 = w₀
  /-- Differential equation `dw/dt = ricciFlowField(w(t))` on `[0, T]`. -/
  deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt w (ricciFlowField D β d (w t)) (Set.Icc 0 T) t

/-- Characterization of `IsNormRicciFlowSolutionOn`. -/
theorem isNormRicciFlowSolutionOn_iff (T : ℝ) (w₀ : DigraphEdge D → ℝ)
    (w : ℝ → DigraphEdge D → ℝ) :
    IsNormRicciFlowSolutionOn D β d T w₀ w ↔
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ e : DigraphEdge D, 0 < w t e) ∧ w 0 = w₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt w (ricciFlowField D β d (w t)) (Set.Icc 0 T) t) :=
  ⟨fun h ↦ ⟨h.pos, h.init, h.deriv⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A global solution `w : ℝ → DigraphEdge D → ℝ` on `[0, +∞)` to the unnormalized continuous
directed Ricci flow with initial condition `w₀`. -/
structure IsUnnormRicciFlowSolution (w₀ : DigraphEdge D → ℝ)
    (w : ℝ → DigraphEdge D → ℝ) : Prop where
  /-- Edge weights remain strictly positive for all `t ≥ 0`. -/
  pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ e : DigraphEdge D, 0 < w t e
  /-- Initial condition `w(0) = w₀`. -/
  init : w 0 = w₀
  /-- Differential equation `dw/dt = unnormRicciFlowField(w(t))` on `[0, +∞)`. -/
  deriv : ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt w (unnormRicciFlowField D β d (w t)) (Set.Ici 0) t

/-- Characterization of `IsUnnormRicciFlowSolution`. -/
theorem isUnnormRicciFlowSolution_iff (w₀ : DigraphEdge D → ℝ) (w : ℝ → DigraphEdge D → ℝ) :
    IsUnnormRicciFlowSolution D β d w₀ w ↔
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ e : DigraphEdge D, 0 < w t e) ∧ w 0 = w₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt w (unnormRicciFlowField D β d (w t)) (Set.Ici 0) t) :=
  ⟨fun h ↦ ⟨h.pos, h.init, h.deriv⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A global solution `w : ℝ → DigraphEdge D → ℝ` on `[0, +∞)` to the `σ`-volume normalized
continuous directed Ricci flow with initial condition `w₀`. -/
structure IsSigmaRicciFlowSolution (σ : ℝ) (w₀ : DigraphEdge D → ℝ)
    (w : ℝ → DigraphEdge D → ℝ) : Prop where
  /-- Edge weights remain strictly positive for all `t ≥ 0`. -/
  pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ e : DigraphEdge D, 0 < w t e
  /-- Initial condition `w(0) = w₀`. -/
  init : w 0 = w₀
  /-- Differential equation `dw/dt = sigmaRicciFlowField(σ, w(t))` on `[0, +∞)`. -/
  deriv : ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt w (sigmaRicciFlowField D β d σ (w t)) (Set.Ici 0) t

/-- Characterization of `IsSigmaRicciFlowSolution`. -/
theorem isSigmaRicciFlowSolution_iff (σ : ℝ) (w₀ : DigraphEdge D → ℝ)
    (w : ℝ → DigraphEdge D → ℝ) :
    IsSigmaRicciFlowSolution D β d σ w₀ w ↔
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ e : DigraphEdge D, 0 < w t e) ∧ w 0 = w₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt w (sigmaRicciFlowField D β d σ (w t)) (Set.Ici 0) t) :=
  ⟨fun h ↦ ⟨h.pos, h.init, h.deriv⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- At `σ = 1`, `IsNormRicciFlowSolution` and `IsSigmaRicciFlowSolution` coincide. -/
theorem isNormRicciFlowSolution_iff_isSigmaRicciFlowSolution_one
    (w₀ : DigraphEdge D → ℝ) (w : ℝ → DigraphEdge D → ℝ) :
    IsNormRicciFlowSolution D β d w₀ w ↔ IsSigmaRicciFlowSolution D β d 1 w₀ w := by
  simp only [isNormRicciFlowSolution_iff, isSigmaRicciFlowSolution_iff, sigmaRicciFlowField_one]

section
variable {D} {β} {d}

/-- Restricting a global solution on `[0, +∞)` to `[0, T]` (`T ≥ 0`) yields a finite-time
solution on `[0, T]`. -/
theorem IsNormRicciFlowSolution.on {T : ℝ} {w₀ : DigraphEdge D → ℝ} {w : ℝ → DigraphEdge D → ℝ}
    (hw : IsNormRicciFlowSolution D β d w₀ w) :
    IsNormRicciFlowSolutionOn D β d T w₀ w :=
  ⟨fun t ht ↦ hw.pos t ht.1, hw.init, fun t ht ↦ (hw.deriv t ht.1).mono Icc_subset_Ici_self⟩

/-- Restricting a solution on `[0, T₂]` to `[0, T₁]` (`T₁ ≤ T₂`) yields a solution on `[0, T₁]`.
-/
theorem IsNormRicciFlowSolutionOn.mono {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {w₀ : DigraphEdge D → ℝ} {w : ℝ → DigraphEdge D → ℝ}
    (hw : IsNormRicciFlowSolutionOn D β d T₂ w₀ w) :
    IsNormRicciFlowSolutionOn D β d T₁ w₀ w :=
  ⟨fun t ht ↦ hw.pos t (Icc_subset_Icc_right hT ht), hw.init,
    fun t ht ↦ (hw.deriv t (Icc_subset_Icc_right hT ht)).mono (Icc_subset_Icc_right hT)⟩

end

/-- Sum of `ricciFlowField` over all edges vanishes whenever `graphVolume D w = 1`. -/
theorem sum_ricciFlowField_eq_zero {w : DigraphEdge D → ℝ} (hw : graphVolume D w = 1) :
    ∑ e : DigraphEdge D, ricciFlowField D β d w e = 0 := by
  simp_rw [ricciFlowField_def, neg_mul]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← avgCurvature_def,
    ← graphVolume_def, hw, one_mul, neg_add_cancel]

/-- Sum of `sigmaRicciFlowField` over all edges vanishes whenever `graphVolume D w = σ` (`σ ≠ 0`).
-/
theorem sum_sigmaRicciFlowField_eq_zero {σ : ℝ} (hσ : σ ≠ 0)
    {w : DigraphEdge D → ℝ} (hw : graphVolume D w = σ) :
    ∑ e : DigraphEdge D, sigmaRicciFlowField D β d σ w e = 0 := by
  simp_rw [sigmaRicciFlowField_def, neg_mul]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    ← avgCurvature_def, ← graphVolume_def, hw, div_self hσ, one_mul, neg_add_cancel]

private lemma hasDerivWithinAt_graphVolume_of_ricciFlowField {w : ℝ → DigraphEdge D → ℝ}
    {s : Set ℝ} {t : ℝ} (hderiv : HasDerivWithinAt w (ricciFlowField D β d (w t)) s t) :
    HasDerivWithinAt (fun τ ↦ graphVolume D (w τ))
      ((graphVolume D (w t) - 1) * avgCurvature D β d (w t)) s t := by
  have hsum : HasDerivWithinAt (fun τ ↦ ∑ e : DigraphEdge D, w τ e)
      (∑ e : DigraphEdge D, ricciFlowField D β d (w t) e) s t :=
    HasDerivWithinAt.fun_sum fun e _ ↦ (hasDerivWithinAt_pi.1 hderiv) e
  have hval : ∑ e : DigraphEdge D, ricciFlowField D β d (w t) e =
      (graphVolume D (w t) - 1) * avgCurvature D β d (w t) := by
    simp_rw [ricciFlowField_def, neg_mul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← avgCurvature_def,
      ← graphVolume_def]; ring
  simpa only [graphVolume_def, hval] using hsum

private lemma hasDerivWithinAt_graphVolume_of_sigmaRicciFlowField {σ : ℝ} (hσ : σ ≠ 0)
    {w : ℝ → DigraphEdge D → ℝ} {s : Set ℝ} {t : ℝ}
    (hderiv : HasDerivWithinAt w (sigmaRicciFlowField D β d σ (w t)) s t) :
    HasDerivWithinAt (fun τ ↦ graphVolume D (w τ))
      ((graphVolume D (w t) - σ) * (avgCurvature D β d (w t) / σ)) s t := by
  have hsum : HasDerivWithinAt (fun τ ↦ ∑ e : DigraphEdge D, w τ e)
      (∑ e : DigraphEdge D, sigmaRicciFlowField D β d σ (w t) e) s t :=
    HasDerivWithinAt.fun_sum fun e _ ↦ (hasDerivWithinAt_pi.1 hderiv) e
  have hval : ∑ e : DigraphEdge D, sigmaRicciFlowField D β d σ (w t) e =
      (graphVolume D (w t) - σ) * (avgCurvature D β d (w t) / σ) := by
    simp_rw [sigmaRicciFlowField_def, neg_mul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      ← avgCurvature_def, ← graphVolume_def]
    generalize avgCurvature D β d (w t) = A; generalize graphVolume D (w t) = V
    field_simp; ring
  simpa only [graphVolume_def, hval] using hsum

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {T t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T)
    (hf : HasDerivWithinAt f f' (Set.Icc 0 T) t) :
    HasDerivWithinAt f f' (Set.Ici t) t :=
  hf.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2)
    fun _ hx ↦ ⟨ht.1.trans hx.1, hx.2.le⟩)

end RicciFlowODEs

section MaxCurvBound

variable {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (d : V → V → ℝ)

private noncomputable def maxCurvBound
    (hne : (Finset.univ : Finset (DigraphEdge D)).Nonempty) : ℝ :=
  Finset.univ.sup' hne (fun e : DigraphEdge D ↦ 2 * directedDiam d / d e.1.1 e.1.2)

private lemma le_maxCurvBound (hne : (Finset.univ : Finset (DigraphEdge D)).Nonempty)
    (e : DigraphEdge D) : 2 * directedDiam d / d e.1.1 e.1.2 ≤ maxCurvBound D d hne :=
  Finset.le_sup' (fun h : DigraphEdge D ↦ 2 * directedDiam d / d h.1.1 h.1.2) (Finset.mem_univ e)

private lemma maxCurvBound_nonneg (hloop : D.IsLoopless) [IsDirectedMetric d]
    (hne : (Finset.univ : Finset (DigraphEdge D)).Nonempty) : 0 ≤ maxCurvBound D d hne := by
  have ⟨e₀, _⟩ := hne
  exact le_trans (div_nonneg (mul_nonneg zero_le_two (directedDiam_nonneg d))
    (IsDirectedMetric.pos_of_ne (DigraphEdge.ne_of_isLoopless hloop e₀)).le)
    (le_maxCurvBound D d hne e₀)

end MaxCurvBound

section RicciFlowODEs

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
  (β : V → ℝ) (d : V → V → ℝ)

private lemma eq_const_of_volume_ode (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) [IsDirectedMetric d]
    {T : ℝ} (hT : 0 ≤ T) {w : ℝ → DigraphEdge D → ℝ}
    (hw_pos : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ e : DigraphEdge D, 0 < w t e)
    (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (c α : ℝ) (hinit : graphVolume D (w 0) = c)
    (hderiv : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ graphVolume D (w τ) - c)
        ((graphVolume D (w t) - c) * (α * avgCurvature D β d (w t))) (Set.Ici t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, graphVolume D (w t) = c := by
  by_cases hne : (Finset.univ : Finset (DigraphEdge D)).Nonempty
  · let K : ℝ := maxCurvBound D d hne
    have hK_nonneg := maxCurvBound_nonneg D d hloop hne
    have hvol_cont : ContinuousOn (fun τ ↦ graphVolume D (w τ)) (Set.Icc 0 T) := by
      simp_rw [graphVolume_def]
      exact continuousOn_finsetSum Finset.univ fun e _ ↦
        (continuous_apply e).comp_continuousOn hw_cont
    obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hT⟩ hvol_cont
    set M_V : ℝ := max (graphVolume D (w t_max)) 0
    have havg_bound : ∀ t ∈ Set.Icc (0 : ℝ) T,
        |α * avgCurvature D β d (w t)| ≤ |α| * (K * M_V) := fun t ht ↦ by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
      have hsum_le : |avgCurvature D β d (w t)| ≤ K * graphVolume D (w t) := by
        rw [avgCurvature_def, graphVolume_def, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
        rw [abs_mul, abs_of_pos (hw_pos t ht e)]
        exact mul_le_mul_of_nonneg_right
          ((abs_edgeCurvature_le D hD hloop β hβ d (hw_pos t ht) e).trans
            (le_maxCurvBound D d hne e))
          (hw_pos t ht e).le
      exact hsum_le.trans (mul_le_mul_of_nonneg_left
        ((ht_max ht).trans (le_max_left _ _)) hK_nonneg)
    have hf_eq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := |α| * (K * M_V))
      (hvol_cont.sub continuousOn_const) hderiv (sub_eq_zero.2 hinit) fun t ht ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (havg_bound t (Ico_subset_Icc_self ht)) (abs_nonneg _)
    exact fun t ht ↦ sub_eq_zero.1 (hf_eq t ht)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hvol0 : ∀ u : DigraphEdge D → ℝ, graphVolume D u = 0 :=
      fun u ↦ by rw [graphVolume_def, hne, Finset.sum_empty]
    intro t _; rw [hvol0 (w t), ← hinit, hvol0 (w 0)]

/-- Conservation of total edge volume `graphVolume D (w t) = 1` along any finite-time solution
on `[0, T]` to the unit-normalized continuous Ricci flow. -/
theorem graphVolume_eq_one_of_isNormRicciFlowSolutionOn (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) [IsDirectedMetric d]
    {T : ℝ} (hT : 0 ≤ T) {w₀ : DigraphEdge D → ℝ} (hw₀_sum : graphVolume D w₀ = 1)
    {w : ℝ → DigraphEdge D → ℝ} (hw : IsNormRicciFlowSolutionOn D β d T w₀ w) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, graphVolume D (w t) = 1 := by
  refine eq_const_of_volume_ode D β d hD hloop hβ hT hw.pos
    (HasDerivWithinAt.continuousOn hw.deriv) 1 1 (by rw [hw.init, hw₀_sum]) fun t ht ↦ ?_
  have hd := (hasDerivWithinAt_graphVolume_of_ricciFlowField D β d
    (hw.deriv t (Ico_subset_Icc_self ht))).sub_const 1
  rw [one_mul]; exact hasDerivWithinAt_Ici_of_Icc ht hd

/-- Conservation of total edge volume `graphVolume D (w t) = 1` along any global solution on
`[0, +∞)` to the unit-normalized continuous Ricci flow. -/
theorem graphVolume_eq_one_of_isNormRicciFlowSolution (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) [IsDirectedMetric d]
    {w₀ : DigraphEdge D → ℝ} (hw₀_sum : graphVolume D w₀ = 1)
    {w : ℝ → DigraphEdge D → ℝ} (hw : IsNormRicciFlowSolution D β d w₀ w) :
    ∀ t ∈ Set.Ici (0 : ℝ), graphVolume D (w t) = 1 :=
  fun t ht ↦ graphVolume_eq_one_of_isNormRicciFlowSolutionOn D β d hD hloop hβ ht hw₀_sum
    hw.on t ⟨ht, le_rfl⟩

/-- Conservation of total edge volume `graphVolume D (w t) = σ` (`σ ≠ 0`) along any global
solution on `[0, +∞)` to the `σ`-normalized continuous Ricci flow. -/
theorem graphVolume_eq_sigma_of_isSigmaRicciFlowSolution (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) [IsDirectedMetric d]
    {σ : ℝ} (hσ : σ ≠ 0) {w₀ : DigraphEdge D → ℝ} (hw₀_sum : graphVolume D w₀ = σ)
    {w : ℝ → DigraphEdge D → ℝ} (hw : IsSigmaRicciFlowSolution D β d σ w₀ w) :
    ∀ t ∈ Set.Ici (0 : ℝ), graphVolume D (w t) = σ := fun t ht ↦ by
  have hw_on : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt w (sigmaRicciFlowField D β d σ (w τ)) (Set.Icc 0 t) τ :=
    fun τ hτ ↦ (hw.deriv τ hτ.1).mono Icc_subset_Ici_self
  refine eq_const_of_volume_ode D β d hD hloop hβ ht (fun τ hτ ↦ hw.pos τ hτ.1)
    (HasDerivWithinAt.continuousOn hw_on) σ σ⁻¹ (by rw [hw.init, hw₀_sum]) (fun τ hτ ↦ ?_)
    t ⟨ht, le_rfl⟩
  convert hasDerivWithinAt_Ici_of_Icc hτ
    ((hasDerivWithinAt_graphVolume_of_sigmaRicciFlowField D β d hσ
      (hw_on τ (Ico_subset_Icc_self hτ))).sub_const σ) using 2
  ring

/-- Vanishing time-derivative of `graphVolume D (w τ)` along a global unit-normalized Ricci flow
solution. -/
theorem hasDerivWithinAt_graphVolume_zero (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) (d : V → V → ℝ) [IsDirectedMetric d]
    {w₀ : DigraphEdge D → ℝ} (hw₀_sum : graphVolume D w₀ = 1)
    {w : ℝ → DigraphEdge D → ℝ} (hw : IsNormRicciFlowSolution D β d w₀ w)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ graphVolume D (w τ)) 0 (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_graphVolume_of_ricciFlowField D β d (hw.deriv t ht)
  rwa [graphVolume_eq_one_of_isNormRicciFlowSolution D β d hD hloop hβ hw₀_sum hw t ht,
    sub_self, zero_mul] at hd

/-- Vanishing time-derivative of `graphVolume D (w τ)` along a finite-time unit-normalized Ricci
flow solution on `[0, T]`. -/
theorem hasDerivWithinAt_graphVolume_zero_on (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) (d : V → V → ℝ) [IsDirectedMetric d]
    {T : ℝ} (hT : 0 ≤ T) {w₀ : DigraphEdge D → ℝ} (hw₀_sum : graphVolume D w₀ = 1)
    {w : ℝ → DigraphEdge D → ℝ} (hw : IsNormRicciFlowSolutionOn D β d T w₀ w)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun τ ↦ graphVolume D (w τ)) 0 (Set.Icc 0 T) t := by
  have hd := hasDerivWithinAt_graphVolume_of_ricciFlowField D β d (hw.deriv t ht)
  rwa [graphVolume_eq_one_of_isNormRicciFlowSolutionOn D β d hD hloop hβ hT hw₀_sum hw t ht,
    sub_self, zero_mul] at hd

/-- **Scaling correspondence (`σ`-volume flow from unnormalized flow)**: if `wTilde` solves the
unnormalized continuous Ricci flow on a nontrivial strongly connected digraph and `σ > 0`, then
`w t e := (σ / graphVolume D (wTilde t)) * wTilde t e` solves the `σ`-normalized continuous Ricci
flow with initial condition `(σ / graphVolume D wTilde₀) • wTilde₀`, preserves all edge
curvatures pointwise, and maintains constant graph volume `σ` for all `t ≥ 0`. -/
theorem sigmaRicciFlow_of_unnormRicciFlow [Nontrivial V] (hD : D.IsStronglyConnected)
    (β : V → ℝ) (d : V → V → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {wTilde₀ : DigraphEdge D → ℝ} {wTilde : ℝ → DigraphEdge D → ℝ}
    (hwTilde : IsUnnormRicciFlowSolution D β d wTilde₀ wTilde) :
    let w : ℝ → DigraphEdge D → ℝ := fun t e ↦ (σ / graphVolume D (wTilde t)) * wTilde t e
    IsSigmaRicciFlowSolution D β d σ ((σ / graphVolume D wTilde₀) • wTilde₀) w ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ e : DigraphEdge D,
        edgeCurvature D β d (w t) e = edgeCurvature D β d (wTilde t) e) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), graphVolume D (w t) = σ) := by
  intro w
  have hvol_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < graphVolume D (wTilde t) :=
    fun t ht ↦ graphVolume_pos D hD (hwTilde.pos t ht)
  have hcurv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ e : DigraphEdge D,
      edgeCurvature D β d (w t) e = edgeCurvature D β d (wTilde t) e :=
    fun t ht e ↦ edgeCurvature_smul D β d (wTilde t) (div_pos hσ (hvol_pos t ht)).ne' e
  refine ⟨⟨fun t ht e ↦ mul_pos (div_pos hσ (hvol_pos t ht)) (hwTilde.pos t ht e),
    by ext e; simp only [w, hwTilde.init, Pi.smul_apply, smul_eq_mul], fun t ht ↦ ?_⟩,
    hcurv, fun t ht ↦ by rw [graphVolume_smul, div_mul_cancel₀ _ (hvol_pos t ht).ne']⟩
  rw [hasDerivWithinAt_pi]; intro e
  have hV_ne : graphVolume D (wTilde t) ≠ 0 := (hvol_pos t ht).ne'
  have hV_deriv : HasDerivWithinAt (fun τ ↦ graphVolume D (wTilde τ))
      (-avgCurvature D β d (wTilde t)) (Set.Ici 0) t := by
    have hsum : HasDerivWithinAt (fun τ ↦ ∑ h : DigraphEdge D, wTilde τ h)
        (∑ h : DigraphEdge D, unnormRicciFlowField D β d (wTilde t) h) (Set.Ici 0) t :=
      HasDerivWithinAt.fun_sum fun h _ ↦ (hasDerivWithinAt_pi.1 (hwTilde.deriv t ht)) h
    have hval : ∑ h : DigraphEdge D, unnormRicciFlowField D β d (wTilde t) h =
        -avgCurvature D β d (wTilde t) := by
      simp_rw [unnormRicciFlowField_def, neg_mul]; rw [Finset.sum_neg_distrib, ← avgCurvature_def]
    simpa only [graphVolume_def, hval] using hsum
  have hquot := (((hasDerivWithinAt_pi.1 (hwTilde.deriv t ht)) e).const_mul σ).div hV_deriv hV_ne
  have havg : avgCurvature D β d (w t) =
      (σ / graphVolume D (wTilde t)) * avgCurvature D β d (wTilde t) := by
    rw [avgCurvature_def, avgCurvature_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [hcurv t ht h]; simp only [w]; ring
  have hrhs : ((σ * unnormRicciFlowField D β d (wTilde t) e) * graphVolume D (wTilde t) -
      (σ * wTilde t e) * (-avgCurvature D β d (wTilde t))) / (graphVolume D (wTilde t)) ^ 2 =
      sigmaRicciFlowField D β d σ (w t) e := by
    rw [sigmaRicciFlowField_def, unnormRicciFlowField_def, hcurv t ht e, havg]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hw_e : w t e = (σ / graphVolume D (wTilde t)) * wTilde t e := rfl
    rw [hw_e]
    generalize edgeCurvature D β d (wTilde t) e = κ
    generalize avgCurvature D β d (wTilde t) = A
    generalize graphVolume D (wTilde t) = V at hV_ne ⊢
    field_simp; ring
  rw [hrhs] at hquot
  exact hquot.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by simp only [Pi.div_apply, w]; ring)
    (by simp only [Pi.div_apply, w]; ring)

/-- **Scaling correspondence (unit-normalized flow from unnormalized flow)**: if `wTilde` solves
the unnormalized continuous Ricci flow on a nontrivial strongly connected digraph, then
`w t e := (1 / graphVolume D (wTilde t)) * wTilde t e` solves the unit-normalized continuous Ricci
flow with initial condition `(1 / graphVolume D wTilde₀) • wTilde₀`, preserves all edge
curvatures pointwise, and maintains constant graph volume `1` for all `t ≥ 0`. -/
theorem normRicciFlow_of_unnormRicciFlow [Nontrivial V] (hD : D.IsStronglyConnected)
    (β : V → ℝ) (d : V → V → ℝ)
    {wTilde₀ : DigraphEdge D → ℝ} {wTilde : ℝ → DigraphEdge D → ℝ}
    (hwTilde : IsUnnormRicciFlowSolution D β d wTilde₀ wTilde) :
    let w : ℝ → DigraphEdge D → ℝ := fun t e ↦ (1 / graphVolume D (wTilde t)) * wTilde t e
    IsNormRicciFlowSolution D β d ((1 / graphVolume D wTilde₀) • wTilde₀) w ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ e : DigraphEdge D,
        edgeCurvature D β d (w t) e = edgeCurvature D β d (wTilde t) e) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), graphVolume D (w t) = 1) := by
  obtain ⟨hsol, hcurv, hvol⟩ :=
    sigmaRicciFlow_of_unnormRicciFlow D hD β d zero_lt_one hwTilde
  exact ⟨(isNormRicciFlowSolution_iff_isSigmaRicciFlowSolution_one D β d _ _).2 hsol,
    hcurv, hvol⟩

end RicciFlowODEs

/-! ### 2. Global Existence, Uniqueness, and Exponential Weight Bounds on `[0, +∞)` -/

section GlobalExistenceAndUniqueness

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
  · rw [max_eq_right hca, max_eq_right hcb]
  · rw [max_eq_right hca, max_eq_left hbc, abs_of_nonneg (sub_nonneg.2 hca)]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · rw [max_eq_left hac, max_eq_right hcb, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hcb),
      abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self (b - a))
  · rw [max_eq_left hac, max_eq_left hbc, sub_self, abs_zero]; exact abs_nonneg _

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · rw [min_eq_right hac, min_eq_right hbc]
  · rw [min_eq_right hac, min_eq_left hcb, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hac),
      abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self (b - a))
  · rw [min_eq_left hca, min_eq_right hbc, abs_of_nonneg (sub_nonneg.2 hbc)]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · rw [min_eq_left hca, min_eq_left hcb, sub_self, abs_zero]; exact abs_nonneg _

private def clampWeights {V : Type*} (D : Digraph V) (δ M : ℝ)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : ℝ := max δ (min M (w e))

private lemma clampWeights_ge {V : Type*} (D : Digraph V) (δ M : ℝ)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : δ ≤ clampWeights D δ M w e :=
  le_max_left δ (min M (w e))

private lemma clampWeights_le {V : Type*} (D : Digraph V) {δ M : ℝ} (hδM : δ ≤ M)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : clampWeights D δ M w e ≤ M :=
  max_le hδM (min_le_left M (w e))

private lemma clampWeights_eq_self {V : Type*} (D : Digraph V) {δ M : ℝ}
    {w : DigraphEdge D → ℝ} (hw : ∀ e, δ ≤ w e ∧ w e ≤ M) : clampWeights D δ M w = w :=
  funext fun e ↦ by rw [clampWeights, min_eq_right (hw e).2, max_eq_right (hw e).1]

private lemma norm_clampWeights_sub_le {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (δ M : ℝ) (w w' : DigraphEdge D → ℝ) :
    ‖clampWeights D δ M w - clampWeights D δ M w'‖ ≤ ‖w - w'‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (w - w'))).2 fun e ↦ by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact ((abs_max_sub_max_le δ (min M (w e)) (min M (w' e))).trans
      (abs_min_sub_min_le M (w e) (w' e))).trans
      (Real.norm_eq_abs (w e - w' e) ▸ norm_le_pi_norm (w - w') e)

private noncomputable def ratioRicciFlowField {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (β : V → ℝ) (d : V → V → ℝ)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : ℝ :=
  (-edgeCurvature D β d w e + avgCurvature D β d w / graphVolume D w) * w e

private noncomputable def clampedRicciFlowField {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (β : V → ℝ) (d : V → V → ℝ) (δ M : ℝ)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : ℝ :=
  ratioRicciFlowField D β d (clampWeights D δ M w) e

private lemma ratioRicciFlowField_eq_ricciFlowField {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (β : V → ℝ) (d : V → V → ℝ)
    {w : DigraphEdge D → ℝ} (hvol : graphVolume D w = 1) :
    ratioRicciFlowField D β d w = ricciFlowField D β d w := by
  ext e; simp only [ratioRicciFlowField, hvol, div_one, ricciFlowField_def]; ring

private lemma abs_avgCurvature_div_graphVolume_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) [DecidableRel D.Adj] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] (K : ℝ)
    (hK : ∀ e : DigraphEdge D, 2 * directedDiam d / d e.1.1 e.1.2 ≤ K)
    {u : DigraphEdge D → ℝ} (hu : ∀ e, 0 < u e) :
    |avgCurvature D β d u / graphVolume D u| ≤ K := by
  have hvol_pos : 0 < graphVolume D u := graphVolume_pos D hD hu
  rw [abs_div, abs_of_pos hvol_pos, div_le_iff₀ hvol_pos, avgCurvature_def, graphVolume_def,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [abs_mul, abs_of_pos (hu e)]
  exact mul_le_mul_of_nonneg_right
    ((abs_edgeCurvature_le D hD hloop β hβ d hu e).trans (hK e)) (hu e).le

private lemma norm_clampedRicciFlowField_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) [DecidableRel D.Adj] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] (K : ℝ) (hK_nonneg : 0 ≤ K)
    (hK : ∀ e : DigraphEdge D, 2 * directedDiam d / d e.1.1 e.1.2 ≤ K)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) (w : DigraphEdge D → ℝ) :
    ‖clampedRicciFlowField D β d δ M w‖ ≤ 2 * K * M := by
  have hM_nonneg : 0 ≤ M := hδ.le.trans hδM
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e ↦ ?_
  rw [Real.norm_eq_abs, clampedRicciFlowField, ratioRicciFlowField]
  set u := clampWeights D δ M w
  have hu_pos : ∀ h, 0 < u h := fun h ↦ lt_of_lt_of_le hδ (clampWeights_ge D δ M w h)
  rw [abs_mul, abs_of_nonneg (hu_pos e).le]
  calc |-edgeCurvature D β d u e + avgCurvature D β d u / graphVolume D u| * u e
      ≤ (|-edgeCurvature D β d u e| + |avgCurvature D β d u / graphVolume D u|) * u e :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (hu_pos e).le
    _ ≤ (K + K) * M := by
        rw [abs_neg]
        exact mul_le_mul (add_le_add
            ((abs_edgeCurvature_le D hD hloop β hβ d hu_pos e).trans (hK e))
            (abs_avgCurvature_div_graphVolume_le D hD hloop β hβ d K hK hu_pos))
          (clampWeights_le D hδM w e) (hu_pos e).le (by positivity)
    _ = 2 * K * M := by ring

private lemma lipschitzOnWith_ratioRicciFlowField {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) [DecidableRel D.Adj] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] (K : ℝ) (hK_nonneg : 0 ≤ K)
    (hK : ∀ e : DigraphEdge D, 2 * directedDiam d / d e.1.1 e.1.2 ≤ K)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ L : ℝ≥0, LipschitzOnWith L (ratioRicciFlowField D β d)
      { u : DigraphEdge D → ℝ | ∀ e, δ ≤ u e ∧ u e ≤ M } := by
  obtain ⟨e₀⟩ := nonempty_digraphEdge_of_isStronglyConnected D hD
  have hM_nonneg : 0 ≤ M := hδ.le.trans hδM
  let L_val : ℝ := 2 * K + 4 * K * M / δ + 2 * K * M ^ 2 / δ ^ 2
  have hL_nonneg : 0 ≤ L_val := by positivity
  let L_nn : ℝ≥0 := ⟨L_val, hL_nonneg⟩
  refine ⟨L_nn, LipschitzOnWith.of_dist_le_mul fun u hu u' hu' ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg L_nn.coe_nonneg (norm_nonneg (u - u')))).2
    fun e ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hu_pos : ∀ h, 0 < u h := fun h ↦ lt_of_lt_of_le hδ (hu h).1
  have hu'_pos : ∀ h, 0 < u' h := fun h ↦ lt_of_lt_of_le hδ (hu' h).1
  have hu_diff : ∀ h, |u h - u' h| ≤ ‖u - u'‖ :=
    fun h ↦ Real.norm_eq_abs (u h - u' h) ▸ norm_le_pi_norm (u - u') h
  have hk_lip : ∀ h,
      |edgeCurvature D β d u h - edgeCurvature D β d u' h| ≤ (2 * K / δ) * ‖u - u'‖ := fun h ↦ by
    have h1 := abs_edgeCurvature_sub_le D hD hloop β hβ d hδ
      (fun a ↦ (hu a).1) (fun a ↦ (hu' a).1) hu_diff h
    have h2 : 4 * directedDiam d / (δ * d h.1.1 h.1.2) ≤ 2 * K / δ := by
      rw [show 4 * directedDiam d / (δ * d h.1.1 h.1.2) =
          (2 / δ) * (2 * directedDiam d / d h.1.1 h.1.2) by ring,
        show 2 * K / δ = (2 / δ) * K by ring]
      exact mul_le_mul_of_nonneg_left (hK h) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hprod_lip : ∀ h,
      |edgeCurvature D β d u h * u h - edgeCurvature D β d u' h * u' h| ≤
        (K + 2 * K * M / δ) * ‖u - u'‖ := fun h ↦ by
    rw [show edgeCurvature D β d u h * u h - edgeCurvature D β d u' h * u' h =
        edgeCurvature D β d u h * (u h - u' h) +
          (edgeCurvature D β d u h - edgeCurvature D β d u' h) * u' h by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos (hu'_pos h)]
    exact (add_le_add
      (mul_le_mul ((abs_edgeCurvature_le D hD hloop β hβ d hu_pos h).trans (hK h))
        (hu_diff h) (abs_nonneg _) hK_nonneg)
      (mul_le_mul (hk_lip h) (hu' h).2 (hu'_pos h).le (by positivity))).trans_eq (by ring)
  let m : ℝ := (Fintype.card (DigraphEdge D) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨e₀⟩)
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hV_ge : m * δ ≤ graphVolume D u := by
    rw [graphVolume_def, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun h _ ↦ (hu h).1
  have hV_pos : 0 < graphVolume D u := lt_of_lt_of_le (mul_pos hm_pos hδ) hV_ge
  have hV_ne : graphVolume D u ≠ 0 := hV_pos.ne'
  have hV_diff : |graphVolume D u - graphVolume D u'| ≤ m * ‖u - u'‖ := by
    rw [graphVolume_def, graphVolume_def, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun h _ ↦ hu_diff h).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have hA_diff : |avgCurvature D β d u - avgCurvature D β d u'| ≤
      m * (K + 2 * K * M / δ) * ‖u - u'‖ := by
    rw [avgCurvature_def, avgCurvature_def, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun h _ ↦ hprod_lip h).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [m]; ring))
  have hq'_bound := abs_avgCurvature_div_graphVolume_le D hD hloop β hβ d K hK hu'_pos
  have hq_bound := abs_avgCurvature_div_graphVolume_le D hD hloop β hβ d K hK hu_pos
  have hV'_ne : graphVolume D u' ≠ 0 := (graphVolume_pos D hD hu'_pos).ne'
  have hq_diff : |avgCurvature D β d u / graphVolume D u -
      avgCurvature D β d u' / graphVolume D u'| ≤
      (2 * K / δ + 2 * K * M / δ ^ 2) * ‖u - u'‖ := by
    rw [show avgCurvature D β d u / graphVolume D u - avgCurvature D β d u' / graphVolume D u' =
        (avgCurvature D β d u - avgCurvature D β d u') / graphVolume D u +
          (avgCurvature D β d u' / graphVolume D u') *
            ((graphVolume D u' - graphVolume D u) / graphVolume D u) by field_simp; ring]
    have ht1 : |(avgCurvature D β d u - avgCurvature D β d u') / graphVolume D u| ≤
        (K / δ + 2 * K * M / δ ^ 2) * ‖u - u'‖ := by
      rw [abs_div, abs_of_pos hV_pos]
      exact (div_le_div₀ (by positivity) hA_diff (mul_pos hm_pos hδ) hV_ge).trans_eq
        (by field_simp)
    have ht2 : |(avgCurvature D β d u' / graphVolume D u') *
        ((graphVolume D u' - graphVolume D u) / graphVolume D u)| ≤ (K / δ) * ‖u - u'‖ := by
      calc |(avgCurvature D β d u' / graphVolume D u') *
              ((graphVolume D u' - graphVolume D u) / graphVolume D u)|
          ≤ K * ((m * ‖u - u'‖) / (m * δ)) := by
            rw [abs_mul]; refine mul_le_mul hq'_bound ?_ (abs_nonneg _) hK_nonneg
            rw [abs_div, abs_of_pos hV_pos, abs_sub_comm]
            exact div_le_div₀ (by positivity) hV_diff (mul_pos hm_pos hδ) hV_ge
        _ = (K / δ) * ‖u - u'‖ := by field_simp
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hterm2 : |(avgCurvature D β d u / graphVolume D u) * u e -
      (avgCurvature D β d u' / graphVolume D u') * u' e| ≤
      (K + 2 * K * M / δ + 2 * K * M ^ 2 / δ ^ 2) * ‖u - u'‖ := by
    rw [show (avgCurvature D β d u / graphVolume D u) * u e -
        (avgCurvature D β d u' / graphVolume D u') * u' e =
        (avgCurvature D β d u / graphVolume D u) * (u e - u' e) +
          (avgCurvature D β d u / graphVolume D u -
            avgCurvature D β d u' / graphVolume D u') * u' e by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos (hu'_pos e)]
    exact (add_le_add (mul_le_mul hq_bound (hu_diff e) (abs_nonneg _) hK_nonneg)
      (mul_le_mul hq_diff (hu' e).2 (hu'_pos e).le (by positivity))).trans_eq (by ring)
  dsimp only [ratioRicciFlowField]
  rw [show (-edgeCurvature D β d u e + avgCurvature D β d u / graphVolume D u) * u e -
      (-edgeCurvature D β d u' e + avgCurvature D β d u' / graphVolume D u') * u' e =
      -(edgeCurvature D β d u e * u e - edgeCurvature D β d u' e * u' e) +
        ((avgCurvature D β d u / graphVolume D u) * u e -
          (avgCurvature D β d u' / graphVolume D u') * u' e) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_neg]
  exact (add_le_add (hprod_lip e) hterm2).trans_eq
    (by change _ = L_val * ‖u - u'‖; simp only [L_val]; ring)

private lemma lipschitzWith_clampedRicciFlowField {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) [DecidableRel D.Adj] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] (K : ℝ) (hK_nonneg : 0 ≤ K)
    (hK : ∀ e : DigraphEdge D, 2 * directedDiam d / d e.1.1 e.1.2 ≤ K)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ L : ℝ≥0, LipschitzWith L (clampedRicciFlowField D β d δ M) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_ratioRicciFlowField D hD hloop β hβ d K hK_nonneg hK hδ hδM
  refine ⟨L, LipschitzWith.of_dist_le_mul fun w w' ↦
    (hL.dist_le_mul _ (fun e ↦ ⟨clampWeights_ge D δ M w e, clampWeights_le D hδM w e⟩)
      _ (fun e ↦ ⟨clampWeights_ge D δ M w' e, clampWeights_le D hδM w' e⟩)).trans
      (mul_le_mul_of_nonneg_left
        (by rw [dist_eq_norm, dist_eq_norm]; exact norm_clampWeights_sub_le D δ M w w')
        L.coe_nonneg)⟩

private lemma exp_bounds_of_hasDerivWithinAt_mul {t₁ K : ℝ} (ht₁ : 0 < t₁)
    {u c : ℝ → ℝ} (hu_cont : ContinuousOn u (Set.Icc 0 t₁))
    (hu_pos : ∀ s ∈ Set.Icc (0 : ℝ) t₁, 0 < u s)
    (hc_bound : ∀ s ∈ Set.Icc (0 : ℝ) t₁, |c s| ≤ 2 * K)
    (hu_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t₁,
      HasDerivWithinAt u (c s * u s) (Set.Icc 0 t₁) s) :
    Real.exp (-2 * K * t₁) * u 0 ≤ u t₁ ∧ u t₁ ≤ Real.exp (2 * K * t₁) * u 0 := by
  have hg_d : ∀ (a s : ℝ), s ∈ interior (Set.Icc (0 : ℝ) t₁) →
      HasDerivWithinAt (fun τ : ℝ ↦ Real.exp (a * τ) * u τ)
        (Real.exp (a * s) * u s * (a + c s)) (interior (Set.Icc 0 t₁)) s := fun a s hs ↦ by
    have hexp : HasDerivWithinAt (fun τ : ℝ ↦ Real.exp (a * τ))
        (a * Real.exp (a * s)) (Set.Icc 0 t₁) s := by
      simpa [mul_comm] using ((hasDerivWithinAt_id s (Set.Icc 0 t₁)).const_mul a).exp
    have hm := (hexp.mul (hu_deriv s (interior_subset hs))).mono interior_subset
    rwa [show (a * Real.exp (a * s)) * u s + Real.exp (a * s) * (c s * u s) =
      Real.exp (a * s) * u s * (a + c s) by ring] at hm
  have hg_cont : ∀ a : ℝ, ContinuousOn (fun s ↦ Real.exp (a * s) * u s) (Set.Icc 0 t₁) :=
    fun a ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hu_cont
  have h0_le := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₁) (hg_cont (2 * K))
    (hg_d (2 * K))
    (fun s hs ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (hu_pos s (interior_subset hs)).le)
      (by linarith [(abs_le.1 (hc_bound s (interior_subset hs))).1]))
    (left_mem_Icc.2 ht₁.le) (right_mem_Icc.2 ht₁.le) ht₁.le
  have ht_le := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁) (hg_cont (-2 * K))
    (fun s hs ↦ by simpa [sub_eq_add_neg, add_comm] using hg_d (-2 * K) s hs)
    (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_pos _).le (hu_pos s (interior_subset hs)).le)
      (by linarith [(abs_le.1 (hc_bound s (interior_subset hs))).2]))
    (left_mem_Icc.2 ht₁.le) (right_mem_Icc.2 ht₁.le) ht₁.le
  dsimp only at h0_le ht_le; rw [mul_zero, Real.exp_zero, one_mul] at h0_le ht_le
  exact ⟨(mul_le_mul_of_nonneg_left h0_le (Real.exp_pos _).le).trans_eq
      (by rw [← mul_assoc, ← Real.exp_add, show -2 * K * t₁ + 2 * K * t₁ = 0 by ring,
        Real.exp_zero, one_mul]),
    (by rw [← mul_assoc, ← Real.exp_add, show 2 * K * t₁ + -2 * K * t₁ = 0 by ring,
      Real.exp_zero, one_mul] :
      u t₁ = Real.exp (2 * K * t₁) * (Real.exp (-2 * K * t₁) * u t₁)).trans_le
      (mul_le_mul_of_nonneg_left ht_le (Real.exp_pos _).le)⟩

private lemma le_curvatureLipBound {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hloop : D.IsLoopless) (d : V → V → ℝ) [IsDirectedMetric d] (e : DigraphEdge D) :
    2 * directedDiam d / d e.1.1 e.1.2 ≤ curvatureLipBound D d := by
  have hne : (Finset.univ : Finset (DigraphEdge D)).Nonempty := ⟨e, Finset.mem_univ e⟩
  rw [curvatureLipBound_eq_of_nonempty D d hne]
  have hinf_pos : 0 < Finset.univ.inf' hne (fun a : DigraphEdge D ↦ d a.1.1 a.1.2) :=
    (Finset.lt_inf'_iff hne).2 fun a _ ↦
      IsDirectedMetric.pos_of_ne (DigraphEdge.ne_of_isLoopless hloop a)
  exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two (directedDiam_nonneg d)) hinf_pos
    (Finset.inf'_le (fun a : DigraphEdge D ↦ d a.1.1 a.1.2) (Finset.mem_univ e))

/-- **Uniform exponential edge-weight bounds along `σ`-normalized continuous Ricci flow**:
for any nontrivial finite strongly connected loopless digraph `D`, balancing factor
`β : V → [0, 1]`, directed metric `d`, target volume `σ > 0`, initial edge weights `w₀` with
`graphVolume D w₀ = σ`, and global solution `w` on `[0, +∞)`, every edge weight satisfies
`w₀ e * exp(-2 K t) ≤ w t e ≤ w₀ e * exp(2 K t)` for all `t ≥ 0`, where
`K = curvatureLipBound D d`. -/
theorem sigmaRicciFlow_exp_bounds {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d]
    {σ : ℝ} (hσ : 0 < σ)
    {w₀ : DigraphEdge D → ℝ} (hw₀_sum : graphVolume D w₀ = σ)
    {w : ℝ → DigraphEdge D → ℝ} (hw : IsSigmaRicciFlowSolution D β d σ w₀ w)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (e : DigraphEdge D) :
    w₀ e * Real.exp (-2 * curvatureLipBound D d * t) ≤ w t e ∧
      w t e ≤ w₀ e * Real.exp (2 * curvatureLipBound D d * t) := by
  rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht_pos
  · simp [hw.init]
  · let K := curvatureLipBound D d
    have hw_on : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt w (sigmaRicciFlowField D β d σ (w s)) (Set.Icc 0 t) s :=
      fun s hs ↦ (hw.deriv s hs.1).mono Icc_subset_Ici_self
    have hu_cont : ContinuousOn (fun s ↦ w s e) (Set.Icc 0 t) :=
      (continuous_apply e).comp_continuousOn (HasDerivWithinAt.continuousOn hw_on)
    let c : ℝ → ℝ := fun s ↦
      -edgeCurvature D β d (w s) e + sigmaAvgCurvature D β d σ (w s)
    have hc_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, |c s| ≤ 2 * K := fun s hs ↦ by
      have hvol_s : graphVolume D (w s) = σ :=
        graphVolume_eq_sigma_of_isSigmaRicciFlowSolution D β d hD hloop hβ hσ.ne'
          hw₀_sum hw s hs.1
      have hsigma_eq : sigmaAvgCurvature D β d σ (w s) =
          avgCurvature D β d (w s) / graphVolume D (w s) := by
        rw [sigmaAvgCurvature_def, hvol_s, one_div_mul_eq_div]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, hsigma_eq]
      exact (add_le_add
        (abs_edgeCurvature_le_curvatureLipBound D hD hloop β hβ d (hw.pos s hs.1) e)
        (abs_avgCurvature_div_graphVolume_le D hD hloop β hβ d K
          (le_curvatureLipBound D hloop d) (hw.pos s hs.1))).trans_eq (by ring)
    obtain ⟨hlow, hup⟩ := exp_bounds_of_hasDerivWithinAt_mul ht_pos hu_cont
      (fun s hs ↦ hw.pos s hs.1 e) hc_bound fun s hs ↦ by
        have hd := (hasDerivWithinAt_pi.1 (hw_on s hs)) e
        rwa [sigmaRicciFlowField_eq_mul_sigmaAvgCurvature, mul_comm] at hd
    rw [hw.init] at hlow hup
    exact ⟨by simpa only [K, mul_comm] using hlow, by simpa only [K, mul_comm] using hup⟩

/-- **Uniform exponential edge-weight bounds along unit-normalized continuous Ricci flow**:
for any nontrivial finite strongly connected loopless digraph `D`, balancing factor
`β : V → [0, 1]`, directed metric `d`, initial edge weights `w₀` with `graphVolume D w₀ = 1`,
and global solution `w` on `[0, +∞)`, every edge weight satisfies
`w₀ e * exp(-2 K t) ≤ w t e ≤ w₀ e * exp(2 K t)` for all `t ≥ 0`, where
`K = curvatureLipBound D d`. -/
theorem normRicciFlow_exp_bounds {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d]
    {w₀ : DigraphEdge D → ℝ} (hw₀_sum : graphVolume D w₀ = 1)
    {w : ℝ → DigraphEdge D → ℝ} (hw : IsNormRicciFlowSolution D β d w₀ w)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (e : DigraphEdge D) :
    w₀ e * Real.exp (-2 * curvatureLipBound D d * t) ≤ w t e ∧
      w t e ≤ w₀ e * Real.exp (2 * curvatureLipBound D d * t) :=
  sigmaRicciFlow_exp_bounds D hD hloop β hβ d zero_lt_one hw₀_sum
    ((isNormRicciFlowSolution_iff_isSigmaRicciFlowSolution_one D β d w₀ w).1 hw) ht e

private lemma exists_normRicciFlowSolutionOn {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d]
    (w₀ : DigraphEdge D → ℝ) (hw₀_pos : ∀ e, 0 < w₀ e) (hw₀_sum : ∑ e, w₀ e = 1)
    {T : ℝ} (hT : 0 < T) :
    ∃ w : ℝ → DigraphEdge D → ℝ, IsNormRicciFlowSolutionOn D β d T w₀ w := by
  obtain ⟨e₀⟩ := nonempty_digraphEdge_of_isStronglyConnected D hD
  have hne : (Finset.univ : Finset (DigraphEdge D)).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
  let K : ℝ := maxCurvBound D d hne
  have hK := le_maxCurvBound D d hne
  have hK_nonneg := maxCurvBound_nonneg D d hloop hne
  let δ₀ : ℝ := Finset.univ.inf' hne w₀
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).2 fun e _ ↦ hw₀_pos e
  have hδ₀_le : ∀ e, δ₀ ≤ w₀ e := fun e ↦ Finset.inf'_le w₀ (Finset.mem_univ e)
  have hw₀_le_one : ∀ e, w₀ e ≤ 1 := fun e ↦
    hw₀_sum ▸ Finset.single_le_sum (fun h _ ↦ (hw₀_pos h).le) (Finset.mem_univ e)
  let δ_T : ℝ := (1 / 2) * δ₀ * Real.exp (-2 * K * T)
  let M_T : ℝ := 2 * Real.exp (2 * K * T)
  have hδ_T_pos : 0 < δ_T := by positivity
  have hδ_T_lt_δ₀ : δ_T < δ₀ :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by nlinarith))
      (by positivity)).trans_lt (by linarith)
  have hone_lt_M_T : 1 < M_T := by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * K * T)]
  have hδ_T_le_M_T : δ_T ≤ M_T :=
    (hδ_T_lt_δ₀.le.trans ((hδ₀_le e₀).trans (hw₀_le_one e₀))).trans hone_lt_M_T.le
  let F := clampedRicciFlowField D β d δ_T M_T
  obtain ⟨L_lip, hL_lip⟩ :=
    lipschitzWith_clampedRicciFlowField D hD hloop β hβ d K hK_nonneg hK hδ_T_pos hδ_T_le_M_T
  let B_val : ℝ := 2 * K * M_T
  have hPL : IsPicardLindelof (fun _ ↦ F) (tmin := 0) (tmax := T)
      ⟨0, left_mem_Icc.2 hT.le⟩ w₀ ⟨B_val * T + 1, by positivity⟩ 0 ⟨B_val, by positivity⟩
      L_lip :=
    IsPicardLindelof.of_time_independent
      (fun x _ ↦ norm_clampedRicciFlowField_le D hD hloop β hβ d K hK_nonneg hK
        hδ_T_pos hδ_T_le_M_T x) hL_lip.lipschitzOnWith
      (by change B_val * max (T - 0) (0 - 0) ≤ (B_val * T + 1) - (0 : ℝ≥0)
          rw [sub_zero, sub_zero, max_eq_left hT.le, NNReal.coe_zero, sub_zero]; linarith)
  obtain ⟨w_T, hw_T_init, hw_T_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change w_T 0 = w₀ at hw_T_init
  change ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt w_T (F (w_T t)) (Set.Icc 0 T) t at hw_T_deriv
  have hw_T_cont : ContinuousOn w_T (Set.Icc 0 T) := HasDerivWithinAt.continuousOn hw_T_deriv
  let S_exit : Set ℝ :=
    { t ∈ Set.Icc (0 : ℝ) T | ∃ e : DigraphEdge D, w_T t e ≤ δ_T ∨ M_T ≤ w_T t e }
  have hS_closed : IsClosed S_exit := by
    rw [show S_exit = ⋃ e ∈ (Finset.univ : Finset (DigraphEdge D)),
        ({ t ∈ Set.Icc (0 : ℝ) T | w_T t e ≤ δ_T } ∪
          { t ∈ Set.Icc (0 : ℝ) T | M_T ≤ w_T t e }) from by
      ext t; simp only [S_exit, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_union,
        exists_prop, true_and]
      exact ⟨fun ⟨ht, e, he⟩ ↦ ⟨e, he.imp (fun h ↦ ⟨ht, h⟩) (fun h ↦ ⟨ht, h⟩)⟩,
        fun ⟨e, he⟩ ↦ he.elim (fun ⟨ht, h⟩ ↦ ⟨ht, e, Or.inl h⟩)
          (fun ⟨ht, h⟩ ↦ ⟨ht, e, Or.inr h⟩)⟩]
    exact isClosed_biUnion_finset fun e _ ↦
      let hce := (continuous_apply e).comp_continuousOn hw_T_cont
      (hce.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
        (hce.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hS_empty : S_exit = ∅ := by
    by_contra hS_ne_empty
    obtain ⟨t₁, ht₁_in⟩ := Set.nonempty_iff_ne_empty.2 hS_ne_empty
    have hS_bdd : BddBelow S_exit := ⟨0, fun t ht ↦ ht.1.1⟩
    set t₁' := sInf S_exit
    obtain ⟨ht₁'_Icc, e₁, he₁⟩ := hS_closed.csInf_mem ⟨t₁, ht₁_in⟩ hS_bdd
    have ht₁'_ne_zero : t₁' ≠ 0 := fun ht₁'_zero ↦ by
      change w_T t₁' e₁ ≤ δ_T ∨ M_T ≤ w_T t₁' e₁ at he₁
      rw [ht₁'_zero, hw_T_init] at he₁
      exact he₁.elim (fun hle ↦ absurd (hδ_T_lt_δ₀.trans_le (hδ₀_le e₁)) (not_lt.2 hle))
        (fun hge ↦ absurd ((hw₀_le_one e₁).trans_lt hone_lt_M_T) (not_lt.2 hge))
    have ht₁'_pos : 0 < t₁' := lt_of_le_of_ne ht₁'_Icc.1 ht₁'_ne_zero.symm
    have hIco_bounds : ∀ s ∈ Set.Ico (0 : ℝ) t₁',
        ∀ e : DigraphEdge D, δ_T < w_T s e ∧ w_T s e < M_T := fun s hs e ↦ by
      by_contra hneg; rw [not_and_or, not_lt, not_lt] at hneg
      exact notMem_of_lt_csInf hs.2 hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁'_Icc.2⟩, e, hneg⟩
    have hIcc_bounds : ∀ s ∈ Set.Icc (0 : ℝ) t₁',
        ∀ e : DigraphEdge D, δ_T ≤ w_T s e ∧ w_T s e ≤ M_T := fun s hs e ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · have hne_bot : (𝓝[Set.Ico (0 : ℝ) t₁'] t₁').NeBot := mem_closure_iff_nhdsWithin_neBot.1
          (by rw [closure_Ico ht₁'_pos.ne]; exact right_mem_Icc.2 ht₁'_pos.le)
        have htend := ((continuous_apply e).comp_continuousOn hw_T_cont t₁' ht₁'_Icc).mono
          (fun τ (hτ : τ ∈ Set.Ico (0 : ℝ) t₁') ↦ ⟨hτ.1, hτ.2.le.trans ht₁'_Icc.2⟩)
        exact ⟨ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun τ hτ ↦
            (hIco_bounds τ hτ e).1.le), le_of_tendsto htend
            (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hIco_bounds τ hτ e).2.le)⟩
      · exact ⟨(hIco_bounds s ⟨hs.1, hs_lt⟩ e).1.le, (hIco_bounds s ⟨hs.1, hs_lt⟩ e).2.le⟩
    have hIcc_sub : Set.Icc (0 : ℝ) t₁' ⊆ Set.Icc (0 : ℝ) T := Icc_subset_Icc_right ht₁'_Icc.2
    let c_fun : ℝ → ℝ := fun s ↦
      -edgeCurvature D β d (w_T s) e₁ + avgCurvature D β d (w_T s) / graphVolume D (w_T s)
    have hc_bound : ∀ s ∈ Set.Icc (0 : ℝ) t₁', |c_fun s| ≤ 2 * K := fun s hs ↦ by
      have hs_pos : ∀ h, 0 < w_T s h := fun h ↦ lt_of_lt_of_le hδ_T_pos (hIcc_bounds s hs h).1
      refine (abs_add_le _ _).trans ?_; rw [abs_neg]
      exact (add_le_add ((abs_edgeCurvature_le D hD hloop β hβ d hs_pos e₁).trans (hK e₁))
        (abs_avgCurvature_div_graphVolume_le D hD hloop β hβ d K hK hs_pos)).trans_eq (by ring)
    obtain ⟨hlow_exp, hup_exp⟩ := exp_bounds_of_hasDerivWithinAt_mul ht₁'_pos
      (u := fun τ ↦ w_T τ e₁) ((continuous_apply e₁).comp_continuousOn (hw_T_cont.mono hIcc_sub))
      (fun s hs ↦ lt_of_lt_of_le hδ_T_pos (hIcc_bounds s hs e₁).1) hc_bound
      (fun s hs ↦ by
        have h1 := (hasDerivWithinAt_pi.1 (hw_T_deriv s (hIcc_sub hs)) e₁).mono hIcc_sub
        have hclamp := clampWeights_eq_self D (hIcc_bounds s hs)
        simpa only [F, clampedRicciFlowField, ratioRicciFlowField, hclamp, c_fun] using h1)
    change Real.exp (-2 * K * t₁') * w_T 0 e₁ ≤ w_T t₁' e₁ at hlow_exp
    change w_T t₁' e₁ ≤ Real.exp (2 * K * t₁') * w_T 0 e₁ at hup_exp
    rw [hw_T_init] at hlow_exp hup_exp
    have hlower : δ_T < w_T t₁' e₁ :=
      (by change (1 / 2) * δ₀ * Real.exp (-2 * K * T) < δ₀ * Real.exp (-2 * K * T)
          nlinarith [Real.exp_pos (-2 * K * T)] : δ_T < δ₀ * Real.exp (-2 * K * T)).trans_le
        ((mul_le_mul (hδ₀_le e₁)
          (Real.exp_le_exp.2 (by nlinarith [ht₁'_Icc.2] : -2 * K * T ≤ -2 * K * t₁'))
          (Real.exp_pos _).le (hw₀_pos e₁).le).trans (by rwa [mul_comm]))
    have hupper : w_T t₁' e₁ < M_T :=
      (hup_exp.trans (mul_le_mul
        (Real.exp_le_exp.2 (by nlinarith [ht₁'_Icc.2] : 2 * K * t₁' ≤ 2 * K * T))
        (hw₀_le_one e₁) (hw₀_pos e₁).le (Real.exp_pos _).le)).trans_lt
        (by linarith [Real.exp_pos (2 * K * T)])
    exact he₁.elim (fun hle ↦ absurd hlower (not_lt.2 hle))
      (fun hge ↦ absurd hupper (not_lt.2 hge))
  have hIcc_bounds : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ e : DigraphEdge D, δ_T ≤ w_T t e ∧ w_T t e ≤ M_T := fun t ht e ↦ by
    by_contra hneg; rw [not_and_or, not_le, not_le] at hneg
    exact (hS_empty ▸ Set.notMem_empty t) ⟨ht, e, hneg.imp le_of_lt le_of_lt⟩
  have hvol_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ graphVolume D (w_T τ)) 0 (Set.Icc 0 T) t := fun t ht ↦ by
    have hsum : HasDerivWithinAt (fun τ ↦ ∑ e : DigraphEdge D, w_T τ e)
        (∑ e : DigraphEdge D, F (w_T t) e) (Set.Icc 0 T) t :=
      HasDerivWithinAt.fun_sum fun e _ ↦ (hasDerivWithinAt_pi.1 (hw_T_deriv t ht)) e
    have hV_pos := graphVolume_pos D hD fun e ↦ lt_of_lt_of_le hδ_T_pos (hIcc_bounds t ht e).1
    have hsum_zero : ∑ e : DigraphEdge D, F (w_T t) e = 0 := by
      simp_rw [F, clampedRicciFlowField, ratioRicciFlowField,
        clampWeights_eq_self D (hIcc_bounds t ht), add_mul, neg_mul]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← avgCurvature_def,
        ← graphVolume_def, div_mul_cancel₀ _ hV_pos.ne', neg_add_cancel]
    simpa only [graphVolume_def, hsum_zero] using hsum
  have hvol_cont : ContinuousOn (fun τ ↦ graphVolume D (w_T τ)) (Set.Icc 0 T) := by
    simp_rw [graphVolume_def]
    exact continuousOn_finsetSum Finset.univ fun e _ ↦
      (continuous_apply e).comp_continuousOn hw_T_cont
  have hvol_one : ∀ t ∈ Set.Icc (0 : ℝ) T, graphVolume D (w_T t) = 1 := fun t ht ↦ by
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hvol_cont
      (fun τ hτ ↦ (hvol_deriv τ (interior_subset hτ)).mono interior_subset) (fun _ _ ↦ le_rfl)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hvol_cont
      (fun τ hτ ↦ (hvol_deriv τ (interior_subset hτ)).mono interior_subset) (fun _ _ ↦ le_rfl)
    have h0_val : graphVolume D (w_T 0) = 1 := by rw [hw_T_init, graphVolume_def, hw₀_sum]
    exact le_antisymm ((hanti (left_mem_Icc.2 hT.le) ht ht.1).trans_eq h0_val)
      (h0_val.symm.trans_le (hmono (left_mem_Icc.2 hT.le) ht ht.1))
  refine ⟨w_T, fun t ht e ↦ lt_of_lt_of_le hδ_T_pos (hIcc_bounds t ht e).1,
    hw_T_init, fun t ht ↦ ?_⟩
  have hFeq : F (w_T t) = ricciFlowField D β d (w_T t) := by
    change ratioRicciFlowField D β d (clampWeights D δ_T M_T (w_T t)) = ricciFlowField D β d (w_T t)
    rw [clampWeights_eq_self D (hIcc_bounds t ht),
      ratioRicciFlowField_eq_ricciFlowField D β d (hvol_one t ht)]
  exact hFeq ▸ hw_T_deriv t ht

private lemma min_weight_on_Icc {E : Type*} [Finite E] (hE : Nonempty E) {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → E → ℝ} (hw_pos : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ e : E, 0 < w t e)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ e : E, δ ≤ w t e := by
  let _ := Fintype.ofFinite E
  obtain ⟨e₀⟩ := hE
  choose δ_e hδ_pos hδ_le using fun e : E ↦
    let ⟨t_min, ht_min, hle⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hT⟩
      ((continuous_apply e).comp_continuousOn hw_cont)
    (⟨w t_min e, hw_pos t_min ht_min e, fun _ ht ↦ hle ht⟩ :
      ∃ δ_e > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, δ_e ≤ w t e)
  have hne : (Finset.univ : Finset E).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
  exact ⟨Finset.univ.inf' hne δ_e, (Finset.lt_inf'_iff hne).2 fun e _ ↦ hδ_pos e,
    fun t ht e ↦ (Finset.inf'_le δ_e (Finset.mem_univ e)).trans (hδ_le e t ht)⟩

private lemma eqOn_of_isNormRicciFlowSolutionOn {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {T : ℝ} (hT : 0 ≤ T)
    {w₀ : DigraphEdge D → ℝ} (hw₀_sum : graphVolume D w₀ = 1)
    {w₁ w₂ : ℝ → DigraphEdge D → ℝ}
    (hw₁ : IsNormRicciFlowSolutionOn D β d T w₀ w₁)
    (hw₂ : IsNormRicciFlowSolutionOn D β d T w₀ w₂) :
    Set.EqOn w₁ w₂ (Set.Icc 0 T) := by
  by_cases hcard : 0 < Fintype.card (DigraphEdge D)
  · have hne_e : Nonempty (DigraphEdge D) := Fintype.card_pos_iff.1 hcard
    have ⟨e₀⟩ := hne_e
    have hnt : Nontrivial V := ⟨⟨e₀.1.1, e₀.1.2, DigraphEdge.ne_of_isLoopless hloop e₀⟩⟩
    have hw₁_cont := HasDerivWithinAt.continuousOn hw₁.deriv
    have hw₂_cont := HasDerivWithinAt.continuousOn hw₂.deriv
    obtain ⟨δ₁, hδ₁, hw₁_ge⟩ := min_weight_on_Icc hne_e hT hw₁.pos hw₁_cont
    obtain ⟨δ₂, hδ₂, hw₂_ge⟩ := min_weight_on_Icc hne_e hT hw₂.pos hw₂_cont
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hw₁_vol := graphVolume_eq_one_of_isNormRicciFlowSolutionOn D β d hD hloop hβ hT hw₀_sum hw₁
    have hw₂_vol := graphVolume_eq_one_of_isNormRicciFlowSolutionOn D β d hD hloop hβ hT hw₀_sum hw₂
    have h0 : (0 : ℝ) ∈ Set.Icc 0 T := left_mem_Icc.2 hT
    have hδ_le_one : δ ≤ 1 := (min_le_left δ₁ δ₂).trans ((hw₁_ge 0 h0 e₀).trans
      ((graphVolume_def D (w₁ 0) ▸ hw₁_vol 0 h0) ▸
        Finset.single_le_sum (fun h _ ↦ (hw₁.pos 0 h0 h).le) (Finset.mem_univ e₀)))
    have hne : (Finset.univ : Finset (DigraphEdge D)).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
    obtain ⟨L_lip, hL_lip⟩ := lipschitzOnWith_ratioRicciFlowField D hD hloop β hβ d
      (maxCurvBound D d hne) (maxCurvBound_nonneg D d hloop hne) (le_maxCurvBound D d hne)
      hδ hδ_le_one
    let S : Set (DigraphEdge D → ℝ) := { w | (∀ e, δ ≤ w e ∧ w e ≤ 1) ∧ graphVolume D w = 1 }
    have hL_ricci : LipschitzOnWith L_lip (ricciFlowField D β d) S :=
      LipschitzOnWith.of_dist_le_mul fun w hw w' hw' ↦ by
        rw [← ratioRicciFlowField_eq_ricciFlowField D β d hw.2,
          ← ratioRicciFlowField_eq_ricciFlowField D β d hw'.2]
        exact hL_lip.dist_le_mul w hw.1 w' hw'.1
    have hmem : ∀ {w : ℝ → DigraphEdge D → ℝ} {δw : ℝ}, δ ≤ δw →
        (∀ t ∈ Set.Icc 0 T, ∀ e, δw ≤ w t e) → (∀ t ∈ Set.Icc 0 T, ∀ e, 0 < w t e) →
        (∀ t ∈ Set.Icc 0 T, graphVolume D (w t) = 1) →
        ∀ t ∈ Set.Ico (0 : ℝ) T, w t ∈ S := fun hδw hge hpos hvol t ht ↦ by
      have ht_icc := Ico_subset_Icc_self ht
      exact ⟨fun e ↦ ⟨hδw.trans (hge t ht_icc e),
        (graphVolume_def D _ ▸ hvol t ht_icc) ▸
          Finset.single_le_sum (fun h _ ↦ (hpos t ht_icc h).le)
            (Finset.mem_univ e)⟩, hvol t ht_icc⟩
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hL_ricci) hw₁_cont
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hw₁.deriv t (Ico_subset_Icc_self ht)))
      (hmem (min_le_left δ₁ δ₂) hw₁_ge hw₁.pos hw₁_vol) hw₂_cont
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hw₂.deriv t (Ico_subset_Icc_self ht)))
      (hmem (min_le_right δ₁ δ₂) hw₂_ge hw₂.pos hw₂_vol) (hw₁.init.trans hw₂.init.symm)
  · have hempty : IsEmpty (DigraphEdge D) := ⟨fun e ↦ absurd (Fintype.card_pos_iff.2 ⟨e⟩) hcard⟩
    intro t _; exact Subsingleton.elim _ _

/-- **Global existence and uniqueness of continuous directed Ricci flow**:
for any nontrivial finite strongly connected loopless digraph `D`, balancing factor
`β : V → [0, 1]`, directed metric `d`, and strictly positive unit-volume initial edge weights
`w₀`, there exists a unique global solution `w : ℝ → DigraphEdge D → ℝ` on `[0, +∞)` to the
unit-normalized continuous Ricci flow ODE. -/
theorem existsUnique_normRicciFlowSolution {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d]
    (w₀ : DigraphEdge D → ℝ) (hw₀_pos : ∀ e, 0 < w₀ e) (hw₀_sum : ∑ e, w₀ e = 1) :
    ∃ w : ℝ → DigraphEdge D → ℝ,
      IsNormRicciFlowSolution D β d w₀ w ∧
        ∀ w', IsNormRicciFlowSolution D β d w₀ w' → Set.EqOn w w' (Set.Ici 0) := by
  have hw₀_vol : graphVolume D w₀ = 1 := by rwa [graphVolume_def]
  choose solOn hsolOn using
    fun T (hT : 0 < T) ↦ exists_normRicciFlowSolutionOn D hD hloop β hβ d w₀ hw₀_pos hw₀_sum hT
  have hcompat : ∀ {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hle : T₁ ≤ T₂),
      Set.EqOn (solOn T₁ hT₁) (solOn T₂ hT₂) (Set.Icc 0 T₁) :=
    fun hT₁ hT₂ hle ↦ eqOn_of_isNormRicciFlowSolutionOn D hD hloop β hβ d hT₁.le hw₀_vol
      (hsolOn _ hT₁) ((hsolOn _ hT₂).mono hle)
  let w : ℝ → DigraphEdge D → ℝ :=
    fun t ↦ solOn (max t 1) (lt_of_lt_of_le zero_lt_one (le_max_right t 1)) t
  have hw_eqOn : ∀ {T : ℝ} (hT : 0 < T), Set.EqOn w (solOn T hT) (Set.Icc 0 T) := by
    intro T hT t ht
    exact (hcompat (lt_of_lt_of_le zero_lt_one (le_max_right t 1))
      (lt_of_lt_of_le hT (le_max_left T (max t 1))) (le_max_right T (max t 1))
      ⟨ht.1, le_max_left t 1⟩).trans
      (hcompat hT (lt_of_lt_of_le hT (le_max_left T (max t 1)))
        (le_max_left T (max t 1)) ht).symm
  have hw_sol : IsNormRicciFlowSolution D β d w₀ w := by
    refine ⟨fun t ht e ↦ (hsolOn (max t 1)
        (lt_of_lt_of_le zero_lt_one (le_max_right t 1))).pos t ⟨ht, le_max_left t 1⟩ e,
      by rw [hw_eqOn zero_lt_one ⟨le_rfl, zero_le_one⟩, (hsolOn 1 zero_lt_one).init],
      fun t ht ↦ ?_⟩
    let T : ℝ := t + 1
    have hT : 0 < T := add_pos_of_nonneg_of_pos ht zero_lt_one
    have ht_icc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, le_add_of_nonneg_right zero_le_one⟩
    have hnhds : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici 0] t := Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))))
      (fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
    rw [hw_eqOn hT ht_icc]
    exact (((hsolOn T hT).deriv t ht_icc).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds fun τ hτ ↦ hw_eqOn hT hτ) (hw_eqOn hT ht_icc)
  exact ⟨w, hw_sol, fun w' hw' t ht ↦ eqOn_of_isNormRicciFlowSolutionOn D hD hloop β hβ d
    (lt_of_lt_of_le zero_lt_one (le_max_right t 1)).le hw₀_vol
    hw_sol.on hw'.on ⟨ht, le_max_left t 1⟩⟩

private lemma isSigmaRicciFlowSolution_scale {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (β : V → ℝ) (d : V → V → ℝ)
    {σ₁ σ₂ c : ℝ} (hc : 0 < c) (hσ : σ₂ = c * σ₁)
    {w₀ : DigraphEdge D → ℝ} {w : ℝ → DigraphEdge D → ℝ}
    (hw : IsSigmaRicciFlowSolution D β d σ₁ w₀ w) :
    IsSigmaRicciFlowSolution D β d σ₂ (fun e ↦ c * w₀ e) (fun t e ↦ c * w t e) := by
  refine ⟨fun t ht e ↦ mul_pos hc (hw.pos t ht e), by ext e; simp only [hw.init], fun t ht ↦ ?_⟩
  have hvec : (fun e ↦ c * sigmaRicciFlowField D β d σ₁ (w t) e) =
      sigmaRicciFlowField D β d σ₂ (fun e ↦ c * w t e) := by
    ext e; simp only [sigmaRicciFlowField_def]
    rw [edgeCurvature_smul D β d (w t) hc.ne' e, avgCurvature_smul D β d (w t) hc.ne', hσ]
    generalize edgeCurvature D β d (w t) e = κ; generalize avgCurvature D β d (w t) = A
    have hc_ne : c ≠ 0 := hc.ne'; field_simp
  simpa only [hvec] using
    hasDerivWithinAt_pi.2 fun e ↦ (hasDerivWithinAt_pi.1 (hw.deriv t ht) e).const_mul c

/-- **Global existence and uniqueness of `σ`-volume normalized continuous directed Ricci flow**:
for any `σ > 0` and strictly positive initial edge weights `w₀` with `∑ e, w₀ e = σ`, there
exists a unique global solution `w : ℝ → DigraphEdge D → ℝ` on `[0, +∞)` to the `σ`-normalized
continuous Ricci flow ODE. -/
theorem existsUnique_sigmaRicciFlowSolution {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d]
    {σ : ℝ} (hσ : 0 < σ)
    (w₀ : DigraphEdge D → ℝ) (hw₀_pos : ∀ e, 0 < w₀ e) (hw₀_sum : ∑ e, w₀ e = σ) :
    ∃ w : ℝ → DigraphEdge D → ℝ,
      IsSigmaRicciFlowSolution D β d σ w₀ w ∧
        ∀ w', IsSigmaRicciFlowSolution D β d σ w₀ w' → Set.EqOn w w' (Set.Ici 0) := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  let wTilde₀ : DigraphEdge D → ℝ := fun e ↦ (1 / σ) * w₀ e
  obtain ⟨wTilde, hwTilde_sol, hwTilde_uniq⟩ := existsUnique_normRicciFlowSolution D hD hloop β hβ d
    wTilde₀ (fun e ↦ mul_pos (div_pos zero_lt_one hσ) (hw₀_pos e))
    (by simp only [wTilde₀, ← Finset.mul_sum, hw₀_sum, one_div, inv_mul_cancel₀ hσ_ne])
  let w : ℝ → DigraphEdge D → ℝ := fun t e ↦ σ * wTilde t e
  have hw_init : (fun e ↦ σ * wTilde₀ e) = w₀ :=
    funext fun e ↦ by simp only [wTilde₀, one_div, mul_inv_cancel_left₀ hσ_ne]
  have hw_sol : IsSigmaRicciFlowSolution D β d σ w₀ w := hw_init ▸
    isSigmaRicciFlowSolution_scale D β d hσ (mul_one σ).symm
      ((isNormRicciFlowSolution_iff_isSigmaRicciFlowSolution_one D β d wTilde₀ wTilde).1
        hwTilde_sol)
  refine ⟨w, hw_sol, fun w' hw' t ht ↦ ?_⟩
  have hwTilde'_sol := (isNormRicciFlowSolution_iff_isSigmaRicciFlowSolution_one D β d wTilde₀ _).2
    (isSigmaRicciFlowSolution_scale D β d (div_pos zero_lt_one hσ)
      (by rw [one_div, inv_mul_cancel₀ hσ_ne]) hw')
  ext e; have h1 := congr_fun (hwTilde_uniq _ hwTilde'_sol ht) e
  simp only [w] at h1 ⊢; rw [h1, one_div, mul_inv_cancel_left₀ hσ_ne]

end GlobalExistenceAndUniqueness

end Papers.arxiv_2509_19989
