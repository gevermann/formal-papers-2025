module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Stiefenhofer, "A Spectral
   Contraction Framework for Periodic Solutions in Nonsmooth Dynamical Systems",
   arXiv:2507.06408v1, https://arxiv.org/abs/2507.06408v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Filippov
public import PaperLib.Analysis.ODE.FilippovSolution
public import PaperLib.Analysis.ODE.RiemannianContraction.Basic
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Definitions for the Planar Filippov Contraction Framework (`arXiv:2507.06408`)

Canonical-carrier definitions for Section 2 (`\label{sec:framework}`) of Pascal Stiefenhofer,
*A Spectral Contraction Framework for Periodic Solutions in Nonsmooth Dynamical Systems*
(`arXiv:2507.06408`), built on `EuclideanSpace ℝ (Fin n)`, `ODE.IsNonautDiffInclusionSolFrom`,
`ODE.filippovSet`, `VariationalAnalysis.clarkeJacobian`, and `Matrix.lpLogNorm 2`.

## Main declarations

- `Papers.«arxiv-2507.06408».switchingSurface`, `unitNormal`, `filippovDirectionalMap`:
  codimension-one switching manifold $\Sigma = \{x : h(x) = 0\}$, unit normal
  $\nabla h(x) / \Vert \nabla h(x) \Vert$, and the directional Filippov convexification map
  (`\label{assump:filippov_system_setup}`, `\label{eq:filippov_map}`).
- `Papers.«arxiv-2507.06408».IsFilippovSetup`, `filippovDirectionalMap_eq_cases`,
  `filippovDirectionalMap_eq_filippovSet`: piecewise-$C^1$ planar Filippov system setup and
  equivalence with `ODE.filippovSet volume`.
- `Papers.«arxiv-2507.06408».IsFilippovSolution`, `IsForwardInvariant`, `IsPeriodicFilippovSol`:
  Filippov differential inclusion solutions, forward invariance, and $T$-periodicity.
- `Papers.«arxiv-2507.06408».orbitalDeriv`, `clarkeMaxSymmEig`,
  `tangentialSymmRayleigh`, `clarkeTangentialMaxSymmEig`: orbital derivative of a scalar weight
  and maximal symmetric eigenvalue over Clarke generalized Jacobians.
- `Papers.«arxiv-2507.06408».IsPeriodicField`, `IsSmoothContractionCond`,
  `IsJumpDirectionalCond`, `IsRepairedJumpDirectionalCond`, `IsSlidingContractionCond`:
  Assumptions `(A1)`–`(A4)` of `\label{assump:structure_contraction}` (together with the
  norm-scaled repair of `(A3)` used to prove irreparability).

## Source correspondence

- `special_case_final_archive.tex:101-108` (`\label{assump:filippov_system_setup}`,
  `\label{eq:filippov_map}`): `IsFilippovSetup`, `switchingSurface`, `unitNormal`,
  `filippovDirectionalMap`, `IsFilippovSolution`.
- `special_case_final_archive.tex:112-135` (`\label{assump:structure_contraction}`,
  `\label{eq:contraction_smooth}`, `\label{eq:jump_directional_contraction}`,
  `\label{eq:sliding_contraction}`): `IsForwardInvariant`, `IsPeriodicField`,
  `IsSmoothContractionCond`, `IsJumpDirectionalCond`, `IsSlidingContractionCond`.

## Formalization notes

See `README.md#formalization-notes` for full details on the refutations of
`\label{thm:existence_stability}` and `\label{ex:giesl_2d_modified}`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2507_06408

/-! ### 1. Switching Manifold, Unit Normal, and Filippov Set-Valued Map -/

section FilippovSetup

/-- Codimension-one switching manifold $\Sigma := \{x \in \mathbb{R}^n : h(x) = 0\}$. -/
def switchingSurface {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | h x = 0}

/-- Definitional unfolding of `switchingSurface`. -/
theorem switchingSurface_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    switchingSurface h = {x | h x = 0} := by
  rw [switchingSurface]

/-- Membership characterization for `switchingSurface`. -/
@[simp, grind =]
theorem mem_switchingSurface_iff {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ switchingSurface h ↔ h x = 0 := by
  rw [switchingSurface]
  rfl

/-- Unit normal vector $n(x) := \nabla h(x) / \Vert \nabla h(x) \Vert$ (totalized to $0$ where
$\nabla h(x) = 0$). -/
noncomputable def unitNormal {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖gradient h x‖⁻¹ • gradient h x

/-- Definitional unfolding of `unitNormal`. -/
theorem unitNormal_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    unitNormal h x = ‖gradient h x‖⁻¹ • gradient h x := by
  rw [unitNormal]

/-- Wherever `gradient h x ≠ 0`, `unitNormal h x` has unit Euclidean norm. -/
theorem norm_unitNormal_of_ne_zero {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : gradient h x ≠ 0) :
    ‖unitNormal h x‖ = 1 := by
  rw [unitNormal_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

/-- Directional Filippov set-valued map at `(t, x)`: the convex hull of the one-sided directional
limits $\lim_{\varepsilon \to 0^+} f(t, x \pm \varepsilon n(x))$ along `unitNormal h x`. -/
def filippovDirectionalMap {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ
    {v | Tendsto (fun ε : ℝ ↦ f t (x + ε • unitNormal h x)) (𝓝[>] 0) (𝓝 v) ∨
      Tendsto (fun ε : ℝ ↦ f t (x - ε • unitNormal h x)) (𝓝[>] 0) (𝓝 v)}

/-- Definitional unfolding of `filippovDirectionalMap`. -/
theorem filippovDirectionalMap_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    filippovDirectionalMap h f t x = convexHull ℝ
      {v | Tendsto (fun ε : ℝ ↦ f t (x + ε • unitNormal h x)) (𝓝[>] 0) (𝓝 v) ∨
        Tendsto (fun ε : ℝ ↦ f t (x - ε • unitNormal h x)) (𝓝[>] 0) (𝓝 v)} := by
  rw [filippovDirectionalMap]

/-- Membership characterization for `filippovDirectionalMap`. -/
@[simp, grind =]
theorem mem_filippovDirectionalMap_iff {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ filippovDirectionalMap h f t x ↔
      v ∈ convexHull ℝ
        {w | Tendsto (fun ε : ℝ ↦ f t (x + ε • unitNormal h x)) (𝓝[>] 0) (𝓝 w) ∨
          Tendsto (fun ε : ℝ ↦ f t (x - ε • unitNormal h x)) (𝓝[>] 0) (𝓝 w)} := by
  rw [filippovDirectionalMap]

/-- Planar Filippov system setup: $h$ is $C^1$ with nonvanishing gradient along
$\Sigma = \{h = 0\}$, $f(t, \cdot)$ is $C^1$ on $\Sigma^c$, and $f(t, \cdot)$ agrees with the
globally continuous one-sided branches $f^+(t, \cdot)$ on $\{h > 0\}$ and $f^-(t, \cdot)$ on
$\{h < 0\}$. -/
def IsFilippovSetup (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f fPlus fMinus : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiff ℝ 1 h ∧
    (∀ x ∈ switchingSurface h, gradient h x ≠ 0) ∧
    (∀ t : ℝ, Continuous (fPlus t) ∧ Continuous (fMinus t)) ∧
    (∀ t : ℝ, ContDiffOn ℝ 1 (f t) (switchingSurface h)ᶜ) ∧
    (∀ t : ℝ, ∀ x, 0 < h x → f t x = fPlus t x) ∧
    (∀ t : ℝ, ∀ x, h x < 0 → f t x = fMinus t x)

/-- Definitional unfolding of `IsFilippovSetup`. -/
theorem isFilippovSetup_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f fPlus fMinus : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsFilippovSetup h f fPlus fMinus =
      (ContDiff ℝ 1 h ∧
        (∀ x ∈ switchingSurface h, gradient h x ≠ 0) ∧
        (∀ t : ℝ, Continuous (fPlus t) ∧ Continuous (fMinus t)) ∧
        (∀ t : ℝ, ContDiffOn ℝ 1 (f t) (switchingSurface h)ᶜ) ∧
        (∀ t : ℝ, ∀ x, 0 < h x → f t x = fPlus t x) ∧
        (∀ t : ℝ, ∀ x, h x < 0 → f t x = fMinus t x)) := by
  rw [IsFilippovSetup]

/-- Characterization of `IsFilippovSetup`. -/
@[simp, grind =]
theorem isFilippovSetup_iff {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f fPlus fMinus : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsFilippovSetup h f fPlus fMinus ↔
      ContDiff ℝ 1 h ∧
        (∀ x ∈ switchingSurface h, gradient h x ≠ 0) ∧
        (∀ t : ℝ, Continuous (fPlus t) ∧ Continuous (fMinus t)) ∧
        (∀ t : ℝ, ContDiffOn ℝ 1 (f t) (switchingSurface h)ᶜ) ∧
        (∀ t : ℝ, ∀ x, 0 < h x → f t x = fPlus t x) ∧
        (∀ t : ℝ, ∀ x, h x < 0 → f t x = fMinus t x) := by
  rw [IsFilippovSetup]

private lemma tendsto_add_unitNormal_pos_of_mem_switchingSurface
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 1 h)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ switchingSurface h)
    (hgrad : gradient h x ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < h (x + ε • unitNormal h x) := by
  let g : ℝ → ℝ := fun ε ↦ h (x + ε • unitNormal h x)
  have hhd : DifferentiableAt ℝ h x := hh.differentiable one_ne_zero x
  have hhg : HasFDerivAt h (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient h x))
      (x + (0 : ℝ) • unitNormal h x) := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp hhd.hasGradientAt
  let hline := ((hasDerivAt_id (0 : ℝ)).smul_const (unitNormal h x)).const_add x
  have hg_deriv : HasDerivAt g ‖gradient h x‖ (0 : ℝ) := by
    have hcomp := (hhg.comp_hasDerivAt (0 : ℝ) hline).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ rfl)
    have hval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient h x))
        ((1 : ℝ) • unitNormal h x) = ‖gradient h x‖ := by
      rw [one_smul, InnerProductSpace.toDual_apply_apply, unitNormal_def, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hn : ‖gradient h x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
      field_simp [hn]
    exact hval ▸ hcomp
  have hg0 : g 0 = 0 := by
    simpa [g] using mem_switchingSurface_iff.mp hx
  have hlim : Tendsto (slope g 0) (𝓝[≠] 0) (𝓝 ‖gradient h x‖) :=
    hasDerivAt_iff_tendsto_slope.mp hg_deriv
  have hpos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < slope g 0 ε :=
    (hlim.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)).eventually
      (Ioi_mem_nhds (norm_pos_iff.mpr hgrad))
  filter_upwards [eventually_mem_nhdsWithin, hpos_ev] with ε hε_pos hquot
  rw [slope_def_field, hg0, sub_zero, sub_zero] at hquot
  exact (div_pos_iff_of_pos_right hε_pos).mp hquot

private lemma tendsto_sub_unitNormal_neg_of_mem_switchingSurface
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 1 h)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ switchingSurface h)
    (hgrad : gradient h x ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), h (x - ε • unitNormal h x) < 0 := by
  let g : ℝ → ℝ := fun ε ↦ h (x - ε • unitNormal h x)
  have hhd : DifferentiableAt ℝ h x := hh.differentiable one_ne_zero x
  have hhg : HasFDerivAt h (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient h x))
      (x + id (0 : ℝ) • (-unitNormal h x)) := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp hhd.hasGradientAt
  let hline := ((hasDerivAt_id (0 : ℝ)).smul_const (-unitNormal h x)).const_add x
  have hg_deriv : HasDerivAt g (-‖gradient h x‖) (0 : ℝ) := by
    have hcomp := (hhg.comp_hasDerivAt (0 : ℝ) hline).congr_of_eventuallyEq (f₁ := g)
      (Filter.Eventually.of_forall fun ε ↦ by
        dsimp only [g, Function.comp_def, id_eq]; rw [sub_eq_add_neg, smul_neg])
    have hval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient h x))
        ((1 : ℝ) • (-unitNormal h x)) = -‖gradient h x‖ := by
      rw [one_smul, map_neg, InnerProductSpace.toDual_apply_apply, unitNormal_def, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hn : ‖gradient h x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
      field_simp [hn]
    exact hval ▸ hcomp
  have hg0 : g 0 = 0 := by
    simpa [g] using mem_switchingSurface_iff.mp hx
  have hlim : Tendsto (slope g 0) (𝓝[≠] 0) (𝓝 (-‖gradient h x‖)) :=
    hasDerivAt_iff_tendsto_slope.mp hg_deriv
  have hneg_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), slope g 0 ε < 0 :=
    (hlim.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)).eventually
      (Iio_mem_nhds (neg_lt_zero.mpr (norm_pos_iff.mpr hgrad)))
  filter_upwards [eventually_mem_nhdsWithin, hneg_ev] with ε hε_pos hquot
  rw [slope_def_field, hg0, sub_zero, sub_zero] at hquot
  exact (div_neg_iff.mp hquot).elim
    (fun ⟨_, h2⟩ ↦ False.elim (lt_asymm hε_pos h2))
    (fun ⟨h1, _⟩ ↦ h1)

/-- Under `IsFilippovSetup`, the directional Filippov map `filippovDirectionalMap` evaluates to
`{f t x}` away from `switchingSurface h` and to `segment ℝ (fMinus t x) (fPlus t x)` on
`switchingSurface h`. -/
theorem filippovDirectionalMap_eq_cases {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f fPlus fMinus : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hs : IsFilippovSetup h f fPlus fMinus) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (0 < h x → filippovDirectionalMap h f t x = {f t x}) ∧
      (h x < 0 → filippovDirectionalMap h f t x = {f t x}) ∧
      (x ∈ switchingSurface h →
        filippovDirectionalMap h f t x = segment ℝ (fMinus t x) (fPlus t x)) := by
  rw [isFilippovSetup_iff] at hs
  rcases hs with ⟨hh, hgrad, hf_cont, _, hpos, hneg⟩
  have hcont_h : Continuous h := hh.continuous
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hopen : IsOpen {z | 0 < h z} := isOpen_lt continuous_const hcont_h
    have hev_add : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        f t (x + ε • unitNormal h x) = fPlus t (x + ε • unitNormal h x) := by
      have hcont_line : Continuous (fun ε : ℝ ↦ x + ε • unitNormal h x) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : Tendsto (fun ε : ℝ ↦ x + ε • unitNormal h x) (𝓝[>] 0) (𝓝 x) := by
        simpa using (hcont_line.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact (hnhds.eventually (hopen.mem_nhds hx)).mono fun ε hε ↦ hpos t _ hε
    have hev_sub : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        f t (x - ε • unitNormal h x) = fPlus t (x - ε • unitNormal h x) := by
      have hcont_line : Continuous (fun ε : ℝ ↦ x - ε • unitNormal h x) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have hnhds : Tendsto (fun ε : ℝ ↦ x - ε • unitNormal h x) (𝓝[>] 0) (𝓝 x) := by
        simpa using (hcont_line.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact (hnhds.eventually (hopen.mem_nhds hx)).mono fun ε hε ↦ hpos t _ hε
    have ht_add : Tendsto (fun ε : ℝ ↦ f t (x + ε • unitNormal h x)) (𝓝[>] 0) (𝓝 (fPlus t x)) :=
      Tendsto.congr' (hev_add.mono fun _ h ↦ h.symm) <| by
        have hcont_line : Continuous (fun ε : ℝ ↦ fPlus t (x + ε • unitNormal h x)) :=
          (hf_cont t).1.comp (continuous_const.add (continuous_id.smul continuous_const))
        simpa using (hcont_line.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have ht_sub : Tendsto (fun ε : ℝ ↦ f t (x - ε • unitNormal h x)) (𝓝[>] 0) (𝓝 (fPlus t x)) :=
      Tendsto.congr' (hev_sub.mono fun _ h ↦ h.symm) <| by
        have hcont_line : Continuous (fun ε : ℝ ↦ fPlus t (x - ε • unitNormal h x)) :=
          (hf_cont t).1.comp (continuous_const.sub (continuous_id.smul continuous_const))
        simpa using (hcont_line.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hset : {v | Tendsto (fun ε : ℝ ↦ f t (x + ε • unitNormal h x)) (𝓝[>] 0) (𝓝 v) ∨
        Tendsto (fun ε : ℝ ↦ f t (x - ε • unitNormal h x)) (𝓝[>] 0) (𝓝 v)} = {fPlus t x} := by
      ext v; simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hv ↦ hv.elim (fun h1 ↦ tendsto_nhds_unique h1 ht_add)
          (fun h2 ↦ tendsto_nhds_unique h2 ht_sub), fun hv ↦ Or.inl (hv ▸ ht_add)⟩
    rw [filippovDirectionalMap_def, hset, convexHull_singleton, hpos t x hx]
  · have hopen : IsOpen {z | h z < 0} := isOpen_lt hcont_h continuous_const
    have hev_add : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        f t (x + ε • unitNormal h x) = fMinus t (x + ε • unitNormal h x) := by
      have hcont_line : Continuous (fun ε : ℝ ↦ x + ε • unitNormal h x) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : Tendsto (fun ε : ℝ ↦ x + ε • unitNormal h x) (𝓝[>] 0) (𝓝 x) := by
        simpa using (hcont_line.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact (hnhds.eventually (hopen.mem_nhds hx)).mono fun ε hε ↦ hneg t _ hε
    have hev_sub : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        f t (x - ε • unitNormal h x) = fMinus t (x - ε • unitNormal h x) := by
      have hcont_line : Continuous (fun ε : ℝ ↦ x - ε • unitNormal h x) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have hnhds : Tendsto (fun ε : ℝ ↦ x - ε • unitNormal h x) (𝓝[>] 0) (𝓝 x) := by
        simpa using (hcont_line.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact (hnhds.eventually (hopen.mem_nhds hx)).mono fun ε hε ↦ hneg t _ hε
    have ht_add :
        Tendsto (fun ε : ℝ ↦ f t (x + ε • unitNormal h x)) (𝓝[>] 0) (𝓝 (fMinus t x)) :=
      Tendsto.congr' (hev_add.mono fun _ h ↦ h.symm) <| by
        have hcont_line : Continuous (fun ε : ℝ ↦ fMinus t (x + ε • unitNormal h x)) :=
          (hf_cont t).2.comp (continuous_const.add (continuous_id.smul continuous_const))
        simpa using (hcont_line.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have ht_sub :
        Tendsto (fun ε : ℝ ↦ f t (x - ε • unitNormal h x)) (𝓝[>] 0) (𝓝 (fMinus t x)) :=
      Tendsto.congr' (hev_sub.mono fun _ h ↦ h.symm) <| by
        have hcont_line : Continuous (fun ε : ℝ ↦ fMinus t (x - ε • unitNormal h x)) :=
          (hf_cont t).2.comp (continuous_const.sub (continuous_id.smul continuous_const))
        simpa using (hcont_line.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hset : {v | Tendsto (fun ε : ℝ ↦ f t (x + ε • unitNormal h x)) (𝓝[>] 0) (𝓝 v) ∨
        Tendsto (fun ε : ℝ ↦ f t (x - ε • unitNormal h x)) (𝓝[>] 0) (𝓝 v)} = {fMinus t x} := by
      ext v; simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hv ↦ hv.elim (fun h1 ↦ tendsto_nhds_unique h1 ht_add)
          (fun h2 ↦ tendsto_nhds_unique h2 ht_sub), fun hv ↦ Or.inl (hv ▸ ht_add)⟩
    rw [filippovDirectionalMap_def, hset, convexHull_singleton, hneg t x hx]
  · have hev_pos := tendsto_add_unitNormal_pos_of_mem_switchingSurface hh hx (hgrad x hx)
    have hev_neg := tendsto_sub_unitNormal_neg_of_mem_switchingSurface hh hx (hgrad x hx)
    have ht_add : Tendsto (fun ε : ℝ ↦ f t (x + ε • unitNormal h x)) (𝓝[>] 0) (𝓝 (fPlus t x)) :=
      Tendsto.congr' (hev_pos.mono fun ε hε ↦ (hpos t _ hε).symm) <| by
        have hcont_line : Continuous (fun ε : ℝ ↦ fPlus t (x + ε • unitNormal h x)) :=
          (hf_cont t).1.comp (continuous_const.add (continuous_id.smul continuous_const))
        simpa using (hcont_line.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have ht_sub :
        Tendsto (fun ε : ℝ ↦ f t (x - ε • unitNormal h x)) (𝓝[>] 0) (𝓝 (fMinus t x)) :=
      Tendsto.congr' (hev_neg.mono fun ε hε ↦ (hneg t _ hε).symm) <| by
        have hcont_line : Continuous (fun ε : ℝ ↦ fMinus t (x - ε • unitNormal h x)) :=
          (hf_cont t).2.comp (continuous_const.sub (continuous_id.smul continuous_const))
        simpa using (hcont_line.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hset : {v | Tendsto (fun ε : ℝ ↦ f t (x + ε • unitNormal h x)) (𝓝[>] 0) (𝓝 v) ∨
        Tendsto (fun ε : ℝ ↦ f t (x - ε • unitNormal h x)) (𝓝[>] 0) (𝓝 v)} =
        {fMinus t x, fPlus t x} := by
      ext v; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (h1 | h2)
        · exact Or.inr (tendsto_nhds_unique h1 ht_add)
        · exact Or.inl (tendsto_nhds_unique h2 ht_sub)
      · rintro (rfl | rfl)
        · exact Or.inr ht_sub
        · exact Or.inl ht_add
    rw [filippovDirectionalMap_def, hset, convexHull_pair]

/-- Bridge to `ODE.filippovSet`: whenever `volume (switchingSurface h) = 0`, the directional
Filippov map `filippovDirectionalMap` equals `ODE.filippovSet volume (f t) x` everywhere. -/
theorem filippovDirectionalMap_eq_filippovSet {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f fPlus fMinus : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hs : IsFilippovSetup h f fPlus fMinus) (hnull : volume (switchingSurface h) = 0)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    filippovDirectionalMap h f t x = ODE.filippovSet volume (f t) x := by
  have hcases := filippovDirectionalMap_eq_cases hs t x
  rw [isFilippovSetup_iff] at hs
  rcases hs with ⟨hh, hgrad, hf_cont, _, hpos, hneg⟩
  have hfront : ∀ z : EuclideanSpace ℝ (Fin 2), h z = 0 →
      z ∈ closure {w | h w < 0} ∧ z ∈ closure {w | 0 < h w} := by
    intro z hz
    have hz_mem : z ∈ switchingSurface h := mem_switchingSurface_iff.mpr hz
    have h1 := tendsto_sub_unitNormal_neg_of_mem_switchingSurface hh hz_mem (hgrad z hz_mem)
    have h2 := tendsto_add_unitNormal_pos_of_mem_switchingSurface hh hz_mem (hgrad z hz_mem)
    have hnorm : ‖unitNormal h z‖ = 1 := norm_unitNormal_of_ne_zero (hgrad z hz_mem)
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
    · have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε := nhdsWithin_le_nhds (Iio_mem_nhds hε)
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε ∧ 0 < r ∧ h (z - r • unitNormal h z) < 0 :=
        hlt.and (eventually_mem_nhdsWithin.and h1)
      obtain ⟨r, hr_lt, hr_pos, hrz⟩ := hev.exists
      refine ⟨z - r • unitNormal h z, hrz, ?_⟩
      rw [dist_eq_norm, show z - (z - r • unitNormal h z) = r • unitNormal h z by abel,
        norm_smul, hnorm, mul_one, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact hr_lt
    · have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε := nhdsWithin_le_nhds (Iio_mem_nhds hε)
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε ∧ 0 < r ∧ 0 < h (z + r • unitNormal h z) :=
        hlt.and (eventually_mem_nhdsWithin.and h2)
      obtain ⟨r, hr_lt, hr_pos, hrz⟩ := hev.exists
      refine ⟨z + r • unitNormal h z, hrz, ?_⟩
      rw [dist_eq_norm, show z - (z + r • unitNormal h z) = -(r • unitNormal h z) by abel,
        norm_neg, norm_smul, hnorm, mul_one, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact hr_lt
  have hnull' : volume {z : EuclideanSpace ℝ (Fin 2) | h z = 0} = 0 :=
    switchingSurface_def h ▸ hnull
  have hfil := ODE.filippovSet_of_null_level (μ := volume) (x := x) hh.continuous hnull' hfront
    ((hf_cont t).2.continuousAt) ((hf_cont t).1.continuousAt) (hneg t) (hpos t)
  rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
  · rw [hcases.2.1 hlt, hfil.1 hlt, hneg t x hlt]
  · rw [hcases.2.2 (mem_switchingSurface_iff.mpr heq), hfil.2.2 heq]
  · rw [hcases.1 hgt, hfil.2.1 hgt, hpos t x hgt]

end FilippovSetup

/-! ### 2. Solutions, Contraction Operators, and Structural Assumptions -/

section ContractionConditions

/-- Global forward Filippov solution starting at $t = 0$ for the directional Filippov inclusion
$\dot{\gamma}(t) \in F(t, \gamma(t))$. -/
def IsFilippovSolution (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ODE.IsNonautDiffInclusionSolFrom (filippovDirectionalMap h f) 0 γ

/-- Definitional unfolding of `IsFilippovSolution`. -/
theorem isFilippovSolution_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsFilippovSolution h f γ =
      ODE.IsNonautDiffInclusionSolFrom (filippovDirectionalMap h f) 0 γ := by
  rw [IsFilippovSolution]

/-- Characterization of `IsFilippovSolution`. -/
@[simp, grind =]
theorem isFilippovSolution_iff {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsFilippovSolution h f γ ↔
      ODE.IsNonautDiffInclusionSolFrom (filippovDirectionalMap h f) 0 γ := by
  rw [IsFilippovSolution]

/-- Bridge to `ODE.filippovSet` solutions when `volume (switchingSurface h) = 0`. -/
theorem isFilippovSolution_iff_filippovSet {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f fPlus fMinus : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hs : IsFilippovSetup h f fPlus fMinus) (hnull : volume (switchingSurface h) = 0)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsFilippovSolution h f γ ↔
      ODE.IsNonautDiffInclusionSolFrom (fun t x ↦ ODE.filippovSet volume (f t) x) 0 γ := by
  simp only [isFilippovSolution_iff, ODE.isNonautDiffInclusionSolFrom_iff,
    ODE.isNonautDiffInclusionSolOn_iff, filippovDirectionalMap_eq_filippovSet hs hnull]

/-- Forward invariance of $K \subset \mathbb{R}^2$ under all Filippov solutions starting in $K$. -/
def IsForwardInvariant (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ γ, IsFilippovSolution h f γ → γ 0 ∈ K → ∀ t ≥ 0, γ t ∈ K

/-- Definitional unfolding of `IsForwardInvariant`. -/
theorem isForwardInvariant_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsForwardInvariant h f K =
      (∀ γ, IsFilippovSolution h f γ → γ 0 ∈ K → ∀ t ≥ 0, γ t ∈ K) := by
  rw [IsForwardInvariant]

/-- Characterization of `IsForwardInvariant`. -/
@[simp, grind =]
theorem isForwardInvariant_iff {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {K : Set (EuclideanSpace ℝ (Fin 2))} :
    IsForwardInvariant h f K ↔
      ∀ γ, IsFilippovSolution h f γ → γ 0 ∈ K → ∀ t ≥ 0, γ t ∈ K := by
  rw [IsForwardInvariant]

/-- A $T$-periodic Filippov solution in $K$. -/
def IsPeriodicFilippovSol (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Function.Periodic γ T ∧ IsFilippovSolution h f γ ∧ ∀ t ≥ 0, γ t ∈ K

/-- Definitional unfolding of `IsPeriodicFilippovSol`. -/
theorem isPeriodicFilippovSol_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsPeriodicFilippovSol h f K T γ =
      (Function.Periodic γ T ∧ IsFilippovSolution h f γ ∧ ∀ t ≥ 0, γ t ∈ K) := by
  rw [IsPeriodicFilippovSol]

/-- Characterization of `IsPeriodicFilippovSol`. -/
@[simp, grind =]
theorem isPeriodicFilippovSol_iff {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {K : Set (EuclideanSpace ℝ (Fin 2))} {T : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsPeriodicFilippovSol h f K T γ ↔
      Function.Periodic γ T ∧ IsFilippovSolution h f γ ∧ ∀ t ≥ 0, γ t ∈ K := by
  rw [IsPeriodicFilippovSol]

/-- Orbital derivative $W'(t, x) := \partial_t W(t, x) + \langle \nabla_x W(t, x), f(t, x) \rangle$
of a scalar weight function $W : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ along $f$. -/
noncomputable def orbitalDeriv {n : ℕ} (W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun s ↦ W s x) t + ⟪gradient (W t) x, f t x⟫_ℝ

/-- Definitional unfolding of `orbitalDeriv`. -/
theorem orbitalDeriv_def {n : ℕ} (W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orbitalDeriv W f t x = deriv (fun s ↦ W s x) t + ⟪gradient (W t) x, f t x⟫_ℝ := by
  rw [orbitalDeriv]

/-- Orbital derivative vanishes identically for a zero weight function. -/
@[simp]
theorem orbitalDeriv_zero {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orbitalDeriv (fun _ _ ↦ 0) f t x = 0 := by
  simp [orbitalDeriv_def]

/-- Maximal symmetric eigenvalue over the Clarke generalized Jacobian:
$\lambda_{\max}^{Cl}(g; x) := \sup \{ \lambda_{\max}(\tfrac{1}{2}(J + J^\top)) :
J \in \partial_C g(x) \}$. -/
noncomputable def clarkeMaxSymmEig {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
    Matrix.lpLogNorm 2 (VariationalAnalysis.euclideanCLMToMatrix n n L)) ''
      VariationalAnalysis.clarkeJacobian g x)

/-- Definitional unfolding of `clarkeMaxSymmEig`. -/
theorem clarkeMaxSymmEig_def {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    clarkeMaxSymmEig g x =
      sSup ((fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        Matrix.lpLogNorm 2 (VariationalAnalysis.euclideanCLMToMatrix n n L)) ''
          VariationalAnalysis.clarkeJacobian g x) := by
  rw [clarkeMaxSymmEig]

/-- At any $C^1$ point of `g`, `clarkeMaxSymmEig g x` collapses to the symmetric logarithmic norm
`Matrix.lpLogNorm 2` of the classical Fréchet Jacobian matrix. -/
theorem clarkeMaxSymmEig_of_contDiffAt {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 1 g x) :
    clarkeMaxSymmEig g x =
      Matrix.lpLogNorm 2 (VariationalAnalysis.euclideanCLMToMatrix n n (fderiv ℝ g x)) := by
  rw [clarkeMaxSymmEig_def, hg.clarkeJacobian_eq_singleton, Set.image_singleton, csSup_singleton]

/-- Tangential Rayleigh supremum of a linear map `L` over unit tangent vectors to
$\Sigma = \{h = 0\}$ at `x`. -/
noncomputable def tangentialSymmRayleigh (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2))
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, L v⟫_ℝ) ''
    {v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | ⟪gradient h x, v⟫_ℝ = 0})

/-- Definitional unfolding of `tangentialSymmRayleigh`. -/
theorem tangentialSymmRayleigh_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2))
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    tangentialSymmRayleigh h x L =
      sSup ((fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, L v⟫_ℝ) ''
        {v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | ⟪gradient h x, v⟫_ℝ = 0}) := by
  rw [tangentialSymmRayleigh]

/-- Maximal tangential symmetric eigenvalue over `VariationalAnalysis.clarkeJacobian g x`. -/
noncomputable def clarkeTangentialMaxSymmEig (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup (tangentialSymmRayleigh h x '' VariationalAnalysis.clarkeJacobian g x)

/-- Definitional unfolding of `clarkeTangentialMaxSymmEig`. -/
theorem clarkeTangentialMaxSymmEig_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    clarkeTangentialMaxSymmEig h g x =
      sSup (tangentialSymmRayleigh h x '' VariationalAnalysis.clarkeJacobian g x) := by
  rw [clarkeTangentialMaxSymmEig]

/-- At a $C^1$ point of `g`, `clarkeTangentialMaxSymmEig` collapses to `tangentialSymmRayleigh` of
`fderiv ℝ g x`. -/
theorem clarkeTangentialMaxSymmEig_of_contDiffAt {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hg : ContDiffAt ℝ 1 g x) :
    clarkeTangentialMaxSymmEig h g x = tangentialSymmRayleigh h x (fderiv ℝ g x) := by
  rw [clarkeTangentialMaxSymmEig_def, hg.clarkeJacobian_eq_singleton, Set.image_singleton,
    csSup_singleton]

/-- Time-periodicity condition on a planar vector field: $T > 0$ and $f(t + T, x) = f(t, x)$
for all $(t, x)$. -/
def IsPeriodicField (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < T ∧ ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), f (t + T) x = f t x

/-- Definitional unfolding of `IsPeriodicField`. -/
theorem isPeriodicField_def (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsPeriodicField T f = (0 < T ∧ ∀ t : ℝ, ∀ x, f (t + T) x = f t x) := by
  rw [IsPeriodicField]

/-- Characterization of `IsPeriodicField`. -/
@[simp, grind =]
theorem isPeriodicField_iff {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsPeriodicField T f ↔ 0 < T ∧ ∀ t : ℝ, ∀ x, f (t + T) x = f t x := by
  rw [IsPeriodicField]

/-- Smooth-region spectral contraction condition with rate `ν > 0`: $W$ is continuous,
$T$-periodic in $t$, and $C^1$ on $\mathbb{R} \times \Sigma^c$, satisfying
$W'(t, x) + \lambda_{\max}^{Cl}(f(t, \cdot); x) \le -\nu$ for all $t \in \mathbb{R}$ and
$x \in K \setminus \Sigma$. -/
def IsSmoothContractionCond (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (T ν : ℝ) : Prop :=
  0 < ν ∧
    Continuous (Function.uncurry W) ∧
    (∀ t : ℝ, ∀ x, W (t + T) x = W t x) ∧
    ContDiffOn ℝ 1 (Function.uncurry W) (Set.univ ×ˢ (switchingSurface h)ᶜ) ∧
    ∀ t : ℝ, ∀ x ∈ K \ switchingSurface h,
      orbitalDeriv W f t x + clarkeMaxSymmEig (f t) x ≤ -ν

/-- Definitional unfolding of `IsSmoothContractionCond`. -/
theorem isSmoothContractionCond_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (T ν : ℝ) :
    IsSmoothContractionCond h f K W T ν =
      (0 < ν ∧
        Continuous (Function.uncurry W) ∧
        (∀ t : ℝ, ∀ x, W (t + T) x = W t x) ∧
        ContDiffOn ℝ 1 (Function.uncurry W) (Set.univ ×ˢ (switchingSurface h)ᶜ) ∧
        ∀ t : ℝ, ∀ x ∈ K \ switchingSurface h,
          orbitalDeriv W f t x + clarkeMaxSymmEig (f t) x ≤ -ν) := by
  rw [IsSmoothContractionCond]

/-- Characterization of `IsSmoothContractionCond`. -/
@[simp, grind =]
theorem isSmoothContractionCond_iff {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {K : Set (EuclideanSpace ℝ (Fin 2))} {W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {T ν : ℝ} :
    IsSmoothContractionCond h f K W T ν ↔
      0 < ν ∧
        Continuous (Function.uncurry W) ∧
        (∀ t : ℝ, ∀ x, W (t + T) x = W t x) ∧
        ContDiffOn ℝ 1 (Function.uncurry W) (Set.univ ×ˢ (switchingSurface h)ᶜ) ∧
        ∀ t : ℝ, ∀ x ∈ K \ switchingSurface h,
          orbitalDeriv W f t x + clarkeMaxSymmEig (f t) x ≤ -ν := by
  rw [IsSmoothContractionCond]

/-- Unscaled directional switching contraction condition with parameters `ν` and `ε > 0`:
for all $t \in \mathbb{R}$, distinct $x, y \in K \cap \Sigma$, and selections
$v_x \in F(t, x)$, $v_y \in F(t, y)$,
$\langle (x - y)/\Vert x - y \Vert, v_x - v_y \rangle \le -(\nu + \varepsilon)$. -/
def IsJumpDirectionalCond (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (ν ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ t : ℝ, ∀ x ∈ K ∩ switchingSurface h, ∀ y ∈ K ∩ switchingSurface h, x ≠ y →
      ∀ vx ∈ filippovDirectionalMap h f t x, ∀ vy ∈ filippovDirectionalMap h f t y,
        ⟪‖x - y‖⁻¹ • (x - y), vx - vy⟫_ℝ ≤ -(ν + ε)

/-- Definitional unfolding of `IsJumpDirectionalCond`. -/
theorem isJumpDirectionalCond_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (ν ε : ℝ) :
    IsJumpDirectionalCond h f K ν ε =
      (0 < ε ∧
        ∀ t : ℝ, ∀ x ∈ K ∩ switchingSurface h, ∀ y ∈ K ∩ switchingSurface h, x ≠ y →
          ∀ vx ∈ filippovDirectionalMap h f t x, ∀ vy ∈ filippovDirectionalMap h f t y,
            ⟪‖x - y‖⁻¹ • (x - y), vx - vy⟫_ℝ ≤ -(ν + ε)) := by
  rw [IsJumpDirectionalCond]

/-- Characterization of `IsJumpDirectionalCond`. -/
@[simp, grind =]
theorem isJumpDirectionalCond_iff {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {K : Set (EuclideanSpace ℝ (Fin 2))} {ν ε : ℝ} :
    IsJumpDirectionalCond h f K ν ε ↔
      0 < ε ∧
        ∀ t : ℝ, ∀ x ∈ K ∩ switchingSurface h, ∀ y ∈ K ∩ switchingSurface h, x ≠ y →
          ∀ vx ∈ filippovDirectionalMap h f t x, ∀ vy ∈ filippovDirectionalMap h f t y,
            ⟪‖x - y‖⁻¹ • (x - y), vx - vy⟫_ℝ ≤ -(ν + ε) := by
  rw [IsJumpDirectionalCond]

/-- Norm-scaled directional switching contraction condition with parameters `ν` and `ε > 0`:
for all $t \in \mathbb{R}$, distinct $x, y \in K \cap \Sigma$, and selections
$v_x \in F(t, x)$, $v_y \in F(t, y)$,
$\langle (x - y)/\Vert x - y \Vert, v_x - v_y \rangle \le -(\nu + \varepsilon)\Vert x - y \Vert$. -/
def IsRepairedJumpDirectionalCond (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (ν ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ t : ℝ, ∀ x ∈ K ∩ switchingSurface h, ∀ y ∈ K ∩ switchingSurface h, x ≠ y →
      ∀ vx ∈ filippovDirectionalMap h f t x, ∀ vy ∈ filippovDirectionalMap h f t y,
        ⟪‖x - y‖⁻¹ • (x - y), vx - vy⟫_ℝ ≤ -(ν + ε) * ‖x - y‖

/-- Definitional unfolding of `IsRepairedJumpDirectionalCond`. -/
theorem isRepairedJumpDirectionalCond_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (ν ε : ℝ) :
    IsRepairedJumpDirectionalCond h f K ν ε =
      (0 < ε ∧
        ∀ t : ℝ, ∀ x ∈ K ∩ switchingSurface h, ∀ y ∈ K ∩ switchingSurface h, x ≠ y →
          ∀ vx ∈ filippovDirectionalMap h f t x, ∀ vy ∈ filippovDirectionalMap h f t y,
            ⟪‖x - y‖⁻¹ • (x - y), vx - vy⟫_ℝ ≤ -(ν + ε) * ‖x - y‖) := by
  rw [IsRepairedJumpDirectionalCond]

/-- Characterization of `IsRepairedJumpDirectionalCond`. -/
@[simp, grind =]
theorem isRepairedJumpDirectionalCond_iff {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {K : Set (EuclideanSpace ℝ (Fin 2))} {ν ε : ℝ} :
    IsRepairedJumpDirectionalCond h f K ν ε ↔
      0 < ε ∧
        ∀ t : ℝ, ∀ x ∈ K ∩ switchingSurface h, ∀ y ∈ K ∩ switchingSurface h, x ≠ y →
          ∀ vx ∈ filippovDirectionalMap h f t x, ∀ vy ∈ filippovDirectionalMap h f t y,
            ⟪‖x - y‖⁻¹ • (x - y), vx - vy⟫_ℝ ≤ -(ν + ε) * ‖x - y‖ := by
  rw [IsRepairedJumpDirectionalCond]

/-- Sliding-region tangential contraction condition: `fSlide t` is globally $C^1$, and at every
Filippov sliding point $(t, x)$ with $x \in K \cap \Sigma$, $f_{\mathrm{slide}}(t, x)$ lies in
the convex segment between $f^-(t, x)$ and $f^+(t, x)$, is orthogonal to $\nabla h(x)$, and
satisfies $W'(t, x) + \lambda_{\max}^{Cl,\mathrm{tan}}(f_{\mathrm{slide}}(t, \cdot); x) \le -\nu$.
-/
def IsSlidingContractionCond (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (fPlus fMinus fSlide : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ν : ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 1 (fSlide t)) ∧
    ∀ t : ℝ, ∀ x ∈ K ∩ switchingSurface h,
      ODE.IsFilippovSliding (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient h x))
        (fPlus t x) (fMinus t x) →
      fSlide t x ∈ segment ℝ (fMinus t x) (fPlus t x) ∧
        ⟪gradient h x, fSlide t x⟫_ℝ = 0 ∧
        orbitalDeriv W fSlide t x + clarkeTangentialMaxSymmEig h (fSlide t) x ≤ -ν

/-- Definitional unfolding of `IsSlidingContractionCond`. -/
theorem isSlidingContractionCond_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (fPlus fMinus fSlide : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ν : ℝ) :
    IsSlidingContractionCond h fPlus fMinus fSlide K W ν =
      ((∀ t : ℝ, ContDiff ℝ 1 (fSlide t)) ∧
        ∀ t : ℝ, ∀ x ∈ K ∩ switchingSurface h,
          ODE.IsFilippovSliding
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient h x))
            (fPlus t x) (fMinus t x) →
          fSlide t x ∈ segment ℝ (fMinus t x) (fPlus t x) ∧
            ⟪gradient h x, fSlide t x⟫_ℝ = 0 ∧
            orbitalDeriv W fSlide t x + clarkeTangentialMaxSymmEig h (fSlide t) x ≤ -ν) := by
  rw [IsSlidingContractionCond]

/-- Characterization of `IsSlidingContractionCond`. -/
@[simp, grind =]
theorem isSlidingContractionCond_iff {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {fPlus fMinus fSlide : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {K : Set (EuclideanSpace ℝ (Fin 2))} {W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ν : ℝ} :
    IsSlidingContractionCond h fPlus fMinus fSlide K W ν ↔
      (∀ t : ℝ, ContDiff ℝ 1 (fSlide t)) ∧
        ∀ t : ℝ, ∀ x ∈ K ∩ switchingSurface h,
          ODE.IsFilippovSliding
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient h x))
            (fPlus t x) (fMinus t x) →
          fSlide t x ∈ segment ℝ (fMinus t x) (fPlus t x) ∧
            ⟪gradient h x, fSlide t x⟫_ℝ = 0 ∧
            orbitalDeriv W fSlide t x + clarkeTangentialMaxSymmEig h (fSlide t) x ≤ -ν := by
  rw [IsSlidingContractionCond]

end ContractionConditions

end Papers.arxiv_2507_06408
