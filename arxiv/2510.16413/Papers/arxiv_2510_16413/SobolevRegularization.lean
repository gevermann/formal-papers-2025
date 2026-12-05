/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Li, Ken K. T. Hung, Shingyu Leung,
   "A multilayer level-set method for eikonal-based traveltime tomography", arXiv:2510.16413 (v1),
   https://arxiv.org/abs/2510.16413, DOI: https://doi.org/10.1016/j.jcp.2026.114941. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16413.AdjointState
public import PaperLib.Analysis.EllipticPDE.ConvexNeumannRegularity
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Arc-Length Penalization, Sobolev Regularization (Proposition 2), and Algorithm 1

This module formalizes Section 3.3.2, Section 3.3.3, and Section 4 of Li, Hung, and Leung
(`arXiv:2510.16413`) under standard Lean axioms:

* **Section 3.3.2 (`\eqref{penal1}`–`\eqref{penal10}`)**:
  narrow-band tubes `T_{τ̂, i_n} = {x | |φ(x) - i_n| < τ̂}` (`\eqref{penal6}`) linked directly
  to `EuclideanGeometry.openTube`, their union `T_{τ̂}` (`\eqref{penal8}`), pairwise disjointness
  whenever `τ̂ ≤ Δi / 2`, the total penalized objective `E_total = E + γ_φ E_r(φ)`
  (`\eqref{penal2}`), the curvature tube penalty `-γ_φ χ(T_{τ̂}) |∇φ| ∇·(∇φ / |∇φ|)`
  (`\eqref{penal7}`), the simplified Laplacian tube penalty `-γ_φ χ(T_{τ̂}) Δφ`
  (`\eqref{penal9}`–`\eqref{penal10}`), and the exact equivalence `\eqref{penal7} = \eqref{penal9}`
  (`tubeCurvaturePenaltyGrad_eq_simplified`) whenever `φ` is `C²` and eikonal (`‖∇φ‖ = 1`,
  `EuclideanGeometry.IsEikonalOn`) on an open neighborhood of `x`.
* **Section 3.3.3 (`\eqref{eqn3.15}`, Proposition 2 `lihunleu25.tex:502-539`, `\eqref{eqn3.16}`)**:
  the Sobolev smoothing energy `J(P̃) = ‖P̃ - p̃_n‖_{L²(Ω)}² + γ ‖∇P̃‖_{L²(Ω)}²` (`γ > 0`),
  continuity and coercivity of `a(u, v) = ⟪u, v⟫_{L²} + γ ⟪∇u, ∇v⟫_{L²}` and
  `L(v) = ⟪p̃_n, v⟫_{L²}`, the exact Gâteaux derivative / Euler–Lagrange variational equivalence
  (`proposition2_h1_variational_iff`), unique `W^{1,2}(Ω)` minimizer existence via Lax–Milgram
  (`proposition2_h1_unique_minimizer`), global `W^{2,2}(Ω)` regularity and homogeneous Neumann PDE
  satisfaction `(I - γ Δ) P̃_n = p̃_n`, `∂P̃_n/∂n|_{∂Ω} = 0` for both bounded `C^{1,1}` domains
  (`proposition2_h2_regularity_c11`) and arbitrary bounded convex domains
  (`proposition2_h2_regularity_convex`), continuous resolvent representation via
  `EllipticPDE.neumannResolventW22OfConvex` (`proposition2_convex_resolvent`), and the
  descent-direction inequality `\eqref{eqn3.16}` (`sobolev_regularized_descent_nonpos`).
* **Algorithm 1 (`lihunleu25.tex:554-566`) & Section 4 (`\eqref{eqn4.1}`–`\eqref{eqn4.3}`)**:
  the iterative MLSM state (`MLSMState`), Step 8 un-reinitialized gradient update
  (`mlsmPreReinitPhi`, `mlsmGradientStep`), Step 9 reinitialization step (`mlsmReinitStep`) and
  composed outer update (`mlsmStep`) with interface preservation
  (`mlsmReinitStep_levelInterface_eq`, `mlsmStep_levelInterface_eq`), the computational rectangle
  `Ω = (-1, 1) × (0, 2)` (`tomographyDomain2D`), the initial level-set functions
  (`example1InitialPhi` `\eqref{eqn4.1}`, `example4InitialPhi` `\eqref{eqn4.2}`–`\eqref{eqn4.3}`
  with full `multilayerLevelSet`, interface, and sublevel characterizations), a joint non-vacuity
  setup theorem (`joint_nonvacuity_tomography_setup`), and a strict negative-descent witness
  (`joint_nonvacuity_tomography_strict_descent`).

## Source correspondence

* `lihunleu25.tex`:
  * `\eqref{penal1}`–`\eqref{penal10}` (lines 437–487): `levelTube`, `levelTube_eq_openTube`,
    `levelTube_def`, `mem_levelTube_iff`, `levelInterface_subset_levelTube`, `unionLevelTube`,
    `unionLevelTube_def`, `mem_unionLevelTube_iff`, `pairwise_disjoint_levelTube`,
    `totalRegularizedObjective`, `normalizedGradDiv`, `tubeCurvaturePenaltyGrad`,
    `simplifiedLaplacianPenaltyGrad`, `norm_gradient_mul_normalizedGradDiv_eq_laplacian`,
    `tubeCurvaturePenaltyGrad_eq_simplified`.
  * `\eqref{eqn3.15}`, Proposition 2, `\eqref{eqn3.16}` (lines 488–548): `sobolevRegEnergy`,
    `sobolevRegEnergy_def`, `sobolevRegForm`, `sobolevRegForm_apply`,
    `sobolevRegForm_eq_smul_neumannForm`, `sobolevRegForm_bounded`, `isCoercive_sobolevRegForm`,
    `sobolevRegForcing`, `sobolevRegForcing_apply`, `sobolevRegForcing_bounded`,
    `sobolevRegEnergy_expansion`, `hasDerivAt_sobolevRegEnergy`,
    `sobolevRegEnergy_gateaux_zero_iff`, `isGlobalMinimizer_sobolevRegEnergy_iff`,
    `proposition2_h1_variational_iff`, `proposition2_h1_unique_minimizer`,
    `proposition2_h2_regularity_c11`, `proposition2_h2_regularity_convex`,
    `proposition2_convex_resolvent`, `sobolev_regularized_descent_nonpos`.
  * Algorithm 1 & Section 4 (lines 554–566, 627–641, 740–758): `MLSMState`, `mlsmPreReinitPhi`,
    `mlsmGradientStep`, `mlsmReinitStep`, `mlsmReinitStep_levelInterface_eq`, `mlsmStep`,
    `mlsmStep_levelInterface_eq`, `tomographyDomain2D`, `example1InitialPhi`,
    `example1InitialPhi_isEikonalOn`, `example4InitialPhi`,
    `example4InitialPhi_eq_multilayerLevelSet`, `example4_zero_levelInterface_iff`,
    `example4_half_levelInterface_iff`, `example4_zero_sublevelSet_iff`,
    `example4_half_sublevelSet_iff`, `joint_nonvacuity_tomography_setup`,
    `joint_nonvacuity_tomography_strict_descent`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_16413

open MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 3.3.2: Interface arc-length / area penalization on narrow tubes
(`\eqref{penal1}`–`\eqref{penal10}`) -/

/-- Narrow-band tube `{x | |φ(x) - i_n| < τ̂}` around the `i_n`-level set, defined via
`EuclideanGeometry.openTube`. -/
def levelTube {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (τ_hat : ℝ) (n : Fin N) :
    Set α :=
  EuclideanGeometry.openTube (fun x ↦ φ x - lvl n) τ_hat

/-- Expresses `levelTube` directly as `EuclideanGeometry.openTube`. -/
theorem levelTube_eq_openTube {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (τ_hat : ℝ)
    (n : Fin N) :
    levelTube φ lvl τ_hat n = EuclideanGeometry.openTube (fun x ↦ φ x - lvl n) τ_hat := by rfl

/-- Set-comprehension unfolding identity for `levelTube`. -/
theorem levelTube_def {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (τ_hat : ℝ)
    (n : Fin N) :
    levelTube φ lvl τ_hat n = {x | |φ x - lvl n| < τ_hat} := by
  rw [levelTube_eq_openTube]
  exact EuclideanGeometry.openTube_def _ _

/-- Pointwise membership characterization for `levelTube`. -/
@[simp]
theorem mem_levelTube_iff {α : Type*} {N : ℕ} {φ : α → ℝ} {lvl : Fin N → ℝ} {τ_hat : ℝ}
    {n : Fin N} {x : α} :
    x ∈ levelTube φ lvl τ_hat n ↔ |φ x - lvl n| < τ_hat := by
  rw [levelTube_eq_openTube]
  exact EuclideanGeometry.mem_openTube_iff

/-- Every level interface `{x | φ(x) = i_n}` is contained in `levelTube φ lvl τ_hat n` when
`0 < τ_hat`. -/
theorem levelInterface_subset_levelTube {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ)
    {τ_hat : ℝ} (hτ : 0 < τ_hat) (n : Fin N) :
    levelInterface φ lvl n ⊆ levelTube φ lvl τ_hat n := by
  intro x hx
  rw [mem_levelTube_iff, mem_levelInterface_iff.mp hx, sub_self, abs_zero]
  exact hτ

/-- Union of narrow-band tubes `⋃_{n=0}^{N-1} levelTube φ lvl τ_hat n`. -/
def unionLevelTube {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (τ_hat : ℝ) : Set α :=
  ⋃ n : Fin N, levelTube φ lvl τ_hat n

/-- Unfolding identity for `unionLevelTube`. -/
theorem unionLevelTube_def {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (τ_hat : ℝ) :
    unionLevelTube φ lvl τ_hat = ⋃ n : Fin N, levelTube φ lvl τ_hat n := by rfl

/-- Pointwise membership characterization for `unionLevelTube`. -/
@[simp]
theorem mem_unionLevelTube_iff {α : Type*} {N : ℕ} {φ : α → ℝ} {lvl : Fin N → ℝ} {τ_hat : ℝ}
    {x : α} :
    x ∈ unionLevelTube φ lvl τ_hat ↔ ∃ n : Fin N, |φ x - lvl n| < τ_hat := by
  simp [unionLevelTube_def]

/-- Pairwise disjointness of the narrow-band tubes `levelTube φ lvl τ_hat n` whenever `lvl` is an
arithmetic progression with step `Δi` and `τ_hat ≤ Δi / 2`. -/
theorem pairwise_disjoint_levelTube {α : Type*} {N : ℕ} {lvl : Fin N → ℝ} {Δi τ_hat : ℝ}
    (harith : ArithmeticLevels lvl Δi) (hτ : τ_hat ≤ Δi / 2) (φ : α → ℝ) :
    Pairwise (Function.onFun Disjoint (levelTube φ lvl τ_hat)) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  simp only [mem_levelTube_iff, abs_lt] at hxa hxb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · linarith [harith.gap_ge hlt]
  · linarith [harith.gap_ge hgt]

/-- Total regularized objective `E + γ_φ E_r`. -/
def totalRegularizedObjective (E Er γ_φ : ℝ) : ℝ :=
  E + γ_φ * Er

/-- Unfolding identity for `totalRegularizedObjective`. -/
theorem totalRegularizedObjective_def (E Er γ_φ : ℝ) :
    totalRegularizedObjective E Er γ_φ = E + γ_φ * Er := by rfl

/-- Mean-curvature divergence `∇·(∇φ / ‖∇φ‖)` of the normalized gradient field. -/
def normalizedGradDiv {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.PDE.divVec (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) x

/-- Unfolding identity for `normalizedGradDiv`. -/
theorem normalizedGradDiv_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    normalizedGradDiv φ x = TauCeti.PDE.divVec (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) x := by
  rfl

/-- Exact curvature tube-penalized gradient
`gradE_phi - γ_φ χ(T_{τ̂}) ‖∇φ‖ ∇·(∇φ / ‖∇φ‖)`. -/
def tubeCurvaturePenaltyGrad {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lvl : Fin N → ℝ) (τ_hat γ_φ : ℝ) (gradE_phi : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gradE_phi x -
    γ_φ * (unionLevelTube φ lvl τ_hat).indicator (fun _ ↦ (1 : ℝ)) x *
      (‖gradient φ x‖ * normalizedGradDiv φ x)

/-- Unfolding identity for `tubeCurvaturePenaltyGrad`. -/
theorem tubeCurvaturePenaltyGrad_def {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lvl : Fin N → ℝ) (τ_hat γ_φ : ℝ) (gradE_phi : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tubeCurvaturePenaltyGrad φ lvl τ_hat γ_φ gradE_phi x =
      gradE_phi x -
        γ_φ * (unionLevelTube φ lvl τ_hat).indicator (fun _ ↦ (1 : ℝ)) x *
          (‖gradient φ x‖ * normalizedGradDiv φ x) := by rfl

/-- Simplified Laplacian tube-penalized gradient `gradE_phi - γ_φ χ(T_{τ̂}) Δφ`. -/
def simplifiedLaplacianPenaltyGrad {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lvl : Fin N → ℝ) (τ_hat γ_φ : ℝ) (gradE_phi : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gradE_phi x -
    γ_φ * (unionLevelTube φ lvl τ_hat).indicator (fun _ ↦ (1 : ℝ)) x * Laplacian.laplacian φ x

/-- Unfolding identity for `simplifiedLaplacianPenaltyGrad`. -/
theorem simplifiedLaplacianPenaltyGrad_def {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lvl : Fin N → ℝ) (τ_hat γ_φ : ℝ) (gradE_phi : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplifiedLaplacianPenaltyGrad φ lvl τ_hat γ_φ gradE_phi x =
      gradE_phi x -
        γ_φ * (unionLevelTube φ lvl τ_hat).indicator (fun _ ↦ (1 : ℝ)) x *
          Laplacian.laplacian φ x := by rfl

/-- Whenever `φ` is `C²` at `x` and eikonal (`‖∇φ‖ = 1`) on an open neighborhood `U` of `x`,
`‖∇φ(x)‖ ∇·(∇φ / ‖∇φ‖)(x) = Δφ(x)`. -/
theorem norm_gradient_mul_normalizedGradDiv_eq_laplacian {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hU : IsOpen U) (hxU : x ∈ U)
    (heik : EuclideanGeometry.IsEikonalOn φ U) (hφ : ContDiffAt ℝ 2 φ x) :
    ‖gradient φ x‖ * normalizedGradDiv φ x = Laplacian.laplacian φ x := by
  have hev : (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) =ᶠ[𝓝 x] gradient φ := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    have hnorm1 : ‖gradient φ y‖ = 1 := (EuclideanGeometry.isEikonalOn_iff.mp heik).2 y hy
    rw [hnorm1, inv_one, one_smul]
  have hgrad_diff : DifferentiableAt ℝ (gradient φ) x :=
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.contDiffAt.comp x
      (hφ.fderiv_right (m := 1) (by norm_num)))).differentiableAt one_ne_zero
  have hnorm_grad_diff : DifferentiableAt ℝ (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) x :=
    hgrad_diff.congr_of_eventuallyEq hev
  have hdiv : normalizedGradDiv φ x = TauCeti.PDE.divVec (gradient φ) x := by
    rw [normalizedGradDiv_def, TauCeti.PDE.divVec_eq_sum_single hnorm_grad_diff,
      TauCeti.PDE.divVec_eq_sum_single hgrad_diff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev_i : (fun y ↦ (‖gradient φ y‖⁻¹ • gradient φ y) i) =ᶠ[𝓝 x] fun y ↦ gradient φ y i :=
      hev.mono fun y hy ↦ congrFun (congrArg WithLp.ofLp hy) i
    rw [hev_i.fderiv_eq]
  rw [hdiv, TauCeti.PDE.divVec_gradient_eq_laplacian hφ,
    (EuclideanGeometry.isEikonalOn_iff.mp heik).2 x hxU, one_mul]

/-- Exact equivalence between the curvature tube penalty gradient and the simplified Laplacian
tube penalty gradient at any point `x` around which `φ` is `C²` and eikonal. -/
theorem tubeCurvaturePenaltyGrad_eq_simplified {d N : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (lvl : Fin N → ℝ) (τ_hat γ_φ : ℝ)
    (gradE_phi : EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (hxU : x ∈ U) (heik : EuclideanGeometry.IsEikonalOn φ U)
    (hφ : ContDiffAt ℝ 2 φ x) :
    tubeCurvaturePenaltyGrad φ lvl τ_hat γ_φ gradE_phi x =
      simplifiedLaplacianPenaltyGrad φ lvl τ_hat γ_φ gradE_phi x := by
  rw [tubeCurvaturePenaltyGrad_def, simplifiedLaplacianPenaltyGrad_def,
    norm_gradient_mul_normalizedGradDiv_eq_laplacian hU hxU heik hφ]

/-! ### Section 3.3.3: Sobolev regularization of `p_n`
(`\eqref{eqn3.15}`, Proposition 2, `\eqref{eqn3.16}`) -/

section SobolevSmoothing

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Sobolev regularization functional `J(u) = ‖u - p̃‖_{L²(Ω)}² + γ ‖∇u‖_{L²(Ω)}²` on
`W^{1,2}(Ω)`. -/
def sobolevRegEnergy (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (γ : ℝ) (u : W1p volume Ω 2) : ℝ :=
  ‖W1p.value u - p_tilde‖ ^ 2 + γ * ‖W1p.gradient u‖ ^ 2

/-- Unfolding identity for `sobolevRegEnergy`. -/
theorem sobolevRegEnergy_def
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (γ : ℝ) (u : W1p volume Ω 2) :
    sobolevRegEnergy p_tilde γ u = ‖W1p.value u - p_tilde‖ ^ 2 + γ * ‖W1p.gradient u‖ ^ 2 := by
  rfl

/-- Regularization bilinear form `a(u, v) = ⟪u, v⟫_{L²(Ω)} + γ ⟪∇u, ∇v⟫_{L²(Ω)}` on
`W^{1,2}(Ω)`. -/
def sobolevRegForm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (γ : ℝ) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).bilinearComp
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) +
    γ • (innerSL ℝ (E := Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).bilinearComp
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))

/-- Pointwise evaluation of `sobolevRegForm` in terms of `L²` inner products. -/
@[simp]
theorem sobolevRegForm_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (u v : W1p volume Ω 2) :
    sobolevRegForm Ω γ u v =
      ⟪W1p.value u, W1p.value v⟫_ℝ + γ * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  simp [sobolevRegForm]

/-- For `γ ≠ 0`, `sobolevRegForm Ω γ` coincides with `γ • neumannForm Ω γ⁻¹`. -/
theorem sobolevRegForm_eq_smul_neumannForm (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {γ : ℝ} (hγ : γ ≠ 0) :
    sobolevRegForm Ω γ = γ • neumannForm Ω γ⁻¹ := by
  ext u v
  simp only [sobolevRegForm_apply, smul_apply, neumannForm_apply, smul_eq_mul]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hγ, one_mul, add_comm]

/-- Boundedness `|a(u, v)| ≤ (1 + γ) ‖u‖_{H¹} ‖v‖_{H¹}` for `0 ≤ γ`. -/
theorem sobolevRegForm_bounded {γ : ℝ} (hγ : 0 ≤ γ) (u v : W1p volume Ω 2) :
    |sobolevRegForm Ω γ u v| ≤ (1 + γ) * ‖u‖ * ‖v‖ := by
  rw [sobolevRegForm_apply]
  have hv_u : ‖W1p.value u‖ ≤ ‖u‖ := W1p.norm_value_le u
  have hv_v : ‖W1p.value v‖ ≤ ‖v‖ := W1p.norm_value_le v
  have hg_u : ‖W1p.gradient u‖ ≤ ‖u‖ := W1p.norm_gradient_le u
  have hg_v : ‖W1p.gradient v‖ ≤ ‖v‖ := W1p.norm_gradient_le v
  calc |⟪W1p.value u, W1p.value v⟫_ℝ + γ * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ|
      ≤ |⟪W1p.value u, W1p.value v⟫_ℝ| + |γ * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ| :=
        abs_add_le _ _
    _ = |⟪W1p.value u, W1p.value v⟫_ℝ| + γ * |⟪W1p.gradient u, W1p.gradient v⟫_ℝ| := by
        rw [abs_mul, abs_of_nonneg hγ]
    _ ≤ ‖W1p.value u‖ * ‖W1p.value v‖ + γ * (‖W1p.gradient u‖ * ‖W1p.gradient v‖) :=
        add_le_add (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hγ)
    _ ≤ ‖u‖ * ‖v‖ + γ * (‖u‖ * ‖v‖) :=
        add_le_add (mul_le_mul hv_u hv_v (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hg_u hg_v (norm_nonneg _) (norm_nonneg _)) hγ)
    _ = (1 + γ) * ‖u‖ * ‖v‖ := by ring

/-- Coercivity `a(u, u) ≥ min(1, γ) ‖u‖_{H¹}²` for `γ > 0`. -/
theorem isCoercive_sobolevRegForm (Ω : Opens (EuclideanSpace ℝ (Fin d))) {γ : ℝ} (hγ : 0 < γ) :
    IsCoercive (sobolevRegForm Ω γ) := by
  refine ⟨min 1 γ, lt_min one_pos hγ, fun u ↦ ?_⟩
  rw [sobolevRegForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    mul_assoc, ← sq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  nlinarith [min_le_left 1 γ, min_le_right 1 γ, sq_nonneg ‖W1p.value u‖,
    sq_nonneg ‖W1p.gradient u‖]

/-- Continuous linear functional `L(v) = ⟪p̃, v⟫_{L²(Ω)}` on `W^{1,2}(Ω)`. -/
def sobolevRegForcing
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrongDual ℝ (W1p volume Ω 2) :=
  ((innerSL ℝ) p_tilde).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

/-- Pointwise evaluation of `sobolevRegForcing`. -/
@[simp]
theorem sobolevRegForcing_apply
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : W1p volume Ω 2) :
    sobolevRegForcing p_tilde v = ⟪p_tilde, W1p.value v⟫_ℝ := by
  simp [sobolevRegForcing]

/-- Boundedness `|L(v)| ≤ ‖p̃‖_{L²} ‖v‖_{H¹}`. -/
theorem sobolevRegForcing_bounded
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : W1p volume Ω 2) :
    |sobolevRegForcing p_tilde v| ≤ ‖p_tilde‖ * ‖v‖ := by
  rw [sobolevRegForcing_apply]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (W1p.norm_value_le v) (norm_nonneg _))

/-- Quadratic expansion of `J(u + ε v) - J(u)` along any perturbation `v ∈ W^{1,2}(Ω)`. -/
theorem sobolevRegEnergy_expansion
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (γ : ℝ) (u v : W1p volume Ω 2) (ε : ℝ) :
    sobolevRegEnergy p_tilde γ (u + ε • v) - sobolevRegEnergy p_tilde γ u =
      2 * ε * (sobolevRegForm Ω γ u v - sobolevRegForcing p_tilde v) +
        ε ^ 2 * sobolevRegForm Ω γ v v := by
  simp only [sobolevRegEnergy_def, sobolevRegForm_apply, sobolevRegForcing_apply]
  have hval : W1p.value (u + ε • v) - p_tilde = (W1p.value u - p_tilde) + ε • W1p.value v := by
    rw [← W1p.valueL_apply, map_add, map_smul, W1p.valueL_apply, W1p.valueL_apply]
    abel
  have hgrad : W1p.gradient (u + ε • v) = W1p.gradient u + ε • W1p.gradient v := by
    rw [← W1p.gradientL_apply, map_add, map_smul, W1p.gradientL_apply, W1p.gradientL_apply]
  rw [hval, hgrad, norm_add_sq_real, norm_add_sq_real,
    real_inner_smul_right, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, inner_sub_left,
    real_inner_comm (W1p.value v) p_tilde,
    real_inner_self_eq_norm_sq (W1p.value v),
    real_inner_self_eq_norm_sq (W1p.gradient v)]
  ring

/-- Gâteaux derivative of `ε ↦ J(u + ε v)` at `ε = 0`. -/
theorem hasDerivAt_sobolevRegEnergy
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (γ : ℝ) (u v : W1p volume Ω 2) :
    HasDerivAt (fun ε : ℝ ↦ sobolevRegEnergy p_tilde γ (u + ε • v))
      (2 * (sobolevRegForm Ω γ u v - sobolevRegForcing p_tilde v)) 0 := by
  set c := sobolevRegForm Ω γ u v - sobolevRegForcing p_tilde v
  set q := sobolevRegForm Ω γ v v
  have hd1 : HasDerivAt (fun ε : ℝ ↦ 2 * ε * c) (2 * c) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul_const (2 * c)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv
      (one_mul (2 * c))
    dsimp only [id_eq]
    ring
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * q) 0 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const q
    refine h.congr_deriv ?_
    norm_num
  have hsum : HasDerivAt (fun ε : ℝ ↦ sobolevRegEnergy p_tilde γ u + (2 * ε * c + ε ^ 2 * q))
      (2 * c) 0 := by
    refine (((hd1.add hd2).const_add (sobolevRegEnergy p_tilde γ u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦
    eq_add_of_sub_eq' (sobolevRegEnergy_expansion p_tilde γ u v ε))

/-- Euler–Lagrange stationarity equivalence `d/dε J(u + ε v)|_{ε=0} = 0 ↔ a(u, v) = L(v)`. -/
theorem sobolevRegEnergy_gateaux_zero_iff
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (γ : ℝ) (u v : W1p volume Ω 2) :
    deriv (fun ε : ℝ ↦ sobolevRegEnergy p_tilde γ (u + ε • v)) 0 = 0 ↔
      sobolevRegForm Ω γ u v = sobolevRegForcing p_tilde v := by
  rw [(hasDerivAt_sobolevRegEnergy p_tilde γ u v).deriv]
  constructor
  · intro h; linarith
  · intro h; rw [h, sub_self, mul_zero]

/-- Global minimization equivalence on `W^{1,2}(Ω)`: for `γ > 0`, `u` minimizes `J` globally
over `W^{1,2}(Ω)` if and only if `a(u, v) = L(v)` for all `v ∈ W^{1,2}(Ω)`. -/
theorem isGlobalMinimizer_sobolevRegEnergy_iff
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {γ : ℝ} (hγ : 0 < γ) (u : W1p volume Ω 2) :
    (∀ w : W1p volume Ω 2, sobolevRegEnergy p_tilde γ u ≤ sobolevRegEnergy p_tilde γ w) ↔
      ∀ v : W1p volume Ω 2, sobolevRegForm Ω γ u v = sobolevRegForcing p_tilde v := by
  constructor
  · intro hmin v
    rw [← sobolevRegEnergy_gateaux_zero_iff p_tilde γ u v]
    have hloc : IsLocalMin (fun ε : ℝ ↦ sobolevRegEnergy p_tilde γ (u + ε • v)) 0 :=
      Filter.Eventually.of_forall fun ε ↦ by simpa using hmin (u + ε • v)
    exact hloc.deriv_eq_zero
  · intro hel w
    have hexp := sobolevRegEnergy_expansion p_tilde γ u (w - u) 1
    have huw : u + (1 : ℝ) • (w - u) = w := by rw [one_smul, add_sub_cancel]
    have hsub : sobolevRegForm Ω γ u (w - u) - sobolevRegForcing p_tilde (w - u) = 0 :=
      sub_eq_zero.mpr (hel (w - u))
    have hexp' : sobolevRegEnergy p_tilde γ w - sobolevRegEnergy p_tilde γ u =
        sobolevRegForm Ω γ (w - u) (w - u) := by
      rw [huw, hsub] at hexp
      simp only [mul_zero, zero_add, one_pow, one_mul] at hexp
      exact hexp
    have hnonneg : 0 ≤ sobolevRegForm Ω γ (w - u) (w - u) := by
      rw [sobolevRegForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hγ.le (sq_nonneg _))
    linarith

/-- Variational equivalence linking global minimization of the Sobolev regularization energy,
vanishing of all directional Gâteaux derivatives, and the integral Euler–Lagrange equation. -/
theorem proposition2_h1_variational_iff
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {γ : ℝ} (hγ : 0 < γ) (u : W1p volume Ω 2) :
    ((∀ w : W1p volume Ω 2, sobolevRegEnergy p_tilde γ u ≤ sobolevRegEnergy p_tilde γ w) ↔
      (∀ v : W1p volume Ω 2, deriv (fun ε : ℝ ↦ sobolevRegEnergy p_tilde γ (u + ε • v)) 0 = 0)) ∧
    ((∀ v : W1p volume Ω 2, deriv (fun ε : ℝ ↦ sobolevRegEnergy p_tilde γ (u + ε • v)) 0 = 0) ↔
      ∀ v : W1p volume Ω 2,
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (W1p.value u x - p_tilde x) * W1p.value v x) +
          γ * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) = 0) := by
  have h1 : (∀ w : W1p volume Ω 2, sobolevRegEnergy p_tilde γ u ≤ sobolevRegEnergy p_tilde γ w) ↔
      ∀ v : W1p volume Ω 2, deriv (fun ε : ℝ ↦ sobolevRegEnergy p_tilde γ (u + ε • v)) 0 = 0 := by
    rw [isGlobalMinimizer_sobolevRegEnergy_iff p_tilde hγ u]
    exact forall_congr' fun v ↦ (sobolevRegEnergy_gateaux_zero_iff p_tilde γ u v).symm
  have h2 : (∀ v : W1p volume Ω 2,
        deriv (fun ε : ℝ ↦ sobolevRegEnergy p_tilde γ (u + ε • v)) 0 = 0) ↔
      ∀ v : W1p volume Ω 2,
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (W1p.value u x - p_tilde x) * W1p.value v x) +
          γ * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) = 0 := by
    refine forall_congr' fun v ↦ ?_
    rw [sobolevRegEnergy_gateaux_zero_iff, sobolevRegForm_apply, sobolevRegForcing_apply]
    have hL1 : ⟪W1p.value u, W1p.value v⟫_ℝ - ⟪p_tilde, W1p.value v⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (W1p.value u x - p_tilde x) * W1p.value v x := by
      rw [← inner_sub_left, L2.inner_def]
      have hsub := Lp.coeFn_sub (W1p.value u) p_tilde
      refine integral_congr_ae (hsub.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have hL2 : ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ :=
      L2.inner_def _ _
    rw [← hL1, ← hL2]
    constructor <;> intro h <;> linarith
  exact ⟨h1, h2⟩

/-- Existence and uniqueness of the `W^{1,2}(Ω)` global minimizer of the Sobolev regularization
energy for every `p̃ ∈ L²(Ω)` and `γ > 0`. -/
theorem proposition2_h1_unique_minimizer
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃! u : W1p volume Ω 2,
      ∀ w : W1p volume Ω 2, sobolevRegEnergy p_tilde γ u ≤ sobolevRegEnergy p_tilde γ w := by
  obtain ⟨u, hu_eq, hu_uniq⟩ :=
    (isCoercive_sobolevRegForm Ω hγ).existsUnique_forall_eq (sobolevRegForcing p_tilde)
  exact ⟨u, (isGlobalMinimizer_sobolevRegEnergy_iff p_tilde hγ u).2 hu_eq,
    fun v hv ↦ hu_uniq v ((isGlobalMinimizer_sobolevRegEnergy_iff p_tilde hγ v).1 hv)⟩

private lemma sobolevRegForm_eq_for_shiftedLaplacian
    {γ : ℝ} (hγ : 0 < γ)
    {p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {U : Wkp volume Ω 2 2} (hN : IsNeumannH2 U)
    (hpde : (1 : ℝ) • Wkp.value 2 U - γ • wkpWeakLaplacian U = p_tilde)
    (v : W1p volume Ω 2) :
    sobolevRegForm Ω γ (Wkp.firstOrder 1 U) v = sobolevRegForcing p_tilde v := by
  have hiff := (isNeumannH2_and_shiftedLaplacian_eq_iff one_pos hγ p_tilde U).1 ⟨hN, hpde⟩ v
  have hvalU : Wkp.value (1 + 1) U = Wkp.value 2 U := rfl
  rw [sobolevRegForm_apply, sobolevRegForcing_apply, L2.inner_def, L2.inner_def, L2.inner_def,
    Wkp.value_firstOrder 1 U, hvalU]
  have hL1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪Wkp.value 2 U x, W1p.value v x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 2 U x * W1p.value v x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [RCLike.inner_apply, mul_comm])
  have hR : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪p_tilde x, W1p.value v x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), p_tilde x * W1p.value v x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [RCLike.inner_apply, mul_comm])
  rw [hL1, hR]
  linarith

/-- Global `W^{2,2}(Ω)` regularity and homogeneous Neumann PDE characterization of the Sobolev
regularization minimizer on any bounded `C^{1,1}` domain (`d ≥ 1`). -/
theorem proposition2_h2_regularity_c11 {hd : 0 < d}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃! U : Wkp volume Ω 2 2,
      IsNeumannH2 U ∧
      (1 : ℝ) • Wkp.value 2 U - γ • wkpWeakLaplacian U = p_tilde ∧
      ∀ w : W1p volume Ω 2,
        sobolevRegEnergy p_tilde γ (Wkp.firstOrder 1 U) ≤ sobolevRegEnergy p_tilde γ w := by
  obtain ⟨U, ⟨hN, hpde⟩, hU_uniq⟩ :=
    hΩ.existsUnique_neumann_shiftedLaplacian one_pos hγ p_tilde
  have hvar : ∀ v : W1p volume Ω 2,
      sobolevRegForm Ω γ (Wkp.firstOrder 1 U) v = sobolevRegForcing p_tilde v :=
    sobolevRegForm_eq_for_shiftedLaplacian hγ hN hpde
  refine ⟨U, ⟨hN, hpde, (isGlobalMinimizer_sobolevRegEnergy_iff p_tilde hγ _).2 hvar⟩, ?_⟩
  rintro V ⟨hVN, hVpde, _⟩
  exact hU_uniq V ⟨hVN, hVpde⟩

/-- Global `W^{2,2}(Ω)` regularity and homogeneous Neumann PDE characterization of the Sobolev
regularization minimizer on any bounded nonempty open convex domain (including rectangular
computational domains with corners). -/
theorem proposition2_h2_regularity_convex
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃! U : Wkp volume Ω 2 2,
      IsNeumannH2 U ∧
      (1 : ℝ) • Wkp.value 2 U - γ • wkpWeakLaplacian U = p_tilde ∧
      ∀ w : W1p volume Ω 2,
        sobolevRegEnergy p_tilde γ (Wkp.firstOrder 1 U) ≤ sobolevRegEnergy p_tilde γ w := by
  obtain ⟨U, ⟨hN, hpde⟩, hU_uniq⟩ :=
    EllipticPDE.existsUnique_neumann_shiftedLaplacian_of_convex
      hΩ_conv hΩ_bdd hΩ_ne one_pos hγ p_tilde
  have hvar : ∀ v : W1p volume Ω 2,
      sobolevRegForm Ω γ (Wkp.firstOrder 1 U) v = sobolevRegForcing p_tilde v :=
    sobolevRegForm_eq_for_shiftedLaplacian hγ hN hpde
  refine ⟨U, ⟨hN, hpde, (isGlobalMinimizer_sobolevRegEnergy_iff p_tilde hγ _).2 hvar⟩, ?_⟩
  rintro V ⟨hVN, hVpde, _⟩
  exact hU_uniq V ⟨hVN, hVpde⟩

/-- Continuous linear solution operator `(I - γ Δ)⁻¹ : L²(Ω) →L[ℝ] W^{2,2}(Ω)` on bounded
nonempty open convex domains, realized via `EllipticPDE.neumannResolventW22OfConvex`. -/
theorem proposition2_convex_resolvent
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {γ : ℝ} (hγ : 0 < γ) :
    let U : Wkp volume Ω 2 2 :=
      EllipticPDE.neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne (inv_pos.mpr hγ) (γ⁻¹ • p_tilde)
    IsNeumannH2 U ∧
    (1 : ℝ) • Wkp.value 2 U - γ • wkpWeakLaplacian U = p_tilde ∧
    ∀ w : W1p volume Ω 2,
      sobolevRegEnergy p_tilde γ (Wkp.firstOrder 1 U) ≤ sobolevRegEnergy p_tilde γ w := by
  intro U
  have hN : IsNeumannH2 U :=
    EllipticPDE.isNeumannH2_neumannResolventW22OfConvex
      hΩ_conv hΩ_bdd hΩ_ne (inv_pos.mpr hγ) (γ⁻¹ • p_tilde)
  have hres :=
    EllipticPDE.smul_value_sub_wkpWeakLaplacian_neumannResolventW22OfConvex
      hΩ_conv hΩ_bdd hΩ_ne (inv_pos.mpr hγ) (γ⁻¹ • p_tilde)
  have hpde : (1 : ℝ) • Wkp.value 2 U - γ • wkpWeakLaplacian U = p_tilde := by
    have hmul := congrArg (γ • ·) hres
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul] at hmul
    simpa only [one_smul] using hmul
  have hvar : ∀ v : W1p volume Ω 2,
      sobolevRegForm Ω γ (Wkp.firstOrder 1 U) v = sobolevRegForcing p_tilde v :=
    sobolevRegForm_eq_for_shiftedLaplacian hγ hN hpde
  exact ⟨hN, hpde, (isGlobalMinimizer_sobolevRegEnergy_iff p_tilde hγ _).2 hvar⟩

/-- Descent-direction identity and nonpositivity: for `ε ≥ 0`, `γ > 0`, and `U ∈ W^{2,2}(Ω)`
solving `(I - γ Δ) U = p̃` with homogeneous Neumann boundary condition `IsNeumannH2 U`,
`-ε ∫_Ω p̃ U = -ε (∫_Ω |U|² + γ ∫_Ω ‖∇U‖²) ≤ 0`. -/
theorem sobolev_regularized_descent_nonpos
    {p_tilde : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {U : Wkp volume Ω 2 2} {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hN : IsNeumannH2 U)
    (hpde : (1 : ℝ) • Wkp.value 2 U - γ • wkpWeakLaplacian U = p_tilde) :
    (-ε * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), p_tilde x * Wkp.value 2 U x) =
      -ε * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 2 U x ^ 2) +
        γ * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖W1p.gradient (Wkp.firstOrder 1 U) x‖ ^ 2)) ∧
    (-ε * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), p_tilde x * Wkp.value 2 U x) ≤ 0 := by
  have hgreen := hN.green_identity (Wkp.firstOrder 1 U)
  have hvalU : Wkp.value (1 + 1) U = Wkp.value 2 U := rfl
  rw [Wkp.value_firstOrder 1 U, hvalU] at hgreen
  have hpde_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      p_tilde x * Wkp.value 2 U x =
        Wkp.value 2 U x ^ 2 + γ * ((-wkpWeakLaplacian U x) * Wkp.value 2 U x) := by
    have hsub := Lp.coeFn_sub ((1 : ℝ) • Wkp.value 2 U) (γ • wkpWeakLaplacian U)
    have h1 := Lp.coeFn_smul (1 : ℝ) (Wkp.value 2 U)
    have h2 := Lp.coeFn_smul γ (wkpWeakLaplacian U)
    rw [hpde] at hsub
    filter_upwards [hsub, h1, h2] with x hx h1x h2x
    rw [hx, Pi.sub_apply, h1x, h2x, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, one_mul]
    ring
  have hI1 : Integrable (fun x ↦ Wkp.value 2 U x ^ 2) (volume.restrict (Ω : Set _)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (Wkp.value 2 U)).norm.integrable_sq
  have hI2 : Integrable (fun x ↦ γ * ((-wkpWeakLaplacian U x) * Wkp.value 2 U x))
      (volume.restrict (Ω : Set _)) :=
    (((Lp.memLp (wkpWeakLaplacian U)).neg).integrable_mul (Lp.memLp (Wkp.value 2 U))).const_mul γ
  have hint_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), p_tilde x * Wkp.value 2 U x) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 2 U x ^ 2) +
        γ * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖W1p.gradient (Wkp.firstOrder 1 U) x‖ ^ 2) := by
    rw [integral_congr_ae hpde_ae, integral_add hI1 hI2, integral_const_mul, hgreen]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
  refine ⟨?_, ?_⟩
  · rw [hint_eq]
  · rw [hint_eq]
    have h1 : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 2 U x ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖W1p.gradient (Wkp.firstOrder 1 U) x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε)
      (add_nonneg h1 (mul_nonneg hγ.le h2))

end SobolevSmoothing

/-! ### Algorithm 1 and Section 4 concrete computational setup
(Algorithm 1 `lihunleu25.tex:554-566`, `\eqref{eqn4.1}`–`\eqref{eqn4.3}`) -/

/-- State `(φ, p_0, …, p_N)` of the multilayer level-set tomography iteration. -/
structure MLSMState (d N : ℕ) where
  /-- Multilayer level-set function `φ`. -/
  φ : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Phase slowness jump parameters `(p_0, …, p_N)`. -/
  p : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ

/-- Un-reinitialized level-set function `φ^{new} = φ + ε φ̃` produced by the gradient update. -/
def mlsmPreReinitPhi {d N : ℕ} (state : MLSMState d N) (ε : ℝ)
    (phi_tilde : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  state.φ x + ε * phi_tilde x

/-- Unfolding identity for `mlsmPreReinitPhi`. -/
theorem mlsmPreReinitPhi_def {d N : ℕ} (state : MLSMState d N) (ε : ℝ)
    (phi_tilde : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mlsmPreReinitPhi state ε phi_tilde x = state.φ x + ε * phi_tilde x := by rfl

/-- Gradient descent update step `(φ, p) ↦ (φ + ε φ̃, p + ε P̃)` prior to reinitialization. -/
def mlsmGradientStep {d N : ℕ} (state : MLSMState d N) (ε : ℝ)
    (phi_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_tilde : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ) : MLSMState d N where
  φ := mlsmPreReinitPhi state ε phi_tilde
  p := fun n x ↦ state.p n x + ε * P_tilde n x

/-- Level-set field of `mlsmGradientStep`. -/
@[simp]
theorem mlsmGradientStep_phi {d N : ℕ} (state : MLSMState d N) (ε : ℝ)
    (phi_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_tilde : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    (mlsmGradientStep state ε phi_tilde P_tilde).φ = mlsmPreReinitPhi state ε phi_tilde := by rfl

/-- Parameter field of `mlsmGradientStep`. -/
@[simp]
theorem mlsmGradientStep_p {d N : ℕ} (state : MLSMState d N) (ε : ℝ)
    (phi_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_tilde : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    (mlsmGradientStep state ε phi_tilde P_tilde).p n x = state.p n x + ε * P_tilde n x := by rfl

/-- Multilayer reinitialization step assembling `reinitializeMultilayer` from steady-state signed
distance fields `ψ_reinit` while preserving `state.p`. -/
def mlsmReinitStep {d N : ℕ} (hN : 0 < N) (lvl : Fin N → ℝ) (Δi : ℝ)
    (ψ_reinit : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (state : MLSMState d N) : MLSMState d N where
  φ := reinitializeMultilayer hN lvl Δi ψ_reinit
  p := state.p

/-- Level-set field of `mlsmReinitStep`. -/
@[simp]
theorem mlsmReinitStep_phi {d N : ℕ} (hN : 0 < N) (lvl : Fin N → ℝ) (Δi : ℝ)
    (ψ_reinit : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (state : MLSMState d N) :
    (mlsmReinitStep hN lvl Δi ψ_reinit state).φ = reinitializeMultilayer hN lvl Δi ψ_reinit := by
  rfl

/-- Parameter field of `mlsmReinitStep`. -/
@[simp]
theorem mlsmReinitStep_p {d N : ℕ} (hN : 0 < N) (lvl : Fin N → ℝ) (Δi : ℝ)
    (ψ_reinit : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (state : MLSMState d N) :
    (mlsmReinitStep hN lvl Δi ψ_reinit state).p = state.p := by rfl

/-- Reinitialization preserves every `i_n`-level interface whenever `ψ_reinit` forms a
`ReinitSignedFields` system for `state.φ` and `lvl` is an arithmetic sequence with step `Δi`. -/
theorem mlsmReinitStep_levelInterface_eq {d N : ℕ} (hN : 0 < N) {lvl : Fin N → ℝ} {Δi : ℝ}
    (harith : ArithmeticLevels lvl Δi)
    {U : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {ψ_reinit : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (state : MLSMState d N)
    (hReinit : ReinitSignedFields state.φ lvl U ψ_reinit) (n : Fin N) :
    levelInterface (mlsmReinitStep hN lvl Δi ψ_reinit state).φ lvl n =
      levelInterface state.φ lvl n :=
  reinitializeMultilayer_levelInterface_eq hN harith hReinit.zero_iff n

/-- Single outer iteration combining the gradient descent update (`mlsmGradientStep`) with
multilayer reinitialization (`mlsmReinitStep`) driven by `reinitFields`. -/
def mlsmStep {d N : ℕ} (hN : 0 < N) (lvl : Fin N → ℝ) (Δi ε : ℝ)
    (state : MLSMState d N) (phi_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_tilde : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (reinitFields : (EuclideanSpace ℝ (Fin d) → ℝ) → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    MLSMState d N :=
  let gradState := mlsmGradientStep state ε phi_tilde P_tilde
  mlsmReinitStep hN lvl Δi (reinitFields gradState.φ) gradState

/-- Parameter update identity for `mlsmStep`. -/
@[simp]
theorem mlsmStep_p_eq {d N : ℕ} (hN : 0 < N) (lvl : Fin N → ℝ) (Δi ε : ℝ)
    (state : MLSMState d N) (phi_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_tilde : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (reinitFields : (EuclideanSpace ℝ (Fin d) → ℝ) → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : Fin (N + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    (mlsmStep hN lvl Δi ε state phi_tilde P_tilde reinitFields).p n x =
      state.p n x + ε * P_tilde n x := by rfl

/-- Every `i_n`-level interface of `mlsmStep` agrees with the un-reinitialized gradient update
`mlsmPreReinitPhi` whenever `reinitFields` satisfies `ReinitSignedFields` on
`mlsmPreReinitPhi state ε phi_tilde`. -/
theorem mlsmStep_levelInterface_eq {d N : ℕ} (hN : 0 < N) {lvl : Fin N → ℝ} {Δi : ℝ}
    (harith : ArithmeticLevels lvl Δi) (ε : ℝ) (state : MLSMState d N)
    (phi_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_tilde : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (reinitFields : (EuclideanSpace ℝ (Fin d) → ℝ) → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hReinit : ReinitSignedFields (mlsmPreReinitPhi state ε phi_tilde) lvl U
      (reinitFields (mlsmPreReinitPhi state ε phi_tilde)))
    (n : Fin N) :
    levelInterface (mlsmStep hN lvl Δi ε state phi_tilde P_tilde reinitFields).φ lvl n =
      levelInterface (mlsmPreReinitPhi state ε phi_tilde) lvl n :=
  mlsmReinitStep_levelInterface_eq hN harith (mlsmGradientStep state ε phi_tilde P_tilde)
    hReinit n

/-- Computational domain `Ω = (-1, 1) × (0, 2)` in `ℝ²`. -/
def tomographyDomain2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.openBox ![-1, 0] ![1, 2]

/-- Unfolding identity for `tomographyDomain2D`. -/
theorem tomographyDomain2D_def :
    tomographyDomain2D = FiniteElement.openBox ![-1, 0] ![1, 2] := by rfl

/-- Concentric-circle initial level-set function `φ_0(x, z) = √(x² + (z - 1)²) - 3 / 10`. -/
def example1InitialPhi (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (p 0 ^ 2 + (p 1 - 1) ^ 2) - 3 / 10

/-- Unfolding identity for `example1InitialPhi`. -/
theorem example1InitialPhi_def (p : EuclideanSpace ℝ (Fin 2)) :
    example1InitialPhi p = Real.sqrt (p 0 ^ 2 + (p 1 - 1) ^ 2) - 3 / 10 := by rfl

/-- Identification of `example1InitialPhi` as the shifted distance `‖p - (0, 1)‖ - 3 / 10`. -/
theorem example1InitialPhi_eq_norm_sub (p : EuclideanSpace ℝ (Fin 2)) :
    example1InitialPhi p = ‖p - WithLp.toLp 2 ![0, 1]‖ - 3 / 10 := by
  rw [example1InitialPhi_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- `example1InitialPhi` is `C²` (in fact `C^∞`) at every point `p ≠ (0, 1)`. -/
theorem example1InitialPhi_contDiffAt {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ WithLp.toLp 2 ![0, 1]) :
    ContDiffAt ℝ 2 example1InitialPhi p := by
  have heq : example1InitialPhi =
      fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - WithLp.toLp 2 ![0, 1]‖ - 3 / 10 :=
    funext example1InitialPhi_eq_norm_sub
  rw [heq]
  have hne : p - WithLp.toLp 2 ![0, 1] ≠ 0 := sub_ne_zero.mpr hp
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
      (p - WithLp.toLp 2 ![0, 1]) :=
    (contDiffAt_norm ℝ hne).of_le le_top
  have hsub : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q - WithLp.toLp 2 ![0, 1]) p :=
    (contDiff_id.sub contDiff_const).contDiffAt
  exact (hnorm.comp p hsub).sub contDiffAt_const

/-- `example1InitialPhi` satisfies the eikonal identity `‖∇φ‖ = 1` on `{ (0, 1) }ᶜ`. -/
theorem example1InitialPhi_isEikonalOn :
    EuclideanGeometry.IsEikonalOn example1InitialPhi ({WithLp.toLp 2 ![0, 1]}ᶜ) := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have heq : example1InitialPhi = fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - c‖ - 3 / 10 :=
    funext example1InitialPhi_eq_norm_sub
  have hgrad : ∀ q : EuclideanSpace ℝ (Fin 2), q ≠ c →
      HasGradientAt example1InitialPhi (‖q - c‖⁻¹ • (q - c)) q := by
    intro q hq
    have hqc : q - c ≠ 0 := sub_ne_zero.mpr hq
    have hpos : 0 < ‖q - c‖ := norm_pos_iff.mpr hqc
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - c)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q :=
      (hasFDerivAt_id q).sub_const c
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2)
        (2 • innerSL ℝ (q - c)) q := by
      simpa only [ContinuousLinearMap.comp_id] using hsub.norm_sq
    have hsqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ √(‖y - c‖ ^ 2))
        ((1 / (2 * √(‖q - c‖ ^ 2))) • (2 • innerSL ℝ (q - c))) q :=
      (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt q hsq
    have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖)
        (‖q - c‖⁻¹ • innerSL ℝ (q - c)) q := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ √(‖y - c‖ ^ 2)) = fun y ↦ ‖y - c‖ from
        funext fun y ↦ Real.sqrt_sq (norm_nonneg (y - c))] at hsqrt
      convert hsqrt using 1
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Real.sqrt_sq hpos.le]
      field_simp [hpos.ne']
    have hdual : HasFDerivAt example1InitialPhi
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (‖q - c‖⁻¹ • (q - c))) q := by
      rw [heq]
      convert hnorm.sub_const (3 / 10 : ℝ) using 1
      ext v
      simp
    exact hasGradientAt_iff_hasFDerivAt.mpr hdual
  rw [EuclideanGeometry.isEikonalOn_iff]
  refine ⟨fun q hq ↦ (hgrad q hq).differentiableAt.differentiableWithinAt, fun q hq ↦ ?_⟩
  rw [(hgrad q hq).gradient, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq))]

/-- Signed distance `d_0(x, z) = √((x + 1/2)² + (z - 1)²) - 1/5` to the left disk of radius
`1 / 5` centered at `(-1 / 2, 1)`. -/
def example4d0 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5

/-- Unfolding identity for `example4d0`. -/
theorem example4d0_def (p : EuclideanSpace ℝ (Fin 2)) :
    example4d0 p = Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5 := by rfl

/-- Reversed-sign distance `d_1(x, z) = 1/5 - √((x - 1/2)² + (z - 1)²)` to the right disk of
radius `1 / 5` centered at `(1 / 2, 1)`. -/
def example4d1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2)

/-- Unfolding identity for `example4d1`. -/
theorem example4d1_def (p : EuclideanSpace ℝ (Fin 2)) :
    example4d1 p = 1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2) := by rfl

/-- Two-disjoint-disk initial multilayer level-set function on `ℝ²` with levels `0` and `1 / 2`
and spacing `1 / 2`. -/
def example4InitialPhi (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if |example4d0 p| < |example4d1 p| then
    clampHalfStep (1 / 2) (example4d0 p)
  else
    1 / 2 + clampHalfStep (1 / 2) (example4d1 p)

/-- Unfolding identity for `example4InitialPhi`. -/
theorem example4InitialPhi_def (p : EuclideanSpace ℝ (Fin 2)) :
    example4InitialPhi p =
      if |example4d0 p| < |example4d1 p| then
        clampHalfStep (1 / 2) (example4d0 p)
      else
        1 / 2 + clampHalfStep (1 / 2) (example4d1 p) := by rfl

/-- Identification of `example4InitialPhi` as a two-layer `multilayerLevelSet` with
`lvl = ![0, 1 / 2]`, `Δi = 1 / 2`, and `d = ![example4d0, example4d1]`. -/
theorem example4InitialPhi_eq_multilayerLevelSet (p : EuclideanSpace ℝ (Fin 2)) :
    example4InitialPhi p =
      multilayerLevelSet (N := 2) (by omega) ![0, 1 / 2] (1 / 2) ![example4d0, example4d1] p := by
  rw [← reinitializeMultilayer_def, reinitializeMultilayer_two]
  simp [example4InitialPhi_def]

private lemma example4_radii_triangle (p : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) +
      Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2) := by
  let c0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 1]
  let c1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
  have h0 : ‖p - c0‖ = Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [c0, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    ring_nf
  have h1 : ‖p - c1‖ = Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [c1, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  have hdist : ‖c0 - c1‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [c0, c1, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    norm_num
  have htri : ‖c0 - c1‖ ≤ ‖p - c0‖ + ‖p - c1‖ := by
    calc ‖c0 - c1‖ = ‖(p - c1) - (p - c0)‖ := by congr 1; abel
      _ ≤ ‖p - c1‖ + ‖p - c0‖ := norm_sub_le _ _
      _ = ‖p - c0‖ + ‖p - c1‖ := add_comm _ _
  linarith

/-- Zero-level interface characterization for `example4InitialPhi`:
`φ_0(x, z) = 0 ↔ √((x + 1/2)² + (z - 1)²) = 1/5`. -/
theorem example4_zero_levelInterface_iff (p : EuclideanSpace ℝ (Fin 2)) :
    example4InitialPhi p = 0 ↔ Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) = 1 / 5 := by
  rw [example4InitialPhi_def]
  have hΔ : (0 : ℝ) < 1 / 2 := by norm_num
  split_ifs with hlt
  · rw [clampHalfStep_eq_zero_iff hΔ, example4d0_def, sub_eq_zero]
  · simp only [example4d0_def, example4d1_def] at hlt ⊢
    constructor
    · intro h0
      have hcl := clampHalfStep_mem_Icc hΔ.le
        (1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2))
      linarith [hcl.1]
    · intro hr
      exfalso
      have htri := example4_radii_triangle p
      have hd1 : 3 / 5 ≤ Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5 := by linarith
      have habs0 : |Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5| = 0 := by
        rw [hr, sub_self, abs_zero]
      have habs1 : 3 / 5 ≤ |1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2)| := by
        rw [abs_sub_comm]
        exact hd1.trans (le_abs_self _)
      linarith

/-- Half-level interface characterization for `example4InitialPhi`:
`φ_0(x, z) = 1/2 ↔ √((x - 1/2)² + (z - 1)²) = 1/5`. -/
theorem example4_half_levelInterface_iff (p : EuclideanSpace ℝ (Fin 2)) :
    example4InitialPhi p = 1 / 2 ↔ Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2) = 1 / 5 := by
  rw [example4InitialPhi_def]
  have hΔ : (0 : ℝ) < 1 / 2 := by norm_num
  split_ifs with hlt
  · simp only [example4d0_def, example4d1_def] at hlt ⊢
    constructor
    · intro h1
      have hcl := clampHalfStep_mem_Icc hΔ.le
        (Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5)
      linarith [hcl.2]
    · intro hr
      exfalso
      have habs1 : |1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2)| = 0 := by
        rw [hr, sub_self, abs_zero]
      linarith [abs_nonneg (Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5)]
  · rw [example4d1_def]
    constructor
    · intro h1
      have hcl : clampHalfStep (1 / 2)
          (1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2)) = 0 := by linarith
      rw [clampHalfStep_eq_zero_iff hΔ] at hcl
      linarith
    · intro hr
      rw [hr, sub_self, (clampHalfStep_eq_zero_iff hΔ).mpr rfl, add_zero]

/-- Zero-sublevel characterization for `example4InitialPhi`:
`φ_0(x, z) < 0 ↔ √((x + 1/2)² + (z - 1)²) < 1/5`. -/
theorem example4_zero_sublevelSet_iff (p : EuclideanSpace ℝ (Fin 2)) :
    example4InitialPhi p < 0 ↔ Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) < 1 / 5 := by
  rw [example4InitialPhi_def]
  have hΔ : (0 : ℝ) < 1 / 2 := by norm_num
  split_ifs with hlt
  · rw [clampHalfStep_lt_zero_iff hΔ, example4d0_def, sub_lt_zero]
  · simp only [example4d0_def, example4d1_def] at hlt ⊢
    constructor
    · intro h0
      have hcl := clampHalfStep_mem_Icc hΔ.le
        (1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2))
      linarith [hcl.1]
    · intro hr
      exfalso
      have htri := example4_radii_triangle p
      have habs0 : |Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5| ≤ 1 / 5 := by
        rw [abs_le]
        exact ⟨by linarith [Real.sqrt_nonneg ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2)], by linarith⟩
      have hd1 : 3 / 5 < Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5 := by linarith
      have habs1 : 3 / 5 < |1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2)| := by
        rw [abs_sub_comm]
        exact hd1.trans_le (le_abs_self _)
      linarith

/-- Half-sublevel characterization for `example4InitialPhi`:
`φ_0(x, z) < 1/2 ↔ 1/5 < √((x - 1/2)² + (z - 1)²)`. -/
theorem example4_half_sublevelSet_iff (p : EuclideanSpace ℝ (Fin 2)) :
    example4InitialPhi p < 1 / 2 ↔ 1 / 5 < Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2) := by
  rw [example4InitialPhi_def]
  have hΔ : (0 : ℝ) < 1 / 2 := by norm_num
  split_ifs with hlt
  · simp only [example4d0_def, example4d1_def] at hlt ⊢
    constructor
    · intro _
      by_contra hle
      push Not at hle
      have htri := example4_radii_triangle p
      have habs1 : |1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2)| ≤ 1 / 5 := by
        rw [abs_le]
        exact ⟨by linarith, by linarith [Real.sqrt_nonneg ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2)]⟩
      have hd0 : 3 / 5 ≤ Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5 := by linarith
      have habs0 : 3 / 5 ≤ |Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5| :=
        hd0.trans (le_abs_self _)
      linarith
    · intro _
      have hcl := clampHalfStep_mem_Icc hΔ.le
        (Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) - 1 / 5)
      linarith [hcl.2]
  · rw [example4d1_def]
    constructor
    · intro h1
      have hcl : clampHalfStep (1 / 2)
          (1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2)) < 0 := by linarith
      rw [clampHalfStep_lt_zero_iff hΔ] at hcl
      linarith
    · intro hr
      have hcl : clampHalfStep (1 / 2)
          (1 / 5 - Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2)) < 0 :=
        (clampHalfStep_lt_zero_iff hΔ).mpr (by linarith)
      linarith

/-- Joint non-vacuity witness on the rectangular domain `Ω = (-1, 1) × (0, 2)`: simultaneously
verifies domain convexity/boundedness/nonemptiness, disjointness of narrow-band tubes, concentric
and disjoint-disk initial interfaces, curvature-vs-Laplacian tube gradient equivalence on
`example1InitialPhi`, unique `W^{2,2}(Ω)` Sobolev smoothing solvability, nonpositive descent
direction, and interface preservation across the outer iteration step. -/
theorem joint_nonvacuity_tomography_setup
    (p_tilde : Lp ℝ 2 (volume.restrict
      (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    Convex ℝ (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Bornology.IsBounded (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
    Disjoint (levelTube example1InitialPhi ![0, 1 / 2] (3 / 100) 0)
      (levelTube example1InitialPhi ![0, 1 / 2] (3 / 100) 1) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      example1InitialPhi p = 0 ↔ Real.sqrt (p 0 ^ 2 + (p 1 - 1) ^ 2) = 3 / 10) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      example1InitialPhi p = 1 / 2 ↔ Real.sqrt (p 0 ^ 2 + (p 1 - 1) ^ 2) = 4 / 5) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      example4InitialPhi p = 0 ↔ Real.sqrt ((p 0 + 1 / 2) ^ 2 + (p 1 - 1) ^ 2) = 1 / 5) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      example4InitialPhi p = 1 / 2 ↔ Real.sqrt ((p 0 - 1 / 2) ^ 2 + (p 1 - 1) ^ 2) = 1 / 5) ∧
    (∀ (γ_φ : ℝ) (gradE_phi : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)),
      p ≠ WithLp.toLp 2 ![0, 1] →
        tubeCurvaturePenaltyGrad example1InitialPhi ![0, 1 / 2] (3 / 100) γ_φ gradE_phi p =
          simplifiedLaplacianPenaltyGrad example1InitialPhi ![0, 1 / 2] (3 / 100) γ_φ
            gradE_phi p) ∧
    ∃! U : Wkp volume tomographyDomain2D 2 2,
      IsNeumannH2 U ∧
      (1 : ℝ) • Wkp.value 2 U - (1 : ℝ) • wkpWeakLaplacian U = p_tilde ∧
      (-(2 / 1000 : ℝ) *
        ∫ x in (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))),
          p_tilde x * Wkp.value 2 U x) ≤ 0 ∧
      (let state₀ : MLSMState 2 2 :=
          ⟨example1InitialPhi, fun k _ ↦ paramsFromSlowness ![1 / 2, 1, 2] k⟩
       let phi_tilde : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1
       let P_tilde : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ Wkp.value 2 U
       let reinitFields : (EuclideanSpace ℝ (Fin 2) → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
         fun φ n q ↦ φ q - (![0, 1 / 2] : Fin 2 → ℝ) n
       let gradState := mlsmGradientStep state₀ (2 / 1000) phi_tilde P_tilde
       let nextState := mlsmStep (by omega) ![0, 1 / 2] (1 / 2) (2 / 1000)
         state₀ phi_tilde P_tilde reinitFields
       (∀ k : Fin 3, ∀ x : EuclideanSpace ℝ (Fin 2),
         gradState.p k x = state₀.p k x + (2 / 1000 : ℝ) * Wkp.value 2 U x) ∧
       (∀ n : Fin 2,
         levelInterface nextState.φ ![0, 1 / 2] n =
           levelInterface gradState.φ ![0, 1 / 2] n)) := by
  have hconv := FiniteElement.convex_openBox (![-1, 0] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)
  have hbdd := FiniteElement.isBounded_openBox (![-1, 0] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)
  have hne := FiniteElement.nonempty_openBox (a := (![-1, 0] : Fin 2 → ℝ))
    (b := (![1, 2] : Fin 2 → ℝ)) fun i ↦ by fin_cases i <;> norm_num
  have harith : ArithmeticLevels (![0, 1 / 2] : Fin 2 → ℝ) (1 / 2) := by
    rw [arithmeticLevels_def]
    refine ⟨by norm_num, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    norm_num
  have hdisj := pairwise_disjoint_levelTube harith (by norm_num : (3 / 100 : ℝ) ≤ (1 / 2) / 2)
    example1InitialPhi (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨U, ⟨hN, hpde, _⟩, huniq⟩ :=
    proposition2_h2_regularity_convex hconv hbdd hne p_tilde one_pos
  have hdesc : (-(2 / 1000 : ℝ) *
      ∫ x in (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))),
        p_tilde x * Wkp.value 2 U x) ≤ 0 :=
    (sobolev_regularized_descent_nonpos one_pos (by norm_num : (0 : ℝ) ≤ 2 / 1000) hN hpde).2
  let state₀ : MLSMState 2 2 :=
    ⟨example1InitialPhi, fun k _ ↦ paramsFromSlowness ![1 / 2, 1, 2] k⟩
  let phi_tilde : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1
  let P_tilde : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ Wkp.value 2 U
  let reinitFields : (EuclideanSpace ℝ (Fin 2) → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun φ n q ↦ φ q - (![0, 1 / 2] : Fin 2 → ℝ) n
  let gradState := mlsmGradientStep state₀ (2 / 1000) phi_tilde P_tilde
  have hpre_eik : EuclideanGeometry.IsEikonalOn gradState.φ ({WithLp.toLp 2 ![0, 1]}ᶜ) := by
    have heq_sub : gradState.φ = fun q ↦ example1InitialPhi q - (2 / 1000 : ℝ) := by
      ext q
      change state₀.φ q + (2 / 1000 : ℝ) * (-1) = example1InitialPhi q - (2 / 1000 : ℝ)
      ring
    have hgrad_sub : ∀ q ∈ ({WithLp.toLp 2 ![0, 1]}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
        gradient gradState.φ q = gradient example1InitialPhi q := fun q hq ↦ by
      have hdq : DifferentiableAt ℝ example1InitialPhi q :=
        (EuclideanGeometry.isEikonalOn_iff.mp example1InitialPhi_isEikonalOn).1.differentiableAt
          (isOpen_compl_singleton.mem_nhds hq)
      rw [heq_sub]
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        (hdq.hasGradientAt.sub_const (2 / 1000 : ℝ))).gradient
    have hdiff_sub : DifferentiableOn ℝ gradState.φ ({WithLp.toLp 2 ![0, 1]}ᶜ) := by
      rw [heq_sub]
      exact (EuclideanGeometry.isEikonalOn_iff.mp
        example1InitialPhi_isEikonalOn).1.sub_const _
    rw [EuclideanGeometry.isEikonalOn_iff]
    refine ⟨hdiff_sub, fun q hq ↦ ?_⟩
    rw [hgrad_sub q hq]
    exact (EuclideanGeometry.isEikonalOn_iff.mp example1InitialPhi_isEikonalOn).2 q hq
  have hreinit : ReinitSignedFields (mlsmPreReinitPhi state₀ (2 / 1000) phi_tilde)
      ![0, 1 / 2] (fun _ ↦ {WithLp.toLp 2 ![0, 1]}ᶜ)
      (reinitFields (mlsmPreReinitPhi state₀ (2 / 1000) phi_tilde)) :=
    { isOpen_tube := fun _ ↦ isOpen_compl_singleton
      interface_subset := fun n q hq ↦ by
        rw [mem_compl_singleton_iff]
        intro hqc
        rw [mem_levelInterface_iff] at hq
        have hval : mlsmPreReinitPhi state₀ (2 / 1000) phi_tilde (WithLp.toLp 2 ![0, 1]) =
            -(3 / 10 : ℝ) - 2 / 1000 := by
          rw [mlsmPreReinitPhi_def]
          change example1InitialPhi (WithLp.toLp 2 ![0, 1]) + (2 / 1000 : ℝ) * (-1) = _
          rw [example1InitialPhi_eq_norm_sub, sub_self, norm_zero]
          ring
        rw [hqc, hval] at hq
        fin_cases n <;> norm_num at hq
      zero_iff := fun n q ↦ by simp [reinitFields, sub_eq_zero]
      pos_iff := fun n q ↦ by simp [reinitFields, sub_pos]
      neg_iff := fun n q ↦ by simp [reinitFields, sub_neg]
      eikonal_on := fun n ↦ by
        have hdiff_n : DifferentiableOn ℝ
            (fun q ↦ mlsmPreReinitPhi state₀ (2 / 1000) phi_tilde q - (![0, 1 / 2] : Fin 2 → ℝ) n)
            ({WithLp.toLp 2 ![0, 1]}ᶜ) :=
          (EuclideanGeometry.isEikonalOn_iff.mp hpre_eik).1.sub_const _
        rw [EuclideanGeometry.isEikonalOn_iff]
        refine ⟨hdiff_n, fun q hq ↦ ?_⟩
        have hdq : DifferentiableAt ℝ gradState.φ q :=
          (EuclideanGeometry.isEikonalOn_iff.mp hpre_eik).1.differentiableAt
            (isOpen_compl_singleton.mem_nhds hq)
        have hgn : gradient
            (fun y ↦ mlsmPreReinitPhi state₀ (2 / 1000) phi_tilde y -
              (![0, 1 / 2] : Fin 2 → ℝ) n) q =
            gradient gradState.φ q :=
          (hasGradientAt_iff_hasFDerivAt.mpr
            (hdq.hasGradientAt.sub_const ((![0, 1 / 2] : Fin 2 → ℝ) n))).gradient
        rw [hgn]
        exact (EuclideanGeometry.isEikonalOn_iff.mp hpre_eik).2 q hq }
  refine ⟨hconv, hbdd, hne, hdisj, ?_, ?_, example4_zero_levelInterface_iff,
    example4_half_levelInterface_iff, ?_, U, ⟨hN, hpde, hdesc, fun _ _ ↦ rfl, ?_⟩, ?_⟩
  · intro p; rw [example1InitialPhi_def]; constructor <;> intro h <;> linarith
  · intro p; rw [example1InitialPhi_def]; constructor <;> intro h <;> linarith
  · intro γ_φ gradE_phi p hp
    exact tubeCurvaturePenaltyGrad_eq_simplified ![0, 1 / 2] (3 / 100) γ_φ gradE_phi
      isOpen_compl_singleton hp example1InitialPhi_isEikonalOn
      (example1InitialPhi_contDiffAt hp)
  · intro n
    exact mlsmStep_levelInterface_eq (by omega) harith (2 / 1000) state₀ phi_tilde P_tilde
      reinitFields hreinit n
  · rintro V ⟨hVN, hVpde, _⟩
    exact huniq V ⟨hVN, hVpde,
      (isGlobalMinimizer_sobolevRegEnergy_iff p_tilde one_pos _).2
        (sobolevRegForm_eq_for_shiftedLaplacian one_pos hVN hVpde)⟩

/-- Non-degenerate strict-descent witness on `Ω = (-1, 1) × (0, 2)`: for the nonzero unit
forcing `p̃ ≡ 1 ∈ L²(Ω)` and `ε = 2 / 1000`, the unique `W^{2,2}(Ω)` Neumann solution `U` of
`(I - Δ) U = 1` satisfies `-ε ∫_Ω p̃ U = -(1 / 125) < 0`. -/
theorem joint_nonvacuity_tomography_strict_descent :
    let hfin : IsFiniteMeasure
        (volume.restrict (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by
        rw [Measure.restrict_apply_univ, tomographyDomain2D_def]
        exact (FiniteElement.volume_openBox_ne_top _ _).lt_top⟩
    let p_tilde : Lp ℝ 2 (volume.restrict
        (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
      @Lp.const _ ℝ _ 2 _ _ hfin (1 : ℝ)
    ∃ U : Wkp volume tomographyDomain2D 2 2,
      IsNeumannH2 U ∧
      (1 : ℝ) • Wkp.value 2 U - (1 : ℝ) • wkpWeakLaplacian U = p_tilde ∧
      (-(2 / 1000 : ℝ) *
        ∫ x in (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))),
          p_tilde x * Wkp.value 2 U x) = -(1 / 125 : ℝ) ∧
      (-(2 / 1000 : ℝ) *
        ∫ x in (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))),
          p_tilde x * Wkp.value 2 U x) < 0 := by
  have hfin : IsFiniteMeasure
      (volume.restrict (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ, tomographyDomain2D_def]
      exact (FiniteElement.volume_openBox_ne_top _ _).lt_top⟩
  let p_tilde : Lp ℝ 2 (volume.restrict
      (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    @Lp.const _ ℝ _ 2 _ _ hfin (1 : ℝ)
  have hconv : Convex ℝ (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [tomographyDomain2D_def]
    exact FiniteElement.convex_openBox _ _
  have hbdd : Bornology.IsBounded (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [tomographyDomain2D_def]
    exact FiniteElement.isBounded_openBox _ _
  have hne : (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    rw [tomographyDomain2D_def]
    exact FiniteElement.nonempty_openBox fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨U, ⟨hN, hpde, _⟩, _⟩ :=
    proposition2_h2_regularity_convex hconv hbdd hne p_tilde one_pos
  let v1 : W1p volume tomographyDomain2D 2 :=
    @W1p.const _ _ _ volume tomographyDomain2D 2 _ _ _ _ _ _ hfin (1 : ℝ)
  have hv1_val : W1p.value v1 = p_tilde :=
    @W1p.value_const _ _ _ volume tomographyDomain2D 2 _ _ _ _ _ _ hfin (1 : ℝ)
  have hvar := sobolevRegForm_eq_for_shiftedLaplacian one_pos hN hpde v1
  have hgrad1 : W1p.gradient v1 = 0 :=
    @W1p.gradient_const _ _ _ volume tomographyDomain2D 2 _ _ _ _ _ _ hfin (1 : ℝ)
  rw [sobolevRegForm_apply, hgrad1, inner_zero_right, mul_zero, add_zero,
    sobolevRegForcing_apply, hv1_val, Wkp.value_firstOrder 1 U] at hvar
  have hvalU : Wkp.value (1 + 1) U = Wkp.value 2 U := rfl
  rw [hvalU] at hvar
  have hint_eq : (∫ x in (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))),
      p_tilde x * Wkp.value 2 U x) = ⟪p_tilde, p_tilde⟫_ℝ := by
    have hL : (∫ x in (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))),
        p_tilde x * Wkp.value 2 U x) = ⟪Wkp.value 2 U, p_tilde⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
      simp [RCLike.inner_apply, mul_comm]
    rw [hL, hvar]
  have hvol : volume (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))) = (4 : ℝ≥0∞) := by
    rw [tomographyDomain2D_def, FiniteElement.volume_openBox, Fin.prod_univ_two]
    norm_num
  have hnorm_sq : ⟪p_tilde, p_tilde⟫_ℝ = (4 : ℝ) := by
    rw [L2.inner_def]
    have hcongr : ∫ x in (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪p_tilde x, p_tilde x⟫_ℝ =
        ∫ _x in (tomographyDomain2D : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) := by
      refine integral_congr_ae ((Lp.coeFn_const 2 _ (1 : ℝ)).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx]
      norm_num
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hvol]
    norm_num
  refine ⟨U, hN, hpde, ?_, ?_⟩
  · rw [hint_eq, hnorm_sq]; norm_num
  · rw [hint_eq, hnorm_sq]; norm_num

end Papers.arxiv_2510_16413
