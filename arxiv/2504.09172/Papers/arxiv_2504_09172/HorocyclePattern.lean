module
/- Source paper attribution (adapted work):
   Adapted in Lean 4 from Zhiwen Xiong, Xu Xu, https://arxiv.org/abs/2504.09172 (v1, (c) 2025
   authors, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/), without warranties; no
   author endorsement implied (see README.md). -/
public import Papers.arxiv_2504_09172.Defs
public import Papers.arxiv_2504_09172.HorocycleTriangle

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Surface-Level Type `(0, 0, δ)` Horocycle Circle Patterns and Curvature Flows

This module formalizes the global surface theory (Sections 4.2, 4.3, and 5, together with the
type `(0, 0, δ)` parts of Section 1) of Zhiwen Xiong and Xu Xu, *Generalized circle patterns on
surfaces with cusps*, arXiv:2504.09172 (`20250412.tex`), for
generalized hyperbolic circle patterns of type `(0, 0, δ)` on cellularly decomposed surfaces.

Because each single-triangle generalized horocycle angle satisfies $\beta_i = -\frac{1}{2} s(\theta)
u_i = s(\theta) e^{-r_i}$, the surface-level combinatorial curvature decouples diagonally across
faces:
$$K_f(u) = -A_f u_f, \qquad K_f(r) = 2 A_f e^{-r_f}, \qquad
  A_f = \sum_{e < f} s(\theta(e)) > 0.$$
Consequently, the curvature Jacobian $\Delta = \partial K / \partial u = \mathrm{diag}(-A_f)$ is
symmetric and strictly negative definite, the surface potential $\mathcal{E}(u)$ is strictly convex,
the negative curvature map $-K : (-\infty, 0)^F \to (-\infty, 0)^F$ is a global homeomorphism (and
smooth diffeomorphism), and both the combinatorial Ricci flow and combinatorial Calabi flow admit
global forward solutions converging exponentially fast for all initial data if and only if the
prescribed curvature satisfies $\hat{K}_f > 0$ for every face $f \in F$.

## Main declarations

- `GeneralizedCirclePattern.horoFaceScale`, `GeneralizedCirclePattern.horoCurvatureU`,
  `GeneralizedCirclePattern.horoCurvature`, `GeneralizedCirclePattern.horoPotentialU`,
  `GeneralizedCirclePattern.horoLaplacianU`: surface face scale $A_f$, combinatorial curvatures
  $K(u)$ and $K(r)$, variational potential $\mathcal{E}(u)$, and discrete Laplace matrix $\Delta$.
- `GeneralizedCirclePattern.isSymm_horoLaplacianU`,
  `GeneralizedCirclePattern.dotProduct_mulVec_horoLaplacianU_neg`,
  `GeneralizedCirclePattern.hasFDerivAt_horoCurvatureU`,
  `GeneralizedCirclePattern.hasFDerivAt_horoPotentialU`,
  `GeneralizedCirclePattern.strictConvexOn_horoPotentialU`: global symmetry and strict negative
  definiteness of $\Delta = \partial K / \partial u$, together with smoothness and strict convexity
  of $\mathcal{E}(u)$.
- `GeneralizedCirclePattern.horoEquilibriumU`, `GeneralizedCirclePattern.horoEquilibriumR`,
  `GeneralizedCirclePattern.horoNegCurvatureCLE`,
  `GeneralizedCirclePattern.horoNegCurvatureHomeomorph`,
  `GeneralizedCirclePattern.existsUnique_horoCurvatureU_iff`,
  `GeneralizedCirclePattern.existsUnique_horoCurvature_iff`: global homeomorphism on
  $(-\infty, 0)^F$ and necessary and sufficient condition $\hat{K} \in \mathbb{R}_{>0}^F$ for
  existence and uniqueness of type `(0, 0, δ)` generalized circle patterns.
- `GeneralizedCirclePattern.horoRicciEnergyU`, `GeneralizedCirclePattern.horoCalabiEnergyU`,
  `GeneralizedCirclePattern.horoRicciFlowU`, `GeneralizedCirclePattern.horoCalabiFlowU`,
  `GeneralizedCirclePattern.horoRicciFlowR`, `GeneralizedCirclePattern.horoCalabiFlowR`:
  modified Ricci potential $\tilde{\mathcal{E}}(u)$, Calabi energy $\mathcal{C}(u)$, and
  combinatorial Ricci and Calabi flows in $u$- and $r$-coordinates, together with monotonicity of
  both $\tilde{\mathcal{E}}$ and $\mathcal{C}$ along both flows.
- `GeneralizedCirclePattern.horoRicciFlowU_global_conv_iff`,
  `GeneralizedCirclePattern.horoCalabiFlowU_global_conv_iff`,
  `GeneralizedCirclePattern.horoRicciFlowR_global_conv_iff`,
  `GeneralizedCirclePattern.horoCalabiFlowR_global_conv_iff`,
  `GeneralizedCirclePattern.horoFlowsR_global_conv_iff`,
  `GeneralizedCirclePattern.horoRicciFlowU_prescribed_conv_iff`,
  `GeneralizedCirclePattern.horoCalabiFlowU_prescribed_conv_iff`,
  `GeneralizedCirclePattern.horoRicciFlowR_prescribed_conv_iff`,
  `GeneralizedCirclePattern.horoCalabiFlowR_prescribed_conv_iff`,
  `GeneralizedCirclePattern.horoFlowsR_prescribed_conv_iff`: global forward existence, uniqueness,
  and uniform prescribed-curvature exponential convergence characterizations in $u$- and
  $r$-coordinates for arbitrary $\hat{K} : F \to \mathbb{R}$.
- Concrete positive and non-positive curvature witnesses on `twoFaceSurface` for `δ = 1, 0, -1`.

## Source correspondence

- `\label{Lem: matrix negative 1}` (Lemma 4.1, global surface part, lines 750–768):
  `isSymm_horoLaplacianU`, `dotProduct_mulVec_horoLaplacianU_neg`, `hasFDerivAt_horoCurvatureU`,
  `hasFDerivAt_horoPotentialU`, `strictConvexOn_univ_horoPotentialU`,
  `strictConvexOn_horoPotentialU`.
- `\label{thm of existence}` (Theorem 1.3(2), lines 172–179) and `\label{existence 1}`
  (Theorem 4.3, lines 834–848): `horoNegCurvatureHomeomorph`, `existsUnique_horoCurvatureU_iff`,
  `existsUnique_horoCurvature_iff`.
- `\label{defn of comb flows}`, `\label{Eq: CRF}`, `\label{Eq: CCF}` (Definition 1.4 for `ε = 0`,
  lines 187–202) and `\label{flow:u1}`, `\label{flow:u2}` (Section 5, lines 851–911):
  `horoRicciEnergyU`, `horoCalabiEnergyU`, `horoRicciFlowU`, `horoCalabiFlowU`, `horoRicciFlowR`,
  `horoCalabiFlowR`, `horoRicciFlowR_apply`, `horoCalabiFlowR_apply`, and energy monotonicity
  theorems.
- `\label{Thm: CRF}` (Theorem 5.1, lines 866–870): `horoRicciFlowU_global_conv_iff`,
  `horoRicciFlowU_prescribed_conv_iff`.
- `\label{Thm: CCF}` (Theorem 5.2, lines 913–958): `horoCalabiFlowU_global_conv_iff`,
  `horoCalabiFlowU_prescribed_conv_iff`.
- `\label{flow2}` (Theorem 1.6, lines 221–226): `horoRicciFlowR_global_conv_iff`,
  `horoCalabiFlowR_global_conv_iff`, `horoFlowsR_global_conv_iff`,
  `horoRicciFlowR_prescribed_conv_iff`, `horoCalabiFlowR_prescribed_conv_iff`,
  `horoFlowsR_prescribed_conv_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2504_09172

namespace GeneralizedCirclePattern

open Set Filter
open scoped Topology

noncomputable section

/-! ### 1. Surface Scale, Curvature, Potential, and Global Jacobian Negativity -/

/-- Membership `θ ∈ angleInterval δ` yields the `if`-split hypothesis of `horoTriScale_pos_of_ite`.
-/
theorem horoTriScale_ite_of_mem_angleInterval {δ : ℤ} {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ := by
  rw [mem_angleInterval_iff] at hθ
  split_ifs with hδ
  · exact ⟨hθ.1, hθ.2 hδ⟩
  · exact hθ.1

/-- Strict positivity of the single-triangle scale `horoTriScale δ θ` for `θ ∈ angleInterval δ`. -/
theorem horoTriScale_pos_of_mem_angleInterval {δ : ℤ} {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    0 < horoTriScale δ θ :=
  horoTriScale_pos_of_ite (horoTriScale_ite_of_mem_angleInterval hθ)

section SurfaceDefs

variable {V E F : Type*} [Fintype E] [DecidableEq F]

/-- Total incident angle scale $A_f = \sum_{e < f} s(\theta(e))$ at face `f` of a cellular surface
`S` for type `(0, 0, δ)` edge angles `θ : E → ℝ`, counting both corners when an edge has
`faceLeft e = f` and `faceRight e = f`. -/
def horoFaceScale (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (f : F) : ℝ :=
  ∑ e : E, ((if S.faceLeft e = f then horoTriScale δ (θ e) else 0) +
    (if S.faceRight e = f then horoTriScale δ (θ e) else 0))

theorem horoFaceScale_def (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (f : F) :
    horoFaceScale S δ θ f =
      ∑ e : E, ((if S.faceLeft e = f then horoTriScale δ (θ e) else 0) +
        (if S.faceRight e = f then horoTriScale δ (θ e) else 0)) := rfl

/-- Every face scale `horoFaceScale S δ θ f` is strictly positive when `θ e ∈ angleInterval δ` for
all edges `e : E`. -/
theorem horoFaceScale_pos (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (f : F) :
    0 < horoFaceScale S δ θ f := by
  rw [horoFaceScale_def]
  obtain ⟨e₀, he₀⟩ := S.face_incident f
  refine Finset.sum_pos' (fun e _ ↦ add_nonneg ?_ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · split_ifs <;> linarith [horoTriScale_pos_of_mem_angleInterval (hθ e)]
  · split_ifs <;> linarith [horoTriScale_pos_of_mem_angleInterval (hθ e)]
  · have hs₀ := horoTriScale_pos_of_mem_angleInterval (hθ e₀)
    rcases he₀ with hL | hR
    · have h2 : 0 ≤ if S.faceRight e₀ = f then horoTriScale δ (θ e₀) else 0 := by
        split_ifs <;> linarith
      simp only [hL, ↓reduceIte]; linarith
    · have h1 : 0 ≤ if S.faceLeft e₀ = f then horoTriScale δ (θ e₀) else 0 := by
        split_ifs <;> linarith
      simp only [hR, ↓reduceIte]; linarith

/-- Every face scale `horoFaceScale S δ θ f` is nonzero when `θ e ∈ angleInterval δ` for all `e`. -/
theorem horoFaceScale_ne_zero (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (f : F) :
    horoFaceScale S δ θ f ≠ 0 := (horoFaceScale_pos S hθ f).ne'

/-- Double-counting identity $\sum_{f \in F} A_f = 2 \sum_{e \in E} s(\theta(e))$ for the total
surface face scale. -/
theorem sum_horoFaceScale_eq [Fintype F] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) :
    ∑ f : F, horoFaceScale S δ θ f = 2 * ∑ e : E, horoTriScale δ (θ e) := by
  simp only [horoFaceScale_def, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset F)), ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

/-- Surface combinatorial curvature $K(u)$ in conformal coordinates $u \in \mathbb{R}^F$ for a type
`(0, 0, δ)` generalized circle pattern on `S`. -/
def horoCurvatureU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (u : F → ℝ) : F → ℝ :=
  combCurvatureFromAngles S
    (fun e x ↦ horoTriBetaLeftU δ (θ e) (x (S.faceLeft e)))
    (fun e x ↦ horoTriBetaRightU δ (θ e) (x (S.faceRight e))) u
theorem horoCurvatureU_def (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (u : F → ℝ) :
    horoCurvatureU S δ θ u =
      combCurvatureFromAngles S
        (fun e x ↦ horoTriBetaLeftU δ (θ e) (x (S.faceLeft e)))
        (fun e x ↦ horoTriBetaRightU δ (θ e) (x (S.faceRight e))) u := rfl
@[simp, grind =]
theorem horoCurvatureU_apply (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (u : F → ℝ) (f : F) :
    horoCurvatureU S δ θ u f = -horoFaceScale S δ θ f * u f := by
  rw [horoCurvatureU_def, combCurvatureFromAngles_def, horoFaceScale_def, neg_mul, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hL : S.faceLeft e = f <;> by_cases hR : S.faceRight e = f <;>
    simp only [hL, hR, ↓reduceIte, horoTriBetaLeftU_def, horoTriBetaRightU_def] <;> ring

/-- For admissible edge angles `θ e ∈ angleInterval δ` and `u ∈ negOrthant F`, every face has
strictly positive combinatorial curvature `0 < horoCurvatureU S δ θ u f`. -/
theorem horoCurvatureU_pos (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) {u : F → ℝ} (hu : u ∈ negOrthant F) (f : F) :
    0 < horoCurvatureU S δ θ u f := by
  rw [horoCurvatureU_apply]; nlinarith [horoFaceScale_pos S hθ f, mem_negOrthant_iff.mp hu f]

/-- Surface combinatorial curvature $K(r) = K(u(r))$ in radius coordinates $r \in \mathbb{R}^F$ for
a type `(0, 0, δ)` generalized circle pattern on `S`. -/
def horoCurvature (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (r : F → ℝ) : F → ℝ :=
  horoCurvatureU S δ θ (uVecOfRadius r)
theorem horoCurvature_def (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (r : F → ℝ) :
    horoCurvature S δ θ r = horoCurvatureU S δ θ (uVecOfRadius r) := rfl
@[simp, grind =]
theorem horoCurvature_apply (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (r : F → ℝ) (f : F) :
    horoCurvature S δ θ r f = 2 * horoFaceScale S δ θ f * Real.exp (-r f) := by
  rw [horoCurvature_def, horoCurvatureU_apply, uVecOfRadius_apply, uOfRadius_def]; ring

/-- For admissible edge angles `θ e ∈ angleInterval δ`, every radius vector `r : F → ℝ` has
strictly positive combinatorial curvature `0 < horoCurvature S δ θ r f` at every face `f`. -/
theorem horoCurvature_pos (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (r : F → ℝ) (f : F) :
    0 < horoCurvature S δ θ r f := by
  rw [horoCurvature_def]; exact horoCurvatureU_pos S hθ (uVecOfRadius_mem_negOrthant r) f

/-- Evaluating `horoCurvature` on `radiusVecOfU u` recovers `horoCurvatureU` for
`u ∈ negOrthant F`. -/
theorem horoCurvature_radiusVecOfU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) {u : F → ℝ}
    (hu : u ∈ negOrthant F) :
    horoCurvature S δ θ (radiusVecOfU u) = horoCurvatureU S δ θ u := by
  rw [horoCurvature_def, uVecOfRadius_radiusVecOfU hu]

/-- Discrete Laplace / curvature-Jacobian matrix $\Delta = \partial K / \partial u =
\mathrm{diag}(-A_f)$ of a type `(0, 0, δ)` generalized circle pattern on `S`. -/
def horoLaplacianU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) : Matrix F F ℝ :=
  Matrix.diagonal fun f ↦ -horoFaceScale S δ θ f
theorem horoLaplacianU_def (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) :
    horoLaplacianU S δ θ = Matrix.diagonal fun f ↦ -horoFaceScale S δ θ f := rfl
@[simp, grind =]
theorem horoLaplacianU_apply_same (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (f : F) :
    horoLaplacianU S δ θ f f = -horoFaceScale S δ θ f := by simp [horoLaplacianU_def]
@[simp, grind =]
theorem horoLaplacianU_apply_of_ne (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) {f₁ f₂ : F}
    (hne : f₁ ≠ f₂) : horoLaplacianU S δ θ f₁ f₂ = 0 := by simp [horoLaplacianU_def, hne]

/-- Symmetry of the global curvature Jacobian `horoLaplacianU S δ θ`. -/
theorem isSymm_horoLaplacianU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) :
    (horoLaplacianU S δ θ).IsSymm := by rw [horoLaplacianU_def]; exact Matrix.isSymm_diagonal _

end SurfaceDefs

/-- Surface variational potential $\mathcal{E}(u) = \sum_{e \in E} 2
\mathcal{E}_e(u_{e_-}, u_{e_+})$ for a type `(0, 0, δ)` generalized circle pattern on `S`. -/
def horoPotentialU {V E F : Type*} [Fintype E] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (u : F → ℝ) : ℝ :=
  surfacePotentialFromEdges S (fun e u₁ u₂ ↦ horoTriPotentialU δ (θ e) (u₁, u₂)) u
theorem horoPotentialU_def {V E F : Type*} [Fintype E] (S : CellularSurface V E F) (δ : ℤ)
    (θ : E → ℝ) (u : F → ℝ) :
    horoPotentialU S δ θ u =
      surfacePotentialFromEdges S (fun e u₁ u₂ ↦ horoTriPotentialU δ (θ e) (u₁, u₂)) u := rfl
@[simp, grind =]
theorem horoPotentialU_zero {V E F : Type*} [Fintype E] (S : CellularSurface V E F) (δ : ℤ)
    (θ : E → ℝ) : horoPotentialU S δ θ 0 = 0 := by
  simp [horoPotentialU_def, surfacePotentialFromEdges_def]

private lemma contDiff_uVecOfRadius_aux {F : Type*} [Fintype F] :
    ContDiff ℝ ⊤ (uVecOfRadius (F := F)) := by
  rw [contDiff_pi]; intro f
  have hf : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : F → ℝ ↦ x f) :=
    contDiff_apply ℝ (fun _ : F ↦ ℝ) f
  simpa only [uVecOfRadius_apply, Function.comp_def] using contDiff_uOfRadius.comp hf

section GlobalJacobianAndPotential

variable {V E F : Type*} [Fintype E] [Fintype F] [DecidableEq F]

@[simp, grind =]
theorem mulVec_horoLaplacianU_apply (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (v : F → ℝ)
    (f : F) :
    (horoLaplacianU S δ θ).mulVec v f = -horoFaceScale S δ θ f * v f := by
  simp only [horoLaplacianU_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Linear operator identity $K(u) = \Delta u$ on `F → ℝ`. -/
theorem horoCurvatureU_eq_mulVec (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (u : F → ℝ) :
    horoCurvatureU S δ θ u = (horoLaplacianU S δ θ).mulVec u := by ext f; simp

/-- Explicit diagonal quadratic formula $\mathcal{E}(u) = \frac{1}{2} \sum_{f \in F} A_f u_f^2$ for
the surface potential. -/
theorem horoPotentialU_eq_sum_faceScale (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (u : F → ℝ) :
    horoPotentialU S δ θ u = (1 / 2 : ℝ) * ∑ f : F, horoFaceScale S δ θ f * u f ^ 2 := by
  rw [horoPotentialU_def, surfacePotentialFromEdges_def, Finset.mul_sum]
  have hterm : ∀ e : E, 2 * horoTriPotentialU δ (θ e) (u (S.faceLeft e), u (S.faceRight e)) =
      ∑ f : F, (1 / 2 : ℝ) * (((if S.faceLeft e = f then horoTriScale δ (θ e) else 0) +
        (if S.faceRight e = f then horoTriScale δ (θ e) else 0)) * u f ^ 2) := fun e ↦ by
    simp only [horoTriPotentialU_apply, mul_add, add_mul, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [horoFaceScale_def, Finset.sum_mul, Finset.mul_sum]

/-- Explicit quadratic form identity $v^T \Delta v = -\sum_{f \in F} A_f v_f^2$. -/
theorem dotProduct_mulVec_horoLaplacianU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (v : F → ℝ) :
    dotProduct v ((horoLaplacianU S δ θ).mulVec v) =
      -∑ f : F, horoFaceScale S δ θ f * v f ^ 2 := by
  simp only [dotProduct, mulVec_horoLaplacianU_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Global strict negative definiteness of the discrete Laplace matrix `horoLaplacianU S δ θ` for
admissible edge angles `θ e ∈ angleInterval δ`. -/
theorem dotProduct_mulVec_horoLaplacianU_neg (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) {v : F → ℝ} (hv : v ≠ 0) :
    dotProduct v ((horoLaplacianU S δ θ).mulVec v) < 0 := by
  obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp hv
  rw [dotProduct_mulVec_horoLaplacianU, neg_lt_zero]
  refine Finset.sum_pos' (fun f _ ↦ mul_nonneg (horoFaceScale_pos S hθ f).le (sq_nonneg (v f)))
    ⟨f₀, Finset.mem_univ f₀, mul_pos (horoFaceScale_pos S hθ f₀) (sq_pos_of_ne_zero hf₀)⟩

/-- Nonpositivity $v^T \Delta v \le 0$ for all `v : F → ℝ` when `θ e ∈ angleInterval δ`. -/
theorem dotProduct_mulVec_horoLaplacianU_nonpos (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (v : F → ℝ) :
    dotProduct v ((horoLaplacianU S δ θ).mulVec v) ≤ 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (dotProduct_mulVec_horoLaplacianU_neg S hθ hv).le

/-- Hurwitz stability of `horoLaplacianU S δ θ` when `θ e ∈ angleInterval δ`. -/
theorem isHurwitzStable_horoLaplacianU (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    (horoLaplacianU S δ θ).IsHurwitzStable :=
  isHurwitzStable_of_dotProduct_mulVec_neg
    (fun _ hv ↦ dotProduct_mulVec_horoLaplacianU_neg S hθ hv)

/-- Hurwitz stability of `-(horoLaplacianU S δ θ * horoLaplacianU S δ θ)` when
`θ e ∈ angleInterval δ`. -/
theorem isHurwitzStable_neg_sq_horoLaplacianU (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    (-(horoLaplacianU S δ θ * horoLaplacianU S δ θ)).IsHurwitzStable :=
  isHurwitzStable_neg_sq_of_isSymm_negDef (isSymm_horoLaplacianU S δ θ)
    (fun _ hv ↦ dotProduct_mulVec_horoLaplacianU_neg S hθ hv)

/-- Fréchet derivative of `horoCurvatureU S δ θ` at any `u : F → ℝ`, given by `horoLaplacianU`. -/
theorem hasFDerivAt_horoCurvatureU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (u : F → ℝ) :
    HasFDerivAt (horoCurvatureU S δ θ)
      (LinearMap.toContinuousLinearMap (horoLaplacianU S δ θ).mulVecLin) u := by
  have heq : horoCurvatureU S δ θ =
      ⇑(LinearMap.toContinuousLinearMap (horoLaplacianU S δ θ).mulVecLin) := by ext x f; simp
  rw [heq]; exact (LinearMap.toContinuousLinearMap (horoLaplacianU S δ θ).mulVecLin).hasFDerivAt

/-- Global smoothness (`ContDiff ℝ ⊤`) of `horoCurvatureU S δ θ` on `F → ℝ`. -/
theorem contDiff_horoCurvatureU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) :
    ContDiff ℝ ⊤ (horoCurvatureU S δ θ) := by
  have heq : horoCurvatureU S δ θ =
      ⇑(LinearMap.toContinuousLinearMap (horoLaplacianU S δ θ).mulVecLin) := by ext x f; simp
  rw [heq]; exact (LinearMap.toContinuousLinearMap (horoLaplacianU S δ θ).mulVecLin).contDiff

/-- Global smoothness (`ContDiff ℝ ⊤`) of `horoCurvature S δ θ` on `F → ℝ`. -/
theorem contDiff_horoCurvature (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) :
    ContDiff ℝ ⊤ (horoCurvature S δ θ) := by
  rw [show horoCurvature S δ θ = horoCurvatureU S δ θ ∘ uVecOfRadius from
    funext (horoCurvature_def S δ θ)]
  exact (contDiff_horoCurvatureU S δ θ).comp contDiff_uVecOfRadius_aux

/-- Fréchet derivative of `horoPotentialU S δ θ` at any `u : F → ℝ`:
$\nabla \mathcal{E}(u) = -K(u)$. -/
theorem hasFDerivAt_horoPotentialU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (u : F → ℝ) :
    HasFDerivAt (horoPotentialU S δ θ) (covectorCLM (-horoCurvatureU S δ θ u)) u := by
  rw [show horoPotentialU S δ θ =
      surfacePotentialFromEdges S (fun e u₁ u₂ ↦ horoTriPotentialU δ (θ e) (u₁, u₂)) from
    funext (horoPotentialU_def S δ θ), horoCurvatureU_def]
  refine hasFDerivAt_surfacePotentialFromEdges S
    (fun e u₁ u₂ ↦ horoTriPotentialU δ (θ e) (u₁, u₂))
    (fun e u₁ _ ↦ horoTriBetaLeftU δ (θ e) u₁)
    (fun e _ u₂ ↦ horoTriBetaRightU δ (θ e) u₂) u fun e ↦ ?_
  simpa only [sub_eq_add_neg, neg_smul] using
    hasFDerivAt_horoTriPotentialU δ (θ e) (u (S.faceLeft e), u (S.faceRight e))

end GlobalJacobianAndPotential

/-- Positive definiteness of `-horoLaplacianU S δ θ` when `θ e ∈ angleInterval δ`. -/
theorem posDef_neg_horoLaplacianU {V E F : Type*} [Fintype E] [Finite F] [DecidableEq F]
    (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    (-horoLaplacianU S δ θ).PosDef := by
  cases nonempty_fintype F
  exact posDef_neg_of_isSymm_negDef (isSymm_horoLaplacianU S δ θ)
    (fun _ hv ↦ dotProduct_mulVec_horoLaplacianU_neg S hθ hv)

/-- Global strict convexity of `horoPotentialU S δ θ` on `Set.univ` (`F → ℝ`) for admissible edge
angles `θ e ∈ angleInterval δ`. -/
theorem strictConvexOn_univ_horoPotentialU {V E F : Type*} [Fintype E] [Finite F]
    (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    StrictConvexOn ℝ Set.univ (horoPotentialU S δ θ) := by
  cases nonempty_fintype F; classical
  exact strictConvexOn_of_negDef_jacobian convex_univ
    (fun x _ ↦ hasFDerivAt_horoPotentialU S δ θ x)
    (fun x _ ↦ hasFDerivAt_horoCurvatureU S δ θ x)
    (fun _ _ _ hv ↦ dotProduct_mulVec_horoLaplacianU_neg S hθ hv)

/-- Strict convexity of `horoPotentialU S δ θ` on the admissible negative orthant `negOrthant F`
for admissible edge angles `θ e ∈ angleInterval δ`. -/
theorem strictConvexOn_horoPotentialU {V E F : Type*} [Fintype E] [Finite F]
    (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    StrictConvexOn ℝ (negOrthant F) (horoPotentialU S δ θ) :=
  (strictConvexOn_univ_horoPotentialU S hθ).subset (Set.subset_univ _) (convex_negOrthant F)

/-! ### 2. Global Diffeomorphism, Existence, and Uniqueness -/

section ExistenceAndUniqueness

variable {V E F : Type*} [Fintype E] [DecidableEq F]

/-- Explicit conformal-coordinate candidate $u_f^* = -\hat{K}_f / A_f$ solving
$K(u^*) = \hat{K}$. -/
def horoEquilibriumU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) (f : F) : ℝ :=
  -KHat f / horoFaceScale S δ θ f
theorem horoEquilibriumU_def (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) :
    horoEquilibriumU S δ θ KHat = fun f ↦ -KHat f / horoFaceScale S δ θ f := rfl
@[simp, grind =]
theorem horoEquilibriumU_apply (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ)
    (f : F) : horoEquilibriumU S δ θ KHat f = -KHat f / horoFaceScale S δ θ f := rfl

/-- Explicit radius-coordinate candidate $r_f^* = \mathrm{radiusOfU}(-\hat{K}_f / A_f)$ associated
to `horoEquilibriumU`. -/
def horoEquilibriumR (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) : F → ℝ :=
  radiusVecOfU (horoEquilibriumU S δ θ KHat)
theorem horoEquilibriumR_def (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) :
    horoEquilibriumR S δ θ KHat = radiusVecOfU (horoEquilibriumU S δ θ KHat) := rfl
@[simp, grind =]
theorem horoEquilibriumR_apply (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ)
    (f : F) : horoEquilibriumR S δ θ KHat f = radiusOfU (-KHat f / horoFaceScale S δ θ f) := rfl

/-- For admissible edge angles `θ e ∈ angleInterval δ` and any `KHat : F → ℝ`,
`horoCurvatureU S δ θ (horoEquilibriumU S δ θ KHat) = KHat`. -/
theorem horoCurvatureU_horoEquilibriumU (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    horoCurvatureU S δ θ (horoEquilibriumU S δ θ KHat) = KHat := by
  ext f; have hne := horoFaceScale_ne_zero S hθ f
  rw [horoCurvatureU_apply, horoEquilibriumU_apply]; field_simp [hne]

/-- For admissible edge angles `θ e ∈ angleInterval δ`, `horoEquilibriumU S δ θ KHat` lies in
`negOrthant F` if and only if `0 < KHat f` for every face `f : F`. -/
theorem horoEquilibriumU_mem_negOrthant_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    horoEquilibriumU S δ θ KHat ∈ negOrthant F ↔ ∀ f : F, 0 < KHat f := by
  rw [mem_negOrthant_iff]; refine ⟨fun hu f ↦ ?_, fun hK f ↦ ?_⟩
  · linarith [(div_lt_iff₀ (horoFaceScale_pos S hθ f)).mp (hu f)]
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (hK f)) (horoFaceScale_pos S hθ f)

/-- Unique linear solvability `horoCurvatureU S δ θ u = KHat ↔ u = horoEquilibriumU S δ θ KHat` on
all of `F → ℝ` when `θ e ∈ angleInterval δ`. -/
theorem horoCurvatureU_eq_iff_eq_horoEquilibriumU (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) {u KHat : F → ℝ} :
    horoCurvatureU S δ θ u = KHat ↔ u = horoEquilibriumU S δ θ KHat := by
  refine ⟨fun hK ↦ ?_, fun hu ↦ hu ▸ horoCurvatureU_horoEquilibriumU S hθ KHat⟩
  ext f; have hf := congrFun hK f; rw [horoCurvatureU_apply] at hf
  rw [horoEquilibriumU_apply, eq_div_iff (horoFaceScale_ne_zero S hθ f)]; linarith

/-- When `θ e ∈ angleInterval δ` and `∀ f, 0 < KHat f`, `horoEquilibriumR S δ θ KHat` realizes
`KHat` under `horoCurvature`. -/
theorem horoCurvature_horoEquilibriumR (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) {KHat : F → ℝ} (hKHat : ∀ f : F, 0 < KHat f) :
    horoCurvature S δ θ (horoEquilibriumR S δ θ KHat) = KHat := by
  rw [horoEquilibriumR_def,
    horoCurvature_radiusVecOfU S δ θ ((horoEquilibriumU_mem_negOrthant_iff S hθ KHat).mpr hKHat),
    horoCurvatureU_horoEquilibriumU S hθ KHat]

/-- Continuous linear equivalence `(F → ℝ) ≃L[ℝ] (F → ℝ)` given by the gradient map
$Q(u) = -K(u) = (f \mapsto A_f u_f)$ when `θ e ∈ angleInterval δ`. -/
def horoNegCurvatureCLE [Fintype F] (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) : (F → ℝ) ≃L[ℝ] (F → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ -horoCurvatureU S δ θ u
      invFun := fun y ↦ horoEquilibriumU S δ θ (-y)
      map_add' := fun u v ↦ by ext f; simp; ring
      map_smul' := fun c u ↦ by ext f; simp; ring
      left_inv := fun u ↦ by
        ext f; have hne := horoFaceScale_ne_zero S hθ f
        simp only [horoEquilibriumU_apply, Pi.neg_apply, horoCurvatureU_apply]; field_simp [hne]
      right_inv := fun y ↦ by simp [horoCurvatureU_horoEquilibriumU S hθ (-y)] }
@[simp, grind =]
theorem horoNegCurvatureCLE_apply [Fintype F] (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (u : F → ℝ) :
    horoNegCurvatureCLE S hθ u = -horoCurvatureU S δ θ u := rfl
@[simp, grind =]
theorem horoNegCurvatureCLE_symm_apply [Fintype F] (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (y : F → ℝ) :
    (horoNegCurvatureCLE S hθ).symm y = horoEquilibriumU S δ θ (-y) := rfl

/-- Global homeomorphism $Q = \nabla \mathcal{E} : (-\infty, 0)^F \xrightarrow{\sim} (-\infty, 0)^F$
sending $u \mapsto -K(u)$ when `θ e ∈ angleInterval δ`. -/
def horoNegCurvatureHomeomorph [Fintype F] (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    ↑(negOrthant F) ≃ₜ ↑{K : F → ℝ | ∀ f, K f < 0} where
  toFun u := ⟨-horoCurvatureU S δ θ u.1, fun f ↦ neg_lt_zero.mpr (horoCurvatureU_pos S hθ u.2 f)⟩
  invFun y := ⟨horoEquilibriumU S δ θ (-y.1),
    (horoEquilibriumU_mem_negOrthant_iff S hθ (-y.1)).mpr fun f ↦ neg_pos.mpr (y.2 f)⟩
  left_inv u := Subtype.ext ((horoNegCurvatureCLE S hθ).left_inv u.1)
  right_inv y := Subtype.ext ((horoNegCurvatureCLE S hθ).right_inv y.1)
  continuous_toFun := Continuous.subtype_mk
    ((horoNegCurvatureCLE S hθ).continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((horoNegCurvatureCLE S hθ).symm.continuous.comp continuous_subtype_val) _
@[simp, grind =]
theorem horoNegCurvatureHomeomorph_coe_apply [Fintype F] (S : CellularSurface V E F) {δ : ℤ}
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) (u : ↑(negOrthant F)) :
    ((horoNegCurvatureHomeomorph S hθ u : ↑{K : F → ℝ | ∀ f, K f < 0}) : F → ℝ) =
      -horoCurvatureU S δ θ u.1 := rfl
@[simp, grind =]
theorem horoNegCurvatureHomeomorph_symm_coe_apply [Fintype F] (S : CellularSurface V E F) {δ : ℤ}
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) (y : ↑{K : F → ℝ | ∀ f, K f < 0}) :
    ((horoNegCurvatureHomeomorph S hθ).symm y : F → ℝ) = horoEquilibriumU S δ θ (-y.1) := rfl

/-- The image of `negOrthant F` under `horoCurvatureU S δ θ` is precisely the positive orthant
`{K : F → ℝ | ∀ f, 0 < K f}` when `θ e ∈ angleInterval δ`. -/
theorem image_horoCurvatureU_negOrthant (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    horoCurvatureU S δ θ '' negOrthant F = {K : F → ℝ | ∀ f, 0 < K f} := by
  ext KHat
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨u, hu, rfl⟩ f; exact horoCurvatureU_pos S hθ hu f, fun hK ↦
    ⟨horoEquilibriumU S δ θ KHat, (horoEquilibriumU_mem_negOrthant_iff S hθ KHat).mpr hK,
      horoCurvatureU_horoEquilibriumU S hθ KHat⟩⟩

/-- The global range of `horoCurvature S δ θ` on `F → ℝ` is `{K : F → ℝ | ∀ f, 0 < K f}` when
`θ e ∈ angleInterval δ`. -/
theorem range_horoCurvature (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    Set.range (horoCurvature S δ θ) = {K : F → ℝ | ∀ f, 0 < K f} := by
  ext KHat
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨r, rfl⟩ f; exact horoCurvature_pos S hθ r f,
    fun hK ↦ ⟨horoEquilibriumR S δ θ KHat, horoCurvature_horoEquilibriumR S hθ hK⟩⟩

/-- **Existence and uniqueness in conformal coordinates**: for admissible edge angles
`θ e ∈ angleInterval δ` and any prescribed function `KHat : F → ℝ`, there exists a unique
`u ∈ negOrthant F` with `horoCurvatureU S δ θ u = KHat` if and only if `0 < KHat f` for every face
`f : F`. -/
theorem existsUnique_horoCurvatureU_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∃! u : F → ℝ, u ∈ negOrthant F ∧ horoCurvatureU S δ θ u = KHat) ↔
      ∀ f : F, 0 < KHat f := by
  refine ⟨by rintro ⟨u, ⟨hu, rfl⟩, _⟩ f; exact horoCurvatureU_pos S hθ hu f, fun hKHat ↦ ?_⟩
  refine ⟨horoEquilibriumU S δ θ KHat,
    ⟨(horoEquilibriumU_mem_negOrthant_iff S hθ KHat).mpr hKHat,
      horoCurvatureU_horoEquilibriumU S hθ KHat⟩, ?_⟩
  rintro u ⟨_, huK⟩
  exact (horoCurvatureU_eq_iff_eq_horoEquilibriumU S hθ).mp huK

/-- **Existence and uniqueness of type `(0, 0, δ)` generalized circle patterns**: for admissible
edge angles `θ e ∈ angleInterval δ` and any prescribed function `KHat : F → ℝ`, there exists a
unique radius vector `r : F → ℝ` with `horoCurvature S δ θ r = KHat` if and only if `0 < KHat f`
for every face `f : F`. -/
theorem existsUnique_horoCurvature_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∃! r : F → ℝ, horoCurvature S δ θ r = KHat) ↔ ∀ f : F, 0 < KHat f := by
  have heq : (∃! r : F → ℝ, horoCurvature S δ θ r = KHat) ↔
      (∃! u : F → ℝ, u ∈ negOrthant F ∧ horoCurvatureU S δ θ u = KHat) := by
    simpa only [horoCurvature_def] using
      existsUnique_uVecOfRadius_iff (fun u ↦ horoCurvatureU S δ θ u = KHat)
  rw [heq, existsUnique_horoCurvatureU_iff S hθ KHat]

/-- Existence (without pre-assuming uniqueness) of a radius vector `r : F → ℝ` realizing `KHat` is
likewise equivalent to `∀ f : F, 0 < KHat f` when `θ e ∈ angleInterval δ`. -/
theorem exists_horoCurvature_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∃ r : F → ℝ, horoCurvature S δ θ r = KHat) ↔ ∀ f : F, 0 < KHat f := by
  simpa only [Set.mem_range, Set.mem_ofPred_eq] using
    Set.ext_iff.mp (range_horoCurvature S hθ) KHat

end ExistenceAndUniqueness

/-! ### 3. Combinatorial Ricci and Calabi Energies, Flows, and Energy Monotonicity -/

section RicciEnergyAndFlowDefs

variable {V E F : Type*} [Fintype E]

/-- Modified combinatorial Ricci potential
$\tilde{\mathcal{E}}(u) = \mathcal{E}(u) + \sum_{f \in F} \hat{K}_f u_f$ for a type `(0, 0, δ)`
generalized circle pattern on `S`. -/
def horoRicciEnergyU [Fintype F] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) : ℝ :=
  ricciEnergy (horoPotentialU S δ θ) KHat u
theorem horoRicciEnergyU_def [Fintype F] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat : F → ℝ) :
    horoRicciEnergyU S δ θ KHat = ricciEnergy (horoPotentialU S δ θ) KHat := rfl
@[simp, grind =]
theorem horoRicciEnergyU_apply [Fintype F] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) :
    horoRicciEnergyU S δ θ KHat u = horoPotentialU S δ θ u + ∑ f : F, KHat f * u f :=
  ricciEnergy_def (horoPotentialU S δ θ) KHat u

/-- Global strict convexity of `horoRicciEnergyU S δ θ KHat` on `Set.univ` when
`θ e ∈ angleInterval δ`. -/
theorem strictConvexOn_univ_horoRicciEnergyU [Fintype F] (S : CellularSurface V E F) {δ : ℤ}
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    StrictConvexOn ℝ Set.univ (horoRicciEnergyU S δ θ KHat) :=
  strictConvexOn_ricciEnergy KHat (strictConvexOn_univ_horoPotentialU S hθ)

/-- Strict convexity of `horoRicciEnergyU S δ θ KHat` on `negOrthant F` when
`θ e ∈ angleInterval δ`. -/
theorem strictConvexOn_horoRicciEnergyU [Fintype F] (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    StrictConvexOn ℝ (negOrthant F) (horoRicciEnergyU S δ θ KHat) :=
  strictConvexOn_ricciEnergy KHat (strictConvexOn_horoPotentialU S hθ)

/-- Combinatorial Ricci flow vector field $u_f' = K_f(u) - \hat{K}_f$ in conformal coordinates for
type `(0, 0, δ)` generalized circle patterns. -/
def horoRicciFlowU [DecidableEq F] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) : F → ℝ :=
  ricciFlowField (horoCurvatureU S δ θ) KHat u
theorem horoRicciFlowU_def [DecidableEq F] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat : F → ℝ) :
    horoRicciFlowU S δ θ KHat = ricciFlowField (horoCurvatureU S δ θ) KHat := rfl
@[simp, grind =]
theorem horoRicciFlowU_apply [DecidableEq F] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) (f : F) :
    horoRicciFlowU S δ θ KHat u f = horoCurvatureU S δ θ u f - KHat f := rfl

/-- Combinatorial Ricci flow vector field in radius coordinates
$r_f' = (K_f(r) - \hat{K}_f) \cdot \frac{1}{2} e^{r_f}$ for type `(0, 0, δ)` generalized circle
patterns. -/
def horoRicciFlowR [DecidableEq F] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat : F → ℝ) : (F → ℝ) → (F → ℝ) :=
  radiusFlowField (horoRicciFlowU S δ θ KHat)
theorem horoRicciFlowR_def [DecidableEq F] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat : F → ℝ) :
    horoRicciFlowR S δ θ KHat = radiusFlowField (horoRicciFlowU S δ θ KHat) := rfl
@[simp, grind =]
theorem horoRicciFlowR_apply [DecidableEq F] (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat r : F → ℝ) (f : F) :
    horoRicciFlowR S δ θ KHat r f =
      (horoCurvature S δ θ r f - KHat f) * genRadiusFlowFactor 0 δ (r f) := by
  rw [horoRicciFlowR_def, radiusFlowField_apply, horoRicciFlowU_apply, ← horoCurvature_def,
    genRadiusFlowFactor_zero_left]
  ring

end RicciEnergyAndFlowDefs

private lemma contDiff_radiusFlowField_of_contDiff {F : Type*} [Fintype F]
    {w : (F → ℝ) → (F → ℝ)} (hw : ContDiff ℝ ⊤ w) :
    ContDiff ℝ ⊤ (radiusFlowField w) := by
  rw [contDiff_pi]; intro f
  have hf : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : F → ℝ ↦ x f) :=
    contDiff_apply ℝ (fun _ : F ↦ ℝ) f
  simpa only [radiusFlowField_apply, Function.comp_def] using
    (contDiff_const.mul (Real.contDiff_exp.comp hf)).mul
      (hf.comp (hw.comp contDiff_uVecOfRadius_aux))

private lemma antitoneOn_Ici_of_globalSol {F : Type*} [Fintype F] {v : (F → ℝ) → (F → ℝ)}
    {Ω : Set (F → ℝ)} {u₀ : F → ℝ} {u : ℝ → F → ℝ} {V : (F → ℝ) → ℝ} {d : ℝ → ℝ}
    (hV_cont : Continuous V) (hu : ODE.IsGlobalForwardODESol v Ω u₀ u)
    (hd : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ V (u s)) (d t) t)
    (hd_le : ∀ t > (0 : ℝ), d t ≤ 0) :
    AntitoneOn (fun s ↦ V (u s)) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hV_cont.comp_continuousOn hu.continuousOn)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht; rw [(hd t ht).deriv]; exact hd_le t ht

section CalabiAndMonotonicity

variable {V E F : Type*} [Fintype E] [Fintype F] [DecidableEq F]

/-- Combinatorial Calabi energy $\mathcal{C}(u) = \frac{1}{2} \sum_{f \in F} (K_f(u) - \hat{K}_f)^2$
for a type `(0, 0, δ)` generalized circle pattern on `S`. -/
def horoCalabiEnergyU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat u : F → ℝ) : ℝ :=
  calabiEnergy (horoCurvatureU S δ θ) KHat u
theorem horoCalabiEnergyU_def (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) :
    horoCalabiEnergyU S δ θ KHat = calabiEnergy (horoCurvatureU S δ θ) KHat := rfl
@[simp, grind =]
theorem horoCalabiEnergyU_apply (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat u : F → ℝ) :
    horoCalabiEnergyU S δ θ KHat u =
      (1 / 2 : ℝ) * ∑ f : F, (horoCurvatureU S δ θ u f - KHat f) ^ 2 :=
  calabiEnergy_def (horoCurvatureU S δ θ) KHat u

/-- Combinatorial Calabi flow vector field $u' = -\Delta(K(u) - \hat{K})$ in conformal coordinates
for type `(0, 0, δ)` generalized circle patterns. -/
def horoCalabiFlowU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat u : F → ℝ) : F → ℝ :=
  calabiFlowField (fun _ ↦ horoLaplacianU S δ θ) (horoCurvatureU S δ θ) KHat u
theorem horoCalabiFlowU_def (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) :
    horoCalabiFlowU S δ θ KHat =
      calabiFlowField (fun _ ↦ horoLaplacianU S δ θ) (horoCurvatureU S δ θ) KHat := rfl
@[simp, grind =]
theorem horoCalabiFlowU_apply (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat u : F → ℝ)
    (f : F) :
    horoCalabiFlowU S δ θ KHat u f =
      -((horoLaplacianU S δ θ).mulVec (horoCurvatureU S δ θ u - KHat) f) := rfl

/-- Decoupled facewise formula $(-\Delta(K(u) - \hat{K}))_f = A_f (K_f(u) - \hat{K}_f)$ for the
type `(0, 0, δ)` combinatorial Calabi flow in conformal coordinates. -/
theorem horoCalabiFlowU_eq_faceScale_mul (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) (f : F) :
    horoCalabiFlowU S δ θ KHat u f =
      horoFaceScale S δ θ f * (horoCurvatureU S δ θ u f - KHat f) := by
  rw [horoCalabiFlowU_apply, mulVec_horoLaplacianU_apply, Pi.sub_apply]; ring

/-- Combinatorial Calabi flow vector field in radius coordinates
$r_f' = -\Delta(K(r) - \hat{K})_f \cdot \frac{1}{2} e^{r_f}$ for type `(0, 0, δ)` generalized
circle patterns. -/
def horoCalabiFlowR (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat r : F → ℝ) : F → ℝ :=
  radiusFlowField (horoCalabiFlowU S δ θ KHat) r
theorem horoCalabiFlowR_def (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) :
    horoCalabiFlowR S δ θ KHat = radiusFlowField (horoCalabiFlowU S δ θ KHat) := rfl
@[simp, grind =]
theorem horoCalabiFlowR_apply (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat r : F → ℝ)
    (f : F) :
    horoCalabiFlowR S δ θ KHat r f =
      -((horoLaplacianU S δ θ).mulVec (horoCurvature S δ θ r - KHat) f) *
        genRadiusFlowFactor 0 δ (r f) := by
  rw [horoCalabiFlowR_def, radiusFlowField_apply, horoCalabiFlowU_apply, ← horoCurvature_def,
    genRadiusFlowFactor_zero_left]; ring

/-- Fréchet derivative $\nabla \tilde{\mathcal{E}}(u) = \hat{K} - K(u)$ of `horoRicciEnergyU`. -/
theorem hasFDerivAt_horoRicciEnergyU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) :
    HasFDerivAt (horoRicciEnergyU S δ θ KHat)
      (covectorCLM (KHat - horoCurvatureU S δ θ u)) u :=
  hasFDerivAt_ricciEnergy (hasFDerivAt_horoPotentialU S δ θ u)

/-- Fréchet derivative $\nabla \mathcal{C}(u) = \Delta(K(u) - \hat{K})$ of `horoCalabiEnergyU`. -/
theorem hasFDerivAt_horoCalabiEnergyU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) :
    HasFDerivAt (horoCalabiEnergyU S δ θ KHat)
      (covectorCLM ((horoLaplacianU S δ θ).mulVec (horoCurvatureU S δ θ u - KHat))) u :=
  hasFDerivAt_calabiEnergy (J := fun _ ↦ horoLaplacianU S δ θ)
    (hasFDerivAt_horoCurvatureU S δ θ u) (isSymm_horoLaplacianU S δ θ)

/-- Smoothness (`ContDiff ℝ ⊤`) of `horoRicciFlowU S δ θ KHat` on `F → ℝ`. -/
theorem contDiff_horoRicciFlowU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) :
    ContDiff ℝ ⊤ (horoRicciFlowU S δ θ KHat) :=
  (contDiff_horoCurvatureU S δ θ).sub contDiff_const

/-- Smoothness (`ContDiff ℝ ⊤`) of `horoCalabiFlowU S δ θ KHat` on `F → ℝ`. -/
theorem contDiff_horoCalabiFlowU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) :
    ContDiff ℝ ⊤ (horoCalabiFlowU S δ θ KHat) := by
  let L : (F → ℝ) →L[ℝ] (F → ℝ) := LinearMap.toContinuousLinearMap (horoLaplacianU S δ θ).mulVecLin
  have heq : horoCalabiFlowU S δ θ KHat = fun u ↦ -(L (horoCurvatureU S δ θ u - KHat)) := by
    ext u f; simp [L]
  rw [heq]; exact (L.contDiff.comp ((contDiff_horoCurvatureU S δ θ).sub contDiff_const)).neg

/-- Smoothness (`ContDiff ℝ ⊤`) of `horoRicciFlowR S δ θ KHat` on `F → ℝ`. -/
theorem contDiff_horoRicciFlowR (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) :
    ContDiff ℝ ⊤ (horoRicciFlowR S δ θ KHat) :=
  contDiff_radiusFlowField_of_contDiff (contDiff_horoRicciFlowU S δ θ KHat)

/-- Smoothness (`ContDiff ℝ ⊤`) of `horoCalabiFlowR S δ θ KHat` on `F → ℝ`. -/
theorem contDiff_horoCalabiFlowR (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) (KHat : F → ℝ) :
    ContDiff ℝ ⊤ (horoCalabiFlowR S δ θ KHat) :=
  contDiff_radiusFlowField_of_contDiff (contDiff_horoCalabiFlowU S δ θ KHat)

/-- Time derivative $\frac{d}{dt} \tilde{\mathcal{E}}(u(t)) = -\sum_{f \in F} (K_f(u(t)) -
\hat{K}_f)^2$ along `horoRicciFlowU`. -/
theorem hasDerivAt_horoRicciEnergyU_along_ricciFlow (S : CellularSurface V E F) (δ : ℤ)
    (θ : E → ℝ) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : HasDerivAt u (horoRicciFlowU S δ θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ horoRicciEnergyU S δ θ KHat (u s))
      (-∑ f : F, (horoCurvatureU S δ θ (u t) f - KHat f) ^ 2) t := by
  refine ((hasFDerivAt_horoRicciEnergyU S δ θ KHat (u t)).comp_hasDerivAt t hu).congr_deriv ?_
  rw [covectorCLM_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Pi.sub_apply, horoRicciFlowU_apply]; ring

/-- Time derivative $\frac{d}{dt} \mathcal{C}(u(t)) = (K(u(t)) - \hat{K})^T \Delta (K(u(t)) -
\hat{K})$ along `horoRicciFlowU`. -/
theorem hasDerivAt_horoCalabiEnergyU_along_ricciFlow (S : CellularSurface V E F) (δ : ℤ)
    (θ : E → ℝ) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : HasDerivAt u (horoRicciFlowU S δ θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ horoCalabiEnergyU S δ θ KHat (u s))
      (dotProduct (horoCurvatureU S δ θ (u t) - KHat)
        ((horoLaplacianU S δ θ).mulVec (horoCurvatureU S δ θ (u t) - KHat))) t := by
  refine ((hasFDerivAt_horoCalabiEnergyU S δ θ KHat (u t)).comp_hasDerivAt t hu).congr_deriv ?_
  rw [covectorCLM_eq_dotProduct, dotProduct_comm, horoRicciFlowU_def, ricciFlowField_def]

/-- Time derivative $\frac{d}{dt} \mathcal{C}(u(t)) = -\sum_{f \in F} (\Delta(K(u(t)) -
\hat{K})_f)^2$ along `horoCalabiFlowU`. -/
theorem hasDerivAt_horoCalabiEnergyU_along_calabiFlow (S : CellularSurface V E F) (δ : ℤ)
    (θ : E → ℝ) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : HasDerivAt u (horoCalabiFlowU S δ θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ horoCalabiEnergyU S δ θ KHat (u s))
      (-∑ f : F, ((horoLaplacianU S δ θ).mulVec (horoCurvatureU S δ θ (u t) - KHat) f) ^ 2) t := by
  refine ((hasFDerivAt_horoCalabiEnergyU S δ θ KHat (u t)).comp_hasDerivAt t hu).congr_deriv ?_
  rw [covectorCLM_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [horoCalabiFlowU_apply]; ring

/-- Time derivative $\frac{d}{dt} \tilde{\mathcal{E}}(u(t)) = (K(u(t)) - \hat{K})^T \Delta (K(u(t))
- \hat{K})$ along `horoCalabiFlowU`. -/
theorem hasDerivAt_horoRicciEnergyU_along_calabiFlow (S : CellularSurface V E F) (δ : ℤ)
    (θ : E → ℝ) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : HasDerivAt u (horoCalabiFlowU S δ θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ horoRicciEnergyU S δ θ KHat (u s))
      (dotProduct (horoCurvatureU S δ θ (u t) - KHat)
        ((horoLaplacianU S δ θ).mulVec (horoCurvatureU S δ θ (u t) - KHat))) t := by
  refine ((hasFDerivAt_horoRicciEnergyU S δ θ KHat (u t)).comp_hasDerivAt t hu).congr_deriv ?_
  rw [covectorCLM_apply]
  simp only [Pi.sub_apply, horoCalabiFlowU_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_horoCalabiEnergyU (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat : F → ℝ) : Continuous (horoCalabiEnergyU S δ θ KHat) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasFDerivAt_horoCalabiEnergyU S δ θ KHat u).continuousAt

/-- Modified Ricci energy `horoRicciEnergyU` is nonincreasing on `[0, ∞)` along any global forward
trajectory of `horoRicciFlowU`. -/
theorem antitoneOn_horoRicciEnergyU_of_ricciFlow (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat : F → ℝ) {Ω : Set (F → ℝ)} {u₀ : F → ℝ} {u : ℝ → F → ℝ}
    (hu : ODE.IsGlobalForwardODESol (horoRicciFlowU S δ θ KHat) Ω u₀ u) :
    AntitoneOn (fun t ↦ horoRicciEnergyU S δ θ KHat (u t)) (Ici 0) :=
  antitoneOn_Ici_of_globalSol
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_horoRicciEnergyU S δ θ KHat x).continuousAt) hu
    (fun _ ht ↦ hasDerivAt_horoRicciEnergyU_along_ricciFlow S δ θ KHat (hu.hasDerivAt ht))
    (fun _ _ ↦ neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Calabi energy `horoCalabiEnergyU` is nonincreasing on `[0, ∞)` along any global forward
trajectory of `horoRicciFlowU` when `θ e ∈ angleInterval δ`. -/
theorem antitoneOn_horoCalabiEnergyU_of_ricciFlow (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) {Ω : Set (F → ℝ)} {u₀ : F → ℝ}
    {u : ℝ → F → ℝ} (hu : ODE.IsGlobalForwardODESol (horoRicciFlowU S δ θ KHat) Ω u₀ u) :
    AntitoneOn (fun t ↦ horoCalabiEnergyU S δ θ KHat (u t)) (Ici 0) :=
  antitoneOn_Ici_of_globalSol (continuous_horoCalabiEnergyU S δ θ KHat) hu
    (fun _ ht ↦ hasDerivAt_horoCalabiEnergyU_along_ricciFlow S δ θ KHat (hu.hasDerivAt ht))
    (fun t _ ↦ dotProduct_mulVec_horoLaplacianU_nonpos S hθ (horoCurvatureU S δ θ (u t) - KHat))

/-- Calabi energy `horoCalabiEnergyU` is nonincreasing on `[0, ∞)` along any global forward
trajectory of `horoCalabiFlowU`. -/
theorem antitoneOn_horoCalabiEnergyU_of_calabiFlow (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (KHat : F → ℝ) {Ω : Set (F → ℝ)} {u₀ : F → ℝ} {u : ℝ → F → ℝ}
    (hu : ODE.IsGlobalForwardODESol (horoCalabiFlowU S δ θ KHat) Ω u₀ u) :
    AntitoneOn (fun t ↦ horoCalabiEnergyU S δ θ KHat (u t)) (Ici 0) :=
  antitoneOn_Ici_of_globalSol (continuous_horoCalabiEnergyU S δ θ KHat) hu
    (fun _ ht ↦ hasDerivAt_horoCalabiEnergyU_along_calabiFlow S δ θ KHat (hu.hasDerivAt ht))
    (fun _ _ ↦ neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Modified Ricci energy `horoRicciEnergyU` is nonincreasing on `[0, ∞)` along any global forward
trajectory of `horoCalabiFlowU` when `θ e ∈ angleInterval δ`. -/
theorem antitoneOn_horoRicciEnergyU_of_calabiFlow (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) {Ω : Set (F → ℝ)} {u₀ : F → ℝ}
    {u : ℝ → F → ℝ} (hu : ODE.IsGlobalForwardODESol (horoCalabiFlowU S δ θ KHat) Ω u₀ u) :
    AntitoneOn (fun t ↦ horoRicciEnergyU S δ θ KHat (u t)) (Ici 0) :=
  antitoneOn_Ici_of_globalSol
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_horoRicciEnergyU S δ θ KHat x).continuousAt) hu
    (fun _ ht ↦ hasDerivAt_horoRicciEnergyU_along_calabiFlow S δ θ KHat (hu.hasDerivAt ht))
    (fun t _ ↦ dotProduct_mulVec_horoLaplacianU_nonpos S hθ (horoCurvatureU S δ θ (u t) - KHat))

end CalabiAndMonotonicity

/-! ### 4. Longtime Existence and Exponential Convergence of Curvature Flows -/

private def diagRelaxTraj {F : Type*} (rate uStar u₀ : F → ℝ) (t : ℝ) (f : F) : ℝ :=
  uStar f + (u₀ f - uStar f) * Real.exp (-rate f * t)

private lemma hasDerivAt_diagRelaxTraj {F : Type*} (rate uStar u₀ : F → ℝ) (t : ℝ) :
    HasDerivAt (diagRelaxTraj rate uStar u₀)
      (fun f ↦ -rate f * (diagRelaxTraj rate uStar u₀ t f - uStar f)) t := by
  rw [hasDerivAt_pi]
  intro f
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-rate f * s))
      ((-rate f) * Real.exp (-rate f * t)) t :=
    (((hasDerivAt_id' t).const_mul (-rate f)).exp).congr_deriv (by ring)
  refine ((hasDerivAt_const t (uStar f)).add (hexp.const_mul (u₀ f - uStar f))).congr_deriv ?_
  dsimp only [diagRelaxTraj]; ring

private lemma isGlobalForwardODESol_univ_of_diagRelax {F : Type*} [Fintype F]
    {v : (F → ℝ) → (F → ℝ)} {rate uStar : F → ℝ}
    (hv_eq : ∀ u f, v u f = -rate f * (u f - uStar f)) (u₀ : F → ℝ) :
    ODE.IsGlobalForwardODESol v Set.univ u₀ (diagRelaxTraj rate uStar u₀) := by
  rw [ODE.isGlobalForwardODESol_iff]
  refine ⟨by ext f; simp [diagRelaxTraj], fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
  exact ((hasDerivAt_diagRelaxTraj rate uStar u₀ t).hasDerivWithinAt (s := Ici 0)).congr_deriv
    (funext fun f ↦ (hv_eq _ f).symm)

private lemma exists_global_exp_decay_negOrthant_of_diagRelax {F : Type*} [Fintype F]
    {v : (F → ℝ) → (F → ℝ)} {rate uStar : F → ℝ} (hv_cd : ContDiff ℝ ⊤ v)
    (hv_eq : ∀ u f, v u f = -rate f * (u f - uStar f))
    (hrate : ∀ f : F, 0 < rate f) (huStar : uStar ∈ negOrthant F)
    {u₀ : F → ℝ} (hu₀ : u₀ ∈ negOrthant F) :
    ∃ u : ℝ → F → ℝ, ODE.IsGlobalForwardODESol v (negOrthant F) u₀ u ∧
      (∀ w : ℝ → F → ℝ, ODE.IsGlobalForwardODESol v (negOrthant F) u₀ w → EqOn w u (Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
        ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t) := by
  classical
  let u := diagRelaxTraj rate uStar u₀
  have hu_mem : ∀ t ∈ Ici (0 : ℝ), u t ∈ negOrthant F := fun t ht f ↦ by
    have ht0 : 0 ≤ t := ht
    have hexp_le : Real.exp (-rate f * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hrate f])
    have hconv : u t f = Real.exp (-rate f * t) * u₀ f +
        (1 - Real.exp (-rate f * t)) * uStar f := by dsimp only [u, diagRelaxTraj]; ring
    rw [hconv]
    exact add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (Real.exp_pos _) (mem_negOrthant_iff.mp hu₀ f))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hexp_le)
        (mem_negOrthant_iff.mp huStar f).le)
  have hu_sol : ODE.IsGlobalForwardODESol v (negOrthant F) u₀ u := by
    have huniv := isGlobalForwardODESol_univ_of_diagRelax hv_eq u₀
    rw [ODE.isGlobalForwardODESol_iff] at huniv ⊢
    exact ⟨huniv.1, hu_mem, huniv.2.2⟩
  have hlip : LocallyLipschitzOn (negOrthant F) v :=
    (hv_cd.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  let α : ℝ := if hF : Nonempty F then
    Finset.univ.inf' (@Finset.univ_nonempty F _ hF) rate else 1
  have hα_pos : 0 < α := by
    dsimp only [α]
    split_ifs with hF
    · exact (Finset.lt_inf'_iff _).mpr fun f _ ↦ hrate f
    · exact zero_lt_one
  have hα_le : ∀ f : F, α ≤ rate f := fun f ↦ by
    have hF : Nonempty F := ⟨f⟩
    simpa only [α, hF, ↓reduceDIte] using Finset.inf'_le rate (Finset.mem_univ f)
  refine ⟨u, hu_sol, fun w hw ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hlip hw hu_sol,
    max 1 ‖u₀ - uStar‖, zero_lt_one.trans_le (le_max_left _ _), α, hα_pos, fun t ht ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun f ↦ ?_
  have hsub : u t f - uStar f = (u₀ f - uStar f) * Real.exp (-rate f * t) := by
    dsimp only [u, diagRelaxTraj]; ring
  have hexp_mono : Real.exp (-rate f * t) ≤ Real.exp (-α * t) :=
    Real.exp_le_exp.mpr (by nlinarith [hα_le f])
  calc ‖(u t - uStar) f‖
      = |u₀ f - uStar f| * Real.exp (-rate f * t) := by
        rw [Pi.sub_apply, hsub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ ‖u₀ - uStar‖ * Real.exp (-α * t) :=
        mul_le_mul (norm_le_pi_norm (u₀ - uStar) f) hexp_mono (Real.exp_pos _).le (norm_nonneg _)
    _ ≤ max 1 ‖u₀ - uStar‖ * Real.exp (-α * t) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma exists_global_exp_decay_univ_of_diagRelax {F : Type*} [Fintype F]
    {v : (F → ℝ) → (F → ℝ)} {rate uStar : F → ℝ} (hv_cd : ContDiff ℝ ⊤ v)
    (hv_eq : ∀ u f, v u f = -rate f * (u f - uStar f))
    (hrate : ∀ f : F, 0 < rate f) (huStar : uStar ∈ negOrthant F) (r₀ : F → ℝ) :
    ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (radiusFlowField v) Set.univ r₀ r ∧
      (∀ w : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (radiusFlowField v) Set.univ r₀ w → EqOn w r (Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
        ∀ t ≥ (0 : ℝ), ‖r t - radiusVecOfU uStar‖ ≤ C * Real.exp (-α * t) := by
  obtain ⟨u, hu_sol, hu_uniq, C, hC, α, hα, hdec⟩ :=
    exists_global_exp_decay_negOrthant_of_diagRelax hv_cd hv_eq hrate huStar
      (uVecOfRadius_mem_negOrthant r₀)
  have hr_sol : ODE.IsGlobalForwardODESol (radiusFlowField v) Set.univ r₀
      (fun t ↦ radiusVecOfU (u t)) := by
    simpa only [radiusVecOfU_uVecOfRadius] using isGlobalForwardODESol_radiusVecOfU hu_sol
  have hr_uniq : ∀ z : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (radiusFlowField v) Set.univ r₀ z →
      EqOn z (fun t ↦ radiusVecOfU (u t)) (Ici 0) := fun z hz t ht ↦ by
    simpa only [radiusVecOfU_uVecOfRadius] using
      congrArg radiusVecOfU (hu_uniq _ (isGlobalForwardODESol_radiusFlowField_iff.mp hz) ht)
  obtain ⟨C', hC', hdec'⟩ := exists_radius_exp_decay_of_uVec_exp_decay (rStar := radiusVecOfU uStar)
    hu_sol.continuousOn (fun _ ht ↦ hu_sol.mem_domain ht) hC hα
    (by rwa [uVecOfRadius_radiusVecOfU huStar])
  exact ⟨fun t ↦ radiusVecOfU (u t), hr_sol, hr_uniq, C', hC', α, hα, hdec'⟩

private lemma diagFlowU_global_conv_iff {F : Type*} [Fintype F] {v : (F → ℝ) → (F → ℝ)}
    {rate uStar : F → ℝ} (hv_cd : ContDiff ℝ ⊤ v)
    (hv_eq : ∀ u f, v u f = -rate f * (u f - uStar f)) (hrate : ∀ f : F, 0 < rate f) :
    (∀ u₀ ∈ negOrthant F,
      ∃ u : ℝ → F → ℝ, ODE.IsGlobalForwardODESol v (negOrthant F) u₀ u ∧
        (∀ w : ℝ → F → ℝ, ODE.IsGlobalForwardODESol v (negOrthant F) u₀ w → EqOn w u (Ici 0)) ∧
        ∃ zStar ∈ negOrthant F, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
          ∀ t ≥ (0 : ℝ), ‖u t - zStar‖ ≤ C * Real.exp (-α * t)) ↔
      uStar ∈ negOrthant F := by
  refine ⟨fun hconv f ↦ ?_, fun huStar u₀ hu₀ ↦ ?_⟩
  · obtain ⟨u, hu_sol, _, zStar, hzStar, C, _, α, hα, hdec⟩ :=
      hconv (fun _ ↦ -1) (fun _ ↦ neg_one_lt_zero)
    have hzero := eq_zero_of_isGlobalForwardODESol_exp_decay hu_sol hα hdec
      hv_cd.continuous.continuousAt.continuousWithinAt
    have hf := congrFun hzero f
    rw [hv_eq, Pi.zero_apply, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (hrate f).ne'),
      sub_eq_zero] at hf
    exact hf ▸ mem_negOrthant_iff.mp hzStar f
  · obtain ⟨u, hu_sol, hu_uniq, C, hC, α, hα, hdec⟩ :=
      exists_global_exp_decay_negOrthant_of_diagRelax hv_cd hv_eq hrate huStar hu₀
    exact ⟨u, hu_sol, hu_uniq, uStar, huStar, C, hC, α, hα, hdec⟩

private lemma diagFlowR_global_conv_iff {F : Type*} [Fintype F] {v : (F → ℝ) → (F → ℝ)}
    {rate uStar : F → ℝ} (hv_cd : ContDiff ℝ ⊤ v)
    (hv_eq : ∀ u f, v u f = -rate f * (u f - uStar f)) (hrate : ∀ f : F, 0 < rate f) :
    (∀ r₀ : F → ℝ,
      ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (radiusFlowField v) Set.univ r₀ r ∧
        (∀ w : ℝ → F → ℝ,
          ODE.IsGlobalForwardODESol (radiusFlowField v) Set.univ r₀ w → EqOn w r (Ici 0)) ∧
        ∃ rStar : F → ℝ, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
          ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      uStar ∈ negOrthant F := by
  refine ⟨fun hconv f ↦ ?_, fun huStar r₀ ↦ ?_⟩
  · obtain ⟨r, hr_sol, _, rStar, C, _, α, hα, hdec⟩ := hconv 0
    have hzero := eq_zero_of_isGlobalForwardODESol_exp_decay hr_sol hα hdec
      (contDiff_radiusFlowField_of_contDiff hv_cd).continuous.continuousAt.continuousWithinAt
    have hf := congrFun hzero f
    have hpre : (1 / 2 : ℝ) * Real.exp (rStar f) ≠ 0 :=
      mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
    rw [radiusFlowField_apply, Pi.zero_apply, mul_eq_zero, or_iff_right hpre, hv_eq, mul_eq_zero,
      or_iff_right (neg_ne_zero.mpr (hrate f).ne'), sub_eq_zero] at hf
    exact hf ▸ mem_negOrthant_iff.mp (uVecOfRadius_mem_negOrthant rStar) f
  · obtain ⟨r, hr_sol, hr_uniq, C', hC', α, hα, hdec'⟩ :=
      exists_global_exp_decay_univ_of_diagRelax hv_cd hv_eq hrate huStar r₀
    exact ⟨r, hr_sol, hr_uniq, radiusVecOfU uStar, C', hC', α, hα, hdec'⟩

private lemma not_exists_tendsto_of_diagFlow {F : Type*} [Fintype F]
    {v : (F → ℝ) → (F → ℝ)} {rate uStar : F → ℝ}
    (hv_cd : ContDiff ℝ ⊤ v) (hv_eq : ∀ u f, v u f = -rate f * (u f - uStar f))
    {f₀ : F} (hrate₀ : 0 < rate f₀) (huStar₀ : 0 ≤ uStar f₀) :
    (¬ ∃ u₀ : F → ℝ, ∃ u : ℝ → F → ℝ, ∃ zStar ∈ negOrthant F,
        ODE.IsGlobalForwardODESol v (negOrthant F) u₀ u ∧ Tendsto u atTop (𝓝 zStar)) ∧
    (¬ ∃ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ, ∃ rStar : F → ℝ,
        ODE.IsGlobalForwardODESol (radiusFlowField v) Set.univ r₀ r ∧
          Tendsto r atTop (𝓝 rStar)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, u, zStar, hzStar, hu_sol, hlim⟩
    have hf := congrFun (eq_zero_of_isGlobalForwardODESol_tendsto hu_sol hlim
      hv_cd.continuous.continuousAt.continuousWithinAt) f₀
    rw [hv_eq, Pi.zero_apply, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hrate₀.ne'),
      sub_eq_zero] at hf
    linarith [mem_negOrthant_iff.mp hzStar f₀]
  · rintro ⟨_, r, rStar, hr_sol, hlim⟩
    have hf := congrFun (eq_zero_of_isGlobalForwardODESol_tendsto hr_sol hlim
      (contDiff_radiusFlowField_of_contDiff hv_cd).continuous.continuousAt.continuousWithinAt) f₀
    have hpre : (1 / 2 : ℝ) * Real.exp (rStar f₀) ≠ 0 :=
      mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
    rw [radiusFlowField_apply, Pi.zero_apply, mul_eq_zero, or_iff_right hpre, hv_eq, mul_eq_zero,
      or_iff_right (neg_ne_zero.mpr hrate₀.ne'), sub_eq_zero] at hf
    linarith [mem_negOrthant_iff.mp (uVecOfRadius_mem_negOrthant rStar) f₀]

private lemma ricciFlowU_diag_eq {V E F : Type*} [Fintype E] [DecidableEq F]
    (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat u : F → ℝ) (f : F) :
    horoRicciFlowU S δ θ KHat u f =
      -horoFaceScale S δ θ f * (u f - horoEquilibriumU S δ θ KHat f) := by
  have hne := horoFaceScale_ne_zero S hθ f
  rw [horoRicciFlowU_apply, horoCurvatureU_apply, horoEquilibriumU_apply]; field_simp [hne]; ring

section FlowConvergence

variable {V E F : Type*} [Fintype E] [Fintype F] [DecidableEq F]

private lemma calabiFlowU_diag_eq (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat u : F → ℝ) (f : F) :
    horoCalabiFlowU S δ θ KHat u f =
      -(horoFaceScale S δ θ f ^ 2) * (u f - horoEquilibriumU S δ θ KHat f) := by
  have hne := horoFaceScale_ne_zero S hθ f
  rw [horoCalabiFlowU_eq_faceScale_mul, horoCurvatureU_apply, horoEquilibriumU_apply]
  field_simp [hne]; ring

/-- **Global existence, uniqueness, and exponential convergence of the combinatorial Ricci flow in
conformal coordinates**: for admissible edge angles `θ e ∈ angleInterval δ` and any target function
`KHat : F → ℝ`, every initial datum `u₀ ∈ negOrthant F` admits a global forward solution (unique on
`[0, ∞)`) in `negOrthant F` converging exponentially fast to a point of `negOrthant F` if and only
if `0 < KHat f` for every face `f : F`. -/
theorem horoRicciFlowU_global_conv_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∀ u₀ ∈ negOrthant F,
      ∃ u : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoRicciFlowU S δ θ KHat) (negOrthant F) u₀ u ∧
        (∀ w : ℝ → F → ℝ,
          ODE.IsGlobalForwardODESol (horoRicciFlowU S δ θ KHat) (negOrthant F) u₀ w →
            EqOn w u (Ici 0)) ∧
        ∃ uStar ∈ negOrthant F, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
          ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ f : F, 0 < KHat f :=
  (diagFlowU_global_conv_iff (contDiff_horoRicciFlowU S δ θ KHat)
    (ricciFlowU_diag_eq S hθ KHat) (horoFaceScale_pos S hθ)).trans
    (horoEquilibriumU_mem_negOrthant_iff S hθ KHat)

/-- **Global existence, uniqueness, and exponential convergence of the combinatorial Calabi flow in
conformal coordinates**: for admissible edge angles `θ e ∈ angleInterval δ` and any target function
`KHat : F → ℝ`, every initial datum `u₀ ∈ negOrthant F` admits a global forward solution (unique on
`[0, ∞)`) in `negOrthant F` converging exponentially fast to a point of `negOrthant F` if and only
if `0 < KHat f` for every face `f : F`. -/
theorem horoCalabiFlowU_global_conv_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∀ u₀ ∈ negOrthant F,
      ∃ u : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoCalabiFlowU S δ θ KHat) (negOrthant F) u₀ u ∧
        (∀ w : ℝ → F → ℝ,
          ODE.IsGlobalForwardODESol (horoCalabiFlowU S δ θ KHat) (negOrthant F) u₀ w →
            EqOn w u (Ici 0)) ∧
        ∃ uStar ∈ negOrthant F, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
          ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ f : F, 0 < KHat f :=
  (diagFlowU_global_conv_iff (contDiff_horoCalabiFlowU S δ θ KHat)
    (calabiFlowU_diag_eq S hθ KHat) (fun f ↦ sq_pos_of_pos (horoFaceScale_pos S hθ f))).trans
    (horoEquilibriumU_mem_negOrthant_iff S hθ KHat)

/-- **Global existence, uniqueness, and exponential convergence of the combinatorial Ricci flow in
radius coordinates**: for admissible edge angles `θ e ∈ angleInterval δ` and any target function
`KHat : F → ℝ`, every initial radius vector `r₀ : F → ℝ` admits a global forward solution (unique
on `[0, ∞)`) converging exponentially fast in `F → ℝ` if and only if `0 < KHat f` for every face
`f : F`. -/
theorem horoRicciFlowR_global_conv_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∀ r₀ : F → ℝ,
      ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoRicciFlowR S δ θ KHat) Set.univ r₀ r ∧
        (∀ w : ℝ → F → ℝ,
          ODE.IsGlobalForwardODESol (horoRicciFlowR S δ θ KHat) Set.univ r₀ w →
            EqOn w r (Ici 0)) ∧
        ∃ rStar : F → ℝ, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
          ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ f : F, 0 < KHat f :=
  (diagFlowR_global_conv_iff (contDiff_horoRicciFlowU S δ θ KHat)
    (ricciFlowU_diag_eq S hθ KHat) (horoFaceScale_pos S hθ)).trans
    (horoEquilibriumU_mem_negOrthant_iff S hθ KHat)

/-- **Global existence, uniqueness, and exponential convergence of the combinatorial Calabi flow in
radius coordinates**: for admissible edge angles `θ e ∈ angleInterval δ` and any target function
`KHat : F → ℝ`, every initial radius vector `r₀ : F → ℝ` admits a global forward solution (unique
on `[0, ∞)`) converging exponentially fast in `F → ℝ` if and only if `0 < KHat f` for every face
`f : F`. -/
theorem horoCalabiFlowR_global_conv_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∀ r₀ : F → ℝ,
      ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoCalabiFlowR S δ θ KHat) Set.univ r₀ r ∧
        (∀ w : ℝ → F → ℝ,
          ODE.IsGlobalForwardODESol (horoCalabiFlowR S δ θ KHat) Set.univ r₀ w →
            EqOn w r (Ici 0)) ∧
        ∃ rStar : F → ℝ, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
          ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ f : F, 0 < KHat f :=
  (diagFlowR_global_conv_iff (contDiff_horoCalabiFlowU S δ θ KHat)
    (calabiFlowU_diag_eq S hθ KHat) (fun f ↦ sq_pos_of_pos (horoFaceScale_pos S hθ f))).trans
    (horoEquilibriumU_mem_negOrthant_iff S hθ KHat)

/-- **Combined radius-coordinate equivalence for both combinatorial Ricci and Calabi flows**: for
admissible edge angles `θ e ∈ angleInterval δ` and any target function `KHat : F → ℝ`, both
`horoRicciFlowR` and `horoCalabiFlowR` have global forward solutions (unique on `[0, ∞)`)
converging exponentially fast for all initial data if and only if `0 < KHat f` for every `f : F`. -/
theorem horoFlowsR_global_conv_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    ((∀ r₀ : F → ℝ,
        ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoRicciFlowR S δ θ KHat) Set.univ r₀ r ∧
          (∀ w : ℝ → F → ℝ,
            ODE.IsGlobalForwardODESol (horoRicciFlowR S δ θ KHat) Set.univ r₀ w →
              EqOn w r (Ici 0)) ∧
          ∃ rStar : F → ℝ, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ∧
      (∀ r₀ : F → ℝ,
        ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoCalabiFlowR S δ θ KHat) Set.univ r₀ r ∧
          (∀ w : ℝ → F → ℝ,
            ODE.IsGlobalForwardODESol (horoCalabiFlowR S δ θ KHat) Set.univ r₀ w →
              EqOn w r (Ici 0)) ∧
          ∃ rStar : F → ℝ, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t))) ↔
      ∀ f : F, 0 < KHat f := by
  rw [horoRicciFlowR_global_conv_iff S hθ KHat, horoCalabiFlowR_global_conv_iff S hθ KHat,
    and_self]

/-- **Uniform prescribed-curvature convergence of `horoRicciFlowU`**: there exists a uniform
`uStar ∈ negOrthant F` realizing `horoCurvatureU S δ θ uStar = KHat` to which every initial datum
`u₀ ∈ negOrthant F` converges exponentially fast along a unique global forward trajectory if and
only if `0 < KHat f` for every face `f : F`. -/
theorem horoRicciFlowU_prescribed_conv_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∃ uStar ∈ negOrthant F, horoCurvatureU S δ θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F,
        ∃ u : ℝ → F → ℝ,
          ODE.IsGlobalForwardODESol (horoRicciFlowU S δ θ KHat) (negOrthant F) u₀ u ∧
          (∀ w : ℝ → F → ℝ,
            ODE.IsGlobalForwardODESol (horoRicciFlowU S δ θ KHat) (negOrthant F) u₀ w →
              EqOn w u (Ici 0)) ∧
          ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ f : F, 0 < KHat f := by
  refine ⟨by rintro ⟨uStar, huStar, rfl, _⟩ f; exact horoCurvatureU_pos S hθ huStar f, fun hK ↦ ?_⟩
  have huStar := (horoEquilibriumU_mem_negOrthant_iff S hθ KHat).mpr hK
  exact ⟨horoEquilibriumU S δ θ KHat, huStar, horoCurvatureU_horoEquilibriumU S hθ KHat,
    fun _ hu₀ ↦ exists_global_exp_decay_negOrthant_of_diagRelax
      (contDiff_horoRicciFlowU S δ θ KHat) (ricciFlowU_diag_eq S hθ KHat)
      (horoFaceScale_pos S hθ) huStar hu₀⟩

/-- **Uniform prescribed-curvature convergence of `horoCalabiFlowU`**: there exists a uniform
`uStar ∈ negOrthant F` realizing `horoCurvatureU S δ θ uStar = KHat` to which every initial datum
`u₀ ∈ negOrthant F` converges exponentially fast along a unique global forward trajectory if and
only if `0 < KHat f` for every face `f : F`. -/
theorem horoCalabiFlowU_prescribed_conv_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∃ uStar ∈ negOrthant F, horoCurvatureU S δ θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F,
        ∃ u : ℝ → F → ℝ,
          ODE.IsGlobalForwardODESol (horoCalabiFlowU S δ θ KHat) (negOrthant F) u₀ u ∧
          (∀ w : ℝ → F → ℝ,
            ODE.IsGlobalForwardODESol (horoCalabiFlowU S δ θ KHat) (negOrthant F) u₀ w →
              EqOn w u (Ici 0)) ∧
          ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ f : F, 0 < KHat f := by
  refine ⟨by rintro ⟨uStar, huStar, rfl, _⟩ f; exact horoCurvatureU_pos S hθ huStar f, fun hK ↦ ?_⟩
  have huStar := (horoEquilibriumU_mem_negOrthant_iff S hθ KHat).mpr hK
  exact ⟨horoEquilibriumU S δ θ KHat, huStar, horoCurvatureU_horoEquilibriumU S hθ KHat,
    fun _ hu₀ ↦ exists_global_exp_decay_negOrthant_of_diagRelax
      (contDiff_horoCalabiFlowU S δ θ KHat) (calabiFlowU_diag_eq S hθ KHat)
      (fun f ↦ sq_pos_of_pos (horoFaceScale_pos S hθ f)) huStar hu₀⟩

/-- **Uniform prescribed-curvature convergence of `horoRicciFlowR`**: there exists a uniform radius
vector `rStar : F → ℝ` realizing `horoCurvature S δ θ rStar = KHat` to which every initial radius
`r₀ : F → ℝ` converges exponentially fast along a unique global forward trajectory if and only if
`0 < KHat f` for every face `f : F`. -/
theorem horoRicciFlowR_prescribed_conv_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∃ rStar : F → ℝ, horoCurvature S δ θ rStar = KHat ∧
      ∀ r₀ : F → ℝ,
        ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoRicciFlowR S δ θ KHat) Set.univ r₀ r ∧
          (∀ w : ℝ → F → ℝ,
            ODE.IsGlobalForwardODESol (horoRicciFlowR S δ θ KHat) Set.univ r₀ w →
              EqOn w r (Ici 0)) ∧
          ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ f : F, 0 < KHat f := by
  refine ⟨by rintro ⟨rStar, rfl, _⟩ f; exact horoCurvature_pos S hθ rStar f, fun hK ↦ ?_⟩
  have huStar := (horoEquilibriumU_mem_negOrthant_iff S hθ KHat).mpr hK
  exact ⟨horoEquilibriumR S δ θ KHat, horoCurvature_horoEquilibriumR S hθ hK, fun r₀ ↦ by
    rw [horoEquilibriumR_def, horoRicciFlowR_def]
    exact exists_global_exp_decay_univ_of_diagRelax (contDiff_horoRicciFlowU S δ θ KHat)
      (ricciFlowU_diag_eq S hθ KHat) (horoFaceScale_pos S hθ) huStar r₀⟩

/-- **Uniform prescribed-curvature convergence of `horoCalabiFlowR`**: there exists a uniform radius
vector `rStar : F → ℝ` realizing `horoCurvature S δ θ rStar = KHat` to which every initial radius
`r₀ : F → ℝ` converges exponentially fast along a unique global forward trajectory if and only if
`0 < KHat f` for every face `f : F`. -/
theorem horoCalabiFlowR_prescribed_conv_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∃ rStar : F → ℝ, horoCurvature S δ θ rStar = KHat ∧
      ∀ r₀ : F → ℝ,
        ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoCalabiFlowR S δ θ KHat) Set.univ r₀ r ∧
          (∀ w : ℝ → F → ℝ,
            ODE.IsGlobalForwardODESol (horoCalabiFlowR S δ θ KHat) Set.univ r₀ w →
              EqOn w r (Ici 0)) ∧
          ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ f : F, 0 < KHat f := by
  refine ⟨by rintro ⟨rStar, rfl, _⟩ f; exact horoCurvature_pos S hθ rStar f, fun hK ↦ ?_⟩
  have huStar := (horoEquilibriumU_mem_negOrthant_iff S hθ KHat).mpr hK
  exact ⟨horoEquilibriumR S δ θ KHat, horoCurvature_horoEquilibriumR S hθ hK, fun r₀ ↦ by
    rw [horoEquilibriumR_def, horoCalabiFlowR_def]
    exact exists_global_exp_decay_univ_of_diagRelax (contDiff_horoCalabiFlowU S δ θ KHat)
      (calabiFlowU_diag_eq S hθ KHat) (fun f ↦ sq_pos_of_pos (horoFaceScale_pos S hθ f)) huStar r₀⟩

/-- **Combined uniform prescribed-curvature equivalence for `horoRicciFlowR` and
`horoCalabiFlowR`**: there exists a common radius vector `rStar : F → ℝ` realizing
`horoCurvature S δ θ rStar = KHat` to which both flows converge exponentially fast from every
initial radius `r₀ : F → ℝ` if and only if `0 < KHat f` for every face `f : F`. -/
theorem horoFlowsR_prescribed_conv_iff (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    (∃ rStar : F → ℝ, horoCurvature S δ θ rStar = KHat ∧
      (∀ r₀ : F → ℝ,
        ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoRicciFlowR S δ θ KHat) Set.univ r₀ r ∧
          (∀ w : ℝ → F → ℝ,
            ODE.IsGlobalForwardODESol (horoRicciFlowR S δ θ KHat) Set.univ r₀ w →
              EqOn w r (Ici 0)) ∧
          ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ∧
      (∀ r₀ : F → ℝ,
        ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoCalabiFlowR S δ θ KHat) Set.univ r₀ r ∧
          (∀ w : ℝ → F → ℝ,
            ODE.IsGlobalForwardODESol (horoCalabiFlowR S δ θ KHat) Set.univ r₀ w →
              EqOn w r (Ici 0)) ∧
          ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t))) ↔
      ∀ f : F, 0 < KHat f := by
  refine ⟨by rintro ⟨rStar, rfl, _⟩ f; exact horoCurvature_pos S hθ rStar f, fun hK ↦ ?_⟩
  obtain ⟨r₁, hr₁K, hR⟩ := (horoRicciFlowR_prescribed_conv_iff S hθ KHat).mpr hK
  obtain ⟨r₂, hr₂K, hC⟩ := (horoCalabiFlowR_prescribed_conv_iff S hθ KHat).mpr hK
  have heq := ((existsUnique_horoCurvature_iff S hθ KHat).mpr hK).unique hr₂K hr₁K
  exact ⟨r₁, hr₁K, hR, heq ▸ hC⟩

/-- When `KHat f₀ ≤ 0` for some face `f₀`, no global forward trajectory of `horoRicciFlowU` or
`horoCalabiFlowU` in `negOrthant F` can converge to any point of `negOrthant F`, and no global
forward trajectory of `horoRicciFlowR` or `horoCalabiFlowR` can converge in `F → ℝ`. -/
theorem not_exists_tendsto_horoFlows_of_nonpos (S : CellularSurface V E F) {δ : ℤ} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ angleInterval δ) {KHat : F → ℝ} {f₀ : F} (hf₀ : KHat f₀ ≤ 0) :
    (¬ ∃ u₀ : F → ℝ, ∃ u : ℝ → F → ℝ, ∃ uStar ∈ negOrthant F,
        ODE.IsGlobalForwardODESol (horoRicciFlowU S δ θ KHat) (negOrthant F) u₀ u ∧
          Tendsto u atTop (𝓝 uStar)) ∧
    (¬ ∃ u₀ : F → ℝ, ∃ u : ℝ → F → ℝ, ∃ uStar ∈ negOrthant F,
        ODE.IsGlobalForwardODESol (horoCalabiFlowU S δ θ KHat) (negOrthant F) u₀ u ∧
          Tendsto u atTop (𝓝 uStar)) ∧
    (¬ ∃ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ, ∃ rStar : F → ℝ,
        ODE.IsGlobalForwardODESol (horoRicciFlowR S δ θ KHat) Set.univ r₀ r ∧
          Tendsto r atTop (𝓝 rStar)) ∧
    (¬ ∃ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ, ∃ rStar : F → ℝ,
        ODE.IsGlobalForwardODESol (horoCalabiFlowR S δ θ KHat) Set.univ r₀ r ∧
          Tendsto r atTop (𝓝 rStar)) := by
  have huStar₀ : 0 ≤ horoEquilibriumU S δ θ KHat f₀ :=
    div_nonneg (neg_nonneg.mpr hf₀) (horoFaceScale_pos S hθ f₀).le
  have hR := not_exists_tendsto_of_diagFlow (contDiff_horoRicciFlowU S δ θ KHat)
    (ricciFlowU_diag_eq S hθ KHat) (horoFaceScale_pos S hθ f₀) huStar₀
  have hC := not_exists_tendsto_of_diagFlow (contDiff_horoCalabiFlowU S δ θ KHat)
    (calabiFlowU_diag_eq S hθ KHat) (sq_pos_of_pos (horoFaceScale_pos S hθ f₀)) huStar₀
  exact ⟨hR.1, hC.1, hR.2, hC.2⟩

/-- **Finite-time blow-up / boundary exit when `KHat f₀ < 0`**: if `KHat f₀ < 0` at some face `f₀`,
then no initial datum `u₀ ∈ negOrthant F` admits a global forward solution of `horoRicciFlowU` in
`negOrthant F`, and no initial radius `r₀ : F → ℝ` admits a global forward solution of
`horoRicciFlowR` on `F → ℝ`. -/
theorem not_exists_globalForwardODESol_horoRicciFlow_of_neg (S : CellularSurface V E F) {δ : ℤ}
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) {KHat : F → ℝ} {f₀ : F}
    (hf₀ : KHat f₀ < 0) :
    (∀ u₀ ∈ negOrthant F,
      ¬ ∃ u : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoRicciFlowU S δ θ KHat)
        (negOrthant F) u₀ u) ∧
    (∀ r₀ : F → ℝ,
      ¬ ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoRicciFlowR S δ θ KHat) Set.univ r₀ r) := by
  have hno_u : ∀ u₀ ∈ negOrthant F,
      ¬ ∃ u : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (horoRicciFlowU S δ θ KHat)
        (negOrthant F) u₀ u := by
    intro u₀ hu₀ ⟨u, hu_sol⟩
    have hA : 0 < horoFaceScale S δ θ f₀ := horoFaceScale_pos S hθ f₀
    have huStar_pos : 0 < horoEquilibriumU S δ θ KHat f₀ :=
      div_pos (neg_pos.mpr hf₀) hA
    have hu₀_neg : u₀ f₀ < 0 := mem_negOrthant_iff.mp hu₀ f₀
    let ratio : ℝ := (horoEquilibriumU S δ θ KHat f₀ - u₀ f₀) / horoEquilibriumU S δ θ KHat f₀
    have hratio_gt : 1 < ratio := by dsimp only [ratio]; rw [one_lt_div huStar_pos]; linarith
    let T : ℝ := Real.log ratio / horoFaceScale S δ θ f₀
    have hT_nonneg : 0 ≤ T := div_nonneg (Real.log_pos hratio_gt).le hA.le
    have hlip : LocallyLipschitzOn Set.univ (horoRicciFlowU S δ θ KHat) :=
      ((contDiff_horoRicciFlowU S δ θ KHat).of_le (by simp)).locallyLipschitz.locallyLipschitzOn
    have heqT := ODE.eqOn_Ici_of_locallyLipschitzOn hlip (hu_sol.mono_domain (Set.subset_univ _))
      (isGlobalForwardODESol_univ_of_diagRelax (ricciFlowU_diag_eq S hθ KHat) u₀) hT_nonneg
    have huT_neg : u T f₀ < 0 := mem_negOrthant_iff.mp (hu_sol.mem_domain hT_nonneg) f₀
    rw [heqT] at huT_neg
    dsimp only [diagRelaxTraj] at huT_neg
    have hexpT : Real.exp (-horoFaceScale S δ θ f₀ * T) = 1 / ratio := by
      have hmul : -horoFaceScale S δ θ f₀ * T = -Real.log ratio := by
        dsimp only [T]; field_simp [hA.ne']
      rw [hmul, Real.exp_neg, Real.exp_log (zero_lt_one.trans hratio_gt), one_div]
    rw [hexpT] at huT_neg
    have hzero : horoEquilibriumU S δ θ KHat f₀ +
        (u₀ f₀ - horoEquilibriumU S δ θ KHat f₀) * (1 / ratio) = 0 := by
      have hnum : horoEquilibriumU S δ θ KHat f₀ - u₀ f₀ ≠ 0 := by linarith
      dsimp only [ratio]; field_simp [huStar_pos.ne', hnum]; ring
    linarith
  refine ⟨hno_u, fun r₀ ⟨r, hr_sol⟩ ↦ hno_u (uVecOfRadius r₀) (uVecOfRadius_mem_negOrthant r₀) ?_⟩
  rw [horoRicciFlowR_def, isGlobalForwardODESol_radiusFlowField_iff] at hr_sol
  exact ⟨fun t ↦ uVecOfRadius (r t), hr_sol⟩

end FlowConvergence

/-! ### 5. Concrete Surface Witnesses on `twoFaceSurface` for `δ = 1, 0, -1` -/

section ConcreteWitnesses

/-- On `twoFaceSurface`, any constant edge angle `θ = fun _ ↦ θ₀` produces face scale
`3 * horoTriScale δ θ₀` at both faces `f = 0` and `f = 1`. -/
theorem horoFaceScale_twoFaceSurface_const (δ : ℤ) (θ₀ : ℝ) (f : Fin 2) :
    horoFaceScale twoFaceSurface δ (fun _ ↦ θ₀) f = 3 * horoTriScale δ θ₀ := by
  rw [horoFaceScale_def]
  fin_cases f <;> simp

/-- Active `[Nontrivial]` witness template on `twoFaceSurface` for any `δ : ℤ` and admissible
constant edge angle `θ₀ ∈ angleInterval δ`: `rStar = ![0, -1]` is the unique radius vector
realizing `KHat = ![6 * s, 6 * s * exp 1]` (`s = horoTriScale δ θ₀ > 0`), and both
`horoRicciFlowR` and `horoCalabiFlowR` start with nonzero velocity at `r₀ = ![0, 0]` and converge
exponentially fast to `![0, -1]`. -/
theorem twoFaceSurface_horo_pos_witness_of_mem {δ : ℤ} {θ₀ : ℝ} (hθ₀ : θ₀ ∈ angleInterval δ) :
    let s := horoTriScale δ θ₀
    let KHat : Fin 2 → ℝ := ![6 * s, 6 * s * Real.exp 1]
    (∃! r : Fin 2 → ℝ, horoCurvature twoFaceSurface δ (fun _ ↦ θ₀) r = KHat) ∧
      horoCurvature twoFaceSurface δ (fun _ ↦ θ₀) ![0, -1] = KHat ∧
      horoRicciFlowR twoFaceSurface δ (fun _ ↦ θ₀) KHat ![0, 0] ≠ 0 ∧
      horoCalabiFlowR twoFaceSurface δ (fun _ ↦ θ₀) KHat ![0, 0] ≠ 0 ∧
      (∃ r : ℝ → Fin 2 → ℝ,
        ODE.IsGlobalForwardODESol (horoRicciFlowR twoFaceSurface δ (fun _ ↦ θ₀) KHat)
          Set.univ ![0, 0] r ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - ![0, -1]‖ ≤ C * Real.exp (-α * t)) ∧
      (∃ r : ℝ → Fin 2 → ℝ,
        ODE.IsGlobalForwardODESol (horoCalabiFlowR twoFaceSurface δ (fun _ ↦ θ₀) KHat)
          Set.univ ![0, 0] r ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - ![0, -1]‖ ≤ C * Real.exp (-α * t)) := by
  intro s KHat
  have hθ : ∀ _ : Fin 3, θ₀ ∈ angleInterval δ := fun _ ↦ hθ₀
  have hs : 0 < s := horoTriScale_pos_of_mem_angleInterval hθ₀
  have hKHat : ∀ f : Fin 2, 0 < KHat f := fun f ↦ by
    fin_cases f <;> simp only [KHat, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> positivity
  have hex_uniq : ∃! r : Fin 2 → ℝ, horoCurvature twoFaceSurface δ (fun _ ↦ θ₀) r = KHat :=
    (existsUnique_horoCurvature_iff twoFaceSurface hθ KHat).mpr hKHat
  have hrStar : horoCurvature twoFaceSurface δ (fun _ ↦ θ₀) ![0, -1] = KHat := by
    ext f
    rw [horoCurvature_apply, horoFaceScale_twoFaceSurface_const]
    fin_cases f <;> simp [KHat, s] <;> ring
  have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hricci_ne : horoRicciFlowR twoFaceSurface δ (fun _ ↦ θ₀) KHat ![0, 0] ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    rw [horoRicciFlowR_apply, horoCurvature_apply, horoFaceScale_twoFaceSurface_const,
      genRadiusFlowFactor_zero_left] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_zero, Real.exp_zero, KHat, s,
      Pi.zero_apply] at h1
    nlinarith
  have hcalabi_ne : horoCalabiFlowR twoFaceSurface δ (fun _ ↦ θ₀) KHat ![0, 0] ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    rw [horoCalabiFlowR_apply, mulVec_horoLaplacianU_apply, Pi.sub_apply, horoCurvature_apply,
      horoFaceScale_twoFaceSurface_const, genRadiusFlowFactor_zero_left] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_zero, Real.exp_zero, KHat, s,
      Pi.zero_apply] at h1
    have hpos : 0 < horoTriScale δ θ₀ ^ 2 * (Real.exp 1 - 1) :=
      mul_pos (sq_pos_of_pos hs) (sub_pos.mpr hexp_gt)
    nlinarith
  obtain ⟨rStar, hrStar_K, hR, hC⟩ :=
    (horoFlowsR_prescribed_conv_iff twoFaceSurface hθ KHat).mpr hKHat
  have hr_eq : rStar = ![0, -1] := hex_uniq.unique hrStar_K hrStar
  obtain ⟨r₁, hr₁_sol, _, C₁, hC₁, α₁, hα₁, hdec₁⟩ := hR ![0, 0]
  obtain ⟨r₂, hr₂_sol, _, C₂, hC₂, α₂, hα₂, hdec₂⟩ := hC ![0, 0]
  exact ⟨hex_uniq, hrStar, hricci_ne, hcalabi_ne,
    ⟨r₁, hr₁_sol, C₁, hC₁, α₁, hα₁, hr_eq ▸ hdec₁⟩,
    ⟨r₂, hr₂_sol, C₂, hC₂, α₂, hα₂, hr_eq ▸ hdec₂⟩⟩

/-- Concrete active `[Nontrivial]` witness on `twoFaceSurface` for `δ = 1` (`θ = π / 2 ∈ (0, π)`,
`KHat = ![6, 6 * exp 1]`, unique radius `rStar = ![0, -1]`). -/
theorem twoFaceSurface_horo_pos_witness_one :
    let KHat : Fin 2 → ℝ := ![6, 6 * Real.exp 1]
    (∃! r : Fin 2 → ℝ, horoCurvature twoFaceSurface 1 (fun _ ↦ Real.pi / 2) r = KHat) ∧
      horoCurvature twoFaceSurface 1 (fun _ ↦ Real.pi / 2) ![0, -1] = KHat ∧
      horoRicciFlowR twoFaceSurface 1 (fun _ ↦ Real.pi / 2) KHat ![0, 0] ≠ 0 ∧
      horoCalabiFlowR twoFaceSurface 1 (fun _ ↦ Real.pi / 2) KHat ![0, 0] ≠ 0 ∧
      (∃ r : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol
          (horoRicciFlowR twoFaceSurface 1 (fun _ ↦ Real.pi / 2) KHat) Set.univ ![0, 0] r ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - ![0, -1]‖ ≤ C * Real.exp (-α * t)) ∧
      (∃ r : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol
          (horoCalabiFlowR twoFaceSurface 1 (fun _ ↦ Real.pi / 2) KHat) Set.univ ![0, 0] r ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - ![0, -1]‖ ≤ C * Real.exp (-α * t)) := by
  have hθ₀ : Real.pi / 2 ∈ angleInterval 1 := by
    rw [angleInterval_one]; exact ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  simpa only [horoTri_witness_one.2.1, mul_one] using twoFaceSurface_horo_pos_witness_of_mem hθ₀

/-- Concrete active `[Nontrivial]` witness on `twoFaceSurface` for `δ = 0` (`θ = 2 > 0`,
`KHat = ![3, 3 * exp 1]`, unique radius `rStar = ![0, -1]`). -/
theorem twoFaceSurface_horo_pos_witness_zero :
    let KHat : Fin 2 → ℝ := ![3, 3 * Real.exp 1]
    (∃! r : Fin 2 → ℝ, horoCurvature twoFaceSurface 0 (fun _ ↦ 2) r = KHat) ∧
      horoCurvature twoFaceSurface 0 (fun _ ↦ 2) ![0, -1] = KHat ∧
      horoRicciFlowR twoFaceSurface 0 (fun _ ↦ 2) KHat ![0, 0] ≠ 0 ∧
      horoCalabiFlowR twoFaceSurface 0 (fun _ ↦ 2) KHat ![0, 0] ≠ 0 ∧
      (∃ r : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol
          (horoRicciFlowR twoFaceSurface 0 (fun _ ↦ 2) KHat) Set.univ ![0, 0] r ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - ![0, -1]‖ ≤ C * Real.exp (-α * t)) ∧
      (∃ r : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol
          (horoCalabiFlowR twoFaceSurface 0 (fun _ ↦ 2) KHat) Set.univ ![0, 0] r ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - ![0, -1]‖ ≤ C * Real.exp (-α * t)) := by
  have hθ₀ : (2 : ℝ) ∈ angleInterval 0 := by rw [angleInterval_zero]; norm_num
  have hK : (![6 * horoTriScale 0 2, 6 * horoTriScale 0 2 * Real.exp 1] : Fin 2 → ℝ) =
      ![3, 3 * Real.exp 1] := by rw [horoTri_witness_zero.1]; norm_num
  simpa only [hK] using twoFaceSurface_horo_pos_witness_of_mem hθ₀

/-- Concrete active `[Nontrivial]` witness on `twoFaceSurface` for `δ = -1` (`θ = 2 > 0`,
`KHat = ![6 * horoTriScale (-1) 2, 6 * horoTriScale (-1) 2 * exp 1]`, unique radius `![0, -1]`). -/
theorem twoFaceSurface_horo_pos_witness_neg_one :
    let s := horoTriScale (-1) 2
    let KHat : Fin 2 → ℝ := ![6 * s, 6 * s * Real.exp 1]
    (∃! r : Fin 2 → ℝ, horoCurvature twoFaceSurface (-1) (fun _ ↦ 2) r = KHat) ∧
      horoCurvature twoFaceSurface (-1) (fun _ ↦ 2) ![0, -1] = KHat ∧
      horoRicciFlowR twoFaceSurface (-1) (fun _ ↦ 2) KHat ![0, 0] ≠ 0 ∧
      horoCalabiFlowR twoFaceSurface (-1) (fun _ ↦ 2) KHat ![0, 0] ≠ 0 ∧
      (∃ r : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol
          (horoRicciFlowR twoFaceSurface (-1) (fun _ ↦ 2) KHat) Set.univ ![0, 0] r ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - ![0, -1]‖ ≤ C * Real.exp (-α * t)) ∧
      (∃ r : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol
          (horoCalabiFlowR twoFaceSurface (-1) (fun _ ↦ 2) KHat) Set.univ ![0, 0] r ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - ![0, -1]‖ ≤ C * Real.exp (-α * t)) :=
  twoFaceSurface_horo_pos_witness_of_mem (δ := -1) (by rw [angleInterval_neg_one]; norm_num)

/-- Non-positive curvature separation witnesses on `twoFaceSurface` across `δ = 1, 0, -1`: for
`KHat = ![0, 6]` (`KHat 0 = 0 ≤ 0`) and `KHat = ![-3, 3]` (`KHat 0 = -3 < 0`), no type `(0, 0, δ)`
circle pattern exists and neither `horoRicciFlowR` nor `horoCalabiFlowR` converges in `Fin 2 → ℝ`
(with finite-time radius blow-up at `KHat = ![-3, 3]`). -/
theorem twoFaceSurface_horo_nonpos_witnesses :
    (¬ ∃ r : Fin 2 → ℝ, horoCurvature twoFaceSurface 1 (fun _ ↦ Real.pi / 2) r = ![0, 6]) ∧
    (¬ ∃ r₀ : Fin 2 → ℝ, ∃ r : ℝ → Fin 2 → ℝ, ∃ rStar : Fin 2 → ℝ, ODE.IsGlobalForwardODESol
        (horoRicciFlowR twoFaceSurface 1 (fun _ ↦ Real.pi / 2) ![0, 6]) Set.univ r₀ r ∧
        Tendsto r atTop (𝓝 rStar)) ∧
    (¬ ∃ r₀ : Fin 2 → ℝ, ∃ r : ℝ → Fin 2 → ℝ, ∃ rStar : Fin 2 → ℝ, ODE.IsGlobalForwardODESol
        (horoCalabiFlowR twoFaceSurface 1 (fun _ ↦ Real.pi / 2) ![0, 6]) Set.univ r₀ r ∧
        Tendsto r atTop (𝓝 rStar)) ∧
    (¬ ∃ r : Fin 2 → ℝ, horoCurvature twoFaceSurface 0 (fun _ ↦ 2) r = ![-3, 3]) ∧
    (∀ r₀ : Fin 2 → ℝ, ¬ ∃ r : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol
        (horoRicciFlowR twoFaceSurface 0 (fun _ ↦ 2) ![-3, 3]) Set.univ r₀ r) ∧
    (¬ ∃ r : Fin 2 → ℝ, horoCurvature twoFaceSurface (-1) (fun _ ↦ 2) r = ![0, 6]) ∧
    (¬ ∃ u₀ : Fin 2 → ℝ, ∃ u : ℝ → Fin 2 → ℝ, ∃ uStar ∈ negOrthant (Fin 2),
      ODE.IsGlobalForwardODESol
        (horoCalabiFlowU twoFaceSurface (-1) (fun _ ↦ 2) ![0, 6]) (negOrthant (Fin 2)) u₀ u ∧
        Tendsto u atTop (𝓝 uStar)) := by
  have hθ1 : ∀ _ : Fin 3, Real.pi / 2 ∈ angleInterval 1 := fun _ ↦ by
    rw [angleInterval_one]; exact ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hθ0 : ∀ _ : Fin 3, (2 : ℝ) ∈ angleInterval 0 := fun _ ↦ by rw [angleInterval_zero]; norm_num
  have hθn : ∀ _ : Fin 3, (2 : ℝ) ∈ angleInterval (-1) := fun _ ↦ by
    rw [angleInterval_neg_one]; norm_num
  have hnp1 := not_exists_tendsto_horoFlows_of_nonpos twoFaceSurface hθ1
    (KHat := ![0, 6]) (f₀ := 0) (by simp)
  have hnpn := not_exists_tendsto_horoFlows_of_nonpos twoFaceSurface hθn
    (KHat := ![0, 6]) (f₀ := 0) (by simp)
  have hneg0 := not_exists_globalForwardODESol_horoRicciFlow_of_neg twoFaceSurface hθ0
    (KHat := ![-3, 3]) (f₀ := 0) (by norm_num)
  refine ⟨?_, hnp1.2.2.1, hnp1.2.2.2, ?_, hneg0.2, ?_, hnpn.2.1⟩
  · rw [exists_horoCurvature_iff twoFaceSurface hθ1]; intro h; have h0 := h 0; simp at h0
  · rw [exists_horoCurvature_iff twoFaceSurface hθ0]; intro h; have h0 := h 0; norm_num at h0
  · rw [exists_horoCurvature_iff twoFaceSurface hθn]; intro h; have h0 := h 0; simp at h0

end ConcreteWitnesses

end

end GeneralizedCirclePattern

end Papers.arxiv_2504_09172
