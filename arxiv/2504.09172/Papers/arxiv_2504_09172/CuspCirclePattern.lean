module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwen Xiong, Xu Xu, "Generalized circle
   patterns on surfaces with cusps", arXiv:2504.09172 (v1), https://arxiv.org/abs/2504.09172.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09172.CuspCircleTriangle
public import Papers.arxiv_2504_09172.Defs

/-!
# Type `(1, 1, 0)` Generalized Hyperbolic Circle Patterns and Curvature Flows

Global variational theory, continuity-method existence and uniqueness, and combinatorial Ricci and
Calabi curvature flows for type `(1, 1, 0)` generalized hyperbolic circle patterns on cellular
surfaces with cusps, following Zhiwen Xiong and Xu Xu, *Generalized circle patterns on surfaces
with cusps*, arXiv:2504.09172 (`20250412.tex`, Sections 1–3).

## Main declarations

- `GeneralizedCirclePattern.cuspPotentialU`, `GeneralizedCirclePattern.cuspCurvatureU`,
  `GeneralizedCirclePattern.cuspCurvature`, `GeneralizedCirclePattern.cuspLaplacianU`:
  surface-level `(1, 1, 0)` potential, curvature, and Jacobian $\partial K / \partial u$.
- `GeneralizedCirclePattern.cuspLaplacianU_isSymm`,
  `GeneralizedCirclePattern.cuspLaplacianU_negDef`,
  `GeneralizedCirclePattern.hasFDerivAt_cuspCurvatureU`,
  `GeneralizedCirclePattern.hasFDerivAt_cuspPotentialU`,
  `GeneralizedCirclePattern.strictConvexOn_cuspPotentialU`,
  `GeneralizedCirclePattern.injOn_cuspCurvatureU`,
  `GeneralizedCirclePattern.cuspCurvature_injective`,
  `GeneralizedCirclePattern.isOpen_image_cuspCurvatureU`: variational structure and rigidity.
- `GeneralizedCirclePattern.IsCuspCurvatureAdmissible`,
  `GeneralizedCirclePattern.image_cuspCurvatureU_eq`,
  `GeneralizedCirclePattern.existsUnique_cuspCurvatureU_eq_iff`,
  `GeneralizedCirclePattern.existsUnique_cuspCurvature_eq_iff`,
  `GeneralizedCirclePattern.existsUnique_cuspCurvatureU_eq_iff_of_pos`,
  `GeneralizedCirclePattern.existsUnique_cuspCurvature_eq_iff_of_pos`: admissible cone and
  existence.
- `GeneralizedCirclePattern.cuspRicciEnergyU`, `GeneralizedCirclePattern.cuspCalabiEnergyU`,
  `GeneralizedCirclePattern.cuspRicciFlowU`, `GeneralizedCirclePattern.cuspCalabiFlowU`,
  `GeneralizedCirclePattern.cuspRicciFlowR`, `GeneralizedCirclePattern.cuspCalabiFlowR`,
  `GeneralizedCirclePattern.cuspRicciFlowU_global_exp_decay_iff`,
  `GeneralizedCirclePattern.cuspCalabiFlowU_global_exp_decay_iff`,
  `GeneralizedCirclePattern.cuspFlowsR_global_exp_decay_iff_of_pos`: flows and global convergence.
- `GeneralizedCirclePattern.exists_active_cuspFlowsR_twoFaceSurface`,
  `GeneralizedCirclePattern.not_exists_cuspCurvature_twoFaceSurface_four_pi`: concrete witnesses.

## Source correspondence

- `\label{Lem: matrix negative 2}` (Lemma 2.1): `cuspLaplacianU_isSymm`, `cuspLaplacianU_negDef`,
  `hasFDerivAt_cuspCurvatureU`, `hasFDerivAt_cuspPotentialU`, `strictConvexOn_cuspPotentialU`,
  `injOn_cuspCurvatureU`, `isOpen_image_cuspCurvatureU`.
- `\label{thm of existence}` (1), `\label{existence 2}` (Theorems 1.3(1), 2.4):
  `IsCuspCurvatureAdmissible`, `image_cuspCurvatureU_eq`, `existsUnique_cuspCurvature_eq_iff`,
  `existsUnique_cuspCurvature_eq_iff_of_pos`.
- `\label{defn of comb flows}`, `\label{Eq: CRF}`, `\label{Eq: CCF}`, `\label{flow:u4}`,
  `\label{flow:u3}`: `cuspRicciEnergyU`, `cuspCalabiEnergyU`, `cuspRicciFlowU`, `cuspCalabiFlowU`,
  `cuspRicciFlowR`, `cuspCalabiFlowR`, and energy monotonicity lemmas.
- `\label{Thm: CRF110}`, `\label{Thm: CCF110}`, `\label{flow}` (Theorems 3.1, 3.2, 1.5):
  `cuspRicciFlowU_prescribed_exp_decay_iff_of_pos`,
  `cuspCalabiFlowU_prescribed_exp_decay_iff_of_pos`, `cuspFlowsR_prescribed_exp_decay_iff_of_pos`,
  `cuspRicciFlowU_global_exp_decay_iff_of_pos`, `cuspCalabiFlowU_global_exp_decay_iff_of_pos`,
  `cuspFlowsR_global_exp_decay_iff_of_pos`, and unrestricted-`KHat` counterparts.

-/

@[expose] public section

namespace Papers.arxiv_2504_09172

namespace GeneralizedCirclePattern

open Filter Set
open scoped Topology

noncomputable section

/-! ### 1. Surface-Level `(1, 1, 0)` Curvature, Potential, and Global Variational Structure -/

section SurfaceDefs
variable {V E F : Type*} [Fintype E]

/-- Global `(1, 1, 0)` variational potential $\mathcal{E}(u) = \sum_{e \in E} 2 \mathcal{E}_e(u)$
in conformal coordinates $u \in (-\infty, 0)^F$. -/
def cuspPotentialU (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) : ℝ :=
  surfacePotentialFromEdges S (fun e u₁ u₂ ↦ cuspTriPotentialU (θ e) (u₁, u₂)) u
theorem cuspPotentialU_def (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) :
    cuspPotentialU S θ u =
      surfacePotentialFromEdges S (fun e u₁ u₂ ↦ cuspTriPotentialU (θ e) (u₁, u₂)) u := rfl
@[grind =]
theorem cuspPotentialU_eq_sum (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) :
    cuspPotentialU S θ u =
      ∑ e : E, 2 * cuspTriPotentialU (θ e) (u (S.faceLeft e), u (S.faceRight e)) := by
  rw [cuspPotentialU_def, surfacePotentialFromEdges_def]

variable [DecidableEq F]

/-- Generalized combinatorial curvature $K(u)$ of a type `(1, 1, 0)` circle pattern in conformal
coordinates $u : F \to \mathbb{R}$. -/
def cuspCurvatureU (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) : F → ℝ :=
  combCurvatureFromAngles S
    (fun e x ↦ cuspTriBetaLeftU (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
    (fun e x ↦ cuspTriBetaRightU (θ e) (x (S.faceLeft e)) (x (S.faceRight e))) u
theorem cuspCurvatureU_def (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) :
    cuspCurvatureU S θ u = combCurvatureFromAngles S
      (fun e x ↦ cuspTriBetaLeftU (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
      (fun e x ↦ cuspTriBetaRightU (θ e) (x (S.faceLeft e)) (x (S.faceRight e))) u := rfl
@[grind =]
theorem cuspCurvatureU_apply (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) (f : F) :
    cuspCurvatureU S θ u f = ∑ e : E, ((if S.faceLeft e = f then
        2 * cuspTriBetaLeftU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0) +
      (if S.faceRight e = f then
        2 * cuspTriBetaRightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0)) := by
  rw [cuspCurvatureU_def, combCurvatureFromAngles_def]

/-- Generalized combinatorial curvature $K(r) = K(\mathrm{uVecOfRadius}(r))$ in radius
coordinates. -/
def cuspCurvature (S : CellularSurface V E F) (θ : E → ℝ) (r : F → ℝ) : F → ℝ :=
  cuspCurvatureU S θ (uVecOfRadius r)
theorem cuspCurvature_def (S : CellularSurface V E F) (θ : E → ℝ) (r : F → ℝ) :
    cuspCurvature S θ r = cuspCurvatureU S θ (uVecOfRadius r) := rfl
@[simp, grind =]
theorem cuspCurvature_apply (S : CellularSurface V E F) (θ : E → ℝ) (r : F → ℝ) (f : F) :
    cuspCurvature S θ r f = cuspCurvatureU S θ (uVecOfRadius r) f := rfl

/-- In radius coordinates, `cuspCurvature S θ r` agrees edge-by-edge with `cuspTriBetaLeft` and
`cuspTriBetaRight`. -/
theorem cuspCurvature_eq (S : CellularSurface V E F) (θ : E → ℝ) (r : F → ℝ) :
    cuspCurvature S θ r = combCurvatureFromAngles S
      (fun e x ↦ cuspTriBetaLeft (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
      (fun e x ↦ cuspTriBetaRight (θ e) (x (S.faceLeft e)) (x (S.faceRight e))) r := by
  ext f; rw [cuspCurvature_apply, cuspCurvatureU_apply, combCurvatureFromAngles_def]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [uVecOfRadius_apply, uVecOfRadius_apply, uOfRadius_def, uOfRadius_def,
      ← cuspTriBetaLeft_def, ← cuspTriBetaRight_eq_rightU]

/-- Evaluating `cuspCurvature` at `radiusVecOfU u` recovers `cuspCurvatureU` on `negOrthant F`. -/
theorem cuspCurvature_radiusVecOfU (S : CellularSurface V E F) (θ : E → ℝ) {u : F → ℝ}
    (hu : u ∈ negOrthant F) : cuspCurvature S θ (radiusVecOfU u) = cuspCurvatureU S θ u := by
  rw [cuspCurvature_def, uVecOfRadius_radiusVecOfU hu]

/-- Discrete Laplace / Jacobian matrix $\Delta(u) = (\partial K_f / \partial u_g)$ of the
`(1, 1, 0)` combinatorial curvature map. -/
def cuspLaplacianU (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) : Matrix F F ℝ :=
  Matrix.of fun f g ↦ ∑ e : E, 2 * (
    (if S.faceLeft e = f ∧ S.faceLeft e = g then
      cuspTriJacobianU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 0 else 0) +
    (if S.faceLeft e = f ∧ S.faceRight e = g then
      cuspTriJacobianU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 1 else 0) +
    (if S.faceRight e = f ∧ S.faceLeft e = g then
      cuspTriJacobianU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 0 else 0) +
    (if S.faceRight e = f ∧ S.faceRight e = g then
      cuspTriJacobianU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 1 else 0))
theorem cuspLaplacianU_def (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) :
    cuspLaplacianU S θ u = Matrix.of fun f g ↦ ∑ e : E, 2 * (
      (if S.faceLeft e = f ∧ S.faceLeft e = g then
        cuspTriJacobianU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 0 else 0) +
      (if S.faceLeft e = f ∧ S.faceRight e = g then
        cuspTriJacobianU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 1 else 0) +
      (if S.faceRight e = f ∧ S.faceLeft e = g then
        cuspTriJacobianU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 0 else 0) +
      (if S.faceRight e = f ∧ S.faceRight e = g then
        cuspTriJacobianU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 1 else 0)) := rfl
@[simp, grind =]
theorem cuspLaplacianU_apply (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) (f g : F) :
    cuspLaplacianU S θ u f g = ∑ e : E, 2 * (
      (if S.faceLeft e = f ∧ S.faceLeft e = g then
        -cuspTriCoshLenU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) *
          cuspTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0) +
      (if S.faceLeft e = f ∧ S.faceRight e = g then
        cuspTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0) +
      (if S.faceRight e = f ∧ S.faceLeft e = g then
        cuspTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0) +
      (if S.faceRight e = f ∧ S.faceRight e = g then
        -cuspTriCoshLenU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) *
          cuspTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0)) := by
  simp only [cuspLaplacianU_def, Matrix.of_apply, cuspTriJacobianU_zero_zero,
    cuspTriJacobianU_zero_one, cuspTriJacobianU_one_zero, cuspTriJacobianU_one_one]

/-- The discrete Laplace / Jacobian matrix `cuspLaplacianU S θ u` is symmetric. -/
theorem cuspLaplacianU_isSymm (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) :
    (cuspLaplacianU S θ u).IsSymm := by
  ext f g; simp only [Matrix.transpose_apply, cuspLaplacianU_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [and_comm]; ring

end SurfaceDefs

section SmoothPullbacks
variable {F : Type*} [Fintype F]
private lemma contDiffOn_proj_coord (f : F) :
    ContDiffOn ℝ ⊤ (fun u : F → ℝ ↦ u f) (negOrthant F) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f).contDiff.contDiffOn
private lemma contDiffOn_cuspTriBetaLeftU_pullback {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (f₁ f₂ : F) :
    ContDiffOn ℝ ⊤ (fun u : F → ℝ ↦ cuspTriBetaLeftU θ₀ (u f₁) (u f₂)) (negOrthant F) := by
  have hnum := (contDiffOn_const (c := -4 * θ₀ ^ 2).sub ((contDiffOn_proj_coord f₂).pow 2)).add
    ((contDiffOn_proj_coord f₁).pow 2)
  have hden := contDiffOn_const (c := 4 * θ₀).mul (contDiffOn_proj_coord f₁)
  have hcot : ContDiffOn ℝ ⊤ (fun u : F → ℝ ↦ cuspTriCotLeftU θ₀ (u f₁) (u f₂)) (negOrthant F) :=
    (hnum.div hden fun u hu ↦ mul_ne_zero (by positivity) (hu f₁).ne).congr fun _ _ ↦ by
      rw [cuspTriCotLeftU_def]; rfl
  exact (contDiffOn_const.sub (Real.contDiff_arctan.comp_contDiffOn hcot)).congr fun _ _ ↦ by
    rw [cuspTriBetaLeftU_def]; rfl
private lemma contDiffOn_cuspTriWeightU_pullback {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (f₁ f₂ : F) :
    ContDiffOn ℝ ⊤ (fun u : F → ℝ ↦ cuspTriWeightU θ₀ (u f₁) (u f₂)) (negOrthant F) := by
  have hp₁ := contDiffOn_proj_coord f₁; have hp₂ := contDiffOn_proj_coord f₂
  have hnum := (contDiffOn_const (c := 8 * θ₀).mul hp₁).mul hp₂
  have hden := ((contDiffOn_const (c := 4 * θ₀).mul hp₁).pow 2).add
    (((contDiffOn_const (c := -4 * θ₀ ^ 2).sub (hp₂.pow 2)).add (hp₁.pow 2)).pow 2)
  refine (hnum.div hden fun u hu ↦ ?_).congr fun u hu ↦ by
    rw [cuspTriWeightU_eq_rational hθ₀ (hu f₁) (hu f₂)]; rfl
  have hpos := sq_pos_of_ne_zero (mul_ne_zero (by positivity : 4 * θ₀ ≠ 0) (hu f₁).ne); positivity
private lemma contDiffOn_cuspTriCoshLenU_pullback (θ₀ : ℝ) (f₁ f₂ : F) :
    ContDiffOn ℝ ⊤ (fun u : F → ℝ ↦ cuspTriCoshLenU θ₀ (u f₁) (u f₂)) (negOrthant F) := by
  have hp₁ := contDiffOn_proj_coord f₁; have hp₂ := contDiffOn_proj_coord f₂
  have h1 := contDiffOn_const (c := 2 * θ₀ ^ 2).div (hp₁.mul hp₂)
    fun u hu ↦ mul_ne_zero (hu f₁).ne (hu f₂).ne
  have h2 := ((hp₁.div hp₂ fun u hu ↦ (hu f₂).ne).add
    (hp₂.div hp₁ fun u hu ↦ (hu f₁).ne)).div_const 2
  exact (h1.add h2).congr fun _ _ ↦ by rw [cuspTriCoshLenU_def]; rfl
private lemma contDiffOn_ite_zero (P : Prop) [Decidable P] {φ : (F → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ ⊤ φ (negOrthant F)) :
    ContDiffOn ℝ ⊤ (fun u : F → ℝ ↦ if P then φ u else 0) (negOrthant F) := by
  by_cases hP : P <;> simp [hP, hφ, contDiffOn_const]
omit [Fintype F] in
private lemma hasFDerivAt_ite_zero (P : Prop) [Decidable P] {φ : (F → ℝ) → ℝ}
    {φ' : (F → ℝ) →L[ℝ] ℝ} {u : F → ℝ} (hφ : HasFDerivAt φ φ' u) :
    HasFDerivAt (fun x ↦ if P then φ x else 0) (if P then φ' else 0) u := by
  by_cases hP : P <;> simp [hP, hφ, hasFDerivAt_const]
end SmoothPullbacks

section GlobalVariational
variable {V E F : Type*} [Fintype E]

private lemma cuspLaplacianU_mulVec_apply [Fintype F] [DecidableEq F]
    (S : CellularSurface V E F) (θ : E → ℝ) (u v : F → ℝ) (f : F) :
    (cuspLaplacianU S θ u).mulVec v f = ∑ e : E, (
      (if S.faceLeft e = f then 2 * (-cuspTriCoshLenU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) *
          cuspTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) * v (S.faceLeft e) +
        cuspTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) * v (S.faceRight e)) else 0) +
      (if S.faceRight e = f then 2 * (cuspTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) *
          v (S.faceLeft e) + -cuspTriCoshLenU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) *
        cuspTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) * v (S.faceRight e))
      else 0)) := by
  simp only [Matrix.mulVec, dotProduct, cuspLaplacianU_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hL : S.faceLeft e = f <;> by_cases hR : S.faceRight e = f <;>
    simp [hL, hR, mul_add, add_mul, Finset.sum_add_distrib] <;> ring

private lemma cuspLaplacianU_quadForm_eq [Fintype F] [DecidableEq F]
    (S : CellularSurface V E F) (θ : E → ℝ) (u v : F → ℝ) :
    dotProduct v ((cuspLaplacianU S θ u).mulVec v) =
      ∑ e : E, 2 * dotProduct ![v (S.faceLeft e), v (S.faceRight e)]
        ((cuspTriJacobianU (θ e) (u (S.faceLeft e)) (u (S.faceRight e))).mulVec
          ![v (S.faceLeft e), v (S.faceRight e)]) := by
  rw [dotProduct]; simp_rw [cuspLaplacianU_mulVec_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, cuspTriJacobianU_zero_zero,
    cuspTriJacobianU_zero_one, cuspTriJacobianU_one_zero, cuspTriJacobianU_one_one]; ring

/-- Global strict negative definiteness of `cuspLaplacianU S θ u` on `negOrthant F`. -/
theorem cuspLaplacianU_negDef [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) {u : F → ℝ} (hu : u ∈ negOrthant F)
    {v : F → ℝ} (hv : v ≠ 0) : dotProduct v ((cuspLaplacianU S θ u).mulVec v) < 0 := by
  rw [cuspLaplacianU_quadForm_eq]
  obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp hv; obtain ⟨e₀, he₀⟩ := S.face_incident f₀
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · by_cases hw : (![v (S.faceLeft e), v (S.faceRight e)] : Fin 2 → ℝ) = 0
    · simp [hw]
    · linarith [cuspTriJacobianU_negDef (hθ e) (hu (S.faceLeft e)) (hu (S.faceRight e)) hw]
  · have hw₀ : (![v (S.faceLeft e₀), v (S.faceRight e₀)] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦
      he₀.elim (fun hL ↦ hf₀ (hL ▸ congrFun h0 0)) (fun hR ↦ hf₀ (hR ▸ congrFun h0 1))
    linarith [cuspTriJacobianU_negDef (hθ e₀) (hu (S.faceLeft e₀)) (hu (S.faceRight e₀)) hw₀]

/-- The negated discrete Laplacian `-cuspLaplacianU S θ u` is symmetric positive definite. -/
theorem posDef_neg_cuspLaplacianU [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) {u : F → ℝ} (hu : u ∈ negOrthant F) :
    (-cuspLaplacianU S θ u).PosDef := by
  cases nonempty_fintype F; exact posDef_neg_of_isSymm_negDef (cuspLaplacianU_isSymm S θ u)
    fun _ hv ↦ cuspLaplacianU_negDef S hθ hu hv

/-- Fréchet derivative of `cuspCurvatureU S θ` on `negOrthant F`. -/
theorem hasFDerivAt_cuspCurvatureU [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) {u : F → ℝ} (hu : u ∈ negOrthant F) :
    HasFDerivAt (cuspCurvatureU S θ)
      (LinearMap.toContinuousLinearMap (cuspLaplacianU S θ u).mulVecLin) u := by
  let projPair (e : E) : (F → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) (S.faceLeft e)).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) (S.faceRight e))
  have hcoord := fun f : F ↦ (HasFDerivAt.fun_sum (u := Finset.univ) fun e _ ↦
    (hasFDerivAt_ite_zero (S.faceLeft e = f) (((hasFDerivAt_cuspTriBetaLeftU
      (p := (u (S.faceLeft e), u (S.faceRight e))) (hθ e) (hu (S.faceLeft e))
      (hu (S.faceRight e))).comp u (projPair e).hasFDerivAt).const_mul 2)).add
    (hasFDerivAt_ite_zero (S.faceRight e = f) (((hasFDerivAt_cuspTriBetaRightU
      (p := (u (S.faceLeft e), u (S.faceRight e))) (hθ e) (hu (S.faceLeft e))
      (hu (S.faceRight e))).comp u (projPair e).hasFDerivAt).const_mul 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ cuspCurvatureU_apply S θ x f)
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ funext fun f ↦ ?_)
  simp only [ContinuousLinearMap.pi_apply, sum_apply, add_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, cuspLaplacianU_mulVec_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hL : S.faceLeft e = f <;> by_cases hR : S.faceRight e = f <;>
    simp [hL, hR, projPair, smul_eq_mul] <;> ring

/-- `cuspCurvatureU S θ` is smooth (`ContDiffOn ℝ ⊤`) on `negOrthant F`. -/
theorem contDiffOn_cuspCurvatureU [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) : ContDiffOn ℝ ⊤ (cuspCurvatureU S θ) (negOrthant F) := by
  refine contDiffOn_pi.mpr fun f ↦ ?_
  simp_rw [cuspCurvatureU_apply, cuspTriBetaRightU_eq_leftU_swap]
  exact ContDiffOn.sum fun e _ ↦ (contDiffOn_ite_zero (S.faceLeft e = f) (contDiffOn_const.mul
    (contDiffOn_cuspTriBetaLeftU_pullback (hθ e) (S.faceLeft e) (S.faceRight e)))).add
    (contDiffOn_ite_zero (S.faceRight e = f) (contDiffOn_const.mul
      (contDiffOn_cuspTriBetaLeftU_pullback (hθ e) (S.faceRight e) (S.faceLeft e))))

/-- `cuspCurvature S θ` is smooth (`ContDiff ℝ ⊤`) on all of `F → ℝ`. -/
theorem contDiff_cuspCurvature [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) : ContDiff ℝ ⊤ (cuspCurvature S θ) :=
  (contDiffOn_cuspCurvatureU S hθ).comp_contDiff (contDiff_pi.mpr fun f ↦
    contDiff_uOfRadius.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f).contDiff)
    uVecOfRadius_mem_negOrthant

/-- Every entry `u ↦ cuspLaplacianU S θ u f g` is smooth (`ContDiffOn ℝ ⊤`) on `negOrthant F`. -/
theorem contDiffOn_cuspLaplacianU_apply [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) (f g : F) :
    ContDiffOn ℝ ⊤ (fun u : F → ℝ ↦ cuspLaplacianU S θ u f g) (negOrthant F) := by
  simp_rw [cuspLaplacianU_apply]
  refine ContDiffOn.sum fun e _ ↦ contDiffOn_const (c := (2 : ℝ)).mul ?_
  have hw := contDiffOn_cuspTriWeightU_pullback (hθ e) (S.faceLeft e) (S.faceRight e)
  have hc := (contDiffOn_cuspTriCoshLenU_pullback (θ e) (S.faceLeft e) (S.faceRight e)).neg.mul hw
  exact (((contDiffOn_ite_zero (S.faceLeft e = f ∧ S.faceLeft e = g) hc).add
    (contDiffOn_ite_zero (S.faceLeft e = f ∧ S.faceRight e = g) hw)).add
    (contDiffOn_ite_zero (S.faceRight e = f ∧ S.faceLeft e = g) hw)).add
    (contDiffOn_ite_zero (S.faceRight e = f ∧ S.faceRight e = g) hc)

/-- `cuspLaplacianU S θ` is continuous on `negOrthant F`. -/
theorem continuousOn_cuspLaplacianU [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) : ContinuousOn (cuspLaplacianU S θ) (negOrthant F) := by
  cases nonempty_fintype F; exact continuousOn_pi.mpr fun f ↦ continuousOn_pi.mpr fun g ↦
    (contDiffOn_cuspLaplacianU_apply S hθ f g).continuousOn

/-- Fréchet derivative of `cuspPotentialU S θ` on `negOrthant F`. -/
theorem hasFDerivAt_cuspPotentialU [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) {u : F → ℝ} (hu : u ∈ negOrthant F) :
    HasFDerivAt (cuspPotentialU S θ) (covectorCLM (-cuspCurvatureU S θ u)) u := by
  rw [funext (cuspPotentialU_def S θ), cuspCurvatureU_def]
  exact hasFDerivAt_surfacePotentialFromEdges S
    (fun e u₁ u₂ ↦ cuspTriPotentialU (θ e) (u₁, u₂)) (fun e ↦ cuspTriBetaLeftU (θ e))
    (fun e ↦ cuspTriBetaRightU (θ e)) u fun e ↦ hasFDerivAt_cuspTriPotentialU
      (p := (u (S.faceLeft e), u (S.faceRight e))) (hθ e) (hu (S.faceLeft e)) (hu (S.faceRight e))

/-- Global strict convexity of `cuspPotentialU S θ` on `negOrthant F`. -/
theorem strictConvexOn_cuspPotentialU [Finite F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) : StrictConvexOn ℝ (negOrthant F) (cuspPotentialU S θ) := by
  classical
  cases nonempty_fintype F
  exact strictConvexOn_of_negDef_jacobian (convex_negOrthant F)
    (fun _ hu ↦ hasFDerivAt_cuspPotentialU S hθ hu) (fun _ hu ↦ hasFDerivAt_cuspCurvatureU S hθ hu)
    (fun _ hu _ hv ↦ cuspLaplacianU_negDef S hθ hu hv)

/-- Global rigidity in `u`-coordinates: `cuspCurvatureU S θ` is injective on `negOrthant F`. -/
theorem injOn_cuspCurvatureU [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) : Set.InjOn (cuspCurvatureU S θ) (negOrthant F) := by
  cases nonempty_fintype F; exact injOn_of_negDef_jacobian (convex_negOrthant F)
    (fun _ hu ↦ hasFDerivAt_cuspCurvatureU S hθ hu) fun _ hu _ hv ↦ cuspLaplacianU_negDef S hθ hu hv

/-- Global rigidity in radius coordinates: `cuspCurvature S θ` is injective on `F → ℝ`. -/
theorem cuspCurvature_injective [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) : Function.Injective (cuspCurvature S θ) :=
  fun r₁ r₂ heq ↦ uVecOfRadius_injective F (injOn_cuspCurvatureU S hθ
    (uVecOfRadius_mem_negOrthant r₁) (uVecOfRadius_mem_negOrthant r₂) heq)

/-- The curvature image `cuspCurvatureU S θ '' negOrthant F` is open in `F → ℝ`. -/
theorem isOpen_image_cuspCurvatureU [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) : IsOpen (cuspCurvatureU S θ '' negOrthant F) := by
  cases nonempty_fintype F; exact isOpen_image_of_negDef_jacobian (isOpen_negOrthant F)
    (contDiffOn_cuspCurvatureU S hθ) (fun _ hu ↦ hasFDerivAt_cuspCurvatureU S hθ hu)
    fun _ hu _ hv ↦ cuspLaplacianU_negDef S hθ hu hv

/-- Smoothness of `Function.invFunOn (cuspCurvatureU S θ) (negOrthant F)` on the curvature image. -/
theorem contDiffOn_invFunOn_cuspCurvatureU [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) :
    ContDiffOn ℝ ⊤ (Function.invFunOn (cuspCurvatureU S θ) (negOrthant F))
      (cuspCurvatureU S θ '' negOrthant F) :=
  contDiffOn_invFunOn_of_negDef_jacobian (isOpen_negOrthant F) (convex_negOrthant F)
    (contDiffOn_cuspCurvatureU S hθ) (fun _ hu ↦ hasFDerivAt_cuspCurvatureU S hθ hu)
    (fun _ hu _ hv ↦ cuspLaplacianU_negDef S hθ hu hv)

end GlobalVariational

/-! ### 2. Admissible Curvature Cone and Continuity-Method Existence & Uniqueness -/

section ExistenceUniqueness
variable {V E F : Type*} [Fintype E] [DecidableEq F]

/-- Admissibility condition on a prescribed curvature vector $\hat{K} : F \to \mathbb{R}$ for type
`(1, 1, 0)` circle patterns: $\hat{K}_f > 0$ for all $f$ and
$\sum_{f \in F'} \hat{K}_f < 2 |E(F')| \pi$ for every nonempty finite subset $F' \subseteq F$. -/
def IsCuspCurvatureAdmissible (S : CellularSurface V E F) (KHat : F → ℝ) : Prop :=
  (∀ f : F, 0 < KHat f) ∧
    ∀ F' : Finset F, F'.Nonempty → ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi
theorem isCuspCurvatureAdmissible_def (S : CellularSurface V E F) (KHat : F → ℝ) :
    IsCuspCurvatureAdmissible S KHat = ((∀ f : F, 0 < KHat f) ∧ ∀ F' : Finset F, F'.Nonempty →
      ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi) := rfl
@[simp, grind =]
theorem isCuspCurvatureAdmissible_iff {S : CellularSurface V E F} {KHat : F → ℝ} :
    IsCuspCurvatureAdmissible S KHat ↔ (∀ f : F, 0 < KHat f) ∧ ∀ F' : Finset F, F'.Nonempty →
      ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi := Iff.rfl

/-- Every `(1, 1, 0)` conformal-coordinate curvature `cuspCurvatureU S θ u f` is positive. -/
theorem cuspCurvatureU_pos (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) (f : F) :
    0 < cuspCurvatureU S θ u f :=
  combCurvatureFromAngles_pos S (fun _ ↦ cuspTriBetaLeftU_pos _ _ _)
    (fun _ ↦ cuspTriBetaRightU_pos _ _ _) f

/-- Every `(1, 1, 0)` radius-coordinate curvature `cuspCurvature S θ r f` is positive. -/
theorem cuspCurvature_pos (S : CellularSurface V E F) (θ : E → ℝ) (r : F → ℝ) (f : F) :
    0 < cuspCurvature S θ r f := cuspCurvatureU_pos S θ (uVecOfRadius r) f

/-- Necessary angle-sum inequality $\sum_{f \in F'} K_f(u) < 2 |E(F')| \pi$ for nonempty `F'`. -/
theorem sum_cuspCurvatureU_lt (S : CellularSurface V E F) {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e)
    {u : F → ℝ} (hu : u ∈ negOrthant F) {F' : Finset F} (hF' : F'.Nonempty) :
    ∑ f ∈ F', cuspCurvatureU S θ u f < 2 * (S.incidentEdges F').card * Real.pi :=
  sum_combCurvatureFromAngles_lt S
    (fun e ↦ ⟨cuspTriBetaLeftU_pos _ _ _, cuspTriBetaLeftU_lt_pi _ _ _,
      cuspTriBetaRightU_pos _ _ _, cuspTriBetaRightU_lt_pi _ _ _,
      cuspTriBetaLeftU_add_rightU_lt_pi (hθ e) (hu (S.faceLeft e)) (hu (S.faceRight e))⟩) hF'

/-- Necessary angle-sum inequality $\sum_{f \in F'} K_f(r) < 2 |E(F')| \pi$ in radius
coordinates. -/
theorem sum_cuspCurvature_lt (S : CellularSurface V E F) {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e)
    (r : F → ℝ) {F' : Finset F} (hF' : F'.Nonempty) :
    ∑ f ∈ F', cuspCurvature S θ r f < 2 * (S.incidentEdges F').card * Real.pi :=
  sum_cuspCurvatureU_lt S hθ (uVecOfRadius_mem_negOrthant r) hF'

/-- Every `u ∈ negOrthant F` has admissible `(1, 1, 0)` curvature when `∀ e, 0 < θ e`. -/
theorem isCuspCurvatureAdmissible_cuspCurvatureU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {u : F → ℝ} (hu : u ∈ negOrthant F) :
    IsCuspCurvatureAdmissible S (cuspCurvatureU S θ u) :=
  ⟨cuspCurvatureU_pos S θ u, fun _ hF' ↦ sum_cuspCurvatureU_lt S hθ hu hF'⟩

/-- Every radius configuration `r : F → ℝ` has admissible `(1, 1, 0)` curvature when `θ > 0`. -/
theorem isCuspCurvatureAdmissible_cuspCurvature (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (r : F → ℝ) :
    IsCuspCurvatureAdmissible S (cuspCurvature S θ r) :=
  isCuspCurvatureAdmissible_cuspCurvatureU S hθ (uVecOfRadius_mem_negOrthant r)

/-- The admissible curvature cone `{KHat | IsCuspCurvatureAdmissible S KHat}` is convex. -/
theorem convex_setOf_isCuspCurvatureAdmissible (S : CellularSurface V E F) :
    Convex ℝ {KHat : F → ℝ | IsCuspCurvatureAdmissible S KHat} := by
  intro x hx y hy a b ha hb hab; refine ⟨fun f ↦ ?_, fun F' hF' ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy.1 f
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 f)) (mul_nonneg hb (hy.1 f).le)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    set B : ℝ := 2 * (S.incidentEdges F').card * Real.pi
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy.2 F' hF'
    · calc a * (∑ f ∈ F', x f) + b * (∑ f ∈ F', y f)
          < a * B + b * B := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx.2 F' hF') ha_pos)
              (mul_le_mul_of_nonneg_left (hy.2 F' hF').le hb)
        _ = B := by rw [← add_mul, hab, one_mul]

section FiniteFace
variable [Finite F]

/-- The admissible curvature cone `{KHat | IsCuspCurvatureAdmissible S KHat}` is open in `F → ℝ`. -/
theorem isOpen_setOf_isCuspCurvatureAdmissible (S : CellularSurface V E F) :
    IsOpen {KHat : F → ℝ | IsCuspCurvatureAdmissible S KHat} := by
  cases nonempty_fintype F; simp_rw [isCuspCurvatureAdmissible_iff, Set.ofPred_and]
  refine IsOpen.inter ?_ ?_
  · simpa [Set.ofPred_forall] using isOpen_iInter_of_finite fun f ↦
      isOpen_lt continuous_const (continuous_apply f)
  · simpa [Set.ofPred_forall] using isOpen_iInter_of_finite fun F' ↦ isOpen_iInter_of_finite
      fun _ ↦ isOpen_lt (continuous_finsetSum F' fun f _ ↦ continuous_apply f) continuous_const

private lemma mem_image_cuspCurvatureU_of_tendsto (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {uSeq : ℕ → F → ℝ} (huSeq : ∀ m, uSeq m ∈ negOrthant F)
    {KHat : F → ℝ} (hAdm : IsCuspCurvatureAdmissible S KHat)
    (hLim : Tendsto (fun m ↦ cuspCurvatureU S θ (uSeq m)) atTop (𝓝 KHat)) :
    KHat ∈ cuspCurvatureU S θ '' negOrthant F := by
  cases nonempty_fintype F
  let ySeq : ℕ → F → ℝ := fun m f ↦ 1 / (1 - uSeq m f)
  have hy_pos : ∀ m f, 0 < ySeq m f := fun m f ↦ one_div_pos.mpr (by linarith [huSeq m f])
  have hy_lt1 : ∀ m f, ySeq m f < 1 := fun m f ↦
    (div_lt_one (by linarith [huSeq m f])).mpr (by linarith [huSeq m f])
  have hu_inv : ∀ m f, uSeq m f = 1 - 1 / ySeq m f := fun m f ↦ by
    dsimp only [ySeq]; field_simp [show 1 - uSeq m f ≠ 0 by linarith [huSeq m f]]; ring
  obtain ⟨yLim, hyLim_pi, φ, hφ_mono, hyLim⟩ :=
    (isCompact_univ_pi fun _ : F ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      fun m f _ ↦ ⟨(hy_pos m f).le, (hy_lt1 m f).le⟩
  have hyLim_box : ∀ f : F, yLim f ∈ Icc (0 : ℝ) 1 := fun f ↦ hyLim_pi f (Set.mem_univ f)
  have hyLim_coord : ∀ f : F, Tendsto (fun k ↦ ySeq (φ k) f) atTop (𝓝 (yLim f)) :=
    fun f ↦ (continuous_apply f).tendsto yLim |>.comp hyLim
  have hK_sub : Tendsto (fun k ↦ cuspCurvatureU S θ (uSeq (φ k))) atTop (𝓝 KHat) :=
    hLim.comp hφ_mono.tendsto_atTop
  have hyLim_lt_one : ∀ f : F, yLim f < 1 := fun f ↦ by
    rcases lt_or_eq_of_le (hyLim_box f).2 with hlt | heq; · exact hlt
    exfalso
    have hu0 : Tendsto (fun k ↦ uSeq (φ k) f) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.div (heq ▸ hyLim_coord f)
        one_ne_zero)).congr fun k ↦ (hu_inv (φ k) f).symm
    have hKf0 : Tendsto (fun k ↦ cuspCurvatureU S θ (uSeq (φ k)) f) atTop (𝓝 0) := by
      simp_rw [cuspCurvatureU_apply]
      simpa using tendsto_finsetSum Finset.univ (a := fun _ : E ↦ (0 : ℝ) + 0) fun e _ ↦ Tendsto.add
        (by by_cases hL : S.faceLeft e = f <;> simp only [hL, ↓reduceIte]
            · simpa using (tendsto_cuspTriBetaLeftU_zero_of_left (hθ e) hu0
                (Eventually.of_forall fun k ↦ huSeq (φ k) f)).const_mul 2
            · exact tendsto_const_nhds)
        (by by_cases hR : S.faceRight e = f <;> simp only [hR, ↓reduceIte]
            · simpa using (tendsto_cuspTriBetaRightU_zero_of_right (hθ e) hu0
                (Eventually.of_forall fun k ↦ huSeq (φ k) f)).const_mul 2
            · exact tendsto_const_nhds)
    linarith [tendsto_nhds_unique ((continuous_apply f).tendsto KHat |>.comp hK_sub) hKf0, hAdm.1 f]
  have hu_atBot : ∀ g : F, yLim g = 0 → Tendsto (fun k ↦ uSeq (φ k) g) atTop atBot := fun g hg0 ↦
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atBot (tendsto_neg_atTop_atBot.comp
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hg0 ▸ hyLim_coord g,
        Eventually.of_forall fun k ↦ hy_pos (φ k) g⟩)))).congr fun k ↦ by
      change 1 + -(ySeq (φ k) g)⁻¹ = uSeq (φ k) g; rw [hu_inv, one_div, sub_eq_add_neg]
  have hu_nhds : ∀ g : F, 0 < yLim g →
      Tendsto (fun k ↦ uSeq (φ k) g) atTop (𝓝 (1 - 1 / yLim g)) := fun g hg ↦
    (tendsto_const_nhds.sub (tendsto_const_nhds.div (hyLim_coord g) hg.ne')).congr
      fun k ↦ (hu_inv (φ k) g).symm
  have hyLim_pos : ∀ f : F, 0 < yLim f := fun f ↦ by
    rcases lt_or_eq_of_le (hyLim_box f).1 with hpos | hzero; · exact hpos
    exfalso; let F₁ : Finset F := Finset.univ.filter fun g ↦ yLim g = 0
    have hpos_out : ∀ g ∉ F₁, 0 < yLim g := fun g hg ↦ lt_of_le_of_ne (hyLim_box g).1
      fun h ↦ hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, h.symm⟩)
    have hint := tendsto_finsetSum (S.interiorEdges F₁) (a := fun _ ↦ 2 * Real.pi) fun e he ↦ by
      obtain ⟨hL, hR⟩ := (S.mem_interiorEdges_iff F₁ e).mp he
      exact (tendsto_cuspTriBetaU_add_pi_of_atBot (hθ e) (hu_atBot _ (Finset.mem_filter.mp hL).2)
        (hu_atBot _ (Finset.mem_filter.mp hR).2)).const_mul 2
    have hleft := tendsto_finsetSum (S.leftBdryEdges F₁) (a := fun _ ↦ 2 * Real.pi) fun e he ↦ by
      obtain ⟨hL, hR⟩ := (S.mem_leftBdryEdges_iff F₁ e).mp he
      exact (tendsto_cuspTriBetaLeftU_pi_of_atBot (hθ e)
        (hu_atBot _ (Finset.mem_filter.mp hL).2) (hu_nhds _ (hpos_out _ hR))).const_mul 2
    have hright := tendsto_finsetSum (S.rightBdryEdges F₁) (a := fun _ ↦ 2 * Real.pi) fun e he ↦ by
      obtain ⟨hL, hR⟩ := (S.mem_rightBdryEdges_iff F₁ e).mp he
      exact (tendsto_cuspTriBetaRightU_pi_of_atBot (hθ e)
        (hu_nhds _ (hpos_out _ hL)) (hu_atBot _ (Finset.mem_filter.mp hR).2)).const_mul 2
    have hcomb := (hint.add hleft).add hright
    rw [show (∑ _e ∈ S.interiorEdges F₁, 2 * Real.pi) + (∑ _e ∈ S.leftBdryEdges F₁, 2 * Real.pi) +
      (∑ _e ∈ S.rightBdryEdges F₁, 2 * Real.pi) = 2 * (S.incidentEdges F₁).card * Real.pi by
      simp only [Finset.sum_const, nsmul_eq_mul, S.card_incidentEdges_eq F₁]; push_cast; ring]
      at hcomb
    have hsum_rhs := hcomb.congr fun k ↦ (sum_combCurvatureFromAngles_eq S
      (fun e x ↦ cuspTriBetaLeftU (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
      (fun e x ↦ cuspTriBetaRightU (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
      (uSeq (φ k)) F₁).symm
    have hsum_lhs := tendsto_finsetSum F₁ fun g _ ↦ (continuous_apply g).tendsto KHat |>.comp hK_sub
    linarith [tendsto_nhds_unique hsum_lhs hsum_rhs,
      hAdm.2 F₁ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hzero.symm⟩⟩]
  let uLim : F → ℝ := fun f ↦ 1 - 1 / yLim f
  have huLim_mem : uLim ∈ negOrthant F := fun f ↦ by
    dsimp only [uLim]; linarith [one_lt_one_div (hyLim_pos f) (hyLim_lt_one f)]
  have hu_lim : Tendsto (fun k ↦ uSeq (φ k)) atTop (𝓝 uLim) :=
    tendsto_pi_nhds.mpr fun f ↦ hu_nhds f (hyLim_pos f)
  have hK_cont := (contDiffOn_cuspCurvatureU S hθ).continuousOn.continuousAt
    ((isOpen_negOrthant F).mem_nhds huLim_mem)
  exact ⟨uLim, huLim_mem, tendsto_nhds_unique (hK_cont.tendsto.comp hu_lim) hK_sub⟩

/-- Exact curvature image theorem: `cuspCurvatureU S θ '' negOrthant F` equals the admissible
cone `{KHat | IsCuspCurvatureAdmissible S KHat}` whenever `∀ e, 0 < θ e`. -/
theorem image_cuspCurvatureU_eq (S : CellularSurface V E F) {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) :
    cuspCurvatureU S θ '' negOrthant F = {KHat : F → ℝ | IsCuspCurvatureAdmissible S KHat} := by
  cases nonempty_fintype F; apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩; exact isCuspCurvatureAdmissible_cuspCurvatureU S hθ hu
  · refine (convex_setOf_isCuspCurvatureAdmissible S).isPreconnected.subset_of_closure_inter_subset
      (isOpen_image_cuspCurvatureU S hθ) ?_ ?_
    · obtain ⟨u₀, hu₀⟩ := nonempty_negOrthant F
      exact ⟨cuspCurvatureU S θ u₀, isCuspCurvatureAdmissible_cuspCurvatureU S hθ hu₀, u₀, hu₀, rfl⟩
    · rintro KHat ⟨hmem_cl, hAdm⟩
      obtain ⟨ySeq, hy_mem, hy_tendsto⟩ := mem_closure_iff_seq_limit.mp hmem_cl
      choose uSeq huSeq_mem huSeq_eq using hy_mem
      exact mem_image_cuspCurvatureU_of_tendsto S hθ huSeq_mem hAdm
        (hy_tendsto.congr fun m ↦ (huSeq_eq m).symm)

/-- Exact range of `cuspCurvature S θ` on `F → ℝ`. -/
theorem range_cuspCurvature_eq (S : CellularSurface V E F) {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) :
    Set.range (cuspCurvature S θ) = {KHat : F → ℝ | IsCuspCurvatureAdmissible S KHat} := by
  rw [← image_cuspCurvatureU_eq S hθ]; ext KHat
  simp only [Set.mem_range, Set.mem_image, cuspCurvature_def]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨uVecOfRadius r, uVecOfRadius_mem_negOrthant r, hr⟩,
    fun ⟨u, hu, huK⟩ ↦ ⟨radiusVecOfU u, (congrArg (cuspCurvatureU S θ)
      (uVecOfRadius_radiusVecOfU hu)).trans huK⟩⟩

/-- Existence and uniqueness of `u ∈ negOrthant F` realizing `KHat : F → ℝ`. -/
theorem existsUnique_cuspCurvatureU_eq_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    (∃! u : F → ℝ, u ∈ negOrthant F ∧ cuspCurvatureU S θ u = KHat) ↔
      IsCuspCurvatureAdmissible S KHat := by
  refine ⟨fun ⟨u, ⟨hu, hKu⟩, _⟩ ↦ hKu ▸ isCuspCurvatureAdmissible_cuspCurvatureU S hθ hu,
    fun hAdm ↦ ?_⟩
  obtain ⟨u, hu, hKu⟩ : KHat ∈ cuspCurvatureU S θ '' negOrthant F := by
    rw [image_cuspCurvatureU_eq S hθ]; exact hAdm
  exact ⟨u, ⟨hu, hKu⟩, fun u' ⟨hu', heq⟩ ↦ injOn_cuspCurvatureU S hθ hu' hu (heq.trans hKu.symm)⟩

/-- Existence and uniqueness of radii `r : F → ℝ` realizing `KHat : F → ℝ`. -/
theorem existsUnique_cuspCurvature_eq_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    (∃! r : F → ℝ, cuspCurvature S θ r = KHat) ↔ IsCuspCurvatureAdmissible S KHat := by
  simp_rw [cuspCurvature_def, existsUnique_uVecOfRadius_iff (cuspCurvatureU S θ · = KHat),
    existsUnique_cuspCurvatureU_eq_iff S hθ]

/-- Existence and uniqueness of `u ∈ negOrthant F` under `∀ f, 0 < KHat f`. -/
theorem existsUnique_cuspCurvatureU_eq_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    (∃! u : F → ℝ, u ∈ negOrthant F ∧ cuspCurvatureU S θ u = KHat) ↔ ∀ F' : Finset F,
      F'.Nonempty → ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi :=
  (existsUnique_cuspCurvatureU_eq_iff S hθ KHat).trans (and_iff_right hK)

/-- Existence and uniqueness of a `(1, 1, 0)` circle pattern `r : F → ℝ` under `∀ f, 0 < KHat f`. -/
theorem existsUnique_cuspCurvature_eq_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    (∃! r : F → ℝ, cuspCurvature S θ r = KHat) ↔ ∀ F' : Finset F,
      F'.Nonempty → ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi :=
  (existsUnique_cuspCurvature_eq_iff S hθ KHat).trans (and_iff_right hK)

end FiniteFace
end ExistenceUniqueness

/-! ### 3. Combinatorial Ricci and Calabi Energies, Flows, Trapping, and Exponential Convergence -/

section FlowsAndEnergies
variable {V E F : Type*} [Fintype E]

/-- Modified `(1, 1, 0)` Ricci energy $\mathcal{E}(u) + \sum_{f \in F} \hat{K}_f u_f$. -/
def cuspRicciEnergyU [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) : ℝ :=
  ricciEnergy (cuspPotentialU S θ) KHat u
theorem cuspRicciEnergyU_def [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    cuspRicciEnergyU S θ KHat u = ricciEnergy (cuspPotentialU S θ) KHat u := rfl
@[grind =]
theorem cuspRicciEnergyU_eq [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    cuspRicciEnergyU S θ KHat u = cuspPotentialU S θ u + ∑ f : F, KHat f * u f := by
  rw [cuspRicciEnergyU_def, ricciEnergy_def]

/-- Strict convexity of `cuspRicciEnergyU S θ KHat` on `negOrthant F`. -/
theorem strictConvexOn_cuspRicciEnergyU [Fintype F] (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    StrictConvexOn ℝ (negOrthant F) (cuspRicciEnergyU S θ KHat) :=
  strictConvexOn_ricciEnergy KHat (strictConvexOn_cuspPotentialU S hθ)

variable [DecidableEq F]

/-- Combinatorial Calabi energy $\frac{1}{2} \sum_{f \in F} (K_f(u) - \hat{K}_f)^2$. -/
def cuspCalabiEnergyU [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) : ℝ :=
  calabiEnergy (cuspCurvatureU S θ) KHat u
theorem cuspCalabiEnergyU_def [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    cuspCalabiEnergyU S θ KHat u = calabiEnergy (cuspCurvatureU S θ) KHat u := rfl
@[grind =]
theorem cuspCalabiEnergyU_eq [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    cuspCalabiEnergyU S θ KHat u = (1 / 2 : ℝ) * ∑ f : F, (cuspCurvatureU S θ u f - KHat f) ^ 2 :=
  calabiEnergy_def _ _ _

/-- Combinatorial Ricci flow vector field $u_f' = K_f(u) - \hat{K}_f$ in conformal coordinates. -/
def cuspRicciFlowU (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) : F → ℝ :=
  ricciFlowField (cuspCurvatureU S θ) KHat u
theorem cuspRicciFlowU_def (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    cuspRicciFlowU S θ KHat u = ricciFlowField (cuspCurvatureU S θ) KHat u := rfl
@[simp, grind =]
theorem cuspRicciFlowU_apply (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) (f : F) :
    cuspRicciFlowU S θ KHat u f = cuspCurvatureU S θ u f - KHat f := rfl

/-- Combinatorial Calabi flow vector field $u' = -\Delta(u)(K(u) - \hat{K})$ in `u`-coordinates. -/
def cuspCalabiFlowU [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) : F → ℝ :=
  calabiFlowField (cuspLaplacianU S θ) (cuspCurvatureU S θ) KHat u
theorem cuspCalabiFlowU_def [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    cuspCalabiFlowU S θ KHat u = calabiFlowField (cuspLaplacianU S θ) (cuspCurvatureU S θ) KHat u :=
  rfl
@[simp, grind =]
theorem cuspCalabiFlowU_apply [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat u : F → ℝ) (f : F) : cuspCalabiFlowU S θ KHat u f =
      -((cuspLaplacianU S θ u).mulVec (cuspCurvatureU S θ u - KHat) f) := rfl

/-- Combinatorial Ricci flow vector field in radius coordinates. -/
def cuspRicciFlowR (S : CellularSurface V E F) (θ : E → ℝ) (KHat r : F → ℝ) : F → ℝ :=
  radiusFlowField (cuspRicciFlowU S θ KHat) r
theorem cuspRicciFlowR_def (S : CellularSurface V E F) (θ : E → ℝ) (KHat r : F → ℝ) :
    cuspRicciFlowR S θ KHat r = radiusFlowField (cuspRicciFlowU S θ KHat) r := rfl
@[simp, grind =]
theorem cuspRicciFlowR_apply (S : CellularSurface V E F) (θ : E → ℝ) (KHat r : F → ℝ) (f : F) :
    cuspRicciFlowR S θ KHat r f =
      2⁻¹ * Real.exp (r f) * (cuspCurvatureU S θ (uVecOfRadius r) f - KHat f) := by
  rw [cuspRicciFlowR_def, radiusFlowField_apply, cuspRicciFlowU_apply, one_div]

/-- Match between `cuspRicciFlowR` and `(K_f(r) - K̂_f) * genRadiusFlowFactor 1 0 (r_f)`. -/
@[grind =]
theorem cuspRicciFlowR_eq_genRadiusFlowFactor (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat r : F → ℝ) (f : F) : cuspRicciFlowR S θ KHat r f =
      (cuspCurvature S θ r f - KHat f) * genRadiusFlowFactor 1 0 (r f) := by
  rw [cuspRicciFlowR_apply, cuspCurvature_apply, genRadiusFlowFactor_zero_right, one_div, mul_comm]

/-- Combinatorial Calabi flow vector field in radius coordinates. -/
def cuspCalabiFlowR [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat r : F → ℝ) : F → ℝ :=
  radiusFlowField (cuspCalabiFlowU S θ KHat) r
theorem cuspCalabiFlowR_def [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat r : F → ℝ) :
    cuspCalabiFlowR S θ KHat r = radiusFlowField (cuspCalabiFlowU S θ KHat) r := rfl
@[simp, grind =]
theorem cuspCalabiFlowR_apply [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat r : F → ℝ) (f : F) : cuspCalabiFlowR S θ KHat r f =
      -(2⁻¹ * Real.exp (r f) * (cuspLaplacianU S θ (uVecOfRadius r)).mulVec
        (cuspCurvatureU S θ (uVecOfRadius r) - KHat) f) := by
  rw [cuspCalabiFlowR_def, radiusFlowField_apply, cuspCalabiFlowU_apply, one_div, mul_neg]

/-- Match between `cuspCalabiFlowR` and `-(Δ(K(r) - K̂))_f * genRadiusFlowFactor 1 0 (r_f)`. -/
@[grind =]
theorem cuspCalabiFlowR_eq_genRadiusFlowFactor [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat r : F → ℝ) (f : F) : cuspCalabiFlowR S θ KHat r f =
      -((cuspLaplacianU S θ (uVecOfRadius r)).mulVec (cuspCurvature S θ r - KHat) f) *
        genRadiusFlowFactor 1 0 (r f) := by
  rw [cuspCalabiFlowR_apply, cuspCurvature_def, genRadiusFlowFactor_zero_right, one_div]; ring

private lemma exists_upper_barrier_cuspCurvatureU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (f : F) {η : ℝ} (hη : 0 < η) :
    ∃ c < 0, ∀ z ∈ negOrthant F, c < z f → cuspCurvatureU S θ z f < η := by
  obtain ⟨e₀, _⟩ := S.face_incident f
  have hcard_pos : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e₀⟩)
  let ε : ℝ := η / (4 * Fintype.card E)
  have hε_pos : 0 < ε := div_pos hη (by positivity)
  choose cL hcL_neg hcL_lt using fun e ↦ exists_cuspTriBetaLeftU_lt_of_u_near_zero (hθ e) hε_pos
  choose cR hcR_neg hcR_lt using fun e ↦ exists_cuspTriBetaRightU_lt_of_u_near_zero (hθ e) hε_pos
  let c : ℝ := Finset.univ.sup' ⟨e₀, Finset.mem_univ e₀⟩ fun e ↦ max (cL e) (cR e)
  refine ⟨c, (Finset.sup'_lt_iff ⟨e₀, Finset.mem_univ e₀⟩).mpr fun e _ ↦
    max_lt (hcL_neg e) (hcR_neg e), fun z hz hzf ↦ ?_⟩
  rw [cuspCurvatureU_apply]
  refine (Finset.sum_lt_sum_of_nonempty (g := fun _ : E ↦ 4 * ε)
    ⟨e₀, Finset.mem_univ e₀⟩ fun e _ ↦ ?_).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ε]; field_simp)
  have hc_le := Finset.le_sup' (fun e' ↦ max (cL e') (cR e')) (Finset.mem_univ e)
  have hL_bdd : (if S.faceLeft e = f then 2 * cuspTriBetaLeftU (θ e) (z (S.faceLeft e))
      (z (S.faceRight e)) else 0) < 2 * ε := by
    by_cases hL : S.faceLeft e = f
    · simp only [hL, ↓reduceIte]; linarith [hcL_lt e (z f)
        ⟨((le_max_left _ _).trans hc_le).trans_lt hzf, hz f⟩ _ (hz (S.faceRight e))]
    · simp only [hL, ↓reduceIte]; positivity
  have hR_bdd : (if S.faceRight e = f then 2 * cuspTriBetaRightU (θ e) (z (S.faceLeft e))
      (z (S.faceRight e)) else 0) < 2 * ε := by
    by_cases hR : S.faceRight e = f
    · simp only [hR, ↓reduceIte]; linarith [hcR_lt e (z f)
        ⟨((le_max_right _ _).trans hc_le).trans_lt hzf, hz f⟩ _ (hz (S.faceLeft e))]
    · simp only [hR, ↓reduceIte]; positivity
  linarith

end FlowsAndEnergies

private lemma eq_zero_of_radiusFlow_exp_decay {F : Type*} [Fintype F] {vU : (F → ℝ) → (F → ℝ)}
    (hv_lip : LocallyLipschitzOn (negOrthant F) vU) {r₀ rStar : F → ℝ} {r : ℝ → F → ℝ}
    (hr_sol : ODE.IsGlobalForwardODESol (radiusFlowField vU) Set.univ r₀ r)
    {C α : ℝ} (hα : 0 < α) (hdec : ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) :
    vU (uVecOfRadius rStar) = 0 :=
  eq_zero_of_isGlobalForwardODESol_map_exp_decay
    (isGlobalForwardODESol_radiusFlowField_iff.mp hr_sol)
    ((continuous_pi fun f ↦ continuous_uOfRadius.comp (continuous_apply f)).continuousAt)
    hα hdec (hv_lip.continuousOn.continuousWithinAt (uVecOfRadius_mem_negOrthant rStar))

section FlowAnalysis
variable {V E F : Type*} [Fintype E] [Fintype F] [DecidableEq F]

/-- Fréchet derivative of `cuspRicciEnergyU S θ KHat` on `negOrthant F`. -/
theorem hasFDerivAt_cuspRicciEnergyU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) {u : F → ℝ} (hu : u ∈ negOrthant F) :
    HasFDerivAt (cuspRicciEnergyU S θ KHat) (covectorCLM (KHat - cuspCurvatureU S θ u)) u := by
  rw [funext (cuspRicciEnergyU_def S θ KHat)]
  exact hasFDerivAt_ricciEnergy (hasFDerivAt_cuspPotentialU S hθ hu)

/-- Fréchet derivative of `cuspCalabiEnergyU S θ KHat` on `negOrthant F`. -/
theorem hasFDerivAt_cuspCalabiEnergyU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) {u : F → ℝ} (hu : u ∈ negOrthant F) :
    HasFDerivAt (cuspCalabiEnergyU S θ KHat)
      (covectorCLM ((cuspLaplacianU S θ u).mulVec (cuspCurvatureU S θ u - KHat))) u := by
  rw [funext (cuspCalabiEnergyU_def S θ KHat)]
  exact hasFDerivAt_calabiEnergy (hasFDerivAt_cuspCurvatureU S hθ hu) (cuspLaplacianU_isSymm S θ u)

/-- Time derivative of `cuspRicciEnergyU` along `cuspRicciFlowU`. -/
theorem hasDerivAt_cuspRicciEnergyU_along_ricciFlow (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : u t ∈ negOrthant F) (hu' : HasDerivAt u (cuspRicciFlowU S θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ cuspRicciEnergyU S θ KHat (u s))
      (-∑ f : F, (cuspCurvatureU S θ (u t) f - KHat f) ^ 2) t := by
  refine ((hasFDerivAt_cuspRicciEnergyU S hθ KHat hu).comp_hasDerivAt t hu').congr_deriv ?_
  simp only [covectorCLM_apply, Pi.sub_apply, cuspRicciFlowU_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity $\frac{\mathrm{d}}{\mathrm{d}t}\tilde{\mathcal{E}}(u(t)) \le 0$ along
`cuspRicciFlowU`. -/
theorem deriv_cuspRicciEnergyU_along_ricciFlow_nonpos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : u t ∈ negOrthant F) (hu' : HasDerivAt u (cuspRicciFlowU S θ KHat (u t)) t) :
    deriv (fun s ↦ cuspRicciEnergyU S θ KHat (u s)) t ≤ 0 := by
  rw [(hasDerivAt_cuspRicciEnergyU_along_ricciFlow S hθ KHat hu hu').deriv]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Time derivative of `cuspCalabiEnergyU` along `cuspRicciFlowU`. -/
theorem hasDerivAt_cuspCalabiEnergyU_along_ricciFlow (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : u t ∈ negOrthant F) (hu' : HasDerivAt u (cuspRicciFlowU S θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ cuspCalabiEnergyU S θ KHat (u s)) (dotProduct
      (cuspCurvatureU S θ (u t) - KHat) ((cuspLaplacianU S θ (u t)).mulVec
        (cuspCurvatureU S θ (u t) - KHat))) t := by
  refine ((hasFDerivAt_cuspCalabiEnergyU S hθ KHat hu).comp_hasDerivAt t hu').congr_deriv ?_
  rw [covectorCLM_eq_dotProduct, cuspRicciFlowU_def, ricciFlowField_def, dotProduct_comm]

/-- Monotonicity $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{C}(u(t)) \le 0$ along `cuspRicciFlowU`. -/
theorem deriv_cuspCalabiEnergyU_along_ricciFlow_nonpos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : u t ∈ negOrthant F) (hu' : HasDerivAt u (cuspRicciFlowU S θ KHat (u t)) t) :
    deriv (fun s ↦ cuspCalabiEnergyU S θ KHat (u s)) t ≤ 0 := by
  rw [(hasDerivAt_cuspCalabiEnergyU_along_ricciFlow S hθ KHat hu hu').deriv]
  exact (eq_or_ne (cuspCurvatureU S θ (u t) - KHat) 0).elim (fun h0 ↦ by simp [h0])
    fun h0 ↦ (cuspLaplacianU_negDef S hθ hu h0).le

/-- Time derivative of `cuspCalabiEnergyU` along `cuspCalabiFlowU`. -/
theorem hasDerivAt_cuspCalabiEnergyU_along_calabiFlow (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : u t ∈ negOrthant F) (hu' : HasDerivAt u (cuspCalabiFlowU S θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ cuspCalabiEnergyU S θ KHat (u s)) (-∑ f : F,
      ((cuspLaplacianU S θ (u t)).mulVec (cuspCurvatureU S θ (u t) - KHat) f) ^ 2) t := by
  refine ((hasFDerivAt_cuspCalabiEnergyU S hθ KHat hu).comp_hasDerivAt t hu').congr_deriv ?_
  simp only [covectorCLM_apply, cuspCalabiFlowU_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{C}(u(t)) \le 0$ along `cuspCalabiFlowU`. -/
theorem deriv_cuspCalabiEnergyU_along_calabiFlow_nonpos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : u t ∈ negOrthant F) (hu' : HasDerivAt u (cuspCalabiFlowU S θ KHat (u t)) t) :
    deriv (fun s ↦ cuspCalabiEnergyU S θ KHat (u s)) t ≤ 0 := by
  rw [(hasDerivAt_cuspCalabiEnergyU_along_calabiFlow S hθ KHat hu hu').deriv]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Time derivative of `cuspRicciEnergyU` along `cuspCalabiFlowU`. -/
theorem hasDerivAt_cuspRicciEnergyU_along_calabiFlow (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : u t ∈ negOrthant F) (hu' : HasDerivAt u (cuspCalabiFlowU S θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ cuspRicciEnergyU S θ KHat (u s)) (dotProduct
      (cuspCurvatureU S θ (u t) - KHat) ((cuspLaplacianU S θ (u t)).mulVec
        (cuspCurvatureU S θ (u t) - KHat))) t := by
  refine ((hasFDerivAt_cuspRicciEnergyU S hθ KHat hu).comp_hasDerivAt t hu').congr_deriv ?_
  simp only [covectorCLM_apply, dotProduct, Pi.sub_apply, cuspCalabiFlowU_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity $\frac{\mathrm{d}}{\mathrm{d}t}\tilde{\mathcal{E}}(u(t)) \le 0$ along
`cuspCalabiFlowU`. -/
theorem deriv_cuspRicciEnergyU_along_calabiFlow_nonpos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu : u t ∈ negOrthant F) (hu' : HasDerivAt u (cuspCalabiFlowU S θ KHat (u t)) t) :
    deriv (fun s ↦ cuspRicciEnergyU S θ KHat (u s)) t ≤ 0 := by
  rw [(hasDerivAt_cuspRicciEnergyU_along_calabiFlow S hθ KHat hu hu').deriv]
  exact (eq_or_ne (cuspCurvatureU S θ (u t) - KHat) 0).elim (fun h0 ↦ by simp [h0])
    fun h0 ↦ (cuspLaplacianU_negDef S hθ hu h0).le

private lemma locallyLipschitzOn_cuspRicciFlowU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    LocallyLipschitzOn (negOrthant F) (cuspRicciFlowU S θ KHat) :=
  (((contDiffOn_cuspCurvatureU S hθ).sub contDiffOn_const).of_le le_top).locallyLipschitzOn
    (convex_negOrthant F)

private lemma locallyLipschitzOn_cuspCalabiFlowU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    LocallyLipschitzOn (negOrthant F) (cuspCalabiFlowU S θ KHat) := by
  refine (ContDiffOn.of_le (contDiffOn_pi.mpr fun f ↦ ?_) (le_top (a := 1))).locallyLipschitzOn
    (convex_negOrthant F)
  simp_rw [cuspCalabiFlowU_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
  exact (ContDiffOn.sum fun g _ ↦ (contDiffOn_cuspLaplacianU_apply S hθ f g).mul
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) g).contDiff.comp_contDiffOn
      (contDiffOn_cuspCurvatureU S hθ)).sub contDiffOn_const)).neg

private lemma cuspCalabiFlowU_edge_decomp (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat z : F → ℝ) (f : F) :
    cuspCalabiFlowU S θ KHat z f = ∑ e : E, (
      (if S.faceLeft e = f then 2 * cuspTriWeightU (θ e) (z (S.faceLeft e)) (z (S.faceRight e)) *
          (cuspTriCoshLenU (θ e) (z (S.faceLeft e)) (z (S.faceRight e)) *
            (cuspCurvatureU S θ z f - KHat f) -
            (cuspCurvatureU S θ z (S.faceRight e) - KHat (S.faceRight e))) else 0) +
      (if S.faceRight e = f then 2 * cuspTriWeightU (θ e) (z (S.faceLeft e)) (z (S.faceRight e)) *
          (cuspTriCoshLenU (θ e) (z (S.faceLeft e)) (z (S.faceRight e)) *
            (cuspCurvatureU S θ z f - KHat f) -
            (cuspCurvatureU S θ z (S.faceLeft e) - KHat (S.faceLeft e))) else 0)) := by
  rw [cuspCalabiFlowU_apply, cuspLaplacianU_mulVec_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hL : S.faceLeft e = f <;> by_cases hR : S.faceRight e = f <;> simp [hL, hR] <;> ring

private lemma exists_upper_barrier_cuspCalabiFlowU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hK : ∀ g : F, 0 < KHat g)
    {L : ℝ} (hL_neg : L < 0) (f : F) :
    ∃ c < 0, ∀ z ∈ negOrthant F, (∀ g : F, L ≤ z g) → c < z f →
      cuspCalabiFlowU S θ KHat z f < 0 := by
  obtain ⟨e₀, he₀⟩ := S.face_incident f
  let Kmax : ℝ := Finset.univ.sup' ⟨f, Finset.mem_univ f⟩ fun g ↦ |KHat g|
  let Merr : ℝ := 4 * (Fintype.card E : ℝ) * Real.pi + Kmax + 1
  have hMerr_pos : 0 < Merr := by
    have : 0 ≤ Kmax := (abs_nonneg _).trans (Finset.le_sup' (fun g ↦ |KHat g|) (Finset.mem_univ f))
    dsimp [Merr]; positivity
  have h_err_bdd : ∀ (z : F → ℝ) (g : F), |cuspCurvatureU S θ z g - KHat g| ≤ Merr := fun z g ↦ by
    have hKg_le : cuspCurvatureU S θ z g ≤ 4 * (Fintype.card E : ℝ) * Real.pi := by
      rw [cuspCurvatureU_apply]
      refine (Finset.sum_le_sum (g := fun _ : E ↦ 4 * Real.pi) fun e _ ↦ ?_).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
      split_ifs <;> linarith [cuspTriBetaLeftU_lt_pi (θ e) (z (S.faceLeft e)) (z (S.faceRight e)),
        cuspTriBetaRightU_lt_pi (θ e) (z (S.faceLeft e)) (z (S.faceRight e)), Real.pi_pos]
    have habs := abs_sub (cuspCurvatureU S θ z g) (KHat g)
    rw [abs_of_pos (cuspCurvatureU_pos S θ z g)] at habs
    dsimp [Merr]; linarith [Finset.le_sup' (fun g' ↦ |KHat g'|) (Finset.mem_univ g)]
  obtain ⟨c₁, hc₁_neg, hc₁_lt⟩ := exists_upper_barrier_cuspCurvatureU S hθ f (half_pos (hK f))
  let B : ℝ := 4 * Merr / KHat f
  have hB_pos : 0 < B := div_pos (by positivity) (hK f)
  have hnegL_pos : 0 < -L := neg_pos.mpr hL_neg
  let cEdge : E → ℝ := fun e ↦ -(2 * (θ e) ^ 2 / ((-L) * B))
  refine ⟨max c₁ (Finset.univ.sup' ⟨e₀, Finset.mem_univ e₀⟩ cEdge), max_lt hc₁_neg
    ((Finset.sup'_lt_iff _).mpr fun e _ ↦ neg_lt_zero.mpr (div_pos
      (mul_pos two_pos (sq_pos_of_pos (hθ e))) (mul_pos hnegL_pos hB_pos))),
    fun z hz hz_lo hzf ↦ ?_⟩
  have hdf_neg : cuspCurvatureU S θ z f - KHat f < -KHat f / 2 := by
    linarith [hc₁_lt z hz ((le_max_left _ _).trans_lt hzf)]
  have hterm_neg : ∀ (e : E) (g : F),
      cuspTriCoshLenU (θ e) (z f) (z g) * (cuspCurvatureU S θ z f - KHat f) -
        (cuspCurvatureU S θ z g - KHat g) < 0 := fun e g ↦ by
    have hce_lt : cEdge e < z f :=
      (Finset.le_sup' cEdge (Finset.mem_univ e)).trans_lt ((le_max_right _ _).trans_lt hzf)
    have hzf_up : -z f < 2 * (θ e) ^ 2 / ((-L) * B) := by dsimp [cEdge] at hce_lt; linarith
    have hm1 := mul_le_mul_of_nonneg_left (show -z g ≤ -L by linarith [hz_lo g])
      (neg_pos.mpr (hz f)).le
    have hm2 := mul_lt_mul_of_pos_right hzf_up hnegL_pos
    have hm3 : (2 * (θ e) ^ 2 / ((-L) * B)) * (-L) = 2 * (θ e) ^ 2 / B := by
      rw [mul_comm (-L) B, ← div_div, div_mul_cancel₀ _ hnegL_pos.ne']
    have hprod_lt : B * (z f * z g) < 2 * (θ e) ^ 2 := by
      rw [mul_comm]; exact (lt_div_iff₀ hB_pos).mp (by nlinarith)
    have hcosh_gt : B < cuspTriCoshLenU (θ e) (z f) (z g) := by
      linarith [(lt_div_iff₀ (mul_pos_of_neg_of_neg (hz f) (hz g))).mpr hprod_lt,
        cuspTriCoshLenU_ge_one_add (θ e) (hz f) (hz g)]
    have h1 := (mul_lt_mul_of_pos_left hdf_neg (hB_pos.trans hcosh_gt)).trans
      (mul_lt_mul_of_neg_right hcosh_gt (by linarith [hK f]))
    have hB_val : B * (-KHat f / 2) = -2 * Merr := by dsimp [B]; field_simp [(hK f).ne']; ring
    linarith [neg_le_of_abs_le (h_err_bdd z g)]
  let bL (e : E) : ℝ := if S.faceLeft e = f then 2 * cuspTriWeightU (θ e) (z (S.faceLeft e))
    (z (S.faceRight e)) * (cuspTriCoshLenU (θ e) (z (S.faceLeft e)) (z (S.faceRight e)) *
      (cuspCurvatureU S θ z f - KHat f) -
      (cuspCurvatureU S θ z (S.faceRight e) - KHat (S.faceRight e))) else 0
  let bR (e : E) : ℝ := if S.faceRight e = f then 2 * cuspTriWeightU (θ e) (z (S.faceLeft e))
    (z (S.faceRight e)) * (cuspTriCoshLenU (θ e) (z (S.faceLeft e)) (z (S.faceRight e)) *
      (cuspCurvatureU S θ z f - KHat f) -
      (cuspCurvatureU S θ z (S.faceLeft e) - KHat (S.faceLeft e))) else 0
  have hbL : ∀ e : E, bL e ≤ 0 ∧ (S.faceLeft e = f → bL e < 0) := fun e ↦ by
    dsimp only [bL]; by_cases hL : S.faceLeft e = f <;> simp only [hL, ↓reduceIte]
    · have h := mul_neg_of_pos_of_neg (mul_pos zero_lt_two (cuspTriWeightU_pos (hθ e) (hz f)
        (hz (S.faceRight e)))) (hterm_neg e (S.faceRight e)); exact ⟨h.le, fun _ ↦ h⟩
    · exact ⟨le_rfl, False.elim⟩
  have hbR : ∀ e : E, bR e ≤ 0 ∧ (S.faceRight e = f → bR e < 0) := fun e ↦ by
    dsimp only [bR]; by_cases hR : S.faceRight e = f <;> simp only [hR, ↓reduceIte]
    · rw [cuspTriCoshLenU_comm]; have h := mul_neg_of_pos_of_neg (mul_pos zero_lt_two
        (cuspTriWeightU_pos (hθ e) (hz (S.faceLeft e)) (hz f))) (hterm_neg e (S.faceLeft e))
      exact ⟨h.le, fun _ ↦ h⟩
    · exact ⟨le_rfl, False.elim⟩
  rw [cuspCalabiFlowU_edge_decomp, show (∑ e : E, _) = ∑ e : E, (bL e + bR e) from rfl,
    ← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun e _ ↦ by linarith [(hbL e).1, (hbR e).1])
    ⟨e₀, Finset.mem_univ e₀, he₀.elim (fun hL ↦ by linarith [(hbL e₀).2 hL, (hbR e₀).1])
      (fun hR ↦ by linarith [(hbL e₀).1, (hbR e₀).2 hR])⟩

private lemma isBounded_sublevel_cuspRicciEnergyU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat uStar : F → ℝ} (huStar : uStar ∈ negOrthant F)
    (hKuStar : cuspCurvatureU S θ uStar = KHat) (c : ℝ) :
    Bornology.IsBounded {z ∈ negOrthant F | cuspRicciEnergyU S θ KHat z ≤ c} :=
  isBounded_sublevel_of_strictConvexOn (isOpen_negOrthant F)
    (fun _ hz ↦ (hasFDerivAt_cuspRicciEnergyU S hθ KHat hz).continuousAt.continuousWithinAt)
    (strictConvexOn_cuspRicciEnergyU S hθ KHat) huStar
    (by rw [funext (cuspRicciEnergyU_def S θ KHat)]
        exact hasFDerivAt_ricciEnergy_eq_zero (hasFDerivAt_cuspPotentialU S hθ huStar) hKuStar) c

private lemma exists_ricci_sublevel_trap (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat uStar u₀ cBar : F → ℝ} (huStar : uStar ∈ negOrthant F)
    (hKuStar : cuspCurvatureU S θ uStar = KHat) (hu₀ : u₀ ∈ negOrthant F)
    (hcBar_neg : ∀ f, cBar f < 0) :
    ∃ Ktrap : Set (F → ℝ), IsCompact Ktrap ∧ Ktrap ⊆ negOrthant F ∧
      {z | z ∈ negOrthant F ∧ cuspRicciEnergyU S θ KHat z ≤ cuspRicciEnergyU S θ KHat u₀ ∧
        ∀ f, z f ≤ max (u₀ f) (cBar f)} ⊆ Ktrap :=
  exists_compact_iccBox_subset_negOrthant
    ((isBounded_sublevel_cuspRicciEnergyU S hθ huStar hKuStar
      (cuspRicciEnergyU S θ KHat u₀)).subset fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
    (fun f ↦ max_lt (hu₀ f) (hcBar_neg f)) (fun _ hz f ↦ hz.2.2 f)

private lemma exists_cuspRicciFlowU_exp_decay (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hAdm : IsCuspCurvatureAdmissible S KHat)
    {u₀ : F → ℝ} (hu₀ : u₀ ∈ negOrthant F) :
    ∃ uStar ∈ negOrthant F, cuspCurvatureU S θ uStar = KHat ∧
      ∃ u : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ u ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ w →
          Set.EqOn w u (Set.Ici 0)) ∧ ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
          (∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ∧ Tendsto u atTop (𝓝 uStar) := by
  obtain ⟨uStar, ⟨huStar, hKuStar⟩, _⟩ := (existsUnique_cuspCurvatureU_eq_iff S hθ KHat).mpr hAdm
  choose cBar hcBar_neg hcBar_lt using fun f ↦ exists_upper_barrier_cuspCurvatureU S hθ f (hAdm.1 f)
  obtain ⟨Ktrap, hKtrap_comp, hKtrap_sub, hA_sub⟩ :=
    exists_ricci_sublevel_trap S hθ huStar hKuStar hu₀ hcBar_neg
  let diss : (F → ℝ) → ℝ := fun z ↦ ∑ f : F, (cuspCurvatureU S θ z f - KHat f) ^ 2
  have hdiss_cont : ContinuousOn diss Ktrap := continuousOn_finsetSum Finset.univ fun f _ ↦
    (((continuous_apply f).comp_continuousOn ((contDiffOn_cuspCurvatureU S hθ).continuousOn.mono
      hKtrap_sub)).sub (continuousOn_const (c := KHat f))).pow 2
  obtain ⟨u, hu_sol, _, hu_uniq, hexp⟩ :=
    existsUnique_globalForwardODESol_of_lyapunov_trap (isOpen_negOrthant F)
      (locallyLipschitzOn_cuspRicciFlowU S hθ KHat) hKtrap_comp hKtrap_sub
      (hA_sub ⟨hu₀, le_rfl, fun _ ↦ le_max_left _ _⟩)
      (fun _ hz ↦ hasFDerivAt_cuspRicciEnergyU S hθ KHat hz)
      (fun _ _ ↦ by
        simp only [covectorCLM_apply, Pi.sub_apply, cuspRicciFlowU_apply, diss,
          ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      hdiss_cont (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun z hz hd0 ↦ injOn_cuspCurvatureU S hθ (hKtrap_sub hz) huStar ((funext fun f ↦
        sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          sq_nonneg _).mp hd0 f (Finset.mem_univ f)))).trans hKuStar.symm))
      (fun _ _ x hx hV_le t ht ↦ hA_sub ⟨hx.mem_domain ht, hV_le t ht, fun f ↦
        le_of_local_deriv_neg hx f (le_max_left _ _) (fun s hs hgt ↦ sub_neg.mpr
          (hcBar_lt f (x s) (hx.mem_domain hs) ((le_max_right _ _).trans_lt hgt))) t ht⟩)
      (by ext f; simp [hKuStar])
      ((hasFDerivAt_cuspCurvatureU S hθ huStar).sub (hasFDerivAt_const KHat uStar)
        |>.congr_fderiv (sub_zero _))
      (isHurwitzStable_of_dotProduct_mulVec_neg fun _ hv ↦ cuspLaplacianU_negDef S hθ huStar hv)
  exact ⟨uStar, huStar, hKuStar, u, hu_sol, hu_uniq, hexp⟩

private lemma exists_cuspCalabiFlowU_exp_decay (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hAdm : IsCuspCurvatureAdmissible S KHat)
    {u₀ : F → ℝ} (hu₀ : u₀ ∈ negOrthant F) :
    ∃ uStar ∈ negOrthant F, cuspCurvatureU S θ uStar = KHat ∧
      ∃ u : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ u ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ w →
          Set.EqOn w u (Set.Ici 0)) ∧ ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
          (∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ∧ Tendsto u atTop (𝓝 uStar) := by
  obtain ⟨uStar, ⟨huStar, hKuStar⟩, _⟩ := (existsUnique_cuspCurvatureU_eq_iff S hθ KHat).mpr hAdm
  obtain ⟨R, hR⟩ := (isBounded_sublevel_cuspRicciEnergyU S hθ huStar hKuStar
    (cuspRicciEnergyU S θ KHat u₀)).subset_closedBall 0
  let L : ℝ := min (-1) (-R)
  have hL_neg : L < 0 := (min_le_left (-1) (-R)).trans_lt (by norm_num)
  have hL_sub : ∀ z ∈ negOrthant F,
      cuspRicciEnergyU S θ KHat z ≤ cuspRicciEnergyU S θ KHat u₀ → ∀ g : F, L ≤ z g :=
    fun z hz hVz g ↦ (min_le_right _ _).trans (neg_le_of_abs_le
      ((norm_le_pi_norm z g).trans (by simpa using hR ⟨hz, hVz⟩)))
  choose cBar hcBar_neg hcBar_lt using fun f ↦
    exists_upper_barrier_cuspCalabiFlowU S hθ hAdm.1 hL_neg f
  obtain ⟨Ktrap, hKtrap_comp, hKtrap_sub, hA_sub⟩ :=
    exists_ricci_sublevel_trap S hθ huStar hKuStar hu₀ hcBar_neg
  let diss : (F → ℝ) → ℝ := fun z ↦ -dotProduct (cuspCurvatureU S θ z - KHat)
    ((cuspLaplacianU S θ z).mulVec (cuspCurvatureU S θ z - KHat))
  have hdiss_cont : ContinuousOn diss Ktrap := by
    have hK_c := (contDiffOn_cuspCurvatureU S hθ).continuousOn.mono hKtrap_sub
    exact (continuousOn_finsetSum Finset.univ fun f _ ↦ (((continuous_apply f).comp_continuousOn
      hK_c).sub (continuousOn_const (c := KHat f))).mul (continuousOn_finsetSum Finset.univ
        fun g _ ↦ ((contDiffOn_cuspLaplacianU_apply S hθ f g).continuousOn.mono hKtrap_sub).mul
          (((continuous_apply g).comp_continuousOn hK_c).sub
            (continuousOn_const (c := KHat g))))).neg
  have hJ_contAt := (continuousOn_cuspLaplacianU S hθ).continuousAt
    ((isOpen_negOrthant F).mem_nhds huStar)
  obtain ⟨u, hu_sol, _, hu_uniq, hexp⟩ :=
    existsUnique_globalForwardODESol_of_lyapunov_trap (isOpen_negOrthant F)
      (locallyLipschitzOn_cuspCalabiFlowU S hθ KHat) hKtrap_comp hKtrap_sub
      (hA_sub ⟨hu₀, le_rfl, fun _ ↦ le_max_left _ _⟩)
      (fun _ hz ↦ hasFDerivAt_cuspRicciEnergyU S hθ KHat hz)
      (fun _ _ ↦ by
        simp only [covectorCLM_apply, dotProduct, Pi.sub_apply, cuspCalabiFlowU_apply, diss,
          neg_neg]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      hdiss_cont
      (fun z hz ↦ (eq_or_ne (cuspCurvatureU S θ z - KHat) 0).elim (fun h0 ↦ by simp [diss, h0])
        fun h0 ↦ neg_nonneg.mpr (cuspLaplacianU_negDef S hθ hz h0).le)
      (fun z hz hd0 ↦ injOn_cuspCurvatureU S hθ (hKtrap_sub hz) huStar ((sub_eq_zero.mp (by
        by_contra hne; have := cuspLaplacianU_negDef S hθ (hKtrap_sub hz) hne
        dsimp only [diss] at hd0; linarith)).trans hKuStar.symm))
      (fun _ _ x hx hV_le t ht ↦ hA_sub ⟨hx.mem_domain ht, hV_le t ht, fun f ↦
        le_of_local_deriv_neg hx f (le_max_left _ _) (fun s hs hgt ↦
          hcBar_lt f (x s) (hx.mem_domain hs) (hL_sub (x s) (hx.mem_domain hs) (hV_le s hs))
            ((le_max_right _ _).trans_lt hgt)) t ht⟩)
      (by ext f; simp [hKuStar])
      (hasFDerivAt_calabiFlowField_at_eq hJ_contAt (hasFDerivAt_cuspCurvatureU S hθ huStar) hKuStar)
      (isHurwitzStable_neg_sq_of_isSymm_negDef (cuspLaplacianU_isSymm S θ uStar)
        fun _ hv ↦ cuspLaplacianU_negDef S hθ huStar hv)
  exact ⟨uStar, huStar, hKuStar, u, hu_sol, hu_uniq, hexp⟩

private lemma push_u_exp_decay_to_r {vU : (F → ℝ) → (F → ℝ)} {KHat : F → ℝ} {θ : E → ℝ}
    (S : CellularSurface V E F) (r₀ : F → ℝ) {uStar : F → ℝ} (huStar : uStar ∈ negOrthant F)
    (hKuStar : cuspCurvatureU S θ uStar = KHat) {u : ℝ → F → ℝ}
    (hu_sol : ODE.IsGlobalForwardODESol vU (negOrthant F) (uVecOfRadius r₀) u)
    (hu_uniq : ∀ w, ODE.IsGlobalForwardODESol vU (negOrthant F) (uVecOfRadius r₀) w →
      Set.EqOn w u (Set.Ici 0)) {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hdec : ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) :
    ∃ rStar : F → ℝ, cuspCurvature S θ rStar = KHat ∧
      ∃ r : ℝ → F → ℝ, ODE.IsGlobalForwardODESol (radiusFlowField vU) Set.univ r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (radiusFlowField vU) Set.univ r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C' > (0 : ℝ), ∃ α' > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C' * Real.exp (-α' * t) := by
  let rStar : F → ℝ := radiusVecOfU uStar
  have hrStar_eq : uVecOfRadius rStar = uStar := uVecOfRadius_radiusVecOfU huStar
  obtain ⟨C', hC', hdec_r⟩ := exists_radius_exp_decay_of_uVec_exp_decay hu_sol.continuousOn
    (fun _ ht ↦ hu_sol.mem_domain ht) hC hα (by rwa [hrStar_eq])
  have hp := isGlobalForwardODESol_radiusVecOfU hu_sol; rw [radiusVecOfU_uVecOfRadius] at hp
  refine ⟨rStar, by rw [cuspCurvature_def, hrStar_eq, hKuStar], fun t ↦ radiusVecOfU (u t), hp,
    fun w hw t ht ↦ ?_, C', hC', α, hα, hdec_r⟩
  have heq := hu_uniq _ (isGlobalForwardODESol_radiusFlowField_iff.mp hw) ht
  rw [← radiusVecOfU_uVecOfRadius (w t), show uVecOfRadius (w t) = u t from heq]

private lemma cuspCurvatureU_eq_of_ricciFlow_exp_decay {S : CellularSurface V E F} {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat u₀ uStar : F → ℝ} (huStar : uStar ∈ negOrthant F) {u : ℝ → F → ℝ}
    (hu_sol : ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ u)
    {C α : ℝ} (hα : 0 < α) (hdec : ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) :
    cuspCurvatureU S θ uStar = KHat := by
  have hv0 := eq_zero_of_isGlobalForwardODESol_exp_decay hu_sol hα hdec
    ((locallyLipschitzOn_cuspRicciFlowU S hθ KHat).continuousOn.continuousWithinAt huStar)
  exact funext fun f ↦ sub_eq_zero.mp (by simpa using congrFun hv0 f)

private lemma cuspCurvatureU_eq_of_calabiFlow_exp_decay {S : CellularSurface V E F} {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat u₀ uStar : F → ℝ} (huStar : uStar ∈ negOrthant F) {u : ℝ → F → ℝ}
    (hu_sol : ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ u)
    {C α : ℝ} (hα : 0 < α) (hdec : ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) :
    cuspCurvatureU S θ uStar = KHat := by
  have hv0 := eq_zero_of_isGlobalForwardODESol_exp_decay hu_sol hα hdec
    ((locallyLipschitzOn_cuspCalabiFlowU S hθ KHat).continuousOn.continuousWithinAt huStar)
  have hmul0 : (cuspLaplacianU S θ uStar).mulVec (cuspCurvatureU S θ uStar - KHat) = 0 :=
    neg_eq_zero.mp (funext fun f ↦ by simpa using congrFun hv0 f)
  exact sub_eq_zero.mp (mulVec_injective_of_dotProduct_mulVec_neg
    (fun _ hv ↦ cuspLaplacianU_negDef S hθ huStar hv) (hmul0.trans (Matrix.mulVec_zero _).symm))

/-- Uniform prescribed-curvature equivalence for `cuspRicciFlowU`. -/
theorem cuspRicciFlowU_prescribed_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    (∃ uStar ∈ negOrthant F, cuspCurvatureU S θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ u ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ w →
          Set.EqOn w u (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsCuspCurvatureAdmissible S KHat := by
  refine ⟨fun ⟨_, huS, hK, _⟩ ↦ hK ▸ isCuspCurvatureAdmissible_cuspCurvatureU S hθ huS,
    fun hAdm ↦ ?_⟩
  obtain ⟨uS, ⟨huS, hKuS⟩, hUniq⟩ := (existsUnique_cuspCurvatureU_eq_iff S hθ KHat).mpr hAdm
  refine ⟨uS, huS, hKuS, fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨uS', huS', hKuS', u, hu_sol, hu_u, C, hC, α, hα, hdec, _⟩ :=
    exists_cuspRicciFlowU_exp_decay S hθ hAdm hu₀
  exact (hUniq uS' ⟨huS', hKuS'⟩) ▸ ⟨u, hu_sol, hu_u, C, hC, α, hα, hdec⟩

/-- Uniform prescribed-curvature equivalence for `cuspRicciFlowU` under `∀ f, 0 < KHat f`. -/
theorem cuspRicciFlowU_prescribed_exp_decay_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    (∃ uStar ∈ negOrthant F, cuspCurvatureU S θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ u ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ w →
          Set.EqOn w u (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ F' : Finset F, F'.Nonempty →
        ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi :=
  (cuspRicciFlowU_prescribed_exp_decay_iff S hθ KHat).trans (and_iff_right hK)

/-- Global existence and exponential convergence equivalence for `cuspRicciFlowU`. -/
theorem cuspRicciFlowU_global_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    (∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ, ∃ uStar ∈ negOrthant F,
      ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ u ∧
      (∀ w, ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ w →
        Set.EqOn w u (Set.Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsCuspCurvatureAdmissible S KHat := by
  refine ⟨fun hall ↦ ?_, fun hAdm u₀ hu₀ ↦ ?_⟩
  · obtain ⟨u, uS, huS, hsol, _, _, _, α, hα, hdec⟩ :=
      hall _ (Classical.choose_spec (nonempty_negOrthant F))
    exact cuspCurvatureU_eq_of_ricciFlow_exp_decay hθ huS hsol hα hdec ▸
      isCuspCurvatureAdmissible_cuspCurvatureU S hθ huS
  · obtain ⟨uS, huS, _, hall⟩ := (cuspRicciFlowU_prescribed_exp_decay_iff S hθ KHat).mpr hAdm
    exact let ⟨u, hu⟩ := hall u₀ hu₀; ⟨u, uS, huS, hu⟩

/-- Global existence and exponential convergence equivalence for `cuspRicciFlowU` under
`∀ f, 0 < KHat f`. -/
theorem cuspRicciFlowU_global_exp_decay_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    (∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ, ∃ uStar ∈ negOrthant F,
      ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ u ∧
      (∀ w, ODE.IsGlobalForwardODESol (cuspRicciFlowU S θ KHat) (negOrthant F) u₀ w →
        Set.EqOn w u (Set.Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ F' : Finset F, F'.Nonempty →
        ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi :=
  (cuspRicciFlowU_global_exp_decay_iff S hθ KHat).trans (and_iff_right hK)

/-- Uniform prescribed-curvature equivalence for `cuspCalabiFlowU`. -/
theorem cuspCalabiFlowU_prescribed_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    (∃ uStar ∈ negOrthant F, cuspCurvatureU S θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ u ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ w →
          Set.EqOn w u (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsCuspCurvatureAdmissible S KHat := by
  refine ⟨fun ⟨_, huS, hK, _⟩ ↦ hK ▸ isCuspCurvatureAdmissible_cuspCurvatureU S hθ huS,
    fun hAdm ↦ ?_⟩
  obtain ⟨uS, ⟨huS, hKuS⟩, hUniq⟩ := (existsUnique_cuspCurvatureU_eq_iff S hθ KHat).mpr hAdm
  refine ⟨uS, huS, hKuS, fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨uS', huS', hKuS', u, hu_sol, hu_u, C, hC, α, hα, hdec, _⟩ :=
    exists_cuspCalabiFlowU_exp_decay S hθ hAdm hu₀
  exact (hUniq uS' ⟨huS', hKuS'⟩) ▸ ⟨u, hu_sol, hu_u, C, hC, α, hα, hdec⟩

/-- Uniform prescribed-curvature equivalence for `cuspCalabiFlowU` under `∀ f, 0 < KHat f`. -/
theorem cuspCalabiFlowU_prescribed_exp_decay_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    (∃ uStar ∈ negOrthant F, cuspCurvatureU S θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ u ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ w →
          Set.EqOn w u (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ F' : Finset F, F'.Nonempty →
        ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi :=
  (cuspCalabiFlowU_prescribed_exp_decay_iff S hθ KHat).trans (and_iff_right hK)

/-- Global existence and exponential convergence equivalence for `cuspCalabiFlowU`. -/
theorem cuspCalabiFlowU_global_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    (∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ, ∃ uStar ∈ negOrthant F,
      ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ u ∧
      (∀ w, ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ w →
        Set.EqOn w u (Set.Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsCuspCurvatureAdmissible S KHat := by
  refine ⟨fun hall ↦ ?_, fun hAdm u₀ hu₀ ↦ ?_⟩
  · obtain ⟨u, uS, huS, hsol, _, _, _, α, hα, hdec⟩ :=
      hall _ (Classical.choose_spec (nonempty_negOrthant F))
    exact cuspCurvatureU_eq_of_calabiFlow_exp_decay hθ huS hsol hα hdec ▸
      isCuspCurvatureAdmissible_cuspCurvatureU S hθ huS
  · obtain ⟨uS, huS, _, hall⟩ := (cuspCalabiFlowU_prescribed_exp_decay_iff S hθ KHat).mpr hAdm
    exact let ⟨u, hu⟩ := hall u₀ hu₀; ⟨u, uS, huS, hu⟩

/-- Global existence and exponential convergence equivalence for `cuspCalabiFlowU` under
`∀ f, 0 < KHat f`. -/
theorem cuspCalabiFlowU_global_exp_decay_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    (∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ, ∃ uStar ∈ negOrthant F,
      ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ u ∧
      (∀ w, ODE.IsGlobalForwardODESol (cuspCalabiFlowU S θ KHat) (negOrthant F) u₀ w →
        Set.EqOn w u (Set.Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      ∀ F' : Finset F, F'.Nonempty →
        ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi :=
  (cuspCalabiFlowU_global_exp_decay_iff S hθ KHat).trans (and_iff_right hK)

/-- Uniform prescribed-curvature equivalence for `cuspRicciFlowR`. -/
theorem cuspRicciFlowR_prescribed_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    (∃ rStar : F → ℝ, cuspCurvature S θ rStar = KHat ∧
      ∀ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (cuspRicciFlowR S θ KHat) Set.univ r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspRicciFlowR S θ KHat) Set.univ r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsCuspCurvatureAdmissible S KHat := by
  refine ⟨fun ⟨rS, hK, _⟩ ↦ hK ▸ isCuspCurvatureAdmissible_cuspCurvature S hθ rS, fun hAdm ↦ ?_⟩
  obtain ⟨rS, hrS, hUniq⟩ := (existsUnique_cuspCurvature_eq_iff S hθ KHat).mpr hAdm
  refine ⟨rS, hrS, fun r₀ ↦ ?_⟩
  obtain ⟨uS, huS, hKuS, u, hu_sol, hu_u, C, hC, α, hα, hdec, _⟩ :=
    exists_cuspRicciFlowU_exp_decay S hθ hAdm (uVecOfRadius_mem_negOrthant r₀)
  obtain ⟨rS', hrS', r, hr⟩ := push_u_exp_decay_to_r S r₀ huS hKuS hu_sol hu_u hC hα hdec
  exact (hUniq rS' hrS') ▸ ⟨r, hr⟩

/-- Global existence and exponential convergence equivalence for `cuspRicciFlowR`. -/
theorem cuspRicciFlowR_global_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    (∀ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ, ∃ rStar : F → ℝ,
      ODE.IsGlobalForwardODESol (cuspRicciFlowR S θ KHat) Set.univ r₀ r ∧
      (∀ w, ODE.IsGlobalForwardODESol (cuspRicciFlowR S θ KHat) Set.univ r₀ w →
        Set.EqOn w r (Set.Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsCuspCurvatureAdmissible S KHat := by
  refine ⟨fun hall ↦ ?_, fun hAdm r₀ ↦ ?_⟩
  · obtain ⟨r, rS, hr_sol, _, C, _, α, hα, hdec⟩ := hall 0
    have hv0 := eq_zero_of_radiusFlow_exp_decay (locallyLipschitzOn_cuspRicciFlowU S hθ KHat)
      hr_sol hα hdec
    exact (funext fun f ↦ sub_eq_zero.mp (by simpa using congrFun hv0 f)) ▸
      isCuspCurvatureAdmissible_cuspCurvature S hθ rS
  · obtain ⟨rS, _, hall⟩ := (cuspRicciFlowR_prescribed_exp_decay_iff S hθ KHat).mpr hAdm
    obtain ⟨r, hr⟩ := hall r₀; exact ⟨r, rS, hr⟩

/-- Uniform prescribed-curvature equivalence for `cuspCalabiFlowR`. -/
theorem cuspCalabiFlowR_prescribed_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    (∃ rStar : F → ℝ, cuspCurvature S θ rStar = KHat ∧
      ∀ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (cuspCalabiFlowR S θ KHat) Set.univ r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspCalabiFlowR S θ KHat) Set.univ r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsCuspCurvatureAdmissible S KHat := by
  refine ⟨fun ⟨rS, hK, _⟩ ↦ hK ▸ isCuspCurvatureAdmissible_cuspCurvature S hθ rS, fun hAdm ↦ ?_⟩
  obtain ⟨rS, hrS, hUniq⟩ := (existsUnique_cuspCurvature_eq_iff S hθ KHat).mpr hAdm
  refine ⟨rS, hrS, fun r₀ ↦ ?_⟩
  obtain ⟨uS, huS, hKuS, u, hu_sol, hu_u, C, hC, α, hα, hdec, _⟩ :=
    exists_cuspCalabiFlowU_exp_decay S hθ hAdm (uVecOfRadius_mem_negOrthant r₀)
  obtain ⟨rS', hrS', r, hr⟩ := push_u_exp_decay_to_r S r₀ huS hKuS hu_sol hu_u hC hα hdec
  exact (hUniq rS' hrS') ▸ ⟨r, hr⟩

/-- Global existence and exponential convergence equivalence for `cuspCalabiFlowR`. -/
theorem cuspCalabiFlowR_global_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) (KHat : F → ℝ) :
    (∀ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ, ∃ rStar : F → ℝ,
      ODE.IsGlobalForwardODESol (cuspCalabiFlowR S θ KHat) Set.univ r₀ r ∧
      (∀ w, ODE.IsGlobalForwardODESol (cuspCalabiFlowR S θ KHat) Set.univ r₀ w →
        Set.EqOn w r (Set.Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsCuspCurvatureAdmissible S KHat := by
  refine ⟨fun hall ↦ ?_, fun hAdm r₀ ↦ ?_⟩
  · obtain ⟨r, rS, hr_sol, _, C, _, α, hα, hdec⟩ := hall 0
    have hv0 := eq_zero_of_radiusFlow_exp_decay (locallyLipschitzOn_cuspCalabiFlowU S hθ KHat)
      hr_sol hα hdec
    have hmul0 : (cuspLaplacianU S θ (uVecOfRadius rS)).mulVec
        (cuspCurvatureU S θ (uVecOfRadius rS) - KHat) = 0 :=
      neg_eq_zero.mp (funext fun f ↦ by simpa using congrFun hv0 f)
    have hKeq : cuspCurvature S θ rS = KHat := sub_eq_zero.mp
      (mulVec_injective_of_dotProduct_mulVec_neg (fun _ hv ↦
        cuspLaplacianU_negDef S hθ (uVecOfRadius_mem_negOrthant rS) hv)
        (hmul0.trans (Matrix.mulVec_zero _).symm))
    exact hKeq ▸ isCuspCurvatureAdmissible_cuspCurvature S hθ rS
  · obtain ⟨rS, _, hall⟩ := (cuspCalabiFlowR_prescribed_exp_decay_iff S hθ KHat).mpr hAdm
    obtain ⟨r, hr⟩ := hall r₀; exact ⟨r, rS, hr⟩

/-- Joint uniform prescribed-curvature equivalence for `(1, 1, 0)` combinatorial Ricci and Calabi
flows in radius coordinates under `∀ f, 0 < KHat f`. -/
theorem cuspFlowsR_prescribed_exp_decay_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    (∃ rStar : F → ℝ, cuspCurvature S θ rStar = KHat ∧
      (∀ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (cuspRicciFlowR S θ KHat) Set.univ r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspRicciFlowR S θ KHat) Set.univ r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ∧
      (∀ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (cuspCalabiFlowR S θ KHat) Set.univ r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspCalabiFlowR S θ KHat) Set.univ r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t))) ↔
      ∀ F' : Finset F, F'.Nonempty →
        ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi := by
  refine ⟨fun ⟨rS, hKr, _, _⟩ ↦ ((isCuspCurvatureAdmissible_iff (S := S) (KHat := KHat)).mp
      (hKr ▸ isCuspCurvatureAdmissible_cuspCurvature S hθ rS)).2, fun hSub ↦ ?_⟩
  have hAdm : IsCuspCurvatureAdmissible S KHat := ⟨hK, hSub⟩
  obtain ⟨rS, hrS, hRic⟩ := (cuspRicciFlowR_prescribed_exp_decay_iff S hθ KHat).mpr hAdm
  obtain ⟨rS', hrS', hCal⟩ := (cuspCalabiFlowR_prescribed_exp_decay_iff S hθ KHat).mpr hAdm
  exact ⟨rS, hrS, hRic, cuspCurvature_injective S hθ (hrS'.trans hrS.symm) ▸ hCal⟩

/-- Joint radius-coordinate equivalence for `(1, 1, 0)` combinatorial Ricci and Calabi flows under
`∀ f, 0 < KHat f`. -/
theorem cuspFlowsR_global_exp_decay_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, 0 < θ e) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    ((∀ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ, ∃ rStar : F → ℝ,
        ODE.IsGlobalForwardODESol (cuspRicciFlowR S θ KHat) Set.univ r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspRicciFlowR S θ KHat) Set.univ r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ∧
      (∀ r₀ : F → ℝ, ∃ r : ℝ → F → ℝ, ∃ rStar : F → ℝ,
        ODE.IsGlobalForwardODESol (cuspCalabiFlowR S θ KHat) Set.univ r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (cuspCalabiFlowR S θ KHat) Set.univ r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t))) ↔
      ∀ F' : Finset F, F'.Nonempty →
        ∑ f ∈ F', KHat f < 2 * (S.incidentEdges F').card * Real.pi := by
  rw [cuspRicciFlowR_global_exp_decay_iff S hθ, cuspCalabiFlowR_global_exp_decay_iff S hθ,
    and_self, isCuspCurvatureAdmissible_iff]; exact and_iff_right hK

end FlowAnalysis

/-! ### 4. Concrete Nontrivial Active and Non-Existence Witnesses on `twoFaceSurface` -/

section Witnesses

private lemma card_incidentEdges_twoFaceSurface {F' : Finset (Fin 2)} (hF' : F'.Nonempty) :
    (twoFaceSurface.incidentEdges F').card = 3 := by
  have heq : twoFaceSurface.incidentEdges F' = Finset.univ := by
    ext e; simp only [CellularSurface.mem_incidentEdges_iff, Finset.mem_univ, iff_true,
      twoFaceSurface_faceLeft, twoFaceSurface_faceRight]
    obtain ⟨f, hf⟩ := hF'; fin_cases f <;> [exact Or.inl hf; exact Or.inr hf]
  rw [heq]; simp

/-- Concrete nontrivial witness on `twoFaceSurface` (`Fin 2 → ℝ`): `KHat = ![π, 2π]` is admissible,
admits a unique `(1, 1, 0)` circle pattern `rStar`, and from `r₀ = 0` both `cuspRicciFlowR` and
`cuspCalabiFlowR` are active at `t = 0` and converge exponentially fast to `rStar`. -/
theorem exists_active_cuspFlowsR_twoFaceSurface :
    let θ : Fin 3 → ℝ := fun _ ↦ 1; let KHat : Fin 2 → ℝ := ![Real.pi, 2 * Real.pi]
    IsCuspCurvatureAdmissible twoFaceSurface KHat ∧
      (∃! rStar : Fin 2 → ℝ, cuspCurvature twoFaceSurface θ rStar = KHat) ∧
      ∃ rStar : Fin 2 → ℝ, cuspCurvature twoFaceSurface θ rStar = KHat ∧
        (∃ rRic : ℝ → Fin 2 → ℝ,
          ODE.IsGlobalForwardODESol (cuspRicciFlowR twoFaceSurface θ KHat) Set.univ 0 rRic ∧
          derivWithin rRic (Set.Ici 0) 0 ≠ 0 ∧ ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖rRic t - rStar‖ ≤ C * Real.exp (-α * t)) ∧
        ∃ rCal : ℝ → Fin 2 → ℝ,
          ODE.IsGlobalForwardODESol (cuspCalabiFlowR twoFaceSurface θ KHat) Set.univ 0 rCal ∧
          derivWithin rCal (Set.Ici 0) 0 ≠ 0 ∧ ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖rCal t - rStar‖ ≤ C * Real.exp (-α * t) := by
  let θ : Fin 3 → ℝ := fun _ ↦ 1; let KHat : Fin 2 → ℝ := ![Real.pi, 2 * Real.pi]
  have hθ : ∀ e : Fin 3, 0 < θ e := fun _ ↦ zero_lt_one
  have hKHat_pos : ∀ f : Fin 2, 0 < KHat f := fun f ↦ by
    fin_cases f <;> [exact Real.pi_pos; exact mul_pos two_pos Real.pi_pos]
  have hAdm : IsCuspCurvatureAdmissible twoFaceSurface KHat := by
    refine ⟨hKHat_pos, fun F' hF' ↦ ?_⟩; rw [card_incidentEdges_twoFaceSurface hF']
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := F') fun f ↦ (hKHat_pos f).le
    have huniv : ∑ f : Fin 2, KHat f = 3 * Real.pi := by simp [Fin.sum_univ_two, KHat]; ring
    push_cast; linarith [Real.pi_pos]
  have hK0_symm : cuspCurvatureU twoFaceSurface θ (uVecOfRadius 0) 0 =
      cuspCurvatureU twoFaceSurface θ (uVecOfRadius 0) 1 := by
    simp only [cuspCurvatureU_apply, twoFaceSurface_faceLeft, twoFaceSurface_faceRight,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, add_zero, zero_add, uVecOfRadius_apply,
      Pi.zero_apply, cuspTriBetaRightU_eq_leftU_swap]
  have hdiff_ne : cuspCurvatureU twoFaceSurface θ (uVecOfRadius 0) - KHat ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp (congrFun h0 0), sub_eq_zero.mp (congrFun h0 1)] at hK0_symm
    simp only [KHat, Matrix.cons_val_zero, Matrix.cons_val_one] at hK0_symm; linarith [Real.pi_pos]
  have hRic0_ne : cuspRicciFlowR twoFaceSurface θ KHat 0 ≠ 0 := fun h0 ↦ by
    obtain ⟨f, hf⟩ := Function.ne_iff.mp hdiff_ne; have hval := congrFun h0 f
    simp only [Pi.sub_apply, Pi.zero_apply, cuspRicciFlowR_apply, Real.exp_zero, mul_one] at hf hval
    exact hf (by linarith)
  have hCal0_ne : cuspCalabiFlowR twoFaceSurface θ KHat 0 ≠ 0 := fun h0 ↦ by
    have hmul_ne : (cuspLaplacianU twoFaceSurface θ (uVecOfRadius 0)).mulVec
        (cuspCurvatureU twoFaceSurface θ (uVecOfRadius 0) - KHat) ≠ 0 := fun hm0 ↦
      hdiff_ne (mulVec_injective_of_dotProduct_mulVec_neg
        (fun _ hv ↦ cuspLaplacianU_negDef twoFaceSurface hθ (uVecOfRadius_mem_negOrthant 0) hv)
        (hm0.trans (Matrix.mulVec_zero _).symm))
    obtain ⟨f, hf⟩ := Function.ne_iff.mp hmul_ne; have hval := congrFun h0 f
    simp only [Pi.zero_apply, cuspCalabiFlowR_apply, Real.exp_zero, mul_one] at hf hval
    exact hf (by linarith)
  obtain ⟨uS, huS, hKuS, uR, huR_sol, huR_u, CR₀, hCR₀, αR, hαR, hdecUR, _⟩ :=
    exists_cuspRicciFlowU_exp_decay twoFaceSurface hθ hAdm (uVecOfRadius_mem_negOrthant 0)
  obtain ⟨rStar, hrStar, rRic, hrRic_sol, _, CR, hCR, αR', hαR', hdecR⟩ :=
    push_u_exp_decay_to_r twoFaceSurface 0 huS hKuS huR_sol huR_u hCR₀ hαR hdecUR
  obtain ⟨uS', huS', hKuS', uC, huC_sol, huC_u, CC₀, hCC₀, αC, hαC, hdecUC, _⟩ :=
    exists_cuspCalabiFlowU_exp_decay twoFaceSurface hθ hAdm (uVecOfRadius_mem_negOrthant 0)
  obtain ⟨rStar', hrStar', rCal, hrCal_sol, _, CC, hCC, αC', hαC', hdecC⟩ :=
    push_u_exp_decay_to_r twoFaceSurface 0 huS' hKuS' huC_sol huC_u hCC₀ hαC hdecUC
  cases cuspCurvature_injective twoFaceSurface hθ (hrStar'.trans hrStar.symm)
  have hderiv0 {v : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {r : ℝ → Fin 2 → ℝ}
      (hr : ODE.IsGlobalForwardODESol v Set.univ 0 r) : derivWithin r (Set.Ici 0) 0 = v 0 :=
    (hr.apply_zero ▸ hr.hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).derivWithin
      (uniqueDiffWithinAt_Ici 0)
  exact ⟨hAdm, (existsUnique_cuspCurvature_eq_iff twoFaceSurface hθ KHat).mpr hAdm,
    rStar, hrStar, ⟨rRic, hrRic_sol, (hderiv0 hrRic_sol) ▸ hRic0_ne, CR, hCR, αR', hαR', hdecR⟩,
    ⟨rCal, hrCal_sol, (hderiv0 hrCal_sol) ▸ hCal0_ne, CC, hCC, αC', hαC', hdecC⟩⟩

/-- Concrete nontrivial non-existence witness on `twoFaceSurface`: `KHat = fun _ ↦ 4π > 0`
violates $\sum_{f \in F} \hat{K}_f < 2 |E(F)| \pi$ (`8π > 6π`), so no `(1, 1, 0)` circle pattern
realizes `KHat` for any `θ > 0`. -/
theorem not_exists_cuspCurvature_twoFaceSurface_four_pi {θ : Fin 3 → ℝ}
    (hθ : ∀ e : Fin 3, 0 < θ e) :
    (∀ f : Fin 2, 0 < (fun _ : Fin 2 ↦ 4 * Real.pi) f) ∧
      ¬ IsCuspCurvatureAdmissible twoFaceSurface (fun _ : Fin 2 ↦ 4 * Real.pi) ∧
      ¬ ∃ r : Fin 2 → ℝ, cuspCurvature twoFaceSurface θ r = fun _ ↦ 4 * Real.pi := by
  have hnot_adm : ¬ IsCuspCurvatureAdmissible twoFaceSurface (fun _ : Fin 2 ↦ 4 * Real.pi) := by
    intro hAdm; have hlt := hAdm.2 Finset.univ Finset.univ_nonempty
    rw [card_incidentEdges_twoFaceSurface Finset.univ_nonempty] at hlt
    simp only [Fin.sum_univ_two] at hlt; push_cast at hlt; linarith [Real.pi_pos]
  refine ⟨fun _ ↦ by positivity, hnot_adm, fun ⟨r, hr⟩ ↦
    hnot_adm (hr ▸ isCuspCurvatureAdmissible_cuspCurvature twoFaceSurface hθ r)⟩

end Witnesses
end
end GeneralizedCirclePattern
end Papers.arxiv_2504_09172
