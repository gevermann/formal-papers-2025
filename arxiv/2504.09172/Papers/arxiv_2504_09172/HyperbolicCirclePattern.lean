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

public import Papers.arxiv_2504_09172.BobenkoSpringborn

/-!
# Type `(1, 1, 1)` Hyperbolic Circle Patterns, Bobenko–Springborn Theorem, and Curvature Flows

Global variational theory, Guo–Luo smooth curvature embedding, Bobenko–Springborn existence and
uniqueness, and combinatorial Ricci and Calabi curvature flows for type `(1, 1, 1)` hyperbolic
circle patterns on cellularly decomposed surfaces.

## Main declarations

- `GeneralizedCirclePattern.hypCurvatureU`, `GeneralizedCirclePattern.hypCurvature`,
  `GeneralizedCirclePattern.hypLaplacianU`, `GeneralizedCirclePattern.hypPotentialU`:
  surface-level `(1, 1, 1)` curvature, discrete Laplacian $\partial K / \partial u$, and potential.
- `GeneralizedCirclePattern.injOn_hypCurvatureU`, `GeneralizedCirclePattern.injOn_hypCurvature`,
  `GeneralizedCirclePattern.isOpen_image_hypCurvature`,
  `GeneralizedCirclePattern.contDiffOn_invFunOn_hypCurvature`: Guo–Luo smooth open embedding of the
  curvature map on `(0, +∞)^F` and `(-∞, 0)^F`.
- `GeneralizedCirclePattern.IsHypCurvatureAdmissible`,
  `GeneralizedCirclePattern.image_hypCurvature_eq`,
  `GeneralizedCirclePattern.existsUnique_hypCurvature_eq_iff`,
  `GeneralizedCirclePattern.existsUnique_hypCurvature_eq_iff_of_pos`: Bobenko–Springborn theorem.
- `GeneralizedCirclePattern.hypRicciEnergyU`, `GeneralizedCirclePattern.hypCalabiEnergyU`,
  `GeneralizedCirclePattern.hypRicciFlowU`, `GeneralizedCirclePattern.hypCalabiFlowU`,
  `GeneralizedCirclePattern.hypRicciFlowR`, `GeneralizedCirclePattern.hypCalabiFlowR`,
  `GeneralizedCirclePattern.hypRicciFlowR_global_exp_decay_iff`,
  `GeneralizedCirclePattern.hypCalabiFlowR_global_exp_decay_iff`,
  `GeneralizedCirclePattern.hypFlowsR_global_exp_decay_iff_of_pos`: combinatorial Ricci and Calabi
  flows and necessary-and-sufficient global existence and exponential convergence equivalences.
- `GeneralizedCirclePattern.existsUnique_hypCurvature_twoFaceSurface_pi`,
  `GeneralizedCirclePattern.exists_active_hypFlowsR_twoFaceSurface`,
  `GeneralizedCirclePattern.not_exists_hypCurvature_twoFaceSurface_two_pi`,
  `GeneralizedCirclePattern.not_exists_hypCurvature_twoFaceSurface_zero`: concrete witnesses.

## Source correspondence

Corresponds to `20250412.tex`, Section 1.1–1.2 (lines 107–215):
- Theorem `\label{Thm: BS}`: `IsHypCurvatureAdmissible`, `image_hypCurvature_eq`,
  `existsUnique_hypCurvature_eq_iff`, `existsUnique_hypCurvature_eq_iff_of_pos`.
- Theorem `\label{Thm: GL}` at `(1, 1, 1)`: `injOn_hypCurvature`, `isOpen_image_hypCurvature`,
  `contDiffOn_invFunOn_hypCurvature`.
- Definition `\label{defn of comb flows}` and equations `\label{Eq: CRF}`, `\label{Eq: CCF}` at
  `(1, 1)`: `hypRicciFlowR_eq_genRadiusFlowFactor`, `hypCalabiFlowR_eq_genRadiusFlowFactor`,
  `hypRicciFlowU_prescribed_exp_decay_iff`, `hypCalabiFlowU_prescribed_exp_decay_iff`,
  `hypRicciFlowR_prescribed_exp_decay_iff`, `hypCalabiFlowR_prescribed_exp_decay_iff`,
  `hypFlowsR_prescribed_exp_decay_iff_of_pos`, `hypRicciFlowR_global_exp_decay_iff`,
  `hypCalabiFlowR_global_exp_decay_iff`, `hypFlowsR_global_exp_decay_iff_of_pos`.

-/

@[expose] public section

namespace Papers.arxiv_2504_09172

namespace GeneralizedCirclePattern

open Filter Set
open scoped Topology

noncomputable section

/-! ### 1. Surface Curvature, Discrete Laplacian, Potential, and Guo–Luo Smooth Embedding -/

section SurfaceCurvature

variable {V E F : Type*} [Fintype E]

/-- Combinatorial curvature $K_f(u) = \sum_{e < f} 2 \beta_{(e, f)}(u)$ of a type `(1, 1, 1)`
hyperbolic circle pattern in conformal coordinates `u : F → ℝ`. -/
def hypCurvatureU [DecidableEq F] (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) : F → ℝ :=
  combCurvatureFromAngles S
    (fun e x ↦ hypTriBetaLeftU (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
    (fun e x ↦ hypTriBetaRightU (θ e) (x (S.faceLeft e)) (x (S.faceRight e))) u
theorem hypCurvatureU_def [DecidableEq F] (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) :
    hypCurvatureU S θ u = combCurvatureFromAngles S
      (fun e x ↦ hypTriBetaLeftU (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
      (fun e x ↦ hypTriBetaRightU (θ e) (x (S.faceLeft e)) (x (S.faceRight e))) u := rfl
@[simp, grind =]
theorem hypCurvatureU_apply [DecidableEq F] (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ)
    (f : F) : hypCurvatureU S θ u f = ∑ e : E, (
      (if S.faceLeft e = f then 2 * hypTriBetaLeftU (θ e) (u (S.faceLeft e)) (u (S.faceRight e))
      else 0) +
      (if S.faceRight e = f then 2 * hypTriBetaRightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e))
      else 0)) := rfl

/-- Combinatorial curvature $K(r) = K^U(u(r))$ in geodesic radius coordinates `r : F → ℝ`. -/
def hypCurvature [DecidableEq F] (S : CellularSurface V E F) (θ : E → ℝ) (r : F → ℝ) : F → ℝ :=
  hypCurvatureU S θ (hypUVecOfRadius r)
theorem hypCurvature_def [DecidableEq F] (S : CellularSurface V E F) (θ : E → ℝ) (r : F → ℝ) :
    hypCurvature S θ r = hypCurvatureU S θ (hypUVecOfRadius r) := rfl
@[simp, grind =]
theorem hypCurvature_apply [DecidableEq F] (S : CellularSurface V E F) (θ : E → ℝ) (r : F → ℝ)
    (f : F) : hypCurvature S θ r f = hypCurvatureU S θ (hypUVecOfRadius r) f := rfl

@[simp, grind =]
theorem hypCurvatureU_eq_hypCurvature [DecidableEq F] (S : CellularSurface V E F) (θ : E → ℝ)
    {u : F → ℝ} (hu : u ∈ negOrthant F) :
    hypCurvature S θ (hypRadiusVecOfU u) = hypCurvatureU S θ u := by
  rw [hypCurvature_def, hypUVecOfRadius_hypRadiusVecOfU hu]

/-- Strict positivity `0 < hypCurvatureU S θ u f` on `negOrthant F`. -/
theorem hypCurvatureU_pos [DecidableEq F] (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {u : F → ℝ} (hu : u ∈ negOrthant F) (f : F) :
    0 < hypCurvatureU S θ u f :=
  combCurvatureFromAngles_pos S
    (fun e ↦ hypTriBetaLeftU_pos (hθ e) (hu (S.faceLeft e)) (u (S.faceRight e)))
    (fun e ↦ hypTriBetaRightU_pos (hθ e) (u (S.faceLeft e)) (hu (S.faceRight e))) f

/-- Strict positivity `0 < hypCurvature S θ r f` on `hypPosOrthant F`. -/
theorem hypCurvature_pos [DecidableEq F] (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {r : F → ℝ} (hr : r ∈ hypPosOrthant F) (f : F) :
    0 < hypCurvature S θ r f :=
  hypCurvatureU_pos S hθ (hypUVecOfRadius_mem_negOrthant hr) f

/-- Necessary Gauss–Bonnet curvature-sum bound on every nonempty `F' : Finset F`:
$\sum_{f \in F'} K_f(u) < \sum_{e \in E(F')} 2 (\pi - \theta_e)$. -/
theorem sum_hypCurvatureU_lt [DecidableEq F] (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {u : F → ℝ} (hu : u ∈ negOrthant F)
    {F' : Finset F} (hF' : F'.Nonempty) :
    ∑ f ∈ F', hypCurvatureU S θ u f < ∑ e ∈ S.incidentEdges F', 2 * (Real.pi - θ e) := by
  classical
  rw [hypCurvatureU_def, sum_combCurvatureFromAngles_eq]
  have hdisj₁ := S.disjoint_interiorEdges_leftBdryEdges F'
  have hdisj₂ := Finset.disjoint_union_left.mpr
    ⟨S.disjoint_interiorEdges_rightBdryEdges F', S.disjoint_leftBdryEdges_rightBdryEdges F'⟩
  let bL (e : E) := hypTriBetaLeftU (θ e) (u (S.faceLeft e)) (u (S.faceRight e))
  let bR (e : E) := hypTriBetaRightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e))
  let term : E → ℝ := fun e ↦ if S.faceLeft e ∈ F' then
    (if S.faceRight e ∈ F' then 2 * (bL e + bR e) else 2 * bL e) else 2 * bR e
  refine lt_of_eq_of_lt ?_
    (Finset.sum_lt_sum_of_nonempty (f := term) (S.incidentEdges_nonempty hF') fun e _ ↦ ?_)
  · rw [← S.interiorEdges_union_bdryEdges F', Finset.sum_union hdisj₂, Finset.sum_union hdisj₁]
    refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun e he ↦ ?_)
      (Finset.sum_congr rfl fun e he ↦ ?_)) (Finset.sum_congr rfl fun e he ↦ ?_)
    · obtain ⟨hL, hR⟩ := (S.mem_interiorEdges_iff F' e).mp he; simp [term, bL, bR, hL, hR]
    · obtain ⟨hL, hR⟩ := (S.mem_leftBdryEdges_iff F' e).mp he; simp [term, bL, hL, hR]
    · obtain ⟨hL, _⟩ := (S.mem_rightBdryEdges_iff F' e).mp he; simp [term, bR, hL]
  · dsimp only [term, bL, bR]; split_ifs <;> linarith [
      (hypTriBetaLeftU_mem_Ioo (hθ e) (hu (S.faceLeft e)) (hu (S.faceRight e))).2,
      (hypTriBetaRightU_mem_Ioo (hθ e) (hu (S.faceLeft e)) (hu (S.faceRight e))).2,
      hypTriBetaLeftU_add_rightU_lt (hθ e) (u (S.faceLeft e)) (u (S.faceRight e))]

/-- Discrete Jacobian / Laplacian matrix $L(u) = \frac{\partial K^U}{\partial u}(u)$ of a type
`(1, 1, 1)` hyperbolic circle pattern. -/
def hypLaplacianU [DecidableEq F] (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) :
    Matrix F F ℝ := Matrix.of fun f g ↦ ∑ e : E, 2 * (
  (if S.faceLeft e = f ∧ S.faceLeft e = g then hypTriDiagU (θ e) (u (S.faceLeft e))
    (u (S.faceRight e)) else 0) + (if S.faceLeft e = f ∧ S.faceRight e = g then
    hypTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0) +
  (if S.faceRight e = f ∧ S.faceLeft e = g then hypTriWeightU (θ e) (u (S.faceLeft e))
    (u (S.faceRight e)) else 0) + (if S.faceRight e = f ∧ S.faceRight e = g then
    hypTriDiagU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0))
theorem hypLaplacianU_def [DecidableEq F] (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) :
    hypLaplacianU S θ u = Matrix.of fun f g ↦ ∑ e : E, 2 * (
      (if S.faceLeft e = f ∧ S.faceLeft e = g then hypTriDiagU (θ e) (u (S.faceLeft e))
        (u (S.faceRight e)) else 0) + (if S.faceLeft e = f ∧ S.faceRight e = g then
        hypTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0) +
      (if S.faceRight e = f ∧ S.faceLeft e = g then hypTriWeightU (θ e) (u (S.faceLeft e))
        (u (S.faceRight e)) else 0) + (if S.faceRight e = f ∧ S.faceRight e = g then
        hypTriDiagU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0)) := rfl
@[simp, grind =]
theorem hypLaplacianU_apply [DecidableEq F] (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ)
    (f g : F) : hypLaplacianU S θ u f g = ∑ e : E, 2 * (
      (if S.faceLeft e = f ∧ S.faceLeft e = g then hypTriDiagU (θ e) (u (S.faceLeft e))
        (u (S.faceRight e)) else 0) + (if S.faceLeft e = f ∧ S.faceRight e = g then
        hypTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0) +
      (if S.faceRight e = f ∧ S.faceLeft e = g then hypTriWeightU (θ e) (u (S.faceLeft e))
        (u (S.faceRight e)) else 0) + (if S.faceRight e = f ∧ S.faceRight e = g then
        hypTriDiagU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0)) := rfl

/-- Symmetry of `hypLaplacianU S θ u`. -/
theorem hypLaplacianU_isSymm [DecidableEq F] (S : CellularSurface V E F)
    (θ : E → ℝ) (u : F → ℝ) : (hypLaplacianU S θ u).IsSymm := by
  ext f g; simp only [Matrix.transpose_apply, hypLaplacianU_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [and_comm (a := S.faceLeft e = g), and_comm (a := S.faceRight e = g)]; ring

private lemma hypLaplacianU_mulVec_apply [Fintype F] [DecidableEq F]
    (S : CellularSurface V E F) (θ : E → ℝ) (u v : F → ℝ) (f : F) :
    (hypLaplacianU S θ u).mulVec v f = ∑ e : E, (
      (if S.faceLeft e = f then 2 * (hypTriDiagU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) *
          v (S.faceLeft e) + hypTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) *
          v (S.faceRight e)) else 0) +
      (if S.faceRight e = f then 2 * (hypTriWeightU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) *
          v (S.faceLeft e) + hypTriDiagU (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) *
          v (S.faceRight e)) else 0)) := by
  simp only [Matrix.mulVec, dotProduct, hypLaplacianU_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hL : S.faceLeft e = f <;> by_cases hR : S.faceRight e = f <;>
    simp [hL, hR, mul_add, add_mul, Finset.sum_add_distrib] <;> ring

private lemma hypLaplacianU_quadForm_eq [Fintype F] [DecidableEq F]
    (S : CellularSurface V E F) (θ : E → ℝ) (u v : F → ℝ) :
    dotProduct v ((hypLaplacianU S θ u).mulVec v) = ∑ e : E, 2 * dotProduct
      ![v (S.faceLeft e), v (S.faceRight e)] ((hypTriJacobianU (θ e) (u (S.faceLeft e))
        (u (S.faceRight e))).mulVec ![v (S.faceLeft e), v (S.faceRight e)]) := by
  rw [dotProduct]; simp_rw [hypLaplacianU_mulVec_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, hypTriJacobianU_zero_zero,
    hypTriJacobianU_zero_one, hypTriJacobianU_one_zero, hypTriJacobianU_one_one]; ring

/-- Strict negative definiteness of `hypLaplacianU S θ u` for $\theta_e \in (0, \pi)$. -/
theorem hypLaplacianU_negDef [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (u : F → ℝ)
    {v : F → ℝ} (hv : v ≠ 0) : dotProduct v ((hypLaplacianU S θ u).mulVec v) < 0 := by
  rw [hypLaplacianU_quadForm_eq]
  obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp hv; obtain ⟨e₀, he₀⟩ := S.face_incident f₀
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · by_cases hw : (![v (S.faceLeft e), v (S.faceRight e)] : Fin 2 → ℝ) = 0
    · simp [hw]
    · linarith [hypTriJacobianU_negDef (hθ e) (u (S.faceLeft e)) (u (S.faceRight e)) hw]
  · have hw₀ : (![v (S.faceLeft e₀), v (S.faceRight e₀)] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦
      he₀.elim (fun hL ↦ hf₀ (hL ▸ congrFun h0 0)) (fun hR ↦ hf₀ (hR ▸ congrFun h0 1))
    linarith [hypTriJacobianU_negDef (hθ e₀) (u (S.faceLeft e₀)) (u (S.faceRight e₀)) hw₀]

/-- The negated discrete Laplacian `-hypLaplacianU S θ u` is symmetric positive definite. -/
theorem posDef_neg_hypLaplacianU [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (u : F → ℝ) :
    (-hypLaplacianU S θ u).PosDef := by
  cases nonempty_fintype F; exact posDef_neg_of_isSymm_negDef (hypLaplacianU_isSymm S θ u)
    fun _ hv ↦ hypLaplacianU_negDef S hθ u hv

private lemma hasFDerivAt_ite_zero_clm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (P : Prop) [Decidable P] {g : E' → ℝ} {L : E' →L[ℝ] ℝ} {x : E'} (hg : HasFDerivAt g L x) :
    HasFDerivAt (fun y ↦ if P then g y else 0) (if P then L else 0) x := by
  by_cases hP : P <;> simp [hP, hg, hasFDerivAt_const]

private lemma contDiff_ite_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (P : Prop) [Decidable P] {g : E' → ℝ} (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun y ↦ if P then g y else 0) := by
  by_cases hP : P <;> simp [hP, hg, contDiff_const]

/-- Fréchet derivative of `hypCurvatureU S θ` at any `u : F → ℝ`. -/
theorem hasFDerivAt_hypCurvatureU [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    (θ : E → ℝ) (u : F → ℝ) :
    HasFDerivAt (hypCurvatureU S θ)
      (LinearMap.toContinuousLinearMap (hypLaplacianU S θ u).mulVecLin) u := by
  let projPair (e : E) : (F → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) (S.faceLeft e)).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) (S.faceRight e))
  have hcoord := fun f : F ↦ (HasFDerivAt.fun_sum (u := Finset.univ) fun e _ ↦
    (hasFDerivAt_ite_zero_clm (S.faceLeft e = f)
      (((hasFDerivAt_hypTriBetaLeftU (θ e) (projPair e u)).comp u
        (projPair e).hasFDerivAt).const_mul 2)).add
    (hasFDerivAt_ite_zero_clm (S.faceRight e = f)
      (((hasFDerivAt_hypTriBetaRightU (θ e) (projPair e u)).comp u
        (projPair e).hasFDerivAt).const_mul 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ hypCurvatureU_apply S θ x f)
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ funext fun f ↦ ?_)
  simp only [ContinuousLinearMap.pi_apply, sum_apply, add_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hypLaplacianU_mulVec_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hL : S.faceLeft e = f <;> by_cases hR : S.faceRight e = f <;>
    simp [hL, hR, projPair, smul_eq_mul] <;> ring

private lemma contDiff_pairProj [Fintype F] (f g : F) :
    ContDiff ℝ ⊤ (fun x : F → ℝ ↦ (x f, x g)) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f).contDiff.prodMk
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) g).contDiff

/-- `hypCurvatureU S θ` is `C^∞` (`ContDiff ℝ ⊤`) on `F → ℝ`. -/
theorem contDiff_hypCurvatureU [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    (θ : E → ℝ) : ContDiff ℝ ⊤ (hypCurvatureU S θ) := by
  refine contDiff_pi.mpr fun f ↦ ?_
  have heq : (fun x : F → ℝ ↦ hypCurvatureU S θ x f) = fun x ↦ ∑ e : E, (
      (if S.faceLeft e = f then 2 * Function.uncurry (hypTriBetaLeftU (θ e))
        (x (S.faceLeft e), x (S.faceRight e)) else 0) +
      (if S.faceRight e = f then 2 * Function.uncurry (hypTriBetaLeftU (θ e))
        (x (S.faceRight e), x (S.faceLeft e)) else 0)) := by
    ext x; simp [hypCurvatureU_apply, hypTriBetaRightU_eq_leftU_swap]
  rw [heq]
  exact ContDiff.sum fun e _ ↦ (contDiff_ite_zero (S.faceLeft e = f) (contDiff_const.mul
    ((contDiff_hypTriBetaLeftU (θ e)).comp (contDiff_pairProj (S.faceLeft e) (S.faceRight e))))).add
    (contDiff_ite_zero (S.faceRight e = f) (contDiff_const.mul
      ((contDiff_hypTriBetaLeftU (θ e)).comp (contDiff_pairProj (S.faceRight e) (S.faceLeft e)))))

/-- `hypCurvature S θ` is `ContDiffOn ℝ ⊤` on `hypPosOrthant F`. -/
theorem contDiffOn_hypCurvature [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    (θ : E → ℝ) : ContDiffOn ℝ ⊤ (hypCurvature S θ) (hypPosOrthant F) :=
  (contDiff_hypCurvatureU S θ).contDiffOn.comp (contDiffOn_hypUVecOfRadius F)
    fun _ hr ↦ hypUVecOfRadius_mem_negOrthant hr

/-- Every entry `u ↦ hypLaplacianU S θ u f g` is `C^∞` on `F → ℝ`. -/
theorem contDiff_hypLaplacianU_apply [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    (θ : E → ℝ) (f g : F) : ContDiff ℝ ⊤ (fun u : F → ℝ ↦ hypLaplacianU S θ u f g) := by
  have heq : (fun u : F → ℝ ↦ hypLaplacianU S θ u f g) = fun u ↦ ∑ e : E, 2 * (
      (if S.faceLeft e = f ∧ S.faceLeft e = g then Function.uncurry (hypTriDiagU (θ e))
        (u (S.faceLeft e), u (S.faceRight e)) else 0) +
      (if S.faceLeft e = f ∧ S.faceRight e = g then Function.uncurry (hypTriWeightU (θ e))
        (u (S.faceLeft e), u (S.faceRight e)) else 0) +
      (if S.faceRight e = f ∧ S.faceLeft e = g then Function.uncurry (hypTriWeightU (θ e))
        (u (S.faceLeft e), u (S.faceRight e)) else 0) +
      (if S.faceRight e = f ∧ S.faceRight e = g then Function.uncurry (hypTriDiagU (θ e))
        (u (S.faceLeft e), u (S.faceRight e)) else 0)) :=
    funext fun u ↦ hypLaplacianU_apply S θ u f g
  rw [heq]; refine ContDiff.sum fun e _ ↦ contDiff_const.mul ?_
  have hw := (contDiff_hypTriWeightU (θ e)).comp (contDiff_pairProj (S.faceLeft e) (S.faceRight e))
  have hd := (contDiff_hypTriDiagU (θ e)).comp (contDiff_pairProj (S.faceLeft e) (S.faceRight e))
  exact (((contDiff_ite_zero (S.faceLeft e = f ∧ S.faceLeft e = g) hd).add
    (contDiff_ite_zero (S.faceLeft e = f ∧ S.faceRight e = g) hw)).add
    (contDiff_ite_zero (S.faceRight e = f ∧ S.faceLeft e = g) hw)).add
    (contDiff_ite_zero (S.faceRight e = f ∧ S.faceRight e = g) hd)

/-- `hypLaplacianU S θ` is continuous on `F → ℝ`. -/
theorem continuous_hypLaplacianU [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    (θ : E → ℝ) : Continuous (hypLaplacianU S θ) := by
  cases nonempty_fintype F
  exact continuous_pi fun f ↦ continuous_pi fun g ↦
    (contDiff_hypLaplacianU_apply S θ f g).continuous

/-- Surface Bobenko–Springborn variational potential
$\mathcal{E}(u) = \sum_{e \in E} 2 \mathcal{E}_{\theta_e}(u_{e_-}, u_{e_+})$. -/
def hypPotentialU (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) : ℝ :=
  surfacePotentialFromEdges S (fun e u₁ u₂ ↦ hypTriPotentialU (θ e) (u₁, u₂)) u
theorem hypPotentialU_def (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) :
    hypPotentialU S θ u =
      surfacePotentialFromEdges S (fun e u₁ u₂ ↦ hypTriPotentialU (θ e) (u₁, u₂)) u := rfl
@[grind =]
theorem hypPotentialU_eq_sum (S : CellularSurface V E F) (θ : E → ℝ) (u : F → ℝ) :
    hypPotentialU S θ u =
      ∑ e : E, 2 * hypTriPotentialU (θ e) (u (S.faceLeft e), u (S.faceRight e)) := by
  rw [hypPotentialU_def, surfacePotentialFromEdges_def]

/-- Fréchet derivative of `hypPotentialU S θ` at `u`: $\mathrm{d}\mathcal{E}(u) = -K^U(u)$. -/
theorem hasFDerivAt_hypPotentialU [Fintype F] [DecidableEq F] (S : CellularSurface V E F)
    (θ : E → ℝ) (u : F → ℝ) :
    HasFDerivAt (hypPotentialU S θ) (covectorCLM (-hypCurvatureU S θ u)) u := by
  rw [funext (hypPotentialU_def S θ), hypCurvatureU_def]
  exact hasFDerivAt_surfacePotentialFromEdges S (fun e u₁ u₂ ↦ hypTriPotentialU (θ e) (u₁, u₂))
    (fun e ↦ hypTriBetaLeftU (θ e)) (fun e ↦ hypTriBetaRightU (θ e)) u
    fun e ↦ hasFDerivAt_hypTriPotentialU (θ e) (u (S.faceLeft e), u (S.faceRight e))

/-- Global strict convexity of `hypPotentialU S θ` on `negOrthant F`. -/
theorem strictConvexOn_hypPotentialU [Finite F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) :
    StrictConvexOn ℝ (negOrthant F) (hypPotentialU S θ) := by
  classical
  cases nonempty_fintype F
  exact strictConvexOn_of_negDef_jacobian (convex_negOrthant F)
    (fun u _ ↦ hasFDerivAt_hypPotentialU S θ u) (fun u _ ↦ hasFDerivAt_hypCurvatureU S θ u)
    (fun u _ _ hv ↦ hypLaplacianU_negDef S hθ u hv)

/-- **Guo–Luo global injectivity** of `hypCurvatureU S θ` on `negOrthant F`. -/
theorem injOn_hypCurvatureU [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) :
    Set.InjOn (hypCurvatureU S θ) (negOrthant F) := by
  cases nonempty_fintype F
  exact injOn_of_negDef_jacobian (convex_negOrthant F) (fun u _ ↦ hasFDerivAt_hypCurvatureU S θ u)
    (fun u _ _ hv ↦ hypLaplacianU_negDef S hθ u hv)

/-- **Guo–Luo global injectivity** of `hypCurvature S θ` on `hypPosOrthant F`. -/
theorem injOn_hypCurvature [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) :
    Set.InjOn (hypCurvature S θ) (hypPosOrthant F) := fun _ hr₁ _ hr₂ heq ↦
  injOn_hypUVecOfRadius F hr₁ hr₂ (injOn_hypCurvatureU S hθ
    (hypUVecOfRadius_mem_negOrthant hr₁) (hypUVecOfRadius_mem_negOrthant hr₂) heq)

/-- Image equality `hypCurvature S θ '' hypPosOrthant F = hypCurvatureU S θ '' negOrthant F`. -/
theorem image_hypCurvature_eq_image_hypCurvatureU [DecidableEq F] (S : CellularSurface V E F)
    (θ : E → ℝ) : hypCurvature S θ '' hypPosOrthant F = hypCurvatureU S θ '' negOrthant F := by
  rw [show hypCurvature S θ = hypCurvatureU S θ ∘ hypUVecOfRadius from rfl, Set.image_comp,
    (bijOn_hypUVecOfRadius F).image_eq]

/-- **Guo–Luo open-image theorem** for `hypCurvatureU S θ` on `negOrthant F`. -/
theorem isOpen_image_hypCurvatureU [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) :
    IsOpen (hypCurvatureU S θ '' negOrthant F) := by
  cases nonempty_fintype F
  exact isOpen_image_of_negDef_jacobian (isOpen_negOrthant F)
    (contDiff_hypCurvatureU S θ).contDiffOn (fun u _ ↦ hasFDerivAt_hypCurvatureU S θ u)
    (fun u _ _ hv ↦ hypLaplacianU_negDef S hθ u hv)

/-- **Guo–Luo smooth inverse theorem** for `hypCurvatureU S θ` on `negOrthant F`. -/
theorem contDiffOn_invFunOn_hypCurvatureU [Fintype F] [DecidableEq F]
    (S : CellularSurface V E F) {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) :
    ContDiffOn ℝ ⊤ (Function.invFunOn (hypCurvatureU S θ) (negOrthant F))
      (hypCurvatureU S θ '' negOrthant F) :=
  contDiffOn_invFunOn_of_negDef_jacobian (isOpen_negOrthant F) (convex_negOrthant F)
    (contDiff_hypCurvatureU S θ).contDiffOn (fun u _ ↦ hasFDerivAt_hypCurvatureU S θ u)
    (fun u _ _ hv ↦ hypLaplacianU_negDef S hθ u hv)

/-- **Guo–Luo open-image theorem** for `hypCurvature S θ` on `hypPosOrthant F`. -/
theorem isOpen_image_hypCurvature [Finite F] [DecidableEq F] (S : CellularSurface V E F)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) :
    IsOpen (hypCurvature S θ '' hypPosOrthant F) := by
  rw [image_hypCurvature_eq_image_hypCurvatureU]; exact isOpen_image_hypCurvatureU S hθ

/-- **Guo–Luo smooth embedding inverse theorem** for `hypCurvature S θ` on `hypPosOrthant F`. -/
theorem contDiffOn_invFunOn_hypCurvature [Fintype F] [DecidableEq F]
    (S : CellularSurface V E F) {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) :
    ContDiffOn ℝ ⊤ (Function.invFunOn (hypCurvature S θ) (hypPosOrthant F))
      (hypCurvature S θ '' hypPosOrthant F) := by
  rw [image_hypCurvature_eq_image_hypCurvatureU]
  refine ((contDiffOn_hypRadiusVecOfU F).comp (contDiffOn_invFunOn_hypCurvatureU S hθ)
    fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ Function.invFunOn_mem ⟨u, hu, rfl⟩).congr fun _ ⟨u, hu, hEq⟩ ↦ ?_
  subst hEq; have hr := hypRadiusVecOfU_mem_hypPosOrthant hu
  rw [Function.comp_apply, injOn_hypCurvatureU S hθ (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu
    (Function.invFunOn_eq ⟨u, hu, rfl⟩), ← hypCurvatureU_eq_hypCurvature S θ hu,
    injOn_hypCurvature S hθ (Function.invFunOn_mem ⟨hypRadiusVecOfU u, hr, rfl⟩) hr
      (Function.invFunOn_eq ⟨hypRadiusVecOfU u, hr, rfl⟩)]

end SurfaceCurvature

/-! ### 2. Admissible Curvature Cone and Bobenko–Springborn Existence & Uniqueness -/

section ExistenceUniqueness

variable {V E F : Type*} [Fintype E] [DecidableEq F]

/-- Bobenko–Springborn admissibility condition on a prescribed curvature vector
$\hat{K} : F \to \mathbb{R}$ for type `(1, 1, 1)` hyperbolic circle patterns: $\hat{K}_f > 0$ for
all $f$ and $\sum_{f \in F'} \hat{K}_f < \sum_{e \in E(F')} 2(\pi - \theta_e)$ for every nonempty
finite subset $F' \subseteq F$. -/
def IsHypCurvatureAdmissible (S : CellularSurface V E F) (θ : E → ℝ) (KHat : F → ℝ) : Prop :=
  (∀ f : F, 0 < KHat f) ∧ ∀ F' : Finset F, F'.Nonempty →
    ∑ f ∈ F', KHat f < ∑ e ∈ S.incidentEdges F', 2 * (Real.pi - θ e)
theorem isHypCurvatureAdmissible_def (S : CellularSurface V E F) (θ : E → ℝ) (KHat : F → ℝ) :
    IsHypCurvatureAdmissible S θ KHat = ((∀ f : F, 0 < KHat f) ∧ ∀ F' : Finset F, F'.Nonempty →
      ∑ f ∈ F', KHat f < ∑ e ∈ S.incidentEdges F', 2 * (Real.pi - θ e)) := rfl
@[simp, grind =]
theorem isHypCurvatureAdmissible_iff {S : CellularSurface V E F} {θ : E → ℝ} {KHat : F → ℝ} :
    IsHypCurvatureAdmissible S θ KHat ↔ (∀ f : F, 0 < KHat f) ∧ ∀ F' : Finset F, F'.Nonempty →
      ∑ f ∈ F', KHat f < ∑ e ∈ S.incidentEdges F', 2 * (Real.pi - θ e) := Iff.rfl

/-- Every `u ∈ negOrthant F` produces an admissible curvature `hypCurvatureU S θ u`. -/
theorem isHypCurvatureAdmissible_hypCurvatureU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {u : F → ℝ} (hu : u ∈ negOrthant F) :
    IsHypCurvatureAdmissible S θ (hypCurvatureU S θ u) :=
  ⟨hypCurvatureU_pos S hθ hu, fun _ hF' ↦ sum_hypCurvatureU_lt S hθ hu hF'⟩

/-- Every `r ∈ hypPosOrthant F` produces an admissible curvature `hypCurvature S θ r`. -/
theorem isHypCurvatureAdmissible_hypCurvature (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {r : F → ℝ} (hr : r ∈ hypPosOrthant F) :
    IsHypCurvatureAdmissible S θ (hypCurvature S θ r) :=
  isHypCurvatureAdmissible_hypCurvatureU S hθ (hypUVecOfRadius_mem_negOrthant hr)

/-- The admissible curvature cone `{KHat | IsHypCurvatureAdmissible S θ KHat}` is convex. -/
theorem convex_setOf_isHypCurvatureAdmissible (S : CellularSurface V E F) (θ : E → ℝ) :
    Convex ℝ {KHat : F → ℝ | IsHypCurvatureAdmissible S θ KHat} := by
  intro x hx y hy a b ha hb hab; refine ⟨fun f ↦ ?_, fun F' hF' ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy.1 f
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 f)) (mul_nonneg hb (hy.1 f).le)
  · set B : ℝ := ∑ e ∈ S.incidentEdges F', 2 * (Real.pi - θ e)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy.2 F' hF'
    · linarith [mul_lt_mul_of_pos_left (hx.2 F' hF') ha_pos,
        mul_le_mul_of_nonneg_left (hy.2 F' hF').le hb,
        show a * B + b * B = B by rw [← add_mul, hab, one_mul]]

section FiniteFace

variable [Finite F]

/-- The admissible curvature cone `{KHat | IsHypCurvatureAdmissible S θ KHat}` is open in
`F → ℝ`. -/
theorem isOpen_setOf_isHypCurvatureAdmissible (S : CellularSurface V E F) (θ : E → ℝ) :
    IsOpen {KHat : F → ℝ | IsHypCurvatureAdmissible S θ KHat} := by
  cases nonempty_fintype F
  have h1 : IsOpen {KHat : F → ℝ | ∀ f : F, 0 < KHat f} := by
    simpa [Set.ofPred_forall] using isOpen_iInter_of_finite fun f ↦
      isOpen_lt continuous_const (continuous_apply f)
  have h2 : IsOpen {KHat : F → ℝ | ∀ F' : Finset F, F'.Nonempty →
      ∑ f ∈ F', KHat f < ∑ e ∈ S.incidentEdges F', 2 * (Real.pi - θ e)} := by
    simpa [Set.ofPred_forall] using isOpen_iInter_of_finite fun F' ↦ isOpen_iInter_of_finite
      fun _ ↦ isOpen_lt (continuous_finsetSum F' fun f _ ↦ continuous_apply f) continuous_const
  exact h1.inter h2

/-- **Bobenko–Springborn curvature image theorem** in conformal coordinates. -/
theorem image_hypCurvatureU_eq (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) :
    hypCurvatureU S θ '' negOrthant F = {KHat : F → ℝ | IsHypCurvatureAdmissible S θ KHat} := by
  classical
  cases nonempty_fintype F
  refine Subset.antisymm (fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ isHypCurvatureAdmissible_hypCurvatureU S hθ hu)
    ((convex_setOf_isHypCurvatureAdmissible S θ).isPreconnected.subset_of_closure_inter_subset
      (isOpen_image_hypCurvatureU S hθ) ?_ ?_)
  · obtain ⟨u₀, hu₀⟩ := nonempty_negOrthant F
    exact ⟨hypCurvatureU S θ u₀, isHypCurvatureAdmissible_hypCurvatureU S hθ hu₀, u₀, hu₀, rfl⟩
  · rintro KHat ⟨hmem_cl, hAdm⟩
    obtain ⟨zSeq, hz_mem, hz_tendsto⟩ := mem_closure_iff_seq_limit.mp hmem_cl
    choose uSeq huSeq hKu_eq using hz_mem
    have hLim : Tendsto (fun m ↦ hypCurvatureU S θ (uSeq m)) atTop (𝓝 KHat) :=
      hz_tendsto.congr fun m ↦ (hKu_eq m).symm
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
    have hK_sub := hLim.comp hφ_mono.tendsto_atTop
    have hyLim_lt_one : ∀ f : F, yLim f < 1 := fun f ↦ by
      rcases lt_or_eq_of_le (hyLim_box f).2 with hlt | heq; · exact hlt
      have hu0 : Tendsto (fun k ↦ uSeq (φ k) f) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.div (heq ▸ hyLim_coord f)
          one_ne_zero)).congr fun k ↦ (hu_inv (φ k) f).symm
      have hKf0 : Tendsto (fun k ↦ hypCurvatureU S θ (uSeq (φ k)) f) atTop (𝓝 0) := by
        simp_rw [hypCurvatureU_apply]
        simpa using tendsto_finsetSum Finset.univ (a := fun _ : E ↦ (0 : ℝ) + 0) fun e _ ↦
          Tendsto.add
            (by by_cases hL : S.faceLeft e = f <;> simp only [hL, ↓reduceIte]
                · simpa using (tendsto_hypTriBetaLeftU_zero_of_left (hθ e) hu0
                    (Eventually.of_forall fun k ↦ huSeq (φ k) f)).const_mul 2
                · exact tendsto_const_nhds)
            (by by_cases hR : S.faceRight e = f <;> simp only [hR, ↓reduceIte]
                · simpa using (tendsto_hypTriBetaRightU_zero_of_right (hθ e) hu0
                    (Eventually.of_forall fun k ↦ huSeq (φ k) f)).const_mul 2
                · exact tendsto_const_nhds)
      linarith [tendsto_nhds_unique ((continuous_apply f).tendsto KHat |>.comp hK_sub) hKf0,
        hAdm.1 f]
    have hu_atBot : ∀ g : F, yLim g = 0 → Tendsto (fun k ↦ uSeq (φ k) g) atTop atBot :=
      fun g hg0 ↦ ((tendsto_const_nhds (x := (1 : ℝ))).add_atBot (tendsto_neg_atTop_atBot.comp
        (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hg0 ▸ hyLim_coord g,
          Eventually.of_forall fun k ↦ hy_pos (φ k) g⟩)))).congr fun k ↦ by
        simp only [Function.comp_apply, hu_inv, one_div, sub_eq_add_neg]
    have hu_nhds : ∀ g : F, 0 < yLim g →
        Tendsto (fun k ↦ uSeq (φ k) g) atTop (𝓝 (1 - 1 / yLim g)) := fun g hg ↦
      (tendsto_const_nhds.sub (tendsto_const_nhds.div (hyLim_coord g) hg.ne')).congr
        fun k ↦ (hu_inv (φ k) g).symm
    have hyLim_pos : ∀ f : F, 0 < yLim f := fun f ↦ by
      rcases lt_or_eq_of_le (hyLim_box f).1 with hpos | hzero; · exact hpos
      let F₁ : Finset F := Finset.univ.filter fun g ↦ yLim g = 0
      have h_in : ∀ {g}, g ∈ F₁ → Tendsto (fun k ↦ uSeq (φ k) g) atTop atBot :=
        fun hg ↦ hu_atBot _ (Finset.mem_filter.mp hg).2
      have h_out : ∀ {g}, g ∉ F₁ → Tendsto (fun k ↦ uSeq (φ k) g) atTop (𝓝 (1 - 1 / yLim g)) :=
        fun hg ↦ hu_nhds _ (lt_of_le_of_ne (hyLim_box _).1 fun h ↦
          hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩))
      have hint := tendsto_finsetSum (S.interiorEdges F₁) (a := fun e ↦ 2 * (Real.pi - θ e))
        fun e he ↦ (tendsto_hypTriBetaU_add_pi_sub_of_atBot (hθ e)
          (h_in ((S.mem_interiorEdges_iff F₁ e).mp he).1)
          (h_in ((S.mem_interiorEdges_iff F₁ e).mp he).2)).const_mul 2
      have hleft := tendsto_finsetSum (S.leftBdryEdges F₁) (a := fun e ↦ 2 * (Real.pi - θ e))
        fun e he ↦ (tendsto_hypTriBetaLeftU_pi_sub_of_atBot (hθ e)
          (h_in ((S.mem_leftBdryEdges_iff F₁ e).mp he).1)
          (h_out ((S.mem_leftBdryEdges_iff F₁ e).mp he).2)).const_mul 2
      have hright := tendsto_finsetSum (S.rightBdryEdges F₁) (a := fun e ↦ 2 * (Real.pi - θ e))
        fun e he ↦ (tendsto_hypTriBetaRightU_pi_sub_of_atBot (hθ e)
          (h_out ((S.mem_rightBdryEdges_iff F₁ e).mp he).1)
          (h_in ((S.mem_rightBdryEdges_iff F₁ e).mp he).2)).const_mul 2
      have hcomb := (hint.add hleft).add hright
      rw [← Finset.sum_union (S.disjoint_interiorEdges_leftBdryEdges F₁),
        ← Finset.sum_union (Finset.disjoint_union_left.mpr
          ⟨S.disjoint_interiorEdges_rightBdryEdges F₁, S.disjoint_leftBdryEdges_rightBdryEdges F₁⟩),
        S.interiorEdges_union_bdryEdges F₁] at hcomb
      have hsum_rhs := hcomb.congr fun k ↦ (sum_combCurvatureFromAngles_eq S
        (fun e x ↦ hypTriBetaLeftU (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
        (fun e x ↦ hypTriBetaRightU (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
        (uSeq (φ k)) F₁).symm
      have hsum_lhs := tendsto_finsetSum F₁ fun g _ ↦
        (continuous_apply g).tendsto KHat |>.comp hK_sub
      linarith [tendsto_nhds_unique hsum_lhs hsum_rhs,
        hAdm.2 F₁ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hzero.symm⟩⟩]
    let uLim : F → ℝ := fun f ↦ 1 - 1 / yLim f
    have huLim_mem : uLim ∈ negOrthant F := fun f ↦ by
      dsimp only [uLim]; linarith [one_lt_one_div (hyLim_pos f) (hyLim_lt_one f)]
    exact ⟨uLim, huLim_mem, tendsto_nhds_unique (((contDiff_hypCurvatureU S θ).continuous
      |>.continuousAt (x := uLim)).tendsto.comp
        (tendsto_pi_nhds.mpr fun f ↦ hu_nhds f (hyLim_pos f))) hK_sub⟩

/-- **Bobenko–Springborn curvature image theorem** in geodesic radius coordinates. -/
theorem image_hypCurvature_eq (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) :
    hypCurvature S θ '' hypPosOrthant F = {KHat : F → ℝ | IsHypCurvatureAdmissible S θ KHat} := by
  rw [image_hypCurvature_eq_image_hypCurvatureU, image_hypCurvatureU_eq S hθ]

/-- **Bobenko–Springborn existence and uniqueness** in conformal coordinates `u ∈ negOrthant F`. -/
theorem existsUnique_hypCurvatureU_eq_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    (∃! u : F → ℝ, u ∈ negOrthant F ∧ hypCurvatureU S θ u = KHat) ↔
      IsHypCurvatureAdmissible S θ KHat := by
  refine ⟨fun ⟨u, ⟨hu, hKu⟩, _⟩ ↦ hKu ▸ isHypCurvatureAdmissible_hypCurvatureU S hθ hu,
    fun hAdm ↦ ?_⟩
  obtain ⟨u, hu, hKu⟩ : KHat ∈ hypCurvatureU S θ '' negOrthant F :=
    (image_hypCurvatureU_eq S hθ).symm ▸ hAdm
  exact ⟨u, ⟨hu, hKu⟩, fun u' ⟨hu', heq⟩ ↦ injOn_hypCurvatureU S hθ hu' hu (heq.trans hKu.symm)⟩

/-- **Bobenko–Springborn existence and uniqueness** of `r ∈ hypPosOrthant F` realizing `KHat`. -/
theorem existsUnique_hypCurvature_eq_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    (∃! r : F → ℝ, r ∈ hypPosOrthant F ∧ hypCurvature S θ r = KHat) ↔
      IsHypCurvatureAdmissible S θ KHat := by
  simp_rw [hypCurvature_def]; rw [existsUnique_hypPosOrthant_iff_negOrthant
    (P := (hypCurvatureU S θ · = KHat)), existsUnique_hypCurvatureU_eq_iff S hθ]

/-- Existence and uniqueness of `u ∈ negOrthant F` for positive `KHat`. -/
theorem existsUnique_hypCurvatureU_eq_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    (∃! u : F → ℝ, u ∈ negOrthant F ∧ hypCurvatureU S θ u = KHat) ↔ ∀ F' : Finset F, F'.Nonempty →
      ∑ f ∈ F', KHat f < ∑ e ∈ S.incidentEdges F', 2 * (Real.pi - θ e) := by
  rw [existsUnique_hypCurvatureU_eq_iff S hθ, isHypCurvatureAdmissible_iff]; exact and_iff_right hK

/-- **Bobenko–Springborn existence and uniqueness** of `r ∈ hypPosOrthant F` for positive `KHat`. -/
theorem existsUnique_hypCurvature_eq_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    (∃! r : F → ℝ, r ∈ hypPosOrthant F ∧ hypCurvature S θ r = KHat) ↔ ∀ F' : Finset F, F'.Nonempty →
      ∑ f ∈ F', KHat f < ∑ e ∈ S.incidentEdges F', 2 * (Real.pi - θ e) := by
  rw [existsUnique_hypCurvature_eq_iff S hθ, isHypCurvatureAdmissible_iff]; exact and_iff_right hK

end FiniteFace

end ExistenceUniqueness

/-! ### 3. Combinatorial Ricci and Calabi Energies, Flows, Trapping, and Exponential Convergence -/

section FlowsAndEnergies

variable {V E F : Type*} [Fintype E]

/-- Modified `(1, 1, 1)` Ricci energy $\mathcal{E}(u) + \sum_{f \in F} \hat{K}_f u_f$. -/
def hypRicciEnergyU [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) : ℝ :=
  ricciEnergy (hypPotentialU S θ) KHat u
theorem hypRicciEnergyU_def [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    hypRicciEnergyU S θ KHat u = ricciEnergy (hypPotentialU S θ) KHat u := rfl
@[grind =]
theorem hypRicciEnergyU_eq [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    hypRicciEnergyU S θ KHat u = hypPotentialU S θ u + ∑ f : F, KHat f * u f := by
  rw [hypRicciEnergyU_def, ricciEnergy_def]

/-- Strict convexity of `hypRicciEnergyU S θ KHat` on `negOrthant F`. -/
theorem strictConvexOn_hypRicciEnergyU [Fintype F] (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    StrictConvexOn ℝ (negOrthant F) (hypRicciEnergyU S θ KHat) :=
  strictConvexOn_ricciEnergy KHat (strictConvexOn_hypPotentialU S hθ)

variable [DecidableEq F]

/-- Combinatorial Calabi energy $\frac{1}{2} \sum_{f \in F} (K_f^U(u) - \hat{K}_f)^2$. -/
def hypCalabiEnergyU [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) : ℝ :=
  calabiEnergy (hypCurvatureU S θ) KHat u
theorem hypCalabiEnergyU_def [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    hypCalabiEnergyU S θ KHat u = calabiEnergy (hypCurvatureU S θ) KHat u := rfl
@[grind =]
theorem hypCalabiEnergyU_eq [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    hypCalabiEnergyU S θ KHat u = (1 / 2 : ℝ) * ∑ f : F, (hypCurvatureU S θ u f - KHat f) ^ 2 :=
  calabiEnergy_def _ _ _

/-- Combinatorial Ricci flow vector field $u_f' = K_f^U(u) - \hat{K}_f$ in conformal coordinates. -/
def hypRicciFlowU (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) : F → ℝ :=
  ricciFlowField (hypCurvatureU S θ) KHat u
theorem hypRicciFlowU_def (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    hypRicciFlowU S θ KHat u = ricciFlowField (hypCurvatureU S θ) KHat u := rfl
@[simp, grind =]
theorem hypRicciFlowU_apply (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) (f : F) :
    hypRicciFlowU S θ KHat u f = hypCurvatureU S θ u f - KHat f := rfl

/-- Combinatorial Calabi flow vector field $u' = -L(u)(K^U(u) - \hat{K})$ in `u`-coordinates. -/
def hypCalabiFlowU [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) : F → ℝ :=
  calabiFlowField (hypLaplacianU S θ) (hypCurvatureU S θ) KHat u
theorem hypCalabiFlowU_def [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    hypCalabiFlowU S θ KHat u = calabiFlowField (hypLaplacianU S θ) (hypCurvatureU S θ) KHat u :=
  rfl
@[simp, grind =]
theorem hypCalabiFlowU_apply [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat u : F → ℝ) (f : F) : hypCalabiFlowU S θ KHat u f =
      -((hypLaplacianU S θ u).mulVec (hypCurvatureU S θ u - KHat) f) := rfl

/-- Combinatorial Ricci flow vector field $r_f' = (K_f(r) - \hat{K}_f) \sinh r_f$ in radius
coordinates. -/
def hypRicciFlowR (S : CellularSurface V E F) (θ : E → ℝ) (KHat r : F → ℝ) : F → ℝ :=
  hypRadiusFlowField (hypRicciFlowU S θ KHat) r
theorem hypRicciFlowR_def (S : CellularSurface V E F) (θ : E → ℝ) (KHat r : F → ℝ) :
    hypRicciFlowR S θ KHat r = hypRadiusFlowField (hypRicciFlowU S θ KHat) r := rfl
@[simp, grind =]
theorem hypRicciFlowR_apply (S : CellularSurface V E F) (θ : E → ℝ) (KHat r : F → ℝ) (f : F) :
    hypRicciFlowR S θ KHat r f = Real.sinh (r f) * (hypCurvature S θ r f - KHat f) := rfl

/-- Match between `hypRicciFlowR` and `(K_f(r) - K̂_f) * genRadiusFlowFactor 1 1 (r_f)`. -/
@[grind =]
theorem hypRicciFlowR_eq_genRadiusFlowFactor (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat r : F → ℝ) (f : F) : hypRicciFlowR S θ KHat r f =
      (hypCurvature S θ r f - KHat f) * genRadiusFlowFactor 1 1 (r f) := by
  rw [hypRicciFlowR_def, hypRadiusFlowField_eq_genRadiusFlowFactor, hypRicciFlowU_apply,
    hypCurvature_apply]

/-- Combinatorial Calabi flow vector field $r_f' = -(L(u(r))(K(r) - \hat{K}))_f \sinh r_f$ in
radius coordinates. -/
def hypCalabiFlowR [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat r : F → ℝ) : F → ℝ :=
  hypRadiusFlowField (hypCalabiFlowU S θ KHat) r
theorem hypCalabiFlowR_def [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ) (KHat r : F → ℝ) :
    hypCalabiFlowR S θ KHat r = hypRadiusFlowField (hypCalabiFlowU S θ KHat) r := rfl
@[simp, grind =]
theorem hypCalabiFlowR_apply [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat r : F → ℝ) (f : F) : hypCalabiFlowR S θ KHat r f =
      -(Real.sinh (r f) * (hypLaplacianU S θ (hypUVecOfRadius r)).mulVec
        (hypCurvature S θ r - KHat) f) := by
  rw [hypCalabiFlowR_def, hypRadiusFlowField_apply, hypCalabiFlowU_apply, hypCurvature_def, mul_neg]

/-- Match between `hypCalabiFlowR` and `-(L(u(r))(K(r) - K̂))_f * genRadiusFlowFactor 1 1 (r_f)`. -/
@[grind =]
theorem hypCalabiFlowR_eq_genRadiusFlowFactor [Fintype F] (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat r : F → ℝ) (f : F) : hypCalabiFlowR S θ KHat r f =
      -((hypLaplacianU S θ (hypUVecOfRadius r)).mulVec (hypCurvature S θ r - KHat) f) *
        genRadiusFlowFactor 1 1 (r f) := by
  rw [hypCalabiFlowR_def, hypRadiusFlowField_eq_genRadiusFlowFactor, hypCalabiFlowU_apply,
    hypCurvature_def]

private lemma exists_upper_barrier_hypCurvatureU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (f : F) {η : ℝ} (hη : 0 < η) :
    ∃ c < 0, ∀ z ∈ negOrthant F, c < z f → hypCurvatureU S θ z f < η := by
  obtain ⟨e₀, _⟩ := S.face_incident f
  have hcard_pos : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e₀⟩)
  let M : ℝ := Finset.univ.sup' ⟨e₀, Finset.mem_univ e₀⟩ fun e ↦ Real.cot (θ e / 2)
  have hcot0 : 0 < Real.cot (θ e₀ / 2) := Real.cot_eq_cos_div_sin _ ▸ div_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ e₀).1, Real.pi_pos], by linarith [(hθ e₀).2]⟩)
    (Real.sin_pos_of_pos_of_lt_pi (half_pos (hθ e₀).1) (by linarith [(hθ e₀).2, Real.pi_pos]))
  have hM_pos : 0 < M := hcot0.trans_le
    (Finset.le_sup' (fun e ↦ Real.cot (θ e / 2)) (Finset.mem_univ e₀))
  let c : ℝ := -η / (4 * (Fintype.card E : ℝ) * M)
  have hc_neg : c < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hη) (by positivity)
  refine ⟨c, hc_neg, fun z hz hzf ↦ ?_⟩
  rw [hypCurvatureU_apply]
  refine (Finset.sum_lt_sum_of_nonempty ⟨e₀, Finset.mem_univ e₀⟩
      (g := fun _ : E ↦ 4 * M * (-c)) fun e _ ↦ ?_).trans_eq ?_
  · have hprod_lt : Real.cot (θ e / 2) * (-z f) < M * (-c) :=
      (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun e' ↦ Real.cot (θ e' / 2))
        (Finset.mem_univ e)) (neg_pos.mpr (hz f)).le).trans_lt
        (mul_lt_mul_of_pos_left (by linarith) hM_pos)
    have hbdd : ∀ f₁ f₂, (if f₁ = f then 2 * hypTriBetaLeftU (θ e) (z f₁) (z f₂) else 0) <
        2 * (M * (-c)) := fun f₁ f₂ ↦ by
      by_cases h : f₁ = f
      · simp only [h, ↓reduceIte]; linarith [hypTriBetaLeftU_le_cot_mul_neg (hθ e) (hz f).le (z f₂)]
      · simp only [h, ↓reduceIte]; exact mul_pos zero_lt_two (mul_pos hM_pos (neg_pos.mpr hc_neg))
    have hR := hbdd (S.faceRight e) (S.faceLeft e)
    rw [← hypTriBetaRightU_eq_leftU_swap] at hR; linarith [hbdd (S.faceLeft e) (S.faceRight e)]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    field_simp [hcard_pos.ne', hM_pos.ne']

end FlowsAndEnergies

section FlowGenericHelpers

variable {F : Type*} [Fintype F]

private def HasUniqueGlobalExpDecay (v : (F → ℝ) → (F → ℝ)) (Ω : Set (F → ℝ))
    (x₀ xStar : F → ℝ) : Prop :=
  ∃ x : ℝ → F → ℝ, ODE.IsGlobalForwardODESol v Ω x₀ x ∧
    (∀ w, ODE.IsGlobalForwardODESol v Ω x₀ w → Set.EqOn w x (Set.Ici 0)) ∧
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ ≤ C * Real.exp (-α * t)

private def HasSomeGlobalExpDecay (v : (F → ℝ) → (F → ℝ)) (Ω : Set (F → ℝ)) (x₀ : F → ℝ) : Prop :=
  ∃ x : ℝ → F → ℝ, ∃ xStar ∈ Ω, ODE.IsGlobalForwardODESol v Ω x₀ x ∧
    (∀ w, ODE.IsGlobalForwardODESol v Ω x₀ w → Set.EqOn w x (Set.Ici 0)) ∧
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ ≤ C * Real.exp (-α * t)

/-- Exact ODE equivalence between radius-coordinate solutions on `hypPosOrthant F` and
conformal-coordinate solutions on `negOrthant F` for `r₀ ∈ hypPosOrthant F`. -/
theorem isGlobalForwardODESol_hypRadiusFlowField_iff
    {w : (F → ℝ) → (F → ℝ)} {r₀ : F → ℝ} (hr₀ : r₀ ∈ hypPosOrthant F) {r : ℝ → F → ℝ} :
    ODE.IsGlobalForwardODESol (hypRadiusFlowField w) (hypPosOrthant F) r₀ r ↔
      (∀ t ∈ Ici 0, r t ∈ hypPosOrthant F) ∧ ODE.IsGlobalForwardODESol w (negOrthant F)
        (hypUVecOfRadius r₀) (fun t ↦ hypUVecOfRadius (r t)) := by
  refine ⟨fun hr ↦ ⟨fun _ ht ↦ hr.mem_domain ht, hypUVecOfRadius_isGlobalForwardODESol hr⟩,
    fun ⟨hr_mem, hu⟩ ↦ ?_⟩
  have hp := isGlobalForwardODESol_hypRadiusVecOfU hu
  rw [hypRadiusVecOfU_hypUVecOfRadius hr₀] at hp
  exact hp.congr fun t ht ↦ (hypRadiusVecOfU_hypUVecOfRadius (hr_mem t ht)).symm

private lemma eq_zero_of_hypRadiusFlow_exp_decay {vU : (F → ℝ) → (F → ℝ)}
    (hv_lip : LocallyLipschitzOn (negOrthant F) vU) {r₀ rStar : F → ℝ}
    (hrStar : rStar ∈ hypPosOrthant F) {r : ℝ → F → ℝ}
    (hr_sol : ODE.IsGlobalForwardODESol (hypRadiusFlowField vU) (hypPosOrthant F) r₀ r)
    {C α : ℝ} (hα : 0 < α) (hdec : ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) :
    vU (hypUVecOfRadius rStar) = 0 :=
  eq_zero_of_isGlobalForwardODESol_map_exp_decay (hypUVecOfRadius_isGlobalForwardODESol hr_sol)
    ((contDiffOn_hypUVecOfRadius F).continuousOn.continuousAt
      ((isOpen_hypPosOrthant F).mem_nhds hrStar)) hα hdec
    (hv_lip.continuousOn.continuousWithinAt (hypUVecOfRadius_mem_negOrthant hrStar))

private lemma push_u_exp_decay_to_hypR {vU : (F → ℝ) → (F → ℝ)} {r₀ uStar : F → ℝ}
    (hr₀ : r₀ ∈ hypPosOrthant F) (huStar : uStar ∈ negOrthant F)
    (hu : HasUniqueGlobalExpDecay vU (negOrthant F) (hypUVecOfRadius r₀) uStar) :
    HasUniqueGlobalExpDecay (hypRadiusFlowField vU) (hypPosOrthant F) r₀
      (hypRadiusVecOfU uStar) := by
  obtain ⟨u, hu_sol, hu_uniq, C, hC, α, hα, hdec⟩ := hu
  obtain ⟨C', hC', hdec_r⟩ := exists_hypRadius_exp_decay_of_uVec_exp_decay
    (hypRadiusVecOfU_mem_hypPosOrthant huStar) hu_sol.continuousOn
    (fun _ ht ↦ hu_sol.mem_domain ht) hC hα (by rwa [hypUVecOfRadius_hypRadiusVecOfU huStar])
  have hp := isGlobalForwardODESol_hypRadiusVecOfU hu_sol
  rw [hypRadiusVecOfU_hypUVecOfRadius hr₀] at hp
  refine ⟨fun t ↦ hypRadiusVecOfU (u t), hp, fun w hw t ht ↦ ?_, C', hC', α, hα, hdec_r⟩
  rw [← hypRadiusVecOfU_hypUVecOfRadius (hw.mem_domain ht), show hypUVecOfRadius (w t) = u t from
    hu_uniq (fun s ↦ hypUVecOfRadius (w s)) (hypUVecOfRadius_isGlobalForwardODESol hw) ht]

end FlowGenericHelpers

section FlowAnalysis

variable {V E F : Type*} [Fintype E] [Fintype F] [DecidableEq F]

/-- Fréchet derivative of `hypRicciEnergyU S θ KHat` at any `u : F → ℝ`. -/
theorem hasFDerivAt_hypRicciEnergyU (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    HasFDerivAt (hypRicciEnergyU S θ KHat) (covectorCLM (KHat - hypCurvatureU S θ u)) u :=
  funext (hypRicciEnergyU_def S θ KHat) ▸ hasFDerivAt_ricciEnergy (hasFDerivAt_hypPotentialU S θ u)

/-- Critical-point characterization: `hypRicciEnergyU S θ KHat` has zero Fréchet derivative at `u`
if and only if `hypCurvatureU S θ u = KHat`. -/
theorem hasFDerivAt_hypRicciEnergyU_zero_iff (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat u : F → ℝ) : HasFDerivAt (hypRicciEnergyU S θ KHat) (0 : (F → ℝ) →L[ℝ] ℝ) u ↔
      hypCurvatureU S θ u = KHat := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ funext (hypRicciEnergyU_def S θ KHat) ▸
    hasFDerivAt_ricciEnergy_eq_zero (hasFDerivAt_hypPotentialU S θ u) heq⟩
  have hcov := h0.unique (hasFDerivAt_hypRicciEnergyU S θ KHat u)
  ext f; have hval := DFunLike.congr_fun hcov.symm (Pi.single f 1)
  simp only [covectorCLM_apply, zero_apply, Pi.sub_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval; linarith

omit [DecidableEq F] in
/-- Critical points of `hypRicciEnergyU S θ KHat` in `negOrthant F` are unique. -/
theorem eq_of_hasFDerivAt_hypRicciEnergyU_zero (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat u₁ u₂ : F → ℝ}
    (hu₁ : u₁ ∈ negOrthant F) (hu₂ : u₂ ∈ negOrthant F)
    (h₁ : HasFDerivAt (hypRicciEnergyU S θ KHat) (0 : (F → ℝ) →L[ℝ] ℝ) u₁)
    (h₂ : HasFDerivAt (hypRicciEnergyU S θ KHat) (0 : (F → ℝ) →L[ℝ] ℝ) u₂) : u₁ = u₂ := by
  classical
  exact injOn_hypCurvatureU S hθ hu₁ hu₂ (((hasFDerivAt_hypRicciEnergyU_zero_iff S θ KHat u₁).mp
    h₁).trans ((hasFDerivAt_hypRicciEnergyU_zero_iff S θ KHat u₂).mp h₂).symm)

/-- Fréchet derivative of `hypCalabiEnergyU S θ KHat` at any `u : F → ℝ`. -/
theorem hasFDerivAt_hypCalabiEnergyU (S : CellularSurface V E F) (θ : E → ℝ) (KHat u : F → ℝ) :
    HasFDerivAt (hypCalabiEnergyU S θ KHat)
      (covectorCLM ((hypLaplacianU S θ u).mulVec (hypCurvatureU S θ u - KHat))) u :=
  funext (hypCalabiEnergyU_def S θ KHat) ▸
    hasFDerivAt_calabiEnergy (hasFDerivAt_hypCurvatureU S θ u) (hypLaplacianU_isSymm S θ u)

private lemma hypLaplacianU_quadForm_nonpos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (u v : F → ℝ) :
    dotProduct v ((hypLaplacianU S θ u).mulVec v) ≤ 0 :=
  (eq_or_ne v 0).elim (fun h0 ↦ by simp [h0]) fun hv ↦ (hypLaplacianU_negDef S hθ u hv).le

/-- Time derivative of `hypRicciEnergyU` along `hypRicciFlowU`. -/
theorem hasDerivAt_hypRicciEnergyU_along_ricciFlow (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ} (hu' : HasDerivAt u (hypRicciFlowU S θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ hypRicciEnergyU S θ KHat (u s))
      (-∑ f : F, (hypCurvatureU S θ (u t) f - KHat f) ^ 2) t := by
  refine ((hasFDerivAt_hypRicciEnergyU S θ KHat (u t)).comp_hasDerivAt t hu').congr_deriv ?_
  simp only [covectorCLM_apply, Pi.sub_apply, hypRicciFlowU_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity of `hypRicciEnergyU` along `hypRicciFlowU`. -/
theorem deriv_hypRicciEnergyU_along_ricciFlow_nonpos (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ} (hu' : HasDerivAt u (hypRicciFlowU S θ KHat (u t)) t) :
    deriv (fun s ↦ hypRicciEnergyU S θ KHat (u s)) t ≤ 0 :=
  (hasDerivAt_hypRicciEnergyU_along_ricciFlow S θ KHat hu').deriv ▸
    neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Time derivative of `hypCalabiEnergyU` along `hypRicciFlowU`. -/
theorem hasDerivAt_hypCalabiEnergyU_along_ricciFlow (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ} (hu' : HasDerivAt u (hypRicciFlowU S θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ hypCalabiEnergyU S θ KHat (u s)) (dotProduct
      (hypCurvatureU S θ (u t) - KHat) ((hypLaplacianU S θ (u t)).mulVec
        (hypCurvatureU S θ (u t) - KHat))) t := by
  refine ((hasFDerivAt_hypCalabiEnergyU S θ KHat (u t)).comp_hasDerivAt t hu').congr_deriv ?_
  rw [covectorCLM_eq_dotProduct, hypRicciFlowU_def, ricciFlowField_def, dotProduct_comm]

/-- Monotonicity of `hypCalabiEnergyU` along `hypRicciFlowU`. -/
theorem deriv_hypCalabiEnergyU_along_ricciFlow_nonpos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu' : HasDerivAt u (hypRicciFlowU S θ KHat (u t)) t) :
    deriv (fun s ↦ hypCalabiEnergyU S θ KHat (u s)) t ≤ 0 :=
  (hasDerivAt_hypCalabiEnergyU_along_ricciFlow S θ KHat hu').deriv ▸
    hypLaplacianU_quadForm_nonpos S hθ (u t) _

/-- Time derivative of `hypCalabiEnergyU` along `hypCalabiFlowU`. -/
theorem hasDerivAt_hypCalabiEnergyU_along_calabiFlow (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ} (hu' : HasDerivAt u (hypCalabiFlowU S θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ hypCalabiEnergyU S θ KHat (u s)) (-∑ f : F,
      ((hypLaplacianU S θ (u t)).mulVec (hypCurvatureU S θ (u t) - KHat) f) ^ 2) t := by
  refine ((hasFDerivAt_hypCalabiEnergyU S θ KHat (u t)).comp_hasDerivAt t hu').congr_deriv ?_
  simp only [covectorCLM_apply, hypCalabiFlowU_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity of `hypCalabiEnergyU` along `hypCalabiFlowU`. -/
theorem deriv_hypCalabiEnergyU_along_calabiFlow_nonpos (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ} (hu' : HasDerivAt u (hypCalabiFlowU S θ KHat (u t)) t) :
    deriv (fun s ↦ hypCalabiEnergyU S θ KHat (u s)) t ≤ 0 :=
  (hasDerivAt_hypCalabiEnergyU_along_calabiFlow S θ KHat hu').deriv ▸
    neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Time derivative of `hypRicciEnergyU` along `hypCalabiFlowU`. -/
theorem hasDerivAt_hypRicciEnergyU_along_calabiFlow (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ} (hu' : HasDerivAt u (hypCalabiFlowU S θ KHat (u t)) t) :
    HasDerivAt (fun s ↦ hypRicciEnergyU S θ KHat (u s)) (dotProduct
      (hypCurvatureU S θ (u t) - KHat) ((hypLaplacianU S θ (u t)).mulVec
        (hypCurvatureU S θ (u t) - KHat))) t := by
  refine ((hasFDerivAt_hypRicciEnergyU S θ KHat (u t)).comp_hasDerivAt t hu').congr_deriv ?_
  simp only [covectorCLM_apply, dotProduct, Pi.sub_apply, hypCalabiFlowU_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity of `hypRicciEnergyU` along `hypCalabiFlowU`. -/
theorem deriv_hypRicciEnergyU_along_calabiFlow_nonpos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) {u : ℝ → F → ℝ} {t : ℝ}
    (hu' : HasDerivAt u (hypCalabiFlowU S θ KHat (u t)) t) :
    deriv (fun s ↦ hypRicciEnergyU S θ KHat (u s)) t ≤ 0 :=
  (hasDerivAt_hypRicciEnergyU_along_calabiFlow S θ KHat hu').deriv ▸
    hypLaplacianU_quadForm_nonpos S hθ (u t) _

private lemma locallyLipschitzOn_hypRicciFlowU (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat : F → ℝ) : LocallyLipschitzOn (negOrthant F) (hypRicciFlowU S θ KHat) :=
  ((((contDiff_hypCurvatureU S θ).sub contDiff_const).contDiffOn).of_le le_top).locallyLipschitzOn
    (convex_negOrthant F)

private lemma locallyLipschitzOn_hypCalabiFlowU (S : CellularSurface V E F) (θ : E → ℝ)
    (KHat : F → ℝ) : LocallyLipschitzOn (negOrthant F) (hypCalabiFlowU S θ KHat) := by
  have hcd : ContDiff ℝ ⊤ (hypCalabiFlowU S θ KHat) := contDiff_pi.mpr fun f ↦ by
    simp_rw [hypCalabiFlowU_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
    exact (ContDiff.sum fun g _ ↦ (contDiff_hypLaplacianU_apply S θ f g).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) g).contDiff.comp
        (contDiff_hypCurvatureU S θ)).sub contDiff_const)).neg
  exact (hcd.contDiffOn.of_le le_top).locallyLipschitzOn (convex_negOrthant F)

private lemma exists_upper_barrier_hypCalabiFlowU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat : F → ℝ} (hK : ∀ g : F, 0 < KHat g)
    {L : ℝ} (hL_neg : L < 0) (f : F) :
    ∃ c < 0, ∀ z ∈ negOrthant F, (∀ g : F, L ≤ z g) → c < z f →
      hypCalabiFlowU S θ KHat z f < 0 := by
  obtain ⟨e₀, he₀⟩ := S.face_incident f
  obtain ⟨c₁, hc₁_neg, hc₁_lt⟩ := exists_upper_barrier_hypCurvatureU S hθ f (half_pos (hK f))
  let Ksum : ℝ := ∑ g' : F, KHat g'
  let B : ℝ := 2 * (1 + Ksum) / KHat f
  have hB_pos : 0 < B := div_pos (mul_pos zero_lt_two
    (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun g' _ ↦ (hK g').le))) (hK f)
  have hsinhL_pos : 0 < Real.sinh (-L) := Real.sinh_pos_iff.mpr (neg_pos.mpr hL_neg)
  let cEdge : E → ℝ := fun e ↦ -Real.arsinh ((1 - Real.cos (θ e)) / (Real.sinh (-L) * B))
  have hcEdge_neg : ∀ e : E, cEdge e < 0 := fun e ↦ neg_lt_zero.mpr (Real.sinh_lt_sinh.mp (by
    rw [Real.sinh_zero, Real.sinh_arsinh]
    have hcos : Real.cos (θ e) < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
      (left_mem_Icc.mpr Real.pi_pos.le) ⟨(hθ e).1.le, (hθ e).2.le⟩ (hθ e).1
    exact div_pos (sub_pos.mpr hcos) (mul_pos hsinhL_pos hB_pos)))
  let c₂ : ℝ := Finset.univ.sup' ⟨e₀, Finset.mem_univ e₀⟩ cEdge
  refine ⟨max c₁ c₂, max_lt hc₁_neg
    ((Finset.sup'_lt_iff ⟨e₀, Finset.mem_univ e₀⟩).mpr fun e _ ↦ hcEdge_neg e),
    fun z hz hz_lo hzf ↦ ?_⟩
  have hdf_neg : hypCurvatureU S θ z f - KHat f < -KHat f / 2 :=
    by linarith [hc₁_lt z hz ((le_max_left _ _).trans_lt hzf)]
  have hterm_neg : ∀ (e : E) (g : F),
      hypTriCoshLenU (θ e) (z f) (z g) * (hypCurvatureU S θ z f - KHat f) -
        (hypCurvatureU S θ z g - KHat g) < 0 := fun e g ↦ by
    have hce_lt : cEdge e < z f :=
      (Finset.le_sup' cEdge (Finset.mem_univ e)).trans_lt ((le_max_right _ _).trans_lt hzf)
    have hs_zf : 0 < Real.sinh (-z f) := Real.sinh_pos_iff.mpr (neg_pos.mpr (hz f))
    have hs_zg : 0 < Real.sinh (-z g) := Real.sinh_pos_iff.mpr (neg_pos.mpr (hz g))
    have hs_lt : Real.sinh (-z f) * (Real.sinh (-L) * B) < 1 - Real.cos (θ e) :=
      (lt_div_iff₀ (mul_pos hsinhL_pos hB_pos)).mp (Real.sinh_arsinh
        ((1 - Real.cos (θ e)) / (Real.sinh (-L) * B)) ▸
          Real.sinh_lt_sinh.mpr (by dsimp only [cEdge] at hce_lt; linarith))
    have hs_le : Real.sinh (-z f) * Real.sinh (-z g) ≤ Real.sinh (-z f) * Real.sinh (-L) :=
      mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr (by linarith [hz_lo g])) hs_zf.le
    have hprod_eq : Real.sinh (-z f) * Real.sinh (-z g) = Real.sinh (z f) * Real.sinh (z g) := by
      rw [Real.sinh_neg, Real.sinh_neg]; ring
    have hprod_lt : B * (Real.sinh (z f) * Real.sinh (z g)) < 1 - Real.cos (θ e) :=
      calc B * (Real.sinh (z f) * Real.sinh (z g))
          = (Real.sinh (-z f) * Real.sinh (-z g)) * B := by rw [hprod_eq, mul_comm]
        _ ≤ (Real.sinh (-z f) * Real.sinh (-L)) * B := mul_le_mul_of_nonneg_right hs_le hB_pos.le
        _ = Real.sinh (-z f) * (Real.sinh (-L) * B) := mul_assoc _ _ _
        _ < 1 - Real.cos (θ e) := hs_lt
    have hcosh_gt : B < hypTriCoshLenU (θ e) (z f) (z g) :=
      ((lt_div_iff₀ (hprod_eq ▸ mul_pos hs_zf hs_zg)).mpr hprod_lt).trans_le
        (hypTriCoshLenU_ge_one_sub_cos_div (hz f) (hz g))
    have h1 := (mul_lt_mul_of_pos_left hdf_neg (hB_pos.trans hcosh_gt)).trans
      (mul_lt_mul_of_neg_right hcosh_gt (by linarith [hK f]))
    have hB_val : B * (-KHat f / 2) = -(1 + Ksum) := by dsimp only [B]; field_simp [(hK f).ne']
    have hKg_le : KHat g ≤ Ksum := Finset.single_le_sum (fun g' _ ↦ (hK g').le) (Finset.mem_univ g)
    linarith [hypCurvatureU_pos S hθ hz g]
  let bSide (e : E) (f₁ f₂ : F) : ℝ := if f₁ = f then 2 * hypTriWeightU (θ e) (z (S.faceLeft e))
    (z (S.faceRight e)) * (hypTriCoshLenU (θ e) (z f) (z f₂) *
      (hypCurvatureU S θ z f - KHat f) - (hypCurvatureU S θ z f₂ - KHat f₂)) else 0
  have hbSide : ∀ e f₁ f₂, bSide e f₁ f₂ ≤ 0 ∧ (f₁ = f → bSide e f₁ f₂ < 0) := fun e f₁ f₂ ↦ by
    dsimp only [bSide]; by_cases h : f₁ = f
    · simp only [h, ↓reduceIte]; have hneg := mul_neg_of_pos_of_neg (mul_pos zero_lt_two
        (hypTriWeightU_pos (hθ e) (hz (S.faceLeft e)) (hz (S.faceRight e)))) (hterm_neg e f₂)
      exact ⟨hneg.le, fun _ ↦ hneg⟩
    · simp [h]
  have hdecomp : hypCalabiFlowU S θ KHat z f = ∑ e : E,
      (bSide e (S.faceLeft e) (S.faceRight e) + bSide e (S.faceRight e) (S.faceLeft e)) := by
    rw [hypCalabiFlowU_apply, hypLaplacianU_mulVec_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hypTriDiagU_eq_neg_cosh_mul_weight (hθ e) (hz (S.faceLeft e)) (hz (S.faceRight e))]
    by_cases hL : S.faceLeft e = f <;> by_cases hR : S.faceRight e = f <;>
      simp only [bSide, hL, hR, ↓reduceIte, Pi.sub_apply]
    · ring
    · ring
    · rw [hypTriCoshLenU_comm (θ e) (z (S.faceLeft e)) (z f)]; ring
    · ring
  rw [hdecomp, ← neg_pos, ← Finset.sum_neg_distrib]
  have hL0 := hbSide e₀ (S.faceLeft e₀) (S.faceRight e₀)
  have hR0 := hbSide e₀ (S.faceRight e₀) (S.faceLeft e₀)
  exact Finset.sum_pos' (fun e _ ↦ by linarith [(hbSide e (S.faceLeft e) (S.faceRight e)).1,
      (hbSide e (S.faceRight e) (S.faceLeft e)).1])
    ⟨e₀, Finset.mem_univ e₀, he₀.elim (fun hL ↦ by linarith [hL0.2 hL, hR0.1])
      (fun hR ↦ by linarith [hL0.1, hR0.2 hR])⟩

private lemma isBounded_sublevel_hypRicciEnergyU (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat uStar : F → ℝ} (huStar : uStar ∈ negOrthant F)
    (hKuStar : hypCurvatureU S θ uStar = KHat) (c : ℝ) :
    Bornology.IsBounded {z ∈ negOrthant F | hypRicciEnergyU S θ KHat z ≤ c} :=
  isBounded_sublevel_of_strictConvexOn (isOpen_negOrthant F)
    (fun z _ ↦ (hasFDerivAt_hypRicciEnergyU S θ KHat z).continuousAt.continuousWithinAt)
    (strictConvexOn_hypRicciEnergyU S hθ KHat) huStar
    ((hasFDerivAt_hypRicciEnergyU_zero_iff S θ KHat uStar).mpr hKuStar) c

/-- Compact trapping inside `negOrthant F` for sublevel sets of `hypRicciEnergyU` combined with
coordinate upper barriers `cBar f < 0`. -/
theorem exists_hypRicci_sublevel_trap (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat uStar u₀ cBar : F → ℝ}
    (huStar : uStar ∈ negOrthant F) (hKuStar : hypCurvatureU S θ uStar = KHat)
    (hu₀ : u₀ ∈ negOrthant F) (hcBar_neg : ∀ f, cBar f < 0) :
    ∃ Ktrap : Set (F → ℝ), IsCompact Ktrap ∧ Ktrap ⊆ negOrthant F ∧
      {z | z ∈ negOrthant F ∧ hypRicciEnergyU S θ KHat z ≤ hypRicciEnergyU S θ KHat u₀ ∧
        ∀ f, z f ≤ max (u₀ f) (cBar f)} ⊆ Ktrap :=
  exists_compact_iccBox_subset_negOrthant
    ((isBounded_sublevel_hypRicciEnergyU S hθ huStar hKuStar
      (hypRicciEnergyU S θ KHat u₀)).subset fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
    (fun f ↦ max_lt (hu₀ f) (hcBar_neg f)) (fun _ hz f ↦ hz.2.2 f)

private lemma exists_hypFlowU_exp_decay_of_barrier (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat uStar u₀ : F → ℝ} (huStar : uStar ∈ negOrthant F)
    (hKuStar : hypCurvatureU S θ uStar = KHat) (hu₀ : u₀ ∈ negOrthant F)
    {v : (F → ℝ) → (F → ℝ)} {diss : (F → ℝ) → ℝ} {JStar : Matrix F F ℝ}
    (hv_lip : LocallyLipschitzOn (negOrthant F) v)
    (hbar : ∀ f, ∃ c < 0, ∀ z ∈ negOrthant F,
      hypRicciEnergyU S θ KHat z ≤ hypRicciEnergyU S θ KHat u₀ → c < z f → v z f < 0)
    (hdiss_eq : ∀ z, (covectorCLM (KHat - hypCurvatureU S θ z)) (v z) = -diss z)
    (hdiss_cont : Continuous diss) (hdiss_nn : ∀ z, 0 ≤ diss z)
    (hdiss_zero : ∀ z, diss z = 0 → hypCurvatureU S θ z = KHat) (hv0 : v uStar = 0)
    (hfderiv : HasFDerivAt v (LinearMap.toContinuousLinearMap JStar.mulVecLin) uStar)
    (hHurw : JStar.IsHurwitzStable) :
    HasUniqueGlobalExpDecay v (negOrthant F) u₀ uStar := by
  choose cBar hcBar_neg hcBar_lt using hbar
  obtain ⟨Ktrap, hKtrap_comp, hKtrap_sub, hA_sub⟩ :=
    exists_hypRicci_sublevel_trap S hθ huStar hKuStar hu₀ hcBar_neg
  obtain ⟨u, hu_sol, _, hu_uniq, C, hC, α, hα, hdec, _⟩ :=
    existsUnique_globalForwardODESol_of_lyapunov_trap (isOpen_negOrthant F) hv_lip hKtrap_comp
      hKtrap_sub (hA_sub ⟨hu₀, le_rfl, fun _ ↦ le_max_left _ _⟩)
      (fun z _ ↦ hasFDerivAt_hypRicciEnergyU S θ KHat z) (fun z _ ↦ hdiss_eq z)
      hdiss_cont.continuousOn (fun z _ ↦ hdiss_nn z)
      (fun z hz hd0 ↦ injOn_hypCurvatureU S hθ (hKtrap_sub hz) huStar
        ((hdiss_zero z hd0).trans hKuStar.symm))
      (fun _ _ x hx hV_le t ht ↦ hA_sub ⟨hx.mem_domain ht, hV_le t ht, fun f ↦
        le_of_local_deriv_neg hx f (le_max_left _ _) (fun s hs hgt ↦ hcBar_lt f (x s)
          (hx.mem_domain hs) (hV_le s hs) ((le_max_right _ _).trans_lt hgt)) t ht⟩)
      hv0 hfderiv hHurw
  exact ⟨u, hu_sol, hu_uniq, C, hC, α, hα, hdec⟩

private lemma exists_hypRicciFlowU_exp_decay (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat : F → ℝ} (hAdm : IsHypCurvatureAdmissible S θ KHat)
    {u₀ : F → ℝ} (hu₀ : u₀ ∈ negOrthant F) :
    ∃ uStar ∈ negOrthant F, hypCurvatureU S θ uStar = KHat ∧
      HasUniqueGlobalExpDecay (hypRicciFlowU S θ KHat) (negOrthant F) u₀ uStar := by
  obtain ⟨uStar, ⟨huStar, hKuStar⟩, _⟩ := (existsUnique_hypCurvatureU_eq_iff S hθ KHat).mpr hAdm
  refine ⟨uStar, huStar, hKuStar, exists_hypFlowU_exp_decay_of_barrier S hθ huStar hKuStar hu₀
    (locallyLipschitzOn_hypRicciFlowU S θ KHat)
    (fun f ↦ let ⟨c, hc, hlt⟩ := exists_upper_barrier_hypCurvatureU S hθ f (hAdm.1 f)
      ⟨c, hc, fun z hz _ hzf ↦ sub_neg.mpr (hlt z hz hzf)⟩)
    (diss := fun z ↦ ∑ f : F, (hypCurvatureU S θ z f - KHat f) ^ 2)
    (fun _ ↦ by simp only [covectorCLM_apply, Pi.sub_apply, hypRicciFlowU_apply,
      ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (continuous_finsetSum _ fun f _ ↦ (((continuous_apply f).comp
      (contDiff_hypCurvatureU S θ).continuous).sub continuous_const).pow 2)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun _ hd0 ↦ funext fun f ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hd0 f (Finset.mem_univ f))))
    (by ext f; rw [hypRicciFlowU_apply, hKuStar, sub_self, Pi.zero_apply])
    (((hasFDerivAt_hypCurvatureU S θ uStar).sub (hasFDerivAt_const KHat uStar)).congr_fderiv
      (sub_zero _))
    (isHurwitzStable_of_dotProduct_mulVec_neg fun _ hv ↦ hypLaplacianU_negDef S hθ uStar hv)⟩

private lemma exists_hypCalabiFlowU_exp_decay (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat : F → ℝ} (hAdm : IsHypCurvatureAdmissible S θ KHat)
    {u₀ : F → ℝ} (hu₀ : u₀ ∈ negOrthant F) :
    ∃ uStar ∈ negOrthant F, hypCurvatureU S θ uStar = KHat ∧
      HasUniqueGlobalExpDecay (hypCalabiFlowU S θ KHat) (negOrthant F) u₀ uStar := by
  obtain ⟨uStar, ⟨huStar, hKuStar⟩, _⟩ := (existsUnique_hypCurvatureU_eq_iff S hθ KHat).mpr hAdm
  obtain ⟨R, hR⟩ := (isBounded_sublevel_hypRicciEnergyU S hθ huStar hKuStar
    (hypRicciEnergyU S θ KHat u₀)).subset_closedBall 0
  have hL_neg : min (-1 : ℝ) (-R) < 0 := (min_le_left (-1) (-R)).trans_lt (by norm_num)
  have hL_sub : ∀ z ∈ negOrthant F,
      hypRicciEnergyU S θ KHat z ≤ hypRicciEnergyU S θ KHat u₀ → ∀ g : F, min (-1) (-R) ≤ z g :=
    fun z hz hVz g ↦ (min_le_right _ _).trans (neg_le_of_abs_le
      ((norm_le_pi_norm z g).trans (by simpa using hR ⟨hz, hVz⟩)))
  have hd_c := (contDiff_hypCurvatureU S θ).continuous.sub (continuous_const (y := KHat))
  refine ⟨uStar, huStar, hKuStar, exists_hypFlowU_exp_decay_of_barrier S hθ huStar hKuStar hu₀
    (locallyLipschitzOn_hypCalabiFlowU S θ KHat)
    (fun f ↦ let ⟨c, hc, hlt⟩ := exists_upper_barrier_hypCalabiFlowU S hθ hAdm.1 hL_neg f
      ⟨c, hc, fun z hz hVz hzf ↦ hlt z hz (hL_sub z hz hVz) hzf⟩)
    (diss := fun z ↦ -dotProduct (hypCurvatureU S θ z - KHat)
      ((hypLaplacianU S θ z).mulVec (hypCurvatureU S θ z - KHat)))
    (fun _ ↦ by simp only [covectorCLM_apply, dotProduct, Pi.sub_apply, hypCalabiFlowU_apply,
      neg_neg]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (continuous_finsetSum _ fun f _ ↦ ((continuous_apply f).comp hd_c).mul
      (continuous_finsetSum _ fun g _ ↦ (contDiff_hypLaplacianU_apply S θ f g).continuous.mul
        ((continuous_apply g).comp hd_c))).neg
    (fun z ↦ neg_nonneg.mpr (hypLaplacianU_quadForm_nonpos S hθ z _))
    (fun z hd0 ↦ sub_eq_zero.mp (by by_contra hne; linarith [hypLaplacianU_negDef S hθ z hne]))
    (by ext f; simp [hypCalabiFlowU_apply, hKuStar])
    (hasFDerivAt_calabiFlowField_at_eq (continuous_hypLaplacianU S θ).continuousAt
      (hasFDerivAt_hypCurvatureU S θ uStar) hKuStar)
    (isHurwitzStable_neg_sq_of_isSymm_negDef (hypLaplacianU_isSymm S θ uStar)
      fun _ hv ↦ hypLaplacianU_negDef S hθ uStar hv)⟩

private lemma hypCurvatureU_eq_of_calabiFlowU_eq_zero {S : CellularSurface V E F} {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat uStar : F → ℝ}
    (hv0 : hypCalabiFlowU S θ KHat uStar = 0) : hypCurvatureU S θ uStar = KHat :=
  sub_eq_zero.mp (mulVec_injective_of_dotProduct_mulVec_neg
    (fun _ hv ↦ hypLaplacianU_negDef S hθ uStar hv)
    ((neg_eq_zero.mp (funext fun f ↦ by simpa using congrFun hv0 f)).trans
      (Matrix.mulVec_zero _).symm))

private lemma hypFlowU_prescribed_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) (vU : (F → ℝ) → (F → ℝ))
    (hex : IsHypCurvatureAdmissible S θ KHat → ∀ u₀ ∈ negOrthant F,
      ∃ uStar ∈ negOrthant F, hypCurvatureU S θ uStar = KHat ∧
        HasUniqueGlobalExpDecay vU (negOrthant F) u₀ uStar) :
    (∃ uStar ∈ negOrthant F, hypCurvatureU S θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F, HasUniqueGlobalExpDecay vU (negOrthant F) u₀ uStar) ↔
      IsHypCurvatureAdmissible S θ KHat := by
  refine ⟨fun ⟨_, huS, hK, _⟩ ↦ hK ▸ isHypCurvatureAdmissible_hypCurvatureU S hθ huS, fun hAdm ↦ ?_⟩
  obtain ⟨uS, ⟨huS, hKuS⟩, hUniq⟩ := (existsUnique_hypCurvatureU_eq_iff S hθ KHat).mpr hAdm
  refine ⟨uS, huS, hKuS, fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨uS', huS', hKuS', hu⟩ := hex hAdm u₀ hu₀
  exact (hUniq uS' ⟨huS', hKuS'⟩) ▸ hu

private lemma hypFlowU_global_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) {vU : (F → ℝ) → (F → ℝ)}
    (hv_lip : LocallyLipschitzOn (negOrthant F) vU)
    (hv0 : ∀ uStar, vU uStar = 0 → hypCurvatureU S θ uStar = KHat)
    (hpresc : (∃ uStar ∈ negOrthant F, hypCurvatureU S θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F, HasUniqueGlobalExpDecay vU (negOrthant F) u₀ uStar) ↔
      IsHypCurvatureAdmissible S θ KHat) :
    (∀ u₀ ∈ negOrthant F, HasSomeGlobalExpDecay vU (negOrthant F) u₀) ↔
      IsHypCurvatureAdmissible S θ KHat := by
  refine ⟨fun hall ↦ ?_, fun hAdm u₀ hu₀ ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ := nonempty_negOrthant F
    obtain ⟨u, uS, huS, hu_sol, _, C, _, α, hα, hdec⟩ := hall u₀ hu₀
    have hK := hv0 uS (eq_zero_of_isGlobalForwardODESol_exp_decay hu_sol hα hdec
      (hv_lip.continuousOn.continuousWithinAt huS))
    exact hK ▸ isHypCurvatureAdmissible_hypCurvatureU S hθ huS
  · obtain ⟨uS, huS, _, hall⟩ := hpresc.mpr hAdm
    obtain ⟨u, hu⟩ := hall u₀ hu₀; exact ⟨u, uS, huS, hu⟩

private lemma hypFlowR_prescribed_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) {vU : (F → ℝ) → (F → ℝ)}
    (hprescU : (∃ uStar ∈ negOrthant F, hypCurvatureU S θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F, HasUniqueGlobalExpDecay vU (negOrthant F) u₀ uStar) ↔
      IsHypCurvatureAdmissible S θ KHat) :
    (∃ rStar ∈ hypPosOrthant F, hypCurvature S θ rStar = KHat ∧
      ∀ r₀ ∈ hypPosOrthant F,
        HasUniqueGlobalExpDecay (hypRadiusFlowField vU) (hypPosOrthant F) r₀ rStar) ↔
      IsHypCurvatureAdmissible S θ KHat := by
  refine ⟨fun ⟨_, hrS, hK, _⟩ ↦ hK ▸ isHypCurvatureAdmissible_hypCurvature S hθ hrS, fun hAdm ↦ ?_⟩
  obtain ⟨uS, huS, hKuS, hallU⟩ := hprescU.mpr hAdm
  exact ⟨hypRadiusVecOfU uS, hypRadiusVecOfU_mem_hypPosOrthant huS,
    by rwa [hypCurvatureU_eq_hypCurvature S θ huS],
    fun r₀ hr₀ ↦ push_u_exp_decay_to_hypR hr₀ huS (hallU _ (hypUVecOfRadius_mem_negOrthant hr₀))⟩

private lemma hypFlowR_global_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) {vU : (F → ℝ) → (F → ℝ)}
    (hv_lip : LocallyLipschitzOn (negOrthant F) vU)
    (hv0 : ∀ uStar, vU uStar = 0 → hypCurvatureU S θ uStar = KHat)
    (hprescR : (∃ rStar ∈ hypPosOrthant F, hypCurvature S θ rStar = KHat ∧
      ∀ r₀ ∈ hypPosOrthant F,
        HasUniqueGlobalExpDecay (hypRadiusFlowField vU) (hypPosOrthant F) r₀ rStar) ↔
      IsHypCurvatureAdmissible S θ KHat) :
    (∀ r₀ ∈ hypPosOrthant F,
      HasSomeGlobalExpDecay (hypRadiusFlowField vU) (hypPosOrthant F) r₀) ↔
      IsHypCurvatureAdmissible S θ KHat := by
  refine ⟨fun hall ↦ ?_, fun hAdm r₀ hr₀ ↦ ?_⟩
  · obtain ⟨r₀, hr₀⟩ := nonempty_hypPosOrthant F
    obtain ⟨r, rStar, hrStar, hr_sol, _, C, _, α, hα, hdec⟩ := hall r₀ hr₀
    have hK : hypCurvature S θ rStar = KHat :=
      hv0 _ (eq_zero_of_hypRadiusFlow_exp_decay hv_lip hrStar hr_sol hα hdec)
    exact hK ▸ isHypCurvatureAdmissible_hypCurvature S hθ hrStar
  · obtain ⟨rS, hrS, _, hall⟩ := hprescR.mpr hAdm
    obtain ⟨r, hr⟩ := hall r₀ hr₀; exact ⟨r, rS, hrS, hr⟩

/-- Uniform prescribed-curvature equivalence for `hypRicciFlowU`. -/
theorem hypRicciFlowU_prescribed_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    (∃ uStar ∈ negOrthant F, hypCurvatureU S θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (hypRicciFlowU S θ KHat) (negOrthant F) u₀ u ∧
        (∀ w, ODE.IsGlobalForwardODESol (hypRicciFlowU S θ KHat) (negOrthant F) u₀ w →
          Set.EqOn w u (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsHypCurvatureAdmissible S θ KHat :=
  hypFlowU_prescribed_exp_decay_iff S hθ KHat _
    fun hAdm _ hu₀ ↦ exists_hypRicciFlowU_exp_decay S hθ hAdm hu₀

/-- Global existence and exponential convergence equivalence for `hypRicciFlowU`. -/
theorem hypRicciFlowU_global_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    (∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ, ∃ uStar ∈ negOrthant F,
      ODE.IsGlobalForwardODESol (hypRicciFlowU S θ KHat) (negOrthant F) u₀ u ∧
      (∀ w, ODE.IsGlobalForwardODESol (hypRicciFlowU S θ KHat) (negOrthant F) u₀ w →
        Set.EqOn w u (Set.Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsHypCurvatureAdmissible S θ KHat :=
  hypFlowU_global_exp_decay_iff S hθ KHat (locallyLipschitzOn_hypRicciFlowU S θ KHat)
    (fun _ hv0 ↦ funext fun f ↦ sub_eq_zero.mp (by simpa using congrFun hv0 f))
    (hypRicciFlowU_prescribed_exp_decay_iff S hθ _)

/-- Uniform prescribed-curvature equivalence for `hypCalabiFlowU`. -/
theorem hypCalabiFlowU_prescribed_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    (∃ uStar ∈ negOrthant F, hypCurvatureU S θ uStar = KHat ∧
      ∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (hypCalabiFlowU S θ KHat) (negOrthant F) u₀ u ∧
        (∀ w, ODE.IsGlobalForwardODESol (hypCalabiFlowU S θ KHat) (negOrthant F) u₀ w →
          Set.EqOn w u (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsHypCurvatureAdmissible S θ KHat :=
  hypFlowU_prescribed_exp_decay_iff S hθ KHat _
    fun hAdm _ hu₀ ↦ exists_hypCalabiFlowU_exp_decay S hθ hAdm hu₀

/-- Global existence and exponential convergence equivalence for `hypCalabiFlowU`. -/
theorem hypCalabiFlowU_global_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    (∀ u₀ ∈ negOrthant F, ∃ u : ℝ → F → ℝ, ∃ uStar ∈ negOrthant F,
      ODE.IsGlobalForwardODESol (hypCalabiFlowU S θ KHat) (negOrthant F) u₀ u ∧
      (∀ w, ODE.IsGlobalForwardODESol (hypCalabiFlowU S θ KHat) (negOrthant F) u₀ w →
        Set.EqOn w u (Set.Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsHypCurvatureAdmissible S θ KHat :=
  hypFlowU_global_exp_decay_iff S hθ KHat (locallyLipschitzOn_hypCalabiFlowU S θ KHat)
    (fun _ ↦ hypCurvatureU_eq_of_calabiFlowU_eq_zero hθ)
    (hypCalabiFlowU_prescribed_exp_decay_iff S hθ _)

/-- Uniform prescribed-curvature equivalence for `hypRicciFlowR` on `hypPosOrthant F`. -/
theorem hypRicciFlowR_prescribed_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    (∃ rStar ∈ hypPosOrthant F, hypCurvature S θ rStar = KHat ∧
      ∀ r₀ ∈ hypPosOrthant F, ∃ r : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (hypRicciFlowR S θ KHat) (hypPosOrthant F) r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (hypRicciFlowR S θ KHat) (hypPosOrthant F) r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsHypCurvatureAdmissible S θ KHat :=
  hypFlowR_prescribed_exp_decay_iff S hθ KHat (hypRicciFlowU_prescribed_exp_decay_iff S hθ KHat)

/-- Global existence and exponential convergence equivalence for `hypRicciFlowR`. -/
theorem hypRicciFlowR_global_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    (∀ r₀ ∈ hypPosOrthant F, ∃ r : ℝ → F → ℝ, ∃ rStar ∈ hypPosOrthant F,
      ODE.IsGlobalForwardODESol (hypRicciFlowR S θ KHat) (hypPosOrthant F) r₀ r ∧
      (∀ w, ODE.IsGlobalForwardODESol (hypRicciFlowR S θ KHat) (hypPosOrthant F) r₀ w →
        Set.EqOn w r (Set.Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsHypCurvatureAdmissible S θ KHat :=
  hypFlowR_global_exp_decay_iff S hθ KHat (locallyLipschitzOn_hypRicciFlowU S θ KHat)
    (fun _ hv0 ↦ funext fun f ↦ sub_eq_zero.mp (by simpa using congrFun hv0 f))
    (hypRicciFlowR_prescribed_exp_decay_iff S hθ _)

/-- Uniform prescribed-curvature equivalence for `hypCalabiFlowR` on `hypPosOrthant F`. -/
theorem hypCalabiFlowR_prescribed_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    (∃ rStar ∈ hypPosOrthant F, hypCurvature S θ rStar = KHat ∧
      ∀ r₀ ∈ hypPosOrthant F, ∃ r : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (hypCalabiFlowR S θ KHat) (hypPosOrthant F) r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (hypCalabiFlowR S θ KHat) (hypPosOrthant F) r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsHypCurvatureAdmissible S θ KHat :=
  hypFlowR_prescribed_exp_decay_iff S hθ KHat (hypCalabiFlowU_prescribed_exp_decay_iff S hθ KHat)

/-- Global existence and exponential convergence equivalence for `hypCalabiFlowR`. -/
theorem hypCalabiFlowR_global_exp_decay_iff (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) (KHat : F → ℝ) :
    (∀ r₀ ∈ hypPosOrthant F, ∃ r : ℝ → F → ℝ, ∃ rStar ∈ hypPosOrthant F,
      ODE.IsGlobalForwardODESol (hypCalabiFlowR S θ KHat) (hypPosOrthant F) r₀ r ∧
      (∀ w, ODE.IsGlobalForwardODESol (hypCalabiFlowR S θ KHat) (hypPosOrthant F) r₀ w →
        Set.EqOn w r (Set.Ici 0)) ∧
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ↔
      IsHypCurvatureAdmissible S θ KHat :=
  hypFlowR_global_exp_decay_iff S hθ KHat (locallyLipschitzOn_hypCalabiFlowU S θ KHat)
    (fun _ ↦ hypCurvatureU_eq_of_calabiFlowU_eq_zero hθ)
    (hypCalabiFlowR_prescribed_exp_decay_iff S hθ _)

/-- Joint uniform prescribed-curvature equivalence for `(1, 1, 1)` combinatorial Ricci and Calabi
flows on `hypPosOrthant F` under `∀ f, 0 < KHat f`. -/
theorem hypFlowsR_prescribed_exp_decay_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    (∃ rStar ∈ hypPosOrthant F, hypCurvature S θ rStar = KHat ∧
      (∀ r₀ ∈ hypPosOrthant F, ∃ r : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (hypRicciFlowR S θ KHat) (hypPosOrthant F) r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (hypRicciFlowR S θ KHat) (hypPosOrthant F) r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ∧
      (∀ r₀ ∈ hypPosOrthant F, ∃ r : ℝ → F → ℝ,
        ODE.IsGlobalForwardODESol (hypCalabiFlowR S θ KHat) (hypPosOrthant F) r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (hypCalabiFlowR S θ KHat) (hypPosOrthant F) r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t))) ↔
      ∀ F' : Finset F, F'.Nonempty →
        ∑ f ∈ F', KHat f < ∑ e ∈ S.incidentEdges F', 2 * (Real.pi - θ e) := by
  refine ⟨fun ⟨rS, hrS, hKr, _, _⟩ ↦ ((isHypCurvatureAdmissible_iff (S := S) (θ := θ)
      (KHat := KHat)).mp (hKr ▸ isHypCurvatureAdmissible_hypCurvature S hθ hrS)).2, fun hSub ↦ ?_⟩
  have hAdm : IsHypCurvatureAdmissible S θ KHat := ⟨hK, hSub⟩
  obtain ⟨rS, hrS, hKrS, hRic⟩ := (hypRicciFlowR_prescribed_exp_decay_iff S hθ KHat).mpr hAdm
  obtain ⟨rS', hrS', hKrS', hCal⟩ := (hypCalabiFlowR_prescribed_exp_decay_iff S hθ KHat).mpr hAdm
  rw [injOn_hypCurvature S hθ hrS' hrS (hKrS'.trans hKrS.symm)] at hCal
  exact ⟨rS, hrS, hKrS, hRic, hCal⟩

/-- Joint radius-coordinate equivalence for `(1, 1, 1)` combinatorial Ricci and Calabi flows on
`hypPosOrthant F` under `∀ f, 0 < KHat f`. -/
theorem hypFlowsR_global_exp_decay_iff_of_pos (S : CellularSurface V E F) {θ : E → ℝ}
    (hθ : ∀ e : E, θ e ∈ Ioo 0 Real.pi) {KHat : F → ℝ} (hK : ∀ f : F, 0 < KHat f) :
    ((∀ r₀ ∈ hypPosOrthant F, ∃ r : ℝ → F → ℝ, ∃ rStar ∈ hypPosOrthant F,
        ODE.IsGlobalForwardODESol (hypRicciFlowR S θ KHat) (hypPosOrthant F) r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (hypRicciFlowR S θ KHat) (hypPosOrthant F) r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t)) ∧
      (∀ r₀ ∈ hypPosOrthant F, ∃ r : ℝ → F → ℝ, ∃ rStar ∈ hypPosOrthant F,
        ODE.IsGlobalForwardODESol (hypCalabiFlowR S θ KHat) (hypPosOrthant F) r₀ r ∧
        (∀ w, ODE.IsGlobalForwardODESol (hypCalabiFlowR S θ KHat) (hypPosOrthant F) r₀ w →
          Set.EqOn w r (Set.Ici 0)) ∧
        ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t))) ↔
      ∀ F' : Finset F, F'.Nonempty →
        ∑ f ∈ F', KHat f < ∑ e ∈ S.incidentEdges F', 2 * (Real.pi - θ e) := by
  rw [hypRicciFlowR_global_exp_decay_iff S hθ, hypCalabiFlowR_global_exp_decay_iff S hθ,
    and_self, isHypCurvatureAdmissible_iff]; exact and_iff_right hK

end FlowAnalysis

/-! ### 4. Concrete Non-Vacuity & Sharpness Witnesses on `twoFaceSurface` -/

section Witnesses

private lemma pi_div_two_mem_Ioo : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi :=
  ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

private lemma incidentEdges_twoFaceSurface_eq_univ {F' : Finset (Fin 2)} (hF' : F'.Nonempty) :
    twoFaceSurface.incidentEdges F' = Finset.univ := by
  ext e; simp only [CellularSurface.mem_incidentEdges_iff, Finset.mem_univ, iff_true,
    twoFaceSurface_faceLeft, twoFaceSurface_faceRight]
  obtain ⟨f, hf⟩ := hF'; fin_cases f <;> [exact Or.inl hf; exact Or.inr hf]

private lemma sum_two_pi_sub_pi_div_two_twoFaceSurface {F' : Finset (Fin 2)} (hF' : F'.Nonempty) :
    ∑ _e ∈ twoFaceSurface.incidentEdges F', 2 * (Real.pi - Real.pi / 2) = 3 * Real.pi := by
  rw [incidentEdges_twoFaceSurface_eq_univ hF', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Concrete Bobenko–Springborn existence and uniqueness witness on `twoFaceSurface`: with
`θ = fun _ ↦ π / 2` and `KHat = fun _ ↦ π`, `KHat` is admissible (`2π < 3π`) and admits a unique
`(1, 1, 1)` hyperbolic circle pattern `r ∈ hypPosOrthant (Fin 2)`. -/
theorem existsUnique_hypCurvature_twoFaceSurface_pi :
    let θ : Fin 3 → ℝ := fun _ ↦ Real.pi / 2; let KHat : Fin 2 → ℝ := fun _ ↦ Real.pi
    IsHypCurvatureAdmissible twoFaceSurface θ KHat ∧
      ∃! r : Fin 2 → ℝ, r ∈ hypPosOrthant (Fin 2) ∧ hypCurvature twoFaceSurface θ r = KHat := by
  let θ : Fin 3 → ℝ := fun _ ↦ Real.pi / 2; let KHat : Fin 2 → ℝ := fun _ ↦ Real.pi
  have hθ : ∀ e : Fin 3, θ e ∈ Ioo 0 Real.pi := fun _ ↦ pi_div_two_mem_Ioo
  have hAdm : IsHypCurvatureAdmissible twoFaceSurface θ KHat :=
    ⟨fun _ ↦ Real.pi_pos, fun F' hF' ↦ by
      rw [sum_two_pi_sub_pi_div_two_twoFaceSurface hF']
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := F') fun _ : Fin 2 ↦ Real.pi_pos.le
      have huniv : ∑ _f : Fin 2, KHat _f = 2 * Real.pi := by simp [KHat]
      linarith [Real.pi_pos]⟩
  exact ⟨hAdm, (existsUnique_hypCurvature_eq_iff twoFaceSurface hθ KHat).mpr hAdm⟩

/-- Concrete active-flow witness on `twoFaceSurface` (`Fin 2 → ℝ`): with `θ = fun _ ↦ π / 2` and
`KHat = ![π / 2, π]`, `KHat` is admissible (`3π / 2 < 3π`), admits a unique `(1, 1, 1)` circle
pattern `rStar ∈ hypPosOrthant (Fin 2)`, and from `r₀ = fun _ ↦ 1` both `hypRicciFlowR` and
`hypCalabiFlowR` are active at `t = 0` and converge exponentially fast to `rStar`. -/
theorem exists_active_hypFlowsR_twoFaceSurface :
    let θ : Fin 3 → ℝ := fun _ ↦ Real.pi / 2; let KHat : Fin 2 → ℝ := ![Real.pi / 2, Real.pi]
    let r₀ : Fin 2 → ℝ := fun _ ↦ 1
    IsHypCurvatureAdmissible twoFaceSurface θ KHat ∧
      (∃! rStar : Fin 2 → ℝ,
        rStar ∈ hypPosOrthant (Fin 2) ∧ hypCurvature twoFaceSurface θ rStar = KHat) ∧
      ∃ rStar ∈ hypPosOrthant (Fin 2), hypCurvature twoFaceSurface θ rStar = KHat ∧
        (∃ rRic : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol (hypRicciFlowR twoFaceSurface θ KHat)
            (hypPosOrthant (Fin 2)) r₀ rRic ∧ derivWithin rRic (Set.Ici 0) 0 ≠ 0 ∧
          ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖rRic t - rStar‖ ≤ C * Real.exp (-α * t)) ∧
        ∃ rCal : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol (hypCalabiFlowR twoFaceSurface θ KHat)
            (hypPosOrthant (Fin 2)) r₀ rCal ∧ derivWithin rCal (Set.Ici 0) 0 ≠ 0 ∧
          ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
            ∀ t ≥ (0 : ℝ), ‖rCal t - rStar‖ ≤ C * Real.exp (-α * t) := by
  let θ : Fin 3 → ℝ := fun _ ↦ Real.pi / 2; let KHat : Fin 2 → ℝ := ![Real.pi / 2, Real.pi]
  let r₀ : Fin 2 → ℝ := fun _ ↦ 1
  have hr₀ : r₀ ∈ hypPosOrthant (Fin 2) := fun _ ↦ zero_lt_one
  have hθ : ∀ e : Fin 3, θ e ∈ Ioo 0 Real.pi := fun _ ↦ pi_div_two_mem_Ioo
  have hKHat_pos : ∀ f : Fin 2, 0 < KHat f := fun f ↦ by
    fin_cases f <;> [exact half_pos Real.pi_pos; exact Real.pi_pos]
  have hAdm : IsHypCurvatureAdmissible twoFaceSurface θ KHat := ⟨hKHat_pos, fun F' hF' ↦ by
    rw [sum_two_pi_sub_pi_div_two_twoFaceSurface hF']
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := F') fun f ↦ (hKHat_pos f).le
    have huniv : ∑ f : Fin 2, KHat f = (3 / 2 : ℝ) * Real.pi := by
      simp [Fin.sum_univ_two, KHat]; ring
    linarith [Real.pi_pos]⟩
  have hK0_symm : hypCurvature twoFaceSurface θ r₀ 0 = hypCurvature twoFaceSurface θ r₀ 1 := by
    simp only [hypCurvature_apply, hypCurvatureU_apply, twoFaceSurface_faceLeft,
      twoFaceSurface_faceRight, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, add_zero,
      zero_add, hypUVecOfRadius_apply, r₀, hypTriBetaRightU_eq_leftU_swap]
  have hK0_ne : hypCurvature twoFaceSurface θ r₀ ≠ KHat := fun h0 ↦ by
    rw [congrFun h0 0, congrFun h0 1] at hK0_symm
    simp only [KHat, Matrix.cons_val_zero, Matrix.cons_val_one] at hK0_symm; linarith [Real.pi_pos]
  have hsinh1_ne : ∀ {w : Fin 2 → ℝ}, (fun f ↦ Real.sinh (r₀ f) * w f) = 0 → w = 0 := fun h0 ↦
    funext fun f ↦ (mul_eq_zero.mp (congrFun h0 f)).resolve_left
      (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  have hRic0_ne : hypRicciFlowR twoFaceSurface θ KHat r₀ ≠ 0 := fun h0 ↦
    hK0_ne (funext fun f ↦ sub_eq_zero.mp (congrFun (hsinh1_ne h0) f))
  have hCal0_ne : hypCalabiFlowR twoFaceSurface θ KHat r₀ ≠ 0 := fun h0 ↦
    hK0_ne (hypCurvatureU_eq_of_calabiFlowU_eq_zero hθ (hsinh1_ne h0))
  obtain ⟨rStar, hrStar_mem, hrStar, hRic, hCal⟩ :=
    (hypFlowsR_prescribed_exp_decay_iff_of_pos twoFaceSurface hθ hKHat_pos).mpr hAdm.2
  obtain ⟨rRic, hrRic_sol, _, hdecR⟩ := hRic r₀ hr₀
  obtain ⟨rCal, hrCal_sol, _, hdecC⟩ := hCal r₀ hr₀
  have hderiv0 : ∀ {v : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {r : ℝ → Fin 2 → ℝ},
      ODE.IsGlobalForwardODESol v (hypPosOrthant (Fin 2)) r₀ r →
        derivWithin r (Set.Ici 0) 0 = v r₀ := fun hr ↦ by
    have hd := hr.hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    rw [hr.apply_zero] at hd; exact hd.derivWithin (uniqueDiffWithinAt_Ici 0)
  exact ⟨hAdm, (existsUnique_hypCurvature_eq_iff twoFaceSurface hθ KHat).mpr hAdm,
    rStar, hrStar_mem, hrStar,
    ⟨rRic, hrRic_sol, (hderiv0 hrRic_sol) ▸ hRic0_ne, hdecR⟩,
    ⟨rCal, hrCal_sol, (hderiv0 hrCal_sol) ▸ hCal0_ne, hdecC⟩⟩

/-- Concrete non-existence witness on `twoFaceSurface`: with `θ = fun _ ↦ π / 2` and
`KHat = fun _ ↦ 2π`, $\sum_{f \in F} \hat{K}_f = 4\pi > 3\pi$, so no pattern exists. -/
theorem not_exists_hypCurvature_twoFaceSurface_two_pi :
    let θ : Fin 3 → ℝ := fun _ ↦ Real.pi / 2; let KHat : Fin 2 → ℝ := fun _ ↦ 2 * Real.pi
    (∀ f : Fin 2, 0 < KHat f) ∧ ¬ IsHypCurvatureAdmissible twoFaceSurface θ KHat ∧
      ¬ ∃ r ∈ hypPosOrthant (Fin 2), hypCurvature twoFaceSurface θ r = KHat := by
  intro θ KHat
  have hnot_adm : ¬ IsHypCurvatureAdmissible twoFaceSurface θ KHat := fun hAdm ↦ by
    have hlt := hAdm.2 Finset.univ Finset.univ_nonempty
    rw [sum_two_pi_sub_pi_div_two_twoFaceSurface Finset.univ_nonempty] at hlt
    simp only [Fin.sum_univ_two, KHat] at hlt; linarith [Real.pi_pos]
  exact ⟨fun _ ↦ by positivity, hnot_adm, fun ⟨r, hr, hKr⟩ ↦ hnot_adm
    (hKr ▸ isHypCurvatureAdmissible_hypCurvature twoFaceSurface (fun _ ↦ pi_div_two_mem_Ioo) hr)⟩

/-- Concrete sharpness witness for positivity on `twoFaceSurface`: with `θ = fun _ ↦ π / 2`,
`KHat = 0` satisfies every nonempty subset upper bound $\sum_{f \in F'} 0 < 3\pi$, yet is not
admissible and admits no `(1, 1, 1)` hyperbolic circle pattern in `hypPosOrthant (Fin 2)`. -/
theorem not_exists_hypCurvature_twoFaceSurface_zero :
    let θ : Fin 3 → ℝ := fun _ ↦ Real.pi / 2
    (∀ F' : Finset (Fin 2), F'.Nonempty →
        ∑ f ∈ F', (0 : Fin 2 → ℝ) f < ∑ e ∈ twoFaceSurface.incidentEdges F', 2 * (Real.pi - θ e)) ∧
      ¬ IsHypCurvatureAdmissible twoFaceSurface θ 0 ∧
      ¬ ∃ r ∈ hypPosOrthant (Fin 2), hypCurvature twoFaceSurface θ r = 0 := by
  intro θ
  have hnot_adm : ¬ IsHypCurvatureAdmissible twoFaceSurface θ 0 := fun h ↦
    (lt_irrefl (0 : ℝ)) (h.1 0)
  refine ⟨fun F' hF' ↦ ?_, hnot_adm, fun ⟨r, hr, hKr⟩ ↦ hnot_adm
    (hKr ▸ isHypCurvatureAdmissible_hypCurvature twoFaceSurface (fun _ ↦ pi_div_two_mem_Ioo) hr)⟩
  rw [sum_two_pi_sub_pi_div_two_twoFaceSurface hF']; simp [Real.pi_pos]

end Witnesses

end

end GeneralizedCirclePattern

end Papers.arxiv_2504_09172
