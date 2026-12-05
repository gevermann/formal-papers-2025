module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import Papers.arxiv_2507_21227.Basic
public import Papers.arxiv_2507_21227.CosmologyEMT
public import Papers.arxiv_2507_21227.FLRWMetricGeometry

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Conformal Rod Metric, Harmonic Coordinates, Curvature-PDE Bridge, and Force Balance

Formalizes the conformal rod spacetime geometry of Simão Correia, José Natário, and Jorge Drumond
Silva, *"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`, using standard Lean
axioms: 2D Minkowski metric `minkowskiMetric2`, conformal rod metric `conformalRodMetric`
(`e^{-2u}(-dτ² + dλ²)`), moving frame `E₀, E₁`, Levi-Civita connection (`∇_{E₀} E₀ = -u' e^u E₁`),
Cartan 1-forms `ω⁰₁ = ω¹₀ = -u' dτ - u̇ dλ`, harmonicity `□_g τ = □_g λ = 0` (`div_g T_EM = 0`),
Gauss curvature `K = e^{2u}(-ü + u'')` equivalent to `-ü + u'' = K e^{-2u}`, and Section 5
tethered-galaxy boundary force balance `±F = m A ↔ u' = ∓(μ₀/m) sinh u`.

## Source correspondence & errata

- `Expanding_rod.tex`: Section 2 (lines 192–198, `\eqref{proper}`), Section 3 (lines 204–211),
  Section 5 (lines 650–664), Appendix A (lines 819–849, `\eqref{Gausscurvature}`).
- Errata: None (Appendix A line 821 omits `-` on `(ω⁰)²` typographically; lines 826–849 compute
  with Lorentzian signature `ds² = -(ω⁰)² + (ω¹)²`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Bundle CovariantDerivative Filter Function LinearMap.BilinForm Manifold
open Set TauCeti.Manifold Topology VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Conformal Rod Metric, Moving Frame, and Coordinate Partials -/

/-- Continuous 2D Minkowski bilinear form `-u₀ v₀ + u₁ v₁` on `EuclideanSpace ℝ (Fin 2)`. -/
def minkowskiBilin2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  diagBilin2CLM 1
theorem minkowskiBilin2CLM_def : minkowskiBilin2CLM =
    -(EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.proj 0) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.proj 1) := by
  rw [minkowskiBilin2CLM, diagBilin2CLM_def, projE2_def, projE2_def, one_smul]
@[simp] theorem minkowskiBilin2CLM_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    minkowskiBilin2CLM u v = -(u 0 * v 0) + u 1 * v 1 := by
  rw [minkowskiBilin2CLM, diagBilin2CLM_apply, one_mul]
theorem minkowskiBilin2CLM_isSymm : minkowskiBilin2CLM.toBilinForm.IsSymm :=
  diagBilin2CLM_isSymm 1
theorem minkowskiBilin2CLM_nondegenerate : minkowskiBilin2CLM.toBilinForm.Nondegenerate :=
  diagBilin2CLM_nondegenerate one_ne_zero

/-- Global smooth 2D Minkowski metric `g₀ = -dτ² + dλ²` on `EuclideanSpace ℝ (Fin 2)`. -/
def minkowskiMetric2 : ContMDiffNondegenerateMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) :=
  constNondegenerateMetric minkowskiBilin2CLM minkowskiBilin2CLM_isSymm
    minkowskiBilin2CLM_nondegenerate
theorem minkowskiMetric2_def : minkowskiMetric2 =
    constNondegenerateMetric minkowskiBilin2CLM minkowskiBilin2CLM_isSymm
      minkowskiBilin2CLM_nondegenerate := by rfl
@[simp] theorem minkowskiMetric2_apply (x u v : EuclideanSpace ℝ (Fin 2)) :
    minkowskiMetric2 x u v = -(u 0 * v 0) + u 1 * v 1 := minkowskiBilin2CLM_apply u v

/-- Conformal rod metric `\eqref{proper}`: `g = e^{-2u} (-dτ² + dλ²)`. -/
def conformalRodMetric (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) :=
  minkowskiMetric2.conformalScale (fun x ↦ Real.exp (-u x))
    (hu.neg.exp.contMDiff) (fun _ ↦ Real.exp_pos _)
theorem conformalRodMetric_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u) :
    conformalRodMetric u hu = minkowskiMetric2.conformalScale (fun x ↦ Real.exp (-u x))
      (hu.neg.exp.contMDiff) (fun _ ↦ Real.exp_pos _) := by rfl
@[simp] theorem conformalRodMetric_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u)
    (x v w : EuclideanSpace ℝ (Fin 2)) :
    conformalRodMetric u hu x v w = Real.exp (-2 * u x) * (-(v 0 * w 0) + v 1 * w 1) := by
  let v' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := v
  let w' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := w
  change (minkowskiMetric2.conformalScale (fun y ↦ Real.exp (-u y))
      hu.neg.exp.contMDiff (fun _ ↦ Real.exp_pos _)) x v' w' = _
  rw [ContMDiffNondegenerateMetric.conformalScale_apply]
  change Real.exp (-u x) ^ 2 * minkowskiMetric2 x v w = _
  rw [minkowskiMetric2_apply, sq, ← Real.exp_add]; congr 2; ring

private def conformalRodFrameVec (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (u x) • EuclideanSpace.single i 1

/-- Orthonormal moving frame `E₀ = e^u ∂_τ`, `E₁ = e^u ∂_λ` for `conformalRodMetric`. -/
def conformalRodFrame (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  conformalRodFrameVec u i x
theorem conformalRodFrame_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : conformalRodFrame u i x =
      Real.exp (u x) • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2)) := by rfl
theorem contMDiff_conformalRodFrame {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ ∞ u)
    (i : Fin 2) : CMDiff ∞ (T% (conformalRodFrame u i)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 (hu.exp.smul contDiff_const)

private lemma exp_rod_cancel (t : ℝ) : Real.exp (-(2 * t)) * (Real.exp t * Real.exp t) = 1 := by
  rw [← Real.exp_add, ← Real.exp_add, show -(2 * t) + (t + t) = 0 by ring, Real.exp_zero]

/-- Pseudo-orthonormality `g(E_i, E_j) = diag(-1, 1)` of `conformalRodFrame`. -/
theorem conformalRodMetric_frame (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    conformalRodMetric u hu x (conformalRodFrame u i x) (conformalRodFrame u j x) =
      if i = j then lorentzSign2 i else 0 := by
  change conformalRodMetric u hu x (conformalRodFrameVec u i x) (conformalRodFrameVec u j x) = _
  rw [conformalRodMetric_apply]
  fin_cases i <;> fin_cases j <;> simp [conformalRodFrameVec, neg_mul, exp_rod_cancel]

theorem linearIndependent_conformalRodFrame (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ conformalRodFrame u i x) :=
  linearIndependent_frame2 (conformalRodMetric u hu) (conformalRodFrame u)
    (conformalRodMetric_frame u hu) x

/-- Pointwise basis formed by `conformalRodFrame`. -/
def conformalRodBasis (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_conformalRodFrame u hu x)
    (by simp [TauCeti.finrank_tangentSpace])
@[simp] theorem conformalRodBasis_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    conformalRodBasis u hu x i = conformalRodFrame u i x := by simp [conformalRodBasis]

/-- `conformalRodFrame` forms a global smooth moving frame on `ℝ²`. -/
theorem isLocalFrameOn_conformalRodFrame {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ ∞ u) :
    IsLocalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2
      (conformalRodFrame u) Set.univ :=
  isLocalFrameOn_of_basis2 (linearIndependent_conformalRodFrame u hu)
    (conformalRodBasis u hu) (conformalRodBasis_apply u hu) (contMDiff_conformalRodFrame hu)

private lemma conformalRod_vec_decomp (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    let v' := NormedSpace.fromTangentSpace x v
    v = (Real.exp (-u x) * v' 0) • conformalRodFrame u 0 x +
      (Real.exp (-u x) * v' 1) • conformalRodFrame u 1 x := by
  intro v'; apply (NormedSpace.fromTangentSpace x).injective; ext i
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change v' i = (Real.exp (-u x) * v' 0) * conformalRodFrameVec u 0 x i +
    (Real.exp (-u x) * v' 1) * conformalRodFrameVec u 1 x i
  fin_cases i <;> simp [conformalRodFrameVec, mul_assoc,
    mul_left_comm (Real.exp (-u x)) _ (Real.exp (u x)), ← Real.exp_add]

private lemma coeff_isLocalFrameOn_conformalRodFrame {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) (l : Fin 2) :
    (isLocalFrameOn_conformalRodFrame hu).coeff l x v =
      Real.exp (-u x) * NormedSpace.fromTangentSpace x v l := by
  rw [coeff_frame2 (isLocalFrameOn_conformalRodFrame hu) (conformalRod_vec_decomp u x v) l]
  fin_cases l <;> rfl

/-- Coordinate time partial derivative `∂_τ u = Du(e₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def coordPartialTau (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single 0 1)
theorem coordPartialTau_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartialTau u x = fderiv ℝ u x (EuclideanSpace.single 0 1) := by rfl

/-- Coordinate spatial partial derivative `∂_λ u = Du(e₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def coordPartialLambda (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single 1 1)
theorem coordPartialLambda_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartialLambda u x = fderiv ℝ u x (EuclideanSpace.single 1 1) := by rfl

/-- Second coordinate time partial `∂_τ² u` on `EuclideanSpace ℝ (Fin 2)`. -/
def coordPartialTauSq (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  coordPartialTau (coordPartialTau u) x
theorem coordPartialTauSq_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartialTauSq u x = coordPartialTau (coordPartialTau u) x := by rfl

/-- Second coordinate spatial partial `∂_λ² u` on `EuclideanSpace ℝ (Fin 2)`. -/
def coordPartialLambdaSq (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  coordPartialLambda (coordPartialLambda u) x
theorem coordPartialLambdaSq_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartialLambdaSq u x = coordPartialLambda (coordPartialLambda u) x := by rfl

/-- Canonical embedding `(τ, λ) ↦ τ e₀ + λ e₁` from `ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)`. -/
def toE2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1
theorem toE2_def (p : ℝ × ℝ) :
    toE2 p = p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1 := by rfl

@[simp] theorem toE2_zero_coord (p : ℝ × ℝ) : toE2 p 0 = p.1 := by simp [toE2_def]
@[simp] theorem toE2_one_coord (p : ℝ × ℝ) : toE2 p 1 = p.2 := by simp [toE2_def]
@[simp] theorem toE2_coords (x : EuclideanSpace ℝ (Fin 2)) : toE2 (x 0, x 1) = x := by
  ext i; fin_cases i <;> simp

/-- Compatibility of `coordPartialTau` with `partialTauOn` from `Defs.lean`. -/
theorem partialTauOn_comp_toE2 {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : Differentiable ℝ u) {p : ℝ × ℝ} (hp : p.1 ∈ J) :
    partialTauOn J (u ∘ toE2) p = coordPartialTau u (toE2 p) := by
  have hcurve : HasDerivAt (fun τ : ℝ ↦ toE2 (τ, p.2)) (EuclideanSpace.single 0 1) p.1 := by
    simpa [toE2_def] using ((hasDerivAt_id p.1).smul_const (EuclideanSpace.single (0 : Fin 2)
      (1 : ℝ))).add_const (p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  rw [partialTauOn_def, coordPartialTau_def]
  exact ((hu (toE2 p)).hasFDerivAt.comp_hasDerivAt p.1 hcurve).hasDerivWithinAt.derivWithin
    (hJ p.1 hp)

/-- Compatibility of `coordPartialLambda` with `partialLambda` from `Defs.lean`. -/
theorem partialLambda_comp_toE2 {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : Differentiable ℝ u)
    {p : ℝ × ℝ} (hp : p.2 ∈ rodInterval) :
    partialLambda (u ∘ toE2) p = coordPartialLambda u (toE2 p) := by
  have hcurve : HasDerivAt (fun y : ℝ ↦ toE2 (p.1, y)) (EuclideanSpace.single 1 1) p.2 := by
    simpa [toE2_def] using ((hasDerivAt_id p.2).smul_const (EuclideanSpace.single (1 : Fin 2)
      (1 : ℝ))).const_add (p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  rw [partialLambda_def, coordPartialLambda_def]
  exact ((hu (toE2 p)).hasFDerivAt.comp_hasDerivAt p.2 hcurve).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_rodInterval p.2 hp)

/-- Compatibility of `coordPartialTauSq` with `partialTauSqOn` from `Defs.lean`. -/
theorem partialTauSqOn_comp_toE2 {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) {p : ℝ × ℝ} (hp : p.1 ∈ J) :
    partialTauSqOn J (u ∘ toE2) p = coordPartialTauSq u (toE2 p) := by
  have hdu : Differentiable ℝ (coordPartialTau u) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num)
  have hcongr : Set.EqOn (fun τ ↦ partialTauOn J (u ∘ toE2) (τ, p.2))
      (fun τ ↦ (coordPartialTau u ∘ toE2) (τ, p.2)) J := fun τ hτ ↦
    partialTauOn_comp_toE2 hJ (hu.differentiable (by norm_num)) (p := (τ, p.2)) hτ
  rw [partialTauSqOn_def, partialTauOn_def, derivWithin_congr hcongr (hcongr hp),
    ← partialTauOn_def, partialTauOn_comp_toE2 hJ hdu hp, coordPartialTauSq_def]

/-- Compatibility of `coordPartialLambdaSq` with `partialLambdaSq` from `Defs.lean`. -/
theorem partialLambdaSq_comp_toE2 {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    {p : ℝ × ℝ} (hp : p.2 ∈ rodInterval) :
    partialLambdaSq (u ∘ toE2) p = coordPartialLambdaSq u (toE2 p) := by
  have hdu : Differentiable ℝ (coordPartialLambda u) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num)
  have hcongr : Set.EqOn (fun y ↦ partialLambda (u ∘ toE2) (p.1, y))
      (fun y ↦ (coordPartialLambda u ∘ toE2) (p.1, y)) rodInterval := fun y hy ↦
    partialLambda_comp_toE2 (hu.differentiable (by norm_num)) (p := (p.1, y)) hy
  rw [partialLambdaSq_def, partialLambda_def, derivWithin_congr hcongr (hcongr hp),
    ← partialLambda_def, partialLambda_comp_toE2 hdu hp, coordPartialLambdaSq_def]

/-! ### 2. Connection, Harmonic Coordinates, Divergence-Free EMT, and Curvature-PDE Bridge -/

private lemma fderiv_apply_eq_coordPartials {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ u x v = v 0 * coordPartialTau u x + v 1 * coordPartialLambda u x := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, coordPartialTau_def, coordPartialLambda_def]

private lemma fderiv_conformalRodFrameVec {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (j : Fin 2) (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (conformalRodFrameVec u j) x v = fderiv ℝ u x v • conformalRodFrameVec u j x := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (u y) • EuclideanSpace.single j (1 : ℝ))
      ((Real.exp (u x) • fderiv ℝ u x).smulRight (EuclideanSpace.single j (1 : ℝ))) x :=
    ((hu.differentiable (by simp) x).hasFDerivAt.exp).smul_const _
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
    Real.exp (u y) • EuclideanSpace.single j (1 : ℝ)) x v = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, conformalRodFrameVec,
    smul_smul, mul_comm (Real.exp (u x))]

private lemma mlieBracket_conformalRodFrame_pair {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (conformalRodFrame u i) (conformalRodFrame u j) x =
      match i, j with
      | 0, 1 => (Real.exp (u x) * coordPartialTau u x) • conformalRodFrame u 1 x -
          (Real.exp (u x) * coordPartialLambda u x) • conformalRodFrame u 0 x
      | 1, 0 => (Real.exp (u x) * coordPartialLambda u x) • conformalRodFrame u 0 x -
          (Real.exp (u x) * coordPartialTau u x) • conformalRodFrame u 1 x
      | _, _ => 0 := by
  apply (NormedSpace.fromTangentSpace x).injective
  have heq : NormedSpace.fromTangentSpace x
      (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (conformalRodFrame u i) (conformalRodFrame u j) x) =
      fderiv ℝ (conformalRodFrameVec u j) x (conformalRodFrameVec u i x) -
        fderiv ℝ (conformalRodFrameVec u i) x (conformalRodFrameVec u j x) := by
    rw [NormedSpace.fromTangentSpace_apply, mlieBracket_eq_lieBracket]; rfl
  have hf (k : Fin 2) : fderiv ℝ u x (conformalRodFrameVec u k x) =
      Real.exp (u x) * (if k = 0 then coordPartialTau u x else coordPartialLambda u x) := by
    rw [fderiv_apply_eq_coordPartials]; fin_cases k <;> simp [conformalRodFrameVec, mul_comm]
  rw [heq, fderiv_conformalRodFrameVec hu, fderiv_conformalRodFrameVec hu, hf, hf]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [map_zero, sub_self]
  · rw [map_sub, map_smul, map_smul, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_apply, conformalRodFrame_def, conformalRodFrame_def]
    simp [conformalRodFrameVec]
  · rw [map_sub, map_smul, map_smul, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_apply, conformalRodFrame_def, conformalRodFrame_def]
    simp [conformalRodFrameVec]
  · simp only [map_zero, sub_self]

/-- Lie bracket `[E₀, E₁]` of `conformalRodFrame`. -/
@[simp] theorem mlieBracket_conformalRodFrame {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (conformalRodFrame u 0) (conformalRodFrame u 1) x =
      (Real.exp (u x) * coordPartialTau u x) • conformalRodFrame u 1 x -
        (Real.exp (u x) * coordPartialLambda u x) • conformalRodFrame u 0 x :=
  mlieBracket_conformalRodFrame_pair hu 0 1 x

private lemma conformalRodFrame_coord (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (k m : Fin 2) :
    (NormedSpace.fromTangentSpace x (conformalRodFrame u k x)).ofLp m =
      if m = k then Real.exp (u x) else 0 := by
  change conformalRodFrameVec u k x m = _; simp [conformalRodFrameVec]

/-- Closed-form Levi-Civita covariant derivative table `∇_{E_i} E_j` of `conformalRodMetric`. -/
def conformalRodConnFrame (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  match i, j with
  | 0, 0 => (-coordPartialLambda u x * Real.exp (u x)) • conformalRodFrame u 1 x
  | 0, 1 => (-coordPartialLambda u x * Real.exp (u x)) • conformalRodFrame u 0 x
  | 1, 0 => (-coordPartialTau u x * Real.exp (u x)) • conformalRodFrame u 1 x
  | 1, 1 => (-coordPartialTau u x * Real.exp (u x)) • conformalRodFrame u 0 x

theorem conformalRodConnFrame_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : conformalRodConnFrame u i j x = match i, j with
      | 0, 0 => (-coordPartialLambda u x * Real.exp (u x)) • conformalRodFrame u 1 x
      | 0, 1 => (-coordPartialLambda u x * Real.exp (u x)) • conformalRodFrame u 0 x
      | 1, 0 => (-coordPartialTau u x * Real.exp (u x)) • conformalRodFrame u 1 x
      | 1, 1 => (-coordPartialTau u x * Real.exp (u x)) • conformalRodFrame u 0 x := by rfl

/-- Exact evaluation of `(conformalRodMetric u hu).leviCivitaConnection` on
`conformalRodFrame`. -/
@[simp] theorem leviCivitaConnection_conformalRodFrame (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : ContDiff ℝ ∞ u) (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (conformalRodMetric u hu).leviCivitaConnection (conformalRodFrame u j) x
        (conformalRodFrame u i x) = conformalRodConnFrame u i j x := by
  refine leviCivitaConnection_frame2_koszul (conformalRodMetric u hu) (conformalRodFrame u)
    (contMDiff_conformalRodFrame hu) (conformalRodMetric_frame u hu) (conformalRodBasis u hu)
    (conformalRodBasis_apply u hu) (conformalRodConnFrame u) i j x fun k ↦ ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [mlieBracket_conformalRodFrame_pair hu, conformalRodConnFrame_def,
      conformalRodMetric_frame] <;> ring

/-- **Appendix A, line 848**: `∇_{E₀} E₀ = -u' e^u E₁`. -/
theorem leviCivitaConnection_conformalRodFrame_zero_zero (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    (conformalRodMetric u hu).leviCivitaConnection (conformalRodFrame u 0) x
        (conformalRodFrame u 0 x) =
      (-coordPartialLambda u x * Real.exp (u x)) • conformalRodFrame u 1 x := by
  rw [leviCivitaConnection_conformalRodFrame, conformalRodConnFrame_def]

/-- **Cartan connection 1-forms of the conformal rod metric** (Appendix A, line 832):
`ω⁰₀ = 0`, `ω¹₁ = 0`, `ω⁰₁ = ω¹₀ = -u' dτ - u̇ dλ`. -/
theorem connectionForm_conformalRodFrame {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ ∞ u)
    (j l : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    (isLocalFrameOn_conformalRodFrame hu).connectionForm
        (conformalRodMetric u hu).leviCivitaConnection j l x ![v] =
      if j = l then 0
      else -(coordPartialLambda u x * NormedSpace.fromTangentSpace x v 0 +
        coordPartialTau u x * NormedSpace.fromTangentSpace x v 1) := by
  rw [IsLocalFrameOn.connectionForm_apply, Matrix.cons_val_zero]
  conv_lhs => arg 2; arg 2; rw [conformalRod_vec_decomp u x v]
  simp only [map_add, map_smul, leviCivitaConnection_conformalRodFrame u hu,
    conformalRodConnFrame_def, coeff_isLocalFrameOn_conformalRodFrame hu]
  have hc := conformalRodFrame_coord u x
  fin_cases j <;> fin_cases l <;> simp [hc, Real.exp_neg] <;> field_simp <;> ring

private lemma conformalRod_dalembertian_coord (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : ContDiff ℝ ∞ u) (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (conformalRodMetric u hu).dalembertian (fun y ↦ y k) x = 0 := by
  let g := conformalRodMetric u hu; let pk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := projE2 k
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y k) = pk from
    funext fun y ↦ (projE2_apply k y).symm]
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ pk := pk.contDiff.contMDiff
  rw [← g.metricTrace_hessian_eq_dalembertian pk x,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x)
      (g.hessian pk x) (conformalRodBasis u hu x) lorentzSign2 lorentzSign2_sq
      (fun i j ↦ by simpa [conformalRodBasis_apply] using conformalRodMetric_frame u hu x i j),
    Fin.sum_univ_two, conformalRodBasis_apply, conformalRodBasis_apply, lorentzSign2_zero,
    lorentzSign2_one, g.hessian_apply_eq_mvfderiv_sub hφ (conformalRodFrame u 0)
      ((contMDiff_conformalRodFrame hu 0).mdifferentiableAt (by simp)),
    g.hessian_apply_eq_mvfderiv_sub hφ (conformalRodFrame u 1)
      ((contMDiff_conformalRodFrame hu 1).mdifferentiableAt (by simp)),
    leviCivitaConnection_conformalRodFrame u hu 0 0 x,
    leviCivitaConnection_conformalRodFrame u hu 1 1 x,
    conformalRodConnFrame_def, conformalRodConnFrame_def]
  have hmv_coord (m : Fin 2) : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pk y (conformalRodFrame u m y)) =
      fun y ↦ if m = k then Real.exp (u y) else 0 := funext fun y ↦ by
    rw [mvfderiv_eq_fderiv]; change fderiv ℝ pk y (conformalRodFrameVec u m y) = _
    rw [pk.fderiv]; fin_cases m <;> fin_cases k <;> simp [pk, projE2_apply, conformalRodFrameVec]
  have hmv_pt (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pk x w = NormedSpace.fromTangentSpace x w k := by
    rw [mvfderiv_eq_fderiv]; change fderiv ℝ pk x (NormedSpace.fromTangentSpace x w) = _
    rw [pk.fderiv]; exact projE2_apply k _
  have hexp_mv (m : Fin 2) : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ Real.exp (u y)) x
        (conformalRodFrame u m x) = Real.exp (u x) ^ 2 *
        (if m = 0 then coordPartialTau u x else coordPartialLambda u x) := by
    have hd := ((hu.differentiable (by simp) x).hasFDerivAt.exp).fderiv
    rw [mvfderiv_eq_fderiv]; change fderiv ℝ (fun y ↦ Real.exp (u y)) x
      (conformalRodFrameVec u m x) = _
    rw [hd, smul_apply, smul_eq_mul, fderiv_apply_eq_coordPartials]
    fin_cases m <;> simp [conformalRodFrameVec, sq] <;> ring
  fin_cases k
  · rw [show (fun y ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pk y (conformalRodFrame u 0 y)) =
        fun y ↦ Real.exp (u y) by simpa using hmv_coord 0,
      show (fun y ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pk y (conformalRodFrame u 1 y)) =
        fun _ ↦ 0 by simpa using hmv_coord 1,
      hexp_mv 0, mvfderiv_const, _root_.zero_apply, hmv_pt, hmv_pt]
    change -1 * (Real.exp (u x) ^ 2 * coordPartialTau u x -
      ((-coordPartialLambda u x * Real.exp (u x)) • conformalRodFrameVec u 1 x) 0) +
      1 * (0 - ((-coordPartialTau u x * Real.exp (u x)) • conformalRodFrameVec u 0 x) 0) = 0
    simp [conformalRodFrameVec, sq]; ring
  · rw [show (fun y ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pk y (conformalRodFrame u 0 y)) =
        fun _ ↦ 0 by simpa using hmv_coord 0,
      show (fun y ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pk y (conformalRodFrame u 1 y)) =
        fun y ↦ Real.exp (u y) by simpa using hmv_coord 1,
      hexp_mv 1, mvfderiv_const, _root_.zero_apply, hmv_pt, hmv_pt]
    change -1 * (0 - ((-coordPartialLambda u x * Real.exp (u x)) •
        conformalRodFrameVec u 1 x) 1) + 1 * (Real.exp (u x) ^ 2 * coordPartialLambda u x -
        ((-coordPartialTau u x * Real.exp (u x)) • conformalRodFrameVec u 0 x) 1) = 0
    simp [conformalRodFrameVec, sq]; ring

/-- **Harmonic time coordinate (Section 2 converse, line 198)**: `□_g τ = 0`. -/
@[simp] theorem dalembertian_conformalRodMetric_coord_zero (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    (conformalRodMetric u hu).dalembertian (fun y ↦ y 0) x = 0 :=
  conformalRod_dalembertian_coord u hu 0 x

/-- **Harmonic spatial rod coordinate (Section 2 converse, line 198)**: `□_g λ = 0`. -/
@[simp] theorem dalembertian_conformalRodMetric_coord_one (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    (conformalRodMetric u hu).dalembertian (fun y ↦ y 1) x = 0 :=
  conformalRod_dalembertian_coord u hu 1 x

/-- **Conformal harmonic coordinate converse (Section 2, line 198)**: for any smooth conformal
metric `g = e^{-2u} (-dτ² + dλ²)`, the rod EMT for `λ(τ, λ) = λ` has `div_g T_EM = 0`. -/
theorem divBilin_rodScalarEMTBilin_conformalRod_coord_one (μ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    (conformalRodMetric u hu).divBilin (conformalRodMetric u hu).leviCivitaConnection
        (rodScalarEMTBilin (conformalRodMetric u hu) μ₀ (fun y ↦ y 1)) x = 0 := by
  have hlam : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) = projE2 1 from
      funext fun y ↦ (projE2_apply 1 y).symm]
    exact (projE2 1).contDiff.contMDiff
  ext v
  rw [LinearMap.zero_apply, divBilin_rodScalarEMTBilin (conformalRodMetric u hu) μ₀ hlam x v,
    dalembertian_conformalRodMetric_coord_one u hu x, mul_zero, zero_mul]

private lemma conformalRod_curvatureOperator_zero_one_one {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    (conformalRodMetric u hu).leviCivitaConnection.curvatureOperator
        (conformalRodFrame u 0) (conformalRodFrame u 1) (conformalRodFrame u 1) x =
      (Real.exp (2 * u x) * (-coordPartialTauSq u x + coordPartialLambdaSq u x)) •
        conformalRodFrame u 0 x := by
  let g := conformalRodMetric u hu; let cov := g.leviCivitaConnection
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -coordPartialTau u y * Real.exp (u y)
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -coordPartialLambda u y * Real.exp (u y)
  have hu_tau : ContDiff ℝ ∞ (coordPartialTau u) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hu_lam : ContDiff ℝ ∞ (coordPartialLambda u) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      cov (conformalRodFrame u 1) y (conformalRodFrame u 1 y)) = f₀ • conformalRodFrame u 0 :=
    funext fun y ↦ by rw [leviCivitaConnection_conformalRodFrame u hu 1 1 y]; rfl
  have h2 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      cov (conformalRodFrame u 1) y (conformalRodFrame u 0 y)) = f₁ • conformalRodFrame u 0 :=
    funext fun y ↦ by rw [leviCivitaConnection_conformalRodFrame u hu 0 1 y]; rfl
  have hleib0 := cov.isCovariantDerivativeOnUniv.leibniz
    ((contMDiff_conformalRodFrame hu 0).mdifferentiableAt (by simp))
    (((hu_tau.neg.mul hu.exp).contMDiff x).mdifferentiableAt (by simp)) (Set.mem_univ x)
  have hleib1 := cov.isCovariantDerivativeOnUniv.leibniz
    ((contMDiff_conformalRodFrame hu 0).mdifferentiableAt (by simp))
    (((hu_lam.neg.mul hu.exp).contMDiff x).mdifferentiableAt (by simp)) (Set.mem_univ x)
  have hmv (gf : EuclideanSpace ℝ (Fin 2) → ℝ) (hg_d : DifferentiableAt ℝ gf x) (m : Fin 2) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ -gf y * Real.exp (u y)) x
          (conformalRodFrame u m x) = Real.exp (2 * u x) *
          (-(fderiv ℝ gf x (EuclideanSpace.single m 1)) -
            gf x * (if m = 0 then coordPartialTau u x else coordPartialLambda u x)) := by
    let gf1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -gf y
    have hd : HasFDerivAt (gf1 * fun y ↦ Real.exp (u y)) _ x :=
      (hg_d.hasFDerivAt.neg).mul ((hu.differentiable (by simp) x).hasFDerivAt.exp)
    rw [mvfderiv_eq_fderiv]; change fderiv ℝ (gf1 * fun y ↦ Real.exp (u y)) x
      (conformalRodFrameVec u m x) = _
    rw [hd.fderiv, show conformalRodFrameVec u m x = Real.exp (u x) • EuclideanSpace.single m 1
      from rfl, _root_.add_apply, smul_apply, smul_apply, map_smul, map_smul, smul_apply,
      smul_eq_mul, _root_.neg_apply, fderiv_apply_eq_coordPartials]
    fin_cases m <;> simp [Real.exp_add, two_mul] <;> ring
  have hmv0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f₀ x (conformalRodFrame u 0 x) =
      Real.exp (2 * u x) * (-coordPartialTauSq u x - coordPartialTau u x ^ 2) := by
    simpa [f₀, coordPartialTauSq_def, coordPartialTau_def, sq] using
      hmv (coordPartialTau u) ((hu_tau.differentiable (by simp)) x) 0
  have hmv1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f₁ x (conformalRodFrame u 1 x) =
      Real.exp (2 * u x) * (-coordPartialLambdaSq u x - coordPartialLambda u x ^ 2) := by
    simpa [f₁, coordPartialLambdaSq_def, coordPartialLambda_def, sq] using
      hmv (coordPartialLambda u) ((hu_lam.differentiable (by simp)) x) 1
  rw [curvatureOperator_apply, h1, h2, hleib0, hleib1, _root_.add_apply, _root_.add_apply,
    smul_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, leviCivitaConnection_conformalRodFrame u hu 0 0 x,
    leviCivitaConnection_conformalRodFrame u hu 1 0 x, conformalRodConnFrame_def,
    conformalRodConnFrame_def, hmv0, hmv1, mlieBracket_conformalRodFrame hu x, map_sub, map_smul,
    map_smul, leviCivitaConnection_conformalRodFrame u hu 1 1 x,
    leviCivitaConnection_conformalRodFrame u hu 0 1 x, conformalRodConnFrame_def,
    conformalRodConnFrame_def]
  have hexp2 : Real.exp (u x) * Real.exp (u x) = Real.exp (2 * u x) := by
    rw [← Real.exp_add, two_mul]
  have hE1 : f₀ x • ((-coordPartialLambda u x * Real.exp (u x)) • conformalRodFrame u 1 x) -
      f₁ x • ((-coordPartialTau u x * Real.exp (u x)) • conformalRodFrame u 1 x) = 0 := by
    simp only [f₀, f₁, smul_smul, sub_eq_zero]; ring_nf
  calc _ = (f₀ x • ((-coordPartialLambda u x * Real.exp (u x)) • conformalRodFrame u 1 x) -
            f₁ x • ((-coordPartialTau u x * Real.exp (u x)) • conformalRodFrame u 1 x)) +
          ((Real.exp (2 * u x) * (-coordPartialTauSq u x - coordPartialTau u x ^ 2) -
              Real.exp (2 * u x) * (-coordPartialLambdaSq u x - coordPartialLambda u x ^ 2)) -
            ((Real.exp (u x) * coordPartialTau u x) * (-coordPartialTau u x * Real.exp (u x)) -
              (Real.exp (u x) * coordPartialLambda u x) *
                (-coordPartialLambda u x * Real.exp (u x)))) • conformalRodFrame u 0 x := by
        simp only [smul_smul, sub_smul]; module
    _ = _ := by rw [hE1, zero_add]; congr 1; nlinarith [hexp2]

/-- **Gauss / sectional curvature of `conformalRodMetric`** (line 840):
`K = e^{2u} (-ü + u'')`. -/
@[simp] theorem sectionalCurvature_conformalRodMetric (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    (conformalRodMetric u hu).sectionalCurvature
        (conformalRodMetric u hu).leviCivitaConnection x
        (conformalRodFrame u 0 x) (conformalRodFrame u 1 x) =
      Real.exp (2 * u x) * (-coordPartialTauSq u x + coordPartialLambdaSq u x) :=
  sectionalCurvature_frame2 (conformalRodMetric u hu) (contMDiff_conformalRodFrame hu 0)
    (contMDiff_conformalRodFrame hu 1) (conformalRodMetric_frame u hu) x
    (conformalRod_curvatureOperator_zero_one_one hu x)

/-- **Cartan's second structure equation for `conformalRodMetric`** (line 836):
`dω⁰₁(E₀, E₁) = e^{2u}(-ü + u'')`. -/
theorem mextDeriv_connectionForm_conformalRodFrame {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.mextDeriv ((isLocalFrameOn_conformalRodFrame hu).connectionForm
        (conformalRodMetric u hu).leviCivitaConnection 1 0)
        x ![conformalRodFrame u 0 x, conformalRodFrame u 1 x] =
      Real.exp (2 * u x) * (-coordPartialTauSq u x + coordPartialLambdaSq u x) := by
  rw [mextDeriv_connectionForm_one_zero_of_diag_zero (conformalRodMetric u hu)
    (isLocalFrameOn_conformalRodFrame hu) x
    ⟨by rw [connectionForm_conformalRodFrame]; rfl,
      by rw [connectionForm_conformalRodFrame]; rfl⟩
    ⟨by rw [connectionForm_conformalRodFrame]; rfl,
      by rw [connectionForm_conformalRodFrame]; rfl⟩,
    conformalRod_curvatureOperator_zero_one_one hu x, map_smul, smul_eq_mul,
    coeff_isLocalFrameOn_conformalRodFrame hu]
  have hc0 : NormedSpace.fromTangentSpace x (conformalRodFrame u 0 x) 0 = Real.exp (u x) := by
    change conformalRodFrameVec u 0 x 0 = Real.exp (u x); simp [conformalRodFrameVec]
  have hexp : Real.exp (-u x) * Real.exp (u x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hc0]; linear_combination
    (Real.exp (2 * u x) * (-coordPartialTauSq u x + coordPartialLambdaSq u x)) * hexp

/-- **Curvature-PDE equivalence (Section 3 and Appendix A)**: on `J ×ˢ rodInterval`, the
sectional curvature of `conformalRodMetric u hu` equals `K (x 0, x 1)` iff `u ∘ toE2` satisfies
`-partialTauSqOn J (u ∘ toE2) + partialLambdaSq (u ∘ toE2) = K * exp (-2 * (u ∘ toE2))`. -/
theorem sectionalCurvature_conformalRodMetric_eq_iff_pde {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (K : ℝ × ℝ → ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ ∞ u) :
    (∀ x : EuclideanSpace ℝ (Fin 2), x 0 ∈ J → x 1 ∈ rodInterval →
      (conformalRodMetric u hu).sectionalCurvature
          (conformalRodMetric u hu).leviCivitaConnection x
          (conformalRodFrame u 0 x) (conformalRodFrame u 1 x) = K (x 0, x 1)) ↔
      SatisfiesWavePDEOn J K (u ∘ toE2) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hpt : ∀ p ∈ J ×ˢ rodInterval,
      ((conformalRodMetric u hu).sectionalCurvature
          (conformalRodMetric u hu).leviCivitaConnection (toE2 p)
          (conformalRodFrame u 0 (toE2 p)) (conformalRodFrame u 1 (toE2 p)) = K p) ↔
        (-partialTauSqOn J (u ∘ toE2) p + partialLambdaSq (u ∘ toE2) p =
          K p * Real.exp (-2 * (u ∘ toE2) p)) := fun p hp ↦ by
    rw [sectionalCurvature_conformalRodMetric u hu (toE2 p),
      ← partialTauSqOn_comp_toE2 hJ hu2 hp.1, ← partialLambdaSq_comp_toE2 hu2 hp.2,
      mul_comm (Real.exp (2 * u (toE2 p))), ← eq_div_iff (Real.exp_pos _).ne',
      div_eq_mul_inv, ← Real.exp_neg, show -(2 * u (toE2 p)) = -2 * (u ∘ toE2) p by simp]
  rw [satisfiesWavePDEOn_def]
  refine ⟨fun hx p hp ↦ ?_, fun hpde x hx0 hx1 ↦ ?_⟩
  · have h1 := hx (toE2 p) (by simpa using hp.1) (by simpa using hp.2)
    simp only [toE2_zero_coord, toE2_one_coord] at h1; exact (hpt p hp).mp h1
  · have h2 := (hpt (x 0, x 1) ⟨hx0, hx1⟩).mpr (hpde (x 0, x 1) ⟨hx0, hx1⟩)
    simpa [toE2_coords] using h2

/-! ### 3. Section 5: Boundary Force Balance for the Tethered Galaxy System -/

/-- Proper acceleration vector field `A = -u' e^{2u} ∂_λ` (Section 5, line 652). -/
def rodProperAccel (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  (-coordPartialLambda u x * Real.exp (2 * u x)) •
    (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 1 1)
theorem rodProperAccel_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rodProperAccel u x = (-coordPartialLambda u x * Real.exp (2 * u x)) •
      (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 1 1) := by rfl
@[simp] theorem rodProperAccel_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : rodProperAccel u x =
      (-coordPartialLambda u x * Real.exp (2 * u x)) •
        (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 1 1) := by rfl

/-- Identification `∇_{E₀} E₀ = -u' e^{2u} ∂_λ = rodProperAccel u x` (lines 652 and 848). -/
theorem rodProperAccel_eq (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (conformalRodMetric u hu).leviCivitaConnection (conformalRodFrame u 0) x
        (conformalRodFrame u 0 x) = rodProperAccel u x := by
  rw [leviCivitaConnection_conformalRodFrame_zero_zero u hu x]
  have he1 : conformalRodFrame u 1 x =
      Real.exp (u x) • (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 1 1) := by
    apply (NormedSpace.fromTangentSpace x).injective
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]; rfl
  rw [he1, rodProperAccel_def, smul_smul]; congr 1
  rw [show Real.exp (2 * u x) = Real.exp (u x) * Real.exp (u x) by rw [← Real.exp_add, two_mul]]
  ring

/-- Boundary force exerted by the rod at the right endpoint `λ = 1`:
`F = p e^u ∂_λ = (μ₀/2) (e^{2u} - 1) e^u ∂_λ` (Section 5, line 656). -/
def tetheredRodForce (μ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  (rodPressure μ₀ (Real.exp (2 * u x)) * Real.exp (u x)) •
    (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 1 1)
theorem tetheredRodForce_def (μ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : tetheredRodForce μ₀ u x =
      (rodPressure μ₀ (Real.exp (2 * u x)) * Real.exp (u x)) •
        (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 1 1) := by rfl
@[simp] theorem tetheredRodForce_apply (μ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : tetheredRodForce μ₀ u x =
      (rodPressure μ₀ (Real.exp (2 * u x)) * Real.exp (u x)) •
        (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 1 1) := by rfl

private lemma rodPressure_exp_mul_exp (μ₀ t : ℝ) :
    rodPressure μ₀ (Real.exp (2 * t)) * Real.exp t = μ₀ * Real.sinh t * Real.exp (2 * t) := by
  have he : Real.exp (-t) * Real.exp (2 * t) = Real.exp t := by
    rw [← Real.exp_add, show -t + 2 * t = t by ring]
  rw [rodPressure_def, Real.sinh_eq]; linear_combination (μ₀ / 2) * he

private lemma tangent_single1_ne_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun z ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x z) 1) h
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, PiLp.zero_apply,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at h1

private lemma tethered_force_balance_aux {μ₀ m s : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    s • tetheredRodForce μ₀ u x =
        m • ((conformalRodMetric u hu).leviCivitaConnection (conformalRodFrame u 0) x
          (conformalRodFrame u 0 x)) ↔
      coordPartialLambda u x = -(s * (μ₀ / m)) * Real.sinh (u x) := by
  rw [rodProperAccel_eq u hu x, tetheredRodForce_def, rodProperAccel_def, smul_smul, smul_smul,
    rodPressure_exp_mul_exp, smul_left_inj (tangent_single1_ne_zero x)]
  constructor
  · intro heq
    have hmul : (s * (μ₀ * Real.sinh (u x)) - m * (-coordPartialLambda u x)) *
        Real.exp (2 * u x) = 0 := by linarith
    have hlin := (mul_eq_zero.mp hmul).resolve_right (Real.exp_pos _).ne'
    field_simp [hm.ne']; linarith
  · intro hux; rw [hux]; field_simp [hm.ne']

/-- **Section 5, line 660 (right boundary `λ = 1`)**: `F = m A ↔ u' = -(μ₀ / m) sinh u`. -/
theorem tethered_force_balance_right {μ₀ m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    tetheredRodForce μ₀ u x =
        m • ((conformalRodMetric u hu).leviCivitaConnection (conformalRodFrame u 0) x
          (conformalRodFrame u 0 x)) ↔
      coordPartialLambda u x = -(μ₀ / m) * Real.sinh (u x) := by
  simpa using tethered_force_balance_aux (s := 1) hm u hu x

/-- **Section 5, line 662 (left boundary `λ = 0`)**: `-F = m A ↔ u' = (μ₀ / m) sinh u`. -/
theorem tethered_force_balance_left {μ₀ m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    -tetheredRodForce μ₀ u x =
        m • ((conformalRodMetric u hu).leviCivitaConnection (conformalRodFrame u 0) x
          (conformalRodFrame u 0 x)) ↔
      coordPartialLambda u x = (μ₀ / m) * Real.sinh (u x) := by
  simpa using tethered_force_balance_aux (s := -1) hm u hu x

end Papers.arxiv_2507_21227
