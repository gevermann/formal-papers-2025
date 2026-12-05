module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajavardhan Talashila, "Uniqueness Theorem:
   With Normal Components Specified on External Spherical Surface", arXiv:2512.18486 (v1),
   https://arxiv.org/abs/2512.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18486.MultipoleExpansion

import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Multipole Orthonormality, Sphere Measure Positivity, and $L^2(\mathbb{S}^2)$ Convergence

Formalizes the $L^2(\mathbb{S}^2)$ orthonormality relations `(eq:Orthonormal-Y-X-Z)` for
$(\mathbf{X}_{lm}, \mathbf{Z}_{lm}, \mathbf{Y}_{lm})$ (including the missing $\langle
\mathbf{Z}_{lm}, \mathbf{Y}_{l'm'} \rangle = 0$ relation and $l = 0$ boundary sharpness),
pointwise tangential duality, positivity of `volume.toSphere` on open sets, and the
$L^2(\mathbb{S}^2)$ outgoing multipole expansion predicates `IsOutgoingMultipoleExpansionOnSphere`,
`IsOutgoingMultipoleExpansionOnExterior`, and `MatchesRadialOnSphere`.

## Main declarations

* Repaired `(eq:Orthonormal-Y-X-Z)` and $l = 0$ sharpness:
  `Papers.arxiv_2512_18486.vectorSphericalInner_paperVectorHarmonicX`,
  `Papers.arxiv_2512_18486.vectorSphericalInner_paperVectorHarmonicZ`,
  `Papers.arxiv_2512_18486.vectorSphericalInner_paperVectorHarmonicY`,
  `Papers.arxiv_2512_18486.vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicZ`,
  `Papers.arxiv_2512_18486.vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicY`,
  `Papers.arxiv_2512_18486.vectorSphericalInner_paperVectorHarmonicZ_paperVectorHarmonicY`,
  `Papers.arxiv_2512_18486.vectorSphericalInner_paperVectorHarmonicX_Z_zero`.
* Tangential duality and $L^2(\mathbb{S}^2)$ convergence tools:
  `Papers.arxiv_2512_18486.hermitianDot_paperVectorHarmonicZ_tangentialTrace`,
  `Papers.arxiv_2512_18486.hermitianDot_paperVectorHarmonicX_tangentialTrace`,
  `Papers.arxiv_2512_18486.tendsto_vectorSphericalInner_of_L2_tendsto`.
* Outgoing multipole expansion and radial matching predicates:
  `Papers.arxiv_2512_18486.IsOutgoingMultipoleExpansionOnSphere`,
  `Papers.arxiv_2512_18486.IsOutgoingMultipoleExpansionOnExterior`,
  `Papers.arxiv_2512_18486.MatchesRadialOnSphere`,
  `Papers.arxiv_2512_18486.isOutgoingMultipoleExpansionOnSphere_finite`,
  `Papers.arxiv_2512_18486.isOutgoingMultipoleExpansionOnExterior_finite`.

## Source correspondence

Corresponds to `Unique_J_Sphere.tex` (`arXiv:2512.18486v1`),
`\label{sec:multipole}` (lines 215--231):
* `\label{eq:Orthonormal-Y-X-Z}` (lines 218--230):
  `vectorSphericalInner_paperVectorHarmonicX`, `vectorSphericalInner_paperVectorHarmonicZ`,
  `vectorSphericalInner_paperVectorHarmonicY`, and mutual orthogonality theorems.

## Formalization Notes

* `\label{eq:Orthonormal-Y-X-Z}` (lines 218--230): Eq. `(218a)`--`(218c)` writes
  $\delta_{lm}\delta_{l'm'}$ instead of $\delta_{ll'}\delta_{mm'}$; line 227 duplicates
  $\int \mathbf{X}_{l'm'} \cdot \mathbf{Y}_{lm}^*\, d\Omega = 0$ instead of
  $\int \mathbf{Z}_{l'm'} \cdot \mathbf{Y}_{lm}^*\, d\Omega = 0$; and the $l = 0$ self-inner
  products of $\mathbf{X}_{00}$ and $\mathbf{Z}_{00}$ vanish rather than equaling $1$.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_18486

open Electromagnetism Filter MeasureTheory Metric Set SphericalHarmonic
open scoped Matrix Pointwise Real Topology

private lemma normSqR_ofLp_unitSphere (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    normSqR u.1.ofLp = 1 := by
  have hsq : normSqR u.1.ofLp = ‖u.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, normSqR_eq_sum_sq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq, mem_sphere_zero_iff_norm.mp u.2, one_pow]

private lemma ofLp_ne_zero_of_mem_unitSphere (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    u.1.ofLp ≠ 0 := fun h0 ↦ by
  have hn := normSqR_ofLp_unitSphere u
  rw [h0, normSqR_zero] at hn
  exact zero_ne_one hn

private lemma unitRadialNormal_ofLp_sphere (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    unitRadialNormal u.1.ofLp = u.1.ofLp := by
  rw [unitRadialNormal_def, euclidNormR_def, normSqR_ofLp_unitSphere u, Real.sqrt_one, inv_one,
    one_smul]

lemma smul_ofLp_unitSphere_ne_zero {r₀ : ℝ} (hr₀ : 0 < r₀)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    r₀ • u.1.ofLp ≠ 0 :=
  smul_ne_zero hr₀.ne' (ofLp_ne_zero_of_mem_unitSphere u)

lemma euclidNormR_smul_ofLp_unitSphere {r₀ : ℝ} (hr₀ : 0 < r₀)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    euclidNormR (r₀ • u.1.ofLp) = r₀ := by
  rw [euclidNormR_smul_nonneg hr₀.le, euclidNormR_def, normSqR_ofLp_unitSphere u,
    Real.sqrt_one, mul_one]

/-! ### Repaired $L^2(\mathbb{S}^2)$ Orthonormality `(eq:Orthonormal-Y-X-Z)` -/

/-- Full Kronecker-delta $L^2(\mathbb{S}^2)$ orthonormality of $\mathbf{X}_{lm}$ for
$1 \le l, l'$ and $|m| \le l$, $|m'| \le l'$. -/
theorem vectorSphericalInner_paperVectorHarmonicX {l l' : ℕ} {m m' : ℤ} (hl : 1 ≤ l)
    (hm : m.natAbs ≤ l) (hl' : 1 ≤ l') (hm' : m'.natAbs ≤ l') :
    vectorSphericalInner (paperVectorHarmonicX l m) (paperVectorHarmonicX l' m') =
      if (l, m) = (l', m') then 1 else 0 := by
  have h1 : paperVectorHarmonicX l m =
      fun x ↦ Complex.I • vectorHarmonicV (sphericalAngularHarmonic l m) x :=
    funext (paperVectorHarmonicX_def l m)
  have h2 : paperVectorHarmonicX l' m' =
      fun x ↦ Complex.I • vectorHarmonicV (sphericalAngularHarmonic l' m') x :=
    funext (paperVectorHarmonicX_def l' m')
  rw [h1, h2, vectorSphericalInner_smul_left, vectorSphericalInner_smul_right, Complex.star_def,
    Complex.conj_I, vectorSphericalInner_vectorHarmonicV hl hm hl' hm']
  simp

/-- Full Kronecker-delta $L^2(\mathbb{S}^2)$ orthonormality of $\mathbf{Z}_{lm}$ for
$1 \le l, l'$ and $|m| \le l$, $|m'| \le l'$. -/
theorem vectorSphericalInner_paperVectorHarmonicZ {l l' : ℕ} {m m' : ℤ} (hl : 1 ≤ l)
    (hm : m.natAbs ≤ l) (hl' : 1 ≤ l') (hm' : m'.natAbs ≤ l') :
    vectorSphericalInner (paperVectorHarmonicZ l m) (paperVectorHarmonicZ l' m') =
      if (l, m) = (l', m') then 1 else 0 := by
  have heq : vectorSphericalInner (paperVectorHarmonicZ l m) (paperVectorHarmonicZ l' m') =
      vectorSphericalInner (fun x ↦ (-Complex.I) • vectorHarmonicU (sphericalAngularHarmonic l m) x)
        (fun x ↦ (-Complex.I) • vectorHarmonicU (sphericalAngularHarmonic l' m') x) := by
    rw [vectorSphericalInner_def, vectorSphericalInner_def]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [paperVectorHarmonicZ_eq_neg_I_smul_vectorHarmonicU hl hm (ofLp_ne_zero_of_mem_unitSphere u),
      paperVectorHarmonicZ_eq_neg_I_smul_vectorHarmonicU hl' hm'
        (ofLp_ne_zero_of_mem_unitSphere u)]
  rw [heq, vectorSphericalInner_smul_left, vectorSphericalInner_smul_right,
    vectorSphericalInner_vectorHarmonicU hl hm hl' hm']
  simp

/-- Full Kronecker-delta $L^2(\mathbb{S}^2)$ orthonormality of $\mathbf{Y}_{lm}$ for
$|m| \le l$, $|m'| \le l'$. -/
theorem vectorSphericalInner_paperVectorHarmonicY {l l' : ℕ} {m m' : ℤ} (hm : |m| ≤ (l : ℤ))
    (hm' : |m'| ≤ (l' : ℤ)) :
    vectorSphericalInner (paperVectorHarmonicY l m) (paperVectorHarmonicY l' m') =
      if (l, m) = (l', m') then 1 else 0 := by
  have h1 : paperVectorHarmonicY l m = radialHarmonicVec (sphericalAngularHarmonic l m) :=
    funext (paperVectorHarmonicY_def l m)
  have h2 : paperVectorHarmonicY l' m' = radialHarmonicVec (sphericalAngularHarmonic l' m') :=
    funext (paperVectorHarmonicY_def l' m')
  rw [h1, h2]
  exact vectorSphericalInner_radialHarmonicVec hm hm'

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle \mathbf{X}_{lm}, \mathbf{Z}_{l'm'} \rangle
= 0$ for all $l, m, l', m'$. -/
theorem vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicZ (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) :
    vectorSphericalInner (paperVectorHarmonicX l m) (paperVectorHarmonicZ l' m') = 0 := by
  have hZ0 : ∀ x : Vec3R, x ≠ 0 →
      paperVectorHarmonicZ l' m' x =
        (-Complex.I) • vectorHarmonicU (sphericalAngularHarmonic l' m') x := by
    intro x hx
    rw [paperVectorHarmonicZ_def, paperVectorHarmonicX_def, vectorHarmonicV_def,
      LinearMap.map_smul]
    have hdot : realToComplexVec (unitRadialNormal x) ⬝ᵥ
        vectorHarmonicU (sphericalAngularHarmonic l' m') x = 0 := by
      rw [vectorHarmonicU_def, dotProduct_smul,
        dot_unitRadialNormal_sphericalAngularHarmonic_surfGrad, smul_zero]
    have hdot1 : realToComplexVec (unitRadialNormal x) ⬝ᵥ
        realToComplexVec (unitRadialNormal x) = 1 := by
      rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hx,
        Complex.ofReal_one]
    rw [crossProduct_self_crossProduct_of_unit_of_ortho hdot1 hdot, smul_neg, neg_smul]
  have heq : vectorSphericalInner (paperVectorHarmonicX l m) (paperVectorHarmonicZ l' m') =
      vectorSphericalInner (fun x ↦ Complex.I • vectorHarmonicV (sphericalAngularHarmonic l m) x)
        (fun x ↦ (-Complex.I) • vectorHarmonicU (sphericalAngularHarmonic l' m') x) := by
    rw [vectorSphericalInner_def, vectorSphericalInner_def]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [paperVectorHarmonicX_def, hZ0 _ (ofLp_ne_zero_of_mem_unitSphere u)]
  rw [heq, vectorSphericalInner_smul_left, vectorSphericalInner_smul_right,
    vectorSphericalInner_vectorHarmonicV_vectorHarmonicU, mul_zero, mul_zero]

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle \mathbf{Z}_{lm}, \mathbf{X}_{l'm'} \rangle
= 0$ for all $l, m, l', m'$. -/
theorem vectorSphericalInner_paperVectorHarmonicZ_paperVectorHarmonicX (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) :
    vectorSphericalInner (paperVectorHarmonicZ l m) (paperVectorHarmonicX l' m') = 0 := by
  rw [← vectorSphericalInner_conj_symm,
    vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicZ, star_zero]

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle \mathbf{X}_{lm}, \mathbf{Y}_{l'm'} \rangle
= 0$ for all $l, m, l', m'$. -/
theorem vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicY (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) :
    vectorSphericalInner (paperVectorHarmonicX l m) (paperVectorHarmonicY l' m') = 0 := by
  have h1 : paperVectorHarmonicX l m =
      fun x ↦ Complex.I • vectorHarmonicV (sphericalAngularHarmonic l m) x :=
    funext (paperVectorHarmonicX_def l m)
  have h2 : paperVectorHarmonicY l' m' = radialHarmonicVec (sphericalAngularHarmonic l' m') :=
    funext (paperVectorHarmonicY_def l' m')
  rw [h1, h2, vectorSphericalInner_smul_left,
    vectorSphericalInner_vectorHarmonicV_radialHarmonicVec, mul_zero]

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle \mathbf{Y}_{lm}, \mathbf{X}_{l'm'} \rangle
= 0$ for all $l, m, l', m'$. -/
theorem vectorSphericalInner_paperVectorHarmonicY_paperVectorHarmonicX (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) :
    vectorSphericalInner (paperVectorHarmonicY l m) (paperVectorHarmonicX l' m') = 0 := by
  rw [← vectorSphericalInner_conj_symm,
    vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicY, star_zero]

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle \mathbf{Z}_{lm}, \mathbf{Y}_{l'm'} \rangle
= 0$ (repaired missing sixth relation in Eq. `(eq:Orthonormal-Y-X-Z)` line 227). -/
theorem vectorSphericalInner_paperVectorHarmonicZ_paperVectorHarmonicY (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) :
    vectorSphericalInner (paperVectorHarmonicZ l m) (paperVectorHarmonicY l' m') = 0 := by
  rw [vectorSphericalInner_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [paperVectorHarmonicY_eq_smul_unitRadialNormal, hermitianDot_smul_right,
    ← hermitianDot_conj_symm, hermitianDot_realToComplexVec_left,
    dot_unitRadialNormal_paperVectorHarmonicZ, star_zero, mul_zero]

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle \mathbf{Y}_{lm}, \mathbf{Z}_{l'm'} \rangle
= 0$. -/
theorem vectorSphericalInner_paperVectorHarmonicY_paperVectorHarmonicZ (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) :
    vectorSphericalInner (paperVectorHarmonicY l m) (paperVectorHarmonicZ l' m') = 0 := by
  rw [← vectorSphericalInner_conj_symm,
    vectorSphericalInner_paperVectorHarmonicZ_paperVectorHarmonicY, star_zero]

/-- Sharpness at degree $l = 0$: $\mathbf{X}_{0,m}$ and $\mathbf{Z}_{0,m}$ vanish identically on
$\mathbb{S}^2$, so their $L^2(\mathbb{S}^2)$ self-inner products equal $0$ rather than $1$. -/
theorem vectorSphericalInner_paperVectorHarmonicX_Z_zero (m m' : ℤ) :
    vectorSphericalInner (paperVectorHarmonicX 0 m) (paperVectorHarmonicX 0 m') = 0 ∧
      vectorSphericalInner (paperVectorHarmonicZ 0 m) (paperVectorHarmonicZ 0 m') = 0 := by
  have hX0 : paperVectorHarmonicX 0 m = 0 := by
    ext x i; simp [vectorHarmonicV_def, vectorHarmonicU_def]
  have hZ0 : paperVectorHarmonicZ 0 m = 0 := by
    ext x i
    rw [paperVectorHarmonicZ_def, hX0]
    simp
  rw [hX0, hZ0, vectorSphericalInner_zero_left, vectorSphericalInner_zero_left]
  exact ⟨rfl, rfl⟩

/-! ### Pointwise Tangential-Duality, Sphere Positivity, and $L^2(\mathbb{S}^2)$ Convergence -/

/-- Tangential duality for `hermitianDot` with $\mathbf{Z}_{lm}$: for $x \ne 0$,
$\langle \mathbf{Z}_{lm}(x), \hat{x} \times E(x) \rangle = \langle \mathbf{X}_{lm}(x),
E(x) \rangle$. -/
theorem hermitianDot_paperVectorHarmonicZ_tangentialTrace (l : ℕ) (m : ℤ) (E : Vec3R → Vec3C)
    {x : Vec3R} (hx : x ≠ 0) :
    hermitianDot (paperVectorHarmonicZ l m x) (tangentialTrace unitRadialNormal E x) =
      hermitianDot (paperVectorHarmonicX l m x) (E x) := by
  have hν : normSqR (unitRadialNormal x) = 1 := normSqR_unitRadialNormal hx
  have hX : realToComplexVec (unitRadialNormal x) ⬝ᵥ paperVectorHarmonicX l m x = 0 :=
    dot_unitRadialNormal_paperVectorHarmonicX l m x
  rw [normSqR_eq_sum_sq] at hν
  have hνC : (unitRadialNormal x 0 : ℂ) ^ 2 + (unitRadialNormal x 1 : ℂ) ^ 2 +
      (unitRadialNormal x 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hν
  rw [paperVectorHarmonicZ_def, tangentialTrace_apply, hermitianDot_def, hermitianDot_def]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    realToComplexVec_apply, Complex.star_def] at hX ⊢
  simp only [map_sub, map_mul, Complex.conj_ofReal] at hX ⊢
  have hXc := congrArg (starRingEnd ℂ) hX
  simp only [map_add, map_mul, Complex.conj_ofReal, map_zero] at hXc
  linear_combination
    -(E x 0 * ↑(unitRadialNormal x 0) + E x 1 * ↑(unitRadialNormal x 1) +
      E x 2 * ↑(unitRadialNormal x 2)) * hXc +
    (starRingEnd ℂ (paperVectorHarmonicX l m x 0) * E x 0 +
      starRingEnd ℂ (paperVectorHarmonicX l m x 1) * E x 1 +
      starRingEnd ℂ (paperVectorHarmonicX l m x 2) * E x 2) * hνC

/-- Tangential duality for `hermitianDot` with $\mathbf{X}_{lm}$:
$\langle \mathbf{X}_{lm}(x), \hat{x} \times E(x) \rangle = -\langle \mathbf{Z}_{lm}(x),
E(x) \rangle$. -/
theorem hermitianDot_paperVectorHarmonicX_tangentialTrace (l : ℕ) (m : ℤ) (E : Vec3R → Vec3C) :
    ∀ x : Vec3R,
      hermitianDot (paperVectorHarmonicX l m x) (tangentialTrace unitRadialNormal E x) =
        -hermitianDot (paperVectorHarmonicZ l m x) (E x) := by
  intro x
  rw [paperVectorHarmonicZ_def, tangentialTrace_apply, hermitianDot_def, hermitianDot_def]
  simp only [Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, realToComplexVec_apply,
    Complex.star_def]
  simp only [map_sub, map_mul, Complex.conj_ofReal]
  ring

private lemma toSphere_isOpenPosMeasure :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.IsOpenPosMeasure := by
  refine ⟨fun U hUo hUne hU0 ↦ ?_⟩
  rcases hUne with ⟨u₀, hu₀⟩
  rcases isOpen_induced_iff.mp hUo with ⟨O, hOo, hOU⟩
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ ‖x‖⁻¹ • x
  have hg_cont : ContinuousOn g {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} :=
    ((continuous_norm.continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.mpr hx)).smul continuousOn_id
  have hg_pre : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0 ∧ g x ∈ O} :=
    hg_cont.isOpen_inter_preimage isOpen_ne hOo
  let W : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0 ∧ g x ∈ O} ∩ ball 0 1
  have hWo : IsOpen W := hg_pre.inter isOpen_ball
  have hu₀_norm : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  have hu₀_ne : u₀.1 ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  have hmem_W : ((1 / 2 : ℝ) • u₀.1) ∈ W := by
    refine ⟨⟨smul_ne_zero (by norm_num) hu₀_ne, ?_⟩, ?_⟩
    · have hg_eq : g ((1 / 2 : ℝ) • u₀.1) = u₀.1 := by
        simp [g, norm_smul, hu₀_norm, smul_smul]
      have hu₀O : u₀.1 ∈ O := by
        change u₀ ∈ Subtype.val ⁻¹' O
        rwa [hOU]
      rwa [hg_eq]
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), hu₀_norm, mul_one]
      norm_num
  have hW_sub : W ⊆ Ioo (0 : ℝ) 1 • (Subtype.val '' U) := by
    intro x hx
    rcases hx with ⟨⟨hx0, hxO⟩, hx1⟩
    have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxg_norm : ‖g x‖ = 1 := by simp [g, norm_smul, hx0]
    let gx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨g x, mem_sphere_zero_iff_norm.mpr hxg_norm⟩
    have hgxU : gx ∈ U := by
      rw [← hOU]
      exact hxO
    refine ⟨‖x‖, ⟨hx_norm_pos, mem_ball_zero_iff.mp hx1⟩, gx.1, ⟨gx, hgxU, rfl⟩, ?_⟩
    dsimp only [gx, g]
    rw [smul_smul, mul_inv_cancel₀ hx_norm_pos.ne', one_smul]
  have hW_pos : 0 < volume W := hWo.measure_pos volume ⟨_, hmem_W⟩
  have hsp : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere U =
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ENNReal) *
        volume (Ioo (0 : ℝ) 1 • (Subtype.val '' U)) :=
    Measure.toSphere_apply' (volume : Measure (EuclideanSpace ℝ (Fin 3))) hUo.measurableSet
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere U := by
    rw [hsp, finrank_euclideanSpace_fin]
    exact ENNReal.mul_pos (by norm_num) (lt_of_lt_of_le hW_pos (measure_mono hW_sub)).ne'
  exact hvol_pos.ne' hU0

lemma continuous_unitSphere_ofLp :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.1.ofLp) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val

lemma integrable_unitSphere_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → E} (hf : Continuous f) :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    ⟨by rw [Measure.toSphere_apply_univ]; exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top⟩
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Pointwise vanishing on $\mathbb{S}^2$ for nonnegative continuous functions with zero
`volume.toSphere` integral. -/
theorem eq_zero_of_integral_toSphere_eq_zero_of_continuous_nonneg
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ u, 0 ≤ f u)
    (hf_zero : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      f u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = 0) :
    ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f u = 0 := by
  have : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.IsOpenPosMeasure :=
    toSphere_isOpenPosMeasure
  have hae : f =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nn)
      (integrable_unitSphere_of_continuous hf_cont)).mp hf_zero
  intro u
  by_contra hne
  have hopen : IsOpen {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | f v ≠ 0} :=
    isOpen_ne_fun hf_cont continuous_const
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | f v ≠ 0} = 0 := ae_iff.mp hae
  exact hopen.measure_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ⟨u, hne⟩ hnull

lemma continuous_on_unitSphere_of_continuousOn {r₀ : ℝ} (hr₀ : 0 < r₀) {F : Vec3R → Vec3C}
    (hF : ContinuousOn F {y : Vec3R | euclidNormR y = r₀}) :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ F (r₀ • u.1.ofLp)) := by
  refine hF.comp_continuous (continuous_unitSphere_ofLp.const_smul r₀) fun u ↦ ?_
  exact euclidNormR_smul_ofLp_unitSphere hr₀ u

lemma continuous_paperVectorHarmonicX_unitSphere (l : ℕ) (m : ℤ) :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      paperVectorHarmonicX l m u.1.ofLp) := by
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  exact ContinuousAt.comp
    (g := paperVectorHarmonicX l m)
    (f := fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ v.1.ofLp)
    (contDiffAt_paperVectorHarmonicX l m (ofLp_ne_zero_of_mem_unitSphere u)).continuousAt
    continuous_unitSphere_ofLp.continuousAt

lemma continuous_paperHarmonicY_unitSphere (l : ℕ) (m : ℤ) :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ paperHarmonicY l m u.1.ofLp) := by
  have heq : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ paperHarmonicY l m u.1.ofLp) =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ solidHarmonicEval l m u.1.ofLp := by
    ext u; rw [paperHarmonicY_apply, unitRadialNormal_ofLp_sphere u]
  rw [heq]
  exact (contDiff_solidHarmonicEval l m).continuous.comp continuous_unitSphere_ofLp

lemma continuous_paperVectorHarmonicY_unitSphere (l : ℕ) (m : ℤ) :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      paperVectorHarmonicY l m u.1.ofLp) := by
  have heq : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      paperVectorHarmonicY l m u.1.ofLp) =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        paperHarmonicY l m u.1.ofLp • realToComplexVec u.1.ofLp := by
    ext u; rw [paperVectorHarmonicY_eq_smul_unitRadialNormal, unitRadialNormal_ofLp_sphere u]
  rw [heq]
  exact (continuous_paperHarmonicY_unitSphere l m).smul
    (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
      ((continuous_apply i).comp continuous_unitSphere_ofLp))

lemma continuous_paperVectorHarmonicZ_unitSphere (l : ℕ) (m : ℤ) :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      paperVectorHarmonicZ l m u.1.ofLp) := by
  have heq : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      paperVectorHarmonicZ l m u.1.ofLp) =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        realToComplexVec u.1.ofLp ⨯₃ paperVectorHarmonicX l m u.1.ofLp := by
    ext u; rw [paperVectorHarmonicZ_def, unitRadialNormal_ofLp_sphere u]
  rw [heq]
  have hr : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      realToComplexVec u.1.ofLp) :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp
      ((continuous_apply i).comp continuous_unitSphere_ofLp)
  have hX := continuous_paperVectorHarmonicX_unitSphere l m
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · exact ((continuous_apply 1).comp hr |>.mul ((continuous_apply 2).comp hX)).sub
      ((continuous_apply 2).comp hr |>.mul ((continuous_apply 1).comp hX))
  · exact ((continuous_apply 2).comp hr |>.mul ((continuous_apply 0).comp hX)).sub
      ((continuous_apply 0).comp hr |>.mul ((continuous_apply 2).comp hX))
  · exact ((continuous_apply 0).comp hr |>.mul ((continuous_apply 1).comp hX)).sub
      ((continuous_apply 1).comp hr |>.mul ((continuous_apply 0).comp hX))

lemma continuous_hermitianDot_comp {X : Type*} [TopologicalSpace X] {A B : X → Vec3C}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x ↦ hermitianDot (A x) (B x)) := by
  simp only [hermitianDot_def]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_star.comp ((continuous_apply i).comp hA)).mul ((continuous_apply i).comp hB)

lemma continuous_complexVecNormSq_comp {X : Type*} [TopologicalSpace X] {A : X → Vec3C}
    (hA : Continuous A) : Continuous (fun x ↦ complexVecNormSq (A x)) := by
  simp only [complexVecNormSq_def]
  exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp hA).norm.pow 2

/-- Continuity of `vectorSphericalInner Φ ·` under $L^2(\mathbb{S}^2)$ convergence. -/
theorem tendsto_vectorSphericalInner_of_L2_tendsto {Φ F : Vec3R → Vec3C}
    {FN : ℕ → Vec3R → Vec3C}
    (hΦ : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ Φ u.1.ofLp))
    (hF : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ F u.1.ofLp))
    (hFN : ∀ N, Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ FN N u.1.ofLp))
    (hL2 : Tendsto (fun N ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      atTop (𝓝 0)) :
    Tendsto (fun N ↦ vectorSphericalInner Φ (FN N)) atTop (𝓝 (vectorSphericalInner Φ F)) := by
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  have : IsFiniteMeasure σ :=
    ⟨by rw [Measure.toSphere_apply_univ]; exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top⟩
  let M : ℝ := ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, complexVecNormSq (Φ u.1.ofLp) ∂σ
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
  have hΦ_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      complexVecNormSq (Φ u.1.ofLp)) σ :=
    integrable_unitSphere_of_continuous (continuous_complexVecNormSq_comp hΦ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let t : ℝ := ε / (4 * (M + 1))
  have ht_pos : 0 < t := by positivity
  have hδ : 0 < 2 * t * ε := by positivity
  rcases Metric.tendsto_atTop.mp hL2 (2 * t * ε) hδ with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hL2_N : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp) ∂σ) < 2 * t * ε := by
    have hnn : 0 ≤ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp) ∂σ :=
      integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
    simpa [σ, Real.dist_eq, abs_of_nonneg hnn] using hN₀ N hN
  have hFΦ : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      hermitianDot (Φ u.1.ofLp) (F u.1.ofLp)) σ :=
    integrable_unitSphere_of_continuous (continuous_hermitianDot_comp hΦ hF)
  have hFNΦ : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      hermitianDot (Φ u.1.ofLp) (FN N u.1.ofLp)) σ :=
    integrable_unitSphere_of_continuous (continuous_hermitianDot_comp hΦ (hFN N))
  have hdiff_eq : vectorSphericalInner Φ (FN N) - vectorSphericalInner Φ F =
      -(∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        hermitianDot (Φ u.1.ofLp) (F u.1.ofLp - FN N u.1.ofLp) ∂σ) := by
    rw [vectorSphericalInner_def, vectorSphericalInner_def, ← integral_sub hFNΦ hFΦ, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    simp [hermitianDot_def, sub_eq_add_neg, mul_add, Finset.sum_add_distrib]
  have hBN_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp)) σ :=
    integrable_unitSphere_of_continuous (continuous_complexVecNormSq_comp (hF.sub (hFN N)))
  have hpt : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖hermitianDot (Φ u.1.ofLp) (F u.1.ofLp - FN N u.1.ofLp)‖ ≤
        t * complexVecNormSq (Φ u.1.ofLp) +
          (4 * t)⁻¹ * complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp) := by
    intro u
    let a : ℝ := Real.sqrt (complexVecNormSq (Φ u.1.ofLp))
    let b : ℝ := Real.sqrt (complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp))
    have ha : a ^ 2 = complexVecNormSq (Φ u.1.ofLp) := Real.sq_sqrt (complexVecNormSq_nonneg _)
    have hb : b ^ 2 = complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp) :=
      Real.sq_sqrt (complexVecNormSq_nonneg _)
    have hcs := norm_hermitianDot_le (Φ u.1.ofLp) (F u.1.ofLp - FN N u.1.ofLp)
    have hsq : 0 ≤ (2 * t * a - b) ^ 2 := sq_nonneg _
    have h4t : 0 < 4 * t := by positivity
    have ham : a * b ≤ t * a ^ 2 + (4 * t)⁻¹ * b ^ 2 := by
      have hmul : 4 * t * (a * b) ≤ 4 * t * (t * a ^ 2 + (4 * t)⁻¹ * b ^ 2) := by
        have hid : 4 * t * (t * a ^ 2 + (4 * t)⁻¹ * b ^ 2) - 4 * t * (a * b) =
            (2 * t * a - b) ^ 2 := by field_simp [ht_pos.ne']; ring
        linarith
      exact le_of_mul_le_mul_left hmul h4t
    simpa [a, b, ha, hb] using hcs.trans ham
  have hnorm_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ‖hermitianDot (Φ u.1.ofLp) (F u.1.ofLp - FN N u.1.ofLp)‖) σ :=
    (hFΦ.sub hFNΦ).norm.congr (Eventually.of_forall fun u ↦ by
      simp [hermitianDot_def, mul_sub, Finset.sum_sub_distrib])
  have hbound : dist (vectorSphericalInner Φ (FN N)) (vectorSphericalInner Φ F) ≤
      t * M + (4 * t)⁻¹ *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp) ∂σ := by
    rw [dist_eq_norm, hdiff_eq, norm_neg]
    calc ‖∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          hermitianDot (Φ u.1.ofLp) (F u.1.ofLp - FN N u.1.ofLp) ∂σ‖
      _ ≤ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖hermitianDot (Φ u.1.ofLp) (F u.1.ofLp - FN N u.1.ofLp)‖ ∂σ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (t * complexVecNormSq (Φ u.1.ofLp) +
            (4 * t)⁻¹ * complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp)) ∂σ :=
          integral_mono hnorm_int ((hΦ_int.const_mul t).add (hBN_int.const_mul _)) hpt
      _ = t * M + (4 * t)⁻¹ *
            ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
              complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp) ∂σ := by
          rw [integral_add (hΦ_int.const_mul t) (hBN_int.const_mul _), integral_const_mul,
            integral_const_mul]
  have h1 : t * M < ε / 2 := by
    dsimp only [t]
    have hM1 : 0 < M + 1 := by linarith
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (4 * t)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp) ∂σ < ε / 2 := by
    calc (4 * t)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          complexVecNormSq (F u.1.ofLp - FN N u.1.ofLp) ∂σ
      _ < (4 * t)⁻¹ * (2 * t * ε) := mul_lt_mul_of_pos_left hL2_N (by positivity)
      _ = ε / 2 := by field_simp [ht_pos.ne']; ring
  linarith

/-! ### Outgoing Multipole Expansion and Radial Matching Predicates -/

/-- Outgoing multipole expansion predicate on the sphere $\partial B(0, r_0)$ ($r_0 > 0$,
$Z_0 \ne 0$, $k \ne 0$): $(E, H)$ are continuous on $\partial B(0, r_0)$ and the partial
multipole sums `(multipoleElectricSum N, multipoleMagneticSum N)` converge to $(E, H)$ in
$L^2(\mathbb{S}^2)$ at radius $r_0$. -/
def IsOutgoingMultipoleExpansionOnSphere (r₀ : ℝ) (Z₀ k : ℂ) (aE aM : ℕ → ℤ → ℂ)
    (E H : Vec3R → Vec3C) : Prop :=
  0 < r₀ ∧ Z₀ ≠ 0 ∧ k ≠ 0 ∧
  ContinuousOn E {y : Vec3R | euclidNormR y = r₀} ∧
  ContinuousOn H {y : Vec3R | euclidNormR y = r₀} ∧
  Tendsto (fun N ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    complexVecNormSq (E (r₀ • u.1.ofLp) -
      multipoleElectricSum N Z₀ k aE aM (r₀ • u.1.ofLp))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    atTop (𝓝 0) ∧
  Tendsto (fun N ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    complexVecNormSq (H (r₀ • u.1.ofLp) -
      multipoleMagneticSum N k aE aM (r₀ • u.1.ofLp))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    atTop (𝓝 0)

lemma isOutgoingMultipoleExpansionOnSphere_def (r₀ : ℝ) (Z₀ k : ℂ) (aE aM : ℕ → ℤ → ℂ)
    (E H : Vec3R → Vec3C) :
    IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM E H ↔
      0 < r₀ ∧ Z₀ ≠ 0 ∧ k ≠ 0 ∧
      ContinuousOn E {y : Vec3R | euclidNormR y = r₀} ∧
      ContinuousOn H {y : Vec3R | euclidNormR y = r₀} ∧
      Tendsto (fun N ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        complexVecNormSq (E (r₀ • u.1.ofLp) -
          multipoleElectricSum N Z₀ k aE aM (r₀ • u.1.ofLp))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
        atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        complexVecNormSq (H (r₀ • u.1.ofLp) -
          multipoleMagneticSum N k aE aM (r₀ • u.1.ofLp))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
        atTop (𝓝 0) := by rfl

/-- Exterior outgoing multipole expansion predicate on $\{x \in \mathbb{R}^3 : r_0 \le \|x\|_2\}$
($r_0 > 0$). -/
def IsOutgoingMultipoleExpansionOnExterior (r₀ : ℝ) (Z₀ k : ℂ) (aE aM : ℕ → ℤ → ℂ)
    (E H : Vec3R → Vec3C) : Prop :=
  0 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r → IsOutgoingMultipoleExpansionOnSphere r Z₀ k aE aM E H

lemma isOutgoingMultipoleExpansionOnExterior_def (r₀ : ℝ) (Z₀ k : ℂ) (aE aM : ℕ → ℤ → ℂ)
    (E H : Vec3R → Vec3C) :
    IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ k aE aM E H ↔
      0 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r → IsOutgoingMultipoleExpansionOnSphere r Z₀ k aE aM E H := by rfl

/-- Agreement of the radial (normal) components $(\hat{r} \cdot E, \hat{r} \cdot B)$ of two field
pairs on the sphere $\{y \in \mathbb{R}^3 : \|y\|_2 = r_0\}$. -/
def MatchesRadialOnSphere (r₀ : ℝ) (E₁ B₁ E₂ B₂ : Vec3R → Vec3C) : Prop :=
  ∀ y : Vec3R, euclidNormR y = r₀ →
    realToComplexVec (unitRadialNormal y) ⬝ᵥ E₁ y =
      realToComplexVec (unitRadialNormal y) ⬝ᵥ E₂ y ∧
    realToComplexVec (unitRadialNormal y) ⬝ᵥ B₁ y =
      realToComplexVec (unitRadialNormal y) ⬝ᵥ B₂ y

lemma matchesRadialOnSphere_def (r₀ : ℝ) (E₁ B₁ E₂ B₂ : Vec3R → Vec3C) :
    MatchesRadialOnSphere r₀ E₁ B₁ E₂ B₂ ↔
      ∀ y : Vec3R, euclidNormR y = r₀ →
        realToComplexVec (unitRadialNormal y) ⬝ᵥ E₁ y =
          realToComplexVec (unitRadialNormal y) ⬝ᵥ E₂ y ∧
        realToComplexVec (unitRadialNormal y) ⬝ᵥ B₁ y =
          realToComplexVec (unitRadialNormal y) ⬝ᵥ B₂ y := by rfl

/-- Any finite outgoing multipole expansion with coefficients vanishing above degree $N_0$
satisfies `IsOutgoingMultipoleExpansionOnSphere` on every sphere $r_0 > 0$. -/
theorem isOutgoingMultipoleExpansionOnSphere_finite {r₀ : ℝ} (hr₀ : 0 < r₀) {Z₀ k : ℂ}
    (hZ : Z₀ ≠ 0) (hk : k ≠ 0) (N₀ : ℕ) {aE aM : ℕ → ℤ → ℂ}
    (hzero : ∀ l > N₀, ∀ m, aE l m = 0 ∧ aM l m = 0) :
    IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM
      (multipoleElectricSum N₀ Z₀ k aE aM) (multipoleMagneticSum N₀ k aE aM) := by
  refine ⟨hr₀, hZ, hk, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy0 : y ≠ 0 := ne_zero_of_euclidNormR_pos (hy ▸ hr₀)
    exact (contDiffAt_multipoleElectricSum N₀ Z₀ hk aE aM hy0).continuousAt.continuousWithinAt
  · intro y hy
    have hy0 : y ≠ 0 := ne_zero_of_euclidNormR_pos (hy ▸ hr₀)
    exact (contDiffAt_multipoleMagneticSum N₀ hk aE aM hy0).continuousAt.continuousWithinAt
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    have hsum_eq : ∀ x : Vec3R,
        multipoleElectricSum N₀ Z₀ k aE aM x = multipoleElectricSum N Z₀ k aE aM x := by
      intro x
      simp only [multipoleElectricSum_apply]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun l hl hnl ↦ ?_
      have hlgt : N₀ < l := by
        simp only [Finset.mem_Icc, not_and, not_le] at hl hnl
        exact hnl hl.1
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rcases hzero l hlgt m with ⟨hE0, hM0⟩
      simp [expandedElectricMode_apply, hE0, hM0]
    simp_rw [hsum_eq, sub_self, complexVecNormSq_zero, integral_zero]
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    have hsum_eq : ∀ x : Vec3R,
        multipoleMagneticSum N₀ k aE aM x = multipoleMagneticSum N k aE aM x := by
      intro x
      simp only [multipoleMagneticSum_apply]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun l hl hnl ↦ ?_
      have hlgt : N₀ < l := by
        simp only [Finset.mem_Icc, not_and, not_le] at hl hnl
        exact hnl hl.1
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rcases hzero l hlgt m with ⟨hE0, hM0⟩
      simp [expandedMagneticFieldMode_apply, hE0, hM0]
    simp_rw [hsum_eq, sub_self, complexVecNormSq_zero, integral_zero]

/-- Any finite outgoing multipole expansion with coefficients vanishing above degree $N_0$
satisfies `IsOutgoingMultipoleExpansionOnExterior` on $\{x \in \mathbb{R}^3 : r_0 \le \|x\|_2\}$. -/
theorem isOutgoingMultipoleExpansionOnExterior_finite {r₀ : ℝ} (hr₀ : 0 < r₀) {Z₀ k : ℂ}
    (hZ : Z₀ ≠ 0) (hk : k ≠ 0) (N₀ : ℕ) {aE aM : ℕ → ℤ → ℂ}
    (hzero : ∀ l > N₀, ∀ m, aE l m = 0 ∧ aM l m = 0) :
    IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ k aE aM
      (multipoleElectricSum N₀ Z₀ k aE aM) (multipoleMagneticSum N₀ k aE aM) :=
  ⟨hr₀, fun _ hr ↦ isOutgoingMultipoleExpansionOnSphere_finite (hr₀.trans_le hr) hZ hk N₀ hzero⟩

end Papers.arxiv_2512_18486

end
