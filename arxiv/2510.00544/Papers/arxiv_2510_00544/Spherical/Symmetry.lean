module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00544.Spherical.Stationary

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Isometry Symmetries of Stationary Curves in $\mathbb{S}^2$

Ambient orthogonal extensions of spherical isometries, rotations about the $z$-axis, reflections
across vertical planes containing the $z$-axis, and invariance of distance, speed, energy, and
$\alpha$-stationarity under isometries fixing `sphNorthPole` in `Sphere2`.

## Main declarations

* `sphRotate`, `sphReflect`, `exists_linearIsometryEquiv_of_sphereIsometry`,
  `cross_map_of_linearIsometryEquiv`, `sphNormal_and_curvature_comp_linearIsometry`: rotations
  around the $z$-axis, reflections across planes containing the $z$-axis, and orthogonal
  extensions of spherical isometries.
* `dist_sphIsometry_northPole`, `sphSpeed_comp_sphIsometry`, `sphEnergy_comp_sphIsometry`,
  `isSphericalStationaryOn_comp_sphIsometry`, `isSphericalStationary_comp_sphIsometry`,
  `sphIsometry_fixing_northPole_preserves_stationary`, `sphRotate_preserves_stationary`,
  `sphReflect_preserves_stationary`: invariance of distance, speed, energy, and
  $\alpha$-stationarity under isometries fixing `sphNorthPole`.

## Source correspondence

* `stationary-curves-s2h2-submission.tex` (`arXiv:2510.00544v1`):
  Section 3.1 (symmetry invariance of Eq. `\label{el-s1}` under rotations about the $z$-axis and
  reflections across planes containing the $z$-axis).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_00544

open scoped RealInnerProductSpace

private lemma inner_euc3 (x y : Euc3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_three]

private lemma norm_sq_euc3 (x : Euc3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc3]; ring

private lemma cross_euc3 (a b : Euc3) :
    a.cross b = !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by
  ext i; rw [EuclideanSpace.ofLp_cross]; fin_cases i <;> simp [crossProduct]

private lemma euc3_orthonormal_expansion {e₀ e₁ e₂ : Euc3}
    (hn₀ : ‖e₀‖ = 1) (hn₁ : ‖e₁‖ = 1) (hn₂ : ‖e₂‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) (h₀₂ : ⟪e₀, e₂⟫ = 0) (h₁₂ : ⟪e₁, e₂⟫ = 0) (w : Euc3) :
    w = ⟪w, e₀⟫ • e₀ + ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := by
  have h₁₀ : ⟪e₁, e₀⟫ = 0 := (real_inner_comm _ _).trans h₀₁
  have h₂₀ : ⟪e₂, e₀⟫ = 0 := (real_inner_comm _ _).trans h₀₂
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := (real_inner_comm _ _).trans h₁₂
  have horth : Orthonormal ℝ ![e₀, e₁, e₂] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [hn₀, hn₁, hn₂, h₀₁, h₀₂, h₁₂, h₁₀, h₂₀, h₂₁]
  let b := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp)
  have hw : w = b.repr w 0 • e₀ + b.repr w 1 • e₁ + b.repr w 2 • e₂ := by
    conv_lhs => rw [← b.sum_repr w, Fin.sum_univ_three, show b 0 = e₀ by simp [b],
      show b 1 = e₁ by simp [b], show b 2 = e₂ by simp [b]]
  have hi : ∀ i : Fin 3, ⟪w, ![e₀, e₁, e₂] i⟫ = b.repr w i := fun i ↦ by
    conv_lhs => rw [hw]
    fin_cases i <;>
      simp [inner_add_left, real_inner_smul_left, hn₀, hn₁, hn₂, h₀₁, h₀₂, h₁₂, h₁₀, h₂₀, h₂₁]
  rw [show ⟪w, e₀⟫ = b.repr w 0 from hi 0, show ⟪w, e₁⟫ = b.repr w 1 from hi 1,
    show ⟪w, e₂⟫ = b.repr w 2 from hi 2]; exact hw

/-! ### Isometry Symmetries in $\mathbb{S}^2$ -/

/-- Rotation of $\mathbb{S}^2$ by angle $\theta$ around the $z$-axis. -/
noncomputable def sphRotate (θ : ℝ) : Sphere2 ≃ᵢ Sphere2 :=
  SpaceForm.SphereSpace.ofLinearIsometryEquiv
    { toFun := fun x ↦ !₂[Real.cos θ * x 0 - Real.sin θ * x 1,
        Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
      invFun := fun x ↦ !₂[Real.cos θ * x 0 + Real.sin θ * x 1,
        -Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> simp
        · linear_combination x 0 * Real.cos_sq_add_sin_sq θ
        · linear_combination x 1 * Real.cos_sq_add_sin_sq θ
      right_inv := fun x ↦ by
        ext i; fin_cases i <;> simp
        · linear_combination x 0 * Real.cos_sq_add_sin_sq θ
        · linear_combination x 1 * Real.cos_sq_add_sin_sq θ
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euc3, norm_sq_euc3]
        dsimp; linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ }

/-- Definitional unfolding of `sphRotate`. -/
theorem sphRotate_def (θ : ℝ) :
    sphRotate θ = SpaceForm.SphereSpace.ofLinearIsometryEquiv
      { toFun := fun x ↦ !₂[Real.cos θ * x 0 - Real.sin θ * x 1,
          Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
        invFun := fun x ↦ !₂[Real.cos θ * x 0 + Real.sin θ * x 1,
          -Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
        left_inv := fun x ↦ by
          ext i; fin_cases i <;> simp
          · linear_combination x 0 * Real.cos_sq_add_sin_sq θ
          · linear_combination x 1 * Real.cos_sq_add_sin_sq θ
        right_inv := fun x ↦ by
          ext i; fin_cases i <;> simp
          · linear_combination x 0 * Real.cos_sq_add_sin_sq θ
          · linear_combination x 1 * Real.cos_sq_add_sin_sq θ
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
        norm_map' := fun x ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euc3, norm_sq_euc3]
          dsimp; linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ } := by
  unfold sphRotate; rfl

/-- Ambient coordinate action of `sphRotate θ`. -/
@[simp, grind =]
theorem coe_sphRotate (θ : ℝ) (p : Sphere2) :
    ((sphRotate θ p).val : Euc3) =
      !₂[Real.cos θ * (p.val : Euc3) 0 - Real.sin θ * (p.val : Euc3) 1,
        Real.sin θ * (p.val : Euc3) 0 + Real.cos θ * (p.val : Euc3) 1, (p.val : Euc3) 2] := by
  rw [sphRotate_def, SpaceForm.SphereSpace.coe_val_ofLinearIsometryEquiv]; rfl

/-- Action of `sphRotate θ` on polar coordinates: $\Psi(u, v) \mapsto \Psi(u, v + \theta)$. -/
@[simp, grind =]
theorem sphRotate_sphPsi (θ u v : ℝ) :
    sphRotate θ (sphPsi u v) = sphPsi u (v + θ) := by
  ext i; fin_cases i <;> simp only [Nat.reduceAdd, coe_sphRotate, Fin.isValue, coe_sphPsi,
    sphPsiVec_apply_zero, sphPsiVec_apply_one, sphPsiVec_apply_two, Fin.zero_eta,
    Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [Real.cos_add]; ring
  · rw [Real.sin_add]; ring

/-- `sphRotate θ` fixes `sphNorthPole`. -/
@[simp, grind =]
theorem sphRotate_northPole (θ : ℝ) : sphRotate θ sphNorthPole = sphNorthPole := by
  conv_lhs => rw [← sphPsi_zero 0]
  rw [sphRotate_sphPsi, zero_add]
  exact sphPsi_zero θ

/-- Reflection of $\mathbb{S}^2$ across the vertical plane at azimuth $\theta$ containing the
$z$-axis. -/
noncomputable def sphReflect (θ : ℝ) : Sphere2 ≃ᵢ Sphere2 :=
  SpaceForm.SphereSpace.ofLinearIsometryEquiv
    { toFun := fun x ↦ !₂[Real.cos (2 * θ) * x 0 + Real.sin (2 * θ) * x 1,
        Real.sin (2 * θ) * x 0 - Real.cos (2 * θ) * x 1, x 2]
      invFun := fun x ↦ !₂[Real.cos (2 * θ) * x 0 + Real.sin (2 * θ) * x 1,
        Real.sin (2 * θ) * x 0 - Real.cos (2 * θ) * x 1, x 2]
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> simp
        · linear_combination x 0 * Real.cos_sq_add_sin_sq (2 * θ)
        · linear_combination x 1 * Real.cos_sq_add_sin_sq (2 * θ)
      right_inv := fun x ↦ by
        ext i; fin_cases i <;> simp
        · linear_combination x 0 * Real.cos_sq_add_sin_sq (2 * θ)
        · linear_combination x 1 * Real.cos_sq_add_sin_sq (2 * θ)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euc3, norm_sq_euc3]
        dsimp; linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq (2 * θ) }

/-- Definitional unfolding of `sphReflect`. -/
theorem sphReflect_def (θ : ℝ) :
    sphReflect θ = SpaceForm.SphereSpace.ofLinearIsometryEquiv
      { toFun := fun x ↦ !₂[Real.cos (2 * θ) * x 0 + Real.sin (2 * θ) * x 1,
          Real.sin (2 * θ) * x 0 - Real.cos (2 * θ) * x 1, x 2]
        invFun := fun x ↦ !₂[Real.cos (2 * θ) * x 0 + Real.sin (2 * θ) * x 1,
          Real.sin (2 * θ) * x 0 - Real.cos (2 * θ) * x 1, x 2]
        left_inv := fun x ↦ by
          ext i; fin_cases i <;> simp
          · linear_combination x 0 * Real.cos_sq_add_sin_sq (2 * θ)
          · linear_combination x 1 * Real.cos_sq_add_sin_sq (2 * θ)
        right_inv := fun x ↦ by
          ext i; fin_cases i <;> simp
          · linear_combination x 0 * Real.cos_sq_add_sin_sq (2 * θ)
          · linear_combination x 1 * Real.cos_sq_add_sin_sq (2 * θ)
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
        norm_map' := fun x ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euc3, norm_sq_euc3]
          dsimp; linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq (2 * θ) } := by
  unfold sphReflect; rfl

/-- Ambient coordinate action of `sphReflect θ`. -/
@[simp, grind =]
theorem coe_sphReflect (θ : ℝ) (p : Sphere2) :
    ((sphReflect θ p).val : Euc3) =
      !₂[Real.cos (2 * θ) * (p.val : Euc3) 0 + Real.sin (2 * θ) * (p.val : Euc3) 1,
        Real.sin (2 * θ) * (p.val : Euc3) 0 - Real.cos (2 * θ) * (p.val : Euc3) 1,
        (p.val : Euc3) 2] := by
  rw [sphReflect_def, SpaceForm.SphereSpace.coe_val_ofLinearIsometryEquiv]; rfl

/-- Action of `sphReflect θ` on polar coordinates: $\Psi(u, v) \mapsto \Psi(u, 2\theta - v)$. -/
@[simp, grind =]
theorem sphReflect_sphPsi (θ u v : ℝ) :
    sphReflect θ (sphPsi u v) = sphPsi u (2 * θ - v) := by
  ext i; fin_cases i <;> simp only [Nat.reduceAdd, coe_sphReflect, Fin.isValue, coe_sphPsi,
    sphPsiVec_apply_zero, sphPsiVec_apply_one, sphPsiVec_apply_two, Fin.zero_eta,
    Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [Real.cos_sub]; ring
  · rw [Real.sin_sub]; ring

/-- `sphReflect θ` fixes `sphNorthPole`. -/
@[simp, grind =]
theorem sphReflect_northPole (θ : ℝ) : sphReflect θ sphNorthPole = sphNorthPole := by
  conv_lhs => rw [← sphPsi_zero 0]
  rw [sphReflect_sphPsi, sub_zero]
  exact sphPsi_zero (2 * θ)

private lemma inner_sphIsometry_eq (T : Sphere2 ≃ᵢ Sphere2) (p q : Sphere2) :
    ⟪((T p).val : Euc3), ((T q).val : Euc3)⟫ = ⟪(p.val : Euc3), (q.val : Euc3)⟫ := by
  have h1 := SpaceForm.SphereSpace.cos_sqrt_mul_dist zero_lt_one (T p) (T q)
  have h2 := SpaceForm.SphereSpace.cos_sqrt_mul_dist zero_lt_one p q
  rw [T.dist_eq] at h1; simpa [Real.sqrt_one, one_mul] using h1.symm.trans h2

/-- Every isometry of $\mathbb{S}^2$ extends to a linear isometry equivalence of ambient
$\mathbb{R}^3$. -/
theorem exists_linearIsometryEquiv_of_sphereIsometry (T : Sphere2 ≃ᵢ Sphere2) :
    ∃ e : Euc3 ≃ₗᵢ[ℝ] Euc3, ∀ p : Sphere2, ((T p).val : Euc3) = e (p.val : Euc3) := by
  let p₀ := sphPsi (Real.pi / 2) 0; let p₁ := sphPsi (Real.pi / 2) (Real.pi / 2)
  let p₂ := sphNorthPole
  have hp₀ : (p₀.val : Euc3) = !₂[1, 0, 0] := by ext i; fin_cases i <;> simp [p₀]
  have hp₁ : (p₁.val : Euc3) = !₂[0, 1, 0] := by ext i; fin_cases i <;> simp [p₁]
  have hp₂ : (p₂.val : Euc3) = !₂[0, 0, 1] := coe_sphNorthPole
  have hAB : ⟪(p₀.val : Euc3), (p₁.val : Euc3)⟫ = 0 := by simp [hp₀, hp₁, inner_euc3]
  have hBC : ⟪(p₁.val : Euc3), (p₂.val : Euc3)⟫ = 0 := by simp [hp₁, hp₂, inner_euc3]
  have hCA : ⟪(p₂.val : Euc3), (p₀.val : Euc3)⟫ = 0 := by simp [hp₂, hp₀, inner_euc3]
  have hAB' := (inner_sphIsometry_eq T p₀ p₁).trans hAB
  have hBC' := (inner_sphIsometry_eq T p₁ p₂).trans hBC
  have hCA' := (inner_sphIsometry_eq T p₂ p₀).trans hCA
  have mk_li : ∀ {u₀ u₁ u₂ : Euc3}, ‖u₀‖ = 1 → ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      ⟪u₀, u₁⟫ = 0 → ⟪u₁, u₂⟫ = 0 → ⟪u₂, u₀⟫ = 0 → LinearIndependent ℝ ![u₀, u₁, u₂] :=
    fun {u₀ u₁ u₂} n0 n1 n2 o01 o12 o20 ↦ by
      have o10 : ⟪u₁, u₀⟫ = 0 := (real_inner_comm _ _).trans o01
      have o21 : ⟪u₂, u₁⟫ = 0 := (real_inner_comm _ _).trans o12
      have o02 : ⟪u₀, u₂⟫ = 0 := (real_inner_comm _ _).trans o20
      refine Orthonormal.linearIndependent ?_; rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j <;> simp [n0, n1, n2, o01, o12, o20, o10, o21, o02]
  have hAC' : ⟪((T p₀).val : Euc3), ((T p₂).val : Euc3)⟫ = 0 := (real_inner_comm _ _).trans hCA'
  obtain ⟨e, heA, heB, heC⟩ := InnerProductGeometry.exists_linearIsometryEquiv_of_inner_eq
    p₀.norm_val p₁.norm_val p₂.norm_val (T p₀).norm_val (T p₁).norm_val (T p₂).norm_val
    (mk_li p₀.norm_val p₁.norm_val p₂.norm_val hAB hBC hCA)
    (mk_li (T p₀).norm_val (T p₁).norm_val (T p₂).norm_val hAB' hBC' hCA')
    (hBC.trans hBC'.symm) (hCA.trans hCA'.symm) (hAB.trans hAB'.symm)
  refine ⟨e, fun p ↦ ?_⟩
  rw [euc3_orthonormal_expansion (T p₀).norm_val (T p₁).norm_val (T p₂).norm_val
      hAB' hAC' hBC' ((T p).val : Euc3),
    euc3_orthonormal_expansion (T p₀).norm_val (T p₁).norm_val (T p₂).norm_val
      hAB' hAC' hBC' (e (p.val : Euc3)),
    show ⟪((T p).val : Euc3), ((T p₀).val : Euc3)⟫ = ⟪e (p.val : Euc3), ((T p₀).val : Euc3)⟫ by
      rw [inner_sphIsometry_eq, ← heA, e.inner_map_map],
    show ⟪((T p).val : Euc3), ((T p₁).val : Euc3)⟫ = ⟪e (p.val : Euc3), ((T p₁).val : Euc3)⟫ by
      rw [inner_sphIsometry_eq, ← heB, e.inner_map_map],
    show ⟪((T p).val : Euc3), ((T p₂).val : Euc3)⟫ = ⟪e (p.val : Euc3), ((T p₂).val : Euc3)⟫ by
      rw [inner_sphIsometry_eq, ← heC, e.inner_map_map]]

/-- Every linear isometry equivalence of $\mathbb{R}^3$ preserves the Euclidean cross product up to
a sign $\varepsilon \in \{1, -1\}$. -/
theorem cross_map_of_linearIsometryEquiv (e : Euc3 ≃ₗᵢ[ℝ] Euc3) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x y : Euc3, (e x).cross (e y) = ε • e (x.cross y) := by
  let b₀ : Euc3 := !₂[1, 0, 0]; let b₁ : Euc3 := !₂[0, 1, 0]; let b₂ : Euc3 := !₂[0, 0, 1]
  let u₀ := e b₀; let u₁ := e b₁; let u₂ := e b₂
  have hn0 : ‖u₀‖ = 1 := by
    rw [e.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euc3]; simp [b₀]
  have hn1 : ‖u₁‖ = 1 := by
    rw [e.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euc3]; simp [b₁]
  have hn2 : ‖u₂‖ = 1 := by
    rw [e.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euc3]; simp [b₂]
  have h01 : ⟪u₀, u₁⟫ = 0 := by rw [e.inner_map_map]; simp [b₀, b₁, inner_euc3]
  have h02 : ⟪u₀, u₂⟫ = 0 := by rw [e.inner_map_map]; simp [b₀, b₂, inner_euc3]
  have h12 : ⟪u₁, u₂⟫ = 0 := by rw [e.inner_map_map]; simp [b₁, b₂, inner_euc3]
  set ε : ℝ := ⟪u₀.cross u₁, u₂⟫
  have hc01 : u₀.cross u₁ = ε • u₂ := by
    have h := euc3_orthonormal_expansion hn0 hn1 hn2 h01 h02 h12 (u₀.cross u₁)
    rwa [(real_inner_comm _ _).trans (EuclideanSpace.inner_self_cross u₀ u₁),
      (real_inner_comm _ _).trans (EuclideanSpace.inner_cross_self u₀ u₁),
      zero_smul, zero_smul, zero_add, zero_add] at h
  have hε_sq : ε ^ 2 = 1 := by
    have h1 : ‖u₀.cross u₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_cross, hn0, hn1, h01]; norm_num
    have h2 : ‖ε • u₂‖ ^ 2 = ε ^ 2 := by rw [norm_smul, hn2, mul_one, Real.norm_eq_abs, sq_abs]
    rw [← hc01, h1] at h2; exact h2.symm
  have hc12 : u₁.cross u₂ = ε • u₀ := by
    have ht : ⟪u₁.cross u₂, u₀⟫ = ε := by
      dsimp only [ε]; simp only [inner_euc3, cross_euc3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    have h := euc3_orthonormal_expansion hn0 hn1 hn2 h01 h02 h12 (u₁.cross u₂)
    rwa [(real_inner_comm _ _).trans (EuclideanSpace.inner_self_cross u₁ u₂),
      (real_inner_comm _ _).trans (EuclideanSpace.inner_cross_self u₁ u₂),
      zero_smul, add_zero, zero_smul, add_zero, ht] at h
  have hc20 : u₂.cross u₀ = ε • u₁ := by
    have ht : ⟪u₂.cross u₀, u₁⟫ = ε := by
      dsimp only [ε]; simp only [inner_euc3, cross_euc3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    have h := euc3_orthonormal_expansion hn0 hn1 hn2 h01 h02 h12 (u₂.cross u₀)
    rwa [(real_inner_comm _ _).trans (EuclideanSpace.inner_self_cross u₂ u₀),
      (real_inner_comm _ _).trans (EuclideanSpace.inner_cross_self u₂ u₀),
      zero_smul, zero_add, zero_smul, add_zero, ht] at h
  have hc01' : (e b₀).cross (e b₁) = ε • e b₂ := hc01
  have hc12' : (e b₁).cross (e b₂) = ε • e b₀ := hc12
  have hc20' : (e b₂).cross (e b₀) = ε • e b₁ := hc20
  have ha01 : (e b₁).cross (e b₀) = -(ε • e b₂) := by rw [EuclideanSpace.cross_anticomm, hc01']
  have ha02 : (e b₀).cross (e b₂) = -(ε • e b₁) := by rw [EuclideanSpace.cross_anticomm, hc20']
  have ha12 : (e b₂).cross (e b₁) = -(ε • e b₀) := by rw [EuclideanSpace.cross_anticomm, hc12']
  refine ⟨ε, sq_eq_one_iff.mp hε_sq, fun x y ↦ ?_⟩
  have hdecomp : ∀ w : Euc3, w = w 0 • b₀ + w 1 • b₁ + w 2 • b₂ :=
    fun w ↦ by ext i; fin_cases i <;> simp [b₀, b₁, b₂]
  conv_lhs => rw [hdecomp x, hdecomp y]
  conv_rhs => rw [hdecomp (x.cross y), cross_euc3]
  simp only [map_add, map_smul, EuclideanSpace.cross_add_left, EuclideanSpace.cross_add_right,
    EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self,
    smul_zero, ha01, ha02, ha12, hc01', hc12', hc20',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  module

private lemma deriv_comp_linearIsometryEquiv (e : Euc3 ≃ₗᵢ[ℝ] Euc3) (f : ℝ → Euc3) (t : ℝ) :
    deriv (fun s ↦ e (f s)) t = e (deriv f t) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
  · have hnf : ¬ DifferentiableAt ℝ (fun s ↦ e (f s)) t := fun h ↦ hf <| by
      have h1 : f = fun s ↦ e.symm (e (f s)) := funext fun s ↦ (e.symm_apply_apply (f s)).symm
      rw [h1]; exact e.symm.toContinuousLinearMap.differentiableAt.comp t h
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnf, map_zero]

private lemma contDiffAt_comp_linearIsometryEquiv (e : Euc3 ≃ₗᵢ[ℝ] Euc3) (f : ℝ → Euc3) (t : ℝ) :
    ContDiffAt ℝ 2 (fun s ↦ e (f s)) t ↔ ContDiffAt ℝ 2 f t := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.toContinuousLinearMap.contDiff.contDiffAt.comp t h⟩
  have h1 : f = fun s ↦ e.symm (e (f s)) := funext fun s ↦ (e.symm_apply_apply (f s)).symm
  rw [h1]; exact e.symm.toContinuousLinearMap.contDiff.contDiffAt.comp t h

/-- Transformation of `sphSpeed`, `sphNormal`, and `sphCurvature` under a spherical isometry
represented by an orthogonal map $e : \mathbb{R}^3 \simeq_{\mathrm{li}} \mathbb{R}^3$ with
cross-product sign $\varepsilon$. -/
theorem sphNormal_and_curvature_comp_linearIsometry (T : Sphere2 ≃ᵢ Sphere2)
    (e : Euc3 ≃ₗᵢ[ℝ] Euc3) (he : ∀ p : Sphere2, ((T p).val : Euc3) = e (p.val : Euc3))
    (ε : ℝ) (hcross : ∀ x y : Euc3, (e x).cross (e y) = ε • e (x.cross y))
    (γ : ℝ → Sphere2) (t : ℝ) :
    sphSpeed (T ∘ γ) t = sphSpeed γ t ∧
      sphNormal (T ∘ γ) t = ε • e (sphNormal γ t) ∧
      sphCurvature (T ∘ γ) t = ε * sphCurvature γ t := by
  have hspd : sphSpeed (T ∘ γ) t = sphSpeed γ t := by
    simp only [sphSpeed_def, Function.comp_apply, he]
    rw [deriv_comp_linearIsometryEquiv, e.norm_map]
  have hn : sphNormal (T ∘ γ) t = ε • e (sphNormal γ t) := by
    simp only [sphNormal_def, Function.comp_apply, he, hspd]
    rw [deriv_comp_linearIsometryEquiv, hcross, map_smul, smul_comm]
  have hcurv : sphCurvature (T ∘ γ) t = ε * sphCurvature γ t := by
    simp only [sphCurvature_def, Function.comp_apply, he, hn, hspd]
    have hd1 : (deriv fun s ↦ e (γ s).val.1) = fun s ↦ e (deriv (fun τ ↦ (γ τ).val.1) s) :=
      funext fun s ↦ deriv_comp_linearIsometryEquiv e (fun τ ↦ (γ τ).val.1) s
    rw [hd1, deriv_comp_linearIsometryEquiv, real_inner_smul_right, e.inner_map_map]; ring
  exact ⟨hspd, hn, hcurv⟩

private lemma sphIsometry_data (T : Sphere2 ≃ᵢ Sphere2) (hTN : T sphNorthPole = sphNorthPole) :
    ∃ (e : Euc3 ≃ₗᵢ[ℝ] Euc3) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ p : Sphere2, ((T p).val : Euc3) = e (p.val : Euc3)) ∧
      e (sphNorthPole.val : Euc3) = (sphNorthPole.val : Euc3) ∧
      T (-sphNorthPole) = -sphNorthPole ∧
      ∀ x y : Euc3, (e x).cross (e y) = ε • e (x.cross y) :=
  let ⟨e, he⟩ := exists_linearIsometryEquiv_of_sphereIsometry T
  let ⟨ε, hε, hcross⟩ := cross_map_of_linearIsometryEquiv e
  have heN : e (sphNorthPole.val : Euc3) = (sphNorthPole.val : Euc3) := by
    rw [← he sphNorthPole, hTN]
  have hT_negN : T (-sphNorthPole) = -sphNorthPole := by
    ext i; change ((T (-sphNorthPole)).val : Euc3) i = ((-sphNorthPole).val : Euc3) i
    rw [he, SpaceForm.SphereSpace.coe_val_neg, map_neg, heN]
  ⟨e, ε, hε, he, heN, hT_negN, hcross⟩

private lemma sphIsometry_poles_iff (T : Sphere2 ≃ᵢ Sphere2)
    (hTN : T sphNorthPole = sphNorthPole) (hT_negN : T (-sphNorthPole) = -sphNorthPole)
    (p : Sphere2) :
    (T p ≠ sphNorthPole ∧ T p ≠ -sphNorthPole) ↔ (p ≠ sphNorthPole ∧ p ≠ -sphNorthPole) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun h ↦ h1 ?_, fun h ↦ h2 ?_⟩
  · rw [h, hTN]
  · rw [h, hT_negN]
  · exact T.injective (h.trans hTN.symm)
  · exact T.injective (h.trans hT_negN.symm)

/-- Any isometry of $\mathbb{S}^2$ fixing `sphNorthPole` preserves distance to `sphNorthPole`. -/
theorem dist_sphIsometry_northPole (T : Sphere2 ≃ᵢ Sphere2)
    (hTN : T sphNorthPole = sphNorthPole) (p : Sphere2) :
    dist (T p) sphNorthPole = dist p sphNorthPole := by conv_lhs => rw [← hTN, T.dist_eq]

/-- Every isometry of $\mathbb{S}^2$ preserves curve speed `sphSpeed`. -/
theorem sphSpeed_comp_sphIsometry (T : Sphere2 ≃ᵢ Sphere2) (γ : ℝ → Sphere2) (t : ℝ) :
    sphSpeed (T ∘ γ) t = sphSpeed γ t :=
  let ⟨e, he⟩ := exists_linearIsometryEquiv_of_sphereIsometry T
  let ⟨ε, _, hcross⟩ := cross_map_of_linearIsometryEquiv e
  (sphNormal_and_curvature_comp_linearIsometry T e he ε hcross γ t).1

/-- Every isometry of $\mathbb{S}^2$ fixing `sphNorthPole` preserves `sphEnergy`. -/
theorem sphEnergy_comp_sphIsometry (T : Sphere2 ≃ᵢ Sphere2)
    (hTN : T sphNorthPole = sphNorthPole) (α : ℝ) (γ : ℝ → Sphere2) (a b : ℝ) :
    sphEnergy α (T ∘ γ) a b = sphEnergy α γ a b := by
  simp only [sphEnergy_def, Function.comp_apply, dist_sphIsometry_northPole T hTN,
    sphSpeed_comp_sphIsometry]

/-- Every isometry of $\mathbb{S}^2$ fixing `sphNorthPole` preserves `IsSphericalStationaryOn`. -/
theorem isSphericalStationaryOn_comp_sphIsometry (T : Sphere2 ≃ᵢ Sphere2)
    (hTN : T sphNorthPole = sphNorthPole) (α : ℝ) (γ : ℝ → Sphere2) (a b : ℝ) :
    IsSphericalStationaryOn α (T ∘ γ) a b ↔ IsSphericalStationaryOn α γ a b := by
  obtain ⟨e, ε, hε, he, heN, hT_negN, hcross⟩ := sphIsometry_data T hTN
  have hxi : ∀ t : ℝ, sphRayTangent (T (γ t)) = e (sphRayTangent (γ t)) := fun t ↦ by
    have hin : ⟪(γ t).val.1, (sphNorthPole.val : Euc3)⟫ =
        ⟪e (γ t).val.1, (sphNorthPole.val : Euc3)⟫ := by conv_rhs => rw [← heN, e.inner_map_map]
    rw [sphRayTangent_def, sphRayTangent_def, dist_sphIsometry_northPole T hTN, he, hin,
      map_smul, map_sub, map_smul, heN]
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  rw [isSphericalStationaryOn_iff_curvature, isSphericalStationaryOn_iff_curvature]
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun t _ ↦
    sphIsometry_poles_iff T hTN hT_negN (γ t))
    (and_congr (forall₂_congr fun t _ ↦ by
      simp only [Function.comp_apply, he]
      exact contDiffAt_comp_linearIsometryEquiv e (fun s ↦ (γ s).val.1) t)
    (and_congr (forall₂_congr fun t _ ↦ by simp [sphSpeed_comp_sphIsometry])
    (forall₂_congr fun t _ ↦ ?_))))
  obtain ⟨_, hn, hcurv⟩ := sphNormal_and_curvature_comp_linearIsometry T e he ε hcross γ t
  simp only [Function.comp_apply, hcurv, hn, hxi, real_inner_smul_left, e.inner_map_map,
    dist_sphIsometry_northPole T hTN]
  rw [show α * (ε * ⟪sphNormal γ t, sphRayTangent (γ t)⟫) / dist (γ t) sphNorthPole =
      ε * (α * ⟪sphNormal γ t, sphRayTangent (γ t)⟫ / dist (γ t) sphNorthPole) by ring]
  exact mul_right_inj' hε_ne

/-- Every isometry of $\mathbb{S}^2$ fixing `sphNorthPole` preserves `IsSphericalStationary`. -/
theorem isSphericalStationary_comp_sphIsometry (T : Sphere2 ≃ᵢ Sphere2)
    (hTN : T sphNorthPole = sphNorthPole) (α : ℝ) (γ : ℝ → Sphere2) (I : Set ℝ) :
    IsSphericalStationary α (T ∘ γ) I ↔ IsSphericalStationary α γ I := by
  obtain ⟨e, -, -, he, -, hT_negN, -⟩ := sphIsometry_data T hTN
  rw [isSphericalStationary_def, isSphericalStationary_def]
  exact and_congr (forall₂_congr fun t _ ↦ sphIsometry_poles_iff T hTN hT_negN (γ t))
    (and_congr (forall₂_congr fun t _ ↦ by
      simp only [Function.comp_apply, he]
      exact contDiffAt_comp_linearIsometryEquiv e (fun s ↦ (γ s).val.1) t)
    (and_congr (forall₂_congr fun t _ ↦ by simp [sphSpeed_comp_sphIsometry])
      (forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        isSphericalStationaryOn_comp_sphIsometry T hTN α γ a b)))

/-- Summary theorem: any isometry of $\mathbb{S}^2$ fixing `sphNorthPole` preserves distance to
`sphNorthPole`, speed, energy, and $\alpha$-stationarity. -/
theorem sphIsometry_fixing_northPole_preserves_stationary
    (T : Sphere2 ≃ᵢ Sphere2) (hTN : T sphNorthPole = sphNorthPole) :
    (∀ p : Sphere2, dist (T p) sphNorthPole = dist p sphNorthPole) ∧
    (∀ (γ : ℝ → Sphere2) (t : ℝ), sphSpeed (T ∘ γ) t = sphSpeed γ t) ∧
    (∀ (α : ℝ) (γ : ℝ → Sphere2) (a b : ℝ), sphEnergy α (T ∘ γ) a b = sphEnergy α γ a b) ∧
    (∀ (α : ℝ) (γ : ℝ → Sphere2) (a b : ℝ),
      IsSphericalStationaryOn α (T ∘ γ) a b ↔ IsSphericalStationaryOn α γ a b) ∧
    (∀ (α : ℝ) (γ : ℝ → Sphere2) (I : Set ℝ),
      IsSphericalStationary α (T ∘ γ) I ↔ IsSphericalStationary α γ I) :=
  ⟨dist_sphIsometry_northPole T hTN, sphSpeed_comp_sphIsometry T,
    sphEnergy_comp_sphIsometry T hTN, isSphericalStationaryOn_comp_sphIsometry T hTN,
    isSphericalStationary_comp_sphIsometry T hTN⟩

/-- Rotations around the $z$-axis preserve $\alpha$-stationary curves in $\mathbb{S}^2$. -/
theorem sphRotate_preserves_stationary (θ α : ℝ) (γ : ℝ → Sphere2) (I : Set ℝ) :
    IsSphericalStationary α (sphRotate θ ∘ γ) I ↔ IsSphericalStationary α γ I :=
  isSphericalStationary_comp_sphIsometry (sphRotate θ) (sphRotate_northPole θ) α γ I

/-- Reflections across planes containing the $z$-axis preserve $\alpha$-stationary curves in
$\mathbb{S}^2$. -/
theorem sphReflect_preserves_stationary (θ α : ℝ) (γ : ℝ → Sphere2) (I : Set ℝ) :
    IsSphericalStationary α (sphReflect θ ∘ γ) I ↔ IsSphericalStationary α γ I :=
  isSphericalStationary_comp_sphIsometry (sphReflect θ) (sphReflect_northPole θ) α γ I

end Papers.arxiv_2510_00544
