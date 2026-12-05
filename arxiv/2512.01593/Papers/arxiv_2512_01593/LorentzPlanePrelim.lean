module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın, Nursemin Çavdar,
   Mahmut Ergüt, "Constant curvature curves in dual affine and dual Lorentz-Minkowski planes",
   arXiv:2512.01593, https://arxiv.org/abs/2512.01593. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_01593.DualPlaneCalculus
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lorentz-Minkowski Plane Preliminaries ($\mathbb{L}^2$)

Classical differential geometry of the 2-dimensional Lorentz-Minkowski plane
$\mathbb{L}^2 = (\mathbb{R}^2, dx^2 - dy^2)$ (`Fin 2 → ℝ` equipped with
`LinearMap.BilinForm.minkowskiFinTwoBilin`), bridged to `TauCeti.minkowskiNormSq` and
`TauCeti.Manifold.minkowskiMetric2`.

## Source correspondence

* `dualcurves.tex`: Section 2, Lorentz-Minkowski plane
  preliminaries (lines 123--152).

## Formalization Notes

* Line 123 prints $\langle \vec{u}, \vec{u}\rangle > 0$ for timelike vectors; we use the standard
  convention $\langle \vec{u}, \vec{u}\rangle < 0$ matching `TauCeti.Manifold.IsTimelikeVector`
  and Section 4.
* Orthogonality (`line 133`) requires $\vec{v} \neq 0$ for the spacelike/timelike swap.
-/

@[expose] public section

open Set
open scoped Manifold Matrix Topology

namespace Papers.arxiv_2512_01593

/-! ### 1. Lorentz-Minkowski Inner Product and Bridges to `TauCeti` -/

/-- Lorentz-Minkowski inner product `⟨u, v⟩ = u₀ v₀ - u₁ v₁` on `Fin 2 → ℝ`. -/
def lorentzInner (u v : Fin 2 → ℝ) : ℝ := LinearMap.BilinForm.minkowskiFinTwoBilin u v
theorem lorentzInner_def (u v : Fin 2 → ℝ) :
    lorentzInner u v = LinearMap.BilinForm.minkowskiFinTwoBilin u v := rfl
theorem lorentzInner_apply (u v : Fin 2 → ℝ) :
    lorentzInner u v = u 0 * v 0 - u 1 * v 1 := rfl
theorem lorentzInner_comm (u v : Fin 2 → ℝ) : lorentzInner u v = lorentzInner v u := by
  simp only [lorentzInner_apply, mul_comm]
theorem lorentzInner_add_left (u₁ u₂ v : Fin 2 → ℝ) :
    lorentzInner (u₁ + u₂) v = lorentzInner u₁ v + lorentzInner u₂ v := by
  simp only [lorentzInner_apply, Pi.add_apply]; ring
theorem lorentzInner_add_right (u v₁ v₂ : Fin 2 → ℝ) :
    lorentzInner u (v₁ + v₂) = lorentzInner u v₁ + lorentzInner u v₂ := by
  simp only [lorentzInner_apply, Pi.add_apply]; ring
theorem lorentzInner_sub_left (u₁ u₂ v : Fin 2 → ℝ) :
    lorentzInner (u₁ - u₂) v = lorentzInner u₁ v - lorentzInner u₂ v := by
  simp only [lorentzInner_apply, Pi.sub_apply]; ring
theorem lorentzInner_sub_right (u v₁ v₂ : Fin 2 → ℝ) :
    lorentzInner u (v₁ - v₂) = lorentzInner u v₁ - lorentzInner u v₂ := by
  simp only [lorentzInner_apply, Pi.sub_apply]; ring
@[simp] theorem lorentzInner_neg_left (u v : Fin 2 → ℝ) :
    lorentzInner (-u) v = -lorentzInner u v := by simp [lorentzInner_apply]; ring
@[simp] theorem lorentzInner_neg_right (u v : Fin 2 → ℝ) :
    lorentzInner u (-v) = -lorentzInner u v := by simp [lorentzInner_apply]; ring
@[simp] theorem lorentzInner_smul_left (c : ℝ) (u v : Fin 2 → ℝ) :
    lorentzInner (c • u) v = c * lorentzInner u v := by simp [lorentzInner_apply]; ring
@[simp] theorem lorentzInner_smul_right (c : ℝ) (u v : Fin 2 → ℝ) :
    lorentzInner u (c • v) = c * lorentzInner u v := by simp [lorentzInner_apply]; ring
@[simp] theorem lorentzInner_zero_left (v : Fin 2 → ℝ) : lorentzInner 0 v = 0 := by
  simp [lorentzInner_apply]
@[simp] theorem lorentzInner_zero_right (u : Fin 2 → ℝ) : lorentzInner u 0 = 0 := by
  simp [lorentzInner_apply]

/-- Product rule for `lorentzInner` of differentiable curves. -/
theorem hasDerivAt_lorentzInner {u v : ℝ → Fin 2 → ℝ} {u' v' : Fin 2 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ lorentzInner (u s) (v s))
      (lorentzInner u' (v t) + lorentzInner (u t) v') t := by
  have hp := fun (w : ℝ → Fin 2 → ℝ) {w' : Fin 2 → ℝ} (hw : HasDerivAt w w' t) (i : Fin 2) ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hw
  refine (((hp u hu 0).mul (hp v hv 0)).sub ((hp u hu 1).mul (hp v hv 1))).congr_deriv ?_
  simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, lorentzInner_apply]; ring

/-- If `lorentzInner (u s) (u s)` is locally constant near `t`, then `⟨u t, u'⟩ = 0`. -/
theorem lorentzInner_eq_zero_of_const_normSq {u : ℝ → Fin 2 → ℝ} {u' : Fin 2 → ℝ} {c t : ℝ}
    (hu : HasDerivAt u u' t) (hc : ∀ᶠ s in 𝓝 t, lorentzInner (u s) (u s) = c) :
    lorentzInner (u t) u' = 0 := by
  have hd : HasDerivAt (fun s ↦ lorentzInner (u s) (u s)) (2 * lorentzInner (u t) u') t :=
    (hasDerivAt_lorentzInner hu hu).congr_deriv (by rw [lorentzInner_comm u' (u t), two_mul])
  linarith [hd.unique ((hasDerivAt_const t c).congr_of_eventuallyEq hc)]

/-- Continuous `ℝ`-linear equivalence `Fin 2 → ℝ ≃L[ℝ] ℝ × ℝ`. -/
noncomputable def finTwoEquivProd : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd]

@[simp] theorem finTwoEquivProd_apply (v : Fin 2 → ℝ) : finTwoEquivProd v = (v 0, v 1) := rfl
@[simp] theorem finTwoEquivProd_symm_apply (p : ℝ × ℝ) : finTwoEquivProd.symm p = ![p.1, p.2] := rfl

/-- Bridge between `lorentzInner v v` and `TauCeti.minkowskiNormSq`. -/
theorem lorentzInner_self_eq_minkowskiNormSq (v : Fin 2 → ℝ) :
    lorentzInner v v = TauCeti.minkowskiNormSq (finTwoEquivProd v) := by
  rw [TauCeti.minkowskiNormSq_def, finTwoEquivProd_apply, Real.norm_eq_abs, sq_abs,
    lorentzInner_apply, sq, sq]

/-- Bridge between `lorentzInner` and `TauCeti.Manifold.minkowskiMetric2`. -/
theorem lorentzInner_eq_minkowskiMetric2 (x : ℝ × ℝ) (u v : Fin 2 → ℝ) :
    lorentzInner u v =
      TauCeti.Manifold.minkowskiMetric2 x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (finTwoEquivProd u))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (finTwoEquivProd v)) := by
  rw [TauCeti.Manifold.minkowskiMetric2_apply, lorentzInner_apply]; rfl

/-! ### 2. Causal Character, Orthogonality, and Orthonormal Frame Expansion -/

/-- A vector `v` in $\mathbb{L}^2$ is spacelike if `⟨v, v⟩ > 0`. -/
def IsSpacelikeVec (v : Fin 2 → ℝ) : Prop := 0 < lorentzInner v v

/-- A vector `v` in $\mathbb{L}^2$ is timelike if `⟨v, v⟩ < 0`. -/
def IsTimelikeVec (v : Fin 2 → ℝ) : Prop := lorentzInner v v < 0

/-- A vector `v` in $\mathbb{L}^2$ is lightlike if `⟨v, v⟩ = 0` and `v ≠ 0`. -/
def IsLightlikeVec (v : Fin 2 → ℝ) : Prop := lorentzInner v v = 0 ∧ v ≠ 0

@[simp] theorem isSpacelikeVec_iff (v : Fin 2 → ℝ) : IsSpacelikeVec v ↔ 0 < lorentzInner v v :=
  Iff.rfl
@[simp] theorem isTimelikeVec_iff (v : Fin 2 → ℝ) : IsTimelikeVec v ↔ lorentzInner v v < 0 :=
  Iff.rfl
@[simp] theorem isLightlikeVec_iff (v : Fin 2 → ℝ) :
    IsLightlikeVec v ↔ lorentzInner v v = 0 ∧ v ≠ 0 := Iff.rfl

theorem IsSpacelikeVec.ne_zero {v : Fin 2 → ℝ} (hv : IsSpacelikeVec v) : v ≠ 0 := by
  rintro rfl; simp only [isSpacelikeVec_iff, lorentzInner_zero_left, lt_self_iff_false] at hv
theorem IsTimelikeVec.ne_zero {v : Fin 2 → ℝ} (hv : IsTimelikeVec v) : v ≠ 0 := by
  rintro rfl; simp only [isTimelikeVec_iff, lorentzInner_zero_left, lt_self_iff_false] at hv
theorem IsLightlikeVec.ne_zero {v : Fin 2 → ℝ} (hv : IsLightlikeVec v) : v ≠ 0 := hv.2

/-- Causal trichotomy for nonzero vectors in $\mathbb{L}^2$. -/
theorem causal_trichotomy_of_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    IsSpacelikeVec v ∨ IsTimelikeVec v ∨ IsLightlikeVec v := by
  rcases lt_trichotomy (lorentzInner v v) 0 with h | h | h
  exacts [Or.inr (Or.inl h), Or.inr (Or.inr ⟨h, hv⟩), Or.inl h]

theorem isSpacelikeVec_smul_iff {c : ℝ} (hc : c ≠ 0) (v : Fin 2 → ℝ) :
    IsSpacelikeVec (c • v) ↔ IsSpacelikeVec v := by
  simp only [isSpacelikeVec_iff, lorentzInner_smul_left, lorentzInner_smul_right, ← mul_assoc]
  exact mul_pos_iff_of_pos_left (mul_self_pos.mpr hc)

theorem isTimelikeVec_smul_iff {c : ℝ} (hc : c ≠ 0) (v : Fin 2 → ℝ) :
    IsTimelikeVec (c • v) ↔ IsTimelikeVec v := by
  simp only [isTimelikeVec_iff, lorentzInner_smul_left, lorentzInner_smul_right, ← mul_assoc]
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc2 h⟩

theorem isLightlikeVec_smul_iff {c : ℝ} (hc : c ≠ 0) (v : Fin 2 → ℝ) :
    IsLightlikeVec (c • v) ↔ IsLightlikeVec v := by
  simp only [isLightlikeVec_iff, lorentzInner_smul_left, lorentzInner_smul_right, ← mul_assoc,
    mul_eq_zero, hc, false_or, ne_eq, smul_eq_zero]

/-- Bridge between `IsSpacelikeVec` and `TauCeti.Manifold.IsSpacelikeVector`. -/
theorem isSpacelikeVec_iff_isSpacelikeVector (x : ℝ × ℝ) (v : Fin 2 → ℝ) :
    IsSpacelikeVec v ↔
      TauCeti.Manifold.IsSpacelikeVector TauCeti.Manifold.minkowskiMetric2 x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (finTwoEquivProd v)) := by
  rw [isSpacelikeVec_iff, TauCeti.Manifold.isSpacelikeVector_iff, lorentzInner_eq_minkowskiMetric2]

/-- Bridge between `IsTimelikeVec` and `TauCeti.Manifold.IsTimelikeVector`. -/
theorem isTimelikeVec_iff_isTimelikeVector (x : ℝ × ℝ) (v : Fin 2 → ℝ) :
    IsTimelikeVec v ↔
      TauCeti.Manifold.IsTimelikeVector TauCeti.Manifold.minkowskiMetric2 x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (finTwoEquivProd v)) := by
  rw [isTimelikeVec_iff, TauCeti.Manifold.isTimelikeVector_iff, lorentzInner_eq_minkowskiMetric2]

/-- Bridge between `IsLightlikeVec` and `TauCeti.Manifold.IsLightlikeVector`. -/
theorem isLightlikeVec_iff_isLightlikeVector (x : ℝ × ℝ) (v : Fin 2 → ℝ) :
    IsLightlikeVec v ↔
      TauCeti.Manifold.IsLightlikeVector TauCeti.Manifold.minkowskiMetric2 x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (finTwoEquivProd v)) := by
  rw [isLightlikeVec_iff, TauCeti.Manifold.isLightlikeVector_iff,
    ← lorentzInner_eq_minkowskiMetric2]
  refine and_congr_right fun _ ↦ ⟨fun h hv ↦ h ?_, fun h hv ↦ h (by rw [hv, map_zero, map_zero])⟩
  exact finTwoEquivProd.injective
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective (by simpa using hv))

/-- Lagrange identity in $\mathbb{L}^2$: `(det2 u v)^2 = -⟨u, u⟩⟨v, v⟩ + ⟨u, v⟩^2`. -/
theorem lorentz_lagrange_id (u v : Fin 2 → ℝ) :
    det2 u v ^ 2 = -(lorentzInner u u) * lorentzInner v v + lorentzInner u v ^ 2 := by
  simp only [det2_apply, lorentzInner_apply]; ring

private lemma neg_mul_pos_of_lorentzInner_eq_zero {u v : Fin 2 → ℝ}
    (hu : lorentzInner u u ≠ 0) (huv : lorentzInner u v = 0) (hv : v ≠ 0) :
    0 < -(lorentzInner u u) * lorentzInner v v := by
  have hlag := lorentz_lagrange_id u v
  rw [huv, zero_pow two_ne_zero, add_zero] at hlag
  have hdet0 : det2 u v ≠ 0 := fun hd ↦ by
    simp only [det2_apply, lorentzInner_apply] at hd huv hu
    have hv0 : v 0 = 0 := (mul_eq_zero.mp (by
      linear_combination u 0 * huv + u 1 * hd : (u 0 * u 0 - u 1 * u 1) * v 0 = 0)).resolve_left hu
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (by
      linear_combination u 0 * hd + u 1 * huv : (u 0 * u 0 - u 1 * u 1) * v 1 = 0)).resolve_left hu
    exact hv (by ext i; fin_cases i <;> dsimp <;> assumption)
  rw [← hlag]; exact sq_pos_of_ne_zero hdet0

/-- Nonzero vector orthogonal to a spacelike vector is timelike. -/
theorem IsSpacelikeVec.isTimelikeVec_of_lorentzInner_eq_zero {u v : Fin 2 → ℝ}
    (hu : IsSpacelikeVec u) (huv : lorentzInner u v = 0) (hv : v ≠ 0) : IsTimelikeVec v := by
  have hp := neg_mul_pos_of_lorentzInner_eq_zero hu.ne' huv hv
  rw [isTimelikeVec_iff]; nlinarith [(isSpacelikeVec_iff u).mp hu]

/-- Any vector orthogonal to a timelike vector satisfies `0 ≤ ⟨v, v⟩`. -/
theorem IsTimelikeVec.nonneg_of_lorentzInner_eq_zero {u v : Fin 2 → ℝ}
    (hu : IsTimelikeVec u) (huv : lorentzInner u v = 0) : 0 ≤ lorentzInner v v := by
  have hlag := lorentz_lagrange_id u v
  rw [huv, zero_pow two_ne_zero, add_zero] at hlag
  exact nonneg_of_mul_nonneg_right (hlag ▸ sq_nonneg (det2 u v)) (neg_pos.mpr hu)

/-- Nonzero vector orthogonal to a timelike vector is spacelike. -/
theorem IsTimelikeVec.isSpacelikeVec_of_lorentzInner_eq_zero {u v : Fin 2 → ℝ}
    (hu : IsTimelikeVec u) (huv : lorentzInner u v = 0) (hv : v ≠ 0) : IsSpacelikeVec v := by
  have hp := neg_mul_pos_of_lorentzInner_eq_zero hu.ne huv hv
  rw [isSpacelikeVec_iff]; nlinarith [(isTimelikeVec_iff u).mp hu]

/-- Any vector orthogonal to a lightlike vector is collinear with it. -/
theorem IsLightlikeVec.collinear_of_lorentzInner_eq_zero {u v : Fin 2 → ℝ}
    (hu : IsLightlikeVec u) (huv : lorentzInner u v = 0) : ∃ c : ℝ, v = c • u := by
  have hlag := lorentz_lagrange_id u v
  rw [hu.1, neg_zero, zero_mul, huv, zero_pow two_ne_zero, add_zero] at hlag
  have hdet : det2 u v = 0 := eq_zero_of_pow_eq_zero hlag
  simp only [det2_apply, lorentzInner_apply] at hdet huv
  have hu0 : u 0 ≠ 0 := fun h0 ↦ by
    have hh := hu.1; rw [lorentzInner_apply, h0, zero_mul, zero_sub, neg_eq_zero] at hh
    exact hu.2 (by ext i; fin_cases i <;> dsimp <;> simp [h0, mul_self_eq_zero.mp hh])
  refine ⟨v 0 / u 0, ?_⟩
  ext i; fin_cases i <;> dsimp
  · exact (div_mul_cancel₀ (v 0) hu0).symm
  · have hmul : u 0 * v 1 = v 0 * u 1 := by linarith
    rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_left₀ _ hu0]

/-- Nonzero vector orthogonal to a lightlike vector is lightlike. -/
theorem IsLightlikeVec.isLightlikeVec_of_lorentzInner_eq_zero {u v : Fin 2 → ℝ}
    (hu : IsLightlikeVec u) (huv : lorentzInner u v = 0) (hv : v ≠ 0) : IsLightlikeVec v := by
  obtain ⟨c, rfl⟩ := hu.collinear_of_lorentzInner_eq_zero huv
  exact (isLightlikeVec_smul_iff (fun h0 ↦ hv (by rw [h0, zero_smul])) u).mpr hu

/-- Canonical Lorentz-orthogonal companion `![v 1, v 0]` of `v : Fin 2 → ℝ`. -/
def lorentzOrthoUnit (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![v 1, v 0]
theorem lorentzOrthoUnit_apply (v : Fin 2 → ℝ) : lorentzOrthoUnit v = ![v 1, v 0] := rfl
@[simp] theorem lorentzOrthoUnit_lorentzOrthoUnit (v : Fin 2 → ℝ) :
    lorentzOrthoUnit (lorentzOrthoUnit v) = v := by ext i; fin_cases i <;> rfl
@[simp] theorem lorentzInner_self_lorentzOrthoUnit (v : Fin 2 → ℝ) :
    lorentzInner v (lorentzOrthoUnit v) = 0 := by
  simp [lorentzInner_apply, lorentzOrthoUnit_apply]; ring
@[simp] theorem lorentzInner_lorentzOrthoUnit (v : Fin 2 → ℝ) :
    lorentzInner (lorentzOrthoUnit v) (lorentzOrthoUnit v) = -lorentzInner v v := by
  simp [lorentzInner_apply, lorentzOrthoUnit_apply]

/-- Orthonormal frame expansion in $\mathbb{L}^2$ when `⟨u, u⟩ = δ`, `⟨w, w⟩ = -δ`, `⟨u, w⟩ = 0`. -/
theorem lorentz_orthonormal_expansion {u w : Fin 2 → ℝ} {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hu : lorentzInner u u = δ) (hw : lorentzInner w w = -δ) (huw : lorentzInner u w = 0)
    (z : Fin 2 → ℝ) : z = (δ * lorentzInner z u) • u + (-δ * lorentzInner z w) • w := by
  have hdet2 : det2 u w ^ 2 = 1 := by
    rw [lorentz_lagrange_id, hu, hw, huw]; rcases hδ with rfl | rfl <;> norm_num
  have hdet0 : det2 u w ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hdet2; exact zero_ne_one hdet2
  set r : Fin 2 → ℝ := z - ((δ * lorentzInner z u) • u + (-δ * lorentzInner z w) • w)
  have hru : lorentzInner r u = 0 := by
    simp only [r, lorentzInner_sub_left, lorentzInner_add_left, lorentzInner_smul_left, hu,
      lorentzInner_comm w u, huw]; rcases hδ with rfl | rfl <;> ring
  have hrw : lorentzInner r w = 0 := by
    simp only [r, lorentzInner_sub_left, lorentzInner_add_left, lorentzInner_smul_left, hw, huw]
    rcases hδ with rfl | rfl <;> ring
  have hr0 : r = 0 := by
    simp only [lorentzInner_apply] at hru hrw
    have h0 : det2 u w * r 0 = 0 := by rw [det2_apply]; linear_combination w 1 * hru - u 1 * hrw
    have h1 : det2 u w * r 1 = 0 := by rw [det2_apply]; linear_combination w 0 * hru - u 0 * hrw
    ext i; fin_cases i <;> dsimp
    exacts [(mul_eq_zero.mp h0).resolve_left hdet0, (mul_eq_zero.mp h1).resolve_left hdet0]
  exact sub_eq_zero.mp hr0

/-! ### 3. Lorentzian Isometries and Four-Type Classification -/

/-- The Lorentzian metric matrix `diag(1, -1)`. -/
def lorentzMetricMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
theorem lorentzMetricMat_def : lorentzMetricMat = Matrix.diagonal ![1, -1] := rfl
@[simp] theorem lorentzMetricMat_apply (i j : Fin 2) :
    lorentzMetricMat i j = Matrix.diagonal ![(1 : ℝ), -1] i j := rfl
@[simp] theorem lorentzMetricMat_mulVec (v : Fin 2 → ℝ) :
    lorentzMetricMat *ᵥ v = ![v 0, -v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lorentzMetricMat]
@[simp] theorem lorentzMetricMat_mul_self : lorentzMetricMat * lorentzMetricMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzMetricMat]
@[simp] theorem lorentzMetricMat_transpose : lorentzMetricMatᵀ = lorentzMetricMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzMetricMat]

/-- Matrix representation of `lorentzInner`: `⟨u, v⟩ = u ⬝ᵥ (M *ᵥ v)`. -/
theorem lorentzInner_eq_dotProduct_mulVec (u v : Fin 2 → ℝ) :
    lorentzInner u v = u ⬝ᵥ (lorentzMetricMat *ᵥ v) := by
  simp [lorentzInner_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, lorentzMetricMat]; ring

/-- A `2 × 2` real matrix `A` is a linear Lorentz isometry if `Aᵀ * M * A = M`. -/
def IsLorentzLinearIso (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Aᵀ * lorentzMetricMat * A = lorentzMetricMat
theorem isLorentzLinearIso_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsLorentzLinearIso A ↔ Aᵀ * lorentzMetricMat * A = lorentzMetricMat := Iff.rfl

/-- Characterization of `IsLorentzLinearIso` as preservation of `lorentzInner`. -/
theorem isLorentzLinearIso_iff_lorentzInner (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsLorentzLinearIso A ↔
      ∀ u v : Fin 2 → ℝ, lorentzInner (A *ᵥ u) (A *ᵥ v) = lorentzInner u v := by
  have key : ∀ u v : Fin 2 → ℝ,
      lorentzInner (A *ᵥ u) (A *ᵥ v) = u ⬝ᵥ ((Aᵀ * lorentzMetricMat * A) *ᵥ v) := fun u v ↦ by
    rw [lorentzInner_eq_dotProduct_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro hA u v; rw [key, hA, lorentzInner_eq_dotProduct_mulVec]
  · intro h; ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    rw [key, lorentzInner_eq_dotProduct_mulVec] at hij
    fin_cases i <;> fin_cases j <;> simpa [dotProduct, Matrix.mulVec_single] using hij

theorem IsLorentzLinearIso.det_sq_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLorentzLinearIso A) : A.det ^ 2 = 1 := by
  have hd := congrArg Matrix.det hA
  simp only [Matrix.det_mul, Matrix.det_transpose, lorentzMetricMat, Matrix.det_diagonal,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  linarith [show A.det * (1 * -1) * A.det = -(A.det ^ 2) by ring]

theorem IsLorentzLinearIso.one : IsLorentzLinearIso 1 := by simp [IsLorentzLinearIso]
theorem isLorentzLinearIso_lorentzMetricMat : IsLorentzLinearIso lorentzMetricMat := by
  rw [IsLorentzLinearIso, lorentzMetricMat_transpose, lorentzMetricMat_mul_self, Matrix.one_mul]
theorem IsLorentzLinearIso.neg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsLorentzLinearIso A) :
    IsLorentzLinearIso (-A) := by simpa [IsLorentzLinearIso] using hA
theorem IsLorentzLinearIso.mul {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLorentzLinearIso A) (hB : IsLorentzLinearIso B) : IsLorentzLinearIso (A * B) := by
  rw [isLorentzLinearIso_iff_lorentzInner] at hA hB ⊢
  intro u v; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, hB]

theorem IsLorentzLinearIso.mul_left_inv {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLorentzLinearIso A) : (lorentzMetricMat * Aᵀ * lorentzMetricMat) * A = 1 := by
  calc (lorentzMetricMat * Aᵀ * lorentzMetricMat) * A
      = lorentzMetricMat * (Aᵀ * lorentzMetricMat * A) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA, lorentzMetricMat_mul_self]

theorem IsLorentzLinearIso.mul_right_inv {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLorentzLinearIso A) : A * (lorentzMetricMat * Aᵀ * lorentzMetricMat) = 1 := by
  rw [← Matrix.inv_eq_left_inv (IsLorentzLinearIso.mul_left_inv hA)]
  exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have := hA.det_sq_eq_one; rw [h0, zero_pow two_ne_zero] at this; exact zero_ne_one this)

theorem IsLorentzLinearIso.inv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsLorentzLinearIso A) :
    IsLorentzLinearIso (lorentzMetricMat * Aᵀ * lorentzMetricMat) := by
  rw [isLorentzLinearIso_iff_lorentzInner]; intro u v
  have h1 := (isLorentzLinearIso_iff_lorentzInner A).mp hA
    ((lorentzMetricMat * Aᵀ * lorentzMetricMat) *ᵥ u)
    ((lorentzMetricMat * Aᵀ * lorentzMetricMat) *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, IsLorentzLinearIso.mul_right_inv hA,
    Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1.symm

/-- Hyperbolic boost matrix `[[cosh φ, sinh φ], [sinh φ, cosh φ]]`. -/
noncomputable def lorentzBoost (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cosh φ, Real.sinh φ], ![Real.sinh φ, Real.cosh φ]]
theorem lorentzBoost_def (φ : ℝ) :
    lorentzBoost φ = Matrix.of ![![Real.cosh φ, Real.sinh φ], ![Real.sinh φ, Real.cosh φ]] := rfl

theorem isLorentzLinearIso_lorentzBoost (φ : ℝ) : IsLorentzLinearIso (lorentzBoost φ) := by
  rw [IsLorentzLinearIso]; ext i j
  have hcs := Real.cosh_sq_sub_sinh_sq φ
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, lorentzMetricMat, lorentzBoost] <;> linarith [hcs]

theorem lorentzBoost_mulVec_cosh_sinh (φ ψ : ℝ) :
    lorentzBoost φ *ᵥ ![Real.cosh ψ, Real.sinh ψ] = ![Real.cosh (φ + ψ), Real.sinh (φ + ψ)] := by
  ext i; fin_cases i <;> dsimp
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lorentzBoost, Real.cosh_add]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lorentzBoost, Real.sinh_add]

theorem lorentzBoost_mulVec_sinh_cosh (φ ψ : ℝ) :
    lorentzBoost φ *ᵥ ![Real.sinh ψ, Real.cosh ψ] = ![Real.sinh (φ + ψ), Real.cosh (φ + ψ)] := by
  ext i; fin_cases i <;> dsimp
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lorentzBoost, Real.sinh_add]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lorentzBoost, Real.cosh_add]; ring

/-- Four-type decomposition of `O(1, 1)`. -/
theorem isLorentzLinearIso_four_types {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLorentzLinearIso A) :
    ∃ φ : ℝ, A = lorentzBoost φ ∨ A = -lorentzBoost φ ∨
      A = lorentzMetricMat * lorentzBoost φ ∨ A = -(lorentzMetricMat * lorentzBoost φ) := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hA
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hA
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hA
  simp only [Matrix.mul_apply, Fin.sum_univ_two, lorentzMetricMat, Matrix.diagonal_apply,
    Matrix.transpose_apply, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h11
  have ha2 : A 0 0 ^ 2 - A 1 0 ^ 2 = 1 := by linarith
  have hab : A 0 0 * A 0 1 - A 1 0 * A 1 1 = 0 := by linarith
  have hb2 : A 0 1 ^ 2 - A 1 1 ^ 2 = -1 := by linarith
  have ha0 : A 0 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_sub] at ha2; nlinarith [sq_nonneg (A 1 0)]
  have hd2 : A 1 1 ^ 2 = A 0 0 ^ 2 := by
    have hmul : (A 0 0 * A 0 1) ^ 2 = (A 1 0 * A 1 1) ^ 2 := by rw [sub_eq_zero.mp hab]
    nlinarith [ha2, hb2, hmul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd2 with hda | hda
  · have hbc : A 0 1 = A 1 0 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hab + A 1 0 * hda : A 0 0 * (A 0 1 - A 1 0) = 0)).resolve_left ha0)
    rcases lt_or_gt_of_ne ha0 with hn | hp
    · refine ⟨Real.arsinh (-A 1 0), Or.inr (Or.inl ?_)⟩
      have ha : -√(1 + A 1 0 ^ 2) = A 0 0 := by
        rw [show 1 + A 1 0 ^ 2 = (-A 0 0) ^ 2 by linarith, Real.sqrt_sq (neg_nonneg.mpr hn.le),
          neg_neg]
      ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzBoost, ha, hda, hbc]
    · refine ⟨Real.arsinh (A 1 0), Or.inl ?_⟩
      have ha : √(1 + A 1 0 ^ 2) = A 0 0 := by
        rw [show 1 + A 1 0 ^ 2 = A 0 0 ^ 2 by linarith, Real.sqrt_sq hp.le]
      ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzBoost, ha, hda, hbc]
  · have hbc : A 0 1 = -A 1 0 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by
      linear_combination hab + A 1 0 * hda : A 0 0 * (A 0 1 + A 1 0) = 0)).resolve_left ha0)
    rcases lt_or_gt_of_ne ha0 with hn | hp
    · refine ⟨Real.arsinh (A 1 0), Or.inr (Or.inr (Or.inr ?_))⟩
      have ha : -√(1 + A 1 0 ^ 2) = A 0 0 := by
        rw [show 1 + A 1 0 ^ 2 = (-A 0 0) ^ 2 by linarith, Real.sqrt_sq (neg_nonneg.mpr hn.le),
          neg_neg]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, lorentzMetricMat, lorentzBoost, ha, hda, hbc]
    · refine ⟨Real.arsinh (-A 1 0), Or.inr (Or.inr (Or.inl ?_))⟩
      have ha : √(1 + A 1 0 ^ 2) = A 0 0 := by
        rw [show 1 + A 1 0 ^ 2 = A 0 0 ^ 2 by linarith, Real.sqrt_sq hp.le]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, lorentzMetricMat, lorentzBoost, ha, hda, hbc]

/-- Affine Lorentzian isometry `p ↦ A *ᵥ p + b` of $\mathbb{L}^2$. -/
@[ext]
structure LorentzIso where
  /-- Linear part of the Lorentzian isometry. -/
  linear : Matrix (Fin 2) (Fin 2) ℝ
  /-- Translation vector of the Lorentzian isometry. -/
  trans : Fin 2 → ℝ
  /-- Preservation of the Lorentzian metric matrix `diag(1, -1)`. -/
  isLorentz : IsLorentzLinearIso linear

namespace LorentzIso

instance : CoeFun LorentzIso (fun _ ↦ (Fin 2 → ℝ) → (Fin 2 → ℝ)) where
  coe L p := L.linear *ᵥ p + L.trans
theorem coe_apply (L : LorentzIso) (p : Fin 2 → ℝ) : L p = L.linear *ᵥ p + L.trans := rfl
/-- Identity Lorentzian isometry of $\mathbb{L}^2$. -/
def id : LorentzIso where linear := 1; trans := 0; isLorentz := IsLorentzLinearIso.one
theorem id_apply (p : Fin 2 → ℝ) : id p = p := by simp [id]
@[simp] theorem id_linear : id.linear = 1 := rfl
@[simp] theorem id_trans : id.trans = 0 := rfl
/-- Linear Lorentzian isometry with zero translation. -/
def ofLinear (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsLorentzLinearIso A) : LorentzIso where
  linear := A; trans := 0; isLorentz := hA
theorem ofLinear_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsLorentzLinearIso A)
    (p : Fin 2 → ℝ) : ofLinear A hA p = A *ᵥ p := by simp [ofLinear]
@[simp] theorem ofLinear_linear (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsLorentzLinearIso A) :
    (ofLinear A hA).linear = A := rfl
@[simp] theorem ofLinear_trans (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsLorentzLinearIso A) :
    (ofLinear A hA).trans = 0 := rfl
/-- Pure translation Lorentzian isometry `p ↦ p + b`. -/
def ofTrans (b : Fin 2 → ℝ) : LorentzIso where
  linear := 1; trans := b; isLorentz := IsLorentzLinearIso.one
theorem ofTrans_apply (b p : Fin 2 → ℝ) : ofTrans b p = p + b := by simp [ofTrans]
@[simp] theorem ofTrans_linear (b : Fin 2 → ℝ) : (ofTrans b).linear = 1 := rfl
@[simp] theorem ofTrans_trans (b : Fin 2 → ℝ) : (ofTrans b).trans = b := rfl
/-- Composition of two Lorentzian isometries. -/
def comp (L₁ L₂ : LorentzIso) : LorentzIso where
  linear := L₁.linear * L₂.linear
  trans := L₁.linear *ᵥ L₂.trans + L₁.trans
  isLorentz := L₁.isLorentz.mul L₂.isLorentz
theorem comp_apply (L₁ L₂ : LorentzIso) (p : Fin 2 → ℝ) : L₁.comp L₂ p = L₁ (L₂ p) := by
  simp [coe_apply, comp, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
@[simp] theorem comp_linear (L₁ L₂ : LorentzIso) : (L₁.comp L₂).linear = L₁.linear * L₂.linear :=
  rfl
@[simp] theorem comp_trans (L₁ L₂ : LorentzIso) :
    (L₁.comp L₂).trans = L₁.linear *ᵥ L₂.trans + L₁.trans := rfl
/-- Inverse of a Lorentzian isometry. -/
def symm (L : LorentzIso) : LorentzIso where
  linear := lorentzMetricMat * L.linearᵀ * lorentzMetricMat
  trans := -((lorentzMetricMat * L.linearᵀ * lorentzMetricMat) *ᵥ L.trans)
  isLorentz := IsLorentzLinearIso.inv L.isLorentz
theorem symm_linear_mulVec (L : LorentzIso) (v : Fin 2 → ℝ) :
    L.symm.linear *ᵥ (L.linear *ᵥ v) = v := by
  simp [symm, Matrix.mulVec_mulVec, IsLorentzLinearIso.mul_left_inv L.isLorentz]
theorem linear_mulVec_symm (L : LorentzIso) (v : Fin 2 → ℝ) :
    L.linear *ᵥ (L.symm.linear *ᵥ v) = v := by
  simp [symm, Matrix.mulVec_mulVec, IsLorentzLinearIso.mul_right_inv L.isLorentz]
@[simp] theorem symm_apply_apply (L : LorentzIso) (p : Fin 2 → ℝ) : L.symm (L p) = p := by
  simp [symm, Matrix.mulVec_add, Matrix.mulVec_mulVec, IsLorentzLinearIso.mul_left_inv L.isLorentz]
@[simp] theorem apply_symm_apply (L : LorentzIso) (p : Fin 2 → ℝ) : L (L.symm p) = p := by
  simp [symm, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    IsLorentzLinearIso.mul_right_inv L.isLorentz]

theorem lorentzInner_linear_mulVec (L : LorentzIso) (u v : Fin 2 → ℝ) :
    lorentzInner (L.linear *ᵥ u) (L.linear *ᵥ v) = lorentzInner u v :=
  (isLorentzLinearIso_iff_lorentzInner L.linear).mp L.isLorentz u v
theorem isSpacelikeVec_linear_iff (L : LorentzIso) (v : Fin 2 → ℝ) :
    IsSpacelikeVec (L.linear *ᵥ v) ↔ IsSpacelikeVec v := by
  simp only [isSpacelikeVec_iff, L.lorentzInner_linear_mulVec]
theorem isTimelikeVec_linear_iff (L : LorentzIso) (v : Fin 2 → ℝ) :
    IsTimelikeVec (L.linear *ᵥ v) ↔ IsTimelikeVec v := by
  simp only [isTimelikeVec_iff, L.lorentzInner_linear_mulVec]
theorem isLightlikeVec_linear_iff (L : LorentzIso) (v : Fin 2 → ℝ) :
    IsLightlikeVec (L.linear *ᵥ v) ↔ IsLightlikeVec v := by
  simp only [isLightlikeVec_iff, L.lorentzInner_linear_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun h hv ↦ h (by rw [hv, Matrix.mulVec_zero]), fun h hv ↦ h ?_⟩
  have h0 := congrArg (L.symm.linear *ᵥ ·) hv
  rw [L.symm_linear_mulVec, Matrix.mulVec_zero] at h0
  exact h0
theorem contDiff (L : LorentzIso) {n : WithTop ℕ∞} : ContDiff ℝ n (L : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  (Matrix.toLin' L.linear).toContinuousLinearMap.contDiff.add contDiff_const
theorem contDiffAt_comp (L : LorentzIso) {n : WithTop ℕ∞} {α : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ n α t) : ContDiffAt ℝ n (L ∘ α) t := (L.contDiff.contDiffAt).comp t hα
theorem hasDerivAt_comp (L : LorentzIso) {α : ℝ → Fin 2 → ℝ} {v : Fin 2 → ℝ} {t : ℝ}
    (hα : HasDerivAt α v t) : HasDerivAt (L ∘ α) (L.linear *ᵥ v) t := by
  simpa [Function.comp_def, coe_apply] using
    ((Matrix.toLin' L.linear).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hα).add_const
      L.trans
theorem deriv_comp (L : LorentzIso) {α : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) : deriv (L ∘ α) t = L.linear *ᵥ deriv α t :=
  (L.hasDerivAt_comp hα.hasDerivAt).deriv
theorem deriv_deriv_comp (L : LorentzIso) {α : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) : deriv (deriv (L ∘ α)) t = L.linear *ᵥ deriv (deriv α) t := by
  have hev : deriv (L ∘ α) =ᶠ[𝓝 t] fun s ↦ L.linear *ᵥ deriv α s := by
    filter_upwards [hα.eventually (by simp)] with s hs
    exact L.deriv_comp ((hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero)
  have hd2 := ((hα.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  exact hev.deriv_eq.trans
    ((Matrix.toLin' L.linear).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd2).deriv

end LorentzIso

/-! ### 4. Regular Curves, Lorentz Frenet Equations, and Curve Integration -/

/-- A curve `α` in $\mathbb{L}^2$ is regular on `I` if it is `C^1` and `α' ≠ 0` on `I`. -/
def IsLorentzRegularOn (α : ℝ → Fin 2 → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 1 α t ∧ deriv α t ≠ 0

/-- A curve `α` in $\mathbb{L}^2$ is spacelike on `I` if it is `C^1` and `α'` is spacelike. -/
def IsSpacelikeCurveOn (α : ℝ → Fin 2 → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 1 α t ∧ IsSpacelikeVec (deriv α t)

/-- A curve `α` in $\mathbb{L}^2$ is timelike on `I` if it is `C^1` and `α'` is timelike. -/
def IsTimelikeCurveOn (α : ℝ → Fin 2 → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 1 α t ∧ IsTimelikeVec (deriv α t)

/-- A curve `α` in $\mathbb{L}^2$ has unit speed of causal sign `δ ∈ {1, -1}` on `I`. -/
def IsLorentzUnitSpeedOn (δ : ℝ) (α : ℝ → Fin 2 → ℝ) (I : Set ℝ) : Prop :=
  (δ = 1 ∨ δ = -1) ∧ ∀ s ∈ I, ContDiffAt ℝ 1 α s ∧ lorentzInner (deriv α s) (deriv α s) = δ

@[simp] theorem isLorentzRegularOn_iff (α : ℝ → Fin 2 → ℝ) (I : Set ℝ) :
    IsLorentzRegularOn α I ↔ ∀ t ∈ I, ContDiffAt ℝ 1 α t ∧ deriv α t ≠ 0 := Iff.rfl
@[simp] theorem isSpacelikeCurveOn_iff (α : ℝ → Fin 2 → ℝ) (I : Set ℝ) :
    IsSpacelikeCurveOn α I ↔ ∀ t ∈ I, ContDiffAt ℝ 1 α t ∧ IsSpacelikeVec (deriv α t) := Iff.rfl
@[simp] theorem isTimelikeCurveOn_iff (α : ℝ → Fin 2 → ℝ) (I : Set ℝ) :
    IsTimelikeCurveOn α I ↔ ∀ t ∈ I, ContDiffAt ℝ 1 α t ∧ IsTimelikeVec (deriv α t) := Iff.rfl
@[simp] theorem isLorentzUnitSpeedOn_iff (δ : ℝ) (α : ℝ → Fin 2 → ℝ) (I : Set ℝ) :
    IsLorentzUnitSpeedOn δ α I ↔
      (δ = 1 ∨ δ = -1) ∧ ∀ s ∈ I, ContDiffAt ℝ 1 α s ∧ lorentzInner (deriv α s) (deriv α s) = δ :=
  Iff.rfl

theorem IsLorentzUnitSpeedOn.comp_lorentzIso {δ : ℝ} {α : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hα : IsLorentzUnitSpeedOn δ α I) (L : LorentzIso) : IsLorentzUnitSpeedOn δ (L ∘ α) I := by
  refine ⟨hα.1, fun s hs ↦ ⟨L.contDiffAt_comp (hα.2 s hs).1, ?_⟩⟩
  rw [L.deriv_comp ((hα.2 s hs).1.differentiableAt one_ne_zero), L.lorentzInner_linear_mulVec,
    (hα.2 s hs).2]

/-- Principal Lorentzian curvature `κ_α(s) = √|⟨α''(s), α''(s)⟩|`. -/
noncomputable def lorentzPrincipalCurv (α : ℝ → Fin 2 → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt |lorentzInner (deriv (deriv α) s) (deriv (deriv α) s)|
theorem lorentzPrincipalCurv_def (α : ℝ → Fin 2 → ℝ) (s : ℝ) :
    lorentzPrincipalCurv α s = Real.sqrt |lorentzInner (deriv (deriv α) s) (deriv (deriv α) s)| :=
  rfl

/-- Principal Lorentzian normal vector `N_α(s) = (κ_α(s))⁻¹ • α''(s)`. -/
noncomputable def lorentzPrincipalNormal (α : ℝ → Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  (lorentzPrincipalCurv α s)⁻¹ • deriv (deriv α) s
theorem lorentzPrincipalNormal_def (α : ℝ → Fin 2 → ℝ) (s : ℝ) :
    lorentzPrincipalNormal α s = (lorentzPrincipalCurv α s)⁻¹ • deriv (deriv α) s := rfl

/-- Signed frame curvature `κ_α(s) = -δ ⟨α''(s), N(s)⟩` with respect to a unit normal `N`. -/
noncomputable def lorentzFrameCurv (δ : ℝ) (α : ℝ → Fin 2 → ℝ) (N : ℝ → Fin 2 → ℝ) (s : ℝ) : ℝ :=
  -δ * lorentzInner (deriv (deriv α) s) (N s)
theorem lorentzFrameCurv_def (δ : ℝ) (α : ℝ → Fin 2 → ℝ) (N : ℝ → Fin 2 → ℝ) (s : ℝ) :
    lorentzFrameCurv δ α N s = -δ * lorentzInner (deriv (deriv α) s) (N s) := rfl

theorem lorentzPrincipalCurv_lorentzIso_comp (L : LorentzIso) {α : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hα : ContDiffAt ℝ 2 α s) : lorentzPrincipalCurv (L ∘ α) s = lorentzPrincipalCurv α s := by
  rw [lorentzPrincipalCurv, lorentzPrincipalCurv, L.deriv_deriv_comp hα,
    L.lorentzInner_linear_mulVec]

theorem lorentzPrincipalNormal_lorentzIso_comp (L : LorentzIso) {α : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hα : ContDiffAt ℝ 2 α s) :
    lorentzPrincipalNormal (L ∘ α) s = L.linear *ᵥ lorentzPrincipalNormal α s := by
  simp only [lorentzPrincipalNormal, lorentzPrincipalCurv_lorentzIso_comp L hα,
    L.deriv_deriv_comp hα, Matrix.mulVec_smul]

theorem lorentzInner_deriv_deriv_deriv_eq_zero {δ : ℝ} {α : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hα : IsLorentzUnitSpeedOn δ α I) {s : ℝ} (hs : s ∈ I)
    (hα2 : ContDiffAt ℝ 2 α s) : lorentzInner (deriv α s) (deriv (deriv α) s) = 0 := by
  have hd : HasDerivAt (deriv α) (deriv (deriv α) s) s :=
    ((hα2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  exact lorentzInner_eq_zero_of_const_normSq hd
    (Filter.eventually_of_mem (hI.mem_nhds hs) fun r hr ↦ (hα.2 r hr).2)

private lemma lorentzInner_deriv_deriv_eq_neg_mul_sq {δ : ℝ} {α : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hα : IsLorentzUnitSpeedOn δ α I) {s : ℝ} (hs : s ∈ I)
    (hα2 : ContDiffAt ℝ 2 α s) (hα'' : deriv (deriv α) s ≠ 0) :
    |lorentzInner (deriv (deriv α) s) (deriv (deriv α) s)| =
      -δ * lorentzInner (deriv (deriv α) s) (deriv (deriv α) s) ∧
      lorentzInner (deriv (deriv α) s) (deriv (deriv α) s) ≠ 0 := by
  have horth := lorentzInner_deriv_deriv_deriv_eq_zero hI hα hs hα2
  rcases hα.1 with rfl | rfl
  · have htm := (by rw [isSpacelikeVec_iff, (hα.2 s hs).2]; norm_num :
      IsSpacelikeVec (deriv α s)).isTimelikeVec_of_lorentzInner_eq_zero horth hα''
    exact ⟨by rw [abs_of_neg htm]; ring, htm.ne⟩
  · have hsp := (by rw [isTimelikeVec_iff, (hα.2 s hs).2]; norm_num :
      IsTimelikeVec (deriv α s)).isSpacelikeVec_of_lorentzInner_eq_zero horth hα''
    exact ⟨by rw [abs_of_pos hsp]; ring, hsp.ne'⟩

theorem lorentzPrincipalCurv_pos {δ : ℝ} {α : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hα : IsLorentzUnitSpeedOn δ α I) {s : ℝ} (hs : s ∈ I)
    (hα2 : ContDiffAt ℝ 2 α s) (hα'' : deriv (deriv α) s ≠ 0) :
    0 < lorentzPrincipalCurv α s :=
  Real.sqrt_pos.mpr
    (abs_pos.mpr (lorentzInner_deriv_deriv_eq_neg_mul_sq hI hα hs hα2 hα'').2)

theorem lorentzInner_lorentzPrincipalNormal {δ : ℝ} {α : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hα : IsLorentzUnitSpeedOn δ α I) {s : ℝ} (hs : s ∈ I)
    (hα2 : ContDiffAt ℝ 2 α s) (hα'' : deriv (deriv α) s ≠ 0) :
    lorentzInner (lorentzPrincipalNormal α s) (lorentzPrincipalNormal α s) = -δ ∧
      lorentzInner (deriv α s) (lorentzPrincipalNormal α s) = 0 ∧
      lorentzFrameCurv δ α (lorentzPrincipalNormal α) s = lorentzPrincipalCurv α s := by
  have horth := lorentzInner_deriv_deriv_deriv_eq_zero hI hα hs hα2
  have hκ_pos := lorentzPrincipalCurv_pos hI hα hs hα2 hα''
  have hsq : lorentzPrincipalCurv α s ^ 2 =
      -δ * lorentzInner (deriv (deriv α) s) (deriv (deriv α) s) := by
    rw [lorentzPrincipalCurv, Real.sq_sqrt (abs_nonneg _)]
    exact (lorentzInner_deriv_deriv_eq_neg_mul_sq hI hα hs hα2 hα'').1
  have hraw : lorentzInner (deriv (deriv α) s) (deriv (deriv α) s) =
      -δ * lorentzPrincipalCurv α s ^ 2 := by rcases hα.1 with rfl | rfl <;> linarith [hsq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [lorentzPrincipalNormal, lorentzInner_smul_left, lorentzInner_smul_right, hraw]
    field_simp [hκ_pos.ne']
  · simp only [lorentzPrincipalNormal, lorentzInner_smul_right, horth, mul_zero]
  · simp only [lorentzFrameCurv, lorentzPrincipalNormal, lorentzInner_smul_right, hraw]
    field_simp [hκ_pos.ne']; rcases hα.1 with rfl | rfl <;> ring

/-- **Lorentzian Frenet formulas** (`T' = κ N`, `N' = κ T`) for a `C^2` unit-speed curve `α`. -/
theorem lorentz_frenet_hasDerivAt {δ : ℝ} {α : ℝ → Fin 2 → ℝ} {N : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hα : IsLorentzUnitSpeedOn δ α I)
    (hN_norm : ∀ s ∈ I, lorentzInner (N s) (N s) = -δ)
    (hN_orth : ∀ s ∈ I, lorentzInner (deriv α s) (N s) = 0)
    {s : ℝ} (hs : s ∈ I) (hα2 : ContDiffAt ℝ 2 α s)
    {N' : Fin 2 → ℝ} (hN_deriv : HasDerivAt N N' s) :
    HasDerivAt (deriv α) (lorentzFrameCurv δ α N s • N s) s ∧
      HasDerivAt N (lorentzFrameCurv δ α N s • deriv α s) s := by
  have hT_deriv : HasDerivAt (deriv α) (deriv (deriv α) s) s :=
    ((hα2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hT_orth : lorentzInner (deriv (deriv α) s) (deriv α s) = 0 :=
    (lorentzInner_comm _ _).trans (lorentzInner_deriv_deriv_deriv_eq_zero hI hα hs hα2)
  have hT_exp : deriv (deriv α) s = lorentzFrameCurv δ α N s • N s := by
    have hexp := lorentz_orthonormal_expansion hα.1 (hα.2 s hs).2 (hN_norm s hs) (hN_orth s hs)
      (deriv (deriv α) s)
    rw [hT_orth, mul_zero, zero_smul, zero_add] at hexp
    exact hexp.trans (by simp [lorentzFrameCurv])
  have hN_nn : lorentzInner N' (N s) = 0 :=
    (lorentzInner_comm _ _).trans (lorentzInner_eq_zero_of_const_normSq hN_deriv
      (Filter.eventually_of_mem (hI.mem_nhds hs) fun r hr ↦ hN_norm r hr))
  have hTN_zero : HasDerivAt (fun r ↦ lorentzInner (deriv α r) (N r)) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hs) fun r hr ↦ hN_orth r hr)
  have hTN_eq := (hasDerivAt_lorentzInner hT_deriv hN_deriv).unique hTN_zero
  have hN'_T : lorentzInner N' (deriv α s) = δ * lorentzFrameCurv δ α N s := by
    rw [lorentzInner_comm N' (deriv α s), lorentzFrameCurv]; rcases hα.1 with rfl | rfl <;> linarith
  have hN'_exp : N' = lorentzFrameCurv δ α N s • deriv α s := by
    have hexp := lorentz_orthonormal_expansion hα.1 (hα.2 s hs).2 (hN_norm s hs) (hN_orth s hs) N'
    rw [hN_nn, mul_zero, zero_smul, add_zero, hN'_T, ← mul_assoc] at hexp
    rcases hα.1 with rfl | rfl <;> simpa using hexp
  exact ⟨hT_exp ▸ hT_deriv, hN'_exp ▸ hN_deriv⟩

/-- **Principal Lorentzian Frenet formulas** (`T' = κ_α N_α`, `N'_α = κ_α T`) for a `C^3`
unit-speed curve with `α'' ≠ 0`. -/
theorem lorentz_principal_frenet_hasDerivAt {δ : ℝ} {α : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hα : IsLorentzUnitSpeedOn δ α I)
    (hα3 : ∀ s ∈ I, ContDiffAt ℝ 3 α s) (hα'' : ∀ s ∈ I, deriv (deriv α) s ≠ 0)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (deriv α) (lorentzPrincipalCurv α s • lorentzPrincipalNormal α s) s ∧
      HasDerivAt (lorentzPrincipalNormal α) (lorentzPrincipalCurv α s • deriv α s) s := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hd2 : ContDiffAt ℝ 1 (deriv (deriv α)) s :=
    (hα3 s hs).derivWithin (m := 2) (by norm_num) |>.derivWithin (m := 1) (by norm_num)
  have hsign : ContDiffAt ℝ 1
      (fun r ↦ -δ * lorentzInner (deriv (deriv α) r) (deriv (deriv α) r)) s :=
    contDiffAt_const.mul (((contDiffAt_pi.mp hd2 0).mul (contDiffAt_pi.mp hd2 0)).sub
      ((contDiffAt_pi.mp hd2 1).mul (contDiffAt_pi.mp hd2 1)))
  have heq := lorentzInner_deriv_deriv_eq_neg_mul_sq hI hα hs ((hα3 s hs).of_le h2le3) (hα'' s hs)
  have hκ_cd : ContDiffAt ℝ 1 (lorentzPrincipalCurv α) s := by
    refine (hsign.sqrt (by rw [← heq.1]; exact (abs_pos.mpr heq.2).ne')).congr_of_eventuallyEq ?_
    filter_upwards [hI.mem_nhds hs] with r hr
    rw [lorentzPrincipalCurv,
      (lorentzInner_deriv_deriv_eq_neg_mul_sq hI hα hr ((hα3 r hr).of_le h2le3) (hα'' r hr)).1]
  have hN_deriv := ((hκ_cd.inv (lorentzPrincipalCurv_pos hI hα hs ((hα3 s hs).of_le h2le3)
    (hα'' s hs)).ne').smul hd2).differentiableAt one_ne_zero |>.hasDerivAt
  have hmain := lorentz_frenet_hasDerivAt hI hα
    (fun r hr ↦ (lorentzInner_lorentzPrincipalNormal hI hα hr ((hα3 r hr).of_le h2le3)
      (hα'' r hr)).1)
    (fun r hr ↦ (lorentzInner_lorentzPrincipalNormal hI hα hr ((hα3 r hr).of_le h2le3)
      (hα'' r hr)).2.1)
    hs ((hα3 s hs).of_le h2le3) hN_deriv
  rwa [(lorentzInner_lorentzPrincipalNormal hI hα hs ((hα3 s hs).of_le h2le3) (hα'' s hs)).2.2]
    at hmain

/-- A continuous nowhere-vanishing real function on a convex set has constant sign. -/
theorem const_sign_of_ne_zero_on_convex {I : Set ℝ} (hI_conv : Convex ℝ I) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f I) (hf_ne : ∀ s ∈ I, f s ≠ 0) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    (∀ s ∈ I, 0 < f s) ∨ (∀ s ∈ I, f s < 0) := by
  have ivt_zero : ∀ {a b : ℝ}, a ∈ I → b ∈ I → f a < 0 → 0 ≤ f b → False :=
    fun {a b} ha hb hfa hfb ↦ by
      have hsub := hI_conv.ordConnected.uIcc_subset ha hb
      obtain ⟨c, hc, hfc⟩ : (0 : ℝ) ∈ f '' uIcc a b := by
        rcases le_total a b with hle | hle
        · rw [uIcc_of_le hle] at hsub ⊢
          exact intermediate_value_Icc hle (hf_cont.mono hsub) ⟨hfa.le, hfb⟩
        · rw [uIcc_of_ge hle] at hsub ⊢
          exact intermediate_value_Icc' hle (hf_cont.mono hsub) ⟨hfa.le, hfb⟩
      exact hf_ne c (hI_conv.ordConnected.uIcc_subset ha hb hc) hfc
  rcases lt_or_gt_of_ne (hf_ne s₀ hs₀) with hneg | hpos
  · exact Or.inr fun s hs ↦ by_contra fun hge ↦ ivt_zero hs₀ hs hneg (not_lt.mp hge)
  · exact Or.inl fun s hs ↦ by_contra fun hle ↦ ivt_zero hs hs₀ (lt_of_le_of_ne (not_lt.mp hle)
      (hf_ne s hs)) hpos.le

private lemma spacelike_arsinh_angle {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Fin 2 → ℝ}
    (hα : IsLorentzUnitSpeedOn 1 α I) (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s)
    (hpos : ∀ s ∈ I, 0 < deriv α s 0) :
    let θ := fun s ↦ Real.arsinh (deriv α s 1)
    (∀ s ∈ I, ContDiffAt ℝ 1 θ s) ∧
      (∀ s ∈ I, deriv α s = ![Real.cosh (θ s), Real.sinh (θ s)]) ∧
      (∀ s ∈ I, deriv θ s = lorentzFrameCurv 1 α (lorentzOrthoUnit ∘ deriv α) s) ∧
      (∀ s ∈ I, |deriv θ s| = lorentzPrincipalCurv α s) := by
  intro θ
  have hθ_cd : ∀ s ∈ I, ContDiffAt ℝ 1 θ s :=
    fun s hs ↦ (contDiffAt_pi.mp ((hα2 s hs).derivWithin (m := 1) (by norm_num)) 1).arsinh
  have hα_eq : ∀ s ∈ I, deriv α s = ![Real.cosh (θ s), Real.sinh (θ s)] := fun s hs ↦ by
    have h1 : deriv α s 0 ^ 2 - deriv α s 1 ^ 2 = 1 := by
      simpa [lorentzInner_apply, sq] using (hα.2 s hs).2
    have hcosh : Real.cosh (θ s) = deriv α s 0 := by
      simp only [θ, Real.cosh_arsinh]
      rw [show 1 + deriv α s 1 ^ 2 = deriv α s 0 ^ 2 by linarith, Real.sqrt_sq (hpos s hs).le]
    ext i; fin_cases i; exacts [hcosh.symm, by simp [θ]]
  have hdd : ∀ s ∈ I, deriv (deriv α) s = deriv θ s • ![Real.sinh (θ s), Real.cosh (θ s)] := by
    intro s hs; have hdθ := ((hθ_cd s hs).differentiableAt one_ne_zero).hasDerivAt
    have hd_cs : HasDerivAt (fun r ↦ ![Real.cosh (θ r), Real.sinh (θ r)])
        (deriv θ s • ![Real.sinh (θ s), Real.cosh (θ s)]) s := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
      exacts [by simpa [mul_comm] using hdθ.cosh, by simpa [mul_comm] using hdθ.sinh]
    exact (hd_cs.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hs) hα_eq)).deriv
  refine ⟨hθ_cd, hα_eq, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [lorentzFrameCurv, Function.comp_apply, hdd s hs, hα_eq s hs]
    have hcs := Real.cosh_sq_sub_sinh_sq (θ s); rw [sq, sq] at hcs
    simp [lorentzOrthoUnit, lorentzInner_apply]; linear_combination -deriv θ s * hcs
  · rw [lorentzPrincipalCurv, hdd s hs, lorentzInner_smul_left, lorentzInner_smul_right]
    have hcs := Real.cosh_sq_sub_sinh_sq (θ s); rw [sq, sq] at hcs
    have hnn : lorentzInner ![Real.sinh (θ s), Real.cosh (θ s)]
        ![Real.sinh (θ s), Real.cosh (θ s)] = -1 := by simp [lorentzInner_apply]; linarith
    rw [hnn, show deriv θ s * (deriv θ s * -1) = -(deriv θ s ^ 2) by ring,
      abs_neg, abs_sq, Real.sqrt_sq_eq_abs]

private lemma timelike_arsinh_angle {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Fin 2 → ℝ}
    (hα : IsLorentzUnitSpeedOn (-1) α I) (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s)
    (hpos : ∀ s ∈ I, 0 < deriv α s 1) :
    let θ := fun s ↦ Real.arsinh (deriv α s 0)
    (∀ s ∈ I, ContDiffAt ℝ 1 θ s) ∧
      (∀ s ∈ I, deriv α s = ![Real.sinh (θ s), Real.cosh (θ s)]) ∧
      (∀ s ∈ I, deriv θ s = lorentzFrameCurv (-1) α (lorentzOrthoUnit ∘ deriv α) s) ∧
      (∀ s ∈ I, |deriv θ s| = lorentzPrincipalCurv α s) := by
  intro θ
  have hθ_cd : ∀ s ∈ I, ContDiffAt ℝ 1 θ s :=
    fun s hs ↦ (contDiffAt_pi.mp ((hα2 s hs).derivWithin (m := 1) (by norm_num)) 0).arsinh
  have hα_eq : ∀ s ∈ I, deriv α s = ![Real.sinh (θ s), Real.cosh (θ s)] := fun s hs ↦ by
    have h1 : deriv α s 0 ^ 2 - deriv α s 1 ^ 2 = -1 := by
      simpa [lorentzInner_apply, sq] using (hα.2 s hs).2
    have hcosh : Real.cosh (θ s) = deriv α s 1 := by
      simp only [θ, Real.cosh_arsinh]
      rw [show 1 + deriv α s 0 ^ 2 = deriv α s 1 ^ 2 by linarith, Real.sqrt_sq (hpos s hs).le]
    ext i; fin_cases i; exacts [by simp [θ], hcosh.symm]
  have hdd : ∀ s ∈ I, deriv (deriv α) s = deriv θ s • ![Real.cosh (θ s), Real.sinh (θ s)] := by
    intro s hs; have hdθ := ((hθ_cd s hs).differentiableAt one_ne_zero).hasDerivAt
    have hd_cs : HasDerivAt (fun r ↦ ![Real.sinh (θ r), Real.cosh (θ r)])
        (deriv θ s • ![Real.cosh (θ s), Real.sinh (θ s)]) s := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
      exacts [by simpa [mul_comm] using hdθ.sinh, by simpa [mul_comm] using hdθ.cosh]
    exact (hd_cs.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hs) hα_eq)).deriv
  refine ⟨hθ_cd, hα_eq, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [lorentzFrameCurv, Function.comp_apply, hdd s hs, hα_eq s hs]
    have hcs := Real.cosh_sq_sub_sinh_sq (θ s); rw [sq, sq] at hcs
    simp [lorentzOrthoUnit, lorentzInner_apply]; linear_combination -deriv θ s * hcs
  · rw [lorentzPrincipalCurv, hdd s hs, lorentzInner_smul_left, lorentzInner_smul_right]
    have hcs := Real.cosh_sq_sub_sinh_sq (θ s); rw [sq, sq] at hcs
    have hnn : lorentzInner ![Real.cosh (θ s), Real.sinh (θ s)]
        ![Real.cosh (θ s), Real.sinh (θ s)] = 1 := by simp [lorentzInner_apply]; linarith
    rw [hnn, mul_one, ← sq, abs_sq, Real.sqrt_sq_eq_abs]

private lemma sign_iso_of_coord_ne_zero {I : Set ℝ} (hI_ne : I.Nonempty) (hI_conv : Convex ℝ I)
    {α : ℝ → Fin 2 → ℝ} (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s)
    (i : Fin 2) (hne : ∀ s ∈ I, deriv α s i ≠ 0) :
    ∃ L : LorentzIso, (L.linear = 1 ∨ L.linear = -1) ∧ ∀ s ∈ I, 0 < deriv (L ∘ α) s i := by
  have hcont : ContinuousOn (fun s ↦ deriv α s i) I := fun s hs ↦
    ((contDiffAt_pi.mp ((hα2 s hs).derivWithin (m := 1) (by norm_num)) i).continuousAt
      ).continuousWithinAt
  obtain ⟨s₀, hs₀⟩ := hI_ne
  rcases const_sign_of_ne_zero_on_convex hI_conv hcont hne hs₀ with hpos | hneg
  · exact ⟨LorentzIso.id, Or.inl rfl, fun s hs ↦ by simpa [Function.comp_def] using hpos s hs⟩
  · refine ⟨LorentzIso.ofLinear (-1) IsLorentzLinearIso.one.neg, Or.inr rfl, fun s hs ↦ ?_⟩
    have hd1 := ((hα2 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero
    rw [LorentzIso.deriv_comp _ hd1, LorentzIso.ofLinear_linear, Matrix.neg_mulVec,
      Matrix.one_mulVec]
    exact neg_pos.mpr (hneg s hs)

private lemma lorentzFrameCurv_neg_one_comp {δ : ℝ} {α : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s) {L : LorentzIso} (hL : L.linear = 1 ∨ L.linear = -1)
    {s : ℝ} (hs : s ∈ I) :
    lorentzFrameCurv δ (L ∘ α) (lorentzOrthoUnit ∘ deriv (L ∘ α)) s =
      lorentzFrameCurv δ α (lorentzOrthoUnit ∘ deriv α) s := by
  have hd1 := ((hα2 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  rw [lorentzFrameCurv, lorentzFrameCurv, Function.comp_apply, Function.comp_apply,
    L.deriv_deriv_comp (hα2 s hs), L.deriv_comp hd1]
  rcases hL with h1 | h1
  · simp [h1, lorentzOrthoUnit, lorentzInner_apply]
  · simp [h1, Matrix.neg_mulVec, lorentzOrthoUnit, lorentzInner_apply]

/-- Signed integration theorem (`lines 144--151`) for `C^2` unit-speed spacelike curves. -/
theorem spacelike_unitSpeed_integration_signed {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → Fin 2 → ℝ} (hα : IsLorentzUnitSpeedOn 1 α I)
    (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s) :
    ∃ (L : LorentzIso) (θ : ℝ → ℝ), (L.linear = 1 ∨ L.linear = -1) ∧
      (∀ s ∈ I, ContDiffAt ℝ 1 θ s) ∧
      (∀ s ∈ I, deriv (L ∘ α) s = ![Real.cosh (θ s), Real.sinh (θ s)]) ∧
      (∀ s ∈ I, deriv θ s = lorentzFrameCurv 1 α (lorentzOrthoUnit ∘ deriv α) s) := by
  have hne0 : ∀ s ∈ I, deriv α s 0 ≠ 0 := fun s hs h0 ↦ by
    have h1 := (hα.2 s hs).2; simp only [lorentzInner_apply, h0, zero_mul, zero_sub] at h1
    nlinarith [sq_nonneg (deriv α s 1)]
  obtain ⟨L, hL, hpos⟩ := sign_iso_of_coord_ne_zero hI_ne hI_conv hα2 0 hne0
  obtain ⟨hθ_cd, hα_eq, hθ', -⟩ := spacelike_arsinh_angle hI_open (hα.comp_lorentzIso L)
    (fun s hs ↦ L.contDiffAt_comp (hα2 s hs)) hpos
  exact ⟨L, _, hL, hθ_cd, hα_eq,
    fun s hs ↦ (hθ' s hs).trans (lorentzFrameCurv_neg_one_comp hα2 hL hs)⟩

/-- Principal integration theorem (`lines 144--151`) for `C^2` unit-speed spacelike curves with
`α'' ≠ 0`. -/
theorem spacelike_unitSpeed_integration {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → Fin 2 → ℝ} (hα : IsLorentzUnitSpeedOn 1 α I)
    (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s) (hα'' : ∀ s ∈ I, deriv (deriv α) s ≠ 0) :
    ∃ (L : LorentzIso) (θ : ℝ → ℝ), (∀ s ∈ I, ContDiffAt ℝ 1 θ s) ∧
      (∀ s ∈ I, deriv (L ∘ α) s = ![Real.cosh (θ s), Real.sinh (θ s)]) ∧
      (∀ s ∈ I, deriv θ s = lorentzPrincipalCurv α s) := by
  have hne0 : ∀ s ∈ I, deriv α s 0 ≠ 0 := fun s hs h0 ↦ by
    have h1 := (hα.2 s hs).2; simp only [lorentzInner_apply, h0, zero_mul, zero_sub] at h1
    nlinarith [sq_nonneg (deriv α s 1)]
  obtain ⟨L₀, -, hpos⟩ := sign_iso_of_coord_ne_zero hI_ne hI_conv hα2 0 hne0
  have hLα2 : ∀ s ∈ I, ContDiffAt ℝ 2 (L₀ ∘ α) s := fun s hs ↦ L₀.contDiffAt_comp (hα2 s hs)
  obtain ⟨hθ_cd, hα_eq, -, hκ⟩ := spacelike_arsinh_angle hI_open (hα.comp_lorentzIso L₀) hLα2 hpos
  let θ₀ := fun s ↦ Real.arsinh (deriv (L₀ ∘ α) s 1)
  have hθ'_ne : ∀ s ∈ I, deriv θ₀ s ≠ 0 := fun s hs h0 ↦ by
    have hκ0 := hκ s hs
    rw [h0, abs_zero, lorentzPrincipalCurv_lorentzIso_comp L₀ (hα2 s hs)] at hκ0
    exact (lorentzPrincipalCurv_pos hI_open hα hs (hα2 s hs) (hα'' s hs)).ne hκ0
  have hcont : ContinuousOn (deriv θ₀) I := fun s hs ↦
    ((hθ_cd s hs).derivWithin (m := 0) (by simp) |>.continuousAt).continuousWithinAt
  obtain ⟨s₀, hs₀⟩ := hI_ne
  rcases const_sign_of_ne_zero_on_convex hI_conv hcont hθ'_ne hs₀ with hpos' | hneg'
  · refine ⟨L₀, θ₀, hθ_cd, hα_eq, fun s hs ↦ ?_⟩
    rw [← lorentzPrincipalCurv_lorentzIso_comp L₀ (hα2 s hs), ← hκ s hs, abs_of_pos (hpos' s hs)]
  · let R := LorentzIso.ofLinear lorentzMetricMat isLorentzLinearIso_lorentzMetricMat
    refine ⟨R.comp L₀, -θ₀, fun s hs ↦ (hθ_cd s hs).neg, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hfun : (R.comp L₀ : (Fin 2 → ℝ) → Fin 2 → ℝ) ∘ α = R ∘ (L₀ ∘ α) :=
        funext fun t ↦ R.comp_apply L₀ (α t)
      have hd1 := ((hLα2 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
        one_ne_zero
      rw [hfun, R.deriv_comp hd1, hα_eq s hs]; simp [R, θ₀]
    · have hd_neg : deriv (-θ₀) s = -deriv θ₀ s :=
        (((hθ_cd s hs).differentiableAt one_ne_zero).hasDerivAt.neg).deriv
      rw [hd_neg, ← lorentzPrincipalCurv_lorentzIso_comp L₀ (hα2 s hs), ← hκ s hs,
        abs_of_neg (hneg' s hs)]

/-- Signed integration theorem (`lines 144--151`) for `C^2` unit-speed timelike curves. -/
theorem timelike_unitSpeed_integration_signed {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → Fin 2 → ℝ} (hα : IsLorentzUnitSpeedOn (-1) α I)
    (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s) :
    ∃ (L : LorentzIso) (θ : ℝ → ℝ), (L.linear = 1 ∨ L.linear = -1) ∧
      (∀ s ∈ I, ContDiffAt ℝ 1 θ s) ∧
      (∀ s ∈ I, deriv (L ∘ α) s = ![Real.sinh (θ s), Real.cosh (θ s)]) ∧
      (∀ s ∈ I, deriv θ s = lorentzFrameCurv (-1) α (lorentzOrthoUnit ∘ deriv α) s) := by
  have hne1 : ∀ s ∈ I, deriv α s 1 ≠ 0 := fun s hs h1 ↦ by
    have hm := (hα.2 s hs).2; simp only [lorentzInner_apply, h1, mul_zero, sub_zero] at hm
    nlinarith [sq_nonneg (deriv α s 0)]
  obtain ⟨L, hL, hpos⟩ := sign_iso_of_coord_ne_zero hI_ne hI_conv hα2 1 hne1
  obtain ⟨hθ_cd, hα_eq, hθ', -⟩ := timelike_arsinh_angle hI_open (hα.comp_lorentzIso L)
    (fun s hs ↦ L.contDiffAt_comp (hα2 s hs)) hpos
  exact ⟨L, _, hL, hθ_cd, hα_eq,
    fun s hs ↦ (hθ' s hs).trans (lorentzFrameCurv_neg_one_comp hα2 hL hs)⟩

/-- Principal integration theorem (`lines 144--151`) for `C^2` unit-speed timelike curves with
`α'' ≠ 0`. -/
theorem timelike_unitSpeed_integration {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → Fin 2 → ℝ} (hα : IsLorentzUnitSpeedOn (-1) α I)
    (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s) (hα'' : ∀ s ∈ I, deriv (deriv α) s ≠ 0) :
    ∃ (L : LorentzIso) (θ : ℝ → ℝ), (∀ s ∈ I, ContDiffAt ℝ 1 θ s) ∧
      (∀ s ∈ I, deriv (L ∘ α) s = ![Real.sinh (θ s), Real.cosh (θ s)]) ∧
      (∀ s ∈ I, deriv θ s = lorentzPrincipalCurv α s) := by
  have hne1 : ∀ s ∈ I, deriv α s 1 ≠ 0 := fun s hs h1 ↦ by
    have hm := (hα.2 s hs).2; simp only [lorentzInner_apply, h1, mul_zero, sub_zero] at hm
    nlinarith [sq_nonneg (deriv α s 0)]
  obtain ⟨L₀, -, hpos⟩ := sign_iso_of_coord_ne_zero hI_ne hI_conv hα2 1 hne1
  have hLα2 : ∀ s ∈ I, ContDiffAt ℝ 2 (L₀ ∘ α) s := fun s hs ↦ L₀.contDiffAt_comp (hα2 s hs)
  obtain ⟨hθ_cd, hα_eq, -, hκ⟩ := timelike_arsinh_angle hI_open (hα.comp_lorentzIso L₀) hLα2 hpos
  let θ₀ := fun s ↦ Real.arsinh (deriv (L₀ ∘ α) s 0)
  have hθ'_ne : ∀ s ∈ I, deriv θ₀ s ≠ 0 := fun s hs h0 ↦ by
    have hκ0 := hκ s hs
    rw [h0, abs_zero, lorentzPrincipalCurv_lorentzIso_comp L₀ (hα2 s hs)] at hκ0
    exact (lorentzPrincipalCurv_pos hI_open hα hs (hα2 s hs) (hα'' s hs)).ne hκ0
  have hcont : ContinuousOn (deriv θ₀) I := fun s hs ↦
    ((hθ_cd s hs).derivWithin (m := 0) (by simp) |>.continuousAt).continuousWithinAt
  obtain ⟨s₀, hs₀⟩ := hI_ne
  rcases const_sign_of_ne_zero_on_convex hI_conv hcont hθ'_ne hs₀ with hpos' | hneg'
  · refine ⟨L₀, θ₀, hθ_cd, hα_eq, fun s hs ↦ ?_⟩
    rw [← lorentzPrincipalCurv_lorentzIso_comp L₀ (hα2 s hs), ← hκ s hs, abs_of_pos (hpos' s hs)]
  · let S := LorentzIso.ofLinear (-lorentzMetricMat) isLorentzLinearIso_lorentzMetricMat.neg
    refine ⟨S.comp L₀, -θ₀, fun s hs ↦ (hθ_cd s hs).neg, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hfun : (S.comp L₀ : (Fin 2 → ℝ) → Fin 2 → ℝ) ∘ α = S ∘ (L₀ ∘ α) :=
        funext fun t ↦ S.comp_apply L₀ (α t)
      have hd1 := ((hLα2 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
        one_ne_zero
      rw [hfun, S.deriv_comp hd1, hα_eq s hs]; simp [S, Matrix.neg_mulVec, θ₀]
    · have hd_neg : deriv (-θ₀) s = -deriv θ₀ s :=
        (((hθ_cd s hs).differentiableAt one_ne_zero).hasDerivAt.neg).deriv
      rw [hd_neg, ← lorentzPrincipalCurv_lorentzIso_comp L₀ (hα2 s hs), ← hκ s hs,
        abs_of_neg (hneg' s hs)]

private lemma const_theta_linear {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {θ : ℝ → ℝ} (hθ_cd : ∀ s ∈ I, ContDiffAt ℝ 1 θ s) {r : ℝ}
    (hθ' : ∀ s ∈ I, deriv θ s = r) : ∃ c : ℝ, ∀ s ∈ I, θ s = r * s + c := by
  obtain ⟨s₀, hs₀⟩ := hI_ne
  refine ⟨θ s₀ - r * s₀, fun s hs ↦ ?_⟩
  have hconst : (fun t ↦ θ t - r * t) s = (fun t ↦ θ t - r * t) s₀ :=
    eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun t ht ↦ by
      have hdt := ((hθ_cd t ht).differentiableAt one_ne_zero).hasDerivAt
      have hdr : HasDerivAt (fun x ↦ r * x) r t := by simpa using (hasDerivAt_id t).const_mul r
      simpa [hθ' t ht] using hdt.sub hdr) hs hs₀
  linarith

private lemma antideriv_iso_of_boost_deriv {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α model : ℝ → Fin 2 → ℝ} (hα : ∀ s ∈ I, ContDiffAt ℝ 1 α s)
    (L₀ : LorentzIso) (c : ℝ)
    (hder : ∀ t ∈ I, HasDerivAt model (lorentzBoost (-c) *ᵥ deriv (L₀ ∘ α) t) t) :
    ∃ L : LorentzIso, ∀ s ∈ I, L (α s) = model s := by
  let B := LorentzIso.ofLinear (lorentzBoost (-c)) (isLorentzLinearIso_lorentzBoost (-c))
  let α₁ := B ∘ (L₀ ∘ α)
  obtain ⟨s₀, hs₀⟩ := hI_ne
  have hdiff : ∀ s ∈ I, α₁ s - model s = α₁ s₀ - model s₀ := fun s hs ↦
    eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (f := fun t ↦ α₁ t - model t)
      (fun t ht ↦ by
        have hdL := ((L₀.contDiffAt_comp (hα t ht)).differentiableAt one_ne_zero).hasDerivAt
        exact ((B.hasDerivAt_comp hdL).sub (hder t ht)).congr_deriv (sub_self _)) hs hs₀
  refine ⟨(LorentzIso.ofTrans (-(α₁ s₀ - model s₀))).comp (B.comp L₀), fun s hs ↦ ?_⟩
  simp only [LorentzIso.comp_apply, LorentzIso.ofTrans_apply]
  change α₁ s + -(α₁ s₀ - model s₀) = model s; rw [← hdiff s hs]; abel

private lemma spacelike_const_model_of_angle {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → Fin 2 → ℝ} (hα : IsLorentzUnitSpeedOn 1 α I)
    {L₀ : LorentzIso} {θ : ℝ → ℝ} (hθ_cd : ∀ s ∈ I, ContDiffAt ℝ 1 θ s)
    (hα_eq : ∀ s ∈ I, deriv (L₀ ∘ α) s = ![Real.cosh (θ s), Real.sinh (θ s)])
    {r_α : ℝ} (hr : r_α ≠ 0) (hθ' : ∀ s ∈ I, deriv θ s = r_α) :
    ∃ L : LorentzIso, ∀ s ∈ I, L (α s) = r_α⁻¹ • ![Real.sinh (r_α * s), Real.cosh (r_α * s)] := by
  obtain ⟨c, hc⟩ := const_theta_linear hI_ne hI_open hI_conv hθ_cd hθ'
  refine antideriv_iso_of_boost_deriv hI_ne hI_open hI_conv (fun s hs ↦ (hα.2 s hs).1) L₀ c
    fun t ht ↦ ?_
  rw [hα_eq t ht, hc t ht, lorentzBoost_mulVec_cosh_sinh, show -c + (r_α * t + c) = r_α * t by ring]
  have harg : HasDerivAt (fun x ↦ r_α * x) r_α t := by simpa using (hasDerivAt_id t).const_mul r_α
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
  · exact (((Real.hasDerivAt_sinh (r_α * t)).comp t harg).const_mul r_α⁻¹).congr_deriv
      (by field_simp [hr])
  · exact (((Real.hasDerivAt_cosh (r_α * t)).comp t harg).const_mul r_α⁻¹).congr_deriv
      (by field_simp [hr])

private lemma timelike_const_model_of_angle {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → Fin 2 → ℝ} (hα : IsLorentzUnitSpeedOn (-1) α I)
    {L₀ : LorentzIso} {θ : ℝ → ℝ} (hθ_cd : ∀ s ∈ I, ContDiffAt ℝ 1 θ s)
    (hα_eq : ∀ s ∈ I, deriv (L₀ ∘ α) s = ![Real.sinh (θ s), Real.cosh (θ s)])
    {r_α : ℝ} (hr : r_α ≠ 0) (hθ' : ∀ s ∈ I, deriv θ s = r_α) :
    ∃ L : LorentzIso, ∀ s ∈ I, L (α s) = r_α⁻¹ • ![Real.cosh (r_α * s), Real.sinh (r_α * s)] := by
  obtain ⟨c, hc⟩ := const_theta_linear hI_ne hI_open hI_conv hθ_cd hθ'
  refine antideriv_iso_of_boost_deriv hI_ne hI_open hI_conv (fun s hs ↦ (hα.2 s hs).1) L₀ c
    fun t ht ↦ ?_
  rw [hα_eq t ht, hc t ht, lorentzBoost_mulVec_sinh_cosh, show -c + (r_α * t + c) = r_α * t by ring]
  have harg : HasDerivAt (fun x ↦ r_α * x) r_α t := by simpa using (hasDerivAt_id t).const_mul r_α
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
  · exact (((Real.hasDerivAt_cosh (r_α * t)).comp t harg).const_mul r_α⁻¹).congr_deriv
      (by field_simp [hr])
  · exact (((Real.hasDerivAt_sinh (r_α * t)).comp t harg).const_mul r_α⁻¹).congr_deriv
      (by field_simp [hr])

/-- Constant-curvature model for spacelike unit-speed curves (signed curvature `r_α ≠ 0`). -/
theorem spacelike_const_curvature_model_of_signed {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {α : ℝ → Fin 2 → ℝ}
    (hα : IsLorentzUnitSpeedOn 1 α I) (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s)
    {r_α : ℝ} (hr : r_α ≠ 0)
    (hκ : ∀ s ∈ I, lorentzFrameCurv 1 α (lorentzOrthoUnit ∘ deriv α) s = r_α) :
    ∃ L : LorentzIso, ∀ s ∈ I, L (α s) = r_α⁻¹ • ![Real.sinh (r_α * s), Real.cosh (r_α * s)] := by
  obtain ⟨L₀, _, -, hθ_cd, hα_eq, hθ'⟩ :=
    spacelike_unitSpeed_integration_signed hI_ne hI_open hI_conv hα hα2
  exact spacelike_const_model_of_angle hI_ne hI_open hI_conv hα hθ_cd hα_eq hr
    fun s hs ↦ (hθ' s hs).trans (hκ s hs)

/-- Principal constant-curvature model for spacelike unit-speed curves (`0 < r_α`). -/
theorem spacelike_const_curvature_model {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → Fin 2 → ℝ} (hα : IsLorentzUnitSpeedOn 1 α I)
    (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s) (hα'' : ∀ s ∈ I, deriv (deriv α) s ≠ 0)
    {r_α : ℝ} (hr : 0 < r_α) (hκ : ∀ s ∈ I, lorentzPrincipalCurv α s = r_α) :
    ∃ L : LorentzIso, ∀ s ∈ I, L (α s) = r_α⁻¹ • ![Real.sinh (r_α * s), Real.cosh (r_α * s)] := by
  obtain ⟨L₀, _, hθ_cd, hα_eq, hθ'⟩ :=
    spacelike_unitSpeed_integration hI_ne hI_open hI_conv hα hα2 hα''
  exact spacelike_const_model_of_angle hI_ne hI_open hI_conv hα hθ_cd hα_eq hr.ne'
    fun s hs ↦ (hθ' s hs).trans (hκ s hs)

/-- Constant-curvature model for timelike unit-speed curves (signed curvature `r_α ≠ 0`). -/
theorem timelike_const_curvature_model_of_signed {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {α : ℝ → Fin 2 → ℝ}
    (hα : IsLorentzUnitSpeedOn (-1) α I) (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s)
    {r_α : ℝ} (hr : r_α ≠ 0)
    (hκ : ∀ s ∈ I, lorentzFrameCurv (-1) α (lorentzOrthoUnit ∘ deriv α) s = r_α) :
    ∃ L : LorentzIso, ∀ s ∈ I, L (α s) = r_α⁻¹ • ![Real.cosh (r_α * s), Real.sinh (r_α * s)] := by
  obtain ⟨L₀, _, -, hθ_cd, hα_eq, hθ'⟩ :=
    timelike_unitSpeed_integration_signed hI_ne hI_open hI_conv hα hα2
  exact timelike_const_model_of_angle hI_ne hI_open hI_conv hα hθ_cd hα_eq hr
    fun s hs ↦ (hθ' s hs).trans (hκ s hs)

/-- Principal constant-curvature model for timelike unit-speed curves (`0 < r_α`). -/
theorem timelike_const_curvature_model {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → Fin 2 → ℝ} (hα : IsLorentzUnitSpeedOn (-1) α I)
    (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s) (hα'' : ∀ s ∈ I, deriv (deriv α) s ≠ 0)
    {r_α : ℝ} (hr : 0 < r_α) (hκ : ∀ s ∈ I, lorentzPrincipalCurv α s = r_α) :
    ∃ L : LorentzIso, ∀ s ∈ I, L (α s) = r_α⁻¹ • ![Real.cosh (r_α * s), Real.sinh (r_α * s)] := by
  obtain ⟨L₀, _, hθ_cd, hα_eq, hθ'⟩ :=
    timelike_unitSpeed_integration hI_ne hI_open hI_conv hα hα2 hα''
  exact timelike_const_model_of_angle hI_ne hI_open hI_conv hα hθ_cd hα_eq hr.ne'
    fun s hs ↦ (hθ' s hs).trans (hκ s hs)

private lemma eq_intervalIntegral_of_deriv_eq {I : Set ℝ}
    (hI_conv : Convex ℝ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) {f g : ℝ → ℝ}
    (hf : ∀ s ∈ I, DifferentiableAt ℝ f s) (hg : ContinuousOn g I)
    (hderiv : ∀ s ∈ I, deriv f s = g s) (s : ℝ) (hs : s ∈ I) :
    f s - f s₀ = ∫ u in s₀..s, g u := by
  have hsub := hI_conv.ordConnected.uIcc_subset hs₀ hs
  have hint : IntervalIntegrable g MeasureTheory.volume s₀ s :=
    (hg.mono hsub).intervalIntegrable
  have hhd : ∀ u ∈ Set.uIcc s₀ s, HasDerivAt f (g u) u := fun u hu ↦
    hderiv u (hsub hu) ▸ (hf u (hsub hu)).hasDerivAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hint).symm

private lemma integral_param_of_deriv {I : Set ℝ} (hI_conv : Convex ℝ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    {α : ℝ → Fin 2 → ℝ} (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s)
    (L₀ : LorentzIso) {g₀ g₁ : ℝ → ℝ} (hg₀ : ContinuousOn g₀ I) (hg₁ : ContinuousOn g₁ I)
    (hder : ∀ s ∈ I, deriv (L₀ ∘ α) s = ![g₀ s, g₁ s]) :
    let L := (LorentzIso.ofTrans (-(L₀ (α s₀)))).comp L₀
    ∀ s ∈ I, L (α s) = ![∫ u in s₀..s, g₀ u, ∫ u in s₀..s, g₁ u] := by
  intro L s hs
  have hL_eq : L (α s) = L₀ (α s) - L₀ (α s₀) := by
    simp only [L, LorentzIso.comp_apply, LorentzIso.ofTrans_apply]; abel
  have hdiff : ∀ t ∈ I, DifferentiableAt ℝ (L₀ ∘ α) t := fun t ht ↦
    ((L₀.contDiffAt_comp (hα2 t ht)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero
  rw [hL_eq]
  ext i; fin_cases i
  · exact eq_intervalIntegral_of_deriv_eq hI_conv hs₀
      (fun t ht ↦ differentiableAt_pi.mp (hdiff t ht) 0) hg₀
      (fun t ht ↦ by
        have h0 := (hasDerivAt_pi.mp (hdiff t ht).hasDerivAt 0).deriv
        simpa [hder t ht] using h0) s hs
  · exact eq_intervalIntegral_of_deriv_eq hI_conv hs₀
      (fun t ht ↦ differentiableAt_pi.mp (hdiff t ht) 1) hg₁
      (fun t ht ↦ by
        have h1 := (hasDerivAt_pi.mp (hdiff t ht).hasDerivAt 1).deriv
        simpa [hder t ht] using h1) s hs

/-- Explicit `intervalIntegral` parametrization (`dualcurves.tex`, lines 144--147) for a `C^2`
unit-speed spacelike curve with `α'' ≠ 0` on open convex `I` and basepoint `s₀ ∈ I`. -/
theorem spacelike_unitSpeed_integral_param {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {α : ℝ → Fin 2 → ℝ} (hα : IsLorentzUnitSpeedOn 1 α I)
    (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s) (hα'' : ∀ s ∈ I, deriv (deriv α) s ≠ 0) :
    ∃ (L : LorentzIso) (θ : ℝ → ℝ), (∀ s ∈ I, ContDiffAt ℝ 1 θ s) ∧
      (∀ s ∈ I, deriv θ s = lorentzPrincipalCurv α s) ∧
      (∀ s ∈ I, L (α s) =
        ![∫ u in s₀..s, Real.cosh (θ u), ∫ u in s₀..s, Real.sinh (θ u)]) := by
  obtain ⟨L₀, θ, hθ_cd, hα_eq, hθ'⟩ :=
    spacelike_unitSpeed_integration ⟨s₀, hs₀⟩ hI_open hI_conv hα hα2 hα''
  have hθ_cont : ContinuousOn θ I := fun s hs ↦ (hθ_cd s hs).continuousAt.continuousWithinAt
  exact ⟨(LorentzIso.ofTrans (-(L₀ (α s₀)))).comp L₀, θ, hθ_cd, hθ',
    integral_param_of_deriv hI_conv hs₀ hα2 L₀
      (Real.continuous_cosh.comp_continuousOn hθ_cont)
      (Real.continuous_sinh.comp_continuousOn hθ_cont) hα_eq⟩

/-- Explicit `intervalIntegral` parametrization (`dualcurves.tex`, lines 148--151) for a `C^2`
unit-speed timelike curve with `α'' ≠ 0` on open convex `I` and basepoint `s₀ ∈ I`. -/
theorem timelike_unitSpeed_integral_param {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {α : ℝ → Fin 2 → ℝ} (hα : IsLorentzUnitSpeedOn (-1) α I)
    (hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 α s) (hα'' : ∀ s ∈ I, deriv (deriv α) s ≠ 0) :
    ∃ (L : LorentzIso) (θ : ℝ → ℝ), (∀ s ∈ I, ContDiffAt ℝ 1 θ s) ∧
      (∀ s ∈ I, deriv θ s = lorentzPrincipalCurv α s) ∧
      (∀ s ∈ I, L (α s) =
        ![∫ u in s₀..s, Real.sinh (θ u), ∫ u in s₀..s, Real.cosh (θ u)]) := by
  obtain ⟨L₀, θ, hθ_cd, hα_eq, hθ'⟩ :=
    timelike_unitSpeed_integration ⟨s₀, hs₀⟩ hI_open hI_conv hα hα2 hα''
  have hθ_cont : ContinuousOn θ I := fun s hs ↦ (hθ_cd s hs).continuousAt.continuousWithinAt
  exact ⟨(LorentzIso.ofTrans (-(L₀ (α s₀)))).comp L₀, θ, hθ_cd, hθ',
    integral_param_of_deriv hI_conv hs₀ hα2 L₀
      (Real.continuous_sinh.comp_continuousOn hθ_cont)
      (Real.continuous_cosh.comp_continuousOn hθ_cont) hα_eq⟩

end Papers.arxiv_2512_01593
