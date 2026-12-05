module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Kenderov, Oleg Mushkarov, Nikolai
   Nikolov, "A Generalization of a Classical Geometric Extremum Problem", arXiv:2506.07252,
   https://arxiv.org/abs/2506.07252. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2506_07252.PlanarGeometry

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Exterior Point `O` and the Concurrent Perpendiculars Property in the Plane

This module formalizes Subsection 2.2 of Kenderov, Mushkarov, and Nikolov (`arXiv:2506.07252`,
lines 677–853), covering exterior base points `O`:

- Exterior angle chord length `angleExteriorChord` on its open domain `angleExteriorDomain`,
  **Proposition 14** (`\label{CPP O outside}`, `prop_cpp_angle_exterior`), and **Remark 15**
  (`\label{ostar}`, `remark_angle_exterior_obtuse`).
- Supporting lines (`IsPlaneSupportingLine`), tangent lines (`IsPlaneTangentLine`), smooth
  planar convex sets (`IsSmoothPlaneConvex`), and tangent polar linearization
  (`lemma_polar_tangent_linearization`).
- **Proposition 16** (`\label{tilde O outside}`, `prop_cpp_exterior_min`), **Proposition 17**
  (`\label{max O outside}`, `prop_cpp_exterior_smooth`), and **Lemma 18** (`\label{observe1}`,
  `lemma_exterior_parallel_tangents_perp`) for exterior points relative to convex sets.

## Main declarations

- `angleExteriorChord`, `angleExteriorDomain`, `hasDerivAt_angleExteriorChord`.
- `prop_cpp_angle_exterior`, `remark_angle_exterior_obtuse`.
- `IsPlaneSupportingLine`, `IsPlaneTangentLine`, `IsSmoothPlaneConvex`.
- `exteriorChordDomain`, `exteriorFarEndpoint`, `exteriorNearEndpoint`, `exteriorChordLength`.
- `prop_cpp_exterior_min`, `prop_cpp_exterior_smooth`, `lemma_exterior_parallel_tangents_perp`.

## Source correspondence

`kmn.tex`:
- `\label{linearization}` (lines 532–572): `lemma_polar_tangent_linearization`.
- Subsection 2.2 setup (lines 679–701): `angleExteriorChord`, `angleExteriorDomain`.
- `\label{CPP O outside}` (lines 707–731): `prop_cpp_angle_exterior`.
- `\label{ostar}` (lines 733–736): `remark_angle_exterior_obtuse`.
- `\label{tilde O outside}` (lines 745–773): `prop_cpp_exterior_min`.
- `\label{max O outside}` (lines 786–809): `prop_cpp_exterior_smooth`.
- `\label{observe1}` (lines 812–821): `lemma_exterior_parallel_tangents_perp`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-! ### Exterior angle chord function, Proposition 14, and Remark 15 -/

section ExteriorAngle

private lemma cos_pos_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩

private lemma mem_Ioo_neg_pi_div_two {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hφ.1], hφ.2⟩

/-- Intercepted chord length `g(φ) = |OA(φ)| - |OB(φ)|` for an angle of measure `θ ∈ (0, π)`
when `O` lies outside the angle and its opposite angle at distances `d₁, d₂ > 0` from the lines
containing the arms (`kmn.tex`, line 698). -/
@[expose] noncomputable def angleExteriorChord (d₁ d₂ θ φ : ℝ) : ℝ :=
  polarLineRadius d₁ φ - polarLineRadius d₂ (φ - θ)

lemma angleExteriorChord_def (d₁ d₂ θ φ : ℝ) :
    angleExteriorChord d₁ d₂ θ φ = polarLineRadius d₁ φ - polarLineRadius d₂ (φ - θ) := rfl

/-- Open angular domain `(-π/2 + ∠OEO', π/2)` on which `l(φ)` intersects both arms of the angle
with `B(φ) ∈ (O, A(φ))` (`kmn.tex`, lines 699–700). -/
def angleExteriorDomain (d₁ d₂ θ : ℝ) : Set ℝ :=
  {φ : ℝ | φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
    φ - θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
    polarLineRadius d₂ (φ - θ) < polarLineRadius d₁ φ}

lemma mem_angleExteriorDomain_iff {d₁ d₂ θ φ : ℝ} :
    φ ∈ angleExteriorDomain d₁ d₂ θ ↔ φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      φ - θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      polarLineRadius d₂ (φ - θ) < polarLineRadius d₁ φ := Iff.rfl

lemma isOpen_angleExteriorDomain (d₁ d₂ θ : ℝ) : IsOpen (angleExteriorDomain d₁ d₂ θ) := by
  have hU : IsOpen ({φ : ℝ | φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)} ∩
      {φ : ℝ | φ - θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)}) :=
    isOpen_Ioo.inter (isOpen_Ioo.preimage (by fun_prop))
  refine isOpen_iff_mem_nhds.mpr fun φ hφ ↦ ?_
  have hc1 : ContinuousAt (polarLineRadius d₁) φ := (lemma_L1_deriv hφ.1).continuousAt
  have hc2 : ContinuousAt (fun ψ ↦ polarLineRadius d₂ (ψ - θ)) φ :=
    (lemma_L1_deriv hφ.2.1).continuousAt.comp_of_eq
      (Continuous.continuousAt (by fun_prop : Continuous fun ψ : ℝ ↦ ψ - θ)) rfl
  filter_upwards [hc2.eventually_lt hc1 hφ.2.2, hU.mem_nhds ⟨hφ.1, hφ.2.1⟩] with ψ hlt hψU
  exact ⟨hψU.1, hψU.2, hlt⟩

lemma convex_angleExteriorDomain {d₁ d₂ θ : ℝ} (hd₁ : 0 < d₁) (_hd₂ : 0 < d₂)
    (hθ : θ ∈ Ioo 0 Real.pi) : Convex ℝ (angleExteriorDomain d₁ d₂ θ) := by
  intro x hx y hy a b ha hb hab
  have hc1 := (convex_Ioo (-Real.pi / 2) (Real.pi / 2)) hx.1 hy.1 ha hb hab
  have hc2 : (a • x + b • y) - θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
    rw [show (a • x + b • y) - θ = a • (x - θ) + b • (y - θ) by
      simp only [smul_eq_mul]; linear_combination θ * hab]
    exact (convex_Ioo (-Real.pi / 2) (Real.pi / 2)) hx.2.1 hy.2.1 ha hb hab
  refine ⟨hc1, hc2, ?_⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hlt_of : ∀ φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      φ - θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      (polarLineRadius d₂ (φ - θ) < polarLineRadius d₁ φ ↔
        (d₂ - d₁ * Real.cos θ) / (d₁ * Real.sin θ) < Real.tan φ) := by
    intro φ hφ1 hφ2
    have hcp := cos_pos_of_mem_Ioo hφ1; have hcm := cos_pos_of_mem_Ioo hφ2
    rw [polarLineRadius_def, polarLineRadius_def, div_lt_iff₀ (mul_pos hd₁ hsin),
      Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, lt_div_iff₀ hcp,
      ← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ hcm hcp, Real.cos_sub]
    constructor <;> intro h <;> linarith
  have htx := (hlt_of x hx.1 hx.2.1).mp hx.2.2; have hty := (hlt_of y hy.1 hy.2.1).mp hy.2.2
  refine (hlt_of (a • x + b • y) hc1 hc2).mpr ?_
  have htan_le : ∀ {z : ℝ}, z ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      z ≤ a * x + b * y → Real.tan z ≤ Real.tan (a * x + b * y) := fun hz hle ↦
    Real.strictMonoOn_tan.monotoneOn (mem_Ioo_neg_pi_div_two hz) (mem_Ioo_neg_pi_div_two hc1) hle
  simp only [smul_eq_mul] at hc1 ⊢
  rcases le_total x y with hxy | hyx
  · exact lt_of_lt_of_le htx (htan_le hx.1
      (by nlinarith [show a * x + b * x = x by linear_combination x * hab]))
  · exact lt_of_lt_of_le hty (htan_le hy.1
      (by nlinarith [show a * y + b * y = y by linear_combination y * hab]))

lemma hasDerivAt_angleExteriorChord {d₁ d₂ θ φ : ℝ}
    (hφ : φ ∈ angleExteriorDomain d₁ d₂ θ) :
    HasDerivAt (angleExteriorChord d₁ d₂ θ)
      (polarLineRadius d₁ φ * Real.tan φ - polarLineRadius d₂ (φ - θ) * Real.tan (φ - θ)) φ := by
  convert (lemma_L1_deriv (d := d₁) hφ.1).sub (HasDerivAt.comp_of_eq φ
    (lemma_L1_deriv (d := d₂) (φ := φ - θ) hφ.2.1) ((hasDerivAt_id φ).sub_const θ) rfl) using 1
  · funext ψ; simp [angleExteriorChord, sub_eq_add_neg]
  · ring

private lemma deriv_angleExteriorChord_pos_of_nonneg {d₁ d₂ θ φ : ℝ}
    (hd₂ : 0 < d₂) (hθ : 0 < θ) (hφ : φ ∈ angleExteriorDomain d₁ d₂ θ) (hφ0 : 0 ≤ φ) :
    0 < deriv (angleExteriorChord d₁ d₂ θ) φ := by
  rw [(hasDerivAt_angleExteriorChord hφ).deriv, sub_pos]
  have htan_lt := Real.strictMonoOn_tan (mem_Ioo_neg_pi_div_two hφ.2.1)
    (mem_Ioo_neg_pi_div_two hφ.1) (by linarith)
  have htan_nonneg : 0 ≤ Real.tan φ := Real.tan_zero ▸ Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos⟩ (mem_Ioo_neg_pi_div_two hφ.1) hφ0
  calc polarLineRadius d₂ (φ - θ) * Real.tan (φ - θ)
      < polarLineRadius d₂ (φ - θ) * Real.tan φ :=
        mul_lt_mul_of_pos_left htan_lt (polarLineRadius_pos hd₂ hφ.2.1)
    _ ≤ polarLineRadius d₁ φ * Real.tan φ := mul_le_mul_of_nonneg_right hφ.2.2.le htan_nonneg

private lemma polar_perp_proj {O : E2} {d α φp ψ : ℝ}
    (hφp : φp ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hsum : α + φp = ψ) :
    ⟪rot90 (unitDir α), rot90 (unitDir ψ)⟫_ℝ ≠ 0 ∧
    ⟪rot90 (unitDir α), (O + polarLineRadius d φp • unitDir ψ) - O⟫_ℝ /
      ⟪rot90 (unitDir α), rot90 (unitDir ψ)⟫_ℝ = polarLineRadius d φp * Real.tan φp := by
  subst hsum
  refine ⟨by rw [inner_rot90_rot90, inner_unitDir, show α - (α + φp) = -φp by ring, Real.cos_neg]
             exact (cos_pos_of_mem_Ioo hφp).ne', ?_⟩
  rw [add_sub_cancel_left, inner_smul_right, inner_rot90_unitDir, inner_rot90_rot90,
    inner_unitDir, show α + φp - α = φp by ring, show α - (α + φp) = -φp by ring,
    Real.cos_neg, Real.tan_eq_sin_div_cos, mul_div_assoc]

/-- **Proposition 14** (`\label{CPP O outside}`, `kmn.tex` lines 707–731):
for an angle of measure `θ ∈ (0, π/2)` and an exterior point `O` at distances `d₁, d₂ > 0` from
the lines containing its arms, on the open domain `angleExteriorDomain d₁ d₂ θ`:
1. `g'(φ) = 0` holds if and only if CPP holds for `l₁, l₂, l(φ)` at `A(φ), B(φ), O`.
2. In particular, CPP holds whenever `g` has a local minimum or local maximum at `φ`.
3. `g'(φ) > 0` for `φ ≥ 0`, so `g` is strictly increasing on
   `angleExteriorDomain d₁ d₂ θ ∩ [0, ∞)`. -/
theorem prop_cpp_angle_exterior {O : E2} {d₁ d₂ θ α : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    let l₁ := AffineSubspace.mk' (O + d₁ • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)})
    let l₂ := AffineSubspace.mk' (O + d₂ • unitDir (α + θ))
      (Submodule.span ℝ {rot90 (unitDir (α + θ))})
    let A := fun φ ↦ O + polarLineRadius d₁ φ • unitDir (α + φ)
    let B := fun φ ↦ O + polarLineRadius d₂ (φ - θ) • unitDir (α + φ)
    let g := angleExteriorChord d₁ d₂ θ
    let dom := angleExteriorDomain d₁ d₂ θ
    (∀ φ ∈ dom,
      deriv g φ = 0 ↔ ConcurrentPerpendiculars l₁ l₂ (rayLine O (α + φ)) (A φ) (B φ) O) ∧
    (∀ φ ∈ dom, (IsLocalMin g φ ∨ IsLocalMax g φ) →
      ConcurrentPerpendiculars l₁ l₂ (rayLine O (α + φ)) (A φ) (B φ) O) ∧
    (∀ φ ∈ dom, 0 ≤ φ → 0 < deriv g φ) ∧
    StrictMonoOn g (dom ∩ Ici 0) := by
  intro l₁ l₂ A B g dom
  have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hcpp : ∀ φ ∈ dom,
      deriv g φ = 0 ↔ ConcurrentPerpendiculars l₁ l₂ (rayLine O (α + φ)) (A φ) (B φ) O := by
    intro φ hφ
    obtain ⟨h1_rot, hs1⟩ := polar_perp_proj (O := O) (d := d₁) hφ.1 rfl
    obtain ⟨h2_rot, hs2⟩ :=
      polar_perp_proj (O := O) (d := d₂) hφ.2.1 (by ring : α + θ + (φ - θ) = α + φ)
    have hiff := concurrentPerpendiculars_iff_perp_points_eq
      (P₁ := O + d₁ • unitDir α) (P₂ := O + d₂ • unitDir (α + θ))
      (A₀ := A φ) (B₀ := B φ) (O := O) h1_rot h2_rot
    dsimp only at hiff
    rw [(hasDerivAt_angleExteriorChord hφ).deriv, sub_eq_zero, hiff]
    dsimp only [A, B]; rw [hs1, hs2]
  refine ⟨hcpp,
    fun φ hφ h ↦ (hcpp φ hφ).mp (h.elim IsLocalMin.deriv_eq_zero IsLocalMax.deriv_eq_zero),
    fun φ hφ hφ0 ↦ deriv_angleExteriorChord_pos_of_nonneg hd₂ hθ.1 hφ hφ0,
    strictMonoOn_of_deriv_pos ((convex_angleExteriorDomain hd₁ hd₂ hθ_pi).inter (convex_Ici 0))
      (fun φ hφ ↦ (hasDerivAt_angleExteriorChord hφ.1).continuousAt.continuousWithinAt)
      fun φ hφ ↦ deriv_angleExteriorChord_pos_of_nonneg hd₂ hθ.1
        (interior_subset hφ).1 (interior_subset hφ).2⟩

/-- **Remark 15** (`\label{ostar}`, `kmn.tex` lines 733–736):
when `π/2 ≤ θ < π`, every `φ` in the domain satisfies `φ > 0`, so `g'(φ) > 0` everywhere on its
domain, `g` is strictly increasing on its domain, and `g` has no critical points or local
extrema. -/
theorem remark_angle_exterior_obtuse {d₁ d₂ θ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hθ : θ ∈ Ico (Real.pi / 2) Real.pi) :
    let g := angleExteriorChord d₁ d₂ θ
    let dom := angleExteriorDomain d₁ d₂ θ
    (∀ φ ∈ dom, 0 < deriv g φ) ∧ StrictMonoOn g dom ∧ (∀ φ ∈ dom, ¬ IsLocalExtr g φ) := by
  intro g dom
  have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hpos : ∀ φ ∈ dom, 0 < deriv g φ := fun φ hφ ↦
    deriv_angleExteriorChord_pos_of_nonneg hd₂ hθ_pi.1 hφ (by linarith [hφ.2.1.1, hθ.1])
  refine ⟨hpos, strictMonoOn_of_deriv_pos (convex_angleExteriorDomain hd₁ hd₂ hθ_pi)
    (fun φ hφ ↦ (hasDerivAt_angleExteriorChord hφ).continuousAt.continuousWithinAt)
    (fun φ hφ ↦ hpos φ (interior_subset hφ)),
    fun φ hφ hextr ↦ by linarith [hextr.deriv_eq_zero, hpos φ hφ]⟩

end ExteriorAngle

/-! ### Supporting lines, tangent lines, smooth plane convex sets, and polar linearization -/

section PlanarConvexBoundary

/-- A line `p` in `E2` is supporting for `C` at `P` if `P ∈ C`, `p` is a 1-dimensional affine
subspace containing `P`, and `C` lies in one of the two closed half-planes determined by `p`
(`kmn.tex`, lines 366–367). -/
def IsPlaneSupportingLine (C : Set E2) (P : E2) (p : AffineSubspace ℝ E2) : Prop :=
  P ∈ C ∧ ∃ n : E2, n ≠ 0 ∧
    p = AffineSubspace.mk' P (Submodule.span ℝ {rot90 n}) ∧
    ∀ X ∈ C, ⟪n, X - P⟫_ℝ ≤ 0

lemma isPlaneSupportingLine_iff {C : Set E2} {P : E2} {p : AffineSubspace ℝ E2} :
    IsPlaneSupportingLine C P p ↔ P ∈ C ∧ ∃ n : E2, n ≠ 0 ∧
      p = AffineSubspace.mk' P (Submodule.span ℝ {rot90 n}) ∧ ∀ X ∈ C, ⟪n, X - P⟫_ℝ ≤ 0 := Iff.rfl

/-- A line `p` in `E2` is tangent to `frontier C` at `P` if `P ∈ frontier C`, `p` passes
through `P` with unit tangent `e₁ = rot90 n` and unit normal `n`, and near `P`, `frontier C`
coincides with `{P + t • e₁ + h(t) • (-n)}` for a continuous function `h` differentiable at `0`
with `h(0) = h'(0) = 0` (`kmn.tex`, lines 477–488). -/
def IsPlaneTangentLine (C : Set E2) (P : E2) (p : AffineSubspace ℝ E2) : Prop :=
  P ∈ frontier C ∧ ∃ (n : E2) (r δ : ℝ) (h : ℝ → ℝ),
    ‖n‖ = 1 ∧ 0 < r ∧ 0 < δ ∧
    p = AffineSubspace.mk' P (Submodule.span ℝ {rot90 n}) ∧
    ContinuousOn h (Ioo (-δ) δ) ∧ h 0 = 0 ∧ HasDerivAt h 0 0 ∧
    ∀ X ∈ Metric.ball P r,
      (X ∈ frontier C ↔
        ⟪rot90 n, X - P⟫_ℝ ∈ Ioo (-δ) δ ∧ ⟪-n, X - P⟫_ℝ = h ⟪rot90 n, X - P⟫_ℝ)

lemma isPlaneTangentLine_iff {C : Set E2} {P : E2} {p : AffineSubspace ℝ E2} :
    IsPlaneTangentLine C P p ↔ P ∈ frontier C ∧ ∃ (n : E2) (r δ : ℝ) (h : ℝ → ℝ),
      ‖n‖ = 1 ∧ 0 < r ∧ 0 < δ ∧ p = AffineSubspace.mk' P (Submodule.span ℝ {rot90 n}) ∧
      ContinuousOn h (Ioo (-δ) δ) ∧ h 0 = 0 ∧ HasDerivAt h 0 0 ∧
      ∀ X ∈ Metric.ball P r, (X ∈ frontier C ↔
        ⟪rot90 n, X - P⟫_ℝ ∈ Ioo (-δ) δ ∧ ⟪-n, X - P⟫_ℝ = h ⟪rot90 n, X - P⟫_ℝ) := Iff.rfl

/-- A convex set `D` in `E2` is smooth if every boundary point `P ∈ frontier D` admits a tangent
line (`kmn.tex`, lines 591–593). -/
def IsSmoothPlaneConvex (D : Set E2) : Prop :=
  Convex ℝ D ∧ ∀ P ∈ frontier D, ∃ p : AffineSubspace ℝ E2, IsPlaneTangentLine D P p

lemma isSmoothPlaneConvex_iff {D : Set E2} :
    IsSmoothPlaneConvex D ↔
      Convex ℝ D ∧ ∀ P ∈ frontier D, ∃ p : AffineSubspace ℝ E2, IsPlaneTangentLine D P p :=
  Iff.rfl

private lemma unitDir_add_eq (α φ : ℝ) :
    unitDir (α + φ) = Real.cos φ • unitDir α + Real.sin φ • rot90 (unitDir α) := by
  ext i; fin_cases i <;>
    simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_add, Real.sin_add] <;> ring

private lemma continuous_unitDir_add (α : ℝ) : Continuous (fun φ ↦ unitDir (α + φ)) := by
  rw [show (fun φ ↦ unitDir (α + φ)) = _ from funext (unitDir_add_eq α)]; fun_prop

private lemma norm_eq_one_sq {u : E2} (hu : ‖u‖ = 1) : u 0 ^ 2 + u 1 ^ 2 = 1 := by
  have h1 := congr_arg (fun x : ℝ ↦ x ^ 2) hu
  rw [one_pow, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at h1
  simp only [RCLike.inner_apply, conj_trivial] at h1; linarith [sq (u 0), sq (u 1)]

private lemma unitDir_arg_of_norm_one {u : E2} (hu : ‖u‖ = 1) :
    unitDir (Complex.arg ⟨u 0, u 1⟩) = u := by
  have hnorm_z : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; linarith [norm_eq_one_sq hu]
  have hz_ne : (⟨u 0, u 1⟩ : ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at hnorm_z
  ext i; fin_cases i
  · simpa [unitDir_apply_zero, hnorm_z] using Complex.cos_arg hz_ne
  · simpa [unitDir_apply_one, hnorm_z] using Complex.sin_arg ⟨u 0, u 1⟩

private lemma span_rot90_smul_eq {u : E2} {c : ℝ} (hc : c ≠ 0) :
    Submodule.span ℝ {rot90 (c • u)} = Submodule.span ℝ {rot90 u} := by
  rw [rot90_smul]; exact Submodule.span_singleton_smul_eq hc.isUnit _

private lemma affineLine_eq_iff_normal_collinear {P n₁ n₂ : E2} (_hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    AffineSubspace.mk' P (Submodule.span ℝ {rot90 n₁}) =
      AffineSubspace.mk' P (Submodule.span ℝ {rot90 n₂}) ↔ ∃ c : ℝ, n₂ = c • n₁ := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hdir := congr_arg AffineSubspace.direction heq
    simp only [AffineSubspace.direction_mk'] at hdir
    rcases Submodule.mem_span_singleton.mp
      (hdir ▸ Submodule.subset_span (mem_singleton (rot90 n₂))) with ⟨c, hc⟩
    have hc' := congr_arg rot90 hc; simp only [rot90_rot90, rot90_smul] at hc'
    exact ⟨c, neg_inj.mp (by simpa [smul_neg] using hc'.symm)⟩
  · rw [hc]; congr 1; exact (span_rot90_smul_eq fun h ↦ hn₂ (by simp [hc, h])).symm

private lemma exists_isPlaneSupportingLine {C : Set E2} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty) {P : E2} (hP : P ∈ frontier C) :
    ∃ p : AffineSubspace ℝ E2, IsPlaneSupportingLine C P p := by
  have hP_C : P ∈ C := hC_closed.closure_eq ▸ frontier_subset_closure hP
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC_conv.interior isOpen_interior hP.2
  set n : E2 := (InnerProductSpace.toDual ℝ E2).symm f
  have hfn : ∀ X : E2, f X = ⟪n, X⟫_ℝ := fun X ↦
    (InnerProductSpace.toDual_symm_apply (x := X) (y := f)).symm
  have hn_ne : n ≠ 0 := fun hn0 ↦ by
    obtain ⟨X₀, hX₀⟩ := hC_int
    have hlt := hf X₀ hX₀; simp [hfn, hn0] at hlt
  refine ⟨AffineSubspace.mk' P (Submodule.span ℝ {rot90 n}), hP_C, n, hn_ne, rfl, fun X hX ↦ ?_⟩
  have hle : f X ≤ f P := ((isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
    fun Y hY ↦ (hf Y hY).le) (by
      rwa [hC_conv.closure_interior_eq_closure_of_nonempty_interior hC_int, hC_closed.closure_eq])
  rw [hfn, hfn] at hle; rw [inner_sub_right]; linarith

private lemma basis_expand_plane {n : E2} (hn : ‖n‖ = 1) (v : E2) :
    v = ⟪rot90 n, v⟫_ℝ • rot90 n + ⟪-n, v⟫_ℝ • (-n) := by
  have hn_sq := norm_eq_one_sq hn
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, rot90_apply_zero, rot90_apply_one,
      inner_neg_left, RCLike.inner_apply, conj_trivial]
  · linear_combination -v 0 * hn_sq
  · linear_combination -v 1 * hn_sq

private lemma tangent_eq_supporting_line {C : Set E2} (hC_closed : IsClosed C) {P : E2}
    {p l : AffineSubspace ℝ E2} (hp_tan : IsPlaneTangentLine C P p)
    (hl_sup : IsPlaneSupportingLine C P l) : p = l := by
  rcases hp_tan with
    ⟨_, n, r, δ, h, hn_norm, hr_pos, hδ_pos, hp_eq, hh_cont, hh0, hderiv_h, hgraph⟩
  rcases hl_sup with ⟨_, u, hu_ne, hl_eq, hu_le⟩
  have hn_ne : n ≠ 0 := fun h0 ↦ by simp [h0] at hn_norm
  have hIoo_nhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ_pos
  let X_curve : ℝ → E2 := fun s ↦ P + s • rot90 n + h s • (-n)
  have hX_cont : ContinuousAt X_curve 0 :=
    (continuousAt_const.add (continuous_id.continuousAt.smul continuousAt_const)).add
      ((hh_cont.continuousAt hIoo_nhds).smul continuousAt_const)
  have hineq_ev : ∀ᶠ s in 𝓝 (0 : ℝ), s * ⟪u, rot90 n⟫_ℝ + h s * ⟪u, -n⟫_ℝ ≤ 0 := by
    filter_upwards [hX_cont (by simpa [X_curve, hh0] using Metric.ball_mem_nhds P hr_pos),
      hIoo_nhds] with s hball hs_mem
    have hsub : X_curve s - P = s • rot90 n + h s • (-n) := by dsimp [X_curve]; module
    have hc1 : ⟪rot90 n, X_curve s - P⟫_ℝ = s := by
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_rot90,
        inner_neg_right, inner_rot90_self, real_inner_self_eq_norm_sq, hn_norm]; ring
    have hc2 : ⟪-n, X_curve s - P⟫_ℝ = h s := by
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, inner_neg_left,
        inner_neg_left, inner_neg_right, neg_neg, inner_self_rot90,
        real_inner_self_eq_norm_sq, hn_norm]; ring
    have hle := hu_le (X_curve s) (hC_closed.closure_eq ▸ frontier_subset_closure
      ((hgraph (X_curve s) hball).mpr ⟨by rw [hc1]; exact hs_mem, by rw [hc1, hc2]⟩))
    rwa [hsub, inner_add_right, inner_smul_right, inner_smul_right] at hle
  have htend : Tendsto (fun s : ℝ ↦ ⟪u, rot90 n⟫_ℝ + (s⁻¹ * h s) * ⟪u, -n⟫_ℝ) (𝓝[≠] 0)
      (𝓝 ⟪u, rot90 n⟫_ℝ) := by
    have hs : Tendsto (fun s : ℝ ↦ s⁻¹ * h s) (𝓝[≠] 0) (𝓝 0) := by
      simpa [smul_eq_mul, hh0] using hderiv_h.tendsto_slope_zero
    simpa using (tendsto_const_nhds (x := ⟪u, rot90 n⟫_ℝ)).add
      (hs.mul (tendsto_const_nhds (x := ⟪u, -n⟫_ℝ)))
  have hle_zero : ⟪u, rot90 n⟫_ℝ ≤ 0 := by
    refine le_of_tendsto
      (htend.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ hx.ne')) ?_
    filter_upwards [nhdsWithin_le_nhds hineq_ev, self_mem_nhdsWithin] with s hle (hs : 0 < s)
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hs.le)
    rwa [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, ← mul_assoc] at hmul
  have hge_zero : 0 ≤ ⟪u, rot90 n⟫_ℝ := by
    refine ge_of_tendsto
      (htend.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Iio (0 : ℝ)) ↦ hx.ne)) ?_
    filter_upwards [nhdsWithin_le_nhds hineq_ev, self_mem_nhdsWithin] with s hle (hs : s < 0)
    have hmul := mul_le_mul_of_nonpos_left hle (inv_nonpos.mpr hs.le)
    rwa [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hs.ne, one_mul, ← mul_assoc] at hmul
  have horth : ⟪rot90 n, u⟫_ℝ = 0 := by rw [real_inner_comm]; linarith
  have hu_col : u = (-⟪-n, u⟫_ℝ) • n := by
    have h1 := basis_expand_plane hn_norm u
    rwa [horth, zero_smul, zero_add, smul_neg, ← neg_smul] at h1
  rw [hp_eq, hl_eq]
  exact (affineLine_eq_iff_normal_collinear hn_ne hu_ne).mpr ⟨-⟪-n, u⟫_ℝ, hu_col⟩

private lemma isPlaneSupportingLine_of_tangent {C : Set E2} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty) {P : E2}
    {p : AffineSubspace ℝ E2} (hp_tan : IsPlaneTangentLine C P p) :
    IsPlaneSupportingLine C P p := by
  obtain ⟨l, hl⟩ := exists_isPlaneSupportingLine hC_closed hC_conv hC_int hp_tan.1
  rwa [tangent_eq_supporting_line hC_closed hp_tan hl]

/-- **Lemma 9** (`\label{linearization}`, `kmn.tex` lines 532–572):
if a line `p` at distance `d > 0` from `O` with outward unit normal `unitDir α` is tangent to
`frontier C` at `P₀ = O + polarLineRadius d φ₀ • unitDir (α + φ₀)` (`φ₀ ∈ (-π/2, π/2)`), and a
curve `φ ↦ O + rhoTilde(φ) • unitDir (α + φ)` on `frontier C` satisfies
`rhoTilde(φ) → polarLineRadius d φ₀` as `φ → φ₀`, then `rhoTilde` is differentiable at `φ₀` with
derivative `rhoTilde'(φ₀) = polarLineRadius d φ₀ * tan φ₀ = (polarLineRadius d)'(φ₀)`. -/
theorem lemma_polar_tangent_linearization {C : Set E2} {O P₀ : E2} {d α φ₀ : ℝ}
    {p : AffineSubspace ℝ E2} {rhoTilde : ℝ → ℝ}
    (hd : 0 < d) (hφ₀ : φ₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hp_eq : p = AffineSubspace.mk' (O + d • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)}))
    (hP₀_eq : P₀ = O + polarLineRadius d φ₀ • unitDir (α + φ₀))
    (hp_tan : IsPlaneTangentLine C P₀ p)
    (hcurve_fr : ∀ᶠ φ in 𝓝 φ₀, O + rhoTilde φ • unitDir (α + φ) ∈ frontier C)
    (hρ₀ : rhoTilde φ₀ = polarLineRadius d φ₀)
    (hρ_tendsto : Tendsto rhoTilde (𝓝 φ₀) (𝓝 (polarLineRadius d φ₀))) :
    HasDerivAt rhoTilde (polarLineRadius d φ₀ * Real.tan φ₀) φ₀ := by
  rcases hp_tan with ⟨_, n, r, δ, h, hn_norm, hr_pos, _, hp_eq_n, _, hh0, hderiv_h, hgraph⟩
  have hcos₀_pos : 0 < Real.cos φ₀ := cos_pos_of_mem_Ioo hφ₀
  have hp_P₀ : p = AffineSubspace.mk' P₀ (Submodule.span ℝ {rot90 (unitDir α)}) := by
    rw [hp_eq]
    refine AffineSubspace.ext_of_direction_eq (by simp)
      ⟨O + d • unitDir α, AffineSubspace.self_mem_mk' _ _, ?_⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton,
      vsub_eq_sub, hP₀_eq]
    refine ⟨-(polarLineRadius d φ₀ * Real.sin φ₀), ?_⟩
    rw [unitDir_add_eq, smul_add, smul_smul, polarLineRadius_def,
      inv_mul_cancel_right₀ hcos₀_pos.ne' d]
    module
  obtain ⟨s, rfl⟩ := (affineLine_eq_iff_normal_collinear (unitDir_ne_zero α)
    (fun h0 ↦ by simp [h0] at hn_norm)).mp (hp_P₀.symm.trans hp_eq_n)
  have hs_sq : s ^ 2 = 1 := by
    have h1 := congr_arg (fun x : ℝ ↦ x ^ 2) hn_norm
    rwa [norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, sq_abs, one_pow] at h1
  let t : ℝ → ℝ := fun φ ↦ rhoTilde φ * Real.sin φ
  set p₀ : ℝ := d * Real.tan φ₀
  have hp₀_eq : polarLineRadius d φ₀ * Real.sin φ₀ = p₀ := by
    dsimp [p₀]; rw [polarLineRadius_def, Real.tan_eq_sin_div_cos]; field_simp [hcos₀_pos.ne']
  have ht_tendsto : Tendsto (fun φ ↦ t φ - p₀) (𝓝 φ₀) (𝓝 0) := by
    simpa [hp₀_eq] using (hρ_tendsto.mul Real.continuous_sin.continuousAt).sub
      (tendsto_const_nhds (x := p₀))
  have hball_ev : ∀ᶠ φ in 𝓝 φ₀, O + rhoTilde φ • unitDir (α + φ) ∈ Metric.ball P₀ r :=
    (hP₀_eq ▸ tendsto_const_nhds.add (hρ_tendsto.smul (continuous_unitDir_add α).continuousAt))
      (Metric.ball_mem_nhds P₀ hr_pos)
  have hcos_ev : ∀ᶠ φ in 𝓝 φ₀, 0 < Real.cos φ :=
    Real.continuous_cos.continuousAt (Ioi_mem_nhds hcos₀_pos)
  let h₁ : ℝ → ℝ := fun u ↦ -s * h (s * u)
  have hh₁_0 : h₁ 0 = 0 := by simp [h₁, hh0]
  have hh₁_deriv : HasDerivAt h₁ 0 0 := by
    convert (hderiv_h.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul s)
      (mul_zero s).symm).const_mul (-s) using 1
    · funext u; simp [h₁, neg_mul]
    · ring
  have hrel_ev : ∀ᶠ φ in 𝓝 φ₀, rhoTilde φ * Real.cos φ - d = h₁ (t φ - p₀) := by
    filter_upwards [hcurve_fr, hball_ev] with φ hfr hball
    have hy_eq := ((hgraph _ hball).mp hfr).2
    have hc1 : ⟪rot90 (s • unitDir α), O + rhoTilde φ • unitDir (α + φ) - P₀⟫_ℝ =
        s * (t φ - p₀) := by
      rw [hP₀_eq, add_sub_add_left_eq_sub, rot90_smul, inner_smul_left, conj_trivial,
        inner_sub_right, inner_smul_right, inner_smul_right, inner_rot90_unitDir,
        inner_rot90_unitDir, show α + φ - α = φ by ring, show α + φ₀ - α = φ₀ by ring, hp₀_eq]
    have hc2 : ⟪-(s • unitDir α), O + rhoTilde φ • unitDir (α + φ) - P₀⟫_ℝ =
        -s * (rhoTilde φ * Real.cos φ - d) := by
      rw [hP₀_eq, add_sub_add_left_eq_sub, inner_neg_left, inner_smul_left, conj_trivial,
        inner_sub_right, inner_smul_right, inner_smul_right, inner_unitDir, inner_unitDir,
        show α - (α + φ) = -φ by ring, show α - (α + φ₀) = -φ₀ by ring, Real.cos_neg,
        Real.cos_neg, polarLineRadius_def, inv_mul_cancel_right₀ hcos₀_pos.ne' d]; ring
    rw [hc2, hc1] at hy_eq
    have hmul := congr_arg (fun z : ℝ ↦ -s * z) hy_eq
    dsimp [h₁]; linear_combination hmul - (rhoTilde φ * Real.cos φ - d) * hs_sq
  have htan_deriv : HasDerivAt Real.tan ((Real.cos φ₀)⁻¹ ^ 2) φ₀ := by
    rw [show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    convert (Real.hasDerivAt_sin φ₀).div (Real.hasDerivAt_cos φ₀) hcos₀_pos.ne' using 1
    have := Real.sin_sq_add_cos_sq φ₀; field_simp [hcos₀_pos.ne']; linarith
  have hh₁_comp_deriv : HasDerivAt (fun φ ↦ h₁ (t φ - p₀)) 0 φ₀ := by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]; intro ε hε
    set M : ℝ := (Real.cos φ₀)⁻¹ ^ 2 + 1
    set η : ℝ := min (1 / (2 * (|Real.tan φ₀| + 1))) (ε / (2 * d * M + 1))
    have hη_pos : 0 < η := lt_min (by positivity) (div_pos hε (by positivity))
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hh₁_deriv.tendsto_slope_zero η hη_pos
    obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.tendsto_nhds_nhds.mp ht_tendsto δ₁ hδ₁
    obtain ⟨δ₃, hδ₃, hδ₃_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      htan_deriv.tendsto_slope_zero 1 zero_lt_one
    obtain ⟨δ₄, hδ₄, hδ₄_ev⟩ := Metric.eventually_nhds_iff.mp (hrel_ev.and hcos_ev)
    obtain ⟨δ₅, hδ₅, hδ₅_tan⟩ := Metric.tendsto_nhds_nhds.mp
      htan_deriv.continuousAt.tendsto 1 zero_lt_one
    refine ⟨min (min δ₂ δ₃) (min δ₄ δ₅), lt_min (lt_min hδ₂ hδ₃) (lt_min hδ₄ hδ₅),
      fun φ hφ_dist ↦ ?_⟩
    rcases eq_or_ne φ φ₀ with rfl | hφ_ne
    · simpa [Real.dist_eq] using hε
    · simp only [lt_min_iff] at hφ_dist
      obtain ⟨hrel, hcos_pos⟩ := hδ₄_ev hφ_dist.2.1
      have hh₁_small : |h₁ (t φ - p₀)| ≤ η * |t φ - p₀| := by
        rcases eq_or_ne (t φ - p₀) 0 with hu0 | hune
        · simp [hu0, hh₁_0]
        · have hb := hδ₁_bd hune (by simpa [Real.dist_eq] using hδ₂_bd hφ_dist.1.1)
          rw [Real.dist_eq, sub_zero, smul_eq_mul, abs_mul, abs_inv, zero_add, hh₁_0, sub_zero,
            inv_mul_lt_iff₀ (abs_pos.mpr hune)] at hb; linarith
      have htan_bd : |Real.tan φ| ≤ |Real.tan φ₀| + 1 := by
        have hb := hδ₅_tan hφ_dist.2.2; rw [Real.dist_eq] at hb
        linarith [abs_sub_abs_le_abs_sub (Real.tan φ) (Real.tan φ₀)]
      have htp_id : t φ - p₀ = d * (Real.tan φ - Real.tan φ₀) + h₁ (t φ - p₀) * Real.tan φ := by
        have ht_tan : t φ = (d + h₁ (t φ - p₀)) * Real.tan φ := by
          rw [Real.tan_eq_sin_div_cos, mul_div_assoc', eq_div_iff hcos_pos.ne']
          dsimp [t]; linear_combination Real.sin φ * hrel
        dsimp [p₀]; linarith
      have hη_tan : η * |Real.tan φ| ≤ 1 / 2 := by
        have hle : η ≤ 1 / (2 * (|Real.tan φ₀| + 1)) := min_le_left _ _
        have hmul := (le_div_iff₀ (c := 2 * (|Real.tan φ₀| + 1)) (by positivity)).mp hle
        nlinarith [abs_nonneg (Real.tan φ), abs_nonneg (Real.tan φ₀)]
      have htp_le : |t φ - p₀| ≤ 2 * d * |Real.tan φ - Real.tan φ₀| := by
        have habs :
            |t φ - p₀| ≤ d * |Real.tan φ - Real.tan φ₀| + |h₁ (t φ - p₀)| * |Real.tan φ| := by
          conv_lhs => rw [htp_id]
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hd, abs_mul])
        have h2 : |h₁ (t φ - p₀)| * |Real.tan φ| ≤ (1 / 2) * |t φ - p₀| :=
          (mul_le_mul_of_nonneg_right hh₁_small (abs_nonneg _)).trans
            (by rw [mul_assoc, mul_comm |t φ - p₀|, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right hη_tan (abs_nonneg _))
        linarith
      have htan_slope_bd : |Real.tan φ - Real.tan φ₀| ≤ M * |φ - φ₀| := by
        have hb := hδ₃_bd (sub_ne_zero.mpr hφ_ne) (by simpa [Real.dist_eq] using hφ_dist.1.2)
        rw [Real.dist_eq, smul_eq_mul, add_sub_cancel] at hb
        have htri : |(φ - φ₀)⁻¹ * (Real.tan φ - Real.tan φ₀)| ≤ M := by
          have h1 := abs_sub_abs_le_abs_sub ((φ - φ₀)⁻¹ * (Real.tan φ - Real.tan φ₀))
            ((Real.cos φ₀)⁻¹ ^ 2)
          rw [abs_of_pos (sq_pos_of_pos (inv_pos.mpr hcos₀_pos))] at h1; dsimp [M]; linarith
        rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hφ_ne))] at htri
        linarith
      have hη_eps : η * (2 * d * M) < ε := by
        have hle : η ≤ ε / (2 * d * M + 1) := min_le_right _ _
        have hmul := (le_div_iff₀ (c := 2 * d * M + 1) (by positivity)).mp hle
        nlinarith
      have ht_φ₀ : t φ₀ - p₀ = 0 := by dsimp [t]; rw [hρ₀, hp₀_eq, sub_self]
      rw [Real.dist_eq, sub_zero, ht_φ₀, hh₁_0, sub_zero, smul_eq_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_zero, sub_zero,
        abs_of_nonneg (by positivity : 0 ≤ |φ - φ₀|⁻¹ * |h₁ (t φ - p₀)|),
        inv_mul_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hφ_ne))]
      calc |h₁ (t φ - p₀)| ≤ η * (2 * d * (M * |φ - φ₀|)) :=
            hh₁_small.trans (mul_le_mul_of_nonneg_left
              (htp_le.trans (mul_le_mul_of_nonneg_left htan_slope_bd (by positivity))) hη_pos.le)
        _ < |φ - φ₀| * ε := by
            rw [show η * (2 * d * (M * |φ - φ₀|)) = |φ - φ₀| * (η * (2 * d * M)) by ring]
            exact mul_lt_mul_of_pos_left hη_eps (abs_pos.mpr (sub_ne_zero.mpr hφ_ne))
  have hinv_cos_deriv : HasDerivAt (fun φ ↦ h₁ (t φ - p₀) * (Real.cos φ)⁻¹) 0 φ₀ := by
    have hrel₀ := hrel_ev.self_of_nhds
    rw [hρ₀, polarLineRadius_def, inv_mul_cancel_right₀ hcos₀_pos.ne' d, sub_self] at hrel₀
    convert hh₁_comp_deriv.mul ((Real.hasDerivAt_cos φ₀).inv hcos₀_pos.ne') using 1
    rw [← hrel₀]; ring
  have hsum_deriv : HasDerivAt (polarLineRadius d + fun φ ↦ h₁ (t φ - p₀) * (Real.cos φ)⁻¹)
      (polarLineRadius d φ₀ * Real.tan φ₀) φ₀ := by
    convert (lemma_L1_deriv hφ₀).add hinv_cos_deriv using 1; ring
  refine hsum_deriv.congr_of_eventuallyEq ?_
  filter_upwards [hrel_ev, hcos_ev] with φ hrel hcos_pos
  change rhoTilde φ = polarLineRadius d φ + h₁ (t φ - p₀) * (Real.cos φ)⁻¹
  rw [polarLineRadius_def, ← add_mul,
    show d + h₁ (t φ - p₀) = rhoTilde φ * Real.cos φ by linarith,
    mul_inv_cancel_right₀ hcos_pos.ne']

end PlanarConvexBoundary

/-! ### Exterior point `O` for convex sets: Propositions 16 & 17 and Lemma 18 -/

section ExteriorConvexSets

/-- Angular domain `D` of lines `l(φ)` through `O ∉ C` intersecting `C` in a nondegenerate
closed segment `[Ã(φ), B̃(φ)]` with `B̃(φ) ∈ [O, Ã(φ)]` (`kmn.tex`, lines 740, 778). -/
def exteriorChordDomain (C : Set E2) (O : E2) : Set ℝ :=
  {φ : ℝ | ∃ A B : E2, A ≠ B ∧ (rayLine O φ : Set E2) ∩ C = segment ℝ A B ∧ B ∈ segment ℝ O A}

lemma mem_exteriorChordDomain_iff {C : Set E2} {O : E2} {φ : ℝ} :
    φ ∈ exteriorChordDomain C O ↔
      ∃ A B : E2, A ≠ B ∧ (rayLine O φ : Set E2) ∩ C = segment ℝ A B ∧ B ∈ segment ℝ O A :=
  Iff.rfl

private noncomputable def exteriorEndpointPair (C : Set E2) (O : E2) (φ : ℝ) : E2 × E2 := by
  classical
  exact if h : φ ∈ exteriorChordDomain C O then (h.choose, h.choose_spec.choose) else (O, O)

/-- Far intersection endpoint `Ã(φ)` of `l(φ) ∩ C` with `B̃(φ) ∈ [O, Ã(φ)]`
(`kmn.tex`, line 740). -/
noncomputable def exteriorFarEndpoint (C : Set E2) (O : E2) (φ : ℝ) : E2 :=
  (exteriorEndpointPair C O φ).1

/-- Near intersection endpoint `B̃(φ)` of `l(φ) ∩ C` with `B̃(φ) ∈ [O, Ã(φ)]`
(`kmn.tex`, line 740). -/
noncomputable def exteriorNearEndpoint (C : Set E2) (O : E2) (φ : ℝ) : E2 :=
  (exteriorEndpointPair C O φ).2

/-- Intercepted chord length `g̃(φ) = |OÃ(φ)| - |OB̃(φ)| = |Ã(φ)B̃(φ)|` (`kmn.tex`, line 742). -/
@[expose] noncomputable def exteriorChordLength (C : Set E2) (O : E2) (φ : ℝ) : ℝ :=
  dist O (exteriorFarEndpoint C O φ) - dist O (exteriorNearEndpoint C O φ)

lemma exteriorChordLength_def (C : Set E2) (O : E2) (φ : ℝ) :
    exteriorChordLength C O φ =
      dist O (exteriorFarEndpoint C O φ) - dist O (exteriorNearEndpoint C O φ) := rfl

lemma exteriorEndpoints_spec {C : Set E2} {O : E2} {φ : ℝ} (hφ : φ ∈ exteriorChordDomain C O) :
    exteriorFarEndpoint C O φ ≠ exteriorNearEndpoint C O φ ∧
    (rayLine O φ : Set E2) ∩ C =
      segment ℝ (exteriorFarEndpoint C O φ) (exteriorNearEndpoint C O φ) ∧
    exteriorNearEndpoint C O φ ∈ segment ℝ O (exteriorFarEndpoint C O φ) := by
  dsimp [exteriorFarEndpoint, exteriorNearEndpoint, exteriorEndpointPair]
  split_ifs; exact hφ.choose_spec.choose_spec

private lemma dist_add_smul_unitDir (O : E2) {r : ℝ} (hr : 0 ≤ r) (ψ : ℝ) :
    dist O (O + r • unitDir ψ) = r := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_unitDir, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hr]

private lemma direction_rayLine (O : E2) (φ : ℝ) :
    (rayLine O φ).direction = Submodule.span ℝ {unitDir φ} := by
  ext v
  rw [Submodule.mem_span_singleton, ← AffineSubspace.vadd_mem_iff_mem_direction _
    (self_mem_rayLine O φ), vadd_eq_add, add_comm, mem_rayLine_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, add_left_cancel ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]⟩⟩

private lemma direction_perpLine (p : AffineSubspace ℝ E2) (X : E2) :
    (perpLine p X).direction = p.directionᗮ := by
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction _ (self_mem_perpLine p X),
    vadd_eq_add, mem_perpLine_iff, add_sub_cancel_right, Submodule.mem_orthogonal]

private lemma mem_span_rot90_self (P u : E2) :
    rot90 u ∈ (AffineSubspace.mk' P (Submodule.span ℝ {rot90 u})).direction := by
  rw [AffineSubspace.direction_mk']; exact Submodule.subset_span (mem_singleton _)

private lemma unitDir_add_dir_rel {ψ φ : ℝ} (δ : ℝ)
    (h : unitDir ψ = unitDir φ ∨ unitDir ψ = -unitDir φ) :
    unitDir (ψ + δ) = unitDir (φ + δ) ∨ unitDir (ψ + δ) = -unitDir (φ + δ) := by
  rcases h with h1 | h1
  · left; rw [unitDir_add_eq, unitDir_add_eq, h1]
  · right; rw [unitDir_add_eq, unitDir_add_eq, h1, rot90_neg]; module

private lemma rayLine_eq_of_unitDir_pm {O : E2} {ψ φ : ℝ}
    (h : unitDir ψ = unitDir φ ∨ unitDir ψ = -unitDir φ) : rayLine O ψ = rayLine O φ := by
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨O, self_mem_rayLine O ψ, self_mem_rayLine O φ⟩
  rw [direction_rayLine, direction_rayLine]
  rcases h with h1 | h2
  · rw [h1]
  · rw [h2, ← neg_one_smul ℝ]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num)) _

private lemma rayLine_polar_coords {O P : E2} {φ : ℝ} (hP_ray : P ∈ rayLine O φ) (hP_ne : P ≠ O) :
    ∃ r ψ : ℝ, 0 < r ∧ (unitDir ψ = unitDir φ ∨ unitDir ψ = -unitDir φ) ∧
      P = O + r • unitDir ψ := by
  obtain ⟨t, ht⟩ := mem_rayLine_iff.mp hP_ray
  have ht_ne : t ≠ 0 := fun h ↦ hP_ne (by simp [ht, h])
  have hpi : unitDir (φ + Real.pi) = -unitDir φ := by
    ext i; fin_cases i <;>
      simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_add_pi, Real.sin_add_pi]
  refine ⟨|t|, if 0 < t then φ else φ + Real.pi, abs_pos.mpr ht_ne,
    by split_ifs <;> [exact Or.inl rfl; exact Or.inr hpi], ?_⟩
  split_ifs with hp
  · rw [abs_of_pos hp]; exact ht
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) ht_ne), hpi, ht]; module

private lemma exterior_segment_ray_params {C : Set E2} {O A B : E2} {φ : ℝ}
    (hO : O ∉ C) (hAB : A ≠ B) (hseg : (rayLine O φ : Set E2) ∩ C = segment ℝ A B)
    (hB_seg : B ∈ segment ℝ O A) :
    ∃ ψ : ℝ, (unitDir ψ = unitDir φ ∨ unitDir ψ = -unitDir φ) ∧
      0 < dist O B ∧ dist O B < dist O A ∧
      A = O + dist O A • unitDir ψ ∧ B = O + dist O B • unitDir ψ ∧
      dist O A - dist O B = dist A B ∧
      (∀ r : ℝ, dist O B ≤ r → r ≤ dist O A → O + r • unitDir ψ ∈ segment ℝ A B) ∧
      (∀ X ∈ segment ℝ A B, ∃ r : ℝ, dist O B ≤ r ∧ r ≤ dist O A ∧ X = O + r • unitDir ψ) := by
  have hA_mem : A ∈ (rayLine O φ : Set E2) ∩ C := hseg ▸ left_mem_segment ℝ A B
  have hB_mem : B ∈ (rayLine O φ : Set E2) ∩ C := hseg ▸ right_mem_segment ℝ A B
  obtain ⟨rA, ψ, hrA_pos, hψ_dir, hA_psi_r⟩ :=
    rayLine_polar_coords hA_mem.1 (fun h ↦ hO (h ▸ hA_mem.2))
  obtain ⟨a, b, ha, hb, hab, hB_comb⟩ := hB_seg
  have hB_eq : B = O + (b * rA) • unitDir ψ := by
    rw [← hB_comb, show a = 1 - b by linarith, hA_psi_r]; module
  have hb_pos : 0 < b := lt_of_le_of_ne hb fun h ↦
    hO (by rw [hB_eq, ← h, zero_mul, zero_smul, add_zero] at hB_mem; exact hB_mem.2)
  have hb_lt1 : b < 1 :=
    lt_of_le_of_ne (by linarith) fun h ↦ hAB (by rw [hA_psi_r, hB_eq, h, one_mul])
  have hdistA : dist O A = rA := hA_psi_r ▸ dist_add_smul_unitDir O hrA_pos.le ψ
  have hdistB : dist O B = b * rA :=
    hB_eq ▸ dist_add_smul_unitDir O (mul_nonneg hb_pos.le hrA_pos.le) ψ
  have hdistAB : dist A B = (1 - b) * rA := by
    rw [dist_eq_norm, hA_psi_r, hB_eq,
      show O + rA • unitDir ψ - (O + (b * rA) • unitDir ψ) = ((1 - b) * rA) • unitDir ψ by module,
      norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos (sub_pos.mpr hb_lt1) hrA_pos)]
  have hA_psi : A = O + dist O A • unitDir ψ := hdistA ▸ hA_psi_r
  have hB_psi : B = O + dist O B • unitDir ψ := hdistB ▸ hB_eq
  have hlt : dist O B < dist O A := by rw [hdistB, hdistA]; nlinarith
  refine ⟨ψ, hψ_dir, by rw [hdistB]; exact mul_pos hb_pos hrA_pos, hlt,
    hA_psi, hB_psi, by linarith, ?_, ?_⟩
  · intro r hr1 hr2
    have hden : 0 < dist O A - dist O B := by linarith
    set lam : ℝ := (dist O A - r) / (dist O A - dist O B)
    refine ⟨1 - lam, lam, sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
      div_nonneg (by linarith) hden.le, by ring, ?_⟩
    rw [hA_psi, hB_psi, show (1 - lam) • (O + dist O A • unitDir ψ) +
      lam • (O + dist O B • unitDir ψ) = O + ((1 - lam) * dist O A + lam * dist O B) • unitDir ψ
      by module,
      show (1 - lam) * dist O A + lam * dist O B = r by dsimp [lam]; field_simp [hden.ne']; ring]
  · rintro X ⟨u, v, hu, hv, huv, hX⟩
    refine ⟨u * dist O A + (1 - u) * dist O B, by nlinarith, by nlinarith, ?_⟩
    conv_lhs => rw [← hX, show v = 1 - u by linarith, hA_psi, hB_psi]
    module

lemma exteriorEndpoints_unique {C : Set E2} {O A B : E2} {φ : ℝ}
    (hO : O ∉ C) (hAB : A ≠ B) (hseg : (rayLine O φ : Set E2) ∩ C = segment ℝ A B)
    (hB_seg : B ∈ segment ℝ O A) :
    exteriorFarEndpoint C O φ = A ∧ exteriorNearEndpoint C O φ = B := by
  obtain ⟨hAB', hseg', hB'_seg⟩ := exteriorEndpoints_spec ⟨A, B, hAB, hseg, hB_seg⟩
  set A' := exteriorFarEndpoint C O φ; set B' := exteriorNearEndpoint C O φ
  obtain ⟨ψ, _, _, _, hA_eq, hB_eq, _, _, hmem_seg⟩ :=
    exterior_segment_ray_params hO hAB hseg hB_seg
  obtain ⟨ψ', _, _, _, hA'_eq, hB'_eq, _, _, hmem_seg'⟩ :=
    exterior_segment_ray_params hO hAB' hseg' hB'_seg
  have hseg_eq : segment ℝ A' B' = segment ℝ A B := hseg'.symm.trans hseg
  obtain ⟨rA', _, hrA'_le, hA'_r⟩ := hmem_seg A' (hseg_eq ▸ left_mem_segment ℝ A' B')
  obtain ⟨rB', hrB'_ge, _, hB'_r⟩ := hmem_seg B' (hseg_eq ▸ right_mem_segment ℝ A' B')
  obtain ⟨rA, _, hrA_le, hA_r⟩ := hmem_seg' A (hseg_eq.symm ▸ left_mem_segment ℝ A B)
  obtain ⟨rB, hrB_ge, _, hB_r⟩ := hmem_seg' B (hseg_eq.symm ▸ right_mem_segment ℝ A B)
  have hdA' : dist O A' = rA' := hA'_r ▸ dist_add_smul_unitDir O (by linarith) ψ
  have hdB' : dist O B' = rB' := hB'_r ▸ dist_add_smul_unitDir O (by linarith) ψ
  have hdA : dist O A = rA := hA_r ▸ dist_add_smul_unitDir O (by linarith) ψ'
  have hdB : dist O B = rB := hB_r ▸ dist_add_smul_unitDir O (by linarith) ψ'
  have hdistA_eq : rA' = dist O A := by linarith
  have hdistB_eq : rB' = dist O B := by linarith
  exact ⟨by rw [hA'_r, hdistA_eq, ← hA_eq], by rw [hB'_r, hdistB_eq, ← hB_eq]⟩

lemma exteriorChordLength_eq_dist {C : Set E2} {O : E2} {φ : ℝ}
    (hO : O ∉ C) (hφ : φ ∈ exteriorChordDomain C O) :
    exteriorChordLength C O φ =
      dist (exteriorFarEndpoint C O φ) (exteriorNearEndpoint C O φ) := by
  obtain ⟨hAB, hseg, hB_seg⟩ := exteriorEndpoints_spec hφ
  obtain ⟨_, _, _, _, _, _, hdiff, _, _⟩ := exterior_segment_ray_params hO hAB hseg hB_seg
  exact hdiff

private lemma exteriorEndpoints_mem_frontier {C : Set E2} {O : E2} {φ : ℝ}
    (hC_closed : IsClosed C) (hO : O ∉ C) (hφ : φ ∈ exteriorChordDomain C O) :
    exteriorFarEndpoint C O φ ∈ frontier C ∧ exteriorNearEndpoint C O φ ∈ frontier C := by
  obtain ⟨hAB, hseg, hB_seg⟩ := exteriorEndpoints_spec hφ
  obtain ⟨ψ, hψ_dir, hrB_pos, _, hA_eq, hB_eq, _, _, hmem_seg⟩ :=
    exterior_segment_ray_params hO hAB hseg hB_seg
  set A := exteriorFarEndpoint C O φ; set B := exteriorNearEndpoint C O φ
  have hnot_int : ∀ {t : ℝ}, 0 ≤ t → O + t • unitDir ψ ∈ C →
      ∃ r' : ℝ, dist O B ≤ r' ∧ r' ≤ dist O A ∧ t = r' := fun {t} ht hC ↦ by
    obtain ⟨r', hr1, hr2, hr'⟩ := hmem_seg _ (by rw [← hseg]; exact
      ⟨by rw [← rayLine_eq_of_unitDir_pm hψ_dir]; exact mem_rayLine_iff.mpr ⟨_, rfl⟩, hC⟩)
    have h1 := congr_arg (dist O) hr'
    rw [dist_add_smul_unitDir O ht ψ, dist_add_smul_unitDir O (by linarith) ψ] at h1
    exact ⟨r', hr1, hr2, h1⟩
  refine ⟨⟨by rw [hC_closed.closure_eq]; exact (hseg ▸ left_mem_segment ℝ A B).2,
      fun hA_int ↦ ?_⟩,
    ⟨by rw [hC_closed.closure_eq]; exact (hseg ▸ right_mem_segment ℝ A B).2,
      fun hB_int ↦ ?_⟩⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior A hA_int
    obtain ⟨r', _, hr'_le, h1⟩ := hnot_int (t := dist O A + ε / 2)
      (by positivity : 0 ≤ dist O A + ε / 2) (interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm]; (conv_lhs => arg 1; arg 2; rw [hA_eq])
        rw [show O + (dist O A + ε / 2) • unitDir ψ - (O + dist O A • unitDir ψ) =
          (ε / 2) • unitDir ψ by module, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
          abs_of_pos (half_pos hε)]; linarith)))
    linarith
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior B hB_int
    set δ := min (ε / 2) (dist O B / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hrB_pos)
    obtain ⟨r', hr'_ge, _, h1⟩ := hnot_int (t := dist O B - δ)
      (by linarith [min_le_right (ε / 2) (dist O B / 2)]) (interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm]; (conv_lhs => arg 1; arg 2; rw [hB_eq])
        rw [show O + (dist O B - δ) • unitDir ψ - (O + dist O B • unitDir ψ) =
          (-δ) • unitDir ψ by module, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
          abs_neg, abs_of_pos hδ]; linarith [min_le_left (ε / 2) (dist O B / 2)])))
    linarith

private lemma supporting_line_polar_params {O P : E2} {r₀ ψ₀ : ℝ}
    (hr₀ : 0 < r₀) (hP : P = O + r₀ • unitDir ψ₀)
    {l : AffineSubspace ℝ E2} {u : E2} (hu_ne : u ≠ 0)
    (hl : l = AffineSubspace.mk' P (Submodule.span ℝ {rot90 u})) (hu_pos : 0 < ⟪u, P - O⟫_ℝ) :
    ∃ d α φ_p : ℝ, 0 < d ∧ φ_p ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧ α + φ_p = ψ₀ ∧
      l = AffineSubspace.mk' (O + d • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)}) ∧
      r₀ = polarLineRadius d φ_p ∧ P = O + polarLineRadius d φ_p • unitDir (α + φ_p) ∧
      (∀ (δ r : ℝ) (X : E2), X = O + r • unitDir (ψ₀ + δ) →
        φ_p + δ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
        (⟪u, X - P⟫_ℝ ≤ 0 ↔ r ≤ polarLineRadius d (φ_p + δ)) ∧
        (⟪-u, X - P⟫_ℝ ≤ 0 ↔ polarLineRadius d (φ_p + δ) ≤ r)) := by
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne; set n : E2 := ‖u‖⁻¹ • u
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm.le), inv_mul_cancel₀ hu_norm.ne']
  set α₀ : ℝ := Complex.arg ⟨n 0, n 1⟩
  have hα₀ : unitDir α₀ = n := unitDir_arg_of_norm_one hn_norm
  set d : ℝ := ⟪n, P - O⟫_ℝ
  have hd_pos : 0 < d := by
    rw [show d = ‖u‖⁻¹ * ⟪u, P - O⟫_ℝ by simp [d, n, inner_smul_left]]; positivity
  have hcos_pos₀ : 0 < Real.cos (ψ₀ - α₀) := by
    have h1 : d = r₀ * Real.cos (ψ₀ - α₀) := by
      rw [show d = ⟪unitDir α₀, P - O⟫_ℝ by rw [hα₀], hP, add_sub_cancel_left,
        inner_smul_right, inner_unitDir, ← Real.cos_neg, neg_sub]
    nlinarith
  set k : ℤ := ⌊(ψ₀ - α₀ + Real.pi) / (2 * Real.pi)⌋
  set α : ℝ := α₀ + (k : ℝ) * (2 * Real.pi); set φ_p : ℝ := ψ₀ - α
  have hα : unitDir α = n := by
    rw [← hα₀]; ext i; fin_cases i <;>
      simp [α, unitDir_apply_zero, unitDir_apply_one,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hφ_p_bounds : -Real.pi ≤ φ_p ∧ φ_p < Real.pi := by
    have hk1 := (le_div_iff₀ Real.two_pi_pos).mp
      (Int.floor_le ((ψ₀ - α₀ + Real.pi) / (2 * Real.pi)))
    have hk2 := (div_lt_iff₀ Real.two_pi_pos).mp
      (Int.lt_floor_add_one ((ψ₀ - α₀ + Real.pi) / (2 * Real.pi)))
    dsimp [φ_p, α]; constructor <;> linarith
  have hcos_φp : Real.cos φ_p = Real.cos (ψ₀ - α₀) := by
    rw [show ψ₀ - α₀ = φ_p + (k : ℝ) * (2 * Real.pi) by dsimp [φ_p, α]; ring]
    exact (Real.cos_add_int_mul_two_pi φ_p k).symm
  have hφ_p_mem : φ_p ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩ <;> (by_contra hle; push Not at hle)
    · have h1 := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -φ_p) (by linarith) (by linarith)
      rw [Real.cos_neg] at h1; linarith
    · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [Real.pi_pos])]
  have hd_inner : ⟪unitDir α, P - O⟫_ℝ = d := by rw [hα]
  have hd_eq : d = r₀ * Real.cos φ_p := by
    rw [← hd_inner, hP, add_sub_cancel_left, inner_smul_right, inner_unitDir,
      ← Real.cos_neg, show -(α - ψ₀) = φ_p by dsimp [φ_p]; ring]
  have hr₀_eq : r₀ = polarLineRadius d φ_p := by
    rw [polarLineRadius_def, hd_eq]; field_simp [(cos_pos_of_mem_Ioo hφ_p_mem).ne']
  have hl_eq : l =
      AffineSubspace.mk' (O + d • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)}) := by
    rw [hl]
    refine AffineSubspace.ext_of_direction_eq (by
        rw [AffineSubspace.direction_mk', AffineSubspace.direction_mk', hα]
        exact (span_rot90_smul_eq (u := u) (inv_ne_zero hu_norm.ne')).symm)
      ⟨P, AffineSubspace.self_mem_mk' _ _, ?_⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
    refine ⟨⟪rot90 (unitDir α), P - O⟫_ℝ, ?_⟩
    have h1 := basis_expand_plane (n := unitDir α) (hα ▸ hn_norm) (P - O)
    rw [inner_neg_left, hd_inner, neg_smul, smul_neg, neg_neg] at h1
    (conv_rhs => rw [show P - (O + d • unitDir α) = (P - O) - d • unitDir α by module, h1])
    module
  have hsum : α + φ_p = ψ₀ := by dsimp [φ_p]; ring
  refine ⟨d, α, φ_p, hd_pos, hφ_p_mem, hsum, hl_eq, hr₀_eq, hsum ▸ hr₀_eq ▸ hP, ?_⟩
  intro δ r X hX hδ
  have hu_eq : u = ‖u‖ • unitDir α := by
    rw [hα]; dsimp [n]; rw [smul_smul, mul_inv_cancel₀ hu_norm.ne', one_smul]
  have hinner : ⟪u, X - P⟫_ℝ = ‖u‖ * (r * Real.cos (φ_p + δ) - d) := by
    rw [hu_eq, inner_smul_left, conj_trivial, hX, hP, add_sub_add_left_eq_sub, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_unitDir, inner_unitDir,
      show α - (ψ₀ + δ) = -(φ_p + δ) by dsimp [φ_p]; ring, Real.cos_neg,
      show α - ψ₀ = -φ_p by dsimp [φ_p]; ring, Real.cos_neg, ← hd_eq,
      norm_smul, Real.norm_of_nonneg hu_norm.le, norm_unitDir, mul_one]
  have hcos_d : 0 < Real.cos (φ_p + δ) := cos_pos_of_mem_Ioo hδ
  rw [polarLineRadius_def, ← div_eq_mul_inv, hinner, inner_neg_left, hinner, neg_nonpos,
    mul_nonpos_iff, mul_nonneg_iff, sub_nonpos, sub_nonneg,
    le_div_iff₀ hcos_d, div_le_iff₀ hcos_d]
  refine ⟨⟨fun h ↦ h.elim And.right fun h' ↦ by linarith, fun h ↦ Or.inl ⟨hu_norm.le, h⟩⟩,
    ⟨fun h ↦ h.elim And.right fun h' ↦ by linarith, fun h ↦ Or.inl ⟨hu_norm.le, h⟩⟩⟩

private lemma inner_ne_zero_of_not_mem_mk_rot90 {O P u : E2} {l : AffineSubspace ℝ E2}
    (hOl : O ∉ l) (hu : u ≠ 0) (hl : l = AffineSubspace.mk' P (Submodule.span ℝ {rot90 u})) :
    ⟪u, P - O⟫_ℝ ≠ 0 := by
  intro h0; apply hOl
  rw [hl, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hn1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm.le), inv_mul_cancel₀ hu_norm.ne']
  have hexp := basis_expand_plane hn1 (O - P)
  have hc : ⟪-(‖u‖⁻¹ • u), O - P⟫_ℝ = 0 := by
    rw [inner_neg_left, inner_smul_left, conj_trivial, ← neg_sub, inner_neg_right, h0]; ring
  refine ⟨‖u‖⁻¹ * (‖u‖⁻¹ * ⟪rot90 u, O - P⟫_ℝ), ?_⟩
  rw [hc, zero_smul, add_zero, rot90_smul, inner_smul_left, conj_trivial, smul_smul,
    mul_comm] at hexp
  exact hexp.symm

private lemma not_mem_supporting_line_of_interior_chord {C : Set E2} {O P : E2} {φ₀ r_P ψ₀ : ℝ}
    {l : AffineSubspace ℝ E2} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hO : O ∉ C) (hφ₀ : φ₀ ∈ interior (exteriorChordDomain C O))
    (hr_P : 0 < r_P) (hP_ray : P = O + r_P • unitDir ψ₀)
    (hψ₀_dir : unitDir ψ₀ = unitDir φ₀ ∨ unitDir ψ₀ = -unitDir φ₀)
    (hl : IsPlaneSupportingLine C P l) : O ∉ l := by
  intro hOl; rcases hl with ⟨_, u, hu_ne, hl_eq, hu_le⟩
  have hu_OP : ⟪u, O - P⟫_ℝ = 0 := by
    rw [hl_eq, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub] at hOl
    obtain ⟨c, hc⟩ := hOl; rw [← hc, inner_smul_right, inner_self_rot90, mul_zero]
  have hu_O_le : ∀ X ∈ C, ⟪u, X - O⟫_ℝ ≤ 0 := fun X hX ↦ by
    rw [show X - O = (X - P) - (O - P) by module, inner_sub_right, hu_OP, sub_zero]
    exact hu_le X hX
  have hu_psi : ⟪u, unitDir ψ₀⟫_ℝ = 0 := by
    have h1 : ⟪u, P - O⟫_ℝ = 0 := by rw [← neg_sub, inner_neg_right, hu_OP, neg_zero]
    rw [hP_ray, add_sub_cancel_left, inner_smul_right, mul_eq_zero] at h1
    exact h1.resolve_left hr_P.ne'
  have hu_rot_ne : ⟪u, rot90 (unitDir ψ₀)⟫_ℝ ≠ 0 := fun h0 ↦ hu_ne <| by
    have h1 := basis_expand_plane (norm_unitDir ψ₀) u
    rw [real_inner_comm, h0, inner_neg_left, real_inner_comm, hu_psi] at h1; simpa using h1
  obtain ⟨ε₀, hε₀, hball_O⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl O hO
  obtain ⟨η, hη, hball_φ⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hφ₀)
  obtain ⟨hAB₀, hseg₀, hB_seg₀⟩ := exteriorEndpoints_spec (interior_subset hφ₀)
  set A₀ := exteriorFarEndpoint C O φ₀
  obtain ⟨ψ₁, hψ₁_dir, _, hr_lt, hA₀_eq, _, _, _, _⟩ :=
    exterior_segment_ray_params hO hAB₀ hseg₀ hB_seg₀
  have hψ₁_ψ₀ : unitDir ψ₁ = unitDir ψ₀ ∨ unitDir ψ₁ = -unitDir ψ₀ := by
    rcases hψ₀_dir with h1 | h1 <;> rcases hψ₁_dir with h2 | h2 <;> simp [h1, h2]
  have hu_psi1 : ⟪u, unitDir ψ₁⟫_ℝ = 0 := by rcases hψ₁_ψ₀ with h1 | h1 <;> simp [h1, hu_psi]
  have hu_rot1_ne : ⟪u, rot90 (unitDir ψ₁)⟫_ℝ ≠ 0 := by
    rcases hψ₁_ψ₀ with h1 | h1 <;> [rwa [h1];
      (rw [h1, rot90_neg, inner_neg_right]; exact neg_ne_zero.mpr hu_rot_ne)]
  set rA₀ : ℝ := dist O A₀; have hrA₀ : 0 < rA₀ := by dsimp [rA₀, A₀]; linarith
  set s : ℝ := if 0 < ⟪u, rot90 (unitDir ψ₁)⟫_ℝ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul : 0 < s * ⟪u, rot90 (unitDir ψ₁)⟫_ℝ := by
    dsimp [s]; split_ifs with hp <;>
      [simpa using hp; nlinarith [lt_of_le_of_ne (not_lt.mp hp) hu_rot1_ne]]
  set m₀ : ℝ := min (η / 2) (Real.pi / 4)
  have hm₀ : 0 < m₀ := lt_min (by positivity) (by positivity)
  let δn : ℕ → ℝ := fun n ↦ s * (m₀ / (n + 1 : ℝ))
  let An : ℕ → E2 := fun n ↦ exteriorFarEndpoint C O (φ₀ + δn n)
  let tn : ℕ → ℝ := fun n ↦ ⟪unitDir (ψ₁ + δn n), An n - O⟫_ℝ
  have hδn_abs : ∀ n : ℕ, |δn n| ≤ m₀ := fun n ↦ by
    have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    dsimp [δn]; rw [abs_mul, hs1, one_mul, abs_of_pos (div_pos hm₀ (by positivity))]
    exact div_le_self hm₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδn_tendsto : Tendsto δn atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [δn] using
      (tendsto_const_nhds (x := s)).mul ((tendsto_const_nhds (x := m₀)).div_atTop hnat)
  have hstep_n : ∀ n : ℕ, An n = O + tn n • unitDir (ψ₁ + δn n) ∧ tn n ≤ -ε₀ ∧
      ((rA₀ / (rA₀ - tn n)) • An n + (-tn n / (rA₀ - tn n)) • A₀) ∈ C := by
    intro n
    have hφn : φ₀ + δn n ∈ exteriorChordDomain C O := hball_φ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
      linarith [hδn_abs n, show m₀ ≤ η / 2 from min_le_left _ _])
    obtain ⟨_, hsegn, _⟩ := exteriorEndpoints_spec hφn
    have hAn_C : An n ∈ C := (hsegn ▸ left_mem_segment ℝ (An n) _).2
    have hAn_ray : An n ∈ rayLine O (ψ₁ + δn n) := by
      rw [rayLine_eq_of_unitDir_pm (unitDir_add_dir_rel (δn n) hψ₁_dir)]
      exact (hsegn ▸ left_mem_segment ℝ (An n) _).1
    obtain ⟨t', ht'⟩ := mem_rayLine_iff.mp hAn_ray
    have htn_val : tn n = t' := by simp [tn, ht', inner_smul_right, norm_unitDir]
    have hu_dir_pos : 0 < ⟪u, unitDir (ψ₁ + δn n)⟫_ℝ := by
      have hlt_pi : m₀ / (n + 1 : ℝ) < Real.pi := lt_of_le_of_lt
        (div_le_self hm₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (by linarith [min_le_right (η / 2) (Real.pi / 4), Real.pi_pos])
      have hsin_pos : 0 < s * Real.sin (δn n) := by
        dsimp [δn, s]; split_ifs <;>
          simp [Real.sin_neg, Real.sin_pos_of_pos_of_lt_pi (div_pos hm₀ (by positivity)) hlt_pi]
      rw [unitDir_add_eq, inner_add_right, inner_smul_right, inner_smul_right, hu_psi1, mul_zero,
        zero_add]
      have hprod := mul_pos hsin_pos hs_mul
      rwa [show (s * Real.sin (δn n)) * (s * ⟪u, rot90 (unitDir ψ₁)⟫_ℝ) =
        s ^ 2 * (Real.sin (δn n) * ⟪u, rot90 (unitDir ψ₁)⟫_ℝ) by ring, hs_sq, one_mul] at hprod
    have hAn_norm : ε₀ ≤ ‖An n - O‖ := by
      by_contra hlt; push Not at hlt; exact hball_O (by rwa [Metric.mem_ball, dist_eq_norm]) hAn_C
    have hle_O := hu_O_le (An n) hAn_C; rw [ht', add_sub_cancel_left, inner_smul_right] at hle_O
    have ht'_abs : ε₀ ≤ -t' := by
      have hle : t' ≤ 0 := nonpos_of_mul_nonpos_left hle_O hu_dir_pos
      rwa [ht', add_sub_cancel_left, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
        abs_of_nonpos hle] at hAn_norm
    have hden : 0 < rA₀ - tn n := by linarith
    exact ⟨htn_val ▸ ht', by linarith, hC_conv hAn_C (hseg₀ ▸ left_mem_segment ℝ A₀ _).2
      (div_nonneg hrA₀.le hden.le) (div_nonneg (by linarith) hden.le) (by field_simp; ring)⟩
  let Yn : ℕ → E2 := fun n ↦ (rA₀ / (rA₀ - tn n)) • An n + (-tn n / (rA₀ - tn n)) • A₀
  have hYn_tendsto : Tendsto Yn atTop (𝓝 O) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ rA₀ * ‖unitDir ψ₁ - unitDir (ψ₁ + δn n)‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · obtain ⟨htn_eq, htn_le, _⟩ := hstep_n n
      have hden : 0 < rA₀ - tn n := by linarith
      have hsub : Yn n - O =
          (rA₀ * (-tn n) / (rA₀ - tn n)) • (unitDir ψ₁ - unitDir (ψ₁ + δn n)) := by
        have hc : rA₀ / (rA₀ - tn n) + -tn n / (rA₀ - tn n) = 1 := by
          field_simp [hden.ne']; ring
        have hlin : Yn n - O = (rA₀ / (rA₀ - tn n)) • (An n - O) +
            (-tn n / (rA₀ - tn n)) • (A₀ - O) := by
          dsimp [Yn]; (conv_lhs => rhs; rw [← one_smul ℝ O, ← hc]); module
        rw [hlin, htn_eq, hA₀_eq]; dsimp [rA₀]; module
      rw [hsub, norm_smul,
        Real.norm_of_nonneg (div_nonneg (mul_nonneg hrA₀.le (by linarith)) hden.le)]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hden).mpr (by nlinarith)) (norm_nonneg _)
    · have h1 : Tendsto (fun n : ℕ ↦ unitDir ψ₁ - unitDir (ψ₁ + δn n)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := unitDir ψ₁)).sub
          ((continuous_unitDir_add ψ₁).continuousAt.tendsto.comp hδn_tendsto)
      simpa using tendsto_const_nhds.mul h1.norm
  exact hO (hC_closed.mem_of_tendsto hYn_tendsto (Eventually.of_forall fun n ↦ (hstep_n n).2.2))

private lemma not_mem_supporting_line_on_ray {C : Set E2} {O P : E2} {φ₀ : ℝ}
    {l : AffineSubspace ℝ E2} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hO : O ∉ C) (hφ₀ : φ₀ ∈ interior (exteriorChordDomain C O))
    (hP_ray : P ∈ rayLine O φ₀) (hP_ne : P ≠ O) (hl : IsPlaneSupportingLine C P l) : O ∉ l := by
  obtain ⟨rP, ψP, hrP, hψP_dir, hP_eq⟩ := rayLine_polar_coords hP_ray hP_ne
  exact not_mem_supporting_line_of_interior_chord hC_closed hC_conv hO hφ₀ hrP hP_eq hψP_dir hl

private lemma tendsto_exterior_endpoint_radius {C : Set E2} {O P₀ : E2}
    {φ₀ ψ₀ rP₀ rM₀ r_lim : ℝ} {r_fn bound_fn : ℝ → ℝ} (isFar : Bool)
    (hC_conv : Convex ℝ C) (hO : O ∉ C) (hP₀_C : P₀ ∈ C) (hP₀_eq : P₀ = O + rP₀ • unitDir ψ₀)
    (hrP₀_pos : 0 < rP₀) (hrP₀_rad : rP₀ = r_lim) (hrM₀_pos : 0 < rM₀)
    (hM₀_int : O + rM₀ • unitDir ψ₀ ∈ interior C) (hne_r : rP₀ ≠ rM₀)
    (hcont_dir : Continuous (fun φ : ℝ ↦ unitDir (ψ₀ + (φ - φ₀))))
    (hray_rel : ∀ φ : ℝ, rayLine O (ψ₀ + (φ - φ₀)) = rayLine O φ)
    (hnear_ev : ∀ᶠ φ in 𝓝 φ₀, φ ∈ exteriorChordDomain C O ∧
      (if isFar then r_fn φ ≤ bound_fn φ else bound_fn φ ≤ r_fn φ))
    (hbound_tend : Tendsto bound_fn (𝓝 φ₀) (𝓝 r_lim))
    (hr_def : ∀ φ : ℝ, r_fn φ =
      dist O (if isFar then exteriorFarEndpoint C O φ else exteriorNearEndpoint C O φ)) :
    Tendsto r_fn (𝓝 φ₀) (𝓝 r_lim) := by
  rw [Metric.tendsto_nhds_nhds]; intro ε hε
  set diff : ℝ := |rP₀ - rM₀|; have hdiff_pos : 0 < diff := abs_pos.mpr (sub_ne_zero.mpr hne_r)
  set δ : ℝ := min (1 / 2) (ε / (2 * (diff + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set cδ : ℝ := (1 - δ) * rP₀ + δ * rM₀
  have hcδ_pos : 0 < cδ := by dsimp [cδ]; nlinarith only [hrP₀_pos, hrM₀_pos, hδ_pos, hδ_lt1]
  have hQδ_int : O + cδ • unitDir ψ₀ ∈ interior C := by
    rw [show O + cδ • unitDir ψ₀ = (1 - δ) • P₀ + δ • (O + rM₀ • unitDir ψ₀) by
      dsimp [cδ]; rw [hP₀_eq]; module]
    exact hC_conv.openSegment_interior_self_subset_interior hM₀_int hP₀_C
      ⟨δ, 1 - δ, hδ_pos, sub_pos.mpr hδ_lt1, by ring, add_comm _ _⟩
  have hQδ_ev : ∀ᶠ φ in 𝓝 φ₀, O + cδ • unitDir (ψ₀ + (φ - φ₀)) ∈ interior C :=
    (continuous_const.add ((continuous_const (y := cδ)).smul hcont_dir)).continuousAt
      (isOpen_interior.mem_nhds (by simpa using hQδ_int))
  obtain ⟨η₁, hη₁, h1⟩ := Metric.eventually_nhds_iff.mp hnear_ev
  obtain ⟨η₂, hη₂, h2⟩ := Metric.eventually_nhds_iff.mp hQδ_ev
  obtain ⟨η₃, hη₃, h3⟩ := Metric.tendsto_nhds_nhds.mp hbound_tend (ε / 2) (half_pos hε)
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), fun φ hφ_dist ↦ ?_⟩
  simp only [lt_min_iff] at hφ_dist
  obtain ⟨hφ_dom, hbound_side⟩ := h1 hφ_dist.1; have hbd_close := h3 hφ_dist.2.2
  obtain ⟨hABφ, hsegφ, hB_segφ⟩ := exteriorEndpoints_spec hφ_dom
  obtain ⟨ψφ, _, _, _, _, _, _, _, hmem_segφ⟩ := exterior_segment_ray_params hO hABφ hsegφ hB_segφ
  obtain ⟨rQ, hrQ_ge, hrQ_le, hQφ_r⟩ := hmem_segφ _ (by rw [← hsegφ]; exact
    ⟨by rw [← hray_rel φ]; exact mem_rayLine_iff.mpr ⟨_, rfl⟩, interior_subset (h2 hφ_dist.2.1)⟩)
  have hrQ_val : rQ = cδ := by
    have hd := hQφ_r ▸ dist_add_smul_unitDir O hcδ_pos.le (ψ₀ + (φ - φ₀))
    rwa [dist_add_smul_unitDir O (le_trans dist_nonneg hrQ_ge)] at hd
  rw [Real.dist_eq, abs_lt] at hbd_close ⊢
  have hcδ_abs : |cδ - rP₀| < ε / 2 := by
    rw [show cδ - rP₀ = δ * (rM₀ - rP₀) by dsimp [cδ]; ring,
      abs_mul, abs_of_pos hδ_pos, abs_sub_comm]
    have hle : δ ≤ ε / (2 * (diff + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (c := 2 * (diff + 1)) (by positivity)).mp hle
    nlinarith only [hmul, hδ_pos, hdiff_pos]
  rw [abs_lt] at hcδ_abs
  cases isFar <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbound_side hr_def <;>
    (rw [← hrP₀_rad]; constructor <;> linarith only [hbound_side, hrQ_ge, hrQ_le, hrQ_val,
      hr_def φ, hbd_close.1, hbd_close.2, hcδ_abs.1, hcδ_abs.2, hrP₀_rad])

private lemma exterior_supporting_polar_data {C : Set E2} {O : E2} {φ₀ : ℝ}
    {l₁ l₂ : AffineSubspace ℝ E2} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_int : (interior C).Nonempty) (hO : O ∉ C)
    (hφ₀ : φ₀ ∈ interior (exteriorChordDomain C O))
    (hl₁ : IsPlaneSupportingLine C (exteriorFarEndpoint C O φ₀) l₁)
    (hl₂ : IsPlaneSupportingLine C (exteriorNearEndpoint C O φ₀) l₂) :
    let A₀ := exteriorFarEndpoint C O φ₀
    let B₀ := exteriorNearEndpoint C O φ₀
    let rA := fun φ ↦ dist O (exteriorFarEndpoint C O φ)
    let rB := fun φ ↦ dist O (exteriorNearEndpoint C O φ)
    ∃ (ψ₀ d₁ d₂ α₁ α₂ φ₁ φ₂ : ℝ), 0 < d₁ ∧ 0 < d₂ ∧
      φ₁ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧ φ₂ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      α₁ + φ₁ = ψ₀ ∧ α₂ + φ₂ = ψ₀ ∧
      l₁ = AffineSubspace.mk' (O + d₁ • unitDir α₁) (Submodule.span ℝ {rot90 (unitDir α₁)}) ∧
      l₂ = AffineSubspace.mk' (O + d₂ • unitDir α₂) (Submodule.span ℝ {rot90 (unitDir α₂)}) ∧
      rA φ₀ = polarLineRadius d₁ φ₁ ∧ rB φ₀ = polarLineRadius d₂ φ₂ ∧
      A₀ = O + polarLineRadius d₁ φ₁ • unitDir (α₁ + φ₁) ∧
      B₀ = O + polarLineRadius d₂ φ₂ • unitDir (α₂ + φ₂) ∧
      (∀ᶠ φ in 𝓝 φ₀, φ ∈ exteriorChordDomain C O ∧
        exteriorFarEndpoint C O φ = O + rA φ • unitDir (ψ₀ + (φ - φ₀)) ∧
        exteriorNearEndpoint C O φ = O + rB φ • unitDir (ψ₀ + (φ - φ₀)) ∧
        rA φ ≤ polarLineRadius d₁ (φ₁ + (φ - φ₀)) ∧
        polarLineRadius d₂ (φ₂ + (φ - φ₀)) ≤ rB φ) ∧
      Tendsto rA (𝓝 φ₀) (𝓝 (polarLineRadius d₁ φ₁)) ∧
      Tendsto rB (𝓝 φ₀) (𝓝 (polarLineRadius d₂ φ₂)) ∧
      (ConcurrentPerpendiculars l₁ l₂ (rayLine O φ₀) A₀ B₀ O ↔
        polarLineRadius d₁ φ₁ * Real.tan φ₁ = polarLineRadius d₂ φ₂ * Real.tan φ₂) := by
  intro A₀ B₀ rA rB
  obtain ⟨hAB₀, hseg₀, hB_seg₀⟩ := exteriorEndpoints_spec (interior_subset hφ₀)
  obtain ⟨ψ₀, hψ₀_dir, hrB₀_pos, hr_lt, hA₀_eq, hB₀_eq, _, _, _⟩ :=
    exterior_segment_ray_params hO hAB₀ hseg₀ hB_seg₀
  have hrA₀_pos : 0 < rA φ₀ := by dsimp [rA, A₀]; linarith
  have hO_not_l₁ := not_mem_supporting_line_of_interior_chord hC_closed hC_conv hO hφ₀
    hrA₀_pos hA₀_eq hψ₀_dir hl₁
  have hO_not_l₂ := not_mem_supporting_line_of_interior_chord hC_closed hC_conv hO hφ₀
    hrB₀_pos hB₀_eq hψ₀_dir hl₂
  rcases hl₁ with ⟨hA₀_C, u₁, hu₁_ne, hl₁_eq, hu₁_le⟩
  rcases hl₂ with ⟨hB₀_C, u₂, hu₂_ne, hl₂_eq, hu₂_le⟩
  have hAB_sub : A₀ - B₀ = (rA φ₀ - rB φ₀) • unitDir ψ₀ := by
    dsimp [A₀, B₀, rA, rB]; (conv_lhs => rw [hA₀_eq, hB₀_eq]); module
  have hu₁_pos : 0 < ⟪u₁, A₀ - O⟫_ℝ := by
    have hne := inner_ne_zero_of_not_mem_mk_rot90 hO_not_l₁ hu₁_ne hl₁_eq
    have hle := hu₁_le B₀ hB₀_C
    rw [show B₀ - A₀ = -(A₀ - B₀) by module, hAB_sub, inner_neg_right, inner_smul_right] at hle
    have hdir := nonneg_of_mul_nonneg_right (by linarith) (by linarith : 0 < rA φ₀ - rB φ₀)
    have hAO : ⟪u₁, A₀ - O⟫_ℝ = rA φ₀ * ⟪u₁, unitDir ψ₀⟫_ℝ := by
      dsimp [A₀, rA]; (conv_lhs => rw [hA₀_eq]); rw [add_sub_cancel_left, inner_smul_right]
    exact lt_of_le_of_ne (hAO ▸ mul_nonneg hrA₀_pos.le hdir) hne.symm
  have hu₂_pos : 0 < ⟪-u₂, B₀ - O⟫_ℝ := by
    have hne : ⟪-u₂, B₀ - O⟫_ℝ ≠ 0 := by
      rw [inner_neg_left, neg_ne_zero]
      exact inner_ne_zero_of_not_mem_mk_rot90 hO_not_l₂ hu₂_ne hl₂_eq
    have hle := hu₂_le A₀ hA₀_C; rw [hAB_sub, inner_smul_right] at hle
    have hdir : 0 ≤ ⟪-u₂, unitDir ψ₀⟫_ℝ := by
      rw [inner_neg_left]
      linarith [nonpos_of_mul_nonpos_right hle (by linarith : 0 < rA φ₀ - rB φ₀)]
    have hBO : ⟪-u₂, B₀ - O⟫_ℝ = rB φ₀ * ⟪-u₂, unitDir ψ₀⟫_ℝ := by
      dsimp [B₀, rB]; (conv_lhs => rw [hB₀_eq]); rw [add_sub_cancel_left, inner_smul_right]
    exact lt_of_le_of_ne (hBO ▸ mul_nonneg hrB₀_pos.le hdir) hne.symm
  obtain ⟨d₁, α₁, φ₁, hd₁, hφ₁, hsum₁, hl₁_std, hrA₀_rad, hA₀_rad, hbound₁⟩ :=
    supporting_line_polar_params hrA₀_pos hA₀_eq hu₁_ne hl₁_eq hu₁_pos
  have hl₂_neg_eq : l₂ = AffineSubspace.mk' B₀ (Submodule.span ℝ {rot90 (-u₂)}) := by
    rw [hl₂_eq, ← neg_one_smul ℝ u₂]; congr 1; exact (span_rot90_smul_eq (by norm_num)).symm
  obtain ⟨d₂, α₂, φ₂, hd₂, hφ₂, hsum₂, hl₂_std, hrB₀_rad, hB₀_rad, hbound₂⟩ :=
    supporting_line_polar_params hrB₀_pos hB₀_eq (neg_ne_zero.mpr hu₂_ne) hl₂_neg_eq hu₂_pos
  set M : E2 := O + ((rA φ₀ + rB φ₀) / 2) • unitDir ψ₀
  have hM_comb : M = (1 / 2 : ℝ) • A₀ + (1 / 2 : ℝ) • B₀ := by
    dsimp [M, rA, rB, A₀, B₀]; (conv_rhs => rw [hA₀_eq, hB₀_eq]); module
  have hM_int : M ∈ interior C := by
    by_contra hM_not_int
    obtain ⟨l_M, hl_M⟩ := exists_isPlaneSupportingLine hC_closed hC_conv hC_int ⟨by
      rw [hC_closed.closure_eq]; exact hM_comb ▸
        hC_conv hA₀_C hB₀_C (by norm_num) (by norm_num) (by norm_num), hM_not_int⟩
    have hO_not_lM := not_mem_supporting_line_of_interior_chord hC_closed hC_conv hO hφ₀
      (by linarith) rfl hψ₀_dir hl_M
    rcases hl_M with ⟨_, u_M, huM_ne, hlM_eq, huM_le⟩
    have hinner_zero : ⟪u_M, A₀ - M⟫_ℝ = 0 := by
      have h1 : ⟪u_M, A₀ - M⟫_ℝ + ⟪u_M, B₀ - M⟫_ℝ = 0 := by
        rw [← inner_add_right, show A₀ - M + (B₀ - M) = 0 by rw [hM_comb]; module,
          inner_zero_right]
      linarith [huM_le A₀ hA₀_C, huM_le B₀ hB₀_C]
    have hAM : A₀ - M = ((rA φ₀ - rB φ₀) / 2) • unitDir ψ₀ := by
      dsimp [M, rA, A₀]; (conv_lhs => lhs; rw [hA₀_eq]); module
    rw [hAM, inner_smul_right, mul_eq_zero] at hinner_zero
    exact inner_ne_zero_of_not_mem_mk_rot90 hO_not_lM huM_ne hlM_eq (by
      dsimp [M]; rw [add_sub_cancel_left, inner_smul_right,
        hinner_zero.resolve_left (by linarith), mul_zero])
  have hcont_dir : Continuous (fun φ : ℝ ↦ unitDir (ψ₀ + (φ - φ₀))) :=
    (continuous_unitDir_add ψ₀).comp (by fun_prop)
  have hM_ev : ∀ᶠ φ in 𝓝 φ₀, O + ((rA φ₀ + rB φ₀) / 2) • unitDir (ψ₀ + (φ - φ₀)) ∈ interior C :=
    (continuous_const.add ((continuous_const (y := (rA φ₀ + rB φ₀) / 2)).smul
      hcont_dir)).continuousAt (isOpen_interior.mem_nhds (by simpa [M] using hM_int))
  have hφ_ev : ∀ {φp : ℝ}, φp ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      ∀ᶠ φ in 𝓝 φ₀, φp + (φ - φ₀) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := fun {φp} hφp ↦
    (by fun_prop : Continuous fun φ : ℝ ↦ φp + (φ - φ₀)).continuousAt
      (isOpen_Ioo.mem_nhds (by simpa using hφp))
  have hray_rel : ∀ φ : ℝ, rayLine O (ψ₀ + (φ - φ₀)) = rayLine O φ := fun φ ↦
    rayLine_eq_of_unitDir_pm (by simpa using unitDir_add_dir_rel (φ - φ₀) hψ₀_dir)
  have hnear_ev : ∀ᶠ φ in 𝓝 φ₀, φ ∈ exteriorChordDomain C O ∧
      exteriorFarEndpoint C O φ = O + rA φ • unitDir (ψ₀ + (φ - φ₀)) ∧
      exteriorNearEndpoint C O φ = O + rB φ • unitDir (ψ₀ + (φ - φ₀)) ∧
      rA φ ≤ polarLineRadius d₁ (φ₁ + (φ - φ₀)) ∧
      polarLineRadius d₂ (φ₂ + (φ - φ₀)) ≤ rB φ := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hφ₀, hM_ev, hφ_ev hφ₁, hφ_ev hφ₂] with
      φ hφ_dom hMφ hφ₁_mem hφ₂_mem
    obtain ⟨hABφ, hsegφ, hB_segφ⟩ := exteriorEndpoints_spec hφ_dom
    obtain ⟨ψφ, _, _, _, hAφ_eq, hBφ_eq, _, _, hmem_segφ⟩ :=
      exterior_segment_ray_params hO hABφ hsegφ hB_segφ
    obtain ⟨rM, _, _, hMφ_r⟩ := hmem_segφ _ (by
      rw [← hsegφ, ← hray_rel φ]; exact ⟨mem_rayLine_iff.mpr ⟨_, rfl⟩, interior_subset hMφ⟩)
    have hrM_val : rM = (rA φ₀ + rB φ₀) / 2 := by
      have h1 := hMφ_r ▸ dist_add_smul_unitDir O (by positivity : 0 ≤ (rA φ₀ + rB φ₀) / 2) _
      rwa [dist_add_smul_unitDir O (by linarith)] at h1
    have hψφ_eq : unitDir ψφ = unitDir (ψ₀ + (φ - φ₀)) := smul_right_injective E2 (by positivity :
      (rA φ₀ + rB φ₀) / 2 ≠ 0) (by dsimp only; rw [← hrM_val,
        ← add_sub_cancel_left O (rM • unitDir ψφ), ← hMφ_r, add_sub_cancel_left, hrM_val])
    rw [hψφ_eq] at hAφ_eq hBφ_eq
    refine ⟨hφ_dom, hAφ_eq, hBφ_eq,
      ((hbound₁ (φ - φ₀) (rA φ) _ hAφ_eq hφ₁_mem).1).mp
        (hu₁_le _ (hsegφ ▸ left_mem_segment ℝ _ _).2),
      ((hbound₂ (φ - φ₀) (rB φ) _ hBφ_eq hφ₂_mem).2).mp
        (by rw [neg_neg]; exact hu₂_le _ (hsegφ ▸ right_mem_segment ℝ _ _).2)⟩
  have hbd_tend : ∀ {d φp : ℝ}, φp ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      Tendsto (fun φ ↦ polarLineRadius d (φp + (φ - φ₀))) (𝓝 φ₀) (𝓝 (polarLineRadius d φp)) :=
    fun {d φp} hφp ↦ (lemma_L1_deriv (d := d) hφp).continuousAt.tendsto.comp
      (by simpa using ((by fun_prop : Continuous fun φ : ℝ ↦ φp + (φ - φ₀)).continuousAt
        (x := φ₀)).tendsto)
  refine ⟨ψ₀, d₁, d₂, α₁, α₂, φ₁, φ₂, hd₁, hd₂, hφ₁, hφ₂, hsum₁, hsum₂,
    hl₁_std, hl₂_std, hrA₀_rad, hrB₀_rad, hA₀_rad, hB₀_rad, hnear_ev,
    tendsto_exterior_endpoint_radius true hC_conv hO hA₀_C hA₀_eq hrA₀_pos hrA₀_rad
      (by positivity) hM_int (by linarith only [hr_lt]) hcont_dir hray_rel
      (hnear_ev.mono fun _ h ↦ ⟨h.1, h.2.2.2.1⟩) (hbd_tend hφ₁) (fun _ ↦ rfl),
    tendsto_exterior_endpoint_radius false hC_conv hO hB₀_C hB₀_eq hrB₀_pos hrB₀_rad
      (by positivity) hM_int (by linarith only [hr_lt]) hcont_dir hray_rel
      (hnear_ev.mono fun _ h ↦ ⟨h.1, h.2.2.2.2⟩) (hbd_tend hφ₂) (fun _ ↦ rfl), ?_⟩
  rw [(rayLine_eq_of_unitDir_pm hψ₀_dir).symm, hl₁_std, hl₂_std]
  obtain ⟨h1_rot, hs1⟩ := polar_perp_proj (O := O) (d := d₁) hφ₁ hsum₁
  obtain ⟨h2_rot, hs2⟩ := polar_perp_proj (O := O) (d := d₂) hφ₂ hsum₂
  rw [hsum₁] at hA₀_rad; rw [hsum₂] at hB₀_rad; rw [← hA₀_rad] at hs1; rw [← hB₀_rad] at hs2
  exact (concurrentPerpendiculars_iff_perp_points_eq h1_rot h2_rot).trans (by rw [hs1, hs2])

private lemma exists_perp_point_of_cpp {O A B u₁ u₂ : E2} {φ : ℝ}
    {l₁ l₂ : AffineSubspace ℝ E2} (hO_l₁ : O ∉ l₁) (hO_l₂ : O ∉ l₂)
    (hA_ray : A ∈ rayLine O φ) (hB_ray : B ∈ rayLine O φ) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hl₁ : l₁ = AffineSubspace.mk' A (Submodule.span ℝ {rot90 u₁}))
    (hl₂ : l₂ = AffineSubspace.mk' B (Submodule.span ℝ {rot90 u₂}))
    (hcpp : ConcurrentPerpendiculars l₁ l₂ (rayLine O φ) A B O) :
    ∃ Q : E2, Q ∈ perpLine (rayLine O φ) O ∧ Q ∈ perpLine l₁ A ∧ Q ∈ perpLine l₂ B := by
  have hrot_ne : ∀ {P u : E2} {l : AffineSubspace ℝ E2}, O ∉ l → P ∈ rayLine O φ → u ≠ 0 →
      l = AffineSubspace.mk' P (Submodule.span ℝ {rot90 u}) →
      ⟪rot90 u, rot90 (unitDir φ)⟫_ℝ ≠ 0 := by
    intro P u l hOl hP hu hl h0; rw [inner_rot90_rot90] at h0
    rcases (inner_eq_zero_iff_rot90 hu).mp h0 with ⟨c, hc⟩
    obtain ⟨t, ht⟩ := mem_rayLine_iff.mp hP
    apply hOl; rw [hl, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
    exact ⟨-t * c, by rw [ht, hc]; module⟩
  have h1_rot := hrot_ne hO_l₁ hA_ray hu₁ hl₁; have h2_rot := hrot_ne hO_l₂ hB_ray hu₂ hl₂
  have heq : ⟪rot90 u₁, A - O⟫_ℝ / ⟪rot90 u₁, rot90 (unitDir φ)⟫_ℝ =
      ⟪rot90 u₂, B - O⟫_ℝ / ⟪rot90 u₂, rot90 (unitDir φ)⟫_ℝ := by
    have hiff := concurrentPerpendiculars_iff_perp_points_eq
      (P₁ := A) (P₂ := B) (A₀ := A) (B₀ := B) (O := O) (φ := φ) h1_rot h2_rot
    rw [← hl₁, ← hl₂] at hiff; exact hiff.mp hcpp
  refine ⟨O + (⟪rot90 u₁, A - O⟫_ℝ / ⟪rot90 u₁, rot90 (unitDir φ)⟫_ℝ) • rot90 (unitDir φ),
    ?_, ?_, ?_⟩
  · rw [mem_perpLine_rayLine_iff, add_sub_cancel_left, inner_smul_right,
      inner_self_rot90, mul_zero]
  · rw [hl₁, mem_perpLine_mk'_singleton_iff, add_sub_right_comm, inner_add_right,
      inner_smul_right, div_mul_cancel₀ _ h1_rot, ← inner_add_right, sub_add_sub_cancel,
      sub_self, inner_zero_right]
  · rw [hl₂, mem_perpLine_mk'_singleton_iff, add_sub_right_comm, inner_add_right,
      inner_smul_right, heq, div_mul_cancel₀ _ h2_rot, ← inner_add_right,
      sub_add_sub_cancel, sub_self, inner_zero_right]

private lemma unique_supporting_line_of_cpp {O P P_other : E2} {φ_star : ℝ}
    {l₀ l' l_other : AffineSubspace ℝ E2} {Q₀ Q' : E2}
    (hP_ray : P ∈ rayLine O φ_star) (hP_ne : P ≠ O)
    (hPo_ray : P_other ∈ rayLine O φ_star) (_hPo_ne : P_other ≠ O) (hO_not_lo : O ∉ l_other)
    (hl₀ : ∃ u₀ : E2, u₀ ≠ 0 ∧ l₀ = AffineSubspace.mk' P (Submodule.span ℝ {rot90 u₀}))
    (hl' : ∃ u' : E2, u' ≠ 0 ∧ l' = AffineSubspace.mk' P (Submodule.span ℝ {rot90 u'}))
    (hlo : ∃ uo : E2, uo ≠ 0 ∧ l_other = AffineSubspace.mk' P_other (Submodule.span ℝ {rot90 uo}))
    (hQ₀_ray : Q₀ ∈ perpLine (rayLine O φ_star) O) (hQ₀_P : Q₀ ∈ perpLine l₀ P)
    (hQ₀_Po : Q₀ ∈ perpLine l_other P_other) (hQ'_ray : Q' ∈ perpLine (rayLine O φ_star) O)
    (hQ'_P : Q' ∈ perpLine l' P) (hQ'_Po : Q' ∈ perpLine l_other P_other) : l' = l₀ := by
  obtain ⟨uo, huo_ne, hlo_eq⟩ := hlo; obtain ⟨tPo, htPo⟩ := mem_rayLine_iff.mp hPo_ray
  have huo_dir_ne : ⟪uo, unitDir φ_star⟫_ℝ ≠ 0 := fun h0 ↦ inner_ne_zero_of_not_mem_mk_rot90
    hO_not_lo huo_ne hlo_eq (by rw [htPo, add_sub_cancel_left, inner_smul_right, h0, mul_zero])
  have hQ_eq : Q' = Q₀ := by
    have hsub_ray : Q' - Q₀ ∈ (rayLine O φ_star).directionᗮ := by
      rw [← direction_perpLine]
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hQ'_ray hQ₀_ray
    rcases (inner_eq_zero_iff_rot90 (unitDir_ne_zero φ_star)).mp (hsub_ray (unitDir φ_star)
      (by rw [direction_rayLine]; exact Submodule.subset_span (mem_singleton _))) with ⟨s, hs⟩
    have hsub_lo : Q' - Q₀ ∈ l_other.directionᗮ := by
      rw [← direction_perpLine]
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hQ'_Po hQ₀_Po
    have hprod : s * ⟪uo, unitDir φ_star⟫_ℝ = 0 := by
      have h1 := hsub_lo (rot90 uo) (hlo_eq ▸ mem_span_rot90_self P_other uo)
      rwa [hs, inner_smul_right, inner_rot90_rot90] at h1
    exact sub_eq_zero.mp (by simp [hs, (mul_eq_zero.mp hprod).resolve_right huo_dir_ne])
  have hQP_ne : Q₀ ≠ P := fun hQP ↦ by
    obtain ⟨tP, htP⟩ := mem_rayLine_iff.mp hP_ray
    rw [hQP, mem_perpLine_rayLine_iff, htP, add_sub_cancel_left, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_unitDir] at hQ₀_ray
    exact hP_ne (by simp [htP, by simpa using hQ₀_ray])
  obtain ⟨u₀, hu₀_ne, hl₀_eq⟩ := hl₀; obtain ⟨u', hu'_ne, hl'_eq⟩ := hl'
  have hdir_span : ∀ {l : AffineSubspace ℝ E2} {u : E2}, u ≠ 0 →
      l = AffineSubspace.mk' P (Submodule.span ℝ {rot90 u}) → Q₀ ∈ perpLine l P →
      Submodule.span ℝ {rot90 u} = Submodule.span ℝ {rot90 (Q₀ - P)} := by
    intro l u hu_ne hl_eq hQ_l
    have hmem : Q₀ - P ∈ l.directionᗮ := by
      rw [← direction_perpLine]
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hQ_l (self_mem_perpLine l P)
    rcases (inner_rot90_eq_zero_iff hu_ne).mp
      (hmem (rot90 u) (hl_eq ▸ mem_span_rot90_self P u)) with ⟨c, hc⟩
    rw [hc]
    exact (span_rot90_smul_eq (u := u) fun h ↦ sub_ne_zero.mpr hQP_ne (by simp [hc, h])).symm
  rw [hl'_eq, hl₀_eq]
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨P, AffineSubspace.self_mem_mk' _ _, AffineSubspace.self_mem_mk' _ _⟩
  simp only [AffineSubspace.direction_mk',
    (hdir_span hu'_ne hl'_eq (hQ_eq ▸ hQ'_P)).trans (hdir_span hu₀_ne hl₀_eq hQ₀_P).symm]

/-- **Proposition 16** (`\label{tilde O outside}`, `kmn.tex` lines 745–773):
for a closed convex set `C ⊂ ℝ²` with nonempty interior and `O ∉ C`, if `g̃(φ) = |Ã(φ)B̃(φ)|`
has a local minimum at `φ_*` in the interior of its domain `D`, with `l(φ_*) ∩ C = [A*, B*]`
(`B* ∈ [O, A*]`, `A* ≠ B*`), then:
1. `C` has a unique supporting line `t₁` at `A*` and a unique supporting line `t₂` at `B*`.
2. CPP holds for `t₁, t₂, l(φ_*)` at `A*, B*, O`. -/
theorem prop_cpp_exterior_min {C : Set E2} {O : E2} {φ_star : ℝ}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    (hO : O ∉ C) (hφ : φ_star ∈ interior (exteriorChordDomain C O))
    (hmin : IsLocalMin (exteriorChordLength C O) φ_star) :
    let A_star := exteriorFarEndpoint C O φ_star
    let B_star := exteriorNearEndpoint C O φ_star
    (∃! t₁ : AffineSubspace ℝ E2, IsPlaneSupportingLine C A_star t₁) ∧
    (∃! t₂ : AffineSubspace ℝ E2, IsPlaneSupportingLine C B_star t₂) ∧
    ∀ t₁ t₂ : AffineSubspace ℝ E2, IsPlaneSupportingLine C A_star t₁ →
      IsPlaneSupportingLine C B_star t₂ →
      ConcurrentPerpendiculars t₁ t₂ (rayLine O φ_star) A_star B_star O := by
  intro A_star B_star
  obtain ⟨_, hseg_star, _⟩ := exteriorEndpoints_spec (interior_subset hφ)
  have hA_ray : A_star ∈ rayLine O φ_star := (hseg_star ▸ left_mem_segment ℝ A_star B_star).1
  have hB_ray : B_star ∈ rayLine O φ_star := (hseg_star ▸ right_mem_segment ℝ A_star B_star).1
  have hA_ne : A_star ≠ O := fun h ↦ hO (h ▸ (hseg_star ▸ left_mem_segment ℝ A_star B_star).2)
  have hB_ne : B_star ≠ O := fun h ↦ hO (h ▸ (hseg_star ▸ right_mem_segment ℝ A_star B_star).2)
  obtain ⟨hA_fr, hB_fr⟩ := exteriorEndpoints_mem_frontier hC_closed hO (interior_subset hφ)
  obtain ⟨l₁₀, hl₁₀⟩ := exists_isPlaneSupportingLine hC_closed hC_conv hC_int hA_fr
  obtain ⟨l₂₀, hl₂₀⟩ := exists_isPlaneSupportingLine hC_closed hC_conv hC_int hB_fr
  have hcpp_any : ∀ l₁ l₂ : AffineSubspace ℝ E2, IsPlaneSupportingLine C A_star l₁ →
      IsPlaneSupportingLine C B_star l₂ →
      ConcurrentPerpendiculars l₁ l₂ (rayLine O φ_star) A_star B_star O := by
    intro l₁ l₂ hl₁ hl₂
    obtain ⟨_, d₁, d₂, _, _, φ₁, φ₂, _, _, hφ₁, hφ₂, _, _, _, _,
      hrA_rad, hrB_rad, _, _, hnear_ev, _, _, hcpp_iff⟩ :=
      exterior_supporting_polar_data hC_closed hC_conv hC_int hO hφ hl₁ hl₂
    let g_sup : ℝ → ℝ := fun φ ↦
      polarLineRadius d₁ (φ₁ + (φ - φ_star)) - polarLineRadius d₂ (φ₂ + (φ - φ_star))
    have hg_min : IsLocalMin g_sup φ_star := by
      filter_upwards [hmin, hnear_ev] with φ hφ_min ⟨_, _, _, hA_up, hB_lo⟩
      have h0 : g_sup φ_star = exteriorChordLength C O φ_star := by
        simp [g_sup, exteriorChordLength, ← hrA_rad, ← hrB_rad]
      dsimp [g_sup, exteriorChordLength] at h0 hφ_min ⊢; linarith
    have hg_deriv : HasDerivAt g_sup
        (polarLineRadius d₁ φ₁ * Real.tan φ₁ - polarLineRadius d₂ φ₂ * Real.tan φ₂) φ_star := by
      convert (HasDerivAt.comp_of_eq φ_star (lemma_L1_deriv (d := d₁) hφ₁)
        (((hasDerivAt_id' φ_star).sub_const φ_star).const_add φ₁) (by ring)).sub
        (HasDerivAt.comp_of_eq φ_star (lemma_L1_deriv (d := d₂) hφ₂)
          (((hasDerivAt_id' φ_star).sub_const φ_star).const_add φ₂) (by ring)) using 1
      · funext φ; dsimp [g_sup]
      · ring
    have hzero := hg_min.deriv_eq_zero; rw [hg_deriv.deriv] at hzero
    exact hcpp_iff.mpr (sub_eq_zero.mp hzero)
  have hO_not_l₁₀ := not_mem_supporting_line_on_ray hC_closed hC_conv hO hφ hA_ray hA_ne hl₁₀
  have hO_not_l₂₀ := not_mem_supporting_line_on_ray hC_closed hC_conv hO hφ hB_ray hB_ne hl₂₀
  have ⟨_, u₁₀, hu₁₀, hl₁₀_eq, _⟩ := hl₁₀; have ⟨_, u₂₀, hu₂₀, hl₂₀_eq, _⟩ := hl₂₀
  obtain ⟨Q₀, hQ₀_ray, hQ₀_A, hQ₀_B⟩ := exists_perp_point_of_cpp hO_not_l₁₀ hO_not_l₂₀
    hA_ray hB_ray hu₁₀ hu₂₀ hl₁₀_eq hl₂₀_eq (hcpp_any l₁₀ l₂₀ hl₁₀ hl₂₀)
  refine ⟨⟨l₁₀, hl₁₀, fun l₁ hl₁ ↦ ?_⟩, ⟨l₂₀, hl₂₀, fun l₂ hl₂ ↦ ?_⟩, hcpp_any⟩
  · have ⟨_, u₁, hu₁, hl₁_eq, _⟩ := hl₁
    obtain ⟨Q₁, hQ₁_ray, hQ₁_A, hQ₁_B⟩ := exists_perp_point_of_cpp
      (not_mem_supporting_line_on_ray hC_closed hC_conv hO hφ hA_ray hA_ne hl₁) hO_not_l₂₀
      hA_ray hB_ray hu₁ hu₂₀ hl₁_eq hl₂₀_eq (hcpp_any l₁ l₂₀ hl₁ hl₂₀)
    exact unique_supporting_line_of_cpp hA_ray hA_ne hB_ray hB_ne hO_not_l₂₀ ⟨u₁₀, hu₁₀, hl₁₀_eq⟩
      ⟨u₁, hu₁, hl₁_eq⟩ ⟨u₂₀, hu₂₀, hl₂₀_eq⟩ hQ₀_ray hQ₀_A hQ₀_B hQ₁_ray hQ₁_A hQ₁_B
  · have ⟨_, u₂, hu₂, hl₂_eq, _⟩ := hl₂
    obtain ⟨Q₂, hQ₂_ray, hQ₂_A, hQ₂_B⟩ := exists_perp_point_of_cpp hO_not_l₁₀
      (not_mem_supporting_line_on_ray hC_closed hC_conv hO hφ hB_ray hB_ne hl₂)
      hA_ray hB_ray hu₁₀ hu₂ hl₁₀_eq hl₂_eq (hcpp_any l₁₀ l₂ hl₁₀ hl₂)
    exact unique_supporting_line_of_cpp hB_ray hB_ne hA_ray hA_ne hO_not_l₁₀ ⟨u₂₀, hu₂₀, hl₂₀_eq⟩
      ⟨u₂, hu₂, hl₂_eq⟩ ⟨u₁₀, hu₁₀, hl₁₀_eq⟩ hQ₀_ray hQ₀_B hQ₀_A hQ₂_ray hQ₂_B hQ₂_A

/-- **Proposition 17** (`\label{max O outside}`, `kmn.tex` lines 786–809):
for a smooth closed convex set `D ⊂ ℝ²` with nonempty interior and `O ∉ D`, for every `φ` in the
interior of the domain `D_dom` of `g̃`:
1. `g̃` is differentiable at `φ`.
2. `g̃'(φ) = 0` holds if and only if CPP holds for the tangents `t₁(φ), t₂(φ)` to `∂D` at
   `Ã(φ), B̃(φ)`, the line `l(φ)`, and the points `Ã(φ), B̃(φ), O`.
3. In particular, CPP holds at every local minimizer and every local maximizer of `g̃` in the
   interior of its domain. -/
theorem prop_cpp_exterior_smooth {D : Set E2} {O : E2}
    (hD_closed : IsClosed D) (hD_smooth : IsSmoothPlaneConvex D)
    (hD_int : (interior D).Nonempty) (hO : O ∉ D) :
    let gTilde := exteriorChordLength D O
    let dom := exteriorChordDomain D O
    (∀ φ ∈ interior dom, DifferentiableAt ℝ gTilde φ) ∧
    (∀ φ ∈ interior dom, ∀ t₁ t₂ : AffineSubspace ℝ E2,
      IsPlaneTangentLine D (exteriorFarEndpoint D O φ) t₁ →
      IsPlaneTangentLine D (exteriorNearEndpoint D O φ) t₂ →
      (deriv gTilde φ = 0 ↔ ConcurrentPerpendiculars t₁ t₂ (rayLine O φ)
        (exteriorFarEndpoint D O φ) (exteriorNearEndpoint D O φ) O)) ∧
    (∀ φ ∈ interior dom, (IsLocalMin gTilde φ ∨ IsLocalMax gTilde φ) →
      ∀ t₁ t₂ : AffineSubspace ℝ E2,
        IsPlaneTangentLine D (exteriorFarEndpoint D O φ) t₁ →
        IsPlaneTangentLine D (exteriorNearEndpoint D O φ) t₂ →
        ConcurrentPerpendiculars t₁ t₂ (rayLine O φ)
          (exteriorFarEndpoint D O φ) (exteriorNearEndpoint D O φ) O) := by
  intro gTilde dom
  have hderiv_pair : ∀ φ₀ ∈ interior dom, ∀ t₁ t₂ : AffineSubspace ℝ E2,
      IsPlaneTangentLine D (exteriorFarEndpoint D O φ₀) t₁ →
      IsPlaneTangentLine D (exteriorNearEndpoint D O φ₀) t₂ →
      HasDerivAt gTilde (deriv gTilde φ₀) φ₀ ∧ (deriv gTilde φ₀ = 0 ↔
        ConcurrentPerpendiculars t₁ t₂ (rayLine O φ₀)
          (exteriorFarEndpoint D O φ₀) (exteriorNearEndpoint D O φ₀) O) := by
    intro φ₀ hφ₀ t₁ t₂ ht₁ ht₂
    have hl₁ := isPlaneSupportingLine_of_tangent hD_closed hD_smooth.1 hD_int ht₁
    have hl₂ := isPlaneSupportingLine_of_tangent hD_closed hD_smooth.1 hD_int ht₂
    obtain ⟨ψ₀, d₁, d₂, α₁, α₂, φ₁, φ₂, hd₁, hd₂, hφ₁, hφ₂, hsum₁, hsum₂, ht₁_std, ht₂_std,
      hrA_rad, hrB_rad, hA_rad, hB_rad, hnear_ev, htend_rA, htend_rB, hcpp_iff⟩ :=
      exterior_supporting_polar_data hD_closed hD_smooth.1 hD_int hO hφ₀ hl₁ hl₂
    let rA : ℝ → ℝ := fun φ ↦ dist O (exteriorFarEndpoint D O φ)
    let rB : ℝ → ℝ := fun φ ↦ dist O (exteriorNearEndpoint D O φ)
    have hrad_deriv : ∀ {d α φp : ℝ} {r_fn : ℝ → ℝ} {t : AffineSubspace ℝ E2},
        0 < d → φp ∈ Ioo (-Real.pi / 2) (Real.pi / 2) → α + φp = ψ₀ →
        t = AffineSubspace.mk' (O + d • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)}) →
        IsPlaneTangentLine D (O + polarLineRadius d φp • unitDir (α + φp)) t →
        r_fn φ₀ = polarLineRadius d φp → Tendsto r_fn (𝓝 φ₀) (𝓝 (polarLineRadius d φp)) →
        (∀ᶠ φ in 𝓝 φ₀, O + r_fn φ • unitDir (ψ₀ + (φ - φ₀)) ∈ frontier D) →
        HasDerivAt r_fn (polarLineRadius d φp * Real.tan φp) φ₀ := by
      intro d α φp r_fn t hd hφp hsum ht_std ht_tan hr₀ htend hfr_ev
      let rho : ℝ → ℝ := fun θ ↦ r_fn (φ₀ + (θ - φp))
      have h1 : Tendsto (fun θ : ℝ ↦ φ₀ + (θ - φp)) (𝓝 φp) (𝓝 φ₀) := by
        simpa using
          ((by fun_prop : Continuous fun θ : ℝ ↦ φ₀ + (θ - φp)).continuousAt (x := φp)).tendsto
      have hlin : HasDerivAt rho (polarLineRadius d φp * Real.tan φp) φp := by
        refine lemma_polar_tangent_linearization hd hφp ht_std rfl ht_tan ?_
          (by simpa [rho] using hr₀) (htend.comp h1)
        filter_upwards [h1 hfr_ev] with θ hfr
        simpa [rho, show α + θ = ψ₀ + (φ₀ + (θ - φp) - φ₀) by linarith] using hfr
      convert HasDerivAt.comp_of_eq φ₀ hlin (((hasDerivAt_id' φ₀).sub_const φ₀).const_add φp)
        (by ring) using 1
      · funext φ; dsimp [rho]; congr 1; ring
      · ring
    have hrA_deriv := hrad_deriv hd₁ hφ₁ hsum₁ ht₁_std (hA_rad ▸ ht₁) hrA_rad htend_rA
      (hnear_ev.mono fun _ h ↦ h.2.1 ▸ (exteriorEndpoints_mem_frontier hD_closed hO h.1).1)
    have hrB_deriv := hrad_deriv hd₂ hφ₂ hsum₂ ht₂_std (hB_rad ▸ ht₂) hrB_rad htend_rB
      (hnear_ev.mono fun _ h ↦ h.2.2.1 ▸ (exteriorEndpoints_mem_frontier hD_closed hO h.1).2)
    have hg_deriv : HasDerivAt gTilde
        (polarLineRadius d₁ φ₁ * Real.tan φ₁ - polarLineRadius d₂ φ₂ * Real.tan φ₂) φ₀ :=
      hrA_deriv.sub hrB_deriv
    exact ⟨by rw [hg_deriv.deriv]; exact hg_deriv, by rw [hg_deriv.deriv, sub_eq_zero, hcpp_iff]⟩
  refine ⟨fun φ₀ hφ₀ ↦ ?_, fun φ₀ hφ₀ t₁ t₂ ht₁ ht₂ ↦ (hderiv_pair φ₀ hφ₀ t₁ t₂ ht₁ ht₂).2,
    fun φ₀ hφ₀ h t₁ t₂ ht₁ ht₂ ↦ ((hderiv_pair φ₀ hφ₀ t₁ t₂ ht₁ ht₂).2).mp
      (h.elim IsLocalMin.deriv_eq_zero IsLocalMax.deriv_eq_zero)⟩
  obtain ⟨hfrA, hfrB⟩ := exteriorEndpoints_mem_frontier hD_closed hO (interior_subset hφ₀)
  obtain ⟨t₁, ht₁⟩ := hD_smooth.2 _ hfrA; obtain ⟨t₂, ht₂⟩ := hD_smooth.2 _ hfrB
  exact (hderiv_pair φ₀ hφ₀ t₁ t₂ ht₁ ht₂).1.differentiableAt

/-- **Lemma 18** (`\label{observe1}`, `kmn.tex` lines 812–821):
for a smooth closed convex set `D ⊂ ℝ²` with nonempty interior and `O ∉ D`, if `φ^*` in the
interior of the domain of `g̃` is a local maximizer of `g̃` and the tangents `t₁(φ^*)` at `Ã(φ^*)`
and `t₂(φ^*)` at `B̃(φ^*)` are parallel, then the line `l(φ^*) = Ã(φ^*)B̃(φ^*)` is perpendicular
to both tangents. -/
theorem lemma_exterior_parallel_tangents_perp {D : Set E2} {O : E2} {φ_star : ℝ}
    {t₁ t₂ : AffineSubspace ℝ E2} (hD_closed : IsClosed D) (hD_smooth : IsSmoothPlaneConvex D)
    (hD_int : (interior D).Nonempty) (hO : O ∉ D)
    (hφ : φ_star ∈ interior (exteriorChordDomain D O))
    (hmax : IsLocalMax (exteriorChordLength D O) φ_star)
    (ht₁ : IsPlaneTangentLine D (exteriorFarEndpoint D O φ_star) t₁)
    (ht₂ : IsPlaneTangentLine D (exteriorNearEndpoint D O φ_star) t₂)
    (hpar : t₁.direction = t₂.direction) :
    (rayLine O φ_star).direction = t₁.directionᗮ ∧
      (rayLine O φ_star).direction = t₂.directionᗮ := by
  have hcpp := (prop_cpp_exterior_smooth hD_closed hD_smooth hD_int hO).2.2 φ_star hφ
    (Or.inr hmax) t₁ t₂ ht₁ ht₂
  set A_star := exteriorFarEndpoint D O φ_star; set B_star := exteriorNearEndpoint D O φ_star
  obtain ⟨hAB_star, hseg_star, _⟩ := exteriorEndpoints_spec (interior_subset hφ)
  have hA_in_ray : A_star ∈ rayLine O φ_star := (hseg_star ▸ left_mem_segment ℝ A_star B_star).1
  have hB_in_ray : B_star ∈ rayLine O φ_star := (hseg_star ▸ right_mem_segment ℝ A_star B_star).1
  have hl₁ := isPlaneSupportingLine_of_tangent hD_closed hD_smooth.1 hD_int ht₁
  have hl₂ := isPlaneSupportingLine_of_tangent hD_closed hD_smooth.1 hD_int ht₂
  have hO_l₁ := not_mem_supporting_line_on_ray hD_closed hD_smooth.1 hO hφ hA_in_ray
    (fun h ↦ hO (h ▸ (hseg_star ▸ left_mem_segment ℝ A_star B_star).2)) hl₁
  have hO_l₂ := not_mem_supporting_line_on_ray hD_closed hD_smooth.1 hO hφ hB_in_ray
    (fun h ↦ hO (h ▸ (hseg_star ▸ right_mem_segment ℝ A_star B_star).2)) hl₂
  rcases hl₁ with ⟨_, u₁, hu₁, hl₁_eq, _⟩; rcases hl₂ with ⟨_, u₂, hu₂, hl₂_eq, _⟩
  obtain ⟨Q, _, hQ1, hQ2⟩ := exists_perp_point_of_cpp hO_l₁ hO_l₂
    hA_in_ray hB_in_ray hu₁ hu₂ hl₁_eq hl₂_eq hcpp
  have hperp_eq : perpLine t₁ A_star = perpLine t₂ B_star :=
    AffineSubspace.ext_of_direction_eq (by rw [direction_perpLine, direction_perpLine, hpar])
      ⟨Q, hQ1, hQ2⟩
  have hBA_ne : B_star - A_star ≠ 0 := sub_ne_zero.mpr hAB_star.symm
  have hBA_ray : B_star - A_star ∈ (rayLine O φ_star).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hB_in_ray hA_in_ray
  have hBA_perp : B_star - A_star ∈ (perpLine t₁ A_star).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (hperp_eq ▸ self_mem_perpLine t₂ B_star) (self_mem_perpLine t₁ A_star)
  rw [direction_rayLine, Submodule.mem_span_singleton] at hBA_ray
  rw [direction_perpLine, Submodule.mem_orthogonal] at hBA_perp
  rcases hBA_ray with ⟨c, hc⟩
  rcases (inner_rot90_eq_zero_iff hu₁).mp
    (hBA_perp (rot90 u₁) (hl₁_eq ▸ mem_span_rot90_self A_star u₁)) with ⟨c₁, hc₁⟩
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ hBA_ne (by simp [hc₁, h])
  have hu_dir : u₁ = (c₁⁻¹ * c) • unitDir φ_star := by
    rw [← one_smul ℝ u₁, ← inv_mul_cancel₀ hc₁_ne, mul_smul, ← hc₁, ← hc, smul_smul]
  have hdir1 : (rayLine O φ_star).direction = t₁.directionᗮ := by
    ext v; rw [direction_rayLine, Submodule.mem_span_singleton, Submodule.mem_orthogonal]
    refine ⟨fun ⟨d, hd⟩ w hw ↦ ?_, fun hv ↦ ?_⟩
    · rw [hl₁_eq, AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hw
      rcases hw with ⟨s, rfl⟩; rw [← hd, hu_dir]; simp [inner_smul_left, inner_smul_right]
    · rcases (inner_rot90_eq_zero_iff hu₁).mp
        (hv (rot90 u₁) (hl₁_eq ▸ mem_span_rot90_self A_star u₁)) with ⟨d, hd⟩
      exact ⟨d * (c₁⁻¹ * c), by rw [hd, hu_dir, smul_smul]⟩
  exact ⟨hdir1, hdir1.trans (by rw [hpar])⟩

end ExteriorConvexSets

end Papers.arxiv_2506_07252
