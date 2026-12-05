module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Langmead, "Discrete differential
   geometry in homotopy type theory", arXiv:2504.20363, https://arxiv.org/abs/2504.20363.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20363.Octahedron
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Homeomorphism and Homotopy Equivalence Between the Octahedron Realization and the 2-Sphere

This module formalizes Lemma 3.20 (`O_2 ≃ S^2`) of Section 3.5 by constructing an explicit
homeomorphism `Realization2 octahedronComplex ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
via the `ℓ¹`-unit sphere in `ℝ³`, and deriving the corresponding homotopy equivalence, using
standard Lean axioms.

## Source correspondence (`arXiv:2504.20363`)
- Section 3.5 (Lemma 3.20): `octahedronRealizationHomeomorphSphere`,
  `octahedronRealizationHomotopyEquivSphere`.
-/

namespace Papers.arxiv_2504_20363

public section

/-! ### The `ℓ¹`-Unit Sphere in `ℝ³` and Radial Homeomorphism to `S²` -/

private def l1Norm (x : Fin 3 → ℝ) : ℝ := |x 0| + |x 1| + |x 2|

private abbrev L1Sphere : Type := {x : Fin 3 → ℝ // l1Norm x = 1}

private theorem l1Norm_smul (c : ℝ) (x : Fin 3 → ℝ) : l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul]; ring

private theorem l1Norm_eq_zero_iff (x : Fin 3 → ℝ) : l1Norm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [l1Norm]⟩
  unfold l1Norm at h
  have h0 : |x 0| = 0 := by linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  have h1 : |x 1| = 0 := by linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  have h2 : |x 2| = 0 := by linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  funext i; fin_cases i <;> simp [abs_eq_zero.mp h0, abs_eq_zero.mp h1, abs_eq_zero.mp h2]

private theorem continuous_l1Norm : Continuous l1Norm :=
  ((continuous_abs.comp (continuous_apply 0)).add
    (continuous_abs.comp (continuous_apply 1))).add
    (continuous_abs.comp (continuous_apply 2))

private theorem norm_toLp_pos_of_l1 (x : L1Sphere) : 0 < ‖WithLp.toLp 2 x.1‖ := by
  refine norm_pos_iff.mpr fun h ↦ ?_
  have hx0 : x.1 = 0 := by simpa using congrArg WithLp.ofLp h
  have h1 : l1Norm x.1 = 1 := x.2
  rw [(l1Norm_eq_zero_iff x.1).mpr hx0] at h1; norm_num at h1

private theorem l1Norm_ofLp_pos_of_sphere
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 < l1Norm (WithLp.ofLp y.1) := by
  have hnn : 0 ≤ l1Norm (WithLp.ofLp y.1) := by unfold l1Norm; positivity
  refine lt_of_le_of_ne hnn (Ne.symm fun h ↦ ?_)
  have hy0 : y.1 = 0 := by simpa using congrArg (WithLp.toLp 2) ((l1Norm_eq_zero_iff _).mp h)
  have h1 : ‖y.1‖ = 1 := by
    have hy := y.2; simp only [Metric.mem_sphere, dist_zero_right] at hy; exact hy
  rw [hy0, norm_zero] at h1; norm_num at h1

private noncomputable def l1SphereHomeomorphSphere :
    L1Sphere ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun x :=
    ⟨(‖WithLp.toLp 2 x.1‖)⁻¹ • WithLp.toLp 2 x.1, by
      have hpos := norm_toLp_pos_of_l1 x
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hpos.ne'⟩
  invFun y :=
    ⟨(l1Norm (WithLp.ofLp y.1))⁻¹ • WithLp.ofLp y.1, by
      have hpos := l1Norm_ofLp_pos_of_sphere y
      rw [l1Norm_smul, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_mul_cancel₀ hpos.ne'⟩
  left_inv x := by
    apply Subtype.ext; dsimp only
    have hpos := norm_toLp_pos_of_l1 x
    have hof : WithLp.ofLp ((‖WithLp.toLp 2 x.1‖)⁻¹ • WithLp.toLp 2 x.1) =
        (‖WithLp.toLp 2 x.1‖)⁻¹ • x.1 := rfl
    rw [hof, l1Norm_smul, abs_of_pos (inv_pos.mpr hpos), x.2, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  right_inv y := by
    apply Subtype.ext; dsimp only
    have hpos := l1Norm_ofLp_pos_of_sphere y
    have hy1 : ‖y.1‖ = 1 := by
      have hy := y.2; simp only [Metric.mem_sphere, dist_zero_right] at hy; exact hy
    have hto : WithLp.toLp 2 ((l1Norm (WithLp.ofLp y.1))⁻¹ • WithLp.ofLp y.1) =
        (l1Norm (WithLp.ofLp y.1))⁻¹ • y.1 := rfl
    rw [hto, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hy1, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hto : Continuous (fun x : L1Sphere ↦ WithLp.toLp 2 x.1) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp continuous_subtype_val
    exact (hto.norm.inv₀ fun x ↦ (norm_toLp_pos_of_l1 x).ne').smul hto
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hof : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        WithLp.ofLp y.1) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp continuous_subtype_val
    exact ((continuous_l1Norm.comp hof).inv₀ fun y ↦
      (l1Norm_ofLp_pos_of_sphere y).ne').smul hof

/-! ### Coordinates, Axes, and Octant Signs for the Combinatorial Octahedron -/

private def octaAxis : OctaVertex → Fin 3
  | .b | .g => 0
  | .r | .o => 1
  | .w | .y => 2

private def octaSign : OctaVertex → ℝ
  | .b | .r | .w => 1
  | .g | .o | .y => -1

private def octaCoord (v : OctaVertex) (j : Fin 3) : ℝ :=
  if j = octaAxis v then octaSign v else 0

private def octaVertexOfAxisPos : Fin 3 → Bool → OctaVertex
  | ⟨0, _⟩, true  => .b | ⟨0, _⟩, false => .g
  | ⟨1, _⟩, true  => .r | ⟨1, _⟩, false => .o
  | ⟨2, _⟩, true  => .w | ⟨2, _⟩, false => .y

private theorem octaAxis_ofAxisPos (j : Fin 3) (s : Bool) :
    octaAxis (octaVertexOfAxisPos j s) = j := by fin_cases j <;> cases s <;> rfl

private theorem octaSign_sq (v : OctaVertex) : octaSign v * octaSign v = 1 := by
  cases v <;> simp [octaSign]

private theorem abs_octaSign (v : OctaVertex) : |octaSign v| = 1 := by
  cases v <;> simp [octaSign]

private theorem octaAxis_ne_iff {u v : OctaVertex} :
    octaAxis u ≠ octaAxis v ↔ u ≠ v ∧ v ≠ u.opp := by
  cases u <;> cases v <;> simp [octaAxis]

private theorem octaVertex_eq_of_axis_sign {u v : OctaVertex}
    (ha : octaAxis u = octaAxis v) (hs : octaSign u = octaSign v) : u = v := by
  cases u <;> cases v <;> simp only [octaAxis, octaSign] at ha hs <;>
    first | rfl | exact absurd ha (by decide) | (exfalso; norm_num at hs)

private theorem octaCoord_self (v : OctaVertex) : octaCoord v (octaAxis v) = octaSign v := by
  simp [octaCoord]

private theorem octaCoord_of_ne {v : OctaVertex} {j : Fin 3} (h : j ≠ octaAxis v) :
    octaCoord v j = 0 := by simp [octaCoord, h]

private theorem l1Norm_octaCoord (v : OctaVertex) : l1Norm (octaCoord v) = 1 := by
  cases v <;> simp [l1Norm, octaCoord, octaAxis, octaSign]

private theorem octaCoord_injective : Function.Injective octaCoord := by
  intro u v h
  have h1 : octaCoord u (octaAxis u) = octaCoord v (octaAxis u) := congrFun h (octaAxis u)
  rw [octaCoord_self] at h1
  by_cases ha : octaAxis u = octaAxis v
  · rw [ha, octaCoord_self] at h1; exact octaVertex_eq_of_axis_sign ha h1
  · rw [octaCoord_of_ne ha] at h1; cases u <;> simp [octaSign] at h1

private theorem abs_mul_octaSign_eq_of_ne_zero (j : Fin 3) {r : ℝ} (hr : r ≠ 0) :
    |r| * octaSign (octaVertexOfAxisPos j (decide (0 < r))) = r := by
  by_cases h : 0 < r
  · have hs : octaSign (octaVertexOfAxisPos j true) = 1 := by fin_cases j <;> rfl
    simp [h, hs, abs_of_pos h]
  · have hlt : r < 0 := lt_of_le_of_ne (not_lt.mp h) hr
    have hs : octaSign (octaVertexOfAxisPos j false) = -1 := by fin_cases j <;> rfl
    simp [h, hs, abs_of_neg hlt]

private def octaFacePos : OctaFace → Fin 3 → Bool
  | .wbr, ⟨0, _⟩ => true  | .wbr, ⟨1, _⟩ => true  | .wbr, ⟨2, _⟩ => true
  | .wrg, ⟨0, _⟩ => false | .wrg, ⟨1, _⟩ => true  | .wrg, ⟨2, _⟩ => true
  | .wgo, ⟨0, _⟩ => false | .wgo, ⟨1, _⟩ => false | .wgo, ⟨2, _⟩ => true
  | .wob, ⟨0, _⟩ => true  | .wob, ⟨1, _⟩ => false | .wob, ⟨2, _⟩ => true
  | .yrb, ⟨0, _⟩ => true  | .yrb, ⟨1, _⟩ => true  | .yrb, ⟨2, _⟩ => false
  | .ygr, ⟨0, _⟩ => false | .ygr, ⟨1, _⟩ => true  | .ygr, ⟨2, _⟩ => false
  | .yog, ⟨0, _⟩ => false | .yog, ⟨1, _⟩ => false | .yog, ⟨2, _⟩ => false
  | .ybo, ⟨0, _⟩ => true  | .ybo, ⟨1, _⟩ => false | .ybo, ⟨2, _⟩ => false

private def octaFaceOfPos : Bool → Bool → Bool → OctaFace
  | true,  true,  true  => .wbr | false, true,  true  => .wrg
  | false, false, true  => .wgo | true,  false, true  => .wob
  | true,  true,  false => .yrb | false, true,  false => .ygr
  | false, false, false => .yog | true,  false, false => .ybo

private theorem octaFacePos_ofPos (b0 b1 b2 : Bool) :
    octaFacePos (octaFaceOfPos b0 b1 b2) 0 = b0 ∧
    octaFacePos (octaFaceOfPos b0 b1 b2) 1 = b1 ∧
    octaFacePos (octaFaceOfPos b0 b1 b2) 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private theorem octaFacePos_injective : Function.Injective octaFacePos := by
  intro f₁ f₂ h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  cases f₁ <;> cases f₂ <;> first | rfl | (exfalso; revert h0 h1 h2; decide)

private def octaFaceSign (f : OctaFace) (j : Fin 3) : ℝ :=
  if octaFacePos f j then 1 else -1

private noncomputable def faceSign (F : SimplexFaces octahedronComplex 2) (j : Fin 3) : ℝ :=
  octaFaceSign (octaFaceEquivSimplexFaces.symm F) j

private theorem faceSign_eq_one_or_neg_one (F : SimplexFaces octahedronComplex 2) (j : Fin 3) :
    faceSign F j = 1 ∨ faceSign F j = -1 := by
  unfold faceSign octaFaceSign
  cases octaFacePos (octaFaceEquivSimplexFaces.symm F) j <;> simp

private theorem faceSign_sq (F : SimplexFaces octahedronComplex 2) (j : Fin 3) :
    faceSign F j * faceSign F j = 1 := by
  rcases faceSign_eq_one_or_neg_one F j with h | h <;> rw [h] <;> norm_num

private theorem abs_faceSign (F : SimplexFaces octahedronComplex 2) (j : Fin 3) :
    |faceSign F j| = 1 := by
  rcases faceSign_eq_one_or_neg_one F j with h | h <;> rw [h] <;> norm_num

private theorem faceSign_injective : Function.Injective faceSign := by
  intro F₁ F₂ h
  apply octaFaceEquivSimplexFaces.symm.injective; apply octaFacePos_injective; funext j
  have hj := congrFun h j; unfold faceSign octaFaceSign at hj
  cases h1 : octaFacePos (octaFaceEquivSimplexFaces.symm F₁) j <;>
    cases h2 : octaFacePos (octaFaceEquivSimplexFaces.symm F₂) j <;>
    simp_all <;> norm_num at hj

private def octaPos : OctaVertex → Bool
  | .b | .r | .w => true
  | .g | .o | .y => false

private theorem mem_face2_iff_faceSign (F : SimplexFaces octahedronComplex 2) (v : OctaVertex) :
    v ∈ F.1 ↔ octaSign v = faceSign F (octaAxis v) := by
  have hF : (octaFaceEquivSimplexFaces.symm F).toSimplexFace = F := by
    rw [← octaFaceEquivSimplexFaces_apply]; exact octaFaceEquivSimplexFaces.apply_symm_apply F
  conv_lhs => rw [← hF]
  let f := octaFaceEquivSimplexFaces.symm F
  change v ∈ f.toSimplexFace.1 ↔ octaSign v = octaFaceSign f (octaAxis v)
  rw [f.triple.mem_iff, OctaFace.triple_v₁, OctaFace.triple_v₂, OctaFace.triple_v₃]
  have hbool : (v = f.verts.1 ∨ v = f.verts.2.1 ∨ v = f.verts.2.2) ↔
      octaPos v = octaFacePos f (octaAxis v) := by
    cases f <;> cases v <;> decide
  rw [hbool]
  unfold octaFaceSign
  cases h : octaFacePos f (octaAxis v) <;> cases v <;>
    simp [octaPos, octaSign] <;> norm_num

private theorem mem_face2_of_pos_mul_sign {F : SimplexFaces octahedronComplex 2}
    {v : OctaVertex} {c : ℝ} (hc : 0 < c)
    (h : 0 ≤ faceSign F (octaAxis v) * (c * octaSign v)) : v ∈ F.1 := by
  rw [mem_face2_iff_faceSign]
  rcases faceSign_eq_one_or_neg_one F (octaAxis v) with hs | hs <;>
    cases v <;> simp only [octaSign, hs] at h ⊢ <;> nlinarith

private theorem mem_face2_iff_coord_nonneg (F : SimplexFaces octahedronComplex 2)
    (v : OctaVertex) : v ∈ F.1 ↔ ∀ j : Fin 3, 0 ≤ faceSign F j * octaCoord v j := by
  refine ⟨fun hv j ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_face2_iff_faceSign] at hv
    by_cases hj : j = octaAxis v
    · subst hj; rw [octaCoord_self, ← hv, octaSign_sq]; norm_num
    · rw [octaCoord_of_ne hj, mul_zero]
  · have ha := h (octaAxis v); rw [octaCoord_self] at ha
    exact mem_face2_of_pos_mul_sign (c := 1) one_pos (by simpa using ha)

private theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> simp

private theorem exists_face2_matching_signs (x : Fin 3 → ℝ) :
    ∃ F : SimplexFaces octahedronComplex 2, ∀ j : Fin 3, 0 ≤ faceSign F j * x j := by
  let f := octaFaceOfPos (decide (0 < x 0)) (decide (0 < x 1)) (decide (0 < x 2))
  refine ⟨f.toSimplexFace, fun j ↦ ?_⟩
  have hf : faceSign f.toSimplexFace j = octaFaceSign f j := by simp [faceSign]
  rw [hf, octaFaceSign]
  obtain ⟨h0, h1, h2⟩ := octaFacePos_ofPos (decide (0 < x 0)) (decide (0 < x 1)) (decide (0 < x 2))
  rcases fin3_cases j with rfl | rfl | rfl
  · rw [h0]; by_cases h : 0 < x 0 <;> simp [h] <;> linarith
  · rw [h1]; by_cases h : 0 < x 1 <;> simp [h] <;> linarith
  · rw [h2]; by_cases h : 0 < x 2 <;> simp [h] <;> linarith

private theorem faceSign_mul_eq_abs {F : SimplexFaces octahedronComplex 2} {j : Fin 3} {r : ℝ}
    (h : 0 ≤ faceSign F j * r) : faceSign F j * r = |r| := by
  rcases faceSign_eq_one_or_neg_one F j with hs | hs
  · rw [hs, one_mul] at h ⊢; exact (abs_of_nonneg h).symm
  · rw [hs, neg_one_mul] at h ⊢; exact (abs_of_nonpos (by linarith)).symm

private theorem faceSign_eq_of_pos_mul {F₁ F₂ : SimplexFaces octahedronComplex 2} {j : Fin 3}
    {r : ℝ} (h₁ : 0 < faceSign F₁ j * r) (h₂ : 0 < faceSign F₂ j * r) :
    faceSign F₁ j = faceSign F₂ j := by
  rcases faceSign_eq_one_or_neg_one F₁ j with s₁ | s₁ <;>
    rcases faceSign_eq_one_or_neg_one F₂ j with s₂ | s₂ <;>
    rw [s₁] at h₁ ⊢ <;> rw [s₂] at h₂ ⊢ <;> linarith

/-! ### Generic `HomotopyPushout` Case Split and 3-Coordinate Helpers -/

private theorem pushout_cases {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(A, X)} {g : C(A, Y)} (z : HomotopyPushout f g) :
    (∃ x, z = HomotopyPushout.inl f g x) ∨
    (∃ y, z = HomotopyPushout.inr f g y) ∨
    (∃ (t : unitInterval) (a : A), (0 : ℝ) < t ∧ (t : ℝ) < 1 ∧
      z = HomotopyPushout.mkCyl f g (t, a)) := by
  induction z using HomotopyPushout.ind with
  | left x => exact Or.inl ⟨x, rfl⟩
  | right y => exact Or.inr (Or.inl ⟨y, rfl⟩)
  | cyl q =>
    rcases q with ⟨t, a⟩
    by_cases h0 : t = 0
    · subst h0; exact Or.inl ⟨f a, HomotopyPushout.mkCyl_zero a⟩
    · by_cases h1 : t = 1
      · subst h1; exact Or.inr (Or.inl ⟨g a, HomotopyPushout.mkCyl_one a⟩)
      · exact Or.inr (Or.inr ⟨t, a,
          lt_of_le_of_ne t.2.1 (Ne.symm fun h ↦ h0 (Subtype.ext h)),
          lt_of_le_of_ne t.2.2 (fun h ↦ h1 (Subtype.ext h)), rfl⟩)

private def otherFin2 : Fin 2 → Fin 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0

private theorem otherFin2_ne (i : Fin 2) : otherFin2 i ≠ i := by fin_cases i <;> decide

private theorem sum_fin3_of_two {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) (f : Fin 3 → ℝ)
    (h0 : ∀ j : Fin 3, j ≠ j₁ → j ≠ j₂ → f j = 0) : f 0 + f 1 + f 2 = f j₁ + f j₂ := by
  rcases fin3_cases j₁ with rfl | rfl | rfl <;> rcases fin3_cases j₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [h0 2 (by decide) (by decide), add_zero]
  · rw [h0 1 (by decide) (by decide), add_zero]
  · rw [h0 2 (by decide) (by decide), add_zero, add_comm]
  · exact absurd rfl hne
  · rw [h0 0 (by decide) (by decide), zero_add]
  · rw [h0 1 (by decide) (by decide), add_zero, add_comm]
  · rw [h0 0 (by decide) (by decide), zero_add, add_comm]
  · exact absurd rfl hne

private theorem max_fin3_of_two {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) (f : Fin 3 → ℝ)
    (hnn₁ : 0 ≤ f j₁) (hnn₂ : 0 ≤ f j₂) (h0 : ∀ j : Fin 3, j ≠ j₁ → j ≠ j₂ → f j = 0) :
    max (f 0) (max (f 1) (f 2)) = max (f j₁) (f j₂) := by
  rcases fin3_cases j₁ with rfl | rfl | rfl <;> rcases fin3_cases j₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [h0 2 (by decide) (by decide), max_eq_left hnn₂]
  · rw [h0 1 (by decide) (by decide), max_eq_right hnn₂]
  · rw [h0 2 (by decide) (by decide), max_eq_left hnn₁, max_comm]
  · exact absurd rfl hne
  · rw [h0 0 (by decide) (by decide), max_eq_right (le_max_of_le_left hnn₁)]
  · rw [h0 1 (by decide) (by decide), max_eq_right hnn₁, max_comm]
  · rw [h0 0 (by decide) (by decide), max_eq_right (le_max_of_le_left hnn₂), max_comm]
  · exact absurd rfl hne

private theorem exists_zero_of_ne_two {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) (f : Fin 3 → ℝ)
    (h0 : ∀ j : Fin 3, j ≠ j₁ → j ≠ j₂ → f j = 0) : f 0 = 0 ∨ f 1 = 0 ∨ f 2 = 0 := by
  rcases fin3_cases j₁ with rfl | rfl | rfl <;> rcases fin3_cases j₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact Or.inr (Or.inr (h0 2 (by decide) (by decide)))
  · exact Or.inr (Or.inl (h0 1 (by decide) (by decide)))
  · exact Or.inr (Or.inr (h0 2 (by decide) (by decide)))
  · exact absurd rfl hne
  · exact Or.inl (h0 0 (by decide) (by decide))
  · exact Or.inr (Or.inl (h0 1 (by decide) (by decide)))
  · exact Or.inl (h0 0 (by decide) (by decide))
  · exact absurd rfl hne

private def maxCoord (x : Fin 3 → ℝ) : ℝ := max |x 0| (max |x 1| |x 2|)

private def minCoord (x : Fin 3 → ℝ) : ℝ := min |x 0| (min |x 1| |x 2|)

/-! ### Embedding the 1-Realization into the 1-Skeleton of `L1Sphere` -/

private theorem edgeEndpoint_axis_ne (e : SimplexFaces octahedronComplex 1) (i : Fin 2) :
    octaAxis (edgeEndpoint e i) ≠ octaAxis (edgeEndpoint e (otherFin2 i)) := by
  rw [octaAxis_ne_iff]
  refine ⟨fun h ↦ (otherFin2_ne i).symm (edgeEndpoint_injective e h), fun h ↦ ?_⟩
  have hmem := (mem_octahedronComplex.mp e.2.1).2 (edgeEndpoint e i) (edgeEndpoint_mem e i)
  rw [← h] at hmem; exact hmem (edgeEndpoint_mem e (otherFin2 i))

private noncomputable def edgeHubCoord (e : SimplexFaces octahedronComplex 1) (j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (octaCoord (edgeEndpoint e 0) j + octaCoord (edgeEndpoint e 1) j)

private theorem edgeHubCoord_eq_pair (e : SimplexFaces octahedronComplex 1)
    (i : Fin 2) (j : Fin 3) :
    edgeHubCoord e j =
      (1 / 2 : ℝ) * (octaCoord (edgeEndpoint e i) j +
        octaCoord (edgeEndpoint e (otherFin2 i)) j) := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    change (1 / 2 : ℝ) * (octaCoord (edgeEndpoint e 0) j + octaCoord (edgeEndpoint e 1) j) =
      (1 / 2 : ℝ) * (octaCoord (edgeEndpoint e 1) j + octaCoord (edgeEndpoint e 0) j)
    ring

private noncomputable def edgeSpokeCoord (e : SimplexFaces octahedronComplex 1) (i : Fin 2)
    (t : unitInterval) (j : Fin 3) : ℝ :=
  (1 - (t : ℝ)) * octaCoord (edgeEndpoint e i) j + (t : ℝ) * edgeHubCoord e j

private theorem edgeSpokeCoord_eq (e : SimplexFaces octahedronComplex 1) (i : Fin 2)
    (t : unitInterval) (j : Fin 3) :
    edgeSpokeCoord e i t j =
      (1 - (t : ℝ) / 2) * octaCoord (edgeEndpoint e i) j +
      ((t : ℝ) / 2) * octaCoord (edgeEndpoint e (otherFin2 i)) j := by
  rw [edgeSpokeCoord, edgeHubCoord_eq_pair e i j]; ring

private theorem edgeSpokeCoord_at_fst (e : SimplexFaces octahedronComplex 1) (i : Fin 2)
    (t : unitInterval) :
    edgeSpokeCoord e i t (octaAxis (edgeEndpoint e i)) =
      (1 - (t : ℝ) / 2) * octaSign (edgeEndpoint e i) := by
  rw [edgeSpokeCoord_eq, octaCoord_self, octaCoord_of_ne (edgeEndpoint_axis_ne e i),
    mul_zero, add_zero]

private theorem edgeSpokeCoord_at_snd (e : SimplexFaces octahedronComplex 1) (i : Fin 2)
    (t : unitInterval) :
    edgeSpokeCoord e i t (octaAxis (edgeEndpoint e (otherFin2 i))) =
      ((t : ℝ) / 2) * octaSign (edgeEndpoint e (otherFin2 i)) := by
  rw [edgeSpokeCoord_eq, octaCoord_of_ne (edgeEndpoint_axis_ne e i).symm, octaCoord_self,
    mul_zero, zero_add]

private theorem edgeSpokeCoord_of_ne (e : SimplexFaces octahedronComplex 1) (i : Fin 2)
    (t : unitInterval) {j : Fin 3} (h1 : j ≠ octaAxis (edgeEndpoint e i))
    (h2 : j ≠ octaAxis (edgeEndpoint e (otherFin2 i))) : edgeSpokeCoord e i t j = 0 := by
  rw [edgeSpokeCoord_eq, octaCoord_of_ne h1, octaCoord_of_ne h2]; ring

private theorem l1Norm_edgeSpokeCoord (e : SimplexFaces octahedronComplex 1) (i : Fin 2)
    (t : unitInterval) : l1Norm (edgeSpokeCoord e i t) = 1 := by
  unfold l1Norm; have ht0 := t.2.1; have ht1 := t.2.2
  rw [sum_fin3_of_two (edgeEndpoint_axis_ne e i) (fun j ↦ |edgeSpokeCoord e i t j|)
    (fun j h1 h2 ↦ by rw [edgeSpokeCoord_of_ne e i t h1 h2, abs_zero]),
    edgeSpokeCoord_at_fst, edgeSpokeCoord_at_snd, abs_mul, abs_mul,
    abs_octaSign, abs_octaSign, mul_one, mul_one,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

private theorem l1Norm_edgeHubCoord (e : SimplexFaces octahedronComplex 1) :
    l1Norm (edgeHubCoord e) = 1 := by
  have heq : edgeSpokeCoord e 0 1 = edgeHubCoord e := funext fun j ↦ by simp [edgeSpokeCoord]
  rw [← heq]; exact l1Norm_edgeSpokeCoord e 0 1

private theorem maxCoord_octaCoord (v : OctaVertex) : maxCoord (octaCoord v) = 1 := by
  cases v <;> simp [maxCoord, octaCoord, octaAxis, octaSign]

private theorem maxCoord_edgeSpokeCoord (e : SimplexFaces octahedronComplex 1) (i : Fin 2)
    (t : unitInterval) : maxCoord (edgeSpokeCoord e i t) = 1 - (t : ℝ) / 2 := by
  unfold maxCoord; have ht0 := t.2.1; have ht1 := t.2.2
  rw [max_fin3_of_two (edgeEndpoint_axis_ne e i) (fun j ↦ |edgeSpokeCoord e i t j|)
    (abs_nonneg _) (abs_nonneg _)
    (fun j h1 h2 ↦ by rw [edgeSpokeCoord_of_ne e i t h1 h2, abs_zero]),
    edgeSpokeCoord_at_fst, edgeSpokeCoord_at_snd, abs_mul, abs_mul,
    abs_octaSign, abs_octaSign, mul_one, mul_one,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  exact max_eq_left (by linarith)

private theorem maxCoord_edgeHubCoord (e : SimplexFaces octahedronComplex 1) :
    maxCoord (edgeHubCoord e) = 1 / 2 := by
  have heq : edgeSpokeCoord e 0 1 = edgeHubCoord e := funext fun j ↦ by simp [edgeSpokeCoord]
  have h := maxCoord_edgeSpokeCoord e 0 1
  rw [heq] at h; change maxCoord (edgeHubCoord e) = 1 - (1 : ℝ) / 2 at h; linarith

private theorem edgeHubCoord_at_endpoint (e : SimplexFaces octahedronComplex 1) {v : OctaVertex}
    (hv : v ∈ e.1) : edgeHubCoord e (octaAxis v) = (1 / 2 : ℝ) * octaSign v := by
  obtain ⟨i, hi⟩ := exists_edgeEndpoint_eq e hv
  have heq : edgeSpokeCoord e i 1 = edgeHubCoord e := funext fun j ↦ by simp [edgeSpokeCoord]
  have hsp := edgeSpokeCoord_at_fst e i 1
  rw [heq, hi] at hsp; change edgeHubCoord e (octaAxis v) = (1 - (1 : ℝ) / 2) * octaSign v at hsp
  linarith

private theorem edgeHubCoord_injective : Function.Injective edgeHubCoord := by
  intro e₁ e₂ h; apply Subtype.ext; ext v
  have hmem : ∀ e : SimplexFaces octahedronComplex 1,
      v ∈ e.1 ↔ edgeHubCoord e (octaAxis v) = (1 / 2 : ℝ) * octaSign v := fun e ↦ by
    refine ⟨edgeHubCoord_at_endpoint e, fun hev ↦ ?_⟩
    by_contra hnv
    have hpt : ∀ k : Fin 2, octaCoord (edgeEndpoint e k) (octaAxis v) = 0 ∨
        octaCoord (edgeEndpoint e k) (octaAxis v) = -octaSign v := fun k ↦ by
      by_cases ha : octaAxis v = octaAxis (edgeEndpoint e k)
      · right; rw [ha, octaCoord_self]
        have hne : v ≠ edgeEndpoint e k := fun hEq ↦ hnv (hEq ▸ edgeEndpoint_mem e k)
        cases hv0 : v <;> cases hek : edgeEndpoint e k <;>
          simp [hv0, hek, octaAxis, octaSign] at ha hne ⊢
      · left; exact octaCoord_of_ne ha
    unfold edgeHubCoord at hev
    have hsn : octaSign v = 1 ∨ octaSign v = -1 := by cases v <;> simp [octaSign]
    rcases hpt 0 with h0 | h0 <;> rcases hpt 1 with h1 | h1 <;> rcases hsn with hs | hs <;>
      rw [h0, h1, hs] at hev <;> linarith
  rw [hmem e₁, hmem e₂, h]

private theorem edgeSpokeCoord_injective {e₁ e₂ : SimplexFaces octahedronComplex 1}
    {i₁ i₂ : Fin 2} {t₁ t₂ : unitInterval} (ht10 : (0 : ℝ) < t₁) (ht11 : (t₁ : ℝ) < 1)
    (ht20 : (0 : ℝ) < t₂) (ht21 : (t₂ : ℝ) < 1)
    (hval : edgeSpokeCoord e₁ i₁ t₁ = edgeSpokeCoord e₂ i₂ t₂) :
    t₁ = t₂ ∧ e₁ = e₂ ∧ i₁ = i₂ := by
  have ht_eq : t₁ = t₂ := by
    have hm := congrArg maxCoord hval
    rw [maxCoord_edgeSpokeCoord, maxCoord_edgeSpokeCoord] at hm
    exact Subtype.ext (by linarith)
  subst ht_eq
  have ha_eq : edgeEndpoint e₁ i₁ = edgeEndpoint e₂ i₂ := by
    have h1 := congrFun hval (octaAxis (edgeEndpoint e₁ i₁))
    rw [edgeSpokeCoord_at_fst] at h1
    have haxis : octaAxis (edgeEndpoint e₁ i₁) = octaAxis (edgeEndpoint e₂ i₂) := by
      by_contra hne
      by_cases h2 : octaAxis (edgeEndpoint e₁ i₁) = octaAxis (edgeEndpoint e₂ (otherFin2 i₂))
      · rw [h2, edgeSpokeCoord_at_snd] at h1
        have habs := congrArg abs h1
        rw [abs_mul, abs_mul, abs_octaSign, abs_octaSign, mul_one, mul_one,
          abs_of_pos (by linarith), abs_of_pos (by linarith)] at habs; linarith
      · rw [edgeSpokeCoord_of_ne e₂ i₂ t₁ hne h2] at h1
        have habs := congrArg abs h1
        rw [abs_zero, abs_mul, abs_octaSign, mul_one, abs_of_pos (by linarith)] at habs; linarith
    rw [haxis, edgeSpokeCoord_at_fst] at h1
    exact octaVertex_eq_of_axis_sign haxis
      (mul_left_cancel₀ (by linarith : (1 - (t₁ : ℝ) / 2) ≠ 0) h1)
  have hb_eq : edgeEndpoint e₁ (otherFin2 i₁) = edgeEndpoint e₂ (otherFin2 i₂) := by
    have h1 := congrFun hval (octaAxis (edgeEndpoint e₁ (otherFin2 i₁)))
    rw [edgeSpokeCoord_at_snd] at h1
    have haxis : octaAxis (edgeEndpoint e₁ (otherFin2 i₁)) =
        octaAxis (edgeEndpoint e₂ (otherFin2 i₂)) := by
      by_contra hne
      by_cases h2 : octaAxis (edgeEndpoint e₁ (otherFin2 i₁)) = octaAxis (edgeEndpoint e₂ i₂)
      · rw [h2, edgeSpokeCoord_at_fst] at h1
        have habs := congrArg abs h1
        rw [abs_mul, abs_mul, abs_octaSign, abs_octaSign, mul_one, mul_one,
          abs_of_pos (by linarith), abs_of_pos (by linarith)] at habs; linarith
      · rw [edgeSpokeCoord_of_ne e₂ i₂ t₁ h2 hne] at h1
        have habs := congrArg abs h1
        rw [abs_zero, abs_mul, abs_octaSign, mul_one, abs_of_pos (by linarith)] at habs; linarith
    rw [haxis, edgeSpokeCoord_at_snd] at h1
    exact octaVertex_eq_of_axis_sign haxis
      (mul_left_cancel₀ (by linarith : ((t₁ : ℝ) / 2) ≠ 0) h1)
  have he_eq : e₁ = e₂ := by
    apply Subtype.ext; ext v
    have hset : ∀ (e : SimplexFaces octahedronComplex 1) (i : Fin 2),
        v ∈ e.1 ↔ v = edgeEndpoint e i ∨ v = edgeEndpoint e (otherFin2 i) := fun e i ↦ by
      rw [mem_face1_iff_edgeEndpoint]; fin_cases i <;> simp [otherFin2, or_comm]
    rw [hset e₁ i₁, hset e₂ i₂, ha_eq, hb_eq]
  subst he_eq
  exact ⟨rfl, rfl, edgeEndpoint_injective e₁ ha_eq⟩

private noncomputable def octaRealization1ToL1 :
    C(Realization1 octahedronComplex, L1Sphere) :=
  let u : C(Realization0 octahedronComplex, L1Sphere) :=
    DiscreteTag.continuousMap fun v ↦ ⟨octaCoord v, l1Norm_octaCoord v⟩
  let v : C(DiscreteTag (SimplexFaces octahedronComplex 1), L1Sphere) :=
    DiscreteTag.continuousMap fun e ↦ ⟨edgeHubCoord e, l1Norm_edgeHubCoord e⟩
  let H : (u.comp (edgeAttach0 octahedronComplex)).Homotopy (v.comp ContinuousMap.fst) :=
    { toFun := fun p ↦ ⟨edgeSpokeCoord p.2.1.of p.2.2.of p.1,
        l1Norm_edgeSpokeCoord p.2.1.of p.2.2.of p.1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
        have ht : Continuous (fun p : unitInterval ×
            (DiscreteTag (SimplexFaces octahedronComplex 1) × SimplicialSphere0) ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hc1 : Continuous (fun p : unitInterval ×
            (DiscreteTag (SimplexFaces octahedronComplex 1) × SimplicialSphere0) ↦
            octaCoord (edgeEndpoint p.2.1.of p.2.2.of) j) :=
          (continuous_of_discreteTopology
            (f := fun q : DiscreteTag (SimplexFaces octahedronComplex 1) × SimplicialSphere0 ↦
              octaCoord (edgeEndpoint q.1.of q.2.of) j)).comp continuous_snd
        have hc2 : Continuous (fun p : unitInterval ×
            (DiscreteTag (SimplexFaces octahedronComplex 1) × SimplicialSphere0) ↦
            edgeHubCoord p.2.1.of j) :=
          (continuous_of_discreteTopology
            (f := fun q : DiscreteTag (SimplexFaces octahedronComplex 1) × SimplicialSphere0 ↦
              edgeHubCoord q.1.of j)).comp continuous_snd
        exact ((continuous_const.sub ht).mul hc1).add (ht.mul hc2)
      map_zero_left := fun ⟨⟨e⟩, ⟨i⟩⟩ ↦ Subtype.ext (funext fun j ↦ by
        simp [u, edgeSpokeCoord, edgeAttach0_apply, DiscreteTag.continuousMap_apply])
      map_one_left := fun ⟨⟨e⟩, ⟨i⟩⟩ ↦ Subtype.ext (funext fun j ↦ by
        simp [v, edgeSpokeCoord, DiscreteTag.continuousMap_apply]) }
  HomotopyPushout.desc u v H

private theorem octaRealization1ToL1_inl (v : OctaVertex) :
    (octaRealization1ToL1 (HomotopyPushout.inl _ _ ⟨v⟩)).1 = octaCoord v := by
  unfold octaRealization1ToL1; rw [HomotopyPushout.desc_inl, DiscreteTag.continuousMap_apply]

private theorem octaRealization1ToL1_inr (e : SimplexFaces octahedronComplex 1) :
    (octaRealization1ToL1 (HomotopyPushout.inr _ _ ⟨e⟩)).1 = edgeHubCoord e := by
  unfold octaRealization1ToL1; rw [HomotopyPushout.desc_inr, DiscreteTag.continuousMap_apply]

private theorem octaRealization1ToL1_mkCyl (t : unitInterval)
    (e : SimplexFaces octahedronComplex 1) (i : Fin 2) :
    (octaRealization1ToL1 (HomotopyPushout.mkCyl _ _ (t, (⟨e⟩, ⟨i⟩)))).1 =
      edgeSpokeCoord e i t := rfl

private theorem octaRealization1ToL1_has_zero_coord (z : Realization1 octahedronComplex) :
    (octaRealization1ToL1 z).1 0 = 0 ∨ (octaRealization1ToL1 z).1 1 = 0 ∨
      (octaRealization1ToL1 z).1 2 = 0 := by
  induction z using HomotopyPushout.ind with
  | left v =>
    rcases v with ⟨v⟩; rw [octaRealization1ToL1_inl]; cases v <;> simp [octaCoord, octaAxis]
  | right e =>
    rcases e with ⟨e⟩; rw [octaRealization1ToL1_inr]
    have heq : edgeSpokeCoord e 0 1 = edgeHubCoord e := funext fun j ↦ by simp [edgeSpokeCoord]
    rw [← heq]
    exact exists_zero_of_ne_two (edgeEndpoint_axis_ne e 0) _
      (fun _ h1 h2 ↦ edgeSpokeCoord_of_ne e 0 1 h1 h2)
  | cyl q =>
    rcases q with ⟨t, ⟨e⟩, ⟨i⟩⟩; rw [octaRealization1ToL1_mkCyl]
    exact exists_zero_of_ne_two (edgeEndpoint_axis_ne e i) _
      (fun _ h1 h2 ↦ edgeSpokeCoord_of_ne e i t h1 h2)

private theorem octaRealization1ToL1_injective : Function.Injective octaRealization1ToL1 := by
  intro z₁ z₂ h
  have hval : (octaRealization1ToL1 z₁).1 = (octaRealization1ToL1 z₂).1 := congrArg Subtype.val h
  rcases pushout_cases z₁ with ⟨⟨v₁⟩, rfl⟩ | ⟨⟨e₁⟩, rfl⟩ | ⟨t₁, ⟨⟨e₁⟩, ⟨i₁⟩⟩, ht10, ht11, rfl⟩ <;>
  rcases pushout_cases z₂ with ⟨⟨v₂⟩, rfl⟩ | ⟨⟨e₂⟩, rfl⟩ | ⟨t₂, ⟨⟨e₂⟩, ⟨i₂⟩⟩, ht20, ht21, rfl⟩
  · rw [octaRealization1ToL1_inl, octaRealization1ToL1_inl] at hval
    exact congrArg (HomotopyPushout.inl _ _) (DiscreteTag.ext (octaCoord_injective hval))
  · have hm := congrArg maxCoord hval
    rw [octaRealization1ToL1_inl, octaRealization1ToL1_inr,
      maxCoord_octaCoord, maxCoord_edgeHubCoord] at hm; linarith
  · have hm := congrArg maxCoord hval
    rw [octaRealization1ToL1_inl, octaRealization1ToL1_mkCyl,
      maxCoord_octaCoord, maxCoord_edgeSpokeCoord] at hm; linarith
  · have hm := congrArg maxCoord hval
    rw [octaRealization1ToL1_inr, octaRealization1ToL1_inl,
      maxCoord_edgeHubCoord, maxCoord_octaCoord] at hm; linarith
  · rw [octaRealization1ToL1_inr, octaRealization1ToL1_inr] at hval
    exact congrArg (HomotopyPushout.inr _ _) (DiscreteTag.ext (edgeHubCoord_injective hval))
  · have hm := congrArg maxCoord hval
    rw [octaRealization1ToL1_inr, octaRealization1ToL1_mkCyl,
      maxCoord_edgeHubCoord, maxCoord_edgeSpokeCoord] at hm; linarith
  · have hm := congrArg maxCoord hval
    rw [octaRealization1ToL1_mkCyl, octaRealization1ToL1_inl,
      maxCoord_edgeSpokeCoord, maxCoord_octaCoord] at hm; linarith
  · have hm := congrArg maxCoord hval
    rw [octaRealization1ToL1_mkCyl, octaRealization1ToL1_inr,
      maxCoord_edgeSpokeCoord, maxCoord_edgeHubCoord] at hm; linarith
  · rw [octaRealization1ToL1_mkCyl, octaRealization1ToL1_mkCyl] at hval
    obtain ⟨rfl, rfl, rfl⟩ := edgeSpokeCoord_injective ht10 ht11 ht20 ht21 hval; rfl

private theorem octaRealization1ToL1_surj_on_skeleton {x : L1Sphere}
    (hz : x.1 0 = 0 ∨ x.1 1 = 0 ∨ x.1 2 = 0) :
    ∃ z : Realization1 octahedronComplex, octaRealization1ToL1 z = x := by
  have hex : ∃ (j₁ j₂ j₃ : Fin 3), j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      x.1 j₃ = 0 ∧ |x.1 j₂| ≤ |x.1 j₁| := by
    rcases hz with h0 | h1 | h2
    · by_cases hle : |x.1 2| ≤ |x.1 1|
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h0, hle⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, h0, le_of_not_ge hle⟩
    · by_cases hle : |x.1 2| ≤ |x.1 0|
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h1, hle⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h1, le_of_not_ge hle⟩
    · by_cases hle : |x.1 1| ≤ |x.1 0|
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h2, hle⟩
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h2, le_of_not_ge hle⟩
  obtain ⟨j₁, j₂, j₃, h12, h13, h23, hx3, hle⟩ := hex
  have hsum : |x.1 j₁| + |x.1 j₂| = 1 := by
    have h1 : l1Norm x.1 = 1 := x.2; unfold l1Norm at h1
    rw [sum_fin3_of_two h12 (fun j ↦ |x.1 j|) (fun j hj1 hj2 ↦ by
      have hj3 : j = j₃ := by
        fin_cases j <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> simp_all
      rw [hj3, hx3, abs_zero])] at h1
    exact h1
  have hx1ne : x.1 j₁ ≠ 0 := abs_pos.mp (by linarith)
  by_cases hx2 : x.1 j₂ = 0
  · let v₁ := octaVertexOfAxisPos j₁ (decide (0 < x.1 j₁))
    refine ⟨HomotopyPushout.inl _ _ ⟨v₁⟩, Subtype.ext (funext fun j ↦ ?_)⟩
    rw [octaRealization1ToL1_inl]
    by_cases hj1 : j = j₁
    · subst hj1
      have hcoord : octaCoord v₁ j = octaSign v₁ := by
        have hax : j = octaAxis v₁ := (octaAxis_ofAxisPos j (decide (0 < x.1 j))).symm
        rw [hax, octaCoord_self]
      rw [hcoord]
      have habs1 : |x.1 j| = 1 := by rw [hx2, abs_zero, add_zero] at hsum; exact hsum
      have h := abs_mul_octaSign_eq_of_ne_zero j hx1ne; rwa [habs1, one_mul] at h
    · rw [octaCoord_of_ne (by rw [octaAxis_ofAxisPos]; exact hj1)]
      by_cases hj2 : j = j₂
      · rw [hj2, hx2]
      · have hj3 : j = j₃ := by
          fin_cases j <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> simp_all
        rw [hj3, hx3]
  · let v₁ := octaVertexOfAxisPos j₁ (decide (0 < x.1 j₁))
    let v₂ := octaVertexOfAxisPos j₂ (decide (0 < x.1 j₂))
    have hv12 : v₁ ≠ v₂ ∧ v₂ ≠ v₁.opp :=
      octaAxis_ne_iff.mp (by rw [octaAxis_ofAxisPos, octaAxis_ofAxisPos]; exact h12)
    let e : SimplexFaces octahedronComplex 1 :=
      ⟨{v₁, v₂}, pair_mem_octahedronComplex_iff.mpr hv12.2, Finset.card_pair hv12.1⟩
    obtain ⟨i, hi⟩ := exists_edgeEndpoint_eq e (Finset.mem_insert_self v₁ {v₂})
    have hv2_eq : edgeEndpoint e (otherFin2 i) = v₂ := by
      have hne : edgeEndpoint e (otherFin2 i) ≠ v₁ := by
        rw [← hi]; exact fun hEq ↦ otherFin2_ne i (edgeEndpoint_injective e hEq)
      have hm2 := edgeEndpoint_mem e (otherFin2 i)
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hm2
      exact hm2.resolve_left hne
    let t : unitInterval := ⟨2 * |x.1 j₂|, by constructor <;> linarith [abs_nonneg (x.1 j₂)]⟩
    refine ⟨HomotopyPushout.mkCyl _ _ (t, (⟨e⟩, ⟨i⟩)), Subtype.ext (funext fun j ↦ ?_)⟩
    rw [octaRealization1ToL1_mkCyl]
    by_cases hj1 : j = j₁
    · subst hj1
      have hsp : edgeSpokeCoord e i t j = (1 - (t : ℝ) / 2) * octaSign v₁ := by
        have hja : j = octaAxis (edgeEndpoint e i) := by rw [hi, octaAxis_ofAxisPos]
        rw [hja, edgeSpokeCoord_at_fst, hi]
      rw [hsp, show 1 - (t : ℝ) / 2 = |x.1 j| by simp [t]; linarith]
      exact abs_mul_octaSign_eq_of_ne_zero j hx1ne
    · by_cases hj2 : j = j₂
      · subst hj2
        have hsp : edgeSpokeCoord e i t j = ((t : ℝ) / 2) * octaSign v₂ := by
          have hjb : j = octaAxis (edgeEndpoint e (otherFin2 i)) := by
            rw [hv2_eq, octaAxis_ofAxisPos]
          rw [hjb, edgeSpokeCoord_at_snd, hv2_eq]
        rw [hsp, show (t : ℝ) / 2 = |x.1 j| by simp [t]]
        exact abs_mul_octaSign_eq_of_ne_zero j hx2
      · have hj3 : j = j₃ := by
          fin_cases j <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> simp_all
        rw [edgeSpokeCoord_of_ne e i t
          (by rw [hi, octaAxis_ofAxisPos]; exact hj1)
          (by rw [hv2_eq, octaAxis_ofAxisPos]; exact hj2), hj3, hx3]

/-! ### Action of `faceBoundaryMap` on Octant Boundaries -/

private theorem faceEdgeMap_injective (F : SimplexFaces octahedronComplex 2) :
    Function.Injective (faceEdgeMap F) := by
  intro e₁ e₂ h; apply Subtype.ext; ext i; constructor
  · intro hi
    obtain ⟨j, hj, hij⟩ := (mem_faceEdgeMap F e₂ (faceVertex F i)).mp
      (h ▸ (mem_faceEdgeMap F e₁ (faceVertex F i)).mpr ⟨i, hi, rfl⟩)
    exact (faceVertex F).injective hij ▸ hj
  · intro hi
    obtain ⟨j, hj, hij⟩ := (mem_faceEdgeMap F e₁ (faceVertex F i)).mp
      (h.symm ▸ (mem_faceEdgeMap F e₂ (faceVertex F i)).mpr ⟨i, hi, rfl⟩)
    exact (faceVertex F).injective hij ▸ hj

private theorem faceBoundaryMap_inl (F : SimplexFaces octahedronComplex 2) (j : Fin 3) :
    faceBoundaryMap octahedronComplex F (HomotopyPushout.inl _ _ ⟨j⟩) =
      HomotopyPushout.inl _ _ ⟨faceVertex F j⟩ := by
  have h := faceBoundaryMap_vertex octahedronComplex F j
  rwa [realization1Vertex_def, realization1Vertex_def] at h

private theorem faceBoundaryMap_inr (F : SimplexFaces octahedronComplex 2)
    (e : SimplexFaces (simplexBoundary 2) 1) :
    faceBoundaryMap octahedronComplex F (HomotopyPushout.inr _ _ ⟨e⟩) =
      HomotopyPushout.inr _ _ ⟨faceEdgeMap F e⟩ := by
  have h := faceBoundaryMap_hub octahedronComplex F e
  rwa [realization1Hub_def, realization1Hub_def] at h

private theorem faceBoundaryMap_in_octant (F : SimplexFaces octahedronComplex 2)
    (p : SimplicialSphere1) (j : Fin 3) :
    0 ≤ faceSign F j *
      (octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)).1 j := by
  have hsub : ∀ (e : SimplexFaces (simplexBoundary 2) 1) (v : OctaVertex),
      v ∈ (faceEdgeMap F e).1 → v ∈ F.1 := fun e v hv ↦ by
    obtain ⟨m, _, rfl⟩ := (mem_faceEdgeMap F e v).mp hv; exact faceVertex_mem F m
  induction p using HomotopyPushout.ind with
  | left v =>
    rcases v with ⟨v⟩; rw [faceBoundaryMap_inl, octaRealization1ToL1_inl]
    exact (mem_face2_iff_coord_nonneg F (faceVertex F v)).mp (faceVertex_mem F v) j
  | right e =>
    rcases e with ⟨e⟩; rw [faceBoundaryMap_inr, octaRealization1ToL1_inr, edgeHubCoord]
    have h0 := (mem_face2_iff_coord_nonneg F _).mp (hsub e _ (edgeEndpoint_mem _ 0)) j
    have h1 := (mem_face2_iff_coord_nonneg F _).mp (hsub e _ (edgeEndpoint_mem _ 1)) j
    nlinarith
  | cyl q =>
    rcases q with ⟨t, ⟨e⟩, ⟨i⟩⟩
    obtain ⟨k, _, hk⟩ := faceBoundaryMap_mkCyl octahedronComplex F e i
    rw [hk t, octaRealization1ToL1_mkCyl, edgeSpokeCoord_eq]
    have h0 := (mem_face2_iff_coord_nonneg F _).mp (hsub e _ (edgeEndpoint_mem _ k)) j
    have h1 := (mem_face2_iff_coord_nonneg F _).mp (hsub e _ (edgeEndpoint_mem _ (otherFin2 k))) j
    have ht0 := t.2.1; have ht1 := t.2.2; nlinarith

private theorem octaRealization1ToL1_comp_faceBoundaryMap_injective
    (F : SimplexFaces octahedronComplex 2) :
    Function.Injective (fun p : SimplicialSphere1 ↦
      octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)) := by
  intro p₁ p₂ h
  have h1 := octaRealization1ToL1_injective h
  rcases pushout_cases p₁ with ⟨⟨j₁⟩, rfl⟩ | ⟨⟨e₁⟩, rfl⟩ | ⟨t₁, ⟨⟨e₁⟩, ⟨i₁⟩⟩, ht10, ht11, rfl⟩ <;>
  rcases pushout_cases p₂ with ⟨⟨j₂⟩, rfl⟩ | ⟨⟨e₂⟩, rfl⟩ | ⟨t₂, ⟨⟨e₂⟩, ⟨i₂⟩⟩, ht20, ht21, rfl⟩
  · rw [faceBoundaryMap_inl, faceBoundaryMap_inl, HomotopyPushout.inl_inj] at h1
    exact congrArg (HomotopyPushout.inl _ _)
      (DiscreteTag.ext ((faceVertex F).injective (congrArg DiscreteTag.of h1)))
  · rw [faceBoundaryMap_inl, faceBoundaryMap_inr] at h1
    exact absurd h1 (HomotopyPushout.inl_ne_inr _ _)
  · obtain ⟨k₂, _, hk₂⟩ := faceBoundaryMap_mkCyl octahedronComplex F e₂ i₂
    rw [faceBoundaryMap_inl, hk₂ t₂] at h1
    have : (t₂ : ℝ) = 0 := congrArg Subtype.val (HomotopyPushout.mkCyl_eq_inl_iff.mp h1.symm).1
    linarith
  · rw [faceBoundaryMap_inr, faceBoundaryMap_inl] at h1
    exact absurd h1.symm (HomotopyPushout.inl_ne_inr _ _)
  · rw [faceBoundaryMap_inr, faceBoundaryMap_inr, HomotopyPushout.inr_inj] at h1
    exact congrArg (HomotopyPushout.inr _ _)
      (DiscreteTag.ext (faceEdgeMap_injective F (congrArg DiscreteTag.of h1)))
  · obtain ⟨k₂, _, hk₂⟩ := faceBoundaryMap_mkCyl octahedronComplex F e₂ i₂
    rw [faceBoundaryMap_inr, hk₂ t₂] at h1
    have : (t₂ : ℝ) = 1 := congrArg Subtype.val (HomotopyPushout.mkCyl_eq_inr_iff.mp h1.symm).1
    linarith
  · obtain ⟨k₁, _, hk₁⟩ := faceBoundaryMap_mkCyl octahedronComplex F e₁ i₁
    rw [hk₁ t₁, faceBoundaryMap_inl] at h1
    have : (t₁ : ℝ) = 0 := congrArg Subtype.val (HomotopyPushout.mkCyl_eq_inl_iff.mp h1).1
    linarith
  · obtain ⟨k₁, _, hk₁⟩ := faceBoundaryMap_mkCyl octahedronComplex F e₁ i₁
    rw [hk₁ t₁, faceBoundaryMap_inr] at h1
    have : (t₁ : ℝ) = 1 := congrArg Subtype.val (HomotopyPushout.mkCyl_eq_inr_iff.mp h1).1
    linarith
  · obtain ⟨k₁, hk₁_eq, hk₁⟩ := faceBoundaryMap_mkCyl octahedronComplex F e₁ i₁
    obtain ⟨k₂, hk₂_eq, hk₂⟩ := faceBoundaryMap_mkCyl octahedronComplex F e₂ i₂
    have hval : edgeSpokeCoord (faceEdgeMap F e₁) k₁ t₁ =
        edgeSpokeCoord (faceEdgeMap F e₂) k₂ t₂ := by
      have h' := congrArg (fun z ↦ (octaRealization1ToL1 z).1) h1
      rwa [hk₁ t₁, hk₂ t₂, octaRealization1ToL1_mkCyl, octaRealization1ToL1_mkCyl] at h'
    obtain ⟨rfl, hfe, hk_eq⟩ := edgeSpokeCoord_injective ht10 ht11 ht20 ht21 hval
    have he_eq : e₁ = e₂ := faceEdgeMap_injective F hfe
    subst he_eq; subst hk_eq
    have hi_eq : i₁ = i₂ :=
      edgeEndpoint_injective e₁ ((faceVertex F).injective (hk₁_eq.symm.trans hk₂_eq))
    subst hi_eq; rfl

private theorem faceBoundaryMap_surj_on_octant_boundary
    (F : SimplexFaces octahedronComplex 2) {x : L1Sphere}
    (hoct : ∀ j : Fin 3, 0 ≤ faceSign F j * x.1 j)
    (hz : x.1 0 = 0 ∨ x.1 1 = 0 ∨ x.1 2 = 0) :
    ∃ p : SimplicialSphere1,
      octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p) = x := by
  obtain ⟨z, rfl⟩ := octaRealization1ToL1_surj_on_skeleton hz
  have hlift_edge : ∀ e' : SimplexFaces octahedronComplex 1, e'.1 ⊆ F.1 →
      ∃ e : SimplexFaces (simplexBoundary 2) 1, faceEdgeMap F e = e' := fun e' hsub ↦ by
    obtain ⟨j₀, hj₀⟩ := (mem_face2_iff_faceVertex F _).mp (hsub (edgeEndpoint_mem e' 0))
    obtain ⟨j₁, hj₁⟩ := (mem_face2_iff_faceVertex F _).mp (hsub (edgeEndpoint_mem e' 1))
    have hne : j₀ ≠ j₁ := fun h ↦ edgeEndpoint_ne e' (hj₀.symm.trans (h ▸ hj₁))
    refine ⟨⟨{j₀, j₁}, mem_simplexBoundary_succ.mpr
      ⟨⟨j₀, by simp⟩, by rw [Finset.card_pair hne]⟩, Finset.card_pair hne⟩, Subtype.ext (by
        ext v; rw [mem_faceEdgeMap, mem_face1_iff_edgeEndpoint]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨m, hm, hm'⟩ ↦ hm.elim (fun h ↦ Or.inl (hm' ▸ h ▸ hj₀))
          (fun h ↦ Or.inr (hm' ▸ h ▸ hj₁)),
          fun h ↦ h.elim (fun h ↦ ⟨j₀, Or.inl rfl, h ▸ hj₀⟩)
            (fun h ↦ ⟨j₁, Or.inr rfl, h ▸ hj₁⟩)⟩)⟩
  rcases pushout_cases z with ⟨⟨v⟩, rfl⟩ | ⟨⟨e'⟩, rfl⟩ | ⟨t, ⟨⟨e'⟩, ⟨k⟩⟩, ht0, ht1, rfl⟩
  · have hvF : v ∈ F.1 := (mem_face2_iff_coord_nonneg F v).mpr fun j ↦ by
      simpa [octaRealization1ToL1_inl] using hoct j
    obtain ⟨j, hj⟩ := (mem_face2_iff_faceVertex F v).mp hvF
    exact ⟨HomotopyPushout.inl _ _ ⟨j⟩, by rw [faceBoundaryMap_inl, hj]⟩
  · have hsub : e'.1 ⊆ F.1 := fun v hv ↦ by
      have hnon := hoct (octaAxis v)
      rw [octaRealization1ToL1_inr, edgeHubCoord_at_endpoint e' hv] at hnon
      exact mem_face2_of_pos_mul_sign (by norm_num : (0 : ℝ) < 1 / 2) hnon
    obtain ⟨e, he⟩ := hlift_edge e' hsub
    exact ⟨HomotopyPushout.inr _ _ ⟨e⟩, by rw [faceBoundaryMap_inr, he]⟩
  · have hsub : e'.1 ⊆ F.1 := fun v hv ↦ by
      have ha : edgeEndpoint e' k ∈ F.1 := by
        have hnon := hoct (octaAxis (edgeEndpoint e' k))
        rw [octaRealization1ToL1_mkCyl, edgeSpokeCoord_at_fst] at hnon
        exact mem_face2_of_pos_mul_sign (by linarith) hnon
      have hb : edgeEndpoint e' (otherFin2 k) ∈ F.1 := by
        have hnon := hoct (octaAxis (edgeEndpoint e' (otherFin2 k)))
        rw [octaRealization1ToL1_mkCyl, edgeSpokeCoord_at_snd] at hnon
        exact mem_face2_of_pos_mul_sign (by linarith) hnon
      have hm := (mem_face1_iff_edgeEndpoint e' v).mp hv
      fin_cases k <;> rcases hm with rfl | rfl <;> assumption
    obtain ⟨e, he⟩ := hlift_edge e' hsub
    obtain ⟨j, hj_mem, hj_eq⟩ := (mem_faceEdgeMap F e _).mp (he.symm ▸ edgeEndpoint_mem e' k)
    obtain ⟨i, hi⟩ := exists_edgeEndpoint_eq e hj_mem
    obtain ⟨k', hk'_eq, hk'⟩ := faceBoundaryMap_mkCyl octahedronComplex F e i
    have hk_eq : k' = k :=
      edgeEndpoint_injective (faceEdgeMap F e) (by rw [hk'_eq, hi, hj_eq, he])
    exact ⟨HomotopyPushout.mkCyl _ _ (t, (⟨e⟩, ⟨i⟩)), by rw [hk' t, he, hk_eq]⟩

/-! ### Continuous Bijection from `Realization2 octahedronComplex` to `L1Sphere` -/

private noncomputable def faceBaryCoord (F : SimplexFaces octahedronComplex 2) (j : Fin 3) : ℝ :=
  (1 / 3 : ℝ) * faceSign F j

private theorem l1Norm_faceBaryCoord (F : SimplexFaces octahedronComplex 2) :
    l1Norm (faceBaryCoord F) = 1 := by
  simp only [l1Norm, faceBaryCoord, abs_mul, abs_faceSign, mul_one]; norm_num

private theorem minCoord_faceBaryCoord (F : SimplexFaces octahedronComplex 2) :
    minCoord (faceBaryCoord F) = 1 / 3 := by
  simp only [minCoord, faceBaryCoord, abs_mul, abs_faceSign, mul_one]; norm_num

private noncomputable def faceConeCoord (F : SimplexFaces octahedronComplex 2)
    (p : SimplicialSphere1) (t : unitInterval) (j : Fin 3) : ℝ :=
  (1 - (t : ℝ)) * (octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)).1 j +
    (t : ℝ) * faceBaryCoord F j

private theorem faceSign_mul_faceConeCoord (F : SimplexFaces octahedronComplex 2)
    (p : SimplicialSphere1) (t : unitInterval) (j : Fin 3) :
    faceSign F j * faceConeCoord F p t j =
      (1 - (t : ℝ)) * |(octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)).1 j| +
      (t : ℝ) / 3 := by
  have hmul := faceSign_mul_eq_abs (faceBoundaryMap_in_octant F p j)
  calc faceSign F j * faceConeCoord F p t j
      = (1 - (t : ℝ)) * (faceSign F j *
          (octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)).1 j) +
        (t : ℝ) * ((1 / 3 : ℝ) * (faceSign F j * faceSign F j)) := by
          unfold faceConeCoord faceBaryCoord; ring
    _ = (1 - (t : ℝ)) * |(octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)).1 j| +
        (t : ℝ) / 3 := by rw [hmul, faceSign_sq]; ring

private theorem abs_faceConeCoord (F : SimplexFaces octahedronComplex 2)
    (p : SimplicialSphere1) (t : unitInterval) (j : Fin 3) :
    |faceConeCoord F p t j| =
      (1 - (t : ℝ)) * |(octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)).1 j| +
      (t : ℝ) / 3 := by
  have hnn : 0 ≤ faceSign F j * faceConeCoord F p t j := by
    rw [faceSign_mul_faceConeCoord]
    have ht0 := t.2.1; have ht1 := t.2.2; have habs := abs_nonneg
      ((octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)).1 j)
    nlinarith
  rw [← faceSign_mul_eq_abs hnn, faceSign_mul_faceConeCoord]

private theorem l1Norm_faceConeCoord (F : SimplexFaces octahedronComplex 2)
    (p : SimplicialSphere1) (t : unitInterval) : l1Norm (faceConeCoord F p t) = 1 := by
  unfold l1Norm
  rw [abs_faceConeCoord, abs_faceConeCoord, abs_faceConeCoord]
  set q : Fin 3 → ℝ := (octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)).1
  have hq : |q 0| + |q 1| + |q 2| = 1 :=
    (octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)).2
  calc (1 - (t : ℝ)) * |q 0| + (t : ℝ) / 3 + ((1 - (t : ℝ)) * |q 1| + (t : ℝ) / 3) +
        ((1 - (t : ℝ)) * |q 2| + (t : ℝ) / 3)
      = (1 - (t : ℝ)) * (|q 0| + |q 1| + |q 2|) + (t : ℝ) := by ring
    _ = 1 := by rw [hq]; ring

private theorem minCoord_eq_zero_of_zero {x : Fin 3 → ℝ}
    (hz : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0) : minCoord x = 0 := by
  unfold minCoord
  have h0 : 0 ≤ |x 0| := abs_nonneg _
  have h1 : 0 ≤ |x 1| := abs_nonneg _
  have h2 : 0 ≤ |x 2| := abs_nonneg _
  rcases hz with h | h | h
  · rw [h, abs_zero, min_eq_left (le_min h1 h2)]
  · rw [h, abs_zero, min_eq_left h2, min_eq_right h0]
  · rw [h, abs_zero, min_eq_right h1, min_eq_right h0]

private theorem minCoord_faceConeCoord (F : SimplexFaces octahedronComplex 2)
    (p : SimplicialSphere1) (t : unitInterval) :
    minCoord (faceConeCoord F p t) = (t : ℝ) / 3 := by
  unfold minCoord
  rw [abs_faceConeCoord, abs_faceConeCoord, abs_faceConeCoord]
  have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  rw [min_add_add_right, min_add_add_right,
    ← mul_min_of_nonneg _ _ h1t, ← mul_min_of_nonneg _ _ h1t]
  have hmq : minCoord (octaRealization1ToL1 (faceBoundaryMap octahedronComplex F p)).1 = 0 :=
    minCoord_eq_zero_of_zero (octaRealization1ToL1_has_zero_coord _)
  unfold minCoord at hmq; rw [hmq, mul_zero, zero_add]

private noncomputable def octaRealization2ToL1 :
    C(Realization2 octahedronComplex, L1Sphere) :=
  let v : C(DiscreteTag (SimplexFaces octahedronComplex 2), L1Sphere) :=
    DiscreteTag.continuousMap fun F ↦ ⟨faceBaryCoord F, l1Norm_faceBaryCoord F⟩
  let H : (octaRealization1ToL1.comp (faceAttach1 octahedronComplex)).Homotopy
      (v.comp ContinuousMap.fst) :=
    { toFun := fun p ↦ ⟨faceConeCoord p.2.1.of p.2.2 p.1,
        l1Norm_faceConeCoord p.2.1.of p.2.2 p.1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
        have ht : Continuous (fun p : unitInterval ×
            (DiscreteTag (SimplexFaces octahedronComplex 2) × SimplicialSphere1) ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hq : Continuous (fun p : unitInterval ×
            (DiscreteTag (SimplexFaces octahedronComplex 2) × SimplicialSphere1) ↦
            (octaRealization1ToL1 (faceAttach1 octahedronComplex p.2)).1 j) :=
          (continuous_apply j).comp (continuous_subtype_val.comp
            (octaRealization1ToL1.continuous.comp
              ((faceAttach1 octahedronComplex).continuous.comp continuous_snd)))
        have hb : Continuous (fun p : unitInterval ×
            (DiscreteTag (SimplexFaces octahedronComplex 2) × SimplicialSphere1) ↦
            faceBaryCoord p.2.1.of j) :=
          (continuous_of_discreteTopology
            (f := fun F : DiscreteTag (SimplexFaces octahedronComplex 2) ↦
              faceBaryCoord F.of j)).comp (continuous_fst.comp continuous_snd)
        have heq : (fun p : unitInterval ×
            (DiscreteTag (SimplexFaces octahedronComplex 2) × SimplicialSphere1) ↦
            faceConeCoord p.2.1.of p.2.2 p.1 j) =
            fun p ↦ (1 - (p.1 : ℝ)) *
              (octaRealization1ToL1 (faceAttach1 octahedronComplex p.2)).1 j +
              (p.1 : ℝ) * faceBaryCoord p.2.1.of j :=
          funext fun ⟨_, ⟨_⟩, _⟩ ↦ by simp [faceConeCoord, faceAttach1_apply]
        rw [heq]; exact ((continuous_const.sub ht).mul hq).add (ht.mul hb)
      map_zero_left := fun ⟨⟨F⟩, p⟩ ↦ Subtype.ext (funext fun j ↦ by
        simp [faceConeCoord, faceAttach1_apply])
      map_one_left := fun ⟨⟨F⟩, p⟩ ↦ Subtype.ext (funext fun j ↦ by
        simp [v, faceConeCoord, DiscreteTag.continuousMap_apply]) }
  HomotopyPushout.desc octaRealization1ToL1 v H

private theorem octaRealization2ToL1_inl (w : Realization1 octahedronComplex) :
    octaRealization2ToL1 (HomotopyPushout.inl _ _ w) = octaRealization1ToL1 w := rfl

private theorem octaRealization2ToL1_inr (F : SimplexFaces octahedronComplex 2) :
    (octaRealization2ToL1 (HomotopyPushout.inr _ _ ⟨F⟩)).1 = faceBaryCoord F := by
  unfold octaRealization2ToL1; rw [HomotopyPushout.desc_inr, DiscreteTag.continuousMap_apply]

private theorem octaRealization2ToL1_mkCyl (t : unitInterval)
    (F : SimplexFaces octahedronComplex 2) (p : SimplicialSphere1) :
    (octaRealization2ToL1 (HomotopyPushout.mkCyl _ _ (t, (⟨F⟩, p)))).1 =
      faceConeCoord F p t := rfl

private theorem octaRealization2ToL1_injective : Function.Injective octaRealization2ToL1 := by
  intro z₁ z₂ h
  have hval : (octaRealization2ToL1 z₁).1 = (octaRealization2ToL1 z₂).1 := congrArg Subtype.val h
  rcases pushout_cases z₁ with ⟨w₁, rfl⟩ | ⟨⟨F₁⟩, rfl⟩ | ⟨t₁, ⟨⟨F₁⟩, p₁⟩, ht10, ht11, rfl⟩ <;>
  rcases pushout_cases z₂ with ⟨w₂, rfl⟩ | ⟨⟨F₂⟩, rfl⟩ | ⟨t₂, ⟨⟨F₂⟩, p₂⟩, ht20, ht21, rfl⟩
  · exact congrArg (HomotopyPushout.inl _ _) (octaRealization1ToL1_injective h)
  · have hm := congrArg minCoord hval
    rw [octaRealization2ToL1_inl, octaRealization2ToL1_inr,
      minCoord_eq_zero_of_zero (octaRealization1ToL1_has_zero_coord w₁),
      minCoord_faceBaryCoord] at hm; linarith
  · have hm := congrArg minCoord hval
    rw [octaRealization2ToL1_inl, octaRealization2ToL1_mkCyl,
      minCoord_eq_zero_of_zero (octaRealization1ToL1_has_zero_coord w₁),
      minCoord_faceConeCoord] at hm; linarith
  · have hm := congrArg minCoord hval
    rw [octaRealization2ToL1_inr, octaRealization2ToL1_inl, minCoord_faceBaryCoord,
      minCoord_eq_zero_of_zero (octaRealization1ToL1_has_zero_coord w₂)] at hm; linarith
  · rw [octaRealization2ToL1_inr, octaRealization2ToL1_inr] at hval
    have hF : F₁ = F₂ := faceSign_injective (funext fun j ↦ by
      have hj := congrFun hval j; unfold faceBaryCoord at hj; linarith)
    subst hF; rfl
  · have hm := congrArg minCoord hval
    rw [octaRealization2ToL1_inr, octaRealization2ToL1_mkCyl,
      minCoord_faceBaryCoord, minCoord_faceConeCoord] at hm; linarith
  · have hm := congrArg minCoord hval
    rw [octaRealization2ToL1_mkCyl, octaRealization2ToL1_inl, minCoord_faceConeCoord,
      minCoord_eq_zero_of_zero (octaRealization1ToL1_has_zero_coord w₂)] at hm; linarith
  · have hm := congrArg minCoord hval
    rw [octaRealization2ToL1_mkCyl, octaRealization2ToL1_inr,
      minCoord_faceConeCoord, minCoord_faceBaryCoord] at hm; linarith
  · rw [octaRealization2ToL1_mkCyl, octaRealization2ToL1_mkCyl] at hval
    have ht_eq : t₁ = t₂ := by
      have hm := congrArg minCoord hval
      rw [minCoord_faceConeCoord, minCoord_faceConeCoord] at hm; exact Subtype.ext (by linarith)
    subst ht_eq
    have hF_eq : F₁ = F₂ := faceSign_injective (funext fun j ↦ by
      have hp1 : 0 < faceSign F₁ j * faceConeCoord F₁ p₁ t₁ j := by
        rw [faceSign_mul_faceConeCoord]
        have := abs_nonneg ((octaRealization1ToL1 (faceBoundaryMap octahedronComplex F₁ p₁)).1 j)
        nlinarith
      have hp2 : 0 < faceSign F₂ j * faceConeCoord F₁ p₁ t₁ j := by
        rw [hval, faceSign_mul_faceConeCoord]
        have := abs_nonneg ((octaRealization1ToL1 (faceBoundaryMap octahedronComplex F₂ p₂)).1 j)
        nlinarith
      exact faceSign_eq_of_pos_mul hp1 hp2)
    subst hF_eq
    have hp_eq : p₁ = p₂ := by
      apply octaRealization1ToL1_comp_faceBoundaryMap_injective F₁
      apply Subtype.ext; funext j
      have hj := congrFun hval j; unfold faceConeCoord at hj
      exact mul_left_cancel₀ (by linarith : (1 - (t₁ : ℝ)) ≠ 0) (by linarith)
    subst hp_eq; rfl

private theorem octaRealization2ToL1_surjective : Function.Surjective octaRealization2ToL1 := by
  intro x
  let m := minCoord x.1
  have hm0 : 0 ≤ m := le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
  have hm_le : ∀ j : Fin 3, m ≤ |x.1 j| := fun j ↦ by
    rcases fin3_cases j with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have h1 : |x.1 0| + |x.1 1| + |x.1 2| = 1 := x.2
  have hm3 : 3 * m ≤ 1 := by linarith [hm_le 0, hm_le 1, hm_le 2]
  by_cases hmz : m = 0
  · have hz : x.1 0 = 0 ∨ x.1 1 = 0 ∨ x.1 2 = 0 := by
      have hmin : min |x.1 0| (min |x.1 1| |x.1 2|) = 0 := hmz
      rcases min_choice |x.1 0| (min |x.1 1| |x.1 2|) with h0 | h12
      · rw [h0] at hmin; exact Or.inl (abs_eq_zero.mp hmin)
      · rw [h12] at hmin
        rcases min_choice |x.1 1| |x.1 2| with h1' | h2'
        · rw [h1'] at hmin; exact Or.inr (Or.inl (abs_eq_zero.mp hmin))
        · rw [h2'] at hmin; exact Or.inr (Or.inr (abs_eq_zero.mp hmin))
    obtain ⟨w, hw⟩ := octaRealization1ToL1_surj_on_skeleton hz
    exact ⟨HomotopyPushout.inl _ _ w, hw⟩
  · have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hmz)
    obtain ⟨F, hF⟩ := exists_face2_matching_signs x.1
    by_cases hm1 : 3 * m = 1
    · refine ⟨HomotopyPushout.inr _ _ ⟨F⟩, Subtype.ext (funext fun j ↦ ?_)⟩
      rw [octaRealization2ToL1_inr, faceBaryCoord]
      have habs : |x.1 j| = 1 / 3 := by
        rcases fin3_cases j with rfl | rfl | rfl <;> linarith [hm_le 0, hm_le 1, hm_le 2]
      have hs := faceSign_mul_eq_abs (hF j)
      calc (1 / 3 : ℝ) * faceSign F j = (faceSign F j * x.1 j) * faceSign F j := by rw [← habs, hs]
        _ = (faceSign F j * faceSign F j) * x.1 j := by ring
        _ = x.1 j := by rw [faceSign_sq, one_mul]
    · have hm_lt : 3 * m < 1 := lt_of_le_of_ne hm3 hm1
      let t : unitInterval := ⟨3 * m, by constructor <;> linarith⟩
      let q : Fin 3 → ℝ := fun j ↦ (x.1 j - m * faceSign F j) / (1 - 3 * m)
      have hq_mul : ∀ j : Fin 3, faceSign F j * q j = (|x.1 j| - m) / (1 - 3 * m) := fun j ↦ by
        have hs := faceSign_mul_eq_abs (hF j)
        calc faceSign F j * ((x.1 j - m * faceSign F j) / (1 - 3 * m))
            = (faceSign F j * x.1 j - m * (faceSign F j * faceSign F j)) / (1 - 3 * m) := by ring
          _ = (|x.1 j| - m) / (1 - 3 * m) := by rw [hs, faceSign_sq, mul_one]
      have hq_oct : ∀ j : Fin 3, 0 ≤ faceSign F j * q j := fun j ↦ by
        rw [hq_mul j]; exact div_nonneg (sub_nonneg.mpr (hm_le j)) (by linarith)
      have hq_abs : ∀ j : Fin 3, |q j| = (|x.1 j| - m) / (1 - 3 * m) := fun j ↦ by
        rw [← faceSign_mul_eq_abs (hq_oct j), hq_mul j]
      have hq_l1 : l1Norm q = 1 := by
        unfold l1Norm; rw [hq_abs 0, hq_abs 1, hq_abs 2]
        calc (|x.1 0| - m) / (1 - 3 * m) + (|x.1 1| - m) / (1 - 3 * m) +
              (|x.1 2| - m) / (1 - 3 * m)
            = ((|x.1 0| + |x.1 1| + |x.1 2|) - 3 * m) / (1 - 3 * m) := by ring
          _ = (1 - 3 * m) / (1 - 3 * m) := by rw [h1]
          _ = 1 := div_self (by linarith)
      have hq_zero : q 0 = 0 ∨ q 1 = 0 ∨ q 2 = 0 := by
        have hmin : min |x.1 0| (min |x.1 1| |x.1 2|) = m := rfl
        have hof : ∀ j : Fin 3, |x.1 j| = m → q j = 0 := fun j hj ↦
          abs_eq_zero.mp (by rw [hq_abs j, hj, sub_self, zero_div])
        rcases min_choice |x.1 0| (min |x.1 1| |x.1 2|) with h0 | h12
        · exact Or.inl (hof 0 (h0.symm.trans hmin))
        · rcases min_choice |x.1 1| |x.1 2| with h1' | h2'
          · exact Or.inr (Or.inl (hof 1 (h1'.symm.trans (h12.symm.trans hmin))))
          · exact Or.inr (Or.inr (hof 2 (h2'.symm.trans (h12.symm.trans hmin))))
      obtain ⟨p, hp⟩ := faceBoundaryMap_surj_on_octant_boundary F
        (x := ⟨q, hq_l1⟩) hq_oct hq_zero
      refine ⟨HomotopyPushout.mkCyl _ _ (t, (⟨F⟩, p)), Subtype.ext (funext fun j ↦ ?_)⟩
      rw [octaRealization2ToL1_mkCyl, faceConeCoord, hp]
      change (1 - 3 * m) * ((x.1 j - m * faceSign F j) / (1 - 3 * m)) +
        (3 * m) * ((1 / 3 : ℝ) * faceSign F j) = x.1 j
      have hne : (1 - 3 * m) ≠ 0 := by linarith
      field_simp [hne]; ring

private theorem octaRealization2ToL1_bijective : Function.Bijective octaRealization2ToL1 :=
  ⟨octaRealization2ToL1_injective, octaRealization2ToL1_surjective⟩

/-! ### Main Results: Homeomorphism and Homotopy Equivalence to `S²` -/

/-- The 2-dimensional higher inductive realization of the combinatorial octahedron is homeomorphic
to the unit 2-sphere `S²` in `ℝ³`. -/
noncomputable def octahedronRealizationHomeomorphSphere :
    Realization2 octahedronComplex ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  have : CompactSpace (Realization2 octahedronComplex) :=
    realization2_compactSpace octahedronComplex
  (octaRealization2ToL1.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective octaRealization2ToL1 octaRealization2ToL1_bijective)).trans
    l1SphereHomeomorphSphere

/-- The 2-dimensional higher inductive realization of the combinatorial octahedron is homotopy
equivalent to the unit 2-sphere `S²` in `ℝ³`. -/
noncomputable def octahedronRealizationHomotopyEquivSphere :
    ContinuousMap.HomotopyEquiv (Realization2 octahedronComplex)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  octahedronRealizationHomeomorphSphere.toHomotopyEquiv

end

end Papers.arxiv_2504_20363
