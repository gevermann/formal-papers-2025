module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wagner da Rocha, Carlile Lavor, Leo
   Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin, "An Angle-Based
   Algorithmic Framework for the Interval Discretizable Distance Geometry Problem",
   arXiv:2508.09143 (v3), https://arxiv.org/abs/2508.09143. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2508_09143.AngularIntervals

/-!
# Torsion Frame Transformations, Multi-Shell Intersections, and Torsion Sign

Algebraic properties of wrapped angular addition `angleWrapAdd` (`⊕`) and comparison with the
floor-modulo formula `floorWrapAdd`, frame-rotation identities between distinct reference planes
sharing the axis `(xv, xw)`, interval-shift dichotomy for `angleShiftSet`, exact characterization
of the intersection of two spheres with arbitrarily many spherical shells via
`multiShellAngularSet`, and scalar-triple-product sign determination for `torsionAngle` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_09143.angleWrapAdd_zero_left`,
  `Papers.arxiv_2508_09143.angleWrapAdd_zero_right`,
  `Papers.arxiv_2508_09143.angleWrapAdd_comm`, `Papers.arxiv_2508_09143.angleWrapAdd_assoc`,
  `Papers.arxiv_2508_09143.exists_int_angleWrapAdd`, `Papers.arxiv_2508_09143.floorWrapAdd`,
  `Papers.arxiv_2508_09143.floorWrapAdd_eq_angleWrapAdd_of_not_int`,
  `Papers.arxiv_2508_09143.floorWrapAdd_half_pi_not_mem_Ioc`: wrapped angular addition API and
  floor-modulo boundary comparison.
* `Papers.arxiv_2508_09143.circleAxisB_change_frame`,
  `Papers.arxiv_2508_09143.circleAxisC_change_frame`,
  `Papers.arxiv_2508_09143.torsionCirclePoint_change_frame`,
  `Papers.arxiv_2508_09143.torsionCirclePoint_image_change_frame`: reference-plane rotations.
* `Papers.arxiv_2508_09143.angleShiftSet_Icc_of_le`,
  `Papers.arxiv_2508_09143.angleShiftSet_Icc_of_lt`,
  `Papers.arxiv_2508_09143.corollary1_unrepaired_wrap_counterexample`: shifted-interval dichotomy
  and wrap-around sharpness witness.
* `Papers.arxiv_2508_09143.multiShellAngularSet`,
  `Papers.arxiv_2508_09143.sphere_inter_multiShell_eq`: multi-shell intersection theorem.
* `Papers.arxiv_2508_09143.sign_sin_torsionAngle`,
  `Papers.arxiv_2508_09143.sign_torsionAngle_of_ne_pi`,
  `Papers.arxiv_2508_09143.sign_torsionAngle_of_not_coplanar`,
  `Papers.arxiv_2508_09143.lemma4_coplanar_trans_counterexample`: torsion-angle orientation sign
  characterizations and coplanar `π` boundary witness.

## Source correspondence

* `arXiv:2508.09143v3`, `2026_jogo.tex`:
  * Section 3 wrapped angular addition `⊕` modulo `2π` in `(-π, π]`: `angleWrapAdd_*`,
    `floorWrapAdd*`.
  * Proposition 6 (Section 3): `circleAxisB_change_frame`, `circleAxisC_change_frame`,
    `torsionCirclePoint_change_frame`.
  * Corollary 7 (Section 3): `torsionCirclePoint_image_change_frame`, `angleShiftSet_Icc_of_le`,
    `angleShiftSet_Icc_of_lt`, `corollary1_unrepaired_wrap_counterexample`.
  * Proposition 8 (Section 3): `multiShellAngularSet`, `sphere_inter_multiShell_eq`.
  * Lemma 9 (Section 3): `sign_sin_torsionAngle`, `sign_torsionAngle_of_ne_pi`,
    `sign_torsionAngle_of_not_coplanar`, `lemma4_coplanar_trans_counterexample`.
-/

public section

namespace Papers.arxiv_2508_09143

open scoped RealInnerProductSpace Matrix

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### Wrapped Angular Addition and Floor-Modulo Comparison -/

/-- Left identity `angleWrapAdd 0 b = b` for `b ∈ (-π, π]`. -/
theorem angleWrapAdd_zero_left {b : ℝ} (hb : b ∈ Set.Ioc (-Real.pi) Real.pi) :
    angleWrapAdd 0 b = b := by
  rw [angleWrapAdd_def, zero_add, Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hb]

/-- Right identity `angleWrapAdd a 0 = a` for `a ∈ (-π, π]`. -/
theorem angleWrapAdd_zero_right {a : ℝ} (ha : a ∈ Set.Ioc (-Real.pi) Real.pi) :
    angleWrapAdd a 0 = a := by
  rw [angleWrapAdd_def, add_zero, Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ha]

/-- Commutativity of wrapped angular addition `angleWrapAdd`. -/
theorem angleWrapAdd_comm (a b : ℝ) : angleWrapAdd a b = angleWrapAdd b a := by
  rw [angleWrapAdd_def, angleWrapAdd_def, add_comm]

/-- Associativity of wrapped angular addition `angleWrapAdd`. -/
theorem angleWrapAdd_assoc (a b c : ℝ) :
    angleWrapAdd (angleWrapAdd a b) c = angleWrapAdd a (angleWrapAdd b c) := by
  simp only [angleWrapAdd_def]; congr 1; simp [Real.Angle.coe_add, add_assoc]

/-- Every wrapped sum `angleWrapAdd θ₁ θ₂` differs from `θ₁ + θ₂` by an integer multiple of `2π`. -/
theorem exists_int_angleWrapAdd (θ₁ θ₂ : ℝ) :
    ∃ k : ℤ, angleWrapAdd θ₁ θ₂ = θ₁ + θ₂ + 2 * Real.pi * k := by
  have hcoe : ((angleWrapAdd θ₁ θ₂ : ℝ) : Real.Angle) = ((θ₁ + θ₂ : ℝ) : Real.Angle) := by
    rw [angleWrapAdd_def, Real.Angle.coe_toReal]
  rcases Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe with ⟨k, hk⟩
  exact ⟨k, by linarith⟩

/-- Literal floor-modulo angular wrapping expression
`(a + b + π - 2π ⌊(a + b + π) / (2π)⌋) - π`. -/
noncomputable def floorWrapAdd (a b : ℝ) : ℝ :=
  (a + b + Real.pi - 2 * Real.pi * ⌊(a + b + Real.pi) / (2 * Real.pi)⌋) - Real.pi

theorem floorWrapAdd_def (a b : ℝ) :
    floorWrapAdd a b =
      (a + b + Real.pi - 2 * Real.pi * ⌊(a + b + Real.pi) / (2 * Real.pi)⌋) - Real.pi := by rfl

/-- `floorWrapAdd a b` agrees with `angleWrapAdd a b` whenever `(a + b + π) / (2π)` is not an
integer. -/
theorem floorWrapAdd_eq_angleWrapAdd_of_not_int {a b : ℝ}
    (hne : ∀ k : ℤ, (a + b + Real.pi) / (2 * Real.pi) ≠ k) :
    floorWrapAdd a b = angleWrapAdd a b := by
  set q := (a + b + Real.pi) / (2 * Real.pi)
  set m := ⌊q⌋
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlo : (m : ℝ) * (2 * Real.pi) < a + b + Real.pi :=
    (lt_div_iff₀ h2pi).mp (lt_of_le_of_ne (Int.floor_le q) (hne m).symm)
  have hhi : a + b + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one q)
  have hmem : floorWrapAdd a b ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [floorWrapAdd_def]; exact ⟨by linarith, by linarith⟩
  have hcoe : ((floorWrapAdd a b : ℝ) : Real.Angle) = ((a + b : ℝ) : Real.Angle) :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨-m, by rw [floorWrapAdd_def]; push_cast; ring⟩
  rw [angleWrapAdd_def, ← hcoe, Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hmem]

/-- Boundary counterexample: `π / 2 ∈ (-π, π]`, yet `floorWrapAdd (π / 2) (π / 2) = -π ∉ (-π, π]`
whereas `angleWrapAdd (π / 2) (π / 2) = π ∈ (-π, π]`. -/
theorem floorWrapAdd_half_pi_not_mem_Ioc :
    Real.pi / 2 ∈ Set.Ioc (-Real.pi) Real.pi ∧
      floorWrapAdd (Real.pi / 2) (Real.pi / 2) = -Real.pi ∧
      floorWrapAdd (Real.pi / 2) (Real.pi / 2) ∉ Set.Ioc (-Real.pi) Real.pi ∧
      angleWrapAdd (Real.pi / 2) (Real.pi / 2) = Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : (Real.pi / 2 + Real.pi / 2 + Real.pi) / (2 * Real.pi) = 1 := by
    field_simp [hpi.ne']; ring
  have hval : floorWrapAdd (Real.pi / 2) (Real.pi / 2) = -Real.pi := by
    rw [floorWrapAdd_def, hdiv, Int.floor_one, Int.cast_one]; ring
  refine ⟨⟨by linarith, by linarith⟩, hval, ?_, ?_⟩
  · rw [hval, Set.mem_Ioc]; intro h; exact lt_irrefl _ h.1
  · rw [angleWrapAdd_def, add_halves, Real.Angle.toReal_pi]

/-! ### Reference-Plane Frame Rotation -/

section ChangeFrame

variable {xu₀ xu₁ xv xw : EuclideanSpace ℝ (Fin 3)}

private lemma inner_frameInPlaneY_change_frame
    (hnc₀ : ¬ Collinear ℝ ({xu₀, xv, xw} : Set Vec3))
    (hnc₁ : ¬ Collinear ℝ ({xu₁, xv, xw} : Set Vec3)) :
    ⟪frameInPlaneY xu₀ xv xw, frameInPlaneY xu₁ xv xw⟫ =
      Real.cos (torsionAngle xu₀ xv xw xu₁) ∧
    ⟪frameNormalZ xu₀ xv xw, frameInPlaneY xu₁ xv xw⟫ =
      Real.sin (torsionAngle xu₀ xv xw xu₁) := by
  set ρ₁ := radialDist ‖xw - xv‖ ‖xu₁ - xv‖ ‖xu₁ - xw‖
  have hρ₁ : 0 < ρ₁ := radialDist_ref_pos hnc₁
  have hsub := sub_eq_axialProj_add_radialDist hnc₁
  have hy : ⟪xu₁ - xv, frameInPlaneY xu₀ xv xw⟫ =
      ρ₁ * ⟪frameInPlaneY xu₀ xv xw, frameInPlaneY xu₁ xv xw⟫ := by
    rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, inner_frameAxisE_frameInPlaneY,
      real_inner_comm (frameInPlaneY xu₀ xv xw) (frameInPlaneY xu₁ xv xw)]; ring
  have hz : ⟪xu₁ - xv, frameNormalZ xu₀ xv xw⟫ =
      ρ₁ * ⟪frameNormalZ xu₀ xv xw, frameInPlaneY xu₁ xv xw⟫ := by
    rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, inner_frameAxisE_frameNormalZ,
      real_inner_comm (frameNormalZ xu₀ xv xw) (frameInPlaneY xu₁ xv xw)]; ring
  exact ⟨by rw [cos_torsionAngle_eq_inner hnc₀ hρ₁, hy, mul_div_cancel_left₀ _ hρ₁.ne'],
    by rw [sin_torsionAngle_eq_inner hnc₀ hρ₁, hz, mul_div_cancel_left₀ _ hρ₁.ne']⟩

private lemma inner_circleAxis_change_frame
    (hnc₀ : ¬ Collinear ℝ ({xu₀, xv, xw} : Set Vec3))
    (hnc₁ : ¬ Collinear ℝ ({xu₁, xv, xw} : Set Vec3)) (dzv dzw : ℝ) :
    let φ := torsionAngle xu₀ xv xw xu₁
    let ρ := radialDist ‖xw - xv‖ dzv dzw
    ⟪circleAxisB xu₀ xv xw dzv dzw, circleAxisB xu₁ xv xw dzv dzw⟫ = ρ ^ 2 * Real.cos φ ∧
      ⟪circleAxisC xu₀ xv xw dzv dzw, circleAxisC xu₁ xv xw dzv dzw⟫ = ρ ^ 2 * Real.cos φ ∧
      ⟪circleAxisC xu₀ xv xw dzv dzw, circleAxisB xu₁ xv xw dzv dzw⟫ = ρ ^ 2 * Real.sin φ ∧
      ⟪circleAxisC xu₁ xv xw dzv dzw, circleAxisB xu₀ xv xw dzv dzw⟫ = -(ρ ^ 2 * Real.sin φ) := by
  rcases inner_frameInPlaneY_change_frame hnc₀ hnc₁ with ⟨hyy, hzy⟩
  have hb₀b₁ : ⟪circleAxisB xu₀ xv xw dzv dzw, circleAxisB xu₁ xv xw dzv dzw⟫ =
      radialDist ‖xw - xv‖ dzv dzw ^ 2 * Real.cos (torsionAngle xu₀ xv xw xu₁) := by
    rw [circleAxisB_def, circleAxisB_def, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hyy]; ring
  have heB : ∀ xu, ⟪frameAxisE xv xw, circleAxisB xu xv xw dzv dzw⟫ = 0 := fun xu ↦ by
    rw [circleAxisB_def, inner_smul_right, inner_frameAxisE_frameInPlaneY, mul_zero]
  have hc₀c₁ : ⟪circleAxisC xu₀ xv xw dzv dzw, circleAxisC xu₁ xv xw dzv dzw⟫ =
      radialDist ‖xw - xv‖ dzv dzw ^ 2 * Real.cos (torsionAngle xu₀ xv xw xu₁) := by
    rw [circleAxisC_eq_eucCross_circleAxisB hnc₀, circleAxisC_eq_eucCross_circleAxisB hnc₁,
      inner_eucCross_eucCross, real_inner_self_eq_norm_sq, norm_frameAxisE hnc₀, heB,
      real_inner_comm (frameAxisE xv xw) (circleAxisB xu₀ xv xw dzv dzw), heB, hb₀b₁]; ring
  have hc₀b₁ : ⟪circleAxisC xu₀ xv xw dzv dzw, circleAxisB xu₁ xv xw dzv dzw⟫ =
      radialDist ‖xw - xv‖ dzv dzw ^ 2 * Real.sin (torsionAngle xu₀ xv xw xu₁) := by
    rw [circleAxisC_def, circleAxisB_def, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hzy]; ring
  have hc₁b₀ : ⟪circleAxisC xu₁ xv xw dzv dzw, circleAxisB xu₀ xv xw dzv dzw⟫ =
      -(radialDist ‖xw - xv‖ dzv dzw ^ 2 * Real.sin (torsionAngle xu₀ xv xw xu₁)) := by
    rw [circleAxisC_eq_eucCross_circleAxisB hnc₁, real_inner_comm, inner_eucCross_perm,
      eucCross_anticomm, inner_neg_right, ← circleAxisC_eq_eucCross_circleAxisB hnc₀,
      real_inner_comm, hc₀b₁]
  exact ⟨hb₀b₁, hc₀c₁, hc₀b₁, hc₁b₀⟩

private lemma orth_rot_norm {u v : Vec3} {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ‖u‖ = ρ) (hv : ‖v‖ = ρ)
    (huv : ⟪u, v⟫ = 0) (φ : ℝ) : ‖Real.cos φ • u + Real.sin φ • v‖ = ρ := by
  have hsq : ‖Real.cos φ • u + Real.sin φ • v‖ ^ 2 = ρ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, huv]
    calc _ = ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (Real.cos φ • u + Real.sin φ • v)]

/-- Rotation of the in-plane circle axis `circleAxisB` between non-collinear reference planes
`{xu₀, xv, xw}` and `{xu₁, xv, xw}`. -/
theorem circleAxisB_change_frame
    (hnc₀ : ¬ Collinear ℝ ({xu₀, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hnc₁ : ¬ Collinear ℝ ({xu₁, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) (dzv dzw : ℝ) :
    circleAxisB xu₁ xv xw dzv dzw =
      Real.cos (torsionAngle xu₀ xv xw xu₁) • circleAxisB xu₀ xv xw dzv dzw +
        Real.sin (torsionAngle xu₀ xv xw xu₁) • circleAxisC xu₀ xv xw dzv dzw := by
  have hb₀c₀ : ⟪circleAxisB xu₀ xv xw dzv dzw, circleAxisC xu₀ xv xw dzv dzw⟫ = 0 := by
    rw [circleAxisB_def, circleAxisC_def, inner_smul_left, inner_smul_right,
      inner_frameInPlaneY_frameNormalZ, mul_zero, mul_zero]
  rcases inner_circleAxis_change_frame hnc₀ hnc₁ dzv dzw with ⟨hb₀b₁, _, hc₀b₁, _⟩
  apply eq_of_norm_eq_of_inner_eq_self
  · rw [norm_circleAxisB hnc₁, orth_rot_norm (radialDist_nonneg _ _ _)
      (norm_circleAxisB hnc₀ dzv dzw) (norm_circleAxisC hnc₀ dzv dzw) hb₀c₀]
  · rw [inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm (circleAxisB xu₀ xv xw dzv dzw), hb₀b₁,
      real_inner_comm (circleAxisC xu₀ xv xw dzv dzw), hc₀b₁,
      real_inner_self_eq_norm_sq, norm_circleAxisB hnc₁]
    calc _ = radialDist ‖xw - xv‖ dzv dzw ^ 2 *
          (Real.cos (torsionAngle xu₀ xv xw xu₁) ^ 2 +
            Real.sin (torsionAngle xu₀ xv xw xu₁) ^ 2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Rotation of the normal circle axis `circleAxisC` between non-collinear reference planes
`{xu₀, xv, xw}` and `{xu₁, xv, xw}`. -/
theorem circleAxisC_change_frame
    (hnc₀ : ¬ Collinear ℝ ({xu₀, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hnc₁ : ¬ Collinear ℝ ({xu₁, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) (dzv dzw : ℝ) :
    circleAxisC xu₁ xv xw dzv dzw =
      Real.cos (torsionAngle xu₀ xv xw xu₁) • circleAxisC xu₀ xv xw dzv dzw -
        Real.sin (torsionAngle xu₀ xv xw xu₁) • circleAxisB xu₀ xv xw dzv dzw := by
  have hc₀nb₀ : ⟪circleAxisC xu₀ xv xw dzv dzw, -circleAxisB xu₀ xv xw dzv dzw⟫ = 0 := by
    rw [inner_neg_right, circleAxisC_def, circleAxisB_def, inner_smul_left, inner_smul_right,
      inner_frameNormalZ_frameInPlaneY, mul_zero, mul_zero, neg_zero]
  rcases inner_circleAxis_change_frame hnc₀ hnc₁ dzv dzw with ⟨_, hc₀c₁, _, hc₁b₀⟩
  apply eq_of_norm_eq_of_inner_eq_self
  · rw [norm_circleAxisC hnc₁,
      sub_eq_add_neg (Real.cos (torsionAngle xu₀ xv xw xu₁) • _), ← smul_neg,
      orth_rot_norm (radialDist_nonneg _ _ _) (norm_circleAxisC hnc₀ dzv dzw)
        (by rw [norm_neg, norm_circleAxisB hnc₀]) hc₀nb₀]
  · rw [inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_comm (circleAxisC xu₀ xv xw dzv dzw), hc₀c₁, hc₁b₀,
      real_inner_self_eq_norm_sq, norm_circleAxisC hnc₁]
    calc _ = radialDist ‖xw - xv‖ dzv dzw ^ 2 *
          (Real.cos (torsionAngle xu₀ xv xw xu₁) ^ 2 +
            Real.sin (torsionAngle xu₀ xv xw xu₁) ^ 2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Change-of-reference-plane formula
`torsionCirclePoint xu₁ xv xw dzv dzw τ = torsionCirclePoint xu₀ xv xw dzv dzw (φ₀₁ ⊕ τ)`
for non-collinear `{xu₀, xv, xw}` and `{xu₁, xv, xw}`. -/
theorem torsionCirclePoint_change_frame
    (hnc₀ : ¬ Collinear ℝ ({xu₀, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hnc₁ : ¬ Collinear ℝ ({xu₁, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) (dzv dzw τ : ℝ) :
    torsionCirclePoint xu₁ xv xw dzv dzw τ =
      torsionCirclePoint xu₀ xv xw dzv dzw (angleWrapAdd (torsionAngle xu₀ xv xw xu₁) τ) := by
  rw [torsionCirclePoint_def, torsionCirclePoint_def, cos_angleWrapAdd, sin_angleWrapAdd,
    Real.cos_add, Real.sin_add, circleAxisB_change_frame hnc₀ hnc₁,
    circleAxisC_change_frame hnc₀ hnc₁]
  module

/-- Set-image change-of-reference-plane identity for any angular set `T : Set ℝ`. -/
theorem torsionCirclePoint_image_change_frame
    (hnc₀ : ¬ Collinear ℝ ({xu₀, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hnc₁ : ¬ Collinear ℝ ({xu₁, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (dzv dzw : ℝ) (T : Set ℝ) :
    torsionCirclePoint xu₁ xv xw dzv dzw '' T =
      torsionCirclePoint xu₀ xv xw dzv dzw '' angleShiftSet (torsionAngle xu₀ xv xw xu₁) T := by
  rw [angleShiftSet_def, ← Set.image_comp]
  congr 1; funext τ; exact torsionCirclePoint_change_frame hnc₀ hnc₁ dzv dzw τ

end ChangeFrame

/-! ### Interval Dichotomy for `angleShiftSet` and Wrap-Around Counterexample -/

private lemma angleWrapAdd_eq_toReal_add (φ τ : ℝ) :
    angleWrapAdd φ τ = (((φ : Real.Angle).toReal + τ : ℝ) : Real.Angle).toReal := by
  rw [angleWrapAdd_def]; congr 1; simp [Real.Angle.coe_add]

private lemma angleWrapAdd_sub_two_pi_mul {φ ω : ℝ} (hω : ω ∈ Set.Ioc (-Real.pi) Real.pi)
    (k : ℤ) : angleWrapAdd φ (ω - (φ : Real.Angle).toReal + 2 * Real.pi * k) = ω := by
  rw [angleWrapAdd_eq_toReal_add]
  have hcoe : (((φ : Real.Angle).toReal + (ω - (φ : Real.Angle).toReal + 2 * Real.pi * k) : ℝ) :
      Real.Angle) = (ω : Real.Angle) :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨k, by ring⟩
  rw [hcoe, Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hω]

private lemma angleWrapAdd_piecewise {φ τ : ℝ} (hτ : τ ∈ Set.Ioc (-Real.pi) Real.pi) :
    let φ₀ := (φ : Real.Angle).toReal
    (φ₀ + τ ≤ -Real.pi ∧ angleWrapAdd φ τ = φ₀ + τ + 2 * Real.pi) ∨
      (-Real.pi < φ₀ + τ ∧ φ₀ + τ ≤ Real.pi ∧ angleWrapAdd φ τ = φ₀ + τ) ∨
      (Real.pi < φ₀ + τ ∧ angleWrapAdd φ τ = φ₀ + τ - 2 * Real.pi) := by
  set φ₀ := (φ : Real.Angle).toReal
  have hφ₀ := Real.Angle.toReal_mem_Ioc (φ : Real.Angle)
  rcases le_or_gt (φ₀ + τ) (-Real.pi) with h1 | h1
  · exact Or.inl ⟨h1, by
      rw [angleWrapAdd_eq_toReal_add]
      exact Real.Angle.toReal_coe_eq_self_add_two_pi_iff.mpr
        ⟨by linarith [Real.pi_pos, hφ₀.1, hτ.1], h1⟩⟩
  · rcases le_or_gt (φ₀ + τ) Real.pi with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2, by
        rw [angleWrapAdd_eq_toReal_add]; exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨h1, h2⟩⟩)
    · exact Or.inr (Or.inr ⟨h2, by
        rw [angleWrapAdd_eq_toReal_add]
        exact Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr
          ⟨h2, by linarith [Real.pi_pos, hφ₀.2, hτ.2]⟩⟩)

/-- Non-wrapping interval shift: when `tauLo ≤ tauHi`, `[tauLo, tauHi] ⊆ (-π, π]`, and
`angleWrapAdd φ tauLo ≤ angleWrapAdd φ tauHi`, `angleShiftSet φ [tauLo, tauHi]` is the single
closed interval `[angleWrapAdd φ tauLo, angleWrapAdd φ tauHi]`. -/
theorem angleShiftSet_Icc_of_le {φ tauLo tauHi : ℝ} (hLoHi : tauLo ≤ tauHi)
    (hSub : Set.Icc tauLo tauHi ⊆ Set.Ioc (-Real.pi) Real.pi)
    (hNoWrap : angleWrapAdd φ tauLo ≤ angleWrapAdd φ tauHi) :
    angleShiftSet φ (Set.Icc tauLo tauHi) =
      Set.Icc (angleWrapAdd φ tauLo) (angleWrapAdd φ tauHi) := by
  set φ₀ := (φ : Real.Angle).toReal
  have hLoIoc := hSub ⟨le_rfl, hLoHi⟩
  have hHiIoc := hSub ⟨hLoHi, le_rfl⟩
  have hwidth : tauHi - tauLo < 2 * Real.pi := by linarith [hLoIoc.1, hHiIoc.2]
  have hcases : (φ₀ + tauHi ≤ -Real.pi) ∨ (-Real.pi < φ₀ + tauLo ∧ φ₀ + tauHi ≤ Real.pi) ∨
      (Real.pi < φ₀ + tauLo) := by
    rcases angleWrapAdd_piecewise (φ := φ) hLoIoc with
      ⟨hL1, hLeq⟩ | ⟨hL1, hL2, hLeq⟩ | ⟨hL1, hLeq⟩ <;>
      rcases angleWrapAdd_piecewise (φ := φ) hHiIoc with
        ⟨hH1, hHeq⟩ | ⟨hH1, hH2, hHeq⟩ | ⟨hH1, hHeq⟩
    · exact Or.inl hH1
    all_goals first | exact Or.inr (Or.inl ⟨hL1, hH2⟩) | exact Or.inr (Or.inr hL1) | linarith
  have hlin : ∃ k : ℤ, ∀ τ ∈ Set.Icc tauLo tauHi,
      angleWrapAdd φ τ = φ₀ + τ + 2 * Real.pi * k := by
    rcases hcases with hA | ⟨hB1, hB2⟩ | hC
    · refine ⟨1, fun τ hτ ↦ ?_⟩
      rcases angleWrapAdd_piecewise (φ := φ) (hSub hτ) with ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;>
        first | simpa using h | linarith [hτ.2, Real.pi_pos]
    · refine ⟨0, fun τ hτ ↦ ?_⟩
      rcases angleWrapAdd_piecewise (φ := φ) (hSub hτ) with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;>
        first | simpa using h | linarith [hτ.1, hτ.2]
    · refine ⟨-1, fun τ hτ ↦ ?_⟩
      rcases angleWrapAdd_piecewise (φ := φ) (hSub hτ) with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;>
        first | (push_cast; linarith) | linarith [hτ.1, Real.pi_pos]
  rcases hlin with ⟨k, hk⟩
  ext ω; simp only [mem_angleShiftSet_iff, Set.mem_Icc]
  rw [hk tauLo ⟨le_rfl, hLoHi⟩, hk tauHi ⟨hLoHi, le_rfl⟩]
  refine ⟨fun ⟨τ, hτ, hEq⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [← hEq, hk τ hτ]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · refine ⟨ω - φ₀ - 2 * Real.pi * k, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hk (ω - φ₀ - 2 * Real.pi * k) ⟨by linarith, by linarith⟩]; ring

/-- Wrapping interval shift: when `tauLo ≤ tauHi`, `[tauLo, tauHi] ⊆ (-π, π]`, and
`angleWrapAdd φ tauHi < angleWrapAdd φ tauLo`, `angleShiftSet φ [tauLo, tauHi]` splits across the
branch cut as `(-π, angleWrapAdd φ tauHi] ∪ [angleWrapAdd φ tauLo, π]`. -/
theorem angleShiftSet_Icc_of_lt {φ tauLo tauHi : ℝ} (hLoHi : tauLo ≤ tauHi)
    (hSub : Set.Icc tauLo tauHi ⊆ Set.Ioc (-Real.pi) Real.pi)
    (hWrap : angleWrapAdd φ tauHi < angleWrapAdd φ tauLo) :
    angleShiftSet φ (Set.Icc tauLo tauHi) =
      Set.Ioc (-Real.pi) (angleWrapAdd φ tauHi) ∪ Set.Icc (angleWrapAdd φ tauLo) Real.pi := by
  set φ₀ := (φ : Real.Angle).toReal
  have hLoIoc := hSub ⟨le_rfl, hLoHi⟩
  have hHiIoc := hSub ⟨hLoHi, le_rfl⟩
  have hwidth : tauHi - tauLo < 2 * Real.pi := by linarith [hLoIoc.1, hHiIoc.2]
  have hcases :
      (φ₀ + tauLo ≤ -Real.pi ∧ -Real.pi < φ₀ + tauHi ∧ φ₀ + tauHi ≤ Real.pi ∧
        angleWrapAdd φ tauLo = φ₀ + tauLo + 2 * Real.pi ∧ angleWrapAdd φ tauHi = φ₀ + tauHi) ∨
      (-Real.pi < φ₀ + tauLo ∧ φ₀ + tauLo ≤ Real.pi ∧ Real.pi < φ₀ + tauHi ∧
        angleWrapAdd φ tauLo = φ₀ + tauLo ∧ angleWrapAdd φ tauHi = φ₀ + tauHi - 2 * Real.pi) := by
    rcases angleWrapAdd_piecewise (φ := φ) hLoIoc with
      ⟨hL1, hLeq⟩ | ⟨hL1, hL2, hLeq⟩ | ⟨hL1, hLeq⟩ <;>
      rcases angleWrapAdd_piecewise (φ := φ) hHiIoc with
        ⟨hH1, hHeq⟩ | ⟨hH1, hH2, hHeq⟩ | ⟨hH1, hHeq⟩
    all_goals first
      | exact Or.inl ⟨hL1, hH1, hH2, hLeq, hHeq⟩
      | exact Or.inr ⟨hL1, hL2, hH1, hLeq, hHeq⟩
      | linarith
  ext ω; simp only [mem_angleShiftSet_iff, Set.mem_union, Set.mem_Ioc, Set.mem_Icc]
  rcases hcases with ⟨hL1, hH1, hH2, hLeq, hHeq⟩ | ⟨hL1, hL2, hH1, hLeq, hHeq⟩
  · constructor
    · rintro ⟨τ, hτ, rfl⟩
      rcases angleWrapAdd_piecewise (φ := φ) (hSub hτ) with ⟨_, heq⟩ | ⟨h1, _, heq⟩ | ⟨_, _⟩
      · right; rw [heq, hLeq]; exact ⟨by linarith [hτ.1], by linarith⟩
      · left; rw [heq, hHeq]; exact ⟨h1, by linarith [hτ.2]⟩
      · linarith [hτ.2]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨ω - φ₀, ⟨by linarith, by linarith⟩,
          by simpa using angleWrapAdd_sub_two_pi_mul ⟨h1, by linarith⟩ 0⟩
      · exact ⟨ω - φ₀ - 2 * Real.pi, ⟨by linarith, by linarith⟩,
          by simpa [sub_eq_add_neg] using angleWrapAdd_sub_two_pi_mul ⟨by linarith, h2⟩ (-1)⟩
  · constructor
    · rintro ⟨τ, hτ, rfl⟩
      rcases angleWrapAdd_piecewise (φ := φ) (hSub hτ) with ⟨_, _⟩ | ⟨_, h2, heq⟩ | ⟨_, heq⟩
      · linarith [hτ.1]
      · right; rw [heq, hLeq]; exact ⟨by linarith [hτ.1], h2⟩
      · left; rw [heq, hHeq]; exact ⟨by linarith, by linarith [hτ.2]⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨ω - φ₀ + 2 * Real.pi, ⟨by linarith, by linarith⟩,
          by simpa using angleWrapAdd_sub_two_pi_mul ⟨h1, by linarith⟩ 1⟩
      · exact ⟨ω - φ₀, ⟨by linarith, by linarith⟩,
          by simpa using angleWrapAdd_sub_two_pi_mul ⟨by linarith, h2⟩ 0⟩

private lemma norm_toLp_vec3 (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : Vec3)‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : Vec3)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [add_assoc]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma not_collinear_of_cross_z {u v w : Vec3} (h : eucCross (w - v) (u - v) 2 ≠ 0) :
    ¬ Collinear ℝ ({u, v, w} : Set Vec3) := by
  rw [← eucCross_sub_ne_zero_iff_not_collinear]
  intro h0; exact h (by simp [h0])

private lemma stdFrame_props :
    let xv : Vec3 := 0
    let xw : Vec3 := WithLp.toLp 2 ![1, 0, 0]
    let xu : Vec3 := WithLp.toLp 2 ![0, 1, 0]
    eucCross (xw - xv) (xu - xv) = WithLp.toLp 2 ![0, 0, 1] ∧
      ¬ Collinear ℝ ({xu, xv, xw} : Set Vec3) ∧ ‖xw - xv‖ = 1 ∧
      frameAxisE xv xw = WithLp.toLp 2 ![1, 0, 0] ∧
      frameInPlaneY xu xv xw = WithLp.toLp 2 ![0, 1, 0] ∧
      frameNormalZ xu xv xw = WithLp.toLp 2 ![0, 0, 1] := by
  let xv : Vec3 := 0; let xw : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let xu : Vec3 := WithLp.toLp 2 ![0, 1, 0]
  have hcr : eucCross (xw - xv) (xu - xv) = WithLp.toLp 2 ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [xv, xw, xu, eucCross_def, cross_apply]
  have hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set Vec3) :=
    not_collinear_of_cross_z (by rw [hcr]; simp)
  have hnormE : ‖xw - xv‖ = 1 := by rw [sub_zero, norm_toLp_vec3]; norm_num
  have hE : frameAxisE xv xw = WithLp.toLp 2 ![1, 0, 0] := by
    rw [frameAxisE_def, hnormE, sub_zero, inv_one, one_smul]
  have hZ : frameNormalZ xu xv xw = WithLp.toLp 2 ![0, 0, 1] := by
    rw [frameNormalZ_eq_norm_inv_smul_eucCross hnc, hcr, norm_toLp_vec3]
    have hs : Real.sqrt (0 ^ 2 + 0 ^ 2 + 1 ^ 2 : ℝ) = 1 := by norm_num
    rw [hs, inv_one, one_smul]
  have hY : frameInPlaneY xu xv xw = WithLp.toLp 2 ![0, 1, 0] := by
    rw [← eucCross_frameNormalZ_frameAxisE hnc, hZ, hE]
    ext i; fin_cases i <;> simp [eucCross_def, cross_apply]
  exact ⟨hcr, hnc, hnormE, hE, hY, hZ⟩

/-- Genuine 3D sharpness witness for Corollary 7 (`φ = 3π/4`, `T = [0, π/2] ⊆ (-π, π]`) showing
why the two-interval split in `angleShiftSet_Icc_of_lt` is necessary: the unsplit
`[min(φ ⊕ τLo, φ ⊕ τHi), max(φ ⊕ τLo, φ ⊕ τHi)]` interval produces a different circular arc from
`torsionCirclePoint xu₁ xv xw dzv dzw '' T`. -/
theorem corollary1_unrepaired_wrap_counterexample :
    ∃ (xu₀ xu₁ xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw : ℝ),
      ¬ Collinear ℝ ({xu₀, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ Collinear ℝ ({xu₁, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      0 < radialDist ‖xw - xv‖ dzv dzw ∧
      Set.Icc (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioc (-Real.pi) Real.pi ∧
      let φ := torsionAngle xu₀ xv xw xu₁
      let unrepaired := {ω ∈ Set.Ioc (-Real.pi) Real.pi |
        min (angleWrapAdd φ 0) (angleWrapAdd φ (Real.pi / 2)) ≤ ω ∧
          ω ≤ max (angleWrapAdd φ 0) (angleWrapAdd φ (Real.pi / 2))}
      torsionCirclePoint xu₁ xv xw dzv dzw '' Set.Icc 0 (Real.pi / 2) ≠
        torsionCirclePoint xu₀ xv xw dzv dzw '' unrepaired := by
  rcases stdFrame_props with ⟨_, hnc₀, hnormE, _, hY, hZ⟩
  let xv : Vec3 := 0; let xw : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let xu₀ : Vec3 := WithLp.toLp 2 ![0, 1, 0]; let xu₁ : Vec3 := WithLp.toLp 2 ![0, -1, 1]
  have hnc₁ : ¬ Collinear ℝ ({xu₁, xv, xw} : Set Vec3) :=
    not_collinear_of_cross_z (by simp [xv, xw, xu₁, eucCross_def, cross_apply])
  have hax1 : axialProj ‖xw - xv‖ 1 (Real.sqrt 2) = 0 := by
    rw [hnormE, axialProj_def, Real.sq_sqrt (by norm_num)]; norm_num
  have hr1 : radialDist ‖xw - xv‖ 1 (Real.sqrt 2) = 1 := by rw [radialDist_def, hax1]; norm_num
  have hax2 : axialProj ‖xw - xv‖ (Real.sqrt 2) (Real.sqrt 3) = 0 := by
    rw [hnormE, axialProj_def, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hr2 : radialDist ‖xw - xv‖ (Real.sqrt 2) (Real.sqrt 3) = Real.sqrt 2 := by
    rw [radialDist_def, hax2, Real.sq_sqrt (by norm_num)]; simp
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hmul : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hxu₁Eq : torsionCirclePoint xu₀ xv xw (Real.sqrt 2) (Real.sqrt 3) (3 * Real.pi / 4) =
      xu₁ := by
    rw [torsionCirclePoint_def, circleCenterA_def, circleAxisB_def, circleAxisC_def,
      hax2, hr2, hZ, hY, hcos, hsin]
    ext i; fin_cases i <;> simp [xv, xu₁] <;> linarith [hmul]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hφ : torsionAngle xu₀ xv xw xu₁ = 3 * Real.pi / 4 :=
    hxu₁Eq ▸ torsionAngle_torsionCirclePoint hnc₀ (by rw [hr2]; positivity)
      ⟨by linarith, by linarith⟩
  have hSub : Set.Icc (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨xu₀, xu₁, xv, xw, 1, Real.sqrt 2, hnc₀, hnc₁, by rw [hr1]; norm_num, hSub, ?_⟩
  dsimp only; set φ := torsionAngle xu₀ xv xw xu₁
  have hw0 : angleWrapAdd φ 0 = 3 * Real.pi / 4 := by
    rw [show φ = 3 * Real.pi / 4 from hφ, angleWrapAdd_zero_right ⟨by linarith, by linarith⟩]
  have hw1 : angleWrapAdd φ (Real.pi / 2) = -(3 * Real.pi / 4) := by
    rw [show φ = 3 * Real.pi / 4 from hφ, angleWrapAdd_def,
      Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr ⟨by linarith, by linarith⟩]; ring
  intro hEq
  have h0Mem : torsionCirclePoint xu₀ xv xw 1 (Real.sqrt 2) 0 ∈
      torsionCirclePoint xu₁ xv xw 1 (Real.sqrt 2) '' Set.Icc 0 (Real.pi / 2) := by
    rw [hEq]; refine ⟨0, ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, rfl⟩ <;> rw [hw0, hw1]
    · exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (by linarith) (le_max_left _ _)
  rw [torsionCirclePoint_image_change_frame hnc₀ hnc₁,
    angleShiftSet_Icc_of_lt (by linarith) hSub (by linarith [hw0, hw1])] at h0Mem
  rcases h0Mem with ⟨τ, hτMem, hτEq⟩
  have hτIoc : τ ∈ Set.Ioc (-Real.pi) Real.pi :=
    hτMem.elim (fun hL ↦ ⟨hL.1, by linarith [hL.2, hw1]⟩) (fun hR ↦ ⟨by linarith [hR.1, hw0], hR.2⟩)
  have hτ0 := injOn_torsionCirclePoint_Ioc hnc₀ (by rw [hr1]; norm_num) hτIoc
    ⟨by linarith, by linarith⟩ hτEq
  rcases hτMem with hL | hR
  · linarith [hL.2, hw1, hτ0]
  · linarith [hR.1, hw0, hτ0]

/-! ### Multi-Shell Intersection Characterization -/

/-- Combined angular solution set `𝒯_i = 𝒯_i^0 ∩ ⋂_{ℓ} (φ_{i_3,i_2,i_1,i_ℓ} ⊕ 𝒯_{i_ℓ,i_2,i_1,i})`
parameterizing the intersection of two exact spheres `S(xi₁, di₁)`, `S(xi₂, di₂)` with a primary
shell `S(xi₃, di₃)` and `m` additional shells `S(xExtra ℓ, dExtra ℓ)`. -/
noncomputable def multiShellAngularSet (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) : Set ℝ :=
  torsionIntervalSet (torsionParamP ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁)
      (torsionParamQ ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁) di₃ ∩
    ⋂ ℓ : Fin m, angleShiftSet (torsionAngle xi₃ xi₂ xi₁ (xExtra ℓ))
      (torsionIntervalSet (torsionParamP ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁)
        (torsionParamQ ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁) (dExtra ℓ))

theorem multiShellAngularSet_def (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) :
    multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra =
      torsionIntervalSet (torsionParamP ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁)
          (torsionParamQ ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁) di₃ ∩
        ⋂ ℓ : Fin m, angleShiftSet (torsionAngle xi₃ xi₂ xi₁ (xExtra ℓ))
          (torsionIntervalSet (torsionParamP ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁)
            (torsionParamQ ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁)
            (dExtra ℓ)) := by rfl

/-- Every angle in `multiShellAngularSet` lies strictly in `(-π, π]`. -/
theorem multiShellAngularSet_subset_Ioc
    (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ) (di₃ : Set ℝ) {m : ℕ}
    (xExtra : Fin m → EuclideanSpace ℝ (Fin 3)) (dExtra : Fin m → Set ℝ) :
    multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ⊆ Set.Ioc (-Real.pi) Real.pi :=
  Set.Subset.trans Set.inter_subset_left (torsionIntervalSet_subset_Ioc _ _ _)

/-- Restricting `torsionIntervalSet` to `(-π, π]` leaves `torsionIntervalSet` and its image
under `torsionCirclePoint` unchanged because `torsionIntervalSet ⊆ (-π, π]`. -/
theorem torsionCirclePoint_image_torsionIntervalSet_inter_Ioc
    (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw p q : ℝ) (dSet : Set ℝ) :
    torsionCirclePoint xu xv xw dzv dzw ''
        (torsionIntervalSet p q dSet ∩ Set.Ioc (-Real.pi) Real.pi) =
      torsionCirclePoint xu xv xw dzv dzw '' torsionIntervalSet p q dSet := by
  rw [Set.inter_eq_left.mpr (torsionIntervalSet_subset_Ioc p q dSet)]

/-- Characterization of the intersection of two exact spheres `S(xi₁, di₁)`, `S(xi₂, di₂)` and
`m + 1` spherical shells `S(xi₃, di₃)`, `S(xExtra ℓ, dExtra ℓ)` as the image of
`multiShellAngularSet` under `torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁`. -/
theorem sphere_inter_multiShell_eq {xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)} {di₁ di₂ : ℝ}
    {di₃ : Set ℝ} {m : ℕ} {xExtra : Fin m → EuclideanSpace ℝ (Fin 3)} {dExtra : Fin m → Set ℝ}
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁) :
    Metric.sphere xi₁ di₁ ∩ Metric.sphere xi₂ di₂ ∩ sphericalShell xi₃ di₃ ∩
        (⋂ ℓ : Fin m, sphericalShell (xExtra ℓ) (dExtra ℓ)) =
      torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁ ''
        multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [multiShellAngularSet_def, Set.iInter_of_empty, Set.inter_univ]
    exact sphere_inter_sphere_inter_shell_eq hnc₃ hdi₂ hdi₁ hr di₃
  · set S12 := Metric.sphere xi₁ di₁ ∩ Metric.sphere xi₂ di₂
    set f := torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁
    set T0 := torsionIntervalSet (torsionParamP ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁)
      (torsionParamQ ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁) di₃
    let shiftSet (ℓ : Fin m) : Set ℝ := angleShiftSet (torsionAngle xi₃ xi₂ xi₁ (xExtra ℓ))
      (torsionIntervalSet (torsionParamP ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁)
        (torsionParamQ ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁) (dExtra ℓ))
    have hRewrite : S12 ∩ sphericalShell xi₃ di₃ ∩
        (⋂ ℓ : Fin m, sphericalShell (xExtra ℓ) (dExtra ℓ)) =
        (S12 ∩ sphericalShell xi₃ di₃) ∩
          ⋂ ℓ : Fin m, (S12 ∩ sphericalShell (xExtra ℓ) (dExtra ℓ)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨⟨hs, h3⟩, hall⟩ ↦ ⟨⟨hs, h3⟩, fun ℓ ↦ ⟨hs, hall ℓ⟩⟩,
        fun ⟨⟨hs, h3⟩, hall⟩ ↦ ⟨⟨hs, h3⟩, fun ℓ ↦ (hall ℓ).2⟩⟩
    have hBase : S12 ∩ sphericalShell xi₃ di₃ = f '' (T0 ∩ Set.Ioc (-Real.pi) Real.pi) := by
      rw [torsionCirclePoint_image_torsionIntervalSet_inter_Ioc]
      exact sphere_inter_sphere_inter_shell_eq hnc₃ hdi₂ hdi₁ hr di₃
    have hStep : ∀ ℓ : Fin m, S12 ∩ sphericalShell (xExtra ℓ) (dExtra ℓ) = f '' shiftSet ℓ :=
      fun ℓ ↦ by rw [sphere_inter_sphere_inter_shell_eq (hncExtra ℓ) hdi₂ hdi₁ hr (dExtra ℓ),
        torsionCirclePoint_image_change_frame hnc₃ (hncExtra ℓ)]
    let fam : Fin (m + 1) → Set ℝ := Fin.cases (T0 ∩ Set.Ioc (-Real.pi) Real.pi) shiftSet
    have hSubIoc : ∀ j : Fin (m + 1), fam j ⊆ Set.Ioc (-Real.pi) Real.pi :=
      Fin.cases Set.inter_subset_right (fun _ ↦ angleShiftSet_subset_Ioc _ _)
    have hInterEq : (⋂ j : Fin (m + 1), fam j) =
        multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra := by
      rw [multiShellAngularSet_def]
      ext τ; simp only [fam, Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ,
        Fin.cases_zero, Fin.cases_succ]
      exact ⟨fun ⟨⟨hT0, _⟩, hall⟩ ↦ ⟨hT0, hall⟩,
        fun ⟨hT0, hall⟩ ↦ ⟨⟨hT0, angleShiftSet_subset_Ioc _ _ (hall ⟨0, hm⟩)⟩, hall⟩⟩
    rw [hRewrite, hBase, show (⋂ ℓ : Fin m, (S12 ∩ sphericalShell (xExtra ℓ) (dExtra ℓ))) =
        ⋂ ℓ : Fin m, f '' shiftSet ℓ from Set.iInter_congr hStep]
    have hFamImg : (f '' (T0 ∩ Set.Ioc (-Real.pi) Real.pi)) ∩ (⋂ ℓ : Fin m, f '' shiftSet ℓ) =
        ⋂ j : Fin (m + 1), f '' fam j := by ext x; simp [fam, Set.mem_iInter, Fin.forall_fin_succ]
    rw [hFamImg, ← InjOn.image_iInter_fin (injOn_torsionCirclePoint_Ioc hnc₃ hr) (Nat.succ_pos m)
      hSubIoc, hInterEq]

/-! ### Torsion Angle Sign Characterization and Coplanar Counterexample -/

private lemma sign_mul_of_pos {c x : ℝ} (hc : 0 < c) : Real.sign (c * x) = Real.sign x := by
  obtain hn | rfl | hp := lt_trichotomy x 0
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hn), Real.sign_of_neg hn]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc hp), Real.sign_of_pos hp]

/-- Unconditional sign identity for `sin(torsionAngle xu xv xw xz)` in terms of the scalar triple
product `⟪(xw - xv) × (xu - xv), xz - xv⟫` when `{xu, xv, xw}` and `{xv, xw, xz}` are
non-collinear. -/
theorem sign_sin_torsionAngle {xu xv xw xz : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncZ : ¬ Collinear ℝ ({xv, xw, xz} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Real.sign (Real.sin (torsionAngle xu xv xw xz)) =
      Real.sign ⟪eucCross (xw - xv) (xu - xv), xz - xv⟫ := by
  have hr : 0 < radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖ :=
    (radialDist_norm_pos_iff_not_collinear (ne₂₃_of_not_collinear hnc).symm xz).mpr hncZ
  have hcrPos : 0 < ‖eucCross (xw - xv) (xu - xv)‖ :=
    norm_pos_iff.mpr ((eucCross_sub_ne_zero_iff_not_collinear xu xv xw).mpr hnc)
  rw [sin_torsionAngle_eq_inner hnc hr, frameNormalZ_eq_norm_inv_smul_eucCross hnc,
    inner_smul_right, real_inner_comm (eucCross (xw - xv) (xu - xv)) (xz - xv),
    show ‖eucCross (xw - xv) (xu - xv)‖⁻¹ * ⟪eucCross (xw - xv) (xu - xv), xz - xv⟫ /
        radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖ =
      (‖eucCross (xw - xv) (xu - xv)‖⁻¹ / radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖) *
        ⟪eucCross (xw - xv) (xu - xv), xz - xv⟫ by ring]
  exact sign_mul_of_pos (by positivity)

/-- Torsion-angle sign formula (Lemma 9): whenever `torsionAngle xu xv xw xz ≠ π`, the sign of
`torsionAngle xu xv xw xz` equals the sign of `⟪(xw - xv) × (xu - xv), xz - xv⟫`. -/
theorem sign_torsionAngle_of_ne_pi {xu xv xw xz : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncZ : ¬ Collinear ℝ ({xv, xw, xz} : Set (EuclideanSpace ℝ (Fin 3))))
    (hφ : torsionAngle xu xv xw xz ≠ Real.pi) :
    Real.sign (torsionAngle xu xv xw xz) =
      Real.sign ⟪eucCross (xw - xv) (xu - xv), xz - xv⟫ := by
  rw [← sign_sin_torsionAngle hnc hncZ]
  set φ := torsionAngle xu xv xw xz
  have hMem := torsionAngle_mem_Ioc xu xv xw xz
  have hltPi : φ < Real.pi := lt_of_le_of_ne hMem.2 hφ
  obtain hn | h0 | hp := lt_trichotomy φ 0
  · have hsinNeg : Real.sin φ < 0 := by
      simpa [Real.sin_neg] using
        Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hn) (by linarith [hMem.1])
    rw [Real.sign_of_neg hn, Real.sign_of_neg hsinNeg]
  · rw [h0, Real.sin_zero]
  · rw [Real.sign_of_pos hp, Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi hp hltPi)]

/-- Non-coplanar torsion-angle sign formula: when `{xu, xv, xw, xz}` is not coplanar, both
reference triples are non-collinear, `torsionAngle xu xv xw xz ≠ π`, and
`sign(torsionAngle xu xv xw xz) = sign ⟪(xw - xv) × (xu - xv), xz - xv⟫`. -/
theorem sign_torsionAngle_of_not_coplanar {xu xv xw xz : EuclideanSpace ℝ (Fin 3)}
    (hncop : ¬ Coplanar ℝ ({xu, xv, xw, xz} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Real.sign (torsionAngle xu xv xw xz) =
      Real.sign ⟪eucCross (xw - xv) (xu - xv), xz - xv⟫ := by
  have hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set Vec3) := fun hcol ↦
    hncop ((hcol.coplanar_insert xz).subset (by intro p hp; simp at hp ⊢; tauto))
  have hncZ : ¬ Collinear ℝ ({xv, xw, xz} : Set Vec3) := fun hcol ↦
    hncop ((hcol.coplanar_insert xu).subset (by intro p hp; simp at hp ⊢; tauto))
  refine sign_torsionAngle_of_ne_pi hnc hncZ (fun hpi ↦ ?_)
  have hr := (radialDist_norm_pos_iff_not_collinear (ne₂₃_of_not_collinear hnc).symm xz).mpr hncZ
  have hsin := sin_torsionAngle_eq_inner hnc hr
  rw [hpi, Real.sin_pi, eq_comm, div_eq_zero_iff] at hsin
  have hz0 : ⟪xz - xv, frameNormalZ xu xv xw⟫ = 0 := hsin.resolve_right hr.ne'
  have hmem : xz ∈ affineSpan ℝ ({xu, xv, xw} : Set Vec3) :=
    (planeReflect_eq_self_iff hnc xz).mp
      (by rw [planeReflect_def, hz0, mul_zero, zero_smul, sub_zero])
  have hcop : Coplanar ℝ (insert xz ({xu, xv, xw} : Set Vec3)) :=
    (coplanar_insert_iff_of_mem_affineSpan hmem).mpr (coplanar_triple ℝ xu xv xw)
  exact hncop (hcop.subset (by intro p hp; simp at hp ⊢; tauto))

/-- Coplanar *trans* boundary witness for Lemma 9 (`xv = (0,0,0)`, `xw = (1,0,0)`, `xu = (0,1,0)`,
`xz = (1,-1,0)`): all four 3-point subsets are non-collinear, yet `torsionAngle xu xv xw xz = π`
so `sign(torsionAngle xu xv xw xz) = 1 ≠ 0 = sign ⟪(xw - xv) × (xu - xv), xz - xv⟫`, showing why
the `φ_{u,v,w,z} ∉ {0, π}` hypothesis in Lemma 9 is necessary. -/
theorem lemma4_coplanar_trans_counterexample :
    let xv : EuclideanSpace ℝ (Fin 3) := 0
    let xw : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let xu : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let xz : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
    ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ Collinear ℝ ({xu, xv, xz} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ Collinear ℝ ({xu, xw, xz} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ Collinear ℝ ({xv, xw, xz} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      torsionAngle xu xv xw xz = Real.pi ∧ Real.sign (torsionAngle xu xv xw xz) = 1 ∧
      Real.sign ⟪eucCross (xw - xv) (xu - xv), xz - xv⟫ = 0 ∧
      Real.sign (torsionAngle xu xv xw xz) ≠
        Real.sign ⟪eucCross (xw - xv) (xu - xv), xz - xv⟫ := by
  dsimp only
  rcases stdFrame_props with ⟨hcr1, hnc1, hnormE, hE, hY, hZ⟩
  let xv : Vec3 := 0; let xw : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let xu : Vec3 := WithLp.toLp 2 ![0, 1, 0]; let xz : Vec3 := WithLp.toLp 2 ![1, -1, 0]
  have hnc2 := not_collinear_of_cross_z (u := xu) (v := xv) (w := xz)
    (by simp [xv, xz, xu, eucCross_def, cross_apply])
  have hnc3 := not_collinear_of_cross_z (u := xu) (v := xw) (w := xz)
    (by simp [xw, xz, xu, eucCross_def, cross_apply])
  have hnc4 := not_collinear_of_cross_z (u := xv) (v := xw) (w := xz)
    (by simp [xv, xw, xz, eucCross_def, cross_apply])
  have hax : axialProj ‖xw - xv‖ (Real.sqrt 2) 1 = 1 := by
    rw [hnormE, axialProj_def, Real.sq_sqrt (by norm_num)]; norm_num
  have hr : radialDist ‖xw - xv‖ (Real.sqrt 2) 1 = 1 := by
    rw [radialDist_def, hax, Real.sq_sqrt (by norm_num)]; norm_num
  have hxzEq : torsionCirclePoint xu xv xw (Real.sqrt 2) 1 Real.pi = xz := by
    rw [torsionCirclePoint_def, circleCenterA_def, circleAxisB_def, circleAxisC_def,
      hax, hr, hE, hY, hZ, Real.cos_pi, Real.sin_pi]
    ext i; fin_cases i <;> simp [xv, xz]
  have hφ : torsionAngle xu xv xw xz = Real.pi :=
    hxzEq ▸ torsionAngle_torsionCirclePoint hnc1 (by rw [hr]; norm_num)
      ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hinner0 : ⟪eucCross (xw - xv) (xu - xv), xz - xv⟫ = 0 := by
    rw [hcr1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.vec3_dotProduct]
    simp [xv, xz]
  have hsignφ : Real.sign (torsionAngle xu xv xw xz) = 1 := hφ ▸ Real.sign_of_pos Real.pi_pos
  have hsign0 : Real.sign ⟪eucCross (xw - xv) (xu - xv), xz - xv⟫ = 0 := by
    rw [hinner0, Real.sign_zero]
  exact ⟨hnc1, hnc2, hnc3, hnc4, hφ, hsignφ, hsign0, by linarith⟩

end Papers.arxiv_2508_09143
