module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Liu, Tianlu Pan, Jingjun Tan, Renxin
   Zhong, Can Chen, "Integrated Take-off Management and Trajectory Optimization for Merging
   Control in Urban Air Mobility Corridors", arXiv:2508.15395v1, https://arxiv.org/abs/2508.15395v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15395.Defs
public import PaperLib.Dynamics.RigidBody.EulerAngles

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Take-off Airspace Geometry and Coordinate Frame Transformations (`arXiv:2508.15395v1`)

Corridor ceiling elevation identities (`cos_pos_of_abs_lt_pi_div_two`), lateral thrust-disk
positivity for well-formed eVTOL vehicles, coordinate transformations between inertial,
transition, and rotated climb-plane reference frames, and Take-off and Merging (TM) section
predicates (`inTMSection2D`, `inTMSection3D`, `tmSections_separated_of_disjoint`).
-/

public section

namespace Papers.arxiv_2508_15395

open Matrix
open scoped Matrix

/-- Corridor ceiling height `corridorTopZ` written as `(L_c - L_d) * (cos φ)⁻¹`. -/
theorem CorridorGeometry.corridorTopZ_eq_mul_sec (G : CorridorGeometry) :
    G.corridorTopZ = (G.L_c - G.L_d) * (Real.cos G.φ)⁻¹ := div_eq_mul_inv _ _

/-- Product of `corridorTopZ` and `cos φ` equals `L_c - L_d` when `cos φ ≠ 0`. -/
theorem CorridorGeometry.corridorTopZ_mul_cos {G : CorridorGeometry} (hcos : Real.cos G.φ ≠ 0) :
    G.corridorTopZ * Real.cos G.φ = G.L_c - G.L_d := div_mul_cancel₀ _ hcos

/-- Positivity of `cos φ` on the open interval `(-π / 2, π / 2)`. -/
theorem cos_pos_of_abs_lt_pi_div_two {φ : ℝ} (hφ : |φ| < Real.pi / 2) : 0 < Real.cos φ := by
  rw [abs_lt] at hφ; exact Real.cos_pos_of_mem_Ioo ⟨hφ.1, hφ.2⟩

/-- Positivity of `corridorTopZ` when `L_d < L_c` and `|φ| < π / 2`. -/
theorem CorridorGeometry.corridorTopZ_pos {G : CorridorGeometry}
    (hLc : G.L_d < G.L_c) (hφ : |G.φ| < Real.pi / 2) : 0 < G.corridorTopZ :=
  div_pos (sub_pos.mpr hLc) (cos_pos_of_abs_lt_pi_div_two hφ)

/-- Positivity of `corridorTopZ` for any well-formed corridor geometry `G`. -/
theorem IsWellFormedGeometry.corridorTopZ_pos {G : CorridorGeometry}
    (hG : IsWellFormedGeometry G) : 0 < G.corridorTopZ := by
  obtain ⟨_, hLc, _, _, _, _, hφ, _⟩ := (isWellFormedGeometry_def G).mp hG
  exact G.corridorTopZ_pos hLc hφ

/-- A well-formed eVTOL satisfies `(F_max)^2 - (m * g * sin φ)^2 > 0` for every angle `φ`. -/
theorem IsWellFormedEvtolVehicle.lateralThrustDisk_pos {E : EvtolVehicle}
    (hE : IsWellFormedEvtolVehicle E) (φ : ℝ) :
    0 < E.F_max ^ 2 - (E.m * E.g * Real.sin φ) ^ 2 := by
  obtain ⟨hm, hFmax, _, hg, _, _, _, hmgF⟩ := (isWellFormedEvtolVehicle_def E).mp hE
  have hmg : 0 < E.m * E.g := mul_pos hm hg
  have hle : |E.m * E.g * Real.sin φ| < E.F_max := by
    rw [abs_mul, abs_of_pos hmg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hmg.le (Real.abs_sin_le_one φ)) hmgF
  nlinarith [sq_abs (E.m * E.g * Real.sin φ), abs_nonneg (E.m * E.g * Real.sin φ), hFmax]

/-- Transition point `D = O + (0, 0, L_d)` at altitude `L_d` above vertiport `O`. -/
@[expose] def transitionPoint (O : Fin 3 → ℝ) (L_d : ℝ) : Fin 3 → ℝ := O + ![0, 0, L_d]

/-- Definitional equation for `transitionPoint`. -/
theorem transitionPoint_def (O : Fin 3 → ℝ) (L_d : ℝ) :
    transitionPoint O L_d = O + ![0, 0, L_d] := rfl

/-- Componentwise evaluation of `transitionPoint`. -/
@[simp, grind =] theorem transitionPoint_apply (O : Fin 3 → ℝ) (L_d : ℝ) (i : Fin 3) :
    transitionPoint O L_d i = match i with | 0 => O 0 | 1 => O 1 | 2 => O 2 + L_d := by
  fin_cases i <;> simp [transitionPoint]

/-- Translation of inertial coordinates `pos` to the intermediate frame `X* Y* Z*`. -/
@[expose] def translateToTransition (L_d : ℝ) (pos : Fin 3 → ℝ) : Fin 3 → ℝ := pos - ![0, 0, L_d]

/-- Definitional equation for `translateToTransition`. -/
theorem translateToTransition_def (L_d : ℝ) (pos : Fin 3 → ℝ) :
    translateToTransition L_d pos = pos - ![0, 0, L_d] := rfl

/-- Componentwise evaluation of `translateToTransition`. -/
@[simp, grind =] theorem translateToTransition_apply (L_d : ℝ) (pos : Fin 3 → ℝ) (i : Fin 3) :
    translateToTransition L_d pos i =
      match i with | 0 => pos 0 | 1 => pos 1 | 2 => pos 2 - L_d := by
  fin_cases i <;> simp [translateToTransition]

/-- Translating `transitionPoint O L_d` down by `L_d` recovers `O`. -/
@[simp] theorem translateToTransition_transitionPoint (O : Fin 3 → ℝ) (L_d : ℝ) :
    translateToTransition L_d (transitionPoint O L_d) = O := by ext i; fin_cases i <;> simp

/-- Rotation matrix `R_2(φ)` rotating `X* Y* Z*` by angle `φ` about the `X*`-axis. -/
@[expose] noncomputable def planeRotationMatrix (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.rotMatX φ

/-- Definitional equation for `planeRotationMatrix`. -/
theorem planeRotationMatrix_def (φ : ℝ) : planeRotationMatrix φ = Dynamics.rotMatX φ := rfl

/-- Entrywise evaluation of `planeRotationMatrix`. -/
@[simp, grind =] theorem planeRotationMatrix_apply (φ : ℝ) (i j : Fin 3) :
    planeRotationMatrix φ i j = Dynamics.rotMatX φ i j := rfl

/-- Explicit `3 × 3` matrix entries of `planeRotationMatrix φ`. -/
theorem planeRotationMatrix_eq_matrix (φ : ℝ) : planeRotationMatrix φ =
    ![![1, 0, 0], ![0, Real.cos φ, -Real.sin φ], ![0, Real.sin φ, Real.cos φ]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planeRotationMatrix]

/-- `planeRotationMatrix φ` belongs to `SO(3)`. -/
theorem planeRotationMatrix_mem_SO3 (φ : ℝ) :
    planeRotationMatrix φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Dynamics.rotMatX_mem_specialOrthogonalGroup φ

/-- Two-stage coordinate map sending inertial position `pos` to the rotated `X' Y' Z'` frame. -/
@[expose] noncomputable def toPlanarFrame (L_d φ : ℝ) (pos : Fin 3 → ℝ) : Fin 3 → ℝ :=
  planeRotationMatrix φ *ᵥ translateToTransition L_d pos

/-- Definitional equation for `toPlanarFrame`. -/
theorem toPlanarFrame_def (L_d φ : ℝ) (pos : Fin 3 → ℝ) :
    toPlanarFrame L_d φ pos = planeRotationMatrix φ *ᵥ translateToTransition L_d pos := rfl

/-- Componentwise coordinate expansion of `toPlanarFrame`. -/
@[simp, grind =] theorem toPlanarFrame_apply (L_d φ : ℝ) (pos : Fin 3 → ℝ) (i : Fin 3) :
    toPlanarFrame L_d φ pos i = match i with
      | 0 => pos 0 | 1 => Real.cos φ * pos 1 - Real.sin φ * (pos 2 - L_d)
      | 2 => Real.sin φ * pos 1 + Real.cos φ * (pos 2 - L_d) := by
  fin_cases i <;>
    simp [toPlanarFrame, planeRotationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Affine coordinate map sending inertial position `pos` relative to vertiport `O` and
transition altitude `L_d` to the rotated `X' Y' Z'` frame. -/
@[expose] noncomputable def globalToPlanarFrame (O : Fin 3 → ℝ) (L_d φ : ℝ) (pos : Fin 3 → ℝ) :
    Fin 3 → ℝ := planeRotationMatrix φ *ᵥ (pos - transitionPoint O L_d)

/-- Definitional equation for `globalToPlanarFrame`. -/
theorem globalToPlanarFrame_def (O : Fin 3 → ℝ) (L_d φ : ℝ) (pos : Fin 3 → ℝ) :
    globalToPlanarFrame O L_d φ pos = planeRotationMatrix φ *ᵥ (pos - transitionPoint O L_d) := rfl

/-- At origin vertiport `O = 0`, `globalToPlanarFrame` reduces to `toPlanarFrame`. -/
@[simp] theorem globalToPlanarFrame_zero (L_d φ : ℝ) (pos : Fin 3 → ℝ) :
    globalToPlanarFrame 0 L_d φ pos = toPlanarFrame L_d φ pos := by
  have h0 : transitionPoint 0 L_d = ![0, 0, L_d] := by ext i; fin_cases i <;> simp
  rw [globalToPlanarFrame_def, toPlanarFrame_def, translateToTransition_def, h0]

/-- `globalToPlanarFrame O L_d φ pos` equals `toPlanarFrame L_d φ (pos - O)`. -/
theorem globalToPlanarFrame_eq_toPlanarFrame_sub (O : Fin 3 → ℝ) (L_d φ : ℝ) (pos : Fin 3 → ℝ) :
    globalToPlanarFrame O L_d φ pos = toPlanarFrame L_d φ (pos - O) := by
  rw [globalToPlanarFrame_def, toPlanarFrame_def, translateToTransition_def, transitionPoint_def,
    sub_add_eq_sub_sub]

/-- Planar `2D` projection `(x', z')` extracted from `toPlanarFrame L_d φ pos`. -/
@[expose] noncomputable def toPlanarPoint (L_d φ : ℝ) (pos : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 2) := !₂[toPlanarFrame L_d φ pos 0, toPlanarFrame L_d φ pos 2]

/-- Definitional equation for `toPlanarPoint`. -/
theorem toPlanarPoint_def (L_d φ : ℝ) (pos : Fin 3 → ℝ) :
    toPlanarPoint L_d φ pos = !₂[toPlanarFrame L_d φ pos 0, toPlanarFrame L_d φ pos 2] := rfl

/-- Componentwise evaluation of `toPlanarPoint`. -/
@[simp, grind =] theorem toPlanarPoint_apply (L_d φ : ℝ) (pos : Fin 3 → ℝ) (i : Fin 2) :
    toPlanarPoint L_d φ pos i = match i with
      | 0 => toPlanarFrame L_d φ pos 0 | 1 => toPlanarFrame L_d φ pos 2 := by
  fin_cases i <;> simp [toPlanarPoint]

/-- Inverse coordinate identity at the corridor ceiling from planar `(x', 0, z')` to `posStar`. -/
theorem toPlanarFrame_corridorTop_of_planar {φ x' z' L_c L_d : ℝ} {posStar : Fin 3 → ℝ}
    (hrot : (planeRotationMatrix φ)ᵀ *ᵥ ![x', 0, z'] = posStar)
    (hz : posStar 2 = L_c - L_d) (hcos : Real.cos φ ≠ 0) :
    posStar 0 = x' ∧ posStar 1 = z' * Real.sin φ ∧ z' = (L_c - L_d) / Real.cos φ := by
  have h2 : z' * Real.cos φ = L_c - L_d := by
    have h := congrFun hrot 2; rw [hz] at h
    simpa [planeRotationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using h
  refine ⟨?_, ?_, (eq_div_iff hcos).mpr h2⟩
  · simpa [planeRotationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      (congrFun hrot 0).symm
  · simpa [planeRotationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using
      (congrFun hrot 1).symm

/-- Forward coordinate identity at the corridor ceiling `pos 2 = L_c` in the climb plane
`y' = 0`. -/
theorem toPlanarFrame_corridorTop {L_d L_c φ : ℝ} {pos : Fin 3 → ℝ}
    (hplane : toPlanarFrame L_d φ pos 1 = 0) (hz : pos 2 = L_c) (hcos : Real.cos φ ≠ 0) :
    toPlanarFrame L_d φ pos 2 = (L_c - L_d) / Real.cos φ ∧
      pos 1 = toPlanarFrame L_d φ pos 2 * Real.sin φ := by
  have hmul : Real.cos φ * pos 1 = Real.sin φ * (L_c - L_d) :=
    sub_eq_zero.mp (by simpa [toPlanarFrame_apply, hz] using hplane)
  have hz' : toPlanarFrame L_d φ pos 2 = (L_c - L_d) / Real.cos φ := by
    rw [toPlanarFrame_apply, hz, eq_div_iff hcos]
    calc (Real.sin φ * pos 1 + Real.cos φ * (L_c - L_d)) * Real.cos φ
        = Real.sin φ * (Real.cos φ * pos 1) + Real.cos φ ^ 2 * (L_c - L_d) := by ring
      _ = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (L_c - L_d) := by rw [hmul]; ring
      _ = L_c - L_d := by rw [Real.sin_sq_add_cos_sq, one_mul]
  refine ⟨hz', ?_⟩; rw [hz', div_mul_eq_mul_div, eq_div_iff hcos]; linarith

/-- 2D Take-off and Merging (TM) section region in the rotated `(x', z')` climb plane. -/
def inTMSection2D (G : CorridorGeometry) (x' z' : ℝ) : Prop :=
  0 ≤ x' ∧ x' ≤ G.L_m ∧ 0 ≤ z' ∧ z' ≤ G.corridorTopZ ∧
    x' * Real.tan G.Θ_dep ≤ z' * Real.cos G.φ

/-- Definitional equivalence for `inTMSection2D`. -/
theorem inTMSection2D_def (G : CorridorGeometry) (x' z' : ℝ) :
    inTMSection2D G x' z' ↔
      0 ≤ x' ∧ x' ≤ G.L_m ∧ 0 ≤ z' ∧ z' ≤ G.corridorTopZ ∧
        x' * Real.tan G.Θ_dep ≤ z' * Real.cos G.φ := Iff.rfl

/-- Grouped conjunction characterization of `inTMSection2D`. -/
theorem inTMSection2D_iff (G : CorridorGeometry) (x' z' : ℝ) :
    inTMSection2D G x' z' ↔
      (0 ≤ x' ∧ x' ≤ G.L_m) ∧ (0 ≤ z' ∧ z' ≤ G.corridorTopZ) ∧
        x' * Real.tan G.Θ_dep ≤ z' * Real.cos G.φ := by
  rw [inTMSection2D_def]; tauto

/-- 3D Take-off and Merging (TM) section volume bounded laterally by `corridorWidth / 2`
and longitudinally/vertically by `inTMSection2D`. -/
def inTMSection3D (G : CorridorGeometry) (O : Fin 3 → ℝ) (corridorWidth : ℝ)
    (pos : Fin 3 → ℝ) : Prop :=
  let p' := globalToPlanarFrame O G.L_d G.φ pos
  |p' 1| ≤ corridorWidth / 2 ∧ inTMSection2D G (p' 0) (p' 2)

/-- Definitional equivalence for `inTMSection3D`. -/
theorem inTMSection3D_def (G : CorridorGeometry) (O : Fin 3 → ℝ) (corridorWidth : ℝ)
    (pos : Fin 3 → ℝ) :
    inTMSection3D G O corridorWidth pos ↔
      let p' := globalToPlanarFrame O G.L_d G.φ pos
      |p' 1| ≤ corridorWidth / 2 ∧ inTMSection2D G (p' 0) (p' 2) := Iff.rfl

/-- Expanded characterization of `inTMSection3D`. -/
theorem inTMSection3D_iff (G : CorridorGeometry) (O : Fin 3 → ℝ) (corridorWidth : ℝ)
    (pos : Fin 3 → ℝ) :
    inTMSection3D G O corridorWidth pos ↔
      |globalToPlanarFrame O G.L_d G.φ pos 1| ≤ corridorWidth / 2 ∧
        inTMSection2D G (globalToPlanarFrame O G.L_d G.φ pos 0)
          (globalToPlanarFrame O G.L_d G.φ pos 2) := Iff.rfl

/-- Planar trajectories with `y' = 0` lie in the 3D TM section iff `(x', z')` lies in the 2D TM
section (when `0 ≤ corridorWidth`). -/
theorem inTMSection3D_iff_of_planar {G : CorridorGeometry} {O : Fin 3 → ℝ}
    {corridorWidth : ℝ} {pos : Fin 3 → ℝ}
    (hplane : globalToPlanarFrame O G.L_d G.φ pos 1 = 0)
    (hwidth : 0 ≤ corridorWidth) :
    inTMSection3D G O corridorWidth pos ↔
      inTMSection2D G (globalToPlanarFrame O G.L_d G.φ pos 0)
        (globalToPlanarFrame O G.L_d G.φ pos 2) := by
  rw [inTMSection3D_iff, hplane, abs_zero]
  exact and_iff_right (div_nonneg hwidth zero_le_two)

/-- Spatial decoupling across separated TM sections: trajectories confined to `s_f`-separated
3D TM sections `S₁` and `S₂` maintain squared Euclidean separation `≥ G.s_f ^ 2` throughout
`[t_a, t_b]`. -/
theorem tmSections_separated_of_disjoint {G : CorridorGeometry}
    {S₁ S₂ : Set (Fin 3 → ℝ)} {pos₁ pos₂ : ℝ → Fin 3 → ℝ} {t_a t_b : ℝ}
    (hsep : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂, G.s_f ^ 2 ≤ ∑ i : Fin 3, (p₁ i - p₂ i) ^ 2)
    (hmem₁ : ∀ t ∈ Set.Icc t_a t_b, pos₁ t ∈ S₁)
    (hmem₂ : ∀ t ∈ Set.Icc t_a t_b, pos₂ t ∈ S₂) :
    ∀ t ∈ Set.Icc t_a t_b, G.s_f ^ 2 ≤ ∑ i : Fin 3, (pos₁ t i - pos₂ t i) ^ 2 :=
  fun t ht ↦ hsep (pos₁ t) (hmem₁ t ht) (pos₂ t) (hmem₂ t ht)

/-- Non-degenerate 3D TM-section separation witness for two lateral vertiports `O₂ = (700, 50, 0)`
and `O₃ = (700, -50, 0)` with `corridorWidth = 20` under `table2Geometry`: both 3D TM sections are
inhabited at their transition points, every pair of points from the two sections satisfies
`G.s_f ^ 2 ≤ ∑ i : Fin 3, (p₂ i - p₃ i) ^ 2`, and the constant trajectories at the transition
points satisfy `tmSections_separated_of_disjoint`. -/
theorem case2Vertiports_tmSections_separated :
    let G := table2Geometry
    let O₂ : Fin 3 → ℝ := ![700, 50, 0]
    let O₃ : Fin 3 → ℝ := ![700, -50, 0]
    let S₂ : Set (Fin 3 → ℝ) := {p | inTMSection3D G O₂ 20 p}
    let S₃ : Set (Fin 3 → ℝ) := {p | inTMSection3D G O₃ 20 p}
    ((![700, 50, 30.5] : Fin 3 → ℝ) ∈ S₂ ∧ (![700, -50, 30.5] : Fin 3 → ℝ) ∈ S₃) ∧
      (∀ p₂ ∈ S₂, ∀ p₃ ∈ S₃, G.s_f ^ 2 ≤ ∑ i : Fin 3, (p₂ i - p₃ i) ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 10,
        G.s_f ^ 2 ≤ ∑ i : Fin 3,
          ((![700, 50, 30.5] : Fin 3 → ℝ) i - (![700, -50, 30.5] : Fin 3 → ℝ) i) ^ 2) := by
  dsimp only
  have htop : table2Geometry.corridorTopZ = 274.5 := by
    rw [CorridorGeometry.corridorTopZ_def, table2Geometry_def]
    simp; norm_num
  have hq₂ : (![700, 50, 30.5] : Fin 3 →
    ℝ) ∈ {p | inTMSection3D table2Geometry ![700, 50, 0] 20 p} := by
    change inTMSection3D table2Geometry ![700, 50, 0] 20 ![700, 50, 30.5]
    rw [inTMSection3D_iff, inTMSection2D_def, htop]
    simp only [globalToPlanarFrame_eq_toPlanarFrame_sub, toPlanarFrame_apply, table2Geometry_def]
    norm_num
  have hq₃ :
      (![700, -50, 30.5] : Fin 3 → ℝ) ∈ {p | inTMSection3D table2Geometry ![700, -50, 0] 20 p} := by
    change inTMSection3D table2Geometry ![700, -50, 0] 20 ![700, -50, 30.5]
    rw [inTMSection3D_iff, inTMSection2D_def, htop]
    simp only [globalToPlanarFrame_eq_toPlanarFrame_sub, toPlanarFrame_apply, table2Geometry_def]
    norm_num
  have hsep : ∀ p₂ ∈ {p | inTMSection3D table2Geometry ![700, 50, 0] 20 p},
      ∀ p₃ ∈ {p | inTMSection3D table2Geometry ![700, -50, 0] 20 p},
      table2Geometry.s_f ^ 2 ≤ ∑ i : Fin 3, (p₂ i - p₃ i) ^ 2 := by
    intro p₂ hp₂ p₃ hp₃
    have hlat₂ : |p₂ 1 - 50| ≤ 10 := by
      have h := ((inTMSection3D_iff _ _ _ _).mp hp₂).1
      rw [globalToPlanarFrame_eq_toPlanarFrame_sub, toPlanarFrame_apply] at h
      simp only [table2Geometry_def, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero,
        Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h
      linarith
    have hlat₃ : |p₃ 1 - (-50)| ≤ 10 := by
      have h := ((inTMSection3D_iff _ _ _ _).mp hp₃).1
      rw [globalToPlanarFrame_eq_toPlanarFrame_sub, toPlanarFrame_apply] at h
      simp only [table2Geometry_def, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero,
        Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h
      linarith
    have h2_lo : 40 ≤ p₂ 1 := by linarith [(abs_le.mp hlat₂).1]
    have h3_hi : p₃ 1 ≤ -40 := by linarith [(abs_le.mp hlat₃).2]
    rw [Fin.sum_univ_three, table2Geometry_def]
    nlinarith [sq_nonneg (p₂ 0 - p₃ 0), sq_nonneg (p₂ 2 - p₃ 2)]
  exact ⟨⟨hq₂, hq₃⟩, hsep,
    tmSections_separated_of_disjoint hsep (fun _ _ ↦ hq₂) (fun _ _ ↦ hq₃)⟩

end Papers.arxiv_2508_15395
