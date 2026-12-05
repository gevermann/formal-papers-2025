module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains
   with Cartesian Meshes", arXiv:2501.17103, https://arxiv.org/abs/2501.17103v1, DOI:
   https://doi.org/10.1007/s10915-015-0043-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Cartesian Mesh Geometry, Control Cells, Ghost Cells, Boundary Normals, and Outward Rounding

Formalization under standard Lean axioms of the two-dimensional Cartesian mesh geometry, control
cells, computational domain finiteness, extended point-to-set distance, ghost cells,
closest-boundary-point normal-line orthogonality, reflective orthonormal boundary frames, and
outward integer rounding from Antonio Baeza, Pep Mulet, and David Zorío, *High order boundary
extrapolation technique for finite difference methods on complex domains with Cartesian meshes*
(`arXiv:2501.17103v1`, `BMZ16a.tex`, Sections 2.1 and 3.1–3.2).

## Main declarations

* **Cartesian grid, control cells, and computational domain**:
  `CartesianMesh.point2D`, `CartesianMesh.meshCoord`, `CartesianMesh.gridNode2D`,
  `CartesianMesh.meshCell2D`, `CartesianMesh.gridNode2D_mem_meshCell2D`,
  `CartesianMesh.iUnion_meshCell2D`, `CartesianMesh.volume_meshCell2D`,
  `CartesianMesh.interiorNodes2D`, `CartesianMesh.interiorNodes2D_finite`,
  `CartesianMesh.not_interiorNodes2D_finite_univ`.
* **Extended distance and ghost cells**:
  `CartesianMesh.pointSetEDist`, `CartesianMesh.pointSetEDist_empty`,
  `CartesianMesh.domainSliceX`, `CartesianMesh.domainSliceY`, `CartesianMesh.ghostCellsX`,
  `CartesianMesh.ghostCellsY`, `CartesianMesh.ghostCells`,
  `CartesianMesh.notMem_domain_of_mem_ghostCells`,
  `CartesianMesh.disjoint_ghostCells_interiorNodes2D`,
  `CartesianMesh.mem_ghostCellsX_iff_exists_step`,
  `CartesianMesh.mem_ghostCellsY_iff_exists_step`, `CartesianMesh.ghostCells_finite`.
* **Closest boundary point, normal-line orthogonality, and reflective frame**:
  `CartesianMesh.exists_closest_frontier_point`,
  `CartesianMesh.inner_deriv_sub_eq_zero_of_isLocalMin`,
  `CartesianMesh.inner_deriv_sub_eq_zero_of_isClosest`, `CartesianMesh.unitNormal2D`,
  `CartesianMesh.unitTangent2D`, `CartesianMesh.norm_unitNormal2D`,
  `CartesianMesh.norm_unitTangent2D`, `CartesianMesh.inner_unitNormal2D_unitTangent2D`,
  `CartesianMesh.tangent_add_normal_smul_eq`, `CartesianMesh.reflective_tangent_smul_eq`.
* **Outward integer rounding `E(x)`**:
  `CartesianMesh.outwardRound`, `CartesianMesh.sign_cast_outwardRound`,
  `CartesianMesh.isLeast_natAbs_outwardRound`, `CartesianMesh.natAbs_outwardRound_eq_sInf`,
  `CartesianMesh.abs_le_abs_cast_outwardRound`,
  `CartesianMesh.abs_cast_outwardRound_lt_abs_add_one`, `CartesianMesh.outwardRound_half_natCast`,
  `CartesianMesh.one_le_outwardRound_mul_div`.

## Source correspondence

`BMZ16a.tex` (`arXiv:2501.17103v1`):
* `\label{ss:fdweno}` (lines 156–173): `point2D`, `meshCoord`, `gridNode2D`, `meshCell2D`,
  `gridNode2D_mem_meshCell2D`, `iUnion_meshCell2D`, `volume_meshCell2D`, `interiorNodes2D`,
  `interiorNodes2D_finite`, `not_interiorNodes2D_finite_univ`.
* `\label{sml}` (lines 318–339): `pointSetEDist`, `pointSetEDist_empty`, `domainSliceX`,
  `domainSliceY`, `ghostCellsX`, `ghostCellsY`, `ghostCells`,
  `disjoint_ghostCells_interiorNodes2D`, `notMem_domain_of_mem_ghostCells`,
  `mem_ghostCellsX_iff_exists_step`, `mem_ghostCellsY_iff_exists_step`, `ghostCells_finite`.
* `\label{ss:nl}` (lines 340–390): `exists_closest_frontier_point`,
  `inner_deriv_sub_eq_zero_of_isClosest`, `unitNormal2D`, `unitTangent2D`,
  `tangent_add_normal_smul_eq`, `reflective_tangent_smul_eq`.
* `\label{sss:choice_nodes_nl}` (lines 428–432, 450–456, 657–660): `outwardRound`,
  `sign_cast_outwardRound`, `natAbs_outwardRound_eq_sInf`, `outwardRound_half_natCast`,
  `one_le_outwardRound_mul_div`.

## Formalization Notes

* Line 165: prints $[y_s - \frac{h_y}{2}, y_2 + \frac{h_y}{2}]$ with
  subscript $2$ for $s$ in the vertical cell interval; `meshCell2D` uses $y_s$ and
  `meshCell2D_literal_y2_typo_counterexample` refutes the literal formula at $s = 4$.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2501_17103.CartesianMesh

private lemma ext_fin2 {u w : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = w 0) (h1 : u 1 = w 1) :
    u = w := by ext i; fin_cases i; exacts [h0, h1]

private lemma abs_grid_diff (a h : ℝ) {r₁ r₂ : ℤ} (hh : 0 < h) :
    |(a + (r₁ : ℝ) * h) - (a + (r₂ : ℝ) * h)| = ((|r₁ - r₂| : ℤ) : ℝ) * h := by
  have hsub : (a + (r₁ : ℝ) * h) - (a + (r₂ : ℝ) * h) = ((r₁ - r₂ : ℤ) : ℝ) * h := by
    push_cast; ring
  rw [hsub, abs_mul, abs_of_pos hh, ← Int.cast_abs]

/-! ### 1. Cartesian Grid Nodes, Control Cells, and Computational Domain -/

section GridAndCells

/-- Planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)` (`p 0 = x`, `p 1 = y`). -/
def point2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
lemma point2D_def (x y : ℝ) : point2D x y = WithLp.toLp 2 ![x, y] := rfl
@[simp, grind =] lemma point2D_zero (x y : ℝ) : point2D x y 0 = x := rfl
@[simp, grind =] lemma point2D_one (x y : ℝ) : point2D x y 1 = y := rfl
@[simp, grind =] lemma point2D_coords (p : EuclideanSpace ℝ (Fin 2)) : point2D (p 0) (p 1) = p :=
  ext_fin2 rfl rfl
@[simp, grind =] lemma point2D_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    point2D x₁ y₁ = point2D x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congr_arg (· 0) h, congr_arg (· 1) h⟩, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

/-- One-dimensional uniform mesh coordinate `xBar + r * h` for `r : ℤ`. -/
def meshCoord (xBar h : ℝ) (r : ℤ) : ℝ := xBar + (r : ℝ) * h
lemma meshCoord_def (xBar h : ℝ) (r : ℤ) : meshCoord xBar h r = xBar + (r : ℝ) * h := rfl
@[simp, grind =] lemma meshCoord_apply (xBar h : ℝ) (r : ℤ) :
    meshCoord xBar h r = xBar + (r : ℝ) * h := rfl

/-- For `0 < h`, `meshCoord xBar h` is strictly increasing. -/
theorem strictMono_meshCoord (xBar : ℝ) {h : ℝ} (hh : 0 < h) : StrictMono (meshCoord xBar h) :=
  fun _ _ hr ↦ add_lt_add_right (mul_lt_mul_of_pos_right (Int.cast_lt.mpr hr) hh) xBar
/-- For `h ≠ 0`, `meshCoord xBar h` is injective. -/
theorem meshCoord_injective (xBar : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (meshCoord xBar h) :=
  fun _ _ heq ↦ Int.cast_injective (mul_right_cancel₀ hh (add_left_cancel heq))

/-- Two-dimensional Cartesian grid node `(xBar + r * hx, yBar + s * hy)` in `ℝ²`. -/
def gridNode2D (xBar yBar hx hy : ℝ) (r s : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  point2D (xBar + (r : ℝ) * hx) (yBar + (s : ℝ) * hy)
lemma gridNode2D_def (xBar yBar hx hy : ℝ) (r s : ℤ) :
    gridNode2D xBar yBar hx hy r s = point2D (xBar + (r : ℝ) * hx) (yBar + (s : ℝ) * hy) := rfl
@[simp, grind =] lemma gridNode2D_apply_zero (xBar yBar hx hy : ℝ) (r s : ℤ) :
    gridNode2D xBar yBar hx hy r s 0 = xBar + (r : ℝ) * hx := rfl
@[simp, grind =] lemma gridNode2D_apply_one (xBar yBar hx hy : ℝ) (r s : ℤ) :
    gridNode2D xBar yBar hx hy r s 1 = yBar + (s : ℝ) * hy := rfl

/-- When both mesh spacings `hx` and `hy` are nonzero, `gridNode2D` is injective in `(r, s)`. -/
theorem gridNode2D_injective {xBar yBar hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) {r₁ s₁ r₂ s₂ : ℤ}
    (h : gridNode2D xBar yBar hx hy r₁ s₁ = gridNode2D xBar yBar hx hy r₂ s₂) :
    r₁ = r₂ ∧ s₁ = s₂ :=
  ⟨meshCoord_injective xBar hhx (congr_arg (· 0) h),
    meshCoord_injective yBar hhy (congr_arg (· 1) h)⟩

/-- Closed control cell `[x_r - hx / 2, x_r + hx / 2] × [y_s - hy / 2, y_s + hy / 2]`. -/
def meshCell2D (xBar yBar hx hy : ℝ) (r s : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (meshCoord xBar hx r - hx / 2) (meshCoord xBar hx r + hx / 2) ∧
       p 1 ∈ Set.Icc (meshCoord yBar hy s - hy / 2) (meshCoord yBar hy s + hy / 2)}

lemma meshCell2D_def (xBar yBar hx hy : ℝ) (r s : ℤ) :
    meshCell2D xBar yBar hx hy r s =
      {p | p 0 ∈ Set.Icc (meshCoord xBar hx r - hx / 2) (meshCoord xBar hx r + hx / 2) ∧
           p 1 ∈ Set.Icc (meshCoord yBar hy s - hy / 2) (meshCoord yBar hy s + hy / 2)} := rfl

@[simp, grind =] lemma mem_meshCell2D_iff {xBar yBar hx hy : ℝ} {r s : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ meshCell2D xBar yBar hx hy r s ↔
      p 0 ∈ Set.Icc (meshCoord xBar hx r - hx / 2) (meshCoord xBar hx r + hx / 2) ∧
      p 1 ∈ Set.Icc (meshCoord yBar hy s - hy / 2) (meshCoord yBar hy s + hy / 2) := Iff.rfl

/-- For `0 < hx` and `0 < hy`, the cell center `(x_r, y_s)` belongs to its control cell. -/
theorem gridNode2D_mem_meshCell2D (xBar yBar : ℝ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (r s : ℤ) :
    gridNode2D xBar yBar hx hy r s ∈ meshCell2D xBar yBar hx hy r s := by
  simp only [mem_meshCell2D_iff, gridNode2D_apply_zero, gridNode2D_apply_one, meshCoord_apply,
    Set.mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Counterexample to the literal vertical interval `[y_s - hy / 2, y_2 + hy / 2]`: for `yBar = 0`,
`hy = 1`, and `s = 4`, the interval `[4 - 1/2, 2 + 1/2]` is empty and omits `y_4 = 4`. -/
theorem meshCell2D_literal_y2_typo_counterexample :
    (0 : ℝ) < 1 ∧
      meshCoord 0 1 4 ∉ Set.Icc (meshCoord 0 1 4 - (1 : ℝ) / 2) (meshCoord 0 1 2 + (1 : ℝ) / 2) ∧
      Set.Icc (meshCoord 0 1 4 - (1 : ℝ) / 2) (meshCoord 0 1 2 + (1 : ℝ) / 2) = ∅ := by
  refine ⟨zero_lt_one, ?_, Set.Icc_eq_empty_of_lt (by norm_num [meshCoord_apply])⟩
  simp only [Set.mem_Icc, meshCoord_apply]; norm_num

private lemma exists_meshCoord_dist_le (xBar t : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ r : ℤ, t ∈ Set.Icc (meshCoord xBar h r - h / 2) (meshCoord xBar h r + h / 2) := by
  refine ⟨⌊(t - xBar) / h + 1 / 2⌋, ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((t - xBar) / h + 1 / 2)) hh.le
  have h2 := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one ((t - xBar) / h + 1 / 2)).le hh.le
  rw [add_mul, div_mul_cancel₀ _ hh.ne'] at h1 h2
  simp only [meshCoord_apply, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩

/-- For `0 < hx` and `0 < hy`, the closed Cartesian control cells `meshCell2D` tile `ℝ²`. -/
theorem iUnion_meshCell2D (xBar yBar : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) :
    (⋃ (r : ℤ) (s : ℤ), meshCell2D xBar yBar hx hy r s) = Set.univ := by
  ext p
  obtain ⟨r, hr⟩ := exists_meshCoord_dist_le xBar (p 0) hhx
  obtain ⟨s, hs⟩ := exists_meshCoord_dist_le yBar (p 1) hhy
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, mem_meshCell2D_iff]; exact ⟨r, s, hr, hs⟩

/-- For `0 ≤ hx` and `0 ≤ hy`, `meshCell2D xBar yBar hx hy r s` has planar Lebesgue measure
`ENNReal.ofReal (hx * hy)` and real volume `hx * hy`. -/
theorem volume_meshCell2D (xBar yBar : ℝ) {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (r s : ℤ) :
    MeasureTheory.volume (meshCell2D xBar yBar hx hy r s) = ENNReal.ofReal (hx * hy) ∧
      MeasureTheory.volume.real (meshCell2D xBar yBar hx hy r s) = hx * hy := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 2)
  let I : Fin 2 → Set ℝ := fun k ↦
    if k = 0 then Set.Icc (meshCoord xBar hx r - hx / 2) (meshCoord xBar hx r + hx / 2)
    else Set.Icc (meshCoord yBar hy s - hy / 2) (meshCoord yBar hy s + hy / 2)
  have hmeas : MeasurableSet (Set.univ.pi I) :=
    MeasurableSet.univ_pi fun k ↦ by fin_cases k <;> simp [I, measurableSet_Icc]
  have hset : meshCell2D xBar yBar hx hy r s = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.univ.pi I := by
    ext p; simp [meshCell2D_def, I, Fin.forall_fin_two]
  have hvol : MeasureTheory.volume (meshCell2D xBar yBar hx hy r s) = ENNReal.ofReal (hx * hy) := by
    rw [hset, hmp.measure_preimage hmeas.nullMeasurableSet, MeasureTheory.volume_pi_pi,
      Fin.prod_univ_two]
    simp only [I, Fin.isValue, ↓reduceIte, one_ne_zero, Real.volume_Icc]
    have hdx : meshCoord xBar hx r + hx / 2 - (meshCoord xBar hx r - hx / 2) = hx := by ring
    have hdy : meshCoord yBar hy s + hy / 2 - (meshCoord yBar hy s - hy / 2) = hy := by ring
    rw [hdx, hdy, ← ENNReal.ofReal_mul hhx]
  exact ⟨hvol,
    by rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal (mul_nonneg hhx hhy)]⟩

/-- Interior computational domain `𝒟 = {(x_r, y_s) : r, s ∈ ℤ} ∩ Ω`. -/
def interiorNodes2D (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ r s : ℤ, p = gridNode2D xBar yBar hx hy r s ∧ p ∈ Ω}

lemma interiorNodes2D_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ) :
    interiorNodes2D Ω xBar yBar hx hy =
      {p | ∃ r s : ℤ, p = gridNode2D xBar yBar hx hy r s ∧ p ∈ Ω} := rfl

@[simp, grind =] lemma mem_interiorNodes2D_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ interiorNodes2D Ω xBar yBar hx hy ↔
      ∃ r s : ℤ, p = gridNode2D xBar yBar hx hy r s ∧ p ∈ Ω := Iff.rfl

lemma gridNode2D_mem_interiorNodes2D_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} {r s : ℤ} :
    gridNode2D xBar yBar hx hy r s ∈ interiorNodes2D Ω xBar yBar hx hy ↔
      gridNode2D xBar yBar hx hy r s ∈ Ω :=
  ⟨fun ⟨_, _, _, hmem⟩ ↦ hmem, fun hmem ↦ ⟨r, s, rfl, hmem⟩⟩

/-- Every interior computational node belongs to `Ω`. -/
theorem interiorNodes2D_subset_domain (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ) :
    interiorNodes2D Ω xBar yBar hx hy ⊆ Ω := fun _ ⟨_, _, _, hmem⟩ ↦ hmem

/-- Boundedness of `Ω` is sharp: on `Ω = Set.univ` with `0 < hx` and `0 < hy`, `interiorNodes2D`
is infinite. -/
theorem not_interiorNodes2D_finite_univ (xBar yBar : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) :
    ¬ (interiorNodes2D Set.univ xBar yBar hx hy).Finite := by
  have hinj : Function.Injective (fun rs : ℤ × ℤ ↦ gridNode2D xBar yBar hx hy rs.1 rs.2) :=
    fun ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h ↦
      Prod.ext (gridNode2D_injective hhx.ne' hhy.ne' h).1 (gridNode2D_injective hhx.ne' hhy.ne' h).2
  have hrange : Set.range (fun rs : ℤ × ℤ ↦ gridNode2D xBar yBar hx hy rs.1 rs.2) ⊆
      interiorNodes2D Set.univ xBar yBar hx hy := by
    rintro _ ⟨⟨r, s⟩, rfl⟩; exact ⟨r, s, rfl, trivial⟩
  exact ((Set.infinite_range_of_injective hinj).mono hrange).not_finite

end GridAndCells

/-! ### 2. Extended Point-to-Set Distance and Ghost Cells -/

section GhostCells

/-- Extended one-dimensional point-to-set distance `d(a, B) = inf {|b - a| : b ∈ B}` in `ENNReal`,
taking the value `⊤` when `B = ∅`. -/
noncomputable def pointSetEDist (a : ℝ) (B : Set ℝ) : ENNReal := ⨅ b ∈ B, ENNReal.ofReal |b - a|

lemma pointSetEDist_def (a : ℝ) (B : Set ℝ) :
    pointSetEDist a B = sInf ((fun b ↦ ENNReal.ofReal |b - a|) '' B) := by rw [sInf_image]; rfl

/-- By infimum convention in `ENNReal`, `d(a, ∅) = ⊤` (`+∞`). -/
@[simp, grind =] theorem pointSetEDist_empty (a : ℝ) : pointSetEDist a ∅ = ⊤ := by
  simp [pointSetEDist]

@[simp, grind =] lemma pointSetEDist_singleton (a b : ℝ) :
    pointSetEDist a {b} = ENNReal.ofReal |b - a| := by simp [pointSetEDist]

/-- `pointSetEDist a B` is bounded above by `|b - a|` for each `b ∈ B`. -/
theorem pointSetEDist_le_of_mem {a b : ℝ} {B : Set ℝ} (hb : b ∈ B) :
    pointSetEDist a B ≤ ENNReal.ofReal |b - a| := by
  rw [pointSetEDist_def]; exact sInf_le ⟨b, hb, rfl⟩

/-- If `a ∈ B`, then `pointSetEDist a B = 0`. -/
theorem pointSetEDist_eq_zero_of_mem {a : ℝ} {B : Set ℝ} (ha : a ∈ B) : pointSetEDist a B = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using pointSetEDist_le_of_mem (a := a) ha)

lemma le_pointSetEDist_iff {a : ℝ} {B : Set ℝ} {d : ENNReal} :
    d ≤ pointSetEDist a B ↔ ∀ b ∈ B, d ≤ ENNReal.ofReal |b - a| := by
  rw [pointSetEDist_def, le_sInf_iff]; simp

/-- First-coordinate projection `Π_x(𝒟 ∩ (ℝ × {y}))` of interior nodes at height `y`. -/
def domainSliceX (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy y : ℝ) : Set ℝ :=
  (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' (interiorNodes2D Ω xBar yBar hx hy ∩ {p | p 1 = y})

lemma domainSliceX_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy y : ℝ) :
    domainSliceX Ω xBar yBar hx hy y = (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ''
      (interiorNodes2D Ω xBar yBar hx hy ∩ {p | p 1 = y}) := rfl

@[simp, grind =] lemma mem_domainSliceX_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy y x : ℝ} : x ∈ domainSliceX Ω xBar yBar hx hy y ↔
      ∃ p ∈ interiorNodes2D Ω xBar yBar hx hy, p 1 = y ∧ p 0 = x := by
  simp only [domainSliceX, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

/-- Second-coordinate projection `Π_y(𝒟 ∩ ({x} × ℝ))` of interior nodes at abscissa `x`. -/
def domainSliceY (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy x : ℝ) : Set ℝ :=
  (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) '' (interiorNodes2D Ω xBar yBar hx hy ∩ {p | p 0 = x})

lemma domainSliceY_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy x : ℝ) :
    domainSliceY Ω xBar yBar hx hy x = (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) ''
      (interiorNodes2D Ω xBar yBar hx hy ∩ {p | p 0 = x}) := rfl

@[simp, grind =] lemma mem_domainSliceY_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy x y : ℝ} : y ∈ domainSliceY Ω xBar yBar hx hy x ↔
      ∃ p ∈ interiorNodes2D Ω xBar yBar hx hy, p 0 = x ∧ p 1 = y := by
  simp only [domainSliceY, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

private lemma domainSliceX_grid_eq (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (xBar yBar hx hy : ℝ) (s : ℤ) : domainSliceX Ω xBar yBar hx hy (yBar + (s : ℝ) * hy) =
      {x | ∃ r' : ℤ, x = xBar + (r' : ℝ) * hx ∧ gridNode2D xBar yBar hx hy r' s ∈ Ω} := by
  ext x; rw [mem_domainSliceX_iff, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨r', s', rfl, hpΩ⟩, hp1, rfl⟩
    have hpeq : gridNode2D xBar yBar hx hy r' s' = gridNode2D xBar yBar hx hy r' s :=
      ext_fin2 rfl hp1
    exact ⟨r', rfl, hpeq ▸ hpΩ⟩
  · rintro ⟨r', rfl, hr'⟩; exact ⟨gridNode2D xBar yBar hx hy r' s, ⟨r', s, rfl, hr'⟩, rfl, rfl⟩

private lemma domainSliceY_grid_eq (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (xBar yBar hx hy : ℝ) (r : ℤ) : domainSliceY Ω xBar yBar hx hy (xBar + (r : ℝ) * hx) =
      {y | ∃ s' : ℤ, y = yBar + (s' : ℝ) * hy ∧ gridNode2D xBar yBar hx hy r s' ∈ Ω} := by
  ext y; rw [mem_domainSliceY_iff, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨r', s', rfl, hpΩ⟩, hp0, rfl⟩
    have hpeq : gridNode2D xBar yBar hx hy r' s' = gridNode2D xBar yBar hx hy r s' :=
      ext_fin2 hp0 rfl
    exact ⟨s', rfl, hpeq ▸ hpΩ⟩
  · rintro ⟨s', rfl, hs'⟩; exact ⟨gridNode2D xBar yBar hx hy r s', ⟨r, s', rfl, hs'⟩, rfl, rfl⟩

/-- Horizontal ghost-cell centers `𝒢𝒞_x`: grid points `(x_r, y_s)` whose `x`-distance to the
horizontal interior slice at `y_s` lies in `(0, k * hx]`. -/
def ghostCellsX (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) := {q | ∃ r s : ℤ, q = gridNode2D xBar yBar hx hy r s ∧
    0 < pointSetEDist (xBar + (r : ℝ) * hx)
      (domainSliceX Ω xBar yBar hx hy (yBar + (s : ℝ) * hy)) ∧
    pointSetEDist (xBar + (r : ℝ) * hx)
      (domainSliceX Ω xBar yBar hx hy (yBar + (s : ℝ) * hy)) ≤ ENNReal.ofReal ((k : ℝ) * hx)}

lemma ghostCellsX_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ) (k : ℕ) :
    ghostCellsX Ω xBar yBar hx hy k = {q | ∃ r s : ℤ, q = gridNode2D xBar yBar hx hy r s ∧
      0 < pointSetEDist (xBar + (r : ℝ) * hx)
        (domainSliceX Ω xBar yBar hx hy (yBar + (s : ℝ) * hy)) ∧
      pointSetEDist (xBar + (r : ℝ) * hx)
        (domainSliceX Ω xBar yBar hx hy (yBar + (s : ℝ) * hy)) ≤
        ENNReal.ofReal ((k : ℝ) * hx)} := rfl

@[simp, grind =] lemma gridNode2D_mem_ghostCellsX_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} {k : ℕ} {r s : ℤ} :
    gridNode2D xBar yBar hx hy r s ∈ ghostCellsX Ω xBar yBar hx hy k ↔
      0 < pointSetEDist (xBar + (r : ℝ) * hx)
        (domainSliceX Ω xBar yBar hx hy (yBar + (s : ℝ) * hy)) ∧
      pointSetEDist (xBar + (r : ℝ) * hx)
        (domainSliceX Ω xBar yBar hx hy (yBar + (s : ℝ) * hy)) ≤ ENNReal.ofReal ((k : ℝ) * hx) := by
  refine ⟨fun ⟨r', s', heq, hpos, hle⟩ ↦ ?_, fun ⟨hpos, hle⟩ ↦ ⟨r, s, rfl, hpos, hle⟩⟩
  rw [show xBar + (r : ℝ) * hx = xBar + (r' : ℝ) * hx from congr_arg (· 0) heq,
    show yBar + (s : ℝ) * hy = yBar + (s' : ℝ) * hy from congr_arg (· 1) heq]
  exact ⟨hpos, hle⟩

/-- Vertical ghost-cell centers `𝒢𝒞_y`: grid points `(x_r, y_s)` whose `y`-distance to the
vertical interior slice at `x_r` lies in `(0, k * hy]`. -/
def ghostCellsY (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) := {q | ∃ r s : ℤ, q = gridNode2D xBar yBar hx hy r s ∧
    0 < pointSetEDist (yBar + (s : ℝ) * hy)
      (domainSliceY Ω xBar yBar hx hy (xBar + (r : ℝ) * hx)) ∧
    pointSetEDist (yBar + (s : ℝ) * hy)
      (domainSliceY Ω xBar yBar hx hy (xBar + (r : ℝ) * hx)) ≤ ENNReal.ofReal ((k : ℝ) * hy)}

lemma ghostCellsY_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ) (k : ℕ) :
    ghostCellsY Ω xBar yBar hx hy k = {q | ∃ r s : ℤ, q = gridNode2D xBar yBar hx hy r s ∧
      0 < pointSetEDist (yBar + (s : ℝ) * hy)
        (domainSliceY Ω xBar yBar hx hy (xBar + (r : ℝ) * hx)) ∧
      pointSetEDist (yBar + (s : ℝ) * hy)
        (domainSliceY Ω xBar yBar hx hy (xBar + (r : ℝ) * hx)) ≤
        ENNReal.ofReal ((k : ℝ) * hy)} := rfl

@[simp, grind =] lemma gridNode2D_mem_ghostCellsY_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} {k : ℕ} {r s : ℤ} :
    gridNode2D xBar yBar hx hy r s ∈ ghostCellsY Ω xBar yBar hx hy k ↔
      0 < pointSetEDist (yBar + (s : ℝ) * hy)
        (domainSliceY Ω xBar yBar hx hy (xBar + (r : ℝ) * hx)) ∧
      pointSetEDist (yBar + (s : ℝ) * hy)
        (domainSliceY Ω xBar yBar hx hy (xBar + (r : ℝ) * hx)) ≤ ENNReal.ofReal ((k : ℝ) * hy) := by
  refine ⟨fun ⟨r', s', heq, hpos, hle⟩ ↦ ?_, fun ⟨hpos, hle⟩ ↦ ⟨r, s, rfl, hpos, hle⟩⟩
  rw [show xBar + (r : ℝ) * hx = xBar + (r' : ℝ) * hx from congr_arg (· 0) heq,
    show yBar + (s : ℝ) * hy = yBar + (s' : ℝ) * hy from congr_arg (· 1) heq]
  exact ⟨hpos, hle⟩

/-- Full ghost-cell layer `𝒢𝒞 = 𝒢𝒞_x ∪ 𝒢𝒞_y` of width `k` around `𝒟`. -/
def ghostCells (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ghostCellsX Ω xBar yBar hx hy k ∪ ghostCellsY Ω xBar yBar hx hy k

lemma ghostCells_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ) (k : ℕ) :
    ghostCells Ω xBar yBar hx hy k =
      ghostCellsX Ω xBar yBar hx hy k ∪ ghostCellsY Ω xBar yBar hx hy k := rfl

@[simp, grind =] lemma mem_ghostCells_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} {k : ℕ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ ghostCells Ω xBar yBar hx hy k ↔
      q ∈ ghostCellsX Ω xBar yBar hx hy k ∨ q ∈ ghostCellsY Ω xBar yBar hx hy k := Iff.rfl

/-- Every horizontal ghost cell lies outside `Ω`. -/
theorem notMem_domain_of_mem_ghostCellsX {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} {k : ℕ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ ghostCellsX Ω xBar yBar hx hy k) : q ∉ Ω := by
  rcases hq with ⟨r, s, rfl, hpos, _⟩; intro hΩ
  have hmem : xBar + (r : ℝ) * hx ∈ domainSliceX Ω xBar yBar hx hy (yBar + (s : ℝ) * hy) := by
    rw [domainSliceX_grid_eq]; exact ⟨r, rfl, hΩ⟩
  exact hpos.ne' (pointSetEDist_eq_zero_of_mem hmem)

/-- Every vertical ghost cell lies outside `Ω`. -/
theorem notMem_domain_of_mem_ghostCellsY {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} {k : ℕ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ ghostCellsY Ω xBar yBar hx hy k) : q ∉ Ω := by
  rcases hq with ⟨r, s, rfl, hpos, _⟩; intro hΩ
  have hmem : yBar + (s : ℝ) * hy ∈ domainSliceY Ω xBar yBar hx hy (xBar + (r : ℝ) * hx) := by
    rw [domainSliceY_grid_eq]; exact ⟨s, rfl, hΩ⟩
  exact hpos.ne' (pointSetEDist_eq_zero_of_mem hmem)

/-- Every ghost cell in `𝒢𝒞 = 𝒢𝒞_x ∪ 𝒢𝒞_y` lies outside `Ω`. -/
theorem notMem_domain_of_mem_ghostCells {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} {k : ℕ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ ghostCells Ω xBar yBar hx hy k) : q ∉ Ω :=
  hq.elim notMem_domain_of_mem_ghostCellsX notMem_domain_of_mem_ghostCellsY

/-- The ghost-cell layer `𝒢𝒞` is disjoint from the interior computational domain `𝒟`. -/
theorem disjoint_ghostCells_interiorNodes2D (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (xBar yBar hx hy : ℝ) (k : ℕ) :
    Disjoint (ghostCells Ω xBar yBar hx hy k) (interiorNodes2D Ω xBar yBar hx hy) :=
  Set.disjoint_left.mpr fun _ hgc hint ↦
    notMem_domain_of_mem_ghostCells hgc (interiorNodes2D_subset_domain Ω xBar yBar hx hy hint)

private lemma edist_lattice_slice_iff {a h : ℝ} (hh : 0 < h) {k : ℕ} {idx : ℤ} {P : ℤ → Prop} :
    (0 < pointSetEDist (a + (idx : ℝ) * h) {x | ∃ j : ℤ, x = a + (j : ℝ) * h ∧ P j} ∧
      pointSetEDist (a + (idx : ℝ) * h) {x | ∃ j : ℤ, x = a + (j : ℝ) * h ∧ P j} ≤
        ENNReal.ofReal ((k : ℝ) * h)) ↔
      ¬ P idx ∧ ∃ j : ℤ, 1 ≤ |j - idx| ∧ |j - idx| ≤ (k : ℤ) ∧ P j := by
  constructor
  · rintro ⟨hpos, hle⟩
    have hnot : ¬ P idx := fun hp ↦ hpos.ne' (pointSetEDist_eq_zero_of_mem ⟨idx, rfl, hp⟩)
    refine ⟨hnot, ?_⟩; by_contra! hno
    have hlb : ENNReal.ofReal (((k : ℝ) + 1) * h) ≤
        pointSetEDist (a + (idx : ℝ) * h) {x | ∃ j : ℤ, x = a + (j : ℝ) * h ∧ P j} := by
      rw [le_pointSetEDist_iff]; rintro _ ⟨j, rfl, hjP⟩
      have h1 : (1 : ℤ) ≤ |j - idx| := Int.one_le_abs (sub_ne_zero.mpr fun heq ↦ hnot (heq ▸ hjP))
      have hk1 : (k : ℤ) + 1 ≤ |j - idx| := by by_contra! hlt; exact hno j h1 (by omega) hjP
      rw [abs_grid_diff a h hh]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) hh.le)
    have hreal_le : ((k : ℝ) + 1) * h ≤ (k : ℝ) * h :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg k) hh.le)).mp (hlb.trans hle)
    linarith
  · rintro ⟨hnot, j, -, hjk, hjP⟩
    refine ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hh) (le_pointSetEDist_iff.mpr ?_), ?_⟩
    · rintro _ ⟨j', rfl, hj'P⟩
      have h1 : (1 : ℤ) ≤ |j' - idx| := Int.one_le_abs (sub_ne_zero.mpr fun heq ↦ hnot (heq ▸ hj'P))
      rw [abs_grid_diff a h hh]
      exact ENNReal.ofReal_le_ofReal (by
        simpa using mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ (|j' - idx| : ℤ) by exact_mod_cast h1) hh.le)
    · have hjmem : a + (j : ℝ) * h ∈ {x | ∃ j' : ℤ, x = a + (j' : ℝ) * h ∧ P j'} := ⟨j, rfl, hjP⟩
      refine (pointSetEDist_le_of_mem hjmem).trans ?_; rw [abs_grid_diff a h hh]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hh.le)

/-- Discrete grid-step characterization of `ghostCellsX`: for `0 < hx`, `(x_r, y_s) ∈ 𝒢𝒞_x` iff
`(x_r, y_s) ∉ Ω` and some `(x_{r'}, y_s) ∈ Ω` satisfies `1 ≤ |r' - r| ≤ k`. -/
theorem mem_ghostCellsX_iff_exists_step {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} (hhx : 0 < hx) {k : ℕ} {r s : ℤ} :
    gridNode2D xBar yBar hx hy r s ∈ ghostCellsX Ω xBar yBar hx hy k ↔
      gridNode2D xBar yBar hx hy r s ∉ Ω ∧
        ∃ r' : ℤ, 1 ≤ |r' - r| ∧ |r' - r| ≤ (k : ℤ) ∧ gridNode2D xBar yBar hx hy r' s ∈ Ω := by
  rw [gridNode2D_mem_ghostCellsX_iff, domainSliceX_grid_eq]; exact edist_lattice_slice_iff hhx

/-- Discrete grid-step characterization of `ghostCellsY`: for `0 < hy`, `(x_r, y_s) ∈ 𝒢𝒞_y` iff
`(x_r, y_s) ∉ Ω` and some `(x_r, y_{s'}) ∈ Ω` satisfies `1 ≤ |s' - s| ≤ k`. -/
theorem mem_ghostCellsY_iff_exists_step {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} (hhy : 0 < hy) {k : ℕ} {r s : ℤ} :
    gridNode2D xBar yBar hx hy r s ∈ ghostCellsY Ω xBar yBar hx hy k ↔
      gridNode2D xBar yBar hx hy r s ∉ Ω ∧
        ∃ s' : ℤ, 1 ≤ |s' - s| ∧ |s' - s| ≤ (k : ℤ) ∧ gridNode2D xBar yBar hx hy r s' ∈ Ω := by
  rw [gridNode2D_mem_ghostCellsY_iff, domainSliceY_grid_eq]; exact edist_lattice_slice_iff hhy

private lemma finite_index_pairs_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded Ω) (xBar yBar : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) :
    {rs : ℤ × ℤ | gridNode2D xBar yBar hx hy rs.1 rs.2 ∈ Ω}.Finite := by
  rcases hbdd.exists_pos_norm_le with ⟨M, _, hM⟩
  refine ((Set.finite_Icc ⌊(-M - xBar) / hx⌋ ⌈(M - xBar) / hx⌉).prod
    (Set.finite_Icc ⌊(-M - yBar) / hy⌋ ⌈(M - yBar) / hy⌉)).subset fun ⟨r, s⟩ hrs ↦ ?_
  have hnorm : ‖gridNode2D xBar yBar hx hy r s‖ ≤ M := hM _ hrs
  rcases abs_le.mp ((PiLp.norm_apply_le (gridNode2D xBar yBar hx hy r s) 0).trans hnorm) with
    ⟨h0l, h0u⟩
  rcases abs_le.mp ((PiLp.norm_apply_le (gridNode2D xBar yBar hx hy r s) 1).trans hnorm) with
    ⟨h1l, h1u⟩
  simp only [gridNode2D_apply_zero, gridNode2D_apply_one] at h0l h0u h1l h1u
  exact ⟨⟨Int.cast_le.mp ((Int.floor_le _).trans ((div_le_iff₀ hhx).mpr (by linarith))),
    Int.cast_le.mp (((le_div_iff₀ hhx).mpr (by linarith)).trans (Int.le_ceil _))⟩,
    ⟨Int.cast_le.mp ((Int.floor_le _).trans ((div_le_iff₀ hhy).mpr (by linarith))),
      Int.cast_le.mp (((le_div_iff₀ hhy).mpr (by linarith)).trans (Int.le_ceil _))⟩⟩

/-- When `Ω` is bounded and `0 < hx`, `0 < hy`, the interior computational domain `𝒟` is finite. -/
theorem interiorNodes2D_finite {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded Ω) {xBar yBar hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) :
    (interiorNodes2D Ω xBar yBar hx hy).Finite := by
  refine ((finite_index_pairs_of_isBounded hbdd xBar yBar hhx hhy).image
    (fun rs : ℤ × ℤ ↦ gridNode2D xBar yBar hx hy rs.1 rs.2)).subset ?_
  rintro _ ⟨r, s, rfl, hp⟩; exact ⟨(r, s), hp, rfl⟩

/-- When `Ω` is bounded and `0 < hx`, `0 < hy`, the ghost-cell layer `𝒢𝒞 = 𝒢𝒞_x ∪ 𝒢𝒞_y` is
finite. -/
theorem ghostCells_finite {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded Ω) {xBar yBar hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (k : ℕ) :
    (ghostCells Ω xBar yBar hx hy k).Finite := by
  have hIfin := finite_index_pairs_of_isBounded hbdd xBar yBar hhx hhy
  have hX : (ghostCellsX Ω xBar yBar hx hy k).Finite := by
    refine ((hIfin.prod (Set.finite_Icc (-(k : ℤ)) (k : ℤ))).image
      (fun p : (ℤ × ℤ) × ℤ ↦ gridNode2D xBar yBar hx hy (p.1.1 - p.2) p.1.2)).subset ?_
    rintro _ ⟨r, s, rfl, hpos, hle⟩
    rcases (mem_ghostCellsX_iff_exists_step hhx).mp ⟨r, s, rfl, hpos, hle⟩ with ⟨_, r', _, hr'k, hΩ⟩
    exact ⟨((r', s), r' - r), ⟨hΩ, abs_le.mp hr'k⟩, by simp⟩
  have hY : (ghostCellsY Ω xBar yBar hx hy k).Finite := by
    refine ((hIfin.prod (Set.finite_Icc (-(k : ℤ)) (k : ℤ))).image
      (fun p : (ℤ × ℤ) × ℤ ↦ gridNode2D xBar yBar hx hy p.1.1 (p.1.2 - p.2))).subset ?_
    rintro _ ⟨r, s, rfl, hpos, hle⟩
    rcases (mem_ghostCellsY_iff_exists_step hhy).mp ⟨r, s, rfl, hpos, hle⟩ with ⟨_, s', _, hs'k, hΩ⟩
    exact ⟨((r, s'), s' - s), ⟨hΩ, abs_le.mp hs'k⟩, by simp⟩
  exact hX.union hY

end GhostCells

/-! ### 3. Closest Boundary Point, Normal-Line Orthogonality, and Reflective Frame -/

section NormalLinesAndFrame

/-- Derivative of half the squared Euclidean distance `t ↦ (1 / 2) * ‖α t - cStar‖ ^ 2` along a
differentiable planar curve `α`. -/
theorem hasDerivAt_half_norm_sub_sq_inner {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {cStar : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hα : DifferentiableAt ℝ α s) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ‖α t - cStar‖ ^ 2) (inner ℝ (deriv α s) (α s - cStar)) s := by
  have hsub : HasDerivAt (fun t ↦ α t - cStar) (deriv α s) s := hα.hasDerivAt.sub_const cStar
  have heq : (fun t ↦ (1 / 2 : ℝ) * ‖α t - cStar‖ ^ 2) =
      fun t ↦ (1 / 2 : ℝ) * inner ℝ (α t - cStar) (α t - cStar) := by
    ext t; rw [real_inner_self_eq_norm_sq]
  rw [heq]; convert HasDerivAt.const_mul (1 / 2 : ℝ) (hsub.inner ℝ hsub) using 1
  rw [real_inner_comm (α s - cStar) (deriv α s)]; ring

/-- For a nonempty proper bounded domain `Ω ⊆ ℝ²`, `frontier Ω` is nonempty and compact, and
every `cStar` admits a closest boundary point `p ∈ frontier Ω`. -/
theorem exists_closest_frontier_point {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : Ω.Nonempty) (huniv : Ω ≠ Set.univ) (hbdd : Bornology.IsBounded Ω) :
    (frontier Ω).Nonempty ∧ IsCompact (frontier Ω) ∧
      ∀ cStar : EuclideanSpace ℝ (Fin 2),
        ∃ p ∈ frontier Ω, ∀ p' ∈ frontier Ω, ‖cStar - p‖ ≤ ‖cStar - p'‖ := by
  have hfr_ne : (frontier Ω).Nonempty := nonempty_frontier_iff.mpr ⟨hne, huniv⟩
  have hfr_comp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hbdd.closure.subset frontier_subset_closure)
  exact ⟨hfr_ne, hfr_comp, fun cStar ↦ hfr_comp.exists_isMinOn hfr_ne
    (continuous_const.sub continuous_id).norm.continuousOn⟩

/-- If `s₀` locally minimizes `s ↦ ‖cStar - α s‖` along `α` differentiable at `s₀`, then
`α s₀ - cStar` is orthogonal to `deriv α s₀`. -/
theorem inner_deriv_sub_eq_zero_of_isLocalMin {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {cStar : EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ} (hα : DifferentiableAt ℝ α s₀)
    (hmin : IsLocalMin (fun s ↦ ‖cStar - α s‖) s₀) : inner ℝ (deriv α s₀) (α s₀ - cStar) = 0 := by
  have hsq : IsLocalMin (fun s ↦ (1 / 2 : ℝ) * ‖α s - cStar‖ ^ 2) s₀ :=
    hmin.mono fun s hs ↦ by
      dsimp only at hs ⊢; rw [norm_sub_rev cStar (α s₀), norm_sub_rev cStar (α s)] at hs
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) (by positivity)
  exact hsq.hasDerivAt_eq_zero (hasDerivAt_half_norm_sub_sq_inner hα)

/-- Normal-line orthogonality at a closest boundary point `α s₀ ∈ frontier Ω`. -/
theorem inner_deriv_sub_eq_zero_of_isClosest {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} {cStar : EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hα : DifferentiableAt ℝ α s₀) (hmem : ∀ᶠ s in nhds s₀, α s ∈ frontier Ω)
    (hclosest : ∀ p' ∈ frontier Ω, ‖cStar - α s₀‖ ≤ ‖cStar - p'‖) :
    inner ℝ (deriv α s₀) (α s₀ - cStar) = 0 :=
  inner_deriv_sub_eq_zero_of_isLocalMin hα (hmem.mono fun s hs ↦ hclosest (α s) hs)

/-- Unit boundary-normal vector `(‖cStar - p‖)⁻¹ • (cStar - p)`. -/
noncomputable def unitNormal2D (cStar p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖cStar - p‖)⁻¹ • (cStar - p)

lemma unitNormal2D_def (cStar p : EuclideanSpace ℝ (Fin 2)) :
    unitNormal2D cStar p = (‖cStar - p‖)⁻¹ • (cStar - p) := rfl

@[simp, grind =] lemma unitNormal2D_apply (cStar p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    unitNormal2D cStar p i = (‖cStar - p‖)⁻¹ * (cStar i - p i) := rfl

/-- Counterclockwise unit boundary-tangent vector `(-n_1, n_0)` orthogonal to `unitNormal2D`. -/
noncomputable def unitTangent2D (cStar p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  point2D (-unitNormal2D cStar p 1) (unitNormal2D cStar p 0)

lemma unitTangent2D_def (cStar p : EuclideanSpace ℝ (Fin 2)) :
    unitTangent2D cStar p = point2D (-unitNormal2D cStar p 1) (unitNormal2D cStar p 0) := rfl

@[simp, grind =] lemma unitTangent2D_apply_zero (cStar p : EuclideanSpace ℝ (Fin 2)) :
    unitTangent2D cStar p 0 = -unitNormal2D cStar p 1 := rfl
@[simp, grind =] lemma unitTangent2D_apply_one (cStar p : EuclideanSpace ℝ (Fin 2)) :
    unitTangent2D cStar p 1 = unitNormal2D cStar p 0 := rfl

private lemma euclidean2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euclidean2_inner (u w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- For `cStar ≠ p`, `unitNormal2D cStar p` has unit norm. -/
theorem norm_unitNormal2D {cStar p : EuclideanSpace ℝ (Fin 2)} (hne : cStar ≠ p) :
    ‖unitNormal2D cStar p‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hne)

/-- For `cStar ≠ p`, `unitTangent2D cStar p` has unit norm. -/
theorem norm_unitTangent2D {cStar p : EuclideanSpace ℝ (Fin 2)} (hne : cStar ≠ p) :
    ‖unitTangent2D cStar p‖ = 1 := by
  have hn : unitNormal2D cStar p 0 ^ 2 + unitNormal2D cStar p 1 ^ 2 = 1 := by
    rw [← euclidean2_norm_sq, norm_unitNormal2D hne, one_pow]
  have hsq : ‖unitTangent2D cStar p‖ ^ 2 = 1 ^ 2 := by
    rw [euclidean2_norm_sq, unitTangent2D_apply_zero, unitTangent2D_apply_one]
    linear_combination hn
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `unitNormal2D` and `unitTangent2D` are orthogonal. -/
@[simp] theorem inner_unitNormal2D_unitTangent2D (cStar p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (unitNormal2D cStar p) (unitTangent2D cStar p) = 0 := by
  rw [euclidean2_inner, unitTangent2D_apply_zero, unitTangent2D_apply_one]; ring

@[simp] lemma inner_unitTangent2D_unitNormal2D (cStar p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (unitTangent2D cStar p) (unitNormal2D cStar p) = 0 := by
  rw [real_inner_comm, inner_unitNormal2D_unitTangent2D]

/-- Orthonormal frame reconstruction `(⟪v, t⟫) • t + (⟪v, n⟫) • n = v` for `cStar ≠ p`. -/
theorem tangent_add_normal_smul_eq {cStar p : EuclideanSpace ℝ (Fin 2)} (hne : cStar ≠ p)
    (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (unitTangent2D cStar p) • unitTangent2D cStar p +
      inner ℝ v (unitNormal2D cStar p) • unitNormal2D cStar p = v := by
  have hn : unitNormal2D cStar p 0 ^ 2 + unitNormal2D cStar p 1 ^ 2 = 1 := by
    rw [← euclidean2_norm_sq, norm_unitNormal2D hne, one_pow]
  apply ext_fin2 <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclidean2_inner,
      unitTangent2D_apply_zero, unitTangent2D_apply_one]
  · linear_combination v 0 * hn
  · linear_combination v 1 * hn

/-- Parseval norm identity `‖v‖ ^ 2 = ⟪v, t⟫ ^ 2 + ⟪v, n⟫ ^ 2` in the boundary frame for
`cStar ≠ p`. -/
theorem norm_sq_eq_tangent_sq_add_normal_sq {cStar p : EuclideanSpace ℝ (Fin 2)} (hne : cStar ≠ p)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = inner ℝ v (unitTangent2D cStar p) ^ 2 + inner ℝ v (unitNormal2D cStar p) ^ 2 := by
  have hn : unitNormal2D cStar p 0 ^ 2 + unitNormal2D cStar p 1 ^ 2 = 1 := by
    rw [← euclidean2_norm_sq, norm_unitNormal2D hne, one_pow]
  rw [euclidean2_norm_sq, euclidean2_inner, euclidean2_inner, unitTangent2D_apply_zero,
    unitTangent2D_apply_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * hn.symm

/-- Reflective slip boundary reconstruction: when `cStar ≠ p` and `⟪v, n⟫ = 0`, `v` equals its
tangential projection `(⟪v, t⟫) • t`. -/
theorem reflective_tangent_smul_eq {cStar p v : EuclideanSpace ℝ (Fin 2)} (hne : cStar ≠ p)
    (hvn : inner ℝ v (unitNormal2D cStar p) = 0) :
    inner ℝ v (unitTangent2D cStar p) • unitTangent2D cStar p = v := by
  simpa [hvn] using tangent_add_normal_smul_eq hne v

@[simp] lemma inner_smul_unitTangent2D_unitNormal2D (cStar p : EuclideanSpace ℝ (Fin 2)) (vt : ℝ) :
    inner ℝ (vt • unitTangent2D cStar p) (unitNormal2D cStar p) = 0 := by
  rw [inner_smul_left, RCLike.conj_to_real, inner_unitTangent2D_unitNormal2D, mul_zero]

/-- Recovering the scalar tangential component `vt` from a reflective boundary vector `vt • t`. -/
theorem inner_smul_unitTangent2D_self {cStar p : EuclideanSpace ℝ (Fin 2)} (hne : cStar ≠ p)
    (vt : ℝ) : inner ℝ (vt • unitTangent2D cStar p) (unitTangent2D cStar p) = vt := by
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_unitTangent2D hne,
    one_pow, mul_one]

end NormalLinesAndFrame

/-! ### 4. Outward Integer Rounding `E(x)` -/

section OutwardRounding

/-- Integer rounding away from zero (`E(x)`): rounds `x ≥ 0` to `⌈x⌉₊` and `x < 0` to `-⌈-x⌉₊`. -/
noncomputable def outwardRound (x : ℝ) : ℤ := if 0 ≤ x then (⌈x⌉₊ : ℤ) else -(⌈-x⌉₊ : ℤ)
lemma outwardRound_def (x : ℝ) :
    outwardRound x = if 0 ≤ x then (⌈x⌉₊ : ℤ) else -(⌈-x⌉₊ : ℤ) := rfl

/-- For `0 ≤ x`, `outwardRound x = (⌈x⌉₊ : ℤ)`. -/
theorem outwardRound_of_nonneg {x : ℝ} (hx : 0 ≤ x) : outwardRound x = (⌈x⌉₊ : ℤ) := by
  simp [outwardRound, hx]

/-- For `x < 0`, `outwardRound x = -(⌈-x⌉₊ : ℤ)`. -/
theorem outwardRound_of_neg {x : ℝ} (hx : x < 0) : outwardRound x = -(⌈-x⌉₊ : ℤ) := by
  have hnot : ¬ 0 ≤ x := not_le.mpr hx; simp [outwardRound, hnot]

@[simp, grind =] lemma outwardRound_zero : outwardRound 0 = 0 := by simp [outwardRound]

/-- Outward rounding is odd: `E(-x) = -E(x)`. -/
@[simp] theorem outwardRound_neg (x : ℝ) : outwardRound (-x) = -outwardRound x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [outwardRound_of_neg hx, outwardRound_of_nonneg (by linarith), neg_neg]
  · simp
  · rw [outwardRound_of_nonneg hx.le, outwardRound_of_neg (by linarith), neg_neg]

@[simp] lemma outwardRound_natCast (n : ℕ) : outwardRound (n : ℝ) = (n : ℤ) := by
  rw [outwardRound_of_nonneg (Nat.cast_nonneg n), Nat.ceil_natCast]

/-- Outward rounding fixes every integer: `E(m) = m`. -/
@[simp] theorem outwardRound_intCast (m : ℤ) : outwardRound (m : ℝ) = m := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm; exact outwardRound_natCast m
  · have hneg : 0 ≤ -m := by omega
    lift -m to ℕ using hneg with n hn
    rw [show m = -(n : ℤ) by omega, Int.cast_neg, Int.cast_natCast, outwardRound_neg,
      outwardRound_natCast]

@[simp] lemma natAbs_outwardRound (x : ℝ) : (outwardRound x).natAbs = ⌈|x|⌉₊ := by
  by_cases hx : 0 ≤ x
  · rw [outwardRound_of_nonneg hx, abs_of_nonneg hx, Int.natAbs_natCast]
  · push Not at hx; rw [outwardRound_of_neg hx, abs_of_neg hx, Int.natAbs_neg, Int.natAbs_natCast]
private lemma abs_cast_outwardRound (x : ℝ) : |(outwardRound x : ℝ)| = (⌈|x|⌉₊ : ℝ) := by
  by_cases hx : 0 ≤ x
  · rw [outwardRound_of_nonneg hx, abs_of_nonneg hx, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)]
  · push Not at hx; rw [outwardRound_of_neg hx, abs_of_neg hx, Int.cast_neg, Int.cast_natCast,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Outward magnitude lower bound `|x| ≤ |E(x)|`. -/
theorem abs_le_abs_cast_outwardRound (x : ℝ) : |x| ≤ |(outwardRound x : ℝ)| := by
  rw [abs_cast_outwardRound]; exact Nat.le_ceil |x|
/-- Strict outward magnitude upper bound `|E(x)| < |x| + 1`. -/
theorem abs_cast_outwardRound_lt_abs_add_one (x : ℝ) : |(outwardRound x : ℝ)| < |x| + 1 := by
  rw [abs_cast_outwardRound]; exact Nat.ceil_lt_add_one (abs_nonneg x)
@[simp] lemma outwardRound_eq_zero_iff {x : ℝ} : outwardRound x = 0 ↔ x = 0 :=
  ⟨fun h ↦ abs_nonpos_iff.mp (by simpa [h] using abs_le_abs_cast_outwardRound x),
    fun h ↦ h ▸ outwardRound_zero⟩
/-- Nonzero reals round to nonzero integers: `x ≠ 0 → E(x) ≠ 0`. -/
theorem outwardRound_ne_zero {x : ℝ} (hx : x ≠ 0) : outwardRound x ≠ 0 :=
  outwardRound_eq_zero_iff.not.mpr hx

lemma outwardRound_pos_iff {x : ℝ} : 0 < outwardRound x ↔ 0 < x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hx; push Not at hx; rcases hx.lt_or_eq with hlt | rfl
    · rw [outwardRound_of_neg hlt] at h; omega
    · simp at h
  · rw [outwardRound_of_nonneg hx.le]; exact Int.natCast_pos.mpr (Nat.ceil_pos.mpr hx)
lemma outwardRound_neg_iff {x : ℝ} : outwardRound x < 0 ↔ x < 0 := by
  rw [← neg_pos, ← outwardRound_neg, outwardRound_pos_iff, neg_pos]

/-- First defining property of `E(x)`: `Real.sign (E(x)) = Real.sign x`. -/
@[simp] theorem sign_cast_outwardRound (x : ℝ) : Real.sign (outwardRound x : ℝ) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (Int.cast_lt_zero.mpr (outwardRound_neg_iff.mpr hx)), Real.sign_of_neg hx]
  · simp
  · rw [Real.sign_of_pos (Int.cast_pos.mpr (outwardRound_pos_iff.mpr hx)), Real.sign_of_pos hx]

/-- `{n : ℕ | |x| ≤ n}` is nonempty for every `x : ℝ`. -/
theorem nonempty_nat_ge_abs (x : ℝ) : {n : ℕ | |x| ≤ (n : ℝ)}.Nonempty := ⟨⌈|x|⌉₊, Nat.le_ceil |x|⟩

/-- `(outwardRound x).natAbs` is the least natural number in `{n : ℕ | |x| ≤ n}`. -/
theorem isLeast_natAbs_outwardRound (x : ℝ) :
    IsLeast {n : ℕ | |x| ≤ (n : ℝ)} (outwardRound x).natAbs := by
  rw [natAbs_outwardRound]; exact ⟨Nat.le_ceil |x|, fun _ hn ↦ Nat.ceil_le.mpr hn⟩

/-- Second defining property of `E(x)`: `(E(x)).natAbs = sInf {n : ℕ | |x| ≤ n}`. -/
theorem natAbs_outwardRound_eq_sInf (x : ℝ) :
    (outwardRound x).natAbs = sInf {n : ℕ | |x| ≤ (n : ℝ)} :=
  (isLeast_natAbs_outwardRound x).csInf_eq.symm

/-- Half-integer outward rounding: `E(R / 2) = (R + 1) / 2` for every `R : ℕ`. -/
theorem outwardRound_half_natCast (R : ℕ) :
    outwardRound ((R : ℝ) / 2) = (((R + 1) / 2 : ℕ) : ℤ) := by
  rw [outwardRound_of_nonneg (by positivity)]
  rcases Nat.even_or_odd R with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · congr 1; rw [show ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring, Nat.ceil_natCast]; omega
  · congr 1; rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    exact le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith))
      (Nat.lt_ceil.mpr (by push_cast; linarith))

/-- Outward-rounded step ratio bound: for `v ≠ 0` and `0 < h`, `1 ≤ E(v / h) * h / v`. -/
theorem one_le_outwardRound_mul_div {v h : ℝ} (hv : v ≠ 0) (hh : 0 < h) :
    1 ≤ (outwardRound (v / h) : ℝ) * h / v := by
  have habs : |v| ≤ |(outwardRound (v / h) : ℝ)| * h := by
    have h1 := mul_le_mul_of_nonneg_right (abs_le_abs_cast_outwardRound (v / h)) hh.le
    rwa [abs_div, abs_of_pos hh, div_mul_cancel₀ _ hh.ne'] at h1
  rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
  · have he_neg : (outwardRound (v / h) : ℝ) < 0 :=
      Int.cast_lt_zero.mpr (outwardRound_neg_iff.mpr (div_neg_of_neg_of_pos hv_neg hh))
    rw [abs_of_neg hv_neg, abs_of_neg he_neg] at habs
    exact (le_div_iff_of_neg hv_neg).mpr (by linarith)
  · have he_pos : 0 < (outwardRound (v / h) : ℝ) :=
      Int.cast_pos.mpr (outwardRound_pos_iff.mpr (div_pos hv_pos hh))
    rw [abs_of_pos hv_pos, abs_of_pos he_pos] at habs; exact (one_le_div hv_pos).mpr habs

end OutwardRounding

end Papers.arxiv_2501_17103.CartesianMesh
