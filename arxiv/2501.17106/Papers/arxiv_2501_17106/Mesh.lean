module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Two-Dimensional Cartesian Meshes, Ghost Cells, and Normal Boundary Stencils

Formalization of 2D Cartesian mesh geometry, discrete computational domains, extended point-set
distance, ghost-cell layers, nearest boundary point existence, normal-line orthogonality,
normal-line mesh intersections, and equally spaced Dirichlet normal stencils in Section 3
(`\label{sml}`, Figure 1 `\label{fig:CxyW}`) and Section 5 of
`arXiv:2501.17106v1` (Baeza–Mulet–Zorío), under standard Lean axioms.

## Main declarations

- **Cartesian mesh & computational domain**: `CartesianMesh2D`,
  `CartesianMesh2D.uniformUnitSquare`, `CartesianMesh2D.doubleMach`,
  `CartesianMesh2D.circlesGrid`, `CartesianMesh2D.lineX`, `CartesianMesh2D.lineY`,
  `CartesianMesh2D.lineX_strictMono`, `CartesianMesh2D.lineY_strictMono`,
  `CartesianMesh2D.lineX_injective`, `CartesianMesh2D.lineY_injective`, `CartesianMesh2D.node`,
  `CartesianMesh2D.cellBox`, `CartesianMesh2D.node_mem_cellBox`,
  `CartesianMesh2D.disjoint_interior_cellBox`, `CartesianMesh2D.compDomain`,
  `CartesianMesh2D.compDomain_eq_grid_inter`.
- **Point-set distance & ghost cells**: `pointSetDist`, `pointSetDist_empty`,
  `pointSetDist_eq_top_iff`, `pointSetDist_eq_zero_of_mem`,
  `CartesianMesh2D.exists_mem_eq_pointSetDist_of_subset_range_lineX`,
  `CartesianMesh2D.exists_mem_eq_pointSetDist_of_subset_range_lineY`,
  `CartesianMesh2D.ghostCellsX`, `CartesianMesh2D.ghostCellsY`, `CartesianMesh2D.ghostCells`,
  `CartesianMesh2D.ghostCells_zero`, `CartesianMesh2D.ghostCells_mono`,
  `CartesianMesh2D.ghostCells_disjoint_compDomain`, `CartesianMesh2D.ghostCells_disjoint_domain`,
  `openUnitSquare`, `uniformUnitSquare_node_zero_mem_compDomain`,
  `uniformUnitSquare_left_pointSetDist`, `uniformUnitSquare_right_pointSetDist`,
  `uniformUnitSquare_left_mem_ghostCellsX`, `uniformUnitSquare_right_mem_ghostCellsX`.
- **Boundary normals & stencils**: `exists_nearest_frontier_point`,
  `inner_sub_tangent_eq_zero_of_nearest`, `normalLineIntersectX`, `normalLineIntersectY`,
  `normalLineIntersectX_apply_zero`, `normalLineIntersectY_apply_one`,
  `normalLineIntersectX_mem_normalLine`, `normalLineIntersectY_mem_normalLine`,
  `normalLineIntersectX_lineX_succ_sub`, `normalLineIntersectY_lineY_succ_sub`,
  `normalLineIntersectX_step_norm_bounds`, `normalLineIntersectY_step_norm_bounds`,
  `dirichletStencilRaw`, `dirichletStencil`, `dirichletStencil_eq_raw_of_pos`,
  `dirichletStencil_succ_sub`, `dirichletStencil_mem_pos_ray`,
  `dirichletStencil_step_norm_bounds_of_ge`, `dirichletStencil_step_norm_bounds_of_lt`,
  `min_hx_hy_le_norm_dirichletStencil_succ_sub`, `rightBoundaryPoint_mem_frontier_openUnitSquare`,
  `dirichletStencilRaw_notMem_closure_openUnitSquare`,
  `dirichletStencil_inward_mem_openUnitSquare`.

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`): Section 3
  (`\label{sml}`, lines 165–334), Figure 1 (`\label{fig:CxyW}`, `horw.pdf`, `verw.pdf`), and
  Section 5 (`\label{srn}`, 2D benchmark mesh spacings).

## Formalization Notes

- **Section 3 (`weights_open.tex`, lines 284–287, Dirichlet normal stencil sign)**:
  `dirichletStencilRaw` adds $+q h_x$ (when $|v_1| \ge |v_2|$) or $+q h_y$ (otherwise) regardless
  of the sign of $v = (v_1, v_2)$, stepping outside $\overline{\Omega}$ whenever the dominant
  inward component is negative (`dirichletStencilRaw_notMem_closure_openUnitSquare`; Figure 1(a)
  `horw.pdf` and Figure 1(b) `verw.pdf` illustrate first-quadrant cases $v_1, v_2 > 0$). Dividing
  by $|v_1|$ or $|v_2|$ in `dirichletStencil` steps along $+v$ inside $\Omega$
  (`dirichletStencil_inward_mem_openUnitSquare`).
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2501_17106

/-! ### 1. Two-Dimensional Cartesian Meshes, Cells, and Computational Domain -/

/-- Uniform 2D Cartesian mesh given by reference lines $x = \overline{x}$, $y = \overline{y}$ and
spacings $h_x, h_y > 0$. -/
@[ext]
structure CartesianMesh2D where
  /-- Reference vertical grid coordinate $\overline{x}$. -/
  xBar : ℝ
  /-- Reference horizontal grid coordinate $\overline{y}$. -/
  yBar : ℝ
  /-- Horizontal mesh spacing $h_x$. -/
  hx : ℝ
  /-- Vertical mesh spacing $h_y$. -/
  hy : ℝ
  /-- Positivity of the horizontal mesh spacing $0 < h_x$. -/
  hx_pos : 0 < hx
  /-- Positivity of the vertical mesh spacing $0 < h_y$. -/
  hy_pos : 0 < hy

private lemma coord_mem_Ioo_of_mem_interior {p : EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {i : Fin 2} {a b : ℝ} (hp : p ∈ interior s)
    (hs : ∀ q ∈ s, q i ∈ Set.Icc a b) : p i ∈ Set.Ioo a b := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ p + (x - p i) • EuclideanSpace.single i (1 : ℝ)
  have hcont : Continuous γ :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hγ0 : γ (p i) = p := by simp [γ]
  have hnhds : Set.Icc a b ∈ 𝓝 (p i) :=
    Filter.mem_of_superset (hcont.continuousAt.preimage_mem_nhds
      (hγ0.symm ▸ mem_interior_iff_mem_nhds.mp hp)) fun x hx ↦ by simpa [γ] using hs (γ x) hx
  rwa [← interior_Icc, mem_interior_iff_mem_nhds]

namespace CartesianMesh2D

/-- Uniform $n \times n$ cell-centered Cartesian mesh on $(-1, 1)^2$ with spacing $2 / n$. -/
noncomputable def uniformUnitSquare (n : ℕ) (hn : 0 < n) : CartesianMesh2D :=
  { xBar := -1 + 1 / (n : ℝ), yBar := -1 + 1 / (n : ℝ), hx := 2 / (n : ℝ), hy := 2 / (n : ℝ),
    hx_pos := div_pos two_pos (Nat.cast_pos.mpr hn),
    hy_pos := div_pos two_pos (Nat.cast_pos.mpr hn) }

/-- Uniform Double Mach Reflection mesh with spacing $h_x = h_y = \sqrt{3} / (2n)$. -/
noncomputable def doubleMach (n : ℕ) (hn : 0 < n) : CartesianMesh2D :=
  { xBar := 0, yBar := 0, hx := Real.sqrt 3 / 2 / (n : ℝ), hy := Real.sqrt 3 / 2 / (n : ℝ),
    hx_pos := div_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos) (Nat.cast_pos.mpr hn),
    hy_pos := div_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos) (Nat.cast_pos.mpr hn) }

/-- Uniform circular-obstacles benchmark mesh with spacing $h_x = h_y = 1 / 512$. -/
noncomputable def circlesGrid : CartesianMesh2D :=
  { xBar := 0, yBar := 0, hx := 1 / 512, hy := 1 / 512,
    hx_pos := by norm_num, hy_pos := by norm_num }

@[simp, grind =] theorem uniformUnitSquare_xBar (n : ℕ) (hn : 0 < n) :
    (uniformUnitSquare n hn).xBar = -1 + (n : ℝ)⁻¹ := by simp [uniformUnitSquare]
@[simp, grind =] theorem uniformUnitSquare_yBar (n : ℕ) (hn : 0 < n) :
    (uniformUnitSquare n hn).yBar = -1 + (n : ℝ)⁻¹ := by simp [uniformUnitSquare]
@[simp, grind =] theorem uniformUnitSquare_hx (n : ℕ) (hn : 0 < n) :
    (uniformUnitSquare n hn).hx = 2 / (n : ℝ) := by rfl
@[simp, grind =] theorem uniformUnitSquare_hy (n : ℕ) (hn : 0 < n) :
    (uniformUnitSquare n hn).hy = 2 / (n : ℝ) := by rfl
@[simp, grind =] theorem doubleMach_xBar (n : ℕ) (hn : 0 < n) :
    (doubleMach n hn).xBar = 0 := by rfl
@[simp, grind =] theorem doubleMach_yBar (n : ℕ) (hn : 0 < n) :
    (doubleMach n hn).yBar = 0 := by rfl
@[simp, grind =] theorem doubleMach_hx (n : ℕ) (hn : 0 < n) :
    (doubleMach n hn).hx = Real.sqrt 3 / 2 / (n : ℝ) := by rfl
@[simp, grind =] theorem doubleMach_hy (n : ℕ) (hn : 0 < n) :
    (doubleMach n hn).hy = Real.sqrt 3 / 2 / (n : ℝ) := by rfl
@[simp, grind =] theorem circlesGrid_xBar : circlesGrid.xBar = 0 := by rfl
@[simp, grind =] theorem circlesGrid_yBar : circlesGrid.yBar = 0 := by rfl
@[simp, grind =] theorem circlesGrid_hx :
    circlesGrid.hx = (512 : ℝ)⁻¹ := by norm_num [circlesGrid]
@[simp, grind =] theorem circlesGrid_hy :
    circlesGrid.hy = (512 : ℝ)⁻¹ := by norm_num [circlesGrid]

/-- Coordinate $x_r = \overline{x} + r h_x$ of the $r$-th vertical mesh line. -/
def lineX (M : CartesianMesh2D) (r : ℤ) : ℝ := M.xBar + (r : ℝ) * M.hx
/-- Coordinate $y_s = \overline{y} + s h_y$ of the $s$-th horizontal mesh line. -/
def lineY (M : CartesianMesh2D) (s : ℤ) : ℝ := M.yBar + (s : ℝ) * M.hy
theorem lineX_def (M : CartesianMesh2D) (r : ℤ) : M.lineX r = M.xBar + (r : ℝ) * M.hx := by rfl
theorem lineY_def (M : CartesianMesh2D) (s : ℤ) : M.lineY s = M.yBar + (s : ℝ) * M.hy := by rfl
@[simp, grind =] theorem lineX_zero (M : CartesianMesh2D) : M.lineX 0 = M.xBar := by simp [lineX]
@[simp, grind =] theorem lineY_zero (M : CartesianMesh2D) : M.lineY 0 = M.yBar := by simp [lineY]
/-- Stepping by one index along `CartesianMesh2D.lineX` adds `M.hx`. -/
theorem lineX_add_one (M : CartesianMesh2D) (r : ℤ) : M.lineX (r + 1) = M.lineX r + M.hx := by
  rw [lineX_def, lineX_def]; push_cast; ring
/-- Stepping by one index along `CartesianMesh2D.lineY` adds `M.hy`. -/
theorem lineY_add_one (M : CartesianMesh2D) (s : ℤ) : M.lineY (s + 1) = M.lineY s + M.hy := by
  rw [lineY_def, lineY_def]; push_cast; ring
/-- Strict monotonicity of `CartesianMesh2D.lineX`. -/
theorem lineX_strictMono (M : CartesianMesh2D) : StrictMono M.lineX := fun _ _ hr ↦ by
  rw [lineX_def, lineX_def]; linarith [mul_lt_mul_of_pos_right (Int.cast_lt.mpr hr) M.hx_pos]
/-- Strict monotonicity of `CartesianMesh2D.lineY`. -/
theorem lineY_strictMono (M : CartesianMesh2D) : StrictMono M.lineY := fun _ _ hs ↦ by
  rw [lineY_def, lineY_def]; linarith [mul_lt_mul_of_pos_right (Int.cast_lt.mpr hs) M.hy_pos]
/-- Injectivity of `CartesianMesh2D.lineX`. -/
theorem lineX_injective (M : CartesianMesh2D) : Function.Injective M.lineX :=
  M.lineX_strictMono.injective
/-- Injectivity of `CartesianMesh2D.lineY`. -/
theorem lineY_injective (M : CartesianMesh2D) : Function.Injective M.lineY :=
  M.lineY_strictMono.injective

/-- Grid node $(x_r, y_s)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def node (M : CartesianMesh2D) (r s : ℤ) : EuclideanSpace ℝ (Fin 2) := !₂[M.lineX r, M.lineY s]
theorem node_def (M : CartesianMesh2D) (r s : ℤ) : M.node r s = !₂[M.lineX r, M.lineY s] := by rfl
@[simp, grind =] theorem node_apply_zero (M : CartesianMesh2D) (r s : ℤ) :
    M.node r s 0 = M.lineX r := by rfl
@[simp, grind =] theorem node_apply_one (M : CartesianMesh2D) (r s : ℤ) :
    M.node r s 1 = M.lineY s := by rfl
@[simp, grind =] theorem node_inj (M : CartesianMesh2D) {r₁ s₁ r₂ s₂ : ℤ} :
    M.node r₁ s₁ = M.node r₂ s₂ ↔ r₁ = r₂ ∧ s₁ = s₂ := by
  refine ⟨fun h ↦ ⟨M.lineX_injective (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h),
    M.lineY_injective (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

/-- Closed rectangular cell $[x_r - h_x/2, x_r + h_x/2] \times [y_s - h_y/2, y_s + h_y/2]$. -/
def cellBox (M : CartesianMesh2D) (r s : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (M.lineX r - M.hx / 2) (M.lineX r + M.hx / 2) ∧
    p 1 ∈ Set.Icc (M.lineY s - M.hy / 2) (M.lineY s + M.hy / 2)}
theorem cellBox_def (M : CartesianMesh2D) (r s : ℤ) : M.cellBox r s =
    {p | p 0 ∈ Set.Icc (M.lineX r - M.hx / 2) (M.lineX r + M.hx / 2) ∧
      p 1 ∈ Set.Icc (M.lineY s - M.hy / 2) (M.lineY s + M.hy / 2)} := by rfl
@[simp, grind =] theorem mem_cellBox_iff (M : CartesianMesh2D) (r s : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ M.cellBox r s ↔ p 0 ∈ Set.Icc (M.lineX r - M.hx / 2) (M.lineX r + M.hx / 2) ∧
      p 1 ∈ Set.Icc (M.lineY s - M.hy / 2) (M.lineY s + M.hy / 2) := by rfl
/-- Every grid node `M.node r s` lies in its centered rectangular cell `M.cellBox r s`. -/
theorem node_mem_cellBox (M : CartesianMesh2D) (r s : ℤ) : M.node r s ∈ M.cellBox r s := by
  rw [mem_cellBox_iff, node_apply_zero, node_apply_one]
  exact ⟨⟨by linarith [M.hx_pos], by linarith [M.hx_pos]⟩,
    ⟨by linarith [M.hy_pos], by linarith [M.hy_pos]⟩⟩

/-- Distinct mesh indices have disjoint open cell interiors. -/
theorem disjoint_interior_cellBox (M : CartesianMesh2D) {r₁ s₁ r₂ s₂ : ℤ}
    (hne : (r₁, s₁) ≠ (r₂, s₂)) :
    Disjoint (interior (M.cellBox r₁ s₁)) (interior (M.cellBox r₂ s₂)) := by
  rw [Set.disjoint_left]; intro p hp₁ hp₂
  by_cases hr : r₁ = r₂
  · have hy₁ := coord_mem_Ioo_of_mem_interior hp₁ fun _ hq ↦ hq.2
    have hy₂ := coord_mem_Ioo_of_mem_interior hp₂ fun _ hq ↦ hq.2
    rcases lt_or_gt_of_ne (fun hs : s₁ = s₂ ↦ hne (Prod.ext hr hs)) with hlt | hgt
    · linarith [M.lineY_strictMono.monotone hlt, M.lineY_add_one s₁, hy₁.2, hy₂.1]
    · linarith [M.lineY_strictMono.monotone hgt, M.lineY_add_one s₂, hy₂.2, hy₁.1]
  · have hx₁ := coord_mem_Ioo_of_mem_interior hp₁ fun _ hq ↦ hq.1
    have hx₂ := coord_mem_Ioo_of_mem_interior hp₂ fun _ hq ↦ hq.1
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · linarith [M.lineX_strictMono.monotone hlt, M.lineX_add_one r₁, hx₁.2, hx₂.1]
    · linarith [M.lineX_strictMono.monotone hgt, M.lineX_add_one r₂, hx₂.2, hx₁.1]

/-- Discrete computational domain $\mathcal{D} = \{(x_r, y_s) \in \Omega : r, s \in \mathbb{Z}\}$.
-/
def compDomain (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) := {p | p ∈ Ω ∧ ∃ r s : ℤ, p = M.node r s}
theorem compDomain_def (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    M.compDomain Ω = {p | p ∈ Ω ∧ ∃ r s : ℤ, p = M.node r s} := by rfl
@[simp, grind =] theorem mem_compDomain_iff (M : CartesianMesh2D)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ M.compDomain Ω ↔ p ∈ Ω ∧ ∃ r s : ℤ, p = M.node r s := by rfl
/-- Membership of a grid node `M.node r s` in `M.compDomain Ω` reduces to `M.node r s ∈ Ω`. -/
theorem node_mem_compDomain_iff (M : CartesianMesh2D)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (r s : ℤ) :
    M.node r s ∈ M.compDomain Ω ↔ M.node r s ∈ Ω := ⟨fun h ↦ h.1, fun h ↦ ⟨h, r, s, rfl⟩⟩
/-- Grid-lattice intersection identity for `CartesianMesh2D.compDomain`. -/
theorem compDomain_eq_grid_inter (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    M.compDomain Ω = {p | p 0 ∈ Set.range M.lineX ∧ p 1 ∈ Set.range M.lineY} ∩ Ω := by
  ext p; simp only [mem_compDomain_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun ⟨hpΩ, r, s, hp⟩ ↦ ⟨⟨⟨r, by simp [hp]⟩, ⟨s, by simp [hp]⟩⟩, hpΩ⟩, ?_⟩
  rintro ⟨⟨⟨r, hr⟩, ⟨s, hs⟩⟩, hpΩ⟩
  refine ⟨hpΩ, r, s, ?_⟩; ext i; fin_cases i
  · exact hr.symm
  · exact hs.symm

end CartesianMesh2D

/-! ### 2. Extended Point-Set Distance and Ghost-Cell Layers -/

/-- Extended point-set distance $d(a, B) = \inf \{|b - a| : b \in B\}$ in
$\mathbb{R}_{\ge 0}^\infty$, with $d(a, \emptyset) = \top$. -/
noncomputable def pointSetDist (a : ℝ) (B : Set ℝ) : ℝ≥0∞ := ⨅ b ∈ B, ENNReal.ofReal |b - a|
theorem pointSetDist_def (a : ℝ) (B : Set ℝ) :
    pointSetDist a B = ⨅ b ∈ B, ENNReal.ofReal |b - a| := by rfl
@[simp, grind =] theorem pointSetDist_empty (a : ℝ) : pointSetDist a ∅ = ⊤ := by
  simp [pointSetDist_def]
private lemma pointSetDist_le_of_mem {a b : ℝ} {B : Set ℝ} (hb : b ∈ B) :
    pointSetDist a B ≤ ENNReal.ofReal |b - a| := iInf₂_le b hb
/-- If `a ∈ B`, then `pointSetDist a B = 0`. -/
theorem pointSetDist_eq_zero_of_mem {a : ℝ} {B : Set ℝ} (ha : a ∈ B) :
    pointSetDist a B = 0 := le_antisymm (by simpa using pointSetDist_le_of_mem (a := a) ha) bot_le
private lemma le_pointSetDist_iff {a : ℝ} {B : Set ℝ} {c : ℝ≥0∞} :
    c ≤ pointSetDist a B ↔ ∀ b ∈ B, c ≤ ENNReal.ofReal |b - a| := le_iInf₂_iff
/-- `pointSetDist a B = ⊤` if and only if `B = ∅`. -/
theorem pointSetDist_eq_top_iff {a : ℝ} {B : Set ℝ} : pointSetDist a B = ⊤ ↔ B = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ pointSetDist_empty a⟩
  by_contra hne; obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact ENNReal.ofReal_ne_top (top_le_iff.mp (h ▸ pointSetDist_le_of_mem hb))

private lemma exists_mem_eq_pointSetDist_of_lattice {x₀ h a : ℝ} (hh : 0 < h) {B : Set ℝ}
    (hBsub : B ⊆ Set.range (fun r : ℤ ↦ x₀ + (r : ℝ) * h)) (hBne : B.Nonempty) :
    ∃ b ∈ B, pointSetDist a B = ENNReal.ofReal |b - a| := by
  classical
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨r₀, hr₀⟩ := hBsub hb₀; dsimp only at hr₀
  let R : ℝ := |b₀ - a|
  let lo : ℤ := ⌊(a - x₀ - R) / h⌋
  let hi : ℤ := ⌈(a - x₀ + R) / h⌉
  have hIcc : ∀ r : ℤ, |x₀ + (r : ℝ) * h - a| ≤ R → r ∈ Finset.Icc lo hi := fun r habs ↦ by
    rw [abs_le] at habs
    exact Finset.mem_Icc.mpr
      ⟨Int.cast_le.mp ((Int.floor_le _).trans ((div_le_iff₀ hh).mpr (by linarith [habs.1]))),
        Int.cast_le.mp (((le_div_iff₀ hh).mpr (by linarith [habs.2])).trans (Int.le_ceil _))⟩
  let S : Finset ℤ := (Finset.Icc lo hi).filter (fun r ↦ x₀ + (r : ℝ) * h ∈ B)
  have hr₀S : r₀ ∈ S := Finset.mem_filter.mpr ⟨hIcc r₀ (by rw [hr₀]), by rwa [hr₀]⟩
  obtain ⟨rMin, hrMinS, hrMin_le⟩ :=
    Finset.exists_min_image S (fun r ↦ |x₀ + (r : ℝ) * h - a|) ⟨r₀, hr₀S⟩
  have hbMin : x₀ + (rMin : ℝ) * h ∈ B := (Finset.mem_filter.mp hrMinS).2
  refine ⟨x₀ + (rMin : ℝ) * h, hbMin, le_antisymm (pointSetDist_le_of_mem hbMin) ?_⟩
  rw [le_pointSetDist_iff]; intro b hb
  obtain ⟨r, hr⟩ := hBsub hb; dsimp only at hr; subst hr
  apply ENNReal.ofReal_le_ofReal
  by_cases hle : |x₀ + (r : ℝ) * h - a| ≤ R
  · exact hrMin_le r (Finset.mem_filter.mpr ⟨hIcc r hle, hb⟩)
  · have h₀ : |x₀ + (rMin : ℝ) * h - a| ≤ R := by simpa [hr₀] using hrMin_le r₀ hr₀S
    linarith [not_le.mp hle]

namespace CartesianMesh2D

/-- Nonempty subsets of `Set.range M.lineX` attain `pointSetDist a B`. -/
theorem exists_mem_eq_pointSetDist_of_subset_range_lineX (M : CartesianMesh2D)
    (a : ℝ) {B : Set ℝ} (hBsub : B ⊆ Set.range M.lineX) (hBne : B.Nonempty) :
    ∃ b ∈ B, pointSetDist a B = ENNReal.ofReal |b - a| :=
  exists_mem_eq_pointSetDist_of_lattice M.hx_pos hBsub hBne

/-- Nonempty subsets of `Set.range M.lineY` attain `pointSetDist a B`. -/
theorem exists_mem_eq_pointSetDist_of_subset_range_lineY (M : CartesianMesh2D)
    (a : ℝ) {B : Set ℝ} (hBsub : B ⊆ Set.range M.lineY) (hBne : B.Nonempty) :
    ∃ b ∈ B, pointSetDist a B = ENNReal.ofReal |b - a| :=
  exists_mem_eq_pointSetDist_of_lattice M.hy_pos hBsub hBne

/-- Horizontal ghost cells $\mathcal{GC}_x$ at layer width `k`. -/
noncomputable def ghostCellsX (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ r s : ℤ, p = M.node r s ∧
    let B := (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) '' (M.compDomain Ω ∩ {q | q 1 = M.lineY s})
    0 < pointSetDist (M.lineX r) B ∧ pointSetDist (M.lineX r) B ≤ ENNReal.ofReal ((k : ℝ) * M.hx)}

/-- Vertical ghost cells $\mathcal{GC}_y$ at layer width `k`. -/
noncomputable def ghostCellsY (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ r s : ℤ, p = M.node r s ∧
    let B := (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) '' (M.compDomain Ω ∩ {q | q 0 = M.lineX r})
    0 < pointSetDist (M.lineY s) B ∧ pointSetDist (M.lineY s) B ≤ ENNReal.ofReal ((k : ℝ) * M.hy)}

/-- Total ghost-cell set $\mathcal{GC} = \mathcal{GC}_x \cup \mathcal{GC}_y$ at width `k`. -/
noncomputable def ghostCells (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) := M.ghostCellsX Ω k ∪ M.ghostCellsY Ω k

theorem ghostCellsX_def (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    M.ghostCellsX Ω k = {p | ∃ r s : ℤ, p = M.node r s ∧
      let B := (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) ''
        (M.compDomain Ω ∩ {q | q 1 = M.lineY s})
      0 < pointSetDist (M.lineX r) B ∧
        pointSetDist (M.lineX r) B ≤ ENNReal.ofReal ((k : ℝ) * M.hx)} := by rfl
theorem ghostCellsY_def (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    M.ghostCellsY Ω k = {p | ∃ r s : ℤ, p = M.node r s ∧
      let B := (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) ''
        (M.compDomain Ω ∩ {q | q 0 = M.lineX r})
      0 < pointSetDist (M.lineY s) B ∧
        pointSetDist (M.lineY s) B ≤ ENNReal.ofReal ((k : ℝ) * M.hy)} := by rfl
theorem ghostCells_def (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    M.ghostCells Ω k = M.ghostCellsX Ω k ∪ M.ghostCellsY Ω k := by rfl
@[simp, grind =] theorem mem_ghostCellsX_iff (M : CartesianMesh2D)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ M.ghostCellsX Ω k ↔ ∃ r s : ℤ, p = M.node r s ∧
      let B := (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) ''
        (M.compDomain Ω ∩ {q | q 1 = M.lineY s})
      0 < pointSetDist (M.lineX r) B ∧
        pointSetDist (M.lineX r) B ≤ ENNReal.ofReal ((k : ℝ) * M.hx) := by rfl
@[simp, grind =] theorem mem_ghostCellsY_iff (M : CartesianMesh2D)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ M.ghostCellsY Ω k ↔ ∃ r s : ℤ, p = M.node r s ∧
      let B := (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) ''
        (M.compDomain Ω ∩ {q | q 0 = M.lineX r})
      0 < pointSetDist (M.lineY s) B ∧
        pointSetDist (M.lineY s) B ≤ ENNReal.ofReal ((k : ℝ) * M.hy) := by rfl
@[simp, grind =] theorem mem_ghostCells_iff (M : CartesianMesh2D)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ M.ghostCells Ω k ↔ p ∈ M.ghostCellsX Ω k ∨ p ∈ M.ghostCellsY Ω k := by rfl

@[simp, grind =] theorem ghostCells_zero (M : CartesianMesh2D)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) : M.ghostCells Ω 0 = ∅ := by
  ext p; simp only [mem_ghostCells_iff, mem_ghostCellsX_iff, mem_ghostCellsY_iff, Nat.cast_zero,
    zero_mul, ENNReal.ofReal_zero, Set.mem_empty_iff_false, iff_false, not_or, not_exists,
    not_and]
  exact ⟨fun _ _ _ hp hl ↦ (lt_of_lt_of_le hp hl).false,
    fun _ _ _ hp hl ↦ (lt_of_lt_of_le hp hl).false⟩

/-- Monotonicity of `CartesianMesh2D.ghostCells` in the stencil width `k`. -/
theorem ghostCells_mono (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2))) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : M.ghostCells Ω k₁ ⊆ M.ghostCells Ω k₂ :=
  Set.union_subset_union
    (fun _ ⟨r, s, hp, hpos, hle⟩ ↦ ⟨r, s, hp, hpos, hle.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) M.hx_pos.le))⟩)
    (fun _ ⟨r, s, hp, hpos, hle⟩ ↦ ⟨r, s, hp, hpos, hle.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) M.hy_pos.le))⟩)

/-- Ghost cells are disjoint from the computational domain $\mathcal{D}$. -/
theorem ghostCells_disjoint_compDomain (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) : Disjoint (M.compDomain Ω) (M.ghostCells Ω k) := by
  rw [Set.disjoint_left]; intro p hpD hpG
  rcases hpG with ⟨r, s, rfl, hpos, _⟩ | ⟨r, s, rfl, hpos, _⟩
  · have hmem : M.lineX r ∈ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) ''
        (M.compDomain Ω ∩ {q | q 1 = M.lineY s}) := ⟨M.node r s, ⟨hpD, rfl⟩, rfl⟩
    exact lt_irrefl 0 (pointSetDist_eq_zero_of_mem hmem ▸ hpos)
  · have hmem : M.lineY s ∈ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) ''
        (M.compDomain Ω ∩ {q | q 0 = M.lineX r}) := ⟨M.node r s, ⟨hpD, rfl⟩, rfl⟩
    exact lt_irrefl 0 (pointSetDist_eq_zero_of_mem hmem ▸ hpos)

/-- Every ghost cell lies strictly outside the physical domain $\Omega$. -/
theorem ghostCells_disjoint_domain (M : CartesianMesh2D) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) : Disjoint Ω (M.ghostCells Ω k) := by
  rw [Set.disjoint_left]; intro p hpΩ hpG
  have hpD : p ∈ M.compDomain Ω := by
    rcases hpG with ⟨r, s, rfl, _, _⟩ | ⟨r, s, rfl, _, _⟩ <;>
      exact (M.node_mem_compDomain_iff Ω r s).mpr hpΩ
  exact Set.disjoint_left.mp (M.ghostCells_disjoint_compDomain Ω k) hpD hpG

end CartesianMesh2D

/-- Open square $(-1, 1)^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def openUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1}
theorem openUnitSquare_def : openUnitSquare =
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1} := by rfl
@[simp, grind =] theorem mem_openUnitSquare_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ openUnitSquare ↔ p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1 := by rfl
/-- `openUnitSquare` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openUnitSquare : IsOpen openUnitSquare :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

private lemma uniformUnitSquare_lineX_mem_Ioo_iff {n : ℕ} (hn : 0 < n) (r : ℤ) :
    (CartesianMesh2D.uniformUnitSquare n hn).lineX r ∈ Set.Ioo (-1) 1 ↔ 0 ≤ r ∧ r < (n : ℤ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [CartesianMesh2D.lineX_def, CartesianMesh2D.uniformUnitSquare_xBar,
    CartesianMesh2D.uniformUnitSquare_hx, Set.mem_Ioo,
    show -1 + (n : ℝ)⁻¹ + (r : ℝ) * (2 / (n : ℝ)) = -1 + (2 * (r : ℝ) + 1) / (n : ℝ) by
      field_simp; ring]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hpos : 0 < 2 * (r : ℝ) + 1 := (div_pos_iff_of_pos_right hn').mp (by linarith)
    have hlt : 2 * (r : ℝ) + 1 < 2 * (n : ℝ) := (div_lt_iff₀ hn').mp (by linarith)
    have hloZ : (-1 : ℤ) < 2 * r := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * (r : ℝ))
    have hhiZ : 2 * r + 1 < 2 * (n : ℤ) := by exact_mod_cast hlt
    omega
  · rintro ⟨hlo, hhi⟩
    have hloR : (0 : ℝ) ≤ (r : ℝ) := Int.cast_nonneg hlo
    have hhiR : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hhi
    exact ⟨by linarith [div_pos (by linarith : (0 : ℝ) < 2 * (r : ℝ) + 1) hn'],
      by linarith [(div_lt_iff₀ hn').mpr (by linarith : 2 * (r : ℝ) + 1 < 2 * (n : ℝ))]⟩

/-- On `uniformUnitSquare n hn`, `node 0 0` lies in `compDomain openUnitSquare`. -/
theorem uniformUnitSquare_node_zero_mem_compDomain {n : ℕ} (hn : 0 < n) :
    (CartesianMesh2D.uniformUnitSquare n hn).node 0 0 ∈
      (CartesianMesh2D.uniformUnitSquare n hn).compDomain openUnitSquare := by
  rw [CartesianMesh2D.node_mem_compDomain_iff, mem_openUnitSquare_iff,
    CartesianMesh2D.node_apply_zero, CartesianMesh2D.node_apply_one]
  change (CartesianMesh2D.uniformUnitSquare n hn).lineX 0 ∈ Set.Ioo (-1) 1 ∧
    (CartesianMesh2D.uniformUnitSquare n hn).lineX 0 ∈ Set.Ioo (-1) 1
  rw [uniformUnitSquare_lineX_mem_Ioo_iff hn]
  exact ⟨⟨le_rfl, Int.natCast_pos.mpr hn⟩, ⟨le_rfl, Int.natCast_pos.mpr hn⟩⟩

/-- Exact distance `ENNReal.ofReal M.hx` from `M.lineX (-1)` to the `s = 0` computational slice.
-/
theorem uniformUnitSquare_left_pointSetDist {n : ℕ} (hn : 0 < n) :
    let M := CartesianMesh2D.uniformUnitSquare n hn
    pointSetDist (M.lineX (-1))
      ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) ''
        (M.compDomain openUnitSquare ∩ {q | q 1 = M.lineY 0})) = ENNReal.ofReal M.hx := by
  intro M; apply le_antisymm
  · have hmem : M.lineX 0 ∈ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) ''
        (M.compDomain openUnitSquare ∩ {q | q 1 = M.lineY 0}) :=
      ⟨M.node 0 0, ⟨uniformUnitSquare_node_zero_mem_compDomain hn, rfl⟩, rfl⟩
    have hdiff : M.lineX 0 - M.lineX (-1) = M.hx := by
      rw [M.lineX_def, M.lineX_def]; push_cast; ring
    exact (pointSetDist_le_of_mem hmem).trans_eq (by rw [hdiff, abs_of_pos M.hx_pos])
  · rw [le_pointSetDist_iff]; rintro b ⟨q, ⟨⟨hqΩ, r, s, rfl⟩, _⟩, rfl⟩
    have hr : (0 : ℝ) ≤ (r : ℝ) :=
      Int.cast_nonneg ((uniformUnitSquare_lineX_mem_Ioo_iff hn r).mp hqΩ.1).1
    exact ENNReal.ofReal_le_ofReal ((by
      rw [M.lineX_def, M.lineX_def]; push_cast; nlinarith [M.hx_pos] :
      M.hx ≤ M.lineX r - M.lineX (-1)).trans (le_abs_self _))

/-- Exact distance `ENNReal.ofReal M.hx` from `M.lineX n` to the `s = 0` computational slice. -/
theorem uniformUnitSquare_right_pointSetDist {n : ℕ} (hn : 0 < n) :
    let M := CartesianMesh2D.uniformUnitSquare n hn
    pointSetDist (M.lineX (n : ℤ))
      ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) ''
        (M.compDomain openUnitSquare ∩ {q | q 1 = M.lineY 0})) = ENNReal.ofReal M.hx := by
  intro M; apply le_antisymm
  · have hnode : M.node ((n : ℤ) - 1) 0 ∈ M.compDomain openUnitSquare := by
      rw [M.node_mem_compDomain_iff, mem_openUnitSquare_iff, M.node_apply_zero, M.node_apply_one]
      change M.lineX ((n : ℤ) - 1) ∈ Set.Ioo (-1) 1 ∧ M.lineX 0 ∈ Set.Ioo (-1) 1
      rw [uniformUnitSquare_lineX_mem_Ioo_iff hn, uniformUnitSquare_lineX_mem_Ioo_iff hn]
      have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      exact ⟨⟨by omega, by omega⟩, ⟨le_rfl, hnZ⟩⟩
    have hmem : M.lineX ((n : ℤ) - 1) ∈ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) ''
        (M.compDomain openUnitSquare ∩ {q | q 1 = M.lineY 0}) :=
      ⟨M.node ((n : ℤ) - 1) 0, ⟨hnode, rfl⟩, rfl⟩
    have hsub : M.lineX ((n : ℤ) - 1) - M.lineX (n : ℤ) = -M.hx := by
      rw [M.lineX_def, M.lineX_def]; push_cast; ring
    exact (pointSetDist_le_of_mem hmem).trans_eq (by rw [hsub, abs_neg, abs_of_pos M.hx_pos])
  · rw [le_pointSetDist_iff]; rintro b ⟨q, ⟨⟨hqΩ, r, s, rfl⟩, _⟩, rfl⟩
    have hr : (r : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast ((uniformUnitSquare_lineX_mem_Ioo_iff hn r).mp hqΩ.1).2
    exact ENNReal.ofReal_le_ofReal (((by
      rw [M.lineX_def, M.lineX_def]; push_cast; nlinarith [M.hx_pos] :
      M.hx ≤ M.lineX (n : ℤ) - M.lineX r).trans (le_abs_self _)).trans_eq (abs_sub_comm _ _))

/-- Left ghost-cell membership `M.node (-1) 0 ∈ M.ghostCellsX openUnitSquare k` for `k ≥ 1`. -/
theorem uniformUnitSquare_left_mem_ghostCellsX {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    let M := CartesianMesh2D.uniformUnitSquare n hn
    M.node (-1) 0 ∈ M.ghostCellsX openUnitSquare k := by
  intro M; refine ⟨-1, 0, rfl, ?_, ?_⟩ <;> rw [uniformUnitSquare_left_pointSetDist hn]
  · exact ENNReal.ofReal_pos.mpr M.hx_pos
  · exact ENNReal.ofReal_le_ofReal
      (by nlinarith [M.hx_pos, (Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ k)])

/-- Right ghost-cell membership `M.node n 0 ∈ M.ghostCellsX openUnitSquare k` for `k ≥ 1`. -/
theorem uniformUnitSquare_right_mem_ghostCellsX {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    let M := CartesianMesh2D.uniformUnitSquare n hn
    M.node (n : ℤ) 0 ∈ M.ghostCellsX openUnitSquare k := by
  intro M; refine ⟨(n : ℤ), 0, rfl, ?_, ?_⟩ <;> rw [uniformUnitSquare_right_pointSetDist hn]
  · exact ENNReal.ofReal_pos.mpr M.hx_pos
  · exact ENNReal.ofReal_le_ofReal
      (by nlinarith [M.hx_pos, (Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ k)])

/-! ### 3. Nearest Boundary Point $N(P) = P_0$ and Normal-Line Orthogonality -/

/-- For any nonempty bounded proper domain $\Omega \subsetneq \mathbb{R}^2$ and any point $P$,
there exists $P_0 \in \partial\Omega$ minimizing $\|P - B\|_2$ over $B \in \partial\Omega$. -/
theorem exists_nearest_frontier_point {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : Ω.Nonempty) (hΩ_ne_univ : Ω ≠ Set.univ) (hΩ_bdd : Bornology.IsBounded Ω)
    (P : EuclideanSpace ℝ (Fin 2)) :
    ∃ P₀ ∈ frontier Ω, ∀ B ∈ frontier Ω, ‖P - P₀‖ ≤ ‖P - B‖ := by
  have hfront_ne : (frontier Ω).Nonempty := nonempty_frontier_iff.mpr ⟨hΩ_ne, hΩ_ne_univ⟩
  have hfront_comp : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨P₀, hP₀, hmin⟩ := hfront_comp.exists_isMinOn hfront_ne
    (continuous_const.sub continuous_id).norm.continuousOn
  exact ⟨P₀, hP₀, fun B hB ↦ hmin hB⟩

/-- Normal-line orthogonality at differentiable boundary points: if $P_0$ minimizes $\|P - B\|_2$
over $B \in S$ and $\gamma$ is locally in $S$ with $\gamma(t_0) = P_0$ and $\gamma'(t_0) = w$,
then $\langle P - P_0, w \rangle = 0$. -/
theorem inner_sub_tangent_eq_zero_of_nearest {S : Set (EuclideanSpace ℝ (Fin 2))}
    {P P₀ w : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hmin : ∀ B ∈ S, ‖P - P₀‖ ≤ ‖P - B‖) (hγ₀ : γ t₀ = P₀)
    (hγS : ∀ᶠ t in 𝓝 t₀, γ t ∈ S) (hγ' : HasDerivAt γ w t₀) :
    @inner ℝ _ _ (P - P₀) w = 0 := by
  let φ : ℝ → ℝ := fun t ↦ @inner ℝ _ _ (P - γ t) (P - γ t)
  have hloc : IsLocalMin φ t₀ := hγS.mono fun t ht ↦ by
    change @inner ℝ _ _ (P - γ t₀) (P - γ t₀) ≤ @inner ℝ _ _ (P - γ t) (P - γ t)
    rw [hγ₀, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg (P - P₀), norm_nonneg (P - γ t)]) (hmin (γ t) ht)
  have hsub' : HasDerivAt (fun t ↦ P - γ t) (-w) t₀ := hγ'.const_sub P
  have hzero := hloc.hasDerivAt_eq_zero (HasDerivAt.inner ℝ hsub' hsub')
  rw [hγ₀, inner_neg_right, inner_neg_left, real_inner_comm (P - P₀) w] at hzero
  linarith

/-! ### 4. Normal-Line Mesh Intersections $\mathcal{N}(P)$ -/

/-- Intersection of the normal line $\{P_0 + t v : t \in \mathbb{R}\}$ with $x = x_0$. -/
noncomputable def normalLineIntersectX (P₀ v : EuclideanSpace ℝ (Fin 2)) (xCoord : ℝ) :
    EuclideanSpace ℝ (Fin 2) := P₀ + ((xCoord - P₀ 0) / v 0) • v
/-- Intersection of the normal line $\{P_0 + t v : t \in \mathbb{R}\}$ with $y = y_0$. -/
noncomputable def normalLineIntersectY (P₀ v : EuclideanSpace ℝ (Fin 2)) (yCoord : ℝ) :
    EuclideanSpace ℝ (Fin 2) := P₀ + ((yCoord - P₀ 1) / v 1) • v
theorem normalLineIntersectX_def (P₀ v : EuclideanSpace ℝ (Fin 2)) (xCoord : ℝ) :
    normalLineIntersectX P₀ v xCoord = P₀ + ((xCoord - P₀ 0) / v 0) • v := by rfl
theorem normalLineIntersectY_def (P₀ v : EuclideanSpace ℝ (Fin 2)) (yCoord : ℝ) :
    normalLineIntersectY P₀ v yCoord = P₀ + ((yCoord - P₀ 1) / v 1) • v := by rfl
@[simp, grind =] theorem normalLineIntersectX_apply (P₀ v : EuclideanSpace ℝ (Fin 2))
    (xCoord : ℝ) (i : Fin 2) :
    normalLineIntersectX P₀ v xCoord i = P₀ i + (xCoord - P₀ 0) / v 0 * v i := by rfl
@[simp, grind =] theorem normalLineIntersectY_apply (P₀ v : EuclideanSpace ℝ (Fin 2))
    (yCoord : ℝ) (i : Fin 2) :
    normalLineIntersectY P₀ v yCoord i = P₀ i + (yCoord - P₀ 1) / v 1 * v i := by rfl
/-- When `v 0 ≠ 0`, `normalLineIntersectX P₀ v xCoord` has first coordinate equal to `xCoord`. -/
theorem normalLineIntersectX_apply_zero (P₀ v : EuclideanSpace ℝ (Fin 2)) (xCoord : ℝ)
    (hv₀ : v 0 ≠ 0) : normalLineIntersectX P₀ v xCoord 0 = xCoord := by
  rw [normalLineIntersectX_apply, div_mul_cancel₀ _ hv₀, add_sub_cancel]
/-- When `v 1 ≠ 0`, `normalLineIntersectY P₀ v yCoord` has second coordinate equal to `yCoord`. -/
theorem normalLineIntersectY_apply_one (P₀ v : EuclideanSpace ℝ (Fin 2)) (yCoord : ℝ)
    (hv₁ : v 1 ≠ 0) : normalLineIntersectY P₀ v yCoord 1 = yCoord := by
  rw [normalLineIntersectY_apply, div_mul_cancel₀ _ hv₁, add_sub_cancel]
/-- `normalLineIntersectX P₀ v xCoord` lies on $\{P_0 + t v : t \in \mathbb{R}\}$. -/
theorem normalLineIntersectX_mem_normalLine (P₀ v : EuclideanSpace ℝ (Fin 2)) (xCoord : ℝ) :
    normalLineIntersectX P₀ v xCoord ∈ {Q | ∃ t : ℝ, Q = P₀ + t • v} :=
  ⟨(xCoord - P₀ 0) / v 0, rfl⟩
/-- `normalLineIntersectY P₀ v yCoord` lies on $\{P_0 + t v : t \in \mathbb{R}\}$. -/
theorem normalLineIntersectY_mem_normalLine (P₀ v : EuclideanSpace ℝ (Fin 2)) (yCoord : ℝ) :
    normalLineIntersectY P₀ v yCoord ∈ {Q | ∃ t : ℝ, Q = P₀ + t • v} :=
  ⟨(yCoord - P₀ 1) / v 1, rfl⟩
/-- Equal vector step along consecutive vertical mesh lines `M.lineX (r + 1)` and `M.lineX r`. -/
theorem normalLineIntersectX_lineX_succ_sub (M : CartesianMesh2D)
    (P₀ v : EuclideanSpace ℝ (Fin 2)) (r : ℤ) :
    normalLineIntersectX P₀ v (M.lineX (r + 1)) - normalLineIntersectX P₀ v (M.lineX r) =
      (M.hx / v 0) • v := by
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, normalLineIntersectX_apply,
    M.lineX_add_one]; ring
/-- Equal vector step along consecutive horizontal lines `M.lineY (s + 1)` and `M.lineY s`. -/
theorem normalLineIntersectY_lineY_succ_sub (M : CartesianMesh2D)
    (P₀ v : EuclideanSpace ℝ (Fin 2)) (s : ℤ) :
    normalLineIntersectY P₀ v (M.lineY (s + 1)) - normalLineIntersectY P₀ v (M.lineY s) =
      (M.hy / v 1) • v := by
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, normalLineIntersectY_apply,
    M.lineY_add_one]; ring

private lemma step_norm_bounds_of_dom {v : EuclideanSpace ℝ (Fin 2)} {i j : Fin 2} {h : ℝ}
    (hij : i ≠ j) (hdom : |v j| ≤ |v i|) (hvi : v i ≠ 0) (hh : 0 < h) :
    h ≤ (h / |v i|) * ‖v‖ ∧ (h / |v i|) * ‖v‖ ≤ Real.sqrt 2 * h := by
  have hvi_pos : 0 < |v i| := abs_pos.mpr hvi
  have hnorm_sq : ‖v‖ ^ 2 = v i ^ 2 + v j ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
    fin_cases i <;> fin_cases j <;> simp_all [add_comm]
  have hlo : |v i| ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hnorm_sq]; linarith [sq_nonneg (v j)]
  have hhi : ‖v‖ ≤ Real.sqrt 2 * |v i| := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hji : v j ^ 2 ≤ v i ^ 2 := by simpa [sq_abs] using sq_le_sq.mpr hdom
    rw [hnorm_sq, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; linarith
  exact ⟨(div_mul_cancel₀ h hvi_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hlo (div_nonneg hh.le hvi_pos.le)),
    (mul_le_mul_of_nonneg_left hhi (div_nonneg hh.le hvi_pos.le)).trans_eq (by field_simp)⟩

/-- When $|v_0| \ge |v_1|$ and $v_0 \neq 0$, consecutive vertical-line normal intersections have
Euclidean separation in $[h_x, \sqrt{2}\, h_x]$. -/
theorem normalLineIntersectX_step_norm_bounds (M : CartesianMesh2D)
    (P₀ v : EuclideanSpace ℝ (Fin 2)) (r : ℤ) (hdom : |v 1| ≤ |v 0|) (hv₀ : v 0 ≠ 0) :
    M.hx ≤ ‖normalLineIntersectX P₀ v (M.lineX (r + 1)) - normalLineIntersectX P₀ v (M.lineX r)‖ ∧
      ‖normalLineIntersectX P₀ v (M.lineX (r + 1)) - normalLineIntersectX P₀ v (M.lineX r)‖ ≤
        Real.sqrt 2 * M.hx := by
  rw [normalLineIntersectX_lineX_succ_sub, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos M.hx_pos]
  exact step_norm_bounds_of_dom (by decide) hdom hv₀ M.hx_pos

/-- When $|v_0| < |v_1|$, consecutive horizontal-line normal intersections have Euclidean
separation in $[h_y, \sqrt{2}\, h_y]$. -/
theorem normalLineIntersectY_step_norm_bounds (M : CartesianMesh2D)
    (P₀ v : EuclideanSpace ℝ (Fin 2)) (s : ℤ) (hdom : |v 0| < |v 1|) :
    M.hy ≤ ‖normalLineIntersectY P₀ v (M.lineY (s + 1)) - normalLineIntersectY P₀ v (M.lineY s)‖ ∧
      ‖normalLineIntersectY P₀ v (M.lineY (s + 1)) - normalLineIntersectY P₀ v (M.lineY s)‖ ≤
        Real.sqrt 2 * M.hy := by
  have hv₁ : v 1 ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) hdom)
  rw [normalLineIntersectY_lineY_succ_sub, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos M.hy_pos]
  exact step_norm_bounds_of_dom (by decide) hdom.le hv₁ M.hy_pos

/-! ### 5. Dirichlet Normal Stencil, Mesh-Size Lower Bound, and Sign-Repair Verification -/

/-- Uncorrected literal Dirichlet normal-stencil formula adding $+q h_x$ when $|v_0| \ge |v_1|$
and $+q h_y$ otherwise regardless of the sign of $v$. -/
noncomputable def dirichletStencilRaw (P₀ v : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (q : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  if |v 0| ≥ |v 1| then !₂[P₀ 0 + (q : ℝ) * hx, P₀ 1 + (q : ℝ) * (v 1 / v 0) * hx]
  else !₂[P₀ 0 + (q : ℝ) * (v 0 / v 1) * hy, P₀ 1 + (q : ℝ) * hy]
theorem dirichletStencilRaw_def (P₀ v : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (q : ℕ) :
    dirichletStencilRaw P₀ v hx hy q =
      if |v 0| ≥ |v 1| then !₂[P₀ 0 + (q : ℝ) * hx, P₀ 1 + (q : ℝ) * (v 1 / v 0) * hx]
      else !₂[P₀ 0 + (q : ℝ) * (v 0 / v 1) * hy, P₀ 1 + (q : ℝ) * hy] := by rfl
@[simp, grind =] theorem dirichletStencilRaw_zero (P₀ v : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) :
    dirichletStencilRaw P₀ v hx hy 0 = P₀ := by
  rw [dirichletStencilRaw_def]; split_ifs <;> ext i <;> fin_cases i <;> simp

/-- Sign-repaired equally spaced Dirichlet stencil along $+v$ starting at $P_0$:
$P_q = P_0 + q s v$ with $s = h_x / |v_0|$ if $|v_0| \ge |v_1|$ and $h_y / |v_1|$ otherwise. -/
noncomputable def dirichletStencil (P₀ v : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (q : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  P₀ + (q : ℝ) • ((if |v 0| ≥ |v 1| then hx / |v 0| else hy / |v 1|) • v)
theorem dirichletStencil_def (P₀ v : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (q : ℕ) :
    dirichletStencil P₀ v hx hy q =
      P₀ + (q : ℝ) • ((if |v 0| ≥ |v 1| then hx / |v 0| else hy / |v 1|) • v) := by rfl
@[simp, grind =] theorem dirichletStencil_apply (P₀ v : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    (q : ℕ) (i : Fin 2) :
    dirichletStencil P₀ v hx hy q i =
      P₀ i + (q : ℝ) * ((if |v 1| ≤ |v 0| then hx / |v 0| else hy / |v 1|) * v i) := by rfl
@[simp, grind =] theorem dirichletStencil_zero (P₀ v : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) :
    dirichletStencil P₀ v hx hy 0 = P₀ := by ext i; simp

/-- When the dominant component of $v$ is positive, `dirichletStencil` equals
`dirichletStencilRaw`. -/
theorem dirichletStencil_eq_raw_of_pos {P₀ v : EuclideanSpace ℝ (Fin 2)} (hx hy : ℝ) (q : ℕ)
    (hdom : (|v 0| ≥ |v 1| ∧ 0 < v 0) ∨ (|v 0| < |v 1| ∧ 0 < v 1)) :
    dirichletStencil P₀ v hx hy q = dirichletStencilRaw P₀ v hx hy q := by
  rcases hdom with ⟨hge, hv0⟩ | ⟨hlt, hv1⟩
  · have hv0_ne : v 0 ≠ 0 := hv0.ne'
    ext i; rw [dirichletStencil_apply, dirichletStencilRaw_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hge h, ite_eq_left_iff.mpr fun h ↦ absurd hge h,
      abs_of_pos hv0]
    fin_cases i
    · change P₀ 0 + (q : ℝ) * (hx / v 0 * v 0) = P₀ 0 + (q : ℝ) * hx; field_simp
    · change P₀ 1 + (q : ℝ) * (hx / v 0 * v 1) = P₀ 1 + (q : ℝ) * (v 1 / v 0) * hx; ring
  · have hv1_ne : v 1 ≠ 0 := hv1.ne'
    ext i; rw [dirichletStencil_apply, dirichletStencilRaw_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt), abs_of_pos hv1]
    fin_cases i
    · change P₀ 0 + (q : ℝ) * (hy / v 1 * v 0) = P₀ 0 + (q : ℝ) * (v 0 / v 1) * hy; ring
    · change P₀ 1 + (q : ℝ) * (hy / v 1 * v 1) = P₀ 1 + (q : ℝ) * hy; field_simp

/-- Equal vector spacing of consecutive Dirichlet stencil nodes `P_{q+1} - P_q`. -/
theorem dirichletStencil_succ_sub (P₀ v : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (q : ℕ) :
    dirichletStencil P₀ v hx hy (q + 1) - dirichletStencil P₀ v hx hy q =
      (if |v 0| ≥ |v 1| then hx / |v 0| else hy / |v 1|) • v := by
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, dirichletStencil_apply, ge_iff_le]
  push_cast; ring

/-- Every interior Dirichlet stencil node (`q ≥ 1`) lies strictly on $\{P_0 + t v : t > 0\}$. -/
theorem dirichletStencil_mem_pos_ray {P₀ v : EuclideanSpace ℝ (Fin 2)} {hx hy : ℝ} {q : ℕ}
    (hv : v ≠ 0) (hhx : 0 < hx) (hhy : 0 < hy) (hq : 1 ≤ q) :
    ∃ t : ℝ, 0 < t ∧ dirichletStencil P₀ v hx hy q = P₀ + t • v := by
  let s : ℝ := if |v 0| ≥ |v 1| then hx / |v 0| else hy / |v 1|
  have hs : 0 < s := by
    dsimp [s]; split_ifs with hge
    · refine div_pos hhx (abs_pos.mpr fun h0 ↦ hv ?_)
      ext i; fin_cases i
      · exact h0
      · exact abs_nonpos_iff.mp (by simpa [h0] using hge)
    · exact div_pos hhy (lt_of_le_of_lt (abs_nonneg _) (not_le.mp hge))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact ⟨(q : ℝ) * s, mul_pos hq_pos hs, by rw [dirichletStencil_def, mul_smul]⟩

/-- When $|v_0| \ge |v_1|$, $v_0 \neq 0$, and $h_x > 0$, consecutive Dirichlet stencil nodes
satisfy $h_x \le \|P_{q+1} - P_q\|_2 \le \sqrt{2}\, h_x$. -/
theorem dirichletStencil_step_norm_bounds_of_ge (P₀ v : EuclideanSpace ℝ (Fin 2)) {hx : ℝ}
    (hy : ℝ) (q : ℕ) (hdom : |v 0| ≥ |v 1|) (hv₀ : v 0 ≠ 0) (hhx : 0 < hx) :
    hx ≤ ‖dirichletStencil P₀ v hx hy (q + 1) - dirichletStencil P₀ v hx hy q‖ ∧
      ‖dirichletStencil P₀ v hx hy (q + 1) - dirichletStencil P₀ v hx hy q‖ ≤
        Real.sqrt 2 * hx := by
  rw [dirichletStencil_succ_sub, ite_eq_left_iff.mpr fun h ↦ absurd hdom h, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos hhx (abs_pos.mpr hv₀))]
  exact step_norm_bounds_of_dom (by decide) hdom hv₀ hhx

/-- When $|v_0| < |v_1|$ and $h_y > 0$, consecutive Dirichlet stencil nodes satisfy
$h_y \le \|P_{q+1} - P_q\|_2 \le \sqrt{2}\, h_y$. -/
theorem dirichletStencil_step_norm_bounds_of_lt (P₀ v : EuclideanSpace ℝ (Fin 2)) (hx : ℝ)
    {hy : ℝ} (q : ℕ) (hdom : |v 0| < |v 1|) (hhy : 0 < hy) :
    hy ≤ ‖dirichletStencil P₀ v hx hy (q + 1) - dirichletStencil P₀ v hx hy q‖ ∧
      ‖dirichletStencil P₀ v hx hy (q + 1) - dirichletStencil P₀ v hx hy q‖ ≤
        Real.sqrt 2 * hy := by
  have hv₁ : v 1 ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) hdom)
  rw [dirichletStencil_succ_sub, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdom),
    norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hhy (abs_pos.mpr hv₁))]
  exact step_norm_bounds_of_dom (by decide) hdom.le hv₁ hhy

/-- Universal mesh-size separation lower bound $\min(h_x, h_y) \le \|P_{q+1} - P_q\|_2$ for
$v \neq 0$. -/
theorem min_hx_hy_le_norm_dirichletStencil_succ_sub (P₀ v : EuclideanSpace ℝ (Fin 2))
    {hx hy : ℝ} (q : ℕ) (hv : v ≠ 0) (hhx : 0 < hx) (hhy : 0 < hy) :
    min hx hy ≤ ‖dirichletStencil P₀ v hx hy (q + 1) - dirichletStencil P₀ v hx hy q‖ := by
  by_cases hdom : |v 0| ≥ |v 1|
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv <| by
      ext i; fin_cases i
      · exact h0
      · exact abs_nonpos_iff.mp (by simpa [h0] using hdom)
    exact (min_le_left hx hy).trans
      (dirichletStencil_step_norm_bounds_of_ge P₀ v hy q hdom hv0 hhx).1
  · exact (min_le_right hx hy).trans
      (dirichletStencil_step_norm_bounds_of_lt P₀ v hx q (not_le.mp hdom) hhy).1

private lemma closure_openUnitSquare_subset_Icc :
    closure openUnitSquare ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-1) 1} :=
  closure_minimal (fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)
    ((isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous))

/-- The right-midpoint `!₂[1, 0]` belongs to the boundary `frontier openUnitSquare`. -/
theorem rightBoundaryPoint_mem_frontier_openUnitSquare :
    (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ frontier openUnitSquare := by
  rw [frontier, isOpen_openUnitSquare.interior_eq, Set.mem_sdiff]
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h ↦ lt_irrefl (1 : ℝ) h.1.2⟩
  let δ : ℝ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) one_pos
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1 - δ, 0]
  have hq : q 0 = 1 - δ ∧ q 1 = 0 := ⟨rfl, rfl⟩
  refine ⟨q, ⟨⟨by linarith [hq.1, min_le_right (ε / 2) 1], by linarith [hq.1]⟩,
    by rw [hq.2]; norm_num⟩, ?_⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist (1 : ℝ) (1 - δ) ^ 2 + dist (0 : ℝ) 0 ^ 2) < ε
  rw [Real.dist_eq, dist_self, show (1 : ℝ) - (1 - δ) = δ by ring, abs_of_pos hδ,
    zero_pow two_ne_zero, add_zero, Real.sqrt_sq hδ.le]
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- Disproof of `dirichletStencilRaw` at `P₀ = !₂[1, 0]` on `openUnitSquare`: for every `v` with
`|v 0| ≥ |v 1|` and every `q ≥ 1`, `dirichletStencilRaw P₀ v M.hx M.hy q` lies strictly outside
`closure openUnitSquare`. -/
theorem dirichletStencilRaw_notMem_closure_openUnitSquare {n q : ℕ} (hn : 0 < n) (hq : 1 ≤ q)
    {v : EuclideanSpace ℝ (Fin 2)} (hdom : |v 0| ≥ |v 1|) :
    let M := CartesianMesh2D.uniformUnitSquare n hn
    dirichletStencilRaw !₂[(1 : ℝ), 0] v M.hx M.hy q ∉ closure openUnitSquare := by
  intro M hmem
  have hIcc := closure_openUnitSquare_subset_Icc hmem
  have hx_coord : (dirichletStencilRaw !₂[(1 : ℝ), 0] v M.hx M.hy q) 0 = 1 + (q : ℝ) * M.hx := by
    rw [dirichletStencilRaw_def, ite_eq_left_iff.mpr fun h ↦ absurd hdom h]; rfl
  linarith [hIcc.1.2, hx_coord,
    show 0 < (q : ℝ) * M.hx by nlinarith [M.hx_pos, (Nat.one_le_cast.mpr hq : (1 : ℝ) ≤ q)]]

/-- Repair verification: for the inward normal `v = !₂[-1, 0]` at `P₀ = !₂[1, 0]` on
`openUnitSquare`, every `dirichletStencil P₀ v M.hx M.hy q` with `1 ≤ q < n` lies in
`openUnitSquare`. -/
theorem dirichletStencil_inward_mem_openUnitSquare {n q : ℕ} (hn : 0 < n) (hq1 : 1 ≤ q)
    (hqn : q < n) :
    let M := CartesianMesh2D.uniformUnitSquare n hn
    dirichletStencil !₂[(1 : ℝ), 0] !₂[(-1 : ℝ), 0] M.hx M.hy q ∈ openUnitSquare := by
  intro M
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcond : |(0 : ℝ)| ≤ |(-1 : ℝ)| := by norm_num
  have h0 : dirichletStencil !₂[(1 : ℝ), 0] !₂[(-1 : ℝ), 0] M.hx M.hy q 0 =
      1 - (q : ℝ) * (2 / (n : ℝ)) := by
    rw [dirichletStencil_apply]
    change (1 : ℝ) + (q : ℝ) * ((if |(0 : ℝ)| ≤ |(-1 : ℝ)| then M.hx / |(-1 : ℝ)|
      else M.hy / |(0 : ℝ)|) * (-1)) = 1 - (q : ℝ) * (2 / (n : ℝ))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, abs_neg, abs_one, div_one]
    change (1 : ℝ) + (q : ℝ) * ((2 / (n : ℝ)) * (-1)) = 1 - (q : ℝ) * (2 / (n : ℝ)); ring
  have h1 : dirichletStencil !₂[(1 : ℝ), 0] !₂[(-1 : ℝ), 0] M.hx M.hy q 1 = 0 := by
    rw [dirichletStencil_apply]
    change (0 : ℝ) + (q : ℝ) * ((if |(0 : ℝ)| ≤ |(-1 : ℝ)| then M.hx / |(-1 : ℝ)|
      else M.hy / |(0 : ℝ)|) * 0) = 0; ring
  rw [mem_openUnitSquare_iff, h0, h1]
  have hpos : 0 < (q : ℝ) * (2 / (n : ℝ)) :=
    mul_pos (by linarith [(Nat.one_le_cast.mpr hq1 : (1 : ℝ) ≤ q)]) (div_pos two_pos hn')
  have hlt2 : (q : ℝ) * (2 / (n : ℝ)) < 2 := by
    rw [mul_div_assoc', div_lt_iff₀ hn']; linarith [(Nat.cast_lt.mpr hqn : (q : ℝ) < n)]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩

end Papers.arxiv_2501_17106
