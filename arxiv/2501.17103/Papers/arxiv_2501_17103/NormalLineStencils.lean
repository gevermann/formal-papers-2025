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

public import Papers.arxiv_2501_17103.MeshingGeometry
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normal-Line Node Selection, Centered Interior Stencils, and Lipschitz Boundary Search

Formalization under standard Lean axioms of CFL-safe normal-line node selection in 2D and 1D,
centered horizontal and vertical interior interpolation stencils, and the Appendix A Lipschitz
boundary-intersection and normal-search criteria from Antonio Baeza, Pep Mulet, and David Zorío,
*High order boundary extrapolation technique for finite difference methods on complex domains with
Cartesian meshes* (`arXiv:2501.17103v1`, `BMZ16a.tex`, Section 3.2.1
and Appendix A).

## Main declarations

* **Normal-line node selection and CFL spacing**:
  `Papers.arxiv_2501_17103.CartesianMesh.normalAuxNode2D`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesInflow2D`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesOutflow2D`,
  `Papers.arxiv_2501_17103.CartesianMesh.exists_strictMono_pos_param_normalNodesInflow2D`,
  `Papers.arxiv_2501_17103.CartesianMesh.exists_strictMono_pos_param_normalNodesOutflow2D`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesInflow2D_injective`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesOutflow2D_injective`,
  `Papers.arxiv_2501_17103.CartesianMesh.exists_gridLineX_normalAuxNode2D`,
  `Papers.arxiv_2501_17103.CartesianMesh.exists_gridLineY_normalAuxNode2D`,
  `Papers.arxiv_2501_17103.CartesianMesh.norm_sub_le_normalNodesInflow2D_sub`,
  `Papers.arxiv_2501_17103.CartesianMesh.norm_sub_le_normalNodesOutflow2D_sub`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalAuxNode1D`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesInflow1D`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesOutflow1D`,
  `Papers.arxiv_2501_17103.CartesianMesh.abs_sub_le_normalNodesInflow1D_sub`,
  `Papers.arxiv_2501_17103.CartesianMesh.abs_sub_le_normalNodesOutflow1D_sub`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesInflow1D_injective`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesOutflow1D_injective`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalAuxNode1D_one_sharpness`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesInflow2D_literal_succ_counterexample`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesInflow1D_literal_succ_counterexample`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalNodesInflow1D_ex3_literal_succ_counterexample`.
* **Centered interior stencils**:
  `Papers.arxiv_2501_17103.CartesianMesh.verticalStencilFamily`,
  `Papers.arxiv_2501_17103.CartesianMesh.horizontalStencilFamily`,
  `Papers.arxiv_2501_17103.CartesianMesh.exists_centered_verticalStencil`,
  `Papers.arxiv_2501_17103.CartesianMesh.exists_centered_horizontalStencil`.
* **Lipschitz boundary intersection and normal search**:
  `Papers.arxiv_2501_17103.CartesianMesh.abs_sub_le_of_lipschitzOnWith_step`,
  `Papers.arxiv_2501_17103.CartesianMesh.abs_coord_zero_sub_le_hx_of_lipschitzOnWith`,
  `Papers.arxiv_2501_17103.CartesianMesh.abs_coord_one_sub_le_hy_of_lipschitzOnWith`,
  `Papers.arxiv_2501_17103.CartesianMesh.not_skip_consecutive_gridLines`,
  `Papers.arxiv_2501_17103.CartesianMesh.eq_of_gridLine_mem_uIoo_step`,
  `Papers.arxiv_2501_17103.CartesianMesh.normalSearchFn`,
  `Papers.arxiv_2501_17103.CartesianMesh.hasDerivAt_half_norm_sub_sq`,
  `Papers.arxiv_2501_17103.CartesianMesh.exists_normalSearchFn_eq_zero_of_mul_nonpos`,
  `Papers.arxiv_2501_17103.CartesianMesh.unitDisk_meshing_witness`.

## Source correspondence

`BMZ16a.tex` (`arXiv:2501.17103v1`):
* `\label{sss:choice_nodes_nl}`, Figure `\label{fig:Cxy}` (lines
  408–567, 1080–1092): `normalAuxNode2D`, `normalNodesInflow2D`, `normalNodesOutflow2D`,
  `norm_sub_le_normalNodesInflow2D_sub`, `norm_sub_le_normalNodesOutflow2D_sub`, `normalAuxNode1D`,
  `normalNodesInflow1D`, `normalNodesOutflow1D`, `normalAuxNode1D_one_sharpness`,
  `normalNodesInflow2D_literal_succ_counterexample`,
  `normalNodesInflow1D_literal_succ_counterexample`,
  `normalNodesInflow1D_ex3_literal_succ_counterexample`, `verticalStencilFamily`,
  `horizontalStencilFamily`, `exists_centered_verticalStencil`, `exists_centered_horizontalStencil`.
* Appendix A `\label{ap:mesh}`, `\label{eq:normal}` (lines 1540–1586):
  `abs_sub_le_of_lipschitzOnWith_step`, `not_skip_consecutive_gridLines`,
  `eq_of_gridLine_mem_uIoo_step`, `normalSearchFn`, `hasDerivAt_half_norm_sub_sq`,
  `exists_normalSearchFn_eq_zero_of_mul_nonpos`.

## Formalization Notes

* Lines 460–462 and 556–558: literally print
  $\{N(x_*, y_*), N'_2, \dots, N'_{R+1}\}$ and $\{N(x_*), N'_2, \dots, N'_{R+1}\}$ ($R + 1$
  distinct nodes), contradicting the $R$-node specification $\{N_1, \dots, N_R\}$ (lines 419–420,
  470, 565) and the five-node Example 3 stencil $\{-1, N'_2, \dots, N'_5\}$ at $R = 5$ (line 1091).
  Repaired as `Fin R` stencils $\{p, N'_2, \dots, N'_R\}$ in `normalNodesInflow2D` and
  `normalNodesInflow1D`, with cardinality counterexamples
  `normalNodesInflow2D_literal_succ_counterexample`,
  `normalNodesInflow1D_literal_succ_counterexample`, and
  `normalNodesInflow1D_ex3_literal_succ_counterexample`.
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

private lemma euclidean2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euclidean2_inner (u w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-! ### 1. 2D & 1D Normal-Line Node Selection, CFL Spacing, and Centered Stencils -/

section NormalLineNodes

/-- Auxiliary 2D normal-line node `N'_q` (`q : ℕ`) stepping by `C_x = E(v_0 / hx)` when
`|v_1| ≤ |v_0|` and `C_y = E(v_1 / hy)` when `|v_0| < |v_1|`, for `v = p - cStar`. -/
noncomputable def normalAuxNode2D (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (q : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  let v := p - cStar
  if |v 1| ≤ |v 0| then
    let cx : ℝ := (outwardRound (v 0 / hx) : ℝ)
    point2D (cStar 0 + (q : ℝ) * cx * hx) (cStar 1 + (q : ℝ) * cx * hx * (v 1 / v 0))
  else
    let cy : ℝ := (outwardRound (v 1 / hy) : ℝ)
    point2D (cStar 0 + (q : ℝ) * cy * hy * (v 0 / v 1)) (cStar 1 + (q : ℝ) * cy * hy)

lemma normalAuxNode2D_def (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (q : ℕ) :
    normalAuxNode2D cStar p hx hy q =
      let v := p - cStar
      if |v 1| ≤ |v 0| then
        let cx : ℝ := (outwardRound (v 0 / hx) : ℝ)
        point2D (cStar 0 + (q : ℝ) * cx * hx) (cStar 1 + (q : ℝ) * cx * hx * (v 1 / v 0))
      else
        let cy : ℝ := (outwardRound (v 1 / hy) : ℝ)
        point2D (cStar 0 + (q : ℝ) * cy * hy * (v 0 / v 1)) (cStar 1 + (q : ℝ) * cy * hy) := rfl

/-- Two-dimensional inflow/Dirichlet normal-line stencil `{p, N'_2, ..., N'_R}` indexed by
`Fin R`, dropping `N'_1` to preserve minimum spacing `‖p - cStar‖`. -/
noncomputable def normalNodesInflow2D (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    (R : ℕ) (i : Fin R) : EuclideanSpace ℝ (Fin 2) :=
  if i.val = 0 then p else normalAuxNode2D cStar p hx hy (i.val + 1)

lemma normalNodesInflow2D_def (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (R : ℕ) :
    normalNodesInflow2D cStar p hx hy R =
      fun i : Fin R ↦ if i.val = 0 then p else normalAuxNode2D cStar p hx hy (i.val + 1) := rfl

@[simp, grind =] lemma normalNodesInflow2D_apply (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    (R : ℕ) (i : Fin R) : normalNodesInflow2D cStar p hx hy R i =
      if i.val = 0 then p else normalAuxNode2D cStar p hx hy (i.val + 1) := rfl

/-- Two-dimensional outflow normal-line stencil `{N'_1, N'_2, ..., N'_R}` indexed by `Fin R`. -/
noncomputable def normalNodesOutflow2D (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    (R : ℕ) (i : Fin R) : EuclideanSpace ℝ (Fin 2) := normalAuxNode2D cStar p hx hy (i.val + 1)

lemma normalNodesOutflow2D_def (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (R : ℕ) :
    normalNodesOutflow2D cStar p hx hy R =
      fun i : Fin R ↦ normalAuxNode2D cStar p hx hy (i.val + 1) := rfl

@[simp, grind =] lemma normalNodesOutflow2D_apply (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    (R : ℕ) (i : Fin R) :
    normalNodesOutflow2D cStar p hx hy R i = normalAuxNode2D cStar p hx hy (i.val + 1) := rfl

private noncomputable def stepRatio2D (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) : ℝ :=
  let v := p - cStar
  if |v 1| ≤ |v 0| then (outwardRound (v 0 / hx) : ℝ) * hx / v 0
  else (outwardRound (v 1 / hy) : ℝ) * hy / v 1

private lemma coord_zero_ne_zero_of_abs_le {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hdom : |v 1| ≤ |v 0|) : v 0 ≠ 0 := by
  intro hv0; rw [hv0, abs_zero] at hdom; exact hv (ext_fin2 hv0 (abs_nonpos_iff.mp hdom))

private lemma coord_one_ne_zero_of_abs_lt {v : EuclideanSpace ℝ (Fin 2)}
    (hdom : |v 0| < |v 1|) : v 1 ≠ 0 := by
  intro hv1; rw [hv1, abs_zero] at hdom; exact (abs_nonneg _).not_gt hdom

private lemma one_le_stepRatio2D {cStar p : EuclideanSpace ℝ (Fin 2)} (hp : p - cStar ≠ 0)
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) : 1 ≤ stepRatio2D cStar p hx hy := by
  unfold stepRatio2D; dsimp only; split_ifs with hdom
  · exact one_le_outwardRound_mul_div (coord_zero_ne_zero_of_abs_le hp hdom) hhx
  · push Not at hdom; exact one_le_outwardRound_mul_div (coord_one_ne_zero_of_abs_lt hdom) hhy

private lemma normalAuxNode2D_eq_smul {cStar p : EuclideanSpace ℝ (Fin 2)} (hp : p - cStar ≠ 0)
    (hx hy : ℝ) (q : ℕ) : normalAuxNode2D cStar p hx hy q =
      cStar + ((q : ℝ) * stepRatio2D cStar p hx hy) • (p - cStar) := by
  rw [normalAuxNode2D_def]; unfold stepRatio2D; dsimp only; split_ifs with hdom
  · have hv0 : p 0 - cStar 0 ≠ 0 := by
      simpa only [PiLp.sub_apply] using coord_zero_ne_zero_of_abs_le hp hdom
    apply ext_fin2
    · simp only [point2D_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hv0]
    · simp only [point2D_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  · push Not at hdom
    have hv1 : p 1 - cStar 1 ≠ 0 := by
      simpa only [PiLp.sub_apply] using coord_one_ne_zero_of_abs_lt hdom
    apply ext_fin2
    · simp only [point2D_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    · simp only [point2D_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hv1]

/-- Every inflow normal-line node lies on `{cStar + s • (p - cStar) | s : ℝ}` with strictly
increasing positive parameters `s : Fin R → ℝ`. -/
theorem exists_strictMono_pos_param_normalNodesInflow2D {cStar p : EuclideanSpace ℝ (Fin 2)}
    (hp : p - cStar ≠ 0) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (R : ℕ) :
    ∃ s : Fin R → ℝ, StrictMono s ∧ (∀ i : Fin R, 0 < s i) ∧
      ∀ i : Fin R, normalNodesInflow2D cStar p hx hy R i = cStar + s i • (p - cStar) ∧
        normalNodesInflow2D cStar p hx hy R i ∈ {q | ∃ t : ℝ, q = cStar + t • (p - cStar)} := by
  have hα : 1 ≤ stepRatio2D cStar p hx hy := one_le_stepRatio2D hp hhx hhy
  refine ⟨fun i ↦ if i.val = 0 then 1 else ((i.val + 1 : ℕ) : ℝ) * stepRatio2D cStar p hx hy,
    ?_, ?_, ?_⟩
  · intro i j hij; dsimp only
    have hij_val : i.val < j.val := hij
    have hj0 : j.val ≠ 0 := by omega
    by_cases hi0 : i.val = 0 <;> simp only [hi0, hj0, ↓reduceIte]
    · have hj2 : (2 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ j.val + 1 by omega)
      nlinarith
    · exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.add_lt_add_right hij_val 1))
        (zero_lt_one.trans_le hα)
  · intro i; dsimp only; split_ifs
    · exact zero_lt_one
    · exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos i.val)) (zero_lt_one.trans_le hα)
  · intro i
    have heq : normalNodesInflow2D cStar p hx hy R i = cStar +
        (if i.val = 0 then 1 else ((i.val + 1 : ℕ) : ℝ) * stepRatio2D cStar p hx hy) •
          (p - cStar) := by
      rw [normalNodesInflow2D_apply]; split_ifs
      · simp
      · exact normalAuxNode2D_eq_smul hp hx hy (i.val + 1)
    exact ⟨heq, _, heq⟩

/-- Every outflow normal-line node lies on `{cStar + s • (p - cStar) | s : ℝ}` with strictly
increasing positive parameters `s : Fin R → ℝ`. -/
theorem exists_strictMono_pos_param_normalNodesOutflow2D {cStar p : EuclideanSpace ℝ (Fin 2)}
    (hp : p - cStar ≠ 0) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (R : ℕ) :
    ∃ s : Fin R → ℝ, StrictMono s ∧ (∀ i : Fin R, 0 < s i) ∧
      ∀ i : Fin R, normalNodesOutflow2D cStar p hx hy R i = cStar + s i • (p - cStar) ∧
        normalNodesOutflow2D cStar p hx hy R i ∈ {q | ∃ t : ℝ, q = cStar + t • (p - cStar)} := by
  have hα : 1 ≤ stepRatio2D cStar p hx hy := one_le_stepRatio2D hp hhx hhy
  refine ⟨fun i ↦ ((i.val + 1 : ℕ) : ℝ) * stepRatio2D cStar p hx hy,
    fun _ _ hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.add_lt_add_right hij 1))
      (zero_lt_one.trans_le hα),
    fun i ↦ mul_pos (Nat.cast_pos.mpr (Nat.succ_pos i.val)) (zero_lt_one.trans_le hα),
    fun i ↦ ⟨normalAuxNode2D_eq_smul hp hx hy (i.val + 1), _,
      normalAuxNode2D_eq_smul hp hx hy (i.val + 1)⟩⟩

/-- All `R` inflow normal-line nodes are pairwise distinct (`Function.Injective`). -/
theorem normalNodesInflow2D_injective {cStar p : EuclideanSpace ℝ (Fin 2)}
    (hp : p - cStar ≠ 0) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (R : ℕ) :
    Function.Injective (normalNodesInflow2D cStar p hx hy R) := by
  rcases exists_strictMono_pos_param_normalNodesInflow2D hp hhx hhy R with ⟨s, hmono, -, hrep⟩
  intro i j hij; rw [(hrep i).1, (hrep j).1, add_right_inj] at hij
  exact hmono.injective (smul_left_injective ℝ hp hij)

/-- All `R` outflow normal-line nodes are pairwise distinct (`Function.Injective`). -/
theorem normalNodesOutflow2D_injective {cStar p : EuclideanSpace ℝ (Fin 2)}
    (hp : p - cStar ≠ 0) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (R : ℕ) :
    Function.Injective (normalNodesOutflow2D cStar p hx hy R) := by
  rcases exists_strictMono_pos_param_normalNodesOutflow2D hp hhx hhy R with ⟨s, hmono, -, hrep⟩
  intro i j hij; rw [(hrep i).1, (hrep j).1, add_right_inj] at hij
  exact hmono.injective (smul_left_injective ℝ hp hij)

/-- Vertical grid-line alignment: when `cStar = gridNode2D xBar yBar hx hy r₀ s₀` and
`|(p - cStar) 1| ≤ |(p - cStar) 0|`, `N'_q` lies on `x = xBar + r_q * hx`. -/
theorem exists_gridLineX_normalAuxNode2D (xBar yBar hx hy : ℝ) (r₀ s₀ : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) (q : ℕ)
    (hdom : |(p - gridNode2D xBar yBar hx hy r₀ s₀) 1| ≤
      |(p - gridNode2D xBar yBar hx hy r₀ s₀) 0|) :
    ∃ r_q : ℤ,
      normalAuxNode2D (gridNode2D xBar yBar hx hy r₀ s₀) p hx hy q 0 = xBar + (r_q : ℝ) * hx := by
  refine ⟨r₀ + (q : ℤ) * outwardRound ((p - gridNode2D xBar yBar hx hy r₀ s₀) 0 / hx), ?_⟩
  rw [normalAuxNode2D_def]; dsimp only; split_ifs with hle
  · rw [point2D_zero, gridNode2D_apply_zero]; push_cast; ring
  · exact absurd hdom hle

/-- Horizontal grid-line alignment: when `cStar = gridNode2D xBar yBar hx hy r₀ s₀` and
`|(p - cStar) 0| < |(p - cStar) 1|`, `N'_q` lies on `y = yBar + s_q * hy`. -/
theorem exists_gridLineY_normalAuxNode2D (xBar yBar hx hy : ℝ) (r₀ s₀ : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) (q : ℕ)
    (hdom : |(p - gridNode2D xBar yBar hx hy r₀ s₀) 0| <
      |(p - gridNode2D xBar yBar hx hy r₀ s₀) 1|) :
    ∃ s_q : ℤ,
      normalAuxNode2D (gridNode2D xBar yBar hx hy r₀ s₀) p hx hy q 1 = yBar + (s_q : ℝ) * hy := by
  refine ⟨s₀ + (q : ℤ) * outwardRound ((p - gridNode2D xBar yBar hx hy r₀ s₀) 1 / hy), ?_⟩
  rw [normalAuxNode2D_def]; dsimp only; split_ifs with hle
  · exact absurd hle hdom.not_ge
  · rw [point2D_one, gridNode2D_apply_one]; push_cast; ring

/-- Consecutive auxiliary 2D normal-line nodes are separated by at least `‖p - cStar‖`. -/
theorem norm_sub_le_normalAuxNode2D_sub {cStar p : EuclideanSpace ℝ (Fin 2)}
    (hp : p - cStar ≠ 0) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (q : ℕ) :
    ‖p - cStar‖ ≤ ‖normalAuxNode2D cStar p hx hy (q + 1) - normalAuxNode2D cStar p hx hy q‖ := by
  have hα : 1 ≤ stepRatio2D cStar p hx hy := one_le_stepRatio2D hp hhx hhy
  rw [normalAuxNode2D_eq_smul hp hx hy (q + 1), normalAuxNode2D_eq_smul hp hx hy q,
    add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hgap : ((q + 1 : ℕ) : ℝ) * stepRatio2D cStar p hx hy -
      (q : ℝ) * stepRatio2D cStar p hx hy = stepRatio2D cStar p hx hy := by push_cast; ring
  rw [hgap, abs_of_nonneg (zero_le_one.trans hα)]; exact le_mul_of_one_le_left (norm_nonneg _) hα

/-- Fundamental 2D CFL spacing bound (inflow): for all `i : Fin R` with `i.val + 1 < R`,
consecutive inflow normal-line nodes are separated by at least `‖p - cStar‖`. -/
theorem norm_sub_le_normalNodesInflow2D_sub {cStar p : EuclideanSpace ℝ (Fin 2)}
    (hp : p - cStar ≠ 0) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {R : ℕ} (i : Fin R) (hi : i.val + 1 < R) :
    ‖p - cStar‖ ≤
      ‖normalNodesInflow2D cStar p hx hy R ⟨i.val + 1, hi⟩ -
        normalNodesInflow2D cStar p hx hy R i‖ := by
  have hα : 1 ≤ stepRatio2D cStar p hx hy := one_le_stepRatio2D hp hhx hhy
  by_cases hi0 : i.val = 0
  · simp only [normalNodesInflow2D_apply, hi0, zero_add, one_ne_zero, ↓reduceIte]
    rw [normalAuxNode2D_eq_smul hp hx hy 2]
    have hrew : cStar + (((2 : ℕ) : ℝ) * stepRatio2D cStar p hx hy) • (p - cStar) - p =
        (2 * stepRatio2D cStar p hx hy - 1) • (p - cStar) := by
      ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  · simp only [normalNodesInflow2D_apply, Nat.succ_ne_zero, hi0, ↓reduceIte]
    exact norm_sub_le_normalAuxNode2D_sub hp hhx hhy (i.val + 1)

/-- Fundamental 2D CFL spacing bound (outflow): for all `i : Fin R` with `i.val + 1 < R`,
consecutive outflow normal-line nodes are separated by at least `‖p - cStar‖`. -/
theorem norm_sub_le_normalNodesOutflow2D_sub {cStar p : EuclideanSpace ℝ (Fin 2)}
    (hp : p - cStar ≠ 0) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {R : ℕ} (i : Fin R) (hi : i.val + 1 < R) :
    ‖p - cStar‖ ≤
      ‖normalNodesOutflow2D cStar p hx hy R ⟨i.val + 1, hi⟩ -
        normalNodesOutflow2D cStar p hx hy R i‖ :=
  norm_sub_le_normalAuxNode2D_sub hp hhx hhy (i.val + 1)

/-- One-dimensional auxiliary extrapolation node `N'_q = x_* + q * E((p - x_*) / hx) * hx`. -/
noncomputable def normalAuxNode1D (xStar p hx : ℝ) (q : ℕ) : ℝ :=
  xStar + (q : ℝ) * (outwardRound ((p - xStar) / hx) : ℝ) * hx

lemma normalAuxNode1D_def (xStar p hx : ℝ) (q : ℕ) :
    normalAuxNode1D xStar p hx q =
      xStar + (q : ℝ) * (outwardRound ((p - xStar) / hx) : ℝ) * hx := rfl

@[simp, grind =] lemma normalAuxNode1D_zero (xStar p hx : ℝ) :
    normalAuxNode1D xStar p hx 0 = xStar := by simp [normalAuxNode1D]

/-- One-dimensional inflow extrapolation stencil `{p, N'_2, ..., N'_R}` indexed by `Fin R`. -/
noncomputable def normalNodesInflow1D (xStar p hx : ℝ) (R : ℕ) (i : Fin R) : ℝ :=
  if i.val = 0 then p else normalAuxNode1D xStar p hx (i.val + 1)

lemma normalNodesInflow1D_def (xStar p hx : ℝ) (R : ℕ) :
    normalNodesInflow1D xStar p hx R =
      fun i : Fin R ↦ if i.val = 0 then p else normalAuxNode1D xStar p hx (i.val + 1) := rfl

@[simp, grind =] lemma normalNodesInflow1D_apply (xStar p hx : ℝ) (R : ℕ) (i : Fin R) :
    normalNodesInflow1D xStar p hx R i =
      if i.val = 0 then p else normalAuxNode1D xStar p hx (i.val + 1) := rfl

/-- One-dimensional outflow extrapolation stencil `{N'_1, N'_2, ..., N'_R}` indexed by `Fin R`. -/
noncomputable def normalNodesOutflow1D (xStar p hx : ℝ) (R : ℕ) (i : Fin R) : ℝ :=
  normalAuxNode1D xStar p hx (i.val + 1)

lemma normalNodesOutflow1D_def (xStar p hx : ℝ) (R : ℕ) :
    normalNodesOutflow1D xStar p hx R =
      fun i : Fin R ↦ normalAuxNode1D xStar p hx (i.val + 1) := rfl

@[simp, grind =] lemma normalNodesOutflow1D_apply (xStar p hx : ℝ) (R : ℕ) (i : Fin R) :
    normalNodesOutflow1D xStar p hx R i = normalAuxNode1D xStar p hx (i.val + 1) := rfl

/-- Consecutive 1D auxiliary nodes satisfy `|p - xStar| ≤ |N'_{q+1} - N'_q|` for `0 < hx`. -/
theorem abs_sub_le_normalAuxNode1D_sub (xStar p : ℝ) {hx : ℝ} (hhx : 0 < hx) (q : ℕ) :
    |p - xStar| ≤ |normalAuxNode1D xStar p hx (q + 1) - normalAuxNode1D xStar p hx q| := by
  have hdiff : normalAuxNode1D xStar p hx (q + 1) - normalAuxNode1D xStar p hx q =
      (outwardRound ((p - xStar) / hx) : ℝ) * hx := by simp only [normalAuxNode1D]; push_cast; ring
  rw [hdiff, abs_mul, abs_of_pos hhx]
  have h1 := mul_le_mul_of_nonneg_right (abs_le_abs_cast_outwardRound ((p - xStar) / hx)) hhx.le
  rwa [abs_div, abs_of_pos hhx, div_mul_cancel₀ _ hhx.ne'] at h1

/-- Consecutive 1D inflow stencil nodes satisfy `|p - xStar| ≤ |N_{i+1} - N_i|` for `0 < hx`. -/
theorem abs_sub_le_normalNodesInflow1D_sub (xStar p : ℝ) {hx : ℝ} (hhx : 0 < hx)
    {R : ℕ} (i : Fin R) (hi : i.val + 1 < R) :
    |p - xStar| ≤ |normalNodesInflow1D xStar p hx R ⟨i.val + 1, hi⟩ -
      normalNodesInflow1D xStar p hx R i| := by
  by_cases hi0 : i.val = 0
  · simp only [normalNodesInflow1D_apply, hi0, zero_add, one_ne_zero, ↓reduceIte,
      normalAuxNode1D_def]
    rcases eq_or_ne (p - xStar) 0 with hv0 | hv0
    · rw [hv0, abs_zero]; exact abs_nonneg _
    · have hα : 1 ≤ (outwardRound ((p - xStar) / hx) : ℝ) * hx / (p - xStar) :=
        one_le_outwardRound_mul_div hv0 hhx
      let c := 2 * ((outwardRound ((p - xStar) / hx) : ℝ) * hx / (p - xStar)) - 1
      have hc1 : 1 ≤ c := by dsimp [c]; linarith
      have hrew : xStar + ((1 + 1 : ℕ) : ℝ) * (outwardRound ((p - xStar) / hx) : ℝ) * hx - p =
          c * (p - xStar) := by dsimp [c]; field_simp [hv0]; ring
      rw [hrew, abs_mul, abs_of_nonneg (zero_le_one.trans hc1)]
      exact le_mul_of_one_le_left (abs_nonneg _) hc1
  · simp only [normalNodesInflow1D_apply, Nat.succ_ne_zero, hi0, ↓reduceIte]
    exact abs_sub_le_normalAuxNode1D_sub xStar p hhx (i.val + 1)

/-- Consecutive 1D outflow stencil nodes satisfy `|p - xStar| ≤ |N_{i+1} - N_i|` for `0 < hx`. -/
theorem abs_sub_le_normalNodesOutflow1D_sub (xStar p : ℝ) {hx : ℝ} (hhx : 0 < hx)
    {R : ℕ} (i : Fin R) (hi : i.val + 1 < R) :
    |p - xStar| ≤ |normalNodesOutflow1D xStar p hx R ⟨i.val + 1, hi⟩ -
      normalNodesOutflow1D xStar p hx R i| :=
  abs_sub_le_normalAuxNode1D_sub xStar p hhx (i.val + 1)

/-- All `R` 1D inflow nodes are pairwise distinct when `p - xStar ≠ 0` and `0 < hx`. -/
theorem normalNodesInflow1D_injective {xStar p hx : ℝ} (hp : p - xStar ≠ 0) (hhx : 0 < hx)
    (R : ℕ) : Function.Injective (normalNodesInflow1D xStar p hx R) := by
  have hα : 1 ≤ (outwardRound ((p - xStar) / hx) : ℝ) * hx / (p - xStar) :=
    one_le_outwardRound_mul_div hp hhx
  have hparam : ∀ i : Fin R, normalNodesInflow1D xStar p hx R i = xStar +
      (if i.val = 0 then 1 else ((i.val + 1 : ℕ) : ℝ) *
        ((outwardRound ((p - xStar) / hx) : ℝ) * hx / (p - xStar))) * (p - xStar) := fun i ↦ by
    rw [normalNodesInflow1D_apply]; split_ifs
    · ring
    · simp only [normalAuxNode1D]; field_simp [hp]
  intro i j hij; rw [hparam i, hparam j, add_right_inj, mul_eq_mul_right_iff] at hij
  have hs := hij.resolve_right hp
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · simp only [hi, hj, ↓reduceIte] at hs
    nlinarith [show (2 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) by exact_mod_cast (show 2 ≤ j.val + 1 by omega)]
  · simp only [hi, hj, ↓reduceIte] at hs
    nlinarith [show (2 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) by exact_mod_cast (show 2 ≤ i.val + 1 by omega)]
  · simp only [hi, hj, ↓reduceIte] at hs
    have hα0 : (outwardRound ((p - xStar) / hx) : ℝ) * hx / (p - xStar) ≠ 0 := by linarith
    exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (mul_right_cancel₀ hα0 hs)))

/-- All `R` 1D outflow nodes are pairwise distinct when `p - xStar ≠ 0` and `0 < hx`. -/
theorem normalNodesOutflow1D_injective {xStar p hx : ℝ} (hp : p - xStar ≠ 0) (hhx : 0 < hx)
    (R : ℕ) : Function.Injective (normalNodesOutflow1D xStar p hx R) := by
  have hc : (outwardRound ((p - xStar) / hx) : ℝ) * hx ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (outwardRound_ne_zero (div_ne_zero hp hhx.ne'))) hhx.ne'
  intro i j hij
  simp only [normalNodesOutflow1D_apply, normalAuxNode1D_def, add_right_inj, mul_assoc] at hij
  exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (mul_right_cancel₀ hc hij)))

/-- Small-cut-cell 1D sharpness witness: for `xStar = -1 - (7 / 8) * hx`, `p = -1`, and `0 < hx`,
retaining `N'_1 = normalAuxNode1D xStar p hx 1` yields spacing `(1 / 8) * hx < (7 / 8) * hx =
|p - xStar|`, violating the minimum CFL spacing bound. -/
theorem normalAuxNode1D_one_sharpness {hx : ℝ} (hhx : 0 < hx) :
    let xStar := -1 - (7 / 8 : ℝ) * hx
    let p : ℝ := -1
    |normalAuxNode1D xStar p hx 1 - p| = (1 / 8 : ℝ) * hx ∧
      (1 / 8 : ℝ) * hx < (7 / 8 : ℝ) * hx ∧ |p - xStar| = (7 / 8 : ℝ) * hx := by
  dsimp only
  have hquot : (-1 - (-1 - (7 / 8 : ℝ) * hx)) / hx = 7 / 8 := by field_simp [hhx.ne']; ring
  have hceil : ⌈(7 / 8 : ℝ)⌉₊ = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.lt_ceil.mpr (by norm_num))
  have hround : outwardRound ((-1 - (-1 - (7 / 8 : ℝ) * hx)) / hx) = 1 := by
    rw [hquot, outwardRound_of_nonneg (by norm_num), hceil]; rfl
  have hdiff1 : normalAuxNode1D (-1 - (7 / 8 : ℝ) * hx) (-1) hx 1 - (-1) = (1 / 8 : ℝ) * hx := by
    rw [normalAuxNode1D_def, hround]; push_cast; ring
  have hdiff2 : (-1 : ℝ) - (-1 - (7 / 8 : ℝ) * hx) = (7 / 8 : ℝ) * hx := by ring
  exact ⟨by rw [hdiff1, abs_of_pos (by positivity)], by linarith,
    by rw [hdiff2, abs_of_pos (by positivity)]⟩

/-- Counterexample to the literal `(R + 1)`-node 2D inflow stencil `{p, N'_2, ..., N'_{R+1}}` in
`\eqref{eq:nodesinflow}` (`BMZ16a.tex:461`): whenever `p ≠ cStar` and `0 < hx, hy`, the literal
stencil has `R + 1 ≠ R` distinct points whereas `normalNodesInflow2D ... R` has `R` points. -/
theorem normalNodesInflow2D_literal_succ_counterexample {cStar p : EuclideanSpace ℝ (Fin 2)}
    (hp : p - cStar ≠ 0) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (R : ℕ) :
    let literal2D : Finset (EuclideanSpace ℝ (Fin 2)) := insert p
      (Finset.image (fun k : Fin R ↦ normalAuxNode2D cStar p hx hy (k.val + 2)) Finset.univ)
    literal2D = Finset.image (normalNodesInflow2D cStar p hx hy (R + 1)) Finset.univ ∧
      literal2D.card = R + 1 ∧
      (Finset.image (normalNodesInflow2D cStar p hx hy R) Finset.univ).card = R ∧
      R + 1 ≠ R := by
  intro literal2D
  have hset : literal2D =
      Finset.image (normalNodesInflow2D cStar p hx hy (R + 1)) Finset.univ := by
    ext q; simp only [literal2D, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      normalNodesInflow2D_apply]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨⟨0, Nat.succ_pos R⟩, by simp⟩
      · exact ⟨⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      by_cases hi0 : i.val = 0
      · exact Or.inl (by simp [hi0])
      · exact Or.inr ⟨⟨i.val - 1, by omega⟩, by simp only [hi0, ↓reduceIte]; congr 1; omega⟩
  have hcardSucc :
      (Finset.image (normalNodesInflow2D cStar p hx hy (R + 1)) Finset.univ).card = R + 1 := by
    rw [Finset.card_image_of_injective Finset.univ (normalNodesInflow2D_injective hp hhx hhy _),
      Finset.card_fin]
  have hcardR :
      (Finset.image (normalNodesInflow2D cStar p hx hy R) Finset.univ).card = R := by
    rw [Finset.card_image_of_injective Finset.univ (normalNodesInflow2D_injective hp hhx hhy R),
      Finset.card_fin]
  exact ⟨hset, hset ▸ hcardSucc, hcardR, Nat.succ_ne_self R⟩

/-- Counterexample to the literal `(R + 1)`-node 1D inflow stencil `{p, N'_2, ..., N'_{R+1}}` in
`\eqref{eq:nodesinflow1d}` (`BMZ16a.tex:557`): whenever `p ≠ xStar` and `0 < hx`, the literal
stencil has `R + 1 ≠ R` distinct points whereas `normalNodesInflow1D ... R` has `R` points. -/
theorem normalNodesInflow1D_literal_succ_counterexample {xStar p hx : ℝ} (hp : p - xStar ≠ 0)
    (hhx : 0 < hx) (R : ℕ) :
    let literal1D : Finset ℝ := insert p
      (Finset.image (fun k : Fin R ↦ normalAuxNode1D xStar p hx (k.val + 2)) Finset.univ)
    literal1D = Finset.image (normalNodesInflow1D xStar p hx (R + 1)) Finset.univ ∧
      literal1D.card = R + 1 ∧
      (Finset.image (normalNodesInflow1D xStar p hx R) Finset.univ).card = R ∧
      R + 1 ≠ R := by
  intro literal1D
  have hset : literal1D = Finset.image (normalNodesInflow1D xStar p hx (R + 1)) Finset.univ := by
    ext q; simp only [literal1D, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      normalNodesInflow1D_apply]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨⟨0, Nat.succ_pos R⟩, by simp⟩
      · exact ⟨⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      by_cases hi0 : i.val = 0
      · exact Or.inl (by simp [hi0])
      · exact Or.inr ⟨⟨i.val - 1, by omega⟩, by simp only [hi0, ↓reduceIte]; congr 1; omega⟩
  have hcardSucc :
      (Finset.image (normalNodesInflow1D xStar p hx (R + 1)) Finset.univ).card = R + 1 := by
    rw [Finset.card_image_of_injective Finset.univ (normalNodesInflow1D_injective hp hhx _),
      Finset.card_fin]
  have hcardR : (Finset.image (normalNodesInflow1D xStar p hx R) Finset.univ).card = R := by
    rw [Finset.card_image_of_injective Finset.univ (normalNodesInflow1D_injective hp hhx R),
      Finset.card_fin]
  exact ⟨hset, hset ▸ hcardSucc, hcardR, Nat.succ_ne_self R⟩

/-- Example 3 (`k = 1 / 8`, `R = 5`, `hx = 1`) specialization: literal `{N(x_*), N'_2, ..., N'_6}`
yields `6` distinct nodes instead of the five-node stencil `{-1, N'_2, ..., N'_5}`. -/
theorem normalNodesInflow1D_ex3_literal_succ_counterexample :
    (Finset.image (normalNodesInflow1D (-1 - (7 / 8 : ℝ) * 1) (-1) 1 6) Finset.univ).card = 6 ∧
      (Finset.image (normalNodesInflow1D (-1 - (7 / 8 : ℝ) * 1) (-1) 1 5) Finset.univ).card = 5 ∧
      (6 : ℕ) ≠ 5 := by
  have h := normalNodesInflow1D_literal_succ_counterexample (xStar := -1 - (7 / 8 : ℝ) * 1)
    (p := -1) (hx := 1) (by norm_num) zero_lt_one 5
  exact ⟨h.1 ▸ h.2.1, h.2.2.1, by decide⟩

/-- Family `𝒜` of consecutive `R`-cell vertical interior stencils `{j, ..., j + R - 1}` in
column `x_r`. -/
def verticalStencilFamily (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ)
    (r : ℤ) (R : ℕ) : Set (Finset ℤ) :=
  {A | (∃ j : ℤ, A = Finset.Ico j (j + (R : ℤ))) ∧
    ∀ s ∈ A, gridNode2D xBar yBar hx hy r s ∈ interiorNodes2D Ω xBar yBar hx hy}

lemma verticalStencilFamily_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ)
    (r : ℤ) (R : ℕ) : verticalStencilFamily Ω xBar yBar hx hy r R =
      {A | (∃ j : ℤ, A = Finset.Ico j (j + (R : ℤ))) ∧
        ∀ s ∈ A, gridNode2D xBar yBar hx hy r s ∈ interiorNodes2D Ω xBar yBar hx hy} := rfl

@[simp, grind =] lemma mem_verticalStencilFamily_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} {r : ℤ} {R : ℕ} {A : Finset ℤ} :
    A ∈ verticalStencilFamily Ω xBar yBar hx hy r R ↔
      (∃ j : ℤ, A = Finset.Ico j (j + (R : ℤ))) ∧
        ∀ s ∈ A, gridNode2D xBar yBar hx hy r s ∈ Ω := by
  simp [verticalStencilFamily]

/-- Family `𝒜` of consecutive `R`-cell horizontal interior stencils `{j, ..., j + R - 1}` in
row `y_s`. -/
def horizontalStencilFamily (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ)
    (s : ℤ) (R : ℕ) : Set (Finset ℤ) :=
  {A | (∃ j : ℤ, A = Finset.Ico j (j + (R : ℤ))) ∧
    ∀ r ∈ A, gridNode2D xBar yBar hx hy r s ∈ interiorNodes2D Ω xBar yBar hx hy}

lemma horizontalStencilFamily_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (xBar yBar hx hy : ℝ)
    (s : ℤ) (R : ℕ) : horizontalStencilFamily Ω xBar yBar hx hy s R =
      {A | (∃ j : ℤ, A = Finset.Ico j (j + (R : ℤ))) ∧
        ∀ r ∈ A, gridNode2D xBar yBar hx hy r s ∈ interiorNodes2D Ω xBar yBar hx hy} := rfl

@[simp, grind =] lemma mem_horizontalStencilFamily_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {xBar yBar hx hy : ℝ} {s : ℤ} {R : ℕ} {A : Finset ℤ} :
    A ∈ horizontalStencilFamily Ω xBar yBar hx hy s R ↔
      (∃ j : ℤ, A = Finset.Ico j (j + (R : ℤ))) ∧
        ∀ r ∈ A, gridNode2D xBar yBar hx hy r s ∈ Ω := by
  simp [horizontalStencilFamily]

private lemma finite_ico_stencils (coordBar : ℝ) {h : ℝ} (hh : 0 < h) (R : ℕ) {P : ℤ → Prop}
    {M : ℝ} (hP : ∀ j : ℤ, P j → |coordBar + (j : ℝ) * h| ≤ M) :
    {A : Finset ℤ | (∃ j : ℤ, A = Finset.Ico j (j + (R : ℤ))) ∧ ∀ idx ∈ A, P idx}.Finite := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · refine (Set.finite_singleton (∅ : Finset ℤ)).subset ?_; rintro _ ⟨⟨j, rfl⟩, _⟩; simp
  · refine ((Set.finite_Icc ⌊(-M - coordBar) / h⌋ ⌈(M - coordBar) / h⌉).image
      (fun j : ℤ ↦ Finset.Ico j (j + (R : ℤ)))).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hmem⟩
    rcases abs_le.mp (hP j (hmem j (Finset.left_mem_Ico.mpr (by omega)))) with ⟨hl, hu⟩
    exact ⟨j, ⟨Int.cast_le.mp ((Int.floor_le _).trans ((div_le_iff₀ hh).mpr (by linarith))),
      Int.cast_le.mp (((le_div_iff₀ hh).mpr (by linarith)).trans (Int.le_ceil _))⟩, rfl⟩

/-- Over any nonempty finite family `𝒜` of index stencils, there exists `S ∈ 𝒜` minimizing
`∑ idx ∈ A, |coordBar + idx * h - target|`. -/
theorem exists_min_stencil_offset_sum {𝒜 : Set (Finset ℤ)} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (coordBar h target : ℝ) :
    ∃ S ∈ 𝒜, ∀ A ∈ 𝒜,
      (∑ idx ∈ S, |coordBar + (idx : ℝ) * h - target|) ≤
        ∑ idx ∈ A, |coordBar + (idx : ℝ) * h - target| := by
  rcases Finset.exists_min_image hfin.toFinset
      (fun A : Finset ℤ ↦ ∑ idx ∈ A, |coordBar + (idx : ℝ) * h - target|)
      (hfin.toFinset_nonempty.mpr hne) with ⟨S, hS_mem, hS_min⟩
  exact ⟨S, hfin.mem_toFinset.mp hS_mem, fun A hA ↦ hS_min A (hfin.mem_toFinset.mpr hA)⟩

/-- Existence of a maximally centered `R`-cell vertical interior stencil `S_q ∈ 𝒜` minimizing
`∑ s ∈ A, |y_s - yTilde|` on a bounded domain `Ω`. -/
theorem exists_centered_verticalStencil {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded Ω) (xBar yBar hx : ℝ) {hy : ℝ} (hhy : 0 < hy)
    (r : ℤ) (R : ℕ) (yTilde : ℝ) (hne : (verticalStencilFamily Ω xBar yBar hx hy r R).Nonempty) :
    ∃ S ∈ verticalStencilFamily Ω xBar yBar hx hy r R,
      ∀ A ∈ verticalStencilFamily Ω xBar yBar hx hy r R,
        (∑ s ∈ S, |yBar + (s : ℝ) * hy - yTilde|) ≤ ∑ s ∈ A, |yBar + (s : ℝ) * hy - yTilde| := by
  rcases hbdd.exists_pos_norm_le with ⟨M, _, hM⟩
  have hfin : (verticalStencilFamily Ω xBar yBar hx hy r R).Finite :=
    (finite_ico_stencils yBar hhy R (M := M) fun j hj ↦
      (PiLp.norm_apply_le (gridNode2D xBar yBar hx hy r j) 1).trans (hM _ hj)).subset
      fun _ hA ↦ mem_verticalStencilFamily_iff.mp hA
  exact exists_min_stencil_offset_sum hfin hne yBar hy yTilde

/-- Existence of a maximally centered `R`-cell horizontal interior stencil `S_q ∈ 𝒜` minimizing
`∑ r ∈ A, |x_r - xTilde|` on a bounded domain `Ω`. -/
theorem exists_centered_horizontalStencil {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded Ω) (xBar yBar : ℝ) {hx : ℝ} (hhx : 0 < hx) (hy : ℝ)
    (s : ℤ) (R : ℕ) (xTilde : ℝ) (hne : (horizontalStencilFamily Ω xBar yBar hx hy s R).Nonempty) :
    ∃ S ∈ horizontalStencilFamily Ω xBar yBar hx hy s R,
      ∀ A ∈ horizontalStencilFamily Ω xBar yBar hx hy s R,
        (∑ r ∈ S, |xBar + (r : ℝ) * hx - xTilde|) ≤ ∑ r ∈ A, |xBar + (r : ℝ) * hx - xTilde| := by
  rcases hbdd.exists_pos_norm_le with ⟨M, _, hM⟩
  have hfin : (horizontalStencilFamily Ω xBar yBar hx hy s R).Finite :=
    (finite_ico_stencils xBar hhx R (M := M) fun j hj ↦
      (PiLp.norm_apply_le (gridNode2D xBar yBar hx hy j s) 0).trans (hM _ hj)).subset
      fun _ hA ↦ mem_horizontalStencilFamily_iff.mp hA
  exact exists_min_stencil_offset_sum hfin hne xBar hx xTilde

end NormalLineNodes

/-! ### 2. Lipschitz Boundary Intersection and Normal Search -/

section MeshIntersectionAndNormalSearch

/-- Component Lipschitz step bound: if `α_c` is `L`-Lipschitz on `[a, b]` with `0 < L` and
`0 ≤ h`, then for `Δs = h / L` and `s ∈ [a, b - Δs]`, `|α_c(s + Δs) - α_c(s)| ≤ h`. -/
theorem abs_sub_le_of_lipschitzOnWith_step {α_c : ℝ → ℝ} {L : NNReal} {a b h : ℝ}
    (hLip : LipschitzOnWith L α_c (Set.Icc a b)) (hL : 0 < (L : ℝ)) (hh : 0 ≤ h)
    {s : ℝ} (hs : s ∈ Set.Icc a (b - h / (L : ℝ))) : |α_c (s + h / (L : ℝ)) - α_c s| ≤ h := by
  have hΔ : 0 ≤ h / (L : ℝ) := div_nonneg hh hL.le
  have hdist := hLip.dist_le_mul (s + h / (L : ℝ))
    ⟨hs.1.trans (le_add_of_nonneg_right hΔ), by linarith [hs.2]⟩ s
    ⟨hs.1, hs.2.trans (sub_le_self b hΔ)⟩
  rwa [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hΔ,
    mul_div_cancel₀ h hL.ne'] at hdist

/-- Horizontal component Lipschitz step bound for `α : ℝ → EuclideanSpace ℝ (Fin 2)`. -/
theorem abs_coord_zero_sub_le_hx_of_lipschitzOnWith {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {Lx : NNReal} {a b hx : ℝ} (hLip : LipschitzOnWith Lx (fun s ↦ α s 0) (Set.Icc a b))
    (hLx : 0 < (Lx : ℝ)) (hhx : 0 ≤ hx) {s : ℝ} (hs : s ∈ Set.Icc a (b - hx / (Lx : ℝ))) :
    |α (s + hx / (Lx : ℝ)) 0 - α s 0| ≤ hx :=
  abs_sub_le_of_lipschitzOnWith_step hLip hLx hhx hs

/-- Vertical component Lipschitz step bound for `α : ℝ → EuclideanSpace ℝ (Fin 2)`. -/
theorem abs_coord_one_sub_le_hy_of_lipschitzOnWith {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {Ly : NNReal} {a b hy : ℝ} (hLip : LipschitzOnWith Ly (fun s ↦ α s 1) (Set.Icc a b))
    (hLy : 0 < (Ly : ℝ)) (hhy : 0 ≤ hy) {s : ℝ} (hs : s ∈ Set.Icc a (b - hy / (Ly : ℝ))) :
    |α (s + hy / (Ly : ℝ)) 1 - α s 1| ≤ hy :=
  abs_sub_le_of_lipschitzOnWith_step hLip hLy hhy hs

/-- No two consecutive mesh lines `coordBar + r * h < coordBar + (r + 1) * h` can be skipped in
a single Lipschitz parameter step `Δs = h / L`. -/
theorem not_skip_consecutive_gridLines {α_c : ℝ → ℝ} {L : NNReal} {a b coordBar h : ℝ}
    (hLip : LipschitzOnWith L α_c (Set.Icc a b)) (hL : 0 < (L : ℝ)) (hh : 0 ≤ h)
    {s : ℝ} (hs : s ∈ Set.Icc a (b - h / (L : ℝ))) (r : ℤ) :
    ¬ (min (α_c s) (α_c (s + h / (L : ℝ))) < coordBar + (r : ℝ) * h ∧
        coordBar + ((r + 1 : ℤ) : ℝ) * h ≤ max (α_c s) (α_c (s + h / (L : ℝ)))) ∧
      ¬ (min (α_c s) (α_c (s + h / (L : ℝ))) ≤ coordBar + (r : ℝ) * h ∧
        coordBar + ((r + 1 : ℤ) : ℝ) * h < max (α_c s) (α_c (s + h / (L : ℝ)))) := by
  have hstep := abs_sub_le_of_lipschitzOnWith_step hLip hL hh hs
  have hspan : max (α_c s) (α_c (s + h / (L : ℝ))) - min (α_c s) (α_c (s + h / (L : ℝ))) ≤ h := by
    rw [max_sub_min_eq_abs (α_c s) (α_c (s + h / (L : ℝ)))]; exact hstep
  have hgap : (coordBar + ((r + 1 : ℤ) : ℝ) * h) - (coordBar + (r : ℝ) * h) = h := by
    push_cast; ring
  constructor <;> rintro ⟨h1, h2⟩ <;> linarith

/-- At most one grid line `coordBar + r * h` (`0 < h`) can lie strictly between `α_c(s)` and
`α_c(s + Δs)` in a single step `Δs = h / L`. -/
theorem eq_of_gridLine_mem_uIoo_step {α_c : ℝ → ℝ} {L : NNReal} {a b coordBar h : ℝ}
    (hLip : LipschitzOnWith L α_c (Set.Icc a b)) (hL : 0 < (L : ℝ)) (hh : 0 < h)
    {s : ℝ} (hs : s ∈ Set.Icc a (b - h / (L : ℝ))) {r₁ r₂ : ℤ}
    (hr₁ : coordBar + (r₁ : ℝ) * h ∈ Set.uIoo (α_c s) (α_c (s + h / (L : ℝ))))
    (hr₂ : coordBar + (r₂ : ℝ) * h ∈ Set.uIoo (α_c s) (α_c (s + h / (L : ℝ)))) : r₁ = r₂ := by
  have hstep := abs_sub_le_of_lipschitzOnWith_step hLip hL hh.le hs
  have hspan : max (α_c s) (α_c (s + h / (L : ℝ))) - min (α_c s) (α_c (s + h / (L : ℝ))) ≤ h := by
    rw [max_sub_min_eq_abs (α_c s) (α_c (s + h / (L : ℝ)))]; exact hstep
  rw [Set.uIoo] at hr₁ hr₂
  have hdiff : |(coordBar + (r₁ : ℝ) * h) - (coordBar + (r₂ : ℝ) * h)| < 1 * h := by
    rw [one_mul, abs_lt]
    exact ⟨by linarith [hr₁.1, hr₂.2, hspan], by linarith [hr₁.2, hr₂.1, hspan]⟩
  rw [abs_grid_diff coordBar h hh] at hdiff
  have hlt1 : |r₁ - r₂| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hdiff hh.le
  rcases abs_lt.mp hlt1 with ⟨hlo, hhi⟩; omega

/-- Boundary-normal search function `f(s) = ⟪deriv α s, α s - cStar⟫`. -/
noncomputable def normalSearchFn (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (cStar : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ := inner ℝ (deriv α s) (α s - cStar)

lemma normalSearchFn_def (α : ℝ → EuclideanSpace ℝ (Fin 2)) (cStar : EuclideanSpace ℝ (Fin 2)) :
    normalSearchFn α cStar = fun s ↦ inner ℝ (deriv α s) (α s - cStar) := rfl

@[simp, grind =] lemma normalSearchFn_apply (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (cStar : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    normalSearchFn α cStar s = inner ℝ (deriv α s) (α s - cStar) := rfl

/-- Coordinate formula `f(s) = α'_x(s) * (α_x(s) - x_*) + α'_y(s) * (α_y(s) - y_*)`. -/
theorem normalSearchFn_eq_coord (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (cStar : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : normalSearchFn α cStar s =
      deriv α s 0 * (α s 0 - cStar 0) + deriv α s 1 * (α s 1 - cStar 1) :=
  euclidean2_inner (deriv α s) (α s - cStar)

/-- Variational derivative identity: for `α` differentiable at `s`, `normalSearchFn α cStar s` is
the derivative of `t ↦ (1 / 2) * ‖α t - cStar‖ ^ 2` at `s`. -/
theorem hasDerivAt_half_norm_sub_sq {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {cStar : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hα : DifferentiableAt ℝ α s) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ‖α t - cStar‖ ^ 2) (normalSearchFn α cStar s) s :=
  hasDerivAt_half_norm_sub_sq_inner hα

/-- Intermediate-value root existence for `normalSearchFn α cStar` on `[s₁, s₂]` (`s₁ ≤ s₂`)
under `normalSearchFn α cStar s₁ * normalSearchFn α cStar s₂ ≤ 0`. -/
theorem exists_normalSearchFn_eq_zero_of_mul_nonpos {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {cStar : EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hcont : ContinuousOn (normalSearchFn α cStar) (Set.Icc s₁ s₂))
    (hsign : normalSearchFn α cStar s₁ * normalSearchFn α cStar s₂ ≤ 0) :
    ∃ s ∈ Set.Icc s₁ s₂, normalSearchFn α cStar s = 0 := by
  rcases lt_trichotomy (normalSearchFn α cStar s₁) 0 with h1_neg | h1_zero | h1_pos
  · have h2_nonneg : 0 ≤ normalSearchFn α cStar s₂ := by
      by_contra h2_neg; push Not at h2_neg; linarith [mul_pos_of_neg_of_neg h1_neg h2_neg]
    exact intermediate_value_Icc hs hcont ⟨h1_neg.le, h2_nonneg⟩
  · exact ⟨s₁, ⟨le_rfl, hs⟩, h1_zero⟩
  · have h2_nonpos : normalSearchFn α cStar s₂ ≤ 0 := by
      by_contra h2_pos; push Not at h2_pos; linarith [mul_pos h1_pos h2_pos]
    exact intermediate_value_Icc' hs hcont ⟨h2_nonpos, h1_pos.le⟩

/-- Intended-domain non-vacuity witness on the curved 2D open unit disk `Metric.ball 0 1 ⊆ ℝ²`
with mesh spacing `hx = hy = 1 / 2`. -/
theorem unitDisk_meshing_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let cStar := gridNode2D 0 0 (1 / 2) (1 / 2) 2 0
    Ω.Nonempty ∧ Ω ≠ Set.univ ∧ Bornology.IsBounded Ω ∧
      gridNode2D 0 0 (1 / 2) (1 / 2) 0 0 ∈ interiorNodes2D Ω 0 0 (1 / 2) (1 / 2) ∧
      cStar ∈ ghostCells Ω 0 0 (1 / 2) (1 / 2) 1 ∧
      (verticalStencilFamily Ω 0 0 (1 / 2) (1 / 2) 0 2).Nonempty := by
  dsimp only
  have hmem_of_sq : ∀ r s : ℤ, ((r : ℝ) / 2) ^ 2 + ((s : ℝ) / 2) ^ 2 < 1 →
      gridNode2D 0 0 (1 / 2) (1 / 2) r s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro r s hrs; rw [Metric.mem_ball, dist_zero_right]; by_contra! hge
    have hsq : 1 ≤ ‖gridNode2D 0 0 (1 / 2) (1 / 2) r s‖ ^ 2 := by
      simpa using pow_le_pow_left₀ zero_le_one hge 2
    rw [euclidean2_norm_sq, gridNode2D_apply_zero, gridNode2D_apply_one] at hsq
    linarith [show (0 + (r : ℝ) * (1 / 2)) ^ 2 + (0 + (s : ℝ) * (1 / 2)) ^ 2 =
      ((r : ℝ) / 2) ^ 2 + ((s : ℝ) / 2) ^ 2 by ring]
  have h0_mem := hmem_of_sq 0 0 (by norm_num)
  have h2_notMem : gridNode2D 0 0 (1 / 2) (1 / 2) 2 0 ∉
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖gridNode2D 0 0 (1 / 2) (1 / 2) 2 0‖ ^ 2 = 1 ^ 2 := by
      rw [euclidean2_norm_sq]; norm_num
    linarith [(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq]
  refine ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, fun huniv ↦ h2_notMem (huniv ▸ Set.mem_univ _),
    Metric.isBounded_ball, gridNode2D_mem_interiorNodes2D_iff.mpr h0_mem,
    Or.inl ((mem_ghostCellsX_iff_exists_step (by norm_num)).mpr
      ⟨h2_notMem, 1, by norm_num, by norm_num, hmem_of_sq 1 0 (by norm_num)⟩),
    ⟨Finset.Ico (-1) 1, mem_verticalStencilFamily_iff.mpr ⟨⟨-1, by norm_num⟩, fun s hs ↦ ?_⟩⟩⟩
  rw [Finset.mem_Ico] at hs
  rcases (show s = -1 ∨ s = 0 by omega) with rfl | rfl
  · exact hmem_of_sq 0 (-1) (by norm_num)
  · exact h0_mem

end MeshIntersectionAndNormalSearch

end Papers.arxiv_2501_17103.CartesianMesh
