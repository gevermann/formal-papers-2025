module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill A. Chertoganov, Valery I. Shipalov,
   "High-precision newton-kantorovich method for nonlinear integral equations",
   arXiv:2510.27302, https://arxiv.org/abs/2510.27302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Interval.Subdivision
public import PaperLib.Topology.PL.Interval
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Grid Discretization, Piecewise-Linear Interpolation, and Iterative Quadrature

Formalizes the numerical grid discretization, piecewise-linear nodal interpolation, stability and
second-order accuracy bounds, discrete Volterra quadrature operator, and bounded Picard-type
iterative grid update from Sections 2 and 4 of Chertoganov–Shipalov (`arXiv:2510.27302`).

## Main declarations

* **Grid supremum norm & interpolation stability**:
  `Papers.arxiv_2510_27302.gridSupNorm`, `Papers.arxiv_2510_27302.gridSupDist`,
  `Papers.arxiv_2510_27302.gridSupNorm_eq_norm`,
  `Papers.arxiv_2510_27302.gridSupDist_eq_dist`,
  `Papers.arxiv_2510_27302.polygonalInterp_eq_cell_formula`,
  `Papers.arxiv_2510_27302.polygonalInterp_clamped_left`,
  `Papers.arxiv_2510_27302.polygonalInterp_clamped_right`,
  `Papers.arxiv_2510_27302.inf'_le_polygonalInterp`,
  `Papers.arxiv_2510_27302.polygonalInterp_le_sup'`,
  `Papers.arxiv_2510_27302.abs_polygonalInterp_le_gridSupNorm`,
  `Papers.arxiv_2510_27302.abs_polygonalInterp_sub_le_gridSupDist`.
* **Second-order interpolation accuracy**:
  `Papers.arxiv_2510_27302.abs_sub_polygonalInterp_le_of_hasDerivWithinAt`,
  `Papers.arxiv_2510_27302.abs_sub_polygonalInterp_le_of_contDiffOn`.
* **Discrete integral & iterative grid update**:
  `Papers.arxiv_2510_27302.discreteIntegral`,
  `Papers.arxiv_2510_27302.discreteIntegral_pos`,
  `Papers.arxiv_2510_27302.picardGridStep`,
  `Papers.arxiv_2510_27302.picardGridRun`,
  `Papers.arxiv_2510_27302.gridSupDist_picardGridStep_le`,
  `Papers.arxiv_2510_27302.exists_picardGridRun_stop_of_contraction`,
  `Papers.arxiv_2510_27302.exists_picardGridRun_stop_of_lipschitz`,
  `Papers.arxiv_2510_27302.unitTestGrid`,
  `Papers.arxiv_2510_27302.unitTestGrid_picardGridRun_stop_witness`.

## Source correspondence

* Section 2 (discretization and iterative quadrature update) and Section 4 (unit-test stability,
  positivity, boundary clamping, and the iterative procedure):
  `gridSupNorm`, `gridSupDist`, `polygonalInterp_*`, `abs_sub_polygonalInterp_le_*`,
  `discreteIntegral`, `discreteIntegral_pos`, `picardGridStep`, `picardGridRun`, `unitTestGrid`.
-/

public section

namespace Papers.arxiv_2510_27302

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Grid Supremum Norm, Piecewise-Linear Interpolation, and Stability -/

section GridInterpolation

/-- Discrete supremum norm `max_i |u i|` on nodal grid vectors `Fin (N + 2) → ℝ`. -/
noncomputable def gridSupNorm {N : ℕ} (u : Fin (N + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i|)

/-- Definitional expansion of `gridSupNorm`. -/
theorem gridSupNorm_def {N : ℕ} (u : Fin (N + 2) → ℝ) :
    gridSupNorm u = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i|) := by rfl

/-- Discrete supremum distance `max_i |u i - v i|` between nodal vectors on `Fin (N + 2)`. -/
noncomputable def gridSupDist {N : ℕ} (u v : Fin (N + 2) → ℝ) : ℝ :=
  gridSupNorm (u - v)

/-- Definitional expansion of `gridSupDist`. -/
theorem gridSupDist_def {N : ℕ} (u v : Fin (N + 2) → ℝ) :
    gridSupDist u v = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i - v i|) := by rfl

@[simp]
theorem gridSupNorm_zero {N : ℕ} : gridSupNorm (0 : Fin (N + 2) → ℝ) = 0 := by
  simp [gridSupNorm_def]

/-- Nonnegativity of `gridSupNorm u`. -/
theorem gridSupNorm_nonneg {N : ℕ} (u : Fin (N + 2) → ℝ) : 0 ≤ gridSupNorm u :=
  (abs_nonneg (u 0)).trans (Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_univ (0 : Fin (N + 2))))

/-- Each nodal absolute value `|u i|` is bounded above by `gridSupNorm u`. -/
theorem abs_apply_le_gridSupNorm {N : ℕ} (u : Fin (N + 2) → ℝ) (i : Fin (N + 2)) :
    |u i| ≤ gridSupNorm u :=
  Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_univ i)

/-- Equivalence between `gridSupNorm u ≤ c` and pointwise bounds `∀ i, |u i| ≤ c`. -/
theorem gridSupNorm_le_iff {N : ℕ} {u : Fin (N + 2) → ℝ} {c : ℝ} :
    gridSupNorm u ≤ c ↔ ∀ i : Fin (N + 2), |u i| ≤ c := by
  refine ⟨fun h i ↦ (abs_apply_le_gridSupNorm u i).trans h, fun h ↦ ?_⟩
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ h i

/-- Absolute homogeneity `gridSupNorm (c • u) = |c| * gridSupNorm u`. -/
theorem gridSupNorm_smul {N : ℕ} (c : ℝ) (u : Fin (N + 2) → ℝ) :
    gridSupNorm (c • u) = |c| * gridSupNorm u := by
  apply le_antisymm
  · rw [gridSupNorm_le_iff]
    intro i
    simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using
      mul_le_mul_of_nonneg_left (abs_apply_le_gridSupNorm u i) (abs_nonneg c)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |u j|)
    rw [gridSupNorm_def, hi, ← abs_mul]
    exact abs_apply_le_gridSupNorm (c • u) i

/-- Nonnegativity of `gridSupDist u v`. -/
theorem gridSupDist_nonneg {N : ℕ} (u v : Fin (N + 2) → ℝ) : 0 ≤ gridSupDist u v :=
  gridSupNorm_nonneg (u - v)

@[simp]
theorem gridSupDist_self {N : ℕ} (u : Fin (N + 2) → ℝ) : gridSupDist u u = 0 := by
  simp [gridSupDist]

/-- Symmetry `gridSupDist u v = gridSupDist v u`. -/
theorem gridSupDist_comm {N : ℕ} (u v : Fin (N + 2) → ℝ) :
    gridSupDist u v = gridSupDist v u := by
  simp only [gridSupDist_def, abs_sub_comm]

/-- Each nodal difference `|u i - v i|` is bounded above by `gridSupDist u v`. -/
theorem abs_sub_le_gridSupDist {N : ℕ} (u v : Fin (N + 2) → ℝ) (i : Fin (N + 2)) :
    |u i - v i| ≤ gridSupDist u v :=
  abs_apply_le_gridSupNorm (u - v) i

/-- Equivalence between `gridSupDist u v ≤ c` and pointwise bounds `∀ i, |u i - v i| ≤ c`. -/
theorem gridSupDist_le_iff {N : ℕ} {u v : Fin (N + 2) → ℝ} {c : ℝ} :
    gridSupDist u v ≤ c ↔ ∀ i : Fin (N + 2), |u i - v i| ≤ c :=
  gridSupNorm_le_iff

/-- Triangle inequality for `gridSupDist`. -/
theorem gridSupDist_triangle {N : ℕ} (u v w : Fin (N + 2) → ℝ) :
    gridSupDist u w ≤ gridSupDist u v + gridSupDist v w := by
  rw [gridSupDist_le_iff]
  intro i
  exact (abs_sub_le (u i) (v i) (w i)).trans
    (add_le_add (abs_sub_le_gridSupDist u v i) (abs_sub_le_gridSupDist v w i))

/-- Definiteness of `gridSupDist`: `gridSupDist u v = 0 ↔ u = v`. -/
theorem gridSupDist_eq_zero_iff {N : ℕ} {u v : Fin (N + 2) → ℝ} :
    gridSupDist u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
  have hle : |u i - v i| ≤ 0 := h ▸ abs_sub_le_gridSupDist u v i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- `gridSupNorm u` coincides with Mathlib's canonical `ℓ_∞` norm `‖u‖` on `Fin (N + 2) → ℝ`. -/
theorem gridSupNorm_eq_norm {N : ℕ} (u : Fin (N + 2) → ℝ) : gridSupNorm u = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · rw [gridSupNorm_le_iff]
    intro i
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
  · rw [pi_norm_le_iff_of_nonneg (gridSupNorm_nonneg u)]
    intro i
    simpa only [Real.norm_eq_abs] using abs_apply_le_gridSupNorm u i

/-- `gridSupDist u v` coincides with Mathlib's canonical `ℓ_∞` distance `dist u v` on
`Fin (N + 2) → ℝ`. -/
theorem gridSupDist_eq_dist {N : ℕ} (u v : Fin (N + 2) → ℝ) : gridSupDist u v = dist u v := by
  rw [dist_eq_norm, ← gridSupNorm_eq_norm]
  rfl

/-- On each closed cell `[tGrid k.castSucc, tGrid k.succ]` of a strict interval subdivision,
`TauCeti.polygonalInterp tGrid u x` matches the secant formula
`u k.castSucc + (u k.succ - u k.castSucc) * (x - tGrid k.castSucc) /
  (tGrid k.succ - tGrid k.castSucc)`. -/
theorem polygonalInterp_eq_cell_formula {N : ℕ} {tGrid : Fin (N + 2) → ℝ} {a b : ℝ}
    (ht : Order.IsStrictIntervalSubdivision tGrid a b) (u : Fin (N + 2) → ℝ) (k : Fin (N + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (tGrid k.castSucc) (tGrid k.succ)) :
    TauCeti.polygonalInterp tGrid u x =
      u k.castSucc + (u k.succ - u k.castSucc) * (x - tGrid k.castSucc) /
        (tGrid k.succ - tGrid k.castSucc) := by
  rw [TauCeti.polygonalInterp_eq_secantAffineMap ht.strictMono u k hx,
    TauCeti.secantAffineMap_apply, smul_eq_mul]
  ring

/-- Nodal exactness of `TauCeti.polygonalInterp` on a strict interval subdivision of `[0, T]`. -/
theorem polygonalInterp_node_of_subdivision {N : ℕ} {tGrid : Fin (N + 2) → ℝ} {T : ℝ}
    (ht : Order.IsStrictIntervalSubdivision tGrid 0 T) (u : Fin (N + 2) → ℝ)
    (j : Fin (N + 2)) :
    TauCeti.polygonalInterp tGrid u (tGrid j) = u j :=
  TauCeti.polygonalInterp_node ht.strictMono u j

/-- Left boundary clamping (`x ≤ 0`): no extrapolation below `tGrid 0 = 0`. -/
theorem polygonalInterp_clamped_left {N : ℕ} {tGrid : Fin (N + 2) → ℝ} {T : ℝ}
    (ht : Order.IsStrictIntervalSubdivision tGrid 0 T) (u : Fin (N + 2) → ℝ) {x : ℝ}
    (hx : x ≤ 0) :
    TauCeti.polygonalInterp tGrid u x = u 0 :=
  TauCeti.polygonalInterp_of_le_first u (ht.isIntervalSubdivision.apply_zero ▸ hx)

/-- Right boundary clamping (`T ≤ x`): no extrapolation above `tGrid (Fin.last (N + 1)) = T`. -/
theorem polygonalInterp_clamped_right {N : ℕ} {tGrid : Fin (N + 2) → ℝ} {T : ℝ}
    (ht : Order.IsStrictIntervalSubdivision tGrid 0 T) (u : Fin (N + 2) → ℝ) {x : ℝ}
    (hx : T ≤ x) :
    TauCeti.polygonalInterp tGrid u x = u (Fin.last (N + 1)) :=
  TauCeti.polygonalInterp_of_last_le ht.strictMono u (ht.isIntervalSubdivision.apply_last ▸ hx)

private lemma secantAffineMap_add {N : ℕ} (tGrid : Fin (N + 2) → ℝ)
    (u v : Fin (N + 2) → ℝ) (k : Fin (N + 1)) (x : ℝ) :
    TauCeti.secantAffineMap tGrid (u + v) k x =
      TauCeti.secantAffineMap tGrid u k x + TauCeti.secantAffineMap tGrid v k x := by
  simp only [TauCeti.secantAffineMap_apply, Pi.add_apply, smul_eq_mul]
  ring

private lemma secantAffineMap_smul {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (c : ℝ)
    (u : Fin (N + 2) → ℝ) (k : Fin (N + 1)) (x : ℝ) :
    TauCeti.secantAffineMap tGrid (c • u) k x = c * TauCeti.secantAffineMap tGrid u k x := by
  simp only [TauCeti.secantAffineMap_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Additivity of `TauCeti.polygonalInterp` in the nodal value vector `u`. -/
theorem polygonalInterp_add {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (u v : Fin (N + 2) → ℝ)
    (x : ℝ) :
    TauCeti.polygonalInterp tGrid (u + v) x =
      TauCeti.polygonalInterp tGrid u x + TauCeti.polygonalInterp tGrid v x := by
  classical
  simp only [TauCeti.polygonalInterp_def]
  split_ifs with h0 hex
  · rfl
  · exact secantAffineMap_add tGrid u v (Classical.choose hex) x
  · rfl

/-- Scalar homogeneity of `TauCeti.polygonalInterp` in the nodal value vector `u`. -/
theorem polygonalInterp_smul {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (c : ℝ)
    (u : Fin (N + 2) → ℝ) (x : ℝ) :
    TauCeti.polygonalInterp tGrid (c • u) x = c * TauCeti.polygonalInterp tGrid u x := by
  classical
  simp only [TauCeti.polygonalInterp_def]
  split_ifs with h0 hex
  · rfl
  · exact secantAffineMap_smul tGrid c u (Classical.choose hex) x
  · rfl

/-- Linearity under subtraction of `TauCeti.polygonalInterp` in the nodal value vector. -/
theorem polygonalInterp_sub {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (u v : Fin (N + 2) → ℝ)
    (x : ℝ) :
    TauCeti.polygonalInterp tGrid (u - v) x =
      TauCeti.polygonalInterp tGrid u x - TauCeti.polygonalInterp tGrid v x := by
  rw [sub_eq_add_neg, polygonalInterp_add, show -v = (-1 : ℝ) • v by ext i; simp,
    polygonalInterp_smul]
  ring

private lemma secantAffineMap_mem_range_of_mem_Ioc {N : ℕ} {tGrid : Fin (N + 2) → ℝ}
    (u : Fin (N + 2) → ℝ) {k : Fin (N + 1)} {x : ℝ}
    (hx : x ∈ Set.Ioc (tGrid k.castSucc) (tGrid k.succ)) :
    Finset.univ.inf' Finset.univ_nonempty u ≤ TauCeti.secantAffineMap tGrid u k x ∧
      TauCeti.secantAffineMap tGrid u k x ≤ Finset.univ.sup' Finset.univ_nonempty u := by
  have hpos : 0 < tGrid k.succ - tGrid k.castSucc := sub_pos.mpr (hx.1.trans_le hx.2)
  let θ : ℝ := (x - tGrid k.castSucc) / (tGrid k.succ - tGrid k.castSucc)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1.le) hpos.le
  have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hx.2 _)
  have hcomb : TauCeti.secantAffineMap tGrid u k x = (1 - θ) * u k.castSucc + θ * u k.succ := by
    rw [TauCeti.secantAffineMap_apply, smul_eq_mul]; dsimp only [θ]; ring
  rw [hcomb]
  refine ⟨?_, ?_⟩
  · nlinarith [Finset.inf'_le u (Finset.mem_univ k.castSucc),
      Finset.inf'_le u (Finset.mem_univ k.succ)]
  · nlinarith [Finset.le_sup' u (Finset.mem_univ k.castSucc),
      Finset.le_sup' u (Finset.mem_univ k.succ)]

/-- Global lower range bound: `min_i u i ≤ polygonalInterp tGrid u x` for every `x : ℝ`. -/
theorem inf'_le_polygonalInterp {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (u : Fin (N + 2) → ℝ)
    (x : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty u ≤ TauCeti.polygonalInterp tGrid u x := by
  classical
  simp only [TauCeti.polygonalInterp_def]
  split_ifs with h0 hex
  · exact Finset.inf'_le u (Finset.mem_univ _)
  · exact (secantAffineMap_mem_range_of_mem_Ioc u (Classical.choose_spec hex)).1
  · exact Finset.inf'_le u (Finset.mem_univ _)

/-- Global upper range bound: `polygonalInterp tGrid u x ≤ max_i u i` for every `x : ℝ`. -/
theorem polygonalInterp_le_sup' {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (u : Fin (N + 2) → ℝ)
    (x : ℝ) :
    TauCeti.polygonalInterp tGrid u x ≤ Finset.univ.sup' Finset.univ_nonempty u := by
  classical
  simp only [TauCeti.polygonalInterp_def]
  split_ifs with h0 hex
  · exact Finset.le_sup' u (Finset.mem_univ _)
  · exact (secantAffineMap_mem_range_of_mem_Ioc u (Classical.choose_spec hex)).2
  · exact Finset.le_sup' u (Finset.mem_univ _)

/-- Uniform `ℓ_∞` stability of piecewise-linear interpolation (Lebesgue constant `1`):
`|TauCeti.polygonalInterp tGrid u x| ≤ gridSupNorm u` for all `x : ℝ`. -/
theorem abs_polygonalInterp_le_gridSupNorm {N : ℕ} (tGrid : Fin (N + 2) → ℝ)
    (u : Fin (N + 2) → ℝ) (x : ℝ) :
    |TauCeti.polygonalInterp tGrid u x| ≤ gridSupNorm u := by
  rw [abs_le]
  have hmin : -gridSupNorm u ≤ Finset.univ.inf' Finset.univ_nonempty u := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    exact (abs_le.mp (abs_apply_le_gridSupNorm u i)).1
  have hmax : Finset.univ.sup' Finset.univ_nonempty u ≤ gridSupNorm u := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    exact (abs_le.mp (abs_apply_le_gridSupNorm u i)).2
  exact ⟨hmin.trans (inf'_le_polygonalInterp tGrid u x),
    (polygonalInterp_le_sup' tGrid u x).trans hmax⟩

/-- Lipschitz stability of piecewise-linear interpolation in nodal values (Lebesgue constant `1`):
`|TauCeti.polygonalInterp tGrid u x - TauCeti.polygonalInterp tGrid v x| ≤ gridSupDist u v`. -/
theorem abs_polygonalInterp_sub_le_gridSupDist {N : ℕ} (tGrid : Fin (N + 2) → ℝ)
    (u v : Fin (N + 2) → ℝ) (x : ℝ) :
    |TauCeti.polygonalInterp tGrid u x - TauCeti.polygonalInterp tGrid v x| ≤
      gridSupDist u v := by
  rw [← polygonalInterp_sub]
  exact abs_polygonalInterp_le_gridSupNorm tGrid (u - v) x

private lemma linear_error_le_of_hasDerivAt_Ioo {f f' f'' : ℝ → ℝ} {a b M₂ : ℝ}
    (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf : ∀ y ∈ Set.Ioo a b, HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Ioo a b, HasDerivAt f' (f'' y) y)
    (hM₂ : ∀ y ∈ Set.Ioo a b, |f'' y| ≤ M₂)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |f x - (f a + (f b - f a) * (x - a) / (b - a))| ≤ (1 / 8) * M₂ * (b - a) ^ 2 := by
  have hM₂_nonneg : 0 ≤ M₂ := by
    let mid : ℝ := (a + b) / 2
    have hmid : mid ∈ Set.Ioo a b := ⟨left_lt_add_div_two.mpr hab, add_div_two_lt_right.mpr hab⟩
    exact (abs_nonneg _).trans (hM₂ mid hmid)
  let e : ℝ → ℝ := fun t ↦ f t - (f a + (f b - f a) * (t - a) / (b - a))
  have he_a : e a = 0 := by simp [e]
  have he_b : e b = 0 := by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    simp only [e]
    field_simp [hne]
    ring
  rcases eq_or_lt_of_le hx.1 with hxa | hax
  · rw [← hxa, show f a - (f a + (f b - f a) * (a - a) / (b - a)) = e a from rfl, he_a, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hM₂_nonneg) (sq_nonneg _)
  rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
  · rw [hxb_eq, show f b - (f a + (f b - f a) * (b - a) / (b - a)) = e b from rfl, he_b, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hM₂_nonneg) (sq_nonneg _)
  have hden_ne : (x - a) * (x - b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hax.ne') (sub_ne_zero.mpr hxb.ne)
  let c : ℝ := e x / ((x - a) * (x - b))
  let g : ℝ → ℝ := fun t ↦ e t - c * ((t - a) * (t - b))
  let slope : ℝ := (f b - f a) / (b - a)
  let e' : ℝ → ℝ := fun t ↦ f' t - slope
  let g' : ℝ → ℝ := fun t ↦ e' t - c * ((t - a) + (t - b))
  have hg_a : g a = 0 := by simp [g, he_a]
  have hg_b : g b = 0 := by simp [g, he_b]
  have hg_x : g x = 0 := by
    simp only [g, c]
    rw [div_mul_cancel₀ _ hden_ne, sub_self]
  have he_cont : ContinuousOn e (Set.Icc a b) :=
    hf_cont.sub (continuousOn_const.add ((continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const)).div_const _))
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    he_cont.sub (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_id.sub continuousOn_const)))
  have hg_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun y : ℝ ↦ f a + (f b - f a) * (y - a) / (b - a)) slope t := by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - a) 1 t := (hasDerivAt_id t).sub_const a
      convert (((hsub.const_mul (f b - f a)).div_const (b - a)).const_add (f a)) using 1
      dsimp only [slope]
      ring
    have he_deriv : HasDerivAt e (e' t) t := (hf t ht).sub hlin
    have hquad : HasDerivAt (fun y : ℝ ↦ c * ((y - a) * (y - b)))
        (c * ((t - a) + (t - b))) t := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y - a) 1 t := (hasDerivAt_id t).sub_const a
      have h2 : HasDerivAt (fun y : ℝ ↦ y - b) 1 t := (hasDerivAt_id t).sub_const b
      convert (h1.mul h2).const_mul c using 1
      ring
    exact he_deriv.sub hquad
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := exists_hasDerivAt_eq_zero hax
    (hg_cont.mono (Set.Icc_subset_Icc_right hx.2)) (hg_a.trans hg_x.symm)
    fun t ht ↦ hg_deriv t (Set.Ioo_subset_Ioo_right hx.2 ht)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := exists_hasDerivAt_eq_zero hxb
    (hg_cont.mono (Set.Icc_subset_Icc_left hx.1)) (hg_x.trans hg_b.symm)
    fun t ht ↦ hg_deriv t (Set.Ioo_subset_Ioo_left hx.1 ht)
  have hIoo_12 : Set.Ioo ξ₁ ξ₂ ⊆ Set.Ioo a b :=
    Set.Ioo_subset_Ioo hξ₁_mem.1.le hξ₂_mem.2.le
  have hg'_cont : ContinuousOn g' (Set.Icc ξ₁ ξ₂) :=
    ((hf'_cont.mono (Set.Icc_subset_Icc hξ₁_mem.1.le hξ₂_mem.2.le)).sub continuousOn_const).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).add
        (continuousOn_id.sub continuousOn_const)))
  have hg'_deriv : ∀ t ∈ Set.Ioo ξ₁ ξ₂, HasDerivAt g' (f'' t - 2 * c) t := fun t ht ↦ by
    have hsum : HasDerivAt (fun y : ℝ ↦ (y - a) + (y - b)) (1 + 1) t :=
      ((hasDerivAt_id t).sub_const a).add ((hasDerivAt_id t).sub_const b)
    have h2 : HasDerivAt (fun y : ℝ ↦ c * ((y - a) + (y - b))) (2 * c) t := by
      convert hsum.const_mul c using 1; ring
    exact ((hf' t (hIoo_12 ht)).sub_const slope).sub h2
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_zero (hξ₁_mem.2.trans hξ₂_mem.1) hg'_cont
    (hξ₁.trans hξ₂.symm) hg'_deriv
  have hex_eq : e x = (f'' ξ / 2) * ((x - a) * (x - b)) := by
    have hc_eq : c = f'' ξ / 2 := by linarith
    dsimp only [c] at hc_eq; rw [div_eq_iff hden_ne] at hc_eq; linarith
  have hquad_le : |(x - a) * (x - b)| ≤ (b - a) ^ 2 / 4 := by
    rw [show (x - a) * (x - b) = -((x - a) * (b - x)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hax.le) (sub_nonneg.mpr hxb.le))]
    nlinarith [sq_nonneg ((x - a) - (b - x))]
  have hf''_le : |f'' ξ / 2| ≤ M₂ / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hM₂ ξ (hIoo_12 hξ_mem)) zero_le_two
  calc
    |e x| = |f'' ξ / 2| * |(x - a) * (x - b)| := by rw [hex_eq, abs_mul]
    _ ≤ (M₂ / 2) * ((b - a) ^ 2 / 4) :=
          mul_le_mul hf''_le hquad_le (abs_nonneg _) (div_nonneg hM₂_nonneg zero_le_two)
    _ = (1 / 8) * M₂ * (b - a) ^ 2 := by ring

/-- Second-order `O(h^2)` uniform approximation bound for piecewise-linear nodal interpolation of
a twice-differentiable function on `[0, T]` with mesh bound `max_k (t_{k+1} - t_k) ≤ h`:
`|f x - polygonalInterp tGrid (f ∘ tGrid) x| ≤ (1 / 8) * M₂ * h ^ 2` for all `x ∈ [0, T]`. -/
theorem abs_sub_polygonalInterp_le_of_hasDerivWithinAt {N : ℕ} {tGrid : Fin (N + 2) → ℝ}
    {T h M₂ : ℝ} (ht : Order.IsStrictIntervalSubdivision tGrid 0 T)
    (hh_mesh : ∀ k : Fin (N + 1), tGrid k.succ - tGrid k.castSucc ≤ h)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ y ∈ Set.Icc 0 T, HasDerivWithinAt f (f' y) (Set.Icc 0 T) y)
    (hf' : ∀ y ∈ Set.Icc 0 T, HasDerivWithinAt f' (f'' y) (Set.Icc 0 T) y)
    (hM₂ : ∀ y ∈ Set.Icc 0 T, |f'' y| ≤ M₂)
    {x : ℝ} (hx : x ∈ Set.Icc 0 T) :
    |f x - TauCeti.polygonalInterp tGrid (f ∘ tGrid) x| ≤ (1 / 8) * M₂ * h ^ 2 := by
  have hx_union := hx
  rw [← ht.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N), Set.mem_iUnion]
    at hx_union
  obtain ⟨k, hxk⟩ := hx_union
  have hk_lt : tGrid k.castSucc < tGrid k.succ := ht.apply_castSucc_lt_succ k
  have hk_sub_Icc : Set.Icc (tGrid k.castSucc) (tGrid k.succ) ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc (ht.isIntervalSubdivision.mem_Icc k.castSucc).1
      (ht.isIntervalSubdivision.mem_Icc k.succ).2
  have hf_cont0 : ContinuousOn f (Set.Icc 0 T) := fun y hy ↦ (hf y hy).continuousWithinAt
  have hf'_cont0 : ContinuousOn f' (Set.Icc 0 T) := fun y hy ↦ (hf' y hy).continuousWithinAt
  have hf_cont : ContinuousOn f (Set.Icc (tGrid k.castSucc) (tGrid k.succ)) :=
    hf_cont0.mono hk_sub_Icc
  have hf'_cont : ContinuousOn f' (Set.Icc (tGrid k.castSucc) (tGrid k.succ)) :=
    hf'_cont0.mono hk_sub_Icc
  have hf_Ioo : ∀ y ∈ Set.Ioo (tGrid k.castSucc) (tGrid k.succ), HasDerivAt f (f' y) y := by
    intro y hy
    have hy0T : y ∈ Set.Ioo 0 T :=
      ⟨(ht.isIntervalSubdivision.mem_Icc k.castSucc).1.trans_lt hy.1,
        hy.2.trans_le (ht.isIntervalSubdivision.mem_Icc k.succ).2⟩
    exact (hf y (Set.Ioo_subset_Icc_self hy0T)).hasDerivAt
      (Icc_mem_nhds hy0T.1 hy0T.2)
  have hf'_Ioo : ∀ y ∈ Set.Ioo (tGrid k.castSucc) (tGrid k.succ), HasDerivAt f' (f'' y) y := by
    intro y hy
    have hy0T : y ∈ Set.Ioo 0 T :=
      ⟨(ht.isIntervalSubdivision.mem_Icc k.castSucc).1.trans_lt hy.1,
        hy.2.trans_le (ht.isIntervalSubdivision.mem_Icc k.succ).2⟩
    exact (hf' y (Set.Ioo_subset_Icc_self hy0T)).hasDerivAt
      (Icc_mem_nhds hy0T.1 hy0T.2)
  have hM₂_Ioo : ∀ y ∈ Set.Ioo (tGrid k.castSucc) (tGrid k.succ), |f'' y| ≤ M₂ :=
    fun y hy ↦ hM₂ y (hk_sub_Icc (Set.Ioo_subset_Icc_self hy))
  have hcell := linear_error_le_of_hasDerivAt_Ioo hk_lt hf_cont hf'_cont hf_Ioo hf'_Ioo
    hM₂_Ioo hxk
  rw [polygonalInterp_eq_cell_formula ht (f ∘ tGrid) k hxk]
  simp only [Function.comp_apply]
  have hM₂_nonneg : 0 ≤ M₂ := by
    have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.isIntervalSubdivision.le⟩
    exact (abs_nonneg _).trans (hM₂ 0 h0T)
  have hstep_le : (tGrid k.succ - tGrid k.castSucc) ^ 2 ≤ h ^ 2 := by
    have hpos : 0 ≤ tGrid k.succ - tGrid k.castSucc := sub_nonneg.mpr hk_lt.le
    nlinarith [hh_mesh k]
  exact hcell.trans (mul_le_mul_of_nonneg_left hstep_le (by positivity))

/-- `ContDiffOn ℝ 2` version of the `O(h^2)` piecewise-linear interpolation error bound on `[0, T]`,
using `iteratedDerivWithin 2 f (Set.Icc 0 T)`. -/
theorem abs_sub_polygonalInterp_le_of_contDiffOn {N : ℕ} {tGrid : Fin (N + 2) → ℝ}
    {T h M₂ : ℝ} (ht : Order.IsStrictIntervalSubdivision tGrid 0 T)
    (hh_mesh : ∀ k : Fin (N + 1), tGrid k.succ - tGrid k.castSucc ≤ h)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (hM₂ : ∀ y ∈ Set.Icc 0 T, |iteratedDerivWithin 2 f (Set.Icc 0 T) y| ≤ M₂)
    {x : ℝ} (hx : x ∈ Set.Icc 0 T) :
    |f x - TauCeti.polygonalInterp tGrid (f ∘ tGrid) x| ≤ (1 / 8) * M₂ * h ^ 2 := by
  have hT_pos : 0 < T := ht.lt_of_pos (Nat.succ_pos N)
  have hu : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT_pos
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Icc 0 T) := hf.of_le (by norm_num)
  have hf1 : DifferentiableOn ℝ f (Set.Icc 0 T) :=
    ((contDiffOn_one_iff_derivWithin hu).1 hf_c1).1
  have hf'2 : ContDiffOn ℝ 1 (derivWithin f (Set.Icc 0 T)) (Set.Icc 0 T) := by
    have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
    rw [h2, contDiffOn_succ_iff_derivWithin hu] at hf
    exact hf.2.2
  have hf'_diff : DifferentiableOn ℝ (derivWithin f (Set.Icc 0 T)) (Set.Icc 0 T) :=
    ((contDiffOn_one_iff_derivWithin hu).1 hf'2).1
  refine abs_sub_polygonalInterp_le_of_hasDerivWithinAt ht hh_mesh
    (f' := derivWithin f (Set.Icc 0 T))
    (f'' := iteratedDerivWithin 2 f (Set.Icc 0 T))
    (fun y hy ↦ (hf1 y hy).hasDerivWithinAt)
    (fun y hy ↦ ?_) hM₂ hx
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact (hf'_diff y hy).hasDerivWithinAt

end GridInterpolation

/-! ### 2. Quadrature Integral, Iterative Grid Update, and Positivity -/

section QuadratureScheme

/-- Discretized Volterra integral operator evaluated on piecewise-linear nodal interpolation:
`discreteIntegral tGrid K t u = ∫ s in (0 : ℝ)..t, K t s (TauCeti.polygonalInterp tGrid u s)`. -/
noncomputable def discreteIntegral {N : ℕ} (tGrid : Fin (N + 2) → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (u : Fin (N + 2) → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, K t s (TauCeti.polygonalInterp tGrid u s)

/-- Definitional expansion of `discreteIntegral`. -/
theorem discreteIntegral_def {N : ℕ} (tGrid : Fin (N + 2) → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (u : Fin (N + 2) → ℝ) :
    discreteIntegral tGrid K t u =
      ∫ s in (0 : ℝ)..t, K t s (TauCeti.polygonalInterp tGrid u s) := by rfl

@[simp]
theorem discreteIntegral_zero {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (u : Fin (N + 2) → ℝ) :
    discreteIntegral tGrid K 0 u = 0 := by
  simp [discreteIntegral_def]

/-- Positivity of `discreteIntegral tGrid K t u` for `t > 0` whenever `s ↦ K t s (interp s)` is
continuous and strictly positive on `[0, t]`. -/
theorem discreteIntegral_pos {N : ℕ} {tGrid : Fin (N + 2) → ℝ} (ht_mono : StrictMono tGrid)
    {K : ℝ → ℝ → ℝ → ℝ} {t : ℝ} (ht_pos : 0 < t) (u : Fin (N + 2) → ℝ)
    (hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K t p.1 p.2)
      (Set.Icc 0 t ×ˢ Set.univ))
    (hK_pos : ∀ s ∈ Set.Icc 0 t, 0 < K t s (TauCeti.polygonalInterp tGrid u s)) :
    0 < discreteIntegral tGrid K t u := by
  have hcomp_cont : ContinuousOn
      (fun s ↦ K t s (TauCeti.polygonalInterp tGrid u s)) (Set.Icc 0 t) :=
    hK_cont.comp (continuous_id.prodMk (TauCeti.continuous_polygonalInterp ht_mono u)).continuousOn
      fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  exact intervalIntegral.integral_pos ht_pos hcomp_cont
    (fun s hs ↦ (hK_pos s (Set.Ioc_subset_Icc_self hs)).le)
    ⟨0, ⟨le_rfl, ht_pos.le⟩, hK_pos 0 ⟨le_rfl, ht_pos.le⟩⟩

/-- Positivity corollary when `K t s w > 0` for all `s ∈ [0, t]` and all `w : ℝ`. -/
theorem discreteIntegral_pos_of_forall {N : ℕ} {tGrid : Fin (N + 2) → ℝ}
    (ht_mono : StrictMono tGrid) {K : ℝ → ℝ → ℝ → ℝ} {t : ℝ} (ht_pos : 0 < t)
    (u : Fin (N + 2) → ℝ)
    (hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K t p.1 p.2)
      (Set.Icc 0 t ×ˢ Set.univ))
    (hK_pos : ∀ s ∈ Set.Icc 0 t, ∀ w : ℝ, 0 < K t s w) :
    0 < discreteIntegral tGrid K t u :=
  discreteIntegral_pos ht_mono ht_pos u hK_cont
    fun s hs ↦ hK_pos s hs (TauCeti.polygonalInterp tGrid u s)

/-- One nodal update step of the discretized Picard / quadrature iteration:
`u_new[0] = b`, and `u_new[i] = b + discreteIntegral tGrid K (tGrid i) u` for `i ≠ 0`. -/
noncomputable def picardGridStep {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (b : ℝ) (u : Fin (N + 2) → ℝ) : Fin (N + 2) → ℝ :=
  fun i ↦ if i = 0 then b else b + discreteIntegral tGrid K (tGrid i) u

/-- Definitional expansion of `picardGridStep`. -/
theorem picardGridStep_def {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (b : ℝ) (u : Fin (N + 2) → ℝ) :
    picardGridStep tGrid K b u =
      fun i ↦ if i = 0 then b else b + discreteIntegral tGrid K (tGrid i) u := by rfl

@[simp]
theorem picardGridStep_zero {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (b : ℝ) (u : Fin (N + 2) → ℝ) :
    picardGridStep tGrid K b u 0 = b := by
  simp [picardGridStep_def]

/-- Evaluation of `picardGridStep tGrid K b u i` at any nonzero node `i ≠ 0`. -/
theorem picardGridStep_apply_of_ne_zero {N : ℕ} (tGrid : Fin (N + 2) → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ) (b : ℝ) (u : Fin (N + 2) → ℝ) {i : Fin (N + 2)} (hi : i ≠ 0) :
    picardGridStep tGrid K b u i = b + discreteIntegral tGrid K (tGrid i) u := by
  simp [picardGridStep_def, hi]

/-- On any grid anchored at `tGrid 0 = 0`, the explicit branch `u_new[0] = b` agrees with the
unified formula `b + discreteIntegral tGrid K (tGrid i) u` at every node `i : Fin (N + 2)`. -/
theorem picardGridStep_apply_eq {N : ℕ} {tGrid : Fin (N + 2) → ℝ} {T : ℝ}
    (ht : Order.IsStrictIntervalSubdivision tGrid 0 T) (K : ℝ → ℝ → ℝ → ℝ) (b : ℝ)
    (u : Fin (N + 2) → ℝ) (i : Fin (N + 2)) :
    picardGridStep tGrid K b u i = b + discreteIntegral tGrid K (tGrid i) u := by
  by_cases hi : i = 0
  · subst hi
    simp [ht.isIntervalSubdivision.apply_zero]
  · exact picardGridStep_apply_of_ne_zero tGrid K b u hi

/-- Bounded iterative quadrature loop with stopping tolerance `tol` and maximum step budget
`maxSteps`: computes `u_new := picardGridStep tGrid K b u`, returns `u_new` early whenever
`gridSupDist u_new u < tol`, and otherwise repeats for up to `maxSteps` steps. -/
noncomputable def picardGridRun {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (b tol : ℝ) : ℕ → (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ
  | 0, u => u
  | m + 1, u =>
    let uNew := picardGridStep tGrid K b u
    if gridSupDist uNew u < tol then uNew else picardGridRun tGrid K b tol m uNew

/-- Definitional expansion of `picardGridRun`. -/
theorem picardGridRun_def {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (b tol : ℝ) (m : ℕ) (u : Fin (N + 2) → ℝ) :
    picardGridRun tGrid K b tol m u =
      match m with
      | 0 => u
      | k + 1 =>
        let uNew := picardGridStep tGrid K b u
        if gridSupDist uNew u < tol then uNew else picardGridRun tGrid K b tol k uNew := by
  cases m <;> rfl

@[simp]
theorem picardGridRun_zero {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (b tol : ℝ) (u : Fin (N + 2) → ℝ) :
    picardGridRun tGrid K b tol 0 u = u := by rfl

/-- One-step recurrence unfolding `picardGridRun tGrid K b tol (m + 1) u`. -/
theorem picardGridRun_succ {N : ℕ} (tGrid : Fin (N + 2) → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (b tol : ℝ) (m : ℕ) (u : Fin (N + 2) → ℝ) :
    picardGridRun tGrid K b tol (m + 1) u =
      let uNew := picardGridStep tGrid K b u
      if gridSupDist uNew u < tol then uNew else picardGridRun tGrid K b tol m uNew := by rfl

/-- If `picardGridRun` terminates via the tolerance test before exhausting its `maxSteps`
budget (meaning some step produces `gridSupDist uNew uPrev < tol`), then the returned vector
satisfies `uOut = picardGridStep tGrid K b uPrev` and `gridSupDist uOut uPrev < tol`. -/
theorem picardGridRun_stop_lt {N : ℕ} {tGrid : Fin (N + 2) → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {b tol : ℝ} {m : ℕ} {u : Fin (N + 2) → ℝ}
    (hstop : ∃ k < m,
      let uk := (picardGridStep tGrid K b)^[k] u
      gridSupDist (picardGridStep tGrid K b uk) uk < tol) :
    ∃ uPrev : Fin (N + 2) → ℝ,
      picardGridRun tGrid K b tol m u = picardGridStep tGrid K b uPrev ∧
        gridSupDist (picardGridRun tGrid K b tol m u) uPrev < tol := by
  induction m generalizing u with
  | zero =>
    rcases hstop with ⟨k, hk, _⟩
    exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    rw [picardGridRun_succ]
    dsimp only
    split_ifs with h0
    · exact ⟨u, rfl, h0⟩
    · rcases hstop with ⟨k, hk, htol⟩
      cases k with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at htol
        exact absurd htol h0
      | succ k =>
        rw [Function.iterate_succ_apply] at htol
        exact ih ⟨k, Nat.lt_of_succ_lt_succ hk, htol⟩

/-- If `picardGridStep` is a `q`-contraction (`0 ≤ q < 1`) in `gridSupDist`, then for every
tolerance `tol > 0` there is a step budget `m` within which `picardGridRun` terminates with
`gridSupDist uOut uPrev < tol`. -/
theorem exists_picardGridRun_stop_of_contraction {N : ℕ} {tGrid : Fin (N + 2) → ℝ}
    {K : ℝ → ℝ → ℝ → ℝ} {b tol q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (htol : 0 < tol)
    (hcontr : ∀ u v : Fin (N + 2) → ℝ,
      gridSupDist (picardGridStep tGrid K b u) (picardGridStep tGrid K b v) ≤
        q * gridSupDist u v)
    (u₀ : Fin (N + 2) → ℝ) :
    ∃ (m : ℕ) (uPrev : Fin (N + 2) → ℝ),
      picardGridRun tGrid K b tol m u₀ = picardGridStep tGrid K b uPrev ∧
        gridSupDist (picardGridRun tGrid K b tol m u₀) uPrev < tol := by
  let F : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ) := picardGridStep tGrid K b
  let d₀ : ℝ := gridSupDist (F u₀) u₀
  have hiter : ∀ k : ℕ, gridSupDist (F (F^[k] u₀)) (F^[k] u₀) ≤ q ^ k * d₀ := by
    intro k
    induction k with
    | zero => simp [d₀]
    | succ k ih =>
      have hstep : gridSupDist (F (F^[k + 1] u₀)) (F (F^[k] u₀)) ≤
          q * gridSupDist (F^[k + 1] u₀) (F^[k] u₀) := hcontr (F^[k + 1] u₀) (F^[k] u₀)
      rw [← Function.iterate_succ_apply' F k u₀] at hstep
      have hih : q * gridSupDist (F (F^[k] u₀)) (F^[k] u₀) ≤ q ^ (k + 1) * d₀ := by
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left ih hq0).trans_eq (mul_assoc _ _ _).symm
      rw [← Function.iterate_succ_apply' F k u₀] at hih
      exact hstep.trans hih
  have htend : Tendsto (fun k : ℕ ↦ q ^ k * d₀) atTop (𝓝 0) := by
    have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const d₀
    rwa [zero_mul] at hmul
  obtain ⟨k, hk⟩ := ((tendsto_order.1 htend).2 tol htol).exists
  refine ⟨k + 1, ?_⟩
  exact picardGridRun_stop_lt ⟨k, Nat.lt_succ_self k, (hiter k).trans_lt hk⟩

/-- Lipschitz bound for `picardGridStep` in `gridSupDist`: for a continuous kernel `K` uniformly
`L_K`-Lipschitz in its state argument on `[0, T]`, one step expands `gridSupDist` by at most
`T * L_K`. -/
theorem gridSupDist_picardGridStep_le {N : ℕ} {tGrid : Fin (N + 2) → ℝ} {T b L_K : ℝ}
    (ht : Order.IsStrictIntervalSubdivision tGrid 0 T) {K : ℝ → ℝ → ℝ → ℝ} (hL : 0 ≤ L_K)
    (hK_cont : ∀ t ∈ Set.Icc 0 T,
      ContinuousOn (fun p : ℝ × ℝ ↦ K t p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hK_lip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ w₁ w₂ : ℝ,
      |K t s w₁ - K t s w₂| ≤ L_K * |w₁ - w₂|)
    (u v : Fin (N + 2) → ℝ) :
    gridSupDist (picardGridStep tGrid K b u) (picardGridStep tGrid K b v) ≤
      (T * L_K) * gridSupDist u v := by
  rw [gridSupDist_le_iff]
  intro i
  rw [picardGridStep_apply_eq ht, picardGridStep_apply_eq ht, add_sub_add_left_eq_sub,
    discreteIntegral_def, discreteIntegral_def]
  have hi : tGrid i ∈ Set.Icc 0 T := ht.isIntervalSubdivision.mem_Icc i
  have hint : ∀ w : Fin (N + 2) → ℝ,
      IntervalIntegrable (fun s ↦ K (tGrid i) s (TauCeti.polygonalInterp tGrid w s))
        volume 0 (tGrid i) := fun w ↦
    ContinuousOn.intervalIntegrable <| by
      rw [Set.uIcc_of_le hi.1]
      exact (hK_cont (tGrid i) hi).comp
        (continuous_id.prodMk (TauCeti.continuous_polygonalInterp ht.strictMono w)).continuousOn
        fun s hs ↦ ⟨Set.Icc_subset_Icc_right hi.2 hs, Set.mem_univ _⟩
  rw [← intervalIntegral.integral_sub (hint u) (hint v), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L_K * gridSupDist u v)
    fun s hs ↦ ?_).trans ?_
  · rw [Set.uIoc_of_le hi.1] at hs
    rw [Real.norm_eq_abs]
    exact (hK_lip (tGrid i) hi s ⟨hs.1.le, hs.2.trans hi.2⟩ _ _).trans
      (mul_le_mul_of_nonneg_left (abs_polygonalInterp_sub_le_gridSupDist tGrid u v s) hL)
  · rw [sub_zero, abs_of_nonneg hi.1]
    nlinarith [hi.2, mul_nonneg hL (gridSupDist_nonneg u v)]

/-- Stopping-criterion guarantee for `picardGridRun` under a uniform Lipschitz kernel `K` with
`T * L_K < 1` on a strict interval subdivision of `[0, T]`. -/
theorem exists_picardGridRun_stop_of_lipschitz {N : ℕ} {tGrid : Fin (N + 2) → ℝ}
    {T b tol L_K : ℝ} (ht : Order.IsStrictIntervalSubdivision tGrid 0 T)
    {K : ℝ → ℝ → ℝ → ℝ} (hL : 0 ≤ L_K) (hTL : T * L_K < 1) (htol : 0 < tol)
    (hK_cont : ∀ t ∈ Set.Icc 0 T,
      ContinuousOn (fun p : ℝ × ℝ ↦ K t p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hK_lip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ w₁ w₂ : ℝ,
      |K t s w₁ - K t s w₂| ≤ L_K * |w₁ - w₂|)
    (u₀ : Fin (N + 2) → ℝ) :
    ∃ (m : ℕ) (uPrev : Fin (N + 2) → ℝ),
      picardGridRun tGrid K b tol m u₀ = picardGridStep tGrid K b uPrev ∧
        gridSupDist (picardGridRun tGrid K b tol m u₀) uPrev < tol :=
  exists_picardGridRun_stop_of_contraction (mul_nonneg ht.isIntervalSubdivision.le hL) hTL htol
    (gridSupDist_picardGridStep_le ht hL hK_cont hK_lip) u₀

/-- Concrete uniform 21-node test grid on `[0, 2]` with step size `0.1`: `t_i = i / 10`. -/
noncomputable def unitTestGrid : Fin 21 → ℝ := fun i ↦ (i : ℝ) / 10

/-- Definitional expansion of `unitTestGrid`. -/
theorem unitTestGrid_def : unitTestGrid = fun i : Fin 21 ↦ (i : ℝ) / 10 := by rfl

/-- Pointwise evaluation of `unitTestGrid`. -/
@[simp, grind =]
theorem unitTestGrid_apply (i : Fin 21) : unitTestGrid i = (i : ℝ) / 10 := by rfl

/-- `unitTestGrid` forms a strict interval subdivision of `[0, 2]`. -/
theorem isStrictIntervalSubdivision_unitTestGrid :
    Order.IsStrictIntervalSubdivision unitTestGrid 0 2 := by
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [unitTestGrid]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) (by norm_num)
  · simp [unitTestGrid]
  · norm_num [unitTestGrid]

/-- Concrete positivity witness on `unitTestGrid`: for a positive continuous kernel (such as
`(t, s, w) ↦ 1 + w^2`) and constant initial vector `u ≡ 1`, `discreteIntegral` at `t = 2` is
strictly positive. -/
theorem unitTestGrid_discreteIntegral_pos :
    0 < discreteIntegral unitTestGrid (fun _ _ w ↦ 1 + w ^ 2) 2 (fun _ ↦ 1) := by
  refine discreteIntegral_pos_of_forall isStrictIntervalSubdivision_unitTestGrid.strictMono
    zero_lt_two (fun _ ↦ 1) ?_ fun _ _ w ↦ by positivity
  exact (continuous_const.add (continuous_snd.pow 2)).continuousOn

/-- Concrete stopping-criterion witness on `unitTestGrid` (`[0, 2]`, step `0.1`) for the kernel
`(t, s, w) ↦ (1 / 4) * w` (`L_K = 1 / 4`, `T * L_K = 1 / 2 < 1`), `b = 1`, `u₀ ≡ 1`, and
tolerance `1 / 1000`. -/
theorem unitTestGrid_picardGridRun_stop_witness :
    ∃ (m : ℕ) (uPrev : Fin 21 → ℝ),
      picardGridRun unitTestGrid (fun _ _ w ↦ (1 / 4 : ℝ) * w) 1 (1 / 1000) m (fun _ ↦ 1) =
          picardGridStep unitTestGrid (fun _ _ w ↦ (1 / 4 : ℝ) * w) 1 uPrev ∧
        gridSupDist
          (picardGridRun unitTestGrid (fun _ _ w ↦ (1 / 4 : ℝ) * w) 1 (1 / 1000) m (fun _ ↦ 1))
          uPrev < 1 / 1000 :=
  exists_picardGridRun_stop_of_lipschitz isStrictIntervalSubdivision_unitTestGrid (L_K := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ (continuous_const.mul continuous_snd).continuousOn)
    (fun _ _ _ _ w₁ w₂ ↦ by rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]) (fun _ ↦ 1)

end QuadratureScheme

end Papers.arxiv_2510_27302
