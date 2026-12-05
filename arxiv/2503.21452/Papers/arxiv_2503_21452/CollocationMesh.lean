module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Byankin, Aleksandr Tynda, Denis
   Sidorov, Aliona Dreglea, "Numerical solution of locally loaded Volterra integral equations",
   arXiv:2503.21452, https://arxiv.org/abs/2503.21452. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.PiecewiseLinear
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2503_21452.Regularity
public import Papers.arxiv_2503_21452.Resolvent

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Load-Aligned Collocation Meshes, Piecewise-Linear Interpolation, and Midpoint SLAE

This module formalizes the load-aligned mesh construction, continuous piecewise-linear nodal
interpolation, and composite midpoint collocation system for linear locally loaded Volterra
integral equations of the second kind under standard Lean axioms, corresponding to Section 3 of
Byankin, Tynda, Sidorov, and Dreglea (`arXiv:2503.21452`), with the accompanying Section 3 errata
counterexamples formalized in `Papers.arxiv_2503_21452.Errata`:

* **Load-aligned composite mesh** (`interiorLoadNodes`, `segPanelCount`, `panelOffset`,
  `totalPanels`, `meshNode`, `loadNodeIdx`, `interiorLoadIdx`): subinterval panel counts
  $n_k = \lfloor (t_k - t_{k-1}) / h \rfloor + 1$, cumulative offsets, exact placement of all
  prescribed load points $t_j$ among the mesh nodes $\tau_i$, strict monotonicity, panel step
  bounds $0 < \tau_{p+1} - \tau_p < h$, and two-sided scaling between $N_h$ and $h^{-1}$.
* **Continuous piecewise-linear nodal interpolant** (`piecewiseLinearApprox`): hat-basis
  realization in $C([t_0, T], \mathbb{R})$ matching the cell-wise affine formula on every panel
  $[\tau_p, \tau_{p+1}]$, nodal exactness, linearity, supremum-norm characterization via nodal
  values, uniform modulus error bound, and sharp $M_2 h^2 / 8$ quadratic error bound for $C^2$
  functions.
* **Midpoint collocation system** (`quadWeight`, `collocationMatrix`, `collocationRHS`): exact
  panel decomposition of the collocated Volterra integral, composite midpoint quadrature weights
  $J_{i, p}$, matrix-vector assembly of the $(N_h + 1) \times (N_h + 1)$ collocation system, and
  row-expanded lower-triangular-plus-load structure together with the single-load ($m = 2$)
  factorization identity.

## Main declarations

* `Papers.arxiv_2503_21452.interiorLoadNodes`, `Papers.arxiv_2503_21452.segPanelCount`,
  `Papers.arxiv_2503_21452.panelOffset`, `Papers.arxiv_2503_21452.totalPanels`,
  `Papers.arxiv_2503_21452.meshNode`, `Papers.arxiv_2503_21452.loadNodeIdx`,
  `Papers.arxiv_2503_21452.interiorLoadIdx`.
* `Papers.arxiv_2503_21452.strictMono_meshNode`,
  `Papers.arxiv_2503_21452.meshNode_succ_sub_castSucc_pos`,
  `Papers.arxiv_2503_21452.meshNode_succ_sub_castSucc_lt`,
  `Papers.arxiv_2503_21452.meshNode_succ_sub_castSucc_le`.
* `Papers.arxiv_2503_21452.piecewiseLinearApprox`,
  `Papers.arxiv_2503_21452.piecewiseLinearApprox_panel_eq`,
  `Papers.arxiv_2503_21452.piecewiseLinearApprox_panel_eq_lineMap`,
  `Papers.arxiv_2503_21452.piecewiseLinearApprox_meshNode`,
  `Papers.arxiv_2503_21452.norm_piecewiseLinearApprox_le_iff`,
  `Papers.arxiv_2503_21452.norm_piecewiseLinearApprox_sub_le_of_modulus`,
  `Papers.arxiv_2503_21452.norm_piecewiseLinearApprox_sub_le_sq`.
* `Papers.arxiv_2503_21452.integral_piecewiseLinearApprox_eq_sum_panels`,
  `Papers.arxiv_2503_21452.quadWeight`, `Papers.arxiv_2503_21452.collocationMatrix`,
  `Papers.arxiv_2503_21452.collocationRHS`,
  `Papers.arxiv_2503_21452.collocationMatrix_mulVec_apply`,
  `Papers.arxiv_2503_21452.collocationMatrix_mulVec_row_expanded`,
  `Papers.arxiv_2503_21452.collocationMatrix_mulVec_single_load`.

## Source correspondence

* Section 3, load-aligned mesh (`\label{eqv3:1}` in `template.tex`):
  `interiorLoadNodes`, `segPanelCount`, `panelOffset`, `totalPanels`, `meshNode`, `loadNodeIdx`,
  `interiorLoadIdx`, `strictMono_meshNode`, `meshNode_succ_sub_castSucc_le`,
  `totalPanels_le_div_add`, `sub_lt_totalPanels_mul`.
* Section 3, piecewise-linear approximation: `piecewiseLinearApprox`,
  `piecewiseLinearApprox_panel_eq`, `piecewiseLinearApprox_meshNode`,
  `norm_piecewiseLinearApprox_sub_le_sq`.
* Section 3, midpoint collocation SLAE: `integral_piecewiseLinearApprox_eq_sum_panels`,
  `quadWeight`,
  `collocationMatrix`, `collocationRHS`, `collocationMatrix_mulVec_apply`,
  `collocationMatrix_mulVec_row_expanded`.
* Section 3, quadratic convergence rate: `norm_piecewiseLinearApprox_sub_le_sq`
  and `contDiffOn_two_iccExtend_of_isLVIESolution`.

## Formalization Notes

* In Section 3 (`arXiv:2503.21452`, equations `(8)`–`(11)` and the auxiliary notation preceding
  `(11)`), the load sum is written with node subscript `v_i` (instead of `ν_j`, the mesh index of
  `t_j`), and the auxiliary shorthand factors `∑_{j=1}^{m-1} a_{ji} x_{v_i} = H_i x_{v_i}` as a
  single unknown `x_{v_i}`; similarly `J_p` writes `K(τ_p, (τ_{p-1} + τ_p)/2)` without the row
  index `i` instead of `K(τ_i, (τ_{p-1} + τ_p)/2)`. When `m ≥ 3`, distinct load points `t_1 < t_2`
  correspond to distinct mesh indices `ν_1 ≠ ν_2` and cannot be factored into a single nodal value,
  and for non-constant `K(t, s)` replacing `τ_i` by the panel endpoint destroys convergence
  (see `erratum_single_load_index_counterexample` and
  `erratum_row_independent_quadWeight_counterexample` in `Papers.arxiv_2503_21452.Errata`);
  `collocationMatrix` retains the distinct indices `interiorLoadIdx tGrid h j` and row-dependent
  weights `quadWeight tGrid h K lam i p`.
* Equation `(12)` states `‖X_N - x‖_{C[t₀, T]} = O(N^{-2}) = O(h^2)` without
  stating smoothness assumptions beyond Section 2's continuity of the input data. Continuous input
  data admit continuous solutions such as `x(t) = √t` for which even best piecewise-linear
  approximation cannot achieve `O(h^2)` (`erratum_sqrt_not_order_h_sq` in
  `Papers.arxiv_2503_21452.Errata`). Conversely, when the input data belong to `C^2`, every
  continuous LVIE solution automatically belongs to `C^2([t₀, T])`
  (`contDiffOn_two_iccExtend_of_isLVIESolution`), restoring `O(h^2)` interpolation accuracy.
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Nat Topology Interval ContDiff Matrix

namespace Papers.arxiv_2503_21452

/-! ### 1. Load-Aligned Composite Mesh Construction -/

/-- The `m - 1` interior load nodes `t₁, …, t_{m-1}` extracted from a partition
`tGrid : Fin (m + 1) → ℝ` of `[t₀, T]`. -/
def interiorLoadNodes {m : ℕ} (tGrid : Fin (m + 1) → ℝ) : Fin (m - 1) → ℝ :=
  fun j ↦ tGrid ⟨j.1 + 1, by omega⟩

/-- Function-level definitional equation for `interiorLoadNodes`. -/
theorem interiorLoadNodes_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) :
    interiorLoadNodes tGrid = fun j ↦ tGrid ⟨j.1 + 1, by omega⟩ := rfl

@[simp, grind =]
theorem interiorLoadNodes_apply {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (j : Fin (m - 1)) :
    interiorLoadNodes tGrid j = tGrid ⟨j.1 + 1, by omega⟩ := rfl

/-- Every interior load node lies in `[tGrid 0, tGrid (Fin.last m)]` when `tGrid` is strictly
increasing. -/
theorem interiorLoadNodes_mem_Icc {m : ℕ} {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    (j : Fin (m - 1)) :
    interiorLoadNodes tGrid j ∈ Icc (tGrid 0) (tGrid (Fin.last m)) := by
  rw [interiorLoadNodes_apply]
  exact ⟨htGrid.monotone (Fin.zero_le _), htGrid.monotone (Fin.le_last _)⟩

/-- Strict monotonicity of `interiorLoadNodes tGrid` when `tGrid` is strictly increasing. -/
theorem strictMono_interiorLoadNodes {m : ℕ} {tGrid : Fin (m + 1) → ℝ}
    (htGrid : StrictMono tGrid) :
    StrictMono (interiorLoadNodes tGrid) := by
  intro i j hij
  rw [interiorLoadNodes_apply, interiorLoadNodes_apply]
  exact htGrid (Nat.add_lt_add_right hij 1)

/-- Number of uniform sub-panels `n_k = ⌊(t_{k+1} - t_k) / h⌋₊ + 1` on the `k`-th load segment
`[t_k, t_{k+1}]`. -/
noncomputable def segPanelCount {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (k : Fin m) : ℕ :=
  ⌊(tGrid k.succ - tGrid k.castSucc) / h⌋₊ + 1

/-- Definitional equation for `segPanelCount`. -/
theorem segPanelCount_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (k : Fin m) :
    segPanelCount tGrid h k = ⌊(tGrid k.succ - tGrid k.castSucc) / h⌋₊ + 1 := rfl

/-- Every load segment has at least one sub-panel: `0 < segPanelCount tGrid h k`. -/
theorem segPanelCount_pos {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (k : Fin m) :
    0 < segPanelCount tGrid h k :=
  Nat.succ_pos _

/-- Each local sub-panel width `(t_{k+1} - t_k) / n_k` is strictly smaller than `h` when `0 < h`. -/
theorem segStep_lt_h {m : ℕ} {tGrid : Fin (m + 1) → ℝ} {h : ℝ} (hh : 0 < h) (k : Fin m) :
    (tGrid k.succ - tGrid k.castSucc) / (segPanelCount tGrid h k : ℝ) < h := by
  have hn_pos : (0 : ℝ) < (segPanelCount tGrid h k : ℝ) :=
    Nat.cast_pos.mpr (segPanelCount_pos tGrid h k)
  rw [div_lt_iff₀ hn_pos, segPanelCount_def, Nat.cast_add, Nat.cast_one]
  have hlt := Nat.lt_floor_add_one ((tGrid k.succ - tGrid k.castSucc) / h)
  have hmul := mul_lt_mul_of_pos_right hlt hh
  rwa [div_mul_cancel₀ _ hh.ne', mul_comm] at hmul

/-- Upper bound `(segPanelCount tGrid h k : ℝ) ≤ (t_{k+1} - t_k) / h + 1` when `StrictMono tGrid`
and `0 < h`. -/
theorem segPanelCount_le_div_add_one {m : ℕ} {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    {h : ℝ} (hh : 0 < h) (k : Fin m) :
    (segPanelCount tGrid h k : ℝ) ≤ (tGrid k.succ - tGrid k.castSucc) / h + 1 := by
  have hdiff : 0 ≤ tGrid k.succ - tGrid k.castSucc :=
    sub_nonneg.mpr (htGrid k.castSucc_lt_succ).le
  rw [segPanelCount_def, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (div_nonneg hdiff hh.le)]

/-- Cumulative panel offset `∑_{k < r} n_k` up to load point `t_r` (`r : Fin (m + 1)`). -/
noncomputable def panelOffset {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (r : Fin (m + 1)) : ℕ :=
  ∑ k : Fin m with k.1 < r.1, segPanelCount tGrid h k

/-- Definitional equation for `panelOffset`. -/
theorem panelOffset_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (r : Fin (m + 1)) :
    panelOffset tGrid h r = ∑ k : Fin m with k.1 < r.1, segPanelCount tGrid h k := rfl

/-- Total number of mesh panels `N_h = ∑_{k=0}^{m-1} n_k` across `[t₀, T]`. -/
noncomputable def totalPanels {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) : ℕ :=
  ∑ k : Fin m, segPanelCount tGrid h k

/-- Definitional equation for `totalPanels`. -/
theorem totalPanels_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) :
    totalPanels tGrid h = ∑ k : Fin m, segPanelCount tGrid h k := rfl

/-- Strict positivity `0 < totalPanels tGrid h` whenever `0 < m`. -/
theorem totalPanels_pos {m : ℕ} (hm : 0 < m) (tGrid : Fin (m + 1) → ℝ) (h : ℝ) :
    0 < totalPanels tGrid h := by
  rw [totalPanels_def]
  exact Finset.sum_pos' (fun k _ ↦ (segPanelCount_pos tGrid h k).le)
    ⟨⟨0, hm⟩, Finset.mem_univ _, segPanelCount_pos tGrid h ⟨0, hm⟩⟩

@[simp, grind =]
theorem panelOffset_zero {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) :
    panelOffset tGrid h 0 = 0 := by
  simp [panelOffset_def]

@[simp, grind =]
theorem panelOffset_last {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) :
    panelOffset tGrid h (Fin.last m) = totalPanels tGrid h := by
  rw [panelOffset_def, totalPanels_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp [Fin.val_last]

/-- One-step recursion `panelOffset tGrid h k.succ = panelOffset tGrid h k.castSucc + n_k`. -/
@[grind =]
theorem panelOffset_succ {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (k : Fin m) :
    panelOffset tGrid h k.succ = panelOffset tGrid h k.castSucc + segPanelCount tGrid h k := by
  rw [panelOffset_def, panelOffset_def]
  have hfilter : ({j : Fin m | j.1 < k.succ.1} : Finset (Fin m)) =
      insert k ({j : Fin m | j.1 < k.castSucc.1} : Finset (Fin m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc]
    constructor
    · intro hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt) <;> omega
  have hnotmem : k ∉ ({j : Fin m | j.1 < k.castSucc.1} : Finset (Fin m)) := by
    simp [Fin.val_castSucc]
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

/-- Monotonicity of `panelOffset`: `r₁ ≤ r₂` implies `panelOffset r₁ ≤ panelOffset r₂`. -/
theorem panelOffset_mono {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) :
    Monotone (panelOffset tGrid h) := by
  intro r₁ r₂ hr
  rw [panelOffset_def, panelOffset_def]
  refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk hr

/-- Strict monotonicity of `panelOffset` across `Fin (m + 1)`. -/
theorem strictMono_panelOffset {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) :
    StrictMono (panelOffset tGrid h) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  rw [panelOffset_succ]
  exact Nat.lt_add_of_pos_right (segPanelCount_pos tGrid h k)

/-- Every `panelOffset tGrid h r` is at most `totalPanels tGrid h`. -/
theorem panelOffset_le_totalPanels {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (r : Fin (m + 1)) :
    panelOffset tGrid h r ≤ totalPanels tGrid h := by
  rw [← panelOffset_last]
  exact panelOffset_mono tGrid h (Fin.le_last r)

private lemma sum_sub_tGrid_eq {m : ℕ} (tGrid : Fin (m + 1) → ℝ) :
    (∑ k : Fin m, (tGrid k.succ - tGrid k.castSucc)) = tGrid (Fin.last m) - tGrid 0 := by
  induction m with
  | zero => simp [Fin.last]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun r : Fin (n + 1) ↦ tGrid r.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hcongr : (∑ i : Fin n, (tGrid i.castSucc.succ - tGrid i.castSucc.castSucc)) =
        ∑ k : Fin n, (tGrid k.succ.castSucc - tGrid k.castSucc.castSucc) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, hprev]
    have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp [Fin.val_last]
    rw [hsucc]; ring

/-- Upper panel-count scaling `(totalPanels tGrid h : ℝ) ≤ (tGrid (Fin.last m) - tGrid 0) / h + m`.
-/
theorem totalPanels_le_div_add {m : ℕ} {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    {h : ℝ} (hh : 0 < h) :
    (totalPanels tGrid h : ℝ) ≤ (tGrid (Fin.last m) - tGrid 0) / h + m := by
  rw [totalPanels_def, Nat.cast_sum]
  calc (∑ k : Fin m, (segPanelCount tGrid h k : ℝ))
      ≤ ∑ k : Fin m, ((tGrid k.succ - tGrid k.castSucc) / h + 1) :=
        Finset.sum_le_sum fun k _ ↦ segPanelCount_le_div_add_one htGrid hh k
    _ = (∑ k : Fin m, (tGrid k.succ - tGrid k.castSucc)) / h + m := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp
    _ = (tGrid (Fin.last m) - tGrid 0) / h + m := by rw [sum_sub_tGrid_eq]

/-- Lower panel-count scaling `tGrid (Fin.last m) - tGrid 0 < (totalPanels tGrid h : ℝ) * h` for
`0 < m` and `0 < h`. -/
theorem sub_lt_totalPanels_mul {m : ℕ} (hm : 0 < m) (tGrid : Fin (m + 1) → ℝ)
    {h : ℝ} (hh : 0 < h) :
    tGrid (Fin.last m) - tGrid 0 < (totalPanels tGrid h : ℝ) * h := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← sum_sub_tGrid_eq tGrid, totalPanels_def, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  have hn_pos : (0 : ℝ) < (segPanelCount tGrid h k : ℝ) :=
    Nat.cast_pos.mpr (segPanelCount_pos tGrid h k)
  exact (div_lt_iff₀ hn_pos).mp (segStep_lt_h hh k) |>.trans_eq (mul_comm _ _)

/-- Every panel index `p < totalPanels tGrid h` lies in
`[panelOffset k.castSucc, panelOffset k.succ)` for some segment `k : Fin m`. -/
theorem exists_seg_of_lt_totalPanels {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    {p : ℕ} (hp : p < totalPanels tGrid h) :
    ∃ k : Fin m, panelOffset tGrid h k.castSucc ≤ p ∧ p < panelOffset tGrid h k.succ := by
  let S : Finset (Fin (m + 1)) := {r : Fin (m + 1) | panelOffset tGrid h r ≤ p}
  have h0_mem : (0 : Fin (m + 1)) ∈ S := by simp [S]
  let r₀ : Fin (m + 1) := S.max' ⟨0, h0_mem⟩
  have hr₀_le : panelOffset tGrid h r₀ ≤ p := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0_mem⟩)).2
  have hr₀_lt_last : r₀.1 < m := by
    by_contra hge
    have heq : r₀ = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
    rw [heq, panelOffset_last] at hr₀_le
    omega
  let k : Fin m := ⟨r₀.1, hr₀_lt_last⟩
  have hk_cast : k.castSucc = r₀ := Fin.ext rfl
  refine ⟨k, hk_cast ▸ hr₀_le, ?_⟩
  by_contra hnotlt
  have hsucc_mem : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hnotlt⟩
  have hle_max : k.succ ≤ r₀ := S.le_max' k.succ hsucc_mem
  have hval : k.succ.1 ≤ r₀.1 := hle_max
  have hk_succ_val : k.succ.1 = r₀.1 + 1 := rfl
  omega

private lemma seg_unique_of_mem_range {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) {p : ℕ}
    {k₁ k₂ : Fin m}
    (hk₁ : panelOffset tGrid h k₁.castSucc ≤ p ∧ p < panelOffset tGrid h k₁.succ)
    (hk₂ : panelOffset tGrid h k₂.castSucc ≤ p ∧ p < panelOffset tGrid h k₂.succ) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k₁.succ ≤ k₂.castSucc := by simp [Fin.le_iff_val_le_val]; omega
    have := panelOffset_mono tGrid h hle
    omega
  · have hle : k₂.succ ≤ k₁.castSucc := by simp [Fin.le_iff_val_le_val]; omega
    have := panelOffset_mono tGrid h hle
    omega

/-- The `i`-th composite collocation mesh node `τ_i` (`i : Fin (totalPanels tGrid h + 1)`):
for `i < N_h`, `τ_i = t_k + (t_{k+1} - t_k) / n_k * (i - panelOffset k)` on the unique segment `k`
containing `i`, and `τ_{N_h} = t_m`. -/
noncomputable def meshNode {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (i : Fin (totalPanels tGrid h + 1)) : ℝ :=
  if hi : i.1 < totalPanels tGrid h then
    let k := Classical.choose (exists_seg_of_lt_totalPanels tGrid h hi)
    tGrid k.castSucc +
      (tGrid k.succ - tGrid k.castSucc) / (segPanelCount tGrid h k : ℝ) *
        ((i.1 - panelOffset tGrid h k.castSucc : ℕ) : ℝ)
  else
    tGrid (Fin.last m)

/-- Definitional equation for `meshNode`. -/
theorem meshNode_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (i : Fin (totalPanels tGrid h + 1)) :
    meshNode tGrid h i =
      if hi : i.1 < totalPanels tGrid h then
        let k := Classical.choose (exists_seg_of_lt_totalPanels tGrid h hi)
        tGrid k.castSucc +
          (tGrid k.succ - tGrid k.castSucc) / (segPanelCount tGrid h k : ℝ) *
            ((i.1 - panelOffset tGrid h k.castSucc : ℕ) : ℝ)
      else
        tGrid (Fin.last m) := rfl

/-- Exact evaluation of `meshNode` at local index `l ≤ n_k` on segment `k`:
`meshNode tGrid h ⟨panelOffset k + l, _⟩ = t_k + (t_{k+1} - t_k) / n_k * l`. -/
theorem meshNode_sub_segment {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (k : Fin m)
    {l : ℕ} (hl : l ≤ segPanelCount tGrid h k)
    (hidx : panelOffset tGrid h k.castSucc + l < totalPanels tGrid h + 1) :
    meshNode tGrid h ⟨panelOffset tGrid h k.castSucc + l, hidx⟩ =
      tGrid k.castSucc +
        (tGrid k.succ - tGrid k.castSucc) / (segPanelCount tGrid h k : ℝ) * (l : ℝ) := by
  have hn_ne : (segPanelCount tGrid h k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (segPanelCount_pos tGrid h k).ne'
  rcases Nat.eq_or_lt_of_le hl with rfl | hlt
  · have hfin_eq : (⟨panelOffset tGrid h k.castSucc + segPanelCount tGrid h k, hidx⟩ :
        Fin (totalPanels tGrid h + 1)) =
        ⟨panelOffset tGrid h k.succ,
          Nat.lt_succ_of_le (panelOffset_le_totalPanels tGrid h k.succ)⟩ :=
      Fin.ext (panelOffset_succ tGrid h k).symm
    rw [hfin_eq]
    by_cases hlast : k.succ = Fin.last m
    · have hi_eq : panelOffset tGrid h k.succ = totalPanels tGrid h := by
        rw [hlast, panelOffset_last]
      rw [meshNode_def, dite_eq_right (by simp [hi_eq]), div_mul_cancel₀ _ hn_ne, hlast]
      ring
    · have hk_succ_lt : k.succ.1 < m := by
        have := k.succ.isLt
        have hne_val : k.succ.1 ≠ m := fun heq ↦
          hlast (Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; exact heq))
        omega
      let k' : Fin m := ⟨k.succ.1, hk_succ_lt⟩
      have hk'_cast : k'.castSucc = k.succ := Fin.ext rfl
      have hi_lt : panelOffset tGrid h k.succ < totalPanels tGrid h := by
        rw [← hk'_cast]
        exact (strictMono_panelOffset tGrid h (Fin.castSucc_lt_last k')).trans_eq
          (panelOffset_last tGrid h)
      rw [meshNode_def, dite_eq_left hi_lt]
      set kc := Classical.choose (exists_seg_of_lt_totalPanels tGrid h hi_lt)
      have hkc_spec := Classical.choose_spec (exists_seg_of_lt_totalPanels tGrid h hi_lt)
      have hk'_spec : panelOffset tGrid h k'.castSucc ≤ panelOffset tGrid h k.succ ∧
          panelOffset tGrid h k.succ < panelOffset tGrid h k'.succ := by
        refine ⟨by rw [hk'_cast], ?_⟩
        rw [← hk'_cast, panelOffset_succ]
        exact Nat.lt_add_of_pos_right (segPanelCount_pos tGrid h k')
      have hkc_eq : kc = k' := seg_unique_of_mem_range tGrid h hkc_spec hk'_spec
      change tGrid kc.castSucc +
          (tGrid kc.succ - tGrid kc.castSucc) / (segPanelCount tGrid h kc : ℝ) *
            ((panelOffset tGrid h k.succ - panelOffset tGrid h kc.castSucc : ℕ) : ℝ) = _
      rw [hkc_eq, hk'_cast, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero,
        div_mul_cancel₀ _ hn_ne]
      ring
  · have hi_lt : panelOffset tGrid h k.castSucc + l < totalPanels tGrid h := by
      have h1 : panelOffset tGrid h k.castSucc + l < panelOffset tGrid h k.succ := by
        rw [panelOffset_succ]; omega
      exact lt_of_lt_of_le h1 (panelOffset_le_totalPanels tGrid h k.succ)
    rw [meshNode_def, dite_eq_left hi_lt]
    set kc := Classical.choose (exists_seg_of_lt_totalPanels tGrid h hi_lt)
    have hkc_spec := Classical.choose_spec (exists_seg_of_lt_totalPanels tGrid h hi_lt)
    have hk_spec : panelOffset tGrid h k.castSucc ≤ panelOffset tGrid h k.castSucc + l ∧
        panelOffset tGrid h k.castSucc + l < panelOffset tGrid h k.succ := by
      rw [panelOffset_succ]; omega
    have hkc_eq : kc = k := seg_unique_of_mem_range tGrid h hkc_spec hk_spec
    change tGrid kc.castSucc +
        (tGrid kc.succ - tGrid kc.castSucc) / (segPanelCount tGrid h kc : ℝ) *
          ((panelOffset tGrid h k.castSucc + l - panelOffset tGrid h kc.castSucc : ℕ) : ℝ) = _
    rw [hkc_eq, Nat.add_sub_cancel_left]

/-- Left endpoint identity `meshNode tGrid h 0 = tGrid 0` (holding unconditionally for all `m`). -/
@[simp, grind =]
theorem meshNode_zero {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) :
    meshNode tGrid h 0 = tGrid 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [meshNode_def, totalPanels_def, Fin.last]
  · let k0 : Fin m := ⟨0, hm⟩
    have hidx : panelOffset tGrid h k0.castSucc + 0 < totalPanels tGrid h + 1 := by
      have := panelOffset_le_totalPanels tGrid h k0.castSucc; omega
    have h0 := meshNode_sub_segment tGrid h k0 (Nat.zero_le _) hidx
    have hfin : (⟨panelOffset tGrid h k0.castSucc + 0, hidx⟩ : Fin (totalPanels tGrid h + 1)) =
        0 := by
      ext
      have hk0 : k0.castSucc = 0 := Fin.ext rfl
      simp [hk0]
    have hk0 : k0.castSucc = 0 := Fin.ext rfl
    rw [hfin, hk0] at h0
    simpa using h0

/-- Right endpoint identity `meshNode tGrid h (Fin.last (totalPanels tGrid h)) =
tGrid (Fin.last m)`. -/
@[simp, grind =]
theorem meshNode_last {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) :
    meshNode tGrid h (Fin.last (totalPanels tGrid h)) = tGrid (Fin.last m) := by
  simp [meshNode_def, Fin.val_last]

/-- Mesh index `loadNodeIdx tGrid h r` coinciding with the `r`-th partition node `tGrid r`. -/
noncomputable def loadNodeIdx {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (r : Fin (m + 1)) :
    Fin (totalPanels tGrid h + 1) :=
  ⟨panelOffset tGrid h r, Nat.lt_succ_of_le (panelOffset_le_totalPanels tGrid h r)⟩

/-- Definitional equation for `loadNodeIdx`. -/
theorem loadNodeIdx_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (r : Fin (m + 1)) :
    loadNodeIdx tGrid h r =
      ⟨panelOffset tGrid h r, Nat.lt_succ_of_le (panelOffset_le_totalPanels tGrid h r)⟩ := rfl

@[simp, grind =]
theorem val_loadNodeIdx {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (r : Fin (m + 1)) :
    (loadNodeIdx tGrid h r).1 = panelOffset tGrid h r := rfl

/-- Strict monotonicity of `loadNodeIdx tGrid h`. -/
theorem strictMono_loadNodeIdx {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) :
    StrictMono (loadNodeIdx tGrid h) :=
  fun _ _ hlt ↦ strictMono_panelOffset tGrid h hlt

/-- Mesh index `ν_j = interiorLoadIdx tGrid h j` coinciding with the `j`-th interior load point
`interiorLoadNodes tGrid j`. -/
noncomputable def interiorLoadIdx {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (j : Fin (m - 1)) :
    Fin (totalPanels tGrid h + 1) :=
  loadNodeIdx tGrid h ⟨j.1 + 1, by omega⟩

/-- Definitional equation for `interiorLoadIdx`. -/
theorem interiorLoadIdx_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (j : Fin (m - 1)) :
    interiorLoadIdx tGrid h j = loadNodeIdx tGrid h ⟨j.1 + 1, by omega⟩ := rfl

/-- Strict monotonicity of `interiorLoadIdx tGrid h`. -/
theorem strictMono_interiorLoadIdx {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) :
    StrictMono (interiorLoadIdx tGrid h) := by
  intro j₁ j₂ hj
  rw [interiorLoadIdx_def, interiorLoadIdx_def]
  exact strictMono_loadNodeIdx tGrid h (Nat.add_lt_add_right hj 1)

/-- Exact load-alignment identity: `meshNode tGrid h (loadNodeIdx tGrid h r) = tGrid r`. -/
@[simp, grind =]
theorem meshNode_loadNodeIdx {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (r : Fin (m + 1)) :
    meshNode tGrid h (loadNodeIdx tGrid h r) = tGrid r := by
  by_cases hr : r = Fin.last m
  · subst hr
    have hidx : loadNodeIdx tGrid h (Fin.last m) = Fin.last (totalPanels tGrid h) := by
      ext; simp [Fin.val_last]
    rw [hidx, meshNode_last]
  · have hr_lt : r.1 < m := by
      have := r.isLt
      have hne : r.1 ≠ m := fun heq ↦ by
        apply hr
        ext
        rw [Fin.val_last]
        exact heq
      omega
    let k : Fin m := ⟨r.1, hr_lt⟩
    have hk : k.castSucc = r := Fin.ext rfl
    have hidx : panelOffset tGrid h k.castSucc + 0 < totalPanels tGrid h + 1 := by
      have := panelOffset_le_totalPanels tGrid h k.castSucc; omega
    have h0 := meshNode_sub_segment tGrid h k (Nat.zero_le _) hidx
    have hfin : (⟨panelOffset tGrid h k.castSucc + 0, hidx⟩ : Fin (totalPanels tGrid h + 1)) =
        loadNodeIdx tGrid h r := by
      ext; simp [hk]
    rw [hfin, hk] at h0
    simpa using h0

/-- Exact interior load-alignment identity:
`meshNode tGrid h (interiorLoadIdx tGrid h j) = interiorLoadNodes tGrid j`. -/
@[simp, grind =]
theorem meshNode_interiorLoadIdx {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (j : Fin (m - 1)) :
    meshNode tGrid h (interiorLoadIdx tGrid h j) = interiorLoadNodes tGrid j := by
  rw [interiorLoadIdx_def, meshNode_loadNodeIdx, interiorLoadNodes_apply]

/-- For every panel `p : Fin (totalPanels tGrid h)`, there exists a segment `k : Fin m` such that
the panel width `τ_{p+1} - τ_p` equals `(t_{k+1} - t_k) / n_k`. -/
theorem exists_seg_panel_step {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (p : Fin (totalPanels tGrid h)) :
    ∃ k : Fin m,
      meshNode tGrid h p.succ - meshNode tGrid h p.castSucc =
        (tGrid k.succ - tGrid k.castSucc) / (segPanelCount tGrid h k : ℝ) := by
  obtain ⟨k, hk1, hk2⟩ := exists_seg_of_lt_totalPanels tGrid h p.isLt
  refine ⟨k, ?_⟩
  let l : ℕ := p.1 - panelOffset tGrid h k.castSucc
  have hl_lt : l < segPanelCount tGrid h k := by
    rw [panelOffset_succ] at hk2; omega
  have hp_eq : panelOffset tGrid h k.castSucc + l = p.1 := Nat.add_sub_of_le hk1
  have hidx0 : panelOffset tGrid h k.castSucc + l < totalPanels tGrid h + 1 := by
    have := p.isLt; omega
  have hidx1 : panelOffset tGrid h k.castSucc + (l + 1) < totalPanels tGrid h + 1 := by
    have := p.isLt; omega
  have hcast_eq : p.castSucc = ⟨panelOffset tGrid h k.castSucc + l, hidx0⟩ :=
    Fin.ext hp_eq.symm
  have hsucc_eq : p.succ = ⟨panelOffset tGrid h k.castSucc + (l + 1), hidx1⟩ :=
    Fin.ext (by change p.1 + 1 = panelOffset tGrid h k.castSucc + (l + 1); omega)
  rw [hcast_eq, hsucc_eq, meshNode_sub_segment tGrid h k hl_lt.le hidx0,
    meshNode_sub_segment tGrid h k (Nat.succ_le_of_lt hl_lt) hidx1]
  push_cast
  ring

/-- Strict positivity of every panel width `meshNode tGrid h p.succ - meshNode tGrid h p.castSucc`
when `StrictMono tGrid`. -/
theorem meshNode_succ_sub_castSucc_pos {m : ℕ} {tGrid : Fin (m + 1) → ℝ}
    (htGrid : StrictMono tGrid) (h : ℝ) (p : Fin (totalPanels tGrid h)) :
    0 < meshNode tGrid h p.succ - meshNode tGrid h p.castSucc := by
  obtain ⟨k, hk⟩ := exists_seg_panel_step tGrid h p
  rw [hk]
  exact div_pos (sub_pos.mpr (htGrid k.castSucc_lt_succ))
    (Nat.cast_pos.mpr (segPanelCount_pos tGrid h k))

/-- Strict upper bound `meshNode tGrid h p.succ - meshNode tGrid h p.castSucc < h` for `0 < h`. -/
theorem meshNode_succ_sub_castSucc_lt {m : ℕ} (tGrid : Fin (m + 1) → ℝ) {h : ℝ} (hh : 0 < h)
    (p : Fin (totalPanels tGrid h)) :
    meshNode tGrid h p.succ - meshNode tGrid h p.castSucc < h := by
  obtain ⟨k, hk⟩ := exists_seg_panel_step tGrid h p
  rw [hk]
  exact segStep_lt_h hh k

/-- Non-strict upper bound `meshNode tGrid h p.succ - meshNode tGrid h p.castSucc ≤ h` for `0 < h`.
-/
theorem meshNode_succ_sub_castSucc_le {m : ℕ} (tGrid : Fin (m + 1) → ℝ) {h : ℝ} (hh : 0 < h)
    (p : Fin (totalPanels tGrid h)) :
    meshNode tGrid h p.succ - meshNode tGrid h p.castSucc ≤ h :=
  (meshNode_succ_sub_castSucc_lt tGrid hh p).le

/-- Strict monotonicity of `meshNode tGrid h` across `Fin (totalPanels tGrid h + 1)` when
`StrictMono tGrid`. -/
theorem strictMono_meshNode {m : ℕ} {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    (h : ℝ) :
    StrictMono (meshNode tGrid h) :=
  Fin.strictMono_iff_lt_succ.mpr fun p ↦ sub_pos.mp (meshNode_succ_sub_castSucc_pos htGrid h p)

/-- Every mesh node `meshNode tGrid h i` belongs to `[tGrid 0, tGrid (Fin.last m)]` when
`StrictMono tGrid`. -/
theorem meshNode_mem_Icc {m : ℕ} {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) (h : ℝ)
    (i : Fin (totalPanels tGrid h + 1)) :
    meshNode tGrid h i ∈ Icc (tGrid 0) (tGrid (Fin.last m)) := by
  refine ⟨?_, ?_⟩
  · rw [← meshNode_zero tGrid h]
    exact (strictMono_meshNode htGrid h).monotone (Fin.zero_le i)
  · rw [← meshNode_last tGrid h]
    exact (strictMono_meshNode htGrid h).monotone (Fin.le_last i)

/-! ### 2. Continuous Piecewise-Linear Nodal Interpolant -/

/-- General nodal hat basis function on `ℝ` associated with a node vector `τ : Fin (N + 1) → ℝ`
and node index `i : Fin (N + 1)`. -/
noncomputable def meshHatFun {N : ℕ} (τ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (t : ℝ) : ℝ :=
  let leftVal : ℝ :=
    if hi0 : 0 < i.1 then
      (t - τ ⟨i.1 - 1, by omega⟩) / (τ i - τ ⟨i.1 - 1, by omega⟩)
    else 1
  let rightVal : ℝ :=
    if hiN : i.1 < N then
      (τ ⟨i.1 + 1, by omega⟩ - t) / (τ ⟨i.1 + 1, by omega⟩ - τ i)
    else 1
  max 0 (min leftVal rightVal)

/-- Continuity of `meshHatFun τ i` on `ℝ`. -/
theorem continuous_meshHatFun {N : ℕ} (τ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    Continuous (meshHatFun τ i) := by
  unfold meshHatFun
  have hL : Continuous fun t : ℝ ↦
      if hi0 : 0 < i.1 then
        (t - τ ⟨i.1 - 1, by omega⟩) / (τ i - τ ⟨i.1 - 1, by omega⟩)
      else 1 := by
    by_cases hi0 : 0 < i.1
    · simp only [dite_eq_left hi0]; fun_prop
    · simp only [dite_eq_right hi0]; exact continuous_const
  have hR : Continuous fun t : ℝ ↦
      if hiN : i.1 < N then
        (τ ⟨i.1 + 1, by omega⟩ - t) / (τ ⟨i.1 + 1, by omega⟩ - τ i)
      else 1 := by
    by_cases hiN : i.1 < N
    · simp only [dite_eq_left hiN]; fun_prop
    · simp only [dite_eq_right hiN]; exact continuous_const
  exact continuous_const.max (hL.min hR)

private lemma meshHatFun_panel_values {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : StrictMono τ)
    (p : Fin N) {t : ℝ} (ht1 : τ p.castSucc ≤ t) (ht2 : t ≤ τ p.succ) :
    meshHatFun τ p.castSucc t = (τ p.succ - t) / (τ p.succ - τ p.castSucc) ∧
      meshHatFun τ p.succ t = (t - τ p.castSucc) / (τ p.succ - τ p.castSucc) ∧
      ∀ i : Fin (N + 1), i ≠ p.castSucc → i ≠ p.succ → meshHatFun τ i t = 0 := by
  have hstep : 0 < τ p.succ - τ p.castSucc := sub_pos.mpr (hτ p.castSucc_lt_succ)
  have hR_val : 0 ≤ (τ p.succ - t) / (τ p.succ - τ p.castSucc) :=
    div_nonneg (sub_nonneg.mpr ht2) hstep.le
  have hL_val : 0 ≤ (t - τ p.castSucc) / (τ p.succ - τ p.castSucc) :=
    div_nonneg (sub_nonneg.mpr ht1) hstep.le
  have hR_le1 : (τ p.succ - t) / (τ p.succ - τ p.castSucc) ≤ 1 :=
    (div_le_one hstep).mpr (by linarith)
  have hL_le1 : (t - τ p.castSucc) / (τ p.succ - τ p.castSucc) ≤ 1 :=
    (div_le_one hstep).mpr (by linarith)
  refine ⟨?_, ?_, fun i hi1 hi2 ↦ ?_⟩
  · unfold meshHatFun
    have hpN : p.castSucc.1 < N := p.isLt
    have hp_next : (⟨p.castSucc.1 + 1, by omega⟩ : Fin (N + 1)) = p.succ := Fin.ext rfl
    simp only [dite_eq_left hpN, hp_next]
    by_cases hp0 : 0 < p.castSucc.1
    · simp only [dite_eq_left hp0]
      let prev : Fin (N + 1) := ⟨p.castSucc.1 - 1, by omega⟩
      have hprev_lt : prev < p.castSucc := Nat.sub_lt hp0 zero_lt_one
      have hprev_step : 0 < τ p.castSucc - τ prev := sub_pos.mpr (hτ hprev_lt)
      have hge1 : 1 ≤ (t - τ prev) / (τ p.castSucc - τ prev) :=
        (one_le_div hprev_step).mpr (by linarith)
      rw [min_eq_right (hR_le1.trans hge1), max_eq_right hR_val]
    · simp only [dite_eq_right hp0, min_eq_right hR_le1, max_eq_right hR_val]
  · unfold meshHatFun
    have hp0 : 0 < p.succ.1 := Nat.succ_pos _
    have hp_prev : (⟨p.succ.1 - 1, by rw [Fin.val_succ]; omega⟩ : Fin (N + 1)) = p.castSucc :=
      Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc])
    simp only [dite_eq_left hp0, hp_prev]
    by_cases hpN : p.succ.1 < N
    · simp only [dite_eq_left hpN]
      let next : Fin (N + 1) := ⟨p.succ.1 + 1, Nat.add_lt_add_right hpN 1⟩
      have hnext_gt : p.succ < next := Nat.lt_succ_self _
      have hnext_step : 0 < τ next - τ p.succ := sub_pos.mpr (hτ hnext_gt)
      have hge1 : 1 ≤ (τ next - t) / (τ next - τ p.succ) :=
        (one_le_div hnext_step).mpr (by linarith)
      rw [min_eq_left (hL_le1.trans hge1), max_eq_right hL_val]
    · simp only [dite_eq_right hpN, min_eq_left hL_le1, max_eq_right hL_val]
  · unfold meshHatFun
    rw [max_eq_left_iff]
    have hne1 : i.1 ≠ p.1 := fun heq ↦ hi1 (Fin.ext heq)
    have hne2 : i.1 ≠ p.1 + 1 := fun heq ↦ hi2 (Fin.ext heq)
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hiN : i.1 < N := lt_trans hlt p.isLt
      simp only [dite_eq_left hiN]
      let next : Fin (N + 1) := ⟨i.1 + 1, Nat.add_lt_add_right hiN 1⟩
      have hnext_le : next ≤ p.castSucc := Nat.succ_le_of_lt hlt
      have hτ_le : τ next ≤ t := (hτ.monotone hnext_le).trans ht1
      have hden : 0 < τ next - τ i := sub_pos.mpr (hτ (Nat.lt_succ_self i.1))
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hτ_le) hden.le)
    · have hi0 : 0 < i.1 := by omega
      simp only [dite_eq_left hi0]
      let prev : Fin (N + 1) := ⟨i.1 - 1, by omega⟩
      have hprev_ge : p.succ ≤ prev := by
        change p.1 + 1 ≤ i.1 - 1; omega
      have hτ_ge : t ≤ τ prev := ht2.trans (hτ.monotone hprev_ge)
      have hlt_prev : prev < i := Nat.sub_lt hi0 zero_lt_one
      have hden : 0 < τ i - τ prev := sub_pos.mpr (hτ hlt_prev)
      exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hτ_ge) hden.le)

private lemma exists_panel_of_mem_Icc {N : ℕ} (hN : 0 < N) {τ : Fin (N + 1) → ℝ}
    (hτ : StrictMono τ) {t : ℝ} (ht : t ∈ Icc (τ 0) (τ (Fin.last N))) :
    ∃ p : Fin N, τ p.castSucc ≤ t ∧ t ≤ τ p.succ := by
  let S : Finset (Fin (N + 1)) := {i : Fin (N + 1) | τ i ≤ t}
  have h0_mem : (0 : Fin (N + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩
  let i₀ : Fin (N + 1) := S.max' ⟨0, h0_mem⟩
  have hi₀_le : τ i₀ ≤ t := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0_mem⟩)).2
  by_cases hi₀_last : i₀ = Fin.last N
  · have ht_eq : t = τ (Fin.last N) := le_antisymm ht.2 (hi₀_last ▸ hi₀_le)
    let p : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hp_succ : p.succ = Fin.last N := Fin.ext (by simp [p, Fin.val_last]; omega)
    refine ⟨p, ?_, by rw [hp_succ, ht_eq]⟩
    rw [ht_eq, ← hp_succ]
    exact (hτ p.castSucc_lt_succ).le
  · have hi₀_lt : i₀.1 < N := by
      have := i₀.isLt
      have hne : i₀.1 ≠ N := fun heq ↦ by
        apply hi₀_last
        ext
        rw [Fin.val_last]
        exact heq
      omega
    let p : Fin N := ⟨i₀.1, hi₀_lt⟩
    have hp_cast : p.castSucc = i₀ := Fin.ext rfl
    refine ⟨p, hp_cast ▸ hi₀_le, ?_⟩
    by_contra hnotle
    have hmem : p.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge hnotle⟩
    have hle_max : p.succ ≤ i₀ := S.le_max' p.succ hmem
    have hval : p.succ.1 ≤ i₀.1 := hle_max
    have hp_succ_val : p.succ.1 = i₀.1 + 1 := rfl
    omega

/-- Continuous piecewise-linear nodal interpolant
`X_N ∈ C(Set.Icc (tGrid 0) (tGrid (Fin.last m)), ℝ)` built on the load-aligned collocation mesh
`meshNode tGrid h` from nodal values `v : Fin (totalPanels tGrid h + 1) → ℝ`. -/
noncomputable def piecewiseLinearApprox {m : ℕ} (_hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (_htGrid : StrictMono tGrid) {h : ℝ} (_hh : 0 < h)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) :
    C(Icc (tGrid 0) (tGrid (Fin.last m)), ℝ) :=
  ⟨fun t ↦ ∑ i : Fin (totalPanels tGrid h + 1), v i * meshHatFun (meshNode tGrid h) i t.1, by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin (totalPanels tGrid h + 1))) ?_ ?_
    · simp [continuous_const]
    · intro j s hjs ih
      simp_rw [Finset.sum_insert hjs]
      exact (continuous_const.mul ((continuous_meshHatFun _ _).comp continuous_subtype_val)).add
        ih⟩

/-- Pointwise evaluation formula for `piecewiseLinearApprox`. -/
theorem piecewiseLinearApprox_apply {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (t : Icc (tGrid 0) (tGrid (Fin.last m))) :
    piecewiseLinearApprox hm htGrid hh v t =
      ∑ i : Fin (totalPanels tGrid h + 1), v i * meshHatFun (meshNode tGrid h) i t.1 := rfl

/-- Function-level characterization of `piecewiseLinearApprox` on every panel
`[τ_p, τ_{p+1}]` via `AffineMap.lineMap`. -/
theorem piecewiseLinearApprox_panel_eq_lineMap {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (p : Fin (totalPanels tGrid h))
    {t : Icc (tGrid 0) (tGrid (Fin.last m))}
    (ht : t.1 ∈ Icc (meshNode tGrid h p.castSucc) (meshNode tGrid h p.succ)) :
    piecewiseLinearApprox hm htGrid hh v t =
      AffineMap.lineMap (v p.castSucc) (v p.succ)
        ((t.1 - meshNode tGrid h p.castSucc) /
          (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc)) := by
  have hτ : StrictMono (meshNode tGrid h) := strictMono_meshNode htGrid h
  obtain ⟨h0, h1, hrest⟩ := meshHatFun_panel_values hτ p ht.1 ht.2
  have hne : p.castSucc ≠ p.succ := fun heq ↦ by simpa using congrArg Fin.val heq
  rw [piecewiseLinearApprox_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.succ⟩)]
  have hzero : ∑ i ∈ (Finset.univ.erase p.castSucc).erase p.succ,
      v i * meshHatFun (meshNode tGrid h) i t.1 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      rw [hrest i hi.2.1 hi.1, mul_zero]
  rw [hzero, add_zero, h0, h1, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  have hden : meshNode tGrid h p.succ - meshNode tGrid h p.castSucc ≠ 0 :=
    (meshNode_succ_sub_castSucc_pos htGrid h p).ne'
  have h1sub : 1 - (t.1 - meshNode tGrid h p.castSucc) /
        (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc) =
      (meshNode tGrid h p.succ - t.1) /
        (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc) := by
    rw [eq_div_iff hden]
    linarith [div_mul_cancel₀ (t.1 - meshNode tGrid h p.castSucc) hden]
  rw [h1sub]; ring

/-- Cell-wise affine formula for `piecewiseLinearApprox` on `[τ_p, τ_{p+1}]`:
`X_N(t) = v_p + (v_{p+1} - v_p) / (τ_{p+1} - τ_p) * (t - τ_p)`. -/
theorem piecewiseLinearApprox_panel_eq {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (p : Fin (totalPanels tGrid h))
    {t : Icc (tGrid 0) (tGrid (Fin.last m))}
    (ht : t.1 ∈ Icc (meshNode tGrid h p.castSucc) (meshNode tGrid h p.succ)) :
    piecewiseLinearApprox hm htGrid hh v t =
      v p.castSucc +
        (v p.succ - v p.castSucc) /
          (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc) *
            (t.1 - meshNode tGrid h p.castSucc) := by
  rw [piecewiseLinearApprox_panel_eq_lineMap hm htGrid hh v p ht,
    AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  ring

/-- Nodal exactness: `piecewiseLinearApprox` evaluates to `v i` at the `i`-th mesh node `τ_i`. -/
@[simp, grind =]
theorem piecewiseLinearApprox_meshNode {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (i : Fin (totalPanels tGrid h + 1)) :
    piecewiseLinearApprox hm htGrid hh v ⟨meshNode tGrid h i, meshNode_mem_Icc htGrid h i⟩ =
      v i := by
  have hN : 0 < totalPanels tGrid h := totalPanels_pos hm tGrid h
  by_cases hi : i.1 < totalPanels tGrid h
  · let p : Fin (totalPanels tGrid h) := ⟨i.1, hi⟩
    have hp : p.castSucc = i := Fin.ext rfl
    have hmem : meshNode tGrid h i ∈
        Icc (meshNode tGrid h p.castSucc) (meshNode tGrid h p.succ) := by
      rw [hp]
      exact ⟨le_rfl, ((strictMono_meshNode htGrid h) p.castSucc_lt_succ).le⟩
    rw [piecewiseLinearApprox_panel_eq hm htGrid hh v p hmem, hp, sub_self, mul_zero, add_zero]
  · have hi_last : i = Fin.last (totalPanels tGrid h) := by
      ext; simp [Fin.val_last]; omega
    let p : Fin (totalPanels tGrid h) := ⟨totalPanels tGrid h - 1, Nat.sub_lt hN zero_lt_one⟩
    have hp : p.succ = Fin.last (totalPanels tGrid h) := by
      ext; simp [p, Fin.val_last]; omega
    subst hi_last
    have hmem : meshNode tGrid h (Fin.last (totalPanels tGrid h)) ∈
        Icc (meshNode tGrid h p.castSucc) (meshNode tGrid h p.succ) := by
      rw [← hp]
      exact ⟨((strictMono_meshNode htGrid h) p.castSucc_lt_succ).le, le_rfl⟩
    have hden : meshNode tGrid h p.succ - meshNode tGrid h p.castSucc ≠ 0 :=
      (meshNode_succ_sub_castSucc_pos htGrid h p).ne'
    rw [piecewiseLinearApprox_panel_eq hm htGrid hh v p hmem, ← hp, div_mul_cancel₀ _ hden]
    ring

/-- Clamped extension evaluation of `piecewiseLinearApprox` at `meshNode tGrid h i`. -/
@[simp, grind =]
theorem iccExtend_piecewiseLinearApprox_meshNode {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (ht₀T : tGrid 0 ≤ tGrid (Fin.last m))
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (i : Fin (totalPanels tGrid h + 1)) :
    IccExtend ht₀T (piecewiseLinearApprox hm htGrid hh v) (meshNode tGrid h i) = v i := by
  rw [IccExtend_of_mem ht₀T _ (meshNode_mem_Icc htGrid h i), piecewiseLinearApprox_meshNode]

@[simp, grind =]
theorem piecewiseLinearApprox_zero {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h) :
    piecewiseLinearApprox hm htGrid hh 0 = 0 := by
  ext t; simp [piecewiseLinearApprox_apply]

/-- Additivity of `piecewiseLinearApprox` in the nodal vector `v`. -/
theorem piecewiseLinearApprox_add {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (u v : Fin (totalPanels tGrid h + 1) → ℝ) :
    piecewiseLinearApprox hm htGrid hh (u + v) =
      piecewiseLinearApprox hm htGrid hh u + piecewiseLinearApprox hm htGrid hh v := by
  ext t
  simp only [piecewiseLinearApprox_apply, ContinuousMap.add_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Subtraction compatibility of `piecewiseLinearApprox` in the nodal vector `v`. -/
theorem piecewiseLinearApprox_sub {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (u v : Fin (totalPanels tGrid h + 1) → ℝ) :
    piecewiseLinearApprox hm htGrid hh (u - v) =
      piecewiseLinearApprox hm htGrid hh u - piecewiseLinearApprox hm htGrid hh v := by
  ext t
  simp only [piecewiseLinearApprox_apply, ContinuousMap.sub_apply, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- Scalar-multiplication linearity of `piecewiseLinearApprox` in `v`. -/
theorem piecewiseLinearApprox_smul {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (c : ℝ) (v : Fin (totalPanels tGrid h + 1) → ℝ) :
    piecewiseLinearApprox hm htGrid hh (c • v) =
      c • piecewiseLinearApprox hm htGrid hh v := by
  ext t
  simp only [piecewiseLinearApprox_apply, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma exists_panel_of_mem_Icc_grid {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) (h : ℝ)
    {t : ℝ} (ht : t ∈ Icc (tGrid 0) (tGrid (Fin.last m))) :
    ∃ p : Fin (totalPanels tGrid h),
      meshNode tGrid h p.castSucc ≤ t ∧ t ≤ meshNode tGrid h p.succ := by
  have hN : 0 < totalPanels tGrid h := totalPanels_pos hm tGrid h
  have ht_mem : t ∈ Icc (meshNode tGrid h 0)
      (meshNode tGrid h (Fin.last (totalPanels tGrid h))) := by
    rw [meshNode_zero, meshNode_last]; exact ht
  exact exists_panel_of_mem_Icc hN (strictMono_meshNode htGrid h) ht_mem

/-- Exact reproduction of constant nodal vectors by `piecewiseLinearApprox`. -/
@[simp]
theorem piecewiseLinearApprox_const {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h) (c : ℝ) :
    piecewiseLinearApprox hm htGrid hh (fun _ ↦ c) =
      ContinuousMap.const (Icc (tGrid 0) (tGrid (Fin.last m))) c := by
  ext t
  obtain ⟨p, hp1, hp2⟩ := exists_panel_of_mem_Icc_grid hm htGrid h t.2
  rw [piecewiseLinearApprox_panel_eq hm htGrid hh (fun _ ↦ c) p ⟨hp1, hp2⟩]
  simp

/-- Supremum-norm characterization of `piecewiseLinearApprox`:
`‖piecewiseLinearApprox hm htGrid hh v‖ ≤ C` holds if and only if `0 ≤ C` and `|v i| ≤ C` at all
nodes `i`. -/
theorem norm_piecewiseLinearApprox_le_iff {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) {C : ℝ} :
    ‖piecewiseLinearApprox hm htGrid hh v‖ ≤ C ↔
      0 ≤ C ∧ ∀ i : Fin (totalPanels tGrid h + 1), |v i| ≤ C := by
  constructor
  · intro hle
    refine ⟨(norm_nonneg _).trans hle, fun i ↦ ?_⟩
    have hpt := abs_apply_le_norm (piecewiseLinearApprox hm htGrid hh v)
      ⟨meshNode tGrid h i, meshNode_mem_Icc htGrid h i⟩
    rw [piecewiseLinearApprox_meshNode] at hpt
    exact hpt.trans hle
  · rintro ⟨hC0, hv⟩
    refine (ContinuousMap.norm_le _ hC0).mpr fun t ↦ ?_
    obtain ⟨p, hp1, hp2⟩ := exists_panel_of_mem_Icc_grid hm htGrid h t.2
    have hden : 0 < meshNode tGrid h p.succ - meshNode tGrid h p.castSucc :=
      meshNode_succ_sub_castSucc_pos htGrid h p
    set θ : ℝ := (t.1 - meshNode tGrid h p.castSucc) /
        (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hp1) hden.le
    have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
    rw [Real.norm_eq_abs, piecewiseLinearApprox_panel_eq_lineMap hm htGrid hh v p ⟨hp1, hp2⟩,
      AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    calc |(1 - θ) * v p.castSucc + θ * v p.succ|
        ≤ |(1 - θ) * v p.castSucc| + |θ * v p.succ| := abs_add_le _ _
      _ = (1 - θ) * |v p.castSucc| + θ * |v p.succ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * C + θ * C :=
          add_le_add (mul_le_mul_of_nonneg_left (hv p.castSucc) h1θ0)
            (mul_le_mul_of_nonneg_left (hv p.succ) hθ0)
      _ = C := by ring

/-- Uniform modulus-of-continuity error bound for `piecewiseLinearApprox`: if `|g x - g y| ≤ w`
for all `x, y ∈ [t₀, T]` with `|x - y| ≤ h`, then the nodal interpolant of `g` approximates `g`
within `w` in supremum norm. -/
theorem norm_piecewiseLinearApprox_sub_le_of_modulus {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (tGrid 0) (tGrid (Fin.last m))))
    {w : ℝ} (hw : ∀ x ∈ Icc (tGrid 0) (tGrid (Fin.last m)),
      ∀ y ∈ Icc (tGrid 0) (tGrid (Fin.last m)), |x - y| ≤ h → |g x - g y| ≤ w) :
    ‖piecewiseLinearApprox hm htGrid hh (fun i ↦ g (meshNode tGrid h i)) - restrictIcc hg‖ ≤ w := by
  have ht0_mem : tGrid 0 ∈ Icc (tGrid 0) (tGrid (Fin.last m)) :=
    ⟨le_rfl, htGrid.monotone (Fin.zero_le _)⟩
  have hw0 : 0 ≤ w := by
    have := hw (tGrid 0) ht0_mem (tGrid 0) ht0_mem (by simp [hh.le])
    simpa using this
  refine (ContinuousMap.norm_le _ hw0).mpr fun t ↦ ?_
  obtain ⟨p, hp1, hp2⟩ := exists_panel_of_mem_Icc_grid hm htGrid h t.2
  have hstep_pos : 0 < meshNode tGrid h p.succ - meshNode tGrid h p.castSucc :=
    meshNode_succ_sub_castSucc_pos htGrid h p
  have hstep_le : meshNode tGrid h p.succ - meshNode tGrid h p.castSucc ≤ h :=
    meshNode_succ_sub_castSucc_le tGrid hh p
  set θ : ℝ := (t.1 - meshNode tGrid h p.castSucc) /
      (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hp1) hstep_pos.le
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hstep_pos).mpr (by linarith))
  have hd0 : |t.1 - meshNode tGrid h p.castSucc| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hp1)]; linarith
  have hd1 : |t.1 - meshNode tGrid h p.succ| ≤ h := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp2)]; linarith
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, restrictIcc_apply,
    piecewiseLinearApprox_panel_eq_lineMap hm htGrid hh _ p ⟨hp1, hp2⟩,
    AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul, abs_sub_comm]
  calc |g t.1 - ((1 - θ) * g (meshNode tGrid h p.castSucc) + θ * g (meshNode tGrid h p.succ))|
      = |(1 - θ) * (g t.1 - g (meshNode tGrid h p.castSucc)) +
          θ * (g t.1 - g (meshNode tGrid h p.succ))| := by ring_nf
    _ ≤ |(1 - θ) * (g t.1 - g (meshNode tGrid h p.castSucc))| +
          |θ * (g t.1 - g (meshNode tGrid h p.succ))| := abs_add_le _ _
    _ = (1 - θ) * |g t.1 - g (meshNode tGrid h p.castSucc)| +
          θ * |g t.1 - g (meshNode tGrid h p.succ)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * w + θ * w :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (hw t.1 t.2 _ (meshNode_mem_Icc htGrid h p.castSucc) hd0) h1θ0)
          (mul_le_mul_of_nonneg_left
            (hw t.1 t.2 _ (meshNode_mem_Icc htGrid h p.succ) hd1) hθ0)
    _ = w := by ring

/-- Sharp `C²` quadratic uniform interpolation bound on the load-aligned mesh: if
`ContDiffOn ℝ 2 g [t₀, T]` and `|g''(t)| ≤ M₂` on `(t₀, T)` (`0 ≤ M₂`), then
`‖piecewiseLinearApprox hm htGrid hh (fun i ↦ g τ_i) - restrictIcc g.continuousOn‖ ≤ M₂ / 8 * h²`.
-/
theorem norm_piecewiseLinearApprox_sub_le_sq {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (tGrid 0) (tGrid (Fin.last m))))
    {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbdd : ∀ t ∈ Ioo (tGrid 0) (tGrid (Fin.last m)), |iteratedDeriv 2 g t| ≤ M₂) :
    ‖piecewiseLinearApprox hm htGrid hh (fun i ↦ g (meshNode tGrid h i)) -
        restrictIcc hg.continuousOn‖ ≤
      M₂ / 8 * h ^ 2 := by
  set t₀ := tGrid 0
  set T := tGrid (Fin.last m)
  have hg_ioo : ContDiffOn ℝ 2 g (Ioo t₀ T) := hg.mono Ioo_subset_Icc_self
  have hgd : DifferentiableOn ℝ g (Ioo t₀ T) := by
    simpa [iteratedDerivWithin_zero] using
      hg_ioo.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) isOpen_Ioo.uniqueDiffOn
  have hgd2 : DifferentiableOn ℝ (deriv g) (Ioo t₀ T) :=
    (hg_ioo.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
      isOpen_Ioo.uniqueDiffOn).congr fun x hx ↦ by
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx, iteratedDeriv_one]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  obtain ⟨p, hp1, hp2⟩ := exists_panel_of_mem_Icc_grid hm htGrid h t.2
  set c := meshNode tGrid h p.castSucc
  set d := meshNode tGrid h p.succ
  have hcd : c < d := sub_pos.mp (meshNode_succ_sub_castSucc_pos htGrid h p)
  have hdc_le : d - c ≤ h := meshNode_succ_sub_castSucc_le tGrid hh p
  have hc_mem : c ∈ Icc t₀ T := meshNode_mem_Icc htGrid h p.castSucc
  have hd_mem : d ∈ Icc t₀ T := meshNode_mem_Icc htGrid h p.succ
  have hsub_ioo : Ioo c d ⊆ Ioo t₀ T := fun s hs ↦ ⟨hc_mem.1.trans_lt hs.1, hs.2.trans_le hd_mem.2⟩
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, restrictIcc_apply,
    piecewiseLinearApprox_panel_eq_lineMap hm htGrid hh _ p ⟨hp1, hp2⟩, abs_sub_comm]
  have hloc := FiniteElement.abs_sub_lineMap_le_of_iteratedDeriv_two hcd hM₂
    (hg.continuousOn.mono (Icc_subset_Icc hc_mem.1 hd_mem.2))
    (hgd.mono hsub_ioo) (hgd2.mono hsub_ioo) (fun s hs ↦ hbdd s (hsub_ioo hs)) ⟨hp1, hp2⟩
  have hsq : (d - c) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (sub_pos.mpr hcd).le hdc_le 2
  calc |g t.1 - AffineMap.lineMap (g c) (g d) ((t.1 - c) / (d - c))|
      ≤ (d - c) ^ 2 / 8 * M₂ := hloc
    _ ≤ h ^ 2 / 8 * M₂ := by gcongr
    _ = M₂ / 8 * h ^ 2 := by ring

/-- Compactness corollary of `norm_piecewiseLinearApprox_sub_le_sq`: every `ContDiffOn ℝ 2`
function on `[t₀, T]` admits an explicit `O(h²)` interpolation constant `M₂ ≥ 0`. -/
theorem exists_norm_piecewiseLinearApprox_sub_le_sq {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (tGrid 0) (tGrid (Fin.last m)))) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ {h : ℝ} (hh : 0 < h),
      ‖piecewiseLinearApprox hm htGrid hh (fun i ↦ g (meshNode tGrid h i)) -
          restrictIcc hg.continuousOn‖ ≤
        M₂ / 8 * h ^ 2 := by
  set t₀ := tGrid 0
  set T := tGrid (Fin.last m)
  have ht₀T : t₀ < T := htGrid (by change 0 < m; exact hm)
  have hcont2 : ContinuousOn (iteratedDerivWithin 2 g (Icc t₀ T)) (Icc t₀ T) :=
    hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc ht₀T)
  obtain ⟨M₂, hM₂_bdd⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂_bdd t₀ (left_mem_Icc.mpr ht₀T.le))
  refine ⟨M₂, hM₂0, fun {h} hh ↦ norm_piecewiseLinearApprox_sub_le_sq hm htGrid hh hg hM₂0 ?_⟩
  intro t ht
  have heq : iteratedDeriv 2 g t = iteratedDerivWithin 2 g (Icc t₀ T) t :=
    (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht₀T)
      (hg.contDiffAt (Icc_mem_nhds ht.1 ht.2)) (Ioo_subset_Icc_self ht)).symm
  rw [heq, ← Real.norm_eq_abs]
  exact hM₂_bdd t (Ioo_subset_Icc_self ht)

/-! ### 3. Midpoint Collocation SLAE (`\label{eqv3:3}`–`\label{eqv3:6}`) -/

private lemma sum_intervalIntegral_meshNode {m : ℕ} {tGrid : Fin (m + 1) → ℝ}
    (htGrid : StrictMono tGrid) (h : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (tGrid 0) (tGrid (Fin.last m)))) :
    ∀ r : ℕ, (hr : r ≤ totalPanels tGrid h) →
      (∫ s in (tGrid 0)..(meshNode tGrid h ⟨r, Nat.lt_succ_of_le hr⟩), g s) =
        ∑ p : Fin (totalPanels tGrid h) with p.1 < r,
          ∫ s in (meshNode tGrid h p.castSucc)..(meshNode tGrid h p.succ), g s
  | 0, _ => by simp
  | r + 1, hr => by
    have hr' : r ≤ totalPanels tGrid h := Nat.le_of_succ_le hr
    let p₀ : Fin (totalPanels tGrid h) := ⟨r, hr⟩
    have hp₀_cast : p₀.castSucc = ⟨r, Nat.lt_succ_of_le hr'⟩ := Fin.ext rfl
    have hp₀_succ : p₀.succ = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := Fin.ext rfl
    have hmem0 : tGrid 0 ∈ Icc (tGrid 0) (tGrid (Fin.last m)) :=
      meshNode_zero tGrid h ▸ meshNode_mem_Icc htGrid h 0
    have hmem1 : meshNode tGrid h p₀.castSucc ∈ Icc (tGrid 0) (tGrid (Fin.last m)) :=
      meshNode_mem_Icc htGrid h p₀.castSucc
    have hmem2 : meshNode tGrid h p₀.succ ∈ Icc (tGrid 0) (tGrid (Fin.last m)) :=
      meshNode_mem_Icc htGrid h p₀.succ
    have hint1 : IntervalIntegrable g volume (tGrid 0) (meshNode tGrid h p₀.castSucc) :=
      (hg.mono (uIcc_subset_Icc hmem0 hmem1)).intervalIntegrable
    have hint2 : IntervalIntegrable g volume (meshNode tGrid h p₀.castSucc)
        (meshNode tGrid h p₀.succ) :=
      (hg.mono (uIcc_subset_Icc hmem1 hmem2)).intervalIntegrable
    rw [← hp₀_succ, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      hp₀_cast, sum_intervalIntegral_meshNode htGrid h hg r hr']
    have hfilter : ({p : Fin (totalPanels tGrid h) | p.1 < r + 1} :
        Finset (Fin (totalPanels tGrid h))) =
        insert p₀ ({p : Fin (totalPanels tGrid h) | p.1 < r} :
          Finset (Fin (totalPanels tGrid h))) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hp
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · simp [p₀]
        · omega
    have hnotmem : p₀ ∉ ({p : Fin (totalPanels tGrid h) | p.1 < r} :
        Finset (Fin (totalPanels tGrid h))) := by
      simp [p₀]
    rw [hfilter, Finset.sum_insert hnotmem, hp₀_cast, add_comm]

/-- Exact collocation integral panel split: on `[t₀, τ_i]`, the integral of
`s ↦ K(τ_i, s) X_N(s)` decomposes into the sum of panel integrals over `p < i` with the explicit
affine formula on each panel `[τ_p, τ_{p+1}]`. -/
theorem integral_piecewiseLinearApprox_eq_sum_panels {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (ht₀T : tGrid 0 ≤ tGrid (Fin.last m))
    {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry
      (Icc (tGrid 0) (tGrid (Fin.last m)) ×ˢ Icc (tGrid 0) (tGrid (Fin.last m))))
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (i : Fin (totalPanels tGrid h + 1)) :
    (∫ s in (tGrid 0)..(meshNode tGrid h i),
        K (meshNode tGrid h i) s * IccExtend ht₀T (piecewiseLinearApprox hm htGrid hh v) s) =
      ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
        ∫ s in (meshNode tGrid h p.castSucc)..(meshNode tGrid h p.succ),
          K (meshNode tGrid h i) s *
            (v p.castSucc +
              (v p.succ - v p.castSucc) /
                (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc) *
                  (s - meshNode tGrid h p.castSucc)) := by
  have hτi : meshNode tGrid h i ∈ Icc (tGrid 0) (tGrid (Fin.last m)) :=
    meshNode_mem_Icc htGrid h i
  have hKi : ContinuousOn (fun s ↦ K (meshNode tGrid h i) s)
      (Icc (tGrid 0) (tGrid (Fin.last m))) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hτi, hs⟩
  have hg : ContinuousOn
      (fun s ↦ K (meshNode tGrid h i) s *
        IccExtend ht₀T (piecewiseLinearApprox hm htGrid hh v) s)
      (Icc (tGrid 0) (tGrid (Fin.last m))) :=
    hKi.mul (continuousOn_iccExtend ht₀T _)
  have hi_le : i.1 ≤ totalPanels tGrid h := Nat.le_of_lt_succ i.isLt
  have hsplit := sum_intervalIntegral_meshNode htGrid h hg i.1 hi_le
  have hi_eq : (⟨i.1, Nat.lt_succ_of_le hi_le⟩ : Fin (totalPanels tGrid h + 1)) = i := Fin.ext rfl
  rw [hi_eq] at hsplit
  rw [hsplit]
  refine Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
  have hle : meshNode tGrid h p.castSucc ≤ meshNode tGrid h p.succ :=
    sub_nonneg.mp (meshNode_succ_sub_castSucc_pos htGrid h p).le
  rw [uIcc_of_le hle] at hs
  have hs_global : s ∈ Icc (tGrid 0) (tGrid (Fin.last m)) :=
    ⟨(meshNode_mem_Icc htGrid h p.castSucc).1.trans hs.1,
      hs.2.trans (meshNode_mem_Icc htGrid h p.succ).2⟩
  rw [IccExtend_of_mem ht₀T _ hs_global,
    piecewiseLinearApprox_panel_eq hm htGrid hh v p hs]

/-- Composite midpoint collocation weight
`J_{i, p} = (λ / 2) (τ_{p+1} - τ_p) K(τ_i, (τ_p + τ_{p+1}) / 2)`. -/
noncomputable def quadWeight {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (i : Fin (totalPanels tGrid h + 1)) (p : Fin (totalPanels tGrid h)) : ℝ :=
  (lam / 2) * (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc) *
    K (meshNode tGrid h i) ((meshNode tGrid h p.castSucc + meshNode tGrid h p.succ) / 2)

/-- Definitional equation for `quadWeight`. -/
theorem quadWeight_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (i : Fin (totalPanels tGrid h + 1)) (p : Fin (totalPanels tGrid h)) :
    quadWeight tGrid h K lam i p =
      (lam / 2) * (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc) *
        K (meshNode tGrid h i) ((meshNode tGrid h p.castSucc + meshNode tGrid h p.succ) / 2) := rfl

@[simp, grind =]
theorem quadWeight_zero_lam {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (K : ℝ → ℝ → ℝ) (i : Fin (totalPanels tGrid h + 1)) (p : Fin (totalPanels tGrid h)) :
    quadWeight tGrid h K 0 i p = 0 := by
  simp [quadWeight_def]

/-- The `(N_h + 1) × (N_h + 1)` midpoint collocation matrix assembling the diagonal term
`a₀(τ_i)`, the load columns at `interiorLoadIdx tGrid h j`, and the lower-triangular composite
midpoint Volterra weights `-J_{i, p}`. -/
noncomputable def collocationMatrix {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    Matrix (Fin (totalPanels tGrid h + 1)) (Fin (totalPanels tGrid h + 1)) ℝ :=
  Matrix.of fun i q ↦
    (if q = i then a₀ (meshNode tGrid h i) else 0) +
      (∑ j : Fin (m - 1),
        if q = interiorLoadIdx tGrid h j then a j (meshNode tGrid h i) else 0) -
      (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
        quadWeight tGrid h K lam i p *
          ((if q = p.castSucc then 1 else 0) + (if q = p.succ then 1 else 0)))

/-- Entrywise definitional equation for `collocationMatrix`. -/
theorem collocationMatrix_apply {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (i q : Fin (totalPanels tGrid h + 1)) :
    collocationMatrix tGrid h a₀ a K lam i q =
      (if q = i then a₀ (meshNode tGrid h i) else 0) +
        (∑ j : Fin (m - 1),
          if q = interiorLoadIdx tGrid h j then a j (meshNode tGrid h i) else 0) -
        (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
          quadWeight tGrid h K lam i p *
            ((if q = p.castSucc then 1 else 0) + (if q = p.succ then 1 else 0))) := rfl

/-- Right-hand side vector `collocationRHS tGrid h f = fun i ↦ f (meshNode tGrid h i)` of the
midpoint collocation SLAE. -/
noncomputable def collocationRHS {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (f : ℝ → ℝ) :
    Fin (totalPanels tGrid h + 1) → ℝ :=
  fun i ↦ f (meshNode tGrid h i)

/-- Definitional equation for `collocationRHS`. -/
theorem collocationRHS_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (f : ℝ → ℝ) :
    collocationRHS tGrid h f = fun i ↦ f (meshNode tGrid h i) := rfl

@[simp, grind =]
theorem collocationRHS_apply {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ) (f : ℝ → ℝ)
    (i : Fin (totalPanels tGrid h + 1)) :
    collocationRHS tGrid h f i = f (meshNode tGrid h i) := rfl

/-- Matrix-vector action of `collocationMatrix`:
`(A v)_i = a₀(τ_i) v_i + ∑_j a_j(τ_i) v_{ν_j} - ∑_{p < i} J_{i, p} (v_p + v_{p+1})`. -/
@[simp, grind =]
theorem collocationMatrix_mulVec_apply {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (i : Fin (totalPanels tGrid h + 1)) :
    (collocationMatrix tGrid h a₀ a K lam *ᵥ v) i =
      a₀ (meshNode tGrid h i) * v i +
        (∑ j : Fin (m - 1), a j (meshNode tGrid h i) * v (interiorLoadIdx tGrid h j)) -
        ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
          quadWeight tGrid h K lam i p * (v p.castSucc + v p.succ) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [collocationMatrix_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hdiag : (∑ q : Fin (totalPanels tGrid h + 1),
      (if q = i then a₀ (meshNode tGrid h i) else 0) * v q) =
      a₀ (meshNode tGrid h i) * v i := by
    simp [ite_mul]
  have hload : (∑ q : Fin (totalPanels tGrid h + 1),
      (∑ j : Fin (m - 1),
        if q = interiorLoadIdx tGrid h j then a j (meshNode tGrid h i) else 0) * v q) =
      ∑ j : Fin (m - 1), a j (meshNode tGrid h i) * v (interiorLoadIdx tGrid h j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [ite_mul]
  have hquad : (∑ q : Fin (totalPanels tGrid h + 1),
      (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
        quadWeight tGrid h K lam i p *
          ((if q = p.castSucc then 1 else 0) + (if q = p.succ then 1 else 0))) * v q) =
      ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
        quadWeight tGrid h K lam i p * (v p.castSucc + v p.succ) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hq_sum : (∑ q : Fin (totalPanels tGrid h + 1),
        quadWeight tGrid h K lam i p *
          ((if q = p.castSucc then 1 else 0) + (if q = p.succ then 1 else 0)) * v q) =
        quadWeight tGrid h K lam i p *
          ((∑ q, (if q = p.castSucc then 1 else 0) * v q) +
            ∑ q, (if q = p.succ then 1 else 0) * v q) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hq_sum]
    simp [ite_mul]
  rw [hdiag, hload, hquad]

/-- Row-`0` evaluation of `collocationMatrix *ᵥ v`. -/
theorem collocationMatrix_mulVec_zero {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) :
    (collocationMatrix tGrid h a₀ a K lam *ᵥ v) 0 =
      a₀ (meshNode tGrid h 0) * v 0 +
        ∑ j : Fin (m - 1), a j (meshNode tGrid h 0) * v (interiorLoadIdx tGrid h j) := by
  simp [collocationMatrix_mulVec_apply]

private noncomputable def safeQuad {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (K : ℝ → ℝ → ℝ) (lam : ℝ) (i : Fin (totalPanels tGrid h + 1)) (p : ℕ) : ℝ :=
  if hp : p < totalPanels tGrid h then quadWeight tGrid h K lam i ⟨p, hp⟩ else 0

private noncomputable def safeVec {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (q : ℕ) : ℝ :=
  if hq : q < totalPanels tGrid h + 1 then v ⟨q, hq⟩ else 0

/-- Row-expanded lower-triangular-plus-load identity for row `i = r.succ`
(`r : Fin (totalPanels tGrid h)`):
`(A v)_{r+1} = -J_{r+1, 0} v_0 + ∑_{q=1}^r (-J_{r+1, q-1} - J_{r+1, q}) v_q +
(a₀(τ_{r+1}) - J_{r+1, r}) v_{r+1} + ∑_j a_j(τ_{r+1}) v_{ν_j}`. -/
theorem collocationMatrix_mulVec_row_expanded {m : ℕ} (hm : 0 < m)
    (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (r : Fin (totalPanels tGrid h)) :
    (collocationMatrix tGrid h a₀ a K lam *ᵥ v) r.succ =
      -quadWeight tGrid h K lam r.succ ⟨0, totalPanels_pos hm tGrid h⟩ * v 0 +
        (∑ q ∈ (Finset.Ico 1 (r.1 + 1)).attach,
          (-quadWeight tGrid h K lam r.succ
              ⟨q.1 - 1, lt_of_lt_of_le (by have := (Finset.mem_Ico.mp q.2).2; omega) r.isLt⟩ -
            quadWeight tGrid h K lam r.succ
              ⟨q.1, lt_of_lt_of_le (Finset.mem_Ico.mp q.2).2 r.isLt⟩) *
            v ⟨q.1, lt_of_lt_of_le (Finset.mem_Ico.mp q.2).2 (Nat.le_succ_of_le r.isLt)⟩) +
        (a₀ (meshNode tGrid h r.succ) - quadWeight tGrid h K lam r.succ r) * v r.succ +
        ∑ j : Fin (m - 1), a j (meshNode tGrid h r.succ) * v (interiorLoadIdx tGrid h j) := by
  have hN : 0 < totalPanels tGrid h := totalPanels_pos hm tGrid h
  rw [collocationMatrix_mulVec_apply]
  have hfin_sum :
      (∑ p : Fin (totalPanels tGrid h) with p.1 < r.succ.1,
          quadWeight tGrid h K lam r.succ p * (v p.castSucc + v p.succ)) =
        (∑ p ∈ Finset.range (r.1 + 1), safeQuad tGrid h K lam r.succ p * safeVec tGrid h v p) +
          ∑ p ∈ Finset.range (r.1 + 1),
            safeQuad tGrid h K lam r.succ p * safeVec tGrid h v (p + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun (p : Fin (totalPanels tGrid h)) _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hp
      exact Finset.mem_range.mpr hp
    · intro p₁ _ p₂ _ heq; exact Fin.ext heq
    · intro p hp
      have hp_lt_r : p < r.1 + 1 := Finset.mem_range.mp hp
      have hp_lt_N : p < totalPanels tGrid h := lt_of_lt_of_le hp_lt_r r.isLt
      exact ⟨⟨p, hp_lt_N⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_lt_r⟩, rfl⟩
    · intro p _
      have hp1 : p.1 < totalPanels tGrid h + 1 := Nat.lt_succ_of_lt p.isLt
      have hp2 : p.1 + 1 < totalPanels tGrid h + 1 := Nat.succ_lt_succ p.isLt
      simp only [safeQuad, safeVec, dite_eq_left p.isLt, dite_eq_left hp1, dite_eq_left hp2]
      have hc : (⟨p.1, hp1⟩ : Fin (totalPanels tGrid h + 1)) = p.castSucc := Fin.ext rfl
      have hs : (⟨p.1 + 1, hp2⟩ : Fin (totalPanels tGrid h + 1)) = p.succ := Fin.ext rfl
      rw [hc, hs]; ring
  have hfirst :
      (∑ p ∈ Finset.range (r.1 + 1), safeQuad tGrid h K lam r.succ p * safeVec tGrid h v p) =
      safeQuad tGrid h K lam r.succ 0 * safeVec tGrid h v 0 +
        ∑ q ∈ Finset.Ico 1 (r.1 + 1),
          safeQuad tGrid h K lam r.succ q * safeVec tGrid h v q := by
    have hsplit : Finset.range (r.1 + 1) = insert 0 (Finset.Ico 1 (r.1 + 1)) := by
      ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
  have hsecond :
      (∑ p ∈ Finset.range (r.1 + 1), safeQuad tGrid h K lam r.succ p * safeVec tGrid h v (p + 1)) =
      (∑ q ∈ Finset.Ico 1 (r.1 + 1),
        safeQuad tGrid h K lam r.succ (q - 1) * safeVec tGrid h v q) +
        safeQuad tGrid h K lam r.succ r.1 * safeVec tGrid h v (r.1 + 1) := by
    rw [Finset.sum_range_succ]
    congr 1
    refine Finset.sum_bij (fun p _ ↦ p + 1) ?_ ?_ ?_ ?_
    · intro p hp
      have := Finset.mem_range.mp hp
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h1; omega
    · intro q hq
      have hq' := Finset.mem_Ico.mp hq
      exact ⟨q - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro p _; simp
  have hw0 :
      safeQuad tGrid h K lam r.succ 0 * safeVec tGrid h v 0 =
        quadWeight tGrid h K lam r.succ ⟨0, hN⟩ * v 0 := by
    have h01 : 0 < totalPanels tGrid h + 1 := Nat.succ_pos _
    simp only [safeQuad, safeVec, dite_eq_left hN, dite_eq_left h01]; rfl
  have hwr :
      safeQuad tGrid h K lam r.succ r.1 * safeVec tGrid h v (r.1 + 1) =
        quadWeight tGrid h K lam r.succ r * v r.succ := by
    have hr1 : r.1 + 1 < totalPanels tGrid h + 1 := Nat.succ_lt_succ r.isLt
    simp only [safeQuad, safeVec, dite_eq_left r.isLt, dite_eq_left hr1]; rfl
  have hmid :
      (∑ q ∈ (Finset.Ico 1 (r.1 + 1)).attach,
          (-quadWeight tGrid h K lam r.succ
              ⟨q.1 - 1, lt_of_lt_of_le (by have := (Finset.mem_Ico.mp q.2).2; omega) r.isLt⟩ -
            quadWeight tGrid h K lam r.succ
              ⟨q.1, lt_of_lt_of_le (Finset.mem_Ico.mp q.2).2 r.isLt⟩) *
            v ⟨q.1, lt_of_lt_of_le (Finset.mem_Ico.mp q.2).2 (Nat.le_succ_of_le r.isLt)⟩) =
        -((∑ q ∈ Finset.Ico 1 (r.1 + 1),
            safeQuad tGrid h K lam r.succ q * safeVec tGrid h v q) +
          ∑ q ∈ Finset.Ico 1 (r.1 + 1),
            safeQuad tGrid h K lam r.succ (q - 1) * safeVec tGrid h v q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_attach (Finset.Ico 1 (r.1 + 1))
        (fun q ↦ -(safeQuad tGrid h K lam r.succ q * safeVec tGrid h v q +
          safeQuad tGrid h K lam r.succ (q - 1) * safeVec tGrid h v q))]
    refine Finset.sum_congr rfl fun ⟨q, hq⟩ _ ↦ ?_
    have hq' := Finset.mem_Ico.mp hq
    have hqN : q < totalPanels tGrid h := lt_of_lt_of_le hq'.2 r.isLt
    have hq1N : q - 1 < totalPanels tGrid h := lt_of_lt_of_le (by omega) r.isLt
    have hqN1 : q < totalPanels tGrid h + 1 := Nat.lt_succ_of_lt hqN
    simp only [safeQuad, safeVec, dite_eq_left hqN, dite_eq_left hq1N, dite_eq_left hqN1]
    ring
  rw [hfin_sum, hfirst, hsecond, hw0, hwr, hmid]
  ring

/-- Single-load (`m = 2`) specialization of `collocationMatrix_mulVec_apply`, where the unique
interior load term legitimately factors as `a 0 (τ_i) * v (interiorLoadIdx tGrid h 0)`. -/
theorem collocationMatrix_mulVec_single_load (tGrid : Fin 3 → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin 1 → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (i : Fin (totalPanels tGrid h + 1)) :
    (collocationMatrix tGrid h a₀ a K lam *ᵥ v) i =
      a₀ (meshNode tGrid h i) * v i +
        a 0 (meshNode tGrid h i) * v (interiorLoadIdx tGrid h 0) -
        ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
          quadWeight tGrid h K lam i p * (v p.castSucc + v p.succ) := by
  rw [collocationMatrix_mulVec_apply, Fin.sum_univ_one]

end Papers.arxiv_2503_21452
