module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Jackson, "The Chromatic Tiling
   Theorem: Scaling Laws and the Separation Dimension of Fractal Partitions", arXiv:2501.00892,
   https://arxiv.org/abs/2501.00892. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Hausdorff Ahlfors Regularity and Measure Bounds

Hausdorff-measure formulation of Ahlfors $d$-regularity from Robin Jackson, *The Chromatic Tiling
Theorem: Scaling Laws and the Separation Dimension of Fractal Partitions* (`arXiv:2501.00892`),
Section 2, together with equivalence bridges to `MeasureTheory.IsAhlforsRegularUpTo`, zero-
dimensional witnesses, and global scale-invariant Hausdorff measure upper bounds.

## Main declarations

- **Definitions**: `Papers.arxiv_2501_00892.IsHausdorffAhlforsRegularWith`,
  `Papers.arxiv_2501_00892.IsHausdorffAhlforsRegular`.
- **Projections**: `Papers.arxiv_2501_00892.IsHausdorffAhlforsRegularWith.isCompact`,
  `Papers.arxiv_2501_00892.IsHausdorffAhlforsRegularWith.nonneg_dim`,
  `Papers.arxiv_2501_00892.IsHausdorffAhlforsRegularWith.dimH_eq`,
  `Papers.arxiv_2501_00892.IsHausdorffAhlforsRegularWith.c₁_pos`,
  `Papers.arxiv_2501_00892.IsHausdorffAhlforsRegularWith.c₂_pos`,
  `Papers.arxiv_2501_00892.IsHausdorffAhlforsRegularWith.c₁_le_c₂`.
- **Measure bridges and global bounds**:
  `IsHausdorffAhlforsRegularWith.le_hausdorffMeasure_inter_ball_of_le_diam`,
  `IsHausdorffAhlforsRegularWith.toIsAhlforsRegularUpTo`,
  `IsHausdorffAhlforsRegularWith.hausdorffMeasure_lt_top`,
  `isHausdorffAhlforsRegularWith_of_isAhlforsRegularUpTo`,
  `isHausdorffAhlforsRegular_of_isAhlforsRegularUpTo`,
  `exists_half_diam_cover`, `exists_half_diam_cover_euclidean`,
  `IsHausdorffAhlforsRegularWith.hausdorffMeasure_inter_ball_le_of_cover`,
  `IsHausdorffAhlforsRegularWith.hausdorffMeasure_inter_ball_le_euclidean`
  (all in `Papers.arxiv_2501_00892`).
- **Zero-dimensional witnesses**:
  `Papers.arxiv_2501_00892.isHausdorffAhlforsRegularWith_zero_of_finite`,
  `Papers.arxiv_2501_00892.isHausdorffAhlforsRegularWith_empty`,
  `Papers.arxiv_2501_00892.isHausdorffAhlforsRegularWith_singleton`,
  `Papers.arxiv_2501_00892.not_isHausdorffAhlforsRegular_singleton_of_pos`.

## Source correspondence

- `Chromatic_Tiling_Theorem.tex`:
  Definition 2.1 (`\label{sec:framework}`, lines 125–129).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00892

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

section AhlforsRegular

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A set $F \subseteq X$ is *Hausdorff Ahlfors $(d, C_1, C_2)$-regular* if $F$ is compact,
$d \ge 0$, $\dim_{\mathrm{H}}(F) = d$, $C_1, C_2 > 0$, and for every $x \in F$ and
$0 < r < \mathrm{diam}(F)$,
$$C_1 r^d \le \mathcal{H}^d(F \cap B(x, r)) \le C_2 r^d.$$ -/
def IsHausdorffAhlforsRegularWith (d C₁ C₂ : ℝ) (F : Set X) : Prop :=
  IsCompact F ∧ 0 ≤ d ∧ dimH F = ENNReal.ofReal d ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < Metric.diam F →
      ENNReal.ofReal (C₁ * r ^ d) ≤ μH[d] (F ∩ Metric.ball x r) ∧
        μH[d] (F ∩ Metric.ball x r) ≤ ENNReal.ofReal (C₂ * r ^ d)

/-- Definitional unfolding of `IsHausdorffAhlforsRegularWith`. -/
theorem isHausdorffAhlforsRegularWith_def (d C₁ C₂ : ℝ) (F : Set X) :
    IsHausdorffAhlforsRegularWith d C₁ C₂ F =
      (IsCompact F ∧ 0 ≤ d ∧ dimH F = ENNReal.ofReal d ∧ 0 < C₁ ∧ 0 < C₂ ∧
        ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < Metric.diam F →
          ENNReal.ofReal (C₁ * r ^ d) ≤ μH[d] (F ∩ Metric.ball x r) ∧
            μH[d] (F ∩ Metric.ball x r) ≤ ENNReal.ofReal (C₂ * r ^ d)) := by rfl

@[simp, grind =]
theorem isHausdorffAhlforsRegularWith_iff {d C₁ C₂ : ℝ} {F : Set X} :
    IsHausdorffAhlforsRegularWith d C₁ C₂ F ↔
      IsCompact F ∧ 0 ≤ d ∧ dimH F = ENNReal.ofReal d ∧ 0 < C₁ ∧ 0 < C₂ ∧
        ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < Metric.diam F →
          ENNReal.ofReal (C₁ * r ^ d) ≤ μH[d] (F ∩ Metric.ball x r) ∧
            μH[d] (F ∩ Metric.ball x r) ≤ ENNReal.ofReal (C₂ * r ^ d) := by rfl

/-- A set $F \subseteq X$ is *Hausdorff Ahlfors $d$-regular* if it is Hausdorff Ahlfors
$(d, C_1, C_2)$-regular for some $C_1, C_2 > 0$. -/
def IsHausdorffAhlforsRegular (d : ℝ) (F : Set X) : Prop :=
  ∃ C₁ C₂ : ℝ, IsHausdorffAhlforsRegularWith d C₁ C₂ F

/-- Definitional unfolding of `IsHausdorffAhlforsRegular`. -/
theorem isHausdorffAhlforsRegular_def (d : ℝ) (F : Set X) :
    IsHausdorffAhlforsRegular d F = ∃ C₁ C₂ : ℝ, IsHausdorffAhlforsRegularWith d C₁ C₂ F := by rfl

@[simp, grind =]
theorem isHausdorffAhlforsRegular_iff {d : ℝ} {F : Set X} :
    IsHausdorffAhlforsRegular d F ↔ ∃ C₁ C₂ : ℝ, IsHausdorffAhlforsRegularWith d C₁ C₂ F := by rfl

section Projections

variable {d C₁ C₂ : ℝ} {F : Set X}

/-- Compactness of a Hausdorff Ahlfors $(d, C_1, C_2)$-regular set. -/
theorem IsHausdorffAhlforsRegularWith.isCompact (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) :
    IsCompact F := h.1

/-- Nonnegativity $d \ge 0$ of the regularity dimension. -/
theorem IsHausdorffAhlforsRegularWith.nonneg_dim (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) :
    0 ≤ d := h.2.1

/-- Exact Hausdorff dimension $\dim_{\mathrm{H}}(F) = d$. -/
theorem IsHausdorffAhlforsRegularWith.dimH_eq (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) :
    dimH F = ENNReal.ofReal d := h.2.2.1

/-- Strict positivity $C_1 > 0$ of the lower Ahlfors constant. -/
theorem IsHausdorffAhlforsRegularWith.c₁_pos (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) :
    0 < C₁ := h.2.2.2.1

/-- Strict positivity $C_2 > 0$ of the upper Ahlfors constant. -/
theorem IsHausdorffAhlforsRegularWith.c₂_pos (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) :
    0 < C₂ := h.2.2.2.2.1

/-- Lower open-ball Hausdorff measure bound $C_1 r^d \le \mathcal{H}^d(F \cap B(x, r))$. -/
theorem IsHausdorffAhlforsRegularWith.le_hausdorffMeasure_inter_ball
    (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) {x : X} (hx : x ∈ F) {r : ℝ} (hr : 0 < r)
    (hrdiam : r < Metric.diam F) :
    ENNReal.ofReal (C₁ * r ^ d) ≤ μH[d] (F ∩ Metric.ball x r) := (h.2.2.2.2.2 x hx r hr hrdiam).1

/-- Upper open-ball Hausdorff measure bound $\mathcal{H}^d(F \cap B(x, r)) \le C_2 r^d$. -/
theorem IsHausdorffAhlforsRegularWith.hausdorffMeasure_inter_ball_le
    (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) {x : X} (hx : x ∈ F) {r : ℝ} (hr : 0 < r)
    (hrdiam : r < Metric.diam F) :
    μH[d] (F ∩ Metric.ball x r) ≤ ENNReal.ofReal (C₂ * r ^ d) := (h.2.2.2.2.2 x hx r hr hrdiam).2

/-- Existential projection from `IsHausdorffAhlforsRegularWith` to `IsHausdorffAhlforsRegular`. -/
theorem IsHausdorffAhlforsRegularWith.isHausdorffAhlforsRegular
    (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) : IsHausdorffAhlforsRegular d F := ⟨C₁, C₂, h⟩

/-- Whenever $\mathrm{diam}(F) > 0$, the regularity constants satisfy $C_1 \le C_2$. -/
theorem IsHausdorffAhlforsRegularWith.c₁_le_c₂
    (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) (hdiam : 0 < Metric.diam F) : C₁ ≤ C₂ := by
  have hne : F.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Metric.diam_empty] at hdiam
    exact lt_irrefl 0 hdiam
  obtain ⟨x, hx⟩ := hne
  have hr : 0 < Metric.diam F / 2 := half_pos hdiam
  have hrd : Metric.diam F / 2 < Metric.diam F := half_lt_self hdiam
  have hle := (h.le_hausdorffMeasure_inter_ball hx hr hrd).trans
    (h.hausdorffMeasure_inter_ball_le hx hr hrd)
  have hpow : 0 < (Metric.diam F / 2) ^ d := Real.rpow_pos_of_pos hr d
  exact le_of_mul_le_mul_right
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.c₂_pos.le hpow.le)).mp hle) hpow

/-- Compactness of a Hausdorff Ahlfors $d$-regular set. -/
theorem IsHausdorffAhlforsRegular.isCompact (h : IsHausdorffAhlforsRegular d F) : IsCompact F :=
  let ⟨_, _, hw⟩ := h; hw.isCompact

/-- Nonnegativity $d \ge 0$ of the regularity dimension of a Hausdorff Ahlfors $d$-regular set. -/
theorem IsHausdorffAhlforsRegular.nonneg_dim (h : IsHausdorffAhlforsRegular d F) : 0 ≤ d :=
  let ⟨_, _, hw⟩ := h; hw.nonneg_dim

/-- Exact Hausdorff dimension $\dim_{\mathrm{H}}(F) = d$ of a Hausdorff Ahlfors $d$-regular set. -/
theorem IsHausdorffAhlforsRegular.dimH_eq (h : IsHausdorffAhlforsRegular d F) :
    dimH F = ENNReal.ofReal d := let ⟨_, _, hw⟩ := h; hw.dimH_eq

/-- Finiteness $\dim_{\mathrm{H}}(F) \ne \infty$ for any Hausdorff Ahlfors $d$-regular set. -/
theorem IsHausdorffAhlforsRegular.dimH_ne_top (h : IsHausdorffAhlforsRegular d F) :
    dimH F ≠ ⊤ := by rw [h.dimH_eq]; exact ENNReal.ofReal_ne_top

/-- Real-valued Hausdorff dimension `(dimH F).toReal = d` of a Hausdorff Ahlfors $d$-regular set. -/
theorem IsHausdorffAhlforsRegular.toReal_dimH_eq (h : IsHausdorffAhlforsRegular d F) :
    (dimH F).toReal = d := by rw [h.dimH_eq, ENNReal.toReal_ofReal h.nonneg_dim]

end Projections

/-! ### Bridges to `MeasureTheory.IsAhlforsRegularUpTo` and Global Measure Bounds -/

section Bridges

variable {d C₁ C₂ : ℝ} {F : Set X}

/-- Lower open-ball Hausdorff measure bound extended to the boundary scale $r \le \mathrm{diam}(F)$
by approaching $r$ from below. -/
theorem IsHausdorffAhlforsRegularWith.le_hausdorffMeasure_inter_ball_of_le_diam
    (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) {x : X} (hx : x ∈ F) {r : ℝ} (hr : 0 < r)
    (hrdiam : r ≤ Metric.diam F) :
    ENNReal.ofReal (C₁ * r ^ d) ≤ μH[d] (F ∩ Metric.ball x r) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (C₁ * t ^ d)) r :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hr.ne')))
  have hev : ∀ᶠ t in 𝓝[<] r,
      ENNReal.ofReal (C₁ * t ^ d) ≤ μH[d] (F ∩ Metric.ball x r) := by
    filter_upwards [Ioo_mem_nhdsLT hr] with t ht
    exact (h.le_hausdorffMeasure_inter_ball hx ht.1 (ht.2.trans_le hrdiam)).trans
      (measure_mono (inter_subset_inter_right F (Metric.ball_subset_ball ht.2.le)))
  exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- Any Hausdorff Ahlfors $(d, C_1, C_2)$-regular set $F$ with $\mathrm{diam}(F) > 0$ satisfies
`MeasureTheory.IsAhlforsRegularUpTo` for $\mathcal{H}^d$ up to scale $\mathrm{diam}(F)$. -/
theorem IsHausdorffAhlforsRegularWith.toIsAhlforsRegularUpTo
    (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) (hdiam : 0 < Metric.diam F) :
    MeasureTheory.IsAhlforsRegularUpTo μH[d] d C₁ C₂ (ENNReal.ofReal (Metric.diam F)) F := by
  refine ⟨h.nonneg_dim, h.c₁_pos, h.c₂_pos, ENNReal.ofReal_pos.mpr hdiam, fun x hx r hr hrR ↦ ?_⟩
  have hrdiam : r < Metric.diam F := (ENNReal.ofReal_lt_ofReal_iff hdiam).mp hrR
  refine ⟨(h.le_hausdorffMeasure_inter_ball hx hr hrdiam).trans
    (measure_mono (inter_subset_inter_right F Metric.ball_subset_closedBall)), ?_⟩
  have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (C₂ * t ^ d)) r :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hr.ne')))
  have hev : ∀ᶠ t in 𝓝[>] r,
      μH[d] (F ∩ Metric.closedBall x r) ≤ ENNReal.ofReal (C₂ * t ^ d) := by
    filter_upwards [Ioo_mem_nhdsGT hrdiam] with t ht
    exact (measure_mono (inter_subset_inter_right F (Metric.closedBall_subset_ball ht.1))).trans
      (h.hausdorffMeasure_inter_ball_le hx (hr.trans ht.1) ht.2)
  exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- Finiteness $\mathcal{H}^d(F) < \infty$ for any Hausdorff Ahlfors $(d, C_1, C_2)$-regular
set $F$. -/
theorem IsHausdorffAhlforsRegularWith.hausdorffMeasure_lt_top
    (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) : μH[d] F < ⊤ := by
  rcases (Metric.diam_nonneg (s := F)).eq_or_lt with hdiam0 | hdiam_pos
  · have hsub : F.Subsingleton := fun x hx y hy ↦ by
      rw [← dist_le_zero, hdiam0]
      exact Metric.dist_le_diam_of_mem h.isCompact.isBounded hx hy
    exact (Measure.hausdorffMeasure_le_one_of_subsingleton hsub h.nonneg_dim).trans_lt
      ENNReal.one_lt_top
  · exact (h.toIsAhlforsRegularUpTo hdiam_pos).measure_lt_top_of_totallyBounded
      h.isCompact.totallyBounded

omit [MeasurableSpace X] [BorelSpace X] in
/-- Any compact set $F$ with $\mathrm{diam}(F) > 0$ can be covered by finitely many open balls of
radius $\mathrm{diam}(F) / 2$ centered at points of $F$. -/
theorem exists_half_diam_cover {F : Set X} (hF : IsCompact F) (hdiam : 0 < Metric.diam F) :
    ∃ (N : ℕ) (z : Fin N → X), (∀ i, z i ∈ F) ∧
      F ⊆ ⋃ i : Fin N, Metric.ball (z i) (Metric.diam F / 2) := by
  classical
  let D : ℝ := Metric.diam F
  obtain ⟨s, hs_fin, hs_cov⟩ :=
    Metric.totallyBounded_iff.mp hF.totallyBounded (D / 4) (by positivity)
  let s₀ : Finset X := hs_fin.toFinset.filter fun y ↦ (F ∩ Metric.ball y (D / 4)).Nonempty
  have hf_ex : ∀ y : s₀, ∃ w : X, w ∈ F ∩ Metric.ball y.1 (D / 4) := fun y ↦
    (Finset.mem_filter.mp y.2).2
  choose f hf_mem using hf_ex
  let e : Fin s₀.card ≃ s₀ := s₀.equivFin.symm
  refine ⟨s₀.card, fun i ↦ f (e i), fun i ↦ (hf_mem (e i)).1, fun x hx ↦ ?_⟩
  obtain ⟨y, hy_s, hxy⟩ := by simpa [mem_iUnion₂] using hs_cov hx
  have hy_s₀ : y ∈ s₀ := Finset.mem_filter.mpr ⟨hs_fin.mem_toFinset.mpr hy_s, ⟨x, hx, hxy⟩⟩
  refine mem_iUnion.mpr ⟨e.symm ⟨y, hy_s₀⟩, Metric.mem_ball.mpr ?_⟩
  dsimp only
  rw [Equiv.apply_symm_apply]
  have h1 : dist x y < D / 4 := Metric.mem_ball.mp hxy
  have h2 : dist y (f ⟨y, hy_s₀⟩) < D / 4 := Metric.mem_ball'.mp (hf_mem ⟨y, hy_s₀⟩).2
  linarith [dist_triangle x y (f ⟨y, hy_s₀⟩)]

/-- Any compact subset $F \subseteq \mathbb{R}^n$ with $\mathrm{diam}(F) > 0$ can be covered by at
most $5^n$ open balls of radius $\mathrm{diam}(F) / 2$ centered at points of $F$. -/
theorem exists_half_diam_cover_euclidean {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : IsCompact F) (hdiam : 0 < Metric.diam F) :
    ∃ (N : ℕ) (z : Fin N → EuclideanSpace ℝ (Fin n)), N ≤ 5 ^ n ∧ (∀ i, z i ∈ F) ∧
      F ⊆ ⋃ i : Fin N, Metric.ball (z i) (Metric.diam F / 2) := by
  classical
  let D : ℝ := Metric.diam F
  have hD_pos : 0 < D := hdiam
  let isSep (A : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
    (∀ a ∈ A, a ∈ F) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → D / 2 ≤ dist a b
  have hcard_le : ∀ A : Finset (EuclideanSpace ℝ (Fin n)), isSep A → A.card ≤ 5 ^ n := by
    intro A ⟨hAF, hAsep⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact Nat.zero_le _
    have hdisj : (A : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
        (fun a ↦ Metric.ball a (D / 4)) := by
      intro a ha b hb hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hya hyb
      have hdist := hAsep a ha b hb hne
      have h1 : dist a y < D / 4 := Metric.mem_ball'.mp hya
      have h2 : dist y b < D / 4 := Metric.mem_ball.mp hyb
      linarith [dist_triangle a y b]
    have hsub : ⋃ a ∈ A, Metric.ball a (D / 4) ⊆ Metric.ball z₀ (5 * D / 4) := by
      rintro y hy
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp hy
      rw [Metric.mem_ball] at hya ⊢
      have haz : dist a z₀ ≤ D := Metric.dist_le_diam_of_mem hF.isBounded (hAF a ha) (hAF z₀ hz₀)
      linarith [dist_triangle y a z₀]
    have hvol_le :
        ∑ a ∈ A, volume (Metric.ball a (D / 4)) ≤ volume (Metric.ball z₀ (5 * D / 4)) := by
      rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
      exact measure_mono hsub
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
      rw [finrank_euclideanSpace_fin]
    have hD4 : 0 < D / 4 := by positivity
    have h5D4 : 0 < 5 * D / 4 := by positivity
    have hball_eq (a : EuclideanSpace ℝ (Fin n)) :
        volume (Metric.ball a (D / 4)) =
          ENNReal.ofReal ((D / 4) ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume a hD4, hfinrank]
    have hbig_eq :
        volume (Metric.ball z₀ (5 * D / 4)) =
          ENNReal.ofReal ((5 * D / 4) ^ n) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume z₀ h5D4, hfinrank]
    simp_rw [hball_eq] at hvol_le
    rw [Finset.sum_const, nsmul_eq_mul, hbig_eq, ← mul_assoc] at hvol_le
    have hv0_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hv0_ne_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
      MeasureTheory.measure_ball_lt_top.ne
    have hmul_le : (A.card : ℝ≥0∞) * ENNReal.ofReal ((D / 4) ^ n) ≤
        ENNReal.ofReal ((5 * D / 4) ^ n) :=
      (ENNReal.mul_le_mul_iff_left hv0_pos.ne' hv0_ne_top).mp hvol_le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmul_le
    have h5eq : (5 * D / 4) ^ n = (5 : ℝ) ^ n * (D / 4) ^ n := by
      rw [show 5 * D / 4 = 5 * (D / 4) by ring, mul_pow]
    rw [h5eq] at hmul_le
    have hreal : (A.card : ℝ) ≤ (5 : ℝ) ^ n :=
      le_of_mul_le_mul_right hmul_le (by positivity)
    exact_mod_cast hreal
  let cards : Finset ℕ := (Finset.range (5 ^ n + 1)).filter fun k ↦
    ∃ A : Finset (EuclideanSpace ℝ (Fin n)), isSep A ∧ A.card = k
  have hcards_ne : cards.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ∅, ⟨fun _ h ↦ False.elim (by simp at h),
      fun _ h ↦ False.elim (by simp at h)⟩, rfl⟩⟩
  let N := cards.max' hcards_ne
  have hN_mem : N ∈ cards := Finset.max'_mem cards hcards_ne
  have hN_le : N ≤ 5 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hN_mem).1)
  obtain ⟨A, hAsep, hAcard⟩ := (Finset.mem_filter.mp hN_mem).2
  let e : Fin N ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])).symm
  refine ⟨N, fun i ↦ (e i).1, hN_le, fun i ↦ hAsep.1 (e i).1 (e i).2, fun x hx ↦ ?_⟩
  by_contra hnot
  have hx_notA : x ∉ A := fun hxA ↦ hnot (mem_iUnion.mpr ⟨e.symm ⟨x, hxA⟩, by
    dsimp only; rw [Equiv.apply_symm_apply]; exact Metric.mem_ball_self (by positivity)⟩)
  have hfar : ∀ a ∈ A, D / 2 ≤ dist x a := by
    intro a ha
    by_contra hlt
    push Not at hlt
    exact hnot (mem_iUnion.mpr ⟨e.symm ⟨a, ha⟩, by
      dsimp only; rw [Equiv.apply_symm_apply]; exact Metric.mem_ball.mpr hlt⟩)
  have hA'_sep : isSep (insert x A) := by
    refine ⟨fun a ha ↦ (Finset.mem_insert.mp ha).elim (· ▸ hx) (hAsep.1 a), fun a ha b hb hne ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haA <;> rcases Finset.mem_insert.mp hb with rfl | hbA
    · exact absurd rfl hne
    · exact hfar b hbA
    · rw [dist_comm]; exact hfar a haA
    · exact hAsep.2 a haA b hbA hne
  have hA'_card : (insert x A).card = N + 1 := by
    rw [Finset.card_insert_of_notMem hx_notA, hAcard]
  have hN1_le : N + 1 ≤ 5 ^ n := hA'_card ▸ hcard_le (insert x A) hA'_sep
  have hN1_mem : N + 1 ∈ cards := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hN1_le), insert x A, hA'_sep, hA'_card⟩
  exact Nat.not_succ_le_self N (Finset.le_max' cards (N + 1) hN1_mem)

/-- Unconditional open-ball upper bound valid for **all** radii $R > 0$ (both $R < \mathrm{diam}(F)$
and $R \ge \mathrm{diam}(F)$) whenever $\mathrm{diam}(F) > 0$ and $F$ is covered by
$N_{\mathrm{cov}}$ balls of radius $\mathrm{diam}(F) / 2$ centered in $F$. -/
theorem IsHausdorffAhlforsRegularWith.hausdorffMeasure_inter_ball_le_of_cover
    (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) (hdiam : 0 < Metric.diam F)
    {Ncov : ℕ} {z : Fin Ncov → X} (hzF : ∀ i, z i ∈ F)
    (hcov : F ⊆ ⋃ i : Fin Ncov, Metric.ball (z i) (Metric.diam F / 2))
    {y₀ : X} (hy₀ : y₀ ∈ F) {R : ℝ} (hR : 0 < R) :
    μH[d] (F ∩ Metric.ball y₀ R) ≤
      ENNReal.ofReal (max C₂ ((Ncov : ℝ) * C₂) * R ^ d) := by
  have hC₂ := h.c₂_pos
  have hR_nn : 0 ≤ R ^ d := Real.rpow_nonneg hR.le d
  rcases lt_or_ge R (Metric.diam F) with hlt | hge
  · exact (h.hausdorffMeasure_inter_ball_le hy₀ hR hlt).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hR_nn))
  · have hD_half_le : Metric.diam F / 2 ≤ R := (half_le_self Metric.diam_nonneg).trans hge
    have hD_pow : (Metric.diam F / 2) ^ d ≤ R ^ d :=
      Real.rpow_le_rpow (by positivity) hD_half_le h.nonneg_dim
    have hF_sub : F ⊆ ⋃ i : Fin Ncov, (F ∩ Metric.ball (z i) (Metric.diam F / 2)) := fun x hx ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
      exact mem_iUnion.mpr ⟨i, hx, hi⟩
    have hF_le : μH[d] F ≤ ENNReal.ofReal ((Ncov : ℝ) * C₂ * (Metric.diam F / 2) ^ d) := by
      calc μH[d] F
          ≤ μH[d] (⋃ i : Fin Ncov, (F ∩ Metric.ball (z i) (Metric.diam F / 2))) :=
            measure_mono hF_sub
        _ ≤ ∑ i : Fin Ncov, μH[d] (F ∩ Metric.ball (z i) (Metric.diam F / 2)) :=
            measure_iUnion_fintype_le μH[d] _
        _ ≤ ∑ _i : Fin Ncov, ENNReal.ofReal (C₂ * (Metric.diam F / 2) ^ d) :=
            Finset.sum_le_sum fun i _ ↦
              h.hausdorffMeasure_inter_ball_le (hzF i) (by positivity) (half_lt_self hdiam)
        _ = (Ncov : ℝ≥0∞) * ENNReal.ofReal (C₂ * (Metric.diam F / 2) ^ d) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal ((Ncov : ℝ) * C₂ * (Metric.diam F / 2) ^ d) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg Ncov), mul_assoc]
    refine (measure_mono inter_subset_left).trans (hF_le.trans (ENNReal.ofReal_le_ofReal ?_))
    calc (Ncov : ℝ) * C₂ * (Metric.diam F / 2) ^ d
        ≤ (Ncov : ℝ) * C₂ * R ^ d := by gcongr
      _ ≤ max C₂ ((Ncov : ℝ) * C₂) * R ^ d :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hR_nn

/-- Global Euclidean open-ball Hausdorff measure upper bound valid for **all** radii $R > 0$ on
any Hausdorff Ahlfors $(d, C_1, C_2)$-regular set $F \subseteq \mathbb{R}^n$ with
$\mathrm{diam}(F) > 0$, with dimensional prefactor $5^n C_2$. -/
theorem IsHausdorffAhlforsRegularWith.hausdorffMeasure_inter_ball_le_euclidean
    {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) (hdiam : 0 < Metric.diam F)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ F) {R : ℝ} (hR : 0 < R) :
    μH[d] (F ∩ Metric.ball y₀ R) ≤ ENNReal.ofReal ((5 : ℝ) ^ n * C₂ * R ^ d) := by
  obtain ⟨N, z, hN_le, hzF, hcov⟩ := exists_half_diam_cover_euclidean h.isCompact hdiam
  refine (h.hausdorffMeasure_inter_ball_le_of_cover hdiam hzF hcov hy₀ hR).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR.le d)))
  have h5_ge : (1 : ℝ) ≤ (5 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hN_real : (N : ℝ) ≤ (5 : ℝ) ^ n := by exact_mod_cast hN_le
  exact max_le (le_mul_of_one_le_left h.c₂_pos.le h5_ge)
    (mul_le_mul_of_nonneg_right hN_real h.c₂_pos.le)

/-- Any compact nonempty set $F$ carrying a Borel measure $\mu$ satisfying
`MeasureTheory.IsAhlforsRegularUpTo μ d c₁ c₂ R₀ F` for some $R_0 > 0$ is Hausdorff Ahlfors
$(d, C_1, C_2)$-regular for explicit positive constants $C_1, C_2$. -/
theorem isHausdorffAhlforsRegularWith_of_isAhlforsRegularUpTo {μ : Measure X}
    {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {F : Set X} (hF : IsCompact F) (hFne : F.Nonempty)
    (hμ : MeasureTheory.IsAhlforsRegularUpTo μ d c₁ c₂ R₀ F) :
    IsHausdorffAhlforsRegularWith d
      (c₁ / c₂ * (min (1 / 2) (((min R₀ 1).toReal / 2) / max (Metric.diam F) 1)) ^ d)
      (max (10 ^ d * c₂ / c₁) (4 ^ d / c₁ * (μ F).toReal / ((min R₀ 1).toReal / 2) ^ d)) F := by
  let r₀ : ℝ := (min R₀ 1).toReal / 2
  let D : ℝ := max (Metric.diam F) 1
  let κ : ℝ := min (1 / 2) (r₀ / D)
  let C₁ : ℝ := c₁ / c₂ * κ ^ d
  let C₂ : ℝ := max (10 ^ d * c₂ / c₁) (4 ^ d / c₁ * (μ F).toReal / r₀ ^ d)
  have hmin_ne : min R₀ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hmin_pos : 0 < min R₀ 1 := lt_min hμ.R₀_pos zero_lt_one
  have hmin_real_pos : 0 < (min R₀ 1).toReal := ENNReal.toReal_pos hmin_pos.ne' hmin_ne
  have hr₀_pos : 0 < r₀ := half_pos hmin_real_pos
  have hr₀_lt : ENNReal.ofReal r₀ < R₀ :=
    ((ENNReal.ofReal_lt_ofReal_iff hmin_real_pos).mpr (half_lt_self hmin_real_pos)).trans_le
      ((ENNReal.ofReal_toReal hmin_ne).le.trans (min_le_left _ _))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (div_pos hr₀_pos hD_pos)
  have hC₁_pos : 0 < C₁ := mul_pos (div_pos hμ.c₁_pos hμ.c₂_pos) (Real.rpow_pos_of_pos hκ_pos d)
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le
    (div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) d) hμ.c₂_pos) hμ.c₁_pos)
    (le_max_left _ _)
  have hμF_lt : μ F < ⊤ := hμ.measure_lt_top_of_totallyBounded hF.totallyBounded
  refine ⟨hF, hμ.nonneg_dim, hμ.dimH_eq hFne hμF_lt.ne, hC₁_pos, hC₂_pos, fun x hx r hr hrdiam ↦ ?_⟩
  have hr_lt_D : r < D := hrdiam.trans_le (le_max_left _ _)
  have hκr_pos : 0 < κ * r := mul_pos hκ_pos hr
  have hκr_lt_r : κ * r < r := by
    calc κ * r ≤ (1 / 2) * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
      _ < r := by linarith
  have hκr_le_r₀ : κ * r ≤ r₀ := by
    calc κ * r ≤ (r₀ / D) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
      _ ≤ (r₀ / D) * D := mul_le_mul_of_nonneg_left hr_lt_D.le (div_nonneg hr₀_pos.le hD_pos.le)
      _ = r₀ := div_mul_cancel₀ r₀ hD_pos.ne'
  have hκr_R₀ : ENNReal.ofReal (κ * r) < R₀ := (ENNReal.ofReal_le_ofReal hκr_le_r₀).trans_lt hr₀_lt
  refine ⟨?_, ?_⟩
  · have hlow_μ : ENNReal.ofReal (c₁ * (κ * r) ^ d) ≤ μ (F ∩ Metric.ball x r) :=
      (hμ.le_measure_inter_closedBall hx hκr_pos hκr_R₀).trans
        (measure_mono (inter_subset_inter_right F (Metric.closedBall_subset_ball hκr_lt_r)))
    have hmeas_le := hlow_μ.trans (hμ.measure_le_hausdorffMeasure inter_subset_left)
    have hc₂_pos_enn : (0 : ℝ≥0∞) < ENNReal.ofReal c₂ := ENNReal.ofReal_pos.mpr hμ.c₂_pos
    have h_alg : C₁ * r ^ d = c₁ * (κ * r) ^ d / c₂ := by
      dsimp [C₁]; rw [Real.mul_rpow hκ_pos.le hr.le]; ring
    rw [h_alg, ENNReal.ofReal_div_of_pos hμ.c₂_pos]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hc₂_pos_enn.ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa only [mul_comm] using hmeas_le)
  · by_cases hrR : ENNReal.ofReal r < R₀
    · have h1 := hμ.hausdorffMeasure_le_measure_inter_of_isOpen
        (A := F ∩ Metric.ball x r) (U := Metric.ball x r)
        inter_subset_left Metric.isOpen_ball inter_subset_right
      have h2 : μ (F ∩ Metric.ball x r) ≤ ENNReal.ofReal (c₂ * r ^ d) :=
        (measure_mono (inter_subset_inter_right F Metric.ball_subset_closedBall)).trans
          (hμ.measure_inter_closedBall_le hx hr hrR)
      have hK10_nn : 0 ≤ 10 ^ d / c₁ :=
        div_nonneg (Real.rpow_nonneg (by norm_num) d) hμ.c₁_pos.le
      refine (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)).trans ?_
      rw [← ENNReal.ofReal_mul hK10_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_alg : 10 ^ d / c₁ * (c₂ * r ^ d) = (10 ^ d * c₂ / c₁) * r ^ d := by ring
      rw [h_alg]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le d)
    · push Not at hrR
      have hr₀_lt_r : r₀ < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp (hr₀_lt.trans_le hrR)
      have hr₀d_le : r₀ ^ d ≤ r ^ d :=
        Real.rpow_le_rpow hr₀_pos.le hr₀_lt_r.le hμ.nonneg_dim
      have hK4_nn : 0 ≤ 4 ^ d / c₁ :=
        div_nonneg (Real.rpow_nonneg (by norm_num) d) hμ.c₁_pos.le
      have h1 : μH[d] (F ∩ Metric.ball x r) ≤ ENNReal.ofReal (4 ^ d / c₁ * (μ F).toReal) := by
        calc μH[d] (F ∩ Metric.ball x r)
            ≤ ENNReal.ofReal (4 ^ d / c₁) * μ F :=
              (measure_mono inter_subset_left).trans (hμ.hausdorffMeasure_le_measure Subset.rfl)
          _ = ENNReal.ofReal (4 ^ d / c₁ * (μ F).toReal) := by
              rw [ENNReal.ofReal_mul hK4_nn, ENNReal.ofReal_toReal hμF_lt.ne]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hr₀d_pos : 0 < r₀ ^ d := Real.rpow_pos_of_pos hr₀_pos d
      have hscale : 4 ^ d / c₁ * (μ F).toReal ≤
          (4 ^ d / c₁ * (μ F).toReal / r₀ ^ d) * r ^ d := by
        have h_nonneg : 0 ≤ 4 ^ d / c₁ * (μ F).toReal / r₀ ^ d :=
          div_nonneg (mul_nonneg hK4_nn ENNReal.toReal_nonneg) hr₀d_pos.le
        calc 4 ^ d / c₁ * (μ F).toReal
            = (4 ^ d / c₁ * (μ F).toReal / r₀ ^ d) * r₀ ^ d := by field_simp [hr₀d_pos.ne']
          _ ≤ (4 ^ d / c₁ * (μ F).toReal / r₀ ^ d) * r ^ d :=
              mul_le_mul_of_nonneg_left hr₀d_le h_nonneg
      exact hscale.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hr.le d))

/-- Any compact nonempty set $F$ carrying a Borel measure $\mu$ satisfying
`MeasureTheory.IsAhlforsRegularUpTo μ d c₁ c₂ R₀ F` for some $R_0 > 0$ is Hausdorff Ahlfors
$d$-regular. -/
theorem isHausdorffAhlforsRegular_of_isAhlforsRegularUpTo {μ : Measure X}
    {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {F : Set X} (hF : IsCompact F) (hFne : F.Nonempty)
    (hμ : MeasureTheory.IsAhlforsRegularUpTo μ d c₁ c₂ R₀ F) :
    IsHausdorffAhlforsRegular d F :=
  ⟨_, _, isHausdorffAhlforsRegularWith_of_isAhlforsRegularUpTo hF hFne hμ⟩

end Bridges

/-! ### Zero-Dimensional, Empty, and Singleton Witnesses -/

section Witnesses

/-- Every finite set $F \subseteq X$ is Hausdorff Ahlfors $(0, 1, \max(|F|, 1))$-regular. -/
theorem isHausdorffAhlforsRegularWith_zero_of_finite {F : Set X} (hF : F.Finite) :
    IsHausdorffAhlforsRegularWith 0 1 (max (F.ncard : ℝ) 1) F := by
  have hC₂_pos : 0 < max (F.ncard : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨hF.isCompact, le_rfl, by rw [hF.dimH_zero, ENNReal.ofReal_zero], zero_lt_one, hC₂_pos,
    fun x hx r hr _ ↦ ?_⟩
  rw [Real.rpow_zero, one_mul, mul_one, ENNReal.ofReal_one, TauCeti.hausdorffMeasure_zero_eq_count]
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ≥0∞) = Measure.count ({x} : Set X) := (Measure.count_singleton x).symm
      _ ≤ Measure.count (F ∩ Metric.ball x r) :=
          Measure.count.mono (singleton_subset_iff.mpr ⟨hx, Metric.mem_ball_self hr⟩)
  · calc Measure.count (F ∩ Metric.ball x r) ≤ Measure.count F :=
          Measure.count.mono inter_subset_left
      _ = (hF.toFinset.card : ℝ≥0∞) := Measure.count_apply_finite F hF
      _ = ENNReal.ofReal (F.ncard : ℝ) := by
          rw [Set.ncard_eq_toFinset_card F hF, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (max (F.ncard : ℝ) 1) := ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- Every finite set $F \subseteq X$ is Hausdorff Ahlfors $0$-regular. -/
theorem isHausdorffAhlforsRegular_zero_of_finite {F : Set X} (hF : F.Finite) :
    IsHausdorffAhlforsRegular 0 F := ⟨_, _, isHausdorffAhlforsRegularWith_zero_of_finite hF⟩

/-- The empty set is Hausdorff Ahlfors $(0, C_1, C_2)$-regular for any $C_1, C_2 > 0$. -/
theorem isHausdorffAhlforsRegularWith_empty {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    IsHausdorffAhlforsRegularWith 0 C₁ C₂ (∅ : Set X) :=
  ⟨isCompact_empty, le_rfl, by simp, hC₁, hC₂, fun _ hx ↦ False.elim hx⟩

/-- The empty set is Hausdorff Ahlfors $0$-regular. -/
theorem isHausdorffAhlforsRegular_empty : IsHausdorffAhlforsRegular 0 (∅ : Set X) :=
  ⟨1, 1, isHausdorffAhlforsRegularWith_empty zero_lt_one zero_lt_one⟩

/-- Any singleton $\{x_0\} \subseteq X$ is Hausdorff Ahlfors $(0, C_1, C_2)$-regular for any
$C_1, C_2 > 0$. -/
theorem isHausdorffAhlforsRegularWith_singleton (x₀ : X) {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) : IsHausdorffAhlforsRegularWith 0 C₁ C₂ ({x₀} : Set X) :=
  ⟨isCompact_singleton, le_rfl, by simp, hC₁, hC₂, fun _ _ r hr hrdiam ↦ by
    rw [Metric.diam_singleton] at hrdiam
    exact absurd (hr.trans hrdiam) (lt_irrefl 0)⟩

/-- Any singleton $\{x_0\} \subseteq X$ is Hausdorff Ahlfors $0$-regular. -/
theorem isHausdorffAhlforsRegular_singleton (x₀ : X) :
    IsHausdorffAhlforsRegular 0 ({x₀} : Set X) :=
  ⟨1, 1, isHausdorffAhlforsRegularWith_singleton x₀ zero_lt_one zero_lt_one⟩

/-- For $d > 0$, no singleton $\{x_0\} \subseteq X$ is Hausdorff Ahlfors $d$-regular. -/
theorem not_isHausdorffAhlforsRegular_singleton_of_pos {d : ℝ} (hd : 0 < d) (x₀ : X) :
    ¬ IsHausdorffAhlforsRegular d ({x₀} : Set X) := by
  intro h
  have hdim := h.dimH_eq
  rw [dimH_singleton] at hdim
  exact (ENNReal.ofReal_pos.mpr hd).ne' hdim.symm

end Witnesses

end AhlforsRegular

end Papers.arxiv_2501_00892
