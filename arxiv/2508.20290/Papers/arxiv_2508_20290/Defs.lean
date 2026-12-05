module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengcheng Xie, Zihao Zhou, Zijian Zhou,
   "Objective Value Change and Shape-Based Accelerated Optimization for the Neural Network
   Approximation", arXiv:2508.20290 (v1), https://arxiv.org/abs/2508.20290v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Pi
public import Mathlib.Probability.Density
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Tactic.Ring

/-!
# Value Change, Integral Value Change, and VC Density Definitions

This module establishes the foundational definitions of local Value Change (`valueChange` /
`VC_L`, both isotropic and anisotropic), Integral Value Change (`integralVC`), the IVC distance
(`ivcDist`), and the VC probability density and density ratio (`HasVCDensity`, `vcDensityRatio`)
from Sections 3.1 and 5.2 of Xie–Zhou–Zhou (`arXiv:2508.20290v1`), together with their core
unfolding, nonnegativity, monotonicity, and scaling API.

## Main declarations

- `Papers.arxiv_2508_20290.closedBox`: axis-aligned closed box `∏ i, [a i, b i]` in
  `Fin n → ℝ`.
- `Papers.arxiv_2508_20290.localBox`: anisotropic centered closed box
  `∏ i, [x i - L i / 2, x i + L i / 2]` in `Fin n → ℝ`.
- `Papers.arxiv_2508_20290.anisoValueChange`: anisotropic value change
  `VC_{\bm{L}}(f, x) = diam (f '' (closedBox a b ∩ localBox x L))`.
- `Papers.arxiv_2508_20290.valueChange`: isotropic value change `VC_L(f, x)` using uniform scale
  `L` across coordinates.
- `Papers.arxiv_2508_20290.integralVC`: integral value change
  `IVC(f, x) = (L_max - L_min)⁻¹ * ∫ L in L_min..L_max, valueChange a b L f x`.
- `Papers.arxiv_2508_20290.ivcDist`: IVC distance
  `Dist_IVC(f₁, f₂) = ∫ x in closedBox a b, integralVC a b L_min L_max (f₁ - f₂) x`.
- `Papers.arxiv_2508_20290.HasVCDensity`, `Papers.arxiv_2508_20290.vcDensityRatio`:
  VC probability density and pointwise VC density ratio.

## Source correspondence

- `ex_article.tex:209-216`: `closedBox`, `valueChange`.
- `ex_article.tex:259-264` (anisotropic remark): `localBox`, `anisoValueChange`.
- `ex_article.tex:295-300`: `HasVCDensity`.
- `ex_article.tex:318-323` (VC density ratio): `vcDensityRatio`.
- `ex_article.tex:704-709`: `integralVC`.
- `ex_article.tex:713-716`: `ivcDist`.

## Formalization Notes

None in the definitions (see `README.md#formalization-notes` for statement discrepancies
in downstream propositions and theorems).
-/

public section

namespace Papers.arxiv_2508_20290

open MeasureTheory Metric Set

section Boxes

variable {n : ℕ}

/-- Axis-aligned closed coordinate box `∏_{i=1}^n [a_i, b_i] ⊂ ℝ^n`. -/
def closedBox (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

/-- Definitional unfolding of `closedBox`. -/
lemma closedBox_def (a b : Fin n → ℝ) :
    closedBox a b = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by rfl

/-- `closedBox a b` coincides with the product order interval `Set.Icc a b`. -/
lemma closedBox_eq_Icc (a b : Fin n → ℝ) : closedBox a b = Set.Icc a b := by
  rw [closedBox_def, Set.pi_univ_Icc]

/-- Coordinatewise membership characterization of `closedBox a b`. -/
@[simp, grind =]
lemma mem_closedBox {a b x : Fin n → ℝ} :
    x ∈ closedBox a b ↔ ∀ i : Fin n, x i ∈ Set.Icc (a i) (b i) := by
  rw [closedBox_def]
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]

/-- Every coordinate box `closedBox a b` is compact. -/
lemma isCompact_closedBox (a b : Fin n → ℝ) : IsCompact (closedBox a b) := by
  rw [closedBox_eq_Icc]
  exact isCompact_Icc

/-- Every coordinate box `closedBox a b` is closed. -/
lemma isClosed_closedBox (a b : Fin n → ℝ) : IsClosed (closedBox a b) :=
  (isCompact_closedBox a b).isClosed

/-- Every coordinate box `closedBox a b` is Borel measurable. -/
lemma measurableSet_closedBox (a b : Fin n → ℝ) : MeasurableSet (closedBox a b) :=
  (isClosed_closedBox a b).measurableSet

/-- A coordinate box `closedBox a b` is nonempty whenever `a i ≤ b i` for all `i`. -/
lemma nonempty_closedBox {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) :
    (closedBox a b).Nonempty :=
  ⟨a, mem_closedBox.mpr fun i ↦ ⟨le_rfl, hab i⟩⟩

/-- Centered anisotropic closed box `∏_{i=1}^n [x_i - L_i / 2, x_i + L_i / 2] ⊂ ℝ^n`. -/
noncomputable def localBox (x L : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (x i - L i / 2) (x i + L i / 2)

/-- Definitional unfolding of `localBox`. -/
lemma localBox_def (x L : Fin n → ℝ) :
    localBox x L = Set.pi Set.univ fun i ↦ Set.Icc (x i - L i / 2) (x i + L i / 2) := by rfl

/-- Coordinatewise membership characterization of `localBox x L`. -/
@[simp, grind =]
lemma mem_localBox {x L y : Fin n → ℝ} :
    y ∈ localBox x L ↔ ∀ i : Fin n, y i ∈ Set.Icc (x i - L i / 2) (x i + L i / 2) := by
  rw [localBox_def]
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]

/-- Every centered box `localBox x L` is compact. -/
lemma isCompact_localBox (x L : Fin n → ℝ) : IsCompact (localBox x L) := by
  rw [localBox_def, Set.pi_univ_Icc]
  exact isCompact_Icc

/-- Monotonicity of `localBox x L` with respect to coordinatewise larger scale vectors `L`. -/
lemma localBox_mono {x L₁ L₂ : Fin n → ℝ} (hL : ∀ i, L₁ i ≤ L₂ i) :
    localBox x L₁ ⊆ localBox x L₂ := by
  intro y hy
  rw [mem_localBox] at hy ⊢
  intro i
  exact ⟨by linarith [(hy i).1, hL i], by linarith [(hy i).2, hL i]⟩

/-- For uniform non-negative scale `L`, `localBox x (fun _ ↦ L)` coincides with the sup-norm
closed ball `Metric.closedBall x (L / 2)`. -/
lemma localBox_const_eq_closedBall (x : Fin n → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    localBox x (fun _ ↦ L) = Metric.closedBall x (L / 2) := by
  ext y
  rw [mem_localBox, Metric.mem_closedBall, dist_pi_le_iff (div_nonneg hL zero_le_two)]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
  · have hi := h i
    rw [Real.dist_eq, abs_le] at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- The center `x` belongs to `localBox x L` whenever every coordinate scale `L i ≥ 0`. -/
lemma self_mem_localBox {x L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) : x ∈ localBox x L :=
  mem_localBox.mpr fun i ↦ ⟨by linarith [hL i], by linarith [hL i]⟩

/-- At zero scale vector `0`, `localBox x 0` reduces to the singleton `{x}`. -/
lemma localBox_zero (x : Fin n → ℝ) : localBox x (0 : Fin n → ℝ) = {x} := by
  ext y
  rw [mem_localBox, Set.mem_singleton_iff, funext_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    simp only [Pi.zero_apply, zero_div, sub_zero, add_zero, Set.mem_Icc] at hi
    exact le_antisymm hi.2 hi.1
  · simp [h i]

end Boxes

section ValueChange

variable {n : ℕ}

/-- Anisotropic local Value Change of `f : (Fin n → ℝ) → ℝ` at `x` with scale vector `L` on
`closedBox a b`: `VC_{\bm{L}}(f, x) = diam (f '' (closedBox a b ∩ localBox x L))`, equal to
`sup_{y₁, y₂ ∈ closedBox a b ∩ localBox x L} |f y₁ - f y₂|` whenever `f` is bounded on the slice. -/
noncomputable def anisoValueChange (a b L : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Metric.diam (f '' (closedBox a b ∩ localBox x L))

/-- Definitional unfolding of `anisoValueChange`. -/
lemma anisoValueChange_def (a b L : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    anisoValueChange a b L f x = Metric.diam (f '' (closedBox a b ∩ localBox x L)) := by rfl

/-- Isotropic local Value Change of `f : (Fin n → ℝ) → ℝ` at `x` with uniform scale `L` on
`closedBox a b`. -/
noncomputable def valueChange (a b : Fin n → ℝ) (L : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  anisoValueChange a b (fun _ ↦ L) f x

/-- Definitional unfolding of `valueChange` in terms of `anisoValueChange`. -/
lemma valueChange_def (a b : Fin n → ℝ) (L : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    valueChange a b L f x = anisoValueChange a b (fun _ ↦ L) f x := by rfl

/-- Expression of `valueChange` as the metric diameter of the image of the sliced box. -/
lemma valueChange_eq_diam (a b : Fin n → ℝ) (L : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    valueChange a b L f x = Metric.diam (f '' (closedBox a b ∩ localBox x fun _ ↦ L)) := by rfl

/-- `anisoValueChange` is always nonnegative. -/
lemma anisoValueChange_nonneg (a b L : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ anisoValueChange a b L f x := by
  rw [anisoValueChange_def]
  exact Metric.diam_nonneg

/-- `valueChange` is always nonnegative. -/
lemma valueChange_nonneg (a b : Fin n → ℝ) (L : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ valueChange a b L f x := by
  rw [valueChange_def]
  exact anisoValueChange_nonneg a b (fun _ ↦ L) f x

/-- Anisotropic Value Change vanishes at zero scale `0`. -/
@[simp, grind =]
lemma anisoValueChange_zero_scale (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    anisoValueChange a b 0 f x = 0 := by
  rw [anisoValueChange_def, localBox_zero]
  refine Metric.diam_subsingleton ?_
  intro u hu v hv
  rcases hu with ⟨y₁, ⟨_, hy₁⟩, rfl⟩
  rcases hv with ⟨y₂, ⟨_, hy₂⟩, rfl⟩
  rw [Set.mem_singleton_iff.mp hy₁, Set.mem_singleton_iff.mp hy₂]

/-- Isotropic Value Change vanishes at `L = 0`. -/
@[simp, grind =]
lemma valueChange_zero (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    valueChange a b 0 f x = 0 := by
  rw [valueChange_def]
  exact anisoValueChange_zero_scale a b f x

/-- Anisotropic Value Change of any constant function is zero. -/
@[simp]
lemma anisoValueChange_const (a b L : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    anisoValueChange a b L (fun _ ↦ c) x = 0 := by
  rw [anisoValueChange_def]
  exact Metric.diam_subsingleton fun _ ⟨_, _, h₁⟩ _ ⟨_, _, h₂⟩ ↦ h₁.symm.trans h₂

/-- Isotropic Value Change of any constant function is zero. -/
@[simp]
lemma valueChange_const (a b : Fin n → ℝ) (L c : ℝ) (x : Fin n → ℝ) :
    valueChange a b L (fun _ ↦ c) x = 0 :=
  anisoValueChange_const a b (fun _ ↦ L) c x

/-- Agreement of two functions on `closedBox a b` implies equality of `anisoValueChange`. -/
lemma anisoValueChange_congr_on {a b L : Fin n → ℝ} {f g : (Fin n → ℝ) → ℝ}
    (hfg : ∀ y ∈ closedBox a b, f y = g y) (x : Fin n → ℝ) :
    anisoValueChange a b L f x = anisoValueChange a b L g x := by
  rw [anisoValueChange_def, anisoValueChange_def]
  congr 1
  ext r
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by simp [hfg y hy.1]⟩

/-- Agreement of two functions on `closedBox a b` implies equality of `valueChange`. -/
lemma valueChange_congr_on {a b : Fin n → ℝ} {L : ℝ} {f g : (Fin n → ℝ) → ℝ}
    (hfg : ∀ y ∈ closedBox a b, f y = g y) (x : Fin n → ℝ) :
    valueChange a b L f x = valueChange a b L g x :=
  anisoValueChange_congr_on hfg x

/-- Every pairwise difference inside the local slice is bounded by `anisoValueChange` when `f` is
bounded on `closedBox a b`. -/
lemma abs_sub_le_anisoValueChange {a b L : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : Bornology.IsBounded (f '' closedBox a b)) {x y₁ y₂ : Fin n → ℝ}
    (hy₁ : y₁ ∈ closedBox a b ∩ localBox x L) (hy₂ : y₂ ∈ closedBox a b ∩ localBox x L) :
    |f y₁ - f y₂| ≤ anisoValueChange a b L f x := by
  have hbdd : Bornology.IsBounded (f '' (closedBox a b ∩ localBox x L)) :=
    hf.subset (Set.image_mono Set.inter_subset_left)
  rw [anisoValueChange_def]
  simpa only [Real.dist_eq] using
    Metric.dist_le_diam_of_mem hbdd ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩

/-- Every pairwise difference inside the isotropic local slice is bounded by `valueChange` when
`f` is bounded on `closedBox a b`. -/
lemma abs_sub_le_valueChange {a b : Fin n → ℝ} {L : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : Bornology.IsBounded (f '' closedBox a b)) {x y₁ y₂ : Fin n → ℝ}
    (hy₁ : y₁ ∈ closedBox a b ∩ localBox x (fun _ ↦ L))
    (hy₂ : y₂ ∈ closedBox a b ∩ localBox x (fun _ ↦ L)) :
    |f y₁ - f y₂| ≤ valueChange a b L f x :=
  abs_sub_le_anisoValueChange hf hy₁ hy₂

/-- Upper-bound characterization of `anisoValueChange` via uniform pairwise difference bounds. -/
lemma anisoValueChange_le_of_forall {a b L : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y₁ ∈ closedBox a b ∩ localBox x L, ∀ y₂ ∈ closedBox a b ∩ localBox x L,
      |f y₁ - f y₂| ≤ C) :
    anisoValueChange a b L f x ≤ C := by
  rw [anisoValueChange_def]
  refine Metric.diam_le_of_forall_dist_le hC ?_
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
  simpa only [Real.dist_eq] using h y₁ hy₁ y₂ hy₂

/-- Upper-bound characterization of `valueChange` via uniform pairwise difference bounds. -/
lemma valueChange_le_of_forall {a b : Fin n → ℝ} {L : ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y₁ ∈ closedBox a b ∩ localBox x (fun _ ↦ L),
      ∀ y₂ ∈ closedBox a b ∩ localBox x (fun _ ↦ L), |f y₁ - f y₂| ≤ C) :
    valueChange a b L f x ≤ C :=
  anisoValueChange_le_of_forall hC h

/-- Monotonicity of `anisoValueChange` in the scale vector `L` for bounded functions. -/
lemma anisoValueChange_mono {a b L₁ L₂ : Fin n → ℝ} (hL : ∀ i, L₁ i ≤ L₂ i)
    {f : (Fin n → ℝ) → ℝ} (hf : Bornology.IsBounded (f '' closedBox a b)) (x : Fin n → ℝ) :
    anisoValueChange a b L₁ f x ≤ anisoValueChange a b L₂ f x := by
  rw [anisoValueChange_def, anisoValueChange_def]
  have hsub : f '' (closedBox a b ∩ localBox x L₁) ⊆ f '' (closedBox a b ∩ localBox x L₂) :=
    Set.image_mono (Set.inter_subset_inter_right _ (localBox_mono hL))
  exact Metric.diam_mono hsub (hf.subset (Set.image_mono Set.inter_subset_left))

/-- Monotonicity of `valueChange` in the scalar scale `L` for bounded functions. -/
lemma valueChange_mono_scale {a b : Fin n → ℝ} {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂)
    {f : (Fin n → ℝ) → ℝ} (hf : Bornology.IsBounded (f '' closedBox a b)) (x : Fin n → ℝ) :
    valueChange a b L₁ f x ≤ valueChange a b L₂ f x :=
  anisoValueChange_mono (fun _ ↦ hL) hf x

/-- Negating a function preserves `anisoValueChange`. -/
lemma anisoValueChange_neg (a b L : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    anisoValueChange a b L (fun y ↦ -f y) x = anisoValueChange a b L f x := by
  rw [anisoValueChange_def, anisoValueChange_def]
  have hbdd_iff : Bornology.IsBounded ((fun y ↦ -f y) '' (closedBox a b ∩ localBox x L)) ↔
      Bornology.IsBounded (f '' (closedBox a b ∩ localBox x L)) := by
    simp only [Metric.isBounded_iff_subset_closedBall (0 : ℝ), Set.subset_def, Set.mem_image,
      Metric.mem_closedBall, Real.dist_eq, sub_zero]
    constructor <;> rintro ⟨r, hr⟩ <;> refine ⟨r, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      simpa only [abs_neg] using hr (-f y) ⟨y, hy, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      simpa only [abs_neg] using hr (f y) ⟨y, hy, rfl⟩
  by_cases hbdd : Bornology.IsBounded (f '' (closedBox a b ∩ localBox x L))
  · refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      rw [Real.dist_eq, show -f y₁ - -f y₂ = -(f y₁ - f y₂) by ring, abs_neg, ← Real.dist_eq]
      exact Metric.dist_le_diam_of_mem hbdd ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
    · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      rw [Real.dist_eq, ← abs_neg, show -(f y₁ - f y₂) = -f y₁ - -f y₂ by ring, ← Real.dist_eq]
      exact Metric.dist_le_diam_of_mem (hbdd_iff.mpr hbdd) ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
  · have hbdd' : ¬ Bornology.IsBounded ((fun y ↦ -f y) '' (closedBox a b ∩ localBox x L)) :=
      fun h ↦ hbdd (hbdd_iff.mp h)
    rw [Metric.diam_eq_zero_of_unbounded hbdd', Metric.diam_eq_zero_of_unbounded hbdd]

/-- Negating a function preserves `valueChange`. -/
lemma valueChange_neg (a b : Fin n → ℝ) (L : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    valueChange a b L (fun y ↦ -f y) x = valueChange a b L f x :=
  anisoValueChange_neg a b (fun _ ↦ L) f x

/-- Symmetry of `valueChange` applied to a difference `f₁ - f₂`. -/
lemma valueChange_sub_comm (a b : Fin n → ℝ) (L : ℝ) (f₁ f₂ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    valueChange a b L (fun y ↦ f₁ y - f₂ y) x = valueChange a b L (fun y ↦ f₂ y - f₁ y) x := by
  have heq : (fun y ↦ f₁ y - f₂ y) = fun y ↦ -(f₂ y - f₁ y) := by
    ext y
    ring
  rw [heq]
  exact valueChange_neg a b L (fun y ↦ f₂ y - f₁ y) x

/-- Subadditivity of `valueChange` with respect to pointwise addition of bounded functions. -/
lemma valueChange_add_le (a b : Fin n → ℝ) (L : ℝ) {f g : (Fin n → ℝ) → ℝ}
    (hf : Bornology.IsBounded (f '' closedBox a b))
    (hg : Bornology.IsBounded (g '' closedBox a b)) (x : Fin n → ℝ) :
    valueChange a b L (fun y ↦ f y + g y) x ≤ valueChange a b L f x + valueChange a b L g x := by
  refine valueChange_le_of_forall (add_nonneg (valueChange_nonneg _ _ _ _ _)
    (valueChange_nonneg _ _ _ _ _)) fun y₁ hy₁ y₂ hy₂ ↦ ?_
  calc
    |(f y₁ + g y₁) - (f y₂ + g y₂)| = |(f y₁ - f y₂) + (g y₁ - g y₂)| := by ring_nf
    _ ≤ |f y₁ - f y₂| + |g y₁ - g y₂| := abs_add_le _ _
    _ ≤ valueChange a b L f x + valueChange a b L g x :=
      add_le_add (abs_sub_le_valueChange hf hy₁ hy₂) (abs_sub_le_valueChange hg hy₁ hy₂)

end ValueChange

section IntegralVC

variable {n : ℕ}

/-- Integral Value Change (`IVC`) of `f : (Fin n → ℝ) → ℝ` on scale interval `[L_min, L_max]`:
`(L_max - L_min)⁻¹ * ∫ L in L_min..L_max, valueChange a b L f x`. -/
noncomputable def integralVC (a b : Fin n → ℝ) (L_min L_max : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (L_max - L_min)⁻¹ * ∫ L in L_min..L_max, valueChange a b L f x

/-- Definitional unfolding of `integralVC`. -/
lemma integralVC_def (a b : Fin n → ℝ) (L_min L_max : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    integralVC a b L_min L_max f x =
      (L_max - L_min)⁻¹ * ∫ L in L_min..L_max, valueChange a b L f x := by rfl

/-- `integralVC` is nonnegative whenever `L_min ≤ L_max`. -/
lemma integralVC_nonneg (a b : Fin n → ℝ) {L_min L_max : ℝ} (hL : L_min ≤ L_max)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ integralVC a b L_min L_max f x := by
  rw [integralVC_def]
  refine mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hL)) ?_
  exact intervalIntegral.integral_nonneg hL fun L _ ↦ valueChange_nonneg a b L f x

/-- `integralVC` of any constant function is zero. -/
@[simp]
lemma integralVC_const (a b : Fin n → ℝ) (L_min L_max c : ℝ) (x : Fin n → ℝ) :
    integralVC a b L_min L_max (fun _ ↦ c) x = 0 := by
  rw [integralVC_def]
  simp only [valueChange_const, intervalIntegral.integral_zero, mul_zero]

/-- Negating a function preserves `integralVC`. -/
lemma integralVC_neg (a b : Fin n → ℝ) (L_min L_max : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    integralVC a b L_min L_max (fun y ↦ -f y) x = integralVC a b L_min L_max f x := by
  rw [integralVC_def, integralVC_def]
  simp only [valueChange_neg]

/-- Agreement of two functions on `closedBox a b` implies equality of `integralVC`. -/
lemma integralVC_congr_on {a b : Fin n → ℝ} (L_min L_max : ℝ) {f g : (Fin n → ℝ) → ℝ}
    (hfg : ∀ y ∈ closedBox a b, f y = g y) (x : Fin n → ℝ) :
    integralVC a b L_min L_max f x = integralVC a b L_min L_max g x := by
  rw [integralVC_def, integralVC_def]
  congr 1
  exact intervalIntegral.integral_congr fun L _ ↦ valueChange_congr_on hfg x

/-- IVC distance between two functions `f₁, f₂ : (Fin n → ℝ) → ℝ` on box `closedBox a b` and
scale interval `[L_min, L_max]`:
`Dist_IVC(f₁, f₂) = ∫ x in closedBox a b, integralVC a b L_min L_max (f₁ - f₂) x`. -/
noncomputable def ivcDist (a b : Fin n → ℝ) (L_min L_max : ℝ)
    (f₁ f₂ : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x in closedBox a b, integralVC a b L_min L_max (fun y ↦ f₁ y - f₂ y) x

/-- Definitional unfolding of `ivcDist`. -/
lemma ivcDist_def (a b : Fin n → ℝ) (L_min L_max : ℝ) (f₁ f₂ : (Fin n → ℝ) → ℝ) :
    ivcDist a b L_min L_max f₁ f₂ =
      ∫ x in closedBox a b, integralVC a b L_min L_max (fun y ↦ f₁ y - f₂ y) x := by rfl

/-- `ivcDist` is nonnegative whenever `L_min ≤ L_max`. -/
lemma ivcDist_nonneg (a b : Fin n → ℝ) {L_min L_max : ℝ} (hL : L_min ≤ L_max)
    (f₁ f₂ : (Fin n → ℝ) → ℝ) :
    0 ≤ ivcDist a b L_min L_max f₁ f₂ := by
  rw [ivcDist_def]
  exact MeasureTheory.setIntegral_nonneg (measurableSet_closedBox a b) fun x _ ↦
    integralVC_nonneg a b hL _ x

/-- Self-distance under `ivcDist` vanishes. -/
@[simp, grind =]
lemma ivcDist_self (a b : Fin n → ℝ) (L_min L_max : ℝ) (f : (Fin n → ℝ) → ℝ) :
    ivcDist a b L_min L_max f f = 0 := by
  rw [ivcDist_def]
  have h0 : (fun y ↦ f y - f y) = fun _ ↦ (0 : ℝ) := by ext y; ring
  simp only [h0, integralVC_const, MeasureTheory.integral_zero]

/-- Symmetry of `ivcDist`. -/
lemma ivcDist_comm (a b : Fin n → ℝ) (L_min L_max : ℝ) (f₁ f₂ : (Fin n → ℝ) → ℝ) :
    ivcDist a b L_min L_max f₁ f₂ = ivcDist a b L_min L_max f₂ f₁ := by
  rw [ivcDist_def, ivcDist_def]
  congr 1 with x
  have hneg : (fun y ↦ f₁ y - f₂ y) = fun y ↦ -(f₂ y - f₁ y) := by ext y; ring
  rw [hneg, integralVC_neg]

end IntegralVC

section VCDensity

/-- VC probability density predicate: a real-valued random variable `vc` on a probability space
`(Ω, P)` has nonnegative Lebesgue-integrable VC density `F : ℝ → ℝ` supported on `[0, ∞)`
satisfying `P.map vc = volume.withDensity (fun t ↦ ENNReal.ofReal (F t))`. -/
def HasVCDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (vc : Ω → ℝ) (F : ℝ → ℝ) : Prop :=
  AEMeasurable vc P ∧
    Integrable F volume ∧
    (∀ t, 0 ≤ F t) ∧
    (∀ t < 0, F t = 0) ∧
    (P.map vc = volume.withDensity fun t ↦ ENNReal.ofReal (F t))

/-- Characterization of `HasVCDensity`. -/
lemma hasVCDensity_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (vc : Ω → ℝ) (F : ℝ → ℝ) :
    HasVCDensity P vc F ↔
      AEMeasurable vc P ∧ Integrable F volume ∧ (∀ t, 0 ≤ F t) ∧ (∀ t < 0, F t = 0) ∧
        (P.map vc = volume.withDensity fun t ↦ ENNReal.ofReal (F t)) :=
  Iff.rfl

/-- Any random variable satisfying `HasVCDensity` admits a Mathlib `MeasureTheory.HasPDF`. -/
lemma HasVCDensity.hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {vc : Ω → ℝ} {F : ℝ → ℝ} (hF : HasVCDensity P vc F) :
    HasPDF vc P volume :=
  hasPDF_of_map_eq_withDensity hF.1 (fun t ↦ ENNReal.ofReal (F t))
    (ENNReal.measurable_ofReal.comp_aemeasurable hF.2.1.aemeasurable) hF.2.2.2.2

/-- Exact interval probability formula `\Pr[a ≤ vc ≤ b] = ∫_a^b F(t) dt` for `a ≤ b`
from Definition `LCDF`. -/
theorem HasVCDensity.prob_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {vc : Ω → ℝ} {F : ℝ → ℝ} (hF : HasVCDensity P vc F) {a b : ℝ} (hab : a ≤ b) :
    P.real (vc ⁻¹' Set.Icc a b) = ∫ t in a..b, F t := by
  have hmap : P.map vc (Set.Icc a b) = P (vc ⁻¹' Set.Icc a b) :=
    Measure.map_apply_of_aemeasurable hF.1 measurableSet_Icc
  have hwd : (P.map vc) (Set.Icc a b) =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (F t) := by
    rw [hF.2.2.2.2, withDensity_apply _ measurableSet_Icc]
  have hfin : (∫⁻ t in Set.Icc a b, ENNReal.ofReal (F t)) =
      ENNReal.ofReal (∫ t in Set.Icc a b, F t) :=
    (ofReal_integral_eq_lintegral_ofReal hF.2.1.integrableOn
      (ae_of_all _ fun t ↦ hF.2.2.1 t)).symm
  rw [Measure.real_def, ← hmap, hwd, hfin, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc fun t _ ↦ hF.2.2.1 t)]
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Pointwise VC Density Ratio (`VCDR`) between two VC densities `p₁` and `p₂` at a value `v`.
Equal to `p₁ v / p₂ v` (totalized to `0` by real division when `p₂ v = 0`; meaningful when
`0 < p₂ v`, as noted in the source text). -/
noncomputable def vcDensityRatio (p₁ p₂ : ℝ → ℝ) (v : ℝ) : ℝ :=
  p₁ v / p₂ v

/-- Definitional unfolding of `vcDensityRatio`. -/
lemma vcDensityRatio_def (p₁ p₂ : ℝ → ℝ) (v : ℝ) :
    vcDensityRatio p₁ p₂ v = p₁ v / p₂ v := by rfl

/-- Self-ratio equals `1` wherever the density is nonzero. -/
lemma vcDensityRatio_self {p : ℝ → ℝ} {v : ℝ} (hp : p v ≠ 0) :
    vcDensityRatio p p v = 1 :=
  div_self hp

/-- `vcDensityRatio` is nonnegative when both densities are nonnegative. -/
lemma vcDensityRatio_nonneg {p₁ p₂ : ℝ → ℝ} {v : ℝ} (h₁ : 0 ≤ p₁ v) (h₂ : 0 ≤ p₂ v) :
    0 ≤ vcDensityRatio p₁ p₂ v :=
  div_nonneg h₁ h₂

end VCDensity

end Papers.arxiv_2508_20290
