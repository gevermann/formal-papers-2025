module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Sun, Mathieu Roget, Giuseppe Di
   Molfetta, Hachem Kadri, "On Quantum Perceptron Learning via Quantum Search",
   arXiv:2503.17308, https://arxiv.org/abs/2503.17308, DOI:
   https://doi.org/10.1007/s42484-026-00406-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Perceptron
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Core Definitions for Quantum Perceptron Learning via Quantum Search

Core mathematical definitions from Section 2 (`main.tex:64-95`) and Section 3 (`main.tex:97-169`)
of Xiaoyu Sun, Mathieu Roget, Giuseppe Di Molfetta, and Hachem Kadri, *On Quantum Perceptron
Learning via Quantum Search* (`arXiv:2503.17308`).

## Main definitions

* `Papers.arxiv_2503_17308.sgn`: the perceptron sign prediction function
  ($\mathrm{sgn}(x) = 1$ for $x > 0$ and $-1$ for $x \le 0$, `main.tex:68`).
* `Papers.arxiv_2503_17308.PerceptronDataset`: a normalized binary-labeled training dataset
  $\{(\mathbf{x}_i, y_i)\}_{i \in [N]}$ in $\mathbb{R}^D$ with $\|\mathbf{x}_i\| = 1$ and
  $y_i \in \{+1, -1\}$ (`main.tex:68`).
* `Papers.arxiv_2503_17308.misclassified`: the Boolean misclassification query $f_{\mathbf{w}}$
  (`main.tex:76-78`, Eqn. (1)).
* `Papers.arxiv_2503_17308.versionSpace` and `Papers.arxiv_2503_17308.boundedVersionSpace`:
  the open polyhedral cone $\mathcal{VS}$ and its intersection with the unit ball $B_1$
  (`main.tex:69`).
* `Papers.arxiv_2503_17308.IsMarginSeparator`: a unit separator $\mathbf{u}$ achieving
  geometric margin $\gamma > 0$ on a dataset (`main.tex:66`).
* `Papers.arxiv_2503_17308.angularCone` and `Papers.arxiv_2503_17308.hypersphericalSector`:
  the angular cone $\{\mathbf{w} \mid \measuredangle(\mathbf{w}, \mathbf{u}) < \arcsin \gamma\}$
  and its unit-ball sector (`main.tex:107, 123`).
* `Papers.arxiv_2503_17308.IsPositiveCone`: invariance under positive scalar dilation.
-/

public section

namespace Papers.arxiv_2503_17308

open scoped RealInnerProductSpace

/-- The perceptron sign prediction function (`main.tex:68`, footnote 3):
`sgn x = 1` if `x > 0`, and `sgn x = -1` if `x ≤ 0`. -/
noncomputable def sgn (x : ℝ) : ℝ :=
  by classical exact if 0 < x then 1 else -1

/-- If `0 < x`, then `sgn x = 1`. -/
theorem sgn_of_pos {x : ℝ} (hx : 0 < x) : sgn x = 1 := by
  classical simp [sgn, hx]

/-- If `x ≤ 0`, then `sgn x = -1`. -/
theorem sgn_of_nonpos {x : ℝ} (hx : x ≤ 0) : sgn x = -1 := by
  classical simp [sgn, not_lt.mpr hx]

/-- The square of `sgn x` is always `1`. -/
theorem sgn_sq (x : ℝ) : sgn x ^ 2 = 1 := by
  by_cases hx : 0 < x
  · rw [sgn_of_pos hx]; norm_num
  · rw [sgn_of_nonpos (not_lt.mp hx)]; norm_num

/-- For `y ∈ {+1, -1}`, a strictly positive margin `0 < y * x` guarantees `sgn x = y`. -/
theorem sgn_eq_of_mul_pos {x y : ℝ} (hy : y = 1 ∨ y = -1) (h : 0 < y * x) : sgn x = y := by
  rcases hy with rfl | rfl
  · rw [one_mul] at h; exact sgn_of_pos h
  · have hx : x ≤ 0 := by linarith
    exact sgn_of_nonpos hx

/-- A normalized binary-labeled training dataset `{(x_i, y_i) : i ∈ Fin N}` in `ℝ^D` with
`‖x_i‖ = 1` and `y_i ∈ {+1, -1}` (`main.tex:68`). -/
@[ext]
structure PerceptronDataset (D N : ℕ) where
  /-- Feature vectors `x_i ∈ ℝ^D`. -/
  x : Fin N → EuclideanSpace ℝ (Fin D)
  /-- Binary labels `y_i ∈ {+1, -1}`. -/
  y : Fin N → ℝ
  /-- Unit-norm normalization `‖x_i‖ = 1` for every `i`. -/
  norm_eq_one : ∀ i, ‖x i‖ = 1
  /-- Binary label constraint `y_i ∈ {+1, -1}` for every `i`. -/
  label_mem : ∀ i, y i = 1 ∨ y i = -1

namespace PerceptronDataset

variable {D N : ℕ} (ds : PerceptronDataset D N)

/-- Every label has absolute value `1`. -/
theorem abs_label_eq_one (i : Fin N) : |ds.y i| = 1 := by
  rcases ds.label_mem i with h | h <;> simp [h]

/-- Every label squares to `1`. -/
theorem label_sq (i : Fin N) : ds.y i ^ 2 = 1 := by
  rcases ds.label_mem i with h | h <;> simp [h]

/-- Every label is nonzero. -/
theorem label_ne_zero (i : Fin N) : ds.y i ≠ 0 := by
  rcases ds.label_mem i with h | h <;> simp [h]

/-- Each signed feature vector `y_i • x_i` has unit Euclidean norm. -/
theorem norm_label_smul_x (i : Fin N) : ‖ds.y i • ds.x i‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, ds.abs_label_eq_one i, ds.norm_eq_one i, mul_one]

/-- Each signed feature vector `y_i • x_i` is nonzero. -/
theorem label_smul_x_ne_zero (i : Fin N) : ds.y i • ds.x i ≠ 0 := by
  intro h
  have h1 := ds.norm_label_smul_x i
  rw [h, norm_zero] at h1
  norm_num at h1

/-- Convert a real label `y_i ∈ {+1, -1}` to the `Bool` convention used by
`Cslib.MachineLearning.OnlineLearning.MistakeBound.signedLabel`. -/
noncomputable def toBoolLabel (i : Fin N) : Bool :=
  by classical exact if 0 < ds.y i then true else false

/-- `Cslib`'s `signedLabel` recovers `ds.y i` from `ds.toBoolLabel i`. -/
theorem signedLabel_toBoolLabel (i : Fin N) :
    Cslib.MachineLearning.OnlineLearning.MistakeBound.signedLabel (ds.toBoolLabel i) = ds.y i := by
  rcases ds.label_mem i with h | h
  · have hpos : 0 < ds.y i := by linarith
    have hb : ds.toBoolLabel i = true := by classical simp [toBoolLabel, hpos]
    rw [hb, Cslib.MachineLearning.OnlineLearning.MistakeBound.signedLabel_true, h]
  · have hnpos : ¬ 0 < ds.y i := by linarith
    have hb : ds.toBoolLabel i = false := by classical simp [toBoolLabel, hnpos]
    rw [hb, Cslib.MachineLearning.OnlineLearning.MistakeBound.signedLabel_false, h]

/-- The dataset as a `List (EuclideanSpace ℝ (Fin D) × Bool)` compatible with `Cslib`'s
online perceptron `Cslib.MachineLearning.OnlineLearning.MistakeBound.perceptron`. -/
noncomputable def toOnlineSample : List (EuclideanSpace ℝ (Fin D) × Bool) :=
  (List.finRange N).map fun i ↦ (ds.x i, ds.toBoolLabel i)

end PerceptronDataset

/-- The Boolean misclassification query `f_w(x_i, y_i)` (`main.tex:76-78`, Eqn. (1)):
returns `true` (1) iff `y_i * ⟪w, x_i⟫ ≤ 0`. -/
noncomputable def misclassified {D N : ℕ} (ds : PerceptronDataset D N)
    (w : EuclideanSpace ℝ (Fin D)) (i : Fin N) : Bool :=
  by classical exact if ds.y i * ⟪w, ds.x i⟫ ≤ 0 then true else false

/-- Characterization of `misclassified`: `true` iff `y_i * ⟪w, x_i⟫ ≤ 0` (`main.tex:77`). -/
theorem misclassified_eq_true_iff {D N : ℕ} (ds : PerceptronDataset D N)
    (w : EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    misclassified ds w i = true ↔ ds.y i * ⟪w, ds.x i⟫ ≤ 0 := by
  classical simp [misclassified]

/-- Characterization of correct classification: `false` iff `0 < y_i * ⟪w, x_i⟫`. -/
theorem misclassified_eq_false_iff {D N : ℕ} (ds : PerceptronDataset D N)
    (w : EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    misclassified ds w i = false ↔ 0 < ds.y i * ⟪w, ds.x i⟫ := by
  classical simp [misclassified, not_le]

/-- The version space `𝒱𝒮 = {w ∈ ℝ^D | ∀ i, y_i * ⟪w, x_i⟫ > 0}` (`main.tex:69`). -/
def versionSpace {D N : ℕ} (ds : PerceptronDataset D N) : Set (EuclideanSpace ℝ (Fin D)) :=
  {w | ∀ i, 0 < ds.y i * ⟪w, ds.x i⟫}

/-- Membership characterization for `versionSpace`. -/
theorem mem_versionSpace_iff {D N : ℕ} {ds : PerceptronDataset D N}
    {w : EuclideanSpace ℝ (Fin D)} :
    w ∈ versionSpace ds ↔ ∀ i, 0 < ds.y i * ⟪w, ds.x i⟫ :=
  Iff.rfl

/-- A vector lies in `versionSpace` iff no training example is misclassified. -/
theorem mem_versionSpace_iff_forall_misclassified_false {D N : ℕ} {ds : PerceptronDataset D N}
    {w : EuclideanSpace ℝ (Fin D)} :
    w ∈ versionSpace ds ↔ ∀ i, misclassified ds w i = false := by
  simp only [mem_versionSpace_iff, misclassified_eq_false_iff]

/-- The bounded version space `𝒱𝒮 ∩ B_1` (`main.tex:69`, restricting to `‖w‖ ≤ 1`). -/
noncomputable def boundedVersionSpace {D N : ℕ} (ds : PerceptronDataset D N) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  versionSpace ds ∩ Metric.closedBall 0 1

/-- Intersection characterization of `boundedVersionSpace`. -/
theorem boundedVersionSpace_eq {D N : ℕ} (ds : PerceptronDataset D N) :
    boundedVersionSpace ds = versionSpace ds ∩ Metric.closedBall 0 1 := by
  rfl

/-- Membership characterization for `boundedVersionSpace`. -/
theorem mem_boundedVersionSpace_iff {D N : ℕ} {ds : PerceptronDataset D N}
    {w : EuclideanSpace ℝ (Fin D)} :
    w ∈ boundedVersionSpace ds ↔ (∀ i, 0 < ds.y i * ⟪w, ds.x i⟫) ∧ ‖w‖ ≤ 1 := by
  simp only [boundedVersionSpace, Set.mem_inter_iff, mem_versionSpace_iff,
    Metric.mem_closedBall, dist_zero_right]

/-- `versionSpace ds` is open in `ℝ^D`. -/
theorem isOpen_versionSpace {D N : ℕ} (ds : PerceptronDataset D N) :
    IsOpen (versionSpace ds) := by
  have hEq : versionSpace ds = ⋂ i : Fin N, {w | 0 < ds.y i * ⟪w, ds.x i⟫} := by
    ext w
    simp [versionSpace]
  rw [hEq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin D) ↦ ds.y i * ⟪w, ds.x i⟫) :=
    continuous_const.mul (continuous_id.inner continuous_const)
  exact isOpen_lt continuous_const hcont

/-- `versionSpace ds` is Borel measurable. -/
@[measurability]
theorem measurableSet_versionSpace {D N : ℕ} (ds : PerceptronDataset D N) :
    MeasurableSet (versionSpace ds) :=
  (isOpen_versionSpace ds).measurableSet

/-- `boundedVersionSpace ds` is Borel measurable. -/
@[measurability]
theorem measurableSet_boundedVersionSpace {D N : ℕ} (ds : PerceptronDataset D N) :
    MeasurableSet (boundedVersionSpace ds) :=
  (measurableSet_versionSpace ds).inter measurableSet_closedBall

/-- A unit vector `u` separates dataset `ds` with geometric margin `γ > 0` (`main.tex:66`). -/
def IsMarginSeparator {D N : ℕ} (ds : PerceptronDataset D N)
    (u : EuclideanSpace ℝ (Fin D)) (γ : ℝ) : Prop :=
  ‖u‖ = 1 ∧ 0 < γ ∧ ∀ i, γ ≤ ds.y i * ⟪u, ds.x i⟫

/-- Characterization of `IsMarginSeparator`. -/
theorem isMarginSeparator_iff {D N : ℕ} {ds : PerceptronDataset D N}
    {u : EuclideanSpace ℝ (Fin D)} {γ : ℝ} :
    IsMarginSeparator ds u γ ↔ ‖u‖ = 1 ∧ 0 < γ ∧ ∀ i, γ ≤ ds.y i * ⟪u, ds.x i⟫ :=
  Iff.rfl

/-- A maximal-margin (SVM) separator `u` with maximal geometric margin `γ` (`main.tex:66`). -/
def IsMaximalMarginSeparator {D N : ℕ} (ds : PerceptronDataset D N)
    (u : EuclideanSpace ℝ (Fin D)) (γ : ℝ) : Prop :=
  IsMarginSeparator ds u γ ∧ ∀ u' γ', IsMarginSeparator ds u' γ' → γ' ≤ γ

namespace IsMarginSeparator

variable {D N : ℕ} {ds : PerceptronDataset D N} {u : EuclideanSpace ℝ (Fin D)} {γ : ℝ}

/-- The unit-norm property of a margin separator. -/
theorem norm_eq_one (h : IsMarginSeparator ds u γ) : ‖u‖ = 1 :=
  h.1

/-- Positivity of the geometric margin. -/
theorem margin_pos (h : IsMarginSeparator ds u γ) : 0 < γ :=
  h.2.1

/-- Margin lower bound on each training example `i`. -/
theorem margin_le (h : IsMarginSeparator ds u γ) (i : Fin N) :
    γ ≤ ds.y i * ⟪u, ds.x i⟫ :=
  h.2.2 i

/-- A margin separator is nonzero. -/
theorem ne_zero (h : IsMarginSeparator ds u γ) : u ≠ 0 := by
  intro hu
  have h1 := h.1
  rw [hu, norm_zero] at h1
  norm_num at h1

/-- A margin separator lies in the version space. -/
theorem mem_versionSpace (h : IsMarginSeparator ds u γ) : u ∈ versionSpace ds :=
  fun i ↦ lt_of_lt_of_le h.2.1 (h.2.2 i)

/-- On any nonempty normalized dataset, the geometric margin satisfies `γ ≤ 1`. -/
theorem le_one (h : IsMarginSeparator ds u γ) (hN : 0 < N) : γ ≤ 1 := by
  let i0 : Fin N := ⟨0, hN⟩
  calc γ ≤ ds.y i0 * ⟪u, ds.x i0⟫ := h.2.2 i0
    _ = ⟪u, ds.y i0 • ds.x i0⟫ := by rw [real_inner_smul_right]
    _ ≤ |⟪u, ds.y i0 • ds.x i0⟫| := le_abs_self _
    _ ≤ ‖u‖ * ‖ds.y i0 • ds.x i0‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [h.1, ds.norm_label_smul_x i0, mul_one]

end IsMarginSeparator

/-- The open angular cone `{w ∈ ℝ^D | ∡(w, u) < arcsin γ}` (`main.tex:107, 120`). -/
def angularCone {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {w | InnerProductGeometry.angle w u < Real.arcsin γ}

/-- Membership characterization for `angularCone`. -/
theorem mem_angularCone_iff {D : ℕ} {u w : EuclideanSpace ℝ (Fin D)} {γ : ℝ} :
    w ∈ angularCone u γ ↔ InnerProductGeometry.angle w u < Real.arcsin γ :=
  Iff.rfl

/-- The hyperspherical sector `angularCone u γ ∩ B_1` (`main.tex:123`). -/
noncomputable def hypersphericalSector {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  angularCone u γ ∩ Metric.closedBall 0 1

/-- Intersection characterization of `hypersphericalSector`. -/
theorem hypersphericalSector_eq {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    hypersphericalSector u γ = angularCone u γ ∩ Metric.closedBall 0 1 := by
  rfl

/-- Membership characterization for `hypersphericalSector`. -/
theorem mem_hypersphericalSector_iff {D : ℕ} {u w : EuclideanSpace ℝ (Fin D)} {γ : ℝ} :
    w ∈ hypersphericalSector u γ ↔
      InnerProductGeometry.angle w u < Real.arcsin γ ∧ ‖w‖ ≤ 1 := by
  simp only [hypersphericalSector, Set.mem_inter_iff, mem_angularCone_iff,
    Metric.mem_closedBall, dist_zero_right]

/-- Any vector in `angularCone u γ` for `γ ≤ 1` is nonzero (since `∡(0, u) = π / 2 ≥ arcsin γ`). -/
theorem ne_zero_of_mem_angularCone {D : ℕ} {u w : EuclideanSpace ℝ (Fin D)} {γ : ℝ}
    (hw : w ∈ angularCone u γ) : w ≠ 0 := by
  intro h0
  rw [mem_angularCone_iff, h0, InnerProductGeometry.angle_zero_left] at hw
  linarith [Real.arcsin_le_pi_div_two γ]

/-- `angularCone u γ` is open in `ℝ^D` when `u ≠ 0`. -/
theorem isOpen_angularCone {D : ℕ} {u : EuclideanSpace ℝ (Fin D)} (hu : u ≠ 0) (γ : ℝ) :
    IsOpen (angularCone u γ) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hw0 : w ≠ 0 := ne_zero_of_mem_angularCone hw
  have hcont : ContinuousAt (fun v : EuclideanSpace ℝ (Fin D) ↦
      InnerProductGeometry.angle v u) w := by
    have hpair : ContinuousAt (fun v : EuclideanSpace ℝ (Fin D) ↦ (v, u)) w :=
      continuousAt_id.prodMk continuousAt_const
    exact ContinuousAt.comp
      (g := fun y : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
        InnerProductGeometry.angle y.1 y.2)
      (f := fun v : EuclideanSpace ℝ (Fin D) ↦ (v, u))
      (InnerProductGeometry.continuousAt_angle (x := (w, u)) hw0 hu) hpair
  exact hcont.eventually (isOpen_Iio.mem_nhds hw)

/-- `angularCone u γ` is Borel measurable when `u ≠ 0`. -/
@[measurability]
theorem measurableSet_angularCone {D : ℕ} {u : EuclideanSpace ℝ (Fin D)} (hu : u ≠ 0) (γ : ℝ) :
    MeasurableSet (angularCone u γ) :=
  (isOpen_angularCone hu γ).measurableSet

/-- `hypersphericalSector u γ` is Borel measurable when `u ≠ 0`. -/
@[measurability]
theorem measurableSet_hypersphericalSector {D : ℕ} {u : EuclideanSpace ℝ (Fin D)}
    (hu : u ≠ 0) (γ : ℝ) : MeasurableSet (hypersphericalSector u γ) :=
  (measurableSet_angularCone hu γ).inter measurableSet_closedBall

/-- A subset `C` of a real vector space is a positive cone if it is closed under positive
scalar multiplication. -/
def IsPositiveCone {E : Type*} [SMul ℝ E] (C : Set E) : Prop :=
  ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x : E⦄, x ∈ C → r • x ∈ C

/-- Closure of a positive cone under positive scalar multiplication. -/
theorem IsPositiveCone.smul_mem {E : Type*} [SMul ℝ E] {C : Set E}
    (hC : IsPositiveCone C) {r : ℝ} (hr : 0 < r) {x : E} (hx : x ∈ C) : r • x ∈ C :=
  hC hr hx

/-- The whole space `Set.univ` is a positive cone. -/
theorem isPositiveCone_univ {E : Type*} [SMul ℝ E] :
    IsPositiveCone (Set.univ : Set E) :=
  fun _ _ _ _ ↦ trivial

open scoped Pointwise in
/-- Scaling a positive cone by any `r > 0` leaves it invariant: `r • C = C`. -/
theorem IsPositiveCone.smul_eq {E : Type*} [MulAction ℝ E] {C : Set E}
    (hC : IsPositiveCone C) {r : ℝ} (hr : 0 < r) : r • C = C := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hC hr hy
  · intro hx
    refine ⟨r⁻¹ • x, hC (inv_pos.mpr hr) hx, ?_⟩
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- `versionSpace ds` is a positive cone. -/
theorem isPositiveCone_versionSpace {D N : ℕ} (ds : PerceptronDataset D N) :
    IsPositiveCone (versionSpace ds) := by
  intro r hr w hw i
  rw [real_inner_smul_left, mul_left_comm]
  exact mul_pos hr (hw i)

/-- `angularCone u γ` is a positive cone. -/
theorem isPositiveCone_angularCone {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    IsPositiveCone (angularCone u γ) := by
  intro r hr w hw
  rw [mem_angularCone_iff, InnerProductGeometry.angle_smul_left_of_pos _ _ hr]
  exact hw

end Papers.arxiv_2503_17308
