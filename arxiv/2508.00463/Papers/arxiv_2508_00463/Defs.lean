module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence
   almost everywhere of ergodic averages", arXiv:2508.00463, https://arxiv.org/abs/2508.00463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.CubeRokhlinTower

/-!
# Definitions and Cubic Ergodic Averages for `arXiv:2508.00463`

This module defines the cubic averaging sets $Q_N = \{1, \dots, N\}^n \subset \mathbb{Z}^n$ and
cubic ergodic averages $A(x, N, f) = \frac{1}{|Q_N|} \sum_{z \in Q_N} f(T^z x)$ from Section 1 of
Valery V. Ryzhikov, *"Slow convergence almost everywhere of ergodic averages"* (`arXiv:2508.00463`,
`aa25arx.tex:38–41`), together with basic algebraic properties and the convergence-in-measure
consequence of pointwise almost-everywhere convergence (`aa25arx.tex:91`).

## Main declarations

- `Papers.«arxiv-2508.00463».cubicSet`: the integer hypercube $Q_N = \{1, \dots, N\}^n$.
- `Papers.«arxiv-2508.00463».cubicErgodicAverage`: the spatial average $A(x, N, f)$ along $Q_N$.
- `Papers.«arxiv-2508.00463».cubicErgodicAverage_one_eq`: reduction of `cubicErgodicAverage 1` to
  the one-dimensional Birkhoff average $\frac{1}{N}\sum_{i=1}^N f(T^i x)$ (`aa25arx.tex:34`).
- `Papers.«arxiv-2508.00463».tendsto_cubicErgodicAverage_ae`: pointwise almost-everywhere
  convergence $A(x, N, f) \to \int_X f \, d\mu$ as $N \to \infty$ for ergodic measure-preserving
  $\mathbb{Z}^n$-actions (`aa25arx.tex:41`).
- `Papers.«arxiv-2508.00463».exists_cubicErgodicAverage_gt_and_bad_measure_lt`: quantitative
  convergence in measure used at each inductive step of the proof (`aa25arx.tex:91`).
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2508_00463

public section

/-- The integer hypercube $Q_N = \{z = (z_1, \dots, z_n) \in \mathbb{Z}^n :
1 \le z_1, \dots, z_n \le N\}$ (`aa25arx.tex:39`). -/
@[expose] def cubicSet (n N : ℕ) : Finset (Fin n → ℤ) :=
  MeasureTheory.cubeBox n N

/-- Definitional bridge between `cubicSet` and `MeasureTheory.cubeBox`. -/
@[simp]
theorem cubicSet_eq_cubeBox (n N : ℕ) : cubicSet n N = MeasureTheory.cubeBox n N := rfl

/-- Membership in `cubicSet n N` (`aa25arx.tex:39`). -/
theorem mem_cubicSet_iff (n N : ℕ) (z : Fin n → ℤ) :
    z ∈ cubicSet n N ↔ ∀ i : Fin n, (1 : ℤ) ≤ z i ∧ z i ≤ (N : ℤ) :=
  MeasureTheory.mem_cubeBox_iff n N z

/-- Cardinality $|Q_N| = N^n$ (`aa25arx.tex:41`). -/
theorem card_cubicSet (n N : ℕ) : (cubicSet n N).card = N ^ n :=
  MeasureTheory.card_cubeBox n N

/-- Cubic ergodic average $A(x, N, f) := \frac{1}{|Q_N|} \sum_{z \in Q_N} f(T^z x)$ along an
additive action `VAdd (Fin n → ℤ) X` (`aa25arx.tex:41`). -/
@[expose] noncomputable def cubicErgodicAverage (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (N : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  MeasureTheory.cubeErgodicAverage n (fun z y ↦ z +ᵥ y) N f x

/-- Definitional bridge between `cubicErgodicAverage` and `MeasureTheory.cubeErgodicAverage`. -/
@[simp]
theorem cubicErgodicAverage_eq (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (N : ℕ) (f : X → ℝ) (x : X) :
    cubicErgodicAverage n N f x =
      MeasureTheory.cubeErgodicAverage n (fun z y ↦ z +ᵥ y) N f x := rfl

/-- Evaluation formula for `cubicErgodicAverage` (`aa25arx.tex:41`). -/
theorem cubicErgodicAverage_apply (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (N : ℕ) (f : X → ℝ) (x : X) :
    cubicErgodicAverage n N f x = ((N ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubicSet n N, f (z +ᵥ x) := rfl

/-- Additivity of `cubicErgodicAverage` in the observable. -/
theorem cubicErgodicAverage_add (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (N : ℕ) (f g : X → ℝ) (x : X) :
    cubicErgodicAverage n N (f + g) x =
      cubicErgodicAverage n N f x + cubicErgodicAverage n N g x :=
  MeasureTheory.cubeErgodicAverage_add n (fun z y ↦ z +ᵥ y) N f g x

/-- Subtractivity of `cubicErgodicAverage` in the observable. -/
theorem cubicErgodicAverage_sub (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (N : ℕ) (f g : X → ℝ) (x : X) :
    cubicErgodicAverage n N (f - g) x =
      cubicErgodicAverage n N f x - cubicErgodicAverage n N g x :=
  MeasureTheory.cubeErgodicAverage_sub n (fun z y ↦ z +ᵥ y) N f g x

/-- Scalar homogeneity of `cubicErgodicAverage` in the observable. -/
theorem cubicErgodicAverage_smul (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (N : ℕ) (c : ℝ) (f : X → ℝ) (x : X) :
    cubicErgodicAverage n N (fun y ↦ c * f y) x = c * cubicErgodicAverage n N f x :=
  MeasureTheory.cubeErgodicAverage_smul n (fun z y ↦ z +ᵥ y) N c f x

/-- Cubic average of a constant observable `c` for `1 ≤ N`. -/
theorem cubicErgodicAverage_const (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (x : X) :
    cubicErgodicAverage n N (fun _ ↦ c) x = c :=
  MeasureTheory.cubeErgodicAverage_const n (fun z y ↦ z +ᵥ y) hN c x

/-- Nonnegativity of `cubicErgodicAverage` for nonnegative observables. -/
theorem cubicErgodicAverage_nonneg (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (N : ℕ) {f : X → ℝ} (hf : ∀ y, 0 ≤ f y) (x : X) :
    0 ≤ cubicErgodicAverage n N f x :=
  MeasureTheory.cubeErgodicAverage_nonneg n (fun z y ↦ z +ᵥ y) N hf x

/-- Triangle inequality for `cubicErgodicAverage`. -/
theorem abs_cubicErgodicAverage_le (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (N : ℕ) (f : X → ℝ) (x : X) :
    |cubicErgodicAverage n N f x| ≤ cubicErgodicAverage n N (fun y ↦ |f y|) x :=
  MeasureTheory.abs_cubeErgodicAverage_le n (fun z y ↦ z +ᵥ y) N f x

/-- Deviation bound `|A(x, N, f) - c| ≤ A(x, N, |f - c|)` for `1 ≤ N`. -/
theorem abs_cubicErgodicAverage_sub_const_le (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    {N : ℕ} (hN : 1 ≤ N) (f : X → ℝ) (c : ℝ) (x : X) :
    |cubicErgodicAverage n N f x - c| ≤
      cubicErgodicAverage n N (fun y ↦ |f y - c|) x := by
  have h1 : cubicErgodicAverage n N f x - c =
      cubicErgodicAverage n N (fun y ↦ f y - c) x := by
    conv_lhs => arg 2; rw [← cubicErgodicAverage_const n hN c x]
    rw [← cubicErgodicAverage_sub]
    rfl
  rw [h1]
  exact abs_cubicErgodicAverage_le n N (fun y ↦ f y - c) x

/-- Pointwise almost-everywhere ergodic theorem along cubic sets $Q_N$ (`aa25arx.tex:41`,
citing Lindenstrauss). -/
theorem tendsto_cubicErgodicAverage_ae {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableVAdd₂ (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ cubicErgodicAverage n N f x) atTop (𝓝 (∫ y, f y ∂μ)) :=
  MeasureTheory.tendsto_cubeErgodicAverage_ae hf

/-- Convergence in measure of cubic ergodic averages on a probability space: for any `η > 0`,
`δ > 0`, and `M₀ : ℕ`, there exists `N > M₀` such that the bad set where
`|A(x, N, f) - ∫ f dμ| ≥ η` has measure `< ENNReal.ofReal δ` (`aa25arx.tex:91`). -/
theorem exists_cubicErgodicAverage_gt_and_bad_measure_lt {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableVAdd₂ (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) (M₀ : ℕ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N : ℕ, M₀ < N ∧
      μ {x : X | η ≤ |cubicErgodicAverage n N f x - ∫ y, f y ∂μ|} < ENNReal.ofReal δ := by
  have hae := tendsto_cubicErgodicAverage_ae (n := n) hf
  have hconv : TendstoInMeasure μ (fun N : ℕ ↦ cubicErgodicAverage n N f) atTop
      (fun _ ↦ ∫ y, f y ∂μ) :=
    tendstoInMeasure_of_tendsto_ae
      (fun N ↦ (Finset.aestronglyMeasurable_fun_sum _ fun z _ ↦
        hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_vadd z μ).quasiMeasurePreserving).const_mul _)
      hae
  have hspec := (tendstoInMeasure_iff_norm.mp hconv) η hη
  have hlt : Tendsto (fun N : ℕ ↦
      μ {x : X | η ≤ ‖cubicErgodicAverage n N f x - ∫ y, f y ∂μ‖}) atTop (𝓝 0) :=
    hspec
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlt.eventually (gt_mem_nhds hpos))
  refine ⟨max N₁ (M₀ + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self M₀) (le_max_right _ _), ?_⟩
  simpa [Real.norm_eq_abs] using hN₁ (max N₁ (M₀ + 1)) (le_max_left _ _)

/-- For `n = 1`, the cubic ergodic average along an integer action `VAdd ℤ X` reduces to the
classical one-dimensional Birkhoff average $\frac{1}{N} \sum_{i=1}^N f(i +ᵥ x)$
(`aa25arx.tex:34`). -/
theorem cubicErgodicAverage_one_eq {X : Type*} [VAdd ℤ X] (N : ℕ) (f : X → ℝ) (x : X) :
    @cubicErgodicAverage 1 X ⟨fun z y ↦ (z 0) +ᵥ y⟩ N f x =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), f (i +ᵥ x) := by
  simp only [cubicErgodicAverage_apply, pow_one]
  congr 1
  refine Finset.sum_bij (fun z _ ↦ z 0)
    (fun z hz ↦ Finset.mem_Icc.mpr ((mem_cubicSet_iff 1 N z).mp hz 0))
    (fun z₁ _ z₂ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
    (fun i hi ↦ ⟨fun _ ↦ i, (mem_cubicSet_iff 1 N _).mpr fun _ ↦ Finset.mem_Icc.mp hi, rfl⟩)
    (fun _ _ ↦ rfl)

end

end Papers.arxiv_2508_00463
