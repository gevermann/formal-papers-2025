module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Map

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Problem Setup, Assumptions, and Harmonic-Mean Batch Calculus

Core distributed-optimization definitions, smoothness and stochastic-oracle assumptions, and
harmonic-mean batch-size inequalities for Ringleader ASGD under standard Lean axioms.

## Main declarations

- **Distributed objective**: `Papers.arxiv_2509_22860.sampleGrad`,
  `Papers.arxiv_2509_22860.localObj`, `Papers.arxiv_2509_22860.globalObj`.
- **Assumptions and smoothness constants**:
  `Papers.arxiv_2509_22860.BoundedStochasticVariance`,
  `Papers.arxiv_2509_22860.IsJointSmooth`,
  `Papers.arxiv_2509_22860.HasJointSmoothness`,
  `Papers.arxiv_2509_22860.minSmoothConst`,
  `Papers.arxiv_2509_22860.minJointSmoothConst`,
  `Papers.arxiv_2509_22860.HasLowerBound`,
  `Papers.arxiv_2509_22860.suboptimalityGap`,
  `Papers.arxiv_2509_22860.IsEpsStationary`.
- **Harmonic-mean batch sizes & fair arrival schedules**:
  `Papers.arxiv_2509_22860.harmonicMean`,
  `Papers.arxiv_2509_22860.one_le_harmonicMean_iff`,
  `Papers.arxiv_2509_22860.harmonicMean_mono`,
  `Papers.arxiv_2509_22860.IsFairArrival`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Eq. `eq:problem` (distributed objective),
  Assumption `ass:stochastic_variance_bounded` (unbiased bounded-variance stochastic gradients),
  Assumption `ass:lipschitz_constant` (joint heterogeneous smoothness),
  Definition `eq:lipschitz_gradient` (`L`-smoothness and minimal smoothness constant),
  Assumption `ass:lower_bound` (lower bound and suboptimality gap), and Eq. `eq:malenia_condition`
  (harmonic-mean batch condition).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream formalization notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

/-! ### Distributed Optimization Objective and Assumptions -/

section ProblemSetup

/-- Sample gradient `∇_x f_i(x; ξ)` of worker `i`'s local sample loss with respect to `x`. -/
def sampleGrad {d n : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ loss i y ξ) x

theorem sampleGrad_def {d n : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) :
    sampleGrad loss = fun i x ξ ↦ gradient (fun y ↦ loss i y ξ) x := by rfl

@[simp, grind =]
theorem sampleGrad_apply {d n : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    sampleGrad loss i x ξ = gradient (fun y ↦ loss i y ξ) x := by rfl

/-- Local objective `f_i(x) = E_{ξ_i ~ D_i}[f_i(x; ξ_i)]` of worker `i`. -/
def localObj {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ : Fin n → Measure Ξ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ξ, loss i x ξ ∂(μ i)

theorem localObj_def {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ : Fin n → Measure Ξ) :
    localObj loss μ = fun i x ↦ ∫ ξ, loss i x ξ ∂(μ i) := by rfl

@[simp, grind =]
theorem localObj_apply {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ : Fin n → Measure Ξ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    localObj loss μ i x = ∫ ξ, loss i x ξ ∂(μ i) := by rfl

/-- Global distributed objective `f(x) = n⁻¹ * ∑_{i=1}^n f_i(x)` defined via
`TauCeti.finiteSumObj`. -/
def globalObj {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ : Fin n → Measure Ξ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.finiteSumObj (localObj loss μ) x

theorem globalObj_def {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ : Fin n → Measure Ξ) :
    globalObj loss μ = TauCeti.finiteSumObj (localObj loss μ) := by rfl

@[simp, grind =]
theorem globalObj_apply {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ : Fin n → Measure Ξ) (x : EuclideanSpace ℝ (Fin d)) :
    globalObj loss μ x = (n : ℝ)⁻¹ * ∑ i : Fin n, localObj loss μ i x := by rfl

/-- Unbiased stochastic gradient oracle with uniform variance bound `σ^2 ≥ 0`:
differentiability of `x ↦ loss i x ξ`, joint measurability of `sampleGrad`, integrability and
unbiasedness `E[∇ f_i(x; ξ_i)] = ∇ f_i(x)`, and bounded variance
`E[‖∇ f_i(x; ξ_i) - ∇ f_i(x)‖^2] ≤ σ^2`. -/
def BoundedStochasticVariance {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ : Fin n → Measure Ξ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    (∀ i ξ, Differentiable ℝ (fun x ↦ loss i x ξ)) ∧
    (∀ i, Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ sampleGrad loss i p.1 p.2)) ∧
    (∀ i x, Integrable (fun ξ ↦ sampleGrad loss i x ξ) (μ i)) ∧
    (∀ i x, (∫ ξ, sampleGrad loss i x ξ ∂(μ i)) = gradient (localObj loss μ i) x) ∧
    (∀ i x, Integrable
      (fun ξ ↦ ‖sampleGrad loss i x ξ - gradient (localObj loss μ i) x‖ ^ 2) (μ i)) ∧
    ∀ i x,
      (∫ ξ, ‖sampleGrad loss i x ξ - gradient (localObj loss μ i) x‖ ^ 2 ∂(μ i)) ≤ σ ^ 2

@[simp, grind =]
theorem boundedStochasticVariance_iff {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} {σ : ℝ} :
    BoundedStochasticVariance loss μ σ ↔
      0 ≤ σ ∧
        (∀ i ξ, Differentiable ℝ (fun x ↦ loss i x ξ)) ∧
        (∀ i, Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ sampleGrad loss i p.1 p.2)) ∧
        (∀ i x, Integrable (fun ξ ↦ sampleGrad loss i x ξ) (μ i)) ∧
        (∀ i x, (∫ ξ, sampleGrad loss i x ξ ∂(μ i)) = gradient (localObj loss μ i) x) ∧
        (∀ i x, Integrable
          (fun ξ ↦ ‖sampleGrad loss i x ξ - gradient (localObj loss μ i) x‖ ^ 2) (μ i)) ∧
        ∀ i x,
          (∫ ξ, ‖sampleGrad loss i x ξ - gradient (localObj loss μ i) x‖ ^ 2 ∂(μ i)) ≤ σ ^ 2 := by
  rfl

/-- Joint averaged-gradient smoothness with nonnegative constant `L ≥ 0` across `n` local
objectives `f_i`: each `f_i` is differentiable on `ℝ^d` and
`‖∇f(x) - n⁻¹ • ∑_i ∇f_i(y_i)‖^2 ≤ (L^2 / n) * ∑_i ‖x - y_i‖^2`. -/
def IsJointSmooth {d n : ℕ} (L : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ L ∧ (∀ i, Differentiable ℝ (f i)) ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)),
      ‖gradient (TauCeti.finiteSumObj f) x -
          (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) (y i)‖ ^ 2 ≤
        L ^ 2 / (n : ℝ) * ∑ i : Fin n, ‖x - y i‖ ^ 2

@[simp, grind =]
theorem isJointSmooth_iff {d n : ℕ} {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsJointSmooth L f ↔
      0 ≤ L ∧ (∀ i, Differentiable ℝ (f i)) ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)),
          ‖gradient (TauCeti.finiteSumObj f) x -
              (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) (y i)‖ ^ 2 ≤
            L ^ 2 / (n : ℝ) * ∑ i : Fin n, ‖x - y i‖ ^ 2 := by
  rfl

/-- Strict positive joint averaged-gradient smoothness (`L > 0` and `IsJointSmooth L f`). -/
def HasJointSmoothness {d n : ℕ} (L : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < L ∧ IsJointSmooth L f

@[simp, grind =]
theorem hasJointSmoothness_iff {d n : ℕ} {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} :
    HasJointSmoothness L f ↔ 0 < L ∧ IsJointSmooth L f := by
  rfl

/-- Minimal `L`-smoothness constant `L_φ = inf {M | HasLipschitzGrad M φ (gradient φ)}` of a
differentiable function `φ : ℝ^d → ℝ`. -/
def minSmoothConst {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf {M : ℝ | TauCeti.HasLipschitzGrad M φ (gradient φ)}

theorem minSmoothConst_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    minSmoothConst φ = sInf {M : ℝ | TauCeti.HasLipschitzGrad M φ (gradient φ)} := by rfl

/-- Minimal joint averaged-smoothness constant `inf {L | IsJointSmooth L f}` of a family
`f : Fin n → ℝ^d → ℝ`. -/
def minJointSmoothConst {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf {L : ℝ | IsJointSmooth L f}

theorem minJointSmoothConst_def {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    minJointSmoothConst f = sInf {L : ℝ | IsJointSmooth L f} := by rfl

/-- Uniform lower bound `f(x) ≥ f^*` for all `x ∈ ℝ^d`. -/
def HasLowerBound {d : ℕ} (fStar : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ φ x

@[simp, grind =]
theorem hasLowerBound_iff {d : ℕ} {fStar : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasLowerBound fStar φ ↔ ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ φ x := by
  rfl

/-- Initial function suboptimality gap `Δ = φ(x^0) - f^*`. -/
def suboptimalityGap {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ x₀ - fStar

@[simp, grind =]
theorem suboptimalityGap_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    suboptimalityGap φ fStar x₀ = φ x₀ - fStar := by rfl

/-- A random vector `X : Ω → ℝ^d` is an `ε`-stationary point of `φ` under `P` if `‖∇φ(X)‖^2`
is integrable and `E[‖∇φ(X)‖^2] ≤ ε`. -/
def IsEpsStationary {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (X : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  Integrable (fun ω ↦ ‖gradient φ (X ω)‖ ^ 2) P ∧
    (∫ ω, ‖gradient φ (X ω)‖ ^ 2 ∂P) ≤ ε

@[simp, grind =]
theorem isEpsStationary_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} {X : Ω → EuclideanSpace ℝ (Fin d)} :
    IsEpsStationary P φ ε X ↔
      Integrable (fun ω ↦ ‖gradient φ (X ω)‖ ^ 2) P ∧
        (∫ ω, ‖gradient φ (X ω)‖ ^ 2 ∂P) ≤ ε := by
  rfl

end ProblemSetup

/-! ### Harmonic Mean of Batch Sizes and Fair Arrivals -/

section HarmonicMean

/-- Harmonic mean `(n⁻¹ * ∑_i (b_i)⁻¹)⁻¹` of worker batch sizes `b : Fin n → ℕ`, returning `0`
whenever `n = 0` or any worker has `b_i = 0` so zero batch sizes never produce junk values. -/
def harmonicMean {n : ℕ} (b : Fin n → ℕ) : ℝ :=
  if n = 0 then 0
  else if ∀ i : Fin n, 0 < b i then ((n : ℝ)⁻¹ * ∑ i : Fin n, ((b i : ℝ))⁻¹)⁻¹
  else 0

theorem harmonicMean_def {n : ℕ} (b : Fin n → ℕ) :
    harmonicMean b =
      if n = 0 then 0
      else if ∀ i : Fin n, 0 < b i then ((n : ℝ)⁻¹ * ∑ i : Fin n, ((b i : ℝ))⁻¹)⁻¹
      else 0 := by rfl

@[simp]
theorem harmonicMean_zero_workers (b : Fin 0 → ℕ) : harmonicMean b = 0 := by
  simp [harmonicMean_def]

theorem harmonicMean_of_pos {n : ℕ} (hn : 0 < n) {b : Fin n → ℕ} (hb : ∀ i, 0 < b i) :
    harmonicMean b = ((n : ℝ)⁻¹ * ∑ i : Fin n, ((b i : ℝ))⁻¹)⁻¹ := by
  have hn0 : n ≠ 0 := hn.ne'
  simp [harmonicMean_def, hn0, hb]

theorem harmonicMean_of_exists_zero {n : ℕ} {b : Fin n → ℕ} (h : ∃ i, b i = 0) :
    harmonicMean b = 0 := by
  rcases h with ⟨i, hi⟩
  have hnot : ¬ ∀ j : Fin n, 0 < b j := fun hall ↦ by simpa [hi] using hall i
  simp [harmonicMean_def, hnot]

theorem harmonicMean_nonneg {n : ℕ} (b : Fin n → ℕ) : 0 ≤ harmonicMean b := by
  rw [harmonicMean_def]
  split_ifs with hn0 hb
  · exact le_rfl
  · refine inv_nonneg.2 (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) ?_)
    exact Finset.sum_nonneg fun i _ ↦ inv_nonneg.2 (Nat.cast_nonneg (b i))
  · exact le_rfl

theorem harmonicMean_pos {n : ℕ} (hn : 0 < n) {b : Fin n → ℕ} (hb : ∀ i, 0 < b i) :
    0 < harmonicMean b := by
  rw [harmonicMean_of_pos hn hb]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum : 0 < ∑ i : Fin n, ((b i : ℝ))⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.2 (Nat.cast_pos.2 (hb i)))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact inv_pos.2 (mul_pos (inv_pos.2 hn_pos) hsum)

theorem inv_harmonicMean_eq {n : ℕ} (hn : 0 < n) {b : Fin n → ℕ} (hb : ∀ i, 0 < b i) :
    (harmonicMean b)⁻¹ = (n : ℝ)⁻¹ * ∑ i : Fin n, ((b i : ℝ))⁻¹ := by
  rw [harmonicMean_of_pos hn hb, inv_inv]

theorem one_le_harmonicMean_iff {n : ℕ} (hn : 0 < n) {b : Fin n → ℕ} :
    1 ≤ harmonicMean b ↔ ∀ i : Fin n, 0 < b i := by
  constructor
  · intro h1 i
    by_contra hi
    have hi0 : b i = 0 := Nat.eq_zero_of_not_pos hi
    have hm0 : harmonicMean b = 0 := harmonicMean_of_exists_zero ⟨i, hi0⟩
    linarith
  · intro hb
    rw [harmonicMean_of_pos hn hb]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hsum_pos : 0 < ∑ i : Fin n, ((b i : ℝ))⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.2 (Nat.cast_pos.2 (hb i)))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have havg_pos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, ((b i : ℝ))⁻¹ :=
      mul_pos (inv_pos.2 hn_pos) hsum_pos
    have hsum_le : ∑ i : Fin n, ((b i : ℝ))⁻¹ ≤ n := by
      calc
        ∑ i : Fin n, ((b i : ℝ))⁻¹ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ inv_le_one_of_one_le₀ ?_
          exact_mod_cast hb i
        _ = n := by simp
    have havg_le : (n : ℝ)⁻¹ * ∑ i : Fin n, ((b i : ℝ))⁻¹ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hn_pos.le)).trans_eq ?_
      exact inv_mul_cancel₀ hn_pos.ne'
    exact one_le_inv₀ havg_pos |>.2 havg_le

theorem harmonicMean_mono {n : ℕ} (hn : 0 < n) {b₁ b₂ : Fin n → ℕ}
    (hle : ∀ i, b₁ i ≤ b₂ i) : harmonicMean b₁ ≤ harmonicMean b₂ := by
  by_cases hb₁ : ∀ i, 0 < b₁ i
  · have hb₂ : ∀ i, 0 < b₂ i := fun i ↦ (hb₁ i).trans_le (hle i)
    rw [harmonicMean_of_pos hn hb₁, harmonicMean_of_pos hn hb₂]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hsum₂_pos : 0 < ∑ i : Fin n, ((b₂ i : ℝ))⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.2 (Nat.cast_pos.2 (hb₂ i)))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have havg₂_pos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, ((b₂ i : ℝ))⁻¹ :=
      mul_pos (inv_pos.2 hn_pos) hsum₂_pos
    refine inv_anti₀ havg₂_pos (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn_pos.le))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact inv_anti₀ (Nat.cast_pos.2 (hb₁ i)) (by exact_mod_cast hle i)
  · push Not at hb₁
    rcases hb₁ with ⟨i, hi⟩
    rw [harmonicMean_of_exists_zero ⟨i, Nat.eq_zero_of_le_zero hi⟩]
    exact harmonicMean_nonneg b₂

theorem le_harmonicMean_of_forall_inv_le {n : ℕ} (hn : 0 < n) {b : Fin n → ℕ}
    (hb : ∀ i, 0 < b i) {C : ℝ}
    (havg : (n : ℝ)⁻¹ * ∑ i : Fin n, ((b i : ℝ))⁻¹ ≤ C⁻¹) :
    C ≤ harmonicMean b := by
  rw [harmonicMean_of_pos hn hb]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum_pos : 0 < ∑ i : Fin n, ((b i : ℝ))⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.2 (Nat.cast_pos.2 (hb i)))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have havg_pos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, ((b i : ℝ))⁻¹ :=
    mul_pos (inv_pos.2 hn_pos) hsum_pos
  simpa using inv_anti₀ havg_pos havg

/-- An arrival sequence `arrival : ℕ → Fin n` is fair if every worker arrives infinitely often. -/
def IsFairArrival {n : ℕ} (arrival : ℕ → Fin n) : Prop :=
  ∀ (e₀ : ℕ) (i : Fin n), ∃ e ≥ e₀, arrival e = i

@[simp, grind =]
theorem isFairArrival_iff {n : ℕ} {arrival : ℕ → Fin n} :
    IsFairArrival arrival ↔ ∀ (e₀ : ℕ) (i : Fin n), ∃ e ≥ e₀, arrival e = i := by
  rfl

end HarmonicMean

end Papers.arxiv_2509_22860

end
