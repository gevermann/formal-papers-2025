module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Şengönül, "Tauberian Properties of
   Riesz Means for Sequences of Uncertain Variables", arXiv:2509.03756,
   https://arxiv.org/abs/2509.03756. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.OrliczFunction
public import PaperLib.Analysis.SpecificLimits.StolzCesaro
public import PaperLib.MeasureTheory.Capacity.UncertaintyMeasure

/-!
# Definitions for Riesz Means of Sequences of Uncertain Variables

This module formalizes the foundational definitions from Sections 2–4 of
`arXiv:2509.03756` (*Tauberian Properties of Riesz Means for Sequences of Uncertain Variables*,
Mehmet Şengönül): Choquet expected value and uncertainty distributions on Liu uncertainty spaces,
classical convergence modes (`f`, `m`, `e`, `u`, `d`), slowly oscillating sequences (`so`),
general matrix domains (`f_A^φ`, `m_A^φ`, `e_A^φ`), Riesz transforms and Riesz convergence classes
(`f_R^φ`, `m_R^φ`, `e_R^φ`, `f_R`, `m_R`, `e_R`), Riesz convergence in Orlicz–`p` distance
(`d_R^{φ, p}`, `d_R`), uniformly almost sure Riesz convergence (`u_R`, `\tilde{u}_R`), and the
infinitely-often characterization (`\tilde{m}`).

## Main declarations

- `Papers.arxiv_2509_03756.expectedValue`, `uncertaintyDist`: Liu expected value (via
  `MeasureTheory.choquetIntegral`) and uncertainty distribution `x ↦ M {γ | ξ γ ≤ x}`.
- `Papers.arxiv_2509_03756.ConvAS`, `ConvMeasure`, `ConvMean`, `ConvUnifAS`, `ConvDist`:
  classical convergence modes `f`, `m`, `e`, `u`, `d` for sequences of uncertain variables.
- `Papers.arxiv_2509_03756.IsSlowlyOscillating`: slow oscillation class `so` in measure.
- `Papers.arxiv_2509_03756.MatrixConvOrliczAS`, `MatrixConvOrliczMeasure`,
  `MatrixConvOrliczMean`: infinite matrix domains `f_A^φ`, `m_A^φ`, `e_A^φ`.
- `Papers.arxiv_2509_03756.IsRieszWeights`, `rieszPartialSum`, `rieszTransform`,
  `rieszInverse`: Riesz weight regularity, partial sums `P_n`, Riesz transform `ν_n`, and
  explicit lower-triangular inverse.
- `Papers.arxiv_2509_03756.RieszConvOrliczAS`, `RieszConvOrliczMeasure`, `RieszConvOrliczMean`,
  `RieszConvAS`, `RieszConvMeasure`, `RieszConvMean`, `RieszConvOrliczDistP`,
  `RieszConvDistP`, `RieszConvUnifAS`, `RieszConvTildeUnifAS`, `RieszConvTildeAS`:
  Riesz convergence spaces `f_R^φ`, `m_R^φ`, `e_R^φ`, `f_R`, `m_R`, `e_R`, `d_R^{φ,p}`, `d_R`,
  `u_R`, `\tilde{u}_R`, and `\tilde{m}`.

## Source correspondence

- `Riesz_uncertain_variables.tex` (Section 2, lines 62–128;
  Section 3, lines 129–250 and 373–379; Section 4, lines 392–418 and 597–598)
-/

@[expose] public section

open Filter Set MeasureTheory PaperLib
open scoped Topology

namespace Papers.arxiv_2509_03756

section BasicOperators

variable {Γ : Type*}

/-- The expected value `E[ξ]` of an uncertain variable `ξ : Γ → ℝ` with respect to an
uncertainty measure `M`, defined as the Choquet integral `MeasureTheory.choquetIntegral M ξ`. -/
noncomputable def expectedValue (M : Set Γ → ℝ) (ξ : Γ → ℝ) : ℝ :=
  choquetIntegral M ξ

/-- Definitional unfolding of `expectedValue`. -/
theorem expectedValue_def (M : Set Γ → ℝ) (ξ : Γ → ℝ) :
    expectedValue M ξ = choquetIntegral M ξ := by
  unfold expectedValue; rfl

/-- The uncertainty distribution `Φ(x) = M {γ | ξ γ ≤ x}` of an uncertain variable `ξ`. -/
def uncertaintyDist (M : Set Γ → ℝ) (ξ : Γ → ℝ) (x : ℝ) : ℝ :=
  M {γ | ξ γ ≤ x}

/-- Definitional unfolding of `uncertaintyDist`. -/
theorem uncertaintyDist_def (M : Set Γ → ℝ) (ξ : Γ → ℝ) (x : ℝ) :
    uncertaintyDist M ξ x = M {γ | ξ γ ≤ x} := by
  unfold uncertaintyDist; rfl

end BasicOperators

/-! ### Classical Convergence Modes (`f`, `m`, `e`, `u`, `d`) and Slow Oscillation (`so`) -/

section ClassicalConvergence

variable {Γ : Type*}

/-- Almost sure convergence (`f`): there exists a measurable event `Λ` with `M Λ = 1` such
that `ξs n γ → ξ γ` as `n → ∞` for every `γ ∈ Λ`. -/
def ConvAS [MeasurableSpace Γ] (M : Set Γ → ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∃ Λ : Set Γ, MeasurableSet Λ ∧ M Λ = 1 ∧
    ∀ γ ∈ Λ, Tendsto (fun n ↦ ξs n γ) atTop (𝓝 (ξ γ))

/-- Logical characterization of `ConvAS`. -/
@[simp]
theorem convAS_iff [MeasurableSpace Γ] {M : Set Γ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    ConvAS M ξs ξ ↔
      ∃ Λ : Set Γ, MeasurableSet Λ ∧ M Λ = 1 ∧
        ∀ γ ∈ Λ, Tendsto (fun n ↦ ξs n γ) atTop (𝓝 (ξ γ)) :=
  Iff.rfl

/-- Convergence in measure (`m`): for every `ε > 0`, `M {γ | ε ≤ |ξs n γ - ξ γ|} → 0`. -/
def ConvMeasure (M : Set Γ → ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ M {γ | ε ≤ |ξs n γ - ξ γ|}) atTop (𝓝 0)

/-- Logical characterization of `ConvMeasure`. -/
@[simp]
theorem convMeasure_iff {M : Set Γ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    ConvMeasure M ξs ξ ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ M {γ | ε ≤ |ξs n γ - ξ γ|}) atTop (𝓝 0) :=
  Iff.rfl

/-- Convergence in mean (`e`): `expectedValue M (fun γ ↦ |ξs n γ - ξ γ|) → 0` as `n → ∞`. -/
def ConvMean (M : Set Γ → ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  Tendsto (fun n ↦ expectedValue M (fun γ ↦ |ξs n γ - ξ γ|)) atTop (𝓝 0)

/-- Logical characterization of `ConvMean`. -/
@[simp]
theorem convMean_iff {M : Set Γ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    ConvMean M ξs ξ ↔
      Tendsto (fun n ↦ expectedValue M (fun γ ↦ |ξs n γ - ξ γ|)) atTop (𝓝 0) :=
  Iff.rfl

/-- Uniformly almost sure convergence (`u`): there exists a sequence of measurable events `E k`
with `M (E k) → 0` such that for each `k`, `ξs n` converges uniformly to `ξ` on `(E k)ᶜ`. -/
def ConvUnifAS [MeasurableSpace Γ] (M : Set Γ → ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∃ E : ℕ → Set Γ, (∀ k, MeasurableSet (E k)) ∧
    Tendsto (fun k ↦ M (E k)) atTop (𝓝 0) ∧
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ γ ∈ (E k)ᶜ, |ξs n γ - ξ γ| < ε

/-- Logical characterization of `ConvUnifAS`. -/
@[simp]
theorem convUnifAS_iff [MeasurableSpace Γ] {M : Set Γ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    ConvUnifAS M ξs ξ ↔
      ∃ E : ℕ → Set Γ, (∀ k, MeasurableSet (E k)) ∧
        Tendsto (fun k ↦ M (E k)) atTop (𝓝 0) ∧
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ γ ∈ (E k)ᶜ, |ξs n γ - ξ γ| < ε :=
  Iff.rfl

/-- Convergence in distribution (`d`): `uncertaintyDist M (ξs n) x → uncertaintyDist M ξ x`
at every continuity point `x` of `uncertaintyDist M ξ`. -/
def ConvDist (M : Set Γ → ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∀ x : ℝ, ContinuousAt (uncertaintyDist M ξ) x →
    Tendsto (fun n ↦ uncertaintyDist M (ξs n) x) atTop (𝓝 (uncertaintyDist M ξ x))

/-- Logical characterization of `ConvDist`. -/
@[simp]
theorem convDist_iff {M : Set Γ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    ConvDist M ξs ξ ↔
      ∀ x : ℝ, ContinuousAt (uncertaintyDist M ξ) x →
        Tendsto (fun n ↦ uncertaintyDist M (ξs n) x) atTop (𝓝 (uncertaintyDist M ξ x)) :=
  Iff.rfl

/-- Slow oscillation in measure (`so`): for all `λ > 0` and `ε > 0`, the uncertainty measure
of `{γ | ∃ k ∈ Finset.Icc n ⌊(1 + λ) * n⌋₊, ε ≤ |ξs k γ - ξs n γ|}` tends to `0`. -/
def IsSlowlyOscillating (M : Set Γ → ℝ) (ξs : ℕ → Γ → ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦
      M {γ | ∃ k ∈ Finset.Icc n ⌊(1 + lam) * (n : ℝ)⌋₊, ε ≤ |ξs k γ - ξs n γ|})
      atTop (𝓝 0)

/-- Logical characterization of `IsSlowlyOscillating`. -/
@[simp]
theorem isSlowlyOscillating_iff {M : Set Γ → ℝ} {ξs : ℕ → Γ → ℝ} :
    IsSlowlyOscillating M ξs ↔
      ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦
          M {γ | ∃ k ∈ Finset.Icc n ⌊(1 + lam) * (n : ℝ)⌋₊, ε ≤ |ξs k γ - ξs n γ|})
          atTop (𝓝 0) :=
  Iff.rfl

end ClassicalConvergence

/-! ### Matrix Domains and Riesz Transform Operators -/

section MatrixAndRiesz

variable {Γ : Type*}

/-- `A`-type almost sure convergence in the Orlicz sense (`f_A^φ`), defined using the Toeplitz
transform `Filter.toeplitzTransform A`. -/
def MatrixConvOrliczAS [MeasurableSpace Γ] (M : Set Γ → ℝ) (A : ℕ → ℕ → ℝ)
    (φ : MusielakOrliczSeq.OrliczFun) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∃ Λ : Set Γ, MeasurableSet Λ ∧ M Λ = 1 ∧
    ∀ γ ∈ Λ, Tendsto
      (fun n ↦ φ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|) atTop (𝓝 0)

/-- `A`-type convergence in measure in the Orlicz sense (`m_A^φ`). -/
def MatrixConvOrliczMeasure (M : Set Γ → ℝ) (A : ℕ → ℕ → ℝ) (φ : MusielakOrliczSeq.OrliczFun)
    (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦
      M {γ | ε ≤ φ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|}) atTop (𝓝 0)

/-- `A`-type convergence in mean in the Orlicz sense (`e_A^φ`). -/
def MatrixConvOrliczMean (M : Set Γ → ℝ) (A : ℕ → ℕ → ℝ) (φ : MusielakOrliczSeq.OrliczFun)
    (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  Tendsto (fun n ↦
    expectedValue M (fun γ ↦ φ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|))
    atTop (𝓝 0)

/-- `A`-type almost sure convergence (`f_A`). -/
def MatrixConvAS [MeasurableSpace Γ] (M : Set Γ → ℝ) (A : ℕ → ℕ → ℝ)
    (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∃ Λ : Set Γ, MeasurableSet Λ ∧ M Λ = 1 ∧
    ∀ γ ∈ Λ, Tendsto (fun n ↦ Filter.toeplitzTransform A (fun k ↦ ξs k γ) n) atTop (𝓝 (ξ γ))

/-- `A`-type convergence in measure (`m_A`). -/
def MatrixConvMeasure (M : Set Γ → ℝ) (A : ℕ → ℕ → ℝ)
    (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦
      M {γ | ε ≤ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|}) atTop (𝓝 0)

/-- `A`-type convergence in mean (`e_A`). -/
def MatrixConvMean (M : Set Γ → ℝ) (A : ℕ → ℕ → ℝ)
    (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  Tendsto (fun n ↦
    expectedValue M (fun γ ↦ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|))
    atTop (𝓝 0)

/-- Logical characterization of `MatrixConvOrliczAS`. -/
@[simp]
theorem matrixConvOrliczAS_iff [MeasurableSpace Γ] {M : Set Γ → ℝ} {A : ℕ → ℕ → ℝ}
    {φ : MusielakOrliczSeq.OrliczFun} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    MatrixConvOrliczAS M A φ ξs ξ ↔
      ∃ Λ : Set Γ, MeasurableSet Λ ∧ M Λ = 1 ∧
        ∀ γ ∈ Λ, Tendsto
          (fun n ↦ φ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|) atTop (𝓝 0) :=
  Iff.rfl

/-- Logical characterization of `MatrixConvOrliczMeasure`. -/
@[simp]
theorem matrixConvOrliczMeasure_iff {M : Set Γ → ℝ} {A : ℕ → ℕ → ℝ}
    {φ : MusielakOrliczSeq.OrliczFun} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    MatrixConvOrliczMeasure M A φ ξs ξ ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦
          M {γ | ε ≤ φ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|}) atTop (𝓝 0) :=
  Iff.rfl

/-- Logical characterization of `MatrixConvOrliczMean`. -/
@[simp]
theorem matrixConvOrliczMean_iff {M : Set Γ → ℝ} {A : ℕ → ℕ → ℝ}
    {φ : MusielakOrliczSeq.OrliczFun} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    MatrixConvOrliczMean M A φ ξs ξ ↔
      Tendsto (fun n ↦
        expectedValue M (fun γ ↦ φ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|))
        atTop (𝓝 0) :=
  Iff.rfl

/-- Logical characterization of `MatrixConvAS`. -/
@[simp]
theorem matrixConvAS_iff [MeasurableSpace Γ] {M : Set Γ → ℝ} {A : ℕ → ℕ → ℝ}
    {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    MatrixConvAS M A ξs ξ ↔
      ∃ Λ : Set Γ, MeasurableSet Λ ∧ M Λ = 1 ∧
        ∀ γ ∈ Λ, Tendsto (fun n ↦ Filter.toeplitzTransform A (fun k ↦ ξs k γ) n) atTop (𝓝 (ξ γ)) :=
  Iff.rfl

/-- Logical characterization of `MatrixConvMeasure`. -/
@[simp]
theorem matrixConvMeasure_iff {M : Set Γ → ℝ} {A : ℕ → ℕ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    MatrixConvMeasure M A ξs ξ ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦
          M {γ | ε ≤ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|}) atTop (𝓝 0) :=
  Iff.rfl

/-- Logical characterization of `MatrixConvMean`. -/
@[simp]
theorem matrixConvMean_iff {M : Set Γ → ℝ} {A : ℕ → ℕ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    MatrixConvMean M A ξs ξ ↔
      Tendsto (fun n ↦
        expectedValue M (fun γ ↦ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|))
        atTop (𝓝 0) :=
  Iff.rfl

/-- A Riesz weight sequence `p : ℕ → ℝ` has strictly positive weights `0 < p k` and diverging
partial sums `∑ k ∈ Finset.range n, p k → ∞`. -/
def IsRieszWeights (p : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < p k) ∧ Tendsto (fun n ↦ ∑ k ∈ Finset.range n, p k) atTop atTop

/-- Logical characterization of `IsRieszWeights`. -/
@[simp]
theorem isRieszWeights_iff {p : ℕ → ℝ} :
    IsRieszWeights p ↔
      (∀ k : ℕ, 0 < p k) ∧ Tendsto (fun n ↦ ∑ k ∈ Finset.range n, p k) atTop atTop :=
  Iff.rfl

/-- Partial sums `P_n = ∑ k ∈ Finset.range n, p k` of a Riesz weight sequence `p`. -/
def rieszPartialSum (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, p k

/-- Definitional unfolding of `rieszPartialSum`. -/
theorem rieszPartialSum_def (p : ℕ → ℝ) (n : ℕ) :
    rieszPartialSum p n = ∑ k ∈ Finset.range n, p k := by
  unfold rieszPartialSum; rfl

@[simp]
theorem rieszPartialSum_zero (p : ℕ → ℝ) : rieszPartialSum p 0 = 0 := by
  simp [rieszPartialSum]

@[simp]
theorem rieszPartialSum_succ (p : ℕ → ℝ) (n : ℕ) :
    rieszPartialSum p (n + 1) = rieszPartialSum p n + p n := by
  simp [rieszPartialSum, Finset.sum_range_succ]

theorem rieszPartialSum_pos {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {n : ℕ} (hn : 0 < n) :
    0 < rieszPartialSum p n :=
  Finset.sum_pos (fun k _ ↦ hp k) ⟨0, Finset.mem_range.mpr hn⟩

/-- The Riesz transform `ν_n(γ) = (∑ j < n, p j)⁻¹ * ∑ k < n, p k * ξs k γ`, defined via
`Filter.rieszMean`. -/
noncomputable def rieszTransform (p : ℕ → ℝ) (ξs : ℕ → Γ → ℝ) (n : ℕ) (γ : Γ) : ℝ :=
  Filter.rieszMean p (fun k ↦ ξs k γ) n

/-- Definitional unfolding of `rieszTransform`. -/
theorem rieszTransform_def (p : ℕ → ℝ) (ξs : ℕ → Γ → ℝ) (n : ℕ) (γ : Γ) :
    rieszTransform p ξs n γ = Filter.rieszMean p (fun k ↦ ξs k γ) n := by
  unfold rieszTransform; rfl

theorem rieszTransform_eq_inv_mul_sum (p : ℕ → ℝ) (ξs : ℕ → Γ → ℝ) (n : ℕ) (γ : Γ) :
    rieszTransform p ξs n γ =
      (rieszPartialSum p n)⁻¹ * ∑ k ∈ Finset.range n, p k * ξs k γ := by
  simp [rieszTransform, Filter.rieszMean_def, rieszPartialSum]

@[simp]
theorem rieszTransform_zero (p : ℕ → ℝ) (ξs : ℕ → Γ → ℝ) (γ : Γ) :
    rieszTransform p ξs 0 γ = 0 := by
  simp [rieszTransform]

/-- Explicit inverse of the Riesz transform on shifted indices: given a sequence `ηs` of Riesz
means (`ηs n = ν_{n+1}`), recovers `ξs k = (P_{k+1} * ηs k - P_k * ηs (k - 1)) / p k`. -/
noncomputable def rieszInverse (p : ℕ → ℝ) (ηs : ℕ → Γ → ℝ) (k : ℕ) (γ : Γ) : ℝ :=
  match k with
  | 0 => ηs 0 γ
  | k + 1 => (rieszPartialSum p (k + 2) * ηs (k + 1) γ - rieszPartialSum p (k + 1) * ηs k γ) /
      p (k + 1)

/-- Definitional unfolding of `rieszInverse` at `0`. -/
@[simp]
theorem rieszInverse_zero (p : ℕ → ℝ) (ηs : ℕ → Γ → ℝ) (γ : Γ) :
    rieszInverse p ηs 0 γ = ηs 0 γ := by
  unfold rieszInverse; rfl

/-- Definitional unfolding of `rieszInverse` at `k + 1`. -/
@[simp]
theorem rieszInverse_succ (p : ℕ → ℝ) (ηs : ℕ → Γ → ℝ) (k : ℕ) (γ : Γ) :
    rieszInverse p ηs (k + 1) γ =
      (rieszPartialSum p (k + 2) * ηs (k + 1) γ - rieszPartialSum p (k + 1) * ηs k γ) /
        p (k + 1) := by
  unfold rieszInverse; rfl

/-! ### Riesz Convergence Spaces (`f_R^φ`, `m_R^φ`, `e_R^φ`, `f_R`, `m_R`, `e_R`, `d_R^{φ,p}`) -/

/-- Riesz-type almost sure convergence in the Orlicz sense (`f_R^φ`). -/
def RieszConvOrliczAS [MeasurableSpace Γ] (M : Set Γ → ℝ) (p : ℕ → ℝ)
    (φ : MusielakOrliczSeq.OrliczFun) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∃ Λ : Set Γ, MeasurableSet Λ ∧ M Λ = 1 ∧
    ∀ γ ∈ Λ, Tendsto (fun n ↦ φ |rieszTransform p ξs n γ - ξ γ|) atTop (𝓝 0)

/-- Riesz-type almost sure convergence (`f_R`, corresponding to `φ(x) = x`). -/
def RieszConvAS [MeasurableSpace Γ] (M : Set Γ → ℝ) (p : ℕ → ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) :
    Prop :=
  ConvAS M (rieszTransform p ξs) ξ

/-- Riesz-type convergence in measure in the Orlicz sense (`m_R^φ`). -/
def RieszConvOrliczMeasure (M : Set Γ → ℝ) (p : ℕ → ℝ) (φ : MusielakOrliczSeq.OrliczFun)
    (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ M {γ | ε ≤ φ |rieszTransform p ξs n γ - ξ γ|}) atTop (𝓝 0)

/-- Riesz-type convergence in measure (`m_R`, corresponding to `φ(x) = x`). -/
def RieszConvMeasure (M : Set Γ → ℝ) (p : ℕ → ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ConvMeasure M (rieszTransform p ξs) ξ

/-- Riesz-type convergence in mean in the Orlicz sense (`e_R^φ`). -/
def RieszConvOrliczMean (M : Set Γ → ℝ) (p : ℕ → ℝ) (φ : MusielakOrliczSeq.OrliczFun)
    (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  Tendsto (fun n ↦ expectedValue M (fun γ ↦ φ |rieszTransform p ξs n γ - ξ γ|)) atTop (𝓝 0)

/-- Riesz-type convergence in mean (`e_R`, corresponding to `φ(x) = x`). -/
def RieszConvMean (M : Set Γ → ℝ) (p : ℕ → ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ConvMean M (rieszTransform p ξs) ξ

/-- Riesz convergence in Orlicz–`r` distance (`d_R^{φ, r}` for `1 ≤ r`). -/
def RieszConvOrliczDistP (M : Set Γ → ℝ) (p : ℕ → ℝ) (φ : MusielakOrliczSeq.OrliczFun)
    (r : ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  Tendsto
    (fun n ↦ (expectedValue M (fun γ ↦ φ (|rieszTransform p ξs n γ - ξ γ| ^ r))) ^ (1 / r))
    atTop (𝓝 0)

/-- Riesz convergence in `r`-distance (`d_R`, corresponding to `φ(x) = x`). -/
def RieszConvDistP (M : Set Γ → ℝ) (p : ℕ → ℝ) (r : ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  Tendsto (fun n ↦ (expectedValue M (fun γ ↦ |rieszTransform p ξs n γ - ξ γ| ^ r)) ^ (1 / r))
    atTop (𝓝 0)

/-- Riesz-type uniformly almost sure convergence (`u_R`). -/
def RieszConvUnifAS [MeasurableSpace Γ] (M : Set Γ → ℝ) (p : ℕ → ℝ) (ξs : ℕ → Γ → ℝ)
    (ξ : Γ → ℝ) : Prop :=
  ConvUnifAS M (rieszTransform p ξs) ξ

/-- Tail-union characterization (`\tilde{u}_R`) of Riesz-type uniformly almost sure convergence. -/
def RieszConvTildeUnifAS (M : Set Γ → ℝ) (p : ℕ → ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun m : ℕ ↦ M (⋃ n ≥ m, {γ | ε ≤ |rieszTransform p ξs n γ - ξ γ|})) atTop (𝓝 0)

/-- Infinitely-often tail characterization (`\tilde{m}`) of Riesz-type almost sure convergence. -/
def RieszConvTildeAS (M : Set Γ → ℝ) (p : ℕ → ℝ) (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    M (⋂ m : ℕ, ⋃ n ≥ m, {γ | ε ≤ |rieszTransform p ξs n γ - ξ γ|}) = 0

@[simp]
theorem rieszConvOrliczAS_iff [MeasurableSpace Γ] {M : Set Γ → ℝ} {p : ℕ → ℝ}
    {φ : MusielakOrliczSeq.OrliczFun} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvOrliczAS M p φ ξs ξ ↔
      ∃ Λ : Set Γ, MeasurableSet Λ ∧ M Λ = 1 ∧
        ∀ γ ∈ Λ, Tendsto (fun n ↦ φ |rieszTransform p ξs n γ - ξ γ|) atTop (𝓝 0) :=
  Iff.rfl

@[simp]
theorem rieszConvAS_iff [MeasurableSpace Γ] {M : Set Γ → ℝ} {p : ℕ → ℝ} {ξs : ℕ → Γ → ℝ}
    {ξ : Γ → ℝ} :
    RieszConvAS M p ξs ξ ↔ ConvAS M (rieszTransform p ξs) ξ :=
  Iff.rfl

@[simp]
theorem rieszConvOrliczMeasure_iff {M : Set Γ → ℝ} {p : ℕ → ℝ}
    {φ : MusielakOrliczSeq.OrliczFun} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvOrliczMeasure M p φ ξs ξ ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ M {γ | ε ≤ φ |rieszTransform p ξs n γ - ξ γ|}) atTop (𝓝 0) :=
  Iff.rfl

@[simp]
theorem rieszConvMeasure_iff {M : Set Γ → ℝ} {p : ℕ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvMeasure M p ξs ξ ↔ ConvMeasure M (rieszTransform p ξs) ξ :=
  Iff.rfl

@[simp]
theorem rieszConvOrliczMean_iff {M : Set Γ → ℝ} {p : ℕ → ℝ}
    {φ : MusielakOrliczSeq.OrliczFun} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvOrliczMean M p φ ξs ξ ↔
      Tendsto (fun n ↦ expectedValue M (fun γ ↦ φ |rieszTransform p ξs n γ - ξ γ|)) atTop (𝓝 0) :=
  Iff.rfl

@[simp]
theorem rieszConvMean_iff {M : Set Γ → ℝ} {p : ℕ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvMean M p ξs ξ ↔ ConvMean M (rieszTransform p ξs) ξ :=
  Iff.rfl

@[simp]
theorem rieszConvOrliczDistP_iff {M : Set Γ → ℝ} {p : ℕ → ℝ}
    {φ : MusielakOrliczSeq.OrliczFun} {r : ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvOrliczDistP M p φ r ξs ξ ↔
      Tendsto
        (fun n ↦ (expectedValue M (fun γ ↦ φ (|rieszTransform p ξs n γ - ξ γ| ^ r))) ^ (1 / r))
        atTop (𝓝 0) :=
  Iff.rfl

@[simp]
theorem rieszConvDistP_iff {M : Set Γ → ℝ} {p : ℕ → ℝ} {r : ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvDistP M p r ξs ξ ↔
      Tendsto (fun n ↦ (expectedValue M (fun γ ↦ |rieszTransform p ξs n γ - ξ γ| ^ r)) ^ (1 / r))
        atTop (𝓝 0) :=
  Iff.rfl

@[simp]
theorem rieszConvUnifAS_iff [MeasurableSpace Γ] {M : Set Γ → ℝ} {p : ℕ → ℝ} {ξs : ℕ → Γ → ℝ}
    {ξ : Γ → ℝ} :
    RieszConvUnifAS M p ξs ξ ↔ ConvUnifAS M (rieszTransform p ξs) ξ :=
  Iff.rfl

@[simp]
theorem rieszConvTildeUnifAS_iff {M : Set Γ → ℝ} {p : ℕ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvTildeUnifAS M p ξs ξ ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun m : ℕ ↦ M (⋃ n ≥ m, {γ | ε ≤ |rieszTransform p ξs n γ - ξ γ|}))
          atTop (𝓝 0) :=
  Iff.rfl

@[simp]
theorem rieszConvTildeAS_iff {M : Set Γ → ℝ} {p : ℕ → ℝ} {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvTildeAS M p ξs ξ ↔
      ∀ ε : ℝ, 0 < ε →
        M (⋂ m : ℕ, ⋃ n ≥ m, {γ | ε ≤ |rieszTransform p ξs n γ - ξ γ|}) = 0 :=
  Iff.rfl

/-- For the identity Orlicz function `φ(x) = x`, `RieszConvOrliczAS` coincides with `RieszConvAS`.
-/
theorem rieszConvOrliczAS_power_one_iff [MeasurableSpace Γ] {M : Set Γ → ℝ} {p : ℕ → ℝ}
    {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvOrliczAS M p (MusielakOrliczSeq.OrliczFun.power 1 le_rfl) ξs ξ ↔
      RieszConvAS M p ξs ξ := by
  simp [MusielakOrliczSeq.OrliczFun.power_apply, Metric.tendsto_atTop, Real.dist_eq]

/-- For the identity Orlicz function `φ(x) = x`, `RieszConvOrliczMeasure` coincides with
`RieszConvMeasure`. -/
theorem rieszConvOrliczMeasure_power_one_iff {M : Set Γ → ℝ} {p : ℕ → ℝ}
    {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvOrliczMeasure M p (MusielakOrliczSeq.OrliczFun.power 1 le_rfl) ξs ξ ↔
      RieszConvMeasure M p ξs ξ := by
  simp [MusielakOrliczSeq.OrliczFun.power_apply]

/-- For the identity Orlicz function `φ(x) = x`, `RieszConvOrliczMean` coincides with
`RieszConvMean`. -/
theorem rieszConvOrliczMean_power_one_iff {M : Set Γ → ℝ} {p : ℕ → ℝ}
    {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvOrliczMean M p (MusielakOrliczSeq.OrliczFun.power 1 le_rfl) ξs ξ ↔
      RieszConvMean M p ξs ξ := by
  simp [MusielakOrliczSeq.OrliczFun.power_apply]

/-- For the identity Orlicz function `φ(x) = x`, `RieszConvOrliczDistP` coincides with
`RieszConvDistP`. -/
theorem rieszConvOrliczDistP_power_one_iff {M : Set Γ → ℝ} {p : ℕ → ℝ} {r : ℝ}
    {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    RieszConvOrliczDistP M p (MusielakOrliczSeq.OrliczFun.power 1 le_rfl) r ξs ξ ↔
      RieszConvDistP M p r ξs ξ := by
  simp [MusielakOrliczSeq.OrliczFun.power_apply]

end MatrixAndRiesz

end Papers.arxiv_2509_03756
