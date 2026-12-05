module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2507_18796.QuantumDefs
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Haar measure, designs, shallow quantum circuits, and pseudorandom primitives

This module defines the normalized Haar measure on `Matrix.unitaryGroup ι ℂ`, discrete state and
unitary ensembles, exact and approximate `t`-designs, layered `QNC` and hybrid `AC ∘ QNC` circuits,
and the quantum pseudorandomness primitives (PRS, pseudoentanglement, parallel-query PRU, and PRG),
and proves the approximate `2`-design swap-operator transfer bounds (`lma:statedesign` and
`lma:approxdesign`).

## Main definitions

* `Papers.arxiv_2507_18796.haarUnitaryMeasure`: normalized Haar probability measure on
  `Matrix.unitaryGroup ι ℂ`.
* `Papers.arxiv_2507_18796.StateEnsemble`, `Papers.arxiv_2507_18796.UnitaryEnsemble`:
  discrete ensembles of `n`-qubit states and unitaries.
* `Papers.arxiv_2507_18796.IsExactStateDesign`, `Papers.arxiv_2507_18796.IsApproxStateDesign`,
  `Papers.arxiv_2507_18796.IsExactUnitaryDesign`,
  `Papers.arxiv_2507_18796.IsApproxUnitaryDesign`: exact and approximate `t`-designs.
* `Papers.arxiv_2507_18796.LayeredQNC`, `Papers.arxiv_2507_18796.HybridCircuit`: layered
  bounded-fan-in quantum circuits and hybrid `F ∘ C` circuits.
* `Papers.arxiv_2507_18796.IsPRS`, `Papers.arxiv_2507_18796.DemonstratesPseudoentanglement`,
  `Papers.arxiv_2507_18796.IsParallelQueryPRU`, `Papers.arxiv_2507_18796.IsTCopyPRG`,
  `Papers.arxiv_2507_18796.IsPRG`: quantum pseudorandomness primitives.

## Main results

* `Papers.arxiv_2507_18796.isCompact_unitaryGroup`,
  `Papers.arxiv_2507_18796.isMulRightInvariant_haarUnitary`: compactness and bi-invariance of
  the Haar probability measure on `Matrix.unitaryGroup ι ℂ`.
* `Papers.arxiv_2507_18796.expect_frobNormSq_reducedState_le_of_approxStateDesign`: Lemma
  `lma:statedesign`.
* `Papers.arxiv_2507_18796.expect_frobNormSq_reducedState_ketBra_le_of_approxUnitaryDesign`:
  Lemma `lma:approxdesign`.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped Kronecker ComplexOrder NNReal MatrixOrder

/-! ### Compactness of `unitaryGroup` and normalized Haar probability measure -/

/-- Entrywise bound `‖U i j‖ ≤ 1` for every unitary matrix `U`. -/
theorem norm_apply_le_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖U i j‖ ≤ 1 := by
  have hdiag := congrArg (fun M : Matrix ι ι ℂ => (M j j).re)
    (by simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU)
  have hsum : ∑ k : ι, ‖U k j‖ ^ 2 = 1 := by
    have h1 : ((Uᴴ * U) j j).re = ∑ k : ι, ‖U k j‖ ^ 2 := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    simpa [h1, Matrix.one_apply_eq] using hdiag
  have hle : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (‖U k j‖)) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

/-- The unitary group `Matrix.unitaryGroup ι ℂ` is compact as a subset of `Matrix ι ι ℂ`. -/
theorem isCompact_unitaryGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  have hpi : IsCompact (Set.pi Set.univ fun _ : ι =>
      Set.pi Set.univ fun _ : ι => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hcont : Continuous (Matrix.of : (ι → ι → ℂ) → Matrix ι ι ℂ) := continuous_id
  have hbox : IsCompact (Matrix.of '' (Set.pi Set.univ fun _ : ι =>
      Set.pi Set.univ fun _ : ι => Metric.closedBall (0 : ℂ) 1)) :=
    hpi.image hcont
  refine hbox.of_isClosed_subset isClosed_unitary fun U hU => ?_
  refine ⟨fun i j => U i j, ?_, rfl⟩
  intro i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_apply_le_one_of_mem_unitaryGroup hU i j

private def unitaryUnivPositiveCompacts (ι : Type*) [Fintype ι] [DecidableEq ι] :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup ι ℂ) where
  carrier := Set.univ
  isCompact' := by
    have : CompactSpace (Matrix.unitaryGroup ι ℂ) :=
      isCompact_iff_compactSpace.mp (isCompact_unitaryGroup ι)
    exact isCompact_univ
  interior_nonempty' := ⟨1, by simp⟩

/-- The normalized **Haar probability measure** on `Matrix.unitaryGroup ι ℂ`. -/
noncomputable def haarUnitaryMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure (Matrix.unitaryGroup ι ℂ) :=
  Measure.haarMeasure (unitaryUnivPositiveCompacts ι)

/-- `haarUnitaryMeasure ι` is a Haar measure. -/
theorem isHaarMeasure_haarUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (haarUnitaryMeasure ι).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure (unitaryUnivPositiveCompacts ι)

/-- `haarUnitaryMeasure ι` is a probability measure. -/
theorem isProbabilityMeasure_haarUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (haarUnitaryMeasure ι) := by
  refine ⟨?_⟩
  have h := Measure.haarMeasure_self (K₀ := unitaryUnivPositiveCompacts ι)
  exact h

/-- `haarUnitaryMeasure ι` is right-invariant as well as left-invariant. -/
theorem isMulRightInvariant_haarUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (haarUnitaryMeasure ι).IsMulRightInvariant := by
  have : CompactSpace (Matrix.unitaryGroup ι ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup ι)
  have : (haarUnitaryMeasure ι).IsHaarMeasure := isHaarMeasure_haarUnitary ι
  have : IsProbabilityMeasure (haarUnitaryMeasure ι) := isProbabilityMeasure_haarUnitary ι
  refine ⟨fun V => ?_⟩
  let ν := Measure.map (· * V) (haarUnitaryMeasure ι)
  have hcontR : Continuous (fun U : Matrix.unitaryGroup ι ℂ => U * V) :=
    continuous_id.mul continuous_const
  have hmeas : Measurable (fun U : Matrix.unitaryGroup ι ℂ => U * V) := hcontR.measurable
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have : ν.IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    have hcontL : Continuous (fun U : Matrix.unitaryGroup ι ℂ => g * U) :=
      continuous_const.mul continuous_id
    rw [Measure.map_map hcontL.measurable hmeas]
    have hcomp : ((g * ·) ∘ (· * V)) = ((· * V) ∘ (g * ·)) := by
      funext U; exact (mul_assoc g U V).symm
    rw [hcomp, ← Measure.map_map hmeas hcontL.measurable,
      map_mul_left_eq_self (haarUnitaryMeasure ι) g]
  have : ν.IsOpenPosMeasure := by
    refine ⟨fun U hU hne => ?_⟩
    rw [Measure.map_apply hmeas hU.measurableSet]
    have hpre_open : IsOpen ((· * V) ⁻¹' U) := hU.preimage hcontR
    obtain ⟨x, hx⟩ := hne
    have hpre_ne : ((· * V) ⁻¹' U).Nonempty := ⟨x * V⁻¹, by simpa using hx⟩
    exact hpre_open.measure_ne_zero (haarUnitaryMeasure ι) hpre_ne
  have : ν.IsHaarMeasure := {}
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν (haarUnitaryMeasure ι)

/-- The Haar-random `n`-qubit pure state obtained by applying `U` to `|0^n⟩`. -/
noncomputable def haarState (n : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Cslib.Quantum.Qubits n :=
  Cslib.Quantum.unitaryEquiv U (ketZero n)

/-- Definitional formula for `haarState`. -/
theorem haarState_eq (n : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    haarState n U = Cslib.Quantum.unitaryEquiv U (ketZero n) := by
  rfl

/-- Every Haar state `U |0^n⟩` has unit norm. -/
@[simp] theorem norm_haarState (n : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ‖haarState n U‖ = 1 := by
  unfold haarState
  rw [(Cslib.Quantum.unitaryEquiv U).norm_map, norm_ketZero]

/-- The `t`-th moment matrix `𝔼[|ψ_Haar⟩⟨ψ_Haar|^{⊗ t}]` of an `n`-qubit Haar-random state,
defined entrywise by Bochner integration against `haarUnitaryMeasure`. -/
noncomputable def haarStateMoment (n t : ℕ) :
    Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
  fun x y => ∫ U, tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) x y
    ∂(haarUnitaryMeasure (Fin n → Bool))

/-- Entrywise formula for `haarStateMoment`. -/
theorem haarStateMoment_apply (n t : ℕ) (x y : Fin t → Fin n → Bool) :
    haarStateMoment n t x y =
      ∫ U, tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) x y
        ∂(haarUnitaryMeasure (Fin n → Bool)) := by
  rfl

/-- The `t`-th moment channel `Φ_Haar^{(t)}(ρ) = 𝔼[U^{⊗ t} ρ (U†)^{⊗ t}]` of an `n`-qubit
Haar-random unitary, defined entrywise by Bochner integration. -/
noncomputable def haarUnitaryChannel (n t : ℕ)
    (ρ : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ) :
    Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
  fun x y => ∫ U,
    (tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
      (tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ) x y
    ∂(haarUnitaryMeasure (Fin n → Bool))

/-- Entrywise formula for `haarUnitaryChannel`. -/
theorem haarUnitaryChannel_apply (n t : ℕ)
    (ρ : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ)
    (x y : Fin t → Fin n → Bool) :
    haarUnitaryChannel n t ρ x y =
      ∫ U,
        (tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
          (tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ) x y
        ∂(haarUnitaryMeasure (Fin n → Bool)) := by
  rfl

/-! ### Discrete state and unitary ensembles and `t`-designs -/

/-- A finite discrete ensemble of `n`-qubit pure states. -/
structure StateEnsemble (n : ℕ) where
  /-- Index type of the discrete ensemble. -/
  Index : Type
  /-- Finiteness of the index type. -/
  [fintype : Fintype Index]
  /-- Decidable equality on the index type. -/
  [decEq : DecidableEq Index]
  /-- Probability distribution over the index type. -/
  weight : PMF Index
  /-- The pure state indexed by `i`. -/
  state : Index → Cslib.Quantum.Qubits n
  /-- Normalization of every state in the ensemble. -/
  norm_eq_one : ∀ i, ‖state i‖ = 1

instance StateEnsemble.instFintypeIndex {n : ℕ} (E : StateEnsemble n) : Fintype E.Index :=
  E.fintype

instance StateEnsemble.instDecidableEqIndex {n : ℕ} (E : StateEnsemble n) : DecidableEq E.Index :=
  E.decEq

/-- Uniform state ensemble over a nonempty finite family of unit states. -/
noncomputable def StateEnsemble.uniform {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] (ψ : I → Cslib.Quantum.Qubits n) (hψ : ∀ i, ‖ψ i‖ = 1) :
    StateEnsemble n where
  Index := I
  weight := Cslib.Probability.PMF.uniformOfFintype I
  state := ψ
  norm_eq_one := hψ

/-- Expectation of a real-valued function over a `StateEnsemble`. -/
noncomputable def StateEnsemble.expectReal {n : ℕ} (E : StateEnsemble n)
    (f : Cslib.Quantum.Qubits n → ℝ) : ℝ :=
  ∑ i : E.Index, (E.weight i).toReal * f (E.state i)

/-- Formula for `StateEnsemble.expectReal`. -/
theorem StateEnsemble.expectReal_eq {n : ℕ} (E : StateEnsemble n)
    (f : Cslib.Quantum.Qubits n → ℝ) :
    E.expectReal f = ∑ i : E.Index, (E.weight i).toReal * f (E.state i) := by
  rfl

/-- Expectation of a matrix-valued function over a `StateEnsemble`. -/
noncomputable def StateEnsemble.expectMatrix {n : ℕ} {κ : Type*} (E : StateEnsemble n)
    (f : Cslib.Quantum.Qubits n → Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  ∑ i : E.Index, ((E.weight i).toReal : ℂ) • f (E.state i)

/-- Formula for `StateEnsemble.expectMatrix`. -/
theorem StateEnsemble.expectMatrix_eq {n : ℕ} {κ : Type*} (E : StateEnsemble n)
    (f : Cslib.Quantum.Qubits n → Matrix κ κ ℂ) :
    E.expectMatrix f = ∑ i : E.Index, ((E.weight i).toReal : ℂ) • f (E.state i) := by
  rfl

/-- The `t`-th moment matrix `𝔼_i[|ψ_i⟩⟨ψ_i|^{⊗ t}]` of a state ensemble. -/
noncomputable def StateEnsemble.moment {n : ℕ} (E : StateEnsemble n) (t : ℕ) :
    Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
  E.expectMatrix (fun ψ => tensorPowMatrix t (Cslib.Quantum.pureState ψ))

/-- Formula for `StateEnsemble.moment`. -/
theorem StateEnsemble.moment_eq {n : ℕ} (E : StateEnsemble n) (t : ℕ) :
    E.moment t = ∑ i : E.Index, ((E.weight i).toReal : ℂ) •
      tensorPowMatrix t (Cslib.Quantum.pureState (E.state i)) := by
  rfl

/-- A finite discrete ensemble of `n`-qubit unitary matrices. -/
structure UnitaryEnsemble (n : ℕ) where
  /-- Index type of the discrete ensemble. -/
  Index : Type
  /-- Finiteness of the index type. -/
  [fintype : Fintype Index]
  /-- Decidable equality on the index type. -/
  [decEq : DecidableEq Index]
  /-- Probability distribution over the index type. -/
  weight : PMF Index
  /-- The unitary matrix indexed by `i`. -/
  unitary : Index → Matrix.unitaryGroup (Fin n → Bool) ℂ

instance UnitaryEnsemble.instFintypeIndex {n : ℕ} (E : UnitaryEnsemble n) : Fintype E.Index :=
  E.fintype

instance UnitaryEnsemble.instDecidableEqIndex {n : ℕ} (E : UnitaryEnsemble n) :
    DecidableEq E.Index :=
  E.decEq

/-- Uniform unitary ensemble over a nonempty finite family of unitaries. -/
noncomputable def UnitaryEnsemble.uniform {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] (U : I → Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    UnitaryEnsemble n where
  Index := I
  weight := Cslib.Probability.PMF.uniformOfFintype I
  unitary := U

/-- Expectation of a real-valued function over a `UnitaryEnsemble`. -/
noncomputable def UnitaryEnsemble.expectReal {n : ℕ} (E : UnitaryEnsemble n)
    (f : Matrix.unitaryGroup (Fin n → Bool) ℂ → ℝ) : ℝ :=
  ∑ i : E.Index, (E.weight i).toReal * f (E.unitary i)

/-- Formula for `UnitaryEnsemble.expectReal`. -/
theorem UnitaryEnsemble.expectReal_eq {n : ℕ} (E : UnitaryEnsemble n)
    (f : Matrix.unitaryGroup (Fin n → Bool) ℂ → ℝ) :
    E.expectReal f = ∑ i : E.Index, (E.weight i).toReal * f (E.unitary i) := by
  rfl

/-- Expectation of a matrix-valued function over a `UnitaryEnsemble`. -/
noncomputable def UnitaryEnsemble.expectMatrix {n : ℕ} {κ : Type*} (E : UnitaryEnsemble n)
    (f : Matrix.unitaryGroup (Fin n → Bool) ℂ → Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  ∑ i : E.Index, ((E.weight i).toReal : ℂ) • f (E.unitary i)

/-- The `t`-th moment channel `Φ_D^{(t)}(ρ) = 𝔼_i[U_i^{⊗ t} ρ (U_i†)^{⊗ t}]` of a unitary
ensemble. -/
noncomputable def UnitaryEnsemble.momentChannel {n : ℕ} (E : UnitaryEnsemble n) (t : ℕ)
    (ρ : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ) :
    Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
  E.expectMatrix (fun U =>
    tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
      (tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ)

/-- Formula for `UnitaryEnsemble.momentChannel`. -/
theorem UnitaryEnsemble.momentChannel_eq {n : ℕ} (E : UnitaryEnsemble n) (t : ℕ)
    (ρ : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ) :
    E.momentChannel t ρ = ∑ i : E.Index, ((E.weight i).toReal : ℂ) •
      (tensorPowMatrix t (E.unitary i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
        (tensorPowMatrix t (E.unitary i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ) := by
  rfl

/-- **State `t`-design** (Definition in §2): exact equality of `t`-th moments. -/
def IsExactStateDesign {n : ℕ} (E : StateEnsemble n) (t : ℕ) : Prop :=
  E.moment t = haarStateMoment n t

/-- Characterization of `IsExactStateDesign`. -/
theorem isExactStateDesign_iff {n : ℕ} (E : StateEnsemble n) (t : ℕ) :
    IsExactStateDesign E t ↔ E.moment t = haarStateMoment n t :=
  Iff.rfl

/-- **`ε`-approximate state `t`-design** (Definition in §2): `‖𝔼[|ψ_i⟩⟨ψ_i|^{⊗ t}] -
𝔼[|ψ_Haar⟩⟨ψ_Haar|^{⊗ t}]‖₁ ≤ ε`. -/
def IsApproxStateDesign {n : ℕ} (E : StateEnsemble n) (t : ℕ) (ε : ℝ) : Prop :=
  (E.moment t - haarStateMoment n t).traceNorm ≤ ε

/-- Characterization of `IsApproxStateDesign`. -/
theorem isApproxStateDesign_iff {n : ℕ} (E : StateEnsemble n) (t : ℕ) (ε : ℝ) :
    IsApproxStateDesign E t ε ↔ (E.moment t - haarStateMoment n t).traceNorm ≤ ε :=
  Iff.rfl

/-- An exact state `t`-design is a `0`-approximate state `t`-design. -/
theorem IsExactStateDesign.isApproxStateDesign {n : ℕ} {E : StateEnsemble n} {t : ℕ}
    (h : IsExactStateDesign E t) : IsApproxStateDesign E t 0 := by
  unfold IsApproxStateDesign
  rw [h, sub_self, Matrix.traceNorm_zero]

/-- **Unitary `t`-design** (Definition `definition_tdesign`): exact equality of `t`-th moment
channels on all operators. -/
def IsExactUnitaryDesign {n : ℕ} (E : UnitaryEnsemble n) (t : ℕ) : Prop :=
  ∀ ρ, E.momentChannel t ρ = haarUnitaryChannel n t ρ

/-- Characterization of `IsExactUnitaryDesign`. -/
theorem isExactUnitaryDesign_iff {n : ℕ} (E : UnitaryEnsemble n) (t : ℕ) :
    IsExactUnitaryDesign E t ↔ ∀ ρ, E.momentChannel t ρ = haarUnitaryChannel n t ρ :=
  Iff.rfl

/-- **`ε`-approximate unitary `t`-design** (Definition `definition_tdesign`):
`‖Φ_D^{(t)}(ρ) - Φ_Haar^{(t)}(ρ)‖₁ ≤ ε` for all `ρ` with `‖ρ‖₁ ≤ 1`. -/
def IsApproxUnitaryDesign {n : ℕ} (E : UnitaryEnsemble n) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ ρ, ρ.traceNorm ≤ 1 → (E.momentChannel t ρ - haarUnitaryChannel n t ρ).traceNorm ≤ ε

/-- Characterization of `IsApproxUnitaryDesign`. -/
theorem isApproxUnitaryDesign_iff {n : ℕ} (E : UnitaryEnsemble n) (t : ℕ) (ε : ℝ) :
    IsApproxUnitaryDesign E t ε ↔
      ∀ ρ, ρ.traceNorm ≤ 1 → (E.momentChannel t ρ - haarUnitaryChannel n t ρ).traceNorm ≤ ε :=
  Iff.rfl

/-- An exact unitary `t`-design is a `0`-approximate unitary `t`-design. -/
theorem IsExactUnitaryDesign.isApproxUnitaryDesign {n : ℕ} {E : UnitaryEnsemble n} {t : ℕ}
    (h : IsExactUnitaryDesign E t) : IsApproxUnitaryDesign E t 0 := fun ρ _ => by
  rw [h ρ, sub_self, Matrix.traceNorm_zero]

/-! ### Swap operator and approximate `2`-design transfer lemmas -/

/-- Involution on pairs of `n`-bit strings swapping the coordinates in `S` and leaving `Sᶜ`
fixed. -/
def swapBits {n : ℕ} (S : Finset (Fin n)) (x : Fin 2 → Fin n → Bool) :
    Fin 2 → Fin n → Bool :=
  fun c i => if i ∈ S then x (1 - c) i else x c i

/-- `swapBits S` is an involution. -/
theorem swapBits_involutive {n : ℕ} (S : Finset (Fin n)) :
    Function.Involutive (swapBits S) := fun x => by
  funext c i
  fin_cases c <;> by_cases hi : i ∈ S <;> simp [swapBits, hi]

/-- The **subsystem swap operator** `R = SWAP_S ⊗ I_{Sᶜ S'ᶜ}` on two copies of `n` qubits. -/
def swapOp {n : ℕ} (S : Finset (Fin n)) :
    Matrix (Fin 2 → Fin n → Bool) (Fin 2 → Fin n → Bool) ℂ :=
  fun x y => if x = swapBits S y then 1 else 0

/-- Coordinatewise entry formula for `swapOp S`. -/
theorem swapOp_apply {n : ℕ} (S : Finset (Fin n)) (x y : Fin 2 → Fin n → Bool) :
    swapOp S x y =
      if ∀ i : Fin n, (i ∈ S → x 0 i = y 1 i ∧ x 1 i = y 0 i) ∧
        (i ∉ S → x 0 i = y 0 i ∧ x 1 i = y 1 i) then 1 else 0 := by
  unfold swapOp
  refine if_congr ?_ rfl rfl
  constructor
  · intro h i
    have h0 := congrFun (congrFun h 0) i
    have h1 := congrFun (congrFun h 1) i
    by_cases hi : i ∈ S
    · simp only [swapBits, hi, ↓reduceIte] at h0 h1
      exact ⟨fun _ => ⟨by simpa using h0, by simpa using h1⟩, fun hn => absurd hi hn⟩
    · simp only [swapBits, hi, ↓reduceIte] at h0 h1
      exact ⟨fun hm => absurd hm hi, fun _ => ⟨h0, h1⟩⟩
  · intro h
    funext c i
    by_cases hi : i ∈ S
    · fin_cases c
      · simpa [swapBits, hi] using ((h i).1 hi).1
      · simpa [swapBits, hi] using ((h i).1 hi).2
    · fin_cases c
      · simpa [swapBits, hi] using ((h i).2 hi).1
      · simpa [swapBits, hi] using ((h i).2 hi).2

/-- `swapOp S` is Hermitian. -/
theorem isHermitian_swapOp {n : ℕ} (S : Finset (Fin n)) : (swapOp S).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, swapOp]
  have hiff : y = swapBits S x ↔ x = swapBits S y := by
    constructor <;> intro h <;> rw [h, swapBits_involutive]
  by_cases h : x = swapBits S y
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), star_one]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h), star_zero]

/-- `swapOp S` squares to the identity. -/
theorem swapOp_mul_self {n : ℕ} (S : Finset (Fin n)) : swapOp S * swapOp S = 1 := by
  ext x y
  simp only [Matrix.mul_apply, swapOp, Matrix.one_apply]
  rw [Finset.sum_eq_single (swapBits S y)]
  · rw [swapBits_involutive S y]
    by_cases hxy : x = y <;> simp [hxy]
  · intro z _ hz
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `swapOp S` is unitary (hence has operator norm `1`). -/
theorem swapOp_mem_unitaryGroup {n : ℕ} (S : Finset (Fin n)) :
    swapOp S ∈ Matrix.unitaryGroup (Fin 2 → Fin n → Bool) ℂ :=
  (isHermitian_swapOp S).mem_unitaryGroup_of_mul_self (swapOp_mul_self S)

/-- **Swap-trick trace identity**:
`Tr(Tr_{Sᶜ}(ρ₁) · Tr_{Sᶜ}(ρ₂)) = Tr((ρ₁ ⊗ ρ₂) · R_S)`. -/
theorem trace_reducedState_mul_eq_trace_tensorTwo_swapOp {n : ℕ} (S : Finset (Fin n))
    (ρ₁ ρ₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (reducedState S ρ₁ * reducedState S ρ₂).trace =
      (tensorTwo ρ₁ ρ₂ * swapOp S).trace := by
  have hrhs : (tensorTwo ρ₁ ρ₂ * swapOp S).trace =
      ∑ x : Fin 2 → Fin n → Bool, ρ₁ (x 0) (swapBits S x 0) * ρ₂ (x 1) (swapBits S x 1) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [diag_apply, Matrix.mul_apply, swapOp, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (swapBits S x)]
    · simp [tensorTwo_apply]
    · intro z _ hz
      simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs]
  let e := qubitSplitEquiv S
  let pairEquiv : (Fin 2 → Fin n → Bool) ≃
      (({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool)) ×
      (({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool)) :=
    (finTwoArrowEquiv (Fin n → Bool)).trans (Equiv.prodCongr e e)
  rw [← pairEquiv.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hswap_eval : ∀ (a₁ a₂ : {i : Fin n // i ∈ S} → Bool)
      (b₁ b₂ : {i : Fin n // i ∉ S} → Bool),
      let x := pairEquiv.symm ((a₁, b₁), (a₂, b₂))
      x 0 = e.symm (a₁, b₁) ∧ x 1 = e.symm (a₂, b₂) ∧
        swapBits S x 0 = e.symm (a₂, b₁) ∧ swapBits S x 1 = e.symm (a₁, b₂) := by
    intro a₁ a₂ b₁ b₂
    refine ⟨rfl, rfl, ?_, ?_⟩
    · apply e.injective
      rw [Equiv.apply_symm_apply]
      ext ⟨i, hi⟩
      · simp [e, swapBits, hi, pairEquiv, finTwoArrowEquiv]
      · simp [e, swapBits, hi, pairEquiv, finTwoArrowEquiv]
    · apply e.injective
      rw [Equiv.apply_symm_apply]
      ext ⟨i, hi⟩
      · simp [e, swapBits, hi, pairEquiv, finTwoArrowEquiv]
      · simp [e, swapBits, hi, pairEquiv, finTwoArrowEquiv]
  have hlhs : (reducedState S ρ₁ * reducedState S ρ₂).trace =
      ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
        ρ₁ (e.symm (a₁, b₁)) (e.symm (a₂, b₁)) * ρ₂ (e.symm (a₂, b₂)) (e.symm (a₁, b₂)) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    simp only [diag_apply, Matrix.mul_apply, reducedState_apply]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
  rw [hlhs]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm (f := fun a₂ b₁ =>
    ∑ b₂, ρ₁ (e.symm (a₁, b₁)) (e.symm (a₂, b₁)) * ρ₂ (e.symm (a₂, b₂)) (e.symm (a₁, b₂)))]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  obtain ⟨h0, h1, hs0, hs1⟩ := hswap_eval a₁ a₂ b₁ b₂
  rw [h0, h1, hs0, hs1]

/-- Squared Frobenius norm of `reducedState S M` expressed via the swap operator on `Mᴴ ⊗ M`. -/
theorem frobNormSq_reducedState_eq_re_trace_swapOp {n : ℕ} (S : Finset (Fin n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    frobNormSq (reducedState S M) = (tensorTwo Mᴴ M * swapOp S).trace.re := by
  rw [frobNormSq_eq_re_trace_conjTranspose_mul, ← reducedState_conjTranspose,
    trace_reducedState_mul_eq_trace_tensorTwo_swapOp]

private theorem continuous_haarState_entry (n : ℕ) (z : Fin n → Bool) :
    Continuous (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) := by
  have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) =
      fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z (bitZero n) := by
    funext U
    simp [haarState, Matrix.mulVec, dotProduct]
  rw [heq]
  have h1 : Continuous (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ => M z (bitZero n)) :=
    (continuous_apply (bitZero n)).comp (continuous_apply z)
  exact h1.comp continuous_subtype_val

private theorem continuous_tensorPow_pureState_entry (n t : ℕ)
    (x y : Fin t → Fin n → Bool) :
    Continuous (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) x y) := by
  simp_rw [tensorPowMatrix_apply, Cslib.Quantum.pureState_apply]
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_haarState_entry n (x i)).mul
    (continuous_star.comp (continuous_haarState_entry n (y i)))

private theorem continuous_tensorPow_unitary_entry (n t : ℕ)
    (x y : Fin t → Fin n → Bool) :
    Continuous (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y) := by
  simp_rw [tensorPowMatrix_apply]
  refine continuous_finsetProd _ fun i _ => ?_
  have h1 : Continuous (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ => M (x i) (y i)) :=
    (continuous_apply (y i)).comp (continuous_apply (x i))
  exact h1.comp continuous_subtype_val

private theorem continuous_haarUnitaryChannel_entry (n t : ℕ)
    (ρ : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ)
    (x y : Fin t → Fin n → Bool) :
    Continuous (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      (tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
        (tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ) x y) := by
  have hmul : ∀ z, Continuous (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      (tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ) x z) := fun z => by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun w _ =>
      (continuous_tensorPow_unitary_entry n t x w).mul continuous_const
  simp only [Matrix.mul_apply, conjTranspose_apply]
  exact continuous_finsetSum _ fun z _ =>
    (hmul z).mul (continuous_star.comp (continuous_tensorPow_unitary_entry n t y z))

private theorem re_trace_mul_entrywise_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ]
    (f : Matrix.unitaryGroup ι ℂ → Matrix κ κ ℂ)
    (hf : ∀ x y, Continuous fun U => f U x y) (R : Matrix κ κ ℂ) :
    ((Matrix.of fun x y => ∫ U, f U x y ∂(haarUnitaryMeasure ι)) * R).trace.re =
      ∫ U, (f U * R).trace.re ∂(haarUnitaryMeasure ι) := by
  have : CompactSpace (Matrix.unitaryGroup ι ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup ι)
  have : IsProbabilityMeasure (haarUnitaryMeasure ι) := isProbabilityMeasure_haarUnitary ι
  have hint : ∀ x y, Integrable (fun U => f U x y) (haarUnitaryMeasure ι) := fun x y =>
    (hf x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm : ∀ x y, (∫ U, f U x y ∂(haarUnitaryMeasure ι)) * R y x =
      ∫ U, f U x y * R y x ∂(haarUnitaryMeasure ι) := fun x y =>
    (integral_mul_const (R y x) (fun U => f U x y)).symm
  have hint_prod : ∀ x y, Integrable (fun U => f U x y * R y x) (haarUnitaryMeasure ι) :=
    fun x y => (hint x y).mul_const (R y x)
  have htr : ((Matrix.of fun x y => ∫ U, f U x y ∂(haarUnitaryMeasure ι)) * R).trace =
      ∫ U, (f U * R).trace ∂(haarUnitaryMeasure ι) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.of_apply]
    trans (∑ x : κ, ∫ U, (∑ y : κ, f U x y * R y x) ∂(haarUnitaryMeasure ι))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum Finset.univ fun y _ => hint_prod x y]
      exact Finset.sum_congr rfl fun y _ => hterm x y
    · rw [← integral_finsetSum Finset.univ fun x _ =>
        integrable_finsetSum Finset.univ fun y _ => hint_prod x y]
  have hint_tr : Integrable (fun U => (f U * R).trace) (haarUnitaryMeasure ι) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum Finset.univ fun x _ =>
      integrable_finsetSum Finset.univ fun y _ => hint_prod x y
  rw [htr]
  exact (Complex.reCLM.integral_comp_comm hint_tr).symm

/-- **Lemma `lma:statedesign`**: for an `ε`-approximate state `2`-design `E` on `n` qubits and any
subsystem `S`, the expected purity of `Tr_{Sᶜ}(|ψ_i⟩⟨ψ_i|)` exceeds the Haar expectation by at most
`ε`. -/
theorem expect_frobNormSq_reducedState_le_of_approxStateDesign {n : ℕ} {E : StateEnsemble n}
    {ε : ℝ} (hE : IsApproxStateDesign E 2 ε) (S : Finset (Fin n)) :
    E.expectReal (fun ψ => frobNormSq (reducedState S (Cslib.Quantum.pureState ψ))) ≤
      (∫ U, frobNormSq (reducedState S (Cslib.Quantum.pureState (haarState n U)))
        ∂(haarUnitaryMeasure (Fin n → Bool))) + ε := by
  have h1 : E.expectReal (fun ψ => frobNormSq (reducedState S (Cslib.Quantum.pureState ψ))) =
      (E.moment 2 * swapOp S).trace.re := by
    unfold StateEnsemble.expectReal StateEnsemble.moment StateEnsemble.expectMatrix
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, frobNormSq_reducedState_eq_re_trace_swapOp,
      tensorPowMatrix_two]
    have hH : (Cslib.Quantum.pureState (E.state i))ᴴ = Cslib.Quantum.pureState (E.state i) :=
      (Cslib.Quantum.posSemidef_pureState _).isHermitian.eq
    rw [hH]
  have h2 : (∫ U, frobNormSq (reducedState S (Cslib.Quantum.pureState (haarState n U)))
        ∂(haarUnitaryMeasure (Fin n → Bool))) =
      (haarStateMoment n 2 * swapOp S).trace.re := by
    have hrew : haarStateMoment n 2 =
        Matrix.of fun x y => ∫ U,
          tensorPowMatrix 2 (Cslib.Quantum.pureState (haarState n U)) x y
          ∂(haarUnitaryMeasure (Fin n → Bool)) := rfl
    rw [hrew, re_trace_mul_entrywise_integral
      (fun U => tensorPowMatrix 2 (Cslib.Quantum.pureState (haarState n U)))
      (continuous_tensorPow_pureState_entry n 2) (swapOp S)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [frobNormSq_reducedState_eq_re_trace_swapOp, tensorPowMatrix_two]
    have hH : (Cslib.Quantum.pureState (haarState n U))ᴴ =
        Cslib.Quantum.pureState (haarState n U) :=
      (Cslib.Quantum.posSemidef_pureState _).isHermitian.eq
    rw [hH]
  have hdiff : (E.moment 2 * swapOp S).trace.re - (haarStateMoment n 2 * swapOp S).trace.re =
      ((swapOp S)ᴴ * (E.moment 2 - haarStateMoment n 2)).trace.re := by
    rw [(isHermitian_swapOp S).eq, Matrix.trace_mul_comm (swapOp S), Matrix.sub_mul,
      Matrix.trace_sub, Complex.sub_re]
  have hub := Matrix.re_trace_conjTranspose_mul_le_traceNorm
    (E.moment 2 - haarStateMoment n 2) (swapOp S) (swapOp_mem_unitaryGroup S)
  have hdesign : (E.moment 2 - haarStateMoment n 2).traceNorm ≤ ε := hE
  rw [h1, h2]
  linarith

/-- **Lemma `lma:approxdesign`**: for an `ε`-approximate unitary `2`-design `E` on `n` qubits, any
subsystem `S`, and any two unit `n`-qubit states `v, w`, the expected squared Frobenius norm of
`Tr_{Sᶜ}(U_i |v⟩⟨w| U_i†)` exceeds the Haar expectation by at most `ε`. -/
theorem expect_frobNormSq_reducedState_ketBra_le_of_approxUnitaryDesign {n : ℕ}
    {E : UnitaryEnsemble n} {ε : ℝ} (hE : IsApproxUnitaryDesign E 2 ε) (S : Finset (Fin n))
    {v w : Cslib.Quantum.Qubits n} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    E.expectReal (fun U =>
        frobNormSq (reducedState S ((U : Matrix _ _ ℂ) * ketBra v w * (U : Matrix _ _ ℂ)ᴴ))) ≤
      (∫ U, frobNormSq (reducedState S ((U : Matrix _ _ ℂ) * ketBra v w * (U : Matrix _ _ ℂ)ᴴ))
        ∂(haarUnitaryMeasure (Fin n → Bool))) + ε := by
  let ρ : Matrix (Fin 2 → Fin n → Bool) (Fin 2 → Fin n → Bool) ℂ :=
    tensorTwo (ketBra w v) (ketBra v w)
  have hρ_norm : ρ.traceNorm ≤ 1 := by
    dsimp only [ρ]
    rw [traceNorm_tensorTwo, traceNorm_ketBra, traceNorm_ketBra, hv, hw]
    norm_num
  have hchan : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      frobNormSq (reducedState S ((U : Matrix _ _ ℂ) * ketBra v w * (U : Matrix _ _ ℂ)ᴴ)) =
        (tensorPowMatrix 2 (U : Matrix _ _ ℂ) * ρ * (tensorPowMatrix 2 (U : Matrix _ _ ℂ))ᴴ *
          swapOp S).trace.re := fun U => by
    rw [frobNormSq_reducedState_eq_re_trace_swapOp]
    have hadj : ((U : Matrix _ _ ℂ) * ketBra v w * (U : Matrix _ _ ℂ)ᴴ)ᴴ =
        (U : Matrix _ _ ℂ) * ketBra w v * (U : Matrix _ _ ℂ)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ketBra_conjTranspose,
        Matrix.mul_assoc]
    rw [hadj, ← tensorPowMatrix_two_mul_tensorTwo_mul_conj]
  have h1 : E.expectReal (fun U =>
        frobNormSq (reducedState S ((U : Matrix _ _ ℂ) * ketBra v w * (U : Matrix _ _ ℂ)ᴴ))) =
      (E.momentChannel 2 ρ * swapOp S).trace.re := by
    unfold UnitaryEnsemble.expectReal UnitaryEnsemble.momentChannel UnitaryEnsemble.expectMatrix
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hchan]
  have h2 : (∫ U, frobNormSq (reducedState S
          ((U : Matrix _ _ ℂ) * ketBra v w * (U : Matrix _ _ ℂ)ᴴ))
        ∂(haarUnitaryMeasure (Fin n → Bool))) =
      (haarUnitaryChannel n 2 ρ * swapOp S).trace.re := by
    let F : Matrix.unitaryGroup (Fin n → Bool) ℂ →
        Matrix (Fin 2 → Fin n → Bool) (Fin 2 → Fin n → Bool) ℂ := fun U =>
      tensorPowMatrix 2 (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
        (tensorPowMatrix 2 (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ
    have hrew : haarUnitaryChannel n 2 ρ =
        Matrix.of fun x y => ∫ U, F U x y ∂(haarUnitaryMeasure (Fin n → Bool)) := rfl
    have htr := re_trace_mul_entrywise_integral F
      (continuous_haarUnitaryChannel_entry n 2 ρ) (swapOp S)
    rw [hrew, htr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    exact hchan U
  have hdiff : (E.momentChannel 2 ρ * swapOp S).trace.re -
      (haarUnitaryChannel n 2 ρ * swapOp S).trace.re =
      ((swapOp S)ᴴ * (E.momentChannel 2 ρ - haarUnitaryChannel n 2 ρ)).trace.re := by
    rw [(isHermitian_swapOp S).eq, Matrix.trace_mul_comm (swapOp S), Matrix.sub_mul,
      Matrix.trace_sub, Complex.sub_re]
  have hub := Matrix.re_trace_conjTranspose_mul_le_traceNorm
    (E.momentChannel 2 ρ - haarUnitaryChannel n 2 ρ) (swapOp S) (swapOp_mem_unitaryGroup S)
  have hdesign := hE ρ hρ_norm
  rw [h1, h2]
  linarith

/-! ### Layered `QNC` circuits, 1D locality, hybrid circuits, and pseudorandom primitives -/

/-- A single parallel layer of disjoint quantum gates of fan-in at most `2` on `m` qubits. -/
structure QGateLayer (m : ℕ) where
  /-- The placed gates applied in parallel in this layer. -/
  gates : List (Cslib.Quantum.PlacedGate m)
  /-- Bounded fan-in at most `2`. -/
  arity_le_two : ∀ g ∈ gates, g.arity ≤ 2
  /-- Distinct gates in a layer act on disjoint sets of qubits. -/
  disjoint_wires : gates.Pairwise fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j

/-- A **layered bounded-fan-in `QNC` circuit** of depth `d` on `m` qubits. -/
abbrev LayeredQNC (m d : ℕ) := Fin d → QGateLayer m

/-- Flatten a layered `QNC` circuit into a `Cslib.Quantum.Circuit m`. -/
def LayeredQNC.toCircuit {m d : ℕ} (C : LayeredQNC m d) : Cslib.Quantum.Circuit m :=
  (List.finRange d).flatMap fun l => (C l).gates

/-- The total unitary matrix `U_C` of a layered `QNC` circuit. -/
noncomputable def LayeredQNC.unitary {m d : ℕ} (C : LayeredQNC m d) :
    Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  Cslib.Quantum.Circuit.matrix C.toCircuit

/-- A depth-0 layered `QNC` circuit flattens to the empty circuit. -/
@[simp] theorem LayeredQNC.toCircuit_zero {m : ℕ} (C : LayeredQNC m 0) :
    C.toCircuit = [] := by
  simp [LayeredQNC.toCircuit]

/-- A depth-`(d + 1)` layered `QNC` circuit flattens to its first `d` layers and layer `d`. -/
theorem LayeredQNC.toCircuit_succ {m d : ℕ} (C : LayeredQNC m (d + 1)) :
    C.toCircuit =
      (LayeredQNC.toCircuit (fun l : Fin d => C l.castSucc)) ++ (C (Fin.last d)).gates := by
  simp [LayeredQNC.toCircuit, List.finRange_succ_last, List.flatMap_append, List.flatMap_map]

/-- The unitary of a layered `QNC` circuit equals the matrix of `C.toCircuit`. -/
theorem LayeredQNC.unitary_eq {m d : ℕ} (C : LayeredQNC m d) :
    C.unitary = Cslib.Quantum.Circuit.matrix C.toCircuit := by
  rfl

/-- A depth-0 layered `QNC` circuit has identity unitary. -/
@[simp] theorem LayeredQNC.unitary_zero {m : ℕ} (C : LayeredQNC m 0) :
    C.unitary = 1 := by
  simp [LayeredQNC.unitary, LayeredQNC.toCircuit_zero]

/-- A layered `QNC` circuit is **1-dimensional geometrically local** if every gate acts only on
qubits at distance at most `1` on the line `0, 1, …, m - 1`. -/
def LayeredQNC.IsLocal1D {m d : ℕ} (C : LayeredQNC m d) : Prop :=
  ∀ l : Fin d, ∀ g ∈ (C l).gates, ∀ i j,
    Int.natAbs ((g.wires i : ℤ) - (g.wires j : ℤ)) ≤ 1

/-- Characterization of `LayeredQNC.IsLocal1D`. -/
theorem LayeredQNC.isLocal1D_iff {m d : ℕ} (C : LayeredQNC m d) :
    C.IsLocal1D ↔ ∀ l : Fin d, ∀ g ∈ (C l).gates, ∀ i j,
      Int.natAbs ((g.wires i : ℤ) - (g.wires j : ℤ)) ≤ 1 := by
  rfl

/-- Embed an input density matrix on register `I` tensored with an ancilla density matrix on `Iᶜ`
into the full `m`-qubit register. -/
def embedInputAncilla {m : ℕ} (I : Finset (Fin m))
    (ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ)
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Matrix.reindex (qubitSplitEquiv I).symm (qubitSplitEquiv I).symm (ρ_in ⊗ₖ ρ_anc)

/-- Entrywise formula for `embedInputAncilla`. -/
theorem embedInputAncilla_apply {m : ℕ} (I : Finset (Fin m))
    (ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ)
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
    (x y : Fin m → Bool) :
    embedInputAncilla I ρ_in ρ_anc x y =
      ρ_in (qubitSplitEquiv I x).1 (qubitSplitEquiv I y).1 *
        ρ_anc (qubitSplitEquiv I x).2 (qubitSplitEquiv I y).2 := by
  rfl

/-- Embedding a product of density matrices produces a density matrix. -/
theorem isDensityMatrix_embedInputAncilla {m : ℕ} (I : Finset (Fin m))
    {ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ}
    {ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ}
    (h_in : Cslib.Quantum.IsDensityMatrix ρ_in)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) :
    Cslib.Quantum.IsDensityMatrix (embedInputAncilla I ρ_in ρ_anc) := by
  let RA := CFC.sqrt ρ_in
  let RB := CFC.sqrt ρ_anc
  have hRA_h : RAᴴ = RA := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hRB_h : RBᴴ = RB := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hkron : (ρ_in ⊗ₖ ρ_anc).PosSemidef := by
    have hfac : (RA ⊗ₖ RB)ᴴ * (RA ⊗ₖ RB) = ρ_in ⊗ₖ ρ_anc := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hRA_h, hRB_h,
        CFC.sqrt_mul_sqrt_self _ h_in.posSemidef.nonneg,
        CFC.sqrt_mul_sqrt_self _ h_anc.posSemidef.nonneg]
    rw [← hfac]
    exact posSemidef_conjTranspose_mul_self (RA ⊗ₖ RB)
  refine ⟨hkron.submatrix _, ?_⟩
  rw [embedInputAncilla, trace_reindex, Matrix.trace_kronecker,
    h_in.trace_eq_one, h_anc.trace_eq_one, mul_one]

/-- Output state on subsystem `O` after running `C` on input `ρ_in` (on `I`) and ancilla `ρ_anc`
(on `Iᶜ`). -/
noncomputable def qncOutputState {m d : ℕ} (C : LayeredQNC m d) (I O : Finset (Fin m))
    (ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ)
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ) :
    Matrix ({i : Fin m // i ∈ O} → Bool) ({i : Fin m // i ∈ O} → Bool) ℂ :=
  reducedState O ((C.unitary : Matrix _ _ ℂ) * embedInputAncilla I ρ_in ρ_anc *
    (C.unitary : Matrix _ _ ℂ)ᴴ)

/-- Formula for `qncOutputState`. -/
theorem qncOutputState_eq {m d : ℕ} (C : LayeredQNC m d) (I O : Finset (Fin m))
    (ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ)
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ) :
    qncOutputState C I O ρ_in ρ_anc =
      reducedState O ((C.unitary : Matrix _ _ ℂ) * embedInputAncilla I ρ_in ρ_anc *
        (C.unitary : Matrix _ _ ℂ)ᴴ) := by
  rfl

/-- Output probability distribution on `O` obtained by computational-basis measurement after running
`C`. -/
noncomputable def qncOutputDist {m d : ℕ} (C : LayeredQNC m d) (I O : Finset (Fin m))
    (ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ)
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
    (h_in : Cslib.Quantum.IsDensityMatrix ρ_in)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) :
    PMF ({i : Fin m // i ∈ O} → Bool) :=
  Cslib.Quantum.POVM.basis.measureDensity (qncOutputState C I O ρ_in ρ_anc)
    (isDensityMatrix_reducedState O
      ((isDensityMatrix_embedInputAncilla I h_in h_anc).conj_unitary C.unitary.2))

/-- Formula for `qncOutputDist`. -/
theorem qncOutputDist_eq {m d : ℕ} (C : LayeredQNC m d) (I O : Finset (Fin m))
    (ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ)
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
    (h_in : Cslib.Quantum.IsDensityMatrix ρ_in)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) :
    qncOutputDist C I O ρ_in ρ_anc h_in h_anc =
      Cslib.Quantum.POVM.basis.measureDensity (qncOutputState C I O ρ_in ρ_anc)
        ((qncOutputState_eq C I O ρ_in ρ_anc).symm ▸
          isDensityMatrix_reducedState O
            ((isDensityMatrix_embedInputAncilla I h_in h_anc).conj_unitary C.unitary.2)) := by
  rfl

/-- Full `m`-qubit computational-basis measurement distribution after running `C`. -/
noncomputable def qncFullOutputDist {m d : ℕ} (C : LayeredQNC m d) (I : Finset (Fin m))
    (ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ)
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
    (h_in : Cslib.Quantum.IsDensityMatrix ρ_in)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) :
    PMF (Fin m → Bool) :=
  Cslib.Quantum.POVM.basis.measureDensity
    ((C.unitary : Matrix _ _ ℂ) * embedInputAncilla I ρ_in ρ_anc * (C.unitary : Matrix _ _ ℂ)ᴴ)
    ((isDensityMatrix_embedInputAncilla I h_in h_anc).conj_unitary C.unitary.2)

/-- Formula for `qncFullOutputDist`. -/
theorem qncFullOutputDist_eq {m d : ℕ} (C : LayeredQNC m d) (I : Finset (Fin m))
    (ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ)
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
    (h_in : Cslib.Quantum.IsDensityMatrix ρ_in)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) :
    qncFullOutputDist C I ρ_in ρ_anc h_in h_anc =
      Cslib.Quantum.POVM.basis.measureDensity
        ((C.unitary : Matrix _ _ ℂ) * embedInputAncilla I ρ_in ρ_anc * (C.unitary : Matrix _ _ ℂ)ᴴ)
        ((isDensityMatrix_embedInputAncilla I h_in h_anc).conj_unitary C.unitary.2) := by
  rfl

/-- A **hybrid circuit `F ∘ C`** (Definition in §2): a layered quantum circuit `C` followed by
full computational-basis measurement and a classical unbounded-fan-in Boolean circuit `F`. -/
structure HybridCircuit (m dQ : ℕ) where
  /-- Quantum pre-processing circuit. -/
  quantum : LayeredQNC m dQ
  /-- Input qubit register (the complement holds the ancillae). -/
  inputReg : Finset (Fin m)
  /-- Ancilla initial density matrix on `inputRegᶜ`. -/
  ancillaState : Matrix ({i : Fin m // i ∉ inputReg} → Bool)
    ({i : Fin m // i ∉ inputReg} → Bool) ℂ
  /-- Proof that `ancillaState` is a valid density matrix. -/
  ancilla_isDensity : Cslib.Quantum.IsDensityMatrix ancillaState
  /-- Classical Boolean post-processing circuit (`AC`). -/
  classical : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature m 1

/-- Evaluate the Boolean post-processing circuit of a hybrid circuit on an `m`-bit string. -/
def HybridCircuit.evalClassical {m dQ : ℕ} (H : HybridCircuit m dQ) (x : Fin m → Bool) : Bool :=
  H.classical.eval Cslib.Circuits.Boolean.Unbounded.interpretation x 0

/-- Output distribution `F(C(ρ))` of a hybrid circuit on input density matrix `ρ`. -/
noncomputable def HybridCircuit.outputDist {m dQ : ℕ} (H : HybridCircuit m dQ)
    (ρ : Matrix ({i : Fin m // i ∈ H.inputReg} → Bool)
      ({i : Fin m // i ∈ H.inputReg} → Bool) ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) : PMF Bool :=
  (qncFullOutputDist H.quantum H.inputReg ρ H.ancillaState hρ H.ancilla_isDensity).map
    H.evalClassical

/-- Total variation distance `|D₁ - D₂|₁ = ½ ∑ₓ |D₁(x) - D₂(x)|` between two `PMF`s on a finite
type. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |(p a).toReal - (q a).toReal|

/-- Formula for `tvDist`. -/
theorem tvDist_eq_half_sum_abs {α : Type*} [Fintype α] (p q : PMF α) :
    tvDist p q = (1 / 2 : ℝ) * ∑ a : α, |(p a).toReal - (q a).toReal| := by
  rfl

/-- `tvDist` is nonnegative. -/
theorem tvDist_nonneg {α : Type*} [Fintype α] (p q : PMF α) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Total variation distance between two computational-basis measurements is bounded by trace
distance (`½ ‖ρ - σ‖₁`). -/
theorem tvDist_measureDensity_le_traceDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    tvDist (Cslib.Quantum.POVM.basis.measureDensity ρ hρ)
        (Cslib.Quantum.POVM.basis.measureDensity σ hσ) ≤
      Cslib.Quantum.traceDistance ρ σ := by
  have h := Cslib.Quantum.POVM.basis.half_sum_abs_densityProb_sub_le_traceDistance ρ σ
  unfold tvDist
  refine le_trans ?_ h
  refine le_of_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Cslib.Quantum.POVM.measureDensity_apply, Cslib.Quantum.POVM.measureDensity_apply,
    ENNReal.toReal_ofReal (Cslib.Quantum.POVM.basis.densityProb_nonneg hρ.posSemidef a),
    ENNReal.toReal_ofReal (Cslib.Quantum.POVM.basis.densityProb_nonneg hσ.posSemidef a)]

/-- Data-processing inequality for `tvDist` under deterministic classical post-processing. -/
theorem tvDist_map_le {α β : Type*} [Fintype α] [Fintype β]
    (p q : PMF α) (f : α → β) :
    tvDist (p.map f) (q.map f) ≤ tvDist p q := by
  classical
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hmap (r : PMF α) (b : β) :
      ((r.map f) b).toReal = ∑ a ∈ Finset.univ.filter (fun a => f a = b), (r a).toReal := by
    rw [PMF.map_apply, tsum_fintype, ← Finset.sum_filter]
    rw [ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top r a)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp [eq_comm]
  calc
    ∑ b : β, |((p.map f) b).toReal - ((q.map f) b).toReal|
        = ∑ b : β, |∑ a ∈ Finset.univ.filter (fun a => f a = b),
            ((p a).toReal - (q a).toReal)| := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hmap p b, hmap q b, ← Finset.sum_sub_distrib]
    _ ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b),
          |(p a).toReal - (q a).toReal| :=
      Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, |(p a).toReal - (q a).toReal| :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- A general quantum distinguishing channel mapping `t`-copy `n`-qubit states to a finite classical
output distribution (modeling any circuit `C ∈ 𝒞` in §2). -/
structure QuantumDistinguisher (n t : ℕ) where
  /-- Classical outcome type of the distinguisher. -/
  Out : Type
  /-- Finiteness of the outcome type. -/
  [fintypeOut : Fintype Out]
  /-- Decidable equality on outcomes. -/
  [decEqOut : DecidableEq Out]
  /-- Action of the distinguisher on any `t`-copy `n`-qubit density matrix. -/
  run : (ρ : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ) →
    Cslib.Quantum.IsDensityMatrix ρ → PMF Out

instance QuantumDistinguisher.instFintypeOut {n t : ℕ} (D : QuantumDistinguisher n t) :
    Fintype D.Out :=
  D.fintypeOut

instance QuantumDistinguisher.instDecidableEqOut {n t : ℕ} (D : QuantumDistinguisher n t) :
    DecidableEq D.Out :=
  D.decEqOut

/-- Expectation of a state ensemble's `t`-copy density matrix is a density matrix. -/
theorem isDensityMatrix_moment {n : ℕ} (E : StateEnsemble n) (t : ℕ) :
    Cslib.Quantum.IsDensityMatrix (E.moment t) := by
  refine ⟨?_, ?_⟩
  · unfold StateEnsemble.moment StateEnsemble.expectMatrix
    refine Matrix.posSemidef_sum Finset.univ fun i _ => ?_
    have hsmul : ((E.weight i).toReal : ℂ) •
        tensorPowMatrix t (Cslib.Quantum.pureState (E.state i)) =
        (E.weight i).toReal • Cslib.Quantum.pureState (tensorPowState t (E.state i)) := by
      rw [pureState_tensorPowState]; rfl
    rw [hsmul]
    exact (Cslib.Quantum.posSemidef_pureState _).smul ENNReal.toReal_nonneg
  · unfold StateEnsemble.moment StateEnsemble.expectMatrix
    rw [Matrix.trace_sum]
    have hterm : ∀ i : E.Index,
        (((E.weight i).toReal : ℂ) •
          tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))).trace =
          ((E.weight i).toReal : ℂ) := fun i => by
      rw [Matrix.trace_smul, ← pureState_tensorPowState, Cslib.Quantum.trace_pureState]
      have hnorm : ‖tensorPowState t (E.state i)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [tensorPowState_apply, norm_prod, ← Finset.prod_pow]
        rw [← Fintype.prod_sum fun (_ : Fin t) (y : Fin n → Bool) =>
          ‖(E.state i).ofLp y‖ ^ 2]
        refine Finset.prod_eq_one fun _ _ => ?_
        rw [← EuclideanSpace.norm_sq_eq, E.norm_eq_one i, one_pow]
      rw [hnorm]
      simp only [Complex.ofReal_one, smul_eq_mul, mul_one]
    simp_rw [hterm]
    have hsum : ∑ i : E.Index, (E.weight i).toReal = 1 := by
      have h := E.weight.tsum_coe
      rw [tsum_fintype] at h
      have h' := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top E.weight i), ENNReal.toReal_one] at h'
    exact_mod_cast hsum

/-- `haarStateMoment n t` is a density matrix. -/
theorem isDensityMatrix_haarStateMoment (n t : ℕ) :
    Cslib.Quantum.IsDensityMatrix (haarStateMoment n t) := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  have hint : ∀ a b, Integrable
      (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) a b)
      (haarUnitaryMeasure (Fin n → Bool)) := fun a b =>
    (continuous_tensorPow_pureState_entry n t a b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext a b
      rw [conjTranspose_apply]
      change Complex.conjCLE
          (∫ U, tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) b a
            ∂(haarUnitaryMeasure (Fin n → Bool))) =
        ∫ U, tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) a b
          ∂(haarUnitaryMeasure (Fin n → Bool))
      rw [← ContinuousLinearEquiv.integral_comp_comm Complex.conjCLE]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      have hH := (Cslib.Quantum.posSemidef_pureState (tensorPowState t (haarState n U))).isHermitian
      rw [pureState_tensorPowState] at hH
      exact congrArg (fun M => M a b) hH.eq
    · have hint_quad : ∀ a b, Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          star (x a) * (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) a b * x b))
          (haarUnitaryMeasure (Fin n → Bool)) := fun a b =>
        ((hint a b).mul_const (x b)).const_mul (star (x a))
      have hqf : star x ⬝ᵥ (haarStateMoment n t *ᵥ x) =
          ∫ U, star x ⬝ᵥ (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) *ᵥ x)
            ∂(haarUnitaryMeasure (Fin n → Bool)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        trans (∑ a, ∫ U, (∑ b, star (x a) *
            (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) a b * x b))
            ∂(haarUnitaryMeasure (Fin n → Bool)))
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finsetSum Finset.univ fun b _ => hint_quad a b]
          refine Finset.sum_congr rfl fun b _ => ?_
          change star (x a) * ((∫ U, _ ∂_) * x b) = _
          rw [← integral_mul_const (x b), ← integral_const_mul (star (x a))]
        · rw [← integral_finsetSum Finset.univ fun a _ =>
            integrable_finsetSum Finset.univ fun b _ => hint_quad a b]
      have hint_all : Integrable
          (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            star x ⬝ᵥ (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) *ᵥ x))
          (haarUnitaryMeasure (Fin n → Bool)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        exact integrable_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun b _ => hint_quad a b
      have hpos : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
          0 ≤ star x ⬝ᵥ (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) *ᵥ x) := by
        intro U
        rw [← pureState_tensorPowState]
        exact (Cslib.Quantum.posSemidef_pureState _).dotProduct_mulVec_nonneg x
      rw [hqf, Complex.nonneg_iff]
      constructor
      · rw [show (∫ U, star x ⬝ᵥ
            (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) *ᵥ x)
            ∂(haarUnitaryMeasure (Fin n → Bool))).re =
            ∫ U, (star x ⬝ᵥ
              (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) *ᵥ x)).re
              ∂(haarUnitaryMeasure (Fin n → Bool)) from
          (Complex.reCLM.integral_comp_comm hint_all).symm]
        exact integral_nonneg fun U => (Complex.nonneg_iff.mp (hpos U)).1
      · rw [show (∫ U, star x ⬝ᵥ
            (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) *ᵥ x)
            ∂(haarUnitaryMeasure (Fin n → Bool))).im =
            ∫ U, (star x ⬝ᵥ
              (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) *ᵥ x)).im
              ∂(haarUnitaryMeasure (Fin n → Bool)) from
          (Complex.imCLM.integral_comp_comm hint_all).symm]
        have hzero : ∀ U, (star x ⬝ᵥ
            (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) *ᵥ x)).im = 0 :=
          fun U => (Complex.nonneg_iff.mp (hpos U)).2.symm
        simp [hzero]
  · have htr : (haarStateMoment n t).trace =
        ∫ U, (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))).trace
          ∂(haarUnitaryMeasure (Fin n → Bool)) := by
      simp only [Matrix.trace, diag_apply]
      exact (integral_finsetSum Finset.univ fun x _ => hint x x).symm
    rw [htr]
    have hone : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
        (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))).trace = 1 := fun U => by
      rw [← pureState_tensorPowState, Cslib.Quantum.trace_pureState]
      have hnorm : ‖tensorPowState t (haarState n U)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [tensorPowState_apply, norm_prod, ← Finset.prod_pow]
        rw [← Fintype.prod_sum fun (_ : Fin t) (y : Fin n → Bool) =>
          ‖(haarState n U).ofLp y‖ ^ 2]
        refine Finset.prod_eq_one fun _ _ => ?_
        rw [← EuclideanSpace.norm_sq_eq, norm_haarState, one_pow]
      rw [hnorm]
      simp only [Complex.ofReal_one]
    simp [hone]

/-- **Pseudorandom State Ensemble (PRS)** (Definition in §2). -/
def IsPRS (E : (n : ℕ) → StateEnsemble n)
    (𝒞 : (n t : ℕ) → Set (QuantumDistinguisher n t)) : Prop :=
  ∀ (t : ℕ → ℕ), Cslib.PolynomiallyBounded t →
    ∀ (C : (n : ℕ) → QuantumDistinguisher n (t n)), (∀ n, C n ∈ 𝒞 n (t n)) →
      Cslib.Crypto.Negligible fun n =>
        ⟨tvDist
            ((C n).run ((E n).moment (t n)) (isDensityMatrix_moment (E n) (t n)))
            ((C n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))),
          tvDist_nonneg _ _⟩

/-- Characterization of `IsPRS`. -/
theorem isPRS_iff (E : (n : ℕ) → StateEnsemble n)
    (𝒞 : (n t : ℕ) → Set (QuantumDistinguisher n t)) :
    IsPRS E 𝒞 ↔
      ∀ (t : ℕ → ℕ), Cslib.PolynomiallyBounded t →
        ∀ (C : (n : ℕ) → QuantumDistinguisher n (t n)), (∀ n, C n ∈ 𝒞 n (t n)) →
          Cslib.Crypto.Negligible fun n =>
            ⟨tvDist
                ((C n).run ((E n).moment (t n)) (isDensityMatrix_moment (E n) (t n)))
                ((C n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))),
              tvDist_nonneg _ _⟩ :=
  Iff.rfl

/-- **Pseudoentanglement** (Definition in §2). -/
def DemonstratesPseudoentanglement (E₁ E₂ : (n : ℕ) → StateEnsemble n)
    (𝒞 : (n t : ℕ) → Set (QuantumDistinguisher n t))
    (S : (n : ℕ) → Finset (Fin n)) (low high : ℕ → ℝ) : Prop :=
  (∀ (t : ℕ → ℕ), Cslib.PolynomiallyBounded t →
    ∀ (C : (n : ℕ) → QuantumDistinguisher n (t n)), (∀ n, C n ∈ 𝒞 n (t n)) →
      Cslib.Crypto.Negligible fun n =>
        ⟨tvDist
            ((C n).run ((E₁ n).moment (t n)) (isDensityMatrix_moment (E₁ n) (t n)))
            ((C n).run ((E₂ n).moment (t n)) (isDensityMatrix_moment (E₂ n) (t n))),
          tvDist_nonneg _ _⟩) ∧
  (∀ n, (E₁ n).expectReal (fun ψ => vonNeumannEntropy (reducedState (S n)
      (Cslib.Quantum.pureState ψ))) ≤ low n) ∧
  (∀ n, high n ≤ (E₂ n).expectReal (fun ψ => vonNeumannEntropy (reducedState (S n)
      (Cslib.Quantum.pureState ψ))))

/-- Characterization of `DemonstratesPseudoentanglement`. -/
theorem demonstratesPseudoentanglement_iff (E₁ E₂ : (n : ℕ) → StateEnsemble n)
    (𝒞 : (n t : ℕ) → Set (QuantumDistinguisher n t))
    (S : (n : ℕ) → Finset (Fin n)) (low high : ℕ → ℝ) :
    DemonstratesPseudoentanglement E₁ E₂ 𝒞 S low high ↔
      (∀ (t : ℕ → ℕ), Cslib.PolynomiallyBounded t →
        ∀ (C : (n : ℕ) → QuantumDistinguisher n (t n)), (∀ n, C n ∈ 𝒞 n (t n)) →
          Cslib.Crypto.Negligible fun n =>
            ⟨tvDist
                ((C n).run ((E₁ n).moment (t n)) (isDensityMatrix_moment (E₁ n) (t n)))
                ((C n).run ((E₂ n).moment (t n)) (isDensityMatrix_moment (E₂ n) (t n))),
              tvDist_nonneg _ _⟩) ∧
      (∀ n, (E₁ n).expectReal (fun ψ => vonNeumannEntropy (reducedState (S n)
          (Cslib.Quantum.pureState ψ))) ≤ low n) ∧
      (∀ n, high n ≤ (E₂ n).expectReal (fun ψ => vonNeumannEntropy (reducedState (S n)
          (Cslib.Quantum.pureState ψ)))) :=
  Iff.rfl

/-- A **parallel-query (non-adaptive) unitary distinguisher** (Definition `def:PRU`). -/
structure ParallelOracleDistinguisher (n t : ℕ) where
  /-- Classical outcome type. -/
  Out : Type
  /-- Finiteness of outcome type. -/
  [fintypeOut : Fintype Out]
  /-- Decidable equality on outcomes. -/
  [decEqOut : DecidableEq Out]
  /-- Output probability distribution on a given `n`-qubit oracle unitary `U`. -/
  runOracle : Matrix.unitaryGroup (Fin n → Bool) ℂ → PMF Out

instance ParallelOracleDistinguisher.instFintypeOut {n t : ℕ}
    (D : ParallelOracleDistinguisher n t) : Fintype D.Out :=
  D.fintypeOut

instance ParallelOracleDistinguisher.instDecidableEqOut {n t : ℕ}
    (D : ParallelOracleDistinguisher n t) : DecidableEq D.Out :=
  D.decEqOut

/-- **Parallel-query (non-adaptive) Pseudorandom Unitary Ensemble (PRU)** (Definition `def:PRU`). -/
def IsParallelQueryPRU (E : (n : ℕ) → UnitaryEnsemble n)
    (𝒞 : (n t : ℕ) → Set (ParallelOracleDistinguisher n t)) : Prop :=
  ∀ (t : ℕ → ℕ), Cslib.PolynomiallyBounded t →
    ∀ (C : (n : ℕ) → ParallelOracleDistinguisher n (t n)), (∀ n, C n ∈ 𝒞 n (t n)) →
      Cslib.Crypto.Negligible fun n =>
        ⟨(1 / 2 : ℝ) * ∑ y : (C n).Out,
            |((E n).expectReal fun U => (((C n).runOracle U) y).toReal) -
              (∫ U, (((C n).runOracle U) y).toReal ∂(haarUnitaryMeasure (Fin n → Bool)))|,
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)⟩

/-- Characterization of `IsParallelQueryPRU`. -/
theorem isParallelQueryPRU_iff (E : (n : ℕ) → UnitaryEnsemble n)
    (𝒞 : (n t : ℕ) → Set (ParallelOracleDistinguisher n t)) :
    IsParallelQueryPRU E 𝒞 ↔
      ∀ (t : ℕ → ℕ), Cslib.PolynomiallyBounded t →
        ∀ (C : (n : ℕ) → ParallelOracleDistinguisher n (t n)), (∀ n, C n ∈ 𝒞 n (t n)) →
          Cslib.Crypto.Negligible fun n =>
            ⟨(1 / 2 : ℝ) * ∑ y : (C n).Out,
                |((E n).expectReal fun U => (((C n).runOracle U) y).toReal) -
                  (∫ U, (((C n).runOracle U) y).toReal ∂(haarUnitaryMeasure (Fin n → Bool)))|,
              mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)⟩ :=
  Iff.rfl

/-- The state ensemble of computational basis states `|G(x)⟩` for uniform `x ∈ {0, 1}^ℓ`. -/
noncomputable def prgStateEnsemble {ℓ n : ℕ} (G : (Fin ℓ → Bool) → (Fin n → Bool)) :
    StateEnsemble n :=
  StateEnsemble.uniform (fun x => Cslib.Quantum.ket (G x)) (fun x => Cslib.Quantum.norm_ket (G x))

/-- The uniform computational basis state ensemble `|x⟩` for uniform `x ∈ {0, 1}^n`. -/
noncomputable def uniformBasisEnsemble (n : ℕ) : StateEnsemble n :=
  StateEnsemble.uniform (fun x => Cslib.Quantum.ket x) (fun x => Cslib.Quantum.norm_ket x)

/-- **`t`-copy Pseudorandom Generator (PRG)** (Definition in §2) against a circuit class `𝒞`. -/
def IsTCopyPRG (ℓ : ℕ → ℕ) (G : (n : ℕ) → (Fin (ℓ n) → Bool) → (Fin n → Bool))
    (t : ℕ → ℕ) (𝒞 : (n k : ℕ) → Set (QuantumDistinguisher n k)) : Prop :=
  ∀ (C : (n : ℕ) → QuantumDistinguisher n (t n)), (∀ n, C n ∈ 𝒞 n (t n)) →
    Cslib.Crypto.Negligible fun n =>
      ⟨tvDist
          ((C n).run ((prgStateEnsemble (G n)).moment (t n))
            (isDensityMatrix_moment (prgStateEnsemble (G n)) (t n)))
          ((C n).run ((uniformBasisEnsemble n).moment (t n))
            (isDensityMatrix_moment (uniformBasisEnsemble n) (t n))),
        tvDist_nonneg _ _⟩

/-- Characterization of `IsTCopyPRG`. -/
theorem isTCopyPRG_iff (ℓ : ℕ → ℕ) (G : (n : ℕ) → (Fin (ℓ n) → Bool) → (Fin n → Bool))
    (t : ℕ → ℕ) (𝒞 : (n k : ℕ) → Set (QuantumDistinguisher n k)) :
    IsTCopyPRG ℓ G t 𝒞 ↔
      ∀ (C : (n : ℕ) → QuantumDistinguisher n (t n)), (∀ n, C n ∈ 𝒞 n (t n)) →
        Cslib.Crypto.Negligible fun n =>
          ⟨tvDist
              ((C n).run ((prgStateEnsemble (G n)).moment (t n))
                (isDensityMatrix_moment (prgStateEnsemble (G n)) (t n)))
              ((C n).run ((uniformBasisEnsemble n).moment (t n))
                (isDensityMatrix_moment (uniformBasisEnsemble n) (t n))),
            tvDist_nonneg _ _⟩ :=
  Iff.rfl

/-- **Pseudorandom Generator (PRG)** (Definition in §2): a `t`-copy PRG for every `t = poly(n)`. -/
def IsPRG (ℓ : ℕ → ℕ) (G : (n : ℕ) → (Fin (ℓ n) → Bool) → (Fin n → Bool))
    (𝒞 : (n k : ℕ) → Set (QuantumDistinguisher n k)) : Prop :=
  ∀ (t : ℕ → ℕ), Cslib.PolynomiallyBounded t → IsTCopyPRG ℓ G t 𝒞

/-- Characterization of `IsPRG`. -/
theorem isPRG_iff (ℓ : ℕ → ℕ) (G : (n : ℕ) → (Fin (ℓ n) → Bool) → (Fin n → Bool))
    (𝒞 : (n k : ℕ) → Set (QuantumDistinguisher n k)) :
    IsPRG ℓ G 𝒞 ↔ ∀ (t : ℕ → ℕ), Cslib.PolynomiallyBounded t → IsTCopyPRG ℓ G t 𝒞 :=
  Iff.rfl

end Papers.arxiv_2507_18796
