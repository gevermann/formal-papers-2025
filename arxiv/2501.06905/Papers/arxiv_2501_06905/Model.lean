module

/- Source paper attribution (adapted work):
Title: Counting records in a random, non-uniform, permutation
Authors: Boris Pittel
Source: arXiv:2501.06905 (v1), https://arxiv.org/abs/2501.06905
Copyright: Copyright (c) 2025 Boris Pittel
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.Combinatorics.SchwartzJanson
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Marked Random Permutations and Left-to-Right Maxima

Canonical probability model for the random non-uniform permutation $X = X(\bar X)$ obtained from a
permutation $\bar X \in \mathrm{Perm}(\mathrm{Fin}\;n)$ by marking each element independently
with probability $p \in [0, 1]$ and permuting the marked elements uniformly at random, together with
left-to-right maxima counts $\lambda(X) = \lambda_u(X) + \lambda_m(X)$ and combinatorial
quadrant decompositions (`arXiv:2501.06905v1`, Section 2).

## Main declarations

- `Papers.arxiv_2501_06905.MarkedPerm`, `Papers.arxiv_2501_06905.markedPermPMF`,
  `Papers.arxiv_2501_06905.markedPermMeasure`: finite sample space of marked subsets
  $M \subseteq \mathrm{Fin}\;n$ and permutations $\tau \in \mathrm{Perm}(M)$, equipped with the
  exact product-binomial / conditional-uniform probability measure.
- `Papers.arxiv_2501_06905.map_marked_markedPermMeasure`,
  `Papers.arxiv_2501_06905.hasLaw_card_inter_markedPermMeasure`,
  `Papers.arxiv_2501_06905.probReal_markedPermMeasure_eq_sum_uniformMeasure`,
  `Papers.arxiv_2501_06905.integral_ite_notMem_of_erase`,
  `Papers.arxiv_2501_06905.probReal_notMem_and_of_dependsOn_erase`,
  `Papers.arxiv_2501_06905.integral_prod_card_inter_markedPermMeasure`: connections to
  `ProbabilityTheory.setBernoulli`, `Bin(|T|, p)`, and `Equiv.Perm.uniformMeasure`.
- `Papers.arxiv_2501_06905.markedPermApply`, `Papers.arxiv_2501_06905.IsLTRMax`,
  `Papers.arxiv_2501_06905.recordCount`, `Papers.arxiv_2501_06905.unmarkedRecordCount`,
  `Papers.arxiv_2501_06905.markedRecordCount`: resulting random permutation and record counts.
- `Papers.arxiv_2501_06905.expectedRecords`, `Papers.arxiv_2501_06905.expectedUnmarkedRecords`,
  `Papers.arxiv_2501_06905.expectedMarkedRecords`, `Papers.arxiv_2501_06905.maxExpectedRecords`,
  `Papers.arxiv_2501_06905.maxExpectedUnmarkedRecords`,
  `Papers.arxiv_2501_06905.maxExpectedMarkedRecords`: expected and worst-case expected record
  counts.
- `Papers.arxiv_2501_06905.unmarkedRecordEvent`,
  `Papers.arxiv_2501_06905.markedValueRecordEvent`,
  `Papers.arxiv_2501_06905.markedValueRecordAtEvent`, `Papers.arxiv_2501_06905.quadN₁₁`,
  `Papers.arxiv_2501_06905.quadN₁₂`, `Papers.arxiv_2501_06905.quadN₂₁`,
  `Papers.arxiv_2501_06905.quadN₂₂`: record events and quadrant sets $N_{i,j}$.

## Source correspondence

- `main.tex` (`arXiv:2501.06905v1`), Section 2 (lines 89,
  100–118, 320–336).

## Formalization Notes

- None in the definitions and quadrant decompositions themselves; see
  `Papers.arxiv_2501_06905.Errata` for discrepancies in downstream proof derivations.
-/

@[expose] public section

namespace Papers.arxiv_2501_06905

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

section SampleSpace

/-- Sample point for the non-uniform random permutation model on `Fin n`: a marked subset of
positions `marked : Finset (Fin n)` together with a permutation `perm` of those marked
positions. -/
@[ext]
structure MarkedPerm (n : ℕ) where
  /-- Set of marked positions in `Fin n`. -/
  marked : Finset (Fin n)
  /-- Permutation applied to the marked positions. -/
  perm : Equiv.Perm {i : Fin n // i ∈ marked}
  deriving DecidableEq

/-- Equivalence between `MarkedPerm n` and the dependent sum
`Σ M : Finset (Fin n), Equiv.Perm {i : Fin n // i ∈ M}`. -/
def markedPermEquivSigma (n : ℕ) :
    MarkedPerm n ≃ Σ M : Finset (Fin n), Equiv.Perm {i : Fin n // i ∈ M} where
  toFun ω := ⟨ω.marked, ω.perm⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fintype instance on `MarkedPerm n` transported via `markedPermEquivSigma n`. -/
instance instFintypeMarkedPerm (n : ℕ) : Fintype (MarkedPerm n) :=
  Fintype.ofEquiv (Σ M : Finset (Fin n), Equiv.Perm {i : Fin n // i ∈ M})
    (markedPermEquivSigma n).symm

/-- Discrete measurable space on the finite sample space `MarkedPerm n`. -/
instance instMeasurableSpaceMarkedPerm (n : ℕ) : MeasurableSpace (MarkedPerm n) := ⊤

/-- Singleton sets in `MarkedPerm n` are measurable under the discrete σ-algebra. -/
instance instMeasurableSingletonClassMarkedPerm (n : ℕ) :
    MeasurableSingletonClass (MarkedPerm n) :=
  ⟨fun _ ↦ trivial⟩

/-- `MarkedPerm n` is nonempty, witnessed by `⟨∅, 1⟩`. -/
instance instNonemptyMarkedPerm (n : ℕ) : Nonempty (MarkedPerm n) :=
  ⟨⟨∅, 1⟩⟩

/-- Probability mass function on `MarkedPerm n` where each element of `Fin n` is marked
independently with probability `p` and the marked elements are permuted uniformly at random. -/
noncomputable def markedPermPMF (n : ℕ) (p : unitInterval) : PMF (MarkedPerm n) :=
  PMF.ofFintype
    (fun ω : MarkedPerm n ↦
      (unitInterval.toNNReal p : ℝ≥0∞) ^ #ω.marked *
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #ω.marked) /
          (((#ω.marked).factorial : ℕ) : ℝ≥0∞))
    (by
      have hsum_eq :
          ∑ ω : MarkedPerm n,
              ((unitInterval.toNNReal p : ℝ≥0∞) ^ #ω.marked *
                (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #ω.marked) /
                  (((#ω.marked).factorial : ℕ) : ℝ≥0∞)) =
            ∑ x : Σ M : Finset (Fin n), Equiv.Perm {i : Fin n // i ∈ M},
              (unitInterval.toNNReal p : ℝ≥0∞) ^ #x.1 *
                (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #x.1) /
                  (((#x.1).factorial : ℕ) : ℝ≥0∞) :=
        Fintype.sum_equiv (markedPermEquivSigma n) _ _ fun _ ↦ rfl
      rw [hsum_eq, Fintype.sum_sigma]
      have hinner (M : Finset (Fin n)) :
          ∑ _τ : Equiv.Perm {i : Fin n // i ∈ M},
              (unitInterval.toNNReal p : ℝ≥0∞) ^ #M *
                (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #M) /
                  (((#M).factorial : ℕ) : ℝ≥0∞) =
            (unitInterval.toNNReal p : ℝ≥0∞) ^ #M *
              (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul,
          div_eq_mul_inv, ← mul_assoc, mul_comm ((#M).factorial : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (ENNReal.natCast_ne_top _), mul_one]
      simp_rw [hinner]
      have hbinom :
          ∑ M : Finset (Fin n),
              (unitInterval.toNNReal p : ℝ≥0∞) ^ #M *
                (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #M) =
            ∏ _i : Fin n, ((unitInterval.toNNReal p : ℝ≥0∞) +
              (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞)) := by
        have h := Finset.prod_add (fun _ : Fin n ↦ (unitInterval.toNNReal p : ℝ≥0∞))
          (fun _ : Fin n ↦ (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞))
          (Finset.univ : Finset (Fin n))
        rw [Finset.powerset_univ] at h
        rw [h]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [Finset.prod_const, Finset.prod_const, Finset.sdiff_eq_inter_compl,
          Finset.univ_inter, Finset.card_compl, Fintype.card_fin]
      rw [hbinom]
      have hsum1 : (unitInterval.toNNReal p : ℝ≥0∞) +
          (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_add, ← ENNReal.coe_one]
        congr 1
        ext
        simp
      simp [hsum1])

/-- Probability measure on `MarkedPerm n` associated with `markedPermPMF n p`. -/
noncomputable def markedPermMeasure (n : ℕ) (p : unitInterval) : Measure (MarkedPerm n) :=
  (markedPermPMF n p).toMeasure

/-- Definitional unfolding of `Papers.arxiv_2501_06905.markedPermMeasure`. -/
theorem markedPermMeasure_def (n : ℕ) (p : unitInterval) :
    markedPermMeasure n p = (markedPermPMF n p).toMeasure := rfl

/-- `markedPermMeasure n p` is a probability measure. -/
instance instIsProbabilityMeasureMarkedPermMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (markedPermMeasure n p) := by
  rw [markedPermMeasure_def]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- `ℝ≥0∞` singleton mass under `markedPermMeasure n p`. -/
@[simp, grind =]
theorem markedPermMeasure_singleton (n : ℕ) (p : unitInterval) (ω : MarkedPerm n) :
    markedPermMeasure n p {ω} =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ #ω.marked *
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #ω.marked) /
          (((#ω.marked).factorial : ℕ) : ℝ≥0∞) := by
  rw [markedPermMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [markedPermPMF]

private lemma markedPermPMF_eq_ofReal (n : ℕ) (p : unitInterval) (ω : MarkedPerm n) :
    markedPermPMF n p ω =
      ENNReal.ofReal ((p : ℝ) ^ #ω.marked * (1 - (p : ℝ)) ^ (n - #ω.marked) /
        (((#ω.marked).factorial : ℝ))) := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hfac_pos : (0 : ℝ) < ((#ω.marked).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [markedPermPMF, PMF.ofFintype_apply]
  rw [ENNReal.ofReal_div_of_pos hfac_pos, ENNReal.ofReal_mul (pow_nonneg hp0 _),
    ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow h1p0, ENNReal.ofReal_natCast]
  congr 2
  · rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
  · have hσ : (unitInterval.toNNReal (unitInterval.symm p) : ℝ) = 1 - (p : ℝ) := by simp
    rw [← hσ, ENNReal.ofReal_coe_nnreal]

/-- Real singleton mass under `markedPermMeasure n p`. -/
@[simp, grind =]
theorem markedPermMeasure_real_singleton (n : ℕ) (p : unitInterval) (ω : MarkedPerm n) :
    (markedPermMeasure n p).real {ω} =
      (p : ℝ) ^ #ω.marked * (1 - (p : ℝ)) ^ (n - #ω.marked) /
        (((#ω.marked).factorial : ℝ)) := by
  rw [measureReal_def, markedPermMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    markedPermPMF_eq_ofReal, ENNReal.toReal_ofReal]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  positivity

/-- Real probability of an event `{ω | P ω}` under `markedPermMeasure n p`. -/
theorem markedPermMeasure_real_setOf (n : ℕ) (p : unitInterval) (P : MarkedPerm n → Prop) :
    (markedPermMeasure n p).real {ω | P ω} =
      ∑ ω ∈ @Finset.filter (MarkedPerm n) P (Classical.decPred P) Finset.univ,
        (p : ℝ) ^ #ω.marked * (1 - (p : ℝ)) ^ (n - #ω.marked) /
          (((#ω.marked).factorial : ℝ)) := by
  classical
  have hmeas : MeasurableSet {ω : MarkedPerm n | P ω} := trivial
  rw [measureReal_def, markedPermMeasure_def, markedPermPMF,
    PMF.toMeasure_ofFintype_apply _ _ hmeas,
    tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)]
  have hfin :
      ∑ ω : MarkedPerm n, ({ω | P ω}.indicator (markedPermPMF n p)) ω =
        ∑ ω ∈ Finset.univ.filter P, markedPermPMF n p ω := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : P ω <;> simp [hω, markedPermPMF]
  change (∑ ω : MarkedPerm n, ({ω | P ω}.indicator (markedPermPMF n p)) ω).toReal = _
  rw [hfin, ENNReal.toReal_sum (fun ω _ ↦ ?_)]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [markedPermPMF_eq_ofReal, ENNReal.toReal_ofReal]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    positivity
  · rw [markedPermPMF_eq_ofReal]
    exact ENNReal.ofReal_ne_top

/-- Expectation of any real-valued function under `markedPermMeasure n p`. -/
theorem integral_markedPermMeasure (n : ℕ) (p : unitInterval) (f : MarkedPerm n → ℝ) :
    ∫ ω, f ω ∂markedPermMeasure n p =
      ∑ ω : MarkedPerm n,
        ((p : ℝ) ^ #ω.marked * (1 - (p : ℝ)) ^ (n - #ω.marked) /
          (((#ω.marked).factorial : ℝ))) * f ω := by
  rw [markedPermMeasure_def, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul]
  congr 1
  have hpmf : (markedPermPMF n p ω).toReal = (markedPermMeasure n p).real {ω} := by
    rw [measureReal_def, markedPermMeasure_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [hpmf, markedPermMeasure_real_singleton]

/-- Fiber decomposition of expectations over the marked subset `M` and the permutation `τ`
of `M`. -/
theorem integral_markedPermMeasure_fibers (n : ℕ) (p : unitInterval) (f : MarkedPerm n → ℝ) :
    ∫ ω, f ω ∂markedPermMeasure n p =
      ∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
        (((#M).factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm {i : Fin n // i ∈ M}, f ⟨M, τ⟩) := by
  rw [integral_markedPermMeasure]
  have hsum_eq :
      ∑ ω : MarkedPerm n,
          ((p : ℝ) ^ #ω.marked * (1 - (p : ℝ)) ^ (n - #ω.marked) /
            ((#ω.marked).factorial : ℝ)) * f ω =
        ∑ x : Σ M : Finset (Fin n), Equiv.Perm {i : Fin n // i ∈ M},
          ((p : ℝ) ^ #x.1 * (1 - (p : ℝ)) ^ (n - #x.1) / ((#x.1).factorial : ℝ)) *
            f ⟨x.1, x.2⟩ :=
    Fintype.sum_equiv (markedPermEquivSigma n) _ _ fun _ ↦ rfl
  rw [hsum_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  ring

/-- Fiber decomposition of event probabilities in terms of `Equiv.Perm.uniformMeasure` on each
marked subset `M`. -/
theorem probReal_markedPermMeasure_eq_sum_uniformMeasure (n : ℕ) (p : unitInterval)
    (E : Set (MarkedPerm n)) :
    (markedPermMeasure n p).real E =
      ∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
        (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
          {τ : Equiv.Perm {i : Fin n // i ∈ M} | (⟨M, τ⟩ : MarkedPerm n) ∈ E} := by
  classical
  have heq : (markedPermMeasure n p).real E =
      ∫ ω, (if ω ∈ E then (1 : ℝ) else 0) ∂markedPermMeasure n p := by
    have hind : (fun ω : MarkedPerm n ↦ if ω ∈ E then (1 : ℝ) else 0) = E.indicator 1 := by
      ext ω; by_cases h : ω ∈ E <;> simp [h]
    rw [hind, integral_indicator_one MeasurableSet.of_discrete]
  rw [heq, integral_markedPermMeasure_fibers]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  congr 1
  let _ : MeasurableSpace (Equiv.Perm {i : Fin n // i ∈ M}) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm {i : Fin n // i ∈ M}) := ⟨fun _ ↦ trivial⟩
  rw [Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_coe, Finset.card_filter, Nat.cast_sum,
    div_eq_inv_mul]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end SampleSpace

section MarginalLaws

/-- Pushing `markedPermMeasure n p` forward via `ω ↦ (ω.marked : Set (Fin n))` gives Mathlib's
set-Bernoulli measure `setBer(Set.univ, p)`. -/
theorem map_marked_markedPermMeasure (n : ℕ) (p : unitInterval) :
    (markedPermMeasure n p).map (fun ω : MarkedPerm n ↦ (ω.marked : Set (Fin n))) =
      setBer((Set.univ : Set (Fin n)), p) := by
  have hm : Measurable (fun ω : MarkedPerm n ↦ (ω.marked : Set (Fin n))) :=
    Measurable.of_discrete
  refine Measure.ext_of_singleton fun S ↦ ?_
  have hsingle (M : Finset (Fin n)) :
      ((markedPermMeasure n p).map (fun ω : MarkedPerm n ↦ (ω.marked : Set (Fin n))))
          {(M : Set (Fin n))} =
        setBer((Set.univ : Set (Fin n)), p) {(M : Set (Fin n))} := by
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    have hpre : (fun ω : MarkedPerm n ↦ (ω.marked : Set (Fin n))) ⁻¹' {(M : Set (Fin n))} =
        {ω : MarkedPerm n | ω.marked = M} := by
      ext ω; simp
    rw [hpre]
    have hlhs : markedPermMeasure n p {ω : MarkedPerm n | ω.marked = M} =
        (unitInterval.toNNReal p : ℝ≥0∞) ^ #M *
          (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #M) := by
      have hset : {ω : MarkedPerm n | ω.marked = M} =
          ⋃ τ : Equiv.Perm {i : Fin n // i ∈ M}, {⟨M, τ⟩} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun ⟨τ, hτ⟩ ↦ hτ ▸ rfl⟩
        cases ω with
        | mk M' τ' =>
          dsimp at h
          subst h
          exact ⟨τ', rfl⟩
      rw [hset, measure_iUnion]
      · simp only [markedPermMeasure_singleton, Finset.sum_const, Finset.card_univ,
          tsum_fintype, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul, div_eq_mul_inv]
        calc
          ((#M).factorial : ℝ≥0∞) * ((unitInterval.toNNReal p : ℝ≥0∞) ^ #M *
              (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #M) *
              (((#M).factorial : ℕ) : ℝ≥0∞)⁻¹) =
              ((unitInterval.toNNReal p : ℝ≥0∞) ^ #M *
                (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #M)) *
                (((#M).factorial : ℝ≥0∞) * (((#M).factorial : ℕ) : ℝ≥0∞)⁻¹) := by ring
          _ = (unitInterval.toNNReal p : ℝ≥0∞) ^ #M *
                (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #M) := by
              rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                (ENNReal.natCast_ne_top _), mul_one]
      · intro τ₁ τ₂ hne
        simp [hne]
      · intro _; exact measurableSet_singleton _
    have hrhs : setBer((Set.univ : Set (Fin n)), p) {(M : Set (Fin n))} =
        (unitInterval.toNNReal p : ℝ≥0∞) ^ #M *
          (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - #M) := by
      have hM : {(M : Set (Fin n))} =
          {T : Set (Fin n) | (M : Set (Fin n)) ⊆ T ∧
            Disjoint ((Mᶜ : Finset (Fin n)) : Set (Fin n)) T} := by
        ext T
        simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.subset_def, Finset.mem_coe,
          Set.disjoint_left, Finset.mem_compl]
        refine ⟨fun h ↦ h ▸ ⟨fun _ hi ↦ hi, fun _ h1 h2 ↦ h1 h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        ext x
        exact ⟨fun hx ↦ by_contra fun hxM ↦ h2 hxM hx, fun hx ↦ h1 x hx⟩
      rw [hM, setBernoulli_subset_inter_disjoint_finset p (Set.subset_univ _) (Set.subset_univ _)
        disjoint_compl_right, Finset.card_compl, Fintype.card_fin]
    exact hlhs.trans hrhs.symm
  have hSfin : S.Finite := Set.toFinite S
  have hS : (hSfin.toFinset : Set (Fin n)) = S := hSfin.coe_toFinset
  simpa [hS] using hsingle hSfin.toFinset

/-- For any subset `T : Finset (Fin n)`, the number of marked positions in `T` has law
`Bin(#T, p)` under `markedPermMeasure n p`. -/
theorem hasLaw_card_inter_markedPermMeasure (n : ℕ) (p : unitInterval) (T : Finset (Fin n)) :
    HasLaw (fun ω : MarkedPerm n ↦ #(T ∩ ω.marked)) Bin(#T, p) (markedPermMeasure n p) := by
  have hmap : HasLaw (fun ω : MarkedPerm n ↦ (ω.marked : Set (Fin n)))
      setBer((Set.univ : Set (Fin n)), p) (markedPermMeasure n p) :=
    ⟨Measurable.of_discrete.aemeasurable, map_marked_markedPermMeasure n p⟩
  have hlaw := (hasLaw_card_filter_mem_setBernoulli (u := (Set.univ : Set (Fin n))) p
    (T := T) (Set.subset_univ _)).comp hmap
  have heq : (fun ω : MarkedPerm n ↦ #(T ∩ ω.marked)) =
      (fun S : Set (Fin n) ↦ by classical exact #(T.filter (· ∈ S))) ∘
        (fun ω : MarkedPerm n ↦ (ω.marked : Set (Fin n))) := by
    classical
    ext ω
    congr 1
    ext i
    simp [Finset.mem_inter, Finset.mem_filter]
  exact heq ▸ hlaw

/-- Exact inclusion cylinder probability `{ω | ↑B ⊆ ↑ω.marked}` under `markedPermMeasure n p`. -/
@[simp]
theorem probReal_marked_subset_finset (n : ℕ) (p : unitInterval) (B : Finset (Fin n)) :
    (markedPermMeasure n p).real {ω : MarkedPerm n | B ⊆ ω.marked} = (p : ℝ) ^ #B := by
  have hmap : HasLaw (fun ω : MarkedPerm n ↦ (ω.marked : Set (Fin n)))
      setBer((Set.univ : Set (Fin n)), p) (markedPermMeasure n p) :=
    ⟨Measurable.of_discrete.aemeasurable, map_marked_markedPermMeasure n p⟩
  have hpre : {ω : MarkedPerm n | B ⊆ ω.marked} =
      (fun ω : MarkedPerm n ↦ (ω.marked : Set (Fin n))) ⁻¹'
        {S : Set (Fin n) | (B : Set (Fin n)) ⊆ S} := by
    ext ω; simp
  rw [hpre, ← map_measureReal_apply Measurable.of_discrete (measurableSet_subset_finset B),
    hmap.map_eq, setBernoulli_real_subset_finset p (Set.subset_univ _)]

/-- Exact disjointness cylinder probability `{ω | Disjoint C ω.marked}` under
`markedPermMeasure n p`. -/
@[simp]
theorem probReal_marked_disjoint_finset (n : ℕ) (p : unitInterval) (C : Finset (Fin n)) :
    (markedPermMeasure n p).real {ω : MarkedPerm n | Disjoint C ω.marked} =
      (1 - (p : ℝ)) ^ #C := by
  have hmap : HasLaw (fun ω : MarkedPerm n ↦ (ω.marked : Set (Fin n)))
      setBer((Set.univ : Set (Fin n)), p) (markedPermMeasure n p) :=
    ⟨Measurable.of_discrete.aemeasurable, map_marked_markedPermMeasure n p⟩
  have hpre : {ω : MarkedPerm n | Disjoint C ω.marked} =
      (fun ω : MarkedPerm n ↦ (ω.marked : Set (Fin n))) ⁻¹'
        {S : Set (Fin n) | Disjoint (C : Set (Fin n)) S} := by
    ext ω; simp [Finset.disjoint_coe]
  rw [hpre, ← map_measureReal_apply Measurable.of_discrete (measurableSet_disjoint_finset C),
    hmap.map_eq, setBernoulli_real_disjoint_finset p (Set.subset_univ _)]

/-- Probability that position `k` is unmarked under `markedPermMeasure n p`. -/
@[simp]
theorem probReal_notMem_markedPermMeasure (n : ℕ) (p : unitInterval) (k : Fin n) :
    (markedPermMeasure n p).real {ω : MarkedPerm n | k ∉ ω.marked} = 1 - (p : ℝ) := by
  have heq : {ω : MarkedPerm n | k ∉ ω.marked} =
      {ω : MarkedPerm n | Disjoint ({k} : Finset (Fin n)) ω.marked} := by
    ext ω; simp
  rw [heq, probReal_marked_disjoint_finset, Finset.card_singleton, pow_one]

/-- Probability that position `k` is marked under `markedPermMeasure n p`. -/
@[simp]
theorem probReal_mem_markedPermMeasure (n : ℕ) (p : unitInterval) (k : Fin n) :
    (markedPermMeasure n p).real {ω : MarkedPerm n | k ∈ ω.marked} = (p : ℝ) := by
  have heq : {ω : MarkedPerm n | k ∈ ω.marked} =
      {ω : MarkedPerm n | ({k} : Finset (Fin n)) ⊆ ω.marked} := by
    ext ω; simp
  rw [heq, probReal_marked_subset_finset, Finset.card_singleton, pow_one]

private lemma integral_markedFunc_eq_sum {n : ℕ} (p : unitInterval) (g : Finset (Fin n) → ℝ) :
    ∫ ω : MarkedPerm n, g ω.marked ∂markedPermMeasure n p =
      ∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) * g M := by
  rw [integral_markedPermMeasure_fibers]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  congr 1
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

/-- Expectation splitting on `k ∉ ω.marked`: if `f : Finset (Fin n) → ℝ` satisfies
`∀ M, f (M.erase k) = f M`, then `∫ ω, (if k ∉ ω.marked then f ω.marked else 0)` factors as
`(1 - p) * ∫ ω, f ω.marked`. -/
theorem integral_ite_notMem_of_erase {n : ℕ} (p : unitInterval) (k : Fin n)
    (f : Finset (Fin n) → ℝ) (hf : ∀ M : Finset (Fin n), f (M.erase k) = f M) :
    (∫ ω : MarkedPerm n, (if k ∉ ω.marked then f ω.marked else 0) ∂markedPermMeasure n p) =
      (1 - (p : ℝ)) * ∫ ω : MarkedPerm n, f ω.marked ∂markedPermMeasure n p := by
  rw [integral_markedFunc_eq_sum p (fun M ↦ if k ∉ M then f M else 0),
    integral_markedFunc_eq_sum p f]
  let S₀ : Finset (Finset (Fin n)) := Finset.univ.filter (fun M ↦ k ∉ M)
  let S₁ : Finset (Finset (Fin n)) := Finset.univ.filter (fun M ↦ k ∈ M)
  have hlhs :
      (∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
          (if k ∉ M then f M else 0)) =
        ∑ M ∈ S₀, (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) * f M := by
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter (p := fun M ↦ k ∉ M)]
  have hS₁ :
      ∑ M ∈ S₁, (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) * f M =
        ∑ M ∈ S₀, (p : ℝ) ^ (#M + 1) * (1 - (p : ℝ)) ^ (n - (#M + 1)) * f M := by
    refine (Finset.sum_bij (fun M _ ↦ insert k M) ?_ ?_ ?_ ?_).symm
    · intro M _; simp [S₁]
    · intro M₁ h₁ M₂ h₂ heq
      have hk₁ : k ∉ M₁ := (Finset.mem_filter.mp h₁).2
      have hk₂ : k ∉ M₂ := (Finset.mem_filter.mp h₂).2
      have h' := congrArg (fun S ↦ Finset.erase S k) heq
      rwa [Finset.erase_insert hk₁, Finset.erase_insert hk₂] at h'
    · intro M hM
      refine ⟨M.erase k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase k M⟩,
        Finset.insert_erase (Finset.mem_filter.mp hM).2⟩
    · intro M hM
      have hk : k ∉ M := (Finset.mem_filter.mp hM).2
      have hfins : f (insert k M) = f M := by
        simpa [Finset.erase_insert hk] using (hf (insert k M)).symm
      rw [Finset.card_insert_of_notMem hk, hfins]
  have hrhs_split :
      (∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) * f M) =
        ∑ M ∈ S₀, (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - (#M + 1)) * f M := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
      (fun M ↦ k ∉ M)]
    have hnot : (Finset.univ : Finset (Finset (Fin n))).filter (fun M ↦ ¬ k ∉ M) = S₁ := by
      ext M; simp [S₁]
    rw [hnot, hS₁, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hk : k ∉ M := (Finset.mem_filter.mp hM).2
    have hlt : #M < n := by
      have hne : M ≠ Finset.univ := fun heq ↦ hk (heq ▸ Finset.mem_univ k)
      simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
    have hsub : n - #M = n - (#M + 1) + 1 := by omega
    rw [hsub, pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ)]
    ring
  rw [hlhs, hrhs_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hk : k ∉ M := (Finset.mem_filter.mp hM).2
  have hlt : #M < n := by
    have hne : M ≠ Finset.univ := fun heq ↦ hk (heq ▸ Finset.mem_univ k)
    simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  have hsub : n - #M = n - (#M + 1) + 1 := by omega
  rw [hsub, pow_succ (1 - (p : ℝ))]
  ring

/-- Expectation splitting on `k ∈ ω.marked`: if `f : Finset (Fin n) → ℝ` satisfies
`∀ M, f (M.erase k) = f M`, then `∫ ω, (if k ∈ ω.marked then f ω.marked else 0)` factors as
`p * ∫ ω, f ω.marked`. -/
theorem integral_ite_mem_of_erase {n : ℕ} (p : unitInterval) (k : Fin n)
    (f : Finset (Fin n) → ℝ) (hf : ∀ M : Finset (Fin n), f (M.erase k) = f M) :
    (∫ ω : MarkedPerm n, (if k ∈ ω.marked then f ω.marked else 0) ∂markedPermMeasure n p) =
      (p : ℝ) * ∫ ω : MarkedPerm n, f ω.marked ∂markedPermMeasure n p := by
  have hadd : (fun ω : MarkedPerm n ↦ if k ∈ ω.marked then f ω.marked else 0) =
      fun ω : MarkedPerm n ↦ f ω.marked - (if k ∉ ω.marked then f ω.marked else 0) := by
    ext ω
    by_cases h : k ∈ ω.marked <;> simp [h]
  rw [hadd, integral_sub .of_finite .of_finite, integral_ite_notMem_of_erase p k f hf]
  ring

/-- Independence of `{ω | k ∉ ω.marked}` from any marked-set predicate `P` invariant under
`M ↦ M.erase k`. -/
theorem probReal_notMem_and_of_dependsOn_erase {n : ℕ} (p : unitInterval) (k : Fin n)
    (P : Finset (Fin n) → Prop) (hP : ∀ M : Finset (Fin n), P (M.erase k) ↔ P M) :
    (markedPermMeasure n p).real {ω : MarkedPerm n | k ∉ ω.marked ∧ P ω.marked} =
      (1 - (p : ℝ)) * (markedPermMeasure n p).real {ω : MarkedPerm n | P ω.marked} := by
  classical
  have hind₁ : {ω : MarkedPerm n | k ∉ ω.marked ∧ P ω.marked}.indicator (1 : MarkedPerm n → ℝ) =
      fun ω ↦ if k ∉ ω.marked then (if P ω.marked then (1 : ℝ) else 0) else 0 := by
    ext ω; by_cases h1 : k ∉ ω.marked <;> by_cases h2 : P ω.marked <;> simp [h1, h2]
  have hind₂ : {ω : MarkedPerm n | P ω.marked}.indicator (1 : MarkedPerm n → ℝ) =
      fun ω ↦ if P ω.marked then (1 : ℝ) else 0 := by
    ext ω; by_cases h2 : P ω.marked <;> simp [h2]
  rw [← integral_indicator_one MeasurableSet.of_discrete, hind₁,
    ← integral_indicator_one MeasurableSet.of_discrete, hind₂]
  exact integral_ite_notMem_of_erase p k (fun M ↦ if P M then 1 else 0) fun M ↦ by
    by_cases hM : P M
    · simp [hM, (hP M).mpr hM]
    · simp [hM, mt (hP M).mp hM]

/-- Independence of `{ω | k ∈ ω.marked}` from any marked-set predicate `P` invariant under
`M ↦ M.erase k`. -/
theorem probReal_mem_and_of_dependsOn_erase {n : ℕ} (p : unitInterval) (k : Fin n)
    (P : Finset (Fin n) → Prop) (hP : ∀ M : Finset (Fin n), P (M.erase k) ↔ P M) :
    (markedPermMeasure n p).real {ω : MarkedPerm n | k ∈ ω.marked ∧ P ω.marked} =
      (p : ℝ) * (markedPermMeasure n p).real {ω : MarkedPerm n | P ω.marked} := by
  classical
  have hind₁ : {ω : MarkedPerm n | k ∈ ω.marked ∧ P ω.marked}.indicator (1 : MarkedPerm n → ℝ) =
      fun ω ↦ if k ∈ ω.marked then (if P ω.marked then (1 : ℝ) else 0) else 0 := by
    ext ω; by_cases h1 : k ∈ ω.marked <;> by_cases h2 : P ω.marked <;> simp [h1, h2]
  have hind₂ : {ω : MarkedPerm n | P ω.marked}.indicator (1 : MarkedPerm n → ℝ) =
      fun ω ↦ if P ω.marked then (1 : ℝ) else 0 := by
    ext ω; by_cases h2 : P ω.marked <;> simp [h2]
  rw [← integral_indicator_one MeasurableSet.of_discrete, hind₁,
    ← integral_indicator_one MeasurableSet.of_discrete, hind₂]
  exact integral_ite_mem_of_erase p k (fun M ↦ if P M then 1 else 0) fun M ↦ by
    by_cases hM : P M
    · simp [hM, (hP M).mpr hM]
    · simp [hM, mt (hP M).mp hM]

/-- Expected product of marked counts in two disjoint subsets `T₁` and `T₂` equals
`p ^ 2 * #T₁ * #T₂`. -/
theorem integral_prod_card_inter_markedPermMeasure {n : ℕ} (p : unitInterval)
    {T₁ T₂ : Finset (Fin n)} (hdj : Disjoint T₁ T₂) :
    (∫ ω : MarkedPerm n, (#(T₁ ∩ ω.marked) : ℝ) * (#(T₂ ∩ ω.marked) : ℝ)
        ∂markedPermMeasure n p) =
      (p : ℝ) ^ 2 * (#T₁ : ℝ) * (#T₂ : ℝ) := by
  have hpt (ω : MarkedPerm n) :
      (#(T₁ ∩ ω.marked) : ℝ) * (#(T₂ ∩ ω.marked) : ℝ) =
        ∑ i ∈ T₁, ∑ j ∈ T₂, ({ω' : MarkedPerm n | ({i, j} : Finset (Fin n)) ⊆ ω'.marked}
          ).indicator (1 : MarkedPerm n → ℝ) ω := by
    have hcard (T : Finset (Fin n)) :
        (#(T ∩ ω.marked) : ℝ) = ∑ i ∈ T, if i ∈ ω.marked then (1 : ℝ) else 0 := by
      rw [← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ ω.marked <;> simp [hi]
    rw [hcard T₁, hcard T₂, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i ∈ ω.marked <;> by_cases hj : j ∈ ω.marked <;>
      simp [hi, hj, Finset.insert_subset_iff]
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
  have hinner (i : Fin n) (hi : i ∈ T₁) :
      (∫ ω : MarkedPerm n,
          ∑ j ∈ T₂, ({ω' : MarkedPerm n | ({i, j} : Finset (Fin n)) ⊆ ω'.marked}
            ).indicator (1 : MarkedPerm n → ℝ) ω ∂markedPermMeasure n p) =
        (p : ℝ) ^ 2 * (#T₂ : ℝ) := by
    rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
    have hterm (j : Fin n) (hj : j ∈ T₂) :
        (∫ ω : MarkedPerm n,
            ({ω' : MarkedPerm n | ({i, j} : Finset (Fin n)) ⊆ ω'.marked}
              ).indicator (1 : MarkedPerm n → ℝ) ω ∂markedPermMeasure n p) = (p : ℝ) ^ 2 := by
      have hij : i ≠ j := fun heq ↦ Finset.disjoint_left.mp hdj hi (heq ▸ hj)
      rw [integral_indicator_one MeasurableSet.of_discrete, probReal_marked_subset_finset,
        Finset.card_pair hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

end MarginalLaws

section ResultingPermutationAndRecords

/-- Resulting permutation $X = X(\bar X)$ associated with sample point `ω = ⟨M, τ⟩`:
unmarked slots `k ∉ M` keep $\bar x_k$, while marked slots `k ∈ M` receive $\bar x_{\tau(k)}$. -/
def markedPermApply {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ω : MarkedPerm n) :
    Equiv.Perm (Fin n) :=
  xbar * Equiv.Perm.ofSubtype ω.perm

/-- Definitional unfolding of `Papers.arxiv_2501_06905.markedPermApply`. -/
theorem markedPermApply_def {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ω : MarkedPerm n) :
    markedPermApply xbar ω = xbar * Equiv.Perm.ofSubtype ω.perm := rfl

/-- At an unmarked position `k ∉ ω.marked`, `markedPermApply xbar ω k = xbar k`. -/
@[simp, grind =]
theorem markedPermApply_of_notMem {n : ℕ} (xbar : Equiv.Perm (Fin n)) {ω : MarkedPerm n}
    {k : Fin n} (hk : k ∉ ω.marked) :
    markedPermApply xbar ω k = xbar k := by
  rw [markedPermApply_def, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ hk]

/-- At a marked position `k ∈ ω.marked`, `markedPermApply xbar ω k = xbar (ω.perm ⟨k, hk⟩).1`. -/
@[simp, grind =]
theorem markedPermApply_of_mem {n : ℕ} (xbar : Equiv.Perm (Fin n)) {ω : MarkedPerm n}
    {k : Fin n} (hk : k ∈ ω.marked) :
    markedPermApply xbar ω k = xbar (ω.perm ⟨k, hk⟩).1 := by
  rw [markedPermApply_def, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem _ hk]

/-- The element at position `k` in `markedPermApply xbar ω` came from a marked position iff
`k ∈ ω.marked`. -/
theorem markedPermApply_preimage_xbar_mem_iff {n : ℕ} (xbar : Equiv.Perm (Fin n))
    (ω : MarkedPerm n) (k : Fin n) :
    xbar⁻¹ (markedPermApply xbar ω k) ∈ ω.marked ↔ k ∈ ω.marked := by
  rw [markedPermApply_def, Equiv.Perm.mul_apply]
  change xbar.symm (xbar ((Equiv.Perm.ofSubtype ω.perm) k)) ∈ ω.marked ↔ k ∈ ω.marked
  rw [xbar.symm_apply_apply]
  by_cases hk : k ∈ ω.marked
  · simp [hk, Equiv.Perm.ofSubtype_apply_of_mem]
  · simp [hk, Equiv.Perm.ofSubtype_apply_of_not_mem]

/-- Position `(markedPermApply xbar ω)⁻¹ ℓ` is marked iff `xbar⁻¹ ℓ ∈ ω.marked`. -/
theorem markedPermApply_symm_mem_marked_iff {n : ℕ} (xbar : Equiv.Perm (Fin n))
    (ω : MarkedPerm n) (ℓ : Fin n) :
    (markedPermApply xbar ω)⁻¹ ℓ ∈ ω.marked ↔ xbar⁻¹ ℓ ∈ ω.marked := by
  have h := markedPermApply_preimage_xbar_mem_iff xbar ω ((markedPermApply xbar ω)⁻¹ ℓ)
  simpa using h.symm

/-- Position `k : Fin n` is a left-to-right maximum (record) of `σ : Equiv.Perm (Fin n)` iff
every earlier position `j < k` satisfies `σ j < σ k`. -/
def IsLTRMax {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  ∀ j : Fin n, j < k → σ j < σ k

/-- Definitional unfolding of `Papers.arxiv_2501_06905.IsLTRMax`. -/
theorem isLTRMax_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    IsLTRMax σ k = ∀ j : Fin n, j < k → σ j < σ k := rfl

/-- Logical characterization of `Papers.arxiv_2501_06905.IsLTRMax`. -/
@[simp, grind =]
theorem isLTRMax_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    IsLTRMax σ k ↔ ∀ j : Fin n, j < k → σ j < σ k := Iff.rfl

/-- Decidability of `IsLTRMax σ` on `Fin n`. -/
instance instDecidablePredIsLTRMax {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    DecidablePred (IsLTRMax σ) :=
  fun k ↦ inferInstanceAs (Decidable (∀ j : Fin n, j < k → σ j < σ k))

/-- Position `0` is always a left-to-right maximum. -/
theorem isLTRMax_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : Fin n} (hk : (k : ℕ) = 0) :
    IsLTRMax σ k := fun j hj ↦ by
  exfalso
  have hlt : (j : ℕ) < (k : ℕ) := hj
  omega

/-- If `k` is a left-to-right maximum of `σ`, then `(k : ℕ) ≤ (σ k : ℕ)`. -/
theorem le_apply_of_isLTRMax {n : ℕ} {σ : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : IsLTRMax σ k) : (k : ℕ) ≤ (σ k : ℕ) := by
  let S : Finset (Fin n) := Finset.univ.filter (· < k)
  let T : Finset (Fin n) := Finset.univ.filter (· < σ k)
  have himg : S.image σ ⊆ T := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk j (Finset.mem_filter.mp hj).2⟩
  have hcardS : #S = (k : ℕ) := by
    have heq : S = Finset.Iio k := by ext j; simp [S]
    rw [heq, Fin.card_Iio]
  have hcardT : #T = (σ k : ℕ) := by
    have heq : T = Finset.Iio (σ k) := by ext v; simp [T]
    rw [heq, Fin.card_Iio]
  calc
    (k : ℕ) = #S := hcardS.symm
    _ = #(S.image σ) := (Finset.card_image_of_injective S σ.injective).symm
    _ ≤ #T := Finset.card_le_card himg
    _ = (σ k : ℕ) := hcardT

/-- Total number of left-to-right maxima $\lambda(\sigma)$ of a permutation `σ`. -/
def recordCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  #(Finset.univ.filter (fun k : Fin n ↦ IsLTRMax σ k))

/-- Number of unmarked left-to-right maxima $\lambda_u(X)$ of `markedPermApply xbar ω`. -/
def unmarkedRecordCount {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ω : MarkedPerm n) : ℕ :=
  #(Finset.univ.filter (fun k : Fin n ↦ k ∉ ω.marked ∧ IsLTRMax (markedPermApply xbar ω) k))

/-- Number of marked left-to-right maxima $\lambda_m(X)$ of `markedPermApply xbar ω`. -/
def markedRecordCount {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ω : MarkedPerm n) : ℕ :=
  #(Finset.univ.filter (fun k : Fin n ↦ k ∈ ω.marked ∧ IsLTRMax (markedPermApply xbar ω) k))

/-- Decomposition $\lambda(X) = \lambda_u(X) + \lambda_m(X)$. -/
theorem recordCount_eq_unmarked_add_marked {n : ℕ} (xbar : Equiv.Perm (Fin n))
    (ω : MarkedPerm n) :
    recordCount (markedPermApply xbar ω) =
      unmarkedRecordCount xbar ω + markedRecordCount xbar ω := by
  rw [recordCount, unmarkedRecordCount, markedRecordCount]
  have hunion :
      Finset.univ.filter (fun k : Fin n ↦ IsLTRMax (markedPermApply xbar ω) k) =
        Finset.univ.filter (fun k : Fin n ↦ k ∉ ω.marked ∧ IsLTRMax (markedPermApply xbar ω) k) ∪
        Finset.univ.filter
          (fun k : Fin n ↦ k ∈ ω.marked ∧ IsLTRMax (markedPermApply xbar ω) k) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  have hdj :
      Disjoint
        (Finset.univ.filter (fun k : Fin n ↦ k ∉ ω.marked ∧ IsLTRMax (markedPermApply xbar ω) k))
        (Finset.univ.filter
          (fun k : Fin n ↦ k ∈ ω.marked ∧ IsLTRMax (markedPermApply xbar ω) k)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  rw [hunion, Finset.card_union_of_disjoint hdj]

/-- The total record count on `Fin n` is at most `n`. -/
theorem recordCount_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : recordCount σ ≤ n := by
  simpa [recordCount] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-- The unmarked record count on `Fin n` is at most `n`. -/
theorem unmarkedRecordCount_le {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ω : MarkedPerm n) :
    unmarkedRecordCount xbar ω ≤ n := by
  simpa [unmarkedRecordCount] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-- The marked record count on `Fin n` is at most `n`. -/
theorem markedRecordCount_le {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ω : MarkedPerm n) :
    markedRecordCount xbar ω ≤ n := by
  simpa [markedRecordCount] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-- Expected total number of left-to-right maxima $\mathbb{E}[\lambda(X)]$. -/
noncomputable def expectedRecords {n : ℕ} (xbar : Equiv.Perm (Fin n)) (p : unitInterval) : ℝ :=
  ∫ ω : MarkedPerm n, (recordCount (markedPermApply xbar ω) : ℝ) ∂markedPermMeasure n p

/-- Expected number of unmarked left-to-right maxima $\mathbb{E}[\lambda_u(X)]$. -/
noncomputable def expectedUnmarkedRecords {n : ℕ} (xbar : Equiv.Perm (Fin n))
    (p : unitInterval) : ℝ :=
  ∫ ω : MarkedPerm n, (unmarkedRecordCount xbar ω : ℝ) ∂markedPermMeasure n p

/-- Expected number of marked left-to-right maxima $\mathbb{E}[\lambda_m(X)]$. -/
noncomputable def expectedMarkedRecords {n : ℕ} (xbar : Equiv.Perm (Fin n))
    (p : unitInterval) : ℝ :=
  ∫ ω : MarkedPerm n, (markedRecordCount xbar ω : ℝ) ∂markedPermMeasure n p

/-- Definitional unfolding of `Papers.arxiv_2501_06905.expectedRecords`. -/
theorem expectedRecords_def {n : ℕ} (xbar : Equiv.Perm (Fin n)) (p : unitInterval) :
    expectedRecords xbar p =
      ∫ ω : MarkedPerm n, (recordCount (markedPermApply xbar ω) : ℝ) ∂markedPermMeasure n p :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2501_06905.expectedUnmarkedRecords`. -/
theorem expectedUnmarkedRecords_def {n : ℕ} (xbar : Equiv.Perm (Fin n)) (p : unitInterval) :
    expectedUnmarkedRecords xbar p =
      ∫ ω : MarkedPerm n, (unmarkedRecordCount xbar ω : ℝ) ∂markedPermMeasure n p :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2501_06905.expectedMarkedRecords`. -/
theorem expectedMarkedRecords_def {n : ℕ} (xbar : Equiv.Perm (Fin n)) (p : unitInterval) :
    expectedMarkedRecords xbar p =
      ∫ ω : MarkedPerm n, (markedRecordCount xbar ω : ℝ) ∂markedPermMeasure n p :=
  rfl

/-- Linearity of expectation: $\mathbb{E}[\lambda(X)] = \mathbb{E}[\lambda_u(X)] +
\mathbb{E}[\lambda_m(X)]$. -/
theorem expectedRecords_eq_add {n : ℕ} (xbar : Equiv.Perm (Fin n)) (p : unitInterval) :
    expectedRecords xbar p = expectedUnmarkedRecords xbar p + expectedMarkedRecords xbar p := by
  simp only [expectedRecords_def, expectedUnmarkedRecords_def, expectedMarkedRecords_def,
    recordCount_eq_unmarked_add_marked, Nat.cast_add]
  exact integral_add .of_finite .of_finite

/-- Nonnegativity of `expectedRecords xbar p`. -/
theorem expectedRecords_nonneg {n : ℕ} (xbar : Equiv.Perm (Fin n)) (p : unitInterval) :
    0 ≤ expectedRecords xbar p :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Nonnegativity of `expectedUnmarkedRecords xbar p`. -/
theorem expectedUnmarkedRecords_nonneg {n : ℕ} (xbar : Equiv.Perm (Fin n)) (p : unitInterval) :
    0 ≤ expectedUnmarkedRecords xbar p :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Nonnegativity of `expectedMarkedRecords xbar p`. -/
theorem expectedMarkedRecords_nonneg {n : ℕ} (xbar : Equiv.Perm (Fin n)) (p : unitInterval) :
    0 ≤ expectedMarkedRecords xbar p :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Worst-case expected total records $\max_{\bar X} \mathbb{E}[\lambda(X)]$. -/
noncomputable def maxExpectedRecords (n : ℕ) (p : unitInterval) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
    (fun xbar ↦ expectedRecords xbar p)

/-- Worst-case expected unmarked records $\max_{\bar X} \mathbb{E}[\lambda_u(X)]$. -/
noncomputable def maxExpectedUnmarkedRecords (n : ℕ) (p : unitInterval) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
    (fun xbar ↦ expectedUnmarkedRecords xbar p)

/-- Worst-case expected marked records $\max_{\bar X} \mathbb{E}[\lambda_m(X)]$. -/
noncomputable def maxExpectedMarkedRecords (n : ℕ) (p : unitInterval) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
    (fun xbar ↦ expectedMarkedRecords xbar p)

/-- Every permutation's expected record count is at most `maxExpectedRecords n p`. -/
theorem expectedRecords_le_maxExpectedRecords {n : ℕ} (xbar : Equiv.Perm (Fin n))
    (p : unitInterval) :
    expectedRecords xbar p ≤ maxExpectedRecords n p :=
  Finset.le_sup' (fun x ↦ expectedRecords x p) (Finset.mem_univ xbar)

/-- Every permutation's expected unmarked record count is at most
`maxExpectedUnmarkedRecords n p`. -/
theorem expectedUnmarkedRecords_le_maxExpectedUnmarkedRecords {n : ℕ} (xbar : Equiv.Perm (Fin n))
    (p : unitInterval) :
    expectedUnmarkedRecords xbar p ≤ maxExpectedUnmarkedRecords n p :=
  Finset.le_sup' (fun x ↦ expectedUnmarkedRecords x p) (Finset.mem_univ xbar)

/-- Every permutation's expected marked record count is at most
`maxExpectedMarkedRecords n p`. -/
theorem expectedMarkedRecords_le_maxExpectedMarkedRecords {n : ℕ} (xbar : Equiv.Perm (Fin n))
    (p : unitInterval) :
    expectedMarkedRecords xbar p ≤ maxExpectedMarkedRecords n p :=
  Finset.le_sup' (fun x ↦ expectedMarkedRecords x p) (Finset.mem_univ xbar)

/-- Nonnegativity of `maxExpectedRecords n p`. -/
theorem maxExpectedRecords_nonneg (n : ℕ) (p : unitInterval) :
    0 ≤ maxExpectedRecords n p :=
  (expectedRecords_nonneg (1 : Equiv.Perm (Fin n)) p).trans
    (expectedRecords_le_maxExpectedRecords 1 p)

/-- Nonnegativity of `maxExpectedUnmarkedRecords n p`. -/
theorem maxExpectedUnmarkedRecords_nonneg (n : ℕ) (p : unitInterval) :
    0 ≤ maxExpectedUnmarkedRecords n p :=
  (expectedUnmarkedRecords_nonneg (1 : Equiv.Perm (Fin n)) p).trans
    (expectedUnmarkedRecords_le_maxExpectedUnmarkedRecords 1 p)

/-- Nonnegativity of `maxExpectedMarkedRecords n p`. -/
theorem maxExpectedMarkedRecords_nonneg (n : ℕ) (p : unitInterval) :
    0 ≤ maxExpectedMarkedRecords n p :=
  (expectedMarkedRecords_nonneg (1 : Equiv.Perm (Fin n)) p).trans
    (expectedMarkedRecords_le_maxExpectedMarkedRecords 1 p)

/-- A uniform upper bound on `expectedRecords xbar p` bounds `maxExpectedRecords n p`. -/
theorem maxExpectedRecords_le_of_forall {n : ℕ} {p : unitInterval} {C : ℝ}
    (h : ∀ xbar : Equiv.Perm (Fin n), expectedRecords xbar p ≤ C) :
    maxExpectedRecords n p ≤ C :=
  Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ h x

/-- A uniform upper bound on `expectedUnmarkedRecords xbar p` bounds
`maxExpectedUnmarkedRecords n p`. -/
theorem maxExpectedUnmarkedRecords_le_of_forall {n : ℕ} {p : unitInterval} {C : ℝ}
    (h : ∀ xbar : Equiv.Perm (Fin n), expectedUnmarkedRecords xbar p ≤ C) :
    maxExpectedUnmarkedRecords n p ≤ C :=
  Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ h x

/-- A uniform upper bound on `expectedMarkedRecords xbar p` bounds
`maxExpectedMarkedRecords n p`. -/
theorem maxExpectedMarkedRecords_le_of_forall {n : ℕ} {p : unitInterval} {C : ℝ}
    (h : ∀ xbar : Equiv.Perm (Fin n), expectedMarkedRecords xbar p ≤ C) :
    maxExpectedMarkedRecords n p ≤ C :=
  Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ h x

/-- Subadditivity of worst-case expected records:
`maxExpectedRecords n p ≤ maxExpectedUnmarkedRecords n p + maxExpectedMarkedRecords n p`. -/
theorem maxExpectedRecords_le_add (n : ℕ) (p : unitInterval) :
    maxExpectedRecords n p ≤ maxExpectedUnmarkedRecords n p + maxExpectedMarkedRecords n p :=
  maxExpectedRecords_le_of_forall fun xbar ↦ by
    rw [expectedRecords_eq_add]
    exact add_le_add (expectedUnmarkedRecords_le_maxExpectedUnmarkedRecords xbar p)
      (expectedMarkedRecords_le_maxExpectedMarkedRecords xbar p)

end ResultingPermutationAndRecords

section RecordEventsAndQuadrants

/-- Event $A_k$: position `k` holds an unmarked left-to-right maximum of
`markedPermApply xbar ω`. -/
def unmarkedRecordEvent {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k : Fin n) : Set (MarkedPerm n) :=
  {ω : MarkedPerm n | k ∉ ω.marked ∧ IsLTRMax (markedPermApply xbar ω) k}

/-- Event $B_{\ell, k}$: value `ℓ` sits at position `k` and is a marked left-to-right maximum of
`markedPermApply xbar ω`. -/
def markedValueRecordAtEvent {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ℓ k : Fin n) :
    Set (MarkedPerm n) :=
  {ω : MarkedPerm n |
    k ∈ ω.marked ∧ markedPermApply xbar ω k = ℓ ∧ IsLTRMax (markedPermApply xbar ω) k}

/-- Event $B_\ell$: value `ℓ` is a marked left-to-right maximum of `markedPermApply xbar ω`. -/
def markedValueRecordEvent {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ℓ : Fin n) :
    Set (MarkedPerm n) :=
  {ω : MarkedPerm n | ∃ k : Fin n, ω ∈ markedValueRecordAtEvent xbar ℓ k}

/-- Definitional characterization of `unmarkedRecordEvent`. -/
@[simp, grind =]
theorem mem_unmarkedRecordEvent_iff {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k : Fin n)
    (ω : MarkedPerm n) :
    ω ∈ unmarkedRecordEvent xbar k ↔
      k ∉ ω.marked ∧ IsLTRMax (markedPermApply xbar ω) k := Iff.rfl

/-- Definitional characterization of `markedValueRecordAtEvent`. -/
@[simp, grind =]
theorem mem_markedValueRecordAtEvent_iff {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ℓ k : Fin n)
    (ω : MarkedPerm n) :
    ω ∈ markedValueRecordAtEvent xbar ℓ k ↔
      k ∈ ω.marked ∧ markedPermApply xbar ω k = ℓ ∧ IsLTRMax (markedPermApply xbar ω) k :=
  Iff.rfl

/-- Definitional characterization of `markedValueRecordEvent`. -/
@[simp, grind =]
theorem mem_markedValueRecordEvent_iff {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ℓ : Fin n)
    (ω : MarkedPerm n) :
    ω ∈ markedValueRecordEvent xbar ℓ ↔
      ∃ k : Fin n, k ∈ ω.marked ∧ markedPermApply xbar ω k = ℓ ∧
        IsLTRMax (markedPermApply xbar ω) k := Iff.rfl

/-- Expectation of unmarked records equals $\sum_k \mathbb{P}(A_k)$. -/
theorem expectedUnmarkedRecords_eq_sum {n : ℕ} (xbar : Equiv.Perm (Fin n)) (p : unitInterval) :
    expectedUnmarkedRecords xbar p =
      ∑ k : Fin n, (markedPermMeasure n p).real (unmarkedRecordEvent xbar k) := by
  have hcast (ω : MarkedPerm n) :
      (unmarkedRecordCount xbar ω : ℝ) =
        ∑ k : Fin n, (unmarkedRecordEvent xbar k).indicator (1 : MarkedPerm n → ℝ) ω := by
    rw [unmarkedRecordCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · simp only [Nat.cast_one,
        Set.indicator_of_mem ((mem_unmarkedRecordEvent_iff xbar k ω).mpr hk), Pi.one_apply]
    · simp only [Nat.cast_zero,
        Set.indicator_of_notMem (mt (mem_unmarkedRecordEvent_iff xbar k ω).mp hk)]
  simp_rw [expectedUnmarkedRecords_def, hcast]
  rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator_one MeasurableSet.of_discrete]

/-- Expectation of marked records equals $\sum_\ell \mathbb{P}(B_\ell)$. -/
theorem expectedMarkedRecords_eq_sum_values {n : ℕ} (xbar : Equiv.Perm (Fin n))
    (p : unitInterval) :
    expectedMarkedRecords xbar p =
      ∑ ℓ : Fin n, (markedPermMeasure n p).real (markedValueRecordEvent xbar ℓ) := by
  have hcast (ω : MarkedPerm n) :
      (markedRecordCount xbar ω : ℝ) =
        ∑ ℓ : Fin n, (markedValueRecordEvent xbar ℓ).indicator (1 : MarkedPerm n → ℝ) ω := by
    rw [markedRecordCount, Finset.card_filter, Nat.cast_sum]
    have hsum_eq :
        (∑ k : Fin n,
            ((if k ∈ ω.marked ∧ IsLTRMax (markedPermApply xbar ω) k then (1 : ℕ) else 0) : ℝ)) =
          ∑ k : Fin n,
            ((if (markedPermApply xbar ω)⁻¹ k ∈ ω.marked ∧
              IsLTRMax (markedPermApply xbar ω) ((markedPermApply xbar ω)⁻¹ k)
                then (1 : ℕ) else 0) : ℝ) :=
      Fintype.sum_equiv (markedPermApply xbar ω) _ _ fun k ↦ by simp
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hsum_eq ⊢
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases hℓ : ω ∈ markedValueRecordEvent xbar ℓ
    · have hmem := hℓ
      obtain ⟨k, hkM, hkℓ, hkmax⟩ := hmem
      have hkinv : (markedPermApply xbar ω)⁻¹ ℓ = k :=
        (markedPermApply xbar ω).symm_apply_eq.mpr hkℓ.symm
      rw [Set.indicator_of_mem hℓ, Pi.one_apply, hkinv]
      simp only [hkM, hkmax, and_self, ↓reduceIte]
    · rw [Set.indicator_of_notMem hℓ]
      simp only [mem_markedValueRecordEvent_iff, not_exists] at hℓ
      have hneg : ¬ ((markedPermApply xbar ω)⁻¹ ℓ ∈ ω.marked ∧
          IsLTRMax (markedPermApply xbar ω) ((markedPermApply xbar ω)⁻¹ ℓ)) :=
        fun ⟨hM, hmax⟩ ↦ hℓ ((markedPermApply xbar ω)⁻¹ ℓ)
          ⟨hM, (markedPermApply xbar ω).apply_symm_apply ℓ, hmax⟩
      simp only [hneg, ↓reduceIte]
  simp_rw [expectedMarkedRecords_def, hcast]
  rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_indicator_one MeasurableSet.of_discrete]

/-- The events `markedValueRecordAtEvent xbar ℓ k` over `k : Fin n` are pairwise disjoint and
partition `markedValueRecordEvent xbar ℓ`. -/
theorem probReal_markedValueRecordEvent_eq_sum {n : ℕ} (xbar : Equiv.Perm (Fin n))
    (p : unitInterval) (ℓ : Fin n) :
    (markedPermMeasure n p).real (markedValueRecordEvent xbar ℓ) =
      ∑ k : Fin n, (markedPermMeasure n p).real (markedValueRecordAtEvent xbar ℓ k) := by
  have hunion : markedValueRecordEvent xbar ℓ =
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), markedValueRecordAtEvent xbar ℓ k := by
    ext ω; simp
  have hdj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun k ↦ markedValueRecordAtEvent xbar ℓ k) := by
    intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [mem_markedValueRecordAtEvent_iff] at h1 h2
    exact hne ((markedPermApply xbar ω).injective (h1.2.1.trans h2.2.1.symm))
  rw [hunion, measureReal_biUnion_finset hdj (fun _ _ ↦ MeasurableSet.of_discrete)]

/-- Quadrant $N_{1,1}$ in index space: positions `a < k` with `xbar a < ℓ`. -/
def quadN₁₁ {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun a : Fin n ↦ a < k ∧ xbar a < ℓ)

/-- Quadrant $N_{1,2}$ in index space: positions `a < k` with `ℓ < xbar a`. -/
def quadN₁₂ {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun a : Fin n ↦ a < k ∧ ℓ < xbar a)

/-- Quadrant $N_{2,1}$ in index space: positions `k < a` with `xbar a < ℓ`. -/
def quadN₂₁ {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun a : Fin n ↦ k < a ∧ xbar a < ℓ)

/-- Quadrant $N_{2,2}$ in index space: positions `k < a` with `ℓ < xbar a`. -/
def quadN₂₂ {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun a : Fin n ↦ k < a ∧ ℓ < xbar a)

/-- Cardinality of `quadN₁₁ ∪ quadN₂₁` equals `(ℓ : ℕ) - if xbar k < ℓ then 1 else 0`. -/
theorem card_quadN₁₁_add_card_quadN₂₁ {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ : Fin n) :
    #(quadN₁₁ xbar k ℓ) + #(quadN₂₁ xbar k ℓ) = (ℓ : ℕ) - if xbar k < ℓ then 1 else 0 := by
  have hunion : quadN₁₁ xbar k ℓ ∪ quadN₂₁ xbar k ℓ =
      Finset.univ.filter (fun a : Fin n ↦ a ≠ k ∧ xbar a < ℓ) := by
    ext a
    simp only [quadN₁₁, quadN₂₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy a k with h | rfl | h
    · simp [h, h.ne, h.asymm]
    · simp
    · simp [h, h.ne', h.asymm]
  have hdj : Disjoint (quadN₁₁ xbar k ℓ) (quadN₂₁ xbar k ℓ) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [quadN₁₁, quadN₂₁, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2.1 h2.2.1
  rw [← Finset.card_union_of_disjoint hdj, hunion]
  have hmap :
      (Finset.univ.filter (fun a : Fin n ↦ a ≠ k ∧ xbar a < ℓ)).image xbar =
        (Finset.Iio ℓ).erase (xbar k) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.mem_Iio]
    refine ⟨fun ⟨a, ⟨hak, haℓ⟩, hav⟩ ↦ ⟨hav ▸ xbar.injective.ne hak, hav ▸ haℓ⟩,
      fun ⟨hvk, hvℓ⟩ ↦ ⟨xbar⁻¹ v, ⟨fun heq ↦ hvk ?_, by simpa using hvℓ⟩, by simp⟩⟩
    exact (xbar.apply_symm_apply v).symm.trans (congrArg xbar heq)
  rw [← Finset.card_image_of_injective _ xbar.injective, hmap]
  by_cases hk : xbar k < ℓ
  · rw [Finset.card_erase_of_mem (Finset.mem_Iio.mpr hk), Fin.card_Iio]
    simp only [hk, ↓reduceIte]
  · rw [Finset.erase_eq_of_notMem (by simpa using hk), Fin.card_Iio]
    simp only [hk, ↓reduceIte, Nat.sub_zero]

/-- At `ℓ = xbar k`, `#(quadN₁₁) + #(quadN₂₁) = (xbar k : ℕ)`. -/
@[simp]
theorem card_quadN₁₁_add_card_quadN₂₁_self {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k : Fin n) :
    #(quadN₁₁ xbar k (xbar k)) + #(quadN₂₁ xbar k (xbar k)) = (xbar k : ℕ) := by
  simp [card_quadN₁₁_add_card_quadN₂₁]

/-- Exact combinatorial characterization of `unmarkedRecordEvent xbar k`:
position `k` is unmarked, all elements in `quadN₁₂ xbar k (xbar k)` are marked, and no marked
position before `k` is mapped by `ω.perm` to a marked element with value `> xbar k`. -/
theorem mem_unmarkedRecordEvent_iff_quad {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k : Fin n)
    (ω : MarkedPerm n) :
    ω ∈ unmarkedRecordEvent xbar k ↔
      k ∉ ω.marked ∧ quadN₁₂ xbar k (xbar k) ⊆ ω.marked ∧
        ∀ (j : Fin n) (hj : j ∈ ω.marked), j < k →
          (ω.perm ⟨j, hj⟩).1 ∉ Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u) := by
  refine ⟨fun ⟨hk, hmax⟩ ↦ ⟨hk, ?_, ?_⟩, fun ⟨hk, h12, hperm⟩ ↦ ⟨hk, fun j hjk ↦ ?_⟩⟩
  · intro a ha
    obtain ⟨hak, hxa⟩ := (Finset.mem_filter.mp ha).2
    by_contra haM
    have hlt := hmax a hak
    rw [markedPermApply_of_notMem _ haM, markedPermApply_of_notMem _ hk] at hlt
    exact lt_asymm hlt hxa
  · intro j hj hjk hmem
    have hlt := hmax j hjk
    rw [markedPermApply_of_mem _ hj, markedPermApply_of_notMem _ hk] at hlt
    exact lt_asymm hlt (Finset.mem_filter.mp hmem).2
  · rw [markedPermApply_of_notMem _ hk]
    by_cases hj : j ∈ ω.marked
    · rw [markedPermApply_of_mem _ hj]
      have hnot := hperm j hj hjk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      refine lt_of_le_of_ne hnot fun heq ↦ ?_
      have hjk_eq : (ω.perm ⟨j, hj⟩).1 = k := xbar.injective heq
      exact hk (hjk_eq ▸ (ω.perm ⟨j, hj⟩).2)
    · rw [markedPermApply_of_notMem _ hj]
      by_contra hle
      simp only [not_lt] at hle
      rcases eq_or_lt_of_le hle with heq | hgt
      · exact hjk.ne (xbar.injective heq).symm
      · exact hj (h12 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hgt⟩))

end RecordEventsAndQuadrants

end Papers.arxiv_2501_06905
