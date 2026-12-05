module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Aragão, "Propositional Measure
   Logic", arXiv:2505.14693, https://arxiv.org/abs/2505.14693. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2505_14693.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fintype.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propositional Measure Logic: Sample Spaces, Weight Allotments, and Logical Measure

This module formalizes Definitions 6–11 of Francisco Aragão, *Propositional Measure Logic*
(`arXiv:2505.14693`, `main.tex:266-388`):

- Standard measurable spaces and measures (Definitions 6–7, `def:sigmaalgebra` and `def:measure`,
  `main.tex:266-285`), directly reusing Mathlib's `MeasurableSpace`, `MeasureTheory.Measure`,
  `MeasureTheory.IsProbabilityMeasure`, and `PMF`.
- Aleatory elementary events (`AleatoryEvent`, Definition 8, `def:AleatoryEvent`,
  `main.tex:294-299`) and the sample space `Ω_φ = A_φ` (`SampleSpace`, Definition 9,
  `def:SampleSpace`, `main.tex:304-308`).
- Basic weight distributions (`BasicWeightDist`) and their recursive extension to well-formed
  sequences (`weightAllotment`, Definition 10, `main.tex:342-356`).
- The Logical Measure `μ(φ) = ∑_{s ∈ J_φ} p(s)` (`logicalMeasure`, Definition 11,
  `def:LogicalMeasure`, `main.tex:374-388`), its realization as a genuine Mathlib probability
  measure (`sampleMeasure`, `logicalMeasure_eq_sampleMeasure_real`), its normalization and bounds
  (`0 ≤ μ(φ) ≤ 1`), its exact recursive calculus on connectives, its Dirac-valuation reduction to
  classical truth, and its strict-interior property on non-degenerate atomic distributions.
-/

public section

namespace Papers.arxiv_2505_14693

universe u

/-! ### Definitions 6–9: Measurable Spaces, Aleatory Elementary Events, and Sample Spaces -/

/-- An aleatory elementary event of a formula `φ` over a finite collection `C` of classical truth
valuations is a well-formed sequence generated from `C` and associated with `φ` (Definition 8,
`def:AleatoryEvent`, `main.tex:294-299`). -/
@[ext]
structure AleatoryEvent {Atom : Type u} (C : Finset (Valuation Atom)) (φ : Formula Atom) where
  /-- The underlying well-formed sequence `s ∈ A_φ`. -/
  seq : WFS (Valuation Atom)
  /-- Witness that `seq` belongs to the associated-sequence set `A_φ` over `C`. -/
  mem_associated : seq ∈ associatedFinset C φ

/-- The sample space `Ω_φ` for a formula `φ` over `C` is the type of all aleatory elementary
events of `φ` (Definition 9, `def:SampleSpace`, `main.tex:304-308`). -/
abbrev SampleSpace {Atom : Type u} (C : Finset (Valuation Atom)) (φ : Formula Atom) : Type u :=
  AleatoryEvent C φ

/-- Canonical equivalence between `SampleSpace C φ` and `{s // s ∈ associatedFinset C φ}`. -/
def sampleSpaceEquiv {Atom : Type u} (C : Finset (Valuation Atom)) (φ : Formula Atom) :
    SampleSpace C φ ≃ {s : WFS (Valuation Atom) // s ∈ associatedFinset C φ} where
  toFun e := ⟨e.seq, e.mem_associated⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sample space `Ω_φ` is finite for every finite valuation collection `C`. -/
instance instFintypeAleatoryEvent {Atom : Type u} (C : Finset (Valuation Atom))
    (φ : Formula Atom) : Fintype (AleatoryEvent C φ) :=
  Fintype.ofEquiv {s : WFS (Valuation Atom) // s ∈ associatedFinset C φ}
    (sampleSpaceEquiv C φ).symm

/-- The discrete `σ`-algebra `𝒫(Ω_φ)` on the finite sample space `Ω_φ` (Definitions 6 and 9,
`def:sigmaalgebra` and `def:SampleSpace`, `main.tex:266-269, 304-308`). -/
instance instMeasurableSpaceAleatoryEvent {Atom : Type u} (C : Finset (Valuation Atom))
    (φ : Formula Atom) : MeasurableSpace (AleatoryEvent C φ) := ⊤

/-- Every subset of the discrete sample space `Ω_φ` is measurable. -/
instance instDiscreteMeasurableSpaceAleatoryEvent {Atom : Type u} (C : Finset (Valuation Atom))
    (φ : Formula Atom) : DiscreteMeasurableSpace (AleatoryEvent C φ) :=
  ⟨fun _ ↦ trivial⟩

/-! ### Definition 10: Basic Weight Distributions and Weight Allotment -/

/-- A Basic Weight Distribution (BPD) `p̄` over a finite collection `C` of classical truth
valuations (Definition 10, `main.tex:342-356`): a nonnegative map supported on `C`
summing to `1`. -/
@[ext]
structure BasicWeightDist (Atom : Type u) where
  /-- The finite collection `C` of classical truth valuations. -/
  valuations : Finset (Valuation Atom)
  /-- The basic weight distribution `p̄ : Valuation Atom → ℝ`. -/
  weight : Valuation Atom → ℝ
  /-- Nonnegativity: `0 ≤ p̄(v)` for all `v`. -/
  weight_nonneg : ∀ v, 0 ≤ weight v
  /-- Support condition: `p̄(v) = 0` outside `C`. -/
  weight_eq_zero_of_notMem : ∀ v, v ∉ valuations → weight v = 0
  /-- Normalization: `∑ v ∈ C, p̄(v) = 1`. -/
  sum_weight_eq_one : ∑ v ∈ valuations, weight v = 1

namespace BasicWeightDist

variable {Atom : Type u}

/-- Every basic weight distribution has a non-empty collection of truth valuations. -/
theorem valuations_nonempty (bpd : BasicWeightDist Atom) : bpd.valuations.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := bpd.sum_weight_eq_one
  rw [h, Finset.sum_empty] at hsum
  norm_num at hsum

/-- Every basic weight satisfies `p̄(v) ≤ 1` (`main.tex:343`). -/
theorem weight_le_one (bpd : BasicWeightDist Atom) (v : Valuation Atom) :
    bpd.weight v ≤ 1 := by
  by_cases hv : v ∈ bpd.valuations
  · calc
      bpd.weight v ≤ ∑ u ∈ bpd.valuations, bpd.weight u :=
        Finset.single_le_sum (fun u _ ↦ bpd.weight_nonneg u) hv
      _ = 1 := bpd.sum_weight_eq_one
  · rw [bpd.weight_eq_zero_of_notMem v hv]
    norm_num

/-- Every basic weight lies in `[0, 1]` (`main.tex:343`). -/
theorem weight_mem_Icc (bpd : BasicWeightDist Atom) (v : Valuation Atom) :
    bpd.weight v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bpd.weight_nonneg v, bpd.weight_le_one v⟩

/-- Every basic weight distribution assigns strictly positive weight to at least one valuation
in `C`. -/
theorem exists_pos_weight (bpd : BasicWeightDist Atom) :
    ∃ v ∈ bpd.valuations, 0 < bpd.weight v := by
  by_contra h
  push Not at h
  have hzero : ∀ v ∈ bpd.valuations, bpd.weight v = 0 := fun v hv ↦
    le_antisymm (h v hv) (bpd.weight_nonneg v)
  have hsum := bpd.sum_weight_eq_one
  rw [Finset.sum_eq_zero hzero] at hsum
  norm_num at hsum

/-- The Dirac (deterministic) basic weight distribution concentrated on a single classical truth
valuation `v`. -/
noncomputable def dirac (v : Valuation Atom) : BasicWeightDist Atom where
  valuations := {v}
  weight u := by
    classical
    exact if u = v then 1 else 0
  weight_nonneg u := by
    classical
    split_ifs <;> norm_num
  weight_eq_zero_of_notMem u hu := by
    classical
    have hne : u ≠ v := by simpa using hu
    simp [hne]
  sum_weight_eq_one := by
    classical
    simp

@[simp]
theorem dirac_valuations (v : Valuation Atom) : (dirac v).valuations = {v} := by rfl

@[simp]
theorem dirac_weight_self (v : Valuation Atom) : (dirac v).weight v = 1 := by
  classical
  simp [dirac]

/-- Weight assigned by `dirac v` to any valuation `u`. -/
theorem dirac_weight (v u : Valuation Atom) [Decidable (u = v)] :
    (dirac v).weight u = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst h
    simp
  · have hu : u ∉ (dirac v).valuations := by simp [h]
    rw [(dirac v).weight_eq_zero_of_notMem u hu]
    simp [h]

/-- Two-valuation basic weight distribution assigning weight `1 - p` to `v₀` and weight `p` to
`v₁` (for distinct `v₀ ≠ v₁` and `p ∈ [0, 1]`). -/
noncomputable def twoPoint (v₀ v₁ : Valuation Atom) (hne : v₀ ≠ v₁) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : BasicWeightDist Atom where
  valuations := by
    classical
    exact {v₀, v₁}
  weight u := by
    classical
    exact if u = v₀ then 1 - p else if u = v₁ then p else 0
  weight_nonneg u := by
    classical
    split_ifs <;> linarith
  weight_eq_zero_of_notMem u hu := by
    classical
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    simp [hu.1, hu.2]
  sum_weight_eq_one := by
    classical
    rw [Finset.sum_pair hne]
    simp [hne.symm]

@[simp]
theorem twoPoint_weight_left (v₀ v₁ : Valuation Atom) (hne : v₀ ≠ v₁) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPoint v₀ v₁ hne p hp0 hp1).weight v₀ = 1 - p := by
  classical
  simp [twoPoint]

@[simp]
theorem twoPoint_weight_right (v₀ v₁ : Valuation Atom) (hne : v₀ ≠ v₁) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPoint v₀ v₁ hne p hp0 hp1).weight v₁ = p := by
  classical
  simp [twoPoint, hne.symm]

/-- Membership characterization for the support collection of `twoPoint`. -/
theorem mem_twoPoint_valuations_iff (v₀ v₁ : Valuation Atom) (hne : v₀ ≠ v₁) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Valuation Atom) :
    u ∈ (twoPoint v₀ v₁ hne p hp0 hp1).valuations ↔ u = v₀ ∨ u = v₁ := by
  classical
  simp [twoPoint]

/-- Canonical Mathlib `PMF` over `Valuation Atom` induced by a `BasicWeightDist`. -/
noncomputable def toPMF (bpd : BasicWeightDist Atom) : PMF (Valuation Atom) :=
  ⟨fun v ↦ ENNReal.ofReal (bpd.weight v), by
    have hfin : ∑ v ∈ bpd.valuations, ENNReal.ofReal (bpd.weight v) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ bpd.weight_nonneg v), bpd.sum_weight_eq_one,
        ENNReal.ofReal_one]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero (fun v hv ↦ by
      rw [bpd.weight_eq_zero_of_notMem v hv, ENNReal.ofReal_zero])⟩

@[simp]
theorem toPMF_apply (bpd : BasicWeightDist Atom) (v : Valuation Atom) :
    bpd.toPMF v = ENNReal.ofReal (bpd.weight v) := by rfl

end BasicWeightDist

/-- The Weight Allotment `p(s)` extending a basic weight function `w : Valuation Atom → ℝ` to all
well-formed sequences by multiplying weights at binary nodes (Definition 10,
`main.tex:345-356`). -/
def weightAllotment {Atom : Type u} (w : Valuation Atom → ℝ) : WFS (Valuation Atom) → ℝ
  | .leaf v => w v
  | .pair s₁ s₂ => weightAllotment w s₁ * weightAllotment w s₂

@[simp]
theorem weightAllotment_leaf {Atom : Type u} (w : Valuation Atom → ℝ) (v : Valuation Atom) :
    weightAllotment w (.leaf v) = w v := by rfl

@[simp]
theorem weightAllotment_pair {Atom : Type u} (w : Valuation Atom → ℝ)
    (s₁ s₂ : WFS (Valuation Atom)) :
    weightAllotment w (.pair s₁ s₂) = weightAllotment w s₁ * weightAllotment w s₂ := by rfl

/-- Weight allotment is nonnegative whenever the underlying basic weight function is
nonnegative. -/
theorem weightAllotment_nonneg {Atom : Type u} {w : Valuation Atom → ℝ}
    (hw : ∀ v, 0 ≤ w v) (s : WFS (Valuation Atom)) : 0 ≤ weightAllotment w s := by
  induction s with
  | leaf v => exact hw v
  | pair s₁ s₂ ih₁ ih₂ =>
    rw [weightAllotment_pair]
    exact mul_nonneg ih₁ ih₂

/-- The weight of the constant-valuation sequence `constWFS v φ` is `w(v)^{leafCount(φ)}`. -/
theorem weightAllotment_constWFS {Atom : Type u} (w : Valuation Atom → ℝ) (v : Valuation Atom)
    (φ : Formula Atom) :
    weightAllotment w (constWFS v φ) = w v ^ φ.leafCount := by
  induction φ with
  | atom _ =>
    simp
  | neg _ ih =>
    simpa using ih
  | or _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂, pow_add]
  | imp _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂, pow_add]

/-- The sum of weights over all `φ`-associated sequences in `C` equals
`(∑ v ∈ C, w v)^{leafCount(φ)}`. -/
theorem sum_associatedFinset_weightAllotment {Atom : Type u} (C : Finset (Valuation Atom))
    (w : Valuation Atom → ℝ) (φ : Formula Atom) :
    ∑ s ∈ associatedFinset C φ, weightAllotment w s = (∑ v ∈ C, w v) ^ φ.leafCount := by
  induction φ with
  | atom _ =>
    simp [associatedFinset_atom]
  | neg _ ih =>
    simpa [associatedFinset_neg] using ih
  | or α β ih₁ ih₂ =>
    rw [associatedFinset_or, Finset.sum_map, Formula.leafCount_or, pow_add, ← ih₁, ← ih₂]
    simp only [Function.Embedding.coeFn_mk, weightAllotment_pair]
    rw [Finset.sum_product, Finset.sum_mul_sum]
  | imp α β ih₁ ih₂ =>
    rw [associatedFinset_imp, Finset.sum_map, Formula.leafCount_imp, pow_add, ← ih₁, ← ih₂]
    simp only [Function.Embedding.coeFn_mk, weightAllotment_pair]
    rw [Finset.sum_product, Finset.sum_mul_sum]

/-- Normalization of the sample space `A_φ`: `∑_{s ∈ A_φ} p(s) = 1` for every basic weight
distribution and formula (`main.tex:386`). -/
theorem sum_associatedFinset_weightAllotment_eq_one {Atom : Type u} (bpd : BasicWeightDist Atom)
    (φ : Formula Atom) :
    ∑ s ∈ associatedFinset bpd.valuations φ, weightAllotment bpd.weight s = 1 := by
  rw [sum_associatedFinset_weightAllotment, bpd.sum_weight_eq_one, one_pow]

/-! ### Definition 11: Logical Measure and Mathlib Probability Measure Realization -/

/-- The Logical Measure `μ(φ) = ∑_{s ∈ J_φ} p(s)` of a formula `φ` under a basic weight
distribution `bpd` (Definition 11, `def:LogicalMeasure`, `main.tex:374-383`). -/
def logicalMeasure {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom) : ℝ :=
  ∑ s ∈ justifyingFinset bpd.valuations φ, weightAllotment bpd.weight s

/-- The canonical Mathlib `PMF` on the sample space `Ω_φ = A_φ` assigning each aleatory
elementary event `e` its weight allotment `p(e.seq)`. -/
noncomputable def samplePMF {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom) :
    PMF (SampleSpace bpd.valuations φ) :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (weightAllotment bpd.weight e.seq)) (by
    have hsum :
        ∑ e : SampleSpace bpd.valuations φ, weightAllotment bpd.weight e.seq = 1 := by
      have h1 :
          ∑ e : SampleSpace bpd.valuations φ, weightAllotment bpd.weight e.seq =
            ∑ s : {s // s ∈ associatedFinset bpd.valuations φ}, weightAllotment bpd.weight s.1 :=
        Fintype.sum_equiv (sampleSpaceEquiv bpd.valuations φ) _ _ (fun _ ↦ rfl)
      rw [h1, Finset.sum_coe_sort (associatedFinset bpd.valuations φ)]
      exact sum_associatedFinset_weightAllotment_eq_one bpd φ
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ weightAllotment_nonneg bpd.weight_nonneg e.seq),
      hsum, ENNReal.ofReal_one])

@[simp]
theorem samplePMF_apply {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom)
    (e : SampleSpace bpd.valuations φ) :
    samplePMF bpd φ e = ENNReal.ofReal (weightAllotment bpd.weight e.seq) := by
  simp [samplePMF]

/-- The canonical Mathlib probability measure on the measurable space `(Ω_φ, 𝒫(Ω_φ))` induced by
the weight allotment `p` (connecting Definitions 6–11 to `MeasureTheory.Measure`). -/
noncomputable def sampleMeasure {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom) :
    MeasureTheory.Measure (SampleSpace bpd.valuations φ) :=
  (samplePMF bpd φ).toMeasure

/-- `sampleMeasure bpd φ` is a genuine Mathlib probability measure on `Ω_φ`. -/
instance instIsProbabilityMeasureSampleMeasure {Atom : Type u} (bpd : BasicWeightDist Atom)
    (φ : Formula Atom) : MeasureTheory.IsProbabilityMeasure (sampleMeasure bpd φ) :=
  PMF.toMeasure.isProbabilityMeasure (samplePMF bpd φ)

/-- The logical measure `μ(φ)` equals the real probability assigned by the Mathlib probability
measure `sampleMeasure bpd φ` to the justifying event `{e ∈ Ω_φ | Justifies e.seq φ}`. -/
theorem logicalMeasure_eq_sampleMeasure_real {Atom : Type u} (bpd : BasicWeightDist Atom)
    (φ : Formula Atom) :
    logicalMeasure bpd φ =
      (sampleMeasure bpd φ).real {e : SampleSpace bpd.valuations φ | Justifies e.seq φ} := by
  rw [MeasureTheory.Measure.real, sampleMeasure, PMF.toMeasure_apply_fintype]
  have htsum :
      ∑ e : SampleSpace bpd.valuations φ,
          ({e : SampleSpace bpd.valuations φ | Justifies e.seq φ}.indicator (samplePMF bpd φ)) e =
        ENNReal.ofReal (logicalMeasure bpd φ) := by
    have hleft :
        ∑ e : SampleSpace bpd.valuations φ,
            ({e : SampleSpace bpd.valuations φ | Justifies e.seq φ}.indicator
              (samplePMF bpd φ)) e =
          ∑ e ∈ Finset.univ.filter (fun e : SampleSpace bpd.valuations φ ↦ Justifies e.seq φ),
            ENNReal.ofReal (weightAllotment bpd.weight e.seq) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun e _ ↦ ?_)
      by_cases h : Justifies e.seq φ
      · simp [Set.indicator_of_mem, h]
      · simp [Set.indicator_of_notMem, h]
    rw [hleft, ← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦
      weightAllotment_nonneg bpd.weight_nonneg e.seq)]
    congr 1
    rw [logicalMeasure, justifyingFinset_eq_filter]
    refine Finset.sum_bij (fun e _ ↦ e.seq) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_filter.mpr ⟨e.mem_associated, he⟩
    · intro e₁ _ e₂ _ h
      exact AleatoryEvent.ext h
    · intro s hs
      simp only [Finset.mem_filter] at hs
      exact ⟨⟨s, hs.1⟩, by simp [hs.2], rfl⟩
    · intro _ _
      rfl
  rw [htsum, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg (fun s _ ↦ weightAllotment_nonneg bpd.weight_nonneg s)

/-- Nonnegativity of the logical measure: `0 ≤ μ(φ)` (`main.tex:387`). -/
theorem logicalMeasure_nonneg {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom) :
    0 ≤ logicalMeasure bpd φ :=
  Finset.sum_nonneg (fun s _ ↦ weightAllotment_nonneg bpd.weight_nonneg s)

/-- Every justifying sequence `s ∈ J_φ` contributes a lower bound `p(s) ≤ μ(φ)`. -/
theorem weightAllotment_le_logicalMeasure {Atom : Type u} (bpd : BasicWeightDist Atom)
    {φ : Formula Atom} {s : WFS (Valuation Atom)}
    (hs : s ∈ justifyingFinset bpd.valuations φ) :
    weightAllotment bpd.weight s ≤ logicalMeasure bpd φ :=
  Finset.single_le_sum (fun t _ ↦ weightAllotment_nonneg bpd.weight_nonneg t) hs

/-- Upper bound of the logical measure: `μ(φ) ≤ 1` (`main.tex:386`). -/
theorem logicalMeasure_le_one {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom) :
    logicalMeasure bpd φ ≤ 1 := by
  calc
    logicalMeasure bpd φ
      ≤ ∑ s ∈ associatedFinset bpd.valuations φ, weightAllotment bpd.weight s :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (justifyingFinset_subset_associatedFinset bpd.valuations φ)
          (fun s _ _ ↦ weightAllotment_nonneg bpd.weight_nonneg s)
    _ = 1 := sum_associatedFinset_weightAllotment_eq_one bpd φ

/-- Every logical measure value lies in `[0, 1]` (`main.tex:386-387`). -/
theorem logicalMeasure_mem_Icc {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom) :
    logicalMeasure bpd φ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨logicalMeasure_nonneg bpd φ, logicalMeasure_le_one bpd φ⟩

/-- Sum of weights of non-justifying associated sequences equals `1 - μ(φ)`. -/
private theorem sum_filter_not_justifies {Atom : Type u} (bpd : BasicWeightDist Atom)
    (φ : Formula Atom) :
    ∑ s ∈ (associatedFinset bpd.valuations φ).filter (fun s ↦ ¬ Justifies s φ),
        weightAllotment bpd.weight s =
      1 - logicalMeasure bpd φ := by
  have hpart := Finset.sum_filter_add_sum_filter_not (associatedFinset bpd.valuations φ)
    (fun s ↦ Justifies s φ) (weightAllotment bpd.weight)
  rw [sum_associatedFinset_weightAllotment_eq_one bpd φ, ← justifyingFinset_eq_filter] at hpart
  have hsum : logicalMeasure bpd φ +
      ∑ s ∈ (associatedFinset bpd.valuations φ).filter (fun s ↦ ¬ Justifies s φ),
        weightAllotment bpd.weight s = 1 := hpart
  linarith

/-! ### Exact Recursive Calculus of `logicalMeasure` -/

/-- For an atomic formula `A`, `μ(A)` is the sum of basic weights of valuations making `A` true. -/
theorem logicalMeasure_atom {Atom : Type u} (bpd : BasicWeightDist Atom) (a : Atom) :
    logicalMeasure bpd (.atom a) =
      ∑ v ∈ bpd.valuations.filter (fun v ↦ v a = true), bpd.weight v := by
  rw [logicalMeasure, justifyingFinset_eq_filter, associatedFinset_atom, Finset.filter_map,
    Finset.sum_map]
  rfl

/-- Negation law for the logical measure: `μ(¬α) = 1 - μ(α)`. -/
theorem logicalMeasure_neg {Atom : Type u} (bpd : BasicWeightDist Atom) (α : Formula Atom) :
    logicalMeasure bpd (.neg α) = 1 - logicalMeasure bpd α := by
  have hneg :
      justifyingFinset bpd.valuations (.neg α) =
        (associatedFinset bpd.valuations α).filter (fun s ↦ ¬ Justifies s α) := by
    ext s
    rw [justifyingFinset_eq_filter, associatedFinset_neg]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hs, hj⟩
      have ha : Associated α s := (mem_associatedFinset_iff.mp hs).2
      exact ⟨hs, (justifies_neg_iff ha).mp hj⟩
    · rintro ⟨hs, hnj⟩
      have ha : Associated α s := (mem_associatedFinset_iff.mp hs).2
      exact ⟨hs, (justifies_neg_iff ha).mpr hnj⟩
  rw [logicalMeasure, hneg, sum_filter_not_justifies]

/-- Complement-product form of the disjunction law: `μ(α ∨ β) = 1 - (1 - μ(α)) (1 - μ(β))`. -/
theorem logicalMeasure_or_eq_one_sub {Atom : Type u} (bpd : BasicWeightDist Atom)
    (α β : Formula Atom) :
    logicalMeasure bpd (.or α β) =
      1 - (1 - logicalMeasure bpd α) * (1 - logicalMeasure bpd β) := by
  have hcomp := sum_filter_not_justifies bpd (.or α β)
  rw [associatedFinset_or, Finset.filter_map, Finset.sum_map] at hcomp
  have hfilt :
      (associatedFinset bpd.valuations α ×ˢ associatedFinset bpd.valuations β).filter
          (fun p ↦ ¬ Justifies (WFS.pair p.1 p.2) (.or α β)) =
        (associatedFinset bpd.valuations α).filter (fun s₁ ↦ ¬ Justifies s₁ α) ×ˢ
          (associatedFinset bpd.valuations β).filter (fun s₂ ↦ ¬ Justifies s₂ β) := by
    ext ⟨s₁, s₂⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hs₁, hs₂⟩, hnj⟩
      have ha₁ : Associated α s₁ := (mem_associatedFinset_iff.mp hs₁).2
      have ha₂ : Associated β s₂ := (mem_associatedFinset_iff.mp hs₂).2
      rw [justifies_or_pair_iff ha₁ ha₂] at hnj
      push Not at hnj
      exact ⟨⟨hs₁, hnj.1⟩, ⟨hs₂, hnj.2⟩⟩
    · rintro ⟨⟨hs₁, hnj₁⟩, ⟨hs₂, hnj₂⟩⟩
      have ha₁ : Associated α s₁ := (mem_associatedFinset_iff.mp hs₁).2
      have ha₂ : Associated β s₂ := (mem_associatedFinset_iff.mp hs₂).2
      refine ⟨⟨hs₁, hs₂⟩, ?_⟩
      rw [justifies_or_pair_iff ha₁ ha₂]
      push Not
      exact ⟨hnj₁, hnj₂⟩
  have hsum :
      ∑ p ∈ (associatedFinset bpd.valuations α ×ˢ associatedFinset bpd.valuations β).filter
            (fun p ↦ ¬ Justifies (WFS.pair p.1 p.2) (.or α β)),
          weightAllotment bpd.weight (WFS.pair p.1 p.2) =
        (1 - logicalMeasure bpd α) * (1 - logicalMeasure bpd β) := by
    rw [hfilt]
    simp only [weightAllotment_pair]
    rw [Finset.sum_product, ← Finset.sum_mul_sum, sum_filter_not_justifies,
      sum_filter_not_justifies]
  simp only [Function.Embedding.coeFn_mk, Function.comp_def] at hcomp
  rw [hsum] at hcomp
  linarith

/-- Disjunction law for the logical measure: `μ(α ∨ β) = μ(α) + μ(β) - μ(α) μ(β)`. -/
theorem logicalMeasure_or {Atom : Type u} (bpd : BasicWeightDist Atom) (α β : Formula Atom) :
    logicalMeasure bpd (.or α β) =
      logicalMeasure bpd α + logicalMeasure bpd β -
        logicalMeasure bpd α * logicalMeasure bpd β := by
  rw [logicalMeasure_or_eq_one_sub]
  ring

/-- Implication law for the logical measure: `μ(α → β) = 1 - μ(α) (1 - μ(β))`. -/
theorem logicalMeasure_imp {Atom : Type u} (bpd : BasicWeightDist Atom) (α β : Formula Atom) :
    logicalMeasure bpd (.imp α β) =
      1 - logicalMeasure bpd α * (1 - logicalMeasure bpd β) := by
  have hcomp := sum_filter_not_justifies bpd (.imp α β)
  rw [associatedFinset_imp, Finset.filter_map, Finset.sum_map] at hcomp
  have hfilt :
      (associatedFinset bpd.valuations α ×ˢ associatedFinset bpd.valuations β).filter
          (fun p ↦ ¬ Justifies (WFS.pair p.1 p.2) (.imp α β)) =
        justifyingFinset bpd.valuations α ×ˢ
          (associatedFinset bpd.valuations β).filter (fun s₂ ↦ ¬ Justifies s₂ β) := by
    ext ⟨s₁, s₂⟩
    rw [justifyingFinset_eq_filter]
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hs₁, hs₂⟩, hnj⟩
      have ha₁ : Associated α s₁ := (mem_associatedFinset_iff.mp hs₁).2
      have ha₂ : Associated β s₂ := (mem_associatedFinset_iff.mp hs₂).2
      rw [justifies_imp_pair_iff ha₁ ha₂] at hnj
      push Not at hnj
      exact ⟨⟨hs₁, hnj.1⟩, ⟨hs₂, hnj.2⟩⟩
    · rintro ⟨⟨hs₁, hj₁⟩, ⟨hs₂, hnj₂⟩⟩
      have ha₁ : Associated α s₁ := (mem_associatedFinset_iff.mp hs₁).2
      have ha₂ : Associated β s₂ := (mem_associatedFinset_iff.mp hs₂).2
      refine ⟨⟨hs₁, hs₂⟩, ?_⟩
      rw [justifies_imp_pair_iff ha₁ ha₂]
      push Not
      exact ⟨hj₁, hnj₂⟩
  have hsum :
      ∑ p ∈ (associatedFinset bpd.valuations α ×ˢ associatedFinset bpd.valuations β).filter
            (fun p ↦ ¬ Justifies (WFS.pair p.1 p.2) (.imp α β)),
          weightAllotment bpd.weight (WFS.pair p.1 p.2) =
        logicalMeasure bpd α * (1 - logicalMeasure bpd β) := by
    rw [hfilt]
    simp only [weightAllotment_pair]
    rw [Finset.sum_product, ← Finset.sum_mul_sum, sum_filter_not_justifies]
    rfl
  simp only [Function.Embedding.coeFn_mk, Function.comp_def] at hcomp
  rw [hsum] at hcomp
  linarith

/-- Conjunction law for the logical measure: `μ(α ∧ β) = μ(α) μ(β)`. -/
theorem logicalMeasure_and {Atom : Type u} (bpd : BasicWeightDist Atom) (α β : Formula Atom) :
    logicalMeasure bpd (α.and β) = logicalMeasure bpd α * logicalMeasure bpd β := by
  rw [Formula.and_eq_neg_or_neg, logicalMeasure_neg, logicalMeasure_or_eq_one_sub,
    logicalMeasure_neg, logicalMeasure_neg]
  ring

/-! ### Dirac-Valuation Reduction and Strict-Interior Behavior -/

/-- On a Dirac basic weight distribution `dirac v`, the logical measure is `{0, 1}`-valued and
coincides with classical Boolean evaluation `φ.evalCL v`. -/
theorem logicalMeasure_dirac {Atom : Type u} (v : Valuation Atom) (φ : Formula Atom) :
    logicalMeasure (BasicWeightDist.dirac v) φ = if φ.evalCL v = true then 1 else 0 := by
  induction φ with
  | atom a =>
    rw [logicalMeasure_atom, BasicWeightDist.dirac_valuations, Formula.evalCL_atom]
    by_cases h : v a = true
    · simp [Finset.filter_singleton, h]
    · simp [Finset.filter_singleton, h]
  | neg α ih =>
    rw [logicalMeasure_neg, ih, Formula.evalCL_neg]
    cases α.evalCL v <;> norm_num
  | or α β ih₁ ih₂ =>
    rw [logicalMeasure_or, ih₁, ih₂, Formula.evalCL_or]
    cases α.evalCL v <;> cases β.evalCL v <;> norm_num
  | imp α β ih₁ ih₂ =>
    rw [logicalMeasure_imp, ih₁, ih₂, Formula.evalCL_imp]
    cases α.evalCL v <;> cases β.evalCL v <;> norm_num

/-- A formula has logical measure `1` under `dirac v` if and only if `v` classically satisfies
it. -/
theorem logicalMeasure_dirac_eq_one_iff {Atom : Type u} (v : Valuation Atom) (φ : Formula Atom) :
    logicalMeasure (BasicWeightDist.dirac v) φ = 1 ↔ φ.evalCL v = true := by
  rw [logicalMeasure_dirac]
  split_ifs with h <;> simp [h]

/-- A formula has logical measure `≥ 1` under `dirac v` if and only if `v` classically satisfies
it. -/
theorem one_le_logicalMeasure_dirac_iff {Atom : Type u} (v : Valuation Atom) (φ : Formula Atom) :
    1 ≤ logicalMeasure (BasicWeightDist.dirac v) φ ↔ φ.evalCL v = true := by
  rw [logicalMeasure_dirac]
  split_ifs with h <;> norm_num [h]

/-- If every atomic formula has logical measure strictly in `(0, 1)`, then every formula `φ`
has logical measure strictly in `(0, 1)`. -/
theorem logicalMeasure_mem_Ioo_of_atoms {Atom : Type u} (bpd : BasicWeightDist Atom)
    (hatoms : ∀ a : Atom, 0 < logicalMeasure bpd (.atom a) ∧ logicalMeasure bpd (.atom a) < 1)
    (φ : Formula Atom) :
    0 < logicalMeasure bpd φ ∧ logicalMeasure bpd φ < 1 := by
  induction φ with
  | atom a => exact hatoms a
  | neg α ih =>
    rw [logicalMeasure_neg]
    constructor <;> linarith
  | or α β ih₁ ih₂ =>
    rw [logicalMeasure_or_eq_one_sub]
    have h1 : 0 < 1 - logicalMeasure bpd α := by linarith
    have h2 : 0 < 1 - logicalMeasure bpd β := by linarith
    have h3 : 1 - logicalMeasure bpd α < 1 := by linarith
    have h4 : 1 - logicalMeasure bpd β < 1 := by linarith
    have hprod_pos : 0 < (1 - logicalMeasure bpd α) * (1 - logicalMeasure bpd β) :=
      mul_pos h1 h2
    have hprod_lt : (1 - logicalMeasure bpd α) * (1 - logicalMeasure bpd β) < 1 := by
      nlinarith
    constructor <;> linarith
  | imp α β ih₁ ih₂ =>
    rw [logicalMeasure_imp]
    have h2 : 0 < 1 - logicalMeasure bpd β := by linarith
    have h4 : 1 - logicalMeasure bpd β < 1 := by linarith
    have hprod_pos : 0 < logicalMeasure bpd α * (1 - logicalMeasure bpd β) :=
      mul_pos ih₁.1 h2
    have hprod_lt : logicalMeasure bpd α * (1 - logicalMeasure bpd β) < 1 := by
      nlinarith
    constructor <;> linarith

end Papers.arxiv_2505_14693
