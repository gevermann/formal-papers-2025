module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyang Sun, "Noise Quantification and
   Control in Circuits via Strong Data-Processing Inequalities", arXiv:2507.15108 (v1),
   https://arxiv.org/abs/2507.15108v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.StrongDataProcessing
public import PaperLib.Analysis.Variational.SecondDiffRatio
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Basic.Real.Basic

/-!
# Binary Noisy Channels and Gate Strong Data-Processing Inequalities

Formalization of Section 1 and Section 2.1 of Chenyang Sun, *"Noise Quantification and Control
in Circuits via Strong Data-Processing Inequalities"* (`arXiv:2507.15108v1`), under standard Lean
axioms.

## Main declarations

- `data_processing_inequality`, `data_processing_inequality_bits`: data-processing inequalities
  in nats and bits for finite-alphabet Markov chains.
- `binaryNoisyChannel`, `IsBinaryNoisyChannel`, `binaryChannelMap`, `sdpiContraction`:
  binary $(a, b)$-noisy channels, induced output-probability affine map $A(t)$, and SDPI
  contraction coefficient $c_{a,b} = 1 - (\sqrt{b(1-a)} + \sqrt{a(1-b)})^2$, together with
  conditioning stability (`IsBinaryNoisyChannel.cond`, `isMarkovChain_cond`) and the key
  algebraic variance-contraction identity `sdpiContraction_mul_channelMap_identity`.
- `mutualInfoRVBase2_bool_eq_secondDiff`, `mutualInfoRVBase2_bool_post_eq_secondDiff`,
  `variational_secondDiff_ratio_sup_ereal`, `variational_secondDiff_ratio_sup_real`,
  `exists_convex_secondDiff_ratio_counterexamples`, `not_convexOn_realBinaryEntropyBits`:
  second-difference expressions for mutual information and the variational second-derivative
  supremum principle with necessity witnesses.
- `gate_sdpi_mul`, `gate_sdpi_div`, `optimalSignalRate`,
  `optimalSignalRate_achieves_sdpiContraction`: unconditional multiplicative and
  positive-denominator ratio forms of the gate strong data-processing inequality, plus the optimal
  signal rate $p^*$.
- `condMutualInfoRVBase2_eq_sum_cond`, `conditioned_gate_sdpi_mul`,
  `conditioned_gate_sdpi_div`: unconditional multiplicative and positive-denominator ratio forms of
  the conditioned gate strong data-processing inequality.
- `exists_no_lower_bound_gate_sdpi`, `optimalSignalRate_ne_stationary`,
  `exists_gate_sdpi_witness`: absence of a nontrivial lower bound, mismatch with the channel
  stationary distribution, and nontrivial joint witnesses.

## Source correspondence

In `main.tex` (`arXiv:2507.15108v1`):
- `\label{thm: dpi}`: `data_processing_inequality`, `data_processing_inequality_bits`.
- Section 2.1 setup & `\label{lem: ratiosup}`: `binaryNoisyChannel`, `IsBinaryNoisyChannel`,
  `binaryChannelMap`, `sdpiContraction`, `mutualInfoRVBase2_bool_eq_secondDiff`,
  `mutualInfoRVBase2_bool_post_eq_secondDiff`, `variational_secondDiff_ratio_sup_ereal`,
  `variational_secondDiff_ratio_sup_real`, `exists_convex_secondDiff_ratio_counterexamples`,
  `not_convexOn_realBinaryEntropyBits`.
- `\label{thm: gatespdi}`: `gate_sdpi_mul`, `gate_sdpi_div`, `optimalSignalRate`,
  `optimalSignalRate_achieves_sdpiContraction`.
- `\label{cor: conditioned}`: `condMutualInfoRVBase2_eq_sum_cond`,
  `conditioned_gate_sdpi_mul`, `conditioned_gate_sdpi_div`.
- Section 2.1 remarks: `exists_no_lower_bound_gate_sdpi`, `optimalSignalRate_ne_stationary`,
  `exists_gate_sdpi_witness`.

## Formalization Notes

1. In `\label{lem: ratiosup}`, the stated hypotheses ("twice-differentiable and convex") omit
   boundary continuity on `[0, 1]`, nonvanishing constant-sign second derivative `g''` (witnessed
   by `g = 0` in `exists_convex_secondDiff_ratio_counterexamples`), and boundedness of `f'' / g''`
   for the real supremum (witnessed by `f(t) = t^2, g(t) = t^4`). Moreover, the binary entropy
   `h` to which the lemma is applied is strictly concave (`not_convexOn_realBinaryEntropyBits`)
   and not differentiable at `0` or `1`.
2. In the Section 2.1 remark following `\label{cor: conditioned}`, the stationary distribution of
   the $(a, b)$-noisy channel is written as `P(Y = 0) = a / (a + b)`, whereas for transition
   probabilities `a = P(Z = 1 | Y = 0)` and `b = P(Z = 0 | Y = 1)` the stationary probability is
   `b / (a + b)`. For `a = 1/2, b = 1/4`, `optimalSignalRate` differs from both values.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_15108

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory
open Variational Filter Set

/-! ### Section 1: Data-processing inequality -/

section DataProcessing

/-- **Data-processing inequality in nats**: if `X - Y - Z` forms a Markov chain of
finite-alphabet random variables, then `(mutualInfoRV X Z P).toReal ≤
(mutualInfoRV X Y P).toReal`. -/
theorem data_processing_inequality {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmk : IsMarkovChain X Y Z P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    (mutualInfoRV X Z P).toReal ≤ (mutualInfoRV X Y P).toReal :=
  hmk.mutualInfoRV_le hX hY hZ

/-- **Data-processing inequality in bits**: if `X - Y - Z` forms a Markov chain of
finite-alphabet random variables, then `mutualInfoRVBase2 X Z P ≤ mutualInfoRVBase2 X Y P`. -/
theorem data_processing_inequality_bits {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmk : IsMarkovChain X Y Z P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRVBase2 X Z P ≤ mutualInfoRVBase2 X Y P :=
  hmk.mutualInfoRVBase2_le hX hY hZ

end DataProcessing

/-! ### Section 2.1: Binary `(a, b)`-noisy channels and contraction coefficients -/

section BinaryNoisyChannel

/-- Binary `(a, b)`-noisy channel on `Bool`: input `false` (`0`) flips to `true` (`1`) with
probability `a`, and input `true` (`1`) flips to `false` (`0`) with probability `b`. -/
def binaryNoisyChannel (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : DiscreteChannel Bool Bool :=
  fun x ↦ PMF.ofFintype
    (fun y : Bool ↦ ENNReal.ofReal
      (if x then (if y then 1 - b else b) else (if y then a else 1 - a)))
    (by
      cases x <;>
        simp [← ENNReal.ofReal_add, ha0, sub_nonneg.mpr ha1, hb0, sub_nonneg.mpr hb1])

/-- Definitional unfolding of `binaryNoisyChannel`. -/
lemma binaryNoisyChannel_def (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    binaryNoisyChannel a b ha0 ha1 hb0 hb1 = fun x ↦ PMF.ofFintype
      (fun y : Bool ↦ ENNReal.ofReal
        (if x then (if y then 1 - b else b) else (if y then a else 1 - a)))
      (by
        cases x <;>
          simp [← ENNReal.ofReal_add, ha0, sub_nonneg.mpr ha1, hb0, sub_nonneg.mpr hb1]) := by
  rfl

/-- Pointwise evaluation of `binaryNoisyChannel`. -/
@[simp]
theorem binaryNoisyChannel_apply (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (x y : Bool) :
    binaryNoisyChannel a b ha0 ha1 hb0 hb1 x y =
      ENNReal.ofReal (if x then (if y then 1 - b else b) else (if y then a else 1 - a)) := by
  rfl

/-- Real-valued transition probability of `binaryNoisyChannel`. -/
theorem toReal_binaryNoisyChannel_apply (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (x y : Bool) :
    (binaryNoisyChannel a b ha0 ha1 hb0 hb1 x y).toReal =
      if x then (if y then 1 - b else b) else (if y then a else 1 - a) := by
  rw [binaryNoisyChannel_apply, ENNReal.toReal_ofReal]
  cases x <;> cases y <;> simp <;> linarith

/-- When `a = b = ε`, `binaryNoisyChannel` coincides with `binarySymmetricChannel ε`. -/
theorem binaryNoisyChannel_self_eq_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    binaryNoisyChannel ε ε hε0 hε1 hε0 hε1 = binarySymmetricChannel ε hε0 hε1 := by
  ext x y
  cases x <;> cases y <;> simp

/-- Predicate asserting that random variables `Y, Z : Ω → Bool` form a binary `(a, b)`-noisy
channel under `P`, via cylinder-probability equations so degenerate fibers `P(Y = y) = 0` are
handled cleanly. -/
def IsBinaryNoisyChannel {Ω : Type*} [MeasurableSpace Ω]
    (Y Z : Ω → Bool) (P : Measure Ω) (a b : ℝ) : Prop :=
  P.real (Y ⁻¹' {false} ∩ Z ⁻¹' {true}) = a * P.real (Y ⁻¹' {false}) ∧
    P.real (Y ⁻¹' {true} ∩ Z ⁻¹' {false}) = b * P.real (Y ⁻¹' {true})

/-- Definitional unfolding of `IsBinaryNoisyChannel`. -/
lemma isBinaryNoisyChannel_def {Ω : Type*} [MeasurableSpace Ω]
    (Y Z : Ω → Bool) (P : Measure Ω) (a b : ℝ) :
    IsBinaryNoisyChannel Y Z P a b =
      (P.real (Y ⁻¹' {false} ∩ Z ⁻¹' {true}) = a * P.real (Y ⁻¹' {false}) ∧
        P.real (Y ⁻¹' {true} ∩ Z ⁻¹' {false}) = b * P.real (Y ⁻¹' {true})) := by
  rfl

/-- Cylinder-probability characterization of `IsBinaryNoisyChannel`. -/
@[simp]
theorem isBinaryNoisyChannel_iff {Ω : Type*} [MeasurableSpace Ω]
    (Y Z : Ω → Bool) (P : Measure Ω) (a b : ℝ) :
    IsBinaryNoisyChannel Y Z P a b ↔
      P.real (Y ⁻¹' {false} ∩ Z ⁻¹' {true}) = a * P.real (Y ⁻¹' {false}) ∧
        P.real (Y ⁻¹' {true} ∩ Z ⁻¹' {false}) = b * P.real (Y ⁻¹' {true}) := by
  rfl

private lemma measureReal_inter_bool_partition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (S : Set Ω) {f : Ω → Bool} (hf : Measurable f) :
    P.real (S ∩ f ⁻¹' {false}) + P.real (S ∩ f ⁻¹' {true}) = P.real S := by
  have h1 := measureReal_inter_add_sdiff (μ := P) (s := S) (hf (measurableSet_singleton false))
  have hsdiff : S \ f ⁻¹' {false} = S ∩ f ⁻¹' {true} := by
    ext ω; cases h : f ω <;> simp [h]
  simpa [hsdiff] using h1

private lemma measureReal_bool_partition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → Bool} (hf : Measurable f) :
    P.real (f ⁻¹' {false}) + P.real (f ⁻¹' {true}) = P.real Set.univ := by
  simpa using measureReal_inter_bool_partition (P := P) Set.univ hf

/-- Complementary retention probability `P(Y = 0, Z = 0) = (1 - a) * P(Y = 0)` for a binary
`(a, b)`-noisy channel. -/
theorem IsBinaryNoisyChannel.false_false {Ω : Type*} [MeasurableSpace Ω]
    {Y Z : Ω → Bool} {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ}
    (hch : IsBinaryNoisyChannel Y Z P a b) (hZ : Measurable Z) :
    P.real (Y ⁻¹' {false} ∩ Z ⁻¹' {false}) = (1 - a) * P.real (Y ⁻¹' {false}) := by
  have hpart := measureReal_inter_bool_partition (P := P) (Y ⁻¹' {false}) hZ
  have ha : P.real (Y ⁻¹' {false} ∩ Z ⁻¹' {true}) = a * P.real (Y ⁻¹' {false}) := hch.1
  linarith

/-- Complementary retention probability `P(Y = 1, Z = 1) = (1 - b) * P(Y = 1)` for a binary
`(a, b)`-noisy channel. -/
theorem IsBinaryNoisyChannel.true_true {Ω : Type*} [MeasurableSpace Ω]
    {Y Z : Ω → Bool} {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ}
    (hch : IsBinaryNoisyChannel Y Z P a b) (hZ : Measurable Z) :
    P.real (Y ⁻¹' {true} ∩ Z ⁻¹' {true}) = (1 - b) * P.real (Y ⁻¹' {true}) := by
  have hpart := measureReal_inter_bool_partition (P := P) (Y ⁻¹' {true}) hZ
  have hb : P.real (Y ⁻¹' {true} ∩ Z ⁻¹' {false}) = b * P.real (Y ⁻¹' {true}) := hch.2
  linarith

/-- Conditional probability `P[Z = 1 | Y = 0] = a` when `P(Y = 0) ≠ 0`. -/
theorem IsBinaryNoisyChannel.cond_true_given_false {Ω : Type*} [MeasurableSpace Ω]
    {Y Z : Ω → Bool} {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ}
    (hch : IsBinaryNoisyChannel Y Z P a b) (hY : Measurable Y)
    (hY0 : P (Y ⁻¹' {false}) ≠ 0) :
    (P[Z ⁻¹' {true} | Y ⁻¹' {false}]).toReal = a := by
  have hpos : 0 < P.real (Y ⁻¹' {false}) := ENNReal.toReal_pos hY0 (measure_ne_top P _)
  rw [cond_apply (hY (measurableSet_singleton false)), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (P.real (Y ⁻¹' {false}))⁻¹ * P.real (Y ⁻¹' {false} ∩ Z ⁻¹' {true}) = a
  rw [hch.1]; field_simp [hpos.ne']

/-- Conditional probability `P[Z = 0 | Y = 1] = b` when `P(Y = 1) ≠ 0`. -/
theorem IsBinaryNoisyChannel.cond_false_given_true {Ω : Type*} [MeasurableSpace Ω]
    {Y Z : Ω → Bool} {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ}
    (hch : IsBinaryNoisyChannel Y Z P a b) (hY : Measurable Y)
    (hY1 : P (Y ⁻¹' {true}) ≠ 0) :
    (P[Z ⁻¹' {false} | Y ⁻¹' {true}]).toReal = b := by
  have hpos : 0 < P.real (Y ⁻¹' {true}) := ENNReal.toReal_pos hY1 (measure_ne_top P _)
  rw [cond_apply (hY (measurableSet_singleton true)), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (P.real (Y ⁻¹' {true}))⁻¹ * P.real (Y ⁻¹' {true} ∩ Z ⁻¹' {false}) = b
  rw [hch.2]; field_simp [hpos.ne']

/-- Conditional-probability equivalence for `IsBinaryNoisyChannel` when both `Y`-fibers have
positive probability. -/
theorem isBinaryNoisyChannel_iff_cond {Ω : Type*} [MeasurableSpace Ω]
    {Y Z : Ω → Bool} {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ}
    (hY : Measurable Y) (hY0 : P (Y ⁻¹' {false}) ≠ 0) (hY1 : P (Y ⁻¹' {true}) ≠ 0) :
    IsBinaryNoisyChannel Y Z P a b ↔
      (P[Z ⁻¹' {true} | Y ⁻¹' {false}]).toReal = a ∧
        (P[Z ⁻¹' {false} | Y ⁻¹' {true}]).toReal = b := by
  refine ⟨fun h ↦ ⟨h.cond_true_given_false hY hY0, h.cond_false_given_true hY hY1⟩, fun h ↦ ?_⟩
  have hpos0 : 0 < P.real (Y ⁻¹' {false}) := ENNReal.toReal_pos hY0 (measure_ne_top P _)
  have hpos1 : 0 < P.real (Y ⁻¹' {true}) := ENNReal.toReal_pos hY1 (measure_ne_top P _)
  have h0 : (P.real (Y ⁻¹' {false}))⁻¹ * P.real (Y ⁻¹' {false} ∩ Z ⁻¹' {true}) = a := by
    simpa [Measure.real, cond_apply (hY (measurableSet_singleton false)), ENNReal.toReal_mul,
      ENNReal.toReal_inv] using h.1
  have h1 : (P.real (Y ⁻¹' {true}))⁻¹ * P.real (Y ⁻¹' {true} ∩ Z ⁻¹' {false}) = b := by
    simpa [Measure.real, cond_apply (hY (measurableSet_singleton true)), ENNReal.toReal_mul,
      ENNReal.toReal_inv] using h.2
  refine ⟨?_, ?_⟩ <;> [rw [← h0]; rw [← h1]] <;> [field_simp [hpos0.ne']; field_simp [hpos1.ne']]

/-- The joint measure of an input distribution `p : PMF Bool` passed through
`binaryNoisyChannel a b` realizes `IsBinaryNoisyChannel Prod.fst Prod.snd`. -/
theorem isBinaryNoisyChannel_channelJointPMF (p : PMF Bool) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsBinaryNoisyChannel Prod.fst Prod.snd
      (channelJointPMF p (binaryNoisyChannel a b ha0 ha1 hb0 hb1)).toMeasure a b := by
  let W := binaryNoisyChannel a b ha0 ha1 hb0 hb1
  let μ := (channelJointPMF p W).toMeasure
  have hmarg : ∀ x : Bool, μ.real (Prod.fst ⁻¹' {x}) = (p x).toReal := fun x ↦ by
    rw [Measure.real, ← Measure.fst_apply (measurableSet_singleton x),
      show μ.fst = p.toMeasure by
        rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF],
      p.toMeasure_apply_singleton x (measurableSet_singleton x)]
  have hsing : ∀ x y : Bool, μ.real (Prod.fst ⁻¹' {x} ∩ Prod.snd ⁻¹' {y}) =
      (p x).toReal * (W x y).toReal := fun x y ↦ by
    have heq : (Prod.fst ⁻¹' ({x} : Set Bool) ∩ Prod.snd ⁻¹' ({y} : Set Bool)) = {(x, y)} := by
      ext ⟨u, v⟩; simp [Prod.ext_iff]
    rw [heq, Measure.real,
      (channelJointPMF p W).toMeasure_apply_singleton _ (measurableSet_singleton _),
      channelJointPMF_apply, ENNReal.toReal_mul]
  refine ⟨?_, ?_⟩ <;>
    rw [hsing, hmarg, mul_comm, toReal_binaryNoisyChannel_apply] <;> simp

private lemma measureReal_eq_sum_inter_preimage {Ω β : Type*} [MeasurableSpace Ω]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsFiniteMeasure P] (S : Set Ω) {f : Ω → β} (hf : Measurable f) :
    P.real S = ∑ b : β, P.real (S ∩ f ⁻¹' {b}) := by
  classical
  have hfin : ∀ s : Finset β,
      P.real (S ∩ ⋃ b ∈ s, f ⁻¹' {b}) = ∑ b ∈ s, P.real (S ∩ f ⁻¹' {b}) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hm : MeasurableSet (f ⁻¹' {a}) := hf (measurableSet_singleton a)
      have hsplit := measureReal_inter_add_sdiff (μ := P)
        (s := S ∩ ⋃ b ∈ insert a t, f ⁻¹' {b}) hm
      have hleft : (S ∩ ⋃ b ∈ insert a t, f ⁻¹' {b}) ∩ f ⁻¹' {a} = S ∩ f ⁻¹' {a} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_insert, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hfa⟩ ↦ ⟨h.1, hfa⟩, fun h ↦ ⟨⟨h.1, a, Or.inl rfl, h.2⟩, h.2⟩⟩
      have hright : (S ∩ ⋃ b ∈ insert a t, f ⁻¹' {b}) \ f ⁻¹' {a} = S ∩ ⋃ b ∈ t, f ⁻¹' {b} := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_insert,
          Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨?_, fun ⟨hS, b, hb, hfb⟩ ↦
          ⟨⟨hS, b, Or.inr hb, hfb⟩, fun hfa ↦ ha (hfa ▸ hfb ▸ hb)⟩⟩
        rintro ⟨⟨hS, b, rfl | hb, hfb⟩, hne⟩
        · exact absurd hfb hne
        · exact ⟨hS, b, hb, hfb⟩
      rw [hleft, hright, ih] at hsplit; rw [Finset.sum_insert ha, ← hsplit]
  have h := hfin Finset.univ
  have huniv : (⋃ b ∈ (Finset.univ : Finset β), f ⁻¹' {b}) = Set.univ := by ext ω; simp
  rwa [huniv, Set.inter_univ] at h

/-- Marginalizing the second coordinate out of `(Q, X) - Y - Z` preserves `Q - Y - Z`. -/
theorem isMarkovChain_fst_of_prod {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {Q : Ω → α} {X : Ω → β} {Y : Ω → γ} {Z : Ω → δ} {P : Measure Ω} [IsFiniteMeasure P]
    (hmk : IsMarkovChain (fun ω ↦ (Q ω, X ω)) Y Z P) (hX : Measurable X) :
    IsMarkovChain Q Y Z P := by
  let _ : Fintype β := Fintype.ofFinite β
  intro q y z
  have hp1 : ∀ x : β, (fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) =
      (Q ⁻¹' {q} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) ∩ X ⁻¹' {x} := fun x ↦ by
    ext ω; simp [Prod.ext_iff]; tauto
  have hp2 : ∀ x : β, (fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ Y ⁻¹' {y} =
      (Q ⁻¹' {q} ∩ Y ⁻¹' {y}) ∩ X ⁻¹' {x} := fun x ↦ by
    ext ω; simp [Prod.ext_iff]; tauto
  rw [measureReal_eq_sum_inter_preimage (Q ⁻¹' {q} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) hX,
    measureReal_eq_sum_inter_preimage (Q ⁻¹' {q} ∩ Y ⁻¹' {y}) hX, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← hp1 x, ← hp2 x]
  exact hmk (q, x) y z

/-- **Markov-chain conditioning stability**: if `(Q, X) - Y - Z` under `P`, then `X - Y - Z`
remains a Markov chain under `P[|Q ⁻¹' {q}]`. -/
theorem isMarkovChain_cond {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {Q : Ω → α} {X : Ω → β} {Y : Ω → γ} {Z : Ω → δ} {P : Measure Ω} [IsFiniteMeasure P]
    (hQ : Measurable Q) (hX : Measurable X)
    (hmk : IsMarkovChain (fun ω ↦ (Q ω, X ω)) Y Z P) (q : α) :
    IsMarkovChain X Y Z (P[|Q ⁻¹' {q}]) := by
  have hQ_meas : MeasurableSet (Q ⁻¹' {q}) := hQ (measurableSet_singleton q)
  have hmkQ : IsMarkovChain Q Y Z P := isMarkovChain_fst_of_prod hmk hX
  have hcond : ∀ S : Set Ω,
      (P[|Q ⁻¹' {q}]).real S = (P.real (Q ⁻¹' {q}))⁻¹ * P.real (Q ⁻¹' {q} ∩ S) := fun S ↦ by
    rw [Measure.real, cond_apply hQ_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Measure.real, Measure.real]
  intro x y z
  rw [hcond, hcond, hcond, hcond]
  have he1 : Q ⁻¹' {q} ∩ (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) =
      (fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := by
    ext ω; simp [Prod.ext_iff, and_assoc]
  have he2 : Q ⁻¹' {q} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
      (fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ Y ⁻¹' {y} := by
    ext ω; simp [Prod.ext_iff, and_assoc]
  have he3 : Q ⁻¹' {q} ∩ (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) =
      Q ⁻¹' {q} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := by
    ext ω; simp [Set.mem_inter_iff]; tauto
  rw [he1, he2, he3]
  have hcore : P.real ((fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) *
        P.real (Q ⁻¹' {q} ∩ Y ⁻¹' {y}) =
      P.real ((fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ Y ⁻¹' {y}) *
        P.real (Q ⁻¹' {q} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) := by
    by_cases hy : P.real (Y ⁻¹' {y}) = 0
    · have ha : P.real ((fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) = 0 :=
        le_antisymm ((measureReal_mono (Set.inter_subset_right.trans
          Set.inter_subset_left)).trans_eq hy) measureReal_nonneg
      have hb : P.real ((fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ Y ⁻¹' {y}) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hy) measureReal_nonneg
      rw [ha, hb, zero_mul, zero_mul]
    · apply mul_right_cancel₀ hy
      calc (P.real ((fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) *
            P.real (Q ⁻¹' {q} ∩ Y ⁻¹' {y})) * P.real (Y ⁻¹' {y})
          = (P.real ((fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) *
              P.real (Y ⁻¹' {y})) * P.real (Q ⁻¹' {q} ∩ Y ⁻¹' {y}) := by ring
        _ = P.real ((fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ Y ⁻¹' {y}) *
              (P.real (Q ⁻¹' {q} ∩ Y ⁻¹' {y}) * P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y})) := by
            rw [hmk (q, x) y z]; ring
        _ = (P.real ((fun ω ↦ (Q ω, X ω)) ⁻¹' {(q, x)} ∩ Y ⁻¹' {y}) *
              P.real (Q ⁻¹' {q} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}))) * P.real (Y ⁻¹' {y}) := by
            rw [← hmkQ q y z]; ring
  linear_combination ((P.real (Q ⁻¹' {q}))⁻¹) ^ 2 * hcore

/-- **Binary channel conditioning stability**: if `Y, Z` form an `(a, b)`-noisy channel under `P`
and `Q - Y - Z` is a Markov chain, then `Y, Z` remain an `(a, b)`-noisy channel under
`P[|Q ⁻¹' {q}]`. -/
theorem IsBinaryNoisyChannel.cond {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {Q : Ω → α} {Y Z : Ω → Bool} {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ}
    (hch : IsBinaryNoisyChannel Y Z P a b) (hQ : Measurable Q)
    (hmk : IsMarkovChain Q Y Z P) (q : α) :
    IsBinaryNoisyChannel Y Z (P[|Q ⁻¹' {q}]) a b := by
  have hQ_meas : MeasurableSet (Q ⁻¹' {q}) := hQ (measurableSet_singleton q)
  have hcond : ∀ S : Set Ω,
      (P[|Q ⁻¹' {q}]).real S = (P.real (Q ⁻¹' {q}))⁻¹ * P.real (Q ⁻¹' {q} ∩ S) := fun S ↦ by
    rw [Measure.real, cond_apply hQ_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Measure.real, Measure.real]
  have hstep : ∀ (y z : Bool) (c : ℝ),
      P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = c * P.real (Y ⁻¹' {y}) →
      P.real (Q ⁻¹' {q} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) = c * P.real (Q ⁻¹' {q} ∩ Y ⁻¹' {y}) := by
    intro y z c hc
    by_cases hy : P.real (Y ⁻¹' {y}) = 0
    · have h1 : P.real (Q ⁻¹' {q} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) = 0 :=
        le_antisymm ((measureReal_mono (Set.inter_subset_right.trans
          Set.inter_subset_left)).trans_eq hy) measureReal_nonneg
      have h2 : P.real (Q ⁻¹' {q} ∩ Y ⁻¹' {y}) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hy) measureReal_nonneg
      rw [h1, h2, mul_zero]
    · apply mul_right_cancel₀ hy
      rw [hmk q y z, Set.inter_comm (Z ⁻¹' {z}) (Y ⁻¹' {y}), hc]; ring
  rw [isBinaryNoisyChannel_iff, hcond, hcond, hcond, hcond]
  exact ⟨by rw [hstep false true a hch.1]; ring, by rw [hstep true false b hch.2]; ring⟩

/-- Affine output-probability map `A(t) = (1 - a) * t + b * (1 - t)` induced by an `(a, b)`-noisy
channel on `P(Y = 0) = t`. -/
def binaryChannelMap (a b t : ℝ) : ℝ :=
  (1 - a) * t + b * (1 - t)

/-- Definitional unfolding of `binaryChannelMap`. -/
lemma binaryChannelMap_def (a b : ℝ) :
    binaryChannelMap a b = fun t ↦ (1 - a) * t + b * (1 - t) := by
  rfl

/-- Pointwise evaluation of `binaryChannelMap`. -/
@[simp]
theorem binaryChannelMap_apply (a b t : ℝ) :
    binaryChannelMap a b t = (1 - a) * t + b * (1 - t) := by
  rfl

/-- Alternative affine form `binaryChannelMap a b t = (1 - a - b) * t + b`. -/
theorem binaryChannelMap_eq_affine (a b t : ℝ) :
    binaryChannelMap a b t = (1 - a - b) * t + b := by
  rw [binaryChannelMap_apply]; ring

/-- `binaryChannelMap a b` maps `[0, 1]` into `[0, 1]` when `a, b ∈ [0, 1]`. -/
theorem binaryChannelMap_mem_Icc {a b t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    binaryChannelMap a b t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [binaryChannelMap_apply]
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

/-- `binaryChannelMap a b` maps `(0, 1)` into `(0, 1)` when `a, b ∈ [0, 1]` and `a + b ≠ 1`. -/
theorem binaryChannelMap_mem_Ioo {a b t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hab : a + b ≠ 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    binaryChannelMap a b t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmem := binaryChannelMap_mem_Icc ha0 ha1 hb0 hb1 (Set.Ioo_subset_Icc_self ht)
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro h0; rw [binaryChannelMap_apply] at h0
    have h1 : (1 - a) * t = 0 := by nlinarith [ht.1, ht.2]
    have h2 : b * (1 - t) = 0 := by nlinarith [ht.1, ht.2]
    rcases mul_eq_zero.mp h1 with h1a | ht0
    · rcases mul_eq_zero.mp h2 with hb | h1t
      · exact hab (by linarith)
      · linarith [ht.2]
    · linarith [ht.1]
  · intro h1; rw [binaryChannelMap_apply] at h1
    have h1' : a * t + (1 - b) * (1 - t) = 0 := by linarith
    have h2 : a * t = 0 := by nlinarith [ht.1, ht.2]
    have h3 : (1 - b) * (1 - t) = 0 := by nlinarith [ht.1, ht.2]
    rcases mul_eq_zero.mp h2 with ha | ht0
    · rcases mul_eq_zero.mp h3 with h1b | h1t
      · exact hab (by linarith)
      · linarith [ht.2]
    · linarith [ht.1]

/-- SDPI contraction coefficient `c_{a,b} = 1 - (sqrt(b * (1 - a)) + sqrt(a * (1 - b)))^2`
of a binary `(a, b)`-noisy channel. -/
def sdpiContraction (a b : ℝ) : ℝ :=
  1 - (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) ^ 2

/-- Definitional unfolding of `sdpiContraction`. -/
lemma sdpiContraction_def :
    sdpiContraction = fun a b : ℝ ↦
      1 - (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) ^ 2 := by
  rfl

/-- Pointwise evaluation of `sdpiContraction`. -/
@[simp]
theorem sdpiContraction_apply (a b : ℝ) :
    sdpiContraction a b = 1 - (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) ^ 2 := by
  rfl

/-- Equivalent difference-of-roots square formula for `sdpiContraction` on `[0, 1]^2`. -/
theorem sdpiContraction_eq_sq_sub {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    sdpiContraction a b = (Real.sqrt ((1 - a) * (1 - b)) - Real.sqrt (a * b)) ^ 2 := by
  have hba : 0 ≤ b * (1 - a) := mul_nonneg hb0 (sub_nonneg.mpr ha1)
  have hab : 0 ≤ a * (1 - b) := mul_nonneg ha0 (sub_nonneg.mpr hb1)
  have h1ab : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hcross : Real.sqrt (b * (1 - a)) * Real.sqrt (a * (1 - b)) =
      Real.sqrt ((1 - a) * (1 - b)) * Real.sqrt (a * b) := by
    rw [← Real.sqrt_mul hba, ← Real.sqrt_mul h1ab]; congr 1; ring
  rw [sdpiContraction_apply]
  linear_combination
    -Real.sq_sqrt hba - Real.sq_sqrt hab - Real.sq_sqrt h1ab - Real.sq_sqrt hab0 - 2 * hcross

/-- Nonnegativity of `sdpiContraction` for `a, b ∈ [0, 1]`. -/
theorem sdpiContraction_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ sdpiContraction a b := by
  rw [sdpiContraction_eq_sq_sub ha0 ha1 hb0 hb1]
  exact sq_nonneg _

/-- Upper bound `sdpiContraction a b ≤ 1`. -/
theorem sdpiContraction_le_one (a b : ℝ) : sdpiContraction a b ≤ 1 := by
  rw [sdpiContraction_apply]
  linarith [sq_nonneg (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b)))]

/-- Characterization of `sdpiContraction a b = 1`: deterministic `(0, 0)` or `(1, 1)` channels. -/
theorem sdpiContraction_eq_one_iff {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    sdpiContraction a b = 1 ↔ (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
  rw [sdpiContraction_apply, sub_eq_self, sq_eq_zero_iff]
  have hba : 0 ≤ Real.sqrt (b * (1 - a)) := Real.sqrt_nonneg _
  have hab : 0 ≤ Real.sqrt (a * (1 - b)) := Real.sqrt_nonneg _
  constructor
  · intro h
    have h1 : Real.sqrt (b * (1 - a)) = 0 := by linarith
    have h2 : Real.sqrt (a * (1 - b)) = 0 := by linarith
    rw [Real.sqrt_eq_zero (mul_nonneg hb0 (sub_nonneg.mpr ha1))] at h1
    rw [Real.sqrt_eq_zero (mul_nonneg ha0 (sub_nonneg.mpr hb1))] at h2
    rcases mul_eq_zero.mp h1 with hb | h1a <;> rcases mul_eq_zero.mp h2 with ha | h1b
    · exact Or.inl ⟨ha, hb⟩
    · linarith
    · linarith
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- Characterization of `sdpiContraction a b = 0`: completely noisy channels with `a + b = 1`. -/
theorem sdpiContraction_eq_zero_iff {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    sdpiContraction a b = 0 ↔ a + b = 1 := by
  rw [sdpiContraction_eq_sq_sub ha0 ha1 hb0 hb1, sq_eq_zero_iff, sub_eq_zero,
    Real.sqrt_inj (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)) (mul_nonneg ha0 hb0)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by nlinarith⟩

/-- Symmetric binary channel contraction coefficient: `sdpiContraction a a = (1 - 2 * a) ^ 2`. -/
theorem sdpiContraction_symm {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    sdpiContraction a a = (1 - 2 * a) ^ 2 := by
  rw [sdpiContraction_eq_sq_sub ha0 ha1 ha0 ha1, ← sq, ← sq,
    Real.sqrt_sq (sub_nonneg.mpr ha1), Real.sqrt_sq ha0]
  ring

/-- Upper bound `sdpiContraction a b ≤ 1 - a - b` whenever `a, b ∈ [0, 1/2]`. -/
theorem sdpiContraction_le_one_sub_add {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    sdpiContraction a b ≤ 1 - a - b := by
  have hsq : (a * b) ^ 2 ≤ (1 - a) * (1 - b) * (a * b) := by
    nlinarith [mul_nonneg ha0 hb0, mul_le_mul (by linarith : a ≤ 1 - a) (by linarith : b ≤ 1 - b)
      hb0 (by linarith)]
  have hsqrt : a * b ≤ Real.sqrt ((1 - a) * (1 - b)) * Real.sqrt (a * b) := by
    rw [← Real.sqrt_mul (mul_nonneg (by linarith) (by linarith))]
    calc a * b = Real.sqrt ((a * b) ^ 2) := (Real.sqrt_sq (mul_nonneg ha0 hb0)).symm
      _ ≤ Real.sqrt ((1 - a) * (1 - b) * (a * b)) := Real.sqrt_le_sqrt hsq
  rw [sdpiContraction_eq_sq_sub ha0 (by linarith) hb0 (by linarith), sub_sq,
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith)), Real.sq_sqrt (mul_nonneg ha0 hb0)]
  linarith

/-- **Key algebraic identity** relating `sdpiContraction a b` to the second-derivative ratio of
`realBinaryEntropyBits ∘ binaryChannelMap a b` and `realBinaryEntropyBits`. -/
theorem sdpiContraction_mul_channelMap_identity {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (s : ℝ) :
    sdpiContraction a b * (binaryChannelMap a b s * (1 - binaryChannelMap a b s)) -
        s * (1 - s) * (1 - a - b) ^ 2 =
      sdpiContraction a b *
        (s * Real.sqrt (a * (1 - a)) - (1 - s) * Real.sqrt (b * (1 - b))) ^ 2 := by
  have ha_nn : 0 ≤ a * (1 - a) := mul_nonneg ha0 (sub_nonneg.mpr ha1)
  have hb_nn : 0 ≤ b * (1 - b) := mul_nonneg hb0 (sub_nonneg.mpr hb1)
  have hba_nn : 0 ≤ b * (1 - a) := mul_nonneg hb0 (sub_nonneg.mpr ha1)
  have hab_nn : 0 ≤ a * (1 - b) := mul_nonneg ha0 (sub_nonneg.mpr hb1)
  have hcross : Real.sqrt (a * (1 - a)) * Real.sqrt (b * (1 - b)) =
      Real.sqrt (b * (1 - a)) * Real.sqrt (a * (1 - b)) := by
    rw [← Real.sqrt_mul ha_nn, ← Real.sqrt_mul hba_nn]; congr 1; ring
  have hA : binaryChannelMap a b s * (1 - binaryChannelMap a b s) -
      (s * Real.sqrt (a * (1 - a)) - (1 - s) * Real.sqrt (b * (1 - b))) ^ 2 =
      s * (1 - s) * ((1 - a) * (1 - b) + a * b +
        2 * (Real.sqrt (b * (1 - a)) * Real.sqrt (a * (1 - b)))) := by
    rw [binaryChannelMap_apply]
    linear_combination -s ^ 2 * Real.sq_sqrt ha_nn - (1 - s) ^ 2 * Real.sq_sqrt hb_nn +
      2 * s * (1 - s) * hcross
  have hprod : sdpiContraction a b * ((1 - a) * (1 - b) + a * b +
      2 * (Real.sqrt (b * (1 - a)) * Real.sqrt (a * (1 - b)))) = (1 - a - b) ^ 2 := by
    rw [sdpiContraction_apply]
    have h1 : (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) ^ 2 =
        b * (1 - a) + a * (1 - b) + 2 * (Real.sqrt (b * (1 - a)) * Real.sqrt (a * (1 - b))) := by
      linear_combination Real.sq_sqrt hba_nn + Real.sq_sqrt hab_nn
    have h2 : (Real.sqrt (b * (1 - a)) * Real.sqrt (a * (1 - b))) ^ 2 =
        b * (1 - a) * (a * (1 - b)) := by
      rw [mul_pow, Real.sq_sqrt hba_nn, Real.sq_sqrt hab_nn]
    rw [h1]; linear_combination -4 * h2
  linear_combination sdpiContraction a b * hA + s * (1 - s) * hprod

end BinaryNoisyChannel

/-! ### Second-difference identities and variational ratio principle -/

section SecondDiffAndVariational

private lemma sum_mul_log_div_eq_mul_sum_negMulLog {ι : Type*} [Fintype ι]
    {c : ℝ} (f : ι → ℝ) (h0 : c = 0 → ∀ i, f i = 0) :
    (∑ i : ι, f i * Real.log (c / f i)) = c * ∑ i : ι, Real.negMulLog (f i / c) := by
  by_cases hc : c = 0
  · subst hc; simp [h0 rfl]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hfi : f i = 0
    · simp [hfi]
    · rw [Real.negMulLog, Real.log_div hc hfi, Real.log_div hfi hc]
      field_simp [hc, hfi]; ring

private lemma condEntropyRVTwo_bool_eq {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → Bool) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) :
    condEntropyRVTwo Y X P =
      P.real (X ⁻¹' {false}) * realBinaryEntropyBits
          (P.real (X ⁻¹' {false} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {false})) +
        P.real (X ⁻¹' {true}) * realBinaryEntropyBits
          (P.real (X ⁻¹' {true} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {true})) := by
  let ρ := P.map fun ω ↦ (Y ω, X ω)
  have hρ_snd : ρ.snd = P.map X := Measure.snd_map_prodMk₀ hY.aemeasurable hX.aemeasurable
  have hsnd_real : ∀ x : Bool, ρ.snd.real {x} = P.real (X ⁻¹' {x}) := fun x ↦ by
    rw [hρ_snd, Measure.real, Measure.map_apply hX (measurableSet_singleton x), Measure.real]
  have hjoint_real : ∀ y x : Bool, ρ.real {(y, x)} = P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
    intro y x
    rw [Measure.real, Measure.map_apply (hY.prodMk hX) (measurableSet_singleton (y, x)),
      Measure.real]
    congr 2; ext ω; simp [Prod.ext_iff, and_comm]
  have hfiber : ∀ x : Bool,
      (∑ y : Bool, ρ.real {(y, x)} * Real.log (ρ.snd.real {x} / ρ.real {(y, x)})) =
        P.real (X ⁻¹' {x}) *
          realBinaryEntropy (P.real (X ⁻¹' {x} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {x})) := by
    intro x
    simp_rw [hsnd_real, hjoint_real]
    have h0 : P.real (X ⁻¹' {x}) = 0 → ∀ y : Bool, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0 :=
      fun hx y ↦ le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq hx)
        measureReal_nonneg
    rw [sum_mul_log_div_eq_mul_sum_negMulLog (fun y ↦ P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y})) h0]
    by_cases hx : P.real (X ⁻¹' {x}) = 0
    · simp [hx]
    · have hpart := measureReal_inter_bool_partition (P := P) (X ⁻¹' {x}) hY
      have h1sub : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {true}) / P.real (X ⁻¹' {x}) =
          1 - P.real (X ⁻¹' {x} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {x}) := by
        field_simp [hx]; linarith
      rw [Fintype.sum_bool, h1sub, realBinaryEntropy_def]
      ring_nf
  rw [condEntropyRVTwo_def, condEntropyRVReal_def]
  change condEntropyReal ρ / Real.log 2 = _
  rw [condEntropyReal_def, Fintype.sum_bool, hfiber true, hfiber false]
  simp only [realBinaryEntropyBits_def]; ring

/-- Base-`2` mutual information between binary random variables `X` and `Y` expressed as a second
difference of `realBinaryEntropyBits`, where `p = P.real (X ⁻¹' {false})` and
`y_i = P.real (X ⁻¹' {i} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {i})`. -/
theorem mutualInfoRVBase2_bool_eq_secondDiff {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → Bool) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) :
    mutualInfoRVBase2 X Y P = secondDiff realBinaryEntropyBits
      (P.real (X ⁻¹' {false} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {false}))
      (P.real (X ⁻¹' {true} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {true}))
      (P.real (X ⁻¹' {false})) := by
  have hX_part : P.real (X ⁻¹' {true}) = 1 - P.real (X ⁻¹' {false}) := by
    have h := measureReal_bool_partition (P := P) hX; rw [probReal_univ] at h; linarith
  have hY_part : P.real (Y ⁻¹' {true}) = 1 - P.real (Y ⁻¹' {false}) := by
    have h := measureReal_bool_partition (P := P) hY; rw [probReal_univ] at h; linarith
  have hmul : ∀ i : Bool, P.real (X ⁻¹' {i}) *
      (P.real (X ⁻¹' {i} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {i})) =
      P.real (X ⁻¹' {i} ∩ Y ⁻¹' {false}) := fun i ↦ by
    by_cases hxi : P.real (X ⁻¹' {i}) = 0
    · have hz : P.real (X ⁻¹' {i} ∩ Y ⁻¹' {false}) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq hxi) measureReal_nonneg
      rw [hxi, zero_mul, hz]
    · exact mul_div_cancel₀ _ hxi
  have hcomb : P.real (X ⁻¹' {false}) *
        (P.real (X ⁻¹' {false} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {false})) +
      (1 - P.real (X ⁻¹' {false})) *
        (P.real (X ⁻¹' {true} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {true})) =
      P.real (Y ⁻¹' {false}) := by
    rw [← hX_part, hmul false, hmul true, Set.inter_comm (X ⁻¹' {false}),
      Set.inter_comm (X ⁻¹' {true})]
    exact measureReal_inter_bool_partition (P := P) (Y ⁻¹' {false}) hX
  have hH_Y : shannonEntropyRVTwo Y P = realBinaryEntropyBits (P.real (Y ⁻¹' {false})) := by
    rw [shannonEntropyRVTwo_def, shannonEntropyRVReal_def, shannonEntropyReal_def,
      Fintype.sum_bool]
    have hm : ∀ y : Bool, (P.map Y).real {y} = P.real (Y ⁻¹' {y}) := fun y ↦ by
      rw [Measure.real, Measure.map_apply hY (measurableSet_singleton y), Measure.real]
    rw [hm true, hm false, hY_part, add_comm, ← realBinaryEntropy_def, realBinaryEntropyBits_def]
  rw [mutualInfoRVBase2_comm hX.aemeasurable hY.aemeasurable,
    mutualInfoRVBase2_eq_sub_condEntropyRVTwo hY.aemeasurable hX.aemeasurable,
    hH_Y, condEntropyRVTwo_bool_eq X Y P hX hY, secondDiff_def, hcomb, hX_part]
  ring

/-- Base-`2` mutual information between `X` and the channel output `Z` expressed as a second
difference of `realBinaryEntropyBits ∘ binaryChannelMap a b` under `IsMarkovChain X Y Z P` and
`IsBinaryNoisyChannel Y Z P a b`. -/
theorem mutualInfoRVBase2_bool_post_eq_secondDiff {Ω : Type*} [MeasurableSpace Ω]
    (X Y Z : Ω → Bool) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) {a b : ℝ}
    (hmk : IsMarkovChain X Y Z P) (hch : IsBinaryNoisyChannel Y Z P a b) :
    mutualInfoRVBase2 X Z P =
      secondDiff (realBinaryEntropyBits ∘ binaryChannelMap a b)
        (P.real (X ⁻¹' {false} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {false}))
        (P.real (X ⁻¹' {true} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {true}))
        (P.real (X ⁻¹' {false})) := by
  rw [mutualInfoRVBase2_bool_eq_secondDiff X Z P hX hZ]
  have hp_sub : P.real (X ⁻¹' {true}) = 1 - P.real (X ⁻¹' {false}) := by
    have h := measureReal_bool_partition (P := P) hX; rw [probReal_univ] at h; linarith
  by_cases hp0 : P.real (X ⁻¹' {false}) = 0
  · simp [hp0]
  by_cases hp1 : P.real (X ⁻¹' {false}) = 1
  · simp [hp1]
  have hX1_ne : P.real (X ⁻¹' {true}) ≠ 0 := by rw [hp_sub]; exact sub_ne_zero.mpr (Ne.symm hp1)
  have hZX : ∀ i : Bool, P.real (X ⁻¹' {i}) ≠ 0 →
      P.real (X ⁻¹' {i} ∩ Z ⁻¹' {false}) / P.real (X ⁻¹' {i}) =
        binaryChannelMap a b (P.real (X ⁻¹' {i} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {i})) := by
    intro i hi
    have hpart_Z : P.real (X ⁻¹' {i} ∩ Z ⁻¹' {false}) =
        P.real (X ⁻¹' {i} ∩ (Y ⁻¹' {false} ∩ Z ⁻¹' {false})) +
          P.real (X ⁻¹' {i} ∩ (Y ⁻¹' {true} ∩ Z ⁻¹' {false})) := by
      have h := measureReal_inter_bool_partition (P := P) (X ⁻¹' {i} ∩ Z ⁻¹' {false}) hY
      have he0 : (X ⁻¹' {i} ∩ Z ⁻¹' {false}) ∩ Y ⁻¹' {false} =
          X ⁻¹' {i} ∩ (Y ⁻¹' {false} ∩ Z ⁻¹' {false}) := by ext ω; simp; tauto
      have he1 : (X ⁻¹' {i} ∩ Z ⁻¹' {false}) ∩ Y ⁻¹' {true} =
          X ⁻¹' {i} ∩ (Y ⁻¹' {true} ∩ Z ⁻¹' {false}) := by ext ω; simp; tauto
      rw [he0, he1] at h; exact h.symm
    have hstep : ∀ y : Bool, ∀ c : ℝ,
        P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {false}) = c * P.real (Y ⁻¹' {y}) →
        P.real (X ⁻¹' {i} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {false})) =
          c * P.real (X ⁻¹' {i} ∩ Y ⁻¹' {y}) := by
      intro y c hc
      by_cases hy : P.real (Y ⁻¹' {y}) = 0
      · have h1 : P.real (X ⁻¹' {i} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {false})) = 0 :=
          le_antisymm ((measureReal_mono (Set.inter_subset_right.trans
            Set.inter_subset_left)).trans_eq hy) measureReal_nonneg
        have h2 : P.real (X ⁻¹' {i} ∩ Y ⁻¹' {y}) = 0 :=
          le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hy) measureReal_nonneg
        rw [h1, h2, mul_zero]
      · apply mul_right_cancel₀ hy
        rw [hmk i y false, Set.inter_comm (Z ⁻¹' {false}) (Y ⁻¹' {y}), hc]; ring
    have hpart_Y := measureReal_inter_bool_partition (P := P) (X ⁻¹' {i}) hY
    have h1sub : P.real (X ⁻¹' {i} ∩ Y ⁻¹' {true}) / P.real (X ⁻¹' {i}) =
        1 - P.real (X ⁻¹' {i} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {i}) := by
      field_simp [hi]; linarith
    rw [hpart_Z, hstep false (1 - a) (hch.false_false hZ), hstep true b hch.2, add_div,
      mul_div_assoc, mul_div_assoc, h1sub, binaryChannelMap_apply]
  rw [hZX false hp0, hZX true hX1_ne, secondDiff_def, secondDiff_def]
  simp only [Function.comp_apply]
  have haff : P.real (X ⁻¹' {false}) *
        binaryChannelMap a b (P.real (X ⁻¹' {false} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {false})) +
      (1 - P.real (X ⁻¹' {false})) *
        binaryChannelMap a b (P.real (X ⁻¹' {true} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {true})) =
      binaryChannelMap a b
        (P.real (X ⁻¹' {false}) *
          (P.real (X ⁻¹' {false} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {false})) +
        (1 - P.real (X ⁻¹' {false})) *
          (P.real (X ⁻¹' {true} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {true}))) := by
    simp only [binaryChannelMap_apply]; ring
  rw [haff]

/-- Extended-real variational second-derivative supremum principle (re-export of
`Variational.sSup_secondDiff_div_eq_ereal`). -/
theorem variational_secondDiff_ratio_sup_ereal {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1)) (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 1)) (hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 1))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1))
    (hg_sign : (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv g) s) ∨
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv g) s < 0)) :
    sSup { r : EReal | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y ∧
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, r = ((secondDiff f x y t / secondDiff g x y t : ℝ) : EReal) } =
      sSup { r : EReal | ∃ s ∈ Set.Ioo (0 : ℝ) 1,
        r = ((deriv (deriv f) s / deriv (deriv g) s : ℝ) : EReal) } :=
  sSup_secondDiff_div_eq_ereal hf_cont hg_cont hf_diff hg_diff hf_diff2 hg_diff2 hg_sign

/-- Real-valued variational second-derivative supremum principle (re-export of
`Variational.sSup_secondDiff_div_eq_real`). -/
theorem variational_secondDiff_ratio_sup_real {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1)) (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 1)) (hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 1))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1))
    (hg_sign : (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv g) s) ∨
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv g) s < 0))
    (hbdd : BddAbove { r : ℝ | ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      r = deriv (deriv f) s / deriv (deriv g) s }) :
    sSup { r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y ∧
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, r = secondDiff f x y t / secondDiff g x y t } =
      sSup { r : ℝ | ∃ s ∈ Set.Ioo (0 : ℝ) 1, r = deriv (deriv f) s / deriv (deriv g) s } :=
  sSup_secondDiff_div_eq_real hf_cont hg_cont hf_diff hg_diff hf_diff2 hg_diff2 hg_sign hbdd

/-- Counterexamples demonstrating why the naive convexity hypotheses of the variational ratio
lemma require nonvanishing constant-sign `g''` (`f(t) = t^2` strictly convex, `g = 0` affine) and
boundedness of `f'' / g''` (`f(t) = t^2, g(t) = t^4` unboundedness). -/
theorem exists_convex_secondDiff_ratio_counterexamples :
    (∃ f g : ℝ → ℝ,
      StrictConvexOn ℝ (Set.Icc 0 1) f ∧ ConvexOn ℝ (Set.Icc 0 1) g ∧
      ContinuousOn f (Set.Icc 0 1) ∧ ContinuousOn g (Set.Icc 0 1) ∧
      DifferentiableOn ℝ f (Set.Ioo 0 1) ∧ DifferentiableOn ℝ g (Set.Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv f) (Set.Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y →
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, secondDiff f x y t ≠ 0) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv f) s) ∧
      (∀ x y t : ℝ, secondDiff g x y t = 0) ∧
      (∀ s : ℝ, deriv (deriv g) s = 0)) ∧
    (∃ f g : ℝ → ℝ,
      StrictConvexOn ℝ (Set.Icc 0 1) f ∧ StrictConvexOn ℝ (Set.Icc 0 1) g ∧
      ContinuousOn f (Set.Icc 0 1) ∧ ContinuousOn g (Set.Icc 0 1) ∧
      DifferentiableOn ℝ f (Set.Ioo 0 1) ∧ DifferentiableOn ℝ g (Set.Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv f) (Set.Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv g) s) ∧
      ¬ BddAbove { r : ℝ | ∃ s ∈ Set.Ioo (0 : ℝ) 1,
        r = deriv (deriv f) s / deriv (deriv g) s } ∧
      ¬ BddAbove { r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y ∧
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, r = secondDiff f x y t / secondDiff g x y t }) := by
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by ext t; simp
  refine ⟨⟨fun t ↦ t ^ 2, fun _ ↦ 0,
    ⟨convex_Icc 0 1, fun x _ y _ hxy a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hpos := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
      nlinarith⟩,
    convexOn_const 0 (convex_Icc 0 1), (continuous_pow 2).continuousOn, continuousOn_const,
    (differentiable_pow 2).differentiableOn, differentiableOn_const 0,
    by rw [hd1]; exact (differentiable_id.const_mul 2).differentiableOn,
    by rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ 0 by ext t; simp]
       exact differentiableOn_const 0,
    fun x _ y _ hxy t ht ↦ ne_of_lt (by
      rw [secondDiff_def]
      have hpos := mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
      nlinarith),
    fun s _ ↦ by rw [hd1]; simp,
    fun x y t ↦ by simp [secondDiff_def], fun s ↦ by simp⟩,
    exists_strictConvexOn_secondDiff_div_unbounded⟩

/-- The base-`2` binary entropy `realBinaryEntropyBits` is not convex on `[0, 1]` (witnessing why
`\label{lem: ratiosup}` must allow concave `g` with `g'' < 0` on `(0, 1)` when applied to `h_2`). -/
theorem not_convexOn_realBinaryEntropyBits : ¬ ConvexOn ℝ (Set.Icc 0 1) realBinaryEntropyBits := by
  intro hconv
  have hmid := hconv.2 (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, realBinaryEntropyBits_half,
    realBinaryEntropyBits_zero, realBinaryEntropyBits_one, add_zero] at hmid
  norm_num at hmid

end SecondDiffAndVariational

/-! ### Section 2.1: Gate SDPI and optimal signal rate -/

section GateSDPI

private lemma hasDerivAt_channelMap (a b s : ℝ) :
    HasDerivAt (binaryChannelMap a b) (1 - a - b) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 - a - b) * t + b) (1 - a - b) s := by
    simpa using ((hasDerivAt_id s).const_mul (1 - a - b)).add_const b
  exact hlin.congr_of_eventuallyEq (Eventually.of_forall (binaryChannelMap_eq_affine a b))

private lemma hasDerivAt_realBinaryEntropyBits_comp_channelMap {a b s : ℝ}
    (hs : binaryChannelMap a b s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (realBinaryEntropyBits ∘ binaryChannelMap a b)
      ((1 - a - b) * ((Real.log (1 - binaryChannelMap a b s) -
        Real.log (binaryChannelMap a b s)) / Real.log 2)) s := by
  have h := (hasDerivAt_realBinaryEntropyBits hs.1 hs.2).comp s (hasDerivAt_channelMap a b s)
  refine h.congr_deriv ?_
  rw [Real.logb, Real.log_div (sub_pos.mpr hs.2).ne' hs.1.ne', mul_comm]

private lemma hasDeriv2_realBinaryEntropyBits_comp_channelMap {a b : ℝ}
    (hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, binaryChannelMap a b s ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (realBinaryEntropyBits ∘ binaryChannelMap a b))
      (-(1 - a - b) ^ 2 / (binaryChannelMap a b s * (1 - binaryChannelMap a b s) * Real.log 2))
      s := by
  let ψ : ℝ → ℝ := fun t ↦ (1 - a - b) *
    ((Real.log (1 - binaryChannelMap a b t) - Real.log (binaryChannelMap a b t)) / Real.log 2)
  have hev : deriv (realBinaryEntropyBits ∘ binaryChannelMap a b) =ᶠ[𝓝 s] ψ :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦
      (hasDerivAt_realBinaryEntropyBits_comp_channelMap (hIoo t ht)).deriv
  have hmem := hIoo s hs
  have hA0 : binaryChannelMap a b s ≠ 0 := hmem.1.ne'
  have hA1 : 1 - binaryChannelMap a b s ≠ 0 := sub_ne_zero.mpr hmem.2.ne.symm
  have hA := hasDerivAt_channelMap a b s
  have h1m : HasDerivAt (fun t ↦ 1 - binaryChannelMap a b t) (-(1 - a - b)) s := by
    simpa using hA.const_sub 1
  have hlog1 := (Real.hasDerivAt_log hA1).comp s h1m
  have hlog0 := (Real.hasDerivAt_log hA0).comp s hA
  refine (((hlog1.sub hlog0).div_const (Real.log 2)).const_mul (1 - a - b)).congr_of_eventuallyEq
    hev |>.congr_deriv ?_
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hA0, hA1, hlog2]; ring

private lemma differentiableOn_deriv_realBinaryEntropyBits :
    DifferentiableOn ℝ (deriv realBinaryEntropyBits) (Set.Ioo (0 : ℝ) 1) := by
  intro s hs
  have hev : deriv realBinaryEntropyBits =ᶠ[𝓝 s]
      fun t ↦ (Real.log (1 - t) - Real.log t) / Real.log 2 :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ by
      rw [deriv_realBinaryEntropyBits ht.1 ht.2, Real.logb,
        Real.log_div (sub_pos.mpr ht.2).ne' ht.1.ne']
  have h1m : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
  have hlog1 := (Real.hasDerivAt_log (sub_ne_zero.mpr hs.2.ne.symm)).comp s h1m
  exact (((hlog1.sub (Real.hasDerivAt_log hs.1.ne')).div_const (Real.log 2)).congr_of_eventuallyEq
    hev).differentiableAt.differentiableWithinAt

private lemma deriv2_realBinaryEntropyBits_neg {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv realBinaryEntropyBits) s < 0 := by
  rw [show deriv (deriv realBinaryEntropyBits) s = deriv^[2] realBinaryEntropyBits s from rfl,
    deriv2_realBinaryEntropyBits]
  exact div_neg_of_neg_of_pos (by norm_num)
    (mul_pos (mul_pos hs.1 (sub_pos.mpr hs.2)) (Real.log_pos one_lt_two))

private lemma deriv2_ratio_channelMap {a b : ℝ}
    (hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, binaryChannelMap a b s ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (realBinaryEntropyBits ∘ binaryChannelMap a b)) s /
        deriv (deriv realBinaryEntropyBits) s =
      s * (1 - s) * (1 - a - b) ^ 2 /
        (binaryChannelMap a b s * (1 - binaryChannelMap a b s)) := by
  have hmem := hIoo s hs
  have hAs : 0 < binaryChannelMap a b s * (1 - binaryChannelMap a b s) :=
    mul_pos hmem.1 (sub_pos.mpr hmem.2)
  have hs_pos : 0 < s * (1 - s) := mul_pos hs.1 (sub_pos.mpr hs.2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [(hasDeriv2_realBinaryEntropyBits_comp_channelMap hIoo hs).deriv,
    show deriv (deriv realBinaryEntropyBits) s = deriv^[2] realBinaryEntropyBits s from rfl,
    deriv2_realBinaryEntropyBits]
  field_simp [hAs.ne', hs_pos.ne', hlog2.ne']

/-- **Gate strong data-processing inequality** (`thm: gatespdi`, multiplicative form):
for a binary input `X`, binary gate output `Y`, and `(a, b)`-noisy output `Z` forming a Markov
chain `X - Y - Z`, `I_2(X; Z) ≤ c_{a,b} * I_2(X; Y)`. -/
theorem gate_sdpi_mul {Ω : Type*} [MeasurableSpace Ω]
    (X Y Z : Ω → Bool) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hmk : IsMarkovChain X Y Z P) (hch : IsBinaryNoisyChannel Y Z P a b) :
    mutualInfoRVBase2 X Z P ≤ sdpiContraction a b * mutualInfoRVBase2 X Y P := by
  rw [mutualInfoRVBase2_bool_eq_secondDiff X Y P hX hY,
    mutualInfoRVBase2_bool_post_eq_secondDiff X Y Z P hX hY hZ hmk hch]
  set p := P.real (X ⁻¹' {false})
  set y₀ := P.real (X ⁻¹' {false} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {false})
  set y₁ := P.real (X ⁻¹' {true} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {true})
  have hprob_le : ∀ s : Set Ω, P.real s ≤ 1 := fun s ↦
    (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
  have hy_mem : ∀ i : Bool,
      P.real (X ⁻¹' {i} ∩ Y ⁻¹' {false}) / P.real (X ⁻¹' {i}) ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
      div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left) measureReal_nonneg⟩
  by_cases hab : a + b = 1
  · have hconst : ∀ t : ℝ, binaryChannelMap a b t = b := fun t ↦ by
      rw [binaryChannelMap_eq_affine, show 1 - a - b = 0 by linarith]; ring
    have hsd0 : secondDiff (realBinaryEntropyBits ∘ binaryChannelMap a b) y₀ y₁ p = 0 := by
      rw [secondDiff_def]; simp only [Function.comp_apply, hconst]; ring
    rw [hsd0]
    exact mul_nonneg (sdpiContraction_nonneg ha0 ha1 hb0 hb1)
      (strictConcaveOn_realBinaryEntropyBits.concaveOn.secondDiff_nonneg (hy_mem false)
        (hy_mem true) measureReal_nonneg (hprob_le _))
  · by_cases hy : y₀ = y₁
    · simp [hy]
    · rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := X ⁻¹' {false})) with hp0 | hp_pos
      · simp [show p = 0 from hp0.symm]
      rcases eq_or_lt_of_le (hprob_le (X ⁻¹' {false})) with hp1 | hp_lt1
      · simp [show p = 1 from hp1]
      have hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, binaryChannelMap a b s ∈ Set.Ioo (0 : ℝ) 1 :=
        fun s hs ↦ binaryChannelMap_mem_Ioo ha0 ha1 hb0 hb1 hab hs
      have hf_cont : ContinuousOn (realBinaryEntropyBits ∘ binaryChannelMap a b) (Set.Icc 0 1) :=
        continuous_realBinaryEntropyBits.comp_continuousOn
          ((continuous_const.mul continuous_id).add
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      have hf_diff :
          DifferentiableOn ℝ (realBinaryEntropyBits ∘ binaryChannelMap a b) (Set.Ioo 0 1) :=
        fun s hs ↦ (hasDerivAt_realBinaryEntropyBits_comp_channelMap
          (hIoo s hs)).differentiableAt.differentiableWithinAt
      have hg_diff : DifferentiableOn ℝ realBinaryEntropyBits (Set.Ioo 0 1) := fun s hs ↦
        (hasDerivAt_realBinaryEntropyBits hs.1 hs.2).differentiableAt.differentiableWithinAt
      have hf_diff2 :
          DifferentiableOn ℝ (deriv (realBinaryEntropyBits ∘ binaryChannelMap a b)) (Set.Ioo 0 1) :=
        fun s hs ↦ (hasDeriv2_realBinaryEntropyBits_comp_channelMap hIoo
          hs).differentiableAt.differentiableWithinAt
      have hratio : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          deriv (deriv (realBinaryEntropyBits ∘ binaryChannelMap a b)) s /
            deriv (deriv realBinaryEntropyBits) s ≤ sdpiContraction a b := by
        intro s hs
        rw [deriv2_ratio_channelMap hIoo hs,
          div_le_iff₀ (mul_pos (hIoo s hs).1 (sub_pos.mpr (hIoo s hs).2))]
        have hid := sdpiContraction_mul_channelMap_identity ha0 ha1 hb0 hb1 s
        have hnn := mul_nonneg (sdpiContraction_nonneg ha0 ha1 hb0 hb1)
          (sq_nonneg (s * Real.sqrt (a * (1 - a)) - (1 - s) * Real.sqrt (b * (1 - b))))
        linarith
      have hle := secondDiff_div_le_of_deriv2_div_le zero_lt_one hf_cont
        continuous_realBinaryEntropyBits.continuousOn hf_diff hg_diff hf_diff2
        differentiableOn_deriv_realBinaryEntropyBits
        (Or.inr fun _ hs ↦ deriv2_realBinaryEntropyBits_neg hs)
        hratio (hy_mem false) (hy_mem true) hy ⟨hp_pos, hp_lt1⟩
      have hpos := secondDiff_pos_of_deriv2_neg zero_lt_one
        continuous_realBinaryEntropyBits.continuousOn hg_diff
        differentiableOn_deriv_realBinaryEntropyBits
        (fun _ hs ↦ deriv2_realBinaryEntropyBits_neg hs)
        (hy_mem false) (hy_mem true) hy ⟨hp_pos, hp_lt1⟩
      exact (div_le_iff₀ hpos).mp hle

/-- **Gate strong data-processing inequality** (`thm: gatespdi`, positive-denominator ratio form):
when `0 < I_2(X; Y)`, `I_2(X; Z) / I_2(X; Y) ≤ c_{a,b}`. -/
theorem gate_sdpi_div {Ω : Type*} [MeasurableSpace Ω]
    (X Y Z : Ω → Bool) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hmk : IsMarkovChain X Y Z P) (hch : IsBinaryNoisyChannel Y Z P a b)
    (hI : 0 < mutualInfoRVBase2 X Y P) :
    mutualInfoRVBase2 X Z P / mutualInfoRVBase2 X Y P ≤ sdpiContraction a b :=
  (div_le_iff₀ hI).mpr (gate_sdpi_mul X Y Z P hX hY hZ ha0 ha1 hb0 hb1 hmk hch)

/-- Optimal signal rate `p^* = sqrt(b(1-b)) / (sqrt(a(1-a)) + sqrt(b(1-b)))` achieving the
contraction coefficient `sdpiContraction a b` in the variational second-derivative ratio. -/
def optimalSignalRate (a b : ℝ) : ℝ :=
  Real.sqrt (b * (1 - b)) / (Real.sqrt (a * (1 - a)) + Real.sqrt (b * (1 - b)))

/-- Definitional unfolding of `optimalSignalRate`. -/
lemma optimalSignalRate_def :
    optimalSignalRate = fun a b : ℝ ↦
      Real.sqrt (b * (1 - b)) / (Real.sqrt (a * (1 - a)) + Real.sqrt (b * (1 - b))) := by
  rfl

/-- Pointwise evaluation of `optimalSignalRate`. -/
@[simp]
theorem optimalSignalRate_apply (a b : ℝ) :
    optimalSignalRate a b =
      Real.sqrt (b * (1 - b)) / (Real.sqrt (a * (1 - a)) + Real.sqrt (b * (1 - b))) := by
  rfl

/-- For `a, b ∈ (0, 1)`, the optimal signal rate `optimalSignalRate a b` lies in `(0, 1)`. -/
theorem optimalSignalRate_mem_Ioo {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    optimalSignalRate a b ∈ Set.Ioo (0 : ℝ) 1 := by
  have hua : 0 < Real.sqrt (a * (1 - a)) := Real.sqrt_pos.mpr (mul_pos ha.1 (sub_pos.mpr ha.2))
  have hub : 0 < Real.sqrt (b * (1 - b)) := Real.sqrt_pos.mpr (mul_pos hb.1 (sub_pos.mpr hb.2))
  rw [optimalSignalRate_apply]
  exact ⟨div_pos hub (add_pos hua hub), (div_lt_one (add_pos hua hub)).mpr (by linarith)⟩

/-- For `a, b ∈ (0, 1)` with `a + b ≠ 1`, `optimalSignalRate a b` achieves `sdpiContraction a b`
as the second-derivative ratio `(h_2 ∘ A)''(p^*) / h_2''(p^*)`. -/
theorem optimalSignalRate_achieves_sdpiContraction {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a + b ≠ 1) :
    deriv (deriv (realBinaryEntropyBits ∘ binaryChannelMap a b)) (optimalSignalRate a b) /
        deriv (deriv realBinaryEntropyBits) (optimalSignalRate a b) =
      sdpiContraction a b := by
  have hp : optimalSignalRate a b ∈ Set.Ioo (0 : ℝ) 1 := optimalSignalRate_mem_Ioo ha hb
  have hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, binaryChannelMap a b s ∈ Set.Ioo (0 : ℝ) 1 :=
    fun s hs ↦ binaryChannelMap_mem_Ioo ha.1.le ha.2.le hb.1.le hb.2.le hab hs
  have hmem := hIoo (optimalSignalRate a b) hp
  have hAp_pos : 0 < binaryChannelMap a b (optimalSignalRate a b) *
      (1 - binaryChannelMap a b (optimalSignalRate a b)) := mul_pos hmem.1 (sub_pos.mpr hmem.2)
  have hua : 0 < Real.sqrt (a * (1 - a)) := Real.sqrt_pos.mpr (mul_pos ha.1 (sub_pos.mpr ha.2))
  have hub : 0 < Real.sqrt (b * (1 - b)) := Real.sqrt_pos.mpr (mul_pos hb.1 (sub_pos.mpr hb.2))
  have hzero : optimalSignalRate a b * Real.sqrt (a * (1 - a)) -
      (1 - optimalSignalRate a b) * Real.sqrt (b * (1 - b)) = 0 := by
    rw [optimalSignalRate_apply]; field_simp [(add_pos hua hub).ne']; ring
  have hid := sdpiContraction_mul_channelMap_identity ha.1.le ha.2.le hb.1.le hb.2.le
    (optimalSignalRate a b)
  rw [hzero, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hid
  rw [deriv2_ratio_channelMap hIoo hp, div_eq_iff hAp_pos.ne', hid.symm, mul_comm]

end GateSDPI

/-! ### Corollary `cor: conditioned`: Conditioned gate SDPI -/

section ConditionedGateSDPI

private lemma condEntropy_term_eq {Ω β γ : Type*} [MeasurableSpace Ω]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsFiniteMeasure P] {Q : Ω → γ} (hQ : Measurable Q)
    (U : Ω → β) (hU : Measurable U) (q : γ) :
    (∑ u : β, (P.map fun ω ↦ (U ω, Q ω)).real {(u, q)} *
      Real.log ((P.map fun ω ↦ (U ω, Q ω)).snd.real {q} /
        (P.map fun ω ↦ (U ω, Q ω)).real {(u, q)})) =
      if P (Q ⁻¹' {q}) = 0 then 0
      else P.real (Q ⁻¹' {q}) * shannonEntropyRVReal U (P[|Q ⁻¹' {q}]) := by
  have hsnd : (P.map fun ω ↦ (U ω, Q ω)).snd.real {q} = P.real (Q ⁻¹' {q}) := by
    rw [Measure.snd_map_prodMk₀ hU.aemeasurable hQ.aemeasurable, Measure.real,
      Measure.map_apply hQ (measurableSet_singleton q), Measure.real]
  have hsing : ∀ u : β, (P.map fun ω ↦ (U ω, Q ω)).real {(u, q)} =
      P.real (Q ⁻¹' {q} ∩ U ⁻¹' {u}) := fun u ↦ by
    rw [Measure.real, Measure.map_apply (hU.prodMk hQ) (measurableSet_singleton (u, q)),
      Measure.real]
    congr 2; ext ω; simp [Prod.ext_iff, and_comm]
  simp_rw [hsnd, hsing]
  by_cases hq : P (Q ⁻¹' {q}) = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h]
    have hq_real : P.real (Q ⁻¹' {q}) = 0 := by simp [Measure.real, hq]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have h0 : P.real (Q ⁻¹' {q} ∩ U ⁻¹' {u}) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq hq_real) measureReal_nonneg
    simp [h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    have h0 : P.real (Q ⁻¹' {q}) = 0 → ∀ u : β, P.real (Q ⁻¹' {q} ∩ U ⁻¹' {u}) = 0 :=
      fun hq0 u ↦ le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq hq0)
        measureReal_nonneg
    rw [sum_mul_log_div_eq_mul_sum_negMulLog (fun u ↦ P.real (Q ⁻¹' {q} ∩ U ⁻¹' {u})) h0]
    congr 1; rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    have hrhs : (P[|Q ⁻¹' {q}].map U).real {u} =
        P.real (Q ⁻¹' {q} ∩ U ⁻¹' {u}) / P.real (Q ⁻¹' {q}) := by
      rw [Measure.real, Measure.map_apply hU (measurableSet_singleton u),
        cond_apply (hQ (measurableSet_singleton q)), ENNReal.toReal_mul, ENNReal.toReal_inv,
        Measure.real, Measure.real, div_eq_inv_mul]
    exact hrhs.symm

/-- Decomposition of base-`2` conditional mutual information as a probability-weighted sum of
conditioned mutual informations:
`I_2(X; Z | Q) = ∑ q, P(Q = q) * I_2(X; Z | Q = q)`. -/
theorem condMutualInfoRVBase2_eq_sum_cond {Ω α δ γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype δ] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (X : Ω → α) (Z : Ω → δ) (Q : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hZ : Measurable Z) (hQ : Measurable Q) :
    condMutualInfoRVBase2 X Z Q P =
      ∑ q : γ, P.real (Q ⁻¹' {q}) * mutualInfoRVBase2 X Z (P[|Q ⁻¹' {q}]) := by
  have hsum_q : condMutualInfoRVReal X Z Q P =
      ∑ q : γ, if P (Q ⁻¹' {q}) = 0 then 0 else
        P.real (Q ⁻¹' {q}) * (mutualInfoRV X Z (P[|Q ⁻¹' {q}])).toReal := by
    rw [condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
      condEntropyRVReal_def, condEntropyReal_def, condEntropyReal_def, condEntropyReal_def,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 := condEntropy_term_eq P hQ X hX q
    have h2 := condEntropy_term_eq P hQ Z hZ q
    have h3 := condEntropy_term_eq P hQ (fun ω ↦ (X ω, Z ω)) (hX.prodMk hZ) q
    rw [h1, h2, h3]
    by_cases hq : P (Q ⁻¹' {q}) = 0
    · simp [hq]
    · have _ : IsProbabilityMeasure (P[|Q ⁻¹' {q}]) := cond_isProbabilityMeasure hq
      have hmi := toReal_mutualInfoRV_eq_add_sub_joint (P := P[|Q ⁻¹' {q}])
        hX.aemeasurable hZ.aemeasurable
      simp only [hq, ↓reduceIte, hmi]; ring
  rw [condMutualInfoRVBase2_def, hsum_q, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : P (Q ⁻¹' {q}) = 0
  · have hq_real : P.real (Q ⁻¹' {q}) = 0 := by simp [Measure.real, hq]
    simp [hq, hq_real]
  · simp only [hq, ↓reduceIte, mutualInfoRVBase2_def]; ring

/-- **Conditioned gate strong data-processing inequality** (`cor: conditioned`, multiplicative
form): if `(Q, X) - Y - Z` is a Markov chain and `Y, Z` form an `(a, b)`-noisy channel, then
`I_2(X; Z | Q) ≤ c_{a,b} * I_2(X; Y | Q)`. -/
theorem conditioned_gate_sdpi_mul {Ω γ : Type*} [MeasurableSpace Ω]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (X Y Z : Ω → Bool) (Q : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hQ : Measurable Q)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hmk : IsMarkovChain (fun ω ↦ (Q ω, X ω)) Y Z P) (hch : IsBinaryNoisyChannel Y Z P a b) :
    condMutualInfoRVBase2 X Z Q P ≤ sdpiContraction a b * condMutualInfoRVBase2 X Y Q P := by
  rw [condMutualInfoRVBase2_eq_sum_cond X Z Q P hX hZ hQ,
    condMutualInfoRVBase2_eq_sum_cond X Y Q P hX hY hQ, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  by_cases hq : P (Q ⁻¹' {q}) = 0
  · have hq_real : P.real (Q ⁻¹' {q}) = 0 := by simp [Measure.real, hq]
    simp [hq_real]
  · have _ : IsProbabilityMeasure (P[|Q ⁻¹' {q}]) := cond_isProbabilityMeasure hq
    have hgate := gate_sdpi_mul X Y Z (P[|Q ⁻¹' {q}]) hX hY hZ ha0 ha1 hb0 hb1
      (isMarkovChain_cond hQ hX hmk q) (hch.cond hQ (isMarkovChain_fst_of_prod hmk hX) q)
    linarith [mul_le_mul_of_nonneg_left hgate (measureReal_nonneg (μ := P) (s := Q ⁻¹' {q}))]

/-- **Conditioned gate strong data-processing inequality** (`cor: conditioned`,
positive-denominator ratio form): when `0 < I_2(X; Y | Q)`,
`I_2(X; Z | Q) / I_2(X; Y | Q) ≤ c_{a,b}`. -/
theorem conditioned_gate_sdpi_div {Ω γ : Type*} [MeasurableSpace Ω]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (X Y Z : Ω → Bool) (Q : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hQ : Measurable Q)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hmk : IsMarkovChain (fun ω ↦ (Q ω, X ω)) Y Z P) (hch : IsBinaryNoisyChannel Y Z P a b)
    (hI : 0 < condMutualInfoRVBase2 X Y Q P) :
    condMutualInfoRVBase2 X Z Q P / condMutualInfoRVBase2 X Y Q P ≤ sdpiContraction a b :=
  (div_le_iff₀ hI).mpr (conditioned_gate_sdpi_mul X Y Z Q P hX hY hZ hQ ha0 ha1 hb0 hb1 hmk hch)

end ConditionedGateSDPI

/-! ### Section 2.1 Remarks: Absence of lower bound, stationary mismatch, and witnesses -/

section RemarksAndWitnesses

private def tripleChannelPMF (y₀ y₁ a b : ℝ) (hy₀0 : 0 ≤ y₀) (hy₀1 : y₀ ≤ 1)
    (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : PMF (Bool × Bool × Bool) :=
  let W_XY := binaryNoisyChannel (1 - y₀) y₁ (sub_nonneg.mpr hy₀1) (by linarith) hy₁0 hy₁1
  let W_YZ := binaryNoisyChannel a b ha0 ha1 hb0 hb1
  (channelJointPMF (PMF.uniformFintype Bool) W_XY).bind
    fun xy ↦ (W_YZ xy.2).map fun z ↦ (xy.1, xy.2, z)

private lemma tripleChannelPMF_apply (y₀ y₁ a b : ℝ) (hy₀0 : 0 ≤ y₀) (hy₀1 : y₀ ≤ 1)
    (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (x y z : Bool) :
    tripleChannelPMF y₀ y₁ a b hy₀0 hy₀1 hy₁0 hy₁1 ha0 ha1 hb0 hb1 (x, y, z) =
      (2 : ℝ≥0∞)⁻¹ * binaryNoisyChannel (1 - y₀) y₁ (sub_nonneg.mpr hy₀1) (by linarith)
        hy₁0 hy₁1 x y * binaryNoisyChannel a b ha0 ha1 hb0 hb1 y z := by
  rw [tripleChannelPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool, channelJointPMF_apply,
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  cases x <;> cases y <;> cases z <;> simp [mul_assoc]

private lemma tripleChannelMeasure_properties (y₀ y₁ a b : ℝ)
    (hy₀0 : 0 ≤ y₀) (hy₀1 : y₀ ≤ 1) (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    let P := (tripleChannelPMF y₀ y₁ a b hy₀0 hy₀1 hy₁0 hy₁1 ha0 ha1 hb0 hb1).toMeasure
    IsMarkovChain Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P ∧
      IsBinaryNoisyChannel (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P a b ∧
      P.real (Prod.fst ⁻¹' {false}) = 1 / 2 ∧
      P.real (Prod.fst ⁻¹' {false} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {false}) /
        P.real (Prod.fst ⁻¹' {false}) = y₀ ∧
      P.real (Prod.fst ⁻¹' {true} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {false}) /
        P.real (Prod.fst ⁻¹' {true}) = y₁ := by
  intro P
  let W_XY := binaryNoisyChannel (1 - y₀) y₁ (sub_nonneg.mpr hy₀1) (by linarith) hy₁0 hy₁1
  let W_YZ := binaryNoisyChannel a b ha0 ha1 hb0 hb1
  let X : Bool × Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool × Bool → Bool := Prod.fst ∘ Prod.snd
  let Z : Bool × Bool × Bool → Bool := Prod.snd ∘ Prod.snd
  have hsing : ∀ x y z : Bool, P.real {(x, y, z)} =
      (1 / 2 : ℝ) * (W_XY x y).toReal * (W_YZ y z).toReal := fun x y z ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      tripleChannelPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp [W_XY, W_YZ]
  have hXY : ∀ x y : Bool, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
      (1 / 2 : ℝ) * (W_XY x y).toReal := fun x y ↦ by
    have hsum := measureReal_inter_bool_partition (P := P) (X ⁻¹' {x} ∩ Y ⁻¹' {y})
      (measurable_snd.comp measurable_snd)
    have h0 : (X ⁻¹' {x} ∩ Y ⁻¹' {y}) ∩ Z ⁻¹' {false} = {(x, y, false)} := by
      ext ⟨u, v, w⟩; simp [X, Y, Z, Prod.ext_iff, and_assoc]
    have h1 : (X ⁻¹' {x} ∩ Y ⁻¹' {y}) ∩ Z ⁻¹' {true} = {(x, y, true)} := by
      ext ⟨u, v, w⟩; simp [X, Y, Z, Prod.ext_iff, and_assoc]
    have hYZ1 : (W_YZ y false).toReal + (W_YZ y true).toReal = 1 := by
      simp_rw [W_YZ, toReal_binaryNoisyChannel_apply]; cases y <;> simp
    change P.real ((X ⁻¹' {x} ∩ Y ⁻¹' {y}) ∩ Z ⁻¹' {false}) +
      P.real ((X ⁻¹' {x} ∩ Y ⁻¹' {y}) ∩ Z ⁻¹' {true}) = _ at hsum
    rw [h0, h1, hsing, hsing, ← mul_add, hYZ1, mul_one] at hsum; exact hsum.symm
  have hXYZ : ∀ x y z : Bool, P.real (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) =
      (1 / 2 : ℝ) * (W_XY x y).toReal * (W_YZ y z).toReal := fun x y z ↦ by
    rw [show X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = {(x, y, z)} by
      ext ⟨u, v, w⟩; simp [X, Y, Z, Prod.ext_iff], hsing]
  have hY : ∀ y : Bool, P.real (Y ⁻¹' {y}) =
      (1 / 2 : ℝ) * ((W_XY false y).toReal + (W_XY true y).toReal) := fun y ↦ by
    have hsum := measureReal_inter_bool_partition (P := P) (Y ⁻¹' {y}) measurable_fst
    change P.real (Y ⁻¹' {y} ∩ X ⁻¹' {false}) + P.real (Y ⁻¹' {y} ∩ X ⁻¹' {true}) = _ at hsum
    rw [Set.inter_comm (Y ⁻¹' {y}), Set.inter_comm (Y ⁻¹' {y}), hXY, hXY] at hsum; linarith
  have hYZ : ∀ y z : Bool, P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) =
      P.real (Y ⁻¹' {y}) * (W_YZ y z).toReal := fun y z ↦ by
    have hsum := measureReal_inter_bool_partition (P := P) (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) measurable_fst
    have heq : ∀ x : Bool, (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ∩ X ⁻¹' {x} =
        X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := fun x ↦ by ext ω; simp; tauto
    change P.real ((Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ∩ X ⁻¹' {false}) +
      P.real ((Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ∩ X ⁻¹' {true}) = _ at hsum
    rw [heq false, heq true, hXYZ, hXYZ] at hsum
    rw [hY]
    linarith
  have hX_prob : ∀ x : Bool, P.real (X ⁻¹' {x}) = 1 / 2 := fun x ↦ by
    have hsum := measureReal_inter_bool_partition (P := P) (X ⁻¹' {x})
      (measurable_fst.comp measurable_snd)
    have hXY1 : (W_XY x false).toReal + (W_XY x true).toReal = 1 := by
      simp_rw [W_XY, toReal_binaryNoisyChannel_apply]; cases x <;> simp
    change P.real (X ⁻¹' {x} ∩ Y ⁻¹' {false}) + P.real (X ⁻¹' {x} ∩ Y ⁻¹' {true}) = _ at hsum
    rw [hXY, hXY, ← mul_add, hXY1, mul_one] at hsum; exact hsum.symm
  dsimp only [X, Y, Z] at hXY hXYZ hY hYZ hX_prob
  refine ⟨fun x y z ↦ ?_, ⟨?_, ?_⟩, hX_prob false, ?_, ?_⟩
  · rw [hXYZ, hXY, Set.inter_comm (Prod.snd ∘ Prod.snd ⁻¹' {z}), hYZ]; ring
  · rw [hYZ, mul_comm, toReal_binaryNoisyChannel_apply]; simp
  · rw [hYZ, mul_comm, toReal_binaryNoisyChannel_apply]; simp
  · rw [hXY, hX_prob, toReal_binaryNoisyChannel_apply]; simp; ring
  · rw [hXY, hX_prob, toReal_binaryNoisyChannel_apply]; simp; ring

/-- **Absence of a nontrivial lower bound**: as long as `a ∈ (0, 1)` or `b ∈ (0, 1)`, there exist
signals `(X, Y, Z)` with arbitrarily small positive ratio `I_2(X; Z) / I_2(X; Y) < ε`. -/
theorem exists_no_lower_bound_gate_sdpi {a b ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hinterior : (0 < a ∧ a < 1) ∨ (0 < b ∧ b < 1)) (hε : 0 < ε) :
    ∃ (P : Measure (Bool × Bool × Bool)) (X Y Z : Bool × Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      IsMarkovChain X Y Z P ∧ IsBinaryNoisyChannel Y Z P a b ∧
      0 < mutualInfoRVBase2 X Y P ∧
      mutualInfoRVBase2 X Z P / mutualInfoRVBase2 X Y P < ε := by
  have hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, binaryChannelMap a b s ∈ Set.Ioo (0 : ℝ) 1 := by
    intro s hs
    rcases hinterior with ⟨ha_pos, ha_lt1⟩ | ⟨hb_pos, hb_lt1⟩
    · refine ⟨lt_of_lt_of_le (mul_pos (sub_pos.mpr ha_lt1) hs.1) ?_, ?_⟩ <;>
        rw [binaryChannelMap_apply] <;> nlinarith [hs.1, hs.2, hb0, hb1]
    · refine ⟨lt_of_lt_of_le (mul_pos hb_pos (sub_pos.mpr hs.2)) ?_, ?_⟩ <;>
        rw [binaryChannelMap_apply] <;> nlinarith [hs.1, hs.2, ha0, ha1]
  let f := realBinaryEntropyBits ∘ binaryChannelMap a b
  let g := realBinaryEntropyBits
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 1) := fun s hs ↦
    (hasDerivAt_realBinaryEntropyBits_comp_channelMap
      (hIoo s hs)).differentiableAt.differentiableWithinAt
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1) := fun s hs ↦
    (hasDerivAt_realBinaryEntropyBits hs.1 hs.2).differentiableAt.differentiableWithinAt
  have hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 1) := fun s hs ↦
    (hasDeriv2_realBinaryEntropyBits_comp_channelMap hIoo
      hs).differentiableAt.differentiableWithinAt
  have h1ab_sq : (1 - a - b) ^ 2 ≤ 1 := by nlinarith
  have hex_t0 : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv f) t₀ / deriv (deriv g) t₀ < ε := by
    rcases hinterior with ⟨ha_pos, ha_lt1⟩ | ⟨hb_pos, hb_lt1⟩
    · let t₀ : ℝ := 1 - min (1 / 4) (ε * a * (1 - a) / 8)
      have hmin_pos : 0 < min (1 / 4) (ε * a * (1 - a) / 8) :=
        lt_min (by norm_num) (by positivity [hε, ha_pos, sub_pos.mpr ha_lt1])
      have ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [min_le_left (1 / 4 : ℝ) (ε * a * (1 - a) / 8)], by linarith⟩
      have ht₀_ge : 1 / 2 ≤ t₀ := by linarith [min_le_left (1 / 4 : ℝ) (ε * a * (1 - a) / 8)]
      have hden_ge : a * (1 - a) / 4 ≤
          binaryChannelMap a b t₀ * (1 - binaryChannelMap a b t₀) := by
        rw [binaryChannelMap_apply]
        have hlo : (1 - a) * (1 / 2) ≤ (1 - a) * t₀ + b * (1 - t₀) := by
          nlinarith [sub_nonneg.mpr ha1, hb0, ht₀.2]
        have hhi : a * (1 / 2) ≤ 1 - ((1 - a) * t₀ + b * (1 - t₀)) := by
          nlinarith [sub_nonneg.mpr hb1, ht₀.2]
        nlinarith [mul_le_mul hlo hhi (mul_nonneg ha0 (by norm_num))
          (le_trans (mul_nonneg (sub_nonneg.mpr ha1) (by norm_num)) hlo)]
      refine ⟨t₀, ht₀, ?_⟩
      rw [deriv2_ratio_channelMap hIoo ht₀]
      calc t₀ * (1 - t₀) * (1 - a - b) ^ 2 /
            (binaryChannelMap a b t₀ * (1 - binaryChannelMap a b t₀))
          ≤ (1 - t₀) / (a * (1 - a) / 4) := div_le_div₀ (sub_nonneg.mpr ht₀.2.le)
            (by
              have ht1 : t₀ * (1 - t₀) ≤ 1 - t₀ := by nlinarith [ht₀.1, ht₀.2]
              have hmul : t₀ * (1 - t₀) * (1 - a - b) ^ 2 ≤ t₀ * (1 - t₀) :=
                mul_le_of_le_one_right (mul_nonneg ht₀.1.le (sub_nonneg.mpr ht₀.2.le)) h1ab_sq
              linarith)
            (by positivity [ha_pos, sub_pos.mpr ha_lt1]) hden_ge
        _ ≤ (ε * a * (1 - a) / 8) / (a * (1 - a) / 4) := by
            gcongr; dsimp [t₀]; linarith [min_le_right (1 / 4 : ℝ) (ε * a * (1 - a) / 8)]
        _ = ε / 2 := by field_simp [ha_pos.ne', (sub_pos.mpr ha_lt1).ne']; ring
        _ < ε := half_lt_self hε
    · let t₀ : ℝ := min (1 / 4) (ε * b * (1 - b) / 8)
      have hmin_pos : 0 < t₀ :=
        lt_min (by norm_num) (by positivity [hε, hb_pos, sub_pos.mpr hb_lt1])
      have ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hmin_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
      have h1mt₀_ge : 1 / 2 ≤ 1 - t₀ := by
        linarith [min_le_left (1 / 4 : ℝ) (ε * b * (1 - b) / 8)]
      have hden_ge : b * (1 - b) / 4 ≤
          binaryChannelMap a b t₀ * (1 - binaryChannelMap a b t₀) := by
        rw [binaryChannelMap_apply]
        have hlo : b * (1 / 2) ≤ (1 - a) * t₀ + b * (1 - t₀) := by
          nlinarith [sub_nonneg.mpr ha1, ht₀.1]
        have hhi : (1 - b) * (1 / 2) ≤ 1 - ((1 - a) * t₀ + b * (1 - t₀)) := by
          nlinarith [sub_nonneg.mpr hb1, ha0, ht₀.1]
        nlinarith [mul_le_mul hlo hhi (mul_nonneg (sub_nonneg.mpr hb1) (by norm_num))
          (le_trans (mul_nonneg hb0 (by norm_num)) hlo)]
      refine ⟨t₀, ht₀, ?_⟩
      rw [deriv2_ratio_channelMap hIoo ht₀]
      calc t₀ * (1 - t₀) * (1 - a - b) ^ 2 /
            (binaryChannelMap a b t₀ * (1 - binaryChannelMap a b t₀))
          ≤ t₀ / (b * (1 - b) / 4) := div_le_div₀ ht₀.1.le
            (by
              have ht1 : t₀ * (1 - t₀) ≤ t₀ := by nlinarith [ht₀.1, ht₀.2]
              have hmul : t₀ * (1 - t₀) * (1 - a - b) ^ 2 ≤ t₀ * (1 - t₀) :=
                mul_le_of_le_one_right (mul_nonneg ht₀.1.le (sub_nonneg.mpr ht₀.2.le)) h1ab_sq
              linarith)
            (by positivity [hb_pos, sub_pos.mpr hb_lt1]) hden_ge
        _ ≤ (ε * b * (1 - b) / 8) / (b * (1 - b) / 4) := by gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp [hb_pos.ne', (sub_pos.mpr hb_lt1).ne']; ring
        _ < ε := half_lt_self hε
  obtain ⟨t₀, ht₀, hlim_lt⟩ := hex_t0
  have htend := tendsto_secondDiff_div_midpoint ht₀ hf_diff hg_diff
    (hf_diff2.differentiableAt (isOpen_Ioo.mem_nhds ht₀))
    (differentiableOn_deriv_realBinaryEntropyBits.differentiableAt (isOpen_Ioo.mem_nhds ht₀))
    (deriv2_realBinaryEntropyBits_neg ht₀).ne
  obtain ⟨δ, hδ_lt, hδ_pos, hδ_bound⟩ := ((htend.eventually (gt_mem_nhds hlim_lt)).and
    (Ioo_mem_nhdsGT (lt_min ht₀.1 (sub_pos.mpr ht₀.2)))).exists
  have hy₀0 : 0 ≤ t₀ - δ := by linarith [lt_of_lt_of_le hδ_bound (min_le_left _ _)]
  have hy₀1 : t₀ - δ ≤ 1 := by linarith [ht₀.2]
  have hy₁0 : 0 ≤ t₀ + δ := by linarith [ht₀.1]
  have hy₁1 : t₀ + δ ≤ 1 := by linarith [lt_of_lt_of_le hδ_bound (min_le_right _ _)]
  let P := (tripleChannelPMF (t₀ - δ) (t₀ + δ) a b hy₀0 hy₀1 hy₁0 hy₁1 ha0 ha1 hb0 hb1).toMeasure
  obtain ⟨hmk, hch, hp, hy₀_eq, hy₁_eq⟩ :=
    tripleChannelMeasure_properties (t₀ - δ) (t₀ + δ) a b hy₀0 hy₀1 hy₁0 hy₁1 ha0 ha1 hb0 hb1
  have hX_meas : Measurable (Prod.fst : Bool × Bool × Bool → Bool) := measurable_fst
  have hY_meas : Measurable (Prod.fst ∘ Prod.snd : Bool × Bool × Bool → Bool) :=
    measurable_fst.comp measurable_snd
  have hZ_meas : Measurable (Prod.snd ∘ Prod.snd : Bool × Bool × Bool → Bool) :=
    measurable_snd.comp measurable_snd
  have hMI_XY : mutualInfoRVBase2 Prod.fst (Prod.fst ∘ Prod.snd) P =
      secondDiff g (t₀ - δ) (t₀ + δ) (1 / 2) := by
    rw [mutualInfoRVBase2_bool_eq_secondDiff Prod.fst (Prod.fst ∘ Prod.snd) P hX_meas hY_meas,
      hy₀_eq, hy₁_eq, hp]
  have hMI_XZ : mutualInfoRVBase2 Prod.fst (Prod.snd ∘ Prod.snd) P =
      secondDiff f (t₀ - δ) (t₀ + δ) (1 / 2) := by
    rw [mutualInfoRVBase2_bool_post_eq_secondDiff Prod.fst (Prod.fst ∘ Prod.snd)
      (Prod.snd ∘ Prod.snd) P hX_meas hY_meas hZ_meas hmk hch, hy₀_eq, hy₁_eq, hp]
  have hMI_pos : 0 < mutualInfoRVBase2 Prod.fst (Prod.fst ∘ Prod.snd) P := by
    rw [hMI_XY]
    exact secondDiff_pos_of_deriv2_neg zero_lt_one continuous_realBinaryEntropyBits.continuousOn
      hg_diff differentiableOn_deriv_realBinaryEntropyBits
      (fun _ hs ↦ deriv2_realBinaryEntropyBits_neg hs)
      ⟨hy₀0, hy₀1⟩ ⟨hy₁0, hy₁1⟩ (by linarith) ⟨by norm_num, by norm_num⟩
  exact ⟨P, Prod.fst, Prod.fst ∘ Prod.snd, Prod.snd ∘ Prod.snd, inferInstance,
    hX_meas, hY_meas, hZ_meas, hmk, hch, hMI_pos, by rw [hMI_XZ, hMI_XY]; exact hδ_lt⟩

/-- **Mismatch between optimal signal rate and channel stationary distribution** (Section 2.1
remark): for `a = 1/2, b = 1/4`, `optimalSignalRate (1/2) (1/4)` differs from `1/3` and `2/3`.
-/
theorem optimalSignalRate_ne_stationary :
    optimalSignalRate (1 / 2) (1 / 4) ≠ (1 / 4 : ℝ) / (1 / 2 + 1 / 4) ∧
      optimalSignalRate (1 / 2) (1 / 4) ≠ (1 / 2 : ℝ) / (1 / 2 + 1 / 4) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
  have hval : optimalSignalRate (1 / 2) (1 / 4) = Real.sqrt 3 / (2 + Real.sqrt 3) := by
    rw [optimalSignalRate_apply,
      show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (1 / 4 : ℝ) * (1 - 1 / 4) = 3 * (1 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    field_simp [hpos.ne']; ring
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩ <;> rw [hval] at heq
  · rw [show (1 / 4 : ℝ) / (1 / 2 + 1 / 4) = 1 / 3 by norm_num,
      div_eq_div_iff hpos.ne' (by norm_num)] at heq
    nlinarith [hsq3]
  · rw [show (1 / 2 : ℝ) / (1 / 2 + 1 / 4) = 2 / 3 by norm_num,
      div_eq_div_iff hpos.ne' (by norm_num)] at heq
    nlinarith [hsq3]

/-- Non-trivial joint witness for `gate_sdpi_mul` and `gate_sdpi_div` at `a = 1/4, b = 1/3`
with `0 < sdpiContraction (1/4) (1/3) < 1` and `0 < mutualInfoRVBase2 X Y P`. -/
theorem exists_gate_sdpi_witness :
    ∃ (P : Measure (Bool × Bool × Bool)) (X Y Z : Bool × Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      IsMarkovChain X Y Z P ∧ IsBinaryNoisyChannel Y Z P (1 / 4) (1 / 3) ∧
      0 < sdpiContraction (1 / 4) (1 / 3) ∧ sdpiContraction (1 / 4) (1 / 3) < 1 ∧
      0 < mutualInfoRVBase2 X Y P ∧
      mutualInfoRVBase2 X Z P ≤ sdpiContraction (1 / 4) (1 / 3) * mutualInfoRVBase2 X Y P := by
  let P := (tripleChannelPMF (1 / 4) (3 / 4) (1 / 4) (1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).toMeasure
  obtain ⟨hmk, hch, hp, hy₀, hy₁⟩ :=
    tripleChannelMeasure_properties (1 / 4) (3 / 4) (1 / 4) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hX_meas : Measurable (Prod.fst : Bool × Bool × Bool → Bool) := measurable_fst
  have hY_meas : Measurable (Prod.fst ∘ Prod.snd : Bool × Bool × Bool → Bool) :=
    measurable_fst.comp measurable_snd
  have hZ_meas : Measurable (Prod.snd ∘ Prod.snd : Bool × Bool × Bool → Bool) :=
    measurable_snd.comp measurable_snd
  have hc_pos : 0 < sdpiContraction (1 / 4) (1 / 3) :=
    lt_of_le_of_ne
      (sdpiContraction_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      fun h0 ↦ by
        have hs := (sdpiContraction_eq_zero_iff (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).mp h0.symm
        norm_num at hs
  have hc_lt1 : sdpiContraction (1 / 4) (1 / 3) < 1 :=
    lt_of_le_of_ne (sdpiContraction_le_one (1 / 4) (1 / 3)) fun h1 ↦ by
      have hd := (sdpiContraction_eq_one_iff (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).mp h1
      norm_num at hd
  have hg_diff : DifferentiableOn ℝ realBinaryEntropyBits (Set.Ioo 0 1) := fun s hs ↦
    (hasDerivAt_realBinaryEntropyBits hs.1 hs.2).differentiableAt.differentiableWithinAt
  have hMI_pos : 0 < mutualInfoRVBase2 Prod.fst (Prod.fst ∘ Prod.snd) P := by
    rw [mutualInfoRVBase2_bool_eq_secondDiff Prod.fst (Prod.fst ∘ Prod.snd) P hX_meas hY_meas,
      hy₀, hy₁, hp]
    exact secondDiff_pos_of_deriv2_neg zero_lt_one continuous_realBinaryEntropyBits.continuousOn
      hg_diff differentiableOn_deriv_realBinaryEntropyBits
      (fun _ hs ↦ deriv2_realBinaryEntropyBits_neg hs)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      ⟨by norm_num, by norm_num⟩
  exact ⟨P, Prod.fst, Prod.fst ∘ Prod.snd, Prod.snd ∘ Prod.snd, inferInstance, hX_meas, hY_meas,
    hZ_meas, hmk, hch, hc_pos, hc_lt1, hMI_pos,
    gate_sdpi_mul Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P
      hX_meas hY_meas hZ_meas (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmk hch⟩

end RemarksAndWitnesses

end Papers.arxiv_2507_15108

end
