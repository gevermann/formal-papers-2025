module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Xu, Wei Zhao, "Privacy-Constrained
   Signals", arXiv:2511.21196 (v1), https://arxiv.org/abs/2511.21196. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.21196/README.md.
-/

public import Papers.arxiv_2511_21196.PosteriorMeanTwoPointNecessity
public import PaperLib.Probability.ConvexOrder.MartingaleStrassen

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Measurable Two-Point Selectors and Two-Sided Martingale Barycenters

This module constructs the measurable selection and two-sided conditional barycenter tools
supporting Proposition 3 (`\label{prp:expectation}`, `pcs.tex`, lines 521–524, Appendix A.2,
lines 783–796) of Zhang Xu and Wei Zhao, *Privacy-Constrained Signals* (`arXiv:2511.21196v1`):

- **Measurable two-point support selectors (`orderedLowTheta`, `orderedHighTheta`)**: on any
  standard Borel state space `Θ`, constructs Borel-measurable selectors `Δ(Θ) → Θ` recovering
  the `f`-ordered support points of every two-point belief `ν` (`IsTwoPointStatisticBelief f ν`),
  and proves `null_equal_values_of_frontier` (frontier distributions assign zero mass to
  non-Dirac two-point beliefs whose support points share the same `f`-value).
- **Measurable two-sided martingale excess (`posExcessMeas`, `negExcessMeas`)**: constructs
  Borel-measurable versions of `y ↦ ∫ max (z - y) 0 dQ(y)` and `y ↦ ∫ max (y - z) 0 dQ(y)`
  for a Markov kernel `Q : Kernel ℝ ℝ`, together with the two-sided Jensen inequality
  (`twoSidedJensen_le`) and measurable two-point belief blending (`twoPointBlend`).

## Main declarations

* `Papers.«arxiv-2511.21196».orderedLowTheta`, `Papers.«arxiv-2511.21196».orderedHighTheta`:
  Borel-measurable `f`-ordered support selectors on `ProbabilityMeasure Θ`.
* `Papers.«arxiv-2511.21196».orderedTwoPoint_spec`: representation and strict interior-mean
  property of `orderedLowTheta` and `orderedHighTheta`.
* `Papers.«arxiv-2511.21196».null_equal_values_of_frontier`: frontier nullity of non-Dirac
  beliefs whose two support points have equal `f`-values.
* `Papers.«arxiv-2511.21196».posExcessMeas`, `Papers.«arxiv-2511.21196».negExcessMeas`:
  measurable one-sided martingale excess functions for a Markov kernel on `ℝ`.
* `Papers.«arxiv-2511.21196».twoSidedJensen_le`: two-sided conditional barycenter Jensen bound.
* `Papers.«arxiv-2511.21196».twoPointBlend`: clamped convex combination of two Dirac masses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2511_21196

section PosteriorMeanSelection

private lemma measurable_proba_apply' {Θ : Type*} [MeasurableSpace Θ]
    {A : Set Θ} (hA : MeasurableSet A) :
    Measurable fun ν : ProbabilityMeasure Θ ↦ (ν : Measure Θ) A := by
  have h_eq : (fun ν : ProbabilityMeasure Θ ↦ (ν : Measure Θ) A) =
      fun ν ↦ TauCeti.Probability.samplingKernel Θ ν A := by
    ext ν
    rw [TauCeti.Probability.samplingKernel_apply]
  rw [h_eq]
  exact ProbabilityTheory.Kernel.measurable_coe (TauCeti.Probability.samplingKernel Θ) hA

private lemma measurableSet_eq_fun' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] {g₁ g₂ : X → Y} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    MeasurableSet {x : X | g₁ x = g₂ x} :=
  measurableSet_eq_fun hg₁ hg₂

/-! ### Measurable two-point support selector on `StandardBorelSpace Θ` -/

private def dyadicGrid (n m : ℕ) : ℝ := (m : ℝ) / (2 : ℝ) ^ n - (2 : ℝ) ^ n

private lemma dyadicGrid_le_iff {n m : ℕ} {x : ℝ} :
    x ≤ dyadicGrid n m ↔ (x + (2 : ℝ) ^ n) * (2 : ℝ) ^ n ≤ (m : ℝ) := by
  dsimp only [dyadicGrid]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [le_sub_iff_add_le, le_div_iff₀ h2]

private lemma dyadicGrid_lt_iff {n m : ℕ} {x : ℝ} :
    dyadicGrid n m < x ↔ (m : ℝ) < (x + (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
  rw [← not_le, ← not_le, not_iff_not]
  exact dyadicGrid_le_iff

private lemma dyadicGrid_ceil_bounds {n : ℕ} {x : ℝ} (hx : |x| + 1 < (2 : ℝ) ^ n) :
    x ≤ dyadicGrid n (Nat.ceil ((x + (2 : ℝ) ^ n) * (2 : ℝ) ^ n)) ∧
      dyadicGrid n (Nat.ceil ((x + (2 : ℝ) ^ n) * (2 : ℝ) ^ n)) ≤ x + (2 : ℝ)⁻¹ ^ n := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h_nn : 0 ≤ (x + (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
    have : 0 ≤ x + (2 : ℝ) ^ n := by linarith [neg_abs_le x]
    positivity
  refine ⟨?_, ?_⟩
  · rw [dyadicGrid_le_iff]
    exact Nat.le_ceil _
  · dsimp only [dyadicGrid]
    rw [sub_le_iff_le_add, div_le_iff₀ h2]
    have h_inv : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
    calc (Nat.ceil ((x + (2 : ℝ) ^ n) * (2 : ℝ) ^ n) : ℝ)
        ≤ (x + (2 : ℝ) ^ n) * (2 : ℝ) ^ n + 1 := (Nat.ceil_lt_add_one h_nn).le
      _ = (x + (2 : ℝ)⁻¹ ^ n + (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
          linarith [show (x + (2 : ℝ)⁻¹ ^ n + (2 : ℝ) ^ n) * (2 : ℝ) ^ n =
            (x + (2 : ℝ) ^ n) * (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n by ring]

private def stdRealSet (Θ : Type*) [MeasurableSpace Θ] [StandardBorelSpace Θ] : Set ℝ :=
  (exists_subset_real_measurableEquiv Θ).choose

private lemma measurableSet_stdRealSet (Θ : Type*) [MeasurableSpace Θ] [StandardBorelSpace Θ] :
    MeasurableSet (stdRealSet Θ) :=
  (exists_subset_real_measurableEquiv Θ).choose_spec.1

private def stdRealEquiv (Θ : Type*) [MeasurableSpace Θ] [StandardBorelSpace Θ] :
    Θ ≃ᵐ stdRealSet Θ :=
  (exists_subset_real_measurableEquiv Θ).choose_spec.2.some

private def stdEmb {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] (θ : Θ) : ℝ :=
  (stdRealEquiv Θ θ : ℝ)

private lemma measurable_stdEmb {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] :
    Measurable (stdEmb (Θ := Θ)) :=
  (stdRealEquiv Θ).measurable.subtype_val

private lemma injective_stdEmb {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] :
    Function.Injective (stdEmb (Θ := Θ)) :=
  Subtype.val_injective.comp (stdRealEquiv Θ).injective

private def stdEmbInv {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) (r : ℝ) : Θ := by
  classical
  exact if hr : r ∈ stdRealSet Θ then (stdRealEquiv Θ).symm ⟨r, hr⟩ else hΘ.some

private lemma measurable_stdEmbInv {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) :
    Measurable (stdEmbInv hΘ) := by
  classical
  have h_eq : stdEmbInv hΘ = fun r : ℝ ↦
      if hr : r ∈ stdRealSet Θ then (stdRealEquiv Θ).symm ⟨r, hr⟩ else hΘ.some := rfl
  rw [h_eq]
  exact Measurable.dite (stdRealEquiv Θ).symm.measurable measurable_const
    (measurableSet_stdRealSet Θ)

private lemma stdEmbInv_stdEmb {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) (θ : Θ) :
    stdEmbInv hΘ (stdEmb θ) = θ := by
  classical
  dsimp only [stdEmbInv, stdEmb]
  split_ifs with hr
  · exact (stdRealEquiv Θ).symm_apply_apply θ
  · exact absurd (stdRealEquiv Θ θ).2 hr

private def twoPointIdx₁ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (n : ℕ) (ν : ProbabilityMeasure Θ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, 0 < ((ν : Measure Θ) (stdEmb ⁻¹' Set.Iic (dyadicGrid n m))).toReal then
    Nat.find h
  else 0

private def twoPointIdx₂ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (n : ℕ) (ν : ProbabilityMeasure Θ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, 1 ≤ ((ν : Measure Θ) (stdEmb ⁻¹' Set.Iic (dyadicGrid n m))).toReal then
    Nat.find h
  else 0

private lemma measurable_twoPointIdx₁ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (n : ℕ) :
    Measurable (twoPointIdx₁ (Θ := Θ) n) := by
  let P : ℕ → Set (ProbabilityMeasure Θ) := fun m ↦
    {ν | 0 < ((ν : Measure Θ) (stdEmb ⁻¹' Set.Iic (dyadicGrid n m))).toReal}
  have hP : ∀ m, MeasurableSet (P m) := fun m ↦
    (measurableSet_Ioi (a := (0 : ℝ))).preimage
      ((measurable_proba_apply' (measurable_stdEmb measurableSet_Iic)).ennreal_toReal)
  have h_fib : ∀ k : ℕ, MeasurableSet ((twoPointIdx₁ (Θ := Θ) n) ⁻¹' {k}) := by
    intro k
    cases k with
    | zero =>
      have heq : (twoPointIdx₁ (Θ := Θ) n) ⁻¹' {0} = P 0 ∪ (⋃ m : ℕ, P m)ᶜ := by
        ext ν
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
          Set.mem_iUnion, twoPointIdx₁, P]
        split_ifs with hex
        · constructor
          · intro h0
            left
            rw [← h0]
            exact Nat.find_spec hex
          · rintro (hp0 | hno)
            · exact Nat.eq_zero_of_le_zero (Nat.find_min' hex hp0)
            · exact absurd hex fun ⟨m, hm⟩ ↦ hno ⟨m, hm⟩
        · exact ⟨fun _ ↦ Or.inr fun ⟨m, hm⟩ ↦ hex ⟨m, hm⟩, fun _ ↦ rfl⟩
      rw [heq]
      exact (hP 0).union (MeasurableSet.iUnion hP).compl
    | succ k =>
      have heq : (twoPointIdx₁ (Θ := Θ) n) ⁻¹' {k + 1} =
          P (k + 1) ∩ ⋂ j ∈ Finset.range (k + 1), (P j)ᶜ := by
        ext ν
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_compl_iff, Finset.mem_range, twoPointIdx₁, P]
        split_ifs with hex
        · constructor
          · intro hfind
            refine ⟨?_, fun j hj ↦ ?_⟩
            · rw [← hfind]
              exact Nat.find_spec hex
            · exact Nat.find_min hex (hfind ▸ hj)
          · rintro ⟨hpk, hmin⟩
            exact le_antisymm (Nat.find_min' hex hpk)
              (le_of_not_gt fun hlt ↦ hmin _ hlt (Nat.find_spec hex))
        · exact ⟨fun h ↦ False.elim h, fun ⟨hpk, _⟩ ↦ absurd ⟨k + 1, hpk⟩ hex⟩
      rw [heq]
      exact (hP (k + 1)).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hP j).compl)
  intro s _
  have hs_eq : (twoPointIdx₁ (Θ := Θ) n) ⁻¹' s =
      ⋃ k ∈ s, (twoPointIdx₁ (Θ := Θ) n) ⁻¹' {k} := by
    ext ν; simp
  rw [hs_eq]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ h_fib k

private lemma measurable_twoPointIdx₂ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (n : ℕ) :
    Measurable (twoPointIdx₂ (Θ := Θ) n) := by
  let P : ℕ → Set (ProbabilityMeasure Θ) := fun m ↦
    {ν | 1 ≤ ((ν : Measure Θ) (stdEmb ⁻¹' Set.Iic (dyadicGrid n m))).toReal}
  have hP : ∀ m, MeasurableSet (P m) := fun m ↦
    (measurableSet_Ici (a := (1 : ℝ))).preimage
      ((measurable_proba_apply' (measurable_stdEmb measurableSet_Iic)).ennreal_toReal)
  have h_fib : ∀ k : ℕ, MeasurableSet ((twoPointIdx₂ (Θ := Θ) n) ⁻¹' {k}) := by
    intro k
    cases k with
    | zero =>
      have heq : (twoPointIdx₂ (Θ := Θ) n) ⁻¹' {0} = P 0 ∪ (⋃ m : ℕ, P m)ᶜ := by
        ext ν
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
          Set.mem_iUnion, twoPointIdx₂, P]
        split_ifs with hex
        · constructor
          · intro h0
            left
            rw [← h0]
            exact Nat.find_spec hex
          · rintro (hp0 | hno)
            · exact Nat.eq_zero_of_le_zero (Nat.find_min' hex hp0)
            · exact absurd hex fun ⟨m, hm⟩ ↦ hno ⟨m, hm⟩
        · exact ⟨fun _ ↦ Or.inr fun ⟨m, hm⟩ ↦ hex ⟨m, hm⟩, fun _ ↦ rfl⟩
      rw [heq]
      exact (hP 0).union (MeasurableSet.iUnion hP).compl
    | succ k =>
      have heq : (twoPointIdx₂ (Θ := Θ) n) ⁻¹' {k + 1} =
          P (k + 1) ∩ ⋂ j ∈ Finset.range (k + 1), (P j)ᶜ := by
        ext ν
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_compl_iff, Finset.mem_range, twoPointIdx₂, P]
        split_ifs with hex
        · constructor
          · intro hfind
            refine ⟨?_, fun j hj ↦ ?_⟩
            · rw [← hfind]
              exact Nat.find_spec hex
            · exact Nat.find_min hex (hfind ▸ hj)
          · rintro ⟨hpk, hmin⟩
            exact le_antisymm (Nat.find_min' hex hpk)
              (le_of_not_gt fun hlt ↦ hmin _ hlt (Nat.find_spec hex))
        · exact ⟨fun h ↦ False.elim h, fun ⟨hpk, _⟩ ↦ absurd ⟨k + 1, hpk⟩ hex⟩
      rw [heq]
      exact (hP (k + 1)).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hP j).compl)
  intro s _
  have hs_eq : (twoPointIdx₂ (Θ := Θ) n) ⁻¹' s =
      ⋃ k ∈ s, (twoPointIdx₂ (Θ := Θ) n) ⁻¹' {k} := by
    ext ν; simp
  rw [hs_eq]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ h_fib k

private def twoPointCoord₁ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (ν : ProbabilityMeasure Θ) : ℝ :=
  (Filter.liminf (fun n ↦ (dyadicGrid n (twoPointIdx₁ n ν) : EReal)) Filter.atTop).toReal

private def twoPointCoord₂ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (ν : ProbabilityMeasure Θ) : ℝ :=
  (Filter.liminf (fun n ↦ (dyadicGrid n (twoPointIdx₂ n ν) : EReal)) Filter.atTop).toReal

private lemma measurable_twoPointCoord₁ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] :
    Measurable (twoPointCoord₁ (Θ := Θ)) := by
  have h_term : ∀ n : ℕ, Measurable fun ν : ProbabilityMeasure Θ ↦
      (dyadicGrid n (twoPointIdx₁ n ν) : EReal) := fun n ↦
    (EReal.measurableEmbedding_coe.measurable.comp
      (measurable_from_top (f := dyadicGrid n))).comp (measurable_twoPointIdx₁ n)
  exact (Measurable.liminf h_term).ereal_toReal

private lemma measurable_twoPointCoord₂ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] :
    Measurable (twoPointCoord₂ (Θ := Θ)) := by
  have h_term : ∀ n : ℕ, Measurable fun ν : ProbabilityMeasure Θ ↦
      (dyadicGrid n (twoPointIdx₂ n ν) : EReal) := fun n ↦
    (EReal.measurableEmbedding_coe.measurable.comp
      (measurable_from_top (f := dyadicGrid n))).comp (measurable_twoPointIdx₂ n)
  exact (Measurable.liminf h_term).ereal_toReal

private def twoPointSelector₁ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) (ν : ProbabilityMeasure Θ) : Θ :=
  stdEmbInv hΘ (twoPointCoord₁ ν)

private def twoPointSelector₂ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) (ν : ProbabilityMeasure Θ) : Θ :=
  stdEmbInv hΘ (twoPointCoord₂ ν)

private lemma measurable_twoPointSelector₁ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) :
    Measurable (twoPointSelector₁ hΘ) :=
  (measurable_stdEmbInv hΘ).comp measurable_twoPointCoord₁

private lemma measurable_twoPointSelector₂ {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) :
    Measurable (twoPointSelector₂ hΘ) :=
  (measurable_stdEmbInv hΘ).comp measurable_twoPointCoord₂

private lemma tendsto_liminf_ereal_toReal {u : ℕ → ℝ} {x : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) :
    (Filter.liminf (fun n ↦ (u n : EReal)) atTop).toReal = x := by
  have h_er : Tendsto (fun n ↦ (u n : EReal)) atTop (𝓝 (x : EReal)) :=
    (continuous_coe_real_ereal.tendsto x).comp hu
  rw [h_er.liminf_eq, EReal.toReal_coe]

private lemma twoPointCoord_of_twoWay {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {ν : ProbabilityMeasure Θ} {a b : Θ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hab : stdEmb a < stdEmb b)
    (hν : (ν : Measure Θ) =
      ENNReal.ofReal t • Measure.dirac a + ENNReal.ofReal (1 - t) • Measure.dirac b) :
    twoPointCoord₁ ν = stdEmb a ∧ twoPointCoord₂ ν = stdEmb b := by
  have h_cdf : ∀ r : ℝ, ((ν : Measure Θ) (stdEmb (Θ := Θ) ⁻¹' Set.Iic r)).toReal =
      (if stdEmb a ≤ r then t else 0) + (if stdEmb b ≤ r then 1 - t else 0) := fun r ↦ by
    have hm : MeasurableSet (stdEmb (Θ := Θ) ⁻¹' Set.Iic r) :=
      measurable_stdEmb measurableSet_Iic
    have h_ind_ne : ∀ x : Θ,
        (stdEmb (Θ := Θ) ⁻¹' Set.Iic r).indicator (1 : Θ → ℝ≥0∞) x ≠ ⊤ := fun x ↦ by
      by_cases hx : x ∈ stdEmb ⁻¹' Set.Iic r <;> simp [hx]
    rw [hν, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hm,
      Measure.dirac_apply' _ hm, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h_ind_ne a))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h_ind_ne b))]
    by_cases ha : stdEmb a ≤ r <;> by_cases hb : stdEmb b ≤ r <;>
      simp [ha, hb, ENNReal.toReal_ofReal ht0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le)]
  have hev : ∀ᶠ n : ℕ in atTop,
      stdEmb a ≤ dyadicGrid n (twoPointIdx₁ n ν) ∧
      dyadicGrid n (twoPointIdx₁ n ν) ≤ stdEmb a + (2 : ℝ)⁻¹ ^ n ∧
      stdEmb b ≤ dyadicGrid n (twoPointIdx₂ n ν) ∧
      dyadicGrid n (twoPointIdx₂ n ν) ≤ stdEmb b + (2 : ℝ)⁻¹ ^ n := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|stdEmb a| + |stdEmb b| + 2)
      (by norm_num : (1 : ℝ) < 2)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hpow : |stdEmb a| + |stdEmb b| + 2 < (2 : ℝ) ^ n :=
      lt_of_lt_of_le hN (pow_le_pow_right₀ (by norm_num) hn)
    let ma := Nat.ceil ((stdEmb a + (2 : ℝ) ^ n) * (2 : ℝ) ^ n)
    let mb := Nat.ceil ((stdEmb b + (2 : ℝ) ^ n) * (2 : ℝ) ^ n)
    have hma := dyadicGrid_ceil_bounds (n := n) (x := stdEmb a)
      (by linarith [abs_nonneg (stdEmb b)])
    have hmb := dyadicGrid_ceil_bounds (n := n) (x := stdEmb b)
      (by linarith [abs_nonneg (stdEmb a)])
    have h_idx1 : twoPointIdx₁ n ν = ma := by
      have hex1 : ∃ m, 0 <
          ((ν : Measure Θ) (stdEmb (Θ := Θ) ⁻¹' Set.Iic (dyadicGrid n m))).toReal := by
        refine ⟨ma, ?_⟩
        rw [h_cdf]
        split_ifs <;> linarith [hma.1]
      dsimp only [twoPointIdx₁]
      split_ifs
      refine le_antisymm (Nat.find_min' hex1 ?_) (le_of_not_gt fun hlt ↦ ?_)
      · rw [h_cdf]
        split_ifs <;> linarith [hma.1]
      · have hspec := Nat.find_spec hex1
        have hlt_a : dyadicGrid n (Nat.find hex1) < stdEmb a := by
          rw [dyadicGrid_lt_iff]
          exact (Nat.lt_ceil.mp hlt)
        rw [h_cdf] at hspec
        split_ifs at hspec <;> linarith
    have h_idx2 : twoPointIdx₂ n ν = mb := by
      have hex2 : ∃ m, 1 ≤
          ((ν : Measure Θ) (stdEmb (Θ := Θ) ⁻¹' Set.Iic (dyadicGrid n m))).toReal := by
        refine ⟨mb, ?_⟩
        rw [h_cdf]
        split_ifs <;> linarith [hmb.1]
      dsimp only [twoPointIdx₂]
      split_ifs
      refine le_antisymm (Nat.find_min' hex2 ?_) (le_of_not_gt fun hlt ↦ ?_)
      · rw [h_cdf]
        split_ifs <;> linarith [hmb.1]
      · have hspec := Nat.find_spec hex2
        have hlt_b : dyadicGrid n (Nat.find hex2) < stdEmb b := by
          rw [dyadicGrid_lt_iff]
          exact (Nat.lt_ceil.mp hlt)
        rw [h_cdf] at hspec
        split_ifs at hspec <;> linarith
    rw [h_idx1, h_idx2]
    exact ⟨hma.1, hma.2, hmb.1, hmb.2⟩
  have h_t0 : Tendsto (fun n : ℕ ↦ stdEmb a + (2 : ℝ)⁻¹ ^ n) atTop (𝓝 (stdEmb a)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  have h_t1 : Tendsto (fun n : ℕ ↦ stdEmb b + (2 : ℝ)⁻¹ ^ n) atTop (𝓝 (stdEmb b)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  refine ⟨tendsto_liminf_ereal_toReal (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h_t0 (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2.1)),
    tendsto_liminf_ereal_toReal (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h_t1 (hev.mono fun _ h ↦ h.2.2.1) (hev.mono fun _ h ↦ h.2.2.2))⟩

private lemma twoPointCoord_of_dirac {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {ν : ProbabilityMeasure Θ} {θ₀ : Θ} (hν : (ν : Measure Θ) = Measure.dirac θ₀) :
    twoPointCoord₁ ν = stdEmb θ₀ ∧ twoPointCoord₂ ν = stdEmb θ₀ := by
  have h_cdf : ∀ r : ℝ, ((ν : Measure Θ) (stdEmb (Θ := Θ) ⁻¹' Set.Iic r)).toReal =
      if stdEmb θ₀ ≤ r then 1 else 0 := fun r ↦ by
    have hm : MeasurableSet (stdEmb (Θ := Θ) ⁻¹' Set.Iic r) :=
      measurable_stdEmb measurableSet_Iic
    rw [hν, Measure.dirac_apply' _ hm]
    by_cases h0 : stdEmb θ₀ ≤ r <;> simp [h0]
  have hev : ∀ᶠ n : ℕ in atTop,
      stdEmb θ₀ ≤ dyadicGrid n (twoPointIdx₁ n ν) ∧
      dyadicGrid n (twoPointIdx₁ n ν) ≤ stdEmb θ₀ + (2 : ℝ)⁻¹ ^ n ∧
      stdEmb θ₀ ≤ dyadicGrid n (twoPointIdx₂ n ν) ∧
      dyadicGrid n (twoPointIdx₂ n ν) ≤ stdEmb θ₀ + (2 : ℝ)⁻¹ ^ n := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|stdEmb θ₀| + 2) (by norm_num : (1 : ℝ) < 2)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hpow : |stdEmb θ₀| + 2 < (2 : ℝ) ^ n :=
      lt_of_lt_of_le hN (pow_le_pow_right₀ (by norm_num) hn)
    let m₀ := Nat.ceil ((stdEmb θ₀ + (2 : ℝ) ^ n) * (2 : ℝ) ^ n)
    have hm₀ := dyadicGrid_ceil_bounds (n := n) (x := stdEmb θ₀) (by linarith)
    have h_idx1 : twoPointIdx₁ n ν = m₀ := by
      have hex1 : ∃ m, 0 <
          ((ν : Measure Θ) (stdEmb (Θ := Θ) ⁻¹' Set.Iic (dyadicGrid n m))).toReal := by
        refine ⟨m₀, ?_⟩
        rw [h_cdf]
        split_ifs <;> linarith [hm₀.1]
      dsimp only [twoPointIdx₁]
      split_ifs
      refine le_antisymm (Nat.find_min' hex1 (by rw [h_cdf]; split_ifs <;> linarith [hm₀.1]))
        (le_of_not_gt fun hlt ↦ ?_)
      have hspec := Nat.find_spec hex1
      have hlt₀ : dyadicGrid n (Nat.find hex1) < stdEmb θ₀ :=
        dyadicGrid_lt_iff.mpr (Nat.lt_ceil.mp hlt)
      rw [h_cdf] at hspec
      split_ifs at hspec <;> linarith
    have h_idx2 : twoPointIdx₂ n ν = m₀ := by
      have hex2 : ∃ m, 1 ≤
          ((ν : Measure Θ) (stdEmb (Θ := Θ) ⁻¹' Set.Iic (dyadicGrid n m))).toReal := by
        refine ⟨m₀, ?_⟩
        rw [h_cdf]
        split_ifs <;> linarith [hm₀.1]
      dsimp only [twoPointIdx₂]
      split_ifs
      refine le_antisymm (Nat.find_min' hex2 (by rw [h_cdf]; split_ifs <;> linarith [hm₀.1]))
        (le_of_not_gt fun hlt ↦ ?_)
      have hspec := Nat.find_spec hex2
      have hlt₀ : dyadicGrid n (Nat.find hex2) < stdEmb θ₀ :=
        dyadicGrid_lt_iff.mpr (Nat.lt_ceil.mp hlt)
      rw [h_cdf] at hspec
      split_ifs at hspec <;> linarith
    rw [h_idx1, h_idx2]
    exact ⟨hm₀.1, hm₀.2, hm₀.1, hm₀.2⟩
  have h_t0 : Tendsto (fun n : ℕ ↦ stdEmb θ₀ + (2 : ℝ)⁻¹ ^ n) atTop (𝓝 (stdEmb θ₀)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  have h_lim1 := tendsto_liminf_ereal_toReal (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h_t0 (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2.1))
  have h_lim2 := tendsto_liminf_ereal_toReal (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h_t0 (hev.mono fun _ h ↦ h.2.2.1) (hev.mono fun _ h ↦ h.2.2.2))
  exact ⟨h_lim1, h_lim2⟩

private lemma twoPointSelector_spec {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) {f : Θ → ℝ} {ν : ProbabilityMeasure Θ}
    (htwo : IsTwoPointStatisticBelief f ν) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1,
      (ν : Measure Θ) = ENNReal.ofReal t • Measure.dirac (twoPointSelector₁ hΘ ν) +
        ENNReal.ofReal (1 - t) • Measure.dirac (twoPointSelector₂ hΘ ν)) ∧
    ((∀ θ₀ : Θ, (ν : Measure Θ) ≠ Measure.dirac θ₀) →
      twoPointSelector₁ hΘ ν ≠ twoPointSelector₂ hΘ ν) := by
  rcases htwo with ⟨θ₀, hdir⟩ | ⟨a, b, _, t, ht_pos, ht_lt1, hcomb⟩
  · obtain ⟨hc1, hc2⟩ := twoPointCoord_of_dirac hdir
    have hs1 : twoPointSelector₁ hΘ ν = θ₀ := by
      dsimp only [twoPointSelector₁]; rw [hc1, stdEmbInv_stdEmb]
    have hs2 : twoPointSelector₂ hΘ ν = θ₀ := by
      dsimp only [twoPointSelector₂]; rw [hc2, stdEmbInv_stdEmb]
    refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, fun hnot ↦ absurd hdir (hnot θ₀)⟩
    rw [hs1, hs2, hdir]
    simp
  · have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_lt1.le⟩
    by_cases hab_eq : a = b
    · have hdir : (ν : Measure Θ) = Measure.dirac a := by
        rw [hcomb, hab_eq, ← add_smul, ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2),
          add_sub_cancel, ENNReal.ofReal_one, one_smul]
      obtain ⟨hc1, hc2⟩ := twoPointCoord_of_dirac hdir
      have hs1 : twoPointSelector₁ hΘ ν = a := by
        dsimp only [twoPointSelector₁]; rw [hc1, stdEmbInv_stdEmb]
      have hs2 : twoPointSelector₂ hΘ ν = a := by
        dsimp only [twoPointSelector₂]; rw [hc2, stdEmbInv_stdEmb]
      refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, fun hnot ↦ absurd hdir (hnot a)⟩
      rw [hs1, hs2, hdir]; simp
    · have hemb_ne : stdEmb a ≠ stdEmb b := fun h ↦ hab_eq (injective_stdEmb h)
      rcases lt_or_gt_of_ne hemb_ne with hlt | hgt
      · obtain ⟨hc1, hc2⟩ := twoPointCoord_of_twoWay ht_pos ht_lt1 hlt hcomb
        have hs1 : twoPointSelector₁ hΘ ν = a := by
          dsimp only [twoPointSelector₁]; rw [hc1, stdEmbInv_stdEmb]
        have hs2 : twoPointSelector₂ hΘ ν = b := by
          dsimp only [twoPointSelector₂]; rw [hc2, stdEmbInv_stdEmb]
        rw [hs1, hs2]
        exact ⟨⟨t, ht, hcomb⟩, fun _ ↦ hab_eq⟩
      · have hcomb' : (ν : Measure Θ) =
            ENNReal.ofReal (1 - t) • Measure.dirac b +
              ENNReal.ofReal (1 - (1 - t)) • Measure.dirac a := by
          rw [sub_sub_cancel, add_comm, hcomb]
        obtain ⟨hc1, hc2⟩ := twoPointCoord_of_twoWay (sub_pos.mpr ht_lt1)
          (by linarith) hgt hcomb'
        have hs1 : twoPointSelector₁ hΘ ν = b := by
          dsimp only [twoPointSelector₁]; rw [hc1, stdEmbInv_stdEmb]
        have hs2 : twoPointSelector₂ hΘ ν = a := by
          dsimp only [twoPointSelector₂]; rw [hc2, stdEmbInv_stdEmb]
        rw [hs1, hs2]
        exact ⟨⟨1 - t, ⟨sub_nonneg.mpr ht.2, by linarith⟩, hcomb'⟩, fun _ ↦ Ne.symm hab_eq⟩

/-! ### Ordered two-point selectors and frontier nullity of equal-value pairs -/

/-- Borel-measurable selector returning the support point of `ν` with the smaller `f`-value
whenever `IsTwoPointStatisticBelief f ν`. -/
def orderedLowTheta {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) (f : Θ → ℝ) (ν : ProbabilityMeasure Θ) : Θ :=
  if f (twoPointSelector₁ hΘ ν) ≤ f (twoPointSelector₂ hΘ ν) then
    twoPointSelector₁ hΘ ν
  else twoPointSelector₂ hΘ ν

/-- Borel-measurable selector returning the support point of `ν` with the larger `f`-value
whenever `IsTwoPointStatisticBelief f ν`. -/
def orderedHighTheta {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) (f : Θ → ℝ) (ν : ProbabilityMeasure Θ) : Θ :=
  if f (twoPointSelector₁ hΘ ν) ≤ f (twoPointSelector₂ hΘ ν) then
    twoPointSelector₂ hΘ ν
  else twoPointSelector₁ hΘ ν

/-- Measurability of `orderedLowTheta hΘ f` for measurable `f : Θ → ℝ`. -/
lemma measurable_orderedLowTheta {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) {f : Θ → ℝ} (hf : Measurable f) :
    Measurable (orderedLowTheta hΘ f) :=
  Measurable.ite
    (measurableSet_le (hf.comp (measurable_twoPointSelector₁ hΘ))
      (hf.comp (measurable_twoPointSelector₂ hΘ)))
    (measurable_twoPointSelector₁ hΘ) (measurable_twoPointSelector₂ hΘ)

/-- Measurability of `orderedHighTheta hΘ f` for measurable `f : Θ → ℝ`. -/
lemma measurable_orderedHighTheta {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) {f : Θ → ℝ} (hf : Measurable f) :
    Measurable (orderedHighTheta hΘ f) :=
  Measurable.ite
    (measurableSet_le (hf.comp (measurable_twoPointSelector₁ hΘ))
      (hf.comp (measurable_twoPointSelector₂ hΘ)))
    (measurable_twoPointSelector₂ hΘ) (measurable_twoPointSelector₁ hΘ)

/-- For every two-point belief `ν`, `orderedLowTheta` and `orderedHighTheta` represent `ν`
as a convex combination of two Dirac masses with `f (orderedLowTheta) ≤ f (orderedHighTheta)`,
and strictly bracket `posteriorMean f ν` whenever `ν` is non-Dirac with distinct `f`-values. -/
lemma orderedTwoPoint_spec {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {ν : ProbabilityMeasure Θ} (htwo : IsTwoPointStatisticBelief f ν) :
    f (orderedLowTheta hΘ f ν) ≤ f (orderedHighTheta hΘ f ν) ∧
    (∃ w ∈ Set.Icc (0 : ℝ) 1,
      (ν : Measure Θ) = ENNReal.ofReal w • Measure.dirac (orderedLowTheta hΘ f ν) +
        ENNReal.ofReal (1 - w) • Measure.dirac (orderedHighTheta hΘ f ν)) ∧
    ((∀ θ₀ : Θ, (ν : Measure Θ) ≠ Measure.dirac θ₀) →
      f (orderedLowTheta hΘ f ν) ≠ f (orderedHighTheta hΘ f ν) →
      f (orderedLowTheta hΘ f ν) < posteriorMean f ν ∧
        posteriorMean f ν < f (orderedHighTheta hΘ f ν)) := by
  obtain ⟨⟨t, ht, hcomb⟩, _⟩ := twoPointSelector_spec hΘ htwo
  obtain ⟨C, hC⟩ := hbdd
  have hle : f (orderedLowTheta hΘ f ν) ≤ f (orderedHighTheta hΘ f ν) := by
    dsimp only [orderedLowTheta, orderedHighTheta]
    split_ifs with h12
    · exact h12
    · exact le_of_not_ge h12
  have hex_w : ∃ w ∈ Set.Icc (0 : ℝ) 1,
      (ν : Measure Θ) = ENNReal.ofReal w • Measure.dirac (orderedLowTheta hΘ f ν) +
        ENNReal.ofReal (1 - w) • Measure.dirac (orderedHighTheta hΘ f ν) := by
    dsimp only [orderedLowTheta, orderedHighTheta]
    split_ifs with h12
    · exact ⟨t, ht, hcomb⟩
    · refine ⟨1 - t, ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩, ?_⟩
      rw [sub_sub_cancel, add_comm, hcomb]
  refine ⟨hle, hex_w, fun hnot_dir hne_f ↦ ?_⟩
  obtain ⟨w, hw, hrepr⟩ := hex_w
  have hlt_ab : f (orderedLowTheta hΘ f ν) < f (orderedHighTheta hΘ f ν) :=
    lt_of_le_of_ne hle hne_f
  have hw0 : 0 < w := by
    refine lt_of_le_of_ne hw.1 fun hw0_eq ↦ hnot_dir (orderedHighTheta hΘ f ν) ?_
    rw [hrepr, ← hw0_eq]; simp
  have hw1 : w < 1 := by
    refine lt_of_le_of_ne hw.2 fun hw1_eq ↦ hnot_dir (orderedLowTheta hΘ f ν) ?_
    rw [hrepr, hw1_eq]; simp
  have hmean : posteriorMean f ν =
      w * f (orderedLowTheta hΘ f ν) + (1 - w) * f (orderedHighTheta hΘ f ν) := by
    change ∫ θ, f θ ∂(ν : Measure Θ) = _
    have h_int_d : ∀ θ : Θ, Integrable f (Measure.dirac θ) := fun θ ↦
      Integrable.of_bound hf.aestronglyMeasurable C
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    rw [hrepr, integral_add_measure ((h_int_d _).smul_measure ENNReal.ofReal_ne_top)
        ((h_int_d _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' f _ hf.stronglyMeasurable, integral_dirac' f _ hf.stronglyMeasurable,
      ENNReal.toReal_ofReal hw.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2),
      smul_eq_mul, smul_eq_mul]
  rw [hmean]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Any belief distribution `γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)` assigns
zero measure to non-Dirac beliefs whose two support points have the same `f`-value. -/
lemma null_equal_values_of_frontier {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (hΘ : Nonempty Θ) {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {κ_bar : ProbabilityMeasure ℝ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hγ_front : γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)) :
    (γ : Measure (ProbabilityMeasure Θ))
      {ν | (∀ θ₀ : Θ, (ν : Measure Θ) ≠ Measure.dirac θ₀) ∧
        f (orderedLowTheta hΘ f ν) = f (orderedHighTheta hΘ f ν)} = 0 := by
  classical
  have hae_two := ae_isTwoPointStatisticBelief_of_mem_frontier_posteriorMeanPermissibleSet
    hf hbdd hγ_front
  let A_q : ℚ → Set Θ := fun q ↦ stdEmb ⁻¹' Set.Iic (q : ℝ)
  let B_q : ℚ → Set Θ := fun q ↦ stdEmb ⁻¹' Set.Ioi (q : ℝ)
  have hAq : ∀ q : ℚ, MeasurableSet (A_q q) :=
    fun q ↦ measurable_stdEmb measurableSet_Iic
  have hBq : ∀ q : ℚ, MeasurableSet (B_q q) :=
    fun q ↦ measurable_stdEmb measurableSet_Ioi
  let condA : ℚ → ProbabilityMeasure Θ → ProbabilityMeasure Θ := fun q ν ↦
    if hpos : 0 < (ν : Measure Θ) (A_q q) then
      Subtype.mk (((ν : Measure Θ) (A_q q))⁻¹ • (ν : Measure Θ).restrict (A_q q))
        ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)]⟩
    else ν
  let condB : ℚ → ProbabilityMeasure Θ → ProbabilityMeasure Θ := fun q ν ↦
    if hpos : 0 < (ν : Measure Θ) (B_q q) then
      Subtype.mk (((ν : Measure Θ) (B_q q))⁻¹ • (ν : Measure Θ).restrict (B_q q))
        ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)]⟩
    else ν
  have hcondA_coe : ∀ (q : ℚ) (ν : ProbabilityMeasure Θ), 0 < (ν : Measure Θ) (A_q q) →
      (condA q ν : Measure Θ) = ((ν : Measure Θ) (A_q q))⁻¹ • (ν : Measure Θ).restrict (A_q q) := by
    intro q ν hpos
    simp [condA, hpos]
  have hcondB_coe : ∀ (q : ℚ) (ν : ProbabilityMeasure Θ), 0 < (ν : Measure Θ) (B_q q) →
      (condB q ν : Measure Θ) = ((ν : Measure Θ) (B_q q))⁻¹ • (ν : Measure Θ).restrict (B_q q) := by
    intro q ν hpos
    simp [condB, hpos]
  have h_meas_condA : ∀ q : ℚ, Measurable (condA q) := fun q ↦ by
    refine Measurable.subtype_mk
      (Measure.measurable_of_measurable_coe (fun ν ↦ (condA q ν : Measure Θ)) fun E hE ↦ ?_)
    have h_loc : MeasurableSet {ν : ProbabilityMeasure Θ | 0 < (ν : Measure Θ) (A_q q)} :=
      (measurableSet_Ioi (a := (0 : ℝ≥0∞))).preimage (measurable_proba_apply' (hAq q))
    have h_eq : (fun ν : ProbabilityMeasure Θ ↦ (condA q ν : Measure Θ) E) =
        fun ν : ProbabilityMeasure Θ ↦ if 0 < (ν : Measure Θ) (A_q q) then
          ((ν : Measure Θ) (A_q q))⁻¹ * (ν : Measure Θ) (E ∩ A_q q)
        else (ν : Measure Θ) E := by
      ext ν
      by_cases hpos : 0 < (ν : Measure Θ) (A_q q)
      · simp [condA, hpos, smul_apply, Measure.restrict_apply hE, smul_eq_mul]
      · simp [condA, hpos]
    rw [h_eq]
    exact Measurable.ite h_loc
      ((measurable_proba_apply' (hAq q)).inv.mul (measurable_proba_apply' (hE.inter (hAq q))))
      (measurable_proba_apply' hE)
  have h_meas_condB : ∀ q : ℚ, Measurable (condB q) := fun q ↦ by
    refine Measurable.subtype_mk
      (Measure.measurable_of_measurable_coe (fun ν ↦ (condB q ν : Measure Θ)) fun E hE ↦ ?_)
    have h_loc : MeasurableSet {ν : ProbabilityMeasure Θ | 0 < (ν : Measure Θ) (B_q q)} :=
      (measurableSet_Ioi (a := (0 : ℝ≥0∞))).preimage (measurable_proba_apply' (hBq q))
    have h_eq : (fun ν : ProbabilityMeasure Θ ↦ (condB q ν : Measure Θ) E) =
        fun ν : ProbabilityMeasure Θ ↦ if 0 < (ν : Measure Θ) (B_q q) then
          ((ν : Measure Θ) (B_q q))⁻¹ * (ν : Measure Θ) (E ∩ B_q q)
        else (ν : Measure Θ) E := by
      ext ν
      by_cases hpos : 0 < (ν : Measure Θ) (B_q q)
      · simp [condB, hpos, smul_apply, Measure.restrict_apply hE, smul_eq_mul]
      · simp [condB, hpos]
    rw [h_eq]
    exact Measurable.ite h_loc
      ((measurable_proba_apply' (hBq q)).inv.mul (measurable_proba_apply' (hE.inter (hBq q))))
      (measurable_proba_apply' hE)
  let G_q : ℚ → Set (ProbabilityMeasure Θ) := fun q ↦
    {ν | 0 < (ν : Measure Θ) (A_q q) ∧ 0 < (ν : Measure Θ) (B_q q) ∧
      posteriorMean f (condA q ν) = posteriorMean f (condB q ν)}
  have hGq_null : ∀ q : ℚ, (γ : Measure (ProbabilityMeasure Θ)) (G_q q) = 0 := fun q ↦ by
    by_contra hpos_G
    have hpos_G' : 0 < (γ : Measure (ProbabilityMeasure Θ)) (G_q q) :=
      bot_lt_iff_ne_bot.mpr hpos_G
    have hGq_meas : MeasurableSet (G_q q) := by
      simp only [G_q, Set.ofPred_and]
      exact ((measurableSet_Ioi (a := (0 : ℝ≥0∞))).preimage (measurable_proba_apply' (hAq q))).inter
        (((measurableSet_Ioi (a := (0 : ℝ≥0∞))).preimage (measurable_proba_apply' (hBq q))).inter
          (measurableSet_eq_fun' ((measurable_posteriorMean f hf hbdd).comp (h_meas_condA q))
            ((measurable_posteriorMean f hf hbdd).comp (h_meas_condB q))))
    let K_fun : ProbabilityMeasure Θ → Measure (ProbabilityMeasure Θ) := fun ν ↦
      if ν ∈ G_q q then
        ((ν : Measure Θ) (A_q q)) • Measure.dirac (condA q ν) +
          ((ν : Measure Θ) (B_q q)) • Measure.dirac (condB q ν)
      else Measure.dirac ν
    have hK_prob : ∀ ν, IsProbabilityMeasure (K_fun ν) := fun ν ↦ by
      dsimp only [K_fun]
      split_ifs with hν
      · refine ⟨?_⟩
        have hcomp_eq : B_q q = (A_q q)ᶜ := by ext θ; simp [A_q, B_q]
        rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one, hcomp_eq,
          measure_add_measure_compl (hAq q), measure_univ]
      · infer_instance
    have hK_branch_meas : Measurable fun ν : ProbabilityMeasure Θ ↦
        ((ν : Measure Θ) (A_q q)) • Measure.dirac (condA q ν) +
          ((ν : Measure Θ) (B_q q)) • Measure.dirac (condB q ν) := by
      refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
      have heq : (fun ν : ProbabilityMeasure Θ ↦
          (((ν : Measure Θ) (A_q q)) • Measure.dirac (condA q ν) +
            ((ν : Measure Θ) (B_q q)) • Measure.dirac (condB q ν)) E) =
          fun ν : ProbabilityMeasure Θ ↦ (ν : Measure Θ) (A_q q) * Measure.dirac (condA q ν) E +
            (ν : Measure Θ) (B_q q) * Measure.dirac (condB q ν) E := by
        ext ν; simp [add_apply, smul_apply, smul_eq_mul]
      rw [heq]
      exact ((measurable_proba_apply' (hAq q)).mul
          ((Measure.measurable_coe hE).comp (Measure.measurable_dirac.comp (h_meas_condA q)))).add
        ((measurable_proba_apply' (hBq q)).mul
          ((Measure.measurable_coe hE).comp (Measure.measurable_dirac.comp (h_meas_condB q))))
    let K : Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ) :=
      { toFun := K_fun
        measurable' := Measurable.ite hGq_meas hK_branch_meas Measure.measurable_dirac }
    have : IsMarkovKernel K := ⟨hK_prob⟩
    let γ' : ProbabilityMeasure (ProbabilityMeasure Θ) :=
      (K ∘ₘ (γ : Measure (ProbabilityMeasure Θ))).toProbabilityMeasure
    have hγ'_coe : (γ' : Measure (ProbabilityMeasure Θ)) =
        K ∘ₘ (γ : Measure (ProbabilityMeasure Θ)) :=
      Measure.coe_toProbabilityMeasure _
    have hK_bary : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
        TauCeti.Probability.samplingKernel Θ ∘ₘ K ν = (ν : Measure Θ) := by
      refine ae_of_all _ fun ν ↦ ?_
      dsimp only [K, Kernel.coe_mk, K_fun]
      split_ifs with hν
      · obtain ⟨hposA, hposB, _⟩ := hν
        ext E hE
        rw [Measure.bind_apply hE (TauCeti.Probability.samplingKernel Θ).aemeasurable,
          lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac' _ ((TauCeti.Probability.samplingKernel Θ).measurable_coe hE),
          lintegral_dirac' _ ((TauCeti.Probability.samplingKernel Θ).measurable_coe hE),
          TauCeti.Probability.samplingKernel_apply, TauCeti.Probability.samplingKernel_apply,
          hcondA_coe q ν hposA, hcondB_coe q ν hposB, smul_apply, smul_apply,
          Measure.restrict_apply hE, Measure.restrict_apply hE]
        simp only [smul_eq_mul]
        rw [← mul_assoc, ENNReal.mul_inv_cancel hposA.ne' (measure_ne_top _ _), one_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel hposB.ne' (measure_ne_top _ _), one_mul]
        have hcomp_eq : B_q q = (A_q q)ᶜ := by ext θ; simp [A_q, B_q]
        rw [hcomp_eq, ← Set.sdiff_eq, measure_inter_add_sdiff E (hAq q)]
      · rw [Measure.dirac_bind (TauCeti.Probability.samplingKernel Θ).measurable,
          TauCeti.Probability.samplingKernel_apply]
    have hK_mean : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
        ∀ᵐ ν' ∂(K ν), posteriorMean f ν' = posteriorMean f ν := by
      refine ae_of_all _ fun ν ↦ ?_
      have h_ne_meas : MeasurableSet {a : ProbabilityMeasure Θ |
          ¬posteriorMean f a = posteriorMean f ν} :=
        (measurableSet_eq_fun' (measurable_posteriorMean f hf hbdd) measurable_const).compl
      dsimp only [K, Kernel.coe_mk, K_fun]
      split_ifs with hν
      · obtain ⟨hposA, hposB, hmAB⟩ := hν
        obtain ⟨C, hC⟩ := hbdd
        have h_int_f : ∀ μ : ProbabilityMeasure Θ, Integrable f (μ : Measure Θ) := fun μ ↦
          Integrable.of_bound hf.aestronglyMeasurable C
            (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)
        have h_part : ((ν : Measure Θ) (A_q q)).toReal * posteriorMean f (condA q ν) +
            ((ν : Measure Θ) (B_q q)).toReal * posteriorMean f (condB q ν) =
            posteriorMean f ν := by
          have h_decomp : (ν : Measure Θ) =
              ((ν : Measure Θ) (A_q q)) • (condA q ν : Measure Θ) +
                ((ν : Measure Θ) (B_q q)) • (condB q ν : Measure Θ) := by
            ext E hE
            rw [add_apply, smul_apply, smul_apply, hcondA_coe q ν hposA, hcondB_coe q ν hposB,
              smul_apply, smul_apply, Measure.restrict_apply hE, Measure.restrict_apply hE]
            simp only [smul_eq_mul]
            rw [← mul_assoc, ENNReal.mul_inv_cancel hposA.ne' (measure_ne_top _ _), one_mul,
              ← mul_assoc, ENNReal.mul_inv_cancel hposB.ne' (measure_ne_top _ _), one_mul]
            have hcomp_eq : B_q q = (A_q q)ᶜ := by ext θ; simp [A_q, B_q]
            rw [hcomp_eq, ← Set.sdiff_eq, measure_inter_add_sdiff E (hAq q)]
          change ((ν : Measure Θ) (A_q q)).toReal * ∫ θ, f θ ∂(condA q ν : Measure Θ) +
              ((ν : Measure Θ) (B_q q)).toReal * ∫ θ, f θ ∂(condB q ν : Measure Θ) =
              ∫ θ, f θ ∂(ν : Measure Θ)
          conv_rhs => rw [h_decomp]
          rw [integral_add_measure ((h_int_f _).smul_measure (measure_ne_top _ _))
              ((h_int_f _).smul_measure (measure_ne_top _ _)),
            integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
        have h_sum1 : ((ν : Measure Θ) (A_q q)).toReal + ((ν : Measure Θ) (B_q q)).toReal = 1 := by
          have hcomp_eq : B_q q = (A_q q)ᶜ := by ext θ; simp [A_q, B_q]
          rw [hcomp_eq, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            measure_add_measure_compl (hAq q), measure_univ, ENNReal.toReal_one]
        have hmA_eq : posteriorMean f (condA q ν) = posteriorMean f ν := by
          rw [← h_part, ← hmAB]
          calc posteriorMean f (condA q ν)
              = posteriorMean f (condA q ν) * 1 := (mul_one _).symm
            _ = posteriorMean f (condA q ν) *
                  (((ν : Measure Θ) (A_q q)).toReal + ((ν : Measure Θ) (B_q q)).toReal) := by
                rw [h_sum1]
            _ = ((ν : Measure Θ) (A_q q)).toReal * posteriorMean f (condA q ν) +
                  ((ν : Measure Θ) (B_q q)).toReal * posteriorMean f (condA q ν) := by ring
        have hmB_eq : posteriorMean f (condB q ν) = posteriorMean f ν := by
          rw [← hmAB, hmA_eq]
        rw [ae_iff, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ h_ne_meas, Measure.dirac_apply' _ h_ne_meas]
        simp [hmA_eq, hmB_eq]
      · rw [ae_iff, Measure.dirac_apply' _ h_ne_meas]; simp
    have hγ'_ne : γ' ≠ γ := by
      intro h_eq
      let g : ProbabilityMeasure Θ → ℝ := fun ν ↦ ((ν : Measure Θ) (A_q q)).toReal
      let φ : ProbabilityMeasure Θ → ℝ := fun ν ↦ g ν - g ν ^ 2
      have hg_meas : Measurable g := (measurable_proba_apply' (hAq q)).ennreal_toReal
      have hφ_meas : Measurable φ := hg_meas.sub (hg_meas.pow_const 2)
      have hφ_bdd : ∀ ν, |φ ν| ≤ 2 := fun ν ↦ by
        have hg0 : 0 ≤ g ν := ENNReal.toReal_nonneg
        have hg1 : g ν ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
        dsimp only [φ]
        rw [abs_le]
        constructor <;> nlinarith
      have hφ_int_any : ∀ μ : Measure (ProbabilityMeasure Θ), [IsProbabilityMeasure μ] →
          Integrable φ μ := fun μ _ ↦
        Integrable.of_bound hφ_meas.aestronglyMeasurable 2
          (ae_of_all _ fun ν ↦ by simpa [Real.norm_eq_abs] using hφ_bdd ν)
      have hφ_int : Integrable φ (γ : Measure (ProbabilityMeasure Θ)) := hφ_int_any _
      have hφ_int' : Integrable φ (γ' : Measure (ProbabilityMeasure Θ)) := hφ_int_any _
      have h_int_eq : ∫ ν', φ ν' ∂(γ' : Measure (ProbabilityMeasure Θ)) =
          ∫ ν, φ ν ∂(γ : Measure (ProbabilityMeasure Θ)) := by rw [h_eq]
      rw [hγ'_coe, Measure.integral_bind K.aemeasurable
        (by rw [← hγ'_coe]; exact hφ_int')] at h_int_eq
      have h_ker_int : ∀ ν, ∫ ν', φ ν' ∂(K ν) =
          if ν ∈ G_q q then 0 else φ ν := fun ν ↦ by
        dsimp only [K, Kernel.coe_mk, K_fun]
        split_ifs with hν
        · obtain ⟨hposA, hposB, _⟩ := hν
          have h_id_φ : Integrable φ (Measure.dirac (condA q ν)) := hφ_int_any _
          have h_id_φ' : Integrable φ (Measure.dirac (condB q ν)) := hφ_int_any _
          rw [integral_add_measure (h_id_φ.smul_measure (measure_ne_top _ _))
              (h_id_φ'.smul_measure (measure_ne_top _ _)),
            integral_smul_measure, integral_smul_measure,
            integral_dirac' φ _ hφ_meas.stronglyMeasurable,
            integral_dirac' φ _ hφ_meas.stronglyMeasurable]
          have hgA : g (condA q ν) = 1 := by
            simp [g, hcondA_coe q ν hposA, smul_apply, Measure.restrict_apply (hAq q),
              ENNReal.inv_mul_cancel hposA.ne' (measure_ne_top _ _)]
          have hgB : g (condB q ν) = 0 := by
            have hdisj : A_q q ∩ B_q q = ∅ := by
              ext θ; simp [A_q, B_q]
            simp [g, hcondB_coe q ν hposB, smul_apply, Measure.restrict_apply (hAq q), hdisj]
          simp [φ, hgA, hgB]
        · rw [integral_dirac' φ _ hφ_meas.stronglyMeasurable]
      simp_rw [h_ker_int] at h_int_eq
      have h_ind_eq : (fun ν : ProbabilityMeasure Θ ↦ if ν ∈ G_q q then (0 : ℝ) else φ ν) =
          (G_q q)ᶜ.indicator φ := by
        ext ν; simp [Set.indicator_apply]
      rw [h_ind_eq, integral_indicator hGq_meas.compl,
        ← integral_add_compl hGq_meas hφ_int] at h_int_eq
      have h_set0 : ∫ ν in G_q q, φ ν ∂(γ : Measure (ProbabilityMeasure Θ)) = 0 := by
        set I1 := ∫ ν in G_q q, φ ν ∂(γ : Measure (ProbabilityMeasure Θ))
        set I2 := ∫ ν in (G_q q)ᶜ, φ ν ∂(γ : Measure (ProbabilityMeasure Θ))
        change I2 = I1 + I2 at h_int_eq
        linarith
      have h_nn : 0 ≤ᵐ[(γ : Measure (ProbabilityMeasure Θ)).restrict (G_q q)] φ := by
        refine ae_of_all _ fun ν ↦ ?_
        have hg0 : 0 ≤ g ν := ENNReal.toReal_nonneg
        have hg1 : g ν ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
        have hprod : 0 ≤ g ν * (1 - g ν) := mul_nonneg hg0 (sub_nonneg.mpr hg1)
        have hfac : φ ν = g ν * (1 - g ν) := by dsimp only [φ]; ring
        rw [Pi.zero_apply, hfac]
        exact hprod
      rw [integral_eq_zero_iff_of_nonneg_ae h_nn hφ_int.integrableOn] at h_set0
      have h_sub : G_q q ⊆ {ν | φ ν ≠ 0} := by
        intro ν hν hφ0
        obtain ⟨hposA, hposB, _⟩ := hν
        have hg0 : 0 < g ν := ENNReal.toReal_pos hposA.ne' (measure_ne_top _ _)
        have hcomp_eq : B_q q = (A_q q)ᶜ := by ext θ; simp [A_q, B_q]
        have h_sum1 : g ν + ((ν : Measure Θ) (B_q q)).toReal = 1 := by
          dsimp only [g]
          rw [hcomp_eq, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            measure_add_measure_compl (hAq q), measure_univ, ENNReal.toReal_one]
        have hgB : 0 < ((ν : Measure Θ) (B_q q)).toReal :=
          ENNReal.toReal_pos hposB.ne' (measure_ne_top _ _)
        have hg1 : g ν < 1 := by linarith
        dsimp only [φ] at hφ0; nlinarith
      have h_null_G : ((γ : Measure (ProbabilityMeasure Θ)).restrict (G_q q)) (G_q q) = 0 :=
        measure_mono_null h_sub (ae_iff.mp h_set0)
      rw [Measure.restrict_apply_self] at h_null_G
      exact hpos_G h_null_G
    exact not_mem_frontier_of_mean_preserving_dilation hf hbdd hγ'_ne hγ_front.1 K
      hγ'_coe hK_bary hK_mean hγ_front
  refine measure_mono_null (fun ν hν ↦ ?_)
    (measure_union_null (ae_iff.mp hae_two) (measure_iUnion_null hGq_null))
  by_cases htwo : IsTwoPointStatisticBelief f ν
  · right
    obtain ⟨_, hne_sel⟩ := twoPointSelector_spec hΘ htwo
    have h_ne_ord : orderedLowTheta hΘ f ν ≠ orderedHighTheta hΘ f ν := by
      dsimp only [orderedLowTheta, orderedHighTheta]
      split_ifs
      · exact hne_sel hν.1
      · exact (hne_sel hν.1).symm
    have h_emb_ne : stdEmb (orderedLowTheta hΘ f ν) ≠ stdEmb (orderedHighTheta hΘ f ν) :=
      fun h ↦ h_ne_ord (injective_stdEmb h)
    obtain ⟨_, ⟨w, hw, hrepr⟩, _⟩ := orderedTwoPoint_spec hΘ hf hbdd htwo
    have hw0 : 0 < w := lt_of_le_of_ne hw.1 fun hw0_eq ↦ hν.1 (orderedHighTheta hΘ f ν) (by
      rw [hrepr, ← hw0_eq]; simp)
    have hw1 : w < 1 := lt_of_le_of_ne hw.2 fun hw1_eq ↦ hν.1 (orderedLowTheta hΘ f ν) (by
      rw [hrepr, hw1_eq]; simp)
    rcases lt_or_gt_of_ne h_emb_ne with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      have hA_meas_eval : (ν : Measure Θ) (A_q q) = ENNReal.ofReal w := by
        rw [hrepr, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (hAq q),
          Measure.dirac_apply' _ (hAq q)]
        simp [A_q, hq1.le, not_le.mpr hq2]
      have hB_meas_eval : (ν : Measure Θ) (B_q q) = ENNReal.ofReal (1 - w) := by
        rw [hrepr, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (hBq q),
          Measure.dirac_apply' _ (hBq q)]
        simp [B_q, not_lt.mpr hq1.le, hq2]
      have hposA : 0 < (ν : Measure Θ) (A_q q) := by
        rw [hA_meas_eval]; exact ENNReal.ofReal_pos.mpr hw0
      have hposB : 0 < (ν : Measure Θ) (B_q q) := by
        rw [hB_meas_eval]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hw1)
      have hcondA_dir : (condA q ν : Measure Θ) = Measure.dirac (orderedLowTheta hΘ f ν) := by
        ext E hE
        rw [hcondA_coe q ν hposA, smul_apply, Measure.restrict_apply hE, smul_eq_mul,
          hA_meas_eval, hrepr, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ (hE.inter (hAq q)), Measure.dirac_apply' _ (hE.inter (hAq q))]
        have hnotB : orderedHighTheta hΘ f ν ∉ E ∩ A_q q := fun h ↦ not_le.mpr hq2 h.2
        rw [Set.indicator_of_notMem hnotB, smul_zero, add_zero, smul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw0).ne' ENNReal.ofReal_ne_top,
          one_mul, Measure.dirac_apply' _ hE]
        by_cases hE_mem : orderedLowTheta hΘ f ν ∈ E
        · simp [A_q, hE_mem, hq1.le]
        · simp [hE_mem]
      have hcondB_dir : (condB q ν : Measure Θ) = Measure.dirac (orderedHighTheta hΘ f ν) := by
        ext E hE
        rw [hcondB_coe q ν hposB, smul_apply, Measure.restrict_apply hE, smul_eq_mul,
          hB_meas_eval, hrepr, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ (hE.inter (hBq q)), Measure.dirac_apply' _ (hE.inter (hBq q))]
        have hnotA : orderedLowTheta hΘ f ν ∉ E ∩ B_q q := fun h ↦ not_lt.mpr hq1.le h.2
        rw [Set.indicator_of_notMem hnotA, smul_zero, zero_add, smul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hw1)).ne'
            ENNReal.ofReal_ne_top,
          one_mul, Measure.dirac_apply' _ hE]
        by_cases hE_mem : orderedHighTheta hΘ f ν ∈ E
        · simp [B_q, hE_mem, hq2]
        · simp [hE_mem]
      refine ⟨hposA, hposB, ?_⟩
      change ∫ θ, f θ ∂(condA q ν : Measure Θ) = ∫ θ, f θ ∂(condB q ν : Measure Θ)
      rw [hcondA_dir, hcondB_dir, integral_dirac' f _ hf.stronglyMeasurable,
        integral_dirac' f _ hf.stronglyMeasurable]
      exact hν.2
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      have hA_meas_eval : (ν : Measure Θ) (A_q q) = ENNReal.ofReal (1 - w) := by
        rw [hrepr, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (hAq q),
          Measure.dirac_apply' _ (hAq q)]
        simp [A_q, hq1.le, not_le.mpr hq2]
      have hB_meas_eval : (ν : Measure Θ) (B_q q) = ENNReal.ofReal w := by
        rw [hrepr, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (hBq q),
          Measure.dirac_apply' _ (hBq q)]
        simp [B_q, not_lt.mpr hq1.le, hq2]
      have hposA : 0 < (ν : Measure Θ) (A_q q) := by
        rw [hA_meas_eval]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hw1)
      have hposB : 0 < (ν : Measure Θ) (B_q q) := by
        rw [hB_meas_eval]; exact ENNReal.ofReal_pos.mpr hw0
      have hcondA_dir : (condA q ν : Measure Θ) = Measure.dirac (orderedHighTheta hΘ f ν) := by
        ext E hE
        rw [hcondA_coe q ν hposA, smul_apply, Measure.restrict_apply hE, smul_eq_mul,
          hA_meas_eval, hrepr, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ (hE.inter (hAq q)), Measure.dirac_apply' _ (hE.inter (hAq q))]
        have hnotB : orderedLowTheta hΘ f ν ∉ E ∩ A_q q := fun h ↦ not_le.mpr hq2 h.2
        rw [Set.indicator_of_notMem hnotB, smul_zero, zero_add, smul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hw1)).ne'
            ENNReal.ofReal_ne_top,
          one_mul, Measure.dirac_apply' _ hE]
        by_cases hE_mem : orderedHighTheta hΘ f ν ∈ E
        · simp [A_q, hE_mem, hq1.le]
        · simp [hE_mem]
      have hcondB_dir : (condB q ν : Measure Θ) = Measure.dirac (orderedLowTheta hΘ f ν) := by
        ext E hE
        rw [hcondB_coe q ν hposB, smul_apply, Measure.restrict_apply hE, smul_eq_mul,
          hB_meas_eval, hrepr, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ (hE.inter (hBq q)), Measure.dirac_apply' _ (hE.inter (hBq q))]
        have hnotA : orderedHighTheta hΘ f ν ∉ E ∩ B_q q := fun h ↦ not_lt.mpr hq1.le h.2
        rw [Set.indicator_of_notMem hnotA, smul_zero, add_zero, smul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw0).ne' ENNReal.ofReal_ne_top,
          one_mul, Measure.dirac_apply' _ hE]
        by_cases hE_mem : orderedLowTheta hΘ f ν ∈ E
        · simp [B_q, hE_mem, hq2]
        · simp [hE_mem]
      refine ⟨hposA, hposB, ?_⟩
      change ∫ θ, f θ ∂(condA q ν : Measure Θ) = ∫ θ, f θ ∂(condB q ν : Measure Θ)
      rw [hcondA_dir, hcondB_dir, integral_dirac' f _ hf.stronglyMeasurable,
        integral_dirac' f _ hf.stronglyMeasurable]
      exact hν.2.symm
  · exact Or.inl htwo

/-! ### Measurable two-sided conditional barycenters and two-point blends -/

private def dyadFloor (N : ℕ) (y : ℝ) : ℝ :=
  (⌊(2 : ℝ) ^ N * y⌋ : ℝ) / (2 : ℝ) ^ N

private lemma measurable_dyadFloor (N : ℕ) : Measurable (dyadFloor N) :=
  (measurable_from_top.comp
    (Measurable.comp Int.measurable_floor (measurable_const.mul measurable_id))).div_const _

private lemma abs_dyadFloor_sub_le (N : ℕ) (y : ℝ) :
    |dyadFloor N y - y| ≤ (2 : ℝ)⁻¹ ^ N := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  dsimp only [dyadFloor]
  rw [abs_le]
  have h_inv : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  refine ⟨?_, ?_⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ h2]
    have hlt := Int.sub_one_lt_floor ((2 : ℝ) ^ N * y)
    linarith [show (- (2 : ℝ)⁻¹ ^ N + y) * (2 : ℝ) ^ N =
      (2 : ℝ) ^ N * y - (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N by ring]
  · rw [sub_le_iff_le_add, div_le_iff₀ h2]
    have hle := Int.floor_le ((2 : ℝ) ^ N * y)
    linarith [show ((2 : ℝ)⁻¹ ^ N + y) * (2 : ℝ) ^ N =
      (2 : ℝ) ^ N * y + (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N by ring]

private def posExcessApprox (Q : Kernel ℝ ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  ∫ z, max (z - dyadFloor N y) 0 ∂(Q y)

private def negExcessApprox (Q : Kernel ℝ ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  ∫ z, max (dyadFloor N y - z) 0 ∂(Q y)

private lemma measurable_posExcessApprox (Q : Kernel ℝ ℝ) [IsMarkovKernel Q] (N : ℕ) :
    Measurable (posExcessApprox Q N) := by
  have h_meas : Measurable (fun p : ℝ × ℝ ↦ max (p.2 - dyadFloor N p.1) 0) :=
    (measurable_snd.sub ((measurable_dyadFloor N).comp measurable_fst)).max measurable_const
  exact h_meas.stronglyMeasurable.integral_kernel_prod_right.measurable

private lemma measurable_negExcessApprox (Q : Kernel ℝ ℝ) [IsMarkovKernel Q] (N : ℕ) :
    Measurable (negExcessApprox Q N) := by
  have h_meas : Measurable (fun p : ℝ × ℝ ↦ max (dyadFloor N p.1 - p.2) 0) :=
    (((measurable_dyadFloor N).comp measurable_fst).sub measurable_snd).max measurable_const
  exact h_meas.stronglyMeasurable.integral_kernel_prod_right.measurable

/-- Borel-measurable version of `y ↦ ∫ z, max (z - y) 0 ∂(Q y)` for a Markov kernel `Q`. -/
def posExcessMeas (Q : Kernel ℝ ℝ) (y : ℝ) : ℝ :=
  (Filter.liminf (fun N ↦ (posExcessApprox Q N y : EReal)) atTop).toReal

/-- Borel-measurable version of `y ↦ ∫ z, max (y - z) 0 ∂(Q y)` for a Markov kernel `Q`. -/
def negExcessMeas (Q : Kernel ℝ ℝ) (y : ℝ) : ℝ :=
  (Filter.liminf (fun N ↦ (negExcessApprox Q N y : EReal)) atTop).toReal

/-- Measurability of `posExcessMeas Q` for any Markov kernel `Q : Kernel ℝ ℝ`. -/
lemma measurable_posExcessMeas (Q : Kernel ℝ ℝ) [IsMarkovKernel Q] :
    Measurable (posExcessMeas Q) := by
  have h_term : ∀ N : ℕ, Measurable fun y : ℝ ↦ (posExcessApprox Q N y : EReal) := fun N ↦
    EReal.measurableEmbedding_coe.measurable.comp (measurable_posExcessApprox Q N)
  exact (Measurable.liminf h_term).ereal_toReal

/-- Measurability of `negExcessMeas Q` for any Markov kernel `Q : Kernel ℝ ℝ`. -/
lemma measurable_negExcessMeas (Q : Kernel ℝ ℝ) [IsMarkovKernel Q] :
    Measurable (negExcessMeas Q) := by
  have h_term : ∀ N : ℕ, Measurable fun y : ℝ ↦ (negExcessApprox Q N y : EReal) := fun N ↦
    EReal.measurableEmbedding_coe.measurable.comp (measurable_negExcessApprox Q N)
  exact (Measurable.liminf h_term).ereal_toReal

/-- Pointwise evaluation of `posExcessMeas Q y` whenever `id` is `Q y`-integrable. -/
lemma posExcessMeas_eq (Q : Kernel ℝ ℝ) [IsMarkovKernel Q] {y : ℝ}
    (hint : Integrable (id : ℝ → ℝ) (Q y)) :
    posExcessMeas Q y = ∫ z, max (z - y) 0 ∂(Q y) := by
  refine tendsto_liminf_ereal_toReal ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  have h_int1 : Integrable (fun z ↦ max (z - dyadFloor N y) 0) (Q y) :=
    (hint.sub (integrable_const _)).sup (integrable_const 0)
  have h_int2 : Integrable (fun z ↦ max (z - y) 0) (Q y) :=
    (hint.sub (integrable_const _)).sup (integrable_const 0)
  dsimp only [posExcessApprox]
  rw [← integral_sub h_int1 h_int2]
  refine (norm_integral_le_of_norm_le_const (C := (2 : ℝ)⁻¹ ^ N) (ae_of_all _ fun z ↦ ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs]
  have hd := abs_dyadFloor_sub_le N y
  rw [abs_le] at hd ⊢
  constructor
  · by_cases h1 : 0 ≤ z - y
    · rw [max_eq_left h1]
      linarith [le_max_left (z - dyadFloor N y) 0]
    · push Not at h1
      rw [max_eq_right h1.le]
      linarith [le_max_right (z - dyadFloor N y) 0, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) N]
  · by_cases h1 : 0 ≤ z - dyadFloor N y
    · rw [max_eq_left h1]
      linarith [le_max_left (z - y) 0]
    · push Not at h1
      rw [max_eq_right h1.le]
      linarith [le_max_right (z - y) 0, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) N]

/-- Pointwise evaluation of `negExcessMeas Q y` whenever `id` is `Q y`-integrable. -/
lemma negExcessMeas_eq (Q : Kernel ℝ ℝ) [IsMarkovKernel Q] {y : ℝ}
    (hint : Integrable (id : ℝ → ℝ) (Q y)) :
    negExcessMeas Q y = ∫ z, max (y - z) 0 ∂(Q y) := by
  refine tendsto_liminf_ereal_toReal ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  have h_int1 : Integrable (fun z ↦ max (dyadFloor N y - z) 0) (Q y) :=
    ((integrable_const _).sub hint).sup (integrable_const 0)
  have h_int2 : Integrable (fun z ↦ max (y - z) 0) (Q y) :=
    ((integrable_const _).sub hint).sup (integrable_const 0)
  dsimp only [negExcessApprox]
  rw [← integral_sub h_int1 h_int2]
  refine (norm_integral_le_of_norm_le_const (C := (2 : ℝ)⁻¹ ^ N) (ae_of_all _ fun z ↦ ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs]
  have hd := abs_dyadFloor_sub_le N y
  rw [abs_le] at hd ⊢
  constructor
  · by_cases h1 : 0 ≤ y - z
    · rw [max_eq_left h1]
      linarith [le_max_left (dyadFloor N y - z) 0]
    · push Not at h1
      rw [max_eq_right h1.le]
      linarith [le_max_right (dyadFloor N y - z) 0, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) N]
  · by_cases h1 : 0 ≤ dyadFloor N y - z
    · rw [max_eq_left h1]
      linarith [le_max_left (y - z) 0]
    · push Not at h1
      rw [max_eq_right h1.le]
      linarith [le_max_right (y - z) 0, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) N]

/-- Martingale balance and positivity properties for the left and right excess integrals of a
probability measure `μ` on `ℝ` with barycenter `y`. -/
lemma excess_props_of_martingale {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {y : ℝ} (hint : Integrable (id : ℝ → ℝ) μ) (hmart : ∫ z, z ∂μ = y) :
    (∫ z, max (y - z) 0 ∂μ = ∫ z, max (z - y) 0 ∂μ) ∧
    (0 < ∫ z, max (z - y) 0 ∂μ ↔ μ ≠ Measure.dirac y) ∧
    (0 < ∫ z, max (z - y) 0 ∂μ → 0 < μ (Set.Iic y) ∧ 0 < μ (Set.Ioi y)) := by
  have h_pos_int : Integrable (fun z ↦ max (z - y) 0) μ :=
    (hint.sub (integrable_const y)).sup (integrable_const 0)
  have h_neg_int : Integrable (fun z ↦ max (y - z) 0) μ :=
    ((integrable_const y).sub hint).sup (integrable_const 0)
  have h_split : (fun z : ℝ ↦ z - y) = fun z ↦ max (z - y) 0 - max (y - z) 0 := by
    ext z
    rcases le_total y z with hyz | hzy
    · rw [max_eq_left (sub_nonneg.mpr hyz), max_eq_right (sub_nonpos.mpr hyz)]; ring
    · rw [max_eq_right (sub_nonpos.mpr hzy), max_eq_left (sub_nonneg.mpr hzy)]; ring
  have h_sub_zero : ∫ z, (z - y) ∂μ = 0 := by
    have h1 := integral_sub hint (integrable_const y)
    simp only [id_eq, hmart, integral_const, probReal_univ, one_smul, sub_self] at h1
    exact h1
  have h_eq : ∫ z, max (y - z) 0 ∂μ = ∫ z, max (z - y) 0 ∂μ := by
    rw [h_split, integral_sub h_pos_int h_neg_int] at h_sub_zero
    linarith
  have h_pos_nn : 0 ≤ ∫ z, max (z - y) 0 ∂μ :=
    integral_nonneg fun _ ↦ le_max_right _ (0 : ℝ)
  refine ⟨h_eq, ⟨fun hpos hdir ↦ ?_, fun hne ↦ ?_⟩, fun hpos ↦ ⟨?_, ?_⟩⟩
  · rw [hdir, integral_dirac, sub_self, max_self] at hpos
    exact lt_irrefl 0 hpos
  · refine lt_of_le_of_ne h_pos_nn fun h0 ↦ hne ?_
    have h0' : ∫ z, max (z - y) 0 ∂μ = 0 := h0.symm
    have h_ae_pos : (fun z ↦ max (z - y) 0) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ (0 : ℝ))
        h_pos_int).mp h0'
    have h0_neg : ∫ z, max (y - z) 0 ∂μ = 0 := by rw [h_eq, h0']
    have h_ae_neg : (fun z ↦ max (y - z) 0) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ (0 : ℝ))
        h_neg_int).mp h0_neg
    have h_ae_eq : ∀ᵐ z ∂μ, z = y := by
      filter_upwards [h_ae_pos, h_ae_neg] with z hz1 hz2
      have h1 : z - y ≤ 0 := max_eq_right_iff.mp hz1
      have h2 : y - z ≤ 0 := max_eq_right_iff.mp hz2
      linarith
    ext E hE
    rw [Measure.dirac_apply' _ hE]
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE, Pi.one_apply]
      have h_sub : Eᶜ ⊆ {z | z ≠ y} := fun z hz heq ↦ hz (heq ▸ hyE)
      have h_compl0 : μ Eᶜ = 0 := measure_mono_null h_sub (ae_iff.mp h_ae_eq)
      have hc := prob_compl_eq_one_sub (μ := μ) hE
      rw [h_compl0] at hc
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
    · rw [Set.indicator_of_notMem hyE]
      have h_sub : E ⊆ {z | z ≠ y} := fun z hz heq ↦ hyE (heq ▸ hz)
      exact measure_mono_null h_sub (ae_iff.mp h_ae_eq)
  · by_contra hL0
    rw [not_lt, nonpos_iff_eq_zero] at hL0
    have h_ae_gt : ∀ᵐ z ∂μ, y < z := by
      rw [ae_iff]
      have heq_set : {z | ¬y < z} = Set.Iic y := by ext z; simp
      rwa [heq_set]
    have h_neg0 : ∫ z, max (y - z) 0 ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h_ae_gt] with z hz
      exact max_eq_right (sub_nonpos.mpr hz.le)
    rw [h_eq] at h_neg0
    linarith
  · by_contra hR0
    rw [not_lt, nonpos_iff_eq_zero] at hR0
    have h_ae_le : ∀ᵐ z ∂μ, z ≤ y := by
      rw [ae_iff]
      have heq_set : {z | ¬z ≤ y} = Set.Ioi y := by ext z; simp
      rwa [heq_set]
    have h_pos0 : ∫ z, max (z - y) 0 ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h_ae_le] with z hz
      exact max_eq_right (sub_nonpos.mpr hz)
    linarith

/-- Two-sided conditional barycenter Jensen inequality for a continuous convex function
`g : ℝ → ℝ`. -/
lemma twoSidedJensen_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {y : ℝ} (hint : Integrable (id : ℝ → ℝ) μ) (_hmart : ∫ z, z ∂μ = y)
    (hpos_L : 0 < μ (Set.Iic y)) (hpos_R : 0 < μ (Set.Ioi y))
    {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hg_int : Integrable g μ) :
    let pL := (μ (Set.Iic y)).toReal
    let pR := (μ (Set.Ioi y)).toReal
    let mL := y - (∫ z, max (y - z) 0 ∂μ) / pL
    let mR := y + (∫ z, max (z - y) 0 ∂μ) / pR
    pL * g mL + pR * g mR ≤ ∫ z, g z ∂μ := by
  intro pL pR mL mR
  have hpL_pos : 0 < pL := ENNReal.toReal_pos hpos_L.ne' (measure_ne_top _ _)
  have hpR_pos : 0 < pR := ENNReal.toReal_pos hpos_R.ne' (measure_ne_top _ _)
  let μL : Measure ℝ := (μ (Set.Iic y))⁻¹ • μ.restrict (Set.Iic y)
  let μR : Measure ℝ := (μ (Set.Ioi y))⁻¹ • μ.restrict (Set.Ioi y)
  have : IsProbabilityMeasure μL :=
    ⟨by dsimp only [μL]; rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos_L.ne' (measure_ne_top _ _)]⟩
  have : IsProbabilityMeasure μR :=
    ⟨by dsimp only [μR]; rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos_R.ne' (measure_ne_top _ _)]⟩
  have hint_L : Integrable (id : ℝ → ℝ) μL :=
    hint.restrict.smul_measure (ENNReal.inv_ne_top.mpr hpos_L.ne')
  have hint_R : Integrable (id : ℝ → ℝ) μR :=
    hint.restrict.smul_measure (ENNReal.inv_ne_top.mpr hpos_R.ne')
  have hg_int_L : Integrable g μL :=
    hg_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr hpos_L.ne')
  have hg_int_R : Integrable g μR :=
    hg_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr hpos_R.ne')
  have h_pos_int : Integrable (fun z ↦ max (z - y) 0) μ :=
    (hint.sub (integrable_const y)).sup (integrable_const 0)
  have h_neg_int : Integrable (fun z ↦ max (y - z) 0) μ :=
    ((integrable_const y).sub hint).sup (integrable_const 0)
  have hmL_eq : ∫ z, z ∂μL = mL := by
    dsimp only [μL, mL, pL]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have h_res : ∫ z in Set.Iic y, z ∂μ =
        (μ (Set.Iic y)).toReal * y - ∫ z, max (y - z) 0 ∂μ := by
      have h_id_eq : ∫ z in Set.Iic y, z ∂μ =
          (∫ z in Set.Iic y, (z - y) ∂μ) + (μ (Set.Iic y)).toReal * y := by
        have h1 := integral_sub (μ := μ.restrict (Set.Iic y))
          hint.integrableOn (integrable_const y).integrableOn
        simp only [id_eq, setIntegral_const, smul_eq_mul, Measure.real] at h1
        linarith
      have h_neg_res : ∫ z in Set.Iic y, (z - y) ∂μ = - ∫ z, max (y - z) 0 ∂μ := by
        have h_split := (integral_add_compl (s := Set.Iic y) measurableSet_Iic h_neg_int).symm
        rw [h_split]
        have h_compl_ae : ∀ᵐ z ∂μ, z ∈ (Set.Iic y)ᶜ → max (y - z) 0 = 0 := by
          refine ae_of_all _ fun z hz ↦ ?_
          rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hz
          exact max_eq_right (sub_nonpos.mpr hz.le)
        rw [setIntegral_congr_ae measurableSet_Iic.compl h_compl_ae, integral_zero,
          add_zero, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Iic fun z hz ↦ ?_
        rw [Set.mem_Iic] at hz
        rw [max_eq_left (sub_nonneg.mpr hz), neg_sub]
      rw [h_id_eq, h_neg_res]; ring
    rw [h_res, mul_sub, inv_mul_cancel_left₀ hpL_pos.ne', div_eq_inv_mul]
  have hmR_eq : ∫ z, z ∂μR = mR := by
    dsimp only [μR, mR, pR]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have h_res : ∫ z in Set.Ioi y, z ∂μ =
        (μ (Set.Ioi y)).toReal * y + ∫ z, max (z - y) 0 ∂μ := by
      have h_id_eq : ∫ z in Set.Ioi y, z ∂μ =
          (∫ z in Set.Ioi y, (z - y) ∂μ) + (μ (Set.Ioi y)).toReal * y := by
        have h1 := integral_sub (μ := μ.restrict (Set.Ioi y))
          hint.integrableOn (integrable_const y).integrableOn
        simp only [id_eq, setIntegral_const, smul_eq_mul, Measure.real] at h1
        linarith
      have h_pos_res : ∫ z in Set.Ioi y, (z - y) ∂μ = ∫ z, max (z - y) 0 ∂μ := by
        have h_split := (integral_add_compl (s := Set.Ioi y) measurableSet_Ioi h_pos_int).symm
        rw [h_split]
        have h_compl_ae : ∀ᵐ z ∂μ, z ∈ (Set.Ioi y)ᶜ → max (z - y) 0 = 0 := by
          refine ae_of_all _ fun z hz ↦ ?_
          rw [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hz
          exact max_eq_right (sub_nonpos.mpr hz)
        rw [setIntegral_congr_ae measurableSet_Ioi.compl h_compl_ae, integral_zero, add_zero]
        refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
        rw [Set.mem_Ioi] at hz
        exact (max_eq_left (sub_nonneg.mpr hz.le)).symm
      rw [h_id_eq, h_pos_res]; ring
    rw [h_res, mul_add, inv_mul_cancel_left₀ hpR_pos.ne', div_eq_inv_mul]
  have hjL : g mL ≤ ∫ z, g z ∂μL := by
    rw [← hmL_eq]
    exact hg_conv.map_integral_le hg_cont.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hint_L hg_int_L
  have hjR : g mR ≤ ∫ z, g z ∂μR := by
    rw [← hmR_eq]
    exact hg_conv.map_integral_le hg_cont.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hint_R hg_int_R
  dsimp only [μL, μR, pL, pR] at hjL hjR ⊢
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hjL
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hjR
  have h1 := (le_inv_mul_iff₀ hpL_pos).mp hjL
  have h2 := (le_inv_mul_iff₀ hpR_pos).mp hjR
  have h_tot : ∫ z, g z ∂μ = (∫ z in Set.Iic y, g z ∂μ) + ∫ z in Set.Ioi y, g z ∂μ := by
    have hcomp : (Set.Iic y)ᶜ = Set.Ioi y := by ext z; simp
    rw [← integral_add_compl measurableSet_Iic hg_int, hcomp]
  linarith

/-- Two-point probability measure placing weight `clamp r 0 1` on `θ₁` and `1 - clamp r 0 1` on
`θ₂`. -/
def twoPointBlend {Θ : Type*} [MeasurableSpace Θ] (r : ℝ) (θ₁ θ₂ : Θ) :
    ProbabilityMeasure Θ :=
  Subtype.mk
    (ENNReal.ofReal (max 0 (min 1 r)) • Measure.dirac θ₁ +
      ENNReal.ofReal (1 - max 0 (min 1 r)) • Measure.dirac θ₂)
    ⟨by
      have h0 : 0 ≤ max (0 : ℝ) (min 1 r) := le_max_left _ _
      have h1 : max (0 : ℝ) (min 1 r) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1),
        add_sub_cancel, ENNReal.ofReal_one]⟩

@[simp] lemma twoPointBlend_coe {Θ : Type*} [MeasurableSpace Θ] (r : ℝ) (θ₁ θ₂ : Θ) :
    (twoPointBlend r θ₁ θ₂ : Measure Θ) =
      ENNReal.ofReal (max 0 (min 1 r)) • Measure.dirac θ₁ +
        ENNReal.ofReal (1 - max 0 (min 1 r)) • Measure.dirac θ₂ := by rfl

/-- Measurability of `x ↦ twoPointBlend (w x) (θ₁ x) (θ₂ x)`. -/
lemma measurable_twoPointBlend {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {w : X → ℝ} (hw : Measurable w) {θ₁ θ₂ : X → Θ}
    (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂) :
    Measurable fun x ↦ twoPointBlend (w x) (θ₁ x) (θ₂ x) := by
  have h_meas_m : Measurable fun x : X ↦
      ENNReal.ofReal (max 0 (min 1 (w x))) • Measure.dirac (θ₁ x) +
        ENNReal.ofReal (1 - max 0 (min 1 (w x))) • Measure.dirac (θ₂ x) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have hwc : Measurable fun x ↦ max (0 : ℝ) (min 1 (w x)) :=
      measurable_const.max (measurable_const.min hw)
    have heq : (fun x : X ↦
        (ENNReal.ofReal (max 0 (min 1 (w x))) • Measure.dirac (θ₁ x) +
          ENNReal.ofReal (1 - max 0 (min 1 (w x))) • Measure.dirac (θ₂ x)) E) =
        fun x ↦ ENNReal.ofReal (max 0 (min 1 (w x))) * Measure.dirac (θ₁ x) E +
          ENNReal.ofReal (1 - max 0 (min 1 (w x))) * Measure.dirac (θ₂ x) E := by
      ext x; simp [add_apply, smul_apply, smul_eq_mul]
    rw [heq]
    exact ((ENNReal.measurable_ofReal.comp hwc).mul
        ((Measure.measurable_coe hE).comp (Measure.measurable_dirac.comp hθ₁))).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub hwc)).mul
        ((Measure.measurable_coe hE).comp (Measure.measurable_dirac.comp hθ₂)))
  exact Measurable.subtype_mk h_meas_m

/-- Posterior expectation of `f` under `twoPointBlend r θ₁ θ₂` for `r ∈ [0, 1]`. -/
lemma posteriorMean_twoPointBlend {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ₁ θ₂ : Θ) :
    posteriorMean f (twoPointBlend r θ₁ θ₂) = r * f θ₁ + (1 - r) * f θ₂ := by
  obtain ⟨C, hC⟩ := hbdd
  have h_int : ∀ θ : Θ, Integrable f (Measure.dirac θ) := fun θ ↦
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  have hrc : max (0 : ℝ) (min 1 r) = r := by rw [min_eq_right hr1, max_eq_right hr0]
  change ∫ θ, f θ ∂(ENNReal.ofReal (max 0 (min 1 r)) • Measure.dirac θ₁ +
      ENNReal.ofReal (1 - max 0 (min 1 r)) • Measure.dirac θ₂) = _
  rw [integral_add_measure ((h_int θ₁).smul_measure ENNReal.ofReal_ne_top)
      ((h_int θ₂).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' f _ hf.stronglyMeasurable, integral_dirac' f _ hf.stronglyMeasurable,
    hrc, ENNReal.toReal_ofReal hr0, ENNReal.toReal_ofReal (sub_nonneg.mpr hr1),
    smul_eq_mul, smul_eq_mul]

end PosteriorMeanSelection

end Papers.arxiv_2511_21196
