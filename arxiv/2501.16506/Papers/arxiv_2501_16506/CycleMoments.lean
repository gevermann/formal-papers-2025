module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth O. Roberts, Jeffrey S. Rosenthal,
   "Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms",
   arXiv:2501.16506, https://arxiv.org/abs/2501.16506. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16506.CycleIndependence

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Mixture

/-!
# Moments and Variances of Regenerative Cycles (Lemma 9)

This module computes the first and second moments and variances of the stopped half-cycle sums,
cycle durations, and full-cycle horizontal displacements for the regenerative double-birth-death
construction, formalizing `\eqref{varpiece}` and Lemma 9 (`\label{diffvar}`) of Roberts and
Rosenthal (`arXiv:2501.16506`).

## Main declarations

* `Papers.«arxiv-2501.16506».dbdCycleLen`, `Papers.«arxiv-2501.16506».dbdCycleDisp`,
  `Papers.«arxiv-2501.16506».dbdPlusHalfDisp`, `Papers.«arxiv-2501.16506».dbdMinusHalfDisp`:
  cycle duration, full-cycle horizontal displacement, and half-cycle stopped sums.
* `Papers.«arxiv-2501.16506».memLp_dbdCycleLen`, `Papers.«arxiv-2501.16506».memLp_dbdCycleDisp`:
  square-integrability (`MemLp 2`) of cycle durations and cycle displacements.
* `Papers.«arxiv-2501.16506».integral_dbdPlusHalfDisp`,
  `Papers.«arxiv-2501.16506».variance_dbdPlusHalfDisp`: Wald's first and second moment identities
  for a single geometric excursion (`\eqref{varpiece}`).
* `Papers.«arxiv-2501.16506».integral_dbdCycleLen`,
  `Papers.«arxiv-2501.16506».integral_dbdCycleDisp`,
  `Papers.«arxiv-2501.16506».variance_dbdCycleDisp`: Lemma 9 (`\label{diffvar}`) `(i)`, `(ii)`,
  and `(iii)`.

## Source correspondence

* `nonrevtemp.tex`, Section 6 (`\label{sec-proof}`): equation
  `\eqref{varpiece}` and Lemma 9 (`\label{diffvar}`, lines 867–957).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_16506

/-! ### Cycle duration and stopped displacement definitions -/

/-- Duration `G_n + H_n + 2` of the `n`-th regenerative cycle on `DbdRegenOmega`. -/
@[expose] def dbdCycleLen (n : ℕ) (ω : DbdRegenOmega) : ℕ :=
  dbdRegenG ω n + dbdRegenH ω n + 2

/-- Positive-layer half-cycle displacement `∑ i < G_n, E_{n,i}` on `DbdRegenOmega`. -/
@[expose] def dbdPlusHalfDisp (n : ℕ) (ω : DbdRegenOmega) : ℝ :=
  ∑ i ∈ Finset.range (dbdRegenG ω n), (dbdRegenE ω n i : ℝ)

/-- Negative-layer half-cycle displacement `∑ i < H_n, F_{n,i}` (sign-adjusted) on `DbdRegenOmega`.
-/
@[expose] def dbdMinusHalfDisp (n : ℕ) (ω : DbdRegenOmega) : ℝ :=
  ∑ i ∈ Finset.range (dbdRegenH ω n), (dbdRegenF ω n i : ℝ)

/-- Full-cycle horizontal displacement `∑ i < G_n, E_{n,i} - ∑ i < H_n, F_{n,i}`. -/
@[expose] def dbdCycleDisp (n : ℕ) (ω : DbdRegenOmega) : ℝ :=
  dbdPlusHalfDisp n ω - dbdMinusHalfDisp n ω

theorem dbdCycleLen_apply (n : ℕ) (ω : DbdRegenOmega) :
    dbdCycleLen n ω = dbdRegenG ω n + dbdRegenH ω n + 2 := rfl

theorem dbdPlusHalfDisp_apply (n : ℕ) (ω : DbdRegenOmega) :
    dbdPlusHalfDisp n ω = ∑ i ∈ Finset.range (dbdRegenG ω n), (dbdRegenE ω n i : ℝ) := rfl

theorem dbdMinusHalfDisp_apply (n : ℕ) (ω : DbdRegenOmega) :
    dbdMinusHalfDisp n ω = ∑ i ∈ Finset.range (dbdRegenH ω n), (dbdRegenF ω n i : ℝ) := rfl

theorem dbdCycleDisp_apply (n : ℕ) (ω : DbdRegenOmega) :
    dbdCycleDisp n ω = dbdPlusHalfDisp n ω - dbdMinusHalfDisp n ω := rfl

private lemma measurable_nat_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℕ × α → β} (hf : ∀ g : ℕ, Measurable fun a ↦ f (g, a)) : Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ g : ℕ, ({g} : Set ℕ) ×ˢ ((fun a ↦ f (g, a)) ⁻¹' s) := by
    ext ⟨g, a⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun g ↦ (measurableSet_singleton g).prod (hf g hs)

theorem measurable_dbdCycleLen (n : ℕ) : Measurable (dbdCycleLen n) :=
  ((measurable_dbdRegenG n).add (measurable_dbdRegenH n)).add measurable_const

theorem measurable_dbdPlusHalfDisp (n : ℕ) : Measurable (dbdPlusHalfDisp n) := by
  have hm : Measurable (fun b : DbdCycleBlock ↦ ∑ i ∈ Finset.range b.1, (b.2.2.1 i : ℝ)) :=
    measurable_nat_prod fun g : ℕ ↦
      Finset.measurable_sum (Finset.range g) fun i _ ↦
        measurable_from_top.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have heq : dbdPlusHalfDisp n =
      (fun b : DbdCycleBlock ↦ ∑ i ∈ Finset.range b.1, (b.2.2.1 i : ℝ)) ∘ dbdRegenCycle n := by
    ext ω; simp [dbdPlusHalfDisp, dbdRegenCycle_def]
  rw [heq]
  exact hm.comp (measurable_dbdRegenCycle n)

theorem measurable_dbdMinusHalfDisp (n : ℕ) : Measurable (dbdMinusHalfDisp n) := by
  have hm : Measurable (fun b : DbdCycleBlock ↦ ∑ i ∈ Finset.range b.2.1, (b.2.2.2 i : ℝ)) := by
    have hs : Measurable (fun p : ℕ × (ℕ → ℤ) ↦ ∑ i ∈ Finset.range p.1, (p.2 i : ℝ)) :=
      measurable_nat_prod fun g : ℕ ↦
        Finset.measurable_sum (Finset.range g) fun i _ ↦
          measurable_from_top.comp (measurable_pi_apply i)
    exact hs.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have heq : dbdMinusHalfDisp n =
      (fun b : DbdCycleBlock ↦ ∑ i ∈ Finset.range b.2.1, (b.2.2.2 i : ℝ)) ∘ dbdRegenCycle n := by
    ext ω; simp [dbdMinusHalfDisp, dbdRegenCycle_def]
  rw [heq]
  exact hm.comp (measurable_dbdRegenCycle n)

theorem measurable_dbdCycleDisp (n : ℕ) : Measurable (dbdCycleDisp n) :=
  (measurable_dbdPlusHalfDisp n).sub (measurable_dbdMinusHalfDisp n)

theorem dbdRegenCycleStop_succ_sub {Ω' : Type*} (G H : ℕ → Ω' → ℕ) (n : ℕ) (ω : Ω') :
    dbdRegenCycleStop G H (n + 1) ω - dbdRegenCycleStop G H n ω = G n ω + H n ω + 2 := by
  simp

theorem dbdCycleDisp_eq_path_diff (n : ℕ) (ω : DbdRegenOmega) :
    dbdCycleDisp n ω =
      ((dbdRegenPath dbdRegenX₀ (fun k w ↦ dbdRegenG w k) (fun k w ↦ dbdRegenH w k)
          (fun k i w ↦ dbdRegenE w k i) (fun k i w ↦ dbdRegenF w k i)
          (dbdRegenCycleStop (fun k w ↦ dbdRegenG w k) (fun k w ↦ dbdRegenH w k) (n + 1) ω)
          ω).1 : ℝ) -
        ((dbdRegenPath dbdRegenX₀ (fun k w ↦ dbdRegenG w k) (fun k w ↦ dbdRegenH w k)
          (fun k i w ↦ dbdRegenE w k i) (fun k i w ↦ dbdRegenF w k i)
          (dbdRegenCycleStop (fun k w ↦ dbdRegenG w k) (fun k w ↦ dbdRegenH w k) n ω)
          ω).1 : ℝ) := by
  have h := dbdRegenPath_cycle_diff dbdRegenX₀ (fun k w ↦ dbdRegenG w k)
    (fun k w ↦ dbdRegenH w k) (fun k i w ↦ dbdRegenE w k i) (fun k i w ↦ dbdRegenF w k i) n ω
  have hr : ((dbdRegenPath dbdRegenX₀ (fun k w ↦ dbdRegenG w k) (fun k w ↦ dbdRegenH w k)
      (fun k i w ↦ dbdRegenE w k i) (fun k i w ↦ dbdRegenF w k i)
      (dbdRegenCycleStop (fun k w ↦ dbdRegenG w k) (fun k w ↦ dbdRegenH w k) (n + 1) ω)
      ω).1 : ℝ) -
      ((dbdRegenPath dbdRegenX₀ (fun k w ↦ dbdRegenG w k) (fun k w ↦ dbdRegenH w k)
        (fun k i w ↦ dbdRegenE w k i) (fun k i w ↦ dbdRegenF w k i)
        (dbdRegenCycleStop (fun k w ↦ dbdRegenG w k) (fun k w ↦ dbdRegenH w k) n ω)
        ω).1 : ℝ) =
      (((∑ i ∈ Finset.range (dbdRegenG ω n), dbdRegenE ω n i) -
        (∑ i ∈ Finset.range (dbdRegenH ω n), dbdRegenF ω n i) : ℤ) : ℝ) := by
    exact_mod_cast h
  rw [hr]
  simp [dbdCycleDisp, dbdPlusHalfDisp, dbdMinusHalfDisp]

/-! ### Half-cycle stopped sums and Wald moments -/

private def halfSum (p : ℕ × (ℕ → ℤ)) : ℝ :=
  ∑ i ∈ Finset.range p.1, (p.2 i : ℝ)

private def halfMeasurePair (A B C : ℝ≥0) : Measure (ℕ × (ℕ → ℤ)) :=
  (geometricMeasure (dbdStopProb C)).prod (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)

private instance (A B C : ℝ≥0) : IsProbabilityMeasure (halfMeasurePair A B C) := by
  unfold halfMeasurePair; infer_instance

private lemma measurable_halfSum : Measurable halfSum :=
  measurable_nat_prod fun g : ℕ ↦
    Finset.measurable_sum (Finset.range g) fun i _ ↦
      measurable_from_top.comp (measurable_pi_apply i)

private lemma memLp_cast_geometricMeasure (p : unitInterval) :
    MemLp (Nat.cast : ℕ → ℝ) 2 (geometricMeasure p) := by
  by_cases hp : p = 0
  · subst hp
    rw [geometricMeasure_zero]
    exact (memLp_const (0 : ℝ)).ae_eq (by
      refine ae_iff.2 ?_
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp)
  · have hnb : MemLp (id : ℝ → ℝ) 2 ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
      rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp]
      exact memLp_id_map_cast_negativeBinomialMeasure 2
    exact (memLp_map_measure_iff hnb.aestronglyMeasurable
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).1 hnb

private lemma ae_infinitePi_dbdStepLaw_unit (A B C : ℝ≥0) :
    ∀ᵐ e : ℕ → ℤ ∂(Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C), ∀ i : ℕ, |e i| = 1 := by
  refine ae_all_iff.2 fun i ↦ ?_
  have hstep : ∀ᵐ x : ℤ ∂dbdStepLaw A B C, |x| = 1 :=
    (ae_eq_one_or_neg_one_dbdStepLaw A B C).mono fun x hx ↦ by
      rcases hx with rfl | rfl <;> norm_num
  have hmap := ae_map_iff (μ := Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)
    (f := fun e : ℕ → ℤ ↦ e i) (measurable_pi_apply i).aemeasurable
    (by measurability : MeasurableSet {x : ℤ | |x| = 1})
  have heval : (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C).map (fun e : ℕ → ℤ ↦ e i) =
      dbdStepLaw A B C := (measurePreserving_eval_infinitePi _ i).map_eq
  rw [← heval] at hstep
  exact hmap.1 hstep

private lemma ae_halfMeasurePair_unit (A B C : ℝ≥0) :
    ∀ᵐ p ∂halfMeasurePair A B C, ∀ i : ℕ, |p.2 i| = 1 := by
  have hs : MeasurableSet {p : ℕ × (ℕ → ℤ) | ∀ i : ℕ, |p.2 i| = 1} := by
    rw [show {p : ℕ × (ℕ → ℤ) | ∀ i : ℕ, |p.2 i| = 1} =
        ⋂ i : ℕ, (fun p : ℕ × (ℕ → ℤ) ↦ |p.2 i|) ⁻¹' {1} from by ext p; simp]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_singleton 1).preimage
        ((Measurable.of_discrete (f := fun z : ℤ ↦ |z|)).comp
          ((measurable_pi_apply i).comp measurable_snd))
  rw [halfMeasurePair, Measure.ae_prod_iff_ae_ae hs]
  exact Filter.Eventually.of_forall fun _ ↦ ae_infinitePi_dbdStepLaw_unit A B C

private lemma memLp_halfSum (A B C : ℝ≥0) : MemLp halfSum 2 (halfMeasurePair A B C) := by
  have hg : MemLp (fun p : ℕ × (ℕ → ℤ) ↦ (p.1 : ℝ)) 2 (halfMeasurePair A B C) := by
    have h1 := memLp_cast_geometricMeasure (dbdStopProb C)
    exact h1.comp_measurePreserving measurePreserving_fst
  refine hg.mono' measurable_halfSum.aestronglyMeasurable ?_
  filter_upwards [ae_halfMeasurePair_unit A B C] with p hp
  rw [Real.norm_eq_abs, halfSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range p.1, |(p.2 i : ℝ)|
      = ∑ _i ∈ Finset.range p.1, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
        exact_mod_cast hp i
    _ ≤ (p.1 : ℝ) := by simp

private lemma integral_eval_infinitePi_dbdStepLaw {A B C : ℝ≥0}
    (hABC : A + B + C = 1) (hC : C < 1) (i : ℕ) :
    ∫ e : ℕ → ℤ, (e i : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) =
      ((A : ℝ) - B) / (1 - C) := by
  have hmp : MeasurePreserving (fun e : ℕ → ℤ ↦ e i)
      (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) (dbdStepLaw A B C) :=
    measurePreserving_eval_infinitePi _ i
  rw [← integral_map (measurable_pi_apply i).aemeasurable
      (Measurable.of_discrete (f := fun x : ℤ ↦ (x : ℝ))).aestronglyMeasurable,
    hmp.map_eq]
  exact integral_cast_dbdStepLaw hABC hC

private lemma variance_eval_infinitePi_dbdStepLaw {A B C : ℝ≥0}
    (hABC : A + B + C = 1) (hC : C < 1) (i : ℕ) :
    variance (fun e : ℕ → ℤ ↦ (e i : ℝ)) (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) =
      1 - ((A : ℝ) - B) ^ 2 / (1 - C) ^ 2 := by
  have hmp : MeasurePreserving (fun e : ℕ → ℤ ↦ e i)
      (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) (dbdStepLaw A B C) :=
    measurePreserving_eval_infinitePi _ i
  rw [hmp.variance_fun_comp (Measurable.of_discrete (f := fun x : ℤ ↦ (x : ℝ))).aemeasurable]
  exact variance_cast_dbdStepLaw hABC hC

private lemma integral_halfSum_slice {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : C < 1) (g : ℕ) :
    ∫ e : ℕ → ℤ, halfSum (g, e) ∂(Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) =
      (g : ℝ) * (((A : ℝ) - B) / (1 - C)) := by
  let π := Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C
  have hint : ∀ i : ℕ, Integrable (fun e : ℕ → ℤ ↦ (e i : ℝ)) π := fun i ↦
    ((memLp_cast_dbdStepLaw A B C).comp_measurePreserving
      (measurePreserving_eval_infinitePi _ i)).integrable one_le_two
  change ∫ e : ℕ → ℤ, (∑ i ∈ Finset.range g, (e i : ℝ)) ∂π = _
  rw [integral_finsetSum _ fun i _ ↦ hint i,
    Finset.sum_congr rfl fun i _ ↦ integral_eval_infinitePi_dbdStepLaw hABC hC i,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma variance_halfSum_slice {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : C < 1) (g : ℕ) :
    variance (fun e : ℕ → ℤ ↦ halfSum (g, e)) (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) =
      (g : ℝ) * (1 - ((A : ℝ) - B) ^ 2 / (1 - C) ^ 2) := by
  let π := Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C
  have hL2 : ∀ i : ℕ, MemLp (fun e : ℕ → ℤ ↦ (e i : ℝ)) 2 π := fun i ↦
    (memLp_cast_dbdStepLaw A B C).comp_measurePreserving (measurePreserving_eval_infinitePi _ i)
  have hindep : Pairwise fun i j ↦
      IndepFun (fun e : ℕ → ℤ ↦ (e i : ℝ)) (fun e : ℕ → ℤ ↦ (e j : ℝ)) π := fun i j hij ↦
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ dbdStepLaw A B C)).indepFun hij).comp
      (Measurable.of_discrete (f := fun x : ℤ ↦ (x : ℝ)))
      (Measurable.of_discrete (f := fun x : ℤ ↦ (x : ℝ)))
  have heq : (fun e : ℕ → ℤ ↦ halfSum (g, e)) =
      ∑ i ∈ Finset.range g, fun e : ℕ → ℤ ↦ (e i : ℝ) := by
    ext e; simp [halfSum]
  rw [heq, IndepFun.variance_sum (fun i _ ↦ hL2 i) (fun i _ j _ hij ↦ hindep hij),
    Finset.sum_congr rfl fun i _ ↦ variance_eval_infinitePi_dbdStepLaw hABC hC i,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma integral_cast_dbdStopProb {A B C : ℝ≥0} (hABC : A + B + C = 1) :
    ∫ g : ℕ, (g : ℝ) ∂geometricMeasure (dbdStopProb C) = (1 - (C : ℝ)) / C := by
  have hC1 : C ≤ 1 := by rw [← hABC]; exact le_add_self
  by_cases hC0 : C = 0
  · subst hC0
    have h0 : dbdStopProb 0 = 0 := Subtype.ext (dbdStopProb_coe_of_le_one zero_le_one)
    rw [h0, geometricMeasure_zero, integral_dirac]
    simp
  · change ∫ g : ℕ, id (g : ℝ) ∂geometricMeasure (dbdStopProb C) = _
    rw [← integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
        aestronglyMeasurable_id]
    exact (integral_id_map_cast_geometricMeasure (p := dbdStopProb C)).trans
      (by rw [dbdStopProb_coe_of_le_one hC1])

private lemma variance_cast_dbdStopProb {A B C : ℝ≥0} (hABC : A + B + C = 1) :
    variance (Nat.cast : ℕ → ℝ) (geometricMeasure (dbdStopProb C)) =
      (1 - (C : ℝ)) / (C : ℝ) ^ 2 := by
  have hC1 : C ≤ 1 := by rw [← hABC]; exact le_add_self
  rw [← variance_id_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable,
    variance_id_map_cast_geometricMeasure, dbdStopProb_coe_of_le_one hC1]

private lemma integral_halfSum {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) :
    ∫ p : ℕ × (ℕ → ℤ), halfSum p ∂halfMeasurePair A B C =
      ((A : ℝ) - B) / C := by
  have hC1 : C ≤ 1 := by rw [← hABC]; exact le_add_self
  by_cases hC_lt : C < 1
  · rw [halfMeasurePair, integral_prod _ ((memLp_halfSum A B C).integrable one_le_two)]
    simp_rw [integral_halfSum_slice hABC hC_lt]
    rw [integral_mul_const, integral_cast_dbdStopProb hABC]
    have hne1 : (1 : ℝ) - C ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hC_lt.ne')
    have hneC : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    field_simp
  · have hC_eq : C = 1 := le_antisymm hC1 (not_lt.1 hC_lt)
    have hAB0 : A = 0 ∧ B = 0 := by
      have h := hABC; rw [hC_eq, add_eq_right, add_eq_zero] at h; exact h
    rcases hAB0 with ⟨rfl, rfl⟩
    subst hC_eq
    rw [halfMeasurePair, integral_prod _ ((memLp_halfSum 0 0 1).integrable one_le_two),
      dbdStopProb_eq_one_of_eq_one rfl, geometricMeasure_one, integral_dirac]
    simp [halfSum]

private lemma variance_halfSum {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) :
    variance halfSum (halfMeasurePair A B C) =
      ((A : ℝ) - B) ^ 2 / C ^ 2 + (1 - C) / C := by
  have hC1 : C ≤ 1 := by rw [← hABC]; exact le_add_self
  by_cases hC_lt : C < 1
  · have hevar := evariance_prod_eq (μ := geometricMeasure (dbdStopProb C))
      (π := Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) (memLp_halfSum A B C)
    change evariance halfSum (halfMeasurePair A B C) = _ at hevar
    have hL2 : MemLp halfSum 2 (halfMeasurePair A B C) := memLp_halfSum A B C
    have hL2_sl : ∀ g : ℕ, MemLp (fun e : ℕ → ℤ ↦ halfSum (g, e)) 2
        (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) := fun g ↦ by
      have heq : (fun e : ℕ → ℤ ↦ halfSum (g, e)) =
          ∑ i ∈ Finset.range g, fun e : ℕ → ℤ ↦ (e i : ℝ) := by
        ext e; simp [halfSum]
      rw [heq]
      exact memLp_finsetSum' (Finset.range g) fun i _ ↦
        (memLp_cast_dbdStepLaw A B C).comp_measurePreserving (measurePreserving_eval_infinitePi _ i)
    have hev_sl : ∀ g : ℕ,
        evariance (fun e : ℕ → ℤ ↦ halfSum (g, e))
          (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) =
          ENNReal.ofReal ((g : ℝ) * (1 - ((A : ℝ) - B) ^ 2 / (1 - C) ^ 2)) := fun g ↦ by
      rw [← ofReal_variance (hL2_sl g), variance_halfSum_slice hABC hC_lt g]
    have hmean_sl : (fun g : ℕ ↦
        ∫ e : ℕ → ℤ, halfSum (g, e) ∂Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) =
        fun g : ℕ ↦ (g : ℝ) * (((A : ℝ) - B) / (1 - C)) :=
      funext fun g ↦ integral_halfSum_slice hABC hC_lt g
    have hvar_m : variance (fun g : ℕ ↦ (g : ℝ) * (((A : ℝ) - B) / (1 - C)))
        (geometricMeasure (dbdStopProb C)) =
        ((1 - (C : ℝ)) / C ^ 2) * (((A : ℝ) - B) / (1 - C)) ^ 2 := by
      rw [variance_mul_const, variance_cast_dbdStopProb hABC]
    have hL2_m : MemLp (fun g : ℕ ↦ (g : ℝ) * (((A : ℝ) - B) / (1 - C))) 2
        (geometricMeasure (dbdStopProb C)) :=
      (memLp_cast_geometricMeasure (dbdStopProb C)).mul_const _
    have hlint1 :
        ∫⁻ g : ℕ, evariance (fun e : ℕ → ℤ ↦ halfSum (g, e))
            (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)
            ∂geometricMeasure (dbdStopProb C) =
          ENNReal.ofReal (((1 - (C : ℝ)) / C) * (1 - ((A : ℝ) - B) ^ 2 / (1 - C) ^ 2)) := by
      simp_rw [hev_sl]
      have hint_g : Integrable (fun g : ℕ ↦ (g : ℝ) * (1 - ((A : ℝ) - B) ^ 2 / (1 - C) ^ 2))
          (geometricMeasure (dbdStopProb C)) :=
        integrable_cast_geometricMeasure.mul_const _
      have hnn : ∀ g : ℕ, 0 ≤ (g : ℝ) * (1 - ((A : ℝ) - B) ^ 2 / (1 - C) ^ 2) := fun g ↦ by
        rw [← variance_halfSum_slice hABC hC_lt g]
        exact variance_nonneg _ _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g (Filter.Eventually.of_forall hnn),
        integral_mul_const, integral_cast_dbdStopProb hABC]
    have hnn1 : 0 ≤ ((1 - (C : ℝ)) / C) * (1 - ((A : ℝ) - B) ^ 2 / (1 - C) ^ 2) := by
      have h1 : 0 ≤ (1 - (C : ℝ)) / C := div_nonneg (sub_nonneg.2 (by exact_mod_cast hC1)) C.2
      have h2 : 0 ≤ 1 - ((A : ℝ) - B) ^ 2 / (1 - C) ^ 2 := by
        rw [← variance_cast_dbdStepLaw hABC hC_lt]; exact variance_nonneg _ _
      exact mul_nonneg h1 h2
    have hnn2 : 0 ≤ ((1 - (C : ℝ)) / C ^ 2) * (((A : ℝ) - B) / (1 - C)) ^ 2 := by
      have h1 : 0 ≤ (1 - (C : ℝ)) / (C : ℝ) ^ 2 :=
        div_nonneg (sub_nonneg.2 (by exact_mod_cast hC1)) (sq_nonneg _)
      exact mul_nonneg h1 (sq_nonneg _)
    rw [← ofReal_variance hL2, hlint1, hmean_sl, ← ofReal_variance hL2_m, hvar_m,
      ← ENNReal.ofReal_add hnn1 hnn2] at hevar
    have heq := (ENNReal.ofReal_eq_ofReal_iff (variance_nonneg _ _) (add_nonneg hnn1 hnn2)).1 hevar
    rw [heq]
    have hne1 : (1 : ℝ) - C ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hC_lt.ne')
    have hneC : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    field_simp
    ring
  · have hC_eq : C = 1 := le_antisymm hC1 (not_lt.1 hC_lt)
    have hAB0 : A = 0 ∧ B = 0 := by
      have h := hABC; rw [hC_eq, add_eq_right, add_eq_zero] at h; exact h
    rcases hAB0 with ⟨rfl, rfl⟩
    subst hC_eq
    have hae0 : halfSum =ᵐ[halfMeasurePair 0 0 1] 0 := by
      have h1 : ∀ᵐ p : ℕ × (ℕ → ℤ) ∂halfMeasurePair 0 0 1, p.1 = 0 := by
        have hs : MeasurableSet {p : ℕ × (ℕ → ℤ) | p.1 = 0} :=
          (measurableSet_singleton 0).preimage measurable_fst
        rw [halfMeasurePair, dbdStopProb_eq_one_of_eq_one rfl, geometricMeasure_one,
          Measure.ae_prod_iff_ae_ae hs]
        simp
      exact h1.mono fun p hp ↦ by simp [halfSum, hp]
    rw [variance_congr hae0, variance_zero]
    simp

/-! ### Cycle-block transfers and Lemma 9 (`\label{diffvar}`) -/

private lemma hasLaw_dbdPlusHalfDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    (A B C : ℝ≥0) (n : ℕ) :
    HasLaw (dbdPlusHalfDisp n) ((halfMeasurePair A B C).map halfSum)
      (dbdRegenMeasure ν₀ A B C) := by
  let projP : DbdCycleBlock → ℕ × (ℕ → ℤ) := fun b ↦ (b.1, b.2.2.1)
  have hm_proj : Measurable projP := measurable_fst.prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hproj_law : (dbdCycleBlockMeasure A B C).map projP = halfMeasurePair A B C := by
    have : IsProbabilityMeasure ((dbdCycleBlockMeasure A B C).map projP) :=
      ⟨by rw [Measure.map_apply hm_proj .univ, preimage_univ, measure_univ]⟩
    symm
    refine Measure.prod_eq fun SA SB hSA hSB ↦ ?_
    rw [Measure.map_apply hm_proj (hSA.prod hSB), dbdCycleBlockMeasure_def, Measure.prod_apply
      ((hSA.prod hSB).preimage hm_proj)]
    have hin : ∀ g : ℕ,
        ((geometricMeasure (dbdStopProb C)).prod
          ((Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C).prod
            (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)))
          (Prod.mk g ⁻¹' (projP ⁻¹' (SA ×ˢ SB))) =
        SA.indicator 1 g * (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) SB := by
      intro g
      by_cases hg : g ∈ SA
      · have hpre : Prod.mk g ⁻¹' (projP ⁻¹' (SA ×ˢ SB)) =
            Set.univ ×ˢ (SB ×ˢ Set.univ) := by
          ext ⟨h, e, f⟩; simp [projP, hg]
        rw [hpre, Measure.prod_prod, measure_univ, one_mul, Measure.prod_prod, measure_univ,
          mul_one, Set.indicator_of_mem hg, Pi.one_apply, one_mul]
      · have hpre : Prod.mk g ⁻¹' (projP ⁻¹' (SA ×ˢ SB)) = ∅ := by
          ext ⟨h, e, f⟩; simp [projP, hg]
        rw [hpre, measure_empty, Set.indicator_of_notMem hg, zero_mul]
    simp_rw [hin]
    exact (lintegral_mul_const _ ((measurable_indicator_const_iff 1).2 hSA)).trans
      (by rw [lintegral_indicator_const hSA, one_mul])
  have hp_law : HasLaw (projP ∘ dbdRegenCycle n) (halfMeasurePair A B C)
      (dbdRegenMeasure ν₀ A B C) := by
    have h1 := (hasLaw_map hm_proj.aemeasurable).comp (hasLaw_dbdRegenCycle ν₀ A B C n)
    rwa [hproj_law] at h1
  have hcomp : dbdPlusHalfDisp n = halfSum ∘ (projP ∘ dbdRegenCycle n) := by
    ext ω; simp [dbdPlusHalfDisp, halfSum, projP, dbdRegenCycle_def]
  rw [hcomp]
  exact (hasLaw_map measurable_halfSum.aemeasurable).comp hp_law

private lemma hasLaw_dbdMinusHalfDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    (A B C : ℝ≥0) (n : ℕ) :
    HasLaw (dbdMinusHalfDisp n) ((halfMeasurePair A B C).map halfSum)
      (dbdRegenMeasure ν₀ A B C) := by
  let projM : DbdCycleBlock → ℕ × (ℕ → ℤ) := fun b ↦ (b.2.1, b.2.2.2)
  have hm_proj : Measurable projM := (measurable_fst.comp measurable_snd).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hproj_law : (dbdCycleBlockMeasure A B C).map projM = halfMeasurePair A B C := by
    have : IsProbabilityMeasure ((dbdCycleBlockMeasure A B C).map projM) :=
      ⟨by rw [Measure.map_apply hm_proj .univ, preimage_univ, measure_univ]⟩
    symm
    refine Measure.prod_eq fun SA SB hSA hSB ↦ ?_
    rw [Measure.map_apply hm_proj (hSA.prod hSB), dbdCycleBlockMeasure_def, Measure.prod_apply
      ((hSA.prod hSB).preimage hm_proj)]
    have hin : ∀ g : ℕ,
        ((geometricMeasure (dbdStopProb C)).prod
          ((Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C).prod
            (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)))
          (Prod.mk g ⁻¹' (projM ⁻¹' (SA ×ˢ SB))) =
        geometricMeasure (dbdStopProb C) SA *
          (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) SB := by
      intro g
      have hpre : Prod.mk g ⁻¹' (projM ⁻¹' (SA ×ˢ SB)) = SA ×ˢ (Set.univ ×ˢ SB) := by
        ext ⟨h, e, f⟩; simp [projM]
      rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
    simp_rw [hin]
    rw [lintegral_const, measure_univ, mul_one]
  have hp_law : HasLaw (projM ∘ dbdRegenCycle n) (halfMeasurePair A B C)
      (dbdRegenMeasure ν₀ A B C) := by
    have h1 := (hasLaw_map hm_proj.aemeasurable).comp (hasLaw_dbdRegenCycle ν₀ A B C n)
    rwa [hproj_law] at h1
  have hcomp : dbdMinusHalfDisp n = halfSum ∘ (projM ∘ dbdRegenCycle n) := by
    ext ω; simp [dbdMinusHalfDisp, halfSum, projM, dbdRegenCycle_def]
  rw [hcomp]
  exact (hasLaw_map measurable_halfSum.aemeasurable).comp hp_law

private lemma indepFun_dbdPlus_dbdMinusHalfDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    (A B C : ℝ≥0) (n : ℕ) :
    IndepFun (dbdPlusHalfDisp n) (dbdMinusHalfDisp n) (dbdRegenMeasure ν₀ A B C) := by
  let projP : DbdCycleBlock → ℕ × (ℕ → ℤ) := fun b ↦ (b.1, b.2.2.1)
  let projM : DbdCycleBlock → ℕ × (ℕ → ℤ) := fun b ↦ (b.2.1, b.2.2.2)
  have hm_projP : Measurable projP := measurable_fst.prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hm_projM : Measurable projM := (measurable_fst.comp measurable_snd).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  let swapB : DbdCycleBlock → (ℕ × (ℕ → ℤ)) × (ℕ × (ℕ → ℤ)) := fun b ↦ (projP b, projM b)
  have hm_swap : Measurable swapB := hm_projP.prodMk hm_projM
  have hswap_map : (dbdCycleBlockMeasure A B C).map swapB =
      (halfMeasurePair A B C).prod (halfMeasurePair A B C) := by
    symm
    refine Measure.prod_eq fun S T hS hT ↦ ?_
    rw [Measure.map_apply hm_swap (hS.prod hT), dbdCycleBlockMeasure_def,
      Measure.prod_apply ((hS.prod hT).preimage hm_swap)]
    let π := Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C
    let μG := geometricMeasure (dbdStopProb C)
    have hin : ∀ g : ℕ,
        (μG.prod (π.prod π)) (Prod.mk g ⁻¹' (swapB ⁻¹' (S ×ˢ T))) =
          π {e : ℕ → ℤ | (g, e) ∈ S} * halfMeasurePair A B C T := by
      intro g
      have hpre' : Prod.mk g ⁻¹' (swapB ⁻¹' (S ×ˢ T)) =
          {q : ℕ × (ℕ → ℤ) × (ℕ → ℤ) | (q.1, q.2.2) ∈ T ∧ (g, q.2.1) ∈ S} := by
        ext ⟨h, e, f⟩; simp [swapB, projP, projM, and_comm]
      rw [hpre']
      have hm_set :
          MeasurableSet {q : ℕ × (ℕ → ℤ) × (ℕ → ℤ) | (q.1, q.2.2) ∈ T ∧ (g, q.2.1) ∈ S} :=
        (hT.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).inter
          (hS.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd)))
      rw [Measure.prod_apply hm_set]
      have hin2 : ∀ h : ℕ,
          (π.prod π)
            (Prod.mk h ⁻¹' {q : ℕ × (ℕ → ℤ) × (ℕ → ℤ) | (q.1, q.2.2) ∈ T ∧ (g, q.2.1) ∈ S}) =
            π {e : ℕ → ℤ | (g, e) ∈ S} * π {f : ℕ → ℤ | (h, f) ∈ T} := fun h ↦ by
        have hbox : Prod.mk h ⁻¹'
            {q : ℕ × (ℕ → ℤ) × (ℕ → ℤ) | (q.1, q.2.2) ∈ T ∧ (g, q.2.1) ∈ S} =
            {e : ℕ → ℤ | (g, e) ∈ S} ×ˢ {f : ℕ → ℤ | (h, f) ∈ T} := by
          ext ⟨e, f⟩
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, and_comm]
        rw [hbox, Measure.prod_prod]
      simp_rw [hin2]
      have hm_fT : Measurable (fun h : ℕ ↦ π {f : ℕ → ℤ | (h, f) ∈ T}) :=
        Measurable.of_discrete
      rw [lintegral_const_mul _ hm_fT, halfMeasurePair, Measure.prod_apply hT]
      rfl
    rw [lintegral_congr hin]
    have hm_fS : Measurable (fun g : ℕ ↦ π {e : ℕ → ℤ | (g, e) ∈ S}) :=
      Measurable.of_discrete
    rw [lintegral_mul_const _ hm_fS, halfMeasurePair, Measure.prod_apply hS]
    rfl
  have hind_block : IndepFun projP projM (dbdCycleBlockMeasure A B C) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hm_projP.aemeasurable hm_projM.aemeasurable]
    have hfst_map : (dbdCycleBlockMeasure A B C).map projP = halfMeasurePair A B C := by
      have h1 := congrArg (Measure.map Prod.fst) hswap_map
      rw [Measure.map_map measurable_fst hm_swap] at h1
      simpa [Function.comp_def, swapB] using h1
    have hsnd_map : (dbdCycleBlockMeasure A B C).map projM = halfMeasurePair A B C := by
      have h1 := congrArg (Measure.map Prod.snd) hswap_map
      rw [Measure.map_map measurable_snd hm_swap] at h1
      simpa [Function.comp_def, swapB] using h1
    rw [hfst_map, hsnd_map]
    exact hswap_map
  have hind_reg : IndepFun (projP ∘ dbdRegenCycle n) (projM ∘ dbdRegenCycle n)
      (dbdRegenMeasure ν₀ A B C) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (hm_projP.comp (measurable_dbdRegenCycle n)).aemeasurable
      (hm_projM.comp (measurable_dbdRegenCycle n)).aemeasurable]
    have h1 : (dbdRegenMeasure ν₀ A B C).map
        (fun ω ↦ ((projP ∘ dbdRegenCycle n) ω, (projM ∘ dbdRegenCycle n) ω)) =
        ((dbdRegenMeasure ν₀ A B C).map (dbdRegenCycle n)).map (fun b ↦ (projP b, projM b)) := by
      rw [Measure.map_map (hm_projP.prodMk hm_projM) (measurable_dbdRegenCycle n)]
      rfl
    have h2 : (dbdRegenMeasure ν₀ A B C).map (projP ∘ dbdRegenCycle n) =
        ((dbdRegenMeasure ν₀ A B C).map (dbdRegenCycle n)).map projP :=
      (Measure.map_map hm_projP (measurable_dbdRegenCycle n)).symm
    have h3 : (dbdRegenMeasure ν₀ A B C).map (projM ∘ dbdRegenCycle n) =
        ((dbdRegenMeasure ν₀ A B C).map (dbdRegenCycle n)).map projM :=
      (Measure.map_map hm_projM (measurable_dbdRegenCycle n)).symm
    rw [h1, h2, h3, (hasLaw_dbdRegenCycle ν₀ A B C n).map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hm_projP.aemeasurable hm_projM.aemeasurable).1
      hind_block
  have hcompP : dbdPlusHalfDisp n = halfSum ∘ (projP ∘ dbdRegenCycle n) := by
    ext ω; simp [dbdPlusHalfDisp, halfSum, projP, dbdRegenCycle_def]
  have hcompM : dbdMinusHalfDisp n = halfSum ∘ (projM ∘ dbdRegenCycle n) := by
    ext ω; simp [dbdMinusHalfDisp, halfSum, projM, dbdRegenCycle_def]
  rw [hcompP, hcompM]
  exact hind_reg.comp measurable_halfSum measurable_halfSum

/-- Square-integrability of the positive half-cycle displacement `dbdPlusHalfDisp n`. -/
theorem memLp_dbdPlusHalfDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) (n : ℕ) :
    MemLp (dbdPlusHalfDisp n) 2 (dbdRegenMeasure ν₀ A B C) := by
  have h1 : MemLp (id : ℝ → ℝ) 2 ((dbdRegenMeasure ν₀ A B C).map (dbdPlusHalfDisp n)) := by
    rw [(hasLaw_dbdPlusHalfDisp ν₀ A B C n).map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_halfSum.aemeasurable).2
      (memLp_halfSum A B C)
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_dbdPlusHalfDisp n).aemeasurable).1 h1

/-- Square-integrability of the negative half-cycle displacement `dbdMinusHalfDisp n`. -/
theorem memLp_dbdMinusHalfDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) (n : ℕ) :
    MemLp (dbdMinusHalfDisp n) 2 (dbdRegenMeasure ν₀ A B C) := by
  have h1 : MemLp (id : ℝ → ℝ) 2 ((dbdRegenMeasure ν₀ A B C).map (dbdMinusHalfDisp n)) := by
    rw [(hasLaw_dbdMinusHalfDisp ν₀ A B C n).map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_halfSum.aemeasurable).2
      (memLp_halfSum A B C)
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_dbdMinusHalfDisp n).aemeasurable).1 h1

/-- Square-integrability of the full-cycle horizontal displacement `dbdCycleDisp n`. -/
theorem memLp_dbdCycleDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) (n : ℕ) :
    MemLp (dbdCycleDisp n) 2 (dbdRegenMeasure ν₀ A B C) :=
  (memLp_dbdPlusHalfDisp ν₀ A B C n).sub (memLp_dbdMinusHalfDisp ν₀ A B C n)

/-- Square-integrability of the real-cast cycle duration `fun ω ↦ (dbdCycleLen n ω : ℝ)`. -/
theorem memLp_cast_dbdCycleLen (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) (n : ℕ) :
    MemLp (fun ω ↦ (dbdCycleLen n ω : ℝ)) 2 (dbdRegenMeasure ν₀ A B C) := by
  have hG : MemLp (fun ω ↦ (dbdRegenG ω n : ℝ)) 2 (dbdRegenMeasure ν₀ A B C) :=
    (memLp_cast_geometricMeasure (dbdStopProb C)).comp_measurePreserving
      ⟨measurable_dbdRegenG n, (hasLaw_dbdRegenG ν₀ A B C n).map_eq⟩
  have hH : MemLp (fun ω ↦ (dbdRegenH ω n : ℝ)) 2 (dbdRegenMeasure ν₀ A B C) :=
    (memLp_cast_geometricMeasure (dbdStopProb C)).comp_measurePreserving
      ⟨measurable_dbdRegenH n, (hasLaw_dbdRegenH ν₀ A B C n).map_eq⟩
  have heq : (fun ω : DbdRegenOmega ↦ (dbdCycleLen n ω : ℝ)) =
      fun ω ↦ (dbdRegenG ω n : ℝ) + (dbdRegenH ω n : ℝ) + 2 := by
    ext ω; simp [dbdCycleLen]
  rw [heq]
  exact (hG.add hH).add (memLp_const 2)

/-- Expected value of the positive half-cycle displacement `dbdPlusHalfDisp n`. -/
theorem integral_dbdPlusHalfDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) (n : ℕ) :
    ∫ ω, dbdPlusHalfDisp n ω ∂dbdRegenMeasure ν₀ A B C = ((A : ℝ) - B) / C := by
  change ∫ ω, id (dbdPlusHalfDisp n ω) ∂dbdRegenMeasure ν₀ A B C = _
  rw [← integral_map (measurable_dbdPlusHalfDisp n).aemeasurable aestronglyMeasurable_id,
    (hasLaw_dbdPlusHalfDisp ν₀ A B C n).map_eq,
    integral_map measurable_halfSum.aemeasurable aestronglyMeasurable_id]
  exact integral_halfSum hABC hC

/-- Expected value of the negative half-cycle displacement `dbdMinusHalfDisp n`. -/
theorem integral_dbdMinusHalfDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) (n : ℕ) :
    ∫ ω, dbdMinusHalfDisp n ω ∂dbdRegenMeasure ν₀ A B C = ((A : ℝ) - B) / C := by
  change ∫ ω, id (dbdMinusHalfDisp n ω) ∂dbdRegenMeasure ν₀ A B C = _
  rw [← integral_map (measurable_dbdMinusHalfDisp n).aemeasurable aestronglyMeasurable_id,
    (hasLaw_dbdMinusHalfDisp ν₀ A B C n).map_eq,
    integral_map measurable_halfSum.aemeasurable aestronglyMeasurable_id]
  exact integral_halfSum hABC hC

/-- **Equation `\eqref{varpiece}`** of Roberts and Rosenthal (`arXiv:2501.16506`):
variance of a single geometric excursion displacement equals `(A - B)^2 / C^2 + (1 - C) / C`. -/
theorem variance_dbdPlusHalfDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) (n : ℕ) :
    variance (dbdPlusHalfDisp n) (dbdRegenMeasure ν₀ A B C) =
      ((A : ℝ) - B) ^ 2 / C ^ 2 + (1 - C) / C := by
  have hlaw := hasLaw_dbdPlusHalfDisp ν₀ A B C n
  rw [← variance_id_map hlaw.aemeasurable, hlaw.map_eq,
    variance_id_map measurable_halfSum.aemeasurable]
  exact variance_halfSum hABC hC

/-- Variance of the negative half-cycle displacement `dbdMinusHalfDisp n`. -/
theorem variance_dbdMinusHalfDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) (n : ℕ) :
    variance (dbdMinusHalfDisp n) (dbdRegenMeasure ν₀ A B C) =
      ((A : ℝ) - B) ^ 2 / C ^ 2 + (1 - C) / C := by
  have hlaw := hasLaw_dbdMinusHalfDisp ν₀ A B C n
  rw [← variance_id_map hlaw.aemeasurable, hlaw.map_eq,
    variance_id_map measurable_halfSum.aemeasurable]
  exact variance_halfSum hABC hC

/-- **Lemma 9 (`\label{diffvar}`) (i)**: expected duration of each regenerative cycle equals
`2 / C`. -/
theorem integral_dbdCycleLen (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) (n : ℕ) :
    ∫ ω, (dbdCycleLen n ω : ℝ) ∂dbdRegenMeasure ν₀ A B C = 2 / (C : ℝ) := by
  have hmG : MeasurePreserving (fun ω ↦ dbdRegenG ω n) (dbdRegenMeasure ν₀ A B C)
      (geometricMeasure (dbdStopProb C)) :=
    ⟨measurable_dbdRegenG n, (hasLaw_dbdRegenG ν₀ A B C n).map_eq⟩
  have hmH : MeasurePreserving (fun ω ↦ dbdRegenH ω n) (dbdRegenMeasure ν₀ A B C)
      (geometricMeasure (dbdStopProb C)) :=
    ⟨measurable_dbdRegenH n, (hasLaw_dbdRegenH ν₀ A B C n).map_eq⟩
  have hintG : Integrable (fun ω ↦ (dbdRegenG ω n : ℝ)) (dbdRegenMeasure ν₀ A B C) :=
    ((memLp_cast_geometricMeasure (dbdStopProb C)).comp_measurePreserving hmG).integrable one_le_two
  have hintH : Integrable (fun ω ↦ (dbdRegenH ω n : ℝ)) (dbdRegenMeasure ν₀ A B C) :=
    ((memLp_cast_geometricMeasure (dbdStopProb C)).comp_measurePreserving hmH).integrable one_le_two
  have heq : (fun ω : DbdRegenOmega ↦ (dbdCycleLen n ω : ℝ)) =
      fun ω ↦ ((dbdRegenG ω n : ℝ) + (dbdRegenH ω n : ℝ)) + 2 := by
    ext ω; simp [dbdCycleLen]
  rw [heq,
    integral_add (f := fun ω ↦ (dbdRegenG ω n : ℝ) + (dbdRegenH ω n : ℝ))
      (g := fun _ ↦ (2 : ℝ)) (hintG.add hintH) (integrable_const 2),
    integral_add hintG hintH,
    ← integral_map (measurable_dbdRegenG n).aemeasurable
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable,
    ← integral_map (measurable_dbdRegenH n).aemeasurable
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable,
    (hasLaw_dbdRegenG ν₀ A B C n).map_eq, (hasLaw_dbdRegenH ν₀ A B C n).map_eq,
    integral_cast_dbdStopProb hABC, integral_const, probReal_univ, one_smul]
  have hC_ne : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  field_simp
  ring

/-- **Lemma 9 (`\label{diffvar}`) (ii)**: expected horizontal displacement over each regenerative
cycle equals `0`. -/
theorem integral_dbdCycleDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) (n : ℕ) :
    ∫ ω, dbdCycleDisp n ω ∂dbdRegenMeasure ν₀ A B C = 0 := by
  simp only [dbdCycleDisp]
  rw [integral_sub ((memLp_dbdPlusHalfDisp ν₀ A B C n).integrable one_le_two)
      ((memLp_dbdMinusHalfDisp ν₀ A B C n).integrable one_le_two),
    integral_dbdPlusHalfDisp ν₀ hABC hC n, integral_dbdMinusHalfDisp ν₀ hABC hC n, sub_self]

/-- **Lemma 9 (`\label{diffvar}`) (iii)**: variance of the horizontal displacement over each
regenerative cycle equals `2 * ((A - B)^2 / C^2) + 2 * ((1 - C) / C)`. -/
theorem variance_dbdCycleDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) (n : ℕ) :
    variance (dbdCycleDisp n) (dbdRegenMeasure ν₀ A B C) =
      2 * (((A : ℝ) - B) ^ 2 / C ^ 2) + 2 * ((1 - C) / C) := by
  have heq : dbdCycleDisp n = fun ω ↦ dbdPlusHalfDisp n ω + (-dbdMinusHalfDisp n) ω := by
    ext ω; simp [dbdCycleDisp, sub_eq_add_neg]
  rw [heq,
    ((indepFun_dbdPlus_dbdMinusHalfDisp ν₀ A B C n).comp measurable_id
      measurable_neg).variance_fun_add
      (memLp_dbdPlusHalfDisp ν₀ A B C n) (memLp_dbdMinusHalfDisp ν₀ A B C n).neg,
    variance_neg, variance_dbdPlusHalfDisp ν₀ hABC hC n, variance_dbdMinusHalfDisp ν₀ hABC hC n]
  ring

/-- Ratio identity connecting cycle variance and mean cycle duration to `dbdVolatility A B C`. -/
theorem variance_dbdCycleDisp_div_integral_dbdCycleLen (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) (n : ℕ) :
    variance (dbdCycleDisp n) (dbdRegenMeasure ν₀ A B C) /
        (∫ ω, (dbdCycleLen n ω : ℝ) ∂dbdRegenMeasure ν₀ A B C) =
      dbdVolatility A B C := by
  rw [variance_dbdCycleDisp ν₀ hABC hC n, integral_dbdCycleLen ν₀ hABC hC n, dbdVolatility_apply]
  have h1 : (1 : ℝ) - C = (A : ℝ) + B := by
    have h : (A : ℝ) + B + C = 1 := by exact_mod_cast hABC
    linarith
  have hC_ne : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [h1]
  field_simp

end Papers.arxiv_2501_16506

end
