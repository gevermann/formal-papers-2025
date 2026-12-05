module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svante Janson, "A note on Pólya urns: the
   winner may lead all the time", arXiv:2506.14859v1, https://arxiv.org/abs/2506.14859v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Renewal.Count

import PaperLib.Probability.Martingale.VanRyzin
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Pure-birth Yule-type exponential growth process

This file builds the single-colour continuous-time pure-birth process with initial population
`a > 0` and birth increment `d > 0` (waiting time `ξ_r / (a + r d)` after `r` births, where
`(ξ_r)` are i.i.d. unit exponentials on `ℕ → ℝ`), establishes its almost-sure exponential growth
`exp (-d * t) * (a + d * N_t) → Y > 0` via the $L^2$ martingale-noise series and Euler–Mascheroni
harmonic asymptotics, proves that `Y` has arbitrary upper- and lower-tail positivity on `(0, ∞)`
(arbitrarily small and arbitrarily large values both have positive probability), and proves that
positive-index arrival times are atomless.

## Main declarations

* `Papers.«arxiv-2506.14859».pbProb` — product law of i.i.d. `Exp(1)` clocks on `ℕ → ℝ`.
* `Papers.«arxiv-2506.14859».pbWait`, `Papers.«arxiv-2506.14859».pbArrival`,
  `Papers.«arxiv-2506.14859».pbCount` — inter-jump times, arrival times, and jump-count process.
* `Papers.«arxiv-2506.14859».pbLimit`, `Papers.«arxiv-2506.14859».ae_tendsto_pbCount` — positive
  limiting random variable `Y` and almost-sure exponential growth asymptotic.
* `Papers.«arxiv-2506.14859».pbProb_lt_pbLimit_pos`,
  `Papers.«arxiv-2506.14859».pbProb_pbLimit_lt_pos` — upper- and lower-tail positivity on `(0, ∞)`.
* `Papers.«arxiv-2506.14859».nullSingletonClass_map_pbArrival_succ` — atomlessness of
  positive-index arrival times.

## Source correspondence

* Continuous-time branching asymptotics `(1)–(2)` and tail positivity of `Y_b, Y_w` in the
  proof of the main theorem of `sjN17.tex`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_14859

/-! ### Canonical i.i.d. `Exp(1)` probability space and waiting times -/

/-- Canonical probability law on `ℕ → ℝ` making the coordinates i.i.d. `Exp(1)`. -/
@[expose] noncomputable def pbProb : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

theorem pbProb_def : pbProb = Measure.infinitePi fun _ : ℕ ↦ expMeasure 1 := rfl

private instance instIsProbabilityMeasure_expOne : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-- `pbProb` is a probability measure. -/
instance instIsProbabilityMeasure_pbProb : IsProbabilityMeasure pbProb := by
  rw [pbProb_def]
  infer_instance

/-- Coordinates on `(ℕ → ℝ, pbProb)` have law `expMeasure 1`. -/
theorem hasLaw_eval_pbProb (r : ℕ) : HasLaw (fun ω : ℕ → ℝ ↦ ω r) (expMeasure 1) pbProb :=
  ⟨(measurable_pi_apply r).aemeasurable, by rw [pbProb_def, Measure.infinitePi_map_eval]⟩

/-- Coordinates on `(ℕ → ℝ, pbProb)` are mutually independent. -/
theorem iIndepFun_eval_pbProb : iIndepFun (fun r (ω : ℕ → ℝ) ↦ ω r) pbProb := by
  rw [pbProb_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Almost surely under `pbProb`, every exponential clock coordinate is strictly positive. -/
theorem ae_pos_eval_pbProb : ∀ᵐ ω ∂pbProb, ∀ r : ℕ, 0 < ω r := by
  rw [ae_all_iff]
  intro r
  exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_eval_pbProb r)

/-- Waiting time between the `r`-th and `(r + 1)`-st jump in a pure-birth process with initial
count `a` and birth increment `d`. -/
@[expose] noncomputable def pbWait (a d : ℝ) (r : ℕ) (ω : ℕ → ℝ) : ℝ≥0 :=
  Real.toNNReal (ω r / (a + r * d))

theorem pbWait_def (a d : ℝ) (r : ℕ) (ω : ℕ → ℝ) :
    pbWait a d r ω = Real.toNNReal (ω r / (a + r * d)) := rfl

/-- `pbWait a d r` is measurable. -/
@[fun_prop]
theorem measurable_pbWait (a d : ℝ) (r : ℕ) : Measurable (pbWait a d r) := by
  have h : pbWait a d r = fun ω ↦ Real.toNNReal (ω r / (a + (r : ℝ) * d)) :=
    funext (pbWait_def a d r)
  rw [h]
  exact measurable_real_toNNReal.comp ((measurable_pi_apply r).div_const _)

/-- Real coercion of `pbWait` when `0 < a`, `0 < d`, and `0 ≤ ω r`. -/
theorem coe_pbWait_of_nonneg {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (r : ℕ) {ω : ℕ → ℝ}
    (hω : 0 ≤ ω r) : (pbWait a d r ω : ℝ) = ω r / (a + r * d) := by
  have hden : 0 < a + r * d := by positivity
  rw [pbWait_def, Real.coe_toNNReal _ (div_nonneg hω hden.le)]

/-- The `k`-th jump time of the pure-birth process (`k = 0` gives `0`). -/
@[expose] noncomputable def pbArrival (a d : ℝ) (k : ℕ) (ω : ℕ → ℝ) : ℝ≥0 :=
  TauCeti.Probability.arrival (pbWait a d) k ω

theorem pbArrival_def (a d : ℝ) (k : ℕ) (ω : ℕ → ℝ) :
    pbArrival a d k ω = TauCeti.Probability.arrival (pbWait a d) k ω := rfl

@[simp]
theorem pbArrival_zero (a d : ℝ) (ω : ℕ → ℝ) : pbArrival a d 0 ω = 0 := by
  rw [pbArrival_def, TauCeti.Probability.arrival_zero]

/-- Recurrence relation for `pbArrival (k + 1)` in terms of `pbArrival k` and `pbWait k`. -/
theorem pbArrival_succ (a d : ℝ) (k : ℕ) (ω : ℕ → ℝ) :
    pbArrival a d (k + 1) ω = pbArrival a d k ω + pbWait a d k ω := by
  rw [pbArrival_def, TauCeti.Probability.arrival_succ, pbArrival_def]

/-- Arrival times `pbArrival a d · ω` are strictly increasing when `0 < a`, `0 < d`, and all
clocks `ω r` are strictly positive. -/
theorem strictMono_pbArrival {a d : ℝ} (ha : 0 < a) (hd : 0 < d) {ω : ℕ → ℝ}
    (hpos : ∀ r, 0 < ω r) : StrictMono fun k ↦ pbArrival a d k ω := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [pbArrival_succ]
  have hwpos : 0 < pbWait a d k ω := by
    rw [← NNReal.coe_pos, coe_pbWait_of_nonneg ha hd k (hpos k).le]
    exact div_pos (hpos k) (by positivity)
  exact lt_add_of_pos_right _ hwpos

/-- `pbArrival a d k` is measurable. -/
@[fun_prop]
theorem measurable_pbArrival (a d : ℝ) (k : ℕ) : Measurable (pbArrival a d k) := by
  simpa only [funext (pbArrival_def a d k)] using
    TauCeti.Probability.measurable_arrival (measurable_pbWait a d) k

/-- Number of pure-birth jumps in `[0, t]` (for `t : ℝ≥0`). -/
@[expose] noncomputable def pbCount (a d : ℝ) (t : ℝ≥0) (ω : ℕ → ℝ) : ℕ :=
  TauCeti.Probability.renewalCountNat (pbWait a d) t ω

theorem pbCount_def (a d : ℝ) (t : ℝ≥0) (ω : ℕ → ℝ) :
    pbCount a d t ω = TauCeti.Probability.renewalCountNat (pbWait a d) t ω := rfl

/-- `pbCount a d t` is measurable. -/
@[fun_prop]
theorem measurable_pbCount (a d : ℝ) (t : ℝ≥0) : Measurable (pbCount a d t) := by
  simpa only [funext (pbCount_def a d t)] using
    TauCeti.Probability.measurable_renewalCountNat (measurable_pbWait a d) t

/-- `t ↦ pbCount a d t ω` is monotone nondecreasing. -/
theorem monotone_pbCount (a d : ℝ) (ω : ℕ → ℝ) : Monotone fun t ↦ pbCount a d t ω := by
  simpa only [pbCount_def] using TauCeti.Probability.monotone_renewalCountNat (pbWait a d) ω

@[simp]
theorem pbCount_zero_of_strictMono {a d : ℝ} (ha : 0 < a) (hd : 0 < d) {ω : ℕ → ℝ}
    (hpos : ∀ r, 0 < ω r) (hnonexp : Tendsto (fun k ↦ pbArrival a d k ω) atTop atTop) :
    pbCount a d 0 ω = 0 := by
  rw [pbCount_def, TauCeti.Probability.renewalCountNat_eq_iff hnonexp]
  refine ⟨by simp, ?_⟩
  have h1 : pbArrival a d 0 ω < pbArrival a d 1 ω := strictMono_pbArrival ha hd hpos Nat.zero_lt_one
  simpa [pbArrival_def] using h1

/-! ### Atomlessness of positive-index arrival times -/

private lemma nullSingletonClass_pbWait_zero {a d : ℝ} (ha : 0 < a) :
    NullSingletonClass (pbProb.map fun ω ↦ (pbWait a d 0 ω : ℝ)) := by
  refine ⟨fun y ↦ ?_⟩
  have hm : Measurable (fun ω : ℕ → ℝ ↦ (pbWait a d 0 ω : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pbWait a d 0)
  rw [Measure.map_apply hm (measurableSet_singleton y)]
  by_cases hy : y < 0
  · have hpre : (fun ω : ℕ → ℝ ↦ (pbWait a d 0 ω : ℝ)) ⁻¹' {y} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      have h0 : 0 ≤ (pbWait a d 0 ω : ℝ) := NNReal.coe_nonneg _
      linarith
    rw [hpre, measure_empty]
  · have hpre_sub : (fun ω : ℕ → ℝ ↦ (pbWait a d 0 ω : ℝ)) ⁻¹' {y} ⊆
        {ω : ℕ → ℝ | ω 0 ≤ 0} ∪ {ω : ℕ → ℝ | ω 0 = a * y} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      by_cases hneg : ω 0 ≤ 0
      · exact Or.inl hneg
      · right
        have hpos : 0 ≤ ω 0 := le_of_lt (not_le.1 hneg)
        rw [pbWait_def] at hω
        simp only [Nat.cast_zero, zero_mul, add_zero] at hω
        rw [Real.coe_toNNReal _ (div_nonneg hpos ha.le)] at hω
        calc ω 0 = a * (ω 0 / a) := by field_simp [ha.ne']
          _ = a * y := by rw [hω]
    refine measure_mono_null hpre_sub (measure_union_null ?_ ?_)
    · refine measure_mono_null (fun ω (hω : ω 0 ≤ 0) ↦ ?_)
        (ae_iff.1 (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_eval_pbProb 0)))
      exact not_lt.2 hω
    · have hev : (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' {a * y} = {ω : ℕ → ℝ | ω 0 = a * y} := rfl
      rw [← hev, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
        (hasLaw_eval_pbProb 0).map_eq]
      exact measure_singleton (a * y)

/-- Every positive-index arrival time has a continuous (atomless) distribution. -/
theorem nullSingletonClass_map_pbArrival_succ {a d : ℝ} (ha : 0 < a) (k : ℕ) :
    NullSingletonClass (pbProb.map (pbArrival a d (k + 1))) := by
  refine ⟨fun t ↦ ?_⟩
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun r ω ↦ ω r
  let U : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ r ∈ Finset.Ico 1 (k + 1), (pbWait a d r ω : ℝ)
  let V : (ℕ → ℝ) → ℝ := fun ω ↦ (pbWait a d 0 ω : ℝ)
  have hUm : Measurable[TauCeti.Probability.blockSigma Z (Set.Ici 1)] U := by
    refine Finset.measurable_sum _ fun r hr ↦ ?_
    have hr1 : r ∈ Set.Ici 1 := (Finset.mem_Ico.1 hr).1
    have hcoord := TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) hr1
    exact measurable_subtype_coe.comp
      (measurable_real_toNNReal.comp (hcoord.div_const (a + r * d)))
  have hVm : Measurable[TauCeti.Probability.blockSigma Z {0}] V := by
    have hcoord := TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton 0)
    exact measurable_subtype_coe.comp
      (measurable_real_toNNReal.comp (hcoord.div_const (a + (0 : ℕ) * d)))
  have hdisj : Disjoint (Set.Ici (1 : ℕ)) {0} := by
    rw [Set.disjoint_singleton_right]
    simp
  have hind_UV : IndepFun U V pbProb := by
    refine TauCeti.Probability.indepFun_of_measurable_blockSigma ?_
      (fun r _ ↦ measurable_pi_apply r) hdisj hUm hVm
    exact iIndepFun_eval_pbProb.precomp Subtype.val_injective
  have hUm' : Measurable U := hUm.mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦
    measurable_pi_apply _) le_rfl
  have hVm' : Measurable V := hVm.mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦
    measurable_pi_apply _) le_rfl
  have hsplit : ∀ ω : ℕ → ℝ, pbArrival a d (k + 1) ω = t ↔ V ω = (t : ℝ) - U ω := fun ω ↦ by
    have hsum : (pbArrival a d (k + 1) ω : ℝ) = V ω + U ω := by
      rw [pbArrival_def, TauCeti.Probability.arrival_def, NNReal.coe_sum, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
    rw [← NNReal.coe_inj, hsum]
    exact eq_sub_iff_add_eq.symm
  have hpre : pbArrival a d (k + 1) ⁻¹' {t} =
      (fun ω ↦ (U ω, V ω)) ⁻¹' {z : ℝ × ℝ | z.2 = (t : ℝ) - z.1} := by
    ext ω
    simp [hsplit ω]
  let _ : NullSingletonClass (pbProb.map V) := nullSingletonClass_pbWait_zero ha
  have hm_eq : MeasurableSet {z : ℝ × ℝ | z.2 = (t : ℝ) - z.1} :=
    measurableSet_eq_fun measurable_snd (measurable_const.sub measurable_fst)
  rw [Measure.map_apply (measurable_pbArrival a d (k + 1)) (measurableSet_singleton t), hpre,
    ← Measure.map_apply (hUm'.prodMk hVm') hm_eq,
    hind_UV.map_prod_eq_prod_map_map hUm'.aemeasurable hVm'.aemeasurable]
  exact Measure.prod_graph_eq_zero (measurable_const.sub measurable_id)

/-! ### Martingale-noise series and deterministic harmonic asymptotics -/

private noncomputable def pbFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq n := TauCeti.Probability.blockSigma (fun r (ω : ℕ → ℝ) ↦ ω r) (Set.Iio n)
  mono' _ _ hij := TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hij)
  le' _ := TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _

private lemma memLp_eval_pbProb (r : ℕ) : MemLp (fun ω : ℕ → ℝ ↦ ω r) 2 pbProb := by
  have hm := TauCeti.Probability.memLp_id_expMeasure zero_lt_one
  rw [← (hasLaw_eval_pbProb r).map_eq] at hm
  exact (memLp_map_measure_iff hm.aestronglyMeasurable (measurable_pi_apply r).aemeasurable).1 hm

private lemma memLp_eval_sub_one_pbProb (r : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω r - 1) 2 pbProb :=
  (memLp_eval_pbProb r).sub (memLp_const 1)

private lemma integral_eval_pbProb (r : ℕ) : ∫ ω : ℕ → ℝ, ω r ∂pbProb = 1 := by
  calc ∫ ω : ℕ → ℝ, ω r ∂pbProb
      = ∫ x : ℝ, x ∂(pbProb.map fun ω ↦ ω r) :=
        (integral_map (φ := fun ω : ℕ → ℝ ↦ ω r) (f := fun x : ℝ ↦ x)
          (measurable_pi_apply r).aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = ∫ x : ℝ, x ∂(expMeasure 1) := by rw [(hasLaw_eval_pbProb r).map_eq]
    _ = 1 := (TauCeti.Probability.integral_id_expMeasure zero_lt_one).trans inv_one

private lemma integral_eval_sub_one_sq_pbProb (r : ℕ) :
    ∫ ω : ℕ → ℝ, (ω r - 1) ^ 2 ∂pbProb = 1 := by
  have hvar : Var[id; expMeasure 1] = 1 := by simp
  have hmean : ∫ x : ℝ, x ∂(expMeasure 1) = 1 := by simp
  calc ∫ ω : ℕ → ℝ, (ω r - 1) ^ 2 ∂pbProb
      = ∫ x : ℝ, (x - 1) ^ 2 ∂(pbProb.map fun ω ↦ ω r) :=
        (integral_map (φ := fun ω : ℕ → ℝ ↦ ω r) (f := fun x : ℝ ↦ (x - 1) ^ 2)
          (measurable_pi_apply r).aemeasurable
          ((measurable_id.sub_const (1 : ℝ)).pow_const 2).aestronglyMeasurable).symm
    _ = ∫ x : ℝ, (x - 1) ^ 2 ∂(expMeasure 1) := by rw [(hasLaw_eval_pbProb r).map_eq]
    _ = Var[id; expMeasure 1] := by
        rw [variance_eq_integral (TauCeti.Probability.memLp_id_expMeasure zero_lt_one).aemeasurable]
        simp [hmean]
    _ = 1 := hvar

private lemma isMartingaleDifference_eval_sub_one :
    IsMartingaleDifference (fun r (ω : ℕ → ℝ) ↦ ω r - 1) pbFiltration pbProb := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ (memLp_eval_sub_one_pbProb n).integrable one_le_two, fun n ↦ ?_⟩
  · have hmeas : Measurable[pbFiltration (n + 1)] (fun ω : ℕ → ℝ ↦ ω n - 1) :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun r (ω : ℕ → ℝ) ↦ ω r)
        (Set.mem_Iio.2 (Nat.lt_succ_self n))).sub_const 1
    exact hmeas.stronglyMeasurable
  · have hind_blocks : Indep
        (TauCeti.Probability.blockSigma (fun r (ω : ℕ → ℝ) ↦ ω r) {n})
        (pbFiltration n) pbProb :=
      TauCeti.Probability.indep_blockSigma_of_disjoint iIndepFun_eval_pbProb
        (fun r ↦ measurable_pi_apply r) (Set.disjoint_singleton_left.2 Set.self_notMem_Iio)
    have hle : MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω n - 1) inferInstance ≤
        TauCeti.Probability.blockSigma (fun r (ω : ℕ → ℝ) ↦ ω r) {n} :=
      ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun r (ω : ℕ → ℝ) ↦ ω r)
        (Set.mem_singleton n)).sub_const 1).comap_le
    have hind_d : Indep (MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω n - 1) inferInstance)
        (pbFiltration n) pbProb :=
      indep_of_indep_of_le_left hind_blocks hle
    have hint : ∫ ω : ℕ → ℝ, (ω n - 1) ∂pbProb = 0 := by
      rw [integral_sub ((memLp_eval_pbProb n).integrable one_le_two) (integrable_const 1),
        integral_eval_pbProb, integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
    have hce := condExp_indep_eq ((measurable_pi_apply n).sub_const 1).comap_le
      (pbFiltration.le n) (Measurable.of_comap_le le_rfl).stronglyMeasurable hind_d
    filter_upwards [hce] with ω hω
    rw [hω, hint]
    rfl

private lemma summable_inv_add_mul_sq {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    Summable fun r : ℕ ↦ (a + r * d)⁻¹ ^ 2 := by
  have hcmp : ∀ r : ℕ, 1 ≤ r → ‖(a + r * d)⁻¹ ^ 2‖ ≤ (d ^ 2)⁻¹ * (1 / (r : ℝ) ^ 2) := fun r hr ↦ by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have hle : r * d ≤ a + r * d := le_add_of_nonneg_left ha.le
    rw [Real.norm_of_nonneg (sq_nonneg _), inv_pow]
    have h1 : (a + r * d) ^ 2 ≥ (r * d) ^ 2 := by gcongr
    have h2 : ((a + r * d) ^ 2)⁻¹ ≤ ((r * d) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) h1
    refine h2.trans_eq ?_
    ring
  exact Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (d ^ 2)⁻¹)
    (Nat.cofinite_eq_atTop ▸ eventually_atTop.2 ⟨1, hcmp⟩)

/-- Deterministic partial sum `∑ r ∈ range k, (a + r * d)⁻¹`. -/
@[expose] noncomputable def pbHarmSum (a d : ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range k, (a + r * d)⁻¹

theorem pbHarmSum_def (a d : ℝ) (k : ℕ) :
    pbHarmSum a d k = ∑ r ∈ Finset.range k, (a + r * d)⁻¹ := rfl

private noncomputable def pbHarmDiff (a d : ℝ) (r : ℕ) : ℝ :=
  (a + r * d)⁻¹ - d⁻¹ * ((r : ℝ) + 1)⁻¹

private lemma summable_pbHarmDiff {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    Summable (pbHarmDiff a d) := by
  have hbd : ∀ r : ℕ, 1 ≤ r → ‖pbHarmDiff a d r‖ ≤ (|d - a| / d ^ 2) * (1 / (r : ℝ) ^ 2) := by
    intro r hr
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have h1 : 0 < a + r * d := by positivity
    have h2 : 0 < (r : ℝ) + 1 := by positivity
    have hid : pbHarmDiff a d r = (d - a) / (d * ((r : ℝ) + 1) * (a + r * d)) := by
      rw [pbHarmDiff]
      field_simp [ha.ne', hd.ne', h1.ne', h2.ne']
      ring
    rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (mul_pos hd h2) h1)]
    have hden : d ^ 2 * (r : ℝ) ^ 2 ≤ d * ((r : ℝ) + 1) * (a + r * d) := by
      have hr1 : (r : ℝ) ≤ (r : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have hr2 : r * d ≤ a + r * d := le_add_of_nonneg_left ha.le
      calc d ^ 2 * (r : ℝ) ^ 2 = d * (r : ℝ) * (r * d) := by ring
        _ ≤ d * ((r : ℝ) + 1) * (a + r * d) := by gcongr
    have hdiv : |d - a| / (d * ((r : ℝ) + 1) * (a + r * d)) ≤ |d - a| / (d ^ 2 * (r : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    refine hdiv.trans_eq ?_
    ring
  exact Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (|d - a| / d ^ 2))
    (Nat.cofinite_eq_atTop ▸ eventually_atTop.2 ⟨1, hbd⟩)

/-- Euler-shifted constant `lim_{k → ∞} (∑_{r < k} (a + r d)⁻¹ - d⁻¹ log k)`. -/
noncomputable def pbConst (a d : ℝ) : ℝ :=
  (∑' r : ℕ, pbHarmDiff a d r) + d⁻¹ * Real.eulerMascheroniConstant

/-- Harmonic asymptotic `∑_{r < k} (a + r d)⁻¹ - d⁻¹ log k → pbConst a d`. -/
theorem tendsto_pbHarmSum_sub_log {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun k : ℕ ↦ pbHarmSum a d k - d⁻¹ * Real.log k) atTop (𝓝 (pbConst a d)) := by
  have hsum_harm : ∀ k : ℕ, ∑ r ∈ Finset.range k, ((r : ℝ) + 1)⁻¹ = (harmonic k : ℝ) := by
    intro k
    induction k with
    | zero => simp [harmonic_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      push_cast
      rfl
  have hid : ∀ k : ℕ, pbHarmSum a d k - d⁻¹ * Real.log k =
      (∑ r ∈ Finset.range k, pbHarmDiff a d r) + d⁻¹ * ((harmonic k : ℝ) - Real.log k) := by
    intro k
    rw [pbHarmSum_def]
    simp_rw [pbHarmDiff, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_harm]
    ring
  simp_rw [hid]
  unfold pbConst
  exact (summable_pbHarmDiff ha hd).hasSum.tendsto_sum_nat.add
    (Real.tendsto_harmonic_sub_log.const_mul d⁻¹)

/-- Divergence of `pbHarmSum a d k → ∞` as `k → ∞`. -/
theorem tendsto_pbHarmSum_atTop {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun k : ℕ ↦ pbHarmSum a d k) atTop atTop := by
  have hlog : Tendsto (fun k : ℕ ↦ d⁻¹ * Real.log k) atTop atTop :=
    Tendsto.const_mul_atTop (inv_pos.2 hd)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum : Tendsto (fun k : ℕ ↦ (pbHarmSum a d k - d⁻¹ * Real.log k) + d⁻¹ * Real.log k)
      atTop atTop :=
    Tendsto.add_atTop (tendsto_pbHarmSum_sub_log ha hd) hlog
  simpa using hsum

/-- Martingale noise partial sum `∑_{r < k} (ω r - 1) / (a + r d)`. -/
@[expose] noncomputable def pbNoiseSum (a d : ℝ) (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range k, (ω r - 1) / (a + r * d)

theorem pbNoiseSum_def (a d : ℝ) (k : ℕ) (ω : ℕ → ℝ) :
    pbNoiseSum a d k ω = ∑ r ∈ Finset.range k, (ω r - 1) / (a + r * d) := rfl

private lemma pbNoiseSum_eq_weightedNoiseSum (a d : ℝ) (k : ℕ) (ω : ℕ → ℝ) :
    pbNoiseSum a d k ω =
      weightedNoiseSum (fun r _ ↦ (a + r * d)⁻¹) (fun r ω' ↦ ω' r - 1) k ω := by
  simp only [pbNoiseSum_def, weightedNoiseSum_def, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma exists_pbNoiseLimit_spec {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∃ S : (ℕ → ℝ) → ℝ, MemLp S 2 pbProb ∧
      Tendsto (fun n ↦ eLpNorm (pbNoiseSum a d n - S) 2 pbProb) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂pbProb, Tendsto (fun n ↦ pbNoiseSum a d n ω) atTop (𝓝 (S ω)) := by
  have hw_L2 : ∀ n : ℕ, MemLp (fun ω : ℕ → ℝ ↦ (a + n * d)⁻¹ • (ω n - 1)) 2 pbProb :=
    fun n ↦ (memLp_eval_sub_one_pbProb n).const_smul (a + n * d)⁻¹
  have hsum : Summable fun n : ℕ ↦
      ∫ ω : ℕ → ℝ, ((a + n * d)⁻¹) ^ 2 * ‖ω n - 1‖ ^ 2 ∂pbProb := by
    have heq : ∀ n : ℕ, (∫ ω : ℕ → ℝ, ((a + n * d)⁻¹) ^ 2 * ‖ω n - 1‖ ^ 2 ∂pbProb) =
        (a + n * d)⁻¹ ^ 2 := fun n ↦ by
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [integral_const_mul, integral_eval_sub_one_sq_pbProb, mul_one]
    simp_rw [heq]
    exact summable_inv_add_mul_sq ha hd
  obtain ⟨S, hS_L2, hS_lp, hS_ae⟩ :=
    isMartingaleDifference_eval_sub_one.exists_memLp_two_and_ae_tendsto_weightedNoiseSum
      (fun _ ↦ stronglyMeasurable_const) hw_L2 hsum
  refine ⟨S, hS_L2, ?_, ?_⟩
  · refine hS_lp.congr fun n ↦ ?_
    congr 1
    ext ω
    simp [pbNoiseSum_eq_weightedNoiseSum]
  · filter_upwards [hS_ae] with ω hω
    simpa only [← pbNoiseSum_eq_weightedNoiseSum] using hω

/-- Measurable almost-sure limit of the martingale-noise series `∑ (ω r - 1) / (a + r d)`. -/
noncomputable def pbNoiseLimit (a d : ℝ) (ω : ℕ → ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if h : 0 < a ∧ 0 < d then
    (exists_pbNoiseLimit_spec h.1 h.2).choose_spec.1.aestronglyMeasurable.mk
      (exists_pbNoiseLimit_spec h.1 h.2).choose ω
  else 0

/-- `pbNoiseLimit a d` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_pbNoiseLimit (a d : ℝ) : Measurable (pbNoiseLimit a d) := by
  classical
  by_cases h : 0 < a ∧ 0 < d
  · have hsm : StronglyMeasurable
        ((exists_pbNoiseLimit_spec h.1 h.2).choose_spec.1.aestronglyMeasurable.mk
          (exists_pbNoiseLimit_spec h.1 h.2).choose) :=
      (exists_pbNoiseLimit_spec h.1 h.2).choose_spec.1.aestronglyMeasurable.stronglyMeasurable_mk
    have heq : pbNoiseLimit a d =
        (exists_pbNoiseLimit_spec h.1 h.2).choose_spec.1.aestronglyMeasurable.mk
          (exists_pbNoiseLimit_spec h.1 h.2).choose := by
      ext ω
      simp [pbNoiseLimit, h]
    rw [heq]
    exact hsm.measurable
  · have heq : pbNoiseLimit a d = fun _ ↦ 0 := by
      ext ω
      simp [pbNoiseLimit, h]
    rw [heq]
    exact measurable_const

/-- Almost surely under `pbProb`, `pbNoiseSum a d k` converges to `pbNoiseLimit a d`. -/
theorem ae_tendsto_pbNoiseSum {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∀ᵐ ω ∂pbProb, Tendsto (fun k ↦ pbNoiseSum a d k ω) atTop (𝓝 (pbNoiseLimit a d ω)) := by
  classical
  have h : 0 < a ∧ 0 < d := ⟨ha, hd⟩
  have hspec := (exists_pbNoiseLimit_spec h.1 h.2).choose_spec
  have hmk : (exists_pbNoiseLimit_spec h.1 h.2).choose =ᵐ[pbProb]
      hspec.1.aestronglyMeasurable.mk (exists_pbNoiseLimit_spec h.1 h.2).choose :=
    hspec.1.aestronglyMeasurable.ae_eq_mk
  filter_upwards [hspec.2.2, hmk] with ω hlim heq
  have hpb : pbNoiseLimit a d ω =
      hspec.1.aestronglyMeasurable.mk (exists_pbNoiseLimit_spec h.1 h.2).choose ω := by
    simp [pbNoiseLimit, h]
  rwa [hpb, ← heq]

/-- The limiting martingale-noise variable `pbNoiseLimit a d` lies in `L²(pbProb)`. -/
theorem memLp_pbNoiseLimit {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    MemLp (pbNoiseLimit a d) 2 pbProb := by
  classical
  have h : 0 < a ∧ 0 < d := ⟨ha, hd⟩
  have hspec := (exists_pbNoiseLimit_spec h.1 h.2).choose_spec
  refine hspec.1.ae_eq ?_
  filter_upwards [hspec.1.aestronglyMeasurable.ae_eq_mk] with ω hω
  have hpb : pbNoiseLimit a d ω =
      hspec.1.aestronglyMeasurable.mk (exists_pbNoiseLimit_spec h.1 h.2).choose ω := by
    simp [pbNoiseLimit, h]
  exact hω.trans hpb.symm

/-- `L²`-norm bound on `pbNoiseLimit a d` by `√(∑' r, (a + r * d)⁻¹ ^ 2)`. -/
theorem eLpNorm_pbNoiseLimit_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    eLpNorm (pbNoiseLimit a d) 2 pbProb ≤
      ENNReal.ofReal (Real.sqrt (∑' r : ℕ, (a + r * d)⁻¹ ^ 2)) := by
  classical
  have h : 0 < a ∧ 0 < d := ⟨ha, hd⟩
  have hspec := (exists_pbNoiseLimit_spec h.1 h.2).choose_spec
  set S := (exists_pbNoiseLimit_spec h.1 h.2).choose
  have hcongr : pbNoiseLimit a d =ᵐ[pbProb] S := by
    filter_upwards [hspec.1.aestronglyMeasurable.ae_eq_mk] with ω hω
    have hpb : pbNoiseLimit a d ω = hspec.1.aestronglyMeasurable.mk S ω := by
      simp [pbNoiseLimit, h, S]
    exact hpb.trans hω.symm
  rw [eLpNorm_congr_ae hcongr]
  have hw_L2 : ∀ n : ℕ, MemLp (fun ω : ℕ → ℝ ↦ (a + n * d)⁻¹ • (ω n - 1)) 2 pbProb :=
    fun n ↦ (memLp_eval_sub_one_pbProb n).const_smul (a + n * d)⁻¹
  have hSn_L2 : ∀ n : ℕ, MemLp (pbNoiseSum a d n) 2 pbProb := fun n ↦ by
    simpa only [funext (pbNoiseSum_eq_weightedNoiseSum a d n)] using
      memLp_weightedNoiseSum hw_L2 n
  have hSn_norm : ∀ n : ℕ,
      eLpNorm (pbNoiseSum a d n) 2 pbProb ≤
        ENNReal.ofReal (Real.sqrt (∑' r : ℕ, (a + r * d)⁻¹ ^ 2)) := fun n ↦ by
    rw [(hSn_L2 n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have hpyth := isMartingaleDifference_eval_sub_one.integral_norm_weightedNoiseSum_sq_eq
      (w := fun r _ ↦ (a + r * d)⁻¹) (fun _ ↦ stronglyMeasurable_const) hw_L2 n
    have heq : ∫ ω, ‖pbNoiseSum a d n ω‖ ^ 2 ∂pbProb =
        ∑ r ∈ Finset.range n, (a + r * d)⁻¹ ^ 2 := by
      have hsub : (fun ω ↦ ‖pbNoiseSum a d n ω‖ ^ 2) =
          fun ω ↦ ‖weightedNoiseSum (fun r _ ↦ (a + r * d)⁻¹)
            (fun r ω' ↦ ω' r - 1) n ω‖ ^ 2 := by
        ext ω; simp [pbNoiseSum_eq_weightedNoiseSum]
      rw [hsub, hpyth]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [integral_const_mul, integral_eval_sub_one_sq_pbProb, mul_one]
    rw [heq]
    exact (summable_inv_add_mul_sq ha hd).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
  have hle_n : ∀ n : ℕ, eLpNorm S 2 pbProb ≤
      ENNReal.ofReal (Real.sqrt (∑' r : ℕ, (a + r * d)⁻¹ ^ 2)) +
        eLpNorm (pbNoiseSum a d n - S) 2 pbProb := fun n ↦ by
    have htri : eLpNorm S 2 pbProb ≤
        eLpNorm (pbNoiseSum a d n) 2 pbProb + eLpNorm (S - pbNoiseSum a d n) 2 pbProb := by
      have hsum_eq : S = pbNoiseSum a d n + (S - pbNoiseSum a d n) := by ext ω; simp
      nth_rw 1 [hsum_eq]
      exact eLpNorm_add_le one_le_two
    have hrev : eLpNorm (S - pbNoiseSum a d n) 2 pbProb =
        eLpNorm (pbNoiseSum a d n - S) 2 pbProb := by
      rw [show S - pbNoiseSum a d n = -(pbNoiseSum a d n - S) by ext ω; simp, eLpNorm_neg]
    calc eLpNorm S 2 pbProb
        ≤ eLpNorm (pbNoiseSum a d n) 2 pbProb + eLpNorm (S - pbNoiseSum a d n) 2 pbProb := htri
      _ = eLpNorm (pbNoiseSum a d n) 2 pbProb + eLpNorm (pbNoiseSum a d n - S) 2 pbProb := by
          rw [hrev]
      _ ≤ ENNReal.ofReal (Real.sqrt (∑' r : ℕ, (a + r * d)⁻¹ ^ 2)) +
            eLpNorm (pbNoiseSum a d n - S) 2 pbProb := by
          gcongr
          exact hSn_norm n
  exact ge_of_tendsto (b := eLpNorm S 2 pbProb)
    (by simpa using tendsto_const_nhds.add hspec.2.1) (Eventually.of_forall hle_n)

/-! ### Exponential growth asymptotic and shift decomposition -/

/-- The limiting positive random variable `Y = d * exp (-d * (W + C))` of the pure-birth
process. -/
@[expose] noncomputable def pbLimit (a d : ℝ) (ω : ℕ → ℝ) : ℝ :=
  d * Real.exp (-d * (pbNoiseLimit a d ω + pbConst a d))

theorem pbLimit_def (a d : ℝ) (ω : ℕ → ℝ) :
    pbLimit a d ω = d * Real.exp (-d * (pbNoiseLimit a d ω + pbConst a d)) := rfl

/-- `pbLimit a d ω` is strictly positive everywhere when `0 < d`. -/
theorem pbLimit_pos {a d : ℝ} (hd : 0 < d) (ω : ℕ → ℝ) : 0 < pbLimit a d ω := by
  rw [pbLimit_def]
  exact mul_pos hd (Real.exp_pos _)

/-- `pbLimit a d` is measurable. -/
@[fun_prop]
theorem measurable_pbLimit (a d : ℝ) : Measurable (pbLimit a d) := by
  have h : pbLimit a d = fun ω ↦ d * Real.exp (-d * (pbNoiseLimit a d ω + pbConst a d)) :=
    funext (pbLimit_def a d)
  rw [h]
  exact measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul ((measurable_pbNoiseLimit a d).add_const _)))

/-- Almost surely, `pbArrival a d k → ∞` and `pbWait a d k → 0`. -/
theorem ae_tendsto_pbArrival_and_pbWait {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∀ᵐ ω ∂pbProb,
      (∀ r, 0 < ω r) ∧
      Tendsto (fun k ↦ pbArrival a d k ω) atTop atTop ∧
      Tendsto (fun k ↦ (pbWait a d k ω : ℝ)) atTop (𝓝 0) := by
  have hpt : ∀ (r : ℕ) (ω : ℕ → ℝ),
      (pbWait a d r ω : ℝ) ^ 2 ≤ (a + r * d)⁻¹ ^ 2 * ω r ^ 2 := fun r ω ↦ by
    have hden : 0 < a + r * d := by positivity
    rw [pbWait_def]
    have hle_max : Real.toNNReal (ω r / (a + r * d)) ≤
        Real.toNNReal (max (ω r) 0 / (a + r * d)) :=
      Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (le_max_left _ _) hden.le)
    have hcoe : (Real.toNNReal (ω r / (a + r * d)) : ℝ) ≤ max (ω r) 0 / (a + r * d) := by
      refine (NNReal.coe_le_coe.2 hle_max).trans_eq ?_
      rw [Real.coe_toNNReal _ (div_nonneg (le_max_right _ _) hden.le)]
    have hsq : (Real.toNNReal (ω r / (a + r * d)) : ℝ) ^ 2 ≤
        (max (ω r) 0 / (a + r * d)) ^ 2 := by
      gcongr
    have hmax : max (ω r) 0 ^ 2 ≤ ω r ^ 2 := by
      rcases le_total 0 (ω r) with hr | hr
      · rw [max_eq_left hr]
      · rw [max_eq_right hr, zero_pow two_ne_zero]
        exact sq_nonneg _
    refine hsq.trans ?_
    rw [div_pow, inv_pow, mul_comm ((a + r * d) ^ 2)⁻¹, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hmax (by positivity)
  have hint_w : ∀ r : ℕ, Integrable (fun ω : ℕ → ℝ ↦ (pbWait a d r ω : ℝ) ^ 2) pbProb :=
    fun r ↦ by
      refine Integrable.mono'
        (((memLp_eval_pbProb r).integrable_sq).const_mul ((a + r * d)⁻¹ ^ 2))
        ((measurable_subtype_coe.comp
          (measurable_pbWait a d r)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt r ω
  have hsum_sq : Summable fun r : ℕ ↦ ∫ ω : ℕ → ℝ, (pbWait a d r ω : ℝ) ^ 2 ∂pbProb := by
    have hint_le : ∀ r : ℕ, ∫ ω : ℕ → ℝ, (pbWait a d r ω : ℝ) ^ 2 ∂pbProb ≤
        2 * (a + r * d)⁻¹ ^ 2 := fun r ↦ by
      have hint_rhs : ∫ ω : ℕ → ℝ, (a + r * d)⁻¹ ^ 2 * ω r ^ 2 ∂pbProb =
          2 * (a + r * d)⁻¹ ^ 2 := by
        have hsq2 : ∫ x : ℝ, x ^ 2 ∂(expMeasure 1) = 2 := by simp
        have hint_r : ∫ ω : ℕ → ℝ, ω r ^ 2 ∂pbProb = ∫ x : ℝ, x ^ 2 ∂(expMeasure 1) := by
          rw [← (hasLaw_eval_pbProb r).map_eq,
            integral_map (φ := fun ω : ℕ → ℝ ↦ ω r) (f := fun x : ℝ ↦ x ^ 2)
              (measurable_pi_apply r).aemeasurable
              (measurable_id.pow_const 2).aestronglyMeasurable]
        rw [integral_const_mul, hint_r, hsq2, mul_comm]
      calc ∫ ω : ℕ → ℝ, (pbWait a d r ω : ℝ) ^ 2 ∂pbProb
          ≤ ∫ ω : ℕ → ℝ, (a + r * d)⁻¹ ^ 2 * ω r ^ 2 ∂pbProb :=
            integral_mono (hint_w r) (((memLp_eval_pbProb r).integrable_sq).const_mul _) (hpt r)
        _ = 2 * (a + r * d)⁻¹ ^ 2 := hint_rhs
    refine Summable.of_nonneg_of_le (fun r ↦ integral_nonneg fun _ ↦ sq_nonneg _) hint_le ?_
    exact (summable_inv_add_mul_sq ha hd).mul_left 2
  have hae_sum_sq := ProbabilityTheory.ae_summable_of_summable_integral hint_w
    (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _) hsum_sq
  filter_upwards [ae_pos_eval_pbProb, ae_tendsto_pbNoiseSum ha hd, hae_sum_sq] with
    ω hpos hnoise hsq
  refine ⟨hpos, ?_, ?_⟩
  · have hcoe_eq : ∀ k : ℕ, (pbArrival a d k ω : ℝ) = pbNoiseSum a d k ω + pbHarmSum a d k := by
      intro k
      rw [pbArrival_def, TauCeti.Probability.arrival_def, NNReal.coe_sum, pbNoiseSum_def,
        pbHarmSum_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [coe_pbWait_of_nonneg ha hd r (hpos r).le]
      ring
    have hlim_real : Tendsto (fun k : ℕ ↦ (pbArrival a d k ω : ℝ)) atTop atTop := by
      simp_rw [hcoe_eq]
      exact hnoise.add_atTop (tendsto_pbHarmSum_atTop ha hd)
    exact tendsto_atTop.2 fun M ↦ (tendsto_atTop.1 hlim_real (M : ℝ)).mono fun k hk ↦ by
      exact_mod_cast hk
  · have hlim_sq : Tendsto (fun k ↦ (pbWait a d k ω : ℝ) ^ 2) atTop (𝓝 0) :=
      hsq.tendsto_atTop_zero
    have hlim_abs : Tendsto (fun k ↦ |((pbWait a d k ω : ℝ))|) atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h1
    exact hlim_abs.congr fun k ↦ abs_of_nonneg (NNReal.coe_nonneg _)

/-- Almost-sure exponential growth of the pure-birth process:
`exp (-d * t) * (a + d * pbCount a d t ω) → pbLimit a d ω` as `t → ∞`. -/
theorem ae_tendsto_pbCount {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∀ᵐ ω ∂pbProb, Tendsto
      (fun t : ℝ≥0 ↦ Real.exp (-d * (t : ℝ)) * (a + d * (pbCount a d t ω : ℝ)))
      atTop (𝓝 (pbLimit a d ω)) := by
  filter_upwards [ae_tendsto_pbArrival_and_pbWait ha hd, ae_tendsto_pbNoiseSum ha hd] with
    ω ⟨hpos, harr, hwait⟩ hnoise
  have hcoe_arr : ∀ k : ℕ, (pbArrival a d k ω : ℝ) - d⁻¹ * Real.log k =
      pbNoiseSum a d k ω + (pbHarmSum a d k - d⁻¹ * Real.log k) := fun k ↦ by
    rw [pbArrival_def, TauCeti.Probability.arrival_def, NNReal.coe_sum, pbNoiseSum_def,
      pbHarmSum_def]
    have hsum_eq : ∑ r ∈ Finset.range k, (pbWait a d r ω : ℝ) =
        ∑ r ∈ Finset.range k, (ω r - 1) / (a + r * d) +
          ∑ r ∈ Finset.range k, (a + r * d)⁻¹ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [coe_pbWait_of_nonneg ha hd r (hpos r).le]
      ring
    linarith
  have hlog_ratio : Tendsto (fun k : ℕ ↦ Real.log (a + d * k) - Real.log k) atTop
      (𝓝 (Real.log d)) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (a + d * k) / k) atTop (𝓝 d) := by
      have hk_ne : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≠ 0 :=
        eventually_atTop.2 ⟨1, fun k hk ↦ by exact_mod_cast (by omega : k ≠ 0)⟩
      have hterm : Tendsto (fun k : ℕ ↦ a / k + d) atTop (𝓝 (0 + d)) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      rw [zero_add] at hterm
      refine hterm.congr' (hk_ne.mono fun k hk ↦ ?_)
      field_simp [hk]
    have hlogd := (Real.continuousAt_log hd.ne').tendsto.comp hdiv
    refine hlogd.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hnum_pos : 0 < a + d * k := by positivity
    dsimp only [Function.comp_def]
    rw [Real.log_div hnum_pos.ne' hk_pos.ne']
  have harr_log : Tendsto (fun k : ℕ ↦ (pbArrival a d k ω : ℝ) - d⁻¹ * Real.log (a + d * k))
      atTop (𝓝 (pbNoiseLimit a d ω + pbConst a d - d⁻¹ * Real.log d)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (pbArrival a d k ω : ℝ) - d⁻¹ * Real.log k) atTop
        (𝓝 (pbNoiseLimit a d ω + pbConst a d)) := by
      simp_rw [hcoe_arr]
      exact hnoise.add (tendsto_pbHarmSum_sub_log ha hd)
    have h2 : Tendsto (fun k : ℕ ↦ d⁻¹ * (Real.log (a + d * k) - Real.log k)) atTop
        (𝓝 (d⁻¹ * Real.log d)) := hlog_ratio.const_mul d⁻¹
    simpa only [sub_sub_sub_cancel_right, mul_sub] using h1.sub h2
  have hk_top : Tendsto (fun t : ℝ≥0 ↦ pbCount a d t ω) atTop atTop := by
    simpa only [pbCount_def] using TauCeti.Probability.tendsto_renewalCountNat_atTop harr
  have hcomp_arr : Tendsto (fun t : ℝ≥0 ↦
      (pbArrival a d (pbCount a d t ω) ω : ℝ) - d⁻¹ * Real.log (a + d * (pbCount a d t ω : ℝ)))
      atTop (𝓝 (pbNoiseLimit a d ω + pbConst a d - d⁻¹ * Real.log d)) :=
    harr_log.comp hk_top
  have hdiff_t : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) - (pbArrival a d (pbCount a d t ω) ω : ℝ))
      atTop (𝓝 0) := by
    have hwait_t : Tendsto (fun t : ℝ≥0 ↦ (pbWait a d (pbCount a d t ω) ω : ℝ)) atTop (𝓝 0) :=
      hwait.comp hk_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwait_t
      (fun t ↦ ?_) (fun t ↦ ?_)
    · have hle := (TauCeti.Probability.renewalCountNat_eq_iff harr).1
        (rfl : pbCount a d t ω = TauCeti.Probability.renewalCountNat (pbWait a d) t ω) |>.1
      have hle' : (pbArrival a d (pbCount a d t ω) ω : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
      linarith
    · have hlt := (TauCeti.Probability.renewalCountNat_eq_iff harr).1
        (rfl : pbCount a d t ω = TauCeti.Probability.renewalCountNat (pbWait a d) t ω) |>.2
      rw [TauCeti.Probability.arrival_succ] at hlt
      have hlt' : (t : ℝ) < (pbArrival a d (pbCount a d t ω) ω : ℝ) +
          (pbWait a d (pbCount a d t ω) ω : ℝ) := by exact_mod_cast hlt
      linarith
  have harg : Tendsto (fun t : ℝ≥0 ↦
      -d * ((t : ℝ) - d⁻¹ * Real.log (a + d * (pbCount a d t ω : ℝ))))
      atTop (𝓝 (-d * (pbNoiseLimit a d ω + pbConst a d - d⁻¹ * Real.log d))) := by
    have hcomb := hdiff_t.add hcomp_arr
    rw [zero_add] at hcomb
    have hcomb' : Tendsto (fun t : ℝ≥0 ↦
        (t : ℝ) - d⁻¹ * Real.log (a + d * (pbCount a d t ω : ℝ)))
        atTop (𝓝 (pbNoiseLimit a d ω + pbConst a d - d⁻¹ * Real.log d)) :=
      hcomb.congr fun t ↦ by ring
    exact hcomb'.const_mul (-d)
  have hexp := harg.rexp
  have hexp_lim : Real.exp (-d * (pbNoiseLimit a d ω + pbConst a d - d⁻¹ * Real.log d)) =
      pbLimit a d ω := by
    rw [show -d * (pbNoiseLimit a d ω + pbConst a d - d⁻¹ * Real.log d) =
        (-d * (pbNoiseLimit a d ω + pbConst a d)) + Real.log d by field_simp [hd.ne']; ring,
      Real.exp_add, Real.exp_log hd, mul_comm, pbLimit_def]
  rw [hexp_lim] at hexp
  refine hexp.congr fun t ↦ ?_
  have hpos_t : 0 < a + d * (pbCount a d t ω : ℝ) := by positivity
  rw [show -d * ((t : ℝ) - d⁻¹ * Real.log (a + d * (pbCount a d t ω : ℝ))) =
      (-d * (t : ℝ)) + Real.log (a + d * (pbCount a d t ω : ℝ)) by field_simp [hd.ne']; ring,
    Real.exp_add, Real.exp_log hpos_t]

/-! ### Full-support positivity on `(0, ∞)` -/

private noncomputable def shiftSeq (K : ℕ) (ω : ℕ → ℝ) (j : ℕ) : ℝ := ω (K + j)

private lemma measurePreserving_shiftSeq (K : ℕ) :
    MeasurePreserving (shiftSeq K) pbProb pbProb := by
  refine ⟨measurable_pi_iff.2 fun j ↦ measurable_pi_apply (K + j), ?_⟩
  rw [pbProb_def]
  change Measure.map (fun ω j ↦ ω (K + j)) (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) =
    Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ expMeasure 1)
    (add_right_injective K)

private lemma pbNoiseLimit_shift_ae {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (K : ℕ) :
    pbNoiseLimit a d =ᵐ[pbProb]
      fun ω ↦ pbNoiseSum a d K ω + pbNoiseLimit (a + K * d) d (shiftSeq K ω) := by
  have hmp := measurePreserving_shiftSeq K
  have hshift_ae : ∀ᵐ ω ∂pbProb, Tendsto
      (fun m ↦ pbNoiseSum (a + K * d) d m (shiftSeq K ω))
      atTop (𝓝 (pbNoiseLimit (a + K * d) d (shiftSeq K ω))) :=
    hmp.quasiMeasurePreserving.ae (ae_tendsto_pbNoiseSum (by positivity : 0 < a + K * d) hd)
  filter_upwards [ae_tendsto_pbNoiseSum ha hd, hshift_ae] with ω h1 h2
  have h1_shift : Tendsto (fun m ↦ pbNoiseSum a d (K + m) ω) atTop (𝓝 (pbNoiseLimit a d ω)) :=
    h1.comp ((tendsto_add_atTop_nat K).congr fun m ↦ Nat.add_comm m K)
  have hdecomp : ∀ m : ℕ, pbNoiseSum a d (K + m) ω =
      pbNoiseSum a d K ω + pbNoiseSum (a + K * d) d m (shiftSeq K ω) := fun m ↦ by
    rw [pbNoiseSum_def, pbNoiseSum_def, pbNoiseSum_def, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [shiftSeq, Nat.cast_add]
    ring
  have h2_shift : Tendsto (fun m ↦ pbNoiseSum a d (K + m) ω) atTop
      (𝓝 (pbNoiseSum a d K ω + pbNoiseLimit (a + K * d) d (shiftSeq K ω))) := by
    simp_rw [hdecomp]
    exact tendsto_const_nhds.add h2
  exact tendsto_nhds_unique h1_shift h2_shift

/-- `pbLimit a d` takes arbitrarily large values with positive probability. -/
theorem pbProb_lt_pbLimit_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (M : ℝ) :
    0 < pbProb {ω | M < pbLimit a d ω} := by
  by_cases hM : M ≤ 0
  · have huniv : {ω | M < pbLimit a d ω} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hM.trans_lt (pbLimit_pos hd ω)
    simp [huniv]
  have hMpos : 0 < M := not_le.1 hM
  let L₀ : ℝ := -(Real.log (M / d)) / d - pbConst a d
  have htail_zero : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, (a + ((K + j : ℕ) : ℝ) * d)⁻¹ ^ 2)
      atTop (𝓝 0) := by
    simpa only [add_comm] using tendsto_sum_nat_add (fun r : ℕ ↦ (a + r * d)⁻¹ ^ 2)
  have hK1 : ∀ᶠ K : ℕ in atTop,
      ∑' j : ℕ, ((a + K * d) + j * d)⁻¹ ^ 2 < (1 / 4 : ℝ) := by
    filter_upwards [htail_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with K hK
    refine lt_of_le_of_lt (le_of_eq ?_) hK
    refine tsum_congr fun j ↦ ?_
    simp only [Nat.cast_add]
    ring
  have hK2 : ∀ᶠ K : ℕ in atTop, -(1 / 2 : ℝ) * pbHarmSum a d K + 1 < L₀ := by
    have hbig := (tendsto_pbHarmSum_atTop ha hd).eventually_gt_atTop (2 * (1 - L₀))
    exact hbig.mono fun K hK ↦ by linarith
  obtain ⟨K, htail_lt, hharm_lt⟩ := (hK1.and hK2).exists
  have haK : 0 < a + K * d := by positivity
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun r ω ↦ ω r
  let E₁ : Set (ℕ → ℝ) := {ω | ∀ r < K, ω r ∈ Set.Ioo (0 : ℝ) (1 / 2)}
  let E₂ : Set (ℕ → ℝ) := {ω | pbNoiseLimit (a + K * d) d (shiftSeq K ω) < 1}
  have hE₁_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (Set.Iio K)] E₁ := by
    have hEq : E₁ = ⋂ r ∈ Finset.range K, (fun ω : ℕ → ℝ ↦ ω r) ⁻¹' Set.Ioo 0 (1 / 2) := by
      ext ω
      simp [E₁]
    rw [hEq]
    refine Finset.measurableSet_biInter _ fun r hr ↦ ?_
    exact measurableSet_Ioo.preimage (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := Z) (Set.mem_Iio.2 (Finset.mem_range.1 hr)))
  have hE₂_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (Set.Ici K)] E₂ := by
    have hshift_m : Measurable[TauCeti.Probability.blockSigma Z (Set.Ici K)] (shiftSeq K) := by
      refine (@measurable_pi_iff _ _ _
        (TauCeti.Probability.blockSigma Z (Set.Ici K)) _).2 fun j ↦ ?_
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
        (Set.mem_Ici.2 (Nat.le_add_right K j))
    exact measurableSet_Iio.preimage ((measurable_pbNoiseLimit (a + K * d) d).comp hshift_m)
  have hIndep_sets : IndepSet E₁ E₂ pbProb :=
    (TauCeti.Probability.indep_blockSigma_of_disjoint iIndepFun_eval_pbProb
      (fun r ↦ measurable_pi_apply r) (S := Set.Iio K) (T := Set.Ici K)
      (Set.Iio_disjoint_Ici (a := K) le_rfl)).indepSet_of_measurableSet hE₁_meas hE₂_meas
  have hE₁_pos : 0 < pbProb E₁ := by
    have hbox : E₁ = (Finset.range K : Set ℕ).pi (fun _ ↦ Set.Ioo (0 : ℝ) (1 / 2)) := by
      ext ω
      simp [E₁]
    rw [hbox, pbProb_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Ioo]
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun r _ ↦ ne_of_gt ?_)
    have htail_0 : expMeasure 1 (Set.Ioi (0 : ℝ)) = 1 := by
      simp [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one]
    have htail_half : expMeasure 1 (Set.Ioi (1 / 2 : ℝ)) =
        ENNReal.ofReal (Real.exp (-(1 / 2))) := by
      simp [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one]
    have hsplit_eq : expMeasure 1 (Set.Ioo (0 : ℝ) (1 / 2)) =
        expMeasure 1 (Set.Ioc (0 : ℝ) (1 / 2)) :=
      measure_congr (Ioo_ae_eq_Ioc)
    have hdiff : Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioi (0 : ℝ) \ Set.Ioi (1 / 2 : ℝ) := by
      ext x
      simp [Set.mem_Ioc]
    rw [hsplit_eq, hdiff, measure_sdiff (Set.Ioi_subset_Ioi (by norm_num))
      measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _), htail_0, htail_half]
    refine tsub_pos_of_lt ?_
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact Real.exp_lt_one_iff.2 (by norm_num)
  have hE₂_pos : 0 < pbProb E₂ := by
    have hmp := measurePreserving_shiftSeq K
    have hm2 : MeasurableSet {ω : ℕ → ℝ | pbNoiseLimit (a + K * d) d ω < 1} :=
      measurableSet_lt (measurable_pbNoiseLimit _ _) measurable_const
    have hE₂_eq : pbProb E₂ = pbProb {ω | pbNoiseLimit (a + K * d) d ω < 1} := by
      have hpre : E₂ = shiftSeq K ⁻¹' {ω | pbNoiseLimit (a + K * d) d ω < 1} := rfl
      rw [hpre, ← Measure.map_apply hmp.measurable hm2, hmp.map_eq]
    rw [hE₂_eq]
    have hcompl_lt : pbProb {ω | 1 ≤ pbNoiseLimit (a + K * d) d ω} < 1 := by
      have hsub : {ω : ℕ → ℝ | 1 ≤ pbNoiseLimit (a + K * d) d ω} ⊆
          {ω | (1 : ℝ≥0∞) ≤ ‖pbNoiseLimit (a + K * d) d ω‖ₑ ^ (2 : ℕ)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
        rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 ≤ |pbNoiseLimit (a + K * d) d ω| := hω.trans (le_abs_self _)
        nlinarith
      have hmarkov := mul_meas_ge_le_pow_eLpNorm (p := 2) pbProb two_ne_zero
        ENNReal.ofNat_ne_top (f := pbNoiseLimit (a + K * d) d) 1
      simp only [one_mul, ENNReal.toReal_ofNat, ENNReal.rpow_two] at hmarkov
      have hle_eLp := hmarkov.trans (pow_le_pow_left' (eLpNorm_pbNoiseLimit_le haK hd) 2)
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt
        (tsum_nonneg fun _ ↦ sq_nonneg _)] at hle_eLp
      refine (measure_mono hsub).trans_lt (hle_eLp.trans_lt ?_)
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact htail_lt.trans (by norm_num)
    have hcomp_eq : {ω | pbNoiseLimit (a + K * d) d ω < 1} =
        {ω | 1 ≤ pbNoiseLimit (a + K * d) d ω}ᶜ := by
      ext ω
      simp [not_le]
    have hm_compl : MeasurableSet {ω : ℕ → ℝ | 1 ≤ pbNoiseLimit (a + K * d) d ω} :=
      measurableSet_le measurable_const (measurable_pbNoiseLimit _ _)
    rw [hcomp_eq, measure_compl hm_compl (measure_ne_top _ _), measure_univ]
    exact tsub_pos_of_lt hcompl_lt
  have hE12_pos : 0 < pbProb (E₁ ∩ E₂) := by
    have hE₁_m : MeasurableSet E₁ :=
      (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) E₁ hE₁_meas
    have hE₂_m : MeasurableSet E₂ :=
      (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) E₂ hE₂_meas
    rw [hIndep_sets.measure_inter_eq_mul]
    exact ENNReal.mul_pos hE₁_pos.ne' hE₂_pos.ne'
  have hae_sub : ∀ᵐ ω ∂pbProb, ω ∈ E₁ ∩ E₂ → M < pbLimit a d ω := by
    filter_upwards [pbNoiseLimit_shift_ae ha hd K] with ω hω ⟨h1, h2⟩
    have hnoise_sum_lt : pbNoiseSum a d K ω ≤ -(1 / 2 : ℝ) * pbHarmSum a d K := by
      rw [pbNoiseSum_def, pbHarmSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrK := Finset.mem_range.1 hr
      have hden : 0 < a + r * d := by positivity
      have hnum : ω r - 1 ≤ -(1 / 2 : ℝ) := by linarith [(h1 r hrK).2]
      calc (ω r - 1) / (a + r * d) ≤ -(1 / 2 : ℝ) / (a + r * d) :=
            div_le_div_of_nonneg_right hnum hden.le
        _ = -(1 / 2 : ℝ) * (a + r * d)⁻¹ := by ring
    have hnoise_lt : pbNoiseLimit a d ω < L₀ := by
      have h2' : pbNoiseLimit (a + K * d) d (shiftSeq K ω) < 1 := h2
      rw [hω]
      linarith [hnoise_sum_lt, h2', hharm_lt]
    rw [pbLimit_def]
    have hexp_gt : M / d < Real.exp (-d * (pbNoiseLimit a d ω + pbConst a d)) := by
      rw [← Real.exp_log (div_pos hMpos hd), Real.exp_lt_exp]
      have h1 : Real.log (M / d) = -d * (L₀ + pbConst a d) := by
        dsimp only [L₀]
        field_simp [hd.ne']
        ring
      rw [h1]
      nlinarith
    calc M = d * (M / d) := by field_simp [hd.ne']
      _ < d * Real.exp (-d * (pbNoiseLimit a d ω + pbConst a d)) :=
          mul_lt_mul_of_pos_left hexp_gt hd
  by_contra! h0
  have hzero : pbProb {ω | M < pbLimit a d ω} = 0 := le_antisymm h0 bot_le
  have hE12_null : pbProb (E₁ ∩ E₂) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null hzero (ae_iff.1 hae_sub))
    by_cases hM_lt : M < pbLimit a d ω
    · exact Or.inl hM_lt
    · exact Or.inr fun imp ↦ hM_lt (imp hω)
  exact hE12_pos.ne' hE12_null

/-- `pbLimit a d` takes arbitrarily small positive values with positive probability. -/
theorem pbProb_pbLimit_lt_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    0 < pbProb {ω | pbLimit a d ω < ε} := by
  let R₀ : ℝ := -(Real.log (ε / d)) / d - pbConst a d
  have hunion : (⋃ B : ℕ, {ω : ℕ → ℝ | -(B : ℝ) ≤ pbNoiseLimit (a + d) d (shiftSeq 1 ω)}) =
      Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨B, hB⟩ := exists_nat_ge (-pbNoiseLimit (a + d) d (shiftSeq 1 ω))
    exact ⟨B, by linarith⟩
  have hne0 :
      pbProb (⋃ B : ℕ, {ω : ℕ → ℝ | -(B : ℝ) ≤ pbNoiseLimit (a + d) d (shiftSeq 1 ω)}) ≠ 0 := by
    rw [hunion, measure_univ]
    exact one_ne_zero
  obtain ⟨B, hB_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null hne0
  let R : ℝ := max 1 (a * (R₀ + B) + 2)
  have hR_pos : 0 < R := by positivity
  have hR_bound : R₀ + B < (R - 1) / a := by
    have h1 : a * (R₀ + B) + 2 ≤ R := le_max_right _ _
    have h2 : a * (R₀ + B) < R - 1 := by linarith
    exact (lt_div_iff₀ ha).2 (by linarith)
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun r ω ↦ ω r
  let E₁ : Set (ℕ → ℝ) := {ω | R < ω 0}
  let E₂ : Set (ℕ → ℝ) := {ω | -(B : ℝ) ≤ pbNoiseLimit (a + d) d (shiftSeq 1 ω)}
  have hE₁_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (Set.Iio 1)] E₁ :=
    measurableSet_Ioi.preimage (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := Z) (Set.mem_Iio.2 zero_lt_one))
  have hE₂_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (Set.Ici 1)] E₂ := by
    have hshift_m : Measurable[TauCeti.Probability.blockSigma Z (Set.Ici 1)] (shiftSeq 1) :=
      (@measurable_pi_iff _ _ _ (TauCeti.Probability.blockSigma Z (Set.Ici 1)) _).2 fun j ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Set.mem_Ici.2 (Nat.le_add_right 1 j))
    exact measurableSet_Ici.preimage ((measurable_pbNoiseLimit (a + d) d).comp hshift_m)
  have hIndep_sets : IndepSet E₁ E₂ pbProb :=
    (TauCeti.Probability.indep_blockSigma_of_disjoint iIndepFun_eval_pbProb
      (fun r ↦ measurable_pi_apply r) (S := Set.Iio 1) (T := Set.Ici 1)
      (Set.Iio_disjoint_Ici (a := 1) le_rfl)).indepSet_of_measurableSet hE₁_meas hE₂_meas
  have hE₁_pos : 0 < pbProb E₁ := by
    have hpre : E₁ = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Ioi R := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
      (hasLaw_eval_pbProb 0).map_eq, TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one,
      ite_eq_left hR_pos.le, ENNReal.ofReal_pos]
    exact Real.exp_pos _
  have hE₁_m : MeasurableSet E₁ :=
    (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) E₁ hE₁_meas
  have hE₂_m : MeasurableSet E₂ :=
    (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) E₂ hE₂_meas
  have hE12_pos : 0 < pbProb (E₁ ∩ E₂) := by
    rw [hIndep_sets.measure_inter_eq_mul]
    exact ENNReal.mul_pos hE₁_pos.ne' hB_pos.ne'
  have hae_sub : ∀ᵐ ω ∂pbProb, ω ∈ E₁ ∩ E₂ → pbLimit a d ω < ε := by
    have hae_s := pbNoiseLimit_shift_ae ha hd 1
    filter_upwards [hae_s] with ω hω ⟨h1, h2⟩
    have hsum1 : pbNoiseSum a d 1 ω = (ω 0 - 1) / a := by
      simp [pbNoiseSum_def]
    have hnoise_gt : R₀ < pbNoiseLimit a d ω := by
      have h1' : R < ω 0 := h1
      have h2' : -(B : ℝ) ≤ pbNoiseLimit (a + d) d (shiftSeq 1 ω) := h2
      simp only [Nat.cast_one, one_mul] at hω
      rw [hω, hsum1]
      have h0 : (R - 1) / a < (ω 0 - 1) / a := div_lt_div_of_pos_right (by linarith) ha
      linarith
    rw [pbLimit_def]
    have hexp_lt : Real.exp (-d * (pbNoiseLimit a d ω + pbConst a d)) < ε / d := by
      rw [← Real.exp_log (div_pos hε hd), Real.exp_lt_exp]
      have h1_eq : Real.log (ε / d) = -d * (R₀ + pbConst a d) := by
        dsimp only [R₀]
        field_simp [hd.ne']
        ring
      rw [h1_eq]
      nlinarith
    calc d * Real.exp (-d * (pbNoiseLimit a d ω + pbConst a d)) < d * (ε / d) :=
          mul_lt_mul_of_pos_left hexp_lt hd
      _ = ε := by field_simp [hd.ne']
  by_contra! h0
  have hzero : pbProb {ω | pbLimit a d ω < ε} = 0 := le_antisymm h0 bot_le
  have hE12_null : pbProb (E₁ ∩ E₂) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null hzero (ae_iff.1 hae_sub))
    by_cases hlt : pbLimit a d ω < ε
    · exact Or.inl hlt
    · exact Or.inr fun imp ↦ hlt (imp hω)
  exact hE12_pos.ne' hE12_null

end Papers.arxiv_2506_14859

end
