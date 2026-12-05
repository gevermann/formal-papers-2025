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

public import Papers.arxiv_2501_16506.DiffusionLimit
public import PaperLib.Probability.SkorokhodSpace.Convergence

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.FunctionalLimit.WalkTightness
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Functional and Marginal Central Limit Theorems for the Double-Birth-Death Chain

This module completes the proof of Theorem 1 (`\label{brownianthm}`, `\eqref{vformula}`):
for any initial probability law `ν` on `ℤ × Bool` and transition probabilities `A, B, C ≥ 0`
with `A + B + C = 1` and `C > 0`, the diffusively rescaled horizontal process
`Z_{M, t} = M^{-1/2} X_{⌊Mt⌋}` converges weakly in `SkorokhodSpace ℝ` (as well as on
`C(unitInterval, ℝ)` and `SkorokhodD01`) to Brownian motion with zero drift and volatility
`v = (A - B)^2 / C + (A + B)`, and at every fixed time `t ≥ 0` the marginal `Z_{M, t}` converges
in distribution to `gaussianReal 0 (Real.toNNReal (v * t))`.

## Main declarations

* `Papers.«arxiv-2501.16506».tendsto_map_dbdRescaledBrokenLine_dirac_true` and
  `Papers.«arxiv-2501.16506».tendsto_map_dbdRescaledCadlag01_dirac_true`: unit-interval functional
  central limit theorems on `C(unitInterval, ℝ)` and `SkorokhodD01`.
* `Papers.«arxiv-2501.16506».tendstoInDistribution_dbdRescaledSkorokhod_dirac_true`,
  `Papers.«arxiv-2501.16506».tendstoInDistribution_dbdRescaledSkorokhod_dirac`,
  `Papers.«arxiv-2501.16506».tendstoInDistribution_dbdRescaledSkorokhod`, and
  `Papers.«arxiv-2501.16506».tendstoInDistribution_dbdRescaledSkorokhod_of_hasLaw`: Theorem 1
  (`\label{brownianthm}`, `\eqref{vformula}`), half-line Donsker invariance principle on
  `SkorokhodSpace ℝ` for arbitrary initial laws `ν` on `ℤ × Bool`.
* `Papers.«arxiv-2501.16506».tendsto_map_dbdRescaledMarginal` and
  `Papers.«arxiv-2501.16506».tendsto_map_dbdRescaledMarginal_of_hasLaw`: Theorem 1 fixed-time
  marginal convergence `Z_{M, t} → N(0, v * t)` in distribution.

## Source correspondence

* `nonrevtemp.tex`, Section 2 (`\label{sec-model}`, Theorem 1,
  `\label{brownianthm}`, `\eqref{vformula}`, lines 209–226) and Section 6 (`\label{sec-proof}`,
  lines 982–1015).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_16506

private lemma tendsto_measure_ge_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    (hf_meas : ∀ n, Measurable (f n))
    (hf : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ε ≤ f n ω}) atTop (𝓝 0) := by
  let B : ℕ → Set Ω := fun N ↦ ⋃ n ≥ N, {ω | ε ≤ f n ω}
  have hB_meas : ∀ N, MeasurableSet (B N) := fun N ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_Ici.preimage (hf_meas n)
  have hB_anti : Antitone B := fun _ _ hN ↦
    iUnion₂_mono' fun n hn ↦ ⟨n, hN.trans hn, Subset.rfl⟩
  have hInter_sub : (⋂ N, B N) ⊆ {ω | ¬ Tendsto (fun n ↦ f n ω) atTop (𝓝 0)} := by
    intro ω hω hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
    rcases mem_iUnion₂.mp (mem_iInter.mp hω N) with ⟨n, hn, hge⟩
    exact not_lt_of_ge hge (hN n hn)
  have hInter_null : P (⋂ N, B N) = 0 :=
    measure_mono_null hInter_sub (ae_iff.mp hf)
  have hB_lim : Tendsto (fun N ↦ P (B N)) atTop (𝓝 0) := by
    rw [← hInter_null]
    exact tendsto_measure_iInter_atTop (fun N ↦ (hB_meas N).nullMeasurableSet)
      hB_anti ⟨0, measure_ne_top P _⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim
    (fun _ ↦ zero_le) (fun N ↦ measure_mono
      (subset_iUnion₂ (s := fun n (_ : N ≤ n) ↦ {ω | ε ≤ f n ω}) N le_rfl))

private lemma measurable_finset_sup' {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have ha : Measurable (f a) := hf a (Finset.mem_cons_self a t)
    have ht : Measurable (fun ω ↦ t.sup' hne fun i ↦ f i ω) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simpa only [Finset.sup'_cons hne] using ha.max ht

private noncomputable def finRenewalDiff (c : unitInterval) (M : ℕ) (ω : DbdRegenOmega) : ℝ :=
  (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    (fun j ↦ |(renewalCountNat dbdCycleLenNN (j : ℝ≥0) ω : ℝ) / (M : ℝ) -
      c.1 * ((j : ℝ) / (M : ℝ))|) + c.1 / (M : ℝ)

private lemma measurable_finRenewalDiff (c : unitInterval) (M : ℕ) :
    Measurable (finRenewalDiff c M) := by
  refine (measurable_finset_sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    fun j _ ↦ ?_).add measurable_const
  exact continuous_abs.measurable.comp
    (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_renewalCountNat measurable_dbdCycleLenNN (j : ℝ≥0))).div_const _ |>.sub
      measurable_const)

private lemma sSup_renewalDiff_le_finRenewalDiff (c : unitInterval) {M : ℕ} (hM : 1 ≤ M)
    (ω : DbdRegenOmega) :
    (sSup (Set.range fun s : unitInterval ↦
      |(renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) -
        c.1 * s.1|)) ≤ finRenewalDiff c M ω := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let g : ℕ → ℝ := fun i ↦
    |(renewalCountNat dbdCycleLenNN (i : ℝ≥0) ω : ℝ) / (M : ℝ) - c.1 * ((i : ℝ) / (M : ℝ))|
  have h0_mem : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
  refine Real.iSup_le (fun s ↦ ?_) ?_
  · set j : ℕ := ⌊(M : ℝ) * s.1⌋₊
    have hj_le_M : j ≤ M :=
      Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg M) (unitInterval.le_one s))
    have hj_mem : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_M)
    have hcount_eq : renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal s) ω =
        renewalCountNat dbdCycleLenNN (j : ℝ≥0) ω := by
      have harr_iff : ∀ (n : ℕ) (x : ℝ≥0),
          arrival dbdCycleLenNN n ω ≤ x ↔
            dbdRegenCycleStop (fun k ω' ↦ dbdRegenG ω' k)
              (fun k ω' ↦ dbdRegenH ω' k) n ω ≤ ⌊(x : ℝ)⌋₊ := by
        intro n x
        rw [arrival_dbdCycleLenNN_eq, ← NNReal.coe_le_coe, NNReal.coe_natCast,
          Nat.le_floor_iff (NNReal.coe_nonneg x)]
      have hfl : ⌊(((M : ℝ≥0) * unitInterval.toNNReal s : ℝ≥0) : ℝ)⌋₊ = ⌊((j : ℝ≥0) : ℝ)⌋₊ := by
        simp [j]
      refine le_antisymm ?_ ?_ <;>
        rw [le_renewalCountNat_iff (tendsto_arrival_dbdCycleLenNN ω)]
      · have hle := arrival_renewalCountNat_le
          (tendsto_arrival_dbdCycleLenNN ω) ((M : ℝ≥0) * unitInterval.toNNReal s)
        rwa [harr_iff, ← hfl, ← harr_iff]
      · have hle := arrival_renewalCountNat_le (tendsto_arrival_dbdCycleLenNN ω) (j : ℝ≥0)
        rwa [harr_iff, hfl, ← harr_iff]
    have hj_div_le : (j : ℝ) / (M : ℝ) ≤ s.1 :=
      (div_le_iff₀' hM_pos).mpr
        (Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (unitInterval.nonneg s)))
    have hs_le_j1 : s.1 ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by
      refine (le_div_iff₀' hM_pos).mpr ?_
      have hlt := (Nat.lt_floor_add_one ((M : ℝ) * s.1)).le
      push_cast
      exact hlt
    have hc0 : 0 ≤ c.1 := unitInterval.nonneg c
    set a : ℝ := (renewalCountNat dbdCycleLenNN (j : ℝ≥0) ω : ℝ) / (M : ℝ)
    have hdiff_le : |a - c.1 * s.1| ≤ g j + c.1 / (M : ℝ) := by
      have htri : |a - c.1 * s.1| ≤
          |a - c.1 * ((j : ℝ) / (M : ℝ))| + |c.1 * (s.1 - (j : ℝ) / (M : ℝ))| := by
        calc |a - c.1 * s.1|
            = |(a - c.1 * ((j : ℝ) / (M : ℝ))) - c.1 * (s.1 - (j : ℝ) / (M : ℝ))| := by ring_nf
          _ ≤ |a - c.1 * ((j : ℝ) / (M : ℝ))| + |c.1 * (s.1 - (j : ℝ) / (M : ℝ))| :=
              abs_sub _ _
      have hstep : |c.1 * (s.1 - (j : ℝ) / (M : ℝ))| ≤ c.1 / (M : ℝ) := by
        rw [abs_mul, abs_of_nonneg hc0, abs_of_nonneg (sub_nonneg.mpr hj_div_le)]
        calc c.1 * (s.1 - (j : ℝ) / (M : ℝ))
            ≤ c.1 * (((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ)) := by gcongr
          _ = c.1 / (M : ℝ) := by push_cast; field_simp; ring
      dsimp only [g, a] at htri ⊢
      linarith
    rw [hcount_eq]
    have hsup_ge : g j ≤ (Finset.range (M + 1)).sup' ⟨0, h0_mem⟩ g :=
      Finset.le_sup' g hj_mem
    dsimp only [finRenewalDiff, g] at hsup_ge hdiff_le ⊢
    linarith
  · have hsup0 : 0 ≤ (Finset.range (M + 1)).sup' ⟨0, h0_mem⟩ g :=
      (abs_nonneg _).trans (Finset.le_sup' g h0_mem)
    dsimp only [finRenewalDiff, g] at hsup0 ⊢
    exact add_nonneg hsup0 (div_nonneg (unitInterval.nonneg c) hM_pos.le)

private lemma finRenewalDiff_le_sSup_add (c : unitInterval) {M : ℕ} (hM : 1 ≤ M)
    (ω : DbdRegenOmega) :
    finRenewalDiff c M ω ≤
      (sSup (Set.range fun s : unitInterval ↦
        |(renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) -
          c.1 * s.1|)) + c.1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbdd : BddAbove (Set.range fun s : unitInterval ↦
      |(renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) -
        c.1 * s.1|) := by
    refine ⟨1 + c.1, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hs_lt := renewalCountNat_dbdCycleLenNN_lt hM s ω
    have h0 : 0 ≤ (renewalCountNat dbdCycleLenNN
        ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) := by positivity
    have h1 : (renewalCountNat dbdCycleLenNN
        ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) ≤ 1 :=
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr hs_lt.le)
    have hcs0 : 0 ≤ c.1 * s.1 := mul_nonneg (unitInterval.nonneg c) (unitInterval.nonneg s)
    have hcs1 : c.1 * s.1 ≤ c.1 :=
      mul_le_of_le_one_right (unitInterval.nonneg c) (unitInterval.le_one s)
    rw [abs_le]
    constructor <;> linarith [unitInterval.nonneg c]
  have hsup : (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun j ↦ |(renewalCountNat dbdCycleLenNN (j : ℝ≥0) ω : ℝ) / (M : ℝ) -
        c.1 * ((j : ℝ) / (M : ℝ))|) ≤
      sSup (Set.range fun s : unitInterval ↦
        |(renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) -
          c.1 * s.1|) := by
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let u : unitInterval := ⟨(j : ℝ) / (M : ℝ), div_nonneg (Nat.cast_nonneg j) hM_pos.le,
      (div_le_one hM_pos).mpr hj_le⟩
    have hu_mul : (M : ℝ≥0) * unitInterval.toNNReal u = (j : ℝ≥0) := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_natCast, unitInterval.coe_toNNReal, u]
      exact mul_div_cancel₀ _ hM_pos.ne'
    have heq : |(renewalCountNat dbdCycleLenNN (j : ℝ≥0) ω : ℝ) / (M : ℝ) -
        c.1 * ((j : ℝ) / (M : ℝ))| =
        |(renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal u) ω : ℝ) / (M : ℝ) -
          c.1 * u.1| := by
      rw [hu_mul]
    rw [heq]
    exact le_csSup hbdd ⟨u, rfl⟩
  dsimp only [finRenewalDiff]
  linarith

/-! ### Unit-Interval Functional CLT from `(x₀, true)` -/

private lemma regenCycleDispWalk_tendsto (x₀ : ℤ) {A B C : ℝ≥0}
    (hABC : A + B + C = 1) (hC : 0 < C) :
    Tendsto
      (fun M : ℕ ↦ ((dbdRegenMeasure (Measure.dirac x₀) A B C).map
        (fun ω ↦ timeScale01 ⟨(C : ℝ) / 2, by positivity, by
          have h1 : (C : ℝ) ≤ (A : ℝ) + (B : ℝ) + (C : ℝ) :=
            by linarith [NNReal.coe_nonneg A, NNReal.coe_nonneg B]
          have hsum : (A : ℝ) + (B : ℝ) + (C : ℝ) = 1 := by exact_mod_cast hABC
          linarith⟩
          (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω))).toProbabilityMeasure)
      atTop (𝓝 (wienerMeasure (Real.toNNReal (dbdVolatility A B C)))) := by
  let P := dbdRegenMeasure (Measure.dirac x₀) A B C
  let v₀ : ℝ≥0 := Real.toNNReal (variance (dbdCycleDisp 0) P)
  let v : ℝ≥0 := Real.toNNReal (dbdVolatility A B C)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  let c : unitInterval := ⟨(C : ℝ) / 2, by positivity, by
    have h1 : (C : ℝ) ≤ (A : ℝ) + (B : ℝ) + (C : ℝ) :=
      by linarith [NNReal.coe_nonneg A, NNReal.coe_nonneg B]
    have hsum : (A : ℝ) + (B : ℝ) + (C : ℝ) = 1 := by exact_mod_cast hABC
    linarith⟩
  have hc_pos : 0 < c.1 := by dsimp [c]; positivity
  have hv₀_coe : variance (dbdCycleDisp 0) P = (v₀ : ℝ) :=
    (Real.coe_toNNReal _ (variance_nonneg _ _)).symm
  have hv₀_eq : v₀ * unitInterval.toNNReal c = v := by
    apply NNReal.coe_injective
    have hratio := variance_dbdCycleDisp_div_integral_dbdCycleLen (Measure.dirac x₀) hABC hC 0
    rw [integral_dbdCycleLen (Measure.dirac x₀) hABC hC 0] at hratio
    have hvar : variance (dbdCycleDisp 0) P = dbdVolatility A B C * (2 / (C : ℝ)) :=
      (div_eq_iff (div_pos zero_lt_two hC_pos).ne').mp hratio
    have hv_nonneg : 0 ≤ dbdVolatility A B C :=
      dbdVolatility_nonneg (NNReal.coe_nonneg A) (NNReal.coe_nonneg B) hC_pos
    simp only [NNReal.coe_mul, unitInterval.coe_toNNReal, v, c, ← hv₀_coe,
      Real.coe_toNNReal _ hv_nonneg]
    rw [hvar]
    field_simp
  have hdonsker : Tendsto
      (fun M : ℕ ↦ (P.map (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω'))).toProbabilityMeasure)
      atTop (𝓝 (wienerMeasure v₀)) :=
    (tendsto_donskerWalk_wienerMeasure (iIndepFun_dbdCycleDisp (Measure.dirac x₀) A B C)
      (identDistrib_dbdCycleDisp (Measure.dirac x₀) A B C)
      (memLp_dbdCycleDisp (Measure.dirac x₀) A B C 0)
      (integral_dbdCycleDisp (Measure.dirac x₀) hABC hC 0) hv₀_coe).congr
      fun M ↦ ProbabilityMeasure.toMeasure_injective rfl
  have hcont := (ProbabilityMeasure.continuous_map_of_measurable
    (continuous_timeScale01 c) (continuous_timeScale01 c).measurable).tendsto (wienerMeasure v₀)
  have hmap_w : (wienerMeasure v₀).map (timeScale01 c) = wienerMeasure v :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [ProbabilityMeasure.toMeasure_map]
      exact map_timeScale01_wienerMeasure hc_pos hv₀_eq)
  rw [hmap_w] at hcont
  refine (hcont.comp hdonsker).congr fun M ↦ ProbabilityMeasure.toMeasure_injective ?_
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map (continuous_timeScale01 c).measurable
    (measurable_donskerWalk fun k ↦ measurable_dbdCycleDisp k)

private lemma regenBrokenLine_slustky_err (x₀ : ℤ) {A B C : ℝ≥0}
    (hABC : A + B + C = 1) (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    let c : unitInterval := ⟨(C : ℝ) / 2, by positivity, by
      have h1 : (C : ℝ) ≤ (A : ℝ) + (B : ℝ) + (C : ℝ) :=
        by linarith [NNReal.coe_nonneg A, NNReal.coe_nonneg B]
      have hsum : (A : ℝ) + (B : ℝ) + (C : ℝ) = 1 := by exact_mod_cast hABC
      linarith⟩
    Tendsto (fun M : ℕ ↦ (dbdRegenMeasure (Measure.dirac x₀) A B C)
      {ω | ε ≤ dist (dbdRescaledBrokenLine (dbdCanonicalX ω) M)
        (timeScale01 c (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω))}) atTop (𝓝 0) := by
  intro c
  let P := dbdRegenMeasure (Measure.dirac x₀) A B C
  refine ENNReal.tendsto_atTop_zero.mpr fun η hη ↦ ?_
  obtain ⟨ηR, -, hηR_pos', hηR_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  have hηR_pos : 0 < ηR := ENNReal.ofReal_pos.mp hηR_pos'
  have hη4_pos : 0 < ηR / 4 := by linarith
  have hε4_pos : 0 < ε / 4 := by linarith
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := forall_modulusOfContinuity_donskerWalk_le
    (iIndepFun_dbdCycleDisp (Measure.dirac x₀) A B C)
    (identDistrib_dbdCycleDisp (Measure.dirac x₀) A B C)
    (memLp_dbdCycleDisp (Measure.dirac x₀) A B C 0)
    (integral_dbdCycleDisp (Measure.dirac x₀) hABC hC 0)
    hε4_pos ((ENNReal.ofReal_pos.mpr hη4_pos).ne')
  let E_unit : Set DbdRegenOmega :=
    {ω | ∀ t : ℕ, |dbdCanonicalX ω (t + 1) - dbdCanonicalX ω t| ≤ 1}
  have hE_unit_null : P E_unitᶜ = 0 :=
    ae_iff.mp (ae_dbdCanonicalX_unit_step (Measure.dirac x₀) A B C hABC hC)
  have hT2 : Tendsto (fun M : ℕ ↦ P {ω | ε / 4 ≤
      (√(M : ℝ))⁻¹ * (((Finset.range M).sup fun k ↦ dbdCycleLen k ω : ℕ) : ℝ)}) atTop (𝓝 0) :=
    tendsto_measure_intraCycle_overshoot_ge (Measure.dirac x₀) A B C hε4_pos
  have hT3_ae : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ (√(M : ℝ))⁻¹ * |(dbdRegenX₀ ω : ℝ)|) atTop (𝓝 0) :=
    Eventually.of_forall fun ω ↦ by
      simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const
          |(dbdRegenX₀ ω : ℝ)|
  have hT3 : Tendsto (fun M : ℕ ↦ P {ω | ε / 4 ≤ (√(M : ℝ))⁻¹ * |(dbdRegenX₀ ω : ℝ)|})
      atTop (𝓝 0) :=
    tendsto_measure_ge_of_ae_tendsto
      (fun M ↦ measurable_const.mul ((Measurable.of_discrete (f := fun x : ℤ ↦ |(x : ℝ)|)).comp
        measurable_dbdRegenX₀)) hT3_ae hε4_pos
  have hfin_ae : ∀ᵐ ω ∂P, Tendsto (fun M ↦ finRenewalDiff c M ω) atTop (𝓝 0) := by
    filter_upwards [ae_tendstoUniformly_renewalCountNat_div (Measure.dirac x₀) hABC hC] with ω hω
    have hsup_lim : Tendsto (fun M : ℕ ↦ sSup (Set.range fun s : unitInterval ↦
        |(renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) -
          c.1 * s.1|)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp hω (r / 2) (half_pos hr))
      refine ⟨N, fun M hM ↦ ?_⟩
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _))]
      have hle : (sSup (Set.range fun s : unitInterval ↦
          |(renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) -
            c.1 * s.1|)) ≤ r / 2 :=
        Real.iSup_le (fun s ↦ by
          have hNs := hN M hM s
          rw [Real.dist_eq, abs_sub_comm] at hNs
          exact hNs.le) (by positivity)
      linarith
    have hc_lim : Tendsto (fun M : ℕ ↦ c.1 / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h0_add : (0 : ℝ) + 0 = 0 := add_zero 0
    rw [← h0_add]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsup_lim.add hc_lim)
      (Eventually.of_forall fun M ↦ ?_) ?_
    · dsimp only [finRenewalDiff]
      exact add_le_add ((abs_nonneg _).trans
        (Finset.le_sup' (s := Finset.range (M + 1))
          (f := fun j ↦ |(renewalCountNat dbdCycleLenNN (j : ℝ≥0) ω : ℝ) / (M : ℝ) -
            c.1 * ((j : ℝ) / (M : ℝ))|) (Finset.mem_range.mpr (Nat.succ_pos M))))
        (div_nonneg (unitInterval.nonneg c) (Nat.cast_nonneg M))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      exact finRenewalDiff_le_sSup_add c hM ω
  have hT4_fin : Tendsto (fun M : ℕ ↦ P {ω | δ ≤ finRenewalDiff c M ω}) atTop (𝓝 0) :=
    tendsto_measure_ge_of_ae_tendsto (measurable_finRenewalDiff c) hfin_ae hδ_pos
  have h1_ev : ∀ᶠ M : ℕ in atTop, (√(M : ℝ))⁻¹ < ε / 4 :=
    (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually (Iio_mem_nhds hε4_pos)
  have h2_ev : ∀ᶠ M : ℕ in atTop, P {ω | ε / 4 ≤
      (√(M : ℝ))⁻¹ * (((Finset.range M).sup fun k ↦ dbdCycleLen k ω : ℕ) : ℝ)} <
      ENNReal.ofReal (ηR / 4) :=
    hT2.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη4_pos))
  have h3_ev : ∀ᶠ M : ℕ in atTop, P {ω | ε / 4 ≤ (√(M : ℝ))⁻¹ * |(dbdRegenX₀ ω : ℝ)|} <
      ENNReal.ofReal (ηR / 4) :=
    hT3.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη4_pos))
  have h4_ev : ∀ᶠ M : ℕ in atTop, P {ω | δ ≤ finRenewalDiff c M ω} <
      ENNReal.ofReal (ηR / 4) :=
    hT4_fin.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη4_pos))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_ge_atTop (1 : ℕ) |>.and (h1_ev.and (h2_ev.and (h3_ev.and h4_ev))))
  refine ⟨N₀, fun M hMN₀ ↦ ?_⟩
  rcases hN₀ M hMN₀ with ⟨hM, h1, h2, h3, h4⟩
  have hsub : {ω | ε ≤ dist (dbdRescaledBrokenLine (dbdCanonicalX ω) M)
      (timeScale01 c (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω))} ⊆
      E_unitᶜ ∪
      {ω | ε / 4 ≤ (√(M : ℝ))⁻¹ * (((Finset.range M).sup fun k ↦ dbdCycleLen k ω : ℕ) : ℝ)} ∪
      {ω | ε / 4 ≤ (√(M : ℝ))⁻¹ * |(dbdRegenX₀ ω : ℝ)|} ∪
      {ω | δ ≤ finRenewalDiff c M ω} ∪
      {ω | ε / 4 ≤ (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω).modulusOfContinuity δ} := by
    intro ω hω
    by_cases hunit : ω ∈ E_unit
    · have hdist := hω.trans (dist_dbdRescaledBrokenLine_timeScale01_le hM c hunit)
      by_cases h2' : ε / 4 ≤
          (√(M : ℝ))⁻¹ * (((Finset.range M).sup fun k ↦ dbdCycleLen k ω : ℕ) : ℝ)
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2')))
      · by_cases h3' : ε / 4 ≤ (√(M : ℝ))⁻¹ * |(dbdRegenX₀ ω : ℝ)|
        · exact Or.inl (Or.inl (Or.inr h3'))
        · by_cases h4' : δ ≤ finRenewalDiff c M ω
          · exact Or.inl (Or.inr h4')
          · refine Or.inr ?_
            push Not at h2' h3' h4'
            have hmod_le : (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω).modulusOfContinuity
                (sSup (Set.range fun s : unitInterval ↦
                  |(renewalCountNat dbdCycleLenNN
                    ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) - c.1 * s.1|)) ≤
                (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω).modulusOfContinuity δ :=
              ContinuousMap.modulusOfContinuity_mono _
                ((sSup_renewalDiff_le_finRenewalDiff c hM ω).trans h4'.le)
            dsimp only [Set.mem_ofPred_eq] at hdist ⊢
            linarith
    · exact Or.inl (Or.inl (Or.inl (Or.inl hunit)))
  have hmod_bound :
      P {ω | ε / 4 ≤ (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω).modulusOfContinuity δ} ≤
        ENNReal.ofReal (ηR / 4) := by
    have heq : {ω | ε / 4 ≤
        (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω).modulusOfContinuity δ} =
        (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω')) ⁻¹'
          {γ : C(unitInterval, ℝ) | ε / 4 ≤ γ.modulusOfContinuity δ} := rfl
    rw [heq, ← Measure.map_apply
      (measurable_donskerWalk fun k ↦ measurable_dbdCycleDisp k)
      ((isClosed_le continuous_const
        (ContinuousMap.continuous_modulusOfContinuity δ)).measurableSet)]
    exact hδ_unif M
  have hunion_le : P {ω | ε ≤ dist (dbdRescaledBrokenLine (dbdCanonicalX ω) M)
      (timeScale01 c (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω))} ≤
      P E_unitᶜ +
      P {ω | ε / 4 ≤ (√(M : ℝ))⁻¹ * (((Finset.range M).sup fun k ↦ dbdCycleLen k ω : ℕ) : ℝ)} +
      P {ω | ε / 4 ≤ (√(M : ℝ))⁻¹ * |(dbdRegenX₀ ω : ℝ)|} +
      P {ω | δ ≤ finRenewalDiff c M ω} +
      P {ω | ε / 4 ≤ (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω).modulusOfContinuity δ} := by
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    exact measure_union_le _ _
  have hsum_lt : ENNReal.ofReal (ηR / 4) + ENNReal.ofReal (ηR / 4) +
      ENNReal.ofReal (ηR / 4) + ENNReal.ofReal (ηR / 4) < η := by
    have h4eq : ENNReal.ofReal (ηR / 4) + ENNReal.ofReal (ηR / 4) +
        ENNReal.ofReal (ηR / 4) + ENNReal.ofReal (ηR / 4) = ENNReal.ofReal ηR := by
      rw [← ENNReal.ofReal_add hη4_pos.le hη4_pos.le,
        ← ENNReal.ofReal_add (by positivity) hη4_pos.le,
        ← ENNReal.ofReal_add (by positivity) hη4_pos.le]
      congr 1; ring
    rw [h4eq]; exact hηR_lt
  exact (hunion_le.trans (by
    rw [hE_unit_null, zero_add]
    exact add_le_add (add_le_add (add_le_add h2.le h3.le) h4.le) hmod_bound)).trans hsum_lt.le

theorem tendsto_map_dbdRescaledBrokenLine_dirac_true (x₀ : ℤ) {A B C : ℝ≥0}
    (hABC : A + B + C = 1) (hC : 0 < C) :
    Tendsto
      (fun M : ℕ ↦ ((markovChainLaw (Measure.dirac (x₀, true)) (dbdKernel A B C hABC)).map
        (fun z ↦ dbdRescaledBrokenLine (fun k ↦ (z k).1) M)).toProbabilityMeasure)
      atTop (𝓝 (wienerMeasure (Real.toNNReal (dbdVolatility A B C)))) := by
  let P := dbdRegenMeasure (Measure.dirac x₀) A B C
  let v : ℝ≥0 := Real.toNNReal (dbdVolatility A B C)
  let c : unitInterval := ⟨(C : ℝ) / 2, by positivity, by
    have h1 : (C : ℝ) ≤ (A : ℝ) + (B : ℝ) + (C : ℝ) :=
      by linarith [NNReal.coe_nonneg A, NNReal.coe_nonneg B]
    have hsum : (A : ℝ) + (B : ℝ) + (C : ℝ) = 1 := by exact_mod_cast hABC
    linarith⟩
  let W : ℕ → DbdRegenOmega → C(unitInterval, ℝ) :=
    fun M ω ↦ timeScale01 c (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω)
  have hW_meas : ∀ M, AEMeasurable (W M) P := fun M ↦
    ((continuous_timeScale01 c).measurable.comp
      (measurable_donskerWalk fun k ↦ measurable_dbdCycleDisp k)).aemeasurable
  have hlaw := hasLaw_dbdRegenPath (Measure.dirac x₀) A B C hABC hC
  have hX_meas : ∀ M, AEMeasurable (fun ω ↦ dbdRescaledBrokenLine (dbdCanonicalX ω) M) P := fun M ↦
    (measurable_dbdRescaledBrokenLine M).comp_aemeasurable hlaw.aemeasurable
  have hId : TendstoInDistribution W atTop (id : C(unitInterval, ℝ) → C(unitInterval, ℝ))
      (fun _ ↦ P) (wienerMeasure v : Measure C(unitInterval, ℝ)) :=
    { forall_aemeasurable := hW_meas
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        have hid : (⟨(wienerMeasure v : Measure C(unitInterval, ℝ)).map id, inferInstance⟩ :
            ProbabilityMeasure C(unitInterval, ℝ)) = wienerMeasure v :=
          ProbabilityMeasure.toMeasure_injective (by simp)
        rw [hid]
        exact (regenCycleDispWalk_tendsto x₀ hABC hC).congr
          fun M ↦ ProbabilityMeasure.toMeasure_injective rfl }
  have hSlutsky := tendstoInDistribution_of_tendsto_measure_dist_ge' hId hX_meas
    fun ε hε ↦ regenBrokenLine_slustky_err x₀ hABC hC hε
  have hlim := hSlutsky.tendsto
  have hid : (⟨(wienerMeasure v : Measure C(unitInterval, ℝ)).map id, inferInstance⟩ :
      ProbabilityMeasure C(unitInterval, ℝ)) = wienerMeasure v :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  rw [hid] at hlim
  refine hlim.congr fun M ↦ ProbabilityMeasure.toMeasure_injective ?_
  have hlaw_eq : markovChainLaw (Measure.dirac (x₀, true)) (dbdKernel A B C hABC) =
      P.map (fun ω t ↦ dbdRegenPath dbdRegenX₀ (fun n ω' ↦ dbdRegenG ω' n)
        (fun n ω' ↦ dbdRegenH ω' n) (fun n i ω' ↦ dbdRegenE ω' n i)
        (fun n i ω' ↦ dbdRegenF ω' n i) t ω) := by
    have h1 := hlaw.map_eq
    simpa [Measure.dirac_prod_dirac] using h1.symm
  change P.map (fun ω ↦ dbdRescaledBrokenLine (dbdCanonicalX ω) M) =
    (markovChainLaw (Measure.dirac (x₀, true)) (dbdKernel A B C hABC)).map
      (fun z ↦ dbdRescaledBrokenLine (fun k ↦ (z k).1) M)
  rw [hlaw_eq,
    AEMeasurable.map_map_of_aemeasurable (measurable_dbdRescaledBrokenLine M).aemeasurable
      hlaw.aemeasurable]
  rfl

theorem tendsto_map_dbdRescaledCadlag01_dirac_true (x₀ : ℤ) {A B C : ℝ≥0}
    (hABC : A + B + C = 1) (hC : 0 < C) :
    Tendsto
      (fun M : ℕ ↦ ((markovChainLaw (Measure.dirac (x₀, true)) (dbdKernel A B C hABC)).map
        (fun z ↦ dbdRescaledCadlag01 (fun k ↦ (z k).1) M)).toProbabilityMeasure)
      atTop (𝓝 ((wienerMeasure (Real.toNNReal (dbdVolatility A B C))).map
        SkorokhodD01.ofContinuous)) := by
  let P := markovChainLaw (Measure.dirac (x₀, true)) (dbdKernel A B C hABC)
  let νW := wienerMeasure (Real.toNNReal (dbdVolatility A B C))
  have hofC_cont : Continuous SkorokhodD01.ofContinuous :=
    Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦
      (dist_le_sup_abs (SkorokhodD01.ofContinuous g)
        (SkorokhodD01.ofContinuous f) dist_nonneg fun t ↦ by
          simpa only [SkorokhodD01.ofContinuous_apply, Real.dist_eq] using
            @ContinuousMap.dist_apply_le_dist unitInterval ℝ _ _ _ g f t).trans_lt hg⟩
  have hbroken : Tendsto (fun M : ℕ ↦ (P.map (fun z ↦
      SkorokhodD01.ofContinuous (dbdRescaledBrokenLine (fun k ↦ (z k).1) M))).toProbabilityMeasure)
      atTop (𝓝 (νW.map SkorokhodD01.ofContinuous)) := by
    have hcont := (ProbabilityMeasure.continuous_map_of_measurable
      hofC_cont hofC_cont.measurable).tendsto νW
    refine (hcont.comp (tendsto_map_dbdRescaledBrokenLine_dirac_true x₀ hABC hC)).congr
      fun M ↦ ProbabilityMeasure.toMeasure_injective ?_
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hofC_cont.measurable (measurable_dbdRescaledBrokenLine M)
  have hId : TendstoInDistribution
      (fun M (z : ℕ → ℤ × Bool) ↦
        SkorokhodD01.ofContinuous (dbdRescaledBrokenLine (fun k ↦ (z k).1) M))
      atTop (id : SkorokhodD01 → SkorokhodD01) (fun _ ↦ P)
      ((νW.map SkorokhodD01.ofContinuous : ProbabilityMeasure SkorokhodD01) :
        Measure SkorokhodD01) :=
    { forall_aemeasurable := fun M ↦
        (hofC_cont.measurable.comp (measurable_dbdRescaledBrokenLine M)).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        have hid : (⟨((νW.map SkorokhodD01.ofContinuous : ProbabilityMeasure SkorokhodD01) :
            Measure SkorokhodD01).map id, inferInstance⟩ : ProbabilityMeasure SkorokhodD01) =
            νW.map SkorokhodD01.ofContinuous := ProbabilityMeasure.toMeasure_injective (by simp)
        rw [hid]
        exact hbroken.congr fun M ↦ ProbabilityMeasure.toMeasure_injective rfl }
  have hSlutsky := tendstoInDistribution_of_tendsto_measure_dist_ge' hId
    (fun M ↦ (measurable_dbdRescaledCadlag01 M).aemeasurable) fun ε hε ↦ ?_
  · have hlim := hSlutsky.tendsto
    have hid : (⟨((νW.map SkorokhodD01.ofContinuous : ProbabilityMeasure SkorokhodD01) :
        Measure SkorokhodD01).map id, inferInstance⟩ : ProbabilityMeasure SkorokhodD01) =
        νW.map SkorokhodD01.ofContinuous := ProbabilityMeasure.toMeasure_injective (by simp)
    rw [hid] at hlim
    exact hlim.congr fun M ↦ ProbabilityMeasure.toMeasure_injective rfl
  · refine ENNReal.tendsto_atTop_zero.mpr fun η hη ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (Iio_mem_nhds hε)
    have hunit_null : P {z : ℕ → ℤ × Bool | ∀ t : ℕ, |(z (t + 1)).1 - (z t).1| ≤ 1}ᶜ = 0 :=
      ae_iff.mp (ae_markovChainLaw_unit_step (Measure.dirac (x₀, true)) A B C hABC)
    refine ⟨N, fun M hMN ↦ ?_⟩
    have hM := hN M hMN
    have hsub : {z : ℕ → ℤ × Bool | ε ≤ dist (dbdRescaledCadlag01 (fun k ↦ (z k).1) M)
        (SkorokhodD01.ofContinuous (dbdRescaledBrokenLine (fun k ↦ (z k).1) M))} ⊆
        {z : ℕ → ℤ × Bool | ∀ t : ℕ, |(z (t + 1)).1 - (z t).1| ≤ 1}ᶜ := by
      intro z hz hunit
      have hle := dist_dbdRescaledCadlag01_ofContinuous_le (X := fun k ↦ (z k).1) (M := M)
        fun k _ ↦ hunit k
      dsimp only [Set.mem_ofPred_eq] at hz
      dsimp only [Function.comp_apply] at hM
      linarith
    exact (measure_mono hsub).trans (by rw [hunit_null]; exact zero_le)

/-! ### Half-Line Functional CLT on `SkorokhodSpace ℝ` from `(x₀, true)` -/

/-- Continuous extension/time-stretching map from `C(unitInterval, ℝ)` to `C(ℝ≥0, ℝ)` sending
`η` to `t ↦ √(m + 1) * η(projIcc 0 1 (t / (m + 1)))`. -/
noncomputable def stretch01 (m : ℕ) (η : C(unitInterval, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t : ℝ≥0 ↦ √((m + 1 : ℕ) : ℝ) *
    η (Set.projIcc 0 1 zero_le_one ((t : ℝ) / ((m + 1 : ℕ) : ℝ))), by fun_prop⟩

@[simp]
theorem stretch01_apply (m : ℕ) (η : C(unitInterval, ℝ)) (t : ℝ≥0) :
    stretch01 m η t =
      √((m + 1 : ℕ) : ℝ) * η (Set.projIcc 0 1 zero_le_one ((t : ℝ) / ((m + 1 : ℕ) : ℝ))) := rfl

theorem continuous_stretch01 (m : ℕ) : Continuous (stretch01 m) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hc : Continuous (fun p : C(unitInterval, ℝ) × ℝ≥0 ↦
      (p.1, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) / ((m + 1 : ℕ) : ℝ)))) := by fun_prop
  exact continuous_const.mul (continuous_eval.comp hc)

theorem map_stretch01_wienerMeasure (m : ℕ) (v : ℝ≥0) :
    (wienerMeasure v : Measure C(unitInterval, ℝ)).map (stretch01 m) =
      canonicalWienerMeasure.map
        (fun γ : C(ℝ≥0, ℝ) ↦ pathStop ((m + 1 : ℕ) : ℝ≥0) ((√(v : ℝ)) • γ)) := by
  let c₀ : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0)
  have hc₀_ne : c₀ ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  let Bm : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ (√(c₀ : ℝ))⁻¹ * γ (c₀ * t)
  have hBm_cont : ∀ γ : C(ℝ≥0, ℝ), Continuous (fun t ↦ Bm t γ) := fun γ ↦ by fun_prop
  have hBm : IsPreBrownianReal Bm canonicalWienerMeasure :=
    isPreBrownianReal_eval_canonicalWienerMeasure.smul hc₀_ne
  have hW1 : canonicalWienerMeasure.map (unitIntervalRestrict Bm hBm_cont) =
      (wienerMeasure 1 : Measure C(unitInterval, ℝ)) :=
    (hBm.isWienerMeasure_map_unitIntervalRestrict hBm_cont).eq_of_isWienerMeasure
      (isWienerMeasure_wienerMeasure 1)
  let Φv : C(ℝ≥0, ℝ) → C(unitInterval, ℝ) :=
    fun γ ↦ (√(v : ℝ)) • unitIntervalRestrict Bm hBm_cont γ
  have hΦv_meas : Measurable Φv :=
    (continuous_const_smul (√(v : ℝ))).measurable.comp
      (measurable_unitIntervalRestrict hBm_cont fun t ↦
        measurable_const.mul (ContinuousMap.measurable_eval (c₀ * t)))
  have hWv : canonicalWienerMeasure.map Φv = (wienerMeasure v : Measure C(unitInterval, ℝ)) := by
    rw [show Φv = (fun η : C(unitInterval, ℝ) ↦ (√(v : ℝ)) • η) ∘
          unitIntervalRestrict Bm hBm_cont from rfl,
      ← Measure.map_map (continuous_const_smul _).measurable
        (measurable_unitIntervalRestrict hBm_cont fun t ↦
          measurable_const.mul (ContinuousMap.measurable_eval (c₀ * t))),
      hW1, coe_map_smul_wienerMeasure 1 (√(v : ℝ))]
    congr 1; ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hcomp : stretch01 m ∘ Φv =
      fun γ : C(ℝ≥0, ℝ) ↦ pathStop ((m + 1 : ℕ) : ℝ≥0) ((√(v : ℝ)) • γ) := by
    ext γ t
    let u : unitInterval := Set.projIcc 0 1 zero_le_one ((t : ℝ) / ((m + 1 : ℕ) : ℝ))
    have hval1 : (stretch01 m ∘ Φv) γ t =
        √((m + 1 : ℕ) : ℝ) * (√(v : ℝ) * ((√((m + 1 : ℕ) : ℝ))⁻¹ *
          γ (c₀ * unitInterval.toNNReal u))) := by
      rw [Function.comp_apply, stretch01_apply, ContinuousMap.smul_apply, smul_eq_mul,
        unitIntervalRestrict_apply]
      dsimp only [Bm, c₀, u]
      rfl
    rw [hval1, pathStop_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have hne : √((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hcancel : ∀ r : ℝ,
        √((m + 1 : ℕ) : ℝ) * (√(v : ℝ) * ((√((m + 1 : ℕ) : ℝ))⁻¹ * r)) = √(v : ℝ) * r := fun r ↦ by
      calc √((m + 1 : ℕ) : ℝ) * (√(v : ℝ) * ((√((m + 1 : ℕ) : ℝ))⁻¹ * r))
          = (√((m + 1 : ℕ) : ℝ) * (√((m + 1 : ℕ) : ℝ))⁻¹) * (√(v : ℝ) * r) := by ring
        _ = 1 * (√(v : ℝ) * r) := by rw [mul_inv_cancel₀ hne]
        _ = √(v : ℝ) * r := one_mul _
    rw [hcancel]
    congr 2
    apply NNReal.coe_injective
    rcases le_total t ((m + 1 : ℕ) : ℝ≥0) with hle | hge
    · have hmem : (t : ℝ) / ((m + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (NNReal.coe_nonneg t) hm_pos.le,
          (div_le_one hm_pos).mpr (by exact_mod_cast hle)⟩
      rw [min_eq_left hle]
      simp only [NNReal.coe_mul, unitInterval.coe_toNNReal, c₀, NNReal.coe_natCast, u,
        Set.projIcc_of_mem zero_le_one hmem]
      exact mul_div_cancel₀ _ hm_pos.ne'
    · have h1 : (1 : ℝ) ≤ (t : ℝ) / ((m + 1 : ℕ) : ℝ) :=
        (one_le_div hm_pos).mpr (by exact_mod_cast hge)
      rw [min_eq_right hge]
      simp only [NNReal.coe_mul, unitInterval.coe_toNNReal, c₀, NNReal.coe_natCast, u,
        Set.projIcc_of_right_le zero_le_one h1, mul_one]
  rw [← hWv, Measure.map_map (continuous_stretch01 m).measurable hΦv_meas, hcomp]

theorem tendstoInDistribution_dbdRescaledSkorokhod_dirac_true (x₀ : ℤ) {A B C : ℝ≥0}
    (hABC : A + B + C = 1) (hC : 0 < C) :
    TendstoInDistribution
      (fun M (z : ℕ → ℤ × Bool) ↦ dbdRescaledSkorokhod (fun k ↦ (z k).1) M)
      atTop
      (SkorokhodSpace.ofContinuous ∘
        fun γ : C(ℝ≥0, ℝ) ↦ (√(Real.toNNReal (dbdVolatility A B C) : ℝ)) • γ)
      (fun _ ↦ markovChainLaw (Measure.dirac (x₀, true)) (dbdKernel A B C hABC))
      canonicalWienerMeasure := by
  let P := markovChainLaw (Measure.dirac (x₀, true)) (dbdKernel A B C hABC)
  let v : ℝ≥0 := Real.toNNReal (dbdVolatility A B C)
  let X : ℕ → (ℕ → ℤ × Bool) → SkorokhodSpace ℝ :=
    fun M z ↦ dbdRescaledSkorokhod (fun k ↦ (z k).1) M
  let Y : ℕ → ℕ → (ℕ → ℤ × Bool) → C(ℝ≥0, ℝ) :=
    fun m M z ↦ stretch01 m (dbdRescaledBrokenLine (fun k ↦ (z k).1) ((m + 1) * M))
  let Zseq : ℕ → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) :=
    fun m γ ↦ pathStop ((m + 1 : ℕ) : ℝ≥0) ((√(v : ℝ)) • γ)
  let Z : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun γ ↦ (√(v : ℝ)) • γ
  refine tendstoInDistribution_skorokhod_of_cutoff_approx (Y := Y) (Zseq := Zseq) (Z := Z)
    (fun M ↦ (measurable_dbdRescaledSkorokhod M).aemeasurable) ?_ ?_ ?_
  · intro m
    have hY_meas : ∀ M, AEMeasurable (Y m M) P := fun M ↦
      ((continuous_stretch01 m).measurable.comp
        (measurable_dbdRescaledBrokenLine ((m + 1) * M))).aemeasurable
    have hZseq_meas : AEMeasurable (Zseq m) canonicalWienerMeasure :=
      ((continuous_pathStop _).comp (continuous_const_smul _)).measurable.aemeasurable
    refine ⟨hY_meas, hZseq_meas, ?_⟩
    have hsub : Tendsto (fun M : ℕ ↦ (m + 1) * M) atTop atTop :=
      tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_left M (Nat.succ_pos m)) tendsto_id
    have hbroken := (tendsto_map_dbdRescaledBrokenLine_dirac_true x₀ hABC hC).comp hsub
    have hcont := ProbabilityMeasure.continuous_map_of_measurable
      (continuous_stretch01 m) (continuous_stretch01 m).measurable
    have hlim_m := (hcont.tendsto (wienerMeasure v)).comp hbroken
    have htarget : (⟨canonicalWienerMeasure.map (Zseq m), inferInstance⟩ :
        ProbabilityMeasure C(ℝ≥0, ℝ)) = (wienerMeasure v).map (stretch01 m) :=
      ProbabilityMeasure.toMeasure_injective (by
        rw [ProbabilityMeasure.toMeasure_map]
        exact (map_stretch01_wienerMeasure m v).symm)
    rw [htarget]
    refine hlim_m.congr fun M ↦ ProbabilityMeasure.toMeasure_injective ?_
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
    change ((P.map (fun z ↦ dbdRescaledBrokenLine (fun k ↦ (z k).1) ((m + 1) * M))).map
        (stretch01 m)) = P.map (Y m M)
    exact Measure.map_map (continuous_stretch01 m).measurable
      (measurable_dbdRescaledBrokenLine ((m + 1) * M))
  · have hZseq_meas : ∀ m, AEMeasurable (Zseq m) canonicalWienerMeasure := fun m ↦
      ((continuous_pathStop _).comp (continuous_const_smul _)).measurable.aemeasurable
    have hZ_meas : AEMeasurable Z canonicalWienerMeasure :=
      (continuous_const_smul _).measurable.aemeasurable
    refine ⟨hZseq_meas, hZ_meas, ?_⟩
    have hseq := ProbabilityMeasure.tendsto_map_seq_of_ae_tendsto
      (μs := fun _ : ℕ ↦ canonicalWienerMeasure.toProbabilityMeasure)
      (μ := canonicalWienerMeasure.toProbabilityMeasure)
      (Φn := Zseq) (Φ := Z) tendsto_const_nhds
      (fun m ↦ hZseq_meas m) hZ_meas (Eventually.of_forall fun γ u hu ↦ ?_)
    · refine hseq.congr fun m ↦ ProbabilityMeasure.toMeasure_injective rfl
    · have hu_smul : Tendsto (fun m : ℕ ↦ (√(v : ℝ)) • u m) atTop (𝓝 ((√(v : ℝ)) • γ)) :=
        ((continuous_const_smul (√(v : ℝ))).tendsto γ).comp hu
      rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
        tendstoLocallyUniformly_iff_forall_isCompact] at hu_smul ⊢
      intro K hK
      obtain ⟨T, hT⟩ := hK.bddAbove
      obtain ⟨N, hN⟩ := exists_nat_ge T
      refine (hu_smul K hK).congr ?_
      filter_upwards [eventually_ge_atTop N] with m hm t htK
      have hle : t ≤ ((m + 1 : ℕ) : ℝ≥0) := by
        have htT : t ≤ T := hT htK
        have hm' : T ≤ ((m + 1 : ℕ) : ℝ≥0) :=
          hN.trans (Nat.cast_le.mpr (hm.trans (Nat.le_succ m)))
        exact htT.trans hm'
      change √(v : ℝ) * u m t = √(v : ℝ) * u m (min t ((m + 1 : ℕ) : ℝ≥0))
      rw [min_eq_left hle]
  · intro T ε hε η hη
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge T
    refine ⟨m₀, fun m hm ↦ ?_⟩
    have hTm : T ≤ ((m + 1 : ℕ) : ℝ≥0) :=
      hm₀.trans (Nat.cast_le.mpr (hm.trans (Nat.le_succ m)))
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h1_ev : ∀ᶠ M : ℕ in atTop, (√(M : ℝ))⁻¹ < ε :=
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually (Iio_mem_nhds hε)
    have hunit_null : P {z : ℕ → ℤ × Bool | ∀ k : ℕ, |(z (k + 1)).1 - (z k).1| ≤ 1}ᶜ = 0 :=
      ae_iff.mp (ae_markovChainLaw_unit_step (Measure.dirac (x₀, true)) A B C hABC)
    filter_upwards [eventually_ge_atTop (1 : ℕ), h1_ev] with M hM hM_eps
    have hsub : {z : ℕ → ℤ × Bool | ∃ t ≤ T, ε ≤ dist (X M z t) (Y m M z t)} ⊆
        {z : ℕ → ℤ × Bool | ∀ k : ℕ, |(z (k + 1)).1 - (z k).1| ≤ 1}ᶜ := by
      rintro z ⟨t, htT, hdist⟩ hunit
      have ht_m : t ≤ ((m + 1 : ℕ) : ℝ≥0) := htT.trans hTm
      have hu_mem : (t : ℝ) / ((m + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (NNReal.coe_nonneg t) hm_pos.le,
          (div_le_one hm_pos).mpr (by exact_mod_cast ht_m)⟩
      let u : unitInterval := ⟨(t : ℝ) / ((m + 1 : ℕ) : ℝ), hu_mem⟩
      let N : ℕ := (m + 1) * M
      have hN_mul : (N : ℝ) * (u : ℝ) = (M : ℝ) * (t : ℝ) := by
        simp only [N, u, Nat.cast_mul]
        rw [mul_comm ((m + 1 : ℕ) : ℝ) (M : ℝ), mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
      have hsqrt_N : √((m + 1 : ℕ) : ℝ) * (√(N : ℝ))⁻¹ = (√(M : ℝ))⁻¹ := by
        have hne : √((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        simp only [N, Nat.cast_mul, Real.sqrt_mul hm_pos.le, mul_inv]
        calc √((m + 1 : ℕ) : ℝ) * ((√((m + 1 : ℕ) : ℝ))⁻¹ * (√(M : ℝ))⁻¹)
            = (√((m + 1 : ℕ) : ℝ) * (√((m + 1 : ℕ) : ℝ))⁻¹) * (√(M : ℝ))⁻¹ := by ring
          _ = 1 * (√(M : ℝ))⁻¹ := by rw [mul_inv_cancel₀ hne]
          _ = (√(M : ℝ))⁻¹ := one_mul _
      set k : ℕ := ⌊(N : ℝ) * (u : ℝ)⌋₊
      have hk_eq : ⌊(M : ℝ) * (t : ℝ)⌋₊ = k := by rw [← hN_mul]
      have hXt : X M z t = (√(M : ℝ))⁻¹ * ((z k).1 : ℝ) := by
        simp [X, dbdRescaledSkorokhod_apply, hk_eq]
      have hYt : Y m M z t = √((m + 1 : ℕ) : ℝ) * dbdRescaledBrokenLine (fun j ↦ (z j).1) N u := by
        simp only [Y, stretch01_apply, Set.projIcc_of_mem zero_le_one hu_mem]
        rfl
      have hbl_diff : |(√(N : ℝ))⁻¹ * ((z k).1 : ℝ) -
          dbdRescaledBrokenLine (fun j ↦ (z j).1) N u| ≤ (√(N : ℝ))⁻¹ := by
        rw [dbdRescaledBrokenLine_apply, brokenLine_apply]
        have hsum : ∑ j ∈ Finset.range k,
            (√(N : ℝ))⁻¹ * (((z (j + 1)).1 : ℝ) - ((z j).1 : ℝ)) =
            (√(N : ℝ))⁻¹ * (((z k).1 : ℝ) - ((z 0).1 : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ ((z j).1 : ℝ))]
        rw [hsum, smul_eq_mul]
        have heq : (√(N : ℝ))⁻¹ * ((z k).1 : ℝ) -
            ((√(N : ℝ))⁻¹ * ((z 0).1 : ℝ) + ((√(N : ℝ))⁻¹ * (((z k).1 : ℝ) - ((z 0).1 : ℝ)) +
              ((N : ℝ) * (u : ℝ) - (k : ℝ)) *
                ((√(N : ℝ))⁻¹ * (((z (k + 1)).1 : ℝ) - ((z k).1 : ℝ))))) =
            -((N : ℝ) * (u : ℝ) - (k : ℝ)) *
              ((√(N : ℝ))⁻¹ * (((z (k + 1)).1 : ℝ) - ((z k).1 : ℝ))) := by ring
        rw [heq, abs_mul, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have hθ0 : 0 ≤ (N : ℝ) * (u : ℝ) - (k : ℝ) :=
          sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg u)))
        have hθ1 : (N : ℝ) * (u : ℝ) - (k : ℝ) ≤ 1 :=
          (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
        have hs : |((z (k + 1)).1 : ℝ) - ((z k).1 : ℝ)| ≤ 1 := by exact_mod_cast hunit k
        rw [abs_of_nonneg hθ0]
        calc ((N : ℝ) * (u : ℝ) - (k : ℝ)) *
              ((√(N : ℝ))⁻¹ * |((z (k + 1)).1 : ℝ) - ((z k).1 : ℝ)|)
            ≤ 1 * ((√(N : ℝ))⁻¹ * 1) := by gcongr
          _ = (√(N : ℝ))⁻¹ := by ring
      have hdist_le : dist (X M z t) (Y m M z t) ≤ (√(M : ℝ))⁻¹ := by
        rw [hXt, hYt, Real.dist_eq]
        have hfactor : (√(M : ℝ))⁻¹ * ((z k).1 : ℝ) -
            √((m + 1 : ℕ) : ℝ) * dbdRescaledBrokenLine (fun j ↦ (z j).1) N u =
            √((m + 1 : ℕ) : ℝ) *
              ((√(N : ℝ))⁻¹ * ((z k).1 : ℝ) - dbdRescaledBrokenLine (fun j ↦ (z j).1) N u) := by
          rw [← hsqrt_N]; ring
        rw [hfactor, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_mul_of_nonneg_left hbl_diff (Real.sqrt_nonneg _)).trans_eq hsqrt_N
      linarith
    exact ((measure_mono hsub).trans (by rw [hunit_null])).trans_lt hη

/-! ### Sign-Flip Symmetry, Arbitrary Initial Law `ν`, and Fixed-Time Marginal CLT -/

private lemma canonicalWienerMeasure_map_neg :
    canonicalWienerMeasure.map (fun γ : C(ℝ≥0, ℝ) ↦ -γ) = canonicalWienerMeasure := by
  have hg : Measurable (fun γ : C(ℝ≥0, ℝ) ↦ -γ) := continuous_neg.measurable
  have : IsProbabilityMeasure (canonicalWienerMeasure.map (fun γ : C(ℝ≥0, ℝ) ↦ -γ)) :=
    inferInstance
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun J ↦ ?_
  have heval : ContinuousMap.evalFinset J = fun γ : C(ℝ≥0, ℝ) ↦ J.restrict (γ ·) :=
    funext (ContinuousMap.evalFinset_def J)
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset J) hg, heval]
  exact (isPreBrownianReal_eval_canonicalWienerMeasure.neg.hasLaw J).map_eq.trans
    (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw J).map_eq.symm

theorem tendstoInDistribution_dbdRescaledSkorokhod_dirac (s : ℤ × Bool) {A B C : ℝ≥0}
    (hABC : A + B + C = 1) (hC : 0 < C) :
    TendstoInDistribution
      (fun M (z : ℕ → ℤ × Bool) ↦ dbdRescaledSkorokhod (fun k ↦ (z k).1) M)
      atTop
      (SkorokhodSpace.ofContinuous ∘
        fun γ : C(ℝ≥0, ℝ) ↦ (√(Real.toNNReal (dbdVolatility A B C) : ℝ)) • γ)
      (fun _ ↦ markovChainLaw (Measure.dirac s) (dbdKernel A B C hABC))
      canonicalWienerMeasure := by
  rcases s with ⟨x₀, b⟩
  cases b
  · let P_true := markovChainLaw (Measure.dirac (-x₀, true)) (dbdKernel A B C hABC)
    let P_false := markovChainLaw (Measure.dirac (x₀, false)) (dbdKernel A B C hABC)
    let v : ℝ≥0 := Real.toNNReal (dbdVolatility A B C)
    have hflip_law : P_true.map (fun z n ↦ dbdFlip (z n)) = P_false := by
      rw [markovChainLaw_map_dbdFlip, Measure.map_dirac (-x₀, true)]
      simp [P_false]
    have hneg_sk : Continuous (SkorokhodSpace.mapCLM (-ContinuousLinearMap.id ℝ ℝ)) :=
      SkorokhodSpace.continuous_mapCLM (-ContinuousLinearMap.id ℝ ℝ)
    have htrue :=
      (tendstoInDistribution_dbdRescaledSkorokhod_dirac_true (-x₀) hABC hC).continuous_comp hneg_sk
    have hmeas_flip : Measurable (fun z : ℕ → ℤ × Bool ↦ fun n : ℕ ↦ dbdFlip (z n)) :=
      measurable_pi_iff.mpr fun n ↦ measurable_dbdFlip.comp (measurable_pi_apply n)
    refine ⟨fun M ↦ (measurable_dbdRescaledSkorokhod M).aemeasurable,
      (SkorokhodSpace.continuous_ofContinuous.comp
        (continuous_const_smul _)).measurable.aemeasurable, ?_⟩
    have hlim_neg : (⟨canonicalWienerMeasure.map
        (SkorokhodSpace.mapCLM (-ContinuousLinearMap.id ℝ ℝ) ∘
          (SkorokhodSpace.ofContinuous ∘ fun γ : C(ℝ≥0, ℝ) ↦ (√(v : ℝ)) • γ)),
        inferInstance⟩ : ProbabilityMeasure (SkorokhodSpace ℝ)) =
        ⟨canonicalWienerMeasure.map
          (SkorokhodSpace.ofContinuous ∘ fun γ : C(ℝ≥0, ℝ) ↦ (√(v : ℝ)) • γ), inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      change canonicalWienerMeasure.map _ = canonicalWienerMeasure.map _
      have hcomp_neg : (SkorokhodSpace.mapCLM (-ContinuousLinearMap.id ℝ ℝ) ∘
          (SkorokhodSpace.ofContinuous ∘ fun γ : C(ℝ≥0, ℝ) ↦ (√(v : ℝ)) • γ)) =
          (SkorokhodSpace.ofContinuous ∘ fun γ : C(ℝ≥0, ℝ) ↦ (√(v : ℝ)) • γ) ∘
            (fun γ : C(ℝ≥0, ℝ) ↦ -γ) := by
        ext γ t
        simp [Function.comp_def, smul_eq_mul]
      rw [hcomp_neg, ← Measure.map_map
        (SkorokhodSpace.continuous_ofContinuous.comp (continuous_const_smul _)).measurable
        continuous_neg.measurable, canonicalWienerMeasure_map_neg]
    have ht := htrue.tendsto
    rw [hlim_neg] at ht
    refine ht.congr fun M ↦ ProbabilityMeasure.toMeasure_injective ?_
    change P_true.map (SkorokhodSpace.mapCLM (-ContinuousLinearMap.id ℝ ℝ) ∘
      fun z ↦ dbdRescaledSkorokhod (fun k ↦ (z k).1) M) =
      P_false.map (fun z ↦ dbdRescaledSkorokhod (fun k ↦ (z k).1) M)
    rw [← hflip_law, Measure.map_map (measurable_dbdRescaledSkorokhod M) hmeas_flip]
    congr 1
    ext z t
    simp [dbdRescaledSkorokhod_apply]
  · exact tendstoInDistribution_dbdRescaledSkorokhod_dirac_true x₀ hABC hC

/-- **Theorem 1 (`\label{brownianthm}`, `\eqref{vformula}`): Functional Central Limit Theorem on
`SkorokhodSpace ℝ`.**
For any initial probability measure `ν` on `ℤ × Bool` and transition parameters `A + B + C = 1`
with `C > 0`, the diffusively rescaled horizontal path `Z_{M, t} = M^{-1/2} X_{⌊Mt⌋}` converges in
distribution in `SkorokhodSpace ℝ` to Brownian motion with zero drift and volatility
`dbdVolatility A B C = (A - B)^2 / C + (A + B)`. -/
theorem tendstoInDistribution_dbdRescaledSkorokhod
    (ν : Measure (ℤ × Bool)) [IsProbabilityMeasure ν]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) :
    TendstoInDistribution
      (fun M (z : ℕ → ℤ × Bool) ↦ dbdRescaledSkorokhod (fun k ↦ (z k).1) M)
      atTop
      (SkorokhodSpace.ofContinuous ∘
        fun γ : C(ℝ≥0, ℝ) ↦ (√(Real.toNNReal (dbdVolatility A B C) : ℝ)) • γ)
      (fun _ ↦ markovChainLaw ν (dbdKernel A B C hABC))
      canonicalWienerMeasure := by
  let κ := dbdKernel A B C hABC
  let v : ℝ≥0 := Real.toNNReal (dbdVolatility A B C)
  let Φ_init : (ℤ × Bool) × (ℕ → ℤ × Bool) → (ℕ → ℤ × Bool) :=
    fun p n ↦ if p.1.2 then ((p.2 n).1 + p.1.1, (p.2 n).2) else (-(p.2 n).1 + p.1.1, !(p.2 n).2)
  have hΦ_init_meas : Measurable Φ_init := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    have hm1 : Measurable (fun p : (ℤ × Bool) × (ℕ → ℤ × Bool) ↦ p.1) := measurable_fst
    have hm2 : Measurable (fun p : (ℤ × Bool) × (ℕ → ℤ × Bool) ↦ p.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    exact (Measurable.of_discrete
      (f := fun q : (ℤ × Bool) × (ℤ × Bool) ↦
        if q.1.2 then (q.2.1 + q.1.1, q.2.2) else (-q.2.1 + q.1.1, !q.2.2))).comp (hm1.prodMk hm2)
  have hshift_kernel : ∀ (a : ℤ) (s : ℤ × Bool),
      (κ s).map (fun u ↦ (u.1 + a, u.2)) = κ (s.1 + a, s.2) := by
    intro a s
    have hpre : ∀ t : ℤ × Bool, (fun u : ℤ × Bool ↦ (u.1 + a, u.2)) ⁻¹' ({t} : Set (ℤ × Bool)) =
        {(t.1 - a, t.2)} := by
      rintro ⟨t1, t2⟩
      ext ⟨u1, u2⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    refine Measure.ext_of_singleton fun t ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton t), hpre t,
      dbdKernel_apply_singleton, dbdKernel_apply_singleton]
    rcases s with ⟨i, sb⟩; rcases t with ⟨j, tb⟩
    simp only
    have h1 : (j - a = i + 1) ↔ (j = i + a + 1) := by omega
    have h2 : (j - a = i - 1) ↔ (j = i + a - 1) := by omega
    have h3 : (j - a = i) ↔ (j = i + a) := by omega
    simp only [h1, h2, h3]
  have hshift_law : ∀ (a : ℤ) (b : Bool),
      (markovChainLaw (Measure.dirac (0, b)) κ).map (fun z n ↦ ((z n).1 + a, (z n).2)) =
        markovChainLaw (Measure.dirac (a, b)) κ := by
    intro a b
    have h := Measure.markovChainLaw_map_comp (Measure.dirac (0, b)) κ κ
      (Measurable.of_discrete (f := fun u : ℤ × Bool ↦ (u.1 + a, u.2))) (hshift_kernel a)
    rw [Measure.map_dirac (0, b)] at h
    simpa using h
  let P₀ := markovChainLaw (Measure.dirac (0, true)) κ
  have hsection_law : ∀ s : ℤ × Bool,
      P₀.map (fun z ↦ Φ_init (s, z)) = markovChainLaw (Measure.dirac s) κ := by
    rintro ⟨x₀, b⟩
    cases b
    · have hcomp : (fun z : ℕ → ℤ × Bool ↦ Φ_init ((x₀, false), z)) =
          (fun z n ↦ ((z n).1 + x₀, (z n).2)) ∘ (fun z n ↦ dbdFlip (z n)) := by
        ext z n <;>
          (dsimp only [Φ_init, Function.comp_apply]; rw [dbdFlip_apply]; rfl)
      have hm_sh : Measurable (fun z : ℕ → ℤ × Bool ↦ fun n ↦ ((z n).1 + x₀, (z n).2)) :=
        measurable_pi_iff.mpr fun n ↦
          (Measurable.of_discrete (f := fun u : ℤ × Bool ↦ (u.1 + x₀, u.2))).comp
            (measurable_pi_apply n)
      have hm_fl : Measurable (fun z : ℕ → ℤ × Bool ↦ fun n ↦ dbdFlip (z n)) :=
        measurable_pi_iff.mpr fun n ↦ measurable_dbdFlip.comp (measurable_pi_apply n)
      rw [hcomp, ← Measure.map_map hm_sh hm_fl, markovChainLaw_map_dbdFlip,
        Measure.map_dirac (0, true)]
      simpa using hshift_law x₀ false
    · simpa [Φ_init] using hshift_law x₀ true
  have hprod_law : (ν.prod P₀).map Φ_init = markovChainLaw ν κ := by
    ext A hA
    rw [Measure.map_apply hΦ_init_meas hA, Measure.prod_apply (hΦ_init_meas hA),
      Measure.markovChainLaw_eq_comp ν κ, Measure.bind_apply hA κ.markovChainKernel.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    have hsec : Prod.mk s ⁻¹' (Φ_init ⁻¹' A) = (fun z ↦ Φ_init (s, z)) ⁻¹' A := rfl
    have hm_sec : Measurable (fun z : ℕ → ℤ × Bool ↦ Φ_init (s, z)) :=
      hΦ_init_meas.comp (measurable_const.prodMk measurable_id)
    rw [hsec, ← Measure.map_apply hm_sec hA, hsection_law s, Kernel.markovChainKernel_apply]
  let Z_prod : ℕ → (ℤ × Bool) × (ℕ → ℤ × Bool) → SkorokhodSpace ℝ :=
    fun M p ↦ dbdRescaledSkorokhod (fun k ↦ (Φ_init p k).1) M
  have hZ_prod_meas : ∀ M, AEMeasurable (Z_prod M) (ν.prod P₀) := fun M ↦
    ((measurable_dbdRescaledSkorokhod M).comp hΦ_init_meas).aemeasurable
  let W_lim : C(ℝ≥0, ℝ) → SkorokhodSpace ℝ :=
    SkorokhodSpace.ofContinuous ∘ fun γ : C(ℝ≥0, ℝ) ↦ (√(v : ℝ)) • γ
  have hW_lim_meas : AEMeasurable W_lim canonicalWienerMeasure :=
    (SkorokhodSpace.continuous_ofContinuous.comp (continuous_const_smul _)).measurable.aemeasurable
  have hquenched : ∀ᵐ s ∂ν,
      TendstoInDistribution (fun M z ↦ Z_prod M (s, z)) atTop W_lim
        (fun _ ↦ P₀) canonicalWienerMeasure := by
    refine Eventually.of_forall fun s ↦ ?_
    have hs := tendstoInDistribution_dbdRescaledSkorokhod_dirac s hABC hC
    have hm_sec : Measurable (fun z : ℕ → ℤ × Bool ↦ Φ_init (s, z)) :=
      hΦ_init_meas.comp (measurable_const.prodMk measurable_id)
    refine ⟨fun M ↦ ((measurable_dbdRescaledSkorokhod M).comp hm_sec).aemeasurable,
      hW_lim_meas, hs.tendsto.congr fun M ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
    change (markovChainLaw (Measure.dirac s) κ).map
        (fun z ↦ dbdRescaledSkorokhod (fun k ↦ (z k).1) M) =
      P₀.map (fun z ↦ Z_prod M (s, z))
    rw [← hsection_law s, Measure.map_map (measurable_dbdRescaledSkorokhod M) hm_sec]
    rfl
  have hannealed := tendstoInDistribution_prod_of_ae_tendsto hZ_prod_meas hW_lim_meas hquenched
  refine ⟨fun M ↦ (measurable_dbdRescaledSkorokhod M).aemeasurable, hW_lim_meas,
    hannealed.tendsto.congr fun M ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  change (ν.prod P₀).map (Z_prod M) =
    (markovChainLaw ν κ).map (fun z ↦ dbdRescaledSkorokhod (fun k ↦ (z k).1) M)
  rw [← hprod_law, Measure.map_map (measurable_dbdRescaledSkorokhod M) hΦ_init_meas]
  rfl

/-- Random-variable (`HasLaw`) formulation of Theorem 1 on an arbitrary probability space `(Ω, P)`.
-/
theorem tendstoInDistribution_dbdRescaledSkorokhod_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℕ → ℤ × Bool} {ν : Measure (ℤ × Bool)} [IsProbabilityMeasure ν]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C)
    (hZ : HasLaw Z (markovChainLaw ν (dbdKernel A B C hABC)) P) :
    TendstoInDistribution
      (fun M ω ↦ dbdRescaledSkorokhod (fun k ↦ (Z ω k).1) M)
      atTop
      (SkorokhodSpace.ofContinuous ∘
        fun γ : C(ℝ≥0, ℝ) ↦ (√(Real.toNNReal (dbdVolatility A B C) : ℝ)) • γ)
      (fun _ ↦ P)
      canonicalWienerMeasure := by
  have hcanon := tendstoInDistribution_dbdRescaledSkorokhod ν hABC hC
  refine ⟨fun M ↦ (measurable_dbdRescaledSkorokhod M).comp_aemeasurable hZ.aemeasurable,
    hcanon.aemeasurable_limit,
    hcanon.tendsto.congr fun M ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  change (markovChainLaw ν (dbdKernel A B C hABC)).map
      (fun z ↦ dbdRescaledSkorokhod (fun k ↦ (z k).1) M) =
    P.map (fun ω ↦ dbdRescaledSkorokhod (fun k ↦ (Z ω k).1) M)
  rw [← hZ.map_eq,
    AEMeasurable.map_map_of_aemeasurable (measurable_dbdRescaledSkorokhod M).aemeasurable
      hZ.aemeasurable]
  rfl

/-- **Theorem 1 (`\label{brownianthm}`): Fixed-Time Marginal Central Limit Theorem.**
For any initial probability measure `ν` on `ℤ × Bool`, transition parameters `A + B + C = 1` with
`C > 0`, and fixed time `t : ℝ≥0`, the rescaled marginal `Z_{M, t} = M^{-1/2} X_{⌊Mt⌋}` converges
weakly to `gaussianReal 0 (Real.toNNReal (dbdVolatility A B C * t))`. -/
theorem tendsto_map_dbdRescaledMarginal
    (ν : Measure (ℤ × Bool)) [IsProbabilityMeasure ν]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) (t : ℝ≥0) :
    Tendsto
      (fun M : ℕ ↦ ((markovChainLaw ν (dbdKernel A B C hABC)).map
        (fun z ↦ dbdRescaledMarginal (fun k ↦ (z k).1) M t)).toProbabilityMeasure)
      atTop
      (𝓝 (gaussianReal 0
        (Real.toNNReal (dbdVolatility A B C * (t : ℝ)))).toProbabilityMeasure) := by
  let v : ℝ≥0 := Real.toNNReal (dbdVolatility A B C)
  have hfclt := tendstoInDistribution_dbdRescaledSkorokhod ν hABC hC
  have hm := hfclt.comp_of_ae_continuousAt_eval (SkorokhodSpace.measurable_eval t)
    (Eventually.of_forall fun γ ↦ SkorokhodSpace.continuousAt_eval_of_continuousAt
      ((√(v : ℝ)) • γ).continuous.continuousAt)
  have hlim_law : canonicalWienerMeasure.map
      ((fun x : SkorokhodSpace ℝ ↦ x t) ∘
        (SkorokhodSpace.ofContinuous ∘ fun γ : C(ℝ≥0, ℝ) ↦ (√(v : ℝ)) • γ)) =
      gaussianReal 0 (Real.toNNReal (dbdVolatility A B C * (t : ℝ))) := by
    have hcomp : ((fun x : SkorokhodSpace ℝ ↦ x t) ∘
        (SkorokhodSpace.ofContinuous ∘ fun γ : C(ℝ≥0, ℝ) ↦ (√(v : ℝ)) • γ)) =
        (fun r : ℝ ↦ √(v : ℝ) * r) ∘ (fun γ : C(ℝ≥0, ℝ) ↦ γ t) := by
      ext γ; simp [Function.comp_def, smul_eq_mul]
    have hBt := (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval t).map_eq
    rw [hcomp, ← Measure.map_map (measurable_const_mul _) (ContinuousMap.measurable_eval t),
      hBt, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    have hv_nonneg : 0 ≤ dbdVolatility A B C :=
      dbdVolatility_nonneg (NNReal.coe_nonneg A) (NNReal.coe_nonneg B) (by exact_mod_cast hC)
    have hvt_nonneg : 0 ≤ dbdVolatility A B C * (t : ℝ) :=
      mul_nonneg hv_nonneg (NNReal.coe_nonneg t)
    simp only [NNReal.coe_mul, v, Real.coe_toNNReal _ hv_nonneg, Real.coe_toNNReal _ hvt_nonneg,
      Real.sq_sqrt hv_nonneg, NNReal.coe_mk]
  have ht := hm.tendsto
  have hlim_pm : (⟨canonicalWienerMeasure.map
      ((fun x : SkorokhodSpace ℝ ↦ x t) ∘
        (SkorokhodSpace.ofContinuous ∘ fun γ : C(ℝ≥0, ℝ) ↦ (√(v : ℝ)) • γ)),
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      (gaussianReal 0 (Real.toNNReal (dbdVolatility A B C * (t : ℝ)))).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hlim_law
  rw [hlim_pm] at ht
  exact ht.congr fun M ↦ ProbabilityMeasure.toMeasure_injective rfl

/-- Random-variable (`HasLaw`) formulation of the fixed-time marginal CLT on `(Ω, P)`. -/
theorem tendsto_map_dbdRescaledMarginal_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℕ → ℤ × Bool} {ν : Measure (ℤ × Bool)} [IsProbabilityMeasure ν]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C)
    (hZ : HasLaw Z (markovChainLaw ν (dbdKernel A B C hABC)) P) (t : ℝ≥0) :
    Tendsto
      (fun M : ℕ ↦
        (P.map (fun ω ↦ dbdRescaledMarginal (fun k ↦ (Z ω k).1) M t)).toProbabilityMeasure)
      atTop
      (𝓝 (gaussianReal 0
        (Real.toNNReal (dbdVolatility A B C * (t : ℝ)))).toProbabilityMeasure) := by
  refine (tendsto_map_dbdRescaledMarginal ν hABC hC t).congr fun M ↦
    ProbabilityMeasure.toMeasure_injective ?_
  change (markovChainLaw ν (dbdKernel A B C hABC)).map
      (fun z ↦ dbdRescaledMarginal (fun k ↦ (z k).1) M t) =
    P.map (fun ω ↦ dbdRescaledMarginal (fun k ↦ (Z ω k).1) M t)
  rw [← hZ.map_eq,
    AEMeasurable.map_map_of_aemeasurable (measurable_dbdRescaledMarginal M t).aemeasurable
      hZ.aemeasurable]
  rfl

end Papers.arxiv_2501_16506

end
