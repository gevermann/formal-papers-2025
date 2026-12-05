module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov, "Limit theorems for the Wiener
process with resetting", arXiv:2512.06325 (v1), https://arxiv.org/abs/2512.06325. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2512.06325/README.md. -/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.FunctionalLimit.PoissonLimit
public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import Papers.arxiv_2512_06325.MogulskiiRate
public import Papers.arxiv_2512_06325.Schilder

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Homogeneous Poisson Counting Processes and Mogulskii's Sample-Path LDP

This module formalizes homogeneous rate-`r` Poisson counting processes `IsPoissonProcess r ν P` on
`ℝ≥0`, constructs unconditional canonical witnesses (`stdScaledPoissonProcess` on `stdExpSpace` and
the independent Brownian–Poisson product model `(StdResettingSpace, stdResettingMeasure)`), and
proves **Lemma 3** (`\label{l.3}`, `wr1.tex` lines 957–966): the rescaled Poisson trajectories
`ν_n(t) = ν(n t) / n` satisfy a full sample-path large deviation principle in `(CadlagUnitInterval,
dist)` equipped with the cylindrical $\sigma$-algebra at speed `n → ∞` with good rate functional
`mogulskiiPoissonRate r`.

## Main declarations

- `Papers.«arxiv-2512.06325».isCadlagOnIcc_of_monotone_of_rightContinuous`: every monotone
  right-continuous function on `[0, 1]` lies in `IsCadlagOnIcc`.
- `Papers.«arxiv-2512.06325».IsPoissonProcess`: rate-`r` homogeneous Poisson counting process on
  `ℝ≥0`, with `hasLaw_eval`, `prob_sub_eq_zero`, and `eventually_eq_nhdsGE`.
- `Papers.«arxiv-2512.06325».stdScaledPoissonProcess`,
  `Papers.«arxiv-2512.06325».StdResettingSpace`, `Papers.«arxiv-2512.06325».stdResettingMeasure`,
  `Papers.«arxiv-2512.06325».stdResettingBrownian`,
  `Papers.«arxiv-2512.06325».stdResettingPoisson`,
  `Papers.«arxiv-2512.06325».indepFun_stdResettingBrownian_stdResettingPoisson`: unconditional
  canonical witnesses for an independent standard Wiener process and homogeneous Poisson process.
- `Papers.«arxiv-2512.06325».rescaledPoissonCadlag`,
  `Papers.«arxiv-2512.06325».measurable_rescaledPoissonCadlag`,
  `Papers.«arxiv-2512.06325».hasLDP_rescaledPoisson_cadlag`: Mogulskii's sample-path LDP for
  rescaled Poisson trajectories (`\label{l.3}`).

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Homogeneous Poisson resetting process $\nu(t)$ independent of $w(t)$ (lines 256–260):
    `IsPoissonProcess`, `StdResettingSpace`, `indepFun_stdResettingBrownian_stdResettingPoisson`.
  - Lemma `\label{l.3}` and cylindrical measurability remark (lines 957–973):
    `rescaledPoissonCadlag`, `measurable_rescaledPoissonCadlag`, `hasLDP_rescaledPoisson_cadlag`.
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval InnerProductSpace

/-! ### Monotone Right-Continuous Paths and Homogeneous Poisson Processes -/

/-- Every monotone function on `unitInterval` that is right-continuous on `[0, 1)` belongs to
`IsCadlagOnIcc`. -/
theorem isCadlagOnIcc_of_monotone_of_rightContinuous {g : unitInterval → ℝ}
    (hmono : Monotone g)
    (hrc : ∀ t : unitInterval, t < 1 → Tendsto g (𝓝[>] t) (𝓝 (g t))) :
    ProbabilityTheory.IsCadlagOnIcc g := by
  refine ⟨hrc, fun t ht ↦ ?_⟩
  let S : Set ℝ := g '' Set.Iio t
  have hne : S.Nonempty := ⟨g 0, 0, ht, rfl⟩
  have hbdd : BddAbove S := ⟨g t, by rintro _ ⟨s, hs, rfl⟩; exact hmono hs.le⟩
  refine ⟨sSup S, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨s₀, hs₀_lt, rfl⟩, hs₀_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
  have hδ : 0 < (t : ℝ) - (s₀ : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hs₀_lt)
  refine ⟨(t : ℝ) - (s₀ : ℝ), hδ, fun s hst hds ↦ ?_⟩
  change |(s : ℝ) - (t : ℝ)| < (t : ℝ) - (s₀ : ℝ) at hds
  rw [abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hst))] at hds
  have hs₀_le : s₀ ≤ s := Subtype.coe_le_coe.mp (by linarith)
  have hle_sup : g s ≤ sSup S := le_csSup hbdd ⟨s, hst, rfl⟩
  have hge_s₀ : g s₀ ≤ g s := hmono hs₀_le
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_sup)]
  linarith

/-- Homogeneous rate-`r` Poisson counting process `ν : ℝ≥0 → Ω → ℕ` on `(Ω, P)` with sample paths
starting at `0`, nondecreasing, and right-continuous everywhere. -/
structure IsPoissonProcess {Ω : Type*} [MeasurableSpace Ω] (r : ℝ≥0)
    (ν : ℝ≥0 → Ω → ℕ) (P : Measure Ω) : Prop where
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P := by infer_instance
  /-- Every path starts at `0` at time `0`. -/
  eval_zero : ∀ ω, ν 0 ω = 0
  /-- Every path `t ↦ ν t ω` is nondecreasing. -/
  monotone : ∀ ω, Monotone (fun t : ℝ≥0 ↦ ν t ω)
  /-- Every path `t ↦ ν t ω` is right-continuous. -/
  right_continuous : ∀ ω, IsRightContinuous (fun t : ℝ≥0 ↦ ν t ω)
  /-- Each marginal `ν t` is measurable. -/
  measurable : ∀ t : ℝ≥0, Measurable (ν t)
  /-- Stationary Poisson increment law `Po(r * (t - s))` for `s ≤ t`. -/
  hasLaw_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    HasLaw (fun ω ↦ ν t ω - ν s ω) (poissonMeasure (r * (t - s))) P
  /-- Independent increments on `ℝ≥0`. -/
  hasIndepIncrements : HasIndepIncrements ν P

namespace IsPoissonProcess

variable {Ω : Type*} [MeasurableSpace Ω] {r : ℝ≥0} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}

/-- At every time `t : ℝ≥0`, `ν t` has law `poissonMeasure (r * t)` under `P`. -/
theorem hasLaw_eval (hν : IsPoissonProcess r ν P) (t : ℝ≥0) :
    HasLaw (ν t) (poissonMeasure (r * t)) P := by
  have h := hν.hasLaw_sub (zero_le : 0 ≤ t)
  have hfn : (fun ω ↦ ν t ω - ν 0 ω) = ν t := by ext ω; simp [hν.eval_zero ω]
  rwa [hfn, tsub_zero] at h

/-- Exact zero-jump probability `P {ω | ν t ω = ν s ω} = exp(-r * (t - s))` for `s ≤ t`. -/
theorem prob_sub_eq_zero (hν : IsPoissonProcess r ν P) {s t : ℝ≥0} (hst : s ≤ t) :
    P {ω | ν t ω = ν s ω} =
      ENNReal.ofReal (Real.exp (-(r : ℝ) * ((t : ℝ) - (s : ℝ)))) := by
  have heq : {ω | ν t ω = ν s ω} = (fun ω ↦ ν t ω - ν s ω) ⁻¹' {(0 : ℕ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by omega, fun h ↦ le_antisymm (Nat.sub_eq_zero_iff_le.mp h) (hν.monotone ω hst)⟩
  have hlaw0 : P ((fun ω ↦ ν t ω - ν s ω) ⁻¹' {(0 : ℕ)}) = poissonMeasure (r * (t - s)) {0} :=
    (hν.hasLaw_sub hst).measure_eq (measurableSet_singleton 0)
  rw [heq, hlaw0, ProbabilityTheory.poissonMeasure_singleton]
  congr 1
  simp [NNReal.coe_mul, NNReal.coe_sub hst, neg_mul]

/-- Because `ℕ` carries the discrete topology, right-continuity makes every path locally constant
to the right of any time `t : ℝ≥0`. -/
theorem eventually_eq_nhdsGE (hν : IsPoissonProcess r ν P) (t : ℝ≥0) (ω : Ω) :
    ∀ᶠ s in 𝓝[≥] t, ν s ω = ν t ω := by
  have hgt : ∀ᶠ s in 𝓝[>] t, ν s ω = ν t ω :=
    (hν.right_continuous ω t).eventually ((isOpen_discrete {ν t ω}).mem_nhds rfl)
  rw [eventually_nhdsWithin_iff] at hgt ⊢
  filter_upwards [hgt] with s hs (hts : t ≤ s)
  rcases eq_or_lt_of_le hts with rfl | hlt
  · rfl
  · exact hs hlt

end IsPoissonProcess

/-! ### Canonical Unconditional Witnesses for Independent Brownian & Poisson Processes -/

/-- Canonical rate-`r` homogeneous Poisson counting process on `stdExpSpace`, obtained by
time-rescaling `ProbabilityTheory.stdPoissonProcess`. -/
@[expose] noncomputable def stdScaledPoissonProcess (r : ℝ≥0) (t : ℝ≥0) (ω : ℕ → ℝ) : ℕ :=
  ProbabilityTheory.stdPoissonProcess (r * t) ω

/-- `stdScaledPoissonProcess r` is unconditionally a rate-`r` `IsPoissonProcess` on
`stdExpSpace`. -/
theorem isPoissonProcess_stdScaledPoissonProcess (r : ℝ≥0) :
    IsPoissonProcess r (stdScaledPoissonProcess r) ProbabilityTheory.stdExpSpace where
  eval_zero ω := by simp [stdScaledPoissonProcess]
  monotone ω _ _ hst :=
    ProbabilityTheory.monotone_stdPoissonProcess ω
      (mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ r))
  right_continuous ω t := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ r) with rfl | hr
    · have h0 : (fun s : ℝ≥0 ↦ stdScaledPoissonProcess 0 s ω) = fun _ ↦ 0 := by
        ext s; simp [stdScaledPoissonProcess]
      rw [h0]; exact continuousWithinAt_const
    · have hcont : ContinuousWithinAt (fun s : ℝ≥0 ↦ r * s) (Set.Ioi t) t :=
        (continuous_const.mul continuous_id).continuousWithinAt
      exact (ProbabilityTheory.isRightContinuous_stdPoissonProcess ω (r * t)).comp hcont
        fun s (hs : t < s) ↦ mul_lt_mul_of_pos_left hs hr
  measurable t := ProbabilityTheory.measurable_stdPoissonProcess (r * t)
  hasLaw_sub s t hst := by
    have hle : r * s ≤ r * t := mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ r)
    have h := ProbabilityTheory.hasLaw_sub_stdPoissonProcess hle
    rwa [← mul_tsub] at h
  hasIndepIncrements k t ht :=
    ProbabilityTheory.hasIndepIncrements_stdPoissonProcess k (fun j ↦ r * t j)
      fun _ _ hij ↦ mul_le_mul_of_nonneg_left (ht hij) (zero_le : 0 ≤ r)

/-- Canonical product sample space carrying an independent standard Brownian motion and homogeneous
Poisson counting process. -/
abbrev StdResettingSpace : Type := (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ)

/-- Canonical product probability measure `stdWienerInfinitePi.prod stdExpSpace` on
`StdResettingSpace`. -/
@[expose] noncomputable def stdResettingMeasure : Measure StdResettingSpace :=
  ProbabilityTheory.stdWienerInfinitePi.prod ProbabilityTheory.stdExpSpace

instance isProbabilityMeasure_stdResettingMeasure :
    IsProbabilityMeasure stdResettingMeasure := by
  unfold stdResettingMeasure; infer_instance

/-- Canonical standard Brownian motion on `StdResettingSpace`. -/
@[expose] noncomputable def stdResettingBrownian (t : ℝ≥0) (ω : StdResettingSpace) : ℝ :=
  ProbabilityTheory.gluedWienerProcess t ω.1

/-- Canonical rate-`r` Poisson counting process on `StdResettingSpace`. -/
@[expose] noncomputable def stdResettingPoisson (r : ℝ≥0) (t : ℝ≥0) (ω : StdResettingSpace) : ℕ :=
  stdScaledPoissonProcess r t ω.2

@[simp]
theorem stdResettingBrownian_zero (ω : StdResettingSpace) : stdResettingBrownian 0 ω = 0 :=
  ProbabilityTheory.gluedWienerProcess_zero ω.1

theorem continuous_stdResettingBrownian (ω : StdResettingSpace) :
    Continuous (fun t : ℝ≥0 ↦ stdResettingBrownian t ω) :=
  ProbabilityTheory.continuous_gluedWienerProcess ω.1

@[fun_prop]
theorem measurable_stdResettingBrownian (t : ℝ≥0) : Measurable (stdResettingBrownian t) :=
  (ProbabilityTheory.measurable_gluedWienerProcess t).comp measurable_fst

theorem isPreBrownianReal_stdResettingBrownian :
    IsPreBrownianReal stdResettingBrownian stdResettingMeasure :=
  ⟨fun J ↦ (ProbabilityTheory.isPreBrownianReal_gluedWienerProcess.hasLaw J).comp
    (MeasureTheory.measurePreserving_fst
      (μ := ProbabilityTheory.stdWienerInfinitePi)
      (ν := ProbabilityTheory.stdExpSpace)).hasLaw⟩

theorem isBrownianReal_stdResettingBrownian :
    IsBrownianReal stdResettingBrownian stdResettingMeasure where
  toIsPreBrownianReal := isPreBrownianReal_stdResettingBrownian
  cont := .of_forall continuous_stdResettingBrownian

theorem isPoissonProcess_stdResettingPoisson (r : ℝ≥0) :
    IsPoissonProcess r (stdResettingPoisson r) stdResettingMeasure := by
  have hsnd := MeasureTheory.measurePreserving_snd
    (μ := ProbabilityTheory.stdWienerInfinitePi)
    (ν := ProbabilityTheory.stdExpSpace)
  have hbase := isPoissonProcess_stdScaledPoissonProcess r
  refine
    { eval_zero := fun ω ↦ hbase.eval_zero ω.2
      monotone := fun ω ↦ hbase.monotone ω.2
      right_continuous := fun ω ↦ hbase.right_continuous ω.2
      measurable := fun t ↦ (hbase.measurable t).comp measurable_snd
      hasLaw_sub := fun s t hst ↦ (hbase.hasLaw_sub hst).comp hsnd.hasLaw
      hasIndepIncrements := fun k t ht ↦ ?_ }
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  have hpre : (⋂ i ∈ S, (fun ω : StdResettingSpace ↦
      stdResettingPoisson r (t i.succ) ω - stdResettingPoisson r (t i.castSucc) ω) ⁻¹' s i) =
      Prod.snd ⁻¹' (⋂ i ∈ S, (fun y : ℕ → ℝ ↦
        stdScaledPoissonProcess r (t i.succ) y - stdScaledPoissonProcess r (t i.castSucc) y) ⁻¹'
          s i) := by
    ext ω; simp [stdResettingPoisson]
  have hind :=
    iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hbase.hasIndepIncrements k t ht) S
      (sets := s) hs
  have hm_set : MeasurableSet (⋂ i ∈ S, (fun y : ℕ → ℝ ↦
      stdScaledPoissonProcess r (t i.succ) y - stdScaledPoissonProcess r (t i.castSucc) y) ⁻¹'
        s i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦
      ((hbase.measurable _).sub (hbase.measurable _)) (hs i hi)
  rw [hpre, stdResettingMeasure, hsnd.measure_preimage hm_set.nullMeasurableSet, hind]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hm_i : MeasurableSet ((fun y : ℕ → ℝ ↦
      stdScaledPoissonProcess r (t i.succ) y - stdScaledPoissonProcess r (t i.castSucc) y) ⁻¹'
        s i) :=
    ((hbase.measurable _).sub (hbase.measurable _)) (hs i hi)
  have hpre_i : ((fun ω : StdResettingSpace ↦
      stdResettingPoisson r (t i.succ) ω - stdResettingPoisson r (t i.castSucc) ω) ⁻¹' s i) =
      Prod.snd ⁻¹' ((fun y : ℕ → ℝ ↦
        stdScaledPoissonProcess r (t i.succ) y - stdScaledPoissonProcess r (t i.castSucc) y) ⁻¹'
          s i) := rfl
  rw [hpre_i]
  exact (hsnd.measure_preimage hm_i.nullMeasurableSet).symm

/-- Full process independence between `stdResettingBrownian` and `stdResettingPoisson r` on
`StdResettingSpace`. -/
theorem indepFun_stdResettingBrownian_stdResettingPoisson (r : ℝ≥0) :
    IndepFun (fun ω (t : ℝ≥0) ↦ stdResettingBrownian t ω)
      (fun ω (t : ℝ≥0) ↦ stdResettingPoisson r t ω) stdResettingMeasure := by
  have hfst_snd : IndepFun (Prod.fst : StdResettingSpace → ℕ → C(unitInterval, ℝ))
      (Prod.snd : StdResettingSpace → ℕ → ℝ) stdResettingMeasure := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hprod_eq : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := rfl
    have hfst_eq : (Prod.fst ⁻¹' s : Set StdResettingSpace) = s ×ˢ Set.univ := by
      ext ⟨x, y⟩; simp
    have hsnd_eq : (Prod.snd ⁻¹' t : Set StdResettingSpace) = Set.univ ×ˢ t := by
      ext ⟨x, y⟩; simp
    rw [hprod_eq, hfst_eq, hsnd_eq, stdResettingMeasure, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  exact hfst_snd.comp
    (Measurable.of_eval fun t ↦ ProbabilityTheory.measurable_gluedWienerProcess t)
    (Measurable.of_eval fun t ↦ (isPoissonProcess_stdScaledPoissonProcess r).measurable t)

/-- The $\sigma$-algebra generated by `rescaledBrownianPath B hcont n` is contained in the
cylindrical $\sigma$-algebra generated by `(fun ω (t : ℝ≥0) ↦ B t ω)`. -/
theorem comap_rescaledBrownianPath_le {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (B · ω)) (n : ℕ) :
    MeasurableSpace.comap (rescaledBrownianPath B hcont n) inferInstance ≤
      MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B t ω) MeasurableSpace.pi := by
  let mB : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B t ω) MeasurableSpace.pi
  have hm : @Measurable Ω C(unitInterval, ℝ) mB _ (rescaledBrownianPath B hcont n) :=
    @measurable_rescaledBrownianPath Ω mB B
      (fun u ↦ (measurable_pi_apply u).comp
        (comap_measurable (m := MeasurableSpace.pi) fun ω t ↦ B t ω))
      hcont n
  exact @Measurable.comap_le Ω C(unitInterval, ℝ) mB _ _ hm

/-! ### Rescaled Poisson Trajectory and Mogulskii's Sample-Path LDP (`Lemma 3`) -/

/-- Rescaled càdlàg Poisson trajectory $\nu_n(t) = n^{-1}\nu(n t)$ ($t \in [0, 1]$) in
`CadlagUnitInterval`. -/
noncomputable def rescaledPoissonCadlag {Ω : Type*} (ν : ℝ≥0 → Ω → ℕ)
    (hmono : ∀ ω, Monotone (fun t : ℝ≥0 ↦ ν t ω))
    (hrc : ∀ ω, IsRightContinuous (fun t : ℝ≥0 ↦ ν t ω))
    (n : ℕ) (ω : Ω) : CadlagUnitInterval where
  toFun t := (n : ℝ)⁻¹ * (ν ⟨(n : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg n) t.2.1⟩ ω : ℝ)
  isCadlag := by
    refine isCadlagOnIcc_of_monotone_of_rightContinuous
      (fun s t hst ↦ mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hmono ω (mul_le_mul_of_nonneg_left
          (Subtype.coe_le_coe.mpr hst) (Nat.cast_nonneg n))))
        (inv_nonneg.mpr (Nat.cast_nonneg n)))
      (fun t _ ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, inv_zero, zero_mul]; exact tendsto_const_nhds
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      let scale (s : unitInterval) : ℝ≥0 := ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩
      have hscale_cont : Continuous scale :=
        Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
      have hscale_gt : Tendsto scale (𝓝[>] t) (𝓝[>] (scale t)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hscale_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun s (hs : t < s) ↦
            Subtype.coe_lt_coe.mp (mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.mpr hs) hnpos)⟩
      have hnat : Tendsto (fun u : ℝ≥0 ↦ (ν u ω : ℝ)) (𝓝[>] (scale t)) (𝓝 (ν (scale t) ω : ℝ)) :=
        (continuous_algebraMap ℕ ℝ |>.tendsto _).comp (hrc ω (scale t))
      exact tendsto_const_nhds.mul (hnat.comp hscale_gt)

@[simp]
theorem rescaledPoissonCadlag_apply {Ω : Type*} (ν : ℝ≥0 → Ω → ℕ)
    (hmono : ∀ ω, Monotone (fun t : ℝ≥0 ↦ ν t ω))
    (hrc : ∀ ω, IsRightContinuous (fun t : ℝ≥0 ↦ ν t ω))
    (n : ℕ) (ω : Ω) (t : unitInterval) :
    rescaledPoissonCadlag ν hmono hrc n ω t =
      (n : ℝ)⁻¹ * (ν ⟨(n : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg n) t.2.1⟩ ω : ℝ) := by
  rfl

/-- `rescaledPoissonCadlag` is measurable into the cylindrical $\sigma$-algebra on
`CadlagUnitInterval`. -/
@[fun_prop]
theorem measurable_rescaledPoissonCadlag {Ω : Type*} [MeasurableSpace Ω] {ν : ℝ≥0 → Ω → ℕ}
    (hmeas : ∀ t : ℝ≥0, Measurable (ν t))
    (hmono : ∀ ω, Monotone (fun t : ℝ≥0 ↦ ν t ω))
    (hrc : ∀ ω, IsRightContinuous (fun t : ℝ≥0 ↦ ν t ω)) (n : ℕ) :
    Measurable (rescaledPoissonCadlag ν hmono hrc n) :=
  measurable_of_eval_cadlagUnitInterval fun _ ↦
    ((measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ))).comp (hmeas _)).const_mul _

/-- The cylindrical $\sigma$-algebra pulled back along `rescaledPoissonCadlag` is contained in the
cylindrical $\sigma$-algebra generated by `(fun ω (t : ℝ≥0) ↦ ν t ω)`. -/
theorem comap_rescaledPoissonCadlag_le {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ}
    (hmono : ∀ ω, Monotone (fun t : ℝ≥0 ↦ ν t ω))
    (hrc : ∀ ω, IsRightContinuous (fun t : ℝ≥0 ↦ ν t ω)) (n : ℕ) :
    MeasurableSpace.comap (rescaledPoissonCadlag ν hmono hrc n) inferInstance ≤
      MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ ν t ω) MeasurableSpace.pi := by
  let mN : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ ν t ω) MeasurableSpace.pi
  have hm : @Measurable Ω CadlagUnitInterval mN _ (rescaledPoissonCadlag ν hmono hrc n) :=
    @measurable_rescaledPoissonCadlag Ω mN ν
      (fun t ↦ (measurable_pi_apply t).comp
        (comap_measurable (m := MeasurableSpace.pi) fun ω s ↦ ν s ω))
      hmono hrc n
  exact @Measurable.comap_le Ω CadlagUnitInterval mN _ _ hm

/-! ### Finite-Dimensional Poisson Cramér Model and Piecewise-Linear Mesh Interpolants -/

private noncomputable def poissonEuclidean (r : ℝ≥0) (m : ℕ) :
    Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
  (Measure.pi fun _ : Fin (m + 1) ↦
    (poissonMeasure (r / (m + 1 : ℝ≥0))).map ((↑) : ℕ → ℝ)).map
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm

private instance instIsProbabilityMeasurePoissonEuclidean (r : ℝ≥0) (m : ℕ) :
    IsProbabilityMeasure (poissonEuclidean r m) := by
  unfold poissonEuclidean
  have : IsProbabilityMeasure ((poissonMeasure (r / (m + 1 : ℝ≥0))).map ((↑) : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_from_nat (f := ((↑) : ℕ → ℝ))).aemeasurable).mpr inferInstance
  have hequiv_m : Measurable (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.measurable
  exact (Measure.isProbabilityMeasure_map_iff hequiv_m.aemeasurable).mpr inferInstance

private lemma mvIntegrableExpSet_poissonEuclidean (r : ℝ≥0) (m : ℕ) :
    mvIntegrableExpSet (poissonEuclidean r m) = Set.univ := by
  ext θ
  simp only [Set.mem_univ, iff_true, mem_mvIntegrableExpSet_iff, poissonEuclidean]
  have hequiv : Measurable (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.measurable
  rw [integrable_map_measure (by fun_prop) hequiv.aemeasurable]
  refine (Integrable.fintype_prod fun k ↦
    TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure
      (r / (m + 1 : ℝ≥0)) (θ k)).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_def]; rw [← Real.exp_sum]; congr 1
  simp [PiLp.inner_apply, mul_comm]

private lemma mvCgf_poissonEuclidean (r : ℝ≥0) (m : ℕ)
    (θ : EuclideanSpace ℝ (Fin (m + 1))) :
    mvCgf (poissonEuclidean r m) θ =
      ∑ k : Fin (m + 1), ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp (θ k) - 1) := by
  have hequiv : Measurable (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.measurable
  rw [mvCgf_def, poissonEuclidean, integral_map hequiv.aemeasurable (by fun_prop)]
  have heq : ∫ x : Fin (m + 1) → ℝ, Real.exp ⟪θ, (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm x⟫_ℝ
      ∂(Measure.pi fun _ : Fin (m + 1) ↦
        (poissonMeasure (r / (m + 1 : ℝ≥0))).map ((↑) : ℕ → ℝ)) =
      ∫ x : Fin (m + 1) → ℝ, ∏ k : Fin (m + 1), Real.exp (θ k * x k)
      ∂(Measure.pi fun _ : Fin (m + 1) ↦
        (poissonMeasure (r / (m + 1 : ℝ≥0))).map ((↑) : ℕ → ℝ)) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [← Real.exp_sum]; congr 1; simp [PiLp.inner_apply, mul_comm])
  rw [heq, MeasureTheory.integral_fintype_prod_eq_prod (fun k (y : ℝ) ↦ Real.exp (θ k * y))]
  have hmgf (k : Fin (m + 1)) :
      ∫ y : ℝ, Real.exp (θ k * y)
        ∂((poissonMeasure (r / (m + 1 : ℝ≥0))).map ((↑) : ℕ → ℝ)) =
      Real.exp (((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp (θ k) - 1)) := by
    have h := congrFun
      (TauCeti.Probability.mgf_id_map_cast_poissonMeasure (r / (m + 1 : ℝ≥0))) (θ k)
    simpa [ProbabilityTheory.mgf, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] using h
  simp_rw [hmgf]
  rw [← Real.exp_sum, Real.log_exp]

private lemma mvCramerRate_poissonEuclidean_of_nonneg {r : ℝ≥0} (hr : 0 < r) (m : ℕ)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : ∀ k : Fin (m + 1), 0 ≤ z k) :
    mvCramerRate (poissonEuclidean r m) z =
      ∑ k : Fin (m + 1),
        ENNReal.ofReal (((m : ℝ) + 1)⁻¹ * poissonDiv r (((m : ℝ) + 1) * z k)) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [mvCramerRate_def, mvIntegrableExpSet_poissonEuclidean]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨θ, _, rfl⟩
    dsimp only
    rw [mvCgf_poissonEuclidean, ← ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hm.le) (poissonDiv_nonneg hr _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinner : ⟪θ, z⟫_ℝ = ∑ k : Fin (m + 1), θ k * z k := by simp [PiLp.inner_apply, mul_comm]
    rw [hinner, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have haff := affine_le_poissonDiv hr (θ k) (mul_nonneg hm.le (hz k))
    have hmul := mul_le_mul_of_nonneg_left haff (inv_nonneg.mpr hm.le)
    refine le_trans ?_ hmul
    apply le_of_eq
    field_simp [hm.ne']
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεR : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    let δ : ℝ := (ε : ℝ) / ((m : ℝ) + 1)
    have hδ : 0 < δ := div_pos hεR hm
    have hex : ∀ k : Fin (m + 1), ∃ t : ℝ,
        ((m : ℝ) + 1)⁻¹ * poissonDiv r (((m : ℝ) + 1) * z k) - δ ≤
          t * z k - ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp t - 1) := by
      intro k
      let u : ℝ := ((m : ℝ) + 1) * z k
      have hu : 0 ≤ u := mul_nonneg hm.le (hz k)
      rcases lt_or_eq_of_le (poissonDiv_nonneg hr u) with hpos | hzero
      · have hlt : ENNReal.ofReal (poissonDiv r u - ((m : ℝ) + 1) * δ) <
            ⨆ t : ℝ, ENNReal.ofReal (t * u - (r : ℝ) * (Real.exp t - 1)) := by
          rw [← poissonDiv_eq_iSup_affine hr hu]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (sub_lt_self _ (mul_pos hm hδ))
        obtain ⟨t, ht⟩ := lt_iSup_iff.mp hlt
        refine ⟨t, ?_⟩
        have htR : poissonDiv r u - ((m : ℝ) + 1) * δ < t * u - (r : ℝ) * (Real.exp t - 1) := by
          by_contra hnot
          have hle := ENNReal.ofReal_le_ofReal (not_lt.mp hnot)
          exact not_lt_of_ge hle ht
        have hmul := mul_lt_mul_of_pos_left htR (inv_pos.mpr hm)
        have h1 : ((m : ℝ) + 1)⁻¹ * (poissonDiv r u - ((m : ℝ) + 1) * δ) =
            ((m : ℝ) + 1)⁻¹ * poissonDiv r u - δ := by field_simp [hm.ne']
        have h2 : ((m : ℝ) + 1)⁻¹ * (t * u - (r : ℝ) * (Real.exp t - 1)) =
            t * z k - ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp t - 1) := by
          dsimp only [u]; field_simp [hm.ne']
        linarith
      · refine ⟨0, ?_⟩
        rw [← hzero]; simp [hδ.le]
    choose t ht using hex
    let θ : EuclideanSpace ℝ (Fin (m + 1)) := (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm t
    have hsum_ge : (∑ k : Fin (m + 1),
        ((m : ℝ) + 1)⁻¹ * poissonDiv r (((m : ℝ) + 1) * z k)) - (ε : ℝ) ≤
        ⟪θ, z⟫_ℝ - mvCgf (poissonEuclidean r m) θ := by
      have hinner : ⟪θ, z⟫_ℝ = ∑ k : Fin (m + 1), t k * z k := by
        simp [θ, PiLp.inner_apply, mul_comm]
      rw [hinner, mvCgf_poissonEuclidean, ← Finset.sum_sub_distrib]
      have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ ht k
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum_le
      have hδ_sum : ((m + 1 : ℕ) : ℝ) * δ = (ε : ℝ) := by
        dsimp only [δ]; push_cast; exact mul_div_cancel₀ _ hm.ne'
      simp only [θ, WithLp.equiv_symm_apply, PiLp.toLp_apply]
      linarith
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hm.le) (poissonDiv_nonneg hr _))]
    calc ENNReal.ofReal (∑ k : Fin (m + 1),
          ((m : ℝ) + 1)⁻¹ * poissonDiv r (((m : ℝ) + 1) * z k))
        ≤ ENNReal.ofReal ((⟪θ, z⟫_ℝ - mvCgf (poissonEuclidean r m) θ) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (⟪θ, z⟫_ℝ - mvCgf (poissonEuclidean r m) θ) +
            ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
      _ ≤ sSup ((fun η ↦ ENNReal.ofReal (⟪η, z⟫_ℝ - mvCgf (poissonEuclidean r m) η)) '' Set.univ) +
            (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]
          exact add_le_add (le_sSup (Set.mem_image_of_mem _ (Set.mem_univ θ))) le_rfl

private lemma mvCramerRate_poissonEuclidean_of_exists_neg {r : ℝ≥0} (m : ℕ)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : ¬ ∀ k : Fin (m + 1), 0 ≤ z k) :
    mvCramerRate (poissonEuclidean r m) z = ∞ := by
  push Not at hz
  obtain ⟨k₀, hk₀⟩ := hz
  rw [mvCramerRate_def, mvIntegrableExpSet_poissonEuclidean, eq_top_iff]
  refine ENNReal.le_of_forall_pos_le_add fun _ _ _ ↦ ?_
  by_contra hlt_top
  have hne_top : sSup ((fun θ ↦ ENNReal.ofReal (⟪θ, z⟫_ℝ - mvCgf (poissonEuclidean r m) θ)) ''
      Set.univ) < ∞ := lt_of_not_ge fun htop ↦ hlt_top (htop.trans le_self_add)
  let B : ℝ := (sSup ((fun θ ↦ ENNReal.ofReal (⟪θ, z⟫_ℝ - mvCgf (poissonEuclidean r m) θ)) ''
      Set.univ)).toReal + 1
  have hB : 0 < B := by positivity
  let t : ℝ := B / (-z k₀)
  have ht_pos : 0 < t := div_pos hB (neg_pos.mpr hk₀)
  let θ : EuclideanSpace ℝ (Fin (m + 1)) :=
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (Pi.single k₀ (-t))
  have hle : ENNReal.ofReal (⟪θ, z⟫_ℝ - mvCgf (poissonEuclidean r m) θ) ≤
      sSup ((fun η ↦ ENNReal.ofReal (⟪η, z⟫_ℝ - mvCgf (poissonEuclidean r m) η)) '' Set.univ) :=
    le_sSup ⟨θ, Set.mem_univ _, rfl⟩
  have hinner : ⟪θ, z⟫_ℝ = (-t) * z k₀ := by
    simp only [θ, PiLp.inner_apply, WithLp.equiv_symm_apply]
    rw [Finset.sum_eq_single k₀ (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    simp only [Pi.single_eq_same, RCLike.inner_apply, conj_trivial]
    ring
  have hcgf_le : mvCgf (poissonEuclidean r m) θ ≤ 0 := by
    rw [mvCgf_poissonEuclidean]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hj : j = k₀
    · subst hj
      simp only [θ, WithLp.equiv_symm_apply, PiLp.toLp_apply, Pi.single_eq_same]
      have hexp : Real.exp (-t) - 1 ≤ 0 := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht_pos.le)]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hexp
    · simp [θ, hj]
  have hval_ge : B ≤ ⟪θ, z⟫_ℝ - mvCgf (poissonEuclidean r m) θ := by
    have htz : (-t) * z k₀ = B := by
      dsimp only [t]; field_simp [hk₀.ne]
    linarith
  have hofReal_lt : sSup ((fun η ↦ ENNReal.ofReal (⟪η, z⟫_ℝ - mvCgf (poissonEuclidean r m) η)) ''
      Set.univ) < ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hne_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hB).mpr (by dsimp only [B]; linarith)
  exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal hval_ge).trans hle) hofReal_lt

private noncomputable def cumGrid (m : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (k : Fin (m + 2)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < k.1), z j

private noncomputable def linInc (m : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    CadlagUnitInterval :=
  linOfGrid m (cumGrid m z)

private lemma cumGrid_zero (m : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    cumGrid m z ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
  simp [cumGrid]

private lemma cumGrid_succ_sub (m : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin (m + 1)) :
    cumGrid m z ⟨j.1 + 1, by omega⟩ - cumGrid m z ⟨j.1, by omega⟩ = z j := by
  dsimp only [cumGrid]
  have hfilt : (Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 < j.1 + 1) =
      insert j (Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 < j.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with h1 | h2
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr h2
    · rintro (rfl | h2) <;> omega
  have hnot : j ∉ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < j.1) := by simp
  rw [hfilt, Finset.sum_insert hnot, add_sub_cancel_right]

private lemma linInc_apply (m : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1))) (t : unitInterval) :
    linInc m z t = ∑ j : Fin (m + 1), z j * tentWeight m j.1 t := by
  rw [linInc, linOfGrid_apply, cumGrid_zero, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [cumGrid_succ_sub]

private lemma continuous_ofContinuous_cadlag :
    Continuous CadlagUnitInterval.ofContinuous :=
  CadlagUnitInterval.continuous_ofContinuous

private lemma continuous_linOfGrid (m : ℕ) :
    Continuous (linOfGrid m : (Fin (m + 2) → ℝ) → CadlagUnitInterval) := by
  let tentC (j : ℕ) : C(unitInterval, ℝ) :=
    ⟨tentWeight m j, by rw [funext (tentWeight_def m j)]; fun_prop⟩
  let constC (c : ℝ) : C(unitInterval, ℝ) := ContinuousMap.const unitInterval c
  have hconst_cont : Continuous constC :=
    (LipschitzWith.mk_one fun a b ↦
      (ContinuousMap.dist_le dist_nonneg).mpr fun _ ↦ le_rfl).continuous
  let φ : (Fin (m + 2) → ℝ) → C(unitInterval, ℝ) := fun y ↦
    constC (y ⟨0, Nat.zero_lt_succ _⟩) +
      ∑ j : Fin (m + 1), (y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩) • tentC j.1
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have heq : (linOfGrid m : (Fin (m + 2) → ℝ) → CadlagUnitInterval) =
      CadlagUnitInterval.ofContinuous ∘ φ := by
    ext y t
    change y ⟨0, _⟩ + ∑ j : Fin (m + 1), _ = (φ y) t
    simp [φ, constC, tentC]
  rw [heq]
  exact continuous_ofContinuous_cadlag.comp hφ_cont

private lemma continuous_linInc (m : ℕ) : Continuous (linInc m) := by
  have hcum : Continuous (cumGrid m) := by unfold cumGrid; fun_prop
  exact (continuous_linOfGrid m).comp hcum

private lemma mogulskiiPoissonRate_linInc {r : ℝ≥0} (hr : 0 < r) (m : ℕ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) :
    mogulskiiPoissonRate r (linInc m z) = mvCramerRate (poissonEuclidean r m) z := by
  classical
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases hz : ∀ j : Fin (m + 1), 0 ≤ z j
  · have h0 : linInc m z 0 = 0 := by
      rw [linInc_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hle : ((m : ℝ) + 1) * ((0 : unitInterval) : ℝ) - (j.1 : ℝ) ≤ 0 := by
        rw [Icc.coe_zero, mul_zero, zero_sub]; exact neg_nonpos.mpr (Nat.cast_nonneg _)
      rw [tentWeight_def]
      rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle, mul_zero]
    have hmono : Monotone (linInc m z).toFun := fun s t hst ↦ by
      change linInc m z s ≤ linInc m z t
      rw [linInc_apply, linInc_apply]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hz j)
      rw [tentWeight_def]
      exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right
        (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr hst) hm.le) _))
    have hcond : linInc m z 0 = 0 ∧ Monotone (linInc m z).toFun := ⟨h0, hmono⟩
    have hgrid_eq : gridPoissonRate r m (linInc m z) = mvCramerRate (poissonEuclidean r m) z := by
      rw [gridPoissonRate_of_cond r m hcond, mvCramerRate_poissonEuclidean_of_nonneg hr m hz,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : linInc m z (gridPt m (j.1 + 1)) = cumGrid m z ⟨j.1 + 1, by omega⟩ :=
        linOfGrid_gridPt m (cumGrid m z) (by omega)
      have h2 : linInc m z (gridPt m j.1) = cumGrid m z ⟨j.1, by omega⟩ :=
        linOfGrid_gridPt m (cumGrid m z) (by omega)
      rw [h1, h2, cumGrid_succ_sub]
    refine le_antisymm ?_ (hgrid_eq ▸ gridPoissonRate_le_mogulskiiPoissonRate hr m (linInc m z))
    let g (s : ℝ) : ℝ := ∑ j : Fin (m + 1),
      (Set.Ioc ((j.1 : ℝ) / ((m : ℝ) + 1)) (((j.1 : ℝ) + 1) / ((m : ℝ) + 1))).indicator
        (fun _ ↦ ((m : ℝ) + 1) * z j) s
    have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ Finset.sum_nonneg fun j _ ↦
      Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hm.le (hz j)) s
    have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := by
      dsimp only [g]
      refine Finset.induction_on Finset.univ (by simp) fun j s hj ih ↦ ?_
      simp_rw [Finset.sum_insert hj]
      exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioc).add ih
    have hg_rep : ∀ t : unitInterval, linInc m z t = ∫ s in (0 : ℝ)..t.1, g s := by
      intro t
      rw [linInc_apply, intervalIntegral.integral_of_le t.2.1]
      dsimp only [g]
      rw [integral_finsetSum _ fun j _ ↦
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let a : ℝ := (j.1 : ℝ) / ((m : ℝ) + 1)
      let b : ℝ := ((j.1 : ℝ) + 1) / ((m : ℝ) + 1)
      have ha0 : 0 ≤ a := by positivity
      have hinter : Set.Ioc (0 : ℝ) t.1 ∩ Set.Ioc a b = Set.Ioc a (min t.1 b) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff]
        exact ⟨fun ⟨⟨_, h2⟩, h3, h4⟩ ↦ ⟨h3, h2, h4⟩,
          fun ⟨h3, h2, h4⟩ ↦ ⟨⟨ha0.trans_lt h3, h2⟩, h3, h4⟩⟩
      rw [setIntegral_indicator measurableSet_Ioc, hinter, setIntegral_const, Measure.real,
        Real.volume_Ioc, smul_eq_mul]
      have hvol : ENNReal.toReal (ENNReal.ofReal (min t.1 b - a)) * (((m : ℝ) + 1) * z j) =
          z j * tentWeight m j.1 t := by
        have hto : (ENNReal.ofReal (min t.1 b - a)).toReal = max 0 (min t.1 b - a) := by
          rcases le_total 0 (min t.1 b - a) with hge | hle
          · rw [ENNReal.toReal_ofReal hge, max_eq_right hge]
          · rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_left hle]
        rw [hto]
        have htent : ((m : ℝ) + 1) * max 0 (min t.1 b - a) = tentWeight m j.1 t := by
          dsimp only [a, b]; rw [tentWeight_def]
          rcases le_total t.1 ((j.1 : ℝ) / ((m : ℝ) + 1)) with h1 | h1
          · have hmin : min t.1 (((j.1 : ℝ) + 1) / ((m : ℝ) + 1)) = t.1 :=
              min_eq_left (h1.trans (by gcongr; linarith))
            have hle0 : ((m : ℝ) + 1) * t.1 - (j.1 : ℝ) ≤ 0 := by
              have := (le_div_iff₀ hm).mp h1; linarith
            rw [hmin, max_eq_left (sub_nonpos.mpr h1), mul_zero,
              min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
          · rcases le_total t.1 (((j.1 : ℝ) + 1) / ((m : ℝ) + 1)) with h2 | h2
            · have hge0 : 0 ≤ ((m : ℝ) + 1) * t.1 - (j.1 : ℝ) := by
                have := (div_le_iff₀ hm).mp h1; linarith
              have hle1 : ((m : ℝ) + 1) * t.1 - (j.1 : ℝ) ≤ 1 := by
                have := (le_div_iff₀ hm).mp h2; linarith
              rw [min_eq_left h2, max_eq_right (sub_nonneg.mpr h1),
                min_eq_right hle1, max_eq_right hge0]
              field_simp [hm.ne']
            · have hge1 : 1 ≤ ((m : ℝ) + 1) * t.1 - (j.1 : ℝ) := by
                have := (div_le_iff₀ hm).mp h2; linarith
              have hsub_pos : 0 ≤ ((j.1 : ℝ) + 1) / ((m : ℝ) + 1) - (j.1 : ℝ) / ((m : ℝ) + 1) :=
                sub_nonneg.mpr (by gcongr; linarith)
              rw [min_eq_right h2, max_eq_right hsub_pos, min_eq_left hge1,
                max_eq_right zero_le_one]
              field_simp [hm.ne']; ring
        calc max 0 (min t.1 b - a) * (((m : ℝ) + 1) * z j)
            = z j * (((m : ℝ) + 1) * max 0 (min t.1 b - a)) := by ring
          _ = z j * tentWeight m j.1 t := by rw [htent]
      exact hvol.symm
    have hlint : ∫⁻ s in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (poissonDiv r (g s)) =
        mvCramerRate (poissonEuclidean r m) z := by
      rw [← setLIntegral_congr Ioc_ae_eq_Icc, mvCramerRate_poissonEuclidean_of_nonneg hr m hz]
      obtain ⟨hdisj, hunion⟩ := ioc_grid_partition m
      let J (k : ℕ) : Set ℝ := Set.Ioc ((k : ℝ) / ((m : ℝ) + 1)) (((k : ℝ) + 1) / ((m : ℝ) + 1))
      rw [← hunion, lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
      refine Finset.sum_nbij (fun k : ℕ ↦ (⟨min k m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
          Fin (m + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have h1 : k₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
          have h2 : k₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
          simpa [Nat.min_eq_left h1, Nat.min_eq_left h2] using congrArg Fin.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_range.mpr j.2, Fin.ext (Nat.min_eq_left (by omega))⟩)
        fun k hk ↦ ?_
      have hk_lt : k < m + 1 := Finset.mem_range.mp hk
      have hk_min : (⟨min k m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 1)) =
          ⟨k, hk_lt⟩ := Fin.ext (Nat.min_eq_left (by omega))
      rw [hk_min]
      have hconst : ∀ x ∈ J k, g x = ((m : ℝ) + 1) * z ⟨k, hk_lt⟩ := by
        intro x hx; dsimp only [g]; rw [Finset.sum_eq_single ⟨k, hk_lt⟩]
        · exact Set.indicator_of_mem hx _
        · intro i _ hne
          have hne_val : i.1 ≠ k := fun hv ↦ hne (Fin.ext hv)
          exact Set.indicator_of_notMem (fun hxi ↦
            Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr hk)
              (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2)) hne_val.symm) hx hxi) _
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [hconst x hx],
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      have hsub : ((k : ℝ) + 1) / ((m : ℝ) + 1) - (k : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) + 1)⁻¹ := by
        field_simp [hm.ne']; ring
      rw [hsub, ENNReal.ofReal_mul (by positivity), mul_comm]
    rw [mogulskiiPoissonRate_of_cond r hcond]
    exact iInf₂_le_of_le g ⟨Eventually.of_forall fun _ ↦ hg_nn _, hg_int, hg_rep⟩ hlint.le
  · rw [mvCramerRate_poissonEuclidean_of_exists_neg m hz]
    push Not at hz
    obtain ⟨j, hj⟩ := hz
    have hnot_cond : ¬ (linInc m z 0 = 0 ∧ Monotone (linInc m z).toFun) := by
      rintro ⟨_, hmono⟩
      have h1 : linInc m z (gridPt m (j.1 + 1)) = cumGrid m z ⟨j.1 + 1, by omega⟩ :=
        linOfGrid_gridPt m (cumGrid m z) (by omega)
      have h2 : linInc m z (gridPt m j.1) = cumGrid m z ⟨j.1, by omega⟩ :=
        linOfGrid_gridPt m (cumGrid m z) (by omega)
      have hstep : gridPt m j.1 ≤ gridPt m (j.1 + 1) := by
        rw [gridPt_def, gridPt_def]
        exact monotone_clampUnit (by gcongr; exact Nat.le_succ j.1)
      have hle : linInc m z (gridPt m j.1) ≤ linInc m z (gridPt m (j.1 + 1)) := hmono hstep
      linarith [cumGrid_succ_sub m z j]
    exact mogulskiiPoissonRate_of_not_cond r hnot_cond

/-! ### Limit Helpers and Mesh Error Bounds for Rescaled Poisson Processes -/

/-- Upper limsup log-sum inequality along `l` when `ε → 0`. -/
theorem limsup_mul_log_le_of_le_add_speed {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {u v w : ι → ℝ≥0∞} (hle : ∀ᶠ i in l, u i ≤ v i + w i) {a : EReal}
    (hv : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (v i)) l ≤ a)
    (hw : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (w i)) l ≤ a) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l ≤ a :=
  ((limsup_le_limsup (hle.mono fun i hi ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone hi)
      (EReal.coe_nonneg.2 (ε i).2))).trans_eq (limsup_mul_log_add hε _ _)).trans (max_le hv hw)

/-- Lower liminf log-difference inequality along `l` when `ε → 0`. -/
theorem le_liminf_mul_log_of_le_add_speed {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {u v w : ι → ℝ≥0∞} (hle : ∀ᶠ i in l, u i ≤ v i + w i) {z : ℝ}
    (hu : (z : EReal) < liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l)
    (hw : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (w i)) l < (z : EReal)) :
    (z : EReal) ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (v i)) l := by
  obtain ⟨z', hz_z', hz'_u⟩ := EReal.exists_between_coe_real hu
  have hc : Tendsto (fun i ↦ (ε i : ℝ) * Real.log 2) l (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 hε).mul_const (Real.log 2)
  have hev_c : ∀ᶠ i in l, (ε i : ℝ) * Real.log 2 < (z' - z) / 2 :=
    (tendsto_order.1 hc).2 _ (by linarith [EReal.coe_lt_coe_iff.1 hz_z'])
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hle, eventually_lt_of_lt_liminf hz'_u, hev_c,
    eventually_lt_of_limsup_lt hw] with i hi_le hi_u hi_c hi_w
  set c_i : ℝ := (ε i : ℝ) * Real.log 2
  set dv : EReal := ((ε i : ℝ) : EReal) * ENNReal.log (v i)
  set dw : EReal := ((ε i : ℝ) : EReal) * ENNReal.log (w i)
  have hlt_max : (z' : EReal) < (c_i : EReal) + max dv dw :=
    lt_of_lt_of_le hi_u ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone hi_le)
      (EReal.coe_nonneg.2 (ε i).2)).trans (mul_log_add_le_coe_add_max _ _ _))
  have hgood : (c_i : EReal) + (z : EReal) < (z' : EReal) := by
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith [EReal.coe_lt_coe_iff.1 hz_z']
  rcases le_total dv dw with hvw | hwv
  · rw [max_eq_right hvw] at hlt_max
    exact absurd (lt_of_lt_of_le hlt_max (add_le_add le_rfl hi_w.le)) (not_lt_of_ge hgood.le)
  · rw [max_eq_left hwv] at hlt_max
    exact le_of_not_gt fun hcontr ↦
      not_le_of_gt (lt_trans hgood hlt_max) (add_le_add le_rfl hcontr.le)

private noncomputable def poisGridTime (m n : ℕ) (k : Fin (m + 2)) : ℝ≥0 :=
  ⟨(n : ℝ) * ((k.1 : ℝ) / ((m : ℝ) + 1)), by positivity⟩

@[simp]
private lemma coe_poisGridTime (m n : ℕ) (k : Fin (m + 2)) :
    (poisGridTime m n k : ℝ) = (n : ℝ) * ((k.1 : ℝ) / ((m : ℝ) + 1)) := rfl

private noncomputable def poisIncVec {Ω : Type*} (ν : ℝ≥0 → Ω → ℕ) (m n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm fun j ↦
    (n : ℝ)⁻¹ * ((ν (poisGridTime m n j.succ) ω - ν (poisGridTime m n j.castSucc) ω : ℕ) : ℝ)

private lemma measurable_poisIncVec {Ω : Type*} [MeasurableSpace Ω] {ν : ℝ≥0 → Ω → ℕ}
    (hmeas : ∀ t, Measurable (ν t)) (m n : ℕ) :
    Measurable (poisIncVec ν m n) := by
  have hequiv_m : Measurable (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.measurable
  exact hequiv_m.comp (Measurable.of_eval fun _ ↦
    ((measurable_from_nat (f := ((↑) : ℕ → ℝ))).comp ((hmeas _).sub (hmeas _))).const_mul _)

private lemma cumGrid_poisIncVec {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ}
    (h0 : ∀ ω, ν 0 ω = 0) (hmono : ∀ ω, Monotone (ν · ω))
    (hrc : ∀ ω, IsRightContinuous (ν · ω))
    (m n : ℕ) (ω : Ω) (k : Fin (m + 2)) :
    cumGrid m (poisIncVec ν m n ω) k =
      rescaledPoissonCadlag ν hmono hrc n ω (gridPt m k.1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let g_ext (i : ℕ) : ℝ :=
    (n : ℝ)⁻¹ *
      (ν (poisGridTime m n ⟨min i (m + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) ω : ℝ)
  have hbij : cumGrid m (poisIncVec ν m n ω) k =
      ∑ i ∈ Finset.range k.1, (g_ext (i + 1) - g_ext i) := by
    dsimp only [cumGrid]
    refine Finset.sum_nbij (fun j : Fin (m + 1) ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.lt_succ_iff.mp k.2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
      (fun j _ ↦ ?_)
    dsimp only [poisIncVec, WithLp.equiv_symm_apply, PiLp.toLp_apply, g_ext]
    have hf1 : (⟨min (j.1 + 1) (m + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 2)) =
        j.succ := Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt j.2))
    have hf0 : (⟨min j.1 (m + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 2)) =
        j.castSucc := Fin.ext (Nat.min_eq_left j.2.le)
    rw [hf1, hf0, ← mul_sub]
    congr 1
    have hle : ν (poisGridTime m n j.castSucc) ω ≤ ν (poisGridTime m n j.succ) ω :=
      hmono ω (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.1) hm.le)
        (Nat.cast_nonneg n))
    exact Nat.cast_sub hle
  rw [hbij, Finset.sum_range_sub g_ext]
  have hg0 : g_ext 0 = 0 := by
    dsimp only [g_ext]
    have ht0 : poisGridTime m n ⟨min 0 (m + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = 0 := by
      apply NNReal.eq; simp
    rw [ht0, h0 ω]; simp
  have hgk : g_ext k.1 = rescaledPoissonCadlag ν hmono hrc n ω (gridPt m k.1) := by
    dsimp only [g_ext]
    rw [rescaledPoissonCadlag_apply]
    have hk_le : k.1 ≤ m + 1 := Nat.lt_succ_iff.mp k.2
    have hpt : poisGridTime m n ⟨min k.1 (m + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ =
        ⟨(n : ℝ) * (gridPt m k.1).1, mul_nonneg (Nat.cast_nonneg n) (gridPt m k.1).2.1⟩ := by
      apply NNReal.eq
      simp only [coe_poisGridTime, Nat.min_eq_left hk_le, gridPt_coe hk_le]
      rfl
    rw [hpt]
  rw [hg0, hgk, sub_zero]

private lemma prob_dist_poisApprox_gt_le {Ω : Type*} [MeasurableSpace Ω] {r : ℝ≥0}
    {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω} (hν : IsPoissonProcess r ν P)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) :
    P {ω | δ < dist (rescaledPoissonCadlag ν hν.monotone hν.right_continuous n ω)
        (linInc m (poisIncVec ν m n ω))} ≤
      ENNReal.ofReal (((m : ℝ) + 1) *
        Real.exp (-(n : ℝ) * (θ * (δ / 3) - ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp θ - 1)))) := by
  have := hν.isProbabilityMeasure
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Y := rescaledPoissonCadlag ν hν.monotone hν.right_continuous n
  let Bad (j : Fin (m + 1)) : Set Ω :=
    {ω | (n : ℝ) * (δ / 3) <
      ((ν (poisGridTime m n j.succ) ω - ν (poisGridTime m n j.castSucc) ω : ℕ) : ℝ)}
  have hsub : {ω | δ < dist (Y ω) (linInc m (poisIncVec ν m n ω))} ⊆ ⋃ j : Fin (m + 1), Bad j := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, Bad, Set.mem_ofPred_eq, not_lt] at hnot
    have hlin_eq : linInc m (poisIncVec ν m n ω) =
        linOfGrid m (fun k ↦ Y ω (gridPt m k.1)) := by
      rw [linInc]
      congr 1; ext k
      exact cumGrid_poisIncVec hν.eval_zero hν.monotone hν.right_continuous m n ω k
    have hmono_Y : Monotone (Y ω).toFun := fun s t hst ↦
      mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hν.monotone ω (mul_le_mul_of_nonneg_left
          (Subtype.coe_le_coe.mpr hst) hnpos.le))) (inv_nonneg.mpr hnpos.le)
    have hinc : ∀ j : Fin (m + 1), Y ω (gridPt m (j.1 + 1)) - Y ω (gridPt m j.1) ≤ δ / 3 := by
      intro j
      have h1 := (cumGrid_poisIncVec hν.eval_zero hν.monotone hν.right_continuous
        m n ω ⟨j.1 + 1, by omega⟩).symm
      have h2 := (cumGrid_poisIncVec hν.eval_zero hν.monotone hν.right_continuous
        m n ω ⟨j.1, by omega⟩).symm
      have hdiff : Y ω (gridPt m (j.1 + 1)) - Y ω (gridPt m j.1) = poisIncVec ν m n ω j := by
        rw [h1, h2, cumGrid_succ_sub]
      rw [hdiff]
      simp only [poisIncVec, WithLp.equiv_symm_apply, PiLp.toLp_apply]
      rw [inv_mul_le_iff₀ hnpos]
      exact hnot j
    have herr : ∀ k : Fin (m + 2), |Y ω (gridPt m k.1) - Y ω (gridPt m k.1)| ≤ 0 := by simp
    have hd := dist_linOfGrid_le hmono_Y hinc herr
    rw [← hlin_eq] at hd
    have hω' : δ < dist (Y ω) (linInc m (poisIncVec ν m n ω)) := hω
    linarith
  have hBad_le : ∀ j : Fin (m + 1), P (Bad j) ≤ ENNReal.ofReal
      (Real.exp (-(n : ℝ) * (θ * (δ / 3) - ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp θ - 1)))) := by
    intro j
    let Δ : Ω → ℕ := fun ω ↦ ν (poisGridTime m n j.succ) ω - ν (poisGridTime m n j.castSucc) ω
    have hst : poisGridTime m n j.castSucc ≤ poisGridTime m n j.succ :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.1) hm.le) hnpos.le
    have hlaw_Δ : HasLaw Δ
        (poissonMeasure (r * (poisGridTime m n j.succ - poisGridTime m n j.castSucc))) P :=
      hν.hasLaw_sub hst
    let c : ℝ≥0 := r * (poisGridTime m n j.succ - poisGridTime m n j.castSucc)
    have hc_coe : (c : ℝ) = (n : ℝ) * ((r : ℝ) / ((m : ℝ) + 1)) := by
      dsimp only [c]
      rw [NNReal.coe_mul, NNReal.coe_sub hst]
      simp only [coe_poisGridTime, Fin.val_castSucc, Fin.val_succ]
      push_cast; field_simp [hm.ne']; ring
    have hΔ_meas : Measurable Δ := (hν.measurable _).sub (hν.measurable _)
    have hlaw_R : HasLaw (fun ω ↦ (Δ ω : ℝ)) ((poissonMeasure c).map ((↑) : ℕ → ℝ)) P :=
      ⟨(measurable_from_nat (f := ((↑) : ℕ → ℝ))).comp_aemeasurable hlaw_Δ.aemeasurable,
        (Measure.map_map (measurable_from_nat (f := ((↑) : ℕ → ℝ))) hΔ_meas).symm.trans
          (by rw [hlaw_Δ.map_eq])⟩
    let a : ℝ := Real.exp (θ * ((n : ℝ) * (δ / 3)))
    have hsub_exp : Bad j ⊆ {ω | ENNReal.ofReal a ≤
        ENNReal.ofReal (Real.exp (θ * (Δ ω : ℝ)))} := fun ω hω ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (le_of_lt hω) hθ.le))
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P)
      (f := fun ω ↦ ENNReal.ofReal (Real.exp (θ * (Δ ω : ℝ))))
      ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_from_nat (f := ((↑) : ℕ → ℝ))).comp
          ((hν.measurable _).sub (hν.measurable _)))))).aemeasurable) (ENNReal.ofReal a)
    have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (Δ ω : ℝ))) ∂P =
        ENNReal.ofReal (Real.exp ((c : ℝ) * (Real.exp θ - 1))) := by
      have hint_P : Integrable (fun ω ↦ Real.exp (θ * (Δ ω : ℝ))) P := by
        have h1 := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure c θ
        rw [← hlaw_R.map_eq] at h1
        exact (integrable_map_measure (g := fun x : ℝ ↦ Real.exp (θ * x))
          (by fun_prop) hlaw_R.aemeasurable).mp h1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_P
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      congr 1
      have hmap_int : ∫ ω, Real.exp (θ * (Δ ω : ℝ)) ∂P =
          ∫ x : ℝ, Real.exp (θ * x) ∂((poissonMeasure c).map ((↑) : ℕ → ℝ)) := by
        rw [← hlaw_R.map_eq, integral_map hlaw_R.aemeasurable (by fun_prop)]
      have hmgf := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure c) θ
      rw [hmap_int]
      simpa [ProbabilityTheory.mgf] using hmgf
    rw [hlint] at hmarkov
    have ha_ne0 : ENNReal.ofReal a ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have ha_netop : ENNReal.ofReal a ≠ ∞ := ENNReal.ofReal_ne_top
    have hle_div : P (Bad j) ≤
        ENNReal.ofReal (Real.exp ((c : ℝ) * (Real.exp θ - 1))) / ENNReal.ofReal a := by
      refine (measure_mono hsub_exp).trans ?_
      rwa [ENNReal.le_div_iff_mul_le (Or.inl ha_ne0) (Or.inl ha_netop), mul_comm]
    refine hle_div.trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos (θ * ((n : ℝ) * (δ / 3)))),
      ← Real.exp_sub, hc_coe]
    congr 2; ring
  calc P {ω | δ < dist (Y ω) (linInc m (poisIncVec ν m n ω))}
      ≤ ∑ j : Fin (m + 1), P (Bad j) :=
        (measure_mono hsub).trans ((measure_iUnion_le _).trans (by rw [tsum_fintype]))
    _ ≤ ∑ _ : Fin (m + 1), ENNReal.ofReal
          (Real.exp (-(n : ℝ) * (θ * (δ / 3) - ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp θ - 1)))) :=
        Finset.sum_le_sum fun j _ ↦ hBad_le j
    _ = ENNReal.ofReal (((m : ℝ) + 1) *
          Real.exp (-(n : ℝ) * (θ * (δ / 3) - ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp θ - 1)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring

private lemma limsup_prob_dist_poisApprox_lt {Ω : Type*} [MeasurableSpace Ω] {r : ℝ≥0}
    {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω} (hν : IsPoissonProcess r ν P)
    {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      limsup (fun n : ℕ ↦
        ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
          ENNReal.log (P {ω | δ <
            dist (rescaledPoissonCadlag ν hν.monotone hν.right_continuous n ω)
              (linInc m (poisIncVec ν m n ω))})) atTop < (z : EReal) := by
  let θ : ℝ := 3 * (|z| + 3) / δ
  have hθ : 0 < θ := by positivity
  have hθδ : θ * (δ / 3) = |z| + 3 := by dsimp only [θ]; field_simp [hδ.ne']
  obtain ⟨M, hM⟩ := exists_nat_gt ((r : ℝ) * (Real.exp θ - 1))
  refine (eventually_ge_atTop M).mono fun m hm ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpen_lt : ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp θ - 1) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hm_pos]
    exact hM.trans_le (by have : (M : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith)
  have hrate_ge : |z| + 2 ≤ θ * (δ / 3) - ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp θ - 1) := by
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((m : ℝ) + 1)
  have hlim : limsup (fun n : ℕ ↦
      ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
        ENNReal.log (P {ω | δ <
          dist (rescaledPoissonCadlag ν hν.monotone hν.right_continuous n ω)
            (linInc m (poisIncVec ν m n ω))})) atTop ≤
      ((- (|z| + 1) : ℝ) : EReal) := by
    refine limsup_mul_ennrealLog_le_of_eventually_le_exp
      (eventually_invSpeed_pos tendsto_natCast_atTop_atTop)
      ((eventually_ge_atTop (max 1 N₀)).mono fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnN : N₀ ≤ n := le_trans (le_max_right _ _) hn
    refine (prob_dist_poisApprox_gt_le hν m hn1 hδ hθ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm_le_exp : (m : ℝ) + 1 ≤ Real.exp (n : ℝ) := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
      linarith [Real.add_one_le_exp (n : ℝ)]
    have hexp_mono : Real.exp (-(n : ℝ) * (θ * (δ / 3) -
        ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp θ - 1))) ≤
        Real.exp (-(n : ℝ) * (|z| + 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hspeed_coe : (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) = (n : ℝ)⁻¹ := by
      rw [invSpeed_def, Real.toNNReal_inv, NNReal.coe_inv, Real.coe_toNNReal _ (Nat.cast_nonneg n)]
    calc ((m : ℝ) + 1) * Real.exp (-(n : ℝ) * (θ * (δ / 3) -
            ((r : ℝ) / ((m : ℝ) + 1)) * (Real.exp θ - 1)))
        ≤ Real.exp (n : ℝ) * Real.exp (-(n : ℝ) * (|z| + 2)) :=
          mul_le_mul hm_le_exp hexp_mono (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((- (|z| + 1)) / (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ)) := by
          rw [hspeed_coe, div_inv_eq_mul, ← Real.exp_add]; congr 1; ring
  exact hlim.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith [neg_abs_le z]))

private lemma hasLDP_poisIncVec {Ω : Type*} [MeasurableSpace Ω] {r : ℝ≥0}
    {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω} (hν : IsPoissonProcess r ν P) (m : ℕ) :
    HasLDP atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (poisIncVec ν m n))
      (mvCramerRate (poissonEuclidean r m)) := by
  have := hν.isProbabilityMeasure
  let μ := poissonEuclidean r m
  have h0_int : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ interior (mvIntegrableExpSet μ) := by
    rw [mvIntegrableExpSet_poissonEuclidean, interior_univ]; exact Set.mem_univ _
  have hLDP_base := hasLDP_mvEmpiricalMean (μ := μ) h0_int
  let hequiv := (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
  have hequiv_m : Measurable hequiv :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.measurable
  have hlaw_eq : ∀ k : ℕ, P.map (poisIncVec ν m (k + 1)) =
      (Measure.pi fun _ : Fin (k + 1) ↦ μ).map (mvSampleMean k) := by
    intro k
    let c₀ : ℝ≥0 := r / (m + 1 : ℝ≥0)
    let scaleFn : (Fin (m + 1) → ℕ) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun w ↦ hequiv fun j ↦ (((k + 1 : ℕ) : ℝ))⁻¹ * (w j : ℝ)
    have hscale_meas : Measurable scaleFn :=
      hequiv_m.comp (Measurable.of_eval fun j ↦
        ((measurable_from_nat (f := ((↑) : ℕ → ℝ))).comp (measurable_pi_apply j)).const_mul _)
    have hLHS : P.map (poisIncVec ν m (k + 1)) =
        (Measure.pi fun _ : Fin (m + 1) ↦
          poissonMeasure (((k + 1 : ℕ) : ℝ≥0) * c₀)).map scaleFn := by
      let rawInc (ω : Ω) (j : Fin (m + 1)) : ℕ :=
        ν (poisGridTime m (k + 1) j.succ) ω - ν (poisGridTime m (k + 1) j.castSucc) ω
      have hraw_meas : Measurable rawInc :=
        Measurable.of_eval fun _ ↦ (hν.measurable _).sub (hν.measurable _)
      have hcomp : poisIncVec ν m (k + 1) = scaleFn ∘ rawInc := rfl
      rw [hcomp, ← Measure.map_map hscale_meas hraw_meas]
      congr 1
      have hmono_grid : Monotone (poisGridTime m (k + 1)) := fun i j hij ↦
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)) (by positivity)
      have hind := hν.hasIndepIncrements (m + 1) (poisGridTime m (k + 1)) hmono_grid
      refine (hind.hasLaw_pi fun j ↦ ?_).map_eq
      have hst : poisGridTime m (k + 1) j.castSucc ≤ poisGridTime m (k + 1) j.succ :=
        hmono_grid (Fin.castSucc_le_succ j)
      have hlaw := hν.hasLaw_sub hst
      have hrate : r * (poisGridTime m (k + 1) j.succ - poisGridTime m (k + 1) j.castSucc) =
          ((k + 1 : ℕ) : ℝ≥0) * c₀ := by
        apply NNReal.eq
        dsimp only [c₀]
        rw [NNReal.coe_mul, NNReal.coe_sub hst, NNReal.coe_mul, NNReal.coe_div,
          NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
        simp only [coe_poisGridTime, Fin.val_castSucc, Fin.val_succ]
        have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        push_cast; field_simp [hm.ne']; ring
      rwa [hrate] at hlaw
    have hRHS : (Measure.pi fun _ : Fin (k + 1) ↦ μ).map (mvSampleMean k) =
        (Measure.pi fun _ : Fin (m + 1) ↦
          poissonMeasure (((k + 1 : ℕ) : ℝ≥0) * c₀)).map scaleFn := by
      let ν₁ : Measure (Fin (m + 1) → ℕ) := Measure.pi fun _ : Fin (m + 1) ↦ poissonMeasure c₀
      let castVec : (Fin (m + 1) → ℕ) → EuclideanSpace ℝ (Fin (m + 1)) :=
        fun w ↦ hequiv fun j ↦ (w j : ℝ)
      have hcast_meas : Measurable castVec :=
        hequiv_m.comp (Measurable.of_eval fun j ↦
          (measurable_from_nat (f := ((↑) : ℕ → ℝ))).comp (measurable_pi_apply j))
      have hμ_eq : μ = ν₁.map castVec := by
        dsimp only [μ, poissonEuclidean, ν₁, castVec]
        rw [← Measure.pi_map_pi fun _ ↦ (measurable_from_nat (f := ((↑) : ℕ → ℝ))).aemeasurable,
          Measure.map_map hequiv_m (f := fun (x : Fin (m + 1) → ℕ) i ↦ (x i : ℝ))
            (Measurable.of_eval fun j ↦
              (measurable_from_nat (f := ((↑) : ℕ → ℝ))).comp (measurable_pi_apply j))]
        rfl
      have hsum_nat_meas : ∀ s : ℕ,
          Measurable (fun y : Fin (s + 1) → Fin (m + 1) → ℕ ↦ ∑ i : Fin (s + 1), y i) :=
        fun s ↦ Measurable.of_eval fun j ↦ by
          have hfn : (fun y : Fin (s + 1) → Fin (m + 1) → ℕ ↦ (∑ i : Fin (s + 1), y i) j) =
              fun y ↦ ∑ i : Fin (s + 1), y i j := by
            ext y; simp
          rw [hfn]
          exact Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_pi_apply j).comp (measurable_pi_apply i)
      have hadd_nat_meas :
          Measurable (fun p : (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ) ↦ p.1 + p.2) :=
        Measurable.of_eval fun j ↦
          ((measurable_pi_apply j).comp measurable_fst).add
            ((measurable_pi_apply j).comp measurable_snd)
      have hsum_pi : ∀ s : ℕ,
          (Measure.pi fun _ : Fin (s + 1) ↦ ν₁).map (fun y ↦ ∑ i : Fin (s + 1), y i) =
            Measure.pi fun _ : Fin (m + 1) ↦ poissonMeasure (((s + 1 : ℕ) : ℝ≥0) * c₀) := by
        intro s
        induction s with
        | zero =>
          have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ ν₁) 0
          have hfn : (fun y : Fin 1 → Fin (m + 1) → ℕ ↦ ∑ i : Fin 1, y i) = fun y ↦ y 0 := by
            ext y j; simp
          simpa [hfn, ν₁] using hmp.map_eq
        | succ s ih =>
          have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (s + 2) ↦ ν₁) 0
          rw [← hsplit.symm.map_eq, Measure.map_map (hsum_nat_meas (s + 1)) hsplit.symm.measurable]
          have hfn : ((fun y : Fin (s + 2) → Fin (m + 1) → ℕ ↦ ∑ i : Fin (s + 2), y i) ∘
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 2) ↦ Fin (m + 1) → ℕ) 0).symm) =
              (fun p : (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ) ↦ p.1 + p.2) ∘
                Prod.map id (fun y : Fin (s + 1) → Fin (m + 1) → ℕ ↦
                  ∑ i : Fin (s + 1), y i) := by
            ext ⟨x₀, y⟩ j
            rw [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
              Fin.sum_univ_succ]
            simp
          rw [hfn, ← Measure.map_map hadd_nat_meas (measurable_id.prodMap (hsum_nat_meas s)),
            ← Measure.map_prod_map _ _ measurable_id (hsum_nat_meas s), Measure.map_id, ih]
          change ν₁ ∗ (Measure.pi fun _ : Fin (m + 1) ↦
            poissonMeasure (((s + 1 : ℕ) : ℝ≥0) * c₀)) = _
          rw [TauCeti.Probability.pi_poissonMeasure_conv_pi_poissonMeasure]
          congr 1; funext _; congr 1
          apply NNReal.eq; push_cast; ring
      have hprod : (Measure.pi fun _ : Fin (k + 1) ↦ μ) =
          (Measure.pi fun _ : Fin (k + 1) ↦ ν₁).map (fun y i ↦ castVec (y i)) := by
        simp_rw [hμ_eq]
        exact (Measure.pi_map_pi fun _ ↦ hcast_meas.aemeasurable).symm
      have hmap_cast_meas :
          Measurable (fun (y : Fin (k + 1) → Fin (m + 1) → ℕ) i ↦ castVec (y i)) :=
        Measurable.of_eval fun i ↦ hcast_meas.comp (measurable_pi_apply i)
      rw [hprod, Measure.map_map (measurable_mvSampleMean k) hmap_cast_meas]
      have hcomp2 : mvSampleMean k ∘ (fun (y : Fin (k + 1) → Fin (m + 1) → ℕ) i ↦ castVec (y i)) =
          scaleFn ∘ (fun y : Fin (k + 1) → Fin (m + 1) → ℕ ↦ ∑ i : Fin (k + 1), y i) := by
        ext y j
        simp [mvSampleMean_def, castVec, scaleFn, hequiv]
      rw [hcomp2, ← Measure.map_map hscale_meas (hsum_nat_meas k), hsum_pi k]
    exact hLHS.trans hRHS.symm
  have hspeed_eq : ∀ k : ℕ, invSpeed (fun n : ℕ ↦ (n : ℝ)) (k + 1) = ((k + 1 : ℝ≥0))⁻¹ := by
    intro k; rw [invSpeed_def, Real.toNNReal_inv]; congr 1; ext; simp
  refine ⟨hLDP_base.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · have h1 := hLDP_base.lower_bound G hG
    rw [← liminf_nat_add (fun n ↦
      ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
        ENNReal.log ((P.map (poisIncVec ν m n)) G)) 1]
    simpa only [hspeed_eq, hlaw_eq] using h1
  · have h2 := hLDP_base.upper_bound F hF
    rw [← limsup_nat_add (fun n ↦
      ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
        ENNReal.log ((P.map (poisIncVec ν m n)) F)) 1]
    simpa only [hspeed_eq, hlaw_eq] using h2

/-! ### Lemma 3: Mogulskii's Sample-Path LDP for the Rescaled Poisson Process -/

/-- **Mogulskii's sample-path LDP for the homogeneous Poisson process**
(Lemma `\label{l.3}`, `wr1.tex` lines 957–966): for `0 < r` and any rate-`r` homogeneous Poisson
process `ν`, the rescaled càdlàg trajectories $\nu_n(t) = n^{-1}\nu(n t)$ satisfy a full large
deviation principle in `(CadlagUnitInterval, dist)` (equipped with the cylindrical
$\sigma$-algebra) at speed $n \to +\infty$ with good rate functional `mogulskiiPoissonRate r`. -/
theorem hasLDP_rescaledPoisson_cadlag {Ω : Type*} [MeasurableSpace Ω] {r : ℝ≥0} (hr : 0 < r)
    {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω} (hν : IsPoissonProcess r ν P) :
    HasLDP atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (rescaledPoissonCadlag ν hν.monotone hν.right_continuous n))
      (mogulskiiPoissonRate r) := by
  have := hν.isProbabilityMeasure
  let Y := rescaledPoissonCadlag ν hν.monotone hν.right_continuous
  have hY_meas : ∀ n, Measurable (Y n) :=
    measurable_rescaledPoissonCadlag hν.measurable hν.monotone hν.right_continuous
  have hε_tend : Tendsto (invSpeed fun n : ℕ ↦ (n : ℝ)) atTop (𝓝 0) :=
    tendsto_invSpeed_zero tendsto_natCast_atTop_atTop
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < invSpeed (fun n : ℕ ↦ (n : ℝ)) n :=
    eventually_invSpeed_pos tendsto_natCast_atTop_atTop
  have hgood := isGoodRateFunction_mogulskiiPoissonRate hr
  refine ⟨hgood.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · rw [EReal.neg_le, EReal.coe_ennreal_iInf]
    refine le_iInf fun f ↦ ?_
    rw [EReal.coe_ennreal_iInf]
    refine le_iInf fun hfG ↦ EReal.neg_le.mp ?_
    rcases eq_top_or_lt_top (mogulskiiPoissonRate r f) with htop | hlt_top
    · simp [htop]
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hG f hfG
    refine EReal.ge_of_forall_gt_iff_ge.mp fun z hz ↦ ?_
    let C : ℝ := (mogulskiiPoissonRate r f).toReal
    have hC : 0 ≤ C := ENNReal.toReal_nonneg
    have hf_le : mogulskiiPoissonRate r f ≤ ENNReal.ofReal C :=
      (ENNReal.ofReal_toReal hlt_top.ne).symm.le
    have hgrid (n : ℕ) : gridPoissonRate r n f ≤ ENNReal.ofReal C :=
      (gridPoissonRate_le_mogulskiiPoissonRate hr n f).trans hf_le
    have hf_cond : f 0 = 0 ∧ Monotone f.toFun := by
      by_contra hnot
      have h0 := hgrid 0
      rw [gridPoissonRate_of_not_cond r 0 hnot] at h0
      exact not_lt_of_ge h0 ENNReal.ofReal_lt_top
    let M_mod : ℝ := max 2 (12 * C / δ + 1)
    have hM_mod : 0 < M_mod := by positivity
    have hCM : C / M_mod ≤ δ / 12 := by
      rw [div_le_iff₀ hM_mod]
      have hle_M : 12 * C / δ ≤ M_mod :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right (2 : ℝ) (12 * C / δ + 1))
      have := (div_le_iff₀ hδ).mp hle_M
      linarith
    let K_mod : ℝ := (r : ℝ) * (Real.exp M_mod - 1) + 1
    have hK_mod : 0 < K_mod := by have := Real.one_le_exp hM_mod.le; positivity
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (12 * K_mod / δ)
    have hev_err := limsup_prob_dist_poisApprox_lt hν (half_pos hδ) z
    obtain ⟨m, hm₁, hm_err⟩ := ((eventually_ge_atTop M₁).and hev_err).exists
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinc_f (j : Fin (m + 1)) : f (gridPt m (j.1 + 1)) - f (gridPt m j.1) ≤ δ / 6 := by
      have hgrid_j : gridPt m j.1 ≤ gridPt m (j.1 + 1) := by
        rw [gridPt_def, gridPt_def]
        exact monotone_clampUnit (by gcongr; exact Nat.le_succ j.1)
      have hb := sublevel_modulus_of_forall_grid_le hr hf_cond hC hgrid hM_mod hgrid_j
      have hstep : (gridPt m (j.1 + 1) : ℝ) - (gridPt m j.1 : ℝ) = ((m : ℝ) + 1)⁻¹ := by
        rw [gridPt_coe (by omega), gridPt_coe (by omega)]; push_cast; field_simp [hm_pos.ne']; ring
      rw [hstep, add_div] at hb
      have hM1 : 1 ≤ M_mod := by linarith [le_max_left (2 : ℝ) (12 * C / δ + 1)]
      have hpos_r : 0 ≤ (r : ℝ) * (Real.exp M_mod - 1) := by
        have := Real.one_le_exp hM_mod.le; positivity
      have hdiv : ((m : ℝ) + 1)⁻¹ * (r : ℝ) * (Real.exp M_mod - 1) / M_mod ≤
          ((m : ℝ) + 1)⁻¹ * ((r : ℝ) * (Real.exp M_mod - 1)) := by
        rw [mul_assoc]; exact div_le_self (by positivity) hM1
      have hm_step : ((m : ℝ) + 1)⁻¹ * ((r : ℝ) * (Real.exp M_mod - 1)) < δ / 12 := by
        have hlt : 12 * K_mod / δ < (m : ℝ) + 1 := hM₁.trans (by
          have : (M₁ : ℝ) ≤ m := Nat.cast_le.mpr hm₁; linarith)
        have hinv : ((m : ℝ) + 1)⁻¹ < δ / (12 * K_mod) := by
          rw [inv_lt_comm₀ hm_pos (by positivity), inv_div]; exact hlt
        have hmul := mul_lt_mul_of_pos_right hinv (by positivity : 0 < 12 * K_mod)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        nlinarith
      linarith
    let z_f : EuclideanSpace ℝ (Fin (m + 1)) := (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
      fun j ↦ f (gridPt m (j.1 + 1)) - f (gridPt m j.1)
    have hcum_zf : cumGrid m z_f = fun k : Fin (m + 2) ↦ f (gridPt m k.1) := by
      ext k
      let g_ext (i : ℕ) : ℝ := f (gridPt m (min i (m + 1)))
      have hbij : cumGrid m z_f k = ∑ i ∈ Finset.range k.1, (g_ext (i + 1) - g_ext i) := by
        dsimp only [cumGrid]
        refine Finset.sum_nbij (fun j : Fin (m + 1) ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.lt_succ_iff.mp k.2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
          (fun j _ ↦ ?_)
        simp only [z_f, WithLp.equiv_symm_apply, PiLp.toLp_apply, g_ext]
        rw [Nat.min_eq_left (Nat.succ_le_of_lt j.2), Nat.min_eq_left j.2.le]
      rw [hbij, Finset.sum_range_sub g_ext]
      have hg0 : g_ext 0 = 0 := by
        dsimp only [g_ext]
        have hpt0 : gridPt m (min 0 (m + 1)) = 0 := by ext; simp [gridPt_def]
        rw [hpt0, hf_cond.1]
      have hgk : g_ext k.1 = f (gridPt m k.1) := by
        dsimp only [g_ext]; rw [Nat.min_eq_left (Nat.lt_succ_iff.mp k.2)]
      rw [hg0, hgk, sub_zero]
    have hdist_zf : dist (linInc m z_f) f < δ / 2 := by
      rw [dist_comm, linInc, hcum_zf]
      have herr : ∀ k : Fin (m + 2), |f (gridPt m k.1) - f (gridPt m k.1)| ≤ 0 := by simp
      have hd := dist_linOfGrid_le hf_cond.2 hinc_f herr
      linarith
    let U : Set (EuclideanSpace ℝ (Fin (m + 1))) := (linInc m) ⁻¹' Metric.ball f (δ / 2)
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage (continuous_linInc m)
    have hzf_U : z_f ∈ U := hdist_zf
    have hrate_zf : mvCramerRate (poissonEuclidean r m) z_f ≤ mogulskiiPoissonRate r f := by
      have hz_nn : ∀ j : Fin (m + 1), 0 ≤ z_f j := fun j ↦ by
        simp only [z_f, WithLp.equiv_symm_apply, PiLp.toLp_apply]
        refine sub_nonneg.mpr (hf_cond.2 ?_)
        rw [gridPt_def, gridPt_def]
        exact monotone_clampUnit (by gcongr; exact Nat.le_succ j.1)
      rw [mvCramerRate_poissonEuclidean_of_nonneg hr m hz_nn]
      refine le_trans ?_ (gridPoissonRate_le_mogulskiiPoissonRate hr m f)
      rw [gridPoissonRate_of_cond r m hf_cond, ← Fin.sum_univ_eq_sum_range]
      refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp [z_f]
    have hmeas_ineq : ∀ᶠ n : ℕ in atTop,
        ((P.map (poisIncVec ν m n)) U) ≤
          ((P.map (Y n)) G) + P {ω | δ / 2 < dist (Y n ω) (linInc m (poisIncVec ν m n ω))} := by
      refine (eventually_ge_atTop 1).mono fun n _ ↦ ?_
      have hball_le : ((P.map (Y n)) (Metric.ball f δ)) ≤ ((P.map (Y n)) G) :=
        measure_mono hball_sub
      refine le_trans ?_ (add_le_add_left hball_le _)
      rw [Measure.map_apply (measurable_poisIncVec hν.measurable m n) hU_open.measurableSet,
        Measure.map_apply (hY_meas n) (measurableSet_ball_cadlagUnitInterval f δ)]
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
      by_cases hd : δ / 2 < dist (Y n ω) (linInc m (poisIncVec ν m n ω))
      · exact Or.inr hd
      · refine Or.inl ?_
        have hUω : dist (linInc m (poisIncVec ν m n ω)) f < δ / 2 := hω
        rw [Set.mem_preimage, Metric.mem_ball]
        linarith [dist_triangle (Y n ω) (linInc m (poisIncVec ν m n ω)) f, not_lt.mp hd]
    have hlow_U : (z : EReal) < liminf (fun n : ℕ ↦
        ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
          ENNReal.log (((P.map (poisIncVec ν m n)) U))) atTop := by
      have hinf_le : (⨅ x ∈ U, mvCramerRate (poissonEuclidean r m) x) ≤
          mogulskiiPoissonRate r f :=
        (iInf₂_le z_f hzf_U).trans hrate_zf
      have hneg_ge : -(mogulskiiPoissonRate r f : EReal) ≤
          -((⨅ x ∈ U, mvCramerRate (poissonEuclidean r m) x : ℝ≥0∞) : EReal) :=
        EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le)
      exact lt_of_lt_of_le hz (hneg_ge.trans ((hasLDP_poisIncVec hν m).lower_bound U hU_open))
    exact le_liminf_mul_log_of_le_add_speed hε_tend hmeas_ineq hlow_U hm_err
  · rcases F.eq_empty_or_nonempty with rfl | _
    · have hbot : limsup (fun n : ℕ ↦
          ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
            ENNReal.log (((P.map (Y n)) ∅))) atTop = ⊥ := by
        simp only [measure_empty, ENNReal.log_zero]
        rw [limsup_congr (hε_pos.mono fun n hn ↦
          EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr hn))), limsup_const_bot]
      rw [hbot]; exact bot_le
    have hbound_δ : ∀ δ : ℝ, 0 < δ →
        limsup (fun n : ℕ ↦
          ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
            ENNReal.log (((P.map (Y n)) F))) atTop ≤
          -((⨅ y ∈ Metric.cthickening δ F, mogulskiiPoissonRate r y : ℝ≥0∞) : EReal) := by
      intro δ hδ
      have hFδ_closed : IsClosed (Metric.cthickening δ F) := Metric.isClosed_cthickening
      refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
      obtain ⟨m, hm_err⟩ := (limsup_prob_dist_poisApprox_lt hν hδ z).exists
      let π_m (u : CadlagUnitInterval) (k : Fin (m + 2)) : ℝ := u (gridPt m k.1)
      have hπ_meas : Measurable π_m :=
        measurable_pi_iff.mpr fun k ↦ measurable_eval_cadlagUnitInterval _
      let H_δ : Set (Fin (m + 2) → ℝ) :=
        (linOfGrid m) ⁻¹' Metric.cthickening δ F
      have hH_closed : IsClosed H_δ := hFδ_closed.preimage (continuous_linOfGrid m)
      let E_err : Set CadlagUnitInterval :=
        {u : CadlagUnitInterval | δ < dist u (linOfGrid m (π_m u))}
      have hE_err_meas : MeasurableSet E_err := by
        have heq : E_err = ⋃ q : ℚ,
            {u : CadlagUnitInterval |
              δ < |u (clampUnit q) - linOfGrid m (π_m u) (clampUnit q)|} := by
          ext u; simp only [E_err, Set.mem_ofPred_eq, Set.mem_iUnion]
          refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦
            hq.trans_le (CadlagUnitInterval.abs_sub_le_dist u _ (clampUnit q))⟩
          by_contra hnot
          push Not at hnot
          have hle : dist u (linOfGrid m (π_m u)) ≤ δ := by
            rw [dist_eq_iSup_rat_cadlagUnitInterval]
            exact ciSup_le hnot
          exact not_lt_of_ge hle h
        rw [heq]
        refine MeasurableSet.iUnion fun q ↦ ?_
        have hlin_q : Measurable (fun u : CadlagUnitInterval ↦
            linOfGrid m (π_m u) (clampUnit q)) := by
          simp only [linOfGrid_apply]
          refine (measurable_eval_cadlagUnitInterval _).add
            (Finset.measurable_sum _ fun j _ ↦
              (((measurable_eval_cadlagUnitInterval _).sub
                (measurable_eval_cadlagUnitInterval _)).mul measurable_const))
        exact show MeasurableSet
            ((fun u : CadlagUnitInterval ↦
              |u (clampUnit q) - linOfGrid m (π_m u) (clampUnit q)|) ⁻¹' Set.Ioi δ) from
          measurableSet_Ioi.preimage
            ((measurable_eval_cadlagUnitInterval (clampUnit q)).sub hlin_q).norm
      let E_tot : Set CadlagUnitInterval := E_err ∪ (π_m ⁻¹' H_δ)
      have hE_tot_meas : MeasurableSet E_tot :=
        hE_err_meas.union (hπ_meas hH_closed.measurableSet)
      have hF_sub_E : F ⊆ E_tot := fun u hu ↦ by
        by_cases hd : δ < dist u (linOfGrid m (π_m u))
        · exact Or.inl hd
        · refine Or.inr ?_
          change linOfGrid m (π_m u) ∈ Metric.cthickening δ F
          exact Metric.mem_cthickening_of_dist_le _ _ δ F hu
            (by rw [dist_comm]; exact not_lt.mp hd)
      let U_m : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
        (linInc m) ⁻¹' Metric.cthickening δ F
      have hU_m_closed : IsClosed U_m := hFδ_closed.preimage (continuous_linInc m)
      have hmeas_ineq : ∀ᶠ n : ℕ in atTop,
          ((P.map (Y n)) F) ≤
            ((P.map (poisIncVec ν m n)) U_m) +
              P {ω | δ < dist (Y n ω) (linInc m (poisIncVec ν m n ω))} := by
        refine (eventually_ge_atTop 1).mono fun n _ ↦ ?_
        refine (measure_mono hF_sub_E).trans ?_
        rw [Measure.map_apply (hY_meas n) hE_tot_meas,
          Measure.map_apply (measurable_poisIncVec hν.measurable m n) hU_m_closed.measurableSet]
        refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
        have hlin_eq : linOfGrid m (π_m (Y n ω)) = linInc m (poisIncVec ν m n ω) := by
          rw [linInc]; congr 1; ext k
          exact (cumGrid_poisIncVec hν.eval_zero hν.monotone hν.right_continuous m n ω k).symm
        rcases hω with herr | hmem
        · refine Or.inr ?_
          change δ < dist (Y n ω) (linOfGrid m (π_m (Y n ω))) at herr
          rwa [hlin_eq] at herr
        · refine Or.inl ?_
          change linOfGrid m (π_m (Y n ω)) ∈ Metric.cthickening δ F at hmem
          rwa [hlin_eq] at hmem
      have hup_Um : limsup (fun n : ℕ ↦
          ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
            ENNReal.log (((P.map (poisIncVec ν m n)) U_m))) atTop ≤ (z : EReal) := by
        refine ((hasLDP_poisIncVec hν m).upper_bound U_m hU_m_closed).trans ?_
        have hinf_ge : (⨅ y ∈ Metric.cthickening δ F, mogulskiiPoissonRate r y) ≤
            ⨅ x ∈ U_m, mvCramerRate (poissonEuclidean r m) x := by
          refine le_iInf₂ fun w hwU ↦ ?_
          rw [← mogulskiiPoissonRate_linInc hr m w]
          exact iInf₂_le (linInc m w) hwU
        have hneg_le : -((⨅ x ∈ U_m, mvCramerRate (poissonEuclidean r m) x : ℝ≥0∞) : EReal) ≤
            -((⨅ y ∈ Metric.cthickening δ F, mogulskiiPoissonRate r y : ℝ≥0∞) : EReal) :=
          EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_ge)
        exact hneg_le.trans hz.le
      exact limsup_mul_log_le_of_le_add_speed hε_tend hmeas_ineq hup_Um hm_err.le
    refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
    rcases lt_or_ge (-z) 0 with hzn | hz0
    · exact (hbound_δ 1 zero_lt_one).trans
        ((show -((⨅ y ∈ Metric.cthickening 1 F, mogulskiiPoissonRate r y : ℝ≥0∞) : EReal) ≤ 0 by
          simp [EReal.coe_ennreal_nonneg]).trans (EReal.coe_pos.mpr (neg_neg_iff_pos.mp hzn)).le)
    · have hrz : ENNReal.ofReal (-z) < ⨅ y ∈ F, mogulskiiPoissonRate r y := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
          max_eq_left hz0, EReal.coe_neg]
        simpa using EReal.neg_lt_neg_iff.mpr hz
      have hK := hgood.isCompact_sublevel (ENNReal.ofReal (-z)) ENNReal.ofReal_ne_top
      have hdisj : Disjoint
          {y : CadlagUnitInterval | mogulskiiPoissonRate r y ≤ ENNReal.ofReal (-z)}
          F :=
        Set.disjoint_left.mpr fun y hy hyF ↦ not_lt_of_ge ((biInf_le _ hyF).trans hy) hrz
      obtain ⟨δ, hδ_pos, hdisj_δ⟩ := hdisj.exists_cthickenings hK hF
      have hsub_disj := hdisj_δ.mono_left (Metric.self_subset_cthickening _)
      refine (hbound_δ δ hδ_pos).trans ?_
      have hle_inf : ENNReal.ofReal (-z) ≤
          ⨅ y ∈ Metric.cthickening δ F, mogulskiiPoissonRate r y := by
        refine le_iInf₂ fun y hy ↦ ?_
        by_contra hlt
        exact Set.disjoint_left.mp hsub_disj (le_of_lt (not_le.mp hlt)) hy
      have hc := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_inf
      rw [EReal.coe_ennreal_ofReal, max_eq_left hz0, EReal.coe_neg] at hc
      simpa using EReal.neg_le_neg_iff.mpr hc

end Papers.arxiv_2512_06325


