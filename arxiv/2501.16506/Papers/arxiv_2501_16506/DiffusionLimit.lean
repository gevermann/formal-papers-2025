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

public import Papers.arxiv_2501_16506.CycleMoments
public import Papers.arxiv_2501_16506.RegenerativeCoupling
public import PaperLib.Probability.CentralLimitTheorem.AnscombeRenyi
public import PaperLib.Probability.FunctionalLimit.PathSlutsky
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import PaperLib.Probability.SkorokhodSpace.Cylindrical

import PaperLib.Probability.FunctionalLimit.MaximalInequality
import PaperLib.Probability.FunctionalLimit.WalkTightness

/-!
# Rescaled Observables, Brownian Time-Scaling, and Renewal-Cycle Bounds

This module defines the diffusively rescaled path and marginal observables
`Z_{M,t} = M^{-1/2} X_{⌊Mt⌋}` of Theorem 1 (`\label{brownianthm}`) on `C(unitInterval, ℝ)`,
`SkorokhodD01`, `SkorokhodSpace ℝ`, and `ℝ`, proves time-rescaling invariance for `wienerMeasure`,
and establishes the uniform renewal-count law of large numbers, negligible intra-cycle excursion
overshoot, and cycle-walk path approximation bound on `DbdRegenOmega`.

## Main declarations

* `Papers.«arxiv-2501.16506».dbdRescaledBrokenLine`,
  `Papers.«arxiv-2501.16506».dbdRescaledCadlag01`,
  `Papers.«arxiv-2501.16506».dbdRescaledSkorokhod`,
  `Papers.«arxiv-2501.16506».dbdRescaledMarginal`: diffusively rescaled path and fixed-time
  marginal observables `Z_{M,t} = M^{-1/2} X_{⌊Mt⌋}`.
* `Papers.«arxiv-2501.16506».timeScale01`,
  `Papers.«arxiv-2501.16506».map_timeScale01_wienerMeasure`: Brownian time-rescaling invariance on
  `C(unitInterval, ℝ)`.
* `Papers.«arxiv-2501.16506».ae_tendstoUniformly_renewalCountNat_div`,
  `Papers.«arxiv-2501.16506».tendsto_measure_intraCycle_overshoot_ge`,
  `Papers.«arxiv-2501.16506».regenCycleDispWalk_tendsto`,
  `Papers.«arxiv-2501.16506».dist_dbdRescaledBrokenLine_timeScale01_le`: renewal-cycle FCLT and
  pathwise approximation bounds.

## Source correspondence

* `nonrevtemp.tex`, Section 2 (`\label{sec-model}`, Theorem 1,
  `\label{brownianthm}`, lines 209–226) and Section 6 (`\label{sec-proof}`, lines 982–1015).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_16506

/-! ### Rescaled Path and Marginal Observables -/

/-- Continuous polygonal interpolation on `[0, 1]` of the diffusively rescaled horizontal walk
`k ↦ (√M)⁻¹ * X_k`. -/
noncomputable def dbdRescaledBrokenLine (X : ℕ → ℤ) (M : ℕ) : C(unitInterval, ℝ) :=
  ContinuousMap.const unitInterval ((√(M : ℝ))⁻¹ * (X 0 : ℝ)) +
    brokenLine M (fun k ↦ (√(M : ℝ))⁻¹ * ((X (k + 1) : ℝ) - (X k : ℝ)))

/-- Right-continuous step path on `[0, 1]` (`SkorokhodD01`) of the diffusively rescaled horizontal
walk `t ↦ (√M)⁻¹ * X_{⌊Mt⌋}`. -/
noncomputable def dbdRescaledCadlag01 (X : ℕ → ℤ) (M : ℕ) : SkorokhodD01 :=
  flatRightInterpD01 (fun k ↦ (√(M : ℝ))⁻¹ * (X k : ℝ)) M

/-- Half-line càdlàg path on `[0, ∞)` (`SkorokhodSpace ℝ`) of the diffusively rescaled horizontal
walk `Z_{M,t} = (√M)⁻¹ * X_{⌊Mt⌋}` from Theorem 1 (`\label{brownianthm}`). -/
noncomputable def dbdRescaledSkorokhod (X : ℕ → ℤ) (M : ℕ) : SkorokhodSpace ℝ :=
  ⟨fun t : ℝ≥0 ↦ (√(M : ℝ))⁻¹ * (X ⌊(M : ℝ) * (t : ℝ)⌋₊ : ℝ),
    isCadlag_floor_mul (fun k ↦ (√(M : ℝ))⁻¹ * (X k : ℝ)) (Nat.cast_nonneg M)⟩

/-- Fixed-time marginal observable `Z_{M,t} = (√M)⁻¹ * X_{⌊Mt⌋}` at time `t : ℝ≥0`. -/
noncomputable def dbdRescaledMarginal (X : ℕ → ℤ) (M : ℕ) (t : ℝ≥0) : ℝ :=
  (√(M : ℝ))⁻¹ * (X ⌊(M : ℝ) * (t : ℝ)⌋₊ : ℝ)

@[simp]
theorem dbdRescaledBrokenLine_apply (X : ℕ → ℤ) (M : ℕ) (t : unitInterval) :
    dbdRescaledBrokenLine X M t =
      (√(M : ℝ))⁻¹ * (X 0 : ℝ) +
        brokenLine M (fun k ↦ (√(M : ℝ))⁻¹ * ((X (k + 1) : ℝ) - (X k : ℝ))) t := rfl

@[simp]
theorem dbdRescaledCadlag01_apply (X : ℕ → ℤ) (M : ℕ) (t : unitInterval) :
    dbdRescaledCadlag01 X M t = (√(M : ℝ))⁻¹ * (X ⌊(M : ℝ) * (t : ℝ)⌋₊ : ℝ) := rfl

@[simp]
theorem dbdRescaledSkorokhod_apply (X : ℕ → ℤ) (M : ℕ) (t : ℝ≥0) :
    dbdRescaledSkorokhod X M t = (√(M : ℝ))⁻¹ * (X ⌊(M : ℝ) * (t : ℝ)⌋₊ : ℝ) := rfl

@[simp]
theorem dbdRescaledMarginal_apply (X : ℕ → ℤ) (M : ℕ) (t : ℝ≥0) :
    dbdRescaledMarginal X M t = (√(M : ℝ))⁻¹ * (X ⌊(M : ℝ) * (t : ℝ)⌋₊ : ℝ) := rfl

@[simp]
theorem dbdRescaledSkorokhod_eval (X : ℕ → ℤ) (M : ℕ) (t : ℝ≥0) :
    dbdRescaledSkorokhod X M t = dbdRescaledMarginal X M t := rfl

theorem measurable_dbdRescaledBrokenLine (M : ℕ) :
    Measurable (fun z : ℕ → ℤ × Bool ↦ dbdRescaledBrokenLine (fun k ↦ (z k).1) M) := by
  have hconst : Continuous (fun r : ℝ ↦ ContinuousMap.const unitInterval r) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  have h0 : Measurable (fun z : ℕ → ℤ × Bool ↦
      ContinuousMap.const unitInterval ((√(M : ℝ))⁻¹ * ((z 0).1 : ℝ))) :=
    hconst.measurable.comp
      (measurable_const.mul ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        (measurable_fst.comp (measurable_pi_apply 0))))
  have h1 : Measurable (fun z : ℕ → ℤ × Bool ↦
      brokenLine M (fun k ↦ (√(M : ℝ))⁻¹ * (((z (k + 1)).1 : ℝ) - ((z k).1 : ℝ)))) :=
    measurable_brokenLine_of_lt fun k _ ↦
      measurable_const.mul
        (((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
          (measurable_fst.comp (measurable_pi_apply (k + 1)))).sub
        ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
          (measurable_fst.comp (measurable_pi_apply k))))
  exact h0.add h1

theorem measurable_dbdRescaledCadlag01 (M : ℕ) :
    Measurable (fun z : ℕ → ℤ × Bool ↦ dbdRescaledCadlag01 (fun k ↦ (z k).1) M) :=
  measurable_flatRightInterpD01 fun k _ ↦
    measurable_const.mul ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
      (measurable_fst.comp (measurable_pi_apply k)))

theorem measurable_dbdRescaledMarginal (M : ℕ) (t : ℝ≥0) :
    Measurable (fun z : ℕ → ℤ × Bool ↦ dbdRescaledMarginal (fun k ↦ (z k).1) M t) :=
  measurable_const.mul ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
    (measurable_fst.comp (measurable_pi_apply ⌊(M : ℝ) * (t : ℝ)⌋₊)))

theorem measurable_dbdRescaledSkorokhod (M : ℕ) :
    Measurable (fun z : ℕ → ℤ × Bool ↦ dbdRescaledSkorokhod (fun k ↦ (z k).1) M) := by
  rw [measurable_iff_comap_le,
    show SkorokhodSpace.instMeasurableSpace = SkorokhodSpace.cylindricalMeasurableSpace from
      SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  exact iSup_le fun t ↦ by
    rw [MeasurableSpace.comap_comp]
    exact (measurable_dbdRescaledMarginal M t).comap_le

theorem dist_dbdRescaledCadlag01_ofContinuous_le {X : ℕ → ℤ} {M : ℕ}
    (hstep : ∀ k < M, |X (k + 1) - X k| ≤ 1) :
    dist (dbdRescaledCadlag01 X M) (SkorokhodD01.ofContinuous (dbdRescaledBrokenLine X M)) ≤
      (√(M : ℝ))⁻¹ := by
  refine dist_le_sup_abs _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun t ↦ ?_
  rw [dbdRescaledCadlag01_apply, SkorokhodD01.ofContinuous_apply, dbdRescaledBrokenLine_apply,
    brokenLine_apply]
  set k : ℕ := ⌊(M : ℝ) * (t : ℝ)⌋₊
  have hsum : ∑ j ∈ Finset.range k, (√(M : ℝ))⁻¹ * ((X (j + 1) : ℝ) - (X j : ℝ)) =
      (√(M : ℝ))⁻¹ * ((X k : ℝ) - (X 0 : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ (X j : ℝ))]
  rw [hsum, smul_eq_mul]
  have hdiff : (√(M : ℝ))⁻¹ * (X k : ℝ) -
      ((√(M : ℝ))⁻¹ * (X 0 : ℝ) + ((√(M : ℝ))⁻¹ * ((X k : ℝ) - (X 0 : ℝ)) +
        ((M : ℝ) * (t : ℝ) - (k : ℝ)) * ((√(M : ℝ))⁻¹ * ((X (k + 1) : ℝ) - (X k : ℝ))))) =
      -((M : ℝ) * (t : ℝ) - (k : ℝ)) * ((√(M : ℝ))⁻¹ * ((X (k + 1) : ℝ) - (X k : ℝ))) := by ring
  rw [hdiff, abs_mul, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hθ0 : 0 ≤ (M : ℝ) * (t : ℝ) - (k : ℝ) :=
    sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (unitInterval.nonneg t)))
  have hθ1 : (M : ℝ) * (t : ℝ) - (k : ℝ) ≤ 1 :=
    (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
  rw [abs_of_nonneg hθ0]
  rcases eq_or_lt_of_le (Nat.floor_le_of_le
      (mul_le_of_le_one_right (Nat.cast_nonneg M) (unitInterval.le_one t)) : k ≤ M) with
    hkM | hkM
  · have hMt : (M : ℝ) * (t : ℝ) ≤ (⌊(M : ℝ) * (t : ℝ)⌋₊ : ℝ) := by
      rw [hkM]; exact mul_le_of_le_one_right (Nat.cast_nonneg M) (unitInterval.le_one t)
    have hzero : (M : ℝ) * (t : ℝ) - (k : ℝ) = 0 := le_antisymm (sub_nonpos.mpr hMt) hθ0
    rw [hzero, zero_mul]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · have hs : |(X (k + 1) : ℝ) - (X k : ℝ)| ≤ 1 := by exact_mod_cast hstep k hkM
    calc ((M : ℝ) * (t : ℝ) - (k : ℝ)) * ((√(M : ℝ))⁻¹ * |(X (k + 1) : ℝ) - (X k : ℝ)|)
        ≤ 1 * ((√(M : ℝ))⁻¹ * 1) := by gcongr
      _ = (√(M : ℝ))⁻¹ := by ring

/-! ### Time-Compression Invariance of `wienerMeasure` -/

/-- Time-compression operator `(timeScale01 c γ)(t) = γ(c * t)` on `C(unitInterval, ℝ)` for
`c : unitInterval`. -/
def timeScale01 (c : unitInterval) : C(unitInterval, ℝ) → C(unitInterval, ℝ) :=
  fun γ ↦ ⟨fun t : unitInterval ↦
    γ ⟨c.1 * t.1, ⟨mul_nonneg (unitInterval.nonneg c) (unitInterval.nonneg t),
      (mul_le_mul_of_nonneg_left (unitInterval.le_one t) (unitInterval.nonneg c)).trans
        (by simpa using unitInterval.le_one c)⟩⟩, by fun_prop⟩

@[simp]
theorem timeScale01_apply (c : unitInterval) (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    timeScale01 c γ t =
      γ ⟨c.1 * t.1, ⟨mul_nonneg (unitInterval.nonneg c) (unitInterval.nonneg t),
        (mul_le_mul_of_nonneg_left (unitInterval.le_one t) (unitInterval.nonneg c)).trans
          (by simpa using unitInterval.le_one c)⟩⟩ := rfl

theorem continuous_timeScale01 (c : unitInterval) : Continuous (timeScale01 c) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hc : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦
      (p.1, (⟨c.1 * p.2.1, ⟨mul_nonneg (unitInterval.nonneg c) (unitInterval.nonneg p.2),
        (mul_le_mul_of_nonneg_left (unitInterval.le_one p.2) (unitInterval.nonneg c)).trans
          (by simpa using unitInterval.le_one c)⟩⟩ : unitInterval))) := by fun_prop
  exact continuous_eval.comp hc

theorem map_timeScale01_wienerMeasure {c : unitInterval} (hc : 0 < c.1)
    {v₀ v : ℝ≥0} (hv : v₀ * unitInterval.toNNReal c = v) :
    (wienerMeasure v₀ : Measure C(unitInterval, ℝ)).map (timeScale01 c) =
      (wienerMeasure v : Measure C(unitInterval, ℝ)) := by
  let c₀ : ℝ≥0 := unitInterval.toNNReal c
  have hc₀_ne : c₀ ≠ 0 := Subtype.ext_iff.not.mpr hc.ne'
  let Bstd : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ γ t
  have hBstd_cont : ∀ γ : C(ℝ≥0, ℝ), Continuous (fun t ↦ Bstd t γ) := fun γ ↦ γ.continuous
  have hW1 : canonicalWienerMeasure.map (unitIntervalRestrict Bstd hBstd_cont) =
      (wienerMeasure 1 : Measure C(unitInterval, ℝ)) :=
    (isPreBrownianReal_eval_canonicalWienerMeasure.isWienerMeasure_map_unitIntervalRestrict
      hBstd_cont).eq_of_isWienerMeasure (isWienerMeasure_wienerMeasure 1)
  let Φ₀ : C(ℝ≥0, ℝ) → C(unitInterval, ℝ) :=
    fun γ ↦ (√(v₀ : ℝ)) • unitIntervalRestrict Bstd hBstd_cont γ
  have hΦ₀_meas : Measurable Φ₀ :=
    (continuous_const_smul (√(v₀ : ℝ))).measurable.comp
      (measurable_unitIntervalRestrict hBstd_cont fun t ↦ ContinuousMap.measurable_eval t)
  have hWv₀ : canonicalWienerMeasure.map Φ₀ = (wienerMeasure v₀ : Measure C(unitInterval, ℝ)) := by
    rw [show Φ₀ = (fun η : C(unitInterval, ℝ) ↦ (√(v₀ : ℝ)) • η) ∘
          unitIntervalRestrict Bstd hBstd_cont from rfl,
      ← Measure.map_map (continuous_const_smul _).measurable
        (measurable_unitIntervalRestrict hBstd_cont fun t ↦ ContinuousMap.measurable_eval t),
      hW1, coe_map_smul_wienerMeasure 1 (√(v₀ : ℝ))]
    congr 1
    ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg v₀)]
  let Bc : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ (√(c₀ : ℝ))⁻¹ * γ (c₀ * t)
  have hBc_cont : ∀ γ : C(ℝ≥0, ℝ), Continuous (fun t ↦ Bc t γ) := fun γ ↦ by fun_prop
  have hBc : IsPreBrownianReal Bc canonicalWienerMeasure :=
    isPreBrownianReal_eval_canonicalWienerMeasure.smul hc₀_ne
  have hWc1 : canonicalWienerMeasure.map (unitIntervalRestrict Bc hBc_cont) =
      (wienerMeasure 1 : Measure C(unitInterval, ℝ)) :=
    (hBc.isWienerMeasure_map_unitIntervalRestrict hBc_cont).eq_of_isWienerMeasure
      (isWienerMeasure_wienerMeasure 1)
  let Φ₁ : C(ℝ≥0, ℝ) → C(unitInterval, ℝ) :=
    fun γ ↦ (√(v : ℝ)) • unitIntervalRestrict Bc hBc_cont γ
  have hWv : canonicalWienerMeasure.map Φ₁ = (wienerMeasure v : Measure C(unitInterval, ℝ)) := by
    rw [show Φ₁ = (fun η : C(unitInterval, ℝ) ↦ (√(v : ℝ)) • η) ∘
          unitIntervalRestrict Bc hBc_cont from rfl,
      ← Measure.map_map (continuous_const_smul _).measurable
        (measurable_unitIntervalRestrict hBc_cont fun t ↦
          measurable_const.mul (ContinuousMap.measurable_eval (c₀ * t))),
      hWc1, coe_map_smul_wienerMeasure 1 (√(v : ℝ))]
    congr 1
    ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hcomp : timeScale01 c ∘ Φ₀ = Φ₁ := by
    ext γ t
    simp only [Function.comp_apply, timeScale01_apply, Φ₀, Φ₁, ContinuousMap.smul_apply,
      unitIntervalRestrict_apply, Bstd, Bc, smul_eq_mul]
    have hv_sqrt : √(v : ℝ) = √(v₀ : ℝ) * √(c₀ : ℝ) := by
      have hvc : (v : ℝ) = (v₀ : ℝ) * (c₀ : ℝ) := congrArg NNReal.toReal hv.symm
      rw [hvc, Real.sqrt_mul (NNReal.coe_nonneg v₀)]
    have hc_ne : √(c₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    rw [hv_sqrt]
    calc √(v₀ : ℝ) * γ (c₀ * unitInterval.toNNReal t)
        = (√(v₀ : ℝ) * √(c₀ : ℝ)) * ((√(c₀ : ℝ))⁻¹ * γ (c₀ * unitInterval.toNNReal t)) := by
          rw [mul_assoc, mul_inv_cancel_left₀ hc_ne]
      _ = (√(v₀ : ℝ) * √(c₀ : ℝ)) *
            ((√(c₀ : ℝ))⁻¹ * γ ⟨c.1 * t.1, mul_nonneg (unitInterval.nonneg c)
              (unitInterval.nonneg t)⟩) := rfl
  rw [← hWv₀, Measure.map_map (continuous_timeScale01 c).measurable hΦ₀_meas, hcomp, hWv]

/-! ### Cycle Independence, Identical Distribution, and Renewal-Count Uniform LLN -/

private noncomputable def blockLen (b : DbdCycleBlock) : ℝ :=
  (b.1 + b.2.1 + 2 : ℕ)

private lemma measurable_blockLen : Measurable blockLen := by
  have hm1 : Measurable (fun b : DbdCycleBlock ↦ b.1 + b.2.1) :=
    measurable_fst.add (measurable_fst.comp measurable_snd)
  exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (hm1.add measurable_const)

private noncomputable def blockDisp (b : DbdCycleBlock) : ℝ :=
  (∑ i ∈ Finset.range b.1, (b.2.2.1 i : ℝ)) - (∑ i ∈ Finset.range b.2.1, (b.2.2.2 i : ℝ))

private lemma measurable_blockDisp : Measurable blockDisp := by
  have hm1 : Measurable (fun b : DbdCycleBlock ↦ ∑ i ∈ Finset.range b.1, (b.2.2.1 i : ℝ)) := by
    intro s hs
    have heq : (fun b : DbdCycleBlock ↦ ∑ i ∈ Finset.range b.1, (b.2.2.1 i : ℝ)) ⁻¹' s =
        ⋃ g : ℕ, ({g} : Set ℕ) ×ˢ
          ((fun q : ℕ × (ℕ → ℤ) × (ℕ → ℤ) ↦ ∑ i ∈ Finset.range g, (q.2.1 i : ℝ)) ⁻¹' s) := by
      ext ⟨g, q⟩; simp
    rw [heq]
    refine MeasurableSet.iUnion fun g ↦ (measurableSet_singleton g).prod ?_
    exact (Finset.measurable_sum (Finset.range g) fun i _ ↦
      (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))) hs
  have hm2 : Measurable (fun b : DbdCycleBlock ↦ ∑ i ∈ Finset.range b.2.1, (b.2.2.2 i : ℝ)) := by
    intro s hs
    have heq : (fun b : DbdCycleBlock ↦ ∑ i ∈ Finset.range b.2.1, (b.2.2.2 i : ℝ)) ⁻¹' s =
        ⋃ p : ℕ × ℕ, ({p.1} : Set ℕ) ×ˢ (({p.2} : Set ℕ) ×ˢ
          ((fun q : (ℕ → ℤ) × (ℕ → ℤ) ↦ ∑ i ∈ Finset.range p.2, (q.2 i : ℝ)) ⁻¹' s)) := by
      ext ⟨g, h, q⟩; simp
    rw [heq]
    refine MeasurableSet.iUnion fun p ↦ (measurableSet_singleton p.1).prod
      ((measurableSet_singleton p.2).prod ?_)
    exact (Finset.measurable_sum (Finset.range p.2) fun i _ ↦
      (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        ((measurable_pi_apply i).comp measurable_snd)) hs
  exact hm1.sub hm2

theorem iIndepFun_cast_dbdCycleLen (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) :
    iIndepFun (fun k ω ↦ (dbdCycleLen k ω : ℝ)) (dbdRegenMeasure ν₀ A B C) := by
  have heq : (fun k ω ↦ (dbdCycleLen k ω : ℝ)) = fun k ↦ blockLen ∘ dbdRegenCycle k := by
    ext k ω; simp [blockLen, dbdCycleLen_apply, dbdRegenCycle_def]
  rw [heq]
  exact (iIndepFun_dbdRegenCycle ν₀ A B C).comp (fun _ ↦ blockLen) fun _ ↦ measurable_blockLen

theorem identDistrib_cast_dbdCycleLen (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    (A B C : ℝ≥0) (k : ℕ) :
    IdentDistrib (fun ω ↦ (dbdCycleLen k ω : ℝ)) (fun ω ↦ (dbdCycleLen 0 ω : ℝ))
      (dbdRegenMeasure ν₀ A B C) (dbdRegenMeasure ν₀ A B C) := by
  have h1 : (fun ω ↦ (dbdCycleLen k ω : ℝ)) = blockLen ∘ dbdRegenCycle k := by
    ext ω; simp [blockLen, dbdCycleLen_apply, dbdRegenCycle_def]
  have h0 : (fun ω ↦ (dbdCycleLen 0 ω : ℝ)) = blockLen ∘ dbdRegenCycle 0 := by
    ext ω; simp [blockLen, dbdCycleLen_apply, dbdRegenCycle_def]
  rw [h1, h0]
  exact (identDistrib_dbdRegenCycle ν₀ A B C k).comp measurable_blockLen

theorem iIndepFun_dbdCycleDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) :
    iIndepFun (fun k ω ↦ dbdCycleDisp k ω) (dbdRegenMeasure ν₀ A B C) := by
  have heq : (fun k ω ↦ dbdCycleDisp k ω) = fun k ↦ blockDisp ∘ dbdRegenCycle k := by
    ext k ω
    simp [blockDisp, dbdCycleDisp_apply, dbdPlusHalfDisp_apply, dbdMinusHalfDisp_apply,
      dbdRegenCycle_def]
  rw [heq]
  exact (iIndepFun_dbdRegenCycle ν₀ A B C).comp (fun _ ↦ blockDisp) fun _ ↦ measurable_blockDisp

theorem identDistrib_dbdCycleDisp (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    (A B C : ℝ≥0) (k : ℕ) :
    IdentDistrib (fun ω ↦ dbdCycleDisp k ω) (fun ω ↦ dbdCycleDisp 0 ω)
      (dbdRegenMeasure ν₀ A B C) (dbdRegenMeasure ν₀ A B C) := by
  have h1 : (fun ω ↦ dbdCycleDisp k ω) = blockDisp ∘ dbdRegenCycle k := by
    ext ω
    simp [blockDisp, dbdCycleDisp_apply, dbdPlusHalfDisp_apply, dbdMinusHalfDisp_apply,
      dbdRegenCycle_def]
  have h0 : (fun ω ↦ dbdCycleDisp 0 ω) = blockDisp ∘ dbdRegenCycle 0 := by
    ext ω
    simp [blockDisp, dbdCycleDisp_apply, dbdPlusHalfDisp_apply, dbdMinusHalfDisp_apply,
      dbdRegenCycle_def]
  rw [h1, h0]
  exact (identDistrib_dbdRegenCycle ν₀ A B C k).comp measurable_blockDisp

/-- Cycle duration `dbdCycleLen k ω` viewed in `ℝ≥0` for renewal-process indexing. -/
noncomputable def dbdCycleLenNN (k : ℕ) (ω : DbdRegenOmega) : ℝ≥0 :=
  (dbdCycleLen k ω : ℝ≥0)

theorem measurable_dbdCycleLenNN (k : ℕ) : Measurable (dbdCycleLenNN k) :=
  (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0))).comp (measurable_dbdCycleLen k)

theorem arrival_dbdCycleLenNN_eq (n : ℕ) (ω : DbdRegenOmega) :
    arrival dbdCycleLenNN n ω =
      (dbdRegenCycleStop (fun k ω' ↦ dbdRegenG ω' k) (fun k ω' ↦ dbdRegenH ω' k) n ω : ℝ≥0) := by
  induction n with
  | zero => simp [arrival_zero]
  | succ n ih =>
    rw [arrival_succ, ih, dbdRegenCycleStop_succ, dbdCycleLenNN, dbdCycleLen_apply]
    push_cast
    ring

theorem two_mul_le_dbdRegenCycleStop (n : ℕ) (ω : DbdRegenOmega) :
    2 * n ≤ dbdRegenCycleStop (fun k ω' ↦ dbdRegenG ω' k) (fun k ω' ↦ dbdRegenH ω' k) n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dbdRegenCycleStop_succ]
    omega

theorem tendsto_arrival_dbdCycleLenNN (ω : DbdRegenOmega) :
    Tendsto (fun n ↦ arrival dbdCycleLenNN n ω) atTop atTop := by
  refine NNReal.tendsto_coe_atTop.mp (tendsto_atTop_mono (fun n ↦ ?_)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two))
  rw [arrival_dbdCycleLenNN_eq]
  exact_mod_cast two_mul_le_dbdRegenCycleStop n ω

theorem renewalCountNat_dbdCycleLenNN_lt {M : ℕ} (hM : 1 ≤ M) (t : unitInterval)
    (ω : DbdRegenOmega) :
    renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal t) ω < M := by
  set n : ℕ := renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal t) ω
  have harr : (dbdRegenCycleStop (fun k ω' ↦ dbdRegenG ω' k)
      (fun k ω' ↦ dbdRegenH ω' k) n ω : ℝ) ≤ (M : ℝ) * t.1 := by
    have h1 := arrival_renewalCountNat_le
      (tendsto_arrival_dbdCycleLenNN ω) ((M : ℝ≥0) * unitInterval.toNNReal t)
    rw [arrival_dbdCycleLenNN_eq] at h1
    exact_mod_cast h1
  have h2n : 2 * n ≤ M := by
    have hle : (2 * n : ℝ) ≤ (M : ℝ) := by
      calc (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (dbdRegenCycleStop (fun k ω' ↦ dbdRegenG ω' k)
              (fun k ω' ↦ dbdRegenH ω' k) n ω : ℝ) := by
            exact_mod_cast two_mul_le_dbdRegenCycleStop n ω
        _ ≤ (M : ℝ) * t.1 := harr
        _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left (unitInterval.le_one t) (Nat.cast_nonneg M)
        _ = (M : ℝ) := mul_one _
    exact_mod_cast hle
  omega

theorem ae_tendstoUniformly_renewalCountNat_div (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : 0 < C) :
    ∀ᵐ ω ∂dbdRegenMeasure ν₀ A B C,
      TendstoUniformly
        (fun (M : ℕ) (t : unitInterval) ↦
          (renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal t) ω : ℝ) / (M : ℝ))
        (fun t : unitInterval ↦ ((C : ℝ) / 2) * t.1) atTop := by
  let P := dbdRegenMeasure ν₀ A B C
  have hindep_nn : iIndepFun dbdCycleLenNN P := by
    have heq : dbdCycleLenNN = fun k ↦ Real.toNNReal ∘ fun ω ↦ (dbdCycleLen k ω : ℝ) := by
      ext k ω; simp [dbdCycleLenNN]
    rw [heq]
    exact (iIndepFun_cast_dbdCycleLen ν₀ A B C).comp (fun _ ↦ Real.toNNReal)
      fun _ ↦ measurable_real_toNNReal
  have hindep : Pairwise fun i j ↦ IndepFun (dbdCycleLenNN i) (dbdCycleLenNN j) P :=
    fun _ _ hij ↦ hindep_nn.indepFun hij
  have hident : ∀ k, IdentDistrib (dbdCycleLenNN k) (dbdCycleLenNN 0) P P := fun k ↦ by
    have h1 : dbdCycleLenNN k = Real.toNNReal ∘ fun ω ↦ (dbdCycleLen k ω : ℝ) := by
      ext ω; simp [dbdCycleLenNN]
    have h0 : dbdCycleLenNN 0 = Real.toNNReal ∘ fun ω ↦ (dbdCycleLen 0 ω : ℝ) := by
      ext ω; simp [dbdCycleLenNN]
    rw [h1, h0]
    exact (identDistrib_cast_dbdCycleLen ν₀ A B C k).comp measurable_real_toNNReal
  have hint : Integrable (fun ω ↦ (dbdCycleLenNN 0 ω : ℝ)) P :=
    (memLp_cast_dbdCycleLen ν₀ A B C 0).integrable one_le_two
  have hint_eq : ∫ ω, (dbdCycleLenNN 0 ω : ℝ) ∂P = 2 / (C : ℝ) :=
    integral_dbdCycleLen ν₀ hABC hC 0
  have hm_pos : 0 < ∫ ω, (dbdCycleLenNN 0 ω : ℝ) ∂P := by
    rw [hint_eq]; exact div_pos zero_lt_two (by exact_mod_cast hC)
  have hinv_eq : (∫ ω, (dbdCycleLenNN 0 ω : ℝ) ∂P)⁻¹ = (C : ℝ) / 2 := by
    rw [hint_eq, inv_div]
  filter_upwards [ae_tendsto_renewalCountNat_div_of_integrable hindep hident hint hm_pos] with ω hω
  rw [hinv_eq] at hω
  refine Filter.tendstoUniformly_unitInterval_of_monotone
    (F := fun (M : ℕ) (t : unitInterval) ↦
      (renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal t) ω : ℝ) / (M : ℝ))
    (Eventually.of_forall fun M s t hst ↦ ?_) (by fun_prop) fun t ↦ ?_
  · dsimp only
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (monotone_renewalCountNat dbdCycleLenNN ω
        (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr hst) zero_le)))
      (Nat.cast_nonneg M)
  · rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht0 | ht_pos
    · have ht' : t = 0 := Subtype.ext ht0.symm
      subst ht'
      have hzero_count : renewalCountNat dbdCycleLenNN 0 ω = 0 := by
        refine (renewalCountNat_eq_iff (tendsto_arrival_dbdCycleLenNN ω)).mpr ?_
        simp only [arrival_zero, le_refl, true_and]
        rw [arrival_succ, arrival_zero, zero_add, dbdCycleLenNN, dbdCycleLen_apply]
        exact_mod_cast (by omega : 0 < dbdRegenG ω 0 + dbdRegenH ω 0 + 2)
      simp [hzero_count]
    · have ht_nn : (0 : ℝ≥0) < unitInterval.toNNReal t := Subtype.mk_lt_mk.mpr ht_pos
      have hscale : Tendsto (fun M : ℕ ↦ (M : ℝ≥0) * unitInterval.toNNReal t) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ≥0)).atTop_mul_const ht_nn
      have h1 : Tendsto (fun M : ℕ ↦
          ((renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal t) ω : ℝ) /
            (((M : ℝ≥0) * unitInterval.toNNReal t : ℝ≥0) : ℝ)) * t.1)
          atTop (𝓝 (((C : ℝ) / 2) * t.1)) := (hω.comp hscale).mul_const t.1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
      have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
      have ht_ne : t.1 ≠ 0 := ht_pos.ne'
      simp only [unitInterval.coe_toNNReal, NNReal.coe_mul, NNReal.coe_natCast]
      field_simp

theorem tendsto_measure_intraCycle_overshoot_ge (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    (A B C : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M : ℕ ↦ (dbdRegenMeasure ν₀ A B C)
      {ω | ε ≤ (√(M : ℝ))⁻¹ * (((Finset.range M).sup fun k ↦ dbdCycleLen k ω : ℕ) : ℝ)})
      atTop (𝓝 0) := by
  let P := dbdRegenMeasure ν₀ A B C
  let L : ℕ → DbdRegenOmega → ℝ := fun k ω ↦ (dbdCycleLen k ω : ℝ)
  have hident : ∀ k, IdentDistrib (L k) (L 0) P P := fun k ↦
    identDistrib_cast_dbdCycleLen ν₀ A B C k
  have hL2 : MemLp (L 0) 2 P := memLp_cast_dbdCycleLen ν₀ A B C 0
  refine (tendsto_measure_exists_lt_norm_ge_mul_sqrt hident hL2 hε).congr fun M ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (dbdCycleLen _ ω : ℝ)), L]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [hε.not_ge]
  · have hsqrt_pos : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
    have hne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr hM.ne'
    rw [inv_mul_eq_div, le_div_iff₀ hsqrt_pos]
    refine ⟨fun ⟨k, hk, hle⟩ ↦ hle.trans
        (Nat.cast_le.mpr (Finset.le_sup (f := fun j ↦ dbdCycleLen j ω) (Finset.mem_range.mpr hk))),
      fun hle ↦ ?_⟩
    obtain ⟨k, hk, hsup⟩ := (Finset.range M).exists_mem_eq_sup hne (fun j ↦ dbdCycleLen j ω)
    exact ⟨k, Finset.mem_range.mp hk, by simpa [hsup] using hle⟩

/-! ### Unit-Step Almost-Sure Property and Canonical Regenerative Trajectory -/

theorem ae_markovChainLaw_unit_step (ν : Measure (ℤ × Bool))
    (A B C : ℝ≥0) (hABC : A + B + C = 1) :
    ∀ᵐ z : ℕ → ℤ × Bool ∂markovChainLaw ν (dbdKernel A B C hABC),
      ∀ t : ℕ, |(z (t + 1)).1 - (z t).1| ≤ 1 := by
  rw [ae_all_iff]
  intro t
  let P := markovChainLaw ν (dbdKernel A B C hABC)
  let S : Set ((ℤ × Bool) × (ℤ × Bool)) := {p | 1 < |p.2.1 - p.1.1|}
  have hS : MeasurableSet S := Measurable.of_discrete (measurableSet_singleton True)
  have hpair_meas : Measurable (fun z : ℕ → ℤ × Bool ↦ (z t, z (t + 1))) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  have hzero : P.map (fun z ↦ (z t, z (t + 1))) S = 0 := by
    rw [markovChainLaw_map_pair_succ (ν := ν) (κ := dbdKernel A B C hABC) t,
      Measure.compProd_apply hS]
    refine (lintegral_congr_ae (Eventually.of_forall fun s ↦ ?_)).trans (lintegral_zero)
    have hsec : Prod.mk s ⁻¹' S =
        ⋃ u : ℤ × Bool, if 1 < |u.1 - s.1| then ({u} : Set (ℤ × Bool)) else ∅ := by
      ext u; simp [S]
    rw [hsec, measure_iUnion_null]
    intro u
    split_ifs with hu
    · rw [dbdKernel_apply_singleton]
      rw [lt_abs] at hu
      have hn1 : u.1 ≠ s.1 + 1 := by omega
      have hn2 : u.1 ≠ s.1 - 1 := by omega
      have hn3 : u.1 ≠ s.1 := by omega
      simp [hn1, hn2, hn3]
    · simp
  have hpre : {a : ℕ → ℤ × Bool | ¬|(a (t + 1)).1 - (a t).1| ≤ 1} =
      (fun z ↦ (z t, z (t + 1))) ⁻¹' S := by
    ext a; simp [S]
  rw [ae_iff, hpre, ← Measure.map_apply hpair_meas hS]
  exact hzero

/-- Canonical horizontal trajectory `X_t(ω)` on `DbdRegenOmega`. -/
noncomputable def dbdCanonicalX (ω : DbdRegenOmega) (t : ℕ) : ℤ :=
  (dbdRegenPath dbdRegenX₀ (fun n ω' ↦ dbdRegenG ω' n) (fun n ω' ↦ dbdRegenH ω' n)
    (fun n i ω' ↦ dbdRegenE ω' n i) (fun n i ω' ↦ dbdRegenF ω' n i) t ω).1

theorem ae_dbdCanonicalX_unit_step (ν₀ : Measure ℤ)
    (A B C : ℝ≥0) (hABC : A + B + C = 1) (hC : 0 < C) :
    ∀ᵐ ω ∂dbdRegenMeasure ν₀ A B C, ∀ t : ℕ, |dbdCanonicalX ω (t + 1) - dbdCanonicalX ω t| ≤ 1 := by
  have hlaw := hasLaw_dbdRegenPath ν₀ A B C hABC hC
  have hae := ae_markovChainLaw_unit_step (ν₀.prod (Measure.dirac true)) A B C hABC
  rw [ae_all_iff] at hae ⊢
  intro t
  have haet := hae t
  have hs : MeasurableSet {z : ℕ → ℤ × Bool | |(z (t + 1)).1 - (z t).1| ≤ 1} :=
    measurableSet_Iic.preimage ((Measurable.of_discrete (f := fun x : ℤ ↦ |x|)).comp
      ((measurable_fst.comp (measurable_pi_apply (t + 1))).sub
        (measurable_fst.comp (measurable_pi_apply t))))
  rw [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable hs] at haet
  exact haet

theorem dbdCanonicalX_cycleStop (n : ℕ) (ω : DbdRegenOmega) :
    dbdCanonicalX ω
      (dbdRegenCycleStop (fun k ω' ↦ dbdRegenG ω' k) (fun k ω' ↦ dbdRegenH ω' k) n ω) =
      dbdRegenX₀ ω + ∑ k ∈ Finset.range n, dbdCycleDisp k ω := by
  induction n with
  | zero => simp [dbdCanonicalX, dbdRegenPath_zero]
  | succ n ih =>
    have hdiff := dbdCycleDisp_eq_path_diff n ω
    have hdiff' : (dbdCanonicalX ω
        (dbdRegenCycleStop (fun k ω' ↦ dbdRegenG ω' k) (fun k ω' ↦ dbdRegenH ω' k) (n + 1) ω) : ℝ) -
        (dbdCanonicalX ω
          (dbdRegenCycleStop (fun k ω' ↦ dbdRegenG ω' k) (fun k ω' ↦ dbdRegenH ω' k) n ω) : ℝ) =
        dbdCycleDisp n ω := hdiff.symm
    rw [Finset.sum_range_succ]
    linarith

theorem abs_dbdCanonicalX_sub_le {ω : DbdRegenOmega}
    (hunit : ∀ t : ℕ, |dbdCanonicalX ω (t + 1) - dbdCanonicalX ω t| ≤ 1) (a b : ℕ) :
    |dbdCanonicalX ω a - dbdCanonicalX ω b| ≤ ((a - b) + (b - a) : ℕ) := by
  have hstep : ∀ d k : ℕ, |dbdCanonicalX ω (k + d) - dbdCanonicalX ω k| ≤ (d : ℤ) := by
    intro d
    induction d with
    | zero => intro k; simp
    | succ d ih =>
      intro k
      have h1 := hunit (k + d)
      have h2 := ih k
      rw [← add_assoc]
      calc |dbdCanonicalX ω (k + d + 1) - dbdCanonicalX ω k|
          = |(dbdCanonicalX ω (k + d + 1) - dbdCanonicalX ω (k + d)) +
              (dbdCanonicalX ω (k + d) - dbdCanonicalX ω k)| := by ring_nf
        _ ≤ |dbdCanonicalX ω (k + d + 1) - dbdCanonicalX ω (k + d)| +
              |dbdCanonicalX ω (k + d) - dbdCanonicalX ω k| := abs_add_le _ _
        _ ≤ 1 + (d : ℤ) := add_le_add h1 h2
        _ = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
  rcases le_total b a with hba | hab
  · have h := hstep (a - b) b
    rw [Nat.add_sub_of_le hba] at h
    have hz : b - a = 0 := Nat.sub_eq_zero_of_le hba
    rw [hz, add_zero]
    exact h
  · have h := hstep (b - a) a
    rw [Nat.add_sub_of_le hab, abs_sub_comm] at h
    have hz : a - b = 0 := Nat.sub_eq_zero_of_le hab
    rw [hz, zero_add]
    exact h

theorem dist_dbdRescaledBrokenLine_timeScale01_le {M : ℕ} (hM : 1 ≤ M)
    (c : unitInterval) {ω : DbdRegenOmega}
    (hunit : ∀ t : ℕ, |dbdCanonicalX ω (t + 1) - dbdCanonicalX ω t| ≤ 1) :
    dist (dbdRescaledBrokenLine (dbdCanonicalX ω) M)
        (timeScale01 c (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω)) ≤
      (√(M : ℝ))⁻¹ +
        (√(M : ℝ))⁻¹ * (((Finset.range M).sup fun k ↦ dbdCycleLen k ω : ℕ) : ℝ) +
        (√(M : ℝ))⁻¹ * |(dbdRegenX₀ ω : ℝ)| +
        (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω).modulusOfContinuity
          (sSup (Set.range fun s : unitInterval ↦
            |(renewalCountNat dbdCycleLenNN
              ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) - c.1 * s.1|)) := by
  have hsqrt_nonneg : 0 ≤ (√(M : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsup_nonneg : 0 ≤ (((Finset.range M).sup fun k ↦ dbdCycleLen k ω : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hnonneg : 0 ≤ (√(M : ℝ))⁻¹ +
      (√(M : ℝ))⁻¹ * (((Finset.range M).sup fun k ↦ dbdCycleLen k ω : ℕ) : ℝ) +
      (√(M : ℝ))⁻¹ * |(dbdRegenX₀ ω : ℝ)| +
      (donskerWalk M (fun k ω' ↦ dbdCycleDisp k ω') ω).modulusOfContinuity
        (sSup (Set.range fun s : unitInterval ↦
          |(renewalCountNat dbdCycleLenNN
            ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) - c.1 * s.1|)) :=
    add_nonneg
      (add_nonneg (add_nonneg hsqrt_nonneg (mul_nonneg hsqrt_nonneg hsup_nonneg))
        (mul_nonneg hsqrt_nonneg (abs_nonneg _)))
      (ContinuousMap.modulusOfContinuity_nonneg _ _)
  rw [ContinuousMap.dist_le hnonneg]
  intro t
  rw [Real.dist_eq, dbdRescaledBrokenLine_apply, brokenLine_apply, timeScale01_apply]
  set k : ℕ := ⌊(M : ℝ) * (t : ℝ)⌋₊
  have hsum_k : ∑ j ∈ Finset.range k,
      (√(M : ℝ))⁻¹ * ((dbdCanonicalX ω (j + 1) : ℝ) - (dbdCanonicalX ω j : ℝ)) =
      (√(M : ℝ))⁻¹ * ((dbdCanonicalX ω k : ℝ) - (dbdCanonicalX ω 0 : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ (dbdCanonicalX ω j : ℝ))]
  rw [hsum_k, smul_eq_mul]
  have hterm1 : |(dbdRegenX₀ ω : ℝ) + ((dbdCanonicalX ω k : ℝ) - (dbdRegenX₀ ω : ℝ) +
      ((M : ℝ) * (t : ℝ) - (k : ℝ)) *
        ((dbdCanonicalX ω (k + 1) : ℝ) - (dbdCanonicalX ω k : ℝ))) -
      (dbdCanonicalX ω k : ℝ)| ≤ 1 := by
    have heq : (dbdRegenX₀ ω : ℝ) + ((dbdCanonicalX ω k : ℝ) - (dbdRegenX₀ ω : ℝ) +
        ((M : ℝ) * (t : ℝ) - (k : ℝ)) *
          ((dbdCanonicalX ω (k + 1) : ℝ) - (dbdCanonicalX ω k : ℝ))) -
        (dbdCanonicalX ω k : ℝ) =
        ((M : ℝ) * (t : ℝ) - (k : ℝ)) *
          ((dbdCanonicalX ω (k + 1) : ℝ) - (dbdCanonicalX ω k : ℝ)) := by ring
    rw [heq, abs_mul]
    have hθ0 : 0 ≤ (M : ℝ) * (t : ℝ) - (k : ℝ) :=
      sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (unitInterval.nonneg t)))
    have hθ1 : (M : ℝ) * (t : ℝ) - (k : ℝ) ≤ 1 :=
      (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
    have hstep1 : |(dbdCanonicalX ω (k + 1) : ℝ) - (dbdCanonicalX ω k : ℝ)| ≤ 1 := by
      exact_mod_cast hunit k
    rw [abs_of_nonneg hθ0]
    calc ((M : ℝ) * (t : ℝ) - (k : ℝ)) *
          |(dbdCanonicalX ω (k + 1) : ℝ) - (dbdCanonicalX ω k : ℝ)|
        ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  set n : ℕ := renewalCountNat dbdCycleLenNN ((M : ℝ≥0) * unitInterval.toNNReal t) ω
  have hn_lt : n < M := renewalCountNat_dbdCycleLenNN_lt hM t ω
  set Tn : ℕ := dbdRegenCycleStop (fun j ω' ↦ dbdRegenG ω' j) (fun j ω' ↦ dbdRegenH ω' j) n ω
  have hTn_le : Tn ≤ k := by
    have h1 := arrival_renewalCountNat_le
      (tendsto_arrival_dbdCycleLenNN ω) ((M : ℝ≥0) * unitInterval.toNNReal t)
    rw [arrival_dbdCycleLenNN_eq] at h1
    exact Nat.le_floor (by exact_mod_cast h1)
  have hk_lt_Tn1 : k < Tn + dbdCycleLen n ω := by
    have h1 := lt_arrival_renewalCountNat_succ
      (tendsto_arrival_dbdCycleLenNN ω) ((M : ℝ≥0) * unitInterval.toNNReal t)
    rw [arrival_dbdCycleLenNN_eq] at h1
    have h1R : (M : ℝ) * t.1 < (Tn + dbdCycleLen n ω : ℕ) := by
      have hcast : (Tn + dbdCycleLen n ω : ℝ≥0) =
          (dbdRegenCycleStop (fun j ω' ↦ dbdRegenG ω' j)
            (fun j ω' ↦ dbdRegenH ω' j) (n + 1) ω : ℝ≥0) := by
        rw [dbdRegenCycleStop_succ, dbdCycleLen_apply]; push_cast; ring
      have h1' : ((M : ℝ≥0) * unitInterval.toNNReal t : ℝ≥0) < (Tn + dbdCycleLen n ω : ℝ≥0) := by
        rwa [hcast]
      exact_mod_cast h1'
    exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (unitInterval.nonneg t))).mpr h1R
  have hterm2 : |(dbdCanonicalX ω k : ℝ) - (dbdCanonicalX ω Tn : ℝ)| ≤
      (((Finset.range M).sup fun j ↦ dbdCycleLen j ω : ℕ) : ℝ) := by
    have h1 : |dbdCanonicalX ω k - dbdCanonicalX ω Tn| ≤ (dbdCycleLen n ω : ℤ) := by
      have h := abs_dbdCanonicalX_sub_le hunit k Tn
      have hz : Tn - k = 0 := Nat.sub_eq_zero_of_le hTn_le
      rw [hz, add_zero] at h
      exact h.trans (by exact_mod_cast (by omega : k - Tn ≤ dbdCycleLen n ω))
    have h2 : dbdCycleLen n ω ≤ (Finset.range M).sup fun j ↦ dbdCycleLen j ω :=
      Finset.le_sup (f := fun j ↦ dbdCycleLen j ω) (Finset.mem_range.mpr hn_lt)
    exact (by exact_mod_cast h1 : |(dbdCanonicalX ω k : ℝ) - (dbdCanonicalX ω Tn : ℝ)| ≤
      (dbdCycleLen n ω : ℝ)).trans (Nat.cast_le.mpr h2)
  have hnode_mem : (n : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg M),
      (div_le_one (Nat.cast_pos.mpr hM)).mpr (Nat.cast_le.mpr hn_lt.le)⟩
  have hnode_val : donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω
      ⟨(n : ℝ) / (M : ℝ), hnode_mem⟩ =
      (√(M : ℝ))⁻¹ * ∑ j ∈ Finset.range n, dbdCycleDisp j ω := by
    rw [donskerWalk_def, ContinuousMap.smul_apply, brokenLine_node hM _ hnode_mem, smul_eq_mul]
  have hterm3 : (√(M : ℝ))⁻¹ * (dbdCanonicalX ω Tn : ℝ) -
      donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω ⟨(n : ℝ) / (M : ℝ), hnode_mem⟩ =
      (√(M : ℝ))⁻¹ * (dbdRegenX₀ ω : ℝ) := by
    rw [hnode_val, dbdCanonicalX_cycleStop]
    ring
  let ct : unitInterval := ⟨c.1 * t.1, ⟨mul_nonneg (unitInterval.nonneg c) (unitInterval.nonneg t),
    (mul_le_mul_of_nonneg_left (unitInterval.le_one t) (unitInterval.nonneg c)).trans
      (by simpa using unitInterval.le_one c)⟩⟩
  have hdelta : dist (⟨(n : ℝ) / (M : ℝ), hnode_mem⟩ : unitInterval) ct ≤
      sSup (Set.range fun s : unitInterval ↦
        |(renewalCountNat dbdCycleLenNN
          ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) - c.1 * s.1|) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    refine le_csSup ⟨1 + c.1, ?_⟩ ⟨t, rfl⟩
    rintro _ ⟨s, rfl⟩
    have hs_lt : renewalCountNat dbdCycleLenNN
        ((M : ℝ≥0) * unitInterval.toNNReal s) ω < M := renewalCountNat_dbdCycleLenNN_lt hM s ω
    have h0 : 0 ≤ (renewalCountNat dbdCycleLenNN
        ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) := by positivity
    have h1 : (renewalCountNat dbdCycleLenNN
        ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hM)).mpr (Nat.cast_le.mpr hs_lt.le)
    have hcs0 : 0 ≤ c.1 * s.1 := mul_nonneg (unitInterval.nonneg c) (unitInterval.nonneg s)
    have hcs1 : c.1 * s.1 ≤ c.1 :=
      mul_le_of_le_one_right (unitInterval.nonneg c) (unitInterval.le_one s)
    rw [abs_le]
    constructor <;> linarith [unitInterval.nonneg s, unitInterval.le_one s, unitInterval.nonneg c]
  have hterm4 : |donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω ⟨(n : ℝ) / (M : ℝ), hnode_mem⟩ -
      donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω ct| ≤
      (donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω).modulusOfContinuity
        (sSup (Set.range fun s : unitInterval ↦
          |(renewalCountNat dbdCycleLenNN
            ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) - c.1 * s.1|)) := by
    rw [← Real.dist_eq]
    exact (donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω).dist_le_modulusOfContinuity
      (Real.iSup_nonneg fun _ ↦ abs_nonneg _) hdelta
  have hX0 : dbdCanonicalX ω 0 = dbdRegenX₀ ω := by simp [dbdCanonicalX, dbdRegenPath_zero]
  rw [hX0]
  set e₁ : ℝ := (dbdRegenX₀ ω : ℝ) + ((dbdCanonicalX ω k : ℝ) - (dbdRegenX₀ ω : ℝ) +
      ((M : ℝ) * (t : ℝ) - (k : ℝ)) *
        ((dbdCanonicalX ω (k + 1) : ℝ) - (dbdCanonicalX ω k : ℝ))) -
      (dbdCanonicalX ω k : ℝ)
  set e₂ : ℝ := (dbdCanonicalX ω k : ℝ) - (dbdCanonicalX ω Tn : ℝ)
  set e₃ : ℝ := (dbdRegenX₀ ω : ℝ)
  set e₄ : ℝ := donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω ⟨(n : ℝ) / (M : ℝ), hnode_mem⟩ -
      donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω ct
  have hdecomp :
      (√(M : ℝ))⁻¹ * (dbdRegenX₀ ω : ℝ) +
        ((√(M : ℝ))⁻¹ * ((dbdCanonicalX ω k : ℝ) - (dbdRegenX₀ ω : ℝ)) +
          ((M : ℝ) * (t : ℝ) - (k : ℝ)) *
            ((√(M : ℝ))⁻¹ * ((dbdCanonicalX ω (k + 1) : ℝ) - (dbdCanonicalX ω k : ℝ)))) -
        donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω ct =
      ((√(M : ℝ))⁻¹ * e₁ + (√(M : ℝ))⁻¹ * e₂) + (√(M : ℝ))⁻¹ * e₃ + e₄ := by
    have hzero : ((√(M : ℝ))⁻¹ * (dbdCanonicalX ω Tn : ℝ) -
        donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω ⟨(n : ℝ) / (M : ℝ), hnode_mem⟩) -
        (√(M : ℝ))⁻¹ * e₃ = 0 := sub_eq_zero.mpr hterm3
    dsimp only [e₁, e₂, e₃, e₄] at hzero ⊢
    linear_combination hzero
  rw [hdecomp]
  calc |((√(M : ℝ))⁻¹ * e₁ + (√(M : ℝ))⁻¹ * e₂) + (√(M : ℝ))⁻¹ * e₃ + e₄|
      ≤ |(√(M : ℝ))⁻¹ * e₁ + (√(M : ℝ))⁻¹ * e₂| + |(√(M : ℝ))⁻¹ * e₃| + |e₄| := by
          linarith [abs_add_le (((√(M : ℝ))⁻¹ * e₁ + (√(M : ℝ))⁻¹ * e₂) + (√(M : ℝ))⁻¹ * e₃) e₄,
            abs_add_le ((√(M : ℝ))⁻¹ * e₁ + (√(M : ℝ))⁻¹ * e₂) ((√(M : ℝ))⁻¹ * e₃)]
    _ ≤ |(√(M : ℝ))⁻¹ * e₁| + |(√(M : ℝ))⁻¹ * e₂| + |(√(M : ℝ))⁻¹ * e₃| + |e₄| := by
          linarith [abs_add_le ((√(M : ℝ))⁻¹ * e₁) ((√(M : ℝ))⁻¹ * e₂)]
    _ = (√(M : ℝ))⁻¹ * |e₁| + (√(M : ℝ))⁻¹ * |e₂| + (√(M : ℝ))⁻¹ * |e₃| + |e₄| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hsqrt_nonneg]
    _ ≤ (√(M : ℝ))⁻¹ * 1 +
          (√(M : ℝ))⁻¹ * (((Finset.range M).sup fun j ↦ dbdCycleLen j ω : ℕ) : ℝ) +
          (√(M : ℝ))⁻¹ * |(dbdRegenX₀ ω : ℝ)| +
          (donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω).modulusOfContinuity
            (sSup (Set.range fun s : unitInterval ↦
              |(renewalCountNat dbdCycleLenNN
                ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) - c.1 * s.1|)) := by
          gcongr
    _ = (√(M : ℝ))⁻¹ +
          (√(M : ℝ))⁻¹ * (((Finset.range M).sup fun j ↦ dbdCycleLen j ω : ℕ) : ℝ) +
          (√(M : ℝ))⁻¹ * |(dbdRegenX₀ ω : ℝ)| +
          (donskerWalk M (fun j ω' ↦ dbdCycleDisp j ω') ω).modulusOfContinuity
            (sSup (Set.range fun s : unitInterval ↦
              |(renewalCountNat dbdCycleLenNN
                ((M : ℝ≥0) * unitInterval.toNNReal s) ω : ℝ) / (M : ℝ) - c.1 * s.1|)) := by ring

end Papers.arxiv_2501_16506

end
