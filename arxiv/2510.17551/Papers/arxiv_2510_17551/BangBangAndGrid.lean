module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.GasPruning
public import Papers.arxiv_2510_17551.WellPosedness
public import Papers.arxiv_2510_17551.SegmentedApproximation

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Rate Saturation and Explicit Sufficient No-Stop Threshold

Sections 4.2–4.3 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `pontryaginVerticalHam`, `bangbang_extremal_of_nonzero_costate`,
  `bangbang_extremal_of_pontryagin`, `IsSegmentedProfile.ae_deriv_mem_bangbang`,
  `bangbang_pure_density`, `bangbang_staged_density`: vertical-rate saturation on nonsingular
  Pontryagin extremal arcs and `{0, -ż_max}` staged density (`lem:bangbang`).
* `noStopTransitHorizon`, `noHoldEnvelopeProfile`, `qMax`, `pBar`, `reachablePressureBox`,
  `noStopBf`, `noStopB`, `exists_noStop_lipschitzConstants`, `noStop_l1_state_bound`,
  `noStop_risk_bound`, `noStop_cost_bound`, `noHoldEnvelopeProfile_isScalarOptimal`,
  `optimal_horizon_eq_noStop_of_lt`: explicit sufficient no-stop threshold and risk/cost bounds
  (`thm:no-stop`, `eq:no-stop-risk-bound`, `eq:no-stop-cost-bound`).
## Source correspondence

* `main.tex`: Sections 4.2–4.3 (`lem:bangbang`, `thm:no-stop`,
  `eq:no-stop-risk-bound`, `eq:no-stop-cost-bound`).
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

section
variable {G : Type*}

private lemma ambientPressure_val (m : DecompressionModel G) (z : ℝ) :
    m.ambientPressure z = m.pSurf + m.gamma * z := rfl

private lemma ceiling_val (m : DecompressionModel G) (i : Fin m.n) (z : ℝ) :
    m.ceiling i z = m.a i + m.b i * m.ambientPressure z := rfl

private lemma normOversat_val (m : DecompressionModel G) (i : Fin m.n) (z p : ℝ) :
    m.normOversat i z p = max 0 ((p - m.ceiling i z) / m.ceiling i z) := rfl

private lemma runningPenalty_val (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl

private lemma inspiredInert_val (m : DecompressionModel G) (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl

private lemma tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

private lemma isScalarOptimal_iff [MeasurableSpace G] {m : DecompressionModel G} {lam : ℝ}
    {p : PureProfile m} :
    IsScalarOptimal lam p ↔ ∀ q : PureProfile m, p.scalarCost lam ≤ q.scalarCost lam :=
  Iff.rfl

private lemma isCappedOptimal_iff [MeasurableSpace G] {m : DecompressionModel G} {rho : ℝ}
    {p : PureProfile m} :
    IsCappedOptimal rho p ↔
      p.totalRisk ≤ rho ∧ ∀ q : PureProfile m, q.totalRisk ≤ rho → p.horizon ≤ q.horizon :=
  Iff.rfl

private lemma noHoldTrajectory_z_val (m : DecompressionModel G) (t : ℝ) :
    (noHoldTrajectory m).z t = m.zStart - m.zDotMax * t := rfl

/-- Partition interval membership helper: locate `j : Fin M` with `t j ≤ s < t (j + 1)`. -/
theorem fin_interval_of_mem {M : ℕ} {t : Fin (M + 1) → ℝ} {s : ℝ}
    (hs0 : t 0 ≤ s) (hsT : s < t (Fin.last M)) :
    ∃ j : Fin M, t j.castSucc ≤ s ∧ s < t j.succ := by
  classical
  let S := Finset.univ.filter fun i : Fin (M + 1) => t i ≤ s
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hs0⟩⟩
  let i := S.max' hS_ne
  have hi_le : t i ≤ s := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hi_lt : i.1 < M := by
    by_contra hge
    have hiM : i = Fin.last M := Fin.ext (by have := i.2; rw [Fin.val_last]; omega)
    linarith [hiM ▸ hi_le]
  let j : Fin M := ⟨i.1, hi_lt⟩
  refine ⟨j, hi_le, by
    by_contra hle
    have h1 : t j.succ ≤ s := not_lt.mp hle
    have hmax := Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    rw [Fin.le_def, Fin.val_succ] at hmax
    change i.1 + 1 ≤ i.1 at hmax; omega⟩

/-! ## Rate Saturation and Staged Density (`lem:bangbang`) -/

/-- Affine vertical-rate Pontryagin Hamiltonian `u ↦ pz * u + c`. -/
def pontryaginVerticalHam (pz c u : ℝ) : ℝ := pz * u + c

/-- Defining equality for `pontryaginVerticalHam`. -/
theorem pontryaginVerticalHam_def (pz c u : ℝ) :
    pontryaginVerticalHam pz c u = pz * u + c := by rfl

/-- On any subset of `[0, p.horizon]` where `deriv p.z t` pointwise minimizes the affine
Pontryagin vertical-rate Hamiltonian `u ↦ pz t * u + c t` over `[-m.zDotMax, 0]`, every
nonsingular point (`pz t ≠ 0`) saturates at an endpoint rate `{0, -m.zDotMax}` (`lem:bangbang`). -/
theorem bangbang_extremal_of_nonzero_costate [MeasurableSpace G]
    {m : DecompressionModel G} (p : PureProfile m) {U : Set ℝ}
    (hU : U ⊆ Set.Icc 0 p.horizon) {pz c : ℝ → ℝ}
    (hmin : ∀ᵐ t ∂volume.restrict U,
      ∀ u ∈ Set.Icc (-m.zDotMax) 0,
        pontryaginVerticalHam (pz t) (c t) (deriv p.z t) ≤
          pontryaginVerticalHam (pz t) (c t) u) :
    ∀ᵐ t ∂volume.restrict U,
      pz t ≠ 0 →
        (0 < pz t → deriv p.z t = -m.zDotMax) ∧
        (pz t < 0 → deriv p.z t = 0) ∧
        deriv p.z t ∈ ({0, -m.zDotMax} : Set ℝ) := by
  have hrate := ae_restrict_of_ae_restrict_of_subset hU p.hz_rate
  filter_upwards [hrate, hmin] with t ht_rate ht_min hpz_ne
  have hlo : -m.zDotMax ≤ deriv p.z t := ht_rate.2.1
  have hhi : deriv p.z t ≤ 0 := ht_rate.2.2
  have hneg : -m.zDotMax ∈ Set.Icc (-m.zDotMax) 0 :=
    ⟨le_rfl, neg_nonpos.mpr m.hzDotMax.le⟩
  have hzero : (0 : ℝ) ∈ Set.Icc (-m.zDotMax) 0 :=
    ⟨neg_nonpos.mpr m.hzDotMax.le, le_rfl⟩
  have hpos_imp : 0 < pz t → deriv p.z t = -m.zDotMax := fun hp => by
    have hm := ht_min (-m.zDotMax) hneg
    rw [pontryaginVerticalHam_def, pontryaginVerticalHam_def] at hm
    have hmul : pz t * deriv p.z t ≤ pz t * (-m.zDotMax) := by linarith
    exact le_antisymm (le_of_mul_le_mul_left hmul hp) hlo
  have hneg_imp : pz t < 0 → deriv p.z t = 0 := fun hp => by
    have hm := ht_min 0 hzero
    rw [pontryaginVerticalHam_def, pontryaginVerticalHam_def, mul_zero] at hm
    have hmul : 0 ≤ (-pz t) * deriv p.z t := by linarith
    exact le_antisymm hhi (nonneg_of_mul_nonneg_right hmul (neg_pos.mpr hp))
  refine ⟨hpos_imp, hneg_imp, ?_⟩
  rcases lt_or_gt_of_ne hpz_ne with hp | hp
  · rw [hneg_imp hp]; exact Set.mem_insert _ _
  · rw [hpos_imp hp]; exact Set.mem_insert_of_mem 0 (Set.mem_singleton _)

/-- Pontryagin extremal rate saturation with explicit normal/abnormal cost multiplier `λ₀`,
running cost `l`, depth costate `pz`, and tissue costates `pP` (`lem:bangbang`). -/
theorem bangbang_extremal_of_pontryagin [MeasurableSpace G]
    {m : DecompressionModel G} (p : PureProfile m) {U : Set ℝ}
    (hU : U ⊆ Set.Icc 0 p.horizon) (lam0 : ℝ) (l pz : ℝ → ℝ)
    (pP : ℝ → EuclideanSpace ℝ (Fin m.n))
    (hmin : ∀ᵐ t ∂volume.restrict U,
      ∀ u ∈ Set.Icc (-m.zDotMax) 0,
        lam0 * l t + pz t * deriv p.z t +
          ∑ i : Fin m.n, pP t i * (m.rateConst i *
            (m.inspiredInert (p.g t) (p.z t) - p.tissueState t i)) ≤
        lam0 * l t + pz t * u +
          ∑ i : Fin m.n, pP t i * (m.rateConst i *
            (m.inspiredInert (p.g t) (p.z t) - p.tissueState t i))) :
    ∀ᵐ t ∂volume.restrict U,
      pz t ≠ 0 →
        (0 < pz t → deriv p.z t = -m.zDotMax) ∧
        (pz t < 0 → deriv p.z t = 0) ∧
        deriv p.z t ∈ ({0, -m.zDotMax} : Set ℝ) := by
  refine bangbang_extremal_of_nonzero_costate p hU (c := fun t => lam0 * l t +
    ∑ i : Fin m.n, pP t i * (m.rateConst i *
      (m.inspiredInert (p.g t) (p.z t) - p.tissueState t i))) ?_
  filter_upwards [hmin] with t ht u hu
  rw [pontryaginVerticalHam_def, pontryaginVerticalHam_def]
  have h1 := ht u hu
  linarith

/-- Every finite segmented profile has vertical rate `deriv q.z t ∈ {0, -m.zDotMax}` almost
everywhere on `[0, q.horizon]` (`lem:bangbang`). -/
theorem IsSegmentedProfile.ae_deriv_mem_bangbang [Fintype G] [MeasurableSpace G]
    {m : DecompressionModel G} {q : PureProfile m} (hq : IsSegmentedProfile q) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 q.horizon),
      deriv q.z t ∈ ({0, -m.zDotMax} : Set ℝ) := by
  classical
  rcases hq with ⟨_, M, t, _, ht0, htM, hseg⟩
  have hknot : ∀ᵐ s : ℝ, s ∉ (Finset.univ.image t : Finset ℝ) := by
    rw [ae_iff]
    exact ((Finset.univ.image t).finite_toSet.subset fun _ h => not_not.mp h).measure_zero volume
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hknot] with s hs_not hs_Icc
  have hsT : s < t (Fin.last M) := lt_of_le_of_ne (htM.symm ▸ hs_Icc.2) fun h =>
    hs_not (Finset.mem_image.mpr ⟨Fin.last M, Finset.mem_univ _, h.symm⟩)
  obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht0.symm ▸ hs_Icc.1) hsT
  have hj_lo' : t j.castSucc < s := lt_of_le_of_ne hj_lo fun h =>
    hs_not (Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, h⟩)
  rcases (hseg j).1 with hhold | htrans
  · have hd : HasDerivAt q.z 0 s :=
      (hasDerivAt_const s (q.z (t j.castSucc))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hj_lo' hj_hi) fun u hu =>
          hhold u ⟨hu.1.le, hu.2.le⟩)
    rw [hd.deriv]; exact Set.mem_insert _ _
  · have hd : HasDerivAt q.z (-m.zDotMax) s :=
      ((hasDerivAt_const s (q.z (t j.castSucc))).sub
        (((hasDerivAt_id' s).sub_const (t j.castSucc)).const_mul m.zDotMax)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hj_lo' hj_hi) fun u hu =>
            htrans u ⟨hu.1.le, hu.2.le⟩)
        |>.congr_deriv (by ring)
    rw [hd.deriv]; exact Set.mem_insert_of_mem 0 (Set.mem_singleton _)

/-- Profiles using only rates `{0, -m.zDotMax}` (and finite segmented envelope structure) are
dense in cost in the full admissible pure-gas class (`lem:bangbang`). -/
theorem bangbang_pure_density [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : DecompressionModel G} (p : PureProfile m) {lam : ℝ} (hlam : 0 ≤ lam)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : PureProfile m,
      IsSegmentedProfile q ∧
      q.horizon = p.horizon ∧
      q.totalRisk ≤ p.totalRisk + ε ∧
      q.scalarCost lam ≤ p.scalarCost lam + lam * ε ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 q.horizon),
        deriv q.z t ∈ ({0, -m.zDotMax} : Set ℝ)) := by
  obtain ⟨q, hq_seg, hq_hor, hq_risk⟩ := exists_segmented_near_pure p hε
  refine ⟨q, hq_seg, hq_hor, hq_risk, ?_, hq_seg.ae_deriv_mem_bangbang⟩
  rw [pure_scalarCost_eq, pure_scalarCost_eq, hq_hor]
  nlinarith [mul_le_mul_of_nonneg_left hq_risk hlam]

/-- For every `0 ≤ λ` and `ε > 0`, there exists an `ε`-optimal scalarized profile composed of
finitely many constant-depth holds separated by max-rate ascents and using only vertical rates
`{0, -m.zDotMax}` a.e. (`lem:bangbang`). -/
theorem bangbang_staged_density (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {lam : ℝ} (hlam : 0 ≤ lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : PureProfile m,
      IsSegmentedProfile q ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 q.horizon),
        deriv q.z t ∈ ({0, -m.zDotMax} : Set ℝ)) ∧
      q.scalarCost lam ≤ sInf {v : ℝ | ∃ r : PureProfile m, r.scalarCost lam = v} + ε := by
  obtain ⟨q, hq_seg, hq_cost⟩ := exists_segmented_near_scalarInf m hlam hε
  exact ⟨q, hq_seg, hq_seg.ae_deriv_mem_bangbang, hq_cost⟩

/-! ## No-Stop Baseline, Reachable Bounds, and Explicit Threshold (`thm:no-stop`) -/

/-- Minimum possible decompression horizon `Θ = z_start / ż_max` (`thm:no-stop`). -/
noncomputable def noStopTransitHorizon (m : DecompressionModel G) : ℝ := m.zStart / m.zDotMax

/-- Defining equality for `noStopTransitHorizon`. -/
theorem noStopTransitHorizon_def (m : DecompressionModel G) :
    noStopTransitHorizon m = m.zStart / m.zDotMax := by rfl

/-- Nonnegativity of `noStopTransitHorizon`. -/
theorem noStopTransitHorizon_nonneg (m : DecompressionModel G) :
    0 ≤ noStopTransitHorizon m := by
  rw [noStopTransitHorizon_def]; exact div_nonneg m.hzStart.1 m.hzDotMax.le

/-- No-hold, max-rate ascent profile `π₀` driven by the tie-broken minimum-inert envelope
selector `m.envelopeSelector` (`thm:no-stop`). -/
noncomputable def noHoldEnvelopeProfile (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] : PureProfile m where
  toDepthTrajectory := noHoldTrajectory m
  g := fun t => m.envelopeSelector (clampedPath (noHoldTrajectory m) t)
  hg_meas := m.envelopeSelector_measurable.comp (clampedPath_measurable (noHoldTrajectory m))
  hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
    rw [clampedPath_eq_on (noHoldTrajectory m) ht]
    exact (m.envelopeSelector_isMinInertGas ((noHoldTrajectory m).hz_range t ht)).1

/-- Underlying trajectory of `noHoldEnvelopeProfile m`. -/
theorem noHoldEnvelopeProfile_toDepthTrajectory (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] :
    (noHoldEnvelopeProfile m).toDepthTrajectory = noHoldTrajectory m := by rfl

/-- Horizon of `noHoldEnvelopeProfile m` equals `noStopTransitHorizon m`. -/
@[simp] theorem noHoldEnvelopeProfile_horizon (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] :
    (noHoldEnvelopeProfile m).horizon = noStopTransitHorizon m := by rfl

/-- Depth trajectory evaluation of `noHoldEnvelopeProfile m`. -/
theorem noHoldEnvelopeProfile_z (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] (t : ℝ) :
    (noHoldEnvelopeProfile m).z t = m.zStart - m.zDotMax * t := by rfl

/-- Gas policy evaluation of `noHoldEnvelopeProfile m`. -/
theorem noHoldEnvelopeProfile_g (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] (t : ℝ) :
    (noHoldEnvelopeProfile m).g t =
      m.envelopeSelector (clampedPath (noHoldTrajectory m) t) := by rfl

/-- On `[0, Θ]`, `noHoldEnvelopeProfile m` agrees with
`m.envelopeSelector ((noHoldEnvelopeProfile m).z t)`. -/
theorem noHoldEnvelopeProfile_g_eq (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {t : ℝ} (ht : t ∈ Set.Icc 0 (noStopTransitHorizon m)) :
    (noHoldEnvelopeProfile m).g t = m.envelopeSelector ((noHoldEnvelopeProfile m).z t) := by
  rw [noHoldEnvelopeProfile_g]
  exact congrArg m.envelopeSelector
    (clampedPath_eq_on (noHoldTrajectory m) (noHoldTrajectory_horizon m ▸ ht))

/-- On `[0, Θ]`, `(noHoldEnvelopeProfile m).g t` is minimum-inert feasible. -/
theorem noHoldEnvelopeProfile_isMinInertGas (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {t : ℝ} (ht : t ∈ Set.Icc 0 (noStopTransitHorizon m)) :
    m.IsMinInertGas ((noHoldEnvelopeProfile m).z t) ((noHoldEnvelopeProfile m).g t) := by
  rw [noHoldEnvelopeProfile_g_eq m ht]
  exact m.envelopeSelector_isMinInertGas
    ((noHoldEnvelopeProfile m).hz_range t (noHoldEnvelopeProfile_horizon m ▸ ht))

/-- `noHoldEnvelopeProfile m` has risk no larger than any pure profile sharing
`noHoldTrajectory m`. -/
theorem noHoldEnvelopeProfile_totalRisk_le (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : PureProfile m) (hp : p.toDepthTrajectory = noHoldTrajectory m) :
    (noHoldEnvelopeProfile m).totalRisk ≤ p.totalRisk := by
  classical
  have hpath : (noHoldEnvelopeProfile m).toDepthTrajectory = p.toRelaxed.toDepthTrajectory := by
    rw [noHoldEnvelopeProfile_toDepthTrajectory, ← hp, PureProfile.toRelaxed_toDepthTrajectory]
  have hdom := gasEnvelope_dominance_of_selector p.toRelaxed (noHoldEnvelopeProfile m) hpath
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      have hhor : p.toRelaxed.horizon = noStopTransitHorizon m := by
        rw [PureProfile.toRelaxed_horizon, congrArg DepthTrajectory.horizon hp,
          noHoldTrajectory_horizon, noStopTransitHorizon_def]
      have hz : p.toRelaxed.z t = (noHoldEnvelopeProfile m).z t :=
        (congrArg (fun traj => traj.z t) hpath).symm
      rw [hz]; exact noHoldEnvelopeProfile_isMinInertGas m (hhor ▸ ht))
  simpa only [PureProfile.toRelaxed_totalRisk] using hdom.2.2.1

/-- In particular, `noHoldEnvelopeProfile m` improves on `noHoldProfile m`. -/
theorem noHoldEnvelopeProfile_totalRisk_le_noHoldProfile (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] :
    (noHoldEnvelopeProfile m).totalRisk ≤ (noHoldProfile m).totalRisk :=
  noHoldEnvelopeProfile_totalRisk_le m (noHoldProfile m) rfl

/-- Build an ordered partition of `[0, T]` from a finite set of knots containing `0` and `T`. -/
theorem partition_of_finset_pts {T : ℝ} (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (hT : T ∈ S)
    (hsub : (↑S : Set ℝ) ⊆ Set.Icc 0 T) :
    ∃ (M : ℕ) (t : Fin (M + 1) ↪o ℝ), t 0 = 0 ∧ t (Fin.last M) = T ∧
      ∀ j : Fin M, t j.castSucc ∈ Set.Icc 0 T ∧ t j.succ ∈ Set.Icc 0 T ∧
        t j.castSucc < t j.succ ∧ Disjoint (Set.Ioo (t j.castSucc) (t j.succ)) (↑S : Set ℝ) := by
  classical
  let M := S.card - 1
  have hcard : S.card = M + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0⟩)).symm
  let t : Fin (M + 1) ↪o ℝ := S.orderEmbOfFin hcard
  refine ⟨M, t, by
    change (S.orderEmbOfFin hcard) ⟨0, Nat.succ_pos M⟩ = 0; rw [Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le _ _ h0) (hsub (Finset.min'_mem _ _)).1, by
    change (S.orderEmbOfFin hcard) ⟨M, Nat.lt_succ_self M⟩ = T
    rw [show (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) =
      ⟨(M + 1) - 1, Nat.sub_lt (Nat.succ_pos M) Nat.zero_lt_one⟩ from Fin.ext (by simp),
      Finset.orderEmbOfFin_last hcard (Nat.succ_pos M)]
    exact le_antisymm (hsub (Finset.max'_mem _ _)).2 (Finset.le_max' _ _ hT), fun j =>
    ⟨hsub (S.orderEmbOfFin_mem hcard j.castSucc), hsub (S.orderEmbOfFin_mem hcard j.succ),
      t.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j.1)),
      Set.disjoint_left.mpr fun x hx hxS => by
        obtain ⟨r, rfl⟩ := ((S.range_orderEmbOfFin hcard).symm ▸ hxS : x ∈ Set.range t)
        have h1 := t.lt_iff_lt.mp hx.1; have h2 := t.lt_iff_lt.mp hx.2
        rw [Fin.lt_def, Fin.val_castSucc] at h1; rw [Fin.lt_def, Fin.val_succ] at h2; omega⟩⟩

/-- `noHoldEnvelopeProfile m` is a finite segmented profile. -/
theorem noHoldEnvelopeProfile_isSegmented (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] :
    IsSegmentedProfile (noHoldEnvelopeProfile m) := by
  classical
  let p0 := noHoldEnvelopeProfile m
  refine ⟨fun t ht => noHoldEnvelopeProfile_g_eq m (noHoldEnvelopeProfile_horizon m ▸ ht), ?_⟩
  obtain ⟨S_sw, hS_sw_sub, hS_sw⟩ :=
    m.envelopeSelector_finite_switch_points p0.toDepthTrajectory
  let S := ({0, p0.horizon} : Finset ℝ) ∪ S_sw
  obtain ⟨M, t, ht0, htM, hpart⟩ := partition_of_finset_pts S
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) (by
      rw [Finset.coe_union]; refine Set.union_subset ?_ hS_sw_sub
      intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      exacts [⟨le_rfl, p0.hhorizon⟩, ⟨p0.hhorizon, le_rfl⟩])
  refine ⟨M, t, t.monotone, ht0, htM, fun j => ?_⟩
  obtain ⟨ha_mem, hb_mem, hab, hdisj⟩ := hpart j
  obtain ⟨g, hg⟩ := hS_sw (t j.castSucc) (t j.succ) ha_mem hb_mem hab
    (hdisj.mono_right (Finset.coe_subset.mpr Finset.subset_union_right))
  refine ⟨Or.inr fun s _ => ?_, g, fun s hs => ?_⟩
  · rw [noHoldEnvelopeProfile_z, noHoldEnvelopeProfile_z]; ring
  · rw [noHoldEnvelopeProfile_g_eq m
      (noHoldEnvelopeProfile_horizon m ▸ ⟨ha_mem.1.trans hs.1.le, hs.2.le.trans hb_mem.2⟩)]
    exact hg s hs

/-- Upper bound `q_max = P_a(Z_max) - w` on inspired inert gas pressure across `[0, Z_max]`. -/
def qMax (m : DecompressionModel G) : ℝ := m.ambientPressure m.zMax - m.w

/-- Defining equality for `qMax`. -/
theorem qMax_def (m : DecompressionModel G) : qMax m = m.ambientPressure m.zMax - m.w := by rfl

/-- Nonnegativity of `qMax m`. -/
theorem qMax_nonneg (m : DecompressionModel G) : 0 ≤ qMax m := by
  rw [qMax_def]; exact (m.ambientPressure_sub_w_pos m.hzMax).le

/-- Reachable coordinatewise tissue tension bound `P̄ = max(‖P^0‖_∞, q_max)` (`thm:no-stop`). -/
noncomputable def pBar (m : DecompressionModel G) : ℝ :=
  max (⨆ i : Fin m.n, m.pInit i) (qMax m)

/-- Defining equality for `pBar`. -/
theorem pBar_def (m : DecompressionModel G) :
    pBar m = max (⨆ i : Fin m.n, m.pInit i) (qMax m) := by rfl

/-- `qMax m ≤ pBar m`. -/
theorem qMax_le_pBar (m : DecompressionModel G) : qMax m ≤ pBar m := by
  rw [pBar_def]; exact le_max_right _ _

/-- Nonnegativity of `pBar m`. -/
theorem pBar_nonneg (m : DecompressionModel G) : 0 ≤ pBar m :=
  (qMax_nonneg m).trans (qMax_le_pBar m)

/-- Every initial compartment pressure satisfies `m.pInit i ≤ pBar m`. -/
theorem pInit_le_pBar (m : DecompressionModel G) (i : Fin m.n) : m.pInit i ≤ pBar m := by
  rw [pBar_def]
  exact (le_ciSup (Set.finite_range m.pInit).bddAbove i).trans (le_max_left _ _)

/-- Compact reachable pressure hypercube `[0, pBar m]^n ⊆ ℝ_+^n`. -/
noncomputable def reachablePressureBox (m : DecompressionModel G) :
    Set (EuclideanSpace ℝ (Fin m.n)) :=
  ODE.boxCube (Fin m.n) 0 (pBar m)

/-- Defining equality for `reachablePressureBox`. -/
theorem reachablePressureBox_def (m : DecompressionModel G) :
    reachablePressureBox m = ODE.boxCube (Fin m.n) 0 (pBar m) := by rfl

/-- Coordinatewise membership characterization for `reachablePressureBox`. -/
theorem mem_reachablePressureBox_iff (m : DecompressionModel G)
    {P : EuclideanSpace ℝ (Fin m.n)} :
    P ∈ reachablePressureBox m ↔ ∀ i : Fin m.n, 0 ≤ P i ∧ P i ≤ pBar m := by
  rw [reachablePressureBox_def, ODE.mem_boxCube_iff]

/-- Every state in `reachablePressureBox m` lies in `ODE.nonnegOrthant (Fin m.n)`. -/
theorem reachablePressureBox_subset_nonnegOrthant (m : DecompressionModel G) :
    reachablePressureBox m ⊆ ODE.nonnegOrthant (Fin m.n) := fun _ hP => by
  rw [ODE.mem_nonnegOrthant_iff]
  exact fun i => ((mem_reachablePressureBox_iff m).mp hP i).1

/-- Compactness of `reachablePressureBox m`. -/
theorem isCompact_reachablePressureBox (m : DecompressionModel G) :
    IsCompact (reachablePressureBox m) := by
  rw [reachablePressureBox_def]
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m.n))
    (Real.sqrt (m.n : ℝ) * pBar m)).of_isClosed_subset
    (ODE.isClosed_boxCube (Fin m.n) 0 (pBar m)) fun P hP => ?_
  rw [ODE.mem_boxCube_iff] at hP
  have hR : 0 ≤ Real.sqrt (m.n : ℝ) * pBar m := mul_nonneg (Real.sqrt_nonneg _) (pBar_nonneg m)
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg P) hR,
    EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i : Fin m.n, P i ^ 2 ≤ ∑ _i : Fin m.n, pBar m ^ 2 :=
      Finset.sum_le_sum fun i _ => sq_le_sq' (by linarith [(hP i).1, pBar_nonneg m]) (hP i).2
    _ = (m.n : ℝ) * pBar m ^ 2 := by simp
    _ = (Real.sqrt (m.n : ℝ) * pBar m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Any tissue trajectory driven by `0 ≤ q ≤ qMax m` remains in `reachablePressureBox m`
independently of the horizon. -/
theorem tissuePath_mem_reachablePressureBox (m : DecompressionModel G) {q : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hq_int : IntervalIntegrable q volume 0 t)
    (hq_bnd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), 0 ≤ q s ∧ q s ≤ qMax m) :
    m.tissuePath q t ∈ reachablePressureBox m := by
  rw [mem_reachablePressureBox_iff]
  intro i
  refine ⟨m.tissuePath_mem_nonnegOrthant ht (hq_bnd.mono fun _ h => h.1) i, ?_⟩
  rw [m.tissuePath_apply]
  have hmono := tissueCoord_mono ht (m.rateConst_pos i).le hq_int intervalIntegrable_const
    (pInit_le_pBar m i) (hq_bnd.mono fun _ h => h.2.trans (qMax_le_pBar m))
  rwa [tissueCoord_const, sub_self, zero_mul, add_zero] at hmono

/-- Every pure decompression profile remains in `reachablePressureBox m` for all `t ∈ [0, T]`. -/
theorem PureProfile.tissueState_mem_reachablePressureBox [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : DecompressionModel G} (p : PureProfile m)
    {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    p.tissueState t ∈ reachablePressureBox m := by
  rw [pure_tissueState_eq]
  have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 p.horizon := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le p.hhorizon]
    exact Set.Icc_subset_Icc_right ht.2
  refine tissuePath_mem_reachablePressureBox m ht.1
    (p.drivingInput_intervalIntegrable.mono_set hsub)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_)
  have hsm : s ∈ Set.Icc 0 p.horizon := ⟨hs.1, hs.2.trans ht.2⟩
  rw [pure_drivingInput_eq, qMax_def]
  exact ⟨m.inspiredInert_nonneg _ (p.hz_range s hsm).1,
    m.inspiredInert_le (p.hz_range s hsm).1 (p.hz_range s hsm).2⟩

/-- Explicit drift bound `B_f = (∑ i, k_i) * (P̄ + q_max)` (`thm:no-stop`). -/
noncomputable def noStopBf (m : DecompressionModel G) : ℝ :=
  (∑ i : Fin m.n, m.rateConst i) * (pBar m + qMax m)

/-- Defining equality for `noStopBf`. -/
theorem noStopBf_def (m : DecompressionModel G) :
    noStopBf m = (∑ i : Fin m.n, m.rateConst i) * (pBar m + qMax m) := by rfl

/-- Nonnegativity of `noStopBf m`. -/
theorem noStopBf_nonneg (m : DecompressionModel G) : 0 ≤ noStopBf m := by
  rw [noStopBf_def]
  exact mul_nonneg (Finset.sum_nonneg fun i _ => (m.rateConst_pos i).le)
    (add_nonneg (pBar_nonneg m) (qMax_nonneg m))

/-- Explicit sufficient no-stop threshold constant `B = B_f * (L_r * Θ + L_Ψ)` (`thm:no-stop`). -/
noncomputable def noStopB (m : DecompressionModel G) (Lr Lpsi : ℝ) : ℝ :=
  noStopBf m * (Lr * noStopTransitHorizon m + Lpsi)

/-- Defining equality for `noStopB`. -/
theorem noStopB_def (m : DecompressionModel G) (Lr Lpsi : ℝ) :
    noStopB m Lr Lpsi = noStopBf m * (Lr * noStopTransitHorizon m + Lpsi) := by rfl

/-- Nonnegativity of `noStopB m Lr Lpsi` for nonnegative Lipschitz constants. -/
theorem noStopB_nonneg (m : DecompressionModel G) {Lr Lpsi : ℝ} (hLr : 0 ≤ Lr)
    (hLpsi : 0 ≤ Lpsi) : 0 ≤ noStopB m Lr Lpsi := by
  rw [noStopB_def]
  exact mul_nonneg (noStopBf_nonneg m)
    (add_nonneg (mul_nonneg hLr (noStopTransitHorizon_nonneg m)) hLpsi)

/-- Joint Lipschitz constants `(L_z, L_r)` of `m.runningPenalty` on
`[0, m.zMax] × reachablePressureBox m`, with `L_r` taken with respect to the `ℓ₁` pressure norm. -/
theorem exists_runningPenalty_lipschitz_box (m : DecompressionModel G) :
    ∃ Lz Lr : ℝ, 0 ≤ Lz ∧ 0 ≤ Lr ∧
      (∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
        |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|) ∧
      (∀ z₁ ∈ Set.Icc 0 m.zMax, ∀ z₂ ∈ Set.Icc 0 m.zMax, ∀ P ∈ reachablePressureBox m,
        |m.runningPenalty z₁ P - m.runningPenalty z₂ P| ≤ Lz * |z₁ - z₂|) := by
  classical
  have hphi_box : ∀ i : Fin m.n, ∃ K : ℝ≥0,
      LipschitzOnWith K (m.phi i) (Set.Icc 0 (pBar m / m.a i)) := fun i =>
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
      ((m.hphi_lip i).mono fun _ hx => hx.1)
  choose Kphi hKphi using hphi_box
  let Lr_i : Fin m.n → ℝ := fun i => (Kphi i : ℝ) / m.a i
  let Lz_i : Fin m.n → ℝ := fun i =>
    (Kphi i : ℝ) * (pBar m * m.b i * m.gamma / m.a i ^ 2)
  let Lr : ℝ := ∑ i : Fin m.n, Lr_i i
  let Lz : ℝ := ∑ i : Fin m.n, Lz_i i
  have hLr_nn : 0 ≤ Lr := Finset.sum_nonneg fun i _ =>
    div_nonneg (Kphi i).coe_nonneg (m.ha_pos i).le
  have hLr_ge : ∀ i : Fin m.n, Lr_i i ≤ Lr := fun i =>
    Finset.single_le_sum (fun j _ => div_nonneg (Kphi j).coe_nonneg (m.ha_pos j).le)
      (Finset.mem_univ i)
  have hLz_nn : 0 ≤ Lz := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Kphi i).coe_nonneg (div_nonneg (mul_nonneg (mul_nonneg (pBar_nonneg m)
      (m.hb_pos i).le) m.hgamma.le) (sq_nonneg _))
  have hS_mem : ∀ (i : Fin m.n) {z p : ℝ}, 0 ≤ z → 0 ≤ p → p ≤ pBar m →
      m.normOversat i z p ∈ Set.Icc 0 (pBar m / m.a i) := fun i {z p} hz hp0 hpR => by
    refine ⟨m.normOversat_nonneg i z p, ?_⟩
    rw [normOversat_val]
    refine max_le (div_nonneg (pBar_nonneg m) (m.ha_pos i).le) ?_
    have ha : 0 < m.a i := m.ha_pos i
    have hM := m.a_le_ceiling i hz
    exact (div_le_div_of_nonneg_right (by linarith) (ha.trans_le hM).le).trans
      (div_le_div_of_nonneg_left (pBar_nonneg m) ha hM)
  refine ⟨Lz, Lr, hLz_nn, hLr_nn, ?_, ?_⟩
  · intro z hz P hP Q hQ
    rw [mem_reachablePressureBox_iff] at hP hQ
    rw [runningPenalty_val, runningPenalty_val, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hlip := (hKphi i).dist_le_mul (m.normOversat i z (P i))
      (hS_mem i hz.1 (hP i).1 (hP i).2) (m.normOversat i z (Q i))
      (hS_mem i hz.1 (hQ i).1 (hQ i).2)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hS_lip : |m.normOversat i z (P i) - m.normOversat i z (Q i)| ≤
        |P i - Q i| / m.a i := by
      rw [normOversat_val, normOversat_val]
      have hmax : |max 0 ((P i - m.ceiling i z) / m.ceiling i z) -
          max 0 ((Q i - m.ceiling i z) / m.ceiling i z)| ≤
          |(P i - m.ceiling i z) / m.ceiling i z -
            (Q i - m.ceiling i z) / m.ceiling i z| :=
        (abs_max_sub_max_le_max 0 _ 0 _).trans_eq (by simp)
      refine hmax.trans ?_
      have hM : m.a i ≤ m.ceiling i z := m.a_le_ceiling i hz.1
      have hM_pos : 0 < m.ceiling i z := (m.ha_pos i).trans_le hM
      rw [show (P i - m.ceiling i z) / m.ceiling i z - (Q i - m.ceiling i z) / m.ceiling i z =
        (P i - Q i) / m.ceiling i z by ring, abs_div, abs_of_pos hM_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (m.ha_pos i) hM
    calc
      |m.phi i (m.normOversat i z (P i)) - m.phi i (m.normOversat i z (Q i))|
          ≤ (Kphi i : ℝ) * (|P i - Q i| / m.a i) :=
        hlip.trans (mul_le_mul_of_nonneg_left hS_lip (Kphi i).coe_nonneg)
      _ = Lr_i i * |P i - Q i| := by dsimp only [Lr_i]; ring
      _ ≤ Lr * |P i - Q i| := mul_le_mul_of_nonneg_right (hLr_ge i) (abs_nonneg _)
  · intro z₁ hz₁ z₂ hz₂ P hP
    rw [mem_reachablePressureBox_iff] at hP
    rw [runningPenalty_val, runningPenalty_val, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hlip := (hKphi i).dist_le_mul (m.normOversat i z₁ (P i))
      (hS_mem i hz₁.1 (hP i).1 (hP i).2) (m.normOversat i z₂ (P i))
      (hS_mem i hz₂.1 (hP i).1 (hP i).2)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hS_lip : |m.normOversat i z₁ (P i) - m.normOversat i z₂ (P i)| ≤
        pBar m * m.b i * m.gamma / m.a i ^ 2 * |z₁ - z₂| := by
      rw [normOversat_val, normOversat_val]
      have hmax : |max 0 ((P i - m.ceiling i z₁) / m.ceiling i z₁) -
          max 0 ((P i - m.ceiling i z₂) / m.ceiling i z₂)| ≤
          |(P i - m.ceiling i z₁) / m.ceiling i z₁ -
            (P i - m.ceiling i z₂) / m.ceiling i z₂| :=
        (abs_max_sub_max_le_max 0 _ 0 _).trans_eq (by simp)
      refine hmax.trans ?_
      have hM1 : m.a i ≤ m.ceiling i z₁ := m.a_le_ceiling i hz₁.1
      have hM2 : m.a i ≤ m.ceiling i z₂ := m.a_le_ceiling i hz₂.1
      have hM1_pos : 0 < m.ceiling i z₁ := (m.ha_pos i).trans_le hM1
      have hM2_pos : 0 < m.ceiling i z₂ := (m.ha_pos i).trans_le hM2
      have hceil_diff : m.ceiling i z₂ - m.ceiling i z₁ = m.b i * m.gamma * (z₂ - z₁) := by
        rw [ceiling_val, ceiling_val, ambientPressure_val, ambientPressure_val]; ring
      have heq : (P i - m.ceiling i z₁) / m.ceiling i z₁ -
          (P i - m.ceiling i z₂) / m.ceiling i z₂ =
          P i * (m.b i * m.gamma * (z₂ - z₁)) / (m.ceiling i z₁ * m.ceiling i z₂) := by
        rw [← hceil_diff]; field_simp [hM1_pos.ne', hM2_pos.ne']; ring
      rw [heq, abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hP i).1,
        abs_of_pos (m.hb_pos i), abs_of_pos m.hgamma, abs_of_pos (mul_pos hM1_pos hM2_pos),
        abs_sub_comm z₂ z₁]
      have hnum : P i * (m.b i * m.gamma * |z₁ - z₂|) ≤
          pBar m * (m.b i * m.gamma * |z₁ - z₂|) :=
        mul_le_mul_of_nonneg_right (hP i).2
          (mul_nonneg (mul_nonneg (m.hb_pos i).le m.hgamma.le) (abs_nonneg _))
      have hden : m.a i ^ 2 ≤ m.ceiling i z₁ * m.ceiling i z₂ := by
        rw [sq]; exact mul_le_mul hM1 hM2 (m.ha_pos i).le hM1_pos.le
      exact (div_le_div_of_nonneg_right hnum (mul_pos hM1_pos hM2_pos).le).trans
        ((div_le_div_of_nonneg_left (mul_nonneg (pBar_nonneg m) (mul_nonneg
          (mul_nonneg (m.hb_pos i).le m.hgamma.le) (abs_nonneg _)))
          (sq_pos_of_pos (m.ha_pos i)) hden).trans_eq (by ring))
    calc
      |m.phi i (m.normOversat i z₁ (P i)) - m.phi i (m.normOversat i z₂ (P i))|
          ≤ (Kphi i : ℝ) * (pBar m * m.b i * m.gamma / m.a i ^ 2 * |z₁ - z₂|) :=
        hlip.trans (mul_le_mul_of_nonneg_left hS_lip (Kphi i).coe_nonneg)
      _ = Lz_i i * |z₁ - z₂| := by dsimp only [Lz_i]; ring

/-- Existence of an `ℓ₁`-Lipschitz constant `L_Ψ ≥ 0` for `m.psi` on `reachablePressureBox m`. -/
theorem exists_psi_lipschitz_box (m : DecompressionModel G) :
    ∃ Lpsi : ℝ, 0 ≤ Lpsi ∧
      ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
        |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i| := by
  obtain ⟨Kpsi, hKpsi⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_reachablePressureBox m)
    (m.hpsi_lip.mono (reachablePressureBox_subset_nonnegOrthant m))
  refine ⟨(Kpsi : ℝ), Kpsi.coe_nonneg, fun P hP Q hQ => ?_⟩
  have hdist := hKpsi.dist_le_mul P hP Q hQ
  rw [Real.dist_eq, dist_eq_norm] at hdist
  have hnorm_l1 : ‖P - Q‖ ≤ ∑ i : Fin m.n, |P i - Q i| := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    refine (Real.sqrt_le_sqrt ((Finset.sum_sq_le_sq_sum_of_nonneg (f := fun i => |P i - Q i|)
      fun _ _ => abs_nonneg _).trans_eq' (Finset.sum_congr rfl fun i _ => by
        rw [PiLp.sub_apply, sq_abs]))).trans_eq ?_
    exact Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact hdist.trans (mul_le_mul_of_nonneg_left hnorm_l1 Kpsi.coe_nonneg)

/-- Existence of uniform `ℓ₁`-Lipschitz constants `(L_r, L_Ψ)` on `[0, Z_max]` and the
reachable compact pressure box `reachablePressureBox m` (`thm:no-stop`). -/
theorem exists_noStop_lipschitzConstants (m : DecompressionModel G) :
    ∃ Lr Lpsi : ℝ, 0 ≤ Lr ∧ 0 ≤ Lpsi ∧
      (∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
        |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|) ∧
      (∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
        |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|) := by
  obtain ⟨_, Lr, _, hLr_nn, hLr, _⟩ := exists_runningPenalty_lipschitz_box m
  obtain ⟨Lpsi, hLpsi_nn, hLpsi⟩ := exists_psi_lipschitz_box m
  exact ⟨Lr, Lpsi, hLr_nn, hLpsi_nn, hLr, hLpsi⟩

/-! ## ODE Semigroup Helpers and `ℓ₁` State Bound -/

private lemma tissueCoord_shift {k p0 a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 b) :
    tissueCoord k p0 q b =
      tissueCoord k (tissueCoord k p0 q a) (fun u => q (a + u)) (b - a) := by
  have hsub1 : Set.uIcc 0 a ⊆ Set.uIcc 0 b := by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (ha.trans hab)]
    exact Set.Icc_subset_Icc_right hab
  have hsub2 : Set.uIcc a b ⊆ Set.uIcc 0 b := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]
    exact Set.Icc_subset_Icc_left ha
  have hint_exp : IntervalIntegrable (fun s => Real.exp (k * s) * q s) volume 0 b :=
    hq.continuousOn_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_exp.mono_set hsub1) (hint_exp.mono_set hsub2)
  have hcomp : ∫ s in a..b, Real.exp (k * s) * q s =
      Real.exp (k * a) * ∫ u in (0 : ℝ)..(b - a), Real.exp (k * u) * q (a + u) := by
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := b - a)
      (f := fun s => Real.exp (k * s) * q s) a
    simp only [zero_add, sub_add_cancel] at h1
    rw [← h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [show k * (u + a) = k * a + k * u by ring, Real.exp_add, add_comm u a, mul_assoc]
  rw [tissueCoord_eq_exp_mul, tissueCoord_eq_exp_mul, tissueCoord_eq_exp_mul, ← hsplit, hcomp]
  have he1 : Real.exp (-k * b) = Real.exp (-k * (b - a)) * Real.exp (-k * a) := by
    rw [← Real.exp_add]; congr 1; ring
  have he0 : Real.exp (-k * a) * Real.exp (k * a) = 1 := by
    rw [← Real.exp_add, show -k * a + k * a = 0 by ring, Real.exp_zero]
  rw [he1]
  linear_combination Real.exp (-k * (b - a)) * k *
    (∫ u in (0 : ℝ)..(b - a), Real.exp (k * u) * q (a + u)) * he0

private lemma pure_tissueState_shift [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : DecompressionModel G} (q : PureProfile m) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ q.horizon) (i : Fin m.n) :
    q.tissueState b i =
      tissueCoord (m.rateConst i) (q.tissueState a i)
        (fun u => q.drivingInput (a + u)) (b - a) := by
  rw [pure_tissueState_eq, pure_tissueState_eq, m.tissuePath_apply, m.tissuePath_apply]
  exact tissueCoord_shift ha hab (q.drivingInput_intervalIntegrable.mono_set (by
    rw [Set.uIcc_of_le (ha.trans hab), Set.uIcc_of_le q.hhorizon]
    exact Set.Icc_subset_Icc_right hb))

private lemma tissueState_hold_disp_le [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : DecompressionModel G} (q : PureProfile m) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s)
    (hs : s ≤ q.horizon) (hconst : ∀ u ∈ Set.Icc a s, q.z u = q.z a)
    (hgas : ∀ u ∈ Set.Icc a s, q.g u = m.envelopeSelector (q.z u)) :
    ∑ i : Fin m.n, |q.tissueState s i - q.tissueState a i| ≤ noStopBf m * (s - a) := by
  have hbox := (mem_reachablePressureBox_iff m).mp
    (q.tissueState_mem_reachablePressureBox ⟨ha, has.trans hs⟩)
  let q0 := m.inspiredInert (m.envelopeSelector (q.z a)) (q.z a)
  have hq0_nn : 0 ≤ q0 := m.inspiredInert_nonneg _ (q.hz_range a ⟨ha, has.trans hs⟩).1
  have hq0_le : q0 ≤ qMax m := by
    rw [qMax_def]; exact m.inspiredInert_le (q.hz_range a ⟨ha, has.trans hs⟩).1
      (q.hz_range a ⟨ha, has.trans hs⟩).2
  have hcoord : ∀ i : Fin m.n,
      |q.tissueState s i - q.tissueState a i| ≤ m.rateConst i * (pBar m + qMax m) * (s - a) := by
    intro i
    have hk := m.rateConst_pos i
    have hconst_eq : tissueCoord (m.rateConst i) (q.tissueState a i)
        (fun u => q.drivingInput (a + u)) (s - a) =
        tissueCoord (m.rateConst i) (q.tissueState a i) (fun _ => q0) (s - a) := by
      rw [tissueCoord_val, tissueCoord_val]
      congr 2; refine intervalIntegral.integral_congr fun u hu => ?_
      have hum : a + u ∈ Set.Icc a s := by
        have hu' := Set.uIcc_of_le (sub_nonneg.mpr has) ▸ hu
        exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
      rw [pure_drivingInput_eq, hgas _ hum, hconst _ hum]
    rw [pure_tissueState_shift q ha has hs i, hconst_eq, tissueCoord_const]
    rw [show q0 + (q.tissueState a i - q0) * Real.exp (-m.rateConst i * (s - a)) -
        q.tissueState a i =
        (q0 - q.tissueState a i) * (1 - Real.exp (-m.rateConst i * (s - a))) by ring, abs_mul]
    have h1 : |q0 - q.tissueState a i| ≤ pBar m + qMax m :=
      abs_le.mpr ⟨by linarith [hq0_nn, (hbox i).2, qMax_nonneg m],
        by linarith [hq0_le, (hbox i).1, pBar_nonneg m]⟩
    have hexp : 0 ≤ 1 - Real.exp (-m.rateConst i * (s - a)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hk, has]))
    have h2 : |1 - Real.exp (-m.rateConst i * (s - a))| ≤ m.rateConst i * (s - a) := by
      rw [abs_of_nonneg hexp]; linarith [Real.add_one_le_exp (-m.rateConst i * (s - a))]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (pBar_nonneg m) (qMax_nonneg m))).trans_eq
      (by ring)
  rw [noStopBf_def, mul_assoc, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (hcoord i).trans_eq (mul_assoc _ _ _)

private lemma tissueState_common_transit_contraction [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : DecompressionModel G} (q : PureProfile m)
    {a1 b1 a2 b2 : ℝ} (ha1 : 0 ≤ a1) (hb1 : b1 ≤ q.horizon)
    (ha2 : 0 ≤ a2) (hb2 : b2 ≤ noStopTransitHorizon m)
    (hlen : b1 - a1 = b2 - a2) (h1 : a1 ≤ b1)
    (hmatch : ∀ u ∈ Set.Icc 0 (b1 - a1), q.z (a1 + u) = (noHoldEnvelopeProfile m).z (a2 + u))
    (hgas : ∀ u ∈ Set.Icc a1 b1, q.g u = m.envelopeSelector (q.z u)) :
    ∑ i : Fin m.n, |q.tissueState b1 i - (noHoldEnvelopeProfile m).tissueState b2 i| ≤
      ∑ i : Fin m.n, |q.tissueState a1 i - (noHoldEnvelopeProfile m).tissueState a2 i| := by
  let p0 := noHoldEnvelopeProfile m
  have h2 : a2 ≤ b2 := by linarith
  refine Finset.sum_le_sum fun i _ => ?_
  have hk := m.rateConst_pos i
  have hq_eq : ∫ u in (0 : ℝ)..(b1 - a1), Real.exp (-m.rateConst i * ((b1 - a1) - u)) *
      q.drivingInput (a1 + u) =
      ∫ u in (0 : ℝ)..(b1 - a1), Real.exp (-m.rateConst i * ((b1 - a1) - u)) *
        p0.drivingInput (a2 + u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hum : u ∈ Set.Icc 0 (b1 - a1) := Set.uIcc_of_le (sub_nonneg.mpr h1) ▸ hu
    congr 1
    rw [pure_drivingInput_eq, pure_drivingInput_eq,
      hgas _ ⟨by linarith [hum.1], by linarith [hum.2]⟩,
      noHoldEnvelopeProfile_g_eq m ⟨by linarith [hum.1], by linarith [hum.2]⟩, hmatch u hum]
  rw [pure_tissueState_shift q ha1 h1 hb1 i,
    pure_tissueState_shift p0 ha2 h2 (noHoldEnvelopeProfile_horizon m ▸ hb2) i,
    ← hlen, tissueCoord_val, tissueCoord_val, hq_eq]
  rw [show Real.exp (-m.rateConst i * (b1 - a1)) * q.tissueState a1 i + m.rateConst i *
      (∫ u in (0 : ℝ)..(b1 - a1), Real.exp (-m.rateConst i * ((b1 - a1) - u)) *
        p0.drivingInput (a2 + u)) -
      (Real.exp (-m.rateConst i * (b1 - a1)) * p0.tissueState a2 i + m.rateConst i *
        (∫ u in (0 : ℝ)..(b1 - a1), Real.exp (-m.rateConst i * ((b1 - a1) - u)) *
          p0.drivingInput (a2 + u))) =
      Real.exp (-m.rateConst i * (b1 - a1)) * (q.tissueState a1 i - p0.tissueState a2 i) by ring,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hk, h1]))

private lemma matchedTime_mem [MeasurableSpace G] {m : DecompressionModel G} (q : PureProfile m)
    {s : ℝ} (hs : s ∈ Set.Icc 0 q.horizon) :
    (m.zStart - q.z s) / m.zDotMax ∈ Set.Icc 0 (noStopTransitHorizon m) := by
  have hz_top : q.z s ≤ m.zStart :=
    q.hz_start ▸ q.z_antitoneOn (Set.left_mem_Icc.mpr q.hhorizon) hs hs.1
  have hz_bot : 0 ≤ q.z s := (q.hz_range s hs).1
  rw [noStopTransitHorizon_def]
  exact ⟨div_nonneg (sub_nonneg.mpr hz_top) m.hzDotMax.le,
    div_le_div_of_nonneg_right (by linarith) m.hzDotMax.le⟩

private lemma matchedTime_le_sub [MeasurableSpace G] {m : DecompressionModel G} (q : PureProfile m)
    {s : ℝ} (hs : s ∈ Set.Icc 0 q.horizon) :
    s - (m.zStart - q.z s) / m.zDotMax ≤ q.horizon - noStopTransitHorizon m := by
  have hlip := (q.z_lipschitzOnWith).dist_le_mul s hs q.horizon (Set.right_mem_Icc.mpr q.hhorizon)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le, q.hz_end, sub_zero,
    abs_of_nonneg (q.hz_range s hs).1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hlip
  rw [noStopTransitHorizon_def]
  have hdiv : q.z s / m.zDotMax ≤ q.horizon - s := (div_le_iff₀' m.hzDotMax).mpr hlip
  have hsub : (m.zStart - q.z s) / m.zDotMax = m.zStart / m.zDotMax - q.z s / m.zDotMax := by ring
  linarith

/-- Telescoping difference sum over a finite `(M + 1)`-point sequence. -/
theorem fin_sum_sub_telescope {M : ℕ} (f : Fin (M + 1) → ℝ) :
    ∑ j : Fin M, (f j.succ - f j.castSucc) = f (Fin.last M) - f 0 := by
  let g : ℕ → ℝ := fun k => if hk : k ≤ M then f ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hsum : ∑ j : Fin M, (f j.succ - f j.castSucc) =
      ∑ k ∈ Finset.range M, (g (k + 1) - g k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) M]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g, j.2.le, Nat.succ_le_of_lt j.2]; rfl
  rw [hsum, Finset.sum_range_sub g M]
  simp [g]; rfl

/-- Split an interval integral across a monotone `(M + 1)`-point partition. -/
theorem sum_integral_fin_partition {M : ℕ} {t : Fin (M + 1) → ℝ} (ht_mono : Monotone t)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (t 0) (t (Fin.last M))) :
    ∫ u in t 0..t (Fin.last M), f u = ∑ j : Fin M, ∫ u in t j.castSucc..t j.succ, f u := by
  let tN : ℕ → ℝ := fun k => t ⟨min k M, Nat.lt_succ_of_le (min_le_right k M)⟩
  have ht0 : tN 0 = t 0 := by simp [tN]
  have htM : tN M = t (Fin.last M) := by simp [tN, Fin.last]
  have hsum : ∫ u in tN 0..tN M, f u = ∑ k ∈ Finset.range M, ∫ u in tN k..tN (k + 1), f u := by
    refine (intervalIntegral.sum_integral_adjacent_intervals fun k _ => ?_).symm
    have hlo : t 0 ≤ tN k := ht_mono (Fin.zero_le _)
    have hhi : tN (k + 1) ≤ t (Fin.last M) := ht_mono (Fin.le_last _)
    exact hf.mono_set (by
      rw [Set.uIcc_of_le (ht_mono (Fin.zero_le _)),
        Set.uIcc_of_le (ht_mono (Fin.mk_le_mk.mpr (min_le_min_right M (Nat.le_succ k))))]
      exact Set.Icc_subset_Icc hlo hhi)
  rw [← ht0, ← htM, hsum, ← Fin.sum_univ_eq_sum_range (fun k => ∫ u in tN k..tN (k + 1), f u) M]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [tN, j.2.le, Nat.succ_le_of_lt j.2]; rfl

/-- Depth-matched `ℓ₁` tissue-state comparison between any finite segmented profile `q` using
the minimum-inert envelope gas and the no-hold envelope profile `π₀`:
`‖P_q(s) - P_{π₀}(τ₀(s))‖₁ ≤ B_f * (s - τ₀(s))` (`thm:no-stop`). -/
theorem noStop_l1_state_bound [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : DecompressionModel G} {q : PureProfile m} (hq : IsSegmentedProfile q)
    {s : ℝ} (hs : s ∈ Set.Icc 0 q.horizon) :
    ∑ i : Fin m.n,
      |q.tissueState s i -
        (noHoldEnvelopeProfile m).tissueState ((m.zStart - q.z s) / m.zDotMax) i| ≤
      noStopBf m * (s - (m.zStart - q.z s) / m.zDotMax) := by
  rcases hq with ⟨hq_env, M, t, ht_mono, ht0, htM, hseg⟩
  let p0 := noHoldEnvelopeProfile m
  let tau : ℝ → ℝ := fun u => (m.zStart - q.z u) / m.zDotMax
  have hseg_step : ∀ (j : Fin M) {u : ℝ}, u ∈ Set.Icc (t j.castSucc) (t j.succ) →
      ∑ i : Fin m.n, |q.tissueState (t j.castSucc) i - p0.tissueState (tau (t j.castSucc)) i| ≤
        noStopBf m * (t j.castSucc - tau (t j.castSucc)) →
      ∑ i : Fin m.n, |q.tissueState u i - p0.tissueState (tau u) i| ≤
        noStopBf m * (u - tau u) := fun j {u} hu hbase => by
    have ha_mem : t j.castSucc ∈ Set.Icc 0 q.horizon :=
      ⟨ht0 ▸ ht_mono (Fin.zero_le _), (ht_mono (Fin.le_last _)).trans_eq htM⟩
    have hu_mem : u ∈ Set.Icc 0 q.horizon :=
      ⟨ha_mem.1.trans hu.1, hu.2.trans ((ht_mono (Fin.le_last _)).trans_eq htM)⟩
    rcases (hseg j).1 with hhold | htrans
    · have hconst : ∀ v ∈ Set.Icc (t j.castSucc) u, q.z v = q.z (t j.castSucc) := fun v hv =>
        hhold v ⟨hv.1, hv.2.trans hu.2⟩
      have htau_eq : tau u = tau (t j.castSucc) := by
        dsimp only [tau]; rw [hhold u hu]
      rw [htau_eq]
      have htri : ∑ i : Fin m.n, |q.tissueState u i - p0.tissueState (tau (t j.castSucc)) i| ≤
          ∑ i : Fin m.n, |q.tissueState u i - q.tissueState (t j.castSucc) i| +
          ∑ i : Fin m.n, |q.tissueState (t j.castSucc) i -
            p0.tissueState (tau (t j.castSucc)) i| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
      have hdisp := tissueState_hold_disp_le q ha_mem.1 hu.1 hu_mem.2 hconst
        fun v hv => hq_env v ⟨ha_mem.1.trans hv.1, hv.2.trans hu_mem.2⟩
      linarith
    · have hmatch : ∀ v ∈ Set.Icc 0 (u - t j.castSucc),
          q.z (t j.castSucc + v) = p0.z (tau (t j.castSucc) + v) := fun v hv => by
        have hvm : t j.castSucc + v ∈ Set.Icc (t j.castSucc) (t j.succ) :=
          ⟨by linarith [hv.1], by linarith [hv.2, hu.2]⟩
        rw [htrans _ hvm, noHoldEnvelopeProfile_z]
        dsimp only [tau]
        have heq : m.zDotMax * ((m.zStart - q.z (t j.castSucc)) / m.zDotMax + v) =
            m.zStart - q.z (t j.castSucc) + m.zDotMax * v := by
          rw [mul_add, mul_div_cancel₀ _ m.hzDotMax.ne']
        linarith
      have htau_eq : tau u = tau (t j.castSucc) + (u - t j.castSucc) := by
        dsimp only [tau]; rw [htrans u hu]
        field_simp [m.hzDotMax.ne']; ring
      have hcon := tissueState_common_transit_contraction q ha_mem.1 hu_mem.2
        (matchedTime_mem q ha_mem).1 (b2 := tau u) (matchedTime_mem q hu_mem).2
        (by dsimp only [tau] at htau_eq ⊢; linarith) hu.1 hmatch fun v hv =>
          hq_env v ⟨ha_mem.1.trans hv.1, hv.2.trans hu_mem.2⟩
      have htime : u - tau u = t j.castSucc - tau (t j.castSucc) := by linarith
      rw [htime]; exact hcon.trans hbase
  have hnode : ∀ k (hk : k ≤ M),
      ∑ i : Fin m.n, |q.tissueState (t ⟨k, Nat.lt_succ_of_le hk⟩) i -
        p0.tissueState (tau (t ⟨k, Nat.lt_succ_of_le hk⟩)) i| ≤
      noStopBf m * (t ⟨k, Nat.lt_succ_of_le hk⟩ - tau (t ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k; induction k with
    | zero =>
        intro _
        have h0 : t ⟨0, Nat.succ_pos M⟩ = 0 := ht0
        have htau0 : tau 0 = 0 := by dsimp only [tau]; rw [q.hz_start, sub_self, zero_div]
        simp only [h0, htau0, sub_zero, mul_zero]
        exact le_of_eq (Finset.sum_eq_zero fun i _ => by
          rw [pure_tissueState_eq, pure_tissueState_eq, m.tissuePath_zero, m.tissuePath_zero,
            sub_self, abs_zero])
    | succ k ih =>
        intro hk
        exact hseg_step ⟨k, hk⟩ ⟨ht_mono (Fin.mk_le_mk.mpr (Nat.le_succ k)), le_rfl⟩
          (ih (Nat.le_of_lt hk))
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · rw [← htM]; exact hnode M le_rfl
  · obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht0.symm ▸ hs.1) (htM.symm ▸ hs_lt)
    exact hseg_step j ⟨hj_lo, hj_hi.le⟩ (hnode j.1 j.2.le)

/-- Terminal `ℓ₁` state difference bound at `s = q.horizon` (`thm:no-stop`). -/
theorem noStop_l1_terminal_bound [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : DecompressionModel G} {q : PureProfile m} (hq : IsSegmentedProfile q) :
    ∑ i : Fin m.n,
      |q.tissueState q.horizon i -
        (noHoldEnvelopeProfile m).tissueState (noStopTransitHorizon m) i| ≤
      noStopBf m * (q.horizon - noStopTransitHorizon m) := by
  have h := noStop_l1_state_bound hq (Set.right_mem_Icc.mpr q.hhorizon)
  rwa [q.hz_end, sub_zero, ← noStopTransitHorizon_def] at h

private lemma intervalIntegral_shift_zero (f : ℝ → ℝ) (a b : ℝ) :
    ∫ u in a..b, f u = ∫ v in (0 : ℝ)..(b - a), f (a + v) := by
  have hc := intervalIntegral.integral_comp_add_right (a := 0) (b := b - a) f a
  rw [zero_add, sub_add_cancel] at hc
  simpa only [add_comm _ a] using hc.symm

private lemma intervalIntegrable_shift_zero {f : ℝ → ℝ} {a b T : ℝ}
    (hf : IntervalIntegrable f volume 0 T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable (fun v => f (a + v)) volume 0 (b - a) := by
  have hsub : Set.uIcc a b ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc ha hb
  simpa only [sub_self, add_sub_cancel_left, add_comm _ a] using
    (hf.mono_set hsub).comp_add_right a

/-- Explicit no-stop risk bound `R(π₀) - R(q) ≤ B * H` for every finite segmented profile `q`
with dwell time `H = q.horizon - Θ` (`eq:no-stop-risk-bound`). -/
theorem noStop_risk_bound [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : DecompressionModel G} {q : PureProfile m} (hq : IsSegmentedProfile q)
    {Lr Lpsi : ℝ} (hLr_nn : 0 ≤ Lr) (hLpsi_nn : 0 ≤ Lpsi)
    (hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|)
    (hLpsi : ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|) :
    (noHoldEnvelopeProfile m).totalRisk - q.totalRisk ≤
      noStopB m Lr Lpsi * (q.horizon - noStopTransitHorizon m) := by
  let p0 := noHoldEnvelopeProfile m
  let H := q.horizon - noStopTransitHorizon m
  have hterm : m.psi (p0.tissueState (noStopTransitHorizon m)) - m.psi (q.tissueState q.horizon) ≤
      Lpsi * noStopBf m * H := by
    have hlip := hLpsi _ (p0.tissueState_mem_reachablePressureBox
        (Set.right_mem_Icc.mpr p0.hhorizon))
      _ (q.tissueState_mem_reachablePressureBox (Set.right_mem_Icc.mpr q.hhorizon))
    rw [noHoldEnvelopeProfile_horizon] at hlip
    have hsym :
        ∑ i : Fin m.n, |p0.tissueState (noStopTransitHorizon m) i - q.tissueState q.horizon i| =
        ∑ i : Fin m.n, |q.tissueState q.horizon i - p0.tissueState (noStopTransitHorizon m) i| :=
      Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
    rw [hsym] at hlip
    exact (le_abs_self _).trans (hlip.trans ((mul_le_mul_of_nonneg_left
      (noStop_l1_terminal_bound hq) hLpsi_nn).trans_eq (by ring)))
  have hrun :
      (∫ t in (0 : ℝ)..noStopTransitHorizon m, m.runningPenalty (p0.z t) (p0.tissueState t)) -
      (∫ t in (0 : ℝ)..q.horizon, m.runningPenalty (q.z t) (q.tissueState t)) ≤
      Lr * noStopBf m * H * noStopTransitHorizon m := by
    obtain ⟨hq_env, M, t, ht_mono, ht0, htM, hseg⟩ := id hq
    let tau : Fin (M + 1) → ℝ := fun k => (m.zStart - q.z (t k)) / m.zDotMax
    have ht_mem : ∀ k : Fin (M + 1), t k ∈ Set.Icc 0 q.horizon := fun k =>
      ⟨ht0 ▸ ht_mono (Fin.zero_le k), (ht_mono (Fin.le_last k)).trans_eq htM⟩
    have htau_mono : Monotone tau := fun k₁ k₂ hk =>
      div_le_div_of_nonneg_right (sub_le_sub_left
        (q.z_antitoneOn (ht_mem k₁) (ht_mem k₂) (ht_mono hk)) _) m.hzDotMax.le
    have htau0 : tau 0 = 0 := by dsimp only [tau]; rw [ht0, q.hz_start, sub_self, zero_div]
    have htauM : tau (Fin.last M) = noStopTransitHorizon m := by
      dsimp only [tau]; rw [htM, q.hz_end, sub_zero, noStopTransitHorizon_def]
    have hsplit_q : ∫ u in (0 : ℝ)..q.horizon, m.runningPenalty (q.z u) (q.tissueState u) =
        ∑ j : Fin M, ∫ u in t j.castSucc..t j.succ, m.runningPenalty (q.z u) (q.tissueState u) := by
      have h1 : ∫ u in (0 : ℝ)..q.horizon, m.runningPenalty (q.z u) (q.tissueState u) =
          ∫ u in t 0..t (Fin.last M), m.runningPenalty (q.z u) (q.tissueState u) := by
        rw [ht0, htM]
      rw [h1]
      exact sum_integral_fin_partition ht_mono
        (by rw [ht0, htM]; exact q.runningPenalty_intervalIntegrable)
    have hsplit_p0 : ∫ u in (0 : ℝ)..noStopTransitHorizon m,
        m.runningPenalty (p0.z u) (p0.tissueState u) =
        ∑ j : Fin M, ∫ u in tau j.castSucc..tau j.succ,
          m.runningPenalty (p0.z u) (p0.tissueState u) := by
      have h1 : ∫ u in (0 : ℝ)..noStopTransitHorizon m,
          m.runningPenalty (p0.z u) (p0.tissueState u) =
          ∫ u in tau 0..tau (Fin.last M), m.runningPenalty (p0.z u) (p0.tissueState u) := by
        rw [htau0, htauM]
      rw [h1]
      exact sum_integral_fin_partition htau_mono
        (by rw [htau0, htauM, ← noHoldEnvelopeProfile_horizon m]
            exact p0.runningPenalty_intervalIntegrable)
    rw [hsplit_p0, hsplit_q, ← Finset.sum_sub_distrib]
    have hseg_diff : ∀ j : Fin M,
        ((∫ u in tau j.castSucc..tau j.succ, m.runningPenalty (p0.z u) (p0.tissueState u)) -
          ∫ u in t j.castSucc..t j.succ, m.runningPenalty (q.z u) (q.tissueState u)) ≤
          Lr * noStopBf m * H * (tau j.succ - tau j.castSucc) := fun j => by
      rcases (hseg j).1 with hhold | htrans
      · have htau_eq : tau j.succ = tau j.castSucc := by
          dsimp only [tau]; rw [hhold (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩]
        rw [htau_eq, intervalIntegral.integral_same, sub_self, mul_zero, zero_sub]
        exact neg_nonpos.mpr (intervalIntegral.integral_nonneg (ht_mono (Fin.castSucc_le_succ j))
          fun u _ => m.runningPenalty_nonneg _ _)
      · let h := t j.succ - t j.castSucc
        have hh_nn : 0 ≤ h := sub_nonneg.mpr (ht_mono (Fin.castSucc_le_succ j))
        have htau_eq : tau j.succ - tau j.castSucc = h := by
          dsimp only [tau]
          rw [htrans (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩]
          field_simp [m.hzDotMax.ne']; ring
        have hi1 := intervalIntegrable_shift_zero
          (noHoldEnvelopeProfile_horizon m ▸ p0.runningPenalty_intervalIntegrable)
          (matchedTime_mem q (ht_mem _)).1 (htau_mono (Fin.castSucc_le_succ j))
          (matchedTime_mem q (ht_mem _)).2
        have hi2 := intervalIntegrable_shift_zero q.runningPenalty_intervalIntegrable
          (ht_mem _).1 (ht_mono (Fin.castSucc_le_succ j)) (ht_mem _).2
        rw [htau_eq] at hi1
        rw [intervalIntegral_shift_zero _ (tau j.castSucc) (tau j.succ), htau_eq,
          intervalIntegral_shift_zero _ (t j.castSucc) (t j.succ),
          ← intervalIntegral.integral_sub hi1 hi2]
        refine (intervalIntegral.integral_mono_on hh_nn (hi1.sub hi2)
          (intervalIntegrable_const : IntervalIntegrable
            (fun _ => Lr * noStopBf m * H) volume 0 h) fun v hv => ?_).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring)
        have hvm_q : t j.castSucc + v ∈ Set.Icc 0 q.horizon :=
          ⟨(ht_mem j.castSucc).1.trans (by linarith [hv.1]),
           (by linarith [hv.2] : t j.castSucc + v ≤ t j.succ).trans (ht_mem j.succ).2⟩
        have hvm_p0 : tau j.castSucc + v ∈ Set.Icc 0 (noStopTransitHorizon m) :=
          ⟨(matchedTime_mem q (ht_mem j.castSucc)).1.trans (by linarith [hv.1]),
           (by linarith [hv.2, htau_eq] : tau j.castSucc + v ≤ tau j.succ).trans
             (matchedTime_mem q (ht_mem j.succ)).2⟩
        have hz_eq : p0.z (tau j.castSucc + v) = q.z (t j.castSucc + v) := by
          rw [noHoldEnvelopeProfile_z, htrans _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
          dsimp only [tau]
          have hm : m.zDotMax * ((m.zStart - q.z (t j.castSucc)) / m.zDotMax + v) =
              m.zStart - q.z (t j.castSucc) + m.zDotMax * v := by
            rw [mul_add, mul_div_cancel₀ _ m.hzDotMax.ne']
          linarith
        have htau_v : (m.zStart - q.z (t j.castSucc + v)) / m.zDotMax = tau j.castSucc + v := by
          dsimp only [tau]; rw [htrans _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
          field_simp [m.hzDotMax.ne']; ring
        have hlip := hLr (q.z (t j.castSucc + v)) (q.hz_range _ hvm_q)
          _ (p0.tissueState_mem_reachablePressureBox (noHoldEnvelopeProfile_horizon m ▸ hvm_p0))
          _ (q.tissueState_mem_reachablePressureBox hvm_q)
        have hst := noStop_l1_state_bound hq hvm_q
        rw [htau_v] at hst
        have hsym : ∑ i : Fin m.n, |p0.tissueState (tau j.castSucc + v) i -
            q.tissueState (t j.castSucc + v) i| =
            ∑ i : Fin m.n, |q.tissueState (t j.castSucc + v) i -
              p0.tissueState (tau j.castSucc + v) i| :=
          Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
        rw [hz_eq]; refine (le_abs_self _).trans (hlip.trans ?_)
        rw [hsym]
        have htim := matchedTime_le_sub q hvm_q
        rw [htau_v] at htim
        exact (mul_le_mul_of_nonneg_left (hst.trans (mul_le_mul_of_nonneg_left htim
          (noStopBf_nonneg m))) hLr_nn).trans_eq (by dsimp only [H]; ring)
    refine (Finset.sum_le_sum fun j _ => hseg_diff j).trans_eq ?_
    rw [← Finset.mul_sum, fin_sum_sub_telescope tau, htauM, htau0, sub_zero]
  rw [pure_totalRisk_eq, pure_totalRisk_eq, noHoldEnvelopeProfile_horizon, noStopB_def]
  linarith

/-- Explicit no-stop scalarized cost bound `(1 - λ * B) * H ≤ J_λ(q) - J_λ(π₀)` for every finite
segmented profile `q` with dwell time `H = q.horizon - Θ` (`eq:no-stop-cost-bound`). -/
theorem noStop_cost_bound [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : DecompressionModel G} {q : PureProfile m} (hq : IsSegmentedProfile q)
    {lam Lr Lpsi : ℝ} (hlam : 0 ≤ lam) (hLr_nn : 0 ≤ Lr) (hLpsi_nn : 0 ≤ Lpsi)
    (hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|)
    (hLpsi : ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|) :
    (1 - lam * noStopB m Lr Lpsi) * (q.horizon - noStopTransitHorizon m) ≤
      q.scalarCost lam - (noHoldEnvelopeProfile m).scalarCost lam := by
  have hrisk := noStop_risk_bound hq hLr_nn hLpsi_nn hLr hLpsi
  have hmul := mul_le_mul_of_nonneg_left hrisk hlam
  rw [pure_scalarCost_eq, pure_scalarCost_eq, noHoldEnvelopeProfile_horizon]
  linarith

/-- If `B = 0` or `λ ≤ 1 / B` (with `0 ≤ λ`), the no-hold minimum-inert envelope profile `π₀` is
globally optimal for `(P_λ)` (`thm:no-stop`). -/
theorem noHoldEnvelopeProfile_isScalarOptimal [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : DecompressionModel G} {lam Lr Lpsi : ℝ}
    (hlam : 0 ≤ lam) (hLr_nn : 0 ≤ Lr) (hLpsi_nn : 0 ≤ Lpsi)
    (hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|)
    (hLpsi : ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    (hB : noStopB m Lr Lpsi = 0 ∨ lam ≤ 1 / noStopB m Lr Lpsi) :
    IsScalarOptimal lam (noHoldEnvelopeProfile m) := by
  rw [isScalarOptimal_iff]
  intro p
  have h1B : 0 ≤ 1 - lam * noStopB m Lr Lpsi := by
    rcases hB with h0 | hle
    · rw [h0, mul_zero, sub_zero]; exact zero_le_one
    · have hB_nn := noStopB_nonneg m hLr_nn hLpsi_nn
      rcases hB_nn.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, sub_zero]; exact zero_le_one
      · linarith [(le_div_iff₀ hpos).mp hle]
  by_contra hlt
  push Not at hlt
  let δ := ((noHoldEnvelopeProfile m).scalarCost lam - p.scalarCost lam) / (2 * (lam + 1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨q, hq_seg, hq_hor, hq_risk⟩ := exists_segmented_near_pure p hδ
  have hcost_q := noStop_cost_bound hq_seg hlam hLr_nn hLpsi_nn hLr hLpsi
  have hH_nn : 0 ≤ q.horizon - noStopTransitHorizon m := sub_nonneg.mpr q.horizon_ge_transit
  have hq_ge : (noHoldEnvelopeProfile m).scalarCost lam ≤ q.scalarCost lam := by
    linarith [mul_nonneg h1B hH_nn]
  have hq_lt : q.scalarCost lam < (noHoldEnvelopeProfile m).scalarCost lam := by
    rw [pure_scalarCost_eq, pure_scalarCost_eq, hq_hor]
    have hlam_eps :
        lam * δ ≤ ((noHoldEnvelopeProfile m).scalarCost lam - p.scalarCost lam) / 2 := by
      have hd : 0 < 2 * (lam + 1) := by positivity
      calc
        lam * δ ≤ (lam + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ((noHoldEnvelopeProfile m).scalarCost lam - p.scalarCost lam) / 2 := by
          dsimp only [δ]; field_simp
    have hmul_r : lam * q.totalRisk ≤ lam * p.totalRisk + lam * δ := by
      nlinarith [mul_le_mul_of_nonneg_left hq_risk hlam]
    rw [pure_scalarCost_eq, pure_scalarCost_eq] at hlt hlam_eps
    linarith
  linarith

/-- If `B = 0` or `0 < B ∧ λ < 1 / B` (with `0 ≤ λ`), every globally optimal profile `p` for
`(P_λ)` has minimum possible terminal time `Θ = z_start / ż_max` and therefore ascends at the
rate cap `-ż_max` almost everywhere on `[0, p.horizon]` (`thm:no-stop`). -/
theorem optimal_horizon_eq_noStop_of_lt [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : DecompressionModel G} {lam Lr Lpsi : ℝ}
    (hlam : 0 ≤ lam) (hLr_nn : 0 ≤ Lr) (hLpsi_nn : 0 ≤ Lpsi)
    (hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|)
    (hLpsi : ∀ P ∈ reachablePressureBox m, ∀ Q ∈ reachablePressureBox m,
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    (hB : noStopB m Lr Lpsi = 0 ∨ (0 < noStopB m Lr Lpsi ∧ lam < 1 / noStopB m Lr Lpsi))
    {p : PureProfile m} (hp : IsScalarOptimal lam p) :
    p.horizon = noStopTransitHorizon m ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon), deriv p.z t = -m.zDotMax := by
  have := Fintype.ofFinite G
  have h1B : 0 < 1 - lam * noStopB m Lr Lpsi := by
    rcases hB with h0 | ⟨hpos, hlt⟩
    · rw [h0, mul_zero, sub_zero]; exact zero_lt_one
    · linarith [(lt_div_iff₀ hpos).mp hlt]
  have hH_le : p.horizon - noStopTransitHorizon m ≤ 0 := by
    by_contra hH_pos
    push Not at hH_pos
    let gap := (1 - lam * noStopB m Lr Lpsi) * (p.horizon - noStopTransitHorizon m)
    have hgap : 0 < gap := mul_pos h1B hH_pos
    let δ := gap / (2 * (lam + 1))
    have hδ : 0 < δ := div_pos hgap (by positivity)
    obtain ⟨q, hq_seg, hq_hor, hq_risk⟩ := exists_segmented_near_pure p hδ
    have hcost_q := noStop_cost_bound hq_seg hlam hLr_nn hLpsi_nn hLr hLpsi
    have hp_le : p.scalarCost lam ≤ (noHoldEnvelopeProfile m).scalarCost lam :=
      (isScalarOptimal_iff.mp hp) (noHoldEnvelopeProfile m)
    have hq_le : q.scalarCost lam ≤ p.scalarCost lam + lam * δ := by
      rw [pure_scalarCost_eq, pure_scalarCost_eq, hq_hor]
      nlinarith [mul_le_mul_of_nonneg_left hq_risk hlam]
    have hlam_eps : lam * δ < gap := by
      calc
        lam * δ ≤ (lam + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = gap / 2 := by dsimp only [δ]; field_simp
        _ < gap := half_lt_self hgap
    rw [hq_hor] at hcost_q
    linarith
  have hhor : p.horizon = noStopTransitHorizon m :=
    le_antisymm (sub_nonpos.mp hH_le) p.horizon_ge_transit
  refine ⟨hhor, ?_⟩
  have hint_deriv :
      IntervalIntegrable (fun s => deriv p.z s - (-m.zDotMax)) volume 0 p.horizon := by
    refine intervalIntegrable_iff.mpr <| Set.uIoc_of_le p.hhorizon ▸ MeasureTheory.Integrable.mono'
      (integrableOn_const (C := 2 * m.zDotMax) (by simp))
      (((measurable_deriv p.z).sub measurable_const).aestronglyMeasurable)
      ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self p.hz_rate).mono fun s hs => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hs.2.1, m.hzDotMax], by linarith [hs.2.2, m.hzDotMax]⟩)
  have hint_pz : IntervalIntegrable (deriv p.z) volume 0 p.horizon := by
    simpa only [sub_add_cancel] using hint_deriv.add (intervalIntegrable_const (c := -m.zDotMax))
  have hint_eq0 : ∫ s in Set.Icc 0 p.horizon, (deriv p.z s - (-m.zDotMax)) = 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le p.hhorizon,
      intervalIntegral.integral_sub hint_pz intervalIntegrable_const]
    have hftc : ∫ s in (0 : ℝ)..p.horizon, deriv p.z s = p.z p.horizon - p.z 0 :=
      p.hz_ac.integral_eq_sub_of_ae_hasDerivAt (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.hz_rate] with s hs hm
        exact (hs (Set.uIcc_of_le p.hhorizon ▸ Set.uIoc_subset_uIcc hm)).1)
    rw [hftc, p.hz_end, p.hz_start, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      hhor, noStopTransitHorizon_def]
    field_simp [m.hzDotMax.ne']; ring
  have hnonneg : ∀ᵐ s ∂volume.restrict (Set.Icc 0 p.horizon), 0 ≤ deriv p.z s - (-m.zDotMax) :=
    p.hz_rate.mono fun s hs => sub_nonneg.mpr hs.2.1
  have hint_on : IntegrableOn (fun s => deriv p.z s - (-m.zDotMax)) (Set.Icc 0 p.horizon) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le p.hhorizon).mp hint_deriv
  exact ((integral_eq_zero_iff_of_nonneg_ae hnonneg hint_on).mp hint_eq0).mono fun s hs =>
    sub_eq_zero.mp hs


end
end Papers.arxiv_2510_17551
end
