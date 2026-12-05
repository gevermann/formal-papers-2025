module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songita Das and Gourab Ghatak, "Analysis of Age-Energy Trade-off in IoT Networks Using Stochastic
Geometry", arXiv:2501.10743 (v1), https://arxiv.org/abs/2501.10743. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_10743.JointSuccessBounds

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Conditional-Law Bridge from `FadingDiskState` to Theorems 1–3 (`arXiv:2501.10743v1`)

This module bridges the abstract `FadingDiskState`-level Joint Success Probability definitions
(`jointSuccessProbLower`, `jointSuccessProbLowerCaseC`, `jointSuccessProbUpper`) directly to the
analytical Poisson-mixture order-statistic series (`repairedJspLowerCaseB`, `repairedJspLowerCaseC`,
`repairedJspUpper`):

1. **Product-Space Fading Expectations (`prod_diskSample_exp_lowerSuccessSet`,
   `prod_diskSample_exp_upperSuccessSet`, `prod_diskSample_exp_caseCSuccessSet`)**:
   Equates the `(diskSampleMeasure s₁ R k).prod (Measure.pi fun _ ↦ expMeasure 1)` probabilities
   of the joint success events (using tie-free nearest-transmitter selection `minDistIdx`) to the
   conditional order-statistic integrals of Theorems 1–3.
2. **Conditional Law Bridge (`jointSuccessProbLower_eq_repairedJspLowerCaseB`,
   `jointSuccessProbLowerCaseC_eq_repairedJspLowerCaseC`,
   `jointSuccessProbUpper_eq_repairedJspUpper`)**:
   For any probability space `(Ω, P)` and random state `state : Ω → FadingDiskState` whose disk
   count follows `poissonMeasure (diskMeanNNReal p.lam p.radius)` and whose conditional law given
   `count = k ≥ 2` is `(diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ ↦ expMeasure 1)`,
   the lower, Case C, and upper JSPs coincide identically with `repairedJspLowerCaseB`,
   `repairedJspLowerCaseC`, and `repairedJspUpper`.

3. **Actual Linear-EH + Exact-SIR Bridge (`actualSuccessSet`, `condFadingProbActual`,
   `prod_diskSample_exp_actualSuccessSet`, `jointSuccessProb_eq_tsum_diskSampleMeasure`,
   `continuousAt_condFadingProbActual_slotFraction`)**:
   Equates the exact Joint Success Probability `jointSuccessProb` to its Poisson-mixture
   series over $k \ge 2$ and proves continuity of `condFadingProbActual (p.withSlotFraction ·)`
   on $(0, 1)$ by null-boundary dominated convergence.

See `Papers/arxiv_2501_10743/PlanarNetworkBridge.lean` for the concrete whole-$\mathbb{R}^2$
homogeneous Poisson point process plus i.i.d. $\mathrm{Exp}(1)$ Rayleigh fading sample space
(`PlanarNetworkOmega`), almost-sure sandwich theorems, and standing-hypothesis non-vacuity
witnesses on `defaultNetworkParams`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_10743

open Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Tie-Free Minimum-Distance Index and Product-Space Fading Expectations -/

private lemma uniformDiskMeasure_sphere_zero {R : ℝ} (hR : 0 < R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    uniformDiskMeasure s₁ R (Metric.sphere s₁ r) = 0 := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ R) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hR
  rcases le_or_gt r 0 with hr0 | hr_pos
  · rcases lt_or_eq_of_le hr0 with hr_neg | rfl
    · rw [Metric.sphere_eq_empty_of_neg hr_neg, measure_empty]
    · rw [Metric.sphere_zero, uniformDiskMeasure_singleton_center]
  · by_cases hrR : r ≤ R
    · have hreal_zero : (uniformDiskMeasure s₁ R).real (Metric.sphere s₁ r) = 0 := by
        refine le_antisymm ?_ measureReal_nonneg
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        let δ : ℝ := min (r / 2) (ε * R ^ 2 / (4 * r))
        have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by positivity)
        have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
        have hsub : Metric.sphere s₁ r ⊆ annulusSet s₁ (r - δ) r := by
          intro x hx
          rw [Metric.mem_sphere, dist_comm] at hx
          rw [annulusSet_def, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_closedBall,
            dist_comm, hx]
          exact ⟨le_rfl, not_le.mpr (by linarith)⟩
        have hle := measureReal_mono (μ := uniformDiskMeasure s₁ R) hsub
        rw [uniformDiskMeasure_annulusSet hR (by linarith) (by linarith) hrR s₁] at hle
        have hsq : r ^ 2 - (r - δ) ^ 2 = δ * (2 * r - δ) := by ring
        have hbound : δ * (2 * r - δ) ≤ ε * R ^ 2 / 2 := by
          have h1 : δ ≤ ε * R ^ 2 / (4 * r) := min_le_right _ _
          have h2 : 2 * r - δ ≤ 2 * r := by linarith
          calc δ * (2 * r - δ) ≤ (ε * R ^ 2 / (4 * r)) * (2 * r) :=
                mul_le_mul h1 h2 (by linarith) (by positivity)
            _ = ε * R ^ 2 / 2 := by
                have hrne : r ≠ 0 := hr_pos.ne'
                field_simp
                ring
        have hdiv : (r ^ 2 - (r - δ) ^ 2) / R ^ 2 ≤ ε := by
          rw [hsq]
          calc δ * (2 * r - δ) / R ^ 2 ≤ (ε * R ^ 2 / 2) / R ^ 2 :=
                div_le_div_of_nonneg_right hbound (sq_nonneg R)
            _ = ε / 2 := by
                have hRne : R ≠ 0 := hR.ne'
                field_simp
            _ ≤ ε := by linarith
        exact hle.trans hdiv
      rwa [← measureReal_eq_zero_iff]
    · push Not at hrR
      have hsub : Metric.sphere s₁ r ⊆ (diskSet s₁ R)ᶜ := by
        intro x hx
        rw [Metric.mem_sphere, dist_comm] at hx
        rw [Set.mem_compl_iff, diskSet_def, Metric.mem_closedBall, dist_comm, hx]
        exact not_le.mpr hrR
      have h0 : uniformDiskMeasure s₁ R (diskSet s₁ R)ᶜ = 0 := by
        rw [uniformDiskMeasure_eq_smul_closedBall hR s₁, smul_apply, smul_eq_mul,
          Measure.restrict_apply (measurableSet_diskSet s₁ R).compl,
          Set.compl_inter_self, measure_empty, mul_zero]
      exact measure_mono_null hsub h0

/-- Under `diskSampleMeasure s₁ R k` with `0 < R`, the transmitter distances to `s₁` are
almost surely pairwise distinct. -/
theorem ae_pairwise_dist_ne_diskSampleMeasure {R : ℝ} (hR : 0 < R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ∀ᵐ x ∂diskSampleMeasure s₁ R k,
      Pairwise (fun i j : Fin k ↦ dist s₁ (x i) ≠ dist s₁ (x j)) := by
  let μ := uniformDiskMeasure s₁ R
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformDiskMeasure s₁ hR
  let _ : IsProbabilityMeasure (diskSampleMeasure s₁ R k) :=
    isProbabilityMeasure_diskSampleMeasure hR s₁ k
  have hind : iIndepFun (fun i (x : Fin k → EuclideanSpace ℝ (Fin 2)) ↦ x i)
      (diskSampleMeasure s₁ R k) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hpair : ∀ i j : Fin k, i ≠ j →
      ∀ᵐ x ∂diskSampleMeasure s₁ R k, dist s₁ (x i) ≠ dist s₁ (x j) := by
    intro i j hij
    have hl : HasLaw (fun x : Fin k → EuclideanSpace ℝ (Fin 2) ↦ (x i, x j)) (μ.prod μ)
        (diskSampleMeasure s₁ R k) :=
      (indepFun_iff_hasLaw_prodMk_prod
        (measurePreserving_eval (fun _ : Fin k ↦ μ) i).hasLaw
        (measurePreserving_eval (fun _ : Fin k ↦ μ) j).hasLaw).mp (hind.indepFun hij)
    let Sdiag : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      {p | dist s₁ p.1 = dist s₁ p.2}
    have hm : MeasurableSet Sdiag :=
      measurableSet_eq_fun ((continuous_const.dist continuous_id).measurable.comp measurable_fst)
        ((continuous_const.dist continuous_id).measurable.comp measurable_snd)
    have hdiag : (μ.prod μ) Sdiag = 0 := by
      rw [Measure.prod_apply hm]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hm) |>.mpr ?_
      filter_upwards with p₁
      have hpre : Prod.mk p₁ ⁻¹' Sdiag = Metric.sphere s₁ (dist s₁ p₁) := by
        ext p₂
        change dist s₁ p₁ = dist s₁ p₂ ↔ dist p₂ s₁ = dist s₁ p₁
        rw [dist_comm s₁ p₂, eq_comm]
      rw [hpre]
      exact uniformDiskMeasure_sphere_zero hR s₁ (dist s₁ p₁)
    rw [← hl.map_eq,
      Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hm] at hdiag
    rw [ae_iff]
    simpa [Sdiag, Set.preimage] using hdiag
  have hae : ∀ᵐ x ∂diskSampleMeasure s₁ R k, ∀ i j : Fin k,
      i ≠ j → dist s₁ (x i) ≠ dist s₁ (x j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · subst hij
      exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne rfl)
    · exact Filter.Eventually.mono (hpair i j hij) fun _ h _ ↦ h
  exact hae

/-- Under `diskSampleMeasure s₁ R k` with `0 < R`, every transmitter almost surely satisfies
`0 < dist s₁ (x i) ∧ dist s₁ (x i) ≤ R`. -/
theorem ae_pos_and_le_diskSampleMeasure {R : ℝ} (hR : 0 < R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ∀ᵐ x ∂diskSampleMeasure s₁ R k, ∀ i : Fin k,
      0 < dist s₁ (x i) ∧ dist s₁ (x i) ≤ R := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ R) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hR
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin k ↦ uniformDiskMeasure s₁ R) i
    ).quasiMeasurePreserving.ae (ae_pos_and_le_uniformDiskMeasure hR s₁)

/-- Under `diskSampleMeasure s₁ R k` with `0 < R` and `0 < k`, the nearest transmitter distance
`nearestOfVec s₁ hk x` is almost surely strictly positive. -/
theorem ae_pos_nearestOfVec_diskSampleMeasure {R : ℝ} (hR : 0 < R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ x ∂diskSampleMeasure s₁ R k, 0 < nearestOfVec s₁ hk x := by
  filter_upwards [ae_pos_and_le_diskSampleMeasure hR s₁ k] with x hx
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) (fun j ↦ dist s₁ (x j))
  rw [nearestOfVec_eq_inf', hi₀]
  exact (hx i₀).1

/-- Deterministic nearest-transmitter index in `Fin k` breaking any distance ties by least
index. -/
def minDistIdx (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) : Fin k := by
  classical
  exact Fin.find (fun i : Fin k ↦ ∀ j : Fin k, dist s₁ (x i) ≤ dist s₁ (x j)) (by
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i : Fin k ↦ dist s₁ (x i))
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
    exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩)

private lemma minDistIdx_spec (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) (j : Fin k) :
    dist s₁ (x (minDistIdx s₁ hk x)) ≤ dist s₁ (x j) := by
  classical
  exact (Fin.find_spec (p := fun i : Fin k ↦ ∀ m : Fin k, dist s₁ (x i) ≤ dist s₁ (x m)) _) j

private lemma measurable_minDistIdx (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k) :
    Measurable (minDistIdx s₁ hk) := by
  classical
  refine measurable_to_countable' fun i ↦ ?_
  have hpre : minDistIdx s₁ hk ⁻¹' {i} =
      (⋂ j : Fin k, {x : Fin k → EuclideanSpace ℝ (Fin 2) | dist s₁ (x i) ≤ dist s₁ (x j)}) ∩
      ⋂ (m : Fin k) (_ : m < i),
        (⋂ j : Fin k, {x : Fin k → EuclideanSpace ℝ (Fin 2) | dist s₁ (x m) ≤ dist s₁ (x j)})ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
    rw [minDistIdx, Fin.find_eq_iff]
    simp only [not_forall, not_le]
  rw [hpre]
  have hm_le : ∀ a b : Fin k, MeasurableSet
      {x : Fin k → EuclideanSpace ℝ (Fin 2) | dist s₁ (x a) ≤ dist s₁ (x b)} := fun a b ↦
    measurableSet_le ((continuous_const.dist continuous_id).measurable.comp (measurable_pi_apply a))
      ((continuous_const.dist continuous_id).measurable.comp (measurable_pi_apply b))
  refine (MeasurableSet.iInter fun j ↦ hm_le i j).inter ?_
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    (MeasurableSet.iInter fun j ↦ hm_le m j).compl

private lemma nearestIdx_eq_minDistIdx (s₁ : EuclideanSpace ℝ (Fin 2)) (s : FadingDiskState)
    {k : ℕ} (hk : 0 < k) (hcount : s.count = k) (hrec : s.receiverPos = s₁)
    {x : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i : Fin k, x i = s.txPositions ⟨i.1, by omega⟩)
    (hpair : Pairwise (fun i j : Fin k ↦ dist s₁ (x i) ≠ dist s₁ (x j))) :
    (⟨(nearestIdx s (by omega)).1, by omega⟩ : Fin k) = minDistIdx s₁ hk x := by
  let i₁ : Fin k := ⟨(nearestIdx s (by omega)).1, by omega⟩
  let i₂ : Fin k := minDistIdx s₁ hk x
  by_contra hne
  have h12 : dist s₁ (x i₁) ≤ dist s₁ (x i₂) := by
    have hs := nearestIdx_spec s (by omega) ⟨i₂.1, by omega⟩
    rw [txDist_def, txDist_def, hrec] at hs
    have hx1 : x i₁ = s.txPositions (nearestIdx s (by omega)) := hx i₁
    have hx2 : x i₂ = s.txPositions ⟨i₂.1, by omega⟩ := hx i₂
    simpa [hx1, hx2] using hs
  have h21 : dist s₁ (x i₂) ≤ dist s₁ (x i₁) := minDistIdx_spec s₁ hk x i₁
  exact hpair hne (le_antisymm h12 h21)

/-- Extract the `Fin k` transmitter position tuple of `state ω` on `{count = k}`. -/
def txVecOfCount {Ω : Type*} (s₁ : EuclideanSpace ℝ (Fin 2))
    (state : Ω → FadingDiskState) (k : ℕ) (ω : Ω) : Fin k → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if h : (state ω).count = k then (state ω).txPositions ⟨i.1, by omega⟩ else s₁

/-- Definitional equation for `txVecOfCount`. -/
lemma txVecOfCount_def {Ω : Type*} (s₁ : EuclideanSpace ℝ (Fin 2))
    (state : Ω → FadingDiskState) (k : ℕ) (ω : Ω) :
    txVecOfCount s₁ state k ω =
      fun i ↦ if h : (state ω).count = k then (state ω).txPositions ⟨i.1, by omega⟩ else s₁ :=
  rfl

/-- Coordinate evaluation of `txVecOfCount`. -/
lemma txVecOfCount_apply {Ω : Type*} (s₁ : EuclideanSpace ℝ (Fin 2))
    (state : Ω → FadingDiskState) (k : ℕ) (ω : Ω) (i : Fin k) :
    txVecOfCount s₁ state k ω i =
      if h : (state ω).count = k then (state ω).txPositions ⟨i.1, by omega⟩ else s₁ :=
  rfl

/-- Extract the `Fin k` fading-gain tuple of `state ω` on `{count = k}`. -/
def gainsVecOfCount {Ω : Type*} (state : Ω → FadingDiskState) (k : ℕ) (ω : Ω) : Fin k → ℝ :=
  fun i ↦ if h : (state ω).count = k then (state ω).fadingGains ⟨i.1, by omega⟩ else 1

/-- Definitional equation for `gainsVecOfCount`. -/
lemma gainsVecOfCount_def {Ω : Type*} (state : Ω → FadingDiskState) (k : ℕ) (ω : Ω) :
    gainsVecOfCount state k ω =
      fun i ↦ if h : (state ω).count = k then (state ω).fadingGains ⟨i.1, by omega⟩ else 1 :=
  rfl

/-- Coordinate evaluation of `gainsVecOfCount`. -/
lemma gainsVecOfCount_apply {Ω : Type*} (state : Ω → FadingDiskState) (k : ℕ) (ω : Ω) (i : Fin k) :
    gainsVecOfCount state k ω i =
      if h : (state ω).count = k then (state ω).fadingGains ⟨i.1, by omega⟩ else 1 :=
  rfl

/-- Product-space success event corresponding to the Theorem 1 spatial-fading lower bound. -/
def lowerSuccessSet (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hk : 0 < k) : Set ((Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ)) :=
  {qg | p.energyThreshold < minHarvestedEnergyRadial p (nearestOfVec s₁ hk qg.1)
      (farthestOfVec s₁ hk qg.1) (qg.2 (minDistIdx s₁ hk qg.1))
      (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i) ∧
    sirThreshold p < minSirRadial (qg.2 (minDistIdx s₁ hk qg.1))
      (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i)}

/-- Product-space success event corresponding to the Theorem 2 spatial-fading upper bound. -/
def upperSuccessSet (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hk : 0 < k) : Set ((Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ)) :=
  {qg | p.energyThreshold < maxHarvestedEnergyRadial p (nearestOfVec s₁ hk qg.1)
      (qg.2 (minDistIdx s₁ hk qg.1))
      (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i) ∧
    sirThreshold p < maxSirRadial p (nearestOfVec s₁ hk qg.1) (farthestOfVec s₁ hk qg.1)
      (qg.2 (minDistIdx s₁ hk qg.1))
      (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i)}

/-- Product-space success event corresponding to the Theorem 3 Case C spatial-fading bound. -/
def caseCSuccessSet (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hk : 0 < k) : Set ((Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ)) :=
  {qg | p.energyThreshold < maxHarvestedEnergyRadial p (nearestOfVec s₁ hk qg.1)
      (qg.2 (minDistIdx s₁ hk qg.1))
      (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i) ∧
    sirThreshold p < minSirRadial (qg.2 (minDistIdx s₁ hk qg.1))
      (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i)}

private lemma measurable_eval_minDistIdx (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k) :
    Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      qg.2 (minDistIdx s₁ hk qg.1)) := by
  classical
  have heq : (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      qg.2 (minDistIdx s₁ hk qg.1)) =
      fun qg ↦ ∑ j : Fin k, if minDistIdx s₁ hk qg.1 = j then qg.2 j else 0 := by
    ext qg
    simp
  rw [heq]
  refine Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_
    ((measurable_pi_apply j).comp measurable_snd) measurable_const
  exact ((measurable_minDistIdx s₁ hk).comp measurable_fst) (measurableSet_singleton j)

private lemma measurable_sum_erase_minDistIdx (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k) :
    Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      ∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i) := by
  classical
  have heq : (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      ∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i) =
      fun qg ↦ ∑ j : Fin k, qg.2 j - qg.2 (minDistIdx s₁ hk qg.1) := by
    ext qg
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rw [heq]
  exact (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd).sub
    (measurable_eval_minDistIdx s₁ hk)

private lemma measurableSet_lowerSuccessSet (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hk : 0 < k) : MeasurableSet (lowerSuccessSet p s₁ k hk) := by
  have hm1 : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      nearestOfVec s₁ hk qg.1) := (measurable_nearestOfVec s₁ hk).comp measurable_fst
  have hm2 : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      farthestOfVec s₁ hk qg.1) := (measurable_farthestOfVec s₁ hk).comp measurable_fst
  have hmg := measurable_eval_minDistIdx s₁ hk
  have hmz := measurable_sum_erase_minDistIdx s₁ hk
  have hmE : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      minHarvestedEnergyRadial p (nearestOfVec s₁ hk qg.1) (farthestOfVec s₁ hk qg.1)
        (qg.2 (minDistIdx s₁ hk qg.1))
        (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i)) := by
    simp_rw [minHarvestedEnergyRadial_def]
    exact measurable_const.mul ((hmg.mul (hm1.pow_const _)).add ((hm2.pow_const _).mul hmz))
  have hmS : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      minSirRadial (qg.2 (minDistIdx s₁ hk qg.1))
        (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i)) := by
    simp_rw [minSirRadial_def]
    exact hmg.div hmz
  exact (measurableSet_lt measurable_const hmE).inter (measurableSet_lt measurable_const hmS)

private lemma measurableSet_upperSuccessSet (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hk : 0 < k) : MeasurableSet (upperSuccessSet p s₁ k hk) := by
  have hm1 : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      nearestOfVec s₁ hk qg.1) := (measurable_nearestOfVec s₁ hk).comp measurable_fst
  have hm2 : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      farthestOfVec s₁ hk qg.1) := (measurable_farthestOfVec s₁ hk).comp measurable_fst
  have hmg := measurable_eval_minDistIdx s₁ hk
  have hmz := measurable_sum_erase_minDistIdx s₁ hk
  have hmE : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      maxHarvestedEnergyRadial p (nearestOfVec s₁ hk qg.1) (qg.2 (minDistIdx s₁ hk qg.1))
        (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i)) := by
    simp_rw [maxHarvestedEnergyRadial_def]
    exact measurable_const.mul ((hmg.mul (hm1.pow_const _)).add ((hm1.pow_const _).mul hmz))
  have hmS : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      maxSirRadial p (nearestOfVec s₁ hk qg.1) (farthestOfVec s₁ hk qg.1)
        (qg.2 (minDistIdx s₁ hk qg.1))
        (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i)) := by
    simp_rw [maxSirRadial_def]
    exact (hmg.mul (hm1.pow_const _)).div ((hm2.pow_const _).mul hmz)
  exact (measurableSet_lt measurable_const hmE).inter (measurableSet_lt measurable_const hmS)

private lemma measurableSet_caseCSuccessSet (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hk : 0 < k) : MeasurableSet (caseCSuccessSet p s₁ k hk) := by
  have hm1 : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      nearestOfVec s₁ hk qg.1) := (measurable_nearestOfVec s₁ hk).comp measurable_fst
  have hmg := measurable_eval_minDistIdx s₁ hk
  have hmz := measurable_sum_erase_minDistIdx s₁ hk
  have hmE : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      maxHarvestedEnergyRadial p (nearestOfVec s₁ hk qg.1) (qg.2 (minDistIdx s₁ hk qg.1))
        (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i)) := by
    simp_rw [maxHarvestedEnergyRadial_def]
    exact measurable_const.mul ((hmg.mul (hm1.pow_const _)).add ((hm1.pow_const _).mul hmz))
  have hmS : Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      minSirRadial (qg.2 (minDistIdx s₁ hk qg.1))
        (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1), qg.2 i)) := by
    simp_rw [minSirRadial_def]
    exact hmg.div hmz
  exact (measurableSet_lt measurable_const hmE).inter (measurableSet_lt measurable_const hmS)

private lemma hasLaw_pair_fading_exp_gamma {k : ℕ} (hk : 2 ≤ k) (i₀ : Fin k) :
    HasLaw (fun g : Fin k → ℝ ↦ (g i₀, ∑ i ∈ Finset.univ.erase i₀, g i))
      ((expMeasure 1).prod (gammaMeasure ((k - 1 : ℕ) : ℝ) 1))
      (Measure.pi fun _ : Fin k ↦ expMeasure 1) := by
  let ν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hind : iIndepFun (fun i (g : Fin k → ℝ) ↦ g i) ν :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw_each : ∀ i : Fin k, HasLaw (fun g : Fin k → ℝ ↦ g i) (expMeasure 1) ν :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ expMeasure 1) i).hasLaw
  have hlaw1 : HasLaw (fun g : Fin k → ℝ ↦ g i₀) (expMeasure 1) ν := hlaw_each i₀
  have hlaw2 : HasLaw (fun g : Fin k → ℝ ↦ ∑ i ∈ Finset.univ.erase i₀, g i)
      (gammaMeasure ((k - 1 : ℕ) : ℝ) 1) ν :=
    hasLaw_interfererSum_gammaMeasure hk i₀ hind hlaw_each
  let S : Finset (Fin k) := {i₀}
  let T : Finset (Fin k) := Finset.univ.erase i₀
  have hST : Disjoint S T := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ _)
  have hindST := hind.indepFun_finset S T hST fun i ↦ measurable_pi_apply i
  have hf : Measurable (fun v : S → ℝ ↦ v ⟨i₀, Finset.mem_singleton_self i₀⟩) :=
    measurable_pi_apply _
  have hg : Measurable (fun w : T → ℝ ↦ ∑ j : T, w j) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hind_comp : IndepFun (fun g : Fin k → ℝ ↦ g i₀)
      (fun g : Fin k → ℝ ↦ ∑ i ∈ T, g i) ν := by
    have hcomp := hindST.comp hf hg
    refine hcomp.congr (Filter.Eventually.of_forall fun g ↦ rfl)
      (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only [Function.comp_def, T]
    exact Finset.sum_coe_sort T (fun i ↦ g i)
  exact (indepFun_iff_hasLaw_prodMk_prod hlaw1 hlaw2).mp hind_comp

private lemma prod_diskSample_exp_eq_integral {R : ℝ} (hR : 0 < R) {k : ℕ}
    (s₁ : EuclideanSpace ℝ (Fin 2)) (B : Set ((Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ)))
    (hB : MeasurableSet B) (φ : (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (hφ_meas : Measurable φ) (hφ_bound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hslice : ∀ x, (Measure.pi fun _ : Fin k ↦ expMeasure 1).real {g | (x, g) ∈ B} = φ x) :
    ((diskSampleMeasure s₁ R k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)).real B =
      ∫ x, φ x ∂diskSampleMeasure s₁ R k := by
  let μ := diskSampleMeasure s₁ R k
  let ν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ expMeasure 1
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ R) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hR
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_diskSampleMeasure hR s₁ k
  let _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let ψ : (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ := fun x ↦ ν {g | (x, g) ∈ B}
  have hprod : (μ.prod ν) B = ∫⁻ x, ψ x ∂μ := Measure.prod_apply hB
  have hhint : Integrable φ μ :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hφ_bound x).1]
        exact (hφ_bound x).2)
  have hψ_eq : ∀ x, ψ x = ENNReal.ofReal (φ x) := by
    intro x
    rw [← hslice x]
    dsimp [ψ]
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  simp_rw [hψ_eq] at hprod
  have hofreal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hhint
    (Filter.Eventually.of_forall fun x ↦ (hφ_bound x).1)
  rw [measureReal_def, hprod, ← hofreal, ENNReal.toReal_ofReal
    (integral_nonneg fun x ↦ (hφ_bound x).1)]

private lemma prod_diskSample_exp_slice {k : ℕ} (hk : 2 ≤ k) (s₁ : EuclideanSpace ℝ (Fin 2))
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) (Q : ℝ → ℝ → Prop)
    (hQ : MeasurableSet {q : ℝ × ℝ | Q q.1 q.2}) :
    (Measure.pi fun _ : Fin k ↦ expMeasure 1).real
        {g : Fin k → ℝ |
          Q (g (minDistIdx s₁ (by omega) x))
            (∑ i ∈ Finset.univ.erase (minDistIdx s₁ (by omega) x), g i)} =
      ((expMeasure 1).prod (gammaMeasure ((k - 1 : ℕ) : ℝ) 1)).real
        {q : ℝ × ℝ | Q q.1 q.2} := by
  let i₀ := minDistIdx s₁ (by omega) x
  have hlaw := hasLaw_pair_fading_exp_gamma hk i₀
  have hpre :
      {g : Fin k → ℝ | Q (g i₀) (∑ i ∈ Finset.univ.erase i₀, g i)} =
        (fun g : Fin k → ℝ ↦ (g i₀, ∑ i ∈ Finset.univ.erase i₀, g i)) ⁻¹'
          {q : ℝ × ℝ | Q q.1 q.2} := rfl
  have hm_pair : Measurable (fun g : Fin k → ℝ ↦ (g i₀, ∑ i ∈ Finset.univ.erase i₀, g i)) :=
    (measurable_pi_apply i₀).prodMk (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  rw [hpre, measureReal_def, ← Measure.map_apply hm_pair hQ, hlaw.map_eq, measureReal_def]

/-- Product-space expectation of `lowerSuccessSet` equals the Theorem 1 triangle integral. -/
theorem prod_diskSample_exp_lowerSuccessSet {p : NetworkParams} (hp : p.IsPositive)
    {k : ℕ} (hk : 2 ≤ k) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ((diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)).real
        (lowerSuccessSet p s₁ k (by omega)) =
      ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
        (r1Integral p (k - 1) r₁ rK + r2Integral p (k - 1) r₁ rK) *
          jointOrderStatCondPDF p.radius k r₁ rK := by
  have hm : 1 ≤ k - 1 := by omega
  have hhk : 0 < k := by omega
  have hR : 0 < p.radius := hp.2.1
  let φ : (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ := fun x ↦
    condFadingProbLower p (k - 1) (nearestOfVec s₁ hhk x) (farthestOfVec s₁ hhk x)
  let φ₀ : (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    Function.uncurry (condFadingProbLower p (k - 1)) ∘
      fun x ↦ (nearestOfVec s₁ hhk x, farthestOfVec s₁ hhk x)
  have hφ₀_meas : Measurable φ₀ :=
    (measurable_uncurry_condFadingProbLower p hm).comp
      ((measurable_nearestOfVec s₁ hhk).prodMk (measurable_farthestOfVec s₁ hhk))
  have hφ_eq : φ₀ = φ := funext fun _ ↦ rfl
  have hφ_meas : Measurable φ := hφ_eq ▸ hφ₀_meas
  have hφ_bound : ∀ x : Fin k → EuclideanSpace ℝ (Fin 2), 0 ≤ φ x ∧ φ x ≤ 1 := fun x ↦
    ⟨(condFadingProb_bounds p hm (nearestOfVec s₁ hhk x) (farthestOfVec s₁ hhk x)).1,
      (condFadingProb_bounds p hm (nearestOfVec s₁ hhk x) (farthestOfVec s₁ hhk x)).2.1⟩
  have hbridge :
      ((diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)).real
          (lowerSuccessSet p s₁ k hhk) =
        ∫ x, φ x ∂diskSampleMeasure s₁ p.radius k := by
    refine prod_diskSample_exp_eq_integral hR s₁ (lowerSuccessSet p s₁ k hhk)
      (measurableSet_lowerSuccessSet p s₁ hhk) φ hφ_meas hφ_bound fun x ↦ ?_
    have hS : MeasurableSet {q : ℝ × ℝ |
        p.energyThreshold < minHarvestedEnergyRadial p
          (nearestOfVec s₁ hhk x) (farthestOfVec s₁ hhk x) q.1 q.2 ∧
        sirThreshold p < minSirRadial q.1 q.2} := by
      simp_rw [minHarvestedEnergyRadial_def, minSirRadial_def]
      exact (measurableSet_lt measurable_const
        (measurable_const.mul ((measurable_fst.mul measurable_const).add
          (measurable_const.mul measurable_snd)))).inter
        (measurableSet_lt measurable_const (measurable_fst.div measurable_snd))
    have hslice := prod_diskSample_exp_slice hk s₁ x
      (fun g₁ z ↦ p.energyThreshold < minHarvestedEnergyRadial p
        (nearestOfVec s₁ hhk x) (farthestOfVec s₁ hhk x) g₁ z ∧
        sirThreshold p < minSirRadial g₁ z) hS
    simpa only [lowerSuccessSet, Set.mem_ofPred_eq, φ, condFadingProbLower_def] using hslice
  exact hbridge.trans (integral_diskSampleMeasure_condFadingProbLower hp hk s₁)

/-- Product-space expectation of `upperSuccessSet` equals the Theorem 2 triangle integral. -/
theorem prod_diskSample_exp_upperSuccessSet {p : NetworkParams} (hp : p.IsPositive)
    {k : ℕ} (hk : 2 ≤ k) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ((diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)).real
        (upperSuccessSet p s₁ k (by omega)) =
      ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
        (r3Integral p (k - 1) r₁ rK + r4Integral p (k - 1) r₁ rK) *
          jointOrderStatCondPDF p.radius k r₁ rK := by
  have hm : 1 ≤ k - 1 := by omega
  have hhk : 0 < k := by omega
  have hR : 0 < p.radius := hp.2.1
  let φ : (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ := fun x ↦
    condFadingProbUpper p (k - 1) (nearestOfVec s₁ hhk x) (farthestOfVec s₁ hhk x)
  let φ₀ : (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    Function.uncurry (condFadingProbUpper p (k - 1)) ∘
      fun x ↦ (nearestOfVec s₁ hhk x, farthestOfVec s₁ hhk x)
  have hφ₀_meas : Measurable φ₀ :=
    (measurable_uncurry_condFadingProbUpper p hm).comp
      ((measurable_nearestOfVec s₁ hhk).prodMk (measurable_farthestOfVec s₁ hhk))
  have hφ_eq : φ₀ = φ := funext fun _ ↦ rfl
  have hφ_meas : Measurable φ := hφ_eq ▸ hφ₀_meas
  have hφ_bound : ∀ x : Fin k → EuclideanSpace ℝ (Fin 2), 0 ≤ φ x ∧ φ x ≤ 1 := fun x ↦
    ⟨(condFadingProb_bounds p hm (nearestOfVec s₁ hhk x) (farthestOfVec s₁ hhk x)).2.2.1,
      (condFadingProb_bounds p hm (nearestOfVec s₁ hhk x) (farthestOfVec s₁ hhk x)).2.2.2.1⟩
  have hbridge :
      ((diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)).real
          (upperSuccessSet p s₁ k hhk) =
        ∫ x, φ x ∂diskSampleMeasure s₁ p.radius k := by
    refine prod_diskSample_exp_eq_integral hR s₁ (upperSuccessSet p s₁ k hhk)
      (measurableSet_upperSuccessSet p s₁ hhk) φ hφ_meas hφ_bound fun x ↦ ?_
    have hS : MeasurableSet {q : ℝ × ℝ |
        p.energyThreshold < maxHarvestedEnergyRadial p (nearestOfVec s₁ hhk x) q.1 q.2 ∧
        sirThreshold p <
          maxSirRadial p (nearestOfVec s₁ hhk x) (farthestOfVec s₁ hhk x) q.1 q.2} := by
      simp_rw [maxHarvestedEnergyRadial_def, maxSirRadial_def]
      exact (measurableSet_lt measurable_const
        (measurable_const.mul ((measurable_fst.mul measurable_const).add
          (measurable_const.mul measurable_snd)))).inter
        (measurableSet_lt measurable_const
          ((measurable_fst.mul measurable_const).div (measurable_const.mul measurable_snd)))
    have hslice := prod_diskSample_exp_slice hk s₁ x
      (fun g₁ z ↦ p.energyThreshold < maxHarvestedEnergyRadial p
        (nearestOfVec s₁ hhk x) g₁ z ∧
        sirThreshold p < maxSirRadial p
          (nearestOfVec s₁ hhk x) (farthestOfVec s₁ hhk x) g₁ z) hS
    simpa only [upperSuccessSet, Set.mem_ofPred_eq, φ, condFadingProbUpper_def] using hslice
  exact hbridge.trans (integral_diskSampleMeasure_condFadingProbUpper hp hk s₁)

/-- Product-space expectation of `caseCSuccessSet` equals the Theorem 3 marginal integral. -/
theorem prod_diskSample_exp_caseCSuccessSet {p : NetworkParams} (hp : p.IsPositive)
    {k : ℕ} (hk : 2 ≤ k) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ((diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)).real
        (caseCSuccessSet p s₁ k (by omega)) =
      ∫ r₁ in (0 : ℝ)..p.radius,
        (r5Integral p (k - 1) r₁ + r6Integral p (k - 1) r₁) *
          nearestDistCondGivenCountPDF p.radius k r₁ := by
  have hm : 1 ≤ k - 1 := by omega
  have hR : 0 < p.radius := hp.2.1
  have hφ_meas : Measurable (fun x : Fin k → EuclideanSpace ℝ (Fin 2) ↦
      condFadingProbCaseC p (k - 1) (nearestOfVec s₁ (by omega) x)) :=
    (measurable_condFadingProbCaseC p hm).comp (measurable_nearestOfVec s₁ (by omega))
  have hφ_bound : ∀ x : Fin k → EuclideanSpace ℝ (Fin 2),
      0 ≤ condFadingProbCaseC p (k - 1) (nearestOfVec s₁ (by omega) x) ∧
      condFadingProbCaseC p (k - 1) (nearestOfVec s₁ (by omega) x) ≤ 1 := fun x ↦
    ⟨(condFadingProb_bounds p hm (nearestOfVec s₁ (by omega) x) 0).2.2.2.2.1,
      (condFadingProb_bounds p hm (nearestOfVec s₁ (by omega) x) 0).2.2.2.2.2⟩
  have hbridge :
      ((diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)).real
          (caseCSuccessSet p s₁ k (by omega)) =
        ∫ x, condFadingProbCaseC p (k - 1) (nearestOfVec s₁ (by omega) x)
          ∂diskSampleMeasure s₁ p.radius k := by
    refine prod_diskSample_exp_eq_integral hR s₁ (caseCSuccessSet p s₁ k (by omega))
      (measurableSet_caseCSuccessSet p s₁ (by omega)) _ hφ_meas hφ_bound fun x ↦ ?_
    have hS : MeasurableSet {q : ℝ × ℝ |
        p.energyThreshold < maxHarvestedEnergyRadial p
          (nearestOfVec s₁ (by omega) x) q.1 q.2 ∧
        sirThreshold p < minSirRadial q.1 q.2} := by
      simp_rw [maxHarvestedEnergyRadial_def, minSirRadial_def]
      exact (measurableSet_lt measurable_const
        (measurable_const.mul ((measurable_fst.mul measurable_const).add
          (measurable_const.mul measurable_snd)))).inter
        (measurableSet_lt measurable_const (measurable_fst.div measurable_snd))
    have hslice := prod_diskSample_exp_slice hk s₁ x
      (fun g₁ z ↦ p.energyThreshold < maxHarvestedEnergyRadial p
        (nearestOfVec s₁ (by omega) x) g₁ z ∧
        sirThreshold p < minSirRadial g₁ z) hS
    simpa only [caseCSuccessSet, Set.mem_ofPred_eq, condFadingProbCaseC_def] using hslice
  exact hbridge.trans (integral_diskSampleMeasure_condFadingProbCaseC hp hk s₁)

/-! ### General Conditional-Law Bridge from `FadingDiskState` to Theorems 1–3 -/

private lemma nearestOfVec_congr (s₁ : EuclideanSpace ℝ (Fin 2)) {k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hcount : k₁ = k₂)
    {x₁ : Fin k₁ → EuclideanSpace ℝ (Fin 2)} {x₂ : Fin k₂ → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i : Fin k₂, x₂ i = x₁ ⟨i.1, by omega⟩) :
    nearestOfVec s₁ hk₁ x₁ = nearestOfVec s₁ hk₂ x₂ := by
  subst hcount
  congr 1
  funext i
  exact (hx i).symm

private lemma farthestOfVec_congr (s₁ : EuclideanSpace ℝ (Fin 2)) {k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hcount : k₁ = k₂)
    {x₁ : Fin k₁ → EuclideanSpace ℝ (Fin 2)} {x₂ : Fin k₂ → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i : Fin k₂, x₂ i = x₁ ⟨i.1, by omega⟩) :
    farthestOfVec s₁ hk₁ x₁ = farthestOfVec s₁ hk₂ x₂ := by
  subst hcount
  congr 1
  funext i
  exact (hx i).symm

private lemma state_radial_params_eq {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (s : FadingDiskState) {k : ℕ} (hk : 0 < k)
    (hcount : s.count = k) (hrec : s.receiverPos = s₁)
    {x : Fin k → EuclideanSpace ℝ (Fin 2)} {g : Fin k → ℝ}
    (hx : ∀ i : Fin k, x i = s.txPositions ⟨i.1, by omega⟩)
    (hg : ∀ i : Fin k, g i = s.fadingGains ⟨i.1, by omega⟩)
    (hd₁ : 0 < nearestOfVec s₁ hk x)
    (hpair : Pairwise (fun i j : Fin k ↦ dist s₁ (x i) ≠ dist s₁ (x j))) :
    minHarvestedEnergy p s (by omega) =
        minHarvestedEnergyRadial p (nearestOfVec s₁ hk x) (farthestOfVec s₁ hk x)
          (g (minDistIdx s₁ hk x)) (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk x), g i) ∧
      maxHarvestedEnergy p s (by omega) =
        maxHarvestedEnergyRadial p (nearestOfVec s₁ hk x)
          (g (minDistIdx s₁ hk x)) (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk x), g i) ∧
      minSir p s (by omega) =
        minSirRadial (g (minDistIdx s₁ hk x))
          (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk x), g i) ∧
      maxSir p s (by omega) =
        maxSirRadial p (nearestOfVec s₁ hk x) (farthestOfVec s₁ hk x)
          (g (minDistIdx s₁ hk x)) (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk x), g i) := by
  have h1 : nearestDist s (by omega) = nearestOfVec s₁ hk x := by
    rw [nearestDist_eq_nearestOfVec s (by omega), hrec]
    exact nearestOfVec_congr s₁ (by omega) hk hcount (fun i ↦ (hx i))
  have hK : farthestDist s (by omega) = farthestOfVec s₁ hk x := by
    rw [farthestDist_eq_farthestOfVec s (by omega), hrec]
    exact farthestOfVec_congr s₁ (by omega) hk hcount (fun i ↦ (hx i))
  have hidx := nearestIdx_eq_minDistIdx s₁ s hk hcount hrec hx hpair
  have hg₁ : s.fadingGains (nearestIdx s (by omega)) = g (minDistIdx s₁ hk x) := by
    rw [← hidx, hg ⟨(nearestIdx s (by omega)).1, by omega⟩]
  have hz : (∑ i ∈ Finset.univ.erase (nearestIdx s (by omega)), s.fadingGains i) =
      ∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk x), g i := by
    let e : Fin s.count ≃ Fin k := Fin.castOrderIso hcount
    refine Finset.sum_bij (fun i _ ↦ e i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_erase] at hi ⊢
      refine ⟨fun heq ↦ hi.1 ?_, Finset.mem_univ _⟩
      exact Fin.ext (by simpa [e, ← hidx] using congrArg Fin.val heq)
    · intro a _ b _ hab
      exact e.injective hab
    · intro j hj
      rw [Finset.mem_erase] at hj
      refine ⟨e.symm j, Finset.mem_erase.mpr ⟨fun heq ↦ hj.1 ?_, Finset.mem_univ _⟩,
        e.apply_symm_apply j⟩
      have hj_eq : j = e (nearestIdx s (by omega)) := by
        calc j = e (e.symm j) := (e.apply_symm_apply j).symm
          _ = e (nearestIdx s (by omega)) := congrArg e heq
      rw [hj_eq]
      exact Fin.ext (by simp [e, ← hidx])
    · intro i _
      exact (hg (e i)).symm
  have hminE : minHarvestedEnergy p s (by omega) =
      minHarvestedEnergyRadial p (nearestOfVec s₁ hk x) (farthestOfVec s₁ hk x)
        (g (minDistIdx s₁ hk x)) (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk x), g i) := by
    rw [minHarvestedEnergy_eq_radial, h1, hK, hg₁, hz]
  have hmaxE : maxHarvestedEnergy p s (by omega) =
      maxHarvestedEnergyRadial p (nearestOfVec s₁ hk x)
        (g (minDistIdx s₁ hk x)) (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk x), g i) := by
    rw [maxHarvestedEnergy_eq_radial, h1, hg₁, hz]
  have hminS : minSir p s (by omega) =
      minSirRadial (g (minDistIdx s₁ hk x))
        (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk x), g i) := by
    have hPt0 : p.txPower ≠ 0 := hp.2.2.2.1.ne'
    have hd_pos : 0 < nearestDist s (by omega) := h1 ▸ hd₁
    have hd0 : (nearestDist s (by omega)) ^ (-p.pathLoss) ≠ 0 :=
      (Real.rpow_pos_of_pos hd_pos _).ne'
    rw [minSir_def, signalPower_def, ← Finset.mul_sum, minSirRadial_def, ← hg₁, ← hz]
    calc p.txPower * s.fadingGains (nearestIdx s (by omega)) *
            (nearestDist s (by omega)) ^ (-p.pathLoss) /
          ((nearestDist s (by omega)) ^ (-p.pathLoss) *
            (p.txPower * ∑ i ∈ Finset.univ.erase (nearestIdx s (by omega)), s.fadingGains i))
        = (p.txPower * (nearestDist s (by omega)) ^ (-p.pathLoss) *
              s.fadingGains (nearestIdx s (by omega))) /
            (p.txPower * (nearestDist s (by omega)) ^ (-p.pathLoss) *
              ∑ i ∈ Finset.univ.erase (nearestIdx s (by omega)), s.fadingGains i) := by ring
      _ = s.fadingGains (nearestIdx s (by omega)) /
            ∑ i ∈ Finset.univ.erase (nearestIdx s (by omega)), s.fadingGains i :=
          mul_div_mul_left _ _ (mul_ne_zero hPt0 hd0)
  have hmaxS : maxSir p s (by omega) =
      maxSirRadial p (nearestOfVec s₁ hk x) (farthestOfVec s₁ hk x)
        (g (minDistIdx s₁ hk x)) (∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk x), g i) := by
    rw [maxSir_eq_div hp s (by omega), maxSirRadial_def, h1, hK, hg₁, hz]
  exact ⟨hminE, hmaxE, hminS, hmaxS⟩

/-- General Poisson-mixture decomposition for `P.real E` when `(state ·).count` follows
$\mathrm{Poisson}(\lambda\pi R^2)$ and conditionally on `count = k ≥ 2` the transmitter locations
and fading gains follow `(diskSampleMeasure s₁ R k).prod (Measure.pi fun _ ↦ expMeasure 1)`. -/
theorem probReal_count_event_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (hrec : ∀ᵐ ω ∂P, (state ω).receiverPos = s₁)
    (hcount_meas : Measurable (fun ω ↦ (state ω).count))
    (htx_meas : ∀ k, 2 ≤ k → Measurable (txVecOfCount s₁ state k))
    (hgains_meas : ∀ k, 2 ≤ k → Measurable (gainsVecOfCount state k))
    (hcount : HasLaw (fun ω ↦ (state ω).count) (poissonMeasure (diskMeanNNReal p.lam p.radius)) P)
    (hcond : ∀ k, 2 ≤ k →
      (P[|{ω | (state ω).count = k}]).map
        (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) =
      (diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1))
    (E : Set Ω)
    (S : (k : ℕ) → 2 ≤ k → Set ((Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ)))
    (hS_meas : ∀ k (hk : 2 ≤ k), MeasurableSet (S k hk))
    (hE_sub : ∀ ω ∈ E, 2 ≤ (state ω).count)
    (hE_iff : ∀ k (hk : 2 ≤ k) ω, (state ω).count = k → (state ω).receiverPos = s₁ →
      0 < nearestOfVec s₁ (by omega) (txVecOfCount s₁ state k ω) →
      Pairwise (fun i j : Fin k ↦
        dist s₁ (txVecOfCount s₁ state k ω i) ≠ dist s₁ (txVecOfCount s₁ state k ω j)) →
      (ω ∈ E ↔ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω) ∈ S k hk)) :
    P.real E =
      ∑' k : ℕ, if hk : 2 ≤ k then
        diskPoissonPMF p.lam p.radius k *
          ((diskSampleMeasure s₁ p.radius k).prod
            (Measure.pi fun _ : Fin k ↦ expMeasure 1)).real (S k hk)
      else 0 := by
  have hlam : 0 < p.lam := hp.1
  have hR : 0 < p.radius := hp.2.1
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ p.radius) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hR
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hCk_meas : ∀ k : ℕ, MeasurableSet {ω : Ω | (state ω).count = k} :=
    fun k ↦ hcount_meas (measurableSet_singleton k)
  have hCk_real : ∀ k : ℕ, P.real {ω | (state ω).count = k} = diskPoissonPMF p.lam p.radius k := by
    intro k
    rw [diskPoissonPMF_eq_poissonMeasure hlam.le p.radius k, ← hcount.map_eq,
      measureReal_def, measureReal_def, Measure.map_apply hcount_meas (measurableSet_singleton k)]
    rfl
  have hCk_pos : ∀ k : ℕ, 0 < P {ω | (state ω).count = k} := by
    intro k
    have hpmf : 0 < diskPoissonPMF p.lam p.radius k := by
      rw [diskPoissonPMF_def]
      positivity
    have hreal : 0 < P.real {ω | (state ω).count = k} := by
      rw [hCk_real k]
      exact hpmf
    rw [measureReal_def] at hreal
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  let GoodX : (k : ℕ) → 2 ≤ k → Set (Fin k → EuclideanSpace ℝ (Fin 2)) := fun k hk ↦
    {x | 0 < nearestOfVec s₁ (by omega) x ∧
      Pairwise (fun i j : Fin k ↦ dist s₁ (x i) ≠ dist s₁ (x j))}
  have hGoodX_meas : ∀ k (hk : 2 ≤ k), MeasurableSet (GoodX k hk) := by
    intro k hk
    have h1 : MeasurableSet {x : Fin k → EuclideanSpace ℝ (Fin 2) |
        0 < nearestOfVec s₁ (by omega) x} :=
      measurableSet_lt measurable_const (measurable_nearestOfVec s₁ (by omega))
    have h2 : MeasurableSet {x : Fin k → EuclideanSpace ℝ (Fin 2) |
        Pairwise (fun i j : Fin k ↦ dist s₁ (x i) ≠ dist s₁ (x j))} := by
      have heq : {x : Fin k → EuclideanSpace ℝ (Fin 2) |
          Pairwise (fun i j : Fin k ↦ dist s₁ (x i) ≠ dist s₁ (x j))} =
          ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≠ j),
            {x | dist s₁ (x i) ≠ dist s₁ (x j)} := by
        ext x; simp [Pairwise]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        MeasurableSet.iInter fun _ ↦ ?_
      exact (measurableSet_eq_fun
        ((continuous_const.dist continuous_id).measurable.comp (measurable_pi_apply i))
        ((continuous_const.dist continuous_id).measurable.comp (measurable_pi_apply j))).compl
    exact h1.inter h2
  have hGood_ae : ∀ᵐ ω ∂P, ∀ k (hk : 2 ≤ k),
      (state ω).count = k → txVecOfCount s₁ state k ω ∈ GoodX k hk := by
    rw [ae_all_iff]
    intro k
    by_cases hk : 2 ≤ k
    · have hpair_meas :
          Measurable (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) :=
        (htx_meas k hk).prodMk (hgains_meas k hk)
      let Gprod : Set ((Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ)) :=
        (GoodX k hk)ᶜ ×ˢ Set.univ
      have hGprod_meas : MeasurableSet Gprod := (hGoodX_meas k hk).compl.prod MeasurableSet.univ
      have hnull_disk : diskSampleMeasure s₁ p.radius k (GoodX k hk)ᶜ = 0 := by
        change diskSampleMeasure s₁ p.radius k
          {x | ¬ (0 < nearestOfVec s₁ (by omega) x ∧
            Pairwise (fun i j : Fin k ↦ dist s₁ (x i) ≠ dist s₁ (x j)))} = 0
        rw [← ae_iff]
        filter_upwards [ae_pos_nearestOfVec_diskSampleMeasure hR s₁ (by omega),
          ae_pairwise_dist_ne_diskSampleMeasure hR s₁ k] with x hx1 hx2
        exact ⟨hx1, hx2⟩
      have hnull_prod : ((diskSampleMeasure s₁ p.radius k).prod
          (Measure.pi fun _ : Fin k ↦ expMeasure 1)) Gprod = 0 := by
        dsimp [Gprod]
        rw [Measure.prod_prod, hnull_disk, zero_mul]
      have hcond_null : (P[|{ω | (state ω).count = k}])
          ((fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) ⁻¹' Gprod) = 0 := by
        rw [← Measure.map_apply hpair_meas hGprod_meas, hcond k hk, hnull_prod]
      have hinter_null : P ({ω | (state ω).count = k} ∩
          (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) ⁻¹' Gprod) = 0 := by
        have hmul := ProbabilityTheory.cond_mul_eq_inter'
          (hCk_meas k) (measure_ne_top P {ω | (state ω).count = k})
          ((fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) ⁻¹' Gprod)
        rw [← hmul, hcond_null, zero_mul]
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) hinter_null
      change ¬ ∀ (hk' : 2 ≤ k), (state ω).count = k →
        txVecOfCount s₁ state k ω ∈ GoodX k hk' at hω
      push Not at hω
      rcases hω with ⟨_, hcnt, hbad⟩
      exact ⟨hcnt, hbad, Set.mem_univ _⟩
    · exact Filter.Eventually.of_forall fun _ hk' ↦ False.elim (hk hk')
  let F : ℕ → Set Ω := fun k ↦
    if hk : 2 ≤ k then
      {ω | (state ω).count = k} ∩
        (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) ⁻¹' S k hk
    else ∅
  have hF_meas : ∀ k : ℕ, MeasurableSet (F k) := by
    intro k
    dsimp [F]
    split_ifs with hk
    · exact (hCk_meas k).inter
        (((htx_meas k hk).prodMk (hgains_meas k hk)) (hS_meas k hk))
    · exact MeasurableSet.empty
  have hF_disj : Pairwise (Function.onFun Disjoint F) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωi hωj
    dsimp [F] at hωi hωj
    split_ifs at hωi hωj with hi hj
    · exact hij (hωi.1.symm.trans hωj.1)
    · exact hωj
    · exact hωi
    · exact hωi
  have hE_ae : E =ᵐ[P] ⋃ k : ℕ, F k := by
    filter_upwards [hrec, hGood_ae] with ω hrecω hgoodω
    simp only [Set.mem_iUnion]
    constructor
    · intro hωE
      have hk : 2 ≤ (state ω).count := hE_sub ω hωE
      refine ⟨(state ω).count, ?_⟩
      dsimp [F]
      rw [dite_eq_left hk]
      have hg := hgoodω (state ω).count hk rfl
      refine ⟨rfl, ?_⟩
      exact (hE_iff (state ω).count hk ω rfl hrecω hg.1 hg.2).mp hωE
    · rintro ⟨k, hωFk⟩
      dsimp [F] at hωFk
      split_ifs at hωFk with hk
      · have hg := hgoodω k hk hωFk.1
        exact (hE_iff k hk ω hωFk.1 hrecω hg.1 hg.2).mpr hωFk.2
      · exact False.elim hωFk
  rw [measureReal_def, measure_congr hE_ae, measure_iUnion hF_disj hF_meas,
    ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P (F k))]
  refine tsum_congr fun k ↦ ?_
  dsimp [F]
  split_ifs with hk
  · have hpair_meas :
        Measurable (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) :=
      (htx_meas k hk).prodMk (hgains_meas k hk)
    have hmul := ProbabilityTheory.cond_mul_eq_inter' (hCk_meas k)
      (measure_ne_top P {ω | (state ω).count = k})
      ((fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) ⁻¹' S k hk)
    have hinter_eq : P ({ω | (state ω).count = k} ∩
        (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) ⁻¹' S k hk) =
        P {ω | (state ω).count = k} *
          ((P[|{ω | (state ω).count = k}]).map
            (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω))) (S k hk) := by
      rw [Measure.map_apply hpair_meas (hS_meas k hk), mul_comm]
      exact hmul.symm
    change (P ({ω | (state ω).count = k} ∩
      (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) ⁻¹' S k hk)).toReal = _
    rw [hinter_eq, hcond k hk, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hCk_real k]
  · simp

private lemma state_radial_params_of_count {Ω : Type*} {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (state : Ω → FadingDiskState) {k : ℕ} (hk : 2 ≤ k)
    (ω : Ω) (hcnt : (state ω).count = k) (hrecω : (state ω).receiverPos = s₁)
    (hd₁ : 0 < nearestOfVec s₁ (by omega) (txVecOfCount s₁ state k ω))
    (hpair : Pairwise (fun i j : Fin k ↦
      dist s₁ (txVecOfCount s₁ state k ω i) ≠ dist s₁ (txVecOfCount s₁ state k ω j))) :
    minHarvestedEnergy p (state ω) (by omega) =
        minHarvestedEnergyRadial p
          (nearestOfVec s₁ (by omega) (txVecOfCount s₁ state k ω))
          (farthestOfVec s₁ (by omega) (txVecOfCount s₁ state k ω))
          (gainsVecOfCount state k ω (minDistIdx s₁ (by omega) (txVecOfCount s₁ state k ω)))
          (∑ i ∈ Finset.univ.erase (minDistIdx s₁ (by omega) (txVecOfCount s₁ state k ω)),
            gainsVecOfCount state k ω i) ∧
      maxHarvestedEnergy p (state ω) (by omega) =
        maxHarvestedEnergyRadial p
          (nearestOfVec s₁ (by omega) (txVecOfCount s₁ state k ω))
          (gainsVecOfCount state k ω (minDistIdx s₁ (by omega) (txVecOfCount s₁ state k ω)))
          (∑ i ∈ Finset.univ.erase (minDistIdx s₁ (by omega) (txVecOfCount s₁ state k ω)),
            gainsVecOfCount state k ω i) ∧
      minSir p (state ω) (by omega) =
        minSirRadial
          (gainsVecOfCount state k ω (minDistIdx s₁ (by omega) (txVecOfCount s₁ state k ω)))
          (∑ i ∈ Finset.univ.erase (minDistIdx s₁ (by omega) (txVecOfCount s₁ state k ω)),
            gainsVecOfCount state k ω i) ∧
      maxSir p (state ω) (by omega) =
        maxSirRadial p
          (nearestOfVec s₁ (by omega) (txVecOfCount s₁ state k ω))
          (farthestOfVec s₁ (by omega) (txVecOfCount s₁ state k ω))
          (gainsVecOfCount state k ω (minDistIdx s₁ (by omega) (txVecOfCount s₁ state k ω)))
          (∑ i ∈ Finset.univ.erase (minDistIdx s₁ (by omega) (txVecOfCount s₁ state k ω)),
            gainsVecOfCount state k ω i) :=
  state_radial_params_eq hp s₁ (state ω) (by omega) hcnt hrecω
    (x := txVecOfCount s₁ state k ω) (g := gainsVecOfCount state k ω)
    (fun i ↦ by rw [txVecOfCount_apply, dite_eq_left hcnt])
    (fun i ↦ by rw [gainsVecOfCount_apply, dite_eq_left hcnt]) hd₁ hpair

/-- General bridge for Theorem 1 (`repairedJspLowerCaseB`): whenever `(state ·).count` is
$\mathrm{Poisson}(\lambda\pi R^2)$ and conditionally on `count = k ≥ 2` the transmitter locations
and fading gains are `(diskSampleMeasure s₁ R k).prod (Measure.pi fun _ ↦ expMeasure 1)`,
`jointSuccessProbLower P state p = repairedJspLowerCaseB p`. -/
theorem jointSuccessProbLower_eq_repairedJspLowerCaseB {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {state : Ω → FadingDiskState}
    {p : NetworkParams} (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hrec : ∀ᵐ ω ∂P, (state ω).receiverPos = s₁)
    (hcount_meas : Measurable (fun ω ↦ (state ω).count))
    (htx_meas : ∀ k, 2 ≤ k → Measurable (txVecOfCount s₁ state k))
    (hgains_meas : ∀ k, 2 ≤ k → Measurable (gainsVecOfCount state k))
    (hcount : HasLaw (fun ω ↦ (state ω).count) (poissonMeasure (diskMeanNNReal p.lam p.radius)) P)
    (hcond : ∀ k, 2 ≤ k →
      (P[|{ω | (state ω).count = k}]).map
        (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) =
      (diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)) :
    jointSuccessProbLower P state p = repairedJspLowerCaseB p := by
  let E : Set Ω := {ω | ∃ h : 2 ≤ (state ω).count,
    p.energyThreshold < minHarvestedEnergy p (state ω) (by omega) ∧
      sirThreshold p < minSir p (state ω) (by omega)}
  rw [jointSuccessProbLower_def]
  change P.real E = repairedJspLowerCaseB p
  rw [probReal_count_event_eq_tsum hp s₁ hrec hcount_meas htx_meas hgains_meas hcount hcond E
      (fun k _ ↦ lowerSuccessSet p s₁ k (by omega))
      (fun k _ ↦ measurableSet_lowerSuccessSet p s₁ (by omega))
      (fun _ ⟨h2, _⟩ ↦ h2) ?_,
    repairedJspLowerCaseB_def]
  · refine tsum_congr fun k ↦ ?_
    by_cases hk : 2 ≤ k
    · rw [dite_eq_left hk, ite_eq_left hk, prod_diskSample_exp_lowerSuccessSet hp hk s₁]
    · rw [dite_eq_right hk, ite_eq_right hk]
  · intro k hk ω hcnt hrecω hd₁ hpair
    have hr := state_radial_params_of_count hp s₁ state hk ω hcnt hrecω hd₁ hpair
    exact ⟨fun ⟨_, hE, hS⟩ ↦ ⟨hr.1 ▸ hE, hr.2.2.1 ▸ hS⟩,
      fun ⟨hE, hS⟩ ↦ ⟨by omega, hr.1.symm ▸ hE, hr.2.2.1.symm ▸ hS⟩⟩

/-- General bridge for Theorem 2 (`repairedJspUpper`): under the same conditional spatial-fading
law hypotheses, `jointSuccessProbUpper P state p = repairedJspUpper p`. -/
theorem jointSuccessProbUpper_eq_repairedJspUpper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {state : Ω → FadingDiskState}
    {p : NetworkParams} (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hrec : ∀ᵐ ω ∂P, (state ω).receiverPos = s₁)
    (hcount_meas : Measurable (fun ω ↦ (state ω).count))
    (htx_meas : ∀ k, 2 ≤ k → Measurable (txVecOfCount s₁ state k))
    (hgains_meas : ∀ k, 2 ≤ k → Measurable (gainsVecOfCount state k))
    (hcount : HasLaw (fun ω ↦ (state ω).count) (poissonMeasure (diskMeanNNReal p.lam p.radius)) P)
    (hcond : ∀ k, 2 ≤ k →
      (P[|{ω | (state ω).count = k}]).map
        (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) =
      (diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)) :
    jointSuccessProbUpper P state p = repairedJspUpper p := by
  let E : Set Ω := {ω | ∃ h : 2 ≤ (state ω).count,
    p.energyThreshold < maxHarvestedEnergy p (state ω) (by omega) ∧
      sirThreshold p < maxSir p (state ω) (by omega)}
  rw [jointSuccessProbUpper_def]
  change P.real E = repairedJspUpper p
  rw [probReal_count_event_eq_tsum hp s₁ hrec hcount_meas htx_meas hgains_meas hcount hcond E
      (fun k _ ↦ upperSuccessSet p s₁ k (by omega))
      (fun k _ ↦ measurableSet_upperSuccessSet p s₁ (by omega))
      (fun _ ⟨h2, _⟩ ↦ h2) ?_,
    repairedJspUpper_def]
  · refine tsum_congr fun k ↦ ?_
    by_cases hk : 2 ≤ k
    · rw [dite_eq_left hk, ite_eq_left hk, prod_diskSample_exp_upperSuccessSet hp hk s₁]
    · rw [dite_eq_right hk, ite_eq_right hk]
  · intro k hk ω hcnt hrecω hd₁ hpair
    have hr := state_radial_params_of_count hp s₁ state hk ω hcnt hrecω hd₁ hpair
    exact ⟨fun ⟨_, hE, hS⟩ ↦ ⟨hr.2.1 ▸ hE, hr.2.2.2 ▸ hS⟩,
      fun ⟨hE, hS⟩ ↦ ⟨by omega, hr.2.1.symm ▸ hE, hr.2.2.2.symm ▸ hS⟩⟩

/-- General bridge for Theorem 3 (`repairedJspLowerCaseC`): under the same conditional
spatial-fading law hypotheses, `jointSuccessProbLowerCaseC P state p = repairedJspLowerCaseC p`. -/
theorem jointSuccessProbLowerCaseC_eq_repairedJspLowerCaseC {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {state : Ω → FadingDiskState}
    {p : NetworkParams} (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hrec : ∀ᵐ ω ∂P, (state ω).receiverPos = s₁)
    (hcount_meas : Measurable (fun ω ↦ (state ω).count))
    (htx_meas : ∀ k, 2 ≤ k → Measurable (txVecOfCount s₁ state k))
    (hgains_meas : ∀ k, 2 ≤ k → Measurable (gainsVecOfCount state k))
    (hcount : HasLaw (fun ω ↦ (state ω).count) (poissonMeasure (diskMeanNNReal p.lam p.radius)) P)
    (hcond : ∀ k, 2 ≤ k →
      (P[|{ω | (state ω).count = k}]).map
        (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) =
      (diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)) :
    jointSuccessProbLowerCaseC P state p = repairedJspLowerCaseC p := by
  let E : Set Ω := {ω | ∃ h : 2 ≤ (state ω).count,
    p.energyThreshold < maxHarvestedEnergy p (state ω) (by omega) ∧
      sirThreshold p < minSir p (state ω) (by omega)}
  rw [jointSuccessProbLowerCaseC_def]
  change P.real E = repairedJspLowerCaseC p
  rw [probReal_count_event_eq_tsum hp s₁ hrec hcount_meas htx_meas hgains_meas hcount hcond E
      (fun k _ ↦ caseCSuccessSet p s₁ k (by omega))
      (fun k _ ↦ measurableSet_caseCSuccessSet p s₁ (by omega))
      (fun _ ⟨h2, _⟩ ↦ h2) ?_,
    repairedJspLowerCaseC_def]
  · refine tsum_congr fun k ↦ ?_
    by_cases hk : 2 ≤ k
    · rw [dite_eq_left hk, ite_eq_left hk, prod_diskSample_exp_caseCSuccessSet hp hk s₁]
    · rw [dite_eq_right hk, ite_eq_right hk]
  · intro k hk ω hcnt hrecω hd₁ hpair
    have hr := state_radial_params_of_count hp s₁ state hk ω hcnt hrecω hd₁ hpair
    exact ⟨fun ⟨_, hE, hS⟩ ↦ ⟨hr.2.1 ▸ hE, hr.2.2.1 ▸ hS⟩,
      fun ⟨hE, hS⟩ ↦ ⟨by omega, hr.2.1.symm ▸ hE, hr.2.2.1.symm ▸ hS⟩⟩

/-! ### Exact Linear-EH + Exact-SIR Product Event and Conditional Fading Continuity -/

/-- Product-space success event corresponding to exact linear energy harvesting (`\eqref{eq1}`)
and exact SIR (`\eqref{e4}`) with deterministic nearest-transmitter index `minDistIdx`. -/
def actualSuccessSet (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hk : 0 < k) : Set ((Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ)) :=
  {qg | p.energyThreshold < p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
      (qg.2 (minDistIdx s₁ hk qg.1) *
          (dist s₁ (qg.1 (minDistIdx s₁ hk qg.1))) ^ (-p.pathLoss) +
        ∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1),
          qg.2 i * (dist s₁ (qg.1 i)) ^ (-p.pathLoss)) ∧
    sirThreshold p < (qg.2 (minDistIdx s₁ hk qg.1) *
        (dist s₁ (qg.1 (minDistIdx s₁ hk qg.1))) ^ (-p.pathLoss)) /
      ∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1),
        qg.2 i * (dist s₁ (qg.1 i)) ^ (-p.pathLoss)}

/-- Definitional equation for `actualSuccessSet`. -/
lemma actualSuccessSet_def (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hk : 0 < k) :
    actualSuccessSet p s₁ k hk = {qg |
      p.energyThreshold < p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
        (qg.2 (minDistIdx s₁ hk qg.1) *
            (dist s₁ (qg.1 (minDistIdx s₁ hk qg.1))) ^ (-p.pathLoss) +
          ∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1),
            qg.2 i * (dist s₁ (qg.1 i)) ^ (-p.pathLoss)) ∧
      sirThreshold p < (qg.2 (minDistIdx s₁ hk qg.1) *
          (dist s₁ (qg.1 (minDistIdx s₁ hk qg.1))) ^ (-p.pathLoss)) /
        ∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1),
          qg.2 i * (dist s₁ (qg.1 i)) ^ (-p.pathLoss)} := rfl

/-- Conditional joint success probability under linear energy harvesting and exact SIR given
transmitter positions `x : Fin k → EuclideanSpace ℝ (Fin 2)` under i.i.d. $\mathrm{Exp}(1)$
fading gains. -/
def condFadingProbActual (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hk : 0 < k) (x : Fin k → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Measure.pi fun _ : Fin k ↦ expMeasure 1).real
    {g : Fin k → ℝ | (x, g) ∈ actualSuccessSet p s₁ k hk}

/-- Definitional equation for `condFadingProbActual`. -/
lemma condFadingProbActual_def (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hk : 0 < k) (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    condFadingProbActual p s₁ k hk x =
      (Measure.pi fun _ : Fin k ↦ expMeasure 1).real
        {g : Fin k → ℝ | (x, g) ∈ actualSuccessSet p s₁ k hk} := rfl

private lemma measurable_signalLink_minDistIdx (p : NetworkParams)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k) :
    Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      qg.2 (minDistIdx s₁ hk qg.1) *
        (dist s₁ (qg.1 (minDistIdx s₁ hk qg.1))) ^ (-p.pathLoss)) := by
  classical
  have hm_w : ∀ i : Fin k, Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) ×
      (Fin k → ℝ) ↦ qg.2 i * (dist s₁ (qg.1 i)) ^ (-p.pathLoss)) := fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).mul
      (((continuous_const.dist continuous_id).measurable.comp
        ((measurable_pi_apply i).comp measurable_fst)).pow_const _)
  have heq :
      (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
        qg.2 (minDistIdx s₁ hk qg.1) *
          (dist s₁ (qg.1 (minDistIdx s₁ hk qg.1))) ^ (-p.pathLoss)) =
      fun qg ↦ ∑ j : Fin k, if minDistIdx s₁ hk qg.1 = j then
          qg.2 j * (dist s₁ (qg.1 j)) ^ (-p.pathLoss) else 0 := by
    ext qg; simp
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
    (((measurable_minDistIdx s₁ hk).comp measurable_fst) (measurableSet_singleton j))
    (hm_w j) measurable_const

private lemma measurable_interfLink_minDistIdx (p : NetworkParams)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k) :
    Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
      ∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1),
        qg.2 i * (dist s₁ (qg.1 i)) ^ (-p.pathLoss)) := by
  have hm_w : ∀ i : Fin k, Measurable (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) ×
      (Fin k → ℝ) ↦ qg.2 i * (dist s₁ (qg.1 i)) ^ (-p.pathLoss)) := fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).mul
      (((continuous_const.dist continuous_id).measurable.comp
        ((measurable_pi_apply i).comp measurable_fst)).pow_const _)
  have heq :
      (fun qg : (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) ↦
        ∑ i ∈ Finset.univ.erase (minDistIdx s₁ hk qg.1),
          qg.2 i * (dist s₁ (qg.1 i)) ^ (-p.pathLoss)) =
      fun qg ↦ (∑ j : Fin k, qg.2 j * (dist s₁ (qg.1 j)) ^ (-p.pathLoss)) -
        qg.2 (minDistIdx s₁ hk qg.1) *
          (dist s₁ (qg.1 (minDistIdx s₁ hk qg.1))) ^ (-p.pathLoss) := by
    ext qg; rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rw [heq]
  exact (Finset.measurable_sum _ fun j _ ↦ hm_w j).sub (measurable_signalLink_minDistIdx p s₁ hk)

/-- Measurability of the product-space actual joint success event `actualSuccessSet`. -/
theorem measurableSet_actualSuccessSet (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hk : 0 < k) : MeasurableSet (actualSuccessSet p s₁ k hk) := by
  have hms := measurable_signalLink_minDistIdx p s₁ hk
  have hmi := measurable_interfLink_minDistIdx p s₁ hk
  rw [actualSuccessSet_def]
  exact (measurableSet_lt measurable_const (measurable_const.mul (hms.add hmi))).inter
    (measurableSet_lt measurable_const (hms.div hmi))

/-- Measurability of `condFadingProbActual p s₁ k hk`. -/
theorem measurable_condFadingProbActual (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hk : 0 < k) : Measurable (condFadingProbActual p s₁ k hk) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hfn : condFadingProbActual p s₁ k hk = fun x : Fin k → EuclideanSpace ℝ (Fin 2) ↦
      ((Measure.pi fun _ : Fin k ↦ expMeasure 1)
        (Prod.mk x ⁻¹' actualSuccessSet p s₁ k hk)).toReal := rfl
  rw [hfn]
  exact (measurable_measure_prodMk_left (measurableSet_actualSuccessSet p s₁ hk)).ennreal_toReal

/-- Nonnegativity and unit upper bound for `condFadingProbActual`. -/
theorem condFadingProbActual_bounds (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hk : 0 < k) (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ condFadingProbActual p s₁ k hk x ∧ condFadingProbActual p s₁ k hk x ≤ 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [condFadingProbActual_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Product-space expectation of `actualSuccessSet` equals the `diskSampleMeasure` integral of
`condFadingProbActual`. -/
theorem prod_diskSample_exp_actualSuccessSet {p : NetworkParams} (hp : p.IsPositive)
    {k : ℕ} (hk : 2 ≤ k) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ((diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)).real
        (actualSuccessSet p s₁ k (by omega)) =
      ∫ x, condFadingProbActual p s₁ k (by omega) x ∂diskSampleMeasure s₁ p.radius k :=
  prod_diskSample_exp_eq_integral hp.2.1 s₁ (actualSuccessSet p s₁ k (by omega))
    (measurableSet_actualSuccessSet p s₁ (by omega)) (condFadingProbActual p s₁ k (by omega))
    (measurable_condFadingProbActual p s₁ (by omega)) (condFadingProbActual_bounds p s₁ (by omega))
    (fun _ ↦ rfl)

private lemma state_actual_params_eq {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (s : FadingDiskState) {k : ℕ} (hk : 2 ≤ k)
    (hcnt : s.count = k) (hrecω : s.receiverPos = s₁)
    {x : Fin k → EuclideanSpace ℝ (Fin 2)} {g : Fin k → ℝ}
    (hx : ∀ i : Fin k, x i = s.txPositions ⟨i.1, by omega⟩)
    (hg : ∀ i : Fin k, g i = s.fadingGains ⟨i.1, by omega⟩)
    (hpair : Pairwise (fun i j : Fin k ↦ dist s₁ (x i) ≠ dist s₁ (x j))) :
    linearHarvestedEnergy p s (by omega) =
        p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
          (g (minDistIdx s₁ (by omega) x) *
              (dist s₁ (x (minDistIdx s₁ (by omega) x))) ^ (-p.pathLoss) +
            ∑ i ∈ Finset.univ.erase (minDistIdx s₁ (by omega) x),
              g i * (dist s₁ (x i)) ^ (-p.pathLoss)) ∧
      sir p s (by omega) =
        (g (minDistIdx s₁ (by omega) x) *
            (dist s₁ (x (minDistIdx s₁ (by omega) x))) ^ (-p.pathLoss)) /
          ∑ i ∈ Finset.univ.erase (minDistIdx s₁ (by omega) x),
            g i * (dist s₁ (x i)) ^ (-p.pathLoss) := by
  let i₀ := minDistIdx s₁ (by omega) x
  have hidx : (⟨(nearestIdx s (by omega)).1, by omega⟩ : Fin k) = i₀ :=
    nearestIdx_eq_minDistIdx s₁ s (by omega) hcnt hrecω hx hpair
  have hidx' : nearestIdx s (by omega) = ⟨i₀.1, by omega⟩ :=
    Fin.ext (by simpa using congrArg Fin.val hidx)
  have hsig : signalPower p s (by omega) =
      p.txPower * (g i₀ * (dist s₁ (x i₀)) ^ (-p.pathLoss)) := by
    rw [signalPower_def, nearestDist_def, txDist_def, hrecω, hidx', ← hg i₀, ← hx i₀]; ring
  have hinterf : interferencePower p s (by omega) =
      p.txPower * ∑ i ∈ Finset.univ.erase i₀, g i * (dist s₁ (x i)) ^ (-p.pathLoss) := by
    rw [interferencePower_def]; congr 1
    let e : Fin s.count ≃ Fin k := Fin.castOrderIso hcnt
    refine Finset.sum_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ ?_
    · intro i hi
      rw [Finset.mem_erase] at hi ⊢
      exact ⟨fun h ↦ hi.1 (Fin.ext (by simpa [e, ← hidx] using congrArg Fin.val h)),
        Finset.mem_univ _⟩
    · intro j hj
      rw [Finset.mem_erase] at hj
      refine ⟨e.symm j, Finset.mem_erase.mpr ⟨fun h ↦ hj.1 ?_, Finset.mem_univ _⟩,
        e.apply_symm_apply j⟩
      have hj_eq : j = e (nearestIdx s (by omega)) :=
        (e.apply_symm_apply j).symm.trans (congrArg e h)
      rw [hj_eq]; exact Fin.ext (by simp [e, ← hidx])
    · intro i _
      have hi_eq : (⟨(e i).1, by omega⟩ : Fin s.count) = i := Fin.ext rfl
      rw [txDist_def, hrecω, hg (e i), hx (e i), hi_eq]
  refine ⟨?_, ?_⟩
  · rw [linearHarvestedEnergy_def, totalReceivedPower_def, hsig, hinterf]; ring
  · rw [sir_def, hsig, hinterf, mul_div_mul_left _ _ hp.2.2.2.1.ne']

/-- Poisson-mixture decomposition for the exact Joint Success Probability `jointSuccessProb`:
whenever `(state ·).count` is $\mathrm{Poisson}(\lambda\pi R^2)$ and conditionally on
`count = k ≥ 2` the transmitter locations and fading gains follow
`(diskSampleMeasure s₁ R k).prod (Measure.pi fun _ ↦ expMeasure 1)`, `jointSuccessProb` equals
the Poisson mixture over $k \ge 2$ of the `diskSampleMeasure` integrals of
`condFadingProbActual`. -/
theorem jointSuccessProb_eq_tsum_diskSampleMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {state : Ω → FadingDiskState}
    {p : NetworkParams} (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hrec : ∀ᵐ ω ∂P, (state ω).receiverPos = s₁)
    (hcount_meas : Measurable (fun ω ↦ (state ω).count))
    (htx_meas : ∀ k, 2 ≤ k → Measurable (txVecOfCount s₁ state k))
    (hgains_meas : ∀ k, 2 ≤ k → Measurable (gainsVecOfCount state k))
    (hcount : HasLaw (fun ω ↦ (state ω).count) (poissonMeasure (diskMeanNNReal p.lam p.radius)) P)
    (hcond : ∀ k, 2 ≤ k →
      (P[|{ω | (state ω).count = k}]).map
        (fun ω ↦ (txVecOfCount s₁ state k ω, gainsVecOfCount state k ω)) =
      (diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)) :
    jointSuccessProb P state p =
      ∑' k : ℕ, if hk : 2 ≤ k then
        diskPoissonPMF p.lam p.radius k *
          ∫ x, condFadingProbActual p s₁ k (by omega) x ∂diskSampleMeasure s₁ p.radius k
      else 0 := by
  let E : Set Ω := {ω | ∃ h : 2 ≤ (state ω).count,
    p.energyThreshold < linearHarvestedEnergy p (state ω) (by omega) ∧
      sirThreshold p < sir p (state ω) (by omega)}
  rw [jointSuccessProb_def]
  change P.real E = _
  rw [probReal_count_event_eq_tsum hp s₁ hrec hcount_meas htx_meas hgains_meas hcount hcond E
      (fun k _ ↦ actualSuccessSet p s₁ k (by omega))
      (fun k _ ↦ measurableSet_actualSuccessSet p s₁ (by omega))
      (fun _ ⟨h2, _⟩ ↦ h2) ?_]
  · refine tsum_congr fun k ↦ ?_
    by_cases hk : 2 ≤ k
    · rw [dite_eq_left hk, dite_eq_left hk, prod_diskSample_exp_actualSuccessSet hp hk s₁]
    · rw [dite_eq_right hk, dite_eq_right hk]
  · intro k hk ω hcnt hrecω _ hpair
    have hr := state_actual_params_eq hp s₁ (state ω) hk hcnt hrecω
      (x := txVecOfCount s₁ state k ω) (g := gainsVecOfCount state k ω)
      (fun i ↦ by rw [txVecOfCount_apply, dite_eq_left hcnt])
      (fun i ↦ by rw [gainsVecOfCount_apply, dite_eq_left hcnt]) hpair
    rw [actualSuccessSet_def]
    exact ⟨fun ⟨_, hE, hS⟩ ↦ ⟨hr.1 ▸ hE, hr.2 ▸ hS⟩,
      fun ⟨hE, hS⟩ ↦ ⟨by omega, hr.1.symm ▸ hE, hr.2.symm ▸ hS⟩⟩

private lemma ae_pos_expMeasure_pi (k : ℕ) :
    ∀ᵐ g : Fin k → ℝ ∂(Measure.pi fun _ : Fin k ↦ expMeasure 1), ∀ i : Fin k, 0 < g i := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [ae_all_iff]
  exact fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ expMeasure 1) i
    ).quasiMeasurePreserving.ae (ae_pos_expMeasure 1)

private lemma ae_ne_of_erase_expMeasure_pi {k : ℕ} (i₀ : Fin k)
    (ψ : (↥(Finset.univ.erase i₀) → ℝ) → ℝ) (hψ : Measurable ψ) :
    ∀ᵐ g : Fin k → ℝ ∂(Measure.pi fun _ : Fin k ↦ expMeasure 1),
      g i₀ ≠ ψ (fun j ↦ g j.1) := by
  let ν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let S : Finset (Fin k) := {i₀}
  let T : Finset (Fin k) := Finset.univ.erase i₀
  have hind : iIndepFun (fun i (g : Fin k → ℝ) ↦ g i) ν :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hind_comp : IndepFun (fun g : Fin k → ℝ ↦ g i₀)
      (fun g : Fin k → ℝ ↦ ψ (fun j : T ↦ g j.1)) ν :=
    (hind.indepFun_finset S T (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ _))
      fun i ↦ measurable_pi_apply i).comp
      (measurable_pi_apply (⟨i₀, Finset.mem_singleton_self i₀⟩ : S)) hψ
  have hm2 : Measurable (fun g : Fin k → ℝ ↦ ψ (fun j : T ↦ g j.1)) :=
    hψ.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  let μ2 : Measure ℝ := ν.map (fun g : Fin k → ℝ ↦ ψ (fun j : T ↦ g j.1))
  let _ : IsProbabilityMeasure μ2 :=
    ⟨by dsimp [μ2]; rw [Measure.map_apply hm2 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlaw_pair := (indepFun_iff_hasLaw_prodMk_prod
    (measurePreserving_eval (fun _ : Fin k ↦ expMeasure 1) i₀).hasLaw
    ⟨hm2.aemeasurable, rfl⟩).mp hind_comp
  let D : Set (ℝ × ℝ) := {q | q.1 = q.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hprod0 : ((expMeasure 1).prod μ2) D = 0 := by
    rw [Measure.prod_apply_symm hD]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hD)).mpr ?_
    filter_upwards with y
    have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' D = {y} := by ext x; simp [D]
    rw [hpre, measure_singleton]; rfl
  rw [← hlaw_pair.map_eq, Measure.map_apply ((measurable_pi_apply i₀).prodMk hm2) hD] at hprod0
  rw [ae_iff]
  have hset : {g : Fin k → ℝ | ¬ g i₀ ≠ ψ (fun j : T ↦ g j.1)} =
      (fun g : Fin k → ℝ ↦ (g i₀, ψ (fun j : T ↦ g j.1))) ⁻¹' D := by
    ext g; simp [D]
  rw [hset]; exact hprod0

private lemma continuousAt_sirThreshold_slotFraction_bridge {p : NetworkParams} (hp : p.IsPositive)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun ξ : ℝ ↦ sirThreshold (p.withSlotFraction ξ)) ξ₀ := by
  have heq : (fun ξ : ℝ ↦ sirThreshold (p.withSlotFraction ξ)) =
      fun ξ : ℝ ↦ (2 : ℝ) ^ (p.packetBits / ((1 - ξ) * p.slotDuration) / p.bandwidth) - 1 := by
    ext ξ; rw [sirThreshold_def, requiredRate_def]
    simp only [NetworkParams.withSlotFraction_bandwidth, NetworkParams.withSlotFraction_packetBits,
      NetworkParams.withSlotFraction_slotFraction, NetworkParams.withSlotFraction_slotDuration]
  rw [heq]
  refine (ContinuousAt.rpow continuousAt_const ?_ (Or.inl (by norm_num))).sub continuousAt_const
  refine ContinuousAt.div ?_ continuousAt_const hp.2.2.2.2.2.2.2.2.2.1.ne'
  exact ContinuousAt.div continuousAt_const
    ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
    (mul_ne_zero (sub_ne_zero.mpr hξ₀.2.ne') hp.2.2.2.2.2.2.1.ne')

/-- Continuity of `condFadingProbActual (p.withSlotFraction ·) s₁ k (by omega) x` at every
$\xi_0 \in (0, 1)$ whenever all transmitters lie at strictly positive distance from `s₁` and
$k \ge 2$. -/
theorem continuousAt_condFadingProbActual_slotFraction {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 2 ≤ k)
    {x : Fin k → EuclideanSpace ℝ (Fin 2)} (hx : ∀ i : Fin k, 0 < dist s₁ (x i))
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun ξ : ℝ ↦ condFadingProbActual (p.withSlotFraction ξ) s₁ k (by omega) x)
      ξ₀ := by
  classical
  have hk0 : 0 < k := by omega
  let ν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let i₀ : Fin k := minDistIdx s₁ hk0 x
  let cSig : ℝ := (dist s₁ (x i₀)) ^ (-p.pathLoss)
  have hcSig : 0 < cSig := Real.rpow_pos_of_pos (hx i₀) _
  let T : Finset (Fin k) := Finset.univ.erase i₀
  let interfOf : (T → ℝ) → ℝ := fun w ↦ ∑ j : T, w j * (dist s₁ (x j.1)) ^ (-p.pathLoss)
  let interf : (Fin k → ℝ) → ℝ := fun g ↦ ∑ i ∈ T, g i * (dist s₁ (x i)) ^ (-p.pathLoss)
  have hinterf_eq : ∀ g : Fin k → ℝ, interf g = interfOf (fun j ↦ g j.1) :=
    fun g ↦ (Finset.sum_coe_sort T (fun i ↦ g i * (dist s₁ (x i)) ^ (-p.pathLoss))).symm
  have hm_interfOf : Measurable interfOf :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
  let θE : ℝ → (Fin k → ℝ) → ℝ := fun ξ g ↦
    (p.energyThreshold / (p.efficiency * ξ * p.slotDuration * p.txPower) - interf g) / cSig
  let θS : ℝ → (Fin k → ℝ) → ℝ := fun ξ g ↦
    (sirThreshold (p.withSlotFraction ξ) * interf g) / cSig
  have hiff : ∀ {ξ : ℝ}, ξ ∈ Set.Ioo (0 : ℝ) 1 → ∀ {g : Fin k → ℝ}, (∀ i : Fin k, 0 < g i) →
      ((x, g) ∈ actualSuccessSet (p.withSlotFraction ξ) s₁ k hk0 ↔
        θE ξ g < g i₀ ∧ θS ξ g < g i₀) := by
    intro ξ hξ g hg
    have ⟨_, _, _, hPt, hη, _, hτ, _, _, _, _, _⟩ := hp
    have hfac : 0 < p.efficiency * ξ * p.slotDuration * p.txPower :=
      mul_pos (mul_pos (mul_pos hη hξ.1) hτ) hPt
    have hTne : T.Nonempty := Finset.card_pos.mp (by
      dsimp [T]; rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin]; omega)
    have hint_pos : 0 < interf g :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hg i) (Real.rpow_pos_of_pos (hx i) _)) hTne
    rw [actualSuccessSet_def]
    simp only [Set.mem_ofPred_eq, NetworkParams.withSlotFraction_energyThreshold,
      NetworkParams.withSlotFraction_efficiency, NetworkParams.withSlotFraction_slotFraction,
      NetworkParams.withSlotFraction_slotDuration, NetworkParams.withSlotFraction_txPower,
      NetworkParams.withSlotFraction_pathLoss]
    change (p.energyThreshold < p.efficiency * ξ * p.slotDuration * p.txPower *
        (g i₀ * cSig + interf g) ∧
      sirThreshold (p.withSlotFraction ξ) < (g i₀ * cSig) / interf g) ↔
      θE ξ g < g i₀ ∧ θS ξ g < g i₀
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
    · rwa [← div_lt_iff₀' hfac, ← sub_lt_iff_lt_add, ← div_lt_iff₀ hcSig] at h1
    · rwa [lt_div_iff₀ hint_pos, ← div_lt_iff₀ hcSig] at h2
    · rwa [← div_lt_iff₀' hfac, ← sub_lt_iff_lt_add, ← div_lt_iff₀ hcSig]
    · rwa [lt_div_iff₀ hint_pos, ← div_lt_iff₀ hcSig]
  have hcontE : ∀ g : Fin k → ℝ, ContinuousAt (fun ξ ↦ θE ξ g) ξ₀ := fun g ↦
    ((ContinuousAt.div continuousAt_const
      (((continuousAt_const.mul continuousAt_id).mul continuousAt_const).mul continuousAt_const)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hp.2.2.2.2.1.ne' hξ₀.1.ne')
        hp.2.2.2.2.2.2.1.ne') hp.2.2.2.1.ne')).sub continuousAt_const).div_const cSig
  have hcontS : ∀ g : Fin k → ℝ, ContinuousAt (fun ξ ↦ θS ξ g) ξ₀ := fun g ↦
    ((continuousAt_sirThreshold_slotFraction_bridge hp hξ₀).mul_const (interf g)).div_const cSig
  have haeE : ∀ᵐ g ∂ν, g i₀ ≠ θE ξ₀ g := by
    let ψE : (T → ℝ) → ℝ := fun w ↦
      (p.energyThreshold / (p.efficiency * ξ₀ * p.slotDuration * p.txPower) - interfOf w) / cSig
    filter_upwards [ae_ne_of_erase_expMeasure_pi i₀ ψE
      (((measurable_const.div measurable_const).sub hm_interfOf).div_const cSig)] with g hg
    dsimp only [ψE] at hg; rwa [← hinterf_eq] at hg
  have haeS : ∀ᵐ g ∂ν, g i₀ ≠ θS ξ₀ g := by
    let ψS : (T → ℝ) → ℝ := fun w ↦ (sirThreshold (p.withSlotFraction ξ₀) * interfOf w) / cSig
    filter_upwards [ae_ne_of_erase_expMeasure_pi i₀ ψS
      ((measurable_const.mul hm_interfOf).div_const cSig)] with g hg
    dsimp only [ψS] at hg; rwa [← hinterf_eq] at hg
  let S : ℝ → Set (Fin k → ℝ) :=
    fun ξ ↦ {g : Fin k → ℝ | (x, g) ∈ actualSuccessSet (p.withSlotFraction ξ) s₁ k hk0}
  have hS_meas : ∀ ξ : ℝ, MeasurableSet (S ξ) := fun ξ ↦
    (measurable_const.prodMk measurable_id)
      (measurableSet_actualSuccessSet (p.withSlotFraction ξ) s₁ hk0)
  have heq_int : ∀ ξ : ℝ, condFadingProbActual (p.withSlotFraction ξ) s₁ k hk0 x =
      ∫ g : Fin k → ℝ, (S ξ).indicator 1 g ∂ν :=
    fun ξ ↦ by rw [condFadingProbActual_def]; exact (MeasureTheory.integral_indicator_one
      (hS_meas ξ)).symm
  change Tendsto (fun ξ : ℝ ↦ condFadingProbActual (p.withSlotFraction ξ) s₁ k hk0 x) (𝓝 ξ₀)
    (𝓝 (condFadingProbActual (p.withSlotFraction ξ₀) s₁ k hk0 x))
  simp_rw [heq_int]
  refine MeasureTheory.tendsto_integral_filter_of_norm_le_const
    (Filter.Eventually.of_forall fun ξ ↦
      (measurable_const.indicator (hS_meas ξ)).aestronglyMeasurable)
    ⟨1, Filter.Eventually.of_forall fun ξ ↦ Filter.Eventually.of_forall fun g ↦ by
      rw [Set.indicator_apply]; split_ifs <;> simp⟩ ?_
  filter_upwards [ae_pos_expMeasure_pi k, haeE, haeS] with g hg_pos hneE hneS
  by_cases hg0 : g ∈ S ξ₀
  · obtain ⟨hE0, hS0⟩ := (hiff hξ₀ hg_pos).mp hg0
    have hev : ∀ᶠ ξ in 𝓝 ξ₀, g ∈ S ξ := by
      filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2,
        (hcontE g).tendsto.eventually (Iio_mem_nhds hE0),
        (hcontS g).tendsto.eventually (Iio_mem_nhds hS0)] with ξ hξ hE hS
      exact (hiff hξ hg_pos).mpr ⟨hE, hS⟩
    rw [Set.indicator_of_mem hg0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with ξ hξ; exact (Set.indicator_of_mem hξ 1).symm
  · have hg0' : ¬ ((x, g) ∈ actualSuccessSet (p.withSlotFraction ξ₀) s₁ k hk0) := hg0
    rw [hiff hξ₀ hg_pos, not_and_or, not_lt, not_lt] at hg0'
    have hev_not : ∀ᶠ ξ in 𝓝 ξ₀, g ∉ S ξ := by
      rcases hg0' with hleE | hleS
      · filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2,
          (hcontE g).tendsto.eventually (Ioi_mem_nhds (lt_of_le_of_ne hleE hneE))] with ξ hξ hE hgξ
        exact absurd ((hiff hξ hg_pos).mp hgξ).1 (not_lt_of_gt hE)
      · filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2,
          (hcontS g).tendsto.eventually (Ioi_mem_nhds (lt_of_le_of_ne hleS hneS))] with ξ hξ hS hgξ
        exact absurd ((hiff hξ hg_pos).mp hgξ).2 (not_lt_of_gt hS)
    rw [Set.indicator_of_notMem hg0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_not] with ξ hξ; exact (Set.indicator_of_notMem hξ 1).symm

end Papers.arxiv_2501_10743
