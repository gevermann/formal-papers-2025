module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2512_06294.ReactionProcess
public import TauCeti.Probability.Distributions.Exponential.Basic

import TauCeti.Probability.Independence.InfinitePi

/-!
# Pure Degradation Realization and Closed-Form Moments

Analytical running example (`S → ∅`) with an explicit infinite-product exponential lifetime
probability-space realization, sample-path regularity and measurability, and closed-form
binomial, first-moment, and second-moment identities under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.pureDegradationNetwork`, `pureDegradationMeasure`,
  `pureDegradationCount`, `pureDegradationState`: pure degradation network and its genuine
  `Measure.infinitePi` sample-path realization.
* `Papers.arxiv_2512_06294.expSeqMeasure`, `IsGoodDeathSample`,
  `isReactionTrajectory_of_good`, `countingIntegral_eq_sum_of_good`,
  `measurable_uncurry_pureDegradationCount`, `measurable_uncurry_pureDegradationState`:
  sample-path regularity, jump-integral reduction, and joint measurability for the realization.
* `Papers.arxiv_2512_06294.expectedOutput_pureDegradation`,
  `pureDegradation_first_moment`, `pureDegradation_second_moment`:
  exact binomial expansion and closed-form first and second moments.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Lines 711–735, Equations (`eq:pure_death_first_moment`) and (`eq:pure_death_second_moment`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

section PureDegradation

/-- Analytical running example: pure degradation network `S → ∅` with single species (`N = 1`),
single reaction (`M = 1`), and linear mass-action propensity `λ(x) = θ x_0`. -/
def pureDegradationNetwork (θ : ℝ) (hθ : 0 ≤ θ) : StochasticReactionNetwork 1 1 where
  reactant _ _ := 1
  product _ _ := 0
  propensity _ x := θ * (x 0 : ℝ)
  propensity_nonneg _ x := mul_nonneg hθ (Nat.cast_nonneg (x 0))
  propensity_eq_zero_of_neg _ x i hneg := by
    rw [Subsingleton.elim i 0] at hneg
    have hx0 : x 0 = 0 := by omega
    simp [hx0]

/-- Reactant stoichiometric coefficient of `pureDegradationNetwork` equals `1`. -/
@[simp]
theorem pureDegradationNetwork_reactant (θ : ℝ) (hθ : 0 ≤ θ) (k : Fin 1) (i : Fin 1) :
    (pureDegradationNetwork θ hθ).reactant k i = 1 := by rfl

/-- Product stoichiometric coefficient of `pureDegradationNetwork` equals `0`. -/
@[simp]
theorem pureDegradationNetwork_product (θ : ℝ) (hθ : 0 ≤ θ) (k : Fin 1) (i : Fin 1) :
    (pureDegradationNetwork θ hθ).product k i = 0 := by rfl

/-- Reaction propensity of `pureDegradationNetwork` at state `x` equals `θ x_0`. -/
@[simp]
theorem pureDegradationNetwork_propensity (θ : ℝ) (hθ : 0 ≤ θ) (k : Fin 1) (x : Fin 1 → ℕ) :
    (pureDegradationNetwork θ hθ).propensity k x = θ * (x 0 : ℝ) := by rfl

/-- Net stoichiometric vector of `pureDegradationNetwork` equals `-1`. -/
@[simp]
theorem pureDegradationNetwork_stoich (θ : ℝ) (hθ : 0 ≤ θ) (k : Fin 1) :
    (pureDegradationNetwork θ hθ).stoich k = fun _ ↦ -1 := by
  ext i
  simp

/-- Coordinate evaluation of the stoichiometric vector of `pureDegradationNetwork`. -/
theorem pureDegradationNetwork_stoich_apply (θ : ℝ) (hθ : 0 ≤ θ) (k : Fin 1) (i : Fin 1) :
    (pureDegradationNetwork θ hθ).stoich k i = -1 := by
  simp

/-- Post-jump target map of `pureDegradationNetwork` decrements the molecule count by `1`. -/
@[simp]
theorem pureDegradationNetwork_jumpTarget (θ : ℝ) (hθ : 0 ≤ θ) (k : Fin 1) :
    (pureDegradationNetwork θ hθ).jumpTarget k = fun x _ ↦ x 0 - 1 := by
  ext x i
  rw [Subsingleton.elim i 0]
  simp only [StochasticReactionNetwork.jumpTarget_apply, pureDegradationNetwork_stoich,
    displaceState_apply]
  omega

/-- Pointwise evaluation of `jumpTarget` for `pureDegradationNetwork`. -/
theorem pureDegradationNetwork_jumpTarget_apply (θ : ℝ) (hθ : 0 ≤ θ) (k : Fin 1)
    (x : Fin 1 → ℕ) :
    (pureDegradationNetwork θ hθ).jumpTarget k x = fun _ ↦ x 0 - 1 := by
  ext i
  rw [Subsingleton.elim i 0]
  simp only [StochasticReactionNetwork.jumpTarget_apply, pureDegradationNetwork_stoich,
    displaceState_apply]
  omega

/-- Sample space `(Fin 1 → ℕ) × (ℕ → ℝ)` carrying deterministic initial count and i.i.d.
exponential molecule lifetimes. -/
abbrev PureDeathSample : Type := (Fin 1 → ℕ) × (ℕ → ℝ)

/-- Initial-state law `δ_x ⊗ ⨂_{j ∈ ℕ} Exp(θ)` on `(Fin 1 → ℕ) × (ℕ → ℝ)` realizing the pure
degradation process starting at `x`. -/
noncomputable def pureDegradationMeasure (θ : ℝ) (x : Fin 1 → ℕ) :
    Measure ((Fin 1 → ℕ) × (ℕ → ℝ)) :=
  (Measure.dirac x).prod (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure θ)

/-- Definitional expansion of `pureDegradationMeasure`. -/
theorem pureDegradationMeasure_def (θ : ℝ) (x : Fin 1 → ℕ) :
    pureDegradationMeasure θ x =
      (Measure.dirac x).prod (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure θ) := by
  rfl

/-- Reaction counting process `R(t, ω)` counting how many of the initial `ω.1 0` molecules have
strictly positive death times in `(0, t]`. -/
noncomputable def pureDegradationCount (_ : Fin 1) (t : ℝ)
    (ω : (Fin 1 → ℕ) × (ℕ → ℝ)) : ℕ :=
  if t ≤ 0 then 0
  else ((Finset.range (ω.1 0)).filter (fun j ↦ 0 < ω.2 j ∧ ω.2 j ≤ t)).card

/-- Definitional expansion of `pureDegradationCount`. -/
theorem pureDegradationCount_def (k : Fin 1) (t : ℝ) (ω : (Fin 1 → ℕ) × (ℕ → ℝ)) :
    pureDegradationCount k t ω =
      if t ≤ 0 then 0
      else ((Finset.range (ω.1 0)).filter (fun j ↦ 0 < ω.2 j ∧ ω.2 j ≤ t)).card := by rfl

/-- Abundance process `X(t, ω) = ω.1 0 - R(t, ω)` for the pure degradation realization. -/
noncomputable def pureDegradationState (t : ℝ)
    (ω : (Fin 1 → ℕ) × (ℕ → ℝ)) : Fin 1 → ℕ :=
  fun _ ↦ ω.1 0 - pureDegradationCount 0 t ω

/-- Definitional expansion of `pureDegradationState`. -/
theorem pureDegradationState_def (t : ℝ) (ω : (Fin 1 → ℕ) × (ℕ → ℝ)) :
    pureDegradationState t ω = fun _ ↦ ω.1 0 - pureDegradationCount 0 t ω := by rfl

/-- Coordinate evaluation of `pureDegradationState`. -/
@[simp]
theorem pureDegradationState_apply (t : ℝ) (ω : (Fin 1 → ℕ) × (ℕ → ℝ)) (i : Fin 1) :
    pureDegradationState t ω i = ω.1 0 - pureDegradationCount 0 t ω := by rfl

/-- Infinite product `⨂_{j ∈ ℕ} Exp(θ)` of i.i.d. exponential lifetime laws on `ℕ → ℝ`. -/
noncomputable def expSeqMeasure (θ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure θ

/-- Definitional expansion of `expSeqMeasure`. -/
theorem expSeqMeasure_def (θ : ℝ) :
    expSeqMeasure θ = Measure.infinitePi fun _ : ℕ ↦ expMeasure θ := by rfl

/-- For `θ > 0`, `expSeqMeasure θ` is a probability measure on `ℕ → ℝ`. -/
theorem isProbabilityMeasure_expSeqMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (expSeqMeasure θ) := by
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  rw [expSeqMeasure_def]
  infer_instance

/-- Factorization of `pureDegradationMeasure θ x` as `(Measure.dirac x).prod (expSeqMeasure θ)`. -/
theorem pureDegradationMeasure_eq_prod (θ : ℝ) (x : Fin 1 → ℕ) :
    pureDegradationMeasure θ x = (Measure.dirac x).prod (expSeqMeasure θ) := by
  rw [pureDegradationMeasure_def, expSeqMeasure_def]

/-- For `θ > 0`, `pureDegradationMeasure θ x` is a probability measure on `PureDeathSample`. -/
theorem isProbabilityMeasure_pureDegradationMeasure {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ) :
    IsProbabilityMeasure (pureDegradationMeasure θ x) := by
  have : IsProbabilityMeasure (expSeqMeasure θ) := isProbabilityMeasure_expSeqMeasure hθ
  rw [pureDegradationMeasure_eq_prod]
  infer_instance

/-- `pureDegradationMeasure θ x` equals the pushforward of `expSeqMeasure θ` under `τ ↦ (x, τ)`. -/
theorem pureDegradationMeasure_eq_map {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ) :
    pureDegradationMeasure θ x = (expSeqMeasure θ).map (fun τ ↦ (x, τ)) := by
  have : IsProbabilityMeasure (expSeqMeasure θ) := isProbabilityMeasure_expSeqMeasure hθ
  rw [pureDegradationMeasure_eq_prod]
  refine Measure.prod_eq (μ := Measure.dirac x) (ν := expSeqMeasure θ) fun s t hs ht ↦ ?_
  have hm_mk : Measurable (fun τ : ℕ → ℝ ↦ (x, τ)) := by fun_prop
  rw [Measure.map_apply hm_mk (hs.prod ht)]
  by_cases hx : x ∈ s
  · have hpre : (fun τ : ℕ → ℝ ↦ (x, τ)) ⁻¹' (s ×ˢ t) = t := by ext τ; simp [hx]
    simp [hpre, Measure.dirac_apply' x hs, Set.indicator_of_mem hx]
  · have hpre : (fun τ : ℕ → ℝ ↦ (x, τ)) ⁻¹' (s ×ˢ t) = ∅ := by ext τ; simp [hx]
    simp [hpre, Measure.dirac_apply' x hs, Set.indicator_of_notMem hx]

/-- Regularity predicate on sample paths `ω` starting at `x`: initial state equals `x`, the first
`x 0` molecule death times are strictly positive, and they are pairwise distinct. -/
def IsGoodDeathSample (x : Fin 1 → ℕ) (ω : (Fin 1 → ℕ) × (ℕ → ℝ)) : Prop :=
  ω.1 = x ∧ (∀ j ∈ Finset.range (x 0), 0 < ω.2 j) ∧
    (Finset.range (x 0) : Set ℕ).Pairwise fun i j ↦ ω.2 i ≠ ω.2 j

/-- Definitional expansion of `IsGoodDeathSample`. -/
theorem isGoodDeathSample_def (x : Fin 1 → ℕ) (ω : (Fin 1 → ℕ) × (ℕ → ℝ)) :
    IsGoodDeathSample x ω =
      (ω.1 = x ∧ (∀ j ∈ Finset.range (x 0), 0 < ω.2 j) ∧
        (Finset.range (x 0) : Set ℕ).Pairwise fun i j ↦ ω.2 i ≠ ω.2 j) := by rfl

/-- Characterization of `IsGoodDeathSample` as an equivalence. -/
@[simp]
theorem isGoodDeathSample_iff (x : Fin 1 → ℕ) (ω : (Fin 1 → ℕ) × (ℕ → ℝ)) :
    IsGoodDeathSample x ω ↔
      ω.1 = x ∧ (∀ j ∈ Finset.range (x 0), 0 < ω.2 j) ∧
        (Finset.range (x 0) : Set ℕ).Pairwise fun i j ↦ ω.2 i ≠ ω.2 j := by rfl

/-- Under `pureDegradationMeasure θ x` with `θ > 0`, almost every sample path satisfies
`IsGoodDeathSample x`. -/
theorem ae_isGoodDeathSample {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ) :
    ∀ᵐ ω ∂(pureDegradationMeasure θ x), IsGoodDeathSample x ω := by
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  have : IsProbabilityMeasure (expSeqMeasure θ) := isProbabilityMeasure_expSeqMeasure hθ
  rw [pureDegradationMeasure_def]
  change ∀ᵐ ω ∂((Measure.dirac x).prod (expSeqMeasure θ)), IsGoodDeathSample x ω
  have h1 : ∀ᵐ ω ∂((Measure.dirac x).prod (expSeqMeasure θ)), ω.1 = x := by
    have hdir : ∀ᵐ y ∂(Measure.dirac x), y = x := by simp
    exact (Measure.quasiMeasurePreserving_fst (μ := Measure.dirac x)
      (ν := expSeqMeasure θ)).ae hdir
  have hpos_seq : ∀ᵐ τ ∂(expSeqMeasure θ), ∀ j ∈ Finset.range (x 0), 0 < τ j := by
    rw [eventually_all_finset]
    intro j _
    have hlaw : HasLaw (fun τ : ℕ → ℝ ↦ τ j) (expMeasure θ) (expSeqMeasure θ) :=
      ⟨(measurable_pi_apply j).aemeasurable, by
        rw [expSeqMeasure_def]
        exact Measure.infinitePi_map_eval _ j⟩
    exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw
  have hpair_seq : ∀ᵐ τ ∂(expSeqMeasure θ),
      (Finset.range (x 0) : Set ℕ).Pairwise fun i j ↦ τ i ≠ τ j := by
    have hall : ∀ᵐ τ ∂(expSeqMeasure θ),
        ∀ i ∈ Finset.range (x 0), ∀ j ∈ Finset.range (x 0), i ≠ j → τ i ≠ τ j := by
      rw [eventually_all_finset]
      intro i _
      rw [eventually_all_finset]
      intro j _
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij, expSeqMeasure_def] using TauCeti.Probability.ae_eval_ne_eval_infinitePi
          (fun _ : ℕ ↦ expMeasure θ) hij
    filter_upwards [hall] with τ hτ i hi j hj hij
    exact hτ i hi j hj hij
  filter_upwards [h1,
    (Measure.quasiMeasurePreserving_snd (μ := Measure.dirac x)
      (ν := expSeqMeasure θ)).ae hpos_seq,
    (Measure.quasiMeasurePreserving_snd (μ := Measure.dirac x)
      (ν := expSeqMeasure θ)).ae hpair_seq] with ω hω1 hω2 hω3
  exact (isGoodDeathSample_iff x ω).mpr ⟨hω1, hω2, hω3⟩

/-- For a good death sample `ω`, `pureDegradationCount k t ω` counts the initial molecules with
death times `≤ t`. -/
theorem count_eq_card_le_of_good {x : Fin 1 → ℕ} {ω : (Fin 1 → ℕ) × (ℕ → ℝ)}
    (hω : IsGoodDeathSample x ω) (k : Fin 1) (t : ℝ) :
    pureDegradationCount k t ω = ((Finset.range (x 0)).filter (fun j ↦ ω.2 j ≤ t)).card := by
  classical
  rw [isGoodDeathSample_iff] at hω
  rw [pureDegradationCount_def, hω.1]
  split_ifs with ht
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    linarith [hω.2.1 j hj]
  · congr 1
    refine Finset.filter_congr fun j hj ↦ ?_
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω.2.1 j hj, h⟩⟩

/-- For a good death sample `ω` and `t ≥ 0`, `pureDegradationState t ω 0` counts the initial
molecules with death times strictly greater than `t`. -/
theorem state_eq_card_gt_of_good {x : Fin 1 → ℕ} {ω : (Fin 1 → ℕ) × (ℕ → ℝ)}
    (hω : IsGoodDeathSample x ω) {t : ℝ} (ht : 0 ≤ t) :
    pureDegradationState t ω 0 = ((Finset.range (x 0)).filter (fun j ↦ t < ω.2 j)).card := by
  classical
  have hω1 : ω.1 = x := ((isGoodDeathSample_iff x ω).mp hω).1
  rw [pureDegradationState_apply, hω1, count_eq_card_le_of_good hω 0 t]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.range (x 0)) (fun j ↦ ω.2 j ≤ t)
  have hneg : (Finset.range (x 0)).filter (fun j ↦ ¬ ω.2 j ≤ t) =
      (Finset.range (x 0)).filter (fun j ↦ t < ω.2 j) :=
    Finset.filter_congr fun _ _ ↦ not_le
  rw [hneg, Finset.card_range] at hpart
  have _ := ht
  omega

/-- For a good death sample `ω`, the left limit `leftCount (pureDegradationCount k · ω) s` counts
the initial molecules with death times strictly less than `s`. -/
theorem leftCount_eq_card_lt_of_good {x : Fin 1 → ℕ} {ω : (Fin 1 → ℕ) × (ℕ → ℝ)}
    (hω : IsGoodDeathSample x ω) (k : Fin 1) (s : ℝ) :
    leftCount (pureDegradationCount k · ω) s =
      ((Finset.range (x 0)).filter (fun j ↦ ω.2 j < s)).card := by
  classical
  rw [leftCount_def]
  let S_lt := (Finset.range (x 0)).filter (fun j ↦ ω.2 j < s)
  have hbdd : ∀ y ∈ (pureDegradationCount k · ω) '' Set.Iio s, y ≤ S_lt.card := by
    rintro _ ⟨u, hu : u < s, rfl⟩
    dsimp only
    rw [count_eq_card_le_of_good hω k u]
    exact Finset.card_le_card fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, lt_of_le_of_lt hj.2 hu⟩
  have hne_img : ((pureDegradationCount k · ω) '' Set.Iio s).Nonempty :=
    ⟨pureDegradationCount k (s - 1) ω, ⟨s - 1, sub_lt_self s zero_lt_one, rfl⟩⟩
  apply le_antisymm (csSup_le hne_img hbdd)
  by_cases hS : S_lt.Nonempty
  · let u := S_lt.sup' hS ω.2
    have hu_lt : u < s := (Finset.sup'_lt_iff hS).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
    refine le_trans ?_ (le_csSup ⟨S_lt.card, hbdd⟩ ⟨u, hu_lt, rfl⟩)
    dsimp only
    rw [count_eq_card_le_of_good hω k u]
    exact Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, Finset.le_sup' ω.2 hj⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- For a good death sample `ω`, `countingJump (pureDegradationCount k · ω) s` counts the initial
molecules with death times equal to `s`. -/
theorem countingJump_eq_card_eq_of_good {x : Fin 1 → ℕ} {ω : (Fin 1 → ℕ) × (ℕ → ℝ)}
    (hω : IsGoodDeathSample x ω) (k : Fin 1) (s : ℝ) :
    countingJump (pureDegradationCount k · ω) s =
      ((Finset.range (x 0)).filter (fun j ↦ ω.2 j = s)).card := by
  classical
  rw [countingJump_apply, count_eq_card_le_of_good hω k s, leftCount_eq_card_lt_of_good hω k s]
  let S_le := (Finset.range (x 0)).filter (fun j ↦ ω.2 j ≤ s)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := S_le) (fun j ↦ ω.2 j < s)
  have h1 : S_le.filter (fun j ↦ ω.2 j < s) = (Finset.range (x 0)).filter (fun j ↦ ω.2 j < s) := by
    ext j
    simp only [S_le, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  have h2 : S_le.filter (fun j ↦ ¬ ω.2 j < s) =
      (Finset.range (x 0)).filter (fun j ↦ ω.2 j = s) := by
    ext j
    simp only [S_le, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, le_antisymm h.1.2 (not_lt.mp h.2)⟩,
      fun h ↦ ⟨⟨h.1, h.2.le⟩, not_lt.mpr h.2.ge⟩⟩
  rw [h1, h2] at hpart
  have hsub : (Finset.range (x 0)).filter (fun j ↦ ω.2 j < s) ⊆ S_le :=
    fun j hj ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.le⟩
  have hcard_le : ((Finset.range (x 0)).filter (fun j ↦ ω.2 j < s)).card ≤ S_le.card :=
    Finset.card_le_card hsub
  dsimp only [S_le] at hpart hcard_le ⊢
  omega

/-- Every good death sample path `ω` starting at `x` satisfies `IsReactionTrajectory` for
`pureDegradationNetwork θ hθ.le`. -/
theorem isReactionTrajectory_of_good {θ : ℝ} (hθ : 0 < θ) {x : Fin 1 → ℕ}
    {ω : (Fin 1 → ℕ) × (ℕ → ℝ)} (hω : IsGoodDeathSample x ω) :
    IsReactionTrajectory (pureDegradationNetwork θ hθ.le) x (pureDegradationState · ω)
      (fun k t ↦ pureDegradationCount k t ω) where
  state_nonpos t ht := by
    have hω1 : ω.1 = x := ((isGoodDeathSample_iff x ω).mp hω).1
    ext i
    rw [Subsingleton.elim i 0, pureDegradationState_apply, hω1, pureDegradationCount_def,
      ite_eq_left_iff.mpr fun h ↦ (h ht).elim, Nat.sub_zero]
  count_nonpos k t ht := by
    rw [pureDegradationCount_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
  count_mono k t₁ t₂ ht := by
    classical
    dsimp only
    rw [count_eq_card_le_of_good hω k t₁, count_eq_card_le_of_good hω k t₂]
    exact Finset.card_le_card fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.trans ht⟩
  count_right_continuous k s := by
    classical
    let S_gt := (Finset.range (x 0)).filter (fun j ↦ s < ω.2 j)
    by_cases hS : S_gt.Nonempty
    · refine ⟨S_gt.inf' hS ω.2 - s, ?_, fun u hsu _ ↦ ?_⟩
      · have hlt : s < S_gt.inf' hS ω.2 :=
          (Finset.lt_inf'_iff hS).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
        linarith
      · rw [count_eq_card_le_of_good hω k u, count_eq_card_le_of_good hω k s]
        congr 1
        ext j
        simp only [Finset.mem_filter]
        refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, h.2.trans hsu⟩⟩
        by_contra hns
        have hjS : j ∈ S_gt := Finset.mem_filter.mpr ⟨h.1, not_le.mp hns⟩
        linarith [Finset.inf'_le ω.2 hjS, h.2]
    · refine ⟨1, zero_lt_one, fun u hsu _ ↦ ?_⟩
      rw [count_eq_card_le_of_good hω k u, count_eq_card_le_of_good hω k s]
      congr 1
      ext j
      simp only [Finset.mem_filter]
      refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, h.2.trans hsu⟩⟩
      by_contra hns
      exact hS ⟨j, Finset.mem_filter.mpr ⟨h.1, not_le.mp hns⟩⟩
  unit_disjoint_jumps s _ := by
    classical
    have hω_pair := ((isGoodDeathSample_iff x ω).mp hω).2.2
    rw [Fin.sum_univ_one, countingJump_eq_card_eq_of_good hω 0 s, Finset.card_le_one]
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    by_contra hij
    exact hω_pair hi.1 hj.1 hij (hi.2.trans hj.2.symm)
  rtc_eq t _ i := by
    classical
    have hω1 : ω.1 = x := ((isGoodDeathSample_iff x ω).mp hω).1
    rw [Subsingleton.elim i 0, Fin.sum_univ_one, pureDegradationNetwork_stoich_apply,
      pureDegradationState_apply, hω1]
    have hle : pureDegradationCount 0 t ω ≤ x 0 := by
      rw [count_eq_card_le_of_good hω 0 t]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    omega
  jump_propensity_pos k s _ hjump := by
    classical
    rw [countingJump_eq_card_eq_of_good hω k s, Finset.card_pos] at hjump
    obtain ⟨j₀, hj₀⟩ := hjump
    rw [Finset.mem_filter] at hj₀
    have hlt : leftCount (pureDegradationCount 0 · ω) s < x 0 := by
      rw [leftCount_eq_card_lt_of_good hω 0 s]
      conv_rhs => rw [← Finset.card_range (x 0)]
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
      have hmem := hsub hj₀.1
      rw [Finset.mem_filter] at hmem
      linarith [hmem.2, hj₀.2]
    have hpre : 1 ≤ rtcPreJumpState (pureDegradationNetwork θ hθ.le) x
        (fun m r ↦ pureDegradationCount m r ω) s 0 := by
      rw [rtcPreJumpState_apply, Fin.sum_univ_one, pureDegradationNetwork_stoich_apply]
      omega
    rw [pureDegradationNetwork_propensity]
    have hcast : (1 : ℝ) ≤ (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x
        (fun m r ↦ pureDegradationCount m r ω) s 0 : ℝ) := by exact_mod_cast hpre
    nlinarith

/-- For a good death sample `ω`, the pathwise Stieltjes counting integral of `Φ` against
`pureDegradationCount k · ω` over `(0, T]` reduces to the finite sum over molecule death times
lying in `(0, T]`. -/
theorem countingIntegral_eq_sum_of_good {x : Fin 1 → ℕ} {ω : (Fin 1 → ℕ) × (ℕ → ℝ)}
    (hω : IsGoodDeathSample x ω) (k : Fin 1) (Φ : ℝ → ℝ) (T : ℝ) :
    countingIntegral (pureDegradationCount k · ω) Φ 0 T =
      ∑ j ∈ Finset.range (x 0), if ω.2 j ∈ Set.Ioc 0 T then Φ (ω.2 j) else 0 := by
  classical
  have hω_pair := ((isGoodDeathSample_iff x ω).mp hω).2.2
  rw [countingIntegral_apply]
  let g : ℝ → ℝ := fun s ↦
    (Set.Ioc 0 T).indicator (fun u ↦ (countingJump (pureDegradationCount k · ω) u : ℝ) * Φ u) s
  let img := (Finset.range (x 0)).image ω.2
  have hsupp : Function.support g ⊆ (img : Set ℝ) := by
    intro s hs
    rw [Function.mem_support] at hs
    by_contra hnot
    have hzero : countingJump (pureDegradationCount k · ω) s = 0 := by
      rw [countingJump_eq_card_eq_of_good hω k s, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hEq
      exact hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, hEq⟩))
    apply hs
    dsimp only [g]
    by_cases hsI : s ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem hsI, hzero]
      simp
    · exact Set.indicator_of_notMem hsI _
  change ∑ᶠ s : ℝ, g s = _
  rw [finsum_eq_sum_of_support_subset g hsupp,
    Finset.sum_image fun i hi j hj hij ↦ by
      by_contra hne
      exact hω_pair hi hj hne hij]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hcard : countingJump (pureDegradationCount k · ω) (ω.2 j) = 1 := by
    rw [countingJump_eq_card_eq_of_good hω k (ω.2 j)]
    have hfilt : (Finset.range (x 0)).filter (fun i ↦ ω.2 i = ω.2 j) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨h ▸ hj, congr_arg ω.2 h⟩⟩
      by_contra hne
      exact hω_pair h.1 hj hne h.2
    rw [hfilt, Finset.card_singleton]
  split_ifs with hmem
  · dsimp only [g]
    rw [Set.indicator_of_mem hmem, hcard, Nat.cast_one, one_mul]
  · dsimp only [g]
    rw [Set.indicator_of_notMem hmem]

/-- Joint measurability of `(t, ω) ↦ pureDegradationCount k t ω`. -/
theorem measurable_uncurry_pureDegradationCount (k : Fin 1) :
    Measurable (Function.uncurry (pureDegradationCount k)) := by
  classical
  let fn (n : ℕ) : ℝ × PureDeathSample → ℕ := fun p ↦
    if p.1 ≤ 0 then 0
    else ∑ j ∈ Finset.range n, if 0 < p.2.2 j ∧ p.2.2 j ≤ p.1 then 1 else 0
  have hfn (n : ℕ) : Measurable (fn n) := by
    refine Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const ?_
    refine Finset.measurable_sum (Finset.range n) fun j _ ↦ ?_
    have hm_j : Measurable fun p : ℝ × PureDeathSample ↦ p.2.2 j :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    exact Measurable.ite
      ((measurableSet_lt measurable_const hm_j).inter (measurableSet_le hm_j measurable_fst))
      measurable_const measurable_const
  have hm_n : Measurable fun p : ℝ × PureDeathSample ↦ p.2.1 0 :=
    (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
  intro S hS
  have heq : Function.uncurry (pureDegradationCount k) ⁻¹' S =
      ⋃ n : ℕ, {p | p.2.1 0 = n} ∩ fn n ⁻¹' S := by
    ext ⟨t, ω⟩
    simp only [Set.mem_preimage, Function.uncurry_apply_pair, pureDegradationCount_def,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred, fn, Finset.card_filter]
    exact ⟨fun h ↦ ⟨ω.1 0, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (hm_n (measurableSet_singleton n)).inter (hfn n hS)

/-- Joint measurability of `(t, ω) ↦ pureDegradationState t ω`. -/
theorem measurable_uncurry_pureDegradationState :
    Measurable (Function.uncurry pureDegradationState) := by
  refine Measurable.of_eval fun _ ↦ ?_
  have hm1 : Measurable fun p : ℝ × PureDeathSample ↦ p.2.1 0 :=
    (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
  have hsub : Measurable (fun q : ℕ × ℕ ↦ q.1 - q.2) := measurable_of_countable _
  exact hsub.comp (hm1.prodMk (measurable_uncurry_pureDegradationCount 0))

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  MeasureTheory.integrable_finsetSum s hf

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  MeasureTheory.integral_finsetSum s hf

/-- Exact binomial expansion for the expected output `U(x, f, t) = 𝔼_x[f(X(t))]` of the pure
degradation process for any observable `f` and time `t ≥ 0`. -/
theorem expectedOutput_pureDegradation {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ)
    (f : (Fin 1 → ℕ) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    expectedOutput (pureDegradationMeasure θ) pureDegradationState x f t =
      ∑ k ∈ Finset.range (x 0 + 1),
        ((x 0).choose k : ℝ) * Real.exp (-(θ * t)) ^ k *
          (1 - Real.exp (-(θ * t))) ^ (x 0 - k) * f (fun _ ↦ k) := by
  classical
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  have : IsProbabilityMeasure (expSeqMeasure θ) := isProbabilityMeasure_expSeqMeasure hθ
  let box (A : Finset ℕ) : Set (ℕ → ℝ) :=
    Set.pi (Finset.range (x 0)) fun j ↦ if j ∈ A then Set.Ioi t else Set.Iic t
  have hbox_meas (A : Finset ℕ) : MeasurableSet (box A) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun j _ ↦ by
      split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Iic]
  let g : (ℕ → ℝ) → ℝ := fun τ ↦
    ∑ A ∈ (Finset.range (x 0)).powerset, (box A).indicator (fun _ ↦ f (fun _ ↦ A.card)) τ
  have hg_meas : AEStronglyMeasurable g (expSeqMeasure θ) :=
    (Finset.measurable_sum _ fun A _ ↦
      measurable_const.indicator (hbox_meas A)).aestronglyMeasurable
  have hae : (fun ω ↦ f (pureDegradationState t ω)) =ᵐ[pureDegradationMeasure θ x]
      fun ω ↦ g ω.2 := by
    filter_upwards [ae_isGoodDeathSample hθ x] with ω hω
    have hst : pureDegradationState t ω =
        fun _ ↦ ((Finset.range (x 0)).filter (fun j ↦ t < ω.2 j)).card := by
      ext i
      rw [Subsingleton.elim i 0]
      exact state_eq_card_gt_of_good hω ht
    rw [hst]
    let A₀ := (Finset.range (x 0)).filter (fun j ↦ t < ω.2 j)
    have hA₀ : A₀ ∈ (Finset.range (x 0)).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    symm
    dsimp only [g]
    rw [Finset.sum_eq_single A₀]
    · have hmem : ω.2 ∈ box A₀ := by
        intro j hj
        by_cases hjA : j ∈ A₀
        · simp only [hjA, ↓reduceIte, Set.mem_Ioi]
          exact (Finset.mem_filter.mp hjA).2
        · simp only [hjA, ↓reduceIte, Set.mem_Iic]
          exact not_lt.mp fun hlt ↦ hjA (Finset.mem_filter.mpr ⟨hj, hlt⟩)
      exact Set.indicator_of_mem hmem _
    · intro A hA hne
      refine Set.indicator_of_notMem (fun hmem ↦ hne ?_) _
      ext j
      refine ⟨fun hjA ↦ ?_, fun hj0 ↦ ?_⟩
      · have hjr : j ∈ Finset.range (x 0) := Finset.mem_powerset.mp hA hjA
        have hjbox := hmem j hjr
        simp only [hjA, ↓reduceIte, Set.mem_Ioi] at hjbox
        exact Finset.mem_filter.mpr ⟨hjr, hjbox⟩
      · obtain ⟨hjr, hlt⟩ := Finset.mem_filter.mp hj0
        have hjbox := hmem j hjr
        by_contra hjA
        simp only [hjA, ↓reduceIte, Set.mem_Iic] at hjbox
        linarith
    · exact fun h ↦ (h hA₀).elim
  have hm_mk : Measurable (fun τ : ℕ → ℝ ↦ (x, τ)) := measurable_const.prodMk measurable_id
  have hg_snd : AEStronglyMeasurable (fun ω : PureDeathSample ↦ g ω.2)
      ((expSeqMeasure θ).map (fun τ ↦ (x, τ))) := by
    rw [← pureDegradationMeasure_eq_map hθ x, pureDegradationMeasure_def]
    exact hg_meas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := Measure.dirac x) (ν := expSeqMeasure θ))
  rw [expectedOutput_apply, integral_congr_ae hae, pureDegradationMeasure_eq_map hθ x,
    integral_map hm_mk.aemeasurable hg_snd]
  simp only [g]
  rw [integral_finset_sum_fun _ fun A _ ↦
    (integrable_const _).indicator (hbox_meas A)]
  have hterm (A : Finset ℕ) (hA : A ∈ (Finset.range (x 0)).powerset) :
      ∫ τ, (box A).indicator (fun _ ↦ f (fun _ ↦ A.card)) τ ∂(expSeqMeasure θ) =
        Real.exp (-(θ * t)) ^ A.card * (1 - Real.exp (-(θ * t))) ^ (x 0 - A.card) *
          f (fun _ ↦ A.card) := by
    rw [integral_indicator_const _ (hbox_meas A), smul_eq_mul]
    congr 1
    rw [measureReal_def, expSeqMeasure_def, Measure.infinitePi_pi _ fun j _ ↦ by
      split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Iic]]
    rw [ENNReal.toReal_prod]
    have hsub : A ⊆ Finset.range (x 0) := Finset.mem_powerset.mp hA
    rw [← Finset.prod_sdiff hsub]
    have hp1 : ∏ j ∈ A, ((expMeasure θ) (if j ∈ A then Set.Ioi t else Set.Iic t)).toReal =
        Real.exp (-(θ * t)) ^ A.card := by
      have hcongr : ∀ j ∈ A,
          ((expMeasure θ) (if j ∈ A then Set.Ioi t else Set.Iic t)).toReal =
            Real.exp (-(θ * t)) := by
        intro j hj
        rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim, ← measureReal_def,
          TauCeti.Probability.measureReal_Ioi_expMeasure hθ t,
          ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    have hp2 : ∏ j ∈ Finset.range (x 0) \ A,
          ((expMeasure θ) (if j ∈ A then Set.Ioi t else Set.Iic t)).toReal =
        (1 - Real.exp (-(θ * t))) ^ (x 0 - A.card) := by
      have hcongr : ∀ j ∈ Finset.range (x 0) \ A,
          ((expMeasure θ) (if j ∈ A then Set.Ioi t else Set.Iic t)).toReal =
            1 - Real.exp (-(θ * t)) := by
        intro j hj
        have hjnot : j ∉ A := (Finset.mem_sdiff.mp hj).2
        rw [ite_eq_right_iff.mpr fun h ↦ (hjnot h).elim, ← measureReal_def, ← Set.compl_Ioi,
          measureReal_compl measurableSet_Ioi, probReal_univ,
          TauCeti.Probability.measureReal_Ioi_expMeasure hθ t,
          ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_sdiff_of_subset hsub,
        Finset.card_range]
    rw [hp1, hp2, mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_powerset, Finset.card_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ A ∈ (Finset.range (x 0)).powersetCard k,
      Real.exp (-(θ * t)) ^ A.card * (1 - Real.exp (-(θ * t))) ^ (x 0 - A.card) *
        f (fun _ ↦ A.card) =
      Real.exp (-(θ * t)) ^ k * (1 - Real.exp (-(θ * t))) ^ (x 0 - k) * f (fun _ ↦ k) := by
    intro A hA
    rw [(Finset.mem_powersetCard.mp hA).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_range, nsmul_eq_mul]
  ring

private lemma binomial_sum_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  calc
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
      = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 1 := h.symm

private lemma binomial_first_moment (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k : ℝ) = (n : ℝ) * p := by
  rcases n with _ | m
  · simp
  · rw [Finset.sum_range_succ'
      (fun k ↦ ((m + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k) * (k : ℝ)) (m + 1)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1)) *
          ((k + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * p * ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
      intro k _
      have hch : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
          ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m k
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      calc
        ((m + 1).choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (m - k) * ((k + 1 : ℕ) : ℝ)
          = (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * p *
              (p ^ k * (1 - p) ^ (m - k)) := by ring
        _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
          rw [← hch]
          ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_sum_one m p, mul_one]

private lemma binomial_second_factorial_moment (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * ((k : ℝ) * ((k : ℝ) - 1)) =
    (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  rcases n with _ | m
  · simp
  · rw [Finset.sum_range_succ'
      (fun k ↦ ((m + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k) *
        ((k : ℝ) * ((k : ℝ) - 1))) (m + 1)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1)) *
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) =
        ((m + 1 : ℕ) : ℝ) * p *
          ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * (k : ℝ)) := by
      intro k _
      have hch : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
          ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m k
      have hk1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      rw [Nat.succ_sub_succ_eq_sub, pow_succ, hk1]
      calc
        ((m + 1).choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (m - k) *
            (((k + 1 : ℕ) : ℝ) * (k : ℝ))
          = (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * p *
              (p ^ k * (1 - p) ^ (m - k) * (k : ℝ)) := by ring
        _ = ((m + 1 : ℕ) : ℝ) * p *
              ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * (k : ℝ)) := by
          rw [← hch]
          ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_first_moment m p]
    push_cast
    ring

/-- Closed-form first moment `U(x, f, t) = x_0 e^{-θ t}` for `f(y) = y_0` in the pure degradation
network. -/
theorem pureDegradation_first_moment {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    expectedOutput (pureDegradationMeasure θ) pureDegradationState x
      (fun y ↦ (y 0 : ℝ)) t = (x 0 : ℝ) * Real.exp (-(θ * t)) := by
  rw [expectedOutput_pureDegradation hθ x _ ht, binomial_first_moment]

/-- Closed-form second moment `U(x, f, t) = x_0 e^{-θ t} + x_0 (x_0 - 1) e^{-2 θ t}` for
`f(y) = y_0²` in the pure degradation network. -/
theorem pureDegradation_second_moment {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    expectedOutput (pureDegradationMeasure θ) pureDegradationState x
      (fun y ↦ (y 0 : ℝ) ^ 2) t =
      (x 0 : ℝ) * Real.exp (-(θ * t)) +
        (x 0 : ℝ) * ((x 0 : ℝ) - 1) * Real.exp (-(2 * θ * t)) := by
  rw [expectedOutput_pureDegradation hθ x _ ht]
  have hsplit : ∀ k ∈ Finset.range (x 0 + 1),
      ((x 0).choose k : ℝ) * Real.exp (-(θ * t)) ^ k *
          (1 - Real.exp (-(θ * t))) ^ (x 0 - k) * (k : ℝ) ^ 2 =
      ((x 0).choose k : ℝ) * Real.exp (-(θ * t)) ^ k *
          (1 - Real.exp (-(θ * t))) ^ (x 0 - k) * (k : ℝ) +
        ((x 0).choose k : ℝ) * Real.exp (-(θ * t)) ^ k *
          (1 - Real.exp (-(θ * t))) ^ (x 0 - k) * ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k _
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, binomial_first_moment,
    binomial_second_factorial_moment]
  have hexp2 : Real.exp (-(θ * t)) ^ 2 = Real.exp (-(2 * θ * t)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp2]

end PureDegradation

end Papers.arxiv_2512_06294
