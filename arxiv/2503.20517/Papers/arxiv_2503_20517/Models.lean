module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingshi Cui, Kunting Qi, Byran Smucker, and
   Durai Sundarmoorthi, "A Multi-Objective Capacity-Constrained Optimization of Corn Planting
   Scheduling", arXiv:2503.20517 (v1), https://arxiv.org/abs/2503.20517v1. Original paper copyright
   (c) 2025 Mingshi Cui, Kunting Qi, Byran Smucker, and Durai Sundarmoorthi, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.Nonparametric.SampleMedian

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Multi-Objective Corn Planting Scheduling Models, Penalty Bridges, and Conserved-Harvest Dominance

This module formalizes the three four-criterion weekly harvest capacity-deviation optimization
models (Base Model 1, asymmetric over- and undercapacity Penalty Model 2, and exponentiated
standard-deviation Penalty Model 3), the five-criterion Scenario 2 joint schedule-and-capacity
formulation, and conserved-harvest realizability and strong Pareto dominance for the Scenario 1,
Site 0 solutions (`arXiv:2503.20517v1`, Sections 2.2.1–2.2.3, Section 3.3, and Section 4):

- **Finite-set central sample median and Bessel-corrected standard deviation**:
  `finsetMedian` lifts `ProbabilityTheory.centralSampleMedian` invariantly to any `Finset α`
  (totalized to `0` on `∅`), satisfying monotonicity, positive affine equivariance, odd-sample
  power commutation (`finsetMedian_rpow_of_odd`), and convex superlinearity (`rpow_finsetMedian_le`
  for `1 ≤ r`). `finsetSampleStdDev` lifts Bessel-corrected sample standard deviation to `Finset α`,
  satisfying reflection-shift invariance (`finsetSampleStdDev_const_sub`) and the
  `√(|s| / (|s| - 1))` scaling bridge to `ProbabilityTheory.sampleStdDev` (`2 ≤ s.card`).
- **Active, overcapacity, and undercapacity week partitions**: `activeWeeks`, `overCapWeeks`, and
  `underCapWeeks` extract the positive-harvest weeks `h_j > 0` and their disjoint above-capacity
  (`h_j > C₀`) and below-capacity (`0 < h_j < C₀`) subsets.
- **Base Model 1, Penalty Models 2 and 3, and Scenario 2 structural bridges**:
  `model1Profile`, `model2Profile`, `model3Profile`, and `scenario2Profile` formalize the objective
  vectors `f₁, f₂, f₃ : Fin 4 → ℝ` and `(f₁(p, Ĉ), Ĉ) : Fin 5 → ℝ`, together with the
  harvest-capacity-waste identity (`sum_add_underCap_eq_cap_mul_weeks_add_waste`) and bound
  (`sum_le_cap_mul_weeks_add_waste`), unavoidable waste below `∑ h_j / C₀` weeks
  (`waste_pos_of_weeks_lt_div`), zero-deviation characterization
  (`model1Profile_zero_deviation_iff`), Model 2 overcapacity/balance/Jensen bridges
  (`card_overCapWeeks_mul_model2Profile_one_eq_waste`, `active_deviation_balance`,
  `rpow_model2Profile_one_le`), Model 3 power bridges and even-sample separation
  (`model3Profile_one_eq_rpow`, `model3Profile_zero_eq_rpow_of_odd`,
  `rpow_model1Profile_zero_le_model3Profile_zero`,
  `exists_even_rpow_model1Profile_zero_lt_model3Profile_zero`), and the Scenario 2 capacity-waste
  Pareto trade-off (`scenario2Profile_waste_lt_of_lt`, `scenario2Profile_not_lt_of_lt`).
- **Conserved-harvest realizability and strong Pareto dominance (Table 4)**:
  `table4StarProfile`, `table4ChallengeProfile`, and `table4InitialProfile` are explicit nonnegative
  54-week harvest profiles sharing conserved total harvest `364,235` ears, realizing `![53, 2537,
  50, 16514]`, `![823, 4320, 53, 34320]`, and `![4012, 19222, 54, 102204]` under
  `model1Profile 7000`, and satisfying `f₁(p*) ≺_str f₁(p_challenge) ≺_str f₁(p_initial)`.

## Main declarations

- `finsetMedian`, `finsetMedian_eq_centralSampleMedian_equiv`, `finsetMedian_affine`,
  `finsetMedian_rpow_of_odd`, `rpow_finsetMedian_le`, `finsetSampleStdDev`,
  `finsetSampleStdDev_const_sub`, `finsetSampleStdDev_eq_sqrt_div_mul_sampleStdDev`.
- `activeWeeks`, `overCapWeeks`, `underCapWeeks`, `overCapWeeks_eq_filter_lt`,
  `disjoint_overCapWeeks_underCapWeeks`, `card_overCapWeeks_add_card_underCapWeeks_le`.
- `model1Profile`, `model2Profile`, `model3Profile`, `scenario2Profile`,
  `sum_le_cap_mul_weeks_add_waste`, `waste_pos_of_weeks_lt_div`, `div_le_weeks_of_waste_eq_zero`,
  `model1Profile_zero_deviation_iff`, `card_overCapWeeks_mul_model2Profile_one_eq_waste`,
  `active_deviation_balance`, `rpow_model2Profile_one_le`, `model3Profile_one_eq_rpow`,
  `model3Profile_zero_eq_rpow_of_odd`, `rpow_model1Profile_zero_le_model3Profile_zero`,
  `exists_even_rpow_model1Profile_zero_lt_model3Profile_zero`, `scenario2Profile_waste_lt_of_lt`,
  `scenario2Profile_not_lt_of_lt`.
- `table4StarProfile`, `table4ChallengeProfile`, `table4InitialProfile`,
  `model1Profile_table4StarProfile`, `model1Profile_table4ChallengeProfile`,
  `model1Profile_table4InitialProfile`, `stronglyDominates_table4_star_challenge`,
  `stronglyDominates_table4_challenge_initial`, `stronglyDominates_table4_star_initial`.

## Source correspondence

Anchored to `article.tex` (`arXiv:2503.20517v1`):

- Section 2.2 (`\label{sec:problem}`, line 202) and Section 2.2.1 (`\label{sec:model1}`,
  lines 204–216): `finsetMedian`, `finsetMedian_def`, `finsetMedian_eq_centralSampleMedian_equiv`,
  `finsetMedian_empty`, `finsetMedian_singleton`, `finsetMedian_const`, `finsetMedian_mono`,
  `finsetMedian_nonneg`, `finsetMedian_le_sup'`, `le_finsetMedian_inf'`, `finsetMedian_affine`,
  `activeWeeks`, `activeWeeks_def`, `mem_activeWeeks`, `model1Profile`, `model1Profile_def`,
  `model1Profile_zero`, `model1Profile_one`, `model1Profile_two`, `model1Profile_three`,
  `model1Profile_two_eq_sum_ite`, `model1Profile_nonneg`, `model1Profile_zero_le_one`,
  `sum_add_underCap_eq_cap_mul_weeks_add_waste`, `sum_le_cap_mul_weeks_add_waste`,
  `waste_pos_of_weeks_lt_div`, `div_le_weeks_of_waste_eq_zero`, `model1Profile_zero_deviation_iff`.
- Section 2.2.2 (`\label{sec:model2}`, lines 218–228): `overCapWeeks`, `overCapWeeks_def`,
  `mem_overCapWeeks`, `underCapWeeks`, `underCapWeeks_def`, `mem_underCapWeeks`,
  `overCapWeeks_eq_filter_lt`, `disjoint_overCapWeeks_underCapWeeks`,
  `card_overCapWeeks_add_card_underCapWeeks_le`, `model2Profile`, `model2Profile_def`,
  `model2Profile_zero`, `model2Profile_one`, `model2Profile_two`, `model2Profile_three`,
  `model2Profile_nonneg`, `card_overCapWeeks_mul_model2Profile_one_eq_waste`,
  `active_deviation_balance`, `rpow_model2Profile_one_le`.
- Section 2.2.3 (`\label{sec:model3}`, lines 229–239): `finsetMedian_rpow_of_odd`,
  `rpow_finsetMedian_le`, `finsetSampleStdDev`, `finsetSampleStdDev_def`,
  `finsetSampleStdDev_nonneg`, `finsetSampleStdDev_empty`, `finsetSampleStdDev_const`,
  `finsetSampleStdDev_const_sub`, `finsetSampleStdDev_eq_sqrt_div_mul_sampleStdDev`,
  `model3Profile`, `model3Profile_def`, `model3Profile_zero`, `model3Profile_one`,
  `model3Profile_two`, `model3Profile_three`, `model3Profile_nonneg`, `model3Profile_zero_le_one`,
  `model3Profile_two_eq_finsetSampleStdDev`, `model3Profile_one_eq_rpow`,
  `model3Profile_one_eq_rpow_of_pos`, `model3Profile_zero_eq_rpow_of_odd`,
  `rpow_model1Profile_zero_le_model3Profile_zero`,
  `exists_even_rpow_model1Profile_zero_lt_model3Profile_zero`.
- Section 3.3 (`\label{sec:scenario2_description}`, lines 415–418): `scenario2Profile`,
  `scenario2Profile_def`, `scenario2Profile_zero`, `scenario2Profile_one`, `scenario2Profile_two`,
  `scenario2Profile_three`, `scenario2Profile_four`, `scenario2Profile_castSucc`,
  `scenario2Profile_nonneg`, `scenario2Profile_le_iff`, `scenario2Profile_lt_iff`,
  `scenario2Profile_waste_lt_of_lt`, `scenario2Profile_not_lt_of_lt`,
  `scenario2Profile_not_lt_of_cap_lt`, `scenario2Profile_incomparable_of_lt`.
- Section 4 (`\label{sec:results}`, lines 427–448) and Table 4 (`\label{tab:result_s1_site0}`,
  lines 435–448): `table4StarProfile`, `table4ChallengeProfile`, `table4InitialProfile`,
  `table4StarProfile_nonneg`, `table4ChallengeProfile_nonneg`, `table4InitialProfile_nonneg`,
  `sum_table4StarProfile`, `sum_table4ChallengeProfile`, `sum_table4InitialProfile`,
  `model1Profile_table4StarProfile`, `model1Profile_table4ChallengeProfile`,
  `model1Profile_table4InitialProfile`, `stronglyDominates_table4_star_challenge`,
  `stronglyDominates_table4_challenge_initial`, `stronglyDominates_table4_star_initial`,
  `table4_conserved_waste_pos_of_weeks_le_52`, `table4_conserved_weeks_ge_53_of_waste_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2503_20517

/-! ### Finite-Set Central Sample Median and Bessel-Corrected Sample Standard Deviation -/

section FinsetStatistics

/-- Central order-statistic sample median of `f : α → ℝ` over `s : Finset α`, evaluating
`ProbabilityTheory.centralSampleMedian` on `s.equivFin` when `s.Nonempty` and `0` when `s = ∅`. -/
noncomputable def finsetMedian {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  if h : s.Nonempty then
    let e := s.equivFin
    have : NeZero s.card := ⟨h.card_ne_zero⟩
    ProbabilityTheory.centralSampleMedian (fun k : Fin s.card ↦ f (e.symm k))
  else 0
/-- Definitional unfolding of `finsetMedian`. -/
theorem finsetMedian_def {α : Type*} (s : Finset α) (f : α → ℝ) :
    finsetMedian s f =
      if h : s.Nonempty then
        let e := s.equivFin
        have : NeZero s.card := ⟨h.card_ne_zero⟩
        ProbabilityTheory.centralSampleMedian (fun k : Fin s.card ↦ f (e.symm k))
      else 0 := rfl
/-- Representation of `finsetMedian s f` along any bijection `e : s ≃ Fin K` (`[NeZero K]`). -/
theorem finsetMedian_eq_centralSampleMedian_equiv {α : Type*} {s : Finset α} {K : ℕ}
    [NeZero K] (e : s ≃ Fin K) (f : α → ℝ) :
    finsetMedian s f = ProbabilityTheory.centralSampleMedian (fun k : Fin K ↦ f (e.symm k)) := by
  have hcard : s.card = K := by simpa [Fintype.card_coe] using Fintype.card_congr e
  subst hcard
  have hs : s.Nonempty := Finset.card_pos.mp (NeZero.pos s.card)
  simp only [finsetMedian_def, hs, ↓reduceDIte]
  let σ : Equiv.Perm (Fin s.card) := s.equivFin.symm.trans e
  have hcomp : (fun k : Fin s.card ↦ f (s.equivFin.symm k)) =
      (fun k : Fin s.card ↦ f (e.symm k)) ∘ σ := by ext k; simp [σ]
  rw [hcomp, ProbabilityTheory.centralSampleMedian_comp_perm]
@[simp, grind =] theorem finsetMedian_empty {α : Type*} (f : α → ℝ) :
    finsetMedian (∅ : Finset α) f = 0 := by simp [finsetMedian_def]
@[simp, grind =] theorem finsetMedian_singleton {α : Type*} (a : α) (f : α → ℝ) :
    finsetMedian ({a} : Finset α) f = f a := by
  let e : ({a} : Finset α) ≃ Fin 1 := ({a} : Finset α).equivFinOfCardEq (Finset.card_singleton a)
  rw [finsetMedian_eq_centralSampleMedian_equiv e f]
  have hconst : (fun k : Fin 1 ↦ f (e.symm k)) = fun _ : Fin 1 ↦ f a := by
    ext k; rw [Finset.mem_singleton.mp (e.symm k).2]
  rw [hconst, ProbabilityTheory.centralSampleMedian_const]

/-- On any nonempty finset, `finsetMedian` preserves constants. -/
theorem finsetMedian_const {α : Type*} {s : Finset α} (hs : s.Nonempty) (c : ℝ) :
    finsetMedian s (fun _ ↦ c) = c := by
  have : NeZero s.card := ⟨hs.card_ne_zero⟩
  simp only [finsetMedian_def, hs, ↓reduceDIte]
  exact ProbabilityTheory.centralSampleMedian_const c

/-- Pointwise monotonicity of `finsetMedian` over `s`. -/
theorem finsetMedian_mono {α : Type*} {s : Finset α} {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : finsetMedian s f ≤ finsetMedian s g := by
  by_cases hs : s.Nonempty
  · have : NeZero s.card := ⟨hs.card_ne_zero⟩
    simp only [finsetMedian_def, hs, ↓reduceDIte]
    exact ProbabilityTheory.centralSampleMedian_mono fun k ↦ h _ (s.equivFin.symm k).2
  · simp [finsetMedian_def, hs]

/-- Nonnegativity preservation of `finsetMedian`. -/
theorem finsetMedian_nonneg {α : Type*} {s : Finset α} {f : α → ℝ}
    (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ finsetMedian s f := by
  by_cases hs : s.Nonempty
  · exact (finsetMedian_const hs 0).symm.trans_le (finsetMedian_mono h)
  · simp [finsetMedian_def, hs]

/-- On a nonempty finset `s`, `finsetMedian s f` is bounded above by `s.sup' hs f`. -/
theorem finsetMedian_le_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    finsetMedian s f ≤ s.sup' hs f :=
  (finsetMedian_mono fun _ hx ↦ Finset.le_sup' f hx).trans_eq (finsetMedian_const hs _)

/-- On a nonempty finset `s`, `finsetMedian s f` is bounded below by `s.inf' hs f`. -/
theorem le_finsetMedian_inf' {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    s.inf' hs f ≤ finsetMedian s f :=
  (finsetMedian_const hs _).symm.trans_le (finsetMedian_mono fun _ hx ↦ Finset.inf'_le f hx)

/-- Positive affine equivariance of `finsetMedian` on a nonempty finset (`0 ≤ a`). -/
theorem finsetMedian_affine {α : Type*} {s : Finset α} (hs : s.Nonempty) {a : ℝ}
    (ha : 0 ≤ a) (b : ℝ) (f : α → ℝ) :
    finsetMedian s (fun x ↦ a * f x + b) = a * finsetMedian s f + b := by
  have : NeZero s.card := ⟨hs.card_ne_zero⟩
  simp only [finsetMedian_def, hs, ↓reduceDIte]
  exact ProbabilityTheory.centralSampleMedian_affine ha b (fun k ↦ f (s.equivFin.symm k))

/-- When `s.card` is odd, `f ≥ 0` on `s`, and `0 ≤ r`, `r`-th powers commute with `finsetMedian`. -/
theorem finsetMedian_rpow_of_odd {α : Type*} {s : Finset α} {f : α → ℝ} {r : ℝ}
    (hodd : Odd s.card) (hf : ∀ x ∈ s, 0 ≤ f x) (hr : 0 ≤ r) :
    finsetMedian s (fun x ↦ f x ^ r) = finsetMedian s f ^ r := by
  obtain ⟨m, hm⟩ := hodd
  let e : s ≃ Fin (2 * m + 1) := s.equivFinOfCardEq hm
  let x : Fin (2 * m + 1) → ℝ := fun k ↦ f (e.symm k)
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ r) (Set.Ici 0) :=
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab hr
  have hx : ∀ k : Fin (2 * m + 1), x k ∈ Set.Ici (0 : ℝ) := fun k ↦ hf _ (e.symm k).2
  rw [finsetMedian_eq_centralSampleMedian_equiv e (fun z ↦ f z ^ r),
    finsetMedian_eq_centralSampleMedian_equiv e f]
  change ProbabilityTheory.centralSampleMedian ((fun t : ℝ ↦ t ^ r) ∘ x) =
    ProbabilityTheory.centralSampleMedian x ^ r
  rw [ProbabilityTheory.centralSampleMedian_two_mul_add_one m,
    ProbabilityTheory.centralSampleMedian_two_mul_add_one m,
    TauCeti.orderStatistic_comp_of_monotoneOn (fun t : ℝ ↦ t ^ r) hmono hx]

/-- Convex superlinearity of `finsetMedian` under real powers `1 ≤ r` on a nonempty nonnegative
sample: `(finsetMedian s f) ^ r ≤ finsetMedian s (fun x ↦ f x ^ r)`. -/
theorem rpow_finsetMedian_le {α : Type*} {s : Finset α} {f : α → ℝ} {r : ℝ}
    (hs : s.Nonempty) (hf : ∀ x ∈ s, 0 ≤ f x) (hr : 1 ≤ r) :
    finsetMedian s f ^ r ≤ finsetMedian s (fun x ↦ f x ^ r) := by
  have : NeZero s.card := ⟨hs.card_ne_zero⟩
  simp only [finsetMedian_def, hs, ↓reduceDIte]
  let x : Fin s.card → ℝ := fun k ↦ f (s.equivFin.symm k)
  have hx : ∀ k : Fin s.card, x k ∈ Set.Ici (0 : ℝ) := fun k ↦ hf _ (s.equivFin.symm k).2
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ r) (Set.Ici 0) :=
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab (by linarith)
  change ProbabilityTheory.centralSampleMedian x ^ r ≤
    ProbabilityTheory.centralSampleMedian ((fun t : ℝ ↦ t ^ r) ∘ x)
  rw [ProbabilityTheory.centralSampleMedian_def, ProbabilityTheory.centralSampleMedian_def]
  let k₁ : Fin s.card := ⟨(s.card - 1) / 2, by have := NeZero.pos s.card; omega⟩
  let k₂ : Fin s.card := ⟨s.card / 2, by have := NeZero.pos s.card; omega⟩
  rw [TauCeti.orderStatistic_comp_of_monotoneOn (fun t : ℝ ↦ t ^ r) hmono hx k₁,
    TauCeti.orderStatistic_comp_of_monotoneOn (fun t : ℝ ↦ t ^ r) hmono hx k₂]
  have hu : TauCeti.orderStatistic k₁ x ∈ Set.Ici (0 : ℝ) := by
    rw [TauCeti.orderStatistic_def]; exact hx _
  have hv : TauCeti.orderStatistic k₂ x ∈ Set.Ici (0 : ℝ) := by
    rw [TauCeti.orderStatistic_def]; exact hx _
  have hconv := (convexOn_rpow hr).2 hu hv
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  calc
    ((TauCeti.orderStatistic k₁ x + TauCeti.orderStatistic k₂ x) / 2) ^ r
      = (1 / 2 * TauCeti.orderStatistic k₁ x + 1 / 2 * TauCeti.orderStatistic k₂ x) ^ r := by
          congr 1; ring
    _ ≤ 1 / 2 * TauCeti.orderStatistic k₁ x ^ r +
          1 / 2 * TauCeti.orderStatistic k₂ x ^ r := hconv
    _ = (TauCeti.orderStatistic k₁ x ^ r + TauCeti.orderStatistic k₂ x ^ r) / 2 := by ring

/-- Bessel-corrected sample standard deviation of `f : α → ℝ` over `s : Finset α`, totalized to `0`
when `s.card ≤ 1`. -/
noncomputable def finsetSampleStdDev {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  √(ProbabilityTheory.unbiasedSampleVariance (fun x : s ↦ f x.1))
/-- Definitional unfolding of `finsetSampleStdDev`. -/
theorem finsetSampleStdDev_def {α : Type*} (s : Finset α) (f : α → ℝ) :
    finsetSampleStdDev s f = √(ProbabilityTheory.unbiasedSampleVariance (fun x : s ↦ f x.1)) := rfl
/-- `finsetSampleStdDev s f` is unconditionally nonnegative. -/
theorem finsetSampleStdDev_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ finsetSampleStdDev s f := Real.sqrt_nonneg _
@[simp, grind =] theorem finsetSampleStdDev_empty {α : Type*} (f : α → ℝ) :
    finsetSampleStdDev (∅ : Finset α) f = 0 := by
  rw [finsetSampleStdDev_def, ProbabilityTheory.unbiasedSampleVariance_of_isEmpty, Real.sqrt_zero]
@[simp] theorem finsetSampleStdDev_const {α : Type*} (s : Finset α) (c : ℝ) :
    finsetSampleStdDev s (fun _ ↦ c) = 0 := by
  rw [finsetSampleStdDev_def, ProbabilityTheory.unbiasedSampleVariance_const, Real.sqrt_zero]
/-- Reflection-shift invariance of `finsetSampleStdDev` under `j ↦ C₀ - f j`. -/
theorem finsetSampleStdDev_const_sub {α : Type*} (s : Finset α) (C₀ : ℝ) (f : α → ℝ) :
    finsetSampleStdDev s (fun j ↦ C₀ - f j) = finsetSampleStdDev s f := by
  rw [finsetSampleStdDev_def, finsetSampleStdDev_def]
  have hfn : (fun x : s ↦ C₀ - f x.1) = fun x : s ↦ (-(fun y : s ↦ f y.1)) x + C₀ := by
    ext x; simp [sub_eq_neg_add]
  rw [hfn, ProbabilityTheory.unbiasedSampleVariance_add_const,
    ProbabilityTheory.unbiasedSampleVariance_neg]
/-- Bessel correction bridge (`2 ≤ s.card`): `finsetSampleStdDev s f` equals `√(|s| / (|s| - 1))`
times `ProbabilityTheory.sampleStdDev` on `s`. -/
theorem finsetSampleStdDev_eq_sqrt_div_mul_sampleStdDev {α : Type*} {s : Finset α}
    (hs : 2 ≤ s.card) (f : α → ℝ) :
    finsetSampleStdDev s f =
      √((s.card : ℝ) / ((s.card : ℝ) - 1)) *
        ProbabilityTheory.sampleStdDev (fun x : s ↦ f x.1) := by
  have h2 : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs
  have hdiv : 0 ≤ (s.card : ℝ) / ((s.card : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  rw [finsetSampleStdDev_def, ProbabilityTheory.unbiasedSampleVariance_eq_div_mul_sampleVariance,
    Fintype.card_coe, Real.sqrt_mul hdiv, ← ProbabilityTheory.sampleStdDev_def]

end FinsetStatistics

/-! ### Active, Overcapacity, and Undercapacity Week Sets -/

section WeekSets

/-- Active harvest weeks `J = {j : Fin W | 0 < hw j}` with strictly positive weekly harvest. -/
noncomputable def activeWeeks {W : ℕ} (hw : Fin W → ℝ) : Finset (Fin W) :=
  @Finset.filter _ (fun j : Fin W ↦ 0 < hw j) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `activeWeeks`. -/
theorem activeWeeks_def {W : ℕ} (hw : Fin W → ℝ) :
    activeWeeks hw =
      @Finset.filter _ (fun j : Fin W ↦ 0 < hw j) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_activeWeeks {W : ℕ} {hw : Fin W → ℝ} {j : Fin W} :
    j ∈ activeWeeks hw ↔ 0 < hw j := by simp [activeWeeks_def]

/-- Active overcapacity weeks `J_a = {j ∈ activeWeeks hw | C₀ < hw j}` exceeding capacity `C₀`. -/
noncomputable def overCapWeeks {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) : Finset (Fin W) :=
  @Finset.filter _ (fun j : Fin W ↦ C₀ < hw j) (Classical.decPred _) (activeWeeks hw)
/-- Definitional unfolding of `overCapWeeks`. -/
theorem overCapWeeks_def {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    overCapWeeks C₀ hw =
      @Finset.filter _ (fun j : Fin W ↦ C₀ < hw j) (Classical.decPred _) (activeWeeks hw) := rfl
@[simp, grind =] theorem mem_overCapWeeks {W : ℕ} {C₀ : ℝ} {hw : Fin W → ℝ} {j : Fin W} :
    j ∈ overCapWeeks C₀ hw ↔ 0 < hw j ∧ C₀ < hw j := by simp [overCapWeeks_def]

/-- Active undercapacity weeks `J_b = {j ∈ activeWeeks hw | hw j < C₀}` below capacity `C₀`. -/
noncomputable def underCapWeeks {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) : Finset (Fin W) :=
  @Finset.filter _ (fun j : Fin W ↦ hw j < C₀) (Classical.decPred _) (activeWeeks hw)
/-- Definitional unfolding of `underCapWeeks`. -/
theorem underCapWeeks_def {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    underCapWeeks C₀ hw =
      @Finset.filter _ (fun j : Fin W ↦ hw j < C₀) (Classical.decPred _) (activeWeeks hw) := rfl
@[simp, grind =] theorem mem_underCapWeeks {W : ℕ} {C₀ : ℝ} {hw : Fin W → ℝ} {j : Fin W} :
    j ∈ underCapWeeks C₀ hw ↔ 0 < hw j ∧ hw j < C₀ := by simp [underCapWeeks_def]

/-- When `0 ≤ C₀`, `overCapWeeks C₀ hw` coincides with filtering `Finset.univ` by `C₀ < hw j`. -/
theorem overCapWeeks_eq_filter_lt {W : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hw : Fin W → ℝ) :
    overCapWeeks C₀ hw =
      @Finset.filter _ (fun j : Fin W ↦ C₀ < hw j) (Classical.decPred _) Finset.univ := by
  ext j; simp only [mem_overCapWeeks, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt hC₀ h, h⟩⟩

/-- `overCapWeeks C₀ hw` and `underCapWeeks C₀ hw` are disjoint subsets of `Fin W`. -/
theorem disjoint_overCapWeeks_underCapWeeks {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    Disjoint (overCapWeeks C₀ hw) (underCapWeeks C₀ hw) :=
  Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦ by
    rw [mem_overCapWeeks] at hj₁; rw [mem_underCapWeeks] at hj₂; linarith

/-- The overcapacity and undercapacity week counts sum to at most `(activeWeeks hw).card`. -/
theorem card_overCapWeeks_add_card_underCapWeeks_le {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    (overCapWeeks C₀ hw).card + (underCapWeeks C₀ hw).card ≤ (activeWeeks hw).card := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_overCapWeeks_underCapWeeks C₀ hw)]
  refine Finset.card_le_card fun j hj ↦ ?_
  rcases Finset.mem_union.mp hj with hj | hj
  · exact mem_activeWeeks.mpr (mem_overCapWeeks.mp hj).1
  · exact mem_activeWeeks.mpr (mem_underCapWeeks.mp hj).1

end WeekSets

/-! ### Base Model 1, Penalty Models 2 & 3, and Scenario 2 Objective Profiles -/

section ObjectiveModels

/-- Base Model 1 four-criterion objective vector `f₁ = (f₁₁, f₁₂, f₁₃, f₁₄)` on a weekly harvest
profile `hw : Fin W → ℝ` relative to weekly storage capacity `C₀`. -/
noncomputable def model1Profile {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) : Fin 4 → ℝ :=
  ![finsetMedian (activeWeeks hw) (fun j ↦ |C₀ - hw j|),
    if h : (activeWeeks hw).Nonempty then (activeWeeks hw).sup' h (fun j ↦ |C₀ - hw j|) else 0,
    ((activeWeeks hw).card : ℝ),
    ∑ j : Fin W, max (hw j - C₀) 0]

/-- Definitional unfolding of `model1Profile`. -/
theorem model1Profile_def {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    model1Profile C₀ hw =
      ![finsetMedian (activeWeeks hw) (fun j ↦ |C₀ - hw j|),
        if h : (activeWeeks hw).Nonempty then
          (activeWeeks hw).sup' h (fun j ↦ |C₀ - hw j|)
        else 0,
        ((activeWeeks hw).card : ℝ),
        ∑ j : Fin W, max (hw j - C₀) 0] := rfl
@[simp, grind =] theorem model1Profile_zero {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    model1Profile C₀ hw 0 = finsetMedian (activeWeeks hw) (fun j ↦ |C₀ - hw j|) := rfl
@[simp, grind =] theorem model1Profile_one {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    model1Profile C₀ hw 1 =
      if h : (activeWeeks hw).Nonempty then (activeWeeks hw).sup' h (fun j ↦ |C₀ - hw j|) else 0 :=
  rfl
@[simp, grind =] theorem model1Profile_two {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    model1Profile C₀ hw 2 = ((activeWeeks hw).card : ℝ) := rfl
@[simp, grind =] theorem model1Profile_three {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    model1Profile C₀ hw 3 = ∑ j : Fin W, max (hw j - C₀) 0 := rfl

/-- Indicator-sum representation `f₁₃ = ∑ j, I(hw j > 0)` of the active-week count in Model 1. -/
theorem model1Profile_two_eq_sum_ite {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    model1Profile C₀ hw 2 = ∑ j : Fin W, if 0 < hw j then (1 : ℝ) else 0 := by
  classical
  rw [model1Profile_two, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    nsmul_eq_mul, mul_one]
  congr 1

/-- First Penalty Model (Model 2) four-criterion objective vector `f₂ = (f₂₁, f₂₂, f₂₃, f₂₄)` for
capacity `C₀` and overcapacity penalty exponent `r`. -/
noncomputable def model2Profile {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) : Fin 4 → ℝ :=
  ![finsetMedian (activeWeeks hw) (fun j ↦ |C₀ - hw j|),
    ProbabilityTheory.finsetSampleMean (overCapWeeks C₀ hw) (fun j ↦ (hw j - C₀) ^ r),
    ProbabilityTheory.finsetSampleMean (underCapWeeks C₀ hw) (fun j ↦ C₀ - hw j),
    ((activeWeeks hw).card : ℝ)]

/-- Definitional unfolding of `model2Profile`. -/
theorem model2Profile_def {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model2Profile C₀ r hw =
      ![finsetMedian (activeWeeks hw) (fun j ↦ |C₀ - hw j|),
        ProbabilityTheory.finsetSampleMean (overCapWeeks C₀ hw) (fun j ↦ (hw j - C₀) ^ r),
        ProbabilityTheory.finsetSampleMean (underCapWeeks C₀ hw) (fun j ↦ C₀ - hw j),
        ((activeWeeks hw).card : ℝ)] := rfl
@[simp, grind =] theorem model2Profile_zero {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model2Profile C₀ r hw 0 = finsetMedian (activeWeeks hw) (fun j ↦ |C₀ - hw j|) := rfl
@[simp, grind =] theorem model2Profile_one {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model2Profile C₀ r hw 1 =
      ProbabilityTheory.finsetSampleMean (overCapWeeks C₀ hw) (fun j ↦ (hw j - C₀) ^ r) := rfl
@[simp, grind =] theorem model2Profile_two {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model2Profile C₀ r hw 2 =
      ProbabilityTheory.finsetSampleMean (underCapWeeks C₀ hw) (fun j ↦ C₀ - hw j) := rfl
@[simp, grind =] theorem model2Profile_three {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model2Profile C₀ r hw 3 = ((activeWeeks hw).card : ℝ) := rfl

/-- Second Penalty Model (Model 3) four-criterion objective vector `f₃ = (f₃₁, f₃₂, f₃₃, f₃₄)` for
capacity `C₀` and deviation penalty exponent `r`. -/
noncomputable def model3Profile {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) : Fin 4 → ℝ :=
  ![finsetMedian (activeWeeks hw) (fun j ↦ |C₀ - hw j| ^ r),
    if h : (activeWeeks hw).Nonempty then (activeWeeks hw).sup' h (fun j ↦ |C₀ - hw j| ^ r) else 0,
    finsetSampleStdDev (activeWeeks hw) (fun j ↦ C₀ - hw j),
    ((activeWeeks hw).card : ℝ)]

/-- Definitional unfolding of `model3Profile`. -/
theorem model3Profile_def {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model3Profile C₀ r hw =
      ![finsetMedian (activeWeeks hw) (fun j ↦ |C₀ - hw j| ^ r),
        if h : (activeWeeks hw).Nonempty then
          (activeWeeks hw).sup' h (fun j ↦ |C₀ - hw j| ^ r)
        else 0,
        finsetSampleStdDev (activeWeeks hw) (fun j ↦ C₀ - hw j),
        ((activeWeeks hw).card : ℝ)] := rfl
@[simp, grind =] theorem model3Profile_zero {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model3Profile C₀ r hw 0 = finsetMedian (activeWeeks hw) (fun j ↦ |C₀ - hw j| ^ r) := rfl
@[simp, grind =] theorem model3Profile_one {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model3Profile C₀ r hw 1 =
      if h : (activeWeeks hw).Nonempty then
        (activeWeeks hw).sup' h (fun j ↦ |C₀ - hw j| ^ r)
      else 0 := rfl
@[simp, grind =] theorem model3Profile_two {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model3Profile C₀ r hw 2 = finsetSampleStdDev (activeWeeks hw) (fun j ↦ C₀ - hw j) := rfl
@[simp, grind =] theorem model3Profile_three {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model3Profile C₀ r hw 3 = ((activeWeeks hw).card : ℝ) := rfl

/-- Scenario 2 five-criterion objective profile augmenting the four Base Model 1 objectives at
estimated capacity `cHat` with `cHat` itself as the fifth criterion to minimize. -/
noncomputable def scenario2Profile {W : ℕ} (hw : Fin W → ℝ) (cHat : ℝ) : Fin 5 → ℝ :=
  Fin.snoc (model1Profile cHat hw) cHat

/-- Definitional unfolding of `scenario2Profile`. -/
theorem scenario2Profile_def {W : ℕ} (hw : Fin W → ℝ) (cHat : ℝ) :
    scenario2Profile hw cHat = Fin.snoc (model1Profile cHat hw) cHat := rfl
@[simp, grind =] theorem scenario2Profile_zero {W : ℕ} (hw : Fin W → ℝ) (cHat : ℝ) :
    scenario2Profile hw cHat 0 = finsetMedian (activeWeeks hw) (fun j ↦ |cHat - hw j|) := rfl
@[simp, grind =] theorem scenario2Profile_one {W : ℕ} (hw : Fin W → ℝ) (cHat : ℝ) :
    scenario2Profile hw cHat 1 =
      if h : (activeWeeks hw).Nonempty then
        (activeWeeks hw).sup' h (fun j ↦ |cHat - hw j|)
      else 0 := rfl
@[simp, grind =] theorem scenario2Profile_two {W : ℕ} (hw : Fin W → ℝ) (cHat : ℝ) :
    scenario2Profile hw cHat 2 = ((activeWeeks hw).card : ℝ) := rfl
@[simp, grind =] theorem scenario2Profile_three {W : ℕ} (hw : Fin W → ℝ) (cHat : ℝ) :
    scenario2Profile hw cHat 3 = ∑ j : Fin W, max (hw j - cHat) 0 := rfl
@[simp, grind =] theorem scenario2Profile_four {W : ℕ} (hw : Fin W → ℝ) (cHat : ℝ) :
    scenario2Profile hw cHat 4 = cHat := rfl

/-- Embedding of `model1Profile cHat hw` into the first four coordinates of `scenario2Profile`. -/
theorem scenario2Profile_castSucc {W : ℕ} (hw : Fin W → ℝ) (cHat : ℝ) (i : Fin 4) :
    scenario2Profile hw cHat i.castSucc = model1Profile cHat hw i := by simp [scenario2Profile_def]

/-- All four coordinates of `model1Profile C₀ hw` are nonnegative. -/
theorem model1Profile_nonneg {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) (i : Fin 4) :
    0 ≤ model1Profile C₀ hw i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      model1Profile_zero, model1Profile_one, model1Profile_two, model1Profile_three]
  · exact finsetMedian_nonneg fun _ _ ↦ abs_nonneg _
  · split_ifs with h
    · exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j ↦ |C₀ - hw j|) h.choose_spec)
    · exact le_rfl
  · exact Nat.cast_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- All four coordinates of `model2Profile C₀ r hw` are nonnegative. -/
theorem model2Profile_nonneg {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) (i : Fin 4) :
    0 ≤ model2Profile C₀ r hw i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, model2Profile_zero,
      model2Profile_one, model2Profile_two, model2Profile_three,
      ProbabilityTheory.finsetSampleMean_apply]
  · exact finsetMedian_nonneg fun _ _ ↦ abs_nonneg _
  · refine div_nonneg (Finset.sum_nonneg fun j hj ↦ ?_) (Nat.cast_nonneg _)
    exact Real.rpow_nonneg (sub_nonneg.mpr (mem_overCapWeeks.mp hj).2.le) r
  · refine div_nonneg (Finset.sum_nonneg fun j hj ↦ ?_) (Nat.cast_nonneg _)
    exact sub_nonneg.mpr (mem_underCapWeeks.mp hj).2.le
  · exact Nat.cast_nonneg _

/-- All four coordinates of `model3Profile C₀ r hw` are nonnegative. -/
theorem model3Profile_nonneg {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) (i : Fin 4) :
    0 ≤ model3Profile C₀ r hw i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      model3Profile_zero, model3Profile_one, model3Profile_two, model3Profile_three]
  · exact finsetMedian_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  · split_ifs with h
    · exact le_trans (Real.rpow_nonneg (abs_nonneg _) r)
        (Finset.le_sup' (fun j ↦ |C₀ - hw j| ^ r) h.choose_spec)
    · exact le_rfl
  · exact finsetSampleStdDev_nonneg _ _
  · exact Nat.cast_nonneg _

/-- When `0 ≤ cHat`, all five coordinates of `scenario2Profile hw cHat` are nonnegative. -/
theorem scenario2Profile_nonneg {W : ℕ} {cHat : ℝ} (hc : 0 ≤ cHat) (hw : Fin W → ℝ) (i : Fin 5) :
    0 ≤ scenario2Profile hw cHat i :=
  Fin.lastCases hc (fun k ↦ by rw [scenario2Profile_castSucc]; exact model1Profile_nonneg cHat hw k)
    i

/-- In Model 1, median active-week deviation never exceeds maximum deviation (`f₁₁ ≤ f₁₂`). -/
theorem model1Profile_zero_le_one {W : ℕ} (C₀ : ℝ) (hw : Fin W → ℝ) :
    model1Profile C₀ hw 0 ≤ model1Profile C₀ hw 1 := by
  simp only [model1Profile_zero, model1Profile_one]; split_ifs with h
  · exact finsetMedian_le_sup' h _
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, finsetMedian_empty]

/-- In Model 3, median `r`-th power deviation never exceeds maximum `r`-th power deviation. -/
theorem model3Profile_zero_le_one {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model3Profile C₀ r hw 0 ≤ model3Profile C₀ r hw 1 := by
  simp only [model3Profile_zero, model3Profile_one]; split_ifs with h
  · exact finsetMedian_le_sup' h _
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, finsetMedian_empty]

/-! #### Model 1 & Model 2 Capacity-Balance and Waste Bridges -/

private lemma card_mul_finsetSampleMean {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.card : ℝ) * ProbabilityTheory.finsetSampleMean s f = ∑ x ∈ s, f x := by
  rw [ProbabilityTheory.finsetSampleMean_apply]
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]; simp
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs)

/-- At unit exponent `r = 1` with `0 ≤ C₀`, `n_a * f₂₂` recovers total Model 1 corn waste `f₁₄`. -/
theorem card_overCapWeeks_mul_model2Profile_one_eq_waste {W : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hw : Fin W → ℝ) :
    ((overCapWeeks C₀ hw).card : ℝ) * model2Profile C₀ 1 hw 1 = model1Profile C₀ hw 3 := by
  classical
  rw [model2Profile_one, card_mul_finsetSampleMean, model1Profile_three]
  simp_rw [Real.rpow_one]
  rw [← Finset.sum_subset (Finset.subset_univ (overCapWeeks C₀ hw))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt := (mem_overCapWeeks.mp hj).2
    exact (max_eq_left (by linarith)).symm
  · intro j _ hj
    rw [mem_overCapWeeks, not_and_or, not_lt, not_lt] at hj
    have hle : hw j - C₀ ≤ 0 := by rcases hj with hj | hj <;> linarith
    exact max_eq_right hle

/-- Active-week deviation balance: summing `hw j - C₀` across active harvest weeks equals total
overcapacity excess `n_a * f₂₂|_{r=1}` minus total undercapacity shortfall `n_b * f₂₃`. -/
theorem active_deviation_balance {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    ∑ j ∈ activeWeeks hw, (hw j - C₀) =
      ((overCapWeeks C₀ hw).card : ℝ) * model2Profile C₀ 1 hw 1 -
        ((underCapWeeks C₀ hw).card : ℝ) * model2Profile C₀ r hw 2 := by
  classical
  rw [model2Profile_one, model2Profile_two, card_mul_finsetSampleMean, card_mul_finsetSampleMean]
  simp_rw [Real.rpow_one]
  have hneg : ∑ j ∈ underCapWeeks C₀ hw, (C₀ - hw j) =
      -(∑ j ∈ underCapWeeks C₀ hw, (hw j - C₀)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg, sub_neg_eq_add, ← Finset.sum_union (disjoint_overCapWeeks_underCapWeeks C₀ hw)]
  have hsub : overCapWeeks C₀ hw ∪ underCapWeeks C₀ hw ⊆ activeWeeks hw := fun j hj ↦ by
    rcases Finset.mem_union.mp hj with hj | hj
    · exact mem_activeWeeks.mpr (mem_overCapWeeks.mp hj).1
    · exact mem_activeWeeks.mpr (mem_underCapWeeks.mp hj).1
  refine (Finset.sum_subset hsub ?_).symm
  intro j hj hnot
  have hact : 0 < hw j := mem_activeWeeks.mp hj
  rw [Finset.mem_union, mem_overCapWeeks, mem_underCapWeeks, not_or] at hnot
  have h1 : hw j ≤ C₀ := not_lt.mp fun hc ↦ hnot.1 ⟨hact, hc⟩
  have h2 : C₀ ≤ hw j := not_lt.mp fun hc ↦ hnot.2 ⟨hact, hc⟩
  linarith

/-- Exact harvest-capacity-waste identity for `0 ≤ C₀` and `∀ j, 0 ≤ hw j`: total harvest plus
aggregate active-week undercapacity shortfall equals `C₀ * f₁₃ + f₁₄`. -/
theorem sum_add_underCap_eq_cap_mul_weeks_add_waste {W : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {hw : Fin W → ℝ} (hhw : ∀ j, 0 ≤ hw j) :
    (∑ j : Fin W, hw j) + ((underCapWeeks C₀ hw).card : ℝ) * model2Profile C₀ 1 hw 2 =
      C₀ * model1Profile C₀ hw 2 + model1Profile C₀ hw 3 := by
  classical
  have hact_sum : ∑ j ∈ activeWeeks hw, hw j = ∑ j : Fin W, hw j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hle : hw j ≤ 0 := not_lt.mp (mt mem_activeWeeks.mpr hj)
    linarith [hhw j]
  have hbal := active_deviation_balance C₀ 1 hw
  rw [Finset.sum_sub_distrib, hact_sum, Finset.sum_const, nsmul_eq_mul,
    card_overCapWeeks_mul_model2Profile_one_eq_waste hC₀ hw, ← model1Profile_two C₀ hw] at hbal
  linarith

/-- Fundamental capacity-weeks-waste inequality: for `0 ≤ C₀` and `∀ j, 0 ≤ hw j`, total harvest
is bounded above by `C₀ * f₁₃ + f₁₄`. -/
theorem sum_le_cap_mul_weeks_add_waste {W : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {hw : Fin W → ℝ}
    (hhw : ∀ j, 0 ≤ hw j) :
    ∑ j : Fin W, hw j ≤ C₀ * model1Profile C₀ hw 2 + model1Profile C₀ hw 3 := by
  have heq := sum_add_underCap_eq_cap_mul_weeks_add_waste hC₀ hhw
  have hnn : 0 ≤ ((underCapWeeks C₀ hw).card : ℝ) * model2Profile C₀ 1 hw 2 :=
    mul_nonneg (Nat.cast_nonneg _) (model2Profile_nonneg C₀ 1 hw 2)
  linarith

/-- Whenever `0 < C₀`, `∀ j, 0 ≤ hw j`, and `f₁₃ < (∑ j, hw j) / C₀`, strictly positive corn waste
(`0 < f₁₄`) is unavoidable. -/
theorem waste_pos_of_weeks_lt_div {W : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀) {hw : Fin W → ℝ}
    (hhw : ∀ j, 0 ≤ hw j) (hlt : model1Profile C₀ hw 2 < (∑ j : Fin W, hw j) / C₀) :
    0 < model1Profile C₀ hw 3 := by
  have hmul : C₀ * model1Profile C₀ hw 2 < ∑ j : Fin W, hw j := by
    rw [lt_div_iff₀ hC₀] at hlt; linarith
  linarith [sum_le_cap_mul_weeks_add_waste hC₀.le hhw]

/-- Zero-waste active-week lower bound (`0 < C₀`, `∀ j, 0 ≤ hw j`, `f₁₄ = 0`). -/
theorem div_le_weeks_of_waste_eq_zero {W : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀) {hw : Fin W → ℝ}
    (hhw : ∀ j, 0 ≤ hw j) (hwaste : model1Profile C₀ hw 3 = 0) :
    (∑ j : Fin W, hw j) / C₀ ≤ model1Profile C₀ hw 2 := by
  rw [div_le_iff₀ hC₀]; linarith [sum_le_cap_mul_weeks_add_waste hC₀.le hhw]

/-- Zero-deviation characterization for Model 1 (`0 ≤ C₀`): `f₁₁ = 0 ∧ f₁₂ = 0 ∧ f₁₄ = 0` holds iff
every active harvest week meets capacity `C₀` exactly. -/
theorem model1Profile_zero_deviation_iff {W : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hw : Fin W → ℝ) :
    model1Profile C₀ hw 0 = 0 ∧ model1Profile C₀ hw 1 = 0 ∧ model1Profile C₀ hw 3 = 0 ↔
      ∀ j ∈ activeWeeks hw, hw j = C₀ := by
  constructor
  · rintro ⟨-, hmax, -⟩ j hj
    have hne : (activeWeeks hw).Nonempty := ⟨j, hj⟩
    simp only [model1Profile_one, hne, ↓reduceDIte] at hmax
    have hle : |C₀ - hw j| ≤ 0 := hmax ▸ Finset.le_sup' (fun k ↦ |C₀ - hw k|) hj
    linarith [sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))]
  · intro hall
    have hzero : ∀ j ∈ activeWeeks hw, |C₀ - hw j| = 0 := fun j hj ↦ by
      rw [hall j hj, sub_self, abs_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [model1Profile_zero]
      by_cases hne : (activeWeeks hw).Nonempty
      · refine le_antisymm ?_ (finsetMedian_nonneg fun _ _ ↦ abs_nonneg _)
        exact (finsetMedian_mono fun j hj ↦ (hzero j hj).le).trans_eq (finsetMedian_const hne 0)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, finsetMedian_empty]
    · rw [model1Profile_one]
      split_ifs with hne
      · refine le_antisymm ((Finset.sup'_le_iff hne _).mpr fun j hj ↦ (hzero j hj).le) ?_
        exact le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |C₀ - hw k|) hne.choose_spec)
      · rfl
    · rw [model1Profile_three]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : 0 < hw j
      · rw [hall j (mem_activeWeeks.mpr hj), sub_self, max_self]
      · exact max_eq_right (by linarith)

/-- Jensen power lower bound for Model 2 (`1 ≤ r`): `(f₂₂|_{r=1}) ^ r ≤ f₂₂` when `J_a ≠ ∅`. -/
theorem rpow_model2Profile_one_le {W : ℕ} {C₀ r : ℝ} {hw : Fin W → ℝ}
    (hne : (overCapWeeks C₀ hw).Nonempty) (hr : 1 ≤ r) :
    model2Profile C₀ 1 hw 1 ^ r ≤ model2Profile C₀ r hw 1 := by
  let s := overCapWeeks C₀ hw
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hw_nn : ∀ _ ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _ ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hmem : ∀ j ∈ s, hw j - C₀ ∈ Set.Ici (0 : ℝ) :=
    fun _ hj ↦ sub_nonneg.mpr (mem_overCapWeeks.mp hj).2.le
  have hjensen := (convexOn_rpow hr).map_sum_le hw_nn hw_sum hmem
  simp only [smul_eq_mul] at hjensen
  rw [model2Profile_one, model2Profile_one, ProbabilityTheory.finsetSampleMean_apply,
    ProbabilityTheory.finsetSampleMean_apply]
  simp_rw [Real.rpow_one]
  calc
    ((∑ j ∈ s, (hw j - C₀)) / (s.card : ℝ)) ^ r
      = (∑ j ∈ s, (s.card : ℝ)⁻¹ * (hw j - C₀)) ^ r := by rw [← Finset.mul_sum, div_eq_inv_mul]
    _ ≤ ∑ j ∈ s, (s.card : ℝ)⁻¹ * (hw j - C₀) ^ r := hjensen
    _ = (∑ j ∈ s, (hw j - C₀) ^ r) / (s.card : ℝ) := by rw [← Finset.mul_sum, div_eq_inv_mul]

/-! #### Model 3 Power & Standard-Deviation Bridges and Even-Sample Separation -/

/-- Reflection-shift simplification for Model 3: `f₃₃ = finsetSampleStdDev (activeWeeks hw) hw`. -/
theorem model3Profile_two_eq_finsetSampleStdDev {W : ℕ} (C₀ r : ℝ) (hw : Fin W → ℝ) :
    model3Profile C₀ r hw 2 = finsetSampleStdDev (activeWeeks hw) hw := by
  rw [model3Profile_two, finsetSampleStdDev_const_sub]

/-- When `J ≠ ∅` and `0 ≤ r`, Model 3's maximum criterion satisfies `f₃₂ = f₁₂ ^ r`. -/
theorem model3Profile_one_eq_rpow {W : ℕ} {C₀ r : ℝ} {hw : Fin W → ℝ}
    (hne : (activeWeeks hw).Nonempty) (hr : 0 ≤ r) :
    model3Profile C₀ r hw 1 = model1Profile C₀ hw 1 ^ r := by
  simp only [model3Profile_one, model1Profile_one, hne, ↓reduceDIte]
  refine le_antisymm ((Finset.sup'_le_iff hne _).mpr fun j hj ↦
      Real.rpow_le_rpow (abs_nonneg _) (Finset.le_sup' (fun k ↦ |C₀ - hw k|) hj) hr) ?_
  obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ |C₀ - hw j|)
  rw [hsup]; exact Finset.le_sup' (fun j ↦ |C₀ - hw j| ^ r) hj₀

/-- For strictly positive exponent `0 < r`, `f₃₂ = f₁₂ ^ r` holds unconditionally. -/
theorem model3Profile_one_eq_rpow_of_pos {W : ℕ} (C₀ : ℝ) {r : ℝ} (hr : 0 < r) (hw : Fin W → ℝ) :
    model3Profile C₀ r hw 1 = model1Profile C₀ hw 1 ^ r := by
  by_cases hne : (activeWeeks hw).Nonempty
  · exact model3Profile_one_eq_rpow hne hr.le
  · simp [hne, Real.zero_rpow hr.ne']

/-- When `|J|` is odd and `0 ≤ r`, Model 3's median criterion satisfies `f₃₁ = f₁₁ ^ r`. -/
theorem model3Profile_zero_eq_rpow_of_odd {W : ℕ} (C₀ : ℝ) {r : ℝ} {hw : Fin W → ℝ}
    (hodd : Odd (activeWeeks hw).card) (hr : 0 ≤ r) :
    model3Profile C₀ r hw 0 = model1Profile C₀ hw 0 ^ r := by
  rw [model3Profile_zero, model1Profile_zero]
  exact finsetMedian_rpow_of_odd hodd (fun _ _ ↦ abs_nonneg _) hr

/-- Unconditional superlinearity between Model 1 and Model 3 medians (`1 ≤ r`): `f₁₁ ^ r ≤ f₃₁`. -/
theorem rpow_model1Profile_zero_le_model3Profile_zero {W : ℕ} (C₀ : ℝ) {r : ℝ} (hr : 1 ≤ r)
    (hw : Fin W → ℝ) :
    model1Profile C₀ hw 0 ^ r ≤ model3Profile C₀ r hw 0 := by
  rw [model1Profile_zero, model3Profile_zero]
  by_cases hne : (activeWeeks hw).Nonempty
  · exact rpow_finsetMedian_le hne (fun _ _ ↦ abs_nonneg _) hr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, finsetMedian_empty, finsetMedian_empty,
      Real.zero_rpow (by linarith)]

/-- Sharpness of `Odd (activeWeeks hw).card`: for every `0 < C₀`, there exists a strictly positive
two-week harvest profile (`|J| = 2` even) with `f₁₁ ^ 2 < f₃₁` strictly at `r = 2`. -/
theorem exists_even_rpow_model1Profile_zero_lt_model3Profile_zero {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ hw : Fin 2 → ℝ, (∀ j, 0 < hw j) ∧ Even (activeWeeks hw).card ∧
      model1Profile C₀ hw 0 ^ (2 : ℝ) < model3Profile C₀ 2 hw 0 := by
  let hw : Fin 2 → ℝ := ![C₀, C₀ + 2]
  have hpos : ∀ j : Fin 2, 0 < hw j := fun j ↦ by fin_cases j <;> dsimp [hw] <;> linarith
  have hact : activeWeeks hw = Finset.univ := by ext j; simp [hpos j]
  let e : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
    { toFun := Subtype.val
      invFun := fun k ↦ ⟨k, Finset.mem_univ k⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hm1 : model1Profile C₀ hw 0 = 1 := by
    rw [model1Profile_zero, hact, finsetMedian_eq_centralSampleMedian_equiv e]
    have hdev : (fun k : Fin 2 ↦ |C₀ - hw (e.symm k)|) = ![0, 2] := by
      ext k; fin_cases k <;> simp [hw, e]
    rw [hdev, ProbabilityTheory.centralSampleMedian_fin_two]; norm_num
  have hm3 : model3Profile C₀ 2 hw 0 = 2 := by
    rw [model3Profile_zero, hact, finsetMedian_eq_centralSampleMedian_equiv e]
    have hdev2 : (fun k : Fin 2 ↦ |C₀ - hw (e.symm k)| ^ (2 : ℝ)) = ![0, 4] := by
      ext k; fin_cases k <;> simp [hw, e]; norm_num
    rw [hdev2, ProbabilityTheory.centralSampleMedian_fin_two]; norm_num
  refine ⟨hw, hpos, ?_, ?_⟩
  · rw [hact, Finset.card_fin]; exact even_two
  · rw [hm1, hm3]; norm_num

/-! #### Scenario 2 Dominance Characterizations and Capacity-Waste Trade-Off -/

/-- Componentwise non-strict dominance for Scenario 2 decomposes into Model 1 dominance and
`cHat₁ ≤ cHat₂`. -/
theorem scenario2Profile_le_iff {W : ℕ} {hw₁ hw₂ : Fin W → ℝ} {cHat₁ cHat₂ : ℝ} :
    scenario2Profile hw₁ cHat₁ ≤ scenario2Profile hw₂ cHat₂ ↔
      model1Profile cHat₁ hw₁ ≤ model1Profile cHat₂ hw₂ ∧ cHat₁ ≤ cHat₂ := by
  rw [Pi.le_def, Pi.le_def, Fin.forall_fin_succ']
  simp only [scenario2Profile_castSucc, Fin.last, Fin.reduceFinMk, scenario2Profile_four]

/-- Strict Pareto dominance (`<` in `Fin 5 → ℝ`) for Scenario 2 holds iff either Model 1 strictly
dominates with `cHat₁ ≤ cHat₂`, or Model 1 weakly dominates with `cHat₁ < cHat₂`. -/
theorem scenario2Profile_lt_iff {W : ℕ} {hw₁ hw₂ : Fin W → ℝ} {cHat₁ cHat₂ : ℝ} :
    scenario2Profile hw₁ cHat₁ < scenario2Profile hw₂ cHat₂ ↔
      (model1Profile cHat₁ hw₁ < model1Profile cHat₂ hw₂ ∧ cHat₁ ≤ cHat₂) ∨
        (model1Profile cHat₁ hw₁ ≤ model1Profile cHat₂ hw₂ ∧ cHat₁ < cHat₂) := by
  rw [Pi.lt_def, scenario2Profile_le_iff, Fin.exists_fin_succ']
  simp only [scenario2Profile_castSucc, Fin.last, Fin.reduceFinMk, scenario2Profile_four]
  constructor
  · rintro ⟨⟨hm_le, hc_le⟩, hlt | hc_lt⟩
    · exact Or.inl ⟨Pi.lt_def.mpr ⟨hm_le, hlt⟩, hc_le⟩
    · exact Or.inr ⟨hm_le, hc_lt⟩
  · rintro (⟨hm_lt, hc_le⟩ | ⟨hm_le, hc_lt⟩)
    · obtain ⟨hm_le, i, hi⟩ := Pi.lt_def.mp hm_lt
      exact ⟨⟨hm_le, hc_le⟩, Or.inl ⟨i, hi⟩⟩
    · exact ⟨⟨hm_le, hc_lt.le⟩, Or.inr hc_lt⟩

/-- Raising capacity from `c₁` to `c₂` (`c₁ < c₂`) strictly reduces Scenario 2's waste objective
whenever some week exceeds `c₁`. -/
theorem scenario2Profile_waste_lt_of_lt {W : ℕ} {hw : Fin W → ℝ} {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) (hover : ∃ j, c₁ < hw j) :
    scenario2Profile hw c₂ 3 < scenario2Profile hw c₁ 3 := by
  obtain ⟨j₀, hj₀⟩ := hover
  rw [scenario2Profile_three, scenario2Profile_three]
  refine Finset.sum_lt_sum (fun j _ ↦ max_le_max_right 0 (by linarith)) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  rw [max_eq_left (by linarith : 0 ≤ hw j₀ - c₁)]; exact max_lt (by linarith) (by linarith)

/-- Lowering capacity (`c₁ < c₂`) on a fixed profile `hw` cannot Pareto-dominate `(hw, c₂)` under
Scenario 2 whenever some week exceeds `c₁`. -/
theorem scenario2Profile_not_lt_of_lt {W : ℕ} {hw : Fin W → ℝ} {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) (hover : ∃ j, c₁ < hw j) :
    ¬ scenario2Profile hw c₁ < scenario2Profile hw c₂ :=
  fun hlt ↦ not_le_of_gt (scenario2Profile_waste_lt_of_lt hc hover) (hlt.le 3)

/-- No candidate `(hw₂, c₂)` with `c₁ < c₂` can Pareto-dominate `(hw₁, c₁)` under Scenario 2. -/
theorem scenario2Profile_not_lt_of_cap_lt {W : ℕ} (hw₁ hw₂ : Fin W → ℝ) {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) : ¬ scenario2Profile hw₂ c₂ < scenario2Profile hw₁ c₁ := by
  intro hlt; have h4 := hlt.le 4; simp only [scenario2Profile_four] at h4; linarith

/-- Pareto trade-off between capacity and waste in Scenario 2: for `c₁ < c₂` and `∃ j, c₁ < hw j`,
`(hw, c₁)` and `(hw, c₂)` are mutually Pareto-incomparable. -/
theorem scenario2Profile_incomparable_of_lt {W : ℕ} {hw : Fin W → ℝ} {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) (hover : ∃ j, c₁ < hw j) :
    ¬ scenario2Profile hw c₁ < scenario2Profile hw c₂ ∧
      ¬ scenario2Profile hw c₂ < scenario2Profile hw c₁ :=
  ⟨scenario2Profile_not_lt_of_lt hc hover, scenario2Profile_not_lt_of_cap_lt hw hw hc⟩

end ObjectiveModels

/-! ### Conserved-Harvest Realizability and Strong Dominance for Scenario 1, Site 0 (Table 4) -/

section Table4Realizability

private lemma orderStatistic_eq_of_monotone {K : ℕ} (k : Fin K) {x : Fin K → ℝ}
    (hx : Monotone x) : TauCeti.orderStatistic k x = x k := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff]
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun i : Fin K ↦ x i ≤ x k :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx (Finset.mem_Iic.mp hi)⟩
    have hcard : k.1 + 1 ≤ (Finset.univ.filter fun i : Fin K ↦ x i ≤ x k).card := by
      simpa [Fin.card_Iic] using Finset.card_le_card hsub
    omega
  · refine not_lt.mp fun h ↦ ?_
    rw [TauCeti.orderStatistic_lt_iff] at h
    have hsub : (Finset.univ.filter fun i : Fin K ↦ x i < x k) ⊆ Finset.Iio k := fun i hi ↦
      Finset.mem_Iio.mpr (not_le.mp fun hki ↦ not_lt_of_ge (hx hki) (Finset.mem_filter.mp hi).2)
    have hcard : (Finset.univ.filter fun i : Fin K ↦ x i < x k).card ≤ k.1 := by
      simpa [Fin.card_Iio] using Finset.card_le_card hsub
    omega

private lemma prefixActiveWeeks_eval {W K : ℕ} [NeZero K] (hK : K ≤ W) {C₀ : ℝ} {hw : Fin W → ℝ}
    (hpos : ∀ j : Fin W, j.1 < K → 0 < hw j) (hzero : ∀ j : Fin W, K ≤ j.1 → hw j = 0)
    (hmono : Monotone (fun k : Fin K ↦ |C₀ - hw (Fin.castLE hK k)|)) :
    (activeWeeks hw).card = K ∧
      model1Profile C₀ hw 0 =
        (|C₀ - hw (Fin.castLE hK ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩)| +
          |C₀ - hw (Fin.castLE hK ⟨K / 2, by have := NeZero.pos K; omega⟩)|) / 2 ∧
      model1Profile C₀ hw 1 =
        |C₀ - hw (Fin.castLE hK ⟨K - 1, by have := NeZero.pos K; omega⟩)| := by
  let d : Fin K → ℝ := fun k ↦ |C₀ - hw (Fin.castLE hK k)|
  have hact_mem : ∀ j : Fin W, j ∈ activeWeeks hw ↔ j.1 < K := fun j ↦ by
    rw [mem_activeWeeks]
    exact ⟨fun hj ↦ not_le.mp fun hge ↦ by rw [hzero j hge] at hj; exact lt_irrefl 0 hj, hpos j⟩
  have hact_eq : activeWeeks hw =
      Finset.univ.map ⟨Fin.castLE hK, Fin.castLE_injective hK⟩ := by
    ext j
    simp only [hact_mem, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
  have hcard : (activeWeeks hw).card = K := by rw [hact_eq, Finset.card_map, Finset.card_fin]
  let e : activeWeeks hw ≃ Fin K :=
    { toFun := fun x ↦ ⟨x.1.1, (hact_mem x.1).mp x.2⟩
      invFun := fun k ↦ ⟨Fin.castLE hK k, (hact_mem _).mpr k.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hmed : model1Profile C₀ hw 0 =
      (d ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ +
        d ⟨K / 2, by have := NeZero.pos K; omega⟩) / 2 := by
    rw [model1Profile_zero, finsetMedian_eq_centralSampleMedian_equiv e]
    change ProbabilityTheory.centralSampleMedian d = _
    rw [ProbabilityTheory.centralSampleMedian_def,
      orderStatistic_eq_of_monotone _ hmono, orderStatistic_eq_of_monotone _ hmono]
  have hne : (activeWeeks hw).Nonempty := Finset.card_pos.mp (hcard ▸ NeZero.pos K)
  have hmax : model1Profile C₀ hw 1 = d ⟨K - 1, by have := NeZero.pos K; omega⟩ := by
    simp only [model1Profile_one, hne, ↓reduceDIte]
    let kLast : Fin K := ⟨K - 1, by have := NeZero.pos K; omega⟩
    refine le_antisymm ((Finset.sup'_le_iff hne _).mpr fun j hj ↦ ?_)
      (Finset.le_sup' (fun j ↦ |C₀ - hw j|) ((hact_mem _).mpr kLast.2))
    have hjK : j.1 < K := (hact_mem j).mp hj
    have hle : (⟨j.1, hjK⟩ : Fin K) ≤ kLast := Fin.mk_le_mk.mpr (by omega); exact hmono hle
  exact ⟨hcard, hmed, hmax⟩

private lemma sum_fin_eq_Ico (g : ℕ → ℝ) (W : ℕ) :
    (∑ j : Fin W, g j.1) = ∑ n ∈ Finset.Ico 0 W, g n := by
  rw [Fin.sum_univ_eq_sum_range g W, show Finset.range W = Finset.Ico 0 W by ext n; simp]

private lemma sum_Ico_ite_lt {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) (c : ℝ) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.Ico a b, if n < m then c else g n) =
      ((m - a : ℕ) : ℝ) * c + ∑ n ∈ Finset.Ico m b, g n := by
  rw [← Finset.sum_Ico_consecutive _ ham hmb]
  have h1 : (∑ n ∈ Finset.Ico a m, if n < m then c else g n) = ((m - a : ℕ) : ℝ) * c :=
    (Finset.sum_congr (g := fun _ ↦ c) rfl fun n hn ↦ by simp [(Finset.mem_Ico.mp hn).2]).trans
      (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])
  have h2 : (∑ n ∈ Finset.Ico m b, if n < m then c else g n) = ∑ n ∈ Finset.Ico m b, g n :=
    Finset.sum_congr rfl fun n hn ↦ by simp [not_lt.mpr (Finset.mem_Ico.mp hn).1]
  rw [h1, h2]

/-- Conserved-harvest 54-week profile realizing `p*` in Table 4 (`C₀ = 7,000`, sum `364,235`). -/
def table4StarProfile (j : Fin 54) : ℝ :=
  if j.1 < 43 then 6947 else if j.1 < 44 then 8292 else if j.1 < 50 then 9537 else 0
/-- Definitional unfolding of `table4StarProfile`. -/
theorem table4StarProfile_def (j : Fin 54) :
    table4StarProfile j =
      if j.1 < 43 then 6947 else if j.1 < 44 then 8292 else if j.1 < 50 then 9537 else 0 := rfl
/-- Every weekly harvest entry of `table4StarProfile` is nonnegative. -/
theorem table4StarProfile_nonneg (j : Fin 54) : 0 ≤ table4StarProfile j := by
  rw [table4StarProfile_def]; split_ifs <;> norm_num
/-- Total conserved harvest of `table4StarProfile` across the 54-week horizon equals `364,235`. -/
theorem sum_table4StarProfile : ∑ j : Fin 54, table4StarProfile j = 364235 := by
  simp_rw [table4StarProfile_def]
  rw [sum_fin_eq_Ico (fun n ↦
      if n < 43 then (6947 : ℝ) else if n < 44 then 8292 else if n < 50 then 9537 else 0) 54,
    sum_Ico_ite_lt (by omega : 0 ≤ 43) (by omega : 43 ≤ 54),
    sum_Ico_ite_lt (by omega : 43 ≤ 44) (by omega : 44 ≤ 54),
    sum_Ico_ite_lt (by omega : 44 ≤ 50) (by omega : 50 ≤ 54)]
  norm_num
/-- `table4StarProfile` realizes `![53, 2537, 50, 16514]` under `model1Profile 7000`. -/
theorem model1Profile_table4StarProfile :
    model1Profile 7000 table4StarProfile = ![53, 2537, 50, 16514] := by
  have hdev : ∀ k : Fin 50, |7000 - table4StarProfile (Fin.castLE (by omega) k)| =
      if k.1 < 43 then 53 else if k.1 < 44 then 1292 else 2537 := fun k ↦ by
    have hk : k.1 < 50 := k.2
    simp only [table4StarProfile_def, Fin.val_castLE, hk, ↓reduceIte]; split_ifs <;> norm_num
  have hmono : Monotone (fun k : Fin 50 ↦
      |7000 - table4StarProfile (Fin.castLE (by omega) k)|) := by
    intro a b hab; have hab' : a.1 ≤ b.1 := hab; dsimp only
    rw [hdev a, hdev b]; split_ifs <;> first | omega | norm_num
  obtain ⟨hcard, hmed, hmax⟩ := prefixActiveWeeks_eval (K := 50) (by omega)
    (fun j hj ↦ by rw [table4StarProfile_def]; split_ifs <;> first | omega | norm_num)
    (fun j hj ↦ by rw [table4StarProfile_def]; split_ifs <;> first | omega | rfl) hmono
  have hwaste : model1Profile 7000 table4StarProfile 3 = 16514 := by
    rw [model1Profile_three]
    have hpt : ∀ j : Fin 54, max (table4StarProfile j - 7000) 0 =
        if j.1 < 43 then 0 else if j.1 < 44 then 1292 else if j.1 < 50 then 2537 else 0 :=
      fun j ↦ by rw [table4StarProfile_def]; split_ifs <;> norm_num
    simp_rw [hpt]
    rw [sum_fin_eq_Ico (fun n ↦
        if n < 43 then (0 : ℝ) else if n < 44 then 1292 else if n < 50 then 2537 else 0) 54,
      sum_Ico_ite_lt (by omega : 0 ≤ 43) (by omega : 43 ≤ 54),
      sum_Ico_ite_lt (by omega : 43 ≤ 44) (by omega : 44 ≤ 54),
      sum_Ico_ite_lt (by omega : 44 ≤ 50) (by omega : 50 ≤ 54)]
    norm_num
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [hmed, hdev, hdev]; norm_num
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hmax, hdev]; norm_num
  · simp [hcard]
  · simpa using hwaste

/-- Conserved-harvest 54-week profile realizing `p_challenge` in Table 4 (`C₀ = 7,000`). -/
def table4ChallengeProfile (j : Fin 54) : ℝ :=
  if j.1 < 27 then 6177 else if j.1 < 45 then 5952 else if j.1 < 46 then 11080
  else if j.1 < 53 then 11320 else 0
/-- Definitional unfolding of `table4ChallengeProfile`. -/
theorem table4ChallengeProfile_def (j : Fin 54) :
    table4ChallengeProfile j =
      if j.1 < 27 then 6177 else if j.1 < 45 then 5952 else if j.1 < 46 then 11080
      else if j.1 < 53 then 11320 else 0 := rfl
/-- Every weekly harvest entry of `table4ChallengeProfile` is nonnegative. -/
theorem table4ChallengeProfile_nonneg (j : Fin 54) : 0 ≤ table4ChallengeProfile j := by
  rw [table4ChallengeProfile_def]; split_ifs <;> norm_num
/-- Total conserved harvest of `table4ChallengeProfile` across the 54-week horizon is `364,235`. -/
theorem sum_table4ChallengeProfile : ∑ j : Fin 54, table4ChallengeProfile j = 364235 := by
  simp_rw [table4ChallengeProfile_def]
  rw [sum_fin_eq_Ico (fun n ↦
      if n < 27 then (6177 : ℝ) else if n < 45 then 5952 else if n < 46 then 11080
      else if n < 53 then 11320 else 0) 54,
    sum_Ico_ite_lt (by omega : 0 ≤ 27) (by omega : 27 ≤ 54),
    sum_Ico_ite_lt (by omega : 27 ≤ 45) (by omega : 45 ≤ 54),
    sum_Ico_ite_lt (by omega : 45 ≤ 46) (by omega : 46 ≤ 54),
    sum_Ico_ite_lt (by omega : 46 ≤ 53) (by omega : 53 ≤ 54)]
  norm_num
/-- `table4ChallengeProfile` realizes `![823, 4320, 53, 34320]` under `model1Profile 7000`. -/
theorem model1Profile_table4ChallengeProfile :
    model1Profile 7000 table4ChallengeProfile = ![823, 4320, 53, 34320] := by
  have hdev : ∀ k : Fin 53, |7000 - table4ChallengeProfile (Fin.castLE (by omega) k)| =
      if k.1 < 27 then 823 else if k.1 < 45 then 1048 else if k.1 < 46 then 4080 else 4320 :=
    fun k ↦ by
      have hk : k.1 < 53 := k.2
      simp only [table4ChallengeProfile_def, Fin.val_castLE, hk, ↓reduceIte]; split_ifs <;> norm_num
  have hmono : Monotone (fun k : Fin 53 ↦
      |7000 - table4ChallengeProfile (Fin.castLE (by omega) k)|) := by
    intro a b hab; have hab' : a.1 ≤ b.1 := hab; dsimp only
    rw [hdev a, hdev b]; split_ifs <;> first | omega | norm_num
  obtain ⟨hcard, hmed, hmax⟩ := prefixActiveWeeks_eval (K := 53) (by omega)
    (fun j hj ↦ by rw [table4ChallengeProfile_def]; split_ifs <;> first | omega | norm_num)
    (fun j hj ↦ by rw [table4ChallengeProfile_def]; split_ifs <;> first | omega | rfl) hmono
  have hwaste : model1Profile 7000 table4ChallengeProfile 3 = 34320 := by
    rw [model1Profile_three]
    have hpt : ∀ j : Fin 54, max (table4ChallengeProfile j - 7000) 0 =
        if j.1 < 45 then 0 else if j.1 < 46 then 4080 else if j.1 < 53 then 4320 else 0 :=
      fun j ↦ by rw [table4ChallengeProfile_def]; split_ifs <;> first | omega | norm_num
    simp_rw [hpt]
    rw [sum_fin_eq_Ico (fun n ↦
        if n < 45 then (0 : ℝ) else if n < 46 then 4080 else if n < 53 then 4320 else 0) 54,
      sum_Ico_ite_lt (by omega : 0 ≤ 45) (by omega : 45 ≤ 54),
      sum_Ico_ite_lt (by omega : 45 ≤ 46) (by omega : 46 ≤ 54),
      sum_Ico_ite_lt (by omega : 46 ≤ 53) (by omega : 53 ≤ 54)]
    norm_num
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [hmed, hdev]; norm_num
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hmax, hdev]; norm_num
  · simp [hcard]
  · simpa using hwaste

/-- Conserved-harvest 54-week profile realizing `p_initial` in Table 4 (`C₀ = 7,000`). -/
def table4InitialProfile (j : Fin 54) : ℝ :=
  if j.1 < 26 then 6900 else if j.1 < 28 then 2988 else if j.1 < 43 then 1733
  else if j.1 < 48 then 1732 else if j.1 < 49 then 13094 else 26222
/-- Definitional unfolding of `table4InitialProfile`. -/
theorem table4InitialProfile_def (j : Fin 54) :
    table4InitialProfile j =
      if j.1 < 26 then 6900 else if j.1 < 28 then 2988 else if j.1 < 43 then 1733
      else if j.1 < 48 then 1732 else if j.1 < 49 then 13094 else 26222 := rfl
/-- Every weekly harvest entry of `table4InitialProfile` is nonnegative. -/
theorem table4InitialProfile_nonneg (j : Fin 54) : 0 ≤ table4InitialProfile j := by
  rw [table4InitialProfile_def]; split_ifs <;> norm_num
/-- Total conserved harvest of `table4InitialProfile` across the 54-week horizon is `364,235`. -/
theorem sum_table4InitialProfile : ∑ j : Fin 54, table4InitialProfile j = 364235 := by
  simp_rw [table4InitialProfile_def]
  rw [sum_fin_eq_Ico (fun n ↦
      if n < 26 then (6900 : ℝ) else if n < 28 then 2988 else if n < 43 then 1733
      else if n < 48 then 1732 else if n < 49 then 13094 else 26222) 54,
    sum_Ico_ite_lt (by omega : 0 ≤ 26) (by omega : 26 ≤ 54),
    sum_Ico_ite_lt (by omega : 26 ≤ 28) (by omega : 28 ≤ 54),
    sum_Ico_ite_lt (by omega : 28 ≤ 43) (by omega : 43 ≤ 54),
    sum_Ico_ite_lt (by omega : 43 ≤ 48) (by omega : 48 ≤ 54),
    sum_Ico_ite_lt (by omega : 48 ≤ 49) (by omega : 49 ≤ 54),
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  norm_num
/-- `table4InitialProfile` realizes `![4012, 19222, 54, 102204]` under `model1Profile 7000`. -/
theorem model1Profile_table4InitialProfile :
    model1Profile 7000 table4InitialProfile = ![4012, 19222, 54, 102204] := by
  have hdev : ∀ k : Fin 54, |7000 - table4InitialProfile (Fin.castLE le_rfl k)| =
      if k.1 < 26 then 100 else if k.1 < 28 then 4012 else if k.1 < 43 then 5267
      else if k.1 < 48 then 5268 else if k.1 < 49 then 6094 else 19222 := fun k ↦ by
    simp only [table4InitialProfile_def, Fin.val_castLE]; split_ifs <;> norm_num
  have hmono : Monotone (fun k : Fin 54 ↦
      |7000 - table4InitialProfile (Fin.castLE le_rfl k)|) := by
    intro a b hab; have hab' : a.1 ≤ b.1 := hab; dsimp only
    rw [hdev a, hdev b]; split_ifs <;> first | omega | norm_num
  obtain ⟨hcard, hmed, hmax⟩ := prefixActiveWeeks_eval (K := 54) le_rfl
    (fun j _ ↦ by rw [table4InitialProfile_def]; split_ifs <;> norm_num)
    (fun j hj ↦ absurd j.2 (not_lt_of_ge hj)) hmono
  have hwaste : model1Profile 7000 table4InitialProfile 3 = 102204 := by
    rw [model1Profile_three]
    have hpt : ∀ j : Fin 54, max (table4InitialProfile j - 7000) 0 =
        if j.1 < 48 then 0 else if j.1 < 49 then 6094 else 19222 :=
      fun j ↦ by rw [table4InitialProfile_def]; split_ifs <;> first | omega | norm_num
    simp_rw [hpt]
    rw [sum_fin_eq_Ico (fun n ↦ if n < 48 then (0 : ℝ) else if n < 49 then 6094 else 19222) 54,
      sum_Ico_ite_lt (by omega : 0 ≤ 48) (by omega : 48 ≤ 54),
      sum_Ico_ite_lt (by omega : 48 ≤ 49) (by omega : 49 ≤ 54),
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    norm_num
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [hmed, hdev, hdev]; norm_num
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hmax, hdev]; norm_num
  · simp [hcard]
  · simpa using hwaste

/-- At Site 0 (`C₀ = 7,000`), `table4StarProfile` strongly dominates `table4ChallengeProfile`
(`53 < 823`, `2537 < 4320`, `50 < 53`, `16514 < 34320`). -/
theorem stronglyDominates_table4_star_challenge :
    Multiobjective.StronglyDominates (model1Profile 7000 table4StarProfile)
      (model1Profile 7000 table4ChallengeProfile) := by
  rw [model1Profile_table4StarProfile, model1Profile_table4ChallengeProfile,
    Multiobjective.stronglyDominates_iff]; intro i; fin_cases i <;> norm_num

/-- At Site 0 (`C₀ = 7,000`), `table4ChallengeProfile` strongly dominates `table4InitialProfile`
(`823 < 4012`, `4320 < 19222`, `53 < 54`, `34320 < 102204`). -/
theorem stronglyDominates_table4_challenge_initial :
    Multiobjective.StronglyDominates (model1Profile 7000 table4ChallengeProfile)
      (model1Profile 7000 table4InitialProfile) := by
  rw [model1Profile_table4ChallengeProfile, model1Profile_table4InitialProfile,
    Multiobjective.stronglyDominates_iff]; intro i; fin_cases i <;> norm_num

/-- At Site 0 (`C₀ = 7,000`), `table4StarProfile` strongly dominates `table4InitialProfile`. -/
theorem stronglyDominates_table4_star_initial :
    Multiobjective.StronglyDominates (model1Profile 7000 table4StarProfile)
      (model1Profile 7000 table4InitialProfile) :=
  stronglyDominates_table4_star_challenge.trans stronglyDominates_table4_challenge_initial

/-- At Site 0 (`C₀ = 7,000`) with conserved harvest `364,235`, harvesting in `≤ 52` active weeks
incurs strictly positive corn waste (`0 < f₁₄`). -/
theorem table4_conserved_waste_pos_of_weeks_le_52 {W : ℕ} {hw : Fin W → ℝ}
    (hhw : ∀ j, 0 ≤ hw j) (hsum : ∑ j : Fin W, hw j = 364235)
    (hweeks : model1Profile 7000 hw 2 ≤ 52) : 0 < model1Profile 7000 hw 3 :=
  waste_pos_of_weeks_lt_div (by norm_num) hhw (by rw [hsum]; linarith)

/-- At Site 0 (`C₀ = 7,000`) with conserved harvest `364,235`, achieving zero corn waste (`f₁₄ = 0`)
requires at least `53` active harvest weeks. -/
theorem table4_conserved_weeks_ge_53_of_waste_eq_zero {W : ℕ} {hw : Fin W → ℝ}
    (hhw : ∀ j, 0 ≤ hw j) (hsum : ∑ j : Fin W, hw j = 364235)
    (hwaste : model1Profile 7000 hw 3 = 0) : 53 ≤ (activeWeeks hw).card := by
  have hdiv := div_le_weeks_of_waste_eq_zero (by norm_num : (0 : ℝ) < 7000) hhw hwaste
  rw [hsum, model1Profile_two] at hdiv
  have hgt : (52 : ℕ) < (activeWeeks hw).card := by
    exact_mod_cast (by linarith : (52 : ℝ) < ((activeWeeks hw).card : ℝ))
  omega

end Table4Realizability

end Papers.arxiv_2503_20517
