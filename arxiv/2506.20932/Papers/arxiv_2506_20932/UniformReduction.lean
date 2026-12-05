module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Thinning to
   Improve Two‐Sample Discrepancy", arXiv:2506.20932v2, https://arxiv.org/abs/2506.20932v2, DOI:
   https://doi.org/10.1002/rsa.70049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.IntegralTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Discrepancy Carriers, Online Stream Rules, and Reduction to Uniform Marginals

This module formalizes the discrepancy carriers and retained-online stream thinning model of
Section 1 together with the coordinatewise Rüschendorf randomized probability integral transform,
Gaussian mixture perturbation, strict-monotone sublevel preservation, and lossless uniform-marginal
reduction of Section 2 of Smirnov and Vershynin, *Thinning to improve two-sample discrepancy*
(`arXiv:2506.20932`).

## Main declarations

* `Papers.«arxiv-2506.20932».sampleSetDiscrepancy`,
  `Papers.«arxiv-2506.20932».twoSampleDiscrepancy`,
  `Papers.«arxiv-2506.20932».thinnedTwoSampleDiscrepancy`: empirical set discrepancy and
  half-infinite box discrepancy `D_{n,n}` between two finite or thinned samples in `Fin d → ℝ`.
* `Papers.«arxiv-2506.20932».signDiscrepancyAt`,
  `Papers.«arxiv-2506.20932».maxSignDiscrepancy`,
  `Papers.«arxiv-2506.20932».thinnedSignDiscrepancyAt`,
  `Papers.«arxiv-2506.20932».thinnedMaxSignDiscrepancy`: prefix sign discrepancy `disc_k(B)`, its
  maximum over `1 ≤ k ≤ m` and `B = Set.Iic b`, and thinned counterparts.
* `Papers.«arxiv-2506.20932».exists_rat_grid_mem_Iic_iff`,
  `Papers.«arxiv-2506.20932».twoSampleDiscrepancy_eq_sSup_rat`,
  `Papers.«arxiv-2506.20932».maxSignDiscrepancy_eq_sSup_rat`,
  `Papers.«arxiv-2506.20932».measurable_twoSampleDiscrepancy`,
  `Papers.«arxiv-2506.20932».measurable_thinnedTwoSampleDiscrepancy`,
  `Papers.«arxiv-2506.20932».measurable_maxSignDiscrepancy`,
  `Papers.«arxiv-2506.20932».measurable_thinnedMaxSignDiscrepancy`: rational-grid reduction over
  `Fin d → ℚ`, joint Borel measurability, and `L¹` integrability.
* `Papers.«arxiv-2506.20932».starDiscrepancy`,
  `Papers.«arxiv-2506.20932».twoSampleDiscrepancy_le_add_starDiscrepancy`: star discrepancy
  `D^*(x_1, …, x_n)` and triangle inequality `D_{n,n} ≤ D^*(X) + D^*(Y)`.
* `Papers.«arxiv-2506.20932».streamPrefix`,
  `Papers.«arxiv-2506.20932».evalOnlineKeep`,
  `Papers.«arxiv-2506.20932».IsRetainedOnlineStreamRule`,
  `Papers.«arxiv-2506.20932».measurable_evalOnlineKeep`: causal online keep/discard rules depending
  only on the current item, algorithm randomness, and previously retained items.
* `Papers.«arxiv-2506.20932».coordIntegralTransform`,
  `Papers.«arxiv-2506.20932».gaussianMixturePerturb`,
  `Papers.«arxiv-2506.20932».strictMono_cdf_marginal_gaussianMixturePerturb`,
  `Papers.«arxiv-2506.20932».maxSignDiscrepancy_le_coordIntegralTransform_of_strictMono`,
  `Papers.«arxiv-2506.20932».uniformMarginalPushforward`,
  `Papers.«arxiv-2506.20932».hasLaw_marginal_uniformMarginalPushforward`,
  `Papers.«arxiv-2506.20932».exists_online_stream_thinning_of_uniformMarginalPushforward`,
  `Papers.«arxiv-2506.20932».stream_discrepancy_all_of_uniformMarginals`: coordinatewise
  Rüschendorf transform, Gaussian mixture perturbation, Lemma 1, and Lemma 2 uniform reduction.
* `Papers.«arxiv-2506.20932».exists_coupled_rademacher_linear_signDiscrepancy`,
  `Papers.«arxiv-2506.20932».exists_nontrivial_uniformReduction_witness`: linear lower bound under
  coupled signs (`≥ (3 / 4) * n`) and 2D mixed atomic-Gaussian non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2506.20932`):
  - Section 1 (`\label{intro}`, `\label{Dnn}`, `\label{eq: sign discrepancy}`, star discrepancy):
    `twoSampleDiscrepancy`, `thinnedTwoSampleDiscrepancy`, `maxSignDiscrepancy`,
    `thinnedMaxSignDiscrepancy`, `starDiscrepancy`, `twoSampleDiscrepancy_le_add_starDiscrepancy`,
    `IsRetainedOnlineStreamRule`.
  - Section 2 (`\label{reduction}`, `\label{u_transform}`, uniform-marginal reduction):
    `coordIntegralTransform`, `gaussianMixturePerturb`,
    `strictMono_cdf_marginal_gaussianMixturePerturb`,
    `maxSignDiscrepancy_le_coordIntegralTransform_of_strictMono`, `uniformMarginalPushforward`,
    `hasLaw_marginal_uniformMarginalPushforward`,
    `exists_online_stream_thinning_of_uniformMarginalPushforward`,
    `stream_discrepancy_all_of_uniformMarginals`.
-/

public section

namespace Papers.arxiv_2506_20932

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Two-sample discrepancy, sign discrepancy, and star discrepancy -/

private lemma measurableSet_Iic_pi {d : ℕ} (b : Fin d → ℝ) : MeasurableSet (Set.Iic b) := by
  have h : Set.Iic b = ⋂ r : Fin d, (fun z : Fin d → ℝ ↦ z r) ⁻¹' Set.Iic (b r) := by
    ext z; simp [Pi.le_def]
  exact h ▸ MeasurableSet.iInter fun r ↦ measurableSet_Iic.preimage (measurable_pi_apply r)

private lemma indicator_one_congr {E₁ E₂ : Type*} {A : Set E₁} {B : Set E₂} {z₁ : E₁} {z₂ : E₂}
    (h : z₁ ∈ A ↔ z₂ ∈ B) :
    A.indicator (fun _ ↦ (1 : ℝ)) z₁ = B.indicator (fun _ ↦ (1 : ℝ)) z₂ := by
  by_cases hz : z₁ ∈ A
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (h.mp hz)]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (hz ∘ h.mpr)]

private lemma sum_indicator_one_eq_card_filter {E γ : Type*} [Fintype γ] (Z : γ → E)
    (B : Set E) [DecidablePred (· ∈ B)] :
    (∑ i : γ, B.indicator (fun _ ↦ (1 : ℝ)) (Z i)) =
      ((Finset.univ.filter fun i ↦ Z i ∈ B).card : ℝ) := by
  simp [Set.indicator_apply]

private lemma sum_indicator_one_le_card {E α : Type*} [Fintype α] (X : α → E) (B : Set E) :
    ∑ i : α, B.indicator (fun _ ↦ (1 : ℝ)) (X i) ≤ Fintype.card α :=
  (Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (X i)).trans_eq
    (by simp)

private lemma sum_indicator_one_nonneg {E α : Type*} [Fintype α] (X : α → E) (B : Set E) :
    0 ≤ ∑ i : α, B.indicator (fun _ ↦ (1 : ℝ)) (X i) :=
  Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (X i)

/-- Empirical set discrepancy `|#{i : X_i ∈ B} - #{j : Y_j ∈ B}|` between two finite samples. -/
noncomputable def sampleSetDiscrepancy {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) (B : Set (Fin d → ℝ)) : ℝ :=
  |(∑ i : α, B.indicator (fun _ ↦ (1 : ℝ)) (X i)) -
    (∑ j : β, B.indicator (fun _ ↦ (1 : ℝ)) (Y j))|

theorem sampleSetDiscrepancy_def {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    sampleSetDiscrepancy X Y B =
      |(∑ i : α, B.indicator (fun _ ↦ (1 : ℝ)) (X i)) -
        (∑ j : β, B.indicator (fun _ ↦ (1 : ℝ)) (Y j))| := by rfl

@[simp]
theorem sampleSetDiscrepancy_eq_abs_card_sub_card {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) (B : Set (Fin d → ℝ)) [DecidablePred (· ∈ B)] :
    sampleSetDiscrepancy X Y B =
      |((Finset.univ.filter fun i ↦ X i ∈ B).card : ℝ) -
        ((Finset.univ.filter fun j ↦ Y j ∈ B).card : ℝ)| := by
  rw [sampleSetDiscrepancy_def, sum_indicator_one_eq_card_filter, sum_indicator_one_eq_card_filter]

/-- `sampleSetDiscrepancy X Y B` is deterministically bounded by `#α + #β`. -/
theorem sampleSetDiscrepancy_le_card_add_card {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    sampleSetDiscrepancy X Y B ≤ Fintype.card α + Fintype.card β := by
  rw [sampleSetDiscrepancy_def]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_of_nonneg (sum_indicator_one_nonneg X B)).trans_le (sum_indicator_one_le_card X B))
    ((abs_of_nonneg (sum_indicator_one_nonneg Y B)).trans_le (sum_indicator_one_le_card Y B)))

/-- Two-sample discrepancy `D_{n,n} = sup_{b ∈ ℝ^d} disc((-∞, b_1] × ⋯ × (-∞, b_d])`. -/
noncomputable def twoSampleDiscrepancy {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) : ℝ :=
  sSup (Set.range fun b : Fin d → ℝ ↦ sampleSetDiscrepancy X Y (Set.Iic b))

theorem twoSampleDiscrepancy_def {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) :
    twoSampleDiscrepancy X Y =
      sSup (Set.range fun b : Fin d → ℝ ↦ sampleSetDiscrepancy X Y (Set.Iic b)) := by rfl

private lemma bddAbove_range_sampleSetDiscrepancy {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) :
    BddAbove (Set.range fun b : Fin d → ℝ ↦ sampleSetDiscrepancy X Y (Set.Iic b)) :=
  ⟨Fintype.card α + Fintype.card β, by
    rintro _ ⟨b, rfl⟩; exact sampleSetDiscrepancy_le_card_add_card X Y (Set.Iic b)⟩

/-- `twoSampleDiscrepancy` is nonnegative. -/
theorem twoSampleDiscrepancy_nonneg {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) : 0 ≤ twoSampleDiscrepancy X Y :=
  (abs_nonneg _).trans (le_csSup (bddAbove_range_sampleSetDiscrepancy X Y) ⟨0, rfl⟩)

theorem twoSampleDiscrepancy_le_iff {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) {M : ℝ} :
    twoSampleDiscrepancy X Y ≤ M ↔
      ∀ b : Fin d → ℝ, sampleSetDiscrepancy X Y (Set.Iic b) ≤ M := by
  rw [twoSampleDiscrepancy_def, csSup_le_iff (bddAbove_range_sampleSetDiscrepancy X Y)
    (Set.range_nonempty _)]
  simp

/-- `twoSampleDiscrepancy X Y` is deterministically at most `#α + #β`. -/
theorem twoSampleDiscrepancy_le_card_add_card {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) :
    twoSampleDiscrepancy X Y ≤ Fintype.card α + Fintype.card β :=
  (twoSampleDiscrepancy_le_iff X Y).mpr fun b ↦
    sampleSetDiscrepancy_le_card_add_card X Y (Set.Iic b)

/-- Thinned two-sample discrepancy over all half-infinite boxes `Set.Iic b`. -/
noncomputable def thinnedTwoSampleDiscrepancy {d n : ℕ} (keepX keepY : Fin n → Bool)
    (X Y : Fin n → Fin d → ℝ) : ℝ :=
  sSup (Set.range fun b : Fin d → ℝ ↦
    |(∑ i : Fin n, if keepX i then (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (X i) else 0) -
      (∑ j : Fin n, if keepY j then (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (Y j) else 0)|)

theorem thinnedTwoSampleDiscrepancy_def {d n : ℕ} (keepX keepY : Fin n → Bool)
    (X Y : Fin n → Fin d → ℝ) :
    thinnedTwoSampleDiscrepancy keepX keepY X Y =
      sSup (Set.range fun b : Fin d → ℝ ↦
        |(∑ i : Fin n, if keepX i then (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (X i) else 0) -
          (∑ j : Fin n,
            if keepY j then (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (Y j) else 0)|) := by rfl

/-- `thinnedTwoSampleDiscrepancy` agrees with `twoSampleDiscrepancy` on the retained subtypes. -/
theorem thinnedTwoSampleDiscrepancy_eq_twoSampleDiscrepancy {d n : ℕ}
    (keepX keepY : Fin n → Bool) (X Y : Fin n → Fin d → ℝ) :
    thinnedTwoSampleDiscrepancy keepX keepY X Y =
      twoSampleDiscrepancy (fun i : {i : Fin n // keepX i = true} ↦ X i.1)
        (fun j : {j : Fin n // keepY j = true} ↦ Y j.1) := by
  have hsub : ∀ (keep : Fin n → Bool) (Z : Fin n → Fin d → ℝ) (b : Fin d → ℝ),
      (∑ i : Fin n, if keep i then (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (Z i) else 0) =
        ∑ i : {i : Fin n // keep i = true},
          (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (Z i.1) := fun keep Z b ↦ by
    rw [← Finset.sum_filter,
      Finset.sum_subtype (Finset.univ.filter fun i : Fin n ↦ keep i = true)
        (fun _ ↦ Finset.mem_filter_univ _)]
  rw [thinnedTwoSampleDiscrepancy_def, twoSampleDiscrepancy_def]
  congr 1; ext r; simp only [Set.mem_range]
  exact exists_congr fun b ↦ by rw [sampleSetDiscrepancy_def, hsub keepX X b, hsub keepY Y b]

@[simp, grind =]
theorem thinnedTwoSampleDiscrepancy_true {d n : ℕ} (X Y : Fin n → Fin d → ℝ) :
    thinnedTwoSampleDiscrepancy (fun _ ↦ true) (fun _ ↦ true) X Y = twoSampleDiscrepancy X Y := by
  rw [thinnedTwoSampleDiscrepancy_def, twoSampleDiscrepancy_def]
  simp_rw [sampleSetDiscrepancy_def, ite_true]

/-- `thinnedTwoSampleDiscrepancy` is nonnegative. -/
theorem thinnedTwoSampleDiscrepancy_nonneg {d n : ℕ} (keepX keepY : Fin n → Bool)
    (X Y : Fin n → Fin d → ℝ) : 0 ≤ thinnedTwoSampleDiscrepancy keepX keepY X Y := by
  rw [thinnedTwoSampleDiscrepancy_eq_twoSampleDiscrepancy]; exact twoSampleDiscrepancy_nonneg _ _

/-- `thinnedTwoSampleDiscrepancy` is deterministically bounded by `2 * n`. -/
theorem thinnedTwoSampleDiscrepancy_le_two_mul_nat {d n : ℕ} (keepX keepY : Fin n → Bool)
    (X Y : Fin n → Fin d → ℝ) :
    thinnedTwoSampleDiscrepancy keepX keepY X Y ≤ 2 * (n : ℝ) := by
  rw [thinnedTwoSampleDiscrepancy_eq_twoSampleDiscrepancy]
  have hcardX : (Fintype.card {i : Fin n // keepX i = true} : ℝ) ≤ n := by
    exact_mod_cast (Fintype.card_subtype_le fun i : Fin n ↦ keepX i = true).trans_eq
      (Fintype.card_fin n)
  have hcardY : (Fintype.card {j : Fin n // keepY j = true} : ℝ) ≤ n := by
    exact_mod_cast (Fintype.card_subtype_le fun j : Fin n ↦ keepY j = true).trans_eq
      (Fintype.card_fin n)
  exact (twoSampleDiscrepancy_le_card_add_card _ _).trans (by linarith)

/-- Prefix sign discrepancy `disc_k(B) = |∑_{i < k} ε_i 1_{x_i ∈ B}|` at step `k` on `B`. -/
noncomputable def signDiscrepancyAt {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ)
    (k : ℕ) (B : Set (Fin d → ℝ)) : ℝ :=
  |∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
    ε i * B.indicator (fun _ ↦ (1 : ℝ)) (x i)|

theorem signDiscrepancyAt_def {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ)
    (k : ℕ) (B : Set (Fin d → ℝ)) :
    signDiscrepancyAt x ε k B =
      |∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
        ε i * B.indicator (fun _ ↦ (1 : ℝ)) (x i)| := by rfl

/-- `signDiscrepancyAt x ε k B` is bounded by `∑ i, |ε i|`. -/
theorem signDiscrepancyAt_le_sum_abs {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ)
    (k : ℕ) (B : Set (Fin d → ℝ)) : signDiscrepancyAt x ε k B ≤ ∑ i : Fin m, |ε i| := by
  rw [signDiscrepancyAt_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _))
  rw [abs_mul, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (x i))]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (x i))

/-- Maximum prefix sign discrepancy `sup_{1 ≤ k ≤ m, b ∈ ℝ^d} disc_k((-∞, b])`. -/
noncomputable def maxSignDiscrepancy {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k ∈ Set.Icc 1 m, ∃ b : Fin d → ℝ, r = signDiscrepancyAt x ε k (Set.Iic b)}

theorem maxSignDiscrepancy_def {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    maxSignDiscrepancy x ε =
      sSup {r : ℝ | ∃ k ∈ Set.Icc 1 m, ∃ b : Fin d → ℝ,
        r = signDiscrepancyAt x ε k (Set.Iic b)} := by rfl

private lemma bddAbove_signDiscrepancy_set {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    BddAbove {r : ℝ | ∃ k ∈ Set.Icc 1 m, ∃ b : Fin d → ℝ,
      r = signDiscrepancyAt x ε k (Set.Iic b)} :=
  ⟨∑ i : Fin m, |ε i|, by rintro _ ⟨k, _, b, rfl⟩; exact signDiscrepancyAt_le_sum_abs x ε k _⟩

/-- `signDiscrepancyAt` at `k ∈ Set.Icc 1 m` and `Set.Iic b` is at most `maxSignDiscrepancy`. -/
theorem signDiscrepancyAt_le_maxSignDiscrepancy {d m : ℕ} (x : Fin m → Fin d → ℝ)
    (ε : Fin m → ℝ) {k : ℕ} (hk : k ∈ Set.Icc 1 m) (b : Fin d → ℝ) :
    signDiscrepancyAt x ε k (Set.Iic b) ≤ maxSignDiscrepancy x ε :=
  le_csSup (bddAbove_signDiscrepancy_set x ε) ⟨k, hk, b, rfl⟩

/-- `maxSignDiscrepancy` is nonnegative. -/
theorem maxSignDiscrepancy_nonneg {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    0 ≤ maxSignDiscrepancy x ε := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [maxSignDiscrepancy_def]
  · exact (abs_nonneg _).trans (signDiscrepancyAt_le_maxSignDiscrepancy x ε ⟨le_rfl, hm⟩ 0)

theorem maxSignDiscrepancy_le_iff {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ)
    {M : ℝ} (hM : 0 ≤ M) :
    maxSignDiscrepancy x ε ≤ M ↔
      ∀ k ∈ Set.Icc 1 m, ∀ b : Fin d → ℝ, signDiscrepancyAt x ε k (Set.Iic b) ≤ M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [maxSignDiscrepancy_def, hM]
  · have hne : {r : ℝ | ∃ k ∈ Set.Icc 1 m, ∃ b : Fin d → ℝ,
        r = signDiscrepancyAt x ε k (Set.Iic b)}.Nonempty := ⟨_, 1, ⟨le_rfl, hm⟩, 0, rfl⟩
    rw [maxSignDiscrepancy_def, csSup_le_iff (bddAbove_signDiscrepancy_set x ε) hne]
    exact ⟨fun h k hk b ↦ h _ ⟨k, hk, b, rfl⟩, by rintro h _ ⟨k, hk, b, rfl⟩; exact h k hk b⟩

/-- `maxSignDiscrepancy x ε` is bounded by `∑ i, |ε i|`. -/
theorem maxSignDiscrepancy_le_sum_abs {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    maxSignDiscrepancy x ε ≤ ∑ i : Fin m, |ε i| :=
  (maxSignDiscrepancy_le_iff x ε (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr
    fun k _ b ↦ signDiscrepancyAt_le_sum_abs x ε k (Set.Iic b)

/-- When `|ε i| ≤ 1` for every `i`, `maxSignDiscrepancy x ε ≤ m`. -/
theorem maxSignDiscrepancy_le_nat_of_abs_le_one {d m : ℕ} (x : Fin m → Fin d → ℝ)
    {ε : Fin m → ℝ} (hε : ∀ i, |ε i| ≤ 1) : maxSignDiscrepancy x ε ≤ m :=
  (maxSignDiscrepancy_le_sum_abs x ε).trans ((Finset.sum_le_sum fun i _ ↦ hε i).trans_eq (by simp))

/-- Prefix sign discrepancy of a thinned stream `(keep, x, ε)`. -/
noncomputable def thinnedSignDiscrepancyAt {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) (k : ℕ) (B : Set (Fin d → ℝ)) : ℝ :=
  signDiscrepancyAt x (fun i ↦ if keep i then ε i else 0) k B

/-- Maximum prefix sign discrepancy of a thinned stream `(keep, x, ε)`. -/
noncomputable def thinnedMaxSignDiscrepancy {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) : ℝ :=
  maxSignDiscrepancy x (fun i ↦ if keep i then ε i else 0)

theorem thinnedSignDiscrepancyAt_def {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) (k : ℕ) (B : Set (Fin d → ℝ)) :
    thinnedSignDiscrepancyAt keep x ε k B =
      signDiscrepancyAt x (fun i ↦ if keep i then ε i else 0) k B := by rfl

theorem thinnedMaxSignDiscrepancy_def {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    thinnedMaxSignDiscrepancy keep x ε =
      maxSignDiscrepancy x (fun i ↦ if keep i then ε i else 0) := by rfl

@[simp, grind =]
theorem thinnedSignDiscrepancyAt_true {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ)
    (k : ℕ) (B : Set (Fin d → ℝ)) :
    thinnedSignDiscrepancyAt (fun _ ↦ true) x ε k B = signDiscrepancyAt x ε k B := by
  simp [thinnedSignDiscrepancyAt_def]

@[simp, grind =]
theorem thinnedMaxSignDiscrepancy_true {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    thinnedMaxSignDiscrepancy (fun _ ↦ true) x ε = maxSignDiscrepancy x ε := by
  simp [thinnedMaxSignDiscrepancy_def]

/-- `thinnedMaxSignDiscrepancy` is nonnegative. -/
theorem thinnedMaxSignDiscrepancy_nonneg {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) : 0 ≤ thinnedMaxSignDiscrepancy keep x ε :=
  maxSignDiscrepancy_nonneg _ _

/-- When `|ε i| ≤ 1` for every `i`, `thinnedMaxSignDiscrepancy keep x ε ≤ m`. -/
theorem thinnedMaxSignDiscrepancy_le_nat_of_abs_le_one {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) {ε : Fin m → ℝ} (hε : ∀ i, |ε i| ≤ 1) :
    thinnedMaxSignDiscrepancy keep x ε ≤ m :=
  maxSignDiscrepancy_le_nat_of_abs_le_one x fun i ↦ by cases keep i <;> simp [hε i]

/-! ### Rational-grid reduction, joint Borel measurability, and integrability -/

private lemma exists_rat_grid_mem_Iic_iff_finite {d : ℕ} {α : Type*} [Finite α]
    (z : α → Fin d → ℝ) (b : Fin d → ℝ) :
    ∃ q : Fin d → ℚ, ∀ i : α, z i ∈ Set.Iic b ↔ z i ∈ Set.Iic (fun r ↦ (q r : ℝ)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hcoord : ∀ r : Fin d, ∃ qr : ℚ, ∀ i : α, z i r ≤ b r ↔ z i r ≤ (qr : ℝ) := fun r ↦ by
    let S : Finset ℝ := (Finset.univ.image fun i : α ↦ z i r).filter fun t ↦ b r < t
    by_cases hS : S.Nonempty
    · obtain ⟨qr, hbqr, hqr_min⟩ :=
        exists_rat_btwn ((Finset.mem_filter.mp (Finset.min'_mem S hS)).2)
      refine ⟨qr, fun i ↦ ⟨fun hle ↦ hle.trans hbqr.le, fun hle ↦ le_of_not_gt fun hgt ↦ ?_⟩⟩
      exact (Finset.min'_le S _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hgt⟩)).not_gt (hle.trans_lt hqr_min)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      obtain ⟨qr, hbqr, _⟩ := exists_rat_btwn (lt_add_one (b r))
      refine ⟨qr, fun i ↦ ⟨fun hle ↦ hle.trans hbqr.le, fun _ ↦ le_of_not_gt fun hgt ↦ ?_⟩⟩
      have hiS : z i r ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hgt⟩
      exact Finset.notMem_empty _ (hS ▸ hiS)
  choose q hq using hcoord
  exact ⟨q, fun i ↦ by simp only [Set.mem_Iic, Pi.le_def]; exact forall_congr' fun r ↦ hq r i⟩

/-- **Finite-sample rational-grid density for half-infinite boxes.** -/
theorem exists_rat_grid_mem_Iic_iff {d m : ℕ} (z : Fin m → Fin d → ℝ) (b : Fin d → ℝ) :
    ∃ q : Fin d → ℚ, ∀ i : Fin m, z i ∈ Set.Iic b ↔ z i ∈ Set.Iic (fun r ↦ (q r : ℝ)) :=
  exists_rat_grid_mem_Iic_iff_finite z b

/-- `twoSampleDiscrepancy` equals the countable supremum over rational box corners `Fin d → ℚ`. -/
theorem twoSampleDiscrepancy_eq_sSup_rat {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) :
    twoSampleDiscrepancy X Y =
      sSup (Set.range fun q : Fin d → ℚ ↦
        sampleSetDiscrepancy X Y (Set.Iic fun r ↦ (q r : ℝ))) := by
  rw [twoSampleDiscrepancy_def]; congr 1; ext v; simp only [Set.mem_range]
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨fun r ↦ (q r : ℝ), hq⟩⟩
  obtain ⟨q, hq⟩ := exists_rat_grid_mem_Iic_iff_finite (Sum.elim X Y) b
  refine ⟨q, ?_⟩
  rw [← hb, sampleSetDiscrepancy_def, sampleSetDiscrepancy_def]; congr 1; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ (indicator_one_congr (hq (Sum.inl i))).symm
  · exact Finset.sum_congr rfl fun j _ ↦ (indicator_one_congr (hq (Sum.inr j))).symm

/-- `maxSignDiscrepancy` equals the countable supremum over `k ∈ Set.Icc 1 m` and `Fin d → ℚ`. -/
theorem maxSignDiscrepancy_eq_sSup_rat {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    maxSignDiscrepancy x ε =
      sSup {v : ℝ | ∃ k ∈ Set.Icc 1 m, ∃ q : Fin d → ℚ,
        v = signDiscrepancyAt x ε k (Set.Iic fun r ↦ (q r : ℝ))} := by
  rw [maxSignDiscrepancy_def]; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk, b, hv⟩ ↦ ?_, fun ⟨k, hk, q, hv⟩ ↦ ⟨k, hk, fun r ↦ (q r : ℝ), hv⟩⟩
  obtain ⟨q, hq⟩ := exists_rat_grid_mem_Iic_iff x b
  refine ⟨k, hk, q, ?_⟩
  rw [hv, signDiscrepancyAt_def, signDiscrepancyAt_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (ε i * ·) (indicator_one_congr (hq i))

private lemma measurable_sum_indicator_Iic {d : ℕ} {γ E₀ : Type*} [MeasurableSpace E₀]
    (s : Finset γ) (w : γ → E₀ → ℝ) (Z : γ → E₀ → Fin d → ℝ) (b : Fin d → ℝ)
    (hw : ∀ i ∈ s, Measurable (w i)) (hZ : ∀ i ∈ s, Measurable (Z i)) :
    Measurable fun p : E₀ ↦ ∑ i ∈ s, w i p * (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (Z i p) :=
  Finset.measurable_sum s fun i hi ↦
    (hw i hi).mul ((measurable_const.indicator (measurableSet_Iic_pi b)).comp (hZ i hi))

private lemma measurable_comp₂ {α₁ α₂ γ E₀ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace γ] [MeasurableSpace E₀] {G : α₁ → α₂ → γ}
    (hG : Measurable fun p : α₁ × α₂ ↦ G p.1 p.2) {f₁ : E₀ → α₁} {f₂ : E₀ → α₂}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable fun x ↦ G (f₁ x) (f₂ x) :=
  hG.comp (hf₁.prodMk hf₂)

private lemma aemeasurable_comp₂ {α₁ α₂ γ Ω : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace γ] [MeasurableSpace Ω] {P : Measure Ω} {G : α₁ → α₂ → γ}
    (hG : Measurable fun p : α₁ × α₂ ↦ G p.1 p.2) {f₁ : Ω → α₁} {f₂ : Ω → α₂}
    (hf₁ : AEMeasurable f₁ P) (hf₂ : AEMeasurable f₂ P) :
    AEMeasurable (fun ω ↦ G (f₁ ω) (f₂ ω)) P :=
  hG.comp_aemeasurable (hf₁.prodMk hf₂)

private lemma aemeasurable_comp₃ {α₁ α₂ α₃ γ Ω : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace α₃] [MeasurableSpace γ] [MeasurableSpace Ω] {P : Measure Ω}
    {G : α₁ → α₂ → α₃ → γ} (hG : Measurable fun p : α₁ × α₂ × α₃ ↦ G p.1 p.2.1 p.2.2)
    {f₁ : Ω → α₁} {f₂ : Ω → α₂} {f₃ : Ω → α₃}
    (hf₁ : AEMeasurable f₁ P) (hf₂ : AEMeasurable f₂ P) (hf₃ : AEMeasurable f₃ P) :
    AEMeasurable (fun ω ↦ G (f₁ ω) (f₂ ω) (f₃ ω)) P :=
  hG.comp_aemeasurable (hf₁.prodMk (hf₂.prodMk hf₃))

private lemma aemeasurable_comp₄ {α₁ α₂ α₃ α₄ γ Ω : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSpace α₃] [MeasurableSpace α₄] [MeasurableSpace γ]
    [MeasurableSpace Ω] {P : Measure Ω} {G : α₁ → α₂ → α₃ → α₄ → γ}
    (hG : Measurable fun p : α₁ × α₂ × α₃ × α₄ ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
    {f₁ : Ω → α₁} {f₂ : Ω → α₂} {f₃ : Ω → α₃} {f₄ : Ω → α₄}
    (hf₁ : AEMeasurable f₁ P) (hf₂ : AEMeasurable f₂ P)
    (hf₃ : AEMeasurable f₃ P) (hf₄ : AEMeasurable f₄ P) :
    AEMeasurable (fun ω ↦ G (f₁ ω) (f₂ ω) (f₃ ω) (f₄ ω)) P :=
  hG.comp_aemeasurable (hf₁.prodMk (hf₂.prodMk (hf₃.prodMk hf₄)))

/-- `twoSampleDiscrepancy` is jointly Borel measurable in `(X, Y)`. -/
@[fun_prop]
theorem measurable_twoSampleDiscrepancy {d : ℕ} {α β : Type*} [Fintype α] [Fintype β] :
    Measurable fun p : (α → Fin d → ℝ) × (β → Fin d → ℝ) ↦ twoSampleDiscrepancy p.1 p.2 := by
  have hfun : (fun p : (α → Fin d → ℝ) × (β → Fin d → ℝ) ↦ twoSampleDiscrepancy p.1 p.2) =
      fun p ↦ ⨆ q : Fin d → ℚ, sampleSetDiscrepancy p.1 p.2 (Set.Iic fun r ↦ (q r : ℝ)) := by
    ext p; rw [twoSampleDiscrepancy_eq_sSup_rat, sSup_range]
  rw [hfun]
  refine Measurable.iSup fun q ↦ ?_
  have hind : Measurable ((Set.Iic fun r : Fin d ↦ (q r : ℝ)).indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator (measurableSet_Iic_pi _)
  have hX : Measurable fun p : (α → Fin d → ℝ) × (β → Fin d → ℝ) ↦
      ∑ i : α, (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      hind.comp ((measurable_pi_apply i).comp measurable_fst)
  have hY : Measurable fun p : (α → Fin d → ℝ) × (β → Fin d → ℝ) ↦
      ∑ j : β, (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.2 j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      hind.comp ((measurable_pi_apply j).comp measurable_snd)
  exact continuous_abs.measurable.comp (hX.sub hY)

/-- `thinnedTwoSampleDiscrepancy` is jointly Borel measurable in `(keepX, keepY, X, Y)`. -/
@[fun_prop]
theorem measurable_thinnedTwoSampleDiscrepancy {d n : ℕ} :
    Measurable
      fun p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
        thinnedTwoSampleDiscrepancy p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hrat : ∀ (kX kY : Fin n → Bool) (X Y : Fin n → Fin d → ℝ),
      thinnedTwoSampleDiscrepancy kX kY X Y = sSup (Set.range fun q : Fin d → ℚ ↦
        |(∑ i : Fin n, (if kX i then (1 : ℝ) else 0) *
            (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (X i)) -
          (∑ j : Fin n, (if kY j then (1 : ℝ) else 0) *
            (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Y j))|) := by
    intro kX kY X Y
    rw [thinnedTwoSampleDiscrepancy_eq_twoSampleDiscrepancy, twoSampleDiscrepancy_eq_sSup_rat]
    congr 1; ext v; simp only [Set.mem_range]; refine exists_congr fun q ↦ ?_
    have hsub : ∀ (keep : Fin n → Bool) (Z : Fin n → Fin d → ℝ),
        (∑ i : {i : Fin n // keep i = true},
            (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Z i.1)) =
          ∑ i : Fin n, (if keep i then (1 : ℝ) else 0) *
            (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Z i) := fun keep Z ↦ by
      symm
      calc
        ∑ i : Fin n, (if keep i then (1 : ℝ) else 0) *
            (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Z i)
          = ∑ i : Fin n, if keep i then
              (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Z i) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by simp
        _ = ∑ i : {i : Fin n // keep i = true},
              (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Z i.1) := by
            rw [← Finset.sum_filter,
              Finset.sum_subtype (Finset.univ.filter fun i : Fin n ↦ keep i = true)
                (fun _ ↦ Finset.mem_filter_univ _)]
    rw [sampleSetDiscrepancy_def, hsub kX X, hsub kY Y]
  have hfun :
      (fun p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
        thinnedTwoSampleDiscrepancy p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p ↦ ⨆ q : Fin d → ℚ,
        |(∑ i : Fin n, (if p.1 i then (1 : ℝ) else 0) *
            (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.2.2.1 i)) -
          (∑ j : Fin n, (if p.2.1 j then (1 : ℝ) else 0) *
            (Set.Iic fun r ↦ (q r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.2.2.2 j))| := by
    ext p; rw [hrat, sSup_range]
  rw [hfun]
  refine Measurable.iSup fun q ↦ ?_
  have hX := measurable_sum_indicator_Iic Finset.univ
    (fun i (p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)) ↦
      if p.1 i then 1 else 0) (fun i p ↦ p.2.2.1 i) (fun r ↦ (q r : ℝ))
    (fun i _ ↦ Measurable.ite
      ((measurableSet_singleton true).preimage ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const)
    (fun i _ ↦ (measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hY := measurable_sum_indicator_Iic Finset.univ
    (fun j (p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)) ↦
      if p.2.1 j then 1 else 0) (fun j p ↦ p.2.2.2 j) (fun r ↦ (q r : ℝ))
    (fun j _ ↦ Measurable.ite ((measurableSet_singleton true).preimage
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
      measurable_const measurable_const)
    (fun j _ ↦ (measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact continuous_abs.measurable.comp (hX.sub hY)

/-- `maxSignDiscrepancy` is jointly Borel measurable in `(x, ε)`. -/
@[fun_prop]
theorem measurable_maxSignDiscrepancy {d m : ℕ} :
    Measurable fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) ↦ maxSignDiscrepancy p.1 p.2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : (fun p : (Fin 0 → Fin d → ℝ) × (Fin 0 → ℝ) ↦ maxSignDiscrepancy p.1 p.2) =
        fun _ ↦ 0 := by
      ext p; exact le_antisymm ((maxSignDiscrepancy_le_sum_abs p.1 p.2).trans_eq (by simp))
        (maxSignDiscrepancy_nonneg p.1 p.2)
    exact hzero ▸ measurable_const
  · have hfun : (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) ↦ maxSignDiscrepancy p.1 p.2) =
        fun p ↦ ⨆ idx : Set.Icc 1 m × (Fin d → ℚ),
          signDiscrepancyAt p.1 p.2 idx.1.1 (Set.Iic fun r ↦ (idx.2 r : ℝ)) := by
      ext p; rw [maxSignDiscrepancy_eq_sSup_rat, ← sSup_range]; congr 1; ext v
      simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, Subtype.exists]
      exact ⟨fun ⟨k, hk, q, hv⟩ ↦ ⟨k, hk, q, hv.symm⟩, fun ⟨k, hk, q, hv⟩ ↦ ⟨k, hk, q, hv.symm⟩⟩
    rw [hfun]
    exact Measurable.iSup fun idx ↦ continuous_abs.measurable.comp
      (measurable_sum_indicator_Iic _
        (fun i (p : (Fin m → Fin d → ℝ) × (Fin m → ℝ)) ↦ p.2 i)
        (fun i (p : (Fin m → Fin d → ℝ) × (Fin m → ℝ)) ↦ p.1 i)
        (fun r ↦ (idx.2 r : ℝ)) (fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)
        (fun i _ ↦ (measurable_pi_apply i).comp measurable_fst))

/-- `thinnedMaxSignDiscrepancy` is jointly Borel measurable in `(keep, x, ε)`. -/
@[fun_prop]
theorem measurable_thinnedMaxSignDiscrepancy {d m : ℕ} :
    Measurable
      fun p : (Fin m → Bool) × (Fin m → Fin d → ℝ) × (Fin m → ℝ) ↦
        thinnedMaxSignDiscrepancy p.1 p.2.1 p.2.2 := by
  refine measurable_comp₂ measurable_maxSignDiscrepancy (measurable_fst.comp measurable_snd)
    (Measurable.of_eval fun i ↦ Measurable.ite
      ((measurableSet_singleton true).preimage ((measurable_pi_apply i).comp measurable_fst))
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)) measurable_const)

/-- `twoSampleDiscrepancy` of `AEMeasurable` finite samples on a finite measure space is
`Integrable`. -/
theorem integrable_twoSampleDiscrepancy {d : ℕ} {α β Ω : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : α → Ω → Fin d → ℝ} {Y : β → Ω → Fin d → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    Integrable (fun ω ↦ twoSampleDiscrepancy (fun i ↦ X i ω) (fun j ↦ Y j ω)) P :=
  Integrable.of_mem_Icc (0 : ℝ) ((Fintype.card α : ℝ) + Fintype.card β)
    (aemeasurable_comp₂ measurable_twoSampleDiscrepancy (AEMeasurable.of_eval hX)
      (AEMeasurable.of_eval hY))
    (ae_of_all P fun _ ↦
      ⟨twoSampleDiscrepancy_nonneg _ _, twoSampleDiscrepancy_le_card_add_card _ _⟩)

/-- `thinnedTwoSampleDiscrepancy` of `AEMeasurable` keep rules and samples on a finite measure space
is `Integrable`. -/
theorem integrable_thinnedTwoSampleDiscrepancy {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {keepX keepY : Ω → Fin n → Bool}
    {X Y : Fin n → Ω → Fin d → ℝ} (hkX : AEMeasurable keepX P) (hkY : AEMeasurable keepY P)
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    Integrable
      (fun ω ↦ thinnedTwoSampleDiscrepancy (keepX ω) (keepY ω) (fun i ↦ X i ω) (fun j ↦ Y j ω))
      P :=
  Integrable.of_mem_Icc (0 : ℝ) (2 * (n : ℝ))
    (aemeasurable_comp₄ measurable_thinnedTwoSampleDiscrepancy hkX hkY
      (AEMeasurable.of_eval hX) (AEMeasurable.of_eval hY))
    (ae_of_all P fun _ ↦
      ⟨thinnedTwoSampleDiscrepancy_nonneg _ _ _ _,
        thinnedTwoSampleDiscrepancy_le_two_mul_nat _ _ _ _⟩)

/-- `thinnedMaxSignDiscrepancy` is `Integrable` on any finite measure space whenever `keep`, `x`,
and `ε` are `AEMeasurable` and `|ε i| ≤ 1` almost everywhere. -/
theorem integrable_thinnedMaxSignDiscrepancy_of_ae_abs_le_one {d m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {keep : Ω → Fin m → Bool}
    {x : Fin m → Ω → Fin d → ℝ} {ε : Fin m → Ω → ℝ} (hk : AEMeasurable keep P)
    (hx : ∀ i, AEMeasurable (x i) P) (hε : ∀ i, AEMeasurable (ε i) P)
    (hε_le : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ 1) :
    Integrable
      (fun ω ↦ thinnedMaxSignDiscrepancy (keep ω) (fun i ↦ x i ω) (fun i ↦ ε i ω)) P :=
  Integrable.of_mem_Icc (0 : ℝ) (m : ℝ)
    (aemeasurable_comp₃ measurable_thinnedMaxSignDiscrepancy hk
      (AEMeasurable.of_eval hx) (AEMeasurable.of_eval hε))
    (by
      filter_upwards [eventually_all.mpr hε_le] with ω hω
      exact ⟨thinnedMaxSignDiscrepancy_nonneg _ _ _,
        thinnedMaxSignDiscrepancy_le_nat_of_abs_le_one _ _ hω⟩)

/-- `maxSignDiscrepancy` is `Integrable` on any finite measure space whenever `x` and `ε` are
`AEMeasurable` and `|ε i| ≤ 1` almost everywhere. -/
theorem integrable_maxSignDiscrepancy_of_ae_abs_le_one {d m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {x : Fin m → Ω → Fin d → ℝ} {ε : Fin m → Ω → ℝ}
    (hx : ∀ i, AEMeasurable (x i) P) (hε : ∀ i, AEMeasurable (ε i) P)
    (hε_le : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ 1) :
    Integrable (fun ω ↦ maxSignDiscrepancy (fun i ↦ x i ω) (fun i ↦ ε i ω)) P := by
  simpa using integrable_thinnedMaxSignDiscrepancy_of_ae_abs_le_one
    (keep := fun _ _ ↦ true) aemeasurable_const hx hε hε_le

/-! ### Star discrepancy and triangle-inequality comparison with two-sample discrepancy -/

/-- Unnormalized star discrepancy `D^*(x_1, …, x_n) = sup_{b ∈ ℝ^d} |#{i : x_i ≤ b} - n μ((-∞, b])|`
of `x : Fin n → Fin d → ℝ` with respect to `μ`. -/
noncomputable def starDiscrepancy {d n : ℕ} (x : Fin n → Fin d → ℝ)
    (μ : Measure (Fin d → ℝ)) : ℝ :=
  sSup (Set.range fun b : Fin d → ℝ ↦
    |(∑ i : Fin n, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (x i)) - (n : ℝ) * μ.real (Set.Iic b)|)

theorem starDiscrepancy_def {d n : ℕ} (x : Fin n → Fin d → ℝ) (μ : Measure (Fin d → ℝ)) :
    starDiscrepancy x μ =
      sSup (Set.range fun b : Fin d → ℝ ↦
        |(∑ i : Fin n, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (x i)) -
          (n : ℝ) * μ.real (Set.Iic b)|) := by rfl

private lemma bddAbove_range_starDiscrepancy {d n : ℕ} (x : Fin n → Fin d → ℝ)
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] :
    BddAbove (Set.range fun b : Fin d → ℝ ↦
      |(∑ i : Fin n, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (x i)) -
        (n : ℝ) * μ.real (Set.Iic b)|) := by
  refine ⟨(n : ℝ) + (n : ℝ) * μ.real Set.univ, ?_⟩
  rintro _ ⟨b, rfl⟩
  have hsum_le : ∑ i : Fin n, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (x i) ≤ n := by
    simpa using sum_indicator_one_le_card x (Set.Iic b)
  have hμ_le : (n : ℝ) * μ.real (Set.Iic b) ≤ (n : ℝ) * μ.real Set.univ :=
    mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (Nat.cast_nonneg n)
  exact (abs_sub _ _).trans (add_le_add
    ((abs_of_nonneg (sum_indicator_one_nonneg x (Set.Iic b))).trans_le hsum_le)
    ((abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)).trans_le hμ_le))

/-- `starDiscrepancy` is nonnegative for any finite Borel measure `μ`. -/
theorem starDiscrepancy_nonneg {d n : ℕ} (x : Fin n → Fin d → ℝ) (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] : 0 ≤ starDiscrepancy x μ :=
  (abs_nonneg _).trans (le_csSup (bddAbove_range_starDiscrepancy x μ) ⟨0, rfl⟩)

/-- For a probability measure `μ`, `starDiscrepancy x μ ≤ n`. -/
theorem starDiscrepancy_le_nat {d n : ℕ} (x : Fin n → Fin d → ℝ) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] : starDiscrepancy x μ ≤ n := by
  rw [starDiscrepancy_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨b, rfl⟩
  have hsum_nn := sum_indicator_one_nonneg x (Set.Iic b)
  have hsum_le : ∑ i : Fin n, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (x i) ≤ n := by
    simpa using sum_indicator_one_le_card x (Set.Iic b)
  have hμ_nn := mul_nonneg (Nat.cast_nonneg n) (measureReal_nonneg (μ := μ) (s := Set.Iic b))
  have hμ_le : (n : ℝ) * μ.real (Set.Iic b) ≤ n :=
    mul_le_of_le_one_right (Nat.cast_nonneg n)
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Triangle inequality `D_{n,n}(X, Y) ≤ D^*(X) + D^*(Y)` for finite Borel measures.** -/
theorem twoSampleDiscrepancy_le_add_starDiscrepancy {d n : ℕ} (X Y : Fin n → Fin d → ℝ)
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] :
    twoSampleDiscrepancy X Y ≤ starDiscrepancy X μ + starDiscrepancy Y μ := by
  rw [twoSampleDiscrepancy_le_iff X Y]; intro b
  have hX := le_csSup (bddAbove_range_starDiscrepancy X μ) ⟨b, rfl⟩
  have hY := le_csSup (bddAbove_range_starDiscrepancy Y μ) ⟨b, rfl⟩
  rw [sampleSetDiscrepancy_def, show
    (∑ i : Fin n, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (X i)) -
      (∑ j : Fin n, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (Y j)) =
    ((∑ i : Fin n, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (X i)) -
      (n : ℝ) * μ.real (Set.Iic b)) -
    ((∑ j : Fin n, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (Y j)) -
      (n : ℝ) * μ.real (Set.Iic b)) by ring]
  exact (abs_sub _ _).trans (add_le_add hX hY)

/-! ### Canonical retained-online stream thinning rules -/

/-- Prefix `(s_0, …, s_i)` of length `(i : ℕ) + 1` extracted from a stream `s : Fin m → α`. -/
def streamPrefix {α : Type*} {m : ℕ} (s : Fin m → α) (i : Fin m) : Fin ((i : ℕ) + 1) → α :=
  fun j ↦ s ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩

theorem streamPrefix_def {α : Type*} {m : ℕ} (s : Fin m → α) (i : Fin m) :
    streamPrefix s i =
      fun j ↦ s ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩ := by rfl

@[simp, grind =]
theorem streamPrefix_apply {α : Type*} {m : ℕ} (s : Fin m → α) (i : Fin m)
    (j : Fin ((i : ℕ) + 1)) :
    streamPrefix s i j = s ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩ := by rfl

/-- Extracting `streamPrefix` at step `i` is measurable. -/
@[fun_prop]
theorem measurable_streamPrefix {α : Type*} [MeasurableSpace α] {m : ℕ} (i : Fin m) :
    Measurable fun s : Fin m → α ↦ streamPrefix s i :=
  Measurable.of_eval fun j ↦
    measurable_pi_apply (⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩ : Fin m)

/-- Evaluates an online stream keep rule `keep` at step `i` on seed `ξ` and stream `s`. -/
def evalOnlineKeep {α Ξ : Type*} {m : ℕ}
    (keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → α) → Bool)
    (ξ : Ξ) (s : Fin m → α) (i : Fin m) : Bool :=
  keep i ξ (streamPrefix s i)

theorem evalOnlineKeep_def {α Ξ : Type*} {m : ℕ}
    (keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → α) → Bool)
    (ξ : Ξ) (s : Fin m → α) (i : Fin m) :
    evalOnlineKeep keep ξ s i = keep i ξ (streamPrefix s i) := by rfl

@[simp, grind =]
theorem evalOnlineKeep_apply {α Ξ : Type*} {m : ℕ}
    (keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → α) → Bool)
    (ξ : Ξ) (s : Fin m → α) (i : Fin m) :
    evalOnlineKeep keep ξ s i = keep i ξ (streamPrefix s i) := by rfl

/-- Predicate characterizing a randomized retained-online stream thinning rule: each step map
`keep i` is jointly measurable, and at step `i` the decision depends only on `ξ`, `s i`, the past
decisions at `j < i`, and the values `s j` at previously retained steps. -/
def IsRetainedOnlineStreamRule {α Ξ : Type*} [MeasurableSpace α] [MeasurableSpace Ξ] {m : ℕ}
    (keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → α) → Bool) : Prop :=
  (∀ i : Fin m, Measurable (Function.uncurry (keep i))) ∧
    ∀ (ξ : Ξ) (s₁ s₂ : Fin m → α) (i : Fin m),
      s₁ i = s₂ i →
      (∀ j : Fin m, (j : ℕ) < (i : ℕ) →
        evalOnlineKeep keep ξ s₁ j = evalOnlineKeep keep ξ s₂ j ∧
          (evalOnlineKeep keep ξ s₁ j = true → s₁ j = s₂ j)) →
      evalOnlineKeep keep ξ s₁ i = evalOnlineKeep keep ξ s₂ i

theorem isRetainedOnlineStreamRule_def {α Ξ : Type*} [MeasurableSpace α] [MeasurableSpace Ξ]
    {m : ℕ} (keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → α) → Bool) :
    IsRetainedOnlineStreamRule keep ↔
      (∀ i : Fin m, Measurable (Function.uncurry (keep i))) ∧
        ∀ (ξ : Ξ) (s₁ s₂ : Fin m → α) (i : Fin m),
          s₁ i = s₂ i →
          (∀ j : Fin m, (j : ℕ) < (i : ℕ) →
            evalOnlineKeep keep ξ s₁ j = evalOnlineKeep keep ξ s₂ j ∧
              (evalOnlineKeep keep ξ s₁ j = true → s₁ j = s₂ j)) →
          evalOnlineKeep keep ξ s₁ i = evalOnlineKeep keep ξ s₂ i := by rfl

@[simp, grind =]
theorem isRetainedOnlineStreamRule_iff {α Ξ : Type*} [MeasurableSpace α] [MeasurableSpace Ξ]
    {m : ℕ} {keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → α) → Bool} :
    IsRetainedOnlineStreamRule keep ↔
      (∀ i : Fin m, Measurable (Function.uncurry (keep i))) ∧
        ∀ (ξ : Ξ) (s₁ s₂ : Fin m → α) (i : Fin m),
          s₁ i = s₂ i →
          (∀ j : Fin m, (j : ℕ) < (i : ℕ) →
            evalOnlineKeep keep ξ s₁ j = evalOnlineKeep keep ξ s₂ j ∧
              (evalOnlineKeep keep ξ s₁ j = true → s₁ j = s₂ j)) →
          evalOnlineKeep keep ξ s₁ i = evalOnlineKeep keep ξ s₂ i := by rfl

/-- Evaluating an `IsRetainedOnlineStreamRule` across all steps is jointly measurable in
`(ξ, s)`. -/
theorem measurable_evalOnlineKeep {α Ξ : Type*} [MeasurableSpace α] [MeasurableSpace Ξ] {m : ℕ}
    {keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → α) → Bool}
    (hkeep : IsRetainedOnlineStreamRule keep) :
    Measurable fun p : Ξ × (Fin m → α) ↦ fun i : Fin m ↦ evalOnlineKeep keep p.1 p.2 i :=
  Measurable.of_eval fun i ↦
    (hkeep.1 i).comp (measurable_fst.prodMk ((measurable_streamPrefix i).comp measurable_snd))

/-! ### Section 2: Coordinatewise Rüschendorf transform, Gaussian mixture, and reduction -/

/-- Coordinatewise Rüschendorf randomized probability integral transform on `Fin d → ℝ`. -/
noncomputable def coordIntegralTransform {d : ℕ} (F : Fin d → ℝ → ℝ) (z : Fin d → ℝ)
    (u : ℝ) : Fin d → ℝ :=
  fun r ↦ ProbabilityTheory.cdfIntegralTransform (F r) (z r) u

theorem coordIntegralTransform_def {d : ℕ} (F : Fin d → ℝ → ℝ) :
    coordIntegralTransform F =
      fun z u r ↦ ProbabilityTheory.cdfIntegralTransform (F r) (z r) u := by rfl

@[simp, grind =]
theorem coordIntegralTransform_apply {d : ℕ} (F : Fin d → ℝ → ℝ) (z : Fin d → ℝ)
    (u : ℝ) (r : Fin d) :
    coordIntegralTransform F z u r = ProbabilityTheory.cdfIntegralTransform (F r) (z r) u := by rfl

/-- When every `F r` is monotone, `coordIntegralTransform F` is jointly Borel measurable. -/
@[fun_prop]
theorem measurable_coordIntegralTransform_of_monotone {d : ℕ} {F : Fin d → ℝ → ℝ}
    (hF : ∀ r, Monotone (F r)) :
    Measurable fun p : (Fin d → ℝ) × ℝ ↦ coordIntegralTransform F p.1 p.2 :=
  Measurable.of_eval fun r ↦
    measurable_comp₂ (measurable_cdfIntegralTransform_of_monotone (hF r))
      ((measurable_pi_apply r).comp measurable_fst) measurable_snd

/-- `coordIntegralTransform` with respect to marginal CDFs of `μ` is jointly Borel measurable. -/
@[fun_prop]
theorem measurable_coordIntegralTransform_cdf {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    Measurable fun p : (Fin d → ℝ) × ℝ ↦
      coordIntegralTransform (fun r ↦ cdf (μ.map fun y ↦ y r)) p.1 p.2 :=
  measurable_coordIntegralTransform_of_monotone fun r ↦ monotone_cdf (μ.map fun y ↦ y r)

/-- Convex mixture `θ • μ + (1 - θ) • N(0, 1)^⊗d` with the standard Gaussian product law. -/
noncomputable def gaussianMixturePerturb {d : ℕ} (μ : Measure (Fin d → ℝ)) (θ : ℝ) :
    Measure (Fin d → ℝ) :=
  ENNReal.ofReal θ • μ +
    ENNReal.ofReal (1 - θ) • Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)

theorem gaussianMixturePerturb_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (θ : ℝ) :
    gaussianMixturePerturb μ θ =
      ENNReal.ofReal θ • μ +
        ENNReal.ofReal (1 - θ) • Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by rfl

/-- For `θ ∈ [0, 1]` and a probability measure `μ`, `gaussianMixturePerturb μ θ` is a probability
measure. -/
theorem isProbabilityMeasure_gaussianMixturePerturb {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    IsProbabilityMeasure (gaussianMixturePerturb μ θ) := by
  refine ⟨?_⟩
  rw [gaussianMixturePerturb_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hθ₀ (sub_nonneg.mpr hθ₁)]
  ring_nf; exact ENNReal.ofReal_one

/-- For `θ ∈ [0, 1)`, every coordinate marginal CDF of `gaussianMixturePerturb μ θ` is strictly
increasing on `ℝ`. -/
theorem strictMono_cdf_marginal_gaussianMixturePerturb {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (r : Fin d) :
    StrictMono (cdf ((gaussianMixturePerturb μ θ).map fun z ↦ z r)) := by
  let _ : IsProbabilityMeasure (gaussianMixturePerturb μ θ) :=
    isProbabilityMeasure_gaussianMixturePerturb μ hθ₀ hθ₁.le
  let πr : (Fin d → ℝ) → ℝ := fun z ↦ z r
  have hπr : Measurable πr := measurable_pi_apply r
  let νr : Measure ℝ := (gaussianMixturePerturb μ θ).map πr
  let _ : IsProbabilityMeasure νr :=
    (Measure.isProbabilityMeasure_map_iff hπr.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (μ.map πr) :=
    (Measure.isProbabilityMeasure_map_iff hπr.aemeasurable).mpr inferInstance
  have hνr_eq : νr = ENNReal.ofReal θ • (μ.map πr) +
      ENNReal.ofReal (1 - θ) • gaussianReal 0 1 := by
    rw [show νr = (gaussianMixturePerturb μ θ).map πr from rfl, gaussianMixturePerturb_def,
      Measure.map_add _ _ hπr, Measure.map_smul _ hπr.aemeasurable,
      Measure.map_smul _ hπr.aemeasurable,
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) r).map_eq]
  have hcdf_eq : ∀ t : ℝ,
      cdf νr t = θ * cdf (μ.map πr) t + (1 - θ) * cdf (gaussianReal 0 1) t := fun t ↦ by
    have hfin₁ : ENNReal.ofReal θ * (μ.map πr) (Set.Iic t) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hfin₂ : ENNReal.ofReal (1 - θ) * (gaussianReal 0 1) (Set.Iic t) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [cdf_eq_real, cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, measureReal_def,
      hνr_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hθ₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ₁.le)]
  intro a b hab
  change cdf νr a < cdf νr b
  rw [hcdf_eq a, hcdf_eq b]
  have hle := mul_le_mul_of_nonneg_left (monotone_cdf (μ.map πr) hab.le) hθ₀
  have hlt := mul_lt_mul_of_pos_left
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hab) (sub_pos.mpr hθ₁)
  linarith

/-- **Sublevel box equivalence under strictly increasing marginal functions.** -/
theorem mem_Iic_iff_coordIntegralTransform_mem_Iic_of_strictMono {d : ℕ}
    {F : Fin d → ℝ → ℝ} (hF : ∀ r, StrictMono (F r)) {z b : Fin d → ℝ} {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    z ∈ Set.Iic b ↔ coordIntegralTransform F z u ∈ Set.Iic (fun r ↦ F r (b r)) := by
  simp only [Set.mem_Iic, Pi.le_def, coordIntegralTransform_apply]
  exact forall_congr' fun r ↦ (cdfIntegralTransform_le_iff_of_strictMono (hF r) hu).symm

/-- **Anchored box equivalence under nonnegative strictly increasing marginal functions.** -/
theorem mem_Iic_iff_coordIntegralTransform_mem_Icc_of_strictMono {d : ℕ}
    {F : Fin d → ℝ → ℝ} (hF : ∀ r, StrictMono (F r)) (hF₀ : ∀ r y, 0 ≤ F r y)
    {z b : Fin d → ℝ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    z ∈ Set.Iic b ↔ coordIntegralTransform F z u ∈ Set.Icc 0 (fun r ↦ F r (b r)) := by
  have hnonneg : 0 ≤ coordIntegralTransform F z u := fun r ↦
    ((hF₀ r (z r - 1)).trans ((hF r).monotone.le_leftLim (by linarith))).trans
      (leftLim_le_cdfIntegralTransform (hF r).monotone (z r) hu.1)
  rw [Set.mem_Icc, and_iff_right hnonneg]
  exact mem_Iic_iff_coordIntegralTransform_mem_Iic_of_strictMono hF hu

/-- **Deterministic sign-discrepancy monotonicity under strictly increasing transforms.** -/
theorem maxSignDiscrepancy_le_coordIntegralTransform_of_strictMono {d m : ℕ}
    {F : Fin d → ℝ → ℝ} (hF : ∀ r, StrictMono (F r)) (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ)
    {U : Fin m → ℝ} (hU : ∀ i, U i ∈ Set.Icc (0 : ℝ) 1) :
    maxSignDiscrepancy x ε ≤
      maxSignDiscrepancy (fun i ↦ coordIntegralTransform F (x i) (U i)) ε := by
  rw [maxSignDiscrepancy_le_iff x ε (maxSignDiscrepancy_nonneg _ _)]
  intro k hk b
  have heq : signDiscrepancyAt x ε k (Set.Iic b) =
      signDiscrepancyAt (fun i ↦ coordIntegralTransform F (x i) (U i)) ε k
        (Set.Iic fun r ↦ F r (b r)) := by
    rw [signDiscrepancyAt_def, signDiscrepancyAt_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [indicator_one_congr
        (mem_Iic_iff_coordIntegralTransform_mem_Iic_of_strictMono hF (z := x i) (b := b) (hU i))]
  exact heq ▸ signDiscrepancyAt_le_maxSignDiscrepancy _ _ hk (fun r ↦ F r (b r))

/-- Thinned sign-discrepancy monotonicity under strictly increasing marginal transforms. -/
theorem thinnedMaxSignDiscrepancy_le_coordIntegralTransform_of_strictMono {d m : ℕ}
    {F : Fin d → ℝ → ℝ} (hF : ∀ r, StrictMono (F r)) (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) {U : Fin m → ℝ}
    (hU : ∀ i, U i ∈ Set.Icc (0 : ℝ) 1) :
    thinnedMaxSignDiscrepancy keep x ε ≤
      thinnedMaxSignDiscrepancy keep (fun i ↦ coordIntegralTransform F (x i) (U i)) ε :=
  maxSignDiscrepancy_le_coordIntegralTransform_of_strictMono hF x _ hU

/-- Pushforward of `μ × Uniform[0, 1]` under `coordIntegralTransform` with the marginal CDFs of `μ`,
yielding a Borel probability measure on `Fin d → ℝ` with uniform `[0, 1]` marginals. -/
noncomputable def uniformMarginalPushforward {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    Measure (Fin d → ℝ) :=
  (μ.prod (TauCeti.Probability.uniformMeasure 0 1)).map
    (fun p ↦ coordIntegralTransform (fun r ↦ cdf (μ.map fun y ↦ y r)) p.1 p.2)

theorem uniformMarginalPushforward_def {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    uniformMarginalPushforward μ =
      (μ.prod (TauCeti.Probability.uniformMeasure 0 1)).map
        (fun p ↦ coordIntegralTransform (fun r ↦ cdf (μ.map fun y ↦ y r)) p.1 p.2) := by rfl

/-- `uniformMarginalPushforward μ` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_uniformMarginalPushforward {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (uniformMarginalPushforward μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_coordIntegralTransform_cdf μ).aemeasurable).mpr
    inferInstance

/-- Every coordinate marginal of `uniformMarginalPushforward μ` has law `uniformMeasure 0 1`. -/
theorem hasLaw_marginal_uniformMarginalPushforward {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (r : Fin d) :
    HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1)
      (uniformMarginalPushforward μ) := by
  let P₀ : Measure ((Fin d → ℝ) × ℝ) := μ.prod (TauCeti.Probability.uniformMeasure 0 1)
  have hXr : HasLaw (fun p : (Fin d → ℝ) × ℝ ↦ p.1 r) (μ.map fun y ↦ y r) P₀ :=
    (hasLaw_map (measurable_pi_apply r).aemeasurable).fun_comp measurePreserving_fst.hasLaw
  have hU : HasLaw (Prod.snd : (Fin d → ℝ) × ℝ → ℝ)
      (TauCeti.Probability.uniformMeasure 0 1) P₀ := measurePreserving_snd.hasLaw
  have hcomp_law := hasLaw_cdfIntegralTransform hXr hU
    (indepFun_prod (measurable_pi_apply r) measurable_id)
  refine ⟨(measurable_pi_apply r).aemeasurable, ?_⟩
  rw [uniformMarginalPushforward_def,
    Measure.map_map (measurable_pi_apply r) (measurable_coordIntegralTransform_cdf μ)]
  exact hcomp_law.map_eq

/-! ### Lossless online stream reduction to uniform marginals -/

private lemma isRetainedOnlineStreamRule_pullback {α β Ξ' : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Ξ'] {m : ℕ}
    {keep' : (i : Fin m) → Ξ' → (Fin ((i : ℕ) + 1) → α) → Bool}
    (hkeep' : IsRetainedOnlineStreamRule keep')
    {Φ : Fin m → β → α → α} (hΦ : ∀ k, Measurable (Function.uncurry (Φ k))) :
    IsRetainedOnlineStreamRule (Ξ := Ξ' × (Fin m → β))
      (fun i ξ pref ↦ keep' i ξ.1 fun j ↦
        Φ ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩
          (ξ.2 ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩) (pref j)) := by
  refine ⟨fun i ↦ ?_, fun ξ s₁ s₂ i hsi hprev ↦ ?_⟩
  · refine measurable_comp₂ (hkeep'.1 i) (measurable_fst.comp measurable_fst)
      (Measurable.of_eval fun j ↦ ?_)
    let jIdx : Fin m := ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩
    exact measurable_comp₂ (hΦ jIdx)
      ((measurable_pi_apply jIdx).comp (measurable_snd.comp measurable_fst))
      ((measurable_pi_apply j).comp measurable_snd)
  · refine hkeep'.2 ξ.1 (fun k ↦ Φ k (ξ.2 k) (s₁ k)) (fun k ↦ Φ k (ξ.2 k) (s₂ k)) i
      (by rw [hsi]) fun j hj ↦ ?_
    obtain ⟨heq_j, hret_j⟩ := hprev j hj
    exact ⟨heq_j, fun htrue ↦ by rw [hret_j htrue]⟩

private lemma ae_abs_rademacher_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} (hε : HasLaw ε TauCeti.Probability.rademacherMeasure P) :
    ∀ᵐ ω ∂P, |ε ω| ≤ 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    hε.map_eq] with ω hω
  rcases hω with h1 | h1 <;> simp [h1]

private lemma hasLaw_transformed_stream {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {x : Fin m → Ω → Fin d → ℝ} (hx_law : ∀ i, HasLaw (x i) μ P) (hx_indep : iIndepFun x P)
    {ε : Fin m → Ω → ℝ} (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P)
    (hxε_indep : IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P) :
    let uVec : Measure (Fin m → ℝ) :=
      Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
    let P' : Measure (Ω × (Fin m → ℝ)) := P.prod uVec
    let xHat : Fin m → Ω × (Fin m → ℝ) → Fin d → ℝ := fun i p ↦
      coordIntegralTransform (fun r ↦ cdf (μ.map fun y ↦ y r)) (x i p.1) (p.2 i)
    let εHat : Fin m → Ω × (Fin m → ℝ) → ℝ := fun i p ↦ ε i p.1
    (∀ i, HasLaw (xHat i) (uniformMarginalPushforward μ) P') ∧
      iIndepFun xHat P' ∧
      (∀ i, HasLaw (εHat i) TauCeti.Probability.rademacherMeasure P') ∧
      iIndepFun εHat P' ∧
      IndepFun (fun p i ↦ xHat i p) (fun p i ↦ εHat i p) P' := by
  intro uVec P' xHat εHat
  let μX : Measure (Fin m → Fin d → ℝ) := Measure.pi fun _ : Fin m ↦ μ
  let μE : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure
  let μY : Measure (Fin m → Fin d → ℝ) := Measure.pi fun _ : Fin m ↦ uniformMarginalPushforward μ
  have hXE : HasLaw (fun ω ↦ (fun i ↦ x i ω, fun i ↦ ε i ω)) (μX.prod μE) P :=
    hxε_indep.hasLaw_prod (hx_indep.hasLaw_pi hx_law) (hε_indep.hasLaw_pi hε_law)
  have htriple : HasLaw
      (fun p : Ω × (Fin m → ℝ) ↦ ((fun i ↦ x i p.1, fun i ↦ ε i p.1), p.2))
      ((μX.prod μE).prod uVec) P' :=
    (indepFun_prod₀ hXE.aemeasurable aemeasurable_id).hasLaw_prod
      (hXE.fun_comp measurePreserving_fst.hasLaw) measurePreserving_snd.hasLaw
  let T : (Fin d → ℝ) × ℝ → Fin d → ℝ :=
    fun q ↦ coordIntegralTransform (fun r ↦ cdf (μ.map fun y ↦ y r)) q.1 q.2
  have hT_pi_mp : MeasurePreserving (fun f : Fin m → (Fin d → ℝ) × ℝ ↦ fun i ↦ T (f i))
      (Measure.pi fun _ : Fin m ↦ μ.prod (TauCeti.Probability.uniformMeasure 0 1)) μY :=
    ⟨Measurable.of_eval fun i ↦ (measurable_coordIntegralTransform_cdf μ).comp
        (measurable_pi_apply i), by
      simpa [μY, uniformMarginalPushforward_def] using
        Measure.pi_map_pi (μ := fun _ : Fin m ↦ μ.prod (TauCeti.Probability.uniformMeasure 0 1))
          (f := fun _ : Fin m ↦ T) (fun _ ↦ (measurable_coordIntegralTransform_cdf μ).aemeasurable)⟩
  have hrearr₁ : MeasurePreserving
      (fun q : ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) × (Fin m → ℝ) ↦ ((q.1.1, q.2), q.1.2))
      ((μX.prod μE).prod uVec) ((μX.prod uVec).prod μE) :=
    (MeasureTheory.measurePreserving_prodAssoc μX uVec μE).symm.comp
      (((MeasurePreserving.id μX).prod Measure.measurePreserving_swap).comp
        (MeasureTheory.measurePreserving_prodAssoc μX μE uVec))
  have hrearr₂ : MeasurePreserving
      (Prod.map ((MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin m)).symm) id)
      ((μX.prod uVec).prod μE)
      ((Measure.pi fun _ : Fin m ↦ μ.prod (TauCeti.Probability.uniformMeasure 0 1)).prod μE) :=
    (measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin m)
      (fun _ ↦ μ) (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)).symm.prod
      (MeasurePreserving.id μE)
  have hjoint : HasLaw (fun p : Ω × (Fin m → ℝ) ↦ (fun i ↦ xHat i p, fun i ↦ εHat i p))
      (μY.prod μE) P' :=
    ((hT_pi_mp.prod (MeasurePreserving.id μE)).comp (hrearr₂.comp hrearr₁)).fun_comp_hasLaw htriple
  have hxHat_pi : HasLaw (fun p i ↦ xHat i p) μY P' := measurePreserving_fst.fun_comp_hasLaw hjoint
  have hεHat_pi : HasLaw (fun p i ↦ εHat i p) μE P' := measurePreserving_snd.fun_comp_hasLaw hjoint
  have hxHat_law : ∀ i, HasLaw (xHat i) (uniformMarginalPushforward μ) P' := fun i ↦
    (measurePreserving_eval (fun _ : Fin m ↦ uniformMarginalPushforward μ) i).fun_comp_hasLaw
      hxHat_pi
  have hεHat_law : ∀ i, HasLaw (εHat i) TauCeti.Probability.rademacherMeasure P' := fun i ↦
    (measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) i
      ).fun_comp_hasLaw hεHat_pi
  exact ⟨hxHat_law, (iIndepFun_iff_hasLaw_pi_pi hxHat_law).mpr hxHat_pi,
    hεHat_law, (iIndepFun_iff_hasLaw_pi_pi hεHat_law).mpr hεHat_pi,
    (indepFun_iff_hasLaw_prodMk_prod hxHat_pi hεHat_pi).mpr hjoint⟩

private lemma ae_sublevel_coordIntegralTransform {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Fin d → ℝ))
    {x : Fin m → Ω → Fin d → ℝ} (hx_law : ∀ i, HasLaw (x i) μ P) :
    ∀ᵐ p : Ω × (Fin m → ℝ) ∂(P.prod (Measure.pi fun _ : Fin m ↦
        TauCeti.Probability.uniformMeasure 0 1)),
      ∀ (j : Fin m) (b : Fin d → ℝ),
        x j p.1 ∈ Set.Iic b ↔
          coordIntegralTransform (fun r ↦ cdf (μ.map fun y ↦ y r)) (x j p.1) (p.2 j) ∈
            Set.Iic (fun r ↦ cdf (μ.map fun y ↦ y r) (b r)) := by
  let P' := P.prod (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1)
  have hcoord : ∀ (j : Fin m) (r : Fin d), ∀ᵐ p ∂P', ∀ t : ℝ,
      x j p.1 r ≤ t ↔
        cdfIntegralTransform (cdf (μ.map fun y ↦ y r)) (x j p.1 r) (p.2 j) ≤
          cdf (μ.map fun y ↦ y r) t := fun j r ↦
    ae_forall_le_iff_cdfIntegralTransform_le
      ((hasLaw_map (measurable_pi_apply r).aemeasurable).fun_comp
        ((hx_law j).fun_comp measurePreserving_fst.hasLaw))
      ((measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) j
        ).fun_comp_hasLaw measurePreserving_snd.hasLaw)
  filter_upwards [eventually_all.mpr fun j ↦ eventually_all.mpr fun r ↦ hcoord j r] with p hp j b
  simp only [Set.mem_Iic, Pi.le_def, coordIntegralTransform_apply]
  exact forall_congr' fun r ↦ hp j r (b r)

/-- **Lossless uniform-marginal reduction for online stream thinning.** Given i.i.d. samples `x`
from an arbitrary Borel probability law `μ` and independent Rademacher signs `ε` on `(Ω, P)`, the
coordinatewise Rüschendorf stream `(xHat, εHat)` on `P.prod (Measure.pi fun _ ↦ uniformMeasure 0 1)`
is i.i.d. `uniformMarginalPushforward μ` and independent of `εHat`, and any retained-online stream
thinning rule achieving expected discards `≤ D` and expected `thinnedMaxSignDiscrepancy ≤ B` on
`(xHat, εHat)` pulls back to a retained-online stream thinning rule on `(Ω, P)` achieving expected
discards `≤ D` and expected `thinnedMaxSignDiscrepancy ≤ B`. -/
theorem exists_online_stream_thinning_of_uniformMarginalPushforward.{u} {d m : ℕ}
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {x : Fin m → Ω → Fin d → ℝ} (hx_law : ∀ i, HasLaw (x i) μ P) (hx_indep : iIndepFun x P)
    {ε : Fin m → Ω → ℝ} (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P)
    (hxε_indep : IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P)
    {D B : ℝ}
    (hUnif :
      let uVec : Measure (Fin m → ℝ) :=
        Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
      let P' : Measure (Ω × (Fin m → ℝ)) := P.prod uVec
      let xHat : Fin m → Ω × (Fin m → ℝ) → Fin d → ℝ := fun i p ↦
        coordIntegralTransform (fun r ↦ cdf (μ.map fun y ↦ y r)) (x i p.1) (p.2 i)
      let εHat : Fin m → Ω × (Fin m → ℝ) → ℝ := fun i p ↦ ε i p.1
      (∀ i, HasLaw (xHat i) (uniformMarginalPushforward μ) P') →
      iIndepFun xHat P' →
      (∀ i, HasLaw (εHat i) TauCeti.Probability.rademacherMeasure P') →
      iIndepFun εHat P' →
      IndepFun (fun p i ↦ xHat i p) (fun p i ↦ εHat i p) P' →
      ∃ (Ξ' : Type u) (_ : MeasurableSpace Ξ') (Q' : Measure Ξ'),
        IsProbabilityMeasure Q' ∧
        ∃ keep' : (i : Fin m) → Ξ' → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool,
          IsRetainedOnlineStreamRule keep' ∧
          (∫ q, (∑ i : Fin m,
              if evalOnlineKeep keep' q.1 (fun j ↦ (xHat j q.2, εHat j q.2)) i
              then (0 : ℝ) else 1) ∂(Q'.prod P') ≤ D) ∧
          (∫ q, thinnedMaxSignDiscrepancy
              (evalOnlineKeep keep' q.1 (fun j ↦ (xHat j q.2, εHat j q.2)))
              (fun j ↦ xHat j q.2) (fun j ↦ εHat j q.2) ∂(Q'.prod P') ≤ B)) :
    ∃ (Ξ : Type u) (_ : MeasurableSpace Ξ) (Q : Measure Ξ),
      IsProbabilityMeasure Q ∧
      ∃ keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool,
        IsRetainedOnlineStreamRule keep ∧
        (∫ z, (∑ i : Fin m,
            if evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) i
            then (0 : ℝ) else 1) ∂(Q.prod P) ≤ D) ∧
        (∫ z, thinnedMaxSignDiscrepancy
            (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
            (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P) ≤ B) := by
  let uVec : Measure (Fin m → ℝ) :=
    Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  let P' : Measure (Ω × (Fin m → ℝ)) := P.prod uVec
  let F : Fin d → ℝ → ℝ := fun r ↦ cdf (μ.map fun y ↦ y r)
  let xHat : Fin m → Ω × (Fin m → ℝ) → Fin d → ℝ :=
    fun i p ↦ coordIntegralTransform F (x i p.1) (p.2 i)
  obtain ⟨hxHat_law, hxHat_indep, hεHat_law, hεHat_indep, hxεHat_indep⟩ :=
    hasLaw_transformed_stream P μ hx_law hx_indep hε_law hε_indep hxε_indep
  obtain ⟨Ξ', mΞ', Q', hQ'_prob, keep', hkeep', hdisc', hdiscrep'⟩ :=
    hUnif hxHat_law hxHat_indep hεHat_law hεHat_indep hxεHat_indep
  let Φ : Fin m → ℝ → (Fin d → ℝ) × ℝ → (Fin d → ℝ) × ℝ :=
    fun _ u zs ↦ (coordIntegralTransform F zs.1 u, zs.2)
  have hΦ_meas : ∀ k, Measurable (Function.uncurry (Φ k)) := fun _ ↦
    (measurable_comp₂ (measurable_coordIntegralTransform_cdf μ)
      (measurable_fst.comp measurable_snd) measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  let keep : (i : Fin m) → (Ξ' × (Fin m → ℝ)) → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool :=
    fun i ξ pref ↦ keep' i ξ.1 fun j ↦
      Φ ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩
        (ξ.2 ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩) (pref j)
  have hkeep_online : IsRetainedOnlineStreamRule keep :=
    isRetainedOnlineStreamRule_pullback hkeep' hΦ_meas
  let Q : Measure (Ξ' × (Fin m → ℝ)) := Q'.prod uVec
  let σ : (Ξ' × (Fin m → ℝ)) × Ω ≃ᵐ Ξ' × (Ω × (Fin m → ℝ)) :=
    MeasurableEquiv.prodAssoc.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ξ') MeasurableEquiv.prodComm)
  have hσ_mp : MeasurePreserving σ (Q.prod P) (Q'.prod P') :=
    ((MeasurePreserving.id Q').prod Measure.measurePreserving_swap).comp
      (MeasureTheory.measurePreserving_prodAssoc Q' uVec P)
  refine ⟨Ξ' × (Fin m → ℝ), inferInstance, Q, inferInstance, keep, hkeep_online, ?_, ?_⟩
  · exact (hσ_mp.integral_comp' (fun q : Ξ' × (Ω × (Fin m → ℝ)) ↦ ∑ i : Fin m,
      if evalOnlineKeep keep' q.1 (fun j ↦ (xHat j q.2, ε j q.2.1)) i
      then (0 : ℝ) else 1)).trans_le hdisc'
  · have hae_le : ∀ᵐ z : (Ξ' × (Fin m → ℝ)) × Ω ∂(Q.prod P),
        thinnedMaxSignDiscrepancy (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
          (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ≤
        thinnedMaxSignDiscrepancy
          (evalOnlineKeep keep' (σ z).1 (fun j ↦ (xHat j (σ z).2, ε j (σ z).2.1)))
          (fun j ↦ xHat j (σ z).2) (fun j ↦ ε j (σ z).2.1) := by
      filter_upwards [(measurePreserving_snd.comp hσ_mp).quasiMeasurePreserving.ae
        (ae_sublevel_coordIntegralTransform P μ hx_law)] with z hz
      rw [thinnedMaxSignDiscrepancy_def, thinnedMaxSignDiscrepancy_def,
        maxSignDiscrepancy_le_iff _ _ (maxSignDiscrepancy_nonneg _ _)]
      intro k hk b
      have heq : signDiscrepancyAt (fun j ↦ x j z.2)
            (fun i ↦ if evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) i
              then ε i z.2 else 0) k (Set.Iic b) =
          signDiscrepancyAt (fun j ↦ xHat j (σ z).2)
            (fun i ↦ if evalOnlineKeep keep' (σ z).1 (fun j ↦ (xHat j (σ z).2, ε j (σ z).2.1)) i
              then ε i (σ z).2.1 else 0) k (Set.Iic fun r ↦ F r (b r)) := by
        rw [signDiscrepancyAt_def, signDiscrepancyAt_def]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hzb : x j z.2 ∈ Set.Iic b ↔ xHat j (σ z).2 ∈ Set.Iic (fun r ↦ F r (b r)) := hz j b
        change _ * (Set.Iic b).indicator _ (x j z.2) =
          _ * (Set.Iic fun r ↦ F r (b r)).indicator _ (xHat j (σ z).2)
        rw [indicator_one_congr hzb]; rfl
      exact heq ▸ signDiscrepancyAt_le_maxSignDiscrepancy _ _ hk (fun r ↦ F r (b r))
    have hx_ae : ∀ j, AEMeasurable (fun z : (Ξ' × (Fin m → ℝ)) × Ω ↦ x j z.2) (Q.prod P) :=
      fun j ↦ ((hx_law j).fun_comp measurePreserving_snd.hasLaw).aemeasurable
    have hε_ae : ∀ j, AEMeasurable (fun z : (Ξ' × (Fin m → ℝ)) × Ω ↦ ε j z.2) (Q.prod P) :=
      fun j ↦ ((hε_law j).fun_comp measurePreserving_snd.hasLaw).aemeasurable
    have hε_bd : ∀ j, ∀ᵐ z : (Ξ' × (Fin m → ℝ)) × Ω ∂(Q.prod P), |ε j z.2| ≤ 1 :=
      fun j ↦ measurePreserving_snd.quasiMeasurePreserving.ae (ae_abs_rademacher_le_one (hε_law j))
    have hkeep_ae : AEMeasurable
        (fun z : (Ξ' × (Fin m → ℝ)) × Ω ↦ evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
        (Q.prod P) :=
      aemeasurable_comp₂ (measurable_evalOnlineKeep hkeep_online) measurable_fst.aemeasurable
        (AEMeasurable.of_eval fun j ↦ (hx_ae j).prodMk (hε_ae j))
    have hxHat_ae :
        ∀ j, AEMeasurable (fun z : (Ξ' × (Fin m → ℝ)) × Ω ↦ xHat j (σ z).2) (Q.prod P) :=
      fun j ↦ aemeasurable_comp₂ (measurable_coordIntegralTransform_cdf μ) (hx_ae j)
        (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).aemeasurable)
    have hkeep'_ae : AEMeasurable (fun z : (Ξ' × (Fin m → ℝ)) × Ω ↦
        evalOnlineKeep keep' (σ z).1 (fun j ↦ (xHat j (σ z).2, ε j (σ z).2.1))) (Q.prod P) :=
      aemeasurable_comp₂ (measurable_evalOnlineKeep hkeep')
        ((measurable_fst.comp measurable_fst).aemeasurable)
        (AEMeasurable.of_eval fun j ↦ (hxHat_ae j).prodMk (hε_ae j))
    exact (integral_mono_ae
      (integrable_thinnedMaxSignDiscrepancy_of_ae_abs_le_one hkeep_ae hx_ae hε_ae hε_bd)
      (integrable_thinnedMaxSignDiscrepancy_of_ae_abs_le_one hkeep'_ae hxHat_ae hε_ae hε_bd)
      hae_le).trans ((hσ_mp.integral_comp' _).trans_le hdiscrep')

/-- **Reduction of online stream sign-discrepancy minimization to uniform marginals.** If the
stream sign-discrepancy bound with constant `C₁` holds for all Borel probability distributions on
`Fin d → ℝ` whose coordinate marginals are `uniformMeasure 0 1`, then it holds with the same
constant `C₁` for all Borel probability distributions on `Fin d → ℝ`. -/
theorem stream_discrepancy_all_of_uniformMarginals.{u} {C₁ : ℝ}
    (hUnif : ∀ {d m n : ℕ}, 1 ≤ d → 1 ≤ n → m ≤ 2 * n → ∀ {T : ℝ}, 0 < T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν],
        (∀ r : Fin d,
          HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) ν) →
        ∀ {x : Fin m → Ω → Fin d → ℝ}, (∀ i, HasLaw (x i) ν P) → iIndepFun x P →
        ∀ {ε : Fin m → Ω → ℝ},
          (∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) → iIndepFun ε P →
          IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P →
        ∃ (Ξ : Type u) (_ : MeasurableSpace Ξ) (Q : Measure Ξ),
          IsProbabilityMeasure Q ∧
          ∃ keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool,
            IsRetainedOnlineStreamRule keep ∧
            (∫ z, (∑ i : Fin m,
                if evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) i
                then (0 : ℝ) else 1) ∂(Q.prod P) ≤ 2 * (n : ℝ) / T) ∧
            (∫ z, thinnedMaxSignDiscrepancy
                (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
                (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P) ≤
              T * (logb 2 (n : ℝ)) ^ (2 * d) +
                (d : ℝ) * log ((d : ℝ) * (n : ℝ)) + C₁ * (d : ℝ)))
    {d m n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hm : m ≤ 2 * n) {T : ℝ} (hT : 0 < T)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {x : Fin m → Ω → Fin d → ℝ} (hx_law : ∀ i, HasLaw (x i) μ P) (hx_indep : iIndepFun x P)
    {ε : Fin m → Ω → ℝ} (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P)
    (hxε_indep : IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P) :
    ∃ (Ξ : Type u) (_ : MeasurableSpace Ξ) (Q : Measure Ξ),
      IsProbabilityMeasure Q ∧
      ∃ keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool,
        IsRetainedOnlineStreamRule keep ∧
        (∫ z, (∑ i : Fin m,
            if evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) i
            then (0 : ℝ) else 1) ∂(Q.prod P) ≤ 2 * (n : ℝ) / T) ∧
        (∫ z, thinnedMaxSignDiscrepancy
            (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
            (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P) ≤
          T * (logb 2 (n : ℝ)) ^ (2 * d) + (d : ℝ) * log ((d : ℝ) * (n : ℝ)) + C₁ * (d : ℝ)) :=
  exists_online_stream_thinning_of_uniformMarginalPushforward P μ hx_law hx_indep hε_law
    hε_indep hxε_indep fun hx' hxi' hε' hεi' hxε' ↦
      hUnif hd hn hm hT _ (uniformMarginalPushforward μ)
        (hasLaw_marginal_uniformMarginalPushforward μ) hx' hxi' hε' hεi' hxε'

/-! ### Sharpness counterexample and joint intended-domain non-vacuity witness -/

private lemma map_uniformMeasure_threshold_sign :
    (TauCeti.Probability.uniformMeasure 0 1).map
        (fun t : ℝ ↦ if t ≤ 1 / 2 then (1 : ℝ) else -1) =
      TauCeti.Probability.rademacherMeasure := by
  let uMeas : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let sgn : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 1 else -1
  have hsgn_meas : Measurable sgn :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  let _ : IsProbabilityMeasure (uMeas.map sgn) :=
    (Measure.isProbabilityMeasure_map_iff hsgn_meas.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, TauCeti.Probability.cdf_rademacherMeasure,
    map_measureReal_apply_of_aemeasurable hsgn_meas.aemeasurable measurableSet_Iic]
  by_cases hxneg : x < -1
  · have hpre : sgn ⁻¹' Set.Iic x = ∅ := by
      ext t; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, sgn]
      split_ifs <;> linarith
    simp [hxneg, hpre]
  · by_cases hxpos : x < 1
    · have hpre : sgn ⁻¹' Set.Iic x = (Set.Iic (1 / 2 : ℝ))ᶜ := by
        ext t; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, sgn]
        split_ifs with ht <;> constructor <;> intro h <;> linarith
      rw [ite_eq_right hxneg, ite_eq_left hxpos, hpre, probReal_compl_eq_one_sub measurableSet_Iic,
        measureReal_Iic_uniformMeasure_zero_one_of_mem_Icc ⟨by norm_num, by norm_num⟩]
      norm_num
    · have hpre : sgn ⁻¹' Set.Iic x = Set.univ := by
        ext t; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true, sgn]
        split_ifs <;> linarith
      simp [hxneg, hxpos, hpre]

/-- **Sharpness of independence between the sample stream `x` and Rademacher stream `ε`.** In
dimension `d = 1`, for every `n ≥ 1`, coupling Rademacher signs via `ε_i = 1` on `x_i ≤ 1 / 2` and
`-1` otherwise preserves both i.i.d. uniform `[0, 1]` sample marginals and i.i.d. Rademacher sign
marginals, breaks `IndepFun`, and forces every measurable keep rule discarding at most `n / 4`
points in expectation to incur expected `thinnedMaxSignDiscrepancy ≥ (3 / 4) * n`. -/
theorem exists_coupled_rademacher_linear_signDiscrepancy {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (x : Fin (2 * n) → Ω → Fin 1 → ℝ) (ε : Fin (2 * n) → Ω → ℝ),
        (∀ i, HasLaw (x i)
          (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1) P) ∧
        iIndepFun x P ∧
        (∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) ∧
        iIndepFun ε P ∧
        ¬ IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P ∧
        ∀ keep : Ω → Fin (2 * n) → Bool,
          Measurable keep →
          (∫ ω, (∑ i : Fin (2 * n), if keep ω i then (0 : ℝ) else 1) ∂P ≤ (n : ℝ) / 4) →
          (3 / 4 : ℝ) * (n : ℝ) ≤
            ∫ ω, thinnedMaxSignDiscrepancy (keep ω) (fun i ↦ x i ω) (fun i ↦ ε i ω) ∂P := by
  let μ₁ : Measure (Fin 1 → ℝ) :=
    Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1
  let Ω : Type := Fin (2 * n) → Fin 1 → ℝ
  let P : Measure Ω := Measure.pi fun _ : Fin (2 * n) ↦ μ₁
  let x : Fin (2 * n) → Ω → Fin 1 → ℝ := fun i ω ↦ ω i
  let sgn : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 1 else -1
  have hsgn_meas : Measurable sgn :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  let g : (Fin 1 → ℝ) → ℝ := sgn ∘ fun z : Fin 1 → ℝ ↦ z 0
  have hg_meas : Measurable g := hsgn_meas.comp (measurable_pi_apply 0)
  let ε : Fin (2 * n) → Ω → ℝ := fun i ω ↦ g (ω i)
  have hx_law : ∀ i, HasLaw (x i) μ₁ P := fun i ↦
    (measurePreserving_eval (fun _ : Fin (2 * n) ↦ μ₁) i).hasLaw
  have hx_indep : iIndepFun x P := iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hg_law : HasLaw g TauCeti.Probability.rademacherMeasure μ₁ :=
    ⟨hg_meas.aemeasurable, by
      rw [← Measure.map_map hsgn_meas (measurable_pi_apply 0),
        (measurePreserving_eval (fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1) 0).map_eq,
        map_uniformMeasure_threshold_sign]⟩
  have hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P := fun i ↦
    hg_law.fun_comp (hx_law i)
  have hε_indep : iIndepFun ε P := hx_indep.comp (fun _ ↦ g) fun _ ↦ hg_meas
  have hnot_indep : ¬ IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P := by
    intro hind
    let i₀ : Fin (2 * n) := ⟨0, by omega⟩
    let A : Set (Fin (2 * n) → Fin 1 → ℝ) := {xv | xv i₀ 0 ≤ 1 / 2}
    let E : Set (Fin (2 * n) → ℝ) := {ev | ev i₀ = 1}
    have hprod := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) A E
      (measurableSet_le ((measurable_pi_apply 0).comp (measurable_pi_apply i₀)) measurable_const)
      ((measurableSet_singleton (1 : ℝ)).preimage (measurable_pi_apply i₀))
    have hsame : (fun ω i ↦ ε i ω) ⁻¹' E = (fun ω i ↦ x i ω) ⁻¹' A := by
      ext ω; simp only [Set.mem_preimage, E, A, Set.mem_ofPred_eq, ε, x, g, sgn, comp_apply]
      split_ifs with hle <;> norm_num [hle]
    have hx0 : HasLaw (fun ω : Ω ↦ ω i₀ 0) (TauCeti.Probability.uniformMeasure 0 1) P :=
      (measurePreserving_eval (fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1) 0
        ).fun_comp_hasLaw (hx_law i₀)
    have hreal : P.real ((fun ω i ↦ x i ω) ⁻¹' A) = 1 / 2 :=
      (hx0.measureReal_eq measurableSet_Iic).trans
        (measureReal_Iic_uniformMeasure_zero_one_of_mem_Icc ⟨by norm_num, by norm_num⟩)
    rw [hsame, Set.inter_self] at hprod
    have hreal_eq := congrArg ENNReal.toReal hprod
    rw [ENNReal.toReal_mul, ← measureReal_def, hreal] at hreal_eq
    norm_num at hreal_eq
  refine ⟨Ω, inferInstance, P, inferInstance, x, ε, hx_law, hx_indep, hε_law, hε_indep,
    hnot_indep, fun keep hkeep_meas hdisc ↦ ?_⟩
  let b₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hpt : ∀ ω : Ω,
      (∑ i : Fin (2 * n), (Set.Iic b₀).indicator (fun _ ↦ (1 : ℝ)) (x i ω)) -
        (∑ i : Fin (2 * n), if keep ω i then (0 : ℝ) else 1) ≤
      thinnedMaxSignDiscrepancy (keep ω) (fun i ↦ x i ω) (fun i ↦ ε i ω) := fun ω ↦ by
    refine le_trans ?_ (signDiscrepancyAt_le_maxSignDiscrepancy (fun i ↦ x i ω)
      (fun i ↦ if keep ω i then ε i ω else 0) ⟨by omega, le_rfl⟩ b₀)
    rw [signDiscrepancyAt_def,
      Finset.filter_true_of_mem fun i : Fin (2 * n) ↦ fun _ ↦ i.isLt, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (le_abs_self _)
    cases hki : keep ω i <;> by_cases hxi : x i ω ∈ Set.Iic b₀
    · simp [Set.indicator_of_mem hxi]
    · simp [Set.indicator_of_notMem hxi]
    · have hle : ω i 0 ≤ 1 / 2 := by simpa [b₀, x, Pi.le_def] using hxi
      have hε1 : ε i ω = 1 := by dsimp only [ε, g, sgn, comp_apply]; split_ifs; rfl
      rw [hε1, Set.indicator_of_mem hxi]; norm_num
    · simp [Set.indicator_of_notMem hxi]
  have hind_int : ∀ i : Fin (2 * n),
      Integrable (fun ω : Ω ↦ (Set.Iic b₀).indicator (fun _ ↦ (1 : ℝ)) (x i ω)) P := fun i ↦
    (integrable_const (1 : ℝ)).indicator
      ((measurableSet_Iic_pi b₀).preimage (measurable_pi_apply i))
  have hsum₁_int := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦ hind_int i
  have hsum₂_int : Integrable (fun ω : Ω ↦ ∑ i : Fin (2 * n), if keep ω i then (0 : ℝ) else 1) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ Integrable.of_mem_Icc (0 : ℝ) 1
      (Measurable.ite ((measurableSet_singleton true).preimage
        ((measurable_pi_apply i).comp hkeep_meas)) measurable_const measurable_const).aemeasurable
      (ae_of_all P fun ω ↦ by cases keep ω i <;> simp)
  have hth_int := integrable_thinnedMaxSignDiscrepancy_of_ae_abs_le_one hkeep_meas.aemeasurable
    (fun i ↦ (hx_law i).aemeasurable) (fun i ↦ (hε_law i).aemeasurable)
    (fun i ↦ ae_abs_rademacher_le_one (hε_law i))
  have hint_sum₁ :
      (∫ ω : Ω, (∑ i : Fin (2 * n), (Set.Iic b₀).indicator (fun _ ↦ (1 : ℝ)) (x i ω)) ∂P) = n := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hind_int i]
    have hterm : ∀ i : Fin (2 * n),
        (∫ ω : Ω, (Set.Iic b₀).indicator (fun _ ↦ (1 : ℝ)) (x i ω) ∂P) = 1 / 2 := fun i ↦ by
      have hx0 : HasLaw (fun ω : Ω ↦ ω i 0) (TauCeti.Probability.uniformMeasure 0 1) P :=
        (measurePreserving_eval (fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1) 0
          ).fun_comp_hasLaw (hx_law i)
      have hset_eq : (x i ⁻¹' Set.Iic b₀) = {ω : Ω | ω i 0 ≤ 1 / 2} := by
        ext ω; simp [b₀, x, Pi.le_def]
      exact (integral_indicator_one
        ((measurableSet_Iic_pi b₀).preimage (measurable_pi_apply i))).trans
        ((congrArg P.real hset_eq).trans ((hx0.measureReal_eq measurableSet_Iic).trans
          (measureReal_Iic_uniformMeasure_zero_one_of_mem_Icc ⟨by norm_num, by norm_num⟩)))
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have hsub_le :
      (∫ ω : Ω, (∑ i : Fin (2 * n), (Set.Iic b₀).indicator (fun _ ↦ (1 : ℝ)) (x i ω)) ∂P) -
        (∫ ω : Ω, (∑ i : Fin (2 * n), if keep ω i then (0 : ℝ) else 1) ∂P) ≤
      ∫ ω : Ω, thinnedMaxSignDiscrepancy (keep ω) (fun i ↦ x i ω) (fun i ↦ ε i ω) ∂P := by
    rw [← integral_sub hsum₁_int hsum₂_int]
    exact integral_mono (hsum₁_int.sub hsum₂_int) hth_int hpt
  linarith

/-- **Joint intended-domain non-vacuity witness in dimension `d = 2`.** For the mixed
atomic-Gaussian measure `μ = (1 / 2) • δ_0 + (1 / 2) • N(0, 1)^⊗2` on `Fin 2 → ℝ`, `μ` has an atom
at `0`, strictly increasing marginal CDFs, and uniform `[0, 1]` pushforward marginals, and the
product space jointly satisfies all sample-law, Rademacher-law, and independence hypotheses. -/
theorem exists_nontrivial_uniformReduction_witness :
    ∃ (μ : Measure (Fin 2 → ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure P ∧
      μ {0} ≠ 0 ∧
      (∀ r : Fin 2, StrictMono (cdf (μ.map fun z ↦ z r))) ∧
      (∀ r : Fin 2, HasLaw (fun z : Fin 2 → ℝ ↦ z r)
        (TauCeti.Probability.uniformMeasure 0 1) (uniformMarginalPushforward μ)) ∧
      ∃ (x : Fin 2 → Ω → Fin 2 → ℝ) (ε : Fin 2 → Ω → ℝ),
        (∀ i : Fin 2, HasLaw (x i) μ P) ∧
        iIndepFun x P ∧
        (∀ i : Fin 2, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) ∧
        iIndepFun ε P ∧
        IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P := by
  let μ : Measure (Fin 2 → ℝ) := gaussianMixturePerturb (Measure.dirac 0) (1 / 2)
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gaussianMixturePerturb (Measure.dirac 0) (by norm_num) (by norm_num)
  have hatom : μ {0} ≠ 0 := by
    rw [show μ = gaussianMixturePerturb (Measure.dirac 0) (1 / 2) from rfl,
      gaussianMixturePerturb_def, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton 0)]
    intro hzero
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 0 := by simpa using (add_eq_zero.mp hzero).1
    norm_num at hhalf
  let Ω : Type := (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ℝ)
  let P : Measure Ω :=
    (Measure.pi fun _ : Fin 2 ↦ μ).prod
      (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
  let x : Fin 2 → Ω → Fin 2 → ℝ := fun i ω ↦ ω.1 i
  let ε : Fin 2 → Ω → ℝ := fun i ω ↦ ω.2 i
  have hx_law : ∀ i : Fin 2, HasLaw (x i) μ P := fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).fun_comp_hasLaw measurePreserving_fst.hasLaw
  have hε_law : ∀ i : Fin 2, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P := fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i
      ).fun_comp_hasLaw measurePreserving_snd.hasLaw
  exact ⟨μ, Ω, inferInstance, P, hμ_prob, inferInstance, hatom,
    strictMono_cdf_marginal_gaussianMixturePerturb (Measure.dirac 0) (by norm_num) (by norm_num),
    hasLaw_marginal_uniformMarginalPushforward μ, x, ε, hx_law,
    (iIndepFun_iff_hasLaw_pi_pi hx_law).mpr measurePreserving_fst.hasLaw, hε_law,
    (iIndepFun_iff_hasLaw_pi_pi hε_law).mpr measurePreserving_snd.hasLaw,
    indepFun_prod measurable_id measurable_id⟩

end Papers.arxiv_2506_20932
