module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_23343.Parameters

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2511_23343.ApproxMethod
import Papers.arxiv_2511_23343.BaseCollar
import Papers.arxiv_2511_23343.BaseStepWeight
import Papers.arxiv_2511_23343.BaseWeight
import Papers.arxiv_2511_23343.LocalLemma
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# Base Step Construction (`arXiv:2511.23343v1`, Section 4.2)

Formalizes the Section 4.2 base-step (`k = 1`) entire map `f₁` in the proof of Theorem 4.3
of Adi Glücksam and Leticia Pardo-Simón, *"Simply Connected Wandering Domains of Small Order
Entire Functions"* (`arXiv:2511.23343v1`), proved under standard Lean axioms (see `BaseCollar`,
`BaseWeight`, and `BaseStepWeight` for weights, local map, and Section 4.2 formalization notes).

## Main declarations

* `exists_base_step_function`: constructs the entire base map `f₁ : ℂ → ℂ` via
  `dbar_approx_method_ereal` from `exists_repaired_base_weight` and `exists_base_local_map`,
  satisfying `1 / τ₂²` accuracy for `f₁` on `closure U₁` and `f₁^[2]` on `closure U₂`, derivative
  closeness `Real.log (τ 1) ^ 2 / (4 * τ 1)` near `f₁(closure U₂)`, `(S_b)` growth
  `‖f₁ z‖ ^ 2 * exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ₁ ^ 6`, attracting disc trapping on
  `closedBall (-τ₁) 1`, and `boundaryNet U τ 1` mapping into `ball (-τ₁) (1 / 2)`.

## Source correspondence

Formalizes Section 4.2 (Proof of Theorem 4.3 for `k = 1`, lines 741–965) of
`arXiv:2511.23343v1` together with the `k = 1` local attracting-net mechanism needed at `k = 1`
for `(S_c)–(S_e)` and `(S_b)`. See `BaseWeight.lean` and `README.md` for formalization notes on
Proposition 4.4 and the Section 4.2 growth estimate.
-/

public section

namespace Papers.arxiv_2511_23343

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian Real

/-! ### 3. Base Cutoff, `L²` Bound, and Main Base Step Theorem (`exists_base_step_function`) -/

private noncomputable def baseCutoffConst : ℝ := Classical.choose exists_smooth_cutoff_separated

private lemma baseCutoffConst_pos : 0 < baseCutoffConst :=
  (Classical.choose_spec exists_smooth_cutoff_separated).1

private noncomputable def baseUhol (U : Set ℂ) (τ : ℕ → ℝ) : Set ℂ :=
  collarDomain U τ 0 ∪ Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1) ∪
    Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1)

private noncomputable def baseSann (c : ℂ) (τ₁ : ℝ) : Set ℂ :=
  Metric.ball c ((10 / 36 : ℝ) * τ₁) \ Metric.closedBall c (τ₁ / 4)

private noncomputable def baseModelMap (U : Set ℂ) (τ : ℕ → ℝ) (g₁ : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ collarDomain U τ 0 then riemannMapInv U z + (τ 1 : ℂ)
    else if z ∈ Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1) then
      (midRadius τ 1 : ℂ) * g₁ ((z - (τ 1 : ℂ)) / (midRadius τ 1 : ℂ))
    else if z ∈ Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1) then -(τ 1 : ℂ)
    else 0

private lemma baseModelMap_collar {U : Set ℂ} {τ : ℕ → ℝ} {g₁ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ collarDomain U τ 0) :
    baseModelMap U τ g₁ z = riemannMapInv U z + (τ 1 : ℂ) := by
  classical
  dsimp [baseModelMap]; split_ifs; rfl

private lemma baseModelMap_pos_ball {U : Set ℂ} {τ : ℕ → ℝ} {g₁ : ℂ → ℂ} {z : ℂ}
    (hnot0 : z ∉ collarDomain U τ 0)
    (hz : z ∈ Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1)) :
    baseModelMap U τ g₁ z =
      (midRadius τ 1 : ℂ) * g₁ ((z - (τ 1 : ℂ)) / (midRadius τ 1 : ℂ)) := by
  classical
  dsimp [baseModelMap]; split_ifs; rfl

private lemma baseModelMap_neg_ball {U : Set ℂ} {τ : ℕ → ℝ} {g₁ : ℂ → ℂ} {z : ℂ}
    (hnot0 : z ∉ collarDomain U τ 0)
    (hnotp : z ∉ Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1))
    (hz : z ∈ Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1)) :
    baseModelMap U τ g₁ z = -(τ 1 : ℂ) := by
  classical
  dsimp [baseModelMap]; split_ifs; rfl

private lemma baseModelMap_zero {U : Set ℂ} {τ : ℕ → ℝ} {g₁ : ℂ → ℂ} {z : ℂ}
    (hz : z ∉ baseUhol U τ) : baseModelMap U τ g₁ z = 0 := by
  classical
  simp only [baseUhol, Set.mem_union, not_or] at hz
  dsimp [baseModelMap]; split_ifs with h0 h1 h2
  · exact absurd h0 hz.1.1
  · exact absurd h1 hz.1.2
  · exact absurd h2 hz.2
  · rfl

private lemma exists_base_cutoff {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ_ext : collarRadius τ 0 < riemannExtRadius U) (hA_lt : domainOuterRadius U τ < τ 1 / 4) :
    ∃ χ₁ : ℂ → ℝ, ContDiff ℝ 1 χ₁ ∧ (∀ z : ℂ, χ₁ z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ z ∈ closure (midCollarDomain U τ 0), χ₁ z = 1) ∧
      (∀ z ∈ Metric.closedBall (τ 1 : ℂ) (τ 1 / 4), χ₁ z = 1) ∧
      (∀ z ∈ Metric.closedBall (-(τ 1 : ℂ)) (τ 1 / 4), χ₁ z = 1) ∧
      (∀ z : ℂ, z ∉ baseUhol U τ → χ₁ z = 0) ∧
      tsupport (fderiv ℝ χ₁) ⊆ (collarDomain U τ 0 \ closure (midCollarDomain U τ 0)) ∪
        baseSann (τ 1 : ℂ) (τ 1) ∪ baseSann (-(τ 1 : ℂ)) (τ 1) ∧
      (∀ z : ℂ, ‖fderiv ℝ χ₁ z‖ ≤
        max 36 (8 * domainLipConst U) * baseCutoffConst * Real.log (Real.log (τ 1))) := by
  have hτ1_gt1 := one_lt_tau hτ le_rfl; have hτ1_pos : 0 < τ 1 := by linarith
  have hC_pos : 0 < domainLipConst U := by linarith [two_le_domainLipConst hU]
  let V₁ := midCollarDomain U τ 0; let U₀ := collarDomain U τ 0
  have hV₁_cl : closure V₁ = riemannMapExt U '' Metric.closedBall (0 : ℂ) (midRadius τ 0) :=
    closure_midCollarDomain hU hτ hρ_ext 0
  let r_b0 := (midRadius τ 0 + (1 + collarRadius τ 0)) / 2
  have hrb0_gt : midRadius τ 0 < r_b0 := by dsimp [r_b0]; linarith [(midRadius_bounds hτ 0).2]
  let ε : ℝ := min (τ 1 / 36) ((1 + collarRadius τ 0 - midRadius τ 0) / (2 * domainLipConst U))
  have hε_pos : 0 < ε := lt_min (by positivity)
    (div_pos (sub_pos.mpr (midRadius_bounds hτ 0).2) (by positivity))
  let Ωseq : ℕ → Set ℂ := fun n ↦ match n with
    | 0 => closure V₁
    | 1 => Metric.closedBall (τ 1 : ℂ) (τ 1 / 4)
    | 2 => Metric.closedBall (-(τ 1 : ℂ)) (τ 1 / 4)
    | _ => ∅
  have hV₁_ball : closure V₁ ⊆ Metric.ball (0 : ℂ) (domainOuterRadius U τ) :=
    (closure_mono (midCollarDomain_subset_collarDomain hτ 0)).trans
      (closure_collarDomain_zero_subset_ball_domainOuterRadius hU hτ hρ_ext)
  have hsep : ∀ i j : ℕ, i ≠ j → ∀ z ∈ Ωseq i, ∀ w ∈ Ωseq j, 4 * ε ≤ dist z w := by
    have h4ε : 4 * ε ≤ τ 1 / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
      (by linarith)
    have h0b : ∀ c : ℂ, ‖c‖ = τ 1 → ∀ z ∈ closure V₁, ∀ w ∈ Metric.closedBall c (τ 1 / 4),
        τ 1 / 2 ≤ dist z w := fun c hc z hz w hw ↦ by
      have hz_n : ‖z‖ < τ 1 / 4 := (mem_ball_zero_iff.mp (hV₁_ball hz)).trans hA_lt
      have hw_n : 3 * τ 1 / 4 ≤ ‖w‖ := by
        have h := norm_sub_norm_le c w; rw [norm_sub_rev, hc] at h
        linarith [h, mem_closedBall_iff_norm.mp hw]
      have hd := norm_sub_norm_le w z; rw [← dist_eq_norm, dist_comm] at hd; linarith
    have h12 : ∀ z ∈ Metric.closedBall (τ 1 : ℂ) (τ 1 / 4),
        ∀ w ∈ Metric.closedBall (-(τ 1 : ℂ)) (τ 1 / 4), τ 1 / 2 ≤ dist z w := fun z hz w hw ↦ by
      have htri := (dist_triangle (τ 1 : ℂ) z (-(τ 1 : ℂ))).trans
        (add_le_add le_rfl (dist_triangle z w (-(τ 1 : ℂ))))
      rw [dist_comm (τ 1 : ℂ) z, dist_eq_norm (τ 1 : ℂ) (-(τ 1 : ℂ)),
        show (τ 1 : ℂ) - -(τ 1 : ℂ) = ((2 * τ 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
      linarith [mem_closedBall.mp hz, mem_closedBall.mp hw]
    intro i j hij z hz w hw
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
      simp only [Ωseq] at hz hw
    · exact absurd rfl hij
    · exact h4ε.trans (h0b _ (by simp [Complex.norm_real,
        Real.norm_of_nonneg hτ1_pos.le]) z hz w hw)
    · exact h4ε.trans (h0b _ (by simp [Complex.norm_real,
        Real.norm_of_nonneg hτ1_pos.le]) z hz w hw)
    · simp at hw
    · exact h4ε.trans (dist_comm z w ▸ h0b _ (by simp [Complex.norm_real,
        Real.norm_of_nonneg hτ1_pos.le]) w hw z hz)
    · exact absurd rfl hij
    · exact h4ε.trans (h12 z hz w hw)
    · simp at hw
    · exact h4ε.trans (dist_comm z w ▸ h0b _ (by simp [Complex.norm_real,
        Real.norm_of_nonneg hτ1_pos.le]) w hw z hz)
    · exact h4ε.trans (dist_comm z w ▸ h12 w hw z hz)
    · exact absurd rfl hij
    all_goals simp at hz hw
  obtain ⟨χ₁, hχ_inf, hχ_mem, hχ1, hχ0, hχ_supp, hχ_grad⟩ :=
    (Classical.choose_spec exists_smooth_cutoff_separated).2 Ωseq ε hε_pos hsep
  have hthick0 : Metric.thickening ε (Ωseq 0) ⊆ U₀ := by
    have hε_le : ε ≤ (r_b0 - midRadius τ 0) / domainLipConst U :=
      (min_le_right _ _).trans_eq (by dsimp [r_b0]; ring)
    have hsub : Metric.thickening ε (closure V₁) ⊆
        riemannMapExt U '' Metric.ball (0 : ℂ) r_b0 := by
      refine (Metric.thickening_mono hε_le (closure V₁)).trans ?_
      rw [hV₁_cl]
      exact thickening_image_closedBall_subset hU
        (by linarith [(midRadius_bounds hτ 0).1, collarRadius_pos hτ 1]) hrb0_gt
        (by dsimp [r_b0]; linarith [(midRadius_bounds hτ 0).1, (midRadius_bounds hτ 0).2, hρ_ext])
    exact hsub.trans (by
      rw [show U₀ = riemannMapExt U '' Metric.ball (0 : ℂ) (1 + collarRadius τ 0) from
        collarDomain_apply U τ 0]
      exact image_mono (ball_subset_ball (by dsimp [r_b0]; linarith [(midRadius_bounds hτ 0).2])))
  have hthick_c : ∀ c : ℂ, Metric.thickening ε (Metric.closedBall c (τ 1 / 4)) ⊆
      Metric.ball c ((10 / 36 : ℝ) * τ 1) := fun c z hz ↦ by
    obtain ⟨w, hw, hdw⟩ := Metric.mem_thickening_iff.mp hz; rw [mem_ball]
    linarith [dist_triangle z w c, mem_closedBall.mp hw, show dist z w < τ 1 / 36 from
      hdw.trans_le (min_le_left _ _)]
  have hsub_u : (⋃ n : ℕ, Metric.thickening ε (Ωseq n)) ⊆ baseUhol U τ := by
    rintro z ⟨_, ⟨n, rfl⟩, hn⟩; rcases n with _ | _ | _ | n
    · exact Or.inl (Or.inl (hthick0 hn))
    · exact Or.inl (Or.inr (hthick_c _ hn))
    · exact Or.inr (hthick_c _ hn)
    · simp [Ωseq] at hn
  have hsub_diff : (⋃ n : ℕ, Metric.thickening ε (Ωseq n) \ Ωseq n) ⊆
      (U₀ \ closure V₁) ∪ baseSann (τ 1 : ℂ) (τ 1) ∪ baseSann (-(τ 1 : ℂ)) (τ 1) := by
    rintro z ⟨_, ⟨n, rfl⟩, hn1, hn2⟩; rcases n with _ | _ | _ | n
    · exact Or.inl (Or.inl ⟨hthick0 hn1, hn2⟩)
    · exact Or.inl (Or.inr ⟨hthick_c _ hn1, hn2⟩)
    · exact Or.inr ⟨hthick_c _ hn1, hn2⟩
    · simp [Ωseq] at hn1
  have hL1 : 1 < Real.log (Real.log (τ 1)) := one_lt_log_log_tau hτ le_rfl
  have hε_lb : 1 / (max 36 (8 * domainLipConst U) * Real.log (Real.log (τ 1))) ≤ ε := by
    have hρ0_eq : collarRadius τ 0 = 1 / Real.log (Real.log (τ 1)) := collarRadius_apply τ 0
    have hdiff : collarRadius τ 0 / 4 ≤ 1 + collarRadius τ 0 - midRadius τ 0 := by
      rw [midRadius_apply]; linarith [collarRadius_succ_le_half hτ 0]
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (1 : ℝ) ≤ τ 1 * Real.log (Real.log (τ 1)) := by nlinarith only [hτ1_gt1, hL1]
      have h2 : (36 : ℝ) ≤ max 36 (8 * domainLipConst U) := le_max_left _ _
      nlinarith only [h1, h2]
    · have h1 : 1 / (max 36 (8 * domainLipConst U) * Real.log (Real.log (τ 1))) ≤
          collarRadius τ 0 / (8 * domainLipConst U) := by
        rw [hρ0_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : 8 * domainLipConst U ≤ max 36 (8 * domainLipConst U) := le_max_right _ _
        nlinarith only [h2, hL1]
      exact h1.trans (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hdiff, hC_pos])
  refine ⟨χ₁, hχ_inf.of_le (by simp), hχ_mem, fun z hz ↦ hχ1 0 z hz, fun z hz ↦ hχ1 1 z hz,
    fun z hz ↦ hχ1 2 z hz, fun z hz ↦ hχ0 z fun hm ↦ hz (hsub_u hm), hχ_supp.trans hsub_diff,
    fun z ↦ (hχ_grad z).trans ?_⟩
  have hdiv := div_le_div_of_nonneg_left baseCutoffConst_pos.le (by positivity) hε_lb
  rw [div_div_eq_mul_div, div_one] at hdiv
  exact hdiv.trans_eq (by ring)

private lemma exists_base_f1_of_ingredients {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {A_max : ℝ} (hA_max_ge1 : 1 ≤ A_max)
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (h30 : 30 < τ 1)
    (hA_max_le : domainOuterRadius U τ ≤ A_max) (hA_lt_quarter : domainOuterRadius U τ < τ 1 / 4)
    (hρ_ext : collarRadius τ 0 < riemannExtRadius U)
    (hC_int : 128 * (max 36 (8 * domainLipConst U) * baseCutoffConst) ^ 2 < τ 1)
    (hA_α : (6 * (1 + A_max ^ 2) ^ (α / 2) + 1) ^ (1 / α) < τ 1)
    {u₁ : ℂ → EReal} (hu_psh : Complex.IsPlurisubharmonicOn u₁ Set.univ)
    (hu_out : ∀ z : ℂ, τ 1 / 2 ≤ ‖z‖ →
      z ∉ Metric.ball (-(τ 1 : ℂ)) (τ 1 / 4) ∪ Metric.ball (τ 1 : ℂ) (τ 1 / 4) →
      u₁ z = ((baseSmoothWeight α z -
        baseSmoothWeight α (domainOuterRadius U τ : ℂ) : ℝ) : EReal))
    (hu_pos : ∀ z ∈ closure (collarDomain U τ 0) \ midCollarDomain U τ 0,
      (0 : EReal) < u₁ z ∧ u₁ z < ⊤)
    {g₁ : ℂ → ℂ} (hg₁_diff : Differentiable ℂ g₁)
    (hgiii : Complex.maxModulus g₁ (τ 1 / 3) < Real.exp (Real.log (τ 2) ^ 7) / midRadius τ 1)
    {χ₁ : ℂ → ℝ} (hχ_c1 : ContDiff ℝ 1 χ₁) (hχ_mem : ∀ z : ℂ, χ₁ z ∈ Set.Icc (0 : ℝ) 1)
    (hχ_zero : ∀ z : ℂ, z ∉ baseUhol U τ → χ₁ z = 0)
    (hχ_supp : tsupport (fderiv ℝ χ₁) ⊆ (collarDomain U τ 0 \ closure (midCollarDomain U τ 0)) ∪
      baseSann (τ 1 : ℂ) (τ 1) ∪ baseSann (-(τ 1 : ℂ)) (τ 1))
    (hχ_grad : ∀ z : ℂ, ‖fderiv ℝ χ₁ z‖ ≤
      max 36 (8 * domainLipConst U) * baseCutoffConst * Real.log (Real.log (τ 1)))
    (hU₀_ball_q : ∀ z ∈ collarDomain U τ 0, ‖z‖ < τ 1 / 4)
    (hdisj_U0p : Disjoint (collarDomain U τ 0) (Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1)))
    (hdisj_U0m : Disjoint (collarDomain U τ 0) (Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1)))
    (hdisj_pm : Disjoint (Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1))
      (Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1))) :
    ∃ f₁ : ℂ → ℂ, Differentiable ℂ f₁ ∧
      (∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ max 1 (‖z‖ / 3) → (∀ w ∈ Metric.ball z r, χ₁ w = 1) →
        ∀ M_u : ℝ, 0 ≤ M_u →
        (∀ w ∈ Metric.ball z r, u₁ w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u₁ w).toReal) ≤ M_u) →
        ‖f₁ z - baseModelMap U τ g₁ z‖ ≤ (2 + 2 * ‖z‖ ^ 2) / r * τ 1 ^ 3 * M_u) ∧
      (∀ z : ℂ, ∀ M_h M_u : ℝ, 0 ≤ M_u →
        (∀ w ∈ Metric.ball z 1, ‖baseModelMap U τ g₁ w‖ ≤ M_h) →
        (∀ w ∈ Metric.ball z 1, u₁ w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u₁ w).toReal) ≤ M_u) →
        ‖f₁ z‖ ≤ M_h + (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ 1 ^ 3 * M_u) := by
  have hτ1_gt1 := one_lt_tau hτ le_rfl; have hτ1_pos : 0 < τ 1 := by linarith
  have hτ2_gt1 := one_lt_tau hτ (by omega : 1 ≤ 2); have hτ2_pos : 0 < τ 2 := by linarith
  let C_cut : ℝ := max 36 (8 * domainLipConst U) * baseCutoffConst
  let U₀ := collarDomain U τ 0; let V₁ := midCollarDomain U τ 0
  let r₁ := midRadius τ 1
  have hr1_gt1 : 1 < r₁ := by
    dsimp [r₁]; linarith [(midRadius_bounds hτ 1).1, collarRadius_pos hτ 2]
  have hr1_pos : 0 < r₁ := by linarith
  let h₁ := baseModelMap U τ g₁
  have hU₀_open := isOpen_collarDomain hU hτ hρ_ext 0
  have hUhol_open : IsOpen (baseUhol U τ) := (hU₀_open.union isOpen_ball).union isOpen_ball
  have hh₁_hol : DifferentiableOn ℂ h₁ (baseUhol U τ) := by
    have hU₀_sub : U₀ ⊆ riemannMapExt U '' Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) := by
      dsimp [U₀]; rw [collarDomain_apply]
      exact image_mono (ball_subset_ball (by linarith [riemannExtRadius_pos hU]))
    have hd0 : DifferentiableOn ℂ h₁ U₀ :=
      (((differentiableOn_riemannMapInv hU).mono hU₀_sub).add (differentiableOn_const _)).congr
        fun z hz ↦ baseModelMap_collar hz
    have hd1 : DifferentiableOn ℂ h₁ (Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1)) :=
      (((hg₁_diff.comp ((differentiable_id.sub_const _).div_const _)).const_mul
        _).differentiableOn).congr fun z hz ↦
        baseModelMap_pos_ball (hdisj_U0p.notMem_of_mem_right hz) hz
    have hd2 : DifferentiableOn ℂ h₁ (Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1)) :=
      (differentiableOn_const _).congr fun z hz ↦
        baseModelMap_neg_ball (hdisj_U0m.notMem_of_mem_right hz)
          (hdisj_pm.notMem_of_mem_right hz) hz
    exact (hd0.union_of_isOpen hd1 hU₀_open isOpen_ball).union_of_isOpen hd2
      (hU₀_open.union isOpen_ball) isOpen_ball
  let S_supp := (U₀ \ closure V₁) ∪ baseSann (τ 1 : ℂ) (τ 1) ∪ baseSann (-(τ 1 : ℂ)) (τ 1)
  have hS_sub_Uhol : S_supp ⊆ baseUhol U τ := by
    rintro z ((hz | hz) | hz)
    · exact Or.inl (Or.inl hz.1)
    · exact Or.inl (Or.inr hz.1)
    · exact Or.inr hz.1
  let dbarH : ℂ → ℂ := fun z ↦ TauCeti.conjWirtingerDeriv (fun w ↦ (χ₁ w : ℂ)) z 1 * h₁ z
  have hdbar_zero_out : ∀ z : ℂ, z ∉ S_supp → dbarH z = 0 := fun z hz ↦ by
    have hf0 := (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hz (hχ_supp hm)).self_of_nhds
    have h0 := norm_conjWirtingerDeriv_ofReal_le_norm_fderiv χ₁ z
    rw [hf0, Pi.zero_apply, norm_zero] at h0; simp [dbarH, norm_le_zero_iff.mp h0]
  have hg_bot : ∀ᵐ z ∂volume, u₁ z = ⊥ → dbarH z = 0 := Filter.Eventually.of_forall fun z hb ↦ by
    by_cases hz : z ∈ S_supp
    · exfalso; rcases hz with (hz | hz) | hz
      · exact absurd (hb ▸ (hu_pos z ⟨subset_closure hz.1, fun hm ↦
          hz.2 (subset_closure hm)⟩).1) (not_lt_of_ge bot_le)
      · have hnot0 : τ 1 / 2 ≤ ‖z‖ := by
          have h := norm_sub_norm_le (τ 1 : ℂ) z
          rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h
          linarith [mem_ball_iff_norm.mp hz.1]
        have hnotpm : z ∉ Metric.ball (-(τ 1 : ℂ)) (τ 1 / 4) ∪ Metric.ball (τ 1 : ℂ) (τ 1 / 4) := by
          rintro (h | h)
          · have htri := norm_add_le ((τ 1 : ℂ) - z) (z - -(τ 1 : ℂ))
            rw [sub_add_sub_cancel, norm_sub_rev (τ 1 : ℂ) z, show (τ 1 : ℂ) - -(τ 1 : ℂ) =
              ((2 * τ 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Real.norm_of_nonneg (by linarith)] at htri
            linarith [mem_ball_iff_norm.mp hz.1, mem_ball_iff_norm.mp h]
          · exact hz.2 (ball_subset_closedBall h)
        rw [hu_out z hnot0 hnotpm] at hb; exact EReal.coe_ne_bot _ hb
      · have hnot0 : τ 1 / 2 ≤ ‖z‖ := by
          have h := norm_sub_norm_le (-(τ 1 : ℂ)) z
          rw [norm_sub_rev, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h
          linarith [mem_ball_iff_norm.mp hz.1]
        have hnotpm : z ∉ Metric.ball (-(τ 1 : ℂ)) (τ 1 / 4) ∪ Metric.ball (τ 1 : ℂ) (τ 1 / 4) := by
          rintro (h | h)
          · exact hz.2 (ball_subset_closedBall h)
          · have htri := norm_add_le (z - (τ 1 : ℂ)) (-(τ 1 : ℂ) - z)
            rw [show (z - (τ 1 : ℂ)) + (-(τ 1 : ℂ) - z) = ((-(2 * τ 1) : ℝ) : ℂ) by
              push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg,
              abs_of_pos (by linarith), norm_sub_rev (-(τ 1 : ℂ)) z] at htri
            linarith [mem_ball_iff_norm.mp hz.1, mem_ball_iff_norm.mp h]
        rw [hu_out z hnot0 hnotpm] at hb; exact EReal.coe_ne_bot _ hb
    · exact hdbar_zero_out z hz
  have hfun_meas : AEStronglyMeasurable
      (fun z : ℂ ↦ ‖dbarH z‖ ^ 2 * Real.exp (-(u₁ z).toReal)) volume := by
    have hdbar_cont :
        Continuous fun z : ℂ ↦ TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (χ₁ w : ℂ)) z 1 :=
      continuous_iff_continuousAt.mpr fun z ↦ ((Complex.ofRealCLM.contDiff.comp
        hχ_c1).contDiffAt.conjWirtingerDeriv_apply (m := 0) (by norm_num) 1).continuousAt
    have hdbarH_meas : AEStronglyMeasurable dbarH volume := by
      have hind : dbarH = (baseUhol U τ).indicator dbarH := by
        ext z; by_cases hz : z ∈ baseUhol U τ
        · simp [indicator_of_mem hz]
        · rw [indicator_of_notMem hz, hdbar_zero_out z fun hm ↦ hz (hS_sub_Uhol hm)]
      rw [hind]; exact (aestronglyMeasurable_indicator_iff hUhol_open.measurableSet).mpr
        ((hdbar_cont.continuousOn.mul hh₁_hol.continuousOn).aestronglyMeasurable
          hUhol_open.measurableSet)
    have hu_meas : Measurable (fun z : ℂ ↦ (u₁ z).toReal) :=
      (upperSemicontinuousOn_univ_iff.1 hu_psh.upperSemicontinuousOn).measurable.ereal_toReal
    exact (hdbarH_meas.norm.pow 2).mul
      (Real.continuous_exp.measurable.comp hu_meas.neg).aestronglyMeasurable
  let M_int : ℝ := (C_cut * Real.log (Real.log (τ 1))) ^ 2 * (4 * τ 1 ^ 2)
  have hpointwise : ∀ z : ℂ, ‖dbarH z‖ ^ 2 * Real.exp (-(u₁ z).toReal) ≤
      (Metric.ball (0 : ℂ) (2 * τ 1)).indicator (fun _ ↦ M_int) z := fun z ↦ by
    by_cases hz : z ∈ S_supp
    · have hz_ball2 : z ∈ Metric.ball (0 : ℂ) (2 * τ 1) := by
        rw [mem_ball_zero_iff]; rcases hz with (hz | hz) | hz
        · exact (hU₀_ball_q z hz.1).trans (by linarith)
        · have := norm_le_norm_add_norm_sub' z (τ 1 : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at this
          linarith [mem_ball_iff_norm.mp hz.1]
        · have := norm_le_norm_add_norm_sub' z (-(τ 1 : ℂ))
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at this
          linarith [mem_ball_iff_norm.mp hz.1]
      rw [indicator_of_mem hz_ball2]
      have hh_term : ‖h₁ z‖ ^ 2 * Real.exp (-(u₁ z).toReal) ≤ 4 * τ 1 ^ 2 := by
        rcases hz with (hz | hz) | hz
        · have hu_gt0 := hu_pos z ⟨subset_closure hz.1, fun hm ↦ hz.2 (subset_closure hm)⟩
          have hu_nn : 0 ≤ (u₁ z).toReal := EReal.toReal_nonneg hu_gt0.1.le
          have hexp_le : Real.exp (-(u₁ z).toReal) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hinv_le : ‖riemannMapInv U z‖ ≤ 1 + collarRadius τ 0 := by
            have hz0 : z ∈ collarDomain U τ 0 := hz.1
            rw [collarDomain_apply] at hz0; obtain ⟨ξ, hξ, rfl⟩ := hz0
            rw [riemannMapInv_leftInv hU (ball_subset_ball
              (by linarith [riemannExtRadius_pos hU]) hξ)]
            exact (mem_ball_zero_iff.mp hξ).le
          have hh_norm : ‖h₁ z‖ ≤ 2 * τ 1 := by
            rw [show h₁ z = riemannMapInv U z + (τ 1 : ℂ) from baseModelMap_collar hz.1]
            calc ‖riemannMapInv U z + (τ 1 : ℂ)‖ ≤ ‖riemannMapInv U z‖ + ‖(τ 1 : ℂ)‖ :=
                  norm_add_le _ _
              _ ≤ (1 + collarRadius τ 0) + τ 1 := by
                  rw [Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le]; linarith
              _ ≤ 2 * τ 1 := by linarith [collarRadius_lt_one hτ 0, h30]
          calc ‖h₁ z‖ ^ 2 * Real.exp (-(u₁ z).toReal) ≤ (2 * τ 1) ^ 2 * 1 :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hh_norm 2) hexp_le
                  (Real.exp_pos _).le (by positivity)
            _ = 4 * τ 1 ^ 2 := by ring
        · have hnot0 : τ 1 / 2 ≤ ‖z‖ := by
            have h := norm_sub_norm_le (τ 1 : ℂ) z
            rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h
            linarith [mem_ball_iff_norm.mp hz.1]
          have hnotpm : z ∉
              Metric.ball (-(τ 1 : ℂ)) (τ 1 / 4) ∪ Metric.ball (τ 1 : ℂ) (τ 1 / 4) := by
            rintro (h | h)
            · have htri := norm_add_le ((τ 1 : ℂ) - z) (z - -(τ 1 : ℂ))
              rw [sub_add_sub_cancel, norm_sub_rev (τ 1 : ℂ) z, show (τ 1 : ℂ) - -(τ 1 : ℂ) =
                ((2 * τ 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
                Real.norm_of_nonneg (by linarith)] at htri
              linarith [mem_ball_iff_norm.mp hz.1, mem_ball_iff_norm.mp h]
            · exact hz.2 (ball_subset_closedBall h)
          have hzn_ge : (2 / 3 : ℝ) * τ 1 ≤ ‖z‖ := by
            have h := norm_sub_norm_le (τ 1 : ℂ) z
            rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h
            linarith [mem_ball_iff_norm.mp hz.1]
          have hu_lb : (1 / 2 : ℝ) * τ 1 ^ α ≤ baseSmoothWeight α z -
              baseSmoothWeight α (domainOuterRadius U τ : ℂ) := by
            have h23 : (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) ^ α := by
              simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num)
                (by norm_num : (2 / 3 : ℝ) ≤ 1) hα.2.le
            have hmain : (2 / 3 : ℝ) * τ 1 ^ α ≤ baseSmoothWeight α z := by
              rw [baseSmoothWeight_apply]
              have h1 := Real.rpow_le_rpow (by positivity) hzn_ge hα.1.le
              have h2 : ‖z‖ ^ α ≤ (1 + ‖z‖ ^ 2) ^ (α / 2) := by
                rw [show ‖z‖ ^ α = (‖z‖ ^ 2) ^ (α / 2) by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
                  congr 1; push_cast; ring]
                exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (half_pos hα.1).le
              rw [Real.mul_rpow (by norm_num) hτ1_pos.le] at h1
              exact (mul_le_mul_of_nonneg_right h23 (by positivity)).trans (h1.trans h2)
            have hAU_lt :
                baseSmoothWeight α (domainOuterRadius U τ : ℂ) < (1 / 6 : ℝ) * τ 1 ^ α := by
              have hpow := Real.rpow_lt_rpow (by positivity) hA_α hα.1
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.1.ne',
                Real.rpow_one] at hpow
              have hA_nn : 0 ≤ domainOuterRadius U τ := by
                rw [domainOuterRadius_apply]; linarith [Metric.diam_nonneg (s := U₀)]
              have hle :
                  baseSmoothWeight α (domainOuterRadius U τ : ℂ) ≤ (1 + A_max ^ 2) ^ (α / 2) := by
                rw [baseSmoothWeight_apply, Complex.norm_real, Real.norm_of_nonneg hA_nn]
                exact Real.rpow_le_rpow (by positivity)
                  (by nlinarith only [hA_nn, hA_max_le]) (half_pos hα.1).le
              linarith only [hle, hpow]
            linarith only [hmain, hAU_lt]
          have hh_eq : h₁ z = (r₁ : ℂ) * g₁ ((z - (τ 1 : ℂ)) / (r₁ : ℂ)) :=
            baseModelMap_pos_ball (hdisj_U0p.notMem_of_mem_right hz.1) hz.1
          have harg : ‖(z - (τ 1 : ℂ)) / (r₁ : ℂ)‖ ≤ τ 1 / 3 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le]
            exact (div_le_self (norm_nonneg _) hr1_gt1.le).trans
              ((mem_ball_iff_norm.mp hz.1).le.trans (by linarith))
          have hgn := (Complex.norm_le_maxModulus_of_mem_closedBall hg₁_diff
            (mem_closedBall_zero_iff.mpr harg)).trans_lt hgiii
          have hhk_lt : ‖h₁ z‖ < Real.exp (Real.log (τ 2) ^ 7) := by
            rw [hh_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le]
            exact (mul_lt_mul_of_pos_left hgn hr1_pos).trans_eq (mul_div_cancel₀ _ hr1_pos.ne')
          have hsq_le : ‖h₁ z‖ ^ 2 ≤ Real.exp (2 * Real.log (τ 2) ^ 7) :=
            (pow_le_pow_left₀ (norm_nonneg _) hhk_lt.le 2).trans_eq
              (by rw [← Real.exp_nat_mul]; push_cast; ring)
          have h7_le : 2 * Real.log (τ 2) ^ 7 ≤ (1 / 2 : ℝ) * τ 1 ^ α := by
            have hlog_c1 : 11 * Real.log (τ 2) ≤ τ 1 ^ (α / 7) := by
              have h := Real.log_le_log (pow_pos hτ2_pos 11)
                (((isAdmissibleScaleSeq_iff α τ).1 hτ).2.2.1 1 le_rfl)
              rwa [Real.log_pow, Real.log_exp] at h
            have h7 := pow_le_pow_left₀ (Real.log_nonneg hτ2_gt1.le)
              ((le_div_iff₀ (by norm_num : (0 : ℝ) < 11)).mpr (by linarith)) 7
            rw [div_pow, ← Real.rpow_natCast (τ 1 ^ (α / 7)) 7, ← Real.rpow_mul hτ1_pos.le,
              show (α / 7) * ((7 : ℕ) : ℝ) = α by push_cast; ring] at h7
            have h211 : (2 : ℝ) / 11 ^ 7 ≤ 1 / 2 := by norm_num
            nlinarith only [h7, Real.rpow_pos_of_pos hτ1_pos α]
          rw [hu_out z hnot0 hnotpm, EReal.toReal_coe]
          calc ‖h₁ z‖ ^ 2 * Real.exp (-(baseSmoothWeight α z -
                baseSmoothWeight α (domainOuterRadius U τ : ℂ)))
              ≤ Real.exp (2 * Real.log (τ 2) ^ 7) * Real.exp (-((1 / 2 : ℝ) * τ 1 ^ α)) :=
                mul_le_mul hsq_le (Real.exp_le_exp.mpr (neg_le_neg hu_lb)) (Real.exp_pos _).le
                  (by positivity)
            _ = Real.exp (2 * Real.log (τ 2) ^ 7 - (1 / 2 : ℝ) * τ 1 ^ α) := by
                rw [← Real.exp_add, sub_eq_add_neg]
            _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [h7_le])
            _ ≤ 4 * τ 1 ^ 2 := by nlinarith only [h30]
        · have hnot0 : τ 1 / 2 ≤ ‖z‖ := by
            have h := norm_sub_norm_le (-(τ 1 : ℂ)) z
            rw [norm_sub_rev, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h
            linarith [mem_ball_iff_norm.mp hz.1]
          have hnotpm : z ∉
              Metric.ball (-(τ 1 : ℂ)) (τ 1 / 4) ∪ Metric.ball (τ 1 : ℂ) (τ 1 / 4) := by
            rintro (h | h)
            · exact hz.2 (ball_subset_closedBall h)
            · have htri := norm_add_le (z - (τ 1 : ℂ)) (-(τ 1 : ℂ) - z)
              rw [show (z - (τ 1 : ℂ)) + (-(τ 1 : ℂ) - z) = ((-(2 * τ 1) : ℝ) : ℂ) by
                push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg,
                abs_of_pos (by linarith), norm_sub_rev (-(τ 1 : ℂ)) z] at htri
              linarith [mem_ball_iff_norm.mp hz.1, mem_ball_iff_norm.mp h]
          have hh_eq : h₁ z = -(τ 1 : ℂ) :=
            baseModelMap_neg_ball (hdisj_U0m.notMem_of_mem_right hz.1)
              (hdisj_pm.notMem_of_mem_right hz.1) hz.1
          have hu_lb : 0 ≤ baseSmoothWeight α z -
              baseSmoothWeight α (domainOuterRadius U τ : ℂ) := by
            have hzn : domainOuterRadius U τ ≤ ‖z‖ := by
              linarith only [hA_lt_quarter, hnot0, hτ1_pos]
            have hA_nn : 0 ≤ domainOuterRadius U τ := by
              rw [domainOuterRadius_apply]; linarith [Metric.diam_nonneg (s := U₀)]
            rw [baseSmoothWeight_apply, baseSmoothWeight_apply, Complex.norm_real,
              Real.norm_of_nonneg hA_nn]
            exact sub_nonneg.mpr (Real.rpow_le_rpow (by positivity)
              (by nlinarith only [hA_nn, hzn]) (half_pos hα.1).le)
          rw [hu_out z hnot0 hnotpm, EReal.toReal_coe, hh_eq, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg hτ1_pos.le]
          exact (mul_le_of_le_one_right (sq_nonneg _)
            (Real.exp_le_one_iff.mpr (by linarith))).trans (by nlinarith [sq_nonneg (τ 1)])
      have hχ_bd := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_conjWirtingerDeriv_ofReal_le_norm_fderiv χ₁ z).trans (hχ_grad z)) 2
      calc ‖dbarH z‖ ^ 2 * Real.exp (-(u₁ z).toReal)
          = ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ₁ w : ℂ)) z 1‖ ^ 2 *
              (‖h₁ z‖ ^ 2 * Real.exp (-(u₁ z).toReal)) := by
              dsimp [dbarH]; rw [norm_mul, mul_pow]; ring
        _ ≤ (C_cut * Real.log (Real.log (τ 1))) ^ 2 * (4 * τ 1 ^ 2) :=
              mul_le_mul hχ_bd hh_term (by positivity) (by positivity)
    · rw [hdbar_zero_out z hz, norm_zero, zero_pow two_ne_zero, zero_mul]
      exact indicator_nonneg (fun _ _ ↦ by have := baseCutoffConst_pos; positivity) z
  have hind_int : Integrable ((Metric.ball (0 : ℂ) (2 * τ 1)).indicator fun _ ↦ M_int) volume :=
    (integrableOn_const (by rw [Complex.volume_ball]; finiteness)).integrable_indicator
      measurableSet_ball
  have hg_int : Integrable (fun z ↦ ‖dbarH z‖ ^ 2 * Real.exp (-(u₁ z).toReal)) volume :=
    hind_int.mono' hfun_meas (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpointwise z)
  have hg_bound : 2⁻¹ * ∫ z, ‖dbarH z‖ ^ 2 * Real.exp (-(u₁ z).toReal) ≤ (τ 1 ^ 3) ^ 2 := by
    have hint_le : ∫ z, ‖dbarH z‖ ^ 2 * Real.exp (-(u₁ z).toReal) ≤
        volume.real (Metric.ball (0 : ℂ) (2 * τ 1)) * M_int :=
      (integral_mono hg_int hind_int hpointwise).trans_eq
        (by rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul])
    have hvol : volume.real (Metric.ball (0 : ℂ) (2 * τ 1)) ≤ 16 * τ 1 ^ 2 := by
      rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.coe_toReal, NNReal.coe_real_pi, ENNReal.toReal_ofReal (by positivity)]
      nlinarith [Real.pi_lt_four, sq_nonneg (τ 1)]
    have hll_sq : Real.log (Real.log (τ 1)) ^ 2 ≤ 4 * τ 1 := by
      have h1 : Real.log (Real.log (τ 1)) ≤ Real.log (τ 1) :=
        Real.log_le_log (Real.log_pos hτ1_gt1)
          ((Real.log_le_sub_one_of_pos hτ1_pos).trans (by linarith))
      have h2 := (real_log_le_rpow_div hτ1_pos (by norm_num : (0 : ℝ) < 1 / 2)).trans_eq
        (by ring : τ 1 ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) = 2 * τ 1 ^ ((1 : ℝ) / 2))
      have hll_nn : 0 ≤ Real.log (Real.log (τ 1)) := by
        linarith only [one_lt_log_log_tau hτ le_rfl]
      have hsq := pow_le_pow_left₀ hll_nn (h1.trans h2) 2
      rwa [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hτ1_pos.le,
        show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    have hM_nn : 0 ≤ M_int := by have := baseCutoffConst_pos; positivity
    calc 2⁻¹ * ∫ z, ‖dbarH z‖ ^ 2 * Real.exp (-(u₁ z).toReal)
        ≤ 2⁻¹ * (16 * τ 1 ^ 2 * M_int) :=
          mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_right hvol hM_nn))
            (by norm_num)
      _ = 32 * C_cut ^ 2 * Real.log (Real.log (τ 1)) ^ 2 * τ 1 ^ 4 := by dsimp [M_int]; ring
      _ ≤ 32 * C_cut ^ 2 * (4 * τ 1) * τ 1 ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hll_sq (by positivity))
            (by positivity)
      _ = (128 * C_cut ^ 2) * τ 1 ^ 5 := by ring
      _ ≤ τ 1 * τ 1 ^ 5 := mul_le_mul_of_nonneg_right hC_int.le (by positivity)
      _ = (τ 1 ^ 3) ^ 2 := by ring
  exact dbar_approx_method_ereal hχ_c1 hχ_mem hUhol_open hχ_zero
    (hχ_supp.trans hS_sub_Uhol) hh₁_hol hu_psh (by positivity : (0 : ℝ) ≤ τ 1 ^ 3)
    hg_bot hg_int hg_bound

private lemma base_step_btau1_half {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α A_max : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1) {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (h30 : 30 < τ 1) (hρ_ext : collarRadius τ 0 < riemannExtRadius U)
    (hA_max_le : domainOuterRadius U τ ≤ A_max)
    {u₁ : ℂ → EReal}
    (hu_Vmid : ∀ z ∈ riemannMapExt U ''
        Metric.closedBall (0 : ℂ) ((1 + collarRadius τ 1 + gluedRTilde τ) / 2),
      u₁ z ≤ ((-(3 / 4 : ℝ) * τ 1 ^ (α / 2) : ℝ) : EReal))
    {χ₁ : ℂ → ℝ} (hχ_V1 : ∀ z ∈ closure (midCollarDomain U τ 0), χ₁ z = 1)
    {f₁ g₁ : ℂ → ℂ}
    (hA1 : ∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ max 1 (‖z‖ / 3) →
      (∀ w ∈ Metric.ball z r, χ₁ w = 1) → ∀ M_u : ℝ, 0 ≤ M_u →
      (∀ w ∈ Metric.ball z r, u₁ w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u₁ w).toReal) ≤ M_u) →
      ‖f₁ z - baseModelMap U τ g₁ z‖ ≤ (2 + 2 * ‖z‖ ^ 2) / r * τ 1 ^ 3 * M_u)
    (herr_U1 : (2 + 2 * A_max ^ 2) * (16 * domainLipConst U) * τ 1 ^ 4 *
      Real.exp (-(3 / 8 : ℝ) * τ 1 ^ (α / 2)) < 1 / (2 * τ 2 ^ 2)) :
    ∀ z ∈ closure (collarDomain U τ 1),
      ‖f₁ z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / (2 * τ 2 ^ 2) := fun z hz ↦ by
  have hτ1_gt1 := one_lt_tau hτ le_rfl; have hτ1_pos : 0 < τ 1 := by linarith
  let U₀ := collarDomain U τ 0; let V₁ := midCollarDomain U τ 0
  let M_u1 : ℝ := (2 + 2 * A_max ^ 2) * (16 * domainLipConst U)
  let r_mid := (1 + collarRadius τ 1 + gluedRTilde τ) / 2
  let r_ball := (r_mid - (1 + collarRadius τ 1)) / domainLipConst U
  have hr_tilde_lo : 1 + collarRadius τ 1 < gluedRTilde τ := by
    rw [gluedRTilde_apply]; linarith only [collarRadius_succ_le_half hτ 0, collarRadius_pos hτ 0]
  have hdiff_lb : collarRadius τ 0 / 16 ≤ r_mid - (1 + collarRadius τ 1) := by
    dsimp [r_mid]; rw [gluedRTilde_apply]; linarith only [collarRadius_succ_le_half hτ 0]
  have hL_ge2 := two_le_domainLipConst hU
  have hr_ball_pos : 0 < r_ball :=
    div_pos (by linarith only [hdiff_lb, collarRadius_pos hτ 0]) (by linarith only [hL_ge2])
  have hr_ball_le1 : r_ball ≤ 1 := by
    have hρ0_lt := collarRadius_lt_one hτ 0
    have hρ1_lt := collarRadius_lt_one hτ 1
    have hρ1_pos := collarRadius_pos hτ 1
    have hlt2 : r_mid < 2 := by
      dsimp [r_mid]; rw [gluedRTilde_apply]; linarith only [hρ0_lt, hρ1_lt]
    have h1_lt : 1 < 1 + collarRadius τ 1 := by linarith only [hρ1_pos]
    exact (div_le_one (by linarith only [hL_ge2])).mpr (by linarith only [hlt2, h1_lt, hL_ge2])
  have hsub_mid : Metric.ball z r_ball ⊆ riemannMapExt U '' Metric.ball (0 : ℂ) r_mid := by
    have hth : Metric.ball z r_ball ⊆ Metric.thickening r_ball
        (riemannMapExt U '' Metric.closedBall (0 : ℂ) (1 + collarRadius τ 1)) := fun w hw ↦
      Metric.mem_thickening_iff.mpr ⟨z, by rwa [← closure_collarDomain hU hτ hρ_ext 1], hw⟩
    exact hth.trans (thickening_image_closedBall_subset hU
      (by linarith only [collarRadius_pos hτ 1])
      (by dsimp [r_mid]; linarith only [hr_tilde_lo])
      (by
        dsimp [r_mid]; rw [gluedRTilde_apply]
        linarith only [collarRadius_succ_le_half hτ 0, hρ_ext, collarRadius_pos hτ 0]))
  have hsub_V1 : Metric.ball z r_ball ⊆ closure V₁ := by
    have hball_r : Metric.ball (0 : ℂ) r_mid ⊆ Metric.ball (0 : ℂ) (midRadius τ 0) :=
      ball_subset_ball (by
        dsimp [r_mid]; rw [gluedRTilde_apply, midRadius_apply]
        linarith only [collarRadius_succ_le_half hτ 0, collarRadius_pos hτ 0])
    exact hsub_mid.trans ((image_mono hball_r).trans (by
      rw [← midCollarDomain_apply]; exact subset_closure))
  have hz_U₀ : z ∈ U₀ := by
    have hzV1 : z ∈ closure V₁ := hsub_V1 (mem_ball_self hr_ball_pos)
    dsimp [V₁, U₀] at hzV1 ⊢
    rw [closure_midCollarDomain hU hτ hρ_ext 0] at hzV1
    rw [collarDomain_apply]
    exact image_mono (closedBall_subset_ball (midRadius_bounds hτ 0).2) hzV1
  have ha1 := hA1 z r_ball hr_ball_pos (hr_ball_le1.trans (le_max_left _ _))
    (fun w hw ↦ hχ_V1 w (hsub_V1 hw))
    (Real.exp ((2⁻¹ : ℝ) * (-(3 / 4 : ℝ) * τ 1 ^ (α / 2)))) (Real.exp_pos _).le
    fun w hw hbot ↦ by
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (ereal_toReal_le_of_le_coe hbot
        (hu_Vmid w (image_mono ball_subset_closedBall (hsub_mid hw)))) (by norm_num)
  have hh_eq : baseModelMap U τ g₁ z = riemannMapInv U z + (τ 1 : ℂ) :=
    baseModelMap_collar hz_U₀
  have hz_A : ‖z‖ ≤ A_max := (mem_ball_zero_iff.mp
    (closure_collarDomain_zero_subset_ball_domainOuterRadius hU hτ hρ_ext
      (subset_closure hz_U₀))).le.trans hA_max_le
  have h2z : 2 + 2 * ‖z‖ ^ 2 ≤ 2 + 2 * A_max ^ 2 := by nlinarith only [hz_A, norm_nonneg z]
  have hll_le : Real.log (Real.log (τ 1)) ≤ τ 1 :=
    ((Real.log_le_sub_one_of_pos (Real.log_pos hτ1_gt1)).trans (sub_le_self _ zero_le_one)).trans
      ((Real.log_le_sub_one_of_pos hτ1_pos).trans (sub_le_self _ zero_le_one))
  have hrb_lb : collarRadius τ 0 / (16 * domainLipConst U) ≤ r_ball := by
    dsimp [r_ball]
    calc collarRadius τ 0 / (16 * domainLipConst U)
        = (collarRadius τ 0 / 16) / domainLipConst U := by ring
      _ ≤ (r_mid - (1 + collarRadius τ 1)) / domainLipConst U :=
          div_le_div_of_nonneg_right hdiff_lb (by positivity)
  have hinv_rb : 1 / r_ball ≤ 16 * domainLipConst U * τ 1 := by
    have h1 : 1 / r_ball ≤ 16 * domainLipConst U / collarRadius τ 0 := by
      rw [div_le_div_iff₀ hr_ball_pos (collarRadius_pos hτ 0), one_mul]
      calc collarRadius τ 0
          = 16 * domainLipConst U * (collarRadius τ 0 / (16 * domainLipConst U)) := by
              field_simp [(by positivity : 16 * domainLipConst U ≠ 0)]
        _ ≤ 16 * domainLipConst U * r_ball := mul_le_mul_of_nonneg_left hrb_lb (by positivity)
    have h2 : 16 * domainLipConst U / collarRadius τ 0 =
        16 * domainLipConst U * Real.log (Real.log (τ 1)) := by
      rw [collarRadius_apply]
      change 16 * domainLipConst U / (1 / Real.log (Real.log (τ 1))) = _
      rw [div_div_eq_mul_div, div_one]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hll_le (by positivity))
  rw [← hh_eq]; refine ha1.trans_lt (lt_of_le_of_lt ?_ herr_U1)
  rw [div_eq_mul_one_div,
    show (2⁻¹ : ℝ) * (-(3 / 4 : ℝ) * τ 1 ^ (α / 2)) = -(3 / 8 : ℝ) * τ 1 ^ (α / 2) by ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h2z hinv_rb (by positivity) (by positivity)) (by positivity))
    (Real.exp_pos _).le).trans_eq (by ring)

private lemma base_step_btau2 {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (h30 : 30 < τ 1) {u₁ : ℂ → EReal}
    (hu_punc : ∀ z ∈ Metric.ball (-(τ 1 : ℂ)) 4 ∪ Metric.ball (τ 1 : ℂ) 4,
      u₁ z ≤ ((-3 * τ 1 ^ α : ℝ) : EReal))
    {χ₁ : ℂ → ℝ} (hχ_bp : ∀ z ∈ Metric.closedBall (τ 1 : ℂ) (τ 1 / 4), χ₁ z = 1)
    {f₁ g₁ : ℂ → ℂ}
    (hdisj_U0p : Disjoint (collarDomain U τ 0) (Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1)))
    (hA1 : ∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ max 1 (‖z‖ / 3) →
      (∀ w ∈ Metric.ball z r, χ₁ w = 1) → ∀ M_u : ℝ, 0 ≤ M_u →
      (∀ w ∈ Metric.ball z r, u₁ w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u₁ w).toReal) ≤ M_u) →
      ‖f₁ z - baseModelMap U τ g₁ z‖ ≤ (2 + 2 * ‖z‖ ^ 2) / r * τ 1 ^ 3 * M_u)
    (herr_punc : 320 * τ 1 ^ 6 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α) < 1 / τ 2 ^ 2) :
    (∀ z ∈ Metric.ball (τ 1 : ℂ) 3,
      ‖f₁ z - (midRadius τ 1 : ℂ) * g₁ ((z - (τ 1 : ℂ)) / (midRadius τ 1 : ℂ))‖ ≤
        10 * τ 1 ^ 5 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α)) ∧
    (∀ z ∈ Metric.ball (τ 1 : ℂ) 3,
      ‖f₁ z - (midRadius τ 1 : ℂ) * g₁ ((z - (τ 1 : ℂ)) / (midRadius τ 1 : ℂ))‖ <
        1 / (4 * τ 2 ^ 2)) := by
  have hτ1_pos : 0 < τ 1 := lt_trans zero_lt_one (one_lt_tau hτ le_rfl)
  have hτ2_pos : 0 < τ 2 := lt_trans zero_lt_one (one_lt_tau hτ (by omega))
  have h_btau2 : ∀ z ∈ Metric.ball (τ 1 : ℂ) 3,
      ‖f₁ z - (midRadius τ 1 : ℂ) * g₁ ((z - (τ 1 : ℂ)) / (midRadius τ 1 : ℂ))‖ ≤
        10 * τ 1 ^ 5 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α) := fun z hz ↦ by
    have hball_sub : Metric.ball z 1 ⊆ Metric.ball (τ 1 : ℂ) 4 := fun w hw ↦ by
      rw [mem_ball] at hw hz ⊢
      linarith only [dist_triangle w z (τ 1 : ℂ), hw, hz]
    have hball_q : Metric.ball (τ 1 : ℂ) 4 ⊆ Metric.closedBall (τ 1 : ℂ) (τ 1 / 4) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [h30]))
    have hz_ball_p : z ∈ Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1) :=
      ball_subset_ball (by linarith only [h30]) hz
    have hh_eq : baseModelMap U τ g₁ z =
        (midRadius τ 1 : ℂ) * g₁ ((z - (τ 1 : ℂ)) / (midRadius τ 1 : ℂ)) :=
      baseModelMap_pos_ball (hdisj_U0p.notMem_of_mem_right hz_ball_p) hz_ball_p
    have ha1 := hA1 z 1 zero_lt_one (le_max_left _ _)
      (fun w hw ↦ hχ_bp w (hball_q (hball_sub hw))) (Real.exp ((2⁻¹ : ℝ) * (-3 * τ 1 ^ α)))
      (Real.exp_pos _).le fun w hw hbot ↦ by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (ereal_toReal_le_of_le_coe hbot
          (hu_punc w (Or.inr (hball_sub hw)))) (by norm_num)
    have hzn : ‖z‖ ≤ 2 * τ 1 := by
      have h := norm_le_norm_add_norm_sub' z (τ 1 : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h
      linarith only [h, mem_ball_iff_norm.mp hz, h30]
    have h2z : 2 + 2 * ‖z‖ ^ 2 ≤ 10 * τ 1 ^ 2 := by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg z) hzn 2, h30]
    rw [← hh_eq]; refine ha1.trans ?_
    rw [div_one, show (2⁻¹ : ℝ) * (-3 * τ 1 ^ α) = -(3 / 2 : ℝ) * τ 1 ^ α by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2z (by positivity))
      (Real.exp_pos _).le).trans_eq (by ring)
  refine ⟨h_btau2, fun z hz ↦ ?_⟩
  have h40_le : 4 * (10 * τ 1 ^ 5) ≤ 320 * τ 1 ^ 6 := by nlinarith only [pow_pos hτ1_pos 5, h30]
  have h4 : 4 * (10 * τ 1 ^ 5 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α)) < 1 / τ 2 ^ 2 :=
    ((by ring : 4 * (10 * τ 1 ^ 5 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α)) =
      4 * (10 * τ 1 ^ 5) * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α)).trans_le
      (mul_le_mul_of_nonneg_right h40_le (Real.exp_pos _).le)).trans_lt herr_punc
  refine (h_btau2 z hz).trans_lt ((lt_div_iff₀ (by positivity : 0 < 4 * τ 2 ^ 2)).mpr ?_)
  have h4' := (lt_div_iff₀ (sq_pos_of_pos hτ2_pos)).mp h4
  linarith only [h4']

private lemma base_step_sb {U : Set ℂ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (h30 : 30 < τ 1) {u₁ : ℂ → EReal}
    (hu_out : ∀ z : ℂ, τ 1 / 2 ≤ ‖z‖ →
      z ∉ Metric.ball (-(τ 1 : ℂ)) (τ 1 / 4) ∪ Metric.ball (τ 1 : ℂ) (τ 1 / 4) →
      u₁ z = ((baseSmoothWeight α z -
        baseSmoothWeight α (domainOuterRadius U τ : ℂ) : ℝ) : EReal))
    (hU₀_ball_q : ∀ z ∈ collarDomain U τ 0, ‖z‖ < τ 1 / 4)
    {f₁ g₁ : ℂ → ℂ}
    (hA2 : ∀ z : ℂ, ∀ M_h M_u : ℝ, 0 ≤ M_u →
      (∀ w ∈ Metric.ball z 1, ‖baseModelMap U τ g₁ w‖ ≤ M_h) →
      (∀ w ∈ Metric.ball z 1, u₁ w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u₁ w).toReal) ≤ M_u) →
      ‖f₁ z‖ ≤ M_h + (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ 1 ^ 3 * M_u) :
    ∀ z : ℂ, 2 * τ 1 ≤ ‖z‖ → ‖f₁ z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ 1 ^ 6 := by
  have hτ1_pos : 0 < τ 1 := lt_trans zero_lt_one (one_lt_tau hτ le_rfl)
  have hAU_ge1 : 1 ≤ baseSmoothWeight α (domainOuterRadius U τ : ℂ) := by
    rw [baseSmoothWeight_apply]
    exact Real.one_le_rpow
      (by linarith only [sq_nonneg ‖(domainOuterRadius U τ : ℂ)‖]) (by linarith only [hα.1])
  intro z hz
  have hz_ge60 : 60 < ‖z‖ := by linarith only [hz, h30]
  have hw_gt : ∀ w ∈ Metric.ball z 1, (3 / 2 : ℝ) * τ 1 < ‖w‖ := fun w hw ↦ by
    have h := norm_sub_norm_le z w
    have hw' : ‖z - w‖ < 1 := by rw [norm_sub_rev]; exact mem_ball_iff_norm.mp hw
    linarith only [h, hw', hz, h30]
  have ha2 := hA2 z 0 (Real.exp ((2⁻¹ : ℝ) * (‖z‖ ^ α + 1 / 2))) (Real.exp_pos _).le
    (fun w hw ↦ by
      have hw_not_hol : w ∉ baseUhol U τ := by
        rintro ((h | h) | h)
        · linarith only [hw_gt w hw, hU₀_ball_q w h, hτ1_pos]
        · have h1 := norm_le_norm_add_norm_sub' w (τ 1 : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h1
          linarith only [hw_gt w hw, h1, mem_ball_iff_norm.mp h, hτ1_pos]
        · have h1 := norm_le_norm_add_norm_sub' w (-(τ 1 : ℂ))
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h1
          linarith only [hw_gt w hw, h1, mem_ball_iff_norm.mp h, hτ1_pos]
      have hh0 : baseModelMap U τ g₁ w = 0 := baseModelMap_zero hw_not_hol
      rw [hh0, norm_zero])
    (fun w hw _ ↦ by
      have hw_np : w ∉ Metric.ball (-(τ 1 : ℂ)) (τ 1 / 4) ∪
          Metric.ball (τ 1 : ℂ) (τ 1 / 4) := by
        rintro (h | h)
        · have h1 := norm_le_norm_add_norm_sub' w (-(τ 1 : ℂ))
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h1
          linarith only [hw_gt w hw, h1, mem_ball_iff_norm.mp h, hτ1_pos]
        · have h1 := norm_le_norm_add_norm_sub' w (τ 1 : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h1
          linarith only [hw_gt w hw, h1, mem_ball_iff_norm.mp h, hτ1_pos]
      rw [hu_out w (by linarith only [hw_gt w hw, hτ1_pos]) hw_np, EReal.toReal_coe,
        Real.exp_le_exp]
      linarith only [baseSmoothWeight_add_one_le hα hw, hAU_ge1])
  rw [zero_add] at ha2
  have hsq := pow_le_pow_left₀ (norm_nonneg (f₁ z)) ha2 2
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt Real.pi_nonneg, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (2⁻¹ * (‖z‖ ^ α + 1 / 2)) = ‖z‖ ^ α + 1 / 2 by push_cast; ring,
    Real.exp_add] at hsq
  have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-‖z‖ ^ α)).le
  have hexp_c : Real.exp (‖z‖ ^ α) * Real.exp (1 / 2) * Real.exp (-‖z‖ ^ α) =
      Real.exp (1 / 2) := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [mul_assoc _ _ (Real.exp (-‖z‖ ^ α)), hexp_c] at hmul
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have h := Real.exp_one_lt_d9
    rw [show (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by ring, Real.exp_add] at h
    nlinarith only [h, Real.exp_pos (1 / 2 : ℝ)]
  have h2z_sq : (2 + 2 * ‖z‖ ^ 2) ^ 2 ≤ 9 * ‖z‖ ^ 4 :=
    (pow_le_pow_left₀ (by positivity) (by nlinarith only [hz_ge60] :
      2 + 2 * ‖z‖ ^ 2 ≤ 3 * ‖z‖ ^ 2) 2).trans_eq (by ring)
  have hz_pos : 0 < ‖z‖ := by linarith only [hz_ge60]
  have hdiv_lt : (2 + 2 * ‖z‖ ^ 2) ^ 2 / Real.pi * Real.exp (1 / 2) < 15 * ‖z‖ ^ 4 := by
    have h1 : (2 + 2 * ‖z‖ ^ 2) ^ 2 / Real.pi ≤ 3 * ‖z‖ ^ 4 := by
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith only [h2z_sq, Real.pi_gt_three, pow_pos hz_pos 4]
    nlinarith only [h1, hexp_half, pow_pos hz_pos 4, Real.exp_pos (1 / 2 : ℝ)]
  calc ‖f₁ z‖ ^ 2 * Real.exp (-‖z‖ ^ α)
      ≤ (2 + 2 * ‖z‖ ^ 2) ^ 2 / Real.pi * (τ 1 ^ 3) ^ 2 * Real.exp (1 / 2) := hmul
    _ = ((2 + 2 * ‖z‖ ^ 2) ^ 2 / Real.pi * Real.exp (1 / 2)) * (τ 1 ^ 3) ^ 2 := by ring
    _ < (15 * ‖z‖ ^ 4) * (τ 1 ^ 3) ^ 2 := mul_lt_mul_of_pos_right hdiv_lt (by positivity)
    _ = 15 * ‖z‖ ^ 4 * τ 1 ^ 6 := by ring

private lemma base_step_bm {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (h30 : 30 < τ 1) {u₁ : ℂ → EReal}
    (hu_punc : ∀ z ∈ Metric.ball (-(τ 1 : ℂ)) 4 ∪ Metric.ball (τ 1 : ℂ) 4,
      u₁ z ≤ ((-3 * τ 1 ^ α : ℝ) : EReal))
    {χ₁ : ℂ → ℝ} (hχ_bm : ∀ z ∈ Metric.closedBall (-(τ 1 : ℂ)) (τ 1 / 4), χ₁ z = 1)
    {f₁ g₁ : ℂ → ℂ}
    (hdisj_U0m : Disjoint (collarDomain U τ 0) (Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1)))
    (hdisj_pm : Disjoint (Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1))
      (Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1)))
    (hA1 : ∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ max 1 (‖z‖ / 3) →
      (∀ w ∈ Metric.ball z r, χ₁ w = 1) → ∀ M_u : ℝ, 0 ≤ M_u →
      (∀ w ∈ Metric.ball z r, u₁ w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u₁ w).toReal) ≤ M_u) →
      ‖f₁ z - baseModelMap U τ g₁ z‖ ≤ (2 + 2 * ‖z‖ ^ 2) / r * τ 1 ^ 3 * M_u)
    (herr_punc : 320 * τ 1 ^ 6 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α) < 1 / τ 2 ^ 2) :
    ∀ z ∈ Metric.closedBall (-(τ 1 : ℂ)) 1, ‖f₁ z - (-(τ 1 : ℂ))‖ < 1 / τ 2 ^ 2 := fun z hz ↦ by
  have hτ1_pos : 0 < τ 1 := lt_trans zero_lt_one (one_lt_tau hτ le_rfl)
  have hball_sub : Metric.ball z 1 ⊆ Metric.ball (-(τ 1 : ℂ)) 4 := fun w hw ↦ by
    rw [mem_ball] at hw ⊢; rw [mem_closedBall] at hz
    linarith only [dist_triangle w z (-(τ 1 : ℂ)), hw, hz]
  have hball_q : Metric.ball (-(τ 1 : ℂ)) 4 ⊆ Metric.closedBall (-(τ 1 : ℂ)) (τ 1 / 4) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [h30]))
  have hz_bm : z ∈ Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1) := by
    rw [mem_ball]; rw [mem_closedBall] at hz; linarith only [hz, h30]
  have hh_eq : baseModelMap U τ g₁ z = -(τ 1 : ℂ) :=
    baseModelMap_neg_ball (hdisj_U0m.notMem_of_mem_right hz_bm)
      (hdisj_pm.notMem_of_mem_right hz_bm) hz_bm
  have ha1 := hA1 z 1 zero_lt_one (le_max_left _ _)
    (fun w hw ↦ hχ_bm w (hball_q (hball_sub hw))) (Real.exp ((2⁻¹ : ℝ) * (-3 * τ 1 ^ α)))
    (Real.exp_pos _).le fun w hw hbot ↦ by
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (ereal_toReal_le_of_le_coe hbot
        (hu_punc w (Or.inl (hball_sub hw)))) (by norm_num)
  have hzn : ‖z‖ ≤ 2 * τ 1 := by
    have h := norm_le_norm_add_norm_sub' z (-(τ 1 : ℂ))
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h
    linarith only [h, mem_closedBall_iff_norm.mp hz, h30]
  have h2z : 2 + 2 * ‖z‖ ^ 2 ≤ 10 * τ 1 ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg z) hzn 2, h30]
  rw [← hh_eq]; refine ha1.trans_lt ?_
  rw [div_one, show (2⁻¹ : ℝ) * (-3 * τ 1 ^ α) = -(3 / 2 : ℝ) * τ 1 ^ α by ring]
  have h10_320 : 10 * τ 1 ^ 2 ≤ 320 * τ 1 ^ 3 := by nlinarith only [sq_nonneg (τ 1), h30]
  have hle : (2 + 2 * ‖z‖ ^ 2) * τ 1 ^ 3 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α) ≤
      320 * τ 1 ^ 6 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h2z.trans h10_320) (by positivity))
      (Real.exp_pos _).le).trans_eq (by ring)
  exact hle.trans_lt herr_punc

/-- **Base step entire map construction (`arXiv:2511.23343v1`, Section 4.2):**
for any normalized analytic domain `U` and `α ∈ (0, 1)`, there exists a threshold `T > 0` such
that for every admissible scale sequence `τ` with `T < τ 1`, there is an entire map `f₁ : ℂ → ℂ`
satisfying `(S_c)(i)` (`1 / τ 2 ^ 2` on `closure U₁`), `(S_c)(iii)` at `k = 2`
(`1 / τ 2 ^ 2` for `f₁^[2]` on `closure U₂`), `(S_d)(ii)` (`Real.log (τ 1) ^ 2 / (4 * τ 1)` on
`ball (f₁ z) (collarRadius τ 1 / 10)`), `(S_b)` (`< 15 * ‖z‖ ^ 4 * τ 1 ^ 6`), `(S_e)(i)` on
`closedBall (-τ₁) 1`, and `(S_e)(ii)` mapping `ball (f₁ a) (collarRadius τ 1 ^ 2)` into
`ball (-τ₁) (1 / 2)` for every `a ∈ boundaryNet U τ 1`. -/
theorem exists_base_step_function {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∃ f₁ : ℂ → ℂ, Differentiable ℂ f₁ ∧
        (∀ z ∈ closure (collarDomain U τ 1),
          ‖f₁ z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2) ∧
        (∀ z ∈ closure (collarDomain U τ 2),
          ‖f₁^[2] z - (riemannMapInv U z + (τ 2 : ℂ))‖ < 1 / τ 2 ^ 2) ∧
        (∀ z ∈ closure (collarDomain U τ 2),
          ∀ w ∈ Metric.ball (f₁ z) (collarRadius τ 1 / 10),
            ‖deriv f₁ w - 1‖ < Real.log (τ 1) ^ 2 / (4 * τ 1) ∧
            |‖deriv f₁ w‖ - 1| < Real.log (τ 1) ^ 2 / (4 * τ 1)) ∧
        (∀ z : ℂ, 2 * τ 1 ≤ ‖z‖ →
          ‖f₁ z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ 1 ^ 6) ∧
        (∀ z ∈ Metric.closedBall (-(τ 1 : ℂ)) 1,
          ‖f₁ z - (-(τ 1 : ℂ))‖ < 1 / τ 2 ^ 2) ∧
        (∀ a ∈ boundaryNet U τ 1,
          Set.MapsTo f₁ (Metric.ball (f₁ a) (collarRadius τ 1 ^ 2))
            (Metric.ball (-(τ 1 : ℂ)) (1 / 2))) := by
  classical
  obtain ⟨_, _, _, A_max, _, _, _, hA_max_ge1, h_bnd⟩ := exterior_log_norm_collar_bounds hU
  obtain ⟨Tw, hTw, hw_base⟩ := exists_repaired_base_weight hU hα
  obtain ⟨Tg, hTg, hg_loc⟩ := exists_base_local_map hU α
  let C_cut : ℝ := max 36 (8 * domainLipConst U) * baseCutoffConst
  let M_u1 : ℝ := (2 + 2 * A_max ^ 2) * (16 * domainLipConst U)
  let T_ext := Real.exp (Real.exp (2 / riemannExtRadius U))
  let T_net := Real.exp (Real.exp (400 / localConstS))
  let T := max (max (max Tw Tg) (max T_ext T_net))
    (max (max (max 30 (4 * A_max)) (max (128 * C_cut ^ 2) ((6 * (1 + A_max ^ 2) ^ (α / 2) + 1) ^
      (1 / α))))
      (max ((2 : ℝ) ^ (14 / (5 * α))) (max (expThresh (2 * M_u1 + 1) (1 / 4) (α / 2) 4)
        (expThresh 321 (5 / 4) α 6))))
  refine ⟨T, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 30) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))),
    fun τ hτ hT ↦ ?_⟩
  simp only [T, max_lt_iff] at hT
  rcases hT with ⟨⟨⟨hTw', hTg'⟩, ⟨hT_ext', hT_net'⟩⟩, ⟨⟨⟨h30, h4A⟩, ⟨hC_int, hA_α⟩⟩,
    ⟨h2_pow, ⟨hExp1, hExp2⟩⟩⟩⟩
  have hτ1_gt1 := one_lt_tau hτ le_rfl; have hτ1_pos : 0 < τ 1 := by linarith
  have hτ2_gt1 := one_lt_tau hτ (by omega : 1 ≤ 2); have hτ2_pos : 0 < τ 2 := by linarith
  have hτ1_le2 := tau_mono hτ le_rfl (by omega : 1 ≤ 2)
  have hρ₀_half : collarRadius τ 0 < riemannExtRadius U / 2 := by
    have h1 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hT_ext')).mpr hT_ext'
    have h2 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)).mpr h1
    rw [collarRadius_apply]
    exact (one_div_lt_one_div_of_lt (div_pos two_pos (riemannExtRadius_pos hU)) h2).trans_eq
      (by field_simp)
  have hρ_ext : collarRadius τ 0 < riemannExtRadius U :=
    hρ₀_half.trans (half_lt_self (riemannExtRadius_pos hU))
  have h_ext := h_bnd α τ hτ hρ₀_half
  have hA_max_le : domainOuterRadius U τ ≤ A_max := h_ext.2.2.1
  have hA_lt_quarter : domainOuterRadius U τ < τ 1 / 4 := by linarith only [h4A, hA_max_le]
  obtain ⟨u₁, hu_psh, _, _, hu_out, hu_pos, hu_Vmid, hu_punc⟩ :=
    hw_base τ hτ hTw' hρ₀_half
  obtain ⟨g₁, hg₁_diff, hgi, hgiia, hgiib, hgiii⟩ := hg_loc τ hτ hTg'
  obtain ⟨χ₁, hχ_c1, hχ_mem, hχ_V1, hχ_bp, hχ_bm, hχ_zero, hχ_supp, hχ_grad⟩ :=
    exists_base_cutoff hU hτ hρ_ext hA_lt_quarter
  let r₁ := midRadius τ 1; let γ₁ := scaleGap τ 1
  have hr1_gt1 : 1 < r₁ := by
    dsimp [r₁]; linarith [(midRadius_bounds hτ 1).1, collarRadius_pos hτ 2]
  have hr1_pos : 0 < r₁ := by linarith
  have hr1C : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1_pos.ne'
  have hU₀_ball_q : ∀ z ∈ collarDomain U τ 0, ‖z‖ < τ 1 / 4 := fun z hz ↦
    (mem_ball_zero_iff.mp (closure_collarDomain_zero_subset_ball_domainOuterRadius hU hτ hρ_ext
      (subset_closure hz))).trans hA_lt_quarter
  have hdisj_U0p : Disjoint (collarDomain U τ 0) (Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1)) :=
    disjoint_left.mpr fun z hz0 hzp ↦ by
      have h := norm_sub_norm_le (τ 1 : ℂ) z
      rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h
      linarith [hU₀_ball_q z hz0, mem_ball_iff_norm.mp hzp]
  have hdisj_U0m :
      Disjoint (collarDomain U τ 0) (Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1)) :=
    disjoint_left.mpr fun z hz0 hzm ↦ by
      have h := norm_sub_norm_le (-(τ 1 : ℂ)) z
      rw [norm_sub_rev, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h
      linarith [hU₀_ball_q z hz0, mem_ball_iff_norm.mp hzm]
  have hdisj_pm : Disjoint (Metric.ball (τ 1 : ℂ) ((10 / 36 : ℝ) * τ 1))
      (Metric.ball (-(τ 1 : ℂ)) ((10 / 36 : ℝ) * τ 1)) :=
    Metric.ball_disjoint_ball (by
      rw [dist_eq_norm, show (τ 1 : ℂ) - -(τ 1 : ℂ) = ((2 * τ 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  obtain ⟨f₁, hf₁_diff, hA1, hA2⟩ := exists_base_f1_of_ingredients hU hα hA_max_ge1 hτ h30
    hA_max_le hA_lt_quarter hρ_ext hC_int hA_α hu_psh hu_out hu_pos hg₁_diff hgiii hχ_c1 hχ_mem
    hχ_zero hχ_supp hχ_grad hU₀_ball_q hdisj_U0p hdisj_U0m hdisj_pm
  have hτ2_c1 : τ 2 ^ 2 ≤ Real.exp ((2 / 11 : ℝ) * τ 1 ^ (α / 7)) := by
    have h11 : (τ 2 ^ 2) ^ 11 ≤ (Real.exp ((2 / 11 : ℝ) * τ 1 ^ (α / 7))) ^ 11 := by
      calc (τ 2 ^ 2) ^ 11 = (τ 2 ^ 11) ^ 2 := by ring
        _ ≤ Real.exp (τ 1 ^ (α / 7)) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (((isAdmissibleScaleSeq_iff α τ).1 hτ).2.2.1 1 le_rfl) 2
        _ = Real.exp (((2 : ℕ) : ℝ) * τ 1 ^ (α / 7)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (((11 : ℕ) : ℝ) * ((2 / 11 : ℝ) * τ 1 ^ (α / 7))) := by
            congr 1; push_cast; ring
        _ = (Real.exp ((2 / 11 : ℝ) * τ 1 ^ (α / 7))) ^ 11 := Real.exp_nat_mul _ 11
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by decide)).mp h11
  have herr_U1 : M_u1 * τ 1 ^ 4 * Real.exp (-(3 / 8 : ℝ) * τ 1 ^ (α / 2)) <
      1 / (2 * τ 2 ^ 2) := by
    have h1 : (2 / 11 : ℝ) * τ 1 ^ (α / 7) ≤ (1 / 8 : ℝ) * τ 1 ^ (α / 2) := by
      have hpow := Real.rpow_le_rpow (by positivity) h2_pow.le (show 0 ≤ 5 * α / 14 by
        linarith only [hα.1])
      rw [← Real.rpow_mul (by positivity), show 14 / (5 * α) * (5 * α / 14) = 1 by
        field_simp [hα.1.ne'], Real.rpow_one] at hpow
      have hsplit : τ 1 ^ (α / 2) = τ 1 ^ (5 * α / 14) * τ 1 ^ (α / 7) := by
        rw [← Real.rpow_add hτ1_pos]; congr 1; ring
      rw [hsplit]; nlinarith only [hpow, Real.rpow_pos_of_pos hτ1_pos (α / 7)]
    have h2 : τ 2 ^ 2 ≤ Real.exp ((1 / 8 : ℝ) * τ 1 ^ (α / 2)) :=
      hτ2_c1.trans (Real.exp_le_exp.mpr h1)
    have hMu_nn : 0 ≤ M_u1 := by dsimp [M_u1]; have := two_le_domainLipConst hU; positivity
    have h3 : (2 * M_u1 + 1) * τ 1 ^ 4 ≤ Real.exp ((1 / 4 : ℝ) * τ 1 ^ (α / 2)) :=
      mul_pow_le_exp_mul_rpow (by positivity : 0 < 2 * M_u1 + 1) (by norm_num)
        (half_pos hα.1) hτ1_gt1.le hExp1.le
    have h4 : 2 * M_u1 * τ 1 ^ 4 * τ 2 ^ 2 < Real.exp ((3 / 8 : ℝ) * τ 1 ^ (α / 2)) := by
      have hlt : 2 * M_u1 * τ 1 ^ 4 < (2 * M_u1 + 1) * τ 1 ^ 4 := by
        nlinarith only [pow_pos hτ1_pos 4]
      calc 2 * M_u1 * τ 1 ^ 4 * τ 2 ^ 2
          < (2 * M_u1 + 1) * τ 1 ^ 4 * τ 2 ^ 2 := mul_lt_mul_of_pos_right hlt (by positivity)
        _ ≤ Real.exp ((1 / 4 : ℝ) * τ 1 ^ (α / 2)) * Real.exp ((1 / 8 : ℝ) * τ 1 ^ (α / 2)) :=
            mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((3 / 8 : ℝ) * τ 1 ^ (α / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
    rw [lt_div_iff₀ (by positivity), neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_mul_eq_mul_div, div_lt_one (Real.exp_pos _)]
    linarith only [h4]
  have herr_punc : 320 * τ 1 ^ 6 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α) < 1 / τ 2 ^ 2 := by
    have h1 : (2 / 11 : ℝ) * τ 1 ^ (α / 7) ≤ (1 / 4 : ℝ) * τ 1 ^ α := by
      have hpow := Real.rpow_le_rpow_of_exponent_le hτ1_gt1.le
        (by linarith only [hα.1] : α / 7 ≤ α)
      nlinarith only [hpow, Real.rpow_pos_of_pos hτ1_pos α]
    have h2 : τ 2 ^ 2 ≤ Real.exp ((1 / 4 : ℝ) * τ 1 ^ α) :=
      hτ2_c1.trans (Real.exp_le_exp.mpr h1)
    have h3 : 321 * τ 1 ^ 6 ≤ Real.exp ((5 / 4 : ℝ) * τ 1 ^ α) :=
      mul_pow_le_exp_mul_rpow (by positivity) (by norm_num) hα.1 hτ1_gt1.le hExp2.le
    have h4 : 320 * τ 1 ^ 6 * τ 2 ^ 2 < Real.exp ((3 / 2 : ℝ) * τ 1 ^ α) := by
      have hlt : 320 * τ 1 ^ 6 < 321 * τ 1 ^ 6 := by nlinarith only [pow_pos hτ1_pos 6]
      calc 320 * τ 1 ^ 6 * τ 2 ^ 2
          < 321 * τ 1 ^ 6 * τ 2 ^ 2 := mul_lt_mul_of_pos_right hlt (by positivity)
        _ ≤ Real.exp ((5 / 4 : ℝ) * τ 1 ^ α) * Real.exp ((1 / 4 : ℝ) * τ 1 ^ α) :=
            mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((3 / 2 : ℝ) * τ 1 ^ α) := by
            rw [← Real.exp_add]; congr 1; ring
    rw [lt_div_iff₀ (by positivity), neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_mul_eq_mul_div, div_lt_one (Real.exp_pos _)]
    exact h4
  have hlog_sq_ge1 : 1 ≤ Real.log (τ 1) ^ 2 := by
    have h1 := (Real.lt_log_iff_exp_lt hτ1_pos).mpr
      ((by linarith only [Real.exp_one_lt_d9] : Real.exp 1 < 30).trans h30)
    nlinarith only [h1]
  have h_btau1_half := base_step_btau1_half hU hα hτ h30 hρ_ext hA_max_le hu_Vmid hχ_V1 hA1 herr_U1
  obtain ⟨h_btau2, h_btau2_lt⟩ := base_step_btau2 hτ h30 hu_punc hχ_bp hdisj_U0p hA1 herr_punc
  have hτ2_ρ1 : 1 / (2 * τ 2 ^ 2) ≤ collarRadius τ 1 / 10 := by
    have hll2_pos : 0 < Real.log (Real.log (τ 2)) :=
      zero_lt_one.trans (one_lt_log_log_tau hτ (by norm_num))
    have hll2 : Real.log (Real.log (τ 2)) ≤ τ 2 :=
      ((Real.log_le_sub_one_of_pos (Real.log_pos hτ2_gt1)).trans (sub_le_self _ zero_le_one)).trans
        ((Real.log_le_sub_one_of_pos hτ2_pos).trans (sub_le_self _ zero_le_one))
    have h5 : 5 * Real.log (Real.log (τ 2)) ≤ τ 2 ^ 2 := by nlinarith only [hll2, h30, hτ1_le2]
    have hρ1 : collarRadius τ 1 = 1 / Real.log (Real.log (τ 2)) := collarRadius_apply τ 1
    rw [hρ1, div_div, one_div_le_one_div (by positivity) (mul_pos hll2_pos (by norm_num))]
    linarith only [h5]
  have hw_disk : ∀ w : ℂ, ‖w - (τ 1 : ℂ)‖ ≤ 1 + collarRadius τ 2 + collarRadius τ 1 / 5 →
      ‖(w - (τ 1 : ℂ)) / (r₁ : ℂ)‖ ≤ 1 - (1 / 6 : ℝ) * γ₁ := fun w hw ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le, div_le_iff₀ hr1_pos]
    have hhalf := collarRadius_succ_le_half hτ 1
    have hrγ : (1 - (1 / 6 : ℝ) * γ₁) * r₁ = r₁ - (1 / 6 : ℝ) * (1 + collarRadius τ 1 - r₁) := by
      dsimp [r₁, γ₁]; rw [scaleGap_apply]
      have hm : midRadius τ 1 ≠ 0 := hr1_pos.ne'
      field_simp [hm]
    rw [hrγ]; dsimp [r₁]; rw [midRadius_apply]; linarith only [hw, hhalf, collarRadius_pos hτ 1]
  refine ⟨f₁, hf₁_diff, ?_, ?_, ?_,
    base_step_sb hα hτ h30 hu_out hU₀_ball_q hA2,
    base_step_bm hτ h30 hu_punc hχ_bm hdisj_U0m hdisj_pm hA1 herr_punc, ?_⟩
  · intro z hz
    exact (h_btau1_half z hz).trans (div_lt_div_of_pos_left zero_lt_one (by positivity)
      (by linarith only [sq_pos_of_pos hτ2_pos]))
  · intro z hz
    have hz1 : z ∈ closure (collarDomain U τ 1) := closure_mono
      ((collarDomain_succ_subset_midCollarDomain hτ 1).trans
        (midCollarDomain_subset_collarDomain hτ 1)) hz
    have hfz := h_btau1_half z hz1
    have hinv_le : ‖riemannMapInv U z‖ ≤ 1 + collarRadius τ 2 := by
      obtain ⟨ξ, hξ, rfl⟩ := closure_collarDomain hU hτ hρ_ext 2 ▸ hz
      rw [riemannMapInv_leftInv hU (closedBall_subset_ball (by
        linarith only [collarRadius_anti hτ (Nat.zero_le 2), hρ_ext, riemannExtRadius_pos hU]) hξ)]
      exact mem_closedBall_zero_iff.mp hξ
    have hfz_sub : ‖f₁ z - (τ 1 : ℂ)‖ ≤ 1 + collarRadius τ 2 + collarRadius τ 1 / 5 := by
      have htri := norm_add_le (f₁ z - (riemannMapInv U z + (τ 1 : ℂ))) (riemannMapInv U z)
      rw [show f₁ z - (riemannMapInv U z + (τ 1 : ℂ)) + riemannMapInv U z =
        f₁ z - (τ 1 : ℂ) by ring] at htri
      linarith only [htri, hfz, hinv_le, hτ2_ρ1, collarRadius_pos hτ 1]
    have hfz_b3 : f₁ z ∈ Metric.ball (τ 1 : ℂ) 3 := by
      rw [mem_ball_iff_norm]
      linarith only [hfz_sub, collarRadius_lt_one hτ 2, collarRadius_lt_one hτ 1]
    have hstep1 := h_btau2_lt (f₁ z) hfz_b3
    have hstep2 := hgiia _ (hw_disk (f₁ z) hfz_sub)
    have hstep3 : (r₁ : ℂ) * ((f₁ z - (τ 1 : ℂ)) / (r₁ : ℂ)) + (τ 2 : ℂ) =
        f₁ z - (τ 1 : ℂ) + (τ 2 : ℂ) := by rw [mul_div_cancel₀ _ hr1C]
    have htri := norm_add_le (f₁ (f₁ z) - (r₁ : ℂ) * g₁ ((f₁ z - (τ 1 : ℂ)) / (r₁ : ℂ)))
      ((r₁ : ℂ) * g₁ ((f₁ z - (τ 1 : ℂ)) / (r₁ : ℂ)) - (riemannMapInv U z + (τ 2 : ℂ)))
    have htri2 := norm_add_le
      ((r₁ : ℂ) * g₁ ((f₁ z - (τ 1 : ℂ)) / (r₁ : ℂ)) -
        ((r₁ : ℂ) * ((f₁ z - (τ 1 : ℂ)) / (r₁ : ℂ)) + (τ 2 : ℂ)))
      ((f₁ z - (τ 1 : ℂ) + (τ 2 : ℂ)) - (riemannMapInv U z + (τ 2 : ℂ)))
    rw [show (f₁ (f₁ z) - (r₁ : ℂ) * g₁ ((f₁ z - (τ 1 : ℂ)) / (r₁ : ℂ))) +
        ((r₁ : ℂ) * g₁ ((f₁ z - (τ 1 : ℂ)) / (r₁ : ℂ)) - (riemannMapInv U z + (τ 2 : ℂ))) =
        f₁ (f₁ z) - (riemannMapInv U z + (τ 2 : ℂ)) by ring] at htri
    rw [show ((r₁ : ℂ) * g₁ ((f₁ z - (τ 1 : ℂ)) / (r₁ : ℂ)) -
          ((r₁ : ℂ) * ((f₁ z - (τ 1 : ℂ)) / (r₁ : ℂ)) + (τ 2 : ℂ))) +
        ((f₁ z - (τ 1 : ℂ) + (τ 2 : ℂ)) - (riemannMapInv U z + (τ 2 : ℂ))) =
        (r₁ : ℂ) * g₁ ((f₁ z - (τ 1 : ℂ)) / (r₁ : ℂ)) - (riemannMapInv U z + (τ 2 : ℂ)) by
      rw [hstep3]; ring, show (f₁ z - (τ 1 : ℂ) + (τ 2 : ℂ)) - (riemannMapInv U z + (τ 2 : ℂ)) =
        f₁ z - (riemannMapInv U z + (τ 1 : ℂ)) by ring] at htri2
    have hsum : 1 / (4 * τ 2 ^ 2) + 1 / (4 * τ 2 ^ 2) + 1 / (2 * τ 2 ^ 2) = 1 / τ 2 ^ 2 := by ring
    change ‖f₁ (f₁ z) - (riemannMapInv U z + (τ 2 : ℂ))‖ < 1 / τ 2 ^ 2
    linarith only [htri, htri2, hstep1, hstep2, hfz, hsum]
  · intro z hz w hw
    have hz1 : z ∈ closure (collarDomain U τ 1) := closure_mono
      ((collarDomain_succ_subset_midCollarDomain hτ 1).trans
        (midCollarDomain_subset_collarDomain hτ 1)) hz
    have hfz := h_btau1_half z hz1
    have hinv_le : ‖riemannMapInv U z‖ ≤ 1 + collarRadius τ 2 := by
      obtain ⟨ξ, hξ, rfl⟩ := closure_collarDomain hU hτ hρ_ext 2 ▸ hz
      rw [riemannMapInv_leftInv hU (closedBall_subset_ball (by
        linarith only [collarRadius_anti hτ (Nat.zero_le 2), hρ_ext, riemannExtRadius_pos hU]) hξ)]
      exact mem_closedBall_zero_iff.mp hξ
    have hw_sub : ‖w - (τ 1 : ℂ)‖ ≤ 1 + collarRadius τ 2 + collarRadius τ 1 / 5 := by
      have h1 := norm_add_le (w - f₁ z) (f₁ z - (riemannMapInv U z + (τ 1 : ℂ)))
      have h2 := norm_add_le (w - (riemannMapInv U z + (τ 1 : ℂ))) (riemannMapInv U z)
      rw [show (w - f₁ z) + (f₁ z - (riemannMapInv U z + (τ 1 : ℂ))) =
        w - (riemannMapInv U z + (τ 1 : ℂ)) by ring] at h1
      rw [show w - (riemannMapInv U z + (τ 1 : ℂ)) + riemannMapInv U z =
        w - (τ 1 : ℂ) by ring] at h2
      linarith only [h1, h2, mem_ball_iff_norm.mp hw, hfz, hinv_le, hτ2_ρ1]
    have hcb_b3 : Metric.closedBall w (1 / 4) ⊆ Metric.ball (τ 1 : ℂ) 3 := fun ζ hζ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hζ; rw [mem_ball, dist_eq_norm]
      have htri := norm_add_le (ζ - w) (w - (τ 1 : ℂ)); rw [sub_add_sub_cancel] at htri
      linarith only [htri, hζ, hw_sub, collarRadius_lt_one hτ 2, collarRadius_lt_one hτ 1]
    let F : ℂ → ℂ := fun ζ ↦ f₁ ζ - (r₁ : ℂ) * g₁ ((ζ - (τ 1 : ℂ)) / (r₁ : ℂ))
    have hF_diff : DifferentiableOn ℂ F (Metric.closedBall w (1 / 4)) :=
      (hf₁_diff.sub ((hg₁_diff.comp ((differentiable_id.sub_const _).div_const
        _)).const_mul _)).differentiableOn
    have hFc : ‖deriv F w‖ ≤ Real.log (τ 1) ^ 2 / (8 * τ 1) := by
      have hc := norm_deriv_le_div_of_norm_le_sphere (by norm_num : (0 : ℝ) < 1 / 4) hF_diff
        fun ζ hζ ↦ h_btau2 ζ (hcb_b3 (sphere_subset_closedBall hζ))
      have h4 : (10 * τ 1 ^ 5 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α)) / (1 / 4 : ℝ) <
          1 / τ 2 ^ 2 := by
        rw [div_div_eq_mul_div, div_one]
        have h40 : 10 * τ 1 ^ 5 * 4 ≤ 320 * τ 1 ^ 6 := by nlinarith only [pow_pos hτ1_pos 5, h30]
        have h1 : 10 * τ 1 ^ 5 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α) * 4 ≤
            320 * τ 1 ^ 6 * Real.exp (-(3 / 2 : ℝ) * τ 1 ^ α) :=
          (by ring : 10 * τ 1 ^ 5 * _ * 4 = 10 * τ 1 ^ 5 * 4 * _).trans_le
            (mul_le_mul_of_nonneg_right h40 (Real.exp_pos _).le)
        exact h1.trans_lt herr_punc
      have hinv : 1 / τ 2 ^ 2 ≤ Real.log (τ 1) ^ 2 / (8 * τ 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hsq : 8 * τ 1 ≤ τ 2 ^ 2 := by nlinarith only [h30, hτ1_le2]
        nlinarith only [hsq, hlog_sq_ge1, hτ1_pos]
      exact hc.trans (h4.le.trans hinv)
    have hd_g : HasDerivAt (fun ζ ↦ (r₁ : ℂ) * g₁ ((ζ - (τ 1 : ℂ)) / (r₁ : ℂ)))
        (deriv g₁ ((w - (τ 1 : ℂ)) / (r₁ : ℂ))) w := by
      have hlin : HasDerivAt (fun ζ : ℂ ↦ (ζ - (τ 1 : ℂ)) / (r₁ : ℂ)) ((r₁ : ℂ)⁻¹) w := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id w).sub_const (τ 1 : ℂ)).mul_const ((r₁ : ℂ)⁻¹)
      have hc := ((hg₁_diff ((w - (τ 1 : ℂ)) / (r₁ : ℂ))).hasDerivAt.comp w hlin).const_mul (r₁ : ℂ)
      rwa [mul_left_comm, mul_inv_cancel₀ hr1C, mul_one] at hc
    have hdF : deriv F w = deriv f₁ w - deriv g₁ ((w - (τ 1 : ℂ)) / (r₁ : ℂ)) :=
      ((hf₁_diff w).hasDerivAt.sub hd_g).deriv
    have hgb := hgiib _ (hw_disk w hw_sub)
    have hd1 : ‖deriv f₁ w - 1‖ < Real.log (τ 1) ^ 2 / (4 * τ 1) := by
      have htri := norm_add_le (deriv f₁ w - deriv g₁ ((w - (τ 1 : ℂ)) / (r₁ : ℂ)))
        (deriv g₁ ((w - (τ 1 : ℂ)) / (r₁ : ℂ)) - 1)
      have hhalf : Real.log (τ 1) ^ 2 / (8 * τ 1) + Real.log (τ 1) ^ 2 / (8 * τ 1) =
          Real.log (τ 1) ^ 2 / (4 * τ 1) := by ring
      rw [sub_add_sub_cancel, ← hdF] at htri; linarith only [htri, hFc, hgb, hhalf]
    have hd2 : |‖deriv f₁ w‖ - 1| ≤ ‖deriv f₁ w - 1‖ := by
      simpa only [norm_one] using abs_norm_sub_norm_le (deriv f₁ w) 1
    exact ⟨hd1, hd2.trans_lt hd1⟩
  · intro a ha w hw
    have ha_fr : a ∈ frontier (collarDomain U τ 1) :=
      boundaryNet_subset_frontier hU hτ hρ_ext 1 (Finset.mem_coe.mpr ha)
    have hfa := h_btau1_half a (frontier_subset_closure ha_fr)
    have ha_inv_norm : ‖riemannMapInv U a‖ = 1 + collarRadius τ 1 := by
      obtain ⟨ζ, hζ, rfl⟩ := frontier_collarDomain hU hτ hρ_ext 1 ▸ ha_fr
      rw [riemannMapInv_leftInv hU (mem_ball_zero_iff.mpr (by
        rw [mem_sphere_zero_iff_norm.mp hζ]
        linarith only [collarRadius_anti hτ (Nat.zero_le 1), hρ_ext, riemannExtRadius_pos hU])),
        mem_sphere_zero_iff_norm.mp hζ]
    have hll2_pos : 0 < Real.log (Real.log (τ 2)) :=
      zero_lt_one.trans (one_lt_log_log_tau hτ (by norm_num))
    have hρ1_small : collarRadius τ 1 < localConstS / 400 := by
      have h1 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hT_net')).mpr hT_net'
      have h2 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)).mpr h1
      have hll : 400 / localConstS < Real.log (Real.log (τ 2)) :=
        h2.trans_le (Real.log_le_log (Real.log_pos hτ1_gt1) (Real.log_le_log hτ1_pos hτ1_le2))
      have hS := localConstS_mem_Ioo.1
      rw [collarRadius_apply, show (1 + 1 : ℕ) = 2 by rfl,
        div_lt_div_iff₀ hll2_pos (by norm_num)]
      rw [div_lt_iff₀ hS] at hll; linarith only [hll]
    have hτ2_sq_ρ1 : 1 / (2 * τ 2 ^ 2) < collarRadius τ 1 ^ 2 := by
      have hll2 : Real.log (Real.log (τ 2)) ≤ τ 2 :=
        ((Real.log_le_sub_one_of_pos (Real.log_pos hτ2_gt1)).trans
          (sub_le_self _ zero_le_one)).trans
          ((Real.log_le_sub_one_of_pos hτ2_pos).trans (sub_le_self _ zero_le_one))
      rw [collarRadius_apply, show (1 + 1 : ℕ) = 2 by rfl, one_div_pow,
        div_lt_div_iff₀ (by positivity) (pow_pos hll2_pos 2)]
      nlinarith only [hll2, hτ2_gt1, hll2_pos]
    have hw_diff : ‖w - (riemannMapInv U a + (τ 1 : ℂ))‖ < 2 * collarRadius τ 1 ^ 2 := by
      have htri := norm_add_le (w - f₁ a) (f₁ a - (riemannMapInv U a + (τ 1 : ℂ)))
      rw [sub_add_sub_cancel] at htri
      linarith only [htri, mem_ball_iff_norm.mp hw, hfa, hτ2_sq_ρ1]
    have hw_b3 : w ∈ Metric.ball (τ 1 : ℂ) 3 := by
      rw [mem_ball_iff_norm]
      have htri := norm_add_le (w - (riemannMapInv U a + (τ 1 : ℂ))) (riemannMapInv U a)
      rw [show w - (riemannMapInv U a + (τ 1 : ℂ)) + riemannMapInv U a = w - (τ 1 : ℂ) by ring]
        at htri
      have hS1 := localConstS_mem_Ioo.2
      have hρ1_pos := collarRadius_pos hτ 1
      have hρ1_lt1 := collarRadius_lt_one hτ 1
      nlinarith only [htri, hw_diff, ha_inv_norm, hρ1_small, hS1, hρ1_pos, hρ1_lt1]
    have hr1_lt2 : r₁ < 2 := by
      dsimp [r₁]; linarith only [(midRadius_bounds hτ 1).2, collarRadius_lt_one hτ 1]
    have hγ1_lb : collarRadius τ 1 / 8 ≤ γ₁ := by
      have h1 : (collarRadius τ 1 / 8) * r₁ ≤ collarRadius τ 1 / 4 := by
        nlinarith only [hr1_lt2, collarRadius_pos hτ 1]
      have h2 : collarRadius τ 1 / 4 ≤ 1 + collarRadius τ 1 - r₁ := by
        dsimp [r₁]; rw [midRadius_apply]; linarith only [collarRadius_succ_le_half hτ 1]
      dsimp [γ₁]; rw [scaleGap_apply, div_sub_one hr1_pos.ne', le_div_iff₀ hr1_pos]
      exact h1.trans h2
    have hw_u : (w - (τ 1 : ℂ)) / (r₁ : ℂ) ∈ Metric.ball (riemannMapInv U a / (r₁ : ℂ))
        ((1 / 10 : ℝ) * (1 / 2) * localConstS * γ₁) := by
      rw [mem_ball_iff_norm, ← sub_div, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr1_pos.le, show w - (τ 1 : ℂ) - riemannMapInv U a =
          w - (riemannMapInv U a + (τ 1 : ℂ)) by ring]
      have h1 : 2 * collarRadius τ 1 ^ 2 / r₁ < (1 / 10 : ℝ) * (1 / 2) * localConstS * γ₁ := by
        have hS := localConstS_mem_Ioo.1
        have h200 : 2 * collarRadius τ 1 < localConstS / 200 := by linarith only [hρ1_small]
        have hmul := mul_lt_mul_of_pos_right h200 (collarRadius_pos hτ 1)
        have hr1_div : 2 * collarRadius τ 1 ^ 2 / r₁ ≤ 2 * collarRadius τ 1 ^ 2 :=
          div_le_self (by positivity) hr1_gt1.le
        have hlb : localConstS / 200 * collarRadius τ 1 <
            (1 / 10 : ℝ) * (1 / 2) * localConstS * γ₁ := by
          have hmul2 := mul_le_mul_of_nonneg_left hγ1_lb (show 0 ≤ localConstS / 20 by positivity)
          nlinarith only [hmul2, mul_pos hS (collarRadius_pos hτ 1)]
        linarith only [hr1_div, hmul, hlb]
      exact (div_lt_div_of_pos_right hw_diff hr1_pos).trans h1
    have hg_map := hgi (1 / 2) ⟨by norm_num, by norm_num⟩ a ha hw_u
    have hf_err := h_btau2_lt w hw_b3
    rw [mem_ball_iff_norm] at hg_map ⊢
    have htri := norm_add_le (f₁ w - (r₁ : ℂ) * g₁ ((w - (τ 1 : ℂ)) / (r₁ : ℂ)))
      ((r₁ : ℂ) * g₁ ((w - (τ 1 : ℂ)) / (r₁ : ℂ)) - (-(τ 1 : ℂ)))
    rw [sub_add_sub_cancel] at htri
    have h4t : 1 / (4 * τ 2 ^ 2) < 1 / 4 :=
      div_lt_div_of_pos_left zero_lt_one (by norm_num) (by nlinarith only [hτ2_gt1])
    have h16t : (1 / 2 : ℝ) ^ 2 / (4 * τ 2 ^ 2) < 1 / 4 := by
      rw [show (1 / 2 : ℝ) ^ 2 / (4 * τ 2 ^ 2) = 1 / (16 * τ 2 ^ 2) by ring]
      exact div_lt_div_of_pos_left zero_lt_one (by norm_num) (by nlinarith only [hτ2_gt1])
    linarith only [htri, hf_err, hg_map, h4t, h16t]

end Papers.arxiv_2511_23343

