module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05037.HajlaszSpaces

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Limits of Medians at Infinity and Relative Capacity

This module formalizes the asymptotic behavior of medians on $\kappa$-scaled annuli at infinity and
the variational $(s, p)$-relative capacity for Hajłasz–Sobolev functions on metric measure spaces,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».tendsto_median_annulus_zero_of_inLp`:
  convergence to `0` of medians $m_u(A_{\kappa^j}(O))$ for $u \in L^p(X)$.
* `Papers.«arxiv-2506.05037».setPairSupDist`,
  `Papers.«arxiv-2506.05037».rpow_abs_median_sub_median_le`,
  `Papers.«arxiv-2506.05037».rpow_abs_median_sub_median_le_real`:
  the supremum pairwise distance $D(E, F)$ and the median-difference integral estimate.
* `Papers.«arxiv-2506.05037».exists_tendsto_median_annulus_const`:
  existence and basepoint independence of $\lim_{j \to \infty} m_u(A_{\kappa^j}(O))$ for
  $u \in \dot{M}^{s,p}(X)$ in the regime $sp < \sigma$.
* `Papers.«arxiv-2506.05037».admissibleRelativeCap`, `Papers.«arxiv-2506.05037».relCap`,
  `Papers.«arxiv-2506.05037».relCap_mono_left`,
  `Papers.«arxiv-2506.05037».relCap_le_of_test`,
  `Papers.«arxiv-2506.05037».measure_div_diam_le_relCap`,
  `Papers.«arxiv-2506.05037».relCap_le_measure_div_diam`:
  variational relative capacity $\mathrm{cap}_{s,p}(E, F)$, admissibility, monotonicity, and basic
  measure/diameter bounds.
* `Papers.«arxiv-2506.05037».relCap_superlevel_le`,
  `Papers.«arxiv-2506.05037».relCap_superlevel_real_le`:
  capacitary weak-type estimate for superlevel sets of $|u - m_u(A_{\kappa^j}(O))|$ on scaled
  annuli.

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 5 (`medians at infinity`,
  `lem:median lp cong`, `lem:med_int`, `lem:l4`) and Section 6 (`def:d.relative`, remark,
  `lem:l3`).
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

private lemma two_rpow_lt_top (p : ℝ) : (2 : ℝ≥0∞) ^ p < ⊤ := by
  rcases le_or_gt 0 p with hp | hp
  · exact ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofNat_ne_top
  · exact (ENNReal.rpow_le_one_of_one_le_of_neg one_le_two hp).trans_lt ENNReal.one_lt_top

private lemma ofReal_two_rpow (p : ℝ) : ENNReal.ofReal ((2 : ℝ) ^ p) = (2 : ℝ≥0∞) ^ p := by
  rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma erealAbs_abs_eq (x : EReal) : (erealAbs x).abs = x.abs := by
  cases x <;> simp [erealAbs_coe, EReal.abs_def]

private lemma one_sub_ofReal_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    0 < 1 - ENNReal.ofReal c := by
  rw [show (1 : ℝ≥0∞) - ENNReal.ofReal c = ENNReal.ofReal (1 - c) by
    rw [ENNReal.ofReal_sub _ hc0, ENNReal.ofReal_one]]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hc1)

private lemma one_sub_ofReal_ne_top (c : ℝ) : 1 - ENNReal.ofReal c ≠ ⊤ :=
  (tsub_le_self.trans_lt ENNReal.one_lt_top).ne

/-! ### 1. Pair Supremum Distance and Median Difference Integral Estimate -/

section PairSupDist

variable {X : Type*} [MetricSpace X]

/-- Supremum pairwise distance `D(E, F) = sSup {dist x y | x ∈ E, y ∈ F}` between two sets. -/
def setPairSupDist (E F : Set X) : ℝ :=
  sSup ((fun p : X × X ↦ dist p.1 p.2) '' (E ×ˢ F))

lemma setPairSupDist_def (E F : Set X) :
    setPairSupDist E F = sSup ((fun p : X × X ↦ dist p.1 p.2) '' (E ×ˢ F)) :=
  rfl

/-- The image of `dist` on `E ×ˢ F` is bounded above whenever `E ∪ F` is bounded. -/
theorem bddAbove_dist_image_prod {E F : Set X} (hbdd : Bornology.IsBounded (E ∪ F)) :
    BddAbove ((fun p : X × X ↦ dist p.1 p.2) '' (E ×ˢ F)) := by
  refine ⟨Metric.diam (E ∪ F), ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact Metric.dist_le_diam_of_mem hbdd (Or.inl hx) (Or.inr hy)

/-- Every pairwise distance `dist x y` (`x ∈ E`, `y ∈ F`) is bounded by `setPairSupDist E F` when
`E ∪ F` is bounded. -/
theorem dist_le_setPairSupDist {E F : Set X} (hbdd : Bornology.IsBounded (E ∪ F))
    {x y : X} (hx : x ∈ E) (hy : y ∈ F) : dist x y ≤ setPairSupDist E F :=
  le_csSup (bddAbove_dist_image_prod hbdd) ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- `setPairSupDist E F` is always nonnegative. -/
theorem setPairSupDist_nonneg (E F : Set X) : 0 ≤ setPairSupDist E F := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨⟨x, y⟩, _, rfl⟩
  exact dist_nonneg

/-- Upper bound for `setPairSupDist E F` from a uniform pairwise distance bound `0 ≤ c`. -/
theorem setPairSupDist_le_of_forall_dist_le {E F : Set X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ E, ∀ y ∈ F, dist x y ≤ c) : setPairSupDist E F ≤ c := by
  refine Real.sSup_le ?_ hc
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact h x hx y hy

/-- `setPairSupDist E F` is bounded by `Metric.diam (E ∪ F)` when `E ∪ F` is bounded. -/
theorem setPairSupDist_le_diam {E F : Set X} (hbdd : Bornology.IsBounded (E ∪ F)) :
    setPairSupDist E F ≤ Metric.diam (E ∪ F) :=
  setPairSupDist_le_of_forall_dist_le Metric.diam_nonneg fun _ hx _ hy ↦
    Metric.dist_le_diam_of_mem hbdd (Or.inl hx) (Or.inr hy)

/-- Monotonicity of `setPairSupDist` under set inclusion when the larger union is bounded. -/
theorem setPairSupDist_mono {E₁ E₂ F₁ F₂ : Set X} (hE : E₁ ⊆ E₂) (hF : F₁ ⊆ F₂)
    (hbdd : Bornology.IsBounded (E₂ ∪ F₂)) : setPairSupDist E₁ F₁ ≤ setPairSupDist E₂ F₂ :=
  setPairSupDist_le_of_forall_dist_le (setPairSupDist_nonneg E₂ F₂) fun _ hx _ hy ↦
    dist_le_setPairSupDist hbdd (hE hx) (hF hy)

/-- Ball containment bound `setPairSupDist E F ≤ R₁ + R₂` for `E ⊆ ball O R₁` and
`F ⊆ ball O R₂`. -/
theorem setPairSupDist_le_add_of_subset_ball {O : X} {R₁ R₂ : ℝ} {E F : Set X}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hE : E ⊆ Metric.ball O R₁) (hF : F ⊆ Metric.ball O R₂) :
    setPairSupDist E F ≤ R₁ + R₂ := by
  refine setPairSupDist_le_of_forall_dist_le (add_nonneg hR₁ hR₂) fun x hx y hy ↦ ?_
  have hx' : dist x O < R₁ := Metric.mem_ball.mp (hE hx)
  have hy' : dist y O < R₂ := Metric.mem_ball.mp (hF hy)
  exact (dist_triangle_right x y O).trans (add_le_add hx'.le hy'.le)

/-- Two-center ball containment bound `setPairSupDist E F ≤ R₁ + dist O₁ O₂ + R₂` for
`E ⊆ ball O₁ R₁` and `F ⊆ ball O₂ R₂`. -/
theorem setPairSupDist_le_add_dist_of_subset_ball {O₁ O₂ : X} {R₁ R₂ : ℝ} {E F : Set X}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hE : E ⊆ Metric.ball O₁ R₁) (hF : F ⊆ Metric.ball O₂ R₂) :
    setPairSupDist E F ≤ R₁ + dist O₁ O₂ + R₂ := by
  refine setPairSupDist_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hx' : dist x O₁ < R₁ := Metric.mem_ball.mp (hE hx)
  have hy' : dist y O₂ < R₂ := Metric.mem_ball.mp (hF hy)
  have htri1 : dist x y ≤ dist x O₁ + dist O₁ y := dist_triangle x O₁ y
  have htri2 : dist O₁ y ≤ dist O₁ O₂ + dist O₂ y := dist_triangle O₁ O₂ y
  rw [dist_comm O₂ y] at htri2
  linarith

end PairSupDist

section MedianIntegralEstimate

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

omit [MetricSpace X] in
private lemma setLIntegral_sdiff_null {μ : Measure X} {S N : Set X} (hN : μ N = 0)
    (f : X → ℝ≥0∞) : ∫⁻ x in S \ N, f x ∂μ = ∫⁻ x in S, f x ∂μ := by
  refine le_antisymm (lintegral_mono_set Set.sdiff_subset) ?_
  have hsub : S ⊆ (S \ N) ∪ N := fun x hx ↦ by
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · exact Or.inl ⟨hx, hxN⟩
  calc ∫⁻ x in S, f x ∂μ
      ≤ ∫⁻ x in (S \ N) ∪ N, f x ∂μ := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in S \ N, f x ∂μ) + (∫⁻ x in N, f x ∂μ) := lintegral_union_le f (S \ N) N
    _ = ∫⁻ x in S \ N, f x ∂μ := by rw [setLIntegral_measure_zero N f hN, add_zero]

/-- Median difference `L^p`-average integral estimate for sets of positive finite measure with
bounded union (`0 < s`, `0 < p`). -/
theorem rpow_abs_median_sub_median_le {μ : Measure X} {s p : ℝ} (hs0 : 0 < s)
    (hp : 0 < p) {u : X → EReal} {g : X → ℝ≥0∞} (hg : IsSGradient s μ u g)
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (hF_pos : 0 < μ F) (hF_top : μ F < ⊤)
    (hE_ne : E.Nonempty) (hF_ne : F.Nonempty) (hbdd : Bornology.IsBounded (E ∪ F)) :
    ENNReal.ofReal (|median μ u E - median μ u F| ^ p) ≤
      ENNReal.ofReal (4 * 2 ^ p * setPairSupDist E F ^ (s * p)) *
        (⨍⁻ x in E, g x ^ p ∂μ + ⨍⁻ y in F, g y ^ p ∂μ) := by
  obtain ⟨E_tilde, hE_sub, F_tilde, hF_sub, hEm, hFm, hμE, hμF, hpt_med⟩ :=
    exists_subset_abs_median_sub_median_le hg.inL0 hE hF hE_pos hE_top hF_pos hF_top
  rcases hg with ⟨_, hg_meas, N, hN, hgrad⟩
  let N' : Set X := toMeasurable μ N
  have hN'_sub : N ⊆ N' := subset_toMeasurable μ N
  have hN'_meas : MeasurableSet N' := measurableSet_toMeasurable μ N
  have hN'_null : μ N' = 0 := (measure_toMeasurable N).trans hN
  let E' : Set X := E_tilde \ N'
  let F' : Set X := F_tilde \ N'
  have hE'_meas : MeasurableSet E' := hEm.diff hN'_meas
  have hF'_meas : MeasurableSet F' := hFm.diff hN'_meas
  have hμE' : μ E' = μ E_tilde := measure_sdiff_null hN'_null
  have hμF' : μ F' = μ F_tilde := measure_sdiff_null hN'_null
  obtain ⟨x₀, hx₀⟩ := hE_ne
  obtain ⟨y₀, hy₀⟩ := hF_ne
  have hD_nonneg : 0 ≤ setPairSupDist E F :=
    dist_nonneg.trans (dist_le_setPairSupDist hbdd hx₀ hy₀)
  let c : ℝ≥0∞ := ENNReal.ofReal (|median μ u E - median μ u F| ^ p)
  let D : ℝ≥0∞ := ENNReal.ofReal (2 ^ p * setPairSupDist E F ^ (s * p))
  have hpt : ∀ x ∈ E', ∀ y ∈ F', c ≤ D * (g x ^ p + g y ^ p) := fun x hx y hy ↦ by
    have hxN : x ∉ N := fun h ↦ hx.2 (hN'_sub h)
    have hyN : y ∉ N := fun h ↦ hy.2 (hN'_sub h)
    obtain ⟨hxb, hxt, hyb, hyt, hineq⟩ := hgrad hxN hyN
    have hmed_le : ENNReal.ofReal |median μ u E - median μ u F| ≤
        ENNReal.ofReal |(u x).toReal - (u y).toReal| := by
      have h1 := hpt_med x hx.1 y hy.1
      rwa [← EReal.coe_toReal hxt hxb, ← EReal.coe_toReal hyt hyb, abs_sub_coe] at h1
    have hpow := ENNReal.rpow_le_rpow (hmed_le.trans hineq) hp.le
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg dist_nonneg s) hp.le,
      ← Real.rpow_mul dist_nonneg] at hpow
    have hdist_le : dist x y ^ (s * p) ≤ setPairSupDist E F ^ (s * p) :=
      Real.rpow_le_rpow dist_nonneg
        (dist_le_setPairSupDist hbdd (hE_sub hx.1) (hF_sub hy.1))
        (mul_pos hs0 hp).le
    have hsum_le : (g x + g y) ^ p ≤ (2 : ℝ≥0∞) ^ p * (g x ^ p + g y ^ p) :=
      ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le
    refine hpow.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hdist_le) hsum_le).trans_eq ?_)
    dsimp only [D]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two p), ofReal_two_rpow]
    ring
  have hy_int : ∀ x ∈ E', c * μ F' ≤ D * (g x ^ p * μ F' + ∫⁻ y in F', g y ^ p ∂μ) := by
    intro x hx
    have h1 : c * μ F' = ∫⁻ _ in F', c ∂μ := (setLIntegral_const F' c).symm
    have h2 : ∫⁻ _ in F', c ∂μ ≤ ∫⁻ y in F', D * (g x ^ p + g y ^ p) ∂μ :=
      setLIntegral_mono' hF'_meas fun y hy ↦ hpt x hx y hy
    have h3 : ∫⁻ y in F', D * (g x ^ p + g y ^ p) ∂μ =
        D * (g x ^ p * μ F' + ∫⁻ y in F', g y ^ p ∂μ) := by
      rw [lintegral_const_mul' D _ ENNReal.ofReal_ne_top,
        lintegral_add_left' aemeasurable_const, setLIntegral_const]
    exact h1 ▸ h2.trans_eq h3
  have hxy_int : c * μ F' * μ E' ≤
      D * ((∫⁻ x in E', g x ^ p ∂μ) * μ F' + μ E' * (∫⁻ y in F', g y ^ p ∂μ)) := by
    have h1 : (c * μ F') * μ E' = ∫⁻ _ in E', (c * μ F') ∂μ :=
      (setLIntegral_const E' (c * μ F')).symm
    have h2 : ∫⁻ _ in E', (c * μ F') ∂μ ≤
        ∫⁻ x in E', D * (g x ^ p * μ F' + ∫⁻ y in F', g y ^ p ∂μ) ∂μ :=
      setLIntegral_mono' hE'_meas fun x hx ↦ hy_int x hx
    have h3 : ∫⁻ x in E', D * (g x ^ p * μ F' + ∫⁻ y in F', g y ^ p ∂μ) ∂μ =
        D * ((∫⁻ x in E', g x ^ p ∂μ) * μ F' + μ E' * (∫⁻ y in F', g y ^ p ∂μ)) := by
      rw [lintegral_const_mul' D _ ENNReal.ofReal_ne_top,
        lintegral_add_right' _ aemeasurable_const,
        lintegral_mul_const _ (hg_meas.pow_const p), setLIntegral_const, mul_comm (μ E')]
    exact h1 ▸ h2.trans_eq h3
  have hE'_le_E : μ E' ≤ μ E := hμE'.symm ▸ measure_mono hE_sub
  have hF'_le_F : μ F' ≤ μ F := hμF'.symm ▸ measure_mono hF_sub
  have h_prod : c * (μ E * μ F) ≤
      ENNReal.ofReal (4 * 2 ^ p * setPairSupDist E F ^ (s * p)) *
        ((∫⁻ x in E, g x ^ p ∂μ) * μ F + μ E * (∫⁻ y in F, g y ^ p ∂μ)) := by
    have hμEF_le : μ E * μ F ≤ 4 * (μ F' * μ E') := by
      have h4 : (2 * μ E') * (2 * μ F') = 4 * (μ F' * μ E') := by ring
      rw [← h4]
      exact mul_le_mul' (hμE.trans_eq (by rw [hμE'])) (hμF.trans_eq (by rw [hμF']))
    have h4D : (4 : ℝ≥0∞) * D = ENNReal.ofReal (4 * 2 ^ p * setPairSupDist E F ^ (s * p)) := by
      dsimp only [D]
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
    calc c * (μ E * μ F)
        ≤ c * (4 * (μ F' * μ E')) := mul_le_mul_right hμEF_le c
      _ = 4 * (c * μ F' * μ E') := by ring
      _ ≤ 4 * (D * ((∫⁻ x in E', g x ^ p ∂μ) * μ F' +
            μ E' * (∫⁻ y in F', g y ^ p ∂μ))) := mul_le_mul_right hxy_int 4
      _ = (4 * D) * ((∫⁻ x in E', g x ^ p ∂μ) * μ F' +
            μ E' * (∫⁻ y in F', g y ^ p ∂μ)) := by ring
      _ ≤ ENNReal.ofReal (4 * 2 ^ p * setPairSupDist E F ^ (s * p)) *
            ((∫⁻ x in E, g x ^ p ∂μ) * μ F + μ E * (∫⁻ y in F, g y ^ p ∂μ)) := by
          rw [h4D]
          refine mul_le_mul_right (add_le_add ?_ ?_) _
          · exact mul_le_mul' (lintegral_mono_set (Set.sdiff_subset.trans hE_sub)) hF'_le_F
          · exact mul_le_mul' hE'_le_E (lintegral_mono_set (Set.sdiff_subset.trans hF_sub))
  have hEF_ne0 : μ E * μ F ≠ 0 := mul_ne_zero hE_pos.ne' hF_pos.ne'
  have hEF_top : μ E * μ F ≠ ⊤ := ENNReal.mul_ne_top hE_top.ne hF_top.ne
  have hdiv := ENNReal.div_le_div_right h_prod (μ E * μ F)
  rw [ENNReal.mul_div_cancel_right hEF_ne0 hEF_top] at hdiv
  refine hdiv.trans_eq ?_
  rw [ENNReal.div_eq_inv_mul, mul_left_comm (μ E * μ F)⁻¹, ← ENNReal.div_eq_inv_mul,
    ENNReal.add_div,
    ENNReal.mul_div_mul_right _ _ hF_pos.ne' hF_top.ne,
    ENNReal.mul_div_mul_left _ _ hE_pos.ne' hE_top.ne,
    ← setLAverage_eq, ← setLAverage_eq]

/-- Real-valued median difference `L^p`-average integral estimate when the local gradient integrals
over `E` and `F` are finite (`0 < s`, `0 < p`). -/
theorem rpow_abs_median_sub_median_le_real {μ : Measure X} {s p : ℝ} (hs0 : 0 < s)
    (hp : 0 < p) {u : X → EReal} {g : X → ℝ≥0∞} (hg : IsSGradient s μ u g)
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (hF_pos : 0 < μ F) (hF_top : μ F < ⊤)
    (hE_ne : E.Nonempty) (hF_ne : F.Nonempty) (hbdd : Bornology.IsBounded (E ∪ F))
    (hgE : ∫⁻ x in E, g x ^ p ∂μ < ⊤) (hgF : ∫⁻ y in F, g y ^ p ∂μ < ⊤) :
    |median μ u E - median μ u F| ^ p ≤
      4 * 2 ^ p * setPairSupDist E F ^ (s * p) *
        ((⨍⁻ x in E, g x ^ p ∂μ).toReal + (⨍⁻ y in F, g y ^ p ∂μ).toReal) := by
  have h_enn := rpow_abs_median_sub_median_le hs0 hp hg hE hF hE_pos hE_top hF_pos hF_top
    hE_ne hF_ne hbdd
  have havgE : ⨍⁻ x in E, g x ^ p ∂μ ≠ ⊤ := by
    rw [setLAverage_eq]; exact ENNReal.div_ne_top hgE.ne hE_pos.ne'
  have havgF : ⨍⁻ y in F, g y ^ p ∂μ ≠ ⊤ := by
    rw [setLAverage_eq]; exact ENNReal.div_ne_top hgF.ne hF_pos.ne'
  have hD_nn : 0 ≤ 4 * 2 ^ p * setPairSupDist E F ^ (s * p) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (setPairSupDist_nonneg E F) _)
  have hrhs : ENNReal.ofReal (4 * 2 ^ p * setPairSupDist E F ^ (s * p)) *
      (⨍⁻ x in E, g x ^ p ∂μ + ⨍⁻ y in F, g y ^ p ∂μ) =
      ENNReal.ofReal (4 * 2 ^ p * setPairSupDist E F ^ (s * p) *
        ((⨍⁻ x in E, g x ^ p ∂μ).toReal + (⨍⁻ y in F, g y ^ p ∂μ).toReal)) := by
    have hsum_eq : ⨍⁻ x in E, g x ^ p ∂μ + ⨍⁻ y in F, g y ^ p ∂μ =
        ENNReal.ofReal ((⨍⁻ x in E, g x ^ p ∂μ).toReal + (⨍⁻ y in F, g y ^ p ∂μ).toReal) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal havgE, ENNReal.ofReal_toReal havgF]
    rw [hsum_eq, ← ENNReal.ofReal_mul hD_nn]
  rw [hrhs] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD_nn
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))).mp h_enn

end MedianIntegralEstimate

/-! ### 2. Limits of Medians at Infinity -/

section MedianLimitsAtInfinity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma tendsto_rpow_zero_of_ofReal_le {f : ℕ → ℝ≥0∞} {a : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hbound : ∀ j : ℕ, ENNReal.ofReal (|a j|) ≤ f j ^ (1 / p))
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have hpow : Tendsto (fun j : ℕ ↦ f j ^ (1 / p)) atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hf
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] using ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (hpow.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists_forall_of_atTop
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp ((hbound j).trans_lt (hN j hj))

/-- For any `u ∈ L^p(X)` (`0 < p < ∞`) and basepoint `O : X`, the medians
`median μ u (annulus κ O (κ ^ j))` converge to `0` as `j → ∞`. -/
theorem tendsto_median_annulus_zero_of_inLp {c_μ c_R κ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) {p : ℝ} (hp : 0 < p)
    {u : X → EReal} (hu : InLp p μ u) (O : X) :
    Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 0) := by
  let I : ℝ≥0∞ := ∫⁻ x, (u x).abs ^ p ∂μ
  let d : ℝ≥0∞ := 1 - ENNReal.ofReal c_R
  let B0 : ℝ≥0∞ := μ (Metric.ball O 1)
  have hd_pos : 0 < d := one_sub_ofReal_pos h.c_R_pos.le h.c_R_lt_one
  have hd_top : d ≠ ⊤ := one_sub_ofReal_ne_top c_R
  have hB0_pos : 0 < B0 := h.measure_ball_pos O zero_lt_one
  have hB0_top : B0 < ⊤ := h.measure_ball_lt_top O zero_lt_one
  let C0 : ℝ≥0∞ := d * B0
  have hC0_ne0 : C0 ≠ 0 := mul_ne_zero hd_pos.ne' hB0_pos.ne'
  have hC0_top : C0 ≠ ⊤ := ENNReal.mul_ne_top hd_top hB0_top.ne
  let pref : ℝ≥0∞ := (2 * I) * C0⁻¹
  have hpref_top : pref ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hu.lintegral_rpow_lt_top hp).ne)
    (ENNReal.inv_ne_top.mpr hC0_ne0)
  have hcR_lt1 : ENNReal.ofReal c_R < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr h.c_R_lt_one
  have htend_cR : Tendsto (fun j : ℕ ↦ pref * (ENNReal.ofReal c_R) ^ j) atTop (𝓝 0) := by
    have hp_pow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hcR_lt1
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hp_pow (Or.inr hpref_top)
  refine tendsto_rpow_zero_of_ofReal_le hp (fun j ↦ ?_) htend_cR
  have hκj_pos : 0 < κ ^ j := pow_pos h.κ_pos j
  let A : Set X := annulus κ O (κ ^ j)
  have hmed := abs_median_le_laverage_rpow hu.inL0 (measurableSet_annulus κ O (κ ^ j))
    (h.measure_annulus_pos O hκj_pos) (h.measure_annulus_lt_top O hκj_pos) hp
  have hsub : Metric.ball O (κ ^ j) ⊆ Metric.ball O (κ * κ ^ j) :=
    Metric.ball_subset_ball (le_mul_of_one_le_left hκj_pos.le h.one_lt_κ.le)
  have hA_low : C0 ≤ (ENNReal.ofReal c_R) ^ j * μ A := by
    have hrev := h.measure_ball_le_reverse_pow j O zero_lt_one
    rw [mul_one, ENNReal.ofReal_pow h.c_R_pos.le j] at hrev
    have hcomp := (h.annulus_ball_comparison O hκj_pos).1
    calc C0 = d * B0 := rfl
      _ ≤ d * ((ENNReal.ofReal c_R) ^ j * μ (Metric.ball O (κ ^ j))) :=
          mul_le_mul_right hrev d
      _ = (ENNReal.ofReal c_R) ^ j * (d * μ (Metric.ball O (κ ^ j))) := by ring
      _ ≤ (ENNReal.ofReal c_R) ^ j * (d * μ (Metric.ball O (κ * κ ^ j))) :=
          mul_le_mul_right (mul_le_mul_right (measure_mono hsub) d) _
      _ ≤ (ENNReal.ofReal c_R) ^ j * μ A := mul_le_mul_right hcomp _
  have hμA_inv : (μ A)⁻¹ ≤ C0⁻¹ * (ENNReal.ofReal c_R) ^ j := by
    have hA_pos := h.measure_annulus_pos O hκj_pos
    have hA_top := h.measure_annulus_lt_top O hκj_pos
    have hmul : C0 * (μ A)⁻¹ ≤ (ENNReal.ofReal c_R) ^ j := by
      calc C0 * (μ A)⁻¹ ≤ ((ENNReal.ofReal c_R) ^ j * μ A) * (μ A)⁻¹ :=
            mul_le_mul_left hA_low _
        _ = (ENNReal.ofReal c_R) ^ j * (μ A * (μ A)⁻¹) := mul_assoc _ _ _
        _ = (ENNReal.ofReal c_R) ^ j := by
            rw [ENNReal.mul_inv_cancel hA_pos.ne' hA_top.ne, mul_one]
    calc (μ A)⁻¹ = C0⁻¹ * (C0 * (μ A)⁻¹) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC0_ne0 hC0_top, one_mul]
      _ ≤ C0⁻¹ * (ENNReal.ofReal c_R) ^ j := mul_le_mul_right hmul C0⁻¹
  have havg : 2 * ⨍⁻ x in A, (u x).abs ^ p ∂μ ≤ pref * (ENNReal.ofReal c_R) ^ j := by
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
    calc 2 * ((μ A)⁻¹ * ∫⁻ x in A, (u x).abs ^ p ∂μ)
        ≤ 2 * ((C0⁻¹ * (ENNReal.ofReal c_R) ^ j) * I) :=
          mul_le_mul_right (mul_le_mul' hμA_inv (setLIntegral_le_lintegral _ _)) 2
      _ = pref * (ENNReal.ofReal c_R) ^ j := by dsimp only [pref]; ring
  exact hmed.trans (ENNReal.rpow_le_rpow havg (one_div_nonneg.mpr hp.le))

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma annulus_subset_ball_pow (κ : ℝ) (O : X) (k : ℕ) :
    annulus κ O (κ ^ k) ⊆ Metric.ball O (κ ^ (k + 1)) := by
  simpa only [pow_succ'] using annulus_subset_ball κ O (κ ^ k)

private lemma inv_measure_annulus_pow_le {c_μ c_R κ c_σ σ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (hσ : IteratedReverseDoublingWith c_σ σ μ)
    (O : X) (k : ℕ) :
    (μ (annulus κ O (κ ^ k)))⁻¹ ≤
      (ENNReal.ofReal (c_σ * κ ^ (-σ)) * ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O 1))⁻¹) *
        (ENNReal.ofReal (κ ^ (-σ))) ^ k := by
  have hκ : 1 < κ := h.one_lt_κ
  have hκ_pos : 0 < κ := h.κ_pos
  have hκk_pos : 0 < κ ^ k := pow_pos hκ_pos k
  have hκk1_gt1 : 1 < κ ^ (k + 1) := one_lt_pow₀ hκ (Nat.succ_ne_zero k)
  let d : ℝ≥0∞ := 1 - ENNReal.ofReal c_R
  let B0 : ℝ≥0∞ := μ (Metric.ball O 1)
  have hd_pos : 0 < d := one_sub_ofReal_pos h.c_R_pos.le h.c_R_lt_one
  have hd_top : d ≠ ⊤ := one_sub_ofReal_ne_top c_R
  have hB0_pos : 0 < B0 := h.measure_ball_pos O zero_lt_one
  have hB0_top : B0 < ⊤ := h.measure_ball_lt_top O zero_lt_one
  have hC0_ne0 : d * B0 ≠ 0 := mul_ne_zero hd_pos.ne' hB0_pos.ne'
  have hC0_top : d * B0 ≠ ⊤ := ENNReal.mul_ne_top hd_top hB0_top.ne
  have hrev := hσ.measure_ball_le O zero_lt_one hκk1_gt1
  have hpow_eq : (1 / κ ^ (k + 1)) ^ σ = κ ^ (-σ) * (κ ^ (-σ)) ^ k := by
    rw [one_div, Real.inv_rpow (pow_nonneg hκ_pos.le _),
      ← Real.rpow_natCast _ (k + 1),
      ← Real.rpow_neg (Real.rpow_nonneg hκ_pos.le _),
      ← Real.rpow_mul hκ_pos.le, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Real.rpow_add hκ_pos, mul_comm (k : ℝ) (-σ), Real.rpow_mul hκ_pos.le,
      Real.rpow_natCast, mul_comm]
  rw [hpow_eq] at hrev
  have hcomp := (h.annulus_ball_comparison O hκk_pos).1
  rw [← pow_succ'] at hcomp
  have hA_pos := h.measure_annulus_pos O hκk_pos
  have hA_top := h.measure_annulus_lt_top O hκk_pos
  have hlow : d * B0 ≤ ENNReal.ofReal (c_σ * κ ^ (-σ)) *
      (ENNReal.ofReal (κ ^ (-σ))) ^ k * μ (annulus κ O (κ ^ k)) := by
    have hrev' : B0 ≤ ENNReal.ofReal (c_σ * κ ^ (-σ)) * (ENNReal.ofReal (κ ^ (-σ))) ^ k *
        μ (Metric.ball O (κ ^ (k + 1))) := by
      refine hrev.trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hκ_pos.le _),
        ENNReal.ofReal_pow (Real.rpow_nonneg hκ_pos.le _),
        ← mul_assoc, ← ENNReal.ofReal_mul hσ.c_σ_pos.le]
    calc d * B0
        ≤ d * (ENNReal.ofReal (c_σ * κ ^ (-σ)) * (ENNReal.ofReal (κ ^ (-σ))) ^ k *
            μ (Metric.ball O (κ ^ (k + 1)))) := mul_le_mul_right hrev' d
      _ = ENNReal.ofReal (c_σ * κ ^ (-σ)) * (ENNReal.ofReal (κ ^ (-σ))) ^ k *
            (d * μ (Metric.ball O (κ ^ (k + 1)))) := by ring
      _ ≤ ENNReal.ofReal (c_σ * κ ^ (-σ)) * (ENNReal.ofReal (κ ^ (-σ))) ^ k *
            μ (annulus κ O (κ ^ k)) := mul_le_mul_right hcomp _
  have hmul : (d * B0) * (μ (annulus κ O (κ ^ k)))⁻¹ ≤
      ENNReal.ofReal (c_σ * κ ^ (-σ)) * (ENNReal.ofReal (κ ^ (-σ))) ^ k := by
    calc (d * B0) * (μ (annulus κ O (κ ^ k)))⁻¹
        ≤ (ENNReal.ofReal (c_σ * κ ^ (-σ)) * (ENNReal.ofReal (κ ^ (-σ))) ^ k *
            μ (annulus κ O (κ ^ k))) * (μ (annulus κ O (κ ^ k)))⁻¹ :=
          mul_le_mul_left hlow _
      _ = ENNReal.ofReal (c_σ * κ ^ (-σ)) * (ENNReal.ofReal (κ ^ (-σ))) ^ k *
            (μ (annulus κ O (κ ^ k)) * (μ (annulus κ O (κ ^ k)))⁻¹) := mul_assoc _ _ _
      _ = ENNReal.ofReal (c_σ * κ ^ (-σ)) * (ENNReal.ofReal (κ ^ (-σ))) ^ k := by
          rw [ENNReal.mul_inv_cancel hA_pos.ne' hA_top.ne, mul_one]
  calc (μ (annulus κ O (κ ^ k)))⁻¹
      = (d * B0)⁻¹ * ((d * B0) * (μ (annulus κ O (κ ^ k)))⁻¹) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hC0_ne0 hC0_top, one_mul]
    _ ≤ (d * B0)⁻¹ * (ENNReal.ofReal (c_σ * κ ^ (-σ)) * (ENNReal.ofReal (κ ^ (-σ))) ^ k) :=
        mul_le_mul_right hmul _
    _ = (ENNReal.ofReal (c_σ * κ ^ (-σ)) * (d * B0)⁻¹) * (ENNReal.ofReal (κ ^ (-σ))) ^ k := by
        ring

private lemma annulus_pair_rpow_bound {c_μ c_R κ c_σ σ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (hσ : IteratedReverseDoublingWith c_σ σ μ)
    {s p : ℝ} (hs0 : 0 < s) (hp : 0 < p) {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g)
    (O₁ O₂ : X) (k₁ k₂ : ℕ) {M : ℝ} (hM_pos : 0 < M)
    (hdist : setPairSupDist (annulus κ O₁ (κ ^ k₁)) (annulus κ O₂ (κ ^ k₂)) ≤
      M * κ ^ k₁) :
    ENNReal.ofReal (|median μ u (annulus κ O₁ (κ ^ k₁)) -
        median μ u (annulus κ O₂ (κ ^ k₂))| ^ p) ≤
      ENNReal.ofReal (4 * 2 ^ p * M ^ (s * p)) *
        (ENNReal.ofReal (c_σ * κ ^ (-σ)) *
          ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O₁ 1))⁻¹ * (ENNReal.ofReal (κ ^ (-σ))) ^ k₁ +
         ENNReal.ofReal (c_σ * κ ^ (-σ)) *
          ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O₂ 1))⁻¹ * (ENNReal.ofReal (κ ^ (-σ))) ^ k₂) *
        (∫⁻ x, g x ^ p ∂μ) * (ENNReal.ofReal (κ ^ (s * p))) ^ k₁ := by
  have hκ_pos : 0 < κ := h.κ_pos
  have hk₁_pos : 0 < κ ^ k₁ := pow_pos hκ_pos k₁
  have hk₂_pos : 0 < κ ^ k₂ := pow_pos hκ_pos k₂
  let A₁ : Set X := annulus κ O₁ (κ ^ k₁)
  let A₂ : Set X := annulus κ O₂ (κ ^ k₂)
  have hA₁_m : MeasurableSet A₁ := measurableSet_annulus κ O₁ (κ ^ k₁)
  have hA₂_m : MeasurableSet A₂ := measurableSet_annulus κ O₂ (κ ^ k₂)
  have hA₁_pos := h.measure_annulus_pos O₁ hk₁_pos
  have hA₁_top := h.measure_annulus_lt_top O₁ hk₁_pos
  have hA₂_pos := h.measure_annulus_pos O₂ hk₂_pos
  have hA₂_top := h.measure_annulus_lt_top O₂ hk₂_pos
  have hA₁_ne : A₁.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hem ↦ by
    change 0 < μ A₁ at hA₁_pos
    rw [hem, measure_empty] at hA₁_pos
    exact lt_irrefl 0 hA₁_pos
  have hA₂_ne : A₂.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hem ↦ by
    change 0 < μ A₂ at hA₂_pos
    rw [hem, measure_empty] at hA₂_pos
    exact lt_irrefl 0 hA₂_pos
  have hbdd : Bornology.IsBounded (A₁ ∪ A₂) :=
    (isBounded_annulus κ O₁ (κ ^ k₁)).union (isBounded_annulus κ O₂ (κ ^ k₂))
  have hmed := rpow_abs_median_sub_median_le hs0 hp hg hA₁_m hA₂_m hA₁_pos hA₁_top
    hA₂_pos hA₂_top hA₁_ne hA₂_ne hbdd
  have hD_le : ENNReal.ofReal (4 * 2 ^ p * setPairSupDist A₁ A₂ ^ (s * p)) ≤
      ENNReal.ofReal (4 * 2 ^ p * M ^ (s * p)) * (ENNReal.ofReal (κ ^ (s * p))) ^ k₁ := by
    have hsp_nonneg : 0 ≤ s * p := (mul_pos hs0 hp).le
    have hpow_le : setPairSupDist A₁ A₂ ^ (s * p) ≤ (M * κ ^ k₁) ^ (s * p) :=
      Real.rpow_le_rpow (setPairSupDist_nonneg A₁ A₂) hdist hsp_nonneg
    have hpow_eq : (M * κ ^ k₁) ^ (s * p) = M ^ (s * p) * (κ ^ (s * p)) ^ k₁ := by
      rw [Real.mul_rpow hM_pos.le (pow_nonneg hκ_pos.le k₁),
        ← Real.rpow_natCast _ k₁, ← Real.rpow_mul hκ_pos.le, mul_comm (k₁ : ℝ) (s * p),
        Real.rpow_mul hκ_pos.le, Real.rpow_natCast]
    calc ENNReal.ofReal (4 * 2 ^ p * setPairSupDist A₁ A₂ ^ (s * p))
        ≤ ENNReal.ofReal (4 * 2 ^ p * M ^ (s * p) * (κ ^ (s * p)) ^ k₁) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hmul := mul_le_mul_of_nonneg_left (hpow_le.trans_eq hpow_eq)
            (by positivity : (0 : ℝ) ≤ 4 * 2 ^ p)
          simpa only [mul_assoc] using hmul
      _ = ENNReal.ofReal (4 * 2 ^ p * M ^ (s * p)) * (ENNReal.ofReal (κ ^ (s * p))) ^ k₁ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Real.rpow_nonneg hκ_pos.le _)]
  have havg₁ : ⨍⁻ x in A₁, g x ^ p ∂μ ≤
      (ENNReal.ofReal (c_σ * κ ^ (-σ)) *
        ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O₁ 1))⁻¹ * (ENNReal.ofReal (κ ^ (-σ))) ^ k₁) *
        ∫⁻ x, g x ^ p ∂μ := by
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
    exact mul_le_mul' (inv_measure_annulus_pow_le h hσ O₁ k₁) (setLIntegral_le_lintegral _ _)
  have havg₂ : ⨍⁻ y in A₂, g y ^ p ∂μ ≤
      (ENNReal.ofReal (c_σ * κ ^ (-σ)) *
        ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O₂ 1))⁻¹ * (ENNReal.ofReal (κ ^ (-σ))) ^ k₂) *
        ∫⁻ x, g x ^ p ∂μ := by
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
    exact mul_le_mul' (inv_measure_annulus_pow_le h hσ O₂ k₂) (setLIntegral_le_lintegral _ _)
  have hsum_avg : ⨍⁻ x in A₁, g x ^ p ∂μ + ⨍⁻ y in A₂, g y ^ p ∂μ ≤
      (ENNReal.ofReal (c_σ * κ ^ (-σ)) *
        ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O₁ 1))⁻¹ * (ENNReal.ofReal (κ ^ (-σ))) ^ k₁ +
       ENNReal.ofReal (c_σ * κ ^ (-σ)) *
        ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O₂ 1))⁻¹ * (ENNReal.ofReal (κ ^ (-σ))) ^ k₂) *
        ∫⁻ x, g x ^ p ∂μ := by
    rw [add_mul]
    exact add_le_add havg₁ havg₂
  calc ENNReal.ofReal (|median μ u A₁ - median μ u A₂| ^ p)
      ≤ ENNReal.ofReal (4 * 2 ^ p * setPairSupDist A₁ A₂ ^ (s * p)) *
          (⨍⁻ x in A₁, g x ^ p ∂μ + ⨍⁻ y in A₂, g y ^ p ∂μ) := hmed
    _ ≤ (ENNReal.ofReal (4 * 2 ^ p * M ^ (s * p)) * (ENNReal.ofReal (κ ^ (s * p))) ^ k₁) *
          ((ENNReal.ofReal (c_σ * κ ^ (-σ)) *
            ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O₁ 1))⁻¹ *
              (ENNReal.ofReal (κ ^ (-σ))) ^ k₁ +
           ENNReal.ofReal (c_σ * κ ^ (-σ)) *
            ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O₂ 1))⁻¹ *
              (ENNReal.ofReal (κ ^ (-σ))) ^ k₂) *
            ∫⁻ x, g x ^ p ∂μ) := mul_le_mul' hD_le hsum_avg
    _ = ENNReal.ofReal (4 * 2 ^ p * M ^ (s * p)) *
          (ENNReal.ofReal (c_σ * κ ^ (-σ)) *
            ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O₁ 1))⁻¹ *
              (ENNReal.ofReal (κ ^ (-σ))) ^ k₁ +
           ENNReal.ofReal (c_σ * κ ^ (-σ)) *
            ((1 - ENNReal.ofReal c_R) * μ (Metric.ball O₂ 1))⁻¹ *
              (ENNReal.ofReal (κ ^ (-σ))) ^ k₂) *
          (∫⁻ x, g x ^ p ∂μ) * (ENNReal.ofReal (κ ^ (s * p))) ^ k₁ := by ring

/-- For `u ∈ \dot{M}^{s,p}(X)` with `0 < s`, `0 < p < ∞`, and `s * p < σ`, the medians
`median μ u (annulus κ O (κ ^ j))` converge to a finite real limit `c` independent of the
basepoint `O : X`. -/
theorem exists_tendsto_median_annulus_const {c_μ c_R κ c_σ σ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (hσ : IteratedReverseDoublingWith c_σ σ μ)
    {s p : ℝ} (hs0 : 0 < s) (hp : 0 < p) (hsp : s * p < σ)
    {u : X → EReal} (hu : MemDotHajlasz s p μ u) :
    ∃ c : ℝ, ∀ O : X, Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c) := by
  rcases hu with ⟨_, g, hg, hg_lp⟩
  have hI_lt_top : ∫⁻ x, g x ^ p ∂μ < ⊤ := (lpQuasiNorm_lt_top_iff hp).mp hg_lp
  have hκ_pos : 0 < κ := h.κ_pos
  have hκ_gt1 : 1 < κ := h.one_lt_κ
  have h_rate_neg : s * p - σ < 0 := sub_neg.mpr hsp
  have h_r_lt1 : κ ^ ((s * p - σ) / p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hκ_gt1 (div_neg_of_neg_of_pos h_rate_neg hp)
  have h_r_nonneg : 0 ≤ κ ^ ((s * p - σ) / p) := Real.rpow_nonneg hκ_pos.le _
  have h_sp_σ_prod : ENNReal.ofReal (κ ^ (s * p)) * ENNReal.ofReal (κ ^ (-σ)) =
      ENNReal.ofReal (κ ^ (s * p - σ)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hκ_pos.le _), ← Real.rpow_add hκ_pos,
      ← sub_eq_add_neg]
  have h_single_lim : ∀ O : X, ∃ L : ℝ,
      Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 L) := by
    intro O
    let f : ℕ → ℝ := fun j ↦ median μ u (annulus κ O (κ ^ j))
    let d : ℝ≥0∞ := 1 - ENNReal.ofReal c_R
    have hd_pos : 0 < d := one_sub_ofReal_pos h.c_R_pos.le h.c_R_lt_one
    have hB0_pos : 0 < μ (Metric.ball O 1) := h.measure_ball_pos O zero_lt_one
    have hC0_ne0 : d * μ (Metric.ball O 1) ≠ 0 := mul_ne_zero hd_pos.ne' hB0_pos.ne'
    let M : ℝ := 2 * κ ^ 2
    have hM_pos : 0 < M := by positivity
    let K : ℝ≥0∞ := ENNReal.ofReal (4 * 2 ^ p * M ^ (s * p)) *
      (ENNReal.ofReal (c_σ * κ ^ (-σ)) * (d * μ (Metric.ball O 1))⁻¹ *
        (1 + ENNReal.ofReal (κ ^ (-σ)))) * ∫⁻ x, g x ^ p ∂μ
    have hK_top : K ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hI_lt_top.ne
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.mpr hC0_ne0)) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
          ENNReal.ofReal_ne_top⟩)
    let C : ℝ := (K ^ (1 / p)).toReal
    have hcauchy : CauchySeq f := by
      refine cauchySeq_of_summable_dist ?_
      have hsumm : Summable fun k : ℕ ↦ C * (κ ^ ((s * p - σ) / p)) ^ k :=
        (summable_geometric_of_lt_one h_r_nonneg h_r_lt1).mul_left C
      refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hsumm
      rw [Real.dist_eq]
      have hdist_le : setPairSupDist (annulus κ O (κ ^ k)) (annulus κ O (κ ^ (k + 1))) ≤
          M * κ ^ k := by
        have hsub1 : annulus κ O (κ ^ k) ⊆ Metric.ball O (κ ^ (k + 2)) :=
          (annulus_subset_ball_pow κ O k).trans
            (Metric.ball_subset_ball (by
              rw [pow_succ κ (k + 1)]
              exact le_mul_of_one_le_right (pow_nonneg hκ_pos.le _) hκ_gt1.le))
        have hsub2 : annulus κ O (κ ^ (k + 1)) ⊆ Metric.ball O (κ ^ (k + 2)) :=
          annulus_subset_ball_pow κ O (k + 1)
        refine (setPairSupDist_le_add_of_subset_ball (by positivity) (by positivity)
          hsub1 hsub2).trans_eq ?_
        dsimp only [M]; ring
      have hpair := annulus_pair_rpow_bound h hσ hs0 hp hg O O k (k + 1) hM_pos hdist_le
      have hpair' : ENNReal.ofReal (|f k - f (k + 1)| ^ p) ≤
          K * (ENNReal.ofReal (κ ^ (s * p - σ))) ^ k := by
        refine hpair.trans_eq ?_
        have hpow_succ : (ENNReal.ofReal (κ ^ (-σ))) ^ (k + 1) =
            (ENNReal.ofReal (κ ^ (-σ))) ^ k * ENNReal.ofReal (κ ^ (-σ)) := pow_succ _ k
        rw [hpow_succ]
        calc ENNReal.ofReal (4 * 2 ^ p * M ^ (s * p)) *
              (ENNReal.ofReal (c_σ * κ ^ (-σ)) * (d * μ (Metric.ball O 1))⁻¹ *
                (ENNReal.ofReal (κ ^ (-σ))) ^ k +
               ENNReal.ofReal (c_σ * κ ^ (-σ)) * (d * μ (Metric.ball O 1))⁻¹ *
                ((ENNReal.ofReal (κ ^ (-σ))) ^ k * ENNReal.ofReal (κ ^ (-σ)))) *
              (∫⁻ x, g x ^ p ∂μ) * (ENNReal.ofReal (κ ^ (s * p))) ^ k
            = K * ((ENNReal.ofReal (κ ^ (s * p))) ^ k * (ENNReal.ofReal (κ ^ (-σ))) ^ k) := by
              dsimp only [K]; ring
          _ = K * (ENNReal.ofReal (κ ^ (s * p - σ))) ^ k := by
              rw [← mul_pow, h_sp_σ_prod]
      have hrpow := ENNReal.rpow_le_rpow hpair' (one_div_nonneg.mpr hp.le)
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
            (one_div_nonneg.mpr hp.le),
        ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
        ← ENNReal.rpow_natCast _ k, ← ENNReal.rpow_mul, mul_comm (k : ℝ) (1 / p),
        ENNReal.rpow_mul, ENNReal.rpow_natCast,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hκ_pos.le _)
          (one_div_nonneg.mpr hp.le),
        ← Real.rpow_mul hκ_pos.le, mul_one_div,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg hκ_pos.le _)] at hrpow
      have hK_root_top : K ^ (1 / p) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp.le) hK_top
      rw [← ENNReal.ofReal_toReal hK_root_top,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hrpow
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hrpow
    exact cauchySeq_tendsto_of_complete hcauchy
  choose L hL using h_single_lim
  obtain ⟨O₀⟩ := h.nonempty
  refine ⟨L O₀, fun O ↦ ?_⟩
  suffices h_eq : L O = L O₀ by rw [← h_eq]; exact hL O
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (dist O O₀) hκ_gt1
  let d : ℝ≥0∞ := 1 - ENNReal.ofReal c_R
  have hd_pos : 0 < d := one_sub_ofReal_pos h.c_R_pos.le h.c_R_lt_one
  have hB₁_pos : 0 < μ (Metric.ball O 1) := h.measure_ball_pos O zero_lt_one
  have hB₂_pos : 0 < μ (Metric.ball O₀ 1) := h.measure_ball_pos O₀ zero_lt_one
  let M : ℝ := 3 * κ
  have hM_pos : 0 < M := by positivity
  let K : ℝ≥0∞ := ENNReal.ofReal (4 * 2 ^ p * M ^ (s * p)) *
    (ENNReal.ofReal (c_σ * κ ^ (-σ)) * (d * μ (Metric.ball O 1))⁻¹ +
     ENNReal.ofReal (c_σ * κ ^ (-σ)) * (d * μ (Metric.ball O₀ 1))⁻¹) *
    ∫⁻ x, g x ^ p ∂μ
  have hK_top : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hI_lt_top.ne
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr
        (mul_ne_zero hd_pos.ne' hB₁_pos.ne')),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr
        (mul_ne_zero hd_pos.ne' hB₂_pos.ne'))⟩
  have h_rate_lt1 : ENNReal.ofReal (κ ^ (s * p - σ)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hκ_gt1 h_rate_neg)
  have htend_rhs : Tendsto (fun j : ℕ ↦ K * (ENNReal.ofReal (κ ^ (s * p - σ))) ^ j)
      atTop (𝓝 0) := by
    have hp_pow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h_rate_lt1
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hp_pow (Or.inr hK_top)
  have h_diff_zero : Tendsto
      (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j)) - median μ u (annulus κ O₀ (κ ^ j)))
      atTop (𝓝 0) := by
    have htend_tail : Tendsto
        (fun j : ℕ ↦ K * (ENNReal.ofReal (κ ^ (s * p - σ))) ^ (j + J)) atTop (𝓝 0) :=
      htend_rhs.comp (tendsto_add_atTop_nat J)
    have h_shift : Tendsto (fun j : ℕ ↦
        median μ u (annulus κ O (κ ^ (j + J))) - median μ u (annulus κ O₀ (κ ^ (j + J))))
        atTop (𝓝 0) := by
      refine tendsto_rpow_zero_of_ofReal_le hp (fun j ↦ ?_) htend_tail
      let k : ℕ := j + J
      have hdist_OO : dist O O₀ ≤ κ ^ k := by
        refine hJ.le.trans ?_
        exact pow_le_pow_right₀ hκ_gt1.le (Nat.le_add_left J j)
      have hdist_le : setPairSupDist (annulus κ O (κ ^ k)) (annulus κ O₀ (κ ^ k)) ≤
          M * κ ^ k := by
        have hsub1 := annulus_subset_ball_pow κ O k
        have hsub2 := annulus_subset_ball_pow κ O₀ k
        refine (setPairSupDist_le_add_dist_of_subset_ball (by positivity) (by positivity)
          hsub1 hsub2).trans ?_
        have hpow : κ ^ (k + 1) = κ * κ ^ k := pow_succ' κ k
        have hle_k : κ ^ k ≤ κ * κ ^ k := le_mul_of_one_le_left (pow_nonneg hκ_pos.le k) hκ_gt1.le
        dsimp only [M]
        linarith
      have hpair := annulus_pair_rpow_bound h hσ hs0 hp hg O O₀ k k hM_pos hdist_le
      have hpair' : ENNReal.ofReal
          (|median μ u (annulus κ O (κ ^ k)) - median μ u (annulus κ O₀ (κ ^ k))| ^ p) ≤
          K * (ENNReal.ofReal (κ ^ (s * p - σ))) ^ k := by
        refine hpair.trans_eq ?_
        calc ENNReal.ofReal (4 * 2 ^ p * M ^ (s * p)) *
              (ENNReal.ofReal (c_σ * κ ^ (-σ)) * (d * μ (Metric.ball O 1))⁻¹ *
                (ENNReal.ofReal (κ ^ (-σ))) ^ k +
               ENNReal.ofReal (c_σ * κ ^ (-σ)) * (d * μ (Metric.ball O₀ 1))⁻¹ *
                (ENNReal.ofReal (κ ^ (-σ))) ^ k) *
              (∫⁻ x, g x ^ p ∂μ) * (ENNReal.ofReal (κ ^ (s * p))) ^ k
            = K * ((ENNReal.ofReal (κ ^ (s * p))) ^ k * (ENNReal.ofReal (κ ^ (-σ))) ^ k) := by
              dsimp only [K]; ring
          _ = K * (ENNReal.ofReal (κ ^ (s * p - σ))) ^ k := by
              rw [← mul_pow, h_sp_σ_prod]
      have hrpow := ENNReal.rpow_le_rpow hpair' (one_div_nonneg.mpr hp.le)
      rwa [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
            (one_div_nonneg.mpr hp.le),
        ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
    rwa [← tendsto_add_atTop_iff_nat J]
  have h_diff_L : Tendsto
      (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j)) - median μ u (annulus κ O₀ (κ ^ j)))
      atTop (𝓝 (L O - L O₀)) :=
    (hL O).sub (hL O₀)
  exact sub_eq_zero.mp (tendsto_nhds_unique h_diff_L h_diff_zero)

/-- Corollary of `exists_tendsto_median_annulus_const` using the canonical iterated reverse
doubling exponent `σ = -Real.logb κ c_R` derived from the standing assumptions. -/
theorem exists_tendsto_median_annulus_const_of_lt_neg_logb {c_μ c_R κ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hs0 : 0 < s)
    (hp : 0 < p) (hsp : s * p < -Real.logb κ c_R) {u : X → EReal}
    (hu : MemDotHajlasz s p μ u) :
    ∃ c : ℝ, ∀ O : X, Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c) :=
  exists_tendsto_median_annulus_const h h.iteratedReverseDoublingWith hs0 hp hsp hu

end MedianLimitsAtInfinity

/-! ### 3. Relative Capacity -/

section RelativeCapacity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The admissible test-function class `\mathcal{A}_{s,p}(E)` for the relative capacity
`relCap s p μ E F`: `M^{s,p}`-quasicontinuous functions in `\dot{M}^{s,p}(X)` satisfying `1 ≤ v`
everywhere on `E`. -/
def admissibleRelativeCap (s p : ℝ) (μ : Measure X) (E : Set X) : Set (X → EReal) :=
  {v | MemDotHajlasz s p μ v ∧ IsMSpQuasicontinuous s p μ v ∧ ∀ x ∈ E, (1 : EReal) ≤ v x}

lemma admissibleRelativeCap_def (s p : ℝ) (μ : Measure X) (E : Set X) :
    admissibleRelativeCap s p μ E =
      {v | MemDotHajlasz s p μ v ∧ IsMSpQuasicontinuous s p μ v ∧ ∀ x ∈ E, (1 : EReal) ≤ v x} :=
  rfl

@[simp, grind =]
lemma mem_admissibleRelativeCap_iff {s p : ℝ} {μ : Measure X} {E : Set X} {v : X → EReal} :
    v ∈ admissibleRelativeCap s p μ E ↔
      MemDotHajlasz s p μ v ∧ IsMSpQuasicontinuous s p μ v ∧ ∀ x ∈ E, (1 : EReal) ≤ v x :=
  Iff.rfl

/-- The constant function `1` is admissible for `relCap s p μ E F` whenever `0 < p`. -/
theorem one_mem_admissibleRelativeCap {s p : ℝ} (hp : 0 < p) (μ : Measure X) (E : Set X) :
    (fun _ ↦ (1 : EReal)) ∈ admissibleRelativeCap s p μ E :=
  ⟨MemDotHajlasz.const hp μ 1, IsMSpQuasicontinuous.const hp μ 1, fun _ _ ↦ le_rfl⟩

/-- Antitonicity of the admissible test-function class under set inclusion. -/
theorem admissibleRelativeCap_mono {s p : ℝ} {μ : Measure X} {E₁ E₂ : Set X} (hE : E₁ ⊆ E₂) :
    admissibleRelativeCap s p μ E₂ ⊆ admissibleRelativeCap s p μ E₁ :=
  fun _ hv ↦ ⟨hv.1, hv.2.1, fun x hx ↦ hv.2.2 x (hE hx)⟩

/-- Every `v ∈ admissibleRelativeCap s p μ E` admits an `s`-gradient with finite `L^p(F)`-integral
whenever `0 < p`. -/
theorem exists_isSGradient_lintegral_lt_top_of_mem_admissibleRelativeCap {s p : ℝ} (hp : 0 < p)
    {μ : Measure X} {E F : Set X} {v : X → EReal} (hv : v ∈ admissibleRelativeCap s p μ E) :
    ∃ g : X → ℝ≥0∞, IsSGradient s μ v g ∧ ∫⁻ x in F, g x ^ p ∂μ < ⊤ := by
  obtain ⟨_, g, hg, hg_lp⟩ := hv.1
  exact ⟨g, hg, (setLIntegral_le_lintegral F _).trans_lt ((lpQuasiNorm_lt_top_iff hp).mp hg_lp)⟩

/-- The relative capacity `\mathrm{cap}_{s,p}(E, F)` of `E` inside `F`:
`inf_{v ∈ \mathcal{A}_{s,p}(E)} (‖v‖_{L^p(F)}^p / diam(F)^{sp} + inf_{g ∈ D_s(v)} ‖g‖_{L^p(F)}^p)`.
Intended for measurable sets `F` with `0 < Metric.diam F < ∞` and `E ⊆ F`. -/
def relCap (s p : ℝ) (μ : Measure X) (E F : Set X) : ℝ≥0∞ :=
  sInf { r | ∃ v ∈ admissibleRelativeCap s p μ E,
    r = (∫⁻ x in F, (v x).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam F ^ (s * p)) +
      sInf { gnorm | ∃ g, IsSGradient s μ v g ∧ gnorm = ∫⁻ x in F, g x ^ p ∂μ } }

lemma relCap_def (s p : ℝ) (μ : Measure X) (E F : Set X) :
    relCap s p μ E F =
      sInf { r | ∃ v ∈ admissibleRelativeCap s p μ E,
        r = (∫⁻ x in F, (v x).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam F ^ (s * p)) +
          sInf { gnorm | ∃ g, IsSGradient s μ v g ∧ gnorm = ∫⁻ x in F, g x ^ p ∂μ } } :=
  rfl

/-- Monotonicity of `relCap` in its first set argument. -/
theorem relCap_mono_left {s p : ℝ} {μ : Measure X} {E₁ E₂ F : Set X} (hE : E₁ ⊆ E₂) :
    relCap s p μ E₁ F ≤ relCap s p μ E₂ F := by
  refine sInf_le_sInf ?_
  rintro r ⟨v, hv, rfl⟩
  exact ⟨v, admissibleRelativeCap_mono hE hv, rfl⟩

/-- Upper bound for `relCap` from any admissible function `v`. -/
theorem relCap_le_of_admissible {s p : ℝ} {μ : Measure X} {E F : Set X} {v : X → EReal}
    (hv : v ∈ admissibleRelativeCap s p μ E) :
    relCap s p μ E F ≤
      (∫⁻ x in F, (v x).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam F ^ (s * p)) +
        sInf { gnorm | ∃ g, IsSGradient s μ v g ∧ gnorm = ∫⁻ x in F, g x ^ p ∂μ } :=
  sInf_le ⟨v, hv, rfl⟩

/-- Upper bound for `relCap` from any admissible function `v` and any `s`-gradient `g` of `v`. -/
theorem relCap_le_of_test {s p : ℝ} {μ : Measure X} {E F : Set X} {v : X → EReal}
    {g : X → ℝ≥0∞} (hv : v ∈ admissibleRelativeCap s p μ E) (hg : IsSGradient s μ v g) :
    relCap s p μ E F ≤
      (∫⁻ x in F, (v x).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam F ^ (s * p)) +
        ∫⁻ x in F, g x ^ p ∂μ :=
  (relCap_le_of_admissible hv).trans (add_le_add le_rfl (sInf_le ⟨g, hg, rfl⟩))

/-- The relative capacity of the empty set is `0`. -/
@[simp]
theorem relCap_empty {s p : ℝ} (hp : 0 < p) (μ : Measure X) (F : Set X) :
    relCap s p μ ∅ F = 0 := by
  have hv : (fun _ : X ↦ (0 : EReal)) ∈ admissibleRelativeCap s p μ ∅ :=
    ⟨MemDotHajlasz.const hp μ 0, IsMSpQuasicontinuous.const hp μ 0, fun _ hx ↦ hx.elim⟩
  have hle := relCap_le_of_test (F := F) hv (IsSGradient.const s μ 0)
  have h0_v : ∫⁻ _ in F, ((0 : EReal)).abs ^ p ∂μ = 0 := by
    simp [ENNReal.zero_rpow_of_pos hp]
  have h0_g : ∫⁻ x in F, (0 : X → ℝ≥0∞) x ^ p ∂μ = 0 := by
    simp [ENNReal.zero_rpow_of_pos hp]
  rw [h0_v, h0_g, ENNReal.zero_div, zero_add] at hle
  exact le_antisymm hle bot_le

/-- Upper bound `relCap s p μ E F ≤ μ F / ENNReal.ofReal (Metric.diam F ^ (s * p))`. -/
theorem relCap_le_measure_div_diam {s p : ℝ} (hp : 0 < p) (μ : Measure X) (E F : Set X) :
    relCap s p μ E F ≤ μ F / ENNReal.ofReal (Metric.diam F ^ (s * p)) := by
  have hle := relCap_le_of_test (F := F) (one_mem_admissibleRelativeCap (s := s) hp μ E)
    (IsSGradient.const s μ 1)
  have h1_v : ∫⁻ _ in F, ((1 : EReal)).abs ^ p ∂μ = μ F := by
    rw [show ((1 : EReal)).abs = 1 from by
      rw [← EReal.coe_one, EReal.abs_def, abs_one, ENNReal.ofReal_one],
      ENNReal.one_rpow, setLIntegral_one]
  have h0_g : ∫⁻ x in F, (0 : X → ℝ≥0∞) x ^ p ∂μ = 0 := by
    simp [ENNReal.zero_rpow_of_pos hp]
  simpa only [h1_v, h0_g, add_zero] using hle

/-- Finiteness of `relCap s p μ E F` when `0 < p`, `0 < Metric.diam F`, and `μ F < ⊤`. -/
theorem relCap_lt_top {s p : ℝ} (hp : 0 < p) {μ : Measure X} {E F : Set X}
    (hF_diam : 0 < Metric.diam F) (hF_top : μ F < ⊤) :
    relCap s p μ E F < ⊤ := by
  have hdiam_pos : ENNReal.ofReal (Metric.diam F ^ (s * p)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hF_diam (s * p))).ne'
  exact (relCap_le_measure_div_diam hp μ E F).trans_lt
    (ENNReal.div_lt_top hF_top.ne hdiam_pos)

/-- Finiteness of `relCap s p μ E F` under the standing metric measure assumptions when
`0 < Metric.diam F`. -/
theorem relCap_lt_top_of_isStanding [OpensMeasurableSpace X] {c_μ c_R κ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hp : 0 < p) {E F : Set X}
    (hF_diam : 0 < Metric.diam F) (hF_bdd : Bornology.IsBounded F) :
    relCap s p μ E F < ⊤ := by
  by_cases hF_ne : F.Nonempty
  · obtain ⟨x₀, _⟩ := hF_ne
    let R : ℝ := Metric.diam F + 1
    have hR_pos : 0 < R := by positivity [Metric.diam_nonneg (s := F)]
    have hsub : F ⊆ Metric.ball x₀ R := fun y hy ↦ by
      rw [Metric.mem_ball]
      exact (Metric.dist_le_diam_of_mem hF_bdd hy ‹x₀ ∈ F›).trans_lt (by linarith)
    exact relCap_lt_top hp hF_diam ((measure_mono hsub).trans_lt (h.measure_ball_lt_top x₀ hR_pos))
  · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
    rw [hF_ne, Metric.diam_empty] at hF_diam
    exact absurd hF_diam (lt_irrefl 0)

/-- Measure lower bound `μ E / ENNReal.ofReal (Metric.diam F ^ (s * p)) ≤ relCap s p μ E F` for
`0 < p`, measurable `F`, and `E ⊆ F`. -/
theorem measure_div_diam_le_relCap {s p : ℝ} (hp : 0 < p) {μ : Measure X} {E F : Set X}
    (hF_meas : MeasurableSet F) (hEF : E ⊆ F) :
    μ E / ENNReal.ofReal (Metric.diam F ^ (s * p)) ≤ relCap s p μ E F := by
  refine le_sInf ?_
  rintro r ⟨v, hv, rfl⟩
  let S : Set X := {x ∈ F | (1 : EReal) ≤ v x}
  have hS_meas : MeasurableSet S := hF_meas.inter (hv.1.inL0.measurable measurableSet_Ici)
  have hES : E ⊆ S := fun x hx ↦ ⟨hEF hx, hv.2.2 x hx⟩
  have hμE_le : μ E ≤ ∫⁻ x in F, (v x).abs ^ p ∂μ := by
    calc μ E ≤ μ S := measure_mono hES
      _ = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one S).symm
      _ ≤ ∫⁻ x in S, (v x).abs ^ p ∂μ := setLIntegral_mono' hS_meas fun x hx ↦ by
          have h1 : (1 : ℝ≥0∞) ≤ (v x).abs := by
            have hx1 : (1 : EReal) ≤ v x := hx.2
            cases hvx : v x with
            | bot => rw [hvx] at hx1; exact absurd hx1 (not_le_of_gt (EReal.bot_lt_coe 1))
            | top => simp
            | coe r =>
              rw [hvx] at hx1
              change ((1 : ℝ) : EReal) ≤ (r : EReal) at hx1
              rw [EReal.coe_le_coe_iff] at hx1
              rw [EReal.abs_def, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (hx1.trans (le_abs_self r))
          simpa using ENNReal.rpow_le_rpow h1 hp.le
      _ ≤ ∫⁻ x in F, (v x).abs ^ p ∂μ := lintegral_mono_set fun _ hx ↦ hx.1
  exact (ENNReal.div_le_div_right hμE_le _).trans le_self_add

/-- Combined well-definedness, finiteness, and measure-to-diameter bounds for `relCap s p μ E F`. -/
theorem relCap_remark_bounds {s p : ℝ} (hp : 0 < p) {μ : Measure X} {E F : Set X}
    (hF_meas : MeasurableSet F) (hF_diam : 0 < Metric.diam F) (hF_top : μ F < ⊤) (hEF : E ⊆ F) :
    (fun _ ↦ (1 : EReal)) ∈ admissibleRelativeCap s p μ E ∧
      relCap s p μ E F < ⊤ ∧
      μ E / ENNReal.ofReal (Metric.diam F ^ (s * p)) ≤ relCap s p μ E F ∧
      relCap s p μ E F ≤ μ F / ENNReal.ofReal (Metric.diam F ^ (s * p)) :=
  ⟨one_mem_admissibleRelativeCap hp μ E, relCap_lt_top hp hF_diam hF_top,
    measure_div_diam_le_relCap hp hF_meas hEF, relCap_le_measure_div_diam hp μ E F⟩

/-- Combined well-definedness, finiteness, and measure-to-diameter bounds under the standing
metric measure assumptions. -/
theorem relCap_remark_bounds_of_isStanding [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hp : 0 < p)
    {E F : Set X} (hF_meas : MeasurableSet F) (hF_diam : 0 < Metric.diam F)
    (hF_bdd : Bornology.IsBounded F) (hEF : E ⊆ F) :
    (fun _ ↦ (1 : EReal)) ∈ admissibleRelativeCap s p μ E ∧
      relCap s p μ E F < ⊤ ∧
      μ E / ENNReal.ofReal (Metric.diam F ^ (s * p)) ≤ relCap s p μ E F ∧
      relCap s p μ E F ≤ μ F / ENNReal.ofReal (Metric.diam F ^ (s * p)) :=
  ⟨one_mem_admissibleRelativeCap hp μ E, relCap_lt_top_of_isStanding h hp hF_diam hF_bdd,
    measure_div_diam_le_relCap hp hF_meas hEF, relCap_le_measure_div_diam hp μ E F⟩

end RelativeCapacity

/-! ### 4. Capacitary Weak-Type Estimate on Scaled Annuli -/

section CapacitaryWeakType

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
private lemma lintegral_abs_sub_median_rpow_subset_le {μ : Measure X} {s p : ℝ}
    (hs0 : 0 < s) (hp : 0 < p) {u : X → EReal} {g : X → ℝ≥0∞} (hg : IsSGradient s μ u g)
    {ΛA S T : Set X} (hΛA_bdd : Bornology.IsBounded ΛA) (hΛA_diam : 0 < Metric.diam ΛA)
    (hS_meas : MeasurableSet S) (hT_meas : MeasurableSet T)
    (hS_sub : S ⊆ ΛA) (hT_sub : T ⊆ ΛA) (hT_pos : 0 < μ T) (hT_top : μ T < ⊤)
    {m : ℝ} (h_ae_pt : ∃ N' : Set X, MeasurableSet N' ∧ μ N' = 0 ∧
      ∀ x ∈ S \ N', ∀ y ∈ T \ N', (u x - (m : EReal)).abs ≤ (u x - u y).abs) :
    (∫⁻ x in S, (u x - (m : EReal)).abs ^ p ∂μ) /
        ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) ≤
      (2 : ℝ≥0∞) ^ p * (1 + μ S / μ T) * ∫⁻ x in ΛA, g x ^ p ∂μ := by
  rcases hg with ⟨huL0, hg_meas, N, hN, hgrad⟩
  obtain ⟨N₁, hN₁_meas, hN₁_null, hpt_ST⟩ := h_ae_pt
  let N' : Set X := toMeasurable μ N ∪ N₁
  have hN_sub : N ⊆ N' := (subset_toMeasurable μ N).trans subset_union_left
  have hN₁_sub : N₁ ⊆ N' := subset_union_right
  have hN'_meas : MeasurableSet N' := (measurableSet_toMeasurable μ N).union hN₁_meas
  have hN'_null : μ N' = 0 :=
    measure_union_null ((measure_toMeasurable N).trans hN) hN₁_null
  let S' : Set X := S \ N'
  let T' : Set X := T \ N'
  have hS'_meas : MeasurableSet S' := hS_meas.diff hN'_meas
  have hT'_meas : MeasurableSet T' := hT_meas.diff hN'_meas
  have hμS' : μ S' = μ S := measure_sdiff_null hN'_null
  have hμT' : μ T' = μ T := measure_sdiff_null hN'_null
  let D : ℝ≥0∞ := ENNReal.ofReal (Metric.diam ΛA ^ (s * p))
  have hD_pos : 0 < D := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hΛA_diam (s * p))
  have hD_top : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : ∀ x ∈ S', ∀ y ∈ T',
      (u x - (m : EReal)).abs ^ p ≤ D * ((2 : ℝ≥0∞) ^ p * (g x ^ p + g y ^ p)) := by
    intro x hx y hy
    have hxN : x ∉ N := fun h ↦ hx.2 (hN_sub h)
    have hyN : y ∉ N := fun h ↦ hy.2 (hN_sub h)
    obtain ⟨hxb, hxt, hyb, hyt, hineq⟩ := hgrad hxN hyN
    have hst := hpt_ST x ⟨hx.1, fun h ↦ hx.2 (hN₁_sub h)⟩ y ⟨hy.1, fun h ↦ hy.2 (hN₁_sub h)⟩
    have hxy_abs : (u x - u y).abs = ENNReal.ofReal |(u x).toReal - (u y).toReal| := by
      have hx_eq : u x = ((u x).toReal : EReal) := (EReal.coe_toReal hxt hxb).symm
      have hy_eq : u y = ((u y).toReal : EReal) := (EReal.coe_toReal hyt hyb).symm
      conv_lhs => rw [hx_eq, hy_eq, abs_sub_coe]
    have hpow := ENNReal.rpow_le_rpow ((hst.trans_eq hxy_abs).trans hineq) hp.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg dist_nonneg s) hp.le,
      ← Real.rpow_mul dist_nonneg] at hpow
    have hdist_le : dist x y ^ (s * p) ≤ Metric.diam ΛA ^ (s * p) :=
      Real.rpow_le_rpow dist_nonneg
        (Metric.dist_le_diam_of_mem hΛA_bdd (hS_sub hx.1) (hT_sub hy.1))
        (mul_pos hs0 hp).le
    have hsum_le : (g x + g y) ^ p ≤ (2 : ℝ≥0∞) ^ p * (g x ^ p + g y ^ p) :=
      ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le
    exact hpow.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hdist_le) hsum_le)
  let I_Λ : ℝ≥0∞ := ∫⁻ x in ΛA, g x ^ p ∂μ
  have hy_int : ∀ x ∈ S', (u x - (m : EReal)).abs ^ p * μ T' ≤
      D * (2 : ℝ≥0∞) ^ p * (g x ^ p * μ T' + I_Λ) := by
    intro x hx
    have h1 : (u x - (m : EReal)).abs ^ p * μ T' =
        ∫⁻ _ in T', (u x - (m : EReal)).abs ^ p ∂μ := (setLIntegral_const T' _).symm
    have h2 : ∫⁻ _ in T', (u x - (m : EReal)).abs ^ p ∂μ ≤
        ∫⁻ y in T', D * ((2 : ℝ≥0∞) ^ p * (g x ^ p + g y ^ p)) ∂μ :=
      setLIntegral_mono' hT'_meas fun y hy ↦ hpt x hx y hy
    have h3 : ∫⁻ y in T', D * ((2 : ℝ≥0∞) ^ p * (g x ^ p + g y ^ p)) ∂μ =
        D * (2 : ℝ≥0∞) ^ p * (g x ^ p * μ T' + ∫⁻ y in T', g y ^ p ∂μ) := by
      have hD2 : D * (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.mul_ne_top hD_top (two_rpow_lt_top p).ne
      simp_rw [← mul_assoc]
      rw [lintegral_const_mul' (D * (2 : ℝ≥0∞) ^ p) _ hD2,
        lintegral_add_left' aemeasurable_const, setLIntegral_const]
    have h4 : ∫⁻ y in T', g y ^ p ∂μ ≤ I_Λ :=
      lintegral_mono_set (Set.sdiff_subset.trans hT_sub)
    exact h1 ▸ h2.trans (h3.le.trans (mul_le_mul_right (add_le_add le_rfl h4) _))
  have hxy_int : (∫⁻ x in S, (u x - (m : EReal)).abs ^ p ∂μ) * μ T ≤
      D * (2 : ℝ≥0∞) ^ p * ((μ T + μ S) * I_Λ) := by
    have hS_eq : ∫⁻ x in S, (u x - (m : EReal)).abs ^ p ∂μ =
        ∫⁻ x in S', (u x - (m : EReal)).abs ^ p ∂μ :=
      (setLIntegral_sdiff_null hN'_null _).symm
    have hf_meas : Measurable (fun x ↦ (u x - (m : EReal)).abs ^ p) :=
      (measurable_ereal_abs.comp (huL0.sub_const m).measurable).pow_const p
    have h1 : (∫⁻ x in S', (u x - (m : EReal)).abs ^ p ∂μ) * μ T' ≤
        ∫⁻ x in S', (u x - (m : EReal)).abs ^ p * μ T' ∂μ := by
      rw [← lintegral_mul_const _ hf_meas]
    have h2 : ∫⁻ x in S', (u x - (m : EReal)).abs ^ p * μ T' ∂μ ≤
        ∫⁻ x in S', D * (2 : ℝ≥0∞) ^ p * (g x ^ p * μ T' + I_Λ) ∂μ :=
      setLIntegral_mono' hS'_meas fun x hx ↦ hy_int x hx
    have h3 : ∫⁻ x in S', D * (2 : ℝ≥0∞) ^ p * (g x ^ p * μ T' + I_Λ) ∂μ =
        D * (2 : ℝ≥0∞) ^ p * ((∫⁻ x in S', g x ^ p ∂μ) * μ T' + μ S' * I_Λ) := by
      have hD2 : D * (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.mul_ne_top hD_top (two_rpow_lt_top p).ne
      rw [lintegral_const_mul' (D * (2 : ℝ≥0∞) ^ p) _ hD2,
        lintegral_add_right' _ aemeasurable_const,
        lintegral_mul_const _ (hg_meas.pow_const p), setLIntegral_const, mul_comm (μ S')]
    have hS'_int : ∫⁻ x in S', g x ^ p ∂μ ≤ I_Λ :=
      lintegral_mono_set (Set.sdiff_subset.trans hS_sub)
    rw [hS_eq, ← hμT']
    refine (h1.trans h2).trans (h3.le.trans ?_)
    rw [hμS', hμT']
    calc D * (2 : ℝ≥0∞) ^ p * ((∫⁻ x in S', g x ^ p ∂μ) * μ T + μ S * I_Λ)
        ≤ D * (2 : ℝ≥0∞) ^ p * (I_Λ * μ T + μ S * I_Λ) :=
          mul_le_mul_right (add_le_add (mul_le_mul_left hS'_int _) le_rfl) _
      _ = D * (2 : ℝ≥0∞) ^ p * ((μ T + μ S) * I_Λ) := by ring
  let J : ℝ≥0∞ := ∫⁻ x in S, (u x - (m : EReal)).abs ^ p ∂μ
  have hJD : J / D * μ T ≤ (2 : ℝ≥0∞) ^ p * ((μ T + μ S) * I_Λ) := by
    calc J / D * μ T = (J * μ T) * D⁻¹ := by rw [ENNReal.div_eq_inv_mul]; ring
      _ ≤ (D * (2 : ℝ≥0∞) ^ p * ((μ T + μ S) * I_Λ)) * D⁻¹ := mul_le_mul_left hxy_int _
      _ = (D * D⁻¹) * ((2 : ℝ≥0∞) ^ p * ((μ T + μ S) * I_Λ)) := by ring
      _ = (2 : ℝ≥0∞) ^ p * ((μ T + μ S) * I_Λ) := by
          rw [ENNReal.mul_inv_cancel hD_pos.ne' hD_top, one_mul]
  calc J / D = (J / D * μ T) * (μ T)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hT_pos.ne' hT_top.ne, mul_one]
    _ ≤ ((2 : ℝ≥0∞) ^ p * ((μ T + μ S) * I_Λ)) * (μ T)⁻¹ := mul_le_mul_left hJD _
    _ = (2 : ℝ≥0∞) ^ p * (((μ T * (μ T)⁻¹) + μ S * (μ T)⁻¹) * I_Λ) := by ring
    _ = (2 : ℝ≥0∞) ^ p * (1 + μ S / μ T) * I_Λ := by
        rw [ENNReal.mul_inv_cancel hT_pos.ne' hT_top.ne, ENNReal.div_eq_inv_mul, mul_comm (μ S),
          mul_assoc]

/-- Capacitary weak-type estimate for superlevel sets of `|u(x) - m_u(A_{\kappa^j}(O))|` on
scaled annuli `\Lambda A_{\kappa^j}(O)` (`0 < s`, `0 < p`, `1 ≤ Λ`). -/
theorem relCap_superlevel_le {c_μ c_R κ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) {s p Λ : ℝ} (hs0 : 0 < s)
    (hp : 0 < p) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ ⦃u : X → EReal⦄, MemDotHajlasz s p μ u → IsMSpQuasicontinuous s p μ u →
      ∀ ⦃g : X → ℝ≥0∞⦄, IsSGradient s μ u g →
      ∀ (O : X) (j : ℕ) {t : ℝ}, 0 < t →
        relCap s p μ
          {x ∈ annulus κ O (κ ^ j) |
            ENNReal.ofReal t < (u x - (median μ u (annulus κ O (κ ^ j)) : EReal)).abs}
          (scaledAnnulus κ Λ O (κ ^ j)) ≤
          (C / ENNReal.ofReal (t ^ p)) *
            ∫⁻ x in scaledAnnulus κ Λ O (κ ^ j), g x ^ p ∂μ := by
  let m₀ : ℕ := ⌊Real.logb 2 Λ⌋₊ + 1
  have hm₀_ge : Λ ≤ (2 : ℝ) ^ m₀ := by
    have hlog_nn : 0 ≤ Real.logb 2 Λ := Real.logb_nonneg one_lt_two hΛ
    have hlt : Real.logb 2 Λ < (m₀ : ℝ) := by
      simpa only [m₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb 2 Λ)
    have hrpow : Λ < (2 : ℝ) ^ (m₀ : ℝ) :=
      (Real.logb_lt_iff_lt_rpow one_lt_two (zero_lt_one.trans_le hΛ)).mp hlt
    simpa only [Real.rpow_natCast] using hrpow.le
  let d : ℝ≥0∞ := 1 - ENNReal.ofReal c_R
  have hd_pos : 0 < d := one_sub_ofReal_pos h.c_R_pos.le h.c_R_lt_one
  have hd_top : d ≠ ⊤ := one_sub_ofReal_ne_top c_R
  let C₀ : ℝ≥0∞ := 2 * (2 : ℝ≥0∞) ^ p * (1 + 2 * (ENNReal.ofReal (c_μ ^ m₀) / d))
  let C : ℝ≥0∞ := 1 + C₀
  have hC_pos : 0 < C := zero_lt_one.trans_le le_self_add
  have hC_top : C < ⊤ := by
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (two_rpow_lt_top p)) ?_
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (ENNReal.div_lt_top ENNReal.ofReal_ne_top hd_pos.ne')⟩
  refine ⟨C, hC_pos, hC_top, fun {u} hu hu_qc {g} hg O j {t} ht ↦ ?_⟩
  let A : Set X := annulus κ O (κ ^ j)
  let ΛA : Set X := scaledAnnulus κ Λ O (κ ^ j)
  let m : ℝ := median μ u A
  let E_t : Set X := {x ∈ A | ENNReal.ofReal t < (u x - (m : EReal)).abs}
  let v : X → EReal := fun x ↦ ((t⁻¹ : ℝ) : EReal) * erealAbs (u x - (m : EReal))
  let g_v : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |t⁻¹| * g x
  have hv_adm : v ∈ admissibleRelativeCap s p μ E_t := by
    refine ⟨((hu.sub_const m).abs.const_mul hp t⁻¹), (hu_qc.sub_const m).abs.const_mul t⁻¹,
      fun x hx ↦ ?_⟩
    have hlt : ENNReal.ofReal t < (u x - (m : EReal)).abs := hx.2
    dsimp only [v]
    cases hux : u x with
    | bot =>
      have htop : (⊥ : EReal) - (m : EReal) = ⊥ := rfl
      rw [htop, erealAbs_bot, EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]
      exact le_top
    | top =>
      have htop : (⊤ : EReal) - (m : EReal) = ⊤ := rfl
      rw [htop, erealAbs_top, EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]
      exact le_top
    | coe r =>
      rw [hux, abs_sub_coe] at hlt
      have hlt_real : t < |r - m| := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
      rw [← EReal.coe_sub, erealAbs_coe, ← EReal.coe_mul, ← EReal.coe_one, EReal.coe_le_coe_iff]
      have h1 : (1 : ℝ) ≤ t⁻¹ * |r - m| := by
        rw [inv_mul_eq_div, le_div_iff₀ ht, one_mul]
        exact hlt_real.le
      exact h1
  have hgv : IsSGradient s μ v g_v := (hg.sub_const m).abs.const_mul t⁻¹
  have hcap_le := relCap_le_of_test (F := ΛA) hv_adm hgv
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have htp_ne0 : ENNReal.ofReal (t ^ p) ≠ 0 := (ENNReal.ofReal_pos.mpr htp_pos).ne'
  have htp_inv_top : (ENNReal.ofReal (t ^ p))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr htp_ne0
  have hv_abs_pow : ∀ x : X, (v x).abs ^ p =
      (ENNReal.ofReal (t ^ p))⁻¹ * (u x - (m : EReal)).abs ^ p := by
    intro x
    have h1 : (v x).abs = ENNReal.ofReal t⁻¹ * (u x - (m : EReal)).abs := by
      dsimp only [v]
      rw [EReal.abs_mul, EReal.abs_def, abs_of_pos (inv_pos.mpr ht), erealAbs_abs_eq]
    rw [h1, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr ht.le) hp.le,
      Real.inv_rpow ht.le, ENNReal.ofReal_inv_of_pos htp_pos]
  have hgv_pow : ∀ x : X, g_v x ^ p = (ENNReal.ofReal (t ^ p))⁻¹ * g x ^ p := by
    intro x
    dsimp only [g_v]
    rw [abs_of_pos (inv_pos.mpr ht), ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr ht.le) hp.le,
      Real.inv_rpow ht.le, ENNReal.ofReal_inv_of_pos htp_pos]
  have hv_int_eq : ∫⁻ x in ΛA, (v x).abs ^ p ∂μ =
      (ENNReal.ofReal (t ^ p))⁻¹ * ∫⁻ x in ΛA, (u x - (m : EReal)).abs ^ p ∂μ := by
    simp_rw [hv_abs_pow]
    exact lintegral_const_mul' (ENNReal.ofReal (t ^ p))⁻¹ _ htp_inv_top
  have hgv_int_eq : ∫⁻ x in ΛA, g_v x ^ p ∂μ =
      (ENNReal.ofReal (t ^ p))⁻¹ * ∫⁻ x in ΛA, g x ^ p ∂μ := by
    simp_rw [hgv_pow]
    exact lintegral_const_mul' (ENNReal.ofReal (t ^ p))⁻¹ _ htp_inv_top
  have hκj_pos : 0 < κ ^ j := pow_pos h.κ_pos j
  have hA_meas : MeasurableSet A := measurableSet_annulus κ O (κ ^ j)
  have hA_pos := h.measure_annulus_pos O hκj_pos
  have hA_top := h.measure_annulus_lt_top O hκj_pos
  have hΛA_meas : MeasurableSet ΛA := measurableSet_scaledAnnulus κ Λ O (κ ^ j)
  have hΛA_bdd : Bornology.IsBounded ΛA := isBounded_scaledAnnulus κ Λ O (κ ^ j)
  have hΛA_diam : 0 < Metric.diam ΛA := h.diam_scaledAnnulus_pos O hκj_pos hΛ
  have hΛA_top : μ ΛA < ⊤ := h.measure_scaledAnnulus_lt_top O hκj_pos hΛ
  have hA_sub_ΛA : A ⊆ ΛA := annulus_subset_scaledAnnulus h.κ_pos.le hκj_pos.le hΛ O
  let A_minus : Set X := {x ∈ ΛA | u x ≤ (m : EReal)}
  let A_plus : Set X := {x ∈ ΛA | (m : EReal) ≤ u x}
  have hAm_meas : MeasurableSet A_minus := hΛA_meas.inter (hg.inL0.measurable measurableSet_Iic)
  have hAp_meas : MeasurableSet A_plus := hΛA_meas.inter (hg.inL0.measurable measurableSet_Ici)
  have hAm_sub : A_minus ⊆ ΛA := fun _ hx ↦ hx.1
  have hAp_sub : A_plus ⊆ ΛA := fun _ hx ↦ hx.1
  have hsub_m : sublevelSet A u μ ⊆ A_minus := fun x hx ↦ ⟨hA_sub_ΛA hx.1, hx.2⟩
  have hsub_p : superlevelSet A u μ ⊆ A_plus := fun x hx ↦ ⟨hA_sub_ΛA hx.1, hx.2⟩
  have hμA_m : μ A ≤ 2 * μ A_minus :=
    (two_mul_measure_sublevelSet_ge hg.inL0 hA_meas hA_pos hA_top).trans
      (mul_le_mul_right (measure_mono hsub_m) 2)
  have hμA_p : μ A ≤ 2 * μ A_plus :=
    (two_mul_measure_superlevelSet_ge hg.inL0 hA_meas hA_pos hA_top).trans
      (mul_le_mul_right (measure_mono hsub_p) 2)
  have hAm_pos : 0 < μ A_minus := by
    by_contra! h0
    have h0' : μ A_minus = 0 := le_antisymm h0 bot_le
    rw [h0', mul_zero] at hμA_m
    exact hA_pos.not_ge hμA_m
  have hAp_pos : 0 < μ A_plus := by
    by_contra! h0
    have h0' : μ A_plus = 0 := le_antisymm h0 bot_le
    rw [h0', mul_zero] at hμA_p
    exact hA_pos.not_ge hμA_p
  have hAm_top : μ A_minus < ⊤ := (measure_mono hAm_sub).trans_lt hΛA_top
  have hAp_top : μ A_plus < ⊤ := (measure_mono hAp_sub).trans_lt hΛA_top
  have hN_fin_meas : MeasurableSet {x : X | u x = ⊥ ∨ u x = ⊤} :=
    (hg.inL0.measurable (measurableSet_singleton ⊥)).union
      (hg.inL0.measurable (measurableSet_singleton ⊤))
  have hN_fin_null : μ {x : X | u x = ⊥ ∨ u x = ⊤} = 0 := by
    rw [show {x : X | u x = ⊥ ∨ u x = ⊤} = {x : X | ¬ (u x ≠ ⊥ ∧ u x ≠ ⊤)} by
      ext x; simp only [mem_ofPred_eq]; tauto]
    exact ae_iff.mp hg.inL0.ae_finite
  have hplus_est := lintegral_abs_sub_median_rpow_subset_le hs0 hp hg hΛA_bdd hΛA_diam
    hAp_meas hAm_meas hAp_sub hAm_sub hAm_pos hAm_top (m := m) ⟨_, hN_fin_meas, hN_fin_null,
      fun x hx y hy ↦ by
        have hx_fin : u x ≠ ⊥ ∧ u x ≠ ⊤ := not_or.mp hx.2
        have hy_fin : u y ≠ ⊥ ∧ u y ≠ ⊤ := not_or.mp hy.2
        have hx_eq : u x = ((u x).toReal : EReal) := (EReal.coe_toReal hx_fin.2 hx_fin.1).symm
        have hy_eq : u y = ((u y).toReal : EReal) := (EReal.coe_toReal hy_fin.2 hy_fin.1).symm
        conv_lhs => rw [hx_eq, abs_sub_coe]
        conv_rhs => rw [hx_eq, hy_eq, abs_sub_coe]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmx : m ≤ (u x).toReal := EReal.coe_le_coe_iff.mp
          (by simpa only [← hx_eq] using hx.1.2)
        have hym : (u y).toReal ≤ m := EReal.coe_le_coe_iff.mp
          (by simpa only [← hy_eq] using hy.1.2)
        rw [abs_of_nonneg (sub_nonneg.mpr hmx)]
        exact (sub_le_sub_left hym _).trans (le_abs_self _)⟩
  have hminus_est := lintegral_abs_sub_median_rpow_subset_le hs0 hp hg hΛA_bdd hΛA_diam
    hAm_meas hAp_meas hAm_sub hAp_sub hAp_pos hAp_top (m := m) ⟨_, hN_fin_meas, hN_fin_null,
      fun x hx y hy ↦ by
        have hx_fin : u x ≠ ⊥ ∧ u x ≠ ⊤ := not_or.mp hx.2
        have hy_fin : u y ≠ ⊥ ∧ u y ≠ ⊤ := not_or.mp hy.2
        have hx_eq : u x = ((u x).toReal : EReal) := (EReal.coe_toReal hx_fin.2 hx_fin.1).symm
        have hy_eq : u y = ((u y).toReal : EReal) := (EReal.coe_toReal hy_fin.2 hy_fin.1).symm
        conv_lhs => rw [hx_eq, abs_sub_coe]
        conv_rhs => rw [hx_eq, hy_eq, abs_sub_coe]
        refine ENNReal.ofReal_le_ofReal ?_
        have hxm : (u x).toReal ≤ m := EReal.coe_le_coe_iff.mp
          (by simpa only [← hx_eq] using hx.1.2)
        have hmy : m ≤ (u y).toReal := EReal.coe_le_coe_iff.mp
          (by simpa only [← hy_eq] using hy.1.2)
        rw [abs_of_nonpos (sub_nonpos.mpr hxm), neg_sub]
        refine (sub_le_sub_right hmy _).trans ?_
        rw [← neg_sub]
        exact neg_le_abs _⟩
  have hratio_ann : μ ΛA / μ A ≤ ENNReal.ofReal (c_μ ^ m₀) / d := by
    have hball_sub : Metric.ball O (Λ * κ * κ ^ j) ⊆ Metric.ball O ((2 : ℝ) ^ m₀ * (κ * κ ^ j)) :=
      Metric.ball_subset_ball (by
        rw [mul_assoc Λ κ (κ ^ j)]
        exact mul_le_mul_of_nonneg_right hm₀_ge (mul_pos h.κ_pos hκj_pos).le)
    have hΛA_ball : μ ΛA ≤ ENNReal.ofReal (c_μ ^ m₀) * μ (Metric.ball O (κ * κ ^ j)) :=
      (h.annuli_ball_comparison O hκj_pos hΛ).2.trans
        ((measure_mono hball_sub).trans
          (h.measure_ball_two_pow_mul_le m₀ O (mul_pos h.κ_pos hκj_pos)))
    have hA_ball := (h.annulus_ball_comparison O hκj_pos).1
    have hB_inv : μ (Metric.ball O (κ * κ ^ j)) * (μ A)⁻¹ ≤ d⁻¹ := by
      have h1 : d * (μ (Metric.ball O (κ * κ ^ j)) * (μ A)⁻¹) ≤ 1 := calc
        d * (μ (Metric.ball O (κ * κ ^ j)) * (μ A)⁻¹) =
            (d * μ (Metric.ball O (κ * κ ^ j))) * (μ A)⁻¹ := (mul_assoc _ _ _).symm
        _ ≤ μ A * (μ A)⁻¹ := mul_le_mul_left hA_ball _
        _ = 1 := ENNReal.mul_inv_cancel hA_pos.ne' hA_top.ne
      calc μ (Metric.ball O (κ * κ ^ j)) * (μ A)⁻¹
          = d⁻¹ * (d * (μ (Metric.ball O (κ * κ ^ j)) * (μ A)⁻¹)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hd_pos.ne' hd_top, one_mul]
        _ ≤ d⁻¹ * 1 := mul_le_mul_right h1 d⁻¹
        _ = d⁻¹ := mul_one d⁻¹
    calc μ ΛA / μ A = μ ΛA * (μ A)⁻¹ := by rw [ENNReal.div_eq_inv_mul, mul_comm]
      _ ≤ (ENNReal.ofReal (c_μ ^ m₀) * μ (Metric.ball O (κ * κ ^ j))) * (μ A)⁻¹ :=
          mul_le_mul_left hΛA_ball _
      _ = ENNReal.ofReal (c_μ ^ m₀) * (μ (Metric.ball O (κ * κ ^ j)) * (μ A)⁻¹) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (c_μ ^ m₀) * d⁻¹ := mul_le_mul_right hB_inv _
      _ = ENNReal.ofReal (c_μ ^ m₀) / d := by rw [ENNReal.div_eq_inv_mul, mul_comm]
  have hratio_pm : μ A_plus / μ A_minus ≤ 2 * (ENNReal.ofReal (c_μ ^ m₀) / d) := by
    have hinv : (μ A_minus)⁻¹ ≤ 2 * (μ A)⁻¹ := by
      have h1 : μ A * (μ A_minus)⁻¹ ≤ 2 := calc
        μ A * (μ A_minus)⁻¹ ≤ (2 * μ A_minus) * (μ A_minus)⁻¹ := mul_le_mul_left hμA_m _
        _ = 2 * (μ A_minus * (μ A_minus)⁻¹) := mul_assoc _ _ _
        _ = 2 := by rw [ENNReal.mul_inv_cancel hAm_pos.ne' hAm_top.ne, mul_one]
      calc (μ A_minus)⁻¹ = (μ A)⁻¹ * (μ A * (μ A_minus)⁻¹) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hA_pos.ne' hA_top.ne, one_mul]
        _ ≤ (μ A)⁻¹ * 2 := mul_le_mul_right h1 _
        _ = 2 * (μ A)⁻¹ := mul_comm _ _
    calc μ A_plus / μ A_minus = μ A_plus * (μ A_minus)⁻¹ := by
          rw [ENNReal.div_eq_inv_mul, mul_comm]
      _ ≤ μ ΛA * (2 * (μ A)⁻¹) := mul_le_mul' (measure_mono hAp_sub) hinv
      _ = 2 * (μ ΛA / μ A) := by rw [ENNReal.div_eq_inv_mul]; ring
      _ ≤ 2 * (ENNReal.ofReal (c_μ ^ m₀) / d) := mul_le_mul_right hratio_ann 2
  have hratio_mp : μ A_minus / μ A_plus ≤ 2 * (ENNReal.ofReal (c_μ ^ m₀) / d) := by
    have hinv : (μ A_plus)⁻¹ ≤ 2 * (μ A)⁻¹ := by
      have h1 : μ A * (μ A_plus)⁻¹ ≤ 2 := calc
        μ A * (μ A_plus)⁻¹ ≤ (2 * μ A_plus) * (μ A_plus)⁻¹ := mul_le_mul_left hμA_p _
        _ = 2 * (μ A_plus * (μ A_plus)⁻¹) := mul_assoc _ _ _
        _ = 2 := by rw [ENNReal.mul_inv_cancel hAp_pos.ne' hAp_top.ne, mul_one]
      calc (μ A_plus)⁻¹ = (μ A)⁻¹ * (μ A * (μ A_plus)⁻¹) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hA_pos.ne' hA_top.ne, one_mul]
        _ ≤ (μ A)⁻¹ * 2 := mul_le_mul_right h1 _
        _ = 2 * (μ A)⁻¹ := mul_comm _ _
    calc μ A_minus / μ A_plus = μ A_minus * (μ A_plus)⁻¹ := by
          rw [ENNReal.div_eq_inv_mul, mul_comm]
      _ ≤ μ ΛA * (2 * (μ A)⁻¹) := mul_le_mul' (measure_mono hAm_sub) hinv
      _ = 2 * (μ ΛA / μ A) := by rw [ENNReal.div_eq_inv_mul]; ring
      _ ≤ 2 * (ENNReal.ofReal (c_μ ^ m₀) / d) := mul_le_mul_right hratio_ann 2
  have hΛA_split : ΛA = A_plus ∪ A_minus := by
    ext x
    simp only [A_plus, A_minus, mem_union, mem_ofPred_eq]
    constructor
    · intro hx
      rcases le_total ((m : EReal)) (u x) with hle | hle
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, hle⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hosc : (∫⁻ x in ΛA, (u x - (m : EReal)).abs ^ p ∂μ) /
      ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) ≤ C₀ * ∫⁻ x in ΛA, g x ^ p ∂μ := by
    have hsplit_int : ∫⁻ x in ΛA, (u x - (m : EReal)).abs ^ p ∂μ ≤
        ∫⁻ x in A_plus, (u x - (m : EReal)).abs ^ p ∂μ +
        ∫⁻ x in A_minus, (u x - (m : EReal)).abs ^ p ∂μ := by
      nth_rw 1 [hΛA_split]
      exact lintegral_union_le _ A_plus A_minus
    calc (∫⁻ x in ΛA, (u x - (m : EReal)).abs ^ p ∂μ) /
          ENNReal.ofReal (Metric.diam ΛA ^ (s * p))
        ≤ (∫⁻ x in A_plus, (u x - (m : EReal)).abs ^ p ∂μ +
            ∫⁻ x in A_minus, (u x - (m : EReal)).abs ^ p ∂μ) /
            ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) :=
          ENNReal.div_le_div_right hsplit_int _
      _ = (∫⁻ x in A_plus, (u x - (m : EReal)).abs ^ p ∂μ) /
            ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) +
          (∫⁻ x in A_minus, (u x - (m : EReal)).abs ^ p ∂μ) /
            ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) := ENNReal.add_div
      _ ≤ (2 : ℝ≥0∞) ^ p * (1 + μ A_plus / μ A_minus) * ∫⁻ x in ΛA, g x ^ p ∂μ +
          (2 : ℝ≥0∞) ^ p * (1 + μ A_minus / μ A_plus) * ∫⁻ x in ΛA, g x ^ p ∂μ :=
          add_le_add hplus_est hminus_est
      _ ≤ (2 : ℝ≥0∞) ^ p * (1 + 2 * (ENNReal.ofReal (c_μ ^ m₀) / d)) *
            ∫⁻ x in ΛA, g x ^ p ∂μ +
          (2 : ℝ≥0∞) ^ p * (1 + 2 * (ENNReal.ofReal (c_μ ^ m₀) / d)) *
            ∫⁻ x in ΛA, g x ^ p ∂μ := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_left (mul_le_mul_right (add_le_add le_rfl hratio_pm) _) _
          · exact mul_le_mul_left (mul_le_mul_right (add_le_add le_rfl hratio_mp) _) _
      _ = C₀ * ∫⁻ x in ΛA, g x ^ p ∂μ := by dsimp only [C₀]; ring
  calc relCap s p μ E_t ΛA
      ≤ (∫⁻ x in ΛA, (v x).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) +
          ∫⁻ x in ΛA, g_v x ^ p ∂μ := hcap_le
    _ = (ENNReal.ofReal (t ^ p))⁻¹ * ((∫⁻ x in ΛA, (u x - (m : EReal)).abs ^ p ∂μ) /
          ENNReal.ofReal (Metric.diam ΛA ^ (s * p))) +
          (ENNReal.ofReal (t ^ p))⁻¹ * ∫⁻ x in ΛA, g x ^ p ∂μ := by
        rw [hv_int_eq, hgv_int_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring
    _ ≤ (ENNReal.ofReal (t ^ p))⁻¹ * (C₀ * ∫⁻ x in ΛA, g x ^ p ∂μ) +
          (ENNReal.ofReal (t ^ p))⁻¹ * ∫⁻ x in ΛA, g x ^ p ∂μ :=
        add_le_add (mul_le_mul_right hosc _) le_rfl
    _ = (C / ENNReal.ofReal (t ^ p)) * ∫⁻ x in ΛA, g x ^ p ∂μ := by
        dsimp only [C]
        rw [ENNReal.div_eq_inv_mul]
        ring

/-- Finite-value superlevel set corollary of `relCap_superlevel_le` (`0 < s`, `0 < p`,
`1 ≤ Λ`). -/
theorem relCap_superlevel_real_le {c_μ c_R κ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) {s p Λ : ℝ} (hs0 : 0 < s)
    (hp : 0 < p) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ ⦃u : X → EReal⦄, MemDotHajlasz s p μ u → IsMSpQuasicontinuous s p μ u →
      ∀ ⦃g : X → ℝ≥0∞⦄, IsSGradient s μ u g →
      ∀ (O : X) (j : ℕ) {t : ℝ}, 0 < t →
        relCap s p μ
          {x ∈ annulus κ O (κ ^ j) |
            u x ≠ ⊥ ∧ u x ≠ ⊤ ∧ t < |(u x).toReal - median μ u (annulus κ O (κ ^ j))|}
          (scaledAnnulus κ Λ O (κ ^ j)) ≤
          (C / ENNReal.ofReal (t ^ p)) *
            ∫⁻ x in scaledAnnulus κ Λ O (κ ^ j), g x ^ p ∂μ := by
  obtain ⟨C, hC_pos, hC_top, hbound⟩ := relCap_superlevel_le h hs0 hp hΛ
  refine ⟨C, hC_pos, hC_top, fun {u} hu hu_qc {g} hg O j {t} ht ↦ ?_⟩
  refine (relCap_mono_left (F := scaledAnnulus κ Λ O (κ ^ j)) ?_).trans
    (hbound hu hu_qc hg O j ht)
  intro x ⟨hxA, hxb, hxt, hlt⟩
  refine ⟨hxA, ?_⟩
  rw [← EReal.coe_toReal hxt hxb, abs_sub_coe]
  exact ENNReal.ofReal_lt_ofReal_iff (ht.trans hlt) |>.mpr hlt

end CapacitaryWeakType

/-! ### 5. Non-Vacuity Witness on Completed ℝ -/

section NonVacuity

open scoped Papers.arxiv_2506_05037

/-- Non-vacuity witness on `(NullMeasurableSpace ℝ volume, volume.completion)`: the tent cutoff
`u x = max 0 (1 - dist x 0)` satisfies `InLp 1` and `MemDotHajlasz (1 / 2) 1`, its medians on
dyadic annuli converge to `0` (`s * p < σ = 1`), and the relative capacity between `annulus 2 0 1`
and `scaledAnnulus 2 2 0 1` is strictly positive and finite. -/
theorem exists_median_limit_and_relCap_witness_real :
    ∃ (u : NullMeasurableSpace ℝ volume → EReal) (E F : Set (NullMeasurableSpace ℝ volume)),
      Tendsto (fun j : ℕ ↦
        median (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u
          (annulus 2 ((0 : ℝ) : NullMeasurableSpace ℝ volume) ((2 : ℝ) ^ j))) atTop (𝓝 0) ∧
      0 < relCap (1 / 2) 1 (volume.completion : Measure (NullMeasurableSpace ℝ volume)) E F ∧
      relCap (1 / 2) 1 (volume.completion : Measure (NullMeasurableSpace ℝ volume)) E F < ⊤ := by
  let μ : Measure (NullMeasurableSpace ℝ volume) := volume.completion
  let O : NullMeasurableSpace ℝ volume := (0 : ℝ)
  have hstand := isStandingMetricMeasure_real_completion
  let u : NullMeasurableSpace ℝ volume → EReal := fun x ↦ ((max (0 : ℝ) (1 - dist x O) : ℝ) : EReal)
  have hu : MemHajlasz (1 / 2) 1 μ u := by
    simpa only [div_one] using memHajlasz_cutoff (s := 1 / 2) (p := 1) (by norm_num) (by norm_num)
      zero_lt_one O zero_lt_one (hstand.measure_ball_lt_top O zero_lt_one)
  let E : Set (NullMeasurableSpace ℝ volume) := annulus 2 O 1
  let F : Set (NullMeasurableSpace ℝ volume) := scaledAnnulus 2 2 O 1
  have hE_pos : 0 < μ E := hstand.measure_annulus_pos O zero_lt_one
  have hF_meas : MeasurableSet F := measurableSet_scaledAnnulus 2 2 O 1
  have hF_diam : 0 < Metric.diam F := hstand.diam_scaledAnnulus_pos O zero_lt_one (by norm_num)
  have hF_top : μ F < ⊤ := hstand.measure_scaledAnnulus_lt_top O zero_lt_one (by norm_num)
  have hEF : E ⊆ F := annulus_subset_scaledAnnulus (by norm_num) zero_le_one (by norm_num) O
  have hlow := measure_div_diam_le_relCap (μ := μ) (s := 1 / 2) (p := 1) zero_lt_one hF_meas hEF
  have hrem := relCap_lt_top (E := E) (s := 1 / 2) (p := 1) zero_lt_one hF_diam hF_top
  refine ⟨u, E, F, tendsto_median_annulus_zero_of_inLp hstand zero_lt_one hu.inLp O, ?_, hrem⟩
  exact (ENNReal.div_pos hE_pos.ne' (ENNReal.ofReal_ne_top)).trans_le hlow

end NonVacuity

end

end Papers.arxiv_2506_05037
