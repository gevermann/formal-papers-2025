module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part A", arXiv:2501.14236, https://arxiv.org/abs/2501.14236. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14236.Regularity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Main Monotonicity Theorems for $t(s_1, s_2)$ and $\lambda(x, y, z)$

This module establishes the main results of `arXiv:2501.14236` under standard Lean axioms, building
on `Papers.arxiv_2501_14236.Regularity`:
- the greatest-element characterization of $t(s_1, s_2)$ from Section 1;
- differentiability of $s_2 \mapsto t(s_1, s_2)$ across $(s_1^{(q-1)/(p-1)}, 1)$, the implicit
  derivative identity `\eqref{eq:2p10}` on $(s_2^*(s_1), 1)$, and vanishing of the derivative at
  $s'_2 = H_q(\omega_p(s_1))$;
- boundary-branch monotonicity on $[s_1^{(q-1)/(p-1)}, s_2''(s_1)]$ and **Main Theorem
  `\eqref{eq:2p1}`** (Case i) negative derivative on $(s'_2, 1)$, Case ii) positive derivative on
  $[s_2^*(s_1), s'_2)$, continuity, and strict piecewise monotonicity);
- the variable change $(x, y, z) \mapsto (s_1, s_2)$, $\lambda(x, y, z) = t(s_1, s_2)$, the domain
  and threshold bounds `\eqref{eq:2p3}`–`\eqref{eq:2p4}`, and **Main Theorem `\eqref{eq:2p2}`**;
- explicit non-vacuity witnesses for all parameter regimes.

## Main declarations

- `Papers.arxiv_2501_14236.isGreatest_bellmanT`: characterization of $t(s_1, s_2)$ as the
  greatest element of $[1, t_0(s_1, s_2)]$ where $\Gamma(s_1, s_2, t) - \Delta(s_1, s_2) \le 0$.
- `Papers.arxiv_2501_14236.differentiableAt_bellmanT_s2`,
  `Papers.arxiv_2501_14236.differentiableAt_bellmanT_s2_Ioo`,
  `Papers.arxiv_2501_14236.deriv_bellmanT_mul_delta1_eq`: differentiability and `\eqref{eq:2p10}`.
- `Papers.arxiv_2501_14236.main_theorem_2p1_case_i`,
  `Papers.arxiv_2501_14236.main_theorem_2p1_case_ii`,
  `Papers.arxiv_2501_14236.main_theorem_2p1_case_ii_Ico`,
  `Papers.arxiv_2501_14236.main_theorem_2p1`: full statement of `\eqref{eq:2p1}` and
  boundary-branch monotonicity.
- `Papers.arxiv_2501_14236.bellmanS1OfXYZ`, `Papers.arxiv_2501_14236.bellmanS2OfXY`,
  `Papers.arxiv_2501_14236.bellmanLambda`, `Papers.arxiv_2501_14236.bellmanY0`,
  `Papers.arxiv_2501_14236.bellmanYPrime`: $(x, y, z)$ parameterization.
- `Papers.arxiv_2501_14236.xyz_mem_bellmanDomain_iff`,
  `Papers.arxiv_2501_14236.bellmanY0_mem_Ioo`,
  `Papers.arxiv_2501_14236.main_theorem_2p2`: variable-change equivalence and `\eqref{eq:2p2}`–
  `\eqref{eq:2p4}`.
- `Papers.arxiv_2501_14236.nonvacuity_bellmanDomain_regimes`,
  `Papers.arxiv_2501_14236.nonvacuity_bellmanLambda_xyz`: concrete non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2501.14236`): Section 1 (lines 125–131) and
  Section 2 (`\label{sec:2}`, lines 163–199, 257, 379–476), including `\eqref{eq:2p1}`,
  `\eqref{eq:2p2}`, `\eqref{eq:2p3}`, `\eqref{eq:2p4}`, and `\eqref{eq:2p10}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14236

open Set Filter Topology Real

/-! ### Greatest-Element Characterization and Interior Differentiability -/

/-- Characterization of `bellmanT p q s₁ s₂` as the greatest element of `[1, bellmanT0 p q s₁ s₂]`
where `Γ(s₁, s₂, t) - Δ(s₁, s₂) ≤ 0`. -/
theorem isGreatest_bellmanT {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    IsGreatest
      {t ∈ Icc 1 (bellmanT0 p q s₁ s₂) |
        bellmanGamma p q s₁ s₂ t - bellmanDelta p q s₁ s₂ ≤ 0}
      (bellmanT p q s₁ s₂) := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₁ := bellmanDomain_s₁_mem_Ioo hq hqp hs
  have hs₂ := bellmanDomain_s₂_mem_Ioo hq hqp hs
  have hΔ_pos : 0 < bellmanDelta p q s₁ s₂ := by
    rw [bellmanDelta_def]
    exact mul_pos (mul_pos hpq hs₁.1) (Real.melasAlpha_pos hq hs₂)
  refine ⟨⟨⟨(bellmanT_gt_one hq hqp hs).le, bellmanT_le_bellmanT0 hq hqp hs⟩, ?_⟩, ?_⟩
  · by_cases hreg : 0 ≤ bellmanBoundaryDiff p q s₁ s₂
    · rw [(bellmanT_eq_of_interior hq hqp hs hreg).2, sub_self]
    · rw [bellmanT_eq_bellmanT0 hreg, ← bellmanBoundaryDiff_def]
      exact (not_le.mp hreg).le
  · intro u hu
    by_cases hreg : 0 ≤ bellmanBoundaryDiff p q s₁ s₂
    · by_contra! hlt
      obtain ⟨ht_mem, ht_eq⟩ := bellmanT_eq_of_interior hq hqp hs hreg
      have hΓu_pos := bellmanGamma_pos_of_gt hq hqp hs ht_mem hu.1 hlt (ht_eq ▸ hΔ_pos)
      have hΓ_lt := bellmanGamma_lt_of_lt hq hqp hs ht_mem hu.1 hlt hΓu_pos.le
      linarith [ht_eq, hu.2]
    · rw [bellmanT_eq_bellmanT0 hreg]
      exact hu.1.2

/-- Differentiability of `s₂ ↦ bellmanT p q s₁ s₂` on the interior regime
`(bellmanS2Star p q s₁, 1)`. -/
theorem differentiableAt_bellmanT_s2 {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (bellmanS2Star p q s₁) 1) :
    DifferentiableAt ℝ (bellmanT p q s₁) s₂ := by
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs₂_Ioo : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1 := ⟨hs_thresh.1.trans_lt hs₂.1, hs₂.2⟩
  have hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂ :=
    (mem_Ioo_bellmanS2Star_iff hq hqp hs₁ hs₂_Ioo).mp hs₂.1
  exact differentiableAt_bellmanT_s2_of_pos hq hqp hs₁ hs₂_Ioo hreg_pos

/-- Implicit differentiation identity `\eqref{eq:2p10}` on `(bellmanS2Star p q s₁, 1)`. -/
theorem deriv_bellmanT_mul_delta1_eq {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (bellmanS2Star p q s₁) 1) :
    deriv (bellmanT p q s₁) s₂ *
        ((p - q) * bellmanT p q s₁ s₂ ^ (p - q - 1) *
          bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂)) =
      (s₁ / s₂ ^ 2) *
        (bellmanF p q (bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂)) -
          (p - q) * bellmanA q s₂) := by
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs₂_Ioo : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1 := ⟨hs_thresh.1.trans_lt hs₂.1, hs₂.2⟩
  have hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂ :=
    (mem_Ioo_bellmanS2Star_iff hq hqp hs₁ hs₂_Ioo).mp hs₂.1
  exact deriv_bellmanT_mul_delta1_eq_of_pos hq hqp hs₁ hs₂_Ioo hreg_pos

/-- Full open-interval differentiability of `s₂ ↦ bellmanT p q s₁ s₂` on
`(s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem differentiableAt_bellmanT_s2_Ioo {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1) :
    DifferentiableAt ℝ (bellmanT p q s₁) s₂ := by
  rcases lt_trichotomy s₂ (bellmanS2Star p q s₁) with hlt | rfl | hgt
  · have hneg : bellmanBoundaryDiff p q s₁ s₂ < 0 :=
      not_le.mp ((mt (mem_Ico_bellmanS2Star_iff hq hqp hs₁
        (Ioo_subset_Ico_self hs₂)).mpr) (not_le.mpr hlt))
    have hcont_at : ContinuousAt (bellmanBoundaryDiff p q s₁) s₂ :=
      (continuousOn_bellmanBoundaryDiff hq hqp hs₁).continuousAt
        (mem_of_superset (Ioo_mem_nhds hs₂.1 hs₂.2) Ioo_subset_Ico_self)
    have hev : bellmanT p q s₁ =ᶠ[𝓝 s₂] bellmanT0 p q s₁ := by
      filter_upwards [hcont_at.eventually (Iio_mem_nhds hneg)] with y hy
      exact bellmanT_eq_bellmanT0 (not_le.mpr hy)
    exact ((hasDerivAt_bellmanT0_s2 hq hqp hs₁ hs₂).congr_of_eventuallyEq hev).differentiableAt
  · exact differentiableAt_bellmanT_s2Star_of_lt hq hqp hs₁ hs₂.1
  · exact differentiableAt_bellmanT_s2 hq hqp hs₁ ⟨hgt, hs₂.2⟩

/-- At the critical point `s'₂ = H_q(ω_p(s₁))`, `deriv (bellmanT p q s₁) s'₂ = 0`. -/
theorem deriv_bellmanT_s2_eq_zero_at_s2Prime {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    deriv (bellmanT p q s₁) (bellmanS2Prime p q s₁) = 0 := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  set s'₂ := bellmanS2Prime p q s₁
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs'₂D := bellmanS2Prime_mem_bellmanDomain hq hqp hs₁
  have hs'₂_Ioo : s'₂ ∈ Ioo (bellmanS2Star p q s₁) 1 :=
    ⟨hs_thresh.2, (bellmanDomain_s₂_mem_Ioo hq hqp hs'₂D).2⟩
  have h2p10 := deriv_bellmanT_mul_delta1_eq hq hqp hs₁ hs'₂_Ioo
  obtain ⟨_, _, _, hreg_pos, _, _⟩ := lemma_2_1 hq hqp hs₁
  obtain ⟨hF'_eq, _⟩ := lemma_2_2 hq hqp hs₁
  rw [hF'_eq, sub_self, mul_zero] at h2p10
  have ht_gt1 : 1 < bellmanT p q s₁ s'₂ := bellmanT_gt_one hq hqp hs'₂D
  have hτ_mem : bellmanTau p q s₁ s'₂ (bellmanT p q s₁ s'₂) ∈ Ioo 0 1 :=
    bellmanTau_bellmanT_mem_Ioo hq hqp hs'₂D hreg_pos
  have hΔ₁_pos : 0 < bellmanDelta1 p q s₁ s'₂ (bellmanT p q s₁ s'₂) :=
    bellmanDelta1_pos hq hqp hs'₂D ht_gt1.le hτ_mem
      (bellmanT_eq_of_interior hq hqp hs'₂D hreg_pos.le).2
  have hfac_ne : (p - q) * bellmanT p q s₁ s'₂ ^ (p - q - 1) *
      bellmanDelta1 p q s₁ s'₂ (bellmanT p q s₁ s'₂) ≠ 0 :=
    (mul_pos (mul_pos hpq (Real.rpow_pos_of_pos (zero_lt_one.trans ht_gt1) _)) hΔ₁_pos).ne'
  exact (mul_eq_zero.mp h2p10).resolve_right hfac_ne

/-! ### Boundary-Branch Monotonicity and Main Theorem `\eqref{eq:2p1}` -/

/-- On the Case b) boundary branch `(s₁ ^ ((q - 1) / (p - 1)), bellmanS2Star p q s₁)`,
`t(s₁, s₂) = t₀(s₁, s₂)` has strictly positive derivative matching `bellmanT0 p q s₁`. -/
theorem deriv_bellmanT_pos_of_lt_s2Star {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) (bellmanS2Star p q s₁)) :
    0 < deriv (bellmanT p q s₁) s₂ ∧
      deriv (bellmanT p q s₁) s₂ = deriv (bellmanT0 p q s₁) s₂ := by
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs'₂_lt1 : bellmanS2Prime p q s₁ < 1 := (bellmanS2Prime_mem_Ioo hq hqp hs₁).2
  have hs₂_Ioo : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    ⟨hs₂.1, hs₂.2.trans (hs_thresh.2.trans hs'₂_lt1)⟩
  have hneg : bellmanBoundaryDiff p q s₁ s₂ < 0 :=
    not_le.mp ((mt (mem_Ico_bellmanS2Star_iff hq hqp hs₁
      (Ioo_subset_Ico_self hs₂_Ioo)).mpr) (not_le.mpr hs₂.2))
  have hcont_at : ContinuousAt (bellmanBoundaryDiff p q s₁) s₂ :=
    (continuousOn_bellmanBoundaryDiff hq hqp hs₁).continuousAt
      (mem_of_superset (Ioo_mem_nhds hs₂_Ioo.1 hs₂_Ioo.2) Ioo_subset_Ico_self)
  have hev : bellmanT p q s₁ =ᶠ[𝓝 s₂] bellmanT0 p q s₁ := by
    filter_upwards [hcont_at.eventually (Iio_mem_nhds hneg)] with y hy
    exact bellmanT_eq_bellmanT0 (not_le.mpr hy)
  rw [hev.deriv_eq]
  exact ⟨deriv_bellmanT0_s2_pos hq hqp hs₁ hs₂_Ioo, rfl⟩

/-- Whenever `s₁ ^ ((q - 1) / (p - 1)) < bellmanS2DoublePrime p q s₁`, `bellmanT p q s₁` is
strictly increasing on `[s₁ ^ ((q - 1) / (p - 1)), bellmanS2DoublePrime p q s₁]`. -/
theorem strictMonoOn_bellmanT_boundary_branch {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1)
    (hlt : s₁ ^ ((q - 1) / (p - 1)) < bellmanS2DoublePrime p q s₁) :
    StrictMonoOn (bellmanT p q s₁)
      (Icc (s₁ ^ ((q - 1) / (p - 1))) (bellmanS2DoublePrime p q s₁)) := by
  have hs_star : bellmanS2Star p q s₁ = bellmanS2DoublePrime p q s₁ := by
    rw [bellmanS2Star_def]
    exact max_eq_right hlt.le
  have hs'₂_lt1 : bellmanS2Prime p q s₁ < 1 := (bellmanS2Prime_mem_Ioo hq hqp hs₁).2
  have hs''_lt1 : bellmanS2DoublePrime p q s₁ < 1 :=
    (bellmanS2DoublePrime_lt_bellmanS2Prime hq hqp hs₁).trans hs'₂_lt1
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((continuousOn_bellmanT_s2 hq hqp hs₁).mono
      (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hs''_lt1⟩)) ?_
  intro x hx
  rw [interior_Icc] at hx
  exact (deriv_bellmanT_pos_of_lt_s2Star hq hqp hs₁ ⟨hx.1, hs_star ▸ hx.2⟩).1

/-- **Main Theorem `\eqref{eq:2p1}`, Case i)** (lines 171 and 381–417 of `main.tex`):
for `s₂ ∈ (bellmanS2Prime p q s₁, 1)`, `deriv (bellmanT p q s₁) s₂ < 0`. -/
theorem main_theorem_2p1_case_i {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (bellmanS2Prime p q s₁) 1) :
    deriv (bellmanT p q s₁) s₂ < 0 := by
  have hp : 1 < p := hq.trans hqp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  set s'₂ := bellmanS2Prime p q s₁
  set lam := Real.melasOmega p s₁
  have hs'₂D := bellmanS2Prime_mem_bellmanDomain hq hqp hs₁
  have hs'₂_Ioo : s'₂ ∈ Ioo 0 1 := bellmanDomain_s₂_mem_Ioo hq hqp hs'₂D
  have hs₂_Ioo : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    ⟨(rpow_lt_bellmanS2Prime hq hqp hs₁).trans hs₂.1, hs₂.2⟩
  have hs₂_pos : 0 < s₂ := (Real.rpow_pos_of_pos hs₁.1 _).trans hs₂_Ioo.1
  have hsD : (s₁, s₂) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂_Ioo.1.le, hs₂_Ioo.2⟩
  obtain ⟨_, _, _, hreg'_pos, _, hτ'_eq⟩ := lemma_2_1 hq hqp hs₁
  obtain ⟨hF'_eq, _⟩ := lemma_2_2 hq hqp hs₁
  rw [hτ'_eq] at hF'_eq
  have hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂ :=
    hreg'_pos.trans (strictMonoOn_bellmanBoundaryDiff hq hqp hs₁
      ⟨(rpow_lt_bellmanS2Prime hq hqp hs₁).le, hs'₂_Ioo.2⟩
      ⟨hs₂_Ioo.1.le, hs₂_Ioo.2⟩ hs₂.1)
  set t := bellmanT p q s₁ s₂
  obtain ⟨ht_mem, ht_eq⟩ := bellmanT_eq_of_interior hq hqp hsD hreg_pos.le
  have ht_gt1 : 1 < t := bellmanT_gt_one hq hqp hsD
  have ht_le_lam : t ≤ lam := bellmanT_le_melasOmega hq hqp hsD
  have hτ_mem : bellmanTau p q s₁ s₂ t ∈ Ioo 0 1 :=
    bellmanTau_bellmanT_mem_Ioo hq hqp hsD hreg_pos
  have hτ_le : bellmanTau p q s₁ s₂ t ≤ bellmanTau p q s₁ s₂ lam :=
    (strictMonoOn_bellmanTau_t hq hqp hsD).monotoneOn ht_mem.1
      (Real.melasOmega_mem_Ioo hp hs₁).1.le ht_le_lam
  have hτ_lt_s'₂ : bellmanTau p q s₁ s₂ t < s'₂ :=
    hτ_le.trans_lt (bellmanTau_lt_bellmanS2Prime_of_gt hq hqp hsD hs₂.1)
  have hF_lt : bellmanF p q (bellmanTau p q s₁ s₂ t) < (p - q) * bellmanA q s₂ := by
    calc
      bellmanF p q (bellmanTau p q s₁ s₂ t)
        < bellmanF p q s'₂ := lemma_2_4 hq hqp hτ_mem hs'₂_Ioo hτ_lt_s'₂
      _ = (p - q) * bellmanA q s'₂ := hF'_eq
      _ < (p - q) * bellmanA q s₂ :=
        mul_lt_mul_of_pos_left (lemma_2_3 hq hs'₂_Ioo ⟨hs₂_pos, hs₂.2⟩ hs₂.1) hpq
  have hΔ₁_pos : 0 < bellmanDelta1 p q s₁ s₂ t :=
    bellmanDelta1_pos hq hqp hsD ht_mem.1 hτ_mem ht_eq
  have hfac_pos : 0 < (p - q) * t ^ (p - q - 1) * bellmanDelta1 p q s₁ s₂ t :=
    mul_pos (mul_pos hpq (Real.rpow_pos_of_pos (zero_lt_one.trans ht_gt1) _)) hΔ₁_pos
  have hrhs_neg : (s₁ / s₂ ^ 2) *
      (bellmanF p q (bellmanTau p q s₁ s₂ t) - (p - q) * bellmanA q s₂) < 0 :=
    mul_neg_of_pos_of_neg (div_pos hs₁.1 (sq_pos_of_pos hs₂_pos)) (sub_neg.mpr hF_lt)
  have h2p10 := deriv_bellmanT_mul_delta1_eq_of_pos hq hqp hs₁ hs₂_Ioo hreg_pos
  by_contra! hnonneg
  have : 0 ≤ deriv (bellmanT p q s₁) s₂ *
      ((p - q) * t ^ (p - q - 1) * bellmanDelta1 p q s₁ s₂ t) :=
    mul_nonneg hnonneg hfac_pos.le
  linarith

/-- **Main Theorem `\eqref{eq:2p1}`, Case ii)** on the open interval
`(bellmanS2Star p q s₁, bellmanS2Prime p q s₁)`: `0 < deriv (bellmanT p q s₁) s₂`. -/
theorem main_theorem_2p1_case_ii {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (bellmanS2Star p q s₁) (bellmanS2Prime p q s₁)) :
    0 < deriv (bellmanT p q s₁) s₂ := by
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs'₂_lt1 : bellmanS2Prime p q s₁ < 1 := (bellmanS2Prime_mem_Ioo hq hqp hs₁).2
  have hs₂_Ioo : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    ⟨hs_thresh.1.trans_lt hs₂.1, hs₂.2.trans hs'₂_lt1⟩
  have hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂ :=
    (mem_Ioo_bellmanS2Star_iff hq hqp hs₁ hs₂_Ioo).mp hs₂.1
  have hdiff := differentiableAt_bellmanT_s2 hq hqp hs₁ ⟨hs₂.1, hs₂_Ioo.2⟩
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s₂)]
  exact derivWithin_bellmanT_Ici_pos_of_pos hq hqp hs₁ ⟨hs₂_Ioo.1.le, hs₂.2⟩ hreg_pos

/-- **Main Theorem `\eqref{eq:2p1}`, Case ii)** on the half-open interval
`[bellmanS2Star p q s₁, bellmanS2Prime p q s₁)`: the right-sided derivative
`derivWithin (bellmanT p q s₁) (Ici s₂) s₂` is strictly positive everywhere, including the
left endpoint `s₂^*(s₁)`. -/
theorem main_theorem_2p1_case_ii_Ico {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (bellmanS2Star p q s₁) (bellmanS2Prime p q s₁)) :
    0 < derivWithin (bellmanT p q s₁) (Ici s₂) s₂ := by
  rcases eq_or_lt_of_le hs₂.1 with rfl | hgt
  · exact derivWithin_bellmanT_s2Star_pos hq hqp hs₁
  · have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
    have hs'₂_lt1 : bellmanS2Prime p q s₁ < 1 := (bellmanS2Prime_mem_Ioo hq hqp hs₁).2
    have hdiff := differentiableAt_bellmanT_s2 hq hqp hs₁ ⟨hgt, hs₂.2.trans hs'₂_lt1⟩
    rw [hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s₂)]
    exact main_theorem_2p1_case_ii hq hqp hs₁ ⟨hgt, hs₂.2⟩

/-- **Main Theorem `\eqref{eq:2p1}`** (lines 165–178 and 379–476 of `main.tex`):
complete monotonicity characterization of `s₂ ↦ bellmanT p q s₁ s₂` on
`[s₁ ^ ((q - 1) / (p - 1)), 1)` for `1 < q < p` and `s₁ ∈ (0, 1)`. -/
theorem main_theorem_2p1 {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₁ : s₁ ∈ Ioo 0 1) :
    (∀ s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) (bellmanS2Star p q s₁),
      0 < deriv (bellmanT p q s₁) s₂) ∧
    (∀ s₂ ∈ Ico (bellmanS2Star p q s₁) (bellmanS2Prime p q s₁),
      0 < derivWithin (bellmanT p q s₁) (Ici s₂) s₂) ∧
    (∀ s₂ ∈ Ioo (bellmanS2Star p q s₁) (bellmanS2Prime p q s₁),
      0 < deriv (bellmanT p q s₁) s₂) ∧
    (∀ s₂ ∈ Ioo (bellmanS2Prime p q s₁) 1,
      deriv (bellmanT p q s₁) s₂ < 0) ∧
    ContinuousOn (bellmanT p q s₁) (Ico (s₁ ^ ((q - 1) / (p - 1))) 1) ∧
    StrictMonoOn (bellmanT p q s₁) (Icc (s₁ ^ ((q - 1) / (p - 1))) (bellmanS2Prime p q s₁)) ∧
    StrictAntiOn (bellmanT p q s₁) (Ico (bellmanS2Prime p q s₁) 1) := by
  set a₀ := s₁ ^ ((q - 1) / (p - 1))
  set s₂_star := bellmanS2Star p q s₁
  set s'₂ := bellmanS2Prime p q s₁
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs'₂_lt1 : s'₂ < 1 := (bellmanS2Prime_mem_Ioo hq hqp hs₁).2
  have hcont := continuousOn_bellmanT_s2 hq hqp hs₁
  have h_lower : ∀ s₂ ∈ Ioo a₀ s₂_star, 0 < deriv (bellmanT p q s₁) s₂ :=
    fun s₂ hs₂ ↦ (deriv_bellmanT_pos_of_lt_s2Star hq hqp hs₁ hs₂).1
  have h_mid_Ico : ∀ s₂ ∈ Ico s₂_star s'₂, 0 < derivWithin (bellmanT p q s₁) (Ici s₂) s₂ :=
    fun s₂ hs₂ ↦ main_theorem_2p1_case_ii_Ico hq hqp hs₁ hs₂
  have h_mid : ∀ s₂ ∈ Ioo s₂_star s'₂, 0 < deriv (bellmanT p q s₁) s₂ :=
    fun s₂ hs₂ ↦ main_theorem_2p1_case_ii hq hqp hs₁ hs₂
  have h_upper : ∀ s₂ ∈ Ioo s'₂ 1, deriv (bellmanT p q s₁) s₂ < 0 :=
    fun s₂ hs₂ ↦ main_theorem_2p1_case_i hq hqp hs₁ hs₂
  have hmono1 : StrictMonoOn (bellmanT p q s₁) (Icc a₀ s₂_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a₀ s₂_star)
      (hcont.mono (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt (hs_thresh.2.trans hs'₂_lt1)⟩)) ?_
    intro x hx
    rw [interior_Icc] at hx
    exact h_lower x hx
  have hmono2 : StrictMonoOn (bellmanT p q s₁) (Icc s₂_star s'₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s₂_star s'₂)
      (hcont.mono (fun _ hx ↦ ⟨hs_thresh.1.trans hx.1, hx.2.trans_lt hs'₂_lt1⟩)) ?_
    intro x hx
    rw [interior_Icc] at hx
    exact h_mid x hx
  have hmono_all : StrictMonoOn (bellmanT p q s₁) (Icc a₀ s'₂) := by
    intro x hx y hy hlt
    rcases le_total y s₂_star with hy_le | hy_ge
    · exact hmono1 ⟨hx.1, hlt.le.trans hy_le⟩ ⟨hy.1, hy_le⟩ hlt
    · rcases le_total s₂_star x with hx_ge | hx_le
      · exact hmono2 ⟨hx_ge, hx.2⟩ ⟨hx_ge.trans hlt.le, hy.2⟩ hlt
      · rcases eq_or_lt_of_le hx_le with rfl | hx_lt
        · exact hmono2 ⟨le_rfl, hs_thresh.2.le⟩ ⟨hlt.le, hy.2⟩ hlt
        · rcases eq_or_lt_of_le hy_ge with rfl | hy_gt
          · exact hmono1 ⟨hx.1, hlt.le⟩ ⟨hs_thresh.1, le_rfl⟩ hlt
          · exact (hmono1 ⟨hx.1, hx_lt.le⟩ ⟨hs_thresh.1, le_rfl⟩ hx_lt).trans
              (hmono2 ⟨le_rfl, hs_thresh.2.le⟩ ⟨hy_gt.le, hy.2⟩ hy_gt)
  have hanti_all : StrictAntiOn (bellmanT p q s₁) (Ico s'₂ 1) := by
    intro x hx y hy hlt
    have hsub : Icc x y ⊆ Ico a₀ 1 :=
      fun z hz ↦ ⟨(rpow_lt_bellmanS2Prime hq hqp hs₁).le.trans (hx.1.trans hz.1),
        hz.2.trans_lt hy.2⟩
    have hanti_xy : StrictAntiOn (bellmanT p q s₁) (Icc x y) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x y) (hcont.mono hsub) ?_
      intro z hz
      rw [interior_Icc] at hz
      exact h_upper z ⟨hx.1.trans_lt hz.1, hz.2.trans hy.2⟩
    exact hanti_xy ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  exact ⟨h_lower, h_mid_Ico, h_mid, h_upper, hcont, hmono_all, hanti_all⟩

/-! ### Variable Change `(x, y, z) ↔ (s₁, s₂)` and Main Theorem `\eqref{eq:2p2}`–`\eqref{eq:2p4}`
-/

/-- The first normalized coordinate `s₁(x, z) = x ^ p / (κ ^ (p - 1) * z)`. -/
noncomputable def bellmanS1OfXYZ (p κ x z : ℝ) : ℝ :=
  x ^ p / (κ ^ (p - 1) * z)

/-- Definitional expansion of `bellmanS1OfXYZ`. -/
theorem bellmanS1OfXYZ_def (p κ x z : ℝ) :
    bellmanS1OfXYZ p κ x z = x ^ p / (κ ^ (p - 1) * z) := by rfl

/-- The second normalized coordinate `s₂(x, y) = x ^ q / (κ ^ (q - 1) * y)`. -/
noncomputable def bellmanS2OfXY (q κ x y : ℝ) : ℝ :=
  x ^ q / (κ ^ (q - 1) * y)

/-- Definitional expansion of `bellmanS2OfXY`. -/
theorem bellmanS2OfXY_def (q κ x y : ℝ) :
    bellmanS2OfXY q κ x y = x ^ q / (κ ^ (q - 1) * y) := by rfl

/-- The Bellman constant `λ(x, y, z) = t(s₁(x, z), s₂(x, y))` in integral-variable coordinates. -/
noncomputable def bellmanLambda (p q κ x y z : ℝ) : ℝ :=
  bellmanT p q (bellmanS1OfXYZ p κ x z) (bellmanS2OfXY q κ x y)

/-- Definitional expansion of `bellmanLambda`. -/
theorem bellmanLambda_def (p q κ x y z : ℝ) :
    bellmanLambda p q κ x y z =
      bellmanT p q (bellmanS1OfXYZ p κ x z) (bellmanS2OfXY q κ x y) := by rfl

/-- The critical `y`-coordinate `y₀ = x ^ q / (κ ^ (q - 1) * H_q(ω_p(s₁)))` of `\eqref{eq:2p3}`.
-/
noncomputable def bellmanY0 (p q κ x z : ℝ) : ℝ :=
  x ^ q / (κ ^ (q - 1) * bellmanS2Prime p q (bellmanS1OfXYZ p κ x z))

/-- Definitional expansion of `bellmanY0`. -/
theorem bellmanY0_def (p q κ x z : ℝ) :
    bellmanY0 p q κ x z =
      x ^ q / (κ ^ (q - 1) * bellmanS2Prime p q (bellmanS1OfXYZ p κ x z)) := by rfl

/-- The upper Case a) `y`-threshold
`y' = min (x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) (x ^ q / (κ ^ (q - 1) * s''₂(s₁)))`
of `\eqref{eq:2p2}`. -/
noncomputable def bellmanYPrime (p q κ x z : ℝ) : ℝ :=
  min (x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)))
    (x ^ q / (κ ^ (q - 1) * bellmanS2DoublePrime p q (bellmanS1OfXYZ p κ x z)))

/-- Definitional expansion of `bellmanYPrime`. -/
theorem bellmanYPrime_def (p q κ x z : ℝ) :
    bellmanYPrime p q κ x z =
      min (x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)))
        (x ^ q / (κ ^ (q - 1) * bellmanS2DoublePrime p q (bellmanS1OfXYZ p κ x z))) := by rfl

private lemma rpow_sub_div_mul_s1_rpow {p q κ x z : ℝ} (hq : 1 < q) (hqp : q < p)
    (hκ : 0 < κ) (hx : 0 < x) (hz : 0 < z) :
    x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)) =
      x ^ q / (κ ^ (q - 1) * bellmanS1OfXYZ p κ x z ^ ((q - 1) / (p - 1))) := by
  have hp1 : (p - 1 : ℝ) ≠ 0 := (sub_pos.mpr (hq.trans hqp)).ne'
  have hden_pos : 0 < κ ^ (p - 1) * z := mul_pos (Real.rpow_pos_of_pos hκ _) hz
  rw [bellmanS1OfXYZ_def, Real.div_rpow (Real.rpow_pos_of_pos hx _).le hden_pos.le,
    Real.mul_rpow (Real.rpow_pos_of_pos hκ _).le hz.le,
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hκ.le, mul_div_cancel₀ _ hp1]
  have hxp : x ^ ((p - q) / (p - 1)) = x ^ q / x ^ (p * ((q - 1) / (p - 1))) := by
    rw [← Real.rpow_sub hx]
    congr 1
    field_simp [hp1]
    ring
  rw [hxp]
  field_simp [(Real.rpow_pos_of_pos hx _).ne', (Real.rpow_pos_of_pos hκ _).ne',
    (Real.rpow_pos_of_pos hz _).ne']

private lemma bellmanS1OfXYZ_pos {p κ x z : ℝ} (hκ : 0 < κ) (hx : 0 < x) (hz : 0 < z) :
    0 < bellmanS1OfXYZ p κ x z := by
  rw [bellmanS1OfXYZ_def]
  exact div_pos (Real.rpow_pos_of_pos hx _) (mul_pos (Real.rpow_pos_of_pos hκ _) hz)

private lemma bellmanS1OfXYZ_lt_one_iff {p q κ x z : ℝ} (hq : 1 < q) (hqp : q < p)
    (hκ : 0 < κ) (hx : 0 < x) (hz : 0 < z) :
    bellmanS1OfXYZ p κ x z < 1 ↔
      x ^ q / κ ^ (q - 1) < x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr (hq.trans hqp)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hexp : 0 < (q - 1) / (p - 1) := div_pos hq1 hp1
  rw [rpow_sub_div_mul_s1_rpow hq hqp hκ hx hz]
  have hs₁_pos : 0 < bellmanS1OfXYZ p κ x z := bellmanS1OfXYZ_pos hκ hx hz
  have hrpow_pos : 0 < bellmanS1OfXYZ p κ x z ^ ((q - 1) / (p - 1)) :=
    Real.rpow_pos_of_pos hs₁_pos _
  have hκ_pos : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ _
  have hxq_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx _
  rw [div_lt_div_iff_of_pos_left hxq_pos hκ_pos (mul_pos hκ_pos hrpow_pos),
    mul_lt_iff_lt_one_right hκ_pos,
    ← Real.rpow_lt_rpow_iff hs₁_pos.le zero_le_one hexp, Real.one_rpow]

/-- Domain correspondence between `(x, y, z)` and `(s₁, s₂) ∈ bellmanDomain p q` (lines 125 and
163 of `main.tex`). -/
theorem xyz_mem_bellmanDomain_iff {p q κ x y z : ℝ} (hq : 1 < q) (hqp : q < p)
    (hκ : 0 < κ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (x ^ q / κ ^ (q - 1) < y ∧ y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) ↔
      (bellmanS1OfXYZ p κ x z, bellmanS2OfXY q κ x y) ∈ bellmanDomain p q := by
  have hκ_pos : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ _
  have hs₁_pos : 0 < bellmanS1OfXYZ p κ x z := bellmanS1OfXYZ_pos hκ hx hz
  have hrpow_pos : 0 < bellmanS1OfXYZ p κ x z ^ ((q - 1) / (p - 1)) :=
    Real.rpow_pos_of_pos hs₁_pos _
  rw [mem_bellmanDomain_iff hq hqp, and_iff_right hs₁_pos]
  have hs₂_lt1 : bellmanS2OfXY q κ x y < 1 ↔ x ^ q / κ ^ (q - 1) < y := by
    rw [bellmanS2OfXY_def, div_lt_one (mul_pos hκ_pos hy), div_lt_iff₀' hκ_pos]
  have hrpow_le_s₂ : bellmanS1OfXYZ p κ x z ^ ((q - 1) / (p - 1)) ≤ bellmanS2OfXY q κ x y ↔
      y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)) := by
    rw [rpow_sub_div_mul_s1_rpow hq hqp hκ hx hz, bellmanS2OfXY_def,
      le_div_iff₀ (mul_pos hκ_pos hrpow_pos), le_div_iff₀ (mul_pos hκ_pos hy)]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨h1, h2⟩
    have hlt := h1.trans_le h2
    exact ⟨(bellmanS1OfXYZ_lt_one_iff hq hqp hκ hx hz).mpr hlt, hrpow_le_s₂.mpr h2,
      hs₂_lt1.mpr h1⟩
  · rintro ⟨_, h2, h3⟩
    exact ⟨hs₂_lt1.mp h3, hrpow_le_s₂.mp h2⟩

/-- Bounds `\eqref{eq:2p4}` on `y₀`: for `s₁ = x^p / (κ^{p-1} z) < 1`,
`x ^ q / κ ^ (q - 1) < y₀ < x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))`
(and hence `≤` at the upper endpoint). -/
theorem bellmanY0_mem_Ioo {p q κ x z : ℝ} (hq : 1 < q) (hqp : q < p)
    (hκ : 0 < κ) (hx : 0 < x) (hz : 0 < z) (hs₁_lt : bellmanS1OfXYZ p κ x z < 1) :
    bellmanY0 p q κ x z ∈
      Ioo (x ^ q / κ ^ (q - 1)) (x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) := by
  have hκ_pos : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ _
  have hxq_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx _
  have hs₁_pos : 0 < bellmanS1OfXYZ p κ x z := bellmanS1OfXYZ_pos hκ hx hz
  have hs₁_Ioo : bellmanS1OfXYZ p κ x z ∈ Ioo 0 1 := ⟨hs₁_pos, hs₁_lt⟩
  have hs'₂_Ioo := bellmanS2Prime_mem_Ioo hq hqp hs₁_Ioo
  have hrpow_lt := rpow_lt_bellmanS2Prime hq hqp hs₁_Ioo
  have hrpow_pos : 0 < bellmanS1OfXYZ p κ x z ^ ((q - 1) / (p - 1)) :=
    Real.rpow_pos_of_pos hs₁_pos _
  rw [bellmanY0_def, rpow_sub_div_mul_s1_rpow hq hqp hκ hx hz]
  refine ⟨?_, ?_⟩
  · exact div_lt_div_of_pos_left hxq_pos (mul_pos hκ_pos hs'₂_Ioo.1)
      (mul_lt_of_lt_one_right hκ_pos hs'₂_Ioo.2)
  · exact div_lt_div_of_pos_left hxq_pos (mul_pos hκ_pos hrpow_pos)
      (mul_lt_mul_of_pos_left hrpow_lt hκ_pos)

/-- Identification `y' = x^q / (κ^{q-1} * s₂^*(s₁))` and ordering
`y₀ < y' ≤ x^((p-q)/(p-1)) z^((q-1)/(p-1))`. -/
theorem bellmanYPrime_eq_and_bounds {p q κ x z : ℝ} (hq : 1 < q) (hqp : q < p)
    (hκ : 0 < κ) (hx : 0 < x) (hz : 0 < z) (hs₁_lt : bellmanS1OfXYZ p κ x z < 1) :
    bellmanYPrime p q κ x z =
        x ^ q / (κ ^ (q - 1) * bellmanS2Star p q (bellmanS1OfXYZ p κ x z)) ∧
      bellmanY0 p q κ x z < bellmanYPrime p q κ x z ∧
      bellmanYPrime p q κ x z ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)) := by
  have hκ_pos : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ _
  have hxq_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx _
  have hs₁_pos : 0 < bellmanS1OfXYZ p κ x z := bellmanS1OfXYZ_pos hκ hx hz
  have hs₁_Ioo : bellmanS1OfXYZ p κ x z ∈ Ioo 0 1 := ⟨hs₁_pos, hs₁_lt⟩
  have hrpow_pos : 0 < bellmanS1OfXYZ p κ x z ^ ((q - 1) / (p - 1)) :=
    Real.rpow_pos_of_pos hs₁_pos _
  have hs''_pos : 0 < bellmanS2DoublePrime p q (bellmanS1OfXYZ p κ x z) :=
    (bellmanS2DoublePrime_mem_Ioo hq hqp hs₁_Ioo).1
  have heq : bellmanYPrime p q κ x z =
      x ^ q / (κ ^ (q - 1) * bellmanS2Star p q (bellmanS1OfXYZ p κ x z)) := by
    rw [bellmanYPrime_def, bellmanS2Star_def, rpow_sub_div_mul_s1_rpow hq hqp hκ hx hz]
    rcases le_total (bellmanS1OfXYZ p κ x z ^ ((q - 1) / (p - 1)))
        (bellmanS2DoublePrime p q (bellmanS1OfXYZ p κ x z)) with hle | hle
    · rw [max_eq_right hle, min_eq_right]
      exact div_le_div_of_nonneg_left hxq_pos.le (mul_pos hκ_pos hrpow_pos)
        (mul_le_mul_of_nonneg_left hle hκ_pos.le)
    · rw [max_eq_left hle, min_eq_left]
      exact div_le_div_of_nonneg_left hxq_pos.le (mul_pos hκ_pos hs''_pos)
        (mul_le_mul_of_nonneg_left hle hκ_pos.le)
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁_Ioo
  have hs_star_pos : 0 < bellmanS2Star p q (bellmanS1OfXYZ p κ x z) :=
    hrpow_pos.trans_le hs_thresh.1
  have hy0_lt : bellmanY0 p q κ x z < bellmanYPrime p q κ x z := by
    rw [bellmanY0_def, heq]
    exact div_lt_div_of_pos_left hxq_pos (mul_pos hκ_pos hs_star_pos)
      (mul_lt_mul_of_pos_left hs_thresh.2 hκ_pos)
  refine ⟨heq, hy0_lt, ?_⟩
  rw [bellmanYPrime_def]
  exact min_le_left _ _

/-- Chain-rule derivative of `y ↦ bellmanLambda p q κ x y z` (line 189 of `main.tex`). -/
theorem hasDerivAt_bellmanLambda_y {p q κ x y z : ℝ} (hq : 1 < q) (hqp : q < p)
    (hκ : 0 < κ) (hx : 0 < x) (hz : 0 < z)
    (hy : y ∈ Ioo (x ^ q / κ ^ (q - 1)) (x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)))) :
    HasDerivAt (fun u ↦ bellmanLambda p q κ x u z)
      (deriv (bellmanT p q (bellmanS1OfXYZ p κ x z)) (bellmanS2OfXY q κ x y) *
        (-(x ^ q / (κ ^ (q - 1) * y ^ 2)))) y := by
  have hκ_pos : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ _
  have hy0 : 0 < y := (div_pos (Real.rpow_pos_of_pos hx _) hκ_pos).trans hy.1
  set s₁ := bellmanS1OfXYZ p κ x z
  have hs₁_lt : s₁ < 1 :=
    (bellmanS1OfXYZ_lt_one_iff hq hqp hκ hx hz).mpr (hy.1.trans hy.2)
  have hs₁_pos : 0 < s₁ := by
    dsimp only [s₁]; rw [bellmanS1OfXYZ_def]
    exact div_pos (Real.rpow_pos_of_pos hx _) (mul_pos (Real.rpow_pos_of_pos hκ _) hz)
  have hs₁_Ioo : s₁ ∈ Ioo 0 1 := ⟨hs₁_pos, hs₁_lt⟩
  have hs₂_lt1 : bellmanS2OfXY q κ x y < 1 := by
    rw [bellmanS2OfXY_def, div_lt_one (mul_pos hκ_pos hy0), ← div_lt_iff₀' hκ_pos]
    exact hy.1
  have hrpow_lt_s₂ : s₁ ^ ((q - 1) / (p - 1)) < bellmanS2OfXY q κ x y := by
    have hrpow_pos : 0 < s₁ ^ ((q - 1) / (p - 1)) := Real.rpow_pos_of_pos hs₁_pos _
    have hy_lt := hy.2
    rw [rpow_sub_div_mul_s1_rpow hq hqp hκ hx hz,
      show bellmanS1OfXYZ p κ x z = s₁ from rfl] at hy_lt
    rw [bellmanS2OfXY_def, lt_div_iff₀ (mul_pos hκ_pos hy0)]
    convert (lt_div_iff₀ (mul_pos hκ_pos hrpow_pos)).mp hy_lt using 1
    ring
  have hs₂_Ioo : bellmanS2OfXY q κ x y ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    ⟨hrpow_lt_s₂, hs₂_lt1⟩
  have hdiff_t := differentiableAt_bellmanT_s2_Ioo hq hqp hs₁_Ioo hs₂_Ioo
  have hd_s₂ : HasDerivAt (fun u ↦ bellmanS2OfXY q κ x u)
      (-(x ^ q / (κ ^ (q - 1) * y ^ 2))) y := by
    have hinv := (hasDerivAt_inv hy0.ne').const_mul (x ^ q / κ ^ (q - 1))
    have hfun : (fun u : ℝ ↦ (x ^ q / κ ^ (q - 1)) * u⁻¹) = fun u ↦ bellmanS2OfXY q κ x u := by
      ext u
      rw [bellmanS2OfXY_def, ← div_eq_mul_inv, div_div]
    rw [hfun] at hinv
    convert hinv using 1
    ring
  have hcomp := hdiff_t.hasDerivAt.comp y hd_s₂
  have hfn : (bellmanT p q s₁ ∘ fun u ↦ bellmanS2OfXY q κ x u) =
      fun u ↦ bellmanLambda p q κ x u z := by
    ext u
    exact (bellmanLambda_def p q κ x u z).symm
  rwa [hfn] at hcomp

/-- **Main Theorem `\eqref{eq:2p2}`** (lines 180–199 of `main.tex`):
monotonicity and derivative signs of `y ↦ bellmanLambda p q κ x y z` on
`(x ^ q / κ ^ (q - 1), x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))]`. -/
theorem main_theorem_2p2 {p q κ x z : ℝ} (hq : 1 < q) (hqp : q < p)
    (hκ : 0 < κ) (hx : 0 < x) (hz : 0 < z) (hs₁_lt : bellmanS1OfXYZ p κ x z < 1) :
    let a := x ^ q / κ ^ (q - 1)
    let b := x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))
    let y₀ := bellmanY0 p q κ x z
    let y' := bellmanYPrime p q κ x z
    (∀ y ∈ Ioo y₀ y', deriv (fun u ↦ bellmanLambda p q κ x u z) y < 0) ∧
    (∀ y ∈ Ioo y' b, deriv (fun u ↦ bellmanLambda p q κ x u z) y < 0) ∧
    (∀ y ∈ Ioo a y₀, 0 < deriv (fun u ↦ bellmanLambda p q κ x u z) y) ∧
    ContinuousOn (fun u ↦ bellmanLambda p q κ x u z) (Ioc a b) ∧
    StrictMonoOn (fun u ↦ bellmanLambda p q κ x u z) (Ioc a y₀) ∧
    StrictAntiOn (fun u ↦ bellmanLambda p q κ x u z) (Icc y₀ b) := by
  intro a b y₀ y'
  have hκ_pos : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ _
  have hxq_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx _
  have ha_pos : 0 < a := div_pos hxq_pos hκ_pos
  set s₁ := bellmanS1OfXYZ p κ x z
  have hs₁_eq : bellmanS1OfXYZ p κ x z = s₁ := rfl
  have hs₁_pos : 0 < s₁ := by
    dsimp only [s₁]; rw [bellmanS1OfXYZ_def]
    exact div_pos (Real.rpow_pos_of_pos hx _) (mul_pos (Real.rpow_pos_of_pos hκ _) hz)
  have hs₁_Ioo : s₁ ∈ Ioo 0 1 := ⟨hs₁_pos, hs₁_lt⟩
  have hy₀_mem := bellmanY0_mem_Ioo hq hqp hκ hx hz hs₁_lt
  obtain ⟨hy'_eq, hy₀_lt_hy', hy'_le_b⟩ := bellmanYPrime_eq_and_bounds hq hqp hκ hx hz hs₁_lt
  obtain ⟨h_lower, _, h_mid, h_upper, hcont_t, hmono_t, hanti_t⟩ :=
    main_theorem_2p1 hq hqp hs₁_Ioo
  have hs₂_order : ∀ {u v : ℝ}, 0 < u → u < v → bellmanS2OfXY q κ x v < bellmanS2OfXY q κ x u := by
    intro u v hu huv
    rw [bellmanS2OfXY_def, bellmanS2OfXY_def]
    exact div_lt_div_of_pos_left hxq_pos (mul_pos hκ_pos hu) (mul_lt_mul_of_pos_left huv hκ_pos)
  have hs₂_y₀ : bellmanS2OfXY q κ x y₀ = bellmanS2Prime p q s₁ := by
    dsimp only [y₀]; rw [bellmanS2OfXY_def, bellmanY0_def, hs₁_eq]
    have hs'₂_pos : 0 < bellmanS2Prime p q s₁ := (bellmanS2Prime_mem_Ioo hq hqp hs₁_Ioo).1
    field_simp [hκ_pos.ne', hxq_pos.ne', hs'₂_pos.ne']
  have hs₂_y' : bellmanS2OfXY q κ x y' = bellmanS2Star p q s₁ := by
    dsimp only [y']; rw [bellmanS2OfXY_def, hy'_eq, hs₁_eq]
    have hs_star_pos : 0 < bellmanS2Star p q s₁ :=
      (Real.rpow_pos_of_pos hs₁_pos _).trans_le (bellmanS2Star_mem_Ico hq hqp hs₁_Ioo).1
    field_simp [hκ_pos.ne', hxq_pos.ne', hs_star_pos.ne']
  have hs₂_b : bellmanS2OfXY q κ x b = s₁ ^ ((q - 1) / (p - 1)) := by
    dsimp only [b]; rw [bellmanS2OfXY_def, rpow_sub_div_mul_s1_rpow hq hqp hκ hx hz, hs₁_eq]
    have hrpow_pos : 0 < s₁ ^ ((q - 1) / (p - 1)) := Real.rpow_pos_of_pos hs₁_pos _
    field_simp [hκ_pos.ne', hxq_pos.ne', hrpow_pos.ne']
  have hs₂_maps : MapsTo (fun u ↦ bellmanS2OfXY q κ x u) (Ioc a b)
      (Ico (s₁ ^ ((q - 1) / (p - 1))) 1) := by
    intro u hu
    have hu_pos : 0 < u := ha_pos.trans hu.1
    refine ⟨?_, ?_⟩
    · rw [← hs₂_b]
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact le_rfl
      · exact (hs₂_order hu_pos hlt).le
    · dsimp only
      rw [bellmanS2OfXY_def, div_lt_one (mul_pos hκ_pos hu_pos), ← div_lt_iff₀' hκ_pos]
      exact hu.1
  have h_y₀_y' : ∀ y ∈ Ioo y₀ y', deriv (fun u ↦ bellmanLambda p q κ x u z) y < 0 := by
    intro y hy
    have hy_pos : 0 < y := (ha_pos.trans hy₀_mem.1).trans hy.1
    have hy_Ioo : y ∈ Ioo a b := ⟨hy₀_mem.1.trans hy.1, hy.2.trans_le hy'_le_b⟩
    rw [(hasDerivAt_bellmanLambda_y hq hqp hκ hx hz hy_Ioo).deriv]
    refine mul_neg_of_pos_of_neg (h_mid _ ⟨?_, ?_⟩)
      (neg_neg_of_pos (div_pos hxq_pos (mul_pos hκ_pos (sq_pos_of_pos hy_pos))))
    · rw [← hs₂_y']; exact hs₂_order hy_pos hy.2
    · rw [← hs₂_y₀]; exact hs₂_order (ha_pos.trans hy₀_mem.1) hy.1
  have h_y'_b : ∀ y ∈ Ioo y' b, deriv (fun u ↦ bellmanLambda p q κ x u z) y < 0 := by
    intro y hy
    have hy_pos : 0 < y := ((ha_pos.trans hy₀_mem.1).trans hy₀_lt_hy').trans hy.1
    have hy_Ioo : y ∈ Ioo a b := ⟨(hy₀_mem.1.trans hy₀_lt_hy').trans hy.1, hy.2⟩
    rw [(hasDerivAt_bellmanLambda_y hq hqp hκ hx hz hy_Ioo).deriv]
    refine mul_neg_of_pos_of_neg (h_lower _ ⟨?_, ?_⟩)
      (neg_neg_of_pos (div_pos hxq_pos (mul_pos hκ_pos (sq_pos_of_pos hy_pos))))
    · rw [← hs₂_b]; exact hs₂_order hy_pos hy.2
    · rw [← hs₂_y']; exact hs₂_order ((ha_pos.trans hy₀_mem.1).trans hy₀_lt_hy') hy.1
  have h_a_y₀ : ∀ y ∈ Ioo a y₀, 0 < deriv (fun u ↦ bellmanLambda p q κ x u z) y := by
    intro y hy
    have hy_pos : 0 < y := ha_pos.trans hy.1
    have hy_Ioo : y ∈ Ioo a b := ⟨hy.1, hy.2.trans hy₀_mem.2⟩
    rw [(hasDerivAt_bellmanLambda_y hq hqp hκ hx hz hy_Ioo).deriv]
    refine mul_pos_of_neg_of_neg (h_upper _ ⟨?_, ?_⟩)
      (neg_neg_of_pos (div_pos hxq_pos (mul_pos hκ_pos (sq_pos_of_pos hy_pos))))
    · rw [← hs₂_y₀]; exact hs₂_order hy_pos hy.2
    · rw [bellmanS2OfXY_def, div_lt_one (mul_pos hκ_pos hy_pos), ← div_lt_iff₀' hκ_pos]
      exact hy.1
  have hcont_lam : ContinuousOn (fun u ↦ bellmanLambda p q κ x u z) (Ioc a b) := by
    have hs₂_cont : ContinuousOn (fun u ↦ bellmanS2OfXY q κ x u) (Ioc a b) := by
      have hfn : (fun u ↦ bellmanS2OfXY q κ x u) = fun u ↦ x ^ q / (κ ^ (q - 1) * u) := by
        ext u; exact bellmanS2OfXY_def q κ x u
      rw [hfn]
      exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun u hu ↦ (mul_pos hκ_pos (ha_pos.trans hu.1)).ne'
    have hcomp := hcont_t.comp hs₂_cont hs₂_maps
    convert hcomp using 1
    ext u
    exact bellmanLambda_def p q κ x u z
  have hmono_lam : StrictMonoOn (fun u ↦ bellmanLambda p q κ x u z) (Ioc a y₀) := by
    intro u hu v hv huv
    have hu_pos : 0 < u := ha_pos.trans hu.1
    have hu_ge : bellmanS2Prime p q s₁ ≤ bellmanS2OfXY q κ x v := by
      rw [← hs₂_y₀]
      rcases eq_or_lt_of_le hv.2 with rfl | hlt
      · exact le_rfl
      · exact (hs₂_order (ha_pos.trans hv.1) hlt).le
    have hu_lt1 : bellmanS2OfXY q κ x u < 1 := (hs₂_maps ⟨hu.1, hu.2.trans hy₀_mem.2.le⟩).2
    have hv_lt1 : bellmanS2OfXY q κ x v < 1 := (hs₂_maps ⟨hv.1, hv.2.trans hy₀_mem.2.le⟩).2
    exact hanti_t ⟨hu_ge, hv_lt1⟩ ⟨hu_ge.trans (hs₂_order hu_pos huv).le, hu_lt1⟩
      (hs₂_order hu_pos huv)
  have hanti_lam : StrictAntiOn (fun u ↦ bellmanLambda p q κ x u z) (Icc y₀ b) := by
    intro u hu v hv huv
    have hu_pos : 0 < u := (ha_pos.trans hy₀_mem.1).trans_le hu.1
    have hv_ge : s₁ ^ ((q - 1) / (p - 1)) ≤ bellmanS2OfXY q κ x v :=
      (hs₂_maps ⟨hy₀_mem.1.trans_le hv.1, hv.2⟩).1
    have hu_le : bellmanS2OfXY q κ x u ≤ bellmanS2Prime p q s₁ := by
      rw [← hs₂_y₀]
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · exact le_rfl
      · exact (hs₂_order (ha_pos.trans hy₀_mem.1) hlt).le
    exact hmono_t ⟨hv_ge, (hs₂_order hu_pos huv).le.trans hu_le⟩
      ⟨hv_ge.trans (hs₂_order hu_pos huv).le, hu_le⟩ (hs₂_order hu_pos huv)
  exact ⟨h_y₀_y', h_y'_b, h_a_y₀, hcont_lam, hmono_lam, hanti_lam⟩

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness showing that for `q = 2, p = 3`, `bellmanDomain 3 2` and every case
interval `(a₀, s₂^*)`, `(s₂^*, s'₂)`, and `(s'₂, 1)` are jointly inhabited. -/
theorem nonvacuity_bellmanDomain_regimes :
    ∃ s₁ ∈ Ioo (0 : ℝ) 1,
      (s₁, bellmanS2Prime 3 2 s₁) ∈ bellmanDomain 3 2 ∧
      ((bellmanS2Star 3 2 s₁ + bellmanS2Prime 3 2 s₁) / 2 ∈
        Ioo (bellmanS2Star 3 2 s₁) (bellmanS2Prime 3 2 s₁)) ∧
      ((bellmanS2Prime 3 2 s₁ + 1) / 2 ∈ Ioo (bellmanS2Prime 3 2 s₁) 1) ∧
      ∃ s₁b ∈ Ioo (0 : ℝ) 1,
        (s₁b ^ (((2 : ℝ) - 1) / (3 - 1)) + bellmanS2Star 3 2 s₁b) / 2 ∈
          Ioo (s₁b ^ (((2 : ℝ) - 1) / (3 - 1))) (bellmanS2Star 3 2 s₁b) := by
  have hq : (1 : ℝ) < 2 := by norm_num
  have hqp : (2 : ℝ) < 3 := by norm_num
  have hs₁ : (1 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs'₂ := bellmanS2Prime_mem_Ioo hq hqp hs₁
  obtain ⟨s₁b, hs₁b, hgt⟩ := exists_s1_bellmanS2DoublePrime_gt hq hqp
  have hlt_star : s₁b ^ (((2 : ℝ) - 1) / (3 - 1)) < bellmanS2Star 3 2 s₁b := by
    rw [bellmanS2Star_def]
    exact lt_max_of_lt_right hgt
  refine ⟨1 / 4, hs₁, bellmanS2Prime_mem_bellmanDomain hq hqp hs₁,
    ⟨by linarith [hs_thresh.2], by linarith [hs_thresh.2]⟩,
    ⟨by linarith [hs'₂.2], by linarith [hs'₂.2]⟩,
    s₁b, hs₁b, ⟨by linarith, by linarith⟩⟩

/-- Non-vacuity witness for the `(q, p, κ, x, y, z)` parameterization and `\eqref{eq:2p2}`–
`\eqref{eq:2p4}`. -/
theorem nonvacuity_bellmanLambda_xyz :
    ∃ y : ℝ,
      (bellmanS1OfXYZ 3 2 1 1, bellmanS2OfXY 2 2 1 y) ∈ bellmanDomain 3 2 ∧
      y ∈ Ioo (bellmanY0 3 2 2 1 1) (bellmanYPrime 3 2 2 1 1) ∧
      deriv (fun u ↦ bellmanLambda 3 2 2 1 u 1) y < 0 := by
  have hq : (1 : ℝ) < 2 := by norm_num
  have hqp : (2 : ℝ) < 3 := by norm_num
  have hκ : (0 : ℝ) < 2 := by norm_num
  have hx : (0 : ℝ) < 1 := by norm_num
  have hz : (0 : ℝ) < 1 := by norm_num
  have hs₁_lt : bellmanS1OfXYZ 3 2 1 1 < 1 := by
    rw [bellmanS1OfXYZ_def]
    norm_num
  have hy0_mem := bellmanY0_mem_Ioo hq hqp hκ hx hz hs₁_lt
  obtain ⟨_, hy0_lt_hy', hy'_le⟩ := bellmanYPrime_eq_and_bounds hq hqp hκ hx hz hs₁_lt
  obtain ⟨h2p2, _, _, _, _, _⟩ := main_theorem_2p2 hq hqp hκ hx hz hs₁_lt
  have hy_mem : (bellmanY0 3 2 2 1 1 + bellmanYPrime 3 2 2 1 1) / 2 ∈
      Ioo (bellmanY0 3 2 2 1 1) (bellmanYPrime 3 2 2 1 1) :=
    ⟨by linarith, by linarith⟩
  have hy_pos : 0 < (bellmanY0 3 2 2 1 1 + bellmanYPrime 3 2 2 1 1) / 2 := by
    have ha_pos : 0 < (1 : ℝ) ^ (2 : ℝ) / 2 ^ ((2 : ℝ) - 1) := by norm_num
    exact (ha_pos.trans hy0_mem.1).trans hy_mem.1
  have hy_dom : (bellmanS1OfXYZ 3 2 1 1,
      bellmanS2OfXY 2 2 1 ((bellmanY0 3 2 2 1 1 + bellmanYPrime 3 2 2 1 1) / 2)) ∈
      bellmanDomain 3 2 :=
    (xyz_mem_bellmanDomain_iff hq hqp hκ hx hy_pos hz).mp
      ⟨hy0_mem.1.trans hy_mem.1, hy_mem.2.le.trans hy'_le⟩
  exact ⟨_, hy_dom, hy_mem, h2p2 _ hy_mem⟩

end Papers.arxiv_2501_14236
