module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geng Chen, Faris A. El-Katri, Yanbo Hu, and
   Yannan Shen, "Singularity formation for the supersonic inward wave of compressible Euler
   equations with radial symmetry", arXiv:2511.15180 (2025; staged TeX gamma3_Nov12.tex),
   https://arxiv.org/abs/2511.15180. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.ODE.ScalarComparison

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Characteristic Curves, Lens Domain, and Comparison Tools

This module formalizes the characteristic geometry, directional derivatives along characteristic
curves, domain confinement inside the characteristic lens $\Omega_T$, backward characteristic
existence via global bounded locally Lipschitz flows, and first-exit / integrating-factor
comparison estimates used in Section 3 of `arXiv:2511.15180v1` (`gamma3_Nov12.tex`).

## Main declarations

- `Papers.arxiv_2511_15180.IsCharCurve1On`, `Papers.arxiv_2511_15180.IsCharCurve2On`: 1- and
  2-characteristic ODE predicates `dr₁/dt = u(r₁, t) - h(r₁, t)` and
  `dr₂/dt = u(r₂, t) + h(r₂, t)` on a time set `I ⊆ ℝ`.
- `Papers.arxiv_2511_15180.charLensOmega`: characteristic lens domain
  $\Omega_T = \{(r, t) \mid 0 \le t \le T,\ \bar{r}_1(t) \le r \le \bar{r}_2(t)\}$.
- `Papers.arxiv_2511_15180.mem_charLensOmega_iff`,
  `Papers.arxiv_2511_15180.mem_charLensOmega_zero_iff`,
  `Papers.arxiv_2511_15180.isCompact_charLensOmega`: membership, initial slice, and compactness
  of $\Omega_T$.
- `Papers.arxiv_2511_15180.hasFDerivAt_uncurry_of_partials`,
  `Papers.arxiv_2511_15180.hasDerivAt_comp_char1`,
  `Papers.arxiv_2511_15180.hasDerivAt_comp_char2`: total differentiability from partial
  derivatives and directional chain rule along 1- and 2-characteristics.
- `Papers.arxiv_2511_15180.char1_le_char1_of_le_at_end`,
  `Papers.arxiv_2511_15180.char2_le_char2_of_le_at_end`,
  `Papers.arxiv_2511_15180.char2_le_char1_of_le_at_end`,
  `Papers.arxiv_2511_15180.char1_mem_charLensOmega`,
  `Papers.arxiv_2511_15180.char2_mem_charLensOmega`: backward characteristic ordering and
  confinement inside $\Omega_T$.
- `Papers.arxiv_2511_15180.exists_lipschitzOn_char1_of_contDiffOn`,
  `Papers.arxiv_2511_15180.exists_lipschitzOn_char2_of_contDiffOn`,
  `Papers.arxiv_2511_15180.exists_char1_through`,
  `Papers.arxiv_2511_15180.exists_char2_through`,
  `Papers.arxiv_2511_15180.exists_char1_in_charLensOmega`,
  `Papers.arxiv_2511_15180.exists_char2_in_charLensOmega`: Lipschitz bounds on compact subsets,
  existence of 1- and 2-characteristics through any point of a compact subset of an open $C^1$
  domain, and backward confinement inside $\Omega_T$.
- `Papers.arxiv_2511_15180.deriv_nonneg_at_upper_exit`,
  `Papers.arxiv_2511_15180.deriv_nonpos_at_lower_exit`,
  `Papers.arxiv_2511_15180.lower_bound_of_log_deriv_ge`: first-exit derivative sign conditions
  and exponential lower bound from logarithmic derivative inequalities.

## Source correspondence

- `arXiv:2511.15180` (`gamma3_Nov12.tex`), Section 3:
  - `\eqref{3.6}`: `IsCharCurve1On`, `IsCharCurve2On`.
  - `\eqref{3.7}`: `charLensOmega`, `mem_charLensOmega_iff`, `mem_charLensOmega_zero_iff`.
  - `\eqref{3.10}`, `\eqref{3.15}`, `\eqref{3.20}`: `deriv_nonneg_at_upper_exit`,
    `deriv_nonpos_at_lower_exit`.
  - `\eqref{3.16}`: `lower_bound_of_log_deriv_ge`.
  - Proof of Lemma 3.1 and Theorem 3.1: `hasDerivAt_comp_char1`,
    `hasDerivAt_comp_char2`, `char1_mem_charLensOmega`, `char2_mem_charLensOmega`,
    `exists_char1_through`, `exists_char2_through`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2511_15180

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### 1. Characteristic Curves and Characteristic Lens Domain -/

/-- A curve `r₁ : ℝ → ℝ` is a `1`-characteristic on `I ⊆ ℝ` for `(h, u)` if
`dr₁/dt = u(r₁(t), t) - h(r₁(t), t)` for all `t ∈ I`. -/
def IsCharCurve1On (h u : ℝ → ℝ → ℝ) (r₁ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt r₁ (u (r₁ t) t - h (r₁ t) t) t

/-- A curve `r₂ : ℝ → ℝ` is a `2`-characteristic on `I ⊆ ℝ` for `(h, u)` if
`dr₂/dt = u(r₂(t), t) + h(r₂(t), t)` for all `t ∈ I`. -/
def IsCharCurve2On (h u : ℝ → ℝ → ℝ) (r₂ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt r₂ (u (r₂ t) t + h (r₂ t) t) t

/-- Restriction of a `1`-characteristic to a subinterval. -/
theorem IsCharCurve1On.mono {h u : ℝ → ℝ → ℝ} {r₁ : ℝ → ℝ} {I J : Set ℝ}
    (hr : IsCharCurve1On h u r₁ J) (hIJ : I ⊆ J) : IsCharCurve1On h u r₁ I :=
  fun t ht ↦ hr t (hIJ ht)

/-- Restriction of a `2`-characteristic to a subinterval. -/
theorem IsCharCurve2On.mono {h u : ℝ → ℝ → ℝ} {r₂ : ℝ → ℝ} {I J : Set ℝ}
    (hr : IsCharCurve2On h u r₂ J) (hIJ : I ⊆ J) : IsCharCurve2On h u r₂ I :=
  fun t ht ↦ hr t (hIJ ht)

/-- The characteristic lens domain `Ω_T = {(r, t) | 0 ≤ t ≤ T ∧ rBar₁(t) ≤ r ≤ rBar₂(t)}`. -/
def charLensOmega (rBar₁ rBar₂ : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ T ∧ rBar₁ p.2 ≤ p.1 ∧ p.1 ≤ rBar₂ p.2}

/-- Membership characterization for `charLensOmega`. -/
@[simp]
theorem mem_charLensOmega_iff {rBar₁ rBar₂ : ℝ → ℝ} {T r t : ℝ} :
    (r, t) ∈ charLensOmega rBar₁ rBar₂ T ↔ 0 ≤ t ∧ t ≤ T ∧ rBar₁ t ≤ r ∧ r ≤ rBar₂ t :=
  Iff.rfl

/-- Characterization of the initial `t = 0` slice of `charLensOmega`. -/
theorem mem_charLensOmega_zero_iff {rBar₁ rBar₂ : ℝ → ℝ} {T r : ℝ} (hT : 0 ≤ T) :
    (r, 0) ∈ charLensOmega rBar₁ rBar₂ T ↔ r ∈ Set.Icc (rBar₁ 0) (rBar₂ 0) := by
  simp [hT]

/-- If the boundary curves `rBar₁, rBar₂` are continuous on `[0, T]`, then `charLensOmega` is
compact. -/
theorem isCompact_charLensOmega {rBar₁ rBar₂ : ℝ → ℝ} {T : ℝ}
    (h1 : ContinuousOn rBar₁ (Set.Icc 0 T)) (h2 : ContinuousOn rBar₂ (Set.Icc 0 T)) :
    IsCompact (charLensOmega rBar₁ rBar₂ T) := by
  rcases lt_or_ge T 0 with hT | hT
  · have hemp : charLensOmega rBar₁ rBar₂ T = ∅ := by
      ext ⟨r, t⟩
      simp only [mem_charLensOmega_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro ht0 htT
      linarith
    rw [hemp]
    exact isCompact_empty
  · obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
    have hsub : charLensOmega rBar₁ rBar₂ T ⊆ Set.Icc (-C₁) C₂ ×ˢ Set.Icc 0 T := by
      rintro ⟨r, t⟩ ⟨ht0, htT, hlow, hhigh⟩
      have hb1 : -C₁ ≤ rBar₁ t :=
        neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using hC₁ t ⟨ht0, htT⟩)
      have hb2 : rBar₂ t ≤ C₂ :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC₂ t ⟨ht0, htT⟩)
      exact ⟨⟨hb1.trans hlow, hhigh.trans hb2⟩, ⟨ht0, htT⟩⟩
    have hclosed : IsClosed (charLensOmega rBar₁ rBar₂ T) := by
      let strip : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
      have hstrip : IsClosed strip := isClosed_univ.prod isClosed_Icc
      have h1' : ContinuousOn (fun p : ℝ × ℝ ↦ (rBar₁ p.2, p.1)) strip :=
        (h1.comp continuous_snd.continuousOn fun p hp ↦ (Set.mem_prod.1 hp).2).prodMk
          continuous_fst.continuousOn
      have h2' : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, rBar₂ p.2)) strip :=
        continuous_fst.continuousOn.prodMk
          (h2.comp continuous_snd.continuousOn fun p hp ↦ (Set.mem_prod.1 hp).2)
      have hc_le : IsClosed {q : ℝ × ℝ | q.1 ≤ q.2} := isClosed_le continuous_fst continuous_snd
      have hc1 : IsClosed (strip ∩ {p : ℝ × ℝ | rBar₁ p.2 ≤ p.1}) :=
        h1'.preimage_isClosed_of_isClosed hstrip hc_le
      have hc2 : IsClosed (strip ∩ {p : ℝ × ℝ | p.1 ≤ rBar₂ p.2}) :=
        h2'.preimage_isClosed_of_isClosed hstrip hc_le
      have heq : charLensOmega rBar₁ rBar₂ T =
          (strip ∩ {p : ℝ × ℝ | rBar₁ p.2 ≤ p.1}) ∩ (strip ∩ {p : ℝ × ℝ | p.1 ≤ rBar₂ p.2}) := by
        ext ⟨r, t⟩
        simp only [strip, mem_charLensOmega_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
          Set.mem_Icc, true_and, Set.mem_ofPred_eq]
        tauto
      rw [heq]
      exact hc1.inter hc2
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-! ### 2. Chain Rule along Characteristic Curves -/

/-- Total Fréchet differentiability of `Function.uncurry f` at `(r₀, t₀) ∈ U` from a continuous
spatial partial derivative `fr` on an open neighborhood `U` and a temporal partial derivative `ft`
at `(r₀, t₀)`. -/
theorem hasFDerivAt_uncurry_of_partials {f fr ft : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U)
    (hfr : ∀ p ∈ U, HasDerivAt (fun r ↦ f r p.2) (fr p.1 p.2) p.1)
    (hfr_cont : ContinuousOn (Function.uncurry fr) U)
    {r₀ t₀ : ℝ} (hp : (r₀, t₀) ∈ U)
    (hft : HasDerivAt (fun t ↦ f r₀ t) (ft r₀ t₀) t₀) :
    HasFDerivAt (Function.uncurry f)
      (ft r₀ t₀ • ContinuousLinearMap.snd ℝ ℝ ℝ + fr r₀ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (r₀, t₀) := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    ft r₀ t₀ • ContinuousLinearMap.snd ℝ ℝ ℝ + fr r₀ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.isOpen_iff.1 hU (r₀, t₀) hp
  have hfr_at : ContinuousAt (Function.uncurry fr) (r₀, t₀) :=
    hfr_cont.continuousAt (hU.mem_nhds hp)
  obtain ⟨δ₁, hδ₁_pos, hfr_close⟩ := Metric.continuousAt_iff.1 hfr_at (c / 2) (half_pos hc)
  have hft_lim := Asymptotics.isLittleO_iff.1 hft.isLittleO (half_pos hc)
  obtain ⟨δ₂, hδ₂_pos, hft_close⟩ := Metric.mem_nhds_iff.1 hft_lim
  let δ : ℝ := min δ₀ (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min hδ₁_pos hδ₂_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt_δ₀ : ‖h‖ < δ₀ := hh.trans_le (min_le_left _ _)
  have hh_lt_δ₁ : ‖h‖ < δ₁ := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_lt_δ₂ : ‖h‖ < δ₂ := hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hh1_le : |h.1| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
  have hh2_le : |h.2| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le h
  have hpart_t : |f r₀ (t₀ + h.2) - f r₀ t₀ - ft r₀ t₀ * h.2| ≤ (c / 2) * |h.2| := by
    have ht_ball : t₀ + h.2 ∈ Metric.ball t₀ δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact hh2_le.trans_lt hh_lt_δ₂
    have h1 := Set.mem_ofPred_eq.mp (hft_close ht_ball)
    simpa only [add_sub_cancel_left, Real.norm_eq_abs, smul_eq_mul, mul_comm (ft r₀ t₀)] using h1
  have hr_dist : ∀ r ∈ Set.uIcc r₀ (r₀ + h.1), |r - r₀| ≤ |h.1| := by
    intro r hr
    rcases le_total r₀ (r₀ + h.1) with hle | hge
    · rw [Set.uIcc_of_le hle] at hr
      rw [abs_of_nonneg (sub_nonneg.2 hr.1), abs_of_nonneg (by linarith)]
      linarith [hr.2]
    · rw [Set.uIcc_of_ge hge] at hr
      rw [abs_of_nonpos (sub_nonpos.2 hr.2), abs_of_nonpos (by linarith)]
      linarith [hr.1]
  let g : ℝ → ℝ := fun r ↦ f r (t₀ + h.2) - fr r₀ t₀ * r
  have hg_deriv : ∀ r ∈ Set.uIcc r₀ (r₀ + h.1),
      HasDerivWithinAt g (fr r (t₀ + h.2) - fr r₀ t₀) (Set.uIcc r₀ (r₀ + h.1)) r := by
    intro r hr
    have hmemU : (r, t₀ + h.2) ∈ U := by
      apply hball₀
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq]
        exact (hr_dist r hr).trans_lt (hh1_le.trans_lt hh_lt_δ₀)
      · rw [Real.dist_eq, add_sub_cancel_left]
        exact hh2_le.trans_lt hh_lt_δ₀
    have h1 := hfr (r, t₀ + h.2) hmemU
    have h2 : HasDerivAt (fun s : ℝ ↦ fr r₀ t₀ * s) (fr r₀ t₀) r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul (fr r₀ t₀)
    exact (h1.sub h2).hasDerivWithinAt
  have hg_bound : ∀ r ∈ Set.uIcc r₀ (r₀ + h.1), ‖fr r (t₀ + h.2) - fr r₀ t₀‖ ≤ c / 2 := by
    intro r hr
    have hball_pt : (r, t₀ + h.2) ∈ Metric.ball (r₀, t₀) δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq]
        exact (hr_dist r hr).trans_lt (hh1_le.trans_lt hh_lt_δ₁)
      · rw [Real.dist_eq, add_sub_cancel_left]
        exact hh2_le.trans_lt hh_lt_δ₁
    have h1 := hfr_close hball_pt
    rw [Real.dist_eq] at h1
    exact h1.le
  have hpart_r : |f (r₀ + h.1) (t₀ + h.2) - f r₀ (t₀ + h.2) - fr r₀ t₀ * h.1| ≤
      (c / 2) * |h.1| := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun r ↦ fr r (t₀ + h.2) - fr r₀ t₀) (s := Set.uIcc r₀ (r₀ + h.1))
      (C := c / 2) hg_deriv hg_bound (convex_uIcc r₀ (r₀ + h.1)) left_mem_uIcc right_mem_uIcc
    have heq1 : g (r₀ + h.1) - g r₀ =
        f (r₀ + h.1) (t₀ + h.2) - f r₀ (t₀ + h.2) - fr r₀ t₀ * h.1 := by
      dsimp [g]
      ring
    have heq2 : ‖(r₀ + h.1) - r₀‖ = |h.1| := by
      rw [add_sub_cancel_left, Real.norm_eq_abs]
    rw [heq1, heq2, Real.norm_eq_abs] at hmv
    exact hmv
  have hsplit : Function.uncurry f ((r₀, t₀) + h) - Function.uncurry f (r₀, t₀) - L h =
      (f (r₀ + h.1) (t₀ + h.2) - f r₀ (t₀ + h.2) - fr r₀ t₀ * h.1) +
        (f r₀ (t₀ + h.2) - f r₀ t₀ - ft r₀ t₀ * h.2) := by
    dsimp only [L, Function.uncurry]
    simp only [Prod.fst_add, Prod.snd_add, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  rw [Real.norm_eq_abs, hsplit]
  calc
    |(f (r₀ + h.1) (t₀ + h.2) - f r₀ (t₀ + h.2) - fr r₀ t₀ * h.1) +
        (f r₀ (t₀ + h.2) - f r₀ t₀ - ft r₀ t₀ * h.2)|
        ≤ |f (r₀ + h.1) (t₀ + h.2) - f r₀ (t₀ + h.2) - fr r₀ t₀ * h.1| +
            |f r₀ (t₀ + h.2) - f r₀ t₀ - ft r₀ t₀ * h.2| := abs_add_le _ _
    _ ≤ (c / 2) * |h.1| + (c / 2) * |h.2| := add_le_add hpart_r hpart_t
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by gcongr
    _ = c * ‖h‖ := by ring

/-- Chain rule along a `1`-characteristic: if `Function.uncurry f` has Fréchet derivative
`ft • snd + fr • fst` at `(r₁ t₀, t₀)` and `r₁` is a `1`-characteristic at `t₀`, then
`s ↦ f (r₁ s) s` has derivative `ft (r₁ t₀) t₀ + (u (r₁ t₀) t₀ - h (r₁ t₀) t₀) * fr (r₁ t₀) t₀`
at `t₀`. -/
theorem hasDerivAt_comp_char1 {f fr ft h u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t₀ : ℝ}
    (hf : HasFDerivAt (Function.uncurry f)
      (ft (γ t₀) t₀ • ContinuousLinearMap.snd ℝ ℝ ℝ +
        fr (γ t₀) t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (γ t₀, t₀))
    (hγ : HasDerivAt γ (u (γ t₀) t₀ - h (γ t₀) t₀) t₀) :
    HasDerivAt (fun s ↦ f (γ s) s)
      (ft (γ t₀) t₀ + (u (γ t₀) t₀ - h (γ t₀) t₀) * fr (γ t₀) t₀) t₀ := by
  have hpair : HasFDerivAt (fun s : ℝ ↦ (γ s, s))
      ((ContinuousLinearMap.toSpanSingleton ℝ (u (γ t₀) t₀ - h (γ t₀) t₀)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ 1)) t₀ :=
    hγ.hasFDerivAt.prodMk (hasDerivAt_id' t₀).hasFDerivAt
  have hcomp := (hf.comp (f := fun s : ℝ ↦ (γ s, s)) t₀ hpair).hasDerivAt
  have hval :
      ((ft (γ t₀) t₀ • ContinuousLinearMap.snd ℝ ℝ ℝ +
        fr (γ t₀) t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ (u (γ t₀) t₀ - h (γ t₀) t₀)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ 1))) 1 =
        ft (γ t₀) t₀ + (u (γ t₀) t₀ - h (γ t₀) t₀) * fr (γ t₀) t₀ := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  simpa only [Function.comp_def, Function.uncurry_apply_pair, hval] using hcomp

/-- Chain rule along a `2`-characteristic: if `Function.uncurry f` has Fréchet derivative
`ft • snd + fr • fst` at `(r₂ t₀, t₀)` and `r₂` is a `2`-characteristic at `t₀`, then
`s ↦ f (r₂ s) s` has derivative `ft (r₂ t₀) t₀ + (u (r₂ t₀) t₀ + h (r₂ t₀) t₀) * fr (r₂ t₀) t₀`
at `t₀`. -/
theorem hasDerivAt_comp_char2 {f fr ft h u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t₀ : ℝ}
    (hf : HasFDerivAt (Function.uncurry f)
      (ft (γ t₀) t₀ • ContinuousLinearMap.snd ℝ ℝ ℝ +
        fr (γ t₀) t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (γ t₀, t₀))
    (hγ : HasDerivAt γ (u (γ t₀) t₀ + h (γ t₀) t₀) t₀) :
    HasDerivAt (fun s ↦ f (γ s) s)
      (ft (γ t₀) t₀ + (u (γ t₀) t₀ + h (γ t₀) t₀) * fr (γ t₀) t₀) t₀ := by
  have hpair : HasFDerivAt (fun s : ℝ ↦ (γ s, s))
      ((ContinuousLinearMap.toSpanSingleton ℝ (u (γ t₀) t₀ + h (γ t₀) t₀)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ 1)) t₀ :=
    hγ.hasFDerivAt.prodMk (hasDerivAt_id' t₀).hasFDerivAt
  have hcomp := (hf.comp (f := fun s : ℝ ↦ (γ s, s)) t₀ hpair).hasDerivAt
  have hval :
      ((ft (γ t₀) t₀ • ContinuousLinearMap.snd ℝ ℝ ℝ +
        fr (γ t₀) t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ (u (γ t₀) t₀ + h (γ t₀) t₀)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ 1))) 1 =
        ft (γ t₀) t₀ + (u (γ t₀) t₀ + h (γ t₀) t₀) * fr (γ t₀) t₀ := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  simpa only [Function.comp_def, Function.uncurry_apply_pair, hval] using hcomp

/-! ### 3. Characteristic Ordering and Confinement in `charLensOmega` -/

/-- The positive-part squared energy `E(τ) = (max (d τ) 0) ^ 2` is differentiable at every point
where `d` is differentiable, with derivative `0` when `d τ ≤ 0` and `2 * d τ * d' τ` when
`0 < d τ`. -/
private lemma hasDerivAt_max_zero_sq {d : ℝ → ℝ} {d' τ : ℝ} (hd : HasDerivAt d d' τ) :
    HasDerivAt (fun s ↦ (max (d s) 0) ^ 2) (if d τ ≤ 0 then 0 else 2 * d τ * d') τ := by
  rcases lt_trichotomy (d τ) 0 with hlt | heq | hgt
  · split_ifs with h_le
    · have hev : (fun s ↦ (max (d s) 0) ^ 2) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with s hs
        have hmax : max (d s) 0 = 0 := max_eq_right (Set.mem_Iio.1 hs).le
        simp [hmax]
      exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev
    · exact absurd hlt.le h_le
  · split_ifs with h_le
    · rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hd_lim := Asymptotics.isLittleO_iff.1 hd.isLittleO zero_lt_one
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.1 hd_lim
      let B : ℝ := (1 + |d'|) ^ 2 + 1
      have hB_pos : 0 < B := by positivity
      let δ : ℝ := min δ₀ (c / B)
      have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hc hB_pos)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have hh_δ₀ : τ + h ∈ Metric.ball τ δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
        exact hh.trans_le (min_le_left _ _)
      have hstep1 : |d (τ + h) - h * d'| ≤ |h| := by
        have h1 := Set.mem_ofPred_eq.mp (hδ₀ hh_δ₀)
        simpa only [add_sub_cancel_left, heq, sub_zero, Real.norm_eq_abs, smul_eq_mul,
          one_mul] using h1
      have hd_bound : |d (τ + h)| ≤ (1 + |d'|) * |h| := by
        calc
          |d (τ + h)| = |(d (τ + h) - h * d') + h * d'| := by ring_nf
          _ ≤ |d (τ + h) - h * d'| + |h * d'| := abs_add_le _ _
          _ ≤ |h| + |h| * |d'| := by rw [abs_mul]; gcongr
          _ = (1 + |d'|) * |h| := by ring
      have hmax_nonneg : 0 ≤ max (d (τ + h)) 0 := le_max_right _ _
      have hmax_le : max (d (τ + h)) 0 ≤ (1 + |d'|) * |h| :=
        max_le ((le_abs_self _).trans hd_bound) (by positivity)
      have hsq_le : (max (d (τ + h)) 0) ^ 2 ≤ ((1 + |d'|) * |h|) ^ 2 :=
        pow_le_pow_left₀ hmax_nonneg hmax_le 2
      have hB_le : (1 + |d'|) ^ 2 ≤ B := by dsimp [B]; linarith
      have hh_cB : |h| ≤ c / B := hh.le.trans (min_le_right _ _)
      have hmul_c : B * |h| ≤ c := (le_div_iff₀' hB_pos).1 hh_cB
      simp only [heq, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (max (d (τ + h)) 0))]
      calc
        (max (d (τ + h)) 0) ^ 2 ≤ ((1 + |d'|) * |h|) ^ 2 := hsq_le
        _ = ((1 + |d'|) ^ 2 * |h|) * |h| := by ring
        _ ≤ (B * |h|) * |h| := by gcongr
        _ ≤ c * |h| := by gcongr
    · exact absurd heq.le h_le
  · split_ifs with h_le
    · linarith
    · have hev : (fun s ↦ (max (d s) 0) ^ 2) =ᶠ[𝓝 τ] fun s ↦ (d s) ^ 2 := by
        filter_upwards [hd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)] with s hs
        have hmax : max (d s) 0 = d s := max_eq_left (Set.mem_Ioi.1 hs).le
        simp [hmax]
      have hpow : HasDerivAt (fun s ↦ (d s) ^ 2) (2 * d τ * d') τ := by
        convert hd.pow 2 using 1
        ring
      exact hpow.congr_of_eventuallyEq hev

/-- If `d : ℝ → ℝ` is continuous on `[0, T]`, `d 0 ≤ 0`, and `|d' τ| ≤ L * |d τ|` on `(0, T)`,
then `d τ ≤ 0` on `[0, T]`. -/
private lemma nonpos_on_Icc_of_deriv_abs_le {d d' : ℝ → ℝ} {T L : ℝ}
    (hd_cont : ContinuousOn d (Set.Icc 0 T))
    (hd_deriv : ∀ τ ∈ Set.Ioo 0 T, HasDerivAt d (d' τ) τ)
    (hd0 : d 0 ≤ 0)
    (hlip : ∀ τ ∈ Set.Ioo 0 T, |d' τ| ≤ L * |d τ|) :
    ∀ τ ∈ Set.Icc 0 T, d τ ≤ 0 := by
  let E : ℝ → ℝ := fun τ ↦ (max (d τ) 0) ^ 2
  have hE_cont : ContinuousOn E (Set.Icc 0 T) :=
    (hd_cont.sup continuousOn_const).pow 2
  have hE0 : E 0 = 0 := by
    simp [E, max_eq_right hd0]
  have hE_nonneg : ∀ τ ∈ Set.Icc 0 T, 0 ≤ E τ := fun _ _ ↦ sq_nonneg _
  have hE_deriv : ∀ τ ∈ Set.Ioo 0 T,
      HasDerivAt E (if d τ ≤ 0 then 0 else 2 * d τ * d' τ) τ := fun τ hτ ↦
    hasDerivAt_max_zero_sq (hd_deriv τ hτ)
  have hE_ineq : ∀ τ ∈ Set.Ioo 0 T, deriv E τ ≤ (2 * L) * E τ := by
    intro τ hτ
    rw [(hE_deriv τ hτ).deriv]
    split_ifs with hle
    · have hEn : 0 ≤ E τ := sq_nonneg _
      by_cases hL : 0 ≤ L
      · exact mul_nonneg (by linarith) hEn
      · have hE_zero : E τ = 0 := by simp [E, max_eq_right hle]
        simp [hE_zero]
    · have hgt : 0 < d τ := not_le.1 hle
      have hmax : max (d τ) 0 = d τ := max_eq_left hgt.le
      have habs : |d τ| = d τ := abs_of_pos hgt
      have hd'_le : d' τ ≤ L * d τ := by
        have h1 := (le_abs_self (d' τ)).trans (hlip τ hτ)
        rwa [habs] at h1
      have hE_eq : E τ = (d τ) ^ 2 := by simp [E, hmax]
      rw [hE_eq]
      calc
        2 * d τ * d' τ ≤ 2 * d τ * (L * d τ) := by gcongr
        _ = 2 * L * d τ ^ 2 := by ring
  have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul
    hE_cont (fun τ hτ ↦ (hE_deriv τ hτ).differentiableAt) hE0 hE_nonneg hE_ineq
  intro τ hτ
  have hEτ : (max (d τ) 0) ^ 2 = 0 := hzero hτ
  have hmax0 : max (d τ) 0 = 0 := sq_eq_zero_iff.1 hEτ
  exact (le_max_left (d τ) 0).trans hmax0.le

/-- Backward comparison of two `1`-characteristics: if `r₁ tStar ≤ r₂ tStar` and the `1`-speed is
Lipschitz between `r₁` and `r₂` on `[0, tStar]`, then `r₁ s ≤ r₂ s` for all `s ∈ [0, tStar]`. -/
theorem char1_le_char1_of_le_at_end {h u : ℝ → ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ} {tStar : ℝ}
    (hγ₁ : IsCharCurve1On h u γ₁ (Set.Icc 0 tStar))
    (hγ₂ : IsCharCurve1On h u γ₂ (Set.Icc 0 tStar))
    (hend : γ₁ tStar ≤ γ₂ tStar)
    (hlip : ∃ L ≥ 0, ∀ t ∈ Set.Icc 0 tStar,
      |(u (γ₁ t) t - h (γ₁ t) t) - (u (γ₂ t) t - h (γ₂ t) t)| ≤ L * |γ₁ t - γ₂ t|) :
    ∀ s ∈ Set.Icc 0 tStar, γ₁ s ≤ γ₂ s := by
  obtain ⟨L, _, hL⟩ := hlip
  let d : ℝ → ℝ := fun τ ↦ γ₁ (tStar - τ) - γ₂ (tStar - τ)
  let d' : ℝ → ℝ := fun τ ↦
    -((u (γ₁ (tStar - τ)) (tStar - τ) - h (γ₁ (tStar - τ)) (tStar - τ)) -
      (u (γ₂ (tStar - τ)) (tStar - τ) - h (γ₂ (tStar - τ)) (tStar - τ)))
  have hd_deriv : ∀ τ ∈ Set.Icc 0 tStar, HasDerivAt d (d' τ) τ := by
    intro τ hτ
    have hmem : tStar - τ ∈ Set.Icc 0 tStar := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hsub_deriv : HasDerivAt (fun σ : ℝ ↦ tStar - σ) (-1) τ := by
      simpa only [zero_sub] using (hasDerivAt_id' τ).const_sub tStar
    have hc1 := (hγ₁ (tStar - τ) hmem).scomp τ hsub_deriv
    have hc2 := (hγ₂ (tStar - τ) hmem).scomp τ hsub_deriv
    convert hc1.sub hc2 using 1
    · rfl
    · simp only [d', smul_eq_mul]
      ring
  have hd_nonpos := nonpos_on_Icc_of_deriv_abs_le
    (fun τ hτ ↦ (hd_deriv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ hd_deriv τ (Set.Ioo_subset_Icc_self hτ))
    (by simp [d, hend])
    (fun τ hτ ↦ by
      have hmem : tStar - τ ∈ Set.Icc 0 tStar := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simpa only [d', d, abs_neg] using hL (tStar - τ) hmem)
  intro s hs
  have hmem : tStar - s ∈ Set.Icc 0 tStar := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := hd_nonpos (tStar - s) hmem
  simpa only [d, sub_sub_cancel, sub_nonpos] using h1

/-- Backward comparison of two `2`-characteristics: if `r₁ tStar ≤ r₂ tStar` and the `2`-speed is
Lipschitz between `r₁` and `r₂` on `[0, tStar]`, then `r₁ s ≤ r₂ s` for all `s ∈ [0, tStar]`. -/
theorem char2_le_char2_of_le_at_end {h u : ℝ → ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ} {tStar : ℝ}
    (hγ₁ : IsCharCurve2On h u γ₁ (Set.Icc 0 tStar))
    (hγ₂ : IsCharCurve2On h u γ₂ (Set.Icc 0 tStar))
    (hend : γ₁ tStar ≤ γ₂ tStar)
    (hlip : ∃ L ≥ 0, ∀ t ∈ Set.Icc 0 tStar,
      |(u (γ₁ t) t + h (γ₁ t) t) - (u (γ₂ t) t + h (γ₂ t) t)| ≤ L * |γ₁ t - γ₂ t|) :
    ∀ s ∈ Set.Icc 0 tStar, γ₁ s ≤ γ₂ s := by
  obtain ⟨L, _, hL⟩ := hlip
  let d : ℝ → ℝ := fun τ ↦ γ₁ (tStar - τ) - γ₂ (tStar - τ)
  let d' : ℝ → ℝ := fun τ ↦
    -((u (γ₁ (tStar - τ)) (tStar - τ) + h (γ₁ (tStar - τ)) (tStar - τ)) -
      (u (γ₂ (tStar - τ)) (tStar - τ) + h (γ₂ (tStar - τ)) (tStar - τ)))
  have hd_deriv : ∀ τ ∈ Set.Icc 0 tStar, HasDerivAt d (d' τ) τ := by
    intro τ hτ
    have hmem : tStar - τ ∈ Set.Icc 0 tStar := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hsub_deriv : HasDerivAt (fun σ : ℝ ↦ tStar - σ) (-1) τ := by
      simpa only [zero_sub] using (hasDerivAt_id' τ).const_sub tStar
    have hc1 := (hγ₁ (tStar - τ) hmem).scomp τ hsub_deriv
    have hc2 := (hγ₂ (tStar - τ) hmem).scomp τ hsub_deriv
    convert hc1.sub hc2 using 1
    · rfl
    · simp only [d', smul_eq_mul]
      ring
  have hd_nonpos := nonpos_on_Icc_of_deriv_abs_le
    (fun τ hτ ↦ (hd_deriv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ hd_deriv τ (Set.Ioo_subset_Icc_self hτ))
    (by simp [d, hend])
    (fun τ hτ ↦ by
      have hmem : tStar - τ ∈ Set.Icc 0 tStar := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simpa only [d', d, abs_neg] using hL (tStar - τ) hmem)
  intro s hs
  have hmem : tStar - s ∈ Set.Icc 0 tStar := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := hd_nonpos (tStar - s) hmem
  simpa only [d, sub_sub_cancel, sub_nonpos] using h1

/-- Backward transverse ordering between a `2`-characteristic `rBar₁` (speed `u + h`) and a
`1`-characteristic `r₁` (speed `u - h`): if `rBar₁ tStar ≤ r₁ tStar` and `0 < h (r₁ s) s` at any
meeting point `rBar₁ s = r₁ s` on `[0, tStar]`, then `rBar₁ s ≤ r₁ s` for all `s ∈ [0, tStar]`. -/
theorem char2_le_char1_of_le_at_end {h u : ℝ → ℝ → ℝ} {rBar₁ r₁ : ℝ → ℝ} {tStar : ℝ}
    (hrBar₁ : IsCharCurve2On h u rBar₁ (Set.Icc 0 tStar))
    (hr₁ : IsCharCurve1On h u r₁ (Set.Icc 0 tStar))
    (hend : rBar₁ tStar ≤ r₁ tStar)
    (hh : ∀ s ∈ Set.Icc 0 tStar, rBar₁ s = r₁ s → 0 < h (r₁ s) s) :
    ∀ s ∈ Set.Icc 0 tStar, rBar₁ s ≤ r₁ s := by
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀_mem, hs₀_gt⟩ := hnot
  let g : ℝ → ℝ := fun s ↦ rBar₁ s - r₁ s
  have hg_cont : ContinuousOn g (Set.Icc 0 tStar) := fun s hs ↦
    ((hrBar₁ s hs).sub (hr₁ s hs)).continuousAt.continuousWithinAt
  have hg_sub : ContinuousOn g (Set.Icc s₀ tStar) :=
    hg_cont.mono (Set.Icc_subset_Icc_left hs₀_mem.1)
  let B : Set ℝ := Set.Icc s₀ tStar ∩ g ⁻¹' Set.Iic 0
  have hB_closed : IsClosed B := hg_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hB_nonempty : B.Nonempty := ⟨tStar, ⟨hs₀_mem.2, le_rfl⟩, sub_nonpos.2 hend⟩
  have hB_bdd : BddBelow B := ⟨s₀, fun _ hs ↦ hs.1.1⟩
  let s₁ : ℝ := sInf B
  have hs₁_B : s₁ ∈ B := hB_closed.csInf_mem hB_nonempty hB_bdd
  have hs₀_lt_s₁ : s₀ < s₁ := by
    rcases eq_or_lt_of_le hs₁_B.1.1 with heq_s | hlt
    · have : g s₀ ≤ 0 := by
        rw [heq_s]
        exact hs₁_B.2
      dsimp [g] at this
      linarith
    · exact hlt
  have hs₁_Icc : s₁ ∈ Set.Icc 0 tStar := ⟨hs₀_mem.1.trans hs₁_B.1.1, hs₁_B.1.2⟩
  have hg_pos_Ico : ∀ s ∈ Set.Ico s₀ s₁, 0 < g s := by
    intro s hs
    by_contra hle
    have hs_B : s ∈ B := ⟨⟨hs.1, hs.2.le.trans hs₁_B.1.2⟩, not_lt.1 hle⟩
    exact not_lt_of_ge (csInf_le hB_bdd hs_B) hs.2
  have hg_s₁_ge : 0 ≤ g s₁ := by
    have hnhds_eq : 𝓝[Set.Iio s₁ ∩ Set.Ioi s₀] s₁ = 𝓝[<] s₁ := by
      rw [Set.inter_comm]
      exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hs₀_lt_s₁))
    have hsub_Icc : Set.Iio s₁ ∩ Set.Ioi s₀ ⊆ Set.Icc 0 tStar :=
      fun s hs ↦ ⟨hs₀_mem.1.trans hs.2.le, hs.1.le.trans hs₁_B.1.2⟩
    have htend : Tendsto g (𝓝[<] s₁) (𝓝 (g s₁)) :=
      hnhds_eq ▸ (hg_cont s₁ hs₁_Icc).tendsto.mono_left (nhdsWithin_mono s₁ hsub_Icc)
    exact ge_of_tendsto htend
      (Filter.eventually_of_mem (Ico_mem_nhdsLT hs₀_lt_s₁) fun s hs ↦ (hg_pos_Ico s hs).le)
  have hg_s₁_eq : g s₁ = 0 := le_antisymm hs₁_B.2 hg_s₁_ge
  have hr_eq : rBar₁ s₁ = r₁ s₁ := sub_eq_zero.1 hg_s₁_eq
  have hd : HasDerivAt g (2 * h (r₁ s₁) s₁) s₁ := by
    have hsub := (hrBar₁ s₁ hs₁_Icc).sub (hr₁ s₁ hs₁_Icc)
    rw [hr_eq] at hsub
    convert hsub using 1
    ring
  have hd_pos : 0 < 2 * h (r₁ s₁) s₁ := mul_pos two_pos (hh s₁ hs₁_Icc hr_eq)
  have hslope_tendsto : Tendsto (slope g s₁) (𝓝[<] s₁) (𝓝 (2 * h (r₁ s₁) s₁)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsLT_le_nhdsNE s₁)
  have hev_slope : ∀ᶠ s in 𝓝[<] s₁, 0 < slope g s₁ s :=
    hslope_tendsto.eventually (Ioi_mem_nhds hd_pos)
  obtain ⟨s, hs_Ico, hs_slope⟩ :=
    ((Filter.eventually_of_mem (Ico_mem_nhdsLT hs₀_lt_s₁) fun _ hx ↦ hx).and hev_slope).exists
  have hs_sub_neg : s - s₁ < 0 := sub_neg.2 hs_Ico.2
  have hs_div_pos : 0 < g s / (s - s₁) := by
    simpa only [slope, vsub_eq_sub, hg_s₁_eq, sub_zero, smul_eq_mul, inv_mul_eq_div] using hs_slope
  have hs_neg : g s < 0 := by
    have hmul : (g s / (s - s₁)) * (s - s₁) < 0 := mul_neg_of_pos_of_neg hs_div_pos hs_sub_neg
    rwa [div_mul_cancel₀ _ hs_sub_neg.ne] at hmul
  linarith [hg_pos_Ico s hs_Ico]

/-- Confinement of a `1`-characteristic inside `charLensOmega`: any `1`-characteristic `r₁`
passing through `(rStar, tStar) ∈ charLensOmega rBar₁ rBar₂ T` remains inside
`charLensOmega rBar₁ rBar₂ T` for all `s ∈ [0, tStar]` and starts at
`r₁ 0 ∈ Set.Icc (rBar₁ 0) (rBar₂ 0)`. -/
theorem char1_mem_charLensOmega {h u : ℝ → ℝ → ℝ} {rBar₁ rBar₂ r₁ : ℝ → ℝ} {T rStar tStar : ℝ}
    (hp : (rStar, tStar) ∈ charLensOmega rBar₁ rBar₂ T)
    (hrBar₁ : IsCharCurve2On h u rBar₁ (Set.Icc 0 tStar))
    (hrBar₂ : IsCharCurve1On h u rBar₂ (Set.Icc 0 tStar))
    (hr₁ : IsCharCurve1On h u r₁ (Set.Icc 0 tStar))
    (hend : r₁ tStar = rStar)
    (hh : ∀ s ∈ Set.Icc 0 tStar, rBar₁ s = r₁ s → 0 < h (r₁ s) s)
    (hlip : ∃ L ≥ 0, ∀ t ∈ Set.Icc 0 tStar,
      |(u (r₁ t) t - h (r₁ t) t) - (u (rBar₂ t) t - h (rBar₂ t) t)| ≤ L * |r₁ t - rBar₂ t|) :
    (∀ s ∈ Set.Icc 0 tStar, (r₁ s, s) ∈ charLensOmega rBar₁ rBar₂ T) ∧
      r₁ 0 ∈ Set.Icc (rBar₁ 0) (rBar₂ 0) := by
  obtain ⟨ht0, htT, hlow, hhigh⟩ := hp
  have hleft := char2_le_char1_of_le_at_end hrBar₁ hr₁ (hend ▸ hlow) hh
  have hright := char1_le_char1_of_le_at_end hr₁ hrBar₂ (hend ▸ hhigh) hlip
  refine ⟨fun s hs ↦ ⟨hs.1, hs.2.trans htT, hleft s hs, hright s hs⟩, ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 tStar := ⟨le_rfl, ht0⟩
  exact ⟨hleft 0 h0, hright 0 h0⟩

/-- Confinement of a `2`-characteristic inside `charLensOmega`: any `2`-characteristic `r₂`
passing through `(rStar, tStar) ∈ charLensOmega rBar₁ rBar₂ T` remains inside
`charLensOmega rBar₁ rBar₂ T` for all `s ∈ [0, tStar]` and starts at
`r₂ 0 ∈ Set.Icc (rBar₁ 0) (rBar₂ 0)`. -/
theorem char2_mem_charLensOmega {h u : ℝ → ℝ → ℝ} {rBar₁ rBar₂ r₂ : ℝ → ℝ} {T rStar tStar : ℝ}
    (hp : (rStar, tStar) ∈ charLensOmega rBar₁ rBar₂ T)
    (hrBar₁ : IsCharCurve2On h u rBar₁ (Set.Icc 0 tStar))
    (hrBar₂ : IsCharCurve1On h u rBar₂ (Set.Icc 0 tStar))
    (hr₂ : IsCharCurve2On h u r₂ (Set.Icc 0 tStar))
    (hend : r₂ tStar = rStar)
    (hlip : ∃ L ≥ 0, ∀ t ∈ Set.Icc 0 tStar,
      |(u (rBar₁ t) t + h (rBar₁ t) t) - (u (r₂ t) t + h (r₂ t) t)| ≤ L * |rBar₁ t - r₂ t|)
    (hh : ∀ s ∈ Set.Icc 0 tStar, r₂ s = rBar₂ s → 0 < h (rBar₂ s) s) :
    (∀ s ∈ Set.Icc 0 tStar, (r₂ s, s) ∈ charLensOmega rBar₁ rBar₂ T) ∧
      r₂ 0 ∈ Set.Icc (rBar₁ 0) (rBar₂ 0) := by
  obtain ⟨ht0, htT, hlow, hhigh⟩ := hp
  have hleft := char2_le_char2_of_le_at_end hrBar₁ hr₂ (hend ▸ hlow) hlip
  have hright := char2_le_char1_of_le_at_end hr₂ hrBar₂ (hend ▸ hhigh) hh
  refine ⟨fun s hs ↦ ⟨hs.1, hs.2.trans htT, hleft s hs, hright s hs⟩, ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 tStar := ⟨le_rfl, ht0⟩
  exact ⟨hleft 0 h0, hright 0 h0⟩

/-! ### 4. Characteristic Existence via Global Bounded Locally Lipschitz Flows -/

/-- A `C¹` function on an open set `U ⊆ ℝ × ℝ` is Lipschitz on any compact subset `K ⊆ U`. -/
private lemma exists_lipschitzOn_of_contDiffOn {c : ℝ → ℝ → ℝ} {K U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hc : ContDiffOn ℝ 1 (Function.uncurry c) U) :
    ∃ L : ℝ≥0, LipschitzOnWith L (Function.uncurry c) K := by
  have hloc : LocallyLipschitzOn K (Function.uncurry c) := by
    intro p hp
    obtain ⟨L, t, ht, hL⟩ :=
      ((hc p (hKU hp)).contDiffAt (hU.mem_nhds (hKU hp))).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, hL⟩
  exact hloc.exists_lipschitzOnWith_of_compact hK

/-- Global Lipschitz bound for the `1`-characteristic speed `u - h` on a compact subset `K` of an
open `C¹` domain `U`. -/
theorem exists_lipschitzOn_char1_of_contDiffOn {h u : ℝ → ℝ → ℝ} {K U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) U) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun p : ℝ × ℝ ↦ u p.1 p.2 - h p.1 p.2) K :=
  exists_lipschitzOn_of_contDiffOn (c := fun r t ↦ u r t - h r t) hU hK hKU
    (show ContDiffOn ℝ 1 (Function.uncurry (fun r t ↦ u r t - h r t)) U from hu.sub hh)

/-- Global Lipschitz bound for the `2`-characteristic speed `u + h` on a compact subset `K` of an
open `C¹` domain `U`. -/
theorem exists_lipschitzOn_char2_of_contDiffOn {h u : ℝ → ℝ → ℝ} {K U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) U) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun p : ℝ × ℝ ↦ u p.1 p.2 + h p.1 p.2) K :=
  exists_lipschitzOn_of_contDiffOn (c := fun r t ↦ u r t + h r t) hU hK hKU
    (show ContDiffOn ℝ 1 (Function.uncurry (fun r t ↦ u r t + h r t)) U from hu.add hh)

/-- Existence of a global curve `γ_r : ℝ → ℝ` passing through `(rStar, tStar) ∈ K` and solving
`dr/dt = c(r(t), t)` whenever `(γ_r(t), t) ∈ K`, constructed by cutting off `c` smoothly inside
an open `C¹` neighborhood `U ⊇ K` and invoking `ODE.boundedLipschitzFlow`. -/
private lemma exists_ode_curve_through {c : ℝ → ℝ → ℝ} {K U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hc : ContDiffOn ℝ 1 (Function.uncurry c) U)
    {rStar tStar : ℝ} (_hp : (rStar, tStar) ∈ K) :
    ∃ γ_r : ℝ → ℝ, Continuous γ_r ∧ γ_r tStar = rStar ∧
      ∀ t, (γ_r t, t) ∈ K → HasDerivAt γ_r (c (γ_r t) t) t := by
  classical
  obtain ⟨K₁, hK₁_comp, hK_int, hK₁_sub⟩ := exists_compact_between hK hU hKU
  let W : Bool → Set (ℝ × ℝ) := fun b ↦ Bool.rec Kᶜ (interior K₁) b
  have hW_open : ∀ b, IsOpen (W b) := by
    intro b
    cases b <;> simp [W, hK.isClosed.isOpen_compl, isOpen_interior]
  have hW_cover : ⋃ b, W b = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hpK : p ∈ K
    · exact ⟨true, hK_int hpK⟩
    · exact ⟨false, hpK⟩
  obtain ⟨χ, hχ_nonneg, _, hχ_sub, hχ_sum, hχ_lip⟩ :=
    Metric.exists_locallyLipschitz_partitionOfUnity hW_open hW_cover
  let φ : (ℝ × ℝ) → ℝ := χ true
  have hφ_nonneg : ∀ p, 0 ≤ φ p := hχ_nonneg true
  have hφ_le_one : ∀ p, φ p ≤ 1 := by
    intro p
    have hsum1 : χ false p + χ true p = 1 := by
      have h1 := hχ_sum p
      rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h1
      linarith
    linarith [hχ_nonneg false p]
  have hφ_one : ∀ p ∈ K, φ p = 1 := by
    intro p hpK
    have hfalse0 : χ false p = 0 := by
      by_contra hne
      have hmem : p ∈ Kᶜ := hχ_sub false hne
      exact hmem hpK
    have hsum1 : χ false p + χ true p = 1 := by
      have h1 := hχ_sum p
      rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h1
      linarith
    dsimp [φ]
    linarith
  have hφ_zero_notMem : ∀ p, p ∉ K₁ → φ p = 0 := by
    intro p hpK₁
    by_contra hne
    have hmem : p ∈ interior K₁ := hχ_sub true hne
    exact hpK₁ (interior_subset hmem)
  have hc_cont : ContinuousOn (Function.uncurry c) U := hc.continuousOn
  obtain ⟨M₀, hM₀⟩ := hK₁_comp.exists_bound_of_continuousOn (hc_cont.mono hK₁_sub)
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ p ∈ K₁, |c p.1 p.2| ≤ M := fun p hpK₁ ↦ by
    have h1 : |Function.uncurry c p| ≤ M₀ := by
      simpa only [Real.norm_eq_abs] using hM₀ p hpK₁
    exact h1.trans (le_max_left _ _)
  let v₁ : (ℝ × ℝ) → ℝ := fun p ↦ if p ∈ U then φ p * c p.1 p.2 else 0
  let v : (ℝ × ℝ) → (ℝ × ℝ) := fun p ↦ (v₁ p, 1)
  have hv₁_eq_K : ∀ p ∈ K, v₁ p = c p.1 p.2 := fun p hpK ↦ by
    simp [v₁, hKU hpK, hφ_one p hpK]
  have hv_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖v p‖ ≤ B := by
    refine ⟨M + 1, by linarith, fun p ↦ ?_⟩
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs]
      dsimp only [v, v₁]
      by_cases hpU : p ∈ U
      · split_ifs
        by_cases hpK₁ : p ∈ K₁
        · rw [abs_mul, abs_of_nonneg (hφ_nonneg p)]
          calc
            φ p * |c p.1 p.2| ≤ 1 * M := mul_le_mul (hφ_le_one p) (hM_bound p hpK₁)
              (abs_nonneg _) zero_le_one
            _ ≤ M + 1 := by linarith
        · rw [hφ_zero_notMem p hpK₁, zero_mul, abs_zero]
          linarith
      · split_ifs
        rw [abs_zero]
        linarith
    · rw [Real.norm_eq_abs, abs_one]
      linarith
  have hv_lip : ∀ p, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball p r) := by
    intro p₀
    by_cases hp₀ : p₀ ∈ U
    · obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
      obtain ⟨Lc, t, ht, hLc_t⟩ :=
        ((hc p₀ hp₀).contDiffAt (hU.mem_nhds hp₀)).exists_lipschitzOnWith
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 ht
      have hLc : LipschitzOnWith Lc (Function.uncurry c) (Metric.ball p₀ r₂) :=
        hLc_t.mono hball₂
      obtain ⟨r₃, hr₃, Lφ, hLφ⟩ := hχ_lip true p₀
      let r : ℝ := min r₁ (min r₂ r₃)
      have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
      let Mc : ℝ := |c p₀.1 p₀.2| + (Lc : ℝ) * r
      have hMc_nonneg : 0 ≤ Mc := by positivity
      let L : ℝ≥0 := ⟨(Lc : ℝ) + (Lφ : ℝ) * Mc, by positivity⟩
      refine ⟨r, hr, L, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
      have ha₁ : a ∈ Metric.ball p₀ r₁ := Metric.ball_subset_ball (min_le_left _ _) ha
      have hb₁ : b ∈ Metric.ball p₀ r₁ := Metric.ball_subset_ball (min_le_left _ _) hb
      have ha₂ : a ∈ Metric.ball p₀ r₂ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ha
      have hb₂ : b ∈ Metric.ball p₀ r₂ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hb
      have ha₃ : a ∈ Metric.ball p₀ r₃ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ha
      have hb₃ : b ∈ Metric.ball p₀ r₃ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hb
      have hcb_le : |c b.1 b.2| ≤ Mc := by
        have hstep : |Function.uncurry c b - Function.uncurry c p₀| ≤ (Lc : ℝ) * dist b p₀ := by
          simpa only [Real.dist_eq] using hLc.dist_le_mul b hb₂ p₀ (Metric.mem_ball_self hr₂)
        have hdist_r : dist b p₀ ≤ r := (Metric.mem_ball.1 hb).le
        calc
          |c b.1 b.2| = |(Function.uncurry c b - Function.uncurry c p₀) + c p₀.1 p₀.2| := by
            dsimp only [Function.uncurry]
            ring_nf
          _ ≤ |Function.uncurry c b - Function.uncurry c p₀| + |c p₀.1 p₀.2| := abs_add_le _ _
          _ ≤ (Lc : ℝ) * dist b p₀ + |c p₀.1 p₀.2| := by gcongr
          _ ≤ (Lc : ℝ) * r + |c p₀.1 p₀.2| := by gcongr
          _ = Mc := by dsimp [Mc]; ring
      have hv₁_a : v₁ a = φ a * c a.1 a.2 := by
        dsimp only [v₁]
        split_ifs with h_mem
        · rfl
        · exact absurd (hball₁ ha₁) h_mem
      have hv₁_b : v₁ b = φ b * c b.1 b.2 := by
        dsimp only [v₁]
        split_ifs with h_mem
        · rfl
        · exact absurd (hball₁ hb₁) h_mem
      have hsplit : v₁ a - v₁ b = φ a * (c a.1 a.2 - c b.1 b.2) + (φ a - φ b) * c b.1 b.2 := by
        rw [hv₁_a, hv₁_b]
        ring
      have hφ_step : |φ a - φ b| ≤ (Lφ : ℝ) * dist a b := by
        simpa only [Real.dist_eq] using hLφ.dist_le_mul a ha₃ b hb₃
      have hc_step : |c a.1 a.2 - c b.1 b.2| ≤ (Lc : ℝ) * dist a b := by
        have h1 := hLc.dist_le_mul a ha₂ b hb₂
        dsimp only [Function.uncurry] at h1
        simpa only [Real.dist_eq] using h1
      rw [Prod.dist_eq, max_le_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, hsplit]
        calc
          |φ a * (c a.1 a.2 - c b.1 b.2) + (φ a - φ b) * c b.1 b.2|
              ≤ |φ a * (c a.1 a.2 - c b.1 b.2)| + |(φ a - φ b) * c b.1 b.2| := abs_add_le _ _
          _ = φ a * |c a.1 a.2 - c b.1 b.2| + |φ a - φ b| * |c b.1 b.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hφ_nonneg a)]
          _ ≤ 1 * ((Lc : ℝ) * dist a b) + ((Lφ : ℝ) * dist a b) * Mc := by gcongr; exact hφ_le_one a
          _ = (L : ℝ) * dist a b := by
              change 1 * ((Lc : ℝ) * dist a b) + ((Lφ : ℝ) * dist a b) * Mc =
                ((Lc : ℝ) + (Lφ : ℝ) * Mc) * dist a b
              ring
      · simp only [v, dist_self]
        positivity
    · have hp₀_notK₁ : p₀ ∉ K₁ := fun hmem ↦ hp₀ (hK₁_sub hmem)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hK₁_comp.isClosed.isOpen_compl p₀ hp₀_notK₁
      refine ⟨r, hr, 0, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
      have ha_eq : v a = (0, 1) := by
        simp [v, v₁, hφ_zero_notMem a (hball ha)]
      have hb_eq : v b = (0, 1) := by
        simp [v, v₁, hφ_zero_notMem b (hball hb)]
      simp [ha_eq, hb_eq]
  let γ : ℝ → ℝ × ℝ := ODE.boundedLipschitzFlow v hv_lip hv_bdd (rStar, tStar)
  have hγ0 : γ 0 = (rStar, tStar) := ODE.boundedLipschitzFlow_zero v hv_lip hv_bdd (rStar, tStar)
  have hγd : ∀ s, HasDerivAt γ (v (γ s)) s :=
    ODE.hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd (rStar, tStar)
  have hγ_snd : ∀ s, (γ s).2 = tStar + s := by
    let g₂ : ℝ → ℝ := fun s ↦ (γ s).2 - (tStar + s)
    have hg₂_deriv : ∀ s, HasDerivAt g₂ 0 s := fun s ↦ by
      have hsnd := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt s (hγd s)
      have hlin : HasDerivAt (fun u : ℝ ↦ tStar + u) 1 s := by
        simpa only [zero_add] using (hasDerivAt_id' s).const_add tStar
      convert hsnd.sub hlin using 1
      · rfl
      · simp [v]
    intro s
    have hconst := is_const_of_deriv_eq_zero
      (fun u ↦ (hg₂_deriv u).differentiableAt) (fun u ↦ (hg₂_deriv u).deriv) s 0
    have h0 : g₂ 0 = 0 := by simp [g₂, hγ0]
    dsimp [g₂] at hconst
    linarith
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun s ↦ (hγd s).continuousAt
  let γ_r : ℝ → ℝ := fun t ↦ (γ (t - tStar)).1
  refine ⟨γ_r, continuous_fst.comp (hγ_cont.comp (continuous_id.sub continuous_const)),
    by simp [γ_r, hγ0], fun t htK ↦ ?_⟩
  have hγ_pt : γ (t - tStar) = (γ_r t, t) := by
    ext
    · rfl
    · simp [hγ_snd (t - tStar)]
  have hfst := (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt (t - tStar) (hγd (t - tStar))
  have hshift : HasDerivAt (fun s : ℝ ↦ s - tStar) 1 t := by
    simpa only [sub_zero] using (hasDerivAt_id' t).sub_const tStar
  have hcomp := hfst.scomp t hshift
  rw [hγ_pt] at hcomp
  simpa only [γ_r, Function.comp_def, ContinuousLinearMap.coe_fst', v, hv₁_eq_K (γ_r t, t) htK,
    smul_eq_mul, one_mul] using hcomp

/-- Existence of a `1`-characteristic `r₁` passing through any point `(rStar, tStar) ∈ K`, where `K`
is a compact subset of an open set `U` on which `h` and `u` are `C¹`. -/
theorem exists_char1_through {h u : ℝ → ℝ → ℝ} {K U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) U)
    {rStar tStar : ℝ} (hp : (rStar, tStar) ∈ K) :
    ∃ r₁ : ℝ → ℝ, Continuous r₁ ∧ r₁ tStar = rStar ∧
      ∀ t, (r₁ t, t) ∈ K → HasDerivAt r₁ (u (r₁ t) t - h (r₁ t) t) t := by
  obtain ⟨r₁, hcont, h0, hode⟩ := exists_ode_curve_through (c := fun r t ↦ u r t - h r t) hU hK hKU
    (show ContDiffOn ℝ 1 (Function.uncurry (fun r t ↦ u r t - h r t)) U from hu.sub hh) hp
  exact ⟨r₁, hcont, h0, hode⟩

/-- Existence of a `2`-characteristic `r₂` passing through any point `(rStar, tStar) ∈ K`, where `K`
is a compact subset of an open set `U` on which `h` and `u` are `C¹`. -/
theorem exists_char2_through {h u : ℝ → ℝ → ℝ} {K U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) U)
    {rStar tStar : ℝ} (hp : (rStar, tStar) ∈ K) :
    ∃ r₂ : ℝ → ℝ, r₂ tStar = rStar ∧
      ∀ t, (r₂ t, t) ∈ K → HasDerivAt r₂ (u (r₂ t) t + h (r₂ t) t) t := by
  obtain ⟨r₂, _, h0, hode⟩ := exists_ode_curve_through (c := fun r t ↦ u r t + h r t) hU hK hKU
    (show ContDiffOn ℝ 1 (Function.uncurry (fun r t ↦ u r t + h r t)) U from hu.add hh) hp
  exact ⟨r₂, h0, hode⟩

private lemma exists_char_in_charLensOmega_aux {c : ℝ → ℝ → ℝ} {rBar₁ rBar₂ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {T rStar tStar : ℝ}
    (hU : IsOpen U) (hOmegaU : charLensOmega rBar₁ rBar₂ T ⊆ U)
    (hc : ContDiffOn ℝ 1 (Function.uncurry c) U)
    (hOmega_comp : IsCompact (charLensOmega rBar₁ rBar₂ T))
    (hpStar : (rStar, tStar) ∈ charLensOmega rBar₁ rBar₂ T)
    (hstep : ∀ {K₁ : Set (ℝ × ℝ)} {γ_r : ℝ → ℝ} {a : ℝ},
      IsCompact K₁ →
      charLensOmega rBar₁ rBar₂ T ⊆ interior K₁ →
      K₁ ⊆ U →
      0 ≤ a → a < tStar →
      γ_r tStar = rStar →
      (∀ τ ∈ Set.Icc a tStar, (γ_r τ, τ) ∈ K₁) →
      (∀ τ ∈ Set.Icc a tStar, HasDerivAt γ_r (c (γ_r τ) τ) τ) →
      ∀ τ ∈ Set.Icc a tStar, (γ_r τ, τ) ∈ charLensOmega rBar₁ rBar₂ T) :
    ∃ γ_r : ℝ → ℝ, γ_r tStar = rStar ∧
      (∀ s ∈ Set.Icc 0 tStar, HasDerivAt γ_r (c (γ_r s) s) s) ∧
      (∀ s ∈ Set.Icc 0 tStar, (γ_r s, s) ∈ charLensOmega rBar₁ rBar₂ T) ∧
      γ_r 0 ∈ Set.Icc (rBar₁ 0) (rBar₂ 0) := by
  obtain ⟨K₁, hK₁_comp, hK_int, hK₁_sub⟩ := exists_compact_between hOmega_comp hU hOmegaU
  obtain ⟨γ_r, hγ_cont, hγ_end, hγ_ode⟩ :=
    exists_ode_curve_through hU hK₁_comp hK₁_sub hc (interior_subset (hK_int hpStar))
  let S : Set ℝ := {s ∈ Set.Icc 0 tStar |
    ∀ τ ∈ Set.Icc s tStar, (γ_r τ, τ) ∈ charLensOmega rBar₁ rBar₂ T}
  have htStar_S : tStar ∈ S := ⟨⟨hpStar.1, le_rfl⟩, fun τ hτ ↦ by
    have heq : τ = tStar := le_antisymm hτ.2 hτ.1
    subst heq
    rwa [hγ_end]⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let s₀ : ℝ := sInf S
  have hs₀_ge : 0 ≤ s₀ := le_csInf ⟨tStar, htStar_S⟩ fun _ hs ↦ hs.1.1
  have hs₀_le : s₀ ≤ tStar := csInf_le hS_bdd htStar_S
  have hIoo_mem : ∀ τ ∈ Set.Ioo s₀ tStar, (γ_r τ, τ) ∈ charLensOmega rBar₁ rBar₂ T := by
    intro τ hτ
    obtain ⟨s, hs, hs_lt⟩ := (csInf_lt_iff hS_bdd ⟨tStar, htStar_S⟩).1 hτ.1
    exact hs.2 τ ⟨hs_lt.le, hτ.2.le⟩
  have hIcc_mem : ∀ τ ∈ Set.Icc s₀ tStar, (γ_r τ, τ) ∈ charLensOmega rBar₁ rBar₂ T := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hgt
    · rcases eq_or_lt_of_le hs₀_le with heq | hlt_s₀
      · rw [heq, hγ_end]
        exact hpStar
      · have hlim : Tendsto (fun t ↦ (γ_r t, t)) (𝓝[>] s₀) (𝓝 (γ_r s₀, s₀)) :=
          ((hγ_cont.prodMk continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        exact hOmega_comp.isClosed.mem_of_tendsto hlim
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt_s₀) fun t ht ↦ hIoo_mem t ht)
    · rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · rw [hγ_end]
        exact hpStar
      · exact hIoo_mem τ ⟨hgt, hlt⟩
  have hs₀_zero : s₀ = 0 := by
    by_contra hne
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_ge (Ne.symm hne)
    have hcurve_cont : Continuous (fun t : ℝ ↦ (γ_r t, t)) := hγ_cont.prodMk continuous_id
    have hnhds : ∀ᶠ t in 𝓝 s₀, (γ_r t, t) ∈ interior K₁ :=
      hcurve_cont.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (hK_int (hIcc_mem s₀ ⟨le_rfl, hs₀_le⟩)))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    let δ' : ℝ := min (δ / 2) (s₀ / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hs₀_pos)
    have hs₁_ge : 0 ≤ s₀ - δ' := by
      have : δ' ≤ s₀ / 2 := min_le_right _ _
      linarith
    have hK₁_sub_int : ∀ τ ∈ Set.Icc (s₀ - δ') tStar, (γ_r τ, τ) ∈ K₁ := by
      intro τ hτ
      rcases lt_or_ge τ s₀ with hlt | hge
      · apply interior_subset
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hlt)]
        have : δ' ≤ δ / 2 := min_le_left _ _
        linarith [hτ.1]
      · exact interior_subset (hK_int (hIcc_mem τ ⟨hge, hτ.2⟩))
    let a : ℝ := s₀ - δ'
    have ha_lt : a < tStar := by linarith
    have ha_in_S : a ∈ S := ⟨⟨hs₁_ge, ha_lt.le⟩,
      hstep hK₁_comp hK_int hK₁_sub hs₁_ge ha_lt hγ_end hK₁_sub_int
        (fun τ hτ ↦ hγ_ode τ (hK₁_sub_int τ hτ))⟩
    have hs₀_le_a : s₀ ≤ a := csInf_le hS_bdd ha_in_S
    dsimp only [a] at hs₀_le_a
    linarith
  have hmem_all : ∀ s ∈ Set.Icc 0 tStar, (γ_r s, s) ∈ charLensOmega rBar₁ rBar₂ T := by
    rw [hs₀_zero] at hIcc_mem
    exact hIcc_mem
  refine ⟨γ_r, hγ_end, fun s hs ↦ hγ_ode s (interior_subset (hK_int (hmem_all s hs))),
    hmem_all, ?_⟩
  have h0 := hmem_all 0 ⟨le_rfl, hpStar.1⟩
  exact ⟨h0.2.2.1, h0.2.2.2⟩

/-- Existence of a backward `1`-characteristic `r₁` through `(rStar, tStar) ∈ charLensOmega`
remaining inside `charLensOmega` and solving the `1`-characteristic ODE on all of `[0, tStar]`. -/
theorem exists_char1_in_charLensOmega {h u : ℝ → ℝ → ℝ} {rBar₁ rBar₂ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {T rStar tStar : ℝ}
    (hU : IsOpen U) (hOmegaU : charLensOmega rBar₁ rBar₂ T ⊆ U)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) U)
    (hrBar₁ : IsCharCurve2On h u rBar₁ (Set.Icc 0 T))
    (hrBar₂ : IsCharCurve1On h u rBar₂ (Set.Icc 0 T))
    (hord : ∀ t ∈ Set.Icc 0 T, rBar₁ t ≤ rBar₂ t)
    (hh_pos : ∀ p ∈ charLensOmega rBar₁ rBar₂ T, 0 < h p.1 p.2)
    (hpStar : (rStar, tStar) ∈ charLensOmega rBar₁ rBar₂ T) :
    ∃ r₁ : ℝ → ℝ, r₁ tStar = rStar ∧
      IsCharCurve1On h u r₁ (Set.Icc 0 tStar) ∧
      (∀ s ∈ Set.Icc 0 tStar, (r₁ s, s) ∈ charLensOmega rBar₁ rBar₂ T) ∧
      r₁ 0 ∈ Set.Icc (rBar₁ 0) (rBar₂ 0) := by
  have hOmega_comp : IsCompact (charLensOmega rBar₁ rBar₂ T) :=
    isCompact_charLensOmega (fun t ht ↦ (hrBar₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hrBar₂ t ht).continuousAt.continuousWithinAt)
  refine exists_char_in_charLensOmega_aux (c := fun r t ↦ u r t - h r t) hU hOmegaU
    (show ContDiffOn ℝ 1 (Function.uncurry (fun r t ↦ u r t - h r t)) U from hu.sub hh)
    hOmega_comp hpStar ?_
  intro K₁ r₁ a hK₁_comp hK_int hK₁_sub ha0 ha_lt hr₁_end hr₁_memK₁ hr₁_ode
  obtain ⟨L, hL⟩ := exists_lipschitzOn_char1_of_contDiffOn hU hK₁_comp hK₁_sub hh hu
  let rBar₁' : ℝ → ℝ := fun s ↦ rBar₁ (s + a)
  let rBar₂' : ℝ → ℝ := fun s ↦ rBar₂ (s + a)
  let r₁' : ℝ → ℝ := fun s ↦ r₁ (s + a)
  let h' : ℝ → ℝ → ℝ := fun r s ↦ h r (s + a)
  let u' : ℝ → ℝ → ℝ := fun r s ↦ u r (s + a)
  have hshift_deriv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ τ + a) 1 s := fun s ↦ by
    simpa only [add_zero] using (hasDerivAt_id' s).add_const a
  have hconf := char1_mem_charLensOmega (h := h') (u := u')
    (rBar₁ := rBar₁') (rBar₂ := rBar₂') (r₁ := r₁') (T := T - a)
    (rStar := rStar) (tStar := tStar - a)
    ⟨by linarith, by linarith [hpStar.2.1],
      by simpa [rBar₁', sub_add_cancel] using hpStar.2.2.1,
      by simpa [rBar₂', sub_add_cancel] using hpStar.2.2.2⟩
    (fun s hs ↦ by
      have hs' : s + a ∈ Set.Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, hpStar.2.1]⟩
      simpa only [rBar₁', h', u', Function.comp_def, mul_one] using
        (hrBar₁ (s + a) hs').comp s (hshift_deriv s))
    (fun s hs ↦ by
      have hs' : s + a ∈ Set.Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, hpStar.2.1]⟩
      simpa only [rBar₂', h', u', Function.comp_def, mul_one] using
        (hrBar₂ (s + a) hs').comp s (hshift_deriv s))
    (fun s hs ↦ by
      have hs' : s + a ∈ Set.Icc a tStar := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa only [r₁', h', u', Function.comp_def, mul_one] using
        (hr₁_ode (s + a) hs').comp s (hshift_deriv s))
    (by simp [r₁', sub_add_cancel, hr₁_end])
    (fun s hs heq ↦ by
      have hs' : s + a ∈ Set.Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, hpStar.2.1]⟩
      dsimp only [rBar₁', r₁'] at heq
      have hmem : (r₁ (s + a), s + a) ∈ charLensOmega rBar₁ rBar₂ T :=
        ⟨hs'.1, hs'.2, heq.le, by rw [← heq]; exact hord (s + a) hs'⟩
      exact hh_pos _ hmem)
    ⟨(L : ℝ), L.coe_nonneg, fun s hs ↦ by
      have hs' : s + a ∈ Set.Icc a tStar := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsT : s + a ∈ Set.Icc 0 T := ⟨by linarith [hs'.1], hs'.2.trans hpStar.2.1⟩
      have hp1 : (r₁ (s + a), s + a) ∈ K₁ := hr₁_memK₁ (s + a) hs'
      have hp2 : (rBar₂ (s + a), s + a) ∈ K₁ :=
        interior_subset (hK_int ⟨hsT.1, hsT.2, hord (s + a) hsT, le_rfl⟩)
      have hdist := hL.dist_le_mul (r₁ (s + a), s + a) hp1 (rBar₂ (s + a), s + a) hp2
      rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_left (abs_nonneg _)] at hdist
      exact hdist⟩
  intro τ hτ
  have hs_mem : τ - a ∈ Set.Icc 0 (tStar - a) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hmem' := hconf.1 (τ - a) hs_mem
  refine ⟨ha0.trans hτ.1, hτ.2.trans hpStar.2.1, ?_, ?_⟩
  · simpa [rBar₁', r₁', sub_add_cancel] using hmem'.2.2.1
  · simpa [rBar₂', r₁', sub_add_cancel] using hmem'.2.2.2

/-- Existence of a backward `2`-characteristic `r₂` through `(rStar, tStar) ∈ charLensOmega`
remaining inside `charLensOmega` and solving the `2`-characteristic ODE on all of `[0, tStar]`. -/
theorem exists_char2_in_charLensOmega {h u : ℝ → ℝ → ℝ} {rBar₁ rBar₂ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {T rStar tStar : ℝ}
    (hU : IsOpen U) (hOmegaU : charLensOmega rBar₁ rBar₂ T ⊆ U)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) U)
    (hrBar₁ : IsCharCurve2On h u rBar₁ (Set.Icc 0 T))
    (hrBar₂ : IsCharCurve1On h u rBar₂ (Set.Icc 0 T))
    (hord : ∀ t ∈ Set.Icc 0 T, rBar₁ t ≤ rBar₂ t)
    (hh_pos : ∀ p ∈ charLensOmega rBar₁ rBar₂ T, 0 < h p.1 p.2)
    (hpStar : (rStar, tStar) ∈ charLensOmega rBar₁ rBar₂ T) :
    ∃ r₂ : ℝ → ℝ, r₂ tStar = rStar ∧
      IsCharCurve2On h u r₂ (Set.Icc 0 tStar) ∧
      (∀ s ∈ Set.Icc 0 tStar, (r₂ s, s) ∈ charLensOmega rBar₁ rBar₂ T) ∧
      r₂ 0 ∈ Set.Icc (rBar₁ 0) (rBar₂ 0) := by
  have hOmega_comp : IsCompact (charLensOmega rBar₁ rBar₂ T) :=
    isCompact_charLensOmega (fun t ht ↦ (hrBar₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hrBar₂ t ht).continuousAt.continuousWithinAt)
  refine exists_char_in_charLensOmega_aux (c := fun r t ↦ u r t + h r t) hU hOmegaU
    (show ContDiffOn ℝ 1 (Function.uncurry (fun r t ↦ u r t + h r t)) U from hu.add hh)
    hOmega_comp hpStar ?_
  intro K₁ r₂ a hK₁_comp hK_int hK₁_sub ha0 ha_lt hr₂_end hr₂_memK₁ hr₂_ode
  obtain ⟨L, hL⟩ := exists_lipschitzOn_char2_of_contDiffOn hU hK₁_comp hK₁_sub hh hu
  let rBar₁' : ℝ → ℝ := fun s ↦ rBar₁ (s + a)
  let rBar₂' : ℝ → ℝ := fun s ↦ rBar₂ (s + a)
  let r₂' : ℝ → ℝ := fun s ↦ r₂ (s + a)
  let h' : ℝ → ℝ → ℝ := fun r s ↦ h r (s + a)
  let u' : ℝ → ℝ → ℝ := fun r s ↦ u r (s + a)
  have hshift_deriv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ τ + a) 1 s := fun s ↦ by
    simpa only [add_zero] using (hasDerivAt_id' s).add_const a
  have hconf := char2_mem_charLensOmega (h := h') (u := u')
    (rBar₁ := rBar₁') (rBar₂ := rBar₂') (r₂ := r₂') (T := T - a)
    (rStar := rStar) (tStar := tStar - a)
    ⟨by linarith, by linarith [hpStar.2.1],
      by simpa [rBar₁', sub_add_cancel] using hpStar.2.2.1,
      by simpa [rBar₂', sub_add_cancel] using hpStar.2.2.2⟩
    (fun s hs ↦ by
      have hs' : s + a ∈ Set.Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, hpStar.2.1]⟩
      simpa only [rBar₁', h', u', Function.comp_def, mul_one] using
        (hrBar₁ (s + a) hs').comp s (hshift_deriv s))
    (fun s hs ↦ by
      have hs' : s + a ∈ Set.Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, hpStar.2.1]⟩
      simpa only [rBar₂', h', u', Function.comp_def, mul_one] using
        (hrBar₂ (s + a) hs').comp s (hshift_deriv s))
    (fun s hs ↦ by
      have hs' : s + a ∈ Set.Icc a tStar := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa only [r₂', h', u', Function.comp_def, mul_one] using
        (hr₂_ode (s + a) hs').comp s (hshift_deriv s))
    (by simp [r₂', sub_add_cancel, hr₂_end])
    ⟨(L : ℝ), L.coe_nonneg, fun s hs ↦ by
      have hs' : s + a ∈ Set.Icc a tStar := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsT : s + a ∈ Set.Icc 0 T := ⟨by linarith [hs'.1], hs'.2.trans hpStar.2.1⟩
      have hp1 : (rBar₁ (s + a), s + a) ∈ K₁ :=
        interior_subset (hK_int ⟨hsT.1, hsT.2, le_rfl, hord (s + a) hsT⟩)
      have hp2 : (r₂ (s + a), s + a) ∈ K₁ := hr₂_memK₁ (s + a) hs'
      have hdist := hL.dist_le_mul (rBar₁ (s + a), s + a) hp1 (r₂ (s + a), s + a) hp2
      rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_left (abs_nonneg _)] at hdist
      exact hdist⟩
    (fun s hs heq ↦ by
      have hs' : s + a ∈ Set.Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, hpStar.2.1]⟩
      have hmem : (rBar₂ (s + a), s + a) ∈ charLensOmega rBar₁ rBar₂ T :=
        ⟨hs'.1, hs'.2, hord (s + a) hs', le_rfl⟩
      exact hh_pos _ hmem)
  intro τ hτ
  have hs_mem : τ - a ∈ Set.Icc 0 (tStar - a) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hmem' := hconf.1 (τ - a) hs_mem
  refine ⟨ha0.trans hτ.1, hτ.2.trans hpStar.2.1, ?_, ?_⟩
  · simpa [rBar₁', r₂', sub_add_cancel] using hmem'.2.2.1
  · simpa [rBar₂', r₂', sub_add_cancel] using hmem'.2.2.2

/-! ### 5. First-Exit Derivative Signs and Exponential Comparison -/

/-- First-exit upper-bound derivative condition: if `f s < M` for all `s ∈ [0, tStar)` (`0 < tStar`)
and `f tStar = M`, then `0 ≤ f' tStar`. -/
theorem deriv_nonneg_at_upper_exit {f f' : ℝ → ℝ} {tStar M : ℝ}
    (htStar : 0 < tStar)
    (hf_deriv : ∀ s ∈ Set.Ioc 0 tStar, HasDerivAt f (f' s) s)
    (hlt : ∀ s ∈ Set.Ico 0 tStar, f s < M)
    (heq : f tStar = M) :
    0 ≤ f' tStar := by
  have hd : HasDerivAt f (f' tStar) tStar := hf_deriv tStar ⟨htStar, le_rfl⟩
  have hslope_tendsto : Tendsto (slope f tStar) (𝓝[<] tStar) (𝓝 (f' tStar)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsLT_le_nhdsNE tStar)
  refine ge_of_tendsto hslope_tendsto
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT htStar) fun s hs ↦ ?_)
  have hs_lt : f s < f tStar := heq ▸ hlt s ⟨hs.1.le, hs.2⟩
  have hnum_neg : f s - f tStar < 0 := sub_neg.2 hs_lt
  have hden_neg : s - tStar < 0 := sub_neg.2 hs.2
  rw [slope, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div]
  exact (div_pos_of_neg_of_neg hnum_neg hden_neg).le

/-- First-exit lower-bound derivative condition: if `M < f s` for all `s ∈ [0, tStar)` (`0 < tStar`)
and `f tStar = M`, then `f' tStar ≤ 0`. -/
theorem deriv_nonpos_at_lower_exit {f f' : ℝ → ℝ} {tStar M : ℝ}
    (htStar : 0 < tStar)
    (hf_deriv : ∀ s ∈ Set.Ioc 0 tStar, HasDerivAt f (f' s) s)
    (hgt : ∀ s ∈ Set.Ico 0 tStar, M < f s)
    (heq : f tStar = M) :
    f' tStar ≤ 0 := by
  have h := deriv_nonneg_at_upper_exit (f := fun s ↦ -f s) (f' := fun s ↦ -f' s) (M := -M)
    htStar (fun s hs ↦ (hf_deriv s hs).neg) (fun s hs ↦ neg_lt_neg (hgt s hs)) (by simp [heq])
  linarith

/-- Exponential integrating-factor lower bound: if `h : ℝ → ℝ` is continuous on `[0, tStar]`
(`0 ≤ tStar`) and satisfies `-C * h s ≤ h' s` on `(0, tStar)`, then
`h 0 * Real.exp (-C * tStar) ≤ h tStar`. -/
theorem lower_bound_of_log_deriv_ge {h h' : ℝ → ℝ} {tStar C : ℝ}
    (htStar : 0 ≤ tStar)
    (hh_cont : ContinuousOn h (Set.Icc 0 tStar))
    (hh_deriv : ∀ s ∈ Set.Ioo 0 tStar, HasDerivAt h (h' s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 tStar, -C * h s ≤ h' s) :
    h 0 * Real.exp (-C * tStar) ≤ h tStar := by
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg
    (q := fun _ ↦ C) htStar hh_cont continuousOn_const intervalIntegrable_const hh_deriv
    (fun s hs ↦ by linarith [hineq s hs])
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm tStar C,
    neg_mul] using hcmp

end

end

end Papers.arxiv_2511_15180
