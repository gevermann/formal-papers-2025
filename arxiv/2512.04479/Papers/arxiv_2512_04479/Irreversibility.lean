module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.QuasistaticDissipation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Vanishing Crack Material Velocity and Irreversibility Condition

Sections 3.2–3.4 and 4.1 of arXiv:2512.04479v2 under standard Lean axioms: sign of the
measure-density jump at right- and left-broken crack faces, vanishing material velocity $V = 0$
for end cracks and internal cracks, the irreversibility condition $\Gamma(s) \subseteq \Gamma(t)$
(`\eqref{irre}`), and the admissible variation space $\mathcal{V}_h^2$ (`\eqref{admis}`).

## Main declarations

* `Papers.arxiv_2512_04479.jumpAt_measureDensity_pos_of_right_broken`,
  `Papers.arxiv_2512_04479.jumpAt_measureDensity_neg_of_left_broken`,
  `Papers.arxiv_2512_04479.rightEndCrack_materialVelocity_eq_zero`,
  `Papers.arxiv_2512_04479.leftEndCrack_materialVelocity_eq_zero`,
  `Papers.arxiv_2512_04479.internalCrack_materialVelocity_eq_zero`.
* `Papers.arxiv_2512_04479.crackSet_eq_image_crackFaces`,
  `Papers.arxiv_2512_04479.crackSet_mono_of_zero_materialVelocity`,
  `Papers.arxiv_2512_04479.crackSet_mono_of_entropic_admissibility`,
  `Papers.arxiv_2512_04479.admissibleVariations_of_irreversible_family`.

## Source correspondence

* `1D_Dissipation.tex` (Sections 3.2–3.4, lines 510–545, and
  Section 4.1, lines 569–571):
  * Section 3.2 (End cracks, lines 510–523): `jumpAt_measureDensity_pos_of_right_broken`,
    `jumpAt_measureDensity_neg_of_left_broken`, `rightEndCrack_materialVelocity_eq_zero`,
    `leftEndCrack_materialVelocity_eq_zero`.
  * Section 3.3 (Internal cracks, lines 524–535): `internalCrack_materialVelocity_eq_zero`.
  * Section 3.4 & Section 4.1 (Irreversibility `\eqref{irre}`, lines 536–545; `\eqref{admis}`,
    lines 569–571): `crackSet_eq_image_crackFaces`, `crackSet_mono_of_zero_materialVelocity`,
    `crackSet_mono_of_entropic_admissibility`, `admissibleVariations_of_irreversible_family`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

/-! ### 1. Sections 3.2 & 3.3: Vanishing Material Velocity at End and Internal Cracks -/

section CrackVelocityZero

variable {lam : ℝ}

/-- At a right-broken nondegenerate crack face (`[y_c, y_c + α) ⊆ brokenSet`, `(y_c - α, y_c) ⊆
goodSet`), the measure-density jump is strictly positive:
`⟦measureDensity⟧(y_c) = S*_0 - C₁ > 0`. -/
theorem jumpAt_measureDensity_pos_of_right_broken {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) (hnd : HasNondegenerateCracks hlam h)
    {y_c α : ℝ} (hy_c : y_c ∈ crackFaces hlam h) (hα : 0 < α)
    (hBR : Ico y_c (y_c + α) ⊆ brokenSet hlam h) (hGL : Ioo (y_c - α) y_c ⊆ goodSet hlam h) :
    jumpAt (measureDensity W_star hlam h μ) y_c =
        invStress W_star 0 - duBoisReymondConst W_star hlam h μ ∧
      0 < jumpAt (measureDensity W_star hlam h μ) y_c := by
  obtain ⟨-, -, h3, h4⟩ :=
    tendsto_iteratedDeriv_three_and_measureDensity_of_right_broken hε hWs hlam hm hy_c hα hBR hGL
  have heq : jumpAt (measureDensity W_star hlam h μ) y_c =
      invStress W_star 0 - duBoisReymondConst W_star hlam h μ := by
    rw [jumpAt_eq_of_tendsto h3 h4, sub_zero]
  exact ⟨heq, heq ▸ sub_pos.2 (duBoisReymondConst_lt_invStress_zero hε hWs hlam hm hnd ⟨y_c, hy_c⟩)⟩

/-- At a left-broken nondegenerate crack face (`(y_c - α, y_c] ⊆ brokenSet`, `(y_c, y_c + α) ⊆
goodSet`), the measure-density jump is strictly negative:
`⟦measureDensity⟧(y_c) = -(S*_0 - C₁) < 0`. -/
theorem jumpAt_measureDensity_neg_of_left_broken {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) (hnd : HasNondegenerateCracks hlam h)
    {y_c α : ℝ} (hy_c : y_c ∈ crackFaces hlam h) (hα : 0 < α)
    (hBL : Ioc (y_c - α) y_c ⊆ brokenSet hlam h) (hGR : Ioo y_c (y_c + α) ⊆ goodSet hlam h) :
    jumpAt (measureDensity W_star hlam h μ) y_c =
        -(invStress W_star 0 - duBoisReymondConst W_star hlam h μ) ∧
      jumpAt (measureDensity W_star hlam h μ) y_c < 0 := by
  obtain ⟨-, -, h3, h4⟩ :=
    tendsto_iteratedDeriv_three_and_measureDensity_of_left_broken hε hWs hlam hm hy_c hα hBL hGR
  have heq : jumpAt (measureDensity W_star hlam h μ) y_c =
      -(invStress W_star 0 - duBoisReymondConst W_star hlam h μ) := by
    rw [jumpAt_eq_of_tendsto h3 h4, zero_sub]
  exact ⟨heq, heq ▸ neg_lt_zero.2
    (sub_pos.2 (duBoisReymondConst_lt_invStress_zero hε hWs hlam hm hnd ⟨y_c, hy_c⟩))⟩

private lemma jumpAt_measureDensity_pos_of_Icc_broken {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) (hnd : HasNondegenerateCracks hlam h)
    {y_c b α : ℝ} (hy_c : y_c ∈ crackFaces hlam h) (hlt : y_c < b) (hα : 0 < α)
    (hGL : Ioo (y_c - α) y_c ⊆ goodSet hlam h) (hBR : Icc y_c b ⊆ brokenSet hlam h) :
    0 < jumpAt (measureDensity W_star hlam h μ) y_c :=
  (jumpAt_measureDensity_pos_of_right_broken hε hWs hlam hm hnd hy_c (lt_min hα (sub_pos.2 hlt))
    (fun _ hz ↦ hBR ⟨hz.1, hz.2.le.trans (by linarith [min_le_right α (b - y_c)])⟩)
    (fun _ hz ↦ hGL ⟨lt_of_le_of_lt (by linarith [min_le_left α (b - y_c)]) hz.1, hz.2⟩)).2

private lemma jumpAt_measureDensity_neg_of_Icc_broken {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) (hnd : HasNondegenerateCracks hlam h)
    {a y_c α : ℝ} (hy_c : y_c ∈ crackFaces hlam h) (hlt : a < y_c) (hα : 0 < α)
    (hBL : Icc a y_c ⊆ brokenSet hlam h) (hGR : Ioo y_c (y_c + α) ⊆ goodSet hlam h) :
    jumpAt (measureDensity W_star hlam h μ) y_c < 0 :=
  (jumpAt_measureDensity_neg_of_left_broken hε hWs hlam hm hnd hy_c (lt_min hα (sub_pos.2 hlt))
    (fun _ hz ↦ hBL ⟨by have := min_le_right α (y_c - a); linarith [hz.1], hz.2⟩)
    (fun _ hz ↦ hGR ⟨hz.1, lt_of_lt_of_le hz.2 (by linarith [min_le_left α (y_c - a)])⟩)).2

private lemma tendsto_add_nhds_zero (t₀ : ℝ) : Tendsto (fun s ↦ t₀ + s) (𝓝 0) (𝓝 t₀) := by
  simpa using (tendsto_const_nhds.add tendsto_id : Tendsto (fun s ↦ t₀ + s) (𝓝 0) (𝓝 (t₀ + 0)))

/-- **Section 3.2 (Right-end crack, Figure `\ref{endcrack}`)**: when `[y_c(t), lam(t)]` is broken
for `t ≥ t₀` (`h(t, y_c(t)) = 1`), entropic admissibility `0 ≤ ⟦measureDensity⟧(y_c) * V` and the
admissible upper bound `h(t, y_c(t)) ≤ 1` force `materialVelocity h y_c t₀ = 0`. -/
theorem rightEndCrack_materialVelocity_eq_zero {ε lam₀ : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam₀ : 0 < lam₀) {h₀ : BarH2 lam₀} {μ₀ : Measure ℝ}
    (hm₀ : IsMeasureEquilibrium ε W_star hlam₀ h₀ μ₀) (hnd : HasNondegenerateCracks hlam₀ h₀)
    {h : ℝ → ℝ → ℝ} {y_c : ℝ → ℝ} {t₀ α : ℝ}
    (hh₀ : h t₀ = invDefVal hlam₀ h₀) (hyc₀ : y_c t₀ ∈ crackFaces hlam₀ h₀) (hα : 0 < α)
    (hGL : Ioo (y_c t₀ - α) (y_c t₀) ⊆ goodSet hlam₀ h₀)
    (hBR_end : Icc (y_c t₀) lam₀ ⊆ brokenSet hlam₀ h₀)
    (hh_c1 : ContDiffAt ℝ 1 (Function.uncurry h) (t₀, y_c t₀))
    (hyc_d : HasDerivAt y_c (deriv y_c t₀) t₀)
    (hle_one : ∀ᶠ t in 𝓝[>] t₀, h t (y_c t) ≤ 1)
    (hear : 0 ≤ jumpAt (measureDensity W_star hlam₀ h₀ μ₀) (y_c t₀) *
      materialVelocity h y_c t₀) :
    invDefVal hlam₀ h₀ (y_c t₀) = 1 ∧ materialVelocity h y_c t₀ = 0 := by
  have hyc_Ioo := crackFaces_subset_Ioo hlam₀ hnd hyc₀
  have hval_one : invDefVal hlam₀ h₀ (y_c t₀) = 1 := by
    linarith [((mem_admissibleSet_iff hlam₀ h₀).1
      ((isMeasureEquilibrium_def ε W_star hlam₀ h₀ μ₀).1 hm₀).1).2.1,
      invDefVal_eq_of_Icc_subset_brokenSet hlam₀ hyc_Ioo.2.le hBR_end]
  refine ⟨hval_one, le_antisymm ?_ (nonneg_of_mul_nonneg_right hear
    (jumpAt_measureDensity_pos_of_Icc_broken hε hWs hlam₀ hm₀ hnd hyc₀ hyc_Ioo.2 hα hGL hBR_end))⟩
  refine le_of_tendsto (hasDerivAt_crackPosition hh_c1 hyc_d).tendsto_slope_zero_right ?_
  rw [eventually_nhdsWithin_iff] at hle_one ⊢
  filter_upwards [(tendsto_add_nhds_zero t₀).eventually hle_one] with s hs hs_pos
  have hts := hs (by simp [mem_Ioi.1 hs_pos])
  rw [hh₀, hval_one, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (mem_Ioi.1 hs_pos).le) (by linarith)

/-- **Section 3.2 (Left-end crack, Figure `\ref{endcrack}`)**: when `[0, y_c(t)]` is broken for
`t ≥ t₀` (`h(t, y_c(t)) = 0`), entropic admissibility `0 ≤ ⟦measureDensity⟧(y_c) * V` and the
admissible lower bound `0 ≤ h(t, y_c(t))` force `materialVelocity h y_c t₀ = 0`. -/
theorem leftEndCrack_materialVelocity_eq_zero {ε lam₀ : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam₀ : 0 < lam₀) {h₀ : BarH2 lam₀} {μ₀ : Measure ℝ}
    (hm₀ : IsMeasureEquilibrium ε W_star hlam₀ h₀ μ₀) (hnd : HasNondegenerateCracks hlam₀ h₀)
    {h : ℝ → ℝ → ℝ} {y_c : ℝ → ℝ} {t₀ α : ℝ}
    (hh₀ : h t₀ = invDefVal hlam₀ h₀) (hyc₀ : y_c t₀ ∈ crackFaces hlam₀ h₀) (hα : 0 < α)
    (hBL_end : Icc 0 (y_c t₀) ⊆ brokenSet hlam₀ h₀)
    (hGR : Ioo (y_c t₀) (y_c t₀ + α) ⊆ goodSet hlam₀ h₀)
    (hh_c1 : ContDiffAt ℝ 1 (Function.uncurry h) (t₀, y_c t₀))
    (hyc_d : HasDerivAt y_c (deriv y_c t₀) t₀)
    (hge_zero : ∀ᶠ t in 𝓝[>] t₀, 0 ≤ h t (y_c t))
    (hear : 0 ≤ jumpAt (measureDensity W_star hlam₀ h₀ μ₀) (y_c t₀) *
      materialVelocity h y_c t₀) :
    invDefVal hlam₀ h₀ (y_c t₀) = 0 ∧ materialVelocity h y_c t₀ = 0 := by
  have hyc_Ioo := crackFaces_subset_Ioo hlam₀ hnd hyc₀
  have hval_zero : invDefVal hlam₀ h₀ (y_c t₀) = 0 := by
    linarith [((mem_admissibleSet_iff hlam₀ h₀).1
      ((isMeasureEquilibrium_def ε W_star hlam₀ h₀ μ₀).1 hm₀).1).1,
      invDefVal_eq_of_Icc_subset_brokenSet hlam₀ hyc_Ioo.1.le hBL_end]
  refine ⟨hval_zero, le_antisymm (nonpos_of_mul_nonneg_right hear
    (jumpAt_measureDensity_neg_of_Icc_broken hε hWs hlam₀ hm₀ hnd hyc₀ hyc_Ioo.1 hα
      hBL_end hGR)) ?_⟩
  refine ge_of_tendsto (hasDerivAt_crackPosition hh_c1 hyc_d).tendsto_slope_zero_right ?_
  rw [eventually_nhdsWithin_iff] at hge_zero ⊢
  filter_upwards [(tendsto_add_nhds_zero t₀).eventually hge_zero] with s hs hs_pos
  have hts := hs (by simp [mem_Ioi.1 hs_pos])
  rw [hh₀, hval_zero, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (mem_Ioi.1 hs_pos).le) hts

/-- **Section 3.3 (Internal crack, Figure `\ref{internal_crack}`)**: for an internal broken
interval `[y₁(t), y₂(t)]` (`0 < y₁(t₀) < y₂(t₀) < lam₀`) mapping to a single material crack
location `x_c(t) = h(t, y₁(t)) = h(t, y₂(t))`, entropic admissibility at both crack faces forces
`V₁(t₀) = V₂(t₀) = 0`. -/
theorem internalCrack_materialVelocity_eq_zero {ε lam₀ : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam₀ : 0 < lam₀) {h₀ : BarH2 lam₀} {μ₀ : Measure ℝ}
    (hm₀ : IsMeasureEquilibrium ε W_star hlam₀ h₀ μ₀) (hnd : HasNondegenerateCracks hlam₀ h₀)
    {h : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {t₀ α : ℝ}
    (hy₁_cf : y₁ t₀ ∈ crackFaces hlam₀ h₀) (hy₂_cf : y₂ t₀ ∈ crackFaces hlam₀ h₀)
    (hlt : y₁ t₀ < y₂ t₀) (hα : 0 < α)
    (hGL : Ioo (y₁ t₀ - α) (y₁ t₀) ⊆ goodSet hlam₀ h₀)
    (hB_mid : Icc (y₁ t₀) (y₂ t₀) ⊆ brokenSet hlam₀ h₀)
    (hGR : Ioo (y₂ t₀) (y₂ t₀ + α) ⊆ goodSet hlam₀ h₀)
    (hh_c1_1 : ContDiffAt ℝ 1 (Function.uncurry h) (t₀, y₁ t₀))
    (hh_c1_2 : ContDiffAt ℝ 1 (Function.uncurry h) (t₀, y₂ t₀))
    (hy₁_d : HasDerivAt y₁ (deriv y₁ t₀) t₀) (hy₂_d : HasDerivAt y₂ (deriv y₂ t₀) t₀)
    (hxc_eq : ∀ᶠ t in 𝓝 t₀, h t (y₁ t) = h t (y₂ t))
    (hear₁ : 0 ≤ jumpAt (measureDensity W_star hlam₀ h₀ μ₀) (y₁ t₀) * materialVelocity h y₁ t₀)
    (hear₂ : 0 ≤ jumpAt (measureDensity W_star hlam₀ h₀ μ₀) (y₂ t₀) * materialVelocity h y₂ t₀) :
    materialVelocity h y₁ t₀ = 0 ∧ materialVelocity h y₂ t₀ = 0 := by
  have hV₁_ge := nonneg_of_mul_nonneg_right hear₁
    (jumpAt_measureDensity_pos_of_Icc_broken hε hWs hlam₀ hm₀ hnd hy₁_cf hlt hα hGL hB_mid)
  have hV₂_le := nonpos_of_mul_nonneg_right hear₂
    (jumpAt_measureDensity_neg_of_Icc_broken hε hWs hlam₀ hm₀ hnd hy₂_cf hlt hα hB_mid hGR)
  have hV_eq : materialVelocity h y₁ t₀ = materialVelocity h y₂ t₀ :=
    (hasDerivAt_crackPosition hh_c1_1 hy₁_d).unique
      ((hasDerivAt_crackPosition hh_c1_2 hy₂_d).congr_of_eventuallyEq hxc_eq)
  exact ⟨le_antisymm (hV_eq ▸ hV₂_le) hV₁_ge, le_antisymm hV₂_le (hV_eq ▸ hV₁_ge)⟩

end CrackVelocityZero

/-! ### 2. Sections 3.4 & 4.1: Irreversibility (`\eqref{irre}`) & Admissible Variations -/

section IrreversibilityCondition

/-- Every connected component of `brokenSet hlam h` contains a crack face (or equals `[0, lam]`,
which is excluded for `h ∈ admissibleSet hlam`), so `crackSet hlam h = h(crackFaces hlam h)`. -/
theorem crackSet_eq_image_crackFaces {lam : ℝ} (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) :
    crackSet hlam h = invDefVal hlam h '' crackFaces hlam h := by
  rw [crackSet_def]
  refine Subset.antisymm ?_ (image_mono (crackFaces_subset_brokenSet hlam h))
  rintro x ⟨y₀, hy₀, rfl⟩
  have hy₀' := (mem_brokenSet_iff hlam h y₀).1 hy₀
  let R : Set ℝ := {b ∈ Icc y₀ lam | Icc y₀ b ⊆ brokenSet hlam h}
  have hy₀R : y₀ ∈ R := ⟨⟨le_rfl, hy₀'.1.2⟩, by simp [Icc_self, hy₀]⟩
  have hbddR : BddAbove R := ⟨lam, fun _ hb ↦ hb.1.2⟩
  let bStar := sSup R
  have hb_ge : y₀ ≤ bStar := le_csSup hbddR hy₀R
  have hb_le : bStar ≤ lam := csSup_le ⟨y₀, hy₀R⟩ fun _ hb ↦ hb.1.2
  have hIccR : Icc y₀ bStar ⊆ brokenSet hlam h := by
    rcases eq_or_lt_of_le hb_ge with heq | hlt
    · rw [← heq, Icc_self]; exact singleton_subset_iff.2 hy₀
    · rw [← closure_Ico hlt.ne]
      have hIcoR : Ico y₀ bStar ⊆ brokenSet hlam h := fun z hz ↦
        let ⟨_, hbR, hzb⟩ := (lt_csSup_iff hbddR ⟨y₀, hy₀R⟩).1 hz.2
        hbR.2 ⟨hz.1, hzb.le⟩
      exact (closure_mono hIcoR).trans (isClosed_brokenSet hlam h).closure_eq.subset
  rcases lt_or_eq_of_le hb_le with hblt | hblam
  · refine ⟨bStar, ?_, invDefVal_eq_of_Icc_subset_brokenSet hlam hb_ge hIccR⟩
    have hb_mem := (mem_brokenSet_iff hlam h bStar).1 (hIccR ⟨hb_ge, le_rfl⟩)
    refine (mem_crackFaces_iff hlam h bStar).2 ⟨hb_mem.1, hb_mem.2, fun ⟨α, hα, hall⟩ ↦ ?_⟩
    have hb₁_gt : bStar < min lam (bStar + α) := lt_min hblt (by linarith)
    refine hb₁_gt.not_ge (le_csSup hbddR ⟨⟨hb_ge.trans hb₁_gt.le, min_le_left _ _⟩, fun y hy ↦ ?_⟩)
    rcases le_or_gt y bStar with hyle | hygt
    · exact hIccR ⟨hy.1, hyle⟩
    · have hyIcc : y ∈ Icc 0 lam := ⟨hy₀'.1.1.trans hy.1, hy.2.trans (min_le_left _ _)⟩
      exact (mem_brokenSet_iff hlam h y).2
        ⟨hyIcc, hall y ⟨⟨by linarith, hy.2.trans (min_le_right _ _)⟩, hyIcc⟩⟩
  · let L : Set ℝ := {a ∈ Icc 0 y₀ | Icc a y₀ ⊆ brokenSet hlam h}
    have hy₀L : y₀ ∈ L := ⟨⟨hy₀'.1.1, le_rfl⟩, by simp [Icc_self, hy₀]⟩
    have hbddL : BddBelow L := ⟨0, fun _ ha ↦ ha.1.1⟩
    let aStar := sInf L
    have ha_le : aStar ≤ y₀ := csInf_le hbddL hy₀L
    have ha_ge : 0 ≤ aStar := le_csInf ⟨y₀, hy₀L⟩ fun _ ha ↦ ha.1.1
    have hIccL : Icc aStar y₀ ⊆ brokenSet hlam h := by
      rcases eq_or_lt_of_le ha_le with heq | hlt
      · rw [heq, Icc_self]; exact singleton_subset_iff.2 hy₀
      · rw [← closure_Ioc hlt.ne]
        have hIocL : Ioc aStar y₀ ⊆ brokenSet hlam h := fun z hz ↦
          let ⟨_, haL, haz⟩ := (csInf_lt_iff hbddL ⟨y₀, hy₀L⟩).1 hz.1
          haL.2 ⟨haz.le, hz.2⟩
        exact (closure_mono hIocL).trans (isClosed_brokenSet hlam h).closure_eq.subset
    rcases eq_or_lt_of_le ha_ge with ha0 | hagt
    · exact False.elim (brokenSet_ne_Icc_of_mem_admissibleSet hlam hh (Subset.antisymm
        (brokenSet_subset_Icc hlam h) fun y hy ↦ (le_or_gt y y₀).elim
          (fun hle ↦ hIccL ⟨ha0 ▸ hy.1, hle⟩) (fun hgt ↦ hIccR ⟨hgt.le, hblam ▸ hy.2⟩)))
    · refine ⟨aStar, ?_, (invDefVal_eq_of_Icc_subset_brokenSet hlam ha_le hIccL).symm⟩
      have ha_mem := (mem_brokenSet_iff hlam h aStar).1 (hIccL ⟨le_rfl, ha_le⟩)
      refine (mem_crackFaces_iff hlam h aStar).2 ⟨ha_mem.1, ha_mem.2, fun ⟨α, hα, hall⟩ ↦ ?_⟩
      have ha₁_lt : max 0 (aStar - α) < aStar := max_lt hagt (by linarith)
      refine ha₁_lt.not_ge
        (csInf_le hbddL ⟨⟨le_max_left _ _, ha₁_lt.le.trans ha_le⟩, fun y hy ↦ ?_⟩)
      rcases lt_or_ge y aStar with hylt | hyge
      · have hyIcc : y ∈ Icc 0 lam := ⟨(le_max_left _ _).trans hy.1, hy.2.trans hy₀'.1.2⟩
        exact (mem_brokenSet_iff hlam h y).2
          ⟨hyIcc, hall y ⟨⟨(le_max_right _ _).trans hy.1, by linarith⟩, hyIcc⟩⟩
      · exact hIccL ⟨hyge, hy.2⟩

/-- **Irreversibility condition from zero crack material velocity (`\eqref{irre}`)**:
if every crack face `y_s ∈ crackFaces (hlam s) (hbar s)` is tracked on `[s, t]` by a curve `y_c` in
`brokenSet` with `materialVelocity (fun τ ↦ invDefVal (hlam τ) (hbar τ)) y_c = 0`, then
`crackSet (hlam s) (hbar s) ⊆ crackSet (hlam t) (hbar t)`. -/
theorem crackSet_mono_of_zero_materialVelocity {lam : ℝ → ℝ} (hlam : ∀ τ, 0 < lam τ)
    {hbar : ∀ τ, BarH2 (lam τ)} {s t : ℝ} (hst : s ≤ t)
    (hs_adm : hbar s ∈ admissibleSet (hlam s))
    (htrack : ∀ y_s ∈ crackFaces (hlam s) (hbar s), ∃ y_c : ℝ → ℝ,
      y_c s = y_s ∧ y_c t ∈ brokenSet (hlam t) (hbar t) ∧
      ContinuousOn (fun τ ↦ invDefVal (hlam τ) (hbar τ) (y_c τ)) (Icc s t) ∧
      ∀ τ ∈ Ioo s t,
        ContDiffAt ℝ 1 (Function.uncurry fun r z ↦ invDefVal (hlam r) (hbar r) z) (τ, y_c τ) ∧
        HasDerivAt y_c (deriv y_c τ) τ ∧
        materialVelocity (fun r z ↦ invDefVal (hlam r) (hbar r) z) y_c τ = 0) :
    crackSet (hlam s) (hbar s) ⊆ crackSet (hlam t) (hbar t) := by
  rw [crackSet_eq_image_crackFaces (hlam s) hs_adm]
  rintro x ⟨y_s, hy_s, rfl⟩
  obtain ⟨y_c, hyc_s, hyc_t, hcont, hderiv0⟩ := htrack y_s hy_s
  have hconst : invDefVal (hlam t) (hbar t) (y_c t) = invDefVal (hlam s) (hbar s) (y_c s) := by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rfl
    · obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun τ ↦ invDefVal (hlam τ) (hbar τ) (y_c τ))
        (fun τ ↦ materialVelocity (fun r z ↦ invDefVal (hlam r) (hbar r) z) y_c τ) hlt hcont
        fun τ hτ ↦ hasDerivAt_crackPosition (hderiv0 τ hτ).1 (hderiv0 τ hτ).2.1
      rw [(hderiv0 c hcIoo).2.2] at hslope
      exact sub_eq_zero.1 ((div_eq_zero_iff.1 hslope.symm).resolve_right (sub_ne_zero.2 hlt.ne'))
  exact (mem_crackSet_iff (hlam t) (hbar t) _).2 ⟨y_c t, hyc_t, by rw [hconst, hyc_s]⟩

/-- **Section 3.4 (Entropic admissibility implies irreversibility `\eqref{irre}`)**:
combining Sections 3.2 and 3.3, if every tracked crack component on `[s, t]` is either a left-end
crack (`[0, y_c(τ)]`), a right-end crack (`[y_c(τ), lam(τ)]`), or an internal crack
(`[y₁(τ), y₂(τ)]`) satisfying entropic admissibility `0 ≤ ⟦measureDensity⟧ * V` at its crack faces,
then `crackSet (hlam s) (hbar s) ⊆ crackSet (hlam t) (hbar t)`. -/
theorem crackSet_mono_of_entropic_admissibility {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) {lam : ℝ → ℝ} (hlam : ∀ τ, 0 < lam τ)
    {hbar : ∀ τ, BarH2 (lam τ)} {μ : ℝ → Measure ℝ}
    {s t : ℝ} (hst : s ≤ t)
    (hm : ∀ τ ∈ Icc s t, IsMeasureEquilibrium ε W_star (hlam τ) (hbar τ) (μ τ))
    (hnd : ∀ τ ∈ Icc s t, HasNondegenerateCracks (hlam τ) (hbar τ))
    (htrack : ∀ y_s ∈ crackFaces (hlam s) (hbar s), ∃ y_c : ℝ → ℝ,
      y_c s = y_s ∧ y_c t ∈ brokenSet (hlam t) (hbar t) ∧
      ContinuousOn (fun τ ↦ invDefVal (hlam τ) (hbar τ) (y_c τ)) (Icc s t) ∧
      ∀ τ ∈ Ioo s t,
        ContDiffAt ℝ 1 (Function.uncurry fun r z ↦ invDefVal (hlam r) (hbar r) z) (τ, y_c τ) ∧
        HasDerivAt y_c (deriv y_c τ) τ ∧ y_c τ ∈ crackFaces (hlam τ) (hbar τ) ∧
        0 ≤ jumpAt (measureDensity W_star (hlam τ) (hbar τ) (μ τ)) (y_c τ) *
            materialVelocity (fun r z ↦ invDefVal (hlam r) (hbar r) z) y_c τ ∧
        ((∃ α > 0, Ioo (y_c τ - α) (y_c τ) ⊆ goodSet (hlam τ) (hbar τ) ∧
            Icc (y_c τ) (lam τ) ⊆ brokenSet (hlam τ) (hbar τ) ∧
            ∀ᶠ r in 𝓝[>] τ, invDefVal (hlam r) (hbar r) (y_c r) ≤ 1) ∨
         (∃ α > 0, Icc 0 (y_c τ) ⊆ brokenSet (hlam τ) (hbar τ) ∧
            Ioo (y_c τ) (y_c τ + α) ⊆ goodSet (hlam τ) (hbar τ) ∧
            ∀ᶠ r in 𝓝[>] τ, 0 ≤ invDefVal (hlam r) (hbar r) (y_c r)) ∨
         (∃ (y₂ : ℝ → ℝ) (α : ℝ), 0 < α ∧ y₂ τ ∈ crackFaces (hlam τ) (hbar τ) ∧
            ContDiffAt ℝ 1 (Function.uncurry fun r z ↦ invDefVal (hlam r) (hbar r) z) (τ, y₂ τ) ∧
            HasDerivAt y₂ (deriv y₂ τ) τ ∧
            (∀ᶠ r in 𝓝 τ,
              invDefVal (hlam r) (hbar r) (y_c r) = invDefVal (hlam r) (hbar r) (y₂ r)) ∧
            0 ≤ jumpAt (measureDensity W_star (hlam τ) (hbar τ) (μ τ)) (y₂ τ) *
                materialVelocity (fun r z ↦ invDefVal (hlam r) (hbar r) z) y₂ τ ∧
            ((y_c τ < y₂ τ ∧ Ioo (y_c τ - α) (y_c τ) ⊆ goodSet (hlam τ) (hbar τ) ∧
                Icc (y_c τ) (y₂ τ) ⊆ brokenSet (hlam τ) (hbar τ) ∧
                Ioo (y₂ τ) (y₂ τ + α) ⊆ goodSet (hlam τ) (hbar τ)) ∨
             (y₂ τ < y_c τ ∧ Ioo (y₂ τ - α) (y₂ τ) ⊆ goodSet (hlam τ) (hbar τ) ∧
                Icc (y₂ τ) (y_c τ) ⊆ brokenSet (hlam τ) (hbar τ) ∧
                Ioo (y_c τ) (y_c τ + α) ⊆ goodSet (hlam τ) (hbar τ)))))) :
    crackSet (hlam s) (hbar s) ⊆ crackSet (hlam t) (hbar t) := by
  refine crackSet_mono_of_zero_materialVelocity hlam hst
    ((isMeasureEquilibrium_def ε W_star (hlam s) (hbar s) (μ s)).1
      (hm s (left_mem_Icc.2 hst))).1
    fun y_s hy_s ↦ ?_
  obtain ⟨y_c, hyc_s, hyc_t, hcont, htau⟩ := htrack y_s hy_s
  refine ⟨y_c, hyc_s, hyc_t, hcont, fun τ hτ ↦ ?_⟩
  obtain ⟨hc1, hycd, hycf, hear, hcases⟩ := htau τ hτ
  have hτIcc := Ioo_subset_Icc_self hτ
  refine ⟨hc1, hycd, ?_⟩
  rcases hcases with ⟨α, hα, hGL, hBR, hle1⟩ | ⟨α, hα, hBL, hGR, hge0⟩ |
    ⟨y₂, α, hα, hy₂cf, hc1_2, hy₂d, heq, hear₂, hor⟩
  · exact (rightEndCrack_materialVelocity_eq_zero hε hWs (hlam τ) (hm τ hτIcc) (hnd τ hτIcc)
      rfl hycf hα hGL hBR hc1 hycd hle1 hear).2
  · exact (leftEndCrack_materialVelocity_eq_zero hε hWs (hlam τ) (hm τ hτIcc) (hnd τ hτIcc)
      rfl hycf hα hBL hGR hc1 hycd hge0 hear).2
  · rcases hor with ⟨hlt, hGL, hBm, hGR⟩ | ⟨hlt, hGL, hBm, hGR⟩
    · exact (internalCrack_materialVelocity_eq_zero hε hWs (hlam τ) (hm τ hτIcc) (hnd τ hτIcc)
        hycf hy₂cf hlt hα hGL hBm hGR hc1 hc1_2 hycd hy₂d heq hear hear₂).1
    · exact (internalCrack_materialVelocity_eq_zero hε hWs (hlam τ) (hm τ hτIcc) (hnd τ hτIcc)
        hy₂cf hycf hlt hα hGL hBm hGR hc1_2 hc1 hy₂d hycd (Filter.EventuallyEq.symm heq)
        hear₂ hear).2

/-- **Section 4.1 (Admissible variations from irreversible perturbations `\eqref{admis}`)**:
for a one-parameter admissible perturbation family `h̃(s) = h₀ + s • η` (`s ≥ 0`, fixed stretch
`lam > 0`, `η ∈ testSubmodule hlam`) around an equilibrium `h₀` whose crack faces have tracked
material positions held fixed (`V(0) = 0`), the velocity `η` satisfies `η' ≥ 0` on `brokenSet` and
`η(y_c) = 0` at every crack face, hence `η ∈ admissibleVariations hlam h₀`. -/
theorem admissibleVariations_of_irreversible_family {lam : ℝ} (hlam : 0 < lam)
    {h₀ η : BarH2 lam} (hη_test : η ∈ testSubmodule hlam)
    (hadm : ∀ᶠ s in 𝓝[>] (0 : ℝ), h₀ + s • η ∈ admissibleSet hlam)
    (hpinned : ∀ y_c ∈ crackFaces hlam h₀, ∃ yc : ℝ → ℝ,
      yc 0 = y_c ∧ HasDerivAt yc (deriv yc 0) 0 ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), yc s ∈ Ioo 0 lam ∧
        invDefVal hlam (h₀ + s • η) (yc s) = invDefVal hlam h₀ y_c) :
    η ∈ admissibleVariations hlam h₀ := by
  rw [mem_admissibleVariations_iff]
  refine ⟨hη_test, fun y hyB ↦ ?_, fun y_c hyc ↦ ?_⟩
  · have hyB' := (mem_brokenSet_iff hlam h₀ y).1 hyB
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hadm)
    have hstrain_ge := ((mem_admissibleSet_iff hlam _).1 (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
      (half_pos hδ))).2.2 y hyB'.1
    rw [invDefStrain_add, invDefStrain_smul, hyB'.2, zero_add] at hstrain_ge
    nlinarith [half_pos hδ]
  · have hyc' := (mem_crackFaces_iff hlam h₀ y_c).1 hyc
    rcases eq_or_lt_of_le hyc'.1.1 with heq0 | hgt0
    · rw [← heq0]; exact ((mem_testSubmodule_iff hlam η).1 hη_test).1
    · rcases eq_or_lt_of_le hyc'.1.2 with heqlam | hltlam
      · rw [heqlam]; exact ((mem_testSubmodule_iff hlam η).1 hη_test).2
      · obtain ⟨yc, hyc0, hycd, hev⟩ := hpinned y_c hyc
        have hd_h0 : HasDerivAt (fun s ↦ invDefVal hlam h₀ (yc s)) 0 0 :=
          ((hasDerivAt_invDefVal hlam h₀ ⟨hyc0 ▸ hgt0, hyc0 ▸ hltlam⟩).comp 0 hycd).congr_deriv
            (by rw [hyc0, hyc'.2.1, zero_mul])
        have hsum_zero : Tendsto (fun s ↦ s⁻¹ • (invDefVal hlam h₀ (yc s) - invDefVal hlam h₀ y_c) +
            invDefVal hlam η (yc s)) (𝓝[>] 0) (𝓝 0) := by
          refine tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 ?_)
          filter_upwards [eventually_nhdsWithin_iff.1 hev] with s hs hs_pos
          have heq_s := (hs hs_pos).2; rw [invDefVal_add, invDefVal_smul] at heq_s
          have hs_ne : s ≠ 0 := (mem_Ioi.1 hs_pos).ne'
          simp only [smul_eq_mul]
          calc (0 : ℝ) = s⁻¹ * ((invDefVal hlam h₀ (yc s) + s * invDefVal hlam η (yc s)) -
                invDefVal hlam h₀ y_c) := by rw [heq_s, sub_self, mul_zero]
            _ = s⁻¹ * (invDefVal hlam h₀ (yc s) - invDefVal hlam h₀ y_c) +
                invDefVal hlam η (yc s) := by field_simp [hs_ne]; ring
        have hlim_η : Tendsto (fun s ↦ invDefVal hlam η (yc s)) (𝓝[>] 0)
            (𝓝 (invDefVal hlam η y_c)) :=
          hyc0 ▸ (((continuous_invDefVal hlam η).continuousAt (x := yc 0)).comp
            hycd.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        have hsum_lim := hd_h0.tendsto_slope_zero_right.add hlim_η
        simp only [zero_add, hyc0] at hsum_lim
        simpa using tendsto_nhds_unique hsum_lim hsum_zero

end IrreversibilityCondition

end Papers.arxiv_2512_04479

end
