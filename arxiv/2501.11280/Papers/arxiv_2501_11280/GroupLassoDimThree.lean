module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11280.GroupLassoDimOne
public import Papers.arxiv_2501_11280.GroupLassoDimThreeIntegral
public import Papers.arxiv_2501_11280.GroupLassoDimThreeProfile

/-!
# Empirical Bayes Estimator for Three-Dimensional Group Lasso and Combined Theorem 1

Complete formalization of Proposition 4 (`\label{prop: Z_GL quasiconcavity}` for $m = 3$ and
unified $m \in \{1, 3\}$) and Theorem 1 (`\label{theorem: EB group lasso model}` for $m = 3$ and
unified $m \in \{1, 3\}$) of Yoshida and Watanabe (`main.tex`),
combining the closed-form $m = 3$ marginal likelihood representation from
`GroupLassoDimThreeIntegral`, the profile derivative sign analysis from
`GroupLassoDimThreeProfile`, and the $m = 1$ results from `GroupLassoDimOne`.

## Main declarations

- `Papers.arxiv_2501_11280.eb_groupLasso_fin_three_divergent`,
  `Papers.arxiv_2501_11280.eb_groupLasso_fin_three_unique_maximizer`,
  `Papers.arxiv_2501_11280.eb_groupLasso_fin_three_depends_only_on_norm`,
  `Papers.arxiv_2501_11280.isEBDivergentMax_groupLasso_fin_three_depends_only_on_norm`:
  Theorem 1 at $m = 3$ — exact ARD dichotomy at $\|\tilde{y}\|_2 \le \sqrt{3}$ vs.
  $\|\tilde{y}\|_2 > \sqrt{3}$, unique stationary maximizer with upper bound
  $\sqrt{18n / (\|\tilde{y}\|_2^2 - 3)}$, and radial dependence solely on $\|\tilde{y}\|_2$.
- `Papers.arxiv_2501_11280.quasiconcaveOn_marginalLikelihoodGL_fin_three` (Proposition 4,
  $m = 3$): quasiconcavity of $Z_{\mathrm{GL}}(\lambda)$ on $(0, \infty)$ under
  $\Phi^\top \Phi = n I_3$.
- `Papers.arxiv_2501_11280.quasiconcaveOn_marginalLikelihoodGL` (Proposition 4, unified
  $m \in \{1, 3\}$): quasiconcavity of $Z_{\mathrm{GL}}(\lambda)$ on $(0, \infty)$ under
  $\Phi^\top \Phi = n I_m$ for $m \in \{1, 3\}$.
- `Papers.arxiv_2501_11280.eb_groupLasso_divergent`,
  `Papers.arxiv_2501_11280.eb_groupLasso_unique_maximizer`,
  `Papers.arxiv_2501_11280.eb_groupLasso_depends_only_on_norm`,
  `Papers.arxiv_2501_11280.isEBDivergentMax_groupLasso_depends_only_on_norm` (Theorem 1, unified
  $m \in \{1, 3\}$): complete ARD dichotomy at $\|\tilde{y}\|_2 \le \sqrt{m}$ vs.
  $\|\tilde{y}\|_2 > \sqrt{m}$, unique stationary maximizer with upper bound
  $\sqrt{(m + 3) m n / (\|\tilde{y}\|_2^2 - m)}$, and radial dependence solely on $\|\tilde{y}\|_2$.

## Source correspondence (`main.tex`)

- Proposition 4 (`\label{prop: Z_GL quasiconcavity}`, lines 350–359; Appendix D, lines 610–735):
  `quasiconcaveOn_marginalLikelihoodGL_fin_three`, `quasiconcaveOn_marginalLikelihoodGL`.
- Theorem 1 (`\label{theorem: EB group lasso model}`, lines 273–289):
  `eb_groupLasso_fin_three_divergent`, `eb_groupLasso_fin_three_unique_maximizer`,
  `eb_groupLasso_fin_three_depends_only_on_norm`,
  `isEBDivergentMax_groupLasso_fin_three_depends_only_on_norm`,
  `eb_groupLasso_divergent`, `eb_groupLasso_unique_maximizer`,
  `eb_groupLasso_depends_only_on_norm`, `isEBDivergentMax_groupLasso_depends_only_on_norm`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11280

/-! ### Derivatives and unimodal structure of `Z_GL` at `m = 3` -/

private lemma hasDerivAt_marginalLikelihoodGL_fin_three_zero {n : ℕ}
    {Phi : Matrix (Fin n) (Fin 3) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (hy : whitenedResponse Phi y = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    let C3 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)
    HasDerivAt (marginalLikelihoodGL y Phi)
      ((C3 / Real.sqrt (2 * (n : ℝ))) *
        deriv glDimThreeProfileZero (lam / Real.sqrt (2 * (n : ℝ)))) lam := by
  intro C3
  have heq : marginalLikelihoodGL y Phi =ᶠ[𝓝 lam] fun t ↦
      C3 * glDimThreeProfileZero (t / Real.sqrt (2 * (n : ℝ))) := by
    filter_upwards [eventually_gt_nhds hlam] with t ht
    rw [(marginalLikelihoodGL_fin_three_zero_eq hPhi hn y hy ht).2, glDimThreeProfileZero_def]
  have hd_inner : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (2 * (n : ℝ)))
      (1 / Real.sqrt (2 * (n : ℝ))) lam := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id lam).mul_const (Real.sqrt (2 * (n : ℝ)))⁻¹
  have hd_prof := (hasDerivAt_glDimThreeProfileZero
    (lam / Real.sqrt (2 * (n : ℝ)))).comp lam hd_inner
  have hd_mul := hd_prof.const_mul C3
  rw [(hasDerivAt_glDimThreeProfileZero (lam / Real.sqrt (2 * (n : ℝ)))).deriv]
  exact (hd_mul.congr_deriv (by ring)).congr_of_eventuallyEq heq

private lemma hasDerivAt_marginalLikelihoodGL_fin_three_ne_zero {n : ℕ}
    {Phi : Matrix (Fin n) (Fin 3) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (hy : whitenedResponse Phi y ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    let yTilde := whitenedResponse Phi y
    let M := ‖yTilde‖ / Real.sqrt 2
    let C3 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) / (2 * M)
    HasDerivAt (marginalLikelihoodGL y Phi)
      ((C3 / Real.sqrt (2 * (n : ℝ))) *
        deriv (glDimThreeProfileNonzero M) (lam / Real.sqrt (2 * (n : ℝ)))) lam := by
  intro yTilde M C3
  have heq : marginalLikelihoodGL y Phi =ᶠ[𝓝 lam] fun t ↦
      C3 * glDimThreeProfileNonzero M (t / Real.sqrt (2 * (n : ℝ))) := by
    filter_upwards [eventually_gt_nhds hlam] with t ht
    rw [(marginalLikelihoodGL_fin_three_ne_zero_eq hPhi hn y hy ht).2,
      glDimThreeProfileNonzero_def]
  have hd_inner : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (2 * (n : ℝ)))
      (1 / Real.sqrt (2 * (n : ℝ))) lam := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id lam).mul_const (Real.sqrt (2 * (n : ℝ)))⁻¹
  have hd_prof := (hasDerivAt_glDimThreeProfileNonzero M
    (lam / Real.sqrt (2 * (n : ℝ)))).comp lam hd_inner
  have hd_mul := hd_prof.const_mul C3
  rw [(hasDerivAt_glDimThreeProfileNonzero M (lam / Real.sqrt (2 * (n : ℝ)))).deriv]
  exact (hd_mul.congr_deriv (by ring)).congr_of_eventuallyEq heq

private lemma exists_unimodal_marginalLikelihoodGL_fin_three {n : ℕ}
    {Phi : Matrix (Fin n) (Fin 3) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (hy : Real.sqrt 3 < ‖whitenedResponse Phi y‖) :
    let yTilde := whitenedResponse Phi y
    ∃ lamStar : ℝ, 0 < lamStar ∧
      lamStar < Real.sqrt (18 * (n : ℝ) / (‖yTilde‖ ^ 2 - 3)) ∧
      StrictMonoOn (marginalLikelihoodGL y Phi) (Ioc 0 lamStar) ∧
      StrictAntiOn (marginalLikelihoodGL y Phi) (Ici lamStar) ∧
      (∀ lam > 0, deriv (marginalLikelihoodGL y Phi) lam = 0 ↔ lam = lamStar) := by
  intro yTilde
  have hy_pos : 0 < ‖yTilde‖ := (Real.sqrt_pos.mpr (by norm_num)).trans hy
  have hy_ne : yTilde ≠ 0 := norm_pos_iff.mp hy_pos
  set M := ‖yTilde‖ / Real.sqrt 2
  set C3 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
    Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) / (2 * M)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := by positivity
  have hM_pos : 0 < M := div_pos hy_pos (Real.sqrt_pos.mpr two_pos)
  have hC3_pos : 0 < C3 := by dsimp only [C3]; positivity
  have hy_sq : 3 < ‖yTilde‖ ^ 2 := by
    have h1 : Real.sqrt 3 ^ 2 < ‖yTilde‖ ^ 2 :=
      pow_lt_pow_left₀ hy (Real.sqrt_nonneg 3) two_ne_zero
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
  have hM2 : 3 < 2 * M ^ 2 := by
    dsimp only [M]
    rw [div_pow, Real.sq_sqrt zero_le_two]
    linarith
  obtain ⟨LamStar, ⟨hLam_pos, hLam_ub⟩, hd_pos, hd_zero, hd_neg⟩ :=
    exists_unimodal_glDimThreeProfileNonzero hM2 hM_pos.le
  set lamStar := Real.sqrt (2 * (n : ℝ)) * LamStar
  have hstar_pos : 0 < lamStar := mul_pos hsq2n_pos hLam_pos
  have hstar_div : lamStar / Real.sqrt (2 * (n : ℝ)) = LamStar :=
    mul_div_cancel_left₀ LamStar hsq2n_pos.ne'
  have hstar_ub : lamStar < Real.sqrt (18 * (n : ℝ) / (‖yTilde‖ ^ 2 - 3)) := by
    have h2M_eq : 2 * M ^ 2 - 3 = ‖yTilde‖ ^ 2 - 3 := by
      dsimp only [M]
      rw [div_pow, Real.sq_sqrt zero_le_two]
      ring
    have hrhs : Real.sqrt (2 * (n : ℝ)) * (3 / Real.sqrt (2 * M ^ 2 - 3)) =
        Real.sqrt (18 * (n : ℝ) / (‖yTilde‖ ^ 2 - 3)) := by
      have h3 : (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2M_eq, show (3 : ℝ) / Real.sqrt (‖yTilde‖ ^ 2 - 3) =
          Real.sqrt 9 / Real.sqrt (‖yTilde‖ ^ 2 - 3) by rw [h3],
        ← Real.sqrt_div (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [← hrhs]
    exact mul_lt_mul_of_pos_left hLam_ub hsq2n_pos
  have hcont : ContinuousOn (marginalLikelihoodGL y Phi) (Ioi 0) := fun lam hlam ↦
    (hasDerivAt_marginalLikelihoodGL_fin_three_ne_zero hPhi hn y hy_ne
      hlam).differentiableAt.continuousAt.continuousWithinAt
  have hmono_left : StrictMonoOn (marginalLikelihoodGL y Phi) (Ioc 0 lamStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 lamStar)
      (hcont.mono Ioc_subset_Ioi_self) fun lam hlam ↦ ?_
    rw [interior_Ioc] at hlam
    rw [(hasDerivAt_marginalLikelihoodGL_fin_three_ne_zero hPhi hn y hy_ne hlam.1).deriv]
    have hL_in : lam / Real.sqrt (2 * (n : ℝ)) ∈ Ioo 0 LamStar := by
      refine ⟨div_pos hlam.1 hsq2n_pos, ?_⟩
      rw [← hstar_div]
      exact div_lt_div_of_pos_right hlam.2 hsq2n_pos
    exact mul_pos (by positivity) (hd_pos _ hL_in)
  have hanti_right : StrictAntiOn (marginalLikelihoodGL y Phi) (Ici lamStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici lamStar)
      (hcont.mono (Ici_subset_Ioi.mpr hstar_pos)) fun lam hlam ↦ ?_
    rw [interior_Ici] at hlam
    have hlam0 : 0 < lam := hstar_pos.trans hlam
    rw [(hasDerivAt_marginalLikelihoodGL_fin_three_ne_zero hPhi hn y hy_ne hlam0).deriv]
    have hL_gt : LamStar < lam / Real.sqrt (2 * (n : ℝ)) := by
      rw [← hstar_div]
      exact div_lt_div_of_pos_right hlam hsq2n_pos
    exact mul_neg_of_pos_of_neg (by positivity) (hd_neg _ hL_gt)
  have hstat_iff : ∀ lam > 0, deriv (marginalLikelihoodGL y Phi) lam = 0 ↔ lam = lamStar := by
    intro lam hlam
    rw [(hasDerivAt_marginalLikelihoodGL_fin_three_ne_zero hPhi hn y hy_ne hlam).deriv]
    have hfac_ne : C3 / Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
    rw [mul_eq_zero, or_iff_right hfac_ne]
    constructor
    · intro h0
      rcases lt_trichotomy lam lamStar with hlt | heq | hgt
      · have hL_in : lam / Real.sqrt (2 * (n : ℝ)) ∈ Ioo 0 LamStar :=
          ⟨div_pos hlam hsq2n_pos, hstar_div ▸ div_lt_div_of_pos_right hlt hsq2n_pos⟩
        exact absurd h0 (hd_pos _ hL_in).ne'
      · exact heq
      · have hL_gt : LamStar < lam / Real.sqrt (2 * (n : ℝ)) :=
          hstar_div ▸ div_lt_div_of_pos_right hgt hsq2n_pos
        exact absurd h0 (hd_neg _ hL_gt).ne
    · rintro rfl
      rw [hstar_div]
      exact hd_zero
  exact ⟨lamStar, hstar_pos, hstar_ub, hmono_left, hanti_right, hstat_iff⟩

/-! ### Proposition 4 and Theorem 1 at `m = 3` -/

/-- **Theorem 1 (`m = 3`, ARD branch `‖ỹ‖_2 ≤ √3`)**: under `IsWhitened Phi` and `n > 0`, if
`‖whitenedResponse Phi y‖ ≤ √3`, then `Z_GL` is strictly increasing on `(0, ∞)` and its empirical
Bayes maximizer diverges (`IsEBDivergentMax`). -/
theorem eb_groupLasso_fin_three_divergent {n : ℕ} {Phi : Matrix (Fin n) (Fin 3) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (hy : ‖whitenedResponse Phi y‖ ≤ Real.sqrt 3) :
    StrictMonoOn (marginalLikelihoodGL y Phi) (Ioi 0) ∧
      IsEBDivergentMax (marginalLikelihoodGL y Phi) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_ne (whitenedResponse Phi y) 0 with hy0 | hy_ne
  · set C3 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)
    have hC3_pos : 0 < C3 := by dsimp only [C3]; positivity
    have hcont : ContinuousOn (marginalLikelihoodGL y Phi) (Ioi 0) := fun lam hlam ↦
      (hasDerivAt_marginalLikelihoodGL_fin_three_zero hPhi hn y hy0
        hlam).differentiableAt.continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (marginalLikelihoodGL y Phi) (Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun lam hlam ↦ ?_
      rw [interior_Ioi] at hlam
      have hlam_pos : 0 < lam := hlam
      rw [(hasDerivAt_marginalLikelihoodGL_fin_three_zero hPhi hn y hy0 hlam_pos).deriv]
      have hLam_pos : 0 < lam / Real.sqrt (2 * (n : ℝ)) := by positivity
      exact mul_pos (by positivity) (deriv_glDimThreeProfileZero_pos hLam_pos)
    have hlim : Tendsto (marginalLikelihoodGL y Phi) atTop
        (𝓝 (C3 * (1 / Real.sqrt Real.pi))) := by
      have hcomp : Tendsto
          (fun lam : ℝ ↦ C3 * glDimThreeProfileZero (lam / Real.sqrt (2 * (n : ℝ))))
          atTop (𝓝 (C3 * (1 / Real.sqrt Real.pi))) := by
        have hscale : Tendsto (fun lam : ℝ ↦ lam / Real.sqrt (2 * (n : ℝ))) atTop atTop :=
          tendsto_id.atTop_mul_const (inv_pos.mpr (by positivity))
        exact (tendsto_glDimThreeProfileZero_atTop.comp hscale).const_mul C3
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [(marginalLikelihoodGL_fin_three_zero_eq hPhi hn y hy0 hlam).2,
        glDimThreeProfileZero_def]
    refine ⟨hmono, isEBDivergentMax_iff.mpr
      ⟨C3 * (1 / Real.sqrt Real.pi), hlim, fun lam hlam ↦ ?_⟩⟩
    have hlt : marginalLikelihoodGL y Phi lam < marginalLikelihoodGL y Phi (lam + 1) :=
      hmono hlam (by linarith : 0 < lam + 1) (by linarith)
    have hle : marginalLikelihoodGL y Phi (lam + 1) ≤ C3 * (1 / Real.sqrt Real.pi) :=
      ge_of_tendsto hlim (eventually_ge_atTop (lam + 1) |>.mono fun s hs ↦
        hmono.monotoneOn (by linarith : (0 : ℝ) < lam + 1) (by linarith : (0 : ℝ) < s) hs)
    exact hlt.trans_le hle
  · set yTilde := whitenedResponse Phi y
    set M := ‖yTilde‖ / Real.sqrt 2
    set C3 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) / (2 * M)
    have hy_pos : 0 < ‖yTilde‖ := norm_pos_iff.mpr hy_ne
    have hM_pos : 0 < M := div_pos hy_pos (Real.sqrt_pos.mpr two_pos)
    have hC3_pos : 0 < C3 := by dsimp only [C3]; positivity
    have hM1 : 2 * M ^ 2 ≤ 3 := by
      dsimp only [M]
      rw [div_pow, Real.sq_sqrt zero_le_two]
      have hsq : ‖yTilde‖ ^ 2 ≤ 3 := by
        have h1 : ‖yTilde‖ ^ 2 ≤ Real.sqrt 3 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg yTilde) hy 2
        rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
      linarith
    have hcont : ContinuousOn (marginalLikelihoodGL y Phi) (Ioi 0) := fun lam hlam ↦
      (hasDerivAt_marginalLikelihoodGL_fin_three_ne_zero hPhi hn y hy_ne
        hlam).differentiableAt.continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (marginalLikelihoodGL y Phi) (Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun lam hlam ↦ ?_
      rw [interior_Ioi] at hlam
      have hlam_pos : 0 < lam := hlam
      rw [(hasDerivAt_marginalLikelihoodGL_fin_three_ne_zero hPhi hn y hy_ne hlam_pos).deriv]
      have hLam_pos : 0 < lam / Real.sqrt (2 * (n : ℝ)) := by positivity
      exact mul_pos (by positivity)
        (deriv_glDimThreeProfileNonzero_pos_of_two_mul_sq_le_three hM_pos hM1 hLam_pos)
    have hlim : Tendsto (marginalLikelihoodGL y Phi) atTop
        (𝓝 (C3 * (2 * M / Real.sqrt Real.pi))) := by
      have hcomp : Tendsto
          (fun lam : ℝ ↦ C3 * glDimThreeProfileNonzero M (lam / Real.sqrt (2 * (n : ℝ))))
          atTop (𝓝 (C3 * (2 * M / Real.sqrt Real.pi))) := by
        have hscale : Tendsto (fun lam : ℝ ↦ lam / Real.sqrt (2 * (n : ℝ))) atTop atTop :=
          tendsto_id.atTop_mul_const (inv_pos.mpr (by positivity))
        exact ((tendsto_glDimThreeProfileNonzero_atTop hM_pos).comp hscale).const_mul C3
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [(marginalLikelihoodGL_fin_three_ne_zero_eq hPhi hn y hy_ne hlam).2,
        glDimThreeProfileNonzero_def]
    refine ⟨hmono, isEBDivergentMax_iff.mpr
      ⟨C3 * (2 * M / Real.sqrt Real.pi), hlim, fun lam hlam ↦ ?_⟩⟩
    have hlt : marginalLikelihoodGL y Phi lam < marginalLikelihoodGL y Phi (lam + 1) :=
      hmono hlam (by linarith : 0 < lam + 1) (by linarith)
    have hle : marginalLikelihoodGL y Phi (lam + 1) ≤ C3 * (2 * M / Real.sqrt Real.pi) :=
      ge_of_tendsto hlim (eventually_ge_atTop (lam + 1) |>.mono fun s hs ↦
        hmono.monotoneOn (by linarith : (0 : ℝ) < lam + 1) (by linarith : (0 : ℝ) < s) hs)
    exact hlt.trans_le hle

/-- **Theorem 1 (`m = 3`, finite maximizer branch `‖ỹ‖_2 > √3`)**: under `IsWhitened Phi` and
`n > 0`, if `√3 < ‖whitenedResponse Phi y‖`, there exists a unique `lamStar > 0` maximizing `Z_GL`
on `(0, ∞)`; moreover `lamStar < √(18 * n / (‖ỹ‖_2^2 - 3))` (matching `√((m+3)mn / (‖ỹ‖_2^2 - m))`
at `m = 3`) and `lamStar` is the unique stationary point of `Z_GL` on `(0, ∞)`. -/
theorem eb_groupLasso_fin_three_unique_maximizer {n : ℕ} {Phi : Matrix (Fin n) (Fin 3) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (hy : Real.sqrt 3 < ‖whitenedResponse Phi y‖) :
    let yTilde := whitenedResponse Phi y
    ∃! lamStar : ℝ, 0 < lamStar ∧
      lamStar < Real.sqrt (18 * (n : ℝ) / (‖yTilde‖ ^ 2 - 3)) ∧
      IsEBUniqueMaximizer (marginalLikelihoodGL y Phi) lamStar ∧
      deriv (marginalLikelihoodGL y Phi) lamStar = 0 ∧
      ∀ lam > 0, deriv (marginalLikelihoodGL y Phi) lam = 0 ↔ lam = lamStar := by
  intro yTilde
  obtain ⟨lamStar, hstar_pos, hstar_ub, hmono_left, hanti_right, hstat_iff⟩ :=
    exists_unimodal_marginalLikelihoodGL_fin_three hPhi hn y hy
  have hmax : IsEBUniqueMaximizer (marginalLikelihoodGL y Phi) lamStar := by
    refine isEBUniqueMaximizer_iff.mpr ⟨hstar_pos, fun lam hlam ↦ ?_, fun lam hlam hge ↦ ?_⟩
    · rcases le_or_gt lam lamStar with hle | hgt
      · exact hmono_left.monotoneOn ⟨hlam, hle⟩ ⟨hstar_pos, le_rfl⟩ hle
      · exact hanti_right.antitoneOn le_rfl hgt.le hgt.le
    · rcases lt_trichotomy lam lamStar with hlt | heq | hgt
      · exact absurd (hmono_left ⟨hlam, hlt.le⟩ ⟨hstar_pos, le_rfl⟩ hlt) hge.not_gt
      · exact heq
      · exact absurd (hanti_right le_rfl hgt.le hgt) hge.not_gt
  refine ⟨lamStar, ⟨hstar_pos, hstar_ub, hmax, (hstat_iff lamStar hstar_pos).mpr rfl, hstat_iff⟩,
    fun z hz ↦ (hstat_iff z hz.1).mp hz.2.2.2.1⟩

/-- **Proposition 4 (`\label{prop: Z_GL quasiconcavity}`, `m = 3`)**: under `IsWhitened Phi` and
`n > 0`, `marginalLikelihoodGL y Phi` is quasiconcave on `(0, ∞)`. -/
theorem quasiconcaveOn_marginalLikelihoodGL_fin_three {n : ℕ} {Phi : Matrix (Fin n) (Fin 3) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodGL y Phi) := by
  rcases le_or_gt ‖whitenedResponse Phi y‖ (Real.sqrt 3) with hy | hy
  · exact (eb_groupLasso_fin_three_divergent hPhi hn y hy).1.monotoneOn.quasiconcaveOn
      (convex_Ioi 0)
  · obtain ⟨_, _, _, hmono, hanti, _⟩ :=
      exists_unimodal_marginalLikelihoodGL_fin_three hPhi hn y hy
    exact quasiconcaveOn_Ioi_of_monotoneOn_antitoneOn hmono.monotoneOn hanti.antitoneOn

/-- **Theorem 1 (`m = 3`, radial dependence — finite maximizer)**: for any two whitened problems
`(n, Phi₁, y₁)` and `(n, Phi₂, y₂)` at `m = 3` with
`‖whitenedResponse Phi₁ y₁‖ = ‖whitenedResponse Phi₂ y₂‖`, the empirical Bayes maximizer predicate
`IsEBUniqueMaximizer` is identical. -/
theorem eb_groupLasso_fin_three_depends_only_on_norm {n : ℕ}
    {Phi₁ Phi₂ : Matrix (Fin n) (Fin 3) ℝ} (hPhi₁ : IsWhitened Phi₁) (hPhi₂ : IsWhitened Phi₂)
    (hn : 0 < n) (y₁ y₂ : EuclideanSpace ℝ (Fin n))
    (hnorm : ‖whitenedResponse Phi₁ y₁‖ = ‖whitenedResponse Phi₂ y₂‖) (lamStar : ℝ) :
    IsEBUniqueMaximizer (marginalLikelihoodGL y₁ Phi₁) lamStar ↔
      IsEBUniqueMaximizer (marginalLikelihoodGL y₂ Phi₂) lamStar := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle_iff : ∀ a b : ℝ, 0 < a → 0 < b →
      (marginalLikelihoodGL y₁ Phi₁ a ≤ marginalLikelihoodGL y₁ Phi₁ b ↔
        marginalLikelihoodGL y₂ Phi₂ a ≤ marginalLikelihoodGL y₂ Phi₂ b) := by
    rcases eq_or_ne (whitenedResponse Phi₁ y₁) 0 with hy₁0 | hy₁_ne
    · have hy₂0 : whitenedResponse Phi₂ y₂ = 0 := by
        rw [← norm_eq_zero, ← hnorm, hy₁0, norm_zero]
      set C₁ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
        Real.exp (-(1 / 2 : ℝ) * ‖y₁‖ ^ 2)
      set C₂ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
        Real.exp (-(1 / 2 : ℝ) * ‖y₂‖ ^ 2)
      have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
      have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
      intro a b ha hb
      rw [(marginalLikelihoodGL_fin_three_zero_eq hPhi₁ hn y₁ hy₁0 ha).2,
        (marginalLikelihoodGL_fin_three_zero_eq hPhi₁ hn y₁ hy₁0 hb).2,
        (marginalLikelihoodGL_fin_three_zero_eq hPhi₂ hn y₂ hy₂0 ha).2,
        (marginalLikelihoodGL_fin_three_zero_eq hPhi₂ hn y₂ hy₂0 hb).2]
      exact ⟨fun h ↦ (mul_le_mul_iff_right₀ hC₂).mpr ((mul_le_mul_iff_right₀ hC₁).mp h),
        fun h ↦ (mul_le_mul_iff_right₀ hC₁).mpr ((mul_le_mul_iff_right₀ hC₂).mp h)⟩
    · have hy₂_ne : whitenedResponse Phi₂ y₂ ≠ 0 := by
        intro h0
        apply hy₁_ne
        rw [← norm_eq_zero, hnorm, h0, norm_zero]
      intro a b ha hb
      rw [(marginalLikelihoodGL_fin_three_ne_zero_eq hPhi₁ hn y₁ hy₁_ne ha).2,
        (marginalLikelihoodGL_fin_three_ne_zero_eq hPhi₁ hn y₁ hy₁_ne hb).2,
        (marginalLikelihoodGL_fin_three_ne_zero_eq hPhi₂ hn y₂ hy₂_ne ha).2,
        (marginalLikelihoodGL_fin_three_ne_zero_eq hPhi₂ hn y₂ hy₂_ne hb).2, hnorm]
      set M₂ := ‖whitenedResponse Phi₂ y₂‖ / Real.sqrt 2
      have hM₂_pos : 0 < M₂ := div_pos (norm_pos_iff.mpr hy₂_ne) (Real.sqrt_pos.mpr two_pos)
      set C₁ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
        Real.exp (-(1 / 2 : ℝ) * ‖y₁‖ ^ 2) / (2 * M₂)
      set C₂ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
        Real.exp (-(1 / 2 : ℝ) * ‖y₂‖ ^ 2) / (2 * M₂)
      have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
      have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
      exact ⟨fun h ↦ (mul_le_mul_iff_right₀ hC₂).mpr ((mul_le_mul_iff_right₀ hC₁).mp h),
        fun h ↦ (mul_le_mul_iff_right₀ hC₁).mpr ((mul_le_mul_iff_right₀ hC₂).mp h)⟩
  simp only [isEBUniqueMaximizer_iff]
  constructor
  · rintro ⟨hpos, hmax, huniq⟩
    refine ⟨hpos, fun lam hlam ↦ (hle_iff lam lamStar hlam hpos).mp (hmax lam hlam),
      fun lam hlam hge ↦ huniq lam hlam ((hle_iff lamStar lam hpos hlam).mpr hge)⟩
  · rintro ⟨hpos, hmax, huniq⟩
    refine ⟨hpos, fun lam hlam ↦ (hle_iff lam lamStar hlam hpos).mpr (hmax lam hlam),
      fun lam hlam hge ↦ huniq lam hlam ((hle_iff lamStar lam hpos hlam).mp hge)⟩

/-- **Theorem 1 (`m = 3`, radial dependence — divergent maximizer)**: for any two whitened problems
at `m = 3` with equal `‖whitenedResponse Phi y‖`, `IsEBDivergentMax` is identical. -/
theorem isEBDivergentMax_groupLasso_fin_three_depends_only_on_norm {n : ℕ}
    {Phi₁ Phi₂ : Matrix (Fin n) (Fin 3) ℝ} (hPhi₁ : IsWhitened Phi₁) (hPhi₂ : IsWhitened Phi₂)
    (hn : 0 < n) (y₁ y₂ : EuclideanSpace ℝ (Fin n))
    (hnorm : ‖whitenedResponse Phi₁ y₁‖ = ‖whitenedResponse Phi₂ y₂‖) :
    IsEBDivergentMax (marginalLikelihoodGL y₁ Phi₁) ↔
      IsEBDivergentMax (marginalLikelihoodGL y₂ Phi₂) := by
  constructor <;> intro h
  · have hy : ‖whitenedResponse Phi₂ y₂‖ ≤ Real.sqrt 3 := by
      by_contra hlt; push Not at hlt
      obtain ⟨lamStar, ⟨_, _, hmax, _⟩, _⟩ :=
        eb_groupLasso_fin_three_unique_maximizer hPhi₁ hn y₁ (hnorm ▸ hlt)
      exact h.not_exists_maximizer ⟨lamStar, (isEBUniqueMaximizer_iff.mp hmax).1,
        (isEBUniqueMaximizer_iff.mp hmax).2.1⟩
    exact (eb_groupLasso_fin_three_divergent hPhi₂ hn y₂ hy).2
  · have hy : ‖whitenedResponse Phi₁ y₁‖ ≤ Real.sqrt 3 := by
      by_contra hlt; push Not at hlt
      obtain ⟨lamStar, ⟨_, _, hmax, _⟩, _⟩ :=
        eb_groupLasso_fin_three_unique_maximizer hPhi₂ hn y₂ (hnorm.symm ▸ hlt)
      exact h.not_exists_maximizer ⟨lamStar, (isEBUniqueMaximizer_iff.mp hmax).1,
        (isEBUniqueMaximizer_iff.mp hmax).2.1⟩
    exact (eb_groupLasso_fin_three_divergent hPhi₁ hn y₁ hy).2

/-! ### Unified Proposition 4 and Theorem 1 for `m ∈ {1, 3}` -/

/-- **Proposition 4 (`\label{prop: Z_GL quasiconcavity}`, unified `m ∈ {1, 3}`)**: under
`IsWhitened Phi` and `n > 0`, `marginalLikelihoodGL y Phi` is quasiconcave on `(0, ∞)` whenever
`m = 1` or `m = 3`. -/
theorem quasiconcaveOn_marginalLikelihoodGL {n m : ℕ} (hm : m = 1 ∨ m = 3)
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) :
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodGL y Phi) := by
  rcases hm with rfl | rfl
  · exact quasiconcaveOn_marginalLikelihoodGL_fin_one hPhi hn y
  · exact quasiconcaveOn_marginalLikelihoodGL_fin_three hPhi hn y

/-- **Theorem 1 (`\label{theorem: EB group lasso model}`, unified `m ∈ {1, 3}`, ARD branch
`‖ỹ‖_2 ≤ √m`)**: under `IsWhitened Phi` and `n > 0`, if `‖whitenedResponse Phi y‖ ≤ √m`, then
`Z_GL` is strictly increasing on `(0, ∞)` and its empirical Bayes maximizer diverges
(`IsEBDivergentMax`). -/
theorem eb_groupLasso_divergent {n m : ℕ} (hm : m = 1 ∨ m = 3)
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (hy : ‖whitenedResponse Phi y‖ ≤ Real.sqrt (m : ℝ)) :
    StrictMonoOn (marginalLikelihoodGL y Phi) (Ioi 0) ∧
      IsEBDivergentMax (marginalLikelihoodGL y Phi) := by
  rcases hm with rfl | rfl
  · rw [Nat.cast_one, Real.sqrt_one] at hy
    exact eb_groupLasso_fin_one_divergent hPhi hn y hy
  · rw [Nat.cast_ofNat] at hy
    exact eb_groupLasso_fin_three_divergent hPhi hn y hy

/-- **Theorem 1 (`\label{theorem: EB group lasso model}`, unified `m ∈ {1, 3}`, finite maximizer
branch `‖ỹ‖_2 > √m`)**: under `IsWhitened Phi` and `n > 0`, if `√m < ‖whitenedResponse Phi y‖`,
there exists a unique `lamStar > 0` maximizing `Z_GL` on `(0, ∞)`; moreover
`lamStar < √((m + 3) * m * n / (‖ỹ‖_2^2 - m))` and `lamStar` is the unique stationary point of
`Z_GL` on `(0, ∞)`. -/
theorem eb_groupLasso_unique_maximizer {n m : ℕ} (hm : m = 1 ∨ m = 3)
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (hy : Real.sqrt (m : ℝ) < ‖whitenedResponse Phi y‖) :
    let yTilde := whitenedResponse Phi y
    ∃! lamStar : ℝ, 0 < lamStar ∧
      lamStar < Real.sqrt (((m : ℝ) + 3) * (m : ℝ) * (n : ℝ) / (‖yTilde‖ ^ 2 - (m : ℝ))) ∧
      IsEBUniqueMaximizer (marginalLikelihoodGL y Phi) lamStar ∧
      deriv (marginalLikelihoodGL y Phi) lamStar = 0 ∧
      ∀ lam > 0, deriv (marginalLikelihoodGL y Phi) lam = 0 ↔ lam = lamStar := by
  intro yTilde
  rcases hm with rfl | rfl
  · rw [Nat.cast_one, Real.sqrt_one] at hy
    have hbound : (((1 : ℕ) : ℝ) + 3) * ((1 : ℕ) : ℝ) * (n : ℝ) /
        (‖yTilde‖ ^ 2 - ((1 : ℕ) : ℝ)) = 4 * (n : ℝ) / (‖yTilde‖ ^ 2 - 1) := by
      push_cast
      ring
    rw [hbound]
    exact eb_groupLasso_fin_one_unique_maximizer hPhi hn y hy
  · rw [Nat.cast_ofNat] at hy
    have hbound : (((3 : ℕ) : ℝ) + 3) * ((3 : ℕ) : ℝ) * (n : ℝ) /
        (‖yTilde‖ ^ 2 - ((3 : ℕ) : ℝ)) = 18 * (n : ℝ) / (‖yTilde‖ ^ 2 - 3) := by
      push_cast
      ring
    rw [hbound]
    exact eb_groupLasso_fin_three_unique_maximizer hPhi hn y hy

/-- **Theorem 1 (`\label{theorem: EB group lasso model}`, unified `m ∈ {1, 3}`, radial dependence —
finite maximizer)**: for any two whitened problems `(n, Phi₁, y₁)` and `(n, Phi₂, y₂)` with
`m ∈ {1, 3}` and `‖whitenedResponse Phi₁ y₁‖ = ‖whitenedResponse Phi₂ y₂‖`, the empirical Bayes
maximizer predicate `IsEBUniqueMaximizer` is identical. -/
theorem eb_groupLasso_depends_only_on_norm {n m : ℕ} (hm : m = 1 ∨ m = 3)
    {Phi₁ Phi₂ : Matrix (Fin n) (Fin m) ℝ} (hPhi₁ : IsWhitened Phi₁) (hPhi₂ : IsWhitened Phi₂)
    (hn : 0 < n) (y₁ y₂ : EuclideanSpace ℝ (Fin n))
    (hnorm : ‖whitenedResponse Phi₁ y₁‖ = ‖whitenedResponse Phi₂ y₂‖) (lamStar : ℝ) :
    IsEBUniqueMaximizer (marginalLikelihoodGL y₁ Phi₁) lamStar ↔
      IsEBUniqueMaximizer (marginalLikelihoodGL y₂ Phi₂) lamStar := by
  rcases hm with rfl | rfl
  · exact eb_groupLasso_fin_one_depends_only_on_norm hPhi₁ hPhi₂ hn y₁ y₂ hnorm lamStar
  · exact eb_groupLasso_fin_three_depends_only_on_norm hPhi₁ hPhi₂ hn y₁ y₂ hnorm lamStar

/-- **Theorem 1 (`\label{theorem: EB group lasso model}`, unified `m ∈ {1, 3}`, radial dependence —
divergent maximizer)**: for any two whitened problems with `m ∈ {1, 3}` and equal
`‖whitenedResponse Phi y‖`, `IsEBDivergentMax` is identical. -/
theorem isEBDivergentMax_groupLasso_depends_only_on_norm {n m : ℕ} (hm : m = 1 ∨ m = 3)
    {Phi₁ Phi₂ : Matrix (Fin n) (Fin m) ℝ} (hPhi₁ : IsWhitened Phi₁) (hPhi₂ : IsWhitened Phi₂)
    (hn : 0 < n) (y₁ y₂ : EuclideanSpace ℝ (Fin n))
    (hnorm : ‖whitenedResponse Phi₁ y₁‖ = ‖whitenedResponse Phi₂ y₂‖) :
    IsEBDivergentMax (marginalLikelihoodGL y₁ Phi₁) ↔
      IsEBDivergentMax (marginalLikelihoodGL y₂ Phi₂) := by
  rcases hm with rfl | rfl
  · exact isEBDivergentMax_groupLasso_fin_one_depends_only_on_norm hPhi₁ hPhi₂ hn y₁ y₂ hnorm
  · exact isEBDivergentMax_groupLasso_fin_three_depends_only_on_norm hPhi₁ hPhi₂ hn y₁ y₂ hnorm

end Papers.arxiv_2501_11280

end
