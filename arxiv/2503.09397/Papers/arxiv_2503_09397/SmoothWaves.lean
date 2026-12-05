module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.BoundaryTriple
public import Papers.arxiv_2503_09397.TelegraphSolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Smooth Waves, Hilbert-Valued Time Differentiability, and Theorem 2

Hilbert-space time regularity and boundary-control identification for the Duhamel telegraph
solution $u^{f_{\mathrm{v}}}_{\beta}(\cdot, t) \in \mathcal{H} = L^2((0,\infty); \mathbb{C}^n)$:
* Square-integrability of $x \mapsto u^{f_{\mathrm{v}}}_{\beta}(x, t)$ on $(0, \infty)$ and its
  embedding `uBetaVec` into `HalfLineL2 n`, together with support vanishing for $t \le 0$.
* Second-order Taylor remainder bound in $\mathcal{H}$ via `uBetaTTOn` and `wOp` uniform bounds,
  yielding strong $\mathcal{H}$-differentiability on $[0, T]$ (`hasDerivWithinAt_uBetaVec_on`,
  `hasDerivAt_uBetaVec_on_Ioo`, `continuousOn_uBetaVec_on`) and globally on $\mathbb{R}$
  (`hasDerivAt_uBetaVec`, `lemma_3`).
* Extension-by-zero bridge into $\mathrm{Dom}\,L_{\max}$ (`uBetaVec_mem_maxDomain_on`,
  `maxRep_uBetaVec_on`, `evalZero_uBetaVec_on`, `LMaxOp_uBetaVec_on`) and proof of Theorem 2
  (`theorem_2_on`, `theorem_2`) identifying `uBetaVec q fv` as the unique solution of the
  boundary-control system $\alpha^T_{\mathrm{v}}$ (and $\alpha^T$ under $\Lambda^T$).

## Main declarations

* `Papers.arxiv_2503_09397.memLp_uBeta_halfLine`,
  `Papers.arxiv_2503_09397.memLp_uBeta_of_isSmoothControlOn`,
  `Papers.arxiv_2503_09397.uBetaVec`, `Papers.arxiv_2503_09397.coeFn_uBetaVec`,
  `Papers.arxiv_2503_09397.uBetaVec_eq_zero_of_nonpos`,
  `Papers.arxiv_2503_09397.uBetaVec_zero`.
* `Papers.arxiv_2503_09397.uBetaVec_taylor_bound_on`,
  `Papers.arxiv_2503_09397.taylor_l2_estimate_uBeta_on`,
  `Papers.arxiv_2503_09397.hasDerivWithinAt_uBetaVec_on`,
  `Papers.arxiv_2503_09397.hasDerivAt_uBetaVec_on_Ioo`,
  `Papers.arxiv_2503_09397.continuousOn_uBetaVec_on`,
  `Papers.arxiv_2503_09397.hasDerivAt_uBetaVec`,
  `Papers.arxiv_2503_09397.lemma_3`.
* `Papers.arxiv_2503_09397.uBetaVec_mem_maxDomain_on`,
  `Papers.arxiv_2503_09397.maxRep_uBetaVec_on`,
  `Papers.arxiv_2503_09397.evalZero_uBetaVec_on`,
  `Papers.arxiv_2503_09397.LMaxOp_uBetaVec_on`,
  `Papers.arxiv_2503_09397.theorem_2_on`,
  `Papers.arxiv_2503_09397.theorem_2`,
  `Papers.arxiv_2503_09397.isAlphaSolutionOn_uBetaVec_on`,
  `Papers.arxiv_2503_09397.isAlphaSolutionOn_uBetaVec`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`):
  Section 4, Theorem 2 (`\label{theorem 2}`, lines 630--636),
  Lemma 3 (lines 638--675), and the $\alpha^T$ consequence in Corollary 1 (lines 679--680).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

/-! ### 1. Half-Line $L^2((0,\infty); \mathbb{C}^n)$ Embedding `uBetaVec` -/

/-- For a locally summable potential `q` and a control `fv` continuous on `[0, t]` (when `0 ≤ t`),
the spatial slice `x ↦ uBeta q fv x t` belongs to $L^2((0, \infty); \mathbb{C}^n)$. -/
theorem memLp_uBeta_halfLine {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {fv : ℝ → Vec n} {t : ℝ} (hfv : 0 ≤ t → ContinuousOn fv (Icc 0 t)) :
    MemLp (fun x ↦ uBeta q fv x t) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  rcases le_or_gt t 0 with ht | ht
  · refine (MemLp.zero (α := ℝ) (ε := Vec n) (p := 2)
        (μ := volume.restrict (Ioi (0 : ℝ)))).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (uBeta_of_gt q fv (ht.trans_lt hx)).symm
  · have hc : ContinuousOn fv (Icc 0 t) := hfv ht.le
    let F : ℝ → Vec n := fun x ↦ fv (t - x) + ∫ s in x..t, wOp q x s (fv (t - s))
    have hF_lead : ContinuousOn (fun x ↦ fv (t - x)) (Icc 0 t) :=
      hc.comp (continuous_const.sub continuous_id).continuousOn
        fun x hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self t hx.1⟩
    have hF_int : ContinuousOn (fun x ↦ ∫ s in x..t, wOp q x s (fv (t - s))) (Icc 0 t) :=
      (continuousOn_volterra_integral (continuousOn_wOp hq t) hc).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx.1, hx.2, le_rfl⟩
    have hF_cont : ContinuousOn F (Icc 0 t) := hF_lead.add hF_int
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) := ⟨by simp⟩
    have hF_Ioo : MemLp F 2 (volume.restrict (Ioo 0 t)) :=
      MemLp.of_bound ((hF_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        M (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
              exact hM x (Ioo_subset_Icc_self hx))
    have hsub : Ioo 0 t ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hx.1
    have hF_ind : MemLp ((Ioo 0 t).indicator F) 2 (volume.restrict (Ioi (0 : ℝ))) := by
      rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
        Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.2 hsub]
      exact hF_Ioo
    refine hF_ind.ae_eq ?_
    have hnet : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≠ t :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnet] with x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : x ∈ Ioo 0 t := ⟨hx, hlt⟩
      rw [indicator_of_mem hmem, uBeta_of_le q fv hlt.le,
        zeroExtendHalfLine_of_nonneg fv (sub_nonneg.mpr hlt.le)]
      dsimp only [F]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hlt.le] at hs
      rw [zeroExtendHalfLine_of_nonneg fv (sub_nonneg.mpr hs.2)]
    · have hnot : x ∉ Ioo 0 t := fun h ↦ not_lt.mpr hgt.le h.2
      rw [indicator_of_notMem hnot, uBeta_of_gt q fv hgt]

/-- Square-integrability on $(0, \infty)$ of `x ↦ uBeta q fv x t` for a finite-horizon smooth
control `IsSmoothControlOn T fv` and `t ≤ T`. -/
theorem memLp_uBeta_of_isSmoothControlOn {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ≤ T) :
    MemLp (fun x ↦ uBeta q fv x t) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  memLp_uBeta_halfLine hq fun _ ↦ hfv.1.continuousOn.mono (Icc_subset_Icc_right ht)

/-- Square-integrability on $(0, \infty)$ of `x ↦ uBeta q fv x t` for a smooth control
`IsSmoothControl fv` at any time `t : ℝ`. -/
theorem memLp_uBeta_of_isSmoothControl {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) (t : ℝ) :
    MemLp (fun x ↦ uBeta q fv x t) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  memLp_uBeta_of_isSmoothControlOn hq (hfv.isSmoothControlOn t) le_rfl

/-- Hilbert-space trajectory $t \mapsto u^{f_{\mathrm{v}}}_{\beta}(\cdot, t)$ in
`HalfLineL2 n`, defaulting to `0` when the spatial slice is not in $L^2((0,\infty); \mathbb{C}^n)$.
-/
def uBetaVec {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (t : ℝ) : HalfLineL2 n :=
  @dite _ (MemLp (fun x ↦ uBeta q fv x t) 2 (volume.restrict (Ioi (0 : ℝ))))
    (Classical.propDecidable _) (fun h ↦ h.toLp (fun x ↦ uBeta q fv x t)) (fun _ ↦ 0)

theorem uBetaVec_def {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (t : ℝ) :
    uBetaVec q fv t =
      @dite _ (MemLp (fun x ↦ uBeta q fv x t) 2 (volume.restrict (Ioi (0 : ℝ))))
        (Classical.propDecidable _) (fun h ↦ h.toLp (fun x ↦ uBeta q fv x t)) (fun _ ↦ 0) := by
  rfl

/-- Almost-everywhere identification of `uBetaVec q fv t` with `x ↦ uBeta q fv x t` on
$(0, \infty)$ whenever the spatial slice is in $L^2((0,\infty); \mathbb{C}^n)$. -/
theorem coeFn_uBetaVec {n : ℕ} {q : ℝ → Mat n} {fv : ℝ → Vec n} {t : ℝ}
    (h : MemLp (fun x ↦ uBeta q fv x t) 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (uBetaVec q fv t : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ uBeta q fv x t := by
  rw [uBetaVec_def, dite_eq_left h]
  exact h.coeFn_toLp

theorem coeFn_uBetaVec_of_isSmoothControlOn {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ≤ T) :
    (uBetaVec q fv t : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ uBeta q fv x t :=
  coeFn_uBetaVec (memLp_uBeta_of_isSmoothControlOn hq hfv ht)

theorem coeFn_uBetaVec_of_isSmoothControl {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) (t : ℝ) :
    (uBetaVec q fv t : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ uBeta q fv x t :=
  coeFn_uBetaVec (memLp_uBeta_of_isSmoothControl hq hfv t)

/-- Causality of the Hilbert-valued wave: `uBetaVec q fv t = 0` for all `t ≤ 0`. -/
theorem uBetaVec_eq_zero_of_nonpos {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n)
    {t : ℝ} (ht : t ≤ 0) : uBetaVec q fv t = 0 := by
  have hae : (fun x ↦ uBeta q fv x t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact uBeta_of_gt q fv (ht.trans_lt hx)
  have hmem : MemLp (fun x ↦ uBeta q fv x t) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (MemLp.zero (α := ℝ) (ε := Vec n) (p := 2)
      (μ := volume.restrict (Ioi (0 : ℝ)))).ae_eq hae.symm
  apply Lp.ext
  exact (coeFn_uBetaVec hmem).trans
    (hae.trans (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))).symm)

@[simp, grind =]
theorem uBetaVec_zero {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) : uBetaVec q fv 0 = 0 :=
  uBetaVec_eq_zero_of_nonpos q fv le_rfl

private lemma uBetaVec_eq_of_uBeta_ae_eq {n : ℕ} {q : ℝ → Mat n} {fv₁ fv₂ : ℝ → Vec n} {t : ℝ}
    (h1 : MemLp (fun x ↦ uBeta q fv₁ x t) 2 (volume.restrict (Ioi (0 : ℝ))))
    (hae : (fun x ↦ uBeta q fv₁ x t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ uBeta q fv₂ x t) :
    uBetaVec q fv₁ t = uBetaVec q fv₂ t := by
  have h2 : MemLp (fun x ↦ uBeta q fv₂ x t) 2 (volume.restrict (Ioi (0 : ℝ))) := h1.ae_eq hae
  exact Lp.ext ((coeFn_uBetaVec h1).trans (hae.trans (coeFn_uBetaVec h2).symm))

private lemma smoothControlOn_derivWithin2 {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    IsSmoothControlOn T
      (derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)) := by
  have h := hfv.derivWithin_Iic.derivWithin_Iic
  rwa [zeroExtendHalfLine_derivWithin_Iic_eq] at h

private lemma halfLineL2_norm_le_of_supp_Ioo {n : ℕ} {u : HalfLineL2 n} {f : ℝ → Vec n}
    (hae : (u : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] f) {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hsupp : ∀ x, B < x → f x = 0)
    (hbd : ∀ x ∈ Ioo 0 B, ‖f x‖ ≤ R) :
    ‖u‖ ≤ Real.sqrt B * R := by
  have hint_u : Integrable (fun x ↦ ‖(u : ℝ → Vec n) x‖ ^ 2) (volume.restrict (Ioi (0 : ℝ))) := by
    refine (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) u u)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa only [Complex.reCLM_apply, RCLike.re_to_complex] using
      inner_self_eq_norm_sq (𝕜 := ℂ) ((u : ℝ → Vec n) x)
  have hint_f : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
    hint_u.congr (hae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hnorm_sq : ‖u‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2 := by
    have h0 : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by
      simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    rw [h0, L2.inner_def]
    refine (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u u)).symm.trans ?_
    refine MeasureTheory.integral_congr_ae (hae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Complex.reCLM_apply]
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (f x)
  have hne : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≠ B :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have h_ind : (fun x ↦ ‖f x‖ ^ 2) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioo 0 B).indicator (fun x ↦ ‖f x‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with x hx hne_x
    rcases lt_or_gt_of_ne hne_x with hlt | hgt
    · have hmem : x ∈ Ioo 0 B := ⟨hx, hlt⟩
      rw [indicator_of_mem hmem]
    · have hnot : x ∉ Ioo 0 B := fun h ↦ not_lt.mpr hgt.le h.2
      rw [indicator_of_notMem hnot, hsupp x hgt, norm_zero, zero_pow two_ne_zero]
  have hsub : Ioo 0 B ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hx.1
  have h_eq_Ioo : ‖u‖ ^ 2 = ∫ x in Ioo 0 B, ‖f x‖ ^ 2 := by
    rw [hnorm_sq, integral_congr_ae h_ind, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 hsub]
  have hint_Ioo : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo 0 B) volume := by
    simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.2 hsub]
      using hint_f.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h_le_const : ∫ x in Ioo 0 B, ‖f x‖ ^ 2 ≤ ∫ _ in Ioo (0 : ℝ) B, R ^ 2 := by
    refine setIntegral_mono_on hint_Ioo (integrableOn_const (hs := by simp)) measurableSet_Ioo
      fun x hx ↦ ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd x hx) 2
  have h_const : ∫ _ in Ioo (0 : ℝ) B, R ^ 2 = B * R ^ 2 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hB, smul_eq_mul]
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt B * R) ^ 2 := by
    calc ‖u‖ ^ 2 = ∫ x in Ioo 0 B, ‖f x‖ ^ 2 := h_eq_Ioo
      _ ≤ B * R ^ 2 := h_le_const.trans_eq h_const
      _ = (Real.sqrt B * R) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).mp hsq

/-! ### 2. Taylor Second-Order Estimate and Lemma 3 -/

private lemma norm_sub_sub_smul_deriv_le_of_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b M : ℝ} {g g' g'' : ℝ → E}
    (hg_cont : ContinuousOn g (Icc a b)) (hg'_cont : ContinuousOn g' (Icc a b))
    (hg_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s)
    (hg'_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt g' (g'' s) (Icc a b) s)
    (hg''_bd : ∀ s ∈ Icc a b, ‖g'' s‖ ≤ M) {t y : ℝ} (ht : t ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖g y - g t - (y - t) • g' t‖ ≤ (M / 2) * |y - t| ^ 2 := by
  have hlip : ∀ s ∈ uIcc t y, ‖g' s - g' t‖ ≤ M * |s - t| := fun s hs ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hg'_deriv hg''_bd ht
        (uIcc_subset_Icc ht hy hs)
  have hftc_le : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ∫ s in u..v, g' s = g v - g u := fun {u v} hu hv huv ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hg_cont.mono (Icc_subset_Icc hu.1 hv.2))
      (fun s hs ↦ (hg_deriv s ⟨hu.1.trans hs.1.le, hs.2.le.trans hv.2⟩).hasDerivAt
        (Icc_mem_nhds (hu.1.trans_lt hs.1) (hs.2.trans_le hv.2)))
      ((hg'_cont.mono (Icc_subset_Icc hu.1 hv.2)).intervalIntegrable_of_Icc huv)
  have hftc : g y - g t = ∫ s in t..y, g' s := by
    rcases le_total t y with hty | hyt
    · exact (hftc_le ht hy hty).symm
    · rw [intervalIntegral.integral_symm, hftc_le hy ht hyt, neg_sub]
  have hsub_eq : g y - g t - (y - t) • g' t = ∫ s in t..y, (g' s - g' t) := by
    have hi_g' : IntervalIntegrable g' volume t y :=
      (hg'_cont.mono (uIcc_subset_Icc ht hy)).intervalIntegrable
    rw [hftc, ← intervalIntegral.integral_const (a := t) (b := y) (c := g' t),
      ← intervalIntegral.integral_sub hi_g' intervalIntegrable_const]
  have hi_norm : IntervalIntegrable (fun s ↦ ‖g' s - g' t‖) volume t y :=
    ((hg'_cont.mono (uIcc_subset_Icc ht hy)).sub continuousOn_const).norm.intervalIntegrable
  have hi_abs : IntervalIntegrable (fun s ↦ M * |s - t|) volume t y :=
    (continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable t y
  have hmono : ∫ s in Ι t y, ‖g' s - g' t‖ ≤ ∫ s in Ι t y, M * |s - t| :=
    setIntegral_mono_on hi_norm.def' hi_abs.def' measurableSet_uIoc
      fun s hs ↦ hlip s (uIoc_subset_uIcc hs)
  have hint_abs : ∫ s in Ι t y, M * |s - t| = (M / 2) * |y - t| ^ 2 := by
    have hpow : ∀ {u v : ℝ}, u ≤ v → ∫ s in u..v, (s - u) = (v - u) ^ 2 / 2 := fun {u v} huv ↦ by
      have hd : ∀ s ∈ uIcc u v,
          HasDerivAt (fun r : ℝ ↦ (r - u) ^ 2 / 2) (s - u) s := fun s _ ↦ by
        have hs1 : HasDerivAt (fun r : ℝ ↦ r - u) 1 s := (hasDerivAt_id s).sub_const u
        have hs2 : HasDerivAt (fun r : ℝ ↦ (r - u) * (r - u)) (1 * (s - u) + (s - u) * 1) s :=
          hs1.mul hs1
        have hdiv := hs2.div_const 2
        simp_rw [← pow_two] at hdiv
        refine hdiv.congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable u v)]
      ring
    have hpow_rev : ∀ {u v : ℝ}, u ≤ v → ∫ s in u..v, (v - s) = (v - u) ^ 2 / 2 :=
      fun {u v} huv ↦ by
        have hd : ∀ s ∈ uIcc u v,
            HasDerivAt (fun r : ℝ ↦ -((v - r) ^ 2 / 2)) (v - s) s := fun s _ ↦ by
          have hs1 : HasDerivAt (fun r : ℝ ↦ v - r) (-1) s := (hasDerivAt_id s).const_sub v
          have hs2 : HasDerivAt (fun r : ℝ ↦ (v - r) * (v - r))
              ((-1) * (v - s) + (v - s) * (-1)) s := hs1.mul hs1
          have hdiv := (hs2.div_const 2).neg
          simp_rw [← pow_two] at hdiv
          refine hdiv.congr_deriv ?_
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.sub continuous_id).intervalIntegrable u v)]
        ring
    rcases le_total t y with hty | hyt
    · rw [uIoc_of_le hty, ← intervalIntegral.integral_of_le hty]
      have hcongr : ∫ s in t..y, M * |s - t| = M * ∫ s in t..y, (s - t) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hty] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      rw [hcongr, hpow hty, abs_of_nonneg (sub_nonneg.mpr hty)]; ring
    · rw [uIoc_comm, uIoc_of_le hyt, ← intervalIntegral.integral_of_le hyt]
      have hcongr : ∫ s in y..t, M * |s - t| = M * ∫ s in y..t, (t - s) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hyt] at hs; rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      rw [hcongr, hpow_rev hyt, abs_of_nonpos (sub_nonpos.mpr hyt), neg_sub]; ring
  rw [hsub_eq]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (hmono.trans_eq hint_abs)

private lemma norm_uBetaTTOn_le {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 ≤ T) {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) :
    let g'' := derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)
    let Mf'' := sSup ((fun τ ↦ ‖g'' τ‖) '' Icc 0 T)
    let Mw := sSup ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T)
    0 ≤ Mf'' ∧ 0 ≤ Mw ∧
      ∀ x ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ‖uBetaTTOn T q fv x s‖ ≤ Mf'' * (1 + T * Mw) := by
  intro g'' Mf'' Mw
  have hg''_cont : ContinuousOn g'' (Icc 0 T) := by
    have hc := (smoothControlOn_derivWithin2 hfv).contDiffOn_zeroExtendHalfLine_Iic.continuousOn
    rw [zeroExtendHalfLine_derivWithin_derivWithin_Iic_eq] at hc
    exact hc.mono Icc_subset_Iic_self
  have hbdd_f : BddAbove ((fun τ ↦ ‖g'' τ‖) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hg''_cont.norm).bddAbove
  have hbdd_w : BddAbove ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T) :=
    ((isCompact_spacetimeTri T).image_of_continuousOn ((continuousOn_wOp hq T).norm)).bddAbove
  have hMf_nn : 0 ≤ Mf'' :=
    (norm_nonneg (g'' 0)).trans (le_csSup hbdd_f ⟨0, left_mem_Icc.mpr hT, rfl⟩)
  have hMw_nn : 0 ≤ Mw :=
    (norm_nonneg (wOp q 0 0)).trans (le_csSup hbdd_w ⟨(0, 0), ⟨le_rfl, le_rfl, hT⟩, rfl⟩)
  refine ⟨hMf_nn, hMw_nn, fun x hx s hs ↦ ?_⟩
  rcases lt_or_ge s x with hlt | hle
  · rw [uBetaTTOn_of_gt T q fv hlt, norm_zero]
    exact mul_nonneg hMf_nn (by positivity)
  · have hf_le : ∀ τ ∈ Icc 0 T, ‖g'' τ‖ ≤ Mf'' := fun τ hτ ↦ le_csSup hbdd_f ⟨τ, hτ, rfl⟩
    have hw_le : ∀ σ ∈ Icc x s, ‖wOp q x σ‖ ≤ Mw := fun σ hσ ↦
      le_csSup hbdd_w ⟨(x, σ), ⟨hx.1, hσ.1, hσ.2.trans hs.2⟩, rfl⟩
    have hslice : ContinuousOn (fun σ : ℝ ↦ (x, σ)) (Icc x s) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hg_sub : ContinuousOn (fun σ ↦ g'' (s - σ)) (Icc x s) :=
      hg''_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun σ hσ ↦ ⟨sub_nonneg.mpr hσ.2, by linarith [hx.1, hσ.1, hs.2]⟩
    have hi_int : IntervalIntegrable (fun σ ↦ wOp q x σ (g'' (s - σ))) volume x s :=
      (((continuousOn_wOp hq T).comp hslice
        fun _ hσ ↦ ⟨hx.1, hσ.1, hσ.2.trans hs.2⟩).clm_apply hg_sub).intervalIntegrable_of_Icc hle
    have hnorm_int : ‖∫ σ in x..s, wOp q x σ (g'' (s - σ))‖ ≤ (s - x) * (Mw * Mf'') := by
      refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
      have hconst := intervalIntegral.integral_mono_on hle hi_int.norm
        (intervalIntegrable_const (c := Mw * Mf'')) fun σ hσ ↦ ?_
      · refine hconst.trans ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
      · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul (hw_le σ hσ)
          (hf_le (s - σ) ⟨sub_nonneg.mpr hσ.2, by linarith [hx.1, hσ.1, hs.2]⟩)
          (norm_nonneg _) hMw_nn
    have hlead : ‖g'' (s - x)‖ ≤ Mf'' :=
      hf_le (s - x) ⟨sub_nonneg.mpr hle, by linarith [hx.1, hs.2]⟩
    have hsx : s - x ≤ T := by linarith [hx.1, hs.2]
    have h1 : ‖uBetaTTOn T q fv x s‖ ≤ Mf'' + (s - x) * (Mw * Mf'') := by
      rw [uBetaTTOn_of_le T q fv hle]
      exact (norm_add_le _ _).trans (add_le_add hlead hnorm_int)
    calc ‖uBetaTTOn T q fv x s‖ ≤ Mf'' + (s - x) * (Mw * Mf'') := h1
      _ ≤ Mf'' + T * (Mw * Mf'') := by gcongr
      _ = Mf'' * (1 + T * Mw) := by ring

/-- Second-order Taylor remainder estimate in `HalfLineL2 n` for `t ↦ uBetaVec q fv t` on
`[0, T]` (used to prove strong $L^2$ time differentiability in Lemma 3). -/
theorem uBetaVec_taylor_bound_on {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 ≤ T) {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      ‖uBetaVec q fv s - uBetaVec q fv t -
          (s - t) • uBetaVec q (derivWithin (zeroExtendHalfLine fv) (Iic T)) t‖ ≤
        C * |s - t| ^ 2 := by
  let g'' := derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)
  let Mf'' := sSup ((fun τ ↦ ‖g'' τ‖) '' Icc 0 T)
  let Mw := sSup ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T)
  let M := Mf'' * (1 + T * Mw)
  obtain ⟨hMf_nn, hMw_nn, hM_bd⟩ := norm_uBetaTTOn_le hq hT hfv
  have hM_nn : 0 ≤ M := mul_nonneg hMf_nn (by positivity)
  refine ⟨Real.sqrt T * (M / 2), mul_nonneg (Real.sqrt_nonneg _) (by positivity),
    fun t ht s hs ↦ ?_⟩
  let fv' := derivWithin (zeroExtendHalfLine fv) (Iic T)
  let u_diff : HalfLineL2 n := uBetaVec q fv s - uBetaVec q fv t - (s - t) • uBetaVec q fv' t
  let f_diff : ℝ → Vec n := fun x ↦ uBeta q fv x s - uBeta q fv x t - (s - t) • uBetaTOn T q fv x t
  have hae : (u_diff : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] f_diff := by
    have h6 : (uBetaVec q fv' t : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun x ↦ uBeta q fv' x t :=
      coeFn_uBetaVec_of_isSmoothControlOn hq hfv.derivWithin_Iic ht.2
    filter_upwards [Lp.coeFn_sub (uBetaVec q fv s - uBetaVec q fv t) ((s - t) • uBetaVec q fv' t),
      Lp.coeFn_sub (uBetaVec q fv s) (uBetaVec q fv t),
      Lp.coeFn_smul (s - t) (uBetaVec q fv' t),
      coeFn_uBetaVec_of_isSmoothControlOn hq hfv hs.2,
      coeFn_uBetaVec_of_isSmoothControlOn hq hfv ht.2, h6] with x h1 h2 h3 h4 h5 h6x
    dsimp only [u_diff, f_diff]
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6x, uBetaTOn_def]
  have hsupp : ∀ x, T < x → f_diff x = 0 := fun x hx ↦ by
    simp only [f_diff, hfv.uBeta_of_ge q (hs.2.trans hx.le), hfv.uBeta_of_ge q (ht.2.trans hx.le),
      hfv.uBetaTOn_of_ge q (ht.2.trans hx.le), sub_zero, smul_zero]
  have hbd : ∀ x ∈ Ioo 0 T, ‖f_diff x‖ ≤ (M / 2) * |s - t| ^ 2 := fun x hx ↦ by
    have hx0 : 0 ≤ x := hx.1.le
    have h_u : ContinuousOn (fun τ ↦ uBeta q fv x τ) (Icc 0 T) :=
      (hfv.continuousOn_uBeta hq).comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hτ ↦ ⟨hx0, hτ.2⟩
    have h_u' : ContinuousOn (fun τ ↦ uBetaTOn T q fv x τ) (Icc 0 T) :=
      (hfv.continuousOn_uBetaTOn hq).comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hτ ↦ ⟨hx0, hτ.2⟩
    exact norm_sub_sub_smul_deriv_le_of_Icc h_u h_u'
      (fun τ hτ ↦ (hfv.hasDerivWithinAt_uBeta_t_Iic hq hT hx0 hτ.2).mono Icc_subset_Iic_self)
      (fun τ hτ ↦ (hfv.hasDerivWithinAt_uBetaTOn_t_Iic hq hT hx0 hτ.2).mono Icc_subset_Iic_self)
      (fun τ hτ ↦ hM_bd x (Ioo_subset_Icc_self hx) τ hτ) ht hs
  have hnorm := halfLineL2_norm_le_of_supp_Ioo hae hT (mul_nonneg (by positivity) (sq_nonneg _))
    hsupp hbd
  simpa only [mul_assoc] using hnorm

/-- Explicit $L^2((0,\infty); \mathbb{C}^n)$ difference-quotient estimate for Lemma 3:
the $L^2$ error of the finite difference `(u(·, t+h) - u(·, t))/h` against `u_t(·, t)` is
$O(|h|)$ bounded in terms of `T`, `‖f''‖_{C([0,T])}`, and `‖w‖_{C(\Delta_T)}`. -/
theorem taylor_l2_estimate_uBeta_on {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 ≤ T) {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv)
    {t h : ℝ} (ht : t ∈ Icc 0 T) (hth : t + h ∈ Icc 0 T) (hh : h ≠ 0) :
    let g'' := derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)
    let Mf'' := sSup ((fun τ ↦ ‖g'' τ‖) '' Icc 0 T)
    let Mw := sSup ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T)
    ‖(h⁻¹ : ℂ) • (uBetaVec q fv (t + h) - uBetaVec q fv t) -
        uBetaVec q (derivWithin (zeroExtendHalfLine fv) (Iic T)) t‖ ≤
      (Real.sqrt T / 2) * (Mf'' * (1 + T * Mw)) * |h| := by
  intro g'' Mf'' Mw
  let M := Mf'' * (1 + T * Mw)
  obtain ⟨hMf_nn, hMw_nn, hM_bd⟩ := norm_uBetaTTOn_le hq hT hfv
  have hM_nn : 0 ≤ M := mul_nonneg hMf_nn (by positivity)
  let fv' := derivWithin (zeroExtendHalfLine fv) (Iic T)
  let q_diff : HalfLineL2 n :=
    (h⁻¹ : ℂ) • (uBetaVec q fv (t + h) - uBetaVec q fv t) - uBetaVec q fv' t
  let f_diff : ℝ → Vec n := fun x ↦
    (h⁻¹ : ℝ) • (uBeta q fv x (t + h) - uBeta q fv x t) - uBetaTOn T q fv x t
  have hae : (q_diff : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] f_diff := by
    have h6 : (uBetaVec q fv' t : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun x ↦ uBeta q fv' x t :=
      coeFn_uBetaVec_of_isSmoothControlOn hq hfv.derivWithin_Iic ht.2
    filter_upwards [Lp.coeFn_sub ((h⁻¹ : ℂ) • (uBetaVec q fv (t + h) - uBetaVec q fv t))
        (uBetaVec q fv' t),
      Lp.coeFn_smul (h⁻¹ : ℂ) (uBetaVec q fv (t + h) - uBetaVec q fv t),
      Lp.coeFn_sub (uBetaVec q fv (t + h)) (uBetaVec q fv t),
      coeFn_uBetaVec_of_isSmoothControlOn hq hfv hth.2,
      coeFn_uBetaVec_of_isSmoothControlOn hq hfv ht.2, h6] with x h1 h2 h3 h4 h5 h6x
    dsimp only [q_diff, f_diff]
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6x, uBetaTOn_def,
      ← Complex.ofReal_inv, Complex.coe_smul]
  have hsupp : ∀ x, T < x → f_diff x = 0 := fun x hx ↦ by
    simp only [f_diff, hfv.uBeta_of_ge q (hth.2.trans hx.le), hfv.uBeta_of_ge q (ht.2.trans hx.le),
      hfv.uBetaTOn_of_ge q (ht.2.trans hx.le), sub_zero, smul_zero]
  have hbd : ∀ x ∈ Ioo 0 T, ‖f_diff x‖ ≤ (M / 2) * |h| := fun x hx ↦ by
    have hx0 : 0 ≤ x := hx.1.le
    have h_u : ContinuousOn (fun τ ↦ uBeta q fv x τ) (Icc 0 T) :=
      (hfv.continuousOn_uBeta hq).comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hτ ↦ ⟨hx0, hτ.2⟩
    have h_u' : ContinuousOn (fun τ ↦ uBetaTOn T q fv x τ) (Icc 0 T) :=
      (hfv.continuousOn_uBetaTOn hq).comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hτ ↦ ⟨hx0, hτ.2⟩
    have htay := norm_sub_sub_smul_deriv_le_of_Icc h_u h_u'
      (fun τ hτ ↦ (hfv.hasDerivWithinAt_uBeta_t_Iic hq hT hx0 hτ.2).mono Icc_subset_Iic_self)
      (fun τ hτ ↦ (hfv.hasDerivWithinAt_uBetaTOn_t_Iic hq hT hx0 hτ.2).mono Icc_subset_Iic_self)
      (fun τ hτ ↦ hM_bd x (Ioo_subset_Icc_self hx) τ hτ) ht hth
    have h_eq : f_diff x = (h⁻¹ : ℝ) •
        (uBeta q fv x (t + h) - uBeta q fv x t - h • uBetaTOn T q fv x t) := by
      dsimp only [f_diff]
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ hh, one_smul]
    rw [h_eq, norm_smul, Real.norm_eq_abs, abs_inv]
    simp only [add_sub_cancel_left] at htay
    calc |h|⁻¹ * ‖uBeta q fv x (t + h) - uBeta q fv x t - h • uBetaTOn T q fv x t‖
        ≤ |h|⁻¹ * ((M / 2) * |h| ^ 2) := mul_le_mul_of_nonneg_left htay (by positivity)
      _ = (M / 2) * |h| := by
          rw [sq]; field_simp [abs_ne_zero.mpr hh]
  have hnorm := halfLineL2_norm_le_of_supp_Ioo hae hT (mul_nonneg (by positivity) (abs_nonneg _))
    hsupp hbd
  calc ‖q_diff‖ ≤ Real.sqrt T * ((M / 2) * |h|) := hnorm
    _ = (Real.sqrt T / 2) * M * |h| := by ring

/-- Strong $\mathcal{H}$-differentiability on `[0, T]` of `t ↦ uBetaVec q fv t` for a
finite-horizon smooth control `IsSmoothControlOn T fv`. -/
theorem hasDerivWithinAt_uBetaVec_on {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (uBetaVec q fv)
      (uBetaVec q (derivWithin (zeroExtendHalfLine fv) (Iic T)) t) (Icc 0 T) t := by
  obtain ⟨C, hC0, htay⟩ := uBetaVec_taylor_bound_on hq (ht.1.trans ht.2) hfv
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy hdist ↦ ?_⟩
  have hy_mem : y ∈ Icc 0 T := hy.1
  have hy_ne : y ≠ t := hy.2
  rw [Real.dist_eq] at hdist
  have hsub_ne : y - t ≠ 0 := sub_ne_zero.mpr hy_ne
  rw [dist_eq_norm, slope_def_module]
  have h_eq : (y - t)⁻¹ • (uBetaVec q fv y - uBetaVec q fv t) -
        uBetaVec q (derivWithin (zeroExtendHalfLine fv) (Iic T)) t =
      (y - t)⁻¹ • (uBetaVec q fv y - uBetaVec q fv t -
        (y - t) • uBetaVec q (derivWithin (zeroExtendHalfLine fv) (Iic T)) t) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hsub_ne, one_smul]
  rw [h_eq, norm_smul, Real.norm_eq_abs, abs_inv]
  have h1 : |y - t|⁻¹ * ‖uBetaVec q fv y - uBetaVec q fv t -
        (y - t) • uBetaVec q (derivWithin (zeroExtendHalfLine fv) (Iic T)) t‖ ≤ C * |y - t| := by
    calc |y - t|⁻¹ * _ ≤ |y - t|⁻¹ * (C * |y - t| ^ 2) :=
          mul_le_mul_of_nonneg_left (htay t ht y hy_mem) (by positivity)
      _ = C * |y - t| := by rw [sq]; field_simp [abs_ne_zero.mpr hsub_ne]
  calc _ ≤ C * |y - t| := h1
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdist.le hC0
    _ < ε := by
        have hlt : C < C + 1 := lt_add_one C
        calc C * (ε / (C + 1)) = (C / (C + 1)) * ε := by ring
          _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr hlt) hε
          _ = ε := one_mul ε

/-- Continuity of `t ↦ uBetaVec q fv t` on `[0, T]` in `HalfLineL2 n`. -/
theorem continuousOn_uBetaVec_on {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    ContinuousOn (uBetaVec q fv) (Icc 0 T) :=
  fun _ ht ↦ (hasDerivWithinAt_uBetaVec_on hq hfv ht).continuousWithinAt

/-- Interior strong $\mathcal{H}$-differentiability on `(0, T)` of `t ↦ uBetaVec q fv t`
with derivative `uBetaVec q (deriv (zeroExtendHalfLine fv)) t`. -/
theorem hasDerivAt_uBetaVec_on_Ioo {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (uBetaVec q fv) (uBetaVec q (deriv (zeroExtendHalfLine fv)) t) t := by
  have hd := (hasDerivWithinAt_uBetaVec_on hq hfv (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have heq : uBetaVec q (derivWithin (zeroExtendHalfLine fv) (Iic T)) t =
      uBetaVec q (deriv (zeroExtendHalfLine fv)) t := by
    refine uBetaVec_eq_of_uBeta_ae_eq
      (memLp_uBeta_of_isSmoothControlOn hq hfv.derivWithin_Iic ht.2.le) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact uBetaTOn_eq_uBetaT_of_lt q hfv hx.le (by linarith [mem_Ioi.mp hx, ht.2])
  rwa [heq] at hd

/-- **Lemma 3**: for $q \in L_{1,\mathrm{loc}}([0,\infty); \mathbb{M}^n_{\mathbb{C}})$ and a
smooth control $f_{\mathrm{v}} \in C^\infty([0,\infty); \mathbb{C}^n)$ vanishing near $0$, the
$\mathcal{H}$-valued wave $t \mapsto u^{f_{\mathrm{v}}}_{\beta}(\cdot, t)$ is everywhere
differentiable in `HalfLineL2 n` with derivative `uBetaVec q (deriv (zeroExtendHalfLine fv)) t`. -/
theorem hasDerivAt_uBetaVec {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) (t : ℝ) :
    HasDerivAt (uBetaVec q fv) (uBetaVec q (deriv (zeroExtendHalfLine fv)) t) t := by
  rcases le_or_gt t 0 with ht | ht
  · obtain ⟨δ, hδ, hz⟩ := zeroExtendHalfLine_eq_zero_of_le hfv
    have hzero_vec : ∀ s < δ, uBetaVec q fv s = 0 := fun s hs ↦ by
      rcases le_or_gt s 0 with hs0 | hs0
      · exact uBetaVec_eq_zero_of_nonpos q fv hs0
      · apply Lp.ext
        refine (coeFn_uBetaVec_of_isSmoothControl hq hfv s).trans ?_
        refine (?_ : (fun x ↦ uBeta q fv x s) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0).trans
          (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact uBeta_eq_zero_of_le_add q hz (by linarith [mem_Ioi.mp hx, hs])
    have hev : uBetaVec q fv =ᶠ[𝓝 t] fun _ ↦ (0 : HalfLineL2 n) := by
      filter_upwards [Iio_mem_nhds (ht.trans_lt hδ)] with s hs
      exact hzero_vec s hs
    have hderiv0 := (hasDerivAt_const t (0 : HalfLineL2 n)).congr_of_eventuallyEq hev
    rwa [← uBetaVec_eq_zero_of_nonpos q (deriv (zeroExtendHalfLine fv)) ht] at hderiv0
  · exact hasDerivAt_uBetaVec_on_Ioo hq (hfv.isSmoothControlOn (t + 1)) ⟨ht, lt_add_one t⟩

/-- Alias for `hasDerivAt_uBetaVec` corresponding to Lemma 3 in Section 4. -/
theorem lemma_3 {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) (t : ℝ) :
    HasDerivAt (uBetaVec q fv) (uBetaVec q (deriv (zeroExtendHalfLine fv)) t) t :=
  hasDerivAt_uBetaVec hq hfv t

/-- Second $\mathcal{H}$-valued time derivative of `uBetaVec q fv` obtained by applying Lemma 3
to `deriv (zeroExtendHalfLine fv)`. -/
theorem hasDerivAt_uBetaVec_deriv {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) (t : ℝ) :
    HasDerivAt (uBetaVec q (deriv (zeroExtendHalfLine fv)))
      (uBetaVec q (deriv (deriv (zeroExtendHalfLine fv))) t) t := by
  simpa only [zeroExtendHalfLine_deriv_eq] using
    hasDerivAt_uBetaVec hq (contDiff_deriv_zeroExtendHalfLine hfv) t

/-! ### 3. Domain Bridge into $\mathrm{Dom}\,L_{\max}$ and Theorem 2 -/

private lemma uBetaXOn_diag_eq_zero {n : ℕ} {T : ℝ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) (t : ℝ) : uBetaXOn T q fv t t = 0 := by
  have hf0 : zeroExtendHalfLine fv 0 = 0 := by
    rw [zeroExtendHalfLine_of_nonneg fv le_rfl]; exact hfv.zero_at_zero
  have hf'0 : derivWithin (zeroExtendHalfLine fv) (Iic T) 0 = 0 := hfv.derivWithin_Iic.zero_at_zero
  rw [uBetaXOn_def, ite_eq_left le_rfl, sub_self, hf'0, hf0]
  simp [show (t + t) / 2 = t by ring]

private lemma uBetaVec_maxDomain_data_on {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ hu : uBetaVec q fv t ∈ (LMaxOp hq).domain,
      (∀ x ≥ 0, maxRep ⟨uBetaVec q fv t, hu⟩ x = uBeta q fv x t) ∧
      (∀ x ≥ 0, maxRepDeriv ⟨uBetaVec q fv t, hu⟩ x = uBetaXOn T q fv x t) ∧
      LMaxOp hq ⟨uBetaVec q fv t, hu⟩ =
        -uBetaVec q (derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)) t := by
  let fv'' := derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hu : uBetaVec q fv 0 ∈ (LMaxOp hq).domain := by
      rw [uBetaVec_zero]; exact (LMaxOp hq).domain.zero_mem
    have hsub0 : (⟨uBetaVec q fv 0, hu⟩ : (LMaxOp hq).domain) = 0 :=
      Subtype.ext (uBetaVec_zero q fv)
    refine ⟨hu, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · rw [hsub0, maxRep_zero hx, hfv.uBeta_of_ge q hx]
    · rw [hsub0, maxRepDeriv_zero hx]
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · exact (uBetaXOn_diag_eq_zero q hfv 0).symm
      · rw [uBetaXOn_def, ite_eq_right (not_le.mpr hx_pos)]
    · rw [hsub0, LinearPMap.map_zero, uBetaVec_zero, neg_zero]
  · have hfv'' : IsSmoothControlOn T fv'' := smoothControlOn_derivWithin2 hfv
    have hf_mem : MemLp (fun x ↦ -uBetaTTOn T q fv x t) 2 (volume.restrict (Ioo 0 t)) :=
      (memLp_uBeta_of_isSmoothControlOn hq hfv'' ht.2).neg.mono_measure
        (Measure.restrict_mono (fun _ (hx : _ ∈ Ioo 0 t) ↦ hx.1) le_rfl)
    rcases uBeta_hasClassicalW21DerivsOn_on hq hfv ht with ⟨_, hcu, hcu', _, hftc1, hftc2⟩
    have hsol : IsCarathODESolOn q (fun x ↦ -uBetaTTOn T q fv x t) 0 t
        (fun x ↦ uBeta q fv x t) (fun x ↦ uBetaXOn T q fv x t) := by
      refine ⟨ht.1, hcu, hcu', hftc1, fun x hx ↦ ?_⟩
      rw [hftc2 x hx]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx.1] at hs
      have hpde := uBetaTTOn_sub_uBetaXXOn_add_q hq hfv hs.1 (hs.2.trans hx.2) ht.2
      rw [sub_neg_eq_add]
      calc uBetaXXOn T q fv s t
          = uBetaXXOn T q fv s t + (uBetaTTOn T q fv s t - uBetaXXOn T q fv s t +
              qCLM q s (uBeta q fv s t)) := by rw [hpde, add_zero]
        _ = qCLM q s (uBeta q fv s t) + uBetaTTOn T q fv s t := by abel
    obtain ⟨u, hu_rep, hu_deriv, hu_L⟩ := exists_maxDomain_of_compact_sol hq le_rfl ht_pos hf_mem
      hsol (fun h ↦ absurd h (lt_irrefl 0)) (hfv.uBeta_of_ge q le_rfl)
      (uBetaXOn_diag_eq_zero q hfv t)
    have hu_eq_uBetaVec : (u : HalfLineL2 n) = uBetaVec q fv t := by
      apply Lp.ext
      refine (ae_eq_maxRep u).trans ?_
      refine (?_ : maxRep u =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ uBeta q fv x t).trans
        (coeFn_uBetaVec_of_isSmoothControlOn hq hfv ht.2).symm
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [hu_rep x hx.le]
      split_ifs with hIcc
      · rfl
      · have hgt : t < x := by
          by_contra hle; exact hIcc ⟨hx.le, not_lt.mp hle⟩
        exact (uBeta_of_gt q fv hgt).symm
    have hu : uBetaVec q fv t ∈ (LMaxOp hq).domain := hu_eq_uBetaVec ▸ u.2
    have hsub_eq : (⟨uBetaVec q fv t, hu⟩ : (LMaxOp hq).domain) = u :=
      Subtype.ext hu_eq_uBetaVec.symm
    refine ⟨hu, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · rw [hsub_eq, hu_rep x hx]
      split_ifs with hIcc
      · rfl
      · have hgt : t < x := by
          by_contra hle; exact hIcc ⟨hx, not_lt.mp hle⟩
        exact (uBeta_of_gt q fv hgt).symm
    · rw [hsub_eq, hu_deriv x hx]
      split_ifs with hIcc
      · rfl
      · have hgt : t < x := by
          by_contra hle; exact hIcc ⟨hx, not_lt.mp hle⟩
        rw [uBetaXOn_def, ite_eq_right (not_le.mpr hgt)]
    · rw [hsub_eq]
      apply Lp.ext
      refine hu_L.trans ?_
      have h_ind_ae : (Ioo 0 t).indicator (fun x ↦ -uBetaTTOn T q fv x t)
          =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ -uBetaTTOn T q fv x t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        by_cases hmem : x ∈ Ioo 0 t
        · exact indicator_of_mem hmem _
        · have hge : t ≤ x := not_lt.mp fun hlt ↦ hmem ⟨hx, hlt⟩
          rw [indicator_of_notMem hmem, hfv.uBetaTTOn_of_ge q hge, neg_zero]
      refine h_ind_ae.trans ?_
      filter_upwards [Lp.coeFn_neg (uBetaVec q fv'' t),
        coeFn_uBetaVec_of_isSmoothControlOn hq hfv'' ht.2] with x hneg hcoe
      rw [hneg, Pi.neg_apply, hcoe, uBetaTTOn_def]

/-- For $t \in [0, T]$ and `IsSmoothControlOn T fv`, the spatial slice `uBetaVec q fv t`
belongs to `(LMaxOp hq).domain`. -/
theorem uBetaVec_mem_maxDomain_on {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T) :
    uBetaVec q fv t ∈ (LMaxOp hq).domain :=
  (uBetaVec_maxDomain_data_on hq hfv ht).1

/-- Identification of the canonical Carathéodory representative `maxRep` of `uBetaVec q fv t` with
`x ↦ uBeta q fv x t` on `[0, ∞)`. -/
theorem maxRep_uBetaVec_on {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : uBetaVec q fv t ∈ (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRep ⟨uBetaVec q fv t, hu⟩ x = uBeta q fv x t := by
  obtain ⟨_, hrep, _, _⟩ := uBetaVec_maxDomain_data_on hq hfv ht
  exact hrep x hx

/-- Identification of the canonical derivative representative `maxRepDeriv` of `uBetaVec q fv t`
with `x ↦ uBetaXOn T q fv x t` on `[0, ∞)`. -/
theorem maxRepDeriv_uBetaVec_on {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : uBetaVec q fv t ∈ (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRepDeriv ⟨uBetaVec q fv t, hu⟩ x = uBetaXOn T q fv x t := by
  obtain ⟨_, _, hderiv, _⟩ := uBetaVec_maxDomain_data_on hq hfv ht
  exact hderiv x hx

/-- Boundary evaluation `evalZero` of `uBetaVec q fv t` equals `fv t` for `t ∈ [0, T]`. -/
theorem evalZero_uBetaVec_on {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : uBetaVec q fv t ∈ (LMaxOp hq).domain) :
    evalZero hq ⟨uBetaVec q fv t, hu⟩ = fv t := by
  rw [evalZero_apply, maxRep_uBetaVec_on hq hfv ht hu le_rfl, uBeta_zero_left q fv ht.1]

/-- Maximal Schrödinger operator action on `uBetaVec q fv t`:
`LMaxOp hq ⟨uBetaVec q fv t, hu⟩ = -uBetaVec q fv'' t` for `t ∈ [0, T]`. -/
theorem LMaxOp_uBetaVec_on {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : uBetaVec q fv t ∈ (LMaxOp hq).domain) :
    LMaxOp hq ⟨uBetaVec q fv t, hu⟩ =
      -uBetaVec q (derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)) t := by
  obtain ⟨_, _, _, hL⟩ := uBetaVec_maxDomain_data_on hq hfv ht
  exact hL

/-- For a global smooth control `IsSmoothControl fv`, `uBetaVec q fv t` belongs to
`(LMaxOp hq).domain` for all `t : ℝ`. -/
theorem uBetaVec_mem_maxDomain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) (t : ℝ) :
    uBetaVec q fv t ∈ (LMaxOp hq).domain := by
  rcases le_or_gt t 0 with ht | ht
  · rw [uBetaVec_eq_zero_of_nonpos q fv ht]; exact (LMaxOp hq).domain.zero_mem
  · exact uBetaVec_mem_maxDomain_on hq (hfv.isSmoothControlOn t) ⟨ht.le, le_rfl⟩

theorem maxRep_uBetaVec {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) {t : ℝ} (ht : 0 ≤ t)
    (hu : uBetaVec q fv t ∈ (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRep ⟨uBetaVec q fv t, hu⟩ x = uBeta q fv x t :=
  maxRep_uBetaVec_on hq (hfv.isSmoothControlOn t) ⟨ht, le_rfl⟩ hu hx

theorem evalZero_uBetaVec {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) {t : ℝ} (ht : 0 ≤ t)
    (hu : uBetaVec q fv t ∈ (LMaxOp hq).domain) :
    evalZero hq ⟨uBetaVec q fv t, hu⟩ = fv t :=
  evalZero_uBetaVec_on hq (hfv.isSmoothControlOn t) ⟨ht, le_rfl⟩ hu

theorem LMaxOp_uBetaVec {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) (t : ℝ)
    (hu : uBetaVec q fv t ∈ (LMaxOp hq).domain) :
    LMaxOp hq ⟨uBetaVec q fv t, hu⟩ =
      -uBetaVec q (deriv (deriv (zeroExtendHalfLine fv))) t := by
  rcases le_or_gt t 0 with ht | ht
  · have hsub : (⟨uBetaVec q fv t, hu⟩ : (LMaxOp hq).domain) = 0 :=
      Subtype.ext (uBetaVec_eq_zero_of_nonpos q fv ht)
    rw [hsub, LinearPMap.map_zero, uBetaVec_eq_zero_of_nonpos q _ ht, neg_zero]
  · rw [LMaxOp_uBetaVec_on hq (hfv.isSmoothControlOn t) ⟨ht.le, le_rfl⟩ hu]
    congr 1
    have hfv'' := smoothControlOn_derivWithin2 (hfv.isSmoothControlOn t)
    refine uBetaVec_eq_of_uBeta_ae_eq (memLp_uBeta_of_isSmoothControlOn hq hfv'' le_rfl) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact uBetaTTOn_eq_uBetaTT_of_isSmoothControl t q hfv hx.le le_rfl

/-- `uBetaVec q fv` satisfies `IsAlphaVSolutionOn hq T fv` for any locally summable potential
`q`, `0 ≤ T`, and finite-horizon smooth control `IsSmoothControlOn T fv`. -/
theorem isAlphaVSolutionOn_uBetaVec_on {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (_hT : 0 ≤ T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    IsAlphaVSolutionOn hq T fv (uBetaVec q fv) := by
  let fv' := derivWithin (zeroExtendHalfLine fv) (Iic T)
  let fv'' := derivWithin fv' (Iic T)
  let u' : ℝ → HalfLineL2 n := uBetaVec q fv'
  let u'' : ℝ → HalfLineL2 n := uBetaVec q fv''
  have hfv' : IsSmoothControlOn T fv' := hfv.derivWithin_Iic
  have hfv'' : IsSmoothControlOn T fv'' := smoothControlOn_derivWithin2 hfv
  rw [isAlphaVSolutionOn_iff]
  refine ⟨fun t ht ↦ uBetaVec_mem_maxDomain_on hq hfv ht, u', u'',
    continuousOn_uBetaVec_on hq hfv',
    fun t ht ↦ hasDerivWithinAt_uBetaVec_on hq hfv ht,
    fun t ht ↦ ?_, fun t ht ↦ ?_, uBetaVec_zero q fv, uBetaVec_zero q fv',
    fun t ht ↦ evalZero_uBetaVec_on hq hfv ht _⟩
  · have hd := hasDerivAt_uBetaVec_on_Ioo hq hfv' ht
    have heq : uBetaVec q (deriv (zeroExtendHalfLine fv')) t = u'' t := by
      refine (uBetaVec_eq_of_uBeta_ae_eq
        (memLp_uBeta_of_isSmoothControlOn hq hfv'' ht.2.le) ?_).symm
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h1 := uBetaTOn_eq_uBetaT_of_lt q hfv' (t := t) hx.le
        (by linarith [mem_Ioi.mp hx, ht.2])
      have hzx : zeroExtendHalfLine fv' = fv' := zeroExtendHalfLine_derivWithin_Iic_eq T fv
      rw [uBetaTOn_def, uBetaT_def] at h1
      have h0 : uBeta q fv'' x t =
          uBeta q (derivWithin (zeroExtendHalfLine fv') (Iic T)) x t := by
        dsimp only [fv'']; rw [hzx]
      exact h0.trans h1
    rwa [heq] at hd
  · have hu : uBetaVec q fv t ∈ (LMaxOp hq).domain :=
      uBetaVec_mem_maxDomain_on hq hfv (Ioo_subset_Icc_self ht)
    have hL := LMaxOp_uBetaVec_on hq hfv (Ioo_subset_Icc_self ht) hu
    have hadd : u'' t + LMaxOp hq ⟨uBetaVec q fv t, hu⟩ = 0 := by
      rw [hL]
      exact add_neg_cancel _
    refine (Lp.coeFn_add _ _).symm.trans ?_
    rw [hadd]
    exact Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))

/-- **Theorem 2** (`\label{theorem 2}`, finite-horizon smooth control): for a locally summable
Hermitian matrix potential $q$ with positive-definite minimal operator $L_0$, $T > 0$, and
$f_{\mathrm{v}} \in C^\infty([0, T]; \mathbb{C}^n)$ vanishing near $0$, `uBetaVec q fv` solves
the concrete boundary-control system $\alpha^T_{\mathrm{v}}$ and coincides on $[0, T]$ with any
solution of `IsAlphaVSolutionOn`. -/
theorem theorem_2_on {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) :
    IsAlphaVSolutionOn hq T fv (uBetaVec q fv) ∧
      ∀ u : ℝ → HalfLineL2 n, IsAlphaVSolutionOn hq T fv u →
        ∀ t ∈ Icc 0 T, u t = uBetaVec q fv t := by
  have hsol : IsAlphaVSolutionOn hq T fv (uBetaVec q fv) :=
    isAlphaVSolutionOn_uBetaVec_on hq hT.le hfv
  exact ⟨hsol, fun u hu ↦ isAlphaVSolutionOn_unique hq hherm hpos T hu hsol⟩

/-- **Theorem 2**: for a locally summable Hermitian matrix potential $q$
with positive-definite minimal operator $L_0$, $T > 0$, and $f_{\mathrm{v}} \in
C^\infty([0,\infty);\mathbb{C}^n)$ with $\mathrm{supp}\,f_{\mathrm{v}} \subset (0,\infty)$,
`uBetaVec q fv` is the unique solution of $\alpha^T_{\mathrm{v}}$ on $[0, T]$. -/
theorem theorem_2 {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) :
    IsAlphaVSolutionOn hq T fv (uBetaVec q fv) ∧
      ∀ u : ℝ → HalfLineL2 n, IsAlphaVSolutionOn hq T fv u →
        ∀ t ∈ Icc 0 T, u t = uBetaVec q fv t :=
  theorem_2_on hq hherm hpos hT (hfv.isSmoothControlOn T)

/-- Abstract boundary-control consequence (system $\alpha^T$, finite-horizon): when
$f(t) = \lambda(f_{\mathrm{v}}(t))$ on $[0, T]$, `uBetaVec q fv` is the unique solution of
`IsAlphaSolutionOn hq hherm hpos T f`. -/
theorem isAlphaSolutionOn_uBetaVec_on {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {f : ℝ → kerLMax hq}
    (hf : ∀ t ∈ Icc 0 T, f t = lambdaCLE hq hherm hpos (fv t)) :
    IsAlphaSolutionOn hq hherm hpos T f (uBetaVec q fv) ∧
      ∀ u : ℝ → HalfLineL2 n, IsAlphaSolutionOn hq hherm hpos T f u →
        ∀ t ∈ Icc 0 T, u t = uBetaVec q fv t := by
  obtain ⟨hsol, _⟩ := theorem_2_on hq hherm hpos hT hfv
  have halpha : IsAlphaSolutionOn hq hherm hpos T f (uBetaVec q fv) :=
    (isAlphaSolutionOn_iff_isAlphaVSolutionOn hq hherm hpos T hf (uBetaVec q fv)).mpr hsol
  exact ⟨halpha, fun u hu ↦ isAlphaSolutionOn_unique hq hherm hpos T hu halpha⟩

/-- Abstract boundary-control consequence (system $\alpha^T$, global smooth control): when
$f(t) = \lambda(f_{\mathrm{v}}(t))$, `uBetaVec q fv` is the unique solution of
`IsAlphaSolutionOn hq hherm hpos T f`. -/
theorem isAlphaSolutionOn_uBetaVec {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) :
    let f : ℝ → kerLMax hq := fun t ↦ lambdaCLE hq hherm hpos (fv t)
    IsAlphaSolutionOn hq hherm hpos T f (uBetaVec q fv) ∧
      ∀ u : ℝ → HalfLineL2 n, IsAlphaSolutionOn hq hherm hpos T f u →
        ∀ t ∈ Icc 0 T, u t = uBetaVec q fv t :=
  isAlphaSolutionOn_uBetaVec_on hq hherm hpos hT (hfv.isSmoothControlOn T) fun _ _ ↦ rfl

end Papers.arxiv_2503_09397
