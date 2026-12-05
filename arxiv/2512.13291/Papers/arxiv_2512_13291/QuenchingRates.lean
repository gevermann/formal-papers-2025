module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.Simultaneous
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Envelope Differentiation and Non-Simultaneous Quenching Rates (Section 5)

Formalization of the almost-everywhere envelope differentiation formula for spatial minima and
Theorem 1.3 (`teo.tasas.mosimultena`) of `arXiv:2512.13291` (see
`Papers.arxiv_2512_13291.SimultaneousRates` for Theorem 1.4 / `lema.qrate.sim`):

* `Papers.arxiv_2512_13291.danskin_spatialMin_deriv_ae`: absolute continuity and
  almost-everywhere derivative formula
  $\frac{d}{dt} \min_{\overline{\Omega}} u(\cdot, t) = u_t(x_u(t), t)$ on compact subintervals
  $[a, b] \subset [0, T)$.
* `Papers.arxiv_2512_13291.spatialMin_rpow_sub_eq_integral` and
  `Papers.arxiv_2512_13291.spatialMin_log_sub_eq_integral`: fundamental theorem of calculus
  identities for powers and logarithms of spatial minima.
* `Papers.arxiv_2512_13291.tendsto_spatialMin_of_quenchesComponent`: convergence
  $\min_{\overline{\Omega}} w(\cdot, t) \to 0$ as $t \nearrow T_{\mathrm{fin}}$ whenever
  `QuenchesComponent T_fin w` holds for a classical solution.
* `Papers.arxiv_2512_13291.nonsimultaneous_quenching_rate`: Theorem 1.3
  (`teo.tasas.mosimultena`), proving $q - \alpha < 1$ and
  $\min_{\overline{\Omega}} u(\cdot, t) \sim (T - t)^{1/(1+\alpha)}$ when $v \ge \delta > 0$,
  and symmetrically for $v$ when $u \ge \delta > 0$.

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 1 (Theorem 1.3 / `teo.tasas.mosimultena`, lines 215–227) and Section 5 (lines 836–856).

## Formalization Notes

None in Theorem 1.3 (see `Papers.arxiv_2512_13291.SimultaneousRates` and
`Papers/arxiv_2512_13291/README.md` (`## Formalization Notes`) for Theorem 1.4).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal NNReal Interval

namespace Papers.arxiv_2512_13291

/-! ### Asymptotic Equivalence Algebra -/

section AsympEquivAPI

theorem AsympEquiv.of_eventually {T : ℝ} {f g : ℝ → ℝ}
    (h : ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ ∈ Set.Ico 0 T,
      ∀ t ∈ Set.Ico t₀ T, C₁ * f t ≤ g t ∧ g t ≤ C₂ * f t) :
    AsympEquiv T f g :=
  (asympEquiv_iff T f g).mpr h

theorem AsympEquiv.congr_right {T : ℝ} {f g₁ g₂ : ℝ → ℝ}
    (h : AsympEquiv T f g₁)
    (heq : ∃ t₁ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₁ T, g₁ t = g₂ t) :
    AsympEquiv T f g₂ := by
  rw [asympEquiv_iff] at h ⊢
  rcases h with ⟨C₁, hC₁, C₂, hC₂, t₀, ht₀, hfg⟩
  rcases heq with ⟨t₁, ht₁, h12⟩
  refine ⟨C₁, hC₁, C₂, hC₂, max t₀ t₁, ⟨le_max_of_le_left ht₀.1, max_lt ht₀.2 ht₁.2⟩,
    fun t ht ↦ ?_⟩
  rw [← h12 t ⟨(le_max_right t₀ t₁).trans ht.1, ht.2⟩]
  exact hfg t ⟨(le_max_left t₀ t₁).trans ht.1, ht.2⟩

theorem AsympEquiv.congr_left {T : ℝ} {f₁ f₂ g : ℝ → ℝ}
    (h : AsympEquiv T f₁ g)
    (heq : ∃ t₁ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₁ T, f₁ t = f₂ t) :
    AsympEquiv T f₂ g :=
  (h.symm.congr_right heq).symm

theorem AsympEquiv.rpow_of_nonneg {T r : ℝ} (hr : 0 ≤ r) {f g : ℝ → ℝ}
    (h : AsympEquiv T f g)
    (hf : ∃ t₁ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₁ T, 0 ≤ f t)
    (hg : ∃ t₁ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₁ T, 0 ≤ g t) :
    AsympEquiv T (fun t ↦ (f t) ^ r) (fun t ↦ (g t) ^ r) := by
  rw [asympEquiv_iff] at h ⊢
  rcases h with ⟨C₁, hC₁, C₂, hC₂, t₀, ht₀, hfg⟩
  rcases hf with ⟨t₁, ht₁, hf_nn⟩
  rcases hg with ⟨t₂, ht₂, hg_nn⟩
  let t₃ : ℝ := max t₀ (max t₁ t₂)
  have ht₃ : t₃ ∈ Set.Ico 0 T :=
    ⟨le_max_of_le_left ht₀.1, max_lt ht₀.2 (max_lt ht₁.2 ht₂.2)⟩
  refine ⟨C₁ ^ r, Real.rpow_pos_of_pos hC₁ r, C₂ ^ r, Real.rpow_pos_of_pos hC₂ r,
    t₃, ht₃, fun t ht ↦ ?_⟩
  have ht0 : t ∈ Set.Ico t₀ T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have ht1 : t ∈ Set.Ico t₁ T :=
    ⟨((le_max_left _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
  have ht2 : t ∈ Set.Ico t₂ T :=
    ⟨((le_max_right _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
  refine ⟨?_, ?_⟩
  · calc C₁ ^ r * (f t) ^ r = (C₁ * f t) ^ r :=
          (Real.mul_rpow hC₁.le (hf_nn t ht1)).symm
      _ ≤ (g t) ^ r := Real.rpow_le_rpow (mul_nonneg hC₁.le (hf_nn t ht1)) (hfg t ht0).1 hr
  · calc (g t) ^ r ≤ (C₂ * f t) ^ r :=
          Real.rpow_le_rpow (hg_nn t ht2) (hfg t ht0).2 hr
      _ = C₂ ^ r * (f t) ^ r := Real.mul_rpow hC₂.le (hf_nn t ht1)

theorem AsympEquiv.rpow_of_nonpos {T r : ℝ} (hr : r ≤ 0) {f g : ℝ → ℝ}
    (h : AsympEquiv T f g)
    (hf : ∃ t₁ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₁ T, 0 < f t)
    (hg : ∃ t₁ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₁ T, 0 < g t) :
    AsympEquiv T (fun t ↦ (f t) ^ r) (fun t ↦ (g t) ^ r) := by
  rw [asympEquiv_iff] at h ⊢
  rcases h with ⟨C₁, hC₁, C₂, hC₂, t₀, ht₀, hfg⟩
  rcases hf with ⟨t₁, ht₁, hf_pos⟩
  rcases hg with ⟨t₂, ht₂, hg_pos⟩
  let t₃ : ℝ := max t₀ (max t₁ t₂)
  have ht₃ : t₃ ∈ Set.Ico 0 T :=
    ⟨le_max_of_le_left ht₀.1, max_lt ht₀.2 (max_lt ht₁.2 ht₂.2)⟩
  refine ⟨C₂ ^ r, Real.rpow_pos_of_pos hC₂ r, C₁ ^ r, Real.rpow_pos_of_pos hC₁ r,
    t₃, ht₃, fun t ht ↦ ?_⟩
  have ht0 : t ∈ Set.Ico t₀ T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have ht1 : t ∈ Set.Ico t₁ T :=
    ⟨((le_max_left _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
  have ht2 : t ∈ Set.Ico t₂ T :=
    ⟨((le_max_right _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
  refine ⟨?_, ?_⟩
  · calc C₂ ^ r * (f t) ^ r = (C₂ * f t) ^ r :=
          (Real.mul_rpow hC₂.le (hf_pos t ht1).le).symm
      _ ≤ (g t) ^ r := Real.rpow_le_rpow_of_nonpos (hg_pos t ht2) (hfg t ht0).2 hr
  · calc (g t) ^ r ≤ (C₁ * f t) ^ r :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hC₁ (hf_pos t ht1)) (hfg t ht0).1 hr
      _ = C₁ ^ r * (f t) ^ r := Real.mul_rpow hC₁.le (hf_pos t ht1).le

theorem AsympEquiv.mul {T : ℝ} {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (h1 : AsympEquiv T f₁ g₁) (h2 : AsympEquiv T f₂ g₂)
    (hf₁ : ∃ t₁ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₁ T, 0 ≤ f₁ t)
    (hf₂ : ∃ t₁ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₁ T, 0 ≤ f₂ t)
    (hg₂ : ∃ t₁ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₁ T, 0 ≤ g₂ t) :
    AsympEquiv T (fun t ↦ f₁ t * f₂ t) (fun t ↦ g₁ t * g₂ t) := by
  rw [asympEquiv_iff] at h1 h2 ⊢
  rcases h1 with ⟨C₁, hC₁, C₂, hC₂, t₁, ht₁, h1_bd⟩
  rcases h2 with ⟨D₁, hD₁, D₂, hD₂, t₂, ht₂, h2_bd⟩
  rcases hf₁ with ⟨s₁, hs₁, hf₁_nn⟩
  rcases hf₂ with ⟨s₂, hs₂, hf₂_nn⟩
  rcases hg₂ with ⟨s₃, hs₃, hg₂_nn⟩
  let t₀ : ℝ := max (max t₁ t₂) (max s₁ (max s₂ s₃))
  have ht₀ : t₀ ∈ Set.Ico 0 T :=
    ⟨le_max_of_le_left (le_max_of_le_left ht₁.1),
     max_lt (max_lt ht₁.2 ht₂.2) (max_lt hs₁.2 (max_lt hs₂.2 hs₃.2))⟩
  refine ⟨C₁ * D₁, mul_pos hC₁ hD₁, C₂ * D₂, mul_pos hC₂ hD₂, t₀, ht₀, fun t ht ↦ ?_⟩
  have h_t1 : t ∈ Set.Ico t₁ T :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans ht.1, ht.2⟩
  have h_t2 : t ∈ Set.Ico t₂ T :=
    ⟨((le_max_right _ _).trans (le_max_left _ _)).trans ht.1, ht.2⟩
  have h_s1 : t ∈ Set.Ico s₁ T :=
    ⟨((le_max_left _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
  have h_s2 : t ∈ Set.Ico s₂ T :=
    ⟨((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht.1, ht.2⟩
  have h_s3 : t ∈ Set.Ico s₃ T :=
    ⟨((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht.1, ht.2⟩
  refine ⟨?_, ?_⟩
  · calc C₁ * D₁ * (f₁ t * f₂ t) = (C₁ * f₁ t) * (D₁ * f₂ t) := by ring
      _ ≤ g₁ t * g₂ t := mul_le_mul (h1_bd t h_t1).1 (h2_bd t h_t2).1
          (mul_nonneg hD₁.le (hf₂_nn t h_s2))
          ((mul_nonneg hC₁.le (hf₁_nn t h_s1)).trans (h1_bd t h_t1).1)
  · calc g₁ t * g₂ t ≤ (C₂ * f₁ t) * (D₂ * f₂ t) :=
          mul_le_mul (h1_bd t h_t1).2 (h2_bd t h_t2).2 (hg₂_nn t h_s3)
            (mul_nonneg hC₂.le (hf₁_nn t h_s1))
      _ = C₂ * D₂ * (f₁ t * f₂ t) := by ring

end AsympEquivAPI

/-! ### Envelope Differentiation a.e. and FTC for Spatial Minima -/

section EnvelopeDifferentiation

private lemma lipschitzOnWith_u_Icc {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v)
    {a b : ℝ} (hab : a ≤ b) (hIcc : Set.Icc a b ⊆ timeInterval T) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    ∃ K : ℝ≥0, LipschitzOnWith K u (Set.Icc a b) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, fun x hx y hy ↦ ?_⟩
    simp only [Set.Icc_self, Set.mem_singleton_iff] at hx hy
    simp [hx, hy]
  · have hcd_all : ContDiffOn ℝ ∞ (fun t ↦ (u t, v t)) (timeInterval T) :=
      ((isClassicalSolution_iff Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v).mp hsol).2.1
    have hcd_u : ContDiffOn ℝ ∞ u (Set.Icc a b) :=
      (contDiff_fst.comp_contDiffOn hcd_all).mono hIcc
    have hudiff : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
    have hcont_fd : ContinuousOn (fun t ↦ ‖fderivWithin ℝ u (Set.Icc a b) t‖₊) (Set.Icc a b) :=
      (hcd_u.fderivWithin hudiff
        (m := (⊤ : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).continuousOn.nnNorm
    obtain ⟨t_max, _, ht_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont_fd
    refine ⟨‖fderivWithin ℝ u (Set.Icc a b) t_max‖₊,
      (convex_Icc a b).lipschitzOnWith_of_nnNorm_fderivWithin_le
        (hcd_u.differentiableOn (by simp)) (fun t ht ↦ ht_max ht)⟩

private lemma lipschitzOnWith_spatialMin_u {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v)
    {a b : ℝ} (hab : a ≤ b) (hIcc : Set.Icc a b ⊆ timeInterval T) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ spatialMin (u t)) (Set.Icc a b) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  obtain ⟨K, hK⟩ := lipschitzOnWith_u_Icc hΩ hsol hab hIcc
  refine ⟨K, fun s hs t ht ↦ ?_⟩
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq]
  exact (abs_spatialMin_sub_le hΩ.nonempty hΩ.isBounded (u s) (u t)).trans
    ((dist_eq_norm (u s) (u t)).symm.trans_le (hK.dist_le_mul s hs t ht))

/-- Almost-everywhere Danskin envelope derivative formula for the spatial minimum
$m_u(t) = \min_{x \in \overline{\Omega}} u(x, t) = u(x_u(t), t)$ on any compact subinterval
$[a, b] \subset [0, T)$: $m_u$ is absolutely continuous on $[a, b]$, differentiable almost
everywhere on $[a, b]$, and at every $t \in (a, b)$ where $m_u$ is differentiable,
$$m_u'(t) = (\mathcal{L}_\Omega u(\cdot, t))(x_u(t))
  - \lambda v(x_u(t), t)^{-p} u(x_u(t), t)^{-\alpha}.$$ -/
theorem danskin_spatialMin_deriv_ae {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v)
    {a b : ℝ} (hab : a ≤ b) (hIcc : Set.Icc a b ⊆ timeInterval T) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    AbsolutelyContinuousOnInterval (fun t ↦ spatialMin (u t)) a b ∧
    (∀ᵐ t, t ∈ Set.Icc a b → DifferentiableAt ℝ (fun s ↦ spatialMin (u s)) t) ∧
    ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ (fun s ↦ spatialMin (u s)) t →
      deriv (fun s ↦ spatialMin (u s)) t =
        nonlocalDiff Ω J (u t) (x_u t) -
          lam * (v t (x_u t)) ^ (-p) * (u t (x_u t)) ^ (-alpha) := by
  dsimp only
  obtain ⟨K, hK⟩ := lipschitzOnWith_spatialMin_u hΩ hsol hab hIcc
  have hK' : LipschitzOnWith K (fun t ↦ spatialMin (u t)) (Set.uIcc a b) := by
    rwa [Set.uIcc_of_le hab]
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ spatialMin (u t)) a b :=
    hK'.absolutelyContinuousOnInterval
  have hae : ∀ᵐ t, t ∈ Set.Icc a b → DifferentiableAt ℝ (fun s ↦ spatialMin (u s)) t := by
    filter_upwards [hac.ae_differentiableAt] with t ht ht_mem
    exact ht (by rwa [Set.uIcc_of_le hab])
  refine ⟨hac, hae, fun t ht_oo hdiff ↦ ?_⟩
  let x₀ : closure Ω := spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
  have ht_icc : t ∈ Set.Icc a b := ⟨ht_oo.1.le, ht_oo.2.le⟩
  have hdu : HasDerivAt (fun s ↦ u s x₀)
      (nonlocalDiff Ω J (u t) x₀ - lam * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha)) t :=
    (hsol.hasDerivWithinAt_u (hIcc ht_icc) x₀).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_oo)
        fun s hs ↦ hIcc ⟨hs.1.le, hs.2.le⟩)
  have hdm : HasDerivAt (fun s ↦ spatialMin (u s)) (deriv (fun s ↦ spatialMin (u s)) t) t :=
    hdiff.hasDerivAt
  have hmin : IsLocalMin (fun s ↦ u s x₀ - spatialMin (u s)) t := by
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_oo) fun s hs ↦ ?_
    have h1 : u t x₀ - spatialMin (u t) = 0 :=
      sub_eq_zero.mpr (spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t))
    have h2 : 0 ≤ u s x₀ - spatialMin (u s) :=
      sub_nonneg.mpr (spatialMin_le hΩ.isBounded (u s) x₀)
    change u t x₀ - spatialMin (u t) ≤ u s x₀ - spatialMin (u s)
    linarith
  have hzero := hmin.hasDerivAt_eq_zero (hdu.sub hdm)
  linarith

private lemma spatialMin_Icc_bounds {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v)
    {a b : ℝ} (hab : a ≤ b) (hIcc : Set.Icc a b ⊆ timeInterval T) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ t ∈ Set.Icc a b, c ≤ spatialMin (u t) ∧ spatialMin (u t) ≤ C := by
  have hcont : ContinuousOn (fun t ↦ spatialMin (u t)) (Set.Icc a b) :=
    (continuous_spatialMin hΩ.nonempty hΩ.isBounded).comp_continuousOn
      (hsol.continuousOn_u.mono hIcc)
  obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont
  have hc_pos : 0 < spatialMin (u t_min) :=
    spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t_min) (hsol.u_pos (hIcc ht_min_mem))
  refine ⟨spatialMin (u t_min), spatialMin (u t_max), hc_pos, ht_min ht_max_mem, fun t ht ↦ ?_⟩
  exact ⟨ht_min ht, ht_max ht⟩

private lemma lipschitzOnWith_rpow_Icc {c C γ : ℝ} (hc : 0 < c) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun y : ℝ ↦ y ^ γ) (Set.Icc c C) := by
  by_cases hcc : c ≤ C
  · let M : ℝ := |γ| * max (c ^ (γ - 1)) (C ^ (γ - 1))
    have hM_nn : 0 ≤ M :=
      mul_nonneg (abs_nonneg _) (le_max_of_le_left (Real.rpow_nonneg hc.le _))
    refine ⟨⟨M, hM_nn⟩, Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
      (fun y hy ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (hc.trans_le hy.1).ne')).differentiableAt)
      (fun y hy ↦ ?_) (convex_Icc c C)⟩
    have hy_pos : 0 < y := hc.trans_le hy.1
    have hderiv : deriv (fun x : ℝ ↦ x ^ γ) y = γ * y ^ (γ - 1) :=
      (Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).deriv
    change (‖deriv (fun x : ℝ ↦ x ^ γ) y‖₊ : ℝ) ≤ M
    rw [hderiv, coe_nnNorm, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
    rcases le_total (γ - 1) 0 with hle | hge
    · exact (Real.rpow_le_rpow_of_nonpos hc hy.1 hle).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hy_pos.le hy.2 hge).trans (le_max_right _ _)
  · refine ⟨0, fun x hx _ _ ↦ ?_⟩
    exact absurd (hx.1.trans hx.2) hcc

/-- Fundamental theorem of calculus for powers $m_u(t)^\gamma$ ($\gamma \ne 0$) of the
spatial minimum on $[a, b] \subset [0, T)$:
$$m_u(b)^\gamma - m_u(a)^\gamma = \int_a^b \gamma m_u(t)^{\gamma - 1}
  \bigl((\mathcal{L}_\Omega u(\cdot, t))(x_u(t))
  - \lambda v(x_u(t), t)^{-p} u(x_u(t), t)^{-\alpha}\bigr)\,dt.$$ -/
theorem spatialMin_rpow_sub_eq_integral {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v)
    (γ : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hIcc : Set.Icc a b ⊆ timeInterval T) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    (spatialMin (u b)) ^ γ - (spatialMin (u a)) ^ γ =
      ∫ t in a..b, γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) (x_u t) -
          lam * (v t (x_u t)) ^ (-p) * (u t (x_u t)) ^ (-alpha)) := by
  dsimp only
  obtain ⟨K, hK⟩ := lipschitzOnWith_spatialMin_u hΩ hsol hab hIcc
  obtain ⟨c, C, hc, _, hbounds⟩ := spatialMin_Icc_bounds hΩ hsol hab hIcc
  obtain ⟨L, hL⟩ := lipschitzOnWith_rpow_Icc (C := C) (γ := γ) hc
  have hcomp_lip : LipschitzOnWith (L * K) (fun t ↦ (spatialMin (u t)) ^ γ) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hL.comp hK fun t ht ↦ hbounds t ht
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ (spatialMin (u t)) ^ γ) a b :=
    hcomp_lip.absolutelyContinuousOnInterval
  obtain ⟨_, hae_diff, hdanskin⟩ := danskin_spatialMin_deriv_ae hΩ hsol hab hIcc
  have hftc := hac.integral_deriv_eq_sub
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  have hne_a : ∀ᶠ t in ae (volume : Measure ℝ), t ≠ a := ae_iff.mpr (by simp)
  have hne_b : ∀ᶠ t in ae (volume : Measure ℝ), t ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hae_diff, hne_a, hne_b] with t hdiff hta htb ht_mem
  rw [Set.uIoc_of_le hab] at ht_mem
  have ht_icc : t ∈ Set.Icc a b := ⟨ht_mem.1.le, ht_mem.2⟩
  have ht_oo : t ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne ht_mem.1.le (Ne.symm hta), lt_of_le_of_ne ht_mem.2 htb⟩
  have hm_diff := hdiff ht_icc
  have hm_pos : 0 < spatialMin (u t) := hc.trans_le (hbounds t ht_icc).1
  have hchain : HasDerivAt (fun s ↦ (spatialMin (u s)) ^ γ)
      (γ * (spatialMin (u t)) ^ (γ - 1) * deriv (fun s ↦ spatialMin (u s)) t) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (Or.inl hm_pos.ne') (p := γ)).comp t hm_diff.hasDerivAt
  rw [hchain.deriv, hdanskin t ht_oo hm_diff]

/-- Fundamental theorem of calculus for $\log m_u(t)$ on $[a, b] \subset [0, T)$. -/
theorem spatialMin_log_sub_eq_integral {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v)
    {a b : ℝ} (hab : a ≤ b) (hIcc : Set.Icc a b ⊆ timeInterval T) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    Real.log (spatialMin (u b)) - Real.log (spatialMin (u a)) =
      ∫ t in a..b, (spatialMin (u t))⁻¹ *
        (nonlocalDiff Ω J (u t) (x_u t) -
          lam * (v t (x_u t)) ^ (-p) * (u t (x_u t)) ^ (-alpha)) := by
  dsimp only
  obtain ⟨K, hK⟩ := lipschitzOnWith_spatialMin_u hΩ hsol hab hIcc
  obtain ⟨c, C, hc, _, hbounds⟩ := spatialMin_Icc_bounds hΩ hsol hab hIcc
  have hlog_lip : LipschitzOnWith (Real.toNNReal c⁻¹) Real.log (Set.Icc c C) := by
    by_cases hcc : c ≤ C
    · refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
        (fun y hy ↦ (Real.hasDerivAt_log (hc.trans_le hy.1).ne').differentiableAt)
        (fun y hy ↦ ?_) (convex_Icc c C)
      have hy_pos : 0 < y := hc.trans_le hy.1
      rw [Real.deriv_log, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hy_pos)]
      exact inv_anti₀ hc hy.1
    · intro x hx _ _
      exact absurd (hx.1.trans hx.2) hcc
  have hcomp_lip :
      LipschitzOnWith (Real.toNNReal c⁻¹ * K) (fun t ↦ Real.log (spatialMin (u t)))
        (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hlog_lip.comp hK fun t ht ↦ hbounds t ht
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ Real.log (spatialMin (u t))) a b :=
    hcomp_lip.absolutelyContinuousOnInterval
  obtain ⟨_, hae_diff, hdanskin⟩ := danskin_spatialMin_deriv_ae hΩ hsol hab hIcc
  have hftc := hac.integral_deriv_eq_sub
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  have hne_a : ∀ᶠ t in ae (volume : Measure ℝ), t ≠ a := ae_iff.mpr (by simp)
  have hne_b : ∀ᶠ t in ae (volume : Measure ℝ), t ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hae_diff, hne_a, hne_b] with t hdiff hta htb ht_mem
  rw [Set.uIoc_of_le hab] at ht_mem
  have ht_icc : t ∈ Set.Icc a b := ⟨ht_mem.1.le, ht_mem.2⟩
  have ht_oo : t ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne ht_mem.1.le (Ne.symm hta), lt_of_le_of_ne ht_mem.2 htb⟩
  have hm_diff := hdiff ht_icc
  have hm_pos : 0 < spatialMin (u t) := hc.trans_le (hbounds t ht_icc).1
  have hchain : HasDerivAt (fun s ↦ Real.log (spatialMin (u s)))
      ((spatialMin (u t))⁻¹ * deriv (fun s ↦ spatialMin (u s)) t) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hm_pos.ne').comp t hm_diff.hasDerivAt
  rw [hchain.deriv, hdanskin t ht_oo hm_diff]

end EnvelopeDifferentiation

/-! ### Convergence of Spatial Minima and PDE Derivative Bounds -/

section SpatialMinLimitAndBounds

private lemma isPosParams_swap_rates {lam mu p q alpha beta : ℝ}
    (hp : IsPosParams lam mu p q alpha beta) : IsPosParams mu lam q p beta alpha :=
  (isPosParams_iff mu lam q p beta alpha).mpr
    ⟨hp.mu_pos, hp.lam_pos, hp.q_pos, hp.p_pos, hp.beta_pos, hp.alpha_pos⟩

private lemma isClassicalSolution_swap_rates {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {hΩ_bdd : Bornology.IsBounded Ω} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ} {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ}
    {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v) :
    IsClassicalSolution Ω hΩ_bdd J mu lam q p beta alpha v₀ u₀ T v u := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  rw [isClassicalSolution_iff] at hsol ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsol
  refine ⟨h1, (contDiff_snd.comp_contDiffOn h2).prodMk (contDiff_fst.comp_contDiffOn h2),
    h4, h3, fun s hs y ↦ ⟨(h5 s hs y).2, (h5 s hs y).1⟩,
    fun s hs y ↦ ⟨(h6 s hs y).2, (h6 s hs y).1⟩⟩

private lemma quenches_swap_rates {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)} (hq : Quenches T_fin u v) :
    Quenches T_fin v u := by
  rw [quenches_iff] at hq ⊢
  refine ⟨hq.1, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hq.2.1] with t ht
    rwa [min_comm]
  · refine (hq.2.2 ε hε).mono fun t ht ↦ ?_
    rwa [min_comm]

private lemma abs_nonlocalDiff_le_of_bounds_rates {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {u : C(closure Ω, ℝ)} {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ y : closure Ω, 0 ≤ u y ∧ u y ≤ M) (x : closure Ω) :
    |nonlocalDiff Ω J u x| ≤ M := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  rw [nonlocalDiff_def]
  have hint_nn : 0 ≤ ∫ y in Ω, J (x.1 - y) * extendZero u y := by
    refine setIntegral_nonneg hΩ.measurableSet fun y hy ↦ ?_
    rw [extendZero_of_mem _ (subset_closure hy)]
    exact mul_nonneg (hJ.nonneg _) (hu _).1
  have hint_le : ∫ y in Ω, J (x.1 - y) * extendZero u y ≤ M * ∫ y in Ω, J (x.1 - y) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ ((hJ.integrable_sub_left x.1).integrableOn.const_mul M)
      hΩ.measurableSet fun y hy ↦ ?_
    · refine ((hJ.integrable_sub_left x.1).integrableOn.const_mul M).mono'
        ((hJ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul ?_) ?_
      · have hcont_dom : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ extendZero u y) Ω := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hsub : Ω.domRestrict (extendZero u) = fun y : Ω ↦ u ⟨y.1, subset_closure y.2⟩ := by
            ext y; exact extendZero_of_mem u (subset_closure y.2)
          rw [hsub]
          exact u.continuous.comp (continuous_subtype_val.subtype_mk fun y : Ω ↦ subset_closure y.2)
        exact hcont_dom.aestronglyMeasurable hΩ.measurableSet
      · refine (ae_restrict_iff' hΩ.measurableSet).mpr (Eventually.of_forall fun y hy ↦ ?_)
        rw [extendZero_of_mem _ (subset_closure hy), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hJ.nonneg _), abs_of_nonneg (hu _).1, mul_comm]
        exact mul_le_mul_of_nonneg_right (hu _).2 (hJ.nonneg _)
    · rw [extendZero_of_mem _ (subset_closure hy), mul_comm]
      exact mul_le_mul_of_nonneg_right (hu _).2 (hJ.nonneg _)
  have hcomp_nn : 0 ≤ complementIntegral Ω J x.1 := complementIntegral_nonneg Ω hJ.nonneg x.1
  have hsum : (∫ y in Ω, J (x.1 - y)) + complementIntegral Ω J x.1 = 1 :=
    integral_domain_add_complementIntegral hΩ.measurableSet hJ x.1
  have htot_le : (∫ y in Ω, J (x.1 - y) * extendZero u y) + complementIntegral Ω J x.1 ≤ M := by
    calc (∫ y in Ω, J (x.1 - y) * extendZero u y) + complementIntegral Ω J x.1
        ≤ M * (∫ y in Ω, J (x.1 - y)) + 1 * complementIntegral Ω J x.1 := by linarith
      _ ≤ M * (∫ y in Ω, J (x.1 - y)) + M * complementIntegral Ω J x.1 := by
          linarith [mul_le_mul_of_nonneg_right hM hcomp_nn]
      _ = M * ((∫ y in Ω, J (x.1 - y)) + complementIntegral Ω J x.1) := by ring
      _ = M := by rw [hsum, mul_one]
  rw [abs_le]
  exact ⟨by linarith [(hu x).2], by linarith [(hu x).1]⟩

/-- Upper bound on the PDE right-hand side for $u$ at any point $(x, t)$:
$$(\mathcal{L}_\Omega u(\cdot, t))(x) - \lambda v(x, t)^{-p} u(x, t)^{-\alpha}
  \le M - \lambda K^{-p} u(x, t)^{-\alpha}.$$ -/
theorem rhs_u_le_of_const_bounds {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T_fin) (x : closure Ω) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    let M : ℝ := max 1 ‖u₀‖
    let K : ℝ := max 1 ‖v₀‖
    nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha) ≤
      M - lam * K ^ (-p) * (u t x) ^ (-alpha) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have ht' : t ∈ timeInterval (T_fin : WithTop ℝ) := by rwa [timeInterval_coe]
  have hMN := solution_le_const_bound hΩ hJ hp hsol
  dsimp only at hMN
  have hdiff : nonlocalDiff Ω J (u t) x ≤ max 1 ‖u₀‖ :=
    (le_abs_self _).trans (abs_nonlocalDiff_le_of_bounds_rates hΩ hJ (le_max_left 1 _)
      (fun y ↦ ⟨(hsol.u_pos ht' y).le, (hMN t ht' y).1⟩) x)
  have hvp : (max 1 ‖v₀‖) ^ (-p) ≤ (v t x) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (hsol.v_pos ht' x) (hMN t ht' x).2
      (neg_nonpos.mpr hp.p_pos.le)
  have hterm : lam * (max 1 ‖v₀‖) ^ (-p) * (u t x) ^ (-alpha) ≤
      lam * (v t x) ^ (-p) * (u t x) ^ (-alpha) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvp hp.lam_pos.le)
      (Real.rpow_nonneg (hsol.u_pos ht' x).le _)
  linarith

/-- Whenever `QuenchesComponent T_fin u` holds for a classical solution $(u, v)$ on
$[0, T_{\mathrm{fin}})$, the spatial minimum $\min_{\overline{\Omega}} u(\cdot, t)$ converges to
$0$ as $t \nearrow T_{\mathrm{fin}}$. -/
theorem tendsto_spatialMin_of_quenchesComponent {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hqu : QuenchesComponent T_fin u) :
    Tendsto (fun t ↦ spatialMin (u t)) (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let M : ℝ := max 1 ‖u₀‖
  let K : ℝ := max 1 ‖v₀‖
  have hM : 1 ≤ M := le_max_left 1 _
  have hK : 1 ≤ K := le_max_left 1 _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  let c : ℝ := lam * K ^ (-p)
  have hc : 0 < c := mul_pos hp.lam_pos (Real.rpow_pos_of_pos hK_pos _)
  let η : ℝ := (c / (M + 1)) ^ ((1 : ℝ) / alpha)
  have hη : 0 < η := Real.rpow_pos_of_pos (div_pos hc (by linarith)) _
  have hneg_deriv : ∀ t ∈ Set.Ico 0 T_fin, spatialMin (u t) ≤ η →
      let x_u := spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
      nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha) ≤ -1 := by
    intro t ht hm_le x_u
    have ht' : t ∈ timeInterval (T_fin : WithTop ℝ) := by rwa [timeInterval_coe]
    have hu_pos : 0 < spatialMin (u t) :=
      spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t) (hsol.u_pos ht')
    have hx_eq : u t x_u = spatialMin (u t) :=
      spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)
    have hpow_le : (spatialMin (u t)) ^ alpha ≤ c / (M + 1) := by
      calc (spatialMin (u t)) ^ alpha ≤ η ^ alpha :=
            Real.rpow_le_rpow hu_pos.le hm_le hp.alpha_pos.le
        _ = c / (M + 1) := by
            dsimp [η]
            rw [← Real.rpow_mul (div_pos hc (by linarith)).le,
              one_div_mul_cancel hp.alpha_pos.ne', Real.rpow_one]
    have hinv_ge : (M + 1) / c ≤ (spatialMin (u t)) ^ (-alpha) := by
      rw [Real.rpow_neg hu_pos.le, ← inv_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _) hpow_le
    have hmul_ge : M + 1 ≤ c * (spatialMin (u t)) ^ (-alpha) :=
      (div_le_iff₀' hc).mp hinv_ge
    have hrhs := rhs_u_le_of_const_bounds hΩ hJ hp hsol ht x_u
    dsimp only at hrhs
    rw [hx_eq] at hrhs ⊢
    linarith
  have hqu' := (quenchesComponent_iff T_fin u).mp hqu
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hqu'.1
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  let ε' : ℝ := min (ε / 2) η
  have hε' : 0 < ε' := lt_min (half_pos hε) hη
  obtain ⟨t₁, ht₁_lt, ht₁_ico⟩ := ((hqu'.2.2 ε' hε').and_eventually hIco).exists
  refine ⟨T_fin - t₁, sub_pos.mpr ht₁_ico.2, fun t ht_lt ht_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt), neg_sub] at ht_dist
  have ht_gt : t₁ < t := by linarith
  have ht_ico : t ∈ Set.Ico 0 T_fin := ⟨ht₁_ico.1.trans ht_gt.le, ht_lt⟩
  have hm_pos : 0 < spatialMin (u t) :=
    spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t)
      (hsol.u_pos (by rwa [timeInterval_coe]) )
  have hm_lt : spatialMin (u t) < ε' := by
    by_contra hge
    push Not at hge
    let m : ℝ → ℝ := fun s ↦ spatialMin (u s)
    let S : Set ℝ := {s ∈ Set.Icc t₁ t | m s ≤ m t₁}
    have hS_ne : S.Nonempty := ⟨t₁, ⟨le_rfl, ht_gt.le⟩, le_rfl⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    let t_star : ℝ := sSup S
    have hcont_m : ContinuousOn m (Set.Icc t₁ t) :=
      (continuous_spatialMin hΩ.nonempty hΩ.isBounded).comp_continuousOn
        (hsol.continuousOn_u.mono fun s hs ↦ by
          rw [timeInterval_coe]; exact ⟨ht₁_ico.1.trans hs.1, hs.2.trans_lt ht_lt⟩)
    have hS_closed : IsClosed S :=
      hcont_m.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht_star_in_S : t_star ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht_star_mem : t_star ∈ Set.Icc t₁ t := ht_star_in_S.1
    have hm_t_star : m t_star ≤ m t₁ := ht_star_in_S.2
    have ht_star_lt : t_star < t := by
      rcases eq_or_lt_of_le ht_star_mem.2 with heq | hlt
      · rw [heq] at hm_t_star
        linarith [show m t₁ < ε' from ht₁_lt]
      · exact hlt
    have hgt_after : ∀ s ∈ Set.Ioc t_star t, m t₁ < m s := by
      intro s hs
      by_contra hle
      push Not at hle
      have hs_in : s ∈ S := ⟨⟨ht_star_mem.1.trans hs.1.le, hs.2⟩, hle⟩
      exact not_lt_of_ge (le_csSup hS_bdd hs_in) hs.1
    have hcont_at : ContinuousWithinAt m (Set.Icc t₁ t) t_star :=
      hcont_m t_star ht_star_mem
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousWithinAt_iff.mp hcont_at (ε' - m t₁)
      (by linarith [show m t₁ < ε' from ht₁_lt])
    let s₁ : ℝ := min t (t_star + δ₁ / 2)
    have hs₁_gt : t_star < s₁ := lt_min ht_star_lt (by linarith)
    have hs₁_le : s₁ ≤ t := min_le_left _ _
    have hIcc_sub : Set.Icc t_star s₁ ⊆ timeInterval (T_fin : WithTop ℝ) := by
      intro s hs
      rw [timeInterval_coe]
      exact ⟨ht₁_ico.1.trans (ht_star_mem.1.trans hs.1),
        (hs.2.trans hs₁_le).trans_lt ht_lt⟩
    obtain ⟨hac, hae_diff, hdanskin⟩ := danskin_spatialMin_deriv_ae hΩ hsol hs₁_gt.le hIcc_sub
    have hftc := hac.integral_deriv_eq_sub
    have hint_le : (∫ s in t_star..s₁, deriv m s) ≤ ∫ _ in t_star..s₁, (-1 : ℝ) := by
      let g : ℝ → ℝ := fun s ↦ if s ∈ Set.Ioo t_star s₁ then min (deriv m s) (-1) else -1
      have hne_a : ∀ᶠ s in ae (volume : Measure ℝ), s ≠ t_star := ae_iff.mpr (by simp)
      have hne_b : ∀ᶠ s in ae (volume : Measure ℝ), s ≠ s₁ := ae_iff.mpr (by simp)
      have hae_eq : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.uIoc t_star s₁ → deriv m s = g s := by
        filter_upwards [hae_diff, hne_a, hne_b] with s hdiff hsa hsb hs_mem
        rw [Set.uIoc_of_le hs₁_gt.le] at hs_mem
        have hs_icc : s ∈ Set.Icc t_star s₁ := ⟨hs_mem.1.le, hs_mem.2⟩
        have hs_oo : s ∈ Set.Ioo t_star s₁ :=
          ⟨lt_of_le_of_ne hs_mem.1.le (Ne.symm hsa), lt_of_le_of_ne hs_mem.2 hsb⟩
        have hs_t1t : s ∈ Set.Icc t₁ t :=
          ⟨ht_star_mem.1.trans hs_icc.1, hs_icc.2.trans hs₁_le⟩
        have hs_dist : dist s t_star < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_oo.1)]
          have : s ≤ t_star + δ₁ / 2 := hs_icc.2.trans (min_le_right _ _)
          linarith
        have hm_near : dist (m s) (m t_star) < ε' - m t₁ := hδ₁_spec hs_t1t hs_dist
        rw [Real.dist_eq] at hm_near
        have hm_s_le : m s ≤ η := by
          have h1 : m s - m t_star ≤ ε' - m t₁ := (le_abs_self _).trans hm_near.le
          linarith [min_le_right (ε / 2) η]
        have hs_ico : s ∈ Set.Ico 0 T_fin := by
          have := hIcc_sub hs_icc; rwa [timeInterval_coe] at this
        have hd := hdanskin s hs_oo (hdiff hs_icc)
        have hle1 : deriv m s ≤ -1 := hd.trans_le (hneg_deriv s hs_ico hm_s_le)
        simp only [g, hs_oo, ↓reduceIte, min_eq_left hle1]
      have hg_int : IntervalIntegrable g volume t_star s₁ :=
        hac.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_eq)
      rw [intervalIntegral.integral_congr_ae hae_eq]
      refine intervalIntegral.integral_mono_on hs₁_gt.le hg_int intervalIntegrable_const ?_
      intro s _
      dsimp only [g]
      split_ifs
      · exact min_le_right _ _
      · exact le_rfl
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_neg_one] at hint_le
    have hm_s₁_gt : m t₁ < m s₁ := hgt_after s₁ ⟨hs₁_gt, hs₁_le⟩
    dsimp [m] at hftc hm_s₁_gt hm_t_star
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hm_pos]
  exact hm_lt.trans_le ((min_le_left _ _).trans (half_lt_self hε).le)

end SpatialMinLimitAndBounds

/-! ### Theorem 1.3: Non-Simultaneous Quenching Rates -/

section NonsimultaneousRates

private lemma nonsimultaneous_quenching_rate_u {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v)
    {δ : ℝ} (hδ : 0 < δ)
    (hv_ge : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ v t x) :
    q - alpha < 1 ∧
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + alpha)))
      (fun t ↦ spatialMin (u t)) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hq_lt : q - alpha < 1 := by
    by_contra hge
    push Not at hge
    have hmax : 1 ≤ max (p - beta) (q - alpha) := hge.trans (le_max_right _ _)
    by_cases hp_ge : 1 ≤ p - beta
    · have hsim := ((quenching_dichotomy_ge_one hΩ hJ hp hsol hq hmax).2.2 ⟨hp_ge, hge⟩).1
      have hqv := ((isSimultaneousQuenching_iff T_fin u v).mp hsim).2
      have hqv' := (quenchesComponent_iff T_fin v).mp hqv
      have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hq.pos_time
      obtain ⟨t, ht_lt, ht_ico⟩ := ((hqv'.2.2 δ hδ).and_eventually hIco).exists
      have hmin_ge : δ ≤ spatialMin (v t) := le_spatialMin hΩ.nonempty (v t) (hv_ge t ht_ico)
      linarith
    · push Not at hp_ge
      have hnu := ((quenching_dichotomy_ge_one hΩ hJ hp hsol hq hmax).2.1 ⟨hge, hp_ge⟩).2.1
      have hqu_yes : QuenchesComponent T_fin u := by
        have hqu0 := (quenches_iff T_fin u v).mp hq
        have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hq.pos_time
        rw [quenchesComponent_iff]
        refine ⟨hq.pos_time, by filter_upwards [hqu0.2.1] with t ht; exact (le_min_iff.mp ht).1,
          fun ε hε ↦ ?_⟩
        refine ((hqu0.2.2 (min ε δ) (lt_min hε hδ)).and_eventually hIco).mono
          fun t ⟨ht_lt, ht_ico⟩ ↦ ?_
        have hv_min : δ ≤ spatialMin (v t) := le_spatialMin hΩ.nonempty (v t) (hv_ge t ht_ico)
        rcases min_lt_iff.mp ht_lt with h1 | h2
        · exact h1.trans_le (min_le_left _ _)
        · linarith [min_le_right ε δ]
      exact hnu hqu_yes
  refine ⟨hq_lt, ?_⟩
  have hqu_comp : QuenchesComponent T_fin u := by
    have hqu0 := (quenches_iff T_fin u v).mp hq
    have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hq.pos_time
    rw [quenchesComponent_iff]
    refine ⟨hq.pos_time, by filter_upwards [hqu0.2.1] with t ht; exact (le_min_iff.mp ht).1,
      fun ε hε ↦ ?_⟩
    refine ((hqu0.2.2 (min ε δ) (lt_min hε hδ)).and_eventually hIco).mono fun t ⟨ht_lt, ht_ico⟩ ↦ ?_
    have hv_min : δ ≤ spatialMin (v t) := le_spatialMin hΩ.nonempty (v t) (hv_ge t ht_ico)
    rcases min_lt_iff.mp ht_lt with h1 | h2
    · exact h1.trans_le (min_le_left _ _)
    · linarith [min_le_right ε δ]
  have hlim_u := tendsto_spatialMin_of_quenchesComponent hΩ hJ hp hsol hqu_comp
  let M : ℝ := max 1 ‖u₀‖
  let K : ℝ := max 1 ‖v₀‖
  have hM : 1 ≤ M := le_max_left 1 _
  have hK : 1 ≤ K := le_max_left 1 _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hMN := solution_le_const_bound hΩ hJ hp hsol
  dsimp only at hMN
  let c₁ : ℝ := lam * K ^ (-p)
  let c₂ : ℝ := lam * δ ^ (-p)
  have hc₁ : 0 < c₁ := mul_pos hp.lam_pos (Real.rpow_pos_of_pos hK_pos _)
  have hc₂ : 0 < c₂ := mul_pos hp.lam_pos (Real.rpow_pos_of_pos hδ _)
  let η : ℝ := (c₁ / (2 * M)) ^ ((1 : ℝ) / alpha)
  have hη : 0 < η := Real.rpow_pos_of_pos (div_pos hc₁ (by linarith [zero_lt_one.trans_le hM])) _
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hq.pos_time
  have hev_small : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin), spatialMin (u t) < η :=
    hlim_u.eventually (gt_mem_nhds hη)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev_small.and hIco)
  let t₀ : ℝ := max 0 (T_fin - r / 2)
  have ht₀ : t₀ ∈ Set.Ico 0 T_fin := ⟨le_max_left _ _, max_lt hq.pos_time (by linarith)⟩
  have hball : ∀ t ∈ Set.Ico t₀ T_fin, spatialMin (u t) < η ∧ t ∈ Set.Ico 0 T_fin := by
    intro t ht
    refine hr_sub ⟨?_, ht.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    have : T_fin - r / 2 ≤ t₀ := le_max_right _ _
    linarith [ht.1]
  have hrhs_bounds : ∀ t ∈ Set.Ico t₀ T_fin,
      let x_u := spatialMinPt hΩ.nonempty hΩ.isBounded (u t);
      -(c₂ + c₁ / 2) * (spatialMin (u t)) ^ (-alpha) ≤
        nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha) ∧
      nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha) ≤
        -(c₁ / 2) * (spatialMin (u t)) ^ (-alpha) := by
    intro t ht x_u
    obtain ⟨hm_lt, ht_ico⟩ := hball t ht
    have ht' : t ∈ timeInterval (T_fin : WithTop ℝ) := by rwa [timeInterval_coe]
    have hm_pos : 0 < spatialMin (u t) :=
      spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t) (hsol.u_pos ht')
    have hx_eq : u t x_u = spatialMin (u t) :=
      spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)
    have hpow_le : (spatialMin (u t)) ^ alpha ≤ c₁ / (2 * M) := by
      calc (spatialMin (u t)) ^ alpha ≤ η ^ alpha :=
            Real.rpow_le_rpow hm_pos.le hm_lt.le hp.alpha_pos.le
        _ = c₁ / (2 * M) := by
            dsimp [η]
            rw [← Real.rpow_mul (div_pos hc₁ (by linarith [zero_lt_one.trans_le hM])).le,
              one_div_mul_cancel hp.alpha_pos.ne', Real.rpow_one]
    have hM_le : M ≤ (c₁ / 2) * (spatialMin (u t)) ^ (-alpha) := by
      rw [Real.rpow_neg hm_pos.le]
      have h1 : (2 * M) / c₁ ≤ ((spatialMin (u t)) ^ alpha)⁻¹ := by
        rw [← inv_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) hpow_le
      have h2 : 2 * M ≤ c₁ * ((spatialMin (u t)) ^ alpha)⁻¹ := (div_le_iff₀' hc₁).mp h1
      linarith [show (c₁ / 2) * ((spatialMin (u t)) ^ alpha)⁻¹ =
        (c₁ * ((spatialMin (u t)) ^ alpha)⁻¹) / 2 by ring]
    have hdiff_abs : |nonlocalDiff Ω J (u t) x_u| ≤ M :=
      abs_nonlocalDiff_le_of_bounds_rates hΩ hJ hM
        (fun y ↦ ⟨(hsol.u_pos ht' y).le, (hMN t ht' y).1⟩) x_u
    have hdiff_lo : -M ≤ nonlocalDiff Ω J (u t) x_u := (abs_le.mp hdiff_abs).1
    have hdiff_hi : nonlocalDiff Ω J (u t) x_u ≤ M := (abs_le.mp hdiff_abs).2
    have hv_lo : c₁ ≤ lam * (v t x_u) ^ (-p) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hsol.v_pos ht' x_u) (hMN t ht' x_u).2
          (neg_nonpos.mpr hp.p_pos.le)) hp.lam_pos.le
    have hv_hi : lam * (v t x_u) ^ (-p) ≤ c₂ :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ (hv_ge t ht_ico x_u)
          (neg_nonpos.mpr hp.p_pos.le)) hp.lam_pos.le
    have hup_nn : 0 ≤ (spatialMin (u t)) ^ (-alpha) := Real.rpow_nonneg hm_pos.le _
    have hterm_lo : c₁ * (spatialMin (u t)) ^ (-alpha) ≤
        lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha) := by
      rw [hx_eq]; exact mul_le_mul_of_nonneg_right hv_lo hup_nn
    have hterm_hi : lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha) ≤
        c₂ * (spatialMin (u t)) ^ (-alpha) := by
      rw [hx_eq]; exact mul_le_mul_of_nonneg_right hv_hi hup_nn
    refine ⟨?_, ?_⟩
    · nlinarith [show -(c₂ + c₁ / 2) * (spatialMin (u t)) ^ (-alpha) =
        -(c₁ / 2) * (spatialMin (u t)) ^ (-alpha) - c₂ * (spatialMin (u t)) ^ (-alpha) by ring]
    · nlinarith [show -(c₁ / 2) * (spatialMin (u t)) ^ (-alpha) =
        (c₁ / 2) * (spatialMin (u t)) ^ (-alpha) - c₁ * (spatialMin (u t)) ^ (-alpha) by ring]
  have h1a : 0 < 1 + alpha := by linarith [hp.alpha_pos]
  let B₁ : ℝ := (1 + alpha) * (c₁ / 2)
  let B₂ : ℝ := (1 + alpha) * (c₂ + c₁ / 2)
  have hB₁ : 0 < B₁ := mul_pos h1a (half_pos hc₁)
  have hB₂ : 0 < B₂ := mul_pos h1a (by linarith)
  have hint_ts : ∀ t ∈ Set.Ico t₀ T_fin, ∀ s ∈ Set.Icc t T_fin, s < T_fin →
      -B₂ * (s - t) ≤ (spatialMin (u s)) ^ (1 + alpha) - (spatialMin (u t)) ^ (1 + alpha) ∧
      (spatialMin (u s)) ^ (1 + alpha) - (spatialMin (u t)) ^ (1 + alpha) ≤ -B₁ * (s - t) := by
    intro t ht s hs hs_lt
    have hIcc_ts : Set.Icc t s ⊆ timeInterval (T_fin : WithTop ℝ) := by
      intro τ hτ
      rw [timeInterval_coe]
      exact ⟨ht₀.1.trans (ht.1.trans hτ.1), hτ.2.trans_lt hs_lt⟩
    have hftc := spatialMin_rpow_sub_eq_integral hΩ hsol (1 + alpha) hs.1 hIcc_ts
    dsimp only at hftc
    rw [hftc]
    have hint_fn : IntervalIntegrable
        (fun τ ↦ (1 + alpha) * (spatialMin (u τ)) ^ (1 + alpha - 1) *
          (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
            lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
              (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)))
        volume t s := by
      obtain ⟨K_m, hK_m⟩ := lipschitzOnWith_spatialMin_u hΩ hsol hs.1 hIcc_ts
      obtain ⟨_, hae_diff, hdanskin⟩ := danskin_spatialMin_deriv_ae hΩ hsol hs.1 hIcc_ts
      obtain ⟨c0, C0, hc0, _, hbd0⟩ := spatialMin_Icc_bounds hΩ hsol hs.1 hIcc_ts
      obtain ⟨L0, hL0⟩ := lipschitzOnWith_rpow_Icc (C := C0) (γ := 1 + alpha) hc0
      have hac0 :
          AbsolutelyContinuousOnInterval (fun τ ↦ (spatialMin (u τ)) ^ (1 + alpha)) t s := by
        have hcomp0 :
            LipschitzOnWith (L0 * K_m) (fun τ ↦ (spatialMin (u τ)) ^ (1 + alpha))
              (Set.uIcc t s) := by
          rw [Set.uIcc_of_le hs.1]
          exact hL0.comp hK_m fun τ hτ ↦ hbd0 τ hτ
        exact hcomp0.absolutelyContinuousOnInterval
      refine hac0.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      have hne_a : ∀ᶠ τ in ae (volume : Measure ℝ), τ ≠ t := ae_iff.mpr (by simp)
      have hne_b : ∀ᶠ τ in ae (volume : Measure ℝ), τ ≠ s := ae_iff.mpr (by simp)
      filter_upwards [hae_diff, hne_a, hne_b] with τ hdiff hτa hτb hτ_mem
      rw [Set.uIoc_of_le hs.1] at hτ_mem
      have hτ_icc : τ ∈ Set.Icc t s := ⟨hτ_mem.1.le, hτ_mem.2⟩
      have hτ_oo : τ ∈ Set.Ioo t s :=
        ⟨lt_of_le_of_ne hτ_mem.1.le (Ne.symm hτa), lt_of_le_of_ne hτ_mem.2 hτb⟩
      have hm_diff := hdiff hτ_icc
      have hm_pos : 0 < spatialMin (u τ) := hc0.trans_le (hbd0 τ hτ_icc).1
      have hchain : HasDerivAt (fun r ↦ (spatialMin (u r)) ^ (1 + alpha))
          ((1 + alpha) * (spatialMin (u τ)) ^ (1 + alpha - 1) *
            deriv (fun r ↦ spatialMin (u r)) τ) τ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (Or.inl hm_pos.ne') (p := 1 + alpha)).comp τ
            hm_diff.hasDerivAt
      rw [hchain.deriv, hdanskin τ hτ_oo hm_diff]
    have hpt_lo : ∀ τ ∈ Set.Icc t s, -B₂ ≤
        (1 + alpha) * (spatialMin (u τ)) ^ (1 + alpha - 1) *
          (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
            lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
              (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)) := by
      intro τ hτ
      have hτ_t₀ : τ ∈ Set.Ico t₀ T_fin := ⟨ht.1.trans hτ.1, hτ.2.trans_lt hs_lt⟩
      have hm_pos : 0 < spatialMin (u τ) :=
        spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u τ) (hsol.u_pos (hIcc_ts hτ))
      have hsub1 : 1 + alpha - 1 = alpha := by ring
      have hcancel : (spatialMin (u τ)) ^ (1 + alpha - 1) * (spatialMin (u τ)) ^ (-alpha) = 1 := by
        rw [hsub1, ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
      have hbd := (hrhs_bounds τ hτ_t₀).1
      have hmul := mul_le_mul_of_nonneg_left hbd
        (mul_nonneg h1a.le (Real.rpow_nonneg hm_pos.le (1 + alpha - 1)))
      calc -B₂ = (1 + alpha) * (-(c₂ + c₁ / 2)) *
              ((spatialMin (u τ)) ^ (1 + alpha - 1) * (spatialMin (u τ)) ^ (-alpha)) := by
            rw [hcancel, mul_one]; dsimp [B₂]; ring
        _ = (1 + alpha) * (spatialMin (u τ)) ^ (1 + alpha - 1) *
              (-(c₂ + c₁ / 2) * (spatialMin (u τ)) ^ (-alpha)) := by ring
        _ ≤ _ := hmul
    have hpt_hi : ∀ τ ∈ Set.Icc t s,
        (1 + alpha) * (spatialMin (u τ)) ^ (1 + alpha - 1) *
          (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
            lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
              (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)) ≤ -B₁ := by
      intro τ hτ
      have hτ_t₀ : τ ∈ Set.Ico t₀ T_fin := ⟨ht.1.trans hτ.1, hτ.2.trans_lt hs_lt⟩
      have hm_pos : 0 < spatialMin (u τ) :=
        spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u τ) (hsol.u_pos (hIcc_ts hτ))
      have hsub1 : 1 + alpha - 1 = alpha := by ring
      have hcancel : (spatialMin (u τ)) ^ (1 + alpha - 1) * (spatialMin (u τ)) ^ (-alpha) = 1 := by
        rw [hsub1, ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
      have hbd := (hrhs_bounds τ hτ_t₀).2
      have hmul := mul_le_mul_of_nonneg_left hbd
        (mul_nonneg h1a.le (Real.rpow_nonneg hm_pos.le (1 + alpha - 1)))
      calc _ ≤ (1 + alpha) * (spatialMin (u τ)) ^ (1 + alpha - 1) *
              (-(c₁ / 2) * (spatialMin (u τ)) ^ (-alpha)) := hmul
        _ = (1 + alpha) * (-(c₁ / 2)) *
              ((spatialMin (u τ)) ^ (1 + alpha - 1) * (spatialMin (u τ)) ^ (-alpha)) := by ring
        _ = -B₁ := by rw [hcancel, mul_one]; dsimp [B₁]; ring
    have hlo_int := intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const hint_fn hpt_lo
    have hhi_int := intervalIntegral.integral_mono_on hs.1 hint_fn intervalIntegrable_const hpt_hi
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hlo_int hhi_int
    exact ⟨hlo_int, hhi_int⟩
  have hlim_pow : Tendsto (fun s ↦ (spatialMin (u s)) ^ (1 + alpha))
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
    simpa [Real.zero_rpow h1a.ne'] using hlim_u.rpow_const (Or.inr h1a.le)
  have hpow_bounds : ∀ t ∈ Set.Ico t₀ T_fin,
      B₁ * (T_fin - t) ≤ (spatialMin (u t)) ^ (1 + alpha) ∧
      (spatialMin (u t)) ^ (1 + alpha) ≤ B₂ * (T_fin - t) := by
    intro t ht
    have hnhds_ts : Set.Ico t T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT ht.2
    have hlim_lo : Tendsto (fun s ↦ -B₂ * (s - t))
        (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (-B₂ * (T_fin - t))) :=
      tendsto_const_nhds.mul
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds)
    have hlim_hi : Tendsto (fun s ↦ -B₁ * (s - t))
        (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (-B₁ * (T_fin - t))) :=
      tendsto_const_nhds.mul
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds)
    have hlim_diff : Tendsto
        (fun s ↦ (spatialMin (u s)) ^ (1 + alpha) - (spatialMin (u t)) ^ (1 + alpha))
        (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (0 - (spatialMin (u t)) ^ (1 + alpha))) :=
      hlim_pow.sub tendsto_const_nhds
    have h1 : -B₂ * (T_fin - t) ≤ 0 - (spatialMin (u t)) ^ (1 + alpha) :=
      le_of_tendsto_of_tendsto hlim_lo hlim_diff
        (Filter.mem_of_superset hnhds_ts fun s hs ↦ (hint_ts t ht s ⟨hs.1, hs.2.le⟩ hs.2).1)
    have h2 : 0 - (spatialMin (u t)) ^ (1 + alpha) ≤ -B₁ * (T_fin - t) :=
      le_of_tendsto_of_tendsto hlim_diff hlim_hi
        (Filter.mem_of_superset hnhds_ts fun s hs ↦ (hint_ts t ht s ⟨hs.1, hs.2.le⟩ hs.2).2)
    exact ⟨by linarith, by linarith⟩
  have heq_pow : AsympEquiv T_fin (fun t ↦ T_fin - t)
      (fun t ↦ (spatialMin (u t)) ^ (1 + alpha)) :=
    AsympEquiv.of_eventually ⟨B₁, hB₁, B₂, hB₂, t₀, ht₀, hpow_bounds⟩
  have h1a_inv : 0 < (1 : ℝ) / (1 + alpha) := one_div_pos.mpr h1a
  have hroot := heq_pow.rpow_of_nonneg h1a_inv.le
    ⟨t₀, ht₀, fun t ht ↦ sub_nonneg.mpr ht.2.le⟩
    ⟨t₀, ht₀, fun t ht ↦ Real.rpow_nonneg
      (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t)
        (hsol.u_pos (by rw [timeInterval_coe]; exact ⟨ht₀.1.trans ht.1, ht.2⟩))).le _⟩
  refine hroot.congr_right ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  have hm_nn : 0 ≤ spatialMin (u t) :=
    (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t)
      (hsol.u_pos (by rw [timeInterval_coe]; exact ⟨ht₀.1.trans ht.1, ht.2⟩))).le
  rw [← Real.rpow_mul hm_nn, mul_one_div_cancel h1a.ne', Real.rpow_one]

/-- Quenching rates for non-simultaneous quenching (Theorem 1.3, `teo.tasas.mosimultena`):
1. If $v(x, t) \ge \delta > 0$ on $\overline{\Omega} \times [0, T)$, then $q - \alpha < 1$ and
   $\min_{x \in \overline{\Omega}} u(x, t) \sim (T - t)^{\frac{1}{1 + \alpha}}$ as $t \nearrow T$.
2. If $u(x, t) \ge \delta > 0$ on $\overline{\Omega} \times [0, T)$, then $p - \beta < 1$ and
   $\min_{x \in \overline{\Omega}} v(x, t) \sim (T - t)^{\frac{1}{1 + \beta}}$ as $t \nearrow T$. -/
theorem nonsimultaneous_quenching_rate {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v) :
    ((∃ δ > 0, ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ v t x) →
      q - alpha < 1 ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + alpha)))
        (fun t ↦ spatialMin (u t))) ∧
    ((∃ δ > 0, ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ u t x) →
      p - beta < 1 ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + beta)))
        (fun t ↦ spatialMin (v t))) :=
  ⟨fun ⟨_, hδ, hv⟩ ↦ nonsimultaneous_quenching_rate_u hΩ hJ hp hsol hq hδ hv,
   fun ⟨_, hδ, hu⟩ ↦ nonsimultaneous_quenching_rate_u hΩ hJ (isPosParams_swap_rates hp)
     (isClassicalSolution_swap_rates hsol) (quenches_swap_rates hq) hδ hu⟩

end NonsimultaneousRates

end Papers.arxiv_2512_13291
