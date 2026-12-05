/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04498.EnergyIdentity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Pseudo-Parabolic Equation: Modified Energy Monotonicity and Levine Concavity

Formalization of the monotonicity of $K(t) = -E(u(t), t)$ (`\eqref{eq:K-derivative}`) and Levine's
concavity lemma (Lemma 2.5) in `arXiv:2506.04498v3`.

## Main declarations

- `Papers.arxiv_2506_04498.negModifiedEnergy_hasDerivWithinAt_ge`
- `Papers.arxiv_2506_04498.negModifiedEnergy_hasDerivAt_ge`
- `Papers.arxiv_2506_04498.negModifiedEnergy_mono`
- `Papers.arxiv_2506_04498.levine_concavity_bound`
- `Papers.arxiv_2506_04498.levine_concavity_bound_le`
- `Papers.arxiv_2506_04498.levine_concavity_bound_ae`
- `Papers.arxiv_2506_04498.levine_concavity_bound_ae_le`

## Source correspondence

- `manuscript_v1.3.tex` (`arXiv:2506.04498v3`):
  - Equation `\eqref{eq:K-derivative}`: `negModifiedEnergy_hasDerivWithinAt_ge`,
    `negModifiedEnergy_hasDerivAt_ge`, `negModifiedEnergy_mono`.
  - Lemma 2.5: `levine_concavity_bound`, `levine_concavity_bound_le`,
    `levine_concavity_bound_ae`, `levine_concavity_bound_ae_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

private lemma continuousOn_deriv_p_div_sq_prod {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (p z.1) z.2 / (p z.1 z.2) ^ 2)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici 0) := by
  obtain ⟨hpMin2, _, _, hp_bounds, _, hp_cont, _, hpt_cont, _⟩ := hp
  refine hpt_cont.div (hp_cont.pow 2) fun z hz ↦ ?_
  have : 2 < p z.1 z.2 := by linarith [(hp_bounds z.1 hz.1 z.2 hz.2).1]
  positivity

private lemma integrable_deriv_p_div_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ deriv (p x) t / (p x t) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  (((continuousOn_deriv_p_div_sq_prod hp).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, ht⟩).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

private lemma tendsto_integral_slope_of_hasDerivWithinAt {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Tstar t : ℝ} (ht : t ∈ Ico 0 Tstar)
    (hdiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ s ∈ Icc 0 ((t + Tstar) / 2),
      HasDerivWithinAt (fun τ ↦ F τ x) (F' s x) (Icc 0 ((t + Tstar) / 2)) s)
    (hbound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ s ∈ Icc 0 ((t + Tstar) / 2),
      |F' s x| ≤ g x)
    (hg_int : IntegrableOn g (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hF_int : ∀ s ∈ Icc 0 ((t + Tstar) / 2),
      IntegrableOn (F s) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hF't_int : IntegrableOn (F' t) (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Tendsto (fun s ↦
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F s x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F t x)) / (s - t))
      (nhdsWithin t (Ici 0 \ {t}))
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F' t x)) := by
  set T₁ := (t + Tstar) / 2
  have hT₁_lt : t < T₁ := by dsimp [T₁]; linarith [ht.2]
  have hI_mem : Iio T₁ ∩ (Ici 0 \ {t}) ∈ nhdsWithin t (Ici 0 \ {t}) :=
    inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hT₁_lt)) self_mem_nhdsWithin
  have h_lim_zero : Tendsto (fun s ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |(F s x - F t x) / (s - t) - F' t x|)
      (nhdsWithin t (Ici 0 \ {t})) (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * g x) ?_ ?_
      (hg_int.const_mul 2) ?_
    · refine Filter.eventually_of_mem hI_mem fun s hs ↦ ?_
      exact ((((hF_int s ⟨hs.2.1, hs.1.le⟩).sub (hF_int t ⟨ht.1, hT₁_lt.le⟩)).div_const _).sub
        hF't_int).aestronglyMeasurable.norm
    · refine Filter.eventually_of_mem hI_mem fun s hs ↦ ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hmvt := (convex_Icc (0 : ℝ) T₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ ↦ hdiff x hx τ hτ) (fun τ hτ ↦ by simpa [Real.norm_eq_abs] using hbound x hx τ hτ)
        ⟨ht.1, hT₁_lt.le⟩ ⟨hs.2.1, hs.1.le⟩
      rw [Real.norm_eq_abs] at hmvt
      have hdiv : |(F s x - F t x) / (s - t)| ≤ g x := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs.2.2))]; exact hmvt
      have htb := hbound x hx t ⟨ht.1, hT₁_lt.le⟩
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by linarith)
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hd := hdiff x hx t ⟨ht.1, hT₁_lt.le⟩
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hnhds_le : nhdsWithin t (Ici 0 \ {t}) ≤ nhdsWithin t (Icc 0 T₁ \ {t}) :=
        nhdsWithin_le_iff.mpr (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iio T₁, Iio_mem_nhds hT₁_lt, fun s hs ↦ ⟨⟨hs.2.1, hs.1.le⟩, hs.2.2⟩⟩)
      have hslope : Tendsto (fun s ↦ (F s x - F t x) / (s - t))
          (nhdsWithin t (Ici 0 \ {t})) (𝓝 (F' t x)) :=
        (hd.mono_left hnhds_le).congr'
          (by filter_upwards [self_mem_nhdsWithin] with s _; simp [slope_def_field])
      simpa [sub_self, abs_zero] using (hslope.sub_const (F' t x)).abs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_lim_zero
  filter_upwards [hI_mem] with s hs
  have hsub_int : IntegrableOn (fun x ↦ (F s x - F t x) / (s - t))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ((hF_int s ⟨hs.2.1, hs.1.le⟩).sub (hF_int t ⟨ht.1, hT₁_lt.le⟩)).div_const (s - t)
  rw [Real.norm_eq_abs, ← integral_sub (hF_int s ⟨hs.2.1, hs.1.le⟩) (hF_int t ⟨ht.1, hT₁_lt.le⟩),
    ← integral_div, ← integral_sub hsub_int hF't_int]
  exact abs_integral_le_integral_abs

private lemma hasDerivWithinAt_integral_one_div_p {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) {Tstar : ℝ}
    {t : ℝ} (ht : t ∈ Ico 0 Tstar) :
    HasDerivWithinAt (fun s ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 / p x s)
      (-(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), deriv (p x) t / (p x t) ^ 2))
      (Ici 0) t := by
  have ⟨hpMin2, _, _, hp_bounds, _, hp_cont, hp_diff, _, _⟩ := hp
  set T₁ := (t + Tstar) / 2
  have hT₁_pos : 0 < T₁ := by dsimp [T₁]; linarith [ht.1, ht.2]
  have hcont_r : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (p z.1) z.2 / (p z.1 z.2) ^ 2)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc 0 T₁) :=
    (continuousOn_deriv_p_div_sq_prod hp).mono (Set.prod_mono subset_rfl Icc_subset_Ici_self)
  obtain ⟨M, hM⟩ := (hΩ.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hcont_r
  rw [hasDerivWithinAt_iff_tendsto_slope, ← integral_neg]
  refine (tendsto_integral_slope_of_hasDerivWithinAt
    (F := fun s x ↦ 1 / p x s) (F' := fun s x ↦ -(deriv (p x) s / (p x s) ^ 2))
    ht (fun x hx s hs ↦ ?_) (fun x hx s hs ↦ ?_)
    (integrableOn_const (C := max M 0) hΩ.measure_lt_top.ne) (fun s hs ↦ ?_)
    (integrable_deriv_p_div_sq hΩ hp ht.1).neg).congr' ?_
  · have hps2 : 2 < p x s := by linarith [(hp_bounds x (subset_closure hx) s hs.1).1]
    have hp_ne : p x s ≠ 0 := by positivity
    have hinv : HasDerivWithinAt (fun τ ↦ (p x τ)⁻¹) (-(deriv (p x) s / p x s ^ 2))
        (Icc 0 T₁) s :=
      (((hp_diff x (subset_closure hx) s hs.1).hasDerivAt.inv hp_ne).congr_deriv
        (by ring)).hasDerivWithinAt
    simpa only [one_div] using hinv
  · rw [abs_neg]
    exact (hM (x, s) ⟨subset_closure hx, hs⟩).trans (le_max_left M 0)
  · have hcont_s : ContinuousOn (fun x ↦ 1 / p x s)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      continuousOn_const.div (hp_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx ↦ ⟨hx, hs.1⟩) fun x hx ↦ by
          have : 2 < p x s := by linarith [(hp_bounds x hx s hs.1).1]
          positivity
    exact (hcont_s.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  · filter_upwards [self_mem_nhdsWithin] with s _; simp [slope_def_field]

private lemma continuousOn_integral_deriv_p_div_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) {Tstar : ℝ} :
    ContinuousOn (fun s ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      deriv (p x) s / (p x s) ^ 2) (Ico 0 Tstar) := by
  intro t ht
  set T₁ := (t + Tstar) / 2
  have hT₁_lt : t < T₁ := by dsimp [T₁]; linarith [ht.2]
  have hcont_r : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (p z.1) z.2 / (p z.1 z.2) ^ 2)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc 0 T₁) :=
    (continuousOn_deriv_p_div_sq_prod hp).mono (Set.prod_mono subset_rfl Icc_subset_Ici_self)
  obtain ⟨M, hM⟩ := (hΩ.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hcont_r
  set M' := max M 0
  have hI_mem : Iio T₁ ∩ Ico 0 Tstar ∈ nhdsWithin t (Ico 0 Tstar) :=
    inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hT₁_lt)) self_mem_nhdsWithin
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M')
    (by
      filter_upwards [hI_mem] with s hs
      exact (integrable_deriv_p_div_sq hΩ hp hs.2.1).aestronglyMeasurable)
    (by
      filter_upwards [hI_mem] with s hs
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact (hM (x, s) ⟨subset_closure hx, ⟨hs.2.1, hs.1.le⟩⟩).trans (le_max_left M 0))
    (integrableOn_const (C := M') hΩ.measure_lt_top.ne)
    (by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hcomp : ContinuousOn (fun s ↦ deriv (p x) s / (p x s) ^ 2) (Ico 0 Tstar) :=
        (continuousOn_deriv_p_div_sq_prod hp).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨subset_closure hx, hs.1⟩
      exact (hcomp.continuousWithinAt ht).tendsto)

/-- Right/within-`[0, ∞)` derivative and lower bound for $K(t) = -E(u(t), t)$ on $[0, T^*)$
(`\eqref{eq:K-derivative}`). -/
theorem negModifiedEnergy_hasDerivWithinAt_ge {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) :
    ∃ K' : ℝ → ℝ,
      (∀ t ∈ Ico 0 Tstar,
        HasDerivWithinAt (fun s ↦ -modifiedEnergy p k kInf (u s) s) (K' t) (Ici 0) t) ∧
      ContinuousOn K' (Ico 0 Tstar) ∧
      (∀ t ∈ Ico 0 Tstar,
        ‖hardyL hn Ω (u_t t)‖ ^ 2 +
          ‖W1p.gradient (u_t t : W1p volume Ω 2)‖ ^ 2 ≤ K' t) := by
  let negModifiedEnergyDeriv : ℝ → ℝ := fun t ↦
    (‖hardyL hn Ω (u_t t)‖ ^ 2 +
        ‖W1p.gradient (u_t t : W1p volume Ω 2)‖ ^ 2 +
        deriv k t * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t) +
        k t * pTerm Ω p u t) +
      kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), deriv (p x) t / (p x t) ^ 2
  refine ⟨negModifiedEnergyDeriv, ?_, ?_, ?_⟩
  · intro t ht
    have hE := (energyFunctional_hasDerivWithinAt hn hΩ hp hk hu ht).neg
    have hp_d := (hasDerivWithinAt_integral_one_div_p hΩ hp ht).const_mul kInf
    refine ((hE.sub hp_d).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        simp only [Pi.sub_apply, Pi.neg_apply, modifiedEnergy_def]; ring)
      (by simp only [Pi.sub_apply, Pi.neg_apply, modifiedEnergy_def]; ring)).congr_deriv ?_
    dsimp [negModifiedEnergyDeriv]; ring
  · dsimp [negModifiedEnergyDeriv]
    exact (continuousOn_energy_dissipation hn hΩ hp hk hu).add
      (continuousOn_const.mul (continuousOn_integral_deriv_p_div_sq hΩ hp))
  · intro t ht
    have hp_est := neg_coeff_mul_pTerm_le hn hΩ hp hk u ht.1
    obtain ⟨hpMin2, _, _, hp_bounds, _, _, _, _, _⟩ := hp
    obtain ⟨_, _, _, hk_deriv, _⟩ := hk
    have h_int_nonneg : 0 ≤ deriv k t * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t := by
      refine mul_nonneg (hk_deriv t ht.1) (setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ ?_)
      have : 2 < p x t := by linarith [(hp_bounds x (subset_closure hx) t ht.1).1]
      positivity
    dsimp [negModifiedEnergyDeriv]
    have h_le_sum : 0 ≤ deriv k t * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t) +
        (k t * pTerm Ω p u t +
          kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), deriv (p x) t / (p x t) ^ 2) := by
      linarith
    linarith

/-- Ambient derivative and lower bound for $K(t) = -E(u(t), t)$ on $(0, T^*)$
(`\eqref{eq:K-derivative}`). -/
theorem negModifiedEnergy_hasDerivAt_ge {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) :
    ∃ K' : ℝ → ℝ,
      (∀ t ∈ Ioo 0 Tstar,
        HasDerivAt (fun s ↦ -modifiedEnergy p k kInf (u s) s) (K' t) t) ∧
      ContinuousOn K' (Ico 0 Tstar) ∧
      (∀ t ∈ Ico 0 Tstar,
        ‖hardyL hn Ω (u_t t)‖ ^ 2 +
          ‖W1p.gradient (u_t t : W1p volume Ω 2)‖ ^ 2 ≤ K' t) := by
  obtain ⟨K', hK'_within, hK'_cont, hK'_ge⟩ :=
    negModifiedEnergy_hasDerivWithinAt_ge hn hΩ hp hk hu
  exact ⟨K', fun t ht ↦ (hK'_within t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1),
    hK'_cont, hK'_ge⟩

/-- Monotonicity of $K(t) = -E(u(t), t)$ on $[0, T^*)$ (`\eqref{eq:K-derivative}`). -/
theorem negModifiedEnergy_mono {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) :
    MonotoneOn (fun s ↦ -modifiedEnergy p k kInf (u s) s) (Ico 0 Tstar) := by
  obtain ⟨K', hK'_within, _, hK'_ge⟩ :=
    negModifiedEnergy_hasDerivWithinAt_ge hn hΩ hp hk hu
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 Tstar)
    (fun t ht ↦ (hK'_within t ht).continuousWithinAt.mono Ico_subset_Ici_self)
    (fun t ht ↦ by
      rw [interior_Ico] at ht
      exact ((hK'_within t ⟨ht.1.le, ht.2⟩).hasDerivAt
        (Ici_mem_nhds ht.1)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Ico] at ht
  have hmem : t ∈ Ico 0 Tstar := ⟨ht.1.le, ht.2⟩
  rw [((hK'_within t hmem).hasDerivAt (Ici_mem_nhds ht.1)).deriv]
  have hge := hK'_ge t hmem
  have hnonneg : 0 ≤ ‖hardyL hn Ω (u_t t)‖ ^ 2 +
      ‖W1p.gradient (u_t t : W1p volume Ω 2)‖ ^ 2 := by positivity
  linarith

/-- Levine's concavity lemma (Lemma 2.5): if $\theta > 0$, $\tau > 0$,
$\psi > 0$ on $[0, \tau]$ with $\psi(0) > 0$, $\psi'(0) > 0$, $\psi'' \in C([0, \tau])$, and
$\psi''(t)\psi(t) - (1 + \theta)(\psi'(t))^2 \ge 0$ on $(0, \tau)$, then
$\tau < \frac{\psi(0)}{\theta \psi'(0)}$. -/
theorem levine_concavity_bound {θ τ : ℝ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Icc 0 τ, 0 < ψ t)
    (hψ_deriv : ∀ t ∈ Icc 0 τ, HasDerivAt ψ (ψ' t) t)
    (hψ'_deriv : ∀ t ∈ Ioo 0 τ, HasDerivAt ψ' (ψ'' t) t)
    (hψ'_cont : ContinuousOn ψ' (Icc 0 τ))
    (hψ''_cont : ContinuousOn ψ'' (Icc 0 τ))
    (hconc : ∀ t ∈ Ioo 0 τ, 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) :
    τ < ψ 0 / (θ * ψ' 0) := by
  let h : ℝ → ℝ := fun t ↦ ψ t ^ (-θ)
  let h' : ℝ → ℝ := fun t ↦ -θ * ψ t ^ (-θ - 1) * ψ' t
  let h'' : ℝ → ℝ := fun t ↦ -θ * ψ t ^ (-θ - 2) * (ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2)
  have hh_deriv : ∀ t ∈ Icc 0 τ, HasDerivAt h (h' t) t := fun t ht ↦
    (Real.hasStrictDerivAt_rpow_const_of_ne (hψ_pos t ht).ne' (-θ)).hasDerivAt.comp t
      (hψ_deriv t ht)
  have hh'_deriv : ∀ t ∈ Ioo 0 τ, HasDerivAt h' (h'' t) t := by
    intro t ht
    have ht_cc := Ioo_subset_Icc_self ht
    have hψt := hψ_pos t ht_cc
    have hd1 := ((Real.hasStrictDerivAt_rpow_const_of_ne hψt.ne' (-θ - 1)).hasDerivAt.comp t
      (hψ_deriv t ht_cc)).const_mul (-θ)
    refine (hd1.mul (hψ'_deriv t ht)).congr_deriv ?_
    dsimp [Function.comp_def, h'']
    calc -θ * ((-θ - 1) * ψ t ^ (-θ - 1 - 1) * ψ' t) * ψ' t +
          -θ * ψ t ^ (-θ - 1) * ψ'' t
        = -θ * ((-θ - 1) * ψ t ^ (-θ - 2) * (ψ' t) ^ 2 +
            ψ t ^ (-θ - 2) * ψ t * ψ'' t) := by
          rw [show -θ - 1 - 1 = -θ - 2 by ring,
            show -θ - 1 = (-θ - 2) + 1 by ring, Real.rpow_add hψt, Real.rpow_one]
          ring
      _ = -θ * ψ t ^ (-θ - 2) * (ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) := by ring
  have hh''_cont : ContinuousOn h'' (Icc 0 τ) := by
    have hψ_cont : ContinuousOn ψ (Icc 0 τ) :=
      fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
    refine (continuousOn_const.mul (hψ_cont.rpow_const fun t ht ↦ Or.inl (hψ_pos t ht).ne')).mul ?_
    exact (hψ''_cont.mul hψ_cont).sub (continuousOn_const.mul (hψ'_cont.pow 2))
  have hh'_cont : ContinuousOn h' (Icc 0 τ) := by
    have hψ_cont : ContinuousOn ψ (Icc 0 τ) :=
      fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul
      (hψ_cont.rpow_const fun t ht ↦ Or.inl (hψ_pos t ht).ne')).mul hψ'_cont
  have hh'_le : ∀ t ∈ Icc 0 τ, h' t ≤ h' 0 := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
    have hint : IntervalIntegrable h'' volume 0 t :=
      (hh''_cont.mono hsub).intervalIntegrable_of_Icc ht.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hh'_cont.mono hsub) (fun s hs ↦ hh'_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) hint
    have hnonpos : ∫ s in (0 : ℝ)..t, h'' s ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht.1, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsτ : s ∈ Ioo 0 τ := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hψs := hψ_pos s (Ioo_subset_Icc_self hsτ)
      have hc := hconc s hsτ
      dsimp [h'']
      have : 0 ≤ θ * ψ s ^ (-θ - 2) * (ψ'' s * ψ s - (1 + θ) * (ψ' s) ^ 2) := by positivity
      linarith
    linarith
  have hh_int : IntervalIntegrable h' volume 0 τ :=
    hh'_cont.intervalIntegrable_of_Icc hτ.le
  have hftc_h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hh_deriv t (by simpa [uIcc_of_le hτ.le] using ht)) hh_int
  have h_le_lin : h τ - h 0 ≤ τ * h' 0 := by
    rw [← hftc_h]
    simpa using intervalIntegral.integral_mono_on hτ.le hh_int
      (continuous_const.intervalIntegrable 0 τ) hh'_le
  have hhτ_pos : 0 < h τ := Real.rpow_pos_of_pos (hψ_pos τ ⟨hτ.le, le_rfl⟩) _
  have hh0_split : h 0 = ψ 0 ^ (-θ - 1) * ψ 0 := by
    dsimp [h]
    conv_lhs => rw [show -θ = (-θ - 1) + 1 by ring, Real.rpow_add hψ0, Real.rpow_one]
  rw [lt_div_iff₀ (mul_pos hθ hψ'0)]
  refine lt_of_mul_lt_mul_left ?_ (Real.rpow_pos_of_pos hψ0 (-θ - 1)).le
  dsimp [h'] at h_le_lin
  rw [hh0_split] at h_le_lin
  nlinarith

/-- Consequent upper bound on the interval length in Levine's concavity lemma
(Lemma 2.5): if the concavity hypotheses hold on $[0, T)$, then
$T \le \frac{\psi(0)}{\theta \psi'(0)}$. -/
theorem levine_concavity_bound_le {θ T : ℝ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hθ : 0 < θ) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Ico 0 T, 0 < ψ t)
    (hψ_deriv : ∀ t ∈ Ico 0 T, HasDerivAt ψ (ψ' t) t)
    (hψ'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ' (ψ'' t) t)
    (hψ'_cont : ContinuousOn ψ' (Ico 0 T))
    (hψ''_cont : ContinuousOn ψ'' (Ico 0 T))
    (hconc : ∀ t ∈ Ioo 0 T, 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) :
    T ≤ ψ 0 / (θ * ψ' 0) := by
  have hpos : 0 < ψ 0 / (θ * ψ' 0) := div_pos hψ0 (mul_pos hθ hψ'0)
  refine le_of_forall_lt fun τ hτ ↦ ?_
  rcases le_or_gt τ 0 with hτ0 | hτ0
  · linarith
  · have hsub_cc : Icc 0 τ ⊆ Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ⟩
    have hsub_oo : Ioo 0 τ ⊆ Ioo 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans hτ⟩
    exact levine_concavity_bound hθ hτ0 hψ0 hψ'0
      (fun t ht ↦ hψ_pos t (hsub_cc ht))
      (fun t ht ↦ hψ_deriv t (hsub_cc ht))
      (fun t ht ↦ hψ'_deriv t (hsub_oo ht))
      (hψ'_cont.mono hsub_cc)
      (hψ''_cont.mono hsub_cc)
      (fun t ht ↦ hconc t (hsub_oo ht))

private lemma levine_concavity_of_deriv_le {θ τ : ℝ} {ψ ψ' : ℝ → ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Icc 0 τ, 0 < ψ t)
    (hψ_deriv : ∀ t ∈ Icc 0 τ, HasDerivAt ψ (ψ' t) t)
    (hψ'_cont : ContinuousOn ψ' (Icc 0 τ))
    (hh'_le : ∀ t ∈ Icc 0 τ,
      -θ * ψ t ^ (-θ - 1) * ψ' t ≤ -θ * ψ 0 ^ (-θ - 1) * ψ' 0) :
    τ < ψ 0 / (θ * ψ' 0) := by
  let h : ℝ → ℝ := fun t ↦ ψ t ^ (-θ)
  let h' : ℝ → ℝ := fun t ↦ -θ * ψ t ^ (-θ - 1) * ψ' t
  have hh_deriv : ∀ t ∈ Icc 0 τ, HasDerivAt h (h' t) t := fun t ht ↦
    (Real.hasStrictDerivAt_rpow_const_of_ne (hψ_pos t ht).ne' (-θ)).hasDerivAt.comp t
      (hψ_deriv t ht)
  have hh'_cont : ContinuousOn h' (Icc 0 τ) := by
    have hψ_cont : ContinuousOn ψ (Icc 0 τ) :=
      fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul
      (hψ_cont.rpow_const fun t ht ↦ Or.inl (hψ_pos t ht).ne')).mul hψ'_cont
  have hh_int : IntervalIntegrable h' volume 0 τ :=
    hh'_cont.intervalIntegrable_of_Icc hτ.le
  have hftc_h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hh_deriv t (by simpa [uIcc_of_le hτ.le] using ht)) hh_int
  have h_le_lin : h τ - h 0 ≤ τ * h' 0 := by
    have hmono := intervalIntegral.integral_mono_on hτ.le hh_int
      (continuous_const.intervalIntegrable 0 τ) hh'_le
    rw [hftc_h, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  have hhτ_pos : 0 < h τ := Real.rpow_pos_of_pos (hψ_pos τ ⟨hτ.le, le_rfl⟩) _
  have hh0_split : h 0 = ψ 0 ^ (-θ - 1) * ψ 0 := by
    dsimp [h]
    conv_lhs => rw [show -θ = (-θ - 1) + 1 by ring, Real.rpow_add hψ0, Real.rpow_one]
  rw [lt_div_iff₀ (mul_pos hθ hψ'0)]
  refine lt_of_mul_lt_mul_left ?_ (Real.rpow_pos_of_pos hψ0 (-θ - 1)).le
  dsimp [h'] at h_le_lin
  rw [hh0_split] at h_le_lin
  nlinarith

private lemma intervalIntegral_add_mul_eq_sub_of_hasDerivAt {t : ℝ} (ht : 0 ≤ t)
    {a a' b b' : ℝ → ℝ}
    (ha_deriv : ∀ u ∈ Icc 0 t, HasDerivAt a (a' u) u)
    (ha'_cont : ContinuousOn a' (Icc 0 t))
    (hb'_int : IntervalIntegrable b' volume 0 t)
    (hb_ac : ∀ s ∈ Icc 0 t, b s = b 0 + ∫ u in (0 : ℝ)..s, b' u) :
    ∫ s in (0 : ℝ)..t, (a' s * b s + a s * b' s) = a t * b t - a 0 * b 0 := by
  have ha_cont : ContinuousOn a (Icc 0 t) :=
    fun u hu ↦ (ha_deriv u hu).continuousAt.continuousWithinAt
  have hb_cont : ContinuousOn b (Icc 0 t) := by
    have hb'_cc : IntegrableOn b' (uIcc 0 t) volume := by
      rw [uIcc_of_le ht]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hb'_int
    have hprim := intervalIntegral.continuousOn_primitive_interval hb'_cc
    rw [uIcc_of_le ht] at hprim
    exact (continuousOn_const.add hprim).congr fun s hs ↦ hb_ac s hs
  have ha_ftc : ∀ u v : ℝ, u ∈ Icc 0 t → v ∈ Icc 0 t → u ≤ v →
      ∫ x in u..v, a' x = a v - a u := by
    intro u v hu hv huv
    have hsub : uIcc u v ⊆ Icc 0 t := by
      rw [uIcc_of_le huv]
      exact Icc_subset_Icc hu.1 hv.2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ ha_deriv x (hsub hx))
      ((ha'_cont.mono (Icc_subset_Icc hu.1 hv.2)).intervalIntegrable_of_Icc huv)
  let μ₁ : Measure ℝ := volume.restrict (Ioc 0 t)
  let f : ℝ → ℝ → ℝ := fun u s ↦ if s ≤ u then a' u * b' s else 0
  have ha'_int : Integrable a' μ₁ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (ha'_cont.intervalIntegrable_of_Icc ht)
  have hb'_int_m : Integrable b' μ₁ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hb'_int
  have hf_int : Integrable (Function.uncurry f) (μ₁.prod μ₁) := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      (isClosed_le continuous_snd continuous_fst).measurableSet
    have hun : Function.uncurry f =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ a' p.1 * b' p.2) := by
      ext ⟨u, s⟩
      simp [f, Set.indicator_apply]
    rw [hun]
    exact (ha'_int.mul_prod hb'_int_m).indicator hmeas
  have ha'b_int : IntervalIntegrable (fun u ↦ a' u * b u) volume 0 t :=
    (ha'_cont.mul hb_cont).intervalIntegrable_of_Icc ht
  have ha'b0_int : IntervalIntegrable (fun u ↦ a' u * b 0) volume 0 t :=
    (ha'_cont.mul continuousOn_const).intervalIntegrable_of_Icc ht
  have hatb'_int : IntervalIntegrable (fun s ↦ a t * b' s) volume 0 t :=
    hb'_int.const_mul (a t)
  have hab'_int : IntervalIntegrable (fun s ↦ a s * b' s) volume 0 t :=
    hb'_int.continuousOn_mul (by rwa [uIcc_of_le ht])
  have hLHS : ∫ u, ∫ s, f u s ∂μ₁ ∂μ₁ =
      (∫ u in (0 : ℝ)..t, a' u * b u) - (a t - a 0) * b 0 := by
    have hinner : ∀ᵐ u ∂μ₁, ∫ s, f u s ∂μ₁ = a' u * b u - a' u * b 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hind : (fun s ↦ f u s) = (Iic u).indicator (fun s ↦ a' u * b' s) := by
        ext s; simp [f, Set.indicator_apply]
      have hinter : Ioc 0 t ∩ Iic u = Ioc 0 u := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h0, _⟩, hsu⟩ ↦ ⟨h0, hsu⟩,
          fun ⟨h0, hsu⟩ ↦ ⟨⟨h0, hsu.trans hu.2⟩, hsu⟩⟩
      change ∫ s in Ioc 0 t, f u s = a' u * b u - a' u * b 0
      rw [hind, setIntegral_indicator measurableSet_Iic, hinter, integral_const_mul,
        ← intervalIntegral.integral_of_le hu.1.le,
        show ∫ s in (0 : ℝ)..u, b' s = b u - b 0 by linarith [hb_ac u ⟨hu.1.le, hu.2⟩]]
      ring
    rw [integral_congr_ae hinner]
    change ∫ u in Ioc 0 t, (a' u * b u - a' u * b 0) = _
    rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_sub ha'b_int ha'b0_int,
      intervalIntegral.integral_mul_const, ha_ftc 0 t ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht]
  have hRHS : ∫ s, ∫ u, f u s ∂μ₁ ∂μ₁ =
      a t * (b t - b 0) - ∫ s in (0 : ℝ)..t, a s * b' s := by
    have hinner : ∀ᵐ s ∂μ₁, ∫ u, f u s ∂μ₁ = a t * b' s - a s * b' s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hind : (fun u ↦ f u s) = (Ici s).indicator (fun u ↦ a' u * b' s) := by
        ext u; simp [f, Set.indicator_apply]
      have hinter : Ioc 0 t ∩ Ici s = Icc s t := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun ⟨⟨_, hut⟩, hsu⟩ ↦ ⟨hsu, hut⟩,
          fun ⟨hsu, hut⟩ ↦ ⟨⟨hs.1.trans_le hsu, hut⟩, hsu⟩⟩
      change ∫ u in Ioc 0 t, f u s = a t * b' s - a s * b' s
      rw [hind, setIntegral_indicator measurableSet_Ici, hinter,
        setIntegral_congr_set Ioc_ae_eq_Icc.symm, integral_mul_const,
        ← intervalIntegral.integral_of_le hs.2,
        ha_ftc s t ⟨hs.1.le, hs.2⟩ ⟨ht, le_rfl⟩ hs.2]
      ring
    rw [integral_congr_ae hinner]
    change ∫ s in Ioc 0 t, (a t * b' s - a s * b' s) = _
    rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_sub hatb'_int hab'_int,
      intervalIntegral.integral_const_mul,
      show ∫ s in (0 : ℝ)..t, b' s = b t - b 0 by linarith [hb_ac t ⟨ht, le_rfl⟩]]
  have hswap := MeasureTheory.integral_integral_swap hf_int
  rw [hLHS, hRHS] at hswap
  rw [intervalIntegral.integral_add ha'b_int hab'_int]
  linarith

/-- Levine's concavity lemma under locally absolutely continuous $\psi'$ and an a.e.
concavity inequality (Lemma 2.5): if $\theta > 0$, $\tau > 0$,
$\psi > 0$ on $[0, \tau]$ with $\psi(0) > 0$, $\psi'(0) > 0$,
$\psi'(t) = \psi'(0) + \int_0^t \psi''(s)\,ds$ with $\psi'' \in L^1(0, \tau)$, and
$\psi''(t)\psi(t) - (1 + \theta)(\psi'(t))^2 \ge 0$ for a.e. $t \in (0, \tau)$, then
$\tau < \frac{\psi(0)}{\theta \psi'(0)}$. -/
theorem levine_concavity_bound_ae {θ τ : ℝ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Icc 0 τ, 0 < ψ t)
    (hψ_deriv : ∀ t ∈ Icc 0 τ, HasDerivAt ψ (ψ' t) t)
    (hψ''_int : IntervalIntegrable ψ'' volume 0 τ)
    (hψ'_ac : ∀ t ∈ Icc 0 τ, ψ' t = ψ' 0 + ∫ s in (0 : ℝ)..t, ψ'' s)
    (hconc : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) :
    τ < ψ 0 / (θ * ψ' 0) := by
  have hψ_cont : ContinuousOn ψ (Icc 0 τ) :=
    fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hψ'_cont : ContinuousOn ψ' (Icc 0 τ) := by
    have hψ''_cc : IntegrableOn ψ'' (uIcc 0 τ) volume := by
      rw [uIcc_of_le hτ.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).mp hψ''_int
    have hprim := intervalIntegral.continuousOn_primitive_interval hψ''_cc
    rw [uIcc_of_le hτ.le] at hprim
    exact (continuousOn_const.add hprim).congr fun t ht ↦ hψ'_ac t ht
  let a : ℝ → ℝ := fun t ↦ -θ * ψ t ^ (-θ - 1)
  let a' : ℝ → ℝ := fun t ↦ θ * (θ + 1) * ψ t ^ (-θ - 2) * ψ' t
  have ha_deriv : ∀ u ∈ Icc 0 τ, HasDerivAt a (a' u) u := by
    intro u hu
    have hψu := hψ_pos u hu
    refine (((Real.hasStrictDerivAt_rpow_const_of_ne hψu.ne' (-θ - 1)).hasDerivAt.comp u
      (hψ_deriv u hu)).const_mul (-θ)).congr_deriv ?_
    dsimp [Function.comp_def, a']
    rw [show -θ - 1 - 1 = -θ - 2 by ring]
    ring
  have ha'_cont : ContinuousOn a' (Icc 0 τ) :=
    (continuousOn_const.mul
      (hψ_cont.rpow_const fun t ht ↦ Or.inl (hψ_pos t ht).ne')).mul hψ'_cont
  refine levine_concavity_of_deriv_le hθ hτ hψ0 hψ'0 hψ_pos hψ_deriv hψ'_cont ?_
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hψ''_t : IntervalIntegrable ψ'' volume 0 t :=
    hψ''_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hτ.le]; exact hsub)
  have hibp := intervalIntegral_add_mul_eq_sub_of_hasDerivAt ht.1
    (fun u hu ↦ ha_deriv u (hsub hu)) (ha'_cont.mono hsub) hψ''_t
    (fun s hs ↦ hψ'_ac s (hsub hs))
  have hint_nonpos : ∫ s in (0 : ℝ)..t, (a' s * ψ' s + a s * ψ'' s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_nonpos_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hconc] with s hs hcs
    have hψs := hψ_pos s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hid : a' s * ψ' s + a s * ψ'' s =
        -(θ * ψ s ^ (-θ - 2) * (ψ'' s * ψ s - (1 + θ) * (ψ' s) ^ 2)) := by
      dsimp [a, a']
      have hrp : ψ s ^ (-θ - 1) = ψ s ^ (-θ - 2) * ψ s := by
        rw [show -θ - 1 = (-θ - 2) + 1 by ring, Real.rpow_add hψs, Real.rpow_one]
      rw [hrp]
      ring
    rw [hid]
    have hnonneg : 0 ≤ θ * ψ s ^ (-θ - 2) * (ψ'' s * ψ s - (1 + θ) * (ψ' s) ^ 2) := by
      positivity
    exact neg_nonpos.mpr hnonneg
  dsimp [a] at hibp
  linarith

/-- Consequent upper bound on the interval length in Levine's concavity lemma under locally
absolutely continuous $\psi'$ and an a.e. concavity inequality (Lemma 2.5):
if the hypotheses hold on $[0, T)$, then $T \le \frac{\psi(0)}{\theta \psi'(0)}$. -/
theorem levine_concavity_bound_ae_le {θ T : ℝ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hθ : 0 < θ) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Ico 0 T, 0 < ψ t)
    (hψ_deriv : ∀ t ∈ Ico 0 T, HasDerivAt ψ (ψ' t) t)
    (hψ''_int : ∀ τ ∈ Ioo 0 T, IntervalIntegrable ψ'' volume 0 τ)
    (hψ'_ac : ∀ τ ∈ Ioo 0 T, ∀ t ∈ Icc 0 τ, ψ' t = ψ' 0 + ∫ s in (0 : ℝ)..t, ψ'' s)
    (hconc : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) :
    T ≤ ψ 0 / (θ * ψ' 0) := by
  have hpos : 0 < ψ 0 / (θ * ψ' 0) := div_pos hψ0 (mul_pos hθ hψ'0)
  refine le_of_forall_lt fun τ hτ ↦ ?_
  rcases le_or_gt τ 0 with hτ0 | hτ0
  · linarith
  · have hsub_cc : Icc 0 τ ⊆ Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ⟩
    have hsub_oo : Ioo 0 τ ⊆ Ioo 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans hτ⟩
    exact levine_concavity_bound_ae hθ hτ0 hψ0 hψ'0
      (fun t ht ↦ hψ_pos t (hsub_cc ht))
      (fun t ht ↦ hψ_deriv t (hsub_cc ht))
      (hψ''_int τ ⟨hτ0, hτ⟩)
      (hψ'_ac τ ⟨hτ0, hτ⟩)
      (ae_restrict_of_ae_restrict_of_subset hsub_oo hconc)

end Papers.arxiv_2506_04498
