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

public import Papers.arxiv_2506_04498.Embeddings
public import Papers.arxiv_2506_04498.BanachODE

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2506_04498.LocalWellPosednessHelpers

/-!
# Singular Pseudo-Parabolic Equation: Local Well-Posedness and Continuation

Formalization of Proposition 2.3 of `arXiv:2506.04498v3` under standard
Lean axioms:
- Lax-Milgram inversion of the elliptic operator $\mathcal{A} = |x|^{-2} - \Delta$ on
  $W^{1,2}_0(\Omega)$ (imported from `LocalWellPosednessHelpers`);
- local Lipschitz continuity, boundedness, and time continuity of the equivalent ODE vector field
  $G(t, v) = \mathcal{A}^{-1} \mathcal{F}(t, v)$;
- equivalence between weak solutions and Banach-space ODE solutions to
  $u_t = \mathcal{A}^{-1} \mathcal{F}(t, u)$;
- existence, uniqueness, $C^1$ regularity, and blow-up alternative for maximal weak solutions.

## Main declarations

- `Papers.arxiv_2506_04498.weakSolutionOn_exists_c1_representative`
- `Papers.arxiv_2506_04498.weakSolutionOn_unique`
- `Papers.arxiv_2506_04498.weakSolutionIco_c1_on_lt`
- `Papers.arxiv_2506_04498.weakSolutionIco_exists_c1_on_Ico`
- `Papers.arxiv_2506_04498.exists_maximalWeakSolution`
- `Papers.arxiv_2506_04498.maximalWeakSolution_unique`
- `Papers.arxiv_2506_04498.maximalWeakSolution_blowsUp_of_lt_top`
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

private lemma continuousOn_odeRHS_comp {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u : ℝ → W1p0 volume Ω 2} {T : ℝ} (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun t ↦ odeRHS hn hΩ hp k t (u t)) (Icc 0 T) := by
  obtain ⟨R, hR_sub⟩ := (isBounded_iff_subset_closedBall (0 : W1p0 volume Ω 2)).mp
    (isCompact_Icc.image_of_continuousOn hu).isBounded
  set R' : ℝ := max R 0
  obtain ⟨K, hK⟩ := odeRHS_lipschitzOn hn hΩ hp hk R' (le_max_right R 0)
  have h_uncurry : ContinuousOn (uncurry (odeRHS hn hΩ hp k)) (Ici 0 ×ˢ closedBall 0 R') :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry (odeRHS hn hΩ hp k)) K
      (fun t ht ↦ hK t ht) (fun v _ ↦ odeRHS_continuousOn hn hΩ hp hk v)
  have h_maps : MapsTo (fun t ↦ (t, u t)) (Icc 0 T) (Ici 0 ×ˢ closedBall 0 R') := fun t ht ↦
    ⟨ht.1, closedBall_subset_closedBall (le_max_left R 0) (hR_sub (mem_image_of_mem u ht))⟩
  exact h_uncurry.comp (continuousOn_id.prodMk hu) h_maps

private lemma isBanachODESolOn_of_isWeakSolutionOn {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {T : ℝ}
    (hu : IsWeakSolutionOn Ω p k u₀ u u_t T) :
    IsBanachODESolOn (odeRHS hn hΩ hp k) u₀ u T ∧
      u_t =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ odeRHS hn hΩ hp k t (u t) := by
  rcases hu with ⟨hT, hcont, _, hint_eq, hweak⟩
  have hae : u_t =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ odeRHS hn hΩ hp k t (u t) := by
    filter_upwards [hweak, ae_restrict_mem measurableSet_Ioo] with t hwt ht
    exact (satisfiesWeakEqAt_iff_eq_odeRHS hn hΩ hp k ht.1.le (u t) (u_t t)).mp hwt
  have hG_cont : ContinuousOn (fun s ↦ odeRHS hn hΩ hp k s (u s)) (Icc 0 T) :=
    continuousOn_odeRHS_comp hn hΩ hp hk hcont
  have hu_int : ∀ t ∈ Icc 0 T, u t = u₀ + ∫ s in (0 : ℝ)..t, odeRHS hn hΩ hp k s (u s) := by
    intro t ht
    rw [hint_eq t ht, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    congr 1
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have hae_t : u_t =ᵐ[volume.restrict (Ioc 0 t)] fun s ↦ odeRHS hn hΩ hp k s (u s) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_of_ae_restrict_of_subset hsub hae
    exact integral_congr_ae hae_t
  have hu0 : u 0 = u₀ := by
    have h := hu_int 0 ⟨le_rfl, hT.le⟩
    simpa only [intervalIntegral.integral_same, add_zero] using h
  have hderiv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (odeRHS hn hΩ hp k t (u t)) (Icc 0 T) t := by
    intro t ht
    have h_int : IntervalIntegrable (fun s ↦ odeRHS hn hΩ hp k s (u s)) volume 0 t :=
      (hG_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have : SecondCountableTopologyEither ℝ (W1p0 volume Ω 2) :=
      secondCountableTopologyEither_of_left ℝ (W1p0 volume Ω 2)
    have h_meas : StronglyMeasurableAtFilter (fun s ↦ odeRHS hn hΩ hp k s (u s))
        (nhdsWithin t (Icc 0 T)) :=
      hG_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have h_ftc := (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T)
      h_int h_meas (hG_cont t ht)).const_add u₀
    exact h_ftc.congr hu_int (hu_int t ht)
  exact ⟨(isBanachODESolOn_def _ _ _ _).mpr ⟨hT, hu0, hcont, hderiv⟩, hae⟩

private lemma isWeakSolutionOn_of_isBanachODESolOn {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {T : ℝ}
    (hu : IsBanachODESolOn (odeRHS hn hΩ hp k) u₀ u T) :
    IsWeakSolutionOn Ω p k u₀ u (fun t ↦ odeRHS hn hΩ hp k t (u t)) T := by
  rcases (isBanachODESolOn_def _ _ _ _).mp hu with ⟨hT, hu0, hcont, hderiv⟩
  have hG_cont : ContinuousOn (fun t ↦ odeRHS hn hΩ hp k t (u t)) (Icc 0 T) :=
    continuousOn_odeRHS_comp hn hΩ hp hk hcont
  have hmem : MemLp (fun t ↦ odeRHS hn hΩ hp k t (u t)) 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (isCompact_Icc.image_of_continuousOn hG_cont).isBounded
    have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have : SecondCountableTopologyEither ℝ (W1p0 volume Ω 2) :=
      secondCountableTopologyEither_of_left ℝ (W1p0 volume Ω 2)
    refine MemLp.of_bound
      ((hG_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC _ (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
  have hint_eq : ∀ t ∈ Icc 0 T, u t = u₀ + ∫ s in (0 : ℝ)..t, odeRHS hn hΩ hp k s (u s) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hu0]
    · have hderiv_ioo : ∀ s ∈ Ioo 0 t,
          HasDerivWithinAt u (odeRHS hn hΩ hp k s (u s)) (Ioi s) s := by
        intro s hs
        have hmem_nhds : Icc 0 T ∈ nhdsWithin s (Ioi s) :=
          mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, hs.2,
            fun r hr ↦ ⟨hs.1.le.trans hr.2.le, hr.1.le.trans ht.2⟩⟩
        exact (hderiv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).mono_of_mem_nhdsWithin hmem_nhds
      have h_int : IntervalIntegrable (fun s ↦ odeRHS hn hΩ hp k s (u s)) volume 0 t :=
        (hG_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have h_ftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        (hcont.mono (Icc_subset_Icc_right ht.2)) hderiv_ioo h_int
      exact (sub_add_cancel (u t) (u 0)).symm.trans
        ((add_comm (u t - u 0) (u 0)).trans (congrArg₂ (· + ·) hu0 h_ftc.symm))
  have hweak : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      SatisfiesWeakEqAt Ω p k (u t) (odeRHS hn hΩ hp k t (u t)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (satisfiesWeakEqAt_iff_eq_odeRHS hn hΩ hp k ht.1.le (u t) _).mpr rfl
  exact ⟨hT, hcont, hmem, hint_eq, hweak⟩

/-! ### Proposition 2.3: Existence, uniqueness, regularity, and blow-up -/

/-- Every weak solution `(u, u_t)` on `[0, T]` admits a $C^1([0, T); W^{1,2}_0(\Omega))$
representative `(ũ, ũ_t)` agreeing with `u` on `[0, T]` and a.e. with `u_t` on `(0, T)`. -/
theorem weakSolutionOn_exists_c1_representative {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {T : ℝ}
    (hu : IsWeakSolutionOn Ω p k u₀ u u_t T) :
    ∃ ũ ũ_t : ℝ → W1p0 volume Ω 2,
      EqOn ũ u (Icc 0 T) ∧
      ũ_t =ᵐ[volume.restrict (Ioo 0 T)] u_t ∧
      IsWeakSolution Ω p k u₀ ũ ũ_t T := by
  obtain ⟨hode, hae⟩ := isBanachODESolOn_of_isWeakSolutionOn hn hΩ hp hk hu
  let ũ : ℝ → W1p0 volume Ω 2 :=
    fun t ↦ if 0 ≤ t then u t else u₀ + t • odeRHS hn hΩ hp k 0 u₀
  let ũ_t : ℝ → W1p0 volume Ω 2 := fun t ↦ odeRHS hn hΩ hp k t (ũ t)
  have hc1 : EqOn ũ u (Icc 0 T) ∧ ũ 0 = u₀ ∧
      (∀ t ∈ Ico 0 T, HasDerivAt ũ (ũ_t t) t) ∧ ContinuousOn ũ_t (Ico 0 T) := by
    have h := banachODE_c1_ext (odeRHS_continuousOn hn hΩ hp hk)
      (odeRHS_lipschitzOn hn hΩ hp hk) hode
    dsimp only at h
    exact h
  refine ⟨ũ, ũ_t, hc1.1, ?_, hu.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, fun t ht ↦ ?_⟩
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t hteq ht
    have hũt : ũ t = u t := hc1.1 (Ioo_subset_Icc_self ht)
    exact (congrArg (odeRHS hn hΩ hp k t) hũt).trans hteq.symm
  · exact (satisfiesWeakEqAt_iff_eq_odeRHS hn hΩ hp k ht.1 (ũ t) _).mpr rfl

/-- Uniqueness of weak solutions on compact intervals: any two weak solutions with the same
initial datum `u₀` coincide on `[0, min T₁ T₂]`. -/
theorem weakSolutionOn_unique {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u₁ u₁_t u₂ u₂_t : ℝ → W1p0 volume Ω 2} {T₁ T₂ : ℝ}
    (hu₁ : IsWeakSolutionOn Ω p k u₀ u₁ u₁_t T₁)
    (hu₂ : IsWeakSolutionOn Ω p k u₀ u₂ u₂_t T₂) :
    ∀ t ∈ Icc 0 (min T₁ T₂), u₁ t = u₂ t :=
  banachODE_unique_on (odeRHS_lipschitzOn hn hΩ hp hk)
    (isBanachODESolOn_of_isWeakSolutionOn hn hΩ hp hk hu₁).1
    (isBanachODESolOn_of_isWeakSolutionOn hn hΩ hp hk hu₂).1

/-- Any weak solution on `[0, T^*)` admits a $C^1([0, T); W^{1,2}_0(\Omega))$ representative
for every `0 < T < T^*`. -/
theorem weakSolutionIco_c1_on_lt {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞}
    (hu : IsWeakSolutionIco Ω p k u₀ u Tstar)
    {T : ℝ} (hT : 0 < T) (hTT : ENNReal.ofReal T < Tstar) :
    ∃ ũ u_t : ℝ → W1p0 volume Ω 2,
      EqOn ũ u (Icc 0 T) ∧ IsWeakSolution Ω p k u₀ ũ u_t T := by
  obtain ⟨u_t', huT⟩ := hu.2 T hT hTT
  obtain ⟨ũ, ũ_t, heq, _, hws⟩ := weakSolutionOn_exists_c1_representative hn hΩ hp hk huT
  exact ⟨ũ, ũ_t, heq, hws⟩

/-- Every weak solution on a finite half-open interval `[0, T^*)` (`T^* < ∞`) admits a single
$C^1([0, T^*); W^{1,2}_0(\Omega))$ representative `(ũ, u_t)` agreeing with `u` on `[0, T^*)`. -/
theorem weakSolutionIco_exists_c1_on_Ico {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞}
    (hu : IsWeakSolutionIco Ω p k u₀ u Tstar) (hfin : Tstar < ⊤) :
    ∃ ũ u_t : ℝ → W1p0 volume Ω 2,
      EqOn ũ u (Ico 0 Tstar.toReal) ∧
      IsWeakSolution Ω p k u₀ ũ u_t Tstar.toReal := by
  have hTstar_pos : 0 < Tstar.toReal := ENNReal.toReal_pos hu.1.ne' hfin.ne
  let ũ : ℝ → W1p0 volume Ω 2 :=
    fun t ↦ if 0 ≤ t then u t else u₀ + t • odeRHS hn hΩ hp k 0 u₀
  let u_t : ℝ → W1p0 volume Ω 2 := fun t ↦ odeRHS hn hΩ hp k t (ũ t)
  have h_on_T : ∀ T : ℝ, 0 < T → T < Tstar.toReal →
      ũ 0 = u₀ ∧ (∀ t ∈ Ico 0 T, HasDerivAt ũ (u_t t) t) ∧ ContinuousOn u_t (Ico 0 T) := by
    intro T hT hTT_real
    have hTT : ENNReal.ofReal T < Tstar :=
      lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff hTstar_pos).mpr hTT_real)
        (ENNReal.ofReal_toReal hfin.ne)
    obtain ⟨u_t', huT⟩ := hu.2 T hT hTT
    obtain ⟨hode, _⟩ := isBanachODESolOn_of_isWeakSolutionOn hn hΩ hp hk huT
    have hc1 := banachODE_c1_ext (odeRHS_continuousOn hn hΩ hp hk)
      (odeRHS_lipschitzOn hn hΩ hp hk) hode
    dsimp only at hc1
    exact ⟨hc1.2.1, hc1.2.2.1, hc1.2.2.2⟩
  refine ⟨ũ, u_t, fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h,
    hTstar_pos, ?_, ?_, ?_, ?_⟩
  · exact (h_on_T (Tstar.toReal / 2) (by linarith) (by linarith)).1
  · intro t ht
    have hT_pos : 0 < (t + Tstar.toReal) / 2 := by linarith [ht.1, ht.2]
    have hT_lt : (t + Tstar.toReal) / 2 < Tstar.toReal := by linarith [ht.2]
    have ht_lt : t < (t + Tstar.toReal) / 2 := by linarith [ht.2]
    exact (h_on_T ((t + Tstar.toReal) / 2) hT_pos hT_lt).2.1 t ⟨ht.1, ht_lt⟩
  · intro t ht
    set T : ℝ := (t + Tstar.toReal) / 2
    have hT_def : T = (t + Tstar.toReal) / 2 := rfl
    have hT_pos : 0 < T := by rw [hT_def]; linarith [ht.1, ht.2]
    have hT_lt : T < Tstar.toReal := by rw [hT_def]; linarith [ht.2]
    have ht_lt : t < T := by rw [hT_def]; linarith [ht.2]
    have hcontT := (h_on_T T hT_pos hT_lt).2.2 t ⟨ht.1, ht_lt⟩
    have hmem : Ico 0 T ∈ nhdsWithin t (Ico 0 Tstar.toReal) :=
      mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht_lt, fun s hs ↦ ⟨hs.2.1, hs.1⟩⟩
    exact hcontT.mono_of_mem_nhdsWithin hmem
  · intro t ht
    exact (satisfiesWeakEqAt_iff_eq_odeRHS hn hΩ hp k ht.1 (ũ t) _).mpr rfl

private lemma exists_maximalWeakSolution_with_norm_blowup {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    (u₀ : W1p0 volume Ω 2) :
    ∃ (Tstar : ℝ≥0∞) (u : ℝ → W1p0 volume Ω 2),
      IsMaximalWeakSolution Ω p k u₀ u Tstar ∧
      (Tstar < ⊤ →
        Filter.limsup (fun t ↦ (‖u t‖ : EReal))
          (nhdsWithin Tstar.toReal (Iio Tstar.toReal)) = ⊤) := by
  obtain ⟨Tstar, u, hpos, _, hsol, hmax, hblow⟩ := banachODE_exists_maximal
    (odeRHS_continuousOn hn hΩ hp hk)
    (odeRHS_lipschitzOn hn hΩ hp hk)
    (odeRHS_bdd hn hΩ hp hk) u₀
  refine ⟨Tstar, u, ⟨⟨hpos, fun T hT hlt ↦ ⟨_,
    isWeakSolutionOn_of_isBanachODESolOn hn hΩ hp hk (hsol T hT hlt)⟩⟩,
    fun T' v v_t _ hT_gt hv _ ↦ ?_⟩, hblow⟩
  have hlt := (hmax T' v (isBanachODESolOn_of_isWeakSolutionOn hn hΩ hp hk hv).1).1
  exact not_lt.mpr hlt.le hT_gt

/-- Proposition 2.3, existence: for every $u_0 \in W^{1,2}_0(\Omega)$,
there exists a maximal weak solution $u$ on $[0, T^*)$ with $T^* \in (0, \infty]$. -/
theorem exists_maximalWeakSolution {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    (u₀ : W1p0 volume Ω 2) :
    ∃ (Tstar : ℝ≥0∞) (u : ℝ → W1p0 volume Ω 2),
      IsMaximalWeakSolution Ω p k u₀ u Tstar := by
  obtain ⟨Tstar, u, hmax, _⟩ := exists_maximalWeakSolution_with_norm_blowup hn hΩ hp hk u₀
  exact ⟨Tstar, u, hmax⟩

private lemma exists_ofReal_between {a b : ℝ≥0∞} (ha : 0 < a) (hab : a < b) :
    ∃ T : ℝ, 0 < T ∧ a < ENNReal.ofReal T ∧ ENNReal.ofReal T < b := by
  have ha_ne : a ≠ ⊤ := ne_top_of_lt hab
  have ha0 : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_ne
  have ha_eq : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal ha_ne
  by_cases hb : b = ⊤
  · subst hb
    refine ⟨a.toReal + 1, by linarith, ?_, ENNReal.ofReal_lt_top⟩
    exact lt_of_eq_of_lt ha_eq.symm ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  · have hab_r : a.toReal < b.toReal := ENNReal.toReal_strict_mono hb hab
    have hb_eq : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hb
    refine ⟨(a.toReal + b.toReal) / 2, by linarith, ?_, ?_⟩
    · exact lt_of_eq_of_lt ha_eq.symm
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    · exact lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hb_eq

/-- Proposition 2.3, uniqueness: any two maximal weak solutions with the
same initial datum have the same maximal existence time $T_1 = T_2$ and coincide on $[0, T_1)$. -/
theorem maximalWeakSolution_unique {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u₁ u₂ : ℝ → W1p0 volume Ω 2} {T₁ T₂ : ℝ≥0∞}
    (h₁ : IsMaximalWeakSolution Ω p k u₀ u₁ T₁)
    (h₂ : IsMaximalWeakSolution Ω p k u₀ u₂ T₂) :
    T₁ = T₂ ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T₁ → u₁ t = u₂ t := by
  have hle : ∀ {v₁ v₂ : ℝ → W1p0 volume Ω 2} {S₁ S₂ : ℝ≥0∞},
      IsMaximalWeakSolution Ω p k u₀ v₁ S₁ →
      IsMaximalWeakSolution Ω p k u₀ v₂ S₂ → S₁ ≤ S₂ := by
    intro v₁ v₂ S₁ S₂ hv₁ hv₂
    by_contra hlt
    push Not at hlt
    obtain ⟨T', hT', hS₂T', hT'S₁⟩ := exists_ofReal_between hv₂.1.1 hlt
    obtain ⟨v₁_t, hv₁T'⟩ := hv₁.1.2 T' hT' hT'S₁
    refine hv₂.2 T' v₁ v₁_t hT' hS₂T' hv₁T' fun t ht0 htS₂ ↦ ?_
    have ⟨T₀, hT₀, htT₀, hT₀S₂⟩ : ∃ T₀ : ℝ, 0 < T₀ ∧ t < T₀ ∧ ENNReal.ofReal T₀ < S₂ := by
      have hS₂_ne : S₂ ≠ ⊤ := ne_top_of_lt hlt
      have hS₂_pos : 0 < S₂.toReal := ENNReal.toReal_pos hv₂.1.1.ne' hS₂_ne
      have ht_lt : t < S₂.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hS₂_pos).mp
          (lt_of_lt_of_eq htS₂ (ENNReal.ofReal_toReal hS₂_ne).symm)
      refine ⟨(t + S₂.toReal) / 2, by linarith, by linarith, ?_⟩
      exact lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff hS₂_pos).mpr (by linarith))
        (ENNReal.ofReal_toReal hS₂_ne)
    obtain ⟨v₂_t, hv₂T₀⟩ := hv₂.1.2 T₀ hT₀ hT₀S₂
    have htT' : t ≤ T' := by
      have hlt' : ENNReal.ofReal t < ENNReal.ofReal T' := htS₂.trans hS₂T'
      exact ((ENNReal.ofReal_lt_ofReal_iff hT').mp hlt').le
    exact weakSolutionOn_unique hn hΩ hp hk hv₁T' hv₂T₀ t ⟨ht0, le_min htT' htT₀.le⟩
  have hT_eq : T₁ = T₂ := le_antisymm (hle h₁ h₂) (hle h₂ h₁)
  refine ⟨hT_eq, fun t ht0 htT₁ ↦ ?_⟩
  have ⟨T₀, hT₀, htT₀, hT₀T₁⟩ : ∃ T₀ : ℝ, 0 < T₀ ∧ t < T₀ ∧ ENNReal.ofReal T₀ < T₁ := by
    by_cases htop : T₁ = ⊤
    · subst htop; exact ⟨t + 1, by linarith, by linarith, ENNReal.ofReal_lt_top⟩
    · have hT₁_pos : 0 < T₁.toReal := ENNReal.toReal_pos h₁.1.1.ne' htop
      have ht_lt : t < T₁.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hT₁_pos).mp
          (lt_of_lt_of_eq htT₁ (ENNReal.ofReal_toReal htop).symm)
      refine ⟨(t + T₁.toReal) / 2, by linarith, by linarith, ?_⟩
      exact lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff hT₁_pos).mpr (by linarith))
        (ENNReal.ofReal_toReal htop)
  obtain ⟨u₁_t, hu₁T₀⟩ := h₁.1.2 T₀ hT₀ hT₀T₁
  obtain ⟨u₂_t, hu₂T₀⟩ := h₂.1.2 T₀ hT₀ (hT_eq ▸ hT₀T₁)
  exact weakSolutionOn_unique hn hΩ hp hk hu₁T₀ hu₂T₀ t ⟨ht0, by simp [htT₀.le]⟩

/-- Proposition 2.3, blow-up alternative: if a maximal weak solution on
$[0, T^*)$ has finite maximal existence time $T^* < \infty$, then
$\limsup_{t \to (T^*)^-} L(u(t)) = \infty$. -/
theorem maximalWeakSolution_blowsUp_of_lt_top {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞}
    (hmax : IsMaximalWeakSolution Ω p k u₀ u Tstar) (hfin : Tstar < ⊤) :
    BlowsUpAt hn u Tstar.toReal := by
  obtain ⟨T_m, u_m, hmax_m, hblow_m⟩ := exists_maximalWeakSolution_with_norm_blowup hn hΩ hp hk u₀
  obtain ⟨hT_eq, hu_eq⟩ := maximalWeakSolution_unique hn hΩ hp hk hmax hmax_m
  have hT_pos : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.1.1.ne' hfin.ne
  have hnorm_blow : Filter.limsup (fun t ↦ (‖u t‖ : EReal))
      (nhdsWithin Tstar.toReal (Iio Tstar.toReal)) = ⊤ := by
    have hblow' : Filter.limsup (fun t ↦ (‖u_m t‖ : EReal))
        (nhdsWithin Tstar.toReal (Iio Tstar.toReal)) = ⊤ := by
      rw [hT_eq]; exact hblow_m (hT_eq ▸ hfin)
    rw [← hblow']
    refine Filter.limsup_congr ?_
    have hmem : Ioo 0 Tstar.toReal ∈ nhdsWithin Tstar.toReal (Iio Tstar.toReal) :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hT_pos, fun s hs ↦ ⟨hs.1, hs.2⟩⟩
    filter_upwards [hmem] with t ht
    have ht_lt : ENNReal.ofReal t < Tstar :=
      lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr ht.2)
        (ENNReal.ofReal_toReal hfin.ne)
    rw [hu_eq t ht.1.le ht_lt]
  refine ⟨hT_pos, ?_⟩
  obtain ⟨C, hC, hC_bound⟩ := norm_sq_le_mul_normEnergy hn hΩ
  by_contra h_ne_top
  set L : EReal := Filter.limsup (fun t ↦ (normEnergyFunctional hn (u t) : EReal))
    (nhdsWithin Tstar.toReal (Iio Tstar.toReal))
  set B : ℝ := max L.toReal 0 + 1
  have hB_pos : 0 < B := by positivity
  have hL_lt_B : L < (B : EReal) := by
    cases hL : L using EReal.rec with
    | bot => exact EReal.bot_lt_coe B
    | top => exact False.elim (h_ne_top hL)
    | coe r =>
      have hto : (r : EReal).toReal = r := rfl
      rw [EReal.coe_lt_coe_iff]
      have : r ≤ max L.toReal 0 := by rw [hL, hto]; exact le_max_left r 0
      linarith
  have h_ev : ∀ᶠ t in nhdsWithin Tstar.toReal (Iio Tstar.toReal),
      (normEnergyFunctional hn (u t) : EReal) < (B : EReal) :=
    Filter.eventually_lt_of_limsup_lt hL_lt_B ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩
  have h_ev_norm : ∀ᶠ t in nhdsWithin Tstar.toReal (Iio Tstar.toReal),
      (‖u t‖ : EReal) ≤ (√(C * B) : EReal) := by
    filter_upwards [h_ev] with t ht
    rw [EReal.coe_lt_coe_iff] at ht
    rw [EReal.coe_le_coe_iff]
    have hsq : ‖u t‖ ^ 2 ≤ C * B := (hC_bound (u t)).trans (by gcongr)
    exact Real.le_sqrt_of_sq_le hsq
  have hlim_le : Filter.limsup (fun t ↦ (‖u t‖ : EReal))
      (nhdsWithin Tstar.toReal (Iio Tstar.toReal)) ≤ (√(C * B) : EReal) :=
    Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ h_ev_norm
  rw [hnorm_blow] at hlim_le
  exact not_lt.mpr hlim_le (EReal.coe_lt_top _)

end Papers.arxiv_2506_04498
