module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin (Franklin) Feng, Yue Hu, and Xu Kuang,
   "Prioritizing Recurrent Services", arXiv:2509.11383 (2025-09-14),
   https://arxiv.org/abs/2509.11383v1.
   Original paper copyright (c) 2025 Lin (Franklin) Feng, Yue Hu, and Xu Kuang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2509_11383.FixedPriority

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2509_11383.TrajectoryIdentities

/-!
# Dominance and Holding-Cost Uniqueness of Fixed-Priority Policies

Pathwise trajectory dominance and holding-cost uniqueness for any policy prioritizing a fixed job
class `i : Fin 2` at all nonnegative states of Lin (Franklin) Feng, Yue Hu, and Xu Kuang,
*Prioritizing Recurrent Services* (`arXiv:2509.11383`, 2025-09-14).

## Main declarations

- `Papers.arxiv_2509_11383.holdingCost_le_of_prioritizesClassAt`: any feedback policy `ψ`
  satisfying `PrioritizesClassAt γ μ ψ i q` on all nonnegative states incurs at least as much
  cumulative holding cost as `fixedPriorityPolicy γ μ i`.
- `Papers.arxiv_2509_11383.holdingCost_eq_of_fixedPriorityPolicy`: every trajectory induced
  by `fixedPriorityPolicy γ μ i` from `q₀` incurs the exact same holding cost on `[0, T]` as
  the canonical piecewise trajectory.

## Source correspondence

- Appendix A.2: `holdingCost_le_of_prioritizesClassAt`,
  `holdingCost_eq_of_fixedPriorityPolicy`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2509_11383

private lemma fixedPriorityTraj_dominance_and_uniqueness {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 < r k) (hr₁ : ∀ k, r k < 1) (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ)
    (i : Fin 2) {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hq₀ : IsNonnegQueueState q₀) :
    ∃ qStar uStar,
      (∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ (fixedPriorityPolicy γ μ i) q₀ T qStar uStar) ∧
      (∀ T, 0 ≤ T → ∀ ψ q u,
        (∀ q', IsNonnegQueueState q' → PrioritizesClassAt γ μ ψ i q') →
        IsPolicyTrajOn r γ μ ψ q₀ T q u →
        holdingCost T qStar ≤ holdingCost T q) ∧
      (∀ T, 0 ≤ T → ∀ q u,
        IsPolicyTrajOn r γ μ (fixedPriorityPolicy γ μ i) q₀ T q u →
        holdingCost T q = holdingCost T qStar) := by
  have hr₀' : ∀ k, 0 ≤ r k := fun k ↦ (hr₀ k).le
  obtain ⟨qStar, uStar, τ₁, τ₂, hτ₁_nn, hτ₁_le_τ₂, hpol_traj, hu_pre, hqp_post, hu_mid, hqj_post⟩ :=
    exists_fixedPriorityTraj_with_times hr₀' hr₁ hγ hμ i hq₀
  let j : Fin 2 := 1 - i
  have step_i : ∀ {T : ℝ} (hT : 0 ≤ T) {ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ}
      {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ},
      (∀ q', IsNonnegQueueState q' → PrioritizesClassAt γ μ ψ i q') →
      IsPolicyTrajOn r γ μ ψ q₀ T q u →
      (∀ t ∈ Icc 0 T, (qStar t).1 i ≤ (q t).1 i) ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), u s i - uStar s i = 0) ∧
      (∀ t ∈ Icc 0 T, (q t).1 i = (qStar t).1 i) := by
    intro T hT ψ q u hψ hpol_q
    have hqStar := (hpol_traj T hT).1
    have hq := hpol_q.1
    have hΔp_nn : ∀ t ∈ Icc 0 T, (qStar t).1 i ≤ (q t).1 i := by
      intro t ht
      rcases le_or_gt t τ₁ with ht_le | ht_gt
      · have hsub := hq.primary_sub_eq_integral hqStar (i := i) ht
        rw [← sub_nonneg, hsub, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
        have hu_star_s : uStar s i = 1 := (hu_pre s ⟨hs.1.le, hs.2.trans_le ht_le⟩).1
        have hu_le : u s i ≤ uStar s i :=
          hu_star_s.symm ▸ (hq.2.2.1 s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le_one i
        have hker_le : reentrantKernel r γ μ i (t - s) ≤ 0 := by
          rw [reentrantKernel_apply]
          have h1 : r i - 1 ≤ 0 := sub_nonpos.2 (hr₁ i).le
          have h2 : 0 ≤ r i * Real.exp (-γ i * (t - s)) :=
            mul_nonneg (hr₀' i) (Real.exp_pos _).le
          exact mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos hker_le (sub_nonpos.2 hu_le)
      · rw [hqp_post t ht_gt.le]; exact (hq.2.2.2.1 t ht i).1
    let Δp : ℝ → ℝ := fun t ↦ (q t).1 i - (qStar t).1 i
    let Δr : ℝ → ℝ := fun t ↦ (q t).2 i - (qStar t).2 i
    let Z : ℝ → ℝ := fun t ↦ Δr t + r i * Δp t
    let W : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (u s i - uStar s i)
    have hui_int : IntervalIntegrable (fun s ↦ u s i) volume 0 T :=
      ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).integrable_comp hq.2.1.1,
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).integrable_comp hq.2.1.2⟩
    have huStari_int : IntervalIntegrable (fun s ↦ uStar s i) volume 0 T :=
      ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).integrable_comp
        hqStar.2.1.1,
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).integrable_comp
        hqStar.2.1.2⟩
    have hZ_and_W : ∀ t ∈ Icc 0 T, 0 ≤ Z t ∧ W t ≤ 0 := by
      let lami : ℝ := (1 - r i) * γ i
      have hlami_pos : 0 < lami := mul_pos (sub_pos.2 (hr₁ i)) (hγ i)
      have hΔp_cont : ContinuousOn Δp (Icc 0 T) :=
        (((continuous_apply i).comp continuous_fst).comp_continuousOn hq.1).sub
          (((continuous_apply i).comp continuous_fst).comp_continuousOn hqStar.1)
      have hΔr_cont : ContinuousOn Δr (Icc 0 T) :=
        (((continuous_apply i).comp continuous_snd).comp_continuousOn hq.1).sub
          (((continuous_apply i).comp continuous_snd).comp_continuousOn hqStar.1)
      have hZ_cont : ContinuousOn Z (Icc 0 T) := hΔr_cont.add (continuousOn_const.mul hΔp_cont)
      have hZ_eq : ∀ t ∈ Icc 0 T,
          Z t = r i * lami * (∫ s in (0 : ℝ)..t, Δp s) - lami * (∫ s in (0 : ℝ)..t, Z s) := by
        intro t ht
        have h1 := reentrant_weighted_sum_identity hq i ht
        have h2 := reentrant_weighted_sum_identity hqStar i ht
        have hsub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
        have hΔp_i : IntervalIntegrable Δp volume 0 t := (hΔp_cont.mono hsub).intervalIntegrable
        have hΔr_i : IntervalIntegrable Δr volume 0 t := (hΔr_cont.mono hsub).intervalIntegrable
        have hq1_i : IntervalIntegrable (fun s ↦ (q s).1 i) volume 0 t :=
          ((((continuous_apply i).comp continuous_fst).comp_continuousOn hq.1).mono
            hsub).intervalIntegrable
        have hqS1_i : IntervalIntegrable (fun s ↦ (qStar s).1 i) volume 0 t :=
          ((((continuous_apply i).comp continuous_fst).comp_continuousOn hqStar.1).mono
            hsub).intervalIntegrable
        have hq2_i : IntervalIntegrable (fun s ↦ (q s).2 i) volume 0 t :=
          ((((continuous_apply i).comp continuous_snd).comp_continuousOn hq.1).mono
            hsub).intervalIntegrable
        have hqS2_i : IntervalIntegrable (fun s ↦ (qStar s).2 i) volume 0 t :=
          ((((continuous_apply i).comp continuous_snd).comp_continuousOn hqStar.1).mono
            hsub).intervalIntegrable
        rw [intervalIntegral.integral_add hq2_i (hq1_i.const_mul (r i)),
          intervalIntegral.integral_const_mul] at h1
        rw [intervalIntegral.integral_add hqS2_i (hqS1_i.const_mul (r i)),
          intervalIntegral.integral_const_mul] at h2
        dsimp only [Z, Δr, Δp] at hΔr_i hΔp_i ⊢
        rw [intervalIntegral.integral_add hΔr_i (hΔp_i.const_mul (r i)),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub hq2_i hqS2_i,
          intervalIntegral.integral_sub hq1_i hqS1_i]
        dsimp only [lami]
        linear_combination h1 - h2
      let Δp' : ℝ → ℝ := fun s ↦ Δp (projIcc 0 T hT s)
      let Z' : ℝ → ℝ := fun s ↦ Z (projIcc 0 T hT s)
      have hΔp'_cont : Continuous Δp' :=
        hΔp_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun _ ↦ Subtype.mem _
      have hZ'_cont : Continuous Z' :=
        hZ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun _ ↦ Subtype.mem _
      let G : ℝ → ℝ := fun t ↦
        r i * lami * (∫ s in (0 : ℝ)..t, Δp' s) - lami * (∫ s in (0 : ℝ)..t, Z' s)
      let Φ : ℝ → ℝ := fun t ↦ Real.exp (lami * t) * G t
      have hG_deriv : ∀ t, HasDerivAt G (r i * lami * Δp' t - lami * Z' t) t := fun t ↦
        (((hΔp'_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul (r i * lami)).sub
          (((hZ'_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul lami)
      have hΦ_cont : Continuous Φ :=
        (by fun_prop : Continuous (fun t ↦ Real.exp (lami * t))).mul
          (continuous_iff_continuousAt.2 fun t ↦ (hG_deriv t).continuousAt)
      have hG_eq_Z : ∀ t ∈ Icc 0 T, G t = Z t := fun t ht ↦ by
        have hsub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
        have h1 : ∫ s in (0 : ℝ)..t, Δp' s = ∫ s in (0 : ℝ)..t, Δp s :=
          intervalIntegral.integral_congr fun s hs ↦ by simp [Δp', projIcc_of_mem hT (hsub hs)]
        have h2 : ∫ s in (0 : ℝ)..t, Z' s = ∫ s in (0 : ℝ)..t, Z s :=
          intervalIntegral.integral_congr fun s hs ↦ by simp [Z', projIcc_of_mem hT (hsub hs)]
        dsimp only [G]; rw [h1, h2, ← hZ_eq t ht]
      have hΦ_eq_Z : ∀ t ∈ Icc 0 T, Φ t = Real.exp (lami * t) * Z t := fun t ht ↦ by
        dsimp only [Φ]; rw [hG_eq_Z t ht]
      have hΦ_deriv : ∀ t ∈ Ioo 0 T,
          HasDerivAt Φ (Real.exp (lami * t) * (r i * lami * Δp t)) t := fun t ht ↦ by
        have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
        have hd_exp : HasDerivAt (fun x ↦ Real.exp (lami * x)) (lami * Real.exp (lami * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul lami).exp
        have hd_prod := hd_exp.mul (hG_deriv t)
        have hproj_eq : Δp' t = Δp t ∧ Z' t = Z t := by simp [Δp', Z', projIcc_of_mem hT ht_icc]
        convert hd_prod using 1
        rw [hG_eq_Z t ht_icc, hproj_eq.1, hproj_eq.2]; ring
      have hΦ_mono : MonotoneOn Φ (Icc 0 T) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hΦ_cont.continuousOn
          (fun t ht ↦ (hΦ_deriv t (interior_Icc (a := 0) (b := T) ▸
            ht)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        have ht_oo : t ∈ Ioo 0 T := interior_Icc (a := 0) (b := T) ▸ ht
        rw [(hΦ_deriv t ht_oo).deriv]
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (hr₀' i) hlami_pos.le)
            (sub_nonneg.2 (hΔp_nn t (Ioo_subset_Icc_self ht_oo))))
      intro t ht
      have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
      have hΦ0 : Φ 0 = 0 := by simp [Φ, G]
      have hΦ_ge : 0 ≤ Real.exp (lami * t) * Z t := by
        rw [← hΦ_eq_Z t ht, ← hΦ0]; exact hΦ_mono h0_mem ht ht.1
      have hZ_nn : 0 ≤ Z t := nonneg_of_mul_nonneg_right hΦ_ge (Real.exp_pos _)
      have hcons1 := reentrant_conservation_sum hq i ht
      have hcons2 := reentrant_conservation_sum hqStar i ht
      have hsub_u : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
      have hW_eq : W t = (∫ s in (0 : ℝ)..t, u s i) - ∫ s in (0 : ℝ)..t, uStar s i :=
        intervalIntegral.integral_sub (hui_int.mono_set hsub_u) (huStari_int.mono_set hsub_u)
      have h_id : -(1 - r i) * μ * W t = (1 - r i) * Δp t + Z t := by
        dsimp only [Z, Δp, Δr]; rw [hW_eq]; linear_combination -(hcons1 - hcons2)
      have h1mr : 0 < (1 - r i) * μ := mul_pos (sub_pos.2 (hr₁ i)) hμ
      have hprod_nn : 0 ≤ (1 - r i) * Δp t + Z t :=
        add_nonneg (mul_nonneg (sub_pos.2 (hr₁ i)).le (sub_nonneg.2 (hΔp_nn t ht))) hZ_nn
      refine ⟨hZ_nn, ?_⟩
      nlinarith
    have hu_ge_star : ∀ s ∈ Icc 0 T, uStar s i ≤ u s i := by
      intro s hs
      have hq_nn_s : IsNonnegQueueState (q s) := hq.2.2.2.1 s hs
      have hpri := hψ (q s) hq_nn_s
      rw [prioritizesClassAt_iff] at hpri
      rw [hpol_q.2 s hs, (hpol_traj T hT).2 s hs, fixedPriorityPolicy_apply_self]
      by_cases hpos : 0 < (q s).1 i
      · rw [hpri.1 hpos]
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      · have hqp0 : (q s).1 i = 0 := le_antisymm (not_lt.1 hpos) (hq_nn_s i).1
        have hqpS0 : (qStar s).1 i = 0 :=
          le_antisymm (hqp0 ▸ hΔp_nn s hs) (hqStar.2.2.2.1 s hs i).1
        have hZ_s : 0 ≤ Z s := (hZ_and_W s hs).1
        have hqr_le : (qStar s).2 i ≤ (q s).2 i := by
          dsimp only [Z, Δr, Δp] at hZ_s
          rw [hqp0, hqpS0] at hZ_s
          linarith
        rw [hpri.2 hqp0, ite_eq_right_iff.2 (fun h ↦ absurd h (by rw [hqpS0]; exact lt_irrefl 0))]
        exact min_le_min_left 1 (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqr_le (hγ i).le) hμ.le)
    have hW_T_zero : W T = 0 := by
      have hnonneg : 0 ≤ W T :=
        intervalIntegral.integral_nonneg hT fun s hs ↦ sub_nonneg.2 (hu_ge_star s hs)
      exact le_antisymm (hZ_and_W T ⟨hT, le_rfl⟩).2 hnonneg
    have hu_ae_eq : ∀ᵐ s ∂volume.restrict (Ioc 0 T), u s i - uStar s i = 0 := by
      have hnn : ∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ u s i - uStar s i :=
        (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          sub_nonneg.2 (hu_ge_star s (Ioc_subset_Icc_self hs))
      have hint : Integrable (fun s ↦ u s i - uStar s i) (volume.restrict (Ioc 0 T)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 (hui_int.sub huStari_int)
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).1
        ((intervalIntegral.integral_of_le hT).symm.trans hW_T_zero)
    have hi_eq : ∀ t ∈ Icc 0 T, (q t).1 i = (qStar t).1 i := by
      intro t ht
      have hsub_ioc : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
      have hu_ae_t : ∀ᵐ s ∂volume.restrict (Ioc 0 t), u s i - uStar s i = 0 :=
        ae_restrict_of_ae_restrict_of_subset hsub_ioc hu_ae_eq
      have hW_t : W t = 0 := by
        rw [show W t = ∫ s in (0 : ℝ)..t, (u s i - uStar s i) from rfl,
          intervalIntegral.integral_of_le ht.1]
        exact integral_eq_zero_of_ae hu_ae_t
      have hcons1 := reentrant_conservation_sum hq i ht
      have hcons2 := reentrant_conservation_sum hqStar i ht
      have hsub_u : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
      have hW_eq : W t = (∫ s in (0 : ℝ)..t, u s i) - ∫ s in (0 : ℝ)..t, uStar s i :=
        intervalIntegral.integral_sub (hui_int.mono_set hsub_u) (huStari_int.mono_set hsub_u)
      have h_id : -(1 - r i) * μ * W t = (1 - r i) * Δp t + Z t := by
        dsimp only [Z, Δp, Δr]; rw [hW_eq]; linear_combination -(hcons1 - hcons2)
      have h1mr : 0 < 1 - r i := sub_pos.2 (hr₁ i)
      have hΔp_t : 0 ≤ Δp t := sub_nonneg.2 (hΔp_nn t ht)
      have hZ_t : 0 ≤ Z t := (hZ_and_W t ht).1
      have hprod0 : (1 - r i) * Δp t = 0 := by
        have h1 : 0 ≤ (1 - r i) * Δp t := mul_nonneg h1mr.le hΔp_t
        rw [hW_t, mul_zero] at h_id
        linarith
      have hΔp0 : Δp t = 0 := (mul_eq_zero.1 hprod0).resolve_left h1mr.ne'
      exact sub_eq_zero.1 hΔp0
    exact ⟨hΔp_nn, hu_ae_eq, hi_eq⟩
  have step_j_le : ∀ {T : ℝ} (hT : 0 ≤ T) {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ},
      IsReentrantTrajOn r γ μ q₀ T q u →
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), u s i - uStar s i = 0) →
      ∀ t ∈ Icc 0 T, (qStar t).1 j ≤ (q t).1 j := by
    intro T hT q u hq hu_ae_eq t ht
    have hqStar := (hpol_traj T hT).1
    rcases le_or_gt t τ₂ with ht_le | ht_gt
    · have hsub := hq.primary_sub_eq_integral hqStar (i := j) ht
      rw [← sub_nonneg, hsub, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      have hsub_set : Ioo 0 t ⊆ Ioc 0 T :=
        Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)
      have hne_τ₁ : ∀ᵐ s ∂volume.restrict (Ioo 0 t), s ≠ τ₁ := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
        have hsub_sing : {s | ¬s ≠ τ₁} ∩ Ioo 0 t ⊆ {τ₁} := fun x hx ↦ by simpa using hx.1
        exact measure_mono_null hsub_sing (measure_singleton τ₁)
      refine setIntegral_nonneg_ae measurableSet_Ioo
        (((ae_restrict_iff' measurableSet_Ioo).1
          ((ae_restrict_of_ae_restrict_of_subset hsub_set hu_ae_eq).and hne_τ₁)).mono
            fun s h hs ↦ ?_)
      obtain ⟨hdiff, hs_ne⟩ := h hs
      have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hui_eq : u s i = uStar s i := sub_eq_zero.1 hdiff
      have hsum_star : uStar s i + uStar s j = 1 := by
        rcases lt_or_gt_of_ne hs_ne with hlt | hgt
        · have h1 := hu_pre s ⟨hs.1.le, hlt⟩
          dsimp only [j]; linarith [h1.1, h1.2]
        · exact hu_mid s ⟨hgt.le, hs.2.trans_le ht_le⟩
      have hu_sum : u s i + u s j ≤ 1 := by
        have hfeas := (hq.2.2.1 s hs_icc).2
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
          dsimp only [j] <;> simp at hfeas ⊢ <;> linarith
      have huj_le : u s j ≤ uStar s j := by linarith
      have hker_le : reentrantKernel r γ μ j (t - s) ≤ 0 := by
        rw [reentrantKernel_apply]
        have h1 : r j - 1 ≤ 0 := sub_nonpos.2 (hr₁ j).le
        have h2 : 0 ≤ r j * Real.exp (-γ j * (t - s)) :=
          mul_nonneg (hr₀' j) (Real.exp_pos _).le
        exact mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos hker_le (sub_nonpos.2 huj_le)
    · rw [hqj_post t ht_gt.le]; exact (hq.2.2.2.1 t ht j).1
  refine ⟨qStar, uStar, hpol_traj, ?_, ?_⟩
  · intro T hT ψ q u hψ hpol_q
    obtain ⟨hΔp_nn, hu_ae_eq, _⟩ := step_i hT hψ hpol_q
    have hj_le := step_j_le hT hpol_q.1 hu_ae_eq
    have hqStar := (hpol_traj T hT).1
    have hq := hpol_q.1
    simp only [holdingCost_apply]
    refine intervalIntegral.integral_mono_on hT
      ((((continuous_apply 0).comp continuous_fst).comp_continuousOn hqStar.1 |>.add
        (((continuous_apply 1).comp continuous_fst).comp_continuousOn hqStar.1)).mono
          (uIcc_of_le hT).le).intervalIntegrable
      ((((continuous_apply 0).comp continuous_fst).comp_continuousOn hq.1 |>.add
        (((continuous_apply 1).comp continuous_fst).comp_continuousOn hq.1)).mono
          (uIcc_of_le hT).le).intervalIntegrable
      fun t ht ↦ ?_
    have hi_le := hΔp_nn t ht
    have hj_le' := hj_le t ht
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      dsimp only [j] at hj_le' <;> simp at hj_le' ⊢ <;> linarith
  · intro T hT q u hpol_q
    obtain ⟨_, hu_ae_eq, hi_eq⟩ :=
      step_i hT (fun q' _ ↦ fixedPriorityPolicy_prioritizesClassAt γ μ i q') hpol_q
    have hj_le := step_j_le hT hpol_q.1 hu_ae_eq
    have hqStar := (hpol_traj T hT).1
    have hq := hpol_q.1
    let Δpj : ℝ → ℝ := fun t ↦ (q t).1 j - (qStar t).1 j
    let Δrj : ℝ → ℝ := fun t ↦ (q t).2 j - (qStar t).2 j
    let Zj : ℝ → ℝ := fun t ↦ Δrj t + r j * Δpj t
    have hΔpj_cont : ContinuousOn Δpj (Icc 0 T) :=
      (((continuous_apply j).comp continuous_fst).comp_continuousOn hq.1).sub
        (((continuous_apply j).comp continuous_fst).comp_continuousOn hqStar.1)
    have hΔrj_cont : ContinuousOn Δrj (Icc 0 T) :=
      (((continuous_apply j).comp continuous_snd).comp_continuousOn hq.1).sub
        (((continuous_apply j).comp continuous_snd).comp_continuousOn hqStar.1)
    have hZj_cont : ContinuousOn Zj (Icc 0 T) := hΔrj_cont.add (continuousOn_const.mul hΔpj_cont)
    have h0_icc : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hΔpj0 : Δpj 0 = 0 := by
      have h1 := congrArg (fun x ↦ x.1 j) (hq.2.2.2.2 0 h0_icc)
      have h2 := congrArg (fun x ↦ x.1 j) (hqStar.2.2.2.2 0 h0_icc)
      simp only [intervalIntegral.integral_same, add_zero] at h1 h2
      dsimp only [Δpj]; linarith
    have hΔrj0 : Δrj 0 = 0 := by
      have h1 := congrArg (fun x ↦ x.2 j) (hq.2.2.2.2 0 h0_icc)
      have h2 := congrArg (fun x ↦ x.2 j) (hqStar.2.2.2.2 0 h0_icc)
      simp only [intervalIntegral.integral_same, add_zero] at h1 h2
      dsimp only [Δrj]; linarith
    have hΔrj_nonpos_pre : ∀ t ∈ Icc 0 (min T τ₂), Δrj t ≤ 0 := by
      intro t ht
      have ht_icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans (min_le_left T τ₂)⟩
      have ht_le : t ≤ τ₂ := ht.2.trans (min_le_right T τ₂)
      have h_exp := reentrant_return_sub_exp_identity hq hqStar j h0_icc ht_icc ht.1
      have hΔrj0' : (q 0).2 j - (qStar 0).2 j = 0 := hΔrj0
      rw [hΔrj0', mul_zero, sub_zero, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo] at h_exp
      have hsub_set : Ioo 0 t ⊆ Ioc 0 T := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht_icc.2)
      have hne_τ₁ : ∀ᵐ s ∂volume.restrict (Ioo 0 t), s ≠ τ₁ := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
        have hsub_sing : {s | ¬s ≠ τ₁} ∩ Ioo 0 t ⊆ {τ₁} := fun x hx ↦ by simpa using hx.1
        exact measure_mono_null hsub_sing (measure_singleton τ₁)
      have hint_nonpos : ∫ s in Ioo 0 t, Real.exp (γ j * s) * (u s j - uStar s j) ≤ 0 := by
        refine setIntegral_nonpos_ae measurableSet_Ioo
          (((ae_restrict_iff' measurableSet_Ioo).1
            ((ae_restrict_of_ae_restrict_of_subset hsub_set hu_ae_eq).and hne_τ₁)).mono
              fun s h hs ↦ ?_)
        obtain ⟨hdiff, hs_ne⟩ := h hs
        have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht_icc.2⟩
        have hui_eq : u s i = uStar s i := sub_eq_zero.1 hdiff
        have hsum_star : uStar s i + uStar s j = 1 := by
          rcases lt_or_gt_of_ne hs_ne with hlt | hgt
          · have h1 := hu_pre s ⟨hs.1.le, hlt⟩
            dsimp only [j]; linarith [h1.1, h1.2]
          · exact hu_mid s ⟨hgt.le, hs.2.trans_le ht_le⟩
        have hu_sum : u s i + u s j ≤ 1 := by
          have hfeas := (hq.2.2.1 s hs_icc).2
          rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
            dsimp only [j] <;> simp at hfeas ⊢ <;> linarith
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hprod_le : Real.exp (γ j * t) * Δrj t ≤ 0 := by
        rw [show Real.exp (γ j * t) * Δrj t =
          Real.exp (γ j * t) * ((q t).2 j - (qStar t).2 j) from rfl, h_exp]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hr₀' j) hμ.le) hint_nonpos
      exact nonpos_of_mul_nonpos_right hprod_le (Real.exp_pos _)
    have hj_eq_pre : ∀ t ∈ Icc 0 (min T τ₂), (q t).1 j = (qStar t).1 j := by
      intro t ht
      have ht_icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans (min_le_left T τ₂)⟩
      have ht_le : t ≤ τ₂ := ht.2.trans (min_le_right T τ₂)
      have hge : 0 ≤ Δpj t := sub_nonneg.2 (hj_le t ht_icc)
      refine sub_eq_zero.1 (le_antisymm ?_ hge)
      by_contra hpos
      push Not at hpos
      let S : Set ℝ := {s ∈ Icc 0 t | Δpj s = 0}
      have hS_closed : IsClosed S :=
        (hΔpj_cont.mono (Icc_subset_Icc_right ht_icc.2)).preimage_isClosed_of_isClosed
          isClosed_Icc (isClosed_singleton (x := 0))
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, hΔpj0⟩
      have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
      let a : ℝ := sSup S
      have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ha_lt_t : a < t :=
        lt_of_le_of_ne ha_mem.1.2 (fun h ↦ by rw [h] at ha_mem; linarith [ha_mem.2, hpos])
      have ha_icc : a ∈ Icc 0 T := ⟨ha_mem.1.1, ha_mem.1.2.trans ht_icc.2⟩
      have hsub_ab := reentrant_primary_sub_ab hq hqStar j ha_icc ht_icc ha_lt_t.le
      rw [show (q t).1 j - (qStar t).1 j = Δpj t from rfl,
        show (q a).1 j - (qStar a).1 j = Δpj a from rfl, ha_mem.2, sub_zero] at hsub_ab
      have hsub_set : Ioo a t ⊆ Ioc 0 T :=
        (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left ha_mem.1.1)).trans
          (Ioc_subset_Ioc_right ht_icc.2)
      have hne_τ₁ : ∀ᵐ s ∂volume.restrict (Ioo a t), s ≠ τ₁ := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
        have hsub_sing : {s | ¬s ≠ τ₁} ∩ Ioo a t ⊆ {τ₁} := fun x hx ↦ by simpa using hx.1
        exact measure_mono_null hsub_sing (measure_singleton τ₁)
      have hu_eq_ab : ∫ s in a..t, (u s j - uStar s j) = 0 := by
        rw [intervalIntegral.integral_of_le ha_lt_t.le, integral_Ioc_eq_integral_Ioo]
        refine integral_eq_zero_of_ae
          (((ae_restrict_mem measurableSet_Ioo).and
            ((ae_restrict_of_ae_restrict_of_subset hsub_set hu_ae_eq).and hne_τ₁)).mono
            fun s ⟨hs, hdiff, hs_ne⟩ ↦ ?_)
        have hs_icc : s ∈ Icc 0 T := ⟨ha_mem.1.1.trans hs.1.le, hs.2.le.trans ht_icc.2⟩
        have hs_gt_0 : 0 < Δpj s := by
          have hne0 : Δpj s ≠ 0 := fun h0 ↦
            not_le_of_gt hs.1 (le_csSup hS_bdd ⟨⟨hs_icc.1, hs.2.le⟩, h0⟩)
          exact lt_of_le_of_ne (sub_nonneg.2 (hj_le s hs_icc)) hne0.symm
        have hqs_j_pos : 0 < (q s).1 j := by
          have hnn_star := (hqStar.2.2.2.1 s hs_icc j).1
          dsimp only [Δpj] at hs_gt_0; linarith
        have huj_val : u s j = 1 - u s i := by
          rw [hpol_q.2 s hs_icc]
          dsimp only [j] at hqs_j_pos ⊢
          simp [fixedPriorityPolicy_apply_other, fixedPriorityPolicy_apply_self, hqs_j_pos]
        have hui_eq : u s i = uStar s i := sub_eq_zero.1 hdiff
        have hsum_star : uStar s i + uStar s j = 1 := by
          rcases lt_or_gt_of_ne hs_ne with hlt | hgt
          · have h1 := hu_pre s ⟨hs_icc.1, hlt⟩
            dsimp only [j]; linarith [h1.1, h1.2]
          · exact hu_mid s ⟨hgt.le, hs.2.trans_le ht_le⟩
        dsimp only [j] at huj_val hsum_star ⊢
        simp only [Pi.zero_apply]
        linarith
      have hΔrj_le : ∫ s in a..t, Δrj s ≤ 0 := by
        rw [intervalIntegral.integral_of_le ha_lt_t.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_
        exact hΔrj_nonpos_pre s ⟨ha_mem.1.1.trans hs.1.le, hs.2.le.trans ht.2⟩
      rw [hu_eq_ab, mul_zero, sub_zero] at hsub_ab
      have : Δpj t ≤ 0 := by
        rw [hsub_ab]; exact mul_nonpos_of_nonneg_of_nonpos (hγ j).le hΔrj_le
      linarith
    have hj_eq : ∀ t ∈ Icc 0 T, (q t).1 j = (qStar t).1 j := by
      intro t ht
      rcases le_or_gt t τ₂ with ht_le | ht_gt
      · exact hj_eq_pre t ⟨ht.1, le_min ht.2 ht_le⟩
      · have hτ₂_icc : τ₂ ∈ Icc 0 T := ⟨hτ₁_nn.trans hτ₁_le_τ₂, ht_gt.le.trans ht.2⟩
        have hΔpj_τ₂ : Δpj τ₂ = 0 :=
          sub_eq_zero.2 (hj_eq_pre τ₂ ⟨hτ₂_icc.1, le_min hτ₂_icc.2 le_rfl⟩)
        have hZj_τ₂ : Zj τ₂ = 0 := by
          let lamj : ℝ := (1 - r j) * γ j
          have hlamj_pos : 0 < lamj := mul_pos (sub_pos.2 (hr₁ j)) (hγ j)
          have hZj_eq : ∀ s ∈ Icc 0 τ₂, Zj s = -lamj * ∫ x in (0 : ℝ)..s, Zj x := by
            intro s hs
            have hs_icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ₂_icc.2⟩
            have h1 := reentrant_weighted_sum_identity hq j hs_icc
            have h2 := reentrant_weighted_sum_identity hqStar j hs_icc
            have hsub : uIcc 0 s ⊆ Icc 0 T := by
              rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs_icc.2
            have hΔpj_i : IntervalIntegrable Δpj volume 0 s :=
              (hΔpj_cont.mono hsub).intervalIntegrable
            have hΔrj_i : IntervalIntegrable Δrj volume 0 s :=
              (hΔrj_cont.mono hsub).intervalIntegrable
            have hq1_i : IntervalIntegrable (fun x ↦ (q x).1 j) volume 0 s :=
              ((((continuous_apply j).comp continuous_fst).comp_continuousOn hq.1).mono
                hsub).intervalIntegrable
            have hqS1_i : IntervalIntegrable (fun x ↦ (qStar x).1 j) volume 0 s :=
              ((((continuous_apply j).comp continuous_fst).comp_continuousOn hqStar.1).mono
                hsub).intervalIntegrable
            have hq2_i : IntervalIntegrable (fun x ↦ (q x).2 j) volume 0 s :=
              ((((continuous_apply j).comp continuous_snd).comp_continuousOn hq.1).mono
                hsub).intervalIntegrable
            have hqS2_i : IntervalIntegrable (fun x ↦ (qStar x).2 j) volume 0 s :=
              ((((continuous_apply j).comp continuous_snd).comp_continuousOn hqStar.1).mono
                hsub).intervalIntegrable
            rw [intervalIntegral.integral_add hq2_i (hq1_i.const_mul (r j)),
              intervalIntegral.integral_const_mul] at h1
            rw [intervalIntegral.integral_add hqS2_i (hqS1_i.const_mul (r j)),
              intervalIntegral.integral_const_mul] at h2
            have hΔpj_zero : ∫ x in (0 : ℝ)..s, Δpj x = 0 := by
              rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
              refine integral_eq_zero_of_ae
                ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)
              exact sub_eq_zero.2 (hj_eq_pre x ⟨hx.1.le,
                le_min (hx.2.le.trans hs_icc.2) (hx.2.le.trans hs.2)⟩)
            have hq1_int_eq :
                ∫ x in (0 : ℝ)..s, (q x).1 j = ∫ x in (0 : ℝ)..s, (qStar x).1 j :=
              sub_eq_zero.1 ((intervalIntegral.integral_sub hq1_i hqS1_i).symm.trans hΔpj_zero)
            dsimp only [Zj, Δrj, Δpj] at hΔrj_i hΔpj_i ⊢
            rw [intervalIntegral.integral_add hΔrj_i (hΔpj_i.const_mul (r j)),
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_sub hq2_i hqS2_i,
              intervalIntegral.integral_sub hq1_i hqS1_i,
              hq1_int_eq, sub_self, mul_zero, add_zero]
            rw [hq1_int_eq] at h1
            dsimp only [lamj]
            linear_combination h1 - h2
          let Zj' : ℝ → ℝ := fun x ↦ Zj (projIcc 0 T hT x)
          have hZj'_cont : Continuous Zj' :=
            hZj_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
              fun _ ↦ Subtype.mem _
          let Gj : ℝ → ℝ := fun s ↦ -lamj * ∫ x in (0 : ℝ)..s, Zj' x
          let Φj : ℝ → ℝ := fun s ↦ Real.exp (lamj * s) * Gj s
          have hGj_deriv : ∀ s, HasDerivAt Gj (-lamj * Zj' s) s := fun s ↦
            ((hZj'_cont.integral_hasStrictDerivAt 0 s).hasDerivAt).const_mul (-lamj)
          have hΦj_cont : Continuous Φj :=
            (by fun_prop : Continuous (fun s ↦ Real.exp (lamj * s))).mul
              (continuous_iff_continuousAt.2 fun s ↦ (hGj_deriv s).continuousAt)
          have hGj_eq : ∀ s ∈ Icc 0 τ₂, Gj s = Zj s := fun s hs ↦ by
            have hsub : uIcc 0 s ⊆ Icc 0 T := by
              rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right (hs.2.trans hτ₂_icc.2)
            have h1 : ∫ x in (0 : ℝ)..s, Zj' x = ∫ x in (0 : ℝ)..s, Zj x :=
              intervalIntegral.integral_congr fun x hx ↦ by simp [Zj', projIcc_of_mem hT (hsub hx)]
            dsimp only [Gj]; rw [h1, ← hZj_eq s hs]
          have hΦj_deriv : ∀ s ∈ Ioo 0 τ₂, HasDerivAt Φj 0 s := fun s hs ↦ by
            have hs_icc : s ∈ Icc 0 τ₂ := Ioo_subset_Icc_self hs
            have hd_exp : HasDerivAt (fun x ↦ Real.exp (lamj * x))
                (lamj * Real.exp (lamj * s)) s := by
              simpa [mul_comm] using ((hasDerivAt_id s).const_mul lamj).exp
            have hd_prod := hd_exp.mul (hGj_deriv s)
            have hproj_eq : Zj' s = Zj s := by
              simp [Zj', projIcc_of_mem hT ⟨hs_icc.1, hs_icc.2.trans hτ₂_icc.2⟩]
            convert hd_prod using 1
            rw [hGj_eq s hs_icc, hproj_eq]; ring
          have hΦj_mono : MonotoneOn Φj (Icc 0 τ₂) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 τ₂) hΦj_cont.continuousOn
              (fun s hs ↦ (hΦj_deriv s (interior_Icc (a := 0) (b := τ₂) ▸
                hs)).differentiableAt.differentiableWithinAt)
              (fun s hs ↦ by
                rw [(hΦj_deriv s (interior_Icc (a := 0) (b := τ₂) ▸ hs)).deriv])
          have hΦj_anti : AntitoneOn Φj (Icc 0 τ₂) :=
            antitoneOn_of_deriv_nonpos (convex_Icc 0 τ₂) hΦj_cont.continuousOn
              (fun s hs ↦ (hΦj_deriv s (interior_Icc (a := 0) (b := τ₂) ▸
                hs)).differentiableAt.differentiableWithinAt)
              (fun s hs ↦ by
                rw [(hΦj_deriv s (interior_Icc (a := 0) (b := τ₂) ▸ hs)).deriv])
          have hΦj_const : Φj τ₂ = Φj 0 :=
            le_antisymm
              (hΦj_anti ⟨le_rfl, hτ₂_icc.1⟩ ⟨hτ₂_icc.1, le_rfl⟩ hτ₂_icc.1)
              (hΦj_mono ⟨le_rfl, hτ₂_icc.1⟩ ⟨hτ₂_icc.1, le_rfl⟩ hτ₂_icc.1)
          have hΦj0 : Φj 0 = 0 := by simp [Φj, Gj]
          rw [hΦj0] at hΦj_const
          have hΦj_τ₂ : Real.exp (lamj * τ₂) * Zj τ₂ = 0 := by
            dsimp only [Φj] at hΦj_const; rwa [hGj_eq τ₂ ⟨hτ₂_icc.1, le_rfl⟩] at hΦj_const
          exact (mul_eq_zero.1 hΦj_τ₂).resolve_left (Real.exp_ne_zero _)
        let Y : ℝ → ℝ := fun s ↦ (1 - r j) * Δpj s + Zj s
        have hY_cont : ContinuousOn Y (Icc 0 T) :=
          (continuousOn_const.mul hΔpj_cont).add hZj_cont
        have hY_τ₂ : Y τ₂ = 0 := by dsimp only [Y]; rw [hΔpj_τ₂, hZj_τ₂]; ring
        have hY_id : ∀ a b : ℝ, a ∈ Icc τ₂ T → b ∈ Icc τ₂ T → a ≤ b →
            Y b - Y a = -(1 - r j) * μ * ∫ s in a..b, (u s j - uStar s j) := by
          intro a b ha hb hab
          have ha_icc : a ∈ Icc 0 T := ⟨hτ₂_icc.1.trans ha.1, ha.2⟩
          have hb_icc : b ∈ Icc 0 T := ⟨hτ₂_icc.1.trans hb.1, hb.2⟩
          have hca1 := reentrant_conservation_sum hq j ha_icc
          have hcb1 := reentrant_conservation_sum hq j hb_icc
          have hca2 := reentrant_conservation_sum hqStar j ha_icc
          have hcb2 := reentrant_conservation_sum hqStar j hb_icc
          have huj_int : IntervalIntegrable (fun s ↦ u s j) volume 0 T :=
            ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).integrable_comp
              hq.2.1.1,
             (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).integrable_comp
              hq.2.1.2⟩
          have huSj_int : IntervalIntegrable (fun s ↦ uStar s j) volume 0 T :=
            ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).integrable_comp
              hqStar.2.1.1,
             (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).integrable_comp
              hqStar.2.1.2⟩
          have hsub_u : uIcc a b ⊆ uIcc 0 T := by
            rw [uIcc_of_le hab, uIcc_of_le hT]; exact Icc_subset_Icc ha_icc.1 hb_icc.2
          have hsub_0a : uIcc 0 a ⊆ uIcc 0 T := by
            rw [uIcc_of_le ha_icc.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ha_icc.2
          have hsub_0b : uIcc 0 b ⊆ uIcc 0 T := by
            rw [uIcc_of_le hb_icc.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hb_icc.2
          have h_ab1 : (∫ s in (0 : ℝ)..b, u s j) - (∫ s in (0 : ℝ)..a, u s j) =
              ∫ s in a..b, u s j :=
            intervalIntegral.integral_interval_sub_left
              (huj_int.mono_set hsub_0b) (huj_int.mono_set hsub_0a)
          have h_ab2 : (∫ s in (0 : ℝ)..b, uStar s j) - (∫ s in (0 : ℝ)..a, uStar s j) =
              ∫ s in a..b, uStar s j :=
            intervalIntegral.integral_interval_sub_left
              (huSj_int.mono_set hsub_0b) (huSj_int.mono_set hsub_0a)
          have h_sub_int : ∫ s in a..b, (u s j - uStar s j) =
              (∫ s in a..b, u s j) - ∫ s in a..b, uStar s j :=
            intervalIntegral.integral_sub (huj_int.mono_set hsub_u) (huSj_int.mono_set hsub_u)
          dsimp only [Y, Zj, Δpj, Δrj]
          rw [h_sub_int, ← h_ab1, ← h_ab2]
          linear_combination (hcb1 - hca1) - (hcb2 - hca2)
        have hY_nonpos : ∀ s ∈ Icc τ₂ T, Y s ≤ 0 := by
          intro s hs
          by_contra hpos
          push Not at hpos
          let SY : Set ℝ := {x ∈ Icc τ₂ s | Y x ≤ 0}
          have hSY_closed : IsClosed SY :=
            (hY_cont.mono (Icc_subset_Icc hτ₂_icc.1 hs.2)).preimage_isClosed_of_isClosed
              isClosed_Icc isClosed_Iic
          have hSY_ne : SY.Nonempty := ⟨τ₂, ⟨le_rfl, hs.1⟩, hY_τ₂.le⟩
          have hSY_bdd : BddAbove SY := ⟨s, fun _ hx ↦ hx.1.2⟩
          let a : ℝ := sSup SY
          have ha_mem : a ∈ SY := hSY_closed.csSup_mem hSY_ne hSY_bdd
          have ha_lt_s : a < s :=
            lt_of_le_of_ne ha_mem.1.2 (fun h ↦ by rw [h] at ha_mem; linarith [ha_mem.2, hpos])
          have hid := hY_id a s ⟨ha_mem.1.1, ha_mem.1.2.trans hs.2⟩ hs ha_lt_s.le
          have hsub_set : Ioo a s ⊆ Ioc 0 T :=
            (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left (hτ₂_icc.1.trans ha_mem.1.1))).trans
              (Ioc_subset_Ioc_right hs.2)
          have hint_nn : 0 ≤ ∫ x in a..s, (u x j - uStar x j) := by
            rw [intervalIntegral.integral_of_le ha_lt_s.le, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_nonneg_ae measurableSet_Ioo
              (((ae_restrict_iff' measurableSet_Ioo).1
                (ae_restrict_of_ae_restrict_of_subset hsub_set hu_ae_eq)).mono
                  fun x hdiff hx ↦ ?_)
            have hdiff := hdiff hx
            have hx_icc : x ∈ Icc 0 T :=
              ⟨hτ₂_icc.1.trans (ha_mem.1.1.trans hx.1.le), hx.2.le.trans hs.2⟩
            have hx_τ₂ : τ₂ ≤ x := ha_mem.1.1.trans hx.1.le
            have hY_x : 0 < Y x := by
              by_contra hle
              exact not_le_of_gt hx.1 (le_csSup hSY_bdd ⟨⟨hx_τ₂, hx.2.le⟩, not_lt.1 hle⟩)
            have hui_eq : u x i = uStar x i := sub_eq_zero.1 hdiff
            have hqpS_j : (qStar x).1 j = 0 := hqj_post x hx_τ₂
            rw [hpol_q.2 x hx_icc, (hpol_traj T hT).2 x hx_icc]
            dsimp only [j] at hqpS_j ⊢
            rw [fixedPriorityPolicy_apply_other, fixedPriorityPolicy_apply_other,
              ← fixedPriorityPolicy_apply_self, ← fixedPriorityPolicy_apply_self,
              ← hpol_q.2 x hx_icc, ← (hpol_traj T hT).2 x hx_icc, hui_eq, hqpS_j]
            simp only [lt_self_iff_false, ↓reduceIte]
            by_cases hqp_pos : 0 < (q x).1 (1 - i)
            · simp [hqp_pos]
            · have hqp_j0 : (q x).1 (1 - i) = 0 :=
                le_antisymm (not_lt.1 hqp_pos) (hq.2.2.2.1 x hx_icc (1 - i)).1
              rw [ite_eq_right (fun h ↦ absurd h hqp_pos)]
              have hΔpj_x : Δpj x = 0 := by
                dsimp only [Δpj, j]; rw [hqp_j0, hqpS_j, sub_zero]
              have hΔrj_x : 0 < Δrj x := by
                dsimp only [Y, Zj] at hY_x; rw [hΔpj_x] at hY_x; linarith
              have hqr_le : (qStar x).2 (1 - i) ≤ (q x).2 (1 - i) := by
                dsimp only [Δrj, j] at hΔrj_x; linarith
              have hmin_le := min_le_min_left (1 - uStar x i)
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hqr_le (hγ (1 - i)).le) hμ.le)
              linarith
          have h1mr : 0 < (1 - r j) * μ := mul_pos (sub_pos.2 (hr₁ j)) hμ
          nlinarith [ha_mem.2]
        have hZj_nonpos : ∀ s ∈ Icc τ₂ T, Zj s ≤ 0 := fun s hs ↦ by
          have hYs := hY_nonpos s hs
          have hΔpjs : 0 ≤ Δpj s := by
            have hs_icc : s ∈ Icc 0 T := ⟨hτ₂_icc.1.trans hs.1, hs.2⟩
            dsimp only [Δpj]; rw [hqj_post s hs.1, sub_zero]; exact (hq.2.2.2.1 s hs_icc j).1
          have h1mr : 0 < 1 - r j := sub_pos.2 (hr₁ j)
          dsimp only [Y] at hYs
          nlinarith
        have hge : 0 ≤ Δpj t := by
          dsimp only [Δpj]; rw [hqj_post t ht_gt.le, sub_zero]; exact (hq.2.2.2.1 t ht j).1
        refine sub_eq_zero.1 (le_antisymm ?_ hge)
        by_contra hpos
        push Not at hpos
        let S : Set ℝ := {s ∈ Icc τ₂ t | Δpj s = 0}
        have hS_closed : IsClosed S :=
          (hΔpj_cont.mono (Icc_subset_Icc hτ₂_icc.1 ht.2)).preimage_isClosed_of_isClosed
            isClosed_Icc (isClosed_singleton (x := 0))
        have hS_ne : S.Nonempty := ⟨τ₂, ⟨le_rfl, ht_gt.le⟩, hΔpj_τ₂⟩
        have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
        let a : ℝ := sSup S
        have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
        have ha_lt_t : a < t :=
          lt_of_le_of_ne ha_mem.1.2 (fun h ↦ by rw [h] at ha_mem; linarith [ha_mem.2, hpos])
        have ha_icc : a ∈ Icc 0 T := ⟨hτ₂_icc.1.trans ha_mem.1.1, ha_mem.1.2.trans ht.2⟩
        have hsub_ab := reentrant_primary_sub_ab hq hqStar j ha_icc ht ha_lt_t.le
        rw [show (q t).1 j - (qStar t).1 j = Δpj t from rfl,
          show (q a).1 j - (qStar a).1 j = Δpj a from rfl, ha_mem.2, sub_zero] at hsub_ab
        have hsub_set : Ioo a t ⊆ Ioc 0 T :=
          (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left ha_icc.1)).trans
            (Ioc_subset_Ioc_right ht.2)
        have hu_ge_ab : 0 ≤ ∫ s in a..t, (u s j - uStar s j) := by
          rw [intervalIntegral.integral_of_le ha_lt_t.le, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_nonneg_ae measurableSet_Ioo
            (((ae_restrict_iff' measurableSet_Ioo).1
              (ae_restrict_of_ae_restrict_of_subset hsub_set hu_ae_eq)).mono
                fun s hdiff hs ↦ ?_)
          have hdiff := hdiff hs
          have hs_icc : s ∈ Icc 0 T := ⟨ha_icc.1.trans hs.1.le, hs.2.le.trans ht.2⟩
          have hs_τ₂ : τ₂ ≤ s := ha_mem.1.1.trans hs.1.le
          have hs_gt_0 : 0 < Δpj s := by
            have hne0 : Δpj s ≠ 0 := fun h0 ↦
              not_le_of_gt hs.1 (le_csSup hS_bdd ⟨⟨hs_τ₂, hs.2.le⟩, h0⟩)
            have hnn : 0 ≤ Δpj s := by
              dsimp only [Δpj]; rw [hqj_post s hs_τ₂, sub_zero]; exact (hq.2.2.2.1 s hs_icc j).1
            exact lt_of_le_of_ne hnn hne0.symm
          have hqs_j_pos : 0 < (q s).1 j := by
            dsimp only [Δpj] at hs_gt_0; rw [hqj_post s hs_τ₂, sub_zero] at hs_gt_0; exact hs_gt_0
          have hui_eq : u s i = uStar s i := sub_eq_zero.1 hdiff
          have hqpS_j : (qStar s).1 j = 0 := hqj_post s hs_τ₂
          rw [hpol_q.2 s hs_icc, (hpol_traj T hT).2 s hs_icc]
          dsimp only [j] at hqs_j_pos hqpS_j ⊢
          rw [fixedPriorityPolicy_apply_other, fixedPriorityPolicy_apply_other,
            ← fixedPriorityPolicy_apply_self, ← fixedPriorityPolicy_apply_self,
            ← hpol_q.2 s hs_icc, ← (hpol_traj T hT).2 s hs_icc, hui_eq]
          simp only [hqs_j_pos, ↓reduceIte, hqpS_j, lt_self_iff_false]
          linarith [min_le_left (1 - uStar s i) (γ (1 - i) * (qStar s).2 (1 - i) / μ)]
        have hΔrj_le : ∫ s in a..t, Δrj s ≤ 0 := by
          rw [intervalIntegral.integral_of_le ha_lt_t.le, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_
          have hs_icc : s ∈ Icc 0 T := ⟨ha_icc.1.trans hs.1.le, hs.2.le.trans ht.2⟩
          have hs_τ₂ : τ₂ ≤ s := ha_mem.1.1.trans hs.1.le
          have hZjs := hZj_nonpos s ⟨hs_τ₂, hs.2.le.trans ht.2⟩
          have hΔpjs : 0 ≤ Δpj s := by
            dsimp only [Δpj]; rw [hqj_post s hs_τ₂, sub_zero]; exact (hq.2.2.2.1 s hs_icc j).1
          dsimp only [Zj] at hZjs
          nlinarith [hr₀' j]
        have : Δpj t ≤ 0 := by
          rw [hsub_ab]
          have h1 : γ j * ∫ s in a..t, Δrj s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hγ j).le hΔrj_le
          have h2 : 0 ≤ μ * ∫ s in a..t, (u s j - uStar s j) := mul_nonneg hμ.le hu_ge_ab
          linarith
        linarith
    simp only [holdingCost_apply]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    have hi_t := hi_eq t ht
    have hj_t := hj_eq t ht
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      dsimp only [j] at hj_t <;> simp at hj_t ⊢ <;> linarith

/-- Any feedback policy `ψ` prioritizing class `i` at all nonnegative states incurs at least as
much cumulative holding cost on `[0, T]` as `fixedPriorityPolicy γ μ i`. -/
theorem holdingCost_le_of_prioritizesClassAt {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 < r k) (hr₁ : ∀ k, r k < 1) (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ)
    (i : Fin 2) {ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ}
    (hψ : ∀ q, IsNonnegQueueState q → PrioritizesClassAt γ μ ψ i q)
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hq₀ : IsNonnegQueueState q₀) :
    ∃ qStar uStar,
      (∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ (fixedPriorityPolicy γ μ i) q₀ T qStar uStar) ∧
      ∀ T, 0 ≤ T → ∀ q u, IsPolicyTrajOn r γ μ ψ q₀ T q u →
        holdingCost T qStar ≤ holdingCost T q := by
  obtain ⟨qStar, uStar, hpol, hdom, _⟩ :=
    fixedPriorityTraj_dominance_and_uniqueness hr₀ hr₁ hγ hμ i hq₀
  exact ⟨qStar, uStar, hpol, fun T hT q u hq ↦ hdom T hT ψ q u hψ hq⟩

/-- Every trajectory `(q, u)` of `fixedPriorityPolicy γ μ i` starting from `q₀` incurs the exact
same cumulative holding cost on `[0, T]` as the canonical trajectory `qStar`. -/
theorem holdingCost_eq_of_fixedPriorityPolicy {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 < r k) (hr₁ : ∀ k, r k < 1) (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ)
    (i : Fin 2) {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hq₀ : IsNonnegQueueState q₀) :
    ∃ qStar uStar,
      (∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ (fixedPriorityPolicy γ μ i) q₀ T qStar uStar) ∧
      ∀ T, 0 ≤ T → ∀ q u, IsPolicyTrajOn r γ μ (fixedPriorityPolicy γ μ i) q₀ T q u →
        holdingCost T q = holdingCost T qStar := by
  obtain ⟨qStar, uStar, hpol, _, heq⟩ :=
    fixedPriorityTraj_dominance_and_uniqueness hr₀ hr₁ hγ hμ i hq₀
  exact ⟨qStar, uStar, hpol, heq⟩

end Papers.arxiv_2509_11383
