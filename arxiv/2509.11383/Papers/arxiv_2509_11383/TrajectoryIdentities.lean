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

public import Papers.arxiv_2509_11383.Model

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trajectory Conservation and Difference Identities

Reusable integral, conservation, exponential return-queue comparison, and post-clearing holding-cost
invariance identities for admissible trajectories `IsReentrantTrajOn` of Lin (Franklin) Feng, Yue
Hu, and Xu Kuang, *Prioritizing Recurrent Services* (`arXiv:2509.11383`, 2025-09-14).

## Main declarations

- `Papers.arxiv_2509_11383.reentrant_weighted_sum_identity`: integral equation for the effective
  class workload $q_i^r(t) + r_i q_i^p(t)$.
- `Papers.arxiv_2509_11383.reentrant_conservation_sum`: total class workload conservation
  relating $(1 - r_i) q_i^p + (q_i^r + r_i q_i^p)$ to cumulative service $\int_0^t u_i(s)\,ds$.
- `Papers.arxiv_2509_11383.reentrant_return_sub_exp_identity`: exponential difference identity
  for $e^{\gamma_k t} (q_{1,k}^r(t) - q_{2,k}^r(t))$ across two trajectories.
- `Papers.arxiv_2509_11383.reentrant_primary_sub_ab`: interval increment identity for primary
  queue differences $q_{1,k}^p - q_{2,k}^p$ on $[a, b]$.
- `Papers.arxiv_2509_11383.holdingCost_eq_of_zero_after`: invariance of `holdingCost` once both
  primary queues remain empty after $T_0$.

## Source correspondence

- Appendix A.1–A.2:
  supporting trajectory identities for dominance and uniqueness of fixed-priority policies.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2509_11383

/-- Weighted workload identity for `qᵢʳ + rᵢ qᵢᵖ` along an `IsReentrantTrajOn` trajectory. -/
lemma reentrant_weighted_sum_identity {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ}
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ}
    (hq : IsReentrantTrajOn r γ μ q₀ T q u) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ((q t).2 i + r i * (q t).1 i) - (q₀.2 i + r i * q₀.1 i) =
      r i * ((1 - r i) * γ i) * (∫ s in (0 : ℝ)..t, (q s).1 i) -
      ((1 - r i) * γ i) * (∫ s in (0 : ℝ)..t, (q s).2 i + r i * (q s).1 i) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hq_int : IntervalIntegrable (fun s ↦ reentrantDrift r γ μ (q s) (u s)) volume 0 t :=
    (intervalIntegrable_reentrantDrift r γ μ hT hq.1 hq.2.1).mono_set hsub
  let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
    (r i) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
  have hdrift := congrArg L (hq.2.2.2.2 t ht)
  rw [map_add, ← L.intervalIntegral_comp_comm hq_int] at hdrift
  have hsimp : ∀ s, L (reentrantDrift r γ μ (q s) (u s)) =
      r i * ((1 - r i) * γ i) * (q s).1 i -
      ((1 - r i) * γ i) * ((q s).2 i + r i * (q s).1 i) := fun s ↦ by
    simp [L]; ring
  simp_rw [hsimp] at hdrift
  have hsub_icc : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have h1_int : IntervalIntegrable (fun s ↦ (q s).1 i) volume 0 t :=
    ((((continuous_apply i).comp continuous_fst).comp_continuousOn hq.1).mono
      hsub_icc).intervalIntegrable
  have h2_int : IntervalIntegrable (fun s ↦ (q s).2 i) volume 0 t :=
    ((((continuous_apply i).comp continuous_snd).comp_continuousOn hq.1).mono
      hsub_icc).intervalIntegrable
  rw [intervalIntegral.integral_sub (h1_int.const_mul (r i * ((1 - r i) * γ i)))
      ((h2_int.add (h1_int.const_mul (r i))).const_mul ((1 - r i) * γ i)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hdrift
  have hL : L (q t) = (q t).2 i + r i * (q t).1 i := by simp [L]
  have hL₀ : L q₀ = q₀.2 i + r i * q₀.1 i := by simp [L]
  rw [hL, hL₀] at hdrift
  linarith [hdrift]

/-- Conservation identity for total class workload `(1 - rᵢ) qᵢᵖ + (qᵢʳ + rᵢ qᵢᵖ)` on `[0, t]`. -/
lemma reentrant_conservation_sum {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ}
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ}
    (hq : IsReentrantTrajOn r γ μ q₀ T q u) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ((1 - r i) * (q t).1 i + ((q t).2 i + r i * (q t).1 i)) -
      ((1 - r i) * q₀.1 i + (q₀.2 i + r i * q₀.1 i)) =
      -(1 - r i) * μ * (∫ s in (0 : ℝ)..t, u s i) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hq_int : IntervalIntegrable (fun s ↦ reentrantDrift r γ μ (q s) (u s)) volume 0 t :=
    (intervalIntegrable_reentrantDrift r γ μ hT hq.1 hq.2.1).mono_set hsub
  let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  have hdrift := congrArg L (hq.2.2.2.2 t ht)
  rw [map_add, ← L.intervalIntegral_comp_comm hq_int] at hdrift
  have hsimp : ∀ s, L (reentrantDrift r γ μ (q s) (u s)) = -(1 - r i) * μ * u s i := fun s ↦ by
    simp [L]; ring
  simp_rw [hsimp, intervalIntegral.integral_const_mul] at hdrift
  have hL : L (q t) = (1 - r i) * (q t).1 i + ((q t).2 i + r i * (q t).1 i) := by
    simp [L]; ring
  have hL₀ : L q₀ = (1 - r i) * q₀.1 i + (q₀.2 i + r i * q₀.1 i) := by
    simp [L]; ring
  rw [hL, hL₀] at hdrift
  linarith [hdrift]

/-- Exponential integrating-factor difference identity for return queues on `[a, b]`. -/
lemma reentrant_return_sub_exp_identity {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ}
    {q₁ q₂ : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u₁ u₂ : ℝ → Fin 2 → ℝ}
    (hq₁ : IsReentrantTrajOn r γ μ q₀ T q₁ u₁) (hq₂ : IsReentrantTrajOn r γ μ q₀ T q₂ u₂)
    (k : Fin 2) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    Real.exp (γ k * b) * ((q₁ b).2 k - (q₂ b).2 k) -
      Real.exp (γ k * a) * ((q₁ a).2 k - (q₂ a).2 k) =
      r k * μ * ∫ s in a..b, Real.exp (γ k * s) * (u₁ s k - u₂ s k) := by
  have single_traj : ∀ {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ},
      IsReentrantTrajOn r γ μ q₀ T q u →
      Real.exp (γ k * b) * (q b).2 k - Real.exp (γ k * a) * (q a).2 k =
        r k * μ * ∫ s in a..b, Real.exp (γ k * s) * u s k := by
    intro q u hq
    have exp_id : ∀ {t : ℝ} (ht : t ∈ Icc 0 T),
        Real.exp (γ k * t) * (q t).2 k =
          q₀.2 k + r k * μ * ∫ s in (0 : ℝ)..t, Real.exp (γ k * s) * u s k := by
      intro t ht
      have hret := hq.reentrantReturn_eq_integral (i := k) ht
      have hint_eq : Real.exp (γ k * t) * ∫ s in (0 : ℝ)..t, Real.exp (-γ k * (t - s)) * u s k =
          ∫ s in (0 : ℝ)..t, Real.exp (γ k * s) * u s k := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        calc Real.exp (γ k * t) * (Real.exp (-γ k * (t - s)) * u s k)
            = (Real.exp (γ k * t) * Real.exp (-γ k * (t - s))) * u s k := by ring
          _ = Real.exp (γ k * t + -γ k * (t - s)) * u s k := by rw [← Real.exp_add]
          _ = Real.exp (γ k * s) * u s k := by congr 2; ring
      calc Real.exp (γ k * t) * (q t).2 k
          = Real.exp (γ k * t) * (Real.exp (-γ k * t) * q₀.2 k +
              r k * μ * ∫ s in (0 : ℝ)..t, Real.exp (-γ k * (t - s)) * u s k) := by rw [hret]
        _ = (Real.exp (γ k * t) * Real.exp (-γ k * t)) * q₀.2 k +
              r k * μ * (Real.exp (γ k * t) *
                ∫ s in (0 : ℝ)..t, Real.exp (-γ k * (t - s)) * u s k) := by ring
        _ = q₀.2 k + r k * μ * ∫ s in (0 : ℝ)..t, Real.exp (γ k * s) * u s k := by
              rw [← Real.exp_add, show γ k * t + -γ k * t = 0 by ring, Real.exp_zero, one_mul,
                hint_eq]
    have hu_base : IntervalIntegrable (fun s ↦ u s k) volume 0 T :=
      ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).integrable_comp hq.2.1.1,
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).integrable_comp hq.2.1.2⟩
    have hu_int : IntervalIntegrable (fun s ↦ Real.exp (γ k * s) * u s k) volume 0 T :=
      hu_base.continuousOn_mul (by fun_prop : Continuous fun s ↦ Real.exp (γ k * s)).continuousOn
    have hsub_b : uIcc 0 b ⊆ uIcc 0 T := by
      rw [uIcc_of_le hb.1, uIcc_of_le (ha.1.trans (hab.trans hb.2))]
      exact Icc_subset_Icc_right hb.2
    have hsub_a : uIcc 0 a ⊆ uIcc 0 T := by
      rw [uIcc_of_le ha.1, uIcc_of_le (ha.1.trans (hab.trans hb.2))]
      exact Icc_subset_Icc_right ha.2
    rw [exp_id hb, exp_id ha]
    have hsub_int := intervalIntegral.integral_interval_sub_left
      (hu_int.mono_set hsub_b) (hu_int.mono_set hsub_a)
    linear_combination r k * μ * hsub_int
  have h1 := single_traj hq₁
  have h2 := single_traj hq₂
  have hsub : uIcc a b ⊆ uIcc 0 T := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.1.trans (hab.trans hb.2))]; exact Icc_subset_Icc ha.1 hb.2
  have hu₁_base : IntervalIntegrable (fun s ↦ u₁ s k) volume 0 T :=
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).integrable_comp hq₁.2.1.1,
     (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).integrable_comp hq₁.2.1.2⟩
  have hu₂_base : IntervalIntegrable (fun s ↦ u₂ s k) volume 0 T :=
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).integrable_comp hq₂.2.1.1,
     (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).integrable_comp hq₂.2.1.2⟩
  have hu₁_int : IntervalIntegrable (fun s ↦ Real.exp (γ k * s) * u₁ s k) volume a b :=
    (hu₁_base.mono_set hsub).continuousOn_mul
      (by fun_prop : Continuous fun s ↦ Real.exp (γ k * s)).continuousOn
  have hu₂_int : IntervalIntegrable (fun s ↦ Real.exp (γ k * s) * u₂ s k) volume a b :=
    (hu₂_base.mono_set hsub).continuousOn_mul
      (by fun_prop : Continuous fun s ↦ Real.exp (γ k * s)).continuousOn
  have hdiff_int : (∫ s in a..b, Real.exp (γ k * s) * (u₁ s k - u₂ s k)) =
      (∫ s in a..b, Real.exp (γ k * s) * u₁ s k) - ∫ s in a..b, Real.exp (γ k * s) * u₂ s k := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hu₁_int hu₂_int
  rw [hdiff_int]
  linear_combination h1 - h2

/-- Interval increment identity for the primary-queue difference between two trajectories. -/
lemma reentrant_primary_sub_ab {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ}
    {q₁ q₂ : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u₁ u₂ : ℝ → Fin 2 → ℝ}
    (hq₁ : IsReentrantTrajOn r γ μ q₀ T q₁ u₁) (hq₂ : IsReentrantTrajOn r γ μ q₀ T q₂ u₂)
    (k : Fin 2) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    ((q₁ b).1 k - (q₂ b).1 k) - ((q₁ a).1 k - (q₂ a).1 k) =
      γ k * (∫ s in a..b, ((q₁ s).2 k - (q₂ s).2 k)) -
        μ * (∫ s in a..b, (u₁ s k - u₂ s k)) := by
  have hT : 0 ≤ T := ha.1.trans ha.2
  have hsub : uIcc a b ⊆ Icc 0 T := by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2
  let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  have hd1 := congrArg₂ (· - ·) (congrArg L (hq₁.2.2.2.2 b hb)) (congrArg L (hq₁.2.2.2.2 a ha))
  have hd2 := congrArg₂ (· - ·) (congrArg L (hq₂.2.2.2.2 b hb)) (congrArg L (hq₂.2.2.2.2 a ha))
  have hq₁_int : IntervalIntegrable (fun s ↦ reentrantDrift r γ μ (q₁ s) (u₁ s)) volume 0 T :=
    intervalIntegrable_reentrantDrift r γ μ hT hq₁.1 hq₁.2.1
  have hq₂_int : IntervalIntegrable (fun s ↦ reentrantDrift r γ μ (q₂ s) (u₂ s)) volume 0 T :=
    intervalIntegrable_reentrantDrift r γ μ hT hq₂.1 hq₂.2.1
  have hsub_u : uIcc a b ⊆ uIcc 0 T := by rw [uIcc_of_le hT]; exact hsub
  have hsub_0a : uIcc 0 a ⊆ uIcc 0 T := by
    rw [uIcc_of_le ha.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ha.2
  have hsub_0b : uIcc 0 b ⊆ uIcc 0 T := by
    rw [uIcc_of_le hb.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hb.2
  rw [map_add, map_add, add_sub_add_left_eq_sub,
    ← map_sub L (∫ s in (0 : ℝ)..b, reentrantDrift r γ μ (q₁ s) (u₁ s)),
    intervalIntegral.integral_interval_sub_left
      (hq₁_int.mono_set hsub_0b) (hq₁_int.mono_set hsub_0a),
    ← L.intervalIntegral_comp_comm (hq₁_int.mono_set hsub_u)] at hd1
  rw [map_add, map_add, add_sub_add_left_eq_sub,
    ← map_sub L (∫ s in (0 : ℝ)..b, reentrantDrift r γ μ (q₂ s) (u₂ s)),
    intervalIntegral.integral_interval_sub_left
      (hq₂_int.mono_set hsub_0b) (hq₂_int.mono_set hsub_0a),
    ← L.intervalIntegral_comp_comm (hq₂_int.mono_set hsub_u)] at hd2
  have h1_int : IntervalIntegrable (fun s ↦ L (reentrantDrift r γ μ (q₁ s) (u₁ s))) volume a b :=
    ⟨L.integrable_comp (hq₁_int.mono_set hsub_u).1,
      L.integrable_comp (hq₁_int.mono_set hsub_u).2⟩
  have h2_int : IntervalIntegrable (fun s ↦ L (reentrantDrift r γ μ (q₂ s) (u₂ s))) volume a b :=
    ⟨L.integrable_comp (hq₂_int.mono_set hsub_u).1,
      L.integrable_comp (hq₂_int.mono_set hsub_u).2⟩
  have hdiff := congrArg₂ (· - ·) hd1 hd2
  rw [← intervalIntegral.integral_sub h1_int h2_int] at hdiff
  have hr_int : IntervalIntegrable (fun s ↦ (q₁ s).2 k - (q₂ s).2 k) volume a b :=
    ((((((continuous_apply k).comp continuous_snd).comp_continuousOn hq₁.1).sub
      (((continuous_apply k).comp continuous_snd).comp_continuousOn hq₂.1)).mono
        hsub).intervalIntegrable)
  let projk : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k
  have hu₁_0T : IntervalIntegrable (fun s ↦ u₁ s k) volume 0 T :=
    ⟨projk.integrable_comp hq₁.2.1.1, projk.integrable_comp hq₁.2.1.2⟩
  have hu₂_0T : IntervalIntegrable (fun s ↦ u₂ s k) volume 0 T :=
    ⟨projk.integrable_comp hq₂.2.1.1, projk.integrable_comp hq₂.2.1.2⟩
  have hu₁_i : IntervalIntegrable (fun s ↦ u₁ s k) volume a b := hu₁_0T.mono_set hsub_u
  have hu₂_i : IntervalIntegrable (fun s ↦ u₂ s k) volume a b := hu₂_0T.mono_set hsub_u
  have hsimp : ∀ s, L (reentrantDrift r γ μ (q₁ s) (u₁ s)) -
      L (reentrantDrift r γ μ (q₂ s) (u₂ s)) =
      γ k * ((q₁ s).2 k - (q₂ s).2 k) - μ * (u₁ s k - u₂ s k) := fun s ↦ by
    simp [L]; ring
  simp_rw [hsimp] at hdiff
  rw [intervalIntegral.integral_sub (hr_int.const_mul (γ k))
    ((hu₁_i.sub hu₂_i).const_mul μ), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hdiff
  simp [L] at hdiff
  linarith

/-- Invariance of cumulative holding cost once both primary queues remain zero for `t ≥ T₀`. -/
lemma holdingCost_eq_of_zero_after {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T₀ T : ℝ}
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ}
    (hT₀ : 0 ≤ T₀) (hT₀_le : T₀ ≤ T)
    (hq : IsReentrantTrajOn r γ μ q₀ T q u)
    (hzero : ∀ t, T₀ ≤ t → (q t).1 0 = 0 ∧ (q t).1 1 = 0) :
    holdingCost T q = holdingCost T₀ q := by
  simp only [holdingCost_apply]
  have hq_int : IntervalIntegrable (fun t ↦ (q t).1 0 + (q t).1 1) volume 0 T :=
    (((((continuous_apply 0).comp continuous_fst).comp_continuousOn hq.1).add
      (((continuous_apply 1).comp continuous_fst).comp_continuousOn hq.1)).mono
        (uIcc_of_le (hT₀.trans hT₀_le)).le).intervalIntegrable
  have hsub1 : uIcc 0 T₀ ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT₀, uIcc_of_le (hT₀.trans hT₀_le)]; exact Icc_subset_Icc_right hT₀_le
  have hsub2 : uIcc T₀ T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT₀_le, uIcc_of_le (hT₀.trans hT₀_le)]; exact Icc_subset_Icc_left hT₀
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hq_int.mono_set hsub1) (hq_int.mono_set hsub2)]
  have htail : ∫ t in T₀..T, ((q t).1 0 + (q t).1 1) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ ?_),
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hT₀_le] at ht
    have h0 := hzero t ht.1
    rw [h0.1, h0.2, add_zero]
  linarith

end Papers.arxiv_2509_11383
