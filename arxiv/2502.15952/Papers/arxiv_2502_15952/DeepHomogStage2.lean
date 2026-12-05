module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.DeepHomogStage2Exits

/-!
# Stage-2 Alignment Theorem for Deep Homogeneous Neural Networks (`L > 2`)

Stage-2 existence and near-origin alignment comparison on `[0, Tbar]` starting from an intermediate
unit-cone vector `a` (`0 < ‖a‖ ≤ dt_max`), without assuming boundedness below (`hbdd`).

## Main declarations

* `deepHomog_stage2_alignment`: given a fixed unit reference vector `w₁` in `1 - γ < ⟪w_*, w₁⟫`,
  produces a single constant NCF blowup time `T ∈ [1/(L(L-2)N(w_*)), T_max]` such that for every
  `a` inside `1 - γ^2/4 < ⟪w_*, ‖a‖⁻¹ • a⟫` with `0 < ‖a‖ ≤ dt_max < 1` and
  `‖‖a‖⁻¹ • a - w₁‖ ≤ C₀ * ‖a‖ ^ L`, `gfSol a` survives beyond `Tbar / ‖a‖ ^ (L - 2)` and satisfies
  the Stage-2 alignment bound `(C₁ + sqrt(2 γ_rate)) * ‖a‖ ^ ((L + 1) Δ / (2 L^2 N(w_*) + Δ))`.

## Source correspondence

* `sample.tex`:
  - Second stage of Lem. `\label{init_align_Lhm}` (lines 2134–2289): `deepHomog_stage2_alignment`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section DeepHomogStage2

variable {d k n : ℕ}

private lemma le_of_continuousOn_Ico_stage2 {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (h0 : f 0 ≤ g 0) (hico : ∀ s ∈ Ico 0 T, f s ≤ g s) :
    ∀ s ∈ Icc 0 T, f s ≤ g s := fun s hs ↦ by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simpa only [hs0] using h0
  · rcases eq_or_lt_of_le hs.2 with hst | hlt
    · rw [hst]
      have hmem_lt : Icc 0 T ∈ 𝓝[<] T :=
        mem_of_superset (Ico_mem_nhdsLT hT_pos) Ico_subset_Icc_self
      have hle_nhds : 𝓝[<] T ≤ 𝓝[Icc 0 T] T :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem_lt)
      exact le_of_tendsto_of_tendsto
        ((hf.continuousWithinAt ⟨hT_pos.le, le_rfl⟩).mono_left hle_nhds)
        ((hg.continuousWithinAt ⟨hT_pos.le, le_rfl⟩).mono_left hle_nhds)
        (mem_of_superset (Ico_mem_nhdsLT hT_pos) hico)
    · exact hico s ⟨hs.1, hlt⟩

/-- Stage 2 of Lemma `\label{init_align_Lhm}` without `hbdd`: for a fixed unit reference vector
`w₁` in `1 - γ < ⟪w_*, w₁⟫`, there exists a constant NCF blowup time `T` such that for any `a` in
the tight cone `1 - γ^2/4 < ⟪w_*, ‖a‖⁻¹ • a⟫` with `0 < ‖a‖ ≤ dt_max < 1` and
`‖‖a‖⁻¹ • a - w₁‖ ≤ C₀ * ‖a‖ ^ L`, `gfSol a` survives up to `Tbar / ‖a‖^(L-2)` and reaches
`bval * ‖a‖^(Δ/(2L^2 N(w_*)+Δ)) • w_*` within
`(C₁ + sqrt(2 γ_rate)) * ‖a‖^((L+1)Δ/(2L^2 N(w_*)+Δ))`. -/
theorem deepHomog_stage2_alignment
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {γ γ_rate γ_hess α_cone α₀ N₀ β T_max C₀ C₁ dt_max : ℝ}
    (hγ : 0 < γ) (hγ_half : γ ≤ 1 / 2) (hγ_rate : γ ≤ γ_rate) (hγ_hess : γ ≤ γ_hess)
    (hα_pos : 0 < α_cone) (hα₀ : 0 < α₀)
    (hN₀_pos : 0 < N₀)
    (hβ : 0 < β) (hT_max : T_max = 1 / (L * (L - 2) * N₀)) (hC₀_nn : 0 ≤ C₀)
    (hμ_lt : (L * (L - 1) * neuralCorrelation H x y ℓ wstar + α₀) *
        (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀) < (L + 1) / (L - 2))
    (hC₁_eq : C₁ =
      C₀ + 2 * ((C₀ +
          (β * (1 + α_cone) ^ (2 * L - 1) /
            ((L + 1) / (L - 2) -
              (L * (L - 1) * neuralCorrelation H x y ℓ wstar + α₀) *
                (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀))) * T_max) *
          T_max ^ ((L + 1) / (L - 2)) *
          (L * (L - 2) * neuralCorrelation H x y ℓ wstar) ^ ((L + 1) / (L - 2)) + 1))
    (hcone_align : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      (Δ / 2) * ‖u - wstar‖ ^ 2 ≤
        ⟪wstar, ∇ (neuralCorrelation H x y ℓ) u⟫_ℝ -
          L * neuralCorrelation H x y ℓ u * ⟪wstar, u⟫_ℝ)
    (hN_low : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      N₀ ≤ neuralCorrelation H x y ℓ u)
    (hrate : ∀ w₀ : EuclideanSpace ℝ (Fin k), ‖w₀‖ = 1 → 1 - γ_rate < ⟪wstar, w₀⟫_ℝ →
      let w := ncfSol H x y ℓ w₀
      0 < neuralCorrelation H x y ℓ w₀ ∧
        ∃ T : ℝ, 0 < T ∧ ncfMaxTime H x y ℓ w₀ = (T : WithTop ℝ) ∧
          1 / (L * (L - 2) * neuralCorrelation H x y ℓ wstar) ≤ T ∧
          T ≤ 1 / (L * (L - 2) * neuralCorrelation H x y ℓ w₀) ∧
          Tendsto (fun t : ℝ ↦ ‖w t‖) (𝓝[<] T) atTop ∧
          StrictMonoOn (fun t : ℝ ↦ ‖w t‖) (Ico 0 T) ∧
          (∀ t ∈ Ico (0 : ℝ) T,
            1 - γ_rate * (1 - t / T) ^
                (Δ / (L * (L - 2) * neuralCorrelation H x y ℓ wstar)) ≤
              ⟪wstar, w t⟫_ℝ / ‖w t‖) ∧
          let g := fun t : ℝ ↦ (T - t) ^ (1 / (L - 2)) • w t
          (∀ t ∈ Ico (0 : ℝ) T, w t = ((T - t) ^ (1 / (L - 2)))⁻¹ • g t) ∧
          AntitoneOn (fun t : ℝ ↦ ‖g t‖) (Ico 0 T) ∧
          ‖g 0‖ ^ (L - 2) = T ∧
          Tendsto (fun t : ℝ ↦ ‖g t‖ ^ (L - 2)) (𝓝[<] T)
            (𝓝 (1 / (L * (L - 2) * neuralCorrelation H x y ℓ wstar))))
    (hhess : ∀ u v : EuclideanSpace ℝ (Fin k),
      u ≠ 0 → v ≠ 0 → (1 - γ_hess) * ‖u‖ ≤ ⟪u, wstar⟫_ℝ → (1 - γ_hess) * ‖v‖ ≤ ⟪v, wstar⟫_ℝ →
        ⟪∇ (neuralCorrelation H x y ℓ) u - ∇ (neuralCorrelation H x y ℓ) v, u - v⟫_ℝ ≤
          (L * (L - 1) * neuralCorrelation H x y ℓ wstar + α₀) *
            (max ‖u‖ ‖v‖) ^ (L - 2) * ‖u - v‖ ^ 2)
    (hβ_bd : ∀ w, ‖lossResidual H x y ℓ w‖ ≤ β * ‖w‖ ^ (2 * L - 1))
    (hdt_max_lt1 : dt_max < 1)
    (hdt_small_cone : C₁ * dt_max ^ (L * Δ / (2 * L ^ 2 * neuralCorrelation H x y ℓ wstar + Δ)) ≤
      α_cone)
    (hdt_small_align :
      β * (1 + α_cone) ^ (2 * L - 2) * T_max * ((L - 2) / L) *
          dt_max ^ (L * Δ / (2 * L ^ 2 * neuralCorrelation H x y ℓ wstar + Δ)) < γ / 4)
    {w₁ : EuclideanSpace ℝ (Fin k)} (hw₁_norm : ‖w₁‖ = 1) (hw₁_cone : 1 - γ < ⟪wstar, w₁⟫_ℝ) :
    let N := neuralCorrelation H x y ℓ
    ∃ T : ℝ, T ∈ Icc (1 / (L * (L - 2) * N wstar)) T_max ∧
      ∀ {a : EuclideanSpace ℝ (Fin k)},
        0 < ‖a‖ → ‖a‖ ≤ dt_max →
        1 - γ ^ 2 / 4 < ⟪wstar, ‖a‖⁻¹ • a⟫_ℝ →
        ‖‖a‖⁻¹ • a - w₁‖ ≤ C₀ * ‖a‖ ^ L →
        let dt := ‖a‖
        let η_exp := 2 * (L - 2) * L ^ 2 * N wstar / (2 * L ^ 2 * N wstar + Δ)
        let Tbar := T * (1 - dt ^ η_exp)
        let g := fun t : ℝ ↦ (T - t) ^ (1 / (L - 2)) • ncfSol H x y ℓ w₁ t
        let bval := ‖g Tbar‖ / T ^ (1 / (L - 2))
        0 < Tbar ∧ Tbar < T ∧ 0 < bval ∧
          bval ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * N wstar)) 1 ∧
          bval ∈ Icc ((N₀ / N wstar) ^ (1 / (L - 2))) 1 ∧
          ((Tbar / dt ^ (L - 2) : ℝ) : WithTop ℝ) < gfMaxTime H x y ℓ a ∧
          ‖gfSol H x y ℓ a (Tbar / dt ^ (L - 2)) -
              (bval * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ))) • wstar‖ ≤
            (C₁ + Real.sqrt (2 * γ_rate)) *
              dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
  intro N
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  have hΔ : 0 < Δ := hkkt.2.1
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  obtain ⟨_, T, hT_pos, hmax_z₂, hT_low, hT_up_N0, _, hz₂_mono, hz₂_align, _, hg_anti,
    hg0_pow, hg_lim⟩ := hrate w₁ hw₁_norm (by linarith only [hw₁_cone, hγ_rate])
  have hN_w1_ge : N₀ ≤ N w₁ := hN_low w₁ hw₁_norm (by rw [real_inner_comm]; exact hw₁_cone.le)
  have hT_up : T ≤ T_max := by
    rw [hT_max]
    exact hT_up_N0.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hN_w1_ge (mul_pos hL_pos hLm2_pos).le))
  refine ⟨T, ⟨hT_low, hT_up⟩, fun {a} ha_pos ha_le hw₁_align ha_w₁ ↦ ?_⟩
  let dt := ‖a‖
  have hdt_lt1 : dt < 1 := ha_le.trans_lt hdt_max_lt1
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
  let η_exp : ℝ := 2 * (L - 2) * L ^ 2 * N wstar / (2 * L ^ 2 * N wstar + Δ)
  have hη_pos : 0 < η_exp := by positivity
  let Tbar : ℝ := T * (1 - dt ^ η_exp)
  have hdtη_pos : 0 < dt ^ η_exp := Real.rpow_pos_of_pos ha_pos _
  have hdtη_lt1 : dt ^ η_exp < 1 := Real.rpow_lt_one ha_pos.le hdt_lt1 hη_pos
  have hTbar_pos : 0 < Tbar := mul_pos hT_pos (sub_pos.mpr hdtη_lt1)
  have hTbar_lt : Tbar < T := by dsimp [Tbar]; nlinarith only [hT_pos, hdtη_pos]
  let z₂ := ncfSol H x y ℓ w₁
  let g := fun t : ℝ ↦ (T - t) ^ (1 / (L - 2)) • z₂ t
  have hTbar_ico : Tbar ∈ Ico 0 T := ⟨hTbar_pos.le, hTbar_lt⟩
  have hg_pow_low : 1 / (L * (L - 2) * N wstar) ≤ ‖g Tbar‖ ^ (L - 2) := by
    have hmono_rpow : AntitoneOn (fun t : ℝ ↦ ‖g t‖ ^ (L - 2)) (Ico 0 T) :=
      fun t₁ ht₁ t₂ ht₂ h12 ↦
        Real.rpow_le_rpow (norm_nonneg _) (hg_anti ht₁ ht₂ h12) hLm2_pos.le
    have hconst : ∀ᶠ s in 𝓝[<] T, ‖g s‖ ^ (L - 2) ≤ ‖g Tbar‖ ^ (L - 2) := by
      filter_upwards [Ioo_mem_nhdsLT hTbar_lt] with s hs
      exact hmono_rpow hTbar_ico ⟨hTbar_pos.le.trans hs.1.le, hs.2⟩ hs.1.le
    exact le_of_tendsto hg_lim hconst
  have hg_pow_up : ‖g Tbar‖ ^ (L - 2) ≤ T := by
    rw [← hg0_pow]
    exact Real.rpow_le_rpow (norm_nonneg _) (hg_anti ⟨le_rfl, hT_pos⟩ hTbar_ico hTbar_pos.le)
      hLm2_pos.le
  let bval : ℝ := ‖g Tbar‖ / T ^ (1 / (L - 2))
  have hb_pow_eq : bval ^ (L - 2) = ‖g Tbar‖ ^ (L - 2) / T := by
    dsimp [bval]
    rw [Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg hT_pos.le _),
      ← Real.rpow_mul hT_pos.le, one_div_mul_cancel hLm2_pos.ne', Real.rpow_one]
  have hb_pow_mem : bval ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * N wstar)) 1 := by
    rw [hb_pow_eq]
    refine ⟨?_, (div_le_one hT_pos).mpr hg_pow_up⟩
    have hid : 1 / (T * L * (L - 2) * N wstar) = (1 / (L * (L - 2) * N wstar)) / T := by
      have hNne : N wstar ≠ 0 := hNpos.ne'
      field_simp [hT_pos.ne', hL_pos.ne', hLm2_pos.ne', hNne]
    rw [hid]
    exact div_le_div_of_nonneg_right hg_pow_low hT_pos.le
  have hb_nn : 0 ≤ bval := div_nonneg (norm_nonneg _) (Real.rpow_nonneg hT_pos.le _)
  have hb_low : (N₀ / N wstar) ^ (1 / (L - 2)) ≤ bval := by
    have hpow_low : N₀ / N wstar ≤ bval ^ (L - 2) := by
      have h1 : N₀ / N wstar = 1 / (T_max * L * (L - 2) * N wstar) := by
        rw [hT_max]
        have hNne : N wstar ≠ 0 := hNpos.ne'
        field_simp [hL_pos.ne', hLm2_pos.ne', hNne, hN₀_pos.ne']
      have h2 : 1 / (T_max * L * (L - 2) * N wstar) ≤ 1 / (T * L * (L - 2) * N wstar) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact (h1 ▸ h2).trans hb_pow_mem.1
    have hpow := Real.rpow_le_rpow (div_pos hN₀_pos hNpos).le hpow_low
      (one_div_pos.mpr hLm2_pos).le
    rwa [← Real.rpow_mul hb_nn, mul_one_div_cancel hLm2_pos.ne', Real.rpow_one] at hpow
  have hb_pos : 0 < bval :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hN₀_pos hNpos) _) hb_low
  have hb_le1 : bval ≤ 1 := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hb_nn _) hb_pow_mem.2
      (one_div_pos.mpr hLm2_pos).le
    rw [Real.one_rpow, ← Real.rpow_mul hb_nn, mul_one_div_cancel hLm2_pos.ne',
      Real.rpow_one] at hpow
    exact hpow
  have hw₁_ne : w₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hw₁_norm])
  have h1mT_bar : 1 - Tbar / T = dt ^ η_exp := by
    dsimp [Tbar]; field_simp [hT_pos.ne']; ring
  have hT_sub_bar : T - Tbar = T * dt ^ η_exp := by dsimp [Tbar]; ring
  have hz₂_norm_eq : ∀ s ∈ Ico 0 T, ‖z₂ s‖ = ‖g s‖ / (T - s) ^ (1 / (L - 2)) := fun s hs ↦ by
    have hTs : 0 < T - s := sub_pos.mpr hs.2
    have hp_pos : 0 < (T - s) ^ (1 / (L - 2)) := Real.rpow_pos_of_pos hTs _
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg hp_pos.le, mul_div_cancel_left₀ _ hp_pos.ne']
  have hz₂_norm_le : ∀ s ∈ Ico 0 T, ‖z₂ s‖ ≤ (1 - s / T) ^ (-(1 / (L - 2))) := fun s hs ↦ by
    have h1ms : 0 < 1 - s / T := by rw [sub_pos, div_lt_one hT_pos]; exact hs.2
    have hg_le_0 : ‖g s‖ ≤ T ^ (1 / (L - 2)) := by
      have h1 := hg_anti ⟨le_rfl, hT_pos⟩ hs hs.1
      have hg0_eq : ‖g 0‖ = T ^ (1 / (L - 2)) := by
        have h2 := congrArg (fun r ↦ r ^ (1 / (L - 2))) hg0_pow
        dsimp only at h2
        rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hLm2_pos.ne',
          Real.rpow_one] at h2
      linarith only [h1, hg0_eq]
    have hden_eq : (T - s) ^ (1 / (L - 2)) = T ^ (1 / (L - 2)) * (1 - s / T) ^ (1 / (L - 2)) := by
      rw [← Real.mul_rpow hT_pos.le h1ms.le]
      congr 1; field_simp [hT_pos.ne']
    rw [hz₂_norm_eq s hs, hden_eq, Real.rpow_neg h1ms.le, ← one_div]
    calc ‖g s‖ / (T ^ (1 / (L - 2)) * (1 - s / T) ^ (1 / (L - 2)))
        ≤ T ^ (1 / (L - 2)) / (T ^ (1 / (L - 2)) * (1 - s / T) ^ (1 / (L - 2))) :=
          div_le_div_of_nonneg_right hg_le_0 (by positivity)
      _ = 1 / (1 - s / T) ^ (1 / (L - 2)) := by
          field_simp [(Real.rpow_pos_of_pos hT_pos _).ne', (Real.rpow_pos_of_pos h1ms _).ne']
  have hz₂_norm_low : ∀ s ∈ Ico 0 T,
      (1 / (L * (L - 2) * N wstar)) ^ (1 / (L - 2)) / (T - s) ^ (1 / (L - 2)) ≤ ‖z₂ s‖ :=
    fun s hs ↦ by
      have hmono_rpow : AntitoneOn (fun t : ℝ ↦ ‖g t‖ ^ (L - 2)) (Ico 0 T) :=
        fun t₁ ht₁ t₂ ht₂ h12 ↦
          Real.rpow_le_rpow (norm_nonneg _) (hg_anti ht₁ ht₂ h12) hLm2_pos.le
      have hconst : ∀ᶠ τ in 𝓝[<] T, ‖g τ‖ ^ (L - 2) ≤ ‖g s‖ ^ (L - 2) := by
        filter_upwards [Ioo_mem_nhdsLT hs.2] with τ hτ
        exact hmono_rpow hs ⟨hs.1.trans hτ.1.le, hτ.2⟩ hτ.1.le
      have hgs_pow : 1 / (L * (L - 2) * N wstar) ≤ ‖g s‖ ^ (L - 2) :=
        le_of_tendsto hg_lim hconst
      have hgs_low : (1 / (L * (L - 2) * N wstar)) ^ (1 / (L - 2)) ≤ ‖g s‖ := by
        have h1 := Real.rpow_le_rpow (by positivity) hgs_pow (one_div_pos.mpr hLm2_pos).le
        rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hLm2_pos.ne',
          Real.rpow_one] at h1
      rw [hz₂_norm_eq s hs]
      exact div_le_div_of_nonneg_right hgs_low (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hz₂_Tbar_pow_le : ∀ p : ℝ, 0 ≤ p →
      ‖z₂ Tbar‖ ^ p ≤ dt ^ (-(p * η_exp / (L - 2))) := fun p hp ↦ by
    have h1 := hz₂_norm_le Tbar hTbar_ico
    rw [h1mT_bar] at h1
    have h2 : (dt ^ η_exp) ^ (-(1 / (L - 2))) = dt ^ (-(η_exp / (L - 2))) := by
      rw [← Real.rpow_mul ha_pos.le]; congr 1; ring
    rw [h2] at h1
    have hpow := Real.rpow_le_rpow (norm_nonneg _) h1 hp
    rw [← Real.rpow_mul ha_pos.le] at hpow
    refine hpow.trans_eq ?_
    congr 1; ring
  have hT_max_pos : 0 < T_max := hT_pos.trans_le hT_up
  have hC₀_lt_C₁ : C₀ < C₁ := by
    rw [hC₁_eq]
    have hdenom : 0 < (L + 1) / (L - 2) -
        (L * (L - 1) * neuralCorrelation H x y ℓ wstar + α₀) *
          (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀) :=
      sub_pos.mpr hμ_lt
    have hinner_nn : 0 ≤ (C₀ +
        (β * (1 + α_cone) ^ (2 * L - 1) /
          ((L + 1) / (L - 2) -
            (L * (L - 1) * neuralCorrelation H x y ℓ wstar + α₀) *
              (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀))) * T_max) *
        T_max ^ ((L + 1) / (L - 2)) *
        (L * (L - 2) * neuralCorrelation H x y ℓ wstar) ^ ((L + 1) / (L - 2)) := by
      positivity
    linarith only [hinner_nn]
  have hC₁_pos : 0 < C₁ := hC₀_nn.trans_lt hC₀_lt_C₁
  have hdtLm2_pos : 0 < dt ^ (L - 2) := Real.rpow_pos_of_pos ha_pos _
  let u := gfSol H x y ℓ a
  let T_u := gfMaxTime H x y ℓ a
  let s_u : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦ dt⁻¹ • u (s / dt ^ (L - 2))
  have hv_gf := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
  have hz₂_loc := ncfSol_isLocalForwardODESol hH x y ℓ w₁ hTbar_pos.le
    (hmax_z₂ ▸ WithTop.coe_lt_coe.mpr hTbar_lt)
  have hsub_tau : ∀ τ₀ ∈ Icc 0 Tbar, ((τ₀ / dt ^ (L - 2) : ℝ) : WithTop ℝ) < T_u →
      ∀ s ∈ Icc 0 τ₀,
        ‖s_u s - z₂ s‖ < C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1) ∧
          1 - γ < ⟪wstar, ‖s_u s‖⁻¹ • s_u s⟫_ℝ := fun τ₀ hτ₀ hτ₀_max ↦ by
    have hu_loc := gfSol_isLocalForwardODESol hH hℓ x a (div_nonneg hτ₀.1 hdtLm2_pos.le) hτ₀_max
    have hmaps_div : MapsTo (fun s : ℝ ↦ s / dt ^ (L - 2))
        (Icc 0 τ₀) (Icc 0 (τ₀ / dt ^ (L - 2))) := fun s hs ↦
      ⟨div_nonneg hs.1 hdtLm2_pos.le, div_le_div_of_nonneg_right hs.2 hdtLm2_pos.le⟩
    have hsu_cont : ContinuousOn s_u (Icc 0 τ₀) :=
      (hu_loc.continuousOn.comp (continuousOn_id.div_const _) hmaps_div).const_smul dt⁻¹
    have hz₂_cont : ContinuousOn z₂ (Icc 0 τ₀) :=
      hz₂_loc.continuousOn.mono (Icc_subset_Icc_right hτ₀.2)
    have hsu_ne : ∀ s ∈ Icc 0 τ₀, s_u s ≠ 0 := fun s hs ↦ by
      have hs_max : ((s / dt ^ (L - 2) : ℝ) : WithTop ℝ) < T_u :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (div_le_div_of_nonneg_right hs.2 hdtLm2_pos.le))
          hτ₀_max
      exact smul_ne_zero (inv_pos.mpr ha_pos).ne'
        (gfSol_ne_zero hH hℓ x ha_ne (div_nonneg hs.1 hdtLm2_pos.le) hs_max)
    have hus_cont : ContinuousOn (fun s ↦ ‖s_u s‖⁻¹ • s_u s) (Icc 0 τ₀) :=
      (ContinuousOn.inv₀ hsu_cont.norm fun s hs ↦ norm_ne_zero_iff.mpr (hsu_ne s hs)).smul
        hsu_cont
    have hsu_deriv : ∀ s ∈ Ico 0 τ₀,
        HasDerivWithinAt s_u (∇ N (s_u s) - dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s))
          (Ici s) s := fun s hs ↦ by
      have hs_res : s / dt ^ (L - 2) ∈ Ico 0 (τ₀ / dt ^ (L - 2)) :=
        ⟨div_nonneg hs.1 hdtLm2_pos.le, div_lt_div_of_pos_right hs.2 hdtLm2_pos⟩
      have hu_d := hu_loc.hasDerivWithinAt_Ici hs_res
      have hdiv_d : HasDerivWithinAt (fun t : ℝ ↦ t / dt ^ (L - 2))
          (dt ^ (-(L - 2))) (Ici s) s := by
        refine (((hasDerivAt_id' s).div_const (dt ^ (L - 2))).hasDerivWithinAt
          (s := Ici s)).congr_deriv ?_
        rw [one_div, Real.rpow_neg ha_pos.le]
      have hmaps_s : MapsTo (fun t : ℝ ↦ t / dt ^ (L - 2)) (Ici s) (Ici (s / dt ^ (L - 2))) :=
        fun t ht ↦ div_le_div_of_nonneg_right ht hdtLm2_pos.le
      have hcomp := (hu_d.scomp s hdiv_d hmaps_s).const_smul dt⁻¹
      refine hcomp.congr_deriv ?_
      have hscale_c : dt⁻¹ * dt ^ (-(L - 2)) = dt ^ (-(L - 1)) := by
        rw [← Real.rpow_neg_one dt, ← Real.rpow_add ha_pos]; congr 1; ring
      have hus_eq : gfSol H x y ℓ a (s / dt ^ (L - 2)) = dt • s_u s := by
        dsimp [s_u, u]; rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
      have hgrad_eq : ∇ N (u (s / dt ^ (L - 2))) = dt ^ (L - 1) • ∇ N (s_u s) := by
        rw [show u (s / dt ^ (L - 2)) = dt • s_u s from hus_eq,
          euler_gradient_smul hN_hom ha_pos (s_u s)]
      rw [smul_smul, hscale_c, neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual hH x y ℓ _,
        smul_sub, hgrad_eq, smul_smul, ← Real.rpow_add ha_pos,
        show -(L - 1) + (L - 1) = 0 by ring, Real.rpow_zero, one_smul, hus_eq]
    let S : Set ℝ :=
      {s ∈ Icc 0 τ₀ |
        C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1) ≤ ‖s_u s - z₂ s‖ ∨
        ⟪wstar, ‖s_u s‖⁻¹ • s_u s⟫_ℝ ≤ 1 - γ}
    have hS_closed : IsClosed S := by
      have hS1 : IsClosed {s ∈ Icc 0 τ₀ | C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1) ≤ ‖s_u s - z₂ s‖} := by
        have hcont : ContinuousOn (fun s ↦ ‖s_u s - z₂ s‖ - C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1))
            (Icc 0 τ₀) :=
          (hsu_cont.sub hz₂_cont).norm.sub
            (continuousOn_const.mul (hz₂_cont.norm.rpow_const fun s hs ↦
              Or.inl (norm_pos_iff.mpr (ncfSol_ne_zero hH x y ℓ hw₁_ne hs.1
                (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hs.2.trans hτ₀.2))
                  (hmax_z₂ ▸ WithTop.coe_lt_coe.mpr hTbar_lt)))).ne'))
        have heq : {s ∈ Icc 0 τ₀ | C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1) ≤ ‖s_u s - z₂ s‖} =
            Icc 0 τ₀ ∩ (fun s ↦ ‖s_u s - z₂ s‖ - C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1)) ⁻¹' Ici 0 := by
          ext s; simp [sub_nonneg]
        rw [heq]
        exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS2 : IsClosed {s ∈ Icc 0 τ₀ | ⟪wstar, ‖s_u s‖⁻¹ • s_u s⟫_ℝ ≤ 1 - γ} := by
        have heq : {s ∈ Icc 0 τ₀ | ⟪wstar, ‖s_u s‖⁻¹ • s_u s⟫_ℝ ≤ 1 - γ} =
            Icc 0 τ₀ ∩ (fun s ↦ ⟪wstar, ‖s_u s‖⁻¹ • s_u s⟫_ℝ) ⁻¹' Iic (1 - γ) := by
          ext s; simp
        rw [heq]
        exact (continuousOn_const.inner hus_cont).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      have heq : S = {s ∈ Icc 0 τ₀ | C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1) ≤ ‖s_u s - z₂ s‖} ∪
          {s ∈ Icc 0 τ₀ | ⟪wstar, ‖s_u s‖⁻¹ • s_u s⟫_ℝ ≤ 1 - γ} := by
        ext s; simp only [S, mem_union, mem_ofPred_eq]; tauto
      rw [heq]
      exact hS1.union hS2
    have hsu0_eq : s_u 0 = ‖a‖⁻¹ • a := by
      dsimp [s_u, u, dt]; rw [zero_div, gfSol_zero]
    have hs0_le : ‖s_u 0 - z₂ 0‖ ≤ C₀ * dt ^ L := by
      rw [hsu0_eq]; dsimp [z₂, dt]; rw [ncfSol_zero]; exact ha_w₁
    have hz0_norm : ‖z₂ 0‖ = 1 := by dsimp [z₂]; rw [ncfSol_zero, hw₁_norm]
    have h0_diff_lt : ‖s_u 0 - z₂ 0‖ < C₁ * dt ^ L * ‖z₂ 0‖ ^ (L + 1) := by
      rw [hz0_norm, Real.one_rpow, mul_one]
      exact hs0_le.trans_lt (mul_lt_mul_of_pos_right hC₀_lt_C₁ (Real.rpow_pos_of_pos ha_pos L))
    have h0_align : 1 - γ ^ 2 / 4 < ⟪wstar, ‖s_u 0‖⁻¹ • s_u 0⟫_ℝ := by
      have hu0 : ‖s_u 0‖⁻¹ • s_u 0 = ‖a‖⁻¹ • a := by
        rw [hsu0_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
          inv_mul_cancel₀ ha_pos.ne', inv_one, one_smul]
      rwa [hu0]
    have h0_not_mem : (0 : ℝ) ∉ S := by
      intro h0
      rcases h0.2 with h01 | h02
      · linarith only [h01, h0_diff_lt]
      · have h1 : γ ^ 2 / 4 < γ := by nlinarith only [hγ, hγ_half]
        linarith
    have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨s', hs'⟩ := nonempty_iff_ne_empty.mpr hne
      let τstar := sInf S
      have hmem : τstar ∈ S := hS_closed.csInf_mem ⟨s', hs'⟩ ⟨0, fun _ h ↦ h.1.1⟩
      have hτstar_pos : 0 < τstar := by
        rcases eq_or_lt_of_le hmem.1.1 with h0 | hpos
        · exact absurd (h0 ▸ hmem) h0_not_mem
        · exact hpos
      have hτstar_le_Tbar : τstar ≤ Tbar := hmem.1.2.trans hτ₀.2
      have hτstar_lt_T : τstar < T := hτstar_le_Tbar.trans_lt hTbar_lt
      have hstrict : ∀ s ∈ Ico 0 τstar,
          ‖s_u s - z₂ s‖ < C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1) ∧
            1 - γ < ⟪wstar, ‖s_u s‖⁻¹ • s_u s⟫_ℝ := fun s hs ↦ by
        by_contra hnot
        have hsS : s ∈ S := by
          refine ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, ?_⟩
          by_contra hnone; push Not at hnone; exact hnot hnone
        exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hsS)
      have hsub_icc : Icc 0 τstar ⊆ Icc 0 τ₀ := Icc_subset_Icc_right hmem.1.2
      have hdiff_clo : ∀ s ∈ Icc 0 τstar,
          ‖s_u s - z₂ s‖ ≤ C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1) :=
        le_of_continuousOn_Ico_stage2 hτstar_pos.le ((hsu_cont.sub hz₂_cont).norm.mono hsub_icc)
          (continuousOn_const.mul ((hz₂_cont.mono hsub_icc).norm.rpow_const fun s hs ↦
            Or.inl (norm_pos_iff.mpr (ncfSol_ne_zero hH x y ℓ hw₁_ne hs.1
              (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hs.2.trans hτstar_le_Tbar))
                (hmax_z₂ ▸ WithTop.coe_lt_coe.mpr hTbar_lt)))).ne'))
          h0_diff_lt.le
          (fun s hs ↦ (hstrict s hs).1.le)
      have hcone_clo : ∀ s ∈ Icc 0 τstar, 1 - γ ≤ ⟪wstar, ‖s_u s‖⁻¹ • s_u s⟫_ℝ :=
        le_of_continuousOn_Ico_stage2 hτstar_pos.le continuousOn_const
          (continuousOn_const.inner (hus_cont.mono hsub_icc))
          (by nlinarith only [h0_align, hγ, hγ_half]) (fun s hs ↦ (hstrict s hs).2.le)
      have hnorm_su_bd : ∀ s ∈ Icc 0 τstar, ‖s_u s‖ ≤ (1 + α_cone) * ‖z₂ s‖ := fun s hs ↦ by
        have hz₂_le_Tbar : ‖z₂ s‖ ≤ ‖z₂ Tbar‖ := by
          rcases eq_or_lt_of_le (hs.2.trans hτstar_le_Tbar) with h_eq | h_lt
          · rw [h_eq]
          · exact (hz₂_mono ⟨hs.1, (hs.2.trans_lt hτstar_lt_T)⟩ hTbar_ico h_lt).le
        have hcoef_le : C₁ * dt ^ L * ‖z₂ s‖ ^ L ≤ α_cone := by
          have hz_pow : ‖z₂ s‖ ^ L ≤ ‖z₂ Tbar‖ ^ L :=
            Real.rpow_le_rpow (norm_nonneg _) hz₂_le_Tbar hL_pos.le
          have hzt_pow : ‖z₂ Tbar‖ ^ L ≤ dt ^ (-(L * η_exp / (L - 2))) :=
            hz₂_Tbar_pow_le L hL_pos.le
          have hdt_pow_eq : dt ^ L * dt ^ (-(L * η_exp / (L - 2))) =
              dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
            rw [← Real.rpow_add ha_pos]
            congr 1
            have hden : 2 * L ^ 2 * N wstar + Δ ≠ 0 := by positivity
            dsimp only [η_exp, N] at hden ⊢
            field_simp [hLm2_pos.ne', hden]; ring
          have hdt_max_pow : dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) ≤
              dt_max ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) :=
            Real.rpow_le_rpow ha_pos.le ha_le (by positivity)
          calc C₁ * dt ^ L * ‖z₂ s‖ ^ L
              ≤ C₁ * dt ^ L * ‖z₂ Tbar‖ ^ L := by gcongr
            _ ≤ C₁ * dt ^ L * dt ^ (-(L * η_exp / (L - 2))) := by gcongr
            _ = C₁ * (dt ^ L * dt ^ (-(L * η_exp / (L - 2)))) := by ring
            _ = C₁ * dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by rw [hdt_pow_eq]
            _ ≤ C₁ * dt_max ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by gcongr
            _ ≤ α_cone := hdt_small_cone
        have hdiff_s : ‖s_u s - z₂ s‖ ≤ α_cone * ‖z₂ s‖ := by
          have hpow1 : ‖z₂ s‖ ^ (L + 1) = ‖z₂ s‖ ^ L * ‖z₂ s‖ := by
            rw [Real.rpow_add (norm_pos_iff.mpr (ncfSol_ne_zero hH x y ℓ hw₁_ne hs.1
              (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hs.2.trans hτstar_le_Tbar))
                (hmax_z₂ ▸ WithTop.coe_lt_coe.mpr hTbar_lt)))), Real.rpow_one]
          calc ‖s_u s - z₂ s‖ ≤ C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1) := hdiff_clo s hs
            _ = (C₁ * dt ^ L * ‖z₂ s‖ ^ L) * ‖z₂ s‖ := by rw [hpow1]; ring
            _ ≤ α_cone * ‖z₂ s‖ := mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)
        have h1 : ‖s_u s‖ ≤ ‖s_u s - z₂ s‖ + ‖z₂ s‖ := by
          simpa only [sub_add_cancel] using norm_add_le (s_u s - z₂ s) (z₂ s)
        linarith only [hdiff_s, h1]
      have halign_contradict : 1 - γ / 2 < ⟪wstar, ‖s_u τstar‖⁻¹ • s_u τstar⟫_ℝ :=
        deepHomog_stage2_align_exit hH hL x hwstar hΔ hNpos hγ hγ_half hα_pos hβ hT_pos hT_up
          hTbar_lt hτstar_pos hτstar_le_Tbar ha_pos ha_le rfl h1mT_bar
          (fun s hs ↦ hsu_ne s (hsub_icc hs)) (hus_cont.mono hsub_icc)
          (fun s hs ↦ hsu_deriv s ⟨hs.1, hs.2.trans_le hmem.1.2⟩) hcone_clo hnorm_su_bd
          hz₂_norm_le hcone_align hβ_bd hdt_small_align h0_align
      have hz₂_deriv_tau : ∀ s ∈ Ico 0 τstar, HasDerivWithinAt z₂ (∇ N (z₂ s)) (Ici s) s :=
        fun s hs ↦ hz₂_loc.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le hτstar_le_Tbar⟩
      have hz₂_cone : ∀ s ∈ Ico 0 T, (1 - γ_hess) * ‖z₂ s‖ ≤ ⟪z₂ s, wstar⟫_ℝ := fun s hs ↦ by
        have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₁ :=
          hmax_z₂ ▸ WithTop.coe_lt_coe.mpr hs.2
        have hinv := ncf_unit_cone_invariant_on hH x y ℓ hΔ hcone_align hw₁_norm hw₁_cone
          hs.1 hs_max s ⟨hs.1, le_rfl⟩
        have hz_pos : 0 < ‖z₂ s‖ := norm_pos_iff.mpr (ncfSol_ne_zero hH x y ℓ hw₁_ne hs.1 hs_max)
        have h1 : 1 - γ_hess ≤ ⟪wstar, ‖z₂ s‖⁻¹ • z₂ s⟫_ℝ := by linarith only [hinv, hγ_hess]
        rw [real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ hz_pos, real_inner_comm] at h1
        exact h1
      have hdiff_contradict :
          ‖s_u τstar - z₂ τstar‖ < C₁ * dt ^ L * ‖z₂ τstar‖ ^ (L + 1) :=
        deepHomog_stage2_diff_exit hL x hNpos hγ_hess hα_pos hα₀ hN₀_pos hβ hT_pos
          hT_up hT_max hTbar_lt hτstar_pos hτstar_le_Tbar ha_pos hC₀_nn hμ_lt hC₁_eq
          (fun s hs ↦ hsu_ne s (hsub_icc hs))
          (fun s hs ↦ ncfSol_ne_zero hH x y ℓ hw₁_ne hs.1 (hmax_z₂ ▸ WithTop.coe_lt_coe.mpr hs.2))
          (hsu_cont.mono hsub_icc) (hz₂_cont.mono hsub_icc)
          (fun s hs ↦ hsu_deriv s ⟨hs.1, hs.2.trans_le hmem.1.2⟩) hz₂_deriv_tau
          hs0_le hcone_clo hnorm_su_bd hz₂_norm_le hz₂_norm_eq hz₂_norm_low hz₂_cone
          hg_anti hg0_pow hhess hβ_bd
      rcases hmem.2 with h1 | h2
      · linarith only [h1, hdiff_contradict]
      · have h1 : γ / 2 < γ := half_lt_self hγ
        linarith only [h2, halign_contradict, h1]
    intro s hs
    have hnot : s ∉ S := by rw [hS_empty]; exact notMem_empty s
    simp only [S, mem_ofPred_eq, not_and, not_or, not_le] at hnot
    exact hnot hs
  have hTbar_lt_gf : ((Tbar / dt ^ (L - 2) : ℝ) : WithTop ℝ) < T_u := by
    by_contra hle
    cases hTu : T_u with
    | top => exact hle (hTu ▸ WithTop.coe_lt_top _)
    | coe Tm =>
      rw [hTu, WithTop.coe_lt_coe, not_lt] at hle
      obtain ⟨hTm_pos, _, _, hblow⟩ := maximalForwardSol_isIco hv_gf a hTu
      let R_end : ℝ := (1 + α_cone) * ‖z₂ Tbar‖
      have hnot : ∀ t ∈ Ioo 0 Tm, ‖u t‖ ≤ R_end * dt := fun t ht ↦ by
        let s := t * dt ^ (L - 2)
        have hs_nn : 0 ≤ s := mul_nonneg ht.1.le hdtLm2_pos.le
        have hs_le : s ≤ Tbar := by
          calc s = t * dt ^ (L - 2) := rfl
            _ ≤ (Tbar / dt ^ (L - 2)) * dt ^ (L - 2) :=
                mul_le_mul_of_nonneg_right (ht.2.le.trans hle) hdtLm2_pos.le
            _ = Tbar := div_mul_cancel₀ Tbar hdtLm2_pos.ne'
        have hs_div : s / dt ^ (L - 2) = t := mul_div_cancel_right₀ t hdtLm2_pos.ne'
        have hs_lt : ((s / dt ^ (L - 2) : ℝ) : WithTop ℝ) < T_u := by
          rw [hs_div, hTu, WithTop.coe_lt_coe]; exact ht.2
        have hdiff := (hsub_tau s ⟨hs_nn, hs_le⟩ hs_lt s ⟨hs_nn, le_rfl⟩).1
        have hsu_le : ‖s_u s‖ ≤ R_end := by
          have hz_pow : ‖z₂ s‖ ^ L ≤ ‖z₂ Tbar‖ ^ L :=
            Real.rpow_le_rpow (norm_nonneg _)
              (hz₂_mono.monotoneOn ⟨hs_nn, hs_le.trans_lt hTbar_lt⟩ hTbar_ico hs_le) hL_pos.le
          have hzt_pow : ‖z₂ Tbar‖ ^ L ≤ dt ^ (-(L * η_exp / (L - 2))) :=
            hz₂_Tbar_pow_le L hL_pos.le
          have hdt_pow_eq : dt ^ L * dt ^ (-(L * η_exp / (L - 2))) =
              dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
            rw [← Real.rpow_add ha_pos]
            congr 1
            have hden : 2 * L ^ 2 * N wstar + Δ ≠ 0 := by positivity
            dsimp only [η_exp, N] at hden ⊢
            field_simp [hLm2_pos.ne', hden]; ring
          have hdt_max_pow : dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) ≤
              dt_max ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) :=
            Real.rpow_le_rpow ha_pos.le ha_le (by positivity)
          have hcoef_le : C₁ * dt ^ L * ‖z₂ s‖ ^ L ≤ α_cone := by
            calc C₁ * dt ^ L * ‖z₂ s‖ ^ L
                ≤ C₁ * dt ^ L * ‖z₂ Tbar‖ ^ L := by gcongr
              _ ≤ C₁ * dt ^ L * dt ^ (-(L * η_exp / (L - 2))) := by gcongr
              _ = C₁ * (dt ^ L * dt ^ (-(L * η_exp / (L - 2)))) := by ring
              _ = C₁ * dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by rw [hdt_pow_eq]
              _ ≤ C₁ * dt_max ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by gcongr
              _ ≤ α_cone := hdt_small_cone
          have hz_pos_s : 0 < ‖z₂ s‖ := norm_pos_iff.mpr (ncfSol_ne_zero hH x y ℓ hw₁_ne hs_nn
            (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs_le)
              (hmax_z₂ ▸ WithTop.coe_lt_coe.mpr hTbar_lt)))
          have hpow1 : ‖z₂ s‖ ^ (L + 1) = ‖z₂ s‖ ^ L * ‖z₂ s‖ := by
            rw [Real.rpow_add hz_pos_s, Real.rpow_one]
          have hsu_sub : ‖s_u s - z₂ s‖ ≤ α_cone * ‖z₂ s‖ := by
            calc ‖s_u s - z₂ s‖ ≤ C₁ * dt ^ L * ‖z₂ s‖ ^ (L + 1) := hdiff.le
              _ = (C₁ * dt ^ L * ‖z₂ s‖ ^ L) * ‖z₂ s‖ := by rw [hpow1]; ring
              _ ≤ α_cone * ‖z₂ s‖ := mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)
          calc ‖s_u s‖ = ‖(s_u s - z₂ s) + z₂ s‖ := by rw [sub_add_cancel]
            _ ≤ ‖s_u s - z₂ s‖ + ‖z₂ s‖ := norm_add_le _ _
            _ ≤ α_cone * ‖z₂ s‖ + ‖z₂ s‖ := add_le_add hsu_sub le_rfl
            _ = (1 + α_cone) * ‖z₂ s‖ := by ring
            _ ≤ (1 + α_cone) * ‖z₂ Tbar‖ := mul_le_mul_of_nonneg_left
                (hz₂_mono.monotoneOn ⟨hs_nn, hs_le.trans_lt hTbar_lt⟩ hTbar_ico hs_le)
                (by positivity)
        have hu_eq : u t = dt • s_u s := by
          dsimp [s_u]; rw [hs_div, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
        rw [hu_eq, norm_smul, Real.norm_of_nonneg ha_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hsu_le ha_pos.le
      have hmem : ∀ᶠ t in 𝓝[<] Tm, ‖u t‖ ≤ R_end * dt :=
        mem_of_superset (Ioo_mem_nhdsLT hTm_pos) hnot
      obtain ⟨t, ht1, ht2⟩ :=
        (hmem.and (hblow.eventually (eventually_gt_atTop (R_end * dt)))).exists
      have ht1' :
          ‖maximalForwardSol (fun w ↦ -trainingLossGrad H x y ℓ w) a t‖ ≤ R_end * dt := ht1
      exact absurd ht2 ht1'.not_gt
  have hsu_Tbar := (hsub_tau Tbar ⟨hTbar_pos.le, le_rfl⟩ hTbar_lt_gf Tbar
    ⟨hTbar_pos.le, le_rfl⟩).1
  have hden_eq : 2 * L ^ 2 * N wstar + Δ ≠ 0 := by positivity
  have hpow_z_norm : dt * ‖z₂ Tbar‖ = bval * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ)) := by
    have hpow_div : (T - Tbar) ^ (1 / (L - 2)) =
        T ^ (1 / (L - 2)) * dt ^ (η_exp / (L - 2)) := by
      rw [hT_sub_bar, Real.mul_rpow hT_pos.le hdtη_pos.le, ← Real.rpow_mul ha_pos.le]
      congr 2; ring
    have hexp_norm : 1 - η_exp / (L - 2) = Δ / (2 * L ^ 2 * N wstar + Δ) := by
      dsimp only [η_exp, N] at hden_eq ⊢; field_simp [hLm2_pos.ne', hden_eq]; ring
    have hdt_comb : dt * (dt ^ (η_exp / (L - 2)))⁻¹ =
        dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ)) := by
      rw [← Real.rpow_neg ha_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one dt]
      rw [← Real.rpow_add ha_pos, ← hexp_norm]; congr 1
    rw [hz₂_norm_eq Tbar hTbar_ico, hpow_div]
    calc dt * (‖g Tbar‖ / (T ^ (1 / (L - 2)) * dt ^ (η_exp / (L - 2))))
        = (‖g Tbar‖ / T ^ (1 / (L - 2))) * (dt * (dt ^ (η_exp / (L - 2)))⁻¹) := by ring
      _ = bval * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ)) := by rw [hdt_comb]
  have hterm1 : ‖u (Tbar / dt ^ (L - 2)) - dt • z₂ Tbar‖ ≤
      C₁ * dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
    have heq_u : u (Tbar / dt ^ (L - 2)) - dt • z₂ Tbar = dt • (s_u Tbar - z₂ Tbar) := by
      dsimp [s_u]; rw [smul_sub, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
    have hz_L1 : ‖z₂ Tbar‖ ^ (L + 1) ≤ dt ^ (-((L + 1) * η_exp / (L - 2))) :=
      hz₂_Tbar_pow_le (L + 1) (by positivity)
    have hdt_pow_eq : dt * (dt ^ L * dt ^ (-((L + 1) * η_exp / (L - 2)))) =
        dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one dt]
      rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
      congr 1; dsimp only [η_exp, N] at hden_eq ⊢; field_simp [hLm2_pos.ne', hden_eq]; ring
    rw [heq_u, norm_smul, Real.norm_of_nonneg ha_pos.le]
    calc dt * ‖s_u Tbar - z₂ Tbar‖
        ≤ dt * (C₁ * dt ^ L * ‖z₂ Tbar‖ ^ (L + 1)) :=
          mul_le_mul_of_nonneg_left hsu_Tbar.le ha_pos.le
      _ ≤ dt * (C₁ * dt ^ L * dt ^ (-((L + 1) * η_exp / (L - 2)))) := by gcongr
      _ = C₁ * (dt * (dt ^ L * dt ^ (-((L + 1) * η_exp / (L - 2))))) := by ring
      _ = C₁ * dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by rw [hdt_pow_eq]
  have hterm2 : ‖dt • z₂ Tbar - (bval * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ))) • wstar‖ ≤
      Real.sqrt (2 * γ_rate) * dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
    have hz_ne : z₂ Tbar ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₁_ne hTbar_pos.le
      (hmax_z₂ ▸ WithTop.coe_lt_coe.mpr hTbar_lt)
    have hz_pos : 0 < ‖z₂ Tbar‖ := norm_pos_iff.mpr hz_ne
    have hunit : ‖‖z₂ Tbar‖⁻¹ • z₂ Tbar‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
    have hdiff_sq : ‖‖z₂ Tbar‖⁻¹ • z₂ Tbar - wstar‖ ^ 2 ≤
        2 * γ_rate * dt ^ (2 * L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
      have hid := one_sub_inner_unit_eq hunit hwstar
      have hdiv : ⟪wstar, z₂ Tbar⟫_ℝ / ‖z₂ Tbar‖ = ⟪‖z₂ Tbar‖⁻¹ • z₂ Tbar, wstar⟫_ℝ := by
        rw [real_inner_comm, real_inner_smul_left, inv_mul_eq_div]
      rw [← hdiv] at hid
      have hpow_r : (1 - Tbar / T) ^ (Δ / (L * (L - 2) * N wstar)) =
          dt ^ (2 * L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
        rw [h1mT_bar, ← Real.rpow_mul ha_pos.le]
        congr 1
        dsimp only [η_exp, N] at hden_eq ⊢
        field_simp [hL_pos.ne', hLm2_pos.ne', hNpos.ne', hden_eq]
      have h1 := hz₂_align Tbar hTbar_ico
      rw [hpow_r] at h1
      linarith only [hid, h1]
    have hdiff_dir : ‖‖z₂ Tbar‖⁻¹ • z₂ Tbar - wstar‖ ≤
        Real.sqrt (2 * γ_rate) * dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
      have hrhs_sq : (Real.sqrt (2 * γ_rate) * dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ))) ^ 2 =
          2 * γ_rate * dt ^ (2 * L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
        rw [mul_pow, Real.sq_sqrt (by linarith only [hγ, hγ_rate]), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul ha_pos.le]
        congr 2; ring
      have hnn : 0 ≤ Real.sqrt (2 * γ_rate) * dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ha_pos.le _)
      by_contra hlt; push Not at hlt
      have hsq := pow_lt_pow_left₀ hlt hnn two_ne_zero
      linarith only [hdiff_sq, hrhs_sq, hsq]
    have heq_s : dt • z₂ Tbar - (bval * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ))) • wstar =
        (dt * ‖z₂ Tbar‖) • (‖z₂ Tbar‖⁻¹ • z₂ Tbar - wstar) := by
      rw [hpow_z_norm, smul_sub, smul_smul, ← hpow_z_norm, mul_assoc,
        mul_inv_cancel₀ hz_pos.ne', mul_one]
    have hpow_add : dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ)) *
        dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) =
        dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
      rw [← Real.rpow_add ha_pos]; congr 1; ring
    rw [heq_s, norm_smul, Real.norm_of_nonneg (mul_nonneg ha_pos.le hz_pos.le), hpow_z_norm]
    calc bval * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ)) * ‖‖z₂ Tbar‖⁻¹ • z₂ Tbar - wstar‖
        ≤ 1 * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ)) *
            (Real.sqrt (2 * γ_rate) * dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hb_le1 (Real.rpow_nonneg ha_pos.le _))
            hdiff_dir (norm_nonneg _) (by positivity)
      _ = Real.sqrt (2 * γ_rate) *
            (dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ)) *
              dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ))) := by ring
      _ = Real.sqrt (2 * γ_rate) * dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
          rw [hpow_add]
  refine ⟨hTbar_pos, hTbar_lt, hb_pos, hb_pow_mem, ⟨hb_low, hb_le1⟩, hTbar_lt_gf, ?_⟩
  calc ‖u (Tbar / dt ^ (L - 2)) - (bval * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ))) • wstar‖
      ≤ ‖u (Tbar / dt ^ (L - 2)) - dt • z₂ Tbar‖ +
          ‖dt • z₂ Tbar - (bval * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ))) • wstar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₁ * dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) +
          Real.sqrt (2 * γ_rate) * dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) :=
        add_le_add hterm1 hterm2
    _ = (C₁ + Real.sqrt (2 * γ_rate)) * dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by ring

end DeepHomogStage2

end Papers.arxiv_2502_15952
