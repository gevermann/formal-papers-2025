module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.GeneralShooting

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse Core Radius `shootCoreRadius`, Ratio `η(R)`, and Auxiliary Lemma 4.1

Formalizes `shootCoreRadius`, `shootEta`, `shootScaledProfile`, lower bound
`(1/6) R² f(σ̂)(1-η)²(1+2η)`, `tendsto_shootEta_atTop`, and Lemma 4.1
with `(4.6)`–`(4.9)` for `arXiv:2501.04212v1` (Wu–Xu–Zhuang).

## Source correspondence

- `main.tex`, Sections 2 (`(2.7)`) and 4
  (`(4.3)`, `(4.6)`–`(4.9)`).

## Formalization Notes

- Lemma 4.1 (`\label{lem4.1}`, `main.tex:1594, 1602–1603`) quantifies over `ρ ≥ 0` and
  `0 ≤ K < (1 / 3) f(σ̂)` and claims in `(ii)` that `σ(r, ρ, K)` is strictly increasing in `K`
  and `R(ρ, K)` is strictly decreasing in `K`. At `ρ = 0`, `(4.3)` enforces `σ'(0) = K · 0 = 0`
  independently of `K`, so both `auxProfile ... 0 K` and `auxRadius ... 0 K = R_c` are constant
  in `K` (`errata_lem4_1_ii_disproof`, `errata_lem4_1_ii_counterexample`). Both strict
  monotonicities in `(ii)` hold for all `ρ > 0` (`lem4_1_ii`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal Interval

namespace Papers.arxiv_2501_04212

private lemma integral_sq_mul_const (a b c : ℝ) :
    ∫ s in a..b, s ^ 2 * c = (b ^ 3 - a ^ 3) / 3 * c := by
  rw [intervalIntegral.integral_mul_const, integral_pow]; ring

private lemma continuousOn_sq_mul_f {f v : ℝ → ℝ} {σ₀ a b : ℝ} (hf : IsConsumptionRate f σ₀)
    (hv : ContinuousOn v (Icc a b)) (hge : ∀ s ∈ Icc a b, σ₀ ≤ v s) :
    ContinuousOn (fun s ↦ s ^ 2 * f (v s)) (Icc a b) :=
  (continuousOn_pow 2).mul (hf.contDiffOn.continuousOn.comp hv hge)

private lemma continuousOn_shellIVP_Icc {f : ℝ → ℝ} {σ₀ σHat ρ S T : ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ : 0 ≤ ρ) :
    ContinuousOn (shellIVP f σ₀ σHat ρ S) (Icc ρ T) :=
  (contDiffOn_shellIVP_Ici hf σHat hρ S).continuousOn.mono Icc_subset_Ici_self

private lemma intervalIntegrable_sq_mul_const (a b c : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * c) volume a b :=
  ((continuous_pow 2).mul continuous_const).intervalIntegrable a b

/-! ### 1. General Inverse Core Radius, Ratio `η(R)`, and Lower Bound -/

/-- Inverse core radius `ρ(R)` associated to a flux function `S_fn`. -/
noncomputable def shootCoreRadius (f : ℝ → ℝ) (σ₀ σHat σBar : ℝ) (S_fn : ℝ → ℝ) (R : ℝ) : ℝ :=
  sInf {ρ ∈ Ici (0 : ℝ) | R ≤ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)}

/-- Definitional unfolding of `shootCoreRadius`. -/
theorem shootCoreRadius_def (f : ℝ → ℝ) (σ₀ σHat σBar : ℝ) (S_fn : ℝ → ℝ) (R : ℝ) :
    shootCoreRadius f σ₀ σHat σBar S_fn R =
      sInf {ρ ∈ Ici (0 : ℝ) | R ≤ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)} := by rfl

/-- Core-to-outer radius ratio `η(R) = ρ(R) / R` for a flux function `S_fn`. -/
noncomputable def shootEta (f : ℝ → ℝ) (σ₀ σHat σBar : ℝ) (S_fn : ℝ → ℝ) (R : ℝ) : ℝ :=
  shootCoreRadius f σ₀ σHat σBar S_fn R / R

/-- Definitional unfolding of `shootEta`. -/
theorem shootEta_def (f : ℝ → ℝ) (σ₀ σHat σBar : ℝ) (S_fn : ℝ → ℝ) (R : ℝ) :
    shootEta f σ₀ σHat σBar S_fn R = shootCoreRadius f σ₀ σHat σBar S_fn R / R := by rfl

/-- Rescaled proliferating profile `u(s, R) = v(s R, ρ(R), S_fn(ρ(R)))`. -/
noncomputable def shootScaledProfile
    (f : ℝ → ℝ) (σ₀ σHat σBar : ℝ) (S_fn : ℝ → ℝ) (R s : ℝ) : ℝ :=
  shellIVP f σ₀ σHat (shootCoreRadius f σ₀ σHat σBar S_fn R)
    (S_fn (shootCoreRadius f σ₀ σHat σBar S_fn R)) (s * R)

/-- Definitional unfolding of `shootScaledProfile`. -/
theorem shootScaledProfile_def (f : ℝ → ℝ) (σ₀ σHat σBar : ℝ) (S_fn : ℝ → ℝ) (R s : ℝ) :
    shootScaledProfile f σ₀ σHat σBar S_fn R s =
      shellIVP f σ₀ σHat (shootCoreRadius f σ₀ σHat σBar S_fn R)
        (S_fn (shootCoreRadius f σ₀ σHat σBar S_fn R)) (s * R) := by rfl

/-- Continuity of `ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)` on `[0, +∞)`. -/
theorem continuousOn_shootRadius_Ici {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ ρ ≥ 0, 0 ≤ S_fn ρ) (hS_cont : ContinuousOn S_fn (Ici 0)) :
    ContinuousOn (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (Ici 0) := by
  intro ρ hρ; rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [ContinuousWithinAt, shootRadius_zero, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have h_lim : Tendsto (fun τ ↦ τ * S_fn τ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul
        ((hS_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self))
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_shootRadius_zero hf h0Hat
      hHatBar (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ hS_nn τ (le_of_lt hτ))
      h_lim) ε hε
    refine ⟨δ, hδ, fun τ hτ hdist ↦ ?_⟩; rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · simp [shootRadius_zero, hε]
    · exact hball hτ_pos hdist
  · exact ((ContinuousWithinAt.comp (g := fun p : ℝ × ℝ ↦ shootRadius f σ₀ σHat σBar p.1 p.2)
      (f := fun τ ↦ (τ, S_fn τ))
      (continuousOn_shootRadius hf h0Hat hHatBar (ρ, S_fn ρ) ⟨hρ_pos, hS_nn ρ hρ_pos.le⟩)
      (continuousWithinAt_id.prodMk ((hS_cont ρ hρ_pos.le).mono Ioi_subset_Ici_self))
      fun τ (hτ : 0 < τ) ↦ ⟨hτ, hS_nn τ hτ.le⟩).continuousAt
      (isOpen_Ioi.mem_nhds hρ_pos)).continuousWithinAt

theorem shootCoreRadius_at_criticalRadius {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ} {S_fn : ℝ → ℝ} :
    shootCoreRadius f σ₀ σHat σBar S_fn (criticalRadius f σ₀ σHat σBar) = 0 := by
  rw [shootCoreRadius_def]
  exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨self_mem_Ici, by rw [shootRadius_zero]⟩)
    (le_csInf ⟨0, self_mem_Ici, by rw [shootRadius_zero]⟩ fun _ h ↦ h.1)

theorem shootRadius_shootCoreRadius {f : ℝ → ℝ} {σ₀ σHat σBar R : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ ρ ≥ 0, 0 ≤ S_fn ρ) (hS_cont : ContinuousOn S_fn (Ici 0))
    (hR_mono : StrictMonoOn (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (Ici 0))
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) :
    let ρ := shootCoreRadius f σ₀ σHat σBar S_fn R
    0 ≤ ρ ∧ shootRadius f σ₀ σHat σBar ρ (S_fn ρ) = R := by
  set ΦR : ℝ → ℝ := fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)
  have hmem : R ∈ Icc (ΦR 0) (ΦR (max R 0)) :=
    ⟨by simpa [ΦR, shootRadius_zero] using hR, (le_max_left R 0).trans
      (shootRadius_gt_rho hf h0Hat hHatBar (le_max_right R 0) (hS_nn _ (le_max_right R 0))).le⟩
  obtain ⟨ρ₀, hρ₀, hΦρ₀⟩ := intermediate_value_Icc (le_max_right R 0)
    ((continuousOn_shootRadius_Ici hf h0Hat hHatBar hS_nn hS_cont).mono Icc_subset_Ici_self) hmem
  have hs_eq : shootCoreRadius f σ₀ σHat σBar S_fn R = ρ₀ := by
    rw [shootCoreRadius_def]; refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hρ₀.1, hΦρ₀.ge⟩)
      (le_csInf ⟨ρ₀, hρ₀.1, hΦρ₀.ge⟩ fun τ hτ ↦ ?_)
    by_contra hlt; push Not at hlt; linarith [hR_mono hτ.1 hρ₀.1 hlt, hτ.2]
  exact ⟨hs_eq ▸ hρ₀.1, hs_eq ▸ hΦρ₀⟩

theorem shootCoreRadius_shootRadius {f : ℝ → ℝ} {σ₀ σHat σBar ρ : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ τ ≥ 0, 0 ≤ S_fn τ) (hS_cont : ContinuousOn S_fn (Ici 0))
    (hR_mono : StrictMonoOn (fun τ ↦ shootRadius f σ₀ σHat σBar τ (S_fn τ)) (Ici 0))
    (hρ : 0 ≤ ρ) :
    shootCoreRadius f σ₀ σHat σBar S_fn (shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) = ρ := by
  have hR_ge : criticalRadius f σ₀ σHat σBar ≤ shootRadius f σ₀ σHat σBar ρ (S_fn ρ) := by
    simpa [shootRadius_zero] using hR_mono.monotoneOn self_mem_Ici hρ hρ
  obtain ⟨h0, heq⟩ := shootRadius_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hR_mono hR_ge
  exact hR_mono.injOn h0 hρ heq

theorem shootCoreRadius_pos_of_gt {f : ℝ → ℝ} {σ₀ σHat σBar R : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ ρ ≥ 0, 0 ≤ S_fn ρ) (hS_cont : ContinuousOn S_fn (Ici 0))
    (hR_mono : StrictMonoOn (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (Ici 0))
    (hR : criticalRadius f σ₀ σHat σBar < R) : 0 < shootCoreRadius f σ₀ σHat σBar S_fn R := by
  obtain ⟨h0, heq⟩ := shootRadius_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hR_mono hR.le
  refine lt_of_le_of_ne h0 fun hzero ↦ ?_; rw [← hzero, shootRadius_zero] at heq; linarith

theorem shootCoreRadius_lt_self {f : ℝ → ℝ} {σ₀ σHat σBar R : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ ρ ≥ 0, 0 ≤ S_fn ρ) (hS_cont : ContinuousOn S_fn (Ici 0))
    (hR_mono : StrictMonoOn (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (Ici 0))
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) : shootCoreRadius f σ₀ σHat σBar S_fn R < R := by
  obtain ⟨h0, heq⟩ := shootRadius_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hR_mono hR
  simpa [heq] using shootRadius_gt_rho hf h0Hat hHatBar h0 (hS_nn _ h0)

theorem strictMonoOn_shootCoreRadius {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ ρ ≥ 0, 0 ≤ S_fn ρ) (hS_cont : ContinuousOn S_fn (Ici 0))
    (hR_mono : StrictMonoOn (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (Ici 0)) :
    StrictMonoOn (shootCoreRadius f σ₀ σHat σBar S_fn) (Ici (criticalRadius f σ₀ σHat σBar)) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  obtain ⟨h1_0, _⟩ := shootRadius_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hR_mono hR₁
  obtain ⟨h2_0, _⟩ := shootRadius_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hR_mono hR₂
  by_contra hle; push Not at hle; linarith [hR_mono.monotoneOn h2_0 h1_0 hle]

theorem continuousOn_shootCoreRadius {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ ρ ≥ 0, 0 ≤ S_fn ρ) (hS_cont : ContinuousOn S_fn (Ici 0))
    (hR_mono : StrictMonoOn (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (Ici 0)) :
    ContinuousOn (shootCoreRadius f σ₀ σHat σBar S_fn) (Ici (criticalRadius f σ₀ σHat σBar)) := by
  set Rc := criticalRadius f σ₀ σHat σBar; set ρ_fn := shootCoreRadius f σ₀ σHat σBar S_fn
  set ΦR : ℝ → ℝ := fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)
  have hmono := strictMonoOn_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hR_mono
  have hΦ_ge : ∀ ρ ≥ 0, Rc ≤ ΦR ρ := fun ρ hρ ↦ by
    simpa [ΦR, shootRadius_zero] using hR_mono.monotoneOn self_mem_Ici hρ hρ
  have h_inv : ∀ ρ ≥ 0, ρ_fn (ΦR ρ) = ρ :=
    fun ρ hρ ↦ shootCoreRadius_shootRadius hf h0Hat hHatBar hS_nn hS_cont hR_mono hρ
  intro R hR
  have h_right : ContinuousWithinAt ρ_fn (Ici R) R := by
    refine (hmono.mono fun x hx ↦ hR.trans hx).continuousWithinAt_right_of_exists_between
      self_mem_nhdsWithin fun b hb ↦ ?_
    obtain ⟨hρ₀_nn, hρ₀_eq⟩ :=
      shootRadius_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hR_mono hR
    set ρ₁ := min (ρ_fn R + 1) ((ρ_fn R + b) / 2)
    have hρ₁_gt : ρ_fn R < ρ₁ := lt_min (by linarith) (by linarith)
    have hρ₁0 : 0 ≤ ρ₁ := hρ₀_nn.trans hρ₁_gt.le
    refine ⟨ΦR ρ₁, ((show ΦR (ρ_fn R) = R from hρ₀_eq) ▸ hR_mono hρ₀_nn hρ₁0 hρ₁_gt).le,
      by change ρ_fn R < ρ_fn (ΦR ρ₁); rw [h_inv ρ₁ hρ₁0]; exact hρ₁_gt,
      by change ρ_fn (ΦR ρ₁) ≤ b; rw [h_inv ρ₁ hρ₁0]; exact min_le_of_right_le (by linarith)⟩
  rcases eq_or_lt_of_le hR with rfl | hR_gt
  · exact h_right
  · have hρ₀ := shootCoreRadius_pos_of_gt hf h0Hat hHatBar hS_nn hS_cont hR_mono hR_gt
    have hR_eq := (shootRadius_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hR_mono hR_gt.le).2
    have h_left : ContinuousWithinAt ρ_fn (Iic R) R := by
      refine (hmono.mono fun (x : ℝ) (hx : x ∈ Icc Rc R) ↦ hx.1
        ).continuousWithinAt_left_of_exists_between (Icc_mem_nhdsLE hR_gt) fun b hb ↦ ?_
      set ρ₁ := max 0 (max b (ρ_fn R / 2)); have hρ₁0 : 0 ≤ ρ₁ := le_max_left _ _
      have hρ₁_lt : ρ₁ < ρ_fn R := max_lt hρ₀ (max_lt hb (half_lt_self hρ₀))
      refine ⟨ΦR ρ₁, ⟨hΦ_ge ρ₁ hρ₁0, (hR_mono hρ₁0 hρ₀.le hρ₁_lt).le.trans_eq hR_eq⟩,
        by change b ≤ ρ_fn (ΦR ρ₁); rw [h_inv ρ₁ hρ₁0]
           exact (le_max_left _ _).trans (le_max_right _ _),
        by change ρ_fn (ΦR ρ₁) < ρ_fn R; rw [h_inv ρ₁ hρ₁0]; exact hρ₁_lt⟩
    exact ((Set.Iic_union_Ici (a := R) ▸ h_left.union h_right) :
      ContinuousWithinAt ρ_fn univ R).mono (subset_univ _)

theorem shootEta_at_criticalRadius {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ} {S_fn : ℝ → ℝ} :
    shootEta f σ₀ σHat σBar S_fn (criticalRadius f σ₀ σHat σBar) = 0 := by
  rw [shootEta_def, shootCoreRadius_at_criticalRadius, zero_div]

theorem shootEta_mem_Ioo {f : ℝ → ℝ} {σ₀ σHat σBar R : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ ρ ≥ 0, 0 ≤ S_fn ρ) (hS_cont : ContinuousOn S_fn (Ici 0))
    (hR_mono : StrictMonoOn (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (Ici 0))
    (hR : criticalRadius f σ₀ σHat σBar < R) :
    shootEta f σ₀ σHat σBar S_fn R ∈ Ioo (0 : ℝ) 1 := by
  have hR_pos : 0 < R := (criticalRadius_pos hf h0Hat hHatBar).trans hR; rw [shootEta_def]
  exact ⟨div_pos (shootCoreRadius_pos_of_gt hf h0Hat hHatBar hS_nn hS_cont hR_mono hR) hR_pos,
    (div_lt_one hR_pos).mpr
      (shootCoreRadius_lt_self hf h0Hat hHatBar hS_nn hS_cont hR_mono hR.le)⟩

/-- Explicit integral lower bound `(1 / 6) R² f(σ̂) (1 - η)² (1 + 2 η) < σ̄ - σ̂`. -/
theorem sigmaBar_sub_sigmaHat_gt_sq_mul {f : ℝ → ℝ} {σ₀ σHat σBar ρ S : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hρ : 0 ≤ ρ) (hS : 0 ≤ S) :
    let R := shootRadius f σ₀ σHat σBar ρ S; let η := ρ / R
    (1 / 6 : ℝ) * R ^ 2 * f σHat * (1 - η) ^ 2 * (1 + 2 * η) < σBar - σHat := by
  set R := shootRadius f σ₀ σHat σBar ρ S; set η := ρ / R; set v := shellIVP f σ₀ σHat ρ S
  have hρR := shootRadius_gt_rho hf h0Hat hHatBar hρ hS; have hR_pos : 0 < R := hρ.trans_lt hρR
  have hv_cont : ContinuousOn v (Icc ρ R) :=
    (contDiffOn_shellIVP_Ici hf σHat hρ S).continuousOn.mono Icc_subset_Ici_self
  have hdv_cont : ContinuousOn (derivWithin v (Ici ρ)) (Icc ρ R) :=
    ((contDiffOn_shellIVP_Ici hf σHat hρ S).derivWithin (uniqueDiffOn_Ici ρ)
      (m := 1) le_rfl).continuousOn.mono Icc_subset_Ici_self
  have hftc : σBar - σHat = ∫ α in ρ..R, derivWithin v (Ici ρ) α := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρR.le hv_cont (fun α hα ↦ by
      have hda := ((contDiffOn_shellIVP_Ici hf σHat hρ S).differentiableOn two_ne_zero α
        hα.1.le).differentiableAt (Ici_mem_nhds hα.1) |>.hasDerivAt
      rwa [← derivWithin_of_mem_nhds (Ici_mem_nhds hα.1)] at hda)
      (hdv_cont.intervalIntegrable_of_Icc hρR.le)
    linarith [shellIVP_shootRadius hf h0Hat hHatBar hρ hS, shellIVP_at_rho hf σHat hρ S]
  let g : ℝ → ℝ := fun α ↦ (α / 3 - ρ ^ 3 / (3 * α ^ 2)) * f σHat
  have h_gt : ∀ α ∈ Ioc ρ R, g α < derivWithin v (Ici ρ) α := fun α hα ↦ by
    have hρα := hα.1; have hα0 : 0 < α := hρ.trans_lt hρα
    have hsq := shellIVP_sq_derivWithin_eq hf h0Hat.le hρ hS hρα.le hα0
    have hc1 := continuousOn_sq_mul_f hf (hv_cont.mono (Icc_subset_Icc_right hα.2))
      fun s hs ↦ h0Hat.le.trans (shellIVP_ge_sigmaHat hf h0Hat.le hρ hS s hs.1)
    have hpos := intervalIntegral.integral_pos hρα
      (hc1.fun_sub ((continuousOn_pow 2).fun_mul continuousOn_const))
      (fun s hs ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hf.strictMonoOn.monotoneOn h0Hat.le
        (h0Hat.le.trans (shellIVP_ge_sigmaHat hf h0Hat.le hρ hS s hs.1.le))
        (shellIVP_ge_sigmaHat hf h0Hat.le hρ hS s hs.1.le)) (sq_nonneg s)))
      ⟨(ρ + α) / 2, ⟨by linarith, by linarith⟩, by
        have hv_gt : σHat < v ((ρ + α) / 2) := by
          simpa [shellIVP_at_rho hf σHat hρ S] using strictMonoOn_shellIVP_r hf h0Hat hρ hS
            self_mem_Ici (show ρ ≤ (ρ + α) / 2 by linarith) (show ρ < (ρ + α) / 2 by linarith)
        rw [← mul_sub]; exact mul_pos (sq_pos_of_pos (by linarith))
          (sub_pos.mpr (hf.strictMonoOn h0Hat.le (h0Hat.le.trans hv_gt.le) hv_gt))⟩
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hρα.le)
      (intervalIntegrable_sq_mul_const ρ α (f σHat)), integral_sq_mul_const] at hpos
    have hρS : 0 ≤ ρ ^ 2 * S := by positivity
    exact (show g α = ((α ^ 3 - ρ ^ 3) / 3 * f σHat) / α ^ 2 by dsimp [g]; field_simp [hα0.ne']
      ).trans_lt ((div_lt_iff₀' (sq_pos_of_pos hα0)).mpr (by linarith))
  have hg_cont : ContinuousOn g (Icc ρ R) := by
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · exact (by fun_prop : ContinuousOn (fun α : ℝ ↦ α / 3 * f σHat) (Icc 0 R)).congr
        fun α _ ↦ by simp [g]
    · exact ((continuousOn_id.div_const 3).fun_sub (continuousOn_const.div
        (continuousOn_const.fun_mul (continuousOn_pow 2)) fun α (hα : α ∈ Icc ρ R) ↦
          mul_ne_zero three_ne_zero (sq_pos_of_pos (hρ_pos.trans_le hα.1)).ne')).fun_mul
        continuousOn_const
  have hg_int : ∫ α in ρ..R, g α = (1 / 6 : ℝ) * R ^ 2 * f σHat * (1 - η) ^ 2 * (1 + 2 * η) := by
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · rw [show ∫ α in (0 : ℝ)..R, g α = (f σHat / 3) * ∫ α in (0 : ℝ)..R, α ^ 1 by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by simp [g]; ring, integral_pow]
      dsimp [η]; ring
    · have hd : ∀ α ∈ uIcc ρ R,
          HasDerivAt (fun x : ℝ ↦ (x ^ 2 / 6 + ρ ^ 3 / (3 * x)) * f σHat) (g α) α := fun α hα ↦ by
        have hα0 : α ≠ 0 := (hρ_pos.trans_le (uIcc_of_le hρR.le ▸ hα).1).ne'
        have h2 : HasDerivAt (fun x : ℝ ↦ ρ ^ 3 / (3 * x)) (-(ρ ^ 3 / (3 * α ^ 2))) α := by
          convert (((hasDerivAt_id α).inv hα0).const_mul (ρ ^ 3 / 3)) using 1
          · ext x; simp only [Pi.inv_apply, id_eq]; ring
          · simp only [id_eq]; field_simp [hα0]
        convert (((hasDerivAt_pow 2 α).div_const 6).add h2).mul_const (f σHat) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hg_cont.intervalIntegrable_of_Icc hρR.le)]
      dsimp [η]; field_simp [hR_pos.ne', hρ_pos.ne']; ring
  have hpos_int := intervalIntegral.integral_pos hρR (hdv_cont.fun_sub hg_cont)
    (fun α hα ↦ sub_nonneg.mpr (h_gt α hα).le)
    ⟨(ρ + R) / 2, ⟨by linarith, by linarith⟩, sub_pos.mpr (h_gt _ ⟨by linarith, by linarith⟩)⟩
  rw [intervalIntegral.integral_sub (hdv_cont.intervalIntegrable_of_Icc hρR.le)
    (hg_cont.intervalIntegrable_of_Icc hρR.le), ← hftc, hg_int] at hpos_int; linarith

theorem sigmaBar_sub_sigmaHat_ge_sq_mul {f : ℝ → ℝ} {σ₀ σHat σBar ρ S : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hρ : 0 ≤ ρ) (hS : 0 ≤ S) :
    let R := shootRadius f σ₀ σHat σBar ρ S; let η := ρ / R
    (1 / 6 : ℝ) * R ^ 2 * f σHat * (1 - η) ^ 2 * (1 + 2 * η) ≤ σBar - σHat :=
  (sigmaBar_sub_sigmaHat_gt_sq_mul hf h0Hat hHatBar hρ hS).le

theorem tendsto_shootEta_atTop {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ ρ ≥ 0, 0 ≤ S_fn ρ) (hS_cont : ContinuousOn S_fn (Ici 0))
    (hR_mono : StrictMonoOn (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (Ici 0)) :
    Tendsto (shootEta f σ₀ σHat σBar S_fn) atTop (𝓝 1) := by
  set Rc := criticalRadius f σ₀ σHat σBar; rw [Metric.tendsto_atTop]; intro ε hε
  set C := 6 * (σBar - σHat) / f σHat; have hC : 0 < C := div_pos (by linarith) (hf.pos h0Hat)
  refine ⟨max (Rc + 1) (Real.sqrt C / ε + 1), fun R hR ↦ ?_⟩
  have hR_gt : Rc < R := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hR)
  have hR_pos := (criticalRadius_pos hf h0Hat hHatBar).trans hR_gt
  have hR_big : Real.sqrt C / ε < R :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hR)
  obtain ⟨hρ0, hReq⟩ :=
    shootRadius_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hR_mono hR_gt.le
  have hη_mem := shootEta_mem_Ioo hf h0Hat hHatBar hS_nn hS_cont hR_mono hR_gt
  set η := shootEta f σ₀ σHat σBar S_fn R
  have hbd := sigmaBar_sub_sigmaHat_gt_sq_mul hf h0Hat hHatBar hρ0 (hS_nn _ hρ0)
  dsimp only at hbd; rw [hReq] at hbd
  change (1 / 6 : ℝ) * R ^ 2 * f σHat * (1 - η) ^ 2 * (1 + 2 * η) < σBar - σHat at hbd
  have h1 : (1 - η) ^ 2 < C / R ^ 2 := by
    have h2 : (1 / 6 : ℝ) * R ^ 2 * f σHat * (1 - η) ^ 2 < σBar - σHat :=
      lt_of_le_of_lt (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity)
        (hf.pos h0Hat).le) (sq_nonneg _)) (by linarith [hη_mem.1])) hbd
    rw [lt_div_iff₀ (sq_pos_of_pos hR_pos)]; dsimp [C]; rw [lt_div_iff₀ (hf.pos h0Hat)]; linarith
  have h2 : 1 - η < Real.sqrt C / R := by
    have hsq : (1 - η) ^ 2 < (Real.sqrt C / R) ^ 2 := by rwa [div_pow, Real.sq_sqrt hC.le]
    nlinarith [sub_pos.mpr hη_mem.2, div_pos (Real.sqrt_pos.mpr hC) hR_pos]
  have h3 : Real.sqrt C / R < ε := by
    rw [div_lt_iff₀ hR_pos]; linarith [(div_lt_iff₀ hε).mp hR_big]
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hη_mem.2), neg_sub]; linarith


/-! ### 2. Lemma 4.1 and Equations `(4.6)`–`(4.9)` -/

/-- Auxiliary shooting profile `σ(r, ρ, K)` solving `(4.3)`. -/
noncomputable def auxProfile (f : ℝ → ℝ) (σ₀ σHat ρ K r : ℝ) : ℝ :=
  shellIVP f σ₀ σHat ρ (K * ρ) r

/-- Definitional unfolding of `auxProfile`. -/
theorem auxProfile_def (f : ℝ → ℝ) (σ₀ σHat ρ K r : ℝ) :
    auxProfile f σ₀ σHat ρ K r = shellIVP f σ₀ σHat ρ (K * ρ) r := by rfl

/-- Auxiliary outer shooting radius `R(ρ, K)` solving `(4.3)`. -/
noncomputable def auxRadius (f : ℝ → ℝ) (σ₀ σHat σBar ρ K : ℝ) : ℝ :=
  shootRadius f σ₀ σHat σBar ρ (K * ρ)

/-- Definitional unfolding of `auxRadius`. -/
theorem auxRadius_def (f : ℝ → ℝ) (σ₀ σHat σBar ρ K : ℝ) :
    auxRadius f σ₀ σHat σBar ρ K = shootRadius f σ₀ σHat σBar ρ (K * ρ) := by rfl

/-- Auxiliary inverse core radius `ρ(R, K)` solving `auxRadius ... ρ K = R`. -/
noncomputable def auxCoreRadius (f : ℝ → ℝ) (σ₀ σHat σBar R K : ℝ) : ℝ :=
  shootCoreRadius f σ₀ σHat σBar (fun ρ ↦ K * ρ) R

/-- Definitional unfolding of `auxCoreRadius`. -/
theorem auxCoreRadius_def (f : ℝ → ℝ) (σ₀ σHat σBar R K : ℝ) :
    auxCoreRadius f σ₀ σHat σBar R K = shootCoreRadius f σ₀ σHat σBar (fun ρ ↦ K * ρ) R := by rfl

/-- Auxiliary core-to-outer ratio `η(R, K) = ρ(R, K) / R`. -/
noncomputable def auxEta (f : ℝ → ℝ) (σ₀ σHat σBar R K : ℝ) : ℝ :=
  shootEta f σ₀ σHat σBar (fun ρ ↦ K * ρ) R

/-- Definitional unfolding of `auxEta`. -/
theorem auxEta_def (f : ℝ → ℝ) (σ₀ σHat σBar R K : ℝ) :
    auxEta f σ₀ σHat σBar R K = shootEta f σ₀ σHat σBar (fun ρ ↦ K * ρ) R := by rfl

private lemma aux_flux_gt {f : ℝ → ℝ} {σ₀ σHat ρ₁ ρ₂ K : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hK0 : 0 ≤ K)
    (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    ρ₂ ^ 2 * (K * ρ₂) <
      ρ₁ ^ 2 * (K * ρ₁) + ∫ s in ρ₁..ρ₂, s ^ 2 * f (shellIVP f σ₀ σHat ρ₁ (K * ρ₁) s) := by
  have hS₁ := mul_nonneg hK0 hρ₁
  have hc := continuousOn_sq_mul_f (b := ρ₂) hf (continuousOn_shellIVP_Icc hf hρ₁)
    fun s hs ↦ h0Hat.le.trans (shellIVP_ge_sigmaHat hf h0Hat.le hρ₁ hS₁ s hs.1)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hρ₁₂.le
    (intervalIntegrable_sq_mul_const ρ₁ ρ₂ (f σHat)) (hc.intervalIntegrable_of_Icc hρ₁₂.le)
    fun s hs ↦ mul_le_mul_of_nonneg_left (hf.strictMonoOn.monotoneOn h0Hat.le
      (h0Hat.le.trans (shellIVP_ge_sigmaHat hf h0Hat.le hρ₁ hS₁ s hs.1))
      (shellIVP_ge_sigmaHat hf h0Hat.le hρ₁ hS₁ s hs.1)) (sq_nonneg s)
  rw [integral_sq_mul_const] at hm
  linarith [mul_lt_mul_of_pos_left hK_lt (sub_pos.mpr (pow_lt_pow_left₀ hρ₁₂ hρ₁ three_ne_zero))]

/-- Existence and uniqueness for the auxiliary shooting problem `(4.3)`. -/
theorem lem4_1_existsUnique {f : ℝ → ℝ} {σ₀ σHat σBar ρ K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hρ : 0 ≤ ρ) (hK0 : 0 ≤ K) :
    IsAuxShootingSol f σ₀ σHat σBar ρ K
        (auxProfile f σ₀ σHat ρ K) (auxRadius f σ₀ σHat σBar ρ K) ∧
      ∀ (σ : ℝ → ℝ) (R : ℝ), IsAuxShootingSol f σ₀ σHat σBar ρ K σ R →
        R = auxRadius f σ₀ σHat σBar ρ K ∧ EqOn σ (auxProfile f σ₀ σHat ρ K) (Icc ρ R) := by
  have hS := mul_nonneg hK0 hρ; have hρ0 : ρ = 0 → K * ρ = 0 := fun h ↦ by simp [h]
  set R₀ := auxRadius f σ₀ σHat σBar ρ K; have hR₀ := shootRadius_gt_rho hf h0Hat hHatBar hρ hS
  have hivp := shellIVP_isProliferatingIVP hf h0Hat.le hρ hS hρ0 (hR₀.trans (lt_add_one R₀))
  refine ⟨⟨hR₀, continuousOn_shellIVP_Icc hf hρ,
      (contDiffOn_shellIVP_Ici hf σHat hρ (K * ρ)).mono fun _ h ↦ h.1.le,
      fun r hr ↦ h0Hat.le.trans (shellIVP_ge_sigmaHat hf h0Hat.le hρ hS r hr.1),
      shellIVP_at_rho hf σHat hρ (K * ρ),
      hivp.derivWithin_rho.mono fun _ h ↦ ⟨h.1, h.2.trans_lt (lt_add_one R₀)⟩,
      shellIVP_shootRadius hf h0Hat hHatBar hρ hS,
      fun r hr ↦ hivp.ode r ⟨hr.1, hr.2.trans (lt_add_one R₀)⟩⟩, fun σ R hσ ↦ ?_⟩
  have heq_Ico : EqOn σ (auxProfile f σ₀ σHat ρ K) (Ico ρ R) :=
    eqOn_shellIVP_of_isProliferatingIVP hf hρ hρ0 ⟨hσ.rho_lt_R,
      hσ.continuousOn.mono Ico_subset_Icc_self, hσ.contDiffOn_Ioc.mono Ioo_subset_Ioc_self,
      fun r hr ↦ hσ.ge_sigma0 r (Ico_subset_Icc_self hr), hσ.at_rho,
      hσ.derivWithin_rho.mono Ico_subset_Icc_self, hσ.ode⟩
  have heq_Icc : EqOn σ (auxProfile f σ₀ σHat ρ K) (Icc ρ R) := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · have hclosed : IsClosed (Icc ρ r ∩ (fun x ↦ σ x - auxProfile f σ₀ σHat ρ K x) ⁻¹' {0}) :=
        (hσ.continuousOn.fun_sub (continuousOn_shellIVP_Icc hf hρ)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      exact sub_eq_zero.mp (hclosed.closure_subset_iff.mpr (fun x hx ↦
        ⟨Ico_subset_Icc_self hx, sub_eq_zero.mpr (heq_Ico hx)⟩) (by
          rw [closure_Ico hσ.rho_lt_R.ne]; exact right_mem_Icc.mpr hσ.rho_lt_R.le)).2
    · exact heq_Ico ⟨hr.1, hlt⟩
  exact ⟨eq_shootRadius_of_eq hf h0Hat hHatBar hρ hS hσ.rho_lt_R.le
    ((heq_Icc (right_mem_Icc.mpr hσ.rho_lt_R.le)).symm.trans hσ.at_R), heq_Icc⟩

/-- Lemma 4.1(i): strict monotonicity, strict convexity, and `σ'' > 0` on `[ρ, +∞)`. -/
theorem lem4_1_i {f : ℝ → ℝ} {σ₀ σHat ρ K : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hρ : 0 ≤ ρ) (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    StrictMonoOn (auxProfile f σ₀ σHat ρ K) (Ici ρ) ∧
    StrictConvexOn ℝ (Ici ρ) (auxProfile f σ₀ σHat ρ K) ∧
    ∀ r ∈ Ici ρ, 0 < derivWithin (derivWithin (auxProfile f σ₀ σHat ρ K) (Ici ρ)) (Ici ρ) r := by
  have hS := mul_nonneg hK0 hρ
  refine ⟨strictMonoOn_shellIVP_r hf h0Hat hρ hS,
    strictConvexOn_shellIVP hf h0Hat hρ hS (mul_le_mul_of_nonneg_right hK_lt.le hρ),
    fun r hr ↦ deriv2_shellIVP_pos hf h0Hat hρ hS ?_ hr⟩
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · exact Or.inl ⟨rfl, mul_zero K⟩
  · exact Or.inr ⟨hρ_pos, mul_lt_mul_of_pos_right hK_lt hρ_pos⟩

/-- Lemma 4.1(ii): strict monotonicity of `auxProfile` and antitonicity of `auxRadius` in `K`
for `ρ > 0`. -/
theorem lem4_1_ii {f : ℝ → ℝ} {σ₀ σHat σBar ρ K₁ K₂ : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) (hρ : 0 < ρ) (hK₁ : 0 ≤ K₁) (hK₁₂ : K₁ < K₂) :
    (∀ r > ρ, auxProfile f σ₀ σHat ρ K₁ r < auxProfile f σ₀ σHat ρ K₂ r) ∧
      auxRadius f σ₀ σHat σBar ρ K₂ < auxRadius f σ₀ σHat σBar ρ K₁ :=
  ⟨fun r hr ↦ (shellIVP_strictMono_S hf h0Hat.le hρ (mul_nonneg hK₁ hρ.le)
      (mul_lt_mul_of_pos_right hK₁₂ hρ) r hr).1,
    shootRadius_strictAnti_S hf h0Hat hHatBar hρ (mul_nonneg hK₁ hρ.le)
      (mul_lt_mul_of_pos_right hK₁₂ hρ)⟩

/-- At `ρ = 0`, `auxRadius` is constant in `K` and equals `criticalRadius`. -/
theorem auxRadius_zero_const_K {f : ℝ → ℝ} (σ₀ σHat σBar K : ℝ) :
    auxRadius f σ₀ σHat σBar 0 K = criticalRadius f σ₀ σHat σBar := by
  rw [auxRadius_def, shootRadius_zero]

/-- Disproof of Lemma 4.1(ii) (`main.tex:1594, 1602–1603`) at `ρ = 0`: for any
`IsConsumptionRate f σ₀`, `σ₀ < σ̂ < σ̄`, and `0 ≤ K₁ < K₂`, the solutions `(σ₁, R₁)` and `(σ₂, R₂)`
of `(4.3)` at `ρ = 0` satisfy `IsAuxShootingSol` with identical profiles `σ₁ = σ₂` and identical
radii `R₁ = R₂ = R_c`, refuting strict monotonicity/antitonicity in `K` at `ρ = 0`. -/
theorem errata_lem4_1_ii_disproof {f : ℝ → ℝ} {σ₀ σHat σBar K₁ K₂ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK₁ : 0 ≤ K₁) (hK₁₂ : K₁ < K₂) :
    let σ₁ := auxProfile f σ₀ σHat 0 K₁
    let R₁ := auxRadius f σ₀ σHat σBar 0 K₁
    let σ₂ := auxProfile f σ₀ σHat 0 K₂
    let R₂ := auxRadius f σ₀ σHat σBar 0 K₂
    IsAuxShootingSol f σ₀ σHat σBar 0 K₁ σ₁ R₁ ∧
      IsAuxShootingSol f σ₀ σHat σBar 0 K₂ σ₂ R₂ ∧
      (∀ r : ℝ, σ₁ r = σ₂ r) ∧ R₁ = R₂ := by
  refine ⟨(lem4_1_existsUnique hf h0Hat hHatBar le_rfl hK₁).1,
    (lem4_1_existsUnique hf h0Hat hHatBar le_rfl (hK₁.trans hK₁₂.le)).1, fun r ↦ ?_,
    (auxRadius_zero_const_K σ₀ σHat σBar K₁).trans
      (auxRadius_zero_const_K σ₀ σHat σBar K₂).symm⟩
  simp only [auxProfile_def, shellIVP_of_nonpos _ _ _ le_rfl]

/-- Concrete non-vacuous counterexample for Lemma 4.1(ii) (`main.tex:1594, 1602–1603`) at `ρ = 0`
on the linear prototype `(1.2)` (`f(s) = s`, `h(s) = s / 2`, `g(s) = s - 2`, `σ₀ = 0`, `σ̂ = 1`,
`σ̃ = 2`, `ν = 2`, `σ̄ = 2`, `ρ = 0`, `K₁ = 0`, `K₂ = 1 / 6`, `r = 1`). -/
theorem errata_lem4_1_ii_counterexample :
    let f := linearConsumption 1 0
    let h := linearConsumption (1 / 2) 0
    let g := linearProliferation 1 2
    let σ₀ : ℝ := 0; let σHat : ℝ := 1; let σTilde : ℝ := 2; let ν : ℝ := 2
    let σBar : ℝ := 2; let K₁ : ℝ := 0; let K₂ : ℝ := 1 / 6
    let σ₁ := auxProfile f σ₀ σHat 0 K₁
    let R₁ := auxRadius f σ₀ σHat σBar 0 K₁
    let σ₂ := auxProfile f σ₀ σHat 0 K₂
    let R₂ := auxRadius f σ₀ σHat σBar 0 K₂
    ConditionA1 f h σ₀ σHat ∧ ConditionA2 g σ₀ σTilde ∧ ConditionA3 g σ₀ σHat σTilde ν ∧
      σHat < σBar ∧ 0 ≤ K₁ ∧ K₁ < K₂ ∧ K₂ < (1 / 3 : ℝ) * f σHat ∧
      IsAuxShootingSol f σ₀ σHat σBar 0 K₁ σ₁ R₁ ∧
      IsAuxShootingSol f σ₀ σHat σBar 0 K₂ σ₂ R₂ ∧
      0 < (1 : ℝ) ∧ 0 < R₁ ∧ ¬ (σ₁ 1 < σ₂ 1) ∧ ¬ (R₂ < R₁) := by
  dsimp only
  obtain ⟨hA1, hA2, hA3⟩ := exists_linear_prototype_conditions
  have hdis := errata_lem4_1_ii_disproof hA1.isConsumptionRate_f (σHat := 1) (σBar := 2)
    (K₁ := 0) (K₂ := 1 / 6) zero_lt_one one_lt_two le_rfl (by norm_num)
  have hf1 : (1 / 3 : ℝ) * linearConsumption 1 0 1 = 1 / 3 := by
    simp [linearConsumption_apply]
  refine ⟨hA1, hA2, hA3, one_lt_two, le_rfl, by norm_num, by rw [hf1]; norm_num,
    hdis.1, hdis.2.1, zero_lt_one, hdis.1.rho_lt_R, ?_, ?_⟩
  · rw [hdis.2.2.1 1]; exact lt_irrefl _
  · rw [hdis.2.2.2]; exact lt_irrefl _

/-- Lemma 4.1(iii): strict antitonicity of `auxProfile` and monotonicity of `auxRadius` in `ρ`. -/
theorem lem4_1_iii {f : ℝ → ℝ} {σ₀ σHat σBar ρ₁ ρ₂ K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    (∀ r > ρ₂, auxProfile f σ₀ σHat ρ₂ K r < auxProfile f σ₀ σHat ρ₁ K r) ∧
      auxRadius f σ₀ σHat σBar ρ₁ K < auxRadius f σ₀ σHat σBar ρ₂ K :=
  have hflux := aux_flux_gt hf h0Hat hρ₁ hρ₁₂ hK0 hK_lt
  ⟨fun r hr ↦ (shellIVP_strictAnti_of_flux_gt hf h0Hat.le hρ₁ (mul_nonneg hK0 hρ₁) hρ₁₂
      (mul_nonneg hK0 (hρ₁.trans_lt hρ₁₂).le) hflux r hr).1,
    shootRadius_strictMono_of_flux_gt hf h0Hat hHatBar hρ₁ (mul_nonneg hK0 hρ₁) hρ₁₂
      (mul_nonneg hK0 (hρ₁.trans_lt hρ₁₂).le) hflux⟩

/-- Equation `(4.6)` (profile & radius limits as `K → 0⁺`). -/
theorem tendsto_auxProfile_and_auxRadius_K_zero {f : ℝ → ℝ} {σ₀ σHat σBar ρ r : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ r) :
    Tendsto (fun K ↦ auxProfile f σ₀ σHat ρ K r) (𝓝[>] 0) (𝓝 (auxProfile f σ₀ σHat ρ 0 r)) ∧
    Tendsto (fun K ↦ auxRadius f σ₀ σHat σBar ρ K) (𝓝[>] 0)
      (𝓝 (auxRadius f σ₀ σHat σBar ρ 0)) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · exact ⟨tendsto_const_nhds.congr fun K ↦ by simp [auxProfile_def, shellIVP_of_nonpos],
      tendsto_const_nhds.congr fun K ↦ by simp [auxRadius_zero_const_K]⟩
  · have hcK : Continuous fun K : ℝ ↦ (ρ, K * ρ) :=
      continuous_const.prodMk (continuous_id.mul continuous_const)
    have hca := ((continuousAt_shellFlow_pair hf (σHat := σHat) hρ_pos (hρ_pos.trans_le hr)
      (S₀ := 0)).comp_of_eq (hcK.continuousAt (x := (0 : ℝ))) (by simp)).tendsto
    have hmap : Tendsto (fun K : ℝ ↦ (ρ, K * ρ)) (𝓝[>] 0) (𝓝[Ioi 0 ×ˢ Ici 0] (ρ, 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (hcK.tendsto 0).mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun K hK ↦ ⟨hρ_pos, mul_nonneg hK.le hρ⟩)
    exact ⟨by simpa [Function.comp_def, auxProfile_def, shellIVP_of_pos f σ₀ σHat hρ_pos] using
        hca.mono_left nhdsWithin_le_nhds,
      by simpa [Function.comp_def, auxRadius_def] using
        ((continuousOn_shootRadius hf h0Hat hHatBar (ρ, 0) ⟨hρ_pos, le_rfl⟩).tendsto).comp hmap⟩

/-- Equation `(4.7)`: `lim_{ρ → 0⁺} R(ρ, K) = R_c` for every `K ≥ 0`. -/
theorem tendsto_auxRadius_rho_zero {f : ℝ → ℝ} {σ₀ σHat σBar K : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) (hK0 : 0 ≤ K) :
    Tendsto (fun ρ ↦ auxRadius f σ₀ σHat σBar ρ K) (𝓝[>] 0)
      (𝓝 (criticalRadius f σ₀ σHat σBar)) :=
  tendsto_shootRadius_zero hf h0Hat hHatBar
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hρ ↦ mul_nonneg hK0 hρ.le) (by
      have hc : Continuous fun ρ : ℝ ↦ ρ * (K * ρ) :=
        continuous_id.mul (continuous_const.mul continuous_id)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)

/-- Equations `(4.8)`–`(4.9)`: `ρ(R_c, K) = 0`, `ρ(R, K)` strictly increasing in `R ≥ R_c`,
strictly increasing in `K ∈ [0, f(σ̂)/3)` for `R > R_c`, and `lim_{K → 0⁺} ρ(R, K) = ρ(R, 0)`. -/
theorem auxCoreRadius_props {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) :
    let Rc := criticalRadius f σ₀ σHat σBar
    (∀ K : ℝ, auxCoreRadius f σ₀ σHat σBar Rc K = 0) ∧
    (∀ K ∈ Ico (0 : ℝ) ((1 / 3 : ℝ) * f σHat),
      StrictMonoOn (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K) (Ici Rc)) ∧
    (∀ R > Rc, StrictMonoOn (fun K ↦ auxCoreRadius f σ₀ σHat σBar R K)
      (Ico 0 ((1 / 3 : ℝ) * f σHat))) ∧
    (∀ R ≥ Rc, Tendsto (fun K ↦ auxCoreRadius f σ₀ σHat σBar R K) (𝓝[>] 0)
      (𝓝 (auxCoreRadius f σ₀ σHat σBar R 0))) := by
  set Rc := criticalRadius f σ₀ σHat σBar
  have hR_mono : ∀ K ∈ Ico (0 : ℝ) ((1 / 3 : ℝ) * f σHat),
      StrictMonoOn (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (K * ρ)) (Ici 0) :=
    fun K hK _ hρ₁ _ _ hlt ↦ (lem4_1_iii hf h0Hat hHatBar hρ₁ hlt hK.1 hK.2).2
  have hS_nn : ∀ K ≥ (0 : ℝ), ∀ ρ ≥ (0 : ℝ), 0 ≤ K * ρ := fun _ hK _ hρ ↦ mul_nonneg hK hρ
  have hS_cont : ∀ K : ℝ, ContinuousOn (fun ρ ↦ K * ρ) (Ici 0) :=
    fun K ↦ (continuous_const.mul continuous_id).continuousOn
  have hK_mono : ∀ R > Rc, StrictMonoOn (fun K ↦ auxCoreRadius f σ₀ σHat σBar R K)
      (Ico 0 ((1 / 3 : ℝ) * f σHat)) := fun R hR K₁ hK₁ K₂ hK₂ hK12 ↦ by
    have hρ₁ := shootCoreRadius_pos_of_gt hf h0Hat hHatBar (hS_nn K₁ hK₁.1) (hS_cont K₁)
      (hR_mono K₁ hK₁) hR
    have hEq₁ := (shootRadius_shootCoreRadius hf h0Hat hHatBar (hS_nn K₁ hK₁.1) (hS_cont K₁)
      (hR_mono K₁ hK₁) hR.le).2
    obtain ⟨hρ₂0, hEq₂⟩ := shootRadius_shootCoreRadius hf h0Hat hHatBar (hS_nn K₂ hK₂.1)
      (hS_cont K₂) (hR_mono K₂ hK₂) hR.le
    have hlt := (lem4_1_ii hf h0Hat hHatBar hρ₁ hK₁.1 hK12).2
    rw [auxRadius_def, auxRadius_def] at hlt
    by_contra hle; push Not at hle; linarith [(hR_mono K₂ hK₂).monotoneOn hρ₂0 hρ₁.le hle]
  refine ⟨fun _ ↦ shootCoreRadius_at_criticalRadius, fun K hK ↦ strictMonoOn_shootCoreRadius hf
    h0Hat hHatBar (hS_nn K hK.1) (hS_cont K) (hR_mono K hK), hK_mono, fun R hR ↦ ?_⟩
  rcases eq_or_lt_of_le hR with rfl | hR_gt
  · exact tendsto_const_nhds.congr fun K ↦ by
      rw [auxCoreRadius_def, auxCoreRadius_def, shootCoreRadius_at_criticalRadius,
        shootCoreRadius_at_criticalRadius]
  · set ρ₀ := auxCoreRadius f σ₀ σHat σBar R 0
    have h0_mem : (0 : ℝ) ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) :=
      ⟨le_rfl, by have := hf.pos h0Hat; positivity⟩
    have hρ₀ := shootCoreRadius_pos_of_gt hf h0Hat hHatBar (hS_nn 0 le_rfl) (hS_cont 0)
      (hR_mono 0 h0_mem) hR_gt
    have hEq₀ := (shootRadius_shootCoreRadius hf h0Hat hHatBar (hS_nn 0 le_rfl) (hS_cont 0)
      (hR_mono 0 h0_mem) hR_gt.le).2
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε; set ρ₁ := ρ₀ + ε / 2
    have hρ₁0 : 0 ≤ ρ₁ := add_nonneg hρ₀.le (half_pos hε).le
    have hR_lt : R < auxRadius f σ₀ σHat σBar ρ₁ 0 := by
      have h1 := (lem4_1_iii hf h0Hat hHatBar hρ₀.le (lt_add_of_pos_right ρ₀ (half_pos hε))
        le_rfl h0_mem.2).2
      change R < auxRadius f σ₀ σHat σBar ρ₁ 0; rw [← hEq₀]; exact h1
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_auxProfile_and_auxRadius_K_zero hf h0Hat hHatBar hρ₁0 le_rfl).2
      (auxRadius f σ₀ σHat σBar ρ₁ 0 - R) (sub_pos.mpr hR_lt)
    refine ⟨min δ ((1 / 3 : ℝ) * f σHat), lt_min hδ h0_mem.2, fun K hK hdist ↦ ?_⟩
    have hK_mem : K ∈ Ico (0 : ℝ) ((1 / 3 : ℝ) * f σHat) := ⟨hK.le, by
      linarith [(abs_lt.mp (Real.dist_eq K 0 ▸ hdist)).2, min_le_right δ ((1 / 3 : ℝ) * f σHat)]⟩
    have hR_gt_K : R < auxRadius f σ₀ σHat σBar ρ₁ K := by
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hball hK (hdist.trans_le (min_le_left _ _)))).1]
    have hρ_gt := hK_mono R hR_gt h0_mem hK_mem hK
    have hρ_lt : auxCoreRadius f σ₀ σHat σBar R K < ρ₁ := by
      have h1 := strictMonoOn_shootCoreRadius hf h0Hat hHatBar (hS_nn K hK.le) (hS_cont K)
        (hR_mono K hK_mem) hR_gt.le (hR_gt.le.trans hR_gt_K.le) hR_gt_K
      have h2 := shootCoreRadius_shootRadius hf h0Hat hHatBar (hS_nn K hK.le) (hS_cont K)
        (hR_mono K hK_mem) hρ₁0
      rw [auxCoreRadius_def]; rw [auxRadius_def] at h1; exact h1.trans_eq h2
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hρ_gt)]; dsimp [ρ₁] at hρ_lt; linarith

end Papers.arxiv_2501_04212
