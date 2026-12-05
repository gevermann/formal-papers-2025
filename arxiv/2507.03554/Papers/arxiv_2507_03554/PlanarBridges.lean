module
/- Source paper attribution (adapted work):
   Title: "On the weak uniform Diophantine exponent of a real number"
     (Russian original: "О слабой равномерной диофантовой экспоненте вещественного числа")
   Author: Oleg N. German (О. Н. Герман)
   Copyright © 2025 Oleg N. German
   Source: https://arxiv.org/abs/2507.03554 (arXiv:2507.03554v1, submitted 2025-07-04)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (see CC BY 4.0, Section 5).
   Adaptation notice: Adapted into an AI-generated Lean 4 formalization from the source preprint;
     no endorsement by the original author or licensor is implied. -/

public import Papers.arxiv_2507_03554.LatticeExponents

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.LinearCombination

/-!
# Planar Lattice–Number Exponent Bridges (`arXiv:2507.03554v1`, §§4.2–4.3)

This module proves the affine formulas connecting the Diophantine exponents of planar lattices
$A_{\theta,\eta}\mathbb{Z}^2$ and $\Lambda_\theta = A_\theta\mathbb{Z}^2$ to the Diophantine
exponents of real numbers from Sections 4.2 and 4.3 of `arXiv:2507.03554v1`:

- **Equation (4)** (`\label{eq:omega_La_vs_the_maximum}`, `weak_exp_real_number.tex:L362`):
  $\omega(A_{\theta,\eta}\mathbb{Z}^2) = \frac{1}{2}(\max(\omega(\theta), \omega(\eta)) - 1)$ for
  $\theta > 1, \eta > 1$ (`regularLatticeExponent_pairLattice`).
- **Equation (5)** (`\label{eq:omega_La_vs_no_maximum}`, `weak_exp_real_number.tex:L376`):
  $\omega(\Lambda_\theta) = \frac{\omega(\theta) - 1}{2}$ for $\theta > 1$
  (`regularLatticeExponent_thetaLattice`).
- **Equation (7)** (`\label{eq:hat_hat_omega_La_theta_vs_hat_hat_omega_theta}`,
  `weak_exp_real_number.tex:L421`): $\hat{\hat\omega}(\Lambda_\theta) =
  \frac{\hat{\hat\omega}(\theta) - 1}{2}$ and
  $\hat{\hat\omega}(\theta) = 2\hat{\hat\omega}(\Lambda_\theta) + 1$ for $\theta > 1$
  (`weakUniformLatticeExponent_thetaLattice_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2507_03554

open Filter Topology

/-! ### Affine `EReal` supremum helper -/

/-- Affine `EReal` bridge helper: if $S_{\mathrm{lat}}, S_{\mathrm{real}} \subseteq \mathbb{R}$
satisfy $0 \le \sup S_{\mathrm{lat}}$, $1 \le \sup S_{\mathrm{real}}$,
$\forall \beta \in S_{\mathrm{lat}}, \beta > 0 \to \forall \gamma' < 2\beta + 1, \gamma' \in
S_{\mathrm{real}}$, and $\forall \gamma \in S_{\mathrm{real}}, \gamma > 1 \to \forall \beta' <
(\gamma - 1) / 2, \beta' \in S_{\mathrm{lat}}$, then
$\sup S_{\mathrm{real}} = 2 \sup S_{\mathrm{lat}} + 1$ and
$\sup S_{\mathrm{lat}} = (\sup S_{\mathrm{real}} - 1) / 2$. -/
theorem erealSup_affine_two_mul_add_one {S_lat S_real : Set ℝ}
    (h0 : (0 : EReal) ≤ sSup ((fun x : ℝ ↦ (x : EReal)) '' S_lat))
    (h1 : (1 : EReal) ≤ sSup ((fun x : ℝ ↦ (x : EReal)) '' S_real))
    (hfwd : ∀ β ∈ S_lat, 0 < β → ∀ γ' < 2 * β + 1, γ' ∈ S_real)
    (hrev : ∀ γ ∈ S_real, 1 < γ → ∀ β' < (γ - 1) / 2, β' ∈ S_lat) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' S_real) =
      2 * sSup ((fun x : ℝ ↦ (x : EReal)) '' S_lat) + 1 ∧
    sSup ((fun x : ℝ ↦ (x : EReal)) '' S_lat) =
      (sSup ((fun x : ℝ ↦ (x : EReal)) '' S_real) - 1) / 2 := by
  set L := sSup ((fun x : ℝ ↦ (x : EReal)) '' S_lat)
  set R := sSup ((fun x : ℝ ↦ (x : EReal)) '' S_real)
  have hL_ne_bot : L ≠ ⊥ := by
    intro hb; rw [hb] at h0; exact not_le_of_gt (EReal.bot_lt_coe 0) h0
  have hR_ne_bot : R ≠ ⊥ := by
    intro hb; rw [hb] at h1; exact not_le_of_gt (EReal.bot_lt_coe 1) h1
  induction hL_eq : L using EReal.rec with
  | bot => exact absurd hL_eq hL_ne_bot
  | top =>
    have hR_top : R = ⊤ := by
      apply erealSup_eq_top_of_unbounded
      intro M
      have hlt_top : (((max M 1 : ℝ)) : EReal) < ⊤ := EReal.coe_lt_top _
      rw [← hL_eq, lt_sSup_iff] at hlt_top
      obtain ⟨_, ⟨β, hβ_mem, rfl⟩, hβ_gt⟩ := hlt_top
      have hβ_real : max M 1 < β := EReal.coe_lt_coe_iff.mp hβ_gt
      have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right M 1) hβ_real.le)
      refine ⟨2 * β, hfwd β hβ_mem hβ_pos (2 * β) (by linarith), ?_⟩
      linarith [le_max_left M 1]
    rw [hR_top]
    have h2top : (2 : EReal) * ⊤ + 1 = ⊤ := by
      have h2 : (2 : EReal) * ⊤ = ⊤ := EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 2)
      rw [h2]
      exact EReal.top_add_coe 1
    have htop_div : ((⊤ : EReal) - 1) / 2 = ⊤ := by
      have hsub : (⊤ : EReal) - (1 : EReal) = ⊤ := rfl
      rw [hsub]
      exact EReal.top_div_of_pos_ne_top (by norm_num : (0 : EReal) < 2) (EReal.coe_ne_top 2)
    exact ⟨h2top.symm, htop_div.symm⟩
  | coe b =>
    have hb0 : 0 ≤ b := EReal.coe_le_coe_iff.mp (hL_eq ▸ h0)
    induction hR_eq : R using EReal.rec with
    | bot => exact absurd hR_eq hR_ne_bot
    | top =>
      exfalso
      have hlt_top : (((2 * b + 3 : ℝ)) : EReal) < ⊤ := EReal.coe_lt_top _
      rw [← hR_eq, lt_sSup_iff] at hlt_top
      obtain ⟨_, ⟨γ, hγ_mem, rfl⟩, hγ_gt⟩ := hlt_top
      have hγ_real : 2 * b + 3 < γ := EReal.coe_lt_coe_iff.mp hγ_gt
      have hmem_b1 : b + 1 ∈ S_lat := hrev γ hγ_mem (by linarith) (b + 1) (by linarith)
      have hle_b : (((b + 1 : ℝ)) : EReal) ≤ (b : EReal) := hL_eq ▸ le_erealSup_of_mem hmem_b1
      linarith [EReal.coe_le_coe_iff.mp hle_b]
    | coe r =>
      have hr1 : 1 ≤ r := EReal.coe_le_coe_iff.mp (hR_eq ▸ h1)
      have h_eq : r = 2 * b + 1 := by
        apply le_antisymm
        · by_contra! hgt
          let β' : ℝ := (b + (r - 1) / 2) / 2
          have hlt_R : (((b + 1 / 2 + r / 2 : ℝ)) : EReal) < (r : EReal) :=
            EReal.coe_lt_coe_iff.mpr (by linarith)
          rw [← hR_eq, lt_sSup_iff] at hlt_R
          obtain ⟨_, ⟨γ, hγ_mem, rfl⟩, hγ_gt⟩ := hlt_R
          have hγ_real : b + 1 / 2 + r / 2 < γ := EReal.coe_lt_coe_iff.mp hγ_gt
          have hmem : β' ∈ S_lat := hrev γ hγ_mem (by linarith) β' (by dsimp [β']; linarith)
          have hle_b : (β' : EReal) ≤ (b : EReal) := hL_eq ▸ le_erealSup_of_mem hmem
          have hβ'b : β' ≤ b := EReal.coe_le_coe_iff.mp hle_b
          dsimp [β'] at hβ'b
          linarith
        · by_cases hb_pos : 0 < b
          · by_contra! hlt
            let b0 : ℝ := (b + (r - 1) / 2) / 2
            have hlt_L : (b0 : EReal) < (b : EReal) :=
              EReal.coe_lt_coe_iff.mpr (by dsimp [b0]; linarith)
            rw [← hL_eq, lt_sSup_iff] at hlt_L
            obtain ⟨_, ⟨β, hβ_mem, rfl⟩, hβ_gt⟩ := hlt_L
            have hβ_real : b0 < β := EReal.coe_lt_coe_iff.mp hβ_gt
            have hβ_pos : 0 < β := by dsimp [b0] at hβ_real; linarith
            let γ' : ℝ := (r + (2 * β + 1)) / 2
            have hmem : γ' ∈ S_real := hfwd β hβ_mem hβ_pos γ' (by dsimp [γ', b0] at *; linarith)
            have hle_r : (γ' : EReal) ≤ (r : EReal) := hR_eq ▸ le_erealSup_of_mem hmem
            have hγ'r : γ' ≤ r := EReal.coe_le_coe_iff.mp hle_r
            dsimp [γ', b0] at *
            linarith
          · have hb_zero : b = 0 := le_antisymm (not_lt.mp hb_pos) hb0
            linarith
      constructor
      · have hcast : (2 : EReal) * (b : EReal) + 1 = ((2 * b + 1 : ℝ) : EReal) := by
          change ((2 : ℝ) : EReal) * (b : EReal) + ((1 : ℝ) : EReal) = _
          rw [← EReal.coe_mul, ← EReal.coe_add]
        rw [hcast, h_eq]
      · have hcast : (((r : EReal) - 1) / 2) = (((r - 1) / 2 : ℝ) : EReal) := by
          change (((r : EReal) - ((1 : ℝ) : EReal)) / ((2 : ℝ) : EReal)) = _
          rw [← EReal.coe_sub, ← EReal.coe_div]
        rw [hcast, h_eq]
        congr 1
        ring

/-! ### Section 4.3: Weak uniform bridge (Equation (7)) -/

/-- Helper for the reverse direction of Equation (7): if $\gamma > 1$ is in the defining set of
$\hat{\hat\omega}(\theta)$ ($\theta > 1$) and $0 < \beta_0 < (\gamma - 1) / 2$, then $\beta_0$ is
in the pointwise defining set of $\hat{\hat\omega}(\Lambda_\theta)$. -/
private theorem mem_weakUniform_thetaLattice_of_real {θ γ β₀ : ℝ} (hθ : 1 < θ) (_ : 1 < γ)
    (hγ : ∀ᶠ t : ℝ in atTop, HasWeakUniformRealApproxAt θ γ t)
    (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < (γ - 1) / 2) :
    ∀ᶠ s : ℝ in atTop,
      ∃ z ∈ thetaLattice θ, z ≠ 0 ∧ ‖z‖ ≤ s ∧ geomMeanAbs z ≤ s ^ (-β₀) := by
  let C : ℝ := 2 * θ ^ 2 + 1
  have hC_pos : 1 < C := by dsimp [C]; nlinarith
  have hpow1 : Tendsto (fun s : ℝ ↦ (s / C) ^ (1 - γ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u ^ (1 - γ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < γ - 1)).congr fun u ↦ by
        rw [show -(γ - 1) = 1 - γ by ring]
    exact h1.comp (tendsto_id.atTop_div_const (by linarith : 0 < C))
  have hpow2 : Tendsto (fun s : ℝ ↦ C ^ γ * s ^ (1 - γ + 2 * β₀)) atTop (𝓝 0) := by
    have hexp : 0 < γ - 1 - 2 * β₀ := by linarith
    simpa using ((tendsto_rpow_neg_atTop hexp).const_mul (C ^ γ)).congr fun s ↦ by
      rw [show -(γ - 1 - 2 * β₀) = 1 - γ + 2 * β₀ by ring]
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hγ
  filter_upwards [
    (tendsto_id.atTop_div_const (by linarith : 0 < C)).eventually (eventually_ge_atTop T₀),
    hpow1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hpow2.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop C] with s hsT₀ hs_half hs_pow hsC
  have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hsC
  obtain ⟨p, q, hq1, hq_le, herr⟩ := hT₀ (s / C) hsT₀
  have herr_lt : (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)| < 1 / 2 := lt_of_le_of_lt herr hs_half
  have hdiff_lt : |(q : ℝ) * θ - (p : ℝ)| < 1 / 2 := by
    have h1 : |(q : ℝ) * θ - (p : ℝ)| ≤ (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)| :=
      le_mul_of_one_le_left (abs_nonneg _) hq1
    linarith
  have hp_pos : 0 < (p : ℝ) := by nlinarith [(abs_lt.mp hdiff_lt).2]
  have hp_le : (p : ℝ) ≤ (q : ℝ) * θ + 1 / 2 := by linarith [(abs_lt.mp hdiff_lt).1]
  have hz1_pos : 0 < (q : ℝ) + θ * (p : ℝ) := by nlinarith
  have hz1_le : (q : ℝ) + θ * (p : ℝ) ≤ C * (q : ℝ) := by dsimp [C]; nlinarith
  let z : Fin 2 → ℝ := thetaLatticeVec θ q p
  have hz_ne : z ≠ 0 := by
    rw [ne_eq, thetaLatticeVec_eq_zero_iff]
    rintro ⟨rfl, -⟩
    norm_num at hq1
  refine ⟨z, thetaLatticeVec_mem θ q p, hz_ne, ?_, ?_⟩
  · rw [norm_fin_two]
    refine max_le ?_ ?_
    · simp only [z, thetaLatticeVec_zero_apply, mul_comm θ]; linarith
    · simp only [z, thetaLatticeVec_one_apply, abs_of_pos hz1_pos]
      calc (q : ℝ) + θ * (p : ℝ) ≤ C * (q : ℝ) := hz1_le
        _ ≤ C * (s / C) := mul_le_mul_of_nonneg_left hq_le (by linarith)
        _ = s := mul_div_cancel₀ s (by linarith)
  · have hsq_le : geomMeanAbs z ^ 2 ≤ (s ^ (-β₀)) ^ 2 := by
      rw [geomMeanAbs_sq_two, ← Real.rpow_natCast (s ^ (-β₀)) 2, ← Real.rpow_mul hs_pos.le]
      simp only [z, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply, mul_comm θ (q : ℝ),
        abs_of_pos hz1_pos]
      calc |(q : ℝ) * θ - (p : ℝ)| * ((q : ℝ) + θ * (p : ℝ))
          ≤ |(q : ℝ) * θ - (p : ℝ)| * (C * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hz1_le (abs_nonneg _)
        _ = C * ((q : ℝ) * |(q : ℝ) * θ - (p : ℝ)|) := by ring
        _ ≤ C * (s / C) ^ (1 - γ) := mul_le_mul_of_nonneg_left herr (by linarith)
        _ = C ^ (1 : ℝ) * (s ^ (1 - γ) * C ^ (-(1 - γ))) := by
          rw [Real.rpow_one, Real.div_rpow hs_pos.le (by linarith), div_eq_mul_inv,
            ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ C)]
        _ = C ^ γ * s ^ (1 - γ) := by
          rw [← mul_assoc, mul_comm (C ^ (1 : ℝ)) (s ^ (1 - γ)), mul_assoc,
            ← Real.rpow_add (by linarith : 0 < C), mul_comm]
          congr 2; ring
        _ = (C ^ γ * s ^ (1 - γ + 2 * β₀)) * s ^ (-β₀ * (2 : ℕ)) := by
          rw [mul_assoc, ← Real.rpow_add hs_pos]; congr 2; push_cast; ring
        _ ≤ 1 * s ^ (-β₀ * (2 : ℕ)) :=
          mul_le_mul_of_nonneg_right hs_pow.le (Real.rpow_nonneg hs_pos.le _)
        _ = s ^ (-β₀ * (2 : ℕ)) := one_mul _
    nlinarith [geomMeanAbs_nonneg z, Real.rpow_nonneg hs_pos.le (-β₀)]

/-- **Equation (7)** (`\label{eq:hat_hat_omega_La_theta_vs_hat_hat_omega_theta}`,
`weak_exp_real_number.tex:L421`): for every $\theta > 1$,
$\hat{\hat\omega}(\Lambda_\theta) = \frac{\hat{\hat\omega}(\theta) - 1}{2}$ and
$\hat{\hat\omega}(\theta) = 2\hat{\hat\omega}(\Lambda_\theta) + 1$. -/
theorem weakUniformLatticeExponent_thetaLattice_eq {θ : ℝ} (hθ : 1 < θ) :
    weakUniformLatticeExponent (thetaLattice θ) =
      (weakUniformDiophantineExponent θ - 1) / 2 ∧
    weakUniformDiophantineExponent θ =
      2 * weakUniformLatticeExponent (thetaLattice θ) + 1 := by
  let _ : DiscreteTopology (thetaLattice θ) := discreteTopology_thetaLattice θ
  let _ : IsZLattice ℝ (thetaLattice θ) := isZLattice_thetaLattice θ
  have h0_lat : (0 : EReal) ≤ weakUniformLatticeExponent (thetaLattice θ) :=
    zero_le_weakUniformLatticeExponent (thetaLattice θ)
  have h1_real : (1 : EReal) ≤ weakUniformDiophantineExponent θ :=
    one_le_weakUniformDiophantineExponent θ
  rw [weakUniformLatticeExponent_eq_pointwise] at h0_lat ⊢
  rw [weakUniformDiophantineExponent_def] at h1_real ⊢
  suffices hboth :
      sSup ((fun x : ℝ ↦ (x : EReal)) ''
        { γ : ℝ | ∀ᶠ t : ℝ in atTop, HasWeakUniformRealApproxAt θ γ t }) =
      2 * sSup ((fun x : ℝ ↦ (x : EReal)) ''
        { β : ℝ | ∀ᶠ t : ℝ in atTop,
          ∃ z ∈ thetaLattice θ, z ≠ 0 ∧ ‖z‖ ≤ t ∧ geomMeanAbs z ≤ t ^ (-β) }) + 1 ∧
      sSup ((fun x : ℝ ↦ (x : EReal)) ''
        { β : ℝ | ∀ᶠ t : ℝ in atTop,
          ∃ z ∈ thetaLattice θ, z ≠ 0 ∧ ‖z‖ ≤ t ∧ geomMeanAbs z ≤ t ^ (-β) }) =
      (sSup ((fun x : ℝ ↦ (x : EReal)) ''
        { γ : ℝ | ∀ᶠ t : ℝ in atTop, HasWeakUniformRealApproxAt θ γ t }) - 1) / 2 from
    ⟨hboth.2, hboth.1⟩
  refine erealSup_affine_two_mul_add_one h0_lat h1_real ?_ ?_
  · intro β hβ hβ_pos γ' hγ'
    have hpow_lim : Tendsto (fun t : ℝ ↦ t ^ (-β)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hβ_pos
    filter_upwards [hβ, hpow_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop (1 : ℝ)] with t ht ht_half ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    obtain ⟨z₀, hz₀Λ, hz₀ne, hz₀norm, hz₀pi⟩ := ht
    let z₁ : Fin 2 → ℝ := if |z₀ 0| ≤ |z₀ 1| then z₀ else rot90 z₀
    have hz₁_mem : z₁ ∈ thetaLattice θ := by
      dsimp [z₁]; split_ifs; exacts [hz₀Λ, rot90_mem_thetaLattice_iff.mpr hz₀Λ]
    have hz₁_ne : z₁ ≠ 0 := by
      dsimp [z₁]; split_ifs; exacts [hz₀ne, rot90_eq_zero_iff.not.mpr hz₀ne]
    have hz₁_norm : ‖z₁‖ ≤ t := by dsimp [z₁]; split_ifs <;> simp [hz₀norm]
    have hz₁_pi : geomMeanAbs z₁ ≤ t ^ (-β) := by dsimp [z₁]; split_ifs <;> simp [hz₀pi]
    have hz₁_le : |z₁ 0| ≤ |z₁ 1| := by
      dsimp [z₁]
      split_ifs with hle
      · exact hle
      · simp only [rot90_zero_apply, rot90_one_apply, abs_neg]; linarith
    have hz₁_0_lt : |z₁ 0| < 1 / 2 := by
      have hsq : |z₁ 0| ^ 2 ≤ geomMeanAbs z₁ ^ 2 := by
        rw [geomMeanAbs_sq_two, sq]; exact mul_le_mul_of_nonneg_left hz₁_le (abs_nonneg _)
      have hle_pi : |z₁ 0| ≤ geomMeanAbs z₁ := by
        nlinarith [abs_nonneg (z₁ 0), geomMeanAbs_nonneg z₁]
      exact lt_of_le_of_lt hle_pi (lt_of_le_of_lt hz₁_pi ht_half)
    let z : Fin 2 → ℝ := if 0 ≤ z₁ 1 then z₁ else -z₁
    have hz_mem : z ∈ thetaLattice θ := by
      dsimp [z]; split_ifs; exacts [hz₁_mem, (thetaLattice θ).neg_mem hz₁_mem]
    have hz_ne : z ≠ 0 := by dsimp [z]; split_ifs; exacts [hz₁_ne, neg_ne_zero.mpr hz₁_ne]
    have hz_norm : ‖z‖ ≤ t := by dsimp [z]; split_ifs <;> simp [hz₁_norm]
    have hz_pi : geomMeanAbs z ≤ t ^ (-β) := by dsimp [z]; split_ifs <;> simp [hz₁_pi]
    have hz_0_lt : |z 0| < 1 / 2 := by
      dsimp [z]; split_ifs <;> simpa only [Pi.neg_apply, abs_neg] using hz₁_0_lt
    have hz_1_nonneg : 0 ≤ z 1 := by dsimp [z]; split_ifs with h1; exacts [h1, by simp; linarith]
    obtain ⟨q, p, hqp⟩ := mem_thetaLattice_iff.mp hz_mem
    rw [← hqp] at hz_ne hz_norm hz_pi hz_0_lt hz_1_nonneg
    have hqp_ne : ¬(q = 0 ∧ p = 0) := by rwa [ne_eq, thetaLatticeVec_eq_zero_iff θ q p] at hz_ne
    simp only [thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply] at hz_0_lt hz_1_nonneg
    have hq_pos : 1 ≤ q := by
      by_contra! hq_lt1
      have hq_le0 : q ≤ 0 := by omega
      have hqR_le0 : (q : ℝ) ≤ 0 := Int.cast_nonpos.mpr hq_le0
      have hp_lt : (p : ℝ) < 1 / 2 := by
        have h1 : θ * (q : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hqR_le0
        linarith [(abs_lt.mp hz_0_lt).1]
      have hp_le0 : p ≤ 0 := by
        have hlt1 : (p : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith
        have hilt : p < 1 := Int.cast_lt.mp hlt1
        omega
      have hsum_le0 : (q : ℝ) + θ * (p : ℝ) ≤ 0 := by
        have h2 : (p : ℝ) ≤ 0 := Int.cast_nonpos.mpr hp_le0
        nlinarith
      have hsum_eq0 : (q : ℝ) + θ * (p : ℝ) = 0 := le_antisymm hsum_le0 hz_1_nonneg
      have hp_eq0 : p = 0 := by
        by_contra hp_ne
        have hp_neg : (p : ℝ) ≤ -1 := by
          have hpm1 : p ≤ -1 := by omega
          exact_mod_cast hpm1
        nlinarith
      have hq_eq0 : q = 0 := by
        rw [hp_eq0, Int.cast_zero, mul_zero, add_zero] at hsum_eq0
        exact Int.cast_eq_zero.mp hsum_eq0
      exact hqp_ne ⟨hq_eq0, hp_eq0⟩
    have hp_pos : 1 ≤ p := by
      have hgt : 1 / 2 < (p : ℝ) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        nlinarith [(abs_lt.mp hz_0_lt).2]
      have hgt0 : ((0 : ℤ) : ℝ) < (p : ℝ) := by
        simpa using lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hgt
      have hilt : 0 < p := Int.cast_lt.mp hgt0
      omega
    have hq_lt_z1 : (q : ℝ) < (q : ℝ) + θ * (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      nlinarith
    have hz1_le_t : (q : ℝ) + θ * (p : ℝ) ≤ t := by
      rw [norm_fin_two] at hz_norm
      have hle : |thetaLatticeVec θ q p 1| ≤ t := le_trans (le_max_right _ _) hz_norm
      rwa [thetaLatticeVec_one_apply, abs_of_nonneg hz_1_nonneg] at hle
    refine ⟨p, q, by exact_mod_cast hq_pos, le_trans hq_lt_z1.le hz1_le_t, ?_⟩
    have hprod_le : (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)| ≤ t ^ (-(2 * β)) := by
      have hpi_sq : geomMeanAbs (thetaLatticeVec θ q p) ^ 2 ≤ (t ^ (-β)) ^ 2 :=
        pow_le_pow_left₀ (geomMeanAbs_nonneg _) hz_pi 2
      rw [geomMeanAbs_sq_two, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply,
        abs_of_nonneg hz_1_nonneg, mul_comm θ (q : ℝ),
        ← Real.rpow_natCast (t ^ (-β)) 2, ← Real.rpow_mul ht_pos.le] at hpi_sq
      calc (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)|
          ≤ |(q : ℝ) * θ - (p : ℝ)| * ((q : ℝ) + θ * (p : ℝ)) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hq_lt_z1.le (abs_nonneg _)
        _ ≤ t ^ (-β * (2 : ℕ)) := hpi_sq
        _ = t ^ (-(2 * β)) := by push_cast; ring_nf
    refine le_trans hprod_le ?_
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  · intro γ hγ hγ1 β' hβ'
    by_cases hβ'0 : β' ≤ 0
    · have hmem0 := mem_weakUniform_thetaLattice_of_real (β₀ := (γ - 1) / 4)
        hθ hγ1 hγ (by linarith) (by linarith)
      filter_upwards [hmem0, eventually_ge_atTop (1 : ℝ)] with s hs hs1
      obtain ⟨z, hzΛ, hzne, hzn, hzp⟩ := hs
      exact ⟨z, hzΛ, hzne, hzn,
        le_trans hzp (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith))⟩
    · exact mem_weakUniform_thetaLattice_of_real hθ hγ1 hγ (lt_of_not_ge hβ'0) hβ'

/-! ### Section 4.2: Regular planar lattice bridges (Equations (4) and (5)) -/

/-- Monotonicity of $x \mapsto (x - 1) / 2$ on `EReal` for inputs $\ge 1$. -/
private theorem ereal_sub_one_div_two_mono {a b : EReal} (ha1 : (1 : EReal) ≤ a) (hab : a ≤ b) :
    (a - 1) / 2 ≤ (b - 1) / 2 := by
  have hb1 : (1 : EReal) ≤ b := le_trans ha1 hab
  induction a using EReal.rec with
  | bot => exact absurd ha1 (not_le_of_gt (EReal.bot_lt_coe 1))
  | top =>
    have hb_top : b = ⊤ := top_le_iff.mp hab
    rw [hb_top]
  | coe ra =>
    induction b using EReal.rec with
    | bot => exact absurd hb1 (not_le_of_gt (EReal.bot_lt_coe 1))
    | top =>
      have htop_div : ((⊤ : EReal) - 1) / 2 = ⊤ :=
        EReal.top_div_of_pos_ne_top (by norm_num : (0 : EReal) < 2) (EReal.coe_ne_top 2)
      rw [htop_div]
      exact le_top
    | coe rb =>
      have hrab : ra ≤ rb := EReal.coe_le_coe_iff.mp hab
      change (((ra : EReal) - ((1 : ℝ) : EReal)) / ((2 : ℝ) : EReal)) ≤
        (((rb : EReal) - ((1 : ℝ) : EReal)) / ((2 : ℝ) : EReal))
      rw [← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_sub, ← EReal.coe_div]
      exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Helper for the upper bound in Equation (4): if $\beta > 0$ satisfies that for arbitrarily large
$t$ there exist $(x, y) \ne (0, 0)$ with $|\theta x - y| < 1/2$, $|\mathbf{z}| \le t$, and
$\Pi(\mathbf{z}) \le t^{-\beta}$ where $\mathbf{z} = (\theta x - y, x + \eta y)$ ($\theta > 1,
\eta > 1$), then $(2\beta + 1 : \overline{\mathbb{R}}) \le \omega(\theta)$. -/
private theorem two_mul_add_one_le_regular_of_pairLattice_branch {θ η β : ℝ}
    (hθ : 1 < θ) (hη : 1 < η) (hβ0 : 0 < β)
    (hbranch : ∃ᶠ t : ℝ in atTop,
      ∃ x y : ℤ, ¬(x = 0 ∧ y = 0) ∧ |θ * (x : ℝ) - (y : ℝ)| < 1 / 2 ∧
        ‖pairLatticeVec θ η x y‖ ≤ t ∧ geomMeanAbs (pairLatticeVec θ η x y) ≤ t ^ (-β)) :
    (((2 * β + 1 : ℝ)) : EReal) ≤ regularDiophantineExponent θ := by
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = θ
  · rw [regularDiophantineExponent_of_rat hrat]; exact le_top
  · apply le_erealSup_of_mem
    rw [Set.mem_ofPred, frequently_atTop]
    intro S₀
    let Q : ℕ := ⌊max S₀ 1⌋₊
    have hQ1 : 1 ≤ Q := Nat.floor_pos.mpr (le_max_right S₀ 1)
    have hne_fin : (Finset.Icc 1 Q).Nonempty := Finset.nonempty_Icc.mpr hQ1
    have hpos_fin : ∀ q ∈ Finset.Icc 1 Q, 0 < (q : ℝ) * Real.distInt ((q : ℝ) * θ) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      refine mul_pos (by positivity) ?_
      by_contra hle0
      have heq0 : Real.distInt ((q : ℝ) * θ) = 0 :=
        le_antisymm (not_lt.mp hle0) (Real.distInt_nonneg _)
      obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((q : ℝ) * θ)
      rw [heq0] at hm
      have hsub : (q : ℝ) * θ - (m : ℝ) = 0 := abs_eq_zero.mp hm.symm
      apply hrat
      refine ⟨(m : ℚ) / (q : ℚ), ?_⟩
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; rw [div_eq_iff hq_ne]; linarith
    let δ : ℝ := (Finset.Icc 1 Q).inf' hne_fin (fun q ↦ (q : ℝ) * Real.distInt ((q : ℝ) * θ))
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_fin).mpr hpos_fin
    have htend : Tendsto (fun t : ℝ ↦ t ^ (-(2 * β))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < 2 * β)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ_pos))
    obtain ⟨t, ht_ge, x, y, hxy, h0_lt, hzn, hzp⟩ :=
      frequently_atTop.mp hbranch (max T₁ 1)
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht_ge
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hpow_lt_δ : t ^ (-(2 * β)) < δ := hT₁ t (le_trans (le_max_left _ _) ht_ge)
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hy_lt1 : |(y : ℝ)| < 1 := by linarith [show |(y : ℝ)| < 1 / 2 by simpa [hx0] using h0_lt]
      have hy_int : |y| < 1 := by exact_mod_cast hy_lt1
      have hy_b := abs_lt.mp hy_int
      exact hxy ⟨hx0, by omega⟩
    have hx_ge1 : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast (Int.one_le_abs hx_ne)
    have hx_pos : 0 < |(x : ℝ)| := lt_of_lt_of_le zero_lt_one hx_ge1
    have hz1_ge_x : |(x : ℝ)| ≤ |(x : ℝ) + η * (y : ℝ)| := by
      have hid : (1 + θ * η) * (x : ℝ) =
          ((x : ℝ) + η * (y : ℝ)) + η * (θ * (x : ℝ) - (y : ℝ)) := by ring
      have htri : |(1 + θ * η) * (x : ℝ)| ≤
          |(x : ℝ) + η * (y : ℝ)| + |η * (θ * (x : ℝ) - (y : ℝ))| := by
        rw [hid]; exact abs_add_le _ _
      rw [abs_mul, abs_of_pos (by nlinarith : 0 < 1 + θ * η),
        abs_mul, abs_of_pos (by linarith : 0 < η)] at htri
      have h1 : η * |θ * (x : ℝ) - (y : ℝ)| < η / 2 := by nlinarith
      have hθη : η < θ * η := lt_mul_of_one_lt_left (by linarith) hθ
      have h2 : η < (θ * η) * |(x : ℝ)| := by
        calc η < θ * η := hθη
          _ ≤ (θ * η) * |(x : ℝ)| := le_mul_of_one_le_right (by positivity) hx_ge1
      linarith
    have hx_le_t : |(x : ℝ)| ≤ t := by
      rw [norm_fin_two] at hzn
      exact le_trans hz1_ge_x (le_trans (le_max_right _ _) hzn)
    have hpi_sq : |θ * (x : ℝ) - (y : ℝ)| * |(x : ℝ) + η * (y : ℝ)| ≤ t ^ (-(2 * β)) := by
      have hsq := pow_le_pow_left₀ (geomMeanAbs_nonneg _) hzp 2
      rw [geomMeanAbs_sq_two, pairLatticeVec_zero_apply, pairLatticeVec_one_apply,
        ← Real.rpow_natCast (t ^ (-β)) 2, ← Real.rpow_mul ht_pos.le] at hsq
      have he : -β * ((2 : ℕ) : ℝ) = -(2 * β) := by push_cast; ring
      rwa [he] at hsq
    have herr_x : |(x : ℝ)| * |θ * (x : ℝ) - (y : ℝ)| ≤ t ^ (-(2 * β)) :=
      le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hz1_ge_x (abs_nonneg _)) hpi_sq
    have hx_gt_Q : Q < x.natAbs := by
      by_contra! hleQ
      have hmem : x.natAbs ∈ Finset.Icc 1 Q :=
        Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hx_ne, hleQ⟩
      have hcast_abs : (x.natAbs : ℝ) = |(x : ℝ)| := cast_natAbs_eq_abs x
      have hdist_le : Real.distInt ((x.natAbs : ℝ) * θ) ≤ |θ * (x : ℝ) - (y : ℝ)| := by
        by_cases hxp : 0 ≤ x
        · have hc : (x.natAbs : ℝ) = (x : ℝ) := by
            rw [cast_natAbs_eq_abs, abs_of_nonneg (Int.cast_nonneg hxp)]
          rw [hc, mul_comm]; exact Real.distInt_le_abs_sub_int _ y
        · have hxn : x < 0 := lt_of_not_ge hxp
          have hc : (x.natAbs : ℝ) = -(x : ℝ) := by
            rw [cast_natAbs_eq_abs, abs_of_neg (Int.cast_lt_zero.mpr hxn)]
          have habs : |θ * (x : ℝ) - (y : ℝ)| = |(x.natAbs : ℝ) * θ - ((-y : ℤ) : ℝ)| := by
            rw [hc, Int.cast_neg]
            rw [show -(x : ℝ) * θ - -(y : ℝ) = -(θ * (x : ℝ) - (y : ℝ)) by ring, abs_neg]
          rw [habs]; exact Real.distInt_le_abs_sub_int _ (-y)
      have hδ_le : δ ≤ |(x : ℝ)| * |θ * (x : ℝ) - (y : ℝ)| := by
        calc δ ≤ (x.natAbs : ℝ) * Real.distInt ((x.natAbs : ℝ) * θ) := Finset.inf'_le _ hmem
          _ = |(x : ℝ)| * Real.distInt ((x.natAbs : ℝ) * θ) := by rw [hcast_abs]
          _ ≤ |(x : ℝ)| * |θ * (x : ℝ) - (y : ℝ)| :=
            mul_le_mul_of_nonneg_left hdist_le hx_pos.le
      linarith
    have hS₀_le_x : S₀ ≤ |(x : ℝ)| := by
      have hQ_lt : (Q : ℝ) + 1 ≤ (x.natAbs : ℝ) := by exact_mod_cast hx_gt_Q
      have hS_lt : max S₀ 1 < (Q : ℝ) + 1 := Nat.lt_floor_add_one (max S₀ 1)
      rw [cast_natAbs_eq_abs x] at hQ_lt
      linarith [le_max_left S₀ 1]
    refine ⟨|(x : ℝ)|, hS₀_le_x, (x, y), prod_int_ne_zero_of_fst hx_ne, le_rfl, ?_⟩
    · have hrpow_le : t ^ (-(2 * β)) ≤ |(x : ℝ)| ^ (-(2 * β)) := by
        rw [Real.rpow_neg hx_pos.le, Real.rpow_neg ht_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
          (Real.rpow_le_rpow hx_pos.le hx_le_t (by linarith))
      have hmul : |(x : ℝ)| * |θ * (x : ℝ) - (y : ℝ)| ≤
          |(x : ℝ)| * |(x : ℝ)| ^ (-(2 * β + 1)) := by
        calc |(x : ℝ)| * |θ * (x : ℝ) - (y : ℝ)| ≤ t ^ (-(2 * β)) := herr_x
          _ ≤ |(x : ℝ)| ^ (-(2 * β)) := hrpow_le
          _ = |(x : ℝ)| ^ (1 : ℝ) * |(x : ℝ)| ^ (-(2 * β + 1)) := by
            rw [← Real.rpow_add hx_pos]; congr 1; ring
          _ = |(x : ℝ)| * |(x : ℝ)| ^ (-(2 * β + 1)) := by rw [Real.rpow_one]
      exact le_of_mul_le_mul_left hmul hx_pos

/-- **Equation (4)** (`\label{eq:omega_La_vs_the_maximum}`, `weak_exp_real_number.tex:L362`):
for $\theta > 1$ and $\eta > 1$,
$\omega(A_{\theta,\eta}\mathbb{Z}^2) = \frac{1}{2}(\max(\omega(\theta), \omega(\eta)) - 1)$. -/
theorem regularLatticeExponent_pairLattice {θ η : ℝ} (hθ : 1 < θ) (hη : 1 < η) :
    regularLatticeExponent (pairLattice θ η) =
      (max (regularDiophantineExponent θ) (regularDiophantineExponent η) - 1) / 2 := by
  have h1_θ : (1 : EReal) ≤ regularDiophantineExponent θ :=
    le_trans (one_le_uniformDiophantineExponent θ) (uniformDiophantineExponent_le_regular θ)
  have h1_η : (1 : EReal) ≤ regularDiophantineExponent η :=
    le_trans (one_le_uniformDiophantineExponent η) (uniformDiophantineExponent_le_regular η)
  have h1_max : (1 : EReal) ≤ max (regularDiophantineExponent θ) (regularDiophantineExponent η) :=
    le_trans h1_θ (le_max_left _ _)
  -- Lower bound from first parameter α in pairLattice α δ.
  have h_from_first : ∀ α δ : ℝ, 1 < α → 1 < δ →
      (regularDiophantineExponent α - 1) / 2 ≤ regularLatticeExponent (pairLattice α δ) := by
    intro α δ hα hδ
    have hdet' : 0 < (pairLatticeMatrix α δ).det := by rw [det_pairLatticeMatrix]; nlinarith
    let _ : DiscreteTopology (pairLattice α δ) :=
      discreteTopology_matrixIntLattice _ (isUnit_iff_ne_zero.mpr hdet'.ne')
    let _ : IsZLattice ℝ (pairLattice α δ) :=
      isZLattice_matrixIntLattice _ (isUnit_iff_ne_zero.mpr hdet'.ne')
    have h0 : (0 : EReal) ≤ regularLatticeExponent (pairLattice α δ) :=
      le_trans (zero_le_weakUniformLatticeExponent _) (weakUniformLatticeExponent_le_regular _)
    have h1 : (1 : EReal) ≤ regularDiophantineExponent α :=
      le_trans (one_le_uniformDiophantineExponent α) (uniformDiophantineExponent_le_regular α)
    have hstep : ∀ γ : ℝ, (∃ᶠ t : ℝ in atTop, HasDirichletApproxAt α γ t) → 1 < γ →
        ∀ β' < (γ - 1) / 2, 0 < β' →
        ((β' : ℝ) : EReal) ≤ regularLatticeExponent (pairLattice α δ) := by
      intro γ hγ hγ1 β' hβ' hβ'0
      rw [regularLatticeExponent_eq_pointwise]
      apply le_erealSup_of_mem
      rw [Set.mem_ofPred, frequently_atTop]
      rw [frequently_atTop] at hγ
      intro S₀
      let C : ℝ := 1 + δ * (α + 1)
      have hC_pos : 1 < C := by dsimp [C]; nlinarith
      have hpow1 : Tendsto (fun t : ℝ ↦ t ^ (-γ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < γ)
      have hpow2 : Tendsto (fun t : ℝ ↦ C ^ (1 + 2 * β') * t ^ (1 - γ + 2 * β')) atTop (𝓝 0) := by
        have hexp : 0 < γ - 1 - 2 * β' := by linarith
        simpa using ((tendsto_rpow_neg_atTop hexp).const_mul (C ^ (1 + 2 * β'))).congr fun t ↦ by
          rw [show -(γ - 1 - 2 * β') = 1 - γ + 2 * β' by ring]
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hpow1.eventually (gt_mem_nhds zero_lt_one))
      obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hpow2.eventually (gt_mem_nhds zero_lt_one))
      obtain ⟨t, ht_ge, ⟨x, y⟩, hne, hxt, herr⟩ := hγ (max (max S₀ 2) (max T₁ T₂))
      have ht_S₀ : S₀ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht_ge
      have ht2 : 2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht_ge
      have ht_T₁ : T₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge
      have ht_T₂ : T₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_ge
      have herr_lt1 : |α * (x : ℝ) - (y : ℝ)| < 1 := lt_of_le_of_lt herr (hT₁ t ht_T₁)
      have hx_ne : x ≠ 0 := by
        intro hx0
        have hy_lt : |(y : ℝ)| < 1 := by simpa [hx0] using herr_lt1
        have hy_int : |y| < 1 := by exact_mod_cast hy_lt
        have hy_b := abs_lt.mp hy_int
        have hy0 : y = 0 := by omega
        exact hne (Prod.ext hx0 hy0)
      have hx_ge1 : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast (Int.one_le_abs hx_ne)
      have hy_le : |(y : ℝ)| ≤ (α + 1) * |(x : ℝ)| := by
        have htri : |(y : ℝ)| - |α * (x : ℝ)| ≤ |α * (x : ℝ) - (y : ℝ)| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        rw [abs_mul, abs_of_pos (by linarith : 0 < α)] at htri
        nlinarith
      let z : Fin 2 → ℝ := pairLatticeVec α δ x y
      have hz_ne : z ≠ 0 := by
        intro h0
        have h0_0 : α * (x : ℝ) - (y : ℝ) = 0 := congr_fun h0 0
        have h0_1 : (x : ℝ) + δ * (y : ℝ) = 0 := congr_fun h0 1
        have hcomb : (1 + α * δ) * (x : ℝ) = 0 := by linear_combination δ * h0_0 + h0_1
        have hxR : (x : ℝ) = 0 := (mul_eq_zero.mp hcomb).resolve_left (by nlinarith)
        exact hx_ne (Int.cast_eq_zero.mp hxR)
      have hz1_le : |z 1| ≤ C * t := by
        simp only [z, pairLatticeVec_one_apply]
        calc |(x : ℝ) + δ * (y : ℝ)| ≤ |(x : ℝ)| + |δ * (y : ℝ)| := abs_add_le _ _
          _ = |(x : ℝ)| + δ * |(y : ℝ)| := by rw [abs_mul, abs_of_pos (by linarith : 0 < δ)]
          _ ≤ |(x : ℝ)| + δ * ((α + 1) * |(x : ℝ)|) := by nlinarith
          _ = C * |(x : ℝ)| := by dsimp [C]; ring
          _ ≤ C * t := mul_le_mul_of_nonneg_left hxt (by linarith)
      let s : ℝ := C * t
      have hs_pos : 0 < s := by dsimp [s]; nlinarith
      refine ⟨s, by dsimp [s]; nlinarith, z, pairLatticeVec_mem α δ x y, hz_ne, ?_, ?_⟩
      · rw [norm_fin_two]
        refine max_le ?_ hz1_le
        simp only [z, pairLatticeVec_zero_apply]; dsimp [s]; nlinarith
      · have hsq_le : geomMeanAbs z ^ 2 ≤ (s ^ (-β')) ^ 2 := by
          rw [geomMeanAbs_sq_two, ← Real.rpow_natCast (s ^ (-β')) 2, ← Real.rpow_mul hs_pos.le]
          simp only [z, pairLatticeVec_zero_apply]
          calc |α * (x : ℝ) - (y : ℝ)| * |z 1|
              ≤ t ^ (-γ) * (C * t) :=
                mul_le_mul herr hz1_le (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
            _ = C * (t ^ (-γ) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = C * t ^ (1 - γ) := by
              rw [← Real.rpow_add (by linarith : 0 < t)]
              congr 2; ring
            _ = (C ^ (1 + 2 * β') * t ^ (1 - γ + 2 * β')) * s ^ (-β' * ((2 : ℕ) : ℝ)) := by
              dsimp [s]
              rw [Real.mul_rpow (by linarith : 0 ≤ C) (by linarith : 0 ≤ t)]
              have hC_pow : C ^ (1 + 2 * β') * C ^ (-β' * ((2 : ℕ) : ℝ)) = C := by
                rw [← Real.rpow_add (by linarith : 0 < C)]
                have he : 1 + 2 * β' + -β' * ((2 : ℕ) : ℝ) = 1 := by push_cast; ring
                rw [he, Real.rpow_one]
              have ht_pow :
                  t ^ (1 - γ + 2 * β') * t ^ (-β' * ((2 : ℕ) : ℝ)) = t ^ (1 - γ) := by
                rw [← Real.rpow_add (by linarith : 0 < t)]
                congr 1; push_cast; ring
              calc C * t ^ (1 - γ)
                  = (C ^ (1 + 2 * β') * C ^ (-β' * ((2 : ℕ) : ℝ))) *
                      (t ^ (1 - γ + 2 * β') * t ^ (-β' * ((2 : ℕ) : ℝ))) := by
                      rw [hC_pow, ht_pow]
                _ = (C ^ (1 + 2 * β') * t ^ (1 - γ + 2 * β')) *
                      (C ^ (-β' * ((2 : ℕ) : ℝ)) * t ^ (-β' * ((2 : ℕ) : ℝ))) := by ring
            _ ≤ 1 * s ^ (-β' * (2 : ℕ)) :=
              mul_le_mul_of_nonneg_right (hT₂ t ht_T₂).le (Real.rpow_nonneg hs_pos.le _)
            _ = s ^ (-β' * (2 : ℕ)) := one_mul _
        nlinarith [geomMeanAbs_nonneg z, Real.rpow_nonneg hs_pos.le (-β')]
    induction hreg : regularDiophantineExponent α using EReal.rec with
    | bot => rw [hreg] at h1; exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe 1))
    | top =>
      have htop_div : ((⊤ : EReal) - 1) / 2 = ⊤ :=
        EReal.top_div_of_pos_ne_top (by norm_num : (0 : EReal) < 2) (EReal.coe_ne_top 2)
      rw [htop_div, top_le_iff]
      apply eq_top_iff.mpr
      by_contra! hlt_top
      induction hL : regularLatticeExponent (pairLattice α δ) using EReal.rec with
      | bot => rw [hL] at h0; exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe 0))
      | top => rw [hL] at hlt_top; exact lt_irrefl ⊤ hlt_top
      | coe b =>
        have hb0 : 0 ≤ b := EReal.coe_le_coe_iff.mp (hL ▸ h0)
        have hlt_reg : (((2 * b + 3 : ℝ)) : EReal) < regularDiophantineExponent α := by
          rw [hreg]; exact EReal.coe_lt_top _
        rw [regularDiophantineExponent_def, lt_sSup_iff] at hlt_reg
        obtain ⟨_, ⟨γ, hγ, rfl⟩, hγ_gt⟩ := hlt_reg
        have hγ_real : 2 * b + 3 < γ := EReal.coe_lt_coe_iff.mp hγ_gt
        have hle := hstep γ hγ (by linarith) (b + 1) (by linarith) (by linarith)
        rw [hL] at hle
        linarith [EReal.coe_le_coe_iff.mp hle]
    | coe r =>
      have hr1 : 1 ≤ r := EReal.coe_le_coe_iff.mp (hreg ▸ h1)
      have hcast : (((r : EReal) - 1) / 2) = (((r - 1) / 2 : ℝ) : EReal) := by
        change (((r : EReal) - ((1 : ℝ) : EReal)) / ((2 : ℝ) : EReal)) = _
        rw [← EReal.coe_sub, ← EReal.coe_div]
      rw [hcast]
      by_cases hr_gt1 : 1 < r
      · by_contra! hlt
        induction hL : regularLatticeExponent (pairLattice α δ) using EReal.rec with
        | bot => rw [hL] at h0; exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe 0))
        | top => rw [hL] at hlt; exact not_top_lt hlt
        | coe b =>
          rw [hL] at hlt
          have hb_lt : b < (r - 1) / 2 := EReal.coe_lt_coe_iff.mp hlt
          have hb0 : 0 ≤ b := EReal.coe_le_coe_iff.mp (hL ▸ h0)
          let β' : ℝ := (b + (r - 1) / 2) / 2
          let r0 : ℝ := 1 + 2 * β' + ((r - 1) / 2 - b) / 2
          have hlt_reg : (r0 : EReal) < regularDiophantineExponent α := by
            rw [hreg]; exact EReal.coe_lt_coe_iff.mpr (by dsimp [r0, β']; linarith)
          rw [regularDiophantineExponent_def, lt_sSup_iff] at hlt_reg
          obtain ⟨_, ⟨γ, hγ, rfl⟩, hγ_gt⟩ := hlt_reg
          have hγ_real : r0 < γ := EReal.coe_lt_coe_iff.mp hγ_gt
          have hle := hstep γ hγ (by dsimp [r0, β'] at *; linarith) β'
            (by dsimp [r0, β'] at *; linarith) (by dsimp [β']; linarith)
          rw [hL] at hle
          have hβ'b : β' ≤ b := EReal.coe_le_coe_iff.mp hle
          dsimp [β'] at hβ'b
          linarith
      · have hr_eq1 : r = 1 := le_antisymm (not_lt.mp hr_gt1) hr1
        simpa [hr_eq1] using h0
  -- Swap symmetry pairLattice η θ = pairLattice θ η in regular exponent.
  have h_swap : regularLatticeExponent (pairLattice η θ) =
      regularLatticeExponent (pairLattice θ η) := by
    rw [regularLatticeExponent_eq_pointwise, regularLatticeExponent_eq_pointwise]
    congr 2; ext γ
    change (∃ᶠ t : ℝ in atTop, _) ↔ (∃ᶠ t : ℝ in atTop, _)
    constructor <;> intro h <;> refine h.mono fun t ⟨z, hzΛ, hzne, hzn, hzp⟩ ↦ ?_
    · obtain ⟨x, y, rfl⟩ := mem_pairLattice_iff.mp hzΛ
      refine ⟨pairLatticeVec θ η y (-x), pairLatticeVec_mem θ η y (-x), ?_, ?_, ?_⟩
      · intro h0
        apply hzne
        ext i; fin_cases i
        · have h1 := congr_fun h0 1
          simp only [pairLatticeVec_one_apply, Pi.zero_apply, Int.cast_neg] at h1
          simp only [Fin.zero_eta, pairLatticeVec_zero_apply, Pi.zero_apply]
          linarith
        · have h00 := congr_fun h0 0
          simp only [pairLatticeVec_zero_apply, Pi.zero_apply, Int.cast_neg] at h00
          simp only [Fin.mk_one, pairLatticeVec_one_apply, Pi.zero_apply]
          linarith
      · rw [norm_fin_two] at hzn ⊢
        have ha : |θ * (y : ℝ) - (-(x : ℝ))| = |(x : ℝ) + θ * (y : ℝ)| := by
          rw [show θ * (y : ℝ) - -(x : ℝ) = (x : ℝ) + θ * (y : ℝ) by ring]
        have hb : |(y : ℝ) + η * (-(x : ℝ))| = |η * (x : ℝ) - (y : ℝ)| := by
          rw [show (y : ℝ) + η * -(x : ℝ) = -(η * (x : ℝ) - (y : ℝ)) by ring, abs_neg]
        simp only [pairLatticeVec_zero_apply, pairLatticeVec_one_apply, Int.cast_neg] at hzn ⊢
        rwa [ha, hb, max_comm]
      · have hsq : geomMeanAbs (pairLatticeVec θ η y (-x)) ^ 2 =
            geomMeanAbs (pairLatticeVec η θ x y) ^ 2 := by
          rw [geomMeanAbs_sq_two, geomMeanAbs_sq_two]
          simp only [pairLatticeVec_zero_apply, pairLatticeVec_one_apply, Int.cast_neg]
          rw [show θ * (y : ℝ) - -(x : ℝ) = (x : ℝ) + θ * (y : ℝ) by ring,
            show (y : ℝ) + η * -(x : ℝ) = -(η * (x : ℝ) - (y : ℝ)) by ring, abs_neg, mul_comm]
        have heq : geomMeanAbs (pairLatticeVec θ η y (-x)) =
            geomMeanAbs (pairLatticeVec η θ x y) := by
          nlinarith [geomMeanAbs_nonneg (pairLatticeVec θ η y (-x)),
            geomMeanAbs_nonneg (pairLatticeVec η θ x y)]
        rwa [heq]
    · obtain ⟨x, y, rfl⟩ := mem_pairLattice_iff.mp hzΛ
      refine ⟨pairLatticeVec η θ y (-x), pairLatticeVec_mem η θ y (-x), ?_, ?_, ?_⟩
      · intro h0
        apply hzne
        ext i; fin_cases i
        · have h1 := congr_fun h0 1
          simp only [pairLatticeVec_one_apply, Pi.zero_apply, Int.cast_neg] at h1
          simp only [Fin.zero_eta, pairLatticeVec_zero_apply, Pi.zero_apply]
          linarith
        · have h00 := congr_fun h0 0
          simp only [pairLatticeVec_zero_apply, Pi.zero_apply, Int.cast_neg] at h00
          simp only [Fin.mk_one, pairLatticeVec_one_apply, Pi.zero_apply]
          linarith
      · rw [norm_fin_two] at hzn ⊢
        have ha : |η * (y : ℝ) - (-(x : ℝ))| = |(x : ℝ) + η * (y : ℝ)| := by
          rw [show η * (y : ℝ) - -(x : ℝ) = (x : ℝ) + η * (y : ℝ) by ring]
        have hb : |(y : ℝ) + θ * (-(x : ℝ))| = |θ * (x : ℝ) - (y : ℝ)| := by
          rw [show (y : ℝ) + θ * -(x : ℝ) = -(θ * (x : ℝ) - (y : ℝ)) by ring, abs_neg]
        simp only [pairLatticeVec_zero_apply, pairLatticeVec_one_apply, Int.cast_neg] at hzn ⊢
        rwa [ha, hb, max_comm]
      · have hsq : geomMeanAbs (pairLatticeVec η θ y (-x)) ^ 2 =
            geomMeanAbs (pairLatticeVec θ η x y) ^ 2 := by
          rw [geomMeanAbs_sq_two, geomMeanAbs_sq_two]
          simp only [pairLatticeVec_zero_apply, pairLatticeVec_one_apply, Int.cast_neg]
          rw [show η * (y : ℝ) - -(x : ℝ) = (x : ℝ) + η * (y : ℝ) by ring,
            show (y : ℝ) + θ * -(x : ℝ) = -(θ * (x : ℝ) - (y : ℝ)) by ring, abs_neg, mul_comm]
        have heq : geomMeanAbs (pairLatticeVec η θ y (-x)) =
            geomMeanAbs (pairLatticeVec θ η x y) := by
          nlinarith [geomMeanAbs_nonneg (pairLatticeVec η θ y (-x)),
            geomMeanAbs_nonneg (pairLatticeVec θ η x y)]
        rwa [heq]
  apply le_antisymm
  · rw [regularLatticeExponent_eq_pointwise]
    refine erealSup_le fun β hβ ↦ ?_
    by_cases hβ0 : β ≤ 0
    · have h0_rhs : (0 : EReal) ≤
          (max (regularDiophantineExponent θ) (regularDiophantineExponent η) - 1) / 2 := by
        have hmono := ereal_sub_one_div_two_mono le_rfl h1_max
        have h0_eq : ((1 : EReal) - 1) / 2 = 0 := by
          change (((1 : ℝ) : EReal) - ((1 : ℝ) : EReal)) / ((2 : ℝ) : EReal) = ((0 : ℝ) : EReal)
          rw [← EReal.coe_sub, ← EReal.coe_div]
          norm_num
        rwa [h0_eq] at hmono
      exact le_trans (EReal.coe_le_coe_iff.mpr hβ0) h0_rhs
    · have hβ0' : 0 < β := lt_of_not_ge hβ0
      have hpow_lim : Tendsto (fun t : ℝ ↦ t ^ (-β)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hβ0'
      have h_union : ∃ᶠ t : ℝ in atTop,
          (∃ x y : ℤ, ¬(x = 0 ∧ y = 0) ∧ |θ * (x : ℝ) - (y : ℝ)| < 1 / 2 ∧
            ‖pairLatticeVec θ η x y‖ ≤ t ∧ geomMeanAbs (pairLatticeVec θ η x y) ≤ t ^ (-β)) ∨
          (∃ x y : ℤ, ¬(x = 0 ∧ y = 0) ∧ |η * (x : ℝ) - (y : ℝ)| < 1 / 2 ∧
            ‖pairLatticeVec η θ x y‖ ≤ t ∧ geomMeanAbs (pairLatticeVec η θ x y) ≤ t ^ (-β)) := by
        refine (hβ.and_eventually
          (hpow_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).mono ?_
        rintro t ⟨⟨z, hzΛ, hzne, hzn, hzp⟩, ht_half⟩
        obtain ⟨x, y, rfl⟩ := mem_pairLattice_iff.mp hzΛ
        have hxy : ¬(x = 0 ∧ y = 0) := by
          rintro ⟨rfl, rfl⟩
          apply hzne; ext i; fin_cases i <;> simp
        by_cases hle : |pairLatticeVec θ η x y 0| ≤ |pairLatticeVec θ η x y 1|
        · left
          have h0_lt : |θ * (x : ℝ) - (y : ℝ)| < 1 / 2 := by
            have hsq :
                |pairLatticeVec θ η x y 0| ^ 2 ≤ geomMeanAbs (pairLatticeVec θ η x y) ^ 2 := by
              rw [geomMeanAbs_sq_two, sq]; exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
            have h1 : |pairLatticeVec θ η x y 0| ≤ geomMeanAbs (pairLatticeVec θ η x y) := by
              nlinarith [abs_nonneg (pairLatticeVec θ η x y 0),
                geomMeanAbs_nonneg (pairLatticeVec θ η x y)]
            simpa using lt_of_le_of_lt h1 (lt_of_le_of_lt hzp ht_half)
          exact ⟨x, y, hxy, h0_lt, hzn, hzp⟩
        · right
          have hgt : |pairLatticeVec θ η x y 1| < |pairLatticeVec θ η x y 0| := lt_of_not_ge hle
          have h1_lt : |η * (y : ℝ) - (-(x : ℝ))| < 1 / 2 := by
            have hsq :
                |pairLatticeVec θ η x y 1| ^ 2 ≤ geomMeanAbs (pairLatticeVec θ η x y) ^ 2 := by
              rw [geomMeanAbs_sq_two, sq]; exact mul_le_mul_of_nonneg_right hgt.le (abs_nonneg _)
            have h1 : |pairLatticeVec θ η x y 1| ≤ geomMeanAbs (pairLatticeVec θ η x y) := by
              nlinarith [abs_nonneg (pairLatticeVec θ η x y 1),
                geomMeanAbs_nonneg (pairLatticeVec θ η x y)]
            have hrew : |η * (y : ℝ) - (-(x : ℝ))| = |pairLatticeVec θ η x y 1| := by
              simp only [pairLatticeVec_one_apply]
              rw [show η * (y : ℝ) - -(x : ℝ) = (x : ℝ) + η * (y : ℝ) by ring]
            rw [hrew]
            exact lt_of_le_of_lt h1 (lt_of_le_of_lt hzp ht_half)
          have hzn' : ‖pairLatticeVec η θ y (-x)‖ ≤ t := by
            rw [norm_fin_two] at hzn ⊢
            have ha : |η * (y : ℝ) - (-(x : ℝ))| = |(x : ℝ) + η * (y : ℝ)| := by
              rw [show η * (y : ℝ) - -(x : ℝ) = (x : ℝ) + η * (y : ℝ) by ring]
            have hb : |(y : ℝ) + θ * (-(x : ℝ))| = |θ * (x : ℝ) - (y : ℝ)| := by
              rw [show (y : ℝ) + θ * -(x : ℝ) = -(θ * (x : ℝ) - (y : ℝ)) by ring, abs_neg]
            simp only [pairLatticeVec_zero_apply, pairLatticeVec_one_apply, Int.cast_neg] at hzn ⊢
            rwa [ha, hb, max_comm]
          have hzp' : geomMeanAbs (pairLatticeVec η θ y (-x)) ≤ t ^ (-β) := by
            have hsq : geomMeanAbs (pairLatticeVec η θ y (-x)) ^ 2 =
                geomMeanAbs (pairLatticeVec θ η x y) ^ 2 := by
              rw [geomMeanAbs_sq_two, geomMeanAbs_sq_two]
              simp only [pairLatticeVec_zero_apply, pairLatticeVec_one_apply, Int.cast_neg]
              rw [show η * (y : ℝ) - -(x : ℝ) = (x : ℝ) + η * (y : ℝ) by ring,
                show (y : ℝ) + θ * -(x : ℝ) = -(θ * (x : ℝ) - (y : ℝ)) by ring, abs_neg, mul_comm]
            have heq : geomMeanAbs (pairLatticeVec η θ y (-x)) =
                geomMeanAbs (pairLatticeVec θ η x y) := by
              nlinarith [geomMeanAbs_nonneg (pairLatticeVec η θ y (-x)),
                geomMeanAbs_nonneg (pairLatticeVec θ η x y)]
            rwa [heq]
          exact ⟨y, -x, fun h0 ↦ hxy ⟨neg_eq_zero.mp h0.2, h0.1⟩,
            by simpa using h1_lt, hzn', hzp'⟩
      have h2β1_le : (((2 * β + 1 : ℝ)) : EReal) ≤
          max (regularDiophantineExponent θ) (regularDiophantineExponent η) := by
        rcases frequently_or_distrib.mp h_union with h1 | h2
        · exact le_trans (two_mul_add_one_le_regular_of_pairLattice_branch hθ hη hβ0' h1)
            (le_max_left _ _)
        · exact le_trans (two_mul_add_one_le_regular_of_pairLattice_branch hη hθ hβ0' h2)
            (le_max_right _ _)
      have hmono := ereal_sub_one_div_two_mono
        (EReal.coe_le_coe_iff.mpr (by linarith : (1 : ℝ) ≤ 2 * β + 1)) h2β1_le
      have hsimp : ((((2 * β + 1 : ℝ)) : EReal) - 1) / 2 = (β : EReal) := by
        change (((2 * β + 1 : ℝ) : EReal) - ((1 : ℝ) : EReal)) / ((2 : ℝ) : EReal) = _
        rw [← EReal.coe_sub, ← EReal.coe_div]
        congr 1
        ring
      rwa [hsimp] at hmono
  · rcases le_total (regularDiophantineExponent θ) (regularDiophantineExponent η) with hle | hle
    · rw [max_eq_right hle, ← h_swap]
      exact h_from_first η θ hη hθ
    · rw [max_eq_left hle]
      exact h_from_first θ η hθ hη

/-- **Equation (5)** (`\label{eq:omega_La_vs_no_maximum}`, `weak_exp_real_number.tex:L376`):
for every $\theta > 1$, $\omega(\Lambda_\theta) = \frac{\omega(\theta) - 1}{2}$. -/
theorem regularLatticeExponent_thetaLattice {θ : ℝ} (hθ : 1 < θ) :
    regularLatticeExponent (thetaLattice θ) = (regularDiophantineExponent θ - 1) / 2 := by
  rw [thetaLattice_def, regularLatticeExponent_pairLattice hθ hθ, max_self]

end Papers.arxiv_2507_03554
