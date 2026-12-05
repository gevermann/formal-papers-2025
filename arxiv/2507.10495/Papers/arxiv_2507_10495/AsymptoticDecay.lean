module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On bow-up
   conditions for systems of higher order differential inequalities", arXiv:2507.10495,
   https://arxiv.org/abs/2507.10495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10495.Defs
public import Papers.arxiv_2507_10495.CutoffAndApriori
public import Papers.arxiv_2507_10495.SlowVariation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Asymptotic Decay of Normalized Ball Means (Lemmas 3.4 and 3.5)

This module formalizes symmetry transfer for the system `(1.1)` (`1 ↔ 2`) and proves Lemmas 3.4
and 3.5 from A. A. Kon'kov and A. E. Shishkov (`arXiv:2507.10495`, Section 3): under the
large-scale integrability condition `(2.1)` (`T2.1.1`) or its symmetric counterpart `(2.5)`
(`R2.1.1`), the normalized `L¹` ball averages of any non-trivial weak solution vanish as
`R → ∞`.

## Main declarations

- **Symmetry transfer (`1 ↔ 2`)**:
  `Papers.arxiv_2507_10495.HasLinearCaratheodoryBound.symm`,
  `Papers.arxiv_2507_10495.IsWeakSolution.symm`,
  `Papers.arxiv_2507_10495.HasAsymptoticBounds.symm`,
  `Papers.arxiv_2507_10495.IsTrivialSolution.symm`.
- **Lemma 3.4 (`(3.8)` / `L3.4.1`)**:
  `Papers.arxiv_2507_10495.lemma_3_4`,
  `Papers.arxiv_2507_10495.tendsto_ballMeanNorm_left_of_largeScaleIntegralFinite`.
- **Lemma 3.5 (`L3.5`)**:
  `Papers.arxiv_2507_10495.lemma_3_5`,
  `Papers.arxiv_2507_10495.tendsto_ballMeanNorm_right_of_largeScaleIntegralFinite`.

## Source correspondence

- Lemma 3.4 (`(3.8)` / `L3.4.1`): `lemma_3_4`,
  `tendsto_ballMeanNorm_left_of_largeScaleIntegralFinite`.
- Lemma 3.5 (`L3.5`): `lemma_3_5`, `tendsto_ballMeanNorm_right_of_largeScaleIntegralFinite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10495

open MeasureTheory Metric Set Filter

section Symmetry

/-- Swapping indices `1 ↔ 2` preserves `HasLinearCaratheodoryBound`. -/
theorem HasLinearCaratheodoryBound.symm {n m₁ m₂ : ℕ}
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A) :
    HasLinearCaratheodoryBound n m₂ m₁ b a A :=
  ⟨hab.1, hab.2.2.1, hab.2.1, hab.2.2.2.mono fun _ hx ζ ↦ ⟨(hx ζ).2, (hx ζ).1⟩⟩

/-- Swapping indices `1 ↔ 2` preserves `IsWeakSolution`. -/
theorem IsWeakSolution.symm {n m₁ m₂ : ℕ}
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂) :
    IsWeakSolution n m₂ m₁ b a f₂ f₁ u₂ u₁ :=
  ⟨hsol.2.1, hsol.1, hsol.2.2.2.1, hsol.2.2.1, hsol.2.2.2.2.2, hsol.2.2.2.2.1⟩

/-- Swapping indices `1 ↔ 2` preserves `HasAsymptoticBounds`. -/
theorem HasAsymptoticBounds.symm {f₁ f₂ : ℝ → ℝ} {lam₁ lam₂ mu₁ mu₂ : ℝ}
    {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂) :
    HasAsymptoticBounds f₂ f₁ lam₂ lam₁ mu₂ mu₁ g₂ g₁ h₂ h₁ := by
  obtain ⟨hl1, hl2, hm1, hm2, hg1p, hg2p, hg1m, hg2m, hg1c, hg2c,
    hh1p, hh2p, hh1m, hh2m, hh1c, hh2c, hfl1, hfl2, hfs1, hfs2,
    hgl1, hgl2, hhl1, hhl2⟩ := hb
  exact ⟨hl2, hl1, hm2, hm1, hg2p, hg1p, hg2m, hg1m, hg2c, hg1c,
    hh2p, hh1p, hh2m, hh1m, hh2c, hh1c, hfl2, hfl1, hfs2, hfs1,
    hgl2, hgl1, hhl2, hhl1⟩

/-- Swapping indices `1 ↔ 2` preserves `IsTrivialSolution`. -/
theorem IsTrivialSolution.symm {n : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (htriv : IsTrivialSolution u₁ u₂) :
    IsTrivialSolution u₂ u₁ :=
  ⟨htriv.2, htriv.1⟩

end Symmetry

section Lemma34Helpers

private lemma unit_ball_const_pos (n : ℕ) :
    0 < Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
  have hden : 0 < (n : ℝ) / 2 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n) (Real.Gamma_pos_of_pos hden)

private lemma volume_real_ball_two_mul_eq {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) =
      (2 : ℝ) ^ n * (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) * R ^ n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin]
  have h1 : (0 : ℝ) ≤ (2 * R) ^ n := pow_nonneg (by positivity) n
  have h2 : (0 : ℝ) ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) :=
    (unit_ball_const_pos n).le
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul h1,
    ENNReal.toReal_ofReal (mul_nonneg h1 h2), mul_pow]
  ring

private lemma ballMeanNorm_monotoneOn {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_loc : LocallyIntegrable u volume) (R : ℝ) :
    MonotoneOn (ballMeanNorm n u R) (Set.Ici 0) := by
  intro r₁ _ r₂ _ hr₁₂
  rw [ballMeanNorm_def, ballMeanNorm_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
  have hint_r₂ : IntegrableOn (fun x ↦ |u x|)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂) volume :=
    ((hu_loc.integrableOn_isCompact (isCompact_closedBall 0 r₂)).mono_set
      Metric.ball_subset_closedBall).norm
  exact setIntegral_mono_set hint_r₂ (ae_of_all _ fun _ ↦ abs_nonneg _)
    (ae_of_all _ fun _ hx ↦ Metric.ball_subset_ball hr₁₂ hx)

/-- Large-radius threshold `R₀ ≥ R₁` ensuring `(I₁ R) ^ (-ε) / (1 - 2 ^ (-ε)) ≤ R / 2`
for all `R ≥ R₀` when `0 < ε` and `ε * n < 1`. -/
private lemma exists_rpow_threshold_ballMeanNorm {n : ℕ} (hn : 1 ≤ n)
    {u₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁_loc : LocallyIntegrable u₁ volume)
    {R₁ ε : ℝ} (hR₁ : 0 < R₁) (hε_pos : 0 < ε) (hε_n : ε * (n : ℝ) < 1)
    (hI₁_pos : 0 < ballMeanNorm n u₁ R₁ R₁) :
    ∃ R₀ : ℝ, R₁ ≤ R₀ ∧ 0 < R₀ ∧ ∀ R ≥ R₀,
      0 < ballMeanNorm n u₁ R R ∧
      (ballMeanNorm n u₁ R R) ^ (-ε) / (1 - (2 : ℝ) ^ (-ε)) ≤ R / 2 := by
  let ω : ℝ := Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
  have hω_pos : 0 < ω := unit_ball_const_pos n
  let E₁₀ : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁, |u₁ x|
  have hE₁₀_pos : 0 < E₁₀ := by
    rw [ballMeanNorm_def] at hI₁_pos
    exact pos_of_mul_pos_right hI₁_pos (inv_nonneg.mpr measureReal_nonneg)
  let c₁ : ℝ := E₁₀ / ((2 : ℝ) ^ n * ω)
  have hc₁_pos : 0 < c₁ := by positivity
  have hq_lt_one : (2 : ℝ) ^ (-ε) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hε_pos)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-ε) := sub_pos.mpr hq_lt_one
  let C_ε : ℝ := c₁ ^ (-ε) / (1 - (2 : ℝ) ^ (-ε))
  have hC_ε_pos : 0 < C_ε := div_pos (Real.rpow_pos_of_pos hc₁_pos _) hden_pos
  have hexp_pos : 0 < 1 - ε * (n : ℝ) := sub_pos.mpr hε_n
  have htendsto : Tendsto (fun R : ℝ ↦ R ^ (1 - ε * (n : ℝ))) atTop atTop :=
    tendsto_rpow_atTop hexp_pos
  have hev := Filter.tendsto_atTop.mp htendsto (2 * C_ε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₂, hR₂⟩ := hev
  refine ⟨max R₁ R₂, le_max_left _ _, lt_of_lt_of_le hR₁ (le_max_left _ _), ?_⟩
  intro R hR
  have hR_ge_R₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR_ge_R₂ : R₂ ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := lt_of_lt_of_le hR₁ hR_ge_R₁
  have habs_int : IntegrableOn (fun x ↦ |u₁ x|)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume :=
    ((hu₁_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall).norm
  have hE_mono : E₁₀ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, |u₁ x| :=
    setIntegral_mono_set habs_int (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun _ hx ↦ Metric.ball_subset_ball hR_ge_R₁ hx)
  have hvol_eq : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) =
      (2 : ℝ) ^ n * ω * R ^ n := volume_real_ball_two_mul_eq hn hR_pos
  have hlow : c₁ * R ^ (-(n : ℝ)) ≤ ballMeanNorm n u₁ R R := by
    rw [ballMeanNorm_def, hvol_eq]
    have hrew : c₁ * R ^ (-(n : ℝ)) = ((2 : ℝ) ^ n * ω * R ^ n)⁻¹ * E₁₀ := by
      dsimp [c₁]
      rw [Real.rpow_neg hR_pos.le, Real.rpow_natCast]
      field_simp [(by positivity : (2 : ℝ) ^ n * ω * R ^ n ≠ 0)]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hE_mono (by positivity)
  have hlow_pos : 0 < c₁ * R ^ (-(n : ℝ)) :=
    mul_pos hc₁_pos (Real.rpow_pos_of_pos hR_pos _)
  refine ⟨lt_of_lt_of_le hlow_pos hlow, ?_⟩
  have hrpow_le :
      (ballMeanNorm n u₁ R R) ^ (-ε) ≤ C_ε * (1 - (2 : ℝ) ^ (-ε)) * R ^ (ε * (n : ℝ)) := by
    calc
      (ballMeanNorm n u₁ R R) ^ (-ε)
        ≤ (c₁ * R ^ (-(n : ℝ))) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos hlow_pos hlow (neg_nonpos.mpr hε_pos.le)
      _ = c₁ ^ (-ε) * (R ^ (-(n : ℝ))) ^ (-ε) :=
          Real.mul_rpow hc₁_pos.le (Real.rpow_nonneg hR_pos.le _)
      _ = c₁ ^ (-ε) * R ^ (ε * (n : ℝ)) := by
          rw [← Real.rpow_mul hR_pos.le, neg_mul_neg, mul_comm (n : ℝ) ε, mul_comm]
      _ = C_ε * (1 - (2 : ℝ) ^ (-ε)) * R ^ (ε * (n : ℝ)) := by
          dsimp [C_ε]
          rw [div_mul_cancel₀ _ hden_pos.ne']
  have hR_bound : C_ε * R ^ (ε * (n : ℝ)) ≤ R / 2 := by
    have h1 : 2 * C_ε ≤ R ^ (1 - ε * (n : ℝ)) := hR₂ R hR_ge_R₂
    have h2 : R ^ (1 - ε * (n : ℝ)) * R ^ (ε * (n : ℝ)) = R := by
      rw [← Real.rpow_add hR_pos, sub_add_cancel, Real.rpow_one]
    have h3 : 2 * C_ε * R ^ (ε * (n : ℝ)) ≤ R := by
      calc
        2 * C_ε * R ^ (ε * (n : ℝ))
          ≤ R ^ (1 - ε * (n : ℝ)) * R ^ (ε * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hR_pos.le _)
        _ = R := h2
    linarith
  rw [div_le_iff₀ hden_pos]
  calc
    (ballMeanNorm n u₁ R R) ^ (-ε)
      ≤ C_ε * (1 - (2 : ℝ) ^ (-ε)) * R ^ (ε * (n : ℝ)) := hrpow_le
    _ = (C_ε * R ^ (ε * (n : ℝ))) * (1 - (2 : ℝ) ^ (-ε)) := by ring
    _ ≤ (R / 2) * (1 - (2 : ℝ) ^ (-ε)) := mul_le_mul_of_nonneg_right hR_bound hden_pos.le

/-- Differential-difference step `(3.11)` (`PL3.4.1`) on an interval `[a, b] ⊆ [R, 2 R]`. -/
private lemma dyadic_step_extendG_bound {n m₁ m₂ : ℕ}
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hf₁_large : ∀ ζ : ℝ, 1 ≤ ζ → ζ ^ lam₁ * g₁ ζ ≤ f₁ ζ)
    (hf₂_large : ∀ ζ : ℝ, 1 ≤ ζ → ζ ^ lam₂ * g₂ ζ ≤ f₂ ζ)
    (hG₂_pos : ∀ ζ : ℝ, 0 < ζ → 0 < extendG f₂ g₂ lam₂ ζ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁_loc : LocallyIntegrable u₁ volume)
    {C₁ C₂ R a b : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hR : 0 < R) (hRa : R ≤ a) (hab : a < b) (hbR : b ≤ 2 * R)
    (hIa_pos : 0 < ballMeanNorm n u₁ R a)
    (h32_left : ∀ r₁ r₂ : ℝ, 0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      C₁ * (r₂ - r₁) ^ m₁ * f₁ (ballMeanNorm n u₂ R r₁) ≤
        ballMeanNorm n u₁ R r₂ - ballMeanNorm n u₁ R r₁)
    (h32_right : ∀ r₁ r₂ : ℝ, 0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      C₂ * (r₂ - r₁) ^ m₂ * f₂ (ballMeanNorm n u₁ R r₁) ≤
        ballMeanNorm n u₂ R r₂ - ballMeanNorm n u₂ R r₁) :
    let σ : ℝ := C₂ * (1 / 2 : ℝ) ^ m₂
    let C₄ : ℝ := C₁ * (1 / 2 : ℝ) ^ m₁ * σ ^ lam₁
    C₄ * (b - a) ^ ((m₁ : ℝ) + lam₁ * (m₂ : ℝ)) *
      (ballMeanNorm n u₁ R a) ^ (lam₁ * lam₂) *
      (extendG f₂ g₂ lam₂ (ballMeanNorm n u₁ R a)) ^ lam₁ *
      extendG f₁ g₁ lam₁
        (σ * (b - a) ^ m₂ * (ballMeanNorm n u₁ R a) ^ lam₂ *
          extendG f₂ g₂ lam₂ (ballMeanNorm n u₁ R a)) ≤
      ballMeanNorm n u₁ R b - ballMeanNorm n u₁ R a := by
  intro σ C₄
  let I₁ : ℝ → ℝ := ballMeanNorm n u₁ R
  let I₂ : ℝ → ℝ := ballMeanNorm n u₂ R
  let G₁ : ℝ → ℝ := extendG f₁ g₁ lam₁
  let G₂ : ℝ → ℝ := extendG f₂ g₂ lam₂
  let ρ : ℝ := (b + a) / 2
  have haρ : a < ρ := by dsimp [ρ]; linarith
  have hρb : ρ < b := by dsimp [ρ]; linarith
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hstep_right : σ * (b - a) ^ m₂ * f₂ (I₁ a) ≤ I₂ ρ := by
    have h1 := h32_right a ρ hR hRa haρ (hρb.le.trans hbR)
    have hdiff : ρ - a = (1 / 2 : ℝ) * (b - a) := by dsimp [ρ]; ring
    rw [hdiff, mul_pow] at h1
    have hrew : σ * (b - a) ^ m₂ * f₂ (I₁ a) =
        C₂ * ((1 / 2 : ℝ) ^ m₂ * (b - a) ^ m₂) * f₂ (I₁ a) := by
      dsimp [σ]
      ring
    rw [hrew]
    linarith [ballMeanNorm_nonneg n u₂ R a]
  have hstep_left : C₁ * (1 / 2 : ℝ) ^ m₁ * (b - a) ^ m₁ * f₁ (I₂ ρ) ≤ I₁ b - I₁ a := by
    have h1 := h32_left ρ b hR (hRa.trans haρ.le) hρb hbR
    have hdiff : b - ρ = (1 / 2 : ℝ) * (b - a) := by dsimp [ρ]; ring
    rw [hdiff, mul_pow] at h1
    have hI₁_mono : I₁ a ≤ I₁ ρ :=
      ballMeanNorm_monotoneOn hu₁_loc R
        (mem_Ici.mpr (hR.le.trans hRa))
        (mem_Ici.mpr (hR.le.trans (hRa.trans haρ.le))) haρ.le
    linarith
  have hG₂_bound : (I₁ a) ^ lam₂ * G₂ (I₁ a) ≤ f₂ (I₁ a) :=
    rpow_mul_extendG_le hf₂ hf₂_large hIa_pos
  let arg : ℝ := σ * (b - a) ^ m₂ * (I₁ a) ^ lam₂ * G₂ (I₁ a)
  have harg_pos : 0 < arg := by
    dsimp [arg]
    exact mul_pos (mul_pos (mul_pos hσ_pos (pow_pos hba_pos m₂))
      (Real.rpow_pos_of_pos hIa_pos lam₂)) (hG₂_pos (I₁ a) hIa_pos)
  have harg_le_I₂ : arg ≤ I₂ ρ := by
    calc
      arg = σ * (b - a) ^ m₂ * ((I₁ a) ^ lam₂ * G₂ (I₁ a)) := by
          dsimp [arg]
          ring
      _ ≤ σ * (b - a) ^ m₂ * f₂ (I₁ a) :=
          mul_le_mul_of_nonneg_left hG₂_bound (by positivity)
      _ ≤ I₂ ρ := hstep_right
  have hf₁_mono : f₁ arg ≤ f₁ (I₂ ρ) :=
    hf₁.monotoneOn (mem_Ici.mpr harg_pos.le) (mem_Ici.mpr (harg_pos.le.trans harg_le_I₂))
      harg_le_I₂
  have hG₁_bound : arg ^ lam₁ * G₁ arg ≤ f₁ arg :=
    rpow_mul_extendG_le hf₁ hf₁_large harg_pos
  have harg_pow : arg ^ lam₁ =
      σ ^ lam₁ * (b - a) ^ (lam₁ * (m₂ : ℝ)) * (I₁ a) ^ (lam₁ * lam₂) * (G₂ (I₁ a)) ^ lam₁ := by
    dsimp [arg]
    rw [Real.mul_rpow (by positivity) (hG₂_pos (I₁ a) hIa_pos).le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hIa_pos.le _),
      Real.mul_rpow hσ_pos.le (pow_nonneg hba_pos.le m₂),
      ← Real.rpow_natCast (b - a) m₂, ← Real.rpow_mul hba_pos.le,
      ← Real.rpow_mul hIa_pos.le, mul_comm (m₂ : ℝ) lam₁, mul_comm lam₂ lam₁]
  have hba_pow : (b - a) ^ m₁ * (b - a) ^ (lam₁ * (m₂ : ℝ)) =
      (b - a) ^ ((m₁ : ℝ) + lam₁ * (m₂ : ℝ)) := by
    rw [← Real.rpow_natCast (b - a) m₁, ← Real.rpow_add hba_pos]
  calc
    C₄ * (b - a) ^ ((m₁ : ℝ) + lam₁ * (m₂ : ℝ)) *
        (I₁ a) ^ (lam₁ * lam₂) * (G₂ (I₁ a)) ^ lam₁ * G₁ arg
      = C₁ * (1 / 2 : ℝ) ^ m₁ * ((b - a) ^ m₁ * (b - a) ^ (lam₁ * (m₂ : ℝ))) *
          σ ^ lam₁ * (I₁ a) ^ (lam₁ * lam₂) * (G₂ (I₁ a)) ^ lam₁ * G₁ arg := by
        dsimp [C₄]
        rw [hba_pow]
        ring
    _ = C₁ * (1 / 2 : ℝ) ^ m₁ * (b - a) ^ m₁ * (arg ^ lam₁ * G₁ arg) := by
        rw [harg_pow]
        ring
    _ ≤ C₁ * (1 / 2 : ℝ) ^ m₁ * (b - a) ^ m₁ * f₁ (I₂ ρ) :=
        mul_le_mul_of_nonneg_left (hG₁_bound.trans hf₁_mono) (by positivity)
    _ ≤ I₁ b - I₁ a := hstep_left

/-- Continuity on `(0, ∞)` of the decay comparison integrand in Lemma 3.4. -/
private lemma continuousOn_decayIntegrand'
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hf₁_large : ∀ ζ : ℝ, 1 ≤ ζ → ζ ^ lam₁ * g₁ ζ ≤ f₁ ζ)
    (hf₂_large : ∀ ζ : ℝ, 1 ≤ ζ → ζ ^ lam₂ * g₂ ζ ≤ f₂ ζ)
    (hg₁_cont : ContinuousOn g₁ (Set.Ici 1))
    (hg₂_cont : ContinuousOn g₂ (Set.Ici 1))
    (hG₁_pos : ∀ ζ : ℝ, 0 < ζ → 0 < extendG f₁ g₁ lam₁ ζ)
    (hG₂_pos : ∀ ζ : ℝ, 0 < ζ → 0 < extendG f₂ g₂ lam₂ ζ)
    {σ exp₁ exp₂ exp₃ exp₄ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    ContinuousOn
      (fun ζ : ℝ ↦
        (ζ ^ exp₁ *
          extendG f₁ g₁ lam₁ (σ * (ζ / 2) ^ exp₂ * c) *
          (extendG f₂ g₂ lam₂ (ζ / 2)) ^ lam₁) ^ exp₃ *
          ζ ^ exp₄)
      (Set.Ioi 0) := by
  have hG₁_cont : ContinuousOn (extendG f₁ g₁ lam₁) (Set.Ioi 0) :=
    continuousOn_extendG hf₁ hg₁_cont (hf₁_large 1 le_rfl)
  have hG₂_cont : ContinuousOn (extendG f₂ g₂ lam₂) (Set.Ioi 0) :=
    continuousOn_extendG hf₂ hg₂_cont (hf₂_large 1 le_rfl)
  intro ζ hζ
  have hζ_pos : 0 < ζ := mem_Ioi.mp hζ
  have hhalf_pos : 0 < ζ / 2 := half_pos hζ_pos
  have hhalf_cont : ContinuousWithinAt (fun t : ℝ ↦ t / 2) (Set.Ioi 0) ζ :=
    (continuousAt_id.div_const 2).continuousWithinAt
  have harg_cont : ContinuousWithinAt (fun t : ℝ ↦ σ * (t / 2) ^ exp₂ * c) (Set.Ioi 0) ζ := by
    refine (continuousWithinAt_const.mul ?_).mul continuousWithinAt_const
    exact hhalf_cont.rpow_const (Or.inl hhalf_pos.ne')
  have harg_pos : 0 < σ * (ζ / 2) ^ exp₂ * c :=
    mul_pos (mul_pos hσ (Real.rpow_pos_of_pos hhalf_pos exp₂)) hc
  have hG₁_comp : ContinuousWithinAt
      (fun t : ℝ ↦ extendG f₁ g₁ lam₁ (σ * (t / 2) ^ exp₂ * c)) (Set.Ioi 0) ζ :=
    ContinuousWithinAt.comp (g := extendG f₁ g₁ lam₁) (f := fun t : ℝ ↦ σ * (t / 2) ^ exp₂ * c)
      (hG₁_cont _ (mem_Ioi.mpr harg_pos)) harg_cont fun t ht ↦
        mem_Ioi.mpr
          (mul_pos (mul_pos hσ (Real.rpow_pos_of_pos (half_pos (mem_Ioi.mp ht)) exp₂)) hc)
  have hG₂_comp : ContinuousWithinAt
      (fun t : ℝ ↦ (extendG f₂ g₂ lam₂ (t / 2)) ^ lam₁) (Set.Ioi 0) ζ := by
    have h1 : ContinuousWithinAt (fun t : ℝ ↦ extendG f₂ g₂ lam₂ (t / 2)) (Set.Ioi 0) ζ :=
      ContinuousWithinAt.comp (g := extendG f₂ g₂ lam₂) (f := fun t : ℝ ↦ t / 2)
        (hG₂_cont _ (mem_Ioi.mpr hhalf_pos)) hhalf_cont
        fun t ht ↦ mem_Ioi.mpr (half_pos (mem_Ioi.mp ht))
    exact h1.rpow_const (Or.inl (hG₂_pos (ζ / 2) hhalf_pos).ne')
  have hbase_cont : ContinuousWithinAt
      (fun t : ℝ ↦
        t ^ exp₁ * extendG f₁ g₁ lam₁ (σ * (t / 2) ^ exp₂ * c) *
          (extendG f₂ g₂ lam₂ (t / 2)) ^ lam₁) (Set.Ioi 0) ζ :=
    ((continuousWithinAt_id.rpow_const (Or.inl hζ_pos.ne')).mul hG₁_comp).mul hG₂_comp
  have hbase_pos : 0 <
      ζ ^ exp₁ * extendG f₁ g₁ lam₁ (σ * (ζ / 2) ^ exp₂ * c) *
        (extendG f₂ g₂ lam₂ (ζ / 2)) ^ lam₁ :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hζ_pos exp₁) (hG₁_pos _ harg_pos))
      (Real.rpow_pos_of_pos (hG₂_pos (ζ / 2) hhalf_pos) lam₁)
  exact (hbase_cont.rpow_const (Or.inl hbase_pos.ne')).mul
    (continuousWithinAt_id.rpow_const (Or.inl hζ_pos.ne'))

/-- Dyadic interval integral bound `(3.15)` for an index `i ∈ Ξ₂`. -/
private lemma integral_Ioc_decayIntegrand_ge
    {f₁ f₂ : ℝ → ℝ}
    {lam₁ lam₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hlam₁ : 1 ≤ lam₁) (hlam₂ : 1 ≤ lam₂)
    (hG₁_pos : ∀ ζ : ℝ, 0 < ζ → 0 < extendG f₁ g₁ lam₁ ζ)
    (hG₂_pos : ∀ ζ : ℝ, 0 < ζ → 0 < extendG f₂ g₂ lam₂ ζ)
    (hG₁_mono : MonotoneOn (extendG f₁ g₁ lam₁) (Set.Ioi 0))
    (hG₂_mono : MonotoneOn (extendG f₂ g₂ lam₂) (Set.Ioi 0))
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {C₄ σ ε IR ai bi dr : ℝ}
    (hC₄ : 0 < C₄) (hσ : 0 < σ) (hε_m₂ : ε * (m₂ : ℝ) < lam₂)
    (hIR_pos : 0 < IR) (hIR_le_ai : IR ≤ ai)
    (hai_le_bi : ai ≤ bi) (hbi_le_2ai : bi ≤ 2 * ai)
    (hdr_pos : 0 < dr) (hdr_ge : ai ^ (-ε) ≤ dr)
    (hstep :
      C₄ * dr ^ ((m₁ : ℝ) + lam₁ * (m₂ : ℝ)) *
        ai ^ (lam₁ * lam₂) * (extendG f₂ g₂ lam₂ ai) ^ lam₁ *
        extendG f₁ g₁ lam₁ (σ * dr ^ m₂ * ai ^ lam₂ * extendG f₂ g₂ lam₂ ai) ≤ bi - ai)
    {Φ : ℝ → ℝ}
    (hΦ_eq : ∀ ζ : ℝ,
      Φ ζ =
        (ζ ^ (lam₁ * lam₂) *
          extendG f₁ g₁ lam₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * extendG f₂ g₂ lam₂ IR) *
          (extendG f₂ g₂ lam₂ (ζ / 2)) ^ lam₁) ^ (-1 / ((m₁ : ℝ) + lam₁ * (m₂ : ℝ))) *
          ζ ^ (1 / ((m₁ : ℝ) + lam₁ * (m₂ : ℝ)) - 1))
    (hΦ_int : IntegrableOn Φ (Set.Ioc ai (2 * ai)) volume) :
    let p : ℝ := (m₁ : ℝ) + lam₁ * (m₂ : ℝ)
    let c₆ : ℝ :=
      ((2 : ℝ) ^ (lam₁ * lam₂)) ^ (-1 / p) * p * ((2 : ℝ) ^ (1 / p) - 1) * C₄ ^ (1 / p)
    c₆ * dr ≤ ∫ ζ in Set.Ioc ai (2 * ai), Φ ζ := by
  intro p c₆
  let G₁ : ℝ → ℝ := extendG f₁ g₁ lam₁
  let G₂ : ℝ → ℝ := extendG f₂ g₂ lam₂
  have hai_pos : 0 < ai := lt_of_lt_of_le hIR_pos hIR_le_ai
  have hp_pos : 0 < p := by
    dsimp [p]
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hq_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  have hexp_pos : 0 < lam₂ - ε * (m₂ : ℝ) := sub_pos.mpr hε_m₂
  have hll_pos : 0 < lam₁ * lam₂ := by nlinarith
  have hdr_pow : ai ^ (lam₂ - ε * (m₂ : ℝ)) ≤ dr ^ m₂ * ai ^ lam₂ := by
    have h1 : ai ^ (-ε * (m₂ : ℝ)) ≤ dr ^ m₂ := by
      calc
        ai ^ (-ε * (m₂ : ℝ)) = (ai ^ (-ε)) ^ (m₂ : ℝ) := Real.rpow_mul hai_pos.le _ _
        _ ≤ dr ^ (m₂ : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hai_pos.le _) hdr_ge (Nat.cast_nonneg m₂)
        _ = dr ^ m₂ := Real.rpow_natCast dr m₂
    calc
      ai ^ (lam₂ - ε * (m₂ : ℝ))
        = ai ^ (-ε * (m₂ : ℝ)) * ai ^ lam₂ := by
          rw [← Real.rpow_add hai_pos]
          ring_nf
      _ ≤ dr ^ m₂ * ai ^ lam₂ :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hai_pos.le _)
  let D : ℝ :=
    ai ^ (lam₁ * lam₂) * (G₂ ai) ^ lam₁ *
      G₁ (σ * ai ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR)
  have hD_pos : 0 < D := by
    dsimp [D]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hai_pos _)
      (Real.rpow_pos_of_pos (hG₂_pos ai hai_pos) _))
      (hG₁_pos _ (mul_pos (mul_pos hσ (Real.rpow_pos_of_pos hai_pos _)) (hG₂_pos IR hIR_pos)))
  have hG₁_step : G₁ (σ * ai ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR) ≤
      G₁ (σ * dr ^ m₂ * ai ^ lam₂ * G₂ ai) := by
    refine hG₁_mono (mem_Ioi.mpr (mul_pos (mul_pos hσ (Real.rpow_pos_of_pos hai_pos _))
      (hG₂_pos IR hIR_pos)))
      (mem_Ioi.mpr (mul_pos (mul_pos (mul_pos hσ (pow_pos hdr_pos m₂))
        (Real.rpow_pos_of_pos hai_pos _)) (hG₂_pos ai hai_pos))) ?_
    have h1 : σ * ai ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR ≤
        σ * (dr ^ m₂ * ai ^ lam₂) * G₂ ai :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdr_pow hσ.le)
        (hG₂_mono (mem_Ioi.mpr hIR_pos) (mem_Ioi.mpr hai_pos) hIR_le_ai)
        (hG₂_pos IR hIR_pos).le (by positivity)
    linarith [show σ * (dr ^ m₂ * ai ^ lam₂) * G₂ ai = σ * dr ^ m₂ * ai ^ lam₂ * G₂ ai by ring]
  have hD_step : C₄ * dr ^ p * D ≤ bi - ai := by
    calc
      C₄ * dr ^ p * D
        = C₄ * dr ^ p * ai ^ (lam₁ * lam₂) * (G₂ ai) ^ lam₁ *
            G₁ (σ * ai ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR) := by
          dsimp [D]
          ring
      _ ≤ C₄ * dr ^ p * ai ^ (lam₁ * lam₂) * (G₂ ai) ^ lam₁ *
            G₁ (σ * dr ^ m₂ * ai ^ lam₂ * G₂ ai) :=
          mul_le_mul_of_nonneg_left hG₁_step
            (mul_nonneg (mul_nonneg (mul_nonneg hC₄.le (Real.rpow_nonneg hdr_pos.le p))
              (Real.rpow_nonneg hai_pos.le _))
              (Real.rpow_nonneg (hG₂_pos ai hai_pos).le _))
      _ ≤ bi - ai := hstep
  have hdr_le_rpow : C₄ ^ (1 / p) * dr ≤ ((bi - ai) / D) ^ (1 / p) := by
    have hdiv : C₄ * dr ^ p ≤ (bi - ai) / D := (le_div_iff₀ hD_pos).mpr hD_step
    calc
      C₄ ^ (1 / p) * dr
        = C₄ ^ (1 / p) * (dr ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hdr_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ = (C₄ * dr ^ p) ^ (1 / p) :=
          (Real.mul_rpow hC₄.le (Real.rpow_nonneg hdr_pos.le _)).symm
      _ ≤ ((bi - ai) / D) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) hdiv hq_pos.le
  have hpointwise : ∀ ζ ∈ Set.Ioc ai (2 * ai),
      ((2 : ℝ) ^ (lam₁ * lam₂)) ^ (-1 / p) * D ^ (-1 / p) * ζ ^ (1 / p - 1) ≤ Φ ζ := by
    intro ζ hζ
    have hζ_pos : 0 < ζ := hai_pos.trans hζ.1
    have hζ_le : ζ ≤ 2 * ai := hζ.2
    have hhalf_pos : 0 < ζ / 2 := half_pos hζ_pos
    have hhalf_le : ζ / 2 ≤ ai := by linarith
    have h1 : ζ ^ (lam₁ * lam₂) ≤ (2 : ℝ) ^ (lam₁ * lam₂) * ai ^ (lam₁ * lam₂) := by
      calc
        ζ ^ (lam₁ * lam₂) ≤ (2 * ai) ^ (lam₁ * lam₂) :=
          Real.rpow_le_rpow hζ_pos.le hζ_le hll_pos.le
        _ = (2 : ℝ) ^ (lam₁ * lam₂) * ai ^ (lam₁ * lam₂) :=
          Real.mul_rpow zero_le_two hai_pos.le
    have h2 : G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR) ≤
        G₁ (σ * ai ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR) := by
      refine hG₁_mono
        (mem_Ioi.mpr
          (mul_pos (mul_pos hσ (Real.rpow_pos_of_pos hhalf_pos _)) (hG₂_pos IR hIR_pos)))
        (mem_Ioi.mpr
          (mul_pos (mul_pos hσ (Real.rpow_pos_of_pos hai_pos _)) (hG₂_pos IR hIR_pos))) ?_
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hhalf_pos.le hhalf_le hexp_pos.le) hσ.le)
        (hG₂_pos IR hIR_pos).le
    have h3 : (G₂ (ζ / 2)) ^ lam₁ ≤ (G₂ ai) ^ lam₁ :=
      Real.rpow_le_rpow (hG₂_pos (ζ / 2) hhalf_pos).le
        (hG₂_mono (mem_Ioi.mpr hhalf_pos) (mem_Ioi.mpr hai_pos) hhalf_le)
        (zero_le_one.trans hlam₁)
    have hbase_pos : 0 <
        ζ ^ (lam₁ * lam₂) *
          G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR) *
          (G₂ (ζ / 2)) ^ lam₁ :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hζ_pos _)
        (hG₁_pos _ (mul_pos (mul_pos hσ (Real.rpow_pos_of_pos hhalf_pos _)) (hG₂_pos IR hIR_pos))))
        (Real.rpow_pos_of_pos (hG₂_pos (ζ / 2) hhalf_pos) _)
    have hbase_le :
        ζ ^ (lam₁ * lam₂) *
          G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR) *
          (G₂ (ζ / 2)) ^ lam₁ ≤ (2 : ℝ) ^ (lam₁ * lam₂) * D := by
      have hG₁_ai_nn : 0 ≤ G₁ (σ * ai ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR) :=
        (hG₁_pos _ (mul_pos (mul_pos hσ (Real.rpow_pos_of_pos hai_pos _)) (hG₂_pos IR hIR_pos))).le
      calc
        ζ ^ (lam₁ * lam₂) *
            G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR) *
            (G₂ (ζ / 2)) ^ lam₁
          ≤ ((2 : ℝ) ^ (lam₁ * lam₂) * ai ^ (lam₁ * lam₂)) *
              G₁ (σ * ai ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR) *
              (G₂ ai) ^ lam₁ :=
            mul_le_mul (mul_le_mul h1 h2
              (hG₁_pos _ (mul_pos (mul_pos hσ (Real.rpow_pos_of_pos hhalf_pos _))
                (hG₂_pos IR hIR_pos))).le (by positivity))
              h3 (Real.rpow_nonneg (hG₂_pos (ζ / 2) hhalf_pos).le _)
              (mul_nonneg (by positivity) hG₁_ai_nn)
        _ = (2 : ℝ) ^ (lam₁ * lam₂) * D := by
            dsimp [D]
            ring
    have hrpow_rev :
        ((2 : ℝ) ^ (lam₁ * lam₂)) ^ (-1 / p) * D ^ (-1 / p) ≤
          (ζ ^ (lam₁ * lam₂) *
            G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ IR) *
            (G₂ (ζ / 2)) ^ lam₁) ^ (-1 / p) := by
      rw [← Real.mul_rpow (by positivity) hD_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp_pos.le)
    rw [hΦ_eq ζ]
    exact mul_le_mul_of_nonneg_right hrpow_rev (Real.rpow_nonneg hζ_pos.le _)
  have hint_rpow_eq : ∫ ζ in Set.Ioc ai (2 * ai), ζ ^ (1 / p - 1) =
      p * ((2 : ℝ) ^ (1 / p) - 1) * ai ^ (1 / p) := by
    rw [← intervalIntegral.integral_of_le (by linarith : ai ≤ 2 * ai),
      integral_rpow (Or.inl (by linarith : -1 < 1 / p - 1))]
    have hexp_simp : 1 / p - 1 + 1 = 1 / p := by ring
    rw [hexp_simp, Real.mul_rpow zero_le_two hai_pos.le]
    field_simp [hp_pos.ne']
  have hint_rpow_int : IntegrableOn (fun ζ : ℝ ↦ ζ ^ (1 / p - 1)) (Set.Ioc ai (2 * ai)) volume := by
    refine ContinuousOn.integrableOn_Icc (a := ai) (b := 2 * ai) (fun ζ hζ ↦ ?_) |>.mono_set
      Set.Ioc_subset_Icc_self
    have hζ_pos : 0 < ζ := lt_of_lt_of_le hai_pos hζ.1
    exact continuousWithinAt_id.rpow_const (Or.inl hζ_pos.ne')
  have hai_ge_diff : ((bi - ai) / D) ^ (1 / p) ≤ D ^ (-1 / p) * ai ^ (1 / p) := by
    have hdiff_le : bi - ai ≤ ai := by linarith
    have h1 : (bi - ai) ^ (1 / p) ≤ ai ^ (1 / p) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hai_le_bi) hdiff_le hq_pos.le
    rw [div_eq_mul_inv, Real.mul_rpow (sub_nonneg.mpr hai_le_bi) (inv_nonneg.mpr hD_pos.le),
      ← Real.rpow_neg_one D, ← Real.rpow_mul hD_pos.le, neg_one_mul, neg_div, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hD_pos.le _)
  have htwo_sub_pos : 0 < (2 : ℝ) ^ (1 / p) - 1 := by
    have hlt : (1 : ℝ) < (2 : ℝ) ^ (1 / p) := by
      calc
        (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
        _ < (2 : ℝ) ^ (1 / p) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq_pos
    linarith
  calc
    c₆ * dr
      = ((2 : ℝ) ^ (lam₁ * lam₂)) ^ (-1 / p) * p * ((2 : ℝ) ^ (1 / p) - 1) *
          (C₄ ^ (1 / p) * dr) := by
        dsimp [c₆]
        ring
    _ ≤ ((2 : ℝ) ^ (lam₁ * lam₂)) ^ (-1 / p) * p * ((2 : ℝ) ^ (1 / p) - 1) *
          (((bi - ai) / D) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hdr_le_rpow (by positivity)
    _ ≤ ((2 : ℝ) ^ (lam₁ * lam₂)) ^ (-1 / p) * p * ((2 : ℝ) ^ (1 / p) - 1) *
          (D ^ (-1 / p) * ai ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hai_ge_diff (by positivity)
    _ = ((2 : ℝ) ^ (lam₁ * lam₂)) ^ (-1 / p) * D ^ (-1 / p) *
          (p * ((2 : ℝ) ^ (1 / p) - 1) * ai ^ (1 / p)) := by ring
    _ = ∫ ζ in Set.Ioc ai (2 * ai),
          ((2 : ℝ) ^ (lam₁ * lam₂)) ^ (-1 / p) * D ^ (-1 / p) * ζ ^ (1 / p - 1) := by
        rw [← hint_rpow_eq, integral_const_mul]
    _ ≤ ∫ ζ in Set.Ioc ai (2 * ai), Φ ζ := by
        refine setIntegral_mono_on (hint_rpow_int.const_mul _) hΦ_int measurableSet_Ioc hpointwise

/-- Sum of integrals over pairwise disjoint subintervals `A i ⊆ U` is bounded by `∫_U f`. -/
private lemma sum_setIntegral_le_of_pairwiseDisjoint
    (s : Finset ℕ) (A : ℕ → Set ℝ) (U : Set ℝ) {f : ℝ → ℝ}
    (hU_meas : MeasurableSet U)
    (hf_int : IntegrableOn f U volume)
    (hf_nn : ∀ x ∈ U, 0 ≤ f x)
    (hA_meas : ∀ i ∈ s, MeasurableSet (A i))
    (hA_sub : ∀ i ∈ s, A i ⊆ U)
    (hA_disj : Set.Pairwise (s : Set ℕ) (fun i j ↦ Disjoint (A i) (A j))) :
    ∑ i ∈ s, ∫ x in A i, f x ≤ ∫ x in U, f x := by
  have heq : ∑ i ∈ s, ∫ x in A i, f x = ∫ x in ⋃ i ∈ s, A i, f x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
      have hmeas_s : MeasurableSet (⋃ i ∈ s, A i) :=
        Finset.measurableSet_biUnion s fun i hi ↦ hA_meas i (Finset.mem_insert_of_mem hi)
      have hsub_s : (⋃ i ∈ s, A i) ⊆ U :=
        Set.iUnion₂_subset fun i hi ↦ hA_sub i (Finset.mem_insert_of_mem hi)
      have hdisj_a : Disjoint (A a) (⋃ i ∈ s, A i) := by
        refine Set.disjoint_iUnion₂_right.mpr fun i hi ↦ ?_
        have hne : a ≠ i := (ne_of_mem_of_not_mem hi ha).symm
        exact hA_disj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) hne
      rw [setIntegral_union hdisj_a hmeas_s
        (hf_int.mono_set (hA_sub a (Finset.mem_insert_self a s)))
        (hf_int.mono_set hsub_s),
        ih (fun i hi ↦ hA_meas i (Finset.mem_insert_of_mem hi))
           (fun i hi ↦ hA_sub i (Finset.mem_insert_of_mem hi))
           (hA_disj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))]
  rw [heq]
  have hunion_sub : (⋃ i ∈ s, A i) ⊆ U := Set.iUnion₂_subset hA_sub
  refine setIntegral_mono_set hf_int ?_ (ae_of_all _ fun _ hx ↦ hunion_sub hx)
  exact ae_restrict_of_forall_mem hU_meas hf_nn

private lemma exists_positive_below_ereal {L : EReal} (hL : (0 : EReal) < L) :
    ∃ c : ℝ, 0 < c ∧ (c : EReal) < L := by
  cases L with
  | bot => exact False.elim (not_lt_bot hL)
  | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  | coe r =>
    have hr : 0 < r := EReal.coe_pos.mp hL
    exact ⟨r / 2, half_pos hr, EReal.coe_lt_coe_iff.mpr (half_lt_self hr)⟩

/-- Integrability on `(δ, ∞)` of the `δ`-comparison integrand via `(1.6)` and `(2.1)`. -/
private lemma integrableOn_Ioi_decayIntegrand
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hint : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂)
    {σ ε δ : ℝ} (hσ : 0 < σ) (hε_m₂ : ε * (m₂ : ℝ) < lam₂) (hδ : 0 < δ) :
    IntegrableOn
      (fun ζ : ℝ ↦
        (ζ ^ (lam₁ * lam₂) *
          extendG f₁ g₁ lam₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * extendG f₂ g₂ lam₂ δ) *
          (extendG f₂ g₂ lam₂ (ζ / 2)) ^ lam₁) ^ (-1 / ((m₁ : ℝ) + lam₁ * (m₂ : ℝ))) *
          ζ ^ (1 / ((m₁ : ℝ) + lam₁ * (m₂ : ℝ)) - 1))
      (Set.Ioi δ) volume := by
  obtain ⟨hlam₁, hlam₂, _, _, hg₁_pos, hg₂_pos, hg₁_mono, hg₂_mono, hg₁_cont, hg₂_cont,
    hh₁_pos, hh₂_pos, _, _, _, _, hf₁_large, hf₂_large, hf₁_small, hf₂_small,
    hg₁_lim, hg₂_lim, _, _⟩ := hb
  let G₁ : ℝ → ℝ := extendG f₁ g₁ lam₁
  let G₂ : ℝ → ℝ := extendG f₂ g₂ lam₂
  have hG₁_pos : ∀ ζ : ℝ, 0 < ζ → 0 < G₁ ζ :=
    fun _ hζ ↦ extendG_pos hf₁ hg₁_pos hh₁_pos hf₁_large hf₁_small hζ
  have hG₂_pos : ∀ ζ : ℝ, 0 < ζ → 0 < G₂ ζ :=
    fun _ hζ ↦ extendG_pos hf₂ hg₂_pos hh₂_pos hf₂_large hf₂_small hζ
  have hG₁_mono : MonotoneOn G₁ (Set.Ioi 0) :=
    monotoneOn_extendG hf₁ hg₁_mono (hf₁_large 1 le_rfl)
  have hG₂_mono : MonotoneOn G₂ (Set.Ioi 0) :=
    monotoneOn_extendG hf₂ hg₂_mono (hf₂_large 1 le_rfl)
  let p : ℝ := (m₁ : ℝ) + lam₁ * (m₂ : ℝ)
  have hp_pos : 0 < p := by
    dsimp [p]
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hexp_pos : 0 < lam₂ - ε * (m₂ : ℝ) := sub_pos.mpr hε_m₂
  let κ₁ : ℝ := min (1 / 2 : ℝ) ((lam₂ - ε * (m₂ : ℝ)) / 2)
  have hκ₁_mem : κ₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (by norm_num) (half_pos hexp_pos), ?_⟩
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let κ₂ : ℝ := 1 / 2
  have hκ₂_mem : κ₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨c₁, hc₁_pos, hc₁_lt⟩ := exists_positive_below_ereal (hg₁_lim κ₁ hκ₁_mem)
  obtain ⟨c₂, hc₂_pos, hc₂_lt⟩ := exists_positive_below_ereal (hg₂_lim κ₂ hκ₂_mem)
  have hev₁ : ∀ᶠ ζ in atTop, (c₁ : EReal) < ((g₁ (ζ ^ κ₁) / g₁ ζ : ℝ) : EReal) :=
    Filter.eventually_lt_of_lt_liminf hc₁_lt
  have hev₂ : ∀ᶠ ζ in atTop, (c₂ : EReal) < ((g₂ (ζ ^ κ₂) / g₂ ζ : ℝ) : EReal) :=
    Filter.eventually_lt_of_lt_liminf hc₂_lt
  rw [Filter.eventually_atTop] at hev₁ hev₂
  obtain ⟨M₁₀, hM₁₀⟩ := hev₁
  obtain ⟨M₂₀, hM₂₀⟩ := hev₂
  let d : ℝ := (lam₂ - ε * (m₂ : ℝ)) - κ₁
  have hd_pos : 0 < d := by
    dsimp [d, κ₁]
    have hle : min (1 / 2 : ℝ) ((lam₂ - ε * (m₂ : ℝ)) / 2) ≤ (lam₂ - ε * (m₂ : ℝ)) / 2 :=
      min_le_right _ _
    linarith
  let K : ℝ := σ * (1 / 2 : ℝ) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ
  have hK_pos : 0 < K := mul_pos (mul_pos hσ (by positivity)) (hG₂_pos δ hδ)
  have htendsto_K : Tendsto (fun ζ : ℝ ↦ K * ζ ^ d) atTop atTop :=
    (tendsto_rpow_atTop hd_pos).const_mul_atTop hK_pos
  have hevK := Filter.tendsto_atTop.mp htendsto_K 1
  rw [Filter.eventually_atTop] at hevK
  obtain ⟨M₃₀, hM₃₀⟩ := hevK
  let M : ℝ := max (max 4 (max M₁₀ M₂₀)) (max M₃₀ (δ + 1))
  have hM_ge_four : 4 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_gt_δ : δ < M := by
    have h1 : δ + 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hM_ge_one : 1 ≤ M := by linarith
  let Ψ : ℝ → ℝ := fun ζ ↦
    (ζ ^ (lam₁ * lam₂) *
      G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) *
      (G₂ (ζ / 2)) ^ lam₁) ^ (-1 / p) *
      ζ ^ (1 / p - 1)
  have hΨ_cont : ContinuousOn Ψ (Set.Ioi 0) :=
    continuousOn_decayIntegrand' hf₁ hf₂ hf₁_large hf₂_large hg₁_cont hg₂_cont
      hG₁_pos hG₂_pos hσ (hG₂_pos δ hδ)
  have hΨ_int_left : IntegrableOn Ψ (Set.Ioc δ M) volume :=
    (hΨ_cont.mono ((Set.Icc_subset_Ioi_iff hM_gt_δ.le).mpr hδ)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  let C_dom : ℝ := (c₁ * c₂ ^ lam₁) ^ (-1 / p)
  have hC_dom_pos : 0 < C_dom :=
    Real.rpow_pos_of_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos hc₂_pos lam₁)) _
  let Ψ₀ : ℝ → ℝ := fun ζ ↦
    (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / p) * ζ ^ (1 / p - 1)
  have hΨ₀_int : IntegrableOn Ψ₀ (Set.Ioi M) volume :=
    hint.mono_set (Set.Ioi_subset_Ioi hM_ge_one)
  have hΨ_int_right : IntegrableOn Ψ (Set.Ioi M) volume := by
    refine (hΨ₀_int.const_mul C_dom).mono'
      ((hΨ_cont.mono (Set.Ioi_subset_Ioi (hδ.trans hM_gt_δ).le)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun ζ hζ ↦ ?_
    have hζ_ge_M : M ≤ ζ := (mem_Ioi.mp hζ).le
    have hζ_ge_one : 1 ≤ ζ := hM_ge_one.trans hζ_ge_M
    have hζ_pos : 0 < ζ := zero_lt_one.trans_le hζ_ge_one
    have hζ_ge_four : 4 ≤ ζ := hM_ge_four.trans hζ_ge_M
    have hζ_ge_M₁₀ : M₁₀ ≤ ζ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hζ_ge_M
    have hζ_ge_M₂₀ : M₂₀ ≤ ζ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hζ_ge_M
    have hζ_ge_M₃₀ : M₃₀ ≤ ζ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hζ_ge_M
    have hκ₁_ge_one : 1 ≤ ζ ^ κ₁ := Real.one_le_rpow hζ_ge_one hκ₁_mem.1.le
    have hκ₂_ge_one : 1 ≤ ζ ^ κ₂ := Real.one_le_rpow hζ_ge_one hκ₂_mem.1.le
    have harg_ge : ζ ^ κ₁ ≤ σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ := by
      have h1 : 1 ≤ K * ζ ^ d := hM₃₀ ζ hζ_ge_M₃₀
      have h2 : σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ = K * ζ ^ d * ζ ^ κ₁ := by
        calc
          σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ
            = σ * ((1 / 2 : ℝ) * ζ) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ := by ring_nf
          _ = σ * ((1 / 2 : ℝ) ^ (lam₂ - ε * (m₂ : ℝ)) * ζ ^ (lam₂ - ε * (m₂ : ℝ))) * G₂ δ := by
              rw [Real.mul_rpow (by norm_num) hζ_pos.le]
          _ = K * (ζ ^ d * ζ ^ κ₁) := by
              dsimp [K, d]
              rw [← Real.rpow_add hζ_pos, sub_add_cancel]
              ring
          _ = K * ζ ^ d * ζ ^ κ₁ := by ring
      rw [h2]
      calc
        ζ ^ κ₁ = 1 * ζ ^ κ₁ := (one_mul _).symm
        _ ≤ (K * ζ ^ d) * ζ ^ κ₁ :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hζ_pos.le _)
    have hhalf_ge : ζ ^ κ₂ ≤ ζ / 2 := by
      have htwo_le : (2 : ℝ) ≤ ζ ^ κ₂ := by
        have h1 : (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul zero_le_two]
          norm_num
        have h2 : (2 : ℝ) ^ (2 : ℝ) ≤ ζ := by
          norm_num
          exact hζ_ge_four
        dsimp [κ₂]
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := h1
          _ ≤ ζ ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hmul : ζ ^ κ₂ * 2 ≤ ζ ^ κ₂ * ζ ^ κ₂ :=
        mul_le_mul_of_nonneg_left htwo_le (Real.rpow_nonneg hζ_pos.le _)
      have hsq : ζ ^ κ₂ * ζ ^ κ₂ = ζ := by
        dsimp [κ₂]
        rw [← Real.rpow_add hζ_pos]
        norm_num
      linarith
    have hG₁_low : c₁ * g₁ ζ ≤ G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) := by
      have hratio : c₁ ≤ g₁ (ζ ^ κ₁) / g₁ ζ :=
        (EReal.coe_lt_coe_iff.mp (hM₁₀ ζ hζ_ge_M₁₀)).le
      have hmul : c₁ * g₁ ζ ≤ g₁ (ζ ^ κ₁) :=
        (le_div_iff₀ (hg₁_pos ζ hζ_ge_one)).mp hratio
      calc
        c₁ * g₁ ζ ≤ g₁ (ζ ^ κ₁) := hmul
        _ = G₁ (ζ ^ κ₁) := (extendG_eq_of_one_le hκ₁_ge_one).symm
        _ ≤ G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) :=
          hG₁_mono (mem_Ioi.mpr (zero_lt_one.trans_le hκ₁_ge_one))
            (mem_Ioi.mpr ((zero_lt_one.trans_le hκ₁_ge_one).trans_le harg_ge)) harg_ge
    have hG₂_low : c₂ * g₂ ζ ≤ G₂ (ζ / 2) := by
      have hratio : c₂ ≤ g₂ (ζ ^ κ₂) / g₂ ζ :=
        (EReal.coe_lt_coe_iff.mp (hM₂₀ ζ hζ_ge_M₂₀)).le
      have hmul : c₂ * g₂ ζ ≤ g₂ (ζ ^ κ₂) :=
        (le_div_iff₀ (hg₂_pos ζ hζ_ge_one)).mp hratio
      calc
        c₂ * g₂ ζ ≤ g₂ (ζ ^ κ₂) := hmul
        _ = G₂ (ζ ^ κ₂) := (extendG_eq_of_one_le hκ₂_ge_one).symm
        _ ≤ G₂ (ζ / 2) :=
          hG₂_mono (mem_Ioi.mpr (zero_lt_one.trans_le hκ₂_ge_one))
            (mem_Ioi.mpr ((zero_lt_one.trans_le hκ₂_ge_one).trans_le hhalf_ge)) hhalf_ge
    have hG₂_pow_low : c₂ ^ lam₁ * (g₂ ζ) ^ lam₁ ≤ (G₂ (ζ / 2)) ^ lam₁ := by
      rw [← Real.mul_rpow hc₂_pos.le (hg₂_pos ζ hζ_ge_one).le]
      exact Real.rpow_le_rpow (mul_nonneg hc₂_pos.le (hg₂_pos ζ hζ_ge_one).le)
        hG₂_low (zero_le_one.trans hlam₁)
    have hG₁_nn : 0 ≤ G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) :=
      le_trans (mul_nonneg hc₁_pos.le (hg₁_pos ζ hζ_ge_one).le) hG₁_low
    have hG₂_nn : 0 ≤ G₂ (ζ / 2) :=
      le_trans (mul_nonneg hc₂_pos.le (hg₂_pos ζ hζ_ge_one).le) hG₂_low
    have hprod_pos : 0 < ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁ :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hζ_pos _) (hg₁_pos ζ hζ_ge_one))
        (Real.rpow_pos_of_pos (hg₂_pos ζ hζ_ge_one) _)
    have hprod_low :
        (c₁ * c₂ ^ lam₁) * (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ≤
          ζ ^ (lam₁ * lam₂) *
            G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) *
            (G₂ (ζ / 2)) ^ lam₁ := by
      calc
        (c₁ * c₂ ^ lam₁) * (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁)
          = ζ ^ (lam₁ * lam₂) * (c₁ * g₁ ζ) * (c₂ ^ lam₁ * (g₂ ζ) ^ lam₁) := by ring
        _ ≤ ζ ^ (lam₁ * lam₂) *
              G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) *
              (G₂ (ζ / 2)) ^ lam₁ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hG₁_low (Real.rpow_nonneg hζ_pos.le _))
            hG₂_pow_low
            (mul_nonneg (Real.rpow_nonneg hc₂_pos.le _)
              (Real.rpow_nonneg (hg₂_pos ζ hζ_ge_one).le _))
            (mul_nonneg (Real.rpow_nonneg hζ_pos.le _) hG₁_nn)
    have hrpow_dom :
        (ζ ^ (lam₁ * lam₂) *
          G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) *
          (G₂ (ζ / 2)) ^ lam₁) ^ (-1 / p) ≤
          C_dom * (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / p) := by
      have h1 := Real.rpow_le_rpow_of_nonpos
        (mul_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos hc₂_pos _)) hprod_pos)
        hprod_low (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hp_pos.le)
      rw [Real.mul_rpow (by positivity) hprod_pos.le] at h1
      exact h1
    have hΨ_nonneg : 0 ≤ Ψ ζ := by
      dsimp [Ψ]
      exact mul_nonneg
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hζ_pos.le _) hG₁_nn)
          (Real.rpow_nonneg hG₂_nn _)) _)
        (Real.rpow_nonneg hζ_pos.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hΨ_nonneg]
    dsimp [Ψ, Ψ₀]
    calc
      (ζ ^ (lam₁ * lam₂) *
          G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) *
          (G₂ (ζ / 2)) ^ lam₁) ^ (-1 / p) * ζ ^ (1 / p - 1)
        ≤ (C_dom * (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / p)) *
            ζ ^ (1 / p - 1) :=
          mul_le_mul_of_nonneg_right hrpow_dom (Real.rpow_nonneg hζ_pos.le _)
      _ = C_dom * ((ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / p) *
            ζ ^ (1 / p - 1)) := by ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi hM_gt_δ.le]
  exact hΨ_int_left.union hΨ_int_right

end Lemma34Helpers

section Lemma34And35

/-- Corollary of Lemma 3.4: under `(2.1)` (`T2.1.1`), the normalized `L¹` ball average
`ballMeanNorm n u₁ R R` of the first component of any non-trivial weak solution tends to `0`
as `R → ∞`. -/
theorem tendsto_ballMeanNorm_left_of_largeScaleIntegralFinite {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂)
    (hint : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂) :
    Tendsto (fun R : ℝ ↦ ballMeanNorm n u₁ R R) atTop (nhds 0) := by
  have ⟨hlam₁, hlam₂, _, _, hg₁_pos, hg₂_pos, hg₁_mono, hg₂_mono, hg₁_cont, hg₂_cont,
    hh₁_pos, hh₂_pos, _, _, _, _, hf₁_large, hf₂_large, hf₁_small, hf₂_small,
    _, _, _, _⟩ := hb
  have ⟨hu₁_loc, _, _, _, _, _⟩ := hsol
  let G₁ : ℝ → ℝ := extendG f₁ g₁ lam₁
  let G₂ : ℝ → ℝ := extendG f₂ g₂ lam₂
  have hG₁_pos : ∀ ζ : ℝ, 0 < ζ → 0 < G₁ ζ :=
    fun _ hζ ↦ extendG_pos hf₁ hg₁_pos hh₁_pos hf₁_large hf₁_small hζ
  have hG₂_pos : ∀ ζ : ℝ, 0 < ζ → 0 < G₂ ζ :=
    fun _ hζ ↦ extendG_pos hf₂ hg₂_pos hh₂_pos hf₂_large hf₂_small hζ
  have hG₁_mono : MonotoneOn G₁ (Set.Ioi 0) :=
    monotoneOn_extendG hf₁ hg₁_mono (hf₁_large 1 le_rfl)
  have hG₂_mono : MonotoneOn G₂ (Set.Ioi 0) :=
    monotoneOn_extendG hf₂ hg₂_mono (hf₂_large 1 le_rfl)
  obtain ⟨C₁, hC₁_pos, h32_left⟩ := lemma_3_2_left hn hm₁ hab hf₁ hsol
  obtain ⟨C₂, hC₂_pos, h32_right⟩ := lemma_3_2_right hn hm₂ hab hf₂ hsol
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let ε : ℝ := (1 / 2 : ℝ) * min ((n : ℝ)⁻¹) (lam₂ / (m₂ : ℝ))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact mul_pos (by norm_num) (lt_min (inv_pos.mpr hn_pos) (div_pos (by linarith) hm₂_pos))
  have hε_n : ε * (n : ℝ) < 1 := by
    have h1 : ε ≤ (1 / 2 : ℝ) * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    calc
      ε * (n : ℝ) ≤ ((1 / 2 : ℝ) * (n : ℝ)⁻¹) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hn_pos.le
      _ = 1 / 2 := by rw [mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
      _ < 1 := by norm_num
  have hε_m₂ : ε * (m₂ : ℝ) < lam₂ := by
    have h1 : ε ≤ (1 / 2 : ℝ) * (lam₂ / (m₂ : ℝ)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    calc
      ε * (m₂ : ℝ) ≤ ((1 / 2 : ℝ) * (lam₂ / (m₂ : ℝ))) * (m₂ : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hm₂_pos.le
      _ = lam₂ / 2 := by rw [mul_assoc, div_mul_cancel₀ _ hm₂_pos.ne']; ring
      _ < lam₂ := half_lt_self (by linarith)
  obtain ⟨R₁, hR₁_pos, hpos_nontriv⟩ :=
    exists_pos_threshold_of_nontrivial hab hf₁ hf₂ hb hsol hnontriv
  obtain ⟨R₀, _, hR₀_pos, hR₀_spec⟩ :=
    exists_rpow_threshold_ballMeanNorm hn hu₁_loc hR₁_pos hε_pos hε_n (hpos_nontriv R₁ le_rfl).1
  let σ : ℝ := C₂ * (1 / 2 : ℝ) ^ m₂
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  let C₄ : ℝ := C₁ * (1 / 2 : ℝ) ^ m₁ * σ ^ lam₁
  have hC₄_pos : 0 < C₄ := by dsimp [C₄]; positivity
  let p : ℝ := (m₁ : ℝ) + lam₁ * (m₂ : ℝ)
  have hp_pos : 0 < p := by dsimp [p]; nlinarith
  let c₆ : ℝ :=
    ((2 : ℝ) ^ (lam₁ * lam₂)) ^ (-1 / p) * p * ((2 : ℝ) ^ (1 / p) - 1) * C₄ ^ (1 / p)
  have hc₆_pos : 0 < c₆ := by
    have htwo_sub : 0 < (2 : ℝ) ^ (1 / p) - 1 := by
      have hlt : (1 : ℝ) < (2 : ℝ) ^ (1 / p) := by
        calc
          (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
          _ < (2 : ℝ) ^ (1 / p) :=
            Real.rpow_lt_rpow_of_exponent_lt one_lt_two (one_div_pos.mpr hp_pos)
      linarith
    dsimp [c₆]
    positivity
  by_contra hnot_tendsto
  rw [Metric.tendsto_atTop] at hnot_tendsto
  push Not at hnot_tendsto
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot_tendsto
  have hseq_ex : ∀ k : ℕ, ∃ R : ℝ, max R₀ ((k : ℝ) + 1) ≤ R ∧ δ ≤ ballMeanNorm n u₁ R R := by
    intro k
    obtain ⟨R, hR_ge, hR_dist⟩ := hfreq (max R₀ ((k : ℝ) + 1))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ballMeanNorm_nonneg n u₁ R R)] at hR_dist
    exact ⟨R, hR_ge, hR_dist⟩
  choose Rseq hRseq_ge hRseq_δ using hseq_ex
  let Ψ_δ : ℝ → ℝ := fun ζ ↦
    (ζ ^ (lam₁ * lam₂) *
      G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) *
      (G₂ (ζ / 2)) ^ lam₁) ^ (-1 / p) *
      ζ ^ (1 / p - 1)
  have hΨ_δ_int : IntegrableOn Ψ_δ (Set.Ioi δ) volume :=
    integrableOn_Ioi_decayIntegrand hf₁ hf₂ hb hm₁ hm₂ hint hσ_pos hε_m₂ hδ_pos
  have hbound_k : ∀ k : ℕ, (c₆ / 2) * Rseq k ≤ ∫ ζ in Set.Ioi δ, Ψ_δ ζ := by
    intro k
    let R : ℝ := Rseq k
    have hR_ge_R₀ : R₀ ≤ R := (le_max_left _ _).trans (hRseq_ge k)
    have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR_ge_R₀
    obtain ⟨hIR_pos, hIR_rpow_le⟩ := hR₀_spec R hR_ge_R₀
    have hδ_le_IR : δ ≤ ballMeanNorm n u₁ R R := hRseq_δ k
    let I₁ : ℝ → ℝ := ballMeanNorm n u₁ R
    have hI₁_cont : ContinuousOn I₁ (Set.Icc R (2 * R)) :=
      (continuousOn_ballMeanNorm hn hu₁_loc R).mono
        fun _ hx ↦ mem_Ici.mpr (hR_pos.le.trans hx.1)
    have hI₁_mono : MonotoneOn I₁ (Set.Icc R (2 * R)) :=
      (ballMeanNorm_monotoneOn hu₁_loc R).mono
        fun _ hx ↦ mem_Ici.mpr (hR_pos.le.trans hx.1)
    obtain ⟨l, r, hl, hr0, hrl, hr_strict, _, hI₁_eq_pow, hI₁_last_le, _⟩ :=
      dyadic_radius_partition hR_pos hI₁_cont hI₁_mono hIR_pos
    let Ξ₁ : Finset ℕ := (Finset.range l).filter (fun i ↦ r (i + 1) - r i < (I₁ (r i)) ^ (-ε))
    let Ξ₂ : Finset ℕ := (Finset.range l).filter (fun i ↦ ¬ (r (i + 1) - r i < (I₁ (r i)) ^ (-ε)))
    have hq_lt_one : (2 : ℝ) ^ (-ε) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hε_pos)
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (-ε) := sub_pos.mpr hq_lt_one
    have hsum_Ξ₁ : ∑ i ∈ Ξ₁, (r (i + 1) - r i) < R / 2 := by
      by_cases hΞ₁_empty : Ξ₁ = ∅
      · rw [hΞ₁_empty, Finset.sum_empty]
        exact half_pos hR_pos
      · have hne : Ξ₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hΞ₁_empty
        have hlt : ∑ i ∈ Ξ₁, (r (i + 1) - r i) <
            ∑ i ∈ Ξ₁, ((2 : ℝ) ^ (-ε)) ^ i * (I₁ R) ^ (-ε) := by
          refine Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ ?_
          have hi_mem := Finset.mem_filter.mp hi
          have hi_lt : i < l := Finset.mem_range.mp hi_mem.1
          have hi_le : i ≤ l - 1 := Nat.le_pred_of_lt hi_lt
          have hpow_eq : (I₁ (r i)) ^ (-ε) = ((2 : ℝ) ^ (-ε)) ^ i * (I₁ R) ^ (-ε) := by
            rw [hI₁_eq_pow i hi_le, Real.mul_rpow (pow_nonneg zero_le_two i) hIR_pos.le]
            congr 1
            rw [← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul zero_le_two,
              mul_comm (i : ℝ) (-ε), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          rw [← hpow_eq]
          exact hi_mem.2
        have hle_range : ∑ i ∈ Ξ₁, ((2 : ℝ) ^ (-ε)) ^ i * (I₁ R) ^ (-ε) ≤
            ∑ i ∈ Finset.range l, ((2 : ℝ) ^ (-ε)) ^ i * (I₁ R) ^ (-ε) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
        have hgeom : ∑ i ∈ Finset.range l, ((2 : ℝ) ^ (-ε)) ^ i ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
          rw [geom_sum_eq hq_lt_one.ne]
          have hnum : 1 - ((2 : ℝ) ^ (-ε)) ^ l ≤ 1 := by
            linarith [pow_nonneg (Real.rpow_nonneg zero_le_two (-ε)) l]
          rw [← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
          exact div_le_div_of_nonneg_right hnum hden_pos.le
        calc
          ∑ i ∈ Ξ₁, (r (i + 1) - r i)
            < ∑ i ∈ Ξ₁, ((2 : ℝ) ^ (-ε)) ^ i * (I₁ R) ^ (-ε) := hlt
          _ ≤ ∑ i ∈ Finset.range l, ((2 : ℝ) ^ (-ε)) ^ i * (I₁ R) ^ (-ε) := hle_range
          _ = (∑ i ∈ Finset.range l, ((2 : ℝ) ^ (-ε)) ^ i) * (I₁ R) ^ (-ε) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ * (I₁ R) ^ (-ε) :=
              mul_le_mul_of_nonneg_right hgeom (Real.rpow_nonneg hIR_pos.le _)
          _ = (I₁ R) ^ (-ε) / (1 - (2 : ℝ) ^ (-ε)) := by rw [div_eq_mul_inv, mul_comm]
          _ ≤ R / 2 := hIR_rpow_le
    have hsum_total : ∑ i ∈ Finset.range l, (r (i + 1) - r i) = R := by
      rw [Finset.sum_range_sub r l, hrl, hr0]
      ring
    have hsum_part : (∑ i ∈ Ξ₁, (r (i + 1) - r i)) + (∑ i ∈ Ξ₂, (r (i + 1) - r i)) = R := by
      dsimp [Ξ₁, Ξ₂]
      rw [Finset.sum_filter_add_sum_filter_not, hsum_total]
    have hsum_Ξ₂ : R / 2 < ∑ i ∈ Ξ₂, (r (i + 1) - r i) := by linarith
    let Φ_R : ℝ → ℝ := fun ζ ↦
      (ζ ^ (lam₁ * lam₂) *
        G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ (I₁ R)) *
        (G₂ (ζ / 2)) ^ lam₁) ^ (-1 / p) *
        ζ ^ (1 / p - 1)
    have hΦ_R_cont : ContinuousOn Φ_R (Set.Ioi 0) :=
      continuousOn_decayIntegrand' hf₁ hf₂ hf₁_large hf₂_large hg₁_cont hg₂_cont
        hG₁_pos hG₂_pos hσ_pos (hG₂_pos (I₁ R) hIR_pos)
    have hΦ_R_le_Ψ_δ : ∀ ζ : ℝ, 0 < ζ → Φ_R ζ ≤ Ψ_δ ζ := by
      intro ζ hζ
      have hhalf_pos : 0 < ζ / 2 := half_pos hζ
      have hG₂_le : G₂ δ ≤ G₂ (I₁ R) :=
        hG₂_mono (mem_Ioi.mpr hδ_pos) (mem_Ioi.mpr hIR_pos) hδ_le_IR
      have hG₁_le : G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) ≤
          G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ (I₁ R)) :=
        hG₁_mono
          (mem_Ioi.mpr
            (mul_pos (mul_pos hσ_pos (Real.rpow_pos_of_pos hhalf_pos _)) (hG₂_pos δ hδ_pos)))
          (mem_Ioi.mpr
            (mul_pos (mul_pos hσ_pos (Real.rpow_pos_of_pos hhalf_pos _))
              (hG₂_pos (I₁ R) hIR_pos)))
          (mul_le_mul_of_nonneg_left hG₂_le (by positivity))
      have hbase_pos : 0 <
          ζ ^ (lam₁ * lam₂) *
            G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) *
            (G₂ (ζ / 2)) ^ lam₁ :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos hζ _)
          (hG₁_pos _
            (mul_pos (mul_pos hσ_pos (Real.rpow_pos_of_pos hhalf_pos _)) (hG₂_pos δ hδ_pos))))
          (Real.rpow_pos_of_pos (hG₂_pos (ζ / 2) hhalf_pos) _)
      have hbase_le :
          ζ ^ (lam₁ * lam₂) *
            G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ δ) *
            (G₂ (ζ / 2)) ^ lam₁ ≤
          ζ ^ (lam₁ * lam₂) *
            G₁ (σ * (ζ / 2) ^ (lam₂ - ε * (m₂ : ℝ)) * G₂ (I₁ R)) *
            (G₂ (ζ / 2)) ^ lam₁ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hG₁_le (Real.rpow_nonneg hζ.le _))
          (Real.rpow_nonneg (hG₂_pos (ζ / 2) hhalf_pos).le _)
      have hrpow_rev := Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hp_pos.le)
      dsimp [Φ_R, Ψ_δ]
      exact mul_le_mul_of_nonneg_right hrpow_rev (Real.rpow_nonneg hζ.le _)
    have hΦ_R_nn : ∀ ζ : ℝ, 0 < ζ → 0 ≤ Φ_R ζ := by
      intro ζ hζ
      have hhalf_pos : 0 < ζ / 2 := half_pos hζ
      dsimp [Φ_R]
      exact mul_nonneg
        (Real.rpow_nonneg
          (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hζ.le _)
              (hG₁_pos _ (mul_pos (mul_pos hσ_pos (Real.rpow_pos_of_pos hhalf_pos _))
                (hG₂_pos (I₁ R) hIR_pos))).le)
            (Real.rpow_nonneg (hG₂_pos (ζ / 2) hhalf_pos).le _)) _)
        (Real.rpow_nonneg hζ.le _)
    have hΦ_R_int : IntegrableOn Φ_R (Set.Ioi (I₁ R)) volume := by
      refine (hΨ_δ_int.mono_set (Set.Ioi_subset_Ioi hδ_le_IR)).mono'
        ((hΦ_R_cont.mono (Set.Ioi_subset_Ioi hIR_pos.le)).aestronglyMeasurable
          measurableSet_Ioi) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun ζ hζ ↦ ?_
      have hζ_pos : 0 < ζ := hIR_pos.trans (mem_Ioi.mp hζ)
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_R_nn ζ hζ_pos)]
      exact hΦ_R_le_Ψ_δ ζ hζ_pos
    have hterm_Ξ₂ : ∀ i ∈ Ξ₂,
        c₆ * (r (i + 1) - r i) ≤ ∫ ζ in Set.Ioc (I₁ (r i)) (2 * I₁ (r i)), Φ_R ζ := by
      intro i hi
      have hi_mem := Finset.mem_filter.mp hi
      have hi_lt : i < l := Finset.mem_range.mp hi_mem.1
      have hi_le : i ≤ l - 1 := Nat.le_pred_of_lt hi_lt
      have hdr_ge : (I₁ (r i)) ^ (-ε) ≤ r (i + 1) - r i := le_of_not_gt hi_mem.2
      have hri_ge_R : R ≤ r i := by
        rw [← hr0]
        exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.zero_le l))
          (mem_Iic.mpr hi_lt.le) (Nat.zero_le i)
      have hri_lt_ri1 : r i < r (i + 1) :=
        hr_strict (mem_Iic.mpr hi_lt.le)
          (mem_Iic.mpr (Nat.succ_le_of_lt hi_lt)) (Nat.lt_succ_self i)
      have hri1_le_2R : r (i + 1) ≤ 2 * R := by
        rw [← hrl]
        exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.succ_le_of_lt hi_lt))
          (mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt hi_lt)
      have hIR_le_Iri : I₁ R ≤ I₁ (r i) :=
        ballMeanNorm_monotoneOn hu₁_loc R
          (mem_Ici.mpr hR_pos.le) (mem_Ici.mpr (hR_pos.le.trans hri_ge_R)) hri_ge_R
      have hIri_pos : 0 < I₁ (r i) := lt_of_lt_of_le hIR_pos hIR_le_Iri
      have hIri_le_Iri1 : I₁ (r i) ≤ I₁ (r (i + 1)) :=
        ballMeanNorm_monotoneOn hu₁_loc R
          (mem_Ici.mpr (hR_pos.le.trans hri_ge_R))
          (mem_Ici.mpr (hR_pos.le.trans (hri_ge_R.trans hri_lt_ri1.le))) hri_lt_ri1.le
      have hIri1_le_2Iri : I₁ (r (i + 1)) ≤ 2 * I₁ (r i) := by
        by_cases hil : i = l - 1
        · subst hil
          have hsub : l - 1 + 1 = l := Nat.sub_add_cancel hl
          rw [hsub]
          exact hI₁_last_le
        · have hi_lt_pred : i < l - 1 := by omega
          rw [hI₁_eq_pow (i + 1) (by omega), hI₁_eq_pow i hi_le, pow_succ', mul_assoc]
      have hstep := dyadic_step_extendG_bound hf₁ hf₂ hf₁_large hf₂_large hG₂_pos hu₁_loc
        hC₁_pos hC₂_pos hR_pos hri_ge_R hri_lt_ri1 hri1_le_2R hIri_pos
        (h32_left R) (h32_right R)
      have hsub_Ioi : Set.Ioc (I₁ (r i)) (2 * I₁ (r i)) ⊆ Set.Ioi (I₁ R) :=
        fun _ hζ ↦ lt_of_le_of_lt hIR_le_Iri hζ.1
      exact integral_Ioc_decayIntegrand_ge hlam₁ hlam₂
        hG₁_pos hG₂_pos hG₁_mono hG₂_mono hm₁ hm₂ hC₄_pos hσ_pos hε_m₂
        hIR_pos hIR_le_Iri hIri_le_Iri1 hIri1_le_2Iri (sub_pos.mpr hri_lt_ri1) hdr_ge
        hstep (fun _ ↦ rfl) (hΦ_R_int.mono_set hsub_Ioi)
    have hsum_int : ∑ i ∈ Ξ₂, ∫ ζ in Set.Ioc (I₁ (r i)) (2 * I₁ (r i)), Φ_R ζ ≤
        ∫ ζ in Set.Ioi (I₁ R), Φ_R ζ := by
      refine sum_setIntegral_le_of_pairwiseDisjoint Ξ₂
        (fun i ↦ Set.Ioc (I₁ (r i)) (2 * I₁ (r i))) (Set.Ioi (I₁ R)) measurableSet_Ioi
        hΦ_R_int ?_ ?_ ?_ ?_
      · intro ζ hζ
        exact hΦ_R_nn ζ (hIR_pos.trans (mem_Ioi.mp hζ))
      · intro _ _
        exact measurableSet_Ioc
      · intro i hi
        have hi_lt : i < l := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hri_ge_R : R ≤ r i := by
          rw [← hr0]
          exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.zero_le l))
            (mem_Iic.mpr hi_lt.le) (Nat.zero_le i)
        have hIR_le_Iri : I₁ R ≤ I₁ (r i) :=
          ballMeanNorm_monotoneOn hu₁_loc R
            (mem_Ici.mpr hR_pos.le) (mem_Ici.mpr (hR_pos.le.trans hri_ge_R)) hri_ge_R
        exact fun _ hζ ↦ lt_of_le_of_lt hIR_le_Iri hζ.1
      · intro i hi j hj hij
        have hi_le : i ≤ l - 1 :=
          Nat.le_pred_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        have hj_le : j ≤ l - 1 :=
          Nat.le_pred_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · refine Set.Ioc_disjoint_Ioc_of_le ?_
          rw [hI₁_eq_pow i hi_le, hI₁_eq_pow j hj_le]
          have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
            pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
          calc
            2 * ((2 : ℝ) ^ i * I₁ R) = (2 : ℝ) ^ (i + 1) * I₁ R := by rw [pow_succ', mul_assoc]
            _ ≤ (2 : ℝ) ^ j * I₁ R := mul_le_mul_of_nonneg_right hpow hIR_pos.le
        · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm
          rw [hI₁_eq_pow i hi_le, hI₁_eq_pow j hj_le]
          have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
            pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)
          calc
            2 * ((2 : ℝ) ^ j * I₁ R) = (2 : ℝ) ^ (j + 1) * I₁ R := by rw [pow_succ', mul_assoc]
            _ ≤ (2 : ℝ) ^ i * I₁ R := mul_le_mul_of_nonneg_right hpow hIR_pos.le
    have hΦ_le_Ψ_int : ∫ ζ in Set.Ioi (I₁ R), Φ_R ζ ≤ ∫ ζ in Set.Ioi δ, Ψ_δ ζ := by
      calc
        ∫ ζ in Set.Ioi (I₁ R), Φ_R ζ
          ≤ ∫ ζ in Set.Ioi (I₁ R), Ψ_δ ζ := by
            refine setIntegral_mono_on hΦ_R_int
              (hΨ_δ_int.mono_set (Set.Ioi_subset_Ioi hδ_le_IR)) measurableSet_Ioi ?_
            intro ζ hζ
            exact hΦ_R_le_Ψ_δ ζ (hIR_pos.trans (mem_Ioi.mp hζ))
        _ ≤ ∫ ζ in Set.Ioi δ, Ψ_δ ζ := by
            refine setIntegral_mono_set hΨ_δ_int ?_
              (ae_of_all _ fun _ hx ↦ Set.Ioi_subset_Ioi hδ_le_IR hx)
            refine ae_restrict_of_forall_mem measurableSet_Ioi fun ζ hζ ↦ ?_
            have hζ_pos : 0 < ζ := hδ_pos.trans (mem_Ioi.mp hζ)
            exact (hΦ_R_nn ζ hζ_pos).trans (hΦ_R_le_Ψ_δ ζ hζ_pos)
    calc
      (c₆ / 2) * R
        = c₆ * (R / 2) := by ring
      _ ≤ c₆ * ∑ i ∈ Ξ₂, (r (i + 1) - r i) :=
          mul_le_mul_of_nonneg_left hsum_Ξ₂.le hc₆_pos.le
      _ = ∑ i ∈ Ξ₂, c₆ * (r (i + 1) - r i) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Ξ₂, ∫ ζ in Set.Ioc (I₁ (r i)) (2 * I₁ (r i)), Φ_R ζ :=
          Finset.sum_le_sum hterm_Ξ₂
      _ ≤ ∫ ζ in Set.Ioi (I₁ R), Φ_R ζ := hsum_int
      _ ≤ ∫ ζ in Set.Ioi δ, Ψ_δ ζ := hΦ_le_Ψ_int
  let I_val : ℝ := ∫ ζ in Set.Ioi δ, Ψ_δ ζ
  obtain ⟨K, hK⟩ := exists_nat_ge (I_val / (c₆ / 2))
  have hK_lt : I_val < (c₆ / 2) * ((K : ℝ) + 1) := by
    have h1 : I_val ≤ (K : ℝ) * (c₆ / 2) := (div_le_iff₀ (half_pos hc₆_pos)).mp hK
    linarith [half_pos hc₆_pos]
  have hR_large : ((K : ℝ) + 1) ≤ Rseq K := (le_max_right R₀ ((K : ℝ) + 1)).trans (hRseq_ge K)
  have hcontra : (c₆ / 2) * Rseq K ≤ I_val := hbound_k K
  have hmul_le : (c₆ / 2) * ((K : ℝ) + 1) ≤ (c₆ / 2) * Rseq K :=
    mul_le_mul_of_nonneg_left hR_large (half_pos hc₆_pos).le
  linarith

/-- **Lemma 3.4 (`(3.8)` / `L3.4.1`)**: If `(u₁, u₂)` is a non-trivial weak solution of `(1.1)`
and `(2.1)` (`T2.1.1`) holds, then `R⁻¹ ^ n ∫_{B_R} |u₁| dx → 0` as `R → ∞`. -/
theorem lemma_3_4 {n m₁ m₂ : ℕ} (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂)
    (hint : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂) :
    Tendsto (fun R : ℝ ↦
      (R ^ n)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, |u₁ x|)
      atTop (nhds 0) := by
  let ω : ℝ := Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
  have hω_pos : 0 < ω := unit_ball_const_pos n
  let C : ℝ := (2 : ℝ) ^ n * ω
  have hC_pos : 0 < C := by positivity
  have htend := tendsto_ballMeanNorm_left_of_largeScaleIntegralFinite
    hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint
  have hmul : Tendsto (fun R : ℝ ↦ C * ballMeanNorm n u₁ R R) atTop (nhds (C * 0)) :=
    htend.const_mul C
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  rw [ballMeanNorm_def, volume_real_ball_two_mul_eq hn hR]
  change C * ((C * R ^ n)⁻¹ * ∫ x in Metric.ball 0 R, |u₁ x|) =
    (R ^ n)⁻¹ * ∫ x in Metric.ball 0 R, |u₁ x|
  rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]

/-- Corollary of Lemma 3.5: under `(2.5)` (`R2.1.1`), the normalized `L¹` ball average
`ballMeanNorm n u₂ R R` of the second component of any non-trivial weak solution tends to `0`
as `R → ∞`. -/
theorem tendsto_ballMeanNorm_right_of_largeScaleIntegralFinite {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂)
    (hint : largeScaleIntegralFinite m₂ m₁ lam₂ lam₁ g₂ g₁) :
    Tendsto (fun R : ℝ ↦ ballMeanNorm n u₂ R R) atTop (nhds 0) :=
  tendsto_ballMeanNorm_left_of_largeScaleIntegralFinite hn hm₂ hm₁ hab.symm hf₂ hf₁ hb.symm
    hsol.symm (fun h ↦ hnontriv h.symm) hint

/-- **Lemma 3.5 (`L3.5`)**: If `(u₁, u₂)` is a non-trivial weak solution of `(1.1)` and `(2.5)`
(`R2.1.1`) holds, then `R⁻¹ ^ n ∫_{B_R} |u₂| dx → 0` as `R → ∞`. -/
theorem lemma_3_5 {n m₁ m₂ : ℕ} (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂)
    (hint : largeScaleIntegralFinite m₂ m₁ lam₂ lam₁ g₂ g₁) :
    Tendsto (fun R : ℝ ↦
      (R ^ n)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, |u₂ x|)
      atTop (nhds 0) :=
  lemma_3_4 hn hm₂ hm₁ hab.symm hf₂ hf₁ hb.symm hsol.symm (fun h ↦ hnontriv h.symm) hint

end Lemma34And35

end Papers.arxiv_2507_10495

end
