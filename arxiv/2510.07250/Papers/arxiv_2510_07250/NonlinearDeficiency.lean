module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.NonlinearClaim2
public import Papers.arxiv_2510_07250.NonlinearTailBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2510_07250.OptimalKernel

/-!
# Signed-Kernel Deficiency and Jordan-Mass Bounds (`arXiv:2510.07250`)

Proves `signedDeficiency_nonlinear_le_half`, `signedDeficiencyAt_nonlinear_le_half`,
`aux_pf_thm2_part1_a` (`\label{lemma:aux-pf-thm2-part1}` (a)), and `aux_pf_thm2_part1_b` /
`aux_pf_thm2_part1_b_scaled` (`\label{lemma:aux-pf-thm2-part1}` (b)) in Section 2.3 of
Lou, Bresler, and Pananjady (`arXiv:2510.07250`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma ntd_eq (f : ℝ → ℝ) (τ y θ : ℝ) :
    nonlinearTargetDensity f τ y θ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (θ / τ)) ^ 2 / 2)) := by
  change ProbabilityTheory.gaussianPDFReal (f (θ / τ)) 1 y = _
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp [neg_div]

private lemma sDef_eq (Θ : Set ℝ) (σ : ℝ) (S v : ℝ → ℝ → ℝ) :
    signedDeficiency Θ σ S v = sSup ((fun θ ↦ signedDeficiencyAt σ S v θ) '' Θ) := rfl

private lemma jNeg_eq (S : ℝ → ℝ → ℝ) (x : ℝ) :
    jordanNegMass S x = ∫ y : ℝ, max (-S y x) 0 := rfl

private lemma integrable_exp_eighth_mul_gaussianSource (θ : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x) volume := by
  let C : ℝ := Real.exp (θ ^ 2 / 2) * (Real.sqrt (2 * Real.pi))⁻¹
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul C).mono'
    ((Real.continuous_exp.comp ((continuous_id.pow 2).div_const 8)).measurable.mul
      (measurable_gaussianPDFReal _ _)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianSourceDensity_nonneg 1 θ x))]
  have hex : Real.exp (x ^ 2 / 8) * Real.exp (-(x ^ 2 / 4)) =
      Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x
      ≤ Real.exp (x ^ 2 / 8) *
          (Real.exp (θ ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 4)))) :=
        mul_le_mul_of_nonneg_left (gaussianSourceDensity_one_le_exp θ x) (Real.exp_pos _).le
    _ = C * (Real.exp (x ^ 2 / 8) * Real.exp (-(x ^ 2 / 4))) := by dsimp only [C]; ring
    _ = C * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by rw [hex]

/-- Half-factor signed deficiency bound for nonlinear-mean Gaussian targets. -/
theorem signedDeficiency_nonlinear_le_half {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink)
    (hτ_cT : 8 * Real.sqrt 2 * Real.exp 3 * cTildeLink ≤ τ)
    {N : ℕ} (hN : constCLinkB cLink ≤ 2 * (N : ℝ) + 1)
    {Θ : Set ℝ} (hΘ : ∀ θ ∈ Θ, 2 * Real.sqrt 2 * max 1 |θ| ≤ τ) :
    signedDeficiency Θ 1 (truncSignedKernel N 1 (nonlinearTargetDensity f τ))
        (nonlinearTargetDensity f τ) ≤
      (1 / 2 : ℝ) * constCLinkB cLink *
        Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by have := hLink.cTildePos; positivity) hτ_cT
  let v : ℝ → ℝ → ℝ := nonlinearTargetDensity f τ
  have hv_meas : Measurable (Function.uncurry v) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ v p.1 p.2) := by
      simp_rw [v, ntd_eq]
      exact continuous_const.mul (Real.continuous_exp.comp (((continuous_fst.sub
        (hLink.smooth.continuous.comp (continuous_snd.div_const τ))).pow 2).div_const 2).neg)
    exact hcont.measurable
  have hreg := targetRegularity_nonlinearTarget hLink hτ_pos hΘ
  let a : ℝ → ℕ → ℝ → ℝ := fun θ k y ↦
    |∫ x : ℝ, v y (θ + Real.sqrt 2 * x) * normHermite (2 * (N + 1 + k)) x * Real.exp (-x ^ 2)|
  have ha_each : ∀ θ ∈ Θ, ∀ k : ℕ, Integrable (a θ k) volume ∧
      (∫ y : ℝ, a θ k y) ≤ 42 * Real.exp (1 + (cLink : ℝ)) *
        Real.exp (-((Real.exp 1)⁻¹ * ((2 * (N + 1 + k) : ℕ) : ℝ) ^
          ((2 * (1 + cLink) : ℝ)⁻¹))) := fun θ hθ k ↦
    hermite_proj_abs_integral_le hLink hτ_cT hN (hΘ θ hθ) (by omega)
  obtain ⟨hsum_e, htail_le⟩ := exp_tail_sum_le cLink N hN
  have hsum_a : ∀ θ ∈ Θ, Summable (fun k : ℕ ↦ ∫ y : ℝ, a θ k y) := fun θ hθ ↦
    (Summable.mul_left (42 * Real.exp (1 + (cLink : ℝ))) hsum_e).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun k ↦ (ha_each θ hθ k).2)
  have hton : ∀ θ ∈ Θ, (∀ᵐ y : ℝ, Summable fun k : ℕ ↦ a θ k y) ∧
      Integrable (fun y : ℝ ↦ ∑' k : ℕ, a θ k y) volume ∧
      (∫ y : ℝ, ∑' k : ℕ, a θ k y) = ∑' k : ℕ, ∫ y : ℝ, a θ k y := fun θ hθ ↦
    integrable_tsum_nonneg (fun k ↦ (ha_each θ hθ k).1) (fun _ _ ↦ abs_nonneg _) (hsum_a θ hθ)
  let B : ℝ := 42 * Real.exp (1 + (cLink : ℝ)) *
    (4 * (1 + (cLink : ℝ)) ^ 2 * Real.exp 1 * (2 * (N : ℝ) + 1) *
      Real.exp (-((Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))))
  have hpt_bd : ∀ θ ∈ Θ, (∫ y : ℝ, ∑' k : ℕ, a θ k y) ≤ B := fun θ hθ ↦ by
    rw [(hton θ hθ).2.2]
    calc (∑' k : ℕ, ∫ y : ℝ, a θ k y)
        ≤ ∑' k : ℕ, 42 * Real.exp (1 + (cLink : ℝ)) *
            Real.exp (-((Real.exp 1)⁻¹ * ((2 * (N + 1 + k) : ℕ) : ℝ) ^
              ((2 * (1 + cLink) : ℝ)⁻¹))) :=
          (hsum_a θ hθ).tsum_le_tsum (fun k ↦ (ha_each θ hθ k).2)
            (Summable.mul_left (42 * Real.exp (1 + (cLink : ℝ))) hsum_e)
      _ = 42 * Real.exp (1 + (cLink : ℝ)) * ∑' k : ℕ, _ := tsum_mul_left
      _ ≤ B := by dsimp only [B]; gcongr
  have hdec := lemma_tv_deficiency_decompose one_pos hreg hv_meas N
    (fun θ hθ ↦ by simpa only [mul_one] using (hton θ hθ).1)
    (fun θ hθ ↦ by simpa only [mul_one] using (hton θ hθ).2.1)
    ⟨B, fun _ ⟨θ, hθ, hr⟩ ↦ hr ▸ by simpa only [mul_one] using hpt_bd θ hθ⟩
  have hsup_le : sSup ((fun θ ↦ ∫ y : ℝ, ∑' k : ℕ, |∫ x : ℝ, v y (θ + Real.sqrt 2 * 1 * x) *
      normHermite (2 * (N + 1 + k)) x * Real.exp (-x ^ 2)|) '' Θ) ≤ B :=
    Real.sSup_le (fun _ ⟨θ, hθ, hr⟩ ↦ hr ▸ by simpa only [mul_one] using hpt_bd θ hθ)
      (by positivity)
  let b : ℕ := 2 * (1 + cLink)
  let u : ℝ := (2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((b : ℝ)⁻¹)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hb_sq : (4 : ℝ) * (1 + (cLink : ℝ)) ^ 2 ≤ (2 * Real.exp 1) ^ b := by
    have h4b : ∀ m : ℕ, 2 ≤ m → m ^ 2 ≤ 4 ^ m := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h1 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
        exact h1.trans ((Nat.mul_le_mul_left 4 ih).trans_eq (by ring))
    have h1 : ((b : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ b := by exact_mod_cast h4b b (by omega)
    have h2 : (4 : ℝ) ^ b ≤ (2 * Real.exp 1) ^ b := pow_le_pow_left₀ zero_le_four (by linarith) b
    calc (4 : ℝ) * (1 + (cLink : ℝ)) ^ 2 = (b : ℝ) ^ 2 := by dsimp [b]; push_cast; ring
      _ ≤ (2 * Real.exp 1) ^ b := h1.trans h2
  have hu_pow : (2 * (N : ℝ) + 1) * Real.exp (-u) ≤
      (2 * Real.exp 1) ^ b * Real.exp ((b : ℝ) ^ 2 - b) := by
    have h2N : 2 * (N : ℝ) + 1 = (2 * Real.exp 1) ^ b * u ^ b := by
      dsimp only [u]
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
        ← Real.rpow_natCast _ b, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity),
        Real.rpow_one]
    have hub : u ^ b * Real.exp (-u) ≤ (b ! : ℝ) := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (b ! : ℝ))).mp
        (Real.pow_div_factorial_le_exp u hu0 b)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
      rwa [mul_assoc (Real.exp u), mul_comm (b ! : ℝ), ← mul_assoc (Real.exp u),
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
    have hfac_b : (b ! : ℝ) ≤ Real.exp ((b : ℝ) ^ 2 - b) := by
      have h1 : (b ! : ℝ) ≤ (b : ℝ) ^ b := by exact_mod_cast Nat.factorial_le_pow b
      have h2 : (b : ℝ) ≤ Real.exp ((b : ℝ) - 1) := by linarith [Real.add_one_le_exp ((b : ℝ) - 1)]
      calc (b ! : ℝ) ≤ (b : ℝ) ^ b := h1
        _ ≤ (Real.exp ((b : ℝ) - 1)) ^ b := pow_le_pow_left₀ (by positivity) h2 b
        _ = Real.exp ((b : ℝ) ^ 2 - b) := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h2N, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hub.trans hfac_b) (by positivity)
  have hB_le : B ≤ constCLinkB cLink * Real.exp (-u) := by
    have h42 : (42 : ℝ) ≤ 32 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h2u : -((Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹)) = -u + -u := by
      dsimp only [u, b]; push_cast; ring
    have he_comb : Real.exp (1 + (cLink : ℝ)) * Real.exp 1 * Real.exp ((b : ℝ) ^ 2 - b) ≤
        Real.exp (4 * (1 + (cLink : ℝ)) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [b]; push_cast; nlinarith
    have hC_eq : 32 * Real.pi ^ 2 * ((2 * Real.exp 1) ^ b * (2 * Real.exp 1) ^ b) *
        Real.exp (4 * (1 + (cLink : ℝ)) ^ 2) = constCLinkB cLink := by
      rw [constCLinkB_def, ← pow_add]
      dsimp only [b]; rw [show 2 * (1 + cLink) + 2 * (1 + cLink) = 4 * (1 + cLink) by ring]
    calc B = 42 * (Real.exp (1 + (cLink : ℝ)) * Real.exp 1) * (4 * (1 + (cLink : ℝ)) ^ 2) *
            ((2 * (N : ℝ) + 1) * Real.exp (-u)) * Real.exp (-u) := by
          dsimp only [B]; rw [h2u, Real.exp_add (-u) (-u)]; ring
      _ ≤ (32 * Real.pi ^ 2) * (Real.exp (1 + (cLink : ℝ)) * Real.exp 1) *
            (2 * Real.exp 1) ^ b * ((2 * Real.exp 1) ^ b * Real.exp ((b : ℝ) ^ 2 - b)) *
            Real.exp (-u) := by gcongr
      _ = 32 * Real.pi ^ 2 * ((2 * Real.exp 1) ^ b * (2 * Real.exp 1) ^ b) *
            (Real.exp (1 + (cLink : ℝ)) * Real.exp 1 * Real.exp ((b : ℝ) ^ 2 - b)) *
            Real.exp (-u) := by ring
      _ ≤ constCLinkB cLink * Real.exp (-u) := by
          rw [← hC_eq]; gcongr
  have hu_eq : u = (2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹) := by
    dsimp only [u, b]; push_cast; rfl
  rw [← hu_eq]
  exact hdec.trans (by
    calc (1 / 2 : ℝ) * sSup _ ≤ (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_left hsup_le (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (constCLinkB cLink * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left hB_le (by norm_num)
      _ = _ := by ring)

/-- Signed-kernel deficiency bound (`\label{lemma:aux-pf-thm2-part1}` (a)) for nonlinear-mean
Gaussian targets. -/
theorem aux_pf_thm2_part1_a {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink)
    (hτ_cT : 8 * Real.sqrt 2 * Real.exp 3 * cTildeLink ≤ τ)
    {N : ℕ} (hN : constCLinkB cLink ≤ 2 * (N : ℝ) + 1)
    {Θ : Set ℝ} (hΘ : ∀ θ ∈ Θ, 2 * Real.sqrt 2 * max 1 |θ| ≤ τ) :
    signedDeficiency Θ 1 (truncSignedKernel N 1 (nonlinearTargetDensity f τ))
        (nonlinearTargetDensity f τ) ≤
      constCLinkB cLink *
        Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) := by
  have h1 := signedDeficiency_nonlinear_le_half hLink hτ_cT hN hΘ
  have h2 : (1 / 2 : ℝ) * constCLinkB cLink *
      Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) ≤
      constCLinkB cLink *
      Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) := by
    have hp : 0 ≤ constCLinkB cLink *
        Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) :=
      mul_nonneg (constCLinkB_pos cLink).le (Real.exp_pos _).le
    linarith
  exact h1.trans h2

/-- Pointwise half-factor signed deficiency bound for nonlinear-mean Gaussian targets. -/
theorem signedDeficiencyAt_nonlinear_le_half {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink)
    (hτ_cT : 8 * Real.sqrt 2 * Real.exp 3 * cTildeLink ≤ τ)
    {N : ℕ} (hN : constCLinkB cLink ≤ 2 * (N : ℝ) + 1)
    {θ : ℝ} (hθ : 2 * Real.sqrt 2 * max 1 |θ| ≤ τ) :
    signedDeficiencyAt 1 (truncSignedKernel N 1 (nonlinearTargetDensity f τ))
        (nonlinearTargetDensity f τ) θ ≤
      (1 / 2 : ℝ) * constCLinkB cLink *
        Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) := by
  have h := signedDeficiency_nonlinear_le_half hLink hτ_cT hN
    (Θ := {θ}) (fun θ' hθ' ↦ hθ' ▸ hθ)
  rwa [sDef_eq, Set.image_singleton, csSup_singleton] at h

/-- Core Jordan-mass tail bound (`\label{lemma:aux-pf-thm2-part1}` (b)) parameterized by the
positivity-ball radius `r ≥ 1`. -/
theorem aux_pf_thm2_part1_b_core {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {cTildeLink τ r : ℝ}
    (hcT : 0 < cTildeLink) (hτ_pos : 0 < τ) (hr : 1 ≤ r) (N : ℕ)
    (hpos_ball : ∀ {x y : ℝ}, |x| ≤ τ → |y - f (x / τ)| ≤ Real.sqrt r →
      0 ≤ truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x)
    (hL_bd : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2)
    (hLTildeBdd : BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (2 * N),
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * ((2 * N : ℕ) : ℝ))))) '' {x : ℝ | 1 ≤ |x|}))
    (hLTilde_bd : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2)
    (Θ : Set ℝ) (hΘ_bdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) :
    (∀ x : ℝ, Integrable (fun y : ℝ ↦ truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x)
      volume) ∧
    (∀ x : ℝ, 1 ≤ jordanPosMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x) ∧
    (∀ θ : ℝ, Integrable (fun x : ℝ ↦
      (|jordanPosMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x - 1| +
        jordanNegMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x) *
        gaussianSourceDensity 1 θ x) volume) ∧
    (∀ θ : ℝ, (1 / 2 : ℝ) * ∫ x : ℝ,
      (|jordanPosMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x - 1| +
        jordanNegMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x) *
        gaussianSourceDensity 1 θ x ≤
      12 * Real.exp (-r / 8) + 15 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) ∧
    (1 / 2 : ℝ) * sSup ((fun θ : ℝ ↦ ∫ x : ℝ,
      (|jordanPosMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x - 1| +
        jordanNegMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x) *
        gaussianSourceDensity 1 θ x) '' Θ) ≤
      12 * Real.exp (-r / 8) +
        15 * sSup ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ) := by
  let v := nonlinearTargetDensity f τ
  let S := truncSignedKernel N 1 v
  have hv_cd : ∀ y : ℝ, ContDiff ℝ ⊤ (fun t ↦ v y t) := fun y ↦ by
    rw [show (fun t ↦ v y t) = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((y - f (t / τ)) ^ 2 / 2)) from funext fun t ↦ ntd_eq ..]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      (((contDiff_const.sub (hf.comp (contDiff_id.div_const τ))).pow 2).div_const 2).neg)
  have hv_meas : Measurable (Function.uncurry v) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ v p.1 p.2) := by
      simp_rw [v, ntd_eq]
      exact continuous_const.mul (Real.continuous_exp.comp (((continuous_fst.sub
        (hf.continuous.comp (continuous_snd.div_const τ))).pow 2).div_const 2).neg)
    exact hcont.measurable
  have hS_meas : Measurable (Function.uncurry S) :=
    measurable_uncurry_truncSignedKernel N 1 hv_meas hv_cd
  have hS_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ S y x) volume :=
    fun x ↦ (jordanMass_nonlinearTarget_int_and_one hf hτ_pos N x).1
  have hp_one : ∀ x : ℝ, 1 ≤ jordanPosMass S x :=
    fun x ↦ (jordanMass_nonlinearTarget_int_and_one hf hτ_pos N x).2.2.1
  have hcase1 : ∀ x : ℝ, |x| ≤ τ →
      |jordanPosMass S x - 1| + jordanNegMass S x ≤ 24 * Real.exp (-r / 8) := fun x hx ↦
    (jordanMass_nonlinearTarget_case1 hf hcT hτ_pos hr N hpos_ball hL_bd hx).2
  have hcase2 : ∀ x : ℝ, τ < |x| →
      |jordanPosMass S x - 1| + jordanNegMass S x ≤ 4 * Real.sqrt Real.pi * Real.exp (x ^ 2 / 8) :=
    fun x hx ↦ jordanMass_nonlinearTarget_case2 hf hcT hτ_pos N hLTildeBdd hLTilde_bd hx
  have hm_mass : ∀ θ : ℝ, Measurable fun x : ℝ ↦
      (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x := fun θ ↦ by
    have hm1 : Measurable (jordanPosMass S) :=
      ((hS_meas.comp measurable_swap).max
        measurable_const).stronglyMeasurable.integral_prod_right.measurable
    have hm2 : Measurable (jordanNegMass S) :=
      ((hS_meas.comp measurable_swap).neg.max
        measurable_const).stronglyMeasurable.integral_prod_right.measurable
    exact ((continuous_abs.measurable.comp (hm1.sub_const 1)).add hm2).mul
      (measurable_gaussianPDFReal _ _)
  have hmass_int : ∀ θ : ℝ, Integrable (fun x : ℝ ↦
      (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x) volume := by
    intro θ
    have hu_int : Integrable (gaussianSourceDensity 1 θ) volume :=
      integrable_gaussianPDFReal θ (Real.toNNReal (1 ^ 2))
    have hexp_int : Integrable (fun x : ℝ ↦
        4 * Real.sqrt Real.pi * (Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x)) volume :=
      (integrable_exp_eighth_mul_gaussianSource θ).const_mul (4 * Real.sqrt Real.pi)
    refine ((hu_int.const_mul (24 * Real.exp (-r / 8))).add hexp_int).mono'
      (hm_mass θ).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hq0 : 0 ≤ jordanNegMass S x := jNeg_eq S x ▸ integral_nonneg fun _ ↦ le_max_right _ 0
    have hnn : 0 ≤ (|jordanPosMass S x - 1| + jordanNegMass S x) *
        gaussianSourceDensity 1 θ x :=
      mul_nonneg (add_nonneg (abs_nonneg _) hq0) (gaussianSourceDensity_nonneg 1 θ x)
    rw [Real.norm_of_nonneg hnn]
    by_cases hx : |x| ≤ τ
    · have h1 := mul_le_mul_of_nonneg_right (hcase1 x hx) (gaussianSourceDensity_nonneg 1 θ x)
      exact h1.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (mul_nonneg (Real.exp_pos _).le (gaussianSourceDensity_nonneg 1 θ x))))
    · have h2 : (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x ≤
          4 * Real.sqrt Real.pi * (Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x) :=
        (mul_le_mul_of_nonneg_right (hcase2 x (lt_of_not_ge hx))
          (gaussianSourceDensity_nonneg 1 θ x)).trans_eq (by ring)
      exact h2.trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
        (gaussianSourceDensity_nonneg 1 θ x)))
  have hpt_int : ∀ θ : ℝ, (1 / 2 : ℝ) * ∫ x : ℝ,
      (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x ≤
      12 * Real.exp (-r / 8) + 15 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8) := fun θ ↦ by
    have hu_int : Integrable (gaussianSourceDensity 1 θ) volume :=
      integrable_gaussianPDFReal θ (Real.toNNReal (1 ^ 2))
    have hu_one : (∫ x : ℝ, gaussianSourceDensity 1 θ x) = 1 :=
      integral_gaussianPDFReal_eq_one θ (Real.toNNReal_pos.mpr (by positivity)).ne'
    have hI1 : ∫ x in Set.Icc (-τ) τ,
        (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x ≤
        24 * Real.exp (-r / 8) := by
      calc ∫ x in Set.Icc (-τ) τ,
            (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x
          ≤ ∫ x in Set.Icc (-τ) τ, (24 * Real.exp (-r / 8)) * gaussianSourceDensity 1 θ x :=
            setIntegral_mono_on (hmass_int θ).integrableOn
              (hu_int.const_mul (24 * Real.exp (-r / 8))).integrableOn measurableSet_Icc
              fun x hx ↦ mul_le_mul_of_nonneg_right (hcase1 x (abs_le.mpr hx))
                (gaussianSourceDensity_nonneg 1 θ x)
        _ ≤ ∫ x : ℝ, (24 * Real.exp (-r / 8)) * gaussianSourceDensity 1 θ x :=
            setIntegral_le_integral (hu_int.const_mul _)
              (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (gaussianSourceDensity_nonneg 1 θ x))
        _ = 24 * Real.exp (-r / 8) := by rw [integral_const_mul, hu_one, mul_one]
    have hI2 : ∫ x in (Set.Icc (-τ) τ)ᶜ,
        (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x ≤
        30 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8) := by
      have hexp_int := integrable_exp_eighth_mul_gaussianSource θ
      have h8pi : 8 * Real.sqrt Real.pi ≤ 30 := by
        have hsqrt : Real.sqrt Real.pi ≤ 2 :=
          Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith [Real.pi_lt_four]⟩
        linarith
      calc ∫ x in (Set.Icc (-τ) τ)ᶜ,
            (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x
          ≤ ∫ x in (Set.Icc (-τ) τ)ᶜ, (4 * Real.sqrt Real.pi) *
              (Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x) := by
            refine setIntegral_mono_on (hmass_int θ).integrableOn
              (hexp_int.const_mul (4 * Real.sqrt Real.pi)).integrableOn measurableSet_Icc.compl
              fun x hx ↦ ?_
            have hgt : τ < |x| := by
              by_contra hle
              exact hx (abs_le.mp (le_of_not_gt hle))
            exact (mul_le_mul_of_nonneg_right (hcase2 x hgt)
              (gaussianSourceDensity_nonneg 1 θ x)).trans_eq (by ring)
        _ = (4 * Real.sqrt Real.pi) * ∫ x in (Set.Icc (-τ) τ)ᶜ,
              Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x := integral_const_mul _ _
        _ ≤ (4 * Real.sqrt Real.pi) * (2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_compl_Icc_exp_mul_gaussianSourceDensity_one_le hτ_pos.le θ)
              (by positivity)
        _ = 8 * Real.sqrt Real.pi * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8) := by ring
        _ ≤ 30 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8) := by gcongr
    have hsum : ∫ x : ℝ, (|jordanPosMass S x - 1| + jordanNegMass S x) *
        gaussianSourceDensity 1 θ x ≤
        24 * Real.exp (-r / 8) + 30 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8) := by
      rw [← integral_add_compl measurableSet_Icc (hmass_int θ)]
      exact add_le_add hI1 hI2
    linarith
  have hsup_bd : (1 / 2 : ℝ) * sSup ((fun θ : ℝ ↦ ∫ x : ℝ,
      (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x) '' Θ) ≤
      12 * Real.exp (-r / 8) +
        15 * sSup ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ) := by
    have hbdd_exp : BddAbove ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ) := by
      obtain ⟨Mθ, hMθ⟩ := hΘ_bdd
      refine ⟨Real.exp (Mθ / 2 - τ ^ 2 / 8), fun _ ⟨θ, hθ, hr_eq⟩ ↦ ?_⟩
      rw [← hr_eq]
      exact Real.exp_le_exp.mpr (by linarith [hMθ ⟨θ, hθ, rfl⟩])
    have hsup_nn : 0 ≤ sSup ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ) :=
      Real.sSup_nonneg fun _ ⟨_, _, hr_eq⟩ ↦ hr_eq ▸ (Real.exp_pos _).le
    have hsSup_le : sSup ((fun θ : ℝ ↦ ∫ x : ℝ,
        (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x) '' Θ) ≤
        2 * (12 * Real.exp (-r / 8) +
          15 * sSup ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ)) := by
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨θ, hθ, rfl⟩
      have h1 := hpt_int θ
      have h2 : Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8) ≤
          sSup ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ) :=
        le_csSup hbdd_exp ⟨θ, hθ, rfl⟩
      linarith
    linarith
  exact ⟨hS_int, hp_one, hmass_int, hpt_int, hsup_bd⟩

/-- Jordan-mass tail bound (`\label{lemma:aux-pf-thm2-part1}` (b)) under the repaired quadratic
`linkL` condition giving `12 * exp (-τ / 8)`. -/
theorem aux_pf_thm2_part1_b {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {cTildeLink τ : ℝ}
    (hcT : 0 < cTildeLink) (N : ℕ) (hN : 1 ≤ N)
    (hτ_L : 4 * Real.exp 3 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ) ≤ τ)
    (hLTildeBdd : BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (2 * N),
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * ((2 * N : ℕ) : ℝ))))) '' {x : ℝ | 1 ≤ |x|}))
    (hLTilde_bd : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2)
    (Θ : Set ℝ) (hΘ_bdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) :
    (1 / 2 : ℝ) * sSup ((fun θ : ℝ ↦ ∫ x : ℝ,
      (|jordanPosMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x - 1| +
        jordanNegMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x) *
        gaussianSourceDensity 1 θ x) '' Θ) ≤
      12 * Real.exp (-τ / 8) +
        15 * sSup ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    have h : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ zero_le_two he1 3
    rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
  have h1c : (1 : ℝ) ≤ (cTildeLink ⊔ 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
  have h1L : (1 : ℝ) ≤ (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hτ1 : 1 ≤ τ :=
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) h1c) h1L) hN1).trans hτ_L
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ1
  have hL_sq : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2 := by
    have h4e3 : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
        (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ) ≤
        (4 * Real.exp 3 * (cTildeLink ⊔ 1) ^ 2 *
          (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ)) ^ 2 := by
      have he4 : Real.exp 2 ≤ Real.exp 6 := Real.exp_le_exp.mpr (by norm_num)
      have hc4 : (cTildeLink ⊔ 1) ^ 2 ≤ ((cTildeLink ⊔ 1) ^ 2) ^ 2 :=
        le_self_pow₀ h1c (by norm_num)
      have hL4 : (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 ≤
          ((linkL f cTildeLink (2 * N) ⊔ 1) ^ 2) ^ 2 := le_self_pow₀ h1L (by norm_num)
      have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ hN1 (by norm_num)
      have he6 : (Real.exp 3) ^ 2 = Real.exp 6 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      calc 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
            (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ)
          ≤ 16 * Real.exp 6 * ((cTildeLink ⊔ 1) ^ 2) ^ 2 *
              ((linkL f cTildeLink (2 * N) ⊔ 1) ^ 2) ^ 2 * (N : ℝ) ^ 2 := by gcongr
        _ = _ := by rw [← he6]; ring
    exact h4e3.trans (pow_le_pow_left₀ (by positivity) hτ_L 2)
  exact (aux_pf_thm2_part1_b_core hf hcT hτ_pos hτ1 N
    (fun hx hy ↦ positivity_nonlinear_a hf hcT N hN hτ_L hx hy)
    hL_sq hLTildeBdd hLTilde_bd Θ hΘ_bdd).2.2.2.2

/-- Scaled Jordan-mass tail bound (`\label{lemma:aux-pf-thm2-part1}` (b)) with linear `linkL`
hypothesis and radius `r = τ / (linkL f cTildeLink (2 * N) ⊔ 1)`. -/
theorem aux_pf_thm2_part1_b_scaled {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {cTildeLink τ : ℝ}
    (hcT : 0 < cTildeLink) (N : ℕ) (hN : 1 ≤ N)
    (hτ_L : 8 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) * (N : ℝ) ≤ τ)
    (hL_bd : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2)
    (hLTildeBdd : BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (2 * N),
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * ((2 * N : ℕ) : ℝ))))) '' {x : ℝ | 1 ≤ |x|}))
    (hLTilde_bd : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2)
    (Θ : Set ℝ) (hΘ_bdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) :
    let r : ℝ := τ / (linkL f cTildeLink (2 * N) ⊔ 1)
    (∀ x : ℝ, Integrable (fun y : ℝ ↦ truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x)
      volume) ∧
    (∀ x : ℝ, 1 ≤ jordanPosMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x) ∧
    (∀ θ : ℝ, Integrable (fun x : ℝ ↦
      (|jordanPosMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x - 1| +
        jordanNegMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x) *
        gaussianSourceDensity 1 θ x) volume) ∧
    (1 / 2 : ℝ) * sSup ((fun θ : ℝ ↦ ∫ x : ℝ,
      (|jordanPosMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x - 1| +
        jordanNegMass (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) x) *
        gaussianSourceDensity 1 θ x) '' Θ) ≤
      12 * Real.exp (-r / 8) +
        15 * sSup ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ) := by
  intro r
  let L₀ : ℝ := linkL f cTildeLink (2 * N) ⊔ 1
  have hL0_pos : 0 < L₀ := zero_lt_one.trans_le (le_max_right _ _)
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ zero_le_two he1 2
    rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
  have h1c : (1 : ℝ) ≤ (cTildeLink ⊔ 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1_cN : 1 ≤ 8 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * (N : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) h1c) hN1
  have hL_le_τ : L₀ ≤ τ :=
    (le_mul_of_one_le_left hL0_pos.le h1_cN).trans (hτ_L.trans_eq' (by ring))
  have hτ_pos : 0 < τ := hL0_pos.trans_le hL_le_τ
  have hr1 : 1 ≤ r := (one_le_div hL0_pos).mpr hL_le_τ
  obtain ⟨h1, h2, h3, _, h5⟩ := aux_pf_thm2_part1_b_core hf hcT hτ_pos hr1 N
    (fun hx hy ↦ positivity_nonlinear_a_scaled hf hcT N hN hτ_L hx hy)
    hL_bd hLTildeBdd hLTilde_bd Θ hΘ_bdd
  exact ⟨h1, h2, h3, h5⟩

end Papers.arxiv_2510_07250
