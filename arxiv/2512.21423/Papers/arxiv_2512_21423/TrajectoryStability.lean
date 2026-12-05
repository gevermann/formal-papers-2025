module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabir Narayanan, Abigail Perryman, A. Shadi
   Tahvildar-Zadeh, "Asymptotic Momentum of Dirac Particles in One Space Dimension",
   arXiv:2512.21423 (v2), https://arxiv.org/abs/2512.21423v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2512_21423.Barriers
public import Papers.arxiv_2512_21423.Defs
public import Papers.arxiv_2512_21423.DiracCauchy
public import Papers.arxiv_2512_21423.StationaryPhase

import PaperLib.Analysis.ODE.NonlinearComparison
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2512_21423.BlochAndPackets
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Trajectory Stability, Guiding Flow, and Reynolds Equivariance

Velocity perturbation estimates, uniform stationary-phase trajectory closeness, guiding ODE flow
theory, light-cone density positivity, and Reynolds equivariance for `arXiv:2512.21423v2` (§3.3,
lines 586–643, eqs. (70)–(71)) under standard Lean axioms, generalized to arbitrary normalized
complex spinor initial data `(aMinus, aPlus) : ℂ × ℂ` (`spaUComplex`, `psiComplexInit`,
`spaVelocityComplex`).

## Main declarations

- `bohmVelocity_sub_le`: pointwise Bohmian velocity perturbation bound (Lemma 3.4).
- `diracDensity_spaUComplex_bounds`, `exists_spaVelocityComplex_lipschitz`,
  `diracDensity_spaUPos_lower_bound`, `exists_spaVelocity_lipschitz`: uniform-in-`w` density and
  Lipschitz velocity bounds on `[0, T] × [-R, R]`.
- `trajectory_closeness_spa_complex_of_bounds`, `trajectory_closeness_spa_complex`,
  `trajectory_closeness_spa_of_bounds`, `trajectory_closeness_spa`: uniform trajectory closeness on
  `[t₁, T]` (Lemma 3.4).
- `isMacroDiracSolution_diracBesselSmooth_psiComplexInit`,
  `contDiff_diracBesselSmooth_psiComplexInit`, `contDiffOn_diracBesselSol_psiComplexInit`,
  `contDiff_spaUComplex`, `contDiff_psiMixedInit`,
  `isMacroDiracSolution_diracBesselSmooth_psiMixedInit`,
  `contDiff_diracBesselSmooth_psiMixedInit`, `contDiffOn_diracBesselSol_psiMixedInit`,
  `contDiff_spaUMixed`, `contDiff_spaUPos`: regularity of Bessel solutions and SPA profiles.
- `exists_pos_diracDensity_diracBesselSmooth_complex`,
  `exists_pos_diracDensity_diracBesselSmooth_complex_cone`,
  `exists_pos_diracDensity_diracBesselSmooth`, `exists_pos_diracDensity_diracBesselSmooth_cone`:
  strict density positivity on rectangles and forward light cones.
- `bohmClampedField`, `bohmTrajectory`, `hasDerivWithinAt_bohmTrajectory`,
  `eq_bohmTrajectory_of_hasDerivAt`, `bohmTrajectory_lt_of_lt`,
  `dirac_continuity_integral_eq`, `dirac_equilibrium_equivariance`: guiding flow theory and Reynolds
  equivariance.

## Source notes

None.
-/

public noncomputable section
namespace Papers.arxiv_2512_21423
open Complex (I)
open Filter MeasureTheory Real Set
open scoped ContDiff Real Topology

/-! ### 1. Pointwise Velocity Perturbation Bound (Lemma 3.4, eqs. (70)–(71)) -/

/-- Pointwise Bohmian velocity perturbation bound (Lemma 3.4, eq. (71)). -/
theorem bohmVelocity_sub_le {U V : Fin 2 → ℂ} {ε δ C : ℝ} (hε : 0 ≤ ε) (hC : 0 < C)
    (hV0 : ‖V 0‖ ≤ ε) (hV1 : ‖V 1‖ ≤ ε) (hU_lb : δ ≤ diracDensity U)
    (hU_ub : diracDensity U ≤ 2 * C ^ 2) (hsmall : 4 * C * ε < δ) :
    0 < diracDensity (U + V) ∧
      |bohmVelocity (U + V) - bohmVelocity U| ≤ 2 * (ε + 2 * C) * ε / (δ - 4 * C * ε) := by
  set u₀ := ‖U 0‖; set u₁ := ‖U 1‖; set v₀ := ‖V 0‖; set v₁ := ‖V 1‖
  set ρ := diracDensity U; set ρ' := diracDensity (U + V)
  have hden : 0 < δ - 4 * C * ε := sub_pos.mpr hsmall
  have hρ_eq : ρ = u₀ ^ 2 + u₁ ^ 2 := diracDensity_def U
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (lt_of_le_of_lt (by positivity) hsmall) hU_lb
  have hu_sum : u₀ + u₁ ≤ 2 * C :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg (u₀ - u₁), hρ_eq ▸ hU_ub]) (by positivity)
  have hrev (i : Fin 2) : (‖U i‖ - ‖V i‖) ^ 2 ≤ ‖U i + V i‖ ^ 2 := by
    simpa [abs_sq] using sq_le_sq.mpr
      (by simpa [sub_neg_eq_add, norm_neg] using abs_norm_sub_norm_le (U i) (-V i))
  have hρ'_lb : δ - 4 * C * ε ≤ ρ' := by
    have : ‖U 0 + V 0‖ ^ 2 + ‖U 1 + V 1‖ ^ 2 = ρ' := (diracDensity_def (U + V)).symm
    nlinarith [hrev 0, hrev 1, sq_nonneg v₀, sq_nonneg v₁, norm_nonneg (U 0), norm_nonneg (U 1)]
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hden hρ'_lb; refine ⟨hρ'_pos, ?_⟩
  let Δ₀ := ‖U 0 + V 0‖ ^ 2 - u₀ ^ 2; let Δ₁ := ‖U 1 + V 1‖ ^ 2 - u₁ ^ 2
  have hbU : bohmVelocity U = (u₀ ^ 2 - u₁ ^ 2) / ρ := by rw [bohmVelocity_def, ← hρ_eq]
  have hvel_eq : bohmVelocity (U + V) - bohmVelocity U =
      ((1 - bohmVelocity U) * Δ₀ - (1 + bohmVelocity U) * Δ₁) / ρ' := by
    rw [bohmVelocity_def, hbU]; change (‖(U + V) 0‖ ^ 2 - ‖(U + V) 1‖ ^ 2) / ρ' - _ = _
    field_simp [hρ_pos.ne', hρ'_pos.ne']
    simp only [ρ', diracDensity_def, Pi.add_apply, Δ₀, Δ₁]; rw [hρ_eq]; ring
  have hΔ (i : Fin 2) : |‖U i + V i‖ ^ 2 - ‖U i‖ ^ 2| ≤ 2 * ‖U i‖ * ε + ε ^ 2 := by
    have hi : ‖V i‖ ≤ ε := by fin_cases i <;> assumption
    have h1 : |‖U i + V i‖ - ‖U i‖| ≤ ε :=
      (abs_norm_sub_norm_le (U i + V i) (U i)).trans (by rw [add_sub_cancel_left]; exact hi)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul (by linarith [norm_add_le (U i) (V i)] : ‖U i + V i‖ + ‖U i‖ ≤
      2 * ‖U i‖ + ε) h1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h1m_eq : 1 - bohmVelocity U = 2 * u₁ ^ 2 / ρ := by
    rw [hbU]; field_simp [hρ_pos.ne']; rw [hρ_eq]; ring
  have h1p_eq : 1 + bohmVelocity U = 2 * u₀ ^ 2 / ρ := by
    rw [hbU]; field_simp [hρ_pos.ne']; rw [hρ_eq]; ring
  have h1m : 0 ≤ 1 - bohmVelocity U := by rw [h1m_eq]; positivity
  have h1p : 0 ≤ 1 + bohmVelocity U := by rw [h1p_eq]; positivity
  have hcross : (1 - bohmVelocity U) * u₀ + (1 + bohmVelocity U) * u₁ ≤ 2 * C := by
    rw [h1m_eq, h1p_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hρ_pos]
    exact ((mul_le_mul (by nlinarith [sq_nonneg (u₀ - u₁)] : 2 * u₀ * u₁ ≤ u₀ ^ 2 + u₁ ^ 2)
      hu_sum (by positivity) (by positivity)).trans_eq' (by ring)).trans_eq
      (by rw [← hρ_eq]; ring)
  have hnum : |(1 - bohmVelocity U) * Δ₀ - (1 + bohmVelocity U) * Δ₁| ≤ 2 * (ε + 2 * C) * ε :=
    (abs_sub _ _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg h1m, abs_of_nonneg h1p]
      nlinarith [add_le_add (mul_le_mul_of_nonneg_left (hΔ 0) h1m)
        (mul_le_mul_of_nonneg_left (hΔ 1) h1p)]
  rw [hvel_eq, abs_div, abs_of_pos hρ'_pos]; exact div_le_div₀ (by positivity) hnum hden hρ'_lb

/-! ### 2. Uniform-in-$w$ Bounds for `spaUComplex` and `spaUPos` -/

private lemma gaussianAmp_le_const {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianAmp σ x ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) := gaussianAmp_def σ x ▸
  mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)))

/-- Uniform-in-$w$ density bounds on $[0, T] \times [-R, R]$ for `spaUComplex`. -/
theorem diracDensity_spaUComplex_bounds {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {p₀ σ T R : ℝ} (hσ : 0 < σ)
    (_hT : 0 ≤ T) (_hR : 0 ≤ R) :
    ∃ δ > 0, ∀ w : ℝ, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-R) R,
      δ ≤ diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) ∧
        diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) ≤
          2 * ((2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)) ^ 2 := by
  let δ := gaussianAmp σ (R + T) ^ 2
  let C := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)
  refine ⟨δ, sq_pos_of_pos (gaussianAmp_pos hσ _), fun w t ht s hs ↦ ?_⟩
  have ht' : |(|vel0 p₀| * t)| ≤ T := by
    rw [abs_mul, abs_abs, abs_of_nonneg ht.1]; nlinarith [abs_vel0_lt_one p₀, ht.1, ht.2]
  have hbd {x : ℝ} (hx : |x| ≤ R + T) :
      δ ≤ gaussianAmp σ x ^ 2 ∧ gaussianAmp σ x ^ 2 ≤ C ^ 2 :=
    ⟨pow_le_pow_left₀ (gaussianAmp_pos hσ _).le (by
      rw [gaussianAmp_def, gaussianAmp_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_
        (by positivity))) (by positivity)
      exact neg_le_neg (by simpa [sq_abs] using sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2)) 2,
      pow_le_pow_left₀ (gaussianAmp_pos hσ _).le (gaussianAmp_le_const hσ _) 2⟩
  obtain ⟨hδR, hRC⟩ := hbd ((abs_sub s _).trans (add_le_add (abs_le.mpr hs) ht'))
  obtain ⟨hδL, hLC⟩ := hbd ((abs_add_le s _).trans (add_le_add (abs_le.mpr hs) ht'))
  rw [diracDensity_spaUComplex_eq_right_left]
  have hrl : ‖rightPacketAmp aMinus aPlus p₀‖ ^ 2 + ‖leftPacketAmp aMinus aPlus p₀‖ ^ 2 = 1 :=
    (norm_sq_packetAmp_add aMinus aPlus p₀).trans hnorm
  refine ⟨by nlinarith [sq_nonneg ‖rightPacketAmp aMinus aPlus p₀‖,
      sq_nonneg ‖leftPacketAmp aMinus aPlus p₀‖], ?_⟩
  change _ ≤ 2 * C ^ 2
  nlinarith [sq_nonneg ‖rightPacketAmp aMinus aPlus p₀‖,
    sq_nonneg ‖leftPacketAmp aMinus aPlus p₀‖, sq_nonneg C]

/-- Uniform-in-$w$ density bounds on $[0, T] \times [-R, R]$ for `spaUPos`. -/
theorem diracDensity_spaUPos_lower_bound {p₀ σ T R : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ δ > 0, ∀ w : ℝ, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-R) R,
      δ ≤ diracDensity (spaUPos w p₀ σ t s) ∧
        diracDensity (spaUPos w p₀ σ t s) ≤ 2 * ((2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)) ^ 2 := by
  obtain ⟨δ, hδ, h⟩ :=
    diracDensity_spaUComplex_bounds (aMinus := 1) (aPlus := 0) (by norm_num) hσ hT hR
  exact ⟨δ, hδ, fun w t ht s hs ↦ by simpa only [spaUPos_eq_spaUComplex] using h w t ht s hs⟩

private lemma lipschitz_gaussianAmp_Icc {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) :
    ∃ L > 0, ∀ x₁ ∈ Icc (-R) R, ∀ x₂ ∈ Icc (-R) R,
      |gaussianAmp σ x₁ - gaussianAmp σ x₂| ≤ L * |x₁ - x₂| := by
  let C := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4); refine ⟨((R + 1) / (2 * σ ^ 2)) * C, by positivity, ?_⟩
  have hd (x : ℝ) : HasDerivAt (gaussianAmp σ) (-(x / (2 * σ ^ 2)) * gaussianAmp σ x) x := by
    have hq : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (4 * σ ^ 2)) (-(x / (2 * σ ^ 2))) x := by
      convert (hasDerivAt_pow 2 x).neg.div_const (4 * σ ^ 2) using 1; field_simp [hσ.ne']; ring
    rw [show gaussianAmp σ = fun y ↦ C * Real.exp (-y ^ 2 / (4 * σ ^ 2)) from
      funext (gaussianAmp_def σ)]; exact (hq.exp.const_mul C).congr_deriv (by dsimp only; ring)
  intro x₁ hx₁ x₂ hx₂
  simpa only [Real.norm_eq_abs] using (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hd x).differentiableAt) (fun x hx ↦ by
      rw [(hd x).deriv, norm_eq_abs, abs_mul, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < 2 * σ ^ 2), abs_of_pos (gaussianAmp_pos hσ x)]
      exact mul_le_mul (div_le_div_of_nonneg_right ((abs_le.mpr hx).trans (by linarith))
        (by positivity)) (gaussianAmp_le_const hσ x) (gaussianAmp_pos hσ x).le (by positivity))
    hx₂ hx₁

private lemma spaUComplex_density_current (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    let cM := eigenAmpMinus aMinus aPlus p₀
    let cP := eigenAmpPlus aMinus aPlus p₀
    let fM := gaussianAmp σ (s - vel0 p₀ * t)
    let fP := gaussianAmp σ (s + vel0 p₀ * t)
    let γ := 2 * sin (thetaPos 1 p₀) * (starRingEnd ℂ cM * cP *
      Complex.exp (((2 * w * energy0 p₀ * t : ℝ) : ℂ) * I)).re
    diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) = ‖cM‖ ^ 2 * fM ^ 2 + ‖cP‖ ^ 2 * fP ^ 2 ∧
      diracCurrent (spaUComplex aMinus aPlus w p₀ σ t s) =
        cos (thetaPos 1 p₀) * (‖cM‖ ^ 2 * fM ^ 2 - ‖cP‖ ^ 2 * fP ^ 2) + γ * (fM * fP) := by
  intro cM cP fM fP γ
  let zM := cM * phiMinusPacket w p₀ σ t s
  let zP := cP * phiPlusPacket w p₀ σ t s
  have hphi (f θ : ℝ) : ‖(f : ℂ) * Complex.exp (I * (w : ℂ) * (θ : ℂ))‖ ^ 2 = f ^ 2 := by
    rw [norm_mul, mul_pow, show I * (w : ℂ) * (θ : ℂ) = ((w * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real, norm_eq_abs, sq_abs]
  have hzM : ‖zM‖ ^ 2 = ‖cM‖ ^ 2 * fM ^ 2 := by
    rw [show zM = cM * phiMinusPacket w p₀ σ t s from rfl, norm_mul, mul_pow]
    congr 1; exact hphi fM _
  have hzP : ‖zP‖ ^ 2 = ‖cP‖ ^ 2 * fP ^ 2 := by
    rw [show zP = cP * phiPlusPacket w p₀ σ t s from rfl, norm_mul, mul_pow]
    congr 1; exact hphi fP _
  have hpk : starRingEnd ℂ (phiMinusPacket w p₀ σ t s) * phiPlusPacket w p₀ σ t s =
      ((fM * fP : ℝ) : ℂ) * Complex.exp (((2 * w * energy0 p₀ * t : ℝ) : ℂ) * I) := by
    change starRingEnd ℂ ((fM : ℂ) * Complex.exp _) * ((fP : ℂ) * Complex.exp _) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have hre_z : (starRingEnd ℂ zM * zP).re = (starRingEnd ℂ cM * cP *
      Complex.exp (((2 * w * energy0 p₀ * t : ℝ) : ℂ) * I)).re * (fM * fP) := by
    have heq : starRingEnd ℂ zM * zP = ((fM * fP : ℝ) : ℂ) * (starRingEnd ℂ cM * cP *
        Complex.exp (((2 * w * energy0 p₀ * t : ℝ) : ℂ) * I)) := by
      dsimp only [zM, zP]; rw [map_mul, mul_mul_mul_comm, hpk]; ring
    rw [heq, Complex.re_ofReal_mul]; ring
  have h0 : spaUComplex aMinus aPlus w p₀ σ t s 0 =
      (cos (thetaPos 1 p₀ / 2) : ℂ) * zM + (sin (thetaPos 1 p₀ / 2) : ℂ) * zP := by
    rw [spaUComplex_eq_eigen]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]; dsimp only [zM, zP]; ring
  have h1 : spaUComplex aMinus aPlus w p₀ σ t s 1 =
      (sin (thetaPos 1 p₀ / 2) : ℂ) * zM - (cos (thetaPos 1 p₀ / 2) : ℂ) * zP := by
    rw [spaUComplex_eq_eigen]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]; dsimp only [zM, zP]; ring
  have hn (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hc2 : cos (thetaPos 1 p₀) = cos (thetaPos 1 p₀ / 2) ^ 2 - sin (thetaPos 1 p₀ / 2) ^ 2 := by
    simpa [two_mul] using cos_two_mul' (thetaPos 1 p₀ / 2)
  have hs2 : sin (thetaPos 1 p₀) = 2 * sin (thetaPos 1 p₀ / 2) * cos (thetaPos 1 p₀ / 2) := by
    simpa [two_mul] using sin_two_mul (thetaPos 1 p₀ / 2)
  have halg : diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) = ‖zM‖ ^ 2 + ‖zP‖ ^ 2 ∧
      diracCurrent (spaUComplex aMinus aPlus w p₀ σ t s) =
        cos (thetaPos 1 p₀) * (‖zM‖ ^ 2 - ‖zP‖ ^ 2) +
          2 * sin (thetaPos 1 p₀) * (starRingEnd ℂ zM * zP).re := by
    rw [diracDensity_def, diracCurrent_def, h0, h1]
    simp only [hn, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      hc2, hs2]
    exact ⟨by linear_combination (zM.re ^ 2 + zM.im ^ 2 + zP.re ^ 2 + zP.im ^ 2) *
      Real.cos_sq_add_sin_sq (thetaPos 1 p₀ / 2), by ring⟩
  exact ⟨by rw [halg.1, hzM, hzP], by rw [halg.2, hzM, hzP, hre_z]; dsimp only [γ]; ring⟩

/-- Uniform-in-$w$ spatial Lipschitz bound for `spaVelocityComplex` on $[0, T] \times [-R, R]$. -/
theorem exists_spaVelocityComplex_lipschitz {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {p₀ σ T R : ℝ} (hσ : 0 < σ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ M > 0, ∀ w : ℝ, ∀ t ∈ Icc 0 T, ∀ s₁ ∈ Icc (-R) R, ∀ s₂ ∈ Icc (-R) R,
      |spaVelocityComplex aMinus aPlus w p₀ σ t s₁ -
        spaVelocityComplex aMinus aPlus w p₀ σ t s₂| ≤ M * |s₁ - s₂| := by
  let C := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)
  obtain ⟨δ, hδ, hdens⟩ := diracDensity_spaUComplex_bounds hnorm (p₀ := p₀) hσ hT hR
  obtain ⟨L, hL, hamp_lip⟩ := lipschitz_gaussianAmp_Icc hσ (add_nonneg hR hT)
  refine ⟨(6 * C * L) / δ, by positivity, fun w t ht s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  let U := spaUComplex aMinus aPlus w p₀ σ t
  let cM := eigenAmpMinus aMinus aPlus p₀
  let cP := eigenAmpPlus aMinus aPlus p₀
  have hc_sum : ‖cM‖ ^ 2 + ‖cP‖ ^ 2 = 1 := (norm_sq_eigenAmp_add aMinus aPlus p₀).trans hnorm
  obtain ⟨hρ₁_eq, hJ₁_eq⟩ := spaUComplex_density_current aMinus aPlus w p₀ σ t s₁
  obtain ⟨hρ₂_eq, hJ₂_eq⟩ := spaUComplex_density_current aMinus aPlus w p₀ σ t s₂
  have hρ₁_lb : δ ≤ diracDensity (U s₁) := (hdens w t ht s₁ hs₁).1
  have hρ₁_pos : 0 < diracDensity (U s₁) := lt_of_lt_of_le hδ hρ₁_lb
  have hρ₂_pos : 0 < diracDensity (U s₂) := lt_of_lt_of_le hδ (hdens w t ht s₂ hs₂).1
  have hvel_diff : bohmVelocity (U s₁) - bohmVelocity (U s₂) = ((diracCurrent (U s₁) -
      diracCurrent (U s₂)) - bohmVelocity (U s₂) * (diracDensity (U s₁) - diracDensity (U s₂))) /
      diracDensity (U s₁) := by
    simp only [bohmVelocity_def, diracCurrent_def, diracDensity_def] at hρ₁_pos hρ₂_pos ⊢
    field_simp [hρ₁_pos.ne', hρ₂_pos.ne']; ring
  let D := 2 * C * L * |s₁ - s₂|
  have ht' : |vel0 p₀ * t| ≤ T := by
    rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [abs_vel0_lt_one p₀, ht.1, ht.2]
  have hsq {x y : ℝ} (hx : |x| ≤ R + T) (hy : |y| ≤ R + T) (hxy : x - y = s₁ - s₂) :
      |gaussianAmp σ x - gaussianAmp σ y| ≤ L * |s₁ - s₂| ∧
      |gaussianAmp σ x ^ 2 - gaussianAmp σ y ^ 2| ≤ D := by
    have hl : |gaussianAmp σ x - gaussianAmp σ y| ≤ L * |s₁ - s₂| :=
      hxy ▸ hamp_lip x (abs_le.mp hx) y (abs_le.mp hy)
    have hsum : gaussianAmp σ x + gaussianAmp σ y ≤ 2 * C :=
      (add_le_add (gaussianAmp_le_const hσ x) (gaussianAmp_le_const hσ y)).trans_eq (by ring)
    refine ⟨hl, ?_⟩; rw [sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (gaussianAmp_pos hσ x).le (gaussianAmp_pos hσ y).le)]
    exact (mul_le_mul hsum hl (abs_nonneg _) (by positivity)).trans_eq (by dsimp [D]; ring)
  have hM := hsq ((abs_sub s₁ _).trans (add_le_add (abs_le.mpr hs₁) ht'))
    ((abs_sub s₂ _).trans (add_le_add (abs_le.mpr hs₂) ht')) (by ring)
  have hP := hsq ((abs_add_le s₁ _).trans (add_le_add (abs_le.mpr hs₁) ht'))
    ((abs_add_le s₂ _).trans (add_le_add (abs_le.mpr hs₂) ht')) (by ring)
  let fM₁ := gaussianAmp σ (s₁ - vel0 p₀ * t); let fM₂ := gaussianAmp σ (s₂ - vel0 p₀ * t)
  let fP₁ := gaussianAmp σ (s₁ + vel0 p₀ * t); let fP₂ := gaussianAmp σ (s₂ + vel0 p₀ * t)
  have hMP_prod : |fM₁ * fP₁ - fM₂ * fP₂| ≤ D := by
    rw [show fM₁ * fP₁ - fM₂ * fP₂ = (fM₁ - fM₂) * fP₁ + fM₂ * (fP₁ - fP₂) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul,
      abs_of_nonneg ((gaussianAmp_pos hσ _).le), abs_of_nonneg ((gaussianAmp_pos hσ _).le)]
    exact (add_le_add (mul_le_mul hM.1 (gaussianAmp_le_const hσ _) ((gaussianAmp_pos hσ _).le)
      (by positivity)) (mul_le_mul (gaussianAmp_le_const hσ _) hP.1 (abs_nonneg _)
      (by positivity))).trans_eq (by dsimp [D]; ring)
  have hcomb {a b : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ D) : |‖cM‖ ^ 2 * a + ‖cP‖ ^ 2 * b| ≤ D :=
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖cM‖), abs_of_nonneg (sq_nonneg ‖cP‖)]
      calc ‖cM‖ ^ 2 * |a| + ‖cP‖ ^ 2 * |b| ≤ ‖cM‖ ^ 2 * D + ‖cP‖ ^ 2 * D := by gcongr
        _ = D := by rw [← add_mul, hc_sum, one_mul]
  have hρ_diff : |diracDensity (U s₁) - diracDensity (U s₂)| ≤ D := by
    rw [hρ₁_eq, hρ₂_eq, show ‖cM‖ ^ 2 * fM₁ ^ 2 + ‖cP‖ ^ 2 * fP₁ ^ 2 -
        (‖cM‖ ^ 2 * fM₂ ^ 2 + ‖cP‖ ^ 2 * fP₂ ^ 2) =
      ‖cM‖ ^ 2 * (fM₁ ^ 2 - fM₂ ^ 2) + ‖cP‖ ^ 2 * (fP₁ ^ 2 - fP₂ ^ 2) by ring]
    exact hcomb hM.2 hP.2
  set γ := 2 * sin (thetaPos 1 p₀) * (starRingEnd ℂ cM * cP *
    Complex.exp (((2 * w * energy0 p₀ * t : ℝ) : ℂ) * I)).re
  have hγ : |γ| ≤ 1 := by
    have hre_le : |(starRingEnd ℂ cM * cP *
        Complex.exp (((2 * w * energy0 p₀ * t : ℝ) : ℂ) * I)).re| ≤ ‖cM‖ * ‖cP‖ := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 : 2 * (‖cM‖ * ‖cP‖) ≤ 1 := by nlinarith [sq_nonneg (‖cM‖ - ‖cP‖), hc_sum]
    dsimp only [γ]; rw [abs_mul, abs_mul, abs_of_pos two_pos]
    calc 2 * |sin (thetaPos 1 p₀)| * |(starRingEnd ℂ cM * cP * _).re|
        ≤ 2 * 1 * (‖cM‖ * ‖cP‖) := by gcongr; exact abs_sin_le_one _
      _ ≤ 1 := by linarith
  have hJ_diff : |diracCurrent (U s₁) - diracCurrent (U s₂)| ≤ 2 * D := by
    rw [hJ₁_eq, hJ₂_eq, show cos (thetaPos 1 p₀) * (‖cM‖ ^ 2 * fM₁ ^ 2 - ‖cP‖ ^ 2 * fP₁ ^ 2) +
        γ * (fM₁ * fP₁) - (cos (thetaPos 1 p₀) * (‖cM‖ ^ 2 * fM₂ ^ 2 - ‖cP‖ ^ 2 * fP₂ ^ 2) +
        γ * (fM₂ * fP₂)) = cos (thetaPos 1 p₀) * (‖cM‖ ^ 2 * (fM₁ ^ 2 - fM₂ ^ 2) +
          ‖cP‖ ^ 2 * (-(fP₁ ^ 2 - fP₂ ^ 2))) + γ * (fM₁ * fP₁ - fM₂ * fP₂) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (abs_cos_le_one (thetaPos 1 p₀))
      (hcomb hM.2 (by rw [abs_neg]; exact hP.2)) (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul hγ hMP_prod (abs_nonneg _) zero_le_one
    linarith
  have hnum : |diracCurrent (U s₁) - diracCurrent (U s₂) -
      bohmVelocity (U s₂) * (diracDensity (U s₁) - diracDensity (U s₂))| ≤
      6 * C * L * |s₁ - s₂| := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul]
    nlinarith [abs_bohmVelocity_le_one (U s₂),
      abs_nonneg (diracDensity (U s₁) - diracDensity (U s₂))]
  change |bohmVelocity (U s₁) - bohmVelocity (U s₂)| ≤ _
  rw [hvel_diff, abs_div, abs_of_pos hρ₁_pos]
  exact (div_le_div₀ (by positivity) hnum hδ hρ₁_lb).trans_eq (by ring)

/-- Uniform-in-$w$ spatial Lipschitz bound for `spaVelocity` on $[0, T] \times [-R, R]$. -/
theorem exists_spaVelocity_lipschitz {p₀ σ T R : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ M > 0, ∀ w : ℝ, ∀ t ∈ Icc 0 T, ∀ s₁ ∈ Icc (-R) R, ∀ s₂ ∈ Icc (-R) R,
      |spaVelocity w p₀ σ t s₁ - spaVelocity w p₀ σ t s₂| ≤ M * |s₁ - s₂| := by
  obtain ⟨M, hM, h⟩ :=
    exists_spaVelocityComplex_lipschitz (aMinus := 1) (aPlus := 0) (by norm_num) hσ hT hR
  refine ⟨M, hM, fun w t ht s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  rw [spaVelocity_eq_spaVelocityComplex, spaVelocity_eq_spaVelocityComplex]
  exact h w t ht s₁ hs₁ s₂ hs₂

/-! ### 3. Uniform Trajectory Closeness (Lemma 3.4) -/

/-- Light-cone displacement bound $|q(t) - q(t_0)| \le |t - t_0|$ for any Bohmian trajectory. -/
theorem abs_sub_le_of_hasDerivAt_bohmVelocity {ψ : ℝ → ℝ → Fin 2 → ℂ} {q : ℝ → ℝ}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hq_cont : ContinuousOn q (Icc a b))
    (hq_deriv : ∀ t ∈ Ioo a b, HasDerivAt q (bohmVelocity (ψ t (q t))) t)
    {t : ℝ} (ht : t ∈ Icc a b) : |q t - q t₀| ≤ |t - t₀| := by
  simpa [gronwallBound_K0, Real.norm_eq_abs] using TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ q τ - q t₀) (f' := fun τ ↦ bohmVelocity (ψ τ (q τ))) (δ := 0) (K := 0) (ε := 1)
    ht₀ (hq_cont.sub continuousOn_const) (fun τ hτ ↦ (hq_deriv τ hτ).sub_const (q t₀)) (by simp)
    (fun τ _ ↦ by simpa [Real.norm_eq_abs] using abs_bohmVelocity_le_one (ψ τ (q τ))) t ht

private lemma norm_diracBesselSol_sub_spaUComplex_le_of_lt {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) (p₀ : ℝ) {σ T ε : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) {w τ : ℝ} (s : ℝ) (hτ : τ ∈ Icc 0 T)
    (hw : Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ))) / ε < w) (i : Fin 2) :
    ‖(diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) τ s -
        spaUComplex aMinus aPlus w p₀ σ τ s) i‖ ≤ ε := by
  have hT : 0 ≤ T := hτ.1.trans hτ.2
  have hw_pos : 0 < w := lt_of_le_of_lt (by positivity) hw
  have hnum : Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + τ * σ ^ (-(5 / 2 : ℝ))) ≤ w * ε :=
    (by gcongr; exact hτ.2 : Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) +
      τ * σ ^ (-(5 / 2 : ℝ))) ≤ _).trans ((div_lt_iff₀ hε).mp hw).le
  exact (norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le_sqrt_two
    hnorm hw_pos p₀ hσ hτ.1 s i).trans ((div_le_iff₀ hw_pos).mpr (by simpa [mul_comm] using hnum))

/-- Uniform trajectory closeness for `spaUComplex` with explicit cone bounds (Lemma 3.4). -/
theorem trajectory_closeness_spa_complex_of_bounds {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (p₀ : ℝ) {σ T A : ℝ}
    (hσ : 0 < σ) (hT : 0 ≤ T) (hA : 0 ≤ A) :
    ∃ Ω₀ > 0, ∀ {w : ℝ}, Ω₀ < w → ∀ {t₁ : ℝ}, t₁ ∈ Icc 0 T → ∀ {q q_tilde : ℝ → ℝ},
      ContinuousOn q (Icc t₁ T) → ContinuousOn q_tilde (Icc t₁ T) → q t₁ = q_tilde t₁ →
      (∀ t ∈ Icc t₁ T, |q t| ≤ t + A * σ) → (∀ t ∈ Icc t₁ T, |q_tilde t| ≤ t + A * σ) →
      (∀ t ∈ Ioo t₁ T, HasDerivAt q
        (bohmVelocity (diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) t (q t))) t) →
      (∀ t ∈ Ioo t₁ T, HasDerivAt q_tilde
        (spaVelocityComplex aMinus aPlus w p₀ σ t (q_tilde t)) t) →
      ∀ t ∈ Icc t₁ T, |q t - q_tilde t| < ε₀ := by
  let R := T + A * σ
  obtain ⟨δ, hδ, hdens⟩ :=
    diracDensity_spaUComplex_bounds hnorm (p₀ := p₀) hσ hT (by positivity : 0 ≤ R)
  obtain ⟨M, hM, hvel_lip⟩ :=
    exists_spaVelocityComplex_lipschitz hnorm (p₀ := p₀) hσ hT (by positivity : 0 ≤ R)
  let C := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4); have hC : 0 < C := by positivity
  let η := ε₀ / (2 * (T + 1) * Real.exp (M * T)); have hη : 0 < η := by positivity
  let ε := min (δ / (8 * C)) (min C (η * δ / (12 * C)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min hC (by positivity))
  refine ⟨Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ))) / ε, by positivity,
    fun {w} hw {t₁} ht₁ {q q_tilde} hq_c hqt_c hinit hq_b hqt_b hq_d hqt_d t ht ↦ ?_⟩
  have hεC : ε ≤ C := (min_le_right _ _).trans (min_le_left _ _)
  have h4C : 4 * C * ε ≤ δ / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (by positivity)).trans_eq (by field_simp [hC.ne']; ring)
  have hsmall : 4 * C * ε < δ := by linarith
  have hvel_err : 2 * (ε + 2 * C) * ε / (δ - 4 * C * ε) ≤ η :=
    (div_le_div₀ (by positivity) (by nlinarith : 2 * (ε + 2 * C) * ε ≤ 6 * C * ε) (by positivity)
      (by linarith)).trans <| (show 6 * C * ε / (δ / 2) = (12 * C / δ) * ε by ring) ▸
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity)).trans_eq (by field_simp [hδ.ne', hC.ne'])
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun τ ↦ q τ - q_tilde τ)
    (f' := fun τ ↦ bohmVelocity (diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) τ (q τ)) -
      spaVelocityComplex aMinus aPlus w p₀ σ τ (q_tilde τ)) (δ := 0) (K := M) (ε := η)
    ⟨le_rfl, ht₁.2⟩ (hq_c.sub hqt_c) (fun τ hτ ↦ (hq_d τ hτ).sub (hqt_d τ hτ)) (by simp [hinit])
    (fun τ hτ ↦ by
      have hτ_m : τ ∈ Icc 0 T := ⟨ht₁.1.trans hτ.1.le, hτ.2.le⟩
      have hq_m : q τ ∈ Icc (-R) R :=
        abs_le.mp ((hq_b τ (Ioo_subset_Icc_self hτ)).trans (by dsimp [R]; linarith [hτ.2]))
      have hqt_m : q_tilde τ ∈ Icc (-R) R :=
        abs_le.mp ((hqt_b τ (Ioo_subset_Icc_self hτ)).trans (by dsimp [R]; linarith [hτ.2]))
      have hV (i : Fin 2) :=
        norm_diracBesselSol_sub_spaUComplex_le_of_lt hnorm p₀ hσ hε (q τ) hτ_m hw i
      have hp := (bohmVelocity_sub_le hε.le hC (hV 0) (hV 1)
        (hdens w τ hτ_m (q τ) hq_m).1 (hdens w τ hτ_m (q τ) hq_m).2 hsmall).2
      rw [add_sub_cancel] at hp
      have hl := hvel_lip w τ hτ_m (q τ) hq_m (q_tilde τ) hqt_m
      change |bohmVelocity (spaUComplex aMinus aPlus w p₀ σ τ (q τ)) -
        spaVelocityComplex aMinus aPlus w p₀ σ τ (q_tilde τ)| ≤ M * |q τ - q_tilde τ| at hl
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (abs_sub_le _ _ _).trans (by linarith)) t ht
  have hexp : Real.exp (M * (t - t₁)) - 1 ≤ M * (t - t₁) * Real.exp (M * (t - t₁)) := by
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(M * (t - t₁))))
      (Real.exp_pos (M * (t - t₁))).le
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
  refine (by simpa [Real.norm_eq_abs] using hgr : |q t - q_tilde t| ≤ _).trans_lt ?_
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1), gronwallBound_of_K_ne_0 hM.ne']; dsimp only
  calc 0 * Real.exp (M * (t - t₁)) + η / M * (Real.exp (M * (t - t₁)) - 1)
      ≤ η * (t - t₁) * Real.exp (M * (t - t₁)) := by rw [zero_mul, zero_add]; exact
        (mul_le_mul_of_nonneg_left hexp (div_nonneg hη.le hM.le)).trans_eq (by field_simp [hM.ne'])
    _ ≤ η * T * Real.exp (M * T) := by gcongr <;> linarith [ht.2, ht₁.1]
    _ < η * (T + 1) * Real.exp (M * T) := by gcongr; linarith
    _ = ε₀ / 2 := by dsimp [η]; field_simp [(by positivity : 0 < T + 1), (Real.exp_pos _).ne']
    _ < ε₀ := half_lt_self hε₀

/-- Uniform trajectory closeness for `spaUComplex` given $|q(t_1)| \le t_1 + A \sigma$. -/
theorem trajectory_closeness_spa_complex {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (p₀ : ℝ) {σ T A : ℝ}
    (hσ : 0 < σ) (hT : 0 ≤ T) (hA : 0 ≤ A) :
    ∃ Ω₀ > 0, ∀ {w : ℝ}, Ω₀ < w → ∀ {t₁ : ℝ}, t₁ ∈ Icc 0 T → ∀ {q q_tilde : ℝ → ℝ},
      ContinuousOn q (Icc t₁ T) → ContinuousOn q_tilde (Icc t₁ T) →
      q t₁ = q_tilde t₁ → |q t₁| ≤ t₁ + A * σ →
      (∀ t ∈ Ioo t₁ T, HasDerivAt q
        (bohmVelocity (diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) t (q t))) t) →
      (∀ t ∈ Ioo t₁ T, HasDerivAt q_tilde
        (spaVelocityComplex aMinus aPlus w p₀ σ t (q_tilde t)) t) →
      ∀ t ∈ Icc t₁ T, |q t - q_tilde t| < ε₀ := by
  have hcone {ψ : ℝ → ℝ → Fin 2 → ℂ} {q : ℝ → ℝ} {t₁ : ℝ} (ht₁ : t₁ ≤ T)
      (hc : ContinuousOn q (Icc t₁ T))
      (hd : ∀ t ∈ Ioo t₁ T, HasDerivAt q (bohmVelocity (ψ t (q t))) t)
      (h0 : |q t₁| ≤ t₁ + A * σ) : ∀ t ∈ Icc t₁ T, |q t| ≤ t + A * σ := fun t ht ↦ by
    have hsub := abs_sub_le_of_hasDerivAt_bohmVelocity ⟨le_rfl, ht₁⟩ hc hd ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hsub
    have hadd := abs_add_le (q t₁) (q t - q t₁); rw [add_sub_cancel] at hadd; linarith
  obtain ⟨Ω₀, hΩ₀, h⟩ := trajectory_closeness_spa_complex_of_bounds hnorm hε₀ p₀ hσ hT hA
  exact ⟨Ω₀, hΩ₀, fun {w} hw {t₁} ht₁ {q q_tilde} hq_c hqt_c hinit hq_0 hq_d hqt_d ↦
    h hw ht₁ hq_c hqt_c hinit (hcone ht₁.2 hq_c hq_d hq_0)
      (hcone (ψ := spaUComplex aMinus aPlus w p₀ σ) ht₁.2 hqt_c hqt_d (by rwa [← hinit]))
      hq_d hqt_d⟩

private lemma psiMixedInit_zero_eq (w p₀ σ : ℝ) :
    psiMixedInit 0 w p₀ σ = psiComplexInit 1 0 w p₀ σ := by
  rw [psiMixedInit_eq_psiComplexInit]; simp

/-- Uniform trajectory closeness for `spaUPos` (`ϑ = 0`) with explicit cone bounds (Lemma 3.4). -/
theorem trajectory_closeness_spa_of_bounds {ε₀ : ℝ} (hε₀ : 0 < ε₀) (p₀ : ℝ) {σ T A : ℝ}
    (hσ : 0 < σ) (hT : 0 ≤ T) (hA : 0 ≤ A) :
    ∃ Ω₀ > 0, ∀ {w : ℝ}, Ω₀ < w → ∀ {t₁ : ℝ}, t₁ ∈ Icc 0 T → ∀ {q q_tilde : ℝ → ℝ},
        ContinuousOn q (Icc t₁ T) → ContinuousOn q_tilde (Icc t₁ T) → q t₁ = q_tilde t₁ →
        (∀ t ∈ Icc t₁ T, |q t| ≤ t + A * σ) → (∀ t ∈ Icc t₁ T, |q_tilde t| ≤ t + A * σ) →
        (∀ t ∈ Ioo t₁ T, HasDerivAt q
          (bohmVelocity (diracBesselSol w (psiMixedInit 0 w p₀ σ) t (q t))) t) →
        (∀ t ∈ Ioo t₁ T, HasDerivAt q_tilde (spaVelocity w p₀ σ t (q_tilde t)) t) →
        ∀ t ∈ Icc t₁ T, |q t - q_tilde t| < ε₀ := by
  obtain ⟨Ω₀, hΩ₀, h⟩ := trajectory_closeness_spa_complex_of_bounds
    (aMinus := 1) (aPlus := 0) (by norm_num) hε₀ p₀ hσ hT hA
  refine ⟨Ω₀, hΩ₀, fun {w} hw {t₁} ht₁ {q q_tilde} hq_c hqt_c hinit hq_b hqt_b hq_d hqt_d ↦
    h hw ht₁ hq_c hqt_c hinit hq_b hqt_b ?_ ?_⟩
  · simpa only [psiMixedInit_zero_eq] using hq_d
  · simpa only [spaVelocity_eq_spaVelocityComplex] using hqt_d

/-- Uniform trajectory closeness for `spaUPos` (`ϑ = 0`) given $|q(t_1)| \le t_1 + A \sigma$. -/
theorem trajectory_closeness_spa {ε₀ : ℝ} (hε₀ : 0 < ε₀) (p₀ : ℝ) {σ T A : ℝ}
    (hσ : 0 < σ) (hT : 0 ≤ T) (hA : 0 ≤ A) :
    ∃ Ω₀ > 0, ∀ {w : ℝ}, Ω₀ < w → ∀ {t₁ : ℝ}, t₁ ∈ Icc 0 T → ∀ {q q_tilde : ℝ → ℝ},
        ContinuousOn q (Icc t₁ T) → ContinuousOn q_tilde (Icc t₁ T) →
        q t₁ = q_tilde t₁ → |q t₁| ≤ t₁ + A * σ →
        (∀ t ∈ Ioo t₁ T, HasDerivAt q
          (bohmVelocity (diracBesselSol w (psiMixedInit 0 w p₀ σ) t (q t))) t) →
        (∀ t ∈ Ioo t₁ T, HasDerivAt q_tilde (spaVelocity w p₀ σ t (q_tilde t)) t) →
        ∀ t ∈ Icc t₁ T, |q t - q_tilde t| < ε₀ := by
  obtain ⟨Ω₀, hΩ₀, h⟩ := trajectory_closeness_spa_complex
    (aMinus := 1) (aPlus := 0) (by norm_num) hε₀ p₀ hσ hT hA
  refine ⟨Ω₀, hΩ₀, fun {w} hw {t₁} ht₁ {q q_tilde} hq_c hqt_c hinit hq_0 hq_d hqt_d ↦
    h hw ht₁ hq_c hqt_c hinit hq_0 ?_ ?_⟩
  · simpa only [psiMixedInit_zero_eq] using hq_d
  · simpa only [spaVelocity_eq_spaVelocityComplex] using hqt_d

/-! ### 4. Smoothness, Light-Cone Positivity, Guiding Flow, and Reynolds Equivariance -/

/-- `diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)` satisfies `IsMacroDiracSolution w`.
-/
theorem isMacroDiracSolution_diracBesselSmooth_psiComplexInit (aMinus aPlus : ℂ) (w p₀ σ : ℝ) :
    IsMacroDiracSolution w (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)) :=
  isMacroDiracSolution_diracBesselSmooth w (contDiff_psiComplexInit aMinus aPlus w p₀ σ)

/-- Global $C^1$ regularity of `diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)` on
$\mathbb{R}^2$. -/
theorem contDiff_diracBesselSmooth_psiComplexInit (aMinus aPlus : ℂ) (w p₀ σ : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ))) :=
  (isMacroDiracSolution_diracBesselSmooth_psiComplexInit aMinus aPlus w p₀ σ).contDiff

/-- Forward-time $C^1$ regularity of `diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ)`. -/
theorem contDiffOn_diracBesselSol_psiComplexInit (aMinus aPlus : ℂ) (w p₀ σ : ℝ) :
    ContDiffOn ℝ 1
      (Function.uncurry (diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ)))
      (Ici 0 ×ˢ univ) :=
  (contDiff_diracBesselSmooth_psiComplexInit aMinus aPlus w p₀ σ).contDiffOn.congr fun p hp ↦
    diracBesselSol_eq_diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) hp.1 p.2

/-- Global $C^n$ regularity of `spaUComplex aMinus aPlus w p₀ σ` on $\mathbb{R}^2$. -/
theorem contDiff_spaUComplex {n : WithTop ℕ∞} (aMinus aPlus : ℂ) (w p₀ σ : ℝ) :
    ContDiff ℝ n (Function.uncurry (spaUComplex aMinus aPlus w p₀ σ)) := by
  have hcong {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ n f) (h : ∀ t s, f (t, s) = g (t, s)) :
      ContDiff ℝ n g := (funext fun p ↦ h p.1 p.2 : f = g) ▸ hf
  have hpkt (sg : ℝ) : ContDiff ℝ n fun p : ℝ × ℝ ↦ (gaussianAmp σ (p.2 + sg * vel0 p₀ * p.1) : ℂ) *
      Complex.exp (I * (w : ℂ) * ((p₀ * p.2 + sg * energy0 p₀ * p.1 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_gaussianAmp σ).comp
      (contDiff_snd.add (contDiff_const.mul contDiff_fst)))).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul contDiff_snd).add (contDiff_const.mul contDiff_fst)))))
  have hm : ContDiff ℝ n fun p : ℝ × ℝ ↦ phiMinusPacket w p₀ σ p.1 p.2 :=
    hcong (hpkt (-1)) fun t s ↦ by simp only [neg_mul, ← sub_eq_add_neg, one_mul]; rfl
  have hp : ContDiff ℝ n fun p : ℝ × ℝ ↦ phiPlusPacket w p₀ σ p.1 p.2 :=
    hcong (hpkt 1) fun t s ↦ by simp only [one_mul]; rfl
  have hcomp (α β : ℂ) {f : ℝ × ℝ → ℂ} (hf : ∀ t s, (1 / (2 * (energy0 p₀ : ℂ))) *
      (α * phiMinusPacket w p₀ σ t s + β * phiPlusPacket w p₀ σ t s) = f (t, s)) :
      ContDiff ℝ n f :=
    hcong (contDiff_const.mul ((contDiff_const.mul hm).add (contDiff_const.mul hp))) hf
  exact contDiff_pi.mpr <| Fin.forall_fin_two.mpr
    ⟨hcomp _ _ fun t s ↦ by
       rw [Function.uncurry_apply_pair, spaUComplex_eq_packets, Matrix.cons_val_zero],
     hcomp _ _ fun t s ↦ by
       rw [Function.uncurry_apply_pair, spaUComplex_eq_packets, Matrix.cons_val_one,
         Matrix.cons_val_zero]⟩

/-- Smoothness (`C^n`) of `psiMixedInit ϑ w p₀ σ` on $\mathbb{R}$. -/
theorem contDiff_psiMixedInit {n : WithTop ℕ∞} (ϑ w p₀ σ : ℝ) :
    ContDiff ℝ n (psiMixedInit ϑ w p₀ σ) := by
  rw [psiMixedInit_eq_psiComplexInit]; exact contDiff_psiComplexInit _ _ w p₀ σ

/-- `diracBesselSmooth w (psiMixedInit ϑ w p₀ σ)` satisfies `IsMacroDiracSolution w`. -/
theorem isMacroDiracSolution_diracBesselSmooth_psiMixedInit (ϑ w p₀ σ : ℝ) :
    IsMacroDiracSolution w (diracBesselSmooth w (psiMixedInit ϑ w p₀ σ)) := by
  rw [psiMixedInit_eq_psiComplexInit]
  exact isMacroDiracSolution_diracBesselSmooth_psiComplexInit _ _ w p₀ σ

/-- Global $C^1$ regularity of `diracBesselSmooth w (psiMixedInit ϑ w p₀ σ)` on $\mathbb{R}^2$. -/
theorem contDiff_diracBesselSmooth_psiMixedInit (ϑ w p₀ σ : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (diracBesselSmooth w (psiMixedInit ϑ w p₀ σ))) := by
  rw [psiMixedInit_eq_psiComplexInit]
  exact contDiff_diracBesselSmooth_psiComplexInit _ _ w p₀ σ

/-- Forward-time $C^1$ regularity of `diracBesselSol w (psiMixedInit ϑ w p₀ σ)`. -/
theorem contDiffOn_diracBesselSol_psiMixedInit (ϑ w p₀ σ : ℝ) :
    ContDiffOn ℝ 1 (Function.uncurry (diracBesselSol w (psiMixedInit ϑ w p₀ σ))) (Ici 0 ×ˢ univ)
      := by
  rw [psiMixedInit_eq_psiComplexInit]
  exact contDiffOn_diracBesselSol_psiComplexInit _ _ w p₀ σ

/-- Global $C^n$ regularity of `spaUMixed ϑ w p₀ σ` on $\mathbb{R}^2$. -/
theorem contDiff_spaUMixed {n : WithTop ℕ∞} (ϑ w p₀ σ : ℝ) :
    ContDiff ℝ n (Function.uncurry (spaUMixed ϑ w p₀ σ)) := by
  have heq : Function.uncurry (spaUMixed ϑ w p₀ σ) =
      Function.uncurry (spaUComplex (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) w p₀ σ) :=
    funext fun p ↦ spaUMixed_eq_spaUComplex ϑ w p₀ σ p.1 p.2
  rw [heq]
  exact contDiff_spaUComplex _ _ w p₀ σ

/-- Global $C^n$ regularity of `spaUPos w p₀ σ` on $\mathbb{R}^2$. -/
theorem contDiff_spaUPos {n : WithTop ℕ∞} (w p₀ σ : ℝ) :
    ContDiff ℝ n (Function.uncurry (spaUPos w p₀ σ)) := contDiff_spaUMixed 0 w p₀ σ

/-- Strict density positivity on $[0, T] \times [-R, R]$ for `psiComplexInit aMinus aPlus`. -/
theorem exists_pos_diracDensity_diracBesselSmooth_complex {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) (p₀ : ℝ) {σ T R : ℝ} (hσ : 0 < σ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ Ω_pos > 0, ∀ {w : ℝ}, Ω_pos < w → ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-R) R,
      0 < diracDensity (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t s) := by
  obtain ⟨δ, hδ, hdens⟩ := diracDensity_spaUComplex_bounds hnorm (p₀ := p₀) hσ hT hR
  let C := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4); have hC : 0 < C := by positivity
  let ε := δ / (8 * C); have hε : 0 < ε := by positivity
  refine ⟨Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ))) / ε, by positivity,
    fun {w} hw t ht s hs ↦ ?_⟩
  have hV (i : Fin 2) :=
    norm_diracBesselSol_sub_spaUComplex_le_of_lt hnorm p₀ hσ hε s ht hw i
  have h8C : 8 * C * ε = δ := by dsimp [ε]; field_simp [hC.ne']
  simpa only [add_sub_cancel, diracBesselSol_eq_diracBesselSmooth w _ ht.1 s] using
    (bohmVelocity_sub_le hε.le hC (hV 0) (hV 1) (hdens w t ht s hs).1
      (hdens w t ht s hs).2 (by linarith [mul_pos hC hε])).1

/-- Forward light-cone density positivity for `psiComplexInit aMinus aPlus`. -/
theorem exists_pos_diracDensity_diracBesselSmooth_complex_cone {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) (p₀ : ℝ) {σ T R : ℝ} (hσ : 0 < σ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ Ω_pos > 0, ∀ {w : ℝ}, Ω_pos < w → ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-R - t) (R + t),
      0 < diracDensity (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t s) :=
  let ⟨Ω, hΩ, h⟩ :=
    exists_pos_diracDensity_diracBesselSmooth_complex hnorm p₀ hσ hT (add_nonneg hR hT)
  ⟨Ω, hΩ, fun hw t ht s hs ↦ h hw t ht s ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.2]⟩⟩

/-- Strict density positivity on $[0, T] \times [-R, R]$ for `psiMixedInit 0`. -/
theorem exists_pos_diracDensity_diracBesselSmooth (p₀ : ℝ) {σ T R : ℝ} (hσ : 0 < σ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ Ω_pos > 0, ∀ {w : ℝ}, Ω_pos < w → ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-R) R,
        0 < diracDensity (diracBesselSmooth w (psiMixedInit 0 w p₀ σ) t s) := by
  simpa only [psiMixedInit_zero_eq] using
    exists_pos_diracDensity_diracBesselSmooth_complex
      (aMinus := 1) (aPlus := 0) (by norm_num) p₀ hσ hT hR

/-- Forward light-cone density positivity for `psiMixedInit 0`. -/
theorem exists_pos_diracDensity_diracBesselSmooth_cone (p₀ : ℝ) {σ T R : ℝ} (hσ : 0 < σ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ Ω_pos > 0, ∀ {w : ℝ}, Ω_pos < w → ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-R - t) (R + t),
        0 < diracDensity (diracBesselSmooth w (psiMixedInit 0 w p₀ σ) t s) := by
  simpa only [psiMixedInit_zero_eq] using
    exists_pos_diracDensity_diracBesselSmooth_complex_cone
      (aMinus := 1) (aPlus := 0) (by norm_num) p₀ hσ hT hR
private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ ‖f y‖ ^ 2) (2 * (starRingEnd ℂ (f x) * f').re) x := by
  have hsq : HasDerivAt (fun y ↦ (f y).re ^ 2 + (f y).im ^ 2)
      (2 * (f x).re * f'.re + 2 * (f x).im * f'.im) x :=
    (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf).pow 2)).congr_deriv
      (by dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]; ring)
  exact (hsq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    dsimp only; rw [Complex.sq_norm, Complex.normSq_apply]; ring)).congr_deriv
    (by simp [Complex.mul_re]; ring)
private lemma continuous_diracDensity {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Continuous (fun p : ℝ × ℝ ↦ diracDensity (ψ p.1 p.2)) := by
  simp_rw [diracDensity_def]
  exact ((contDiff_pi.mp hψ 0).continuous.norm.pow 2).add
    ((contDiff_pi.mp hψ 1).continuous.norm.pow 2)
private lemma continuous_diracCurrent {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Continuous (fun p : ℝ × ℝ ↦ diracCurrent (ψ p.1 p.2)) := by
  simp_rw [diracCurrent_def]
  exact ((contDiff_pi.mp hψ 0).continuous.norm.pow 2).sub
    ((contDiff_pi.mp hψ 1).continuous.norm.pow 2)
private lemma deriv_space_psi_eq {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (t s : ℝ) (i : Fin 2) : deriv (fun s' ↦ ψ t s' i) s =
      fderiv ℝ (fun q : ℝ × ℝ ↦ Function.uncurry ψ q i) (t, s) (0, 1) :=
  ((((contDiff_pi.mp hψ i).differentiable one_ne_zero (t, s)).hasFDerivAt.comp s
    (hasFDerivAt_prodMk_right t s)).hasDerivAt.congr_deriv (by simp)).deriv
private lemma continuous_diracGradTerm {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (i : Fin 2) : Continuous (fun p : ℝ × ℝ ↦
      2 * (starRingEnd ℂ (ψ p.1 p.2 i) * deriv (fun s' ↦ ψ p.1 s' i) p.2).re) :=
  continuous_const.mul (Complex.continuous_re.comp ((continuous_star.comp
    (contDiff_pi.mp hψ i).continuous).mul ((show (fun p : ℝ × ℝ ↦
      deriv (fun s' ↦ ψ p.1 s' i) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ Function.uncurry ψ q i) p (0, 1) from
      funext fun ⟨t, s⟩ ↦ deriv_space_psi_eq hψ t s i) ▸
      ((contDiff_pi.mp hψ i).continuous_fderiv one_ne_zero).clm_apply continuous_const)))
/-- Uniform spatial Lipschitz bound for `bohmVelocity (ψ t s)` on any compact rectangle where
`ψ` is $C^1$ and `diracDensity (ψ t s) > 0`. -/
theorem exists_lipschitz_bohmVelocity {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hpos : ∀ t ∈ Icc a b, ∀ s ∈ Icc c d, 0 < diracDensity (ψ t s)) :
    ∃ K ≥ 0, ∀ t ∈ Icc a b, ∀ s₁ ∈ Icc c d, ∀ s₂ ∈ Icc c d,
      |bohmVelocity (ψ t s₁) - bohmVelocity (ψ t s₂)| ≤ K * |s₁ - s₂| := by
  let g (i : Fin 2) (p : ℝ × ℝ) :=
    2 * (starRingEnd ℂ (ψ p.1 p.2 i) * deriv (fun s' ↦ ψ p.1 s' i) p.2).re
  let Js (p : ℝ × ℝ) := g 0 p - g 1 p; let ρs (p : ℝ × ℝ) := g 0 p + g 1 p
  let Dv (p : ℝ × ℝ) := |(Js p * diracDensity (ψ p.1 p.2) -
    diracCurrent (ψ p.1 p.2) * ρs p) / diracDensity (ψ p.1 p.2) ^ 2|
  have hDv_cont : ContinuousOn Dv (Icc a b ×ˢ Icc c d) := ContinuousOn.abs <|
    (((continuous_diracGradTerm hψ 0).sub (continuous_diracGradTerm hψ 1)).mul
      (continuous_diracDensity hψ) |>.sub ((continuous_diracCurrent hψ).mul
        ((continuous_diracGradTerm hψ 0).add (continuous_diracGradTerm hψ 1)))).continuousOn.div
      ((continuous_diracDensity hψ).pow 2).continuousOn
      fun p hp ↦ pow_ne_zero 2 (hpos p.1 hp.1 p.2 hp.2).ne'
  obtain ⟨p₀, _, hp₀_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(a, c), ⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩ hDv_cont
  refine ⟨Dv p₀, abs_nonneg _, fun t ht s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hds (s : ℝ) (hs : s ∈ Icc c d) : HasDerivAt (fun s' ↦ bohmVelocity (ψ t s'))
      ((Js (t, s) * diracDensity (ψ t s) - diracCurrent (ψ t s) * ρs (t, s)) /
        diracDensity (ψ t s) ^ 2) s := by
    have hc (i : Fin 2) : HasDerivAt (fun s' ↦ ψ t s' i) (deriv (fun s' ↦ ψ t s' i) s) s :=
      ((((contDiff_pi.mp hψ i).differentiable one_ne_zero (t, s)).hasFDerivAt.comp s
        (hasFDerivAt_prodMk_right t s)).hasDerivAt).congr_deriv
        (by simpa using (deriv_space_psi_eq hψ t s i).symm)
    simp only [bohmVelocity_def, ← diracCurrent_def, ← diracDensity_def]
    exact (((hasDerivAt_norm_sq_complex (hc 0)).sub (hasDerivAt_norm_sq_complex (hc 1))).div
      ((hasDerivAt_norm_sq_complex (hc 0)).add (hasDerivAt_norm_sq_complex (hc 1)))
      (hpos t ht s hs).ne').congr_deriv (by simp [diracCurrent_def, diracDensity_def, Js, ρs, g])
  simpa only [Real.norm_eq_abs] using (convex_Icc c d).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hds s hs).differentiableAt) (fun s hs ↦ by
      rw [(hds s hs).deriv, Real.norm_eq_abs]; exact isMaxOn_iff.mp hp₀_max (t, s) ⟨ht, hs⟩) hs₂ hs₁
private lemma clampIcc_mem {c d : ℝ} (hcd : c ≤ d) (s : ℝ) : max c (min d s) ∈ Icc c d :=
  ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
private lemma abs_clampIcc_sub_le (c d s₁ s₂ : ℝ) :
    |max c (min d s₁) - max c (min d s₂)| ≤ |s₁ - s₂| := by
  wlog h : s₁ ≤ s₂ generalizing s₁ s₂; · simpa only [abs_sub_comm] using this s₂ s₁ (le_of_not_ge h)
  rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (max c (min d s₁)),
    abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl h)))]
  have hmin : min d s₂ ≤ min d s₁ + (s₂ - s₁) := by
    rcases min_cases d s₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [h1] <;>
      linarith [min_le_left d s₂, min_le_right d s₂]
  have hmax : max c (min d s₂) ≤ max c (min d s₁) + (s₂ - s₁) :=
    max_le (by linarith [le_max_left c (min d s₁)]) (by linarith [le_max_right c (min d s₁)])
  linarith
/-- Clamped Bohmian guiding velocity field equal to `bohmVelocity (ψ t s)` on $|s| \le M$. -/
@[expose] def bohmClampedField (ψ : ℝ → ℝ → Fin 2 → ℂ) (M t s : ℝ) : ℝ :=
  bohmVelocity (ψ t (max (-M) (min M s)))
/-- Canonical Bohmian guiding trajectory starting at $q(t_0) = q_0$ on $[0, T]$. -/
@[expose] def bohmTrajectory (ψ : ℝ → ℝ → Fin 2 → ℂ) (M T t₀ q₀ : ℝ) : ℝ → ℝ :=
  ODE.nonautFlow (bohmClampedField ψ M) 0 T t₀ q₀
lemma bohmClampedField_eq_of_mem {ψ : ℝ → ℝ → Fin 2 → ℂ} {M t s : ℝ} (hs : |s| ≤ M) :
    bohmClampedField ψ M t s = bohmVelocity (ψ t s) := by
  have h := abs_le.mp hs; rw [bohmClampedField, min_eq_right h.2, max_eq_right h.1]
lemma abs_bohmClampedField_le_one (ψ : ℝ → ℝ → Fin 2 → ℂ) (M t s : ℝ) :
    |bohmClampedField ψ M t s| ≤ 1 := abs_bohmVelocity_le_one _
@[simp, grind =] lemma bohmTrajectory_init (ψ : ℝ → ℝ → Fin 2 → ℂ) (M : ℝ) {T t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (q₀ : ℝ) : bohmTrajectory ψ M T t₀ q₀ t₀ = q₀ :=
  ODE.nonautFlow_init _ ht₀ q₀
private lemma bohmClampedField_hyp {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hpos : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-M) M, 0 < diracDensity (ψ t s)) :
    ContinuousOn (Function.uncurry (bohmClampedField ψ M)) (Icc 0 T ×ˢ univ) ∧
      ∃ K ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : ℝ,
        ‖bohmClampedField ψ M t x - bohmClampedField ψ M t y‖ ≤ K * ‖x - y‖ := by
  have hv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ bohmVelocity (ψ p.1 p.2)) (Icc 0 T ×ˢ Icc (-M) M) := by
    simp_rw [bohmVelocity_def, ← diracCurrent_def, ← diracDensity_def]
    exact (continuous_diracCurrent hψ).continuousOn.div (continuous_diracDensity hψ).continuousOn
      fun p hp ↦ (hpos p.1 hp.1 p.2 hp.2).ne'
  obtain ⟨K, hK, hlip⟩ := exists_lipschitz_bohmVelocity hψ hT (by linarith : -M ≤ M) hpos
  refine ⟨hv_cont.comp (continuous_fst.prodMk
      (continuous_const.max (continuous_const.min continuous_snd))).continuousOn
      (fun p hp ↦ ⟨hp.1, clampIcc_mem (by linarith) p.2⟩), K, hK, fun t ht x y ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hlip t ht _ (clampIcc_mem (by linarith) x) _ (clampIcc_mem (by linarith) y)).trans
    (mul_le_mul_of_nonneg_left (abs_clampIcc_sub_le (-M) M x y) hK)
/-- Continuity of `bohmTrajectory ψ M T t₀ q₀` on $[0, T]$. -/
theorem continuousOn_bohmTrajectory {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {T M t₀ : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht₀ : t₀ ∈ Icc 0 T) (hpos : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-M) M, 0 < diracDensity (ψ t s))
    (q₀ : ℝ) : ContinuousOn (bohmTrajectory ψ M T t₀ q₀) (Icc 0 T) :=
  let ⟨hc, _, _, hlip⟩ := bohmClampedField_hyp hψ hT hM hpos
  ODE.continuousOn_nonautFlow ht₀ hc hlip q₀
/-- Light-cone displacement bound $|q(t) - q_0| \le |t - t_0|$ for `bohmTrajectory`. -/
theorem abs_bohmTrajectory_sub_le {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {T M t₀ : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht₀ : t₀ ∈ Icc 0 T) (hpos : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-M) M, 0 < diracDensity (ψ t s))
    (q₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) : |bohmTrajectory ψ M T t₀ q₀ t - q₀| ≤ |t - t₀| := by
  obtain ⟨hc, _, _, hlip⟩ := bohmClampedField_hyp hψ hT hM hpos
  rw [show bohmTrajectory ψ M T t₀ q₀ t - q₀ = _ from by
    rw [bohmTrajectory, ODE.nonautFlow_eq_integral ht₀ hc hlip q₀ ht, add_sub_cancel_left],
    ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun τ _ ↦
    (Real.norm_eq_abs _).trans_le (abs_bohmClampedField_le_one ψ M τ _)).trans_eq (one_mul _)
private lemma abs_le_of_cone {q q₀ t t₀ T M : ℝ} (ht : t ∈ Icc 0 T) (ht₀ : t₀ ∈ Icc 0 T)
    (hq₀ : |q₀| + T ≤ M) (hsub : |q - q₀| ≤ |t - t₀|) : |q| ≤ M := by
  have hdt : |t - t₀| ≤ T := abs_le.mpr ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
  have htri := abs_add_le q₀ (q - q₀); rw [add_sub_cancel] at htri; linarith
/-- When $|q_0| + T \le M$, `bohmTrajectory ψ M T t₀ q₀` stays in $[-M, M]$ and solves the
unclamped guiding ODE on $[0, T]$ with strictly positive density. -/
theorem hasDerivWithinAt_bohmTrajectory {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {T M t₀ q₀ : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht₀ : t₀ ∈ Icc 0 T) (hq₀ : |q₀| + T ≤ M)
    (hpos : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-M) M, 0 < diracDensity (ψ t s)) :
    (∀ t ∈ Icc 0 T, |bohmTrajectory ψ M T t₀ q₀ t| ≤ M) ∧
    (∀ t ∈ Icc 0 T, 0 < diracDensity (ψ t (bohmTrajectory ψ M T t₀ q₀ t))) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (bohmTrajectory ψ M T t₀ q₀)
      (bohmVelocity (ψ t (bohmTrajectory ψ M T t₀ q₀ t))) (Icc 0 T) t) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt (bohmTrajectory ψ M T t₀ q₀)
      (bohmVelocity (ψ t (bohmTrajectory ψ M T t₀ q₀ t))) t) := by
  obtain ⟨hfc, _, _, hlip⟩ := bohmClampedField_hyp hψ hT hM hpos
  have hmem : ∀ t ∈ Icc 0 T, |bohmTrajectory ψ M T t₀ q₀ t| ≤ M := fun t ht ↦
    abs_le_of_cone ht ht₀ hq₀ (abs_bohmTrajectory_sub_le hψ hT hM ht₀ hpos q₀ ht)
  refine ⟨hmem, fun t ht ↦ hpos t ht _ (abs_le.mp (hmem t ht)), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := ODE.hasDerivWithinAt_nonautFlow ht₀ hfc hlip q₀ ht
    change HasDerivWithinAt (bohmTrajectory ψ M T t₀ q₀)
      (bohmClampedField ψ M t (bohmTrajectory ψ M T t₀ q₀ t)) (Icc 0 T) t at hd
    rwa [bohmClampedField_eq_of_mem (hmem t ht)] at hd
  · have hd := ODE.hasDerivAt_nonautFlow ht₀ hfc hlip q₀ ht
    change HasDerivAt (bohmTrajectory ψ M T t₀ q₀)
      (bohmClampedField ψ M t (bohmTrajectory ψ M T t₀ q₀ t)) t at hd
    rwa [bohmClampedField_eq_of_mem (hmem t (Ioo_subset_Icc_self ht))] at hd
/-- Uniqueness of classical Bohmian guiding trajectories on $[0, T]$ with $|q_0| + T \le M$. -/
theorem eq_bohmTrajectory_of_hasDerivAt {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {T M t₀ q₀ : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht₀ : t₀ ∈ Icc 0 T) (hq₀ : |q₀| + T ≤ M)
    (hpos : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-M) M, 0 < diracDensity (ψ t s))
    {q : ℝ → ℝ} (hq_c : ContinuousOn q (Icc 0 T)) (hq_init : q t₀ = q₀)
    (hq_d : ∀ t ∈ Ioo 0 T, HasDerivAt q (bohmVelocity (ψ t (q t))) t) :
    ∀ t ∈ Icc 0 T, q t = bohmTrajectory ψ M T t₀ q₀ t := by
  obtain ⟨hfc, _, _, hlip⟩ := bohmClampedField_hyp hψ hT hM hpos
  have hmem : ∀ t ∈ Icc 0 T, |q t| ≤ M := fun t ht ↦
    abs_le_of_cone ht ht₀ hq₀ (hq_init ▸ abs_sub_le_of_hasDerivAt_bohmVelocity ht₀ hq_c hq_d ht)
  exact ODE.eq_nonautFlow_of_hasDerivAt ht₀ hfc hlip hq_c hq_init fun t ht ↦
    (hq_d t ht).congr_deriv
      (bohmClampedField_eq_of_mem (ψ := ψ) (hmem t (Ioo_subset_Icc_self ht))).symm
private lemma bohmVelocity_ode_lt_of_lt_fwd {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {T t₀ : ℝ} {q₁ q₂ : ℝ → ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    (hq₁_c : ContinuousOn q₁ (Icc 0 T)) (hq₂_c : ContinuousOn q₂ (Icc 0 T))
    (hq₁_d : ∀ t ∈ Ioo 0 T, HasDerivAt q₁ (bohmVelocity (ψ t (q₁ t))) t)
    (hq₂_d : ∀ t ∈ Ioo 0 T, HasDerivAt q₂ (bohmVelocity (ψ t (q₂ t))) t)
    (hρ₁ : ∀ t ∈ Icc 0 T, diracDensity (ψ t (q₁ t)) ≠ 0) (hlt : q₁ t₀ < q₂ t₀) :
    ∀ t ∈ Icc t₀ T, q₁ t < q₂ t := by
  by_contra! hex; obtain ⟨tbad, htbad, hle⟩ := hex
  let S := Icc t₀ T ∩ (fun t ↦ q₂ t - q₁ t) ⁻¹' Iic 0
  have hS_cl : IsClosed S := ((hq₂_c.sub hq₁_c).mono
    (Icc_subset_Icc_left ht₀.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₁ := sInf S; have ht₁ : t₁ ∈ S := hS_cl.csInf_mem ⟨tbad, htbad, sub_nonpos.mpr hle⟩
    (bddBelow_Icc.mono inter_subset_left)
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁.1.1 fun h ↦ by linarith [h ▸ hlt, sub_nonpos.mp ht₁.2]
  have hbef : ∀ t ∈ Ico t₀ t₁, q₁ t < q₂ t := fun t ht ↦ by_contra fun hct ↦ absurd
    (⟨⟨ht.1, ht.2.le.trans ht₁.1.2⟩, sub_nonpos.mpr (not_lt.mp hct)⟩ : t ∈ S)
    (notMem_of_lt_csInf ht.2 (bddBelow_Icc.mono inter_subset_left))
  have hq_eq : q₁ t₁ = q₂ t₁ := by
    have hsub : Ico t₀ t₁ ⊆ Icc t₀ t₁ ∩ (fun t ↦ q₂ t - q₁ t) ⁻¹' Ici 0 := fun t ht ↦
      ⟨⟨ht.1, ht.2.le⟩, sub_nonneg.mpr (hbef t ht).le⟩
    have hge : 0 ≤ q₂ t₁ - q₁ t₁ := (closure_minimal hsub (((hq₂_c.sub hq₁_c).mono
      (Icc_subset_Icc ht₀.1 ht₁.1.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      (by rw [closure_Ico ht₀_lt.ne]; exact ⟨ht₀_lt.le, le_rfl⟩)).2
    linarith [sub_nonpos.mp ht₁.2]
  have hρ_pos : 0 < diracDensity (ψ t₁ (q₁ t₁)) :=
    lt_of_le_of_ne (diracDensity_nonneg _) (hρ₁ t₁ (Icc_subset_Icc_left ht₀.1 ht₁.1)).symm
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
    ((continuous_diracDensity hψ).continuousAt (x := (t₁, q₁ t₁))) _ hρ_pos
  obtain ⟨δ₁, hδ₁, hq₁_nhds⟩ := Metric.continuousWithinAt_iff.mp
    (hq₁_c t₁ (Icc_subset_Icc_left ht₀.1 ht₁.1)) (r / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hq₂_nhds⟩ := Metric.continuousWithinAt_iff.mp
    (hq₂_c t₁ (Icc_subset_Icc_left ht₀.1 ht₁.1)) (r / 2) (by positivity)
  let δ := min (min δ₁ δ₂) (min (r / 2) (t₁ - t₀)); have hδ : 0 < δ := by positivity
  let a' := t₁ - δ; let c := q₁ t₁ - r / 2; let d := q₁ t₁ + r / 2
  have ha' : a' ∈ Ico t₀ t₁ := by
    have : δ ≤ t₁ - t₀ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hIcc : Icc a' t₁ ⊆ Icc 0 T := fun t ht ↦ ⟨ht₀.1.trans (ha'.1.trans ht.1), ht.2.trans ht₁.1.2⟩
  have hpos_rect : ∀ t ∈ Icc a' t₁, ∀ s ∈ Icc c d, 0 < diracDensity (ψ t s) := fun t ht s hs ↦ by
    have hdiff := hball (show dist (t, s) (t₁, q₁ t₁) < r from by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      have : δ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
      dsimp only [c, d] at hs; exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
        ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
    rw [Real.dist_eq, abs_lt] at hdiff; linarith
  obtain ⟨K, hK, hlip⟩ := exists_lipschitz_bohmVelocity hψ (by linarith : a' ≤ t₁)
    (by dsimp [c, d]; linarith) hpos_rect
  have hq_box : ∀ t ∈ Ioo a' t₁, q₁ t ∈ Icc c d ∧ q₂ t ∈ Icc c d := fun t ht ↦ by
    have hdt : dist t t₁ < min δ₁ δ₂ := by
      have : δ ≤ min δ₁ δ₂ := min_le_left _ _
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h1 := hq₁_nhds (hIcc (Ioo_subset_Icc_self ht)) (lt_of_lt_of_le hdt (min_le_left _ _))
    have h2 := hq₂_nhds (hIcc (Ioo_subset_Icc_self ht)) (lt_of_lt_of_le hdt (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at h1 h2; rw [← hq_eq] at h2
    dsimp only [c, d]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcomp := ODE.ode_comparison_lt_of_lt (F := fun t y ↦ bohmVelocity (ψ t (max c (min d y))))
    hK (hq₁_c.mono hIcc) (hq₂_c.mono hIcc)
    (fun t ht ↦ hq₁_d t ⟨ht₀.1.trans_lt (ha'.1.trans_lt ht.1), ht.2.trans_le ht₁.1.2⟩)
    (fun t ht ↦ hq₂_d t ⟨ht₀.1.trans_lt (ha'.1.trans_lt ht.1), ht.2.trans_le ht₁.1.2⟩)
    (fun t ht y₁ y₂ ↦ (hlip t (Ioo_subset_Icc_self ht) _ (clampIcc_mem (by dsimp [c, d]; linarith)
      y₁) _ (clampIcc_mem (by dsimp [c, d]; linarith) y₂)).trans
      (mul_le_mul_of_nonneg_left (abs_clampIcc_sub_le c d y₁ y₂) hK))
    (fun t ht ↦ by rw [min_eq_right (hq_box t ht).1.2, max_eq_right (hq_box t ht).1.1])
    (fun t ht ↦ by rw [min_eq_right (hq_box t ht).2.2, max_eq_right (hq_box t ht).2.1])
    (hbef a' ha') t₁ ⟨by linarith, le_rfl⟩
  linarith
/-- Non-crossing / order preservation for any two classical guiding trajectories of a $C^1$ spinor
field `ψ` along which `diracDensity` does not vanish. -/
theorem bohmVelocity_ode_lt_of_lt_along {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {T t₀ : ℝ} {q₁ q₂ : ℝ → ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (hq₁_c : ContinuousOn q₁ (Icc 0 T)) (hq₂_c : ContinuousOn q₂ (Icc 0 T))
    (hq₁_d : ∀ t ∈ Ioo 0 T, HasDerivAt q₁ (bohmVelocity (ψ t (q₁ t))) t)
    (hq₂_d : ∀ t ∈ Ioo 0 T, HasDerivAt q₂ (bohmVelocity (ψ t (q₂ t))) t)
    (hρ₁ : ∀ t ∈ Icc 0 T, diracDensity (ψ t (q₁ t)) ≠ 0)
    (hlt : q₁ t₀ < q₂ t₀) : ∀ t ∈ Icc 0 T, q₁ t < q₂ t := by
  intro t ht; rcases le_total t₀ t with hge | hle
  · exact bohmVelocity_ode_lt_of_lt_fwd hψ ht₀ hq₁_c hq₂_c hq₁_d hq₂_d hρ₁ hlt t ⟨hge, ht.2⟩
  · let ψ_rev (τ s : ℝ) : Fin 2 → ℂ := ![ψ (T - τ) s 1, ψ (T - τ) s 0]
    have hψ_rev : ContDiff ℝ 1 (Function.uncurry ψ_rev) := contDiff_pi.mpr <| Fin.forall_fin_two.mpr
      ⟨(contDiff_pi.mp hψ 1).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
       (contDiff_pi.mp hψ 0).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)⟩
    have hmap : MapsTo (fun τ ↦ T - τ) (Icc 0 T) (Icc 0 T) :=
      fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hd_rev {q : ℝ → ℝ} (hq_d : ∀ τ ∈ Ioo 0 T, HasDerivAt q (bohmVelocity (ψ τ (q τ))) τ) :
        ∀ τ ∈ Ioo 0 T, HasDerivAt (fun r ↦ q (T - r)) (bohmVelocity (ψ_rev τ (q (T - τ)))) τ :=
      fun τ hτ ↦ (((hq_d (T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).comp τ
        ((hasDerivAt_const τ T).sub (hasDerivAt_id τ))).congr_deriv (by
          dsimp [ψ_rev]; rw [bohmVelocity_def, bohmVelocity_def]; simp; ring))
    have hfwd := bohmVelocity_ode_lt_of_lt_fwd (T := T) (t₀ := T - t₀) hψ_rev
      ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
      (hq₁_c.comp (continuous_const.sub continuous_id).continuousOn hmap)
      (hq₂_c.comp (continuous_const.sub continuous_id).continuousOn hmap)
      (hd_rev hq₁_d) (hd_rev hq₂_d)
      (fun τ hτ ↦ by simpa [ψ_rev, diracDensity_def, add_comm] using hρ₁ (T - τ) (hmap hτ))
      (by simpa [sub_sub_cancel] using hlt) (T - t) ⟨by linarith, by linarith [ht.1]⟩
    simpa [sub_sub_cancel] using hfwd
/-- Order preservation for `bohmTrajectory` on $[0, T]$ from separation at $t_0 \in [0, T]$. -/
theorem bohmTrajectory_lt_of_lt {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {T M t₀ q₁ q₂ : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht₀ : t₀ ∈ Icc 0 T) (hq₁ : |q₁| + T ≤ M) (hq₂ : |q₂| + T ≤ M)
    (hpos : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-M) M, 0 < diracDensity (ψ t s)) (hlt : q₁ < q₂) :
    ∀ t ∈ Icc 0 T, bohmTrajectory ψ M T t₀ q₁ t < bohmTrajectory ψ M T t₀ q₂ t :=
  let h1 := hasDerivWithinAt_bohmTrajectory hψ hT hM ht₀ hq₁ hpos
  let h2 := hasDerivWithinAt_bohmTrajectory hψ hT hM ht₀ hq₂ hpos
  bohmVelocity_ode_lt_of_lt_along hψ ht₀ (continuousOn_bohmTrajectory hψ hT hM ht₀ hpos q₁)
    (continuousOn_bohmTrajectory hψ hT hM ht₀ hpos q₂) h1.2.2.2 h2.2.2.2
    (fun t ht ↦ (h1.2.1 t ht).ne') (by simpa [ht₀] using hlt)
/-- Time derivative of a moving-interval probability integral for any classical Dirac solution. -/
theorem hasDerivAt_integral_diracDensity {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) {q₁ q₂ : ℝ → ℝ} {q₁' q₂' t : ℝ}
    (hq₁ : HasDerivAt q₁ q₁' t) (hq₂ : HasDerivAt q₂ q₂' t) :
    HasDerivAt (fun τ ↦ ∫ s in (q₁ τ)..(q₂ τ), diracDensity (ψ τ s))
      (q₂' * diracDensity (ψ t (q₂ t)) - q₁' * diracDensity (ψ t (q₁ t)) +
        diracCurrent (ψ t (q₁ t)) - diracCurrent (ψ t (q₂ t))) t := by
  let G (s τ : ℝ) : ℝ := diracDensity (ψ τ s)
  let Gt (s τ : ℝ) : ℝ := -(2 * (starRingEnd ℂ (ψ τ s 0) * deriv (fun s' ↦ ψ τ s' 0) s).re -
    2 * (starRingEnd ℂ (ψ τ s 1) * deriv (fun s' ↦ ψ τ s' 1) s).re)
  have hsw : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1) := continuous_snd.prodMk continuous_fst
  have hG_c : Continuous (Function.uncurry G) := (continuous_diracDensity hψ.contDiff).comp hsw
  have hGt_c : Continuous (Function.uncurry Gt) := (((continuous_diracGradTerm hψ.contDiff 0).sub
    (continuous_diracGradTerm hψ.contDiff 1)).comp hsw).neg
  have hftc : (∫ s in (q₁ t)..(q₂ t), Gt s t) =
      diracCurrent (ψ t (q₁ t)) - diracCurrent (ψ t (q₂ t)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -diracCurrent (ψ t u))
      (fun s _ ↦ (hasDerivAt_diracCurrent_space hψ t s).neg)
      ((hGt_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]; ring
  refine (hasDerivAt_moving_integral hG_c hGt_c (fun s τ ↦ hasDerivAt_diracDensity_time hψ τ s)
    hq₁ hq₂).congr_deriv ?_; simpa [G, hftc] using by ring
/-- Continuity-equation conservation of integrated Dirac probability between two Bohmian guiding
trajectories: $\int_{q_1(T)}^{q_2(T)} \rho(T, s)\,ds = \int_{q_1(0)}^{q_2(0)} \rho(0, s)\,ds$. -/
theorem dirac_continuity_integral_eq {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) {T : ℝ} (hT : 0 ≤ T) {q₁ q₂ : ℝ → ℝ}
    (hq₁_c : ContinuousOn q₁ (Icc 0 T)) (hq₂_c : ContinuousOn q₂ (Icc 0 T))
    (hq₁_d : ∀ t ∈ Ioo 0 T, HasDerivAt q₁ (bohmVelocity (ψ t (q₁ t))) t)
    (hq₂_d : ∀ t ∈ Ioo 0 T, HasDerivAt q₂ (bohmVelocity (ψ t (q₂ t))) t)
    (hρ₁ : ∀ t ∈ Ioo 0 T, diracDensity (ψ t (q₁ t)) ≠ 0)
    (hρ₂ : ∀ t ∈ Ioo 0 T, diracDensity (ψ t (q₂ t)) ≠ 0) :
    ∫ s in (q₁ T)..(q₂ T), diracDensity (ψ T s) = ∫ s in (q₁ 0)..(q₂ 0), diracDensity (ψ 0 s) := by
  let E (τ : ℝ) : ℝ := ∫ s in (q₁ τ)..(q₂ τ), diracDensity (ψ τ s)
  have hbd {q : ℝ → ℝ} (hc : ContinuousOn q (Icc 0 T)) : ∃ a b, ∀ t ∈ Icc 0 T, q t ∈ Icc a b :=
    let ⟨a, ha⟩ := (isCompact_Icc.image_of_continuousOn hc).bddBelow
    let ⟨b, hb⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
    ⟨a, b, fun t ht ↦ ⟨ha ⟨t, ht, rfl⟩, hb ⟨t, ht, rfl⟩⟩⟩
  obtain ⟨a₁, b₁, hb₁⟩ := hbd hq₁_c; obtain ⟨a₂, b₂, hb₂⟩ := hbd hq₂_c
  have hE_c : ContinuousOn E (Icc 0 T) := intervalIntegral.continuousOn_integral_of_continuousOn
    ((continuous_diracDensity hψ.contDiff).comp (continuous_snd.prodMk continuous_fst)).continuousOn
    hq₁_c hq₂_c
    (fun t ht ↦ ⟨(min_le_left _ _).trans (hb₁ t ht).1, (hb₁ t ht).2.trans (le_max_left _ _)⟩)
    (fun t ht ↦ ⟨(min_le_right _ _).trans (hb₂ t ht).1, (hb₂ t ht).2.trans (le_max_right _ _)⟩)
  have hE_d : ∀ t ∈ Ioo 0 T, HasDerivAt (fun τ ↦ E τ - E 0) 0 t := fun t ht ↦
    ((hasDerivAt_integral_diracDensity hψ (hq₁_d t ht) (hq₂_d t ht)).sub_const _).congr_deriv
      (by simp_rw [show ∀ v, bohmVelocity v = diracCurrent v / diracDensity v from fun _ ↦ rfl]
          have h1 := hρ₁ t ht; have h2 := hρ₂ t ht; field_simp; ring)
  simpa [gronwallBound_K0, sub_eq_zero] using TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ E τ - E 0) (f' := fun _ ↦ 0) (δ := 0) (K := 0) (ε := 0) ⟨le_rfl, hT⟩
    (hE_c.sub continuousOn_const) hE_d (by simp) (fun _ _ ↦ by simp) T ⟨hT, le_rfl⟩
private lemma quantumEquilibriumMeasure_def (ψ₀ : ℝ → Fin 2 → ℂ) :
    quantumEquilibriumMeasure ψ₀ =
      MeasureTheory.volume.withDensity fun s ↦ ENNReal.ofReal (diracDensity (ψ₀ s)) := rfl
/-- Evaluation of `quantumEquilibriumMeasure (ψ t)` on `(a, b)` as an interval integral. -/
theorem quantumEquilibriumMeasure_Ioo_eq_integral {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {t a b : ℝ} (hab : a ≤ b) :
    quantumEquilibriumMeasure (ψ t) (Ioo a b) =
      ENNReal.ofReal (∫ s in a..b, diracDensity (ψ t s)) := by
  have hc : Continuous (fun s ↦ diracDensity (ψ t s)) :=
    (continuous_diracDensity hψ).comp (continuous_const.prodMk continuous_id)
  rw [quantumEquilibriumMeasure_def, withDensity_apply _ measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ diracDensity_nonneg _),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hab]
/-- Reynolds equivariance of the quantum equilibrium measure between two ordered Bohmian guiding
trajectories ($q_1(0) < q_2(0)$) of a classical Dirac solution
(`\label{thm:main}`, `nptz_arxiv.tex:608–611`). -/
theorem dirac_equilibrium_equivariance {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) {T : ℝ} (hT : 0 ≤ T) {q₁ q₂ : ℝ → ℝ}
    (hq₁_c : ContinuousOn q₁ (Icc 0 T)) (hq₂_c : ContinuousOn q₂ (Icc 0 T))
    (hq₁_d : ∀ t ∈ Ioo 0 T, HasDerivAt q₁ (bohmVelocity (ψ t (q₁ t))) t)
    (hq₂_d : ∀ t ∈ Ioo 0 T, HasDerivAt q₂ (bohmVelocity (ψ t (q₂ t))) t)
    (hρ₁ : ∀ t ∈ Icc 0 T, diracDensity (ψ t (q₁ t)) ≠ 0)
    (hρ₂ : ∀ t ∈ Icc 0 T, diracDensity (ψ t (q₂ t)) ≠ 0) (hlt : q₁ 0 < q₂ 0) :
    q₁ T < q₂ T ∧ quantumEquilibriumMeasure (ψ 0) (Ioo (q₁ 0) (q₂ 0)) =
      quantumEquilibriumMeasure (ψ T) (Ioo (q₁ T) (q₂ T)) := by
  have hltT := bohmVelocity_ode_lt_of_lt_along hψ.contDiff ⟨le_rfl, hT⟩ hq₁_c hq₂_c hq₁_d hq₂_d
    hρ₁ hlt T ⟨hT, le_rfl⟩
  refine ⟨hltT, ?_⟩
  rw [quantumEquilibriumMeasure_Ioo_eq_integral hψ.contDiff hlt.le,
    quantumEquilibriumMeasure_Ioo_eq_integral hψ.contDiff hltT.le,
    dirac_continuity_integral_eq hψ hT hq₁_c hq₂_c hq₁_d hq₂_d
      (fun t ht ↦ hρ₁ t (Ioo_subset_Icc_self ht)) (fun t ht ↦ hρ₂ t (Ioo_subset_Icc_self ht))]
/-- Final-data version of Reynolds equivariance: given $q_1(T) < q_2(T)$, one has $q_1(0) < q_2(0)$
and $\mathbf{P}^{\psi_0}(q_1(0), q_2(0)) = \mathbf{P}^{\psi_T}(q_1(T), q_2(T))$. -/
theorem dirac_equilibrium_equivariance_of_final {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) {T : ℝ} (hT : 0 ≤ T) {q₁ q₂ : ℝ → ℝ}
    (hq₁_c : ContinuousOn q₁ (Icc 0 T)) (hq₂_c : ContinuousOn q₂ (Icc 0 T))
    (hq₁_d : ∀ t ∈ Ioo 0 T, HasDerivAt q₁ (bohmVelocity (ψ t (q₁ t))) t)
    (hq₂_d : ∀ t ∈ Ioo 0 T, HasDerivAt q₂ (bohmVelocity (ψ t (q₂ t))) t)
    (hρ₁ : ∀ t ∈ Icc 0 T, diracDensity (ψ t (q₁ t)) ≠ 0)
    (hρ₂ : ∀ t ∈ Icc 0 T, diracDensity (ψ t (q₂ t)) ≠ 0) (hltT : q₁ T < q₂ T) :
    q₁ 0 < q₂ 0 ∧ quantumEquilibriumMeasure (ψ 0) (Ioo (q₁ 0) (q₂ 0)) =
      quantumEquilibriumMeasure (ψ T) (Ioo (q₁ T) (q₂ T)) :=
  let hlt0 := bohmVelocity_ode_lt_of_lt_along hψ.contDiff ⟨hT, le_rfl⟩ hq₁_c hq₂_c hq₁_d hq₂_d
    hρ₁ hltT 0 ⟨le_rfl, hT⟩
  ⟨hlt0, (dirac_equilibrium_equivariance hψ hT hq₁_c hq₂_c hq₁_d hq₂_d hρ₁ hρ₂ hlt0).2⟩

end Papers.arxiv_2512_21423
