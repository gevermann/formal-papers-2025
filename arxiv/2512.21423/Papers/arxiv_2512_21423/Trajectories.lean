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

public import Papers.arxiv_2512_21423.Barriers
public import Papers.arxiv_2512_21423.Defs
public import Papers.arxiv_2512_21423.DiracCauchy
public import Papers.arxiv_2512_21423.StationaryPhase
public import Papers.arxiv_2512_21423.TrajectoryStability

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2512_21423.BlochAndPackets

/-!
# Asymptotic Velocity, Momentum, Energy, and Straight-Line Trajectories (Theorem 2.1)

Complete proof of §3.3 (Proof of Theorem 2.1, lines 573–605) and asymptotic
Bohmian velocity, trajectory, momentum, and energy estimates for 1D free Dirac Gaussian wave packets
(`arXiv:2512.21423v2`, §2.4 & §3.3) generalized to arbitrary normalized complex spinor initial
amplitudes `(aMinus aPlus : ℂ)` (`‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1`, `psiComplexInit`, `spaUComplex`)
under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex (I)
open Filter MeasureTheory Real Set
open scoped ContDiff Real Topology

/-! ### 1. Quantum Equilibrium Measure API and Gaussian Tail Bounds -/

/-- Explicit definition of the quantum equilibrium measure $\mathbf{P}^{\psi_0}$. -/
lemma quantumEquilibriumMeasure_def (ψ₀ : ℝ → Fin 2 → ℂ) :
    quantumEquilibriumMeasure ψ₀ =
      MeasureTheory.volume.withDensity fun s ↦ ENNReal.ofReal (diracDensity (ψ₀ s)) := rfl

/-- Characterization of quantitative $\varepsilon$-typicality `IsQuantumTypicalWithin`. -/
lemma isQuantumTypicalWithin_iff (ψ₀ : ℝ → Fin 2 → ℂ) (ε : ℝ) (P : ℝ → Prop) :
    IsQuantumTypicalWithin ψ₀ ε P ↔
      quantumEquilibriumMeasure ψ₀ {q₀ : ℝ | ¬ P q₀} < ENNReal.ofReal ε := Iff.rfl

private lemma vel0_eq (p₀ : ℝ) : vel0 p₀ = p₀ / energy0 p₀ := rfl
private lemma bohmMomentumSpinor_def' (m : ℝ) (v : Fin 2 → ℂ) :
    bohmMomentumSpinor m v = m * diracCurrent v / (2 * (v 0 * starRingEnd ℂ (v 1)).re) := rfl
private lemma bohmEnergySpinor_def' (m : ℝ) (v : Fin 2 → ℂ) :
    bohmEnergySpinor m v = m * diracDensity v / (2 * (v 0 * starRingEnd ℂ (v 1)).re) := rfl
private lemma eigenAmpMinus_def' (aMinus aPlus : ℂ) (p₀ : ℝ) : eigenAmpMinus aMinus aPlus p₀ =
    (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * aMinus +
      (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * aPlus := rfl
private lemma eigenAmpPlus_def' (aMinus aPlus : ℂ) (p₀ : ℝ) : eigenAmpPlus aMinus aPlus p₀ =
    (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * aMinus -
      (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * aPlus := rfl
private lemma rightPacketAmp_def' (aMinus aPlus : ℂ) (p₀ : ℝ) : rightPacketAmp aMinus aPlus p₀ =
    if 0 < p₀ then eigenAmpMinus aMinus aPlus p₀ else eigenAmpPlus aMinus aPlus p₀ := rfl
private lemma leftPacketAmp_def' (aMinus aPlus : ℂ) (p₀ : ℝ) : leftPacketAmp aMinus aPlus p₀ =
    if 0 < p₀ then eigenAmpPlus aMinus aPlus p₀ else eigenAmpMinus aMinus aPlus p₀ := rfl
private lemma continuous_gaussianAmp' (σ : ℝ) : Continuous (gaussianAmp σ) :=
  (contDiff_gaussianAmp (n := 0) σ).continuous
private lemma cos_sin_unit_norm (ϑ : ℝ) :
    ‖(Real.cos (ϑ / 2) : ℂ)‖ ^ 2 + ‖(Real.sin (ϑ / 2) : ℂ)‖ ^ 2 = 1 := by
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

/-- Pointwise Dirac density of `psiMixedInit ϑ w p₀ σ` equals `gaussianAmp σ s ^ 2`. -/
lemma diracDensity_psiMixedInit (ϑ w p₀ σ s : ℝ) :
    diracDensity (psiMixedInit ϑ w p₀ σ s) = gaussianAmp σ s ^ 2 := by
  rw [psiMixedInit_eq_psiComplexInit, diracDensity_psiComplexInit, cos_sin_unit_norm, one_mul]

private lemma integrable_gaussianAmp_sq' {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun s : ℝ ↦ gaussianAmp σ s ^ 2) volume := by
  have h : (fun s : ℝ ↦ gaussianAmp σ s ^ 2) =
      fun s ↦ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 2) * Real.exp (-((2 * σ ^ 2)⁻¹) * s ^ 2) := by
    ext s; rw [gaussianAmp_def, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.exp_nat_mul]
    congr 2; · norm_num
    · have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'; field_simp; ring
  rw [h]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

/-- Exponential tail bound on $\int_{|s| \ge A \sigma} f_\sigma(s)^2\,ds$ for $\sigma > 0$ and
$A \ge 0$. -/
theorem gaussianAmp_tail_integral_le {σ A : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) :
    (∫ s in {s : ℝ | A * σ ≤ |s|}, gaussianAmp σ s ^ 2) ≤
      Real.sqrt 2 * Real.exp (-A ^ 2 / 4) := by
  let S : Set ℝ := {s : ℝ | A * σ ≤ |s|}
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 2)
  let b : ℝ := (4 * σ ^ 2)⁻¹
  let g : ℝ → ℝ := fun s ↦ (c * Real.exp (-A ^ 2 / 4)) * Real.exp (-b * s ^ 2)
  have hb : 0 < b := by positivity
  have hc_eq : c = (Real.sqrt (2 * π * σ ^ 2))⁻¹ := by
    dsimp [c]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; norm_num
  have hg_int : Integrable g volume := (integrable_exp_neg_mul_sq hb).const_mul _
  have hpt : ∀ s ∈ S, gaussianAmp σ s ^ 2 ≤ g s := fun s hs ↦ by
    have h1 : A * σ ≤ |s| := hs
    rw [← abs_of_nonneg (mul_nonneg hA hσ.le)] at h1
    have hsq : A ^ 2 * σ ^ 2 ≤ s ^ 2 := by simpa [mul_pow] using sq_le_sq.mpr h1
    have hexp_le : -s ^ 2 / (2 * σ ^ 2) ≤ -A ^ 2 / 4 + -b * s ^ 2 := by
      have h2 : A ^ 2 / 4 ≤ s ^ 2 / (4 * σ ^ 2) :=
        (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
      dsimp [b]; field_simp [hσ.ne']; linarith
    dsimp [g]; rw [gaussianAmp_def, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (-(1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = -(1 : ℝ) / 2 by norm_num, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-s ^ 2 / (4 * σ ^ 2)) = -s ^ 2 / (2 * σ ^ 2) by norm_num; ring]
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
  have hg_eval : (∫ s : ℝ, g s) = Real.sqrt 2 * Real.exp (-A ^ 2 / 4) := by
    dsimp [g]; rw [integral_const_mul, integral_gaussian b, hc_eq]
    have hrad : (Real.sqrt (2 * π * σ ^ 2))⁻¹ * Real.sqrt (π / b) = Real.sqrt 2 := by
      have hb_eq : π / b = 2 * (2 * π * σ ^ 2) := by dsimp [b]; rw [div_inv_eq_mul]; ring
      rw [hb_eq, Real.sqrt_mul zero_le_two, mul_comm (Real.sqrt 2), ← mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
    rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc, hrad]
  exact ((setIntegral_mono_on (integrable_gaussianAmp_sq' hσ).integrableOn hg_int.integrableOn
    (isClosed_le continuous_const continuous_abs).measurableSet hpt).trans
    (setIntegral_le_integral hg_int
      (Eventually.of_forall fun _ ↦ by dsimp [g]; positivity))).trans_eq hg_eval

/-- Core Gaussian mass lower bound $\int_{-K \sigma}^{K \sigma} f_\sigma(s)^2\,ds \ge
1 - \sqrt{2} e^{-K^2/4}$. -/
lemma integral_gaussianAmp_sq_Icc_ge {σ K : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K) :
    1 - Real.sqrt 2 * Real.exp (-K ^ 2 / 4) ≤
      ∫ s in (-K * σ)..(K * σ), gaussianAmp σ s ^ 2 := by
  let S : Set ℝ := {s : ℝ | K * σ ≤ |s|}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
  have hcompl : Sᶜ = Ioo (-K * σ) (K * σ) := by ext s; simp [S, abs_lt, neg_mul]
  have hadd := integral_add_compl hS (integrable_gaussianAmp_sq' hσ)
  rw [integral_gaussianAmp_sq hσ, hcompl, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by nlinarith)] at hadd
  linarith [gaussianAmp_tail_integral_le hσ hK]

/-- Gaussian tail cutoff threshold `A₀ > 0` for arbitrary `η > 0`. -/
lemma exists_gaussian_tail_cutoff {σ η : ℝ} (_hσ : 0 < σ) (hη : 0 < η) :
    ∃ A₀ > 0, ∀ A ≥ A₀, Real.sqrt 2 * Real.exp (-A ^ 2 / 4) < η := by
  have htend : Tendsto (fun A : ℝ ↦ Real.sqrt 2 * Real.exp (-A ^ 2 / 4)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = Real.sqrt 2 * 0 by ring]
    refine (tendsto_exp_atBot.comp ?_).const_mul _
    rw [show (fun A : ℝ ↦ -A ^ 2 / 4) = fun A : ℝ ↦ -(1 / 4 : ℝ) * A ^ 2 by ext A; ring]
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (by norm_num)
  obtain ⟨A₀, hA₀, hA₀p⟩ := ((htend.eventually (gt_mem_nhds hη)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨A₀, hA₀p, fun A hA ↦ ?_⟩
  have h1 : Real.exp (-A ^ 2 / 4) ≤ Real.exp (-A₀ ^ 2 / 4) := Real.exp_le_exp.mpr <|
    div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hA₀p.le hA 2)) (by norm_num)
  exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_lt hA₀

/-- Quantum equilibrium measure tail bound outside `(-A * σ, A * σ)` for normalized
`psiComplexInit aMinus aPlus w p₀ σ`. -/
lemma measure_psiComplexInit_tail_le {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {w p₀ σ A : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) :
    quantumEquilibriumMeasure (psiComplexInit aMinus aPlus w p₀ σ)
        (Iic (-A * σ) ∪ Ici (A * σ)) ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-A ^ 2 / 4)) := by
  let S : Set ℝ := {s : ℝ | A * σ ≤ |s|}
  have hm : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
  have hsub : Iic (-A * σ) ∪ Ici (A * σ) ⊆ S := fun s hs ↦ by
    rcases hs with h | h
    · change A * σ ≤ |s|; rw [mem_Iic] at h
      exact le_trans (by linarith : A * σ ≤ -s) (neg_le_abs s)
    · exact le_trans h (le_abs_self s)
  refine (measure_mono hsub).trans ?_
  rw [quantumEquilibriumMeasure_def, withDensity_apply _ hm]
  simp_rw [diracDensity_psiComplexInit, hnorm, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianAmp_sq' hσ).integrableOn
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (gaussianAmp_tail_integral_le hσ hA)

/-- Quantum equilibrium measure tail bound outside `(-A * σ, A * σ)` for `psiMixedInit`. -/
lemma measure_psiMixedInit_tail_le {ϑ w p₀ σ A : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) :
    quantumEquilibriumMeasure (psiMixedInit ϑ w p₀ σ) (Iic (-A * σ) ∪ Ici (A * σ)) ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-A ^ 2 / 4)) := by
  rw [psiMixedInit_eq_psiComplexInit]
  exact measure_psiComplexInit_tail_le (cos_sin_unit_norm ϑ) hσ hA

private lemma measure_psiComplexInit_Icc_eq_Ioo (aMinus aPlus : ℂ) {w p₀ σ a b : ℝ}
    (hab : a ≤ b) :
    quantumEquilibriumMeasure (psiComplexInit aMinus aPlus w p₀ σ) (Icc a b) =
      ENNReal.ofReal (∫ s in a..b, diracDensity (psiComplexInit aMinus aPlus w p₀ σ s)) := by
  have hnull (x : ℝ) :
      quantumEquilibriumMeasure (psiComplexInit aMinus aPlus w p₀ σ) {x} = 0 := by
    rw [quantumEquilibriumMeasure_def]; exact (withDensity_absolutelyContinuous _ _) (by simp)
  have hsub : Icc a b ⊆ Ioo a b ∪ ({a} ∪ {b}) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | h1; · exact Or.inr (Or.inl rfl)
    rcases eq_or_lt_of_le hs.2 with rfl | h2; · exact Or.inr (Or.inr rfl)
    exact Or.inl ⟨h1, h2⟩
  have hle : quantumEquilibriumMeasure (psiComplexInit aMinus aPlus w p₀ σ) (Icc a b) ≤
      quantumEquilibriumMeasure (psiComplexInit aMinus aPlus w p₀ σ) (Ioo a b) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
    rw [measure_union_null (hnull a) (hnull b), add_zero]
  have hge : quantumEquilibriumMeasure (psiComplexInit aMinus aPlus w p₀ σ) (Ioo a b) ≤
      quantumEquilibriumMeasure (psiComplexInit aMinus aPlus w p₀ σ) (Icc a b) :=
    measure_mono Ioo_subset_Icc_self
  rw [le_antisymm hle hge, quantumEquilibriumMeasure_def, withDensity_apply _ measurableSet_Ioo]
  have hc : Continuous (fun s ↦ diracDensity (psiComplexInit aMinus aPlus w p₀ σ s)) := by
    simp_rw [diracDensity_psiComplexInit]
    exact continuous_const.mul ((continuous_gaussianAmp' σ).pow 2)
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (Eventually.of_forall fun _ ↦ diracDensity_nonneg _),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hab]

/-- Quantitative `ε`-typicality of the two-branch annulus `(-A * σ, qm) ∪ (qp, A * σ)` for
normalized `psiComplexInit`. -/
lemma isQuantumTypicalWithin_annulus_complex {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {w p₀ σ A qm qp ε : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A)
    (hmp : qm < qp) (htail : Real.sqrt 2 * Real.exp (-A ^ 2 / 4) ≤ ε / 4)
    (hmid : (∫ s in qm..qp, diracDensity (psiComplexInit aMinus aPlus w p₀ σ s)) ≤ ε / 2)
    (hε : 0 < ε) :
    IsQuantumTypicalWithin (psiComplexInit aMinus aPlus w p₀ σ) ε
      (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) qm ∪ Ioo qp (A * σ)) := by
  have hcov : {q₀ : ℝ | ¬ (q₀ ∈ Ioo (-A * σ) qm ∪ Ioo qp (A * σ))} ⊆
      (Iic (-A * σ) ∪ Ici (A * σ)) ∪ Icc qm qp := fun q₀ hq₀ ↦ by
    simp only [mem_ofPred_eq, mem_union, mem_Ioo, not_or, not_and, not_lt] at hq₀
    rcases le_or_gt q₀ (-A * σ) with h1 | h1; · exact Or.inl (Or.inl h1)
    rcases le_or_gt (A * σ) q₀ with h2 | h2; · exact Or.inl (Or.inr h2)
    exact Or.inr ⟨hq₀.1 h1, le_of_not_gt (mt hq₀.2 (not_le.mpr h2))⟩
  have h1 := (measure_psiComplexInit_tail_le hnorm (w := w) (p₀ := p₀) hσ hA).trans
    (ENNReal.ofReal_le_ofReal htail)
  have h2 := (measure_psiComplexInit_Icc_eq_Ioo aMinus aPlus (w := w) (p₀ := p₀)
    hmp.le).symm ▸ ENNReal.ofReal_le_ofReal hmid
  rw [isQuantumTypicalWithin_iff]
  refine (measure_mono hcov).trans_lt ((measure_union_le _ _).trans_lt ?_)
  refine (add_le_add h1 h2).trans_lt ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

/-- Quantitative `ε`-typicality of the two-branch annulus `(-A * σ, qm) ∪ (qp, A * σ)` for
`psiMixedInit`. -/
lemma isQuantumTypicalWithin_annulus {ϑ w p₀ σ A qm qp ε : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A)
    (hmp : qm < qp) (htail : Real.sqrt 2 * Real.exp (-A ^ 2 / 4) ≤ ε / 4)
    (hmid : (∫ s in qm..qp, diracDensity (psiMixedInit ϑ w p₀ σ s)) ≤ ε / 2)
    (hε : 0 < ε) :
    IsQuantumTypicalWithin (psiMixedInit ϑ w p₀ σ) ε
      (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) qm ∪ Ioo qp (A * σ)) := by
  simpa only [psiMixedInit_eq_psiComplexInit] using isQuantumTypicalWithin_annulus_complex
    (cos_sin_unit_norm ϑ) hσ hA hmp htail (by simpa [psiMixedInit_eq_psiComplexInit] using hmid)
    hε

/-! ### 2. Asymptotic Bohmian Velocity, Momentum, and Energy Bounds for `spaUComplex` -/

private lemma norm_phi_packet (f w θ : ℝ) :
    ‖(f : ℂ) * Complex.exp (I * (w : ℂ) * (θ : ℂ))‖ ^ 2 = f ^ 2 := by
  rw [norm_mul, mul_pow, show I * (w : ℂ) * (θ : ℂ) = ((w * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma eigenSpinor_current_cross (Θ : ℝ) (zM zP : ℂ) :
    let u0 := (Real.cos (Θ / 2) : ℂ) * zM + (Real.sin (Θ / 2) : ℂ) * zP
    let u1 := (Real.sin (Θ / 2) : ℂ) * zM - (Real.cos (Θ / 2) : ℂ) * zP
    ‖u0‖ ^ 2 - ‖u1‖ ^ 2 =
      Real.cos Θ * (‖zM‖ ^ 2 - ‖zP‖ ^ 2) + 2 * Real.sin Θ * (starRingEnd ℂ zM * zP).re ∧
    2 * (u0 * starRingEnd ℂ u1).re =
      Real.sin Θ * (‖zM‖ ^ 2 - ‖zP‖ ^ 2) - 2 * Real.cos Θ * (starRingEnd ℂ zM * zP).re := by
  intro u0 u1
  have hn (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hc2 : Real.cos Θ = Real.cos (Θ / 2) ^ 2 - Real.sin (Θ / 2) ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul' (Θ / 2)
  have hs2 : Real.sin Θ = 2 * Real.sin (Θ / 2) * Real.cos (Θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (Θ / 2)
  dsimp only [u0, u1]
  constructor
  · simp only [hn, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      hc2, hs2]
    ring
  · simp only [hn, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      hc2, hs2]
    ring

private lemma spaUComplex_eigen_formulas (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    let U := spaUComplex aMinus aPlus w p₀ σ t s
    let cM := eigenAmpMinus aMinus aPlus p₀
    let cP := eigenAmpPlus aMinus aPlus p₀
    let fM := gaussianAmp σ (s - vel0 p₀ * t)
    let fP := gaussianAmp σ (s + vel0 p₀ * t)
    diracDensity U = ‖cM‖ ^ 2 * fM ^ 2 + ‖cP‖ ^ 2 * fP ^ 2 ∧
    diracCurrent U = vel0 p₀ * (‖cM‖ ^ 2 * fM ^ 2 - ‖cP‖ ^ 2 * fP ^ 2) +
      2 * (energy0 p₀)⁻¹ *
        (starRingEnd ℂ (cM * phiMinusPacket w p₀ σ t s) *
          (cP * phiPlusPacket w p₀ σ t s)).re ∧
    2 * (U 0 * starRingEnd ℂ (U 1)).re =
      (energy0 p₀)⁻¹ * (‖cM‖ ^ 2 * fM ^ 2 - ‖cP‖ ^ 2 * fP ^ 2) -
        2 * vel0 p₀ *
          (starRingEnd ℂ (cM * phiMinusPacket w p₀ σ t s) *
            (cP * phiPlusPacket w p₀ σ t s)).re := by
  intro U cM cP fM fP
  let zM := cM * phiMinusPacket w p₀ σ t s
  let zP := cP * phiPlusPacket w p₀ σ t s
  have hzM : ‖zM‖ ^ 2 = ‖cM‖ ^ 2 * fM ^ 2 := by
    dsimp only [zM]; rw [norm_mul, mul_pow, show ‖phiMinusPacket w p₀ σ t s‖ ^ 2 = fM ^ 2 from
      norm_phi_packet fM w _]
  have hzP : ‖zP‖ ^ 2 = ‖cP‖ ^ 2 * fP ^ 2 := by
    dsimp only [zP]; rw [norm_mul, mul_pow, show ‖phiPlusPacket w p₀ σ t s‖ ^ 2 = fP ^ 2 from
      norm_phi_packet fP w _]
  have h0 : U 0 = (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * zM +
      (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * zP := by
    dsimp only [U]; rw [spaUComplex_eq_eigen]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    dsimp only [zM, zP]; ring
  have h1 : U 1 = (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * zM -
      (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * zP := by
    dsimp only [U]; rw [spaUComplex_eq_eigen]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    dsimp only [zM, zP]; ring
  obtain ⟨hJ_alg, hK_alg⟩ := eigenSpinor_current_cross (thetaPos 1 p₀) zM zP
  rw [← h0, ← h1, cos_thetaPos_one p₀, sin_thetaPos_one p₀, hzM, hzP] at hJ_alg hK_alg
  exact ⟨diracDensity_spaUComplex aMinus aPlus w p₀ σ t s,
    by rw [diracCurrent_def]; exact hJ_alg, hK_alg⟩

/-- Exact Dirac density, current, and spinor cross-term formulas for `spaUComplex`. -/
lemma spaUComplex_formulas (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    let U := spaUComplex aMinus aPlus w p₀ σ t s
    let cM := eigenAmpMinus aMinus aPlus p₀
    let cP := eigenAmpPlus aMinus aPlus p₀
    let cR := rightPacketAmp aMinus aPlus p₀
    let cL := leftPacketAmp aMinus aPlus p₀
    let fM := gaussianAmp σ (s - vel0 p₀ * t)
    let fP := gaussianAmp σ (s + vel0 p₀ * t)
    let fR := gaussianAmp σ (s - |vel0 p₀| * t)
    let fL := gaussianAmp σ (s + |vel0 p₀| * t)
    diracDensity U = ‖cR‖ ^ 2 * fR ^ 2 + ‖cL‖ ^ 2 * fL ^ 2 ∧
    diracCurrent U = |vel0 p₀| * (‖cR‖ ^ 2 * fR ^ 2 - ‖cL‖ ^ 2 * fL ^ 2) +
      2 * (energy0 p₀)⁻¹ *
        (starRingEnd ℂ (cM * phiMinusPacket w p₀ σ t s) *
          (cP * phiPlusPacket w p₀ σ t s)).re ∧
    2 * (U 0 * starRingEnd ℂ (U 1)).re =
      (energy0 p₀)⁻¹ * (‖cM‖ ^ 2 * fM ^ 2 - ‖cP‖ ^ 2 * fP ^ 2) -
        2 * vel0 p₀ *
          (starRingEnd ℂ (cM * phiMinusPacket w p₀ σ t s) *
            (cP * phiPlusPacket w p₀ σ t s)).re := by
  intro U cM cP cR cL fM fP fR fL
  obtain ⟨_, hJ, hK⟩ := spaUComplex_eigen_formulas aMinus aPlus w p₀ σ t s
  refine ⟨diracDensity_spaUComplex_eq_right_left aMinus aPlus w p₀ σ t s, ?_, hK⟩
  rw [hJ]
  have hswap : vel0 p₀ * (‖cM‖ ^ 2 * fM ^ 2 - ‖cP‖ ^ 2 * fP ^ 2) =
      |vel0 p₀| * (‖cR‖ ^ 2 * fR ^ 2 - ‖cL‖ ^ 2 * fL ^ 2) := by
    dsimp only [cR, cL, fR, fL, fM, fP, cM, cP]
    rw [rightPacketAmp_def', leftPacketAmp_def']
    by_cases hp : 0 < p₀
    · simp only [hp, ↓reduceIte, abs_of_pos (vel0_pos hp)]
    · have hv : |vel0 p₀| = -vel0 p₀ :=
        abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (energy0_pos p₀).le)
      simp only [hp, ↓reduceIte, hv, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  rw [hswap]

/-- Symmetry `spaVelocity w (-p₀) σ t s = spaVelocity w p₀ σ t s` for all parameters. -/
theorem spaVelocity_neg_p0 (w p₀ σ t s : ℝ) :
    spaVelocity w (-p₀) σ t s = spaVelocity w p₀ σ t s := by
  rw [spaVelocity_eq_spaVelocityComplex, spaVelocity_eq_spaVelocityComplex]
  change bohmVelocity (spaUComplex 1 0 w (-p₀) σ t s) = bohmVelocity (spaUComplex 1 0 w p₀ σ t s)
  rw [bohmVelocity_def, bohmVelocity_def, ← diracCurrent_def, ← diracDensity_def,
    ← diracCurrent_def, ← diracDensity_def]
  have hcM (p : ℝ) : eigenAmpMinus 1 0 p = (Real.cos (thetaPos 1 p / 2) : ℂ) := by
    rw [eigenAmpMinus_def']; simp
  have hcP (p : ℝ) : eigenAmpPlus 1 0 p = (Real.sin (thetaPos 1 p / 2) : ℂ) := by
    rw [eigenAmpPlus_def']; simp
  have hth : thetaPos 1 (-p₀) / 2 = Real.pi / 2 - thetaPos 1 p₀ / 2 := by
    rw [thetaPos_one_neg]; ring
  have hcos_neg : Real.cos (thetaPos 1 (-p₀) / 2) = Real.sin (thetaPos 1 p₀ / 2) := by
    rw [hth, Real.cos_pi_div_two_sub]
  have hsin_neg : Real.sin (thetaPos 1 (-p₀) / 2) = Real.cos (thetaPos 1 p₀ / 2) := by
    rw [hth, Real.sin_pi_div_two_sub]
  have hre_pk (p : ℝ) : (starRingEnd ℂ (phiMinusPacket w p σ t s) * phiPlusPacket w p σ t s).re =
      gaussianAmp σ (s - vel0 p * t) * gaussianAmp σ (s + vel0 p * t) *
        Real.cos (2 * w * energy0 p * t) := by
    have hmul : starRingEnd ℂ (phiMinusPacket w p σ t s) * phiPlusPacket w p σ t s =
        ((gaussianAmp σ (s - vel0 p * t) * gaussianAmp σ (s + vel0 p * t) : ℝ) : ℂ) *
          Complex.exp (((2 * w * energy0 p * t : ℝ) : ℂ) * I) := by
      change starRingEnd ℂ ((_ : ℂ) * Complex.exp _) * ((_ : ℂ) * Complex.exp _) = _
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hswap1 (a b : ℝ) (z u : ℂ) : ((a : ℂ) * z * ((b : ℂ) * u)).re = a * b * (z * u).re := by
    rw [show (a : ℂ) * z * ((b : ℂ) * u) = ((a * b : ℝ) : ℂ) * (z * u) by push_cast; ring,
      Complex.re_ofReal_mul]
  have hre_eq : (starRingEnd ℂ (eigenAmpMinus 1 0 (-p₀) * phiMinusPacket w (-p₀) σ t s) *
        (eigenAmpPlus 1 0 (-p₀) * phiPlusPacket w (-p₀) σ t s)).re =
      (starRingEnd ℂ (eigenAmpMinus 1 0 p₀ * phiMinusPacket w p₀ σ t s) *
        (eigenAmpPlus 1 0 p₀ * phiPlusPacket w p₀ σ t s)).re := by
    rw [hcM, hcM, hcP, hcP, hcos_neg, hsin_neg, map_mul, Complex.conj_ofReal, map_mul,
      Complex.conj_ofReal, hswap1, hswap1, hre_pk, hre_pk, vel0_neg, energy0_neg]
    simp only [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have h1 := spaUComplex_eigen_formulas 1 0 w (-p₀) σ t s
  have h2 := spaUComplex_eigen_formulas 1 0 w p₀ σ t s
  have hρ_eq : diracDensity (spaUComplex 1 0 w (-p₀) σ t s) =
      diracDensity (spaUComplex 1 0 w p₀ σ t s) := by
    rw [h1.1, h2.1, hcM, hcM, hcP, hcP, hcos_neg, hsin_neg, vel0_neg]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_mul, sub_neg_eq_add,
      ← sub_eq_add_neg]; ring
  have hJ_eq : diracCurrent (spaUComplex 1 0 w (-p₀) σ t s) =
      diracCurrent (spaUComplex 1 0 w p₀ σ t s) := by
    rw [h1.2.1, h2.2.1, hre_eq, hcM, hcM, hcP, hcP, hcos_neg, hsin_neg, vel0_neg, energy0_neg]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_mul, sub_neg_eq_add,
      ← sub_eq_add_neg]; ring
  rw [hρ_eq, hJ_eq]

private lemma gaussianAmp_ratio_exp {σ v₀ t s : ℝ} (hσ : 0 < σ) :
    gaussianAmp σ (s + v₀ * t) =
      gaussianAmp σ (s - v₀ * t) * Real.exp (-(v₀ * t * s / σ ^ 2)) := by
  rw [gaussianAmp_def, gaussianAmp_def]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2; have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'; field_simp; ring

private lemma gaussianAmp_ratio_exp_rev {σ v₀ t s : ℝ} (hσ : 0 < σ) :
    gaussianAmp σ (s - v₀ * t) =
      gaussianAmp σ (s + v₀ * t) * Real.exp (v₀ * t * s / σ ^ 2) := by
  rw [gaussianAmp_def, gaussianAmp_def]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2; have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'; field_simp; ring

private lemma abs_div_sub_div_le {N D a b η₁ η₂ : ℝ} (hb : b ≠ 0)
    (hN : |N - a| ≤ η₁) (hD : |D - b| ≤ η₂) (hD_small : η₂ ≤ |b| / 2) :
    |b| / 2 ≤ |D| ∧ |N / D - a / b| ≤ 2 * η₁ / |b| + 2 * |a| * η₂ / b ^ 2 := by
  have hD_lb : |b| / 2 ≤ |D| := by linarith [abs_sub_abs_le_abs_sub b D, abs_sub_comm b D ▸ hD]
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hD_pos : 0 < |D| := lt_of_lt_of_le (half_pos hb_pos) hD_lb
  have hD_ne : D ≠ 0 := abs_pos.mp hD_pos
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  refine ⟨hD_lb, ?_⟩
  rw [show N / D - a / b = ((N - a) * b - a * (D - b)) / (D * b) by field_simp [hD_ne, hb]; ring,
    abs_div, abs_mul]
  have hnum : |(N - a) * b - a * (D - b)| ≤ η₁ * |b| + |a| * η₂ :=
    (abs_sub _ _).trans <| by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hN (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hD (abs_nonneg _))
  have hη₁ : 0 ≤ η₁ := (abs_nonneg _).trans hN
  have hη₂ : 0 ≤ η₂ := (abs_nonneg _).trans hD
  have hden : b ^ 2 / 2 ≤ |D| * |b| := by nlinarith [abs_nonneg b, sq_abs b]
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
  rw [← sq_abs b]; field_simp [hb_pos.ne']

private lemma spaUComplex_ratios_rel
    {ρ J K E₀ v₀ d_dom dom minw D r sgn_dom ε_s δ_c η_exp : ℝ}
    (hE : 1 ≤ E₀) (hv : |v₀| ≤ 1) (hD : 0 < D) (hr0 : 0 ≤ r) (hr : r ≤ η_exp)
    (hd0 : 0 < d_dom) (hd_dom : d_dom ≤ dom) (hm0 : 0 ≤ minw) (hdm : dom + minw = 1)
    (hη_lt : η_exp ≤ min (d_dom / (4 * E₀)) 1)
    (hsgn : sgn_dom = 1 ∨ sgn_dom = -1) (hε : |ε_s| ≤ 1) (hδc : |δ_c| ≤ 1)
    (hρ : ρ = dom * D ^ 2 + minw * (r * D) ^ 2)
    (hJ : J = sgn_dom * v₀ * (dom * D ^ 2 - minw * (r * D) ^ 2) + ε_s * r * D ^ 2)
    (hK : K = sgn_dom * E₀⁻¹ * (dom * D ^ 2 - minw * (r * D) ^ 2) + δ_c * r * D ^ 2) :
    0 < ρ ∧
      |ρ / (dom * D ^ 2) - 1| ≤ (1 / d_dom) * η_exp ^ 2 ∧
      |J / (dom * D ^ 2) - sgn_dom * v₀| ≤ (2 / d_dom) * η_exp ∧
      |K / (dom * D ^ 2) - sgn_dom * E₀⁻¹| ≤ (2 / d_dom) * η_exp ∧
      (1 / d_dom) * η_exp ^ 2 ≤ |(1 : ℝ)| / 2 ∧
      (2 / d_dom) * η_exp ≤ |sgn_dom * E₀⁻¹| / 2 := by
  have hE_pos : 0 < E₀ := by linarith only [hE]
  have hd_pos : 0 < dom := hd0.trans_le hd_dom
  have hm1 : minw ≤ 1 := by linarith only [hdm, hd_pos]
  have hD₀ : 0 < dom * D ^ 2 := by positivity
  have hη_nn : 0 ≤ η_exp := hr0.trans hr
  have hη1 : η_exp ≤ 1 := hη_lt.trans (min_le_right _ _)
  have hη_E : η_exp ≤ d_dom / (4 * E₀) := hη_lt.trans (min_le_left _ _)
  have hη_sq : η_exp ^ 2 ≤ η_exp := by nlinarith only [hη_nn, hη1]
  have hm_dom : minw / dom ≤ 1 / d_dom := div_le_div₀ (by positivity) hm1 hd0 hd_dom
  have hinv_dom : 1 / dom ≤ 1 / d_dom := one_div_le_one_div_of_le hd0 hd_dom
  have hsgn_abs : |sgn_dom| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hρ_pos : 0 < ρ := by rw [hρ]; positivity
  have hρ' : |ρ / (dom * D ^ 2) - 1| ≤ (1 / d_dom) * η_exp ^ 2 := by
    rw [hρ, show dom * D ^ 2 + minw * (r * D) ^ 2 = (dom * D ^ 2) * (1 + minw / dom * r ^ 2) by
        field_simp [hd_pos.ne'], mul_div_cancel_left₀ _ hD₀.ne', add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul hm_dom (pow_le_pow_left₀ hr0 hr 2) (by positivity) (by positivity)
  have hpert_le {X c a : ℝ} (hc : |c| ≤ 1) (ha : |a| ≤ 1)
      (hX : X = c * (dom * D ^ 2 - minw * (r * D) ^ 2) + a * r * D ^ 2) :
      |X / (dom * D ^ 2) - c| ≤ (2 / d_dom) * η_exp := by
    rw [hX, show c * (dom * D ^ 2 - minw * (r * D) ^ 2) + a * r * D ^ 2 =
        (dom * D ^ 2) * (c * (1 - minw / dom * r ^ 2) + a / dom * r) by
        field_simp [hd_pos.ne'], mul_div_cancel_left₀ _ hD₀.ne',
      show c * (1 - minw / dom * r ^ 2) + a / dom * r - c =
        -(c * (minw / dom * r ^ 2)) + a / dom * r by ring]
    have h1 : |c * (minw / dom * r ^ 2)| ≤ (1 / d_dom) * η_exp := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg hm0 hd_pos.le) (sq_nonneg r))]
      exact (mul_le_mul hc (mul_le_mul hm_dom ((pow_le_pow_left₀ hr0 hr 2).trans hη_sq)
        (by positivity) (by positivity)) (by positivity) zero_le_one).trans_eq (one_mul _)
    have h2 : |a / dom * r| ≤ (1 / d_dom) * η_exp := by
      rw [abs_mul, abs_div, abs_of_pos hd_pos, abs_of_nonneg hr0]
      exact mul_le_mul ((div_le_div_of_nonneg_right ha hd_pos.le).trans hinv_dom) hr hr0
        (by positivity)
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact (add_le_add h1 h2).trans_eq (by ring))
  have hJ' : |J / (dom * D ^ 2) - sgn_dom * v₀| ≤ (2 / d_dom) * η_exp :=
    hpert_le (by rw [abs_mul, hsgn_abs, one_mul]; exact hv) hε hJ
  have hK' : |K / (dom * D ^ 2) - sgn_dom * E₀⁻¹| ≤ (2 / d_dom) * η_exp :=
    hpert_le (by
      rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (inv_pos.mpr hE_pos)]
      exact inv_le_one_of_one_le₀ hE) hδc hK
  have hdη : (1 / d_dom) * η_exp ≤ 1 / (4 * E₀) :=
    (mul_le_mul_of_nonneg_left hη_E (by positivity)).trans_eq (by field_simp [hd0.ne', hE_pos.ne'])
  have hρ_sm : (1 / d_dom) * η_exp ^ 2 ≤ |(1 : ℝ)| / 2 := by
    have h1 : (1 / d_dom) * η_exp ^ 2 ≤ (1 / d_dom) * η_exp := by gcongr
    have h2 : 1 / (4 * E₀) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith only [hE])
    rw [abs_one]; linarith only [h1, hdη, h2]
  have hK_sm : (2 / d_dom) * η_exp ≤ |sgn_dom * E₀⁻¹| / 2 := by
    rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (inv_pos.mpr hE_pos)]
    have h1 : (2 / d_dom) * η_exp ≤ (2 / d_dom) * (d_dom / (4 * E₀)) := by gcongr
    exact h1.trans_eq (by field_simp [hd0.ne', hE_pos.ne']; ring)
  exact ⟨hρ_pos, hρ', hJ', hK', hρ_sm, hK_sm⟩

private lemma spaUComplex_ratios_core
    {ρ J K E₀ v₀ d_dom dom minw D r sgn_dom ε_s δ_c η_exp : ℝ}
    (hE : 1 ≤ E₀) (hv : |v₀| ≤ 1) (hD : 0 < D) (hr0 : 0 ≤ r) (hr : r ≤ η_exp)
    (hd0 : 0 < d_dom) (hd_dom : d_dom ≤ dom) (hm0 : 0 ≤ minw) (hdm : dom + minw = 1)
    (hη_lt : η_exp ≤ min (d_dom / (4 * E₀)) 1)
    (hsgn : sgn_dom = 1 ∨ sgn_dom = -1) (hε : |ε_s| ≤ 1) (hδc : |δ_c| ≤ 1)
    (hρ : ρ = dom * D ^ 2 + minw * (r * D) ^ 2)
    (hJ : J = sgn_dom * v₀ * (dom * D ^ 2 - minw * (r * D) ^ 2) + ε_s * r * D ^ 2)
    (hK : K = sgn_dom * E₀⁻¹ * (dom * D ^ 2 - minw * (r * D) ^ 2) + δ_c * r * D ^ 2) :
    0 < ρ ∧ ρ / (4 * E₀) ≤ |K| ∧
      |J / ρ - sgn_dom * v₀| ≤ (6 / d_dom) * η_exp ∧
      |J / K - E₀ * v₀| ≤ (8 * E₀ ^ 2 / d_dom) * η_exp ∧
      |ρ / K - sgn_dom * E₀| ≤ (6 * E₀ ^ 2 / d_dom) * η_exp := by
  have hE_pos : 0 < E₀ := by linarith only [hE]
  have hd_pos : 0 < dom := hd0.trans_le hd_dom
  have hD₀ : 0 < dom * D ^ 2 := by positivity
  have hη_nn : 0 ≤ η_exp := hr0.trans hr
  have hη1 : η_exp ≤ 1 := hη_lt.trans (min_le_right _ _)
  have hη_sq : η_exp ^ 2 ≤ η_exp := by nlinarith only [hη_nn, hη1]
  have hsgn_abs : |sgn_dom| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_sq : sgn_dom ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  obtain ⟨hρ_pos, hρ', hJ', hK', hρ_sm, hK_sm⟩ := spaUComplex_ratios_rel hE hv hD hr0 hr hd0 hd_dom
    hm0 hdm hη_lt hsgn hε hδc hρ hJ hK
  obtain ⟨_, hv_div⟩ := abs_div_sub_div_le (by norm_num : (1 : ℝ) ≠ 0) hJ' hρ' hρ_sm
  obtain ⟨hK_lb, hp_div⟩ := abs_div_sub_div_le (mul_ne_zero (by rcases hsgn with rfl | rfl <;>
    norm_num) (inv_ne_zero hE_pos.ne')) hJ' hK' hK_sm
  obtain ⟨_, he_div⟩ := abs_div_sub_div_le (mul_ne_zero (by rcases hsgn with rfl | rfl <;> norm_num)
    (inv_ne_zero hE_pos.ne')) hρ' hK' hK_sm
  have hK_real_lb : ρ / (4 * E₀) ≤ |K| := by
    have hρ_ub : ρ / (dom * D ^ 2) ≤ 3 / 2 := by
      have h1 : (1 / d_dom) * η_exp ^ 2 ≤ 1 / 2 := by simpa using hρ_sm
      have h2 := (abs_sub_le_iff.mp hρ').1
      linarith only [h1, h2]
    have hρ_d : ρ ≤ 3 / 2 * (dom * D ^ 2) := (div_le_iff₀ hD₀).mp hρ_ub
    rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (inv_pos.mpr hE_pos), abs_div, abs_of_pos hD₀,
      le_div_iff₀ hD₀] at hK_lb
    have hdiv : ρ / (4 * E₀) ≤ (3 / 2 * (dom * D ^ 2)) / (4 * E₀) := by gcongr
    have hcmp : (3 / 2 * (dom * D ^ 2)) / (4 * E₀) ≤ E₀⁻¹ / 2 * (dom * D ^ 2) := by
      rw [show (3 / 2 * (dom * D ^ 2)) / (4 * E₀) = (3 / 8) * (E₀⁻¹ * (dom * D ^ 2)) by ring,
        show E₀⁻¹ / 2 * (dom * D ^ 2) = (1 / 2) * (E₀⁻¹ * (dom * D ^ 2)) by ring]
      have hED : 0 < E₀⁻¹ * (dom * D ^ 2) := by positivity
      linarith only [hED]
    exact (hdiv.trans hcmp).trans hK_lb
  have hJ_div : J / ρ = (J / (dom * D ^ 2)) / (ρ / (dom * D ^ 2)) := by field_simp [hD₀.ne']
  have hJK_div : J / K = (J / (dom * D ^ 2)) / (K / (dom * D ^ 2)) := by field_simp [hD₀.ne']
  have hρK_div : ρ / K = (ρ / (dom * D ^ 2)) / (K / (dom * D ^ 2)) := by field_simp [hD₀.ne']
  have hsv_abs : |sgn_dom * v₀| ≤ 1 := by rw [abs_mul, hsgn_abs, one_mul]; exact hv
  have hsv_id : (sgn_dom * v₀) / (sgn_dom * E₀⁻¹) = E₀ * v₀ := by
    rcases hsgn with rfl | rfl <;> field_simp [hE_pos.ne']
  have h1_id : 1 / (sgn_dom * E₀⁻¹) = sgn_dom * E₀ := by
    rcases hsgn with rfl | rfl <;> field_simp [hE_pos.ne']
  have hE_le_sq : E₀ ≤ E₀ ^ 2 := by nlinarith only [hE]
  refine ⟨hρ_pos, hK_real_lb, ?_, ?_, ?_⟩
  · rw [hJ_div]
    rw [div_one, abs_one, div_one, one_pow, div_one] at hv_div
    refine hv_div.trans ?_
    calc 2 * ((2 / d_dom) * η_exp) + 2 * |sgn_dom * v₀| * ((1 / d_dom) * η_exp ^ 2)
        ≤ 2 * ((2 / d_dom) * η_exp) + 2 * 1 * ((1 / d_dom) * η_exp) := by gcongr
      _ = (6 / d_dom) * η_exp := by ring
  · rw [hJK_div, ← hsv_id]
    refine hp_div.trans ?_
    rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (inv_pos.mpr hE_pos), mul_pow, hsgn_sq, one_mul,
      inv_pow, div_inv_eq_mul, div_inv_eq_mul]
    calc 2 * ((2 / d_dom) * η_exp) * E₀ + 2 * |sgn_dom * v₀| * ((2 / d_dom) * η_exp) * E₀ ^ 2
        ≤ 2 * ((2 / d_dom) * η_exp) * E₀ ^ 2 +
          2 * 1 * ((2 / d_dom) * η_exp) * E₀ ^ 2 := by gcongr
      _ = (8 * E₀ ^ 2 / d_dom) * η_exp := by ring
  · rw [hρK_div, ← h1_id]
    refine he_div.trans ?_
    rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (inv_pos.mpr hE_pos), mul_pow, hsgn_sq, one_mul,
      inv_pow, div_inv_eq_mul, div_inv_eq_mul, abs_one, mul_one]
    calc 2 * ((1 / d_dom) * η_exp ^ 2) * E₀ + 2 * ((2 / d_dom) * η_exp) * E₀ ^ 2
        ≤ 2 * ((1 / d_dom) * η_exp) * E₀ ^ 2 + 2 * ((2 / d_dom) * η_exp) * E₀ ^ 2 := by gcongr
      _ = (6 * E₀ ^ 2 / d_dom) * η_exp := by ring

private lemma spaUComplex_ratios_apply {U : Fin 2 → ℂ} {p₀ d_dom dom minw D f_min r sgn_dom
    re_c η_exp : ℝ} (hE1 : 1 ≤ energy0 p₀) (hv : |vel0 p₀| ≤ 1)
    (hD : 0 < D) (hr_pos : 0 < r) (hr : r ≤ η_exp) (hd0 : 0 < d_dom) (hd_dom : d_dom ≤ dom)
    (hm0 : 0 ≤ minw) (hdm : dom + minw = 1) (hη_lt : η_exp ≤ min (d_dom / (4 * energy0 p₀)) 1)
    (hsgn : sgn_dom = 1 ∨ sgn_dom = -1) (hre : 2 * |re_c| ≤ D * f_min)
    (hfmin : f_min = r * D)
    (hρ : diracDensity U = dom * D ^ 2 + minw * (r * D) ^ 2)
    (hJ : diracCurrent U = sgn_dom * vel0 p₀ * (dom * D ^ 2 - minw * (r * D) ^ 2) +
      2 * (energy0 p₀)⁻¹ * re_c)
    (hK : 2 * (U 0 * starRingEnd ℂ (U 1)).re =
      sgn_dom * (energy0 p₀)⁻¹ * (dom * D ^ 2 - minw * (r * D) ^ 2) - 2 * vel0 p₀ * re_c) :
    0 < diracDensity U ∧
    diracDensity U / (4 * energy0 p₀) ≤ |2 * (U 0 * starRingEnd ℂ (U 1)).re| ∧
    |bohmVelocity U - sgn_dom * vel0 p₀| ≤ (6 / d_dom) * η_exp ∧
    |bohmMomentumSpinor 1 U - p₀| ≤ (8 * energy0 p₀ ^ 2 / d_dom) * η_exp ∧
    |bohmEnergySpinor 1 U - sgn_dom * energy0 p₀| ≤ (6 * energy0 p₀ ^ 2 / d_dom) * η_exp := by
  have hE := energy0_pos p₀
  have hden_pos : 0 < r * D ^ 2 := by positivity
  have hfp_eq : D * f_min = r * D ^ 2 := by rw [hfmin]; ring
  let ε_s := 2 * (energy0 p₀)⁻¹ * re_c / (r * D ^ 2)
  let δ_c := -2 * vel0 p₀ * re_c / (r * D ^ 2)
  have hε_bd : |ε_s| ≤ 1 := by
    dsimp only [ε_s]; rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos, ← hfp_eq]
    calc |2 * (energy0 p₀)⁻¹ * re_c| = (energy0 p₀)⁻¹ * (2 * |re_c|) := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (inv_pos.mpr hE)]; ring
      _ ≤ 1 * (D * f_min) := mul_le_mul (inv_le_one_of_one_le₀ hE1) hre (by positivity) zero_le_one
      _ = D * f_min := one_mul _
  have hδc_bd : |δ_c| ≤ 1 := by
    dsimp only [δ_c]; rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos, ← hfp_eq]
    calc |-2 * vel0 p₀ * re_c| = |vel0 p₀| * (2 * |re_c|) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]; ring
      _ ≤ 1 * (D * f_min) := mul_le_mul hv hre (by positivity) zero_le_one
      _ = D * f_min := one_mul _
  have hEv : energy0 p₀ * vel0 p₀ = p₀ := by rw [vel0_eq]; field_simp [hE.ne']
  have hcore := spaUComplex_ratios_core (ρ := diracDensity U) (J := diracCurrent U)
    (K := 2 * (U 0 * starRingEnd ℂ (U 1)).re) hE1 hv hD hr_pos.le hr hd0 hd_dom hm0 hdm hη_lt
    hsgn hε_bd hδc_bd hρ (by rw [hJ]; dsimp [ε_s]; field_simp [hden_pos.ne'])
    (by rw [hK]; dsimp [δ_c]; field_simp [hden_pos.ne']; ring)
  rw [show bohmVelocity U = diracCurrent U / diracDensity U from rfl,
    show bohmMomentumSpinor 1 U = diracCurrent U / (2 * (U 0 * starRingEnd ℂ (U 1)).re) from
      by rw [bohmMomentumSpinor_def', one_mul],
    show bohmEnergySpinor 1 U = diracDensity U / (2 * (U 0 * starRingEnd ℂ (U 1)).re) from
      by rw [bohmEnergySpinor_def', one_mul]]
  rw [hEv] at hcore
  exact hcore

private lemma spaUComplex_asymp_ratios {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {p₀ σ : ℝ} (hp₀ : p₀ ≠ 0)
    (hcM : eigenAmpMinus aMinus aPlus p₀ ≠ 0) (hcP : eigenAmpPlus aMinus aPlus p₀ ≠ 0)
    (hσ : 0 < σ) {η_exp : ℝ}
    (hη_lt : η_exp ≤ min (min (‖rightPacketAmp aMinus aPlus p₀‖ ^ 2)
      (‖leftPacketAmp aMinus aPlus p₀‖ ^ 2) / (4 * energy0 p₀)) 1)
    (w t s : ℝ) (hexp : Real.exp (-(|vel0 p₀| * t * |s| / σ ^ 2)) ≤ η_exp) (hs : s ≠ 0) :
    let U := spaUComplex aMinus aPlus w p₀ σ t s
    let d_dom := min (‖rightPacketAmp aMinus aPlus p₀‖ ^ 2) (‖leftPacketAmp aMinus aPlus p₀‖ ^ 2)
    let sgn_s := if 0 < s then (1 : ℝ) else (-1 : ℝ)
    let E_sgn := if 0 < p₀ * s then (1 : ℝ) else (-1 : ℝ)
    0 < diracDensity U ∧
    diracDensity U / (4 * energy0 p₀) ≤ |2 * (U 0 * starRingEnd ℂ (U 1)).re| ∧
    |bohmVelocity U - sgn_s * (|vel0 p₀|)| ≤ (6 / d_dom) * η_exp ∧
    |bohmMomentumSpinor 1 U - p₀| ≤ (8 * energy0 p₀ ^ 2 / d_dom) * η_exp ∧
    |bohmEnergySpinor 1 U - E_sgn * energy0 p₀| ≤ (6 * energy0 p₀ ^ 2 / d_dom) * η_exp := by
  intro U d_dom sgn_s E_sgn
  have hE := energy0_pos p₀; have hE1 := one_le_energy0 p₀
  have hv_le := (abs_vel0_lt_one p₀).le
  let cM := eigenAmpMinus aMinus aPlus p₀
  let cP := eigenAmpPlus aMinus aPlus p₀
  have hc_sum : ‖cM‖ ^ 2 + ‖cP‖ ^ 2 = 1 := (norm_sq_eigenAmp_add aMinus aPlus p₀).trans hnorm
  have hd_eq : d_dom = min (‖cM‖ ^ 2) (‖cP‖ ^ 2) := by
    dsimp only [d_dom]; rw [rightPacketAmp_def', leftPacketAmp_def']
    by_cases hp : 0 < p₀
    · simp only [hp, ↓reduceIte]; rfl
    · simp only [hp, ↓reduceIte, min_comm]; rfl
  have hd0 : 0 < d_dom := by
    rw [hd_eq]; exact lt_min (sq_pos_of_pos (norm_pos_iff.mpr hcM))
      (sq_pos_of_pos (norm_pos_iff.mpr hcP))
  obtain ⟨hρ_eq, hJ_eq, hK_eq⟩ := spaUComplex_eigen_formulas aMinus aPlus w p₀ σ t s
  let fM := gaussianAmp σ (s - vel0 p₀ * t); let fP := gaussianAmp σ (s + vel0 p₀ * t)
  let re_c := (starRingEnd ℂ (cM * phiMinusPacket w p₀ σ t s) *
    (cP * phiPlusPacket w p₀ σ t s)).re
  change diracDensity U = ‖cM‖ ^ 2 * fM ^ 2 + ‖cP‖ ^ 2 * fP ^ 2 at hρ_eq
  change diracCurrent U = vel0 p₀ * (‖cM‖ ^ 2 * fM ^ 2 - ‖cP‖ ^ 2 * fP ^ 2) +
    2 * (energy0 p₀)⁻¹ * re_c at hJ_eq
  change 2 * (U 0 * starRingEnd ℂ (U 1)).re =
    (energy0 p₀)⁻¹ * (‖cM‖ ^ 2 * fM ^ 2 - ‖cP‖ ^ 2 * fP ^ 2) - 2 * vel0 p₀ * re_c at hK_eq
  have hfM_pos : 0 < fM := gaussianAmp_pos hσ _; have hfP_pos : 0 < fP := gaussianAmp_pos hσ _
  have hre_bd : 2 * |re_c| ≤ fM * fP := by
    have hn1 : ‖phiMinusPacket w p₀ σ t s‖ = fM :=
      (sq_eq_sq₀ (norm_nonneg _) hfM_pos.le).mp (norm_phi_packet fM w _)
    have hn2 : ‖phiPlusPacket w p₀ σ t s‖ = fP :=
      (sq_eq_sq₀ (norm_nonneg _) hfP_pos.le).mp (norm_phi_packet fP w _)
    have hle : |re_c| ≤ ‖cM‖ * ‖cP‖ * (fM * fP) := (Complex.abs_re_le_norm _).trans_eq <| by
      rw [norm_mul, RCLike.norm_conj, norm_mul, norm_mul, hn1, hn2]; ring
    have hcs : 2 * (‖cM‖ * ‖cP‖) ≤ 1 := by
      nlinarith only [sq_nonneg (‖cM‖ - ‖cP‖), hc_sum]
    calc 2 * |re_c| ≤ 2 * (‖cM‖ * ‖cP‖ * (fM * fP)) := by gcongr
      _ = (2 * (‖cM‖ * ‖cP‖)) * (fM * fP) := by ring
      _ ≤ 1 * (fM * fP) := mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = fM * fP := one_mul _
  rcases lt_or_gt_of_ne (mul_ne_zero hp₀ hs) with hps_neg | hps_pos
  · have hprod_eq : vel0 p₀ * t * s = -(|vel0 p₀| * t * |s|) := by
      rw [vel0_eq, abs_div, abs_of_pos hE,
        show p₀ / energy0 p₀ * t * s = (p₀ * s) * (t / energy0 p₀) by ring,
        show |p₀| / energy0 p₀ * t * |s| = (|p₀| * |s|) * (t / energy0 p₀) by ring,
        ← abs_mul, abs_of_nonpos hps_neg.le]; ring
    let r := Real.exp (vel0 p₀ * t * s / σ ^ 2)
    have hr_le : r ≤ η_exp := by dsimp [r]; rw [hprod_eq, neg_div]; exact hexp
    have hfM_eq : fM = r * fP := by dsimp [fM, fP, r]; rw [gaussianAmp_ratio_exp_rev hσ, mul_comm]
    have hcore := spaUComplex_ratios_apply (U := U) (p₀ := p₀) (d_dom := d_dom)
      (dom := ‖cP‖ ^ 2) (minw := ‖cM‖ ^ 2) (D := fP) (f_min := fM) (r := r) (sgn_dom := -1)
      (re_c := re_c) (η_exp := η_exp) hE1 hv_le hfP_pos (Real.exp_pos _) hr_le hd0
      (hd_eq ▸ min_le_right _ _) (sq_nonneg _) (by rw [add_comm]; exact hc_sum) hη_lt (Or.inr rfl)
      (by rw [mul_comm fP fM]; exact hre_bd) hfM_eq (by rw [hρ_eq, hfM_eq]; ring)
      (by rw [hJ_eq, hfM_eq]; ring) (by rw [hK_eq, hfM_eq]; ring)
    have hvel_sgn : sgn_s * (|vel0 p₀|) = (-1) * vel0 p₀ := by
      dsimp [sgn_s]; rw [vel0_eq, abs_div, abs_of_pos hE]
      split_ifs with hs_pos
      · have hp_neg : p₀ < 0 := (mul_neg_iff.mp hps_neg).elim
          (fun h ↦ False.elim (hs_pos.not_gt h.2)) (fun h ↦ h.1)
        rw [abs_of_neg hp_neg]; ring
      · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs
        have hp_pos : 0 < p₀ := (mul_neg_iff.mp hps_neg).elim
          (fun h ↦ h.1) (fun h ↦ False.elim (hs_neg.not_gt h.2))
        rw [abs_of_pos hp_pos]
    have he_sgn : E_sgn * energy0 p₀ = (-1) * energy0 p₀ := by
      dsimp [E_sgn]; split_ifs with hp
      · exact False.elim (hps_neg.not_gt hp)
      · rfl
    rwa [← hvel_sgn, ← he_sgn] at hcore
  · have hprod_eq : vel0 p₀ * t * s = |vel0 p₀| * t * |s| := by
      rw [vel0_eq, abs_div, abs_of_pos hE,
        show p₀ / energy0 p₀ * t * s = (p₀ * s) * (t / energy0 p₀) by ring,
        show |p₀| / energy0 p₀ * t * |s| = (|p₀| * |s|) * (t / energy0 p₀) by ring,
        ← abs_mul, abs_of_nonneg hps_pos.le]
    let r := Real.exp (-(vel0 p₀ * t * s / σ ^ 2))
    have hr_le : r ≤ η_exp := by dsimp [r]; rw [hprod_eq]; exact hexp
    have hfP_eq : fP = r * fM := by dsimp [fM, fP, r]; rw [gaussianAmp_ratio_exp hσ, mul_comm]
    have hcore := spaUComplex_ratios_apply (U := U) (p₀ := p₀) (d_dom := d_dom)
      (dom := ‖cM‖ ^ 2) (minw := ‖cP‖ ^ 2) (D := fM) (f_min := fP) (r := r) (sgn_dom := 1)
      (re_c := re_c) (η_exp := η_exp) hE1 hv_le hfM_pos (Real.exp_pos _) hr_le hd0
      (hd_eq ▸ min_le_left _ _) (sq_nonneg _) hc_sum hη_lt (Or.inl rfl) hre_bd hfP_eq
      (by rw [hρ_eq, hfP_eq]) (by rw [hJ_eq, hfP_eq]; ring) (by rw [hK_eq, hfP_eq]; ring)
    have hvel_sgn : sgn_s * (|vel0 p₀|) = 1 * vel0 p₀ := by
      dsimp [sgn_s]; rw [vel0_eq, abs_div, abs_of_pos hE]
      split_ifs with hs_pos
      · have hp_pos : 0 < p₀ := (mul_pos_iff.mp hps_pos).elim
          (fun h ↦ h.1) (fun h ↦ False.elim (hs_pos.not_gt h.2))
        rw [abs_of_pos hp_pos]
      · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs
        have hp_neg : p₀ < 0 := (mul_pos_iff.mp hps_pos).elim
          (fun h ↦ False.elim (hs_neg.not_gt h.2)) (fun h ↦ h.1)
        rw [abs_of_neg hp_neg]; ring
    have he_sgn : E_sgn * energy0 p₀ = 1 * energy0 p₀ := by
      dsimp [E_sgn]; split_ifs with hp
      · rfl
      · exact False.elim (hp hps_pos)
    rwa [← hvel_sgn, ← he_sgn] at hcore

private lemma spinor_ratios_close_of_perturbation {U V : Fin 2 → ℂ} {ε δ C d_min : ℝ}
    (hε : 0 ≤ ε) (hC : 0 < C) (hεC : ε ≤ C) (hV0 : ‖V 0‖ ≤ ε) (hV1 : ‖V 1‖ ≤ ε)
    (hU_lb : δ ≤ diracDensity U) (hU_ub : diracDensity U ≤ 2 * C ^ 2)
    (hK_lb : d_min ≤ |2 * (U 0 * starRingEnd ℂ (U 1)).re|) (hd_pos : 0 < d_min)
    (hsmall_ρ : 4 * C * ε < δ) (hsmall_K : 6 * C * ε ≤ d_min / 2) :
    0 < diracDensity (U + V) ∧
    |bohmVelocity (U + V) - bohmVelocity U| ≤ 2 * (ε + 2 * C) * ε / (δ - 4 * C * ε) ∧
    |bohmMomentumSpinor 1 (U + V) - bohmMomentumSpinor 1 U| ≤
      20 * C * ε / d_min + 24 * C ^ 3 * ε / d_min ^ 2 ∧
    |bohmEnergySpinor 1 (U + V) - bohmEnergySpinor 1 U| ≤
      20 * C * ε / d_min + 24 * C ^ 3 * ε / d_min ^ 2 := by
  obtain ⟨hρ_pos, hv_err⟩ := bohmVelocity_sub_le hε hC hV0 hV1 hU_lb hU_ub hsmall_ρ
  have hU_norms : ‖U 0‖ ≤ 2 * C ∧ ‖U 1‖ ≤ 2 * C ∧ ‖U 0‖ + ‖U 1‖ ≤ 2 * C := by
    have hsum : ‖U 0‖ + ‖U 1‖ ≤ 2 * C := le_of_sq_le_sq
      (by nlinarith [sq_nonneg (‖U 0‖ - ‖U 1‖), diracDensity_def U ▸ hU_ub]) (by positivity)
    exact ⟨by linarith [norm_nonneg (U 1)], by linarith [norm_nonneg (U 0)], hsum⟩
  have hsq_diff (i : Fin 2) : |‖(U + V) i‖ ^ 2 - ‖U i‖ ^ 2| ≤ 5 * C * ε := by
    have hi : ‖V i‖ ≤ ε := by fin_cases i <;> assumption
    have h1 : |‖U i + V i‖ - ‖U i‖| ≤ ε :=
      (abs_norm_sub_norm_le (U i + V i) (U i)).trans (by simpa using hi)
    have h2 : ‖U i + V i‖ + ‖U i‖ ≤ 2 * ‖U i‖ + ε := by linarith [norm_add_le (U i) (V i)]
    change |‖U i + V i‖ ^ 2 - ‖U i‖ ^ 2| ≤ 5 * C * ε
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hUi : ‖U i‖ ≤ 2 * C := by fin_cases i <;> [exact hU_norms.1; exact hU_norms.2.1]
    exact (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans (by nlinarith)
  have hρ_diff : |diracDensity (U + V) - diracDensity U| ≤ 10 * C * ε := by
    rw [diracDensity_def, diracDensity_def]
    rw [show (‖(U + V) 0‖ ^ 2 + ‖(U + V) 1‖ ^ 2) - (‖U 0‖ ^ 2 + ‖U 1‖ ^ 2) =
      (‖(U + V) 0‖ ^ 2 - ‖U 0‖ ^ 2) + (‖(U + V) 1‖ ^ 2 - ‖U 1‖ ^ 2) by ring]
    exact (abs_add_le _ _).trans (by linarith [hsq_diff 0, hsq_diff 1])
  have hJ_diff : |diracCurrent (U + V) - diracCurrent U| ≤ 10 * C * ε := by
    rw [diracCurrent_def, diracCurrent_def]
    rw [show (‖(U + V) 0‖ ^ 2 - ‖(U + V) 1‖ ^ 2) - (‖U 0‖ ^ 2 - ‖U 1‖ ^ 2) =
      (‖(U + V) 0‖ ^ 2 - ‖U 0‖ ^ 2) - (‖(U + V) 1‖ ^ 2 - ‖U 1‖ ^ 2) by ring]
    exact (abs_sub _ _).trans (by linarith [hsq_diff 0, hsq_diff 1])
  have hK_diff : |2 * ((U + V) 0 * starRingEnd ℂ ((U + V) 1)).re -
      2 * (U 0 * starRingEnd ℂ (U 1)).re| ≤ 6 * C * ε := by
    have hdiff : (U 0 + V 0) * starRingEnd ℂ (U 1 + V 1) - U 0 * starRingEnd ℂ (U 1) =
        (U 0 * starRingEnd ℂ (V 1) + V 0 * starRingEnd ℂ (U 1)) + V 0 * starRingEnd ℂ (V 1) := by
      simp only [map_add]; ring
    have hnrm1 : ‖U 0 * starRingEnd ℂ (V 1) + V 0 * starRingEnd ℂ (U 1)‖ ≤ 2 * C * ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      nlinarith [norm_nonneg (U 0), norm_nonneg (U 1)]
    have hnrm2 : ‖V 0 * starRingEnd ℂ (V 1)‖ ≤ C * ε := by
      rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg (V 0), norm_nonneg (V 1)]
    have hnrm : ‖(U 0 + V 0) * starRingEnd ℂ (U 1 + V 1) - U 0 * starRingEnd ℂ (U 1)‖ ≤
        3 * C * ε := by rw [hdiff]; exact (norm_add_le _ _).trans (by linarith)
    rw [show 2 * ((U + V) 0 * starRingEnd ℂ ((U + V) 1)).re -
        2 * (U 0 * starRingEnd ℂ (U 1)).re =
        2 * ((U 0 + V 0) * starRingEnd ℂ (U 1 + V 1) - U 0 * starRingEnd ℂ (U 1)).re by
        simp only [Pi.add_apply, Complex.sub_re]; ring, abs_mul, abs_of_pos zero_lt_two]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hnrm) zero_le_two).trans_eq
      (by ring)
  let KU := 2 * (U 0 * starRingEnd ℂ (U 1)).re
  have hKU_ne : KU ≠ 0 := abs_pos.mp (lt_of_lt_of_le hd_pos hK_lb)
  have hK_sm' : 6 * C * ε ≤ |KU| / 2 := hsmall_K.trans (by linarith)
  obtain ⟨_, hp_err⟩ := abs_div_sub_div_le hKU_ne hJ_diff hK_diff hK_sm'
  obtain ⟨_, he_err⟩ := abs_div_sub_div_le hKU_ne hρ_diff hK_diff hK_sm'
  have hJU_ub : |diracCurrent U| ≤ 2 * C ^ 2 :=
    (abs_diracCurrent_le_diracDensity U).trans hU_ub
  have hρU_ub : |diracDensity U| ≤ 2 * C ^ 2 :=
    (abs_of_nonneg (diracDensity_nonneg U)).symm ▸ hU_ub
  have hdiv_step (a : ℝ) (ha : |a| ≤ 2 * C ^ 2) :
      2 * (10 * C * ε) / |KU| + 2 * |a| * (6 * C * ε) / KU ^ 2 ≤
        20 * C * ε / d_min + 24 * C ^ 3 * ε / d_min ^ 2 := by
    have hsq : d_min ^ 2 ≤ KU ^ 2 := by
      rw [← sq_abs KU]; exact pow_le_pow_left₀ hd_pos.le hK_lb 2
    have h1 : 2 * (10 * C * ε) / |KU| ≤ 20 * C * ε / d_min := by
      calc 2 * (10 * C * ε) / |KU| = 20 * C * ε / |KU| := by ring
        _ ≤ 20 * C * ε / d_min := div_le_div_of_nonneg_left (by positivity) hd_pos hK_lb
    have hm : 2 * |a| * (6 * C * ε) ≤ 24 * C ^ 3 * ε :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha zero_le_two)
        (by positivity)).trans_eq (by ring)
    have h2 : 2 * |a| * (6 * C * ε) / KU ^ 2 ≤ 24 * C ^ 3 * ε / d_min ^ 2 :=
      div_le_div₀ (by positivity) hm (sq_pos_of_pos hd_pos) hsq
    exact add_le_add h1 h2
  rw [bohmMomentumSpinor_def', bohmMomentumSpinor_def', one_mul, one_mul,
    bohmEnergySpinor_def', bohmEnergySpinor_def', one_mul, one_mul]
  exact ⟨hρ_pos, hv_err, hp_err.trans (hdiv_step _ hJU_ub), he_err.trans (hdiv_step _ hρU_ub)⟩

/-! ### 3. Density Bounds, Equivariant Initial Bracket, and §3.3 Barrier Theorem -/

private lemma gaussianAmp_le_C {σ : ℝ} (_hσ : 0 < σ) (x : ℝ) :
    gaussianAmp σ x ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) :=
  gaussianAmp_def σ x ▸ mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)))

/-- Global uniform density upper bound for `spaUComplex` when `‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1`.
-/
lemma diracDensity_spaUComplex_le {aMinus aPlus : ℂ} (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ) (w p₀ t s : ℝ) :
    diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 2) := by
  rw [diracDensity_spaUComplex_eq_right_left]
  let Cσ := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)
  have hCsq : Cσ ^ 2 = (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 2) := by
    dsimp [Cσ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hR : gaussianAmp σ (s - |vel0 p₀| * t) ^ 2 ≤ Cσ ^ 2 :=
    pow_le_pow_left₀ (gaussianAmp_pos hσ _).le (gaussianAmp_le_C hσ _) 2
  have hL : gaussianAmp σ (s + |vel0 p₀| * t) ^ 2 ≤ Cσ ^ 2 :=
    pow_le_pow_left₀ (gaussianAmp_pos hσ _).le (gaussianAmp_le_C hσ _) 2
  have hrl : ‖rightPacketAmp aMinus aPlus p₀‖ ^ 2 + ‖leftPacketAmp aMinus aPlus p₀‖ ^ 2 = 1 :=
    (norm_sq_packetAmp_add aMinus aPlus p₀).trans hnorm
  rw [← hCsq]
  calc ‖rightPacketAmp aMinus aPlus p₀‖ ^ 2 * gaussianAmp σ (s - |vel0 p₀| * t) ^ 2 +
        ‖leftPacketAmp aMinus aPlus p₀‖ ^ 2 * gaussianAmp σ (s + |vel0 p₀| * t) ^ 2
      ≤ ‖rightPacketAmp aMinus aPlus p₀‖ ^ 2 * Cσ ^ 2 +
        ‖leftPacketAmp aMinus aPlus p₀‖ ^ 2 * Cσ ^ 2 := by gcongr
    _ = Cσ ^ 2 := by rw [← add_mul, hrl, one_mul]

/-- Global uniform density upper bound for `spaUMixed ϑ` for arbitrary `ϑ : ℝ`. -/
lemma diracDensity_spaUMixed_le (ϑ : ℝ) {σ : ℝ} (hσ : 0 < σ) (w p₀ t s : ℝ) :
    diracDensity (spaUMixed ϑ w p₀ σ t s) ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 2) := by
  rw [spaUMixed_eq_spaUComplex]
  exact diracDensity_spaUComplex_le (cos_sin_unit_norm ϑ) hσ w p₀ t s

private lemma abs_diracDensity_sub_le {U V : Fin 2 → ℂ} {C ε : ℝ} (hC : 0 < C) (hε0 : 0 ≤ ε)
    (hεC : ε ≤ C) (hU : diracDensity U ≤ C ^ 2) (hV0 : ‖V 0‖ ≤ ε) (hV1 : ‖V 1‖ ≤ ε) :
    |diracDensity (U + V) - diracDensity U| ≤ 6 * C * ε := by
  have hUi (i : Fin 2) : ‖U i‖ ≤ C := by
    refine le_of_sq_le_sq ?_ hC.le
    rw [diracDensity_def] at hU
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg ‖U 0‖, sq_nonneg ‖U 1‖]
  have hsq (i : Fin 2) : |‖(U + V) i‖ ^ 2 - ‖U i‖ ^ 2| ≤ 3 * C * ε := by
    have hi : ‖V i‖ ≤ ε := by fin_cases i <;> assumption
    have h1 : |‖U i + V i‖ - ‖U i‖| ≤ ε :=
      (abs_norm_sub_norm_le (U i + V i) (U i)).trans (by simpa using hi)
    have h2 : ‖U i + V i‖ + ‖U i‖ ≤ 2 * C + ε := by
      have := hUi i; linarith [norm_add_le (U i) (V i)]
    change |‖U i + V i‖ ^ 2 - ‖U i‖ ^ 2| ≤ 3 * C * ε
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans (by nlinarith)
  rw [diracDensity_def, diracDensity_def,
    show (‖(U + V) 0‖ ^ 2 + ‖(U + V) 1‖ ^ 2) - (‖U 0‖ ^ 2 + ‖U 1‖ ^ 2) =
      (‖(U + V) 0‖ ^ 2 - ‖U 0‖ ^ 2) + (‖(U + V) 1‖ ^ 2 - ‖U 1‖ ^ 2) by ring]
  exact (abs_add_le _ _).trans (by linarith [hsq 0, hsq 1])

private lemma diracDensity_spaUComplex_packet_mass_ge (aMinus aPlus : ℂ) (p₀ : ℝ) {σ K : ℝ}
    (hσ : 0 < σ) (_hK : 0 ≤ K)
    (hK_mass : 1 / 2 ≤ ∫ x in (-K * σ)..(K * σ), gaussianAmp σ x ^ 2) (w T : ℝ) :
    let c_min := min (‖rightPacketAmp aMinus aPlus p₀‖ ^ 2) (‖leftPacketAmp aMinus aPlus p₀‖ ^ 2)
    c_min / 2 ≤ ∫ s in (|vel0 p₀| * T - K * σ)..(|vel0 p₀| * T + K * σ),
      diracDensity (spaUComplex aMinus aPlus w p₀ σ T s) ∧
    c_min / 2 ≤ ∫ s in (-|vel0 p₀| * T - K * σ)..(-|vel0 p₀| * T + K * σ),
      diracDensity (spaUComplex aMinus aPlus w p₀ σ T s) := by
  intro c_min
  have hc_nn : 0 ≤ c_min := le_min (sq_nonneg _) (sq_nonneg _)
  have hc_cont (c : ℝ) : Continuous (fun s ↦ c_min * gaussianAmp σ (s - c) ^ 2) :=
    continuous_const.mul
      (((continuous_gaussianAmp' σ).comp (continuous_id.sub continuous_const)).pow 2)
  have hU_cont : Continuous (fun s ↦ diracDensity (spaUComplex aMinus aPlus w p₀ σ T s)) := by
    simp_rw [diracDensity_spaUComplex_eq_right_left]
    exact (continuous_const.mul (((continuous_gaussianAmp' σ).comp
      (continuous_id.sub continuous_const)).pow 2)).add (continuous_const.mul
        (((continuous_gaussianAmp' σ).comp (continuous_id.add continuous_const)).pow 2))
  have hstep (c : ℝ) (hc_pt : ∀ s, c_min * gaussianAmp σ (s - c) ^ 2 ≤
      diracDensity (spaUComplex aMinus aPlus w p₀ σ T s)) :
      c_min / 2 ≤ ∫ s in (c - K * σ)..(c + K * σ),
        diracDensity (spaUComplex aMinus aPlus w p₀ σ T s) := by
    have hint : (∫ s in (c - K * σ)..(c + K * σ), c_min * gaussianAmp σ (s - c) ^ 2) ≤
        ∫ s in (c - K * σ)..(c + K * σ), diracDensity (spaUComplex aMinus aPlus w p₀ σ T s) :=
      intervalIntegral.integral_mono_on (by nlinarith : c - K * σ ≤ c + K * σ)
        ((hc_cont c).intervalIntegrable _ _) (hU_cont.intervalIntegrable _ _) fun s _ ↦ hc_pt s
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u ↦ gaussianAmp σ u ^ 2) c,
      show c - K * σ - c = -K * σ by ring, show c + K * σ - c = K * σ by ring] at hint
    exact (by linarith [mul_le_mul_of_nonneg_left hK_mass hc_nn] :
      c_min / 2 ≤ c_min * ∫ u in (-K * σ)..(K * σ), gaussianAmp σ u ^ 2).trans hint
  refine ⟨hstep (|vel0 p₀| * T) fun s ↦ ?_, hstep (-|vel0 p₀| * T) fun s ↦ ?_⟩
  · rw [diracDensity_spaUComplex_eq_right_left]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (by positivity)
  · rw [diracDensity_spaUComplex_eq_right_left, neg_mul, sub_neg_eq_add]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

private lemma continuous_diracDensity_bessel_complex (aMinus aPlus : ℂ) (w p₀ σ t : ℝ) :
    Continuous (fun s ↦
      diracDensity (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t s)) := by
  have hsm := contDiff_diracBesselSmooth_psiComplexInit aMinus aPlus w p₀ σ
  simp_rw [diracDensity_def]
  exact (((contDiff_pi.mp hsm 0).continuous.comp (continuous_const.prodMk continuous_id)).norm.pow
    2).add (((contDiff_pi.mp hsm 1).continuous.comp
      (continuous_const.prodMk continuous_id)).norm.pow 2)

/-- Pointwise Dirac density perturbation bound between `diracBesselSmooth` and `spaUComplex`. -/
lemma abs_diracDensity_psiComplexInit_sub_spaUComplex_le {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {σ : ℝ} (hσ : 0 < σ)
    {w : ℝ} (p₀ : ℝ) {T ε_rem : ℝ} (hw : 0 < w) (hT : 0 ≤ T)
    (hε_rem : Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ))) / w ≤ ε_rem)
    (hεC : ε_rem ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)) (s : ℝ) :
    let Cσ := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)
    |diracDensity (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) T s) -
      diracDensity (spaUComplex aMinus aPlus w p₀ σ T s)| ≤ 6 * Cσ * ε_rem := by
  intro Cσ
  have hC : 0 < Cσ := by dsimp [Cσ]; positivity
  have hε0 : 0 ≤ ε_rem := le_trans (by positivity) hε_rem
  have hU_ub : diracDensity (spaUComplex aMinus aPlus w p₀ σ T s) ≤ Cσ ^ 2 := by
    have h1 := diracDensity_spaUComplex_le hnorm hσ w p₀ T s
    have hCeq : Cσ ^ 2 = (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 2) := by
      dsimp [Cσ]; rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num
    exact hCeq ▸ h1
  let U := spaUComplex aMinus aPlus w p₀ σ T s
  let V := diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) T s - U
  have hV (i : Fin 2) : ‖V i‖ ≤ ε_rem := by
    dsimp [V, U]
    rw [← diracBesselSol_eq_diracBesselSmooth w _ hT s]
    exact (norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le_sqrt_two
      hnorm hw p₀ hσ hT s i).trans hε_rem
  simpa [V, U, add_sub_cancel] using abs_diracDensity_sub_le hC hε0 hεC hU_ub (hV 0) (hV 1)

/-- Pointwise Dirac density perturbation bound between `diracBesselSmooth` and `spaUMixed`. -/
lemma abs_diracDensity_psiMixedInit_sub_spaUMixed_le (ϑ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {w : ℝ} (p₀ : ℝ) {T ε_rem : ℝ} (hw : 0 < w) (hT : 0 ≤ T)
    (hε_rem : Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ))) / w ≤ ε_rem)
    (hεC : ε_rem ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)) (s : ℝ) :
    let Cσ := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)
    |diracDensity (diracBesselSmooth w (psiMixedInit ϑ w p₀ σ) T s) -
      diracDensity (spaUMixed ϑ w p₀ σ T s)| ≤ 6 * Cσ * ε_rem := by
  simpa only [psiMixedInit_eq_psiComplexInit, spaUMixed_eq_spaUComplex] using
    abs_diracDensity_psiComplexInit_sub_spaUComplex_le (cos_sin_unit_norm ϑ) hσ p₀ hw hT hε_rem
      hεC s

/-- Continuity of `diracDensity (ψ t s)` integration over nested intervals. -/
lemma integral_diracDensity_interval_mono {f : ℝ → ℝ} (hf_c : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) {a a' b' b : ℝ} (ha : a ≤ a') (_hab : a' ≤ b') (hb : b' ≤ b) :
    (∫ x in a'..b', f x) ≤ ∫ x in a..b, f x := by
  have hi (u v : ℝ) : IntervalIntegrable f volume u v := hf_c.intervalIntegrable u v
  have h1 : 0 ≤ ∫ x in a..a', f x := intervalIntegral.integral_nonneg ha fun x _ ↦ hf_nn x
  have h2 : 0 ≤ ∫ x in b'..b, f x := intervalIntegral.integral_nonneg hb fun x _ ↦ hf_nn x
  have heq : (∫ x in a..a', f x) + (∫ x in a'..b', f x) + (∫ x in b'..b, f x) =
      ∫ x in a..b, f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi a a') (hi a' b'),
      intervalIntegral.integral_add_adjacent_intervals (hi a b') (hi b' b)]
  linarith

/-- Equivariant initial-position bracket `-A * σ < qm 0 < qp 0 < A * σ` and measure preservation
for Bohmian trajectories of `psiComplexInit aMinus aPlus` terminating at `(Qm, Qp)` between the
two separated wave packets. -/
lemma bohm_initial_bracket_of_mass_bound_complex {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {p₀ σ w T T_end A K ε₁ Qm Qp M ε_rem : ℝ}
    (_hp₀ : p₀ ≠ 0) (hσ : 0 < σ) (hw : 0 < w)
    (hT : 0 ≤ T) (hT_end : T ≤ T_end) (hA : 0 ≤ A) (hK : 0 < K)
    (hK_mass : 1 / 2 ≤ ∫ x in (-K * σ)..(K * σ), gaussianAmp σ x ^ 2)
    (hε₁ : 0 < ε₁)
    (hε₁_c : ε₁ ≤ min (‖rightPacketAmp aMinus aPlus p₀‖ ^ 2) (‖leftPacketAmp aMinus aPlus p₀‖ ^ 2))
    (htail : Real.sqrt 2 * Real.exp (-A ^ 2 / 4) < ε₁ / 4)
    (hQ_lt : Qm < Qp) (hQ_right : Qp ≤ |vel0 p₀| * T - K * σ)
    (hQ_left : -|vel0 p₀| * T + K * σ ≤ Qm)
    (hM_Q : |Qm| + T_end ≤ M ∧ |Qp| + T_end ≤ M)
    (hM_R : A * σ + |vel0 p₀| * T + K * σ + T + 1 + T_end ≤ M)
    (hpos : ∀ t ∈ Icc 0 T_end, ∀ s ∈ Icc (-M) M,
      0 < diracDensity (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t s))
    (hε_rem : Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ))) / w ≤ ε_rem)
    (hεC : ε_rem ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4))
    (hrem_mass : 6 * (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) * ε_rem * (2 * K * σ) ≤
      min (‖rightPacketAmp aMinus aPlus p₀‖ ^ 2) (‖leftPacketAmp aMinus aPlus p₀‖ ^ 2) / 4) :
    let ψ := diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ);
    let qm := bohmTrajectory ψ M T_end T Qm;
    let qp := bohmTrajectory ψ M T_end T Qp;
    (-A * σ < qm 0) ∧ qm 0 < qp 0 ∧ qp 0 < A * σ ∧
      quantumEquilibriumMeasure (psiComplexInit aMinus aPlus w p₀ σ) (Ioo (qm 0) (qp 0)) =
        quantumEquilibriumMeasure (ψ T) (Ioo Qm Qp) := by
  intro ψ qm qp
  have hT_end0 : 0 ≤ T_end := hT.trans hT_end
  have hM0 : 0 ≤ M := le_trans (by positivity) hM_R
  have hψ_sol := isMacroDiracSolution_diracBesselSmooth_psiComplexInit aMinus aPlus w p₀ σ
  have hψ_sm : ContDiff ℝ 1 (Function.uncurry ψ) := hψ_sol.contDiff
  have hψ0 : ψ 0 = psiComplexInit aMinus aPlus w p₀ σ := funext (diracBesselSmooth_zero w _)
  have hT_mem : T ∈ Icc 0 T_end := ⟨hT, hT_end⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 T_end := ⟨le_rfl, hT_end0⟩
  have hqm_d := hasDerivWithinAt_bohmTrajectory hψ_sm hT_end0 hM0 hT_mem hM_Q.1 hpos
  have hqp_d := hasDerivWithinAt_bohmTrajectory hψ_sm hT_end0 hM0 hT_mem hM_Q.2 hpos
  have hqm_c := continuousOn_bohmTrajectory hψ_sm hT_end0 hM0 hT_mem hpos Qm
  have hqp_c := continuousOn_bohmTrajectory hψ_sm hT_end0 hM0 hT_mem hpos Qp
  have heq_qp_qm := dirac_equilibrium_equivariance_of_final hψ_sol hT
    (hqm_c.mono (Icc_subset_Icc_right hT_end)) (hqp_c.mono (Icc_subset_Icc_right hT_end))
    (fun t ht ↦ hqm_d.2.2.2 t (Ioo_subset_Ioo_right hT_end ht))
    (fun t ht ↦ hqp_d.2.2.2 t (Ioo_subset_Ioo_right hT_end ht))
    (fun t ht ↦ (hqm_d.2.1 t (Icc_subset_Icc_right hT_end ht)).ne')
    (fun t ht ↦ (hqp_d.2.1 t (Icc_subset_Icc_right hT_end ht)).ne')
    (by simpa [qm, qp, hT_mem] using hQ_lt)
  have hqm_qp0 : qm 0 < qp 0 := heq_qp_qm.1
  have heq_meas :
      quantumEquilibriumMeasure (psiComplexInit aMinus aPlus w p₀ σ) (Ioo (qm 0) (qp 0)) =
        quantumEquilibriumMeasure (ψ T) (Ioo Qm Qp) := by
    have h2 := heq_qp_qm.2
    have hψ0' : ψ 0 = psiComplexInit aMinus aPlus w p₀ σ := hψ0
    have hqmT : bohmTrajectory ψ M T_end T Qm T = Qm := bohmTrajectory_init ψ M hT_mem Qm
    have hqpT : bohmTrajectory ψ M T_end T Qp T = Qp := bohmTrajectory_init ψ M hT_mem Qp
    dsimp [qm, qp, ψ] at *
    rwa [hψ0', hqmT, hqpT] at h2
  obtain ⟨hmassR, hmassL⟩ :=
    diracDensity_spaUComplex_packet_mass_ge aMinus aPlus p₀ hσ hK.le hK_mass w T
  have hρ_cont : Continuous (fun s ↦ diracDensity (ψ T s)) :=
    continuous_diracDensity_bessel_complex aMinus aPlus w p₀ σ T
  have hU_cont : Continuous (fun s ↦ diracDensity (spaUComplex aMinus aPlus w p₀ σ T s)) := by
    simp_rw [diracDensity_spaUComplex_eq_right_left]
    exact (continuous_const.mul (((continuous_gaussianAmp' σ).comp
      (continuous_id.sub continuous_const)).pow 2)).add (continuous_const.mul
        (((continuous_gaussianAmp' σ).comp (continuous_id.add continuous_const)).pow 2))
  let Cσ := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)
  have hint_sub {a b : ℝ} (hab : a ≤ b) :
      (∫ s in a..b, diracDensity (spaUComplex aMinus aPlus w p₀ σ T s)) -
          6 * Cσ * ε_rem * (b - a) ≤
        ∫ s in a..b, diracDensity (ψ T s) := by
    have hpt : ∀ s ∈ Icc a b,
        diracDensity (spaUComplex aMinus aPlus w p₀ σ T s) - 6 * Cσ * ε_rem ≤
          diracDensity (ψ T s) := by
      intro s _
      have hsub := abs_diracDensity_psiComplexInit_sub_spaUComplex_le
        hnorm hσ p₀ hw hT hε_rem hεC s
      dsimp only [ψ, Cσ] at hsub ⊢
      linarith [(abs_sub_le_iff.mp hsub).2]
    have hmono : (∫ s in a..b, diracDensity (spaUComplex aMinus aPlus w p₀ σ T s) -
          6 * Cσ * ε_rem) ≤
        ∫ s in a..b, diracDensity (ψ T s) :=
      intervalIntegral.integral_mono_on hab
        ((hU_cont.sub (continuous_const (y := 6 * Cσ * ε_rem))).intervalIntegrable a b)
        (hρ_cont.intervalIntegrable a b) hpt
    rwa [intervalIntegral.integral_sub (hU_cont.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const,
      smul_eq_mul, mul_comm (b - a)] at hmono
  let R_start := A * σ + |vel0 p₀| * T + K * σ + T + 1
  have hR_nn : 0 ≤ R_start := by positivity
  have hMR : |R_start| + T_end ≤ M := by rwa [abs_of_nonneg hR_nn]
  have hMR_neg : |-R_start| + T_end ≤ M := by rwa [abs_neg, abs_of_nonneg hR_nn]
  let qR := bohmTrajectory ψ M T_end 0 R_start
  let qL := bohmTrajectory ψ M T_end 0 (-R_start)
  have hqR_d := hasDerivWithinAt_bohmTrajectory hψ_sm hT_end0 hM0 h0_mem hMR hpos
  have hqL_d := hasDerivWithinAt_bohmTrajectory hψ_sm hT_end0 hM0 h0_mem hMR_neg hpos
  have hqR_c := continuousOn_bohmTrajectory hψ_sm hT_end0 hM0 h0_mem hpos R_start
  have hqL_c := continuousOn_bohmTrajectory hψ_sm hT_end0 hM0 h0_mem hpos (-R_start)
  have hqR_T : |vel0 p₀| * T + K * σ + 1 ≤ qR T := by
    have hdisp := abs_bohmTrajectory_sub_le hψ_sm hT_end0 hM0 h0_mem hpos R_start hT_mem
    rw [sub_zero, abs_of_nonneg hT] at hdisp
    change |qR T - R_start| ≤ T at hdisp; dsimp [R_start] at hdisp
    linarith [(abs_sub_le_iff.mp hdisp).2, mul_nonneg hA hσ.le]
  have hqL_T : qL T ≤ -|vel0 p₀| * T - K * σ - 1 := by
    have hdisp := abs_bohmTrajectory_sub_le hψ_sm hT_end0 hM0 h0_mem hpos (-R_start) hT_mem
    rw [sub_zero, abs_of_nonneg hT] at hdisp
    change |qL T - (-R_start)| ≤ T at hdisp; dsimp [R_start] at hdisp
    linarith [(abs_sub_le_iff.mp hdisp).1, mul_nonneg hA hσ.le]
  have hKσ : 0 < K * σ := mul_pos hK hσ
  have hqp_lt_A : qp 0 < A * σ := by
    by_contra! hA_le
    have hQ_R_lt : Qp < qR T := by linarith
    have heq_R := dirac_equilibrium_equivariance_of_final hψ_sol hT
      (hqp_c.mono (Icc_subset_Icc_right hT_end)) (hqR_c.mono (Icc_subset_Icc_right hT_end))
      (fun t ht ↦ hqp_d.2.2.2 t (Ioo_subset_Ioo_right hT_end ht))
      (fun t ht ↦ hqR_d.2.2.2 t (Ioo_subset_Ioo_right hT_end ht))
      (fun t ht ↦ (hqp_d.2.1 t (Icc_subset_Icc_right hT_end ht)).ne')
      (fun t ht ↦ (hqR_d.2.1 t (Icc_subset_Icc_right hT_end ht)).ne')
      (by simpa [qp, hT_mem] using hQ_R_lt)
    have hmeas_lhs : quantumEquilibriumMeasure (ψ 0) (Ioo (qp 0) (qR 0)) ≤
        ENNReal.ofReal (Real.sqrt 2 * Real.exp (-A ^ 2 / 4)) := by
      rw [hψ0]; refine (measure_mono fun s hs ↦ ?_).trans (measure_psiComplexInit_tail_le hnorm
        hσ hA)
      exact Or.inr (mem_Ici.mpr (hA_le.trans (mem_Ioo.mp hs).1.le))
    have hI_lb : ε₁ / 4 ≤ ∫ s in Qp..(qR T), diracDensity (ψ T s) := by
      have h1 := hint_sub (by linarith : |vel0 p₀| * T - K * σ ≤ |vel0 p₀| * T + K * σ)
      dsimp [Cσ] at h1
      rw [show (|vel0 p₀| * T + K * σ) - (|vel0 p₀| * T - K * σ) = 2 * K * σ by ring] at h1
      have h2 := integral_diracDensity_interval_mono hρ_cont (fun s ↦ diracDensity_nonneg _)
        hQ_right (by linarith) (by linarith : |vel0 p₀| * T + K * σ ≤ qR T)
      linarith
    have hmeas_rhs : ENNReal.ofReal (ε₁ / 4) ≤ quantumEquilibriumMeasure (ψ T) (Ioo Qp (qR T)) :=
      (quantumEquilibriumMeasure_Ioo_eq_integral hψ_sm hQ_R_lt.le).symm ▸
        ENNReal.ofReal_le_ofReal hI_lb
    have hbad := hmeas_rhs.trans_eq (by simpa [qp, hT_mem] using heq_R.2.symm) |>.trans hmeas_lhs
    exact not_lt_of_ge hbad ((ENNReal.ofReal_lt_ofReal_iff (div_pos hε₁ (by norm_num))).mpr htail)
  have hA_lt_qm : -A * σ < qm 0 := by
    by_contra! hqm_le
    have hL_Q_lt : qL T < Qm := by linarith
    have heq_L := dirac_equilibrium_equivariance_of_final hψ_sol hT
      (hqL_c.mono (Icc_subset_Icc_right hT_end)) (hqm_c.mono (Icc_subset_Icc_right hT_end))
      (fun t ht ↦ hqL_d.2.2.2 t (Ioo_subset_Ioo_right hT_end ht))
      (fun t ht ↦ hqm_d.2.2.2 t (Ioo_subset_Ioo_right hT_end ht))
      (fun t ht ↦ (hqL_d.2.1 t (Icc_subset_Icc_right hT_end ht)).ne')
      (fun t ht ↦ (hqm_d.2.1 t (Icc_subset_Icc_right hT_end ht)).ne')
      (by simpa [qm, hT_mem] using hL_Q_lt)
    have hmeas_lhs : quantumEquilibriumMeasure (ψ 0) (Ioo (qL 0) (qm 0)) ≤
        ENNReal.ofReal (Real.sqrt 2 * Real.exp (-A ^ 2 / 4)) := by
      rw [hψ0]; refine (measure_mono fun s hs ↦ ?_).trans (measure_psiComplexInit_tail_le hnorm
        hσ hA)
      exact Or.inl (mem_Iic.mpr ((mem_Ioo.mp hs).2.le.trans hqm_le))
    have hI_lb : ε₁ / 4 ≤ ∫ s in (qL T)..Qm, diracDensity (ψ T s) := by
      have h1 := hint_sub (by linarith : -|vel0 p₀| * T - K * σ ≤ -|vel0 p₀| * T + K * σ)
      dsimp [Cσ] at h1
      rw [show (-|vel0 p₀| * T + K * σ) - (-|vel0 p₀| * T - K * σ) = 2 * K * σ by ring] at h1
      have h2 := integral_diracDensity_interval_mono hρ_cont (fun s ↦ diracDensity_nonneg _)
        (by linarith : qL T ≤ -|vel0 p₀| * T - K * σ) (by linarith) hQ_left
      linarith
    have hmeas_rhs : ENNReal.ofReal (ε₁ / 4) ≤ quantumEquilibriumMeasure (ψ T) (Ioo (qL T) Qm) :=
      (quantumEquilibriumMeasure_Ioo_eq_integral hψ_sm hL_Q_lt.le).symm ▸
        ENNReal.ofReal_le_ofReal hI_lb
    have hbad := hmeas_rhs.trans_eq (by simpa [qm, hT_mem] using heq_L.2.symm) |>.trans hmeas_lhs
    exact not_lt_of_ge hbad ((ENNReal.ofReal_lt_ofReal_iff (div_pos hε₁ (by norm_num))).mpr htail)
  exact ⟨hA_lt_qm, hqm_qp0, hqp_lt_A, heq_meas⟩

private lemma continuousOn_inv_linear {c a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ c / t) (Icc a b) := fun _ ht ↦
  continuousAt_const.div continuousAt_id (ha.trans_le ht.1).ne' |>.continuousWithinAt

private lemma exists_last_le_crossing {q S : ℝ → ℝ} {t₀ T : ℝ} (ht₀T : t₀ < T)
    (hq_c : ContinuousOn q (Icc t₀ T)) (hS_c : ContinuousOn S (Icc t₀ T)) (hT : S T < q T) :
    ∃ t₁ ∈ Ico t₀ T, S t₁ ≤ q t₁ := by
  let E := Icc t₀ T ∩ (fun t ↦ q t - S t) ⁻¹' Iic 0
  have hq_sub_c : ContinuousOn (fun t ↦ q t - S t) (Icc t₀ T) := hq_c.sub hS_c
  have hE_cl : IsClosed E := hq_sub_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  by_cases hE : E.Nonempty
  · let t₁ := sSup E
    have ht₁_mem : t₁ ∈ E := hE_cl.csSup_mem hE (bddAbove_Icc.mono inter_subset_left)
    have ht₁_lt : t₁ < T := lt_of_le_of_ne ht₁_mem.1.2 fun h ↦ by
      have hqle : q T ≤ S T := sub_nonpos.mp (h ▸ ht₁_mem.2)
      linarith
    have hgt : ∀ t ∈ Ioo t₁ T, S t < q t := fun t ht ↦ by
      by_contra! hle
      exact absurd (⟨⟨ht₁_mem.1.1.trans ht.1.le, ht.2.le⟩, sub_nonpos.mpr hle⟩ : t ∈ E)
        (notMem_of_csSup_lt ht.1 (bddAbove_Icc.mono inter_subset_left))
    have hne : (𝓝[Ioo t₁ T] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo ht₁_lt.ne]; exact left_mem_Icc.mpr ht₁_lt.le)
    have htend : Tendsto (fun t ↦ q t - S t) (𝓝[Ioo t₁ T] t₁) (𝓝 (q t₁ - S t₁)) :=
      (hq_sub_c.continuousWithinAt ⟨ht₁_mem.1.1, ht₁_lt.le⟩).mono_left
        (nhdsWithin_mono t₁ fun _ ht ↦ ⟨ht₁_mem.1.1.trans ht.1.le, ht.2.le⟩)
    have hle' : 0 ≤ q t₁ - S t₁ :=
      ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun _ ht ↦ sub_nonneg.mpr (hgt _ ht).le)
    exact ⟨t₁, ⟨ht₁_mem.1.1, ht₁_lt⟩, sub_nonneg.mp hle'⟩
  · refine ⟨t₀, ⟨le_rfl, ht₀T⟩, ?_⟩
    by_contra! hlt
    exact hE ⟨t₀, ⟨le_rfl, ht₀T.le⟩, sub_nonpos.mpr hlt.le⟩

private lemma spa_barrier_branch_setup {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {p₀ σ w t₀ T T_end A M q₀ t₁ : ℝ}
    (hσ : 0 < σ) (ht₀ : 0 < t₀) (hT_end : T ≤ T_end) (hA : 0 ≤ A)
    (hpos : ∀ t ∈ Icc 0 T_end, ∀ s ∈ Icc (-M) M,
      0 < diracDensity (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t s))
    (hq₀A : |q₀| ≤ A * σ) (hM_cone : A * σ + 2 * T_end ≤ M) (ht₁ : t₁ ∈ Ico t₀ T) :
    let ψ := diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)
    let q := bohmTrajectory ψ M T_end 0 q₀
    let q_tilde := bohmTrajectory (spaUComplex aMinus aPlus w p₀ σ) M T_end t₁ (q t₁)
    0 < t₁ ∧ (∀ t ∈ Icc t₁ T_end, HasDerivWithinAt q_tilde
      (spaVelocityComplex aMinus aPlus w p₀ σ t (q_tilde t)) (Icc t₁ T_end) t) ∧
      q t₁ = q_tilde t₁ ∧ |q t₁| ≤ t₁ + A * σ := by
  intro ψ q q_tilde
  have ht₁_0 : 0 < t₁ := ht₀.trans_le ht₁.1
  have ht₁_end : t₁ ∈ Icc 0 T_end := ⟨ht₁_0.le, ht₁.2.le.trans hT_end⟩
  have hT_end0 : 0 ≤ T_end := ht₁_0.le.trans ht₁_end.2
  have hM0 : 0 ≤ M := le_trans (by positivity) hM_cone
  have hψ_sm := contDiff_diracBesselSmooth_psiComplexInit aMinus aPlus w p₀ σ
  have hqt₁_bd : |q t₁| ≤ t₁ + A * σ := by
    have hdisp := abs_bohmTrajectory_sub_le hψ_sm hT_end0 hM0 ⟨le_rfl, hT_end0⟩ hpos q₀ ht₁_end
    rw [sub_zero, abs_of_nonneg ht₁_0.le] at hdisp
    change |q t₁ - q₀| ≤ t₁ at hdisp
    have htri := abs_add_le q₀ (q t₁ - q₀); rw [add_sub_cancel] at htri; linarith
  have hM_qt₁ : |q t₁| + T_end ≤ M := by linarith [ht₁_end.2]
  have hU_sm := contDiff_spaUComplex (n := 1) aMinus aPlus w p₀ σ
  have hU_pos : ∀ t ∈ Icc 0 T_end, ∀ s ∈ Icc (-M) M,
      0 < diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) := fun t _ s _ ↦
    diracDensity_spaUComplex_pos_of_unit hnorm hσ w p₀ t s
  have hqt_d := hasDerivWithinAt_bohmTrajectory hU_sm hT_end0 hM0 ht₁_end hM_qt₁ hU_pos
  have hsub_end : Icc t₁ T_end ⊆ Icc 0 T_end := Icc_subset_Icc_left ht₁_0.le
  exact ⟨ht₁_0, fun t ht ↦ (hqt_d.2.2.1 t (hsub_end ht)).mono hsub_end,
    (bohmTrajectory_init _ M ht₁_end (q t₁)).symm, hqt₁_bd⟩

/-- Forward-invariant generalized upper-hyperbola trajectory branch from `t₁ ∈ [t₀, T)` on
`[t₁, T_end]` for `psiComplexInit aMinus aPlus w p₀ σ`. -/
lemma spa_barrier_branch_right_complex {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {p₀ σ w t₀ T T_end A M q₀ : ℝ}
    (hp₀ : p₀ ≠ 0) (hcM : eigenAmpMinus aMinus aPlus p₀ ≠ 0)
    (hcP : eigenAmpPlus aMinus aPlus p₀ ≠ 0) (hσ : 0 < σ)
    (ht₀ : 0 < t₀) (ht₀T : t₀ < T) (hT_end : T ≤ T_end) (hA : 0 ≤ A)
    (hpos : ∀ t ∈ Icc 0 T_end, ∀ s ∈ Icc (-M) M,
      0 < diracDensity (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t s))
    (hq₀A : |q₀| ≤ A * σ) (hM_cone : A * σ + 2 * T_end ≤ M)
    (hqT : genHyperbolaSPlus (thetaPos 1 |p₀|)
        (‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖) σ |vel0 p₀| T <
      bohmTrajectory (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)) M T_end 0 q₀ T) :
    let ψ := diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)
    let q := bohmTrajectory ψ M T_end 0 q₀
    let r := ‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖
    let Θ_abs := thetaPos 1 |p₀|
    ∃ t₁ ∈ Ico t₀ T,
      let q_tilde := bohmTrajectory (spaUComplex aMinus aPlus w p₀ σ) M T_end t₁ (q t₁)
      (∀ t ∈ Icc t₁ T_end, genHyperbolaSPlus Θ_abs r σ |vel0 p₀| t ≤ q_tilde t) ∧
      MonotoneOn q_tilde (Icc t₁ T_end) ∧
      q t₁ = q_tilde t₁ ∧ |q t₁| ≤ t₁ + A * σ := by
  intro ψ q r Θ_abs
  have hT_end0 : 0 ≤ T_end := (ht₀.trans ht₀T).le.trans hT_end
  have hM0 : 0 ≤ M := le_trans (by positivity) hM_cone
  have hq_c := continuousOn_bohmTrajectory (contDiff_diracBesselSmooth_psiComplexInit
    aMinus aPlus w p₀ σ) hT_end0 hM0 ⟨le_rfl, hT_end0⟩ hpos q₀
  have hS_c : ContinuousOn (fun t ↦ genHyperbolaSPlus Θ_abs r σ |vel0 p₀| t) (Icc t₀ T) := by
    rw [show (fun t ↦ genHyperbolaSPlus Θ_abs r σ |vel0 p₀| t) =
        fun t ↦ (σ ^ 2 * genBarrierCPlus Θ_abs r / |vel0 p₀|) / t by
      ext t; change σ ^ 2 * genBarrierCPlus Θ_abs r / (|vel0 p₀| * t) = _; ring]
    exact continuousOn_inv_linear ht₀
  obtain ⟨t₁, ht₁, hS_le⟩ := exists_last_le_crossing ht₀T
    (hq_c.mono (Icc_subset_Icc ht₀.le hT_end)) hS_c hqT
  obtain ⟨ht₁_0, hqt_d', hinit, hqt₁_bd⟩ := spa_barrier_branch_setup hnorm hσ ht₀ hT_end hA hpos
    hq₀A hM_cone ht₁
  have hinv := genHyperbolaSPlus_invariant_complex (w := w) hp₀ hσ ht₁_0 hcM hcP hqt_d'
    (hinit ▸ hS_le)
  exact ⟨t₁, ht₁, hinv.1, hinv.2, hinit, hqt₁_bd⟩

/-- Forward-invariant generalized lower-hyperbola trajectory branch from `t₁ ∈ [t₀, T)` on
`[t₁, T_end]` for `psiComplexInit aMinus aPlus w p₀ σ`. -/
lemma spa_barrier_branch_left_complex {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {p₀ σ w t₀ T T_end A M q₀ : ℝ}
    (hp₀ : p₀ ≠ 0) (hcM : eigenAmpMinus aMinus aPlus p₀ ≠ 0)
    (hcP : eigenAmpPlus aMinus aPlus p₀ ≠ 0) (hσ : 0 < σ)
    (ht₀ : 0 < t₀) (ht₀T : t₀ < T) (hT_end : T ≤ T_end) (hA : 0 ≤ A)
    (hpos : ∀ t ∈ Icc 0 T_end, ∀ s ∈ Icc (-M) M,
      0 < diracDensity (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t s))
    (hq₀A : |q₀| ≤ A * σ) (hM_cone : A * σ + 2 * T_end ≤ M)
    (hqT : bohmTrajectory (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)) M T_end 0 q₀ T
        < genHyperbolaSMinus (thetaPos 1 |p₀|)
        (‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖) σ |vel0 p₀| T) :
    let ψ := diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)
    let q := bohmTrajectory ψ M T_end 0 q₀
    let r := ‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖
    let Θ_abs := thetaPos 1 |p₀|
    ∃ t₁ ∈ Ico t₀ T,
      let q_tilde := bohmTrajectory (spaUComplex aMinus aPlus w p₀ σ) M T_end t₁ (q t₁)
      (∀ t ∈ Icc t₁ T_end, q_tilde t ≤ genHyperbolaSMinus Θ_abs r σ |vel0 p₀| t) ∧
      AntitoneOn q_tilde (Icc t₁ T_end) ∧
      q t₁ = q_tilde t₁ ∧ |q t₁| ≤ t₁ + A * σ := by
  intro ψ q r Θ_abs
  have hT_end0 : 0 ≤ T_end := (ht₀.trans ht₀T).le.trans hT_end
  have hM0 : 0 ≤ M := le_trans (by positivity) hM_cone
  have hq_c := continuousOn_bohmTrajectory (contDiff_diracBesselSmooth_psiComplexInit
    aMinus aPlus w p₀ σ) hT_end0 hM0 ⟨le_rfl, hT_end0⟩ hpos q₀
  have hS_c : ContinuousOn (fun t ↦ genHyperbolaSMinus Θ_abs r σ |vel0 p₀| t) (Icc t₀ T) := by
    rw [show (fun t ↦ genHyperbolaSMinus Θ_abs r σ |vel0 p₀| t) =
        fun t ↦ (σ ^ 2 * genBarrierCMinus Θ_abs r / |vel0 p₀|) / t by
      ext t; change σ ^ 2 * genBarrierCMinus Θ_abs r / (|vel0 p₀| * t) = _; ring]
    exact continuousOn_inv_linear ht₀
  obtain ⟨t₁, ht₁, hneg_le⟩ := exists_last_le_crossing ht₀T
    (hq_c.mono (Icc_subset_Icc ht₀.le hT_end)).neg hS_c.neg (neg_lt_neg hqT)
  have hq_le : q t₁ ≤ genHyperbolaSMinus Θ_abs r σ |vel0 p₀| t₁ := neg_le_neg_iff.mp hneg_le
  obtain ⟨ht₁_0, hqt_d', hinit, hqt₁_bd⟩ := spa_barrier_branch_setup hnorm hσ ht₀ hT_end hA hpos
    hq₀A hM_cone ht₁
  have hinv := genHyperbolaSMinus_invariant_complex (w := w) hp₀ hσ ht₁_0 hcM hcP hqt_d'
    (hinit ▸ hq_le)
  exact ⟨t₁, ht₁, hinv.1, hinv.2, hinit, hqt₁_bd⟩

/-- Pointwise asymptotic velocity, momentum, and energy estimates for `diracBesselSmooth` of
`psiComplexInit aMinus aPlus w p₀ σ` from packet separation and stationary-phase remainder bounds.
-/
lemma asymptotic_ratios_of_rem_complex {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {p₀ σ T_end R δ : ℝ} (hp₀ : p₀ ≠ 0)
    (hcM : eigenAmpMinus aMinus aPlus p₀ ≠ 0) (hcP : eigenAmpPlus aMinus aPlus p₀ ≠ 0)
    (hσ : 0 < σ) (_hT : 0 ≤ T_end) (_hR : 0 ≤ R) (hδ : 0 < δ) :
    let E₀ := energy0 p₀
    let Cσ := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)
    let d_dom := min (‖rightPacketAmp aMinus aPlus p₀‖ ^ 2) (‖leftPacketAmp aMinus aPlus p₀‖ ^ 2)
    let δ_cone := gaussianAmp σ (R + T_end) ^ 2
    let d_min := δ_cone / (4 * E₀)
    let η_exp := min (d_dom / (4 * E₀)) (δ * d_dom / (17 * E₀ ^ 2))
    let ε_rem := min Cσ (min (δ_cone / (8 * Cσ)) (min (d_min / (12 * Cσ))
      (min (δ * δ_cone / (25 * Cσ)) (min (δ * d_min / (81 * Cσ))
        (δ * d_min ^ 2 / (97 * Cσ ^ 3))))))
    0 < η_exp ∧ 0 < ε_rem ∧
    ∀ {w t s : ℝ}, 0 < w → t ∈ Icc 0 T_end → s ∈ Icc (-R) R → s ≠ 0 →
      Real.exp (-(|vel0 p₀| * t * |s| / σ ^ 2)) ≤ η_exp →
      Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + T_end * σ ^ (-(5 / 2 : ℝ))) / w ≤ ε_rem →
      let ψ := diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ);
      let sgn_s := if 0 < s then (1 : ℝ) else (-1 : ℝ);
      let E_sgn := if 0 < p₀ * s then (1 : ℝ) else (-1 : ℝ);
      (|bohmVelocity (ψ t s) - sgn_s * (|vel0 p₀|)| < δ) ∧
      (|bohmMomentumSpinor 1 (ψ t s) - p₀| < δ) ∧
      (|bohmEnergySpinor 1 (ψ t s) - E_sgn * E₀| < δ) := by
  intro E₀ Cσ d_dom δ_cone d_min η_exp ε_rem
  have hE := energy0_pos p₀; have hE1 := one_le_energy0 p₀
  have hC : 0 < Cσ := by dsimp [Cσ]; positivity
  have hδc : 0 < δ_cone := sq_pos_of_pos (gaussianAmp_pos hσ _)
  have hd_min_pos : 0 < d_min := by dsimp [d_min]; positivity
  have hrl_sum : ‖rightPacketAmp aMinus aPlus p₀‖ ^ 2 + ‖leftPacketAmp aMinus aPlus p₀‖ ^ 2 = 1 :=
    (norm_sq_packetAmp_add aMinus aPlus p₀).trans hnorm
  have hd_dom_pos : 0 < d_dom := by
    dsimp only [d_dom]; rw [rightPacketAmp_def', leftPacketAmp_def']
    by_cases hp : 0 < p₀
    · simp only [hp, ↓reduceIte]
      exact lt_min (sq_pos_of_pos (norm_pos_iff.mpr hcM)) (sq_pos_of_pos (norm_pos_iff.mpr hcP))
    · simp only [hp, ↓reduceIte]
      exact lt_min (sq_pos_of_pos (norm_pos_iff.mpr hcP)) (sq_pos_of_pos (norm_pos_iff.mpr hcM))
  have hd_dom_le : d_dom ≤ 1 := (min_le_left _ _).trans
    (by linarith [sq_nonneg (‖leftPacketAmp aMinus aPlus p₀‖)])
  have hη_pos : 0 < η_exp := lt_min (by positivity) (by positivity)
  have hε_pos : 0 < ε_rem := lt_min hC (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  refine ⟨hη_pos, hε_pos, fun {w t s} hw ht hs hs_ne hexp hw_rem ↦ ?_⟩
  intro ψ sgn_s E_sgn
  have hη_lt : η_exp ≤ min (d_dom / (4 * E₀)) 1 := by
    have h1 : d_dom / (4 * E₀) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact le_min (min_le_left _ _) ((min_le_left _ _).trans h1)
  have hasym := spaUComplex_asymp_ratios hnorm hp₀ hcM hcP hσ hη_lt w t s hexp hs_ne
  let U := spaUComplex aMinus aPlus w p₀ σ t s; let V := ψ t s - U
  have hU_lb : δ_cone ≤ diracDensity U := by
    rw [diracDensity_spaUComplex_eq_right_left]
    have hbd (x : ℝ) (hx : |x| ≤ R + T_end) : δ_cone ≤ gaussianAmp σ x ^ 2 :=
      pow_le_pow_left₀ (gaussianAmp_pos hσ _).le (by
        rw [gaussianAmp_def, gaussianAmp_def]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_
          (by positivity))) (by positivity)
        exact neg_le_neg (by simpa [sq_abs] using sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2)) 2
    have ht' : |(|vel0 p₀| * t)| ≤ T_end := by
      rw [abs_mul, abs_abs, abs_of_nonneg ht.1]; nlinarith [abs_vel0_lt_one p₀, ht.1, ht.2]
    have hR := hbd _ ((abs_sub s _).trans (add_le_add (abs_le.mpr hs) ht'))
    have hL := hbd _ ((abs_add_le s _).trans (add_le_add (abs_le.mpr hs) ht'))
    calc δ_cone = ‖rightPacketAmp aMinus aPlus p₀‖ ^ 2 * δ_cone +
          ‖leftPacketAmp aMinus aPlus p₀‖ ^ 2 * δ_cone := by rw [← add_mul, hrl_sum, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hR (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hL (sq_nonneg _))
  have hU_ub : diracDensity U ≤ 2 * Cσ ^ 2 := by
    have hCeq : (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 2) = Cσ ^ 2 := by
      dsimp [Cσ]; rw [← Real.rpow_natCast ((2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)) 2,
        ← Real.rpow_mul (by positivity)]; norm_num
    linarith [hCeq ▸ diracDensity_spaUComplex_le hnorm hσ w p₀ t s, sq_nonneg Cσ]
  have hK_lb : d_min ≤ |2 * (U 0 * starRingEnd ℂ (U 1)).re| :=
    (div_le_div_of_nonneg_right hU_lb (by positivity)).trans hasym.2.1
  have hεC : ε_rem ≤ Cσ := min_le_left _ _
  have hV (i : Fin 2) : ‖V i‖ ≤ ε_rem := by
    dsimp [V, ψ, U]; rw [← diracBesselSol_eq_diracBesselSmooth w _ ht.1 s]
    have hstep : Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w ≤ ε_rem :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_right ht.2 (by positivity)) _) (by positivity)) hw.le).trans hw_rem
    exact (norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le_sqrt_two
      hnorm hw p₀ hσ ht.1 s i).trans hstep
  have hsmall_ρ : 4 * Cσ * ε_rem < δ_cone := by
    have h1 : ε_rem ≤ δ_cone / (8 * Cσ) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 4 * Cσ * ε_rem ≤ δ_cone / 2 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hC.ne']; ring)
    linarith
  have hsmall_K : 6 * Cσ * ε_rem ≤ d_min / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))) (by positivity)).trans_eq (by field_simp [hC.ne']; ring)
  have hpert := spinor_ratios_close_of_perturbation hε_pos.le hC hεC (hV 0) (hV 1) hU_lb hU_ub
    hK_lb hd_min_pos hsmall_ρ hsmall_K
  rw [show U + V = ψ t s by dsimp [V]; exact add_sub_cancel _ _] at hpert
  have hpert_v : |bohmVelocity (ψ t s) - bohmVelocity U| < δ / 2 := by
    have h1 : ε_rem ≤ δ * δ_cone / (25 * Cσ) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : 4 * Cσ * ε_rem ≤ δ_cone / 2 := (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)).trans_eq
      (by field_simp [hC.ne']; ring)
    have hdiv : 2 * (ε_rem + 2 * Cσ) * ε_rem / (δ_cone - 4 * Cσ * ε_rem) ≤
        6 * Cσ * ε_rem / (δ_cone / 2) :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith)
    have hbd : 6 * Cσ * ε_rem / (δ_cone / 2) ≤ (12 / 25 : ℝ) * δ :=
      (show 6 * Cσ * ε_rem / (δ_cone / 2) = (12 * Cσ / δ_cone) * ε_rem by ring) ▸
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hC.ne', hδc.ne'])
    linarith [hpert.2.1]
  have hpert_pe : 20 * Cσ * ε_rem / d_min + 24 * Cσ ^ 3 * ε_rem / d_min ^ 2 < δ / 2 := by
    have h1 : ε_rem ≤ δ * d_min / (81 * Cσ) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 : ε_rem ≤ δ * d_min ^ 2 / (97 * Cσ ^ 3) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hb1 : 20 * Cσ * ε_rem / d_min ≤ (20 / 81 : ℝ) * δ :=
      (show 20 * Cσ * ε_rem / d_min = (20 * Cσ / d_min) * ε_rem by ring) ▸
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hC.ne',
          hd_min_pos.ne'])
    have hb2 : 24 * Cσ ^ 3 * ε_rem / d_min ^ 2 ≤ (24 / 97 : ℝ) * δ :=
      (show 24 * Cσ ^ 3 * ε_rem / d_min ^ 2 = (24 * Cσ ^ 3 / d_min ^ 2) * ε_rem by ring) ▸
        (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp [hC.ne',
          hd_min_pos.ne'])
    linarith
  have hη_bd : η_exp ≤ δ * d_dom / (17 * E₀ ^ 2) := min_le_right _ _
  have hE₀_ne : E₀ ≠ 0 := hE.ne'
  have hasym_v : |bohmVelocity U - sgn_s * (|vel0 p₀|)| < δ / 2 := by
    have h1 : (6 / d_dom) * η_exp ≤ (6 / (17 * E₀ ^ 2)) * δ :=
      (mul_le_mul_of_nonneg_left hη_bd (by positivity)).trans_eq (by field_simp [hd_dom_pos.ne',
        hE₀_ne])
    have h2 : (6 / (17 * E₀ ^ 2)) * δ ≤ (6 / 17 : ℝ) * δ := by gcongr; nlinarith [hE1]
    dsimp [d_dom] at h1; linarith [hasym.2.2.1]
  have hasym_p : |bohmMomentumSpinor 1 U - p₀| < δ / 2 := by
    have h1 : (8 * E₀ ^ 2 / d_dom) * η_exp ≤ (8 / 17 : ℝ) * δ :=
      (mul_le_mul_of_nonneg_left hη_bd (by positivity)).trans_eq (by field_simp [hd_dom_pos.ne',
        hE₀_ne])
    dsimp [E₀, d_dom] at h1 ⊢; linarith [hasym.2.2.2.1]
  have hasym_e : |bohmEnergySpinor 1 U - E_sgn * E₀| < δ / 2 := by
    have h1 : (6 * E₀ ^ 2 / d_dom) * η_exp ≤ (6 / 17 : ℝ) * δ :=
      (mul_le_mul_of_nonneg_left hη_bd (by positivity)).trans_eq (by field_simp [hd_dom_pos.ne',
        hE₀_ne])
    dsimp [E₀, d_dom] at h1 ⊢; linarith [hasym.2.2.2.2]
  exact ⟨(abs_sub_le _ _ _).trans_lt (by linarith),
    (abs_sub_le _ _ _).trans_lt (by linarith [hpert.2.2.1]),
    (abs_sub_le _ _ _).trans_lt (by linarith [hpert.2.2.2])⟩

end Papers.arxiv_2512_21423
