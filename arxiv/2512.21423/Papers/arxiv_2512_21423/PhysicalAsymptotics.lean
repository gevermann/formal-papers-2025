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

public import Papers.arxiv_2512_21423.Defs
public import Papers.arxiv_2512_21423.MainTheorem

import Papers.arxiv_2512_21423.BlochAndPackets
import Papers.arxiv_2512_21423.DiracCauchy
import Papers.arxiv_2512_21423.StationaryPhase
import Papers.arxiv_2512_21423.Trajectories
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Physical-Unit Asymptotics, Cauchy Existence, and Non-Vacuity Witness (§2.4 & §3)

Physical-unit lifting of the main Theorem 2.1 asymptotic momentum, energy, and straight-line
trajectory theorem (`arXiv:2512.21423v2`) under standard Lean axioms:
1. `macroRescale_physical_dirac_cor`: Physical-unit Dirac Cauchy equivalence and macroscopic
   rescaling correspondence (§3, eqs. `\label{eq:DirEl}`–`\label{eq:psiL}`).
2. `exists_diracSolution_gaussianComplexPacket`: Global classical Cauchy solution existence for
   physical-unit `gaussianComplexPacket aMinus aPlus σ (k / hbar)` initial data via
   `diracBesselSmooth`.
3. `thm_main_physical`: Full physical-unit Theorem 2.1 for
   `IsDiracSolution hbar m ψ` with arbitrary normalized spinor amplitudes `(aMinus, aPlus) : ℂ × ℂ`
   (`‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1`), scaled Gaussian width `L * σ`, and `L > L₀`, covering both
   two-packet splitting and degenerate single-packet eigenspinor regimes.
4. `thm_main_chiral_pos_physical`: Specialization of `thm_main_physical` to `(aMinus, aPlus) =
   (1, 0)` in the two-packet regime.
5. `nonvacuity_dirac_main_witness`: Concrete unconditional non-vacuous witness inhabiting
   `thm_main_physical` together with a guaranteed annulus initial point `Q₀` and its guiding
   trajectory `Q`.
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex (I)
open Filter MeasureTheory Real Set
open scoped ContDiff Real Topology

private lemma energy0_def' (p₀ : ℝ) : energy0 p₀ = Real.sqrt (1 + p₀ ^ 2) := rfl

private lemma vel0_def' (p₀ : ℝ) : vel0 p₀ = p₀ / Real.sqrt (1 + p₀ ^ 2) := rfl

private lemma quantumEquilibriumMeasure_def' (ψ₀ : ℝ → Fin 2 → ℂ) :
    quantumEquilibriumMeasure ψ₀ =
      MeasureTheory.volume.withDensity fun s ↦ ENNReal.ofReal (diracDensity (ψ₀ s)) := rfl

private lemma isQuantumTypicalWithin_iff' (ψ₀ : ℝ → Fin 2 → ℂ) (ε : ℝ) (P : ℝ → Prop) :
    IsQuantumTypicalWithin ψ₀ ε P ↔
      quantumEquilibriumMeasure ψ₀ {q₀ : ℝ | ¬ P q₀} < ENNReal.ofReal ε := Iff.rfl

private lemma momentumOpSpinor_scale {hbar : ℝ} (ψ₀ : ℝ → Fin 2 → ℂ) (s : ℝ) (i : Fin 2) :
    momentumOpSpinor hbar ψ₀ s i = (hbar : ℂ) * momentumOpSpinor 1 ψ₀ s i := by
  rw [momentumOpSpinor_apply, momentumOpSpinor_apply, momentumOp_def, momentumOp_def,
    Complex.ofReal_one, mul_one]
  ring

private lemma diracHamiltonianOp_scale {hbar m : ℝ} (hhbar : hbar ≠ 0) (ψ₀ : ℝ → Fin 2 → ℂ)
    (s : ℝ) (i : Fin 2) :
    diracHamiltonianOp hbar m ψ₀ s i =
      (hbar : ℂ) * diracHamiltonianOp 1 (m / hbar) ψ₀ s i := by
  have hhc : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have hmom (φ : ℝ → ℂ) : momentumOp hbar φ s = (hbar : ℂ) * momentumOp 1 φ s := by
    rw [momentumOp_def, momentumOp_def, Complex.ofReal_one, mul_one]; ring
  fin_cases i
  · simp only [Fin.zero_eta, diracHamiltonianOp_zero, hmom, Complex.ofReal_div, mul_add]
    congr 1; field_simp [hhc]
  · simp only [Fin.mk_one, diracHamiltonianOp_one, hmom, Complex.ofReal_div, mul_sub]
    congr 1; field_simp [hhc]

private lemma bohmMomentumSpinor_scale (m : ℝ) (v : Fin 2 → ℂ) :
    bohmMomentumSpinor m v = m * bohmMomentumSpinor 1 v := by
  rw [bohmMomentumSpinor_def, bohmMomentumSpinor_def, one_mul, mul_div_assoc]

private lemma bohmEnergySpinor_scale (m : ℝ) (v : Fin 2 → ℂ) :
    bohmEnergySpinor m v = m * bohmEnergySpinor 1 v := by
  rw [bohmEnergySpinor_def, bohmEnergySpinor_def, one_mul, mul_div_assoc]

private lemma bohmMomentumSpinor_macroRescaleWave {L : ℝ} (hL : 0 < L)
    (ψ : ℝ → ℝ → Fin 2 → ℂ) (t' s' : ℝ) :
    bohmMomentumSpinor 1 (macroRescaleWave L ψ t' s') =
      bohmMomentumSpinor 1 (ψ (L * t') (L * s')) := by
  rw [bohmMomentumSpinor_def, bohmMomentumSpinor_def, one_mul, one_mul, diracCurrent_def,
    diracCurrent_def, macroRescaleWave_apply, macroRescaleWave_apply]
  have hsq : ‖(Real.sqrt L : ℂ)‖ ^ 2 = L := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg L), Real.sq_sqrt hL.le]
  have hconj : starRingEnd ℂ ((Real.sqrt L : ℂ) * ψ (L * t') (L * s') 1) =
      (Real.sqrt L : ℂ) * starRingEnd ℂ (ψ (L * t') (L * s') 1) := by
    rw [map_mul, Complex.conj_ofReal]
  rw [norm_mul, norm_mul, mul_pow, mul_pow, hsq, ← mul_sub, hconj]
  have hre : 2 * ((Real.sqrt L : ℂ) * ψ (L * t') (L * s') 0 *
      ((Real.sqrt L : ℂ) * starRingEnd ℂ (ψ (L * t') (L * s') 1))).re =
      L * (2 * (ψ (L * t') (L * s') 0 * starRingEnd ℂ (ψ (L * t') (L * s') 1)).re) := by
    have hmul : (Real.sqrt L : ℂ) * ψ (L * t') (L * s') 0 *
        ((Real.sqrt L : ℂ) * starRingEnd ℂ (ψ (L * t') (L * s') 1)) =
        ((L : ℂ) * (ψ (L * t') (L * s') 0 * starRingEnd ℂ (ψ (L * t') (L * s') 1))) := by
      have hc : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
      calc (Real.sqrt L : ℂ) * ψ (L * t') (L * s') 0 *
            ((Real.sqrt L : ℂ) * starRingEnd ℂ (ψ (L * t') (L * s') 1))
          = ((Real.sqrt L : ℂ) * (Real.sqrt L : ℂ)) *
              (ψ (L * t') (L * s') 0 * starRingEnd ℂ (ψ (L * t') (L * s') 1)) := by ring
        _ = (L : ℂ) * (ψ (L * t') (L * s') 0 * starRingEnd ℂ (ψ (L * t') (L * s') 1)) := by
            rw [hc]
    rw [hmul, Complex.re_ofReal_mul]; ring
  rw [hre, mul_div_mul_left _ _ hL.ne']

private lemma bohmEnergySpinor_macroRescaleWave {L : ℝ} (hL : 0 < L)
    (ψ : ℝ → ℝ → Fin 2 → ℂ) (t' s' : ℝ) :
    bohmEnergySpinor 1 (macroRescaleWave L ψ t' s') =
      bohmEnergySpinor 1 (ψ (L * t') (L * s')) := by
  rw [bohmEnergySpinor_def, bohmEnergySpinor_def, one_mul, one_mul, diracDensity_def,
    diracDensity_def, macroRescaleWave_apply, macroRescaleWave_apply]
  have hsq : ‖(Real.sqrt L : ℂ)‖ ^ 2 = L := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg L), Real.sq_sqrt hL.le]
  have hconj : starRingEnd ℂ ((Real.sqrt L : ℂ) * ψ (L * t') (L * s') 1) =
      (Real.sqrt L : ℂ) * starRingEnd ℂ (ψ (L * t') (L * s') 1) := by
    rw [map_mul, Complex.conj_ofReal]
  rw [norm_mul, norm_mul, mul_pow, mul_pow, hsq, ← mul_add, hconj]
  have hre : 2 * ((Real.sqrt L : ℂ) * ψ (L * t') (L * s') 0 *
      ((Real.sqrt L : ℂ) * starRingEnd ℂ (ψ (L * t') (L * s') 1))).re =
      L * (2 * (ψ (L * t') (L * s') 0 * starRingEnd ℂ (ψ (L * t') (L * s') 1)).re) := by
    have hmul : (Real.sqrt L : ℂ) * ψ (L * t') (L * s') 0 *
        ((Real.sqrt L : ℂ) * starRingEnd ℂ (ψ (L * t') (L * s') 1)) =
        ((L : ℂ) * (ψ (L * t') (L * s') 0 * starRingEnd ℂ (ψ (L * t') (L * s') 1))) := by
      have hc : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
      calc (Real.sqrt L : ℂ) * ψ (L * t') (L * s') 0 *
            ((Real.sqrt L : ℂ) * starRingEnd ℂ (ψ (L * t') (L * s') 1))
          = ((Real.sqrt L : ℂ) * (Real.sqrt L : ℂ)) *
              (ψ (L * t') (L * s') 0 * starRingEnd ℂ (ψ (L * t') (L * s') 1)) := by ring
        _ = (L : ℂ) * (ψ (L * t') (L * s') 0 * starRingEnd ℂ (ψ (L * t') (L * s') 1)) := by
            rw [hc]
    rw [hmul, Complex.re_ofReal_mul]; ring
  rw [hre, mul_div_mul_left _ _ hL.ne']

private lemma gaussianComplexPacket_rescale {hbar m k σ L : ℝ} (hhbar : 0 < hbar) (hm : 0 < m)
    (hσ : 0 < σ) (hL : 0 < L) (aMinus aPlus : ℂ) (s : ℝ) :
    let p₀ := k / m
    let w := (m / hbar) * L
    gaussianComplexPacket aMinus aPlus (L * σ) (k / hbar) s =
      fun i ↦ ((Real.sqrt L)⁻¹ : ℂ) * psiComplexInit aMinus aPlus w p₀ σ (s / L) i := by
  intro p₀ w
  have hamp : gaussianAmp (L * σ) s = (Real.sqrt L)⁻¹ * gaussianAmp σ (s / L) := by
    rw [gaussianAmp_def, gaussianAmp_def]
    have hpre : (2 * Real.pi * (L * σ) ^ 2) ^ (-(1 : ℝ) / 4) =
        (Real.sqrt L)⁻¹ * (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) := by
      have h1 : 2 * Real.pi * (L * σ) ^ 2 = L ^ 2 * (2 * Real.pi * σ ^ 2) := by ring
      have hL2 : (L ^ 2) ^ (-(1 : ℝ) / 4) = (Real.sqrt L)⁻¹ := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL.le, Real.sqrt_eq_rpow,
          ← Real.rpow_neg hL.le]
        congr 1; norm_num
      rw [h1, Real.mul_rpow (sq_nonneg L) (by positivity), hL2]
    have hexp : -s ^ 2 / (4 * (L * σ) ^ 2) = -(s / L) ^ 2 / (4 * σ ^ 2) := by
      field_simp [hL.ne', hσ.ne']
    rw [hpre, hexp]; ring
  have hphase : I * ((k / hbar : ℝ) : ℂ) * (s : ℂ) =
      I * (w : ℂ) * (p₀ : ℂ) * ((s / L : ℝ) : ℂ) := by
    have hr : (k / hbar) * s = w * p₀ * (s / L) := by
      dsimp only [w, p₀]; field_simp [hhbar.ne', hm.ne', hL.ne']
    calc I * ((k / hbar : ℝ) : ℂ) * (s : ℂ) = I * (((k / hbar) * s : ℝ) : ℂ) := by
          push_cast; ring
      _ = I * ((w * p₀ * (s / L) : ℝ) : ℂ) := by rw [hr]
      _ = I * (w : ℂ) * (p₀ : ℂ) * ((s / L : ℝ) : ℂ) := by push_cast; ring
  ext i; fin_cases i
  · simp only [Fin.zero_eta, gaussianComplexPacket_zero, psiComplexInit_zero, hamp, hphase,
      Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  · simp only [Fin.mk_one, gaussianComplexPacket_one, psiComplexInit_one, hamp, hphase,
      Complex.ofReal_mul, Complex.ofReal_inv]
    ring

private lemma quantumEquilibriumMeasure_rescale {L : ℝ} (hL : 0 < L)
    {ψ₀ ψ₁ : ℝ → Fin 2 → ℂ} (hψ₀ : Continuous (fun s ↦ diracDensity (ψ₀ s)))
    (hscale : ∀ s' : ℝ, diracDensity (ψ₀ (L * s')) = L⁻¹ * diracDensity (ψ₁ s'))
    {S : Set ℝ} (hS : MeasurableSet S) :
    quantumEquilibriumMeasure ψ₀ S = quantumEquilibriumMeasure ψ₁ ((fun s' ↦ L * s') ⁻¹' S) := by
  let f₀ : ℝ → ENNReal := fun s ↦ ENNReal.ofReal (diracDensity (ψ₀ s))
  let f₁ : ℝ → ENNReal := fun s' ↦ ENNReal.ofReal (diracDensity (ψ₁ s'))
  have hf₀ : Measurable f₀ := hψ₀.measurable.ennreal_ofReal
  have hT : MeasurableSet ((fun s' ↦ L * s') ⁻¹' S) :=
    hS.preimage (continuous_const.mul continuous_id).measurable
  rw [quantumEquilibriumMeasure_def', quantumEquilibriumMeasure_def', withDensity_apply _ hS,
    withDensity_apply _ hT]
  have hmap : Measure.map (fun s' ↦ L * s') volume = ENNReal.ofReal L⁻¹ • volume := by
    simpa [abs_of_pos (inv_pos.mpr hL)] using Real.map_volume_mul_left hL.ne'
  have hset : ∫⁻ s' in (fun s' ↦ L * s') ⁻¹' S, f₀ (L * s') ∂volume =
      ENNReal.ofReal L⁻¹ * ∫⁻ y in S, f₀ y ∂volume := by
    rw [← setLIntegral_map (μ := volume) (g := fun s' : ℝ ↦ L * s') hS hf₀
        (continuous_const.mul continuous_id).measurable,
      hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hpt : ∫⁻ s' in (fun s' ↦ L * s') ⁻¹' S, f₀ (L * s') ∂volume =
      ENNReal.ofReal L⁻¹ * ∫⁻ s' in (fun s' ↦ L * s') ⁻¹' S, f₁ s' ∂volume := by
    have hfun : (fun s' ↦ f₀ (L * s')) = fun s' ↦ ENNReal.ofReal L⁻¹ * f₁ s' := by
      ext s'
      simp only [f₀, f₁, hscale s', ENNReal.ofReal_mul (inv_pos.mpr hL).le]
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hne0 : ENNReal.ofReal L⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hL)).ne'
  have hne_top : ENNReal.ofReal L⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_right_inj hne0 hne_top).mp (hset.symm.trans hpt)

/-- Physical-unit Dirac Cauchy equivalence and macroscopic rescaling correspondence (§3,
eqs. `\label{eq:DirEl}`, ll. 300–346):
under physical parameter $\hbar > 0$, mass $m \in \mathbb{R}$, and macroscopic scale $L > 0$, a
$C^1$ spinor $\psi$ solves the physical Dirac equation iff it solves the macroscopic equation at
$\omega_0 = m / \hbar$; its rescaled wave $\psi^L(t', s') = \sqrt{L}\,\psi(L t', L s')$ solves the
macroscopic Dirac equation at $\omega = (m / \hbar) L$ with preserved $L^2$ probability mass,
rescaled velocity, covariant guiding ODE, and exact Bessel-integral representation
`diracBesselSmooth` from scaled complex Gaussian data. -/
theorem macroRescale_physical_dirac_cor {hbar m L : ℝ} (hhbar : 0 < hbar)
    (hL : 0 < L) (ψ : ℝ → ℝ → Fin 2 → ℂ) :
    (IsDiracSolution hbar m ψ ↔ IsMacroDiracSolution (m / hbar) ψ) ∧
    (IsDiracSolution hbar m ψ →
      let w := (m / hbar) * L
      let ψL := macroRescaleWave L ψ
      IsMacroDiracSolution w ψL ∧
      (∀ t' : ℝ, (∫ s' : ℝ, diracDensity (ψL t' s')) = ∫ s : ℝ, diracDensity (ψ (L * t') s)) ∧
      (∀ t' s' : ℝ, bohmVelocity (ψL t' s') = bohmVelocity (ψ (L * t') (L * s'))) ∧
      (∀ (Q : ℝ → ℝ) (t' : ℝ),
        HasDerivAt Q (bohmVelocity (ψ (L * t') (Q (L * t')))) (L * t') →
        HasDerivAt (fun τ ↦ Q (L * τ) / L) (bohmVelocity (ψL t' (Q (L * t') / L))) t') ∧
      (∀ (aMinus aPlus : ℂ) (p₀ σ : ℝ),
        (∀ s : ℝ, ψ 0 s = fun i ↦ ((Real.sqrt L)⁻¹ : ℂ) *
          psiComplexInit aMinus aPlus w p₀ σ (s / L) i) →
        ∀ t' ≥ 0, ∀ s' : ℝ,
          ψL t' s' = diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t' s')) := by
  refine ⟨isDiracSolution_iff_isMacroDiracSolution hhbar.ne' m ψ, fun hsol ↦ ?_⟩
  let w := (m / hbar) * L
  let ψL := macroRescaleWave L ψ
  have hmac : IsMacroDiracSolution (m / hbar) ψ :=
    (isDiracSolution_iff_isMacroDiracSolution hhbar.ne' m ψ).mp hsol
  have hL_sol : IsMacroDiracSolution w ψL := by
    rw [show w = L * (m / hbar) by ring]
    exact isMacroDiracSolution_macroRescaleWave L hmac
  refine ⟨hL_sol, fun t' ↦ integral_diracDensity_macroRescaleWave hL ψ t',
    fun t' s' ↦ bohmVelocity_macroRescaleWave hL ψ t' s',
    fun Q t' hQ ↦ hasDerivAt_macroRescaleTrajectory hL hQ,
    fun aMinus aPlus p₀ σ hinit t' ht' s' ↦ ?_⟩
  have h0 : ψL 0 = psiComplexInit aMinus aPlus w p₀ σ := by
    ext s' i
    change macroRescaleWave L ψ 0 s' i = psiComplexInit aMinus aPlus w p₀ σ s' i
    rw [macroRescaleWave_apply, mul_zero, hinit (L * s'), mul_div_cancel_left₀ s' hL.ne',
      ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'),
      one_mul]
  have heq := eq_diracBesselSol_of_isMacroDiracSolution hL_sol ht' s'
  rwa [h0, diracBesselSol_eq_diracBesselSmooth w _ ht' s'] at heq

/-- Global classical Cauchy solution existence for physical-unit `gaussianComplexPacket` initial
data (`arXiv:2512.21423v2`, §2 & §3). -/
theorem exists_diracSolution_gaussianComplexPacket {hbar m k σ : ℝ} (aMinus aPlus : ℂ)
    (hhbar : 0 < hbar) :
    ∃ ψ : ℝ → ℝ → Fin 2 → ℂ,
      IsDiracSolution hbar m ψ ∧
      ψ 0 = gaussianComplexPacket aMinus aPlus σ (k / hbar) ∧
      ∀ t ≥ 0, ∀ s : ℝ,
        ψ t s = diracBesselSmooth (m / hbar)
          (gaussianComplexPacket aMinus aPlus σ (k / hbar)) t s := by
  let ψ₀ := gaussianComplexPacket aMinus aPlus σ (k / hbar)
  let ψ := diracBesselSmooth (m / hbar) ψ₀
  have hmac : IsMacroDiracSolution (m / hbar) ψ :=
    isMacroDiracSolution_diracBesselSmooth (m / hbar)
      (contDiff_gaussianComplexPacket aMinus aPlus σ (k / hbar))
  exact ⟨ψ, (isDiracSolution_iff_isMacroDiracSolution hhbar.ne' m ψ).mpr hmac,
    funext (diracBesselSmooth_zero (m / hbar) ψ₀), fun _ _ _ ↦ rfl⟩

/-- **Physical-Unit Theorem 2.1 (`\label{thm:main}`, `nptz_arxiv.tex:287–294`)**: for arbitrary
normalized complex initial spinor amplitudes `(aMinus, aPlus) : ℂ × ℂ` (`‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2
= 1`), `hbar > 0`, `m > 0`, `k ≠ 0`, `σ > 0`, `ε > 0`, and `δ > 0`, there exist `T_macro > 0`,
`T_star ∈ (|v_phys| / 2 * T_macro, T_macro)`, `M_macro > 0`, and `L₀ > 0` such that for all
macroscopic scales `L > L₀`, the global classical solution `ψ` of `IsDiracSolution hbar m ψ` with
initial Gaussian packet `gaussianComplexPacket aMinus aPlus (L * σ) (k / hbar)` satisfies:
1. Exact momentum expectation `k` and Hamiltonian expectation
   `(|a_-|^2 - |a_+|^2) k + 2 m Re(a_- conj(a_+))`.
2. Uniform stationary-phase approximation `(Real.sqrt L : ℂ) * ψ t s ≈ U (t / L) (s / L)` within
   `δ` on `[L * (|v_phys| / 2 * T_macro), L * T_macro] × ℝ`, with
   `besselFirstZero * hbar * E < m ^ 2 * t`.
3. Either both eigenspinor projections are nonzero (`eigenAmpMinus ≠ 0` and `eigenAmpPlus ≠ 0`)
   and trajectories starting in an `ε`-typical splitting annulus `(-A(Lσ), Qm₀) ∪ (Qp₀, A(Lσ))`
   settle onto straight lines of velocity `±|v_phys|`, momentum `k`, and energy `±E`; or one
   eigenspinor projection vanishes and trajectories starting in an `ε`-typical core
   `(-A(Lσ), A(Lσ))` track a single straight line on `[0, L * T_macro]` with velocity `+v_phys` and
   energy `+E` (if `eigenAmpPlus = 0`) or `-v_phys` and `-E` (if `eigenAmpMinus = 0`). -/
theorem thm_main_physical {hbar m k σ ε δ : ℝ} (aMinus aPlus : ℂ)
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1)
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : k ≠ 0) (hσ : 0 < σ) (hε : 0 < ε) (hδ : 0 < δ) :
    let p₀ := k / m
    let E := Real.sqrt (m ^ 2 + k ^ 2)
    let v_phys := k / E
    ∃ T_macro > 0, ∃ T_star ∈ Ioo (|v_phys| / 2 * T_macro) T_macro, ∃ M_macro > 0,
      ∃ L₀ > 0, ∀ {L : ℝ}, L₀ < L →
        let w := (m / hbar) * L
        let ψ₀ := gaussianComplexPacket aMinus aPlus (L * σ) (k / hbar)
        let ψ := diracBesselSmooth (m / hbar) ψ₀
        let U := spaUComplex aMinus aPlus w p₀ σ
        IsDiracSolution hbar m ψ ∧ ψ 0 = ψ₀ ∧
        spinorL2Inner ψ₀ (momentumOpSpinor hbar ψ₀) = (k : ℂ) ∧
        spinorL2Inner ψ₀ (diracHamiltonianOp hbar m ψ₀) =
          (((‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) * k +
            2 * m * (aMinus * starRingEnd ℂ aPlus).re : ℝ) : ℂ) ∧
        (∀ t ∈ Icc (L * (|v_phys| / 2 * T_macro)) (L * T_macro), ∀ s : ℝ,
          (∀ i : Fin 2, ‖(Real.sqrt L : ℂ) * ψ t s i - U (t / L) (s / L) i‖ < δ) ∧
          besselFirstZero * hbar * E < m ^ 2 * t) ∧
        ((eigenAmpMinus aMinus aPlus p₀ ≠ 0 ∧ eigenAmpPlus aMinus aPlus p₀ ≠ 0 ∧
            ∃ A > 0, ∃ Qm₀ Qp₀ : ℝ, -A * (L * σ) < Qm₀ ∧ Qm₀ < Qp₀ ∧ Qp₀ < A * (L * σ) ∧
              IsQuantumTypicalWithin ψ₀ ε
                (fun Q₀ ↦ Q₀ ∈ Ioo (-A * (L * σ)) Qm₀ ∪ Ioo Qp₀ (A * (L * σ))) ∧
              ∀ Q₀ ∈ Ioo (-A * (L * σ)) Qm₀ ∪ Ioo Qp₀ (A * (L * σ)),
                let sgn_Q : ℝ := if Qp₀ < Q₀ then 1 else -1
                let E_sgn : ℝ := if 0 < k * sgn_Q then 1 else -1
                ∃ Q : ℝ → ℝ, ContinuousOn Q (Icc 0 (L * T_macro)) ∧ Q 0 = Q₀ ∧
                  (∀ t ∈ Icc 0 (L * T_macro),
                    |Q t| ≤ L * M_macro ∧ 0 < diracDensity (ψ t (Q t))) ∧
                  (∀ t ∈ Ioo 0 (L * T_macro), HasDerivAt Q (bohmVelocity (ψ t (Q t))) t) ∧
                  (∀ t ∈ Icc (L * T_star) (L * T_macro),
                    |bohmVelocity (ψ t (Q t)) - sgn_Q * (|v_phys|)| < δ ∧
                    |bohmMomentumSpinor m (ψ t (Q t)) - k| < δ ∧
                    |bohmEnergySpinor m (ψ t (Q t)) - E_sgn * E| < δ) ∧
                  (∀ t ∈ Icc (L * T_star) (L * T_macro), ∀ t' ∈ Icc (L * T_star) (L * T_macro),
                    |Q t - (Q t' + sgn_Q * (|v_phys|) * (t - t'))| ≤ δ * |t - t'|)) ∨
          (eigenAmpPlus aMinus aPlus p₀ = 0 ∧
            ∃ A > 0, IsQuantumTypicalWithin ψ₀ ε (fun Q₀ ↦ Q₀ ∈ Ioo (-A * (L * σ)) (A * (L * σ))) ∧
              ∀ Q₀ ∈ Ioo (-A * (L * σ)) (A * (L * σ)),
                ∃ Q : ℝ → ℝ, ContinuousOn Q (Icc 0 (L * T_macro)) ∧ Q 0 = Q₀ ∧
                  (∀ t ∈ Icc 0 (L * T_macro),
                    |Q t| ≤ L * M_macro ∧ 0 < diracDensity (ψ t (Q t))) ∧
                  (∀ t ∈ Ioo 0 (L * T_macro), HasDerivAt Q (bohmVelocity (ψ t (Q t))) t) ∧
                  (∀ t ∈ Icc 0 (L * T_macro),
                    |bohmVelocity (ψ t (Q t)) - v_phys| < δ ∧
                    |bohmMomentumSpinor m (ψ t (Q t)) - k| < δ ∧
                    |bohmEnergySpinor m (ψ t (Q t)) - E| < δ) ∧
                  (∀ t ∈ Icc 0 (L * T_macro), ∀ t' ∈ Icc 0 (L * T_macro),
                    |Q t - (Q t' + v_phys * (t - t'))| ≤ δ * |t - t'|)) ∨
          (eigenAmpMinus aMinus aPlus p₀ = 0 ∧
            ∃ A > 0, IsQuantumTypicalWithin ψ₀ ε (fun Q₀ ↦ Q₀ ∈ Ioo (-A * (L * σ)) (A * (L * σ))) ∧
              ∀ Q₀ ∈ Ioo (-A * (L * σ)) (A * (L * σ)),
                ∃ Q : ℝ → ℝ, ContinuousOn Q (Icc 0 (L * T_macro)) ∧ Q 0 = Q₀ ∧
                  (∀ t ∈ Icc 0 (L * T_macro),
                    |Q t| ≤ L * M_macro ∧ 0 < diracDensity (ψ t (Q t))) ∧
                  (∀ t ∈ Ioo 0 (L * T_macro), HasDerivAt Q (bohmVelocity (ψ t (Q t))) t) ∧
                  (∀ t ∈ Icc 0 (L * T_macro),
                    |bohmVelocity (ψ t (Q t)) - (-v_phys)| < δ ∧
                    |bohmMomentumSpinor m (ψ t (Q t)) - k| < δ ∧
                    |bohmEnergySpinor m (ψ t (Q t)) - (-E)| < δ) ∧
                  (∀ t ∈ Icc 0 (L * T_macro), ∀ t' ∈ Icc 0 (L * T_macro),
                    |Q t - (Q t' + (-v_phys) * (t - t'))| ≤ δ * |t - t'|))) := by
  intro p₀ E v_phys
  have hE_pos : 0 < E := Real.sqrt_pos.mpr (by positivity)
  have hp₀_ne : p₀ ≠ 0 := div_ne_zero hk hm.ne'
  have hE_rel : energy0 p₀ = E / m := by
    rw [energy0_def']
    have h1 : 1 + p₀ ^ 2 = (m ^ 2 + k ^ 2) / m ^ 2 := by
      dsimp only [p₀]; field_simp [hm.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hm.le]
  have hv_rel : vel0 p₀ = v_phys := by
    rw [vel0_def', ← energy0_def', hE_rel]
    dsimp only [p₀, v_phys]; field_simp [hm.ne', hE_pos.ne']
  have hE_eq : E = m * energy0 p₀ := by rw [hE_rel]; field_simp [hm.ne']
  have hk_eq : k = m * p₀ := by dsimp only [p₀]; field_simp [hm.ne']
  let δ' : ℝ := min δ (δ / m)
  have hδ' : 0 < δ' := lt_min hδ (div_pos hδ hm)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hmδ'_le : m * δ' ≤ δ := by
    calc m * δ' ≤ m * (δ / m) := mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le
      _ = δ := mul_div_cancel₀ δ hm.ne'
  obtain ⟨T_macro, hT_macro, T_star, hT_star, M_macro, hM_macro, Ω₀, hΩ₀, hmain⟩ :=
    thm_main aMinus aPlus hnorm hε hδ' hp₀_ne hσ
  let L₀ : ℝ := Ω₀ * hbar / m
  have hL₀ : 0 < L₀ := by positivity
  refine ⟨T_macro, hT_macro, T_star, by rwa [← hv_rel], M_macro, hM_macro, L₀, hL₀, fun {L} hL ↦ ?_⟩
  have hL_pos : 0 < L := hL₀.trans hL
  let w : ℝ := (m / hbar) * L
  have hw_lt : Ω₀ < w := by
    have hmul := mul_lt_mul_of_pos_left hL (div_pos hm hhbar)
    have heq : (m / hbar) * L₀ = Ω₀ := by dsimp only [L₀]; field_simp [hm.ne', hhbar.ne']
    simpa [w, heq] using hmul
  let ψ₀ := gaussianComplexPacket aMinus aPlus (L * σ) (k / hbar)
  let ψ := diracBesselSmooth (m / hbar) ψ₀
  let ψ_mac₀ := psiComplexInit aMinus aPlus w p₀ σ
  let ψ_mac := diracBesselSmooth w ψ_mac₀
  let U := spaUComplex aMinus aPlus w p₀ σ
  have hψ_sol_mac : IsMacroDiracSolution (m / hbar) ψ :=
    isMacroDiracSolution_diracBesselSmooth (m / hbar) (contDiff_gaussianComplexPacket _ _ _ _)
  have hψ_sol : IsDiracSolution hbar m ψ :=
    (isDiracSolution_iff_isMacroDiracSolution hhbar.ne' m ψ).mpr hψ_sol_mac
  have hψ0 : ψ 0 = ψ₀ := funext (diracBesselSmooth_zero (m / hbar) ψ₀)
  have hcor := (macroRescale_physical_dirac_cor hhbar hL_pos ψ).2 hψ_sol
  have hinit_scaled : ∀ s : ℝ, ψ 0 s = fun i ↦
      ((Real.sqrt L)⁻¹ : ℂ) * psiComplexInit aMinus aPlus w p₀ σ (s / L) i := fun s ↦ by
    rw [hψ0]
    exact gaussianComplexPacket_rescale hhbar hm hσ hL_pos aMinus aPlus s
  have hψ_mac_eq : ∀ t' ≥ 0, ∀ s' : ℝ, macroRescaleWave L ψ t' s' = ψ_mac t' s' := by
    intro t' ht' s'
    exact hcor.2.2.2.2 aMinus aPlus p₀ σ hinit_scaled t' ht' s'
  obtain ⟨hspa_mac, hsplit_mac⟩ := hmain hw_lt
  have hmom : spinorL2Inner ψ₀ (momentumOpSpinor hbar ψ₀) = (k : ℂ) := by
    rw [spinorL2Inner_def]
    have hrew : ∀ s : ℝ,
        starRingEnd ℂ (ψ₀ s 0) * momentumOpSpinor hbar ψ₀ s 0 +
          starRingEnd ℂ (ψ₀ s 1) * momentumOpSpinor hbar ψ₀ s 1 =
        (hbar : ℂ) * (starRingEnd ℂ (ψ₀ s 0) * momentumOpSpinor 1 ψ₀ s 0 +
          starRingEnd ℂ (ψ₀ s 1) * momentumOpSpinor 1 ψ₀ s 1) := fun s ↦ by
      rw [momentumOpSpinor_scale ψ₀ s 0, momentumOpSpinor_scale ψ₀ s 1]; ring
    simp_rw [hrew, MeasureTheory.integral_const_mul]
    rw [← spinorL2Inner_def,
      spinorL2Inner_momentumOpSpinor_gaussianComplexPacket aMinus aPlus (mul_pos hL_pos hσ)
        (k / hbar),
      hnorm, one_mul, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hhbar.ne']
  have hham : spinorL2Inner ψ₀ (diracHamiltonianOp hbar m ψ₀) =
      (((‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) * k +
        2 * m * (aMinus * starRingEnd ℂ aPlus).re : ℝ) : ℂ) := by
    rw [spinorL2Inner_def]
    have hrew : ∀ s : ℝ,
        starRingEnd ℂ (ψ₀ s 0) * diracHamiltonianOp hbar m ψ₀ s 0 +
          starRingEnd ℂ (ψ₀ s 1) * diracHamiltonianOp hbar m ψ₀ s 1 =
        (hbar : ℂ) * (starRingEnd ℂ (ψ₀ s 0) * diracHamiltonianOp 1 (m / hbar) ψ₀ s 0 +
          starRingEnd ℂ (ψ₀ s 1) * diracHamiltonianOp 1 (m / hbar) ψ₀ s 1) := fun s ↦ by
      rw [diracHamiltonianOp_scale hhbar.ne', diracHamiltonianOp_scale hhbar.ne']; ring
    simp_rw [hrew, MeasureTheory.integral_const_mul]
    rw [← spinorL2Inner_def,
      spinorL2Inner_diracHamiltonianOp_gaussianComplexPacket aMinus aPlus (mul_pos hL_pos hσ)
        (m / hbar) (k / hbar)]
    push_cast
    have hhc : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar.ne'
    field_simp [hhc]
  have hspa_phys : ∀ t ∈ Icc (L * (|v_phys| / 2 * T_macro)) (L * T_macro), ∀ s : ℝ,
      (∀ i : Fin 2, ‖(Real.sqrt L : ℂ) * ψ t s i - U (t / L) (s / L) i‖ < δ) ∧
      besselFirstZero * hbar * E < m ^ 2 * t := by
    intro t ht s
    have ht' : t / L ∈ Icc (|vel0 p₀| / 2 * T_macro) T_macro := by
      rw [hv_rel]
      exact ⟨(le_div_iff₀ hL_pos).mpr (by linarith [ht.1]),
        (div_le_iff₀ hL_pos).mpr (by linarith [ht.2])⟩
    have ht'_nn : 0 ≤ t / L := (by positivity : 0 ≤ |vel0 p₀| / 2 * T_macro).trans ht'.1
    obtain ⟨hpt, hbes⟩ := hspa_mac (t / L) ht' (s / L)
    refine ⟨fun i ↦ ?_, ?_⟩
    · have heq := congrFun (hψ_mac_eq (t / L) ht'_nn (s / L)) i
      rw [macroRescaleWave_apply, mul_div_cancel₀ _ hL_pos.ne',
        mul_div_cancel₀ _ hL_pos.ne'] at heq
      rw [heq]
      exact (hpt i).trans_le hδ'_le
    · rw [hE_rel] at hbes
      have hmul := mul_lt_mul_of_pos_right hbes (mul_pos hhbar hm)
      have hlhs : besselFirstZero * (E / m) * (hbar * m) = besselFirstZero * hbar * E := by
        field_simp [hm.ne']
      have hrhs : w * (t / L) * (hbar * m) = m ^ 2 * t := by
        dsimp only [w]; field_simp [hhbar.ne', hL_pos.ne']
      linarith
  have hψ₀_cont : Continuous (fun s ↦ diracDensity (ψ₀ s)) := by
    simp_rw [show ψ₀ = gaussianComplexPacket aMinus aPlus (L * σ) (k / hbar) from rfl,
      diracDensity_gaussianComplexPacket]
    exact continuous_const.mul ((contDiff_gaussianAmp (n := 0) (L * σ)).continuous.pow 2)
  have hscale_dens : ∀ s' : ℝ, diracDensity (ψ₀ (L * s')) = L⁻¹ * diracDensity (ψ_mac₀ s') := by
    intro s'
    have hs := gaussianComplexPacket_rescale (k := k) hhbar hm hσ hL_pos aMinus aPlus (L * s')
    rw [mul_div_cancel_left₀ s' hL_pos.ne'] at hs
    have hpt : ψ₀ (L * s') = fun i ↦ ((Real.sqrt L)⁻¹ : ℂ) * ψ_mac₀ s' i := hs
    rw [diracDensity_def, diracDensity_def, hpt]
    have hsq : ‖((Real.sqrt L)⁻¹ : ℂ)‖ ^ 2 = L⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg L), inv_pow,
        Real.sq_sqrt hL_pos.le]
    simp only [norm_mul, mul_pow, hsq]; ring
  have hmap_0T : MapsTo (fun t : ℝ ↦ t / L) (Icc 0 (L * T_macro)) (Icc 0 T_macro) := fun t ht ↦
    ⟨div_nonneg ht.1 hL_pos.le, (div_le_iff₀ hL_pos).mpr (by linarith [ht.2])⟩
  have hlift_traj : ∀ q : ℝ → ℝ, ∀ q₀ : ℝ,
      ContinuousOn q (Icc 0 T_macro) → q 0 = q₀ →
      (∀ t ∈ Icc 0 T_macro, |q t| ≤ M_macro ∧ 0 < diracDensity (ψ_mac t (q t))) →
      (∀ t ∈ Ioo 0 T_macro, HasDerivAt q (bohmVelocity (ψ_mac t (q t))) t) →
      let Q : ℝ → ℝ := fun t ↦ L * q (t / L)
      ContinuousOn Q (Icc 0 (L * T_macro)) ∧ Q 0 = L * q₀ ∧
      (∀ t ∈ Icc 0 (L * T_macro), |Q t| ≤ L * M_macro ∧ 0 < diracDensity (ψ t (Q t))) ∧
      (∀ t ∈ Ioo 0 (L * T_macro), HasDerivAt Q (bohmVelocity (ψ t (Q t))) t) := by
    intro q q₀ hq_c hq_0 hq_bd hq_d Q
    refine ⟨continuousOn_const.mul (hq_c.comp (continuousOn_id.div_const L) hmap_0T),
      by dsimp only [Q]; rw [zero_div, hq_0], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht' : t / L ∈ Icc 0 T_macro := hmap_0T ht
      obtain ⟨hbd, hdens⟩ := hq_bd (t / L) ht'
      refine ⟨?_, ?_⟩
      · dsimp only [Q]; rw [abs_mul, abs_of_pos hL_pos]
        exact mul_le_mul_of_nonneg_left hbd hL_pos.le
      · have heq := hψ_mac_eq (t / L) ht'.1 (q (t / L))
        have hdens_eq := diracDensity_macroRescaleWave hL_pos.le ψ (t / L) (q (t / L))
        rw [heq, mul_div_cancel₀ _ hL_pos.ne'] at hdens_eq
        rw [hdens_eq] at hdens
        exact (mul_pos_iff_of_pos_left hL_pos).mp hdens
    · have ht' : t / L ∈ Ioo 0 T_macro :=
        ⟨div_pos ht.1 hL_pos, (div_lt_iff₀ hL_pos).mpr (by linarith [ht.2])⟩
      have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / L) L⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' t).div_const L
      have hd := ((hq_d (t / L) ht').comp t hdiv).const_mul L
      refine hd.congr_deriv ?_
      have heq := hψ_mac_eq (t / L) ht'.1.le (q (t / L))
      have hvel_eq := bohmVelocity_macroRescaleWave hL_pos ψ (t / L) (q (t / L))
      rw [heq, mul_div_cancel₀ _ hL_pos.ne'] at hvel_eq
      change L * (bohmVelocity (ψ_mac (t / L) (q (t / L))) * L⁻¹) =
        bohmVelocity (ψ t (L * q (t / L)))
      rw [hvel_eq]; field_simp [hL_pos.ne']
  have hlift_est : ∀ q : ℝ → ℝ, ∀ {t v_mac E_mac : ℝ}, 0 ≤ t →
      |bohmVelocity (ψ_mac (t / L) (q (t / L))) - v_mac| < δ' →
      |bohmMomentumSpinor 1 (ψ_mac (t / L) (q (t / L))) - p₀| < δ' →
      |bohmEnergySpinor 1 (ψ_mac (t / L) (q (t / L))) - E_mac| < δ' →
      let Q : ℝ → ℝ := fun τ ↦ L * q (τ / L)
      |bohmVelocity (ψ t (Q t)) - v_mac| < δ ∧
      |bohmMomentumSpinor m (ψ t (Q t)) - k| < δ ∧
      |bohmEnergySpinor m (ψ t (Q t)) - m * E_mac| < δ := by
    intro q t v_mac E_mac ht_nn hv_mac hp_mac he_mac Q
    have heq := hψ_mac_eq (t / L) (div_nonneg ht_nn hL_pos.le) (q (t / L))
    have hvel_eq := bohmVelocity_macroRescaleWave hL_pos ψ (t / L) (q (t / L))
    have hmom_eq := bohmMomentumSpinor_macroRescaleWave hL_pos ψ (t / L) (q (t / L))
    have hene_eq := bohmEnergySpinor_macroRescaleWave hL_pos ψ (t / L) (q (t / L))
    rw [heq, mul_div_cancel₀ _ hL_pos.ne'] at hvel_eq hmom_eq hene_eq
    refine ⟨?_, ?_, ?_⟩
    · rw [← hvel_eq]; exact hv_mac.trans_le hδ'_le
    · rw [bohmMomentumSpinor_scale, ← hmom_eq, hk_eq, ← mul_sub, abs_mul, abs_of_pos hm]
      exact (mul_lt_mul_of_pos_left hp_mac hm).trans_le hmδ'_le
    · rw [bohmEnergySpinor_scale, ← hene_eq, ← mul_sub, abs_mul, abs_of_pos hm]
      exact (mul_lt_mul_of_pos_left he_mac hm).trans_le hmδ'_le
  have hlift_lin : ∀ q : ℝ → ℝ, ∀ {a b v_mac : ℝ},
      (∀ τ ∈ Icc a b, ∀ τ' ∈ Icc a b,
        |q τ - (q τ' + v_mac * (τ - τ'))| ≤ δ' * |τ - τ'|) →
      ∀ t ∈ Icc (L * a) (L * b), ∀ t' ∈ Icc (L * a) (L * b),
        |(L * q (t / L)) - ((L * q (t' / L)) + v_mac * (t - t'))| ≤ δ * |t - t'| := by
    intro q a b v_mac hq_lin t ht t' ht'
    have ht_mac : t / L ∈ Icc a b :=
      ⟨(le_div_iff₀ hL_pos).mpr (by linarith [ht.1]), (div_le_iff₀ hL_pos).mpr (by linarith [ht.2])⟩
    have ht'_mac : t' / L ∈ Icc a b :=
      ⟨(le_div_iff₀ hL_pos).mpr (by linarith [ht'.1]),
        (div_le_iff₀ hL_pos).mpr (by linarith [ht'.2])⟩
    have hmul := mul_le_mul_of_nonneg_left (hq_lin (t / L) ht_mac (t' / L) ht'_mac) hL_pos.le
    have hlhs : L * |q (t / L) - (q (t' / L) + v_mac * (t / L - t' / L))| =
        |(L * q (t / L)) - ((L * q (t' / L)) + v_mac * (t - t'))| := by
      rw [← abs_of_pos hL_pos, ← abs_mul, abs_of_pos hL_pos]
      congr 1; field_simp [hL_pos.ne']
    have hrhs : L * (δ' * |t / L - t' / L|) = δ' * |t - t'| := by
      rw [show t / L - t' / L = (t - t') / L by ring, abs_div, abs_of_pos hL_pos]
      field_simp [hL_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right hδ'_le (abs_nonneg _))
  refine ⟨hψ_sol, hψ0, hmom, hham, hspa_phys, ?_⟩
  rcases hsplit_mac with ⟨hcM, hcP, A, hA, qm₀, qp₀, hqm_lb, hqm_qp, hqp_ub, htyp_mac, htraj_mac⟩ |
      ⟨hcP, A, hA, htyp_mac, htraj_mac⟩ | ⟨hcM, A, hA, htyp_mac, htraj_mac⟩
  · left
    let Qm₀ : ℝ := L * qm₀
    let Qp₀ : ℝ := L * qp₀
    have hQm_lb : -A * (L * σ) < Qm₀ := by
      dsimp only [Qm₀]; nlinarith [mul_lt_mul_of_pos_left hqm_lb hL_pos]
    have hQm_Qp : Qm₀ < Qp₀ := mul_lt_mul_of_pos_left hqm_qp hL_pos
    have hQp_ub : Qp₀ < A * (L * σ) := by
      dsimp only [Qp₀]; nlinarith [mul_lt_mul_of_pos_left hqp_ub hL_pos]
    have hS_meas : MeasurableSet
        {Q₀ : ℝ | ¬ (Q₀ ∈ Ioo (-A * (L * σ)) Qm₀ ∪ Ioo Qp₀ (A * (L * σ)))} :=
      (measurableSet_Ioo.union measurableSet_Ioo).compl
    have htyp_phys : IsQuantumTypicalWithin ψ₀ ε
        (fun Q₀ ↦ Q₀ ∈ Ioo (-A * (L * σ)) Qm₀ ∪ Ioo Qp₀ (A * (L * σ))) := by
      rw [isQuantumTypicalWithin_iff']
      have hpre : (fun s' ↦ L * s') ⁻¹'
          {Q₀ : ℝ | ¬ (Q₀ ∈ Ioo (-A * (L * σ)) Qm₀ ∪ Ioo Qp₀ (A * (L * σ)))} =
          {q₀ : ℝ | ¬ (q₀ ∈ Ioo (-A * σ) qm₀ ∪ Ioo qp₀ (A * σ))} := by
        ext q₀
        simp only [mem_preimage, mem_ofPred_eq, mem_union, mem_Ioo, Qm₀, Qp₀]
        have h1 : -A * (L * σ) < L * q₀ ↔ -A * σ < q₀ := by
          rw [show -A * (L * σ) = L * (-A * σ) by ring, mul_lt_mul_iff_of_pos_left hL_pos]
        have h2 : L * q₀ < L * qm₀ ↔ q₀ < qm₀ := mul_lt_mul_iff_of_pos_left hL_pos
        have h3 : L * qp₀ < L * q₀ ↔ qp₀ < q₀ := mul_lt_mul_iff_of_pos_left hL_pos
        have h4 : L * q₀ < A * (L * σ) ↔ q₀ < A * σ := by
          rw [show A * (L * σ) = L * (A * σ) by ring, mul_lt_mul_iff_of_pos_left hL_pos]
        rw [h1, h2, h3, h4]
      rw [quantumEquilibriumMeasure_rescale hL_pos hψ₀_cont hscale_dens hS_meas, hpre]
      exact htyp_mac
    refine ⟨hcM, hcP, A, hA, Qm₀, Qp₀, hQm_lb, hQm_Qp, hQp_ub, htyp_phys, fun Q₀ hQ₀ ↦ ?_⟩
    let q₀ : ℝ := Q₀ / L
    have hq₀ : q₀ ∈ Ioo (-A * σ) qm₀ ∪ Ioo qp₀ (A * σ) := by
      rcases hQ₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; refine ⟨(lt_div_iff₀ hL_pos).mpr (by linarith), (div_lt_iff₀ hL_pos).mpr ?_⟩
        simpa [Qm₀, mul_comm qm₀ L] using h2
      · right; refine ⟨(lt_div_iff₀ hL_pos).mpr ?_, (div_lt_iff₀ hL_pos).mpr (by linarith)⟩
        simpa [Qp₀, mul_comm qp₀ L] using h1
    have hsgn_iff : Qp₀ < Q₀ ↔ qp₀ < q₀ := by
      dsimp only [q₀, Qp₀]; rw [lt_div_iff₀ hL_pos, mul_comm]
    obtain ⟨⟨hq_c, hq_0, hq_bd, hq_d⟩, _, hq_as, hq_lin⟩ := htraj_mac q₀ hq₀
    let q := bohmTrajectory ψ_mac M_macro T_macro 0 q₀
    let Q : ℝ → ℝ := fun t ↦ L * q (t / L)
    obtain ⟨hQ_c, hQ_0, hQ_bd, hQ_d⟩ := hlift_traj q q₀ hq_c hq_0 hq_bd hq_d
    rw [show L * q₀ = Q₀ by dsimp only [q₀]; exact mul_div_cancel₀ _ hL_pos.ne'] at hQ_0
    have hsgn_eq : (if Qp₀ < Q₀ then (1 : ℝ) else -1) = if qp₀ < q₀ then 1 else -1 := by
      simp only [hsgn_iff]
    have hEsgn_eq : (if 0 < k * (if Qp₀ < Q₀ then (1 : ℝ) else -1) then (1 : ℝ) else -1) =
        if 0 < p₀ * (if qp₀ < q₀ then 1 else -1) then 1 else -1 := by
      simp only [hsgn_eq, hk_eq, mul_assoc, mul_pos_iff_of_pos_left hm]
    refine ⟨Q, hQ_c, hQ_0, hQ_bd, hQ_d, fun t ht ↦ ?_, fun t ht t' ht' ↦ ?_⟩
    · have ht' : t / L ∈ Icc T_star T_macro :=
        ⟨(le_div_iff₀ hL_pos).mpr (by linarith [ht.1]),
          (div_le_iff₀ hL_pos).mpr (by linarith [ht.2])⟩
      have ht_nn : 0 ≤ t := by
        have hv_nn : 0 ≤ L * (|v_phys| / 2 * T_macro) := by positivity
        have hts : L * (|v_phys| / 2 * T_macro) ≤ L * T_star :=
          mul_le_mul_of_nonneg_left (by rw [← hv_rel]; exact hT_star.1.le) hL_pos.le
        exact hv_nn.trans (hts.trans ht.1)
      obtain ⟨hv_mac, hp_mac, he_mac⟩ := hq_as (t / L) ht'
      have hest := hlift_est q ht_nn hv_mac hp_mac he_mac
      rw [hEsgn_eq, hsgn_eq, ← hv_rel, hE_eq]
      simpa only [mul_left_comm] using hest
    · simpa only [hsgn_eq, ← hv_rel] using hlift_lin q hq_lin t ht t' ht'
  · right; left
    have hS_meas : MeasurableSet {Q₀ : ℝ | ¬ (Q₀ ∈ Ioo (-A * (L * σ)) (A * (L * σ)))} :=
      measurableSet_Ioo.compl
    have htyp_phys : IsQuantumTypicalWithin ψ₀ ε
        (fun Q₀ ↦ Q₀ ∈ Ioo (-A * (L * σ)) (A * (L * σ))) := by
      rw [isQuantumTypicalWithin_iff']
      have hpre : (fun s' ↦ L * s') ⁻¹' {Q₀ : ℝ | ¬ (Q₀ ∈ Ioo (-A * (L * σ)) (A * (L * σ)))} =
          {q₀ : ℝ | ¬ (q₀ ∈ Ioo (-A * σ) (A * σ))} := by
        ext q₀
        simp only [mem_preimage, mem_ofPred_eq, mem_Ioo]
        have h1 : -A * (L * σ) < L * q₀ ↔ -A * σ < q₀ := by
          rw [show -A * (L * σ) = L * (-A * σ) by ring, mul_lt_mul_iff_of_pos_left hL_pos]
        have h4 : L * q₀ < A * (L * σ) ↔ q₀ < A * σ := by
          rw [show A * (L * σ) = L * (A * σ) by ring, mul_lt_mul_iff_of_pos_left hL_pos]
        rw [h1, h4]
      rw [quantumEquilibriumMeasure_rescale hL_pos hψ₀_cont hscale_dens hS_meas, hpre]
      exact htyp_mac
    refine ⟨hcP, A, hA, htyp_phys, fun Q₀ hQ₀ ↦ ?_⟩
    let q₀ : ℝ := Q₀ / L
    have hq₀ : q₀ ∈ Ioo (-A * σ) (A * σ) :=
      ⟨(lt_div_iff₀ hL_pos).mpr (by linarith [hQ₀.1]),
        (div_lt_iff₀ hL_pos).mpr (by linarith [hQ₀.2])⟩
    obtain ⟨⟨hq_c, hq_0, hq_bd, hq_d⟩, hq_as, hq_lin⟩ := htraj_mac q₀ hq₀
    let q := bohmTrajectory ψ_mac M_macro T_macro 0 q₀
    let Q : ℝ → ℝ := fun t ↦ L * q (t / L)
    obtain ⟨hQ_c, hQ_0, hQ_bd, hQ_d⟩ := hlift_traj q q₀ hq_c hq_0 hq_bd hq_d
    rw [show L * q₀ = Q₀ by dsimp only [q₀]; exact mul_div_cancel₀ _ hL_pos.ne'] at hQ_0
    refine ⟨Q, hQ_c, hQ_0, hQ_bd, hQ_d, fun t ht ↦ ?_, fun t ht t' ht' ↦ ?_⟩
    · have ht' : t / L ∈ Icc 0 T_macro := hmap_0T ht
      obtain ⟨hv_mac, hp_mac, he_mac⟩ := hq_as (t / L) ht'
      have hest := hlift_est q ht.1 hv_mac hp_mac he_mac
      rwa [← hv_rel, hE_eq]
    · simpa only [← hv_rel, mul_zero] using
        hlift_lin q hq_lin t (by rwa [mul_zero]) t' (by rwa [mul_zero])
  · right; right
    have hS_meas : MeasurableSet {Q₀ : ℝ | ¬ (Q₀ ∈ Ioo (-A * (L * σ)) (A * (L * σ)))} :=
      measurableSet_Ioo.compl
    have htyp_phys : IsQuantumTypicalWithin ψ₀ ε
        (fun Q₀ ↦ Q₀ ∈ Ioo (-A * (L * σ)) (A * (L * σ))) := by
      rw [isQuantumTypicalWithin_iff']
      have hpre : (fun s' ↦ L * s') ⁻¹' {Q₀ : ℝ | ¬ (Q₀ ∈ Ioo (-A * (L * σ)) (A * (L * σ)))} =
          {q₀ : ℝ | ¬ (q₀ ∈ Ioo (-A * σ) (A * σ))} := by
        ext q₀
        simp only [mem_preimage, mem_ofPred_eq, mem_Ioo]
        have h1 : -A * (L * σ) < L * q₀ ↔ -A * σ < q₀ := by
          rw [show -A * (L * σ) = L * (-A * σ) by ring, mul_lt_mul_iff_of_pos_left hL_pos]
        have h4 : L * q₀ < A * (L * σ) ↔ q₀ < A * σ := by
          rw [show A * (L * σ) = L * (A * σ) by ring, mul_lt_mul_iff_of_pos_left hL_pos]
        rw [h1, h4]
      rw [quantumEquilibriumMeasure_rescale hL_pos hψ₀_cont hscale_dens hS_meas, hpre]
      exact htyp_mac
    refine ⟨hcM, A, hA, htyp_phys, fun Q₀ hQ₀ ↦ ?_⟩
    let q₀ : ℝ := Q₀ / L
    have hq₀ : q₀ ∈ Ioo (-A * σ) (A * σ) :=
      ⟨(lt_div_iff₀ hL_pos).mpr (by linarith [hQ₀.1]),
        (div_lt_iff₀ hL_pos).mpr (by linarith [hQ₀.2])⟩
    obtain ⟨⟨hq_c, hq_0, hq_bd, hq_d⟩, hq_as, hq_lin⟩ := htraj_mac q₀ hq₀
    let q := bohmTrajectory ψ_mac M_macro T_macro 0 q₀
    let Q : ℝ → ℝ := fun t ↦ L * q (t / L)
    obtain ⟨hQ_c, hQ_0, hQ_bd, hQ_d⟩ := hlift_traj q q₀ hq_c hq_0 hq_bd hq_d
    rw [show L * q₀ = Q₀ by dsimp only [q₀]; exact mul_div_cancel₀ _ hL_pos.ne'] at hQ_0
    refine ⟨Q, hQ_c, hQ_0, hQ_bd, hQ_d, fun t ht ↦ ?_, fun t ht t' ht' ↦ ?_⟩
    · have ht' : t / L ∈ Icc 0 T_macro := hmap_0T ht
      obtain ⟨hv_mac, hp_mac, he_mac⟩ := hq_as (t / L) ht'
      have hest := hlift_est q ht.1 hv_mac hp_mac he_mac
      rwa [hv_rel, show m * (-energy0 p₀) = -E by rw [hE_eq]; ring] at hest
    · simpa only [← hv_rel, mul_zero] using
        hlift_lin q hq_lin t (by rwa [mul_zero]) t' (by rwa [mul_zero])

/-- Specialization of `thm_main_physical` to the chiral-basis initial packet `(aMinus, aPlus) =
(1, 0)`, which always exhibits two-packet splitting (`eigenAmpMinus ≠ 0` and `eigenAmpPlus ≠ 0`).
-/
theorem thm_main_chiral_pos_physical {hbar m k σ ε δ : ℝ} (hhbar : 0 < hbar) (hm : 0 < m)
    (hk : k ≠ 0) (hσ : 0 < σ) (hε : 0 < ε) (hδ : 0 < δ) :
    let p₀ := k / m
    let E := Real.sqrt (m ^ 2 + k ^ 2)
    let v_phys := k / E
    ∃ T_macro > 0, ∃ T_star ∈ Ioo (|v_phys| / 2 * T_macro) T_macro, ∃ M_macro > 0,
      ∃ L₀ > 0, ∀ {L : ℝ}, L₀ < L →
        let w := (m / hbar) * L
        let ψ₀ := gaussianComplexPacket 1 0 (L * σ) (k / hbar)
        let ψ := diracBesselSmooth (m / hbar) ψ₀
        let U := spaUPos w p₀ σ
        IsDiracSolution hbar m ψ ∧ ψ 0 = ψ₀ ∧
        spinorL2Inner ψ₀ (momentumOpSpinor hbar ψ₀) = (k : ℂ) ∧
        spinorL2Inner ψ₀ (diracHamiltonianOp hbar m ψ₀) = (k : ℂ) ∧
        (∀ t ∈ Icc (L * (|v_phys| / 2 * T_macro)) (L * T_macro), ∀ s : ℝ,
          (∀ i : Fin 2, ‖(Real.sqrt L : ℂ) * ψ t s i - U (t / L) (s / L) i‖ < δ) ∧
          besselFirstZero * hbar * E < m ^ 2 * t) ∧
        ∃ A > 0, ∃ Qm₀ Qp₀ : ℝ, -A * (L * σ) < Qm₀ ∧ Qm₀ < Qp₀ ∧ Qp₀ < A * (L * σ) ∧
          IsQuantumTypicalWithin ψ₀ ε
            (fun Q₀ ↦ Q₀ ∈ Ioo (-A * (L * σ)) Qm₀ ∪ Ioo Qp₀ (A * (L * σ))) ∧
          ∀ Q₀ ∈ Ioo (-A * (L * σ)) Qm₀ ∪ Ioo Qp₀ (A * (L * σ)),
            let sgn_Q : ℝ := if Qp₀ < Q₀ then 1 else -1
            let E_sgn : ℝ := if 0 < k * sgn_Q then 1 else -1
            ∃ Q : ℝ → ℝ, ContinuousOn Q (Icc 0 (L * T_macro)) ∧ Q 0 = Q₀ ∧
              (∀ t ∈ Icc 0 (L * T_macro), |Q t| ≤ L * M_macro ∧ 0 < diracDensity (ψ t (Q t))) ∧
              (∀ t ∈ Ioo 0 (L * T_macro), HasDerivAt Q (bohmVelocity (ψ t (Q t))) t) ∧
              (∀ t ∈ Icc (L * T_star) (L * T_macro),
                |bohmVelocity (ψ t (Q t)) - sgn_Q * (|v_phys|)| < δ ∧
                |bohmMomentumSpinor m (ψ t (Q t)) - k| < δ ∧
                |bohmEnergySpinor m (ψ t (Q t)) - E_sgn * E| < δ) ∧
              (∀ t ∈ Icc (L * T_star) (L * T_macro), ∀ t' ∈ Icc (L * T_star) (L * T_macro),
                |Q t - (Q t' + sgn_Q * (|v_phys|) * (t - t'))| ≤ δ * |t - t'|) := by
  intro p₀ E v_phys
  have hnorm : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by norm_num
  obtain ⟨T_macro, hT_macro, T_star, hT_star, M_macro, hM_macro, L₀, hL₀, hmain⟩ :=
    thm_main_physical (1 : ℂ) (0 : ℂ) hnorm hhbar hm hk hσ hε hδ
  refine ⟨T_macro, hT_macro, T_star, hT_star, M_macro, hM_macro, L₀, hL₀, fun {L} hL ↦ ?_⟩
  obtain ⟨hsol, h0, hmom, hham, hspa, hsplit⟩ := hmain hL
  have hham' : spinorL2Inner (gaussianComplexPacket 1 0 (L * σ) (k / hbar))
      (diracHamiltonianOp hbar m (gaussianComplexPacket 1 0 (L * σ) (k / hbar))) = (k : ℂ) := by
    simpa using hham
  have hE := energy0_pos p₀
  have hlt : -energy0 p₀ < p₀ ∧ p₀ < energy0 p₀ := abs_lt.mp (by
    rw [← Real.sqrt_sq_eq_abs p₀, energy0_def']
    exact Real.sqrt_lt_sqrt (sq_nonneg p₀) (by linarith))
  have hcM : eigenAmpMinus 1 0 p₀ ≠ 0 := by
    change (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * 1 + (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * 0 ≠ 0
    rw [mul_one, mul_zero, add_zero]
    exact Complex.ofReal_ne_zero.mpr fun h0 ↦ by
      have hsq : Real.cos (thetaPos 1 p₀ / 2) ^ 2 = 0 := by rw [h0]; norm_num
      rw [cos_half_thetaPos_one_sq] at hsq
      have hpos : 0 < (energy0 p₀ + p₀) / (2 * energy0 p₀) := div_pos (by linarith) (by positivity)
      linarith
  have hcP : eigenAmpPlus 1 0 p₀ ≠ 0 := by
    change (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * 1 - (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * 0 ≠ 0
    rw [mul_one, mul_zero, sub_zero]
    exact Complex.ofReal_ne_zero.mpr fun h0 ↦ by
      have hsq : Real.sin (thetaPos 1 p₀ / 2) ^ 2 = 0 := by rw [h0]; norm_num
      rw [sin_half_thetaPos_one_sq] at hsq
      have hpos : 0 < (energy0 p₀ - p₀) / (2 * energy0 p₀) := div_pos (by linarith) (by positivity)
      linarith
  rcases hsplit with ⟨_, _, htwo⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
  · have hU : spaUPos ((m / hbar) * L) p₀ σ =
        spaUComplex 1 0 ((m / hbar) * L) p₀ σ :=
      funext fun t ↦ funext fun s ↦ spaUPos_eq_spaUComplex _ p₀ σ t s
    refine ⟨hsol, h0, hmom, hham', ?_, htwo⟩
    simpa only [hU] using hspa
  · exact absurd hbad hcP
  · exact absurd hbad hcM

/-- Concrete unconditional non-vacuous witness inhabiting `thm_main_physical` (via
`thm_main_chiral_pos_physical`) at `aMinus = 1`, `aPlus = 0`, `hbar = 1`, `m = 1`, `k = 1`,
`σ = 1`, `ε = 1 / 2`, `δ = 1 / 4`, together with an explicit scale `L = L₀ + 1 > L₀`, an existing
initial position `Q₀` in the splitting annulus, and its Bohmian trajectory `Q`. -/
theorem nonvacuity_dirac_main_witness :
    let v_phys : ℝ := 1 / Real.sqrt 2
    ∃ T_macro > 0, ∃ T_star ∈ Ioo (v_phys / 2 * T_macro) T_macro, ∃ M_macro > 0, ∃ L > 0,
      let ψ₀ := gaussianComplexPacket 1 0 L 1
      let ψ := diracBesselSmooth 1 ψ₀
      let U := spaUPos L 1 1
      IsDiracSolution 1 1 ψ ∧ ψ 0 = ψ₀ ∧
      spinorL2Inner ψ₀ (momentumOpSpinor 1 ψ₀) = 1 ∧
      spinorL2Inner ψ₀ (diracHamiltonianOp 1 1 ψ₀) = 1 ∧
      (∀ t ∈ Icc (L * (v_phys / 2 * T_macro)) (L * T_macro), ∀ s : ℝ,
        (∀ i : Fin 2, ‖(Real.sqrt L : ℂ) * ψ t s i - U (t / L) (s / L) i‖ < 1 / 4) ∧
        besselFirstZero * Real.sqrt 2 < t) ∧
      ∃ A > 0, ∃ Qm₀ Qp₀ : ℝ, -A * L < Qm₀ ∧ Qm₀ < Qp₀ ∧ Qp₀ < A * L ∧
        IsQuantumTypicalWithin ψ₀ (1 / 2) (fun Q₀ ↦ Q₀ ∈ Ioo (-A * L) Qm₀ ∪ Ioo Qp₀ (A * L)) ∧
        ∃ Q₀ ∈ Ioo (-A * L) Qm₀ ∪ Ioo Qp₀ (A * L),
          let sgn_Q : ℝ := if Qp₀ < Q₀ then 1 else -1
          ∃ Q : ℝ → ℝ, ContinuousOn Q (Icc 0 (L * T_macro)) ∧ Q 0 = Q₀ ∧
            (∀ t ∈ Icc 0 (L * T_macro), |Q t| ≤ L * M_macro ∧ 0 < diracDensity (ψ t (Q t))) ∧
            (∀ t ∈ Ioo 0 (L * T_macro), HasDerivAt Q (bohmVelocity (ψ t (Q t))) t) ∧
            (∀ t ∈ Icc (L * T_star) (L * T_macro),
              |bohmVelocity (ψ t (Q t)) - sgn_Q * v_phys| < 1 / 4 ∧
              |bohmMomentumSpinor 1 (ψ t (Q t)) - 1| < 1 / 4 ∧
              |bohmEnergySpinor 1 (ψ t (Q t)) - sgn_Q * Real.sqrt 2| < 1 / 4) ∧
            (∀ t ∈ Icc (L * T_star) (L * T_macro), ∀ t' ∈ Icc (L * T_star) (L * T_macro),
              |Q t - (Q t' + sgn_Q * v_phys * (t - t'))| ≤ (1 / 4) * |t - t'|) := by
  intro v_phys
  obtain ⟨T_macro, hT_macro, T_star, hT_star, M_macro, hM_macro, L₀, hL₀, hmain⟩ :=
    thm_main_chiral_pos_physical (hbar := 1) (m := 1) (k := 1) (σ := 1) (ε := 1 / 2) (δ := 1 / 4)
      one_pos one_pos one_ne_zero one_pos (by norm_num) (by norm_num)
  have h12 : (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 2 := by norm_num
  have hv_eq : |1 / Real.sqrt ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2)| = v_phys := by
    rw [h12, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two))]
  have hv_eq2 : |1 / Real.sqrt (1 + 1)| = v_phys := by
    rw [one_add_one_eq_two, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two))]
  rw [hv_eq] at hT_star
  let L : ℝ := L₀ + 1
  have hL_gt : L₀ < L := by linarith
  have hL_pos : 0 < L := lt_trans hL₀ hL_gt
  obtain ⟨hsol, h0, hmom, hham, hspa, A, hA, Qm₀, Qp₀, hQm_lb, hQm_Qp, hQp_ub, htyp, htraj⟩ :=
    hmain hL_gt
  simp only [div_one, mul_one, one_mul, one_pow] at hsol h0 hmom hham hspa hQm_lb hQp_ub
  simp only [div_one, mul_one, one_mul, one_pow] at htyp htraj
  rw [one_add_one_eq_two] at hspa
  rw [abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two))] at hspa
  have hex : ∃ Q₀ : ℝ, Q₀ ∈ Ioo (-A * L) Qm₀ ∪ Ioo Qp₀ (A * L) := by
    by_contra! hempty
    have hset : {Q₀ : ℝ | ¬ (Q₀ ∈ Ioo (-A * L) Qm₀ ∪ Ioo Qp₀ (A * L))} = Set.univ := by
      ext Q₀; exact iff_true_intro (hempty Q₀)
    have huniv : quantumEquilibriumMeasure (gaussianComplexPacket 1 0 L 1) Set.univ = 1 := by
      rw [quantumEquilibriumMeasure_def', withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      simp_rw [diracDensity_gaussianComplexPacket]
      simp only [norm_one, one_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, one_mul]
      have hint : Integrable (fun s : ℝ ↦ gaussianAmp L s ^ 2) := by
        simp_rw [gaussianAmp_sq_eq_gaussianPDFReal hL_pos]
        exact ProbabilityTheory.integrable_gaussianPDFReal 0 ⟨L ^ 2, sq_nonneg L⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
        integral_gaussianAmp_sq hL_pos, ENNReal.ofReal_one]
    have hbad : (1 : ENNReal) < ENNReal.ofReal (1 / 2) := by
      rw [isQuantumTypicalWithin_iff', hset, huniv] at htyp; exact htyp
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hbad
    norm_num at hbad
  obtain ⟨Q₀, hQ₀⟩ := hex
  obtain ⟨Q, hQc, hQ0, hQbd, hQd, hQas, hQlin⟩ := htraj Q₀ hQ₀
  refine ⟨T_macro, hT_macro, T_star, hT_star, M_macro, hM_macro, L, hL_pos,
    hsol, h0, hmom, hham, hspa, A, hA, Qm₀, Qp₀, hQm_lb, hQm_Qp, hQp_ub, htyp, Q₀, hQ₀,
    Q, hQc, hQ0, hQbd, hQd, fun t ht ↦ ?_, fun t ht t' ht' ↦ ?_⟩
  · obtain ⟨hv, hp, he⟩ := hQas t ht
    rw [hv_eq2] at hv
    rw [one_add_one_eq_two] at he
    have he_sgn : (if 0 < if Qp₀ < Q₀ then (1 : ℝ) else -1 then (1 : ℝ) else -1) =
        if Qp₀ < Q₀ then 1 else -1 := by
      by_cases hq : Qp₀ < Q₀ <;> simp [hq]
    rw [he_sgn] at he
    exact ⟨hv, hp, he⟩
  · simpa only [hv_eq2] using hQlin t ht t' ht'

end Papers.arxiv_2512_21423
