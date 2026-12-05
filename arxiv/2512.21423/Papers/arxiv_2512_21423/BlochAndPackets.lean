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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dirac Plane-Wave Eigenspinors, Spinor Gaussian Packets, and Operator Expectations

Complete proofs for 1D massive Dirac plane-wave eigenspinors, Gaussian spinor wave packets,
quantum equilibrium measures, and momentum and Hamiltonian operator expectations (§2.3–§2.4 & §3.1)
of `arXiv:2512.21423v2`, together with the square-root energy-packet identities and counterexamples
for the literal $\arctan(m/k)$ branch choice.

## Main declarations

- `momentumOpSpinor_energyPlaneWavePos`, `momentumOpSpinor_energyPlaneWaveNeg`,
  `diracHamiltonianOp_energyPlaneWavePos`, `diracHamiltonianOp_energyPlaneWaveNeg`,
  `diracHamiltonianOp_energyPlaneWavePosLiteral_eval`,
  `diracHamiltonianOp_energyPlaneWavePosLiteral_ne`,
  `diracHamiltonianOp_energyPlaneWavePosLiteral_of_neg`,
  `diracHamiltonianOp_energyPlaneWavePosLiteral_ne_of_neg`
- `gaussianAmp_sq_eq_gaussianPDFReal`, `integral_gaussianAmp_sq`,
  `energyPacketPos_eq_sqrt`, `energyPacketNeg_eq_sqrt`, `psiMixedInit_eq_psiComplexInit`
- `diracDensity_gaussianSpinorPacket`, `quantumEquilibriumMeasure_gaussianSpinorPacket`,
  `spinorL2Inner_gaussianSpinorPacket_self`, `spinorL2Inner_momentumOpSpinor_gaussianSpinorPacket`,
  `spinorL2Inner_diracHamiltonianOp_gaussianSpinorPacket`
- `diracDensity_gaussianComplexPacket`, `diracDensity_psiComplexInit`,
  `quantumEquilibriumMeasure_gaussianComplexPacket`, `quantumEquilibriumMeasure_psiComplexInit`,
  `spinorL2Inner_gaussianComplexPacket_self`, `spinorL2Inner_psiComplexInit_self`,
  `spinorL2Inner_momentumOpSpinor_gaussianComplexPacket`,
  `spinorL2Inner_momentumOpSpinor_psiComplexInit`,
  `spinorL2Inner_diracHamiltonianOp_gaussianComplexPacket`,
  `spinorL2Inner_diracHamiltonianOp_psiComplexInit`
- `spinorL2Inner_diracHamiltonianOp_energyPacketPos`,
  `spinorL2Inner_diracHamiltonianOp_energyPacketNeg`

## Source correspondence & notes

- `nptz_arxiv.tex` (`arXiv:2512.21423v2`), §2.2–§2.4 & §3.1:
  `\label{eq:POperator}` (l. 196), `\label{eq:ExpValP}` (l. 200), `\label{Schro}` (l. 204),
  `\label{Gaussiandata}` (ll. 209–214), `\label{def:Phik}` (ll. 233–238), `\label{def:Thetak}`
  (ll. 240–243), `\label{posen}` (ll. 274–276), `\label{negen}` (ll. 277–279), `\label{init}`
  (ll. 289–292), `\label{initmixed}` (l. 350), and `\label{cond:f}` (l. 368).
- In `\label{def:Thetak}` (`nptz_arxiv.tex:240–243`), $\Theta_{+,k} := \arctan(m/k)$ gives negative
  eigenvalue $-\sqrt{k^2 + m^2}$ for $k < 0 < m$
  (`diracHamiltonianOp_energyPlaneWavePosLiteral_eval`, `_ne`, `_of_neg`, `_ne_of_neg`); `thetaPos`
  repairs this with $\arccos(k / \sqrt{k^2 + m^2}) \in [0, \pi]$
  (`diracHamiltonianOp_energyPlaneWavePos`).
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Real Topology

private lemma quantumEquilibriumMeasure_def (ψ₀ : ℝ → Fin 2 → ℂ) :
    quantumEquilibriumMeasure ψ₀ =
      MeasureTheory.volume.withDensity fun s ↦ ENNReal.ofReal (diracDensity (ψ₀ s)) := rfl

private lemma integral_ofReal_complex (f : ℝ → ℝ) :
    (∫ s : ℝ, ((f s : ℝ) : ℂ)) = ((∫ s : ℝ, f s : ℝ) : ℂ) :=
  Complex.ofRealLI.integral_comp_comm (μ := volume) f

/-! ### 1. Plane-Wave Eigenspinors and Arctan Branch Counterexample (§2.4) -/

private lemma momentumOp_planeWave_const (k : ℝ) (c : ℂ) (s : ℝ) :
    momentumOp 1 (fun x ↦ Complex.exp (I * (k : ℂ) * (x : ℂ)) * c) s =
      (k : ℂ) * (Complex.exp (I * (k : ℂ) * (s : ℂ)) * c) := by
  rw [momentumOp_def, Complex.ofReal_one]
  have hlin : HasDerivAt (fun x : ℝ ↦ I * (k : ℂ) * (x : ℂ)) (I * (k : ℂ)) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (I * (k : ℂ))
  rw [(hlin.cexp.mul_const c).deriv]
  linear_combination -((k : ℂ) * Complex.exp (I * (k : ℂ) * (s : ℂ)) * c) * I_sq

/-- `energyPlaneWavePos m k` is an eigenfunction of `momentumOpSpinor 1` with eigenvalue $k$. -/
theorem momentumOpSpinor_energyPlaneWavePos (m k s : ℝ) :
    momentumOpSpinor 1 (energyPlaneWavePos m k) s = (k : ℂ) • energyPlaneWavePos m k s := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, momentumOpSpinor_apply, energyPlaneWavePos_zero, Pi.smul_apply,
      smul_eq_mul, momentumOp_planeWave_const]
  · simp only [Fin.mk_one, momentumOpSpinor_apply, energyPlaneWavePos_one, Pi.smul_apply,
      smul_eq_mul, momentumOp_planeWave_const]

/-- `energyPlaneWaveNeg m k` is an eigenfunction of `momentumOpSpinor 1` with eigenvalue $k$. -/
theorem momentumOpSpinor_energyPlaneWaveNeg (m k s : ℝ) :
    momentumOpSpinor 1 (energyPlaneWaveNeg m k) s = (k : ℂ) • energyPlaneWaveNeg m k s := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, momentumOpSpinor_apply, energyPlaneWaveNeg_zero, Pi.smul_apply,
      smul_eq_mul, momentumOp_planeWave_const]
  · simp only [Fin.mk_one, momentumOpSpinor_apply, energyPlaneWaveNeg_one, Pi.smul_apply,
      smul_eq_mul, momentumOp_planeWave_const]

private lemma cos_thetaPos {m : ℝ} (hm : 0 < m) (k : ℝ) :
    Real.cos (thetaPos m k) = k / Real.sqrt (k ^ 2 + m ^ 2) := by
  rw [thetaPos_def]
  have hE : 0 < Real.sqrt (k ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |k| ≤ Real.sqrt (k ^ 2 + m ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m])
  exact Real.cos_arccos (by rw [le_div_iff₀ hE]; linarith [neg_abs_le k])
    (by rw [div_le_iff₀ hE]; linarith [le_abs_self k])

private lemma sin_thetaPos {m : ℝ} (hm : 0 < m) (k : ℝ) :
    Real.sin (thetaPos m k) = m / Real.sqrt (k ^ 2 + m ^ 2) := by
  rw [thetaPos_def, Real.sin_arccos]
  have hpos : 0 < k ^ 2 + m ^ 2 := by positivity
  rw [show 1 - (k / Real.sqrt (k ^ 2 + m ^ 2)) ^ 2 = m ^ 2 / (k ^ 2 + m ^ 2) by
    rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring,
    Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le]

private lemma half_angle_eigen (k m Θ lam : ℝ) (hk : k = lam * Real.cos Θ)
    (hm : m = lam * Real.sin Θ) :
    k * Real.cos (Θ / 2) + m * Real.sin (Θ / 2) = lam * Real.cos (Θ / 2) ∧
      m * Real.cos (Θ / 2) - k * Real.sin (Θ / 2) = lam * Real.sin (Θ / 2) := by
  have hc2 : Real.cos Θ = 2 * Real.cos (Θ / 2) ^ 2 - 1 := by
    conv_lhs => rw [show Θ = 2 * (Θ / 2) by ring, Real.cos_two_mul]
  have hs2 : Real.sin Θ = 2 * Real.sin (Θ / 2) * Real.cos (Θ / 2) := by
    conv_lhs => rw [show Θ = 2 * (Θ / 2) by ring, Real.sin_two_mul]
  rw [hk, hm, hc2, hs2]
  exact ⟨by linear_combination 2 * lam * Real.cos (Θ / 2) * Real.cos_sq_add_sin_sq (Θ / 2), by ring⟩

/-- For $m > 0$ and all $k \in \mathbb{R}$, `energyPlaneWavePos m k` is an eigenfunction of
`diracHamiltonianOp 1 m` with eigenvalue $+\sqrt{k^2 + m^2}$. -/
theorem diracHamiltonianOp_energyPlaneWavePos {m : ℝ} (hm : 0 < m) (k s : ℝ) :
    diracHamiltonianOp 1 m (energyPlaneWavePos m k) s =
      (Real.sqrt (k ^ 2 + m ^ 2) : ℂ) • energyPlaneWavePos m k s := by
  let E := Real.sqrt (k ^ 2 + m ^ 2)
  have hE : E ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hk : k = E * Real.cos (thetaPos m k) := by
    have hc := cos_thetaPos hm k; field_simp [E, hE] at hc; linarith
  have hm_eq : m = E * Real.sin (thetaPos m k) := by
    have hs := sin_thetaPos hm k; field_simp [E, hE] at hs; linarith
  obtain ⟨hr0, hr1⟩ := half_angle_eigen k m (thetaPos m k) E hk hm_eq
  ext i; fin_cases i
  · simp only [Fin.zero_eta, diracHamiltonianOp_zero, energyPlaneWavePos_zero,
      energyPlaneWavePos_one, momentumOp_planeWave_const, Pi.smul_apply, smul_eq_mul]
    have hc : (k : ℂ) * (Real.cos (thetaPos m k / 2) : ℂ) +
        (m : ℂ) * (Real.sin (thetaPos m k / 2) : ℂ) =
        (E : ℂ) * (Real.cos (thetaPos m k / 2) : ℂ) := by exact_mod_cast hr0
    linear_combination Complex.exp (I * (k : ℂ) * (s : ℂ)) * hc
  · simp only [Fin.mk_one, diracHamiltonianOp_one, energyPlaneWavePos_zero,
      energyPlaneWavePos_one, momentumOp_planeWave_const, Pi.smul_apply, smul_eq_mul]
    have hc : (m : ℂ) * (Real.cos (thetaPos m k / 2) : ℂ) -
        (k : ℂ) * (Real.sin (thetaPos m k / 2) : ℂ) =
        (E : ℂ) * (Real.sin (thetaPos m k / 2) : ℂ) := by exact_mod_cast hr1
    linear_combination Complex.exp (I * (k : ℂ) * (s : ℂ)) * hc

/-- For $m > 0$ and all $k \in \mathbb{R}$, `energyPlaneWaveNeg m k` is an eigenfunction of
`diracHamiltonianOp 1 m` with eigenvalue $-\sqrt{k^2 + m^2}$. -/
theorem diracHamiltonianOp_energyPlaneWaveNeg {m : ℝ} (hm : 0 < m) (k s : ℝ) :
    diracHamiltonianOp 1 m (energyPlaneWaveNeg m k) s =
      -(Real.sqrt (k ^ 2 + m ^ 2) : ℂ) • energyPlaneWaveNeg m k s := by
  let E := Real.sqrt (k ^ 2 + m ^ 2)
  have hE : E ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hk : k = (-E) * Real.cos (thetaNeg m k) := by
    have hc := cos_thetaPos hm k; rw [thetaNeg_def, Real.cos_pi_sub]
    field_simp [E, hE] at hc; linarith
  have hm_eq : -m = (-E) * Real.sin (thetaNeg m k) := by
    have hs := sin_thetaPos hm k; rw [thetaNeg_def, Real.sin_pi_sub]
    field_simp [E, hE] at hs; linarith
  obtain ⟨hr0, hr1⟩ := half_angle_eigen k (-m) (thetaNeg m k) (-E) hk hm_eq
  ext i; fin_cases i
  · simp only [Fin.zero_eta, diracHamiltonianOp_zero, energyPlaneWaveNeg_zero,
      energyPlaneWaveNeg_one, momentumOp_planeWave_const, Pi.smul_apply, smul_eq_mul]
    have hc : (k : ℂ) * (Real.cos (thetaNeg m k / 2) : ℂ) -
        (m : ℂ) * (Real.sin (thetaNeg m k / 2) : ℂ) =
        -(E : ℂ) * (Real.cos (thetaNeg m k / 2) : ℂ) := by exact_mod_cast (by linarith : _ = _)
    linear_combination Complex.exp (I * (k : ℂ) * (s : ℂ)) * I * hc
  · simp only [Fin.mk_one, diracHamiltonianOp_one, energyPlaneWaveNeg_zero,
      energyPlaneWaveNeg_one, momentumOp_planeWave_const, Pi.smul_apply, smul_eq_mul]
    have hc : (m : ℂ) * (Real.cos (thetaNeg m k / 2) : ℂ) +
        (k : ℂ) * (Real.sin (thetaNeg m k / 2) : ℂ) =
        (E : ℂ) * (Real.sin (thetaNeg m k / 2) : ℂ) := by exact_mod_cast (by linarith : _ = _)
    linear_combination Complex.exp (I * (k : ℂ) * (s : ℂ)) * I * hc

/-- At $m = 1$, $k = -1$, $s = 0$, the literal $\arctan(m/k)$ spinor
`energyPlaneWavePosLiteral 1 (-1)` satisfies $H \Phi = -\sqrt{2}\,\Phi$. -/
theorem diracHamiltonianOp_energyPlaneWavePosLiteral_eval :
    diracHamiltonianOp 1 1 (energyPlaneWavePosLiteral 1 (-1)) 0 =
      -(Real.sqrt 2 : ℂ) • energyPlaneWavePosLiteral 1 (-1) 0 := by
  have hθ : thetaPosLiteral 1 (-1) = -(Real.pi / 4) := by
    rw [thetaPosLiteral_def, show (1 : ℝ) / (-1) = -1 by norm_num, Real.arctan_neg, Real.arctan_one]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hk : (-1 : ℝ) = (-Real.sqrt 2) * Real.cos (thetaPosLiteral 1 (-1)) := by
    rw [hθ, Real.cos_neg, Real.cos_pi_div_four]; linear_combination (1 / 2) * hsq2
  have hm : (1 : ℝ) = (-Real.sqrt 2) * Real.sin (thetaPosLiteral 1 (-1)) := by
    rw [hθ, Real.sin_neg, Real.sin_pi_div_four]; linear_combination -(1 / 2) * hsq2
  obtain ⟨hr0, hr1⟩ := half_angle_eigen (-1) 1 (thetaPosLiteral 1 (-1)) (-Real.sqrt 2) hk hm
  ext i; fin_cases i
  · rw [Fin.zero_eta, diracHamiltonianOp_zero]
    simp only [energyPlaneWavePosLiteral_zero, energyPlaneWavePosLiteral_one, Pi.smul_apply,
      smul_eq_mul, momentumOp_planeWave_const (-1 : ℝ), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul]
    exact_mod_cast hr0
  · rw [Fin.mk_one, diracHamiltonianOp_one]
    simp only [energyPlaneWavePosLiteral_zero, energyPlaneWavePosLiteral_one, Pi.smul_apply,
      smul_eq_mul, momentumOp_planeWave_const (-1 : ℝ), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul]
    exact_mod_cast hr1

/-- Counterexample for $k = -1 < 0$ ($m = 1 > 0$, $s = 0$): `energyPlaneWavePosLiteral 1 (-1)`
does not satisfy $H \Phi = +\sqrt{k^2 + m^2}\,\Phi$. -/
theorem diracHamiltonianOp_energyPlaneWavePosLiteral_ne :
    diracHamiltonianOp 1 1 (energyPlaneWavePosLiteral 1 (-1)) 0 ≠
      (Real.sqrt ((-1 : ℝ) ^ 2 + 1 ^ 2) : ℂ) • energyPlaneWavePosLiteral 1 (-1) 0 := by
  rw [diracHamiltonianOp_energyPlaneWavePosLiteral_eval, show (-1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num]
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.smul_apply, smul_eq_mul, energyPlaneWavePosLiteral_zero,
    energyPlaneWavePosLiteral_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul] at h0 h1
  have h0r : -Real.sqrt 2 * Real.cos (thetaPosLiteral 1 (-1) / 2) =
      Real.sqrt 2 * Real.cos (thetaPosLiteral 1 (-1) / 2) := by exact_mod_cast h0
  have h1r : -Real.sqrt 2 * Real.sin (thetaPosLiteral 1 (-1) / 2) =
      Real.sqrt 2 * Real.sin (thetaPosLiteral 1 (-1) / 2) := by exact_mod_cast h1
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hc0 : Real.cos (thetaPosLiteral 1 (-1) / 2) = 0 := by nlinarith
  have hs0 : Real.sin (thetaPosLiteral 1 (-1) / 2) = 0 := by nlinarith
  have hpyth := Real.cos_sq_add_sin_sq (thetaPosLiteral 1 (-1) / 2)
  rw [hc0, hs0] at hpyth; norm_num at hpyth

/-- For all $m > 0$, $k < 0$, and $s \in \mathbb{R}$, the literal $\arctan(m/k)$ spinor
`energyPlaneWavePosLiteral m k` is an eigenfunction of `diracHamiltonianOp 1 m` with negative
eigenvalue $-\sqrt{k^2 + m^2}$. -/
theorem diracHamiltonianOp_energyPlaneWavePosLiteral_of_neg {m k : ℝ} (hm : 0 < m)
    (hk : k < 0) (s : ℝ) :
    diracHamiltonianOp 1 m (energyPlaneWavePosLiteral m k) s =
      -(Real.sqrt (k ^ 2 + m ^ 2) : ℂ) • energyPlaneWavePosLiteral m k s := by
  let E := Real.sqrt (k ^ 2 + m ^ 2)
  have hE : E ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt (1 + (m / k) ^ 2) = E / (-k) := by
    rw [show 1 + (m / k) ^ 2 = (k ^ 2 + m ^ 2) / (-k) ^ 2 by
      rw [div_pow, neg_sq, one_add_div (pow_ne_zero 2 hk.ne)],
      Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
  have hk_eq : k = (-E) * Real.cos (thetaPosLiteral m k) := by
    rw [thetaPosLiteral_def, Real.cos_arctan, hsq, one_div_div, neg_mul, neg_div, mul_neg,
      neg_neg, mul_div_cancel₀ _ hE]
  have hm_eq : m = (-E) * Real.sin (thetaPosLiteral m k) := by
    have hdiv : (m / k) / (E / (-k)) = -m / E := by
      rw [div_div_eq_mul_div, mul_neg, div_mul_cancel₀ _ hk.ne, neg_div]
    rw [thetaPosLiteral_def, Real.sin_arctan, hsq, hdiv, neg_mul, neg_div, mul_neg, neg_neg,
      mul_div_cancel₀ _ hE]
  obtain ⟨hr0, hr1⟩ := half_angle_eigen k m (thetaPosLiteral m k) (-E) hk_eq hm_eq
  ext i; fin_cases i
  · simp only [Fin.zero_eta, diracHamiltonianOp_zero, energyPlaneWavePosLiteral_zero,
      energyPlaneWavePosLiteral_one, momentumOp_planeWave_const, Pi.smul_apply, smul_eq_mul]
    have hc : (k : ℂ) * (Real.cos (thetaPosLiteral m k / 2) : ℂ) +
        (m : ℂ) * (Real.sin (thetaPosLiteral m k / 2) : ℂ) =
        -(E : ℂ) * (Real.cos (thetaPosLiteral m k / 2) : ℂ) := by exact_mod_cast hr0
    linear_combination Complex.exp (I * (k : ℂ) * (s : ℂ)) * hc
  · simp only [Fin.mk_one, diracHamiltonianOp_one, energyPlaneWavePosLiteral_zero,
      energyPlaneWavePosLiteral_one, momentumOp_planeWave_const, Pi.smul_apply, smul_eq_mul]
    have hc : (m : ℂ) * (Real.cos (thetaPosLiteral m k / 2) : ℂ) -
        (k : ℂ) * (Real.sin (thetaPosLiteral m k / 2) : ℂ) =
        -(E : ℂ) * (Real.sin (thetaPosLiteral m k / 2) : ℂ) := by exact_mod_cast hr1
    linear_combination Complex.exp (I * (k : ℂ) * (s : ℂ)) * hc

/-- For all $m > 0$, $k < 0$, and $s \in \mathbb{R}$, `energyPlaneWavePosLiteral m k` does not
satisfy $H \Phi = +\sqrt{k^2 + m^2}\,\Phi$. -/
theorem diracHamiltonianOp_energyPlaneWavePosLiteral_ne_of_neg {m k : ℝ} (hm : 0 < m)
    (hk : k < 0) (s : ℝ) :
    diracHamiltonianOp 1 m (energyPlaneWavePosLiteral m k) s ≠
      (Real.sqrt (k ^ 2 + m ^ 2) : ℂ) • energyPlaneWavePosLiteral m k s := by
  rw [diracHamiltonianOp_energyPlaneWavePosLiteral_of_neg hm hk s]
  intro h
  let E := Real.sqrt (k ^ 2 + m ^ 2)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.smul_apply, smul_eq_mul, energyPlaneWavePosLiteral_zero,
    energyPlaneWavePosLiteral_one] at h0 h1
  have h0' : Complex.exp (I * (k : ℂ) * (s : ℂ)) *
      (-(E : ℂ) * (Real.cos (thetaPosLiteral m k / 2) : ℂ)) =
      Complex.exp (I * (k : ℂ) * (s : ℂ)) *
        ((E : ℂ) * (Real.cos (thetaPosLiteral m k / 2) : ℂ)) := by
    linear_combination h0
  have h1' : Complex.exp (I * (k : ℂ) * (s : ℂ)) *
      (-(E : ℂ) * (Real.sin (thetaPosLiteral m k / 2) : ℂ)) =
      Complex.exp (I * (k : ℂ) * (s : ℂ)) *
        ((E : ℂ) * (Real.sin (thetaPosLiteral m k / 2) : ℂ)) := by
    linear_combination h1
  have h0c := mul_left_cancel₀ (Complex.exp_ne_zero _) h0'
  have h1c := mul_left_cancel₀ (Complex.exp_ne_zero _) h1'
  have h0r : -E * Real.cos (thetaPosLiteral m k / 2) =
      E * Real.cos (thetaPosLiteral m k / 2) := by exact_mod_cast h0c
  have h1r : -E * Real.sin (thetaPosLiteral m k / 2) =
      E * Real.sin (thetaPosLiteral m k / 2) := by exact_mod_cast h1c
  have hE_pos : 0 < E := Real.sqrt_pos.mpr (by positivity)
  have hc0 : Real.cos (thetaPosLiteral m k / 2) = 0 := by nlinarith
  have hs0 : Real.sin (thetaPosLiteral m k / 2) = 0 := by nlinarith
  have hpyth := Real.cos_sq_add_sin_sq (thetaPosLiteral m k / 2)
  rw [hc0, hs0] at hpyth; norm_num at hpyth

/-! ### 2. Gaussian Spinor Wave Packets and Operator Expectations (§2.3–§2.4) -/

/-- For $\sigma > 0$, `(gaussianAmp σ s) ^ 2` is the centered Gaussian density
$\mathcal{N}(0, \sigma^2)$. -/
theorem gaussianAmp_sq_eq_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    (gaussianAmp σ s) ^ 2 = ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ s := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  change (gaussianAmp σ s) ^ 2 =
    (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(s - 0) ^ 2 / (2 * v))
  rw [gaussianAmp_def, hv_coe, sub_zero]
  have hpos : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.exp_nat_mul]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]; congr 1; norm_num
  · congr 1; field_simp [hσ.ne']; ring

/-- For $\sigma > 0$, `gaussianAmp σ` is $L^2$-normalized:
$\int_{\mathbb{R}} f_\sigma(s)^2\,ds = 1$. -/
theorem integral_gaussianAmp_sq {σ : ℝ} (hσ : 0 < σ) :
    (∫ s : ℝ, (gaussianAmp σ s) ^ 2) = 1 := by
  simp_rw [gaussianAmp_sq_eq_gaussianPDFReal hσ]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0
    (fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h))

private lemma integrable_gaussianAmp_sq_ofReal {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun s : ℝ ↦ (((gaussianAmp σ s) ^ 2 : ℝ) : ℂ)) := by
  simp_rw [gaussianAmp_sq_eq_gaussianPDFReal hσ]
  exact (ProbabilityTheory.integrable_gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).ofReal

private def scalarGaussianPacket (σ k₀ s : ℝ) : ℂ :=
  (gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ))

private def blochUnitSpinor (Θ₀ Ω₀ : ℝ) : Fin 2 → ℂ
  | 0 => (Real.cos (Θ₀ / 2) : ℂ) * Complex.exp (I * (Ω₀ : ℂ) / 2)
  | 1 => (Real.sin (Θ₀ / 2) : ℂ) * Complex.exp (-I * (Ω₀ : ℂ) / 2)

private lemma gaussianSpinorPacket_eq_blochUnitSpinor (Θ₀ Ω₀ σ k₀ : ℝ) :
    gaussianSpinorPacket Θ₀ Ω₀ σ k₀ =
      fun s i ↦ blochUnitSpinor Θ₀ Ω₀ i * scalarGaussianPacket σ k₀ s := by
  ext s i; fin_cases i
  · simp [Fin.zero_eta, gaussianSpinorPacket_zero, blochUnitSpinor, scalarGaussianPacket, mul_assoc]
  · simp [Fin.mk_one, gaussianSpinorPacket_one, blochUnitSpinor, scalarGaussianPacket, mul_assoc]

private lemma gaussianComplexPacket_eq_constSpinor (aMinus aPlus : ℂ) (σ k₀ : ℝ) :
    gaussianComplexPacket aMinus aPlus σ k₀ =
      fun s i ↦ ![aMinus, aPlus] i * scalarGaussianPacket σ k₀ s := by
  ext s i; fin_cases i
  · simp [Fin.zero_eta, gaussianComplexPacket_zero, scalarGaussianPacket, mul_assoc]
  · simp [Fin.mk_one, gaussianComplexPacket_one, scalarGaussianPacket, mul_assoc]

private lemma norm_exp_half_I (x : ℝ) : ‖Complex.exp (I * (x : ℂ) / 2)‖ = 1 := by
  rw [Complex.norm_exp, show (I * (x : ℂ) / 2).re = 0 by simp [div_eq_mul_inv], Real.exp_zero]

private lemma norm_sq_blochUnitSpinor (Θ₀ Ω₀ : ℝ) :
    ‖blochUnitSpinor Θ₀ Ω₀ 0‖ ^ 2 = Real.cos (Θ₀ / 2) ^ 2 ∧
      ‖blochUnitSpinor Θ₀ Ω₀ 1‖ ^ 2 = Real.sin (Θ₀ / 2) ^ 2 := by
  constructor
  · simp only [blochUnitSpinor, norm_mul, norm_exp_half_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  · simp only [blochUnitSpinor, show -I * (Ω₀ : ℂ) / 2 = I * ((-Ω₀ : ℝ) : ℂ) / 2 by push_cast; ring,
      norm_mul, norm_exp_half_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_scalarGaussianPacket (σ k₀ s : ℝ) :
    ‖scalarGaussianPacket σ k₀ s‖ ^ 2 = (gaussianAmp σ s) ^ 2 := by
  simp only [scalarGaussianPacket, show I * (k₀ : ℂ) * (s : ℂ) = ((k₀ * s : ℝ) : ℂ) * I by
    push_cast; ring, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private lemma diracDensity_constSpinor (c : Fin 2 → ℂ) (σ k₀ s : ℝ) :
    diracDensity (fun i ↦ c i * scalarGaussianPacket σ k₀ s) =
      (‖c 0‖ ^ 2 + ‖c 1‖ ^ 2) * (gaussianAmp σ s) ^ 2 := by
  rw [diracDensity_def, norm_mul, norm_mul, mul_pow, mul_pow, norm_sq_scalarGaussianPacket]
  ring

/-- The Dirac density of `gaussianComplexPacket aMinus aPlus σ k₀` equals
`(|a_-|^2 + |a_+|^2) f_\sigma(s)^2`. -/
theorem diracDensity_gaussianComplexPacket (aMinus aPlus : ℂ) (σ k₀ s : ℝ) :
    diracDensity (gaussianComplexPacket aMinus aPlus σ k₀ s) =
      (‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2) * (gaussianAmp σ s) ^ 2 := by
  have hpacket := congrFun (gaussianComplexPacket_eq_constSpinor aMinus aPlus σ k₀) s
  rw [hpacket, diracDensity_constSpinor]
  rfl

/-- The Dirac density of `psiComplexInit aMinus aPlus w p₀ σ` equals
`(|a_-|^2 + |a_+|^2) f_\sigma(s)^2`. -/
theorem diracDensity_psiComplexInit (aMinus aPlus : ℂ) (w p₀ σ s : ℝ) :
    diracDensity (psiComplexInit aMinus aPlus w p₀ σ s) =
      (‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2) * (gaussianAmp σ s) ^ 2 :=
  diracDensity_gaussianComplexPacket aMinus aPlus σ (w * p₀) s

/-- The Dirac density of `gaussianSpinorPacket Θ₀ Ω₀ σ k₀` equals `(gaussianAmp σ s) ^ 2`. -/
theorem diracDensity_gaussianSpinorPacket (Θ₀ Ω₀ σ k₀ s : ℝ) :
    diracDensity (gaussianSpinorPacket Θ₀ Ω₀ σ k₀ s) = (gaussianAmp σ s) ^ 2 := by
  obtain ⟨h0, h1⟩ := norm_sq_blochUnitSpinor Θ₀ Ω₀
  rw [gaussianSpinorPacket_eq_blochUnitSpinor, diracDensity_constSpinor, h0, h1,
    Real.cos_sq_add_sin_sq, one_mul]

/-- For normalized `(aMinus, aPlus)` and $\sigma > 0$, the quantum equilibrium measure of
`gaussianComplexPacket aMinus aPlus σ k₀` is $\mathcal{N}(0, \sigma^2)$. -/
theorem quantumEquilibriumMeasure_gaussianComplexPacket {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {σ : ℝ} (hσ : 0 < σ) (k₀ : ℝ) :
    quantumEquilibriumMeasure (gaussianComplexPacket aMinus aPlus σ k₀) =
      ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)
  change quantumEquilibriumMeasure (gaussianComplexPacket aMinus aPlus σ k₀) =
    ProbabilityTheory.gaussianReal 0 v
  rw [quantumEquilibriumMeasure_def, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv,
    ProbabilityTheory.gaussianPDF_def]
  congr 1; ext s
  rw [diracDensity_gaussianComplexPacket, hnorm, one_mul, gaussianAmp_sq_eq_gaussianPDFReal hσ]

/-- For normalized `(aMinus, aPlus)` and $\sigma > 0$, the quantum equilibrium measure of
`psiComplexInit aMinus aPlus w p₀ σ` is $\mathcal{N}(0, \sigma^2)$. -/
theorem quantumEquilibriumMeasure_psiComplexInit {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {σ : ℝ} (hσ : 0 < σ) (w p₀ : ℝ) :
    quantumEquilibriumMeasure (psiComplexInit aMinus aPlus w p₀ σ) =
      ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ :=
  quantumEquilibriumMeasure_gaussianComplexPacket hnorm hσ (w * p₀)

/-- For $\sigma > 0$, the quantum equilibrium measure of `gaussianSpinorPacket Θ₀ Ω₀ σ k₀` is
$\mathcal{N}(0, \sigma^2)$. -/
theorem quantumEquilibriumMeasure_gaussianSpinorPacket (Θ₀ Ω₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (k₀ : ℝ) :
    quantumEquilibriumMeasure (gaussianSpinorPacket Θ₀ Ω₀ σ k₀) =
      ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)
  change quantumEquilibriumMeasure (gaussianSpinorPacket Θ₀ Ω₀ σ k₀) =
    ProbabilityTheory.gaussianReal 0 v
  rw [quantumEquilibriumMeasure_def, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv,
    ProbabilityTheory.gaussianPDF_def]
  congr 1; ext s; rw [diracDensity_gaussianSpinorPacket, gaussianAmp_sq_eq_gaussianPDFReal hσ]

/-- For $\sigma > 0$, `gaussianComplexPacket aMinus aPlus σ k₀` has squared $L^2(\mathbb{R},
\mathbb{C}^2)$ norm $|a_-|^2 + |a_+|^2$. -/
theorem spinorL2Inner_gaussianComplexPacket_self (aMinus aPlus : ℂ) {σ : ℝ} (hσ : 0 < σ)
    (k₀ : ℝ) :
    spinorL2Inner (gaussianComplexPacket aMinus aPlus σ k₀)
        (gaussianComplexPacket aMinus aPlus σ k₀) =
      ((‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 : ℝ) : ℂ) := by
  rw [spinorL2Inner_def]
  have hint : ∀ s : ℝ,
      starRingEnd ℂ (gaussianComplexPacket aMinus aPlus σ k₀ s 0) *
          gaussianComplexPacket aMinus aPlus σ k₀ s 0 +
        starRingEnd ℂ (gaussianComplexPacket aMinus aPlus σ k₀ s 1) *
          gaussianComplexPacket aMinus aPlus σ k₀ s 1 =
        ((‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 : ℝ) : ℂ) * (((gaussianAmp σ s) ^ 2 : ℝ) : ℂ) :=
    fun s ↦ by
      rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_add, ← diracDensity_def, diracDensity_gaussianComplexPacket,
        Complex.ofReal_mul]
  simp_rw [hint]
  rw [integral_const_mul, integral_ofReal_complex, integral_gaussianAmp_sq hσ, Complex.ofReal_one,
    mul_one]

/-- For $\sigma > 0$, `psiComplexInit aMinus aPlus w p₀ σ` has squared $L^2(\mathbb{R},
\mathbb{C}^2)$ norm $|a_-|^2 + |a_+|^2$. -/
theorem spinorL2Inner_psiComplexInit_self (aMinus aPlus : ℂ) {σ : ℝ} (hσ : 0 < σ)
    (w p₀ : ℝ) :
    spinorL2Inner (psiComplexInit aMinus aPlus w p₀ σ) (psiComplexInit aMinus aPlus w p₀ σ) =
      ((‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 : ℝ) : ℂ) :=
  spinorL2Inner_gaussianComplexPacket_self aMinus aPlus hσ (w * p₀)

/-- For $\sigma > 0$, `gaussianSpinorPacket Θ₀ Ω₀ σ k₀` has unit $L^2(\mathbb{R}, \mathbb{C}^2)$
norm. -/
theorem spinorL2Inner_gaussianSpinorPacket_self (Θ₀ Ω₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k₀ : ℝ) :
    spinorL2Inner (gaussianSpinorPacket Θ₀ Ω₀ σ k₀) (gaussianSpinorPacket Θ₀ Ω₀ σ k₀) = 1 := by
  rw [spinorL2Inner_def]
  have hint : ∀ s : ℝ,
      starRingEnd ℂ (gaussianSpinorPacket Θ₀ Ω₀ σ k₀ s 0) * gaussianSpinorPacket Θ₀ Ω₀ σ k₀ s 0 +
        starRingEnd ℂ (gaussianSpinorPacket Θ₀ Ω₀ σ k₀ s 1) *
          gaussianSpinorPacket Θ₀ Ω₀ σ k₀ s 1 = (((gaussianAmp σ s) ^ 2 : ℝ) : ℂ) := fun s ↦ by
    rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, ← diracDensity_def, diracDensity_gaussianSpinorPacket]
  simp_rw [hint]
  rw [integral_ofReal_complex, integral_gaussianAmp_sq hσ, Complex.ofReal_one]

private lemma momentumOp_scalarGaussianPacket {σ : ℝ} (hσ : 0 < σ) (k₀ s : ℝ) :
    momentumOp 1 (scalarGaussianPacket σ k₀) s =
      ((k₀ : ℂ) + I * ((s / (2 * σ ^ 2) : ℝ) : ℂ)) * scalarGaussianPacket σ k₀ s := by
  rw [momentumOp_def, Complex.ofReal_one]
  have hamp : HasDerivAt (gaussianAmp σ) (-(s / (2 * σ ^ 2)) * gaussianAmp σ s) s := by
    have hq : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (4 * σ ^ 2)) (-(s / (2 * σ ^ 2))) s := by
      convert (hasDerivAt_pow 2 s).neg.div_const (4 * σ ^ 2) using 1; field_simp [hσ.ne']; ring
    rw [show gaussianAmp σ = fun x : ℝ ↦
        (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-x ^ 2 / (4 * σ ^ 2)) from
      funext (gaussianAmp_def σ)]
    refine (hq.exp.const_mul ((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4))).congr_deriv ?_
    dsimp only; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ I * (k₀ : ℂ) * (x : ℂ)) (I * (k₀ : ℂ)) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (I * (k₀ : ℂ))
  have hprod : HasDerivAt (scalarGaussianPacket σ k₀)
      (((-(s / (2 * σ ^ 2)) * gaussianAmp σ s : ℝ) : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ)) +
        (gaussianAmp σ s : ℂ) * (Complex.exp (I * (k₀ : ℂ) * (s : ℂ)) * (I * (k₀ : ℂ)))) s :=
    (hamp.ofReal_comp.mul hlin.cexp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hprod.deriv]; simp only [scalarGaussianPacket, Complex.ofReal_neg, Complex.ofReal_mul]
  ring_nf; simp only [I_sq]; ring

private lemma conj_mul_scalarGaussianPacket (σ k₀ s : ℝ) :
    starRingEnd ℂ (scalarGaussianPacket σ k₀ s) * scalarGaussianPacket σ k₀ s =
      (((gaussianAmp σ s) ^ 2 : ℝ) : ℂ) := by
  simp only [scalarGaussianPacket, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  have hexp : Complex.exp (-I * (k₀ : ℂ) * (s : ℂ)) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -I * (k₀ : ℂ) * (s : ℂ) + I * (k₀ : ℂ) * (s : ℂ) = 0 by ring,
      Complex.exp_zero]
  calc (gaussianAmp σ s : ℂ) * Complex.exp (-I * (k₀ : ℂ) * (s : ℂ)) *
        ((gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ)))
      = (gaussianAmp σ s : ℂ) * (gaussianAmp σ s : ℂ) *
          (Complex.exp (-I * (k₀ : ℂ) * (s : ℂ)) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ))) := by ring
    _ = (((gaussianAmp σ s) ^ 2 : ℝ) : ℂ) := by rw [hexp, mul_one]; push_cast; ring

private lemma integral_mul_gaussianAmp_sq (σ : ℝ) : (∫ s : ℝ, s * (gaussianAmp σ s) ^ 2) = 0 := by
  let f : ℝ → ℝ := fun s ↦ s * (gaussianAmp σ s) ^ 2
  have h1 : (∫ s : ℝ, f (-s)) = ∫ s : ℝ, f s := by
    simpa [abs_neg, abs_one, inv_one, one_smul] using Measure.integral_comp_mul_left f (-1 : ℝ)
  have h2 : (∫ s : ℝ, f (-s)) = -(∫ s : ℝ, f s) := by
    simp_rw [show ∀ s : ℝ, f (-s) = -f s from fun s ↦ by simp [f, gaussianAmp_neg], integral_neg]
  linarith

private lemma integrable_mul_gaussianAmp_sq {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun s : ℝ ↦ s * (gaussianAmp σ s) ^ 2) := by
  refine ((integrable_mul_exp_neg_mul_sq (by positivity : 0 < (2 * σ ^ 2)⁻¹)).const_mul
    ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹)).congr (ae_of_all _ fun s ↦ ?_)
  dsimp only; rw [gaussianAmp_sq_eq_gaussianPDFReal hσ]
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  change (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (s * Real.exp (-(2 * σ ^ 2)⁻¹ * s ^ 2)) =
    s * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(s - 0) ^ 2 / (2 * v)))
  rw [hv_coe, sub_zero, show -(2 * σ ^ 2)⁻¹ * s ^ 2 = -s ^ 2 / (2 * σ ^ 2) by ring]; ring

private lemma scalarGaussianPacket_momentumOp_eq {σ : ℝ} (hσ : 0 < σ) (k₀ s : ℝ) :
    starRingEnd ℂ (scalarGaussianPacket σ k₀ s) * momentumOp 1 (scalarGaussianPacket σ k₀) s =
      (k₀ : ℂ) * (((gaussianAmp σ s) ^ 2 : ℝ) : ℂ) +
        (I / (2 * (σ : ℂ) ^ 2)) * ((s * (gaussianAmp σ s) ^ 2 : ℝ) : ℂ) := by
  rw [momentumOp_scalarGaussianPacket hσ, ← mul_assoc,
    mul_right_comm (starRingEnd ℂ (scalarGaussianPacket σ k₀ s)), conj_mul_scalarGaussianPacket,
    show ((s / (2 * σ ^ 2) : ℝ) : ℂ) = (s : ℂ) / (2 * (σ : ℂ) ^ 2) by push_cast; rfl]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']

private lemma integrable_scalarGaussianPacket_momentumOp {σ : ℝ} (hσ : 0 < σ) (k₀ : ℝ) :
    Integrable (fun s : ℝ ↦ starRingEnd ℂ (scalarGaussianPacket σ k₀ s) *
      momentumOp 1 (scalarGaussianPacket σ k₀) s) := by
  simp_rw [scalarGaussianPacket_momentumOp_eq hσ]
  exact ((integrable_gaussianAmp_sq_ofReal hσ).const_mul _).add
    ((integrable_mul_gaussianAmp_sq hσ).ofReal.const_mul _)

private lemma integral_scalarGaussianPacket_momentumOp {σ : ℝ} (hσ : 0 < σ) (k₀ : ℝ) :
    (∫ s : ℝ, starRingEnd ℂ (scalarGaussianPacket σ k₀ s) *
        momentumOp 1 (scalarGaussianPacket σ k₀) s) = (k₀ : ℂ) := by
  simp_rw [scalarGaussianPacket_momentumOp_eq hσ]
  have hint1 : Integrable (fun s : ℝ ↦ (k₀ : ℂ) * (((gaussianAmp σ s) ^ 2 : ℝ) : ℂ)) :=
    (integrable_gaussianAmp_sq_ofReal hσ).const_mul _
  have hint2 : Integrable (fun s : ℝ ↦
      (I / (2 * (σ : ℂ) ^ 2)) * ((s * (gaussianAmp σ s) ^ 2 : ℝ) : ℂ)) :=
    (integrable_mul_gaussianAmp_sq hσ).ofReal.const_mul _
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, integral_ofReal_complex,
    integral_ofReal_complex, integral_gaussianAmp_sq hσ, integral_mul_gaussianAmp_sq σ]
  simp

private lemma spinorL2Inner_momentumOpSpinor_constSpinor {σ : ℝ} (hσ : 0 < σ) (k₀ : ℝ)
    (c : Fin 2 → ℂ) :
    spinorL2Inner (fun s i ↦ c i * scalarGaussianPacket σ k₀ s)
      (momentumOpSpinor 1 (fun s i ↦ c i * scalarGaussianPacket σ k₀ s)) =
      (starRingEnd ℂ (c 0) * c 0 + starRingEnd ℂ (c 1) * c 1) * (k₀ : ℂ) := by
  rw [spinorL2Inner_def]
  have hint : ∀ s : ℝ,
      starRingEnd ℂ (c 0 * scalarGaussianPacket σ k₀ s) *
          momentumOpSpinor 1 (fun x i ↦ c i * scalarGaussianPacket σ k₀ x) s 0 +
        starRingEnd ℂ (c 1 * scalarGaussianPacket σ k₀ s) *
          momentumOpSpinor 1 (fun x i ↦ c i * scalarGaussianPacket σ k₀ x) s 1 =
      (starRingEnd ℂ (c 0) * c 0 + starRingEnd ℂ (c 1) * c 1) *
        (starRingEnd ℂ (scalarGaussianPacket σ k₀ s) *
          momentumOp 1 (scalarGaussianPacket σ k₀) s) := fun s ↦ by
    rw [momentumOpSpinor_apply, momentumOpSpinor_apply, momentumOp_def, momentumOp_def,
      deriv_const_mul_field, deriv_const_mul_field, map_mul, map_mul, momentumOp_def,
      Complex.ofReal_one]
    ring
  simp_rw [hint]
  rw [integral_const_mul, integral_scalarGaussianPacket_momentumOp hσ k₀]

private lemma spinorL2Inner_diracHamiltonianOp_constSpinor {σ : ℝ} (hσ : 0 < σ) (m k₀ : ℝ)
    (c : Fin 2 → ℂ) :
    spinorL2Inner (fun s i ↦ c i * scalarGaussianPacket σ k₀ s)
      (diracHamiltonianOp 1 m (fun s i ↦ c i * scalarGaussianPacket σ k₀ s)) =
      (starRingEnd ℂ (c 0) * c 0 - starRingEnd ℂ (c 1) * c 1) * (k₀ : ℂ) +
        (m : ℂ) * (starRingEnd ℂ (c 0) * c 1 + starRingEnd ℂ (c 1) * c 0) := by
  rw [spinorL2Inner_def]
  have hmom : ∀ (z : ℂ) (s : ℝ), momentumOp 1 (fun x ↦ z * scalarGaussianPacket σ k₀ x) s =
      z * momentumOp 1 (scalarGaussianPacket σ k₀) s := fun z s ↦ by
    simp only [momentumOp_def, deriv_const_mul_field]; ring
  have hrew : ∀ s : ℝ,
      starRingEnd ℂ (c 0 * scalarGaussianPacket σ k₀ s) *
          diracHamiltonianOp 1 m (fun x i ↦ c i * scalarGaussianPacket σ k₀ x) s 0 +
        starRingEnd ℂ (c 1 * scalarGaussianPacket σ k₀ s) *
          diracHamiltonianOp 1 m (fun x i ↦ c i * scalarGaussianPacket σ k₀ x) s 1 =
      (starRingEnd ℂ (c 0) * c 0 - starRingEnd ℂ (c 1) * c 1) *
          (starRingEnd ℂ (scalarGaussianPacket σ k₀ s) *
            momentumOp 1 (scalarGaussianPacket σ k₀) s) +
        ((m : ℂ) * (starRingEnd ℂ (c 0) * c 1 + starRingEnd ℂ (c 1) * c 0)) *
          (((gaussianAmp σ s) ^ 2 : ℝ) : ℂ) := fun s ↦ by
    rw [diracHamiltonianOp_zero, diracHamiltonianOp_one, hmom, hmom, map_mul, map_mul]
    linear_combination ((m : ℂ) * (starRingEnd ℂ (c 0) * c 1 + starRingEnd ℂ (c 1) * c 0)) *
      conj_mul_scalarGaussianPacket σ k₀ s
  simp_rw [hrew]
  rw [integral_add ((integrable_scalarGaussianPacket_momentumOp hσ k₀).const_mul _)
      ((integrable_gaussianAmp_sq_ofReal hσ).const_mul _),
    integral_const_mul, integral_const_mul, integral_scalarGaussianPacket_momentumOp hσ k₀,
    integral_ofReal_complex, integral_gaussianAmp_sq hσ, Complex.ofReal_one, mul_one]

/-- For $\sigma > 0$, the momentum expectation in `gaussianComplexPacket aMinus aPlus σ k₀` equals
$(|a_-|^2 + |a_+|^2) k_0$. -/
theorem spinorL2Inner_momentumOpSpinor_gaussianComplexPacket (aMinus aPlus : ℂ) {σ : ℝ}
    (hσ : 0 < σ) (k₀ : ℝ) :
    spinorL2Inner (gaussianComplexPacket aMinus aPlus σ k₀)
        (momentumOpSpinor 1 (gaussianComplexPacket aMinus aPlus σ k₀)) =
      (((‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2) * k₀ : ℝ) : ℂ) := by
  rw [gaussianComplexPacket_eq_constSpinor, spinorL2Inner_momentumOpSpinor_constSpinor hσ]
  have hnorm : starRingEnd ℂ aMinus * aMinus + starRingEnd ℂ aPlus * aPlus =
      ((‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm (starRingEnd ℂ aMinus), mul_comm (starRingEnd ℂ aPlus), Complex.mul_conj,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add]
  change (starRingEnd ℂ aMinus * aMinus + starRingEnd ℂ aPlus * aPlus) * (k₀ : ℂ) = _
  rw [hnorm, ← Complex.ofReal_mul]

/-- For $\sigma > 0$, the momentum expectation in `psiComplexInit aMinus aPlus w p₀ σ` equals
$(|a_-|^2 + |a_+|^2) w p_0$. -/
theorem spinorL2Inner_momentumOpSpinor_psiComplexInit (aMinus aPlus : ℂ) {σ : ℝ} (hσ : 0 < σ)
    (w p₀ : ℝ) :
    spinorL2Inner (psiComplexInit aMinus aPlus w p₀ σ)
        (momentumOpSpinor 1 (psiComplexInit aMinus aPlus w p₀ σ)) =
      (((‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2) * (w * p₀) : ℝ) : ℂ) :=
  spinorL2Inner_momentumOpSpinor_gaussianComplexPacket aMinus aPlus hσ (w * p₀)

/-- For $\sigma > 0$, the expected momentum of `gaussianSpinorPacket Θ₀ Ω₀ σ k₀` equals $k_0$. -/
theorem spinorL2Inner_momentumOpSpinor_gaussianSpinorPacket (Θ₀ Ω₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (k₀ : ℝ) :
    spinorL2Inner (gaussianSpinorPacket Θ₀ Ω₀ σ k₀)
      (momentumOpSpinor 1 (gaussianSpinorPacket Θ₀ Ω₀ σ k₀)) = (k₀ : ℂ) := by
  let c : Fin 2 → ℂ := blochUnitSpinor Θ₀ Ω₀
  have hpacket : gaussianSpinorPacket Θ₀ Ω₀ σ k₀ = fun s i ↦ c i * scalarGaussianPacket σ k₀ s :=
    gaussianSpinorPacket_eq_blochUnitSpinor Θ₀ Ω₀ σ k₀
  rw [hpacket, spinorL2Inner_momentumOpSpinor_constSpinor hσ]
  obtain ⟨h0, h1⟩ := norm_sq_blochUnitSpinor Θ₀ Ω₀
  have hnorm : starRingEnd ℂ (c 0) * c 0 + starRingEnd ℂ (c 1) * c 1 = 1 := by
    rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, h0, h1, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  rw [hnorm, one_mul]

/-- For $\sigma > 0$, the Dirac Hamiltonian expectation in `gaussianComplexPacket aMinus aPlus σ k₀`
equals $(|a_-|^2 - |a_+|^2) k_0 + 2 m \,\mathrm{Re}(a_- \overline{a_+})$. -/
theorem spinorL2Inner_diracHamiltonianOp_gaussianComplexPacket (aMinus aPlus : ℂ) {σ : ℝ}
    (hσ : 0 < σ) (m k₀ : ℝ) :
    spinorL2Inner (gaussianComplexPacket aMinus aPlus σ k₀)
        (diracHamiltonianOp 1 m (gaussianComplexPacket aMinus aPlus σ k₀)) =
      (((‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) * k₀ +
        2 * m * (aMinus * starRingEnd ℂ aPlus).re : ℝ) : ℂ) := by
  rw [gaussianComplexPacket_eq_constSpinor, spinorL2Inner_diracHamiltonianOp_constSpinor hσ m k₀]
  have hdiff : starRingEnd ℂ aMinus * aMinus - starRingEnd ℂ aPlus * aPlus =
      ((‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm (starRingEnd ℂ aMinus), mul_comm (starRingEnd ℂ aPlus), Complex.mul_conj,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sub]
  have hcross : starRingEnd ℂ aMinus * aPlus + starRingEnd ℂ aPlus * aMinus =
      ((2 * (aMinus * starRingEnd ℂ aPlus).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  change (starRingEnd ℂ aMinus * aMinus - starRingEnd ℂ aPlus * aPlus) * (k₀ : ℂ) +
      (m : ℂ) * (starRingEnd ℂ aMinus * aPlus + starRingEnd ℂ aPlus * aMinus) = _
  rw [hdiff, hcross]; push_cast; ring

/-- For $\sigma > 0$, the Dirac Hamiltonian expectation in `psiComplexInit aMinus aPlus w p₀ σ`
equals $(|a_-|^2 - |a_+|^2) w p_0 + 2 w \,\mathrm{Re}(a_- \overline{a_+})$. -/
theorem spinorL2Inner_diracHamiltonianOp_psiComplexInit (aMinus aPlus : ℂ) {σ : ℝ} (hσ : 0 < σ)
    (w p₀ : ℝ) :
    spinorL2Inner (psiComplexInit aMinus aPlus w p₀ σ)
        (diracHamiltonianOp 1 w (psiComplexInit aMinus aPlus w p₀ σ)) =
      (((‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) * (w * p₀) +
        2 * w * (aMinus * starRingEnd ℂ aPlus).re : ℝ) : ℂ) :=
  spinorL2Inner_diracHamiltonianOp_gaussianComplexPacket aMinus aPlus hσ w (w * p₀)

/-- Cauchy–Schwarz bound (`nptz_arxiv.tex:260`): for any $(a_-, a_+) \in \mathbb{C}^2$, the real
Dirac Hamiltonian expectation of `gaussianComplexPacket aMinus aPlus σ k₀` lies in
$[-(|a_-|^2 + |a_+|^2)\sqrt{k_0^2 + m^2},\, (|a_-|^2 + |a_+|^2)\sqrt{k_0^2 + m^2}]$. -/
theorem abs_diracHamiltonianOp_expectation_gaussianComplexPacket_le (aMinus aPlus : ℂ)
    (m k₀ : ℝ) :
    |(‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) * k₀ + 2 * m * (aMinus * starRingEnd ℂ aPlus).re| ≤
      (‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2) * Real.sqrt (k₀ ^ 2 + m ^ 2) := by
  have hre : (aMinus * starRingEnd ℂ aPlus).re ^ 2 ≤ ‖aMinus‖ ^ 2 * ‖aPlus‖ ^ 2 := by
    have hle : |(aMinus * starRingEnd ℂ aPlus).re| ≤ ‖aMinus‖ * ‖aPlus‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rwa [sq_abs, mul_pow] at hsq
  have hvec : ((‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) * k₀ +
      2 * m * (aMinus * starRingEnd ℂ aPlus).re) ^ 2 ≤
      ((‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2) * Real.sqrt (k₀ ^ 2 + m ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hcs : ((‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) * k₀ +
        2 * m * (aMinus * starRingEnd ℂ aPlus).re) ^ 2 ≤
        ((‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) ^ 2 +
          (2 * (aMinus * starRingEnd ℂ aPlus).re) ^ 2) * (k₀ ^ 2 + m ^ 2) := by
      nlinarith [sq_nonneg ((‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) * m -
        2 * (aMinus * starRingEnd ℂ aPlus).re * k₀)]
    have hnorm : (‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) ^ 2 +
        (2 * (aMinus * starRingEnd ℂ aPlus).re) ^ 2 ≤ (‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2) ^ 2 := by
      nlinarith
    exact hcs.trans (mul_le_mul_of_nonneg_right hnorm (by positivity))
  exact abs_le.mpr (abs_le_of_sq_le_sq' hvec (by positivity))

/-- For $\sigma > 0$, the Dirac Hamiltonian expectation in `gaussianSpinorPacket Θ₀ Ω₀ σ k₀` equals
$k_0 \cos \Theta_0 + m \sin \Theta_0 \cos \Omega_0$. -/
theorem spinorL2Inner_diracHamiltonianOp_gaussianSpinorPacket (Θ₀ Ω₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (m k₀ : ℝ) :
    spinorL2Inner (gaussianSpinorPacket Θ₀ Ω₀ σ k₀)
      (diracHamiltonianOp 1 m (gaussianSpinorPacket Θ₀ Ω₀ σ k₀)) =
      ((k₀ * Real.cos Θ₀ + m * Real.sin Θ₀ * Real.cos Ω₀ : ℝ) : ℂ) := by
  let c : Fin 2 → ℂ := blochUnitSpinor Θ₀ Ω₀
  have hpacket : gaussianSpinorPacket Θ₀ Ω₀ σ k₀ = fun s i ↦ c i * scalarGaussianPacket σ k₀ s :=
    gaussianSpinorPacket_eq_blochUnitSpinor Θ₀ Ω₀ σ k₀
  rw [hpacket, spinorL2Inner_diracHamiltonianOp_constSpinor hσ m k₀ c]
  obtain ⟨h0, h1⟩ := norm_sq_blochUnitSpinor Θ₀ Ω₀
  have hc2 : Real.cos (Θ₀ / 2) ^ 2 - Real.sin (Θ₀ / 2) ^ 2 = Real.cos Θ₀ := by
    conv_rhs => rw [show Θ₀ = 2 * (Θ₀ / 2) by ring, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (Θ₀ / 2)]
  have hdiff : starRingEnd ℂ (c 0) * c 0 - starRingEnd ℂ (c 1) * c 1 = (Real.cos Θ₀ : ℂ) := by
    rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sub, h0, h1, hc2]
  have hcross : starRingEnd ℂ (c 0) * c 1 + starRingEnd ℂ (c 1) * c 0 =
      ((Real.sin Θ₀ * Real.cos Ω₀ : ℝ) : ℂ) := by
    simp only [c, blochUnitSpinor, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀,
      map_neg, Complex.conj_I, neg_neg, map_ofNat]
    have hexp_p : Complex.exp (-I * (Ω₀ : ℂ) / 2) * Complex.exp (-I * (Ω₀ : ℂ) / 2) =
        (Real.cos Ω₀ : ℂ) - (Real.sin Ω₀ : ℂ) * I := by
      rw [← Complex.exp_add, show -I * (Ω₀ : ℂ) / 2 + -I * (Ω₀ : ℂ) / 2 = ((-Ω₀ : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    have hexp_m : Complex.exp (I * (Ω₀ : ℂ) / 2) * Complex.exp (I * (Ω₀ : ℂ) / 2) =
        (Real.cos Ω₀ : ℂ) + (Real.sin Ω₀ : ℂ) * I := by
      rw [← Complex.exp_add, show I * (Ω₀ : ℂ) / 2 + I * (Ω₀ : ℂ) / 2 = (Ω₀ : ℂ) * I by ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsin : Real.sin Θ₀ = 2 * Real.sin (Θ₀ / 2) * Real.cos (Θ₀ / 2) := by
      conv_lhs => rw [show Θ₀ = 2 * (Θ₀ / 2) by ring, Real.sin_two_mul]
    calc (Real.cos (Θ₀ / 2) : ℂ) * Complex.exp (-I * (Ω₀ : ℂ) / 2) *
            ((Real.sin (Θ₀ / 2) : ℂ) * Complex.exp (-I * (Ω₀ : ℂ) / 2)) +
          (Real.sin (Θ₀ / 2) : ℂ) * Complex.exp (I * (Ω₀ : ℂ) / 2) *
            ((Real.cos (Θ₀ / 2) : ℂ) * Complex.exp (I * (Ω₀ : ℂ) / 2))
        = (Real.cos (Θ₀ / 2) : ℂ) * (Real.sin (Θ₀ / 2) : ℂ) *
            (Complex.exp (-I * (Ω₀ : ℂ) / 2) * Complex.exp (-I * (Ω₀ : ℂ) / 2) +
              Complex.exp (I * (Ω₀ : ℂ) / 2) * Complex.exp (I * (Ω₀ : ℂ) / 2)) := by ring
      _ = ((Real.sin Θ₀ * Real.cos Ω₀ : ℝ) : ℂ) := by rw [hexp_p, hexp_m, hsin]; push_cast; ring
  rw [hdiff, hcross]; push_cast; ring

/-- The real-angle mixed initial packet `psiMixedInit ϑ w p₀ σ` is the specialization of
`psiComplexInit` at `(cos(ϑ / 2), sin(ϑ / 2))`. -/
theorem psiMixedInit_eq_psiComplexInit (ϑ w p₀ σ : ℝ) :
    psiMixedInit ϑ w p₀ σ =
      psiComplexInit (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) w p₀ σ := by
  ext s i; fin_cases i
  · simp [Fin.zero_eta, psiMixedInit_zero, psiComplexInit_zero]
  · simp [Fin.mk_one, psiMixedInit_one, psiComplexInit_one]

private lemma cos_half_thetaPos {m : ℝ} (hm : 0 < m) (k : ℝ) :
    Real.cos (thetaPos m k / 2) =
      Real.sqrt ((Real.sqrt (k ^ 2 + m ^ 2) + k) / (2 * Real.sqrt (k ^ 2 + m ^ 2))) := by
  let E := Real.sqrt (k ^ 2 + m ^ 2)
  have hE : 0 < E := Real.sqrt_pos.mpr (by positivity)
  have hmem : thetaPos m k / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [thetaPos_def]
    exact ⟨by linarith [Real.arccos_nonneg (k / E), Real.pi_pos],
      by linarith [Real.arccos_le_pi (k / E)]⟩
  have hcos_nn : 0 ≤ Real.cos (thetaPos m k / 2) := Real.cos_nonneg_of_mem_Icc hmem
  have hsq : Real.cos (thetaPos m k / 2) ^ 2 = (E + k) / (2 * E) := by
    have htwo : Real.cos (thetaPos m k) = 2 * Real.cos (thetaPos m k / 2) ^ 2 - 1 := by
      conv_lhs => rw [show thetaPos m k = 2 * (thetaPos m k / 2) by ring, Real.cos_two_mul]
    rw [cos_thetaPos hm k] at htwo
    field_simp [hE.ne'] at htwo ⊢; linarith
  rw [← Real.sqrt_sq hcos_nn, hsq]

private lemma sin_half_thetaPos {m : ℝ} (hm : 0 < m) (k : ℝ) :
    Real.sin (thetaPos m k / 2) =
      Real.sqrt ((Real.sqrt (k ^ 2 + m ^ 2) - k) / (2 * Real.sqrt (k ^ 2 + m ^ 2))) := by
  let E := Real.sqrt (k ^ 2 + m ^ 2)
  have hE : 0 < E := Real.sqrt_pos.mpr (by positivity)
  have hmem : thetaPos m k / 2 ∈ Icc 0 Real.pi := by
    rw [thetaPos_def]
    exact ⟨by linarith [Real.arccos_nonneg (k / E)],
      by linarith [Real.arccos_le_pi (k / E), Real.pi_pos]⟩
  have hsin_nn : 0 ≤ Real.sin (thetaPos m k / 2) := Real.sin_nonneg_of_mem_Icc hmem
  have hsq : Real.sin (thetaPos m k / 2) ^ 2 = (E - k) / (2 * E) := by
    have hcos_sq : Real.cos (thetaPos m k / 2) ^ 2 = (E + k) / (2 * E) := by
      have htwo : Real.cos (thetaPos m k) = 2 * Real.cos (thetaPos m k / 2) ^ 2 - 1 := by
        conv_lhs => rw [show thetaPos m k = 2 * (thetaPos m k / 2) by ring, Real.cos_two_mul]
      rw [cos_thetaPos hm k] at htwo
      field_simp [hE.ne'] at htwo ⊢; linarith
    have hpyth := Real.cos_sq_add_sin_sq (thetaPos m k / 2)
    rw [hcos_sq] at hpyth
    field_simp [hE.ne'] at hpyth ⊢; linarith
  rw [← Real.sqrt_sq hsin_nn, hsq]

/-- For $m > 0$, `energyPacketPos m k σ` coincides with the explicit square-root positive-energy
packet of `\label{posen}` (`nptz_arxiv.tex:274–276`). -/
theorem energyPacketPos_eq_sqrt {m : ℝ} (hm : 0 < m) (k σ : ℝ) :
    energyPacketPos m k σ =
      gaussianComplexPacket
        (Real.sqrt ((Real.sqrt (k ^ 2 + m ^ 2) + k) / (2 * Real.sqrt (k ^ 2 + m ^ 2))) : ℂ)
        (Real.sqrt ((Real.sqrt (k ^ 2 + m ^ 2) - k) / (2 * Real.sqrt (k ^ 2 + m ^ 2))) : ℂ)
        σ k := by
  ext s i; fin_cases i
  · simp only [Fin.zero_eta, energyPacketPos_apply, energyPlaneWavePos_zero,
      gaussianComplexPacket_zero, cos_half_thetaPos hm k]; ring
  · simp only [Fin.mk_one, energyPacketPos_apply, energyPlaneWavePos_one,
      gaussianComplexPacket_one, sin_half_thetaPos hm k]; ring

/-- For $m > 0$, `energyPacketNeg m k σ` coincides with the explicit square-root negative-energy
packet of `\label{negen}` (`nptz_arxiv.tex:277–279`). -/
theorem energyPacketNeg_eq_sqrt {m : ℝ} (hm : 0 < m) (k σ : ℝ) :
    energyPacketNeg m k σ =
      gaussianComplexPacket
        (I * (Real.sqrt ((Real.sqrt (k ^ 2 + m ^ 2) - k) /
          (2 * Real.sqrt (k ^ 2 + m ^ 2))) : ℂ))
        (-(I * (Real.sqrt ((Real.sqrt (k ^ 2 + m ^ 2) + k) /
          (2 * Real.sqrt (k ^ 2 + m ^ 2))) : ℂ)))
        σ k := by
  have hcos_neg : Real.cos (thetaNeg m k / 2) =
      Real.sqrt ((Real.sqrt (k ^ 2 + m ^ 2) - k) / (2 * Real.sqrt (k ^ 2 + m ^ 2))) := by
    rw [thetaNeg_def, show (Real.pi - thetaPos m k) / 2 = Real.pi / 2 - thetaPos m k / 2 by ring,
      Real.cos_pi_div_two_sub, sin_half_thetaPos hm k]
  have hsin_neg : Real.sin (thetaNeg m k / 2) =
      Real.sqrt ((Real.sqrt (k ^ 2 + m ^ 2) + k) / (2 * Real.sqrt (k ^ 2 + m ^ 2))) := by
    rw [thetaNeg_def, show (Real.pi - thetaPos m k) / 2 = Real.pi / 2 - thetaPos m k / 2 by ring,
      Real.sin_pi_div_two_sub, cos_half_thetaPos hm k]
  ext s i; fin_cases i
  · simp only [Fin.zero_eta, energyPacketNeg_apply, energyPlaneWaveNeg_zero,
      gaussianComplexPacket_zero, hcos_neg]; ring
  · simp only [Fin.mk_one, energyPacketNeg_apply, energyPlaneWaveNeg_one,
      gaussianComplexPacket_one, hsin_neg]; ring

/-- For $m > 0$ and $\sigma > 0$, `energyPacketPos m k σ` has Dirac Hamiltonian expectation
$+\sqrt{k^2 + m^2}$. -/
theorem spinorL2Inner_diracHamiltonianOp_energyPacketPos {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (k : ℝ) :
    spinorL2Inner (energyPacketPos m k σ) (diracHamiltonianOp 1 m (energyPacketPos m k σ)) =
      (Real.sqrt (k ^ 2 + m ^ 2) : ℂ) := by
  have heq : energyPacketPos m k σ = gaussianSpinorPacket (thetaPos m k) 0 σ k := by
    ext s i; fin_cases i
    · change energyPlaneWavePos m k s 0 * (gaussianAmp σ s : ℂ) =
        gaussianSpinorPacket (thetaPos m k) 0 σ k s 0
      simp only [energyPlaneWavePos_zero, gaussianSpinorPacket_zero, Complex.ofReal_zero, mul_zero,
        zero_div, Complex.exp_zero, mul_one]; ring
    · change energyPlaneWavePos m k s 1 * (gaussianAmp σ s : ℂ) =
        gaussianSpinorPacket (thetaPos m k) 0 σ k s 1
      simp only [energyPlaneWavePos_one, gaussianSpinorPacket_one, Complex.ofReal_zero, mul_zero,
        zero_div, Complex.exp_zero, mul_one]; ring
  rw [heq, spinorL2Inner_diracHamiltonianOp_gaussianSpinorPacket _ _ hσ, Real.cos_zero, mul_one,
    cos_thetaPos hm k, sin_thetaPos hm k]
  congr 1
  have hpos : 0 < k ^ 2 + m ^ 2 := by positivity
  field_simp [(Real.sqrt_pos.mpr hpos).ne']; linarith [Real.sq_sqrt hpos.le]

/-- For $m > 0$ and $\sigma > 0$, `energyPacketNeg m k σ` has Dirac Hamiltonian expectation
$-\sqrt{k^2 + m^2}$. -/
theorem spinorL2Inner_diracHamiltonianOp_energyPacketNeg {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (k : ℝ) :
    spinorL2Inner (energyPacketNeg m k σ) (diracHamiltonianOp 1 m (energyPacketNeg m k σ)) =
      -(Real.sqrt (k ^ 2 + m ^ 2) : ℂ) := by
  have hexp_pos : Complex.exp (I * (Real.pi : ℂ) / 2) = I := by
    rw [show I * (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; simp
  have hexp_neg : Complex.exp (-I * (Real.pi : ℂ) / 2) = -I := by
    rw [show -I * (Real.pi : ℂ) / 2 = ((-(Real.pi / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have heq : energyPacketNeg m k σ = gaussianSpinorPacket (thetaNeg m k) Real.pi σ k := by
    ext s i; fin_cases i
    · change energyPlaneWaveNeg m k s 0 * (gaussianAmp σ s : ℂ) =
        gaussianSpinorPacket (thetaNeg m k) Real.pi σ k s 0
      simp only [energyPlaneWaveNeg_zero, gaussianSpinorPacket_zero, hexp_pos]; ring
    · change energyPlaneWaveNeg m k s 1 * (gaussianAmp σ s : ℂ) =
        gaussianSpinorPacket (thetaNeg m k) Real.pi σ k s 1
      simp only [energyPlaneWaveNeg_one, gaussianSpinorPacket_one, hexp_neg]; ring
  rw [heq, spinorL2Inner_diracHamiltonianOp_gaussianSpinorPacket _ _ hσ, thetaNeg_def,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi, cos_thetaPos hm k, sin_thetaPos hm k,
    ← Complex.ofReal_neg]
  congr 1
  have hpos : 0 < k ^ 2 + m ^ 2 := by positivity
  field_simp [(Real.sqrt_pos.mpr hpos).ne']; linarith [Real.sq_sqrt hpos.le]

end Papers.arxiv_2512_21423
