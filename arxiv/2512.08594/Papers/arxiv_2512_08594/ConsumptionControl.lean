module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Verhulst, "A conceptual model for
   growth by Capital-Education investments", arXiv:2512.08594v1 (2025-12-09),
   https://arxiv.org/abs/2512.08594v1. Original paper copyright (c) 2025 Ferdinand Verhulst,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2512_08594.Defs
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Controlling Consumption in the Capital–Education Growth Model (`arXiv:2512.08594v1`)

Formalization of Section 3 (`Controlling consumption`, lines 420–514) and Section 4 (`Discussion`,
lines 515–543) of Ferdinand Verhulst, *A conceptual model for growth by Capital-Education
investments* (`arXiv:2512.08594v1`, `Econmodel.tex`, 2025-12-09), proved under standard Lean
axioms.

## Main declarations

1. **Feedback control & 3D equilibrium**:
   - `Papers.arxiv_2512_08594.consumptionControlRate_pos_iff`,
     `Papers.arxiv_2512_08594.consumptionControlRate_neg_iff`,
     `Papers.arxiv_2512_08594.contDiffOn_controlledField`,
     `Papers.arxiv_2512_08594.isControlledEquilibrium_controlledEquilState`,
     `Papers.arxiv_2512_08594.isControlledEquilibrium_and_mem_posStateDomain_iff`,
     `Papers.arxiv_2512_08594.not_exists_controlledEquilibrium_of_one_le_add`.
2. **Fréchet linearization, characteristic factorization, and nonlinear stability**:
   - `Papers.arxiv_2512_08594.hasFDerivAt_controlledField_equil`,
     `Papers.arxiv_2512_08594.coordJacobianMatrix_controlledField_equil`,
     `Papers.arxiv_2512_08594.charpoly_controlledJacobianMatrix`,
     `Papers.arxiv_2512_08594.aeval_charpoly_controlledJacobianMatrix_eq_zero_iff`,
     `Papers.arxiv_2512_08594.isHurwitzStable_controlledJacobianMatrix`,
     `Papers.arxiv_2512_08594.exists_ball_localExpDecay_controlledField`,
     `Papers.arxiv_2512_08594.isLocallyAsymptoticallyStable_controlledField`,
     `Papers.arxiv_2512_08594.exists_nonconst_trajectory_tendsto_controlledEquilState`.
3. **Long-run output tipping share, optimal target share, and Phelps Golden Rule**:
   - `Papers.arxiv_2512_08594.strictAntiOn_controlledEquilOutput`,
     `Papers.arxiv_2512_08594.outputTippingShare`,
     `Papers.arxiv_2512_08594.lt_controlledEquilOutput_iff_lt_outputTippingShare`,
     `Papers.arxiv_2512_08594.optimalConsumptionShare`,
     `Papers.arxiv_2512_08594.controlledEquilConsumption_lt_optimalConsumptionShare`,
     `Papers.arxiv_2512_08594.goldenRuleConsumptionShare`,
     `Papers.arxiv_2512_08594.residualConsumption_equilOutput_lt_goldenRule`.
4. **Benchmark enclosures and asymptotic limit verification**:
   - `Papers.arxiv_2512_08594.benchmarkOutputTippingShare_bounds`,
     `Papers.arxiv_2512_08594.benchmarkControlledEquil_two_fifths_bounds`,
     `Papers.arxiv_2512_08594.benchmarkControlledEquil_forty_seven_hundredths_bounds`,
     `Papers.arxiv_2512_08594.benchmarkControlledEquil_eleven_twentieths_bounds`,
     `Papers.arxiv_2512_08594.benchmarkControlledEquilConsumption_reversal`,
     `Papers.arxiv_2512_08594.not_tendsto_benchmark_eleven_twentieths_claimed_limits`,
     `Papers.arxiv_2512_08594.exists_trajectory_benchmark_eleven_twentieths_not_tendsto`.

## Source correspondence

Corresponds to `arXiv:2512.08594v1` (`Econmodel.tex`, 2025-12-09):
* Phelps Golden Rule discussion (lines 438–448): `goldenRuleConsumptionShare`,
  `residualConsumption_equilOutput_lt_goldenRule`,
  `optimalConsumptionShare_eq_goldenRuleConsumptionShare_iff`.
* `\label{control}`, `\label{pcritsr}` (lines 460–492):
  `consumptionControlRate_pos_iff`, `consumptionControlRate_neg_iff`,
  `contDiffOn_controlledField`, `isControlledEquilibrium_and_mem_posStateDomain_iff`.
* `\label{pcrit}` and stability of controlled equilibrium (lines 493–503):
  `hasFDerivAt_controlledField_equil`, `charpoly_controlledJacobianMatrix`,
  `aeval_charpoly_controlledJacobianMatrix_eq_zero_iff`,
  `isHurwitzStable_controlledJacobianMatrix`, `isLocallyAsymptoticallyStable_controlledField`.
* Figures 5–6 and consumption tipping analysis (lines 422–434,
  505–513, 538–540): `outputTippingShare`, `optimalConsumptionShare`,
  `benchmarkOutputTippingShare_bounds`, `benchmarkControlledEquilConsumption_reversal`.

## Formalization Notes

In Section 3 (`Econmodel.tex`, lines 510–511), for the benchmark parameters at `p = 0.55`, the
text writes `Y(t) → 1.2` and `C(t) → 0.66` (reflecting finite-horizon simulation values on the
plotted time window), whereas the unique positive controlled equilibrium satisfies
`Y₀(0.55) ∈ (1.04, 1.05)` and `C₀(0.55) ∈ (0.57, 0.58)`
(`benchmarkControlledEquil_eleven_twentieths_bounds`,
`exists_trajectory_benchmark_eleven_twentieths_not_tendsto`). See `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2512_08594
open Filter Matrix PaperLib Polynomial Set Topology

/-! ### 1. Feedback control sign law and 3D vector-field smoothness -/

/-- `consumptionControlRate sK sR p Y` is positive iff residual consumption exceeds `p * Y`. -/
theorem consumptionControlRate_pos_iff {sK sR p Y : ℝ} :
    0 < consumptionControlRate sK sR p Y ↔ p * Y < residualConsumption sK sR Y := by
  rw [consumptionControlRate_def, sub_pos]
/-- `consumptionControlRate sK sR p Y` is negative iff residual consumption is below `p * Y`. -/
theorem consumptionControlRate_neg_iff {sK sR p Y : ℝ} :
    consumptionControlRate sK sR p Y < 0 ↔ residualConsumption sK sR Y < p * Y := by
  rw [consumptionControlRate_def, sub_neg]

/-- `controlledField` is smooth (`C^∞`) on the open positive state domain `posStateDomain`. -/
theorem contDiffOn_controlledField (α β sK δK δR p : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (controlledField α β sK δK δR p) posStateDomain := by
  have hu (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin 3 → ℝ ↦ u j) :=
    contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j
  have hY : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Fin 3 → ℝ ↦ cobbDouglasOutput α β (u 1) (u 0))
      posStateDomain := fun u hmem ↦ by
    rw [mem_posStateDomain_iff] at hmem
    exact (((hu 1).contDiffAt.rpow_const_of_ne hmem.2.ne').mul
      ((hu 0).contDiffAt.rpow_const_of_ne hmem.1.ne') |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ cobbDouglasOutput_def α β (v 1) (v 0))).contDiffWithinAt
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact ((contDiffOn_const (c := sK).mul hY).sub
      (contDiffOn_const (c := δK).mul (hu 0).contDiffOn)).congr fun _ _ ↦ by simp
  · exact (((hu 2).contDiffOn.mul hY).sub
      (contDiffOn_const (c := δR).mul (hu 1).contDiffOn)).congr fun _ _ ↦ by simp
  · exact (((contDiffOn_const (c := 1 - sK).sub (hu 2).contDiffOn).sub
      (contDiffOn_const (c := p))).mul hY).congr fun _ _ ↦ by simp

/-! ### 2. Controlled equilibrium characterization and uniqueness -/

/-- At any controlled equilibrium `u`, residual consumption equals target consumption `p * Y`. -/
theorem IsControlledEquilibrium.residualConsumption_eq {α β sK δK δR p : ℝ} {u : Fin 3 → ℝ}
    (heq : IsControlledEquilibrium α β sK δK δR p u) :
    residualConsumption sK (u 2) (cobbDouglasOutput α β (u 1) (u 0)) =
      p * cobbDouglasOutput α β (u 1) (u 0) := by
  rw [residualConsumption_def]; linarith [(isControlledEquilibrium_iff.mp heq).2.2]
/-- Any controlled equilibrium `u ∈ posStateDomain` satisfies `u 2 = controlledEquilSR sK p`. -/
theorem IsControlledEquilibrium.eq_controlledEquilSR {α β sK δK δR p : ℝ} {u : Fin 3 → ℝ}
    (hu : u ∈ posStateDomain) (heq : IsControlledEquilibrium α β sK δK δR p u) :
    u 2 = controlledEquilSR sK p := by
  rw [mem_posStateDomain_iff] at hu
  rcases mul_eq_zero.mp (isControlledEquilibrium_iff.mp heq).2.2 with hlin | hY0
  · rw [controlledEquilSR_def]; linarith
  · exact absurd hY0 (cobbDouglasOutput_pos hu.2 hu.1).ne'

private lemma log_mul_rpow_rpow {a b x y c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log ((a ^ x * b ^ y) ^ c) = c * (x * Real.log a + y * Real.log b) := by
  rw [Real.log_rpow (mul_pos (Real.rpow_pos_of_pos ha x) (Real.rpow_pos_of_pos hb y)),
    Real.log_mul (Real.rpow_pos_of_pos ha x).ne' (Real.rpow_pos_of_pos hb y).ne',
    Real.log_rpow ha, Real.log_rpow hb]
private lemma equilOutput_eq_rpow_of_pos {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    equilOutput α β sK δK sR δR =
      (sR / δR) ^ (α / (1 - α - β)) * (sK / δK) ^ (β / (1 - α - β)) := by
  have ha := div_pos hsR hδR; have hb := div_pos hsK hδK
  have hE := equilEducation_pos (α := α) (β := β) hsK hδK hsR hδR
  have hK := equilCapital_pos (α := α) (β := β) hsK hδK hsR hδR
  refine Real.log_injOn_pos (equilOutput_pos hsK hδK hsR hδR)
    (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)) ?_
  rw [equilOutput_def, cobbDouglasOutput_def,
    Real.log_mul (Real.rpow_pos_of_pos hE _).ne' (Real.rpow_pos_of_pos hK _).ne',
    Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow hE, Real.log_rpow hK, Real.log_rpow ha, Real.log_rpow hb, equilEducation_def,
    equilCapital_def, log_mul_rpow_rpow ha hb, log_mul_rpow_rpow ha hb]
  simp only [div_eq_mul_inv]; ring
private lemma equilCapital_mul_eq_mul_equilOutput {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hαβ : 1 - α - β ≠ 0) :
    δK * equilCapital α β sK δK sR δR = sK * equilOutput α β sK δK sR δR := by
  have ha := div_pos hsR hδR; have hb := div_pos hsK hδK
  have hK := equilCapital_pos (α := α) (β := β) hsK hδK hsR hδR
  have hY := equilOutput_pos (α := α) (β := β) hsK hδK hsR hδR
  refine Real.log_injOn_pos (mul_pos hδK hK) (mul_pos hsK hY) ?_
  rw [Real.log_mul hδK.ne' hK.ne', Real.log_mul hsK.ne' hY.ne',
    equilOutput_eq_rpow_of_pos hsK hδK hsR hδR, equilCapital_def, log_mul_rpow_rpow ha hb,
    Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow ha, Real.log_rpow hb, Real.log_div hsK.ne' hδK.ne']; field_simp [hαβ]; ring
private lemma equilEducation_mul_eq_mul_equilOutput {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hαβ : 1 - α - β ≠ 0) :
    δR * equilEducation α β sK δK sR δR = sR * equilOutput α β sK δK sR δR := by
  have hE : equilEducation α β sK δK sR δR = equilCapital β α sR δR sK δK := by
    rw [equilEducation_def, equilCapital_def, mul_comm ((sR / δR) ^ (1 - β)),
      show 1 - α - β = 1 - β - α by ring]
  have hY : equilOutput α β sK δK sR δR = equilOutput β α sR δR sK δK := by
    rw [equilOutput_eq_rpow_of_pos hsK hδK hsR hδR, equilOutput_eq_rpow_of_pos hsR hδR hsK hδK,
      mul_comm, show 1 - α - β = 1 - β - α by ring]
  rw [hE, hY]; exact equilCapital_mul_eq_mul_equilOutput hsR hδR hsK hδK fun h ↦ hαβ (by linarith)

/-- `controlledEquilState` is an equilibrium of `controlledField` when `sK + p < 1`. -/
theorem isControlledEquilibrium_controlledEquilState {α β sK δK δR p : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp : sK + p < 1) (hαβ : 1 - α - β ≠ 0) :
    IsControlledEquilibrium α β sK δK δR p (controlledEquilState α β sK δK δR p) := by
  have hsR : 0 < controlledEquilSR sK p := by rw [controlledEquilSR_def]; linarith
  rw [isControlledEquilibrium_iff, controlledEquilState_apply_zero,
    controlledEquilState_apply_one, controlledEquilState_apply_two, ← equilOutput_def]
  exact ⟨by linarith [equilCapital_mul_eq_mul_equilOutput hsK hδK hsR hδR hαβ],
    by linarith [equilEducation_mul_eq_mul_equilOutput hsK hδK hsR hδR hαβ],
    by rw [controlledEquilSR_def]; ring⟩

/-- Unique positive equilibrium characterization of `controlledField` for `sK + p < 1`. -/
theorem isControlledEquilibrium_and_mem_posStateDomain_iff {α β sK δK δR p : ℝ} {u : Fin 3 → ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp : sK + p < 1) (hαβ : 1 - α - β ≠ 0) :
    (u ∈ posStateDomain ∧ IsControlledEquilibrium α β sK δK δR p u) ↔
      u = controlledEquilState α β sK δK δR p := by
  have hsR : 0 < controlledEquilSR sK p := by rw [controlledEquilSR_def]; linarith
  refine ⟨fun ⟨hu, heq⟩ ↦ ?_, fun h ↦ h ▸ ⟨controlledEquilState_mem_posStateDomain hsK hδK hsR hδR,
    isControlledEquilibrium_controlledEquilState hsK hδK hδR hp hαβ⟩⟩
  have hu2 : u 2 = controlledEquilSR sK p := heq.eq_controlledEquilSR hu
  rw [mem_posStateDomain_iff] at hu; obtain ⟨h0, h1, _⟩ := isControlledEquilibrium_iff.mp heq
  rw [hu2] at h1; set Y : ℝ := cobbDouglasOutput α β (u 1) (u 0)
  have hY : 0 < Y := cobbDouglasOutput_pos hu.2 hu.1
  have hK_eq : u 0 = (sK / δK) * Y := by field_simp [hδK.ne']; linarith
  have hE_eq : u 1 = (controlledEquilSR sK p / δR) * Y := by field_simp [hδR.ne']; linarith
  have ha := div_pos hsR hδR; have hb := div_pos hsK hδK
  have hL : Real.log Y = α * (Real.log (controlledEquilSR sK p / δR) + Real.log Y) +
      β * (Real.log (sK / δK) + Real.log Y) := by
    conv_lhs => rw [show Y = (u 1) ^ α * (u 0) ^ β from cobbDouglasOutput_def _ _ _ _,
      Real.log_mul (Real.rpow_pos_of_pos hu.2 _).ne' (Real.rpow_pos_of_pos hu.1 _).ne',
      Real.log_rpow hu.2, Real.log_rpow hu.1, hE_eq, hK_eq,
      Real.log_mul ha.ne' hY.ne', Real.log_mul hb.ne' hY.ne']
  have hY_val : Y = equilOutput α β sK δK (controlledEquilSR sK p) δR :=
    Real.log_injOn_pos.eq_iff hY (equilOutput_pos hsK hδK hsR hδR) |>.mp (by
      rw [equilOutput_eq_rpow_of_pos hsK hδK hsR hδR,
        Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne',
        Real.log_rpow ha, Real.log_rpow hb]; field_simp [hαβ]; linarith)
  have hcap := equilCapital_mul_eq_mul_equilOutput (α := α) (β := β) hsK hδK hsR hδR hαβ
  have hedu := equilEducation_mul_eq_mul_equilOutput (α := α) (β := β) hsK hδK hsR hδR hαβ
  ext i; fin_cases i
  · simp only [Fin.zero_eta, controlledEquilState_apply_zero, hK_eq, hY_val]
    field_simp [hδK.ne']; linarith
  · simp only [Fin.mk_one, controlledEquilState_apply_one, hE_eq, hY_val]
    field_simp [hδR.ne']; linarith
  · simpa using hu2

/-- When `0 < δR` and `1 ≤ sK + p`, no equilibrium of `controlledField` lies in `posStateDomain`. -/
theorem not_exists_controlledEquilibrium_of_one_le_add {α β sK δK δR p : ℝ} (hδR : 0 < δR)
    (hp : 1 ≤ sK + p) : ¬ ∃ u ∈ posStateDomain, IsControlledEquilibrium α β sK δK δR p u := by
  rintro ⟨u, hu, heq⟩; rw [mem_posStateDomain_iff] at hu
  have hu2 : u 2 ≤ 0 := by
    rw [heq.eq_controlledEquilSR (mem_posStateDomain_iff.mpr hu), controlledEquilSR_def]; linarith
  have hY : 0 < cobbDouglasOutput α β (u 1) (u 0) := cobbDouglasOutput_pos hu.2 hu.1
  linarith [(isControlledEquilibrium_iff.mp heq).2.1, mul_pos hδR hu.2,
    mul_nonpos_of_nonpos_of_nonneg hu2 hY.le]

/-! ### 3. Fréchet linearization, characteristic polynomial factorization, and stability -/

/-- Trace of `controlledJacobianMatrix`. -/
theorem trace_controlledJacobianMatrix (α β sK δK sR δR Y₀ : ℝ) :
    (controlledJacobianMatrix α β sK δK sR δR Y₀).trace = (β - 1) * δK + (α - 1) * δR - Y₀ := by
  simp [Matrix.trace, Fin.sum_univ_three]; ring
/-- Block-triangular determinant factorization of `controlledJacobianMatrix`. -/
theorem det_controlledJacobianMatrix_eq_neg_mul_det (α β sK δK sR δR Y₀ : ℝ) :
    (controlledJacobianMatrix α β sK δK sR δR Y₀).det =
      -Y₀ * (basicJacobianMatrix α β sK δK sR δR).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]; simp; ring
/-- Closed-form determinant of `controlledJacobianMatrix` when `sK ≠ 0` and `sR ≠ 0`. -/
theorem det_controlledJacobianMatrix {α β sK δK sR δR Y₀ : ℝ} (hsK : sK ≠ 0) (hsR : sR ≠ 0) :
    (controlledJacobianMatrix α β sK δK sR δR Y₀).det = -Y₀ * (1 - α - β) * δK * δR := by
  rw [det_controlledJacobianMatrix_eq_neg_mul_det, Matrix.det_fin_two]
  simp only [basicJacobianMatrix_apply_zero_zero, basicJacobianMatrix_apply_zero_one,
    basicJacobianMatrix_apply_one_zero, basicJacobianMatrix_apply_one_one]
  field_simp [hsK, hsR]; ring

/-- Fréchet derivative of `controlledField` at `controlledEquilState`. -/
theorem hasFDerivAt_controlledField_equil {α β sK δK δR p : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp : sK + p < 1) (hαβ : 1 - α - β ≠ 0) :
    HasFDerivAt (controlledField α β sK δK δR p)
      (LinearMap.toContinuousLinearMap (controlledJacobianMatrix α β sK δK (controlledEquilSR sK p)
        δR (controlledEquilOutput α β sK δK δR p)).mulVecLin)
      (controlledEquilState α β sK δK δR p) := by
  set sR : ℝ := controlledEquilSR sK p
  have hsR : 0 < sR := by dsimp [sR]; rw [controlledEquilSR_def]; linarith
  set u₀ := controlledEquilState α β sK δK δR p; set Y₀ := controlledEquilOutput α β sK δK δR p
  set K₀ := equilCapital α β sK δK sR δR; set E₀ := equilEducation α β sK δK sR δR
  have hK₀ : 0 < K₀ := equilCapital_pos hsK hδK hsR hδR
  have hE₀ : 0 < E₀ := equilEducation_pos hsK hδK hsR hδR
  have ⟨hu₀0, hu₀1, hu₀2⟩ : u₀ 0 = K₀ ∧ u₀ 1 = E₀ ∧ u₀ 2 = sR := by simp [u₀, K₀, E₀, sR]
  have hY₀_eq : E₀ ^ α * K₀ ^ β = Y₀ := by
    rw [← cobbDouglasOutput_def, ← equilOutput_def, ← controlledEquilOutput_def]
  have hK_rel : δK * K₀ = sK * Y₀ := by
    simpa [K₀, Y₀, sR, controlledEquilOutput_def] using
      equilCapital_mul_eq_mul_equilOutput (α := α) (β := β) hsK hδK hsR hδR hαβ
  have hE_rel : δR * E₀ = sR * Y₀ := by
    simpa [E₀, Y₀, sR, controlledEquilOutput_def] using
      equilEducation_mul_eq_mul_equilOutput (α := α) (β := β) hsK hδK hsR hδR hαβ
  have hdE := (Real.hasDerivAt_rpow_const (p := α) (Or.inl (hu₀1 ▸ hE₀.ne'))).comp_hasFDerivAt
    u₀ (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) u₀)
  have hdK := (Real.hasDerivAt_rpow_const (p := β) (Or.inl (hu₀0 ▸ hK₀.ne'))).comp_hasFDerivAt
    u₀ (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) u₀)
  have hdY : HasFDerivAt (fun u : Fin 3 → ℝ ↦ cobbDouglasOutput α β (u 1) (u 0))
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).smulRight (β * (δK / sK)) +
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).smulRight (α * (δR / sR))) u₀ := by
    refine ((hdE.mul hdK).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun u ↦ by simp [cobbDouglasOutput_def])).congr_fderiv ?_
    ext v; simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.proj_apply, hu₀0, hu₀1, smul_eq_mul, Function.comp_apply]
    have hE_pow : E₀ ^ (α - 1) * K₀ ^ β = δR / sR := by
      rw [Real.rpow_sub_one hE₀.ne', div_mul_eq_mul_div, hY₀_eq,
        div_eq_div_iff hE₀.ne' hsR.ne']; linarith
    have hK_pow : E₀ ^ α * K₀ ^ (β - 1) = δK / sK := by
      rw [Real.rpow_sub_one hK₀.ne', mul_div_assoc', hY₀_eq,
        div_eq_div_iff hK₀.ne' hsK.ne']; linarith
    linear_combination v 0 * β * hK_pow + v 1 * α * hE_pow
  have hg_val : cobbDouglasOutput α β (u₀ 1) (u₀ 0) = Y₀ := by
    rw [cobbDouglasOutput_def, hu₀1, hu₀0, hY₀_eq]
  set L := LinearMap.toContinuousLinearMap (controlledJacobianMatrix α β sK δK sR δR Y₀).mulVecLin
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun u ↦ controlledField α β sK δK δR p u i)
      ((ContinuousLinearMap.proj i).comp L) u₀ := fun i ↦ by
    fin_cases i
    · refine ((((hasFDerivAt_const sK u₀).mul hdY).sub ((hasFDerivAt_const δK u₀).mul
        (hasFDerivAt_apply 0 u₀))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_fderiv ?_
      ext v; simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [hsK.ne', hsR.ne']; ring
    · refine ((((hasFDerivAt_apply 2 u₀).mul hdY).sub ((hasFDerivAt_const δR u₀).mul
        (hasFDerivAt_apply 1 u₀))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_fderiv ?_
      ext v; simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu₀2, hg_val]
      field_simp [hsK.ne', hsR.ne']; ring
    · have hsub_val : 1 - sK - u₀ 2 - p = 0 := by
        rw [hu₀2]; dsimp [sR]; rw [controlledEquilSR_def]; ring
      refine (((((hasFDerivAt_const (1 - sK) u₀).sub (hasFDerivAt_apply 2 u₀)).sub
        (hasFDerivAt_const p u₀)).mul hdY).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_fderiv ?_
      ext v; simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hsub_val, hg_val]
  exact (hasFDerivAt_pi.mpr hcoord).congr_fderiv (by ext v i; rfl)

/-- `Dynamics.coordJacobianMatrix` of `controlledField` at `controlledEquilState`. -/
theorem coordJacobianMatrix_controlledField_equil {α β sK δK δR p : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp : sK + p < 1) (hαβ : 1 - α - β ≠ 0) :
    Dynamics.coordJacobianMatrix (controlledField α β sK δK δR p)
      (controlledEquilState α β sK δK δR p) =
      controlledJacobianMatrix α β sK δK (controlledEquilSR sK p) δR
        (controlledEquilOutput α β sK δK δR p) := by
  have hf := hasFDerivAt_controlledField_equil (α := α) (β := β) hsK hδK hδR hp hαβ
  refine Matrix.ext fun i j ↦ ?_
  have hi := (hasFDerivAt_apply (𝕜 := ℝ) i _).comp _ hf
  rw [Dynamics.coordJacobianMatrix_def, Matrix.of_apply, Dynamics.partialDeriv_def]
  exact (ContinuousLinearMap.ext_iff.mp hi.fderiv (Pi.single j 1)).trans (by simp)

/-- Block-triangular factorization of `(controlledJacobianMatrix α β sK δK sR δR Y₀).charpoly`. -/
theorem charpoly_controlledJacobianMatrix (α β sK δK sR δR Y₀ : ℝ) :
    (controlledJacobianMatrix α β sK δK sR δR Y₀).charpoly =
      (basicJacobianMatrix α β sK δK sR δR).charpoly * (Polynomial.X + Polynomial.C Y₀) := by
  rw [Matrix.charpoly_fin_three_eq, trace_controlledJacobianMatrix,
    det_controlledJacobianMatrix_eq_neg_mul_det, Matrix.charpoly_fin_two,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [controlledJacobianMatrix_apply_zero_zero, controlledJacobianMatrix_apply_zero_one,
    controlledJacobianMatrix_apply_zero_two, controlledJacobianMatrix_apply_one_zero,
    controlledJacobianMatrix_apply_one_one, controlledJacobianMatrix_apply_one_two,
    controlledJacobianMatrix_apply_two_zero, controlledJacobianMatrix_apply_two_one,
    controlledJacobianMatrix_apply_two_two, basicJacobianMatrix_apply_zero_zero,
    basicJacobianMatrix_apply_zero_one, basicJacobianMatrix_apply_one_zero,
    basicJacobianMatrix_apply_one_one, map_zero, map_add, map_sub, map_mul, map_neg]; ring
/-- Eigenvalue characterization of `controlledJacobianMatrix`. -/
theorem aeval_charpoly_controlledJacobianMatrix_eq_zero_iff (α β sK δK sR δR Y₀ : ℝ) (μ : ℂ) :
    Polynomial.aeval μ (controlledJacobianMatrix α β sK δK sR δR Y₀).charpoly = 0 ↔
      Polynomial.aeval μ (basicJacobianMatrix α β sK δK sR δR).charpoly = 0 ∨ μ = -(Y₀ : ℂ) := by
  rw [charpoly_controlledJacobianMatrix, map_mul, mul_eq_zero, map_add, aeval_X, aeval_C,
    Complex.coe_algebraMap, add_eq_zero_iff_eq_neg]

/-- Hurwitz stability of `controlledJacobianMatrix` at `controlledEquilState`. -/
theorem isHurwitzStable_controlledJacobianMatrix {α β sK δK δR p : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp : sK + p < 1) :
    (controlledJacobianMatrix α β sK δK (controlledEquilSR sK p) δR
      (controlledEquilOutput α β sK δK δR p)).IsHurwitzStable := by
  have hsR : 0 < controlledEquilSR sK p := by rw [controlledEquilSR_def]; linarith
  have hY₀ : 0 < controlledEquilOutput α β sK δK δR p := controlledEquilOutput_pos hsK hδK hsR hδR
  have hbasic : (basicJacobianMatrix α β sK δK (controlledEquilSR sK p) δR).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [basicJacobianMatrix_apply_zero_zero, basicJacobianMatrix_apply_zero_one,
      basicJacobianMatrix_apply_one_zero, basicJacobianMatrix_apply_one_one]
    refine ⟨by nlinarith, ?_⟩
    rw [show (β - 1) * δK * ((α - 1) * δR) - α * (sK / controlledEquilSR sK p) * δR *
      (β * (controlledEquilSR sK p / sK) * δK) = (1 - α - β) * δK * δR by
        field_simp [hsK.ne', hsR.ne']; ring]
    exact mul_pos (mul_pos (by linarith) hδK) hδR
  rw [Matrix.isHurwitzStable_iff]; intro z hz
  rcases (aeval_charpoly_controlledJacobianMatrix_eq_zero_iff _ _ _ _ _ _ _ z).mp hz with h2 | h3
  · exact Matrix.isHurwitzStable_iff.mp hbasic z h2
  · rw [h3, Complex.neg_re, Complex.ofReal_re]; linarith

/-- Local exponential stability (with prescribed ball radius `r > 0`) of `controlledEquilState`. -/
theorem exists_ball_localExpDecay_controlledField {α β sK δK δR p r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp : sK + p < 1) (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (controlledField α β sK δK δR p (x t)) (Set.Ici 0) t) →
        ‖x 0 - controlledEquilState α β sK δK δR p‖ < δ → ∀ t ≥ (0 : ℝ),
          ‖x t - controlledEquilState α β sK δK δR p‖ < r ∧
            ‖x t - controlledEquilState α β sK δK δR p‖ ≤
              K * Real.exp (-γ * t) * ‖x 0 - controlledEquilState α β sK δK δR p‖ := by
  have hαβ_ne : 1 - α - β ≠ 0 := by linarith
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    ((isControlledEquilibrium_def _ _ _ _ _ _ _).mp
      (isControlledEquilibrium_controlledEquilState hsK hδK hδR hp hαβ_ne))
    (hasFDerivAt_controlledField_equil hsK hδK hδR hp hαβ_ne)
    (isHurwitzStable_controlledJacobianMatrix hα hβ hαβ hsK hδK hδR hp)

private lemma lt_barrier_Icc_of_nonpos {V V' : ℝ → ℝ} {T B : ℝ} (hV : ContinuousOn V (Set.Icc 0 T))
    (hVd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s) (hV0 : V 0 < B)
    (hdec : ∀ s ∈ Set.Ico 0 T, V s ≤ B → V' s ≤ 0) : ∀ t ∈ Set.Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  have hV_sub : ContinuousOn V (Set.Icc 0 t) := hV.mono (Set.Icc_subset_Icc_right ht.2)
  have hmem : sInf {s ∈ Set.Icc 0 t | B ≤ V s} ∈ {s ∈ Set.Icc 0 t | B ≤ V s} :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Set.Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩) (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le) ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]
private lemma isLyapunovStable_of_hasFDerivAt_matrix_isHurwitzStable
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) : ODE.IsLyapunovStable f x₀ := by
  let H := EuclideanSpace ℝ (Fin 3)
  let e : (Fin 3 → ℝ) ≃L[ℝ] H := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap J.mulVecLin
  let B : H →L[ℝ] H := (e : (Fin 3 → ℝ) →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] (Fin 3 → ℝ)))
  have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ)
  let g : H → H := fun y ↦ e (f (e.symm y)); let y₀ : H := e x₀
  have hg0 : g y₀ = 0 := by simp [g, y₀, hf0]
  have hgderiv : HasFDerivAt g B y₀ := (e : (Fin 3 → ℝ) →L[ℝ] H).hasFDerivAt.comp y₀
    (((show HasFDerivAt f A (e.symm y₀) by simpa [y₀] using hfderiv)).comp y₀
      (e.symm : H →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt)
  refine (ODE.isLyapunovStable_conj_iff e f x₀).mp
    (ODE.isLyapunovStable_iff.mpr ⟨hg0, fun ε hε ↦ ?_⟩)
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1)); have hc₁ : 0 < c₁ := by positivity
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hgderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  let ρ : ℝ := min ε ρ₁; have hρ : 0 < ρ := lt_min hε hρ₁
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2; have hBbar : 0 < Bbar := by positivity
  refine ⟨Real.sqrt (Bbar / c₂), Real.sqrt_pos.mpr (div_pos hBbar hc₂), fun T _ y hy hy0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (y s - y₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (y s - y₀) (g (y s))
  have hsq := sq_lt_sq' (by linarith [norm_nonneg (y 0 - y₀)]) hy0
  rw [Real.sq_sqrt (div_pos hBbar hc₂).le] at hsq
  have hV0 : V 0 < Bbar := ((le_abs_self _).trans ((hub _ _).trans_eq (by ring))).trans_lt
    ((mul_lt_mul_of_pos_left hsq hc₂).trans_eq (mul_div_cancel₀ Bbar hc₂.ne'))
  have hbelow : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hB.le_lyapunovQuadratic u).trans hu) hc₁)
      (by positivity)
  have hVt := lt_barrier_Icc_of_nonpos (V := V) (V' := V')
    (hB.continuous_lyapunovQuadratic.comp_continuousOn (hy.continuousOn.sub continuousOn_const))
    (fun s hs ↦
      hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hy.hasDerivWithinAt_Ici hs).sub_const y₀))
    hV0 (fun s _ hVs ↦ by
      set u : H := y s - y₀; set w : H := g (y s) - B u
      have hu_lt : dist (y s) y₀ < ρ₁ := dist_eq_norm (y s) y₀ ▸
        (hbelow u hVs).trans_lt ((half_lt_self hρ).trans_le (min_le_right ε ρ₁))
      have hrem_s : ‖w‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
        simpa only [hg0, sub_zero, u, w] using hrem hu_lt
      have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
        dsimp only [V']; rw [show g (y s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right,
          mul_add, hB.two_mul_lyapunovBilinForm_apply]
      have hbd := ((le_abs_self _).trans (hub u w)).trans
        ((mul_le_mul_of_nonneg_left hrem_s (by positivity)).trans_eq
          (by field_simp [hc₂.ne'] : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2))
      rw [hV's]; linarith [sq_nonneg ‖u‖]) t ht
  exact (hbelow (y t - y₀) hVt.le).trans_lt ((half_lt_self hρ).trans_le (min_le_left ε ρ₁))

/-- Nonlinear local asymptotic stability of `controlledEquilState` under `controlledField`. -/
theorem isLocallyAsymptoticallyStable_controlledField {α β sK δK δR p : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp : sK + p < 1) :
    ODE.IsLocallyAsymptoticallyStable (controlledField α β sK δK δR p)
      (controlledEquilState α β sK δK δR p) := by
  have hαβ_ne : 1 - α - β ≠ 0 := by linarith
  have hf0 := (isControlledEquilibrium_def _ _ _ _ _ _ _).mp
    (isControlledEquilibrium_controlledEquilState (α := α) (β := β) hsK hδK hδR hp hαβ_ne)
  obtain ⟨δ, hδ, K, _, γ, hγ, hdec⟩ :=
    exists_ball_localExpDecay_controlledField hα hβ hαβ hsK hδK hδR hp one_pos
  refine ODE.isLocallyAsymptoticallyStable_iff.mpr
    ⟨isLyapunovStable_of_hasFDerivAt_matrix_isHurwitzStable hf0
      (hasFDerivAt_controlledField_equil hsK hδK hδR hp hαβ_ne)
      (isHurwitzStable_controlledJacobianMatrix hα hβ hαβ hsK hδK hδR hp),
      δ, hδ.1, fun x hx hx0 ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t ↦ K * Real.exp (-γ * t) *
      ‖x 0 - controlledEquilState α β sK δK δR p‖)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdec x hx.continuousOn hx.2.2 hx0 t ht).2
  · simpa [mul_zero, zero_mul] using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul K).mul_const
        ‖x 0 - controlledEquilState α β sK δK δR p‖

/-- Existence of a genuine non-stationary global forward trajectory of `controlledField` in
`posStateDomain` with `u t 2 ∈ Ioo 0 1` converging to `controlledEquilState` when `0 < α, β`,
`α + β < 1`, `0 < sK`, `0 < δK, δR`, `0 < p`, and `sK + p < 1`. -/
theorem exists_nonconst_trajectory_tendsto_controlledEquilState {α β sK δK δR p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp₀ : 0 < p) (hp : sK + p < 1) :
    ∃ u : ℝ → Fin 3 → ℝ,
      u 0 ≠ controlledEquilState α β sK δK δR p ∧
      (∀ t ∈ Set.Ici (0 : ℝ), u t ∈ posStateDomain ∧ u t 2 ∈ Set.Ioo 0 1 ∧
        HasDerivAt u (controlledField α β sK δK δR p (u t)) t) ∧
      Tendsto u atTop (𝓝 (controlledEquilState α β sK δK δR p)) := by
  set u₀ := controlledEquilState α β sK δK δR p
  have hsR : 0 < controlledEquilSR sK p := by rw [controlledEquilSR_def]; linarith
  have hsR1 : controlledEquilSR sK p < 1 := by rw [controlledEquilSR_def]; linarith
  have hmem₀ := mem_posStateDomain_iff.mp (controlledEquilState_mem_posStateDomain hsK hδK hsR hδR :
    u₀ ∈ posStateDomain)
  have hu₀2_pos : 0 < u₀ 2 := by simpa [u₀] using hsR
  have hu₀2_lt : 0 < 1 - u₀ 2 := by
    have : u₀ 2 < 1 := by simpa [u₀] using hsR1
    linarith
  let r : ℝ := (1 / 2) * min (u₀ 0) (min (u₀ 1) (min (u₀ 2) (1 - u₀ 2)))
  have hr : 0 < r := mul_pos (by norm_num)
    (lt_min hmem₀.1 (lt_min hmem₀.2 (lt_min hu₀2_pos hu₀2_lt)))
  have hball_dom : ∀ v ∈ Metric.closedBall u₀ r, v ∈ posStateDomain ∧ v 2 ∈ Set.Ioo 0 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    have hc (i : Fin 3) : |v i - u₀ i| ≤ r := (norm_le_pi_norm (v - u₀) i).trans hv
    have hr0 : r ≤ (1 / 2) * u₀ 0 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have hr1 : r ≤ (1 / 2) * u₀ 1 := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hr2 : r ≤ (1 / 2) * u₀ 2 := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
    have hr3 : r ≤ (1 / 2) * (1 - u₀ 2) := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
    refine ⟨mem_posStateDomain_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [(abs_le.mp (hc 0)).1, hmem₀.1]
    · linarith [(abs_le.mp (hc 1)).1, hmem₀.2]
    · linarith [(abs_le.mp (hc 2)).1, hu₀2_pos]
    · linarith [(abs_le.mp (hc 2)).2, hu₀2_lt]
  have hlas := isLocallyAsymptoticallyStable_controlledField hα hβ hαβ hsK hδK hδR hp
  obtain ⟨δ₁, hδ₁, hlyap⟩ := (ODE.isLyapunovStable_iff.mp hlas.isLyapunovStable).2 r hr
  obtain ⟨δ₂, hδ₂, K, _, γ, hγ, hdec⟩ :=
    exists_ball_localExpDecay_controlledField hα hβ hαβ hsK hδK hδR hp hr
  let ε : ℝ := min δ₁ δ₂ / 2
  have hε : 0 < ε := half_pos (lt_min hδ₁ hδ₂.1)
  let x₀ : Fin 3 → ℝ := u₀ + Pi.single 0 ε
  have hx₀_sub : ‖x₀ - u₀‖ = ε := by
    simp only [x₀, add_sub_cancel_left, Pi.norm_single, Real.norm_of_nonneg hε.le]
  have hx₀_ball : x₀ ∈ Metric.closedBall u₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, hx₀_sub]
    have h1 : ε < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂.1)).trans_le (min_le_right _ _)
    exact (h1.trans hδ₂.2).le
  have hc1 : ContDiffOn ℝ 1 (controlledField α β sK δK δR p) posStateDomain :=
    (contDiffOn_controlledField α β sK δK δR p).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  obtain ⟨u, hu0, hu_sol, -⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_posStateDomain hc1 (hball_dom x₀ hx₀_ball).1 (isCompact_closedBall u₀ r)
    (fun v hv ↦ (hball_dom v hv).1)
    (fun T δ _ hδ0 hδ t ht ↦ by
      have hloc : ODE.IsLocalForwardODESol (controlledField α β sK δK δR p) Set.univ (δ 0) t δ :=
        ODE.isLocalForwardODESol_iff.mpr ⟨ht.1, rfl, fun _ _ ↦ trivial,
          fun s hs ↦ (hδ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.mono Set.Icc_subset_Ici_self⟩
      have hlt : ‖δ t - u₀‖ < r := hlyap t ht.1 δ hloc
        (by rw [hδ0, hx₀_sub]
            exact (half_lt_self (lt_min hδ₁ hδ₂.1)).trans_le (min_le_left _ _))
        t ⟨ht.1, le_rfl⟩
      exact Metric.mem_closedBall.mpr (dist_eq_norm (δ t) u₀ ▸ hlt.le))
  have hu_ne : u 0 ≠ u₀ := fun h ↦ by
    have : ‖x₀ - u₀‖ = 0 := by rw [← hu0, h, sub_self, norm_zero]
    linarith [hx₀_sub, hε]
  have hu_cont : ContinuousOn u (Set.Ici 0) :=
    fun t ht ↦ (hu_sol t ht).2.2.continuousAt.continuousWithinAt
  have hu_lim : Tendsto u atTop (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun t ↦ K * Real.exp (-γ * t) * ‖u 0 - u₀‖)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hdec u hu_cont (fun s hs ↦ (hu_sol s hs).2.2.hasDerivWithinAt)
        (by rw [hu0, hx₀_sub]
            exact (half_lt_self (lt_min hδ₁ hδ₂.1)).trans_le (min_le_right _ _)) t ht).2
    · simpa [mul_zero, zero_mul] using ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul K).mul_const ‖u 0 - u₀‖
  exact ⟨u, hu_ne, fun t ht ↦ ⟨(hu_sol t ht).1, (hball_dom (u t) (hu_sol t ht).2.1).2,
    (hu_sol t ht).2.2⟩, hu_lim⟩

/-! ### 4. Long-run output, tipping points, and Phelps Golden Rule comparison -/

/-- Closed-form power representation of `controlledEquilOutput` on `Set.Iic (1 - sK)`. -/
theorem controlledEquilOutput_eq_rpow {α β sK δK δR p : ℝ} (hα : 0 < α) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp : p ≤ 1 - sK) :
    controlledEquilOutput α β sK δK δR p =
      ((1 - sK - p) / δR) ^ (α / (1 - α - β)) * (sK / δK) ^ (β / (1 - α - β)) := by
  rcases hp.eq_or_lt with rfl | hlt
  · rw [controlledEquilOutput_def, equilOutput_def, equilEducation_def, controlledEquilSR_def,
      show 1 - sK - (1 - sK) = 0 by ring, zero_div, Real.zero_rpow (by linarith : 1 - β ≠ 0),
      zero_mul, Real.zero_rpow (inv_ne_zero (by linarith)), cobbDouglasOutput_zero_left hα,
      Real.zero_rpow (div_ne_zero hα.ne' (by linarith)), zero_mul]
  · rw [controlledEquilOutput_def, equilOutput_eq_rpow_of_pos hsK hδK
      (by rw [controlledEquilSR_def]; linarith) hδR, controlledEquilSR_def]
/-- Strict antitonicity of `controlledEquilOutput` in `p` on `Set.Iic (1 - sK)`. -/
theorem strictAntiOn_controlledEquilOutput {α β sK δK δR : ℝ} (hα : 0 < α) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) :
    StrictAntiOn (controlledEquilOutput α β sK δK δR) (Set.Iic (1 - sK)) :=
  fun p₁ hp₁ p₂ hp₂ h ↦ by
    rw [controlledEquilOutput_eq_rpow hα hαβ hsK hδK hδR hp₁,
      controlledEquilOutput_eq_rpow hα hαβ hsK hδK hδR hp₂]
    exact mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow (div_nonneg (by linarith [mem_Iic.mp hp₂]) hδR.le)
        (div_lt_div_of_pos_right (by linarith) hδR) (div_pos hα (by linarith)))
      (Real.rpow_pos_of_pos (div_pos hsK hδK) _)
/-- Increasing `p₁ < p₂ < 1 - sK` strictly reduces `controlledEquilOutput`. -/
theorem controlledEquilOutput_lt_of_lt {α β sK δK δR p₁ p₂ : ℝ} (hα : 0 < α) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1 - sK) :
    controlledEquilOutput α β sK δK δR p₂ < controlledEquilOutput α β sK δK δR p₁ :=
  strictAntiOn_controlledEquilOutput hα hαβ hsK hδK hδR (hp₁₂.trans hp₂).le hp₂.le hp₁₂

/-- Critical consumption target share separating long-run output growth from decline. -/
noncomputable def outputTippingShare (α β sK δK δR YInit : ℝ) : ℝ :=
  1 - sK - δR * (YInit ^ (1 - α - β) * (sK / δK) ^ (-β)) ^ (α⁻¹)
theorem outputTippingShare_def (α β sK δK δR YInit : ℝ) : outputTippingShare α β sK δK δR YInit =
    1 - sK - δR * (YInit ^ (1 - α - β) * (sK / δK) ^ (-β)) ^ (α⁻¹) := by rfl
private lemma outputTippingShare_lt_one_sub {α β sK δK δR YInit : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hY : 0 < YInit) :
    outputTippingShare α β sK δK δR YInit < 1 - sK := by
  rw [outputTippingShare_def]
  linarith [mul_pos hδR (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hY (1 - α - β))
    (Real.rpow_pos_of_pos (div_pos hsK hδK) (-β))) (α⁻¹))]
/-- At `p = outputTippingShare α β sK δK δR YInit`, long-run output equals `YInit`. -/
theorem controlledEquilOutput_outputTippingShare {α β sK δK δR YInit : ℝ} (hα : 0 < α)
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hY : 0 < YInit) :
    controlledEquilOutput α β sK δK δR (outputTippingShare α β sK δK δR YInit) = YInit := by
  have hlt := outputTippingShare_lt_one_sub (α := α) (β := β) hsK hδK hδR hY
  have hb := div_pos hsK hδK
  have hbase := mul_pos (Real.rpow_pos_of_pos hY (1 - α - β)) (Real.rpow_pos_of_pos hb (-β))
  rw [controlledEquilOutput_eq_rpow hα hαβ hsK hδK hδR hlt.le, outputTippingShare_def,
    show (1 - sK - (1 - sK - δR * (YInit ^ (1 - α - β) * (sK / δK) ^ (-β)) ^ (α⁻¹))) / δR =
      (YInit ^ (1 - α - β) * (sK / δK) ^ (-β)) ^ (α⁻¹) by field_simp [hδR.ne']; ring,
    ← Real.rpow_mul hbase.le, show α⁻¹ * (α / (1 - α - β)) = (1 - α - β)⁻¹ by field_simp [hα.ne'],
    Real.mul_rpow (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg hb.le _),
    ← Real.rpow_mul hY.le, ← Real.rpow_mul hb.le, mul_inv_cancel₀ (by linarith), Real.rpow_one,
    mul_assoc, ← Real.rpow_add hb, show -β * (1 - α - β)⁻¹ + β / (1 - α - β) = 0 by
      rw [div_eq_mul_inv]; ring, Real.rpow_zero, mul_one]
/-- Long-run output exceeds `YInit` iff `p < outputTippingShare`. -/
theorem lt_controlledEquilOutput_iff_lt_outputTippingShare {α β sK δK δR YInit p : ℝ} (hα : 0 < α)
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hY : 0 < YInit)
    (hp : p < 1 - sK) :
    YInit < controlledEquilOutput α β sK δK δR p ↔ p < outputTippingShare α β sK δK δR YInit := by
  conv_lhs => rw [← controlledEquilOutput_outputTippingShare hα hαβ hsK hδK hδR hY]
  exact (strictAntiOn_controlledEquilOutput hα hαβ hsK hδK hδR).lt_iff_gt
    (outputTippingShare_lt_one_sub hsK hδK hδR hY).le hp.le
/-- Long-run output equals `YInit` iff `p = outputTippingShare`. -/
theorem controlledEquilOutput_eq_iff_eq_outputTippingShare {α β sK δK δR YInit p : ℝ} (hα : 0 < α)
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hY : 0 < YInit)
    (hp : p < 1 - sK) :
    controlledEquilOutput α β sK δK δR p = YInit ↔ p = outputTippingShare α β sK δK δR YInit := by
  conv_lhs => rw [← controlledEquilOutput_outputTippingShare hα hαβ hsK hδK hδR hY]
  exact (strictAntiOn_controlledEquilOutput hα hαβ hsK hδK hδR).injOn.eq_iff hp.le
    (outputTippingShare_lt_one_sub hsK hδK hδR hY).le
/-- Long-run output falls below `YInit` iff `outputTippingShare < p`. -/
theorem controlledEquilOutput_lt_iff_outputTippingShare_lt {α β sK δK δR YInit p : ℝ} (hα : 0 < α)
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hY : 0 < YInit)
    (hp : p < 1 - sK) :
    controlledEquilOutput α β sK δK δR p < YInit ↔ outputTippingShare α β sK δK δR YInit < p := by
  conv_lhs => rw [← controlledEquilOutput_outputTippingShare hα hαβ hsK hδK hδR hY]
  exact (strictAntiOn_controlledEquilOutput hα hαβ hsK hδK hδR).lt_iff_gt hp.le
    (outputTippingShare_lt_one_sub hsK hδK hδR hY).le

/-- Target consumption share maximizing `controlledEquilConsumption` for fixed `sK`. -/
noncomputable def optimalConsumptionShare (α β sK : ℝ) : ℝ := (1 - sK) * (1 - α - β) / (1 - β)
theorem optimalConsumptionShare_def (α β sK : ℝ) :
    optimalConsumptionShare α β sK = (1 - sK) * (1 - α - β) / (1 - β) := by rfl
/-- When `0 < α`, `α + β < 1`, and `sK < 1`, `optimalConsumptionShare α β sK ∈ Ioo 0 (1 - sK)`. -/
theorem optimalConsumptionShare_mem_Ioo {α β sK : ℝ}
    (hα : 0 < α) (hαβ : α + β < 1) (hsK1 : sK < 1) :
    optimalConsumptionShare α β sK ∈ Set.Ioo 0 (1 - sK) := by
  rw [optimalConsumptionShare_def, Set.mem_Ioo]; have h1β : 0 < 1 - β := by linarith
  exact ⟨div_pos (mul_pos (by linarith) (by linarith)) h1β, (div_lt_iff₀ h1β).mpr (by nlinarith)⟩
private lemma continuousOn_controlledEquilConsumption {α β sK δK δR : ℝ}
    (hα : 0 < α) (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) :
    ContinuousOn (controlledEquilConsumption α β sK δK δR) (Set.Icc 0 (1 - sK)) := by
  have hc : Continuous fun p : ℝ ↦ p * (((1 - sK - p) / δR) ^ (α / (1 - α - β)) *
      (sK / δK) ^ (β / (1 - α - β))) :=
    continuous_id.mul (((Real.continuous_rpow_const (div_nonneg hα.le (by linarith))).comp
      ((continuous_const.sub continuous_id).div_const δR)).mul continuous_const)
  exact hc.continuousOn.congr fun p hp ↦ by
    rw [controlledEquilConsumption_def, controlledEquilOutput_eq_rpow hα hαβ hsK hδK hδR hp.2]
private lemma exists_pos_hasDerivAt_controlledEquilConsumption {α β sK δK δR p : ℝ} (hα : 0 < α)
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR) (hp : p < 1 - sK) :
    ∃ κ > 0, HasDerivAt (controlledEquilConsumption α β sK δK δR)
      (κ * (optimalConsumptionShare α β sK - p)) p := by
  set γ : ℝ := α / (1 - α - β); set C : ℝ := (sK / δK) ^ (β / (1 - α - β)) * δR ^ (-γ)
  have hsub_pos : 0 < 1 - sK - p := by linarith
  refine ⟨C * (1 - sK - p) ^ (γ - 1) * ((1 - β) / (1 - α - β)), mul_pos (mul_pos
    (mul_pos (Real.rpow_pos_of_pos (div_pos hsK hδK) _) (Real.rpow_pos_of_pos hδR _))
    (Real.rpow_pos_of_pos hsub_pos _)) (div_pos (by linarith) (by linarith)), ?_⟩
  have hlin : HasDerivAt (fun q : ℝ ↦ 1 - sK - q) (-1) p :=
    ((hasDerivAt_const p (1 - sK)).sub (hasDerivAt_id' p)).congr_deriv (by ring)
  have hprod := ((hasDerivAt_id' p).mul
    ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hsub_pos.ne')).comp p hlin)).const_mul C
  have heq : controlledEquilConsumption α β sK δK δR =ᶠ[𝓝 p]
      fun q ↦ C * (q * (1 - sK - q) ^ γ) := by
    filter_upwards [Iio_mem_nhds hp] with q hq
    have hq_pos : 0 < 1 - sK - q := by linarith [mem_Iio.mp hq]
    rw [controlledEquilConsumption_def,
      controlledEquilOutput_eq_rpow hα hαβ hsK hδK hδR (mem_Iio.mp hq).le, div_eq_mul_inv,
      Real.mul_rpow hq_pos.le (inv_nonneg.mpr hδR.le), Real.inv_rpow hδR.le,
      ← Real.rpow_neg hδR.le]; dsimp [C, γ]; ring
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [Function.comp_def]
  rw [show (1 - sK - p) ^ γ = (1 - sK - p) ^ (γ - 1) * (1 - sK - p) by
    rw [← Real.rpow_add_one hsub_pos.ne', sub_add_cancel], optimalConsumptionShare_def]
  dsimp [γ]; field_simp [show 1 - α - β ≠ 0 by linarith, show 1 - β ≠ 0 by linarith]; ring
/-- `controlledEquilConsumption` is strictly increasing on `[0, optimalConsumptionShare α β sK]`. -/
theorem strictMonoOn_controlledEquilConsumption {α β sK δK δR : ℝ}
    (hα : 0 < α) (hαβ : α + β < 1) (hsK : 0 < sK) (hsK1 : sK < 1) (hδK : 0 < δK) (hδR : 0 < δR) :
    StrictMonoOn (controlledEquilConsumption α β sK δK δR)
      (Set.Icc 0 (optimalConsumptionShare α β sK)) := by
  have hopt := optimalConsumptionShare_mem_Ioo hα hαβ hsK1
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((continuousOn_controlledEquilConsumption hα hαβ hsK hδK hδR).mono
      (Set.Icc_subset_Icc_right hopt.2.le)) fun p hp ↦ ?_
  rw [interior_Icc] at hp
  obtain ⟨κ, hκ, hd⟩ := exists_pos_hasDerivAt_controlledEquilConsumption
    hα hαβ hsK hδK hδR (hp.2.trans hopt.2)
  rw [hd.deriv]; exact mul_pos hκ (sub_pos.mpr hp.2)
/-- `controlledEquilConsumption` is strictly decreasing above `optimalConsumptionShare α β sK`. -/
theorem strictAntiOn_controlledEquilConsumption {α β sK δK δR : ℝ}
    (hα : 0 < α) (hαβ : α + β < 1) (hsK : 0 < sK) (hsK1 : sK < 1) (hδK : 0 < δK) (hδR : 0 < δR) :
    StrictAntiOn (controlledEquilConsumption α β sK δK δR)
      (Set.Icc (optimalConsumptionShare α β sK) (1 - sK)) := by
  have hopt := optimalConsumptionShare_mem_Ioo hα hαβ hsK1
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuousOn_controlledEquilConsumption hα hαβ hsK hδK hδR).mono
      (Set.Icc_subset_Icc_left hopt.1.le)) fun p hp ↦ ?_
  rw [interior_Icc] at hp
  obtain ⟨κ, hκ, hd⟩ := exists_pos_hasDerivAt_controlledEquilConsumption hα hαβ hsK hδK hδR hp.2
  rw [hd.deriv]; exact mul_neg_of_pos_of_neg hκ (sub_neg.mpr hp.1)
/-- `optimalConsumptionShare` uniquely maximizes `controlledEquilConsumption` on `(0, 1 - sK)`. -/
theorem controlledEquilConsumption_lt_optimalConsumptionShare {α β sK δK δR p : ℝ}
    (hα : 0 < α) (hαβ : α + β < 1) (hsK : 0 < sK) (hsK1 : sK < 1) (hδK : 0 < δK) (hδR : 0 < δR)
    (hp : p ∈ Set.Ioo 0 (1 - sK)) (hne : p ≠ optimalConsumptionShare α β sK) :
    controlledEquilConsumption α β sK δK δR p <
      controlledEquilConsumption α β sK δK δR (optimalConsumptionShare α β sK) := by
  have hopt := optimalConsumptionShare_mem_Ioo hα hαβ hsK1
  rcases hne.lt_or_gt with hlt | hgt
  · exact strictMonoOn_controlledEquilConsumption hα hαβ hsK hsK1 hδK hδR
      ⟨hp.1.le, hlt.le⟩ ⟨hopt.1.le, le_rfl⟩ hlt
  · exact strictAntiOn_controlledEquilConsumption hα hαβ hsK hsK1 hδK hδR
      ⟨le_rfl, hopt.2.le⟩ ⟨hgt.le, hp.2.le⟩ hgt

/-- Phelps Golden Rule consumption share `1 - α - β` corresponding to `(sK, sR) = (β, α)`. -/
noncomputable def goldenRuleConsumptionShare (α β : ℝ) : ℝ := 1 - α - β
theorem goldenRuleConsumptionShare_def (α β : ℝ) :
    goldenRuleConsumptionShare α β = 1 - α - β := by rfl
/-- **Phelps Golden Rule**: equilibrium consumption over `0 < sK, 0 < sR, sK + sR < 1` attains its
unique strict global maximum at `(sK, sR) = (β, α)`. -/
theorem residualConsumption_equilOutput_lt_goldenRule {α β δK δR sK sR : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hδK : 0 < δK) (hδR : 0 < δR)
    (hsK : 0 < sK) (hsR : 0 < sR) (hsum : sK + sR < 1) (hne : (sK, sR) ≠ (β, α)) :
    1 - β - α = goldenRuleConsumptionShare α β ∧
      residualConsumption sK sR (equilOutput α β sK δK sR δR) <
        residualConsumption β α (equilOutput α β β δK α δR) := by
  refine ⟨by rw [goldenRuleConsumptionShare_def]; ring, ?_⟩
  set F := residualConsumption sK sR (equilOutput α β sK δK sR δR)
  set G := residualConsumption β α (equilOutput α β β δK α δR)
  set c : ℝ := 1 - sK - sR; set c₀ : ℝ := 1 - α - β
  have hc : 0 < c := by dsimp [c]; linarith
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith
  have hF_pos : 0 < F := by
    dsimp [F]; rw [residualConsumption_def]; exact mul_pos hc (equilOutput_pos hsK hδK hsR hδR)
  have hG_pos : 0 < G := by
    dsimp [G]; rw [residualConsumption_def]
    exact mul_pos (by linarith) (equilOutput_pos hβ hδK hα hδR)
  have hlog : ∀ {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (hcr : 0 < 1 - k - r),
      c₀ * Real.log (residualConsumption k r (equilOutput α β k δK r δR)) =
        c₀ * Real.log (1 - k - r) + α * (Real.log r - Real.log δR) +
          β * (Real.log k - Real.log δK) := fun {k r} hk hr hcr ↦ by
    rw [residualConsumption_def, equilOutput_eq_rpow_of_pos hk hδK hr hδR,
      Real.log_mul hcr.ne' (mul_pos (Real.rpow_pos_of_pos (div_pos hr hδR) _)
        (Real.rpow_pos_of_pos (div_pos hk hδK) _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos (div_pos hr hδR) _).ne'
        (Real.rpow_pos_of_pos (div_pos hk hδK) _).ne', Real.log_rpow (div_pos hr hδR),
      Real.log_rpow (div_pos hk hδK), Real.log_div hr.ne' hδR.ne', Real.log_div hk.ne' hδK.ne']
    have hhc : 1 - α - β ≠ 0 := hc₀.ne'; dsimp [c₀]; field_simp [hhc]; ring
  have hdiff : c₀ * (Real.log F - Real.log G) =
      c₀ * Real.log (c / c₀) + α * Real.log (sR / α) + β * Real.log (sK / β) := by
    rw [mul_sub, hlog hsK hsR hc, hlog hβ hα (by linarith), show 1 - β - α = c₀ by dsimp [c₀]; ring,
      Real.log_div hc.ne' hc₀.ne', Real.log_div hsR.ne' hα.ne', Real.log_div hsK.ne' hβ.ne']
    dsimp [c]; ring
  have hle : ∀ {w x : ℝ}, 0 < w → 0 < x → w * Real.log (x / w) ≤ x - w := fun hw hx ↦
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hw)) hw.le).trans_eq
      (by field_simp [hw.ne'])
  have hlt : ∀ {w x : ℝ}, 0 < w → 0 < x → x ≠ w → w * Real.log (x / w) < x - w := fun hw hx h ↦
    (mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hx hw)
      fun h1 ↦ h ((div_eq_one_iff_eq hw.ne').mp h1)) hw).trans_eq (by field_simp [hw.ne'])
  have hsum_zero : (c - c₀) + (sR - α) + (sK - β) = 0 := by dsimp [c, c₀]; ring
  have hlt0 : c₀ * (Real.log F - Real.log G) < 0 := by
    rw [hdiff]; by_cases hk : sK = β
    · linarith [hle hc₀ hc, hlt hα hsR fun h ↦ hne (Prod.ext hk h), hle hβ hsK]
    · linarith [hle hc₀ hc, hle hα hsR, hlt hβ hsK hk]
  exact (Real.log_lt_log_iff hF_pos hG_pos).mp (by nlinarith)
/-- `optimalConsumptionShare α β sK = goldenRuleConsumptionShare α β` holds iff `sK = β`. -/
theorem optimalConsumptionShare_eq_goldenRuleConsumptionShare_iff {α β sK : ℝ} (hβ : β < 1)
    (hαβ : α + β < 1) :
    optimalConsumptionShare α β sK = goldenRuleConsumptionShare α β ↔ sK = β := by
  rw [optimalConsumptionShare_def, goldenRuleConsumptionShare_def,
    div_eq_iff (by linarith : 1 - β ≠ 0)]
  exact ⟨fun h ↦ by rcases mul_eq_zero.mp (show (1 - sK - (1 - β)) * (1 - α - β) = 0 by linarith)
    with h1 | h2 <;> linarith, fun h ↦ by rw [h]; ring⟩

/-! ### 5. Benchmark numerical enclosures and errata disproof at `p = 0.55` -/

private lemma rpow_inv_nat_bounds {x lo hi : ℝ} {n : ℕ} (hn : n ≠ 0) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hx : 0 ≤ x) (h1 : lo ^ n < x) (h2 : x < hi ^ n) :
    lo < x ^ ((n : ℝ)⁻¹) ∧ x ^ ((n : ℝ)⁻¹) < hi := by
  have hn_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hpow {a : ℝ} (ha : 0 ≤ a) : (a ^ n) ^ ((n : ℝ)⁻¹) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
      Real.rpow_one]
  exact ⟨(hpow hlo) ▸ Real.rpow_lt_rpow (pow_nonneg hlo n) h1 hn_pos,
    (hpow hhi) ▸ Real.rpow_lt_rpow hx h2 hn_pos⟩
private lemma benchmark_pos : 0 < benchmarkAlpha ∧ benchmarkAlpha + benchmarkBeta < 1 ∧
    0 < benchmarkSK ∧ 0 < benchmarkDeltaK ∧ 0 < benchmarkDeltaR := by
  rw [benchmarkAlpha_def, benchmarkBeta_def, benchmarkSK_def, benchmarkDeltaK_def,
    benchmarkDeltaR_def]; norm_num
/-- Benchmark initial National Product at `(K(0), E(0)) = (4, 1)` lies in `(1.62, 1.63)`. -/
theorem benchmarkInitOutput_bounds :
    162 / 100 < cobbDouglasOutput benchmarkAlpha benchmarkBeta 1 4 ∧
      cobbDouglasOutput benchmarkAlpha benchmarkBeta 1 4 < 163 / 100 := by
  rw [cobbDouglasOutput_def, benchmarkAlpha_def, benchmarkBeta_def, Real.one_rpow, one_mul,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
    ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * (7 / 20) = ((7 : ℕ) : ℝ) * (10 : ℝ)⁻¹ by
      norm_num, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact rpow_inv_nat_bounds (n := 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma benchmarkControlledEquilOutput_eq_rpow_nine {p : ℝ} (hp : p ≤ 3 / 5) :
    controlledEquilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
      benchmarkDeltaR p = (((3 / 5 - p) * 4) ^ (4 : ℕ) * (8 / 3 : ℝ) ^ (7 : ℕ)) ^ ((9 : ℝ)⁻¹) := by
  obtain ⟨hα, hαβ, hsK, hδK, hδR⟩ := benchmark_pos
  rw [controlledEquilOutput_eq_rpow hα hαβ hsK hδK hδR (by rw [benchmarkSK_def]; linarith),
    benchmarkAlpha_def, benchmarkBeta_def, benchmarkSK_def, benchmarkDeltaK_def,
    benchmarkDeltaR_def]
  have hbase : 0 ≤ (3 / 5 - p) * 4 := by linarith
  rw [show (1 - (2 / 5 : ℝ) - p) / (1 / 4 : ℝ) = (3 / 5 - p) * 4 by ring,
    show (2 / 5 : ℝ) / (3 / 20 : ℝ) = 8 / 3 by norm_num,
    Real.mul_rpow (pow_nonneg hbase 4) (by positivity), ← Real.rpow_natCast _ 4,
    ← Real.rpow_natCast _ 7, ← Real.rpow_mul hbase, ← Real.rpow_mul (by norm_num)]; norm_num
/-- Exact value `27 / 65` of `optimalConsumptionShare` at the benchmark parameters. -/
theorem optimalConsumptionShare_benchmark :
    optimalConsumptionShare benchmarkAlpha benchmarkBeta benchmarkSK = 27 / 65 := by
  rw [optimalConsumptionShare_def, benchmarkAlpha_def, benchmarkBeta_def, benchmarkSK_def]; norm_num
private lemma benchmarkEquil_enclosure {p yLo yHi cLo cHi : ℝ} (hp : p ≤ 3 / 5) (hyLo : 0 ≤ yLo)
    (hyHi : 0 ≤ yHi) (h1 : yLo ^ 9 < ((3 / 5 - p) * 4) ^ (4 : ℕ) * (8 / 3 : ℝ) ^ (7 : ℕ))
    (h2 : ((3 / 5 - p) * 4) ^ (4 : ℕ) * (8 / 3 : ℝ) ^ (7 : ℕ) < yHi ^ 9)
    (hc1 : cLo ≤ p * yLo) (hc2 : p * yHi ≤ cHi) (hp_pos : 0 < p) :
    controlledEquilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR p ∈ Set.Ioo yLo yHi ∧
      controlledEquilConsumption benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR p ∈ Set.Ioo cLo cHi := by
  have hY : controlledEquilOutput benchmarkAlpha benchmarkBeta benchmarkSK
      benchmarkDeltaK benchmarkDeltaR p ∈ Set.Ioo yLo yHi := by
    rw [benchmarkControlledEquilOutput_eq_rpow_nine hp]
    exact rpow_inv_nat_bounds (n := 9) (by norm_num) hyLo hyHi
      (mul_nonneg (pow_nonneg (by linarith) 4) (by positivity)) h1 h2
  rw [controlledEquilConsumption_def]
  exact ⟨hY, hc1.trans_lt (mul_lt_mul_of_pos_left hY.1 hp_pos),
    (mul_lt_mul_of_pos_left hY.2 hp_pos).trans_le hc2⟩
/-- Benchmark equilibrium enclosures at `p = 2 / 5` (`0.40`). -/
theorem benchmarkControlledEquil_two_fifths_bounds :
    controlledEquilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (2 / 5) ∈ Set.Ioo (194 / 100) (195 / 100) ∧
      controlledEquilConsumption benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (2 / 5) ∈ Set.Ioo (77 / 100) (78 / 100) :=
  benchmarkEquil_enclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Benchmark equilibrium enclosures at `p = 47 / 100` (`0.47`). -/
theorem benchmarkControlledEquil_forty_seven_hundredths_bounds :
    controlledEquilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (47 / 100) ∈ Set.Ioo (160 / 100) (161 / 100) ∧
      controlledEquilConsumption benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (47 / 100) ∈ Set.Ioo (75 / 100) (76 / 100) :=
  benchmarkEquil_enclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Benchmark equilibrium enclosures at `p = 11 / 20` (`0.55`). -/
theorem benchmarkControlledEquil_eleven_twentieths_bounds :
    controlledEquilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (11 / 20) ∈ Set.Ioo (104 / 100) (105 / 100) ∧
      controlledEquilConsumption benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (11 / 20) ∈ Set.Ioo (57 / 100) (58 / 100) :=
  benchmarkEquil_enclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Benchmark National-Product tipping share starting from `(4, 1)` lies in `(0.46, 0.47)`. -/
theorem benchmarkOutputTippingShare_bounds :
    46 / 100 < outputTippingShare benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (cobbDouglasOutput benchmarkAlpha benchmarkBeta 1 4) ∧
      outputTippingShare benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
         benchmarkDeltaR (cobbDouglasOutput benchmarkAlpha benchmarkBeta 1 4) < 47 / 100 := by
  obtain ⟨hα, hαβ, hsK, hδK, hδR⟩ := benchmark_pos; have hinit := benchmarkInitOutput_bounds
  have h46 : 165 / 100 < controlledEquilOutput benchmarkAlpha benchmarkBeta benchmarkSK
      benchmarkDeltaK benchmarkDeltaR (46 / 100) := by
    rw [benchmarkControlledEquilOutput_eq_rpow_nine (by norm_num)]
    exact (rpow_inv_nat_bounds (n := 9) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num) (by norm_num) (by norm_num)).1
  have h47 := benchmarkControlledEquil_forty_seven_hundredths_bounds.1.2
  exact ⟨(lt_controlledEquilOutput_iff_lt_outputTippingShare hα hαβ hsK hδK hδR (by linarith)
      (by rw [benchmarkSK_def]; norm_num)).mp (by linarith),
    (controlledEquilOutput_lt_iff_outputTippingShare_lt hα hαβ hsK hδK hδR (by linarith)
      (by rw [benchmarkSK_def]; norm_num)).mp (by linarith)⟩
/-- Strict long-run consumption reversal `C₀(11 / 20) < C₀(47 / 100) < C₀(2 / 5)`. -/
theorem benchmarkControlledEquilConsumption_reversal :
    controlledEquilConsumption benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (11 / 20) <
      controlledEquilConsumption benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (47 / 100) ∧
    controlledEquilConsumption benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (47 / 100) <
      controlledEquilConsumption benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (2 / 5) :=
  ⟨by linarith [benchmarkControlledEquil_eleven_twentieths_bounds.2.2,
    benchmarkControlledEquil_forty_seven_hundredths_bounds.2.1],
   by linarith [benchmarkControlledEquil_forty_seven_hundredths_bounds.2.2,
    benchmarkControlledEquil_two_fifths_bounds.2.1]⟩
/-- Genuine-carrier disproof of the finite-horizon values `1.2` and `0.66` at `p = 11 / 20`. -/
theorem not_tendsto_benchmark_eleven_twentieths_claimed_limits (u : ℝ → Fin 3 → ℝ)
    (hu : Tendsto u atTop (𝓝 (controlledEquilState benchmarkAlpha benchmarkBeta benchmarkSK
      benchmarkDeltaK benchmarkDeltaR (11 / 20)))) :
    ¬ Tendsto (fun t ↦ cobbDouglasOutput benchmarkAlpha benchmarkBeta (u t 1) (u t 0))
        atTop (𝓝 (12 / 10)) ∧
      ¬ Tendsto (fun t ↦ residualConsumption benchmarkSK (u t 2)
          (cobbDouglasOutput benchmarkAlpha benchmarkBeta (u t 1) (u t 0)))
        atTop (𝓝 (66 / 100)) := by
  obtain ⟨_, _, hsK, hδK, hδR⟩ := benchmark_pos
  set u₀ := controlledEquilState benchmarkAlpha benchmarkBeta benchmarkSK
    benchmarkDeltaK benchmarkDeltaR (11 / 20)
  set Y_b := controlledEquilOutput benchmarkAlpha benchmarkBeta benchmarkSK
    benchmarkDeltaK benchmarkDeltaR (11 / 20)
  set C_b := controlledEquilConsumption benchmarkAlpha benchmarkBeta benchmarkSK
    benchmarkDeltaK benchmarkDeltaR (11 / 20)
  have hmem := mem_posStateDomain_iff.mp (controlledEquilState_mem_posStateDomain hsK hδK
    (by rw [controlledEquilSR_def, benchmarkSK_def]; norm_num) hδR : u₀ ∈ posStateDomain)
  have hY_lim : Tendsto (fun t ↦ cobbDouglasOutput benchmarkAlpha benchmarkBeta (u t 1) (u t 0))
      atTop (𝓝 Y_b) := by
    simpa [Function.comp_def, cobbDouglasOutput_def, u₀, Y_b, controlledEquilOutput_def,
      equilOutput_def] using
      ((Real.continuousAt_rpow_const _ benchmarkAlpha (Or.inl hmem.2.ne')).tendsto.comp
        ((continuous_apply 1).continuousAt.tendsto.comp hu)).mul
      ((Real.continuousAt_rpow_const _ benchmarkBeta (Or.inl hmem.1.ne')).tendsto.comp
        ((continuous_apply 0).continuousAt.tendsto.comp hu))
  have hC_eq : (1 - benchmarkSK - u₀ 2) * Y_b = C_b := by
    simp only [u₀, C_b, Y_b, controlledEquilState_apply_two, controlledEquilSR_def,
      controlledEquilConsumption_def]; ring
  have hC_lim : Tendsto (fun t ↦ residualConsumption benchmarkSK (u t 2)
      (cobbDouglasOutput benchmarkAlpha benchmarkBeta (u t 1) (u t 0))) atTop (𝓝 C_b) := by
    simpa only [Function.comp_def, residualConsumption_def, hC_eq] using
      ((tendsto_const_nhds (x := 1 - benchmarkSK)).sub
        ((continuous_apply 2).continuousAt.tendsto.comp hu)).mul hY_lim
  have hb := benchmarkControlledEquil_eleven_twentieths_bounds
  exact ⟨fun h12 ↦ by linarith [tendsto_nhds_unique hY_lim h12, hb.1.2],
    fun h66 ↦ by linarith [tendsto_nhds_unique hC_lim h66, hb.2.2]⟩

/-- Unconditional genuine-carrier counterexample exhibiting a smooth non-stationary trajectory of
`controlledField` in `posStateDomain` at the benchmark parameters with `p = 11 / 20` (`0.55`) that
converges to `controlledEquilState` while neither `Y(t)` approaches `12 / 10` nor `C(t)`
approaches `66 / 100`. -/
theorem exists_trajectory_benchmark_eleven_twentieths_not_tendsto :
    ∃ u : ℝ → Fin 3 → ℝ,
      u 0 ≠ controlledEquilState benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkDeltaR (11 / 20) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), u t ∈ posStateDomain ∧ u t 2 ∈ Set.Ioo 0 1 ∧
        HasDerivAt u (controlledField benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
          benchmarkDeltaR (11 / 20) (u t)) t) ∧
      Tendsto u atTop (𝓝 (controlledEquilState benchmarkAlpha benchmarkBeta benchmarkSK
        benchmarkDeltaK benchmarkDeltaR (11 / 20))) ∧
      ¬ Tendsto (fun t ↦ cobbDouglasOutput benchmarkAlpha benchmarkBeta (u t 1) (u t 0))
          atTop (𝓝 (12 / 10)) ∧
      ¬ Tendsto (fun t ↦ residualConsumption benchmarkSK (u t 2)
          (cobbDouglasOutput benchmarkAlpha benchmarkBeta (u t 1) (u t 0)))
          atTop (𝓝 (66 / 100)) := by
  obtain ⟨u, hne, hsol, hlim⟩ := exists_nonconst_trajectory_tendsto_controlledEquilState
    (α := benchmarkAlpha) (β := benchmarkBeta) (sK := benchmarkSK) (δK := benchmarkDeltaK)
    (δR := benchmarkDeltaR) (p := 11 / 20)
    (by rw [benchmarkAlpha_def]; norm_num) (by rw [benchmarkBeta_def]; norm_num)
    (by rw [benchmarkAlpha_def, benchmarkBeta_def]; norm_num)
    (by rw [benchmarkSK_def]; norm_num) (by rw [benchmarkDeltaK_def]; norm_num)
    (by rw [benchmarkDeltaR_def]; norm_num) (by norm_num)
    (by rw [benchmarkSK_def]; norm_num)
  exact ⟨u, hne, hsol, hlim, not_tendsto_benchmark_eleven_twentieths_claimed_limits u hlim⟩

end Papers.arxiv_2512_08594
